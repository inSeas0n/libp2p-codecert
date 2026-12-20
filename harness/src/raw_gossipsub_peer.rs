#![forbid(unsafe_code)]

//! Minimal pure-Rust wire-protocol peer speaking `/meshsub/1.1.0` over in-memory
//! `MemoryTransport` + `libp2p-plaintext` + `libp2p-yamux` directly against the real
//! upstream `libp2p_gossipsub::Behaviour` inside `libp2p_swarm::Swarm`.

use std::time::Duration;

use futures::{AsyncReadExt, AsyncWriteExt, StreamExt};
use libp2p_core::{
    Multiaddr, Transport,
    muxing::{StreamMuxerBox, StreamMuxerExt},
    transport::MemoryTransport,
    upgrade,
};
use libp2p_identity::{Keypair, PeerId};
use libp2p_swarm::{NetworkBehaviour, Swarm};

pub const MESHSUB_1_1: &str = "/meshsub/1.1.0";

/// Build a pure-Rust, zero-`aws-lc-sys` in-memory `Swarm` using `MemoryTransport` +
/// `libp2p-plaintext` + `libp2p-yamux`.
pub fn build_memory_swarm<B: NetworkBehaviour>(keypair: Keypair, behaviour: B) -> Swarm<B> {
    let peer_id = PeerId::from(keypair.public());
    let transport = MemoryTransport::default()
        .upgrade(upgrade::Version::V1)
        .authenticate(libp2p_plaintext::Config::new(&keypair))
        .multiplex(libp2p_yamux::Config::default())
        .boxed();
    Swarm::new(
        transport,
        behaviour,
        peer_id,
        libp2p_swarm::Config::with_tokio_executor()
            .with_idle_connection_timeout(Duration::from_secs(30)),
    )
}

fn push_varint(out: &mut Vec<u8>, mut v: u64) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            break;
        }
    }
}

fn push_len_field(out: &mut Vec<u8>, field_num: u64, payload: &[u8]) {
    push_varint(out, (field_num << 3) | 2);
    push_varint(out, payload.len() as u64);
    out.extend_from_slice(payload);
}

fn push_varint_field(out: &mut Vec<u8>, field_num: u64, val: u64) {
    push_varint(out, field_num << 3);
    push_varint(out, val);
}

/// Encode a `SubOpts` (field 1 of `Rpc`): `subscribe = 1 (bool)`, `topic_id = 2 (string)`.
pub fn encode_rpc_subscribe(topics: &[&str]) -> Vec<u8> {
    let mut rpc = Vec::new();
    for topic in topics {
        let mut sub = Vec::new();
        push_varint_field(&mut sub, 1, 1);
        push_len_field(&mut sub, 2, topic.as_bytes());
        push_len_field(&mut rpc, 1, &sub);
    }
    rpc
}

/// Encode `ControlPrune` inside `Rpc.control` (field 3 -> `prune` field 4: `topic_id = 1`, `backoff = 3`).
pub fn encode_rpc_prune(topic: &str, backoff: Option<u64>) -> Vec<u8> {
    let mut prune = Vec::new();
    push_len_field(&mut prune, 1, topic.as_bytes());
    if let Some(b) = backoff {
        push_varint_field(&mut prune, 3, b);
    }
    let mut ctrl = Vec::new();
    push_len_field(&mut ctrl, 4, &prune);
    let mut rpc = Vec::new();
    push_len_field(&mut rpc, 3, &ctrl);
    rpc
}

/// Encode one or more `ControlGraft` inside `Rpc.control` (field 3 -> `graft` field 3: `topic_id = 1`).
pub fn encode_rpc_grafts(topics: &[&str]) -> Vec<u8> {
    let mut ctrl = Vec::new();
    for topic in topics {
        let mut graft = Vec::new();
        push_len_field(&mut graft, 1, topic.as_bytes());
        push_len_field(&mut ctrl, 3, &graft);
    }
    let mut rpc = Vec::new();
    push_len_field(&mut rpc, 3, &ctrl);
    rpc
}

/// Encode anonymous `Message` inside `Rpc.publish` (field 2: `data = 2`, `topic = 4`).
pub fn encode_rpc_publish_anonymous(topic: &str, data: &[u8]) -> Vec<u8> {
    let mut msg = Vec::new();
    push_len_field(&mut msg, 2, data);
    push_len_field(&mut msg, 4, topic.as_bytes());
    let mut rpc = Vec::new();
    push_len_field(&mut rpc, 2, &msg);
    rpc
}

/// Encode `ControlIWant` inside `Rpc.control` (field 3 -> `iwant` field 2: `message_ids = 1`).
pub fn encode_rpc_iwant(msg_ids: &[&[u8]]) -> Vec<u8> {
    let mut iwant = Vec::new();
    for id in msg_ids {
        push_len_field(&mut iwant, 1, id);
    }
    let mut ctrl = Vec::new();
    push_len_field(&mut ctrl, 2, &iwant);
    let mut rpc = Vec::new();
    push_len_field(&mut rpc, 3, &ctrl);
    rpc
}

/// Frame an encoded protobuf `Rpc` with an unsigned-varint length prefix.
pub fn frame_rpc(payload: &[u8]) -> Vec<u8> {
    let mut buf = Vec::with_capacity(payload.len() + 10);
    push_varint(&mut buf, payload.len() as u64);
    buf.extend_from_slice(payload);
    buf
}

fn read_varint(slice: &[u8]) -> Option<(u64, usize)> {
    let mut val = 0u64;
    let mut shift = 0u32;
    for (i, &b) in slice.iter().enumerate() {
        val |= ((b & 0x7f) as u64) << shift;
        if (b & 0x80) == 0 {
            return Some((val, i + 1));
        }
        shift += 7;
        if shift >= 64 {
            return None;
        }
    }
    None
}

/// Minimal parsed summary of an outbound `Rpc` emitted by `libp2p-gossipsub`.
#[derive(Debug, Default, Clone)]
pub struct ParsedRpcSummary {
    pub publish_topics: Vec<String>,
    pub prune_topics: Vec<String>,
    pub prune_px_count: usize,
    pub graft_topics: Vec<String>,
}

fn parse_control_prune(mut buf: &[u8]) -> (String, usize) {
    let mut topic = String::new();
    let mut px = 0usize;
    while let Some((tag, n)) = read_varint(buf) {
        buf = &buf[n..];
        let field = tag >> 3;
        let wire = tag & 7;
        match wire {
            0 => {
                if let Some((_, m)) = read_varint(buf) {
                    buf = &buf[m..];
                } else {
                    break;
                }
            }
            2 => {
                if let Some((len, m)) = read_varint(buf) {
                    let len = len as usize;
                    buf = &buf[m..];
                    if buf.len() < len {
                        break;
                    }
                    let sub = &buf[..len];
                    buf = &buf[len..];
                    if field == 1 {
                        topic = String::from_utf8_lossy(sub).into_owned();
                    } else if field == 2 {
                        px += 1;
                    }
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    (topic, px)
}

fn parse_control(mut buf: &[u8], out: &mut ParsedRpcSummary) {
    while let Some((tag, n)) = read_varint(buf) {
        buf = &buf[n..];
        let field = tag >> 3;
        let wire = tag & 7;
        match wire {
            0 => {
                if let Some((_, m)) = read_varint(buf) {
                    buf = &buf[m..];
                } else {
                    break;
                }
            }
            2 => {
                if let Some((len, m)) = read_varint(buf) {
                    let len = len as usize;
                    buf = &buf[m..];
                    if buf.len() < len {
                        break;
                    }
                    let sub = &buf[..len];
                    buf = &buf[len..];
                    if field == 3 {
                        let (t, _) = parse_control_prune(sub);
                        out.graft_topics.push(t);
                    } else if field == 4 {
                        let (t, px) = parse_control_prune(sub);
                        out.prune_topics.push(t);
                        out.prune_px_count += px;
                    }
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
}

fn parse_publish_topic(mut buf: &[u8]) -> String {
    let mut topic = String::new();
    while let Some((tag, n)) = read_varint(buf) {
        buf = &buf[n..];
        let field = tag >> 3;
        let wire = tag & 7;
        match wire {
            0 => {
                if let Some((_, m)) = read_varint(buf) {
                    buf = &buf[m..];
                } else {
                    break;
                }
            }
            2 => {
                if let Some((len, m)) = read_varint(buf) {
                    let len = len as usize;
                    buf = &buf[m..];
                    if buf.len() < len {
                        break;
                    }
                    let sub = &buf[..len];
                    buf = &buf[len..];
                    if field == 4 {
                        topic = String::from_utf8_lossy(sub).into_owned();
                    }
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    topic
}

pub fn parse_rpc_summary(mut buf: &[u8]) -> ParsedRpcSummary {
    let mut out = ParsedRpcSummary::default();
    while let Some((tag, n)) = read_varint(buf) {
        buf = &buf[n..];
        let field = tag >> 3;
        let wire = tag & 7;
        match wire {
            0 => {
                if let Some((_, m)) = read_varint(buf) {
                    buf = &buf[m..];
                } else {
                    break;
                }
            }
            2 => {
                if let Some((len, m)) = read_varint(buf) {
                    let len = len as usize;
                    buf = &buf[m..];
                    if buf.len() < len {
                        break;
                    }
                    let sub = &buf[..len];
                    buf = &buf[len..];
                    if field == 2 {
                        out.publish_topics.push(parse_publish_topic(sub));
                    } else if field == 3 {
                        parse_control(sub, &mut out);
                    }
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    out
}

/// Handle to a connected raw `/meshsub/1.1.0` peer with background muxer task.
pub struct RawGossipPeer {
    pub peer_id: PeerId,
    tx_out: tokio::sync::mpsc::UnboundedSender<Vec<u8>>,
    rx_in: tokio::sync::mpsc::UnboundedReceiver<ParsedRpcSummary>,
    _task: tokio::task::JoinHandle<()>,
}

impl RawGossipPeer {
    pub async fn connect(keypair: Keypair, addr: Multiaddr) -> Self {
        let peer_id = PeerId::from(keypair.public());
        let mut transport = MemoryTransport::default()
            .upgrade(upgrade::Version::V1)
            .authenticate(libp2p_plaintext::Config::new(&keypair))
            .multiplex(libp2p_yamux::Config::default())
            .boxed();
        let (_remote_peer, muxer): (PeerId, StreamMuxerBox) = transport
            .dial(
                addr,
                libp2p_core::transport::DialOpts {
                    role: libp2p_core::Endpoint::Dialer,
                    port_use: libp2p_core::transport::PortUse::Reuse,
                },
            )
            .expect("memory dial")
            .await
            .expect("memory handshake");

        let (tx_out, mut rx_out) = tokio::sync::mpsc::unbounded_channel::<Vec<u8>>();
        let (tx_in, rx_in) = tokio::sync::mpsc::unbounded_channel::<ParsedRpcSummary>();

        let task = tokio::spawn(async move {
            let (out_stream_tx, out_stream_rx) = tokio::sync::oneshot::channel();
            let (in_stream_tx, mut in_stream_rx) = tokio::sync::mpsc::unbounded_channel();

            let mut out_sent = false;
            let mut out_stream_tx = Some(out_stream_tx);
            let mut muxer_pin = Box::pin(muxer);

            let muxer_driver = tokio::spawn(async move {
                loop {
                    let progressed = futures::future::poll_fn(|cx| {
                        let mut did = false;
                        if let std::task::Poll::Ready(Ok(_)) = muxer_pin.as_mut().poll_unpin(cx) {
                            did = true;
                        }
                        if !out_sent
                            && let std::task::Poll::Ready(Ok(s)) =
                                muxer_pin.as_mut().poll_outbound_unpin(cx)
                        {
                            out_sent = true;
                            if let Some(tx) = out_stream_tx.take() {
                                let _ = tx.send(s);
                            }
                            did = true;
                        }
                        if let std::task::Poll::Ready(Ok(s)) =
                            muxer_pin.as_mut().poll_inbound_unpin(cx)
                        {
                            let _ = in_stream_tx.send(s);
                            did = true;
                        }
                        if did {
                            std::task::Poll::Ready(true)
                        } else {
                            std::task::Poll::Pending
                        }
                    })
                    .await;
                    if !progressed {
                        break;
                    }
                }
            });

            let out_writer = tokio::spawn(async move {
                if let Ok(sub) = out_stream_rx.await {
                    if let Ok((_proto, mut stream)) = multistream_select::dialer_select_proto(
                        sub,
                        std::iter::once(MESHSUB_1_1),
                        multistream_select::Version::V1,
                    )
                    .await
                    {
                        while let Some(raw_rpc) = rx_out.recv().await {
                            let framed = frame_rpc(&raw_rpc);
                            if stream.write_all(&framed).await.is_err() {
                                break;
                            }
                            let _ = stream.flush().await;
                        }
                    }
                }
            });

            let in_reader = tokio::spawn(async move {
                while let Some(sub) = in_stream_rx.recv().await {
                    let tx_in_c = tx_in.clone();
                    tokio::spawn(async move {
                        if let Ok((_proto, mut stream)) = multistream_select::listener_select_proto(
                            sub,
                            std::iter::once(MESHSUB_1_1),
                        )
                        .await
                        {
                            let mut buf = Vec::new();
                            let mut chunk = [0u8; 4096];
                            loop {
                                match stream.read(&mut chunk).await {
                                    Ok(0) | Err(_) => break,
                                    Ok(n) => {
                                        buf.extend_from_slice(&chunk[..n]);
                                        while let Some((len, hdr)) = read_varint(&buf) {
                                            let len = len as usize;
                                            if buf.len() < hdr + len {
                                                break;
                                            }
                                            let payload = buf[hdr..hdr + len].to_vec();
                                            buf.drain(..hdr + len);
                                            let _ = tx_in_c.send(parse_rpc_summary(&payload));
                                        }
                                    }
                                }
                            }
                        }
                    });
                }
            });

            let _ = tokio::join!(muxer_driver, out_writer, in_reader);
        });

        Self {
            peer_id,
            tx_out,
            rx_in,
            _task: task,
        }
    }

    pub fn send_rpc(&self, raw_rpc: Vec<u8>) {
        let _ = self.tx_out.send(raw_rpc);
    }

    pub fn drain_received(&mut self) -> Vec<ParsedRpcSummary> {
        let mut out = Vec::new();
        while let Ok(item) = self.rx_in.try_recv() {
            out.push(item);
        }
        out
    }
}

/// Drive a `Swarm` for `duration` while servicing all connection and behaviour events.
pub async fn drive_swarm_for<B: NetworkBehaviour>(swarm: &mut Swarm<B>, duration: Duration)
where
    B::ToSwarm: std::fmt::Debug,
{
    let deadline = tokio::time::Instant::now() + duration;
    loop {
        let rem = deadline.saturating_duration_since(tokio::time::Instant::now());
        if rem.is_zero() {
            break;
        }
        match tokio::time::timeout(rem, swarm.select_next_some()).await {
            Ok(_) => {}
            Err(_) => break,
        }
    }
}
