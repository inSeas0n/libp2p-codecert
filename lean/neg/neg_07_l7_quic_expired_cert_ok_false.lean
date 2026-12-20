import Libp2pCodeCert

/-! Negative Control 07: `L7` (`CVE-2026-61544`) expired cert MUST NOT succeed with `.ok`. -/
theorem neg_07_l7_quic_expired_cert_ok_false :
    Libp2pCodeCert.QuicCertExpiry.remotePeerIdChecked BugInjection.L7.witnessExpiredCert 200 =
      .ok 777 := by
  rfl
