# Security Policy

## Scope & Defensive-Only Verification Posture

`LttRiskCert` is a defensive-only formal verification and cross-language parity repository certifying the Learn then Test (LTT) risk-control framework (`arXiv:2110.01052` / *The Annals of Applied Statistics* 2025) in Pure-`Init` Lean `4.37.0` paired with a zero-dependency exact-rational and outward-interval Python reference engine.

- **Fail-closed calibration gates:** Outward IEEE-754 interval verification and exact rational FWER / SGT bounds reject invalid p-values, multi-risk min-aggregation traps, unclamped Hoeffding–Bentkus divergence errors, uncorrected multi-testing, data-snooped sequence ordering, over-stochastic SGT edge budgets, and naive empirical-risk selection.
- **Read-only local telemetry audit:** `scripts/channel1_connectome_ltt_audit.py` operates strictly read-only (`?mode=ro`, `0` mutations to external state or SQLite stores, `0 B` GPU) and emits path-redacted receipts with a deterministic CI fallback fixture.
- **Zero external network calls:** All proofs, parity checks, red-team tests, and verification scripts run deterministically offline (`0` network mutations, `0` exploit or DoS payloads).

## Reporting a Security or Soundness Issue

For soundness bugs, TCB scanner gaps, or reproducibility defects in `LttRiskCert` verification artifacts, please contact **Jordan D. Endres** (`jdendres93@gmail.com`).
