# Verified Ginger Quadratic-Constraint Verified Computation in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-ginger/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-ginger/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Taking Proof-Based Verified Computation a Few Steps Closer to Practicality* by Srinath Setty, Victor Vu, Nikhil Panpalia, Benjamin Braun, Andrew J. Blumberg, and Michael Walfish (USENIX Security Symposium 2012, pp. 253–268 / [IACR ePrint 2012/598](https://eprint.iacr.org/2012/598)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Ginger** (21 machine-checked declarations across 4 modules, kernel trust level 0):

- **Rational & Inequality Gate Compilation (`QuadraticConstraintCompilation.lean`)**: Proves exact soundness of Ginger's non-equality (`(x - y) · m = 1`) and rational division (`b · c = a ∧ b · b_inv = 1`) gadgets over arbitrary commutative rings.
- **Kronecker Self-Outer-Product Linearization (`KroneckerSelfOuterProduct.lean`)**: Proves `⟨r ⊗ s, z ⊗ z⟩ = ⟨r, z⟩ · ⟨s, z⟩` and exact linearization of arbitrary quadratic forms `z^T Q z = ⟨Q, z ⊗ z⟩`.
- **Batch Amortization Algebra (`BatchQueryAmortization.lean`)**: Proves soundness and per-instance verifier work reduction across `β` parallel instances.
- **Rank-1 Consistency & Zero-Denominator Guards (`GingerSoundnessExtractor.lean`)**: Exhibits explicit forgeries when either the `b · b_inv = 1` inverse constraint or the `W = z ⊗ z` rank-1 outer-product test is omitted, and proves two-point soundness extraction.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Compiling rational division `a / b = c` and inequality `x ≠ y` gates into degree-2 constraints with non-zero inverse guards | `neqGadget_implies_ne`, `isZeroGadget_forces_one_at_zero`, `isZeroGadget_forces_zero_when_invertible`, `divGadget_unique_quotient`, `divGadget_exact_formula` | [`QuadraticConstraintCompilation.lean`](VerifiedGinger/QuadraticConstraintCompilation.lean) |
| Linearizing degree-2 polynomials via Kronecker outer-product matrix `W_{i,j} = z_i · z_j` | `outer_symmetric`, `outer_bilinear_query_factor`, `quadratic_form_linearized`, `outer_diag_nonneg_int`, `kronecker_size_quadratic` | [`KroneckerSelfOuterProduct.lean`](VerifiedGinger/KroneckerSelfOuterProduct.lean) |
| Ginger's multi-instance batching amortizing query generation cost `C_setup / β` across `β` parallel jobs | `batch_shared_query_sound_zero`, `batch_quadratic_shared_matrix_sound`, `amortized_verifier_work_strictly_less`, `two_challenge_batch_instance_extract`, `batch_witness_additivity`, `three_instance_vandermonde_extract` | [`BatchQueryAmortization.lean`](VerifiedGinger/BatchQueryAmortization.lean) |
| Zero-denominator division forgery & rank-`>1` matrix spoofing counterexamples, plus bilinear outer-product extraction | `naive_div_zero_denominator_forgery`, `int_sq_plus_one_ne_zero`, `unconstrained_outer_matrix_spoofs_impossible_sq`, `rank1_outer_blocks_negative_diag_int`, `entrywise_probe_pins_rank1` | [`GingerSoundnessExtractor.lean`](VerifiedGinger/GingerSoundnessExtractor.lean) |

Total machine-checked declarations audited: **21** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Zero-Denominator Arbitrary-Quotient Forgery Without `b · b_inv = 1` ([`GingerSoundnessExtractor.lean`](VerifiedGinger/GingerSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Compiling `c = a / b` solely as `b · c = a` lets a malicious prover set `c` to any arbitrary value whenever `a = b = 0` (`0 · 999 = 0`)!
   - **Our Solution**: We formalize this witness and prove that adding `b · b_inv = 1` uniquely pins `c = a · b_inv` across every `[CommRing R]`.
2. **Symmetric Rank-2 Matrix Spoofing `W ≠ z ⊗ z` Without Outer-Product Consistency ([`GingerSoundnessExtractor.lean`](VerifiedGinger/GingerSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: If the verifier checks `⟨Q, W⟩ = 0` without testing `W_{i,j} = z_i z_j`, a prover sets `z = 0` and non-zero `W` (`z_1^2 = -1` spoofed by `W_{1,1} = -1` over `ℝ`/`ℤ`!) to satisfy impossible constraints!
   - **Our Solution**: We construct an impossible-constraint spoofing matrix `W` and prove `∀ i j, W i j = z i * z j` restores exact quadratic satisfaction.

## Scope

This repository mechanizes rational/inequality gate compilation, Kronecker self-outer-product proofs, multi-instance batching, and rank-1 soundness extraction of Ginger.

## Axiom Audit

[`VerifiedGinger/Audit/Axioms.lean`](VerifiedGinger/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedGinger/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_ginger,
  author       = {Xu, Hao},
  title        = {{Verified Ginger}: A {Lean~4} Formalization of Rational/Inequality Gate Compilation, {Kronecker} Outer-Product Proofs, Batch Query Amortization, and Rank-1 Extraction},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-ginger}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Taking Proof-Based Verified Computation a Few Steps Closer to Practicality* by Srinath Setty, Victor Vu, Nikhil Panpalia, Benjamin Braun, Andrew J. Blumberg, and Michael Walfish (USENIX Security Symposium 2012, pp. 253–268 / [IACR ePrint 2012/598](https://eprint.iacr.org/2012/598)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
