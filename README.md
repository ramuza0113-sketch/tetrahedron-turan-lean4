# Higher-Order Degree-Stationarity, Iterated Homomorphism-Multiplicativity Bootstrap, and Hereditary Flag-Algebra Certificates for Turán's Tetrahedron Problem

**Author**: Katsutoshi Hashimoto (Independent Researcher, Kyoto, Japan; ORCID: [`0009-0009-8292-5085`](https://orcid.org/0009-0009-8292-5085))
- **Software & Certificate Archive DOI**: [`10.5281/zenodo.24949492`](https://doi.org/10.5281/zenodo.24949492)
- **Preprint DOI**: [`10.5281/zenodo.24949571`](https://doi.org/10.5281/zenodo.24949571)

This repository contains the pure-kernel **`Lean 4` (`v4.36.0`)** formalization and the standalone **zero-float 128-bit integer verification suite** for our improved upper bound on Turán's tetrahedron density $\pi(K_4^{(3)})$:

$$\pi\bigl(K_4^{(3)}\bigr) \le \frac{199892159469878348703231}{358400000000000000000000} = 0.557734819949437356\dots < 0.55773482,$$

improving upon the September 2026 record $\frac{14993367693127837}{26880000000000000} \approx 0.5577889767$ of Jeong, Park, Im, Lee, and Yang (`arXiv:2609.27495`) by $-0.000054156729426$.

## Summary of Certified Four-Stage Hierarchy

| Stage | Certified Interval $[B_{\mathrm{lo}}, B_{\mathrm{hi}}]$ | SOS Factor Rows | Exact Rational Upper Bound | Truncated Decimal ($18$ digits) |
| :--- | :--- | :---: | :--- | :---: |
| Prior (`arXiv:2609.27495`) | Unconditional (`M7-all5`) | --- | `14993367693127837 / 26880000000000000` | `0.557788976678862983` |
| **Stage 1** | Unconditional ($\mathcal{F}^1_4 + K_{5,\mathbb{Z}}$) | `939` | `89956918823220761 / 161280000000000000` | `0.557768593893977932` |
| **Stage 2** | `[11153/20000, 557769/1000000]` | `1901` | `285560587885274041243 / 512000000000000000000` | `0.557735523213425861` |
| **Stage 3** | `[2788503/5000000, 1394339/2500000]` | `1872` | `1427801678724889963751 / 2560000000000000000000` | `0.557735030751910142` |
| **Stage 4** | `[111543/200000, 5577351/10000000]` | `2096` | **`199892159469878348703231 / 358400000000000000000000`** | **`0.557734819949437356`** |

## Repository Structure & Trust Boundary

1. **`lean4/` — Pure-Kernel `Lean 4` (`v4.36.0`) Formal Proofs (`34` audited declarations, `0 sorry`, `0 native_decide`)**:
   - `TetrahedronFlagCert/AlgebraicHierarchy.lean`: Constructive Cauchy–Schwarz degeneracy, general higher-order degree-stationarity (`cauchy_schwarz_null_orthogonal`, `higher_order_degree_stationarity`, `downward_kernel_degree_vanishing`), iterated bootstrap variance/quotient nonnegativity and disjunction soundness (`bootstrap_step_soundness`), trust-region hereditary subgraph pruning (`hereditary_pruning_soundness`, `joint_hereditary_split_soundness`), and integer SOS Gram matrix bounds (`sosQuadraticEval_nonneg`, `sosEntryEval_two_le_diag_sum`).
   - `TetrahedronFlagCert/KernelK5Cert.lean`: Pure-kernel verification of all $K_4^{(3)}$-free catalogs ($\mathcal{F}^1_4, \mathcal{F}^0_5, \mathcal{F}^1_5$), the exact $40 \times 63$ integer kernel basis $K_{5,\mathbb{Z}}$, exact annihilation of downward averaging across all $23$ fibers, and full rank $40$.
   - `TetrahedronFlagCert/RecordComparison.lean`: Pure-kernel rational comparison chain and unconditional four-stage deduction (`four_stage_unconditional_turan_bound`).
2. **`certificates/` & `verifier/` — Standalone Zero-Float 128-Bit Integer Exhaustive Verifier**:
   - `certificates/stage{1..4}_exact_int.npz`: Pure `int64` factor matrices and multipliers ($M = 32{,}000{,}000$).
   - `verifier/exact128_kernel.cpp` & `verifier/verify_all_certificates.py`: Rebuilds all $964$ canonical $6$-vertex $K_4^{(3)}$-free hypergraphs and all $32$ flag blocks from first principles using only exact integer arithmetic, evaluates every certificate across all $13{,}051{,}375$ admissible $7$-vertex extensions in signed $128$-bit integer arithmetic (`__int128` on GCC/Clang, `_umul128` on MSVC), and cross-checks each stage's maximizing $7$-graph in pure-Python arbitrary-precision integers.

## Quick Verification Commands

```bash
# 1. Verify all 34 Lean 4 theorems and audit axioms:
cd lean4
lake build
lake env lean scripts/verify_axioms.lean

# 2. Run standalone zero-float 128-bit integer exhaustive verification (~22-95s including cold table rebuild):
cd ..
python verifier/verify_all_certificates.py
```
