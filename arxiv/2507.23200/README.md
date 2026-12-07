# Efficient DFT of Zadoff-Chu Sequences using lmFH Pattern (`arXiv:2507.23200v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fanping Du, *Efficient DFT of Zadoff-Chu Sequences using lmFH Pattern* (`arXiv:2507.23200v1`, 2025). Every theorem, proposition, equation, algorithm invariant, flowchart formula, and Appendix derivation in the compiled manuscript is formalized on canonical `Mathlib` and `PaperLib` carriers inside `namespace Papers.arxiv_2507_23200` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero open-conjecture hypotheses.

## Formalization Notes

All main-text equations, propositions, and algorithmic identities in `arXiv:2507.23200v1` (`DFT_ZC_lmFH.tex`, Sections 1–4, Equations 1–13, Algorithm 1, and Figures 1–7) hold as stated under the paper's standing assumptions (`P` an odd prime, `1 ≤ u < P`, `u * u⁻¹ ≡ 1 (mod P)`). One intermediate algebraic step in Appendix A exhibits a sign discrepancy when the modular inverse representative `u⁻¹` is even, while both endpoints of Appendix A remain valid.

### 1. Appendix A Intermediate Exponent Substitution Modulo `P` vs. Modulo `2P`

- **Source location**: `DFT_ZC_lmFH.tex`, Appendix A ("DFT of ZC sequences with cyclic shift"), lines 264–271 (`arXiv:2507.23200v1`).
- **Statement in source**: Starting from Popović's cyclic-shift identity (Electronics Letters 46 (2010), 502–503, Eq. 11),
  \[
    F_u(k)
    = Z_u^*(u^{-1}k + T_s)\cdot Z_u(T_s)\cdot F_u(0)
    = e^{i\pi u\frac{(u^{-1}k + T_s)(u^{-1}k + T_s + 1)}{P}}\cdot e^{-i\pi u\frac{T_s(T_s + 1)}{P}}\cdot F_u(0),
  \]
  line 267 rewrites \(u(u^{-1}k + T_s)\) inside \(\exp\bigl(i\pi (\cdots)/P\bigr)\) as \(k + u T_s\), producing the intermediate lines (267–269):
  \[
    e^{i\pi\frac{(k + u T_s)(u^{-1}k + T_s + 1) - u(T_s^2 + T_s)}{P}}\cdot F_u(0)
    = e^{i\pi\frac{u^{-1}k^2 + 2 k T_s + k + u^{-1}k - u^{-1}k}{P}}\cdot F_u(0),
  \]
  and line 270 then substitutes \(k - u^{-1}k \mapsto 2\cdot \frac{P+1}{2}(1 - u^{-1})k\) inside \(\exp\bigl(i\pi (\cdots)/P\bigr)\) to reach the final expression
  \[
    e^{i\pi u^{-1}\frac{k(k + 1)}{P}}\cdot e^{i 2\pi\frac{\left(\frac{P+1}{2}(1 - u^{-1}) + T_s\right)k}{P}}\cdot F_u(0).
  \]
- **Mathematical note**: Because the denominator in \(\exp(i\pi A / P)\) is \(P\) rather than \(2P\), replacing an integer \(A\) requires congruence modulo \(2P\) (up to a factor of \((-1)^m\) when \(A' - A = m P\)). Writing \(u \cdot u^{-1} = 1 + m P\):
  1. Between lines 266 and 267, replacing \(u u^{-1} k\) by \(k\) changes the numerator by \(m P k (u^{-1} k + T_s + 1)\). When \(u^{-1}\) is odd, \(k(u^{-1} k + 1)\) is always even, so for \(T_s = 0\) this shift is a multiple of \(2P\); however, when the canonical modular inverse \(u^{-1} \in \{1, \dots, P - 1\}\) is **even** (so \(m\) is odd), taking \(T_s = 0\) and \(k = 1\) gives \(m P \cdot 1 \cdot (u^{-1} + 1) \equiv P \pmod{2P}\), flipping the sign of lines 267–269 by \(-1\).
  2. Between lines 269 and 270, replacing \((1 - u^{-1})k\) by \((P + 1)(1 - u^{-1})k\) adds \(P(1 - u^{-1})k\), which for even \(u^{-1}\) and \(k = 1\) shifts the numerator by another odd multiple of \(P\), introducing a second \((-1)\) factor that cancels the first and restores equality between the starting formula (lines 265–266) and the final formula (line 270, i.e., Equation 10).
- **Counterexample & amended theorem in Lean**:
  - `Papers.arxiv_2507_23200.appendixA_step2_counterexample` (`Papers/arxiv_2507_23200/LmFH.lean`) instantiates the standing domain at \(P = 3\) (odd prime, \(P \neq 2\)), \(u = 2 \in \{1, 2\}\), canonical inverse \(u^{-1} = 2 \in \{1, 2\}\) with \(u \cdot u^{-1} = 4 \equiv 1 \pmod{3}\), \(T_s = 0\), and \(k = 1\), proving \(F_u(0) \neq 0\) (`‖F_u(0)‖ = √3`), `exprStart = exprEnd`, and `exprMid1 = exprMid2 = exprMid3 = -exprStart ≠ exprStart`.
  - `Papers.arxiv_2507_23200.dft_zadoffChuShift_eq_beymeLeung`, `Papers.arxiv_2507_23200.popovic_shifted_dft_eq`, and `Papers.arxiv_2507_23200.appendixA_start_eq_eq10` (`Papers/arxiv_2507_23200/LmFH.lean`) prove Popović's cyclic-shift formula, Equation 10, and the exact equality between lines 265–266 and line 270 for **all** odd lengths \(P\), all \(u, u^{-1} \in \mathbb{Z}\) with \(u \cdot u^{-1} \equiv 1 \pmod{P}\) (regardless of the parity of \(u^{-1}\)), all \(T_s \in \mathbb{Z}\), and all \(k \in \mathbb{Z}\) by working modulo \(2P\) via the evenness of \(x(x + 1)\) (`Int.even_mul_succ_self`).

## Source & Attribution

- **Title**: *Efficient DFT of Zadoff-Chu Sequences using lmFH Pattern*
- **Author(s)**: Fanping Du
- **Copyright**: Copyright © 2025 Fanping Du (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.23200 (`arXiv:2507.23200v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Conventions

- **Axiomatic foundation**: Proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Canonical carriers**:
  - Discrete Fourier transforms on finite cyclic groups `ZMod P` via `ZMod.dft` (`𝓕`) and `ZMod.stdAddChar` from `Mathlib.Analysis.Fourier.ZMod`, together with the unnormalized inverse DFT `ZMod.unnormInvDFT` (`∑ k : ZMod N, Ψ k * exp(2π i n k / N) = N • 𝓕⁻ Ψ n`) and odd-length Zadoff–Chu DFT/Gauss-sum identities in `PaperLib.InformationTheory.Cazac.ZadoffChuDft`.
  - Canonical Zadoff–Chu sequences `ZMod.zadoffChu` from `PaperLib.InformationTheory.Cazac.ZadoffChu`, Generalized Quadratic Gauss Sums `GaussSum.genQuadGaussSum` from `PaperLib.NumberTheory.GaussSum.Basic`, Legendre symbols `legendreSym` from `Mathlib.NumberTheory.LegendreSymbol.Basic`, `2 × 2` reflection matrices `Matrix (Fin 2) (Fin 2) ℤ` from `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, and real arctangents `Real.arctan` from `Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan`.
- **Standing assumptions & conventions**:
  - Following Section 1 (`DFT_ZC_lmFH.tex`, lines 68–70 and 97–101), sequence length `P` is an odd prime (`[Fact p.Prime]` with `p ≠ 2`, since `P = 2` has even length where Zadoff–Chu sequences use the half-integer phase `π u n^2 / N` rather than `π u n(n + 1) / P`, and `2` is non-invertible modulo `2`), and root index `u` satisfies `p ∤ u` (`1 ≤ u < P`, with modular inverse `u * iu ≡ 1 [ZMOD p]`). Results in Section 2 that hold for arbitrary odd lengths `N` are proved at that broader odd-`N` generality as well.
  - Section 2.2 (`Eq. 9`) and Section 4 write the unnormalized inverse DFT `F_u^{-1}(k) = ∑_{n=0}^{P-1} Z_u(n) e^{i 2π n k / P}`, formalized via `ZMod.unnormInvDFT` (`= P • 𝓕⁻ (ZMod.zadoffChu P u 0)`).
  - Algorithm 1 (`Sec. 3.2`, line 204) explicitly computes unit-magnitude phase factors (`"Ignoring the magnitude"`), so multiplying `lmfhDftAlgoOutput` by `√P` recovers the exact DFT `F_u(k)` of `Eq. 13`.
  - Figures 1–6 illustrate the `(P, u) = (13, 3)` time-frequency graphs and reflection operations, formalized algebraically and verified on `(P, u) = (13, 3)` in `example_p13_u3_visual`; Figure 7 specifies the Algorithm 1 flowchart parameter formulas, formalized in `fermat_modInverse_chart`, `euler_legendre_chart`, and `example_p13_u3_algo`. No empirical benchmark plots exist in the source.

## Module Map

| File | Coverage in `arXiv:2507.23200v1` (`DFT_ZC_lmFH.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `PaperLib/InformationTheory/Cazac/ZadoffChuDft.lean` | Reusable odd-length Zadoff–Chu DFT, cyclic-shift DFT, unnormalized IDFT, and zero-bin Generalized Quadratic Gauss Sum evaluation | `ZMod.unnormInvDFT`, `ZMod.dft_zadoffChu_shift_odd`, `ZMod.dft_zadoffChu_odd`, `ZMod.unnormInvDFT_zadoffChu_shift_odd`, `ZMod.etaSign`, `ZMod.dft_zadoffChu_zero_odd`, `ZMod.dft_zadoffChu_zero_prime`, `ZMod.dft_zadoffChu_zero_prime_exp` |
| `Papers/arxiv_2507_23200/LmFH.lean` | Sections 1–2 (`Eq. 1–10`, `Fig. 1–6`) and Appendix A | `lmfhSymbol`, `mfhFreqShift`, `lmfhSymbolShift`, `lmfhSymbolShiftOffset`, `lmfhSymbol_eq_star_zadoffChu`, `lmfhSymbol_neg_eq_zadoffChu`, `dft_eq_beymeLeung`, `dft_eq_lmfhSymbolShift`, `dft_eq_lmfhSymbolShiftOffset`, `dft_eq_lmfhSymbolShiftOffset_neg`, `dftFlipMatrix`, `idftFlipMatrix`, `freqAxisFlipMatrix`, `visual_dft_slope_congr`, `visual_dft_first_freq_shift`, `dft_eq_dual_zadoffChu`, `unnormInvDFT_eq_idft_zc`, `dft_idft_freqShift_sub`, `dft_zadoffChuShift_eq_beymeLeung`, `popovic_shifted_dft_eq`, `appendixA_start_eq_eq10`, `appendixA_step2_counterexample`, `example_p13_u3_visual` |
| `Papers/arxiv_2507_23200/FastDftAlgorithm.lean` | Sections 3–4 (`Eq. 11–13`, `Algo. 1`, `Fig. 7`, CORDIC angles, unified DFT/IDFT) | `quasiPhaseOffset`, `dft_zero_eq_gqgs`, `legendreSym_half_mul_eq_two_mul`, `dft_zero_eq_gqgs_phase_chain`, `dft_zero_eq_quasiPhaseOffset`, `dft_zadoffChuShift_lmfh`, `realMod`, `algoFreq`, `algoPhase`, `lmfhDftAlgoWithShift`, `lmfhDftAlgoOutput`, `lmfhDftAlgoOutput_mul_sqrt_eq_dft`, `fermat_modInverse_chart`, `euler_legendre_chart`, `algoOpCounts_eq`, `cordicNormalizedAngle`, `exp_phase_div_cordic_step`, `lmfhDftAlgoWithShift_dft_mul_sqrt`, `lmfhDftAlgoWithShift_idft_mul_sqrt`, `example_p13_u3_algo` |
| `Papers/arxiv_2507_23200.lean` | Top-level paper umbrella | Exports `Papers.arxiv_2507_23200.LmFH` and `Papers.arxiv_2507_23200.FastDftAlgorithm` |
