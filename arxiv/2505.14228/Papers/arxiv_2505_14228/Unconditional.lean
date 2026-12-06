module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramūnas Garunkštis, Athanasios Sourmelidis,
   Jörn Steuding, "The Lindelöf Hypothesis for Zeta Zero Ordinates", arXiv:2505.14228 (v1),
   https://arxiv.org/abs/2505.14228, DOI: https://doi.org/10.1007/s11139-025-01208-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2505_14228.ConditionalBounds

import PaperLib.NumberTheory.LSeries.RiemannHypothesis

/-!
# Unconditional Headline Corollaries via the Classical Riemann Hypothesis

This leaf module discharges the explicit `(hRH : RiemannHypothesis)` hypothesis from the nine
classical-RH conditional theorems of `Papers.arxiv_2505_14228` (`Defs.lean`, `ContourDecomp.lean`,
and `ConditionalBounds.lean`) by applying `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` from
`PaperLib.NumberTheory.LSeries.RiemannHypothesis` (the classical Riemann hypothesis for
`riemannZeta`, formally proved in Lean 4 by Levent Alpöge, Nov 20, 2026,
`https://alpo.ge/remark.pdf`).

All nine original 0-axiom conditional companions remain intact under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) in their respective modules, and every other theorem,
disproof, and equivalence in `Papers.arxiv_2505_14228` — including
`ZetaZeroOrdinateLindelofHypothesis` and Theorem 3 (`theorem3_order_equivalence`) — remains
strictly under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_14228.shiftedZetaZeroSum_eq_zetaZeroOrdDyadicSum`
* `Papers.arxiv_2505_14228.exists_norm_zetaZeroOrdDyadicSum_le_small_tau_unrestricted`
* `Papers.arxiv_2505_14228.exists_norm_zetaZeroOrdDyadicSum_le_small_tau`
* `Papers.arxiv_2505_14228.exists_norm_zetaZeroOrdDyadicSum_le_large_tau`
* `Papers.arxiv_2505_14228.exists_threshold_norm_zetaZeroOrdDyadicSum_le_large_tau`
* `Papers.arxiv_2505_14228.norm_zetaZeroOrdDyadicSum_le_rpow_eventually_isLittleO`
* `Papers.arxiv_2505_14228.exists_littleO_exponent_zetaZeroOrdDyadicSum`
* `Papers.arxiv_2505_14228.corollary1`
* `Papers.arxiv_2505_14228.corollary1_overlap_compatible_unconditional`

## Source correspondence

- `arXiv_version.tex` (`arXiv:2505.14228v1`):
  - Section 1, line 133 (`"unconditionally first and then assume RH."`).
  - Section 1, Corollary 1 (lines 153–162: `"On the Riemann hypothesis we have that"`).
-/

public section

namespace Papers.arxiv_2505_14228

open Asymptotics Filter Topology

/-- Binder-free specialization of `shiftedZetaZeroSum_eq_zetaZeroOrdDyadicSum_of_rh` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (classical `RH`, Levent Alpöge, Nov 20, 2026,
`https://alpo.ge/remark.pdf`): `shiftedZetaZeroSum x y τ = zetaZeroOrdDyadicSum x y τ`. -/
theorem shiftedZetaZeroSum_eq_zetaZeroOrdDyadicSum (x y τ : ℝ) :
    shiftedZetaZeroSum x y τ = zetaZeroOrdDyadicSum x y τ :=
  shiftedZetaZeroSum_eq_zetaZeroOrdDyadicSum_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero x y τ

/-- Binder-free specialization of `exists_norm_zetaZeroOrdDyadicSum_le_of_rh_small_tau_unrestricted`
(Corollary 1, Part 1) via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (classical `RH`,
Levent Alpöge, Nov 20, 2026, `https://alpo.ge/remark.pdf`). -/
theorem exists_norm_zetaZeroOrdDyadicSum_le_small_tau_unrestricted
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x τ : ℝ,
      1 ≤ |τ| → |τ| ≤ c * x * Real.log 2 →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤
          C * (x * Real.log x / |τ| + (Real.log x) ^ 2) :=
  exists_norm_zetaZeroOrdDyadicSum_le_of_rh_small_tau_unrestricted
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hc0 hc1

/-- Binder-free specialization of `exists_norm_zetaZeroOrdDyadicSum_le_of_rh_small_tau`
(Corollary 1, Part 1, restricted to `2 ≤ x`) via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (classical `RH`, Levent Alpöge, Nov 20, 2026,
`https://alpo.ge/remark.pdf`). -/
theorem exists_norm_zetaZeroOrdDyadicSum_le_small_tau
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x τ : ℝ,
      2 ≤ x → 1 ≤ |τ| → |τ| ≤ c * x * Real.log 2 →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤
          C * (x * Real.log x / |τ| + (Real.log x) ^ 2) :=
  exists_norm_zetaZeroOrdDyadicSum_le_of_rh_small_tau
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hc0 hc1

/-- Binder-free specialization of `exists_norm_zetaZeroOrdDyadicSum_le_of_rh_large_tau`
(Corollary 1, Part 2, uniform `(ε, δ)` form) via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`
(classical `RH`, Levent Alpöge, Nov 20, 2026, `https://alpo.ge/remark.pdf`). -/
theorem exists_norm_zetaZeroOrdDyadicSum_le_large_tau
    {c : ℝ} (hc0 : 0 < c) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ x τ : ℝ,
      2 ≤ x → c * x * Real.log 2 ≤ |τ| → |τ| ≤ δ * x * Real.log x →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤ C * x ^ (1 / 2 + ε) :=
  exists_norm_zetaZeroOrdDyadicSum_le_of_rh_large_tau
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hc0 ε hε

/-- Binder-free specialization of `exists_threshold_norm_zetaZeroOrdDyadicSum_le_of_rh_large_tau`
(Corollary 1, Part 2, threshold form) via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`
(classical `RH`, Levent Alpöge, Nov 20, 2026, `https://alpo.ge/remark.pdf`). -/
theorem exists_threshold_norm_zetaZeroOrdDyadicSum_le_large_tau
    {c : ℝ} (hc0 : 0 < c) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ X₀ : ℝ, 0 < δ ∧ 2 ≤ X₀ ∧ ∀ x τ : ℝ,
      X₀ ≤ x → c * x * Real.log 2 ≤ |τ| → |τ| ≤ δ * x * Real.log x →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤ x ^ (1 / 2 + ε) :=
  exists_threshold_norm_zetaZeroOrdDyadicSum_le_of_rh_large_tau
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hc0 ε hε

/-- Binder-free specialization of `norm_zetaZeroOrdDyadicSum_le_rpow_eventually_of_rh_isLittleO`
(Corollary 1, Part 2, filter / `IsLittleO` form) via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (classical `RH`, Levent Alpöge, Nov 20, 2026,
`https://alpo.ge/remark.pdf`). -/
theorem norm_zetaZeroOrdDyadicSum_le_rpow_eventually_isLittleO
    {c : ℝ} (hc0 : 0 < c) {τ : ℝ → ℝ}
    (hτ_lo : ∀ᶠ x in atTop, c * x * Real.log 2 ≤ |τ x|)
    (hτ_hi : τ =o[atTop] fun x ↦ x * Real.log x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
      ‖zetaZeroOrdDyadicSum x (2 * x) (τ x)‖ ≤ x ^ (1 / 2 + ε) :=
  norm_zetaZeroOrdDyadicSum_le_rpow_eventually_of_rh_isLittleO
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hc0 hτ_lo hτ_hi

/-- Binder-free specialization of `exists_littleO_exponent_zetaZeroOrdDyadicSum_of_rh`
(Corollary 1, Part 2, explicit `x ^ (1 / 2 + o(1))` exponent form) via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (classical `RH`, Levent Alpöge, Nov 20, 2026,
`https://alpo.ge/remark.pdf`). -/
theorem exists_littleO_exponent_zetaZeroOrdDyadicSum
    {c : ℝ} (hc0 : 0 < c) {τ : ℝ → ℝ}
    (hτ_lo : ∀ᶠ x in atTop, c * x * Real.log 2 ≤ |τ x|)
    (hτ_hi : τ =o[atTop] fun x ↦ x * Real.log x) :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ x in atTop, ‖zetaZeroOrdDyadicSum x (2 * x) (τ x)‖ ≤ x ^ (1 / 2 + η x) :=
  exists_littleO_exponent_zetaZeroOrdDyadicSum_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hc0 hτ_lo hτ_hi

/-- Combined Corollary 1 (`arXiv:2505.14228v1`, Section 1, lines 153–162) with the
classical `RiemannHypothesis` discharged via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`
(Levent Alpöge, Nov 20, 2026, `https://alpo.ge/remark.pdf`). See `corollary1_conditional` for the
explicit 0-axiom conditional companion proved under standard Lean axioms. -/
theorem corollary1
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ x τ : ℝ,
      2 ≤ x → 1 ≤ |τ| → |τ| ≤ c * x * Real.log 2 →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤
          C₁ * (x * Real.log x / |τ| + (Real.log x) ^ 2)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ C₂ : ℝ, 0 < δ ∧ 0 < C₂ ∧ ∀ x τ : ℝ,
      2 ≤ x → c * x * Real.log 2 ≤ |τ| → |τ| ≤ δ * x * Real.log x →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤ C₂ * x ^ (1 / 2 + ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ X₀ : ℝ, 0 < δ ∧ 2 ≤ X₀ ∧ ∀ x τ : ℝ,
      X₀ ≤ x → c * x * Real.log 2 ≤ |τ| → |τ| ≤ δ * x * Real.log x →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤ x ^ (1 / 2 + ε)) :=
  corollary1_conditional PaperLib.RiemannZeta.re_eq_half_of_eq_zero hc0 hc1

/-- Binder-free specialization of `corollary1_overlap_compatible` at `|τ| = c * x * log 2` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (classical `RH`, Levent Alpöge, Nov 20, 2026,
`https://alpo.ge/remark.pdf`). -/
theorem corollary1_overlap_compatible_unconditional
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧
      (∀ x τ : ℝ, X₀ ≤ x → |τ| = c * x * Real.log 2 →
        2 ≤ x ∧ 1 ≤ |τ| ∧ |τ| ≤ c * x * Real.log 2 ∧ |τ| ≤ δ * x * Real.log x ∧
        x * Real.log x / |τ| + (Real.log x) ^ 2 ≤
          (1 / (c * (Real.log 2) ^ 2) + 1) * (Real.log x) ^ 2) ∧
      (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ x τ : ℝ, X₀ ≤ x → |τ| = c * x * Real.log 2 →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤ C₁ * (Real.log x) ^ 2) :=
  corollary1_overlap_compatible PaperLib.RiemannZeta.re_eq_half_of_eq_zero hc0 hc1 hδ

end Papers.arxiv_2505_14228
