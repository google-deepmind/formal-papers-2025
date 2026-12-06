module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Lodone, "Phase variation and
   angular momentum of the Riemann, and, Dirichlet Xi functions", arXiv:2501.10826 (v1),
   https://arxiv.org/abs/2501.10826. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Papers.arxiv_2501_10826.HadamardPartialFraction
public import Papers.arxiv_2501_10826.ModulusMonotonicity

import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Angular Momentum Equivalences for RH and GRH

Formalizes Section 3.1 (`\label{3rdLemma}`, Eq. `(3.1)` `\label{EQ1}`), Section 3.2
(`\label{AngMomEquTh}`, Eqs. `(3.5)–(3.6)` `\label{AngMomPolinomioNbis}`,
`\label{VarFaseSeOffCLine}`), and the Section 3.3 modulus-monotonicity equivalences for
$\xi(s)$ and $\xi(s, \chi_{\mathrm{primitive}})$ of Giovanni Lodone, *"Phase variation and
angular momentum of the Riemann, and, Dirichlet Xi functions"* (`arXiv:2501.10826v1`).

## Main declarations

- `Papers.arxiv_2501_10826.sign_angularMomentum_riemannXi_of_riemannHypothesis`,
  `Papers.arxiv_2501_10826.sign_angularMomentum_completedXi_of_riemannHypothesis`,
  `Papers.arxiv_2501_10826.sign_angularMomentum_completedXi_of_generalizedRiemannHypothesis`:
  **Third Lemma on angular momentum** (`\label{3rdLemma}`, Eq. `(3.1)`).
- `Papers.arxiv_2501_10826.angularMomentum_riemannXi_eq_pole_add_tsum`,
  `Papers.arxiv_2501_10826.hasDerivAt_arctan_riemannXi_eq_pole_add_tsum`,
  `Papers.arxiv_2501_10826.angularMomentum_completedXi_eq_pole_add_tsum`,
  `Papers.arxiv_2501_10826.hasDerivAt_arctan_completedXi_eq_pole_add_tsum`:
  pole-isolated Hadamard decompositions (Eqs. `(3.5)–(3.6)`).
- `Papers.arxiv_2501_10826.riemannHypothesis_of_sign_angularMomentum_riemannXi`,
  `Papers.arxiv_2501_10826.dirichletRiemannHypothesis_of_sign_angularMomentum_completedXi`:
  **Fourth Lemma on angular momentum** (`\label{AngMomEquTh}`).
- `Papers.arxiv_2501_10826.riemannHypothesis_iff_sign_angularMomentum_riemannXi`,
  `Papers.arxiv_2501_10826.riemannHypothesis_iff_sign_angularMomentum_riemannXi_strip`,
  `Papers.arxiv_2501_10826.dirichletRiemannHypothesis_iff_sign_angularMomentum_completedXi`,
  `Papers.arxiv_2501_10826.dirichletRiemannHypothesis_iff_sign_angularMomentum_completedXi_strip`,
  `Papers.arxiv_2501_10826.generalizedRiemannHypothesis_iff_sign_angularMomentum`,
  `Papers.arxiv_2501_10826.generalizedRiemannHypothesis_iff_sign_angularMomentum_strip`:
  angular-momentum sign equivalences for RH and GRH.
- `Papers.arxiv_2501_10826.riemannHypothesis_iff_strictMono_norm_riemannXi`,
  `Papers.arxiv_2501_10826.riemannHypothesis_iff_strictMono_norm_riemannXi_Icc`,
  `Papers.arxiv_2501_10826.dirichletRiemannHypothesis_iff_strictMono_norm_completedXi`,
  `Papers.arxiv_2501_10826.dirichletRiemannHypothesis_iff_strictMono_norm_completedXi_Icc`,
  `Papers.arxiv_2501_10826.generalizedRiemannHypothesis_iff_strictMono_norm_completedXi`:
  modulus-monotonicity equivalences across the critical strip for RH and GRH (Section 3.3).

## Source correspondence

- `AngMomPaper18Gen25-v1.tex`:
  - Subsection `\label{3rdLemma}`, Eq. `(3.1)` (`\label{EQ1}`):
    `sign_angularMomentum_riemannXi_of_riemannHypothesis`,
    `sign_angularMomentum_completedXi_of_riemannHypothesis`,
    `sign_angularMomentum_completedXi_of_generalizedRiemannHypothesis`.
  - Subsection `\label{AngMomEquTh}`, Eqs. `(3.5)–(3.6)` (`\label{AngMomPolinomioNbis}`,
    `\label{VarFaseSeOffCLine}`):
    `angularMomentum_riemannXi_eq_pole_add_tsum`,
    `hasDerivAt_arctan_riemannXi_eq_pole_add_tsum`,
    `angularMomentum_completedXi_eq_pole_add_tsum`,
    `hasDerivAt_arctan_completedXi_eq_pole_add_tsum`,
    `riemannHypothesis_of_sign_angularMomentum_riemannXi`,
    `dirichletRiemannHypothesis_of_sign_angularMomentum_completedXi`,
    `riemannHypothesis_iff_sign_angularMomentum_riemannXi`,
    `dirichletRiemannHypothesis_iff_sign_angularMomentum_completedXi`,
    `generalizedRiemannHypothesis_iff_sign_angularMomentum`.
  - Subsection 3.3:
    `riemannHypothesis_iff_strictMono_norm_riemannXi`,
    `riemannHypothesis_iff_strictMono_norm_riemannXi_Icc`,
    `dirichletRiemannHypothesis_iff_strictMono_norm_completedXi`,
    `dirichletRiemannHypothesis_iff_strictMono_norm_completedXi_Icc`,
    `generalizedRiemannHypothesis_iff_strictMono_norm_completedXi`.
-/

public section

open Complex Real Filter Topology Set
open scoped ComplexConjugate BigOperators

namespace Papers.arxiv_2501_10826

/-! ### 1. Third Lemma on Angular Momentum (`\label{3rdLemma}`, Eq. `(3.1)`) -/

private lemma sign_angularMomentum_of_criticalLine_zeros
    {f : ℂ → ℂ} {m : ℂ → ℕ}
    (hm_pos_iff : ∀ ρ : ℂ, 0 < m ρ ↔ f ρ = 0)
    (hcrit : ∀ ρ : ℂ, f ρ = 0 → ρ.re = 1 / 2)
    (hex : ∃ ρ₀ : ℂ, 0 < m ρ₀)
    (hzero_line : ∀ t : ℝ, angularMomentum f t 0 = 0)
    (hsum_eq : ∀ t ε : ℝ, f (stripPoint t ε) ≠ 0 →
      Summable (fun ρ : ℂ ↦ (m ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2)) ∧
        angularMomentum f t ε = ‖f (stripPoint t ε)‖ ^ 2 *
          ∑' ρ : ℂ, (m ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2))
    (t ε : ℝ) :
    Real.sign (angularMomentum f t ε) = Real.sign ε := by
  rcases lt_trichotomy ε 0 with hε_neg | rfl | hε_pos
  · have hne : f (stripPoint t ε) ≠ 0 := by
      intro h0
      have hre := hcrit _ h0
      rw [stripPoint_re] at hre
      linarith
    obtain ⟨hsum, heq⟩ := hsum_eq t ε hne
    have hterm_nonpos : ∀ ρ : ℂ,
        (m ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2) ≤ 0 := by
      intro ρ
      rcases Nat.eq_zero_or_pos (m ρ) with hm0 | hm_pos
      · simp [hm0]
      · have hre : ρ.re = 1 / 2 := hcrit ρ ((hm_pos_iff ρ).mp hm_pos)
        have hnum : 1 / 2 + ε - ρ.re < 0 := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
          (div_nonpos_of_nonpos_of_nonneg hnum.le (sq_nonneg _))
    obtain ⟨ρ₀, hρ₀⟩ := hex
    have hρ₀_ne : ρ₀ ≠ stripPoint t ε := by
      intro h
      have hre := congrArg Complex.re h
      rw [hcrit ρ₀ ((hm_pos_iff ρ₀).mp hρ₀), stripPoint_re] at hre
      linarith
    have hterm_neg :
        (m ρ₀ : ℝ) * ((1 / 2 + ε - ρ₀.re) / ‖ρ₀ - stripPoint t ε‖ ^ 2) < 0 := by
      have hre : ρ₀.re = 1 / 2 := hcrit ρ₀ ((hm_pos_iff ρ₀).mp hρ₀)
      have hnum : 1 / 2 + ε - ρ₀.re < 0 := by linarith
      have hden : 0 < ‖ρ₀ - stripPoint t ε‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hρ₀_ne))
      exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hρ₀) (div_neg_of_neg_of_pos hnum hden)
    have htsum_neg :
        ∑' ρ : ℂ, (m ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2) < 0 := by
      have hpos_neg :
          0 < ∑' ρ : ℂ, -((m ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2)) :=
        hsum.neg.tsum_pos (fun ρ ↦ neg_nonneg.mpr (hterm_nonpos ρ)) ρ₀ (neg_pos.mpr hterm_neg)
      rw [tsum_neg] at hpos_neg
      linarith
    have hnorm_pos : 0 < ‖f (stripPoint t ε)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hang_neg : angularMomentum f t ε < 0 := by
      rw [heq]
      exact mul_neg_of_pos_of_neg hnorm_pos htsum_neg
    rw [Real.sign_of_neg hang_neg, Real.sign_of_neg hε_neg]
  · rw [hzero_line t, Real.sign_zero]
  · have hne : f (stripPoint t ε) ≠ 0 := by
      intro h0
      have hre := hcrit _ h0
      rw [stripPoint_re] at hre
      linarith
    obtain ⟨hsum, heq⟩ := hsum_eq t ε hne
    have hterm_nonneg : ∀ ρ : ℂ,
        0 ≤ (m ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2) := by
      intro ρ
      rcases Nat.eq_zero_or_pos (m ρ) with hm0 | hm_pos
      · simp [hm0]
      · have hre : ρ.re = 1 / 2 := hcrit ρ ((hm_pos_iff ρ).mp hm_pos)
        have hnum : 0 < 1 / 2 + ε - ρ.re := by linarith
        exact mul_nonneg (Nat.cast_nonneg _)
          (div_nonneg hnum.le (sq_nonneg _))
    obtain ⟨ρ₀, hρ₀⟩ := hex
    have hρ₀_ne : ρ₀ ≠ stripPoint t ε := by
      intro h
      have hre := congrArg Complex.re h
      rw [hcrit ρ₀ ((hm_pos_iff ρ₀).mp hρ₀), stripPoint_re] at hre
      linarith
    have hterm_pos :
        0 < (m ρ₀ : ℝ) * ((1 / 2 + ε - ρ₀.re) / ‖ρ₀ - stripPoint t ε‖ ^ 2) := by
      have hre : ρ₀.re = 1 / 2 := hcrit ρ₀ ((hm_pos_iff ρ₀).mp hρ₀)
      have hnum : 0 < 1 / 2 + ε - ρ₀.re := by linarith
      have hden : 0 < ‖ρ₀ - stripPoint t ε‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hρ₀_ne))
      exact mul_pos (Nat.cast_pos.mpr hρ₀) (div_pos hnum hden)
    have htsum_pos :
        0 < ∑' ρ : ℂ, (m ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2) :=
      hsum.tsum_pos hterm_nonneg ρ₀ hterm_pos
    have hnorm_pos : 0 < ‖f (stripPoint t ε)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hang_pos : 0 < angularMomentum f t ε := by
      rw [heq]
      exact mul_pos hnorm_pos htsum_pos
    rw [Real.sign_of_pos hang_pos, Real.sign_of_pos hε_pos]

private lemma riemannXi_re_eq_half_of_riemannHypothesis (hRH : RiemannHypothesis) {ρ : ℂ}
    (hρ : riemannXi ρ = 0) : ρ.re = 1 / 2 := by
  have hstrip := re_mem_Ioo_of_riemannXi_eq_zero hρ
  have hζ := (riemannXi_eq_zero_iff_riemannZeta_eq_zero hstrip.1 hstrip.2).mp hρ
  exact (riemannHypothesis_iff_strip.mp hRH) ρ hstrip.1 hstrip.2 hζ

private lemma completedXi_re_eq_half_of_riemannHypothesis {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    (hRH : χ.RiemannHypothesis) {ρ : ℂ} (hρ : χ.completedXi ρ = 0) :
    ρ.re = 1 / 2 := by
  have hm : 0 < dirichletXiZeroMult χ ρ := (dirichletXiZeroMult_pos_iff hne ρ).mpr hρ
  have hstrip := re_mem_Ioo_of_dirichletXiZeroMult_pos hχ hne hm
  have hΓ : Complex.Gamma ((ρ + (χ.parity : ℂ)) / 2) ≠ 0 := by
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    simp only [div_ofNat_re, add_re, natCast_re]
    have hp : (0 : ℝ) ≤ (χ.parity : ℝ) := Nat.cast_nonneg _
    linarith [hstrip.1]
  have hq_ne : ((q : ℂ) / Real.pi) ^ ((ρ + (χ.parity : ℂ)) / 2) ≠ 0 := by
    refine Complex.cpow_ne_zero_iff.mpr (Or.inl ?_)
    exact div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne q))
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [DirichletCharacter.completedXi_eq_div_pi_cpow_mul_Gamma_mul_LFunction χ hΓ] at hρ
  have hL : χ.LFunction ρ = 0 :=
    (mul_eq_zero.mp hρ).resolve_left (mul_ne_zero hq_ne hΓ)
  exact (DirichletCharacter.riemannHypothesis_iff χ).mp hRH ρ hstrip.1 hstrip.2 hL

/-- **Third Lemma on angular momentum for $\xi(s)$** (`\label{3rdLemma}`, Eq. `(3.1)`):
under the Riemann Hypothesis, $\mathrm{sign}(\mathcal{L}[\xi](t, \varepsilon)) =
\mathrm{sign}(\varepsilon)$ for all $t, \varepsilon \in \mathbb{R}$. -/
theorem sign_angularMomentum_riemannXi_of_riemannHypothesis (hRH : RiemannHypothesis)
    (t ε : ℝ) :
    Real.sign (angularMomentum riemannXi t ε) = Real.sign ε :=
  sign_angularMomentum_of_criticalLine_zeros
    xiZeroMult_pos_iff
    (fun _ hρ ↦ riemannXi_re_eq_half_of_riemannHypothesis hRH hρ)
    (by obtain ⟨ρ₀, _, _, hρ₀⟩ := exists_riemannXi_zero_and_mult_pos; exact ⟨ρ₀, hρ₀⟩)
    angularMomentum_riemannXi_zero
    (fun t' ε' hne ↦ ⟨summable_angularMomentum_riemannXi hne,
      angularMomentum_riemannXi_eq_tsum hne⟩)
    t ε

/-- **Third Lemma on angular momentum for $\xi(s, \chi)$** (`\label{3rdLemma}`, Eq. `(3.1)`):
for every nonprincipal primitive Dirichlet character $\chi$, if $\chi$ satisfies the Riemann
Hypothesis, then $\mathrm{sign}(\mathcal{L}[\xi(\cdot, \chi)](t, \varepsilon)) =
\mathrm{sign}(\varepsilon)$ for all $t, \varepsilon \in \mathbb{R}$. -/
theorem sign_angularMomentum_completedXi_of_riemannHypothesis {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    (hRH : χ.RiemannHypothesis) (t ε : ℝ) :
    Real.sign (angularMomentum χ.completedXi t ε) = Real.sign ε :=
  sign_angularMomentum_of_criticalLine_zeros
    (dirichletXiZeroMult_pos_iff hne)
    (fun _ hρ ↦ completedXi_re_eq_half_of_riemannHypothesis hχ hne hRH hρ)
    (by obtain ⟨ρ₀, _, _, hρ₀⟩ := exists_dirichletXi_zero_and_mult_pos χ hχ hne
        exact ⟨ρ₀, hρ₀⟩)
    (angularMomentum_completedXi_zero hχ)
    (fun t' ε' hne' ↦ ⟨summable_angularMomentum_completedXi hχ hne hne',
      angularMomentum_completedXi_eq_tsum hχ hne hne'⟩)
    t ε

/-- **Third Lemma on angular momentum under GRH** (`\label{3rdLemma}`, Eq. `(3.1)`): under the
Generalized Riemann Hypothesis, $\mathrm{sign}(\mathcal{L}[\xi(\cdot, \chi)](t, \varepsilon)) =
\mathrm{sign}(\varepsilon)$ holds for every nonprincipal primitive Dirichlet character $\chi$
and all $t, \varepsilon \in \mathbb{R}$. -/
theorem sign_angularMomentum_completedXi_of_generalizedRiemannHypothesis
    (hGRH : GeneralizedRiemannHypothesis) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (t ε : ℝ) :
    Real.sign (angularMomentum χ.completedXi t ε) = Real.sign ε :=
  sign_angularMomentum_completedXi_of_riemannHypothesis hχ hne (hGRH.dirichlet χ) t ε

/-! ### 2. Pole-Isolated Decomposition (Eqs. `(3.5)–(3.6)`) and Fourth Lemma -/

private lemma tsum_split_pole {α : Type*} [DecidableEq α] {g : α → ℝ} (hg : Summable g)
    (a : α) :
    ∑' x : α, g x = g a + ∑' x : α, (if x = a then 0 else g x) := by
  have h1 : (fun x : α ↦ g x) = fun x : α ↦ (if x = a then g a else 0) +
      (if x = a then 0 else g x) := by
    funext x
    by_cases hxa : x = a <;> simp [hxa]
  have hs1 : Summable (fun x : α ↦ if x = a then g a else (0 : ℝ)) :=
    (hasSum_single a (fun b hb ↦ by simp [hb])).summable
  have hs2 : Summable (fun x : α ↦ if x = a then (0 : ℝ) else g x) := by
    have heq : (fun x : α ↦ if x = a then (0 : ℝ) else g x) =
        fun x : α ↦ g x - (if x = a then g a else 0) := by
      funext x
      by_cases hxa : x = a <;> simp [hxa]
    rw [heq]
    exact hg.sub hs1
  conv_lhs => rw [h1]
  rw [hs1.tsum_add hs2, tsum_ite_eq]

/-- **Pole-isolated angular-momentum expansion for $\xi(s)$** (`\label{AngMomPolinomioNbis}`,
Eq. `(3.5)`): splitting out a zero $\rho^* = \frac{1}{2} + \varepsilon^* + i t^*$,
$$\mathcal{L}[\xi](t, \varepsilon) = \|\xi(s)\|^2\left(
m(\rho^*)\frac{\varepsilon - \varepsilon^*}{\|\rho^* - s\|^2}
+ \sum_{\rho \ne \rho^*} m(\rho)\frac{\frac{1}{2} + \varepsilon - \mathrm{Re}\,\rho}{\|\rho - s\|^2}
\right).$$ -/
theorem angularMomentum_riemannXi_eq_pole_add_tsum (ρ_star : ℂ) {t ε : ℝ}
    (hxi : riemannXi (stripPoint t ε) ≠ 0) :
    angularMomentum riemannXi t ε =
      ‖riemannXi (stripPoint t ε)‖ ^ 2 *
        ((xiZeroMult ρ_star : ℝ) *
            ((ε - (ρ_star.re - 1 / 2)) / ‖ρ_star - stripPoint t ε‖ ^ 2) +
          ∑' ρ : ℂ, if ρ = ρ_star then 0 else
            (xiZeroMult ρ : ℝ) *
              ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2)) := by
  classical
  rw [angularMomentum_riemannXi_eq_tsum hxi,
    tsum_split_pole (summable_angularMomentum_riemannXi hxi) ρ_star]
  congr 2
  ring

/-- **Pole-isolated phase-derivative identity for $\xi(s)$** (`\label{VarFaseSeOffCLine}`,
Eq. `(3.6)`): wherever $\mathrm{Re}\,\xi(s) \ne 0$,
$$\frac{\partial}{\partial t}\arctan\!\left(\frac{\mathrm{Im}\,\xi(s)}{\mathrm{Re}\,\xi(s)}\right)
= m(\rho^*)\frac{\varepsilon - \varepsilon^*}{\|\rho^* - s\|^2}
+ \sum_{\rho \ne \rho^*} m(\rho)
  \frac{\frac{1}{2} + \varepsilon - \mathrm{Re}\,\rho}{\|\rho - s\|^2}.$$ -/
theorem hasDerivAt_arctan_riemannXi_eq_pole_add_tsum (ρ_star : ℂ) {t ε : ℝ}
    (hre : (riemannXi (stripPoint t ε)).re ≠ 0) :
    HasDerivAt
      (fun τ : ℝ ↦ Real.arctan ((riemannXi (stripPoint τ ε)).im /
        (riemannXi (stripPoint τ ε)).re))
      ((xiZeroMult ρ_star : ℝ) *
          ((ε - (ρ_star.re - 1 / 2)) / ‖ρ_star - stripPoint t ε‖ ^ 2) +
        ∑' ρ : ℂ, if ρ = ρ_star then 0 else
          (xiZeroMult ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2)) t := by
  have hd : DifferentiableAt ℝ (fun τ : ℝ ↦ riemannXi (stripPoint τ ε)) t := by
    have h1 := HasDerivAt.scomp t (differentiable_riemannXi (stripPoint t ε)).hasDerivAt
      (hasDerivAt_stripPoint_fst t ε)
    exact h1.differentiableAt
  have hxi : riemannXi (stripPoint t ε) ≠ 0 := fun h0 ↦ hre (by simp [h0])
  have hnorm_ne : ‖riemannXi (stripPoint t ε)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hxi)
  refine (hasDerivAt_arctan_im_div_re hd hre).congr_deriv ?_
  rw [angularMomentum_riemannXi_eq_pole_add_tsum ρ_star hxi,
    mul_div_cancel_left₀ _ hnorm_ne]

/-- **Pole-isolated angular-momentum expansion for $\xi(s, \chi)$**
(`\label{AngMomPolinomioNbis}`, Eq. `(3.5)`). -/
theorem angularMomentum_completedXi_eq_pole_add_tsum {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ρ_star : ℂ) {t ε : ℝ}
    (hxi : χ.completedXi (stripPoint t ε) ≠ 0) :
    angularMomentum χ.completedXi t ε =
      ‖χ.completedXi (stripPoint t ε)‖ ^ 2 *
        ((dirichletXiZeroMult χ ρ_star : ℝ) *
            ((ε - (ρ_star.re - 1 / 2)) / ‖ρ_star - stripPoint t ε‖ ^ 2) +
          ∑' ρ : ℂ, if ρ = ρ_star then 0 else
            (dirichletXiZeroMult χ ρ : ℝ) *
              ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2)) := by
  classical
  rw [angularMomentum_completedXi_eq_tsum hχ hne hxi,
    tsum_split_pole (summable_angularMomentum_completedXi hχ hne hxi) ρ_star]
  congr 2
  ring

/-- **Pole-isolated phase-derivative identity for $\xi(s, \chi)$**
(`\label{VarFaseSeOffCLine}`, Eq. `(3.6)`). -/
theorem hasDerivAt_arctan_completedXi_eq_pole_add_tsum {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ρ_star : ℂ) {t ε : ℝ}
    (hre : (χ.completedXi (stripPoint t ε)).re ≠ 0) :
    HasDerivAt
      (fun τ : ℝ ↦ Real.arctan ((χ.completedXi (stripPoint τ ε)).im /
        (χ.completedXi (stripPoint τ ε)).re))
      ((dirichletXiZeroMult χ ρ_star : ℝ) *
          ((ε - (ρ_star.re - 1 / 2)) / ‖ρ_star - stripPoint t ε‖ ^ 2) +
        ∑' ρ : ℂ, if ρ = ρ_star then 0 else
          (dirichletXiZeroMult χ ρ : ℝ) *
            ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2)) t := by
  have hd : DifferentiableAt ℝ (fun τ : ℝ ↦ χ.completedXi (stripPoint τ ε)) t := by
    have h1 := HasDerivAt.scomp t
      ((DirichletCharacter.differentiable_completedXi hne) (stripPoint t ε)).hasDerivAt
      (hasDerivAt_stripPoint_fst t ε)
    exact h1.differentiableAt
  have hxi : χ.completedXi (stripPoint t ε) ≠ 0 := fun h0 ↦ hre (by simp [h0])
  have hnorm_ne : ‖χ.completedXi (stripPoint t ε)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hxi)
  refine (hasDerivAt_arctan_im_div_re hd hre).congr_deriv ?_
  rw [angularMomentum_completedXi_eq_pole_add_tsum hχ hne ρ_star hxi,
    mul_div_cancel_left₀ _ hnorm_ne]

private lemma exists_rightHalf_zero_of_exists_offLine_zero
    {f : ℂ → ℂ} {m : ℂ → ℕ}
    (hm_pos_iff : ∀ ρ : ℂ, 0 < m ρ ↔ f ρ = 0)
    (hm_strip : ∀ ρ : ℂ, 0 < m ρ → 0 < ρ.re ∧ ρ.re < 1)
    (hm_symm : ∀ ρ : ℂ, m (1 - starRingEnd ℂ ρ) = m ρ)
    (hoff : ∃ ρ₀ : ℂ, f ρ₀ = 0 ∧ ρ₀.re ≠ 1 / 2) :
    ∃ ρ_star : ℂ, 0 < m ρ_star ∧ f ρ_star = 0 ∧ 1 / 2 < ρ_star.re ∧ ρ_star.re < 1 := by
  obtain ⟨ρ₀, hρ₀, hne⟩ := hoff
  have hm₀ : 0 < m ρ₀ := (hm_pos_iff ρ₀).mpr hρ₀
  have hstrip₀ := hm_strip ρ₀ hm₀
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨1 - starRingEnd ℂ ρ₀, ?_, ?_, ?_, ?_⟩
    · rw [hm_symm]; exact hm₀
    · rw [← hm_pos_iff, hm_symm]; exact hm₀
    · simp only [sub_re, one_re, conj_re]; linarith
    · simp only [sub_re, one_re, conj_re]; linarith
  · exact ⟨ρ₀, hm₀, hρ₀, hgt, hstrip₀.2⟩

private lemma re_eq_half_of_nonneg_angularMomentum_Ioo
    {f : ℂ → ℂ} {m : ℂ → ℕ}
    (hf : Differentiable ℂ f) (hf_ne : f ≠ 0)
    (hm_pos_iff : ∀ ρ : ℂ, 0 < m ρ ↔ f ρ = 0)
    (hm_strip : ∀ ρ : ℂ, 0 < m ρ → 0 < ρ.re ∧ ρ.re < 1)
    (hm_symm : ∀ ρ : ℂ, m (1 - starRingEnd ℂ ρ) = m ρ)
    (hsum_eq : ∀ t ε : ℝ, f (stripPoint t ε) ≠ 0 →
      Summable (fun ρ : ℂ ↦ (m ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2)) ∧
        angularMomentum f t ε = ‖f (stripPoint t ε)‖ ^ 2 *
          ∑' ρ : ℂ, (m ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t ε‖ ^ 2))
    (hnonneg : ∀ t ε : ℝ, 0 < ε → ε < 1 / 2 → 0 ≤ angularMomentum f t ε)
    {ρ₀ : ℂ} (hρ₀ : f ρ₀ = 0) :
    ρ₀.re = 1 / 2 := by
  classical
  by_contra hne
  obtain ⟨ρ_star, hm_star, hf_star, hre_gt, hre_lt⟩ :=
    exists_rightHalf_zero_of_exists_offLine_zero hm_pos_iff hm_strip hm_symm ⟨ρ₀, hρ₀, hne⟩
  set t_star : ℝ := ρ_star.im
  set ε_star : ℝ := ρ_star.re - 1 / 2
  have hε_star_pos : 0 < ε_star := by dsimp [ε_star]; linarith
  have hε_star_lt : ε_star < 1 / 2 := by dsimp [ε_star]; linarith
  have hstrip_star : stripPoint t_star ε_star = ρ_star := by
    apply Complex.ext
    · simp [ε_star]
    · simp [t_star]
  have hne_nhds : ∀ᶠ z in 𝓝[≠] ρ_star, f z ≠ 0 := by
    by_contra hnot
    simp only [Filter.not_eventually, not_not] at hnot
    exact hf_ne
      (AnalyticOnNhd.eq_of_frequently_eq (fun z _ ↦ hf.analyticAt z)
        (fun _ _ ↦ analyticAt_const) hnot)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne_nhds
  obtain ⟨d, hd_pos, hd⟩ := hne_nhds
  set r : ℝ := min (ε_star / 2) (d / 2)
  have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
  have hs_neg_ne : f (stripPoint t_star (-1)) ≠ 0 := by
    intro h0
    have hst := hm_strip _ ((hm_pos_iff _).mpr h0)
    simp at hst
    linarith [hst.1]
  obtain ⟨hsum_neg, _⟩ := hsum_eq t_star (-1) hs_neg_ne
  let w_neg : ℂ → ℝ := fun ρ ↦
    -(m ρ : ℝ) * ((1 / 2 + (-1 : ℝ) - ρ.re) / ‖ρ - stripPoint t_star (-1)‖ ^ 2)
  have hw_neg_sum : Summable w_neg := by
    have hneg := hsum_neg.neg
    refine hneg.congr fun ρ ↦ ?_
    dsimp [w_neg]
    ring
  have hw_neg_nonneg : ∀ ρ : ℂ, 0 ≤ w_neg ρ := by
    intro ρ
    rcases Nat.eq_zero_or_pos (m ρ) with hm0 | hm_pos
    · simp [w_neg, hm0]
    · have hst := hm_strip ρ hm_pos
      have hnum : 0 < ρ.re + 1 / 2 := by linarith [hst.1]
      dsimp [w_neg]
      have heq : -(m ρ : ℝ) * ((1 / 2 + (-1 : ℝ) - ρ.re) / ‖ρ - stripPoint t_star (-1)‖ ^ 2) =
          (m ρ : ℝ) * ((ρ.re + 1 / 2) / ‖ρ - stripPoint t_star (-1)‖ ^ 2) := by ring
      rw [heq]
      exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hnum.le (sq_nonneg _))
  set K : ℝ := 1 + (ε_star + 1) / d
  have hK_pos : 0 < K := by positivity
  set C : ℝ := 8 * K ^ 2
  have hC_nonneg : 0 ≤ C := by positivity
  have hdom : ∀ ε : ℝ, ε_star - r < ε → ε < ε_star → ∀ ρ : ℂ,
      (if ρ = ρ_star then (0 : ℝ) else
        (m ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t_star ε‖ ^ 2)) ≤
        C * w_neg ρ := by
    intro ε hε_lo hε_hi ρ
    by_cases hρ_eq : ρ = ρ_star
    · subst hρ_eq
      simp only [↓reduceIte]
      exact mul_nonneg hC_nonneg (hw_neg_nonneg _)
    · simp only [hρ_eq, ↓reduceIte]
      rcases Nat.eq_zero_or_pos (m ρ) with hm0 | hm_pos
      · simp [w_neg, hm0]
      · have hfρ : f ρ = 0 := (hm_pos_iff ρ).mp hm_pos
        have hst := hm_strip ρ hm_pos
        have hdist_ge_d : d ≤ ‖ρ - ρ_star‖ := by
          by_contra hlt_d
          push Not at hlt_d
          exact hd (by simpa [dist_eq_norm] using hlt_d) hρ_eq hfρ
        have hdist_pos : 0 < ‖ρ - ρ_star‖ := lt_of_lt_of_le hd_pos hdist_ge_d
        have hstep1 : ‖stripPoint t_star ε - ρ_star‖ ≤ r := by
          rw [← hstrip_star]
          have hsub : stripPoint t_star ε - stripPoint t_star ε_star =
              ((ε - ε_star : ℝ) : ℂ) := by
            apply Complex.ext <;> simp
          rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hε_hi)]
          linarith
        have hstep2 : ‖ρ - ρ_star‖ / 2 ≤ ‖ρ - stripPoint t_star ε‖ := by
          have htri : ‖ρ - ρ_star‖ ≤ ‖ρ - stripPoint t_star ε‖ +
              ‖stripPoint t_star ε - ρ_star‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (ρ - stripPoint t_star ε)
              (stripPoint t_star ε - ρ_star)
          have hr_half : r ≤ ‖ρ - ρ_star‖ / 2 := by
            have : r ≤ d / 2 := min_le_right _ _
            linarith
          linarith
        have hneg_diff : ‖ρ_star - stripPoint t_star (-1)‖ = ε_star + 1 := by
          rw [← hstrip_star]
          have hsub : stripPoint t_star ε_star - stripPoint t_star (-1) =
              ((ε_star + 1 : ℝ) : ℂ) := by
            apply Complex.ext <;> simp
          rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have hstep3 : ‖ρ - stripPoint t_star (-1)‖ ≤ K * ‖ρ - ρ_star‖ := by
          have htri : ‖ρ - stripPoint t_star (-1)‖ ≤ ‖ρ - ρ_star‖ +
              ‖ρ_star - stripPoint t_star (-1)‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (ρ - ρ_star)
              (ρ_star - stripPoint t_star (-1))
          rw [hneg_diff] at htri
          have hd_bound : ε_star + 1 ≤ ((ε_star + 1) / d) * ‖ρ - ρ_star‖ := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hd_pos]
            exact mul_le_mul_of_nonneg_left hdist_ge_d (by linarith)
          dsimp [K]
          linarith
        have hden_neg_pos : 0 < ‖ρ - stripPoint t_star (-1)‖ ^ 2 := by
          have hpos3 : 0 < ‖ρ - stripPoint t_star (-1)‖ := by
            have : 0 < ρ.re - (stripPoint t_star (-1)).re := by simp; linarith [hst.1]
            have hle_re : (ρ - stripPoint t_star (-1)).re ≤ ‖ρ - stripPoint t_star (-1)‖ :=
              Complex.re_le_norm _
            rw [sub_re] at hle_re
            linarith
          exact sq_pos_of_pos hpos3
        have hden_ε_pos : 0 < ‖ρ - stripPoint t_star ε‖ ^ 2 :=
          sq_pos_of_pos (lt_of_lt_of_le (by positivity) hstep2)
        have hsq_rel : ‖ρ - stripPoint t_star (-1)‖ ^ 2 ≤
            4 * K ^ 2 * ‖ρ - stripPoint t_star ε‖ ^ 2 := by
          have h1 : ‖ρ - stripPoint t_star (-1)‖ ≤ 2 * K * ‖ρ - stripPoint t_star ε‖ := by
            calc ‖ρ - stripPoint t_star (-1)‖ ≤ K * ‖ρ - ρ_star‖ := hstep3
              _ ≤ K * (2 * ‖ρ - stripPoint t_star ε‖) :=
                  mul_le_mul_of_nonneg_left (by linarith) hK_pos.le
              _ = 2 * K * ‖ρ - stripPoint t_star ε‖ := by ring
          nlinarith [norm_nonneg (ρ - stripPoint t_star (-1)),
            norm_nonneg (ρ - stripPoint t_star ε)]
        have hnum_rel : 1 / 2 + ε - ρ.re ≤ 2 * (ρ.re + 1 / 2) := by
          have hr_half_ε : r ≤ ε_star / 2 := min_le_left _ _
          linarith [hst.1, hst.2]
        have hfrac_rel : (1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t_star ε‖ ^ 2 ≤
            C * ((ρ.re + 1 / 2) / ‖ρ - stripPoint t_star (-1)‖ ^ 2) := by
          rw [div_le_iff₀ hden_ε_pos]
          have hpos_num : 0 < ρ.re + 1 / 2 := by linarith [hst.1]
          have hmul : 1 ≤ (4 * K ^ 2 * ‖ρ - stripPoint t_star ε‖ ^ 2) /
              ‖ρ - stripPoint t_star (-1)‖ ^ 2 :=
            (one_le_div hden_neg_pos).mpr hsq_rel
          calc 1 / 2 + ε - ρ.re ≤ 2 * (ρ.re + 1 / 2) := hnum_rel
            _ = (2 * (ρ.re + 1 / 2)) * 1 := by ring
            _ ≤ (2 * (ρ.re + 1 / 2)) *
                  ((4 * K ^ 2 * ‖ρ - stripPoint t_star ε‖ ^ 2) /
                    ‖ρ - stripPoint t_star (-1)‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hmul (by positivity)
            _ = C * ((ρ.re + 1 / 2) / ‖ρ - stripPoint t_star (-1)‖ ^ 2) *
                  ‖ρ - stripPoint t_star ε‖ ^ 2 := by
                dsimp [C]; ring
        have hw_eq : w_neg ρ =
            (m ρ : ℝ) * ((ρ.re + 1 / 2) / ‖ρ - stripPoint t_star (-1)‖ ^ 2) := by
          dsimp [w_neg]; ring
        rw [hw_eq]
        calc (m ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t_star ε‖ ^ 2)
            ≤ (m ρ : ℝ) * (C * ((ρ.re + 1 / 2) / ‖ρ - stripPoint t_star (-1)‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hfrac_rel (Nat.cast_nonneg _)
          _ = C * ((m ρ : ℝ) * ((ρ.re + 1 / 2) / ‖ρ - stripPoint t_star (-1)‖ ^ 2)) := by ring
  set M : ℝ := C * ∑' ρ : ℂ, w_neg ρ
  have hM_nonneg : 0 ≤ M := mul_nonneg hC_nonneg (tsum_nonneg hw_neg_nonneg)
  set δ : ℝ := min (r / 2) ((m ρ_star : ℝ) / (2 * (M + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  set ε : ℝ := ε_star - δ
  have hε_lo : ε_star - r < ε := by
    dsimp [ε]
    linarith [min_le_left (r / 2) ((m ρ_star : ℝ) / (2 * (M + 1)))]
  have hε_hi : ε < ε_star := by dsimp [ε]; linarith
  have hε_pos : 0 < ε := by
    have : r ≤ ε_star / 2 := min_le_left _ _
    linarith
  have hε_lt_half : ε < 1 / 2 := by linarith
  have hstrip_ne_star : stripPoint t_star ε ≠ ρ_star := by
    rw [← hstrip_star]
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hstrip_dist : dist (stripPoint t_star ε) ρ_star < d := by
    rw [dist_eq_norm, ← hstrip_star]
    have hsub : stripPoint t_star ε - stripPoint t_star ε_star = ((ε - ε_star : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hε_hi)]
    have : r ≤ d / 2 := min_le_right _ _
    linarith
  have hf_strip_ne : f (stripPoint t_star ε) ≠ 0 :=
    hd hstrip_dist hstrip_ne_star
  obtain ⟨hsum_ε, heq_ε⟩ := hsum_eq t_star ε hf_strip_ne
  have htail_sum : Summable (fun ρ : ℂ ↦ if ρ = ρ_star then (0 : ℝ) else
      (m ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t_star ε‖ ^ 2)) := by
    have heq_f : (fun ρ : ℂ ↦ if ρ = ρ_star then (0 : ℝ) else
        (m ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t_star ε‖ ^ 2)) =
        fun ρ : ℂ ↦
          (m ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t_star ε‖ ^ 2) -
            (if ρ = ρ_star then
              (m ρ_star : ℝ) * ((1 / 2 + ε - ρ_star.re) / ‖ρ_star - stripPoint t_star ε‖ ^ 2)
            else 0) := by
      funext ρ
      by_cases hρ_eq : ρ = ρ_star <;> simp [hρ_eq]
    rw [heq_f]
    exact hsum_ε.sub (hasSum_single ρ_star (fun b hb ↦ by simp [hb])).summable
  have htail_le : (∑' ρ : ℂ, if ρ = ρ_star then (0 : ℝ) else
      (m ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t_star ε‖ ^ 2)) ≤ M := by
    calc (∑' ρ : ℂ, if ρ = ρ_star then (0 : ℝ) else
          (m ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t_star ε‖ ^ 2))
        ≤ ∑' ρ : ℂ, C * w_neg ρ :=
          htail_sum.tsum_le_tsum (hdom ε hε_lo hε_hi) (hw_neg_sum.mul_left C)
      _ = M := tsum_mul_left
  have hpole_val : (m ρ_star : ℝ) *
      ((1 / 2 + ε - ρ_star.re) / ‖ρ_star - stripPoint t_star ε‖ ^ 2) =
      -((m ρ_star : ℝ) / δ) := by
    have hnorm_pole : ‖ρ_star - stripPoint t_star ε‖ ^ 2 = δ ^ 2 := by
      rw [← hstrip_star]
      have hsub : stripPoint t_star ε_star - stripPoint t_star ε = ((δ : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [ε]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
    have hnum_pole : 1 / 2 + ε - ρ_star.re = -δ := by
      dsimp [ε, ε_star]; ring
    rw [hnorm_pole, hnum_pole]
    field_simp [hδ_pos.ne']
  have hpole_dom : M < (m ρ_star : ℝ) / δ := by
    have hδ_le : δ ≤ (m ρ_star : ℝ) / (2 * (M + 1)) := min_le_right _ _
    have hm_pos : (0 : ℝ) < (m ρ_star : ℝ) := Nat.cast_pos.mpr hm_star
    rw [lt_div_iff₀ hδ_pos]
    calc M * δ ≤ M * ((m ρ_star : ℝ) / (2 * (M + 1))) :=
          mul_le_mul_of_nonneg_left hδ_le hM_nonneg
      _ < (M + 1) * ((m ρ_star : ℝ) / (2 * (M + 1))) := by
          gcongr; linarith
      _ = (m ρ_star : ℝ) / 2 := by field_simp [show M + 1 ≠ 0 by linarith]
      _ < (m ρ_star : ℝ) := by linarith
  have htsum_neg :
      ∑' ρ : ℂ, (m ρ : ℝ) * ((1 / 2 + ε - ρ.re) / ‖ρ - stripPoint t_star ε‖ ^ 2) < 0 := by
    rw [tsum_split_pole hsum_ε ρ_star, hpole_val]
    linarith
  have hnorm_pos : 0 < ‖f (stripPoint t_star ε)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hf_strip_ne)
  have hang_neg : angularMomentum f t_star ε < 0 := by
    rw [heq_ε]
    exact mul_neg_of_pos_of_neg hnorm_pos htsum_neg
  have hnonneg_ε := hnonneg t_star ε hε_pos hε_lt_half
  linarith

private lemma riemannHypothesis_of_nonneg_angularMomentum_riemannXi_Ioo
    (hnonneg : ∀ t ε : ℝ, 0 < ε → ε < 1 / 2 → 0 ≤ angularMomentum riemannXi t ε) :
    RiemannHypothesis := by
  rw [riemannHypothesis_iff_strip]
  intro s hs0 hs1 hζ
  have hxi : riemannXi s = 0 := (riemannXi_eq_zero_iff_riemannZeta_eq_zero hs0 hs1).mpr hζ
  exact re_eq_half_of_nonneg_angularMomentum_Ioo
    differentiable_riemannXi
    (fun h ↦ riemannXi_half_ne_zero (by simp [h]))
    xiZeroMult_pos_iff
    (fun _ hm ↦ re_mem_Ioo_of_xiZeroMult_pos hm)
    xiZeroMult_one_sub_conj
    (fun t' ε' hne ↦ ⟨summable_angularMomentum_riemannXi hne,
      angularMomentum_riemannXi_eq_tsum hne⟩)
    hnonneg
    hxi

private lemma dirichletRiemannHypothesis_of_nonneg_angularMomentum_completedXi_Ioo
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    (hnonneg : ∀ t ε : ℝ, 0 < ε → ε < 1 / 2 → 0 ≤ angularMomentum χ.completedXi t ε) :
    χ.RiemannHypothesis := by
  rw [DirichletCharacter.riemannHypothesis_iff]
  intro s hs0 hs1 hL
  have hxi : χ.completedXi s = 0 := by
    rw [DirichletCharacter.completedXi_eq_div_pi_cpow_mul_Gamma_mul_LFunction_of_re_pos χ hs0,
      hL, mul_zero]
  have hf_ne : χ.completedXi ≠ 0 := by
    intro h0
    have h2 : χ.completedXi 2 = 0 := by simp [h0]
    rw [DirichletCharacter.completedXi_def] at h2
    have hq : (q : ℂ) ^ (((2 : ℂ) + (χ.parity : ℂ)) / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
    have hcomp : χ.completedLFunction 2 = 0 := (mul_eq_zero.mp h2).resolve_left hq
    have hL2 : χ.LFunction 2 ≠ 0 :=
      χ.LFunction_ne_zero_of_one_le_re (.inl hne) (by norm_num)
    apply hL2
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 2
      (Or.inl (by norm_num)), hcomp, zero_div]
  exact re_eq_half_of_nonneg_angularMomentum_Ioo
    (DirichletCharacter.differentiable_completedXi hne)
    hf_ne
    (dirichletXiZeroMult_pos_iff hne)
    (fun _ hm ↦ re_mem_Ioo_of_dirichletXiZeroMult_pos hχ hne hm)
    (dirichletXiZeroMult_one_sub_conj hχ hne)
    (fun t' ε' hne' ↦ ⟨summable_angularMomentum_completedXi hχ hne hne',
      angularMomentum_completedXi_eq_tsum hχ hne hne'⟩)
    hnonneg
    hxi

/-- **Fourth Lemma on angular momentum for $\xi(s)$** (`\label{AngMomEquTh}`):
if $\mathrm{sign}(\mathcal{L}[\xi](t, \varepsilon)) = \mathrm{sign}(\varepsilon)$ across the
critical strip $|\varepsilon| < 1/2$, then the Riemann Hypothesis holds. -/
theorem riemannHypothesis_of_sign_angularMomentum_riemannXi
    (hsign : ∀ t ε : ℝ, |ε| < 1 / 2 → Real.sign (angularMomentum riemannXi t ε) = Real.sign ε) :
    RiemannHypothesis := by
  refine riemannHypothesis_of_nonneg_angularMomentum_riemannXi_Ioo fun t ε hε0 hε1 ↦ ?_
  have habs : |ε| < 1 / 2 := abs_lt.mpr ⟨by linarith, hε1⟩
  have hs := hsign t ε habs
  rw [Real.sign_of_pos hε0] at hs
  unfold Real.sign at hs
  split_ifs at hs with hpos hneg <;> linarith

/-- **Fourth Lemma on angular momentum for $\xi(s, \chi)$** (`\label{AngMomEquTh}`):
for every nonprincipal primitive Dirichlet character $\chi$, if
$\mathrm{sign}(\mathcal{L}[\xi(\cdot, \chi)](t, \varepsilon)) = \mathrm{sign}(\varepsilon)$ across
the critical strip $|\varepsilon| < 1/2$, then $\chi$ satisfies the Riemann Hypothesis. -/
theorem dirichletRiemannHypothesis_of_sign_angularMomentum_completedXi {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    (hsign : ∀ t ε : ℝ, |ε| < 1 / 2 → Real.sign (angularMomentum χ.completedXi t ε) = Real.sign ε) :
    χ.RiemannHypothesis := by
  refine dirichletRiemannHypothesis_of_nonneg_angularMomentum_completedXi_Ioo hχ hne
    fun t ε hε0 hε1 ↦ ?_
  have habs : |ε| < 1 / 2 := abs_lt.mpr ⟨by linarith, hε1⟩
  have hs := hsign t ε habs
  rw [Real.sign_of_pos hε0] at hs
  unfold Real.sign at hs
  split_ifs at hs with hpos hneg <;> linarith

/-! ### 3. Main RH and GRH Equivalence Theorems (Sections 3.1–3.3) -/

/-- **Main RH equivalence via angular momentum sign** (`\label{EQ1}`, Lemmas 3 & 4):
the Riemann Hypothesis holds if and only if
$\mathrm{sign}(\mathcal{L}[\xi](t, \varepsilon)) = \mathrm{sign}(\varepsilon)$ for all
$t, \varepsilon \in \mathbb{R}$. -/
theorem riemannHypothesis_iff_sign_angularMomentum_riemannXi :
    RiemannHypothesis ↔
      ∀ t ε : ℝ, Real.sign (angularMomentum riemannXi t ε) = Real.sign ε :=
  ⟨sign_angularMomentum_riemannXi_of_riemannHypothesis,
   fun h ↦ riemannHypothesis_of_sign_angularMomentum_riemannXi (fun t ε _ ↦ h t ε)⟩

/-- Strip-restricted version of `riemannHypothesis_iff_sign_angularMomentum_riemannXi`:
RH holds iff $\mathrm{sign}(\mathcal{L}[\xi](t, \varepsilon)) = \mathrm{sign}(\varepsilon)$ for all
$t \in \mathbb{R}$ and $|\varepsilon| < 1/2$. -/
theorem riemannHypothesis_iff_sign_angularMomentum_riemannXi_strip :
    RiemannHypothesis ↔
      ∀ t ε : ℝ, |ε| < 1 / 2 → Real.sign (angularMomentum riemannXi t ε) = Real.sign ε :=
  ⟨fun h t ε _ ↦ sign_angularMomentum_riemannXi_of_riemannHypothesis h t ε,
   riemannHypothesis_of_sign_angularMomentum_riemannXi⟩

/-- **Main Dirichlet RH equivalence via angular momentum sign** (`\label{EQ1}`, Lemmas 3 & 4):
for every nonprincipal primitive Dirichlet character $\chi \ne 1$, $\chi$ satisfies the Riemann
Hypothesis iff $\mathrm{sign}(\mathcal{L}[\xi(\cdot, \chi)](t, \varepsilon)) =
\mathrm{sign}(\varepsilon)$ for all $t, \varepsilon \in \mathbb{R}$. -/
theorem dirichletRiemannHypothesis_iff_sign_angularMomentum_completedXi {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    χ.RiemannHypothesis ↔
      ∀ t ε : ℝ, Real.sign (angularMomentum χ.completedXi t ε) = Real.sign ε :=
  ⟨sign_angularMomentum_completedXi_of_riemannHypothesis hχ hne,
   fun h ↦ dirichletRiemannHypothesis_of_sign_angularMomentum_completedXi hχ hne
     (fun t ε _ ↦ h t ε)⟩

/-- Strip-restricted version of
`dirichletRiemannHypothesis_iff_sign_angularMomentum_completedXi`. -/
theorem dirichletRiemannHypothesis_iff_sign_angularMomentum_completedXi_strip {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    χ.RiemannHypothesis ↔
      ∀ t ε : ℝ, |ε| < 1 / 2 → Real.sign (angularMomentum χ.completedXi t ε) = Real.sign ε :=
  ⟨fun h t ε _ ↦ sign_angularMomentum_completedXi_of_riemannHypothesis hχ hne h t ε,
   dirichletRiemannHypothesis_of_sign_angularMomentum_completedXi hχ hne⟩

/-- **Main GRH equivalence via angular momentum sign** (`\label{EQ1}`, Section 3.2):
the Generalized Riemann Hypothesis holds iff $\mathrm{sign}(\mathcal{L}[\xi](t, \varepsilon)) =
\mathrm{sign}(\varepsilon)$ for Riemann's $\xi$ and
$\mathrm{sign}(\mathcal{L}[\xi(\cdot, \chi)](t, \varepsilon)) = \mathrm{sign}(\varepsilon)$
for every nonprincipal primitive Dirichlet character $\chi \ne 1$. -/
theorem generalizedRiemannHypothesis_iff_sign_angularMomentum :
    GeneralizedRiemannHypothesis ↔
      (∀ t ε : ℝ, Real.sign (angularMomentum riemannXi t ε) = Real.sign ε) ∧
        (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
          χ.IsPrimitive → χ ≠ 1 →
          ∀ t ε : ℝ, Real.sign (angularMomentum χ.completedXi t ε) = Real.sign ε) := by
  rw [generalizedRiemannHypothesis_iff_isPrimitive]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · refine riemannHypothesis_iff_sign_angularMomentum_riemannXi.mp ?_
      rw [← DirichletCharacter.riemannHypothesis_modOne_iff (1 : DirichletCharacter ℂ 1)]
      exact h 1 (1 : DirichletCharacter ℂ 1) (DirichletCharacter.isPrimitive_one_level_one)
    · intro q _ χ hχ hne
      exact (dirichletRiemannHypothesis_iff_sign_angularMomentum_completedXi hχ hne).mp
        (h q χ hχ)
  · rintro ⟨hζ, hχ_all⟩ q _ χ hχ
    rcases eq_or_ne q 1 with rfl | hq
    · have hχ1 : χ = 1 := Subsingleton.elim χ 1
      subst hχ1
      rw [DirichletCharacter.riemannHypothesis_modOne_iff]
      exact riemannHypothesis_iff_sign_angularMomentum_riemannXi.mpr hζ
    · have hne : χ ≠ 1 := fun h1 ↦ hq (by
        rw [DirichletCharacter.IsPrimitive, h1, DirichletCharacter.conductor_one] at hχ
        exact hχ.symm)
      exact (dirichletRiemannHypothesis_iff_sign_angularMomentum_completedXi hχ hne).mpr
        (hχ_all q χ hχ hne)

/-- Strip-restricted version of `generalizedRiemannHypothesis_iff_sign_angularMomentum`. -/
theorem generalizedRiemannHypothesis_iff_sign_angularMomentum_strip :
    GeneralizedRiemannHypothesis ↔
      (∀ t ε : ℝ, |ε| < 1 / 2 → Real.sign (angularMomentum riemannXi t ε) = Real.sign ε) ∧
        (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
          χ.IsPrimitive → χ ≠ 1 →
          ∀ t ε : ℝ, |ε| < 1 / 2 →
            Real.sign (angularMomentum χ.completedXi t ε) = Real.sign ε) := by
  constructor
  · intro h
    obtain ⟨hζ, hχ_all⟩ := generalizedRiemannHypothesis_iff_sign_angularMomentum.mp h
    exact ⟨fun t ε _ ↦ hζ t ε, fun q _ χ hχ hne t ε _ ↦ hχ_all q χ hχ hne t ε⟩
  · rintro ⟨hζ, hχ_all⟩
    refine generalizedRiemannHypothesis_iff_sign_angularMomentum.mpr ⟨?_, ?_⟩
    · exact riemannHypothesis_iff_sign_angularMomentum_riemannXi.mp
        (riemannHypothesis_iff_sign_angularMomentum_riemannXi_strip.mpr hζ)
    · intro q _ χ hχ hne
      exact (dirichletRiemannHypothesis_iff_sign_angularMomentum_completedXi hχ hne).mp
        ((dirichletRiemannHypothesis_iff_sign_angularMomentum_completedXi_strip hχ hne).mpr
          (hχ_all q χ hχ hne))

/-- **Section 3.3 modulus-monotonicity equivalence for $\xi(s)$ across the critical strip**:
the Riemann Hypothesis holds iff for every $t \in \mathbb{R}$,
$\varepsilon \mapsto \|\xi(\frac{1}{2} + \varepsilon + i t)\|$ is strictly increasing on
$[0, 1/2]$ and strictly decreasing on $[-1/2, 0]$. -/
theorem riemannHypothesis_iff_strictMono_norm_riemannXi_Icc :
    RiemannHypothesis ↔
      ∀ t : ℝ, StrictMonoOn (fun ε : ℝ ↦ ‖riemannXi (stripPoint t ε)‖) (Set.Icc 0 (1 / 2)) ∧
        StrictAntiOn (fun ε : ℝ ↦ ‖riemannXi (stripPoint t ε)‖) (Set.Icc (-1 / 2) 0) := by
  rw [riemannHypothesis_iff_sign_angularMomentum_riemannXi_strip]
  simp only [forall_and]
  exact (strictMono_norm_iff_sign_angularMomentum differentiable_riemannXi fun hnonneg ↦
    riemannHypothesis_iff_sign_angularMomentum_riemannXi_strip.mp
      (riemannHypothesis_of_nonneg_angularMomentum_riemannXi_Ioo hnonneg)).symm

/-- **Section 3.3 global modulus-monotonicity equivalence for $\xi(s)$** (Sondow–Dumitrescu /
angular-momentum formulation): the Riemann Hypothesis holds iff for every $t \in \mathbb{R}$,
$\varepsilon \mapsto \|\xi(\frac{1}{2} + \varepsilon + i t)\|$ is strictly increasing on
$[0, \infty)$ and strictly decreasing on $(-\infty, 0]$. -/
theorem riemannHypothesis_iff_strictMono_norm_riemannXi :
    RiemannHypothesis ↔
      ∀ t : ℝ, StrictMonoOn (fun ε : ℝ ↦ ‖riemannXi (stripPoint t ε)‖) (Set.Ici 0) ∧
        StrictAntiOn (fun ε : ℝ ↦ ‖riemannXi (stripPoint t ε)‖) (Set.Iic 0) := by
  constructor
  · intro hRH t
    exact strictMono_norm_of_sign_angularMomentum differentiable_riemannXi
      (sign_angularMomentum_riemannXi_of_riemannHypothesis hRH) t
  · intro hmono
    refine riemannHypothesis_iff_strictMono_norm_riemannXi_Icc.mpr fun t ↦ ?_
    exact ⟨(hmono t).1.mono Set.Icc_subset_Ici_self,
      (hmono t).2.mono Set.Icc_subset_Iic_self⟩

/-- **Section 3.3 modulus-monotonicity equivalence for $\xi(s, \chi)$ across the critical strip**:
for every nonprincipal primitive Dirichlet character $\chi \ne 1$, $\chi$ satisfies the Riemann
Hypothesis iff for every $t \in \mathbb{R}$,
$\varepsilon \mapsto \|\xi(\frac{1}{2} + \varepsilon + i t, \chi)\|$ is strictly increasing on
$[0, 1/2]$ and strictly decreasing on $[-1/2, 0]$. -/
theorem dirichletRiemannHypothesis_iff_strictMono_norm_completedXi_Icc {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    χ.RiemannHypothesis ↔
      ∀ t : ℝ, StrictMonoOn (fun ε : ℝ ↦ ‖χ.completedXi (stripPoint t ε)‖) (Set.Icc 0 (1 / 2)) ∧
        StrictAntiOn (fun ε : ℝ ↦ ‖χ.completedXi (stripPoint t ε)‖) (Set.Icc (-1 / 2) 0) := by
  rw [dirichletRiemannHypothesis_iff_sign_angularMomentum_completedXi_strip hχ hne]
  simp only [forall_and]
  exact (strictMono_norm_iff_sign_angularMomentum
    (DirichletCharacter.differentiable_completedXi hne) fun hnonneg ↦
      (dirichletRiemannHypothesis_iff_sign_angularMomentum_completedXi_strip hχ hne).mp
        (dirichletRiemannHypothesis_of_nonneg_angularMomentum_completedXi_Ioo hχ hne
          hnonneg)).symm

/-- **Section 3.3 global modulus-monotonicity equivalence for $\xi(s, \chi)$**:
for every nonprincipal primitive Dirichlet character $\chi \ne 1$, $\chi$ satisfies the Riemann
Hypothesis iff for every $t \in \mathbb{R}$,
$\varepsilon \mapsto \|\xi(\frac{1}{2} + \varepsilon + i t, \chi)\|$ is strictly increasing on
$[0, \infty)$ and strictly decreasing on $(-\infty, 0]$. -/
theorem dirichletRiemannHypothesis_iff_strictMono_norm_completedXi {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    χ.RiemannHypothesis ↔
      ∀ t : ℝ, StrictMonoOn (fun ε : ℝ ↦ ‖χ.completedXi (stripPoint t ε)‖) (Set.Ici 0) ∧
        StrictAntiOn (fun ε : ℝ ↦ ‖χ.completedXi (stripPoint t ε)‖) (Set.Iic 0) := by
  constructor
  · intro hRH t
    exact strictMono_norm_of_sign_angularMomentum
      (DirichletCharacter.differentiable_completedXi hne)
      (sign_angularMomentum_completedXi_of_riemannHypothesis hχ hne hRH) t
  · intro hmono
    refine (dirichletRiemannHypothesis_iff_strictMono_norm_completedXi_Icc hχ hne).mpr fun t ↦ ?_
    exact ⟨(hmono t).1.mono Set.Icc_subset_Ici_self,
      (hmono t).2.mono Set.Icc_subset_Iic_self⟩

/-- **Section 3.3 GRH modulus-monotonicity equivalence** (extension of Sondow–Dumitrescu to all
primitive Dirichlet $\xi$-functions): the Generalized Riemann Hypothesis holds iff for every
$t \in \mathbb{R}$, $\varepsilon \mapsto \|\xi(\frac{1}{2} + \varepsilon + i t)\|$ and
$\varepsilon \mapsto \|\xi(\frac{1}{2} + \varepsilon + i t, \chi)\|$ (for every nonprincipal
primitive Dirichlet character $\chi \ne 1$) are strictly increasing on $[0, \infty)$ and
strictly decreasing on $(-\infty, 0]$. -/
theorem generalizedRiemannHypothesis_iff_strictMono_norm_completedXi :
    GeneralizedRiemannHypothesis ↔
      (∀ t : ℝ, StrictMonoOn (fun ε : ℝ ↦ ‖riemannXi (stripPoint t ε)‖) (Set.Ici 0) ∧
        StrictAntiOn (fun ε : ℝ ↦ ‖riemannXi (stripPoint t ε)‖) (Set.Iic 0)) ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ ≠ 1 →
        ∀ t : ℝ, StrictMonoOn (fun ε : ℝ ↦ ‖χ.completedXi (stripPoint t ε)‖) (Set.Ici 0) ∧
          StrictAntiOn (fun ε : ℝ ↦ ‖χ.completedXi (stripPoint t ε)‖) (Set.Iic 0)) := by
  rw [generalizedRiemannHypothesis_iff_sign_angularMomentum,
    riemannHypothesis_iff_sign_angularMomentum_riemannXi.symm,
    riemannHypothesis_iff_strictMono_norm_riemannXi]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h q _ χ hχ hne
    exact (dirichletRiemannHypothesis_iff_strictMono_norm_completedXi hχ hne).mp
      ((dirichletRiemannHypothesis_iff_sign_angularMomentum_completedXi hχ hne).mpr
        (h q χ hχ hne))
  · intro h q _ χ hχ hne
    exact (dirichletRiemannHypothesis_iff_sign_angularMomentum_completedXi hχ hne).mp
      ((dirichletRiemannHypothesis_iff_strictMono_norm_completedXi hχ hne).mpr
        (h q χ hχ hne))

end Papers.arxiv_2501_10826
