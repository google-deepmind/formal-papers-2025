module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmay Das, Mahatsab Mandal, "A Study on
   the Specialist Predator with the Allee Effect on the Prey", arXiv:2503.01250 (v1),
   https://arxiv.org/abs/2503.01250. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01250.Defs
public import Papers.arxiv_2503_01250.HollingTypeI
public import Papers.arxiv_2503_01250.HollingTypeII

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Case Studies, Non-Vacuity Witnesses, and Discrepancy Counterexamples

This module formalizes the concrete parameter regimes studied numerically in Sections 3.2 and 4.2
of Das and Mandal (`arXiv:2503.01250v1`), certifies rigorous rational brackets for the Hopf
thresholds $a_H$ and critical efficiency $\epsilon_{\mathrm{critical}}$, and provides compiling
counterexamples for the four source discrepancies documented in `README.md#formalization-notes`.

## Main declarations

* **Section 3.2 (Holling type-I parameter studies, $\epsilon = 1$)**:
  `sec3_d15_predatorExtinction`, `sec3_d075_stableCoexistence`, `sec3_d04_hopfThreshold_bounds`,
  and `sec3_d04_hopf_above_and_below`.
* **Section 4.2 (Holling type-II parameter studies, $h = 1.6, d = 0.6$)**:
  `sec4_epsZero_eq`, `sec4_epsCritical_bounds`, `sec4_fig2_predatorExtinction`,
  `sec4_fig3_stableCoexistence`, `sec4_fig4ab_no_positive_root`,
  `sec4_fig4c_hopfThreshold_bounds`, `sec4_fig5_hopfThreshold_bounds`, and `sec4_fig5_benchmarks`.
* **Source discrepancy counterexamples**:
  `erratum_sec3_discriminant_threshold`, `erratum_sec4_typeII_rescaling_counterexample`,
  `erratum_sec4_nonpos_denom_counterexample`, and `erratum_sec4_fig4c_root_counterexample`.

## Source correspondence

* Section 3.2 (`Allee_effect_in_prey_arxiv.tex`, lines 238–248, Figure 1): $\epsilon = 1.0$ with
  $d = 1.5, a = 2.0$; $d = 0.75, a = 2.0$; $d = 0.4$ ($a_H \approx 1.9067214$) with $a = 2.0$ and
  $a = 1.8$.
* Section 4.2 (`Allee_effect_in_prey_arxiv.tex`, lines 355–415, Figures 2–5): $h = 1.6, d = 0.6$
  ($\epsilon_0 = 1.56$, $\epsilon_{\mathrm{critical}} \approx 1.9629380029920656$) across
  $\epsilon \in \{0.5, 1.0, 1.5\}$, $\epsilon \in \{1.6, 1.7, 1.8\}$,
  $\epsilon \in \{\epsilon_{\mathrm{critical}} - 0.15, \epsilon_{\mathrm{critical}},
  \epsilon_{\mathrm{critical}} + 0.15\}$, and $\epsilon = 2.2$ ($a_H \approx 2.58882981$) with
  $a \in \{2.7, 2.55, 2.0\}$.

## Formalization Notes

* `erratum_sec3_discriminant_threshold`: at $d = 1, \epsilon = 1/2, a = \ln 2$,
  $T(E_1)^2 = 4 D(E_1)$ holds at $a = -\ln(1 + \epsilon - d) = \ln 2 > 0$, refuting the printed
  sign $-\ln(1 + d - \epsilon)$.
* `erratum_sec4_typeII_rescaling_counterexample`: when $A = 2 \ne 1$, setting $h = A \bar{h} K$
  instead of $h = \bar{h} K$ violates the Holling type-II vector-field rescaling identity.
* `erratum_sec4_nonpos_denom_counterexample`: at $h = 2, d = 1, \epsilon = 7, a = 1$,
  $\epsilon > \epsilon_{\mathrm{critical}}$ holds while $1 + 2 h x^* - h = -1/5 < 0$ and
  $T(E^*) > 0$.
* `erratum_sec4_fig4c_root_counterexample`: at $h = 1.6, d = 0.6$, and
  $\epsilon = \epsilon_{\mathrm{critical}} + 0.15$, the unique root of $T(E^*) = 0$ lies in
  $(1.64, 1.66)$, whereas $a = 2.58882981$ (the root at $\epsilon = 2.2$ in Figure 5) gives
  $T(E^*) < 0$.
-/

public section

namespace Papers.arxiv_2503_01250

open Filter Matrix Topology

/-! ### Taylor Bracketing Helpers for Exponential and Square-Root Bounds -/

private noncomputable def expTaylor10 (u : ℝ) : ℝ :=
  ∑ m ∈ Finset.range 10, u ^ m / (m.factorial : ℝ)

private noncomputable def expUpper10 (u : ℝ) : ℝ :=
  expTaylor10 u + u ^ 10 * 11 / ((Nat.factorial 10 : ℝ) * 10)

private lemma expTaylor10_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ expTaylor10 u := by
  unfold expTaylor10
  refine Finset.sum_nonneg fun m _ ↦ ?_
  positivity

private lemma exp_ge_sq_half {x : ℝ} (hx : 0 ≤ x) :
    expTaylor10 (x / 2) ^ 2 ≤ Real.exp x := by
  have hu : 0 ≤ x / 2 := by linarith
  have h1 : expTaylor10 (x / 2) ≤ Real.exp (x / 2) :=
    Real.sum_le_exp_of_nonneg hu 10
  have hsq : expTaylor10 (x / 2) ^ 2 ≤ Real.exp (x / 2) ^ 2 := by
    nlinarith [expTaylor10_nonneg hu, Real.exp_pos (x / 2)]
  have hexp : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add, add_halves]
  linarith

private lemma exp_le_sq_half {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Real.exp x ≤ expUpper10 (x / 2) ^ 2 := by
  have hu0 : 0 ≤ x / 2 := by linarith
  have hu1 : x / 2 ≤ 1 := by linarith
  have h1 : Real.exp (x / 2) ≤ expUpper10 (x / 2) := by
    have hb := Real.exp_bound' hu0 hu1 (by decide : 0 < 10)
    unfold expUpper10 expTaylor10
    linarith [show (x / 2) ^ 10 * ((10 : ℝ) + 1) / ((Nat.factorial 10 : ℝ) * 10) =
      (x / 2) ^ 10 * 11 / ((Nat.factorial 10 : ℝ) * 10) by ring]
  have hsq : Real.exp (x / 2) ^ 2 ≤ expUpper10 (x / 2) ^ 2 := by
    nlinarith [Real.exp_pos (x / 2)]
  have hexp : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add, add_halves]
  linarith

private lemma sqrt_gt_of_sq_lt {a b : ℝ} (ha : 0 ≤ a) (hsq : a ^ 2 < b) :
    a < Real.sqrt b := by
  have hb : 0 ≤ b := le_trans (sq_nonneg a) hsq.le
  nlinarith [Real.sq_sqrt hb, Real.sqrt_nonneg b]

private lemma sqrt_lt_of_lt_sq {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hsq : b < c ^ 2) :
    Real.sqrt b < c := by
  nlinarith [Real.sq_sqrt hb, Real.sqrt_nonneg b]

private lemma typeI_hopfRoot_bracket {eps d aLo aHi : ℝ} (hd : 0 < d) (heps : 0 < eps)
    (hhalf : d / eps < 1 / 2) (haLo_pos : 0 < aLo) (haHi_pos : 0 < aHi)
    (hLo : Real.exp (aLo * d / eps) - 1 < aLo * (1 - d / eps))
    (hHi : aHi * (1 - d / eps) < Real.exp (aHi * d / eps) - 1) :
    ∀ aH : ℝ, 0 < aH → aH * (1 - d / eps) = Real.exp (aH * d / eps) - 1 →
      aLo < aH ∧ aH < aHi := by
  obtain ⟨a₀, ⟨ha₀_pos, ha₀_eq, hbelow, habove, _⟩, _⟩ :=
    existsUnique_hopfThreshold hd heps hhalf
  intro aH haH_pos haH_eq
  have haH_eq_a₀ : aH = a₀ := by
    rcases lt_trichotomy aH a₀ with hlt | rfl | hgt
    · linarith [hbelow aH haH_pos hlt]
    · rfl
    · linarith [habove aH hgt]
  rw [haH_eq_a₀]
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · linarith [habove aLo hlt]
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · linarith [hbelow aHi haHi_pos hlt]

private lemma typeII_hopfRoot_bracket {xS m aLo aHi : ℝ} (hx : 0 < xS)
    (haLo_pos : 0 < aLo) (haHi_pos : 0 < aHi)
    (hLo : Real.exp (aLo * xS) - 1 < m * aLo)
    (hHi : m * aHi < Real.exp (aHi * xS) - 1) :
    ∀ aH : ℝ, 0 < aH → Real.exp (aH * xS) - 1 = m * aH → aLo < aH ∧ aH < aHi := by
  let g : ℝ → ℝ := fun a ↦ Real.exp (a * xS) - 1 - m * a
  let dg : ℝ → ℝ := fun a ↦ xS * Real.exp (a * xS) - m
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_deriv : ∀ a : ℝ, HasDerivAt g (dg a) a := fun a ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * xS) xS a := by
      simpa using (hasDerivAt_id a).mul_const xS
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t * xS)) (Real.exp (a * xS) * xS) a := h1.exp
    have h3 : HasDerivAt (fun t : ℝ ↦ m * t) m a := by
      simpa using (hasDerivAt_id a).const_mul m
    convert (h2.sub (hasDerivAt_const a (1 : ℝ))).sub h3 using 1
    dsimp [dg]
    ring
  have hdg_mono : StrictMono dg := fun a b hab ↦ by
    dsimp [dg]
    have hexp : Real.exp (a * xS) < Real.exp (b * xS) := Real.exp_lt_exp.mpr (by nlinarith)
    nlinarith
  have hg0 : g 0 = 0 := by simp [g]
  intro aH haH_pos haH_eq
  have hgaH : g aH = 0 := sub_eq_zero.mpr haH_eq
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · dsimp [g] at hgaH; linarith
    · obtain ⟨ξ₁, hξ₁, hsl₁⟩ := exists_hasDerivAt_eq_slope g dg haH_pos
        hg_cont.continuousOn (fun x _ ↦ hg_deriv x)
      obtain ⟨ξ₂, hξ₂, hsl₂⟩ := exists_hasDerivAt_eq_slope g dg hlt
        hg_cont.continuousOn (fun x _ ↦ hg_deriv x)
      have hξ₁_zero : dg ξ₁ = 0 := by
        rw [hsl₁, hgaH, hg0, sub_self, zero_div]
      have hξ₂_pos : 0 < dg ξ₂ := hξ₁_zero ▸ hdg_mono (lt_trans hξ₁.2 hξ₂.1)
      rw [hsl₂, hgaH, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hlt)] at hξ₂_pos
      dsimp [g] at hξ₂_pos
      linarith
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · dsimp [g] at hgaH; linarith
    · obtain ⟨ξ₁, hξ₁, hsl₁⟩ := exists_hasDerivAt_eq_slope g dg haHi_pos
        hg_cont.continuousOn (fun x _ ↦ hg_deriv x)
      obtain ⟨ξ₂, hξ₂, hsl₂⟩ := exists_hasDerivAt_eq_slope g dg hlt
        hg_cont.continuousOn (fun x _ ↦ hg_deriv x)
      have hslope_lt : g aHi / aHi < (-g aHi) / (aH - aHi) := by
        have h1 : dg ξ₁ = g aHi / aHi := by rw [hsl₁, hg0, sub_zero, sub_zero]
        have h2 : dg ξ₂ = (-g aHi) / (aH - aHi) := by rw [hsl₂, hgaH, zero_sub]
        rw [← h1, ← h2]
        exact hdg_mono (lt_trans hξ₁.2 hξ₂.1)
      rw [div_lt_div_iff₀ haHi_pos (sub_pos.mpr hlt)] at hslope_lt
      have hgaHi_neg : g aHi < 0 := by nlinarith
      dsimp [g] at hgaHi_neg
      linarith

/-! ### Section 3.2: Holling Type-I Numerical Parameter Regimes ($\epsilon = 1$) -/

/-- Section 3.2, Figure 1(a): for $a = 2.0, d = 1.5, \epsilon = 1.0$, we have $d > \epsilon$,
$T(E_1) < 0$, $D(E_1) > 0$, and $E_1(1, 0)$ is locally exponentially asymptotically stable. -/
theorem sec3_d15_predatorExtinction :
    let p : TypeIParams := ⟨2, 1, 3 / 2, by norm_num, by norm_num, by norm_num⟩
    (typeIJacobianE1 p).trace < 0 ∧
    0 < (typeIJacobianE1 p).det ∧
    (typeIJacobianE1 p).IsHurwitzStable ∧
    ∀ {r : ℝ}, 0 < r →
      ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ x : ℝ → Fin 2 → ℝ, ContinuousOn x (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (typeIVectorField p (x t)) (Set.Ici 0) t) →
          ‖x 0 - eqOne‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖x t - eqOne‖ < r ∧
            ‖x t - eqOne‖ ≤ K * Real.exp (-α * t) * ‖x 0 - eqOne‖ := by
  intro p
  have hd : p.d > p.eps := by dsimp [p]; norm_num
  have hhurw := (typeIJacobianE1_isHurwitzStable_iff p).mpr hd
  obtain ⟨htr, hdet⟩ := (Matrix.isHurwitzStable_fin_two_iff _).mp hhurw
  exact ⟨htr, hdet, hhurw, fun hr ↦ typeI_eqOne_locallyExpStable p hd hr⟩

/-- Section 3.2, Figure 1(b): for $a = 2.0, d = 0.75, \epsilon = 1.0$, we have
$1/2 \le d / \epsilon < 1$, so $E^*(0.75, y^*)$ has $T(E^*) < 0$ and is locally exponentially
asymptotically stable. -/
theorem sec3_d075_stableCoexistence :
    let p : TypeIParams := ⟨2, 1, 3 / 4, by norm_num, by norm_num, by norm_num⟩
    (typeIJacobianInterior p).trace < 0 ∧
    (typeIJacobianInterior p).IsHurwitzStable ∧
    ∀ {r : ℝ}, 0 < r →
      ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ x : ℝ → Fin 2 → ℝ, ContinuousOn x (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (typeIVectorField p (x t)) (Set.Ici 0) t) →
          ‖x 0 - p.interiorEq‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖x t - p.interiorEq‖ < r ∧
            ‖x t - p.interiorEq‖ ≤ K * Real.exp (-α * t) * ‖x 0 - p.interiorEq‖ := by
  intro p
  have hhalf : 1 / 2 ≤ p.d / p.eps := by dsimp [p]; norm_num
  have hd : p.d < p.eps := by dsimp [p]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · exact (typeI_interior_locallyExpStable_of_half_le p hhalf hd zero_lt_one).1
  · exact (typeI_interior_locallyExpStable_of_half_le p hhalf hd zero_lt_one).2.1
  · intro r hr
    exact (typeI_interior_locallyExpStable_of_half_le p hhalf hd hr).2.2

/-- Section 3.2 ($d = 0.4, \epsilon = 1.0$): the unique positive Hopf threshold $a_H$ solving
$a_H(1 - d/\epsilon) = e^{a_H d/\epsilon} - 1$ satisfies $1.906721 < a_H < 1.906722$ (matching the
reported value $a_H = 1.9067214$). -/
theorem sec3_d04_hopfThreshold_bounds :
    ∀ aH : ℝ, 0 < aH →
      aH * (1 - (2 / 5 : ℝ) / 1) = Real.exp (aH * (2 / 5 : ℝ) / 1) - 1 →
      (1906721 / 1000000 : ℝ) < aH ∧ aH < (1906722 / 1000000 : ℝ) := by
  have hLo : Real.exp ((1906721 / 1000000 : ℝ) * (2 / 5) / 1) - 1 <
      (1906721 / 1000000 : ℝ) * (1 - (2 / 5 : ℝ) / 1) := by
    have hub := exp_le_sq_half (x := (1906721 / 1000000 : ℝ) * (2 / 5) / 1)
      (by norm_num) (by norm_num)
    simp only [expUpper10, expTaylor10, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, Nat.factorial] at hub
    norm_num at hub ⊢
    linarith
  have hHi : (1906722 / 1000000 : ℝ) * (1 - (2 / 5 : ℝ) / 1) <
      Real.exp ((1906722 / 1000000 : ℝ) * (2 / 5) / 1) - 1 := by
    have hlb := exp_ge_sq_half (x := (1906722 / 1000000 : ℝ) * (2 / 5) / 1) (by norm_num)
    simp only [expTaylor10, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, Nat.factorial] at hlb
    norm_num at hlb ⊢
    linarith
  exact typeI_hopfRoot_bracket (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hLo hHi

/-- Section 3.2, Figure 1(c)–(d): at $d = 0.4, \epsilon = 1.0$, choosing $a = 2.0 > a_H$ makes
$E^*$ locally exponentially asymptotically stable ($T(E^*) < 0$), whereas choosing $a = 1.8 < a_H$
makes $T(E^*) > 0$ and $J(E^*)$ non-Hurwitz (oscillatory regime). -/
theorem sec3_d04_hopf_above_and_below :
    let pAbove : TypeIParams := ⟨2, 1, 2 / 5, by norm_num, by norm_num, by norm_num⟩
    let pBelow : TypeIParams := ⟨9 / 5, 1, 2 / 5, by norm_num, by norm_num, by norm_num⟩
    ((typeIJacobianInterior pAbove).trace < 0 ∧
      (typeIJacobianInterior pAbove).IsHurwitzStable ∧
      ∀ {r : ℝ}, 0 < r →
        ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
          ∀ x : ℝ → Fin 2 → ℝ, ContinuousOn x (Set.Ici 0) →
            (∀ t ∈ Set.Ici (0 : ℝ),
              HasDerivWithinAt x (typeIVectorField pAbove (x t)) (Set.Ici 0) t) →
            ‖x 0 - pAbove.interiorEq‖ < δ →
            ∀ t ≥ (0 : ℝ), ‖x t - pAbove.interiorEq‖ < r ∧
              ‖x t - pAbove.interiorEq‖ ≤ K * Real.exp (-α * t) * ‖x 0 - pAbove.interiorEq‖) ∧
    (0 < (typeIJacobianInterior pBelow).trace ∧
      ¬ (typeIJacobianInterior pBelow).IsHurwitzStable) := by
  intro pAbove pBelow
  obtain ⟨aH, ⟨haH_pos, haH_eq, hsub, hsup, _, _⟩, _⟩ :=
    typeI_existsUnique_hopfThreshold (eps := 1) (d := 2 / 5)
      (by norm_num) (by norm_num) (by norm_num)
  have hb := sec3_d04_hopfThreshold_bounds aH haH_pos haH_eq
  refine ⟨?_, ?_⟩
  · exact hsub pAbove rfl rfl (by dsimp [pAbove]; linarith [hb.2])
  · exact hsup pBelow rfl rfl (by dsimp [pBelow]; linarith [hb.1])

/-! ### Section 4.2: Holling Type-II Numerical Parameter Regimes ($h = 1.6, d = 0.6$) -/

/-- Section 4.2: for $h = 1.6$ and $d = 0.6$, the transcritical threshold is
$\epsilon_0 = d(1 + h) = 1.56$. -/
theorem sec4_epsZero_eq (p : TypeIIParams) (hd : p.d = 3 / 5) (hh : p.h = 8 / 5) :
    p.epsZero = 39 / 25 := by
  rw [TypeIIParams.epsZero_def, hd, hh]
  norm_num

/-- Section 4.2: for $h = 1.6$ and $d = 0.6$, the critical Hopf-existence threshold satisfies
$1.9629380029 < \epsilon_{\mathrm{critical}} < 1.9629380030$ (matching the reported value
$\epsilon_{\mathrm{critical}} = 1.9629380029920656$). -/
theorem sec4_epsCritical_bounds (p : TypeIIParams) (hd : p.d = 3 / 5) (hh : p.h = 8 / 5) :
    (19629380029 / 10000000000 : ℝ) < p.epsCritical ∧
      p.epsCritical < (19629380030 / 10000000000 : ℝ) := by
  rw [TypeIIParams.epsCritical_def, hd, hh]
  have harg : (8 / 5 : ℝ) ^ 2 + 8 / 5 + 1 = 129 / 25 := by norm_num
  rw [harg]
  have hS_lo : (22715633383 / 10000000000 : ℝ) < Real.sqrt (129 / 25) :=
    sqrt_gt_of_sq_lt (by norm_num) (by norm_num)
  have hS_hi : Real.sqrt (129 / 25) < (22715633384 / 10000000000 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hden_lo : (28715633383 / 10000000000 : ℝ) < 8 / 5 - 1 + Real.sqrt (129 / 25) := by
    linarith
  have hden_hi : 8 / 5 - 1 + Real.sqrt (129 / 25) < (28715633384 / 10000000000 : ℝ) := by
    linarith
  have hdh : (3 / 5 : ℝ) * (8 / 5) = 24 / 25 := by norm_num
  rw [hdh]
  refine ⟨?_, ?_⟩
  · have hq : (3 : ℝ) / (28715633384 / 10000000000) <
        3 / (8 / 5 - 1 + Real.sqrt (129 / 25)) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have hq' := mul_lt_mul_of_pos_left hq (by norm_num : (0 : ℝ) < 24 / 25)
    calc (19629380029 / 10000000000 : ℝ)
        < 24 / 25 + 24 / 25 * (3 / (28715633384 / 10000000000)) := by norm_num
      _ < 24 / 25 + 24 / 25 * (3 / (8 / 5 - 1 + Real.sqrt (129 / 25))) := by linarith [hq']
      _ = 24 / 25 * (1 + 3 / (8 / 5 - 1 + Real.sqrt (129 / 25))) := by ring
  · have hq : (3 : ℝ) / (8 / 5 - 1 + Real.sqrt (129 / 25)) <
        3 / (28715633383 / 10000000000) := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hq' := mul_lt_mul_of_pos_left hq (by norm_num : (0 : ℝ) < 24 / 25)
    calc 24 / 25 * (1 + 3 / (8 / 5 - 1 + Real.sqrt (129 / 25)))
        = 24 / 25 + 24 / 25 * (3 / (8 / 5 - 1 + Real.sqrt (129 / 25))) := by ring
      _ < 24 / 25 + 24 / 25 * (3 / (28715633383 / 10000000000)) := by linarith [hq']
      _ < 19629380030 / 10000000000 := by norm_num

/-- Section 4.2, Figure 2(a)–(c): for $h = 1.6, d = 0.6, a = 3.0$ and
$\epsilon \in \{0.5, 1.0, 1.5\}$, we have $\epsilon < \epsilon_0 = 1.56$ and $E_1(1, 0)$ is
locally exponentially asymptotically stable. -/
theorem sec4_fig2_predatorExtinction (eps : ℝ)
    (heps_mem : eps = 1 / 2 ∨ eps = 1 ∨ eps = 3 / 2) :
    let p : TypeIIParams :=
      ⟨3, eps, 3 / 5, 8 / 5, by norm_num, by rcases heps_mem with rfl | rfl | rfl <;> norm_num,
        by norm_num, by norm_num⟩
    p.eps < p.epsZero ∧
    (typeIIJacobianE1 p).IsHurwitzStable ∧
    ∀ {r : ℝ}, 0 < r →
      ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ x : ℝ → Fin 2 → ℝ, ContinuousOn x (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (typeIIVectorField p (x t)) (Set.Ici 0) t) →
          ‖x 0 - eqOne‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖x t - eqOne‖ < r ∧
            ‖x t - eqOne‖ ≤ K * Real.exp (-α * t) * ‖x 0 - eqOne‖ := by
  intro p
  have heps : p.eps < p.epsZero := by
    rw [sec4_epsZero_eq p rfl rfl]
    rcases heps_mem with rfl | rfl | rfl <;> dsimp [p] <;> norm_num
  exact ⟨heps, (typeIIJacobianE1_isHurwitzStable_iff p).mpr heps,
    fun hr ↦ typeII_eqOne_locallyExpStable heps hr⟩

/-- Section 4.2, Figure 3(a)–(c): for $h = 1.6, d = 0.6, a = 3.0$ and
$\epsilon \in \{1.6, 1.7, 1.8\}$, we have $\epsilon_0 < \epsilon < \epsilon_{\mathrm{critical}}$,
$T(E^*) < 0$, and $E^*(x^*, y^*)$ is locally exponentially asymptotically stable. -/
theorem sec4_fig3_stableCoexistence (eps : ℝ)
    (heps_mem : eps = 8 / 5 ∨ eps = 17 / 10 ∨ eps = 9 / 5) :
    let p : TypeIIParams :=
      ⟨3, eps, 3 / 5, 8 / 5, by norm_num, by rcases heps_mem with rfl | rfl | rfl <;> norm_num,
        by norm_num, by norm_num⟩
    p.epsZero < p.eps ∧
    p.eps < p.epsCritical ∧
    (typeIIJacobianInterior p).trace < 0 ∧
    (typeIIJacobianInterior p).IsHurwitzStable ∧
    ∀ {r : ℝ}, 0 < r →
      ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ x : ℝ → Fin 2 → ℝ, ContinuousOn x (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (typeIIVectorField p (x t)) (Set.Ici 0) t) →
          ‖x 0 - p.interiorEq‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖x t - p.interiorEq‖ < r ∧
            ‖x t - p.interiorEq‖ ≤ K * Real.exp (-α * t) * ‖x 0 - p.interiorEq‖ := by
  intro p
  have heps0 : p.epsZero < p.eps := by
    rw [sec4_epsZero_eq p rfl rfl]
    rcases heps_mem with rfl | rfl | rfl <;> dsimp [p] <;> norm_num
  have hcrit : p.eps < p.epsCritical := by
    have hb := (sec4_epsCritical_bounds p rfl rfl).1
    rcases heps_mem with rfl | rfl | rfl <;> dsimp [p] at hb ⊢ <;> norm_num at hb ⊢ <;> linarith
  have hstab := typeII_interior_locallyExpStable_of_le_epsCritical heps0 hcrit.le zero_lt_one
  exact ⟨heps0, hcrit, hstab.1, hstab.2.1,
    fun hr ↦ (typeII_interior_locallyExpStable_of_le_epsCritical heps0 hcrit.le hr).2.2⟩

/-- Section 4.2, Figure 4(a)–(b): for $h = 1.6, d = 0.6$, at both
$\epsilon = \epsilon_{\mathrm{critical}} - 0.15$ and $\epsilon = \epsilon_{\mathrm{critical}}$,
every $a > 0$ satisfies $T(E^*) < 0$ and $(typeIIJacobianInterior p).trace ≠ 0$ (so no nontrivial
root $a_H > 0$ of the trace-zero equation exists). -/
theorem sec4_fig4ab_no_positive_root (p : TypeIIParams) (hd : p.d = 3 / 5) (hh : p.h = 8 / 5)
    (heps_case : p.eps = p.epsCritical - 3 / 20 ∨ p.eps = p.epsCritical) :
    p.epsZero < p.eps ∧ p.eps ≤ p.epsCritical ∧
      (typeIIJacobianInterior p).trace < 0 ∧ (typeIIJacobianInterior p).trace ≠ 0 := by
  have heps0_eq := sec4_epsZero_eq p hd hh
  have hcrit_b := sec4_epsCritical_bounds p hd hh
  have heps0 : p.epsZero < p.eps := by
    rcases heps_case with h1 | h2 <;> linarith [hcrit_b.1]
  have hcrit : p.eps ≤ p.epsCritical := by
    rcases heps_case with h1 | h2 <;> linarith
  exact ⟨heps0, hcrit,
    (typeII_interior_locallyExpStable_of_le_epsCritical heps0 hcrit zero_lt_one).1,
    typeII_no_positive_trace_zero_of_le_epsCritical heps0 hcrit⟩

/-- Section 4.2, Figure 4(c): for $h = 1.6, d = 0.6$ and
$\epsilon = \epsilon_{\mathrm{critical}} + 0.15$, we have $\epsilon > \epsilon_{\mathrm{critical}}$,
$1 + 2 h x^* - h > 0$, and the unique positive root $a_H$ of the trace-zero equation lies in
$(1.64, 1.66)$. -/
theorem sec4_fig4c_hopfThreshold_bounds :
    let d : ℝ := 3 / 5
    let h : ℝ := 8 / 5
    let epsCrit : ℝ := d * h * (1 + 3 / (h - 1 + Real.sqrt (h ^ 2 + h + 1)))
    let eps : ℝ := epsCrit + 3 / 20
    let xS : ℝ := d / (eps - d * h)
    let m : ℝ := (1 - xS) * (1 + h * xS) / (1 + 2 * h * xS - h)
    0 < 1 + 2 * h * xS - h ∧
    ∀ aH : ℝ, 0 < aH → Real.exp (aH * xS) - 1 = m * aH →
      (164 / 100 : ℝ) < aH ∧ aH < (166 / 100 : ℝ) := by
  intro d h epsCrit eps xS m
  let p0 : TypeIIParams := ⟨1, 2, d, h, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hcrit_b : (19629380029 / 10000000000 : ℝ) < epsCrit ∧
      epsCrit < (19629380030 / 10000000000 : ℝ) := by
    simpa [epsCrit, TypeIIParams.epsCritical_def] using
      sec4_epsCritical_bounds p0 rfl rfl
  have heps_lo : (21129380029 / 10000000000 : ℝ) < eps := by dsimp [eps]; linarith [hcrit_b.1]
  have heps_hi : eps < (21129380030 / 10000000000 : ℝ) := by dsimp [eps]; linarith [hcrit_b.2]
  have hxS_lo : (520409 / 1000000 : ℝ) < xS := by
    dsimp [xS, d, h]
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hxS_hi : xS < (520410 / 1000000 : ℝ) := by
    dsimp [xS, d, h]
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hden_lo : (1065308 / 1000000 : ℝ) < 1 + 2 * h * xS - h := by dsimp [h]; linarith
  have hden_hi : 1 + 2 * h * xS - h < (1065313 / 1000000 : ℝ) := by dsimp [h]; linarith
  have hden_pos : 0 < 1 + 2 * h * xS - h := by dsimp [h]; linarith
  have hnum_lo : (878922 / 1000000 : ℝ) < (1 - xS) * (1 + h * xS) := by
    dsimp [h]
    nlinarith
  have hnum_hi : (1 - xS) * (1 + h * xS) < (878926 / 1000000 : ℝ) := by
    dsimp [h]
    nlinarith
  have hm_lo : (82503 / 100000 : ℝ) < m := by
    dsimp [m]
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  have hm_hi : m < (82505 / 100000 : ℝ) := by
    dsimp [m]
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  refine ⟨hden_pos, ?_⟩
  have hLo : Real.exp ((164 / 100 : ℝ) * xS) - 1 < m * (164 / 100 : ℝ) := by
    have hexp_mono : Real.exp ((164 / 100 : ℝ) * xS) ≤
        Real.exp ((164 / 100 : ℝ) * (520410 / 1000000)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hub := exp_le_sq_half (x := (164 / 100 : ℝ) * (520410 / 1000000))
      (by norm_num) (by norm_num)
    simp only [expUpper10, expTaylor10, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, Nat.factorial] at hub
    norm_num at hub
    nlinarith
  have hHi : m * (166 / 100 : ℝ) < Real.exp ((166 / 100 : ℝ) * xS) - 1 := by
    have hexp_mono : Real.exp ((166 / 100 : ℝ) * (520409 / 1000000)) ≤
        Real.exp ((166 / 100 : ℝ) * xS) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hlb := exp_ge_sq_half (x := (166 / 100 : ℝ) * (520409 / 1000000)) (by norm_num)
    simp only [expTaylor10, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, Nat.factorial] at hlb
    norm_num at hlb
    nlinarith
  exact typeII_hopfRoot_bracket (by linarith) (by norm_num) (by norm_num) hLo hHi

/-- Section 4.2, Figure 5: for $h = 1.6, d = 0.6, \epsilon = 2.2$, we have
$\epsilon > \epsilon_{\mathrm{critical}}$, $1 + 2 h x^* - h = 147 / 155 > 0$, and the unique
positive Hopf threshold satisfies $2.588829 < a_H < 2.588830$ (matching the reported value
$a_H = 2.58882981$). -/
theorem sec4_fig5_hopfThreshold_bounds :
    let d : ℝ := 3 / 5
    let h : ℝ := 8 / 5
    let eps : ℝ := 11 / 5
    let xS : ℝ := d / (eps - d * h)
    let m : ℝ := (1 - xS) * (1 + h * xS) / (1 + 2 * h * xS - h)
    xS = 15 / 31 ∧
    1 + 2 * h * xS - h = 147 / 155 ∧
    m = 4400 / 4557 ∧
    ∀ aH : ℝ, 0 < aH → Real.exp (aH * xS) - 1 = m * aH →
      (2588829 / 1000000 : ℝ) < aH ∧ aH < (2588830 / 1000000 : ℝ) := by
  intro d h eps xS m
  have hxS : xS = 15 / 31 := by dsimp [xS, d, h, eps]; norm_num
  have hden : 1 + 2 * h * xS - h = 147 / 155 := by rw [hxS]; dsimp [h]; norm_num
  have hm : m = 4400 / 4557 := by dsimp [m]; rw [hden, hxS]; dsimp [h]; norm_num
  refine ⟨hxS, hden, hm, ?_⟩
  rw [hxS, hm]
  have hLo : Real.exp ((2588829 / 1000000 : ℝ) * (15 / 31)) - 1 <
      (4400 / 4557 : ℝ) * (2588829 / 1000000) := by
    have hub := exp_le_sq_half (x := (2588829 / 1000000 : ℝ) * (15 / 31))
      (by norm_num) (by norm_num)
    simp only [expUpper10, expTaylor10, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, Nat.factorial] at hub
    norm_num at hub ⊢
    linarith
  have hHi : (4400 / 4557 : ℝ) * (2588830 / 1000000) <
      Real.exp ((2588830 / 1000000 : ℝ) * (15 / 31)) - 1 := by
    have hlb := exp_ge_sq_half (x := (2588830 / 1000000 : ℝ) * (15 / 31)) (by norm_num)
    simp only [expTaylor10, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, Nat.factorial] at hlb
    norm_num at hlb ⊢
    linarith
  exact typeII_hopfRoot_bracket (by norm_num) (by norm_num) (by norm_num) hLo hHi

/-- Section 4.2, Figure 5(a)–(c): for $h = 1.6, d = 0.6, \epsilon = 2.2$, $a = 2.7 > a_H$
(Figure 5(a)) gives local exponential asymptotic stability of $E^*$ ($T(E^*) < 0$), whereas
$a = 2.55 < a_H$ (Figure 5(b)) and $a = 2.0 < a_H$ (Figure 5(c)) give $T(E^*) > 0$
(oscillatory regime). -/
theorem sec4_fig5_benchmarks :
    let p27 : TypeIIParams :=
      ⟨27 / 10, 11 / 5, 3 / 5, 8 / 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let p255 : TypeIIParams :=
      ⟨255 / 100, 11 / 5, 3 / 5, 8 / 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let p20 : TypeIIParams :=
      ⟨2, 11 / 5, 3 / 5, 8 / 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    ((typeIIJacobianInterior p27).trace < 0 ∧
      (typeIIJacobianInterior p27).IsHurwitzStable ∧
      ∀ {r : ℝ}, 0 < r →
        ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
          ∀ x : ℝ → Fin 2 → ℝ, ContinuousOn x (Set.Ici 0) →
            (∀ t ∈ Set.Ici (0 : ℝ),
              HasDerivWithinAt x (typeIIVectorField p27 (x t)) (Set.Ici 0) t) →
            ‖x 0 - p27.interiorEq‖ < δ →
            ∀ t ≥ (0 : ℝ), ‖x t - p27.interiorEq‖ < r ∧
              ‖x t - p27.interiorEq‖ ≤ K * Real.exp (-α * t) * ‖x 0 - p27.interiorEq‖) ∧
    0 < (typeIIJacobianInterior p255).trace ∧
    0 < (typeIIJacobianInterior p20).trace := by
  intro p27 p255 p20
  have hcrit : (3 / 5 : ℝ) * (8 / 5) *
      (1 + 3 / ((8 / 5 : ℝ) - 1 + Real.sqrt ((8 / 5 : ℝ) ^ 2 + 8 / 5 + 1))) < 11 / 5 := by
    have hb := (sec4_epsCritical_bounds p27 rfl rfl).2
    rw [TypeIIParams.epsCritical_def] at hb
    dsimp [p27] at hb
    linarith
  have hden : 0 < 1 + 2 * (8 / 5 : ℝ) * ((3 / 5) / (11 / 5 - (3 / 5) * (8 / 5))) - 8 / 5 := by
    norm_num
  obtain ⟨aH, ⟨haH_pos, haH_eq⟩, _⟩ :=
    typeII_existsUnique_hopfThreshold (eps := 11 / 5) (d := 3 / 5) (h := 8 / 5)
      (by norm_num) (by norm_num) hcrit hden
  obtain ⟨_, hwall⟩ :=
    typeII_hopfThreshold_dichotomy (eps := 11 / 5) (d := 3 / 5) (h := 8 / 5) (aH := aH)
      (by norm_num) (by norm_num) hcrit hden haH_pos haH_eq
  have hb := sec4_fig5_hopfThreshold_bounds.2.2.2 aH haH_pos haH_eq
  refine ⟨?_, ?_, ?_⟩
  · exact (hwall p27 rfl rfl rfl).1 (by dsimp [p27]; linarith [hb.2])
  · exact (hwall p255 rfl rfl rfl).2.1 (by dsimp [p255]; linarith [hb.1])
  · exact (hwall p20 rfl rfl rfl).2.1 (by dsimp [p20]; linarith [hb.1])

/-! ### Compiling Counterexamples for Source Discrepancies (`README.md#formalization-notes`) -/

/-- Counterexample for Section 3.1.1 (`Allee_effect_in_prey_arxiv.tex`, line 192): at
$a = \ln 2, \epsilon = 1/2, d = 1$, we have $d > \epsilon > 0$, $d - \epsilon < 1$, and
$(T(E_1))^2 = 4 D(E_1)$, while $a = -\ln(1 + \epsilon - d)$ and $a \ne -\ln(1 + d - \epsilon)$
(the printed formula $-\ln(1 + d - \epsilon) = -\ln(3/2)$ is strictly negative). -/
theorem erratum_sec3_discriminant_threshold :
    ∃ p : TypeIParams,
      p.d > p.eps ∧
      p.d - p.eps < 1 ∧
      (typeIJacobianE1 p).trace ^ 2 = 4 * (typeIJacobianE1 p).det ∧
      p.a = -Real.log (1 + p.eps - p.d) ∧
      p.a ≠ -Real.log (1 + p.d - p.eps) := by
  refine ⟨⟨Real.log 2, 1 / 2, 1, Real.log_pos (by norm_num), by norm_num, by norm_num⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · rw [← sub_eq_zero, typeIJacobianE1_discriminant_eq]
    simp only [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · simp only [show (1 : ℝ) + 1 / 2 - 1 = 2⁻¹ by norm_num, Real.log_inv, neg_neg]
  · intro heq
    have ha_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hneg : -Real.log (1 + (1 : ℝ) - 1 / 2) < 0 :=
      neg_lt_zero.mpr (Real.log_pos (by norm_num))
    linarith

/-- Counterexample for Section 4 (`Allee_effect_in_prey_arxiv.tex`, lines 256–282): when
$A = 2 \ne 1$ and $\bar{h} = K = \bar{r} = \bar{a} = \bar{\epsilon} = D = 1$, using the paper's
printed formula $h = A \bar{h} K = 2$ (instead of $h = \bar{h} K = 1$) fails to match the rescaled
dimensional Holling type-II vector field at $(N, P) = (1, 1)$. -/
theorem erratum_sec4_typeII_rescaling_counterexample :
    ∃ p : DimTypeIIParams, ∃ N P : ℝ,
      let wrongParams : TypeIIParams :=
        ⟨p.aBar * p.K, p.epsBar * p.A * p.K / p.rBar, p.D / p.rBar, p.A * p.hBar * p.K,
          mul_pos p.aBar_pos p.K_pos,
          div_pos (mul_pos (mul_pos p.epsBar_pos p.A_pos) p.K_pos) p.rBar_pos,
          div_pos p.D_pos p.rBar_pos,
          mul_pos (mul_pos p.A_pos p.hBar_pos) p.K_pos⟩
      ![(1 / p.K) * (dimTypeIIVectorField p ![N, P] 0 / p.rBar),
        (p.A / p.rBar) * (dimTypeIIVectorField p ![N, P] 1 / p.rBar)] ≠
        typeIIVectorField wrongParams ![(1 / p.K) * N, (p.A / p.rBar) * P] := by
  let p : DimTypeIIParams :=
    ⟨1, 1, 1, 2, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  refine ⟨p, 1, 1, ?_⟩
  intro wrongParams heq
  have h0 := congrFun heq 0
  simp only [p, wrongParams, dimTypeIIVectorField_apply_zero, typeIIVectorField_apply_zero,
    alleeFunc_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  norm_num at h0

/-- Counterexample for Section 4.1.2 (`Allee_effect_in_prey_arxiv.tex`, lines 338–354): at
$a = 1, \epsilon = 7, d = 1, h = 2$, we have $\epsilon > \epsilon_{\mathrm{critical}}$ and
$\epsilon > \epsilon_0$, yet $1 + 2 h x^* - h = -1/5 < 0$, the divided slope inequality
$x^* \le (1 - x^*)(1 + h x^*)/(1 + 2 h x^* - h)$ fails, and $T(E^*) > 0$ for all $a > 0$. -/
theorem erratum_sec4_nonpos_denom_counterexample :
    ∃ p : TypeIIParams,
      p.epsZero < p.eps ∧
      p.epsCritical < p.eps ∧
      1 + 2 * p.h * p.xStar - p.h < 0 ∧
      ¬ (p.xStar ≤ (1 - p.xStar) * (1 + p.h * p.xStar) / (1 + 2 * p.h * p.xStar - p.h)) ∧
      0 < (typeIIJacobianInterior p).trace := by
  let p : TypeIIParams := ⟨1, 7, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have heps0 : p.epsZero < p.eps := by
    rw [TypeIIParams.epsZero_def]
    dsimp [p]
    norm_num
  have hcrit : p.epsCritical < p.eps := by
    rw [TypeIIParams.epsCritical_def]
    dsimp [p]
    have hS : (2 : ℝ) < Real.sqrt (2 ^ 2 + 2 + 1) :=
      sqrt_gt_of_sq_lt (by norm_num) (by norm_num)
    have hq : (3 : ℝ) / (2 - 1 + Real.sqrt (2 ^ 2 + 2 + 1)) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  have hx : p.xStar = 1 / 5 := by
    rw [TypeIIParams.xStar_def]
    dsimp [p]
    norm_num
  have hden : 1 + 2 * p.h * p.xStar - p.h < 0 := by
    rw [hx]
    dsimp [p]
    norm_num
  refine ⟨p, heps0, hcrit, hden, ?_, typeII_trace_pos_of_nonpos_denom heps0 hden.le⟩
  rw [hx]
  dsimp [p]
  norm_num

/-- Counterexample for Section 4.2 (`Allee_effect_in_prey_arxiv.tex`, line 397): at
$h = 1.6, d = 0.6, \epsilon = \epsilon_{\mathrm{critical}} + 0.15$ (Figure 4(c)), evaluating at the
text's printed value $a = 2.58882981$ (which is the root for $\epsilon = 2.2$ in Figure 5) gives
$T(E^*) < 0$ rather than $T(E^*) = 0$. -/
theorem erratum_sec4_fig4c_root_counterexample :
    ∃ p : TypeIIParams,
      p.d = 3 / 5 ∧
      p.h = 8 / 5 ∧
      p.eps = p.epsCritical + 3 / 20 ∧
      p.a = 258882981 / 100000000 ∧
      p.epsCritical < p.eps ∧
      (typeIIJacobianInterior p).trace < 0 ∧
      (typeIIJacobianInterior p).trace ≠ 0 := by
  let d : ℝ := 3 / 5
  let h : ℝ := 8 / 5
  let epsCrit : ℝ := d * h * (1 + 3 / (h - 1 + Real.sqrt (h ^ 2 + h + 1)))
  have hcrit_pos : 0 < epsCrit := by
    dsimp [epsCrit, d, h]
    have hS : 0 < Real.sqrt ((8 / 5 : ℝ) ^ 2 + 8 / 5 + 1) := Real.sqrt_pos.mpr (by norm_num)
    positivity
  let p : TypeIIParams :=
    ⟨258882981 / 100000000, epsCrit + 3 / 20, d, h,
      by norm_num, by linarith, by norm_num, by norm_num⟩
  have hcrit_eq : p.epsCritical = epsCrit := by
    rw [TypeIIParams.epsCritical_def]
  have hcrit_lt : p.epsCritical < p.eps := by
    rw [hcrit_eq]
    dsimp [p]
    linarith
  have heps0 : p.epsZero < p.eps := (typeII_epsZero_lt_epsCritical p).2.trans hcrit_lt
  obtain ⟨aH, ⟨haH_pos, haH_eq⟩, _⟩ :=
    typeII_existsUnique_hopfThreshold (eps := p.eps) (d := d) (h := h)
      (by norm_num) (by norm_num) (by simpa [hcrit_eq] using hcrit_lt)
      (by simpa [TypeIIParams.xStar_def] using sec4_fig4c_hopfThreshold_bounds.1)
  have hdich :=
    typeII_hopfThreshold_dichotomy (eps := p.eps) (d := d) (h := h) (aH := aH)
      (by norm_num) (by norm_num) (by simpa [hcrit_eq] using hcrit_lt)
      (by simpa [TypeIIParams.xStar_def] using sec4_fig4c_hopfThreshold_bounds.1)
      haH_pos haH_eq
  have hb := sec4_fig4c_hopfThreshold_bounds.2 aH haH_pos haH_eq
  have htr : (typeIIJacobianInterior p).trace < 0 :=
    ((hdich.2 p rfl rfl rfl).1 (by dsimp [p]; linarith [hb.2])).1
  exact ⟨p, rfl, rfl, hcrit_eq.symm ▸ rfl, rfl, hcrit_lt, htr, htr.ne⟩

end Papers.arxiv_2503_01250
