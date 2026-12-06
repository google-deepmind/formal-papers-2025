module

/- Source paper attribution (adapted work):
Alberto Domínguez Corella and Vladimir M. Veliov, "Hölder Regularity in Bang-Bang Type Affine
Optimal Control Problems", arXiv:2511.14459v1 (2025-11-18; LNCS 13127, 2022, pp. 306-313,
DOI: 10.1007/978-3-030-97549-4_35), https://arxiv.org/abs/2511.14459v1.
Copyright © 2022–2025 Alberto Domínguez Corella and Vladimir M. Veliov.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2511_14459.GronwallBounds

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Main Theorem: Hölder Strong Metric Subregularity of the Optimality Map (`arXiv:2511.14459`)

This module formalizes Theorem 2.1 of Alberto Domínguez Corella and Vladimir M. Veliov,
*Hölder Regularity in Bang-Bang Type Affine Optimal Control Problems* (`arXiv:2511.14459`,
`Sozopol_rev1.tex`), Sections 2 and 3.

## Main declarations

- `Papers.«arxiv-2511.14459».AffineControlProblem.holder_subregularity_of_l1_bound`:
  the sharper $L^1$-localized inequality of Theorem 2.1 (lines 380–388): under
  Assumptions 1–3 (with continuous reference switching function $\hat\sigma$ on $[0, T]$ and
  $\nu \ge 1$), there exist $a, b, \kappa > 0$ such that for every $y = (x, p, u) \in \mathcal{Y}$
  and $z \in \mathcal{Z}$ with $z \in \Phi(y)$, $\|u - \hat u\|_1 \le a$, and
  $d_{\mathcal{Z}}(z, 0) \le b$, one has
  $d_{\mathcal{Y}}(y, \hat y) \le \kappa \, d_{\mathcal{Z}}(z, 0)^{1 / \nu^2}$.
- `Papers.«arxiv-2511.14459».AffineControlProblem` (via
  `isHolderStronglyMetricallySubregularAt_optimalityMap`):
  Theorem 2.1, second claim (lines 389–390): the optimality map
  $\Phi : \mathcal{Y} \rightrightarrows \mathcal{Z}$ satisfies
  `VariationalAnalysis.IsHolderStronglyMetricallySubregularAt` at $(\hat y, 0)$ with exponent
  $1 / \nu^2$.

## Source correspondence

- `Sozopol_rev1.tex` (`arXiv:2511.14459`):
  - Lines 380–391 (Theorem 2.1), lines 468–502:
    `holder_subregularity_of_l1_bound`,
    `isHolderStronglyMetricallySubregularAt_optimalityMap`.

## Formalization notes

See `README.md#formalization-notes` for the misprinted exponent
$d_{\mathcal{Z}}(z, \hat z)^{-\nu^2}$ in the display on line 387 (whose intended and proved
exponent is $1 / \nu^2$, lines 390 and 499), for the implicit continuity of $\hat\sigma$ on
$[0, T]$, and for the omitted constant factor $\kappa_1$ from Lemma 3 on line 497.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_14459

namespace AffineControlProblem

variable {n m : ℕ} (P : AffineControlProblem n m)

/-- Measurability of the Carathéodory composition `t ↦ φ t (x t)` on `[0, T]` when `x` is
continuous on `[0, T]`, `φ · x₀` is measurable for each fixed `x₀`, and `φ t ·` is uniformly
Lipschitz on `[0, T]`. -/
private lemma aestronglyMeasurable_caratheodory_comp
    {F : Type*} [NormedAddCommGroup F]
    (x : W11Interval P.T n) (φ : ℝ → EuclideanSpace ℝ (Fin n) → F) {L : ℝ} (hL : 0 ≤ L)
    (hφm : ∀ v, AEStronglyMeasurable (fun t ↦ φ t v) (volume.restrict (Icc (0 : ℝ) P.T)))
    (hφl : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ v₁ v₂, ‖φ t v₁ - φ t v₂‖ ≤ L * ‖v₁ - v₂‖) :
    AEStronglyMeasurable (fun t ↦ φ t (x t)) (volume.restrict (Icc (0 : ℝ) P.T)) := by
  let app : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun k t ↦
    x (P.T * ((Nat.floor ((2 ^ k : ℝ) * t / P.T) : ℕ) : ℝ) / (2 ^ k : ℝ))
  have hconv : ∀ t ∈ Icc (0 : ℝ) P.T,
      Tendsto (fun k ↦ φ t (app k t)) atTop (𝓝 (φ t (x t))) := by
    intro t ht
    have happ_t : Tendsto (fun k ↦ app k t) atTop (𝓝 (x t)) := by
      have hcont_t : ContinuousWithinAt x (Icc (0 : ℝ) P.T) t :=
        x.continuousOn P.hT.le t ht
      refine hcont_t.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
      · rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (P.T / ε)
        refine ⟨N, fun k hk ↦ ?_⟩
        rw [Real.dist_eq]
        have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
        have harg_nn : 0 ≤ (2 ^ k : ℝ) * t / P.T := by
          have := ht.1; have := P.hT; positivity
        have hfl1 : ((Nat.floor ((2 ^ k : ℝ) * t / P.T) : ℕ) : ℝ) ≤
            (2 ^ k : ℝ) * t / P.T := Nat.floor_le harg_nn
        have hfl2 : (2 ^ k : ℝ) * t / P.T - 1 <
            ((Nat.floor ((2 ^ k : ℝ) * t / P.T) : ℕ) : ℝ) := by
          linarith [Nat.lt_floor_add_one ((2 ^ k : ℝ) * t / P.T)]
        have hpt_le : P.T * ((Nat.floor ((2 ^ k : ℝ) * t / P.T) : ℕ) : ℝ) /
            (2 ^ k : ℝ) ≤ t := by
          rw [div_le_iff₀ h2k_pos]
          have := mul_le_mul_of_nonneg_left hfl1 P.hT.le
          have hsimp : P.T * ((2 ^ k : ℝ) * t / P.T) = t * (2 ^ k : ℝ) := by
            field_simp [P.hT.ne']
          linarith
        have hpt_ge : t - P.T / (2 ^ k : ℝ) <
            P.T * ((Nat.floor ((2 ^ k : ℝ) * t / P.T) : ℕ) : ℝ) / (2 ^ k : ℝ) := by
          rw [lt_div_iff₀ h2k_pos]
          have := mul_lt_mul_of_pos_left hfl2 P.hT
          have hsimp : P.T * ((2 ^ k : ℝ) * t / P.T - 1) =
              (t - P.T / (2 ^ k : ℝ)) * (2 ^ k : ℝ) := by
            field_simp [P.hT.ne', h2k_pos.ne']
          linarith
        have habs :
            |P.T * ((Nat.floor ((2 ^ k : ℝ) * t / P.T) : ℕ) : ℝ) / (2 ^ k : ℝ) - t| <
            P.T / (2 ^ k : ℝ) := by
          rw [abs_lt]; constructor <;> linarith
        have hk_lt : (N : ℝ) ≤ (2 ^ k : ℝ) := by
          have h1 : N ≤ k := hk
          have h2 : k < 2 ^ k := Nat.lt_two_pow_self
          exact_mod_cast (h1.trans h2.le)
        have hdiv_lt : P.T / (2 ^ k : ℝ) < ε := by
          rw [div_lt_iff₀ h2k_pos]
          have hN' : P.T < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
          nlinarith
        exact habs.trans hdiv_lt
      · refine Eventually.of_forall fun k ↦ ?_
        have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
        have hT0 : 0 ≤ P.T := P.hT.le
        have harg_nn : 0 ≤ (2 ^ k : ℝ) * t / P.T := by
          have := ht.1; positivity
        have hfl1 : ((Nat.floor ((2 ^ k : ℝ) * t / P.T) : ℕ) : ℝ) ≤
            (2 ^ k : ℝ) * t / P.T := Nat.floor_le harg_nn
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ h2k_pos]
        have := mul_le_mul_of_nonneg_left hfl1 hT0
        have hsimp : P.T * ((2 ^ k : ℝ) * t / P.T) = t * (2 ^ k : ℝ) := by
          field_simp [P.hT.ne']
        have ht2 : t * (2 ^ k : ℝ) ≤ P.T * (2 ^ k : ℝ) :=
          mul_le_mul_of_nonneg_right ht.2 h2k_pos.le
        linarith
    rw [Metric.tendsto_atTop] at happ_t ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := happ_t (ε / (L + 1)) (div_pos hε (by linarith))
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hlip_k := hφl t ht (app k t) (x t)
    have hd := hN k hk
    rw [dist_eq_norm] at hd
    calc ‖φ t (app k t) - φ t (x t)‖ ≤ L * ‖app k t - x t‖ := hlip_k
      _ ≤ (L + 1) * ‖app k t - x t‖ := by nlinarith [norm_nonneg (app k t - x t)]
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hd (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hmeas_k : ∀ k : ℕ,
      AEStronglyMeasurable (fun t ↦ φ t (app k t)) (volume.restrict (Icc (0 : ℝ) P.T)) := by
    intro k
    let g : ℕ → ℝ → F := fun j t ↦ φ t (x (P.T * (j : ℝ) / (2 ^ k : ℝ)))
    have hg_m : ∀ j : ℕ, AEStronglyMeasurable (g j) (volume.restrict (Icc (0 : ℝ) P.T)) :=
      fun j ↦ hφm _
    have hind : ∀ j : ℕ,
        AEStronglyMeasurable
          (({t : ℝ | Nat.floor ((2 ^ k : ℝ) * t / P.T) = j}).indicator (g j))
          (volume.restrict (Icc (0 : ℝ) P.T)) := fun j ↦ by
      refine (hg_m j).indicator ?_
      have hfl_m : Measurable (fun t : ℝ ↦ Nat.floor ((2 ^ k : ℝ) * t / P.T)) :=
        Nat.measurable_floor.comp ((measurable_id.const_mul _).div_const _)
      exact hfl_m (measurableSet_singleton j)
    have hsum_m : AEStronglyMeasurable
        (fun t ↦ ∑ j ∈ Finset.range (2 ^ k + 1),
          ({t : ℝ | Nat.floor ((2 ^ k : ℝ) * t / P.T) = j}).indicator (g j) t)
        (volume.restrict (Icc (0 : ℝ) P.T)) :=
      Finset.aestronglyMeasurable_fun_sum (Finset.range (2 ^ k + 1)) fun j _ ↦ hind j
    refine hsum_m.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
    have hle_2k : (2 ^ k : ℝ) * t / P.T ≤ (2 ^ k : ℝ) := by
      rw [div_le_iff₀ P.hT]
      nlinarith [ht.2]
    have hfl_lt : Nat.floor ((2 ^ k : ℝ) * t / P.T) < 2 ^ k + 1 := by
      have : Nat.floor ((2 ^ k : ℝ) * t / P.T) ≤ 2 ^ k :=
        Nat.floor_le_of_le (by exact_mod_cast hle_2k)
      omega
    rw [Finset.sum_eq_single (Nat.floor ((2 ^ k : ℝ) * t / P.T))]
    · simp [g, app]
    · intro j _ hne
      exact indicator_of_notMem (by simp [Ne.symm hne]) _
    · intro hnot
      exact absurd (Finset.mem_range.mpr hfl_lt) hnot
  exact aestronglyMeasurable_of_tendsto_ae atTop hmeas_k
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hconv t ht)

/-- Helper proving integrability of `t ↦ ⟪σ[u](t), u(t) - uHat(t)⟫` on `[0, T]`. -/
private lemma integrableOn_inner_switching_sub {Z : Set ℝ}
    (hA1 : P.SatisfiesAssumption1) {Cσ D Mσ α₀ : ℝ} (hCσ : 0 ≤ Cσ)
    (hUdiam : ∀ v₁ ∈ P.U, ∀ v₂ ∈ P.U, ‖v₁ - v₂‖ ≤ D)
    (xu pu : W11Interval P.T n) (u uHat : AdmissibleControl P.T P.U Z)
    (σHat : ℝ → EuclideanSpace ℝ (Fin m))
    (hMσ : ∀ t ∈ Icc (0 : ℝ) P.T, ‖σHat t‖ ≤ Mσ)
    (hσ_diff : ∀ t ∈ Icc (0 : ℝ) P.T, ‖P.switchingFunOfPair xu pu t - σHat t‖ ≤ Cσ * α₀) :
    IntegrableOn (fun t ↦ ⟪P.switchingFunOfPair xu pu t, u.rep t - uHat.rep t⟫)
      (Icc (0 : ℝ) P.T) := by
  have hσu_bnd : ∀ t ∈ Icc (0 : ℝ) P.T,
      ‖P.switchingFunOfPair xu pu t‖ ≤ max Mσ 0 + Cσ * α₀ := fun t ht ↦ by
    calc ‖P.switchingFunOfPair xu pu t‖
        = ‖σHat t + (P.switchingFunOfPair xu pu t - σHat t)‖ := by abel_nf
      _ ≤ ‖σHat t‖ + ‖P.switchingFunOfPair xu pu t - σHat t‖ := norm_add_le _ _
      _ ≤ max Mσ 0 + Cσ * α₀ :=
          add_le_add ((hMσ t ht).trans (le_max_left _ _)) (hσ_diff t ht)
  obtain ⟨L, hL, _, _, _, hBmeas, _, hsmeas, _, _, _, hLip, _⟩ := hA1.lip_exists
  have hB_meas : AEStronglyMeasurable (fun t ↦ P.B t (xu t))
      (volume.restrict (Icc (0 : ℝ) P.T)) :=
    P.aestronglyMeasurable_caratheodory_comp xu P.B hL hBmeas
      (fun t ht x₁ x₂ ↦ (hLip t ht x₁ x₂).2.1)
  have hs_meas : AEStronglyMeasurable (fun t ↦ P.s t (xu t))
      (volume.restrict (Icc (0 : ℝ) P.T)) :=
    P.aestronglyMeasurable_caratheodory_comp xu P.s hL hsmeas
      (fun t ht x₁ x₂ ↦ (hLip t ht x₁ x₂).2.2.2.1)
  have hpu_meas : AEStronglyMeasurable pu (volume.restrict (Icc (0 : ℝ) P.T)) :=
    (pu.continuousOn P.hT.le).aestronglyMeasurable measurableSet_Icc
  have hBadj_meas : AEStronglyMeasurable (fun t ↦ (P.B t (xu t)).adjoint (pu t))
      (volume.restrict (Icc (0 : ℝ) P.T)) := by
    have hcont : Continuous
        (fun p : (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
            EuclideanSpace ℝ (Fin n) ↦ (p.1).adjoint p.2) :=
      (ContinuousLinearMap.id ℝ
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))).continuous₂.comp
          (ContinuousLinearMap.adjoint.continuous.prodMap continuous_id)
    exact hcont.comp_aestronglyMeasurable (hB_meas.prodMk hpu_meas)
  have hσu_meas : AEStronglyMeasurable (P.switchingFunOfPair xu pu)
      (volume.restrict (Icc (0 : ℝ) P.T)) := by
    have heq : P.switchingFunOfPair xu pu =
        fun t ↦ (P.B t (xu t)).adjoint (pu t) + P.s t (xu t) := by
      ext t i
      rfl
    rw [heq]
    exact hBadj_meas.add hs_meas
  have hinner_meas : AEStronglyMeasurable
      (fun t ↦ ⟪P.switchingFunOfPair xu pu t, u.rep t - uHat.rep t⟫)
      (volume.restrict (Icc (0 : ℝ) P.T)) :=
    (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin m))).comp_aestronglyMeasurable
      (hσu_meas.prodMk (u.aestronglyMeasurable_rep.sub uHat.aestronglyMeasurable_rep))
  have hMnn : 0 ≤ max Mσ 0 + Cσ * α₀ := by
    by_cases hα : 0 ≤ α₀
    · exact add_nonneg (le_max_right Mσ 0) (mul_nonneg hCσ hα)
    · have h0 := norm_nonneg (P.switchingFunOfPair xu pu 0)
      have h1 := hσu_bnd 0 (left_mem_Icc.mpr P.hT.le)
      exact h0.trans h1
  refine (integrableOn_const (C := (max Mσ 0 + Cσ * α₀) * D)
    (hs := measure_Icc_lt_top.ne)).mono' hinner_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, u.ae_mem_rep,
    uHat.ae_mem_rep] with t ht h1 h2
  rw [Real.norm_eq_abs]
  calc |⟪P.switchingFunOfPair xu pu t, u.rep t - uHat.rep t⟫|
      ≤ ‖P.switchingFunOfPair xu pu t‖ * ‖u.rep t - uHat.rep t‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ (max Mσ 0 + Cσ * α₀) * D :=
        mul_le_mul (hσu_bnd t ht) (hUdiam _ h1 _ h2) (norm_nonneg _) hMnn

/-- **Theorem 2.1, sharp $L^1$-localized form (Section 2, lines 380–388)**:
let Assumptions 1–3 hold for a reference solution
$\hat y = (\hat x, \hat p, \hat u)$ of $0 \in \Phi(\hat y)$ with continuous reference switching
function $\hat\sigma = \nabla_u H(\cdot, \hat x, \hat p)$ on $[0, T]$ and exponent $\nu \ge 1$,
using the switching-zero set $\hat Z$ of $\hat\sigma$ in the bang-bang metric $d^*$. Then there
exist positive numbers $a, b, \kappa > 0$ such that for every $y = (x, p, u) \in \mathcal{Y}$ and
$z \in \mathcal{Z}$ satisfying
1. $z \in \Phi(y)$,
2. $\|u - \hat u\|_1 \le a$,
3. $d_{\mathcal{Z}}(z, 0) \le b$,

one has
\[
  d_{\mathcal{Y}}(y, \hat y) \le \kappa \, d_{\mathcal{Z}}(z, 0)^{1 / \nu^2}.
\] -/
theorem holder_subregularity_of_l1_bound {ν : ℝ}
    (hA1 : P.SatisfiesAssumption1)
    {xHat pHat : W11Interval P.T n}
    {uHat : AdmissibleControl P.T P.U (P.switchingZeroSet (P.switchingFunOfPair xHat pHat))}
    (hRef : (0 : ResidualSpace P.T n m) ∈ P.optimalityMap ⟨xHat, pHat, uHat⟩)
    (hσCont : ContinuousOn (P.switchingFunOfPair xHat pHat) (Icc (0 : ℝ) P.T))
    (hA2 : P.SatisfiesAssumption2 uHat ν)
    (hA3 : P.SatisfiesAssumption3 (P.switchingFunOfPair xHat pHat) ν) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ κ > (0 : ℝ),
      ∀ (y : StateAdjointControl P.T n m P.U
          (P.switchingZeroSet (P.switchingFunOfPair xHat pHat)))
        (z : ResidualSpace P.T n m),
        z ∈ P.optimalityMap y →
        l1Dist P.T y.control.rep uHat.rep ≤ a →
        dist z 0 ≤ b →
        stateAdjointControlDist y ⟨xHat, pHat, uHat⟩ ≤ κ * (dist z 0) ^ (1 / ν ^ 2) := by
  let yHat : StateAdjointControl P.T n m P.U
      (P.switchingZeroSet (P.switchingFunOfPair xHat pHat)) := ⟨xHat, pHat, uHat⟩
  let σHat := P.switchingFunOfPair xHat pHat
  let Z := P.switchingZeroSet σHat
  have hRefSol : P.IsStateAdjointSolution uHat xHat pHat :=
    P.isStateAdjointSolution_of_zero_mem_optimalityMap hRef
  have hRefOpt : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
      -σHat t ∈ VariationalAnalysis.convexNormalCone P.U (uHat.rep t) := by
    have hρ0 : (0 : ResidualSpace P.T n m).rho =ᵐ[volume.restrict (Icc (0 : ℝ) P.T)] 0 :=
      Lp.coeFn_zero _ _ _
    filter_upwards [hRef.2.2.2.2, hρ0] with t ht h0t
    rw [h0t, Pi.zero_apply, zero_sub] at ht
    simpa only [σHat, switchingFunOfPair_def] using ht
  rcases hA2 with ⟨hν1, γ₀, hγ₀, α₀, hα₀, hA2_ineq⟩
  have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hν1
  -- Extract Grönwall constants on the bounded region `E_all ≤ 1 + α₀`.
  obtain ⟨Cx, hCx, Cp, hCp, Cσ, hCσ, hGron⟩ :=
    P.exists_state_adjoint_gronwall_bounds hA1 (Emax := 1 + α₀) (by linarith)
  -- Extract Lemma 3 constants `κ₁, ρ₁ > 0`.
  obtain ⟨κ₁, hκ₁, ρ₁, hρ₁, hLH3⟩ :=
    P.exists_pos_bangBangDist_le_of_norm_sub_le hA1.polytope_U hA1.nonempty_U hν_pos
      hσCont hA3 uHat hRefOpt
  -- Combine constants following the proof of Theorem 2.1 (lines 472–502):
  let c₁ : ℝ := 1 + Cσ
  have hc₁ : 0 < c₁ := by linarith
  let c_u : ℝ := (c₁ / γ₀) ^ (1 / ν)
  have hc_u : 0 < c_u := Real.rpow_pos_of_pos (div_pos hc₁ hγ₀) (1 / ν)
  let c_w11 : ℝ := (Cx + Cp) * (1 + c_u)
  have hc_w11 : 0 < c_w11 := mul_pos (add_pos hCx hCp) (by linarith)
  let c_σ : ℝ := Cσ * (1 + c_u) + 1
  have hc_σ : 0 < c_σ := by positivity
  -- Choose `a := α₀`, `b := min 1 ((ρ₁ / c_σ) ^ ν)` so `‖z‖ ≤ 1` and `c_σ * ‖z‖^(1/ν) ≤ ρ₁`,
  -- and `κ := κ₁ * c_σ ^ (1 / ν) + c_w11`.
  let b : ℝ := min 1 ((ρ₁ / c_σ) ^ ν)
  have hb_pos : 0 < b := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hρ₁ hc_σ) ν)
  let κ : ℝ := κ₁ * c_σ ^ (1 / ν) + c_w11
  have hκ_pos : 0 < κ := add_pos (mul_pos hκ₁ (Real.rpow_pos_of_pos hc_σ (1 / ν))) hc_w11
  refine ⟨α₀, hα₀, b, hb_pos, κ, hκ_pos, fun y z hz hu_le hz_le ↦ ?_⟩
  rw [ResidualSpace.dist_zero_eq_resNorm] at hz_le ⊢
  have hznn : 0 ≤ z.resNorm := by
    rw [ResidualSpace.resNorm_def]
    linarith [norm_nonneg z.xi, norm_nonneg z.eta, norm_nonneg z.pi, norm_nonneg z.zeta,
      norm_nonneg z.rho]
  have hz_le_1 : z.resNorm ≤ 1 := hz_le.trans (min_le_left _ _)
  -- Step 1: Obtain exact state-adjoint solution `(xu, pu)` for `y.control` from Assumption 2.
  obtain ⟨xu, pu, hxu_sol, hA2_u⟩ := hA2_ineq y.control hu_le
  -- Bound `‖ξ‖ + ‖η‖ + ‖π‖ + ‖ζ‖ ≤ z.resNorm ≤ 1 ≤ 1 + α₀`.
  have hres_le_z : ‖z.xi‖ + ‖z.eta‖ + ‖z.pi‖ + ‖z.zeta‖ + l1Dist P.T y.control.rep y.control.rep ≤
      z.resNorm := by
    have h0 : l1Dist P.T y.control.rep y.control.rep = 0 := by
      simp [l1Dist_def]
    rw [h0, add_zero, ResidualSpace.resNorm_def]
    linarith [norm_nonneg z.rho]
  -- Apply Grönwall to `(y.state, y.adjoint, y.control)` vs. `(xu, pu, y.control)`:
  have hGron_u := hGron y.state y.adjoint y.control z.xi z.eta z.pi z.zeta xu pu y.control
    hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hxu_sol (hres_le_z.trans (by linarith))
  -- Step 2: Estimate `‖Δ‖_∞ ≤ c₁ * z.resNorm` where `Δ = z.rho + (σ[u] - σ(y))`.
  have hρ_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T), ‖z.rho t‖ ≤ ‖z.rho‖ :=
    Lp.ae_norm_le_norm_top z.rho
  have hρ_le_z : ‖z.rho‖ ≤ z.resNorm := by
    rw [ResidualSpace.resNorm_def]
    linarith [norm_nonneg z.xi, norm_nonneg z.eta, norm_nonneg z.pi, norm_nonneg z.zeta]
  have hΔ_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
      ‖z.rho t + (P.switchingFunOfPair xu pu t - P.switchingFunOfPair y.state y.adjoint t)‖ ≤
        c₁ * z.resNorm := by
    filter_upwards [hρ_ae, ae_restrict_mem measurableSet_Icc] with t hρt ht
    have hσ_diff : ‖P.switchingFunOfPair xu pu t - P.switchingFunOfPair y.state y.adjoint t‖ ≤
        Cσ * z.resNorm := by
      rw [norm_sub_rev]
      exact (hGron_u.2.2 t ht).trans (mul_le_mul_of_nonneg_left hres_le_z hCσ.le)
    calc _ ≤ ‖z.rho t‖ +
            ‖P.switchingFunOfPair xu pu t - P.switchingFunOfPair y.state y.adjoint t‖ :=
          norm_add_le _ _
      _ ≤ z.resNorm + Cσ * z.resNorm := add_le_add (hρt.trans hρ_le_z) hσ_diff
      _ = c₁ * z.resNorm := by dsimp only [c₁]; ring
  -- Step 3: Variational inequality `∫ ⟨Δ - σ[u], uHat - u⟩ ≤ 0` gives
  -- `‖u - uHat‖₁ ≤ c_u * z^(1/ν)`.
  let Δ : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦
    z.rho t + (P.switchingFunOfPair xu pu t - P.switchingFunOfPair y.state y.adjoint t)
  have hVI_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
      ⟪Δ t - P.switchingFunOfPair xu pu t, uHat.rep t - y.control.rep t⟫ ≤ 0 := by
    filter_upwards [hz.2.2.2.2, uHat.ae_mem_rep] with t hnorm huH
    have heq : Δ t - P.switchingFunOfPair xu pu t =
        z.rho t - P.gradUHamiltonian t (y.state t) (y.adjoint t) := by
      dsimp only [Δ]
      rw [switchingFunOfPair_def]
      abel
    rw [heq]
    exact hnorm.2 (uHat.rep t) huH
  obtain ⟨R₀, hR₀⟩ :=
    hA1.polytope_U.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
  let D : ℝ := 2 * max R₀ 0 + 1
  have hUdiam : ∀ v₁ ∈ P.U, ∀ v₂ ∈ P.U, ‖v₁ - v₂‖ ≤ D := fun v₁ h1 v₂ h2 ↦ by
    have h1' : ‖v₁‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ h1
    have h2' : ‖v₂‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ h2
    calc ‖v₁ - v₂‖ ≤ ‖v₁‖ + ‖v₂‖ := norm_sub_le _ _
      _ ≤ max R₀ 0 + max R₀ 0 :=
          add_le_add (h1'.trans (le_max_left _ _)) (h2'.trans (le_max_left _ _))
      _ ≤ D := by dsimp only [D]; linarith
  have hdu_int : IntegrableOn (fun t ↦ ‖y.control.rep t - uHat.rep t‖)
      (Icc (0 : ℝ) P.T) := by
    refine (integrableOn_const (C := D) (hs := measure_Icc_lt_top.ne)).mono'
      (y.control.aestronglyMeasurable_rep.sub uHat.aestronglyMeasurable_rep).norm ?_
    filter_upwards [y.control.ae_mem_rep, uHat.ae_mem_rep] with t h1 h2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hUdiam _ h1 _ h2
  have hpt_bound : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
      ⟪P.switchingFunOfPair xu pu t, y.control.rep t - uHat.rep t⟫ ≤
        c₁ * z.resNorm * ‖y.control.rep t - uHat.rep t‖ := by
    filter_upwards [hVI_ae, hΔ_ae] with t hvi hΔt
    have hrew : ⟪Δ t - P.switchingFunOfPair xu pu t, uHat.rep t - y.control.rep t⟫ =
        ⟪P.switchingFunOfPair xu pu t, y.control.rep t - uHat.rep t⟫ -
          ⟪Δ t, y.control.rep t - uHat.rep t⟫ := by
      rw [inner_sub_left, ← neg_sub (y.control.rep t), inner_neg_right, inner_neg_right]
      ring
    rw [hrew] at hvi
    have hcs : ⟪Δ t, y.control.rep t - uHat.rep t⟫ ≤
        c₁ * z.resNorm * ‖y.control.rep t - uHat.rep t‖ :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hΔt (norm_nonneg _)))
    linarith
  have hσu_int : IntegrableOn
      (fun t ↦ ⟪P.switchingFunOfPair xu pu t, y.control.rep t - uHat.rep t⟫)
      (Icc (0 : ℝ) P.T) := by
    have hGron_uHat := hGron xu pu y.control 0 0 0 0 xHat pHat uHat
      (by
        have h0 : (0 : Lp (EuclideanSpace ℝ (Fin n)) 1 (volume.restrict (Icc (0 : ℝ) P.T))) =ᵐ[
            volume.restrict (Icc (0 : ℝ) P.T)] 0 := Lp.coeFn_zero _ _ _
        filter_upwards [h0, hxu_sol.1] with t h0t hode
        rw [h0t, Pi.zero_apply, hode, neg_add_cancel])
      (by rw [hxu_sol.2.1, sub_self])
      (by
        have h0 : (0 : Lp (EuclideanSpace ℝ (Fin n)) 1 (volume.restrict (Icc (0 : ℝ) P.T))) =ᵐ[
            volume.restrict (Icc (0 : ℝ) P.T)] 0 := Lp.coeFn_zero _ _ _
        filter_upwards [h0, hxu_sol.2.2.1] with t h0t hode
        rw [h0t, Pi.zero_apply, hode, neg_add_cancel])
      (by rw [hxu_sol.2.2.2, sub_self])
      hRefSol (by simp [hu_le.trans (by linarith : α₀ ≤ 1 + α₀)])
    obtain ⟨Mσ, hMσ⟩ := isCompact_Icc.exists_bound_of_continuousOn hσCont
    exact P.integrableOn_inner_switching_sub hA1 hCσ.le hUdiam xu pu y.control uHat σHat
      hMσ fun t ht ↦ by
        have hdiff := hGron_uHat.2.2 t ht
        simp only [norm_zero, zero_add] at hdiff
        exact hdiff.trans (mul_le_mul_of_nonneg_left hu_le hCσ.le)
  have hint_le : γ₀ * (l1Dist P.T y.control.rep uHat.rep) ^ (ν + 1) ≤
      c₁ * z.resNorm * l1Dist P.T y.control.rep uHat.rep := by
    calc γ₀ * (l1Dist P.T y.control.rep uHat.rep) ^ (ν + 1)
        ≤ ∫ t in Icc (0 : ℝ) P.T,
            ⟪P.switchingFunOfPair xu pu t, y.control.rep t - uHat.rep t⟫ := hA2_u
      _ ≤ ∫ t in Icc (0 : ℝ) P.T, c₁ * z.resNorm * ‖y.control.rep t - uHat.rep t‖ :=
          integral_mono_ae hσu_int (hdu_int.const_mul (c₁ * z.resNorm)) hpt_bound
      _ = c₁ * z.resNorm * l1Dist P.T y.control.rep uHat.rep := by
          rw [integral_const_mul, l1Dist_def]
  have hl1_bound : l1Dist P.T y.control.rep uHat.rep ≤ c_u * z.resNorm ^ (1 / ν) := by
    let I := l1Dist P.T y.control.rep uHat.rep
    have hI_nn : 0 ≤ I := l1Dist_nonneg _ _ _
    rcases eq_or_lt_of_le hI_nn with hI0 | hIpos
    · have hIeq0 : l1Dist P.T y.control.rep uHat.rep = 0 := hI0.symm
      rw [hIeq0]
      exact mul_nonneg hc_u.le (Real.rpow_nonneg hznn (1 / ν))
    · have hpow : I ^ (ν + 1) = I ^ ν * I := by rw [Real.rpow_add hIpos, Real.rpow_one]
      have h1 : γ₀ * I ^ ν * I ≤ c₁ * z.resNorm * I := by
        simpa only [I, hpow, mul_assoc] using hint_le
      have h2 : γ₀ * I ^ ν ≤ c₁ * z.resNorm := le_of_mul_le_mul_right h1 hIpos
      have h3 : I ^ ν ≤ (c₁ / γ₀) * z.resNorm := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hγ₀]; linarith
      have h4 := Real.rpow_le_rpow (Real.rpow_nonneg hIpos.le ν) h3 (one_div_pos.mpr hν_pos).le
      rw [← Real.rpow_mul hIpos.le, mul_one_div_cancel hν_pos.ne', Real.rpow_one,
        Real.mul_rpow (div_nonneg hc₁.le hγ₀.le) hznn] at h4
      exact h4
  -- Step 4: Bound `‖y.state - xHat‖_{1,1} + ‖y.adjoint - pHat‖_{1,1} ≤ c_w11 * z^(1/ν)`.
  have hres_hat_le : ‖z.xi‖ + ‖z.eta‖ + ‖z.pi‖ + ‖z.zeta‖ +
      l1Dist P.T y.control.rep uHat.rep ≤
        z.resNorm + l1Dist P.T y.control.rep uHat.rep := by
    rw [ResidualSpace.resNorm_def]; linarith [norm_nonneg z.rho]
  have hz_le_rpow : z.resNorm ≤ z.resNorm ^ (1 / ν) := by
    have hinv_le1 : 1 / ν ≤ 1 := by rw [div_le_one hν_pos]; exact hν1
    have hinv_pos : 0 ≤ 1 / ν := (one_div_pos.mpr hν_pos).le
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' hznn hz_le_1 hinv_pos hinv_le1
  have hGron_hat := hGron y.state y.adjoint y.control z.xi z.eta z.pi z.zeta
    xHat pHat uHat hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hRefSol
    (hres_hat_le.trans (by linarith))
  have hsum_le : z.resNorm + l1Dist P.T y.control.rep uHat.rep ≤
      (1 + c_u) * z.resNorm ^ (1 / ν) := by linarith
  have hw11_bound : (y.state - xHat).w11Norm + (y.adjoint - pHat).w11Norm ≤
      c_w11 * z.resNorm ^ (1 / ν) := by
    have hx_le : (y.state - xHat).w11Norm ≤ Cx * ((1 + c_u) * z.resNorm ^ (1 / ν)) := by
      have h1 : ‖z.xi‖ + ‖z.eta‖ + l1Dist P.T y.control.rep uHat.rep ≤
          (1 + c_u) * z.resNorm ^ (1 / ν) := by
        have : ‖z.xi‖ + ‖z.eta‖ ≤ z.resNorm := by
          rw [ResidualSpace.resNorm_def]
          linarith [norm_nonneg z.pi, norm_nonneg z.zeta, norm_nonneg z.rho]
        linarith
      exact hGron_hat.1.trans (mul_le_mul_of_nonneg_left h1 hCx.le)
    have hp_le : (y.adjoint - pHat).w11Norm ≤ Cp * ((1 + c_u) * z.resNorm ^ (1 / ν)) :=
      hGron_hat.2.1.trans (mul_le_mul_of_nonneg_left (hres_hat_le.trans hsum_le) hCp.le)
    dsimp only [c_w11]; linarith
  -- Step 5: Apply Lemma 3 to `σ := σ(y) - z.rho` with bound `M := c_σ * z.resNorm ^ (1 / ν) ≤ ρ₁`.
  let M_σ : ℝ := c_σ * z.resNorm ^ (1 / ν)
  have hM_nn : 0 ≤ M_σ := mul_nonneg hc_σ.le (Real.rpow_nonneg hznn (1 / ν))
  have hM_le : M_σ ≤ ρ₁ := by
    have hz_le_b2 : z.resNorm ≤ (ρ₁ / c_σ) ^ ν := hz_le.trans (min_le_right _ _)
    have hpow := Real.rpow_le_rpow hznn hz_le_b2 (one_div_pos.mpr hν_pos).le
    rw [← Real.rpow_mul (div_nonneg hρ₁.le hc_σ.le), mul_one_div_cancel hν_pos.ne',
      Real.rpow_one] at hpow
    calc M_σ = c_σ * z.resNorm ^ (1 / ν) := rfl
      _ ≤ c_σ * (ρ₁ / c_σ) := mul_le_mul_of_nonneg_left hpow hc_σ.le
      _ = ρ₁ := mul_div_cancel₀ ρ₁ hc_σ.ne'
  let σPert : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦
    P.switchingFunOfPair y.state y.adjoint t - z.rho t
  have hσPert_diff : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T), ‖σPert t - σHat t‖ ≤ M_σ := by
    filter_upwards [hρ_ae, ae_restrict_mem measurableSet_Icc] with t hρt ht
    have hsplit : σPert t - σHat t =
        (P.switchingFunOfPair y.state y.adjoint t - σHat t) - z.rho t := by
      dsimp only [σPert]; abel
    rw [hsplit]
    have h1 : ‖P.switchingFunOfPair y.state y.adjoint t - σHat t‖ ≤
        Cσ * ((1 + c_u) * z.resNorm ^ (1 / ν)) :=
      (hGron_hat.2.2 t ht).trans (mul_le_mul_of_nonneg_left (hres_hat_le.trans hsum_le) hCσ.le)
    have h2 : ‖z.rho t‖ ≤ z.resNorm ^ (1 / ν) := (hρt.trans hρ_le_z).trans hz_le_rpow
    have htot := (norm_sub_le _ _).trans (add_le_add h1 h2)
    dsimp only [M_σ, c_σ]; linarith
  have hσPert_opt : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
      -σPert t ∈ VariationalAnalysis.convexNormalCone P.U (y.control.rep t) := by
    filter_upwards [hz.2.2.2.2] with t ht
    have heq : -σPert t = z.rho t - P.gradUHamiltonian t (y.state t) (y.adjoint t) := by
      dsimp only [σPert]
      rw [switchingFunOfPair_def]
      abel
    rwa [heq]
  have hdstar : bangBangDist P.T Z y.control.rep uHat.rep ≤
      κ₁ * c_σ ^ (1 / ν) * z.resNorm ^ (1 / ν ^ 2) := by
    have hL3 := hLH3 σPert M_σ hM_nn hM_le hσPert_diff y.control hσPert_opt
    have hrpow : M_σ ^ (1 / ν) = c_σ ^ (1 / ν) * z.resNorm ^ (1 / ν ^ 2) := by
      dsimp only [M_σ]
      rw [Real.mul_rpow hc_σ.le (Real.rpow_nonneg hznn (1 / ν)), ← Real.rpow_mul hznn]
      congr 2
      ring
    rw [hrpow, ← mul_assoc] at hL3
    exact hL3
  -- Step 6: Combine `d_Y(y, yHat) = ‖x - xHat‖_{1,1} + ‖p - pHat‖_{1,1} + d*(u, uHat)`.
  have hpow_mono : z.resNorm ^ (1 / ν) ≤ z.resNorm ^ (1 / ν ^ 2) := by
    have hν2_pos : 0 < ν ^ 2 := sq_pos_of_pos hν_pos
    have hle : 1 / ν ^ 2 ≤ 1 / ν := by
      rw [div_le_div_iff₀ hν2_pos hν_pos, one_mul, one_mul, sq]
      nlinarith
    exact Real.rpow_le_rpow_of_exponent_ge' hznn hz_le_1 (one_div_pos.mpr hν2_pos).le hle
  rw [stateAdjointControlDist_def]
  have hw11_le : c_w11 * z.resNorm ^ (1 / ν) ≤ c_w11 * z.resNorm ^ (1 / ν ^ 2) :=
    mul_le_mul_of_nonneg_left hpow_mono hc_w11.le
  dsimp only [κ]
  linarith

/-- **Theorem 2.1, Hölder Strong Metric Subregularity (Section 2, lines 389–390)**:
under Assumptions 1–3 (with continuous $\hat\sigma$ on $[0, T]$ and $\nu \ge 1$), the optimality
map $\Phi : \mathcal{Y} \rightrightarrows \mathcal{Z}$ is Hölder strongly metrically subregular
at $(\hat y, 0)$ with exponent $1 / \nu^2$ in the metric space $(\mathcal{Y}, d_{\mathcal{Y}})$
equipped with the bang-bang control metric $d^*$ for $Z = \hat Z$. -/
theorem isHolderStronglyMetricallySubregularAt_optimalityMap {ν : ℝ}
    (hA1 : P.SatisfiesAssumption1)
    {xHat pHat : W11Interval P.T n}
    {uHat : AdmissibleControl P.T P.U (P.switchingZeroSet (P.switchingFunOfPair xHat pHat))}
    (hRef : (0 : ResidualSpace P.T n m) ∈ P.optimalityMap ⟨xHat, pHat, uHat⟩)
    (hσCont : ContinuousOn (P.switchingFunOfPair xHat pHat) (Icc (0 : ℝ) P.T))
    (hA2 : P.SatisfiesAssumption2 uHat ν)
    (hA3 : P.SatisfiesAssumption3 (P.switchingFunOfPair xHat pHat) ν) :
    let σHat := P.switchingFunOfPair xHat pHat
    let hZfin := P.finite_switchingZeroSet hA1.polytope_U hA3
    let _ : MetricSpace (StateAdjointControl P.T n m P.U (P.switchingZeroSet σHat)) :=
      metricSpaceStateAdjointControl P.hT hZfin.isCompact (P.switchingZeroSet_subset_Icc σHat)
        (hZfin.measure_zero volume)
    VariationalAnalysis.IsHolderStronglyMetricallySubregularAt
      P.optimalityMap ⟨xHat, pHat, uHat⟩ (0 : ResidualSpace P.T n m) (1 / ν ^ 2) := by
  intro σHat hZfin _
  have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hA2.1
  have hθ_pos : 0 < 1 / ν ^ 2 := one_div_pos.mpr (sq_pos_of_pos hν_pos)
  obtain ⟨a, ha, b, hb, κ, hκ, hmain⟩ :=
    P.holder_subregularity_of_l1_bound hA1 hRef hσCont hA2 hA3
  obtain ⟨R₀, hR₀⟩ :=
    hA1.polytope_U.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
  let D : ℝ := 2 * max R₀ 0 + 1
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hUdiam : ∀ v₁ ∈ P.U, ∀ v₂ ∈ P.U, ‖v₁ - v₂‖ ≤ D := fun v₁ h1 v₂ h2 ↦ by
    have h1' : ‖v₁‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ h1
    have h2' : ‖v₂‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ h2
    calc ‖v₁ - v₂‖ ≤ ‖v₁‖ + ‖v₂‖ := norm_sub_le _ _
      _ ≤ max R₀ 0 + max R₀ 0 :=
          add_le_add (h1'.trans (le_max_left _ _)) (h2'.trans (le_max_left _ _))
      _ ≤ D := by dsimp only [D]; linarith
  let C : ℝ := max 1 (if P.switchingZeroSet σHat = ∅ then D else
    2 * D * (hZfin.toFinset.card : ℝ))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨hθ_pos, hRef, a / C, div_pos ha hC_pos, b, hb, κ, hκ, fun y z hz hy hzd ↦ ?_⟩
  have hl1_le_C : l1Dist P.T y.control.rep uHat.rep ≤
      C * bangBangDist P.T (P.switchingZeroSet σHat) y.control.rep uHat.rep := by
    have hcomp := l1Dist_le_mul_bangBangDist P.hT hD_pos.le hUdiam hZfin
      (P.switchingZeroSet_subset_Icc σHat) y.control uHat
    exact hcomp.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (bangBangDist_nonneg _ _ _ _))
  have hdstar_le : bangBangDist P.T (P.switchingZeroSet σHat) y.control.rep uHat.rep ≤
      dist y ⟨xHat, pHat, uHat⟩ := by
    change bangBangDist P.T (P.switchingZeroSet σHat) y.control.rep uHat.rep ≤
      (y.state - xHat).w11Norm + (y.adjoint - pHat).w11Norm +
        bangBangDist P.T (P.switchingZeroSet σHat) y.control.rep uHat.rep
    linarith [(y.state - xHat).w11Norm_nonneg, (y.adjoint - pHat).w11Norm_nonneg]
  have hu_le : l1Dist P.T y.control.rep uHat.rep ≤ a := by
    calc l1Dist P.T y.control.rep uHat.rep
        ≤ C * bangBangDist P.T (P.switchingZeroSet σHat) y.control.rep uHat.rep := hl1_le_C
      _ ≤ C * dist y ⟨xHat, pHat, uHat⟩ := mul_le_mul_of_nonneg_left hdstar_le hC_pos.le
      _ ≤ C * (a / C) := mul_le_mul_of_nonneg_left hy hC_pos.le
      _ = a := mul_div_cancel₀ a hC_pos.ne'
  exact hmain y z hz hu_le hzd

end AffineControlProblem

end Papers.arxiv_2511_14459
