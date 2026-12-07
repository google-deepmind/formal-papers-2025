module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Fischer, Jobst Ziebell, "Tikhonov
   Well-Posedness and Differentiability on Asymmetrically Normed Spaces", arXiv:2504.00675 (v2),
   https://arxiv.org/abs/2504.00675v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00675.CumulantProperties
public import Papers.arxiv_2504_00675.GateauxCase

import PaperLib.MeasureTheory.Integral.KomlosBiting

/-!
# Section 5, Example 2 (Part III): Attainment and Right Gâteaux Differentiability of $W_\mu^*$

Formalizes the main theorem and concluding right Gâteaux differentiability corollary of Section 5,
Example 2 (`document.tex:981-1116`) of Jan Fischer and Jobst Ziebell, *Tikhonov Well-Posedness and
Differentiability on Asymmetrically Normed Spaces*, `arXiv:2504.00675v2`, under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2504_00675.cumulantW_example_attainment_and_weak_tendsto`: main theorem of
  Section 5, Example 2 (`document.tex:984-994`), proving existence of a minimiser
  $T \in \mathcal{L}(\mu)$ of $W_\mu - y$ and $\bar{p}_\mu$-weak convergence of every minimising
  sequence $(T_n)_{n \in \mathbb{N}}$ to $T$ when $W_\mu^*$ is finite on a $\|\cdot\|_s^*$-ball
  around $y$.
- `Papers.arxiv_2504_00675.fenchelConj_cumulantW_hasRightGateauxDerivAt`: concluding corollary
  (`document.tex:1114`), establishing right Gâteaux differentiability of $W_\mu^*$ at $y$ with
  derivative $z \mapsto z(T)$ via the Section 4 Gâteaux equivalence.
- `Papers.arxiv_2504_00675.cumulantW_example_nonvacuity`: concrete non-degenerate joint-hypothesis
  witness on $\mathbb{R}$ with the Rademacher probability measure
  $\mu = \frac{1}{2}(\delta_{-1} + \delta_1)$ at $y = 0$.

## Source correspondence

Corresponds to Section 5, Example 2 (`document.tex:981-1116`) of `arXiv:2504.00675v2`:

- Theorem (`document.tex:984-994`) and proof (`document.tex:995-1112`):
  `Papers.arxiv_2504_00675.cumulantW_example_attainment_and_weak_tendsto`.
- Right Gâteaux differentiability conclusion (`document.tex:1114`):
  `Papers.arxiv_2504_00675.fenchelConj_cumulantW_hasRightGateauxDerivAt`.

## Formalization notes

- At `document.tex:979` (preceding the theorem here), the paper asserts unconditionally that
  $W_\mu^*$ can be determined by taking the supremum over $\mathcal{K}(\mu)$ instead of
  $\mathcal{L}(\mu)$. The sharp repaired identity under $\bar{p}_\mu$-lower semicontinuity of
  $y$ is proved in `Papers.arxiv_2504_00675.fenchelConj_cumulantW_eq_iSup_cumulantK`
  (`CumulantProperties.lean`), and a full counterexample to the unguarded claim is formalized in
  `Papers.arxiv_2504_00675.cumulantW_fenchelConj_ne_iSup_cumulantK_counterexample` and
  `Papers.arxiv_2504_00675.not_forall_fenchelConj_cumulantW_eq_iSup_cumulantK`
  (`CumulantCounterexample.lean`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Metric Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2504_00675

/-! ### 1. Helpers for Convex Averaging, Coercivity, and Komlós Extraction -/

section Helpers

private lemma coeFn_finset_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : ℕ → X →ₘ[μ] ℝ) (N : ℕ) :
    (((∑ k ∈ Finset.range N, f k : X →ₘ[μ] ℝ) : X → ℝ)) =ᵐ[μ]
      fun x ↦ ∑ k ∈ Finset.range N, (f k : X → ℝ) x := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact AEEqFun.coeFn_zero
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    filter_upwards [AEEqFun.coeFn_add (∑ k ∈ Finset.range N, f k) (f N), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum]

private lemma ereal_sub_coe_le_iff {v : EReal} {y c : ℝ}
    (h : v - (y : EReal) ≤ (c : EReal)) : v ≤ ((c + y : ℝ) : EReal) := by
  cases v with
  | bot => exact bot_le
  | coe s =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at h
    rw [EReal.coe_le_coe_iff]; linarith
  | top =>
    rw [EReal.top_sub_coe] at h
    exact absurd h (not_le_of_gt (EReal.coe_lt_top c))

private lemma tendsto_cesaro_real {a : ℕ → ℝ} {l : ℝ}
    (ha : Tendsto a atTop (𝓝 l)) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), a k) atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := ha (ε / 2) (half_pos hε)
  let B : ℝ := ∑ k ∈ Finset.range K, |a k - l|
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (B / (ε / 2))
  refine ⟨max K M₀, fun N hN ↦ ?_⟩
  have hKN : K ≤ N + 1 := Nat.le_succ_of_le (le_trans (le_max_left _ _) hN)
  have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hN1 : (N + 1 : ℝ) ≠ 0 := hN1_pos.ne'
  have hrew : ((N + 1 : ℝ))⁻¹ * (∑ k ∈ Finset.range (N + 1), a k) - l =
      ((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), (a k - l) := by
    calc ((N + 1 : ℝ))⁻¹ * (∑ k ∈ Finset.range (N + 1), a k) - l
        = ((N + 1 : ℝ))⁻¹ * ((∑ k ∈ Finset.range (N + 1), a k) - (N + 1 : ℝ) * l) := by
          field_simp
      _ = ((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), (a k - l) := by
          simp [Finset.sum_sub_distrib]
  rw [Real.dist_eq, hrew, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN1_pos.le),
    ← Finset.sum_range_add_sum_Ico (fun k ↦ a k - l) hKN]
  have htail : |∑ k ∈ Finset.Ico K (N + 1), (a k - l)| ≤ ((N + 1 : ℝ)) * (ε / 2) := by
    calc |∑ k ∈ Finset.Ico K (N + 1), (a k - l)|
        ≤ ∑ k ∈ Finset.Ico K (N + 1), |a k - l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Ico K (N + 1), (ε / 2) := Finset.sum_le_sum fun k hk ↦ by
          simpa [Real.dist_eq] using (hK k (Finset.mem_Ico.mp hk).1).le
      _ ≤ (N + 1 : ℝ) * (ε / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
          gcongr; exact_mod_cast Nat.sub_le (N + 1) K
  have hhead : ((N + 1 : ℝ))⁻¹ * B < ε / 2 := by
    rw [inv_mul_lt_iff₀ hN1_pos]
    have hM_le : (M₀ : ℝ) < (N + 1 : ℝ) := by
      exact_mod_cast Nat.lt_succ_of_le (le_trans (le_max_right _ _) hN)
    have h1 : B < (M₀ : ℝ) * (ε / 2) := (div_lt_iff₀ (half_pos hε)).mp hM₀
    nlinarith [half_pos hε]
  calc ((N + 1 : ℝ))⁻¹ * |(∑ k ∈ Finset.range K, (a k - l)) +
          ∑ k ∈ Finset.Ico K (N + 1), (a k - l)|
      ≤ ((N + 1 : ℝ))⁻¹ * (B + ((N + 1 : ℝ)) * (ε / 2)) := by
        gcongr; exact le_trans (abs_add_le _ _) (add_le_add (Finset.abs_sum_le_sum_abs _ _) htail)
    _ = ((N + 1 : ℝ))⁻¹ * B + ε / 2 := by field_simp
    _ < ε / 2 + ε / 2 := add_lt_add_left hhead _
    _ = ε := add_halves ε

end Helpers

/-! ### 2. Main Theorem and Right Gâteaux Derivative (`document.tex:984-1116`) -/

section MainExampleTheorem

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X]

private lemma convex_average_sub_le_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → EReal} (hconv : IsConvexFunc f) (y : E →ₗ[ℝ] ℝ)
    (x : ℕ → E) (r : ℕ → ℝ) :
    ∀ N : ℕ, (∀ k ∈ Finset.range (N + 1), f (x k) - (y (x k) : EReal) ≤ (r k : EReal)) →
      f (((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), x k) -
        (y (((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), x k) : EReal) ≤
        ((((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1), r k : ℝ) : EReal)
  | 0, h => by simpa using h 0 (Finset.mem_range.mpr Nat.zero_lt_one)
  | N + 1, h => by
    have hconv_r : Convex ℝ {q : E × ℝ | f q.1 ≤ (q.2 : EReal)} :=
      (isEpigraphConvex_iff_convex_real f).mp (isConvexFunc_iff.mp hconv)
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN2_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hprev := convex_average_sub_le_sum hconv y x r N fun k hk ↦
      h k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    have hlast := h (N + 1) (Finset.mem_range.mpr (Nat.lt_succ_self (N + 1)))
    let u : E := ((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), x k
    let v : E := x (N + 1)
    let c₀ : ℝ := ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1), r k
    have hfu : f u ≤ ((c₀ + y u : ℝ) : EReal) := ereal_sub_coe_le_iff hprev
    have hfv : f v ≤ ((r (N + 1) + y v : ℝ) : EReal) := ereal_sub_coe_le_iff hlast
    let a : ℝ := ((N : ℝ) + 1) / ((N : ℝ) + 2)
    let b : ℝ := 1 / ((N : ℝ) + 2)
    have hab : a + b = 1 := by dsimp [a, b]; field_simp [hN2_pos.ne']; ring
    have hmem := hconv_r (x := (u, c₀ + y u)) (by simpa using hfu)
      (y := (v, r (N + 1) + y v)) (by simpa using hfv) (by positivity) (by positivity) hab
    have hcast : ((N + 1 : ℕ) : ℝ) + 1 = (N : ℝ) + 2 := by push_cast; ring
    have hpt : a • u + b • v =
        ((((N + 1 : ℕ) : ℝ) + 1)⁻¹) • ∑ k ∈ Finset.range (N + 1 + 1), x k := by
      dsimp [a, b, u, v]
      rw [smul_smul, Finset.sum_range_succ x (N + 1), smul_add]
      have hc1 : (((N : ℝ) + 1) / ((N : ℝ) + 2)) * ((N + 1 : ℝ)⁻¹) =
          ((((N + 1 : ℕ) : ℝ) + 1)⁻¹) := by rw [hcast]; field_simp [hN1_pos.ne', hN2_pos.ne']
      have hc2 : (1 / ((N : ℝ) + 2)) = ((((N + 1 : ℕ) : ℝ) + 1)⁻¹) := by rw [hcast, one_div]
      rw [hc1, hc2, ← smul_add, ← Finset.sum_range_succ x (N + 1)]
    have hcomb_le : f ((((N + 1 : ℕ) : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (N + 1 + 1), x k) ≤
        ((a * (c₀ + y u) + b * (r (N + 1) + y v) : ℝ) : EReal) := by
      rw [← hpt]; simpa [smul_eq_mul] using hmem
    have hy_comb : y ((((N + 1 : ℕ) : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (N + 1 + 1), x k) =
        a * y u + b * y v := by simp only [← hpt, map_add, map_smul, smul_eq_mul]
    refine (EReal.sub_le_sub hcomb_le
      (le_refl (y ((((N + 1 : ℕ) : ℝ) + 1)⁻¹ •
        ∑ k ∈ Finset.range (N + 1 + 1), x k) : EReal))).trans_eq ?_
    rw [hy_comb, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    dsimp [a, b, c₀]
    rw [hcast, Finset.sum_range_succ r (N + 1)]
    field_simp [hN1_pos.ne', hN2_pos.ne']; ring

private lemma conj_cumulantAsymmNorm_le_integral_abs {μ : Measure X} [IsProbabilityMeasure μ]
    (U : cumulantL μ) :
    (cumulantAsymmNorm μ).conj U ≤ ∫ x, |(U : X → ℝ) x| ∂μ := by
  have h1 : (cumulantAsymmNorm μ).conj U ≤ (cumulantAsymmNorm μ).conj.symmNorm U :=
    le_max_left _ _
  rw [(cumulantAsymmNorm μ).symmNorm_conj U] at h1
  exact h1.trans (symmNorm_cumulantAsymmNorm_le_integral_abs μ U)

private lemma cumulantW_sub_l1_coercive {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0)
    (y : AsymmetricNorm.DualCone (cumulantAsymmNorm μ).conj)
    {ε : ℝ} (hε : 0 < ε) {C : ℝ}
    (hC : ∀ z : AsymmetricNorm.DualCone (cumulantAsymmNorm μ).conj,
      ‖AsymmetricNorm.DualCone.toStrongDual (cumulantAsymmNorm μ).conj z‖ < ε →
        fenchelConj (cumulantAsymmNorm μ) (cumulantW μ) (y + z) ≤ (C : EReal))
    (T : cumulantL μ) :
    (((ε / 4) * (∫ x, |(T : X → ℝ) x| ∂μ) - C : ℝ) : EReal) ≤
      cumulantW μ T - (y T : EReal) := by
  by_cases htop : cumulantW μ T = ⊤
  · rw [htop, EReal.top_sub_coe]; exact le_top
  · have hT_lt : cumulantW μ T < ⊤ := lt_top_iff_ne_top.mpr htop
    obtain ⟨_, hT_nonneg⟩ := cumulantW_eq_expCumulant_of_lt_top hμ_int hμ_zero hT_lt
    have hl1_le := integral_abs_le_two_mul_conj_of_integral_nonneg hT_nonneg
    obtain ⟨z₀, hz₀_norm, hz₀_apply⟩ :=
      exists_dualCone_norm_le_one_apply_eq (cumulantAsymmNorm μ).conj T
    let r₀ : ℝ≥0 := ⟨ε / 2, by positivity⟩
    let z : AsymmetricNorm.DualCone (cumulantAsymmNorm μ).conj := r₀ • z₀
    have hz_dual : (cumulantAsymmNorm μ).conj.dualConeNorm z ≤ ε / 2 := by
      have hmap : (cumulantAsymmNorm μ).conj.dualConeNorm (r₀ • z₀) =
          (r₀ : ℝ) * (cumulantAsymmNorm μ).conj.dualConeNorm z₀ :=
        (cumulantAsymmNorm μ).conj.dualConeNorm.smul_nonneg' r₀ z₀
      have h1 : (r₀ : ℝ) * (cumulantAsymmNorm μ).conj.dualConeNorm z₀ ≤ (ε / 2) * 1 :=
        mul_le_mul_of_nonneg_left hz₀_norm (by positivity)
      change (cumulantAsymmNorm μ).conj.dualConeNorm (r₀ • z₀) ≤ ε / 2
      linarith
    have hz_op : ‖AsymmetricNorm.DualCone.toStrongDual (cumulantAsymmNorm μ).conj z‖ < ε := by
      let _ : NormedAddCommGroup (cumulantL μ) :=
        (cumulantAsymmNorm μ).conj.toNormedAddCommGroup
      let _ : NormedSpace ℝ (cumulantL μ) := (cumulantAsymmNorm μ).conj.toNormedSpace
      have hle : ‖AsymmetricNorm.DualCone.toStrongDual (cumulantAsymmNorm μ).conj z‖ ≤ ε / 2 :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
          (AsymmetricNorm.DualCone.abs_toStrongDual_le (cumulantAsymmNorm μ).conj z v).trans
            (mul_le_mul_of_nonneg_right hz_dual ((cumulantAsymmNorm μ).conj.symmNorm_nonneg v))
      linarith
    have hsub_le : (((y + z) T : ℝ) : EReal) - cumulantW μ T ≤ (C : EReal) := by
      have h1 : (((y + z) T : ℝ) : EReal) - cumulantW μ T ≤
          fenchelConj (cumulantAsymmNorm μ) (cumulantW μ) (y + z) := by
        rw [fenchelConj_apply]
        exact le_iSup (fun U : cumulantL μ ↦ ((y + z) U : EReal) - cumulantW μ U) T
      exact le_trans h1 (hC z hz_op)
    let r : ℝ := (cumulantW μ T).toReal
    have hr : cumulantW μ T = (r : EReal) :=
      (EReal.coe_toReal htop (cumulantWbar_ne_bot hμ_int hμ_zero _)).symm
    rw [hr, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub_le
    rw [hr, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hyz : (y + z) T = y T + (ε / 2) * (cumulantAsymmNorm μ).conj T := by
      rw [AsymmetricNorm.DualCone.add_apply, AsymmetricNorm.DualCone.smul_apply, hz₀_apply]; rfl
    rw [hyz] at hsub_le
    nlinarith

private lemma cumulantW_iInf_ne_bot_and_ne_top {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0)
    (y : AsymmetricNorm.DualCone (cumulantAsymmNorm μ).conj)
    {ε : ℝ} (hε : 0 < ε) {C : ℝ}
    (hC : ∀ z : AsymmetricNorm.DualCone (cumulantAsymmNorm μ).conj,
      ‖AsymmetricNorm.DualCone.toStrongDual (cumulantAsymmNorm μ).conj z‖ < ε →
        fenchelConj (cumulantAsymmNorm μ) (cumulantW μ) (y + z) ≤ (C : EReal)) :
    (⨅ T : cumulantL μ, cumulantW μ T - (y T : EReal)) ≠ ⊥ ∧
      (⨅ T : cumulantL μ, cumulantW μ T - (y T : EReal)) ≠ ⊤ := by
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hle : ((-C : ℝ) : EReal) ≤ ⨅ T : cumulantL μ, cumulantW μ T - (y T : EReal) := by
      refine le_iInf fun T ↦ LE.le.trans ?_
        (cumulantW_sub_l1_coercive hμ_int hμ_zero y hε hC T)
      rw [EReal.coe_le_coe_iff]
      have hint_nn : 0 ≤ ∫ x, |(T : X → ℝ) x| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
      nlinarith
    rw [hbot] at hle
    exact absurd hle (not_le_of_gt (EReal.bot_lt_coe (-C)))
  · have hle : (⨅ T : cumulantL μ, cumulantW μ T - (y T : EReal)) ≤ ((0 : ℝ) : EReal) := by
      refine (iInf_le (fun T : cumulantL μ ↦ cumulantW μ T - (y T : EReal)) 0).trans_eq ?_
      rw [cumulantW_zero hμ_int hμ_zero, y.map_zero, EReal.coe_zero, sub_zero]
    rw [htop] at hle
    exact absurd hle (not_le_of_gt (EReal.coe_lt_top 0))

private def cesaroAvg {μ : Measure X} [IsProbabilityMeasure μ]
    (T : ℕ → cumulantL μ) (φ : ℕ → ℕ) (N : ℕ) : cumulantL μ :=
  ((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), T (φ k)

private lemma integral_abs_sum_range_le {μ : Measure X} [IsProbabilityMeasure μ]
    (f : ℕ → cumulantL μ) :
    ∀ N : ℕ, ∫ x, |∑ k ∈ Finset.range N, (f k : X → ℝ) x| ∂μ ≤
      ∑ k ∈ Finset.range N, ∫ x, |(f k : X → ℝ) x| ∂μ
  | 0 => by simp
  | N + 1 => by
    simp only [Finset.sum_range_succ]
    have hsum_int : Integrable (fun x ↦ ∑ k ∈ Finset.range N, (f k : X → ℝ) x) μ :=
      ((∑ k ∈ Finset.range N, f k : cumulantL μ).2.2).congr
        (by rw [Submodule.coe_sum]; exact coeFn_finset_sum (fun k ↦ (f k).1) N)
    calc ∫ x, |(∑ k ∈ Finset.range N, (f k : X → ℝ) x) + (f N : X → ℝ) x| ∂μ
        ≤ ∫ x, (|∑ k ∈ Finset.range N, (f k : X → ℝ) x| + |(f N : X → ℝ) x|) ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (hsum_int.abs.add (f N).2.2.abs) (Eventually.of_forall fun x ↦ abs_add_le _ _)
      _ = (∫ x, |∑ k ∈ Finset.range N, (f k : X → ℝ) x| ∂μ) +
            ∫ x, |(f N : X → ℝ) x| ∂μ := integral_add hsum_int.abs (f N).2.2.abs
      _ ≤ (∑ k ∈ Finset.range N, ∫ x, |(f k : X → ℝ) x| ∂μ) +
            ∫ x, |(f N : X → ℝ) x| ∂μ := by
          gcongr
          exact integral_abs_sum_range_le f N

private lemma exists_cesaro_limit_of_l1_bdd {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0)
    (y : AsymmetricNorm.DualCone (cumulantAsymmNorm μ).conj)
    {m₀ B : ℝ} (T : ℕ → cumulantL μ) (N₀ : ℕ)
    (hN₀ : ∀ n ≥ N₀, cumulantW μ (T n) - (y (T n) : EReal) < ((m₀ + 1 : ℝ) : EReal))
    (hl1_bdd : ∀ n : ℕ, ∫ x, |(T (n + N₀) : X → ℝ) x| ∂μ ≤ B) :
    ∃ (S : cumulantL μ) (φ : ℕ → ℕ) (M_exp : ℝ),
      StrictMono φ ∧
      (∀ k : ℕ, N₀ ≤ φ k) ∧
      (∀ N : ℕ, cumulantW μ (cesaroAvg T φ N) ≤ (M_exp : EReal)) ∧
      @Tendsto ℕ (cumulantM μ) (fun N ↦ cumulantLToM μ (cesaroAvg T φ N))
        atTop (@nhds (cumulantM μ) (cumulantMTopology μ) (cumulantLToM μ S)) ∧
      Tendsto (fun N : ℕ ↦ (cumulantAsymmNorm μ).conj (cesaroAvg T φ N - S)) atTop (𝓝 0) := by
  obtain ⟨f_lim, φ₀, hf_lim_int, hφ₀_mono, hkomlos⟩ :=
    exists_subseq_cesaro_tendsto_ae μ (fun n ↦ (T (n + N₀)).2.2) hl1_bdd
  let φ : ℕ → ℕ := fun k ↦ φ₀ k + N₀
  have hφ_mono : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hφ₀_mono hab) N₀
  have hR_ae : ∀ N : ℕ, (cesaroAvg T φ N : X → ℝ) =ᵐ[μ]
      fun x ↦ ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1), (T (φ k) : X → ℝ) x := by
    intro N
    have hcoe : (cesaroAvg T φ N).1 =
        ((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), (T (φ k)).1 := by
      dsimp [cesaroAvg]; rw [Submodule.coe_sum]
    filter_upwards [hcoe ▸ AEEqFun.coeFn_smul ((N + 1 : ℝ)⁻¹)
        (∑ k ∈ Finset.range (N + 1), (T (φ k)).1),
      coeFn_finset_sum (fun k ↦ (T (φ k)).1) (N + 1)] with x hsmul hsum
    simp only [hsmul, Pi.smul_apply, smul_eq_mul, hsum]
  have hae_tend :
      ∀ᵐ x ∂μ, Tendsto (fun N : ℕ ↦ (cesaroAvg T φ N : X → ℝ) x) atTop (𝓝 (f_lim x)) := by
    filter_upwards [hkomlos id strictMono_id, ae_all_iff.mpr hR_ae] with x hkx hxeq
    exact hkx.congr fun N ↦ (hxeq N).symm
  obtain ⟨S_ae, hS_ae⟩ : ∃ S_ae : X →ₘ[μ] ℝ, (S_ae : X → ℝ) =ᵐ[μ] f_lim :=
    ⟨AEEqFun.mk f_lim hf_lim_int.aestronglyMeasurable,
      AEEqFun.coeFn_mk f_lim hf_lim_int.aestronglyMeasurable⟩
  have hS_inm : TendstoInMeasure μ (fun N x ↦ (cesaroAvg T φ N : X → ℝ) x) atTop (S_ae : X → ℝ) :=
    (tendstoInMeasure_of_tendsto_ae (fun N ↦ (cesaroAvg T φ N).1.aestronglyMeasurable)
      hae_tend).congr' (Eventually.of_forall fun _ ↦ Filter.EventuallyEq.rfl) hS_ae.symm
  have hS_kyfan : Tendsto (fun N : ℕ ↦ KyFanInMeasure.ofAEEqFun (cesaroAvg T φ N).1) atTop
      (𝓝 (KyFanInMeasure.ofAEEqFun S_ae)) :=
    KyFanInMeasure.tendsto_kyFanInMeasure_iff_tendstoInMeasure.mpr hS_inm
  have hS_mem_M : S_ae ∈ cumulantM μ :=
    isClosed_closure.mem_of_tendsto hS_kyfan
      (Eventually.of_forall fun N ↦ (cesaroAvg T φ N).2.1)
  let S_M : cumulantM μ := ⟨S_ae, hS_mem_M⟩
  have hR_tend_M : @Tendsto ℕ (cumulantM μ) (fun N ↦ cumulantLToM μ (cesaroAvg T φ N)) atTop
      (@nhds (cumulantM μ) (cumulantMTopology μ) S_M) := by
    rw [cumulantMTopology_def, nhds_induced, tendsto_comap_iff]
    exact hS_kyfan
  have hgR_le_m1 : ∀ N : ℕ,
      cumulantW μ (cesaroAvg T φ N) - (y (cesaroAvg T φ N) : EReal) ≤ ((m₀ + 1 : ℝ) : EReal) := by
    intro N
    have h1 := convex_average_sub_le_sum (isConvexFunc_cumulantW μ) y.toLinearMap
      (fun k ↦ T (φ k)) (fun _ ↦ m₀ + 1) N
      (fun k _ ↦ (hN₀ (φ k) (Nat.le_add_left N₀ (φ₀ k))).le)
    refine h1.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [EReal.coe_eq_coe_iff]
    have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
    have hN1 : (N + 1 : ℝ) ≠ 0 := hN1_pos.ne'
    push_cast; field_simp
  obtain ⟨Cy, hCy_nn, hCy⟩ := y.bounded
  have hCy_l1 : ∀ U : cumulantL μ, |y U| ≤ Cy * ∫ x, |(U : X → ℝ) x| ∂μ := by
    intro U
    have h1 : y U ≤ Cy * ∫ x, |(U : X → ℝ) x| ∂μ :=
      (hCy U).trans (mul_le_mul_of_nonneg_left (conj_cumulantAsymmNorm_le_integral_abs U) hCy_nn)
    have h2 : -y U ≤ Cy * ∫ x, |(U : X → ℝ) x| ∂μ := by
      have hneg := hCy (-U); rw [y.map_neg] at hneg
      refine hneg.trans (mul_le_mul_of_nonneg_left ?_ hCy_nn)
      have habs_neg : ∫ x, |((-U : cumulantL μ) : X → ℝ) x| ∂μ = ∫ x, |(U : X → ℝ) x| ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [AEEqFun.coeFn_neg U.1] with x hx
        simp only [Submodule.coe_neg, hx, Pi.neg_apply, abs_neg]
      rw [← habs_neg]; exact conj_cumulantAsymmNorm_le_integral_abs (-U)
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hR_l1_bdd : ∀ N : ℕ, ∫ x, |(cesaroAvg T φ N : X → ℝ) x| ∂μ ≤ B := by
    intro N
    have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
    have hN1 : (N + 1 : ℝ) ≠ 0 := hN1_pos.ne'
    have hsub_le : ∫ x, |(cesaroAvg T φ N : X → ℝ) x| ∂μ ≤
        ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1), ∫ x, |(T (φ k) : X → ℝ) x| ∂μ := by
      calc ∫ x, |(cesaroAvg T φ N : X → ℝ) x| ∂μ
          = ∫ x, |((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1), (T (φ k) : X → ℝ) x| ∂μ :=
            integral_congr_ae (by filter_upwards [hR_ae N] with x hx; rw [hx])
        _ = ((N + 1 : ℝ)⁻¹) *
              ∫ x, |∑ k ∈ Finset.range (N + 1), (T (φ k) : X → ℝ) x| ∂μ := by
            simp_rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN1_pos.le)]
            exact integral_const_mul _ _
        _ ≤ ((N + 1 : ℝ)⁻¹) *
              ∑ k ∈ Finset.range (N + 1), ∫ x, |(T (φ k) : X → ℝ) x| ∂μ :=
            mul_le_mul_of_nonneg_left
              (integral_abs_sum_range_le (fun k ↦ T (φ k)) (N + 1))
              (inv_nonneg.mpr hN1_pos.le)
    calc ∫ x, |(cesaroAvg T φ N : X → ℝ) x| ∂μ
        ≤ ((N + 1 : ℝ)⁻¹) * ∑ _k ∈ Finset.range (N + 1), B :=
          hsub_le.trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ ↦ hl1_bdd (φ₀ k)) (inv_nonneg.mpr hN1_pos.le))
      _ = B := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; field_simp
  let M_exp : ℝ := m₀ + 1 + Cy * B
  have hWR_le : ∀ N : ℕ, cumulantW μ (cesaroAvg T φ N) ≤ (M_exp : EReal) := by
    intro N
    have hy_le : y (cesaroAvg T φ N) ≤ Cy * B :=
      (le_abs_self _).trans ((hCy_l1 (cesaroAvg T φ N)).trans
        (mul_le_mul_of_nonneg_left (hR_l1_bdd N) hCy_nn))
    exact (ereal_sub_coe_le_iff (hgR_le_m1 N)).trans
      (EReal.coe_le_coe_iff.mpr (by dsimp [M_exp]; linarith))
  have hWS_M_le : cumulantWbar μ S_M ≤ (M_exp : EReal) := by
    refine le_of_forall_lt fun b hb ↦ ?_
    cases b using EReal.rec with
    | bot => exact EReal.bot_lt_coe M_exp
    | top => exact absurd hb (not_lt_of_ge le_top)
    | coe c =>
      obtain ⟨N, hN⟩ := (hR_tend_M.eventually
        (lowerSemicontinuous_cumulantWbar hμ_int hμ_zero S_M c hb)).exists
      exact lt_of_lt_of_le (hN : (c : EReal) < cumulantW μ (cesaroAvg T φ N)) (hWR_le N)
  have hWS_M_lt : cumulantWbar μ S_M < ⊤ := hWS_M_le.trans_lt (EReal.coe_lt_top M_exp)
  obtain ⟨hS_mem_L, _⟩ := cumulantWbar_mem_cumulantL_and_integral_nonneg hμ_int hμ_zero hWS_M_lt
  let S : cumulantL μ := ⟨S_ae, hS_mem_L⟩
  have hS_M_eq : S_M = cumulantLToM μ S := rfl
  rw [hS_M_eq] at hR_tend_M
  have hexp_R : ∀ N : ℕ, Integrable (fun x ↦ Real.exp ((cesaroAvg T φ N : X → ℝ) x)) μ :=
    fun N ↦ by
      have hlt := (hWR_le N).trans_lt (EReal.coe_lt_top M_exp)
      exact expCumulant_lt_top_iff.mp
        ((cumulantW_eq_expCumulant_of_lt_top hμ_int hμ_zero hlt).1 ▸ hlt)
  have hint_exp_R :
      ∀ N : ℕ, ∫ x, Real.exp ((cesaroAvg T φ N : X → ℝ) x) ∂μ ≤ Real.exp M_exp := by
    intro N
    have hle := hWR_le N
    have hlt := hle.trans_lt (EReal.coe_lt_top M_exp)
    rw [(cumulantW_eq_expCumulant_of_lt_top hμ_int hμ_zero hlt).1,
      expCumulant_eq_of_integrable (hexp_R N), EReal.coe_le_coe_iff] at hle
    exact (Real.log_le_iff_le_exp (integral_exp_pos μ (hexp_R N))).mp hle
  have hR_conj_tend :
      Tendsto (fun N : ℕ ↦ (cumulantAsymmNorm μ).conj (cesaroAvg T φ N - S)) atTop (𝓝 0) :=
    tendsto_conj_sub_of_tendstoInMeasure_of_integral_exp_le hS_inm
      hexp_R (Real.exp_pos M_exp).le hint_exp_R
  exact ⟨S, φ, M_exp, hφ_mono, fun k ↦ Nat.le_add_left N₀ (φ₀ k),
    hWR_le, hR_tend_M, hR_conj_tend⟩

private lemma exists_minimiser_of_minimising_seq {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0)
    (y : AsymmetricNorm.DualCone (cumulantAsymmNorm μ).conj)
    {ε : ℝ} (hε : 0 < ε) {C : ℝ}
    (hC : ∀ z : AsymmetricNorm.DualCone (cumulantAsymmNorm μ).conj,
      ‖AsymmetricNorm.DualCone.toStrongDual (cumulantAsymmNorm μ).conj z‖ < ε →
        fenchelConj (cumulantAsymmNorm μ) (cumulantW μ) (y + z) ≤ (C : EReal))
    (T : ℕ → cumulantL μ)
    (hmin : Tendsto (fun n ↦ cumulantW μ (T n) - (y (T n) : EReal)) atTop
      (𝓝 (⨅ U : cumulantL μ, cumulantW μ U - (y U : EReal)))) :
    ∃ (S : cumulantL μ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      cumulantW μ S - (y S : EReal) = (⨅ U : cumulantL μ, cumulantW μ U - (y U : EReal)) ∧
      Tendsto (fun N : ℕ ↦ (cumulantAsymmNorm μ).conj
        ((((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), T (φ k)) - S)) atTop (𝓝 0) := by
  let g : cumulantL μ → EReal := fun U ↦ cumulantW μ U - (y U : EReal)
  let m : EReal := ⨅ U : cumulantL μ, g U
  obtain ⟨hm_ne_bot, hm_ne_top⟩ := cumulantW_iInf_ne_bot_and_ne_top hμ_int hμ_zero y hε hC
  let m₀ : ℝ := m.toReal
  have hm_eq : m = (m₀ : EReal) := (EReal.coe_toReal hm_ne_top hm_ne_bot).symm
  have hmin' : Tendsto (fun n ↦ g (T n)) atTop (𝓝 (m₀ : EReal)) := hm_eq ▸ hmin
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hmin' (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith : m₀ < m₀ + 1))))
  let B : ℝ := (m₀ + 1 + C) / (ε / 4)
  have hl1_bdd : ∀ n : ℕ, ∫ x, |(T (n + N₀) : X → ℝ) x| ∂μ ≤ B := by
    intro n
    have hlt := lt_of_le_of_lt (cumulantW_sub_l1_coercive hμ_int hμ_zero y hε hC (T (n + N₀)))
      (hN₀ (n + N₀) (Nat.le_add_left N₀ n))
    rw [EReal.coe_lt_coe_iff] at hlt
    dsimp [B]; rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨S, φ, M_exp, hφ_mono, hφ_ge_N₀, hWR_le, hR_tend_M, hR_conj_tend⟩ :=
    exists_cesaro_limit_of_l1_bdd hμ_int hμ_zero y T N₀ hN₀ hl1_bdd
  have hrk_ex : ∀ k : ℕ, ∃ r : ℝ, g (T (φ k)) = (r : EReal) ∧ m₀ ≤ r ∧ r ≤ m₀ + 1 := by
    intro k
    have hle1 : g (T (φ k)) < ((m₀ + 1 : ℝ) : EReal) := hN₀ (φ k) (hφ_ge_N₀ k)
    have hge0 : (m₀ : EReal) ≤ g (T (φ k)) := hm_eq ▸ iInf_le g (T (φ k))
    have hne_bot : g (T (φ k)) ≠ ⊥ := fun hb ↦ by
      rw [hb] at hge0; exact absurd hge0 (not_le_of_gt (EReal.bot_lt_coe m₀))
    have hne_top : g (T (φ k)) ≠ ⊤ := fun ht ↦ by
      rw [ht] at hle1; exact absurd hle1 (not_lt_of_ge le_top)
    refine ⟨(g (T (φ k))).toReal, (EReal.coe_toReal hne_top hne_bot).symm, ?_, ?_⟩
    · rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne_top hne_bot]; exact hge0
    · rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne_top hne_bot]; exact hle1.le
  choose rk hrk_eq _ _ using hrk_ex
  have hrk_tend : Tendsto rk atTop (𝓝 m₀) := by
    have hcomp : Tendsto (fun k ↦ ((rk k : ℝ) : EReal)) atTop (𝓝 (m₀ : EReal)) := by
      have h1 : Tendsto (fun k ↦ g (T (φ k))) atTop (𝓝 (m₀ : EReal)) :=
        hmin'.comp hφ_mono.tendsto_atTop
      have heq : (fun k ↦ g (T (φ k))) = fun k ↦ (rk k : EReal) := funext hrk_eq
      rwa [heq] at h1
    exact EReal.tendsto_coe.mp hcomp
  have hgR_le : ∀ N : ℕ,
      g (cesaroAvg T φ N) ≤ ((((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1), rk k : ℝ) : EReal) :=
    fun N ↦ convex_average_sub_le_sum (isConvexFunc_cumulantW μ) y.toLinearMap
      (fun k ↦ T (φ k)) rk N fun k _ ↦ (hrk_eq k).le
  have hgR_tend : Tendsto (fun N ↦ g (cesaroAvg T φ N)) atTop (𝓝 (m₀ : EReal)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((continuous_coe_real_ereal.tendsto _).comp (tendsto_cesaro_real hrk_tend))
      (fun N ↦ hm_eq ▸ iInf_le g (cesaroAvg T φ N)) hgR_le
  obtain ⟨Cy, hCy_nn, hCy⟩ := y.bounded
  have hgS_eq : g S = m := by
    refine le_antisymm ?_ (iInf_le g S)
    have hS_lt : cumulantW μ S < ⊤ := by
      refine (le_of_forall_lt fun b hb ↦ ?_).trans_lt (EReal.coe_lt_top M_exp)
      cases b using EReal.rec with
      | bot => exact EReal.bot_lt_coe M_exp
      | top => exact absurd hb (not_lt_of_ge le_top)
      | coe c =>
        obtain ⟨N, hN⟩ := (hR_tend_M.eventually
          (lowerSemicontinuous_cumulantWbar hμ_int hμ_zero (cumulantLToM μ S) c hb)).exists
        exact lt_of_lt_of_le (hN : (c : EReal) < cumulantW μ (cesaroAvg T φ N)) (hWR_le N)
    let rS : ℝ := (cumulantW μ S).toReal
    have hrS : cumulantW μ S = (rS : EReal) :=
      (EReal.coe_toReal hS_lt.ne (cumulantWbar_ne_bot hμ_int hμ_zero _)).symm
    have hgS_coe : g S = ((rS - y S : ℝ) : EReal) := by
      change cumulantW μ S - (y S : EReal) = _; rw [hrS, ← EReal.coe_sub]
    rw [hgS_coe, hm_eq, EReal.coe_le_coe_iff]
    by_contra hnot
    push Not at hnot
    let δ : ℝ := (rS - y S - m₀) / 4
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hev_lsc : ∀ᶠ N in atTop, ((rS - δ : ℝ) : EReal) < cumulantW μ (cesaroAvg T φ N) :=
      hR_tend_M.eventually (lowerSemicontinuous_cumulantWbar hμ_int hμ_zero (cumulantLToM μ S)
        (rS - δ) (by change ((rS - δ : ℝ) : EReal) < cumulantW μ S
                     rw [hrS, EReal.coe_lt_coe_iff]; linarith))
    have hev_y : ∀ᶠ N in atTop, y (cesaroAvg T φ N) < y S + δ := by
      refine (hR_conj_tend.eventually
          (Iio_mem_nhds (div_pos hδ (by linarith : 0 < Cy + 1)))).mono fun N hN ↦ ?_
      have hdiff_y : y (cesaroAvg T φ N) - y S = y (cesaroAvg T φ N - S) :=
        (y.map_sub (cesaroAvg T φ N) S).symm
      have hlt2 : Cy * (cumulantAsymmNorm μ).conj (cesaroAvg T φ N - S) < δ := by
        calc Cy * (cumulantAsymmNorm μ).conj (cesaroAvg T φ N - S)
            ≤ (Cy + 1) * (cumulantAsymmNorm μ).conj (cesaroAvg T φ N - S) :=
              mul_le_mul_of_nonneg_right (by linarith) ((cumulantAsymmNorm μ).conj.nonneg _)
          _ < (Cy + 1) * (δ / (Cy + 1)) := mul_lt_mul_of_pos_left hN (by linarith)
          _ = δ := mul_div_cancel₀ δ (by linarith)
      linarith [hCy (cesaroAvg T φ N - S)]
    have hev_g : ∀ᶠ N in atTop, g (cesaroAvg T φ N) < ((m₀ + δ : ℝ) : EReal) :=
      hgR_tend (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith)))
    obtain ⟨N, hNlsc, hNy, hNg⟩ := (hev_lsc.and (hev_y.and hev_g)).exists
    have hRN_lt : cumulantW μ (cesaroAvg T φ N) < ⊤ :=
      (hWR_le N).trans_lt (EReal.coe_lt_top M_exp)
    let rRN : ℝ := (cumulantW μ (cesaroAvg T φ N)).toReal
    have hrRN : cumulantW μ (cesaroAvg T φ N) = (rRN : EReal) :=
      (EReal.coe_toReal hRN_lt.ne (cumulantWbar_ne_bot hμ_int hμ_zero _)).symm
    rw [hrRN, EReal.coe_lt_coe_iff] at hNlsc
    dsimp [g] at hNg
    rw [hrRN, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hNg
    dsimp [δ] at hNlsc hNy hNg
    linarith
  exact ⟨S, φ, hφ_mono, hgS_eq, hR_conj_tend⟩

private lemma lt_top_of_sub_coe_eq_coe {v : EReal} {y m₀ : ℝ}
    (h : v - (y : EReal) = (m₀ : EReal)) : v < ⊤ := by
  by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop, EReal.top_sub_coe] at h
  exact absurd h (EReal.coe_ne_top m₀).symm

private lemma cumulantW_minimisers_diff_const_ae {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0)
    (y : AsymmetricNorm.DualCone (cumulantAsymmNorm μ).conj)
    {m₀ : ℝ}
    (hm_le : ∀ U : cumulantL μ, (m₀ : EReal) ≤ cumulantW μ U - (y U : EReal))
    {S S' : cumulantL μ}
    (hS : cumulantW μ S - (y S : EReal) = (m₀ : EReal))
    (hS' : cumulantW μ S' - (y S' : EReal) = (m₀ : EReal)) :
    ∃ c : ℝ, ∀ᵐ x ∂μ, (S' : X → ℝ) x - (S : X → ℝ) x = c := by
  have hS_lt : cumulantW μ S < ⊤ := lt_top_of_sub_coe_eq_coe hS
  have hS'_lt : cumulantW μ S' < ⊤ := lt_top_of_sub_coe_eq_coe hS'
  have hexp_S : Integrable (fun x ↦ Real.exp ((S : X → ℝ) x)) μ :=
    expCumulant_lt_top_iff.mp ((cumulantW_eq_expCumulant_of_lt_top hμ_int hμ_zero hS_lt).1 ▸ hS_lt)
  have hexp_S' : Integrable (fun x ↦ Real.exp ((S' : X → ℝ) x)) μ :=
    expCumulant_lt_top_iff.mp
      ((cumulantW_eq_expCumulant_of_lt_top hμ_int hμ_zero hS'_lt).1 ▸ hS'_lt)
  have hS_val : Real.log (∫ x, Real.exp ((S : X → ℝ) x) ∂μ) = m₀ + y S := by
    have h1 := hS
    rw [(cumulantW_eq_expCumulant_of_lt_top hμ_int hμ_zero hS_lt).1,
      expCumulant_eq_of_integrable hexp_S, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at h1
    linarith
  have hS'_val : Real.log (∫ x, Real.exp ((S' : X → ℝ) x) ∂μ) = m₀ + y S' := by
    have h1 := hS'
    rw [(cumulantW_eq_expCumulant_of_lt_top hμ_int hμ_zero hS'_lt).1,
      expCumulant_eq_of_integrable hexp_S', ← EReal.coe_sub, EReal.coe_eq_coe_iff] at h1
    linarith
  let U : cumulantL μ := ((1 / 2 : ℝ)) • S + ((1 / 2 : ℝ)) • S'
  have hU_eq : cumulantW μ U - (y U : EReal) = (m₀ : EReal) := by
    refine le_antisymm ?_ (hm_le U)
    have hconv_r : Convex ℝ {q : cumulantL μ × ℝ | cumulantW μ q.1 ≤ (q.2 : EReal)} :=
      (isEpigraphConvex_iff_convex_real (cumulantW μ)).mp
        (isConvexFunc_iff.mp (isConvexFunc_cumulantW μ))
    have hWS : cumulantW μ S ≤ ((m₀ + y S : ℝ) : EReal) := by
      rw [(cumulantW_eq_expCumulant_of_lt_top hμ_int hμ_zero hS_lt).1,
        expCumulant_eq_of_integrable hexp_S, EReal.coe_le_coe_iff]; linarith
    have hWS' : cumulantW μ S' ≤ ((m₀ + y S' : ℝ) : EReal) := by
      rw [(cumulantW_eq_expCumulant_of_lt_top hμ_int hμ_zero hS'_lt).1,
        expCumulant_eq_of_integrable hexp_S', EReal.coe_le_coe_iff]; linarith
    have hmem : cumulantW μ U ≤
        (((1 / 2 : ℝ) * (m₀ + y S) + (1 / 2 : ℝ) * (m₀ + y S') : ℝ) : EReal) :=
      hconv_r (x := (S, m₀ + y S)) (by simpa using hWS)
        (y := (S', m₀ + y S')) (by simpa using hWS') (a := 1 / 2) (b := 1 / 2)
        (by positivity) (by positivity) (by norm_num)
    have hyU : y U = (1 / 2 : ℝ) * y S + (1 / 2 : ℝ) * y S' := by
      simp only [U, y.map_add, y.map_smul]
    refine (EReal.sub_le_sub hmem (le_refl (y U : EReal))).trans_eq ?_
    rw [hyU, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring
  have hU_lt : cumulantW μ U < ⊤ := lt_top_of_sub_coe_eq_coe hU_eq
  have hexp_U : Integrable (fun x ↦ Real.exp ((U : X → ℝ) x)) μ :=
    expCumulant_lt_top_iff.mp ((cumulantW_eq_expCumulant_of_lt_top hμ_int hμ_zero hU_lt).1 ▸ hU_lt)
  have hU_val : Real.log (∫ x, Real.exp ((U : X → ℝ) x) ∂μ) =
      m₀ + (1 / 2 : ℝ) * y S + (1 / 2 : ℝ) * y S' := by
    have h1 := hU_eq
    rw [(cumulantW_eq_expCumulant_of_lt_top hμ_int hμ_zero hU_lt).1,
      expCumulant_eq_of_integrable hexp_U, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at h1
    have hyU : y U = (1 / 2 : ℝ) * y S + (1 / 2 : ℝ) * y S' := by
      simp only [U, y.map_add, y.map_smul]
    linarith
  let α : ℝ := y S' - y S
  let Z : ℝ := ∫ x, Real.exp ((S : X → ℝ) x) ∂μ
  have hZ_eq : Z = Real.exp (m₀ + y S) := by
    have h1 := congrArg Real.exp hS_val; rwa [Real.exp_log (integral_exp_pos μ hexp_S)] at h1
  have hint_S' : ∫ x, Real.exp ((S' : X → ℝ) x) ∂μ = Z * Real.exp α := by
    have h1 := congrArg Real.exp hS'_val; rw [Real.exp_log (integral_exp_pos μ hexp_S')] at h1
    rw [h1, hZ_eq, ← Real.exp_add]; congr 1; dsimp [α]; ring
  have hint_U : ∫ x, Real.exp ((U : X → ℝ) x) ∂μ = Z * Real.exp (α / 2) := by
    have h1 := congrArg Real.exp hU_val; rw [Real.exp_log (integral_exp_pos μ hexp_U)] at h1
    rw [h1, hZ_eq, ← Real.exp_add]; congr 1; dsimp [α]; ring
  let f_sq : X → ℝ := fun x ↦ Real.exp ((S : X → ℝ) x) *
    (Real.exp (((S' : X → ℝ) x - (S : X → ℝ) x) / 2) - Real.exp (α / 2)) ^ 2
  have hf_sq_ae : f_sq =ᵐ[μ] fun x ↦
      Real.exp ((S' : X → ℝ) x) - 2 * Real.exp (α / 2) * Real.exp ((U : X → ℝ) x) +
        Real.exp α * Real.exp ((S : X → ℝ) x) := by
    filter_upwards [AEEqFun.coeFn_add (((1 / 2 : ℝ)) • S.1) (((1 / 2 : ℝ)) • S'.1),
      AEEqFun.coeFn_smul (1 / 2 : ℝ) S.1,
      AEEqFun.coeFn_smul (1 / 2 : ℝ) S'.1] with x hadd hs1 hs2
    have hUx : (U : X → ℝ) x = (1 / 2 : ℝ) * (S : X → ℝ) x + (1 / 2 : ℝ) * (S' : X → ℝ) x := by
      simp only [U, Submodule.coe_add, Submodule.coe_smul, hadd, hs1, hs2, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
    have h1 : Real.exp ((S : X → ℝ) x) *
        (Real.exp (((S' : X → ℝ) x - (S : X → ℝ) x) / 2)) ^ 2 = Real.exp ((S' : X → ℝ) x) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp ((S : X → ℝ) x) *
        Real.exp (((S' : X → ℝ) x - (S : X → ℝ) x) / 2) = Real.exp ((U : X → ℝ) x) := by
      rw [← Real.exp_add, hUx]; congr 1; ring
    have h3 : (Real.exp (α / 2)) ^ 2 = Real.exp α := by rw [sq, ← Real.exp_add]; congr 1; ring
    dsimp [f_sq]
    calc Real.exp ((S : X → ℝ) x) *
          (Real.exp (((S' : X → ℝ) x - (S : X → ℝ) x) / 2) - Real.exp (α / 2)) ^ 2
        = Real.exp ((S : X → ℝ) x) * (Real.exp (((S' : X → ℝ) x - (S : X → ℝ) x) / 2)) ^ 2 -
            2 * Real.exp (α / 2) *
              (Real.exp ((S : X → ℝ) x) * Real.exp (((S' : X → ℝ) x - (S : X → ℝ) x) / 2)) +
            (Real.exp (α / 2)) ^ 2 * Real.exp ((S : X → ℝ) x) := by ring
      _ = Real.exp ((S' : X → ℝ) x) - 2 * Real.exp (α / 2) * Real.exp ((U : X → ℝ) x) +
            Real.exp α * Real.exp ((S : X → ℝ) x) := by rw [h1, h2, h3]
  have hf_sq_zero : ∫ x, f_sq x ∂μ = 0 := by
    have hint1 : Integrable (fun x ↦
        Real.exp ((S' : X → ℝ) x) - 2 * Real.exp (α / 2) * Real.exp ((U : X → ℝ) x)) μ :=
      hexp_S'.sub (hexp_U.const_mul _)
    rw [integral_congr_ae hf_sq_ae, integral_add hint1 (hexp_S.const_mul _),
      integral_sub hexp_S' (hexp_U.const_mul _), integral_const_mul, integral_const_mul,
      hint_S', hint_U]
    change Z * Real.exp α - 2 * Real.exp (α / 2) * (Z * Real.exp (α / 2)) + Real.exp α * Z = 0
    have hexp_half : Real.exp (α / 2) * Real.exp (α / 2) = Real.exp α := by
      rw [← Real.exp_add]; congr 1; ring
    calc Z * Real.exp α - 2 * Real.exp (α / 2) * (Z * Real.exp (α / 2)) + Real.exp α * Z
        = 2 * Z * (Real.exp α - Real.exp (α / 2) * Real.exp (α / 2)) := by ring
      _ = 0 := by rw [hexp_half, sub_self, mul_zero]
  have hae_sq : ∀ᵐ x ∂μ, f_sq x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      (((hexp_S'.sub (hexp_U.const_mul (2 * Real.exp (α / 2)))).add
        (hexp_S.const_mul (Real.exp α))).congr hf_sq_ae.symm)).mp hf_sq_zero
  refine ⟨α, ?_⟩
  filter_upwards [hae_sq] with x hx
  have hsq0 := (mul_eq_zero.mp hx).resolve_left (Real.exp_pos _).ne'
  have hdiv_eq : ((S' : X → ℝ) x - (S : X → ℝ) x) / 2 = α / 2 :=
    Real.exp_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  linarith

private lemma exists_maximal_minimiser {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0)
    (y : AsymmetricNorm.DualCone (cumulantAsymmNorm μ).conj)
    {ε : ℝ} (hε : 0 < ε) {C : ℝ}
    (hC : ∀ z : AsymmetricNorm.DualCone (cumulantAsymmNorm μ).conj,
      ‖AsymmetricNorm.DualCone.toStrongDual (cumulantAsymmNorm μ).conj z‖ < ε →
        fenchelConj (cumulantAsymmNorm μ) (cumulantW μ) (y + z) ≤ (C : EReal))
    {m₀ : ℝ}
    (hm_le : ∀ U : cumulantL μ, (m₀ : EReal) ≤ cumulantW μ U - (y U : EReal))
    {S : cumulantL μ}
    (hS : cumulantW μ S - (y S : EReal) = (m₀ : EReal)) :
    ∃ T : cumulantL μ,
      cumulantW μ T - (y T : EReal) = (m₀ : EReal) ∧
      ∀ S' : cumulantL μ, cumulantW μ S' - (y S' : EReal) = (m₀ : EReal) →
        ∀ᵐ x ∂μ, (S' : X → ℝ) x ≤ (T : X → ℝ) x := by
  let I : Set ℝ := {c : ℝ | ∃ S' : cumulantL μ,
    cumulantW μ S' - (y S' : EReal) = (m₀ : EReal) ∧
    ∀ᵐ x ∂μ, (S' : X → ℝ) x - (S : X → ℝ) x = c}
  have hI_nonempty : I.Nonempty := ⟨0, S, hS, Eventually.of_forall fun _ ↦ sub_self _⟩
  let B₀ : ℝ := (m₀ + C) / (ε / 4)
  have hI_bdd : BddAbove I := by
    refine ⟨B₀ + ∫ x, |(S : X → ℝ) x| ∂μ, ?_⟩
    rintro c ⟨S', hS', hae⟩
    have hcoerc := cumulantW_sub_l1_coercive hμ_int hμ_zero y hε hC S'
    rw [hS', EReal.coe_le_coe_iff] at hcoerc
    have hS'_l1 : ∫ x, |(S' : X → ℝ) x| ∂μ ≤ B₀ := by
      dsimp [B₀]; rw [le_div_iff₀ (by positivity)]; linarith
    have hc_int : c = ∫ x, ((S' : X → ℝ) x - (S : X → ℝ) x) ∂μ := by
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    calc c ≤ |c| := le_abs_self c
      _ = |∫ x, ((S' : X → ℝ) x - (S : X → ℝ) x) ∂μ| := by rw [← hc_int]
      _ ≤ ∫ x, |(S' : X → ℝ) x - (S : X → ℝ) x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, (|(S' : X → ℝ) x| + |(S : X → ℝ) x|) ∂μ :=
          integral_mono (S'.2.2.sub S.2.2).abs (S'.2.2.abs.add S.2.2.abs) (fun x ↦ abs_sub _ _)
      _ = (∫ x, |(S' : X → ℝ) x| ∂μ) + ∫ x, |(S : X → ℝ) x| ∂μ := integral_add S'.2.2.abs S.2.2.abs
      _ ≤ B₀ + ∫ x, |(S : X → ℝ) x| ∂μ := by linarith
  let c_star : ℝ := sSup I
  obtain ⟨ck, _, hck_tend, hck_mem⟩ := exists_seq_tendsto_sSup hI_nonempty hI_bdd
  choose Sk hSk_min hSk_ae using hck_mem
  let T_fn : X → ℝ := fun x ↦ (S : X → ℝ) x + c_star
  have hT_fn_int : Integrable T_fn μ := S.2.2.add (integrable_const c_star)
  let T_ae : X →ₘ[μ] ℝ := AEEqFun.mk T_fn hT_fn_int.aestronglyMeasurable
  have hSk_ae_tend : ∀ᵐ x ∂μ, Tendsto (fun k : ℕ ↦ (Sk k : X → ℝ) x) atTop (𝓝 (T_fn x)) := by
    have hall : ∀ᵐ x ∂μ, ∀ k : ℕ, (Sk k : X → ℝ) x = (S : X → ℝ) x + ck k :=
      ae_all_iff.mpr fun k ↦ by filter_upwards [hSk_ae k] with x hx; linarith
    filter_upwards [hall] with x hx
    exact (tendsto_const_nhds.add hck_tend).congr fun k ↦ (hx k).symm
  have hT_inm : TendstoInMeasure μ (fun k x ↦ (Sk k : X → ℝ) x) atTop (T_ae : X → ℝ) :=
    (tendstoInMeasure_of_tendsto_ae (fun k ↦ (Sk k).1.aestronglyMeasurable) hSk_ae_tend).congr'
      (Eventually.of_forall fun _ ↦ Filter.EventuallyEq.rfl)
      (AEEqFun.coeFn_mk T_fn hT_fn_int.aestronglyMeasurable).symm
  have hT_kyfan : Tendsto (fun k : ℕ ↦ KyFanInMeasure.ofAEEqFun (Sk k).1) atTop
      (𝓝 (KyFanInMeasure.ofAEEqFun T_ae)) :=
    KyFanInMeasure.tendsto_kyFanInMeasure_iff_tendstoInMeasure.mpr hT_inm
  have hT_mem_M : T_ae ∈ cumulantM μ :=
    isClosed_closure.mem_of_tendsto hT_kyfan (Eventually.of_forall fun k ↦ (Sk k).2.1)
  let T : cumulantL μ := ⟨T_ae, hT_mem_M, hT_fn_int.congr
    (AEEqFun.coeFn_mk T_fn hT_fn_int.aestronglyMeasurable).symm⟩
  have hT_tend_M : @Tendsto ℕ (cumulantM μ) (fun k ↦ cumulantLToM μ (Sk k)) atTop
      (@nhds (cumulantM μ) (cumulantMTopology μ) (cumulantLToM μ T)) := by
    rw [cumulantMTopology_def, nhds_induced, tendsto_comap_iff]; exact hT_kyfan
  have hSk_T_l1 : ∀ k : ℕ,
      ∫ x, |((Sk k - T : cumulantL μ) : X → ℝ) x| ∂μ = |ck k - c_star| := by
    intro k
    have hae :
        (fun x ↦ |((Sk k - T : cumulantL μ) : X → ℝ) x|) =ᵐ[μ] fun _ ↦ |ck k - c_star| := by
      filter_upwards [hSk_ae k, AEEqFun.coeFn_sub (Sk k).1 T.1,
        AEEqFun.coeFn_mk T_fn hT_fn_int.aestronglyMeasurable] with x hx hsub hT
      have hTx : (T : X → ℝ) x = (S : X → ℝ) x + c_star := hT
      simp only [Submodule.coe_sub, hsub, Pi.sub_apply, hTx]
      congr 1; linarith
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hT_Sk_l1 : ∀ k : ℕ,
      ∫ x, |((T - Sk k : cumulantL μ) : X → ℝ) x| ∂μ = |ck k - c_star| := by
    intro k; rw [← hSk_T_l1 k]
    refine integral_congr_ae ?_
    filter_upwards [AEEqFun.coeFn_sub T.1 (Sk k).1,
      AEEqFun.coeFn_sub (Sk k).1 T.1] with x h1 h2
    simp only [Submodule.coe_sub, h1, h2, Pi.sub_apply]; exact abs_sub_comm _ _
  obtain ⟨Cy, hCy_nn, hCy⟩ := y.bounded
  have hSk_y_tend : Tendsto (fun k ↦ y (Sk k)) atTop (𝓝 (y T)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨K, hK⟩ :=
      (Metric.tendsto_atTop.mp hck_tend) (δ / (Cy + 1)) (div_pos hδ (by linarith))
    refine ⟨K, fun k hk ↦ ?_⟩
    have h1 : y (Sk k) - y T ≤ Cy * |ck k - c_star| := by
      rw [← y.map_sub, ← hSk_T_l1 k]
      exact (hCy (Sk k - T)).trans
        (mul_le_mul_of_nonneg_left
          (conj_cumulantAsymmNorm_le_integral_abs (Sk k - T)) hCy_nn)
    have h2 : y T - y (Sk k) ≤ Cy * |ck k - c_star| := by
      rw [← y.map_sub, ← hT_Sk_l1 k]
      exact (hCy (T - Sk k)).trans
        (mul_le_mul_of_nonneg_left
          (conj_cumulantAsymmNorm_le_integral_abs (T - Sk k)) hCy_nn)
    have hck_lt : Cy * |ck k - c_star| < δ := by
      calc Cy * |ck k - c_star|
          ≤ (Cy + 1) * |ck k - c_star| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (Cy + 1) * (δ / (Cy + 1)) :=
            mul_lt_mul_of_pos_left (Real.dist_eq (ck k) c_star ▸ hK k hk) (by linarith)
        _ = δ := mul_div_cancel₀ δ (by linarith)
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hWT_le : cumulantW μ T ≤ ((m₀ + y T : ℝ) : EReal) := by
    by_contra hnot
    have hgt : ((m₀ + y T : ℝ) : EReal) < cumulantW μ T := lt_of_not_ge hnot
    obtain ⟨δ, hδ, hr_lt⟩ :
        ∃ δ : ℝ, 0 < δ ∧ ((m₀ + y T + δ : ℝ) : EReal) < cumulantW μ T := by
      generalize hV : cumulantW μ T = V at hgt
      cases V with
      | bot => exact absurd hgt (not_lt_of_ge bot_le)
      | coe s =>
        have hs : m₀ + y T < s := EReal.coe_lt_coe_iff.mp hgt
        exact ⟨(s - (m₀ + y T)) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top _⟩
    have hev_lsc : ∀ᶠ k in atTop, ((m₀ + y T + δ : ℝ) : EReal) < cumulantW μ (Sk k) :=
      hT_tend_M.eventually
        (lowerSemicontinuous_cumulantWbar hμ_int hμ_zero (cumulantLToM μ T)
          (m₀ + y T + δ) hr_lt)
    have hev_y : ∀ᶠ k in atTop, y (Sk k) < y T + δ := hSk_y_tend (Iio_mem_nhds (by linarith))
    obtain ⟨k, hklsc, hky⟩ := (hev_lsc.and hev_y).exists
    have hSk_w : cumulantW μ (Sk k) = ((m₀ + y (Sk k) : ℝ) : EReal) := by
      have h1 := hSk_min k
      generalize hV : cumulantW μ (Sk k) = V at h1 ⊢
      cases V with
      | bot => exact absurd hV (cumulantWbar_ne_bot hμ_int hμ_zero _)
      | coe s =>
        rw [← EReal.coe_sub, EReal.coe_eq_coe_iff] at h1
        rw [EReal.coe_eq_coe_iff]
        linarith
      | top => rw [EReal.top_sub_coe] at h1; exact absurd h1 (EReal.coe_ne_top m₀).symm
    rw [hSk_w, EReal.coe_lt_coe_iff] at hklsc; linarith
  have hT_min : cumulantW μ T - (y T : EReal) = (m₀ : EReal) := by
    refine le_antisymm ?_ (hm_le T)
    refine (EReal.sub_le_sub hWT_le (le_refl (y T : EReal))).trans_eq ?_
    rw [← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring
  refine ⟨T, hT_min, fun S' hS' ↦ ?_⟩
  obtain ⟨c', hc'_ae⟩ := cumulantW_minimisers_diff_const_ae hμ_int hμ_zero y hm_le hS hS'
  have hc'_le : c' ≤ c_star := le_csSup hI_bdd ⟨S', hS', hc'_ae⟩
  filter_upwards [hc'_ae,
    AEEqFun.coeFn_mk T_fn hT_fn_int.aestronglyMeasurable] with x hxc hxT
  have hTx : (T : X → ℝ) x = (S : X → ℝ) x + c_star := hxT
  linarith

/-- **Main Theorem of Section 5, Example 2** (`document.tex:984-994`): let $\mu$ be a scalarly
first-order mean-zero Borel probability measure on a real locally convex space $X$, and let
$y \in \mathrm{dom}\,W_\mu^*$ satisfy
$\sup\{W_\mu^*(y + z) : z \in (\mathcal{L}(\mu), \bar{p}_\mu)^*,\; \|z\|_s^* < \epsilon\} < \infty$
for some $\epsilon > 0$. Then there exists $T \in \mathcal{L}(\mu)$ attaining
$\inf_{U \in \mathcal{L}(\mu)} [W_\mu(U) - y(U)]$, and every minimising sequence
$(T_n)_{n \in \mathbb{N}}$ of $W_\mu - y$ converges $\bar{p}_\mu$-weakly to $T$. -/
theorem cumulantW_example_attainment_and_weak_tendsto {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0)
    (y : AsymmetricNorm.DualCone (cumulantAsymmNorm μ).conj)
    {ε : ℝ} (hε : 0 < ε) {C : ℝ}
    (hC : ∀ z : AsymmetricNorm.DualCone (cumulantAsymmNorm μ).conj,
      ‖AsymmetricNorm.DualCone.toStrongDual (cumulantAsymmNorm μ).conj z‖ < ε →
        fenchelConj (cumulantAsymmNorm μ) (cumulantW μ) (y + z) ≤ (C : EReal)) :
    ∃ T : cumulantL μ,
      GateauxCondII (cumulantAsymmNorm μ) (cumulantW μ) T y := by
  let g : cumulantL μ → EReal := fun U ↦ cumulantW μ U - (y U : EReal)
  let m : EReal := ⨅ U : cumulantL μ, g U
  obtain ⟨hm_ne_bot, hm_ne_top⟩ := cumulantW_iInf_ne_bot_and_ne_top hμ_int hμ_zero y hε hC
  let m₀ : ℝ := m.toReal
  have hm_eq : m = (m₀ : EReal) := (EReal.coe_toReal hm_ne_top hm_ne_bot).symm
  have hex_seq : ∀ n : ℕ, ∃ U : cumulantL μ, g U < ((m₀ + 1 / ((n : ℝ) + 1) : ℝ) : EReal) :=
    fun n ↦ by
      have hm_lt : m < ((m₀ + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
        rw [hm_eq, EReal.coe_lt_coe_iff]
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      exact iInf_lt_iff.mp hm_lt
  choose U₀ hU₀ using hex_seq
  have hU₀_tend : Tendsto (fun n ↦ g (U₀ n)) atTop (𝓝 m) := by
    rw [hm_eq]
    have h0 : Tendsto (fun n : ℕ ↦ m₀ + 1 / ((n : ℝ) + 1)) atTop (𝓝 (m₀ + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((continuous_coe_real_ereal.tendsto _).comp h0)
      (fun n ↦ hm_eq ▸ iInf_le g (U₀ n)) (fun n ↦ (hU₀ n).le)
  obtain ⟨S, _, _, hS_min, _⟩ :=
    exists_minimiser_of_minimising_seq hμ_int hμ_zero y hε hC U₀ hU₀_tend
  have hm_le : ∀ U : cumulantL μ, (m₀ : EReal) ≤ g U := fun U ↦ hm_eq ▸ iInf_le g U
  obtain ⟨T, hT_min, hT_max⟩ := exists_maximal_minimiser hμ_int hμ_zero y hε hC hm_le
    (hS_min.trans hm_eq)
  refine ⟨T, gateauxCondII_iff.mpr ⟨hT_min.trans hm_eq.symm, fun T_seq hT_seq_min ↦ ?_⟩⟩
  rw [weakConverges_iff]
  intro φ
  by_contra hnot
  rw [not_le] at hnot
  obtain ⟨η, hη_pos, hη_lt⟩ : ∃ η : ℝ, 0 < η ∧
      (η : EReal) < Filter.limsup (fun n ↦ (φ (T_seq n - T) : EReal)) atTop := by
    generalize hL : Filter.limsup (fun n ↦ (φ (T_seq n - T) : EReal)) atTop = L at hnot
    cases L with
    | bot => exact absurd hnot (not_lt_of_ge bot_le)
    | coe r =>
      have hr_pos : 0 < r := EReal.coe_lt_coe_iff.mp hnot
      exact ⟨r / 2, half_pos hr_pos, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
  have hfreq : ∃ᶠ n in atTop, η ≤ φ (T_seq n - T) := by
    by_contra hnot_freq; rw [not_frequently] at hnot_freq
    have hlim_le : Filter.limsup (fun n ↦ (φ (T_seq n - T) : EReal)) atTop ≤ (η : EReal) :=
      Filter.limsup_le_of_le (by isBoundedDefault)
        (hnot_freq.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr (by linarith))
    exact not_lt_of_ge hlim_le hη_lt
  have hex_sub : ∀ k : ℕ, ∃ n ≥ k, η ≤ φ (T_seq n - T) := fun k ↦
    (hfreq.and_eventually (eventually_ge_atTop k)).exists.imp fun n ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  let ψ₀ : ℕ → ℕ := Nat.rec (hex_sub 0).choose fun k prev ↦ (hex_sub (prev + 1)).choose
  have hψ₀_mono : StrictMono ψ₀ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hex_sub (ψ₀ k + 1)).choose_spec.1
  have hψ₀_ge : ∀ k : ℕ, η ≤ φ (T_seq (ψ₀ k) - T) := fun k ↦ match k with
    | 0 => (hex_sub 0).choose_spec.2
    | k + 1 => (hex_sub (ψ₀ k + 1)).choose_spec.2
  have hsub_min : Tendsto (fun k ↦ g (T_seq (ψ₀ k))) atTop (𝓝 m) :=
    ((hT_min.trans hm_eq.symm) ▸ hT_seq_min).comp hψ₀_mono.tendsto_atTop
  obtain ⟨S', φ₁, hφ₁_mono, hS'_min, hR'_conj⟩ :=
    exists_minimiser_of_minimising_seq hμ_int hμ_zero y hε hC
      (fun k ↦ T_seq (ψ₀ k)) hsub_min
  let R' : ℕ → cumulantL μ := fun N ↦
    ((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), T_seq (ψ₀ (φ₁ k))
  have hS'_le_T : ∀ᵐ x ∂μ, (S' : X → ℝ) x ≤ (T : X → ℝ) x :=
    hT_max S' (hS'_min.trans hm_eq)
  have hR'_T_conj_le : ∀ N : ℕ,
      (cumulantAsymmNorm μ).conj (R' N - T) ≤ (cumulantAsymmNorm μ).conj (R' N - S') := by
    intro N
    rw [cumulantAsymmNorm_conj_apply, cumulantAsymmNorm_conj_apply]
    refine integral_mono_ae ((Integrable.pos_part (R' N - T).2.2))
      ((Integrable.pos_part (R' N - S').2.2)) ?_
    filter_upwards [hS'_le_T, AEEqFun.coeFn_sub (R' N).1 T.1,
      AEEqFun.coeFn_sub (R' N).1 S'.1] with x hxST hRT hRS
    simp only [Submodule.coe_sub, hRT, hRS, Pi.sub_apply]
    exact max_le_max_right 0 (by linarith)
  have hR'_T_conj_tend :
      Tendsto (fun N : ℕ ↦ (cumulantAsymmNorm μ).conj (R' N - T)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR'_conj
      (fun N ↦ (cumulantAsymmNorm μ).conj.nonneg _) hR'_T_conj_le
  have hφ_ge_eta : ∀ N : ℕ, η ≤ φ (R' N - T) := by
    intro N
    have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
    have hN1 : (N + 1 : ℝ) ≠ 0 := hN1_pos.ne'
    have hR'_sub : R' N - T =
        ((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), (T_seq (ψ₀ (φ₁ k)) - T) := by
      dsimp [R']
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℝ (N + 1) T, smul_sub, smul_smul]
      push_cast; rw [inv_mul_cancel₀ hN1, one_smul]
    rw [hR'_sub, φ.map_smul]
    change η ≤ ((N + 1 : ℝ)⁻¹) *
      φ.toLinearMap (∑ k ∈ Finset.range (N + 1), (T_seq (ψ₀ (φ₁ k)) - T))
    rw [map_sum]
    calc η = ((N + 1 : ℝ)⁻¹) * ∑ _k ∈ Finset.range (N + 1), η := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp
      _ ≤ ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1), φ (T_seq (ψ₀ (φ₁ k)) - T) := by
          gcongr with k _; exact hψ₀_ge (φ₁ k)
  obtain ⟨Cφ, hCφ_nn, hCφ⟩ := φ.bounded
  have hφ_tend_le : ∀ᶠ N in atTop, φ (R' N - T) < η := by
    refine (hR'_T_conj_tend.eventually
        (Iio_mem_nhds (div_pos hη_pos (by linarith : 0 < Cφ + 1)))).mono fun N hN ↦ ?_
    calc φ (R' N - T)
        ≤ Cφ * (cumulantAsymmNorm μ).conj (R' N - T) := hCφ (R' N - T)
      _ ≤ (Cφ + 1) * (cumulantAsymmNorm μ).conj (R' N - T) :=
          mul_le_mul_of_nonneg_right (by linarith) ((cumulantAsymmNorm μ).conj.nonneg _)
      _ < (Cφ + 1) * (η / (Cφ + 1)) := mul_lt_mul_of_pos_left hN (by linarith)
      _ = η := mul_div_cancel₀ η (by linarith)
  obtain ⟨N, hN⟩ := hφ_tend_le.exists
  linarith [hφ_ge_eta N]

/-- **Concluding Corollary of Section 5, Example 2** (`document.tex:1114`): under the
coercivity hypothesis of `cumulantW_example_attainment_and_weak_tendsto`, $W_\mu^*$ is right
Gâteaux differentiable at $y$ with derivative $z \mapsto z(T)$, where $T \in \mathcal{L}(\mu)$
is the maximal minimiser of $W_\mu - y$. -/
theorem fenchelConj_cumulantW_hasRightGateauxDerivAt {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0)
    (y : AsymmetricNorm.DualCone (cumulantAsymmNorm μ).conj)
    {ε : ℝ} (hε : 0 < ε) {C : ℝ}
    (hC : ∀ z : AsymmetricNorm.DualCone (cumulantAsymmNorm μ).conj,
      ‖AsymmetricNorm.DualCone.toStrongDual (cumulantAsymmNorm μ).conj z‖ < ε →
        fenchelConj (cumulantAsymmNorm μ) (cumulantW μ) (y + z) ≤ (C : EReal)) :
    ∃ T : cumulantL μ,
      HasRightGateauxDerivAt (cumulantAsymmNorm μ).conj.dualConeNorm
        (fenchelConj (cumulantAsymmNorm μ) (cumulantW μ)) y
        (fun z : AsymmetricNorm.DualCone (cumulantAsymmNorm μ).conj ↦ z T) := by
  obtain ⟨T, hcond2⟩ := cumulantW_example_attainment_and_weak_tendsto hμ_int hμ_zero y hε hC
  exact ⟨T, (gateauxCondI_iff.mp (gateauxCase_two_imp_one (cumulantAsymmNorm μ)
    (isProperFunc_cumulantW hμ_int hμ_zero) (isConvexFunc_cumulantW μ) T y hcond2)).2.1⟩

private def rademacherMeasure : Measure ℝ :=
  ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) + ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ))

private instance isProbabilityMeasure_rademacher : IsProbabilityMeasure rademacherMeasure := by
  refine ⟨?_⟩
  simp only [rademacherMeasure, add_apply, smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  exact ENNReal.inv_two_add_inv_two

private lemma integrable_rademacher (f : ℝ → ℝ) : Integrable f rademacherMeasure :=
  ((integrable_dirac (eNorm_lt_top : ‖f (-1)‖ₑ < ∞)).smul_measure (by simp)).add_measure
    ((integrable_dirac (eNorm_lt_top : ‖f 1‖ₑ < ∞)).smul_measure (by simp))

private lemma integral_rademacher (f : ℝ → ℝ) :
    ∫ x, f x ∂rademacherMeasure = (1 / 2 : ℝ) * f (-1) + (1 / 2 : ℝ) * f 1 := by
  have h1 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (eNorm_lt_top : ‖f (-1)‖ₑ < ∞)).smul_measure (by simp)
  have h2 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (eNorm_lt_top : ‖f 1‖ₑ < ∞)).smul_measure (by simp)
  rw [rademacherMeasure, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp [smul_eq_mul]

private lemma ae_rademacher_eval {p : ℝ → Prop} (hp : ∀ᵐ x ∂rademacherMeasure, p x) :
    p (-1) ∧ p 1 := by
  have hnull : rademacherMeasure {x | ¬ p x} = 0 := ae_iff.mp hp
  constructor
  · by_contra hnot
    have hle : rademacherMeasure {(-1 : ℝ)} ≤ rademacherMeasure {x | ¬ p x} :=
      measure_mono (Set.singleton_subset_iff.mpr hnot)
    have hpos : rademacherMeasure {(-1 : ℝ)} ≠ 0 := by
      simp [rademacherMeasure]
    exact hpos (le_antisymm (hle.trans_eq hnull) bot_le)
  · by_contra hnot
    have hle : rademacherMeasure {(1 : ℝ)} ≤ rademacherMeasure {x | ¬ p x} :=
      measure_mono (Set.singleton_subset_iff.mpr hnot)
    have hpos : rademacherMeasure {(1 : ℝ)} ≠ 0 := by
      simp [rademacherMeasure]
    exact hpos (le_antisymm (hle.trans_eq hnull) bot_le)

private lemma cumulantM_rademacher_neg_one_eq (T : cumulantL rademacherMeasure) :
    (T : ℝ → ℝ) (-1) = -(T : ℝ → ℝ) 1 := by
  have hmem : KyFanInMeasure.ofAEEqFun T.1 ∈ cumulantMSet rademacherMeasure := T.2.1
  rw [cumulantMSet_def, mem_closure_iff_seq_limit] at hmem
  obtain ⟨u, hu_mem, hu_tend⟩ := hmem
  choose fₙ hfₙ_K hfₙ_eq using hu_mem
  have hu' : Tendsto (fun n ↦ KyFanInMeasure.ofAEEqFun (fₙ n)) atTop
      (𝓝 (KyFanInMeasure.ofAEEqFun T.1)) := by
    simpa only [hfₙ_eq] using hu_tend
  have hinm : TendstoInMeasure rademacherMeasure (fun n x ↦ (fₙ n : ℝ → ℝ) x) atTop
      (T : ℝ → ℝ) := by
    simpa only [KyFanInMeasure.coeFn_ofAEEqFun] using
      KyFanInMeasure.tendsto_kyFanInMeasure_iff_tendstoInMeasure.mp hu'
  obtain ⟨ns, _, hae⟩ := hinm.exists_seq_tendsto_ae
  choose φₙ hφₙ using fun k ↦ hfₙ_K (ns k)
  have hall : ∀ᵐ x ∂rademacherMeasure,
      (∀ k : ℕ, (fₙ (ns k) : ℝ → ℝ) x = φₙ k x) ∧
      Tendsto (fun k : ℕ ↦ (fₙ (ns k) : ℝ → ℝ) x) atTop (𝓝 ((T : ℝ → ℝ) x)) :=
    (ae_all_iff.mpr fun k ↦
      hφₙ k ▸ AEEqFun.coeFn_mk (φₙ k)
        (φₙ k).continuous.measurable.aestronglyMeasurable).and hae
  obtain ⟨⟨hneg_eq, hneg_t⟩, ⟨hpos_eq, hpos_t⟩⟩ := ae_rademacher_eval hall
  have hneg_φ : Tendsto (fun k : ℕ ↦ φₙ k (-1)) atTop (𝓝 ((T : ℝ → ℝ) (-1))) :=
    hneg_t.congr hneg_eq
  have hpos_φ : Tendsto (fun k : ℕ ↦ φₙ k 1) atTop (𝓝 ((T : ℝ → ℝ) 1)) :=
    hpos_t.congr hpos_eq
  have hneg_φ' : Tendsto (fun k : ℕ ↦ φₙ k (-1)) atTop (𝓝 (-(T : ℝ → ℝ) 1)) := by
    simpa only [map_neg] using hpos_φ.neg
  exact tendsto_nhds_unique hneg_φ hneg_φ'

/-- **Joint-hypothesis non-vacuity witness for Example 2**: on $X = \mathbb{R}$ equipped with
the symmetric Rademacher probability measure $\mu = \frac{1}{2}(\delta_{-1} + \delta_1)$, all
hypotheses of `cumulantW_example_attainment_and_weak_tendsto` and
`fenchelConj_cumulantW_hasRightGateauxDerivAt` hold simultaneously at $y = 0$ with
$\varepsilon = 1$ and $C = \ln 2$, yielding an attaining minimizer $T \in \mathcal{L}(\mu)$
satisfying `GateauxCondII` and right Gâteaux differentiability of $W_\mu^*$ at $0$. -/
theorem cumulantW_example_nonvacuity :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : LocallyConvexSpace ℝ X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ),
      (∀ φ : StrongDual ℝ X, Integrable φ μ) ∧
      (∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0) ∧
      ∃ (y : AsymmetricNorm.DualCone (cumulantAsymmNorm μ).conj) (ε C : ℝ),
        0 < ε ∧
        (∀ z : AsymmetricNorm.DualCone (cumulantAsymmNorm μ).conj,
          ‖AsymmetricNorm.DualCone.toStrongDual (cumulantAsymmNorm μ).conj z‖ < ε →
            fenchelConj (cumulantAsymmNorm μ) (cumulantW μ) (y + z) ≤ (C : EReal)) ∧
        ∃ T : cumulantL μ,
          GateauxCondII (cumulantAsymmNorm μ) (cumulantW μ) T y ∧
          HasRightGateauxDerivAt (cumulantAsymmNorm μ).conj.dualConeNorm
            (fenchelConj (cumulantAsymmNorm μ) (cumulantW μ)) y
            (fun z : AsymmetricNorm.DualCone (cumulantAsymmNorm μ).conj ↦ z T) := by
  have hμ_int : ∀ φ : StrongDual ℝ ℝ, Integrable φ rademacherMeasure :=
    fun φ ↦ integrable_rademacher φ
  have hμ_zero : ∀ φ : StrongDual ℝ ℝ, ∫ x, φ x ∂rademacherMeasure = 0 := fun φ ↦ by
    rw [integral_rademacher, map_neg]; ring
  have hC : ∀ z : AsymmetricNorm.DualCone (cumulantAsymmNorm rademacherMeasure).conj,
      ‖AsymmetricNorm.DualCone.toStrongDual
        (cumulantAsymmNorm rademacherMeasure).conj z‖ < 1 →
      fenchelConj (cumulantAsymmNorm rademacherMeasure) (cumulantW rademacherMeasure)
        (0 + z) ≤ (Real.log 2 : EReal) := by
    intro z hz
    rw [zero_add, fenchelConj_apply]
    refine iSup_le fun T ↦ ?_
    by_cases htop : cumulantW rademacherMeasure T = ⊤
    · simp [htop]
    · have hT_lt : cumulantW rademacherMeasure T < ⊤ := lt_top_iff_ne_top.mpr htop
      obtain ⟨hW_eq, _⟩ := cumulantW_eq_expCumulant_of_lt_top hμ_int hμ_zero hT_lt
      have hexp_int :
          Integrable (fun x ↦ Real.exp ((T : ℝ → ℝ) x)) rademacherMeasure :=
        expCumulant_lt_top_iff.mp (hW_eq ▸ hT_lt)
      set a : ℝ := (T : ℝ → ℝ) 1
      have hneg : (T : ℝ → ℝ) (-1) = -a := cumulantM_rademacher_neg_one_eq T
      have hsymm : (cumulantAsymmNorm rademacherMeasure).symmNorm T = (1 / 2 : ℝ) * |a| := by
        have hp1 : cumulantAsymmNorm rademacherMeasure T = (1 / 2 : ℝ) * |a| := by
          rw [cumulantAsymmNorm_apply, integral_rademacher, hneg, neg_neg]
          rcases le_total 0 a with ha | ha
          · rw [abs_of_nonneg ha, max_eq_left ha, max_eq_right (neg_nonpos.mpr ha)]
            ring
          · rw [abs_of_nonpos ha, max_eq_right ha, max_eq_left (neg_nonneg.mpr ha)]
            ring
        have hp2 : (cumulantAsymmNorm rademacherMeasure).conj T = (1 / 2 : ℝ) * |a| := by
          rw [cumulantAsymmNorm_conj_apply, integral_rademacher, hneg]
          rcases le_total 0 a with ha | ha
          · rw [abs_of_nonneg ha, max_eq_right (neg_nonpos.mpr ha), max_eq_left ha]
            ring
          · rw [abs_of_nonpos ha, max_eq_left (neg_nonneg.mpr ha), max_eq_right ha]
            ring
        rw [AsymmetricNorm.symmNorm_apply, ← AsymmetricNorm.conj_apply, hp1, hp2, max_self]
      have hzT : z T ≤ |a| := by
        have h1 : |AsymmetricNorm.DualCone.toStrongDual
            (cumulantAsymmNorm rademacherMeasure).conj z T| ≤
            ‖AsymmetricNorm.DualCone.toStrongDual
              (cumulantAsymmNorm rademacherMeasure).conj z‖ *
              (cumulantAsymmNorm rademacherMeasure).conj.symmNorm T := by
          let _ : NormedAddCommGroup (cumulantL rademacherMeasure) :=
            (cumulantAsymmNorm rademacherMeasure).conj.toNormedAddCommGroup
          let _ : NormedSpace ℝ (cumulantL rademacherMeasure) :=
            (cumulantAsymmNorm rademacherMeasure).conj.toNormedSpace
          exact ContinuousLinearMap.le_opNorm
            (AsymmetricNorm.DualCone.toStrongDual
              (cumulantAsymmNorm rademacherMeasure).conj z) T
        rw [AsymmetricNorm.DualCone.toStrongDual_apply,
          (cumulantAsymmNorm rademacherMeasure).symmNorm_conj T, hsymm] at h1
        have h2 : z T ≤ ‖AsymmetricNorm.DualCone.toStrongDual
            (cumulantAsymmNorm rademacherMeasure).conj z‖ * ((1 / 2 : ℝ) * |a|) :=
          (le_abs_self _).trans h1
        nlinarith [abs_nonneg a]
      have hexp_ge : Real.exp |a| / 2 ≤
          ∫ x, Real.exp ((T : ℝ → ℝ) x) ∂rademacherMeasure := by
        rw [integral_rademacher, hneg]
        rcases le_total 0 a with ha | ha
        · rw [abs_of_nonneg ha]
          linarith [Real.exp_pos (-a)]
        · rw [abs_of_nonpos ha]
          linarith [Real.exp_pos a]
      have hW_ge :
          |a| - Real.log 2 ≤ Real.log (∫ x, Real.exp ((T : ℝ → ℝ) x) ∂rademacherMeasure) := by
        have hlog_le : Real.log (Real.exp |a| / 2) ≤
            Real.log (∫ x, Real.exp ((T : ℝ → ℝ) x) ∂rademacherMeasure) :=
          Real.log_le_log (by positivity) hexp_ge
        rwa [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at hlog_le
      rw [hW_eq, expCumulant_eq_of_integrable hexp_int, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  obtain ⟨T, hcond2⟩ := cumulantW_example_attainment_and_weak_tendsto
    hμ_int hμ_zero (0 : AsymmetricNorm.DualCone (cumulantAsymmNorm rademacherMeasure).conj)
    zero_lt_one hC
  have hderiv : HasRightGateauxDerivAt (cumulantAsymmNorm rademacherMeasure).conj.dualConeNorm
      (fenchelConj (cumulantAsymmNorm rademacherMeasure) (cumulantW rademacherMeasure)) 0
      (fun z ↦ z T) :=
    (gateauxCondI_iff.mp (gateauxCase_two_imp_one (cumulantAsymmNorm rademacherMeasure)
      (isProperFunc_cumulantW hμ_int hμ_zero) (isConvexFunc_cumulantW rademacherMeasure) T 0
      hcond2)).2.1
  exact ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    rademacherMeasure, isProbabilityMeasure_rademacher, hμ_int, hμ_zero, 0, 1, Real.log 2,
    zero_lt_one, hC, T, hcond2, hderiv⟩

end MainExampleTheorem

end Papers.arxiv_2504_00675
