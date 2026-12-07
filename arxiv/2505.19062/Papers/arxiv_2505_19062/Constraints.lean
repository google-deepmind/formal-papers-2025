module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Langer, Richard Löscher, Olaf
   Steinbach, Huidong Yang, "State-based nested iteration solution of optimal control problems
   with PDE constraints", arXiv:2505.19062v1, https://arxiv.org/abs/2505.19062. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2505_19062.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# State-Constrained Variational Inequalities, Error Estimates, and Complementarity

This module formalizes Section 2.5 and the discrete complementarity reformulation of Section 3.7
in Langer, Löscher, Steinbach, and Yang (`arXiv:2505.19062`):

* Existence, uniqueness, and minimization equivalence for symmetric coercive variational
  inequalities on nonempty closed convex sets in real Hilbert spaces via Lax–Milgram and the
  Hilbert projection theorem (`exists_norm_eq_iInf_of_complete_convex`,
  `norm_eq_iInf_iff_real_inner_le_zero`), specialized to Eq. (2.34) and
  Eq. (2.35).
* Regularization error estimates for constrained problems (`Lemma regularization error state
  constraint`), plus a concrete Hilbert-space counterexample to the printed `S`-norm typo
  `‖y_ρ - ȳ‖_S ≤ ‖ȳ‖_D`.
* Falk's a priori Galerkin error estimate for constrained variational inequalities.
* Discrete box-VI, nodal complementarity, and primal-dual active-set equivalences from
  Section 3.7, plus a concrete counterexample to the printed `+ max` sign typo in `F_2`.

## Main declarations

* `Papers.arxiv_2505_19062.existsUnique_variationalInequality`: symmetric coercive VI.
* `Papers.arxiv_2505_19062.isMinOn_reducedCost_iff_vi`,
  `Papers.arxiv_2505_19062.vi_iff_sub_le_zero`,
  `Papers.arxiv_2505_19062.existsUnique_viSolution`, `Papers.arxiv_2505_19062.viSolution`,
  `Papers.arxiv_2505_19062.existsUnique_discreteViSolution`,
  `Papers.arxiv_2505_19062.discreteViSolution`: continuous and discrete state-constrained VIs.
* `Papers.arxiv_2505_19062.lemma_constrained_reg_error_HY`,
  `Papers.arxiv_2505_19062.lemma_constrained_reg_error_K`,
  `Papers.arxiv_2505_19062.lemma_constrained_reg_error_K_energyS`,
  `Papers.arxiv_2505_19062.lemma_constrained_reg_error_regular`,
  `Papers.arxiv_2505_19062.lemma_constrained_normS_counterexample`: Lemma 5 and counterexample.
* `Papers.arxiv_2505_19062.falk_error_estimate_pointwise`,
  `Papers.arxiv_2505_19062.lemma_falk_error_estimate`: Lemma 6 (Falk's a priori error bound).
* `Papers.arxiv_2505_19062.nodalComplementarity`,
  `Papers.arxiv_2505_19062.nodalComplementarity_iff_pdas`,
  `Papers.arxiv_2505_19062.discreteBoxVi_iff_nodalComplementarity`,
  `Papers.arxiv_2505_19062.discreteBoxVi_iff_pdas`,
  `Papers.arxiv_2505_19062.discreteStateVi_iff_nonlinearSystem`,
  `Papers.arxiv_2505_19062.printed_F2_sign_counterexample`: Section 3.7 complementarity.

## Source correspondence

* `LLSY2024MCRF.tex` (`arXiv:2505.19062`), Section 2.5
  (Eq. (2.34) L1968–1973,
  Lemma 5 L1978–2073, Eq. (2.35)
  L2088–2099, Lemma 6 L2103–2208) and Section 3.7
  (Eq. (3.23) L3163–3204).

## Formalization Notes

1. Line 1988 (Lemma 5) prints `‖y_ρ - ȳ‖_S ≤ ‖ȳ‖_D`, whereas line 2039 proves
   `‖y_ρ - ȳ‖_D ≤ ‖ȳ‖_D` (yielding `c₁^D ‖y_ρ - ȳ‖_S ≤ ‖ȳ‖_D` under `c₁^D ‖y‖_S ≤ ‖y‖_D`).
   `lemma_constrained_normS_counterexample` refutes the printed L1988 inequality.
2. Lines 3197–3201 print `F_2` with `+ max {0, λ + c (g_- - y)}` instead of
   `- max {0, λ + c (g_- - y)}` (from line 3183). `printed_F2_sign_counterexample` refutes
   the printed `F_2 = 0` residual at an active lower bound.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2505_19062

section AbstractVariationalInequality

/-- Private type synonym carrying the energy inner product of a symmetric coercive form `B`. -/
private def BilinSpace (V : Type*) : Type _ := V

/-- Existence and uniqueness for a symmetric coercive variational inequality of the first kind on
a nonempty closed convex subset `K` of a real Hilbert space `V`: there is a unique `u ∈ K`
satisfying `ℓ (v - u) ≤ B u (v - u)` for all `v ∈ K`. -/
theorem existsUnique_variationalInequality
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B) (hBsym : ∀ u v : V, B u v = B v u)
    (ℓ : StrongDual ℝ V) {K : Set V}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKcvx : Convex ℝ K) :
    ∃! u : V, u ∈ K ∧ ∀ v ∈ K, ℓ (v - u) ≤ B u (v - u) := by
  have ⟨α, hα, hcoer⟩ := hB
  have huniq : ∀ u₁ u₂ : V,
      (u₁ ∈ K ∧ ∀ v ∈ K, ℓ (v - u₁) ≤ B u₁ (v - u₁)) →
      (u₂ ∈ K ∧ ∀ v ∈ K, ℓ (v - u₂) ≤ B u₂ (v - u₂)) → u₁ = u₂ := by
    intro u₁ u₂ ⟨hu₁K, hvi₁⟩ ⟨hu₂K, hvi₂⟩
    have h1 := hvi₁ u₂ hu₂K
    have h2 := hvi₂ u₁ hu₁K
    have hneg : u₁ - u₂ = -(u₂ - u₁) := by abel
    have hBsub : B (u₁ - u₂) (u₁ - u₂) ≤ 0 := by
      have hℓ : ℓ (u₁ - u₂) = -ℓ (u₂ - u₁) := by rw [hneg, map_neg]
      have hBu₁ : B u₁ (u₁ - u₂) = -B u₁ (u₂ - u₁) := by rw [hneg, map_neg]
      have hsub : B (u₁ - u₂) (u₁ - u₂) = B u₁ (u₁ - u₂) - B u₂ (u₁ - u₂) := by
        rw [map_sub B, sub_apply]
      linarith
    have hle : α * ‖u₁ - u₂‖ ^ 2 ≤ 0 := by
      have := (hcoer (u₁ - u₂)).trans hBsub
      linarith [show α * ‖u₁ - u₂‖ * ‖u₁ - u₂‖ = α * ‖u₁ - u₂‖ ^ 2 by ring]
    have hsq0 : ‖u₁ - u₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hα
    have hn0 : ‖u₁ - u₂‖ = 0 := by nlinarith [sq_nonneg ‖u₁ - u₂‖, norm_nonneg (u₁ - u₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
  let toV : BilinSpace V → V := id
  let ofV : V → BilinSpace V := id
  let _ : AddCommGroup (BilinSpace V) := inferInstanceAs (AddCommGroup V)
  let _ : Module ℝ (BilinSpace V) := inferInstanceAs (Module ℝ V)
  let _ : NormedAddCommGroup (BilinSpace V) :=
    AddGroupNorm.toNormedAddCommGroup
      { toFun := fun x ↦ energyNorm B (toV x)
        map_zero' := energyNorm_zero B
        add_le' := fun x y ↦ energyNorm_add_le hBsym hB.apply_self_nonneg (toV x) (toV y)
        neg' := fun x ↦ energyNorm_neg B (toV x)
        eq_zero_of_map_eq_zero' := fun _ hx ↦ (energyNorm_eq_zero_iff hB).mp hx }
  let _ : InnerProductSpace ℝ (BilinSpace V) :=
    { inner := fun x y ↦ B (toV x) (toV y)
      norm_smul_le := fun r x ↦ by
        change energyNorm B (r • toV x) ≤ ‖r‖ * energyNorm B (toV x)
        rw [energyNorm_smul, Real.norm_eq_abs]
      norm_sq_eq_re_inner := fun x ↦ by
        change energyNorm B (toV x) ^ 2 = B (toV x) (toV x)
        exact energyNorm_sq_of_isCoercive hB (toV x)
      conj_inner_symm := fun x y ↦ by simpa using hBsym (toV y) (toV x)
      add_left := fun x y z ↦ by change B (toV x + toV y) (toV z) = _; simp
      smul_left := fun x y r ↦ by change B (r • toV x) (toV y) = _; simp }
  have hcoer' : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v := fun v ↦ by simpa [sq, mul_assoc] using hcoer v
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hval_lip : ∀ x y : BilinSpace V, dist (toV x) (toV y) ≤ (Real.sqrt α)⁻¹ * dist x y :=
    fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, inv_mul_eq_div, le_div_iff₀' hsqrt_pos]
      exact sqrt_mul_norm_le_energyNorm hα.le hcoer' (toV x - toV y)
  have hmk_lip : ∀ u v : V, dist (ofV u) (ofV v) ≤ Real.sqrt ‖B‖ * dist u v := fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact energyNorm_le_sqrt_opNorm_mul_norm B (u - v)
  have hval_cont : Continuous toV := Metric.continuous_iff.mpr fun x ε hε ↦
    ⟨Real.sqrt α * ε, mul_pos hsqrt_pos hε, fun y hy ↦ by
      calc dist (toV y) (toV x) ≤ (Real.sqrt α)⁻¹ * dist y x := hval_lip y x
        _ < (Real.sqrt α)⁻¹ * (Real.sqrt α * ε) :=
          mul_lt_mul_of_pos_left hy (inv_pos.mpr hsqrt_pos)
        _ = ε := by field_simp [hsqrt_pos.ne']⟩
  have hmk_cont : Continuous ofV := Metric.continuous_iff.mpr fun u ε hε ↦ by
    have hpos : 0 < Real.sqrt ‖B‖ + 1 := by positivity
    refine ⟨ε / (Real.sqrt ‖B‖ + 1), div_pos hε hpos, fun v hv ↦ ?_⟩
    calc dist (ofV v) (ofV u) ≤ Real.sqrt ‖B‖ * dist v u := hmk_lip v u
      _ ≤ (Real.sqrt ‖B‖ + 1) * dist v u := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (Real.sqrt ‖B‖ + 1) * (ε / (Real.sqrt ‖B‖ + 1)) := mul_lt_mul_of_pos_left hv hpos
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  have _ : CompleteSpace (BilinSpace V) := Metric.complete_of_cauchySeq_tendsto fun s hs ↦ by
    have hsV : CauchySeq fun n ↦ toV (s n) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hs (Real.sqrt α * ε) (mul_pos hsqrt_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      calc dist (toV (s m)) (toV (s n)) ≤ (Real.sqrt α)⁻¹ * dist (s m) (s n) :=
            hval_lip (s m) (s n)
        _ < (Real.sqrt α)⁻¹ * (Real.sqrt α * ε) :=
          mul_lt_mul_of_pos_left (hN m hm n hn) (inv_pos.mpr hsqrt_pos)
        _ = ε := by field_simp [hsqrt_pos.ne']
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hsV
    exact ⟨ofV v, hmk_cont.continuousAt.tendsto.comp hv⟩
  let K' : Set (BilinSpace V) := toV ⁻¹' K
  have hK'ne : K'.Nonempty := by obtain ⟨x₀, hx₀⟩ := hKne; exact ⟨ofV x₀, hx₀⟩
  have hK'cl : IsClosed K' := hKcl.preimage hval_cont
  have hK'cvx : Convex ℝ K' := fun _ hx _ hy _ _ ha hb hab ↦ hKcvx hx hy ha hb hab
  let z : V := hB.solutionOfFunctional ℓ
  obtain ⟨u', hu'K', hu'min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hK'ne hK'cl.isComplete hK'cvx (ofV z)
  have hinner : ∀ w ∈ K', ⟪ofV z - u', w - u'⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hK'cvx hu'K').mp hu'min
  have hu'vi : ∀ v ∈ K, ℓ (v - toV u') ≤ B (toV u') (v - toV u') := fun v hv ↦ by
    have hstep : B (z - toV u') (v - toV u') ≤ 0 := hinner (ofV v) hv
    have hsub : B (z - toV u') (v - toV u') = B z (v - toV u') - B (toV u') (v - toV u') := by
      rw [map_sub B, sub_apply]
    have hz : B z (v - toV u') = ℓ (v - toV u') := hB.apply_solutionOfFunctional_eq ℓ (v - toV u')
    linarith
  exact ⟨toV u', ⟨hu'K', hu'vi⟩, fun u₂ hu₂ ↦ huniq u₂ (toV u') hu₂ ⟨hu'K', hu'vi⟩⟩

end AbstractVariationalInequality

section StateConstrainedVI

variable {H_Y Y : Type*}
  [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Minimization equivalence for the state-constrained reduced cost functional
Eq. (2.6) over a convex set `K ⊆ Y`: `y_ρ ∈ K` minimizes
`reducedCost` on `K` iff `y_ρ` satisfies Eq. (2.34). -/
theorem isMinOn_reducedCost_iff_vi (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hDsym : ∀ u v : Y, D u v = D v u) (hDpos : ∀ u : Y, 0 ≤ D u u)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (yBar : H_Y) {K : Set Y} (hKcvx : Convex ℝ K)
    {y_ρ : Y} (hy_ρ : y_ρ ∈ K) :
    IsMinOn (reducedCost ι_Y D ρ yBar) K y_ρ ↔
      ∀ y ∈ K, ⟪yBar, ι_Y (y - y_ρ)⟫_ℝ ≤ ⟪ι_Y y_ρ, ι_Y (y - y_ρ)⟫_ℝ + ρ * D y_ρ (y - y_ρ) := by
  constructor
  · intro hmin y hy
    set b := ⟪ι_Y y_ρ, ι_Y (y - y_ρ)⟫_ℝ + ρ * D y_ρ (y - y_ρ) - ⟪yBar, ι_Y (y - y_ρ)⟫_ℝ
    set a := ‖ι_Y (y - y_ρ)‖ ^ 2 + ρ * energyNorm D (y - y_ρ) ^ 2
    have ha : 0 ≤ a := by positivity
    have hineq : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ t * b + (1 / 2 : ℝ) * t ^ 2 * a := by
      intro t ht0 ht1
      have hmem : (1 - t) • y_ρ + t • y ∈ K := hKcvx hy_ρ hy (sub_nonneg.mpr ht1) ht0.le (by ring)
      have hdiff : (1 - t) • y_ρ + t • y - y_ρ = t • (y - y_ρ) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have hsub := sub_nonneg.mpr (hmin hmem)
      rw [reducedCost_sub_eq ι_Y hDsym hDpos ρ yBar y_ρ ((1 - t) • y_ρ + t • y), hdiff,
        map_smul, inner_smul_right, inner_smul_right, map_smul, smul_eq_mul,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, energyNorm_smul, mul_pow, sq_abs] at hsub
      linarith
    have hb_nonneg : 0 ≤ b := by
      by_contra hlt
      push Not at hlt
      set t := min (1 : ℝ) ((-b) / (a + 1))
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) (by linarith))
      have hdiv : 0 ≤ b + (1 / 2 : ℝ) * t * a := by
        have h0 := hineq t ht0 (min_le_left _ _)
        rw [show t * b + (1 / 2 : ℝ) * t ^ 2 * a = t * (b + (1 / 2 : ℝ) * t * a) by ring] at h0
        exact nonneg_of_mul_nonneg_right h0 ht0
      have hta : t * a ≤ -b := by
        calc t * a ≤ ((-b) / (a + 1)) * a := mul_le_mul_of_nonneg_right (min_le_right _ _) ha
          _ = (-b) * (a / (a + 1)) := by ring
          _ ≤ (-b) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by linarith)).mpr (by linarith)) (neg_nonneg.mpr hlt.le)
          _ = -b := mul_one _
      linarith
    linarith
  · intro hvi y hy
    change reducedCost ι_Y D ρ yBar y_ρ ≤ reducedCost ι_Y D ρ yBar y
    have hexp := reducedCost_sub_eq ι_Y hDsym hDpos ρ yBar y_ρ y
    have hv := hvi y hy
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * (‖ι_Y (y - y_ρ)‖ ^ 2 + ρ * energyNorm D (y - y_ρ) ^ 2) := by
      positivity
    linarith

/-- Equivalent rearranged form of the variational inequality (Eq. (2.34) /
Eq. (2.35)):
`⟪yBar - ι_Y y_ρ, ι_Y (y - y_ρ)⟫ - ρ * D y_ρ (y - y_ρ) ≤ 0` for all `y ∈ K`. -/
theorem vi_iff_sub_le_zero (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (ρ : ℝ) (yBar : H_Y) (K : Set Y) (y_ρ : Y) :
    (∀ y ∈ K, ⟪yBar, ι_Y (y - y_ρ)⟫_ℝ ≤ ⟪ι_Y y_ρ, ι_Y (y - y_ρ)⟫_ℝ + ρ * D y_ρ (y - y_ρ)) ↔
      ∀ y ∈ K, ⟪yBar - ι_Y y_ρ, ι_Y (y - y_ρ)⟫_ℝ - ρ * D y_ρ (y - y_ρ) ≤ 0 := by
  constructor <;> intro h y hy <;> have h1 := h y hy <;> rw [inner_sub_left] at * <;> linarith

section DiscreteVI

variable (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
  (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u) {ρ : ℝ} (hρ : 0 < ρ)
  (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] {K_h : Set Y}
  (hK_h_sub : K_h ⊆ (Y_h : Set Y)) (hK_h_ne : K_h.Nonempty)
  (hK_h_cl : IsClosed K_h) (hK_h_cvx : Convex ℝ K_h)

include hD hDsym hρ Y_h hK_h_sub hK_h_ne hK_h_cl hK_h_cvx

/-- Existence and uniqueness for the discrete Galerkin variational inequality
Eq. (2.35) on a nonempty closed convex subset `K_h` of a complete conforming
subspace `Y_h ≤ Y`. -/
theorem existsUnique_discreteViSolution (yBar : H_Y) :
    ∃! y_ρh : Y, y_ρh ∈ K_h ∧
      ∀ y_h ∈ K_h,
        ⟪yBar, ι_Y (y_h - y_ρh)⟫_ℝ ≤
          ⟪ι_Y y_ρh, ι_Y (y_h - y_ρh)⟫_ℝ + ρ * D y_ρh (y_h - y_ρh) := by
  let B_h := (regularizedBilin ι_Y D ρ).bilinearComp Y_h.subtypeL Y_h.subtypeL
  have hB_h : IsCoercive B_h := (isCoercive_regularizedBilin ι_Y hD hρ).restrictSubmodule Y_h
  have hB_h_sym : ∀ u v : Y_h, B_h u v = B_h v u := fun u v ↦ by
    simpa [B_h] using regularizedBilin_symm ι_Y hDsym ρ u.val v.val
  let ℓ_h := (ι_Y.gelfandDual yBar).comp Y_h.subtypeL
  let K_h' : Set Y_h := Subtype.val ⁻¹' K_h
  have hK_h'_ne : K_h'.Nonempty := by obtain ⟨y₀, hy₀⟩ := hK_h_ne; exact ⟨⟨y₀, hK_h_sub hy₀⟩, hy₀⟩
  have hK_h'_cl : IsClosed K_h' := hK_h_cl.preimage continuous_subtype_val
  have hK_h'_cvx : Convex ℝ K_h' := fun _ ha _ hb _ _ hs ht hst ↦ hK_h_cvx ha hb hs ht hst
  obtain ⟨u, ⟨huK', huvi⟩, hunique⟩ :=
    existsUnique_variationalInequality hB_h hB_h_sym ℓ_h hK_h'_ne hK_h'_cl hK_h'_cvx
  refine ⟨u.val, ⟨huK', fun y_h hy_h ↦ ?_⟩, fun y' ⟨hy'K, hy'vi⟩ ↦ ?_⟩
  · simpa [B_h, ℓ_h, regularizedBilin_apply] using huvi ⟨y_h, hK_h_sub hy_h⟩ hy_h
  · exact congrArg Subtype.val <| hunique ⟨y', hK_h_sub hy'K⟩ ⟨hy'K, fun v hv ↦ by
      simpa [B_h, ℓ_h, regularizedBilin_apply] using hy'vi v.val hv⟩

/-- The unique discrete Galerkin solution `y_{ρh} ∈ K_h` of Eq. (2.35). -/
def discreteViSolution (yBar : H_Y) : Y :=
  Classical.choose
    (existsUnique_discreteViSolution ι_Y hD hDsym hρ Y_h hK_h_sub hK_h_ne hK_h_cl hK_h_cvx yBar)

/-- Membership `discreteViSolution ∈ K_h`. -/
theorem discreteViSolution_mem (yBar : H_Y) :
    discreteViSolution ι_Y hD hDsym hρ Y_h hK_h_sub hK_h_ne hK_h_cl hK_h_cvx yBar ∈ K_h :=
  (Classical.choose_spec (existsUnique_discreteViSolution ι_Y hD hDsym hρ Y_h hK_h_sub hK_h_ne
    hK_h_cl hK_h_cvx yBar)).1.1

/-- Subspace membership `discreteViSolution ∈ Y_h`. -/
theorem discreteViSolution_mem_subspace (yBar : H_Y) :
    discreteViSolution ι_Y hD hDsym hρ Y_h hK_h_sub hK_h_ne hK_h_cl hK_h_cvx yBar ∈ Y_h :=
  hK_h_sub (discreteViSolution_mem ι_Y hD hDsym hρ Y_h hK_h_sub hK_h_ne hK_h_cl hK_h_cvx yBar)

/-- Variational inequality Eq. (2.35) satisfied by `discreteViSolution`. -/
theorem discreteViSolution_vi (yBar : H_Y) {y_h : Y} (hy_h : y_h ∈ K_h) :
    let y_ρh := discreteViSolution ι_Y hD hDsym hρ Y_h hK_h_sub hK_h_ne hK_h_cl hK_h_cvx yBar
    ⟪yBar, ι_Y (y_h - y_ρh)⟫_ℝ ≤ ⟪ι_Y y_ρh, ι_Y (y_h - y_ρh)⟫_ℝ + ρ * D y_ρh (y_h - y_ρh) :=
  (Classical.choose_spec (existsUnique_discreteViSolution ι_Y hD hDsym hρ Y_h hK_h_sub hK_h_ne
    hK_h_cl hK_h_cvx yBar)).1.2 y_h hy_h

/-- Uniqueness of the discrete variational inequality solution Eq. (2.35). -/
theorem eq_discreteViSolution {yBar : H_Y} {y_ρh : Y} (hy_ρh : y_ρh ∈ K_h)
    (hvi : ∀ y_h ∈ K_h,
      ⟪yBar, ι_Y (y_h - y_ρh)⟫_ℝ ≤ ⟪ι_Y y_ρh, ι_Y (y_h - y_ρh)⟫_ℝ + ρ * D y_ρh (y_h - y_ρh)) :
    y_ρh = discreteViSolution ι_Y hD hDsym hρ Y_h hK_h_sub hK_h_ne hK_h_cl hK_h_cvx yBar :=
  (Classical.choose_spec (existsUnique_discreteViSolution ι_Y hD hDsym hρ Y_h hK_h_sub hK_h_ne
    hK_h_cl hK_h_cvx yBar)).2 y_ρh ⟨hy_ρh, hvi⟩

/-- `discreteViSolution` minimizes `reducedCost` over `K_h`. -/
theorem discreteViSolution_isMinOn_reducedCost (yBar : H_Y) :
    IsMinOn (reducedCost ι_Y D ρ yBar) K_h
      (discreteViSolution ι_Y hD hDsym hρ Y_h hK_h_sub hK_h_ne hK_h_cl hK_h_cvx yBar) :=
  (isMinOn_reducedCost_iff_vi ι_Y hDsym hD.apply_self_nonneg hρ.le yBar hK_h_cvx
    (discreteViSolution_mem ι_Y hD hDsym hρ Y_h hK_h_sub hK_h_ne hK_h_cl hK_h_cvx yBar)).mpr
    (fun _ hy ↦
      discreteViSolution_vi ι_Y hD hDsym hρ Y_h hK_h_sub hK_h_ne hK_h_cl hK_h_cvx yBar hy)

end DiscreteVI

section ContinuousVI

variable [CompleteSpace Y] (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
  (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u) {ρ : ℝ} (hρ : 0 < ρ)
  {K : Set Y} (hKne : K.Nonempty) (hKcl : IsClosed K) (hKcvx : Convex ℝ K)

include hD hDsym hρ hKne hKcl hKcvx

/-- Existence and uniqueness for the continuous state-constrained variational inequality
Eq. (2.34) over a nonempty closed convex set `K ⊆ Y`. -/
theorem existsUnique_viSolution (yBar : H_Y) :
    ∃! y_ρ : Y, y_ρ ∈ K ∧
      ∀ y ∈ K, ⟪yBar, ι_Y (y - y_ρ)⟫_ℝ ≤ ⟪ι_Y y_ρ, ι_Y (y - y_ρ)⟫_ℝ + ρ * D y_ρ (y - y_ρ) := by
  have h := existsUnique_variationalInequality
    (isCoercive_regularizedBilin ι_Y hD hρ) (regularizedBilin_symm ι_Y hDsym ρ)
    (ι_Y.gelfandDual yBar) hKne hKcl hKcvx
  simpa only [regularizedBilin_apply, ContinuousLinearMap.gelfandDual_apply] using h

/-- The unique continuous solution `y_ρ ∈ K` of the constrained variational inequality
Eq. (2.34). -/
def viSolution (yBar : H_Y) : Y :=
  Classical.choose (existsUnique_viSolution ι_Y hD hDsym hρ hKne hKcl hKcvx yBar)

/-- Membership `viSolution ∈ K`. -/
theorem viSolution_mem (yBar : H_Y) :
    viSolution ι_Y hD hDsym hρ hKne hKcl hKcvx yBar ∈ K :=
  (Classical.choose_spec (existsUnique_viSolution ι_Y hD hDsym hρ hKne hKcl hKcvx yBar)).1.1

/-- Variational inequality Eq. (2.34) satisfied by `viSolution`. -/
theorem viSolution_vi (yBar : H_Y) {y : Y} (hy : y ∈ K) :
    let y_ρ := viSolution ι_Y hD hDsym hρ hKne hKcl hKcvx yBar
    ⟪yBar, ι_Y (y - y_ρ)⟫_ℝ ≤ ⟪ι_Y y_ρ, ι_Y (y - y_ρ)⟫_ℝ + ρ * D y_ρ (y - y_ρ) :=
  (Classical.choose_spec (existsUnique_viSolution ι_Y hD hDsym hρ hKne hKcl hKcvx yBar)).1.2 y hy

/-- Uniqueness of the continuous variational inequality solution Eq. (2.34). -/
theorem eq_viSolution {yBar : H_Y} {y_ρ : Y} (hy_ρ : y_ρ ∈ K)
    (hvi : ∀ y ∈ K, ⟪yBar, ι_Y (y - y_ρ)⟫_ℝ ≤ ⟪ι_Y y_ρ, ι_Y (y - y_ρ)⟫_ℝ + ρ * D y_ρ (y - y_ρ)) :
    y_ρ = viSolution ι_Y hD hDsym hρ hKne hKcl hKcvx yBar :=
  (Classical.choose_spec (existsUnique_viSolution ι_Y hD hDsym hρ hKne hKcl hKcvx yBar)).2
    y_ρ ⟨hy_ρ, hvi⟩

/-- `viSolution` minimizes `reducedCost` over `K`. -/
theorem viSolution_isMinOn_reducedCost (yBar : H_Y) :
    IsMinOn (reducedCost ι_Y D ρ yBar) K (viSolution ι_Y hD hDsym hρ hKne hKcl hKcvx yBar) :=
  (isMinOn_reducedCost_iff_vi ι_Y hDsym hD.apply_self_nonneg hρ.le yBar hKcvx
    (viSolution_mem ι_Y hD hDsym hρ hKne hKcl hKcvx yBar)).mpr
    (fun _ hy ↦ viSolution_vi ι_Y hD hDsym hρ hKne hKcl hKcvx yBar hy)

end ContinuousVI

end StateConstrainedVI

section ConstrainedRegularizationError

private lemma le_of_sq_le_mul {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (h : x ^ 2 ≤ a * x) :
    x ≤ a := by
  by_cases h0 : x = 0
  · rw [h0]; exact ha
  · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
    nlinarith

variable {H_Y Y : Type*}
  [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Constrained regularization error estimates for a general target `yBar ∈ H_Y` when `0 ∈ K`
(Part 1 of Lemma 5):
`‖ι_Y y_ρ - yBar‖ ≤ ‖yBar‖` and `‖y_ρ‖_D ≤ √(ρ⁻¹) * ‖yBar‖`. -/
theorem lemma_constrained_reg_error_HY (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hDpos : ∀ u : Y, 0 ≤ D u u) {ρ : ℝ} (hρ : 0 < ρ)
    {K : Set Y} (h0 : (0 : Y) ∈ K) {yBar : H_Y} {y_ρ : Y}
    (hvi : ∀ y ∈ K, ⟪yBar, ι_Y (y - y_ρ)⟫_ℝ ≤ ⟪ι_Y y_ρ, ι_Y (y - y_ρ)⟫_ℝ + ρ * D y_ρ (y - y_ρ)) :
    ‖ι_Y y_ρ - yBar‖ ≤ ‖yBar‖ ∧ energyNorm D y_ρ ≤ Real.sqrt ρ⁻¹ * ‖yBar‖ := by
  have htest := hvi 0 h0
  rw [zero_sub, map_neg, inner_neg_right, inner_neg_right, map_neg] at htest
  have hcore : ρ * energyNorm D y_ρ ^ 2 + ‖yBar - ι_Y y_ρ‖ ^ 2 ≤ ‖yBar - ι_Y y_ρ‖ * ‖yBar‖ := by
    rw [energyNorm_sq hDpos, ← real_inner_self_eq_norm_sq, inner_sub_right]
    have hcs : ⟪yBar - ι_Y y_ρ, yBar⟫_ℝ ≤ ‖yBar - ι_Y y_ρ‖ * ‖yBar‖ := real_inner_le_norm _ _
    have hsub : ⟪yBar - ι_Y y_ρ, ι_Y y_ρ⟫_ℝ = ⟪yBar, ι_Y y_ρ⟫_ℝ - ⟪ι_Y y_ρ, ι_Y y_ρ⟫_ℝ :=
      inner_sub_left _ _ _
    linarith
  rw [norm_sub_rev] at hcore
  have h1 : ‖ι_Y y_ρ - yBar‖ ≤ ‖yBar‖ := le_of_sq_le_mul (norm_nonneg _) (norm_nonneg _)
    (by nlinarith [sq_nonneg (energyNorm D y_ρ)])
  refine ⟨h1, ?_⟩
  have hDsq : energyNorm D y_ρ ^ 2 ≤ (Real.sqrt ρ⁻¹ * ‖yBar‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hρ.le)]
    have hmul : ρ * energyNorm D y_ρ ^ 2 ≤ ‖yBar‖ ^ 2 := by
      have hprod : ‖ι_Y y_ρ - yBar‖ * ‖yBar‖ ≤ ‖yBar‖ ^ 2 := by nlinarith [norm_nonneg yBar]
      nlinarith [sq_nonneg ‖ι_Y y_ρ - yBar‖]
    simpa [div_eq_inv_mul] using (le_div_iff₀' hρ).mpr hmul
  nlinarith [energyNorm_nonneg D y_ρ, mul_nonneg (Real.sqrt_nonneg ρ⁻¹) (norm_nonneg yBar)]

/-- Auxiliary variational inequality identity when the target `yBar = ι_Y yBar₀` belongs to `K`:
`‖ι_Y y_ρ - ι_Y yBar₀‖² + ρ * ‖y_ρ - yBar₀‖_D² ≤ ρ * D yBar₀ (yBar₀ - y_ρ)`. -/
private lemma constrained_target_energy_ineq (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hDpos : ∀ u : Y, 0 ≤ D u u) {ρ : ℝ} {K : Set Y} {yBar₀ y_ρ : Y}
    (hyBar : yBar₀ ∈ K)
    (hvi : ∀ y ∈ K,
      ⟪ι_Y yBar₀, ι_Y (y - y_ρ)⟫_ℝ ≤ ⟪ι_Y y_ρ, ι_Y (y - y_ρ)⟫_ℝ + ρ * D y_ρ (y - y_ρ)) :
    ‖ι_Y y_ρ - ι_Y yBar₀‖ ^ 2 + ρ * energyNorm D (y_ρ - yBar₀) ^ 2 ≤
      ρ * D yBar₀ (yBar₀ - y_ρ) := by
  have htest := hvi yBar₀ hyBar
  have hnorm : ‖ι_Y y_ρ - ι_Y yBar₀‖ ^ 2 = ⟪ι_Y yBar₀ - ι_Y y_ρ, ι_Y (yBar₀ - y_ρ)⟫_ℝ := by
    rw [norm_sub_rev, ← real_inner_self_eq_norm_sq, map_sub]
  have hmul : ρ * D y_ρ (yBar₀ - y_ρ) + ρ * D (yBar₀ - y_ρ) (yBar₀ - y_ρ) =
      ρ * D yBar₀ (yBar₀ - y_ρ) := by
    rw [← mul_add, ← add_apply, ← map_add, add_sub_cancel]
  have hDsq : energyNorm D (y_ρ - yBar₀) ^ 2 = D (yBar₀ - y_ρ) (yBar₀ - y_ρ) := by
    rw [energyNorm_sub_comm, energyNorm_sq hDpos]
  rw [hnorm, inner_sub_left, hDsq]; linarith

/-- Constrained regularization error estimates for a feasible target `yBar₀ ∈ K`
(Part 2 of Lemma 5, with the proof's corrected
`D`-norm bound `‖y_ρ - yBar₀‖_D ≤ ‖yBar₀‖_D`):
`‖y_ρ - yBar₀‖_D ≤ ‖yBar₀‖_D`, `‖ι_Y y_ρ - ι_Y yBar₀‖ ≤ √ρ * ‖yBar₀‖_D`, and
`‖y_ρ‖_D ≤ ‖yBar₀‖_D`. -/
theorem lemma_constrained_reg_error_K (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hDsym : ∀ u v : Y, D u v = D v u) (hDpos : ∀ u : Y, 0 ≤ D u u)
    {ρ : ℝ} (hρ : 0 < ρ) {K : Set Y} {yBar₀ y_ρ : Y} (hyBar : yBar₀ ∈ K)
    (hvi : ∀ y ∈ K,
      ⟪ι_Y yBar₀, ι_Y (y - y_ρ)⟫_ℝ ≤ ⟪ι_Y y_ρ, ι_Y (y - y_ρ)⟫_ℝ + ρ * D y_ρ (y - y_ρ)) :
    energyNorm D (y_ρ - yBar₀) ≤ energyNorm D yBar₀ ∧
      ‖ι_Y y_ρ - ι_Y yBar₀‖ ≤ Real.sqrt ρ * energyNorm D yBar₀ ∧
      energyNorm D y_ρ ≤ energyNorm D yBar₀ := by
  have hineq := constrained_target_energy_ineq ι_Y hDpos hyBar hvi
  have hcs1 : D yBar₀ (yBar₀ - y_ρ) ≤ energyNorm D yBar₀ * energyNorm D (y_ρ - yBar₀) := by
    rw [← energyNorm_sub_comm D yBar₀ y_ρ]
    exact apply_le_energyNorm_mul hDsym hDpos yBar₀ (yBar₀ - y_ρ)
  have hcomb : ‖ι_Y y_ρ - ι_Y yBar₀‖ ^ 2 + ρ * energyNorm D (y_ρ - yBar₀) ^ 2 ≤
      ρ * (energyNorm D yBar₀ * energyNorm D (y_ρ - yBar₀)) :=
    hineq.trans (mul_le_mul_of_nonneg_left hcs1 hρ.le)
  have hDdiff : energyNorm D (y_ρ - yBar₀) ≤ energyNorm D yBar₀ :=
    le_of_sq_le_mul (energyNorm_nonneg D _) (energyNorm_nonneg D _)
      (le_of_mul_le_mul_left (by nlinarith [sq_nonneg ‖ι_Y y_ρ - ι_Y yBar₀‖]) hρ)
  have hHY : ‖ι_Y y_ρ - ι_Y yBar₀‖ ≤ Real.sqrt ρ * energyNorm D yBar₀ := by
    have hsq : ‖ι_Y y_ρ - ι_Y yBar₀‖ ^ 2 ≤ (Real.sqrt ρ * energyNorm D yBar₀) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hρ.le]
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hDdiff (energyNorm_nonneg D yBar₀)) hρ.le
      nlinarith [sq_nonneg (energyNorm D (y_ρ - yBar₀))]
    nlinarith [norm_nonneg (ι_Y y_ρ - ι_Y yBar₀),
      mul_nonneg (Real.sqrt_nonneg ρ) (energyNorm_nonneg D yBar₀)]
  have hDy : energyNorm D y_ρ ≤ energyNorm D yBar₀ := by
    have htest := hvi yBar₀ hyBar
    have hnorm : ‖ι_Y y_ρ - ι_Y yBar₀‖ ^ 2 = ⟪ι_Y yBar₀ - ι_Y y_ρ, ι_Y (yBar₀ - y_ρ)⟫_ℝ := by
      rw [norm_sub_rev, ← real_inner_self_eq_norm_sq, map_sub]
    have hmul_lin : ρ * D y_ρ (yBar₀ - y_ρ) + ρ * D y_ρ y_ρ = ρ * D y_ρ yBar₀ := by
      rw [← mul_add, map_sub]; ring
    have hstep : ‖ι_Y y_ρ - ι_Y yBar₀‖ ^ 2 + ρ * energyNorm D y_ρ ^ 2 ≤ ρ * D y_ρ yBar₀ := by
      rw [hnorm, inner_sub_left, energyNorm_sq hDpos]; linarith
    have hcs2 := apply_le_energyNorm_mul hDsym hDpos y_ρ yBar₀
    have hmul : ρ * energyNorm D y_ρ ^ 2 ≤ ρ * (energyNorm D yBar₀ * energyNorm D y_ρ) := by
      have := hstep.trans (mul_le_mul_of_nonneg_left hcs2 hρ.le)
      nlinarith [sq_nonneg ‖ι_Y y_ρ - ι_Y yBar₀‖]
    exact le_of_sq_le_mul (energyNorm_nonneg D _) (energyNorm_nonneg D _)
      (le_of_mul_le_mul_left hmul hρ)
  exact ⟨hDdiff, hHY, hDy⟩

/-- Valid `S`-norm corollary of `lemma_constrained_reg_error_K` under the norm equivalence
`c₁^D * ‖y‖_S ≤ ‖y‖_D`: `c₁^D * ‖y_ρ - yBar₀‖_S ≤ ‖yBar₀‖_D`. -/
theorem lemma_constrained_reg_error_K_energyS (ι_Y : Y →L[ℝ] H_Y)
    {S D : Y →L[ℝ] StrongDual ℝ Y} {c₁D : ℝ}
    (hDsym : ∀ u v : Y, D u v = D v u) (hDpos : ∀ u : Y, 0 ≤ D u u)
    (hequiv : ∀ y : Y, c₁D * energyNorm S y ≤ energyNorm D y)
    {ρ : ℝ} (hρ : 0 < ρ) {K : Set Y} {yBar₀ y_ρ : Y} (hyBar : yBar₀ ∈ K)
    (hvi : ∀ y ∈ K,
      ⟪ι_Y yBar₀, ι_Y (y - y_ρ)⟫_ℝ ≤ ⟪ι_Y y_ρ, ι_Y (y - y_ρ)⟫_ℝ + ρ * D y_ρ (y - y_ρ)) :
    c₁D * energyNorm S (y_ρ - yBar₀) ≤ energyNorm D yBar₀ :=
  (hequiv (y_ρ - yBar₀)).trans (lemma_constrained_reg_error_K ι_Y hDsym hDpos hρ hyBar hvi).1

/-- Constrained regularization error estimates for a regular feasible target `yBar₀ ∈ K` with
`D yBar₀ ∈ H_Y` represented by `wBar : H_Y` via `D yBar₀ = ι_Y.gelfandDual wBar`
(Part 3 of Lemma 5):
`‖ι_Y y_ρ - ι_Y yBar₀‖ ≤ ρ * ‖wBar‖` and `‖y_ρ - yBar₀‖_D ≤ √ρ * ‖wBar‖`. -/
theorem lemma_constrained_reg_error_regular (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hDpos : ∀ u : Y, 0 ≤ D u u) {ρ : ℝ} (hρ : 0 < ρ)
    {K : Set Y} {yBar₀ y_ρ : Y} {wBar : H_Y} (hyBar : yBar₀ ∈ K)
    (hDyBar : D yBar₀ = ι_Y.gelfandDual wBar)
    (hvi : ∀ y ∈ K,
      ⟪ι_Y yBar₀, ι_Y (y - y_ρ)⟫_ℝ ≤ ⟪ι_Y y_ρ, ι_Y (y - y_ρ)⟫_ℝ + ρ * D y_ρ (y - y_ρ)) :
    ‖ι_Y y_ρ - ι_Y yBar₀‖ ≤ ρ * ‖wBar‖ ∧ energyNorm D (y_ρ - yBar₀) ≤ Real.sqrt ρ * ‖wBar‖ := by
  have hineq := constrained_target_energy_ineq ι_Y hDpos hyBar hvi
  have hcs : D yBar₀ (yBar₀ - y_ρ) ≤ ‖wBar‖ * ‖ι_Y y_ρ - ι_Y yBar₀‖ := by
    rw [hDyBar, ContinuousLinearMap.gelfandDual_apply]
    calc ⟪wBar, ι_Y (yBar₀ - y_ρ)⟫_ℝ ≤ ‖wBar‖ * ‖ι_Y (yBar₀ - y_ρ)‖ := real_inner_le_norm _ _
      _ = ‖wBar‖ * ‖ι_Y y_ρ - ι_Y yBar₀‖ := by rw [map_sub, norm_sub_rev]
  have hcomb : ‖ι_Y y_ρ - ι_Y yBar₀‖ ^ 2 + ρ * energyNorm D (y_ρ - yBar₀) ^ 2 ≤
      ρ * (‖wBar‖ * ‖ι_Y y_ρ - ι_Y yBar₀‖) :=
    hineq.trans (mul_le_mul_of_nonneg_left hcs hρ.le)
  have hHY : ‖ι_Y y_ρ - ι_Y yBar₀‖ ≤ ρ * ‖wBar‖ :=
    le_of_sq_le_mul (norm_nonneg _) (by positivity)
      (by nlinarith [sq_nonneg (energyNorm D (y_ρ - yBar₀))])
  refine ⟨hHY, ?_⟩
  have hDsq : energyNorm D (y_ρ - yBar₀) ^ 2 ≤ (Real.sqrt ρ * ‖wBar‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hρ.le]
    have hprod' :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHY (norm_nonneg wBar)) hρ.le
    exact le_of_mul_le_mul_left (by nlinarith [sq_nonneg ‖ι_Y y_ρ - ι_Y yBar₀‖]) hρ
  nlinarith [energyNorm_nonneg D (y_ρ - yBar₀),
    mul_nonneg (Real.sqrt_nonneg ρ) (norm_nonneg wBar)]

/-- Concrete Hilbert-space counterexample refuting the printed `S`-norm inequality
`‖y_ρ - ȳ‖_S ≤ ‖ȳ‖_D` in `LLSY2024MCRF.tex` (Lemma 5, line 1988). On `X = Y = H_Y = ℝ` with
`ι_Y = id`, `A = mul`, `B = 10 • mul` (`S = B* A⁻¹ B = 100 • mul`), `D = mul` (so
`(1 / 10) * ‖y‖_S ≤ ‖y‖_D ≤ (1 / 10) * ‖y‖_S`), `K = [0, 1]`, `yBar₀ = 1`, and `ρ = 1 / 4`,
all standing hypotheses hold and `y_ρ = 4 / 5`, yet `‖y_ρ - yBar₀‖_S = 2 > 1 = ‖yBar₀‖_D`. -/
theorem lemma_constrained_normS_counterexample :
    ∃ (A B D : ℝ →L[ℝ] StrongDual ℝ ℝ) (hA : IsCoercive A) (hD : IsCoercive D)
      (hDsym : ∀ u v : ℝ, D u v = D v u) (c₁D c₂D ρ : ℝ) (hρ : 0 < ρ)
      (K : Set ℝ) (hKne : K.Nonempty) (hKcl : IsClosed K) (hKcvx : Convex ℝ K)
      (yBar₀ : ℝ),
      (∀ x₁ x₂ : ℝ, A x₁ x₂ = A x₂ x₁) ∧ B.SatisfiesInfSupWith 10 ∧
      B.IsAdjointNondegenerate ∧ 0 < c₁D ∧ 0 < c₂D ∧
      (∀ y : ℝ, c₁D * energyNorm (reducedOperator A hA B) y ≤ energyNorm D y ∧
        energyNorm D y ≤ c₂D * energyNorm (reducedOperator A hA B) y) ∧
      (0 : ℝ) ∈ K ∧ yBar₀ ∈ K ∧
      energyNorm D yBar₀ <
        energyNorm (reducedOperator A hA B)
          (viSolution (ContinuousLinearMap.id ℝ ℝ) hD hDsym hρ hKne hKcl hKcvx yBar₀ -
            yBar₀) := by
  let A : ℝ →L[ℝ] StrongDual ℝ ℝ := ContinuousLinearMap.mul ℝ ℝ
  let B : ℝ →L[ℝ] StrongDual ℝ ℝ := (10 : ℝ) • ContinuousLinearMap.mul ℝ ℝ
  let D : ℝ →L[ℝ] StrongDual ℝ ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hA : IsCoercive A := ⟨1, one_pos, fun x ↦ by
    change 1 * ‖x‖ * ‖x‖ ≤ x * x; rw [one_mul, Real.norm_eq_abs, abs_mul_abs_self]⟩
  have hAsym : ∀ x₁ x₂ : ℝ, A x₁ x₂ = A x₂ x₁ := fun x₁ x₂ ↦ mul_comm x₁ x₂
  have hBinf : B.SatisfiesInfSupWith 10 := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨by norm_num, fun y ↦ ?_⟩
    have hle : ‖B y 1‖ ≤ ‖B y‖ * ‖(1 : ℝ)‖ := (B y).le_opNorm 1
    have hval : ‖B y 1‖ = 10 * ‖y‖ := by
      change ‖(10 : ℝ) * (y * 1)‖ = 10 * ‖y‖
      rw [mul_one, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
    simpa [hval] using hle
  have hBnd : B.IsAdjointNondegenerate :=
    ContinuousLinearMap.isAdjointNondegenerate_iff.mpr fun x hx ↦ by
      have h1 : B 1 x = 0 := hx 1; change (10 : ℝ) * (1 * x) = 0 at h1; linarith
  have hSapply : ∀ y z : ℝ, reducedOperator A hA B y z = 100 * y * z := fun y z ↦ by
    have hsol : hA.solutionOfFunctional (B y) = 10 * y := by
      symm; refine hA.eq_solutionOfFunctional fun x ↦ ?_
      change (10 * y) * x = 10 * (y * x); ring
    rw [reducedOperator_apply, hsol]; change 10 * (z * (10 * y)) = 100 * y * z; ring
  have hSnorm : ∀ y : ℝ, energyNorm (reducedOperator A hA B) y = 10 * |y| := fun y ↦ by
    rw [energyNorm_def, hSapply, show 100 * y * y = (10 * y) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
  have hDnorm : ∀ y : ℝ, energyNorm D y = |y| := fun y ↦ by
    rw [energyNorm_def]; change Real.sqrt (y * y) = |y|; rw [← sq, Real.sqrt_sq_eq_abs]
  let K : Set ℝ := Set.Icc (0 : ℝ) 1
  have hKne : K.Nonempty := ⟨0, by simp [K]⟩
  have hρ : (0 : ℝ) < 1 / 4 := by norm_num
  refine ⟨A, B, D, hA, hA, hAsym, 1 / 10, 1 / 10, 1 / 4, hρ, K, hKne, isClosed_Icc,
    convex_Icc 0 1, 1, hAsym, hBinf, hBnd, by norm_num, by norm_num, fun y ↦ ?_,
    by simp [K], by simp [K], ?_⟩
  · rw [hSnorm, hDnorm]; constructor <;> linarith
  · have hsol : viSolution (ContinuousLinearMap.id ℝ ℝ) hA hAsym hρ hKne isClosed_Icc
        (convex_Icc 0 1) 1 = 4 / 5 := by
      symm
      refine eq_viSolution (ContinuousLinearMap.id ℝ ℝ) hA hAsym hρ hKne isClosed_Icc
        (convex_Icc 0 1) (by norm_num [K]) fun y _ ↦ ?_
      change (y - 4 / 5) * 1 ≤ (y - 4 / 5) * (4 / 5) + (1 / 4) * ((4 / 5) * (y - 4 / 5))
      linarith
    rw [hsol, hDnorm, hSnorm]; norm_num

end ConstrainedRegularizationError

section FalkErrorEstimate

variable {H_Y Y : Type*}
  [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Pointwise Falk a priori error estimate (`LLSY2024MCRF.tex`, Lemma 6 proof): for any `y_ρ : Y`,
any discrete solution `y_{ρh}` satisfying Eq. (2.35) on `K_h`, any residual
`r_ρ ∈ H_Y` representing `ρ D y_ρ + ι_Y y_ρ - yBar`, and any `y_h ∈ K_h`,
`‖ι_Y y_ρ - ι_Y y_{ρh}‖² + 2 ρ ‖y_ρ - y_{ρh}‖_D² ≤`
`2 (3 ‖ι_Y y_ρ - ι_Y y_h‖² + ρ ‖y_ρ - y_h‖_D²) + 4 ‖r_ρ‖²`. -/
theorem falk_error_estimate_pointwise (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hDsym : ∀ u v : Y, D u v = D v u) (hDpos : ∀ u : Y, 0 ≤ D u u)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {K_h : Set Y} {yBar r_ρ : H_Y} {y_ρ y_ρh : Y}
    (hvi_h : ∀ y_h ∈ K_h,
      ⟪yBar, ι_Y (y_h - y_ρh)⟫_ℝ ≤ ⟪ι_Y y_ρh, ι_Y (y_h - y_ρh)⟫_ℝ + ρ * D y_ρh (y_h - y_ρh))
    (hr : ρ • D y_ρ + ι_Y.gelfandDual (ι_Y y_ρ - yBar) = ι_Y.gelfandDual r_ρ)
    {y_h : Y} (hy_h : y_h ∈ K_h) :
    ‖ι_Y y_ρ - ι_Y y_ρh‖ ^ 2 + 2 * ρ * energyNorm D (y_ρ - y_ρh) ^ 2 ≤
      2 * (3 * ‖ι_Y y_ρ - ι_Y y_h‖ ^ 2 + ρ * energyNorm D (y_ρ - y_h) ^ 2) +
        4 * ‖r_ρ‖ ^ 2 := by
  have hres : ρ * D y_ρ (y_h - y_ρh) + ⟪ι_Y y_ρ - yBar, ι_Y (y_h - y_ρh)⟫_ℝ =
      ⟪r_ρ, ι_Y (y_h - y_ρh)⟫_ℝ := by
    have h := congrArg (fun f : StrongDual ℝ Y ↦ f (y_h - y_ρh)) hr
    simpa only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.gelfandDual_apply] using h
  have hvi_sub : ⟪yBar - ι_Y y_ρh, ι_Y (y_h - y_ρh)⟫_ℝ - ρ * D y_ρh (y_h - y_ρh) ≤ 0 :=
    (vi_iff_sub_le_zero ι_Y D ρ yBar K_h y_ρh).mp hvi_h y_h hy_h
  have hdecomp : ‖ι_Y y_ρ - ι_Y y_ρh‖ ^ 2 + ρ * energyNorm D (y_ρ - y_ρh) ^ 2 =
      ⟪ι_Y (y_ρ - y_ρh), ι_Y (y_ρ - y_h)⟫_ℝ + ρ * D (y_ρ - y_ρh) (y_ρ - y_h) +
      (⟪yBar - ι_Y y_ρh, ι_Y (y_h - y_ρh)⟫_ℝ - ρ * D y_ρh (y_h - y_ρh)) +
      (⟪ι_Y y_ρ - yBar, ι_Y (y_h - y_ρh)⟫_ℝ + ρ * D y_ρ (y_h - y_ρh)) := by
    rw [← real_inner_self_eq_norm_sq, energyNorm_sq hDpos]
    have hH1 : ⟪ι_Y y_ρ - ι_Y y_ρh, ι_Y y_ρ - ι_Y y_ρh⟫_ℝ =
        ⟪ι_Y (y_ρ - y_ρh), ι_Y (y_ρ - y_h)⟫_ℝ + ⟪ι_Y (y_ρ - y_ρh), ι_Y (y_h - y_ρh)⟫_ℝ := by
      rw [← inner_add_right, ← map_add, sub_add_sub_cancel, map_sub]
    have hH2 : ⟪ι_Y (y_ρ - y_ρh), ι_Y (y_h - y_ρh)⟫_ℝ =
        ⟪yBar - ι_Y y_ρh, ι_Y (y_h - y_ρh)⟫_ℝ + ⟪ι_Y y_ρ - yBar, ι_Y (y_h - y_ρh)⟫_ℝ := by
      rw [show ι_Y (y_ρ - y_ρh) = (yBar - ι_Y y_ρh) + (ι_Y y_ρ - yBar) by rw [map_sub]; abel,
        inner_add_left]
    have hD1 : D (y_ρ - y_ρh) (y_ρ - y_ρh) =
        D (y_ρ - y_ρh) (y_ρ - y_h) + D (y_ρ - y_ρh) (y_h - y_ρh) := by
      rw [← map_add, sub_add_sub_cancel]
    have hD2 : D (y_ρ - y_ρh) (y_h - y_ρh) = D y_ρ (y_h - y_ρh) - D y_ρh (y_h - y_ρh) := by
      rw [map_sub D, sub_apply]
    linarith [show ρ * D (y_ρ - y_ρh) (y_ρ - y_ρh) =
      ρ * D (y_ρ - y_ρh) (y_ρ - y_h) + ρ * D y_ρ (y_h - y_ρh) - ρ * D y_ρh (y_h - y_ρh) by
        rw [hD1, hD2]; ring]
  have hcsH : ⟪ι_Y (y_ρ - y_ρh), ι_Y (y_ρ - y_h)⟫_ℝ ≤
      ‖ι_Y y_ρ - ι_Y y_ρh‖ * ‖ι_Y y_ρ - ι_Y y_h‖ := by
    simpa only [map_sub] using real_inner_le_norm (ι_Y (y_ρ - y_ρh)) (ι_Y (y_ρ - y_h))
  have hcsD : ρ * D (y_ρ - y_ρh) (y_ρ - y_h) ≤
      ρ * (energyNorm D (y_ρ - y_ρh) * energyNorm D (y_ρ - y_h)) :=
    mul_le_mul_of_nonneg_left (apply_le_energyNorm_mul hDsym hDpos _ _) hρ
  have hcsR : ⟪r_ρ, ι_Y (y_h - y_ρh)⟫_ℝ ≤ ‖r_ρ‖ * ‖ι_Y y_h - ι_Y y_ρh‖ := by
    simpa only [map_sub] using real_inner_le_norm r_ρ (ι_Y (y_h - y_ρh))
  have htri : ‖ι_Y y_h - ι_Y y_ρh‖ ≤ ‖ι_Y y_ρ - ι_Y y_h‖ + ‖ι_Y y_ρ - ι_Y y_ρh‖ := by
    calc ‖ι_Y y_h - ι_Y y_ρh‖ = ‖(ι_Y y_h - ι_Y y_ρ) + (ι_Y y_ρ - ι_Y y_ρh)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖ι_Y y_h - ι_Y y_ρ‖ + ‖ι_Y y_ρ - ι_Y y_ρh‖ := norm_add_le _ _
      _ = ‖ι_Y y_ρ - ι_Y y_h‖ + ‖ι_Y y_ρ - ι_Y y_ρh‖ := by rw [norm_sub_rev]
  have htri_sq : ‖ι_Y y_h - ι_Y y_ρh‖ ^ 2 ≤
      2 * ‖ι_Y y_ρ - ι_Y y_h‖ ^ 2 + 2 * ‖ι_Y y_ρ - ι_Y y_ρh‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖ι_Y y_ρ - ι_Y y_h‖ - ‖ι_Y y_ρ - ι_Y y_ρh‖)]
  have hy1 : ‖ι_Y y_ρ - ι_Y y_ρh‖ * ‖ι_Y y_ρ - ι_Y y_h‖ ≤
      (1 / 4 : ℝ) * ‖ι_Y y_ρ - ι_Y y_ρh‖ ^ 2 + ‖ι_Y y_ρ - ι_Y y_h‖ ^ 2 := by
    nlinarith [sq_nonneg ((1 / 2 : ℝ) * ‖ι_Y y_ρ - ι_Y y_ρh‖ - ‖ι_Y y_ρ - ι_Y y_h‖)]
  have hy2 : ρ * (energyNorm D (y_ρ - y_ρh) * energyNorm D (y_ρ - y_h)) ≤
      (1 / 2 : ℝ) * ρ * energyNorm D (y_ρ - y_ρh) ^ 2 +
        (1 / 2 : ℝ) * ρ * energyNorm D (y_ρ - y_h) ^ 2 := by
    have h0 : 0 ≤ ρ * (energyNorm D (y_ρ - y_ρh) - energyNorm D (y_ρ - y_h)) ^ 2 := by positivity
    nlinarith
  have hy3 : ‖r_ρ‖ * ‖ι_Y y_h - ι_Y y_ρh‖ ≤
      ‖r_ρ‖ ^ 2 + (1 / 4 : ℝ) * ‖ι_Y y_h - ι_Y y_ρh‖ ^ 2 := by
    nlinarith [sq_nonneg (‖r_ρ‖ - (1 / 2 : ℝ) * ‖ι_Y y_h - ι_Y y_ρh‖)]
  linarith

/-- Falk's a priori error estimate (`LLSY2024MCRF.tex`, Lemma 6):
`‖ι_Y y_ρ - ι_Y y_{ρh}‖² + 2 ρ ‖y_ρ - y_{ρh}‖_D² ≤`
`2 inf_{y_h ∈ K_h} [3 ‖ι_Y y_ρ - ι_Y y_h‖² + ρ ‖y_ρ - y_h‖_D²] + 4 ‖r_ρ‖²`. -/
theorem lemma_falk_error_estimate (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hDsym : ∀ u v : Y, D u v = D v u) (hDpos : ∀ u : Y, 0 ≤ D u u)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {K_h : Set Y} {yBar r_ρ : H_Y} {y_ρ y_ρh : Y}
    (hy_ρh : y_ρh ∈ K_h)
    (hvi_h : ∀ y_h ∈ K_h,
      ⟪yBar, ι_Y (y_h - y_ρh)⟫_ℝ ≤ ⟪ι_Y y_ρh, ι_Y (y_h - y_ρh)⟫_ℝ + ρ * D y_ρh (y_h - y_ρh))
    (hr : ρ • D y_ρ + ι_Y.gelfandDual (ι_Y y_ρ - yBar) = ι_Y.gelfandDual r_ρ) :
    ‖ι_Y y_ρ - ι_Y y_ρh‖ ^ 2 + 2 * ρ * energyNorm D (y_ρ - y_ρh) ^ 2 ≤
      2 * sInf ((fun y_h : Y ↦
        3 * ‖ι_Y y_ρ - ι_Y y_h‖ ^ 2 + ρ * energyNorm D (y_ρ - y_h) ^ 2) '' K_h) +
      4 * ‖r_ρ‖ ^ 2 := by
  have hle : (‖ι_Y y_ρ - ι_Y y_ρh‖ ^ 2 + 2 * ρ * energyNorm D (y_ρ - y_ρh) ^ 2 - 4 * ‖r_ρ‖ ^ 2) /
      2 ≤ sInf ((fun y_h : Y ↦
        3 * ‖ι_Y y_ρ - ι_Y y_h‖ ^ 2 + ρ * energyNorm D (y_ρ - y_h) ^ 2) '' K_h) := by
    refine le_csInf ⟨_, y_ρh, hy_ρh, rfl⟩ ?_
    rintro _ ⟨y_h, hy_h, rfl⟩
    linarith [falk_error_estimate_pointwise ι_Y hDsym hDpos hρ hvi_h hr hy_h]
  linarith

end FalkErrorEstimate

section DiscreteComplementarity

/-- Nodal complementarity condition at a single node for lower/upper bounds `g_m ≤ g_p`,
state value `y`, and discrete Lagrange multiplier `l` (`LLSY2024MCRF.tex`, Section 3.7). -/
def nodalComplementarity (g_m g_p y l : ℝ) : Prop :=
  (l = 0 ∧ g_m ≤ y ∧ y ≤ g_p) ∨ (y = g_p ∧ l ≤ 0) ∨ (y = g_m ∧ 0 ≤ l)

/-- Definitional unfolding of `nodalComplementarity`. -/
@[simp]
theorem nodalComplementarity_iff (g_m g_p y l : ℝ) :
    nodalComplementarity g_m g_p y l ↔
      (l = 0 ∧ g_m ≤ y ∧ y ≤ g_p) ∨ (y = g_p ∧ l ≤ 0) ∨ (y = g_m ∧ 0 ≤ l) :=
  Iff.rfl

/-- Equivalence between the nodal complementarity condition and the primal-dual active-set
fixed-point equation `l = min 0 (l + c (g_p - y)) + max 0 (l + c (g_m - y))` for any `c > 0`
(`LLSY2024MCRF.tex`, Section 3.7). -/
theorem nodalComplementarity_iff_pdas {g_m g_p y l c : ℝ} (hg : g_m ≤ g_p) (hc : 0 < c) :
    nodalComplementarity g_m g_p y l ↔
      l = min 0 (l + c * (g_p - y)) + max 0 (l + c * (g_m - y)) := by
  rw [nodalComplementarity_iff]
  constructor
  · rintro (⟨hl, hgm, hgp⟩ | ⟨hy, hl⟩ | ⟨hy, hl⟩)
    · have h1 : 0 ≤ l + c * (g_p - y) := by
        rw [hl, zero_add]; exact mul_nonneg hc.le (sub_nonneg.mpr hgp)
      have h2 : l + c * (g_m - y) ≤ 0 := by
        rw [hl, zero_add]; exact mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr hgm)
      rw [min_eq_left h1, max_eq_left h2, add_zero, hl]
    · rw [hy]
      have h1 : l + c * (g_p - g_p) ≤ 0 := by simpa using hl
      have h2 : l + c * (g_m - g_p) ≤ 0 := by
        have := mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr hg); linarith
      rw [min_eq_right h1, max_eq_left h2]; ring
    · rw [hy]
      have h1 : 0 ≤ l + c * (g_p - g_m) := by
        have := mul_nonneg hc.le (sub_nonneg.mpr hg); linarith
      have h2 : 0 ≤ l + c * (g_m - g_m) := by simpa using hl
      rw [min_eq_left h1, max_eq_right h2]; ring
  · intro heq
    set a := l + c * (g_m - y)
    set b := l + c * (g_p - y)
    have hab : a ≤ b := by
      have := mul_le_mul_of_nonneg_left (show g_m - y ≤ g_p - y by linarith) hc.le; linarith
    by_cases hb : b ≤ 0
    · rw [min_eq_right hb, max_eq_left (hab.trans hb), add_zero] at heq
      have hsub : g_p - y = 0 :=
        (mul_eq_zero.mp (show c * (g_p - y) = 0 by linarith)).resolve_left hc.ne'
      exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · push Not at hb
      by_cases ha : 0 ≤ a
      · rw [min_eq_left hb.le, max_eq_right ha, zero_add] at heq
        have hsub : g_m - y = 0 :=
          (mul_eq_zero.mp (show c * (g_m - y) = 0 by linarith)).resolve_left hc.ne'
        exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
      · push Not at ha
        rw [min_eq_left hb.le, max_eq_left ha.le, add_zero] at heq
        exact Or.inl ⟨heq, by nlinarith, by nlinarith⟩

/-- Equivalence between nodal complementarity and the 1D box variational inequality. -/
theorem nodalComplementarity_iff_box_vi {g_m g_p y l : ℝ} (hg : g_m ≤ g_p) :
    nodalComplementarity g_m g_p y l ↔
      (g_m ≤ y ∧ y ≤ g_p) ∧ ∀ z : ℝ, g_m ≤ z → z ≤ g_p → 0 ≤ l * (z - y) := by
  rw [nodalComplementarity_iff]
  constructor
  · rintro (⟨rfl, hgm, hgp⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩)
    · exact ⟨⟨hgm, hgp⟩, fun _ _ _ ↦ by simp⟩
    · exact ⟨⟨hg, le_rfl⟩, fun z _ hzp ↦ mul_nonneg_of_nonpos_of_nonpos hl (sub_nonpos.mpr hzp)⟩
    · exact ⟨⟨le_rfl, hg⟩, fun z hzm _ ↦ mul_nonneg hl (sub_nonneg.mpr hzm)⟩
  · rintro ⟨⟨hgm, hgp⟩, hvi⟩
    rcases lt_trichotomy l 0 with hlt | rfl | hgt
    · have := hvi g_p hg le_rfl; exact Or.inr (Or.inl ⟨by nlinarith, hlt.le⟩)
    · exact Or.inl ⟨rfl, hgm, hgp⟩
    · have := hvi g_m le_rfl hg; exact Or.inr (Or.inr ⟨by nlinarith, hgt.le⟩)

/-- Discrete nodal box constraint set `{y : ι → ℝ | ∀ k, g_m k ≤ y k ∧ y k ≤ g_p k}`. -/
def discreteBoxSet {ι : Type*} (g_m g_p : ι → ℝ) : Set (ι → ℝ) :=
  {y | ∀ k, g_m k ≤ y k ∧ y k ≤ g_p k}

/-- Membership characterization for `discreteBoxSet`. -/
theorem mem_discreteBoxSet {ι : Type*} (g_m g_p y : ι → ℝ) :
    y ∈ discreteBoxSet g_m g_p ↔ ∀ k, g_m k ≤ y k ∧ y k ≤ g_p k :=
  Iff.rfl

/-- Equivalence between the discrete box variational inequality and componentwise nodal
complementarity (`LLSY2024MCRF.tex`, Section 3.7). -/
theorem discreteBoxVi_iff_nodalComplementarity {ι : Type*} [Fintype ι]
    {g_m g_p y l : ι → ℝ} (hg : ∀ k, g_m k ≤ g_p k) :
    (y ∈ discreteBoxSet g_m g_p ∧ ∀ z ∈ discreteBoxSet g_m g_p, 0 ≤ dotProduct l (z - y)) ↔
      ∀ k, nodalComplementarity (g_m k) (g_p k) (y k) (l k) := by
  classical
  constructor
  · rintro ⟨hy, hvi⟩ k
    rw [nodalComplementarity_iff_box_vi (hg k)]
    refine ⟨hy k, fun t htm htp ↦ ?_⟩
    let z : ι → ℝ := Function.update y k t
    have hz : z ∈ discreteBoxSet g_m g_p := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simpa [z] using ⟨htm, htp⟩
      · simpa [z, hjk] using hy j
    have hdot : dotProduct l (z - y) = l k * (t - y k) := by
      simp only [dotProduct, Pi.sub_apply]
      rw [Finset.sum_eq_single k]
      · simp [z]
      · intro j _ hjk; simp [z, hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    linarith [hvi z hz]
  · intro hcomp
    refine ⟨fun k ↦ ((nodalComplementarity_iff_box_vi (hg k)).mp (hcomp k)).1, fun z hz ↦ ?_⟩
    exact Finset.sum_nonneg fun k _ ↦
      ((nodalComplementarity_iff_box_vi (hg k)).mp (hcomp k)).2 (z k) (hz k).1 (hz k).2

/-- Equivalence between the discrete box variational inequality and the componentwise primal-dual
active-set equation (`LLSY2024MCRF.tex`, Section 3.7). -/
theorem discreteBoxVi_iff_pdas {ι : Type*} [Fintype ι]
    {g_m g_p y l : ι → ℝ} {c : ℝ} (hg : ∀ k, g_m k ≤ g_p k) (hc : 0 < c) :
    (y ∈ discreteBoxSet g_m g_p ∧ ∀ z ∈ discreteBoxSet g_m g_p, 0 ≤ dotProduct l (z - y)) ↔
      ∀ k, l k = min 0 (l k + c * (g_p k - y k)) + max 0 (l k + c * (g_m k - y k)) := by
  rw [discreteBoxVi_iff_nodalComplementarity hg]
  exact forall_congr' fun k ↦ nodalComplementarity_iff_pdas (hg k) hc

/-- Equivalence between the discrete state-constrained variational inequality
Eq. (3.23) and the primal-dual
nonlinear system `(F_1 = 0, F_2 = 0)` (with the corrected `- max` sign in `F_2` matching line
3183 of `LLSY2024MCRF.tex`). -/
theorem discreteStateVi_iff_nonlinearSystem {ι : Type*} [Fintype ι]
    (M_h K_h : Matrix ι ι ℝ) (ρ c : ℝ) (yBar_h g_m g_p y : ι → ℝ)
    (hg : ∀ k, g_m k ≤ g_p k) (hc : 0 < c) :
    (y ∈ discreteBoxSet g_m g_p ∧
      ∀ z ∈ discreteBoxSet g_m g_p,
        0 ≤ dotProduct ((M_h + ρ • K_h).mulVec y - yBar_h) (z - y)) ↔
    ∃ l : ι → ℝ,
      (M_h + ρ • K_h).mulVec y - yBar_h - l = 0 ∧
      ∀ k, l k - min 0 (l k + c * (g_p k - y k)) - max 0 (l k + c * (g_m k - y k)) = 0 := by
  constructor
  · intro hvi
    refine ⟨(M_h + ρ • K_h).mulVec y - yBar_h, sub_self _, fun k ↦ ?_⟩
    linarith [(discreteBoxVi_iff_pdas hg hc).mp hvi k]
  · rintro ⟨l, hF1, hF2⟩
    rw [sub_eq_zero.mp hF1]
    exact (discreteBoxVi_iff_pdas hg hc).mpr fun k ↦ by linarith [hF2 k]

/-- Concrete counterexample refuting the printed `+ max` sign in `F_2` at lines 3197–3201 of
`LLSY2024MCRF.tex`: at the active lower-bound solution `y = 0`, `l = 1` for `g_- = 0`, `g_+ = 1`,
`c = 1` (solving the 1D SPD discrete VI with `M_h = K_h = 1`, `ρ = 1`, `yBar_h = -1`), both
`F_1 = 0` and line 3183 hold, yet the printed `F_2` evaluates to `2 ≠ 0`. -/
theorem printed_F2_sign_counterexample :
    let M_h : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K_h : Matrix (Fin 1) (Fin 1) ℝ := 1
    let ρ : ℝ := 1
    let c : ℝ := 1
    let g_m : Fin 1 → ℝ := fun _ ↦ 0
    let g_p : Fin 1 → ℝ := fun _ ↦ 1
    let yBar_h : Fin 1 → ℝ := fun _ ↦ -1
    let y : Fin 1 → ℝ := fun _ ↦ 0
    let l : Fin 1 → ℝ := fun _ ↦ 1
    (∀ k, g_m k ≤ g_p k) ∧ 0 < c ∧ y ∈ discreteBoxSet g_m g_p ∧
    (∀ z ∈ discreteBoxSet g_m g_p,
      0 ≤ dotProduct ((M_h + ρ • K_h).mulVec y - yBar_h) (z - y)) ∧
    (M_h + ρ • K_h).mulVec y - yBar_h - l = 0 ∧
    (∀ k, l k = min 0 (l k + c * (g_p k - y k)) + max 0 (l k + c * (g_m k - y k))) ∧
    l 0 - min 0 (l 0 + c * (g_p 0 - y 0)) + max 0 (l 0 + c * (g_m 0 - y 0)) = 2 ∧
    l 0 - min 0 (l 0 + c * (g_p 0 - y 0)) + max 0 (l 0 + c * (g_m 0 - y 0)) ≠ 0 := by
  refine ⟨fun _ ↦ by norm_num, by norm_num, fun _ ↦ by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [dotProduct, Fin.sum_univ_one, Pi.sub_apply, Matrix.mulVec, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, mul_zero, sub_neg_eq_add, zero_add, sub_zero, one_mul]
    exact (hz 0).1
  · ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]
  · intro k; norm_num
  · norm_num
  · norm_num

end DiscreteComplementarity

end Papers.arxiv_2505_19062
