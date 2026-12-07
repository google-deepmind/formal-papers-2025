module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joakim Beck, Yang Liu, Erik von Schwerin,
   Raúl Tempone, "Goal-Oriented Adaptive Finite Element Multilevel Quasi-Monte Carlo",
   arXiv:2508.02925, https://arxiv.org/abs/2508.02925. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02925.LognormalRPDE
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Parametric Mixed Partial Derivatives of Lognormal RPDE Solutions

This module formalizes the parametric regularity and mixed partial derivative bounds of
Section 3.3 of Beck, Liu, von Schwerin, and Tempone, *Goal-Oriented Adaptive Finite Element
Multilevel Quasi-Monte Carlo* (`arXiv:2508.02925`):

1. **Formal mixed partial derivatives** (`mixedPartialDeriv`, `finsetMixedPartialDeriv`):
   defines iterated coordinate partial derivatives $\partial^{\mathfrak{u}} f(\mathbf{y})$
   along a coordinate list and along `u : Finset (Fin s)`.
2. **Exact PDE parametric differentiability**
   (`finsetMixedPartialDeriv_lognormalWeakSolution_qoi_bound`,
   `finsetMixedPartialDeriv_lognormalWeakSolution_sub_bound`): defines the variational derivative
   family $u^{(\mathfrak{u})}(\mathbf{y}) \in V$ solving the recursive differentiated Lax--Milgram
   problem, proves $\partial^{\mathfrak{u}}(Q \circ u)(\mathbf{y}) =
   Q(u^{(\mathfrak{u})}(\mathbf{y}))$,
   and derives the factorial-$(\log 2)^{-|\mathfrak{u}|}$ bounds (`problem_MLQMC.tex`, lines
   287--292).
3. **Unit-cube Gaussian inverse-CDF chain rule and boundary growth**
   (`finsetMixedPartialDeriv_comp_gaussianQuantileVec_eq`,
   `finsetMixedPartialDeriv_lognormalWeakSolution_sub_unitCube_bound`): establishes the chain
   rule and the full boundary-growth estimate Eq. (43) (`problem_MLQMC.tex`, lines 285--311) for
   $\partial^{\mathfrak{u}}((Q \circ u - Q_h \circ u_h) \circ \Phi^{-1})(\mathbf{t})$ on
   $(0, 1)^s$.

## Main declarations

- `Papers.arxiv_2508_02925.mixedPartialDeriv`,
  `Papers.arxiv_2508_02925.finsetMixedPartialDeriv`
- `Papers.arxiv_2508_02925.finsetMixedPartialDeriv_lognormalWeakSolution_qoi_bound`,
  `Papers.arxiv_2508_02925.finsetMixedPartialDeriv_lognormalWeakSolution_sub_bound`,
  `Papers.arxiv_2508_02925.finsetMixedPartialDeriv_comp_gaussianQuantileVec_eq`,
  `Papers.arxiv_2508_02925.finsetMixedPartialDeriv_lognormalWeakSolution_sub_unitCube_bound`

## Source correspondence

- `problem_MLQMC.tex`: Section 3.3, Eq. (43) and preceding displays (lines 285--311).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2508_02925

section MixedPartialDefs

/-- Formal mixed partial derivative $\partial_{i_1}\cdots\partial_{i_k} f(\mathbf{y})$ along a
coordinate list `l : List (Fin s)`. -/
@[expose]
def mixedPartialDeriv {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    List (Fin s) → ((Fin s → ℝ) → E) → (Fin s → ℝ) → E
  | [], f, y => f y
  | i :: l, f, y => deriv (fun t : ℝ ↦ mixedPartialDeriv l f (Function.update y i t)) (y i)

/-- Formal mixed partial derivative $\partial^{\mathfrak{u}} f(\mathbf{y})$ indexed by
`u : Finset (Fin s)` via its canonical sorted coordinate list. -/
@[expose]
def finsetMixedPartialDeriv {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Finset (Fin s)) (f : (Fin s → ℝ) → E) (y : Fin s → ℝ) : E :=
  mixedPartialDeriv (u.sort (· ≤ ·)) f y

@[simp]
lemma mixedPartialDeriv_nil {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin s → ℝ) → E) (y : Fin s → ℝ) :
    mixedPartialDeriv [] f y = f y := rfl

@[simp]
lemma finsetMixedPartialDeriv_empty {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin s → ℝ) → E) (y : Fin s → ℝ) :
    finsetMixedPartialDeriv ∅ f y = f y := by
  unfold finsetMixedPartialDeriv
  simp

private lemma mixedPartialDeriv_sub_of_hasDeriv {s : ℕ}
    {f g : (Fin s → ℝ) → ℝ} :
    ∀ (l : List (Fin s))
      (_hf : ∀ (i : Fin s) (l' : List (Fin s)), (i :: l').Sublist l → ∀ z,
        DifferentiableAt ℝ (fun t ↦ mixedPartialDeriv l' f (Function.update z i t)) (z i))
      (_hg : ∀ (i : Fin s) (l' : List (Fin s)), (i :: l').Sublist l → ∀ z,
        DifferentiableAt ℝ (fun t ↦ mixedPartialDeriv l' g (Function.update z i t)) (z i))
      (y : Fin s → ℝ),
      mixedPartialDeriv l (fun z ↦ f z - g z) y =
        mixedPartialDeriv l f y - mixedPartialDeriv l g y
  | [], _, _, _ => rfl
  | i :: l, hf, hg, y => by
    have hfun :
        (fun t : ℝ ↦ mixedPartialDeriv l (fun z ↦ f z - g z) (Function.update y i t)) =
        fun t : ℝ ↦
          mixedPartialDeriv l f (Function.update y i t) -
            mixedPartialDeriv l g (Function.update y i t) := by
      ext t
      exact mixedPartialDeriv_sub_of_hasDeriv l
        (fun j l' hsub z ↦ hf j l' (hsub.cons i) z)
        (fun j l' hsub z ↦ hg j l' (hsub.cons i) z)
        (Function.update y i t)
    dsimp only [mixedPartialDeriv]
    rw [hfun]
    exact deriv_sub (hf i l (List.Sublist.refl (i :: l)) y)
      (hg i l (List.Sublist.refl (i :: l)) y)

end MixedPartialDefs

section RPDEParametricDerivatives

private lemma prod_le_prod_of_nonneg' {ι : Type*} (u : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ u, 0 ≤ f i) (hfg : ∀ i ∈ u, f i ≤ g i) :
    ∏ i ∈ u, f i ≤ ∏ i ∈ u, g i := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a u))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a u)).trans (hfg a (Finset.mem_insert_self a u)))

private lemma abs_exp_sub_one_le (z : ℝ) : |Real.exp z - 1| ≤ |z| * Real.exp |z| := by
  rcases eq_or_ne z 0 with rfl | hz; · simp
  have hmv : ∃ c ∈ Set.Ioo (min 0 z) (max 0 z),
      Real.exp c = (Real.exp z - Real.exp 0) / (z - 0) := by
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]
      rcases exists_hasDerivAt_eq_slope Real.exp Real.exp (a := z) (b := 0) hlt
        Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x) with ⟨c, hc, hce⟩
      exact ⟨c, hc, by rw [hce]; field_simp [hz]; ring⟩
    · rw [min_eq_left hgt.le, max_eq_right hgt.le]
      exact exists_hasDerivAt_eq_slope Real.exp Real.exp (a := 0) (b := z) hgt
        Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
  rcases hmv with ⟨c, hc, hce⟩
  have hc_abs : c ≤ |z| := by
    rcases le_total 0 z with h0z | hz0
    · rw [max_eq_right h0z] at hc; exact hc.2.le.trans (le_abs_self z)
    · rw [max_eq_left hz0] at hc; exact hc.2.le.trans (abs_nonneg z)
  rw [show Real.exp z - 1 = z * Real.exp c from by
    rw [hce, Real.exp_zero, sub_zero, mul_div_cancel₀ _ hz], abs_mul, abs_of_pos (Real.exp_pos c)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc_abs) (abs_nonneg z)

private lemma abs_exp_sub_one_sub_le (z : ℝ) :
    |Real.exp z - 1 - z| ≤ z ^ 2 * Real.exp |z| := by
  rcases eq_or_ne z 0 with rfl | hz; · simp
  let g : ℝ → ℝ := fun t ↦ Real.exp t - 1 - t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.exp t - 1) t := fun t ↦ by
    simpa [g, Pi.sub_def] using ((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)
  have hmv : ∃ c ∈ Set.Ioo (min 0 z) (max 0 z),
      Real.exp c - 1 = (g z - g 0) / (z - 0) := by
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]
      rcases exists_hasDerivAt_eq_slope g (fun t ↦ Real.exp t - 1) (a := z) (b := 0) hlt
        (by fun_prop) (fun x _ ↦ hg_deriv x) with ⟨c, hc, hce⟩
      exact ⟨c, hc, by rw [hce]; field_simp [hz]; ring⟩
    · rw [min_eq_left hgt.le, max_eq_right hgt.le]
      exact exists_hasDerivAt_eq_slope g (fun t ↦ Real.exp t - 1) (a := 0) (b := z) hgt
        (by fun_prop) (fun x _ ↦ hg_deriv x)
  rcases hmv with ⟨c, hc, hce⟩
  have hc_abs : |c| ≤ |z| := by
    rcases le_total 0 z with h0z | hz0
    · rw [min_eq_left h0z, max_eq_right h0z] at hc
      rw [abs_of_pos hc.1, abs_of_nonneg h0z]; exact hc.2.le
    · rw [min_eq_right hz0, max_eq_left hz0] at hc
      rw [abs_of_neg hc.2, abs_of_nonpos hz0]; exact neg_le_neg hc.1.le
  rw [show Real.exp z - 1 - z = z * (Real.exp c - 1) from by
    change g z = z * (Real.exp c - 1)
    rw [hce, show g 0 = 0 by simp [g], sub_zero, sub_zero, mul_div_cancel₀ _ hz],
    abs_mul, ← sq_abs z, sq]
  calc |z| * |Real.exp c - 1|
      ≤ |z| * (|c| * Real.exp |c|) :=
        mul_le_mul_of_nonneg_left (abs_exp_sub_one_le c) (abs_nonneg z)
    _ ≤ |z| * (|z| * Real.exp |z|) := mul_le_mul_of_nonneg_left
        (mul_le_mul hc_abs (Real.exp_le_exp.mpr hc_abs) (Real.exp_pos _).le (abs_nonneg z))
        (abs_nonneg z)
    _ = |z| * |z| * Real.exp |z| := by ring

private lemma integrable_inner_grad' {d : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D)) (u v : V) :
    Integrable (fun x ↦ inner ℝ ((grad u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
      ((grad v : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)) (volume.restrict D) :=
  ((Lp.memLp (grad u)).norm.integrable_mul (Lp.memLp (grad v)).norm).mono'
    ((Lp.aestronglyMeasurable (grad u)).inner (Lp.aestronglyMeasurable (grad v)))
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)

private lemma integrable_weighted_inner' {d : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hD : MeasurableSet D)
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    {a : (Fin d → ℝ) → ℝ} (ha_meas : AEStronglyMeasurable a (volume.restrict D))
    (B : ℝ) (ha_bd : ∀ x ∈ D, |a x| ≤ B) (w z : V) :
    Integrable (fun x ↦ a x * inner ℝ ((grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
      ((grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)) (volume.restrict D) := by
  have huv := integrable_inner_grad' grad w z
  refine (huv.norm.const_mul B).mono' (ha_meas.mul huv.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hD] with x hx
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (ha_bd x hx) (abs_nonneg _)

private lemma abs_integral_weight_inner_le {d : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hD : MeasurableSet D)
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {a : (Fin d → ℝ) → ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict D))
    {B : ℝ} (hB : 0 ≤ B) (ha_bd : ∀ x ∈ D, |a x| ≤ B) (w z : V) :
    |∫ x in D, a x * inner ℝ ((grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
        ((grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)| ≤ B * ‖w‖ * ‖z‖ := by
  have hint_inner := (Lp.memLp (grad w)).norm.integrable_mul (Lp.memLp (grad z)).norm
  have hint_lhs := integrable_weighted_inner' hD grad ha_meas B ha_bd w z
  have hdom : ∀ᵐ x ∂(volume.restrict D),
      ‖a x * inner ℝ ((grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
          ((grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)‖ ≤
        B * (‖(grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖ *
          ‖(grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖) := by
    filter_upwards [ae_restrict_mem hD] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (ha_bd x hx) (abs_real_inner_le_norm _ _) (abs_nonneg _) hB
  have h_holder : (∫ x in D, ‖(grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖ *
        ‖(grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖) ≤ ‖w‖ * ‖z‖ := by
    have h1 := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa using Lp.memLp (grad w) : MemLp _ (ENNReal.ofReal 2) (volume.restrict D))
      (by simpa using Lp.memLp (grad z) : MemLp _ (ENNReal.ofReal 2) (volume.restrict D))
    have hnorm_eq : ∀ u' : V, (∫ x in D,
        ‖(grad u' : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
        ‖u'‖ := fun u' ↦ by
      rw [← hgrad u', Lp.norm_def]
      have he := (Lp.memLp (grad u')).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
      simp only [ENNReal.toReal_ofNat] at he
      rw [he, ENNReal.toReal_ofReal (by positivity), one_div]
    rwa [hnorm_eq w, hnorm_eq z] at h1
  calc |∫ x in D, a x * inner ℝ ((grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
          ((grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)|
      = ‖∫ x in D, a x * inner ℝ ((grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
            ((grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in D, ‖a x * inner ℝ ((grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
            ((grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in D, B * (‖(grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖ *
          ‖(grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖) :=
        integral_mono_ae hint_lhs.norm (hint_inner.const_mul B) hdom
    _ = B * ∫ x in D, ‖(grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖ *
          ‖(grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖ := integral_const_mul _ _
    _ ≤ B * (‖w‖ * ‖z‖) := mul_le_mul_of_nonneg_left h_holder hB
    _ = B * ‖w‖ * ‖z‖ := by ring

private def aWeight {d s : ℕ} (ψ : Fin s → (Fin d → ℝ) → ℝ)
    (v : Finset (Fin s)) (y : Fin s → ℝ) (x : Fin d → ℝ) : ℝ :=
  (∏ j ∈ v, ψ j x) * lognormalDiffusivity ψ y x

private lemma aestronglyMeasurable_aWeight {d s : ℕ} {D : Set (Fin d → ℝ)}
    {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    (v : Finset (Fin s)) (y : Fin s → ℝ) :
    AEStronglyMeasurable (aWeight ψ v y) (volume.restrict D) := by
  classical
  have hprod : AEStronglyMeasurable (fun x ↦ ∏ j ∈ v, ψ j x) (volume.restrict D) := by
    induction v using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact aestronglyMeasurable_const
    | insert a s ha ih => simp_rw [Finset.prod_insert ha]; exact (hψ_meas a).mul ih
  exact hprod.mul (aestronglyMeasurable_lognormalDiffusivity hψ_meas y)

private lemma aWeight_bound {d s : ℕ} {D : Set (Fin d → ℝ)}
    {ψ : Fin s → (Fin d → ℝ) → ℝ} {b : Fin s → ℝ}
    (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (v : Finset (Fin s)) (y : Fin s → ℝ) {x : Fin d → ℝ} (hx : x ∈ D) :
    |aWeight ψ v y x| ≤ (∏ j ∈ v, b j) * Real.exp (∑ j : Fin s, |y j| * b j) := by
  rw [aWeight, abs_mul, Finset.abs_prod]
  exact mul_le_mul (prod_le_prod_of_nonneg' v (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hψ_bd j x hx)
    (lognormalDiffusivity_upper_bound hψ_bd y hx) (abs_nonneg _)
    (Finset.prod_nonneg fun j _ ↦ (abs_nonneg (ψ j x)).trans (hψ_bd j x hx))

private lemma integrable_aWeight_inner {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hD : MeasurableSet D)
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (v : Finset (Fin s)) (y : Fin s → ℝ) (w z : V) :
    Integrable (fun x ↦ aWeight ψ v y x *
      inner ℝ ((grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
        ((grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)) (volume.restrict D) :=
  integrable_weighted_inner' hD grad (aestronglyMeasurable_aWeight hψ_meas v y)
    ((∏ j ∈ v, b j) * Real.exp (∑ j : Fin s, |y j| * b j)) (fun _ hx ↦ aWeight_bound hψ_bd v y hx)
    w z

private def lognormalDerivBilin {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hD : MeasurableSet D)
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (v : Finset (Fin s)) (y : Fin s → ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  ellipticBilinForm grad hgrad (aWeight ψ v y) (aestronglyMeasurable_aWeight hψ_meas v y)
    ((ae_restrict_mem hD).mono fun _ hx ↦ aWeight_bound hψ_bd v y hx)

private lemma isCoercive_lognormalDerivBilin {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hD : MeasurableSet D)
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j) (y : Fin s → ℝ) :
    IsCoercive (lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd ∅ y) :=
  isCoercive_ellipticBilinForm grad hgrad (aWeight ψ ∅ y)
    (aestronglyMeasurable_aWeight hψ_meas ∅ y) (Real.exp_pos _)
    ((ae_restrict_mem hD).mono fun _ hx ↦ by
      simpa [aWeight] using lognormalDiffusivity_lower_bound hψ_bd y hx)
    ((ae_restrict_mem hD).mono fun _ hx ↦ aWeight_bound hψ_bd ∅ y hx)

private lemma coercivity_lognormalDerivBilin_lower {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hD : MeasurableSet D)
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (y : Fin s → ℝ) (z : V) :
    Real.exp (-∑ j : Fin s, |y j| * b j) * ‖z‖ * ‖z‖ ≤
      lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd ∅ y z z := by
  rw [lognormalDerivBilin, ellipticBilinForm_apply]
  have hnorm_sq : ‖z‖ ^ 2 =
      ∫ x in D, ‖(grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖ ^ 2 := by
    rw [← hgrad z, Lp.norm_def]
    have he := (Lp.memLp (grad z)).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at he
    rw [he, ENNReal.toReal_ofReal (by positivity),
      ← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    norm_num
  rw [show Real.exp (-∑ j : Fin s, |y j| * b j) * ‖z‖ * ‖z‖ =
      Real.exp (-∑ j : Fin s, |y j| * b j) * ‖z‖ ^ 2 by ring, hnorm_sq, ← integral_const_mul]
  refine integral_mono_ae (((Lp.memLp (grad z)).integrable_norm_pow (by norm_num)).const_mul _)
    (integrable_aWeight_inner hD grad hψ_meas hψ_bd ∅ y z z) ?_
  filter_upwards [ae_restrict_mem hD] with x hx
  rw [real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right
    (by simpa [aWeight] using lognormalDiffusivity_lower_bound hψ_bd y hx) (sq_nonneg _)

private lemma coercivity_update_le {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hD : MeasurableSet D)
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (y : Fin s → ℝ) (i : Fin s) {h : ℝ} (hh : |h| ≤ 1) (z : V) :
    Real.exp (-∑ j : Fin s, (|y j| + 1) * b j) * ‖z‖ * ‖z‖ ≤
      lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd ∅ (Function.update y i (y i + h)) z z := by
  let y' := Function.update y i (y i + h)
  have hy'bd : ∑ j : Fin s, |y' j| * b j ≤ ∑ j : Fin s, (|y j| + 1) * b j := by
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hb j)
    by_cases hj : j = i
    · subst hj; simp only [y', Function.update_self]; linarith [abs_add_le (y j) h, hh]
    · simp only [y', Function.update_of_ne hj]; linarith
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg hy'bd)) (norm_nonneg _)) (norm_nonneg _)).trans
    (coercivity_lognormalDerivBilin_lower hD grad hgrad hψ_meas hψ_bd y' z)

private def lognormalEnergyNorm {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hD : MeasurableSet D)
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (y : Fin s → ℝ) (w : V) : ℝ :=
  Real.sqrt (lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd ∅ y w w)

private lemma lognormalEnergyNorm_nonneg {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hD : MeasurableSet D)
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (y : Fin s → ℝ) (w : V) : 0 ≤ lognormalEnergyNorm hD grad hgrad hψ_meas hψ_bd y w :=
  Real.sqrt_nonneg _

private lemma lognormalEnergyNorm_sq {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hD : MeasurableSet D)
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (y : Fin s → ℝ) (w : V) :
    (lognormalEnergyNorm hD grad hgrad hψ_meas hψ_bd y w) ^ 2 =
      lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd ∅ y w w :=
  Real.sq_sqrt ((isCoercive_lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd y).apply_self_nonneg w)

private lemma norm_le_exp_half_mul_lognormalEnergyNorm {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hD : MeasurableSet D)
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (y : Fin s → ℝ) (w : V) :
    ‖w‖ ≤ Real.exp ((1 / 2 : ℝ) * ∑ j : Fin s, |y j| * b j) *
      lognormalEnergyNorm hD grad hgrad hψ_meas hψ_bd y w := by
  have hcoerc := coercivity_lognormalDerivBilin_lower hD grad hgrad hψ_meas hψ_bd y w
  have hsq : (Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin s, |y j| * b j) * ‖w‖) ^ 2 ≤
      (lognormalEnergyNorm hD grad hgrad hψ_meas hψ_bd y w) ^ 2 := by
    rw [lognormalEnergyNorm_sq, mul_pow, ← Real.exp_nat_mul]
    rw [show (2 : ℕ) * (-(1 / 2 : ℝ) * ∑ j : Fin s, |y j| * b j) = -∑ j : Fin s, |y j| * b j by
      push_cast; ring]
    linarith [hcoerc]
  have hle := le_of_sq_le_sq hsq (lognormalEnergyNorm_nonneg hD grad hgrad hψ_meas hψ_bd y w)
  have hmul := mul_le_mul_of_nonneg_left hle
    (Real.exp_pos ((1 / 2 : ℝ) * ∑ j : Fin s, |y j| * b j)).le
  rwa [← mul_assoc, ← Real.exp_add,
    show (1 / 2 : ℝ) * ∑ j : Fin s, |y j| * b j + -(1 / 2 : ℝ) * ∑ j : Fin s, |y j| * b j = 0 by
      ring, Real.exp_zero, one_mul] at hmul

private lemma memLp_sqrt_diffusivity_mul_grad {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hD : MeasurableSet D)
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (y : Fin s → ℝ) (w : V) :
    MemLp (fun x ↦ Real.sqrt (lognormalDiffusivity ψ y x) *
      ‖(grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖) 2 (volume.restrict D) := by
  have hsqrt_meas : AEStronglyMeasurable (fun x ↦ Real.sqrt (lognormalDiffusivity ψ y x))
      (volume.restrict D) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (aestronglyMeasurable_lognormalDiffusivity hψ_meas y)
  refine ((Lp.memLp (grad w)).norm.const_mul
    (Real.sqrt (Real.exp (∑ j : Fin s, |y j| * b j)))).mono
    (hsqrt_meas.mul (Lp.aestronglyMeasurable (grad w)).norm) ?_
  filter_upwards [ae_restrict_mem hD] with x hx
  have hxbd : Real.sqrt (lognormalDiffusivity ψ y x) ≤
      Real.sqrt (Real.exp (∑ j : Fin s, |y j| * b j)) :=
    Real.sqrt_le_sqrt ((le_abs_self _).trans (lognormalDiffusivity_upper_bound hψ_bd y hx))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right hxbd (norm_nonneg _)

private lemma abs_lognormalDerivBilin_le {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hD : MeasurableSet D)
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (v : Finset (Fin s)) (y : Fin s → ℝ) (w z : V) :
    |lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd v y w z| ≤
      (∏ j ∈ v, b j) * lognormalEnergyNorm hD grad hgrad hψ_meas hψ_bd y w *
        lognormalEnergyNorm hD grad hgrad hψ_meas hψ_bd y z := by
  let μ := volume.restrict D
  let ew : (Fin d → ℝ) → ℝ := fun x ↦
    Real.sqrt (lognormalDiffusivity ψ y x) *
      ‖(grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖
  let ez : (Fin d → ℝ) → ℝ := fun x ↦
    Real.sqrt (lognormalDiffusivity ψ y x) *
      ‖(grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖
  have hew_mem := memLp_sqrt_diffusivity_mul_grad hD grad hψ_meas hψ_bd y w
  have hez_mem := memLp_sqrt_diffusivity_mul_grad hD grad hψ_meas hψ_bd y z
  have hholder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hew_mem) (by simpa using hez_mem)
  have h_norm : ∀ (u' : V) (eu : (Fin d → ℝ) → ℝ),
      (∀ x, eu x = Real.sqrt (lognormalDiffusivity ψ y x) *
        ‖(grad u' : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖) →
      (∫ x in D, ‖eu x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
        lognormalEnergyNorm hD grad hgrad hψ_meas hψ_bd y u' := fun u' eu heu ↦ by
    have heq : (∫ x in D, ‖eu x‖ ^ (2 : ℝ)) =
        lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd ∅ y u' u' := by
      rw [lognormalDerivBilin, ellipticBilinForm_apply]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [heu x, aWeight, Finset.prod_empty, one_mul, real_inner_self_eq_norm_sq,
        Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow]
      rw [Real.sq_sqrt (by rw [lognormalDiffusivity_def]; exact (Real.exp_pos _).le)]
    rw [heq, lognormalEnergyNorm, Real.sqrt_eq_rpow]
  have hint_prod : Integrable (fun x ↦ ew x * ez x) μ :=
    (hew_mem.norm.integrable_mul hez_mem.norm).mono'
      (hew_mem.aestronglyMeasurable.mul hez_mem.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        change |ew x * ez x| ≤ ‖ew x‖ * ‖ez x‖; rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs])
  have h_dom : ∀ᵐ x ∂μ, ‖aWeight ψ v y x * inner ℝ
        ((grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
        ((grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)‖ ≤
      (∏ j ∈ v, b j) * (ew x * ez x) := by
    filter_upwards [ae_restrict_mem hD] with x hx
    rw [Real.norm_eq_abs, abs_mul, aWeight, abs_mul, Finset.abs_prod]
    have ha_pos : 0 ≤ lognormalDiffusivity ψ y x := by
      rw [lognormalDiffusivity_def]; exact (Real.exp_pos _).le
    rw [abs_of_nonneg ha_pos]
    have hsq_eq : lognormalDiffusivity ψ y x *
          (‖(grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖ *
            ‖(grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖) = ew x * ez x := by
      dsimp only [ew, ez]
      calc lognormalDiffusivity ψ y x * _
          = (Real.sqrt (lognormalDiffusivity ψ y x) *
              Real.sqrt (lognormalDiffusivity ψ y x)) * _ := by rw [Real.mul_self_sqrt ha_pos]
        _ = _ := by ring
    calc (∏ j ∈ v, |ψ j x|) * lognormalDiffusivity ψ y x *
            |inner ℝ ((grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
              ((grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)|
        ≤ (∏ j ∈ v, b j) * (lognormalDiffusivity ψ y x *
            (‖(grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖ *
              ‖(grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖)) := by
          rw [mul_assoc]
          exact mul_le_mul
            (prod_le_prod_of_nonneg' v (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hψ_bd j x hx)
            (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) ha_pos)
            (mul_nonneg ha_pos (abs_nonneg _)) (Finset.prod_nonneg fun j _ ↦ hb j)
      _ = (∏ j ∈ v, b j) * (ew x * ez x) := by rw [hsq_eq]
  have hnorm_ew_ez : (∫ x in D, ‖ew x‖ * ‖ez x‖) = ∫ x in D, ew x * ez x :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      change ‖ew x‖ * ‖ez x‖ = ew x * ez x
      rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
        Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))])
  rw [lognormalDerivBilin, ellipticBilinForm_apply]
  calc |∫ x in D, aWeight ψ v y x * inner ℝ ((grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
          ((grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)|
      = ‖∫ x in D, aWeight ψ v y x * inner ℝ ((grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
          ((grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in D, ‖aWeight ψ v y x * inner ℝ ((grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
          ((grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in D, (∏ j ∈ v, b j) * (ew x * ez x) :=
        integral_mono_ae (integrable_aWeight_inner hD grad hψ_meas hψ_bd v y w z).norm
          (hint_prod.const_mul _) h_dom
    _ = (∏ j ∈ v, b j) * ∫ x in D, ew x * ez x := integral_const_mul _ _
    _ = (∏ j ∈ v, b j) * ∫ x in D, ‖ew x‖ * ‖ez x‖ := by rw [hnorm_ew_ez]
    _ ≤ (∏ j ∈ v, b j) *
          ((∫ x in D, ‖ew x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
            (∫ x in D, ‖ez x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hholder (Finset.prod_nonneg fun j _ ↦ hb j)
    _ = (∏ j ∈ v, b j) * lognormalEnergyNorm hD grad hgrad hψ_meas hψ_bd y w *
          lognormalEnergyNorm hD grad hgrad hψ_meas hψ_bd y z := by
        rw [h_norm w ew (fun _ ↦ rfl), h_norm z ez (fun _ ↦ rfl)]; ring

private def lognormalWeakSolutionDeriv {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (hD : MeasurableSet D) (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (F : StrongDual ℝ V) (u : Finset (Fin s)) (y : Fin s → ℝ) : V :=
  if _hu : u = ∅ then lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd y F
  else
    let rhs : StrongDual ℝ V :=
      - ∑ v ∈ (u.powerset.erase ∅).attach,
          (lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd v.1 y)
            (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F (u \ v.1) y)
    (isCoercive_lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd y).solutionOfFunctional rhs
termination_by u.card
decreasing_by
  have hv := Finset.mem_erase.mp v.2
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hv.2)]
  exact Nat.sub_lt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ‹_›))
    (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hv.1))

private lemma lognormalWeakSolutionDeriv_empty {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (hD : MeasurableSet D) (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (F : StrongDual ℝ V) (y : Fin s → ℝ) :
    lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F ∅ y =
      lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd y F := by
  rw [lognormalWeakSolutionDeriv]; simp

private lemma lognormalDerivBilin_empty_sol_eq {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (hD : MeasurableSet D) (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (F : StrongDual ℝ V) (y : Fin s → ℝ) (z : V) :
    lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd ∅ y
        (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd y F) z = F z := by
  rw [lognormalDerivBilin, ellipticBilinForm_apply]
  have heq : (∫ x in D, aWeight ψ ∅ y x *
      inner ℝ ((grad (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd y F) :
          (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
        ((grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)) =
      ∫ x in D, lognormalDiffusivity ψ y x *
        inner ℝ ((grad (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd y F) :
            (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
          ((grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by simp [aWeight])
  rw [heq]
  exact ellipticBilinForm_ellipticWeakSolution grad hgrad (lognormalDiffusivity ψ y)
    (aestronglyMeasurable_lognormalDiffusivity hψ_meas y) (Real.exp_pos _)
    ((ae_restrict_mem hD).mono fun _ hx ↦ lognormalDiffusivity_lower_bound hψ_bd y hx)
    ((ae_restrict_mem hD).mono fun _ hx ↦ lognormalDiffusivity_upper_bound hψ_bd y hx) F z

private lemma lognormalDerivBilin_lognormalWeakSolutionDeriv_eq {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (hD : MeasurableSet D) (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (F : StrongDual ℝ V) {u : Finset (Fin s)} (hu : u.Nonempty) (y : Fin s → ℝ) (z : V) :
    lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd ∅ y
        (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F u y) z =
      - ∑ v ∈ u.powerset.erase ∅, lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd v y
          (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F (u \ v) y) z := by
  conv_lhs => rw [lognormalWeakSolutionDeriv]
  rw [dite_eq_right_of_eq_false (eq_false hu.ne_empty), IsCoercive.apply_solutionOfFunctional_eq]
  simp only [neg_apply, FunLike.coe_sum, Finset.sum_apply]
  congr 1
  exact Finset.sum_attach (u.powerset.erase ∅) fun v ↦
    lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd v y
      (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F (u \ v) y) z

private lemma lognormalEnergyNorm_deriv_empty_le {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (hD : MeasurableSet D) (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (F : StrongDual ℝ V) (y : Fin s → ℝ) :
    lognormalEnergyNorm hD grad hgrad hψ_meas hψ_bd y
        (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F ∅ y) ≤
      ‖F‖ * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin s, |y j| * b j) := by
  set u₀ := lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F ∅ y
  set E := lognormalEnergyNorm hD grad hgrad hψ_meas hψ_bd y u₀
  rcases eq_or_lt_of_le (lognormalEnergyNorm_nonneg hD grad hgrad hψ_meas hψ_bd y u₀) with
    h0 | hpos
  · change 0 = E at h0; rw [← h0]; exact mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  · have hvar : E ^ 2 = F u₀ := by
      dsimp only [E, u₀]; rw [lognormalEnergyNorm_sq, lognormalWeakSolutionDeriv_empty]
      exact lognormalDerivBilin_empty_sol_eq hD grad hgrad hψ_meas hψ_bd F y _
    have hle : E ^ 2 ≤ ‖F‖ * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin s, |y j| * b j) * E := by
      calc E ^ 2 = F u₀ := hvar
        _ ≤ |F u₀| := le_abs_self _
        _ ≤ ‖F‖ * ‖u₀‖ := F.le_opNorm u₀
        _ ≤ ‖F‖ * (Real.exp ((1 / 2 : ℝ) * ∑ j : Fin s, |y j| * b j) * E) :=
          mul_le_mul_of_nonneg_left
            (norm_le_exp_half_mul_lognormalEnergyNorm hD grad hgrad hψ_meas hψ_bd y u₀)
            (norm_nonneg _)
        _ = ‖F‖ * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin s, |y j| * b j) * E := by ring
    exact (mul_le_mul_iff_left₀ hpos).mp (by nlinarith [sq E])

private lemma lognormalEnergyNorm_deriv_le {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (hD : MeasurableSet D) (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (F : StrongDual ℝ V) (u : Finset (Fin s)) (y : Fin s → ℝ) :
    lognormalEnergyNorm hD grad hgrad hψ_meas hψ_bd y
        (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F u y) ≤
      ((u.card.factorial : ℝ) / (Real.log 2) ^ u.card) * (∏ j ∈ u, b j) *
        (‖F‖ * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin s, |y j| * b j)) := by
  let Dfn : Finset (Fin s) → ℝ := fun u' ↦
    lognormalEnergyNorm hD grad hgrad hψ_meas hψ_bd y
      (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F u' y)
  have hrec : ∀ u' : Finset (Fin s), u'.Nonempty →
      Dfn u' ≤ ∑ v ∈ u'.powerset.erase ∅, (∏ j ∈ v, b j) * Dfn (u' \ v) := fun u' hu' ↦ by
    rcases eq_or_lt_of_le (lognormalEnergyNorm_nonneg hD grad hgrad hψ_meas hψ_bd y
        (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F u' y)) with h0 | hpos
    · change 0 = Dfn u' at h0; rw [← h0]
      exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (Finset.prod_nonneg fun j _ ↦ hb j)
        (lognormalEnergyNorm_nonneg hD grad hgrad hψ_meas hψ_bd y _)
    · have hsq : (Dfn u') ^ 2 ≤
          (∑ v ∈ u'.powerset.erase ∅, (∏ j ∈ v, b j) * Dfn (u' \ v)) * Dfn u' := by
        dsimp only [Dfn]
        rw [lognormalEnergyNorm_sq,
          lognormalDerivBilin_lognormalWeakSolutionDeriv_eq hD grad hgrad hψ_meas hψ_bd F hu' y]
        calc - ∑ v ∈ u'.powerset.erase ∅, lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd v y
                (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F (u' \ v) y)
                (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F u' y)
            ≤ |∑ v ∈ u'.powerset.erase ∅, lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd v y
                (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F (u' \ v) y)
                (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F u' y)| := neg_le_abs _
          _ ≤ ∑ v ∈ u'.powerset.erase ∅, |lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd v y
                (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F (u' \ v) y)
                (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F u' y)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ v ∈ u'.powerset.erase ∅, ((∏ j ∈ v, b j) * Dfn (u' \ v) * Dfn u') :=
              Finset.sum_le_sum fun v _ ↦ abs_lognormalDerivBilin_le hD grad hgrad hψ_meas hb hψ_bd
                v y _ _
          _ = (∑ v ∈ u'.powerset.erase ∅, (∏ j ∈ v, b j) * Dfn (u' \ v)) * Dfn u' := by
              rw [Finset.sum_mul]
      exact (mul_le_mul_iff_left₀ hpos).mp (by nlinarith [sq (Dfn u')])
  exact (factorial_logTwo_bound_of_submultiplicative_rec
      (lognormalEnergyNorm_nonneg hD grad hgrad hψ_meas hψ_bd y _) hb hrec u).trans
    (mul_le_mul_of_nonneg_left (lognormalEnergyNorm_deriv_empty_le hD grad hgrad hψ_meas hψ_bd F y)
      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.log_pos one_lt_two).le _))
        (Finset.prod_nonneg fun j _ ↦ hb j)))

private lemma norm_lognormalDerivBilin_op_le {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hD : MeasurableSet D)
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (v : Finset (Fin s)) (y : Fin s → ℝ) (w z : V) :
    |lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd v y w z| ≤
      ((∏ j ∈ v, b j) * Real.exp (∑ j : Fin s, |y j| * b j)) * ‖w‖ * ‖z‖ := by
  rw [lognormalDerivBilin, ellipticBilinForm_apply]
  exact abs_integral_weight_inner_le hD grad hgrad (aestronglyMeasurable_aWeight hψ_meas v y)
    (mul_nonneg (Finset.prod_nonneg fun j _ ↦ hb j) (Real.exp_pos _).le)
    (fun x hx ↦ aWeight_bound hψ_bd v y hx) w z

private lemma sum_update_psi {d s : ℕ} (ψ : Fin s → (Fin d → ℝ) → ℝ)
    (y : Fin s → ℝ) (i : Fin s) (h : ℝ) (x : Fin d → ℝ) :
    (∑ j : Fin s, Function.update y i (y i + h) j * ψ j x) =
      (∑ j : Fin s, y j * ψ j x) + h * ψ i x := by
  have hupd : ∀ j : Fin s, Function.update y i (y i + h) j * ψ j x =
      y j * ψ j x + (if j = i then h * ψ i x else 0) := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp [add_mul]
    · simp [hj]
  simp_rw [hupd, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']

private lemma norm_lognormalDerivBilin_sub_le {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hD : MeasurableSet D)
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (v : Finset (Fin s)) (y : Fin s → ℝ) (i : Fin s) (h : ℝ) (w z : V) :
    |(lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd v (Function.update y i (y i + h)) w z -
        lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd v y w z)| ≤
      ((∏ j ∈ v, b j) * Real.exp (∑ j : Fin s, |y j| * b j) *
          (|h| * b i * Real.exp (|h| * b i))) * ‖w‖ * ‖z‖ := by
  let y' := Function.update y i (y i + h)
  let B := (∏ j ∈ v, b j) * Real.exp (∑ j : Fin s, |y j| * b j) *
    (|h| * b i * Real.exp (|h| * b i))
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ ↦ hb j)
    (Real.exp_pos _).le) (mul_nonneg (mul_nonneg (abs_nonneg _) (hb i)) (Real.exp_pos _).le)
  have hint := integrable_aWeight_inner hD grad hψ_meas hψ_bd v
  rw [lognormalDerivBilin, lognormalDerivBilin, ellipticBilinForm_apply, ellipticBilinForm_apply,
    ← integral_sub (hint y' w z) (hint y w z),
    show (∫ x in D, (aWeight ψ v y' x * inner ℝ
        ((grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
        ((grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x) -
      aWeight ψ v y x * inner ℝ ((grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
        ((grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x))) =
      ∫ x in D, (aWeight ψ v y' x - aWeight ψ v y x) * inner ℝ
        ((grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
        ((grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x) from
      integral_congr_ae (ae_of_all _ fun x ↦ by ring)]
  refine abs_integral_weight_inner_le hD grad hgrad
    ((aestronglyMeasurable_aWeight hψ_meas v y').sub (aestronglyMeasurable_aWeight hψ_meas v y))
    hB_nn (fun x hx ↦ ?_) w z
  have hdiff : aWeight ψ v y' x - aWeight ψ v y x =
      aWeight ψ v y x * (Real.exp (h * ψ i x) - 1) := by
    simp only [aWeight, lognormalDiffusivity_def]; rw [sum_update_psi, Real.exp_add]; ring
  change |aWeight ψ v y' x - aWeight ψ v y x| ≤ _
  rw [hdiff, abs_mul]
  have h3 : |h * ψ i x| ≤ |h| * b i := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hψ_bd i x hx) (abs_nonneg _)
  exact mul_le_mul (aWeight_bound hψ_bd v y hx)
    ((abs_exp_sub_one_le _).trans (mul_le_mul h3 (Real.exp_le_exp.mpr h3)
      (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (hb i))))
    (abs_nonneg _) (mul_nonneg (Finset.prod_nonneg fun j _ ↦ hb j) (Real.exp_pos _).le)

private lemma norm_lognormalDerivBilin_taylor_le {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hD : MeasurableSet D)
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    {v : Finset (Fin s)} {i : Fin s} (hiv : i ∉ v) (y : Fin s → ℝ) (h : ℝ) (w z : V) :
    |(lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd v (Function.update y i (y i + h)) w z -
        lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd v y w z -
        h * lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd (insert i v) y w z)| ≤
      ((∏ j ∈ v, b j) * Real.exp (∑ j : Fin s, |y j| * b j) *
          ((h * b i) ^ 2 * Real.exp (|h| * b i))) * ‖w‖ * ‖z‖ := by
  let y' := Function.update y i (y i + h)
  let B := (∏ j ∈ v, b j) * Real.exp (∑ j : Fin s, |y j| * b j) *
    ((h * b i) ^ 2 * Real.exp (|h| * b i))
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ ↦ hb j)
    (Real.exp_pos _).le) (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hint := integrable_aWeight_inner hD grad hψ_meas hψ_bd
  have hdiff_ab : Integrable (fun x ↦
      aWeight ψ v y' x * inner ℝ ((grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
        ((grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x) -
      aWeight ψ v y x * inner ℝ ((grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
        ((grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)) (volume.restrict D) :=
    (hint v y' w z).sub (hint v y w z)
  have hdiff_int : (lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd v y' w z -
      lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd v y w z -
      h * lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd (insert i v) y w z) =
      ∫ x in D, (aWeight ψ v y' x - aWeight ψ v y x - h * aWeight ψ (insert i v) y x) *
        inner ℝ ((grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
          ((grad z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x) := by
    rw [lognormalDerivBilin, lognormalDerivBilin, lognormalDerivBilin,
      ellipticBilinForm_apply, ellipticBilinForm_apply, ellipticBilinForm_apply,
      ← integral_sub (hint v y' w z) (hint v y w z), ← integral_const_mul,
      ← integral_sub hdiff_ab ((hint (insert i v) y w z).const_mul h)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
  rw [hdiff_int]
  refine abs_integral_weight_inner_le hD grad hgrad
    (((aestronglyMeasurable_aWeight hψ_meas v y').sub
        (aestronglyMeasurable_aWeight hψ_meas v y)).sub
      ((aestronglyMeasurable_aWeight hψ_meas (insert i v) y).const_mul h))
    hB_nn (fun x hx ↦ ?_) w z
  have hdiff : aWeight ψ v y' x - aWeight ψ v y x - h * aWeight ψ (insert i v) y x =
      aWeight ψ v y x * (Real.exp (h * ψ i x) - 1 - h * ψ i x) := by
    simp only [aWeight, Finset.prod_insert hiv, lognormalDiffusivity_def]
    rw [sum_update_psi, Real.exp_add]; ring
  change |aWeight ψ v y' x - aWeight ψ v y x - h * aWeight ψ (insert i v) y x| ≤ _
  rw [hdiff, abs_mul]
  have h3 : |h * ψ i x| ≤ |h| * b i := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hψ_bd i x hx) (abs_nonneg _)
  have hsq : (h * ψ i x) ^ 2 ≤ (h * b i) ^ 2 := by
    rw [← sq_abs (h * ψ i x), ← sq_abs (h * b i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h3.trans (by rw [abs_mul, abs_of_nonneg (hb i)])) 2
  exact mul_le_mul (aWeight_bound hψ_bd v y hx)
    ((abs_exp_sub_one_sub_le _).trans (mul_le_mul hsq (Real.exp_le_exp.mpr h3)
      (Real.exp_pos _).le (sq_nonneg _)))
    (abs_nonneg _) (mul_nonneg (Finset.prod_nonneg fun j _ ↦ hb j) (Real.exp_pos _).le)

private lemma sum_powerset_erase_insert {s : ℕ} {i : Fin s} {w : Finset (Fin s)} (hiw : i ∉ w)
    {M : Type*} [AddCommMonoid M] (f : Finset (Fin s) → M) :
    (∑ v ∈ (insert i w).powerset.erase ∅, f v) =
      f {i} + (∑ v ∈ w.powerset.erase ∅, f v) +
        (∑ v ∈ w.powerset.erase ∅, f (insert i v)) := by
  classical
  let S₁ := w.powerset.erase ∅
  let S₃ := S₁.image (insert i)
  have hpart : (insert i w).powerset.erase ∅ = insert {i} (S₁ ∪ S₃) := by
    ext v
    simp only [S₁, S₃, Finset.mem_erase, Finset.mem_powerset, Finset.mem_insert,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hvne, hvsub⟩
      by_cases hiv : i ∈ v
      · by_cases hveq : v = {i}; · exact Or.inl hveq
        right; right
        refine ⟨v.erase i, ⟨fun h0 ↦ hveq ?_, fun x hx ↦ ?_⟩, Finset.insert_erase hiv⟩
        · ext x; simp only [Finset.mem_singleton]
          exact ⟨fun hxv ↦ by_contra fun hxi ↦ by
            have := Finset.mem_erase.mpr ⟨hxi, hxv⟩; rw [h0] at this; simp at this,
            by rintro rfl; exact hiv⟩
        · have hxv := Finset.mem_erase.mp hx
          exact (Finset.mem_insert.mp (hvsub hxv.2)).resolve_left hxv.1
      · exact Or.inr (Or.inl ⟨hvne, fun x hx ↦
          (Finset.mem_insert.mp (hvsub hx)).resolve_left (fun h ↦ hiv (h ▸ hx))⟩)
    · rintro (rfl | ⟨hvne, hvsub⟩ | ⟨v', ⟨_, hvsub⟩, rfl⟩)
      · exact ⟨Finset.singleton_ne_empty i,
          Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i w)⟩
      · exact ⟨hvne, hvsub.trans (Finset.subset_insert i w)⟩
      · exact ⟨Finset.insert_ne_empty i v', Finset.insert_subset_insert i hvsub⟩
  have hdisj13 : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun v hv1 hv3 ↦ by
    rcases Finset.mem_image.mp hv3 with ⟨v', _, rfl⟩
    exact hiw ((Finset.mem_powerset.mp (Finset.mem_erase.mp hv1).2) (Finset.mem_insert_self i v'))
  have hnot_mem : {i} ∉ S₁ ∪ S₃ := by
    rw [Finset.mem_union, not_or]
    refine ⟨fun h1 ↦ hiw ((Finset.mem_powerset.mp (Finset.mem_erase.mp h1).2)
        (Finset.mem_singleton_self i)), fun h3 ↦ ?_⟩
    rcases Finset.mem_image.mp h3 with ⟨v', hv', heq⟩
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hv').1
    have hx_in : x ∈ insert i v' := Finset.mem_insert_of_mem hx
    rw [heq, Finset.mem_singleton] at hx_in; subst hx_in
    exact hiw ((Finset.mem_powerset.mp (Finset.mem_erase.mp hv').2) hx)
  have hinj : Set.InjOn (insert i) (S₁ : Set (Finset (Fin s))) := fun a ha b hb hab ↦ by
    have hia : i ∉ a := fun h ↦ hiw ((Finset.mem_powerset.mp (Finset.mem_erase.mp ha).2) h)
    have hib : i ∉ b := fun h ↦ hiw ((Finset.mem_powerset.mp (Finset.mem_erase.mp hb).2) h)
    simpa [Finset.erase_insert hia, Finset.erase_insert hib] using congrArg (fun t ↦ t.erase i) hab
  rw [hpart, Finset.sum_insert hnot_mem, Finset.sum_union hdisj13, Finset.sum_image hinj]; abel

private lemma tendsto_slope_of_errFn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (v₀ v : E) (errFn : ℝ → ℝ) (herr_nn : ∀ h : ℝ, 0 ≤ errFn h)
    (herr_tend : Filter.Tendsto errFn (𝓝[≠] 0) (𝓝 0))
    (hbound : ∀ h : ℝ, h ≠ 0 → |h| ≤ 1 → ‖h⁻¹ • (g h - v₀) - v‖ ≤ errFn h) :
    Filter.Tendsto (fun h : ℝ ↦ h⁻¹ • (g h - v₀)) (𝓝[≠] 0) (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp herr_tend ε hε).and self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with h ⟨hh_lim, hh_ne⟩ hh_ball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh_ball
  rw [dist_zero_right, Real.norm_of_nonneg (herr_nn h)] at hh_lim
  rw [dist_eq_norm]
  exact (hbound h hh_ne hh_ball.le).trans_lt hh_lim

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) (𝓝[≠] 0) (𝓝 0)) :
    Filter.Tendsto (fun h ↦ ∑ i ∈ s, f i h) (𝓝[≠] 0) (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hadd := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simp only [add_zero] at hadd; exact hadd

private lemma hasDerivAt_lognormalWeakSolutionDeriv {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (hD : MeasurableSet D) (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j) (F : StrongDual ℝ V) :
    ∀ (n : ℕ) (w : Finset (Fin s)), w.card ≤ n → ∀ i ∉ w, ∀ y : Fin s → ℝ,
      HasDerivAt (fun t : ℝ ↦
          lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F w (Function.update y i t))
        (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F (insert i w) y) (y i) := by
  let B := lognormalDerivBilin hD grad hgrad hψ_meas hψ_bd
  let uD := lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F
  intro n
  induction n with
  | zero =>
    intro w hw i hiw y
    have hw_empty : w = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hw)
    subst hw_empty
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [Function.update_eq_self]
    have hbi : 0 ≤ b i := hb i
    let c₀ : ℝ := Real.exp (-∑ j : Fin s, (|y j| + 1) * b j)
    have hc₀ : 0 < c₀ := Real.exp_pos _
    let C₁ : ℝ := Real.exp (∑ j : Fin s, |y j| * b j) * (b i) ^ 2 * Real.exp (b i) * ‖uD ∅ y‖ +
      Real.exp (∑ j : Fin s, |y j| * b j) * b i * Real.exp (b i) * ‖uD {i} y‖
    have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
    have hlim : Filter.Tendsto (fun h : ℝ ↦ c₀⁻¹ * (C₁ * |h|)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun h : ℝ ↦ c₀⁻¹ * (C₁ * |h|)) :=
        continuous_const.mul (continuous_const.mul continuous_abs)
      simpa using hc.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_slope_of_errFn (fun h ↦ uD ∅ (Function.update y i (y i + h))) (uD ∅ y)
      (uD {i} y) (fun h ↦ c₀⁻¹ * (C₁ * |h|))
      (fun h ↦ mul_nonneg (inv_nonneg.mpr hc₀.le) (mul_nonneg hC₁_nn (abs_nonneg h))) hlim
      fun h hh_ne hh_le ↦ ?_
    let y' := Function.update y i (y i + h)
    let z := h⁻¹ • (uD ∅ y' - uD ∅ y) - uD {i} y
    have hcoerc_z := coercivity_update_le hD grad hgrad hψ_meas hb hψ_bd y i hh_le z
    have hvar_y' : B ∅ y' (uD ∅ y') z = F z := by
      dsimp only [B, uD]; rw [lognormalWeakSolutionDeriv_empty]
      exact lognormalDerivBilin_empty_sol_eq hD grad hgrad hψ_meas hψ_bd F y' z
    have hvar_y : B ∅ y (uD ∅ y) z = F z := by
      dsimp only [B, uD]; rw [lognormalWeakSolutionDeriv_empty]
      exact lognormalDerivBilin_empty_sol_eq hD grad hgrad hψ_meas hψ_bd F y z
    have hvar_u1 : B ∅ y (uD {i} y) z = - B {i} y (uD ∅ y) z := by
      have hpow : ({i} : Finset (Fin s)).powerset.erase ∅ = {{i}} := by
        ext v; simp only [Finset.mem_erase, Finset.mem_powerset, Finset.subset_singleton_iff,
          Finset.mem_singleton]
        exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne, fun h ↦ ⟨by simp [h], Or.inr h⟩⟩
      have h := lognormalDerivBilin_lognormalWeakSolutionDeriv_eq hD grad hgrad hψ_meas hψ_bd F
        (Finset.singleton_nonempty i) y z
      rw [hpow, Finset.sum_singleton] at h; simpa [B, uD, Finset.sdiff_self] using h
    have hbilin_id : B ∅ y' z z =
        - h⁻¹ * (B ∅ y' (uD ∅ y) z - B ∅ y (uD ∅ y) z - h * B {i} y (uD ∅ y) z) -
        (B ∅ y' (uD {i} y) z - B ∅ y (uD {i} y) z) := by
      have hz_l : B ∅ y' z =
          h⁻¹ • B ∅ y' (uD ∅ y') - h⁻¹ • B ∅ y' (uD ∅ y) - B ∅ y' (uD {i} y) := by
        dsimp only [z]; rw [map_sub, map_smul, map_sub, smul_sub]
      rw [congrArg (fun f ↦ f z) hz_l]
      simp only [sub_apply, smul_apply, smul_eq_mul]
      rw [hvar_y', ← hvar_y, hvar_u1]
      field_simp [hh_ne]; ring
    have h1_bd := norm_lognormalDerivBilin_taylor_le hD grad hgrad hψ_meas hb hψ_bd
      (Finset.notMem_empty i) y h (uD ∅ y) z
    simp only [Finset.prod_empty, one_mul] at h1_bd
    rw [show insert i (∅ : Finset (Fin s)) = {i} from rfl] at h1_bd
    have h2_bd := norm_lognormalDerivBilin_sub_le hD grad hgrad hψ_meas hb hψ_bd ∅ y i h
      (uD {i} y) z
    simp only [Finset.prod_empty, one_mul] at h2_bd
    have hexp_h : Real.exp (|h| * b i) ≤ Real.exp (b i) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_left hbi hh_le)
    have h_rhs_bd : B ∅ y' z z ≤ (C₁ * |h|) * ‖z‖ := by
      have hh_abs : |h| ≠ 0 := abs_ne_zero.mpr hh_ne
      calc B ∅ y' z z ≤ |B ∅ y' z z| := le_abs_self _
        _ ≤ |-h⁻¹ * (B ∅ y' (uD ∅ y) z - B ∅ y (uD ∅ y) z - h * B {i} y (uD ∅ y) z)| +
              |B ∅ y' (uD {i} y) z - B ∅ y (uD {i} y) z| := by
            rw [hbilin_id]; exact abs_sub _ _
        _ = |h|⁻¹ * |B ∅ y' (uD ∅ y) z - B ∅ y (uD ∅ y) z - h * B {i} y (uD ∅ y) z| +
              |B ∅ y' (uD {i} y) z - B ∅ y (uD {i} y) z| := by rw [abs_mul, abs_neg, abs_inv]
        _ ≤ |h|⁻¹ * (Real.exp (∑ j : Fin s, |y j| * b j) *
                ((h * b i) ^ 2 * Real.exp (|h| * b i)) * ‖uD ∅ y‖ * ‖z‖) +
              (Real.exp (∑ j : Fin s, |y j| * b j) *
                (|h| * b i * Real.exp (|h| * b i)) * ‖uD {i} y‖ * ‖z‖) :=
            add_le_add (mul_le_mul_of_nonneg_left h1_bd (inv_nonneg.mpr (abs_nonneg _))) h2_bd
        _ ≤ |h|⁻¹ * (Real.exp (∑ j : Fin s, |y j| * b j) *
                ((h * b i) ^ 2 * Real.exp (b i)) * ‖uD ∅ y‖ * ‖z‖) +
              (Real.exp (∑ j : Fin s, |y j| * b j) *
                (|h| * b i * Real.exp (b i)) * ‖uD {i} y‖ * ‖z‖) := by gcongr
        _ = (C₁ * |h|) * ‖z‖ := by
            rw [mul_pow, ← sq_abs h]; dsimp only [C₁]; field_simp [hh_abs]
    have hfinal : c₀ * ‖z‖ ≤ C₁ * |h| := by
      rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hzpos
      · rw [← hz0, mul_zero]; exact mul_nonneg hC₁_nn (abs_nonneg _)
      · exact (mul_le_mul_iff_left₀ hzpos).mp (hcoerc_z.trans h_rhs_bd)
    have hmul := mul_le_mul_of_nonneg_left hfinal (inv_nonneg.mpr hc₀.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul] at hmul
  | succ m ih =>
    intro w hw i hiw y
    rcases w.eq_empty_or_nonempty with rfl | hw_ne
    · exact ih ∅ (Nat.zero_le _) i hiw y
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [Function.update_eq_self]
    have hbi : 0 ≤ b i := hb i
    let c₀ : ℝ := Real.exp (-∑ j : Fin s, (|y j| + 1) * b j)
    have hc₀ : 0 < c₀ := Real.exp_pos _
    let E₀ := Real.exp (∑ j : Fin s, |y j| * b j)
    have hE₀ : 0 ≤ E₀ := (Real.exp_pos _).le
    have h_ih_term : ∀ v ∈ w.powerset.erase ∅, Filter.Tendsto
          (fun h : ℝ ↦ h⁻¹ • (uD (w \ v) (Function.update y i (y i + h)) - uD (w \ v) y))
          (𝓝[≠] 0) (𝓝 (uD (insert i (w \ v)) y)) := fun v hv ↦ by
      have hv_er := Finset.mem_erase.mp hv
      have hcard : (w \ v).card ≤ m := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hv_er.2)]
        have hvp : 0 < v.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hv_er.1)
        omega
      have hder := ih (w \ v) hcard i (fun h ↦ hiw (Finset.sdiff_subset h)) y
      rw [hasDerivAt_iff_tendsto_slope_zero] at hder; simpa [uD] using hder
    let errFn : ℝ → ℝ := fun h ↦
      (E₀ * (|h| * (b i) ^ 2 * Real.exp (|h| * b i)) * ‖uD w y‖ +
        E₀ * (|h| * b i * Real.exp (|h| * b i)) * ‖uD (insert i w) y‖) +
      ∑ v ∈ w.powerset.erase ∅, (∏ j ∈ v, b j) * E₀ *
        ((|h| * b i * Real.exp (|h| * b i)) *
            ‖h⁻¹ • (uD (w \ v) (Function.update y i (y i + h)) - uD (w \ v) y)‖ +
          ‖h⁻¹ • (uD (w \ v) (Function.update y i (y i + h)) - uD (w \ v) y) -
            uD (insert i (w \ v)) y‖ +
          (|h| * (b i) ^ 2 * Real.exp (|h| * b i)) * ‖uD (w \ v) y‖)
    have herr_nn : ∀ h : ℝ, 0 ≤ errFn h := fun h ↦ by
      refine add_nonneg (by positivity) (Finset.sum_nonneg fun v _ ↦ ?_)
      have hbp := Finset.prod_nonneg fun j (_ : j ∈ v) ↦ hb j
      positivity
    have hcont1 : Continuous (fun h : ℝ ↦ |h| * b i * Real.exp (|h| * b i)) :=
      (continuous_abs.mul continuous_const).mul
        (Real.continuous_exp.comp (continuous_abs.mul continuous_const))
    have hcont2 : Continuous (fun h : ℝ ↦ |h| * (b i) ^ 2 * Real.exp (|h| * b i)) :=
      (continuous_abs.mul continuous_const).mul
        (Real.continuous_exp.comp (continuous_abs.mul continuous_const))
    have ha : Filter.Tendsto (fun h : ℝ ↦ |h| * b i * Real.exp (|h| * b i)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using hcont1.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
    have hca : Filter.Tendsto (fun h : ℝ ↦ |h| * (b i) ^ 2 * Real.exp (|h| * b i))
        (𝓝[≠] 0) (𝓝 0) := by
      simpa using hcont2.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
    have herr_tend : Filter.Tendsto errFn (𝓝[≠] 0) (𝓝 0) := by
      have hterm0 : Filter.Tendsto (fun h : ℝ ↦
          E₀ * (|h| * (b i) ^ 2 * Real.exp (|h| * b i)) * ‖uD w y‖ +
          E₀ * (|h| * b i * Real.exp (|h| * b i)) * ‖uD (insert i w) y‖) (𝓝[≠] 0) (𝓝 0) := by
        have hc : Continuous (fun h : ℝ ↦
            E₀ * (|h| * (b i) ^ 2 * Real.exp (|h| * b i)) * ‖uD w y‖ +
            E₀ * (|h| * b i * Real.exp (|h| * b i)) * ‖uD (insert i w) y‖) :=
          ((continuous_const.mul hcont2).mul continuous_const).add
            ((continuous_const.mul hcont1).mul continuous_const)
        simpa using hc.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
      have htermv : ∀ v ∈ w.powerset.erase ∅, Filter.Tendsto (fun h : ℝ ↦
          (∏ j ∈ v, b j) * E₀ *
            ((|h| * b i * Real.exp (|h| * b i)) *
                ‖h⁻¹ • (uD (w \ v) (Function.update y i (y i + h)) - uD (w \ v) y)‖ +
              ‖h⁻¹ • (uD (w \ v) (Function.update y i (y i + h)) - uD (w \ v) y) -
                uD (insert i (w \ v)) y‖ +
              (|h| * (b i) ^ 2 * Real.exp (|h| * b i)) * ‖uD (w \ v) y‖))
          (𝓝[≠] 0) (𝓝 0) := fun v hv ↦ by
        have h_dq := h_ih_term v hv
        have hb' : Filter.Tendsto (fun h : ℝ ↦
            ‖h⁻¹ • (uD (w \ v) (Function.update y i (y i + h)) - uD (w \ v) y) -
              uD (insert i (w \ v)) y‖) (𝓝[≠] 0) (𝓝 0) := by
          simpa using (h_dq.sub (tendsto_const_nhds (x := uD (insert i (w \ v)) y))).norm
        have hc' : Filter.Tendsto (fun h : ℝ ↦
            (|h| * (b i) ^ 2 * Real.exp (|h| * b i)) * ‖uD (w \ v) y‖) (𝓝[≠] 0) (𝓝 0) := by
          simpa using hca.mul (tendsto_const_nhds (x := ‖uD (w \ v) y‖))
        simpa using tendsto_const_nhds.mul (((ha.mul h_dq.norm).add hb').add hc')
      simpa [errFn] using hterm0.add (tendsto_finset_sum_zero (w.powerset.erase ∅) htermv)
    refine tendsto_slope_of_errFn (fun h ↦ uD w (Function.update y i (y i + h))) (uD w y)
      (uD (insert i w) y) (fun h ↦ c₀⁻¹ * errFn h)
      (fun h ↦ mul_nonneg (inv_nonneg.mpr hc₀.le) (herr_nn h))
      (by simpa using tendsto_const_nhds.mul herr_tend) fun h hh_ne hh_le ↦ ?_
    let y' := Function.update y i (y i + h)
    let z := h⁻¹ • (uD w y' - uD w y) - uD (insert i w) y
    have hcoerc_z := coercivity_update_le hD grad hgrad hψ_meas hb hψ_bd y i hh_le z
    have hvar_w' := lognormalDerivBilin_lognormalWeakSolutionDeriv_eq hD grad hgrad hψ_meas
      hψ_bd F hw_ne y' z
    have hvar_w := lognormalDerivBilin_lognormalWeakSolutionDeriv_eq hD grad hgrad hψ_meas
      hψ_bd F hw_ne y z
    have hvar_iw := lognormalDerivBilin_lognormalWeakSolutionDeriv_eq hD grad hgrad hψ_meas
      hψ_bd F (Finset.insert_nonempty i w) y z
    have hsplit : B ∅ y (uD (insert i w) y) z = - B {i} y (uD w y) z -
        (∑ v ∈ w.powerset.erase ∅, B v y (uD (insert i (w \ v)) y) z) -
        (∑ v ∈ w.powerset.erase ∅, B (insert i v) y (uD (w \ v) y) z) := by
      dsimp only [B, uD]
      rw [hvar_iw, sum_powerset_erase_insert hiw (fun v ↦ B v y (uD ((insert i w) \ v) y) z)]
      have h_sdiff_i : (insert i w) \ {i} = w := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun hxw ↦ ⟨Or.inr hxw, fun h ↦ hiw (h ▸ hxw)⟩⟩
      have h_sum1 : (∑ v ∈ w.powerset.erase ∅, B v y (uD ((insert i w) \ v) y) z) =
          ∑ v ∈ w.powerset.erase ∅, B v y (uD (insert i (w \ v)) y) z :=
        Finset.sum_congr rfl fun v hv ↦ by
          have hiv : i ∉ v := fun h ↦ hiw ((Finset.mem_powerset.mp (Finset.mem_erase.mp hv).2) h)
          have heq : (insert i w) \ v = insert i (w \ v) := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
            exact ⟨fun ⟨hx1, hx2⟩ ↦ hx1.elim Or.inl fun hxw ↦ Or.inr ⟨hxw, hx2⟩,
              fun hx ↦ hx.elim (fun h ↦ ⟨Or.inl h, h ▸ hiv⟩) fun ⟨hxw, hxv⟩ ↦ ⟨Or.inr hxw, hxv⟩⟩
          rw [heq]
      have h_sum3 : (∑ v ∈ w.powerset.erase ∅,
            B (insert i v) y (uD ((insert i w) \ (insert i v)) y) z) =
          ∑ v ∈ w.powerset.erase ∅, B (insert i v) y (uD (w \ v) y) z :=
        Finset.sum_congr rfl fun v _ ↦ by
          have heq : (insert i w) \ (insert i v) = w \ v := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
            exact ⟨fun ⟨hx1, hxi, hxv⟩ ↦ ⟨hx1.resolve_left hxi, hxv⟩,
              fun ⟨hxw, hxv⟩ ↦ ⟨Or.inr hxw, fun h ↦ hiw (h ▸ hxw), hxv⟩⟩
          rw [heq]
      rw [h_sdiff_i, h_sum1, h_sum3]; ring
    have hbilin_id : B ∅ y' z z =
        (- h⁻¹ * (B ∅ y' (uD w y) z - B ∅ y (uD w y) z - h * B {i} y (uD w y) z) -
          (B ∅ y' (uD (insert i w) y) z - B ∅ y (uD (insert i w) y) z)) -
        ∑ v ∈ w.powerset.erase ∅,
          ((B v y' (h⁻¹ • (uD (w \ v) y' - uD (w \ v) y)) z -
              B v y (h⁻¹ • (uD (w \ v) y' - uD (w \ v) y)) z) +
            B v y (h⁻¹ • (uD (w \ v) y' - uD (w \ v) y) - uD (insert i (w \ v)) y) z +
            h⁻¹ * (B v y' (uD (w \ v) y) z - B v y (uD (w \ v) y) z -
              h * B (insert i v) y (uD (w \ v) y) z)) := by
      have hz_l : B ∅ y' z =
          h⁻¹ • B ∅ y' (uD w y') - h⁻¹ • B ∅ y' (uD w y) - B ∅ y' (uD (insert i w) y) := by
        dsimp only [z]; rw [map_sub, map_smul, map_sub, smul_sub]
      have h1 : B ∅ y' z z =
          h⁻¹ * (B ∅ y' (uD w y') z - B ∅ y' (uD w y) z) - B ∅ y' (uD (insert i w) y) z := by
        rw [congrArg (fun f ↦ f z) hz_l]
        simp only [sub_apply, smul_apply, smul_eq_mul]; ring
      have hsum_id : (∑ v ∈ w.powerset.erase ∅,
          ((B v y' (h⁻¹ • (uD (w \ v) y' - uD (w \ v) y)) z -
              B v y (h⁻¹ • (uD (w \ v) y' - uD (w \ v) y)) z) +
            B v y (h⁻¹ • (uD (w \ v) y' - uD (w \ v) y) - uD (insert i (w \ v)) y) z +
            h⁻¹ * (B v y' (uD (w \ v) y) z - B v y (uD (w \ v) y) z -
              h * B (insert i v) y (uD (w \ v) y) z))) =
          ∑ v ∈ w.powerset.erase ∅,
            (h⁻¹ * (B v y' (uD (w \ v) y') z - B v y (uD (w \ v) y) z) -
              B v y (uD (insert i (w \ v)) y) z - B (insert i v) y (uD (w \ v) y) z) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [map_sub, map_smul, smul_sub, sub_apply, smul_apply, smul_eq_mul]
        field_simp [hh_ne]; ring
      rw [h1, hsum_id]
      simp only [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]
      dsimp only [B, uD] at hsplit ⊢
      rw [hvar_w', hvar_w, hsplit]
      field_simp [hh_ne]; ring
    have h_t1 : |(- h⁻¹ * (B ∅ y' (uD w y) z - B ∅ y (uD w y) z - h * B {i} y (uD w y) z) -
          (B ∅ y' (uD (insert i w) y) z - B ∅ y (uD (insert i w) y) z))| ≤
        (E₀ * (|h| * (b i) ^ 2 * Real.exp (|h| * b i)) * ‖uD w y‖ +
          E₀ * (|h| * b i * Real.exp (|h| * b i)) * ‖uD (insert i w) y‖) * ‖z‖ := by
      have hb1 := norm_lognormalDerivBilin_taylor_le hD grad hgrad hψ_meas hb hψ_bd
        (Finset.notMem_empty i) y h (uD w y) z
      simp only [Finset.prod_empty, one_mul] at hb1
      rw [show insert i (∅ : Finset (Fin s)) = {i} from rfl] at hb1
      have hb2 := norm_lognormalDerivBilin_sub_le hD grad hgrad hψ_meas hb hψ_bd ∅ y i h
        (uD (insert i w) y) z
      simp only [Finset.prod_empty, one_mul] at hb2
      have hh_abs : |h| ≠ 0 := abs_ne_zero.mpr hh_ne
      calc _ ≤ |-h⁻¹ * _| + |_| := abs_sub _ _
        _ = |h|⁻¹ * |_| + |_| := by rw [abs_mul, abs_neg, abs_inv]
        _ ≤ |h|⁻¹ * (E₀ * ((h * b i) ^ 2 * Real.exp (|h| * b i)) * ‖uD w y‖ * ‖z‖) +
              (E₀ * (|h| * b i * Real.exp (|h| * b i)) * ‖uD (insert i w) y‖ * ‖z‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hb1 (inv_nonneg.mpr (abs_nonneg _))) hb2
        _ = _ := by rw [mul_pow, ← sq_abs h]; field_simp [hh_abs]
    have h_tv : ∀ v ∈ w.powerset.erase ∅,
        |((B v y' (h⁻¹ • (uD (w \ v) y' - uD (w \ v) y)) z -
              B v y (h⁻¹ • (uD (w \ v) y' - uD (w \ v) y)) z) +
            B v y (h⁻¹ • (uD (w \ v) y' - uD (w \ v) y) - uD (insert i (w \ v)) y) z +
            h⁻¹ * (B v y' (uD (w \ v) y) z - B v y (uD (w \ v) y) z -
              h * B (insert i v) y (uD (w \ v) y) z))| ≤
        ((∏ j ∈ v, b j) * E₀ * ((|h| * b i * Real.exp (|h| * b i)) *
            ‖h⁻¹ • (uD (w \ v) y' - uD (w \ v) y)‖ +
          ‖h⁻¹ • (uD (w \ v) y' - uD (w \ v) y) - uD (insert i (w \ v)) y‖ +
          (|h| * (b i) ^ 2 * Real.exp (|h| * b i)) * ‖uD (w \ v) y‖)) * ‖z‖ := fun v hv ↦ by
      have hiv : i ∉ v := fun h ↦ hiw ((Finset.mem_powerset.mp (Finset.mem_erase.mp hv).2) h)
      have ha1 := norm_lognormalDerivBilin_sub_le hD grad hgrad hψ_meas hb hψ_bd v y i h
        (h⁻¹ • (uD (w \ v) y' - uD (w \ v) y)) z
      have ha2 := norm_lognormalDerivBilin_op_le hD grad hgrad hψ_meas hb hψ_bd v y
        (h⁻¹ • (uD (w \ v) y' - uD (w \ v) y) - uD (insert i (w \ v)) y) z
      have ha3 := norm_lognormalDerivBilin_taylor_le hD grad hgrad hψ_meas hb hψ_bd hiv y h
        (uD (w \ v) y) z
      have hh_abs : |h| ≠ 0 := abs_ne_zero.mpr hh_ne
      have ha3' : |h⁻¹ * (B v y' (uD (w \ v) y) z - B v y (uD (w \ v) y) z -
            h * B (insert i v) y (uD (w \ v) y) z)| ≤
          (∏ j ∈ v, b j) * E₀ * ((|h| * (b i) ^ 2 * Real.exp (|h| * b i)) *
            ‖uD (w \ v) y‖) * ‖z‖ := by
        rw [abs_mul, abs_inv]
        calc |h|⁻¹ * |_| ≤ |h|⁻¹ * (((∏ j ∈ v, b j) * E₀ *
                ((h * b i) ^ 2 * Real.exp (|h| * b i))) * ‖uD (w \ v) y‖ * ‖z‖) :=
              mul_le_mul_of_nonneg_left ha3 (inv_nonneg.mpr (abs_nonneg _))
          _ = _ := by rw [mul_pow, ← sq_abs h]; field_simp [hh_abs]
      calc |(_ + _) + h⁻¹ * _| ≤ (|_| + |_|) + |h⁻¹ * _| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ _ + _ := add_le_add (add_le_add ha1 ha2) ha3'
        _ = _ := by ring
    have h_rhs_bd : B ∅ y' z z ≤ errFn h * ‖z‖ := by
      calc B ∅ y' z z ≤ |B ∅ y' z z| := le_abs_self _
        _ ≤ |_| + |∑ v ∈ w.powerset.erase ∅, _| := by rw [hbilin_id]; exact abs_sub _ _
        _ ≤ |_| + ∑ v ∈ w.powerset.erase ∅, |_| :=
            add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ _ + ∑ v ∈ w.powerset.erase ∅, _ * ‖z‖ := add_le_add h_t1 (Finset.sum_le_sum h_tv)
        _ = errFn h * ‖z‖ := by rw [← Finset.sum_mul, ← add_mul]
    have hfinal : c₀ * ‖z‖ ≤ errFn h := by
      rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hzpos
      · rw [← hz0, mul_zero]; exact herr_nn h
      · exact (mul_le_mul_iff_left₀ hzpos).mp (hcoerc_z.trans h_rhs_bd)
    have hmul := mul_le_mul_of_nonneg_left hfinal (inv_nonneg.mpr hc₀.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul] at hmul

private lemma mixedPartialDeriv_qoi_lognormalWeakSolution_aux {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (hD : MeasurableSet D) (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hb : ∀ j, 0 ≤ b j) (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (Q F : StrongDual ℝ V) :
    ∀ (l : List (Fin s)), l.Nodup → ∀ y : Fin s → ℝ,
      mixedPartialDeriv l (fun z ↦ Q (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd z F)) y =
        Q (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F l.toFinset y)
  | [], _, y => by simp [lognormalWeakSolutionDeriv_empty]
  | i :: l, hnodup, y => by
    have hil : i ∉ l := (List.nodup_cons.mp hnodup).1
    have hl_nodup : l.Nodup := (List.nodup_cons.mp hnodup).2
    have hfun : (fun t : ℝ ↦ mixedPartialDeriv l
          (fun z ↦ Q (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd z F))
          (Function.update y i t)) =
        fun t : ℝ ↦ Q (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F l.toFinset
          (Function.update y i t)) := funext fun t ↦
      mixedPartialDeriv_qoi_lognormalWeakSolution_aux hD grad hgrad hψ_meas hb hψ_bd Q F
        l hl_nodup (Function.update y i t)
    have hder_u := hasDerivAt_lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hb hψ_bd F
      l.toFinset.card l.toFinset le_rfl i (by simpa using hil) y
    have hder_Q : HasDerivAt (fun t : ℝ ↦ Q (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd
        F l.toFinset (Function.update y i t)))
        (Q (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F (insert i l.toFinset) y))
        (y i) := Q.hasFDerivAt.comp_hasDerivAt (y i) hder_u
    dsimp only [mixedPartialDeriv]; rw [hfun, hder_Q.deriv]; simp

private lemma differentiableAt_mixedPartialDeriv_qoi_of_nodup {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (hD : MeasurableSet D) (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hb : ∀ j, 0 ≤ b j) (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (Q F : StrongDual ℝ V) (l₀ : List (Fin s)) (hl₀ : l₀.Nodup) :
    ∀ (i : Fin s) (l' : List (Fin s)), (i :: l').Sublist l₀ → ∀ y : Fin s → ℝ,
      DifferentiableAt ℝ (fun t ↦ mixedPartialDeriv l'
        (fun z ↦ Q (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd z F))
        (Function.update y i t)) (y i) := fun i l' hsub y ↦ by
  have hnodup : (i :: l').Nodup := hsub.nodup hl₀
  have hil : i ∉ l' := (List.nodup_cons.mp hnodup).1
  have hl'_nodup : l'.Nodup := (List.nodup_cons.mp hnodup).2
  have hfun : (fun t : ℝ ↦ mixedPartialDeriv l'
        (fun z ↦ Q (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd z F))
        (Function.update y i t)) =
      fun t : ℝ ↦ Q (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F l'.toFinset
        (Function.update y i t)) := funext fun t ↦
    mixedPartialDeriv_qoi_lognormalWeakSolution_aux hD grad hgrad hψ_meas hb hψ_bd Q F
      l' hl'_nodup (Function.update y i t)
  rw [hfun]
  have hdu := hasDerivAt_lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hb hψ_bd F
    l'.toFinset.card l'.toFinset le_rfl i (by simpa using hil) y
  exact (Q.hasFDerivAt.comp_hasDerivAt (y i) hdu).differentiableAt

private lemma finsetMixedPartialDeriv_lognormalWeakSolution_eq_aux {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (hD : MeasurableSet D) (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hb : ∀ j, 0 ≤ b j) (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (Q F : StrongDual ℝ V) (u : Finset (Fin s)) (y : Fin s → ℝ) :
    finsetMixedPartialDeriv u
        (fun z ↦ Q (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd z F)) y =
      Q (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F u y) := by
  unfold finsetMixedPartialDeriv
  simpa [Finset.sort_toFinset] using mixedPartialDeriv_qoi_lognormalWeakSolution_aux hD grad hgrad
    hψ_meas hb hψ_bd Q F (u.sort (· ≤ ·)) (u.sort_nodup (· ≤ ·)) y

/-- **Mixed Partial Derivative Bound for Lognormal RPDE Quantities of Interest**
(`problem_MLQMC.tex`, lines 287--288): for $Q \in V^*$, $F \in V^*$, and $\mathfrak{u} \subseteq
\{0, \dotsc, s - 1\}$, $|\partial^{\mathfrak{u}}(Q \circ u)(\mathbf{y})| \le
\|Q\|_{V^*} \|F\|_{V^*} \frac{|\mathfrak{u}|!}{(\log 2)^{|\mathfrak{u}|}}
(\prod_{j \in \mathfrak{u}} b_j) \prod_{j=0}^{s-1} \exp(b_j |y_j|)$. -/
theorem finsetMixedPartialDeriv_lognormalWeakSolution_qoi_bound {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (hD : MeasurableSet D) (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hb : ∀ j, 0 ≤ b j) (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (Q F : StrongDual ℝ V) (u : Finset (Fin s)) (y : Fin s → ℝ) :
    |finsetMixedPartialDeriv u
        (fun z ↦ Q (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd z F)) y| ≤
      ‖Q‖ * ‖F‖ * ((u.card.factorial : ℝ) / (Real.log 2) ^ u.card) *
        (∏ j ∈ u, b j) * ∏ j : Fin s, Real.exp (b j * |y j|) := by
  rw [finsetMixedPartialDeriv_lognormalWeakSolution_eq_aux hD grad hgrad hψ_meas hb hψ_bd]
  have h1 := Q.le_opNorm (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F u y)
  have h2 := norm_le_exp_half_mul_lognormalEnergyNorm hD grad hgrad hψ_meas hψ_bd y
    (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F u y)
  have h3 := lognormalEnergyNorm_deriv_le hD grad hgrad hψ_meas hb hψ_bd F u y
  have hexp : Real.exp ((1 / 2 : ℝ) * ∑ j : Fin s, |y j| * b j) *
      Real.exp ((1 / 2 : ℝ) * ∑ j : Fin s, |y j| * b j) =
      ∏ j : Fin s, Real.exp (b j * |y j|) := by
    rw [← Real.exp_add, ← Real.exp_sum]; congr 1
    calc (1 / 2 : ℝ) * ∑ j : Fin s, |y j| * b j + (1 / 2 : ℝ) * ∑ j : Fin s, |y j| * b j
        = ∑ j : Fin s, |y j| * b j := by ring
      _ = ∑ j : Fin s, b j * |y j| := Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  calc |Q (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F u y)|
      ≤ ‖Q‖ * ‖lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F u y‖ := h1
    _ ≤ ‖Q‖ * (Real.exp ((1 / 2 : ℝ) * ∑ j : Fin s, |y j| * b j) *
          lognormalEnergyNorm hD grad hgrad hψ_meas hψ_bd y
            (lognormalWeakSolutionDeriv hD grad hgrad hψ_meas hψ_bd F u y)) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ ‖Q‖ * (Real.exp ((1 / 2 : ℝ) * ∑ j : Fin s, |y j| * b j) *
          (((u.card.factorial : ℝ) / (Real.log 2) ^ u.card) * (∏ j ∈ u, b j) *
            (‖F‖ * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin s, |y j| * b j)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le) (norm_nonneg _)
    _ = ‖Q‖ * ‖F‖ * ((u.card.factorial : ℝ) / (Real.log 2) ^ u.card) * (∏ j ∈ u, b j) *
          (Real.exp ((1 / 2 : ℝ) * ∑ j : Fin s, |y j| * b j) *
            Real.exp ((1 / 2 : ℝ) * ∑ j : Fin s, |y j| * b j)) := by ring
    _ = ‖Q‖ * ‖F‖ * ((u.card.factorial : ℝ) / (Real.log 2) ^ u.card) *
          (∏ j ∈ u, b j) * ∏ j : Fin s, Real.exp (b j * |y j|) := by rw [hexp]

/-- **Mixed Partial Derivative Bound for the Discretization Difference $Q(u) - Q_h(u_h)$**
(`problem_MLQMC.tex`, line 292): for continuous solution space $V$ and discrete finite element
subspace $V_h$ with functionals $Q, F \in V^*$ and $Q_h, F_h \in V_h^*$,
$|\partial^{\mathfrak{u}}(Q \circ u - Q_h \circ u_h)(\mathbf{y})| \le
(\|Q\|_{V^*} \|F\|_{V^*} + \|Q_h\|_{V_h^*} \|F_h\|_{V_h^*})
\frac{|\mathfrak{u}|!}{(\log 2)^{|\mathfrak{u}|}} (\prod_{j \in \mathfrak{u}} b_j)
\prod_{j=0}^{s-1} \exp(b_j |y_j|)$. -/
theorem finsetMixedPartialDeriv_lognormalWeakSolution_sub_bound {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {Vh : Type*} [NormedAddCommGroup Vh] [InnerProductSpace ℝ Vh] [CompleteSpace Vh]
    (hD : MeasurableSet D) (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖)
    (gradh : Vh →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgradh : ∀ v : Vh, ‖gradh v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hb : ∀ j, 0 ≤ b j) (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (Q F : StrongDual ℝ V) (Qh Fh : StrongDual ℝ Vh) (u : Finset (Fin s)) (y : Fin s → ℝ) :
    |finsetMixedPartialDeriv u
        (fun z ↦ Q (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd z F) -
          Qh (lognormalWeakSolution hD gradh hgradh hψ_meas hψ_bd z Fh)) y| ≤
      (‖Q‖ * ‖F‖ + ‖Qh‖ * ‖Fh‖) * ((u.card.factorial : ℝ) / (Real.log 2) ^ u.card) *
        (∏ j ∈ u, b j) * ∏ j : Fin s, Real.exp (b j * |y j|) := by
  have hsub : finsetMixedPartialDeriv u (fun z ↦
        Q (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd z F) -
        Qh (lognormalWeakSolution hD gradh hgradh hψ_meas hψ_bd z Fh)) y =
      finsetMixedPartialDeriv u
        (fun z ↦ Q (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd z F)) y -
      finsetMixedPartialDeriv u
        (fun z ↦ Qh (lognormalWeakSolution hD gradh hgradh hψ_meas hψ_bd z Fh)) y :=
    mixedPartialDeriv_sub_of_hasDeriv (u.sort (· ≤ ·))
      (differentiableAt_mixedPartialDeriv_qoi_of_nodup hD grad hgrad hψ_meas hb hψ_bd Q F _
        (u.sort_nodup (· ≤ ·)))
      (differentiableAt_mixedPartialDeriv_qoi_of_nodup hD gradh hgradh hψ_meas hb hψ_bd Qh Fh _
        (u.sort_nodup (· ≤ ·))) y
  rw [hsub]
  have h1 := finsetMixedPartialDeriv_lognormalWeakSolution_qoi_bound hD grad hgrad hψ_meas hb
    hψ_bd Q F u y
  have h2 := finsetMixedPartialDeriv_lognormalWeakSolution_qoi_bound hD gradh hgradh hψ_meas hb
    hψ_bd Qh Fh u y
  calc |finsetMixedPartialDeriv u _ y - finsetMixedPartialDeriv u _ y|
      ≤ |finsetMixedPartialDeriv u _ y| + |finsetMixedPartialDeriv u _ y| := abs_sub _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

private lemma mixedPartialDeriv_comp_gaussianQuantileVec_aux {s : ℕ} {g : (Fin s → ℝ) → ℝ}
    (hg : ∀ (i : Fin s) (l' : List (Fin s)), l'.Nodup → i ∉ l' → ∀ y : Fin s → ℝ,
      DifferentiableAt ℝ (fun r ↦ mixedPartialDeriv l' g (Function.update y i r)) (y i)) :
    ∀ (l : List (Fin s)), l.Nodup → ∀ (t : Fin s → ℝ), (∀ j, t j ∈ Ioo (0 : ℝ) 1) →
      mixedPartialDeriv l (fun τ ↦ g (QMC.gaussianQuantileVec (fun _ ↦ 1) τ)) t =
        mixedPartialDeriv l g (QMC.gaussianQuantileVec (fun _ ↦ 1) t) *
          ∏ j ∈ l.toFinset, deriv (fun r ↦ (gaussianReal 0 1).quantile r) (t j)
  | [], _, t, _ => by simp
  | i :: l, hnodup, t, ht => by
    have hil : i ∉ l := (List.nodup_cons.mp hnodup).1
    have hl_nodup : l.Nodup := (List.nodup_cons.mp hnodup).2
    let φinv : ℝ → ℝ := fun r ↦ (gaussianReal 0 1).quantile r
    have hupd_q : ∀ r : ℝ, QMC.gaussianQuantileVec (fun _ ↦ 1) (Function.update t i r) =
        Function.update (QMC.gaussianQuantileVec (fun _ ↦ 1) t) i (φinv r) := fun r ↦ by
      ext j; by_cases hj : j = i
      · subst hj; simp [φinv, QMC.gaussianQuantileVec_apply]
      · simp [φinv, QMC.gaussianQuantileVec_apply, hj]
    have hprod_const : ∀ r : ℝ,
        (∏ j ∈ l.toFinset, deriv φinv ((Function.update t i r) j)) =
          ∏ j ∈ l.toFinset, deriv φinv (t j) := fun r ↦
      Finset.prod_congr rfl fun j hj ↦ by
        have hji : j ≠ i := fun heq ↦ hil (by subst heq; simpa using hj)
        simp [Function.update_of_ne hji]
    have hev : (fun r : ℝ ↦ mixedPartialDeriv l
          (fun τ ↦ g (QMC.gaussianQuantileVec (fun _ ↦ 1) τ)) (Function.update t i r)) =ᶠ[𝓝 (t i)]
        fun r : ℝ ↦ mixedPartialDeriv l g
          (Function.update (QMC.gaussianQuantileVec (fun _ ↦ 1) t) i (φinv r)) *
          ∏ j ∈ l.toFinset, deriv φinv (t j) := by
      filter_upwards [Ioo_mem_nhds (ht i).1 (ht i).2] with r hr
      have ht' : ∀ j : Fin s, Function.update t i r j ∈ Ioo (0 : ℝ) 1 := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa using hr
        · simp [hj, ht j]
      rw [mixedPartialDeriv_comp_gaussianQuantileVec_aux hg l hl_nodup (Function.update t i r) ht',
        hupd_q r, hprod_const r]
    have hder_g : DifferentiableAt ℝ
        (fun u : ℝ ↦ mixedPartialDeriv l g
          (Function.update (QMC.gaussianQuantileVec (fun _ ↦ 1) t) i u)) (φinv (t i)) := by
      simpa [φinv, QMC.gaussianQuantileVec_apply] using
        hg i l hl_nodup hil (QMC.gaussianQuantileVec (fun _ ↦ 1) t)
    have hder_φ := QMC.hasDerivAt_quantile_gaussianReal_zero_one (ht i)
    have hder_φ' : HasDerivAt φinv (deriv φinv (t i)) (t i) := by
      simpa [φinv, hder_φ.deriv] using hder_φ
    have hcomp : HasDerivAt (fun r : ℝ ↦ mixedPartialDeriv l g
          (Function.update (QMC.gaussianQuantileVec (fun _ ↦ 1) t) i (φinv r)) *
          ∏ j ∈ l.toFinset, deriv φinv (t j))
        (deriv (fun u : ℝ ↦ mixedPartialDeriv l g
          (Function.update (QMC.gaussianQuantileVec (fun _ ↦ 1) t) i u)) (φinv (t i)) *
          deriv φinv (t i) * ∏ j ∈ l.toFinset, deriv φinv (t j)) (t i) :=
      (HasDerivAt.comp (t i) hder_g.hasDerivAt hder_φ').mul_const _
    dsimp only [mixedPartialDeriv]
    rw [hev.deriv_eq, hcomp.deriv, List.toFinset_cons, Finset.prod_insert (by simpa using hil)]
    have hyi : QMC.gaussianQuantileVec (fun _ ↦ 1) t i = φinv (t i) := by
      simp [φinv, QMC.gaussianQuantileVec_apply]
    rw [hyi]; ring

/-- **Chain Rule on the Unit Cube via Gaussian Quantiles** (`problem_MLQMC.tex`, line 300):
when all iterated directional partial derivatives of $g$ exist, the mixed partial derivative of
$g \circ \Phi^{-1}$ on $(0, 1)^s$ equals
$\partial^{\mathfrak{u}} g(\Phi^{-1}(\mathbf{t})) \prod_{j \in \mathfrak{u}}
\partial_j \Phi^{-1}(t_j)$. -/
theorem finsetMixedPartialDeriv_comp_gaussianQuantileVec_eq {s : ℕ}
    {g : (Fin s → ℝ) → ℝ} (u : Finset (Fin s))
    (hg : ∀ (i : Fin s) (l' : List (Fin s)), l'.Nodup → i ∉ l' → ∀ y : Fin s → ℝ,
      DifferentiableAt ℝ (fun r ↦ mixedPartialDeriv l' g (Function.update y i r)) (y i))
    {t : Fin s → ℝ} (ht : ∀ j : Fin s, t j ∈ Ioo (0 : ℝ) 1) :
    finsetMixedPartialDeriv u (fun τ ↦ g (QMC.gaussianQuantileVec (fun _ ↦ 1) τ)) t =
      finsetMixedPartialDeriv u g (QMC.gaussianQuantileVec (fun _ ↦ 1) t) *
        ∏ j ∈ u, deriv (fun r ↦ (gaussianReal 0 1).quantile r) (t j) := by
  unfold finsetMixedPartialDeriv
  simpa [Finset.sort_toFinset] using
    mixedPartialDeriv_comp_gaussianQuantileVec_aux hg (u.sort (· ≤ ·)) (u.sort_nodup (· ≤ ·)) t ht

/-- **Full PDE Mixed Partial Derivative Bound on the Unit Cube** (Eq. (43)):
for exact weak solution $u$ in $V$ and discrete finite element solution $u_h$ in $V_h$ with
functionals $Q, F \in V^*$ and $Q_h, F_h \in V_h^*$, the mixed partial derivative of
$(Q(u) - Q_h(u_h)) \circ \Phi^{-1}$ on $(0, 1)^s$ satisfies
$|\partial^{\mathfrak{u}} ((Q \circ u - Q_h \circ u_h) \circ \Phi^{-1})(\mathbf{t})| \le
C_{\mathfrak{u}, s, \delta} \prod_{j=0}^{s-1}
\min(t_j, 1 - t_j)^{-\mathbb{I}_{j \in \mathfrak{u}} - \delta}$ for every $\delta > 0$,
with $C_{\mathfrak{u}, s, \delta} = (\|Q\|\|F\| + \|Q_h\|\|F_h\|)
\frac{|\mathfrak{u}|!}{(\log 2)^{|\mathfrak{u}|}} (\prod_{j \in \mathfrak{u}} b_j)
(\prod_{j=0}^{s-1} e^{b_j^2/(2\delta)}) (\sqrt{2\pi e})^{|\mathfrak{u}|}$. -/
theorem finsetMixedPartialDeriv_lognormalWeakSolution_sub_unitCube_bound
    {d s : ℕ} {D : Set (Fin d → ℝ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {Vh : Type*} [NormedAddCommGroup Vh] [InnerProductSpace ℝ Vh] [CompleteSpace Vh]
    (hD : MeasurableSet D) (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖)
    (gradh : Vh →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgradh : ∀ v : Vh, ‖gradh v‖ = ‖v‖) {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hb : ∀ j, 0 ≤ b j) (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (Q F : StrongDual ℝ V) (Qh Fh : StrongDual ℝ Vh)
    {δ : ℝ} (hδ : 0 < δ) (u : Finset (Fin s)) {t : Fin s → ℝ}
    (ht : ∀ j : Fin s, t j ∈ Ioo (0 : ℝ) 1) :
    let dQ : (Fin s → ℝ) → ℝ := fun z ↦
      Q (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd z F) -
        Qh (lognormalWeakSolution hD gradh hgradh hψ_meas hψ_bd z Fh)
    let M : ℝ := (‖Q‖ * ‖F‖ + ‖Qh‖ * ‖Fh‖) *
      ((u.card.factorial : ℝ) / (Real.log 2) ^ u.card) * (∏ j ∈ u, b j)
    |finsetMixedPartialDeriv u (fun τ ↦ dQ (QMC.gaussianQuantileVec (fun _ ↦ 1) τ)) t| ≤
      (M * (∏ j : Fin s, Real.exp (b j ^ 2 / (2 * δ))) *
          (Real.sqrt (2 * Real.pi * Real.exp 1)) ^ u.card) *
        ∏ j : Fin s, (min (t j) (1 - t j)) ^ (-(if j ∈ u then (1 : ℝ) else 0) - δ) := by
  intro dQ M
  have hg_diff : ∀ (i : Fin s) (l' : List (Fin s)), l'.Nodup → i ∉ l' → ∀ y : Fin s → ℝ,
      DifferentiableAt ℝ (fun r ↦ mixedPartialDeriv l' dQ (Function.update y i r)) (y i) :=
    fun i l' hl' hil' y ↦ by
      have hf := differentiableAt_mixedPartialDeriv_qoi_of_nodup hD grad hgrad hψ_meas hb hψ_bd
        Q F (i :: l') (List.nodup_cons.mpr ⟨hil', hl'⟩)
      have hfh := differentiableAt_mixedPartialDeriv_qoi_of_nodup hD gradh hgradh hψ_meas hb hψ_bd
        Qh Fh (i :: l') (List.nodup_cons.mpr ⟨hil', hl'⟩)
      rw [show (fun r : ℝ ↦ mixedPartialDeriv l' dQ (Function.update y i r)) = fun r : ℝ ↦
          mixedPartialDeriv l' (fun w ↦ Q (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd w F))
            (Function.update y i r) -
          mixedPartialDeriv l'
            (fun w ↦ Qh (lognormalWeakSolution hD gradh hgradh hψ_meas hψ_bd w Fh))
            (Function.update y i r) from funext fun r ↦ mixedPartialDeriv_sub_of_hasDeriv l'
        (fun j m hsub z ↦ hf j m (hsub.cons i) z) (fun j m hsub z ↦ hfh j m (hsub.cons i) z)
        (Function.update y i r)]
      exact (hf i l' (List.Sublist.refl (i :: l')) y).sub
        (hfh i l' (List.Sublist.refl (i :: l')) y)
  rw [finsetMixedPartialDeriv_comp_gaussianQuantileVec_eq u hg_diff ht, abs_mul, Finset.abs_prod]
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (by positivity)
    (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.log_pos one_lt_two).le _)))
    (Finset.prod_nonneg fun j _ ↦ hb j)
  exact unitCube_mixedDeriv_sub_bound hb hM hδ u (fun y ↦
    finsetMixedPartialDeriv_lognormalWeakSolution_sub_bound hD grad hgrad gradh hgradh hψ_meas hb
      hψ_bd Q F Qh Fh u y) ht

end RPDEParametricDerivatives

end Papers.arxiv_2508_02925
