module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Kołaczek, Vladimir Müller, "Real
   linear operators and numerical ranges", arXiv:2508.04347 (v1),
   https://arxiv.org/abs/2508.04347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04347.BishopPhelpsBollobas

import Papers.arxiv_2508_04347.FiniteDimSmoothRenorming
import PaperLib.Analysis.NormedSpace.Smoothness

/-!
# Zero Containment in the Numerical Range of Antilinear Operators

This module formalizes Theorem 5.6 (`main.tex:601-605`) of Damian Kołaczek and Vladimir
Müller, *Real linear operators and numerical ranges* (`arXiv:2508.04347v1`): every continuous
antilinear operator `A : X →L⋆[ℂ] X` on a complex Banach space `X` of rank at least `2` satisfies
`0 ∈ W(A)` (and more locally, every finite-dimensional subspace `M₀ ≤ X` of rank at least `2`
admits `(m, x^*) ∈ Π(X)` with `m ∈ M₀ ⊔ span ℂ (A '' M₀)` and `x^*(A m) = 0`).

## Main declarations

* `Papers.«arxiv-2508.04347».exists_spatialPair_antilinear_eq_zero` (**Theorem 5.6**, localized):
  for any continuous antilinear operator `A : X →L⋆[ℂ] X` and finite-dimensional submodule
  `M₀ ≤ X` with `2 ≤ Module.rank ℂ M₀`, there exists `(m, x^*) ∈ Π(X)` with
  `m ∈ M₀ ⊔ span ℂ (A '' M₀)` and `x^*(A m) = 0`.
* `Papers.«arxiv-2508.04347».zero_mem_banachNumericalRange_antilinear` (**Theorem 5.6**):
  for any continuous antilinear operator `A : X →L⋆[ℂ] X` on a complex Banach space `X` with
  `2 ≤ Module.rank ℂ X`, `0 ∈ W(A)`.

## Source correspondence

* `main.tex` (`arXiv:2508.04347v1`, Section 5, Theorem 5.6, `main.tex:601-605`).
-/

public section

namespace Papers.arxiv_2508_04347

open Filter Function Metric Set Topology
open scoped ComplexConjugate Interval Real

/-! ### Auxiliary submodule restrictions, homotopy concatenation, and two-dimensional basis -/

section Helpers

private noncomputable def restrictAntilinearToSubmodule {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (A : X →L⋆[ℂ] X) {M₁ M₂ : Submodule ℂ X}
    (hmap : ∀ m ∈ M₁, A m ∈ M₂) : M₁ →L⋆[ℂ] M₂ where
  toLinearMap :=
    { toFun := fun m ↦ ⟨A m, hmap m m.2⟩
      map_add' := fun u v ↦ Subtype.ext (map_add A (u : X) (v : X))
      map_smul' := fun c u ↦ Subtype.ext (map_smulₛₗ A c (u : X)) }
  cont := (A.continuous.comp continuous_subtype_val).subtype_mk _

private noncomputable def concatHomotopy (H₁ H₂ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun t θ ↦ if t ≤ 1 / 2 then H₁ (2 * t) θ else H₂ (2 * t - 1) θ

private lemma continuous_uncurry_concatHomotopy {H₁ H₂ : ℝ → ℝ → ℂ}
    (hH₁_cont : Continuous (Function.uncurry H₁))
    (hH₂_cont : Continuous (Function.uncurry H₂))
    (h_match : ∀ θ : ℝ, H₁ 1 θ = H₂ 0 θ) :
    Continuous (Function.uncurry (concatHomotopy H₁ H₂)) := by
  have hcont1 : ContinuousOn (fun p : ℝ × ℝ ↦ H₁ (2 * p.1) p.2) {p | p.1 ≤ 1 / 2} :=
    (hH₁_cont.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)).continuousOn
  have hcont2 : ContinuousOn (fun p : ℝ × ℝ ↦ H₂ (2 * p.1 - 1) p.2) {p | 1 / 2 ≤ p.1} :=
    (hH₂_cont.comp
      (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
        continuous_snd)).continuousOn
  have hclosed1 : IsClosed {p : ℝ × ℝ | p.1 ≤ 1 / 2} :=
    isClosed_le continuous_fst continuous_const
  have hclosed2 : IsClosed {p : ℝ × ℝ | 1 / 2 ≤ p.1} :=
    isClosed_le continuous_const continuous_fst
  have hunion : {p : ℝ × ℝ | p.1 ≤ 1 / 2} ∪ {p : ℝ × ℝ | 1 / 2 ≤ p.1} = Set.univ := by
    ext p
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_total p.1 (1 / 2)
  have hpiece1 : ContinuousOn (Function.uncurry (concatHomotopy H₁ H₂)) {p : ℝ × ℝ | p.1 ≤ 1 / 2} :=
    hcont1.congr fun p hp ↦ by
      simp only [Function.uncurry, concatHomotopy, show p.1 ≤ 1 / 2 from hp, ↓reduceIte]
  have hpiece2 : ContinuousOn (Function.uncurry (concatHomotopy H₁ H₂)) {p : ℝ × ℝ | 1 / 2 ≤ p.1} :=
    hcont2.congr fun p hp ↦ by
      simp only [Function.uncurry, concatHomotopy]
      split_ifs with hle
      · have hp_eq : p.1 = 1 / 2 := le_antisymm hle hp
        have htwo : 2 * p.1 = 1 := by linarith
        have hsub : 2 * p.1 - 1 = 0 := by linarith
        rw [htwo] at hsub ⊢
        rw [hsub, h_match]
      · rfl
  rw [← continuousOn_univ, ← hunion]
  exact hpiece1.union_of_isClosed hpiece2 hclosed1 hclosed2

private lemma concatHomotopy_zero (H₁ H₂ : ℝ → ℝ → ℂ) (θ : ℝ) :
    concatHomotopy H₁ H₂ 0 θ = H₁ 0 θ := by
  simp only [concatHomotopy, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, mul_zero]

private lemma concatHomotopy_one (H₁ H₂ : ℝ → ℝ → ℂ) (θ : ℝ) :
    concatHomotopy H₁ H₂ 1 θ = H₂ 1 θ := by
  simp only [concatHomotopy, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]
  norm_num

private lemma concatHomotopy_periodic {H₁ H₂ : ℝ → ℝ → ℂ}
    (hH₁_per : ∀ t θ : ℝ, H₁ t (θ + 2 * Real.pi) = H₁ t θ)
    (hH₂_per : ∀ t θ : ℝ, H₂ t (θ + 2 * Real.pi) = H₂ t θ)
    (t θ : ℝ) :
    concatHomotopy H₁ H₂ t (θ + 2 * Real.pi) = concatHomotopy H₁ H₂ t θ := by
  dsimp only [concatHomotopy]
  split_ifs
  · exact hH₁_per _ _
  · exact hH₂_per _ _

private lemma concatHomotopy_ne_zero {H₁ H₂ : ℝ → ℝ → ℂ}
    (hH₁_nz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, H₁ t θ ≠ 0)
    (hH₂_nz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, H₂ t θ ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    concatHomotopy H₁ H₂ t θ ≠ 0 := by
  dsimp only [concatHomotopy]
  split_ifs with hle
  · exact hH₁_nz (2 * t) ⟨by linarith [ht.1], by linarith⟩ θ
  · exact hH₂_nz (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩ θ

private lemma exists_two_linIndep_unitVectors {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (hdim : 2 ≤ Module.rank ℂ E) :
    ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ∀ μ : ℂ, x + μ • y ≠ 0 := by
  have hfin : 2 ≤ Module.finrank ℂ E := by
    rw [← Module.finrank_eq_rank] at hdim
    exact_mod_cast hdim
  let b := Module.finBasis ℂ E
  let i₀ : Fin (Module.finrank ℂ E) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℂ E) := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := by simp [i₀, i₁]
  have hb0_nz : b i₀ ≠ 0 := b.ne_zero i₀
  have hb1_nz : b i₁ ≠ 0 := b.ne_zero i₁
  let x : E := (‖b i₀‖⁻¹ : ℝ) • b i₀
  let y : E := (‖b i₁‖⁻¹ : ℝ) • b i₁
  have hx : ‖x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb0_nz)]
  have hy : ‖y‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb1_nz)]
  refine ⟨x, y, hx, hy, fun μ hsum ↦ ?_⟩
  have hcomb : ((‖b i₀‖ : ℂ)⁻¹) • b i₀ + (μ * ((‖b i₁‖ : ℂ)⁻¹)) • b i₁ = 0 := by
    dsimp only [x, y] at hsum
    change ((‖b i₀‖⁻¹ : ℝ) : ℂ) • b i₀ + μ • (((‖b i₁‖⁻¹ : ℝ) : ℂ) • b i₁) = 0 at hsum
    rw [smul_smul, Complex.ofReal_inv, Complex.ofReal_inv] at hsum
    exact hsum
  let c : Fin (Module.finrank ℂ E) → ℂ := fun i ↦
    if i = i₀ then ((‖b i₀‖ : ℂ)⁻¹) else if i = i₁ then μ * ((‖b i₁‖ : ℂ)⁻¹) else 0
  have hsum' : ∑ i, c i • b i = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
      Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i₁⟩
    rw [← Finset.add_sum_erase _ _ hi₁_mem]
    have hrest : ∑ j ∈ (Finset.univ.erase i₀).erase i₁, c j • b j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ i₁ := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [c, hj0, hj1]
    rw [hrest, add_zero]
    simpa [c, hi_ne.symm] using hcomb
  have hc0 : c i₀ = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent c hsum' i₀
  simp only [c, ↓reduceIte, inv_eq_zero, Complex.ofReal_eq_zero, norm_eq_zero] at hc0
  exact hb0_nz hc0

private lemma exists_zero_of_circle_approx_quad_anti
    {F : ℂ → ℂ} {c₀ a₀ : ℂ} {r d : ℝ}
    (hF_cont : Continuous F) (hr_pos : 0 < r) (hd_pos : 0 < d)
    (hc₀_lower : 2 * d ≤ ‖c₀‖)
    (ha₀_def : a₀ = ((r ^ 2 : ℝ) : ℂ) * c₀)
    (happrox : ∀ θ : ℝ,
      ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
        (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) |> fun μ ↦ (star μ) ^ 2 * c₀)‖ ≤
          d * r ^ 2) :
    ∃ μ : ℂ, ‖μ‖ ≤ r ∧ F μ = 0 := by
  by_contra hno_zero
  push Not at hno_zero
  have ha₀_nz : a₀ ≠ 0 := by
    rw [ha₀_def]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hr_pos.ne')) ?_
    exact norm_ne_zero_iff.mp (by linarith)
  let f : ℝ → ℂ := fun θ ↦ F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  let g : ℝ → ℂ := fun θ ↦ a₀ * Complex.exp (-2 * (θ : ℂ) * Complex.I)
  have hf_cont : Continuous f := hF_cont.comp
    (continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).cexp))
  have hf_per : ∀ θ : ℝ, f (θ + 2 * Real.pi) = f θ := by
    intro θ
    dsimp only [f]
    have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop
  have hg_per : ∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ := by
    intro θ
    dsimp only [g]
    congr 1
    have harg : (-2 * ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        (-2 * (θ : ℂ) * Complex.I) + (-2 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hg_lower : ∀ θ : ℝ, 2 * d * r ^ 2 ≤ ‖g θ‖ := by
    intro θ
    dsimp only [g]
    have harg : -2 * (θ : ℂ) * Complex.I = ((-2 * θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [ha₀_def, harg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r),
      Complex.norm_exp_ofReal_mul_I, mul_one]
    calc 2 * d * r ^ 2 = r ^ 2 * (2 * d) := by ring
      _ ≤ r ^ 2 * ‖c₀‖ := mul_le_mul_of_nonneg_left hc₀_lower (sq_nonneg r)
  let H₁ : ℝ → ℝ → ℂ := fun t θ ↦ ((1 - t : ℝ) : ℂ) * g θ + (t : ℂ) * f θ
  have hH₁_cont : Continuous (Function.uncurry H₁) :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul
      (hg_cont.comp continuous_snd)).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul (hf_cont.comp continuous_snd))
  have hH₁_per : ∀ t θ : ℝ, H₁ t (θ + 2 * Real.pi) = H₁ t θ := fun t θ ↦ by
    dsimp only [H₁]
    rw [hg_per, hf_per]
  have hH₁_nz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, H₁ t θ ≠ 0 := by
    intro t ht θ
    dsimp only [H₁]
    refine zero_free_straight_line_homotopy ?_ t ht θ
    intro φ
    have hquad : g φ =
        (star ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) ^ 2 * c₀ := by
      dsimp only [g]
      rw [ha₀_def, star_mul', Complex.star_def, Complex.conj_ofReal,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      have hexp2 : (Complex.exp ((φ : ℂ) * (-Complex.I))) ^ 2 =
          Complex.exp (-2 * (φ : ℂ) * Complex.I) := by
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [mul_pow, hexp2]
      push_cast
      ring
    have h1 : ‖f φ - g φ‖ ≤ d * r ^ 2 := by
      dsimp only [f]
      rw [hquad]
      exact happrox φ
    have h2 : 2 * d * r ^ 2 ≤ ‖g φ‖ := hg_lower φ
    have hpos : 0 < d * r ^ 2 := by positivity
    rw [norm_sub_rev]
    linarith only [h1, h2, hpos]
  let H₂ : ℝ → ℝ → ℂ := fun t θ ↦
    F ((((1 - t) * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hH₂_cont : Continuous (Function.uncurry H₂) := by
    have harg : Continuous fun p : ℝ × ℝ ↦
        (((1 - p.1) * r : ℝ) : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp
        ((continuous_const.sub continuous_fst).mul continuous_const)).mul
        (((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).cexp)
    exact hF_cont.comp harg
  have hH₂_zero : ∀ θ : ℝ, H₂ 0 θ = f θ := by
    intro θ
    dsimp only [H₂, f]
    have h1 : (((1 - (0 : ℝ)) * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
        (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by simp
    rw [h1]
  have hH₂_one : ∀ θ : ℝ, H₂ 1 θ = F 0 := by
    intro θ
    dsimp only [H₂]
    simp
  have hH₂_per : ∀ t θ : ℝ, H₂ t (θ + 2 * Real.pi) = H₂ t θ := by
    intro t θ
    dsimp only [H₂]
    have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
  have hH₂_nz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, H₂ t θ ≠ 0 := by
    intro t ht θ
    dsimp only [H₂]
    refine hno_zero _ ?_
    have h1t : 0 ≤ 1 - t := by linarith only [ht.2]
    have h1t_le : 1 - t ≤ 1 := by linarith only [ht.1]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg h1t hr_pos.le),
      Complex.norm_exp_ofReal_mul_I, mul_one]
    nlinarith only [h1t, h1t_le, hr_pos]
  have h_match : ∀ θ : ℝ, H₁ 1 θ = H₂ 0 θ := fun θ ↦ by
    dsimp only [H₁]
    rw [hH₂_zero]
    simp
  have hH_cont : Continuous (Function.uncurry (fun t θ ↦ a₀⁻¹ * concatHomotopy H₁ H₂ t θ)) :=
    continuous_const.mul (continuous_uncurry_concatHomotopy hH₁_cont hH₂_cont h_match)
  have hH_per : ∀ t θ : ℝ,
      a₀⁻¹ * concatHomotopy H₁ H₂ t (θ + 2 * Real.pi) = a₀⁻¹ * concatHomotopy H₁ H₂ t θ :=
    fun t θ ↦ congrArg (a₀⁻¹ * ·) (concatHomotopy_periodic hH₁_per hH₂_per t θ)
  have hH_nz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, a₀⁻¹ * concatHomotopy H₁ H₂ t θ ≠ 0 :=
    fun t ht θ ↦ mul_ne_zero (inv_ne_zero ha₀_nz) (concatHomotopy_ne_zero hH₁_nz hH₂_nz ht θ)
  have hH_0 : ∀ θ : ℝ,
      a₀⁻¹ * concatHomotopy H₁ H₂ 0 θ = 1 * Complex.exp (-2 * (θ : ℂ) * Complex.I) := by
    intro θ
    rw [concatHomotopy_zero]
    dsimp only [H₁, g]
    simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero]
    rw [← mul_assoc, inv_mul_cancel₀ ha₀_nz, one_mul]
  have hH_1 : ∀ θ : ℝ, a₀⁻¹ * concatHomotopy H₁ H₂ 1 θ = a₀⁻¹ * F 0 := by
    intro θ
    rw [concatHomotopy_one, hH₂_one]
  exact not_zero_free_periodic_homotopy_neg_two_to_const
    hH_cont hH_per hH_nz one_ne_zero hH_0 hH_1

private lemma isClosed_antilinear_spatial_image_on_finDim {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →L⋆[ℂ] X) {M₁ M₂ : Submodule ℂ X} [FiniteDimensional ℂ M₁] [FiniteDimensional ℂ M₂]
    (hM₁_le_M₂ : M₁ ≤ M₂) (hA_M₁ : ∀ m ∈ M₁, A m ∈ M₂) :
    IsClosed {z : ℂ | ∃ (m : X) (xstar : StrongDual ℂ X),
      m ∈ M₁ ∧ (m, xstar) ∈ spatialPairSet X ∧ xstar (A m) = z} := by
  classical
  rw [← isSeqClosed_iff_isClosed]
  intro zk z hzk hz_lim
  choose mk xstark hmk_mem hmk_pair hmk_eq using hzk
  let mk₁ : ℕ → M₁ := fun k ↦ ⟨mk k, hmk_mem k⟩
  let fk₂ : ℕ → StrongDual ℂ M₂ := fun k ↦ (xstark k).comp M₂.subtypeL
  have hmk_bdd : ∀ k : ℕ, mk₁ k ∈ Metric.closedBall (0 : M₁) 1 := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_eq (hmk_pair k).1
  have hfk_bdd : ∀ k : ℕ, fk₂ k ∈ Metric.closedBall (0 : StrongDual ℂ M₂) 1 := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖fk₂ k‖ ≤ ‖xstark k‖ * ‖M₂.subtypeL‖ := (xstark k).opNorm_comp_le M₂.subtypeL
      _ ≤ 1 * 1 := mul_le_mul (le_of_eq (hmk_pair k).2.1)
          (Submodule.norm_subtypeL_le M₂) (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have : FiniteDimensional ℝ M₁ := Module.Finite.trans ℂ M₁
  have : ProperSpace M₁ := FiniteDimensional.proper ℝ M₁
  have : FiniteDimensional ℂ (StrongDual ℂ M₂) := Module.Finite.of_injective
    (ContinuousLinearMap.coeLM ℂ : StrongDual ℂ M₂ →ₗ[ℂ] Module.Dual ℂ M₂)
    fun f g h ↦ ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun h v
  have : FiniteDimensional ℝ (StrongDual ℂ M₂) := Module.Finite.trans ℂ (StrongDual ℂ M₂)
  have : ProperSpace (StrongDual ℂ M₂) := FiniteDimensional.proper ℝ (StrongDual ℂ M₂)
  obtain ⟨m₁, hm₁_ball, ns, hns, hm₁_lim⟩ :=
    (isCompact_closedBall (0 : M₁) 1).tendsto_subseq hmk_bdd
  obtain ⟨f₂, hf₂_ball, ks, hks, hf₂_lim⟩ :=
    (isCompact_closedBall (0 : StrongDual ℂ M₂) 1).tendsto_subseq (fun j ↦ hfk_bdd (ns j))
  let idx : ℕ → ℕ := fun j ↦ ns (ks j)
  have hm₁_sub : Tendsto (fun j ↦ mk₁ (idx j)) atTop (𝓝 m₁) := hm₁_lim.comp hks.tendsto_atTop
  have hf₂_sub : Tendsto (fun j ↦ fk₂ (idx j)) atTop (𝓝 f₂) := hf₂_lim
  have hm₁_norm : ‖(m₁ : X)‖ = 1 := by
    have hnorm_lim : Tendsto (fun j ↦ ‖(mk₁ (idx j) : X)‖) atTop (𝓝 ‖(m₁ : X)‖) :=
      hm₁_sub.norm
    have hconst : (fun j ↦ ‖(mk₁ (idx j) : X)‖) = fun _ ↦ (1 : ℝ) :=
      funext fun j ↦ (hmk_pair (idx j)).1
    rw [hconst] at hnorm_lim
    exact (tendsto_const_nhds_iff.mp hnorm_lim).symm
  let m₂ : M₂ := ⟨(m₁ : X), hM₁_le_M₂ m₁.2⟩
  have hm₂_sub : Tendsto (fun j ↦ (⟨mk (idx j), hM₁_le_M₂ (hmk_mem (idx j))⟩ : M₂))
      atTop (𝓝 m₂) := by
    rw [tendsto_subtype_rng]
    exact (continuous_subtype_val : Continuous (Subtype.val : M₁ → X)).continuousAt.tendsto.comp
      hm₁_sub
  have hf₂_m₂ : f₂ m₂ = 1 := by
    have hdiff_tendsto :
        Tendsto (fun j ↦ fk₂ (idx j) ⟨mk (idx j), hM₁_le_M₂ (hmk_mem (idx j))⟩ - f₂ m₂)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hf_norm0 : Tendsto (fun j ↦ ‖fk₂ (idx j) - f₂‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hf₂_sub)
      have hm_norm0 : Tendsto
          (fun j ↦ ‖(⟨mk (idx j), hM₁_le_M₂ (hmk_mem (idx j))⟩ : M₂) - m₂‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hm₂_sub)
      have hnorm_lim : Tendsto (fun j ↦ ‖fk₂ (idx j) - f₂‖ * 1 + ‖f₂‖ *
          ‖(⟨mk (idx j), hM₁_le_M₂ (hmk_mem (idx j))⟩ : M₂) - m₂‖) atTop (𝓝 0) := by
        have h1 := hf_norm0.mul (tendsto_const_nhds (x := (1 : ℝ)))
        have h2 := (tendsto_const_nhds (x := ‖f₂‖)).mul hm_norm0
        simpa using h1.add h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_lim
        (fun _ ↦ norm_nonneg _) fun j ↦ ?_
      let vj : M₂ := ⟨mk (idx j), hM₁_le_M₂ (hmk_mem (idx j))⟩
      have hsplit : fk₂ (idx j) vj - f₂ m₂ = (fk₂ (idx j) - f₂) vj + f₂ (vj - m₂) := by
        simp [sub_apply, map_sub]
      rw [hsplit]
      calc ‖(fk₂ (idx j) - f₂) vj + f₂ (vj - m₂)‖
          ≤ ‖(fk₂ (idx j) - f₂) vj‖ + ‖f₂ (vj - m₂)‖ := norm_add_le _ _
        _ ≤ ‖fk₂ (idx j) - f₂‖ * ‖vj‖ + ‖f₂‖ * ‖vj - m₂‖ :=
            add_le_add ((fk₂ (idx j) - f₂).le_opNorm vj) (f₂.le_opNorm (vj - m₂))
        _ = ‖fk₂ (idx j) - f₂‖ * 1 + ‖f₂‖ * ‖vj - m₂‖ := by
            have hvj_norm : ‖vj‖ = 1 := (hmk_pair (idx j)).1
            rw [hvj_norm]
    have heval : Tendsto (fun j ↦ fk₂ (idx j) ⟨mk (idx j), hM₁_le_M₂ (hmk_mem (idx j))⟩)
        atTop (𝓝 (f₂ m₂)) := tendsto_sub_nhds_zero_iff.mp hdiff_tendsto
    have hconst : (fun j ↦ fk₂ (idx j) ⟨mk (idx j), hM₁_le_M₂ (hmk_mem (idx j))⟩) =
        fun _ ↦ (1 : ℂ) := funext fun j ↦ (hmk_pair (idx j)).2.2
    rw [hconst] at heval
    exact (tendsto_const_nhds_iff.mp heval).symm
  have hf₂_norm : ‖f₂‖ = 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hf₂_ball
    refine le_antisymm hf₂_ball ?_
    have h1 : (1 : ℝ) = ‖f₂ m₂‖ := by simp [hf₂_m₂]
    calc (1 : ℝ) = ‖f₂ m₂‖ := h1
      _ ≤ ‖f₂‖ * ‖m₂‖ := f₂.le_opNorm m₂
      _ = ‖f₂‖ := by change ‖f₂‖ * ‖(m₁ : X)‖ = ‖f₂‖; rw [hm₁_norm, mul_one]
  have hf₂_Am : f₂ ⟨A (m₁ : X), hA_M₁ (m₁ : X) m₁.2⟩ = z := by
    let Am_target : M₂ := ⟨A (m₁ : X), hA_M₁ (m₁ : X) m₁.2⟩
    let Am_seq : ℕ → M₂ := fun j ↦ ⟨A (mk (idx j)), hA_M₁ (mk (idx j)) (hmk_mem (idx j))⟩
    have hAm_tendsto : Tendsto Am_seq atTop (𝓝 Am_target) := by
      rw [tendsto_subtype_rng]
      exact (A.continuous.comp
        (continuous_subtype_val : Continuous (Subtype.val : M₁ → X))).continuousAt.tendsto.comp
        hm₁_sub
    have hAm_bdd : ∀ j : ℕ, ‖Am_seq j‖ ≤ ‖A‖ := fun j ↦ by
      change ‖A (mk (idx j))‖ ≤ ‖A‖
      calc ‖A (mk (idx j))‖ ≤ ‖A‖ * ‖mk (idx j)‖ := A.le_opNorm _
        _ = ‖A‖ * 1 := by rw [(hmk_pair (idx j)).1]
        _ = ‖A‖ := mul_one _
    have hdiff_tendsto : Tendsto (fun j ↦ fk₂ (idx j) (Am_seq j) - f₂ Am_target)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hf_norm0 : Tendsto (fun j ↦ ‖fk₂ (idx j) - f₂‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hf₂_sub)
      have hAm_norm0 : Tendsto (fun j ↦ ‖Am_seq j - Am_target‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hAm_tendsto)
      have hnorm_lim : Tendsto (fun j ↦ ‖fk₂ (idx j) - f₂‖ * ‖A‖ + ‖f₂‖ *
          ‖Am_seq j - Am_target‖) atTop (𝓝 0) := by
        have h1 := hf_norm0.mul (tendsto_const_nhds (x := ‖A‖))
        have h2 := (tendsto_const_nhds (x := ‖f₂‖)).mul hAm_norm0
        simpa using h1.add h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_lim
        (fun _ ↦ norm_nonneg _) fun j ↦ ?_
      have hsplit : fk₂ (idx j) (Am_seq j) - f₂ Am_target =
          (fk₂ (idx j) - f₂) (Am_seq j) + f₂ (Am_seq j - Am_target) := by
        simp [sub_apply, map_sub]
      rw [hsplit]
      calc ‖(fk₂ (idx j) - f₂) (Am_seq j) + f₂ (Am_seq j - Am_target)‖
          ≤ ‖(fk₂ (idx j) - f₂) (Am_seq j)‖ + ‖f₂ (Am_seq j - Am_target)‖ := norm_add_le _ _
        _ ≤ ‖fk₂ (idx j) - f₂‖ * ‖Am_seq j‖ + ‖f₂‖ * ‖Am_seq j - Am_target‖ :=
            add_le_add ((fk₂ (idx j) - f₂).le_opNorm _) (f₂.le_opNorm _)
        _ ≤ ‖fk₂ (idx j) - f₂‖ * ‖A‖ + ‖f₂‖ * ‖Am_seq j - Am_target‖ := by
            gcongr
            exact hAm_bdd j
    have heval : Tendsto (fun j ↦ fk₂ (idx j) (Am_seq j)) atTop (𝓝 (f₂ Am_target)) :=
      tendsto_sub_nhds_zero_iff.mp hdiff_tendsto
    have hseq_eq : (fun j ↦ fk₂ (idx j) (Am_seq j)) = fun j ↦ zk (idx j) :=
      funext fun j ↦ hmk_eq (idx j)
    rw [hseq_eq] at heval
    exact tendsto_nhds_unique heval (hz_lim.comp (hns.comp hks).tendsto_atTop)
  obtain ⟨xstar, hxstar_ext, hxstar_norm⟩ := exists_extension_norm_eq M₂ f₂
  rw [hf₂_norm] at hxstar_norm
  refine ⟨(m₁ : X), xstar, m₁.2, ⟨hm₁_norm, hxstar_norm, ?_⟩, ?_⟩
  · simpa [m₂] using (hxstar_ext m₂).trans hf₂_m₂
  · simpa using (hxstar_ext ⟨A (m₁ : X), hA_M₁ (m₁ : X) m₁.2⟩).trans hf₂_Am

private lemma exists_spatialPair_antilinear_eq_zero_of_opNorm_le_one {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →L⋆[ℂ] X) (hA : ‖A‖ ≤ 1) {M₀ : Submodule ℂ X} [FiniteDimensional ℂ M₀]
    (hM₀ : 2 ≤ Module.rank ℂ M₀) :
    ∃ (m : X) (xstar : StrongDual ℂ X),
      m ∈ M₀ ⊔ Submodule.span ℂ (A '' (M₀ : Set X)) ∧
      (m, xstar) ∈ spatialPairSet X ∧
      xstar (A m) = 0 := by
  classical
  obtain ⟨x₀, y₀, hx₀, hy₀, hxy_li⟩ := exists_two_linIndep_unitVectors hM₀
  let x : X := (x₀ : X)
  let y : X := (y₀ : X)
  have hx_norm : ‖x‖ = 1 := hx₀
  have hy_norm : ‖y‖ = 1 := hy₀
  let M₁ : Submodule ℂ X := M₀ ⊔ Submodule.span ℂ (A '' (M₀ : Set X))
  have hM₁_fd : FiniteDimensional ℂ M₁ := by
    obtain ⟨M', hle, hmap, hfd⟩ :=
      exists_finDim_antilinear_image_sup M₀ (A : X →ₛₗ[starRingEnd ℂ] X)
    have hM₁_le : M₁ ≤ M' := sup_le hle (Submodule.span_le.mpr fun z ⟨m, hm, hz⟩ ↦ hz ▸ hmap m hm)
    exact Submodule.finiteDimensional_of_le hM₁_le
  have hA_M₀ : ∀ m ∈ M₀, A m ∈ M₁ := fun m hm ↦
    Submodule.mem_sup_right (Submodule.subset_span ⟨m, hm, rfl⟩)
  obtain ⟨M₂, hM₁_le_M₂, hA_M₁, hM₂_fd⟩ :=
    exists_finDim_antilinear_image_sup M₁ (A : X →ₛₗ[starRingEnd ℂ] X)
  let L : Set ℂ :=
    {z : ℂ | ∃ (m : X) (xstar : StrongDual ℂ X),
      m ∈ M₁ ∧ (m, xstar) ∈ spatialPairSet X ∧ xstar (A m) = z}
  have hL_closed : IsClosed L :=
    isClosed_antilinear_spatial_image_on_finDim A hM₁_le_M₂ hA_M₁
  by_contra h0_not_mem
  have h0_not_L : (0 : ℂ) ∉ L := fun ⟨m, xstar, hm, hpair, heq⟩ ↦
    h0_not_mem ⟨m, xstar, hm, hpair, heq⟩
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ :=
    Metric.isOpen_iff.mp (isOpen_compl_iff.mpr hL_closed) 0 h0_not_L
  let c : ℝ := r₀ / 2
  have hc_pos : 0 < c := by positivity
  have hL_gt_c : ∀ z ∈ L, c < ‖z‖ := by
    intro z hzL
    by_contra hle
    push Not at hle
    dsimp only [c] at hle
    have hz_ball : z ∈ Metric.ball (0 : ℂ) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    exact hr₀_ball hz_ball hzL
  let ε : ℝ := min (c ^ 2 / 256) (1 / 4)
  have hε_pos : 0 < ε := by positivity
  have hε_le_quarter : ε ≤ 1 / 4 := min_le_right _ _
  have hε_lt_c2 : ε < c ^ 2 / 128 := by
    have h1 : ε ≤ c ^ 2 / 256 := min_le_left _ _
    linarith
  obtain ⟨J, hJ_cont, hJ_zero, hJ_smul, hJ_norm_le, hJ_diag⟩ :=
    exists_smooth_complex_dualityMap M₁ hε_pos
  have hJ_norm_ge : ∀ u : M₁, (1 - ε) * ‖u‖ ≤ ‖J u‖ := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have h1 : (1 - ε) * ‖u‖ ^ 2 ≤ ‖J u u‖ := by
        have htri : ‖((‖u‖ : ℂ) ^ 2)‖ - ‖J u u‖ ≤ ‖J u u - ((‖u‖ : ℂ) ^ 2)‖ := by
          have hsub := norm_sub_norm_le ((‖u‖ : ℂ) ^ 2) (J u u)
          rwa [norm_sub_rev] at hsub
        have hsq : ‖((‖u‖ : ℂ) ^ 2)‖ = ‖u‖ ^ 2 := by simp
        rw [hsq] at htri
        have hd := hJ_diag u
        nlinarith
      have h2 : ‖J u u‖ ≤ ‖J u‖ * ‖u‖ := (J u).le_opNorm u
      nlinarith
  let Jtilde : M₁ → StrongDual ℂ M₁ := fun u ↦
    if u = 0 then 0 else (((‖u‖ / ‖J u‖ : ℝ) : ℂ) • J u)
  have hJ_nz : ∀ u : M₁, u ≠ 0 → ‖J u‖ ≠ 0 := by
    intro u hu
    have hpos : 0 < (1 - ε) * ‖u‖ := mul_pos (by linarith) (norm_pos_iff.mpr hu)
    linarith [hJ_norm_ge u]
  have hJtilde_zero : Jtilde 0 = 0 := by simp only [Jtilde, ↓reduceIte]
  have hJtilde_norm : ∀ u : M₁, ‖Jtilde u‖ = ‖u‖ := by
    intro u
    dsimp only [Jtilde]
    split_ifs with hu
    · simp [hu]
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg
        (div_nonneg (norm_nonneg _) (norm_nonneg _)),
        div_mul_cancel₀ _ (hJ_nz u hu)]
  have hJtilde_cont : Continuous Jtilde := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu : u = 0
    · subst hu
      rw [Metric.continuousAt_iff]
      intro η hη
      refine ⟨η, hη, fun w hw ↦ ?_⟩
      rw [hJtilde_zero, dist_zero_right, hJtilde_norm]
      rwa [dist_zero_right] at hw
    · have hopen : {w : M₁ | w ≠ 0} ∈ 𝓝 u := isOpen_ne.mem_nhds hu
      have hcont_on : ContinuousOn
          (fun w : M₁ ↦ (((‖w‖ / ‖J w‖ : ℝ) : ℂ) • J w)) {w : M₁ | w ≠ 0} := by
        refine ContinuousOn.smul
          (Complex.continuous_ofReal.comp_continuousOn
            (continuous_norm.continuousOn.div
              (continuous_norm.comp_continuousOn hJ_cont.continuousOn)
              fun w hw ↦ hJ_nz w hw))
          hJ_cont.continuousOn
      have heq_nhds : Jtilde =ᶠ[𝓝 u] fun w : M₁ ↦ (((‖w‖ / ‖J w‖ : ℝ) : ℂ) • J w) :=
        Filter.eventuallyEq_of_mem hopen fun w hw ↦ by
          have hw' : w ≠ 0 := hw
          simp only [Jtilde, hw', ↓reduceIte]
      exact (hcont_on.continuousAt hopen).congr_of_eventuallyEq heq_nhds
  have hJtilde_smul : ∀ (α : ℂ) (u : M₁), Jtilde (α • u) = star α • Jtilde u := by
    intro α u
    by_cases hα : α = 0
    · simp only [Jtilde, hα, zero_smul, ↓reduceIte, star_zero]
    · by_cases hu : u = 0
      · simp only [Jtilde, hu, smul_zero, ↓reduceIte]
      · have hau : α • u ≠ 0 := smul_ne_zero hα hu
        simp only [Jtilde, hau, hu, ↓reduceIte, hJ_smul, norm_smul, norm_star, smul_smul]
        congr 1
        have ha_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
        have ha_nz : (‖α‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
        push_cast
        field_simp [ha_nz, Complex.ofReal_ne_zero.mpr (hJ_nz u hu)]
  have hJtilde_sub_J : ∀ u : M₁, ‖Jtilde u - J u‖ ≤ ε * ‖u‖ := by
    intro u
    by_cases hu : u = 0
    · simp only [Jtilde, hu, ↓reduceIte, hJ_zero, sub_self, norm_zero, mul_zero, le_rfl]
    · have hJ_pos : 0 < ‖J u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hJ_nz u hu))
      have hdiff : Jtilde u - J u = ((((‖u‖ - ‖J u‖) / ‖J u‖ : ℝ) : ℂ) • J u) := by
        simp only [Jtilde, hu, ↓reduceIte]
        conv_lhs => rhs; rw [← one_smul ℂ (J u)]
        rw [← sub_smul]
        congr 1
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr (hJ_nz u hu)]
      rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg hJ_pos.le,
        div_mul_cancel₀ _ hJ_pos.ne', abs_le]
      have hlo := hJ_norm_ge u
      have hhi := hJ_norm_le u
      exact ⟨by nlinarith, by nlinarith⟩
  have hJtilde_unit : ∀ u : M₁, ‖u‖ = 1 → ‖Jtilde u u - 1‖ ≤ 2 * ε := by
    intro u hu
    have hsplit : Jtilde u u - 1 = (Jtilde u - J u) u + (J u u - ((‖u‖ : ℂ) ^ 2)) := by
      simp [hu, sub_apply]
    rw [hsplit]
    calc ‖(Jtilde u - J u) u + (J u u - ((‖u‖ : ℂ) ^ 2))‖
        ≤ ‖(Jtilde u - J u) u‖ + ‖J u u - ((‖u‖ : ℂ) ^ 2)‖ := norm_add_le _ _
      _ ≤ ‖Jtilde u - J u‖ * ‖u‖ + ε * ‖u‖ ^ 2 :=
          add_le_add ((Jtilde u - J u).le_opNorm u) (hJ_diag u)
      _ ≤ (ε * ‖u‖) * ‖u‖ + ε * ‖u‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right (hJtilde_sub_J u) (norm_nonneg u)) le_rfl
      _ = 2 * ε := by rw [hu]; ring
  let x₁ : M₁ := ⟨x, Submodule.mem_sup_left x₀.2⟩
  let y₁ : M₁ := ⟨y, Submodule.mem_sup_left y₀.2⟩
  let Ay₁ : M₁ := ⟨A y, hA_M₀ y y₀.2⟩
  have hy₁_norm : ‖y₁‖ = 1 := hy_norm
  have hAy₁_norm : ‖Ay₁‖ ≤ 1 := by
    change ‖A y‖ ≤ 1
    calc ‖A y‖ ≤ ‖A‖ * ‖y‖ := A.le_opNorm y
      _ ≤ 1 * 1 := mul_le_mul hA (le_of_eq hy_norm) (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have h_gt_half_c : c / 2 < ‖Jtilde y₁ Ay₁‖ := by
    have hbpb_in : ‖Jtilde y₁ y₁ - 1‖ < (c / 4) ^ 2 / 4 := by
      have h1 := hJtilde_unit y₁ hy₁_norm
      linarith
    obtain ⟨v₁, vstar₁, hv₁_pair, hv₁_dist, hvstar₁_dist⟩ :=
      bishop_phelps_bollobas (x := y₁) (x' := Jtilde y₁) (by positivity) hy₁_norm.le
        (hJtilde_norm y₁ ▸ hy₁_norm) hbpb_in
    obtain ⟨xstar, hxstar_ext, hxstar_norm⟩ := exists_extension_norm_eq M₁ vstar₁
    rw [hv₁_pair.2.1] at hxstar_norm
    have hv_pair_X : ((v₁ : X), xstar) ∈ spatialPairSet X :=
      ⟨hv₁_pair.1, hxstar_norm, by simpa using (hxstar_ext v₁).trans hv₁_pair.2.2⟩
    have hL_mem : xstar (A (v₁ : X)) ∈ L := ⟨(v₁ : X), xstar, v₁.2, hv_pair_X, rfl⟩
    have hc_lt := hL_gt_c _ hL_mem
    have h1 : ‖xstar (A (v₁ : X)) - xstar (A y)‖ < c / 4 := by
      calc ‖xstar (A (v₁ : X)) - xstar (A y)‖
          = ‖xstar (A ((v₁ : X) - y))‖ := by rw [← map_sub, ← map_sub]
        _ ≤ ‖xstar‖ * ‖A ((v₁ : X) - y)‖ := xstar.le_opNorm _
        _ ≤ 1 * (‖A‖ * ‖(v₁ : X) - y‖) :=
            mul_le_mul (le_of_eq hxstar_norm) (A.le_opNorm _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (1 * ‖v₁ - y₁‖) := by
            have hsub : ‖(v₁ : X) - y‖ = ‖v₁ - y₁‖ := rfl
            rw [hsub]
            gcongr
        _ < c / 4 := by simpa only [one_mul] using hv₁_dist
    have h2 : ‖vstar₁ Ay₁ - Jtilde y₁ Ay₁‖ < c / 4 := by
      calc ‖vstar₁ Ay₁ - Jtilde y₁ Ay₁‖
          = ‖(vstar₁ - Jtilde y₁) Ay₁‖ := rfl
        _ ≤ ‖vstar₁ - Jtilde y₁‖ * ‖Ay₁‖ := (vstar₁ - Jtilde y₁).le_opNorm Ay₁
        _ ≤ ‖vstar₁ - Jtilde y₁‖ * 1 :=
            mul_le_mul_of_nonneg_left hAy₁_norm (norm_nonneg _)
        _ < c / 4 := by simpa using hvstar₁_dist
    have hxstar_Ay : xstar (A y) = vstar₁ Ay₁ := by
      simpa [Ay₁] using hxstar_ext Ay₁
    have htri : ‖xstar (A (v₁ : X))‖ ≤
        ‖xstar (A (v₁ : X)) - xstar (A y)‖ + ‖vstar₁ Ay₁ - Jtilde y₁ Ay₁‖ + ‖Jtilde y₁ Ay₁‖ := by
      calc ‖xstar (A (v₁ : X))‖
          = ‖(xstar (A (v₁ : X)) - xstar (A y)) +
              (vstar₁ Ay₁ - Jtilde y₁ Ay₁) + Jtilde y₁ Ay₁‖ := by
              rw [hxstar_Ay]; ring_nf
        _ ≤ ‖(xstar (A (v₁ : X)) - xstar (A y)) + (vstar₁ Ay₁ - Jtilde y₁ Ay₁)‖ +
              ‖Jtilde y₁ Ay₁‖ := norm_add_le _ _
        _ ≤ ‖xstar (A (v₁ : X)) - xstar (A y)‖ + ‖vstar₁ Ay₁ - Jtilde y₁ Ay₁‖ +
              ‖Jtilde y₁ Ay₁‖ := add_le_add (norm_add_le _ _) le_rfl
    linarith only [hc_lt, h1, h2, htri]
  let A₀ : M₀ →L⋆[ℂ] M₁ := restrictAntilinearToSubmodule A hA_M₀
  have hA₀_norm : ‖A₀‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun m ↦ ?_
    change ‖A (m : X)‖ ≤ 1 * ‖(m : X)‖
    calc ‖A (m : X)‖ ≤ ‖A‖ * ‖(m : X)‖ := A.le_opNorm (m : X)
      _ ≤ 1 * ‖(m : X)‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  let incl : M₀ →L[ℂ] M₁ :=
    { toLinearMap :=
        { toFun := fun m ↦ ⟨(m : X), Submodule.mem_sup_left m.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := continuous_subtype_val.subtype_mk _ }
  let F : ℂ → ℂ := fun lam ↦ Jtilde (incl (x₀ + lam • y₀)) (A₀ (x₀ + lam • y₀))
  let G : ℂ → ℂ := fun lam ↦ Jtilde (incl (lam • y₀)) (A₀ (lam • y₀))
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro lam₀
    have h1 : Continuous fun lam : ℂ ↦ incl (x₀ + lam • y₀) :=
      incl.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    have h2 : Continuous fun lam : ℂ ↦ A₀ (x₀ + lam • y₀) :=
      A₀.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    rw [Metric.continuousAt_iff]
    intro η hη
    let f₀ : StrongDual ℂ M₁ := Jtilde (incl (x₀ + lam₀ • y₀))
    let v₀ : M₁ := A₀ (x₀ + lam₀ • y₀)
    have h1_at := Metric.continuousAt_iff.mp ((hJtilde_cont.comp h1).continuousAt (x := lam₀))
    have h2_at := Metric.continuousAt_iff.mp (h2.continuousAt (x := lam₀))
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := h2_at 1 zero_lt_one
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
      h2_at (η / (2 * (‖f₀‖ + 1))) (div_pos hη (by positivity))
    obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ :=
      h1_at (η / (2 * (‖v₀‖ + 2))) (div_pos hη (by positivity))
    refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos), fun lam hlam ↦ ?_⟩
    have hlam1 : dist lam lam₀ < δ₁ := lt_of_lt_of_le hlam (min_le_left _ _)
    have hlam2 : dist lam lam₀ < δ₂ :=
      lt_of_lt_of_le hlam ((min_le_right _ _).trans (min_le_left _ _))
    have hlam3 : dist lam lam₀ < δ₃ :=
      lt_of_lt_of_le hlam ((min_le_right _ _).trans (min_le_right _ _))
    let f₁ : StrongDual ℂ M₁ := Jtilde (incl (x₀ + lam • y₀))
    let v₁ : M₁ := A₀ (x₀ + lam • y₀)
    have hv₁_bdd : ‖v₁‖ ≤ ‖v₀‖ + 1 := by
      have hsub : ‖v₁ - v₀‖ < 1 := by
        rw [← dist_eq_norm]
        exact hδ₁ hlam1
      linarith [norm_sub_norm_le v₁ v₀]
    have hterm1 : ‖f₀ (v₁ - v₀)‖ < η / 2 := by
      have hv_lt : ‖v₁ - v₀‖ < η / (2 * (‖f₀‖ + 1)) := by
        rw [← dist_eq_norm]
        exact hδ₂ hlam2
      calc ‖f₀ (v₁ - v₀)‖ ≤ ‖f₀‖ * ‖v₁ - v₀‖ := f₀.le_opNorm _
        _ < (‖f₀‖ + 1) * (η / (2 * (‖f₀‖ + 1))) := by
            nlinarith [norm_nonneg f₀, norm_nonneg (v₁ - v₀)]
        _ = η / 2 := by field_simp [show ‖f₀‖ + 1 ≠ 0 by positivity]
    have hterm2 : ‖(f₁ - f₀) v₁‖ < η / 2 := by
      have hf_lt : ‖f₁ - f₀‖ < η / (2 * (‖v₀‖ + 2)) := by
        rw [← dist_eq_norm]
        exact hδ₃ hlam3
      calc ‖(f₁ - f₀) v₁‖ ≤ ‖f₁ - f₀‖ * ‖v₁‖ := (f₁ - f₀).le_opNorm _
        _ < (η / (2 * (‖v₀‖ + 2))) * (‖v₀‖ + 2) := by
            nlinarith [norm_nonneg (f₁ - f₀), norm_nonneg v₁]
        _ = η / 2 := by field_simp [show ‖v₀‖ + 2 ≠ 0 by positivity]
    have hsplit : F lam - F lam₀ = f₀ (v₁ - v₀) + (f₁ - f₀) v₁ := by
      simp only [F, f₁, f₀, v₁, v₀, map_sub, sub_apply]
      ring
    rw [dist_eq_norm, hsplit]
    calc ‖f₀ (v₁ - v₀) + (f₁ - f₀) v₁‖
        ≤ ‖f₀ (v₁ - v₀)‖ + ‖(f₁ - f₀) v₁‖ := norm_add_le _ _
      _ < η / 2 + η / 2 := add_lt_add hterm1 hterm2
      _ = η := add_halves η
  have hG_formula : ∀ lam : ℂ, G lam = (star lam) ^ 2 * Jtilde y₁ Ay₁ := by
    intro lam
    have h_incl : incl (lam • y₀) = lam • y₁ := rfl
    have h_A₀ : A₀ (lam • y₀) = star lam • Ay₁ := Subtype.ext (map_smulₛₗ A lam (y₀ : X))
    dsimp only [G]
    rw [h_incl, h_A₀, hJtilde_smul, smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hG_lower : ∀ lam : ℂ, (c / 2) * ‖lam‖ ^ 2 ≤ ‖G lam‖ := by
    intro lam
    rw [hG_formula, norm_mul, norm_pow, norm_star]
    calc (c / 2) * ‖lam‖ ^ 2 = ‖lam‖ ^ 2 * (c / 2) := by ring
      _ ≤ ‖lam‖ ^ 2 * ‖Jtilde y₁ Ay₁‖ :=
          mul_le_mul_of_nonneg_left h_gt_half_c.le (sq_nonneg _)
  have hFG_diff_bound : ∀ lam : ℂ,
      ‖F lam - G lam‖ ≤
        (‖lam‖ + 1) + ‖lam‖ * ‖Jtilde (x₁ + lam • y₁) - Jtilde (lam • y₁)‖ := by
    intro lam
    have h_incl_x₀ : incl x₀ = x₁ := rfl
    have h_incl_y : incl (lam • y₀) = lam • y₁ := rfl
    have hsplit : F lam - G lam =
        Jtilde (x₁ + lam • y₁) (A₀ x₀) +
          (Jtilde (x₁ + lam • y₁) - Jtilde (lam • y₁)) (A₀ (lam • y₀)) := by
      simp only [F, G, h_incl_y, map_add, sub_apply, h_incl_x₀]
      abel
    have hterm1 : ‖Jtilde (x₁ + lam • y₁) (A₀ x₀)‖ ≤ ‖lam‖ + 1 := by
      calc ‖Jtilde (x₁ + lam • y₁) (A₀ x₀)‖
          ≤ ‖Jtilde (x₁ + lam • y₁)‖ * ‖A₀ x₀‖ := (Jtilde (x₁ + lam • y₁)).le_opNorm _
        _ = ‖x₁ + lam • y₁‖ * ‖A₀ x₀‖ := by rw [hJtilde_norm]
        _ ≤ (‖x₁‖ + ‖lam • y₁‖) * 1 := by
            refine mul_le_mul (norm_add_le _ _) ?_ (norm_nonneg _) (by positivity)
            calc ‖A₀ x₀‖ ≤ ‖A₀‖ * ‖x₀‖ := A₀.le_opNorm x₀
              _ ≤ 1 * 1 := mul_le_mul hA₀_norm (le_of_eq hx₀) (norm_nonneg _) zero_le_one
              _ = 1 := mul_one 1
        _ = ‖lam‖ + 1 := by rw [norm_smul, show ‖x₁‖ = 1 from hx_norm, hy₁_norm]; ring
    have hterm2 : ‖(Jtilde (x₁ + lam • y₁) - Jtilde (lam • y₁)) (A₀ (lam • y₀))‖ ≤
        ‖lam‖ * ‖Jtilde (x₁ + lam • y₁) - Jtilde (lam • y₁)‖ := by
      have hA_bound : ‖A₀ (lam • y₀)‖ ≤ ‖lam‖ := by
        calc ‖A₀ (lam • y₀)‖
            ≤ ‖A₀‖ * ‖lam • y₀‖ := A₀.le_opNorm _
          _ ≤ 1 * ‖lam • y₀‖ := mul_le_mul_of_nonneg_right hA₀_norm (norm_nonneg _)
          _ = ‖lam‖ := by rw [norm_smul, hy₀]; ring
      calc ‖(Jtilde (x₁ + lam • y₁) - Jtilde (lam • y₁)) (A₀ (lam • y₀))‖
          ≤ ‖Jtilde (x₁ + lam • y₁) - Jtilde (lam • y₁)‖ * ‖A₀ (lam • y₀)‖ :=
            (Jtilde (x₁ + lam • y₁) - Jtilde (lam • y₁)).le_opNorm _
        _ ≤ ‖Jtilde (x₁ + lam • y₁) - Jtilde (lam • y₁)‖ * ‖lam‖ :=
            mul_le_mul_of_nonneg_left hA_bound (norm_nonneg _)
        _ = ‖lam‖ * ‖Jtilde (x₁ + lam • y₁) - Jtilde (lam • y₁)‖ := by ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  have : FiniteDimensional ℝ M₁ := Module.Finite.trans ℂ M₁
  have : ProperSpace M₁ := FiniteDimensional.proper ℝ M₁
  have hunif : UniformContinuousOn Jtilde (Metric.closedBall (0 : M₁) 2) :=
    (isCompact_closedBall (0 : M₁) 2).uniformContinuousOn_of_continuous hJtilde_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hunif (c / 8) (by positivity)
  let δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := by positivity
  let r : ℝ := max (δ⁻¹ + 1) (16 / c + 1)
  have hr_pos : 0 < r := by positivity
  have hr_gt_one : 1 < r := by
    have h1 : δ⁻¹ + 1 ≤ r := le_max_left _ _
    have h2 : 0 < δ⁻¹ := inv_pos.mpr hδ_pos
    linarith only [h1, h2]
  have hr_inv_lt_δ : r⁻¹ < δ := by
    have h1 : δ⁻¹ + 1 ≤ r := le_max_left _ _
    rw [inv_lt_comm₀ hr_pos hδ_pos]
    linarith
  have hr_gt_sixteen_c : 16 / c < r := by
    have h2 : 16 / c + 1 ≤ r := le_max_right _ _
    linarith
  have hFG_on_circle : ∀ θ : ℝ,
      let lam := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      ‖F lam - G lam‖ ≤ (c / 4) * r ^ 2 := by
    intro θ lam
    have hlam_norm : ‖lam‖ = r := by
      simp [lam, abs_of_pos hr_pos, Complex.norm_exp_ofReal_mul_I]
    have hlam_nz : lam ≠ 0 := norm_ne_zero_iff.mp (by rw [hlam_norm]; exact hr_pos.ne')
    have hinv_norm : ‖lam⁻¹‖ = r⁻¹ := by rw [norm_inv, hlam_norm]
    have hu_ball : lam⁻¹ • x₁ + y₁ ∈ Metric.closedBall (0 : M₁) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖lam⁻¹ • x₁ + y₁‖ ≤ ‖lam⁻¹ • x₁‖ + ‖y₁‖ := norm_add_le _ _
        _ = r⁻¹ * 1 + 1 := by rw [norm_smul, hinv_norm, show ‖x₁‖ = 1 from hx_norm, hy₁_norm]
        _ ≤ δ + 1 := by linarith
        _ ≤ 2 := by have : δ ≤ 1 := min_le_right _ _; linarith
    have hy_ball : y₁ ∈ Metric.closedBall (0 : M₁) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right, hy₁_norm]
      norm_num
    have hdist_lt : dist (lam⁻¹ • x₁ + y₁) y₁ < δ₀ := by
      rw [dist_eq_norm, add_sub_cancel_right, norm_smul, hinv_norm,
        show ‖x₁‖ = 1 from hx_norm, mul_one]
      exact lt_of_lt_of_le hr_inv_lt_δ (min_le_left _ _)
    have hJ_close : ‖Jtilde (lam⁻¹ • x₁ + y₁) - Jtilde y₁‖ < c / 8 := by
      rw [← dist_eq_norm]
      exact hδ₀ _ hu_ball _ hy_ball hdist_lt
    have hscale : Jtilde (x₁ + lam • y₁) - Jtilde (lam • y₁) =
        star lam • (Jtilde (lam⁻¹ • x₁ + y₁) - Jtilde y₁) := by
      have h1 : x₁ + lam • y₁ = lam • (lam⁻¹ • x₁ + y₁) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hlam_nz, one_smul]
      rw [h1, hJtilde_smul, hJtilde_smul, ← smul_sub]
    have hJ_scaled_le : ‖Jtilde (x₁ + lam • y₁) - Jtilde (lam • y₁)‖ ≤ (c / 8) * r := by
      rw [hscale, norm_smul, norm_star, hlam_norm]
      calc r * ‖Jtilde (lam⁻¹ • x₁ + y₁) - Jtilde y₁‖
          ≤ r * (c / 8) := mul_le_mul_of_nonneg_left hJ_close.le hr_pos.le
        _ = (c / 8) * r := by ring
    have hdiff := hFG_diff_bound lam
    rw [hlam_norm] at hdiff
    have hprod : r * ‖Jtilde (x₁ + lam • y₁) - Jtilde (lam • y₁)‖ ≤ r * ((c / 8) * r) :=
      mul_le_mul_of_nonneg_left hJ_scaled_le hr_pos.le
    have h16 : 16 < c * r := by
      have hmul : (16 / c) * c < r * c := mul_lt_mul_of_pos_right hr_gt_sixteen_c hc_pos
      have hdiv : (16 / c) * c = 16 := div_mul_cancel₀ 16 hc_pos.ne'
      rw [mul_comm r c] at hmul
      linarith only [hmul, hdiv]
    have h16r : 16 * r < (c * r) * r := mul_lt_mul_of_pos_right h16 hr_pos
    linarith only [hdiff, hprod, h16r, hr_gt_one]
  have hF_exists_zero : ∃ μ : ℂ, ‖μ‖ ≤ r ∧ F μ = 0 :=
    exists_zero_of_circle_approx_quad_anti (c₀ := Jtilde y₁ Ay₁)
      (a₀ := ((r ^ 2 : ℝ) : ℂ) * Jtilde y₁ Ay₁)
      (d := c / 4) hF_cont hr_pos (by positivity) (by linarith) rfl fun θ ↦ by
        have h1 := hFG_on_circle θ
        dsimp only at h1
        rwa [hG_formula] at h1
  obtain ⟨μ, _, hFμ⟩ := hF_exists_zero
  let w₀ : M₀ := x₀ + μ • y₀
  have hw₀_nz : w₀ ≠ 0 := hxy_li μ
  let u₀ : M₀ := (‖w₀‖⁻¹ : ℝ) • w₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_nz)]
  let u₁ : M₁ := incl u₀
  have hu₁_norm : ‖u₁‖ = 1 := hu₀_norm
  have hAu₀_norm : ‖A₀ u₀‖ ≤ 1 := by
    calc ‖A₀ u₀‖ ≤ ‖A₀‖ * ‖u₀‖ := A₀.le_opNorm u₀
      _ ≤ 1 * 1 := mul_le_mul hA₀_norm (le_of_eq hu₀_norm) (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hJtilde_u₁_Au₀ : Jtilde u₁ (A₀ u₀) = 0 := by
    have h_incl : u₁ = ((‖w₀‖⁻¹ : ℝ) : ℂ) • incl w₀ := by
      ext
      simp only [u₁, incl, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        u₀, Submodule.coe_smul_of_tower, Complex.coe_smul]
    have h_A₀ : A₀ u₀ = ((‖w₀‖⁻¹ : ℝ) : ℂ) • A₀ w₀ := by
      ext
      change A ((u₀ : M₀) : X) = ((‖w₀‖⁻¹ : ℝ) : ℂ) • A ((w₀ : M₀) : X)
      have hcoe : ((u₀ : M₀) : X) = ((‖w₀‖⁻¹ : ℝ) : ℂ) • ((w₀ : M₀) : X) := by
        simp only [u₀, Submodule.coe_smul_of_tower, Complex.coe_smul]
      rw [hcoe, map_smulₛₗ, Complex.conj_ofReal]
    rw [h_incl, h_A₀, hJtilde_smul, smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
    change _ * (_ * F μ) = 0
    rw [hFμ, mul_zero, mul_zero]
  have hbpb_in₂ : ‖Jtilde u₁ u₁ - 1‖ < (3 * Real.sqrt ε) ^ 2 / 4 := by
    have h1 : ‖Jtilde u₁ u₁ - 1‖ ≤ 2 * ε := hJtilde_unit u₁ hu₁_norm
    have hsq : (3 * Real.sqrt ε) ^ 2 / 4 = (9 / 4) * ε := by
      rw [mul_pow, Real.sq_sqrt hε_pos.le]
      ring
    rw [hsq]
    exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_right (by norm_num) hε_pos)
  obtain ⟨v₁, vstar₁, hv₁_pair, hv₁_dist, hvstar₁_dist⟩ :=
    bishop_phelps_bollobas (x := u₁) (x' := Jtilde u₁) (by positivity) hu₁_norm.le
      (hJtilde_norm u₁ ▸ hu₁_norm) hbpb_in₂
  obtain ⟨xstar, hxstar_ext, hxstar_norm⟩ := exists_extension_norm_eq M₁ vstar₁
  rw [hv₁_pair.2.1] at hxstar_norm
  have hv_pair_X : ((v₁ : X), xstar) ∈ spatialPairSet X :=
    ⟨hv₁_pair.1, hxstar_norm, by simpa using (hxstar_ext v₁).trans hv₁_pair.2.2⟩
  have hL_mem : xstar (A (v₁ : X)) ∈ L := ⟨(v₁ : X), xstar, v₁.2, hv_pair_X, rfl⟩
  have hc_lt := hL_gt_c _ hL_mem
  have h1 : ‖xstar (A (v₁ : X)) - xstar (A (u₀ : X))‖ < 3 * Real.sqrt ε := by
    calc ‖xstar (A (v₁ : X)) - xstar (A (u₀ : X))‖
        = ‖xstar (A ((v₁ : X) - (u₀ : X)))‖ := by rw [← map_sub, ← map_sub]
      _ ≤ ‖xstar‖ * ‖A ((v₁ : X) - (u₀ : X))‖ := xstar.le_opNorm _
      _ ≤ 1 * (‖A‖ * ‖(v₁ : X) - (u₀ : X)‖) :=
          mul_le_mul (le_of_eq hxstar_norm) (A.le_opNorm _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (1 * ‖v₁ - u₁‖) := by
          have hsub : ‖(v₁ : X) - (u₀ : X)‖ = ‖v₁ - u₁‖ := rfl
          rw [hsub]
          gcongr
      _ < 3 * Real.sqrt ε := by simpa using hv₁_dist
  have h2 : ‖vstar₁ (A₀ u₀) - Jtilde u₁ (A₀ u₀)‖ < 3 * Real.sqrt ε := by
    calc ‖vstar₁ (A₀ u₀) - Jtilde u₁ (A₀ u₀)‖
        = ‖(vstar₁ - Jtilde u₁) (A₀ u₀)‖ := rfl
      _ ≤ ‖vstar₁ - Jtilde u₁‖ * ‖A₀ u₀‖ := (vstar₁ - Jtilde u₁).le_opNorm _
      _ ≤ ‖vstar₁ - Jtilde u₁‖ * 1 := mul_le_mul_of_nonneg_left hAu₀_norm (norm_nonneg _)
      _ < 3 * Real.sqrt ε := by simpa using hvstar₁_dist
  have hxstar_Au : xstar (A (u₀ : X)) = vstar₁ (A₀ u₀) := hxstar_ext (A₀ u₀)
  have hsqrt_le : Real.sqrt ε ≤ c / 16 := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : ε ≤ c ^ 2 / 256 := min_le_left _ _
    linarith only [h1]
  have htri : ‖xstar (A (v₁ : X))‖ ≤
      ‖xstar (A (v₁ : X)) - xstar (A (u₀ : X))‖ + ‖vstar₁ (A₀ u₀) - Jtilde u₁ (A₀ u₀)‖ +
        ‖Jtilde u₁ (A₀ u₀)‖ := by
    calc ‖xstar (A (v₁ : X))‖
        = ‖(xstar (A (v₁ : X)) - xstar (A (u₀ : X))) +
            (vstar₁ (A₀ u₀) - Jtilde u₁ (A₀ u₀)) + Jtilde u₁ (A₀ u₀)‖ := by
            rw [hxstar_Au]; ring_nf
      _ ≤ ‖(xstar (A (v₁ : X)) - xstar (A (u₀ : X))) +
            (vstar₁ (A₀ u₀) - Jtilde u₁ (A₀ u₀))‖ + ‖Jtilde u₁ (A₀ u₀)‖ := norm_add_le _ _
      _ ≤ ‖xstar (A (v₁ : X)) - xstar (A (u₀ : X))‖ +
            ‖vstar₁ (A₀ u₀) - Jtilde u₁ (A₀ u₀)‖ + ‖Jtilde u₁ (A₀ u₀)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
  rw [hJtilde_u₁_Au₀, norm_zero, add_zero] at htri
  rw [hJtilde_u₁_Au₀] at h2
  linarith only [hc_lt, h1, h2, hsqrt_le, htri, hc_pos]

end Helpers

/-! ### Theorem 5.6: Zero containment in the numerical range of antilinear operators -/

section AntilinearZero

/-- **Theorem 5.6** (`main.tex:601-605`, localized form): given a continuous antilinear
operator `A : X →L⋆[ℂ] X` on a complex Banach space `X` and a finite-dimensional submodule
`M₀ ≤ X` of rank at least `2`, there exists `(m, x^*) ∈ Π(X)` with `m ∈ M₀ ⊔ span ℂ (A '' M₀)`
and `x^*(A m) = 0`. -/
theorem exists_spatialPair_antilinear_eq_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (A : X →L⋆[ℂ] X) {M₀ : Submodule ℂ X}
    [FiniteDimensional ℂ M₀] (hM₀ : 2 ≤ Module.rank ℂ M₀) :
    ∃ (m : X) (xstar : StrongDual ℂ X),
      m ∈ M₀ ⊔ Submodule.span ℂ (A '' (M₀ : Set X)) ∧
      (m, xstar) ∈ spatialPairSet X ∧
      xstar (A m) = 0 := by
  by_cases hA : A = 0
  · obtain ⟨x₀, _, hx₀, _, _⟩ := exists_two_linIndep_unitVectors hM₀
    have hx₀_X : ‖(x₀ : X)‖ = 1 := hx₀
    obtain ⟨xstar, hxstar_norm, hxstar_apply⟩ :=
      exists_dual_vector ℂ (x₀ : X) (by rw [hx₀_X]; exact one_ne_zero)
    simp only [hx₀_X] at hxstar_apply
    refine ⟨(x₀ : X), xstar, Submodule.mem_sup_left x₀.2, ⟨hx₀_X, hxstar_norm, hxstar_apply⟩, ?_⟩
    simp [hA]
  · let C : ℝ := ‖A‖
    have hC_pos : 0 < C := norm_pos_iff.mpr hA
    let A' : X →L⋆[ℂ] X := ((C⁻¹ : ℝ) : ℂ) • A
    have hA'_norm : ‖A'‖ ≤ 1 := by
      calc ‖A'‖ ≤ ‖((C⁻¹ : ℝ) : ℂ)‖ * ‖A‖ := norm_smul_le _ _
        _ = C⁻¹ * C := by
            rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hC_pos.le)]
        _ = 1 := inv_mul_cancel₀ hC_pos.ne'
    obtain ⟨m, xstar, hm_mem, hpair, hzero⟩ :=
      exists_spatialPair_antilinear_eq_zero_of_opNorm_le_one A' hA'_norm hM₀
    have hspan_eq :
        Submodule.span ℂ (A' '' (M₀ : Set X)) = Submodule.span ℂ (A '' (M₀ : Set X)) := by
      apply le_antisymm
      · refine Submodule.span_le.mpr fun z ⟨u, hu, hz⟩ ↦ ?_
        rw [← hz]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hu, rfl⟩)
      · refine Submodule.span_le.mpr fun z ⟨u, hu, hz⟩ ↦ ?_
        rw [← hz]
        have heq : A u = ((C : ℝ) : ℂ) • A' u := by
          dsimp only [A']
          rw [smul_apply, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hC_pos.ne',
            Complex.ofReal_one, one_smul]
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hu, rfl⟩)
    rw [hspan_eq] at hm_mem
    refine ⟨m, xstar, hm_mem, hpair, ?_⟩
    have hscaled : xstar (A' m) = ((C⁻¹ : ℝ) : ℂ) * xstar (A m) := by
      dsimp only [A']
      rw [smul_apply, map_smul, smul_eq_mul]
    rw [hscaled, mul_eq_zero, Complex.ofReal_eq_zero, inv_eq_zero] at hzero
    exact hzero.resolve_left hC_pos.ne'

/-- **Theorem 5.6** (`main.tex:601-605`): if `X` is a complex Banach space of rank at
least `2` and `A : X →L⋆[ℂ] X` is a continuous antilinear operator, then `0 ∈ W(A)`. -/
theorem zero_mem_banachNumericalRange_antilinear {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (hdim : 2 ≤ Module.rank ℂ X) (A : X →L⋆[ℂ] X) :
    (0 : ℂ) ∈ banachNumericalRange (antilinearToReal A) := by
  obtain ⟨M₀, _, hM₀⟩ := exists_finDim_rank_ge_two hdim
  obtain ⟨m, xstar, _, hpair, hzero⟩ := exists_spatialPair_antilinear_eq_zero A hM₀
  refine ⟨m, xstar, hpair, ?_⟩
  simp [antilinearToReal_apply, hzero]

end AntilinearZero

end Papers.arxiv_2508_04347
