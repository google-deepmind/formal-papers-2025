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

public import Papers.arxiv_2508_04347.AntilinearZeroRange
public import PaperLib.Analysis.NormedSpace.Smoothness

import Papers.arxiv_2508_04347.FiniteDimSmoothRenorming
import PaperLib.Analysis.NormedSpace.KadetsRenorming
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Disk Inclusion in the Numerical Range of Real-Linear Operators on Banach Spaces

This module formalizes Proposition 5.7, Theorem 5.8, and Corollaries 5.9–5.10 of Damian Kołaczek
and Vladimir Müller, *Real linear operators and numerical ranges* (`arXiv:2508.04347v1`),
proving that `W(T + A)` contains the closed disk `{z ∈ ℂ | ‖z - x^*(T x)‖ ≤ ‖x^*(A x)‖}` for
every normalized dual pair `(x, x^*) ∈ Π(X)` whenever `2 ≤ Module.rank ℂ X`.

## Main declarations

* `Papers.«arxiv-2508.04347».closedBall_subset_banachNumericalRange_of_isSmoothNorm`,
  `Papers.«arxiv-2508.04347».closedBall_subset_banachNumericalRange_add_of_isSmoothNorm`
  (**Proposition 5.7**): disk inclusion `{z | ‖z - x^*(T x)‖ ≤ ‖x^*(A x)‖} ⊆ W(T + A)` when `X`
  has a smooth norm (`NormedSpace.IsSmoothNorm X`) and `2 ≤ Module.rank ℂ X`.
* `Papers.«arxiv-2508.04347».closedBall_subset_banachNumericalRange_add` (**Theorem 5.8**):
  disk inclusion `{z | ‖z - x^*(T x)‖ ≤ ‖x^*(A x)‖} ⊆ W(T + A)` for any complex Banach space
  `X` with `2 ≤ Module.rank ℂ X`.
* `Papers.«arxiv-2508.04347».banachNumericalRange_add_eq_iUnion_closedBall` (**Corollary 5.9**):
  `W(T + A) = ⋃_{(x, x^*) ∈ Π(X)} {z | ‖z - x^*(T x)‖ ≤ ‖x^*(A x)‖}` when `2 ≤ Module.rank ℂ X`.
* `Papers.«arxiv-2508.04347».banachNumericalRange_add_smul_subset`,
  `Papers.«arxiv-2508.04347».banachNumericalRange_subset_banachNumericalRange_add`
  (**Corollary 5.10**): monotonicity `W(T + α • A) ⊆ W(T + β • A)` for `‖α‖ ≤ ‖β‖` and
  `W(T) ⊆ W(T + A)` when `2 ≤ Module.rank ℂ X`.

## Source correspondence

* `main.tex` (`arXiv:2508.04347v1`, Section 5):
  - Proposition 5.7 (`main.tex:743-756`): `closedBall_subset_banachNumericalRange_of_isSmoothNorm`,
    `closedBall_subset_banachNumericalRange_add_of_isSmoothNorm`.
  - Theorem 5.8 (`main.tex:798-803`): `closedBall_subset_banachNumericalRange_add`.
  - Corollary 5.9 (`main.tex:862-869`): `banachNumericalRange_add_eq_iUnion_closedBall`.
  - Corollary 5.10: `banachNumericalRange_add_smul_subset`,
    `banachNumericalRange_subset_banachNumericalRange_add`.
-/

public section

namespace Papers.arxiv_2508_04347

open Filter Function Metric Set Topology
open scoped ComplexConjugate Interval Real

/-! ### Auxiliary submodule restrictions, smoothness inheritance, and homotopy concatenation -/

section Helpers

private lemma isSmoothNorm_submodule {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedSpace.IsSmoothNorm X] (M : Submodule ℂ X) :
    NormedSpace.IsSmoothNorm M := by
  rw [NormedSpace.isSmoothNorm_iff]
  intro x f hf g hg
  rw [TauCeti.mem_dualitySet_iff] at hf hg
  obtain ⟨fX, hfX_ext, hfX_norm⟩ := exists_extension_norm_eq (M.restrictScalars ℝ) f
  obtain ⟨gX, hgX_ext, hgX_norm⟩ := exists_extension_norm_eq (M.restrictScalars ℝ) g
  have hfX_mem : fX ∈ TauCeti.dualitySet ℝ (x : X) := by
    rw [TauCeti.mem_dualitySet_iff]
    exact ⟨(hfX_ext x).trans hf.1, hfX_norm.trans hf.2⟩
  have hgX_mem : gX ∈ TauCeti.dualitySet ℝ (x : X) := by
    rw [TauCeti.mem_dualitySet_iff]
    exact ⟨(hgX_ext x).trans hg.1, hgX_norm.trans hg.2⟩
  have hfgX : fX = gX := NormedSpace.IsSmoothNorm.dualitySet_subsingleton (x : X) hfX_mem hgX_mem
  ext m
  calc f m = fX m := (hfX_ext m).symm
    _ = gX m := congrFun (congrArg DFunLike.coe hfgX) (m : X)
    _ = g m := hgX_ext m

private noncomputable def restrictLinearToSubmodule {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (T : X →L[ℂ] X) {M₁ M₂ : Submodule ℂ X}
    (hmap : ∀ m ∈ M₁, T m ∈ M₂) : M₁ →L[ℂ] M₂ where
  toLinearMap :=
    { toFun := fun m ↦ ⟨T m, hmap m m.2⟩
      map_add' := fun u v ↦ Subtype.ext (map_add T (u : X) (v : X))
      map_smul' := fun c u ↦ Subtype.ext (map_smul T c (u : X)) }
  cont := (T.continuous.comp continuous_subtype_val).subtype_mk _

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
  have hcont1 : Continuous (fun p : ℝ × ℝ ↦ H₁ (2 * p.1) p.2) :=
    hH₁_cont.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  have hcont2 : Continuous (fun p : ℝ × ℝ ↦ H₂ (2 * p.1 - 1) p.2) :=
    hH₂_cont.comp
      (((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd)
  refine Continuous.if ?_ hcont1 hcont2
  intro p hp
  have hp_eq : p.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hp
  rw [hp_eq]
  norm_num [h_match]

private lemma concatHomotopy_zero (H₁ H₂ : ℝ → ℝ → ℂ) (θ : ℝ) :
    concatHomotopy H₁ H₂ 0 θ = H₁ 0 θ := by
  dsimp only [concatHomotopy]
  split_ifs with h
  · simp
  · linarith

private lemma concatHomotopy_one (H₁ H₂ : ℝ → ℝ → ℂ) (θ : ℝ) :
    concatHomotopy H₁ H₂ 1 θ = H₂ 1 θ := by
  dsimp only [concatHomotopy]
  split_ifs with h
  · linarith
  · norm_num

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

end Helpers

/-! ### Proposition 5.7, Theorem 5.8, and Corollaries 5.9–5.10: Disk inclusion in `W(T + A)` -/

section DiskInclusion

/-- **Proposition 5.7** (`main.tex:743-756`, localized form): on a smooth complex Banach
space `X` of rank at least `2`, for any `(x, x^*) ∈ Π(X)` and any finite-dimensional submodule
`M₀ ≤ X` of rank at least `2` containing `x`, the closed disk `{z | ‖z - x^*(T x)‖ ≤ ‖x^*(A x)‖}`
is contained in `{y^*((T + A) m) | m ∈ M₀ ⊔ T(M₀) ⊔ A(M₀), (m, y^*) ∈ Π(X)}`. -/
theorem closedBall_subset_banachNumericalRange_of_isSmoothNorm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedSpace.IsSmoothNorm X]
    (T : X →L[ℂ] X) (A : X →L⋆[ℂ] X)
    {x : X} {xstar : StrongDual ℂ X} (hx : (x, xstar) ∈ spatialPairSet X)
    {M₀ : Submodule ℂ X} (hxM₀ : x ∈ M₀) [FiniteDimensional ℂ M₀]
    (hM₀ : 2 ≤ Module.rank ℂ M₀) :
    Metric.closedBall (xstar (T x)) ‖xstar (A x)‖ ⊆
      {z : ℂ | ∃ (m : X) (ystar : StrongDual ℂ X),
        m ∈ M₀ ⊔ Submodule.span ℂ (T '' (M₀ : Set X)) ⊔
          Submodule.span ℂ (A '' (M₀ : Set X)) ∧
        (m, ystar) ∈ spatialPairSet X ∧
        ystar ((T.restrictScalars ℝ + antilinearToReal A) m) = z} := by
  let M₁ : Submodule ℂ X :=
    M₀ ⊔ Submodule.span ℂ (T '' (M₀ : Set X)) ⊔ Submodule.span ℂ (A '' (M₀ : Set X))
  have hM₁_fd : FiniteDimensional ℂ M₁ := by
    obtain ⟨M_T, hle_T, hmap_T, hfd_T⟩ := exists_finDim_image_sup M₀ (T : X →ₛₗ[RingHom.id ℂ] X)
    obtain ⟨M_TA, hle_TA, hmap_A, hfd_A⟩ :=
      exists_finDim_antilinear_image_sup M_T (A : X →ₛₗ[starRingEnd ℂ] X)
    have hM₁_le : M₁ ≤ M_TA := by
      refine sup_le (sup_le (hle_T.trans hle_TA) ?_) ?_
      · exact Submodule.span_le.mpr fun z ⟨u, hu, hz⟩ ↦ hz ▸ hle_TA (hmap_T u hu)
      · exact Submodule.span_le.mpr fun z ⟨u, hu, hz⟩ ↦ hz ▸ hmap_A u (hle_T hu)
    exact Submodule.finiteDimensional_of_le hM₁_le
  have hxM₁ : x ∈ M₁ := Submodule.mem_sup_left (Submodule.mem_sup_left hxM₀)
  intro z hz_ball
  rw [Metric.mem_closedBall, dist_eq_norm] at hz_ball
  by_cases h_eq : ‖z - xstar (T x)‖ = ‖xstar (A x)‖
  · obtain ⟨θ, hθ⟩ : ∃ θ : ℝ,
        Complex.exp (-2 * (θ : ℂ) * Complex.I) * xstar (A x) = z - xstar (T x) := by
      by_cases hAx : xstar (A x) = 0
      · rw [hAx, norm_zero, norm_eq_zero, sub_eq_zero] at h_eq
        refine ⟨0, ?_⟩
        simp [hAx, h_eq]
      · have hnorm_eq : ‖(z - xstar (T x)) / xstar (A x)‖ = 1 := by
          rw [norm_div, h_eq, div_self (norm_ne_zero_iff.mpr hAx)]
        let w : ℂ := (z - xstar (T x)) / xstar (A x)
        let α : ℝ := Complex.arg w
        have hw_eq : Complex.exp ((α : ℂ) * Complex.I) = w := by
          have h := Complex.norm_mul_exp_arg_mul_I w
          rw [hnorm_eq, Complex.ofReal_one, one_mul] at h
          exact h
        refine ⟨-α / 2, ?_⟩
        have harg : -2 * ((-α / 2 : ℝ) : ℂ) * Complex.I = (α : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, hw_eq]
        exact div_mul_cancel₀ _ hAx
    let m : X := Complex.exp (((θ : ℝ) : ℂ) * Complex.I) • x
    let ystar : StrongDual ℂ X := Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) • xstar
    refine ⟨m, ystar, Submodule.mem_sup_left (Submodule.mem_sup_left (M₀.smul_mem _ hxM₀)),
      exp_smul_mem_spatialPairSet hx θ, ?_⟩
    have heval : ystar ((T.restrictScalars ℝ + antilinearToReal A) m) =
        xstar (T x) + Complex.exp (-2 * (θ : ℂ) * Complex.I) * xstar (A x) := by
      simp only [ystar, m, add_apply, ContinuousLinearMap.coe_restrictScalars',
        antilinearToReal_apply,
        smul_apply, map_add, map_smul, map_smulₛₗ, smul_eq_mul]
      have hconj : star (Complex.exp (((θ : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      have hexp0 : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((θ : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]
        push_cast; simp
      have hexp2 : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-2 * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      rw [Complex.star_def] at hconj
      rw [hconj]
      calc Complex.exp (((θ : ℝ) : ℂ) * Complex.I) *
              (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * xstar (T x)) +
            Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
              (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * xstar (A x))
          = (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((θ : ℝ) : ℂ) * Complex.I)) * xstar (T x) +
            (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) * xstar (A x) := by ring
        _ = xstar (T x) + Complex.exp (-2 * (θ : ℂ) * Complex.I) * xstar (A x) := by
            rw [hexp0, one_mul, hexp2]
    rw [heval, hθ]
    ring
  · have h_lt : ‖z - xstar (T x)‖ < ‖xstar (A x)‖ := lt_of_le_of_ne hz_ball h_eq
    have hAx_nz : xstar (A x) ≠ 0 :=
      norm_ne_zero_iff.mp (by linarith [norm_nonneg (z - xstar (T x))])
    by_contra hz_not_mem
    obtain ⟨y, ystar, hy_sub, hy_pair, hy_Ay⟩ := exists_spatialPair_antilinear_eq_zero A hM₀
    have hyM₁ : y ∈ M₁ := by
      have hle : M₀ ⊔ Submodule.span ℂ (A '' (M₀ : Set X)) ≤ M₁ :=
        sup_le (le_sup_left.trans le_sup_left) le_sup_right
      exact hle hy_sub
    obtain ⟨M_T1, hle_T1, hmap_T1, _⟩ := exists_finDim_image_sup M₁ (T : X →ₛₗ[RingHom.id ℂ] X)
    obtain ⟨M₂, hle_TA1, hmap_A1, hM₂_fd⟩ :=
      exists_finDim_antilinear_image_sup M_T1 (A : X →ₛₗ[starRingEnd ℂ] X)
    have hM₁_le_M₂ : M₁ ≤ M₂ := hle_T1.trans hle_TA1
    have hT_M₁ : ∀ m ∈ M₁, T m ∈ M₂ := fun m hm ↦ hle_TA1 (hmap_T1 m hm)
    have hA_M₁ : ∀ m ∈ M₁, A m ∈ M₂ := fun m hm ↦ hmap_A1 m (hle_T1 hm)
    have : NormedSpace.IsSmoothNorm M₂ := isSmoothNorm_submodule M₂
    let x₁ : M₁ := ⟨x, hxM₁⟩
    let y₁ : M₁ := ⟨y, hyM₁⟩
    obtain ⟨f, hf_cont, hf_0, hf_1, hf_sphere⟩ :=
      exists_unitSphere_path (x := x₁) (y := y₁) hx.1 hy_pair.1
    let f₂ : ℝ → M₂ := fun t ↦ ⟨(f t : X), hM₁_le_M₂ (f t).2⟩
    have hf₂_cont : Continuous f₂ :=
      (continuous_subtype_val.comp hf_cont).subtype_mk _
    let T₂ : M₁ →L[ℂ] M₂ := restrictLinearToSubmodule T hT_M₁
    let A₂ : M₁ →L⋆[ℂ] M₂ := restrictAntilinearToSubmodule A hA_M₁
    let J₂ : M₂ → StrongDual ℂ M₂ := NormedSpace.dualityMap ℂ
    have hJ₂_cont : Continuous J₂ := continuous_dualityMap_of_finiteDimensional M₂
    let H₂ : ℝ → ℝ → ℂ := fun t θ ↦
      J₂ (f₂ t) (T₂ (f t)) +
        Complex.exp (-2 * (θ : ℂ) * Complex.I) * J₂ (f₂ t) (A₂ (f t)) - z
    have hH₂_cont : Continuous (Function.uncurry H₂) := by
      have hterm1 : Continuous fun p : ℝ × ℝ ↦ J₂ (f₂ p.1) (T₂ (f p.1)) :=
        (hJ₂_cont.comp (hf₂_cont.comp continuous_fst)).clm_apply
          (T₂.continuous.comp (hf_cont.comp continuous_fst))
      have hterm2 : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (-2 * (p.2 : ℂ) * Complex.I) * J₂ (f₂ p.1) (A₂ (f p.1)) :=
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
          continuous_const).cexp.mul
          ((hJ₂_cont.comp (hf₂_cont.comp continuous_fst)).clm_apply
            (A₂.continuous.comp (hf_cont.comp continuous_fst)))
      exact (hterm1.add hterm2).sub continuous_const
    have hH₂_per : ∀ t θ : ℝ, H₂ t (θ + 2 * Real.pi) = H₂ t θ := by
      intro t θ
      dsimp only [H₂]
      have harg : -2 * ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
          (-2 * (θ : ℂ) * Complex.I) + (-2 : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hH₂_nz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, H₂ t θ ≠ 0 := by
      intro t ht θ h0
      have hz_eq : z = J₂ (f₂ t) (T₂ (f t)) +
          Complex.exp (-2 * (θ : ℂ) * Complex.I) * J₂ (f₂ t) (A₂ (f t)) :=
        (sub_eq_zero.mp h0).symm
      let φ₂ : StrongDual ℂ M₂ :=
        Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) • J₂ (f₂ t)
      have hft_norm : ‖f₂ t‖ = 1 := hf_sphere t ht
      have hφ₂_norm : ‖φ₂‖ = 1 := by
        rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul,
          NormedSpace.norm_dualityMap, hft_norm]
      obtain ⟨φstar, hφstar_ext, hφstar_norm⟩ := exists_extension_norm_eq M₂ φ₂
      rw [hφ₂_norm] at hφstar_norm
      let m : X := Complex.exp (((θ : ℝ) : ℂ) * Complex.I) • (f t : X)
      have hm_mem : m ∈ M₁ := M₁.smul_mem _ (f t).2
      have hm_norm : ‖m‖ = 1 := by
        rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact hf_sphere t ht
      have hφstar_m : φstar m = 1 := by
        have h1 : m = ((Complex.exp (((θ : ℝ) : ℂ) * Complex.I) • f₂ t : M₂) : X) := rfl
        rw [h1, hφstar_ext]
        dsimp only [φ₂]
        rw [smul_apply, map_smul, smul_eq_mul, NormedSpace.dualityMap_apply_self, hft_norm]
        simp [← Complex.exp_add]
      have hφstar_eval : φstar ((T.restrictScalars ℝ + antilinearToReal A) m) = z := by
        have hTm : T m = ((Complex.exp (((θ : ℝ) : ℂ) * Complex.I) • T₂ (f t) : M₂) : X) :=
          map_smul T _ (f t : X)
        have hAm : A m = ((Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) • A₂ (f t) : M₂) : X) := by
          have hconj : star (Complex.exp (((θ : ℝ) : ℂ) * Complex.I)) =
              Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
            rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
            push_cast; ring
          have h2 : A m = star (Complex.exp (((θ : ℝ) : ℂ) * Complex.I)) • A (f t : X) :=
            map_smulₛₗ A _ (f t : X)
          rw [h2, hconj]
          rfl
        simp only [add_apply, ContinuousLinearMap.coe_restrictScalars',
          antilinearToReal_apply, map_add, hAm, hφstar_ext]
        rw [hTm, hφstar_ext]
        simp only [φ₂, smul_apply, map_smul, smul_eq_mul]
        have hexp0 : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((θ : ℝ) : ℂ) * Complex.I) = 1 := by
          rw [← Complex.exp_add]; push_cast; simp
        have hexp2 : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
            Complex.exp (-2 * (θ : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hz_eq]
        calc Complex.exp (((θ : ℝ) : ℂ) * Complex.I) *
                (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * J₂ (f₂ t) (T₂ (f t))) +
              Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
                (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * J₂ (f₂ t) (A₂ (f t)))
            = (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((θ : ℝ) : ℂ) * Complex.I)) * J₂ (f₂ t) (T₂ (f t)) +
              (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) * J₂ (f₂ t) (A₂ (f t)) := by ring
          _ = J₂ (f₂ t) (T₂ (f t)) +
              Complex.exp (-2 * (θ : ℂ) * Complex.I) * J₂ (f₂ t) (A₂ (f t)) := by
              rw [hexp0, one_mul, hexp2]
      exact hz_not_mem ⟨m, φstar, hm_mem, ⟨hm_norm, hφstar_norm, hφstar_m⟩, hφstar_eval⟩
    have hJ₂_x : J₂ (f₂ 0) = xstar.comp M₂.subtypeL := by
      have hf2_0 : f₂ 0 = ⟨x, hM₁_le_M₂ hxM₁⟩ :=
        Subtype.ext (congrArg (Subtype.val : M₁ → X) hf_0)
      rw [hf2_0]
      refine (NormedSpace.eq_dualityMap_of_mem_dualitySet ?_).symm
      rw [TauCeti.mem_dualitySet_iff]
      refine ⟨?_, ?_⟩
      · change xstar x = ((‖x‖ : ℂ) ^ 2)
        simp [hx.1, hx.2.2]
      · have hx2_norm : ‖(⟨x, hM₁_le_M₂ hxM₁⟩ : M₂)‖ = 1 := hx.1
        rw [hx2_norm]
        refine le_antisymm ?_ ?_
        · calc ‖xstar.comp M₂.subtypeL‖ ≤ ‖xstar‖ * ‖M₂.subtypeL‖ :=
                xstar.opNorm_comp_le M₂.subtypeL
            _ ≤ 1 * 1 := mul_le_mul (le_of_eq hx.2.1)
                (Submodule.norm_subtypeL_le M₂) (norm_nonneg _) zero_le_one
            _ = 1 := mul_one 1
        · have h1 : ‖(xstar.comp M₂.subtypeL) ⟨x, hM₁_le_M₂ hxM₁⟩‖ = 1 := by
            simp [hx.2.2]
          rw [← h1]
          calc ‖(xstar.comp M₂.subtypeL) ⟨x, hM₁_le_M₂ hxM₁⟩‖
              ≤ ‖xstar.comp M₂.subtypeL‖ * ‖(⟨x, hM₁_le_M₂ hxM₁⟩ : M₂)‖ :=
                (xstar.comp M₂.subtypeL).le_opNorm _
            _ = ‖xstar.comp M₂.subtypeL‖ := by
                change ‖xstar.comp M₂.subtypeL‖ * ‖x‖ = _; rw [hx.1, mul_one]
    have hJ₂_y : J₂ (f₂ 1) = ystar.comp M₂.subtypeL := by
      have hf2_1 : f₂ 1 = ⟨y, hM₁_le_M₂ hyM₁⟩ :=
        Subtype.ext (congrArg (Subtype.val : M₁ → X) hf_1)
      rw [hf2_1]
      refine (NormedSpace.eq_dualityMap_of_mem_dualitySet ?_).symm
      rw [TauCeti.mem_dualitySet_iff]
      refine ⟨?_, ?_⟩
      · change ystar y = ((‖y‖ : ℂ) ^ 2)
        simp [hy_pair.1, hy_pair.2.2]
      · have hy2_norm : ‖(⟨y, hM₁_le_M₂ hyM₁⟩ : M₂)‖ = 1 := hy_pair.1
        rw [hy2_norm]
        refine le_antisymm ?_ ?_
        · calc ‖ystar.comp M₂.subtypeL‖ ≤ ‖ystar‖ * ‖M₂.subtypeL‖ :=
                ystar.opNorm_comp_le M₂.subtypeL
            _ ≤ 1 * 1 := mul_le_mul (le_of_eq hy_pair.2.1)
                (Submodule.norm_subtypeL_le M₂) (norm_nonneg _) zero_le_one
            _ = 1 := mul_one 1
        · have h1 : ‖(ystar.comp M₂.subtypeL) ⟨y, hM₁_le_M₂ hyM₁⟩‖ = 1 := by
            simp [hy_pair.2.2]
          rw [← h1]
          calc ‖(ystar.comp M₂.subtypeL) ⟨y, hM₁_le_M₂ hyM₁⟩‖
              ≤ ‖ystar.comp M₂.subtypeL‖ * ‖(⟨y, hM₁_le_M₂ hyM₁⟩ : M₂)‖ :=
                (ystar.comp M₂.subtypeL).le_opNorm _
            _ = ‖ystar.comp M₂.subtypeL‖ := by
                change ‖ystar.comp M₂.subtypeL‖ * ‖y‖ = _; rw [hy_pair.1, mul_one]
    have hH₂_zero : ∀ θ : ℝ,
        H₂ 0 θ = (xstar (T x) - z) + xstar (A x) * Complex.exp (-2 * (θ : ℂ) * Complex.I) := by
      intro θ
      dsimp only [H₂]
      rw [hJ₂_x, hf_0]
      change xstar (T x) + Complex.exp (-2 * (θ : ℂ) * Complex.I) * xstar (A x) - z = _
      ring
    have hH₂_one : ∀ θ : ℝ, H₂ 1 θ = ystar (T y) - z := by
      intro θ
      dsimp only [H₂]
      rw [hJ₂_y, hf_1]
      change ystar (T y) + Complex.exp (-2 * (θ : ℂ) * Complex.I) * ystar (A y) - z = _
      rw [hy_Ay, mul_zero, add_zero]
    let γ₀ : ℝ → ℂ := fun θ ↦ xstar (A x) * Complex.exp (-2 * (θ : ℂ) * Complex.I)
    have hγ₀_cont : Continuous γ₀ := by dsimp only [γ₀]; fun_prop
    have hγ₀_per : ∀ θ : ℝ, γ₀ (θ + 2 * Real.pi) = γ₀ θ := by
      intro θ
      dsimp only [γ₀]
      congr 1
      have harg : -2 * ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
          (-2 * (θ : ℂ) * Complex.I) + (-2 : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    let H₁ : ℝ → ℝ → ℂ := fun t θ ↦ ((1 - t : ℝ) : ℂ) * γ₀ θ + (t : ℂ) * H₂ 0 θ
    have hH₁_cont : Continuous (Function.uncurry H₁) :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul
        (hγ₀_cont.comp continuous_snd)).add
        ((Complex.continuous_ofReal.comp continuous_fst).mul
          (hH₂_cont.comp (continuous_const.prodMk continuous_snd)))
    have hH₁_per : ∀ t θ : ℝ, H₁ t (θ + 2 * Real.pi) = H₁ t θ := fun t θ ↦ by
      dsimp only [H₁]
      rw [hγ₀_per, hH₂_per]
    have hH₁_nz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, H₁ t θ ≠ 0 :=
      zero_free_straight_line_homotopy fun θ ↦ by
        rw [hH₂_zero]
        have hdiff : γ₀ θ - ((xstar (T x) - z) + xstar (A x) *
            Complex.exp (-2 * (θ : ℂ) * Complex.I)) = -(xstar (T x) - z) := by
          dsimp only [γ₀]; ring
        rw [hdiff, norm_neg, norm_sub_rev]
        have hnorm_γ₀ : ‖γ₀ θ‖ = ‖xstar (A x)‖ := by
          dsimp only [γ₀]
          have harg : -2 * (θ : ℂ) * Complex.I = ((-2 * θ : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [hnorm_γ₀]
        exact h_lt
    have h_match : ∀ θ : ℝ, H₁ 1 θ = H₂ 0 θ := fun θ ↦ by
      dsimp only [H₁]
      simp
    have hH_cont :
        Continuous (Function.uncurry (fun t θ ↦ (xstar (A x))⁻¹ * concatHomotopy H₁ H₂ t θ)) :=
      continuous_const.mul (continuous_uncurry_concatHomotopy hH₁_cont hH₂_cont h_match)
    have hH_per : ∀ t θ : ℝ,
        (xstar (A x))⁻¹ * concatHomotopy H₁ H₂ t (θ + 2 * Real.pi) =
          (xstar (A x))⁻¹ * concatHomotopy H₁ H₂ t θ :=
      fun t θ ↦ congrArg ((xstar (A x))⁻¹ * ·) (concatHomotopy_periodic hH₁_per hH₂_per t θ)
    have hH_nz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ,
        (xstar (A x))⁻¹ * concatHomotopy H₁ H₂ t θ ≠ 0 :=
      fun t ht θ ↦ mul_ne_zero (inv_ne_zero hAx_nz) (concatHomotopy_ne_zero hH₁_nz hH₂_nz ht θ)
    have hH_0 : ∀ θ : ℝ,
        (xstar (A x))⁻¹ * concatHomotopy H₁ H₂ 0 θ =
          1 * Complex.exp (-2 * (θ : ℂ) * Complex.I) := by
      intro θ
      rw [concatHomotopy_zero]
      dsimp only [H₁, γ₀]
      simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero]
      rw [← mul_assoc, inv_mul_cancel₀ hAx_nz, one_mul]
    have hH_1 : ∀ θ : ℝ,
        (xstar (A x))⁻¹ * concatHomotopy H₁ H₂ 1 θ = (xstar (A x))⁻¹ * (ystar (T y) - z) := by
      intro θ
      rw [concatHomotopy_one, hH₂_one]
    exact not_zero_free_periodic_homotopy_neg_two_to_const
      hH_cont hH_per hH_nz one_ne_zero hH_0 hH_1

/-- **Proposition 5.7** (`main.tex:743-756`): on a smooth complex Banach space `X` of rank
at least `2`, `W(T + A)` contains `{z ∈ ℂ | ‖z - x^*(T x)‖ ≤ ‖x^*(A x)‖}` for every
`(x, x^*) ∈ Π(X)`. -/
theorem closedBall_subset_banachNumericalRange_add_of_isSmoothNorm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedSpace.IsSmoothNorm X] (hdim : 2 ≤ Module.rank ℂ X)
    (T : X →L[ℂ] X) (A : X →L⋆[ℂ] X)
    {x : X} {xstar : StrongDual ℂ X} (hx : (x, xstar) ∈ spatialPairSet X) :
    Metric.closedBall (xstar (T x)) ‖xstar (A x)‖ ⊆
      banachNumericalRange (T.restrictScalars ℝ + antilinearToReal A) := by
  obtain ⟨M₀, hxM₀, _, hM₀⟩ := exists_finDim_rank_ge_two_containing hdim x
  intro z hz
  obtain ⟨m, ystar, _, hpair, heval⟩ :=
    closedBall_subset_banachNumericalRange_of_isSmoothNorm T A hx hxM₀ hM₀ hz
  exact ⟨m, ystar, hpair, heval⟩

private def submoduleInclusionL {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {M₂ M₃ : Submodule ℂ X} (hM₂_le_M₃ : M₂ ≤ M₃) : M₂ →L[ℂ] M₃ where
  toFun m := ⟨(m : X), hM₂_le_M₃ m.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_subtype_val.subtype_mk _

private theorem exists_fd_smooth_approx {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (A : X →L⋆[ℂ] X)
    {x : X} {xstar : StrongDual ℂ X} (hx : (x, xstar) ∈ spatialPairSet X)
    {M₀ M₁ M₂ M₃ : Submodule ℂ X} [FiniteDimensional ℂ M₃]
    (hxM₀ : x ∈ M₀) (hM₀ : 2 ≤ Module.rank ℂ M₀)
    (hM₀_le_M₁ : M₀ ≤ M₁) (hM₁_le_M₂ : M₁ ≤ M₂) (hM₂_le_M₃ : M₂ ≤ M₃)
    (hT_M₀ : ∀ m ∈ M₀, T m ∈ M₁) (hA_M₀ : ∀ m ∈ M₀, A m ∈ M₁)
    (hT_M₁ : ∀ m ∈ M₁, T m ∈ M₂) (hA_M₁ : ∀ m ∈ M₁, A m ∈ M₂)
    (hT_M₂ : ∀ m ∈ M₂, T m ∈ M₃) (hA_M₂ : ∀ m ∈ M₂, A m ∈ M₃)
    {z₀ : ℂ} (h_lt : ‖z₀ - xstar (T x)‖ < ‖xstar (A x)‖) :
    ∃ (T₃ : M₃ →L[ℂ] M₃) (A₃ : M₃ →L⋆[ℂ] M₃) (N₀ : ℕ),
      (∀ m : M₂, T₃ (submoduleInclusionL hM₂_le_M₃ m) = restrictLinearToSubmodule T hT_M₂ m) ∧
      (∀ m : M₂, A₃ (submoduleInclusionL hM₂_le_M₃ m) = restrictAntilinearToSubmodule A hA_M₂ m) ∧
      (∀ n ≥ N₀, ∃ (vn : M₂) (vstarn : StrongDual ℂ M₃),
        1 ≤ ‖vn‖ ∧ ‖vn‖ ≤ 1 + (1 / (n + 1 : ℝ)) ∧
        ‖vstarn‖ ≤ 1 ∧ vstarn (submoduleInclusionL hM₂_le_M₃ vn) = 1 ∧
        vstarn ((T₃.restrictScalars ℝ + antilinearToReal A₃)
          (submoduleInclusionL hM₂_le_M₃ vn)) = z₀) := by
    let M₂_in_M₃ : Submodule ℂ M₃ := M₂.comap M₃.subtype
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl M₂_in_M₃
    let proj_lin : M₃ →ₗ[ℂ] M₂_in_M₃ := Submodule.projectionOnto M₂_in_M₃ W hW
    let P_lin : M₃ →ₗ[ℂ] M₂ :=
      { toFun := fun u ↦ ⟨(proj_lin u : M₃), (proj_lin u).2⟩
        map_add' := fun u v ↦ by
          ext
          exact congrArg (fun w : M₂_in_M₃ ↦ (w : M₃).1) (map_add proj_lin u v)
        map_smul' := fun c u ↦ by
          ext
          exact congrArg (fun w : M₂_in_M₃ ↦ (w : M₃).1) (map_smul proj_lin c u) }
    let P : M₃ →L[ℂ] M₂ :=
      { toLinearMap := P_lin
        cont := LinearMap.continuous_of_finiteDimensional P_lin }
    have hP_on_M₂ : ∀ m : M₂, P ⟨(m : X), hM₂_le_M₃ m.2⟩ = m := by
      intro m
      ext
      have hmem : (⟨(m : X), hM₂_le_M₃ m.2⟩ : M₃) ∈ M₂_in_M₃ := m.2
      have hproj := Submodule.projectionOnto_apply_left hW
        ⟨⟨(m : X), hM₂_le_M₃ m.2⟩, hmem⟩
      exact congrArg (fun w : M₂_in_M₃ ↦ (w : M₃).1) hproj
    let incl₂₃ : M₂ →L[ℂ] M₃ := submoduleInclusionL hM₂_le_M₃
    let T₃ : M₃ →L[ℂ] M₃ := (restrictLinearToSubmodule T hT_M₂).comp P
    let A₃ : M₃ →L⋆[ℂ] M₃ := (restrictAntilinearToSubmodule A hA_M₂).comp P
    have hT₃_on_M₂ : ∀ m : M₂, T₃ (incl₂₃ m) = restrictLinearToSubmodule T hT_M₂ m := by
      intro m
      dsimp only [T₃]
      rw [ContinuousLinearMap.comp_apply]
      exact congrArg (restrictLinearToSubmodule T hT_M₂) (hP_on_M₂ m)
    have hA₃_on_M₂ : ∀ m : M₂,
        A₃ (incl₂₃ m) = restrictAntilinearToSubmodule A hA_M₂ m := by
      intro m
      dsimp only [A₃]
      rw [ContinuousLinearMap.comp_apply]
      exact congrArg (restrictAntilinearToSubmodule A hA_M₂) (hP_on_M₂ m)
    let x₃ : M₃ := ⟨x, hM₂_le_M₃ (hM₁_le_M₂ (hM₀_le_M₁ hxM₀))⟩
    let xstar₃ : StrongDual ℂ M₃ := xstar.comp M₃.subtypeL
    have hx₃_norm : ‖x₃‖ = 1 := hx.1
    have hxstar₃_x₃ : xstar₃ x₃ = 1 := hx.2.2
    have hxstar₃_norm : ‖xstar₃‖ = 1 := by
      refine le_antisymm ?_ ?_
      · calc ‖xstar₃‖ ≤ ‖xstar‖ * ‖M₃.subtypeL‖ := xstar.opNorm_comp_le M₃.subtypeL
          _ ≤ 1 * 1 := mul_le_mul (le_of_eq hx.2.1)
              (Submodule.norm_subtypeL_le M₃) (norm_nonneg _) zero_le_one
          _ = 1 := mul_one 1
      · have h1 : (1 : ℝ) = ‖xstar₃ x₃‖ := by simp [hxstar₃_x₃]
        calc (1 : ℝ) = ‖xstar₃ x₃‖ := h1
          _ ≤ ‖xstar₃‖ * ‖x₃‖ := xstar₃.le_opNorm x₃
          _ = ‖xstar₃‖ := by rw [hx₃_norm, mul_one]
    let gap : ℝ := (‖xstar (A x)‖ - ‖z₀ - xstar (T x)‖) / 2
    have hgap_pos : 0 < gap := by positivity
    let M_op : ℝ := 2 * (‖T₃‖ + ‖A₃‖ + 1)
    have hM_op_pos : 0 < M_op := by positivity
    let η : ℝ := min (gap / (8 * M_op)) (1 / 2)
    have hη_pos : 0 < η := by positivity
    let tol : ℝ := min (η ^ 2 / 4) (gap / (8 * M_op))
    have htol_pos : 0 < tol := by positivity
    let N₀ : ℕ := Nat.ceil tol⁻¹ + 1
    have h_approx : ∀ n ≥ N₀, ∃ (vn : M₂) (vstarn : StrongDual ℂ M₃),
        1 ≤ ‖vn‖ ∧ ‖vn‖ ≤ 1 + (1 / (n + 1 : ℝ)) ∧
        ‖vstarn‖ ≤ 1 ∧ vstarn (incl₂₃ vn) = 1 ∧
        vstarn ((T₃.restrictScalars ℝ + antilinearToReal A₃) (incl₂₃ vn)) = z₀ := by
      intro n hn
      let δn : ℝ := 1 / (n + 1 : ℝ)
      have hδn_pos : 0 < δn := by positivity
      have hδn_lt_tol : δn < tol := by
        have h1 : tol⁻¹ < (n + 1 : ℝ) := by
          have hn_ge : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          have hceil : tol⁻¹ ≤ (Nat.ceil tol⁻¹ : ℝ) := Nat.le_ceil _
          dsimp only [N₀] at hn_ge
          push_cast at hn_ge
          linarith
        dsimp only [δn]
        rw [one_div, inv_lt_comm₀ (by positivity) htol_pos]
        exact h1
      have hδn_lt_one : δn < 1 := by
        have h1 : tol ≤ 1 / 2 := (min_le_left _ _).trans (by
          have : η ≤ 1 / 2 := min_le_right _ _; nlinarith)
        linarith
      obtain ⟨Y, _, _, _, hY_fd, hY_smooth, ι, hι_bij, hι_bounds⟩ :=
        exists_finiteDim_smooth_embedding M₃ hδn_pos
      let e : M₃ ≃ₗ[ℂ] Y := LinearEquiv.ofBijective ι.toLinearMap hι_bij
      let e_inv : Y →L[ℂ] M₃ :=
        { toLinearMap := e.symm.toLinearMap
          cont := LinearMap.continuous_of_finiteDimensional e.symm.toLinearMap }
      have he_left : ∀ u : M₃, e_inv (ι u) = u := fun u ↦ e.symm_apply_apply u
      have he_right : ∀ y : Y, ι (e_inv y) = y := fun y ↦ e.apply_symm_apply y
      have he_inv_bound : ∀ y : Y, ‖e_inv y‖ ≤ (1 + δn) * ‖y‖ := by
        intro y
        have h1 := (hι_bounds (e_inv y)).1
        rw [he_right] at h1
        rwa [inv_mul_le_iff₀ (by positivity)] at h1
      let TY : Y →L[ℂ] Y := (ι.comp T₃).comp e_inv
      let AY : Y →L⋆[ℂ] Y := (ι.comp A₃).comp e_inv
      have hTY_bound : ‖TY‖ ≤ M_op := by
        refine ContinuousLinearMap.opNorm_le_bound _ hM_op_pos.le fun y ↦ ?_
        calc ‖TY y‖ = ‖ι (T₃ (e_inv y))‖ := rfl
          _ ≤ ‖T₃ (e_inv y)‖ := (hι_bounds _).2
          _ ≤ ‖T₃‖ * ‖e_inv y‖ := T₃.le_opNorm _
          _ ≤ ‖T₃‖ * ((1 + δn) * ‖y‖) :=
              mul_le_mul_of_nonneg_left (he_inv_bound y) (norm_nonneg _)
          _ ≤ M_op * ‖y‖ := by
              dsimp only [M_op]
              nlinarith [norm_nonneg T₃, norm_nonneg A₃, norm_nonneg y,
                mul_nonneg (norm_nonneg T₃) (norm_nonneg y),
                mul_nonneg (norm_nonneg A₃) (norm_nonneg y)]
      have hAY_bound : ‖AY‖ ≤ M_op := by
        refine ContinuousLinearMap.opNorm_le_bound _ hM_op_pos.le fun y ↦ ?_
        calc ‖AY y‖ = ‖ι (A₃ (e_inv y))‖ := rfl
          _ ≤ ‖A₃ (e_inv y)‖ := (hι_bounds _).2
          _ ≤ ‖A₃‖ * ‖e_inv y‖ := A₃.le_opNorm _
          _ ≤ ‖A₃‖ * ((1 + δn) * ‖y‖) :=
              mul_le_mul_of_nonneg_left (he_inv_bound y) (norm_nonneg _)
          _ ≤ M_op * ‖y‖ := by
              dsimp only [M_op]
              nlinarith [norm_nonneg T₃, norm_nonneg A₃, norm_nonneg y,
                mul_nonneg (norm_nonneg T₃) (norm_nonneg y),
                mul_nonneg (norm_nonneg A₃) (norm_nonneg y)]
      have hιx₃_le : ‖ι x₃‖ ≤ 1 := by
        have h := (hι_bounds x₃).2
        rwa [hx₃_norm] at h
      have hιx₃_ge : (1 + δn)⁻¹ ≤ ‖ι x₃‖ := by
        have h := (hι_bounds x₃).1
        rwa [hx₃_norm, mul_one] at h
      have hιx₃_pos : 0 < ‖ι x₃‖ := lt_of_lt_of_le (inv_pos.mpr (by positivity)) hιx₃_ge
      let fY₀ : StrongDual ℂ Y := xstar₃.comp e_inv
      have hfY₀_bound : ‖fY₀‖ ≤ 1 + δn := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
        calc ‖fY₀ y‖ = ‖xstar₃ (e_inv y)‖ := rfl
          _ ≤ ‖xstar₃‖ * ‖e_inv y‖ := xstar₃.le_opNorm _
          _ ≤ 1 * ((1 + δn) * ‖y‖) :=
              mul_le_mul (le_of_eq hxstar₃_norm) (he_inv_bound y) (norm_nonneg _) zero_le_one
          _ = (1 + δn) * ‖y‖ := one_mul _
      have hfY₀_pos : 0 < ‖fY₀‖ := by
        have h1 : (1 : ℝ) = ‖fY₀ (ι x₃)‖ := by
          change _ = ‖xstar₃ (e_inv (ι x₃))‖
          rw [he_left, hxstar₃_x₃, norm_one]
        have h2 : ‖fY₀ (ι x₃)‖ ≤ ‖fY₀‖ * ‖ι x₃‖ := fY₀.le_opNorm _
        nlinarith [norm_nonneg fY₀]
      have hprod_ge : 1 ≤ ‖fY₀‖ * ‖ι x₃‖ := by
        have h1 : (1 : ℝ) = ‖fY₀ (ι x₃)‖ := by
          change _ = ‖xstar₃ (e_inv (ι x₃))‖
          rw [he_left, hxstar₃_x₃, norm_one]
        exact h1.le.trans (fY₀.le_opNorm _)
      have hprod_le : ‖fY₀‖ * ‖ι x₃‖ ≤ 1 + δn := by
        calc ‖fY₀‖ * ‖ι x₃‖ ≤ (1 + δn) * 1 :=
              mul_le_mul hfY₀_bound hιx₃_le (norm_nonneg _) (by positivity)
          _ = 1 + δn := mul_one _
      let wy : Y := (‖ι x₃‖⁻¹ : ℝ) • ι x₃
      let wystar : StrongDual ℂ Y := (‖fY₀‖⁻¹ : ℝ) • fY₀
      have hwy_norm : ‖wy‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ hιx₃_pos.ne']
      have hwystar_norm : ‖wystar‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ hfY₀_pos.ne']
      let M₁_in_M₃ : Submodule ℂ M₃ := M₁.comap M₃.subtype
      let Y₁ : Submodule ℂ Y := Submodule.map ι.toLinearMap M₁_in_M₃
      have hwy_Y₁ : wy ∈ Y₁ := by
        refine Submodule.mem_map.mpr ⟨(‖ι x₃‖⁻¹ : ℝ) • x₃, ?_, ?_⟩
        · exact M₁_in_M₃.smul_mem _ (hM₀_le_M₁ hxM₀)
        · change ι (((‖ι x₃‖⁻¹ : ℝ) : ℂ) • x₃) = ((‖ι x₃‖⁻¹ : ℝ) : ℂ) • ι x₃
          exact ι.map_smul _ _
      let wy₁ : Y₁ := ⟨wy, hwy_Y₁⟩
      let wystar_Y₁ : StrongDual ℂ Y₁ := wystar.comp Y₁.subtypeL
      have hwystar_Y₁_le : ‖wystar_Y₁‖ ≤ 1 := by
        calc ‖wystar_Y₁‖ ≤ ‖wystar‖ * ‖Y₁.subtypeL‖ := wystar.opNorm_comp_le Y₁.subtypeL
          _ ≤ 1 * 1 := mul_le_mul (le_of_eq hwystar_norm)
              (Submodule.norm_subtypeL_le Y₁) (norm_nonneg _) zero_le_one
          _ = 1 := mul_one 1
      have hwystar_wy : wystar wy = (((‖fY₀‖ * ‖ι x₃‖)⁻¹ : ℝ) : ℂ) := by
        dsimp only [wystar, wy]
        rw [smul_apply]
        change (‖fY₀‖⁻¹ : ℝ) • xstar₃ (e_inv (((‖ι x₃‖⁻¹ : ℝ) : ℂ) • ι x₃)) = _
        rw [e_inv.map_smul, he_left, xstar₃.map_smul, hxstar₃_x₃, smul_eq_mul, mul_one,
          Complex.real_smul]
        push_cast
        rw [mul_inv, mul_comm]
      have h1m_pos : 0 < 1 - δn := by linarith only [hδn_lt_one]
      have hinv_ge_prod : 1 - δn ≤ (‖fY₀‖ * ‖ι x₃‖)⁻¹ := by
        have hprod_mul : (1 - δn) * (‖fY₀‖ * ‖ι x₃‖) ≤ 1 := by
          calc (1 - δn) * (‖fY₀‖ * ‖ι x₃‖)
              ≤ (1 - δn) * (1 + δn) := mul_le_mul_of_nonneg_left hprod_le h1m_pos.le
            _ = 1 - δn ^ 2 := by ring
            _ ≤ 1 := sub_le_self 1 (sq_nonneg δn)
        rw [le_inv_comm₀ h1m_pos (zero_lt_one.trans_le hprod_ge), inv_eq_one_div,
          le_div_iff₀ h1m_pos, mul_comm]
        exact hprod_mul
      have hwystar_Y₁_ge : 1 - δn ≤ ‖wystar_Y₁‖ := by
        have h1 : (‖fY₀‖ * ‖ι x₃‖)⁻¹ = ‖wystar_Y₁ wy₁‖ := by
          change _ = ‖wystar wy‖
          rw [hwystar_wy, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
        have h2 : ‖wystar_Y₁ wy₁‖ ≤ ‖wystar_Y₁‖ * ‖wy₁‖ := wystar_Y₁.le_opNorm wy₁
        have hwy1_norm : ‖wy₁‖ = 1 := hwy_norm
        rw [hwy1_norm, mul_one] at h2
        linarith
      have hwystar_Y₁_pos : 0 < ‖wystar_Y₁‖ := by linarith
      let wystar₁ : StrongDual ℂ Y₁ := (‖wystar_Y₁‖⁻¹ : ℝ) • wystar_Y₁
      have hwystar₁_norm : ‖wystar₁‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ hwystar_Y₁_pos.ne']
      have hwystar₁_close : ‖wystar₁ - wystar_Y₁‖ ≤ δn := by
        have hdiff : wystar₁ - wystar_Y₁ = (((‖wystar_Y₁‖⁻¹ - 1 : ℝ)) • wystar_Y₁) := by
          dsimp only [wystar₁]; rw [sub_smul, one_smul]
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg
          (sub_nonneg.mpr ((one_le_inv₀ hwystar_Y₁_pos).mpr hwystar_Y₁_le)), sub_mul,
          inv_mul_cancel₀ hwystar_Y₁_pos.ne', one_mul]
        linarith
      have hbpb_in : ‖wystar₁ wy₁ - 1‖ < (2 * η) ^ 2 / 4 := by
        have hsplit : wystar₁ wy₁ - 1 = (wystar₁ - wystar_Y₁) wy₁ + (wystar wy - 1) := by
          change wystar₁ wy₁ - 1 = (wystar₁ wy₁ - wystar wy) + (wystar wy - 1)
          ring
        have h1 : ‖(wystar₁ - wystar_Y₁) wy₁‖ ≤ δn := by
          calc ‖(wystar₁ - wystar_Y₁) wy₁‖ ≤ ‖wystar₁ - wystar_Y₁‖ * ‖wy₁‖ :=
                (wystar₁ - wystar_Y₁).le_opNorm wy₁
            _ ≤ δn * ‖wy₁‖ := mul_le_mul_of_nonneg_right hwystar₁_close (norm_nonneg wy₁)
            _ = δn * 1 := congrArg (δn * ·) hwy_norm
            _ = δn := mul_one _
        have h2 : ‖wystar wy - 1‖ ≤ δn := by
          rw [hwystar_wy]
          have hcast : (((‖fY₀‖ * ‖ι x₃‖)⁻¹ : ℝ) : ℂ) - 1 =
              (-((1 - (‖fY₀‖ * ‖ι x₃‖)⁻¹ : ℝ) : ℂ)) := by push_cast; ring
          rw [hcast, norm_neg, Complex.norm_real, Real.norm_of_nonneg]
          · linarith only [hinv_ge_prod]
          · have hinv_le : (‖fY₀‖ * ‖ι x₃‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hprod_ge
            linarith
        have hsq : (2 * η) ^ 2 / 4 = η ^ 2 := by ring
        have hδ_eta : δn < η ^ 2 / 4 := lt_of_lt_of_le hδn_lt_tol (min_le_left _ _)
        calc ‖wystar₁ wy₁ - 1‖ ≤ ‖(wystar₁ - wystar_Y₁) wy₁‖ + ‖wystar wy - 1‖ := by
              rw [hsplit]; exact norm_add_le _ _
          _ ≤ δn + δn := add_le_add h1 h2
          _ < η ^ 2 := by linarith
          _ = (2 * η) ^ 2 / 4 := hsq.symm
      obtain ⟨uy₁, ustar₁, huy₁_pair, huy₁_dist, hustar₁_dist⟩ :=
        bishop_phelps_bollobas (x := wy₁) (x' := wystar₁) (by positivity) hwy_norm.le
          hwystar₁_norm hbpb_in
      obtain ⟨uystar, huystar_ext, huystar_norm⟩ := exists_extension_norm_eq Y₁ ustar₁
      rw [huy₁_pair.2.1] at huystar_norm
      let uy : Y := (uy₁ : Y)
      have huy_pair : (uy, uystar) ∈ spatialPairSet Y :=
        ⟨huy₁_pair.1, huystar_norm, by simpa using (huystar_ext uy₁).trans huy₁_pair.2.2⟩
      have huy_dist : ‖uy - wy‖ < 2 * η := by simpa [uy, wy₁] using huy₁_dist
      have hustar_comp_close : ‖uystar.comp Y₁.subtypeL - wystar_Y₁‖ < 2 * η + δn := by
        have heq : uystar.comp Y₁.subtypeL = ustar₁ := by
          ext v; exact huystar_ext v
        rw [heq]
        calc ‖ustar₁ - wystar_Y₁‖ ≤ ‖ustar₁ - wystar₁‖ + ‖wystar₁ - wystar_Y₁‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < 2 * η + δn := add_lt_add_of_lt_of_le hustar₁_dist hwystar₁_close
      have hT₃x₃ : T₃ x₃ = ⟨T x, hM₂_le_M₃ (hM₁_le_M₂ (hT_M₀ x hxM₀))⟩ := by
        have hx₃_eq : x₃ = incl₂₃ ⟨x, hM₁_le_M₂ (hM₀_le_M₁ hxM₀)⟩ := rfl
        rw [hx₃_eq, hT₃_on_M₂]
        rfl
      have hA₃x₃ : A₃ x₃ = ⟨A x, hM₂_le_M₃ (hM₁_le_M₂ (hA_M₀ x hxM₀))⟩ := by
        have hx₃_eq : x₃ = incl₂₃ ⟨x, hM₁_le_M₂ (hM₀_le_M₁ hxM₀)⟩ := rfl
        rw [hx₃_eq, hA₃_on_M₂]
        rfl
      have hTY_wy_Y₁ : TY wy ∈ Y₁ := by
        refine Submodule.mem_map.mpr ⟨((‖ι x₃‖⁻¹ : ℝ) : ℂ) • T₃ x₃, ?_, ?_⟩
        · refine M₁_in_M₃.smul_mem _ ?_
          change (T₃ x₃ : X) ∈ M₁
          rw [hT₃x₃]
          exact hT_M₀ x hxM₀
        · change ι (((‖ι x₃‖⁻¹ : ℝ) : ℂ) • T₃ x₃) =
            ι (T₃ (e_inv (((‖ι x₃‖⁻¹ : ℝ) : ℂ) • ι x₃)))
          rw [e_inv.map_smul, he_left, T₃.map_smul]
      have hAY_wy_Y₁ : AY wy ∈ Y₁ := by
        refine Submodule.mem_map.mpr ⟨((‖ι x₃‖⁻¹ : ℝ) : ℂ) • A₃ x₃, ?_, ?_⟩
        · refine M₁_in_M₃.smul_mem _ ?_
          change (A₃ x₃ : X) ∈ M₁
          rw [hA₃x₃]
          exact hA_M₀ x hxM₀
        · change ι (((‖ι x₃‖⁻¹ : ℝ) : ℂ) • A₃ x₃) =
            ι (A₃ (e_inv (((‖ι x₃‖⁻¹ : ℝ) : ℂ) • ι x₃)))
          rw [e_inv.map_smul, he_left, map_smulₛₗ A₃, Complex.conj_ofReal]
      have hwystar_TY_wy :
          wystar (TY wy) = (((‖fY₀‖ * ‖ι x₃‖)⁻¹ : ℝ) : ℂ) * xstar (T x) := by
        have hwy_eq : wy = ((‖ι x₃‖⁻¹ : ℝ) : ℂ) • ι x₃ := rfl
        have he_smul : e_inv (((‖ι x₃‖⁻¹ : ℝ) : ℂ) • ι x₃) = ((‖ι x₃‖⁻¹ : ℝ) : ℂ) • x₃ := by
          rw [e_inv.map_smul, he_left]
        have hT₃_smul : T₃ (((‖ι x₃‖⁻¹ : ℝ) : ℂ) • x₃) = ((‖ι x₃‖⁻¹ : ℝ) : ℂ) • T₃ x₃ :=
          T₃.map_smul _ _
        have hι_smul : ι (((‖ι x₃‖⁻¹ : ℝ) : ℂ) • T₃ x₃) = ((‖ι x₃‖⁻¹ : ℝ) : ℂ) • ι (T₃ x₃) :=
          ι.map_smul _ _
        have hx_smul : xstar₃ (((‖ι x₃‖⁻¹ : ℝ) : ℂ) • T₃ x₃) =
            ((‖ι x₃‖⁻¹ : ℝ) : ℂ) * xstar₃ (T₃ x₃) := by
          rw [xstar₃.map_smul, smul_eq_mul]
        rw [hwy_eq]
        change ‖fY₀‖⁻¹ • xstar₃ (e_inv (ι (T₃ (e_inv (((‖ι x₃‖⁻¹ : ℝ) : ℂ) • ι x₃))))) =
          (((‖fY₀‖ * ‖ι x₃‖)⁻¹ : ℝ) : ℂ) * xstar (T x)
        rw [he_smul, hT₃_smul, hι_smul, e_inv.map_smul, he_left, hx_smul, hT₃x₃]
        have hx3_eval : xstar₃ ⟨T x, hM₂_le_M₃ (hM₁_le_M₂ (hT_M₀ x hxM₀))⟩ = xstar (T x) := rfl
        rw [hx3_eval, Complex.real_smul]
        push_cast
        rw [mul_inv, mul_comm (‖ι x₃‖ : ℂ)⁻¹]
        ring
      have hwystar_AY_wy :
          wystar (AY wy) = (((‖fY₀‖ * ‖ι x₃‖)⁻¹ : ℝ) : ℂ) * xstar (A x) := by
        have hwy_eq : wy = ((‖ι x₃‖⁻¹ : ℝ) : ℂ) • ι x₃ := rfl
        have he_smul : e_inv (((‖ι x₃‖⁻¹ : ℝ) : ℂ) • ι x₃) = ((‖ι x₃‖⁻¹ : ℝ) : ℂ) • x₃ := by
          rw [e_inv.map_smul, he_left]
        have hA₃_smul :
            A₃ (((‖ι x₃‖⁻¹ : ℝ) : ℂ) • x₃) = star (((‖ι x₃‖⁻¹ : ℝ) : ℂ)) • A₃ x₃ :=
          map_smulₛₗ A₃ _ _
        have hι_smul :
            ι (star (((‖ι x₃‖⁻¹ : ℝ) : ℂ)) • A₃ x₃) = star (((‖ι x₃‖⁻¹ : ℝ) : ℂ)) • ι (A₃ x₃) :=
          ι.map_smul _ _
        have hx_smul : xstar₃ (star (((‖ι x₃‖⁻¹ : ℝ) : ℂ)) • A₃ x₃) =
            star (((‖ι x₃‖⁻¹ : ℝ) : ℂ)) * xstar₃ (A₃ x₃) := by
          rw [xstar₃.map_smul, smul_eq_mul]
        rw [hwy_eq]
        change ‖fY₀‖⁻¹ • xstar₃ (e_inv (ι (A₃ (e_inv (((‖ι x₃‖⁻¹ : ℝ) : ℂ) • ι x₃))))) =
          (((‖fY₀‖ * ‖ι x₃‖)⁻¹ : ℝ) : ℂ) * xstar (A x)
        rw [he_smul, hA₃_smul, hι_smul, e_inv.map_smul, he_left, hx_smul, hA₃x₃]
        have hconj : star (((‖ι x₃‖⁻¹ : ℝ) : ℂ)) = ((‖ι x₃‖⁻¹ : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        have hx3_eval : xstar₃ ⟨A x, hM₂_le_M₃ (hM₁_le_M₂ (hA_M₀ x hxM₀))⟩ = xstar (A x) := rfl
        rw [hconj, hx3_eval, Complex.real_smul]
        push_cast
        rw [mul_inv, mul_comm (‖ι x₃‖ : ℂ)⁻¹]
        ring
      have hTY_wy_norm : ‖TY wy‖ ≤ M_op := by
        calc ‖TY wy‖ ≤ ‖TY‖ * ‖wy‖ := TY.le_opNorm wy
          _ = ‖TY‖ * 1 := by rw [hwy_norm]
          _ ≤ M_op * 1 := mul_le_mul_of_nonneg_right hTY_bound zero_le_one
          _ = M_op := mul_one _
      have hAY_wy_norm : ‖AY wy‖ ≤ M_op := by
        calc ‖AY wy‖ ≤ ‖AY‖ * ‖wy‖ := AY.le_opNorm wy
          _ = ‖AY‖ * 1 := by rw [hwy_norm]
          _ ≤ M_op * 1 := mul_le_mul_of_nonneg_right hAY_bound zero_le_one
          _ = M_op := mul_one _
      have hTx_bound : ‖xstar (T x)‖ ≤ M_op := by
        calc ‖xstar (T x)‖ = ‖xstar₃ (T₃ x₃)‖ := by rw [hT₃x₃]; rfl
          _ ≤ ‖xstar₃‖ * ‖T₃ x₃‖ := xstar₃.le_opNorm _
          _ ≤ 1 * (‖T₃‖ * ‖x₃‖) :=
              mul_le_mul (le_of_eq hxstar₃_norm) (T₃.le_opNorm _) (norm_nonneg _) zero_le_one
          _ ≤ M_op := by
              rw [hx₃_norm, mul_one, one_mul]
              dsimp only [M_op]
              linarith [norm_nonneg T₃, norm_nonneg A₃]
      have hAx_bound : ‖xstar (A x)‖ ≤ M_op := by
        calc ‖xstar (A x)‖ = ‖xstar₃ (A₃ x₃)‖ := by rw [hA₃x₃]; rfl
          _ ≤ ‖xstar₃‖ * ‖A₃ x₃‖ := xstar₃.le_opNorm _
          _ ≤ 1 * (‖A₃‖ * ‖x₃‖) :=
              mul_le_mul (le_of_eq hxstar₃_norm) (A₃.le_opNorm _) (norm_nonneg _) zero_le_one
          _ ≤ M_op := by
              rw [hx₃_norm, mul_one, one_mul]
              dsimp only [M_op]
              linarith [norm_nonneg T₃, norm_nonneg A₃]
      have hscale_diff : ‖(((‖fY₀‖ * ‖ι x₃‖)⁻¹ : ℝ) : ℂ) - 1‖ ≤ δn := by
        have hcast : (((‖fY₀‖ * ‖ι x₃‖)⁻¹ : ℝ) : ℂ) - 1 =
            (-((1 - (‖fY₀‖ * ‖ι x₃‖)⁻¹ : ℝ) : ℂ)) := by push_cast; ring
        rw [hcast, norm_neg, Complex.norm_real, Real.norm_of_nonneg]
        · have h1m_pos : 0 < 1 - δn := by linarith only [hδn_lt_one]
          have hprod_mul : (1 - δn) * (‖fY₀‖ * ‖ι x₃‖) ≤ 1 := by
            calc (1 - δn) * (‖fY₀‖ * ‖ι x₃‖)
                ≤ (1 - δn) * (1 + δn) := mul_le_mul_of_nonneg_left hprod_le h1m_pos.le
              _ = 1 - δn ^ 2 := by ring
              _ ≤ 1 := sub_le_self 1 (sq_nonneg δn)
          have hinv_ge : 1 - δn ≤ (‖fY₀‖ * ‖ι x₃‖)⁻¹ := by
            have h1 := (le_inv_mul_iff₀ (zero_lt_one.trans_le hprod_ge)).mpr
              (by simpa [mul_comm] using hprod_mul)
            rwa [mul_one] at h1
          linarith only [hinv_ge]
        · have hinv_le : (‖fY₀‖ * ‖ι x₃‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hprod_ge
          linarith only [hinv_le]
      have hδ_gap : δn < gap / (8 * M_op) := lt_of_lt_of_le hδn_lt_tol (min_le_right _ _)
      have hη_gap : η ≤ gap / (8 * M_op) := min_le_left _ _
      have hT_close : ‖uystar (TY uy) - xstar (T x)‖ < gap := by
        have hsplit : uystar (TY uy) - xstar (T x) =
            uystar (TY (uy - wy)) +
              (uystar.comp Y₁.subtypeL - wystar_Y₁) ⟨TY wy, hTY_wy_Y₁⟩ +
              (wystar (TY wy) - xstar (T x)) := by
          change uystar (TY uy) - xstar (T x) =
            uystar (TY (uy - wy)) + (uystar (TY wy) - wystar (TY wy)) +
              (wystar (TY wy) - xstar (T x))
          rw [map_sub, map_sub]
          ring
        have ht1 : ‖uystar (TY (uy - wy))‖ ≤ M_op * (2 * η) := by
          calc ‖uystar (TY (uy - wy))‖ ≤ ‖uystar‖ * ‖TY (uy - wy)‖ := uystar.le_opNorm _
            _ ≤ 1 * (‖TY‖ * ‖uy - wy‖) :=
                mul_le_mul (le_of_eq huystar_norm) (TY.le_opNorm _) (norm_nonneg _) zero_le_one
            _ ≤ 1 * (M_op * (2 * η)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hTY_bound huy_dist.le (norm_nonneg _) hM_op_pos.le) zero_le_one
            _ = M_op * (2 * η) := one_mul _
        have ht2 : ‖(uystar.comp Y₁.subtypeL - wystar_Y₁) ⟨TY wy, hTY_wy_Y₁⟩‖ ≤
            (2 * η + δn) * M_op := by
          calc ‖(uystar.comp Y₁.subtypeL - wystar_Y₁) ⟨TY wy, hTY_wy_Y₁⟩‖
              ≤ ‖uystar.comp Y₁.subtypeL - wystar_Y₁‖ * ‖(⟨TY wy, hTY_wy_Y₁⟩ : Y₁)‖ :=
                (uystar.comp Y₁.subtypeL - wystar_Y₁).le_opNorm _
            _ ≤ (2 * η + δn) * M_op :=
                mul_le_mul hustar_comp_close.le hTY_wy_norm (norm_nonneg _) (by positivity)
        have ht3 : ‖wystar (TY wy) - xstar (T x)‖ ≤ δn * M_op := by
          rw [hwystar_TY_wy, ← sub_one_mul, norm_mul]
          exact mul_le_mul hscale_diff hTx_bound (norm_nonneg _) (by positivity)
        have hsum_lt : M_op * (2 * η) + (2 * η + δn) * M_op + δn * M_op < gap := by
          have h1 : M_op * η ≤ gap / 8 := by
            have := mul_le_mul_of_nonneg_left hη_gap hM_op_pos.le
            have hdiv : M_op * (gap / (8 * M_op)) = gap / 8 := by field_simp [hM_op_pos.ne']
            linarith only [this, hdiv]
          have h2 : M_op * δn < gap / 8 := by
            have := mul_lt_mul_of_pos_left hδ_gap hM_op_pos
            have hdiv : M_op * (gap / (8 * M_op)) = gap / 8 := by field_simp [hM_op_pos.ne']
            linarith only [this, hdiv]
          have hring : M_op * (2 * η) + (2 * η + δn) * M_op + δn * M_op =
              4 * (M_op * η) + 2 * (M_op * δn) := by ring
          linarith only [h1, h2, hgap_pos, hring]
        calc ‖uystar (TY uy) - xstar (T x)‖
            ≤ ‖uystar (TY (uy - wy)) +
                (uystar.comp Y₁.subtypeL - wystar_Y₁) ⟨TY wy, hTY_wy_Y₁⟩‖ +
              ‖wystar (TY wy) - xstar (T x)‖ := by rw [hsplit]; exact norm_add_le _ _
          _ ≤ ‖uystar (TY (uy - wy))‖ +
                ‖(uystar.comp Y₁.subtypeL - wystar_Y₁) ⟨TY wy, hTY_wy_Y₁⟩‖ +
              ‖wystar (TY wy) - xstar (T x)‖ := by gcongr; exact norm_add_le _ _
          _ ≤ M_op * (2 * η) + (2 * η + δn) * M_op + δn * M_op :=
              add_le_add (add_le_add ht1 ht2) ht3
          _ < gap := hsum_lt
      have hA_close : ‖uystar (AY uy) - xstar (A x)‖ < gap := by
        have hsplit : uystar (AY uy) - xstar (A x) =
            uystar (AY (uy - wy)) +
              (uystar.comp Y₁.subtypeL - wystar_Y₁) ⟨AY wy, hAY_wy_Y₁⟩ +
              (wystar (AY wy) - xstar (A x)) := by
          change uystar (AY uy) - xstar (A x) =
            uystar (AY (uy - wy)) + (uystar (AY wy) - wystar (AY wy)) +
              (wystar (AY wy) - xstar (A x))
          rw [map_sub, map_sub]
          ring
        have ht1 : ‖uystar (AY (uy - wy))‖ ≤ M_op * (2 * η) := by
          calc ‖uystar (AY (uy - wy))‖ ≤ ‖uystar‖ * ‖AY (uy - wy)‖ := uystar.le_opNorm _
            _ ≤ 1 * (‖AY‖ * ‖uy - wy‖) :=
                mul_le_mul (le_of_eq huystar_norm) (AY.le_opNorm _) (norm_nonneg _) zero_le_one
            _ ≤ 1 * (M_op * (2 * η)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hAY_bound huy_dist.le (norm_nonneg _) hM_op_pos.le) zero_le_one
            _ = M_op * (2 * η) := one_mul _
        have ht2 : ‖(uystar.comp Y₁.subtypeL - wystar_Y₁) ⟨AY wy, hAY_wy_Y₁⟩‖ ≤
            (2 * η + δn) * M_op := by
          calc ‖(uystar.comp Y₁.subtypeL - wystar_Y₁) ⟨AY wy, hAY_wy_Y₁⟩‖
              ≤ ‖uystar.comp Y₁.subtypeL - wystar_Y₁‖ * ‖(⟨AY wy, hAY_wy_Y₁⟩ : Y₁)‖ :=
                (uystar.comp Y₁.subtypeL - wystar_Y₁).le_opNorm _
            _ ≤ (2 * η + δn) * M_op :=
                mul_le_mul hustar_comp_close.le hAY_wy_norm (norm_nonneg _) (by positivity)
        have ht3 : ‖wystar (AY wy) - xstar (A x)‖ ≤ δn * M_op := by
          rw [hwystar_AY_wy, ← sub_one_mul, norm_mul]
          exact mul_le_mul hscale_diff hAx_bound (norm_nonneg _) (by positivity)
        have hsum_lt : M_op * (2 * η) + (2 * η + δn) * M_op + δn * M_op < gap := by
          have h1 : M_op * η ≤ gap / 8 := by
            have := mul_le_mul_of_nonneg_left hη_gap hM_op_pos.le
            have hdiv : M_op * (gap / (8 * M_op)) = gap / 8 := by field_simp [hM_op_pos.ne']
            linarith only [this, hdiv]
          have h2 : M_op * δn < gap / 8 := by
            have := mul_lt_mul_of_pos_left hδ_gap hM_op_pos
            have hdiv : M_op * (gap / (8 * M_op)) = gap / 8 := by field_simp [hM_op_pos.ne']
            linarith only [this, hdiv]
          have hring : M_op * (2 * η) + (2 * η + δn) * M_op + δn * M_op =
              4 * (M_op * η) + 2 * (M_op * δn) := by ring
          linarith only [h1, h2, hgap_pos, hring]
        calc ‖uystar (AY uy) - xstar (A x)‖
            ≤ ‖uystar (AY (uy - wy)) +
                (uystar.comp Y₁.subtypeL - wystar_Y₁) ⟨AY wy, hAY_wy_Y₁⟩‖ +
              ‖wystar (AY wy) - xstar (A x)‖ := by rw [hsplit]; exact norm_add_le _ _
          _ ≤ ‖uystar (AY (uy - wy))‖ +
                ‖(uystar.comp Y₁.subtypeL - wystar_Y₁) ⟨AY wy, hAY_wy_Y₁⟩‖ +
              ‖wystar (AY wy) - xstar (A x)‖ := by gcongr; exact norm_add_le _ _
          _ ≤ M_op * (2 * η) + (2 * η + δn) * M_op + δn * M_op :=
              add_le_add (add_le_add ht1 ht2) ht3
          _ < gap := hsum_lt
      have hz₀_in_disk : z₀ ∈ Metric.closedBall (uystar (TY uy)) ‖uystar (AY uy)‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h1 : ‖z₀ - uystar (TY uy)‖ ≤ ‖z₀ - xstar (T x)‖ + ‖uystar (TY uy) - xstar (T x)‖ := by
          have hsp : z₀ - uystar (TY uy) = (z₀ - xstar (T x)) - (uystar (TY uy) - xstar (T x)) := by
            ring
          rw [hsp]; exact norm_sub_le _ _
        have h2 : ‖xstar (A x)‖ - ‖uystar (AY uy)‖ ≤ ‖uystar (AY uy) - xstar (A x)‖ := by
          have hsub := norm_sub_norm_le (xstar (A x)) (uystar (AY uy))
          rwa [norm_sub_rev] at hsub
        dsimp only [gap] at hT_close hA_close
        linarith
      have hY₁_rank : 2 ≤ Module.rank ℂ Y₁ := by
        let e₁ : M₁_in_M₃ ≃ₗ[ℂ] Y₁ :=
          { toFun := fun u ↦ ⟨ι (u : M₃), Submodule.mem_map.mpr ⟨u, u.2, rfl⟩⟩
            map_add' := fun u v ↦ Subtype.ext (map_add ι (u : M₃) (v : M₃))
            map_smul' := fun c u ↦ Subtype.ext (map_smul ι c (u : M₃))
            invFun := fun y ↦
              ⟨e_inv (y : Y), by
                obtain ⟨u, hu, hy⟩ := Submodule.mem_map.mp y.2
                have hy' : ι u = (y : Y) := hy
                rw [← hy', he_left]
                exact hu⟩
            left_inv := fun u ↦ Subtype.ext (he_left (u : M₃))
            right_inv := fun y ↦ Subtype.ext (he_right (y : Y)) }
        let e₀₁ : M₁ ≃ₗ[ℂ] M₁_in_M₃ :=
          { toFun := fun u ↦ ⟨⟨(u : X), hM₁_le_M₂.trans hM₂_le_M₃ u.2⟩, u.2⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            invFun := fun u ↦ ⟨((u : M₃) : X), u.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have hrk_eq : Module.rank ℂ Y₁ = Module.rank ℂ M₁ :=
          (e₀₁.trans e₁).rank_eq.symm
        rw [hrk_eq]
        have hM₀_in_M₁ : M₀ ≤ M₁ := hM₀_le_M₁
        exact hM₀.trans (Submodule.rank_mono hM₀_in_M₁)
      obtain ⟨N₀_Y₁, huy₁_N₀, hN₀_Y₁_fd, hN₀_Y₁_rk⟩ :=
        exists_finDim_rank_ge_two_containing hY₁_rank uy₁
      let N₀_Y : Submodule ℂ Y := N₀_Y₁.map Y₁.subtype
      have huy_N₀_Y : uy ∈ N₀_Y := Submodule.mem_map.mpr ⟨uy₁, huy₁_N₀, rfl⟩
      have hN₀_Y_fd : FiniteDimensional ℂ N₀_Y := Module.Finite.map N₀_Y₁ Y₁.subtype
      have hN₀_Y_rk : 2 ≤ Module.rank ℂ N₀_Y := by
        have hrk : Module.rank ℂ N₀_Y₁ = Module.rank ℂ N₀_Y :=
          (Submodule.equivMapOfInjective Y₁.subtype (Submodule.injective_subtype Y₁) N₀_Y₁).rank_eq
        rwa [← hrk]
      have : NormedSpace.IsSmoothNorm Y := hY_smooth
      obtain ⟨py, pystar, hpy_sub, hpy_pair, hpy_eval⟩ :=
        closedBall_subset_banachNumericalRange_of_isSmoothNorm TY AY huy_pair huy_N₀_Y
          hN₀_Y_rk hz₀_in_disk
      let Y₂ : Submodule ℂ Y := Submodule.map ι.toLinearMap M₂_in_M₃
      have hpy_Y₂ : py ∈ Y₂ := by
        have hN₀_le_Y₁ : N₀_Y ≤ Y₁ := Submodule.map_le_iff_le_comap.mpr fun _ _ ↦ by
          simp [Y₁]
        have hY₁_le_Y₂ : Y₁ ≤ Y₂ := Submodule.map_mono (fun u hu ↦ hM₁_le_M₂ hu)
        have hTY_Y₁_Y₂ : ∀ w ∈ Y₁, TY w ∈ Y₂ := by
          intro w hw
          obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hw
          refine Submodule.mem_map.mpr ⟨T₃ u, ?_, ?_⟩
          · have huM₂ : (u : X) ∈ M₂ := hM₁_le_M₂ hu
            have hu_eq : u = incl₂₃ ⟨(u : X), huM₂⟩ := rfl
            rw [hu_eq, hT₃_on_M₂]
            exact hT_M₁ (u : X) hu
          · change ι (T₃ u) = (ι.comp T₃) (e_inv (ι u))
            rw [he_left]
            rfl
        have hAY_Y₁_Y₂ : ∀ w ∈ Y₁, AY w ∈ Y₂ := by
          intro w hw
          obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hw
          refine Submodule.mem_map.mpr ⟨A₃ u, ?_, ?_⟩
          · have huM₂ : (u : X) ∈ M₂ := hM₁_le_M₂ hu
            have hu_eq : u = incl₂₃ ⟨(u : X), huM₂⟩ := rfl
            rw [hu_eq, hA₃_on_M₂]
            exact hA_M₁ (u : X) hu
          · change ι (A₃ u) = (ι.comp A₃) (e_inv (ι u))
            rw [he_left]
            rfl
        have hsub_le :
            N₀_Y ⊔ Submodule.span ℂ (TY '' (N₀_Y : Set Y)) ⊔
              Submodule.span ℂ (AY '' (N₀_Y : Set Y)) ≤ Y₂ := by
          refine sup_le (sup_le (hN₀_le_Y₁.trans hY₁_le_Y₂) ?_) ?_
          · exact Submodule.span_le.mpr fun z ⟨w, hw, hz⟩ ↦ hz ▸ hTY_Y₁_Y₂ w (hN₀_le_Y₁ hw)
          · exact Submodule.span_le.mpr fun z ⟨w, hw, hz⟩ ↦ hz ▸ hAY_Y₁_Y₂ w (hN₀_le_Y₁ hw)
        exact hsub_le hpy_sub
      obtain ⟨v₃, hv₃_M₂, hv₃_eq⟩ := Submodule.mem_map.mp hpy_Y₂
      let vn : M₂ := ⟨(v₃ : X), hv₃_M₂⟩
      have hvn_eq : ι (incl₂₃ vn) = py := hv₃_eq
      let vstarn : StrongDual ℂ M₃ := pystar.comp ι
      have hvn_ge : 1 ≤ ‖vn‖ := by
        have h1 : (1 : ℝ) = ‖py‖ := hpy_pair.1.symm
        rw [← hvn_eq] at h1
        have h2 : ‖ι (incl₂₃ vn)‖ ≤ ‖incl₂₃ vn‖ := (hι_bounds _).2
        have h3 : ‖incl₂₃ vn‖ = ‖vn‖ := rfl
        linarith
      have hvn_le : ‖vn‖ ≤ 1 + (1 / (n + 1 : ℝ)) := by
        have h1 : ‖incl₂₃ vn‖ = ‖e_inv py‖ := by rw [← hvn_eq, he_left]
        have h2 : ‖e_inv py‖ ≤ (1 + δn) * ‖py‖ := he_inv_bound py
        rw [hpy_pair.1, mul_one] at h2
        change ‖incl₂₃ vn‖ ≤ 1 + δn
        linarith
      have hvstarn_le : ‖vstarn‖ ≤ 1 := by
        have hι_opNorm : ‖ι‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
            rw [one_mul]; exact (hι_bounds u).2
        calc ‖vstarn‖ ≤ ‖pystar‖ * ‖ι‖ := pystar.opNorm_comp_le ι
          _ ≤ 1 * 1 := mul_le_mul (le_of_eq hpy_pair.2.1) hι_opNorm (norm_nonneg _) zero_le_one
          _ = 1 := mul_one 1
      have hvstarn_vn : vstarn (incl₂₃ vn) = 1 := by
        dsimp only [vstarn]
        rw [ContinuousLinearMap.comp_apply, hvn_eq, hpy_pair.2.2]
      have hvstarn_eval :
          vstarn ((T₃.restrictScalars ℝ + antilinearToReal A₃) (incl₂₃ vn)) = z₀ := by
        have hTY_vn : TY py = ι (T₃ (incl₂₃ vn)) := by
          dsimp only [TY]
          rw [← hvn_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, he_left]
        have hAY_vn : AY py = ι (A₃ (incl₂₃ vn)) := by
          dsimp only [AY]
          rw [← hvn_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, he_left]
        dsimp only [vstarn]
        simp only [add_apply, ContinuousLinearMap.coe_restrictScalars',
          antilinearToReal_apply,
          ContinuousLinearMap.comp_apply, map_add] at hpy_eval ⊢
        rw [← hTY_vn, ← hAY_vn]
        exact hpy_eval
      exact ⟨vn, vstarn, hvn_ge, hvn_le, hvstarn_le, hvstarn_vn, hvstarn_eval⟩
    exact ⟨T₃, A₃, N₀, hT₃_on_M₂, hA₃_on_M₂, h_approx⟩

/-- **Theorem 5.8** (`main.tex:798-803`): on any complex Banach space `X` of rank at least
`2`, for any `T : X →L[ℂ] X`, `A : X →L⋆[ℂ] X`, and `(x, x^*) ∈ Π(X)`,
`{z ∈ ℂ | ‖z - x^*(T x)‖ ≤ ‖x^*(A x)‖} ⊆ W(T + A)`. -/
theorem closedBall_subset_banachNumericalRange_add {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (hdim : 2 ≤ Module.rank ℂ X)
    (T : X →L[ℂ] X) (A : X →L⋆[ℂ] X)
    {x : X} {xstar : StrongDual ℂ X} (hx : (x, xstar) ∈ spatialPairSet X) :
    Metric.closedBall (xstar (T x)) ‖xstar (A x)‖ ⊆
      banachNumericalRange (T.restrictScalars ℝ + antilinearToReal A) := by
  intro z₀ hz₀
  rw [Metric.mem_closedBall, dist_eq_norm] at hz₀
  by_cases h_eq : ‖z₀ - xstar (T x)‖ = ‖xstar (A x)‖
  · exact sphere_subset_banachNumericalRange_add T A hx (by rwa [Metric.mem_sphere, dist_eq_norm])
  · have h_lt : ‖z₀ - xstar (T x)‖ < ‖xstar (A x)‖ := lt_of_le_of_ne hz₀ h_eq
    obtain ⟨M₀, hxM₀, _, hM₀⟩ := exists_finDim_rank_ge_two_containing hdim x
    obtain ⟨M_T0, hle_T0, hmap_T0, _⟩ := exists_finDim_image_sup M₀ (T : X →ₛₗ[RingHom.id ℂ] X)
    obtain ⟨M₁, hle_TA0, hmap_A0, hM₁_fd⟩ :=
      exists_finDim_antilinear_image_sup M_T0 (A : X →ₛₗ[starRingEnd ℂ] X)
    obtain ⟨M_T1, hle_T1, hmap_T1, _⟩ := exists_finDim_image_sup M₁ (T : X →ₛₗ[RingHom.id ℂ] X)
    obtain ⟨M₂, hle_TA1, hmap_A1, hM₂_fd⟩ :=
      exists_finDim_antilinear_image_sup M_T1 (A : X →ₛₗ[starRingEnd ℂ] X)
    obtain ⟨M_T2, hle_T2, hmap_T2, _⟩ := exists_finDim_image_sup M₂ (T : X →ₛₗ[RingHom.id ℂ] X)
    obtain ⟨M₃, hle_TA2, hmap_A2, hM₃_fd⟩ :=
      exists_finDim_antilinear_image_sup M_T2 (A : X →ₛₗ[starRingEnd ℂ] X)
    have hM₀_le_M₁ : M₀ ≤ M₁ := hle_T0.trans hle_TA0
    have hM₁_le_M₂ : M₁ ≤ M₂ := hle_T1.trans hle_TA1
    have hM₂_le_M₃ : M₂ ≤ M₃ := hle_T2.trans hle_TA2
    have hT_M₀ : ∀ m ∈ M₀, T m ∈ M₁ := fun m hm ↦ hle_TA0 (hmap_T0 m hm)
    have hA_M₀ : ∀ m ∈ M₀, A m ∈ M₁ := fun m hm ↦ hmap_A0 m (hle_T0 hm)
    have hT_M₁ : ∀ m ∈ M₁, T m ∈ M₂ := fun m hm ↦ hle_TA1 (hmap_T1 m hm)
    have hA_M₁ : ∀ m ∈ M₁, A m ∈ M₂ := fun m hm ↦ hmap_A1 m (hle_T1 hm)
    have hT_M₂ : ∀ m ∈ M₂, T m ∈ M₃ := fun m hm ↦ hle_TA2 (hmap_T2 m hm)
    have hA_M₂ : ∀ m ∈ M₂, A m ∈ M₃ := fun m hm ↦ hmap_A2 m (hle_T2 hm)
    obtain ⟨T₃, A₃, N₀, hT₃_on_M₂, hA₃_on_M₂, h_approx⟩ :=
      exists_fd_smooth_approx T A hx hxM₀ hM₀ hM₀_le_M₁ hM₁_le_M₂ hM₂_le_M₃
        hT_M₀ hA_M₀ hT_M₁ hA_M₁ hT_M₂ hA_M₂ h_lt
    let incl₂₃ : M₂ →L[ℂ] M₃ := submoduleInclusionL hM₂_le_M₃
    choose vn vstarn hvn_ge hvn_le hvstarn_le hvstarn_vn hvstarn_eval using h_approx
    let seq_v : ℕ → M₂ := fun k ↦ vn (k + N₀) (Nat.le_add_left N₀ k)
    let seq_vstar : ℕ → StrongDual ℂ M₃ := fun k ↦ vstarn (k + N₀) (Nat.le_add_left N₀ k)
    have hseq_v_bdd : ∀ k : ℕ, seq_v k ∈ Metric.closedBall (0 : M₂) 2 := by
      intro k
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 := hvn_le (k + N₀) (Nat.le_add_left N₀ k)
      have h2 : (1 : ℝ) / ((k + N₀ : ℕ) + 1 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        norm_cast
        omega
      linarith
    have hseq_vstar_bdd : ∀ k : ℕ, seq_vstar k ∈ Metric.closedBall (0 : StrongDual ℂ M₃) 1 := by
      intro k
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hvstarn_le _ _
    have : FiniteDimensional ℝ M₂ := Module.Finite.trans ℂ M₂
    have : ProperSpace M₂ := FiniteDimensional.proper ℝ M₂
    have : FiniteDimensional ℂ (StrongDual ℂ M₃) := Module.Finite.of_injective
      (ContinuousLinearMap.coeLM ℂ : StrongDual ℂ M₃ →ₗ[ℂ] Module.Dual ℂ M₃)
      fun f g h ↦ ContinuousLinearMap.ext fun u ↦ DFunLike.congr_fun h u
    have : FiniteDimensional ℝ (StrongDual ℂ M₃) := Module.Finite.trans ℂ (StrongDual ℂ M₃)
    have : ProperSpace (StrongDual ℂ M₃) := FiniteDimensional.proper ℝ (StrongDual ℂ M₃)
    obtain ⟨v, _, ns, hns, hv_lim⟩ :=
      (isCompact_closedBall (0 : M₂) 2).tendsto_subseq hseq_v_bdd
    obtain ⟨vstar, hvstar_ball, ks, hks, hvstar_lim⟩ :=
      (isCompact_closedBall (0 : StrongDual ℂ M₃) 1).tendsto_subseq (fun j ↦ hseq_vstar_bdd (ns j))
    let idx : ℕ → ℕ := fun j ↦ ns (ks j)
    have hv_sub : Tendsto (fun j ↦ seq_v (idx j)) atTop (𝓝 v) := hv_lim.comp hks.tendsto_atTop
    have hvstar_sub : Tendsto (fun j ↦ seq_vstar (idx j)) atTop (𝓝 vstar) := hvstar_lim
    have hv_norm_ge : 1 ≤ ‖v‖ :=
      ge_of_tendsto' hv_sub.norm fun j ↦ hvn_ge _ _
    have hv_norm_le : ‖v‖ ≤ 1 := by
      have h_idx_tendsto : Tendsto (fun j : ℕ ↦ idx j + N₀) atTop atTop :=
        tendsto_atTop_mono (fun j ↦ Nat.le_add_right (idx j) N₀) ((hns.comp hks).tendsto_atTop)
      have h_div_tendsto : Tendsto (fun j : ℕ ↦ 1 + (1 / ((idx j + N₀ : ℕ) + 1 : ℝ)))
          atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp h_idx_tendsto)
      have hle := le_of_tendsto_of_tendsto hv_sub.norm h_div_tendsto
        (Eventually.of_forall fun j ↦ hvn_le (idx j + N₀) (Nat.le_add_left N₀ (idx j)))
      simpa using hle
    have hv_norm : ‖v‖ = 1 := le_antisymm hv_norm_le hv_norm_ge
    have hvstar_v : vstar (incl₂₃ v) = 1 := by
      have htend : Tendsto (fun j ↦ seq_vstar (idx j) (incl₂₃ (seq_v (idx j))))
          atTop (𝓝 (vstar (incl₂₃ v))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hlim1 : Tendsto (fun j ↦ 1 * ‖incl₂₃ (seq_v (idx j)) - incl₂₃ v‖) atTop (𝓝 (1 * 0)) :=
          tendsto_const_nhds.mul
            (tendsto_iff_norm_sub_tendsto_zero.mp (incl₂₃.continuous.tendsto v |>.comp hv_sub))
        have hlim2 : Tendsto (fun j ↦ ‖(seq_vstar (idx j) - vstar) (incl₂₃ v)‖) atTop (𝓝 0) := by
          have happ :=
            (ContinuousLinearMap.apply ℂ ℂ (incl₂₃ v)).continuous.tendsto vstar
          exact tendsto_iff_norm_sub_tendsto_zero.mp (happ.comp hvstar_sub)
        rw [mul_zero] at hlim1
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
          (add_zero (0 : ℝ) ▸ hlim1.add hlim2)
        have hsplit : seq_vstar (idx j) (incl₂₃ (seq_v (idx j))) - vstar (incl₂₃ v) =
            seq_vstar (idx j) (incl₂₃ (seq_v (idx j)) - incl₂₃ v) +
              (seq_vstar (idx j) - vstar) (incl₂₃ v) := by
          simp [map_sub, sub_apply]
        rw [hsplit]
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        calc ‖seq_vstar (idx j) (incl₂₃ (seq_v (idx j)) - incl₂₃ v)‖
            ≤ ‖seq_vstar (idx j)‖ * ‖incl₂₃ (seq_v (idx j)) - incl₂₃ v‖ :=
              (seq_vstar (idx j)).le_opNorm _
          _ ≤ 1 * ‖incl₂₃ (seq_v (idx j)) - incl₂₃ v‖ :=
              mul_le_mul_of_nonneg_right (hvstarn_le _ _) (norm_nonneg _)
      have hconst : (fun j ↦ seq_vstar (idx j) (incl₂₃ (seq_v (idx j)))) = fun _ ↦ (1 : ℂ) :=
        funext fun j ↦ hvstarn_vn _ _
      rw [hconst] at htend
      exact (tendsto_const_nhds_iff.mp htend).symm
    have hvstar_norm : ‖vstar‖ = 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hvstar_ball
      refine le_antisymm hvstar_ball ?_
      have h1 : (1 : ℝ) = ‖vstar (incl₂₃ v)‖ := by simp [hvstar_v]
      calc (1 : ℝ) = ‖vstar (incl₂₃ v)‖ := h1
        _ ≤ ‖vstar‖ * ‖incl₂₃ v‖ := vstar.le_opNorm _
        _ = ‖vstar‖ := by change ‖vstar‖ * ‖v‖ = ‖vstar‖; rw [hv_norm, mul_one]
    have hvstar_eval :
        vstar ((T₃.restrictScalars ℝ + antilinearToReal A₃) (incl₂₃ v)) = z₀ := by
      let op₃ : M₂ →L[ℝ] M₃ :=
        (T₃.restrictScalars ℝ + antilinearToReal A₃).comp (incl₂₃.restrictScalars ℝ)
      have htend : Tendsto (fun j ↦ seq_vstar (idx j) (op₃ (seq_v (idx j))))
          atTop (𝓝 (vstar (op₃ v))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hlim1 : Tendsto (fun j ↦ 1 * ‖op₃ (seq_v (idx j)) - op₃ v‖) atTop (𝓝 (1 * 0)) :=
          tendsto_const_nhds.mul
            (tendsto_iff_norm_sub_tendsto_zero.mp (op₃.continuous.tendsto v |>.comp hv_sub))
        have hlim2 : Tendsto (fun j ↦ ‖(seq_vstar (idx j) - vstar) (op₃ v)‖) atTop (𝓝 0) := by
          have happ :=
            (ContinuousLinearMap.apply ℂ ℂ (op₃ v)).continuous.tendsto vstar
          exact tendsto_iff_norm_sub_tendsto_zero.mp (happ.comp hvstar_sub)
        rw [mul_zero] at hlim1
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
          (add_zero (0 : ℝ) ▸ hlim1.add hlim2)
        have hsplit : seq_vstar (idx j) (op₃ (seq_v (idx j))) - vstar (op₃ v) =
            seq_vstar (idx j) (op₃ (seq_v (idx j)) - op₃ v) +
              (seq_vstar (idx j) - vstar) (op₃ v) := by
          simp [map_sub, sub_apply]
        rw [hsplit]
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        calc ‖seq_vstar (idx j) (op₃ (seq_v (idx j)) - op₃ v)‖
            ≤ ‖seq_vstar (idx j)‖ * ‖op₃ (seq_v (idx j)) - op₃ v‖ :=
              (seq_vstar (idx j)).le_opNorm _
          _ ≤ 1 * ‖op₃ (seq_v (idx j)) - op₃ v‖ :=
              mul_le_mul_of_nonneg_right (hvstarn_le _ _) (norm_nonneg _)
      have hconst : (fun j ↦ seq_vstar (idx j) (op₃ (seq_v (idx j)))) = fun _ ↦ z₀ :=
        funext fun j ↦ hvstarn_eval _ _
      rw [hconst] at htend
      exact (tendsto_const_nhds_iff.mp htend).symm
    obtain ⟨wstar, hwstar_ext, hwstar_norm⟩ := exists_extension_norm_eq M₃ vstar
    rw [hvstar_norm] at hwstar_norm
    refine ⟨(v : X), wstar, ⟨hv_norm, hwstar_norm, ?_⟩, ?_⟩
    · have h1 : ((incl₂₃ v : M₃) : X) = (v : X) := rfl
      rw [← h1]
      exact (hwstar_ext (incl₂₃ v)).trans hvstar_v
    · have hop_eq : (T.restrictScalars ℝ + antilinearToReal A) (v : X) =
          ((T₃.restrictScalars ℝ + antilinearToReal A₃) (incl₂₃ v) : X) := by
        simp only [incl₂₃, add_apply, ContinuousLinearMap.coe_restrictScalars',
          antilinearToReal_apply, Submodule.coe_add, hT₃_on_M₂, hA₃_on_M₂]
        rfl
      rw [hop_eq]
      exact (hwstar_ext _).trans hvstar_eval

/-- **Corollary 5.9** (`main.tex:862-869`): if `X` is a complex Banach space of rank at least
`2`, `T : X →L[ℂ] X`, and `A : X →L⋆[ℂ] X`, then `W(T + A)` is the union over `(x, x^*) ∈ Π(X)`
of the closed disks `{z ∈ ℂ | ‖z - x^*(T x)‖ ≤ ‖x^*(A x)‖}`. -/
theorem banachNumericalRange_add_eq_iUnion_closedBall {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (hdim : 2 ≤ Module.rank ℂ X)
    (T : X →L[ℂ] X) (A : X →L⋆[ℂ] X) :
    banachNumericalRange (T.restrictScalars ℝ + antilinearToReal A) =
      ⋃ p ∈ spatialPairSet X, Metric.closedBall (p.2 (T p.1)) ‖p.2 (A p.1)‖ := by
  ext z
  simp only [Set.mem_iUnion, exists_prop, Prod.exists]
  constructor
  · rintro ⟨x, xstar, hx, rfl⟩
    refine ⟨x, xstar, hx, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp only [add_apply, ContinuousLinearMap.coe_restrictScalars',
      antilinearToReal_apply, map_add]
    rw [add_sub_cancel_left]
  · rintro ⟨x, xstar, hx, hz⟩
    exact closedBall_subset_banachNumericalRange_add hdim T A hx hz

/-- **Corollary 5.10** (part 1): if `X` is a complex Banach space of rank at least `2`,
`T : X →L[ℂ] X`, `A : X →L⋆[ℂ] X`, and `α, β : ℂ` satisfy `‖α‖ ≤ ‖β‖`, then
`W(T + α • A) ⊆ W(T + β • A)`. -/
theorem banachNumericalRange_add_smul_subset {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (hdim : 2 ≤ Module.rank ℂ X)
    (T : X →L[ℂ] X) (A : X →L⋆[ℂ] X) {α β : ℂ} (hαβ : ‖α‖ ≤ ‖β‖) :
    banachNumericalRange (T.restrictScalars ℝ + antilinearToReal (α • A)) ⊆
      banachNumericalRange (T.restrictScalars ℝ + antilinearToReal (β • A)) := by
  rw [banachNumericalRange_add_eq_iUnion_closedBall hdim T (α • A),
    banachNumericalRange_add_eq_iUnion_closedBall hdim T (β • A)]
  refine Set.iUnion₂_mono fun p _ ↦ Metric.closedBall_subset_closedBall ?_
  simp only [smul_apply, map_smul, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right hαβ (norm_nonneg _)

/-- **Corollary 5.10** (part 2): if `X` is a complex Banach space of rank at least `2`,
`T : X →L[ℂ] X`, and `A : X →L⋆[ℂ] X`, then `W(T) ⊆ W(T + A)`. -/
theorem banachNumericalRange_subset_banachNumericalRange_add {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (hdim : 2 ≤ Module.rank ℂ X)
    (T : X →L[ℂ] X) (A : X →L⋆[ℂ] X) :
    banachNumericalRange (T.restrictScalars ℝ) ⊆
      banachNumericalRange (T.restrictScalars ℝ + antilinearToReal A) := by
  have hsub := banachNumericalRange_add_smul_subset hdim T A (α := 0) (β := 1) (by simp)
  have h0 : T.restrictScalars ℝ + antilinearToReal ((0 : ℂ) • A) = T.restrictScalars ℝ := by
    ext x
    simp [antilinearToReal_apply]
  have h1 : (1 : ℂ) • A = A := one_smul ℂ A
  rwa [h0, h1] at hsub

end DiskInclusion

end Papers.arxiv_2508_04347
