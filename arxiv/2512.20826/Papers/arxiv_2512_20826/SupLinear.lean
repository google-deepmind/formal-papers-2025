module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Optimal Algorithms for
   Nonlinear Estimation with Convex Models", arXiv:2512.20826 (v1),
   https://arxiv.org/abs/2512.20826.
   Original paper copyright (c) 2025 Simon Foucart (retained under CC BY 4.0), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5 of the legalcode). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original author is implied. See
   README.md.
-/

public import Papers.arxiv_2512_20826.Separation

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Optimal Sup-Affine, Inf-Affine, and Linear Estimation (`arxiv-2512.20826`)

Section 1 optimal recovery for linear functionals (Smolyak's linear theorem on symmetric convex
models and Sukharev's affine theorem on general convex models), Section 2.1 optimality results for
sup-linear and inf-linear target functionals, norm estimation via dual representations, and the
Section 2.3 reduction for inaccurate observations.

## Main declarations

* `Papers.«arxiv-2512.20826».exists_key_bound_of_supLinear`: separation inequality (1)
  for each linear component `γ_iStar` of a sup-linear functional `γ` on a nonempty convex set `K`.
* `Papers.«arxiv-2512.20826».optimal_supAffine_of_supLinear_linear`: general linear-algebraic
  existence of an optimal sup-affine estimator for a sup-linear functional on a nonempty convex set.
* `Papers.«arxiv-2512.20826».optimal_supAffine_of_supLinear`: normed-space optimality theorem
  (Theorem 1) for a sup-linear functional over continuous linear functionals on a convex
  set containing `0`.
* `Papers.«arxiv-2512.20826».optimal_affine_of_linear_linear`,
  `Papers.«arxiv-2512.20826».optimal_affine_of_linear`: Sukharev's affine optimal-recovery theorem
  for a single linear functional on a convex set.
* `Papers.«arxiv-2512.20826».optimal_linear_of_linear_symmetric_linear`,
  `Papers.«arxiv-2512.20826».optimal_linear_of_linear_symmetric`: Smolyak's linear optimal-recovery
  theorem for a single linear functional on a convex set symmetric about the origin.
* `Papers.«arxiv-2512.20826».convexOn_supAffineFun`: convexity of a pointwise bounded-above
  sup-affine functional on any convex subset of `ℝ^m`.
* `Papers.«arxiv-2512.20826».norm_eq_iSup_unitBallDual`,
  `Papers.«arxiv-2512.20826».norm_eq_iSup_unitSphereDual`: representation of a seminorm or norm as
  the supremum over unit-ball or unit-sphere dual functionals.
* `Papers.«arxiv-2512.20826».optimal_supAffine_for_norm`,
  `Papers.«arxiv-2512.20826».optimal_supAffine_for_norm_unitSphere`: existence of an optimal
  sup-affine estimator for the seminorm or norm on a convex model containing `0`.
* `Papers.«arxiv-2512.20826».optimal_infAffine_of_infLinear`: existence of an optimal inf-affine
  estimator for an inf-linear functional by negation duality.
* `Papers.«arxiv-2512.20826».inexact_optimal_supAffine`: Section 2.3 optimality of a sup-affine
  estimator under convex additive observation errors `e ∈ E` containing `0`.
* `Papers.«arxiv-2512.20826».supLinear_nonvacuity_witness`: explicit unconditional non-degenerate
  joint-hypothesis witness on `EuclideanSpace ℝ (Fin 2)` instantiating both
  `optimal_supAffine_of_supLinear` and `optimal_linear_of_linear_symmetric`.

## Source correspondence

Read against `OR_NonlinearQ_v3.tex` (`arXiv:2512.20826v1`):

* Section 1 & Section 3.2 Remark (Smolyak's linear recovery theorem and Sukharev's affine recovery
  theorem): `Papers.«arxiv-2512.20826».optimal_linear_of_linear_symmetric_linear`,
  `Papers.«arxiv-2512.20826».optimal_linear_of_linear_symmetric`,
  `Papers.«arxiv-2512.20826».optimal_affine_of_linear_linear`,
  `Papers.«arxiv-2512.20826».optimal_affine_of_linear`.
* Section 2.1 (Theorem 1, Eq. (1)--(4)):
  `Papers.«arxiv-2512.20826».exists_key_bound_of_supLinear`,
  `Papers.«arxiv-2512.20826».optimal_supAffine_of_supLinear_linear`,
  `Papers.«arxiv-2512.20826».optimal_supAffine_of_supLinear`.
* Section 2.1 (norm and inf-linear remarks):
  `Papers.«arxiv-2512.20826».convexOn_supAffineFun`,
  `Papers.«arxiv-2512.20826».norm_eq_iSup_unitBallDual`,
  `Papers.«arxiv-2512.20826».norm_eq_iSup_unitSphereDual`,
  `Papers.«arxiv-2512.20826».optimal_supAffine_for_norm`,
  `Papers.«arxiv-2512.20826».optimal_supAffine_for_norm_unitSphere`,
  `Papers.«arxiv-2512.20826».optimal_infAffine_of_infLinear`.
* Section 2.3 (inaccurate observation reduction):
  `Papers.«arxiv-2512.20826».inexact_optimal_supAffine`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_20826

open Set
open scoped BigOperators Pointwise

section LinearSupLinear

variable {F ι : Type*} [AddCommGroup F] [Module ℝ F] {m : ℕ}

private lemma convexOn_of_isSupLinear {K : Set F} (hK : Convex ℝ K) {γ : F → ℝ}
    {γᵢ : ι → F →ₗ[ℝ] ℝ} (hγ : IsSupLinear γ γᵢ)
    (hbdd_i : ∀ f ∈ K, BddAbove (Set.range fun i ↦ γᵢ i f)) :
    ConvexOn ℝ K γ := by
  rw [isSupLinear_iff] at hγ
  refine ⟨hK, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · have hzero : ∀ f : F, γ f = 0 := fun f ↦ by
      rw [hγ f]
      exact @Real.iSup_of_isEmpty ι hEmpty _
    simp [hzero]
  · rw [hγ (a • x + b • y)]
    refine ciSup_le fun i ↦ ?_
    have hix : γᵢ i x ≤ γ x := by
      rw [hγ x]
      exact le_ciSup (hbdd_i x hx) i
    have hiy : γᵢ i y ≤ γ y := by
      rw [hγ y]
      exact le_ciSup (hbdd_i y hy) i
    have hlin : γᵢ i (a • x + b • y) = a * γᵢ i x + b * γᵢ i y := by
      simp [smul_eq_mul]
    rw [hlin, smul_eq_mul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hix ha) (mul_le_mul_of_nonneg_left hiy hb)

/-- Separation inequality (Eq. (1)) for a sup-linear functional `γ(f) = sup_i γ_i(f)` on a
nonempty convex set `K` in an arbitrary real vector space: for each index `iStar`, there exists
`c ∈ ℝ^m` separating `(γ_{iStar} - ∑ k, c_k λ_k)(f')` from `(γ - ∑ k, c_k λ_k)(f'')` by at most
`2 * intrinsicError K Λ γ` over all `f', f'' ∈ K`. -/
theorem exists_key_bound_of_supLinear {K : Set F} (hK : Convex ℝ K) (hK_ne : K.Nonempty)
    {Λ : F →ₗ[ℝ] (Fin m → ℝ)} {γ : F → ℝ} {γᵢ : ι → F →ₗ[ℝ] ℝ} (hγ : IsSupLinear γ γᵢ)
    (hbdd_i : ∀ f ∈ K, BddAbove (Set.range fun i ↦ γᵢ i f))
    (hbdd_eb : BddAbove ((fun p : F × F ↦ dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ))
    (iStar : ι) :
    ∃ c : Fin m → ℝ, ∀ f' ∈ K, ∀ f'' ∈ K,
      (γᵢ iStar f' - ∑ k : Fin m, c k * Λ f' k) -
        (γ f'' - ∑ k : Fin m, c k * Λ f'' k) ≤ 2 * intrinsicError K Λ γ := by
  have hg₁ : ConcaveOn ℝ K (γᵢ iStar) := (γᵢ iStar).concaveOn hK
  have hg₂ : ConvexOn ℝ K γ := convexOn_of_isSupLinear hK hγ hbdd_i
  rw [isSupLinear_iff] at hγ
  have hM : ∀ f' ∈ K, ∀ f'' ∈ K, Λ f' = Λ f'' →
      γᵢ iStar f' - γ f'' ≤ 2 * intrinsicError K Λ γ := by
    intro f' hf' f'' hf'' hΛ
    have hle_γ : γᵢ iStar f' ≤ γ f' := by
      rw [hγ f']
      exact le_ciSup (hbdd_i f' hf') iStar
    have hbdd_sub : BddAbove ((fun p : F × F ↦ (γ p.1 - γ p.2) / 2) '' sameObsPairs K Λ) :=
      bddAbove_intrinsicError_iff_sub.mp hbdd_eb
    have hmem : (f', f'') ∈ sameObsPairs K Λ := mem_sameObsPairs_iff.mpr ⟨hf', hf'', hΛ⟩
    have hle_eb : (γ f' - γ f'') / 2 ≤ intrinsicError K Λ γ := by
      rw [intrinsicError_eq_sSup_sub _ _ _ hbdd_eb]
      exact le_csSup hbdd_sub ⟨(f', f''), hmem, rfl⟩
    linarith
  obtain ⟨c, hc⟩ := exists_linear_sep_of_concave_convex hK hK_ne Λ hg₁ hg₂ hM
  refine ⟨c, fun f' hf' f'' hf'' ↦ ?_⟩
  have hsep := hc f' hf' f'' hf''
  have hsum : ∑ k : Fin m, c k * (Λ f' k - Λ f'' k) =
      ∑ k : Fin m, c k * Λ f' k - ∑ k : Fin m, c k * Λ f'' k := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- General linear-algebraic optimality theorem for sup-linear functionals: if `K` is convex and
nonempty, `γ(f) = sup_i γ_i(f)` is pointwise bounded above on `K`, and the intrinsic error on
`sameObsPairs K Λ` is bounded above, then there exists a sup-affine estimator `supAffineFun c₀ c`
that is bounded above at every `Λ f` (`f ∈ K`) and achieves `worstCaseError ≤ intrinsicError`. -/
theorem optimal_supAffine_of_supLinear_linear {K : Set F} (hK : Convex ℝ K)
    (hK_ne : K.Nonempty) {Λ : F →ₗ[ℝ] (Fin m → ℝ)} {γ : F → ℝ} {γᵢ : ι → F →ₗ[ℝ] ℝ}
    (hγ : IsSupLinear γ γᵢ) (hbdd_i : ∀ f ∈ K, BddAbove (Set.range fun i ↦ γᵢ i f))
    (hbdd_eb : BddAbove ((fun p : F × F ↦ dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ)) :
    ∃ (c₀ : ι → ℝ) (c : ι → Fin m → ℝ),
      (∀ f ∈ K, BddAbove (Set.range fun i ↦ c₀ i + ∑ k : Fin m, c i k * Λ f k)) ∧
      BddAbove ((fun f ↦ dist (γ f) (supAffineFun c₀ c (Λ f))) '' K) ∧
      worstCaseError K Λ γ (supAffineFun c₀ c) ≤ intrinsicError K Λ γ := by
  have hγ' := isSupLinear_iff.mp hγ
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · let c₀ : ι → ℝ := fun i ↦ (IsEmpty.false i).elim
    let c : ι → Fin m → ℝ := fun i ↦ (IsEmpty.false i).elim
    have hγ0 : ∀ f : F, γ f = 0 := fun f ↦ by
      rw [hγ' f]
      exact @Real.iSup_of_isEmpty ι hEmpty _
    have hδ0 : ∀ y : Fin m → ℝ, supAffineFun c₀ c y = 0 := fun y ↦ by
      rw [supAffineFun_def]
      exact @Real.iSup_of_isEmpty ι hEmpty _
    refine ⟨c₀, c, fun f _ ↦ by simp, ?_⟩
    exact (bddAbove_and_worstCaseError_le_iff hK_ne).mpr fun f _ ↦ by
      simpa [hγ0 f, hδ0] using intrinsicError_nonneg K Λ γ
  · choose c hc using fun iStar : ι ↦
      exists_key_bound_of_supLinear hK hK_ne hγ hbdd_i hbdd_eb iStar
    let e_flat : ℝ := intrinsicError K Λ γ
    let c₀ : ι → ℝ :=
      fun i ↦ sInf ((fun f ↦ γ f - ∑ k : Fin m, c i k * Λ f k + e_flat) '' K)
    have hS_bdd : ∀ i : ι,
        BddBelow ((fun f ↦ γ f - ∑ k : Fin m, c i k * Λ f k + e_flat) '' K) := by
      intro i
      obtain ⟨f₀, hf₀⟩ := hK_ne
      refine ⟨γᵢ i f₀ - ∑ k : Fin m, c i k * Λ f₀ k - e_flat, ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      have hkey := hc i f₀ hf₀ f hf
      dsimp only [e_flat] at hkey ⊢
      linarith
    have hbdd_sup : ∀ f ∈ K, BddAbove (Set.range fun i ↦ c₀ i + ∑ k : Fin m, c i k * Λ f k) := by
      intro f hf
      refine ⟨γ f + e_flat, ?_⟩
      rintro _ ⟨i, rfl⟩
      have hle : c₀ i ≤ γ f - ∑ k : Fin m, c i k * Λ f k + e_flat :=
        csInf_le (hS_bdd i) ⟨f, hf, rfl⟩
      linarith
    have hkey1 : ∀ f ∈ K, supAffineFun c₀ c (Λ f) - γ f ≤ e_flat := by
      intro f hf
      have hle_i : ∀ i : ι, c₀ i + ∑ k : Fin m, c i k * Λ f k ≤ γ f + e_flat := by
        intro i
        have hcs : c₀ i ≤ γ f - ∑ k : Fin m, c i k * Λ f k + e_flat :=
          csInf_le (hS_bdd i) ⟨f, hf, rfl⟩
        linarith
      have hsup : supAffineFun c₀ c (Λ f) ≤ γ f + e_flat := supAffineFun_le hle_i
      linarith
    have hkey2 : ∀ f ∈ K, γ f - supAffineFun c₀ c (Λ f) ≤ e_flat := by
      intro f hf
      have hcomp : ∀ iStar : ι, γᵢ iStar f ≤ e_flat + supAffineFun c₀ c (Λ f) := by
        intro iStar
        have hle_c0 : γᵢ iStar f - ∑ k : Fin m, c iStar k * Λ f k - e_flat ≤ c₀ iStar := by
          refine le_csInf (hK_ne.image _) ?_
          rintro _ ⟨f'', hf'', rfl⟩
          have hkey := hc iStar f hf f'' hf''
          dsimp only [e_flat] at hkey ⊢
          linarith
        have hle_sup := le_supAffineFun (hbdd_sup f hf) iStar
        linarith
      have hγ_le : γ f ≤ e_flat + supAffineFun c₀ c (Λ f) := by
        rw [hγ' f]
        exact ciSup_le hcomp
      linarith
    refine ⟨c₀, c, hbdd_sup, ?_⟩
    refine (bddAbove_and_worstCaseError_le_iff hK_ne).mpr fun f hf ↦ ?_
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hkey1 f hf], hkey2 f hf⟩

/-- Sukharev's affine optimal-recovery theorem in an arbitrary real vector space: for a convex
nonempty model set `K` and a single linear functional `γ : F →ₗ[ℝ] ℝ` with bounded-above intrinsic
error on `sameObsPairs K Λ`, there exists an affine estimator `y ↦ c₀ + ∑ k, c k * y k` whose
worst-case error on `K` is bounded above by `intrinsicError K Λ γ`. -/
theorem optimal_affine_of_linear_linear {K : Set F} (hK : Convex ℝ K) (hK_ne : K.Nonempty)
    {Λ : F →ₗ[ℝ] (Fin m → ℝ)} {γ : F →ₗ[ℝ] ℝ}
    (hbdd_eb : BddAbove ((fun p : F × F ↦ dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ)) :
    ∃ (c₀ : ℝ) (c : Fin m → ℝ),
      BddAbove ((fun f ↦ dist (γ f) (c₀ + ∑ k : Fin m, c k * Λ f k)) '' K) ∧
      worstCaseError K Λ γ (fun y ↦ c₀ + ∑ k : Fin m, c k * y k) ≤ intrinsicError K Λ γ := by
  obtain ⟨d₀, d, _, hbdd_err, hle⟩ :=
    optimal_supAffine_of_supLinear_linear (ι := Unit) hK hK_ne (γᵢ := fun _ ↦ γ)
      (isSupLinear_iff.mpr fun _ ↦ ciSup_const.symm)
      (fun f _ ↦ ⟨γ f, by rintro _ ⟨_, rfl⟩; rfl⟩)
      hbdd_eb
  have hfun : supAffineFun d₀ d = fun y ↦ d₀ () + ∑ k : Fin m, d () k * y k := by
    ext y
    rw [supAffineFun_def, ciSup_unique]
  refine ⟨d₀ (), d (), ?_, ?_⟩
  · simpa only [hfun] using hbdd_err
  · simpa only [hfun] using hle

/-- Smolyak's linear optimal-recovery theorem in an arbitrary real vector space: for a convex
nonempty model set `K` symmetric about the origin (`∀ f ∈ K, -f ∈ K`) and a single linear
functional `γ : F →ₗ[ℝ] ℝ` with bounded-above intrinsic error on `sameObsPairs K Λ`, there
exists a linear estimator `y ↦ ∑ k, c k * y k` whose worst-case error on `K` is bounded above by
`intrinsicError K Λ γ`. -/
theorem optimal_linear_of_linear_symmetric_linear {K : Set F} (hK : Convex ℝ K)
    (hK_ne : K.Nonempty) (hK_symm : ∀ f ∈ K, -f ∈ K) {Λ : F →ₗ[ℝ] (Fin m → ℝ)}
    {γ : F →ₗ[ℝ] ℝ}
    (hbdd_eb : BddAbove ((fun p : F × F ↦ dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ)) :
    ∃ c : Fin m → ℝ,
      BddAbove ((fun f ↦ dist (γ f) (∑ k : Fin m, c k * Λ f k)) '' K) ∧
      worstCaseError K Λ γ (fun y ↦ ∑ k : Fin m, c k * y k) ≤ intrinsicError K Λ γ := by
  obtain ⟨c₀, c, hbdd_aff, hle_aff⟩ := optimal_affine_of_linear_linear hK hK_ne hbdd_eb
  have hpt : ∀ f ∈ K, dist (γ f) (c₀ + ∑ k : Fin m, c k * Λ f k) ≤ intrinsicError K Λ γ :=
    (bddAbove_and_worstCaseError_le_iff (Λ := Λ) hK_ne).mp ⟨hbdd_aff, hle_aff⟩
  refine ⟨c, (bddAbove_and_worstCaseError_le_iff (Λ := Λ) (Γ := γ)
    (Δ := fun y ↦ ∑ k : Fin m, c k * y k) hK_ne).mpr fun f hf ↦ ?_⟩
  have hpos := abs_le.mp (by simpa only [Real.dist_eq] using hpt f hf)
  have hneg := abs_le.mp (by simpa only [Real.dist_eq] using hpt (-f) (hK_symm f hf))
  have hlin : ∑ k : Fin m, c k * Λ (-f) k = -∑ k : Fin m, c k * Λ f k := by
    simp only [map_neg, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  rw [map_neg, hlin] at hneg
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

end LinearSupLinear

section NormedAndCorollaries

/-- Normed-space optimality theorem (Theorem 1): if `K` is a convex subset of a
seminormed space containing `0` and `γ(f) = sup_i γ_i(f)` is a pointwise bounded-above supremum of
continuous linear functionals with bounded-above intrinsic error on `K`, then there exists an
optimal sup-affine estimator for `(K, Λ, γ)`. -/
theorem optimal_supAffine_of_supLinear {F ι : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] {m : ℕ} {K : Set F} (hK : Convex ℝ K) (hK0 : (0 : F) ∈ K)
    {Λ : F →ₗ[ℝ] (Fin m → ℝ)} {γ : F → ℝ} {γᵢ : ι → StrongDual ℝ F}
    (hγ : IsSupLinear γ (fun i ↦ (γᵢ i : F →ₗ[ℝ] ℝ)))
    (hbdd_i : ∀ f ∈ K, BddAbove (Set.range fun i ↦ γᵢ i f))
    (hbdd_eb : BddAbove ((fun p : F × F ↦ dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ)) :
    ∃ (c₀ : ι → ℝ) (c : ι → Fin m → ℝ),
      (∀ f ∈ K, BddAbove (Set.range fun i ↦ c₀ i + ∑ k : Fin m, c i k * Λ f k)) ∧
      BddAbove ((fun f ↦ dist (γ f) (supAffineFun c₀ c (Λ f))) '' K) ∧
      worstCaseError K Λ γ (supAffineFun c₀ c) ≤ intrinsicError K Λ γ :=
  optimal_supAffine_of_supLinear_linear hK ⟨0, hK0⟩ hγ hbdd_i hbdd_eb

/-- Sukharev's affine optimal-recovery theorem in a seminormed space: for a convex model `K`
containing `0` and a single continuous linear functional `γ : StrongDual ℝ F` with bounded-above
intrinsic error on `sameObsPairs K Λ`, there exists an affine estimator `y ↦ c₀ + ∑ k, c k * y k`
whose worst-case error on `K` is bounded above by `intrinsicError K Λ γ`. -/
theorem optimal_affine_of_linear {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {K : Set F} (hK : Convex ℝ K) (hK0 : (0 : F) ∈ K)
    {Λ : F →ₗ[ℝ] (Fin m → ℝ)} {γ : StrongDual ℝ F}
    (hbdd_eb : BddAbove ((fun p : F × F ↦ dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ)) :
    ∃ (c₀ : ℝ) (c : Fin m → ℝ),
      BddAbove ((fun f ↦ dist (γ f) (c₀ + ∑ k : Fin m, c k * Λ f k)) '' K) ∧
      worstCaseError K Λ γ (fun y ↦ c₀ + ∑ k : Fin m, c k * y k) ≤ intrinsicError K Λ γ :=
  optimal_affine_of_linear_linear hK ⟨0, hK0⟩ (γ := (γ : F →ₗ[ℝ] ℝ)) hbdd_eb

/-- Smolyak's linear optimal-recovery theorem in a seminormed space: for a convex model `K`
containing `0` that is symmetric about the origin (`∀ f ∈ K, -f ∈ K`) and a single continuous
linear functional `γ : StrongDual ℝ F` with bounded-above intrinsic error on `sameObsPairs K Λ`,
there exists a linear estimator `y ↦ ∑ k, c k * y k` whose worst-case error on `K` is bounded
above by `intrinsicError K Λ γ`. -/
theorem optimal_linear_of_linear_symmetric {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] {m : ℕ} {K : Set F} (hK : Convex ℝ K) (hK0 : (0 : F) ∈ K)
    (hK_symm : ∀ f ∈ K, -f ∈ K) {Λ : F →ₗ[ℝ] (Fin m → ℝ)} {γ : StrongDual ℝ F}
    (hbdd_eb : BddAbove ((fun p : F × F ↦ dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ)) :
    ∃ c : Fin m → ℝ,
      BddAbove ((fun f ↦ dist (γ f) (∑ k : Fin m, c k * Λ f k)) '' K) ∧
      worstCaseError K Λ γ (fun y ↦ ∑ k : Fin m, c k * y k) ≤ intrinsicError K Λ γ :=
  optimal_linear_of_linear_symmetric_linear hK ⟨0, hK0⟩ hK_symm (γ := (γ : F →ₗ[ℝ] ℝ)) hbdd_eb

/-- Every sup-affine functional `supAffineFun c₀ c` is convex on any convex set `S ⊆ ℝ^m` on which
the pointwise range of affine values is bounded above. -/
theorem convexOn_supAffineFun {m : ℕ} {ι : Type*} {S : Set (Fin m → ℝ)} (hS : Convex ℝ S)
    {c₀ : ι → ℝ} {c : ι → Fin m → ℝ}
    (hbdd : ∀ y ∈ S, BddAbove (Set.range fun i ↦ c₀ i + ∑ k : Fin m, c i k * y k)) :
    ConvexOn ℝ S (supAffineFun c₀ c) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · have hzero : ∀ z : Fin m → ℝ, supAffineFun c₀ c z = 0 := fun z ↦ by
      rw [supAffineFun_def]
      exact @Real.iSup_of_isEmpty ι hEmpty _
    simp [hzero]
  · rw [supAffineFun_def]
    refine ciSup_le fun i ↦ ?_
    have hx_le := le_supAffineFun (hbdd x hx) i
    have hy_le := le_supAffineFun (hbdd y hy) i
    have hsplit : c₀ i + ∑ k : Fin m, c i k * (a • x + b • y) k =
        a * (c₀ i + ∑ k : Fin m, c i k * x k) +
          b * (c₀ i + ∑ k : Fin m, c i k * y k) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      have hc0 : a * c₀ i + b * c₀ i = c₀ i := by rw [← add_mul, hab, one_mul]
      have hxsum : ∑ k : Fin m, c i k * (a * x k) = a * ∑ k : Fin m, c i k * x k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hysum : ∑ k : Fin m, c i k * (b * y k) = b * ∑ k : Fin m, c i k * y k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    rw [hsplit, smul_eq_mul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx_le ha) (mul_le_mul_of_nonneg_left hy_le hb)

private lemma dual_apply_le_norm {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {η : StrongDual ℝ F} (hη : ‖η‖ ≤ 1) (f : F) : η f ≤ ‖f‖ :=
  calc η f ≤ ‖η f‖ := Real.le_norm_self (η f)
    _ ≤ ‖η‖ * ‖f‖ := η.le_opNorm f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hη (norm_nonneg f)
    _ = ‖f‖ := one_mul _

/-- Representation of the seminorm on a real seminormed space as the supremum of evaluations over
the closed dual unit ball `{η : StrongDual ℝ F // ‖η‖ ≤ 1}`. -/
theorem norm_eq_iSup_unitBallDual {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (f : F) :
    ‖f‖ = ⨆ η : {η : StrongDual ℝ F // ‖η‖ ≤ 1}, η.1 f := by
  have hbdd : BddAbove (Set.range fun η : {η : StrongDual ℝ F // ‖η‖ ≤ 1} ↦ η.1 f) :=
    ⟨‖f‖, fun _ ⟨η, h⟩ ↦ h ▸ dual_apply_le_norm η.2 f⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨g, hg_norm, hg_eq⟩ := exists_dual_vector'' ℝ f
    have hg_val : g f = ‖f‖ := by simpa using hg_eq
    rw [← hg_val]
    exact le_ciSup hbdd ⟨g, hg_norm⟩
  · have hne : Nonempty {η : StrongDual ℝ F // ‖η‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
    exact ciSup_le fun η ↦ dual_apply_le_norm η.2 f

/-- Representation of the norm on a nontrivial real normed space as the supremum of evaluations
over the dual unit sphere `{η : StrongDual ℝ F // ‖η‖ = 1}`. -/
theorem norm_eq_iSup_unitSphereDual {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Nontrivial F] (f : F) :
    ‖f‖ = ⨆ η : {η : StrongDual ℝ F // ‖η‖ = 1}, η.1 f := by
  have hbdd : BddAbove (Set.range fun η : {η : StrongDual ℝ F // ‖η‖ = 1} ↦ η.1 f) :=
    ⟨‖f‖, fun _ ⟨η, h⟩ ↦ h ▸ dual_apply_le_norm η.2.le f⟩
  obtain ⟨g, hg_norm, hg_eq⟩ := exists_dual_vector' ℝ f
  have hne : Nonempty {η : StrongDual ℝ F // ‖η‖ = 1} := ⟨⟨g, hg_norm⟩⟩
  refine le_antisymm ?_ ?_
  · have hg_val : g f = ‖f‖ := by simpa using hg_eq
    rw [← hg_val]
    exact le_ciSup hbdd ⟨g, hg_norm⟩
  · exact ciSup_le fun η ↦ dual_apply_le_norm η.2.le f

/-- Optimality of a sup-affine estimator for the seminorm `norm` on a convex model `K` containing
`0` in an arbitrary real seminormed space, indexed by the dual unit ball. -/
theorem optimal_supAffine_for_norm {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {K : Set F} (hK : Convex ℝ K) (hK0 : (0 : F) ∈ K)
    {Λ : F →ₗ[ℝ] (Fin m → ℝ)}
    (hbdd_eb : BddAbove ((fun p : F × F ↦ dist ‖p.1‖ ‖p.2‖ / 2) '' sameObsPairs K Λ)) :
    ∃ (c₀ : {η : StrongDual ℝ F // ‖η‖ ≤ 1} → ℝ)
      (c : {η : StrongDual ℝ F // ‖η‖ ≤ 1} → Fin m → ℝ),
      (∀ f ∈ K, BddAbove (Set.range fun η ↦ c₀ η + ∑ k : Fin m, c η k * Λ f k)) ∧
      BddAbove ((fun f ↦ dist ‖f‖ (supAffineFun c₀ c (Λ f))) '' K) ∧
      worstCaseError K Λ norm (supAffineFun c₀ c) ≤ intrinsicError K Λ norm := by
  have hγ : IsSupLinear (norm : F → ℝ)
      (fun η : {η : StrongDual ℝ F // ‖η‖ ≤ 1} ↦ (η.1 : F →ₗ[ℝ] ℝ)) :=
    isSupLinear_iff.mpr fun f ↦ norm_eq_iSup_unitBallDual f
  have hbdd_i : ∀ f ∈ K,
      BddAbove (Set.range fun η : {η : StrongDual ℝ F // ‖η‖ ≤ 1} ↦ η.1 f) :=
    fun f _ ↦ ⟨‖f‖, fun _ ⟨η, h⟩ ↦ h ▸ dual_apply_le_norm η.2 f⟩
  exact optimal_supAffine_of_supLinear hK hK0 hγ hbdd_i hbdd_eb

/-- Optimality of a sup-affine estimator for the norm `norm` on a convex model `K` containing `0`
in a nontrivial real normed space, indexed by the dual unit sphere. -/
theorem optimal_supAffine_for_norm_unitSphere {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Nontrivial F] {m : ℕ} {K : Set F} (hK : Convex ℝ K)
    (hK0 : (0 : F) ∈ K) {Λ : F →ₗ[ℝ] (Fin m → ℝ)}
    (hbdd_eb : BddAbove ((fun p : F × F ↦ dist ‖p.1‖ ‖p.2‖ / 2) '' sameObsPairs K Λ)) :
    ∃ (c₀ : {η : StrongDual ℝ F // ‖η‖ = 1} → ℝ)
      (c : {η : StrongDual ℝ F // ‖η‖ = 1} → Fin m → ℝ),
      (∀ f ∈ K, BddAbove (Set.range fun η ↦ c₀ η + ∑ k : Fin m, c η k * Λ f k)) ∧
      BddAbove ((fun f ↦ dist ‖f‖ (supAffineFun c₀ c (Λ f))) '' K) ∧
      worstCaseError K Λ norm (supAffineFun c₀ c) ≤ intrinsicError K Λ norm := by
  have hγ : IsSupLinear (norm : F → ℝ)
      (fun η : {η : StrongDual ℝ F // ‖η‖ = 1} ↦ (η.1 : F →ₗ[ℝ] ℝ)) :=
    isSupLinear_iff.mpr fun f ↦ norm_eq_iSup_unitSphereDual f
  have hbdd_i : ∀ f ∈ K,
      BddAbove (Set.range fun η : {η : StrongDual ℝ F // ‖η‖ = 1} ↦ η.1 f) :=
    fun f _ ↦ ⟨‖f‖, fun _ ⟨η, h⟩ ↦ h ▸ dual_apply_le_norm η.2.le f⟩
  exact optimal_supAffine_of_supLinear hK hK0 hγ hbdd_i hbdd_eb

/-- Inf-linear optimality corollary: if `K` is convex containing `0` and `γ(f) = inf_i γ_i(f)` is a
pointwise bounded-below infimum of continuous linear functionals with bounded-above intrinsic error
on `K`, then there exists an optimal inf-affine estimator for `(K, Λ, γ)`. -/
theorem optimal_infAffine_of_infLinear {F ι : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] {m : ℕ} {K : Set F} (hK : Convex ℝ K) (hK0 : (0 : F) ∈ K)
    {Λ : F →ₗ[ℝ] (Fin m → ℝ)} {γ : F → ℝ} {γᵢ : ι → StrongDual ℝ F}
    (hγ : IsInfLinear γ (fun i ↦ (γᵢ i : F →ₗ[ℝ] ℝ)))
    (hbdd_i : ∀ f ∈ K, BddBelow (Set.range fun i ↦ γᵢ i f))
    (hbdd_eb : BddAbove ((fun p : F × F ↦ dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ)) :
    ∃ (c₀ : ι → ℝ) (c : ι → Fin m → ℝ),
      (∀ f ∈ K, BddBelow (Set.range fun i ↦ c₀ i + ∑ k : Fin m, c i k * Λ f k)) ∧
      BddAbove ((fun f ↦ dist (γ f) (infAffineFun c₀ c (Λ f))) '' K) ∧
      worstCaseError K Λ γ (infAffineFun c₀ c) ≤ intrinsicError K Λ γ := by
  rw [isInfLinear_iff] at hγ
  have hneg_sup : IsSupLinear (-γ) (fun i ↦ ((-γᵢ i : StrongDual ℝ F) : F →ₗ[ℝ] ℝ)) := by
    rw [isSupLinear_iff]
    intro f
    rw [Pi.neg_apply, hγ f, iInf, iSup, Real.sInf_def, neg_neg]
    congr 1
    ext r
    simp only [Set.mem_neg, Set.mem_range, ContinuousLinearMap.coe_coe, neg_apply]
    constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩ <;> linarith
  have hbdd_neg_i : ∀ f ∈ K, BddAbove (Set.range fun i ↦ (-γᵢ i) f) := by
    intro f hf
    obtain ⟨lb, hlb⟩ := hbdd_i f hf
    refine ⟨-lb, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hle : lb ≤ γᵢ i f := hlb ⟨i, rfl⟩
    simp only [neg_apply]
    linarith
  have hbdd_neg_eb : BddAbove ((fun p : F × F ↦ dist ((-γ) p.1) ((-γ) p.2) / 2) ''
      sameObsPairs K Λ) := by
    simpa only [Pi.neg_apply, dist_neg_neg] using hbdd_eb
  obtain ⟨d₀, d, hd_bdd, hd_err_bdd, hd_le⟩ :=
    optimal_supAffine_of_supLinear hK hK0 hneg_sup hbdd_neg_i hbdd_neg_eb
  have hset : (fun f ↦ dist (γ f) (infAffineFun (-d₀) (-d) (Λ f))) '' K =
      (fun f ↦ dist ((-γ) f) (supAffineFun d₀ d (Λ f))) '' K := by
    ext r
    simp only [Set.mem_image, ← neg_supAffineFun, Pi.neg_apply]
    constructor <;> rintro ⟨f, hf, hEq⟩ <;> refine ⟨f, hf, ?_⟩
    · rwa [← dist_neg_neg (γ f) (-supAffineFun d₀ d (Λ f)), neg_neg] at hEq
    · rwa [← dist_neg_neg (γ f) (-supAffineFun d₀ d (Λ f)), neg_neg]
  have hwc : worstCaseError K Λ γ (infAffineFun (-d₀) (-d)) =
      worstCaseError K Λ (-γ) (supAffineFun d₀ d) := by
    rw [worstCaseError_def, worstCaseError_def, hset]
  have heb : intrinsicError K Λ (-γ) = intrinsicError K Λ γ := by
    rw [intrinsicError_def, intrinsicError_def]
    simp only [Pi.neg_apply, dist_neg_neg]
  refine ⟨-d₀, -d, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨ub, hub⟩ := hd_bdd f hf
    refine ⟨-ub, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hle : d₀ i + ∑ k : Fin m, d i k * Λ f k ≤ ub := hub ⟨i, rfl⟩
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    linarith
  · rw [hset]
    exact hd_err_bdd
  · rw [hwc, ← heb]
    exact hd_le

/-- Section 2.3 inaccurate-observation optimality corollary: for a convex model `K` containing `0`,
a convex observation-error set `E ⊆ ℝ^m` containing `0`, and a sup-linear functional `γ` with
pointwise bounded-above components on `K` and bounded-above inaccurate-observation intrinsic error
on `K × E`, there exists an optimal sup-affine estimator for
`(K ×ˢ E, inexactObs Λ, fun p ↦ γ p.1)`. -/
theorem inexact_optimal_supAffine {F ι : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {K : Set F} (hK : Convex ℝ K) (hK0 : (0 : F) ∈ K)
    {E : Set (Fin m → ℝ)} (hE : Convex ℝ E) (hE0 : (0 : Fin m → ℝ) ∈ E)
    {Λ : F →ₗ[ℝ] (Fin m → ℝ)} {γ : F → ℝ} {γᵢ : ι → StrongDual ℝ F}
    (hγ : IsSupLinear γ (fun i ↦ (γᵢ i : F →ₗ[ℝ] ℝ)))
    (hbdd_i : ∀ f ∈ K, BddAbove (Set.range fun i ↦ γᵢ i f))
    (hbdd_eb : BddAbove ((fun q : (F × (Fin m → ℝ)) × (F × (Fin m → ℝ)) ↦
      dist (γ q.1.1) (γ q.2.1) / 2) '' sameObsPairs (K ×ˢ E) (inexactObs Λ))) :
    ∃ (c₀ : ι → ℝ) (c : ι → Fin m → ℝ),
      (∀ p ∈ K ×ˢ E,
        BddAbove (Set.range fun i ↦ c₀ i + ∑ k : Fin m, c i k * inexactObs Λ p k)) ∧
      BddAbove ((fun p : F × (Fin m → ℝ) ↦
        dist (γ p.1) (supAffineFun c₀ c (inexactObs Λ p))) '' (K ×ˢ E)) ∧
      worstCaseError (K ×ˢ E) (inexactObs Λ) (fun p ↦ γ p.1) (supAffineFun c₀ c) ≤
        intrinsicError (K ×ˢ E) (inexactObs Λ) (fun p ↦ γ p.1) := by
  rw [isSupLinear_iff] at hγ
  let γProd : ι → StrongDual ℝ (F × (Fin m → ℝ)) :=
    fun i ↦ (γᵢ i).comp (ContinuousLinearMap.fst ℝ F (Fin m → ℝ))
  have hγ_prod : IsSupLinear (fun p : F × (Fin m → ℝ) ↦ γ p.1)
      (fun i ↦ (γProd i : (F × (Fin m → ℝ)) →ₗ[ℝ] ℝ)) :=
    isSupLinear_iff.mpr fun p ↦ hγ p.1
  have hbdd_prod_i : ∀ p ∈ K ×ˢ E, BddAbove (Set.range fun i ↦ γProd i p) :=
    fun p hp ↦ hbdd_i p.1 hp.1
  exact optimal_supAffine_of_supLinear (hK.prod hE) ⟨hK0, hE0⟩ hγ_prod hbdd_prod_i hbdd_eb

end NormedAndCorollaries

section NonVacuityWitness

/-- Explicit unconditional non-degenerate joint-hypothesis witness on `EuclideanSpace ℝ (Fin 2)`
instantiating both `optimal_supAffine_of_supLinear` (with a convex non-symmetric set `K₁`
containing `0`, `m = 1`, `I = Fin 2`, and `0 < intrinsicError K₁ Λ₁ γ₁`) and
`optimal_linear_of_linear_symmetric` (with `K₂ = Metric.closedBall 0 1`, `m = 1`, and
`0 < intrinsicError K₂ Λ₂ γ₂`). -/
theorem supLinear_nonvacuity_witness :
    (∃ (K₁ : Set (EuclideanSpace ℝ (Fin 2)))
      (Λ₁ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (Fin 1 → ℝ))
      (γ₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (γᵢ : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (c₀ : Fin 2 → ℝ) (c₁ : Fin 2 → Fin 1 → ℝ),
      Convex ℝ K₁ ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ K₁ ∧ (∃ f ∈ K₁, -f ∉ K₁) ∧
        IsSupLinear γ₁ (fun i ↦ (γᵢ i : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)) ∧
        0 < intrinsicError K₁ Λ₁ γ₁ ∧
        (∀ f ∈ K₁, BddAbove (Set.range fun i ↦ c₀ i + ∑ k : Fin 1, c₁ i k * Λ₁ f k)) ∧
        BddAbove ((fun f ↦ dist (γ₁ f) (supAffineFun c₀ c₁ (Λ₁ f))) '' K₁) ∧
        worstCaseError K₁ Λ₁ γ₁ (supAffineFun c₀ c₁) ≤ intrinsicError K₁ Λ₁ γ₁) ∧
    (let K₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
      ∃ (Λ₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (Fin 1 → ℝ))
        (γ₂ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) (c₂ : Fin 1 → ℝ),
        Convex ℝ K₂ ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ K₂ ∧ (∀ f ∈ K₂, -f ∈ K₂) ∧
          0 < intrinsicError K₂ Λ₂ γ₂ ∧
          BddAbove ((fun f ↦ dist (γ₂ f) (∑ k : Fin 1, c₂ k * Λ₂ f k)) '' K₂) ∧
          worstCaseError K₂ Λ₂ γ₂ (fun y ↦ ∑ k : Fin 1, c₂ k * y k) ≤
            intrinsicError K₂ Λ₂ γ₂) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let Λ : E →ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun f _ ↦ f 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let K₁ : Set E := {f : E | 0 ≤ f 0 ∧ f 0 ≤ 1 ∧ -1 ≤ f 1 ∧ f 1 ≤ 1}
  have hK₁ : Convex ℝ K₁ := by
    rintro x ⟨hx0, hx1, hy0, hy1⟩ y ⟨hx0', hx1', hy0', hy1'⟩ a b ha hb hab
    exact ⟨by change 0 ≤ a * x 0 + b * y 0; nlinarith, by change a * x 0 + b * y 0 ≤ 1; nlinarith,
      by change -1 ≤ a * x 1 + b * y 1; nlinarith, by change a * x 1 + b * y 1 ≤ 1; nlinarith⟩
  have hK₁_0 : (0 : E) ∈ K₁ := by simp [K₁]
  have hK₁_nsymm : ∃ f ∈ K₁, -f ∉ K₁ := by
    refine ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by simp [K₁], fun h ↦ ?_⟩
    have h0 : (0 : ℝ) ≤ -(WithLp.toLp 2 ![(1 : ℝ), 0]) 0 := h.1
    simp at h0; norm_num at h0
  let γᵢ : Fin 2 → StrongDual ℝ E := fun i ↦
    if i = 0 then EuclideanSpace.proj (𝕜 := ℝ) 0 + EuclideanSpace.proj (𝕜 := ℝ) 1
    else EuclideanSpace.proj (𝕜 := ℝ) 0 - EuclideanSpace.proj (𝕜 := ℝ) 1
  let γ₁ : E → ℝ := fun f ↦ f 0 + |f 1|
  have hγ₁ : IsSupLinear γ₁ (fun i ↦ (γᵢ i : E →ₗ[ℝ] ℝ)) := by
    rw [isSupLinear_iff]; intro f
    have hbdd_f : BddAbove (Set.range fun i : Fin 2 ↦ (γᵢ i : E →ₗ[ℝ] ℝ) f) :=
      Finite.bddAbove_range _
    have hsup : (⨆ i : Fin 2, (γᵢ i : E →ₗ[ℝ] ℝ) f) =
        max ((γᵢ 0 : E →ₗ[ℝ] ℝ) f) ((γᵢ 1 : E →ₗ[ℝ] ℝ) f) := by
      refine le_antisymm (ciSup_le fun i ↦ ?_) (max_le (le_ciSup hbdd_f 0) (le_ciSup hbdd_f 1))
      fin_cases i <;> simp
    have h0 : (γᵢ 0 : E →ₗ[ℝ] ℝ) f = f 0 + f 1 := rfl
    have h1 : (γᵢ 1 : E →ₗ[ℝ] ℝ) f = f 0 - f 1 := rfl
    rw [hsup, h0, h1]; dsimp only [γ₁]
    rcases le_total 0 (f 1) with hf1 | hf1
    · rw [abs_of_nonneg hf1, max_eq_left (by linarith)]
    · rw [abs_of_nonpos hf1, max_eq_right (by linarith)]; ring
  have hbdd_i₁ : ∀ f ∈ K₁, BddAbove (Set.range fun i ↦ γᵢ i f) :=
    fun f _ ↦ Finite.bddAbove_range _
  have hbdd_eb₁ : BddAbove ((fun p : E × E ↦ dist (γ₁ p.1) (γ₁ p.2) / 2) ''
      sameObsPairs K₁ Λ) := by
    refine ⟨1 / 2, ?_⟩
    rintro _ ⟨⟨f', f''⟩, hp, rfl⟩
    obtain ⟨hf', hf'', hΛ⟩ := mem_sameObsPairs_iff.mp hp
    have hf0 : f' 0 = f'' 0 := congrArg (fun v : Fin 1 → ℝ ↦ v 0) hΛ
    have ha' := abs_le.mpr ⟨hf'.2.2.1, hf'.2.2.2⟩; have ha'' := abs_le.mpr ⟨hf''.2.2.1, hf''.2.2.2⟩
    dsimp only [γ₁]; rw [Real.dist_eq, hf0]
    refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (by norm_num) <;>
      linarith [abs_nonneg (f' 1), abs_nonneg (f'' 1)]
  have heb₁_pos : 0 < intrinsicError K₁ Λ γ₁ := by
    let fA : E := WithLp.toLp 2 ![0, 1]
    let fB : E := WithLp.toLp 2 ![0, 0]
    have hle := dist_div_two_le_intrinsicError hbdd_eb₁ (by simp [K₁, fA]) (by simp [K₁, fB])
      (by ext k; fin_cases k; rfl : Λ fA = Λ fB)
    have hdist : dist (γ₁ fA) (γ₁ fB) / 2 = 1 / 2 := by
      dsimp only [γ₁, fA, fB]; rw [Real.dist_eq]; simp
    linarith
  obtain ⟨c₀, c₁, hbdd_sup₁, hbdd_err₁, hle₁⟩ :=
    optimal_supAffine_of_supLinear hK₁ hK₁_0 hγ₁ hbdd_i₁ hbdd_eb₁
  refine ⟨⟨K₁, Λ, γ₁, γᵢ, c₀, c₁, hK₁, hK₁_0, hK₁_nsymm, hγ₁, heb₁_pos,
    hbdd_sup₁, hbdd_err₁, hle₁⟩, ?_⟩
  let K₂ : Set E := Metric.closedBall 0 1
  have hK₂ : Convex ℝ K₂ := convex_closedBall 0 1
  have hK₂_0 : (0 : E) ∈ K₂ := Metric.mem_closedBall_self zero_le_one
  have hK₂_symm : ∀ f ∈ K₂, -f ∈ K₂ := fun f hf ↦ by simpa [K₂] using hf
  let γ₂ : StrongDual ℝ E := EuclideanSpace.proj (𝕜 := ℝ) 1
  have hcoord₂ : ∀ f ∈ K₂, |f 1| ≤ 1 := fun f hf ↦
    (PiLp.norm_apply_le f 1).trans (mem_closedBall_zero_iff.mp hf)
  have hbdd_eb₂ : BddAbove ((fun p : E × E ↦ dist (γ₂ p.1) (γ₂ p.2) / 2) ''
      sameObsPairs K₂ Λ) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨f', f''⟩, hp, rfl⟩
    obtain ⟨hf', hf'', _⟩ := mem_sameObsPairs_iff.mp hp
    have h1 := abs_le.mp (hcoord₂ f' hf'); have h2 := abs_le.mp (hcoord₂ f'' hf'')
    change |(f' 1 : ℝ) - f'' 1| / 2 ≤ 1
    exact (div_le_one (by norm_num)).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
  have heb₂_pos : 0 < intrinsicError K₂ Λ γ₂ := by
    have hnorm_pair : ∀ a b : ℝ, ‖WithLp.toLp 2 ![a, b]‖ = √(a ^ 2 + b ^ 2) := fun a b ↦ by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    let fPos : E := WithLp.toLp 2 ![0, 1]
    let fNeg : E := WithLp.toLp 2 ![0, -1]
    have hfPos : fPos ∈ K₂ := mem_closedBall_zero_iff.mpr (by rw [hnorm_pair]; norm_num)
    have hfNeg : fNeg ∈ K₂ := mem_closedBall_zero_iff.mpr (by rw [hnorm_pair]; norm_num)
    have hle := dist_div_two_le_intrinsicError hbdd_eb₂ hfPos hfNeg
      (by ext k; fin_cases k; rfl : Λ fPos = Λ fNeg)
    have hdist : dist (γ₂ fPos) (γ₂ fNeg) / 2 = 1 := by
      change |(1 : ℝ) - (-1)| / 2 = 1; norm_num
    linarith
  obtain ⟨c₂, hbdd_err₂, hle₂⟩ :=
    optimal_linear_of_linear_symmetric hK₂ hK₂_0 hK₂_symm hbdd_eb₂
  exact ⟨Λ, γ₂, c₂, hK₂, hK₂_0, hK₂_symm, heb₂_pos, hbdd_err₂, hle₂⟩

end NonVacuityWitness

end Papers.arxiv_2512_20826

end
