module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.TensorContractions
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Pi

import Mathlib.Data.Fintype.Parity

/-!
# Orthogonal Invariance, Householder Reflections, and Hyperplane Projections

Defines $O(D)$-invariance `IsODInvariant` on tensors $(I \to \mathrm{Fin}\, D) \to \mathbb{R}$,
proves metric pair tensors `pairTensor0 ℝ π D` are invariant and odd-arity invariant tensors vanish
(`oDInvariant_eq_of_odd`), and develops Householder reflections and hyperplane embeddings
`embPerp0` / `projPerp0` / `liftOrthPerp0` for dimensional induction in `arXiv:2504.05850v2`.

## Main declarations

* `IsODInvariant`, `isODInvariant_def`.
* `pairTensor0_isODInvariant`, `oDInvariant_eq_of_odd`.
* `householderEquiv`, `householderEquiv_apply`.
* `embPerp0`, `projPerp0`, `liftOrthPerp0`, `multilinEval`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 4
(`\label{PGP}`, lines 475--478), Section 5 (`\label{AGP}`, lines 568--585), and Section 6
(`\label{fGcomps}`, lines 713--736).

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05850

open scoped RealInnerProductSpace

/-! ### Orthogonal invariance predicate and invariance of `pairTensor0` -/

/-- Orthogonal invariance of a real spin tensor $T : (I \to \mathrm{Fin}\, D) \to \mathbb{R}$
under all $U \in O(D)$ (`gft2.tex:475--478`). -/
def IsODInvariant {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (T : (I → Fin D) → ℝ) : Prop :=
  ∀ (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)) (α : I → Fin D),
    ∑ β : I → Fin D, (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) * T β = T α

theorem isODInvariant_def {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (T : (I → Fin D) → ℝ) :
    IsODInvariant T ↔
      ∀ (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)) (α : I → Fin D),
        ∑ β : I → Fin D,
          (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) * T β = T α :=
  Iff.rfl

private lemma orth_matrix_row_orth {D : ℕ}
    (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)) (a₁ a₂ : Fin D) :
    (∑ b : Fin D, U (EuclideanSpace.single b (1 : ℝ)) a₁ *
        U (EuclideanSpace.single b (1 : ℝ)) a₂) = if a₁ = a₂ then 1 else 0 := by
  let e : Fin D → EuclideanSpace ℝ (Fin D) := fun μ ↦ EuclideanSpace.single μ (1 : ℝ)
  have h1 : ∀ c : Fin D, (∑ b : Fin D, U (e b) c • e b) = U.symm (e c) := fun c ↦ by
    ext μ
    change (EuclideanSpace.proj (𝕜 := ℝ) μ) (∑ b : Fin D, U (e b) c • e b) = _
    rw [map_sum]
    have hin : ∀ b : Fin D, U (e b) c = ⟪U (e b), e c⟫ := fun b ↦ by
      rw [EuclideanSpace.inner_single_right]; simp [e]
    have hiso : ∀ b : Fin D, ⟪U (e b), e c⟫ = ⟪e b, U.symm (e c)⟫ := fun b ↦ by
      have h := U.symm.inner_map_map (U (e b)) (e c)
      rw [U.symm_apply_apply] at h; exact h.symm
    simp_rw [hin, hiso]
    change ∑ b : Fin D, ⟪e b, U.symm (e c)⟫ * (e b) μ = (U.symm (e c)) μ
    simp [e, EuclideanSpace.inner_single_left, PiLp.single_apply]
  have h2' : ⟪U.symm (e a₁), U.symm (e a₂)⟫ = ∑ b : Fin D, U (e b) a₁ * U (e b) a₂ := by
    rw [← h1 a₁, ← h1 a₂, sum_inner]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single b]
    · rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_right]
      simp [e]
    · intro i _ hbi
      rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_right]
      simp [e, Ne.symm hbi]
    · exact fun h ↦ False.elim (h (Finset.mem_univ b))
  rw [← h2', U.symm.inner_map_map]
  simp [e, EuclideanSpace.inner_single_left, PiLp.single_apply]

/-- Every metric pair tensor `pairTensor0 ℝ π D` is $O(D)$-invariant. -/
theorem pairTensor0_isODInvariant {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (π : PairPartition0 I) : IsODInvariant (pairTensor0 ℝ π D) := by
  intro U α
  let M := π.toPerfectMatching.val
  let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let S : Finset I := Finset.univ.filter fun x ↦ eI x < eI (M x)
  have hM_inv : ∀ x, M (M x) = x := π.apply_apply
  have hM_ne : ∀ x, M x ≠ x := π.apply_ne
  have hmem_iff : ∀ x : I, M x ∈ S ↔ x ∉ S := fun x ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hM_inv x, not_lt]
    exact ⟨fun h ↦ le_of_lt h, fun hle ↦ lt_of_le_of_ne hle fun heq ↦ hM_ne x (eI.injective heq)⟩
  have hdisj : Disjoint S (S.image M) := by
    rw [Finset.disjoint_left]; intro y hyS hyIm
    rcases Finset.mem_image.mp hyIm with ⟨x, hxS, rfl⟩
    exact (hmem_iff x).mp hyS hxS
  have hunion : S ∪ S.image M = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    by_cases hx : x ∈ S; · exact Or.inl hx
    · exact Or.inr ⟨M x, (hmem_iff x).mpr hx, hM_inv x⟩
  let e_pair : {β : I → Fin D // ∀ x, β (M x) = β x} ≃ (S → Fin D) :=
    { toFun := fun β x ↦ β.1 x.1
      invFun := fun g ↦ ⟨fun i ↦ if h : i ∈ S then g ⟨i, h⟩ else g ⟨M i, (hmem_iff i).mpr h⟩,
        fun i ↦ by
          dsimp only
          by_cases h : i ∈ S
          · have hM : M i ∉ S := fun hm ↦ (hmem_iff i).mp hm h
            rw [dite_eq_right hM, dite_eq_left h]
            exact congrArg g (Subtype.ext (hM_inv i))
          · have hM : M i ∈ S := (hmem_iff i).mpr h
            rw [dite_eq_left hM, dite_eq_right h]⟩
      left_inv := fun ⟨β, hβ⟩ ↦ Subtype.ext (funext fun i ↦ by
        dsimp only
        by_cases h : i ∈ S
        · rw [dite_eq_left h]
        · rw [dite_eq_right h]; exact hβ i)
      right_inv := fun g ↦ funext fun ⟨x, hx⟩ ↦ dite_eq_left hx }
  have hsum_eq : (∑ β : I → Fin D,
        (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) * pairTensor0 ℝ π D β) =
      ∑ g : S → Fin D, ∏ x : S,
        U (EuclideanSpace.single (g x) (1 : ℝ)) (α x.1) *
          U (EuclideanSpace.single (g x) (1 : ℝ)) (α (M x.1)) := by
    simp_rw [pairTensor0_def, pairTensor_eq_ite]
    have hite : ∀ β : I → Fin D,
        (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
          (if ∀ x, β (π.toPerfectMatching.val x) = β x then (1 : ℝ) else 0) =
        if ∀ x, β (M x) = β x then ∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)
        else 0 := fun β ↦ by
      change _ * (if ∀ x, β (M x) = β x then (1 : ℝ) else 0) = _
      by_cases h : ∀ x, β (M x) = β x
      · rw [ite_eq_left h, ite_eq_left h, mul_one]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    simp_rw [hite, ← Finset.sum_filter]
    rw [← e_pair.sum_comp]
    refine Finset.sum_bij (fun β hβ ↦ ⟨β, (Finset.mem_filter.mp hβ).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun β _ ↦ ⟨β.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, β.2⟩, rfl⟩)
      fun β hβ ↦ ?_
    have hp : (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) =
        ∏ x ∈ S, U (EuclideanSpace.single (β x) (1 : ℝ)) (α x) *
          U (EuclideanSpace.single (β (M x)) (1 : ℝ)) (α (M x)) := by
      conv_lhs => rw [← hunion]
      rw [Finset.prod_union hdisj,
        Finset.prod_image (fun x _ y _ h ↦ π.toPerfectMatching.val.injective h),
        ← Finset.prod_mul_distrib]
    rw [hp, ← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [(Finset.mem_filter.mp hβ).2 x.1]; rfl
  rw [hsum_eq]
  have hprod_S : (∑ g : S → Fin D, ∏ x : S,
        U (EuclideanSpace.single (g x) (1 : ℝ)) (α x.1) *
          U (EuclideanSpace.single (g x) (1 : ℝ)) (α (M x.1))) =
      ∏ x : S, ∑ b : Fin D,
        U (EuclideanSpace.single b (1 : ℝ)) (α x.1) *
          U (EuclideanSpace.single b (1 : ℝ)) (α (M x.1)) :=
    (Fintype.prod_sum
      (fun (x : S) (b : Fin D) ↦
        U (EuclideanSpace.single b (1 : ℝ)) (α x.1) *
          U (EuclideanSpace.single b (1 : ℝ)) (α (M x.1)))).symm
  rw [hprod_S]
  simp_rw [orth_matrix_row_orth U]
  rw [pairTensor0_def, pairTensor_eq_ite]
  by_cases hα : ∀ x, α (π.toPerfectMatching.val x) = α x
  · rw [ite_eq_left hα]
    exact Finset.prod_eq_one fun (x : S) _ ↦ ite_eq_left (hα x.1).symm
  · rw [ite_eq_right hα]
    push Not at hα; obtain ⟨i₀, hi₀⟩ := hα
    by_cases hi₀S : i₀ ∈ S
    · refine Finset.prod_eq_zero (Finset.mem_univ (⟨i₀, hi₀S⟩ : S)) ?_
      exact ite_eq_right (Ne.symm hi₀)
    · refine Finset.prod_eq_zero (Finset.mem_univ (⟨M i₀, (hmem_iff i₀).mpr hi₀S⟩ : S)) ?_
      change (if α (M i₀) = α (M (M i₀)) then (1 : ℝ) else 0) = 0
      rw [hM_inv i₀]; exact ite_eq_right hi₀

/-- Reflection invariance forces any $O(D)$-invariant tensor of odd spin arity to vanish. -/
theorem oDInvariant_eq_of_odd {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    {T : (I → Fin D) → ℝ} (hT : IsODInvariant T) (hodd : Odd (Fintype.card I))
    (α : I → Fin D) : T α = 0 := by
  let Uneg := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin D))
  have hneg := hT Uneg α
  have hval : (∑ β : I → Fin D,
      (∏ i : I, Uneg (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) * T β) =
      (-1 : ℝ) ^ Fintype.card I * T α := by
    have hterm : ∀ β : I → Fin D,
        (∏ i : I, Uneg (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) * T β =
          (if β = α then (-1 : ℝ) ^ Fintype.card I else 0) * T β := fun β ↦ by
      have hprod : (∏ i : I, Uneg (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) =
          (-1 : ℝ) ^ Fintype.card I * if β = α then 1 else 0 := by
        have heq : ∀ i : I, Uneg (EuclideanSpace.single (β i) (1 : ℝ)) (α i) =
            (-1 : ℝ) * (if β i = α i then 1 else 0) := fun i ↦ by
          change (-EuclideanSpace.single (β i) (1 : ℝ)) (α i) = _
          rw [PiLp.neg_apply, PiLp.single_apply]
          by_cases h : β i = α i
          · simp [h]
          · have h' : α i ≠ β i := Ne.symm h
            simp [h, h']
        simp_rw [heq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        congr 1; by_cases hβα : β = α
        · subst hβα; simp
        · rw [ite_eq_right hβα]; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hβα
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
      rw [hprod]; by_cases h : β = α
      · rw [ite_eq_left h, ite_eq_left h, mul_one]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_mul]
    simp_rw [hterm]
    rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα; rw [ite_eq_right hβα, zero_mul]
    · exact fun hna ↦ False.elim (hna (Finset.mem_univ α))
  rw [hval, hodd.neg_one_pow] at hneg
  linarith

/-! ### Householder reflections, hyperplane embeddings, and multilinear evaluation -/

private def householderFun {D : ℕ} (u₀ u : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D) :=
  let r := u₀ - u
  { toFun := fun x ↦ x - (2 * ⟪x, r⟫ / ‖r‖ ^ 2) • r
    map_add' := fun x y ↦ by rw [inner_add_left, mul_add, add_div, add_smul]; abel
    map_smul' := fun c x ↦ by
      have hsc : 2 * ⟪c • x, r⟫ / ‖r‖ ^ 2 = c * (2 * ⟪x, r⟫ / ‖r‖ ^ 2) := by
        rw [real_inner_smul_left]; ring
      change c • x - (2 * ⟪c • x, r⟫ / ‖r‖ ^ 2) • r =
        c • (x - (2 * ⟪x, r⟫ / ‖r‖ ^ 2) • r)
      conv_rhs => rw [smul_sub, smul_smul, ← hsc] }

private lemma householderFun_norm {D : ℕ} (u₀ u : EuclideanSpace ℝ (Fin D))
    (hne : u ≠ u₀) (x : EuclideanSpace ℝ (Fin D)) :
    ‖householderFun u₀ u x‖ = ‖x‖ := by
  let r := u₀ - u
  have hr2 : ‖r‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm))
  let c : ℝ := 2 * ⟪x, r⟫ / ‖r‖ ^ 2
  have hc : c * ‖r‖ ^ 2 = 2 * ⟪x, r⟫ := div_mul_cancel₀ _ hr2
  have hcc : c * (c * ‖r‖ ^ 2) = 2 * (c * ⟪x, r⟫) := by rw [hc]; ring
  have hcomm : ⟪r, x⟫ = ⟪x, r⟫ := real_inner_comm x r
  have hsq : ‖householderFun u₀ u x‖ ^ 2 = ‖x‖ ^ 2 := by
    change ‖x - c • r‖ ^ 2 = ‖x‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (x := x),
      inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq (x := r), hcomm]
    linarith [hcc]
  nlinarith [norm_nonneg (householderFun u₀ u x), norm_nonneg x]

private lemma householderFun_invol {D : ℕ} (u₀ u : EuclideanSpace ℝ (Fin D))
    (hne : u ≠ u₀) (x : EuclideanSpace ℝ (Fin D)) :
    householderFun u₀ u (householderFun u₀ u x) = x := by
  let r := u₀ - u
  have hr2 : ‖r‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm))
  let c : ℝ := 2 * ⟪x, r⟫ / ‖r‖ ^ 2
  have hc : c * ‖r‖ ^ 2 = 2 * ⟪x, r⟫ := div_mul_cancel₀ _ hr2
  have hin : 2 * ⟪x - c • r, r⟫ / ‖r‖ ^ 2 = -c := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hc]
    have heq : 2 * (⟪x, r⟫ - 2 * ⟪x, r⟫) = -(2 * ⟪x, r⟫) := by ring
    rw [heq, neg_div]
  change (x - c • r) - (2 * ⟪x - c • r, r⟫ / ‖r‖ ^ 2) • r = x
  rw [hin, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Householder orthogonal reflection sending unit vector `u₀` to unit vector `u`. -/
def householderEquiv {D : ℕ} (u₀ u : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D) := by
  classical
  exact if heq : u = u₀ then LinearIsometryEquiv.refl ℝ _ else
    { toLinearEquiv := LinearEquiv.ofInvolutive (householderFun u₀ u)
        (householderFun_invol u₀ u heq)
      norm_map' := householderFun_norm u₀ u heq }

theorem householderEquiv_apply {D : ℕ} (u₀ u : EuclideanSpace ℝ (Fin D))
    (hu₀ : ‖u₀‖ = 1) (hu : ‖u‖ = 1) :
    householderEquiv u₀ u u₀ = u := by
  unfold householderEquiv
  by_cases heq : u = u₀
  · rw [dite_eq_left heq]; exact heq.symm
  · rw [dite_eq_right heq]
    set r := u₀ - u
    have hr2 : ‖r‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm heq)))
    have hnr : ‖r‖ ^ 2 = 2 * ⟪u₀, r⟫ := by
      have hs : ‖u₀ - u‖ ^ 2 = ‖u₀‖ ^ 2 + ‖u‖ ^ 2 - 2 * ⟪u₀, u⟫ := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (x := u₀),
          ← real_inner_self_eq_norm_sq (x := u), inner_sub_left, inner_sub_right,
          inner_sub_right, real_inner_comm u u₀]; ring
      rw [hu₀, hu, one_pow] at hs
      have hin : ⟪u₀, u₀ - u⟫ = 1 - ⟪u₀, u⟫ := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq, hu₀, one_pow]
      change ‖u₀ - u‖ ^ 2 = 2 * ⟪u₀, u₀ - u⟫; linarith
    change u₀ - (2 * ⟪u₀, r⟫ / ‖r‖ ^ 2) • r = u
    rw [← hnr, div_self hr2, one_smul]; simp [r]

private def finZero {D : ℕ} (hD : 1 ≤ D) : Fin D := ⟨0, hD⟩

private def finSucc {D : ℕ} (j : Fin (D - 1)) : Fin D := ⟨j.1 + 1, by omega⟩

private lemma finSucc_ne_finZero {D : ℕ} (hD : 1 ≤ D) (j : Fin (D - 1)) :
    finSucc j ≠ finZero hD := fun h ↦ by
  have := congrArg Fin.val h; dsimp [finSucc, finZero] at this; omega

/-- Isometric embedding of $\mathbb{R}^{D-1}$ into the hyperplane orthogonal to $e_0$
in $\mathbb{R}^D$. -/
def embPerp0 {D : ℕ} (hD : 1 ≤ D) :
    EuclideanSpace ℝ (Fin (D - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D) where
  toFun w := (WithLp.equiv 2 (Fin D → ℝ)).symm fun μ ↦
    if h : μ.1 = 0 then (0 : ℝ) else w ⟨μ.1 - 1, by omega⟩
  map_add' x y := by
    ext μ
    change (if h : μ.1 = 0 then (0 : ℝ) else (x + y) ⟨μ.1 - 1, by omega⟩) =
      (if h : μ.1 = 0 then (0 : ℝ) else x ⟨μ.1 - 1, by omega⟩) +
      (if h : μ.1 = 0 then (0 : ℝ) else y ⟨μ.1 - 1, by omega⟩)
    split_ifs <;> simp
  map_smul' c x := by
    ext μ
    change (if h : μ.1 = 0 then (0 : ℝ) else (c • x) ⟨μ.1 - 1, by omega⟩) =
      c * (if h : μ.1 = 0 then (0 : ℝ) else x ⟨μ.1 - 1, by omega⟩)
    split_ifs <;> simp
  norm_map' x := by
    have hsq : (∑ μ : Fin D, ‖if h : μ.1 = 0 then (0 : ℝ) else x ⟨μ.1 - 1, by omega⟩‖ ^ 2) =
        ∑ j : Fin (D - 1), ‖x j‖ ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun μ : Fin D ↦ μ.1 = 0)]
      have h0 : (∑ μ ∈ Finset.univ.filter (fun μ : Fin D ↦ μ.1 = 0),
          ‖if h : μ.1 = 0 then (0 : ℝ) else x ⟨μ.1 - 1, by omega⟩‖ ^ 2) = 0 :=
        Finset.sum_eq_zero fun μ hμ ↦ by
          rw [dite_eq_left (Finset.mem_filter.mp hμ).2]; simp
      rw [h0, zero_add]
      symm; refine Finset.sum_bij (fun (j : Fin (D - 1)) _ ↦ finSucc j)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_ne_zero j.1⟩)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [finSucc] at this; omega))
        (fun μ hμ ↦ by
          have hne : μ.1 ≠ 0 := (Finset.mem_filter.mp hμ).2
          have hlt : μ.1 < D := μ.isLt
          exact ⟨⟨μ.1 - 1, by omega⟩, Finset.mem_univ _,
            Fin.ext (by dsimp [finSucc]; omega)⟩)
        (fun j _ ↦ by
          have hne : (finSucc j).1 ≠ 0 := Nat.succ_ne_zero j.1
          rw [dite_eq_right hne]; rfl)
    simpa [PiLp.norm_eq_of_L2] using congrArg Real.sqrt hsq

private lemma embPerp0_zero {D : ℕ} (hD : 1 ≤ D) (w : EuclideanSpace ℝ (Fin (D - 1))) :
    embPerp0 hD w ⟨0, hD⟩ = 0 := by
  change (if h : (0 : ℕ) = 0 then (0 : ℝ) else w ⟨0 - 1, by omega⟩) = 0
  exact dite_eq_left rfl

private lemma embPerp0_succ {D : ℕ} (hD : 1 ≤ D) (w : EuclideanSpace ℝ (Fin (D - 1)))
    (j : Fin (D - 1)) : embPerp0 hD w (finSucc j) = w j := by
  change (if h : (j.1 + 1 : ℕ) = 0 then (0 : ℝ) else w ⟨j.1 + 1 - 1, by omega⟩) = w j
  rw [dite_eq_right (Nat.succ_ne_zero j.1)]; rfl

/-- Orthogonal projection of $\mathbb{R}^D$ onto the last $D - 1$ coordinates. -/
def projPerp0 {D : ℕ} (_hD : 1 ≤ D) (x : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin (D - 1)) :=
  (WithLp.equiv 2 (Fin (D - 1) → ℝ)).symm fun j ↦ x (finSucc j)

theorem eq_single0_add_embPerp0 {D : ℕ} (hD : 1 ≤ D) (x : EuclideanSpace ℝ (Fin D)) :
    x = x ⟨0, hD⟩ • EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ) + embPerp0 hD (projPerp0 hD x) := by
  ext μ
  change x μ = x ⟨0, hD⟩ * (EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ)) μ +
    (if h : μ.1 = 0 then (0 : ℝ) else (projPerp0 hD x) ⟨μ.1 - 1, by omega⟩)
  by_cases h0 : μ.1 = 0
  · have hμ : μ = ⟨0, hD⟩ := Fin.ext h0; subst hμ; simp
  · have hμ : μ ≠ ⟨0, hD⟩ := fun h ↦ h0 (congrArg Fin.val h)
    simp only [PiLp.single_apply, hμ, ↓reduceIte, mul_zero, zero_add, h0, ↓reduceDIte]
    change x μ = x ⟨μ.1 - 1 + 1, _⟩
    exact congrArg x (Fin.ext (by dsimp; omega))

theorem inner_embPerp0 {D : ℕ} (hD : 1 ≤ D)
    (v w : EuclideanSpace ℝ (Fin (D - 1))) :
    ⟪embPerp0 hD v, embPerp0 hD w⟫ = ⟪v, w⟫ := by
  simp only [PiLp.inner_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun μ : Fin D ↦ μ.1 = 0)]
  have h0 : (∑ μ ∈ Finset.univ.filter (fun μ : Fin D ↦ μ.1 = 0),
      ⟪(embPerp0 hD v) μ, (embPerp0 hD w) μ⟫) = 0 :=
    Finset.sum_eq_zero fun μ hμ ↦ by
      have hm : μ.1 = 0 := (Finset.mem_filter.mp hμ).2
      change ⟪if h : μ.1 = 0 then (0 : ℝ) else _, if h : μ.1 = 0 then (0 : ℝ) else _⟫ = 0
      rw [dite_eq_left hm, dite_eq_left hm]; simp
  rw [h0, zero_add]
  symm; refine Finset.sum_bij (fun (j : Fin (D - 1)) _ ↦ finSucc j)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_ne_zero j.1⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [finSucc] at this; omega))
    (fun μ hμ ↦ by
      have hne : μ.1 ≠ 0 := (Finset.mem_filter.mp hμ).2
      have hlt : μ.1 < D := μ.isLt
      exact ⟨⟨μ.1 - 1, by omega⟩, Finset.mem_univ _,
        Fin.ext (by dsimp [finSucc]; omega)⟩)
    (fun j _ ↦ by simp [embPerp0_succ])

theorem inner_projPerp0 {D : ℕ} (hD : 1 ≤ D) (x y : EuclideanSpace ℝ (Fin D)) :
    ⟪projPerp0 hD x, projPerp0 hD y⟫ = ⟪x, y⟫ - x ⟨0, hD⟩ * y ⟨0, hD⟩ := by
  have horth : ∀ w : EuclideanSpace ℝ (Fin (D - 1)),
      ⟪EuclideanSpace.single (⟨0, hD⟩ : Fin D) (1 : ℝ), embPerp0 hD w⟫ = 0 := fun w ↦ by
    rw [EuclideanSpace.inner_single_left]; simp [embPerp0_zero]
  have horth' : ∀ w : EuclideanSpace ℝ (Fin (D - 1)),
      ⟪embPerp0 hD w, EuclideanSpace.single (⟨0, hD⟩ : Fin D) (1 : ℝ)⟫ = 0 := fun w ↦ by
    rw [real_inner_comm]; exact horth w
  have h1 : ⟪EuclideanSpace.single (⟨0, hD⟩ : Fin D) (1 : ℝ),
      EuclideanSpace.single (⟨0, hD⟩ : Fin D) (1 : ℝ)⟫ = 1 := by
    rw [EuclideanSpace.inner_single_left]; simp
  conv_rhs =>
    enter [1]
    rw [eq_single0_add_embPerp0 hD x, eq_single0_add_embPerp0 hD y]
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, h1, mul_one,
    real_inner_smul_left, horth, mul_zero,
    real_inner_smul_right, horth', mul_zero, inner_embPerp0]
  ring

/-- Lift of $V \in O(D - 1)$ to $O(D)$ fixing $e_0$. -/
def liftOrthPerp0 {D : ℕ} (hD : 1 ≤ D)
    (V : EuclideanSpace ℝ (Fin (D - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (D - 1))) :
    EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D) where
  toFun x := x (finZero hD) • EuclideanSpace.single (finZero hD) (1 : ℝ) +
    embPerp0 hD (V (projPerp0 hD x))
  invFun x := x (finZero hD) • EuclideanSpace.single (finZero hD) (1 : ℝ) +
    embPerp0 hD (V.symm (projPerp0 hD x))
  left_inv x := by
    dsimp only
    have h0 : (x (finZero hD) • EuclideanSpace.single (finZero hD) (1 : ℝ) +
        embPerp0 hD (V (projPerp0 hD x))) (finZero hD) = x (finZero hD) := by
      change x (finZero hD) * (EuclideanSpace.single (finZero hD) (1 : ℝ)) (finZero hD) +
        embPerp0 hD (V (projPerp0 hD x)) ⟨0, hD⟩ = _
      rw [embPerp0_zero, PiLp.single_apply, ite_eq_left rfl, mul_one, add_zero]
    have hp : projPerp0 hD (x (finZero hD) • EuclideanSpace.single (finZero hD) (1 : ℝ) +
        embPerp0 hD (V (projPerp0 hD x))) = V (projPerp0 hD x) := by
      ext j
      change x (finZero hD) * (EuclideanSpace.single (finZero hD) (1 : ℝ)) (finSucc j) +
        embPerp0 hD (V (projPerp0 hD x)) (finSucc j) = _
      rw [PiLp.single_apply, ite_eq_right (finSucc_ne_finZero hD j), mul_zero, zero_add,
        embPerp0_succ]
    rw [h0, hp, V.symm_apply_apply]; exact (eq_single0_add_embPerp0 hD x).symm
  right_inv x := by
    dsimp only
    have h0 : (x (finZero hD) • EuclideanSpace.single (finZero hD) (1 : ℝ) +
        embPerp0 hD (V.symm (projPerp0 hD x))) (finZero hD) = x (finZero hD) := by
      change x (finZero hD) * (EuclideanSpace.single (finZero hD) (1 : ℝ)) (finZero hD) +
        embPerp0 hD (V.symm (projPerp0 hD x)) ⟨0, hD⟩ = _
      rw [embPerp0_zero, PiLp.single_apply, ite_eq_left rfl, mul_one, add_zero]
    have hp : projPerp0 hD (x (finZero hD) • EuclideanSpace.single (finZero hD) (1 : ℝ) +
        embPerp0 hD (V.symm (projPerp0 hD x))) = V.symm (projPerp0 hD x) := by
      ext j
      change x (finZero hD) * (EuclideanSpace.single (finZero hD) (1 : ℝ)) (finSucc j) +
        embPerp0 hD (V.symm (projPerp0 hD x)) (finSucc j) = _
      rw [PiLp.single_apply, ite_eq_right (finSucc_ne_finZero hD j), mul_zero, zero_add,
        embPerp0_succ]
    rw [h0, hp, V.apply_symm_apply]; exact (eq_single0_add_embPerp0 hD x).symm
  map_add' x y := by
    have hp : projPerp0 hD (x + y) = projPerp0 hD x + projPerp0 hD y := by ext j; rfl
    rw [PiLp.add_apply, hp, V.map_add, map_add, add_smul]; abel
  map_smul' c x := by
    have hp : projPerp0 hD (c • x) = c • projPerp0 hD x := by ext j; rfl
    rw [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, hp, V.map_smul, map_smul, mul_smul,
      smul_add]
  norm_map' x := by
    have horth : ∀ w : EuclideanSpace ℝ (Fin (D - 1)),
        ⟪x ⟨0, hD⟩ • EuclideanSpace.single (⟨0, hD⟩ : Fin D) (1 : ℝ), embPerp0 hD w⟫ = 0 :=
      fun w ↦ by
        rw [real_inner_smul_left, EuclideanSpace.inner_single_left]
        simp [embPerp0_zero]
    have horth' : ∀ w : EuclideanSpace ℝ (Fin (D - 1)),
        ⟪embPerp0 hD w, x ⟨0, hD⟩ • EuclideanSpace.single (⟨0, hD⟩ : Fin D) (1 : ℝ)⟫ = 0 :=
      fun w ↦ by rw [real_inner_comm]; exact horth w
    have hsq1 : ‖x ⟨0, hD⟩ • EuclideanSpace.single (⟨0, hD⟩ : Fin D) (1 : ℝ) +
        embPerp0 hD (V (projPerp0 hD x))‖ ^ 2 =
        ‖x ⟨0, hD⟩ • EuclideanSpace.single (⟨0, hD⟩ : Fin D) (1 : ℝ)‖ ^ 2 +
          ‖embPerp0 hD (V (projPerp0 hD x))‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        horth, horth', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
    have hsq2 : ‖x‖ ^ 2 = ‖x ⟨0, hD⟩ • EuclideanSpace.single (⟨0, hD⟩ : Fin D) (1 : ℝ)‖ ^ 2 +
        ‖embPerp0 hD (projPerp0 hD x)‖ ^ 2 := by
      conv_lhs => rw [eq_single0_add_embPerp0 hD x]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        horth, horth', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
    rw [(embPerp0 hD).norm_map, V.norm_map, ← (embPerp0 hD).norm_map, ← hsq2] at hsq1
    change ‖x ⟨0, hD⟩ • EuclideanSpace.single (⟨0, hD⟩ : Fin D) (1 : ℝ) +
      embPerp0 hD (V (projPerp0 hD x))‖ = ‖x‖
    nlinarith [norm_nonneg (x ⟨0, hD⟩ • EuclideanSpace.single (⟨0, hD⟩ : Fin D) (1 : ℝ) +
      embPerp0 hD (V (projPerp0 hD x))), norm_nonneg x]

theorem liftOrthPerp0_single0 {D : ℕ} (hD : 1 ≤ D)
    (V : EuclideanSpace ℝ (Fin (D - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (D - 1))) :
    liftOrthPerp0 hD V (EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ)) =
      EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ) := by
  have hp : projPerp0 hD (EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ)) = 0 := by
    ext j; change (EuclideanSpace.single (finZero hD) (1 : ℝ)) (finSucc j) = 0
    rw [PiLp.single_apply, ite_eq_right (finSucc_ne_finZero hD j)]
  change (EuclideanSpace.single (finZero hD) (1 : ℝ)) (finZero hD) • _ +
    embPerp0 hD (V (projPerp0 hD _)) = _
  rw [hp, V.map_zero, map_zero, add_zero, PiLp.single_apply, ite_eq_left rfl, one_smul]; rfl

theorem liftOrthPerp0_embPerp0 {D : ℕ} (hD : 1 ≤ D)
    (V : EuclideanSpace ℝ (Fin (D - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (D - 1)))
    (w : EuclideanSpace ℝ (Fin (D - 1))) :
    liftOrthPerp0 hD V (embPerp0 hD w) = embPerp0 hD (V w) := by
  have h0 : (embPerp0 hD w) (finZero hD) = 0 := embPerp0_zero hD w
  have hp : projPerp0 hD (embPerp0 hD w) = w := by
    ext j; exact embPerp0_succ hD w j
  change (embPerp0 hD w) (finZero hD) • _ + embPerp0 hD (V (projPerp0 hD (embPerp0 hD w))) = _
  rw [h0, zero_smul, zero_add, hp]

/-- Multilinear contraction of a spin tensor `T` against `I`-indexed vectors in $\mathbb{R}^D$. -/
def multilinEval {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (T : (I → Fin D) → ℝ) (v : I → EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ α : I → Fin D, (∏ i : I, v i (α i)) * T α

/-- Unfolding lemma for `multilinEval`. -/
theorem multilinEval_def {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (T : (I → Fin D) → ℝ) (v : I → EuclideanSpace ℝ (Fin D)) :
    multilinEval T v = ∑ α : I → Fin D, (∏ i : I, v i (α i)) * T α := by
  unfold multilinEval; rfl

theorem multilinEval_orth {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    {T : (I → Fin D) → ℝ} (hT : IsODInvariant T)
    (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
    (v : I → EuclideanSpace ℝ (Fin D)) :
    multilinEval T (fun i ↦ U (v i)) = multilinEval T v := by
  have hsym : ∀ ν μ : Fin D,
      U (EuclideanSpace.single ν (1 : ℝ)) μ = U.symm (EuclideanSpace.single μ (1 : ℝ)) ν :=
    fun ν μ ↦ by
      have h1 : U (EuclideanSpace.single ν (1 : ℝ)) μ =
          ⟪U (EuclideanSpace.single ν (1 : ℝ)), EuclideanSpace.single μ (1 : ℝ)⟫ := by
        rw [EuclideanSpace.inner_single_right]; simp
      have h2 : ⟪EuclideanSpace.single ν (1 : ℝ), U.symm (EuclideanSpace.single μ (1 : ℝ))⟫ =
          U.symm (EuclideanSpace.single μ (1 : ℝ)) ν := by
        rw [EuclideanSpace.inner_single_left]; simp
      have hiso := U.symm.inner_map_map (U (EuclideanSpace.single ν (1 : ℝ)))
        (EuclideanSpace.single μ (1 : ℝ))
      rw [U.symm_apply_apply] at hiso
      exact h1.trans (hiso.symm.trans h2)
  have he : ∀ (i : I) (μ : Fin D), (U (v i)) μ =
      ∑ ν : Fin D, v i ν * U.symm (EuclideanSpace.single μ (1 : ℝ)) ν := fun i μ ↦ by
    have hv : v i = ∑ ν : Fin D, v i ν • EuclideanSpace.single ν (1 : ℝ) := by
      ext ρ; change (v i) ρ = (EuclideanSpace.proj (𝕜 := ℝ) ρ) (∑ ν, _)
      rw [map_sum]; simp [EuclideanSpace.proj, PiLp.single_apply]
    conv_lhs => rw [hv]
    change (EuclideanSpace.proj (𝕜 := ℝ) μ) (U (∑ ν, _)) = _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    change (U (v i ν • EuclideanSpace.single ν (1 : ℝ))) μ = _
    rw [U.map_smul, PiLp.smul_apply, smul_eq_mul, hsym ν μ]
  simp_rw [multilinEval, he, Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp_rw [Finset.prod_mul_distrib, mul_assoc]
  rw [← Finset.mul_sum]; congr 1; exact hT U.symm β

theorem multilinEval_decomp_finset {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (T : (I → Fin D) → ℝ) (i₀ : I) (x₀ : EuclideanSpace ℝ (Fin D))
    (u₀ : EuclideanSpace ℝ (Fin D)) (v : {i : I // i ≠ i₀} → EuclideanSpace ℝ (Fin D))
    (a : {i : I // i ≠ i₀} → ℝ) (w : {i : I // i ≠ i₀} → EuclideanSpace ℝ (Fin D))
    (hv : ∀ j, v j = a j • u₀ + w j) :
    multilinEval T (fun i ↦ if h : i = i₀ then x₀ else v ⟨i, h⟩) =
      ∑ S : Finset {i : I // i ≠ i₀}, (∏ j ∈ S, a j) *
        multilinEval T (fun i ↦ if h : i = i₀ then x₀ else
          if ⟨i, h⟩ ∈ S then u₀ else w ⟨i, h⟩) := by
  let I' := {i : I // i ≠ i₀}
  let eI' : I' ≃ ↑(Finset.univ.erase i₀) :=
    ⟨fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩,
     fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hprod_S : ∀ α : I → Fin D, (∏ i : I, (if h : i = i₀ then x₀ else v ⟨i, h⟩) (α i)) =
      x₀ (α i₀) * ∏ j : I', (a j * u₀ (α j.1) + w j (α j.1)) := fun α ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), dite_eq_left rfl]
    congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i₀), ← eI'.prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change (if h : j.1 = i₀ then x₀ else v ⟨j.1, h⟩) (α j.1) = _
    rw [dite_eq_right j.2, hv j]; rfl
  simp_rw [multilinEval, hprod_S, Finset.prod_add, Finset.powerset_univ, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hprod_term : (∏ j : I', (if h : j.1 = i₀ then x₀ else
      if ⟨j.1, h⟩ ∈ S then u₀ else w ⟨j.1, h⟩) (α j.1)) =
      (∏ j ∈ S, u₀ (α j.1)) * ∏ j ∈ Finset.univ \ S, w j (α j.1) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_; rw [dite_eq_right j.2, ite_eq_left hj]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [dite_eq_right j.2, ite_eq_right (Finset.mem_sdiff.mp hj).2]
  have hprod_full : (∏ i : I, (if h : i = i₀ then x₀ else
      if ⟨i, h⟩ ∈ S then u₀ else w ⟨i, h⟩) (α i)) =
      x₀ (α i₀) * ((∏ j ∈ S, u₀ (α j.1)) * ∏ j ∈ Finset.univ \ S, w j (α j.1)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), dite_eq_left rfl, ← hprod_term]
    congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i₀), ← eI'.prod_comp]; rfl
  rw [hprod_full, Finset.prod_mul_distrib]; ring

theorem multilinEval_embPerp0_eq {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (hD : 1 ≤ D) (T : (I → Fin D) → ℝ) (i₀ : I) (u₀ : EuclideanSpace ℝ (Fin D))
    (S : Finset {i : I // i ≠ i₀})
    (subTS : ({j : {i : I // i ≠ i₀} // j ∉ S} → Fin (D - 1)) → ℝ)
    (hsub : ∀ β, subTS β = multilinEval T fun i ↦ if h : i = i₀ then u₀ else
      if hs : ⟨i, h⟩ ∈ S then u₀ else
        embPerp0 hD (EuclideanSpace.single (β ⟨⟨i, h⟩, hs⟩) (1 : ℝ)))
    (w : {j : {i : I // i ≠ i₀} // j ∉ S} → EuclideanSpace ℝ (Fin (D - 1))) :
    multilinEval T (fun i ↦ if h : i = i₀ then u₀ else
      if hs : ⟨i, h⟩ ∈ S then u₀ else embPerp0 hD (w ⟨⟨i, h⟩, hs⟩)) =
      multilinEval subTS w := by
  let I' := {i : I // i ≠ i₀}
  let K := {j : I' // j ∉ S}
  let eI' : I' ≃ ↑(Finset.univ.erase i₀) :=
    ⟨fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩,
     fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eK : K ≃ ↑(Finset.univ \ S) :=
    ⟨fun k ↦ ⟨k.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, k.2⟩⟩,
     fun k ↦ ⟨k.1, (Finset.mem_sdiff.mp k.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hexp : ∀ (k : K) (μ : Fin D),
      (embPerp0 hD (w k)) μ =
        ∑ ν : Fin (D - 1), w k ν * (embPerp0 hD (EuclideanSpace.single ν (1 : ℝ))) μ :=
    fun k μ ↦ by
      have hw : w k = ∑ ν : Fin (D - 1), w k ν • EuclideanSpace.single ν (1 : ℝ) := by
        ext ρ; change (w k) ρ = (EuclideanSpace.proj (𝕜 := ℝ) ρ) (∑ ν, _)
        rw [map_sum]; simp [EuclideanSpace.proj, PiLp.single_apply]
      conv_lhs => rw [hw, map_sum]
      change (EuclideanSpace.proj (𝕜 := ℝ) μ) (∑ ν, _) = _
      rw [map_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [(embPerp0 hD).map_smul]; rfl
  have hsplit : ∀ (α : I → Fin D) (f : I' → ℝ),
      (∏ i : I, (if h : i = i₀ then u₀ (α i) else f ⟨i, h⟩)) =
        u₀ (α i₀) * (∏ j ∈ S, f j) * (∏ k : K, f k.1) := fun α f ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), dite_eq_left rfl, mul_assoc]
    congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i₀), ← eI'.prod_comp]
    have h1 : (∏ i : I', if h : (eI' i).1 = i₀ then u₀ (α (eI' i).1) else f ⟨(eI' i).1, h⟩) =
        ∏ j : I', f j := Finset.prod_congr rfl fun j _ ↦ by
      change (if h : j.1 = i₀ then u₀ (α j.1) else f ⟨j.1, h⟩) = f j
      rw [dite_eq_right j.2]
    rw [h1, ← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
    congr 1; rw [← Finset.prod_coe_sort (Finset.univ \ S), ← eK.prod_comp]; rfl
  have hprod_K : ∀ α : I → Fin D,
      (∏ i : I, (if h : i = i₀ then u₀ else
        if hs : ⟨i, h⟩ ∈ S then u₀ else embPerp0 hD (w ⟨⟨i, h⟩, hs⟩)) (α i)) =
      ∑ β : K → Fin (D - 1), (∏ k : K, w k (β k)) *
        (∏ i : I, (if h : i = i₀ then u₀ else
          if hs : ⟨i, h⟩ ∈ S then u₀ else
            embPerp0 hD (EuclideanSpace.single (β ⟨⟨i, h⟩, hs⟩) (1 : ℝ))) (α i)) := fun α ↦ by
    have hL_eq : (∏ i : I, (if h : i = i₀ then u₀ else
        if hs : ⟨i, h⟩ ∈ S then u₀ else embPerp0 hD (w ⟨⟨i, h⟩, hs⟩)) (α i)) =
        ∏ i : I, (if h : i = i₀ then u₀ (α i) else
          if hs : ⟨i, h⟩ ∈ S then u₀ (α i) else embPerp0 hD (w ⟨⟨i, h⟩, hs⟩) (α i)) :=
      Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> rfl
    rw [hL_eq, hsplit α (fun j ↦ if hs : j ∈ S then u₀ (α j.1) else
      embPerp0 hD (w ⟨j, hs⟩) (α j.1))]
    have hK_w : (∏ k : K, (if hs : k.1 ∈ S then u₀ (α k.1.1) else
        embPerp0 hD (w ⟨k.1, hs⟩) (α k.1.1))) =
        ∑ β : K → Fin (D - 1), (∏ k : K, w k (β k)) *
          ∏ k : K, (if hs : k.1 ∈ S then u₀ (α k.1.1) else
            embPerp0 hD (EuclideanSpace.single (β ⟨k.1, hs⟩) (1 : ℝ)) (α k.1.1)) := by
      have h1 : ∀ k : K, (if hs : k.1 ∈ S then u₀ (α k.1.1) else
          embPerp0 hD (w ⟨k.1, hs⟩) (α k.1.1)) =
          ∑ ν : Fin (D - 1), w k ν * (embPerp0 hD (EuclideanSpace.single ν (1 : ℝ))) (α k.1.1) :=
        fun k ↦ by rw [dite_eq_right k.2]; exact hexp k (α k.1.1)
      simp_rw [h1, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.prod_mul_distrib]; congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [dite_eq_right k.2]
    rw [hK_w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hR_eq : (∏ i : I, (if h : i = i₀ then u₀ else
        if hs : ⟨i, h⟩ ∈ S then u₀ else
          embPerp0 hD (EuclideanSpace.single (β ⟨⟨i, h⟩, hs⟩) (1 : ℝ))) (α i)) =
        ∏ i : I, (if h : i = i₀ then u₀ (α i) else
          if hs : ⟨i, h⟩ ∈ S then u₀ (α i) else
            embPerp0 hD (EuclideanSpace.single (β ⟨⟨i, h⟩, hs⟩) (1 : ℝ)) (α i)) :=
      Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> rfl
    rw [hR_eq, hsplit α (fun j ↦ if hs : j ∈ S then u₀ (α j.1) else
      embPerp0 hD (EuclideanSpace.single (β ⟨j, hs⟩) (1 : ℝ)) (α j.1))]
    have hS1 : (∏ j ∈ S, (if hs : j ∈ S then u₀ (α j.1) else
        embPerp0 hD (w ⟨j, hs⟩) (α j.1))) = ∏ j ∈ S, u₀ (α j.1) :=
      Finset.prod_congr rfl fun j hj ↦ dite_eq_left hj
    have hS2 : (∏ j ∈ S, (if hs : j ∈ S then u₀ (α j.1) else
        embPerp0 hD (EuclideanSpace.single (β ⟨j, hs⟩) (1 : ℝ)) (α j.1))) =
        ∏ j ∈ S, u₀ (α j.1) :=
      Finset.prod_congr rfl fun j hj ↦ dite_eq_left hj
    rw [hS1, hS2]; ring
  simp_rw [multilinEval, hprod_K, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [hsub β, multilinEval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ by ring

theorem multilinEval_pairTensor0_eq {K : Type*} [Fintype K] [DecidableEq K] {D : ℕ}
    (π : PairPartition0 K) (w : K → EuclideanSpace ℝ (Fin D)) :
    let eK := Fintype.equivFin K
    let M := π.toPerfectMatching.val
    let P_half := Finset.univ.filter fun x : K ↦ eK x < eK (M x)
    multilinEval (pairTensor0 ℝ π D) w =
      ∏ p ∈ P_half, ⟪w p, w (M p)⟫ := by
  intro eK M P_half
  have hM_inv : ∀ x, M (M x) = x := π.apply_apply
  have hM_ne : ∀ x, M x ≠ x := π.apply_ne
  have hmem_iff : ∀ x : K, M x ∈ P_half ↔ x ∉ P_half := fun x ↦ by
    simp only [P_half, Finset.mem_filter, Finset.mem_univ, true_and, hM_inv x, not_lt]
    exact ⟨fun h ↦ le_of_lt h, fun hle ↦ lt_of_le_of_ne hle fun heq ↦ hM_ne x (eK.injective heq)⟩
  have hdisj : Disjoint P_half (P_half.image M) := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    rcases Finset.mem_image.mp hy2 with ⟨x, hx, rfl⟩
    exact (hmem_iff x).mp hy1 hx
  have hunion : P_half ∪ P_half.image M = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    by_cases hx : x ∈ P_half; · exact Or.inl hx
    · exact Or.inr ⟨M x, (hmem_iff x).mpr hx, hM_inv x⟩
  let e_pair : {β : K → Fin D // ∀ x, β (M x) = β x} ≃ (P_half → Fin D) :=
    { toFun := fun β p ↦ β.1 p.1
      invFun := fun g ↦ ⟨fun k ↦ if h : k ∈ P_half then g ⟨k, h⟩ else g ⟨M k, (hmem_iff k).mpr h⟩,
        fun k ↦ by
          dsimp only
          by_cases h : k ∈ P_half
          · have hM : M k ∉ P_half := fun hm ↦ (hmem_iff k).mp hm h
            rw [dite_eq_right hM, dite_eq_left h]
            exact congrArg g (Subtype.ext (hM_inv k))
          · have hM : M k ∈ P_half := (hmem_iff k).mpr h
            rw [dite_eq_left hM, dite_eq_right h]⟩
      left_inv := fun ⟨β, hβ⟩ ↦ Subtype.ext (funext fun k ↦ by
        dsimp only
        by_cases h : k ∈ P_half
        · rw [dite_eq_left h]
        · rw [dite_eq_right h]; exact hβ k)
      right_inv := fun g ↦ funext fun ⟨p, hp⟩ ↦ dite_eq_left hp }
  rw [multilinEval]
  simp_rw [pairTensor0_def, pairTensor_eq_ite]
  have hite : ∀ β : K → Fin D, (∏ k : K, w k (β k)) *
      (if ∀ x, β (π.toPerfectMatching.val x) = β x then (1 : ℝ) else 0) =
      if ∀ x, β (M x) = β x then ∏ k : K, w k (β k) else 0 := fun β ↦ by
    change _ * (if ∀ x, β (M x) = β x then (1 : ℝ) else 0) = _
    by_cases h : ∀ x, β (M x) = β x
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  simp_rw [hite, ← Finset.sum_filter]
  have hsum : (∑ g : P_half → Fin D, ∏ k : K, w k ((e_pair.symm g).1 k)) =
      ∑ g : P_half → Fin D, ∏ p : P_half, (w p.1 (g p) * w (M p.1) (g p)) := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    conv_lhs => rw [← hunion]
    rw [Finset.prod_union hdisj,
      Finset.prod_image (fun x _ y _ h ↦ π.toPerfectMatching.val.injective h),
      ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort P_half]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hM : M p.1 ∉ P_half := fun hm ↦ (hmem_iff p.1).mp hm p.2
    have hw1 : (e_pair.symm g).1 p.1 = g p := dite_eq_left p.2
    have hw2 : (e_pair.symm g).1 (M p.1) = g p := by
      change (if h : M p.1 ∈ P_half then g ⟨M p.1, h⟩ else g ⟨M (M p.1), _⟩) = g p
      rw [dite_eq_right hM]; exact congrArg g (Subtype.ext (hM_inv p.1))
    rw [hw1, hw2]
  have hbij : (∑ β ∈ Finset.univ.filter (fun β : K → Fin D ↦ ∀ x, β (M x) = β x),
      ∏ k : K, w k (β k)) = ∑ g : P_half → Fin D, ∏ k : K, w k ((e_pair.symm g).1 k) := by
    rw [← e_pair.sum_comp]
    refine Finset.sum_bij (fun β hβ ↦ ⟨β, (Finset.mem_filter.mp hβ).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun β _ ↦ ⟨β.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, β.2⟩, rfl⟩)
      fun β hβ ↦ by simp
  rw [hbij, hsum, ← Fintype.prod_sum
    (fun (p : {p : K // p ∈ P_half}) (μ : Fin D) ↦ w p.1 μ * w (M p.1) μ),
    Finset.prod_coe_sort P_half (fun p ↦ ∑ μ : Fin D, w p μ * w (M p) μ)]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

end Papers.arxiv_2504_05850
end
