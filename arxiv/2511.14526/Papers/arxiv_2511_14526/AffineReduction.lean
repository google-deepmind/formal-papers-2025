module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi and Benedek Nádor, "A note on embracing exchange sequences in oriented matroids",
arXiv:2511.14526v2, https://arxiv.org/abs/2511.14526v2. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2511_14526.AffineEmbracing
public import Papers.arxiv_2511_14526.EmbracingMatroid

/-!
# Affine Oriented Matroid Reduction and Disjoint Lower Bound

This module formalizes Section 1.2 and the general signed-matroid disjoint
lower-bound / strict-monotonicity observations from Section 2 of Bérczi and
Nádor (*A note on embracing exchange sequences in oriented matroids*, arXiv:2511.14526v2).

## Main declarations (in `namespace Papers.arxiv_2511_14526`)

- `embracingAffineGround`, `embracingAffineVal`, `embracingAffineMatroid`,
  `embracingAffineMatroid_rank`, `embracingAffineMatroid_isEmbracing_some_iff`,
  `embracingAffineMatroid_isZeroEmbracingExchangeSeq_of_seq`,
  `orientedMatroid_embracingExchangeConjecture_imp_zeroEmbracingSimplexConjecture`:
  Option-lift affine oriented matroid on `Option (EuclideanSpace ℝ (Fin d))` and reduction from
  `EmbracingExchangeConjecture.{0}` to `ZeroEmbracingSimplexConjecture`.
- `isEmbracingExchangeSeq_ncard_sdiff_le`, `embracingExchangeDist_ge_rank_of_disjoint`,
  `exists_strictlyMonotone_of_embracingExchangeDist_le`,
  `embracingExchangeConjecture_exists_strictlyMonotone_of_disjoint`:
  general `SignedMatroid` lower bound `rank ≤ dist` and strict monotonicity for disjoint bases.

## Source correspondence

Source file `simplex.tex`: Section 1.2 (lines 229–233) and Section 2 (line 295).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_14526

open Set Function OrientedMatroid

/-! ### 1. Affine Oriented Matroid Reduction (Section 1.2) -/

section AffineReduction

/-- Ground set `insert none (some '' (A ∪ B))` in `Option (EuclideanSpace ℝ (Fin d))` separating
the origin token `none` even when `0 ∈ A ∪ B`. -/
@[expose, nolint defsWithUnderscore]
def embracingAffineGround {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d))) :
    Set (Option (EuclideanSpace ℝ (Fin d))) := insert none (some '' (A ∪ B))

/-- Unfolded definition of `embracingAffineGround`. -/
theorem embracingAffineGround_def {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d))) :
    embracingAffineGround A B = insert none (some '' (A ∪ B)) := rfl

@[simp, grind =] theorem mem_embracingAffineGround_iff {d : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin d))} {x : Option (EuclideanSpace ℝ (Fin d))} :
    x ∈ embracingAffineGround A B ↔ x = none ∨ ∃ y ∈ A ∪ B, some y = x := by
  simp [embracingAffineGround]

/-- Finiteness of `embracingAffineGround A B` when `A` and `B` are finite. -/
theorem embracingAffineGround_finite {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : A.Finite) (hB : B.Finite) : (embracingAffineGround A B).Finite :=
  ((hA.union hB).image some).insert none

/-- Point valuation `Option.elim 0 id` mapping `none ↦ 0` and `some x ↦ x`. -/
@[expose, nolint defsWithUnderscore]
def embracingAffineVal {d : ℕ} :
    Option (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
  fun x ↦ x.elim 0 id

/-- Unfolded definition of `embracingAffineVal`. -/
theorem embracingAffineVal_def {d : ℕ} :
    (embracingAffineVal : Option (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) =
      fun x ↦ x.elim 0 id := rfl

@[simp, grind =] theorem embracingAffineVal_none {d : ℕ} :
    embracingAffineVal (none : Option (EuclideanSpace ℝ (Fin d))) = 0 := rfl

@[simp, grind =] theorem embracingAffineVal_some {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    embracingAffineVal (some x) = x := rfl

/-- The canonical finite affine signed-circuit oriented matroid on
`Option (EuclideanSpace ℝ (Fin d))` associated with finite sets `A, B ⊆ EuclideanSpace ℝ (Fin d)`
and origin token `none`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def embracingAffineMatroid {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d)))
    (hA : A.Finite) (hB : B.Finite) : SignedMatroid (Option (EuclideanSpace ℝ (Fin d))) :=
  affineSignedMatroid ℝ embracingAffineVal (embracingAffineGround A B)
    (embracingAffineGround_finite hA hB)

/-- Unfolded definition of `embracingAffineMatroid`. -/
theorem embracingAffineMatroid_def {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d)))
    (hA : A.Finite) (hB : B.Finite) : embracingAffineMatroid A B hA hB =
      affineSignedMatroid ℝ embracingAffineVal (embracingAffineGround A B)
        (embracingAffineGround_finite hA hB) := rfl

private lemma embracingAffineMatroid_affineSpan_eq_top {d : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hspan : affineSpan ℝ A = ⊤) :
    affineSpan ℝ (embracingAffineVal '' embracingAffineGround A B) = ⊤ :=
  top_unique (hspan ▸ affineSpan_mono ℝ fun a ha ↦
    ⟨some a, Set.mem_insert_of_mem none (Set.mem_image_of_mem some (Or.inl ha)), rfl⟩)

/-- Whenever `A` affinely spans `EuclideanSpace ℝ (Fin d)`, `embracingAffineMatroid A B hA hB`
has rank `d + 1`. -/
theorem embracingAffineMatroid_rank {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : A.Finite) (hB : B.Finite) (hspan : affineSpan ℝ A = ⊤) :
    (embracingAffineMatroid A B hA hB).toMatroid.rank = d + 1 := by
  rw [embracingAffineMatroid_def, affineSignedMatroid_rank_eq (embracingAffineGround_finite hA hB)
    (embracingAffineMatroid_affineSpan_eq_top hspan), finrank_euclideanSpace_fin]

/-- A subset `some '' S` is a `none`-embracing basis of `embracingAffineMatroid A B hA hB` iff
`S ⊆ A ∪ B` and `S` is a `0`-embracing `d`-simplex. -/
theorem embracingAffineMatroid_isEmbracing_some_iff {d : ℕ}
    {A B S : Set (EuclideanSpace ℝ (Fin d))} (hA : A.Finite) (hB : B.Finite)
    (hspan : affineSpan ℝ A = ⊤) :
    IsEmbracing (embracingAffineMatroid A B hA hB) none (some '' S) ↔
      S ⊆ A ∪ B ∧ IsZeroEmbracingSimplex S := by
  have hinj : Function.Injective (@Option.some (EuclideanSpace ℝ (Fin d))) :=
    fun _ _ ↦ Option.some.inj
  rw [embracingAffineMatroid_def,
    affineSignedMatroid_isEmbracing_iff (embracingAffineGround_finite hA hB),
    affineSignedMatroid_isBase_iff (embracingAffineGround_finite hA hB)
      (embracingAffineMatroid_affineSpan_eq_top hspan),
    finrank_euclideanSpace_fin]
  have hnone_mem : none ∈ embracingAffineGround A B \ some '' S :=
    ⟨Set.mem_insert none _, fun ⟨_, _, h⟩ ↦ Option.some_ne_none _ h⟩
  have hval_img : embracingAffineVal '' (some '' S) = S := by
    rw [← Set.image_comp]; simp [Function.comp_def]
  have hsub_iff : some '' S ⊆ embracingAffineGround A B ↔ S ⊆ A ∪ B := by
    refine ⟨fun h x hx ↦ ?_, fun h ↦ (Set.image_mono h).trans (Set.subset_insert none _)⟩
    rcases h (Set.mem_image_of_mem some hx) with h0 | ⟨y, hy, heq⟩
    · exact (Option.some_ne_none _ h0).elim
    · exact hinj heq ▸ hy
  let e : S ≃ some '' S := Equiv.Set.image some S hinj
  have hcomp : (fun y : some '' S ↦ embracingAffineVal y.1) ∘ e = fun x : S ↦ id x.1 := by
    ext ⟨x, hx⟩; rfl
  have hind_iff : AffineIndepOn ℝ embracingAffineVal (some '' S) ↔ AffineIndepOn ℝ id S :=
    (affineIndependent_equiv' e hcomp).symm
  have hcard_eq : (some '' S).ncard = S.ncard := Set.ncard_image_of_injective S hinj
  rw [hval_img, embracingAffineVal_none, hsub_iff, hind_iff, hcard_eq]
  exact ⟨fun ⟨⟨hSAB, hind, hncard⟩, _, h0⟩ ↦ ⟨hSAB, (hA.union hB).subset hSAB, hind, hncard, h0⟩,
    fun ⟨hSAB, _, hind, hncard, h0⟩ ↦ ⟨⟨hSAB, hind, hncard⟩, hnone_mem, h0⟩⟩

/-- Transporting a `none`-embracing exchange sequence in `embracingAffineMatroid A B hA hB` along
`Option.some ⁻¹'` produces a `0`-embracing exchange sequence in `EuclideanSpace ℝ (Fin d)`. -/
theorem embracingAffineMatroid_isZeroEmbracingExchangeSeq_of_seq {d : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hA : A.Finite) (hB : B.Finite)
    (hspan : affineSpan ℝ A = ⊤) {q : ℕ}
    {T : Fin (q + 1) → Set (Option (EuclideanSpace ℝ (Fin d)))}
    (hT : IsEmbracingExchangeSeq (embracingAffineMatroid A B hA hB) none
      (some '' A) (some '' B) T) :
    IsZeroEmbracingExchangeSeq A B (fun i ↦ Option.some ⁻¹' T i) := by
  rw [isEmbracingExchangeSeq_iff] at hT
  have hinj : Function.Injective (@Option.some (EuclideanSpace ℝ (Fin d))) :=
    fun _ _ ↦ Option.some.inj
  have hpre (i : Fin (q + 1)) : some '' (Option.some ⁻¹' T i) = T i := by
    have hemb := hT.2.2.1 i
    ext x; simp only [Set.mem_image, Set.mem_preimage]
    refine ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ?_⟩
    rcases hemb.isBase.subset_ground hx with rfl | ⟨y, _, rfl⟩
    · exact (hemb.mem_ground_sdiff.2 hx).elim
    · exact ⟨y, hx, rfl⟩
  refine ⟨by dsimp only; rw [hT.1, Set.preimage_image_eq A hinj],
    by dsimp only; rw [hT.2.1, Set.preimage_image_eq B hinj], fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp only; have hemb := hT.2.2.1 i; rw [← hpre i] at hemb
    exact (embracingAffineMatroid_isEmbracing_some_iff hA hB hspan).mp hemb
  · dsimp only
    have hsymm : symmDiff (T i.castSucc) (T i.succ) =
        some '' symmDiff (Option.some ⁻¹' T i.castSucc) (Option.some ⁻¹' T i.succ) := by
      nth_rw 1 [← hpre i.castSucc]; nth_rw 1 [← hpre i.succ]
      exact (Set.image_symmDiff hinj _ _).symm
    have hstep := hT.2.2.2 i
    rwa [hsymm, Set.ncard_image_of_injective _ hinj] at hstep

/-- **Oriented-matroid reduction (Section 1.2)**: `EmbracingExchangeConjecture.{0}` implies
`ZeroEmbracingSimplexConjecture`. -/
theorem orientedMatroid_embracingExchangeConjecture_imp_zeroEmbracingSimplexConjecture :
    EmbracingExchangeConjecture.{0} → ZeroEmbracingSimplexConjecture := by
  intro hConj d A B hA hB
  rw [embracingExchangeConjecture_iff] at hConj
  let M := embracingAffineMatroid A B hA.finite hB.finite
  have hspan := hA.affineSpan_eq_top
  have hMA : IsEmbracing M none (some '' A) :=
    (embracingAffineMatroid_isEmbracing_some_iff hA.finite hB.finite hspan).mpr
      ⟨Set.subset_union_left, hA⟩
  have hMB : IsEmbracing M none (some '' B) :=
    (embracingAffineMatroid_isEmbracing_some_iff hA.finite hB.finite hspan).mpr
      ⟨Set.subset_union_right, hB⟩
  have hdist := hConj (Option (EuclideanSpace ℝ (Fin d))) M none (some '' A) (some '' B) hMA hMB
  rw [embracingAffineMatroid_rank hA.finite hB.finite hspan] at hdist
  obtain ⟨q, T, hq, hT⟩ := (embracingExchangeDist_le_iff_exists (d + 1)).mp hdist
  exact (zeroEmbracingExchangeDist_le_of_isZeroEmbracingExchangeSeq
    (embracingAffineMatroid_isZeroEmbracingExchangeSeq_of_seq hA.finite hB.finite hspan hT)).trans
    (Nat.cast_le.mpr hq)

end AffineReduction

/-! ### 2. General Signed-Matroid Lower Bound for Disjoint Bases (Section 2) -/

section DisjointLowerBound

variable {α : Type*} {M : SignedMatroid α} {e : α} {A B : Set α}

/-- Any `e`-embracing exchange sequence of length `q` transforming `A` into `B` satisfies
`(A \ B).ncard ≤ q`. -/
theorem isEmbracingExchangeSeq_ncard_sdiff_le {q : ℕ} {T : Fin (q + 1) → Set α}
    (hT : IsEmbracingExchangeSeq M e A B T) : (A \ B).ncard ≤ q := by
  rw [isEmbracingExchangeSeq_iff] at hT
  have hAfin : A.Finite := M.finite_ground.subset (hT.1 ▸ (hT.2.2.1 0).isBase.subset_ground)
  have hstep : ∀ k : ℕ, (hk : k ≤ q) → (A \ T ⟨k, Nat.lt_succ_of_le hk⟩).ncard ≤ k := by
    intro k hk; induction k with
    | zero => rw [show T ⟨0, Nat.lt_succ_of_le hk⟩ = A from hT.1, Set.sdiff_self, Set.ncard_empty]
    | succ m ih =>
      have hm : m ≤ q := Nat.le_of_lt hk
      obtain ⟨x, _, y, _, h_eq⟩ := (symmDiff_ncard_eq_two_iff_exists_exchange
        (hT.2.2.1 ⟨m, Nat.lt_succ_of_le hm⟩).isBase
        (hT.2.2.1 ⟨m + 1, Nat.lt_succ_of_le hk⟩).isBase).mp
        (by simpa using hT.2.2.2 ⟨m, hk⟩)
      have hsub : A \ T ⟨m + 1, Nat.lt_succ_of_le hk⟩ ⊆
          insert x (A \ T ⟨m, Nat.lt_succ_of_le hm⟩) := by
        intro z hz; by_cases hzx : z = x
        · exact hzx ▸ Set.mem_insert _ _
        · refine Set.mem_insert_of_mem _ ⟨hz.1, fun hzm ↦ hz.2 ?_⟩
          rw [h_eq]; exact Set.mem_insert_of_mem _ ⟨hzm, hzx⟩
      have h_ih := ih hm
      exact (Set.ncard_le_ncard hsub (hAfin.sdiff.insert x)).trans
        ((Set.ncard_insert_le _ _).trans (by omega))
  have hlast : T ⟨q, Nat.lt_succ_of_le le_rfl⟩ = B := hT.2.1
  simpa [hlast] using hstep q le_rfl

/-- If `A` and `B` are disjoint, then `M.toMatroid.rank ≤ embracingExchangeDist M e A B`. -/
theorem embracingExchangeDist_ge_rank_of_disjoint (M : SignedMatroid α) (e : α)
    {A B : Set α} (hdisj : Disjoint A B) :
    (M.toMatroid.rank : ℕ∞) ≤ embracingExchangeDist M e A B := by
  rw [embracingExchangeDist_def]; refine le_sInf ?_
  rintro x ⟨q, T, rfl, hT⟩
  have hT' := isEmbracingExchangeSeq_iff.mp hT
  have hrank : M.toMatroid.rank = A.ncard := by rw [← hT'.1, (hT'.2.2.1 0).isBase.ncard_eq_rank]
  have hsdiff : (A \ B).ncard ≤ q := isEmbracingExchangeSeq_ncard_sdiff_le hT
  rw [hdisj.sdiff_eq_left, ← hrank] at hsdiff; exact Nat.cast_le.mpr hsdiff

/-- If `A` and `B` are disjoint and `embracingExchangeDist M e A B ≤ M.toMatroid.rank`, then there
exists a strictly monotone `e`-embracing exchange sequence from `A` to `B` of length
`M.toMatroid.rank`. -/
theorem exists_strictlyMonotone_of_embracingExchangeDist_le {M : SignedMatroid α} {e : α}
    {A B : Set α} (hdisj : Disjoint A B)
    (hle : embracingExchangeDist M e A B ≤ M.toMatroid.rank) :
    ∃ T : Fin (M.toMatroid.rank + 1) → Set α, IsStrictlyMonotoneEmbracingSeq M e A B T := by
  obtain ⟨q, T, hq_le, hT⟩ := (embracingExchangeDist_le_iff_exists M.toMatroid.rank).mp hle
  have hT' := isEmbracingExchangeSeq_iff.mp hT
  have hrank : M.toMatroid.rank = A.ncard := by rw [← hT'.1, (hT'.2.2.1 0).isBase.ncard_eq_rank]
  have hsdiff_eq : (A \ B).ncard = M.toMatroid.rank := by rw [hdisj.sdiff_eq_left, hrank]
  have hq_ge : M.toMatroid.rank ≤ q := hsdiff_eq ▸ isEmbracingExchangeSeq_ncard_sdiff_le hT
  have hq_eq : q = M.toMatroid.rank := le_antisymm hq_le hq_ge
  subst hq_eq; exact ⟨T, isStrictlyMonotoneEmbracingSeq_iff.mpr ⟨hT, hsdiff_eq.symm⟩⟩

/-- For disjoint `e`-embracing bases `A` and `B`, `EmbracingExchangeConjecture` implies that
`embracingExchangeDist M e A B = M.toMatroid.rank` and that a strictly monotone `e`-embracing
exchange sequence of length `M.toMatroid.rank` exists. -/
theorem embracingExchangeConjecture_exists_strictlyMonotone_of_disjoint.{u}
    {α : Type u} (hConj : EmbracingExchangeConjecture.{u}) {M : SignedMatroid α} {e : α}
    {A B : Set α} (hA : IsEmbracing M e A) (hB : IsEmbracing M e B) (hdisj : Disjoint A B) :
    embracingExchangeDist M e A B = M.toMatroid.rank ∧
      ∃ T : Fin (M.toMatroid.rank + 1) → Set α, IsStrictlyMonotoneEmbracingSeq M e A B T := by
  rw [embracingExchangeConjecture_iff] at hConj
  have hle := hConj α M e A B hA hB
  exact ⟨le_antisymm hle (embracingExchangeDist_ge_rank_of_disjoint M e hdisj),
    exists_strictlyMonotone_of_embracingExchangeDist_le hdisj hle⟩

end DisjointLowerBound

end Papers.arxiv_2511_14526

