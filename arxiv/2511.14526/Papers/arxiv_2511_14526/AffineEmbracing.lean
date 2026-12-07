module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi and Benedek Nádor, "A note on embracing exchange sequences in oriented matroids",
arXiv:2511.14526v2, https://arxiv.org/abs/2511.14526v2. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Zero-Embracing Simplices, Conjecture 1.1, and Low-Dimensional Cases

Formalization of the geometric `0`-embracing set and `d`-simplex definitions, the `0`-embracing
exchange distance, Conjecture 1.1 (Caoduro–Khodamoradi–Paat–Shepherd), unconditional `d = 0, 1`
verifications, and concrete `d = 2` positive and negative witnesses from Section 1 of Bérczi and
Nádor (*A note on embracing exchange sequences in oriented matroids*, arXiv:2511.14526v2).

## Main declarations

- `Papers.arxiv_2511_14526.IsZeroEmbracingSet`,
  `Papers.arxiv_2511_14526.IsZeroEmbracingSimplex`,
  `Papers.arxiv_2511_14526.IsZeroEmbracingSetExchangeSeq`,
  `Papers.arxiv_2511_14526.zeroEmbracingSetExchangeDist`,
  `Papers.arxiv_2511_14526.IsZeroEmbracingExchangeSeq`,
  `Papers.arxiv_2511_14526.zeroEmbracingExchangeDist`: geometric `0`-embracing definitions and
  metric API (`_def`, `_iff`, `_refl`, `_symm`, `_self`, `_le_iff_exists`,
  `sdiff_ncard_eq_one_iff_exists_exchange`, `zeroEmbracingSetExchangeDist_eq_top_of_ncard_ne`).
- `Papers.arxiv_2511_14526.ZeroEmbracingSimplexConjectureAt`,
  `Papers.arxiv_2511_14526.ZeroEmbracingSimplexConjecture`: Conjecture 1.1.
- `Papers.arxiv_2511_14526.zeroEmbracingSimplexConjectureAt_zero`,
  `Papers.arxiv_2511_14526.zeroEmbracingSimplexConjectureAt_one`: unconditional `d = 0` and
  `d = 1` verifications.
- `Papers.arxiv_2511_14526.witnessSimplexA`, `Papers.arxiv_2511_14526.witnessSimplexB`,
  `Papers.arxiv_2511_14526.witnessSimplexSeq`,
  `Papers.arxiv_2511_14526.witnessSimplex_dist_le`,
  `Papers.arxiv_2511_14526.nonEmbracingPlaneWitness`,
  `Papers.arxiv_2511_14526.collinearZeroEmbracingWitness`,
  `Papers.arxiv_2511_14526.unequalCardZeroEmbracingSetWitness`: planar `d = 2` positive and
  negative witnesses.

## Source correspondence

Source file `simplex.tex`, Section 1 (lines 190–200; Conjecture 1.1, lines 196–198).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_14526

open Set Function

private lemma symmDiff_insert_insert_ncard {α : Type*} {a b : α} {S : Set α}
    (hab : a ≠ b) (ha : a ∉ S) (hb : b ∉ S) :
    (symmDiff (insert a S) (insert b S)).ncard = 2 := by
  have heq : symmDiff (insert a S) (insert b S) = {a, b} := by
    ext z; simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨rfl | hz, hnb⟩ | ⟨rfl | hz, hna⟩) <;>
        first | exact Or.inl rfl | exact Or.inr rfl | exact (hnb (Or.inr hz)).elim |
          exact (hna (Or.inr hz)).elim
    · rintro (rfl | rfl)
      · exact Or.inl ⟨Or.inl rfl, fun h ↦ h.elim hab ha⟩
      · exact Or.inr ⟨Or.inl rfl, fun h ↦ h.elim (Ne.symm hab) hb⟩
  rw [heq, Set.ncard_pair hab]

/-! ### 1. Zero-Embracing Sets, Simplices, Exchange Distance, and Conjecture 1.1 -/

section ZeroEmbracingDefs

/-- A subset `A` of `EuclideanSpace ℝ (Fin d)` is **`0`-embracing** if `0 ∈ convexHull ℝ A`. -/
@[expose, nolint defsWithUnderscore]
def IsZeroEmbracingSet {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ A

/-- Unfolded definition of `IsZeroEmbracingSet`. -/
theorem isZeroEmbracingSet_def {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsZeroEmbracingSet A = ((0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ A) := rfl

@[simp, grind =] theorem isZeroEmbracingSet_iff {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} :
    IsZeroEmbracingSet A ↔ (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ A := Iff.rfl

/-- A subset `A` of `EuclideanSpace ℝ (Fin d)` is a **`0`-embracing `d`-simplex** if it is
finite, affinely independent, has cardinality `d + 1`, and contains `0` in its convex hull. -/
@[expose, nolint defsWithUnderscore]
def IsZeroEmbracingSimplex {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  A.Finite ∧ AffineIndepOn ℝ id A ∧ A.ncard = d + 1 ∧
    (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ A

/-- Unfolded definition of `IsZeroEmbracingSimplex`. -/
theorem isZeroEmbracingSimplex_def {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsZeroEmbracingSimplex A = (A.Finite ∧ AffineIndepOn ℝ id A ∧ A.ncard = d + 1 ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ A) := rfl

@[simp, grind =] theorem isZeroEmbracingSimplex_iff {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} :
    IsZeroEmbracingSimplex A ↔ A.Finite ∧ AffineIndepOn ℝ id A ∧ A.ncard = d + 1 ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ A := Iff.rfl

/-- A `0`-embracing `d`-simplex is finite. -/
theorem IsZeroEmbracingSimplex.finite {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsZeroEmbracingSimplex A) : A.Finite := hA.1

/-- The vertices of a `0`-embracing `d`-simplex are affinely independent. -/
theorem IsZeroEmbracingSimplex.affineIndepOn {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsZeroEmbracingSimplex A) : AffineIndepOn ℝ id A := hA.2.1

/-- A `0`-embracing `d`-simplex in `ℝ^d` has cardinality `d + 1`. -/
theorem IsZeroEmbracingSimplex.ncard_eq {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsZeroEmbracingSimplex A) : A.ncard = d + 1 := hA.2.2.1

/-- A `0`-embracing `d`-simplex is a `0`-embracing set. -/
theorem IsZeroEmbracingSimplex.isZeroEmbracingSet {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsZeroEmbracingSimplex A) : IsZeroEmbracingSet A := hA.2.2.2

/-- Every `0`-embracing `d`-simplex is nonempty. -/
theorem IsZeroEmbracingSimplex.nonempty {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsZeroEmbracingSimplex A) : A.Nonempty := by
  rw [← Set.ncard_pos hA.finite, hA.ncard_eq]; exact Nat.succ_pos d

/-- Every `0`-embracing `d`-simplex in `EuclideanSpace ℝ (Fin d)` spans the whole space affinely. -/
theorem IsZeroEmbracingSimplex.affineSpan_eq_top {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsZeroEmbracingSimplex A) : affineSpan ℝ A = ⊤ := by
  classical
  have : Fintype A := hA.finite.fintype
  have hcard : Fintype.card A = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1 := by
    rw [finrank_euclideanSpace_fin, Fintype.card_eq_nat_card, Nat.card_coe_set_eq, hA.ncard_eq]
  have htop :=
    (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one hA.affineIndepOn).mpr hcard
  rwa [show Set.range (fun x : A ↦ id x.1) = A from by ext; simp] at htop

/-- The convex hull of a `0`-embracing `d`-simplex is a convex polytope. -/
theorem IsZeroEmbracingSimplex.isPolytope {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsZeroEmbracingSimplex A) : Convex.IsPolytope (convexHull ℝ A) := by
  classical
  exact (Convex.isPolytope_iff).mpr ⟨hA.finite.toFinset, by rw [hA.finite.coe_toFinset]⟩

/-- The convex hull of a `0`-embracing `d`-simplex in `ℝ^d` has affine dimension `d`. -/
theorem IsZeroEmbracingSimplex.affineDim_convexHull {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsZeroEmbracingSimplex A) : Convex.affineDim (convexHull ℝ A) = d := by
  rw [Convex.affineDim_eq_finrank_direction_affineSpan, affineSpan_convexHull,
    hA.affineSpan_eq_top, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]

/-- A **`0`-embracing set-exchange sequence** of length `q` from `A` to `B` is a sequence
`T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))` of `0`-embracing sets in `A ∪ B` from `A` to
`B` where each step replaces one point of `T i.castSucc` with one point from
`(A ∪ B) \ T i.castSucc` (equivalently, `|(T i.castSucc) \ (T i.succ)| = 1` and
`|(T i.succ) \ (T i.castSucc)| = 1`). -/
@[expose, nolint defsWithUnderscore]
def IsZeroEmbracingSetExchangeSeq {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d))) {q : ℕ}
    (T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  T 0 = A ∧ T (Fin.last q) = B ∧
    (∀ i : Fin (q + 1), T i ⊆ A ∪ B ∧ IsZeroEmbracingSet (T i)) ∧
    ∀ i : Fin q,
      (T i.castSucc \ T i.succ).ncard = 1 ∧ (T i.succ \ T i.castSucc).ncard = 1

/-- Unfolded definition of `IsZeroEmbracingSetExchangeSeq`. -/
theorem isZeroEmbracingSetExchangeSeq_def {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d))) {q : ℕ}
    (T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))) :
    IsZeroEmbracingSetExchangeSeq A B T = (T 0 = A ∧ T (Fin.last q) = B ∧
      (∀ i : Fin (q + 1), T i ⊆ A ∪ B ∧ IsZeroEmbracingSet (T i)) ∧
      ∀ i : Fin q,
        (T i.castSucc \ T i.succ).ncard = 1 ∧ (T i.succ \ T i.castSucc).ncard = 1) := rfl

@[simp, grind =] theorem isZeroEmbracingSetExchangeSeq_iff {d : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin d))} {q : ℕ}
    {T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))} :
    IsZeroEmbracingSetExchangeSeq A B T ↔ T 0 = A ∧ T (Fin.last q) = B ∧
      (∀ i : Fin (q + 1), T i ⊆ A ∪ B ∧ IsZeroEmbracingSet (T i)) ∧
      ∀ i : Fin q,
        (T i.castSucc \ T i.succ).ncard = 1 ∧ (T i.succ \ T i.castSucc).ncard = 1 := Iff.rfl

/-- Every `0`-embracing set `A` admits a length-`0` set-exchange sequence to itself. -/
theorem isZeroEmbracingSetExchangeSeq_refl {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsZeroEmbracingSet A) :
    IsZeroEmbracingSetExchangeSeq A A (fun _ : Fin (0 + 1) ↦ A) :=
  ⟨rfl, rfl, fun _ ↦ ⟨Set.subset_union_left, hA⟩, fun i ↦ Fin.elim0 i⟩

/-- Reversing a `0`-embracing set-exchange sequence from `A` to `B` yields one from `B` to `A`. -/
theorem isZeroEmbracingSetExchangeSeq_symm {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    {q : ℕ} {T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsZeroEmbracingSetExchangeSeq A B T) :
    IsZeroEmbracingSetExchangeSeq B A (fun i ↦ T i.rev) := by
  refine ⟨by simpa using hT.2.1, by simpa using hT.1,
    fun i ↦ Set.union_comm A B ▸ hT.2.2.1 i.rev, fun i ↦ ?_⟩
  have hcast : i.castSucc.rev = i.rev.succ := Fin.ext (by simp; omega)
  have hsucc : i.succ.rev = i.rev.castSucc := Fin.ext (by simp)
  dsimp only; rw [hcast, hsucc]
  exact (hT.2.2.2 i.rev).symm

/-- Two sets `U` and `V` satisfy `|U \ V| = 1` and `|V \ U| = 1` iff `V` is obtained from `U` by
replacing one point `a ∈ U` with one point `b ∉ U`. -/
theorem sdiff_ncard_eq_one_iff_exists_exchange {α : Type*} {U V : Set α} :
    ((U \ V).ncard = 1 ∧ (V \ U).ncard = 1) ↔
      ∃ a ∈ U, ∃ b ∉ U, V = insert b (U \ {a}) := by
  constructor
  · rintro ⟨hUV, hVU⟩
    rw [Set.ncard_eq_one] at hUV hVU
    obtain ⟨a, ha⟩ := hUV
    obtain ⟨b, hb⟩ := hVU
    have hamem : a ∈ U \ V := ha ▸ Set.mem_singleton a
    have hbmem : b ∈ V \ U := hb ▸ Set.mem_singleton b
    refine ⟨a, hamem.1, b, hbmem.2, ?_⟩
    have hab : a ≠ b := fun h ↦ hbmem.2 (h ▸ hamem.1)
    ext z
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    by_cases hzb : z = b
    · simp [hzb, hbmem.1]
    · by_cases hza : z = a
      · subst hza; simp [hamem.2, hab]
      · constructor
        · intro hzV
          refine Or.inr ⟨?_, hza⟩
          by_contra hzU
          have hzVU : z ∈ V \ U := ⟨hzV, hzU⟩
          rw [hb, Set.mem_singleton_iff] at hzVU
          exact hzb hzVU
        · rintro (rfl | ⟨hzU, -⟩)
          · exact (hzb rfl).elim
          · by_contra hzV
            have hzUV : z ∈ U \ V := ⟨hzU, hzV⟩
            rw [ha, Set.mem_singleton_iff] at hzUV
            exact hza hzUV
  · rintro ⟨a, haU, b, hbU, rfl⟩
    have hab : a ≠ b := fun h ↦ hbU (h ▸ haU)
    have hUV : U \ insert b (U \ {a}) = {a} := by
      ext z
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hzU, hnz⟩
        by_contra hza
        exact hnz (Or.inr ⟨hzU, hza⟩)
      · rintro rfl
        exact ⟨haU, fun h ↦ h.elim hab fun h' ↦ h'.2 rfl⟩
    have hVU : insert b (U \ {a}) \ U = {b} := by
      ext z
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | ⟨hzU, -⟩, hzU'⟩
        · rfl
        · exact (hzU' hzU).elim
      · rintro rfl
        exact ⟨Or.inl rfl, hbU⟩
    rw [hUV, hVU, Set.ncard_singleton, Set.ncard_singleton]
    exact ⟨rfl, rfl⟩

/-- Every step of a `0`-embracing set-exchange sequence replaces one point `a ∈ T i.castSucc` with
one point `b ∈ (A ∪ B) \ T i.castSucc`. -/
theorem IsZeroEmbracingSetExchangeSeq.exists_exchange_step {d : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin d))} {q : ℕ}
    {T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsZeroEmbracingSetExchangeSeq A B T) (i : Fin q) :
    ∃ a ∈ T i.castSucc, ∃ b ∈ (A ∪ B) \ T i.castSucc,
      T i.succ = insert b (T i.castSucc \ {a}) := by
  obtain ⟨a, ha, b, hb, hEq⟩ := sdiff_ncard_eq_one_iff_exists_exchange.mp (hT.2.2.2 i)
  have hbAB : b ∈ A ∪ B := (hT.2.2.1 i.succ).1 (hEq ▸ Set.mem_insert _ _)
  exact ⟨a, ha, b, ⟨hbAB, hb⟩, hEq⟩

/-- Along a `0`-embracing set-exchange sequence starting at a finite set `A`, every intermediate set
is finite and has the same cardinality as `A`. -/
theorem IsZeroEmbracingSetExchangeSeq.finite_and_ncard_eq {d : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin d))} {q : ℕ}
    {T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsZeroEmbracingSetExchangeSeq A B T) (hA : A.Finite) (i : Fin (q + 1)) :
    (T i).Finite ∧ (T i).ncard = A.ncard := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero =>
    have h0 : (⟨0, hk⟩ : Fin (q + 1)) = 0 := Fin.ext rfl
    rw [h0, hT.1]
    exact ⟨hA, rfl⟩
  | succ k ih =>
    have hk' : k < q := Nat.lt_of_succ_lt_succ hk
    let j : Fin q := ⟨k, hk'⟩
    have hj_cast : (⟨k, Nat.lt_succ_of_lt hk'⟩ : Fin (q + 1)) = j.castSucc := Fin.ext rfl
    have hj_succ : (⟨k + 1, hk⟩ : Fin (q + 1)) = j.succ := Fin.ext rfl
    obtain ⟨hfin, hcard⟩ := hj_cast ▸ ih (Nat.lt_succ_of_lt hk')
    obtain ⟨a, ha, b, ⟨-, hb⟩, hEq⟩ := hT.exists_exchange_step j
    rw [hj_succ, hEq]
    have hdiff_fin : (T j.castSucc \ {a}).Finite := hfin.sdiff
    have ha_notMem : a ∉ T j.castSucc \ {a} := fun h ↦ h.2 rfl
    have hdiff_card : (T j.castSucc \ {a}).ncard + 1 = (T j.castSucc).ncard := by
      rw [← Set.ncard_insert_of_notMem ha_notMem hdiff_fin,
        Set.insert_sdiff_singleton, Set.insert_eq_of_mem ha]
    have hb_diff : b ∉ T j.castSucc \ {a} := fun h ↦ hb h.1
    refine ⟨hdiff_fin.insert b, ?_⟩
    rw [Set.ncard_insert_of_notMem hb_diff hdiff_fin, hdiff_card, hcard]

/-- The **`0`-embracing set-exchange distance** between `A` and `B` in
`EuclideanSpace ℝ (Fin d)`, valued in `ℕ∞`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def zeroEmbracingSetExchangeDist {d : ℕ}
    (A B : Set (EuclideanSpace ℝ (Fin d))) : ℕ∞ :=
  sInf {x : ℕ∞ | ∃ (q : ℕ) (T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))),
    (q : ℕ∞) = x ∧ IsZeroEmbracingSetExchangeSeq A B T}

/-- Unfolded definition of `zeroEmbracingSetExchangeDist`. -/
theorem zeroEmbracingSetExchangeDist_def {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d))) :
    zeroEmbracingSetExchangeDist A B = sInf {x : ℕ∞ | ∃ (q : ℕ)
      (T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))),
        (q : ℕ∞) = x ∧ IsZeroEmbracingSetExchangeSeq A B T} := rfl

/-- Any witnessing `0`-embracing set-exchange sequence bounds `zeroEmbracingSetExchangeDist`. -/
theorem zeroEmbracingSetExchangeDist_le_of_isZeroEmbracingSetExchangeSeq {d : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin d))} {q : ℕ}
    {T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsZeroEmbracingSetExchangeSeq A B T) : zeroEmbracingSetExchangeDist A B ≤ q :=
  sInf_le ⟨q, T, rfl, hT⟩

/-- Self-distance of a `0`-embracing set is `0`. -/
theorem zeroEmbracingSetExchangeDist_self {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsZeroEmbracingSet A) : zeroEmbracingSetExchangeDist A A = 0 :=
  le_antisymm (zeroEmbracingSetExchangeDist_le_of_isZeroEmbracingSetExchangeSeq
    (isZeroEmbracingSetExchangeSeq_refl hA)) zero_le

/-- Symmetry of `zeroEmbracingSetExchangeDist`. -/
theorem zeroEmbracingSetExchangeDist_symm {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d))) :
    zeroEmbracingSetExchangeDist A B = zeroEmbracingSetExchangeDist B A :=
  le_antisymm
    (le_sInf fun _ ⟨_, _, hq, hT⟩ ↦
      hq ▸ zeroEmbracingSetExchangeDist_le_of_isZeroEmbracingSetExchangeSeq
        (isZeroEmbracingSetExchangeSeq_symm hT))
    (le_sInf fun _ ⟨_, _, hq, hT⟩ ↦
      hq ▸ zeroEmbracingSetExchangeDist_le_of_isZeroEmbracingSetExchangeSeq
        (isZeroEmbracingSetExchangeSeq_symm hT))

/-- If `A` is finite and `A.ncard ≠ B.ncard`, no `0`-embracing set-exchange sequence connects `A`
to `B`, so `zeroEmbracingSetExchangeDist A B = ⊤`. -/
theorem zeroEmbracingSetExchangeDist_eq_top_of_ncard_ne {d : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hA : A.Finite) (hne : A.ncard ≠ B.ncard) :
    zeroEmbracingSetExchangeDist A B = ⊤ := by
  rw [zeroEmbracingSetExchangeDist_def]
  have hempty : {x : ℕ∞ | ∃ (q : ℕ) (T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))),
      (q : ℕ∞) = x ∧ IsZeroEmbracingSetExchangeSeq A B T} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨q, T, -, hT⟩
    have hlast := (hT.finite_and_ncard_eq hA (Fin.last q)).2
    rw [hT.2.1] at hlast
    exact hne hlast.symm
  rw [hempty, sInf_empty]

/-- Finite upper bound characterization of `zeroEmbracingSetExchangeDist`. -/
theorem zeroEmbracingSetExchangeDist_le_iff_exists {d : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin d))} (k : ℕ) :
    zeroEmbracingSetExchangeDist A B ≤ k ↔ ∃ (q : ℕ)
      (T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))),
        q ≤ k ∧ IsZeroEmbracingSetExchangeSeq A B T := by
  constructor
  · intro hle
    let S : Set ℕ∞ := {x : ℕ∞ | ∃ (q : ℕ) (T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))),
      (q : ℕ∞) = x ∧ IsZeroEmbracingSetExchangeSeq A B T}
    have hSne : S.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have htop : zeroEmbracingSetExchangeDist A B = (⊤ : ℕ∞) := by
        rw [zeroEmbracingSetExchangeDist_def]; change sInf S = ⊤; rw [hempty, sInf_empty]
      exact (ENat.natCast_lt_top k).not_ge (htop ▸ hle)
    obtain ⟨q, T, hq, hT⟩ := csInf_mem hSne
    exact ⟨q, T, Nat.cast_le.mp (hq.trans_le hle), hT⟩
  · rintro ⟨q, T, hqk, hT⟩
    exact (zeroEmbracingSetExchangeDist_le_of_isZeroEmbracingSetExchangeSeq hT).trans
      (Nat.cast_le.mpr hqk)

private lemma sdiff_ncard_eq_one_of_symmDiff_eq_two {α : Type*} {U V : Set α}
    (hU : U.Finite) (hV : V.Finite) (hcard : U.ncard = V.ncard)
    (hsd : (symmDiff U V).ncard = 2) :
    (U \ V).ncard = 1 ∧ (V \ U).ncard = 1 := by
  have hdisj1 : Disjoint (U ∩ V) (U \ V) := Set.disjoint_left.mpr fun _ hx hy ↦ hy.2 hx.2
  have hdisj2 : Disjoint (U ∩ V) (V \ U) := Set.disjoint_left.mpr fun _ hx hy ↦ hy.2 hx.1
  have hU_eq : (U ∩ V).ncard + (U \ V).ncard = U.ncard := by
    rw [← Set.ncard_union_eq hdisj1 (hU.inter_of_left V) hU.sdiff, Set.inter_union_sdiff]
  have hV_eq : (U ∩ V).ncard + (V \ U).ncard = V.ncard := by
    rw [← Set.ncard_union_eq hdisj2 (hU.inter_of_left V) hV.sdiff, Set.inter_comm U V,
      Set.inter_union_sdiff]
  have hsymm : (U \ V).ncard + (V \ U).ncard = (symmDiff U V).ncard := by
    rw [← Set.ncard_union_eq disjoint_sdiff_sdiff hU.sdiff hV.sdiff]
    rfl
  omega

/-- A **`0`-embracing exchange sequence** of length `q` from `A` to `B` is a sequence
`T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))` of `0`-embracing `d`-simplices in `A ∪ B` from
`A` to `B` with consecutive symmetric differences of cardinality `2`. -/
@[expose, nolint defsWithUnderscore]
def IsZeroEmbracingExchangeSeq {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d))) {q : ℕ}
    (T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  T 0 = A ∧ T (Fin.last q) = B ∧
    (∀ i : Fin (q + 1), T i ⊆ A ∪ B ∧ IsZeroEmbracingSimplex (T i)) ∧
    ∀ i : Fin q, (symmDiff (T i.castSucc) (T i.succ)).ncard = 2

/-- Every `0`-embracing simplex exchange sequence is in particular a `0`-embracing set-exchange
sequence. -/
theorem IsZeroEmbracingExchangeSeq.isZeroEmbracingSetExchangeSeq {d : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin d))} {q : ℕ}
    {T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsZeroEmbracingExchangeSeq A B T) :
    IsZeroEmbracingSetExchangeSeq A B T := by
  refine ⟨hT.1, hT.2.1, fun i ↦ ⟨(hT.2.2.1 i).1, (hT.2.2.1 i).2.isZeroEmbracingSet⟩, fun i ↦ ?_⟩
  have hU := (hT.2.2.1 i.castSucc).2
  have hV := (hT.2.2.1 i.succ).2
  exact sdiff_ncard_eq_one_of_symmDiff_eq_two hU.finite hV.finite
    (hU.ncard_eq.trans hV.ncard_eq.symm) (hT.2.2.2 i)

/-- Unfolded definition of `IsZeroEmbracingExchangeSeq`. -/
theorem isZeroEmbracingExchangeSeq_def {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d))) {q : ℕ}
    (T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))) :
    IsZeroEmbracingExchangeSeq A B T = (T 0 = A ∧ T (Fin.last q) = B ∧
      (∀ i : Fin (q + 1), T i ⊆ A ∪ B ∧ IsZeroEmbracingSimplex (T i)) ∧
      ∀ i : Fin q, (symmDiff (T i.castSucc) (T i.succ)).ncard = 2) := rfl

@[simp, grind =] theorem isZeroEmbracingExchangeSeq_iff {d : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin d))} {q : ℕ}
    {T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))} :
    IsZeroEmbracingExchangeSeq A B T ↔ T 0 = A ∧ T (Fin.last q) = B ∧
      (∀ i : Fin (q + 1), T i ⊆ A ∪ B ∧ IsZeroEmbracingSimplex (T i)) ∧
      ∀ i : Fin q, (symmDiff (T i.castSucc) (T i.succ)).ncard = 2 := Iff.rfl

/-- Every `0`-embracing `d`-simplex `A` admits a length-`0` exchange sequence to itself. -/
theorem isZeroEmbracingExchangeSeq_refl {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsZeroEmbracingSimplex A) :
    IsZeroEmbracingExchangeSeq A A (fun _ : Fin (0 + 1) ↦ A) :=
  ⟨rfl, rfl, fun _ ↦ ⟨Set.subset_union_left, hA⟩, fun i ↦ Fin.elim0 i⟩

/-- Reversing a `0`-embracing exchange sequence from `A` to `B` yields one from `B` to `A`. -/
theorem isZeroEmbracingExchangeSeq_symm {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))} {q : ℕ}
    {T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))} (hT : IsZeroEmbracingExchangeSeq A B T) :
    IsZeroEmbracingExchangeSeq B A (fun i ↦ T i.rev) := by
  refine ⟨by simpa using hT.2.1, by simpa using hT.1,
    fun i ↦ Set.union_comm A B ▸ hT.2.2.1 i.rev, fun i ↦ ?_⟩
  have hcast : i.castSucc.rev = i.rev.succ := Fin.ext (by simp; omega)
  have hsucc : i.succ.rev = i.rev.castSucc := Fin.ext (by simp)
  dsimp only; rw [hcast, hsucc, symmDiff_comm]; exact hT.2.2.2 i.rev

/-- The **`0`-embracing exchange distance** between `A` and `B` in `EuclideanSpace ℝ (Fin d)`,
valued in `ℕ∞` (`⊤` when no `0`-embracing exchange sequence connects `A` and `B`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def zeroEmbracingExchangeDist {d : ℕ}
    (A B : Set (EuclideanSpace ℝ (Fin d))) : ℕ∞ :=
  sInf {x : ℕ∞ | ∃ (q : ℕ) (T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))),
    (q : ℕ∞) = x ∧ IsZeroEmbracingExchangeSeq A B T}

/-- The set-exchange distance is bounded above by the simplex exchange distance. -/
theorem zeroEmbracingSetExchangeDist_le_zeroEmbracingExchangeDist {d : ℕ}
    (A B : Set (EuclideanSpace ℝ (Fin d))) :
    zeroEmbracingSetExchangeDist A B ≤ zeroEmbracingExchangeDist A B :=
  le_sInf fun _ ⟨_, _, hq, hT⟩ ↦
    hq ▸ zeroEmbracingSetExchangeDist_le_of_isZeroEmbracingSetExchangeSeq
      hT.isZeroEmbracingSetExchangeSeq

/-- Unfolded definition of `zeroEmbracingExchangeDist`. -/
theorem zeroEmbracingExchangeDist_def {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d))) :
    zeroEmbracingExchangeDist A B = sInf {x : ℕ∞ | ∃ (q : ℕ)
      (T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))),
        (q : ℕ∞) = x ∧ IsZeroEmbracingExchangeSeq A B T} := rfl

/-- Any witnessing `0`-embracing exchange sequence bounds `zeroEmbracingExchangeDist` from above. -/
theorem zeroEmbracingExchangeDist_le_of_isZeroEmbracingExchangeSeq {d : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin d))} {q : ℕ}
    {T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsZeroEmbracingExchangeSeq A B T) : zeroEmbracingExchangeDist A B ≤ q :=
  sInf_le ⟨q, T, rfl, hT⟩

/-- Self-distance of a `0`-embracing `d`-simplex is `0`. -/
theorem zeroEmbracingExchangeDist_self {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsZeroEmbracingSimplex A) : zeroEmbracingExchangeDist A A = 0 :=
  le_antisymm (zeroEmbracingExchangeDist_le_of_isZeroEmbracingExchangeSeq
    (isZeroEmbracingExchangeSeq_refl hA)) zero_le

/-- Symmetry of `zeroEmbracingExchangeDist`. -/
theorem zeroEmbracingExchangeDist_symm {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d))) :
    zeroEmbracingExchangeDist A B = zeroEmbracingExchangeDist B A :=
  le_antisymm
    (le_sInf fun _ ⟨_, _, hq, hT⟩ ↦ hq ▸ zeroEmbracingExchangeDist_le_of_isZeroEmbracingExchangeSeq
      (isZeroEmbracingExchangeSeq_symm hT))
    (le_sInf fun _ ⟨_, _, hq, hT⟩ ↦ hq ▸ zeroEmbracingExchangeDist_le_of_isZeroEmbracingExchangeSeq
      (isZeroEmbracingExchangeSeq_symm hT))

/-- Finite upper bound characterization of `zeroEmbracingExchangeDist`. -/
theorem zeroEmbracingExchangeDist_le_iff_exists {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (k : ℕ) : zeroEmbracingExchangeDist A B ≤ k ↔ ∃ (q : ℕ)
      (T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))),
        q ≤ k ∧ IsZeroEmbracingExchangeSeq A B T := by
  constructor
  · intro hle
    let S : Set ℕ∞ := {x : ℕ∞ | ∃ (q : ℕ) (T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))),
      (q : ℕ∞) = x ∧ IsZeroEmbracingExchangeSeq A B T}
    have hSne : S.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have htop : zeroEmbracingExchangeDist A B = (⊤ : ℕ∞) := by
        rw [zeroEmbracingExchangeDist_def]; change sInf S = ⊤; rw [hempty, sInf_empty]
      exact (ENat.natCast_lt_top k).not_ge (htop ▸ hle)
    obtain ⟨q, T, hq, hT⟩ := csInf_mem hSne
    exact ⟨q, T, Nat.cast_le.mp (hq.trans_le hle), hT⟩
  · rintro ⟨q, T, hqk, hT⟩
    exact (zeroEmbracingExchangeDist_le_of_isZeroEmbracingExchangeSeq hT).trans
      (Nat.cast_le.mpr hqk)

/-- **Conjecture 1.1 (Caoduro–Khodamoradi–Paat–Shepherd) at dimension `d`**: any two `0`-embracing
`d`-simplices in `EuclideanSpace ℝ (Fin d)` have `0`-embracing exchange distance at most `d + 1`. -/
@[expose, nolint defsWithUnderscore]
def ZeroEmbracingSimplexConjectureAt (d : ℕ) : Prop :=
  ∀ A B : Set (EuclideanSpace ℝ (Fin d)),
    IsZeroEmbracingSimplex A → IsZeroEmbracingSimplex B →
      zeroEmbracingExchangeDist A B ≤ d + 1

/-- Unfolded definition of `ZeroEmbracingSimplexConjectureAt`. -/
theorem zeroEmbracingSimplexConjectureAt_def (d : ℕ) :
    ZeroEmbracingSimplexConjectureAt d = (∀ A B : Set (EuclideanSpace ℝ (Fin d)),
      IsZeroEmbracingSimplex A → IsZeroEmbracingSimplex B →
        zeroEmbracingExchangeDist A B ≤ d + 1) := rfl

@[grind =] theorem zeroEmbracingSimplexConjectureAt_iff (d : ℕ) :
    ZeroEmbracingSimplexConjectureAt d ↔ ∀ A B : Set (EuclideanSpace ℝ (Fin d)),
      IsZeroEmbracingSimplex A → IsZeroEmbracingSimplex B →
        zeroEmbracingExchangeDist A B ≤ d + 1 := Iff.rfl

/-- **Conjecture 1.1 (Caoduro–Khodamoradi–Paat–Shepherd)**: for every `d : ℕ`, any two
`0`-embracing `d`-simplices in `EuclideanSpace ℝ (Fin d)` have `0`-embracing exchange distance at
most `d + 1`. -/
@[expose, nolint defsWithUnderscore]
def ZeroEmbracingSimplexConjecture : Prop := ∀ d : ℕ, ZeroEmbracingSimplexConjectureAt d

/-- Unfolded definition of `ZeroEmbracingSimplexConjecture`. -/
theorem zeroEmbracingSimplexConjecture_def :
    ZeroEmbracingSimplexConjecture = (∀ d : ℕ, ZeroEmbracingSimplexConjectureAt d) := rfl

@[grind =] theorem zeroEmbracingSimplexConjecture_iff :
    ZeroEmbracingSimplexConjecture ↔ ∀ d : ℕ, ZeroEmbracingSimplexConjectureAt d := Iff.rfl

end ZeroEmbracingDefs

/-! ### 2. Unconditional Base Cases (`d = 0`, `d = 1`) and Concrete `d = 2` Witnesses -/

section LowDimAndWitnesses

/-- At `d = 0`, `ZeroEmbracingSimplexConjectureAt 0` holds unconditionally (`A = B = {0}`). -/
theorem zeroEmbracingSimplexConjectureAt_zero : ZeroEmbracingSimplexConjectureAt 0 := by
  intro A B hA hB
  have hsub (S : Set (EuclideanSpace ℝ (Fin 0))) (hne : S.Nonempty) : S = {0} :=
    Set.eq_singleton_iff_unique_mem.mpr
      ⟨by obtain ⟨x, hx⟩ := hne; rwa [Subsingleton.elim x 0] at hx,
       fun x _ ↦ Subsingleton.elim x 0⟩
  have hAB : A = B := (hsub A hA.nonempty).trans (hsub B hB.nonempty).symm
  subst hAB
  exact (zeroEmbracingExchangeDist_self hA).le.trans zero_le

private lemma affineIndepOn_pair {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    AffineIndepOn ℝ id ({x, y} : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  let x₀ : ({x, y} : Set (EuclideanSpace ℝ (Fin d))) := ⟨x, Or.inl rfl⟩
  let y₀ : {z : ({x, y} : Set _) // z ≠ x₀} :=
    ⟨⟨y, Or.inr rfl⟩, fun h ↦ hxy.symm (congr_arg Subtype.val h)⟩
  have huniq : ∀ z : {z : ({x, y} : Set _) // z ≠ x₀}, z = y₀ := fun ⟨⟨z, hz⟩, hne⟩ ↦
    Subtype.ext (Subtype.ext (hz.resolve_left fun h ↦ hne (Subtype.ext h)))
  rw [AffineIndepOn, affineIndependent_iff_linearIndependent_vsub ℝ _ x₀,
    Fintype.linearIndependent_iff]
  intro c hc z
  have hsum : c y₀ • (y -ᵥ x) = 0 :=
    (Finset.sum_eq_single y₀ (fun b _ hb ↦ by rw [huniq b] at hb; exact (hb rfl).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)).symm.trans hc
  rw [huniq z]
  exact (smul_eq_zero.mp hsum).resolve_right (vsub_ne_zero.mpr hxy.symm)

private lemma not_mem_convexHull_of_mul_pos {x y : EuclideanSpace ℝ (Fin 1)}
    (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ convexHull ℝ ({x, y} : Set _))
    (a : ℝ) (hx : 0 < a * x 0) (hy : 0 < a * y 0) : False := by
  have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin 1) | 0 < a * z 0} :=
    fun u hu v hv s t hs ht hst ↦ by
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
      rcases eq_or_lt_of_le hs with rfl | hsp
      · have ht1 : t = 1 := by linarith
        simpa [ht1] using hv
      · nlinarith [mul_pos hsp hu, mul_nonneg ht hv.le]
  have h0' := convexHull_min (by rintro z (rfl | rfl) <;> assumption) hconv h0
  simp at h0'

private lemma zero_mem_convexHull_pair_fin_one_iff {x y : EuclideanSpace ℝ (Fin 1)} (hxy : x ≠ y) :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ convexHull ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 1))) ↔
      (x 0 ≤ 0 ∧ 0 ≤ y 0) ∨ (y 0 ≤ 0 ∧ 0 ≤ x 0) := by
  constructor
  · intro h0
    rcases lt_or_ge (x 0) 0 with hx | hx <;> rcases lt_or_ge (y 0) 0 with hy | hy
    · exact (not_mem_convexHull_of_mul_pos h0 (-1) (by linarith) (by linarith)).elim
    · exact Or.inl ⟨hx.le, hy⟩
    · exact Or.inr ⟨hy.le, hx⟩
    · rcases eq_or_lt_of_le hx with hx0 | hxpos
      · exact Or.inl ⟨hx0.symm.le, hy⟩
      · rcases eq_or_lt_of_le hy with hy0 | hypos
        · exact Or.inr ⟨hy0.symm.le, hx⟩
        · exact (not_mem_convexHull_of_mul_pos h0 1 (by linarith) (by linarith)).elim
  · have hcombo : ∀ u v : EuclideanSpace ℝ (Fin 1), u ≠ v → u 0 ≤ 0 → 0 ≤ v 0 →
        (0 : EuclideanSpace ℝ (Fin 1)) ∈ convexHull ℝ ({u, v} : Set _) := by
      intro u v huv hu0 hv0
      have hlt : u 0 < v 0 :=
        lt_of_le_of_ne (hu0.trans hv0) fun h ↦ huv (by ext j; fin_cases j; exact h)
      have hden : 0 < v 0 - u 0 := sub_pos.mpr hlt
      let t : ℝ := (-u 0) / (v 0 - u 0)
      refine mem_convexHull_of_exists_fintype (![1 - t, t] : Fin 2 → ℝ) ![u, v]
        (fun i ↦ by fin_cases i <;> [exact sub_nonneg.mpr ((div_le_one hden).mpr (by linarith));
          exact div_nonneg (neg_nonneg.mpr hu0) hden.le])
        (by simp [Fin.sum_univ_two]) (fun i ↦ by fin_cases i <;> simp) ?_
      ext j; fin_cases j
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      dsimp [t]; field_simp [hden.ne']; ring
    rintro (⟨hx0, hy0⟩ | ⟨hy0, hx0⟩)
    · exact hcombo x y hxy hx0 hy0
    · rw [Set.pair_comm]; exact hcombo y x hxy.symm hy0 hx0

private lemma exists_ordered_pair_fin_one {A : Set (EuclideanSpace ℝ (Fin 1))}
    (hA : IsZeroEmbracingSimplex A) :
    ∃ a₁ a₂ : EuclideanSpace ℝ (Fin 1), a₁ ≠ a₂ ∧ A = {a₁, a₂} ∧ a₁ 0 ≤ 0 ∧ 0 ≤ a₂ 0 := by
  obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp hA.ncard_eq
  rcases (zero_mem_convexHull_pair_fin_one_iff hxy).mp hA.isZeroEmbracingSet with
    ⟨hx0, hy0⟩ | ⟨hy0, hx0⟩
  · exact ⟨x, y, hxy, rfl, hx0, hy0⟩
  · exact ⟨y, x, hxy.symm, Set.pair_comm x y, hy0, hx0⟩

private lemma symmDiff_pair_left_eq {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : symmDiff ({a, b} : Set α) {a, c} = {b, c} := by
  ext z; simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨rfl | rfl, hz⟩ | ⟨rfl | rfl, hz⟩) <;> simp_all
  · rintro (rfl | rfl)
    · exact Or.inl ⟨Or.inr rfl, fun h ↦ h.elim (Ne.symm hab) hbc⟩
    · exact Or.inr ⟨Or.inr rfl, fun h ↦ h.elim (Ne.symm hac) (Ne.symm hbc)⟩

private lemma zeroEmbracingExchangeDist_le_one_of_symmDiff {d : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hA : IsZeroEmbracingSimplex A)
    (hB : IsZeroEmbracingSimplex B) (hsd : (symmDiff A B).ncard = 2) :
    zeroEmbracingExchangeDist A B ≤ d + 1 := by
  let T : Fin (1 + 1) → Set (EuclideanSpace ℝ (Fin d)) := ![A, B]
  have hT : IsZeroEmbracingExchangeSeq A B T := by
    refine ⟨rfl, rfl, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · exact ⟨Set.subset_union_left, hA⟩
      · exact ⟨Set.subset_union_right, hB⟩
    · rw [Fin.eq_zero i]; exact hsd
  exact (zeroEmbracingExchangeDist_le_of_isZeroEmbracingExchangeSeq hT).trans
    (by exact_mod_cast Nat.le_add_left 1 d)

/-- At `d = 1`, `ZeroEmbracingSimplexConjectureAt 1` holds unconditionally: any two `0`-embracing
`1`-simplices in `ℝ¹` are connected by a `0`-embracing exchange sequence of length at most `2`. -/
theorem zeroEmbracingSimplexConjectureAt_one : ZeroEmbracingSimplexConjectureAt 1 := by
  intro A B hA hB
  obtain ⟨a₁, a₂, ha, rfl, ha₁0, ha₂0⟩ := exists_ordered_pair_fin_one hA
  obtain ⟨b₁, b₂, hb, rfl, hb₁0, hb₂0⟩ := exists_ordered_pair_fin_one hB
  by_cases hab : a₁ = b₂
  · have ha₁_zero : a₁ = 0 := by
      ext j; fin_cases j; exact le_antisymm ha₁0 (hab ▸ hb₂0)
    have hb₂_zero : b₂ = 0 := hab.symm.trans ha₁_zero
    by_cases ha₂b₁ : a₂ = b₁
    · have hAB : ({a₁, a₂} : Set _) = {b₁, b₂} := by
        rw [ha₁_zero, hb₂_zero, ha₂b₁, Set.pair_comm]
      rw [hAB, zeroEmbracingExchangeDist_self hB]; exact zero_le
    · refine zeroEmbracingExchangeDist_le_one_of_symmDiff hA hB ?_
      rw [ha₁_zero, hb₂_zero, Set.pair_comm b₁ 0,
        symmDiff_pair_left_eq (ha₁_zero ▸ ha) (Ne.symm (hb₂_zero ▸ hb)) ha₂b₁,
        Set.ncard_pair ha₂b₁]
  · let M : Set (EuclideanSpace ℝ (Fin 1)) := {a₁, b₂}
    have hM : IsZeroEmbracingSimplex M := ⟨(Set.finite_singleton b₂).insert a₁,
      affineIndepOn_pair hab, Set.ncard_pair hab,
      (zero_mem_convexHull_pair_fin_one_iff hab).mpr (Or.inl ⟨ha₁0, hb₂0⟩)⟩
    by_cases ha₂b₂ : a₂ = b₂
    · subst ha₂b₂
      by_cases ha₁b₁ : a₁ = b₁
      · subst ha₁b₁
        rw [zeroEmbracingExchangeDist_self hB]; exact zero_le
      · refine zeroEmbracingExchangeDist_le_one_of_symmDiff hA hB ?_
        rw [Set.pair_comm a₁ a₂, Set.pair_comm b₁ a₂,
          symmDiff_pair_left_eq (Ne.symm ha) (Ne.symm hb) ha₁b₁, Set.ncard_pair ha₁b₁]
    · by_cases ha₁b₁ : a₁ = b₁
      · refine zeroEmbracingExchangeDist_le_one_of_symmDiff hA hB ?_
        rw [ha₁b₁, symmDiff_pair_left_eq (ha₁b₁ ▸ ha) hb ha₂b₂, Set.ncard_pair ha₂b₂]
      · let T : Fin (2 + 1) → Set (EuclideanSpace ℝ (Fin 1)) := ![{a₁, a₂}, M, {b₁, b₂}]
        have hMsub : M ⊆ {a₁, a₂} ∪ {b₁, b₂} := fun z hz ↦
          hz.elim (fun h ↦ Or.inl (h ▸ Set.mem_insert _ _))
            (fun h ↦ Or.inr (h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        have hT : IsZeroEmbracingExchangeSeq {a₁, a₂} {b₁, b₂} T := by
          refine ⟨rfl, rfl, fun i ↦ ?_, fun i ↦ ?_⟩
          · fin_cases i
            · exact ⟨Set.subset_union_left, hA⟩
            · exact ⟨hMsub, hM⟩
            · exact ⟨Set.subset_union_right, hB⟩
          · fin_cases i
            · change (symmDiff ({a₁, a₂} : Set _) {a₁, b₂}).ncard = 2
              rw [symmDiff_pair_left_eq ha hab ha₂b₂, Set.ncard_pair ha₂b₂]
            · change (symmDiff M ({b₁, b₂} : Set _)).ncard = 2
              rw [show M = {b₂, a₁} from Set.pair_comm a₁ b₂, Set.pair_comm b₁ b₂,
                symmDiff_pair_left_eq (Ne.symm hab) hb.symm ha₁b₁, Set.ncard_pair ha₁b₁]
        exact (zeroEmbracingExchangeDist_le_of_isZeroEmbracingExchangeSeq hT).trans (by decide)

/-! #### Concrete `d = 2` Positive and Negative Non-Vacuity Witnesses -/

/-- Positive `d = 2` witness simplex `A = {(2, 0), (-1, 2), (-1, -2)}` in `ℝ²`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def witnessSimplexA : Set (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[2, 0], !₂[-1, 2], !₂[-1, -2]}

/-- Positive `d = 2` witness simplex `B = {(1, -1), (1, 3), (-2, -1)}` in `ℝ²`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def witnessSimplexB : Set (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[1, -1], !₂[1, 3], !₂[-2, -1]}

/-- Explicit 3-step `0`-embracing exchange sequence transforming `witnessSimplexA` into
`witnessSimplexB`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessSimplexSeq : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) :=
  ![witnessSimplexA, {!₂[2, 0], !₂[1, 3], !₂[-1, -2]}, {!₂[2, 0], !₂[1, 3], !₂[-2, -1]},
    witnessSimplexB]

private lemma isZeroEmbracingSimplex_plane_triple {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (hdet : (p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (p₃ 0 - p₁ 0) ≠ 0)
    (w : Fin 3 → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hx_sum : ∑ i, w i * ![p₁, p₂, p₃] i 0 = 0) (hy_sum : ∑ i, w i * ![p₁, p₂, p₃] i 1 = 0) :
    IsZeroEmbracingSimplex ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
  let f : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![p₁, p₂, p₃]
  have hrange : Set.range f = ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext z; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;>
      first | exact Or.inl hi.symm | exact Or.inr (Or.inl hi.symm) | exact Or.inr (Or.inr hi.symm),
      fun h ↦ by rcases h with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]⟩
  have haff : AffineIndependent ℝ f := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ f 0, Fintype.linearIndependent_iff]
    intro c hc i
    let d₁ : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
    let d₂ : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {d₁, d₂} := by
      ext ⟨x, hx⟩; fin_cases x
      · exact absurd rfl hx
      · simp [d₁, d₂]
      · simp [d₁, d₂]
    have hsum : c d₁ • (p₂ - p₁) + c d₂ • (p₃ - p₁) = 0 := by
      simpa [huniv, Finset.sum_pair (by decide : d₁ ≠ d₂), f, d₁, d₂, vsub_eq_sub] using hc
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      PiLp.zero_apply] at h0 h1
    have hc₁ : c d₁ = 0 := (mul_eq_zero.mp (by
      linear_combination (p₃ 1 - p₁ 1) * h0 - (p₃ 0 - p₁ 0) * h1 :
        c d₁ * ((p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (p₃ 0 - p₁ 0)) = 0)).resolve_right
      hdet
    have hc₂ : c d₂ = 0 := (mul_eq_zero.mp (by
      linear_combination (p₂ 0 - p₁ 0) * h1 - (p₂ 1 - p₁ 1) * h0 :
        c d₂ * ((p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (p₃ 0 - p₁ 0)) = 0)).resolve_right
      hdet
    rcases i with ⟨i, hi⟩; fin_cases i
    · exact absurd rfl hi
    · exact hc₁
    · exact hc₂
  have hinj := haff.injective
  have h12 : p₁ ≠ p₂ := fun h ↦ absurd (@hinj 0 1 h) (by decide)
  have h13 : p₁ ≠ p₃ := fun h ↦ absurd (@hinj 0 2 h) (by decide)
  have h23 : p₂ ≠ p₃ := fun h ↦ absurd (@hinj 1 2 h) (by decide)
  refine ⟨((Set.finite_singleton p₃).insert p₂).insert p₁, hrange ▸ haff.range,
    by rw [Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23], ?_⟩
  refine mem_convexHull_of_exists_fintype w f hw_nn hw_sum
    (fun i ↦ by rw [← hrange]; exact Set.mem_range_self i) ?_
  ext j; fin_cases j
  · simpa [f, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul] using hx_sum
  · simpa [f, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul] using hy_sum

/-- `witnessSimplexA` is a `0`-embracing `2`-simplex in `ℝ²`. -/
theorem witnessSimplexA_isZeroEmbracingSimplex : IsZeroEmbracingSimplex witnessSimplexA := by
  refine isZeroEmbracingSimplex_plane_triple (by simp; norm_num)
    ![1 / 3, 1 / 3, 1 / 3] (fun i ↦ by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num) (by simp [Fin.sum_univ_three]; norm_num)
    (by simp [Fin.sum_univ_three])

/-- `witnessSimplexB` is a `0`-embracing `2`-simplex in `ℝ²`. -/
theorem witnessSimplexB_isZeroEmbracingSimplex : IsZeroEmbracingSimplex witnessSimplexB := by
  refine isZeroEmbracingSimplex_plane_triple (by simp; norm_num)
    ![5 / 12, 1 / 4, 1 / 3] (fun i ↦ by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num) (by simp [Fin.sum_univ_three]; norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)

/-- `witnessSimplexA` and `witnessSimplexB` are disjoint. -/
theorem witnessSimplexA_disjoint_B : Disjoint witnessSimplexA witnessSimplexB := by
  rw [Set.disjoint_left]
  rintro x (rfl | rfl | rfl) (h | h | h) <;>
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h <;>
    simp at h0 <;> norm_num at h0

private lemma pt_ne_x {a b c d : ℝ} (h : a ≠ c) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[c, d] := fun heq ↦
  h (by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq)

/-- `witnessSimplexSeq` is a length-`3` `0`-embracing exchange sequence from `witnessSimplexA` to
`witnessSimplexB`. -/
theorem witnessSimplexSeq_isZeroEmbracingExchangeSeq :
    IsZeroEmbracingExchangeSeq witnessSimplexA witnessSimplexB witnessSimplexSeq := by
  have hT1 : IsZeroEmbracingSimplex ({!₂[2, 0], !₂[1, 3], !₂[-1, -2]} : Set _) :=
    isZeroEmbracingSimplex_plane_triple (by simp; norm_num) ![1 / 11, 4 / 11, 6 / 11]
      (fun i ↦ by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_three])
      (by norm_num [Fin.sum_univ_three]) (by norm_num [Fin.sum_univ_three])
  have hT2 : IsZeroEmbracingSimplex ({!₂[2, 0], !₂[1, 3], !₂[-2, -1]} : Set _) :=
    isZeroEmbracingSimplex_plane_triple (by simp; norm_num) ![5 / 13, 2 / 13, 6 / 13]
      (fun i ↦ by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_three])
      (by norm_num [Fin.sum_univ_three]) (by norm_num [Fin.sum_univ_three])
  refine ⟨rfl, rfl, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · exact ⟨Set.subset_union_left, witnessSimplexA_isZeroEmbracingSimplex⟩
    · refine ⟨?_, hT1⟩
      rintro z (rfl | rfl | rfl) <;>
        first | exact Or.inl (Set.mem_insert _ _) |
          exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) |
          exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · refine ⟨?_, hT2⟩
      rintro z (rfl | rfl | rfl) <;>
        first | exact Or.inl (Set.mem_insert _ _) |
          exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) |
          exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · exact ⟨Set.subset_union_right, witnessSimplexB_isZeroEmbracingSimplex⟩
  · fin_cases i
    · change (symmDiff ({!₂[2, 0], !₂[-1, 2], !₂[-1, -2]} : Set _)
        {!₂[2, 0], !₂[1, 3], !₂[-1, -2]}).ncard = 2
      rw [Set.insert_comm !₂[2, 0] !₂[-1, 2], Set.insert_comm !₂[2, 0] !₂[1, 3]]
      exact symmDiff_insert_insert_ncard (pt_ne_x (by norm_num))
        (by norm_num [PiLp.ext_iff, Fin.forall_fin_two])
        (by norm_num [PiLp.ext_iff, Fin.forall_fin_two])
    · change (symmDiff ({!₂[2, 0], !₂[1, 3], !₂[-1, -2]} : Set _)
        {!₂[2, 0], !₂[1, 3], !₂[-2, -1]}).ncard = 2
      rw [congr_arg (insert !₂[2, 0]) (Set.pair_comm !₂[1, 3] !₂[-1, -2]),
        Set.insert_comm !₂[2, 0] !₂[-1, -2],
        congr_arg (insert !₂[2, 0]) (Set.pair_comm !₂[1, 3] !₂[-2, -1]),
        Set.insert_comm !₂[2, 0] !₂[-2, -1]]
      exact symmDiff_insert_insert_ncard (pt_ne_x (by norm_num))
        (by norm_num [PiLp.ext_iff, Fin.forall_fin_two])
        (by norm_num [PiLp.ext_iff, Fin.forall_fin_two])
    · change (symmDiff ({!₂[2, 0], !₂[1, 3], !₂[-2, -1]} : Set _)
        {!₂[1, -1], !₂[1, 3], !₂[-2, -1]}).ncard = 2
      exact symmDiff_insert_insert_ncard (pt_ne_x (by norm_num))
        (by norm_num [PiLp.ext_iff, Fin.forall_fin_two])
        (by norm_num [PiLp.ext_iff, Fin.forall_fin_two])

/-- The `0`-embracing exchange distance between `witnessSimplexA` and `witnessSimplexB` is at most
`3 = 2 + 1`. -/
theorem witnessSimplex_dist_le :
    zeroEmbracingExchangeDist witnessSimplexA witnessSimplexB ≤ 3 :=
  zeroEmbracingExchangeDist_le_of_isZeroEmbracingExchangeSeq
    witnessSimplexSeq_isZeroEmbracingExchangeSeq

/-- Negative witness in `ℝ²`: `{(1, 0), (2, 0), (1, 1)}` is neither `0`-embracing nor a
`0`-embracing simplex. -/
theorem nonEmbracingPlaneWitness :
    ¬ IsZeroEmbracingSet ({!₂[1, 0], !₂[2, 0], !₂[1, 1]} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ IsZeroEmbracingSimplex
        ({!₂[1, 0], !₂[2, 0], !₂[1, 1]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hnot : ¬ IsZeroEmbracingSet ({!₂[1, 0], !₂[2, 0], !₂[1, 1]} : Set _) := by
    intro h0
    have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x 0} :=
      fun x hx y hy a b ha hb hab ↦ by
        simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        nlinarith
    have hge := convexHull_min (by rintro z (rfl | rfl | rfl) <;> simp) hconv h0
    simp at hge; linarith
  exact ⟨hnot, fun hs ↦ hnot hs.isZeroEmbracingSet⟩

/-- Negative simplex witness in `ℝ²`: `{(-1, 0), (0, 0), (1, 0)}` is a `0`-embracing set of
cardinality `3` that fails affine independence and hence is not a `0`-embracing `2`-simplex. -/
theorem collinearZeroEmbracingWitness :
    IsZeroEmbracingSet ({!₂[-1, 0], !₂[0, 0], !₂[1, 0]} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ({!₂[-1, 0], !₂[0, 0], !₂[1, 0]} : Set (EuclideanSpace ℝ (Fin 2))).ncard = 3 ∧
      ¬ IsZeroEmbracingSimplex
        ({!₂[-1, 0], !₂[0, 0], !₂[1, 0]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h0eq : (0 : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] := by ext i; fin_cases i <;> rfl
  refine ⟨subset_convexHull ℝ _ (h0eq ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
    by rw [Set.ncard_insert_of_notMem (by norm_num [PiLp.ext_iff, Fin.forall_fin_two]),
      Set.ncard_pair (pt_ne_x (by norm_num))],
    fun hS ↦ ?_⟩
  have haff : ∀ z ∈ ({!₂[-1, 0], !₂[0, 0], !₂[1, 0]} : Set (EuclideanSpace ℝ (Fin 2))),
      z ∈ (LinearMap.ker (EuclideanSpace.projₗ (1 : Fin 2))).toAffineSubspace := by
    rintro z (rfl | rfl | rfl) <;> simp
  have hmem := affineSpan_le.mpr haff (hS.affineSpan_eq_top ▸ AffineSubspace.mem_top _ _ !₂[0, 1])
  simp at hmem

/-- Non-triviality witness for `zeroEmbracingSetExchangeDist`: `A = {(-1, 0), (1, 0)}` and
`B = {(-1, 0), (1, 0), (0, 1), (0, -1)}` are both `0`-embracing sets in `ℝ²`, yet no
`0`-embracing set-exchange sequence connects them (`zeroEmbracingSetExchangeDist A B = ⊤`), since
`1`-for-`1` point replacement preserves cardinality. -/
theorem unequalCardZeroEmbracingSetWitness :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[-1, 0], !₂[1, 0]}
    let B : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[-1, 0], !₂[1, 0], !₂[0, 1], !₂[0, -1]}
    IsZeroEmbracingSet A ∧ IsZeroEmbracingSet B ∧ A.ncard = 2 ∧ B.ncard = 4 ∧
      zeroEmbracingSetExchangeDist A B = ⊤ := by
  intro A B
  have hAemb : IsZeroEmbracingSet A := by
    refine mem_convexHull_of_exists_fintype ![1 / 2, 1 / 2] ![!₂[-1, 0], !₂[1, 0]]
      (fun i ↦ by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two])
      (fun i ↦ by fin_cases i <;> simp [A]) ?_
    ext j; fin_cases j <;> simp [Fin.sum_univ_two]
  have hBemb : IsZeroEmbracingSet B := by
    refine convexHull_mono ?_ hAemb
    rintro x (rfl | rfl)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hAfin : A.Finite := (Set.finite_singleton _).insert _
  have hAcard : A.ncard = 2 := Set.ncard_pair (pt_ne_x (by norm_num))
  have h01ne : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[0, -1] := fun h ↦ by
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp at h1; norm_num at h1
  have hBcard : B.ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by norm_num [PiLp.ext_iff, Fin.forall_fin_two]),
      Set.ncard_insert_of_notMem (by norm_num [PiLp.ext_iff, Fin.forall_fin_two]),
      Set.ncard_pair h01ne]
  refine ⟨hAemb, hBemb, hAcard, hBcard,
    zeroEmbracingSetExchangeDist_eq_top_of_ncard_ne hAfin (by omega)⟩

end LowDimAndWitnesses

end Papers.arxiv_2511_14526
