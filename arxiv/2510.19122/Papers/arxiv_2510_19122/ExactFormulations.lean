module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyue Liu, Sheng Liu, Mingyao Qi,
   "Recommend-to-Match with Random Supply Rejections: Formulation, Approximation, and Analysis",
   arXiv:2510.19122 (v3), https://arxiv.org/abs/2510.19122v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Papers.arxiv_2510_19122.Formulation

import PaperLib.Combinatorics.Optimization.IncidenceMatrix
import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Exact MILP and LP Formulations for Homogeneous Independent Recommend-to-Match

Exact deterministic mixed-integer linear programming (`[R-SP]`) and linear programming
(`[R-SP-LP]`) reformulations of the homogeneous independent recommend-to-match stochastic program
`[SP]` from Liu, Liu, and Qi (`arXiv:2510.19122v3`).

## Main declarations

- `rankProb`, `rankProb_antitone`: geometric rank-assignment probability `p * (1 - p) ^ r` and
  its antitonicity on `[0, 1]`.
- `IsFeasibleRSP`, `objRSP`, `IsOptimalRSP`: mixed-integer linear program `[R-SP]` (`(2a)`–`(2i)`).
- `objRSP_le_objE_of_isFeasibleRSP`, `exists_isOptimalRSP`, `objRSP_eq_objE_of_isOptimal`,
  `isOptimalSP_iff_exists_isOptimalRSP`: exact equivalence of `[SP]` and `[R-SP]` (Lemma 1),
  established for all `p₀ : unitInterval` via pigeonhole rank bounding.
- `IsFeasibleRSPLP`, `IsFeasibleRSPLPInt`, `objRSPLP`, `IsOptimalRSPLP`, `IsOptimalRSPLPInt`:
  LP relaxation `[R-SP-LP]` (`(EC.1.2a)`–`(EC.1.2b)`) and its binary restriction.
- `isTotallyUnimodular_bipartiteInc`, `rspLPMatrix`, `rspLPMatrix_isTotallyUnimodular`,
  `rspLPPolytope`, `extremePoints_rspLPPolytope_subset_intPoints`, `integerHull_rspLPPolytope_eq`:
  total unimodularity of the bipartite rank-assignment matrix and Hoffman–Kruskal integer-hull
  exactness.
- `exists_isOptimalRSPLPInt`, `IsOptimalRSPLPInt.to_isOptimalRSPLP`, `exists_isOptimalRSPLP`,
  `objRSPLP_le_objE_of_isFeasibleRSPLPInt`, `objRSPLP_le_objE_of_isFeasibleRSPLP`,
  `objRSPLP_eq_objE_of_isOptimal`, `objRSPLP_eq_objRSP_of_isOptimal`,
  `isOptimalSP_of_isOptimalRSPLPInt`, `isOptimalSP_of_isOptimalRSPLP_binary`,
  `exists_isOptimalRSPLPInt_lift_of_isOptimalSP`,
  `exists_isOptimalRSPLPInt_lift_of_isOptimalRSP`: full equivalence between `[R-SP-LP]`, `[SP]`,
  and `[R-SP]` (Corollary 1) via Abel partial summation and descending utility sorting.

## Source correspondence

- Section 3.1 (`(2a)`–`(2i)`): `[R-SP]`, Lemma 1, and Corollary 1.
- Sections EC.1.1–EC.1.2 (`(EC.1.1)`, `(EC.1.2a)`–`(EC.1.2b)`): proofs of Lemma 1 and
  Corollary 1.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2510_19122

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ProbabilityTheory Matrix

/-! ### Geometric rank-assignment probabilities -/

section RankProb

/-- Probability that the supplier ranked `r` (0-indexed) among recommended suppliers is the
highest-utility accepting supplier under homogeneous independent acceptance probability `p`. -/
def rankProb (p : ℝ) (r : ℕ) : ℝ := p * (1 - p) ^ r

lemma rankProb_def (p : ℝ) : rankProb p = fun r ↦ p * (1 - p) ^ r := rfl

@[simp]
lemma rankProb_apply (p : ℝ) (r : ℕ) : rankProb p r = p * (1 - p) ^ r := rfl

/-- `rankProb p r` is nonnegative whenever `p ∈ [0, 1]`. -/
lemma rankProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) : 0 ≤ rankProb p r :=
  mul_nonneg hp0 (pow_nonneg (sub_nonneg.mpr hp1) r)

/-- `rankProb p` is antitone in rank `r` whenever `p ∈ [0, 1]`. -/
theorem rankProb_antitone {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Antitone (rankProb p) :=
  fun _ _ hr ↦ mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (sub_le_self 1 hp0) hr) hp0

end RankProb

/-! ### Exact MILP reformulation `[R-SP]` -/

section RSPFormulation

variable {D S : Type*}

/-- Feasibility predicate for the exact mixed-integer linear reformulation `[R-SP]`. -/
def IsFeasibleRSP [Fintype D] [Fintype S] (θ : ℕ) (u : D → S → ℝ) (M1 : D → ℝ)
    (x : D → S → ℝ) (z : D → S → Fin θ → ℝ) (t v w : D → Fin θ → ℝ) : Prop :=
  IsFeasibleRec θ x ∧
    (∀ i j r, z i j r ≤ x i j) ∧
    (∀ i r, t i r ≤ (r.1 + 1 : ℝ)) ∧
    (∀ i r, (r.1 + 1 : ℝ) - (θ : ℝ) * (1 - v i r) ≤ t i r) ∧
    (∀ i r, ∑ j : S, x i j - (θ : ℝ) * v i r ≤ t i r) ∧
    (∀ i r, ∑ j : S, z i j r = t i r) ∧
    (∀ i j r, w i r ≤ u i j + M1 i * (1 - z i j r)) ∧
    (∀ i r, w i r ≤ M1 i * v i r) ∧
    (∀ i j r, z i j r = 0 ∨ z i j r = 1) ∧
    (∀ i r, v i r = 0 ∨ v i r = 1) ∧
    (∀ i r, ∃ k : ℕ, t i r = k) ∧
    (∀ i r, 0 ≤ w i r)

lemma isFeasibleRSP_def [Fintype D] [Fintype S] (θ : ℕ) (u : D → S → ℝ) (M1 : D → ℝ)
    (x : D → S → ℝ) (z : D → S → Fin θ → ℝ) (t v w : D → Fin θ → ℝ) :
    IsFeasibleRSP θ u M1 x z t v w =
      (IsFeasibleRec θ x ∧
        (∀ i j r, z i j r ≤ x i j) ∧
        (∀ i r, t i r ≤ (r.1 + 1 : ℝ)) ∧
        (∀ i r, (r.1 + 1 : ℝ) - (θ : ℝ) * (1 - v i r) ≤ t i r) ∧
        (∀ i r, ∑ j : S, x i j - (θ : ℝ) * v i r ≤ t i r) ∧
        (∀ i r, ∑ j : S, z i j r = t i r) ∧
        (∀ i j r, w i r ≤ u i j + M1 i * (1 - z i j r)) ∧
        (∀ i r, w i r ≤ M1 i * v i r) ∧
        (∀ i j r, z i j r = 0 ∨ z i j r = 1) ∧
        (∀ i r, v i r = 0 ∨ v i r = 1) ∧
        (∀ i r, ∃ k : ℕ, t i r = k) ∧
        (∀ i r, 0 ≤ w i r)) := rfl

@[simp]
lemma isFeasibleRSP_iff [Fintype D] [Fintype S] {θ : ℕ} {u : D → S → ℝ} {M1 : D → ℝ}
    {x : D → S → ℝ} {z : D → S → Fin θ → ℝ} {t v w : D → Fin θ → ℝ} :
    IsFeasibleRSP θ u M1 x z t v w ↔
      IsFeasibleRec θ x ∧
        (∀ i j r, z i j r ≤ x i j) ∧
        (∀ i r, t i r ≤ (r.1 + 1 : ℝ)) ∧
        (∀ i r, (r.1 + 1 : ℝ) - (θ : ℝ) * (1 - v i r) ≤ t i r) ∧
        (∀ i r, ∑ j : S, x i j - (θ : ℝ) * v i r ≤ t i r) ∧
        (∀ i r, ∑ j : S, z i j r = t i r) ∧
        (∀ i j r, w i r ≤ u i j + M1 i * (1 - z i j r)) ∧
        (∀ i r, w i r ≤ M1 i * v i r) ∧
        (∀ i j r, z i j r = 0 ∨ z i j r = 1) ∧
        (∀ i r, v i r = 0 ∨ v i r = 1) ∧
        (∀ i r, ∃ k : ℕ, t i r = k) ∧
        (∀ i r, 0 ≤ w i r) := .rfl

/-- Any `[R-SP]` feasible solution projects to a binary feasible recommendation matrix. -/
theorem IsFeasibleRSP.to_isFeasibleRec [Fintype D] [Fintype S] {θ : ℕ} {u : D → S → ℝ}
    {M1 : D → ℝ} {x : D → S → ℝ} {z : D → S → Fin θ → ℝ} {t v w : D → Fin θ → ℝ}
    (hfeas : IsFeasibleRSP θ u M1 x z t v w) : IsFeasibleRec θ x :=
  hfeas.1

/-- Objective value of `[R-SP]`: `∑ i, ∑ r, rankProb p₀ r * w i r`. -/
def objRSP [Fintype D] {θ : ℕ} (p₀ : ℝ) (w : D → Fin θ → ℝ) : ℝ :=
  ∑ i : D, ∑ r : Fin θ, rankProb p₀ r.1 * w i r

lemma objRSP_def [Fintype D] {θ : ℕ} (p₀ : ℝ) (w : D → Fin θ → ℝ) :
    objRSP p₀ w = ∑ i : D, ∑ r : Fin θ, rankProb p₀ r.1 * w i r := rfl

/-- Optimality predicate for model `[R-SP]`. -/
def IsOptimalRSP [Fintype D] [Fintype S] (θ : ℕ) (u : D → S → ℝ) (M1 : D → ℝ)
    (p₀ : ℝ) (x : D → S → ℝ) (z : D → S → Fin θ → ℝ) (t v w : D → Fin θ → ℝ) : Prop :=
  IsFeasibleRSP θ u M1 x z t v w ∧
    ∀ x' z' t' v' w', IsFeasibleRSP θ u M1 x' z' t' v' w' → objRSP p₀ w' ≤ objRSP p₀ w

lemma isOptimalRSP_def [Fintype D] [Fintype S] (θ : ℕ) (u : D → S → ℝ) (M1 : D → ℝ)
    (p₀ : ℝ) (x : D → S → ℝ) (z : D → S → Fin θ → ℝ) (t v w : D → Fin θ → ℝ) :
    IsOptimalRSP θ u M1 p₀ x z t v w =
      (IsFeasibleRSP θ u M1 x z t v w ∧
        ∀ x' z' t' v' w', IsFeasibleRSP θ u M1 x' z' t' v' w' →
          objRSP p₀ w' ≤ objRSP p₀ w) := rfl

@[simp]
lemma isOptimalRSP_iff [Fintype D] [Fintype S] {θ : ℕ} {u : D → S → ℝ} {M1 : D → ℝ}
    {p₀ : ℝ} {x : D → S → ℝ} {z : D → S → Fin θ → ℝ} {t v w : D → Fin θ → ℝ} :
    IsOptimalRSP θ u M1 p₀ x z t v w ↔
      IsFeasibleRSP θ u M1 x z t v w ∧
        ∀ x' z' t' v' w', IsFeasibleRSP θ u M1 x' z' t' v' w' →
          objRSP p₀ w' ≤ objRSP p₀ w := .rfl

end RSPFormulation

/-! ### Finite sorting and indexing helpers -/

section Helpers

/-- Reindexes a sum over `Finset T` along an equivalence `Fin k ≃ T`. -/
private lemma sum_finset_equiv {S : Type*} {T : Finset S} {k : ℕ}
    (ord : Fin k ≃ T) (g : S → ℝ) :
    ∑ j ∈ T, g j = ∑ s : Fin k, g (ord s).1 :=
  Finset.sum_bij (fun j hj ↦ ord.symm ⟨j, hj⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val (ord.symm.injective h))
    (fun s _ ↦ ⟨(ord s).1, (ord s).2, by simp⟩) (fun _ _ ↦ by simp)

/-- Collapses a sum on `Fin θ` guarded by `r.1 < k` (for `k ≤ θ`) to a sum on `Fin k`. -/
private lemma sum_fin_dite_lt {θ k : ℕ} (hk : k ≤ θ) (f : Fin k → ℝ) :
    (∑ r : Fin θ, if h : r.1 < k then f ⟨r.1, h⟩ else 0) = ∑ s : Fin k, f s := by
  have hsub :
      (∑ r : Fin θ, if h : r.1 < k then f ⟨r.1, h⟩ else 0) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin θ ↦ r.1 < k),
          if h : r.1 < k then f ⟨r.1, h⟩ else 0 := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun r : Fin θ ↦ r.1 < k) Finset.univ)]
    intro r _ hr
    have hnot : ¬ r.1 < k := fun h ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
    simp [hnot]
  rw [hsub]
  refine Finset.sum_bij (fun r hr ↦ ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun s _ ↦ ⟨Fin.castLE hk s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩, rfl⟩)
    (fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2])

/-- Cardinality of `{s : Fin k | s.1 < t}` when `t ≤ k`. -/
private lemma card_filter_fin_lt (k t : ℕ) (ht : t ≤ k) :
    (Finset.univ.filter (fun s : Fin k ↦ s.1 < t)).card = t := by
  have hc : (Finset.univ.filter (fun s : Fin k ↦ s.1 < t)).card = Fintype.card (Fin t) :=
    Finset.card_bij (fun s hs ↦ ⟨s.1, (Finset.mem_filter.mp hs).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun s _ ↦ ⟨Fin.castLE ht s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩, rfl⟩)
  simpa using hc

/-- Cardinality of `{s : Fin k | s.1 < m}` for arbitrary `m : ℕ`. -/
private lemma card_filter_fin_lt_eq_min (k m : ℕ) :
    (Finset.univ.filter (fun s : Fin k ↦ s.1 < m)).card = min k m := by
  by_cases hm : m ≤ k
  · rw [min_eq_right hm]
    exact card_filter_fin_lt k m hm
  · have hk : k < m := Nat.lt_of_not_ge hm
    rw [min_eq_left hk.le]
    have hflt : Finset.univ.filter (fun s : Fin k ↦ s.1 < m) = Finset.univ := by
      ext s; simp [s.2.trans hk]
    simp [hflt]

/-- Every finite subset `T : Finset S` admits an equivalence `Fin T.card ≃ T` sorting `f : S → ℝ`
in descending order. -/
private lemma exists_descending_equiv {S : Type*} (f : S → ℝ) (T : Finset S) :
    ∃ ord : Fin T.card ≃ T, Antitone (fun r : Fin T.card ↦ f (ord r).1) := by
  classical
  let e₀ : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let g : Fin T.card → ℝ := fun r ↦ f (e₀ r).1
  let perm : Equiv.Perm (Fin T.card) := Tuple.sortDesc g
  refine ⟨perm.trans e₀, ?_⟩
  simpa [g, Function.comp_def] using Tuple.antitone_sortDesc g

end Helpers

/-! ### Equivalence of `[SP]` and `[R-SP]` -/

section RSPEquivalence

variable {D S Ω : Type*}

/-- Deterministic lifting of a binary feasible recommendation `x` to an `[R-SP]`-feasible tuple
`(z, t, v, w)` whose demand-wise rank-weighted sum matches the sorted descending utility sum. -/
private lemma lift_isFeasibleRec_to_isFeasibleRSP [Fintype D] [Fintype S] {θ : ℕ}
    {u : D → S → ℝ} {M1 : D → ℝ} (hu : ∀ i j, 0 ≤ u i j) (hM : ∀ i j, u i j ≤ M1 i)
    {x : D → S → ℝ} (hx : IsFeasibleRec θ x) :
    ∃ (ord : ∀ i : D, Fin (activeSupSet x i).card ≃ activeSupSet x i),
      (∀ i, Antitone (fun r ↦ u i (ord i r).1)) ∧
        ∃ z t v w, IsFeasibleRSP θ u M1 x z t v w ∧
          ∀ (p₀ : ℝ) (i : D),
            ∑ r : Fin θ, rankProb p₀ r.1 * w i r =
              ∑ s : Fin (activeSupSet x i).card, rankProb p₀ s.1 * u i (ord i s).1 := by
  classical
  choose ord hanti using fun i : D ↦ exists_descending_equiv (u i) (activeSupSet x i)
  let k (i : D) : ℕ := (activeSupSet x i).card
  let z : D → S → Fin θ → ℝ := fun i j r ↦
    if h : j ∈ activeSupSet x i then
      if ((ord i).symm ⟨j, h⟩).1 < r.1 + 1 then 1 else 0
    else 0
  let t : D → Fin θ → ℝ := fun i r ↦ ((min (k i) (r.1 + 1) : ℕ) : ℝ)
  let v : D → Fin θ → ℝ := fun i r ↦ if r.1 + 1 ≤ k i then 1 else 0
  let w : D → Fin θ → ℝ := fun i r ↦
    if h : r.1 < k i then u i (ord i ⟨r.1, h⟩).1 else 0
  have hz_le_x : ∀ i j r, z i j r ≤ x i j := fun i j r ↦ by
    dsimp only [z]
    split_ifs with hj
    · rw [mem_activeSupSet_iff.mp hj]
    · exact hx.nonneg i j
    · exact hx.nonneg i j
  have ht_le : ∀ i r, t i r ≤ (r.1 + 1 : ℝ) := fun i r ↦ by
    simp [t]
  have ht_ge_r : ∀ i r, (r.1 + 1 : ℝ) - (θ : ℝ) * (1 - v i r) ≤ t i r := fun i r ↦ by
    dsimp only [t, v]
    split_ifs with hr
    · rw [min_eq_right hr]; push_cast; linarith
    · rw [min_eq_left (by omega : k i ≤ r.1 + 1)]
      have hle : (r.1 + 1 : ℝ) ≤ (θ : ℝ) := by exact_mod_cast r.2
      linarith [Nat.cast_nonneg (α := ℝ) (k i)]
  have ht_ge_sum : ∀ i r, ∑ j : S, x i j - (θ : ℝ) * v i r ≤ t i r := fun i r ↦ by
    rw [sum_eq_card_activeSupSet hx i]
    dsimp only [t, v]
    change (k i : ℝ) - (θ : ℝ) * (if r.1 + 1 ≤ k i then 1 else 0) ≤
      ((min (k i) (r.1 + 1) : ℕ) : ℝ)
    split_ifs with hr
    · have hk_le : (k i : ℝ) ≤ (θ : ℝ) := by exact_mod_cast card_activeSupSet_le hx i
      linarith [Nat.cast_nonneg (α := ℝ) (min (k i) (r.1 + 1))]
    · rw [min_eq_left (by omega : k i ≤ r.1 + 1)]; norm_num
  have hz_sum : ∀ i r, ∑ j : S, z i j r = t i r := fun i r ↦ by
    have hset : ∑ j : S, z i j r = ∑ j ∈ activeSupSet x i, z i j r := by
      rw [← Finset.sum_subset (Finset.subset_univ (activeSupSet x i))]
      intro j _ hj; dsimp only [z]
      exact dite_eq_right_iff.mpr fun h ↦ False.elim (hj h)
    rw [hset, sum_finset_equiv (ord i)]
    have hterm : (∑ s : Fin (k i), z i (ord i s).1 r) =
        ∑ s : Fin (k i), if s.1 < r.1 + 1 then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs2 : (ord i s).1 ∈ activeSupSet x i := (ord i s).2
      dsimp only [z]
      split_ifs <;> simp_all [Subtype.coe_eta]
    rw [hterm, Finset.sum_boole, card_filter_fin_lt_eq_min]
  have hw_u : ∀ i j r, w i r ≤ u i j + M1 i * (1 - z i j r) := fun i j r ↦ by
    dsimp only [w, z]
    split_ifs with hr hj hs
    · have hu_le := hanti i (Nat.le_of_lt_succ hs : (ord i).symm ⟨j, hj⟩ ≤ ⟨r.1, hr⟩)
      simp only [Equiv.apply_symm_apply] at hu_le
      linarith
    · linarith [hM i (ord i ⟨r.1, hr⟩).1, hu i j]
    · linarith [hM i (ord i ⟨r.1, hr⟩).1, hu i j]
    · linarith [hu i j]
    · linarith [(hu i j).trans (hM i j), hu i j]
    · linarith [(hu i j).trans (hM i j), hu i j]
  have hw_M : ∀ i r, w i r ≤ M1 i * v i r := fun i r ↦ by
    dsimp only [w, v]
    split_ifs with h1 h2
    · simpa using hM i _
    · omega
    · omega
    · simp
  refine ⟨ord, hanti, z, t, v, w,
    ⟨hx, hz_le_x, ht_le, ht_ge_r, ht_ge_sum, hz_sum, hw_u, hw_M,
      fun i j r ↦ by dsimp only [z]; split_ifs <;> simp,
      fun i r ↦ by dsimp only [v]; split_ifs <;> simp,
      fun i r ↦ ⟨min (k i) (r.1 + 1), rfl⟩,
      fun i r ↦ by
        dsimp only [w]
        split_ifs
        · exact hu i _
        · exact le_rfl⟩, ?_⟩
  intro p₀ i
  have hrewrite :
      (∑ r : Fin θ, rankProb p₀ r.1 * w i r) =
        ∑ r : Fin θ, if h : r.1 < k i then rankProb p₀ r.1 * u i (ord i ⟨r.1, h⟩).1 else 0 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [w]
    split_ifs with h <;> simp
  rw [hrewrite]
  exact sum_fin_dite_lt (card_activeSupSet_le hx i) (fun s ↦ rankProb p₀ s.1 * u i (ord i s).1)

/-- Every binary feasible recommendation matrix lifts to an `[R-SP]`-feasible solution with the
same objective value (`objRSP = objE`). -/
theorem exists_isFeasibleRSP_of_isFeasibleRec [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} {p₀ : unitInterval} {u : D → S → ℝ} {M1 : D → ℝ}
    (hu : ∀ i j, 0 ≤ u i j) (hM : ∀ i j, u i j ≤ M1 i)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : D → S → Ω → ℝ}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {x : D → S → ℝ} (hx : IsFeasibleRec θ x) :
    ∃ z t v w, IsFeasibleRSP θ u M1 x z t v w ∧ objRSP (p₀ : ℝ) w = objE u ξ μ x := by
  obtain ⟨ord, hanti, z, t, v, w, hfeas, hsum⟩ :=
    lift_isFeasibleRec_to_isFeasibleRSP hu hM hx
  refine ⟨z, t, v, w, hfeas, ?_⟩
  rw [objRSP_def, objE_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsum (p₀ : ℝ) i,
    valE_eq_sum_rank_homo (hu i) (hLaw i) (hIndep i) x (ord i) (hanti i)]
  rfl

/-- Deterministic demand-wise upper bound for any `[R-SP]`-feasible solution against the sorted
descending utility sum on `activeSupSet x i`. -/
private lemma demand_objRSP_le_sorted [Fintype D] [Fintype S] {θ : ℕ} {p₀ : ℝ}
    (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) {u : D → S → ℝ} (hu : ∀ i j, 0 ≤ u i j) {M1 : D → ℝ}
    {x z t v w} (hfeas : IsFeasibleRSP θ u M1 x z t v w) (i : D)
    {ord : Fin (activeSupSet x i).card ≃ activeSupSet x i}
    (hanti : Antitone (fun s ↦ u i (ord s).1)) :
    ∑ r : Fin θ, rankProb p₀ r.1 * w i r ≤
      ∑ s : Fin (activeSupSet x i).card, rankProb p₀ s.1 * u i (ord s).1 := by
  classical
  rcases hfeas with ⟨hx, hz_le_x, -, ht_ge_r, -, hz_sum, hw_u, hw_M, hz_bin, hv_bin, -, hw_0⟩
  let k : ℕ := (activeSupSet x i).card
  have hw_le_rank : ∀ (r : Fin θ) (hr : r.1 < k), w i r ≤ u i (ord ⟨r.1, hr⟩).1 := by
    intro r hr
    rcases hv_bin i r with hv0 | hv1
    · rw [le_antisymm (by simpa [hv0] using hw_M i r) (hw_0 i r)]
      exact hu i _
    · have hr_le_t : (r.1 + 1 : ℝ) ≤ t i r := by simpa [hv1] using ht_ge_r i r
      let Z : Finset S := Finset.univ.filter (fun j ↦ z i j r = 1)
      have hZ_sub : Z ⊆ activeSupSet x i := fun j hj ↦ by
        have hle : (1 : ℝ) ≤ x i j := (Finset.mem_filter.mp hj).2 ▸ hz_le_x i j r
        rcases hx.1 i j with hx0 | hx1
        · linarith
        · exact mem_activeSupSet_iff.mpr hx1
      have hZ_card : (Z.card : ℝ) = t i r := by
        rw [← hz_sum i r]
        have hsum_ind : ∑ j : S, z i j r = ∑ j : S, if z i j r = 1 then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rcases hz_bin i j r with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [hsum_ind, Finset.sum_boole]
      have hcard_ge : r.1 + 1 ≤ Z.card := by exact_mod_cast hZ_card.symm ▸ hr_le_t
      let topR : Finset S :=
        (Finset.univ.filter (fun s : Fin k ↦ s.1 < r.1)).image (fun s ↦ (ord s).1)
      have htopR_card : topR.card ≤ r.1 :=
        (Finset.card_image_le).trans (card_filter_fin_lt k r.1 hr.le).le
      have hnot_sub : ¬ Z ⊆ topR := fun hsub ↦ by
        have := (Finset.card_le_card hsub).trans htopR_card
        omega
      obtain ⟨j, hjZ, hj_not_top⟩ := Finset.not_subset.mp hnot_sub
      have hj_act : j ∈ activeSupSet x i := hZ_sub hjZ
      have hj_z1 : z i j r = 1 := (Finset.mem_filter.mp hjZ).2
      let s := ord.symm ⟨j, hj_act⟩
      have hrs : ⟨r.1, hr⟩ ≤ s := by
        change r.1 ≤ s.1
        by_contra hlt
        push Not at hlt
        exact hj_not_top (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          congrArg Subtype.val (ord.apply_symm_apply ⟨j, hj_act⟩)⟩)
      have huj_le : u i j ≤ u i (ord ⟨r.1, hr⟩).1 := by
        have hsj : (ord s).1 = j := congrArg Subtype.val (ord.apply_symm_apply ⟨j, hj_act⟩)
        simpa [hsj] using hanti hrs
      exact (by simpa [hj_z1] using hw_u i j r : w i r ≤ u i j).trans huj_le
  have hw_eq_zero : ∀ (r : Fin θ), k ≤ r.1 → w i r = 0 := fun r hk ↦ by
    have hv0 : v i r = 0 := by
      rcases hv_bin i r with h0 | h1
      · exact h0
      · exfalso
        have hr_le_t : (r.1 + 1 : ℝ) ≤ t i r := by simpa [h1] using ht_ge_r i r
        have ht_le_x : t i r ≤ ∑ j : S, x i j := by
          rw [← hz_sum i r]
          exact Finset.sum_le_sum fun j _ ↦ hz_le_x i j r
        rw [sum_eq_card_activeSupSet hx i] at ht_le_x
        have hlt : (k : ℝ) < (r.1 + 1 : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hk
        linarith
    exact le_antisymm (by simpa [hv0] using hw_M i r) (hw_0 i r)
  calc
    ∑ r : Fin θ, rankProb p₀ r.1 * w i r
        ≤ ∑ r : Fin θ,
            if h : r.1 < k then rankProb p₀ r.1 * u i (ord ⟨r.1, h⟩).1 else 0 := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          by_cases h : r.1 < k
          · simp only [h, ↓reduceDIte]
            exact mul_le_mul_of_nonneg_left (hw_le_rank r h) (rankProb_nonneg hp0 hp1 r.1)
          · simp only [h, ↓reduceDIte, hw_eq_zero r (Nat.le_of_not_lt h), mul_zero, le_rfl]
    _ = ∑ s : Fin k, rankProb p₀ s.1 * u i (ord s).1 :=
          sum_fin_dite_lt (card_activeSupSet_le hx i)
            (fun s ↦ rankProb p₀ s.1 * u i (ord s).1)

/-- For ANY `[R-SP]`-feasible solution `(x, z, t, v, w)`, `objRSP p₀ w ≤ objE u ξ μ x`. This holds
unconditionally for all `p₀ : unitInterval` by pigeonhole rank bounding. -/
theorem objRSP_le_objE_of_isFeasibleRSP [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} {p₀ : unitInterval} {u : D → S → ℝ} {M1 : D → ℝ}
    (hu : ∀ i j, 0 ≤ u i j)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : D → S → Ω → ℝ}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {x : D → S → ℝ} {z : D → S → Fin θ → ℝ} {t v w : D → Fin θ → ℝ}
    (hfeas : IsFeasibleRSP θ u M1 x z t v w) :
    objRSP (p₀ : ℝ) w ≤ objE u ξ μ x := by
  rw [objRSP_def, objE_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨ord, hanti⟩ := exists_descending_equiv (u i) (activeSupSet x i)
  calc
    ∑ r : Fin θ, rankProb (p₀ : ℝ) r.1 * w i r
        ≤ ∑ s : Fin (activeSupSet x i).card, rankProb (p₀ : ℝ) s.1 * u i (ord s).1 :=
          demand_objRSP_le_sorted p₀.2.1 p₀.2.2 hu hfeas i hanti
    _ = valE u ξ μ x i := by
          rw [valE_eq_sum_rank_homo (hu i) (hLaw i) (hIndep i) x ord hanti]
          rfl

/-- `[R-SP]` always admits an optimal solution. -/
theorem exists_isOptimalRSP [Fintype D] [Fintype S] (θ : ℕ) (u : D → S → ℝ) (M1 : D → ℝ)
    (p₀ : unitInterval) (hu : ∀ i j, 0 ≤ u i j) (hM : ∀ i j, u i j ≤ M1 i) :
    ∃ x z t v w, IsOptimalRSP θ u M1 (p₀ : ℝ) x z t v w := by
  classical
  let sortedVal (x : D → S → ℝ) : ℝ := ∑ i : D,
    let ord := Classical.choose (exists_descending_equiv (u i) (activeSupSet x i))
    ∑ s : Fin (activeSupSet x i).card, rankProb (p₀ : ℝ) s.1 * u i (ord s).1
  obtain ⟨xstar, hxstar, hmax⟩ := exists_max_on_isFeasibleRec θ sortedVal
  obtain ⟨ord, hanti, z, t, v, w, hfeas, hsum⟩ :=
    lift_isFeasibleRec_to_isFeasibleRSP hu hM hxstar
  refine ⟨xstar, z, t, v, w, hfeas, fun x' z' t' v' w' hfeas' ↦ ?_⟩
  have hobj_eq : objRSP (p₀ : ℝ) w = sortedVal xstar := by
    rw [objRSP_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsum (p₀ : ℝ) i]
    let ord_c := Classical.choose (exists_descending_equiv (u i) (activeSupSet xstar i))
    have hanti_c : Antitone (fun s ↦ u i (ord_c s).1) :=
      Classical.choose_spec (exists_descending_equiv (u i) (activeSupSet xstar i))
    have heq_f : (fun s ↦ u i (ord i s).1) = (fun s ↦ u i (ord_c s).1) := by
      have h := Tuple.unique_antitone (f := fun s ↦ u i (ord i s).1)
        (σ := Equiv.refl _) (τ := ord_c.trans (ord i).symm)
        (hanti i) (by simpa [Function.comp_def] using hanti_c)
      simpa [Function.comp_def] using h
    dsimp only [sortedVal]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [congrFun heq_f s]
  have hobj_le : objRSP (p₀ : ℝ) w' ≤ sortedVal x' := by
    rw [objRSP_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let ord_c := Classical.choose (exists_descending_equiv (u i) (activeSupSet x' i))
    have hanti_c : Antitone (fun s ↦ u i (ord_c s).1) :=
      Classical.choose_spec (exists_descending_equiv (u i) (activeSupSet x' i))
    exact demand_objRSP_le_sorted p₀.2.1 p₀.2.2 hu hfeas' i hanti_c
  exact hobj_le.trans ((hmax x' hfeas'.to_isFeasibleRec).trans hobj_eq.ge)

/-- Optimal objective values of `[SP]` and `[R-SP]` coincide. -/
theorem objRSP_eq_objE_of_isOptimal [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} {p₀ : unitInterval} {u : D → S → ℝ} {M1 : D → ℝ}
    (hu : ∀ i j, 0 ≤ u i j) (hM : ∀ i j, u i j ≤ M1 i)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : D → S → Ω → ℝ}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {x_sp x_r : D → S → ℝ} {z : D → S → Fin θ → ℝ} {t v w : D → Fin θ → ℝ}
    (hsp : IsOptimalSP θ u ξ μ x_sp) (hrsp : IsOptimalRSP θ u M1 (p₀ : ℝ) x_r z t v w) :
    objRSP (p₀ : ℝ) w = objE u ξ μ x_sp := by
  refine le_antisymm
    ((objRSP_le_objE_of_isFeasibleRSP hu hLaw hIndep hrsp.1).trans
      (hsp.2 x_r hrsp.1.to_isFeasibleRec)) ?_
  obtain ⟨z', t', v', w', hfeas', hobj'⟩ :=
    exists_isFeasibleRSP_of_isFeasibleRec hu hM hLaw hIndep hsp.1
  exact hobj'.symm.trans_le (hrsp.2 x_sp z' t' v' w' hfeas')

/-- **Lemma 1 (Section 3.1)**: the set of optimal `x`-solutions of `[SP]` coincides with the
projection of the set of optimal solutions of `[R-SP]`. -/
theorem isOptimalSP_iff_exists_isOptimalRSP [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} {p₀ : unitInterval} {u : D → S → ℝ} {M1 : D → ℝ}
    (hu : ∀ i j, 0 ≤ u i j) (hM : ∀ i j, u i j ≤ M1 i)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : D → S → Ω → ℝ}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ)
    (x : D → S → ℝ) :
    IsOptimalSP θ u ξ μ x ↔ ∃ z t v w, IsOptimalRSP θ u M1 (p₀ : ℝ) x z t v w := by
  constructor
  · intro hsp
    obtain ⟨z, t, v, w, hfeas, hobj⟩ :=
      exists_isFeasibleRSP_of_isFeasibleRec hu hM hLaw hIndep hsp.1
    refine ⟨z, t, v, w, hfeas, fun x' z' t' v' w' hfeas' ↦ ?_⟩
    have h1 := objRSP_le_objE_of_isFeasibleRSP hu hLaw hIndep hfeas'
    have h2 := hsp.2 x' hfeas'.to_isFeasibleRec
    linarith
  · rintro ⟨z, t, v, w, hrsp⟩
    refine ⟨hrsp.1.to_isFeasibleRec, fun x' hx' ↦ ?_⟩
    obtain ⟨z', t', v', w', hfeas', hobj'⟩ :=
      exists_isFeasibleRSP_of_isFeasibleRec hu hM hLaw hIndep hx'
    have h1 := hrsp.2 x' z' t' v' w' hfeas'
    have h2 := objRSP_le_objE_of_isFeasibleRSP hu hLaw hIndep hrsp.1
    linarith

end RSPEquivalence

/-! ### Linear programming reformulation `[R-SP-LP]` and bipartite total unimodularity -/

section RSPLPFormulation

variable {D S : Type*}

/-- Feasibility polytope of the linear program `[R-SP-LP]`. -/
def IsFeasibleRSPLP [Fintype D] [Fintype S] (θ : ℕ) (y : D → S → Fin θ → ℝ) : Prop :=
  (∀ i j r, 0 ≤ y i j r ∧ y i j r ≤ 1) ∧
    (∀ j : S, ∑ i : D, ∑ r : Fin θ, y i j r ≤ 1) ∧
    (∀ i : D, ∀ r : Fin θ, ∑ j : S, y i j r ≤ 1)

lemma isFeasibleRSPLP_def [Fintype D] [Fintype S] (θ : ℕ) (y : D → S → Fin θ → ℝ) :
    IsFeasibleRSPLP θ y =
      ((∀ i j r, 0 ≤ y i j r ∧ y i j r ≤ 1) ∧
        (∀ j : S, ∑ i : D, ∑ r : Fin θ, y i j r ≤ 1) ∧
        (∀ i : D, ∀ r : Fin θ, ∑ j : S, y i j r ≤ 1)) := rfl

@[simp]
lemma isFeasibleRSPLP_iff [Fintype D] [Fintype S] {θ : ℕ} {y : D → S → Fin θ → ℝ} :
    IsFeasibleRSPLP θ y ↔
      (∀ i j r, 0 ≤ y i j r ∧ y i j r ≤ 1) ∧
        (∀ j : S, ∑ i : D, ∑ r : Fin θ, y i j r ≤ 1) ∧
        (∀ i : D, ∀ r : Fin θ, ∑ j : S, y i j r ≤ 1) := .rfl

/-- Binary restriction of `[R-SP-LP]` feasibility. -/
def IsFeasibleRSPLPInt [Fintype D] [Fintype S] (θ : ℕ) (y : D → S → Fin θ → ℝ) : Prop :=
  (∀ i j r, y i j r = 0 ∨ y i j r = 1) ∧
    (∀ j : S, ∑ i : D, ∑ r : Fin θ, y i j r ≤ 1) ∧
    (∀ i : D, ∀ r : Fin θ, ∑ j : S, y i j r ≤ 1)

lemma isFeasibleRSPLPInt_def [Fintype D] [Fintype S] (θ : ℕ) (y : D → S → Fin θ → ℝ) :
    IsFeasibleRSPLPInt θ y =
      ((∀ i j r, y i j r = 0 ∨ y i j r = 1) ∧
        (∀ j : S, ∑ i : D, ∑ r : Fin θ, y i j r ≤ 1) ∧
        (∀ i : D, ∀ r : Fin θ, ∑ j : S, y i j r ≤ 1)) := rfl

@[simp]
lemma isFeasibleRSPLPInt_iff [Fintype D] [Fintype S] {θ : ℕ} {y : D → S → Fin θ → ℝ} :
    IsFeasibleRSPLPInt θ y ↔
      (∀ i j r, y i j r = 0 ∨ y i j r = 1) ∧
        (∀ j : S, ∑ i : D, ∑ r : Fin θ, y i j r ≤ 1) ∧
        (∀ i : D, ∀ r : Fin θ, ∑ j : S, y i j r ≤ 1) := .rfl

theorem IsFeasibleRSPLP.nonneg [Fintype D] [Fintype S] {θ : ℕ} {y : D → S → Fin θ → ℝ}
    (hy : IsFeasibleRSPLP θ y) (i : D) (j : S) (r : Fin θ) : 0 ≤ y i j r :=
  (hy.1 i j r).1

theorem IsFeasibleRSPLP.le_one [Fintype D] [Fintype S] {θ : ℕ} {y : D → S → Fin θ → ℝ}
    (hy : IsFeasibleRSPLP θ y) (i : D) (j : S) (r : Fin θ) : y i j r ≤ 1 :=
  (hy.1 i j r).2

/-- The demand recommendation-budget bound `∑_{j, r} y i j r ≤ θ` follows automatically from
`IsFeasibleRSPLP`. -/
theorem IsFeasibleRSPLP.sum_demand_le [Fintype D] [Fintype S] {θ : ℕ} {y : D → S → Fin θ → ℝ}
    (hy : IsFeasibleRSPLP θ y) (i : D) :
    ∑ j : S, ∑ r : Fin θ, y i j r ≤ (θ : ℝ) := by
  calc
    ∑ j : S, ∑ r : Fin θ, y i j r = ∑ r : Fin θ, ∑ j : S, y i j r := Finset.sum_comm
    _ ≤ ∑ _r : Fin θ, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ hy.2.2 i r
    _ = (θ : ℝ) := by simp

theorem IsFeasibleRSPLPInt.to_isFeasibleRSPLP [Fintype D] [Fintype S] {θ : ℕ}
    {y : D → S → Fin θ → ℝ} (hy : IsFeasibleRSPLPInt θ y) : IsFeasibleRSPLP θ y := by
  refine ⟨fun i j r ↦ ?_, hy.2.1, hy.2.2⟩
  rcases hy.1 i j r with h0 | h1
  · simp [h0]
  · simp [h1]

theorem isFeasibleRSPLPInt_iff_isFeasibleRSPLP_and_binary [Fintype D] [Fintype S] {θ : ℕ}
    {y : D → S → Fin θ → ℝ} :
    IsFeasibleRSPLPInt θ y ↔ IsFeasibleRSPLP θ y ∧ ∀ i j r, y i j r = 0 ∨ y i j r = 1 :=
  ⟨fun h ↦ ⟨h.to_isFeasibleRSPLP, h.1⟩, fun ⟨h, hb⟩ ↦ ⟨hb, h.2.1, h.2.2⟩⟩

/-- Any binary `[R-SP-LP]` solution projects to a binary feasible recommendation matrix
`x i j = ∑ r, y i j r`. -/
theorem IsFeasibleRSPLPInt.to_isFeasibleRec [Fintype D] [Fintype S] {θ : ℕ}
    {y : D → S → Fin θ → ℝ} (hy : IsFeasibleRSPLPInt θ y) :
    IsFeasibleRec θ (fun i j ↦ ∑ r : Fin θ, y i j r) := by
  classical
  refine ⟨fun i j ↦ ?_, hy.to_isFeasibleRSPLP.sum_demand_le, fun j ↦ hy.2.1 j⟩
  let A : Finset (Fin θ) := Finset.univ.filter (fun r : Fin θ ↦ y i j r = 1)
  have hsum_card : ∑ r : Fin θ, y i j r = (A.card : ℝ) := by
    have hite : ∑ r : Fin θ, y i j r = ∑ r : Fin θ, if y i j r = 1 then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rcases hy.1 i j r with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hite, Finset.sum_boole]
  have hle1 : (A.card : ℝ) ≤ 1 := by
    rw [← hsum_card]
    exact (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun r _ ↦
      hy.to_isFeasibleRSPLP.nonneg i' j r) (Finset.mem_univ i)).trans (hy.2.1 j)
  have hcard_le : A.card ≤ 1 := by exact_mod_cast hle1
  change (∑ r : Fin θ, y i j r) = 0 ∨ (∑ r : Fin θ, y i j r) = 1
  rw [hsum_card]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le with h0 | h1
  · left; simp [h0]
  · right; simp [h1]

/-- Objective of `[R-SP-LP]`: `∑ i, ∑ j, ∑ r, rankProb p₀ r * u i j * y i j r`. -/
def objRSPLP [Fintype D] [Fintype S] {θ : ℕ} (u : D → S → ℝ) (p₀ : ℝ)
    (y : D → S → Fin θ → ℝ) : ℝ :=
  ∑ i : D, ∑ j : S, ∑ r : Fin θ, rankProb p₀ r.1 * u i j * y i j r

lemma objRSPLP_def [Fintype D] [Fintype S] {θ : ℕ} (u : D → S → ℝ) (p₀ : ℝ)
    (y : D → S → Fin θ → ℝ) :
    objRSPLP u p₀ y = ∑ i : D, ∑ j : S, ∑ r : Fin θ, rankProb p₀ r.1 * u i j * y i j r := rfl

/-- Optimality predicate for `[R-SP-LP]`. -/
def IsOptimalRSPLP [Fintype D] [Fintype S] (θ : ℕ) (u : D → S → ℝ) (p₀ : ℝ)
    (y : D → S → Fin θ → ℝ) : Prop :=
  IsFeasibleRSPLP θ y ∧ ∀ y', IsFeasibleRSPLP θ y' → objRSPLP u p₀ y' ≤ objRSPLP u p₀ y

lemma isOptimalRSPLP_def [Fintype D] [Fintype S] (θ : ℕ) (u : D → S → ℝ) (p₀ : ℝ)
    (y : D → S → Fin θ → ℝ) :
    IsOptimalRSPLP θ u p₀ y =
      (IsFeasibleRSPLP θ y ∧
        ∀ y', IsFeasibleRSPLP θ y' → objRSPLP u p₀ y' ≤ objRSPLP u p₀ y) := rfl

@[simp]
lemma isOptimalRSPLP_iff [Fintype D] [Fintype S] {θ : ℕ} {u : D → S → ℝ} {p₀ : ℝ}
    {y : D → S → Fin θ → ℝ} :
    IsOptimalRSPLP θ u p₀ y ↔
      IsFeasibleRSPLP θ y ∧ ∀ y', IsFeasibleRSPLP θ y' → objRSPLP u p₀ y' ≤ objRSPLP u p₀ y :=
  .rfl

/-- Optimality predicate for binary `[R-SP-LP]`. -/
def IsOptimalRSPLPInt [Fintype D] [Fintype S] (θ : ℕ) (u : D → S → ℝ) (p₀ : ℝ)
    (y : D → S → Fin θ → ℝ) : Prop :=
  IsFeasibleRSPLPInt θ y ∧
    ∀ y', IsFeasibleRSPLPInt θ y' → objRSPLP u p₀ y' ≤ objRSPLP u p₀ y

lemma isOptimalRSPLPInt_def [Fintype D] [Fintype S] (θ : ℕ) (u : D → S → ℝ) (p₀ : ℝ)
    (y : D → S → Fin θ → ℝ) :
    IsOptimalRSPLPInt θ u p₀ y =
      (IsFeasibleRSPLPInt θ y ∧
        ∀ y', IsFeasibleRSPLPInt θ y' → objRSPLP u p₀ y' ≤ objRSPLP u p₀ y) := rfl

@[simp]
lemma isOptimalRSPLPInt_iff [Fintype D] [Fintype S] {θ : ℕ} {u : D → S → ℝ} {p₀ : ℝ}
    {y : D → S → Fin θ → ℝ} :
    IsOptimalRSPLPInt θ u p₀ y ↔
      IsFeasibleRSPLPInt θ y ∧
        ∀ y', IsFeasibleRSPLPInt θ y' → objRSPLP u p₀ y' ≤ objRSPLP u p₀ y := .rfl

end RSPLPFormulation

/-! ### Bipartite total unimodularity and Hoffman–Kruskal integrality of `[R-SP-LP]` -/

section TotalUnimodularity

/-- Any integer `{0, 1}`-matrix whose rows split as `U ⊕ V` with at most one nonzero entry per
column in each part is totally unimodular. -/
theorem isTotallyUnimodular_bipartiteInc {U V E : Type*} {A : Matrix (U ⊕ V) E ℤ}
    (h01 : ∀ k e, A k e = 0 ∨ A k e = 1)
    (hleft : ∀ e u₁ u₂, A (Sum.inl u₁) e ≠ 0 → A (Sum.inl u₂) e ≠ 0 → u₁ = u₂)
    (hright : ∀ e v₁ v₂, A (Sum.inr v₁) e ≠ 0 → A (Sum.inr v₂) e ≠ 0 → v₁ = v₂) :
    A.IsTotallyUnimodular := by
  refine Matrix.isTotallyUnimodular_of_row_bipartition ?_ ?_ (Set.range Sum.inl) ?_ ?_
  · intro k e
    rcases h01 k e with h0 | h1
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by simp [h1]⟩
  · intro e k₁ k₂ k₃ hk₁ hk₂ hk₃
    rcases k₁ with u₁ | v₁ <;> rcases k₂ with u₂ | v₂ <;> rcases k₃ with u₃ | v₃
    · exact Or.inl (congrArg Sum.inl (hleft e u₁ u₂ hk₁ hk₂))
    · exact Or.inl (congrArg Sum.inl (hleft e u₁ u₂ hk₁ hk₂))
    · exact Or.inr (Or.inl (congrArg Sum.inl (hleft e u₁ u₃ hk₁ hk₃)))
    · exact Or.inr (Or.inr (congrArg Sum.inr (hright e v₂ v₃ hk₂ hk₃)))
    · exact Or.inr (Or.inr (congrArg Sum.inl (hleft e u₂ u₃ hk₂ hk₃)))
    · exact Or.inr (Or.inl (congrArg Sum.inr (hright e v₁ v₃ hk₁ hk₃)))
    · exact Or.inl (congrArg Sum.inr (hright e v₁ v₂ hk₁ hk₂))
    · exact Or.inl (congrArg Sum.inr (hright e v₁ v₂ hk₁ hk₂))
  · intro e k₁ k₂ hne hk₁ heq
    have hk₂ : A k₂ e ≠ 0 := heq ▸ hk₁
    rcases k₁ with u₁ | v₁ <;> rcases k₂ with u₂ | v₂
    · exact False.elim (hne (congrArg Sum.inl (hleft e u₁ u₂ hk₁ hk₂)))
    · simp
    · simp
    · exact False.elim (hne (congrArg Sum.inr (hright e v₁ v₂ hk₁ hk₂)))
  · intro e k₁ k₂ _ hk₁ hopp
    have hk₁_eq : A k₁ e = 1 := (h01 k₁ e).resolve_left hk₁
    rcases h01 k₂ e with hk₂ | hk₂ <;> omega

/-- Constraint matrix of `[R-SP-LP]`, with rows indexed by `S ⊕ (D × Fin θ)` and columns by
`D × S × Fin θ`. -/
noncomputable def rspLPMatrix (D S : Type*) (θ : ℕ) :
    Matrix (S ⊕ (D × Fin θ)) (D × S × Fin θ) ℤ := by
  classical
  exact Matrix.of fun row col ↦
    match row with
    | Sum.inl j => if col.2.1 = j then 1 else 0
    | Sum.inr (i, r) => if col.1 = i ∧ col.2.2 = r then 1 else 0

lemma rspLPMatrix_apply_inl_of_eq (D S : Type*) (θ : ℕ) {j : S} {e : D × S × Fin θ}
    (h : e.2.1 = j) : rspLPMatrix D S θ (Sum.inl j) e = 1 := by
  classical simp [rspLPMatrix, h]

lemma rspLPMatrix_apply_inl_of_ne (D S : Type*) (θ : ℕ) {j : S} {e : D × S × Fin θ}
    (h : e.2.1 ≠ j) : rspLPMatrix D S θ (Sum.inl j) e = 0 := by
  classical simp [rspLPMatrix, h]

lemma rspLPMatrix_apply_inr_of_eq (D S : Type*) (θ : ℕ) {i : D} {r : Fin θ}
    {e : D × S × Fin θ} (h : e.1 = i ∧ e.2.2 = r) :
    rspLPMatrix D S θ (Sum.inr (i, r)) e = 1 := by
  classical simp [rspLPMatrix, h]

lemma rspLPMatrix_apply_inr_of_ne (D S : Type*) (θ : ℕ) {i : D} {r : Fin θ}
    {e : D × S × Fin θ} (h : ¬ (e.1 = i ∧ e.2.2 = r)) :
    rspLPMatrix D S θ (Sum.inr (i, r)) e = 0 := by
  classical simp [rspLPMatrix, h]

/-- The constraint matrix `rspLPMatrix D S θ` is totally unimodular. -/
theorem rspLPMatrix_isTotallyUnimodular (D S : Type*) (θ : ℕ) :
    (rspLPMatrix D S θ).IsTotallyUnimodular := by
  classical
  refine isTotallyUnimodular_bipartiteInc ?_ ?_ ?_
  · rintro (j | ⟨i, r⟩) e
    · by_cases h : e.2.1 = j
      · exact Or.inr (rspLPMatrix_apply_inl_of_eq D S θ h)
      · exact Or.inl (rspLPMatrix_apply_inl_of_ne D S θ h)
    · by_cases h : e.1 = i ∧ e.2.2 = r
      · exact Or.inr (rspLPMatrix_apply_inr_of_eq D S θ h)
      · exact Or.inl (rspLPMatrix_apply_inr_of_ne D S θ h)
  · intro e u₁ u₂ hu₁ hu₂
    by_cases h1 : e.2.1 = u₁
    · by_cases h2 : e.2.1 = u₂
      · exact h1.symm.trans h2
      · exact False.elim (hu₂ (rspLPMatrix_apply_inl_of_ne D S θ h2))
    · exact False.elim (hu₁ (rspLPMatrix_apply_inl_of_ne D S θ h1))
  · rintro e ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ hv₁ hv₂
    by_cases h1 : e.1 = i₁ ∧ e.2.2 = r₁
    · by_cases h2 : e.1 = i₂ ∧ e.2.2 = r₂
      · exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
      · exact False.elim (hv₂ (rspLPMatrix_apply_inr_of_ne D S θ h2))
    · exact False.elim (hv₁ (rspLPMatrix_apply_inr_of_ne D S θ h1))

lemma rspLPMatrix_apply_inl_self (D S : Type*) (θ : ℕ) (i : D) (j : S) (r : Fin θ) :
    rspLPMatrix D S θ (Sum.inl j) (i, j, r) = 1 :=
  rspLPMatrix_apply_inl_of_eq D S θ rfl

lemma rspLPMatrix_apply_inl_ne (D S : Type*) (θ : ℕ) {j j' : S} (i : D) (r : Fin θ)
    (h : j' ≠ j) : rspLPMatrix D S θ (Sum.inl j) (i, j', r) = 0 :=
  rspLPMatrix_apply_inl_of_ne D S θ h

lemma rspLPMatrix_apply_inr_self (D S : Type*) (θ : ℕ) (i : D) (j : S) (r : Fin θ) :
    rspLPMatrix D S θ (Sum.inr (i, r)) (i, j, r) = 1 :=
  rspLPMatrix_apply_inr_of_eq D S θ ⟨rfl, rfl⟩

lemma rspLPMatrix_apply_inr_ne (D S : Type*) (θ : ℕ) {i i' : D} (j : S) {r r' : Fin θ}
    (h : ¬ (i' = i ∧ r' = r)) : rspLPMatrix D S θ (Sum.inr (i, r)) (i', j, r') = 0 :=
  rspLPMatrix_apply_inr_of_ne D S θ h

theorem rspLPMatrix_mulVec_inl {D S : Type*} [Fintype D] [Fintype S] (θ : ℕ)
    (v : D × S × Fin θ → ℝ) (j : S) :
    ((rspLPMatrix D S θ).map (Int.cast : ℤ → ℝ) *ᵥ v) (Sum.inl j) =
      ∑ i : D, ∑ r : Fin θ, v (i, j, r) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
  · exact Finset.sum_congr rfl fun r _ ↦ by
      rw [rspLPMatrix_apply_inl_self, Int.cast_one, one_mul]
  · exact fun j' _ hj' ↦ Finset.sum_eq_zero fun r _ ↦ by
      rw [rspLPMatrix_apply_inl_ne D S θ i r hj', Int.cast_zero, zero_mul]
  · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))

theorem rspLPMatrix_mulVec_inr {D S : Type*} [Fintype D] [Fintype S] (θ : ℕ)
    (v : D × S × Fin θ → ℝ) (i : D) (r : Fin θ) :
    ((rspLPMatrix D S θ).map (Int.cast : ℤ → ℝ) *ᵥ v) (Sum.inr (i, r)) =
      ∑ j : S, v (i, j, r) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single r]
    · rw [rspLPMatrix_apply_inr_self, Int.cast_one, one_mul]
    · exact fun r' _ hr' ↦ by
        rw [rspLPMatrix_apply_inr_ne D S θ j (fun h ↦ hr' h.2), Int.cast_zero, zero_mul]
    · exact fun hr ↦ False.elim (hr (Finset.mem_univ r))
  · exact fun i' _ hi' ↦ by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r' _ ↦ by
        rw [rspLPMatrix_apply_inr_ne D S θ j (fun h ↦ hi' h.1), Int.cast_zero, zero_mul]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

/-- Polytope of `[R-SP-LP]` in the flattened coordinate space `D × S × Fin θ → ℝ`. -/
def rspLPPolytope (D S : Type*) (θ : ℕ) [Fintype D] [Fintype S] :
    Set (D × S × Fin θ → ℝ) :=
  {v | (∀ e, 0 ≤ v e ∧ v e ≤ 1) ∧
    ∀ row, ((rspLPMatrix D S θ).map (Int.cast : ℤ → ℝ) *ᵥ v) row ≤ 1}

lemma rspLPPolytope_def (D S : Type*) (θ : ℕ) [Fintype D] [Fintype S] :
    rspLPPolytope D S θ =
      {v | (∀ e, 0 ≤ v e ∧ v e ≤ 1) ∧
        ∀ row, ((rspLPMatrix D S θ).map (Int.cast : ℤ → ℝ) *ᵥ v) row ≤ 1} := rfl

@[simp]
lemma mem_rspLPPolytope_iff {D S : Type*} [Fintype D] [Fintype S] {θ : ℕ}
    {v : D × S × Fin θ → ℝ} :
    v ∈ rspLPPolytope D S θ ↔
      (∀ e, 0 ≤ v e ∧ v e ≤ 1) ∧
        ∀ row, ((rspLPMatrix D S θ).map (Int.cast : ℤ → ℝ) *ᵥ v) row ≤ 1 := .rfl

private lemma rspLPPolytope_eq_box_inter (D S : Type*) (θ : ℕ) [Fintype D] [Fintype S] :
    rspLPPolytope D S θ =
      {v : D × S × Fin θ → ℝ |
        (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ v ∧ v ≤ (fun _ ↦ ((1 : ℤ) : ℝ)) ∧
        (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ (rspLPMatrix D S θ).map (Int.cast : ℤ → ℝ) *ᵥ v ∧
        (rspLPMatrix D S θ).map (Int.cast : ℤ → ℝ) *ᵥ v ≤ (fun _ ↦ ((1 : ℤ) : ℝ))} := by
  ext v
  rw [mem_rspLPPolytope_iff, Set.mem_ofPred_eq]
  simp only [Int.cast_zero, Int.cast_one, Pi.le_def]
  refine ⟨fun ⟨hv, hrow⟩ ↦ ⟨fun e ↦ (hv e).1, fun e ↦ (hv e).2, fun row ↦ ?_, hrow⟩,
    fun ⟨h0, h1, _, hrow⟩ ↦ ⟨fun e ↦ ⟨h0 e, h1 e⟩, hrow⟩⟩
  rcases row with j | ⟨i, r⟩
  · rw [rspLPMatrix_mulVec_inl]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun r _ ↦ (hv (i, j, r)).1
  · rw [rspLPMatrix_mulVec_inr]
    exact Finset.sum_nonneg fun j _ ↦ (hv (i, j, r)).1

/-- **Extreme-point integrality of `[R-SP-LP]`**: every extreme point of `rspLPPolytope D S θ` is
an integer lattice point. -/
theorem extremePoints_rspLPPolytope_subset_intPoints (D S : Type*) (θ : ℕ)
    [Fintype D] [Fintype S] :
    Set.extremePoints ℝ (rspLPPolytope D S θ) ⊆ intPoints (D × S × Fin θ) := by
  rw [rspLPPolytope_eq_box_inter]
  exact (rspLPMatrix_isTotallyUnimodular D S θ).extremePoints_box_inter_subset_intPoints 0 1 0 1

/-- **Integer-hull exactness of `[R-SP-LP]`**: `integerHull (rspLPPolytope D S θ)` equals
`rspLPPolytope D S θ`. -/
theorem integerHull_rspLPPolytope_eq (D S : Type*) (θ : ℕ) [Fintype D] [Fintype S] :
    integerHull (rspLPPolytope D S θ) = rspLPPolytope D S θ := by
  rw [rspLPPolytope_eq_box_inter]
  exact (rspLPMatrix_isTotallyUnimodular D S θ).integerHull_box_inter_eq 0 1 0 1

/-- Flattens `y : D → S → Fin θ → ℝ` to a coordinate vector in `D × S × Fin θ → ℝ`. -/
def flattenLP {D S : Type*} {θ : ℕ} (y : D → S → Fin θ → ℝ) : D × S × Fin θ → ℝ :=
  fun e ↦ y e.1 e.2.1 e.2.2

/-- Unflattens a coordinate vector in `D × S × Fin θ → ℝ` to `D → S → Fin θ → ℝ`. -/
def unflattenLP {D S : Type*} {θ : ℕ} (v : D × S × Fin θ → ℝ) : D → S → Fin θ → ℝ :=
  fun i j r ↦ v (i, j, r)

@[simp]
lemma flattenLP_unflattenLP {D S : Type*} {θ : ℕ} (v : D × S × Fin θ → ℝ) :
    flattenLP (unflattenLP v) = v := rfl

@[simp]
lemma unflattenLP_flattenLP {D S : Type*} {θ : ℕ} (y : D → S → Fin θ → ℝ) :
    unflattenLP (flattenLP y) = y := rfl

lemma mem_rspLPPolytope_iff_isFeasibleRSPLP {D S : Type*} [Fintype D] [Fintype S] {θ : ℕ}
    {v : D × S × Fin θ → ℝ} :
    v ∈ rspLPPolytope D S θ ↔ IsFeasibleRSPLP θ (unflattenLP v) := by
  rw [mem_rspLPPolytope_iff, isFeasibleRSPLP_iff]
  constructor
  · rintro ⟨hv, hrow⟩
    refine ⟨fun i j r ↦ hv (i, j, r), fun j ↦ ?_, fun i r ↦ ?_⟩
    · simpa [unflattenLP, rspLPMatrix_mulVec_inl] using hrow (Sum.inl j)
    · simpa [unflattenLP, rspLPMatrix_mulVec_inr] using hrow (Sum.inr (i, r))
  · rintro ⟨hy, hj, hir⟩
    refine ⟨fun ⟨i, j, r⟩ ↦ hy i j r, ?_⟩
    rintro (j | ⟨i, r⟩)
    · simpa [unflattenLP, rspLPMatrix_mulVec_inl] using hj j
    · simpa [unflattenLP, rspLPMatrix_mulVec_inr] using hir i r

lemma mem_rspLPPolytope_inter_intPoints_iff_isFeasibleRSPLPInt {D S : Type*} [Fintype D]
    [Fintype S] {θ : ℕ} {v : D × S × Fin θ → ℝ} :
    v ∈ rspLPPolytope D S θ ∩ intPoints (D × S × Fin θ) ↔
      IsFeasibleRSPLPInt θ (unflattenLP v) := by
  rw [Set.mem_inter_iff, mem_rspLPPolytope_iff_isFeasibleRSPLP,
    isFeasibleRSPLPInt_iff_isFeasibleRSPLP_and_binary]
  refine and_congr_right fun hfeas ↦ ?_
  rw [mem_intPoints_iff]
  constructor
  · intro hv i j r
    obtain ⟨z, hz⟩ := hv (i, j, r)
    have h01 := hfeas.1 i j r
    simp only [unflattenLP] at h01 ⊢
    rw [← hz] at h01
    have hz0 : 0 ≤ z := by exact_mod_cast h01.1
    have hz1 : z ≤ 1 := by exact_mod_cast h01.2
    have hz01 : z = 0 ∨ z = 1 := by omega
    rcases hz01 with rfl | rfl <;> simp [← hz]
  · intro hbin ⟨i, j, r⟩
    rcases hbin i j r with h0 | h1
    · exact ⟨0, by simpa [unflattenLP] using h0.symm⟩
    · exact ⟨1, by simpa [unflattenLP] using h1.symm⟩

end TotalUnimodularity

/-! ### Exact equivalence between `[R-SP-LP]`, `[SP]`, and `[R-SP]` -/

section Corollary0Equivalence

variable {D S Ω : Type*}

private def boolToRealLP {θ : ℕ} (b : D → S → Fin θ → Bool) : D → S → Fin θ → ℝ :=
  fun i j r ↦ if b i j r then 1 else 0

private noncomputable def realToBoolLP {θ : ℕ} (y : D → S → Fin θ → ℝ) :
    D → S → Fin θ → Bool := by
  classical exact fun i j r ↦ decide (y i j r = 1)

private lemma boolToRealLP_realToBoolLP {θ : ℕ} {y : D → S → Fin θ → ℝ}
    (hy : ∀ i j r, y i j r = 0 ∨ y i j r = 1) :
    boolToRealLP (realToBoolLP y) = y := by
  classical
  ext i j r
  rcases hy i j r with h0 | h1
  · simp [boolToRealLP, realToBoolLP, h0]
  · simp [boolToRealLP, realToBoolLP, h1]

/-- Binary `[R-SP-LP]` always admits an optimal solution. -/
theorem exists_isOptimalRSPLPInt [Fintype D] [Fintype S] (θ : ℕ) (u : D → S → ℝ) (p₀ : ℝ) :
    ∃ y : D → S → Fin θ → ℝ, IsOptimalRSPLPInt θ u p₀ y := by
  classical
  let F : Finset (D → S → Fin θ → Bool) :=
    Finset.univ.filter (fun b ↦ IsFeasibleRSPLPInt θ (boolToRealLP b))
  have hFne : F.Nonempty := ⟨fun _ _ _ ↦ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simp [boolToRealLP]⟩⟩
  obtain ⟨bstar, hbstar, hmax⟩ :=
    Finset.exists_max_image F (fun b ↦ objRSPLP u p₀ (boolToRealLP b)) hFne
  refine ⟨boolToRealLP bstar, (Finset.mem_filter.mp hbstar).2, fun y' hy' ↦ ?_⟩
  let b' := realToBoolLP y'
  have hb'_eq : boolToRealLP b' = y' := boolToRealLP_realToBoolLP hy'.1
  have hb'_mem : b' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hb'_eq]⟩
  simpa [hb'_eq] using hmax b' hb'_mem

/-- Any binary optimal solution of `[R-SP-LP]` is optimal over the entire fractional polytope
`[R-SP-LP]`, by total unimodularity (`integerHull_rspLPPolytope_eq`). -/
theorem IsOptimalRSPLPInt.to_isOptimalRSPLP [Fintype D] [Fintype S] {θ : ℕ} {u : D → S → ℝ}
    {p₀ : ℝ} {y : D → S → Fin θ → ℝ} (hy : IsOptimalRSPLPInt θ u p₀ y) :
    IsOptimalRSPLP θ u p₀ y := by
  refine ⟨hy.1.to_isFeasibleRSPLP, fun y' hy' ↦ ?_⟩
  let L : (D × S × Fin θ → ℝ) → ℝ := fun v ↦ objRSPLP u p₀ (unflattenLP v)
  let H : Set (D × S × Fin θ → ℝ) := {v | L v ≤ objRSPLP u p₀ y}
  have hconvH : Convex ℝ H := fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ by
    have hlin : L (a • v₁ + b • v₂) = a * L v₁ + b * L v₂ := by
      simp only [L, objRSPLP_def, unflattenLP, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_add, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_ <;>
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
    change L (a • v₁ + b • v₂) ≤ objRSPLP u p₀ y
    calc
      L (a • v₁ + b • v₂) = a * L v₁ + b * L v₂ := hlin
      _ ≤ a * objRSPLP u p₀ y + b * objRSPLP u p₀ y :=
        add_le_add (mul_le_mul_of_nonneg_left (Set.mem_ofPred_eq.mp hv₁) ha)
          (mul_le_mul_of_nonneg_left (Set.mem_ofPred_eq.mp hv₂) hb)
      _ = (a + b) * objRSPLP u p₀ y := by ring
      _ = objRSPLP u p₀ y := by rw [hab, one_mul]
  have hsub : rspLPPolytope D S θ ∩ intPoints (D × S × Fin θ) ⊆ H := fun v hv ↦
    hy.2 (unflattenLP v) (mem_rspLPPolytope_inter_intPoints_iff_isFeasibleRSPLPInt.mp hv)
  have hhull_sub : integerHull (rspLPPolytope D S θ) ⊆ H :=
    integerHull_def _ ▸ convexHull_min hsub hconvH
  have hv_mem : flattenLP y' ∈ rspLPPolytope D S θ := by
    rw [mem_rspLPPolytope_iff_isFeasibleRSPLP, unflattenLP_flattenLP]
    exact hy'
  rw [← integerHull_rspLPPolytope_eq D S θ] at hv_mem
  simpa [H, L] using hhull_sub hv_mem

/-- The linear program `[R-SP-LP]` always admits an optimal solution. -/
theorem exists_isOptimalRSPLP [Fintype D] [Fintype S] (θ : ℕ) (u : D → S → ℝ) (p₀ : ℝ) :
    ∃ y : D → S → Fin θ → ℝ, IsOptimalRSPLP θ u p₀ y := by
  obtain ⟨y, hy⟩ := exists_isOptimalRSPLPInt θ u p₀
  exact ⟨y, hy.to_isOptimalRSPLP⟩

/-- Telescoping identity for finite backward differences on `Fin θ`. -/
private lemma sum_Ici_diff_eq (θ : ℕ) (a : ℕ → ℝ) (r : Fin θ) :
    ∑ m ∈ Finset.Ici r, (a m.1 - if m.1 + 1 < θ then a (m.1 + 1) else 0) = a r.1 := by
  let c : ℕ → ℝ := fun k ↦ if k < θ then a k else 0
  have hterm : ∀ m : Fin θ,
      (a m.1 - if m.1 + 1 < θ then a (m.1 + 1) else 0) = c m.1 - c (m.1 + 1) := fun m ↦ by
    simp [c, m.2]
  simp_rw [hterm]
  have hbij :
      ∑ m ∈ Finset.Ici r, (c m.1 - c (m.1 + 1)) =
        ∑ k ∈ Finset.Ico r.1 θ, (c k - c (k + 1)) := by
    refine Finset.sum_bij (fun m _ ↦ m.1) (fun m hm ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext h) ?_ (fun _ _ ↦ rfl)
    · have hrm : r ≤ m := Finset.mem_Ici.mp hm
      exact Finset.mem_Ico.mpr ⟨hrm, m.2⟩
    · intro k hk
      obtain ⟨hrk, hkθ⟩ := Finset.mem_Ico.mp hk
      exact ⟨⟨k, hkθ⟩, Finset.mem_Ici.mpr hrk, rfl⟩
  rw [hbij]
  have htele : ∀ n : ℕ,
      ∑ k ∈ Finset.Ico r.1 (r.1 + n), (c k - c (k + 1)) = c r.1 - c (r.1 + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]; ring
  have heq := htele (θ - r.1)
  rw [show r.1 + (θ - r.1) = θ by omega] at heq
  rw [heq]
  simp [c, r.2]

/-- Abel partial summation formula on `Fin θ`. -/
private lemma sum_mul_eq_abel (θ : ℕ) (a : ℕ → ℝ) (B : Fin θ → ℝ) :
    ∑ r : Fin θ, a r.1 * B r =
      ∑ m : Fin θ,
        (a m.1 - if m.1 + 1 < θ then a (m.1 + 1) else 0) * ∑ r ∈ Finset.Iic m, B r := by
  let Δ : Fin θ → ℝ := fun m ↦ a m.1 - if m.1 + 1 < θ then a (m.1 + 1) else 0
  calc
    ∑ r : Fin θ, a r.1 * B r
        = ∑ r : Fin θ, (∑ m ∈ Finset.Ici r, Δ m) * B r :=
          Finset.sum_congr rfl fun r _ ↦ by rw [sum_Ici_diff_eq θ a r]
    _ = ∑ r : Fin θ, ∑ m : Fin θ, if r ≤ m then Δ m * B r else 0 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hflt : Finset.Ici r = Finset.univ.filter (fun m : Fin θ ↦ r ≤ m) := by ext; simp
          rw [hflt, Finset.sum_filter, Finset.sum_mul]
          simp_rw [ite_mul, zero_mul]
    _ = ∑ m : Fin θ, ∑ r : Fin θ, if r ≤ m then Δ m * B r else 0 := Finset.sum_comm
    _ = ∑ m : Fin θ, Δ m * ∑ r ∈ Finset.Iic m, B r := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hflt : Finset.Iic m = Finset.univ.filter (fun r : Fin θ ↦ r ≤ m) := by ext; simp
          rw [hflt, Finset.sum_filter, Finset.mul_sum]
          simp_rw [mul_ite, mul_zero]

/-- For any binary `[R-SP-LP]`-feasible `y`, the projected binary recommendation
`x_y i j = ∑ r, y i j r` satisfies `IsFeasibleRec θ x_y` and `objRSPLP u p₀ y ≤ objE u ξ μ x_y`
by Abel partial summation and descending utility sorting. -/
theorem objRSPLP_le_objE_of_isFeasibleRSPLPInt [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} {p₀ : unitInterval} {u : D → S → ℝ} (hu : ∀ i j, 0 ≤ u i j)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : D → S → Ω → ℝ}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {y : D → S → Fin θ → ℝ} (hy : IsFeasibleRSPLPInt θ y) :
    let x_y : D → S → ℝ := fun i j ↦ ∑ r : Fin θ, y i j r
    IsFeasibleRec θ x_y ∧ objRSPLP u (p₀ : ℝ) y ≤ objE u ξ μ x_y := by
  classical
  intro x_y
  have hx : IsFeasibleRec θ x_y := hy.to_isFeasibleRec
  refine ⟨hx, ?_⟩
  rw [objRSPLP_def, objE_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨ord, hanti⟩ := exists_descending_equiv (u i) (activeSupSet x_y i)
  rw [valE_eq_sum_rank_homo (hu i) (hLaw i) (hIndep i) x_y ord hanti]
  let k : ℕ := (activeSupSet x_y i).card
  let B : Fin θ → ℝ := fun r ↦ ∑ j : S, u i j * y i j r
  let B' : Fin θ → ℝ := fun r ↦ if h : r.1 < k then u i (ord ⟨r.1, h⟩).1 else 0
  have hlhs_eq :
      ∑ j : S, ∑ r : Fin θ, rankProb (p₀ : ℝ) r.1 * u i j * y i j r =
        ∑ r : Fin θ, rankProb (p₀ : ℝ) r.1 * B r := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [B, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs_eq :
      ∑ s : Fin k, ((p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ s.1) * u i (ord s).1 =
        ∑ r : Fin θ, rankProb (p₀ : ℝ) r.1 * B' r := by
    have hrew :
        (∑ r : Fin θ, rankProb (p₀ : ℝ) r.1 * B' r) =
          ∑ r : Fin θ,
            if h : r.1 < k then ((p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ r.1) * u i (ord ⟨r.1, h⟩).1 else 0 :=
      Finset.sum_congr rfl fun r _ ↦ by dsimp only [B']; split_ifs <;> simp [rankProb]
    rw [hrew]
    exact (sum_fin_dite_lt (card_activeSupSet_le hx i)
      (fun s ↦ ((p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ s.1) * u i (ord s).1)).symm
  rw [hlhs_eq, hrhs_eq, sum_mul_eq_abel θ (rankProb (p₀ : ℝ)) B,
    sum_mul_eq_abel θ (rankProb (p₀ : ℝ)) B']
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hΔ_nonneg :
      0 ≤ rankProb (p₀ : ℝ) m.1 - if m.1 + 1 < θ then rankProb (p₀ : ℝ) (m.1 + 1) else 0 := by
    split_ifs with hm
    · exact sub_nonneg.mpr (rankProb_antitone p₀.2.1 p₀.2.2 (Nat.le_succ m.1))
    · exact sub_nonneg.mpr (rankProb_nonneg p₀.2.1 p₀.2.2 m.1)
  refine mul_le_mul_of_nonneg_left ?_ hΔ_nonneg
  let c : Fin k → ℝ := fun s ↦ ∑ r ∈ Finset.Iic m, y i (ord s).1 r
  have hc_nonneg : ∀ s, 0 ≤ c s := fun s ↦
    Finset.sum_nonneg fun r _ ↦ hy.to_isFeasibleRSPLP.nonneg i (ord s).1 r
  have hc_le_one : ∀ s, c s ≤ 1 := fun s ↦ by
    have hle : c s ≤ x_y i (ord s).1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun r _ _ ↦ hy.to_isFeasibleRSPLP.nonneg i (ord s).1 r
    have h1 : x_y i (ord s).1 = 1 := mem_activeSupSet_iff.mp (ord s).2
    linarith
  have hsum_B : ∑ r ∈ Finset.Iic m, B r = ∑ s : Fin k, u i (ord s).1 * c s := by
    have hcomm : ∑ r ∈ Finset.Iic m, B r = ∑ j : S, u i j * ∑ r ∈ Finset.Iic m, y i j r := by
      simp only [B]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    have hsub :
        (∑ j : S, u i j * ∑ r ∈ Finset.Iic m, y i j r) =
          ∑ j ∈ activeSupSet x_y i, u i j * ∑ r ∈ Finset.Iic m, y i j r := by
      rw [← Finset.sum_subset (Finset.subset_univ (activeSupSet x_y i))]
      intro j _ hj
      have hx0 : x_y i j = 0 := by
        rcases hx.1 i j with h0 | h1
        · exact h0
        · exact False.elim (hj (mem_activeSupSet_iff.mpr h1))
      have hy0 : ∀ r : Fin θ, y i j r = 0 := fun r ↦ le_antisymm
        ((Finset.single_le_sum (fun r' _ ↦ hy.to_isFeasibleRSPLP.nonneg i j r')
          (Finset.mem_univ r)).trans_eq hx0)
        (hy.to_isFeasibleRSPLP.nonneg i j r)
      simp [hy0]
    rw [hcomm, hsub, sum_finset_equiv ord (fun j ↦ u i j * ∑ r ∈ Finset.Iic m, y i j r)]
  let t : ℕ := min k (m.1 + 1)
  have ht_le_k : t ≤ k := min_le_left k (m.1 + 1)
  have ht_le_m : t ≤ m.1 + 1 := min_le_right k (m.1 + 1)
  have hsum_c_le : ∑ s : Fin k, c s ≤ (t : ℝ) := by
    have h1 : ∑ s : Fin k, c s ≤ (k : ℝ) :=
      (Finset.sum_le_sum fun s _ ↦ hc_le_one s).trans (by simp)
    have h2 : ∑ s : Fin k, c s ≤ (m.1 + 1 : ℝ) := by
      calc
        ∑ s : Fin k, c s = ∑ r ∈ Finset.Iic m, ∑ s : Fin k, y i (ord s).1 r := Finset.sum_comm
        _ ≤ ∑ r ∈ Finset.Iic m, ∑ j : S, y i j r := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [← sum_finset_equiv ord (fun j ↦ y i j r)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun j _ _ ↦ hy.to_isFeasibleRSPLP.nonneg i j r
        _ ≤ ∑ _r ∈ Finset.Iic m, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ hy.2.2 i r
        _ = (m.1 + 1 : ℝ) := by simp [Fin.card_Iic]
    rcases le_total k (m.1 + 1) with hkm | hmk
    · simpa [t, min_eq_left hkm] using h1
    · simpa [t, min_eq_right hmk] using h2
  have hsum_B' :
      ∑ r ∈ Finset.Iic m, B' r =
        ∑ s ∈ Finset.univ.filter (fun s : Fin k ↦ s.1 < t), u i (ord s).1 := by
    have hflt_eq :
        ∑ r ∈ Finset.Iic m, B' r =
          ∑ r ∈ (Finset.Iic m).filter (fun r : Fin θ ↦ r.1 < k), B' r := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun r : Fin θ ↦ r.1 < k) (Finset.Iic m))]
      intro r hm_le hr
      have hnot : ¬ r.1 < k := fun h ↦ hr (Finset.mem_filter.mpr ⟨hm_le, h⟩)
      simp [B', hnot]
    rw [hflt_eq]
    refine Finset.sum_bij (fun r hr ↦ ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
      (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hm_le : r ≤ m := Finset.mem_Iic.mp (Finset.mem_filter.mp hr).1
        exact lt_min (Finset.mem_filter.mp hr).2 (Nat.lt_succ_of_le hm_le)⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun s hs ↦ ⟨Fin.castLE (card_activeSupSet_le hx i) s,
        Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr
          (Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.mem_filter.mp hs).2 ht_le_m)), s.2⟩, rfl⟩)
      (fun r hr ↦ by simp [B', (Finset.mem_filter.mp hr).2])
  rw [hsum_B, hsum_B']
  by_cases htk : t = k
  · have hflt : Finset.univ.filter (fun s : Fin k ↦ s.1 < t) = Finset.univ := by
      ext s; simp [htk]
    rw [hflt]
    exact Finset.sum_le_sum fun s _ ↦ by
      simpa using mul_le_mul_of_nonneg_left (hc_le_one s) (hu i (ord s).1)
  · have hlt : t < k := lt_of_le_of_ne ht_le_k htk
    let ut : ℝ := u i (ord ⟨t, hlt⟩).1
    have hdiff :
        ∑ s : Fin k, (u i (ord s).1 - ut) * c s ≤
          ∑ s ∈ Finset.univ.filter (fun s : Fin k ↦ s.1 < t), (u i (ord s).1 - ut) := by
      have hterm_le : ∀ s : Fin k,
          (u i (ord s).1 - ut) * c s ≤ if s.1 < t then u i (ord s).1 - ut else 0 := fun s ↦ by
        split_ifs with hst
        · exact mul_le_of_le_one_right (sub_nonneg.mpr (hanti (le_of_lt hst))) (hc_le_one s)
        · exact mul_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr (hanti (Nat.le_of_not_lt hst : ⟨t, hlt⟩ ≤ s))) (hc_nonneg s)
      exact (Finset.sum_le_sum fun s _ ↦ hterm_le s).trans_eq
        (Finset.sum_filter (fun s : Fin k ↦ s.1 < t) (fun s : Fin k ↦ u i (ord s).1 - ut)).symm
    have hsub_eq :
        ∑ s : Fin k, (u i (ord s).1 - ut) * c s =
          (∑ s : Fin k, u i (ord s).1 * c s) - ut * ∑ s : Fin k, c s := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hrhs_sub :
        ∑ s ∈ Finset.univ.filter (fun s : Fin k ↦ s.1 < t), (u i (ord s).1 - ut) =
          (∑ s ∈ Finset.univ.filter (fun s : Fin k ↦ s.1 < t), u i (ord s).1) - (t : ℝ) * ut := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_filter_fin_lt k t ht_le_k, nsmul_eq_mul]
    have hut_mul : ut * ∑ s : Fin k, c s ≤ (t : ℝ) * ut :=
      (mul_le_mul_of_nonneg_left hsum_c_le (hu i _)).trans_eq (mul_comm ut _)
    linarith

/-- Every binary feasible recommendation `x` (`IsFeasibleRec θ x`) lifts to a binary `[R-SP-LP]`
solution `y` with `∀ i j, ∑ r, y i j r = x i j` and `objRSPLP u p₀ y = objE u ξ μ x`. -/
theorem exists_isFeasibleRSPLPInt_of_isFeasibleRec [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} {p₀ : unitInterval} {u : D → S → ℝ} (hu : ∀ i j, 0 ≤ u i j)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : D → S → Ω → ℝ}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {x : D → S → ℝ} (hx : IsFeasibleRec θ x) :
    ∃ y : D → S → Fin θ → ℝ,
      IsFeasibleRSPLPInt θ y ∧
        (∀ i j, ∑ r : Fin θ, y i j r = x i j) ∧
        objRSPLP u (p₀ : ℝ) y = objE u ξ μ x := by
  classical
  choose ord hanti using fun i : D ↦ exists_descending_equiv (u i) (activeSupSet x i)
  let k (i : D) : ℕ := (activeSupSet x i).card
  let y : D → S → Fin θ → ℝ := fun i j r ↦
    if h : j ∈ activeSupSet x i then
      if ((ord i).symm ⟨j, h⟩).1 = r.1 then 1 else 0
    else 0
  have hy_bin : ∀ i j r, y i j r = 0 ∨ y i j r = 1 := fun i j r ↦ by
    dsimp only [y]; split_ifs <;> simp
  have hy_proj : ∀ i j, ∑ r : Fin θ, y i j r = x i j := fun i j ↦ by
    dsimp only [y]
    by_cases hj : j ∈ activeSupSet x i
    · let s := (ord i).symm ⟨j, hj⟩
      let r₀ : Fin θ := Fin.castLE (card_activeSupSet_le hx i) s
      rw [Finset.sum_eq_single r₀]
      · simp [hj, s, r₀, mem_activeSupSet_iff.mp hj]
      · intro r _ hne
        have hval_ne : s.1 ≠ r.1 := fun h ↦ hne (Fin.ext h.symm)
        simp [hj, s, hval_ne]
      · exact fun hr ↦ False.elim (hr (Finset.mem_univ r₀))
    · have hx0 : x i j = 0 := by
        rcases hx.1 i j with h0 | h1
        · exact h0
        · exact False.elim (hj (mem_activeSupSet_iff.mpr h1))
      simp [hj, hx0]
  have hy_sup : ∀ j : S, ∑ i : D, ∑ r : Fin θ, y i j r ≤ 1 := fun j ↦ by
    simp_rw [hy_proj]; exact hx.2.2 j
  have hy_dem_rank : ∀ i : D, ∀ r : Fin θ, ∑ j : S, y i j r ≤ 1 := fun i r ↦ by
    by_cases hr : r.1 < k i
    · let j₀ : S := (ord i ⟨r.1, hr⟩).1
      have hj₀ : j₀ ∈ activeSupSet x i := (ord i ⟨r.1, hr⟩).2
      have hy0 : y i j₀ r = 1 := by
        dsimp only [y]
        split_ifs <;> simp_all [j₀]
      rw [Finset.sum_eq_single j₀]
      · rw [hy0]
      · intro j _ hne
        dsimp only [y]
        split_ifs with hj hval
        · exfalso
          apply hne
          have := congrArg (fun s ↦ (ord i s).1) (Fin.ext hval : (ord i).symm ⟨j, hj⟩ = ⟨r.1, hr⟩)
          simpa [j₀] using this
        · rfl
        · rfl
      · exact fun h ↦ False.elim (h (Finset.mem_univ j₀))
    · have hzero : ∀ j : S, y i j r = 0 := fun j ↦ by
        dsimp only [y]
        split_ifs with hj hval
        · exact False.elim (hr (hval ▸ ((ord i).symm ⟨j, hj⟩).2))
        · rfl
        · rfl
      simp [hzero]
  refine ⟨y, ⟨hy_bin, hy_sup, hy_dem_rank⟩, hy_proj, ?_⟩
  rw [objRSPLP_def, objE_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [valE_eq_sum_rank_homo (hu i) (hLaw i) (hIndep i) x (ord i) (hanti i), Finset.sum_comm]
  have hterm : ∀ r : Fin θ,
      (∑ j : S, rankProb (p₀ : ℝ) r.1 * u i j * y i j r) =
        if h : r.1 < k i then
          ((p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ r.1) * u i (ord i ⟨r.1, h⟩).1
        else 0 := fun r ↦ by
    by_cases hr : r.1 < k i
    · let j₀ : S := (ord i ⟨r.1, hr⟩).1
      have hj₀ : j₀ ∈ activeSupSet x i := (ord i ⟨r.1, hr⟩).2
      have hy0 : y i j₀ r = 1 := by
        dsimp only [y]
        split_ifs <;> simp_all [j₀]
      rw [Finset.sum_eq_single j₀]
      · rw [hy0, mul_one]
        split_ifs
        simp [rankProb, j₀]
      · intro j _ hne
        dsimp only [y]
        split_ifs with hj hval
        · exfalso
          apply hne
          have := congrArg (fun s ↦ (ord i s).1) (Fin.ext hval : (ord i).symm ⟨j, hj⟩ = ⟨r.1, hr⟩)
          simpa [j₀] using this
        · simp
        · simp
      · exact fun h ↦ False.elim (h (Finset.mem_univ j₀))
    · have hzero : ∀ j : S, y i j r = 0 := fun j ↦ by
        dsimp only [y]
        split_ifs with hj hval
        · exact False.elim (hr (hval ▸ ((ord i).symm ⟨j, hj⟩).2))
        · rfl
        · rfl
      simp [hr, hzero]
  simp_rw [hterm]
  exact sum_fin_dite_lt (card_activeSupSet_le hx i)
    (fun s ↦ ((p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ s.1) * u i (ord i s).1)

/-- Any fractional `[R-SP-LP]`-feasible `y` is bounded above by the optimal value of `[SP]`. -/
theorem objRSPLP_le_objE_of_isFeasibleRSPLP [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} {p₀ : unitInterval} {u : D → S → ℝ} (hu : ∀ i j, 0 ≤ u i j)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : D → S → Ω → ℝ}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {y : D → S → Fin θ → ℝ} (hy : IsFeasibleRSPLP θ y)
    {x_opt : D → S → ℝ} (hx_opt : IsOptimalSP θ u ξ μ x_opt) :
    objRSPLP u (p₀ : ℝ) y ≤ objE u ξ μ x_opt := by
  obtain ⟨y_int, hy_int⟩ := exists_isOptimalRSPLPInt θ u (p₀ : ℝ)
  obtain ⟨hx_y, h2⟩ := objRSPLP_le_objE_of_isFeasibleRSPLPInt hu hLaw hIndep hy_int.1
  exact (hy_int.to_isOptimalRSPLP.2 y hy).trans (h2.trans (hx_opt.2 _ hx_y))

/-- **Corollary 1 (Section 3.1), objective equality with `[SP]`**: optimal objective values of
`[R-SP-LP]` and `[SP]` coincide. -/
theorem objRSPLP_eq_objE_of_isOptimal [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} {p₀ : unitInterval} {u : D → S → ℝ} (hu : ∀ i j, 0 ≤ u i j)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : D → S → Ω → ℝ}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {x_sp : D → S → ℝ} {y_lp : D → S → Fin θ → ℝ}
    (hsp : IsOptimalSP θ u ξ μ x_sp) (hlp : IsOptimalRSPLP θ u (p₀ : ℝ) y_lp) :
    objRSPLP u (p₀ : ℝ) y_lp = objE u ξ μ x_sp := by
  refine le_antisymm (objRSPLP_le_objE_of_isFeasibleRSPLP hu hLaw hIndep hlp.1 hsp) ?_
  obtain ⟨y_x, hy_x_feas, -, hy_x_obj⟩ :=
    exists_isFeasibleRSPLPInt_of_isFeasibleRec hu hLaw hIndep hsp.1
  exact hy_x_obj.symm.trans_le (hlp.2 y_x hy_x_feas.to_isFeasibleRSPLP)

/-- **Corollary 1 (Section 3.1), objective equality with `[R-SP]`**: optimal objective values of
`[R-SP-LP]` and `[R-SP]` coincide. -/
theorem objRSPLP_eq_objRSP_of_isOptimal [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} {p₀ : unitInterval} {u : D → S → ℝ} {M1 : D → ℝ}
    (hu : ∀ i j, 0 ≤ u i j) (hM : ∀ i j, u i j ≤ M1 i)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : D → S → Ω → ℝ}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {x_r : D → S → ℝ} {z : D → S → Fin θ → ℝ} {t v w : D → Fin θ → ℝ}
    {y_lp : D → S → Fin θ → ℝ}
    (hrsp : IsOptimalRSP θ u M1 (p₀ : ℝ) x_r z t v w) (hlp : IsOptimalRSPLP θ u (p₀ : ℝ) y_lp) :
    objRSPLP u (p₀ : ℝ) y_lp = objRSP (p₀ : ℝ) w := by
  obtain ⟨x_sp, hsp⟩ := exists_isOptimalSP θ u ξ μ
  rw [objRSPLP_eq_objE_of_isOptimal hu hLaw hIndep hsp hlp,
    objRSP_eq_objE_of_isOptimal hu hM hLaw hIndep hsp hrsp]

/-- Every binary optimal solution of `[R-SP-LP]` projects to an optimal `[SP]` recommendation. -/
theorem isOptimalSP_of_isOptimalRSPLPInt [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} {p₀ : unitInterval} {u : D → S → ℝ} (hu : ∀ i j, 0 ≤ u i j)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : D → S → Ω → ℝ}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {y : D → S → Fin θ → ℝ} (hy : IsOptimalRSPLPInt θ u (p₀ : ℝ) y) :
    IsOptimalSP θ u ξ μ (fun i j ↦ ∑ r : Fin θ, y i j r) := by
  obtain ⟨hx, hle⟩ := objRSPLP_le_objE_of_isFeasibleRSPLPInt hu hLaw hIndep hy.1
  refine ⟨hx, fun x' hx' ↦ ?_⟩
  obtain ⟨y', hy'_feas, -, hy'_obj⟩ :=
    exists_isFeasibleRSPLPInt_of_isFeasibleRec hu hLaw hIndep hx'
  exact hy'_obj.symm.trans_le ((hy.2 y' hy'_feas).trans hle)

/-- Every binary optimal solution of `[R-SP-LP]` projects to an optimal `[SP]` recommendation. -/
theorem isOptimalSP_of_isOptimalRSPLP_binary [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} {p₀ : unitInterval} {u : D → S → ℝ} (hu : ∀ i j, 0 ≤ u i j)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : D → S → Ω → ℝ}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {y : D → S → Fin θ → ℝ} (hy : IsOptimalRSPLP θ u (p₀ : ℝ) y)
    (hbin : ∀ i j r, y i j r = 0 ∨ y i j r = 1) :
    IsOptimalSP θ u ξ μ (fun i j ↦ ∑ r : Fin θ, y i j r) :=
  isOptimalSP_of_isOptimalRSPLPInt hu hLaw hIndep
    ⟨⟨hbin, hy.1.2.1, hy.1.2.2⟩, fun y' hy' ↦ hy.2 y' hy'.to_isFeasibleRSPLP⟩

/-- Every optimal `[SP]` recommendation lifts to an optimal binary (and hence LP-optimal)
solution of `[R-SP-LP]`. -/
theorem exists_isOptimalRSPLPInt_lift_of_isOptimalSP [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} {p₀ : unitInterval} {u : D → S → ℝ} (hu : ∀ i j, 0 ≤ u i j)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : D → S → Ω → ℝ}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {x : D → S → ℝ} (hsp : IsOptimalSP θ u ξ μ x) :
    ∃ y : D → S → Fin θ → ℝ,
      IsOptimalRSPLPInt θ u (p₀ : ℝ) y ∧
        IsOptimalRSPLP θ u (p₀ : ℝ) y ∧
        (∀ i j, ∑ r : Fin θ, y i j r = x i j) ∧
        objRSPLP u (p₀ : ℝ) y = objE u ξ μ x := by
  obtain ⟨y, hy_feas, hy_proj, hy_obj⟩ :=
    exists_isFeasibleRSPLPInt_of_isFeasibleRec hu hLaw hIndep hsp.1
  have hy_int_opt : IsOptimalRSPLPInt θ u (p₀ : ℝ) y := by
    refine ⟨hy_feas, fun y' hy' ↦ ?_⟩
    obtain ⟨hx', hle'⟩ := objRSPLP_le_objE_of_isFeasibleRSPLPInt hu hLaw hIndep hy'
    exact hle'.trans ((hsp.2 _ hx').trans hy_obj.symm.le)
  exact ⟨y, hy_int_opt, hy_int_opt.to_isOptimalRSPLP, hy_proj, hy_obj⟩

/-- Every optimal `[R-SP]` solution lifts to an optimal binary (and hence LP-optimal) solution
of `[R-SP-LP]`. -/
theorem exists_isOptimalRSPLPInt_lift_of_isOptimalRSP [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} {p₀ : unitInterval} {u : D → S → ℝ} {M1 : D → ℝ}
    (hu : ∀ i j, 0 ≤ u i j) (hM : ∀ i j, u i j ≤ M1 i)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : D → S → Ω → ℝ}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {x : D → S → ℝ} {z : D → S → Fin θ → ℝ} {t v w : D → Fin θ → ℝ}
    (hrsp : IsOptimalRSP θ u M1 (p₀ : ℝ) x z t v w) :
    ∃ y : D → S → Fin θ → ℝ,
      IsOptimalRSPLPInt θ u (p₀ : ℝ) y ∧
        IsOptimalRSPLP θ u (p₀ : ℝ) y ∧
        (∀ i j, ∑ r : Fin θ, y i j r = x i j) ∧
        objRSPLP u (p₀ : ℝ) y = objRSP (p₀ : ℝ) w := by
  have hsp : IsOptimalSP θ u ξ μ x :=
    (isOptimalSP_iff_exists_isOptimalRSP hu hM hLaw hIndep x).mpr ⟨z, t, v, w, hrsp⟩
  obtain ⟨y, hy_int, hy_lp, hy_proj, hy_obj⟩ :=
    exists_isOptimalRSPLPInt_lift_of_isOptimalSP hu hLaw hIndep hsp
  have hobj_eq : objRSP (p₀ : ℝ) w = objE u ξ μ x :=
    objRSP_eq_objE_of_isOptimal hu hM hLaw hIndep hsp hrsp
  exact ⟨y, hy_int, hy_lp, hy_proj, hy_obj.trans hobj_eq.symm⟩

end Corollary0Equivalence

end Papers.arxiv_2510_19122
