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

public import Papers.arxiv_2510_19122.Formulation
public import Papers.arxiv_2510_19122.ExactFormulations
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Deterministic Approximation Benchmarks and Unbounded Worst-Case Gaps

Formalization of the two deterministic LP-based approximation policies analyzed by Liu, Liu, and
Qi (`arXiv:2510.19122v3`, Section 3.2 and Sections EC.1.3–EC.1.4) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Direct Assignment Policy (`[DAP]`, `(4a)`)**: `objDAP`, `IsOptimalDAP`, `IsOptimalDAPFrac`,
  bipartite total unimodularity (`dapLPMatrix`, `dapLPMatrix_isTotallyUnimodular`, `dapLPPolytope`,
  `extremePoints_dapLPPolytope_subset_intPoints`, `integerHull_dapLPPolytope_eq`), LP exactness
  (`exists_isOptimalDAP`, `IsOptimalDAP.to_isOptimalDAPFrac`, `exists_isOptimalDAPFrac`,
  `objDAP_eq_of_isOptimal`, `exists_isOptimalDAP_eq_obj_frac`), and `approxGap`.
- **Proposition 1**: `isOptimalDAP_eq_zero_of_notMem`, `objE_le_of_isOptimalDAP`,
  `min_card_mul_le_objE_of_isOptimalSP`, `dap_approxGap_lower_bound`, and `prop_unbound`.
- **Deterministic Inner Maximization Policy (`[DIMP]`, `(5a)`)**: `demandDIMPVal`, `objDIMP`,
  `IsOptimalDIMP`, `exists_isOptimalDIMP`, Big-M MILP linearization (`IsFeasibleDIMPMILP`,
  `objDIMPMILP`, `IsOptimalDIMPMILP`, `exists_isOptimalDIMPMILP`,
  `objDIMPMILP_eq_objDIMP_of_isOptimal`, `isOptimalDIMP_iff_exists_isOptimalDIMPMILP`), LP
  reduction (`objDIMP_eq_objDAP_of_isFeasibleRec_one`, `IsOptimalDIMPReduced`,
  `isOptimalDIMPReduced_iff_isOptimalDAP_one`, `isOptimalDIMPReduced_iff_isOptimalDAPFrac_binary`,
  `exists_isOptimalDIMPReduced`, `objDIMP_eq_objDIMPMILP_eq_objDAP_one_of_isOptimal`), and
  `objE_le_of_isFeasibleRec_one`.
- **Proposition 2 (`[DIMP-LP]` form)**: `card_mul_one_sub_pow_le_objE_of_isOptimalSP`,
  `dimp_approxGap_lower_bound`, and `prop_dapnew`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ProbabilityTheory Matrix

namespace Papers.arxiv_2510_19122

/-! ### Direct assignment policy [DAP], total unimodularity, and approximation gap -/

section DAPFormulation

variable {D S Ω : Type*}

/-- Objective of the direct assignment policy `[DAP]`: `∑ i, ∑ j, p i j * u i j * x i j`. -/
def objDAP [Fintype D] [Fintype S] (u p x : D → S → ℝ) : ℝ :=
  ∑ i : D, ∑ j : S, p i j * u i j * x i j

lemma objDAP_def [Fintype D] [Fintype S] (u p x : D → S → ℝ) :
    objDAP u p x = ∑ i : D, ∑ j : S, p i j * u i j * x i j := rfl

/-- Optimality predicate for binary `[DAP]`. -/
def IsOptimalDAP [Fintype D] [Fintype S] (θ : ℕ) (u p x : D → S → ℝ) : Prop :=
  IsFeasibleRec θ x ∧ ∀ x', IsFeasibleRec θ x' → objDAP u p x' ≤ objDAP u p x

lemma isOptimalDAP_def [Fintype D] [Fintype S] (θ : ℕ) (u p x : D → S → ℝ) :
    IsOptimalDAP θ u p x =
      (IsFeasibleRec θ x ∧ ∀ x', IsFeasibleRec θ x' → objDAP u p x' ≤ objDAP u p x) := rfl

@[simp]
lemma isOptimalDAP_iff [Fintype D] [Fintype S] {θ : ℕ} {u p x : D → S → ℝ} :
    IsOptimalDAP θ u p x ↔
      IsFeasibleRec θ x ∧ ∀ x', IsFeasibleRec θ x' → objDAP u p x' ≤ objDAP u p x := .rfl

/-- Optimality predicate for the fractional LP relaxation of `[DAP]`. -/
def IsOptimalDAPFrac [Fintype D] [Fintype S] (θ : ℕ) (u p x : D → S → ℝ) : Prop :=
  IsFeasibleFrac θ x ∧ ∀ x', IsFeasibleFrac θ x' → objDAP u p x' ≤ objDAP u p x

lemma isOptimalDAPFrac_def [Fintype D] [Fintype S] (θ : ℕ) (u p x : D → S → ℝ) :
    IsOptimalDAPFrac θ u p x =
      (IsFeasibleFrac θ x ∧ ∀ x', IsFeasibleFrac θ x' → objDAP u p x' ≤ objDAP u p x) := rfl

@[simp]
lemma isOptimalDAPFrac_iff [Fintype D] [Fintype S] {θ : ℕ} {u p x : D → S → ℝ} :
    IsOptimalDAPFrac θ u p x ↔
      IsFeasibleFrac θ x ∧ ∀ x', IsFeasibleFrac θ x' → objDAP u p x' ≤ objDAP u p x := .rfl

/-- Bipartite incidence constraint matrix of `[DAP]` with rows `D ⊕ S` and columns `D × S`. -/
noncomputable def dapLPMatrix (D S : Type*) : Matrix (D ⊕ S) (D × S) ℤ := by
  classical
  exact Matrix.of fun row col ↦
    match row with
    | Sum.inl i => if col.1 = i then 1 else 0
    | Sum.inr j => if col.2 = j then 1 else 0

private lemma dapLPMatrix_apply_inl_of_eq (D S : Type*) {i : D} {e : D × S} (h : e.1 = i) :
    dapLPMatrix D S (Sum.inl i) e = 1 := by classical simp [dapLPMatrix, h]

private lemma dapLPMatrix_apply_inl_of_ne (D S : Type*) {i : D} {e : D × S} (h : e.1 ≠ i) :
    dapLPMatrix D S (Sum.inl i) e = 0 := by classical simp [dapLPMatrix, h]

private lemma dapLPMatrix_apply_inr_of_eq (D S : Type*) {j : S} {e : D × S} (h : e.2 = j) :
    dapLPMatrix D S (Sum.inr j) e = 1 := by classical simp [dapLPMatrix, h]

private lemma dapLPMatrix_apply_inr_of_ne (D S : Type*) {j : S} {e : D × S} (h : e.2 ≠ j) :
    dapLPMatrix D S (Sum.inr j) e = 0 := by classical simp [dapLPMatrix, h]

/-- The bipartite constraint matrix `dapLPMatrix D S` is totally unimodular. -/
theorem dapLPMatrix_isTotallyUnimodular (D S : Type*) :
    (dapLPMatrix D S).IsTotallyUnimodular := by
  classical
  refine isTotallyUnimodular_bipartiteInc ?_ ?_ ?_
  · rintro (i | j) e
    · by_cases h : e.1 = i
      · exact Or.inr (dapLPMatrix_apply_inl_of_eq D S h)
      · exact Or.inl (dapLPMatrix_apply_inl_of_ne D S h)
    · by_cases h : e.2 = j
      · exact Or.inr (dapLPMatrix_apply_inr_of_eq D S h)
      · exact Or.inl (dapLPMatrix_apply_inr_of_ne D S h)
  · intro e u₁ u₂ hu₁ hu₂
    by_cases h1 : e.1 = u₁
    · by_cases h2 : e.1 = u₂
      · exact h1.symm.trans h2
      · exact False.elim (hu₂ (dapLPMatrix_apply_inl_of_ne D S h2))
    · exact False.elim (hu₁ (dapLPMatrix_apply_inl_of_ne D S h1))
  · intro e v₁ v₂ hv₁ hv₂
    by_cases h1 : e.2 = v₁
    · by_cases h2 : e.2 = v₂
      · exact h1.symm.trans h2
      · exact False.elim (hv₂ (dapLPMatrix_apply_inr_of_ne D S h2))
    · exact False.elim (hv₁ (dapLPMatrix_apply_inr_of_ne D S h1))

private lemma dapLPMatrix_mulVec_inl [Fintype D] [Fintype S] (v : D × S → ℝ) (i : D) :
    ((dapLPMatrix D S).map (Int.cast : ℤ → ℝ) *ᵥ v) (Sum.inl i) = ∑ j : S, v (i, j) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : dapLPMatrix D S (Sum.inl i) (i, j) = 1 :=
      dapLPMatrix_apply_inl_of_eq D S rfl
    rw [h1, Int.cast_one, one_mul]
  · exact fun i' _ hi' ↦ Finset.sum_eq_zero fun j _ ↦ by
      have h0 : dapLPMatrix D S (Sum.inl i) (i', j) = 0 :=
        dapLPMatrix_apply_inl_of_ne D S hi'
      rw [h0, Int.cast_zero, zero_mul]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

private lemma dapLPMatrix_mulVec_inr [Fintype D] [Fintype S] (v : D × S → ℝ) (j : S) :
    ((dapLPMatrix D S).map (Int.cast : ℤ → ℝ) *ᵥ v) (Sum.inr j) = ∑ i : D, v (i, j) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · have h1 : dapLPMatrix D S (Sum.inr j) (i, j) = 1 :=
      dapLPMatrix_apply_inr_of_eq D S rfl
    rw [h1, Int.cast_one, one_mul]
  · exact fun j' _ hj' ↦ by
      have h0 : dapLPMatrix D S (Sum.inr j) (i, j') = 0 :=
        dapLPMatrix_apply_inr_of_ne D S hj'
      rw [h0, Int.cast_zero, zero_mul]
  · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))

/-- Fractional polytope of `[DAP]` in the flattened coordinate space `D × S → ℝ`. -/
def dapLPPolytope (D S : Type*) (θ : ℕ) [Fintype D] [Fintype S] : Set (D × S → ℝ) :=
  {v | (∀ e, 0 ≤ v e ∧ v e ≤ 1) ∧
    ∀ row, ((dapLPMatrix D S).map (Int.cast : ℤ → ℝ) *ᵥ v) row ≤
      Sum.elim (fun _ ↦ (θ : ℝ)) (fun _ ↦ 1) row}

lemma dapLPPolytope_def (D S : Type*) (θ : ℕ) [Fintype D] [Fintype S] :
    dapLPPolytope D S θ =
      {v | (∀ e, 0 ≤ v e ∧ v e ≤ 1) ∧
        ∀ row, ((dapLPMatrix D S).map (Int.cast : ℤ → ℝ) *ᵥ v) row ≤
          Sum.elim (fun _ ↦ (θ : ℝ)) (fun _ ↦ 1) row} := rfl

@[simp]
lemma mem_dapLPPolytope_iff {D S : Type*} [Fintype D] [Fintype S] {θ : ℕ} {v : D × S → ℝ} :
    v ∈ dapLPPolytope D S θ ↔
      (∀ e, 0 ≤ v e ∧ v e ≤ 1) ∧
        ∀ row, ((dapLPMatrix D S).map (Int.cast : ℤ → ℝ) *ᵥ v) row ≤
          Sum.elim (fun _ ↦ (θ : ℝ)) (fun _ ↦ 1) row := .rfl

private lemma dapLPPolytope_eq_box_inter (D S : Type*) (θ : ℕ) [Fintype D] [Fintype S] :
    dapLPPolytope D S θ =
      {v : D × S → ℝ |
        (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ v ∧ v ≤ (fun _ ↦ ((1 : ℤ) : ℝ)) ∧
        (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ (dapLPMatrix D S).map (Int.cast : ℤ → ℝ) *ᵥ v ∧
        (dapLPMatrix D S).map (Int.cast : ℤ → ℝ) *ᵥ v ≤
          fun row ↦ ((Sum.elim (fun _ ↦ (θ : ℤ)) (fun _ ↦ 1) row : ℤ) : ℝ)} := by
  ext v
  rw [mem_dapLPPolytope_iff, Set.mem_ofPred_eq]
  simp only [Int.cast_zero, Int.cast_one, Pi.le_def]
  have hrow_eq (row : D ⊕ S) :
      ((Sum.elim (fun _ : D ↦ (θ : ℤ)) (fun _ : S ↦ (1 : ℤ)) row : ℤ) : ℝ) =
        Sum.elim (fun _ ↦ (θ : ℝ)) (fun _ ↦ 1) row := by
    cases row <;> simp
  simp only [hrow_eq]
  refine ⟨fun ⟨hv, hrow⟩ ↦ ⟨fun e ↦ (hv e).1, fun e ↦ (hv e).2, fun row ↦ ?_, hrow⟩,
    fun ⟨h0, h1, _, hrow⟩ ↦ ⟨fun e ↦ ⟨h0 e, h1 e⟩, hrow⟩⟩
  rcases row with i | j
  · rw [dapLPMatrix_mulVec_inl]; exact Finset.sum_nonneg fun j _ ↦ (hv (i, j)).1
  · rw [dapLPMatrix_mulVec_inr]; exact Finset.sum_nonneg fun i _ ↦ (hv (i, j)).1

/-- Every extreme point of `dapLPPolytope D S θ` is an integer lattice point. -/
theorem extremePoints_dapLPPolytope_subset_intPoints (D S : Type*) (θ : ℕ) [Fintype D] [Fintype S] :
    Set.extremePoints ℝ (dapLPPolytope D S θ) ⊆ intPoints (D × S) := by
  rw [dapLPPolytope_eq_box_inter]
  exact (dapLPMatrix_isTotallyUnimodular D S).extremePoints_box_inter_subset_intPoints
    0 1 0 (Sum.elim (fun _ ↦ (θ : ℤ)) (fun _ ↦ 1))

/-- **Hoffman–Kruskal integer-hull exactness for `[DAP]`**: `integerHull (dapLPPolytope D S θ)`
equals `dapLPPolytope D S θ`. -/
theorem integerHull_dapLPPolytope_eq (D S : Type*) (θ : ℕ) [Fintype D] [Fintype S] :
    integerHull (dapLPPolytope D S θ) = dapLPPolytope D S θ := by
  rw [dapLPPolytope_eq_box_inter]
  exact (dapLPMatrix_isTotallyUnimodular D S).integerHull_box_inter_eq
    0 1 0 (Sum.elim (fun _ ↦ (θ : ℤ)) (fun _ ↦ 1))

/-- Flattens `x : D → S → ℝ` to `D × S → ℝ`. -/
def flattenDAP (x : D → S → ℝ) : D × S → ℝ := fun e ↦ x e.1 e.2

/-- Unflattens `v : D × S → ℝ` to `D → S → ℝ`. -/
def unflattenDAP (v : D × S → ℝ) : D → S → ℝ := fun i j ↦ v (i, j)

@[simp]
lemma flattenDAP_unflattenDAP (v : D × S → ℝ) : flattenDAP (unflattenDAP v) = v := rfl

@[simp]
lemma unflattenDAP_flattenDAP (x : D → S → ℝ) : unflattenDAP (flattenDAP x) = x := rfl

lemma mem_dapLPPolytope_iff_isFeasibleFrac [Fintype D] [Fintype S] {θ : ℕ} {v : D × S → ℝ} :
    v ∈ dapLPPolytope D S θ ↔ IsFeasibleFrac θ (unflattenDAP v) := by
  rw [mem_dapLPPolytope_iff, isFeasibleFrac_iff]
  constructor
  · rintro ⟨hv, hrow⟩
    refine ⟨fun i j ↦ hv (i, j), fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa [unflattenDAP, dapLPMatrix_mulVec_inl] using hrow (Sum.inl i)
    · simpa [unflattenDAP, dapLPMatrix_mulVec_inr] using hrow (Sum.inr j)
  · rintro ⟨hx, hi, hj⟩
    refine ⟨fun ⟨i, j⟩ ↦ hx i j, ?_⟩
    rintro (i | j)
    · simpa [unflattenDAP, dapLPMatrix_mulVec_inl] using hi i
    · simpa [unflattenDAP, dapLPMatrix_mulVec_inr] using hj j

lemma mem_dapLPPolytope_inter_intPoints_iff_isFeasibleRec [Fintype D] [Fintype S] {θ : ℕ}
    {v : D × S → ℝ} :
    v ∈ dapLPPolytope D S θ ∩ intPoints (D × S) ↔ IsFeasibleRec θ (unflattenDAP v) := by
  rw [Set.mem_inter_iff, mem_dapLPPolytope_iff_isFeasibleFrac, isFeasibleFrac_iff,
    isFeasibleRec_iff]
  constructor
  · rintro ⟨⟨h01, hi, hj⟩, hv⟩
    rw [mem_intPoints_iff] at hv
    refine ⟨fun i j ↦ ?_, hi, hj⟩
    obtain ⟨z, hz⟩ := hv (i, j)
    have hb := h01 i j
    simp only [unflattenDAP] at hb ⊢
    rw [← hz] at hb
    have hz0 : 0 ≤ z := by exact_mod_cast hb.1
    have hz1 : z ≤ 1 := by exact_mod_cast hb.2
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> simp [← hz]
  · rintro ⟨hbin, hi, hj⟩
    refine ⟨⟨fun i j ↦ ?_, hi, hj⟩, mem_intPoints_iff.mpr fun ⟨i, j⟩ ↦ ?_⟩
    · rcases hbin i j with h0 | h1
      · simp [h0]
      · simp [h1]
    · rcases hbin i j with h0 | h1
      · exact ⟨0, by simpa [unflattenDAP] using h0.symm⟩
      · exact ⟨1, by simpa [unflattenDAP] using h1.symm⟩

/-- Binary `[DAP]` always admits an optimal solution. -/
theorem exists_isOptimalDAP [Fintype D] [Fintype S] (θ : ℕ) (u p : D → S → ℝ) :
    ∃ x : D → S → ℝ, IsOptimalDAP θ u p x :=
  exists_max_on_isFeasibleRec θ (objDAP u p)

/-- Any binary optimal solution of `[DAP]` is optimal for its LP relaxation, by bipartite total
unimodularity (`integerHull_dapLPPolytope_eq`). -/
theorem IsOptimalDAP.to_isOptimalDAPFrac [Fintype D] [Fintype S] {θ : ℕ} {u p x : D → S → ℝ}
    (hx : IsOptimalDAP θ u p x) : IsOptimalDAPFrac θ u p x := by
  refine ⟨hx.1.to_isFeasibleFrac, fun x' hx' ↦ ?_⟩
  let L : (D × S → ℝ) → ℝ := fun v ↦ objDAP u p (unflattenDAP v)
  let H : Set (D × S → ℝ) := {v | L v ≤ objDAP u p x}
  have hconvH : Convex ℝ H := fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ by
    have hlin : L (a • v₁ + b • v₂) = a * L v₁ + b * L v₂ := by
      simp only [L, objDAP_def, unflattenDAP, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_add, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_ <;>
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    change L (a • v₁ + b • v₂) ≤ objDAP u p x
    calc
      L (a • v₁ + b • v₂) = a * L v₁ + b * L v₂ := hlin
      _ ≤ a * objDAP u p x + b * objDAP u p x :=
        add_le_add (mul_le_mul_of_nonneg_left (Set.mem_ofPred_eq.mp hv₁) ha)
          (mul_le_mul_of_nonneg_left (Set.mem_ofPred_eq.mp hv₂) hb)
      _ = objDAP u p x := by rw [← add_mul, hab, one_mul]
  have hsub : dapLPPolytope D S θ ∩ intPoints (D × S) ⊆ H := fun v hv ↦
    hx.2 (unflattenDAP v) (mem_dapLPPolytope_inter_intPoints_iff_isFeasibleRec.mp hv)
  have hv_mem : flattenDAP x' ∈ dapLPPolytope D S θ := by
    rw [mem_dapLPPolytope_iff_isFeasibleFrac, unflattenDAP_flattenDAP]; exact hx'
  rw [← integerHull_dapLPPolytope_eq D S θ] at hv_mem
  simpa [H, L] using (integerHull_def _ ▸ convexHull_min hsub hconvH) hv_mem

/-- The fractional LP relaxation of `[DAP]` always admits an optimal solution. -/
theorem exists_isOptimalDAPFrac [Fintype D] [Fintype S] (θ : ℕ) (u p : D → S → ℝ) :
    ∃ x : D → S → ℝ, IsOptimalDAPFrac θ u p x := by
  obtain ⟨x, hx⟩ := exists_isOptimalDAP θ u p
  exact ⟨x, hx.to_isOptimalDAPFrac⟩

/-- Any binary optimal solution and any fractional LP-optimal solution of `[DAP]` attain the same
objective value. -/
theorem objDAP_eq_of_isOptimal [Fintype D] [Fintype S] {θ : ℕ} {u p x_int x_frac : D → S → ℝ}
    (hint : IsOptimalDAP θ u p x_int) (hfrac : IsOptimalDAPFrac θ u p x_frac) :
    objDAP u p x_int = objDAP u p x_frac :=
  le_antisymm (hfrac.2 x_int hint.1.to_isFeasibleFrac) (hint.to_isOptimalDAPFrac.2 x_frac hfrac.1)

/-- `[DAP]` admits a binary optimal solution whose objective matches every fractional LP-optimal
solution of `[DAP]`. -/
theorem exists_isOptimalDAP_eq_obj_frac [Fintype D] [Fintype S] (θ : ℕ) (u p : D → S → ℝ) :
    ∃ x_int, IsOptimalDAP θ u p x_int ∧ IsOptimalDAPFrac θ u p x_int ∧
      ∀ x_frac, IsOptimalDAPFrac θ u p x_frac → objDAP u p x_int = objDAP u p x_frac := by
  obtain ⟨x_int, hint⟩ := exists_isOptimalDAP θ u p
  exact ⟨x_int, hint, hint.to_isOptimalDAPFrac, fun _ hfrac ↦ objDAP_eq_of_isOptimal hint hfrac⟩

/-- Relative optimality gap `(Obj^E(x_star) - Obj^E(x_alg)) / Obj^E(x_star)`. -/
noncomputable def approxGap [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω) (x_star x_alg : D → S → ℝ) : ℝ :=
  (objE u ξ μ x_star - objE u ξ μ x_alg) / objE u ξ μ x_star

lemma approxGap_def [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω) (x_star x_alg : D → S → ℝ) :
    approxGap u ξ μ x_star x_alg =
      (objE u ξ μ x_star - objE u ξ μ x_alg) / objE u ξ μ x_star := rfl

end DAPFormulation

/-! ### Shared Bernoulli product-measure and expectation helpers -/

section Helpers

variable {D S Ω : Type*}

private lemma hasLaw_eval_pi_bernoulli [Fintype D] [Fintype S] (p₀ : unitInterval) (i : D)
    (j : S) :
    HasLaw (fun ω : D × S → ℝ ↦ ω (i, j)) Ber((1 : ℝ), 0, p₀)
      (Measure.pi fun _ : D × S ↦ Ber((1 : ℝ), 0, p₀)) :=
  (measurePreserving_eval (fun _ : D × S ↦ Ber((1 : ℝ), 0, p₀)) (i, j)).hasLaw

private lemma iIndepFun_eval_pi_bernoulli [Fintype D] [Fintype S] (p₀ : unitInterval) :
    iIndepFun (fun (e : D × S) (ω : D × S → ℝ) ↦ ω e)
      (Measure.pi fun _ : D × S ↦ Ber((1 : ℝ), 0, p₀)) :=
  iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id.aemeasurable

private lemma iIndepFun_row_eval_pi_bernoulli [Fintype D] [Fintype S] (p₀ : unitInterval) (i : D) :
    iIndepFun (fun (j : S) (ω : D × S → ℝ) ↦ ω (i, j))
      (Measure.pi fun _ : D × S ↦ Ber((1 : ℝ), 0, p₀)) :=
  (iIndepFun_eval_pi_bernoulli p₀).precomp fun _ _ h ↦ (Prod.ext_iff.mp h).2

private lemma fold_max_nonneg_aux {α : Type*} (T : Finset α) (f : α → ℝ) :
    0 ≤ T.fold max 0 f := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih

private lemma le_fold_max_of_mem_aux {α : Type*} (T : Finset α) (f : α → ℝ) {a : α}
    (ha : a ∈ T) : f a ≤ T.fold max 0 f := by
  classical
  induction T using Finset.induction with
  | empty => cases ha
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | has
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih has)

private lemma fold_max_le_iff_aux {α : Type*} (T : Finset α) (f : α → ℝ) (c : ℝ) :
    T.fold max 0 f ≤ c ↔ 0 ≤ c ∧ ∀ a ∈ T, f a ≤ c := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, max_le_iff, ih]
    exact ⟨fun ⟨hfa, hc0, hs⟩ ↦ ⟨hc0, fun b hb ↦ by
      rcases Finset.mem_insert.mp hb with rfl | hbs; exacts [hfa, hs b hbs]⟩,
      fun ⟨hc0, hb⟩ ↦ ⟨hb a (Finset.mem_insert_self a s), hc0,
        fun b hb' ↦ hb b (Finset.mem_insert_of_mem hb')⟩⟩

private lemma exists_descending_equiv_aux (f : S → ℝ) (T : Finset S) :
    ∃ ord : Fin T.card ≃ T, Antitone (fun r : Fin T.card ↦ f (ord r).1) := by
  classical
  let e₀ : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let g : Fin T.card → ℝ := fun r ↦ f (e₀ r).1
  refine ⟨(Tuple.sortDesc g).trans e₀, ?_⟩
  simpa [g, Function.comp_def] using Tuple.antitone_sortDesc g

private lemma subsetValE_le_of_le [MeasurableSpace Ω] {u : D → S → ℝ} {ξ : D → S → Ω → ℝ}
    {p₀ : unitInterval} {μ : Measure Ω} [IsProbabilityMeasure μ] {i : D}
    (hLaw : ∀ j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    {T : Finset S} {c : ℝ} (hc0 : 0 ≤ c) (huc : ∀ j ∈ T, u i j ≤ c) :
    subsetValE u ξ μ T i ≤ c := by
  rw [subsetValE_def]
  have hae : ∀ᵐ ω ∂μ, subsetMaxUtil u ξ T i ω ≤ c := by
    have hall : ∀ᵐ ω ∂μ, ∀ j ∈ T, ξ i j ω = 0 ∨ ξ i j ω = 1 :=
      (ae_ball_iff T.countable_toSet).mpr fun j _ ↦ ae_zero_or_one_of_hasLaw_bernoulli (hLaw j)
    filter_upwards [hall] with ω hω
    rw [subsetMaxUtil_le_iff]
    refine ⟨hc0, fun j hj ↦ ?_⟩
    rcases hω j hj with h0 | h1
    · simpa [h0] using hc0
    · simpa [h1] using huc j hj
  simpa using integral_mono_ae (integrable_subsetMaxUtil (p := fun _ _ ↦ p₀) hLaw T)
    (integrable_const c) hae

private lemma valE_singleton_eq [Fintype S] [MeasurableSpace Ω] {u : D → S → ℝ}
    {ξ : D → S → Ω → ℝ} {p₀ : unitInterval} {μ : Measure Ω}
    {i : D} {j : S} (hu : 0 ≤ u i j) (hLaw : HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    {x : D → S → ℝ} (hact : activeSupSet x i = {j}) :
    valE u ξ μ x i = (p₀ : ℝ) * u i j := by
  rw [valE_eq_subsetValE, hact, subsetValE_def]
  have hae : ∀ᵐ ω ∂μ, subsetMaxUtil u ξ ({j} : Finset S) i ω = u i j * ξ i j ω := by
    filter_upwards [ae_zero_or_one_of_hasLaw_bernoulli hLaw] with ω hω
    refine le_antisymm ?_ ?_
    · rw [subsetMaxUtil_le_iff]
      refine ⟨?_, fun k hk ↦ ?_⟩
      · rcases hω with h0 | h1
        · simp [h0]
        · simpa [h1] using hu
      · rw [Finset.mem_singleton.mp hk]
    · simpa using le_subsetMaxUtil_of_mem u ξ (Finset.mem_singleton_self j) i ω
  rw [integral_congr_ae hae, integral_const_mul,
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hLaw, mul_comm]

end Helpers

/-! ### Proposition 1: Unbounded approximation gap of `[DAP]` -/

section PropUnbound

variable {D S Ω : Type*}

/-- Under the two-level instance of Proposition 1 (`|S| ≤ |AD'| * θ`, `u = b` on `AD'` and `u = a`
outside `AD'` with `a < b` and `p₀ > 0`), every optimal `[DAP]` solution assigns zero
recommendations outside `AD'`. -/
theorem isOptimalDAP_eq_zero_of_notMem [Fintype D] [Fintype S] {θ : ℕ}
    {p₀ : unitInterval} (hp₀ : 0 < (p₀ : ℝ)) {a b : ℝ} (hab : a < b) {AD' : Finset D}
    (hcap : Fintype.card S ≤ AD'.card * θ) {u : D → S → ℝ}
    (hu_in : ∀ i ∈ AD', ∀ j : S, u i j = b) (hu_out : ∀ i ∉ AD', ∀ j : S, u i j = a)
    {xD : D → S → ℝ} (hxD : IsOptimalDAP θ u (fun _ _ ↦ (p₀ : ℝ)) xD) :
    ∀ i ∉ AD', ∀ j : S, xD i j = 0 := by
  classical
  intro i₀ hi₀ j₀
  rcases hxD.1.1 i₀ j₀ with h0 | h1
  · exact h0
  · exfalso
    have hlt_or_eq : ∃ i₁ ∈ AD', (activeSupSet xD i₁).card < θ := by
      by_contra hno
      push Not at hno
      have hsum_in : AD'.card * θ ≤ ∑ i ∈ AD', (activeSupSet xD i).card := by
        calc
          AD'.card * θ = ∑ _i ∈ AD', θ := by simp
          _ ≤ ∑ i ∈ AD', (activeSupSet xD i).card := Finset.sum_le_sum hno
      have hi₀_pos : 1 ≤ (activeSupSet xD i₀).card :=
        Finset.card_pos.mpr ⟨j₀, mem_activeSupSet_iff.mpr h1⟩
      have hsplit : ∑ i ∈ AD', (activeSupSet xD i).card + (activeSupSet xD i₀).card ≤
          ∑ i : D, (activeSupSet xD i).card := by
        have hle := Finset.sum_le_sum_of_subset (f := fun i ↦ (activeSupSet xD i).card)
          (Finset.subset_univ (insert i₀ AD'))
        rwa [Finset.sum_insert hi₀, add_comm] at hle
      have htot := sum_card_activeSupSet_le hxD.1
      omega
    obtain ⟨i₁, hi₁, hcard₁⟩ := hlt_or_eq
    have hne : i₁ ≠ i₀ := fun h ↦ hi₀ (h ▸ hi₁)
    have hx_i₁_j₀ : xD i₁ j₀ = 0 := by
      rcases hxD.1.1 i₁ j₀ with h0 | h1'
      · exact h0
      · have hpair : ∑ i ∈ ({i₁, i₀} : Finset D), xD i j₀ = xD i₁ j₀ + xD i₀ j₀ :=
          Finset.sum_pair hne
        have hle : xD i₁ j₀ + xD i₀ j₀ ≤ ∑ i : D, xD i j₀ := by
          rw [← hpair]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun i _ _ ↦ hxD.1.nonneg i j₀
        linarith [hxD.1.2.2 j₀]
    let x' : D → S → ℝ := fun i j ↦
      if i = i₀ ∧ j = j₀ then 0 else if i = i₁ ∧ j = j₀ then 1 else xD i j
    have hdiff : ∀ i j,
        x' i j = xD i j + (if i = i₁ ∧ j = j₀ then 1 else 0) -
          (if i = i₀ ∧ j = j₀ then 1 else 0) := fun i j ↦ by
      dsimp only [x']
      by_cases hj : j = j₀
      · by_cases h0 : i = i₀
        · simp [hj, h0, hne.symm, h1]
        · by_cases h1_ : i = i₁
          · simp [hj, h1_, hne, hx_i₁_j₀]
          · simp [hj, h0, h1_]
      · simp [hj]
    have hx'_feas : IsFeasibleRec θ x' := by
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · dsimp only [x']; split_ifs <;> simp [hxD.1.1 i j]
      · have hrow : ∑ j : S, x' i j =
            (∑ j : S, xD i j) + (if i = i₁ then 1 else 0) - (if i = i₀ then 1 else 0) := by
          simp_rw [hdiff, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          congr 2 <;> [congr 1; skip]
          · by_cases hi : i = i₁ <;> simp [hi]
          · by_cases hi : i = i₀ <;> simp [hi]
        rw [hrow]
        by_cases hi : i = i₁
        · simp only [hi, hne, ↓reduceIte, sub_zero]
          rw [sum_eq_card_activeSupSet hxD.1 i₁]
          exact_mod_cast hcard₁
        · by_cases hi' : i = i₀
          · simp only [hi', hne.symm, ↓reduceIte, add_zero]
            linarith [hxD.1.2.1 i₀]
          · simp [hi, hi', hxD.1.2.1 i]
      · have hcol : ∑ i : D, x' i j = ∑ i : D, xD i j := by
          simp_rw [hdiff, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          by_cases hj : j = j₀
          · subst hj; simp
          · simp [hj]
        rw [hcol]; exact hxD.1.2.2 j
    have hobj_lt : objDAP u (fun _ _ ↦ (p₀ : ℝ)) xD < objDAP u (fun _ _ ↦ (p₀ : ℝ)) x' := by
      have hterm_diff :
          objDAP u (fun _ _ ↦ (p₀ : ℝ)) x' - objDAP u (fun _ _ ↦ (p₀ : ℝ)) xD =
            (p₀ : ℝ) * (b - a) := by
        simp only [objDAP_def]
        rw [← Finset.sum_sub_distrib]
        have heq : ∀ i : D,
            ((∑ j : S, (p₀ : ℝ) * u i j * x' i j) - ∑ j : S, (p₀ : ℝ) * u i j * xD i j) =
              ∑ j : S, (p₀ : ℝ) * u i j * (x' i j - xD i j) := fun i ↦ by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        simp_rw [heq, hdiff]
        have hstep : ∀ i : D,
            (∑ j : S, (p₀ : ℝ) * u i j *
              (xD i j + (if i = i₁ ∧ j = j₀ then 1 else 0) -
                (if i = i₀ ∧ j = j₀ then 1 else 0) - xD i j)) =
              (if i = i₁ then (p₀ : ℝ) * b else 0) - (if i = i₀ then (p₀ : ℝ) * a else 0) :=
          fun i ↦ by
            have hsimp : ∀ j : S,
                (p₀ : ℝ) * u i j *
                  (xD i j + (if i = i₁ ∧ j = j₀ then 1 else 0) -
                    (if i = i₀ ∧ j = j₀ then 1 else 0) - xD i j) =
                (if i = i₁ ∧ j = j₀ then (p₀ : ℝ) * u i j else 0) -
                  (if i = i₀ ∧ j = j₀ then (p₀ : ℝ) * u i j else 0) := fun j ↦ by
              split_ifs <;> ring
            simp_rw [hsimp, Finset.sum_sub_distrib]
            congr 1
            · by_cases hi : i = i₁
              · subst hi; simp [hu_in i hi₁ j₀]
              · simp [hi]
            · by_cases hi : i = i₀
              · subst hi; simp [hu_out i hi₀ j₀]
              · simp [hi]
        simp_rw [hstep, Finset.sum_sub_distrib]
        simp [Finset.mem_univ]
        ring
      have hpos : 0 < (p₀ : ℝ) * (b - a) := mul_pos hp₀ (sub_pos.mpr hab)
      linarith
    exact not_le_of_gt hobj_lt (hxD.2 x' hx'_feas)

/-- Expected `[SP]` objective of any optimal `[DAP]` solution on the two-level instance of
Proposition 1 is at most `|AD'| * b`. -/
theorem objE_le_of_isOptimalDAP [Fintype D] [Fintype S] [MeasurableSpace Ω] {θ : ℕ}
    {p₀ : unitInterval} (hp₀ : 0 < (p₀ : ℝ)) {a b : ℝ} (hb : 0 ≤ b) (hab : a < b)
    {AD' : Finset D} (hcap : Fintype.card S ≤ AD'.card * θ) {u : D → S → ℝ}
    (hu_in : ∀ i ∈ AD', ∀ j : S, u i j = b) (hu_out : ∀ i ∉ AD', ∀ j : S, u i j = a)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : D → S → Ω → ℝ}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    {xD : D → S → ℝ} (hxD : IsOptimalDAP θ u (fun _ _ ↦ (p₀ : ℝ)) xD) :
    objE u ξ μ xD ≤ (AD'.card : ℝ) * b := by
  have hzero := isOptimalDAP_eq_zero_of_notMem hp₀ hab hcap hu_in hu_out hxD
  rw [objE_def]
  calc
    ∑ i : D, valE u ξ μ xD i
        = ∑ i ∈ AD', valE u ξ μ xD i := by
          rw [← Finset.sum_subset (Finset.subset_univ AD')]
          intro i _ hi
          have hact : activeSupSet xD i = ∅ := by
            ext j; simp [mem_activeSupSet_iff, hzero i hi j]
          rw [valE_eq_subsetValE, hact, subsetValE_def]
          simp
    _ ≤ ∑ _i ∈ AD', b := Finset.sum_le_sum fun i hi ↦ by
          rw [valE_eq_subsetValE]
          exact subsetValE_le_of_le (hLaw i) hb fun j _ ↦ le_of_eq (hu_in i hi j)
    _ = (AD'.card : ℝ) * b := by simp

/-- Lower bound `min(|D|, |S|) * p₀ * a ≤ Obj^E(x_star)` via one-to-one diagonal matching. -/
theorem min_card_mul_le_objE_of_isOptimalSP [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} (hθ : 1 ≤ θ) {p₀ : unitInterval} {a : ℝ} (ha : 0 ≤ a) {u : D → S → ℝ}
    (hu : ∀ i j, a ≤ u i j) {μ : Measure Ω} {ξ : D → S → Ω → ℝ}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    {x_star : D → S → ℝ} (hx_star : IsOptimalSP θ u ξ μ x_star) :
    ((min (Fintype.card D) (Fintype.card S) : ℕ) : ℝ) * (p₀ : ℝ) * a ≤ objE u ξ μ x_star := by
  classical
  let m : ℕ := min (Fintype.card D) (Fintype.card S)
  let eD : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let eS : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let x_match : D → S → ℝ := fun i j ↦
    if (eD i).1 = (eS j).1 ∧ (eD i).1 < m then 1 else 0
  have hx_feas : IsFeasibleRec θ x_match := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · dsimp only [x_match]; split_ifs <;> simp
    · by_cases hi : (eD i).1 < m
      · let j₀ : S := eS.symm ⟨(eD i).1, lt_of_lt_of_le hi (min_le_right _ _)⟩
        rw [Finset.sum_eq_single j₀]
        · dsimp only [x_match]; split_ifs <;> [exact_mod_cast hθ; simp]
        · intro j _ hne
          have hne_val : (eD i).1 ≠ (eS j).1 := fun hval ↦
            hne (eS.injective (Fin.ext (by simp [j₀, hval])))
          simp [x_match, hne_val]
        · intro hj; exact False.elim (hj (Finset.mem_univ j₀))
      · simp [x_match, hi]
    · by_cases hj : (eS j).1 < m
      · let i₀ : D := eD.symm ⟨(eS j).1, lt_of_lt_of_le hj (min_le_left _ _)⟩
        rw [Finset.sum_eq_single i₀]
        · dsimp only [x_match]; split_ifs <;> norm_num
        · intro i _ hne
          have hne_val : (eD i).1 ≠ (eS j).1 := fun hval ↦
            hne (eD.injective (Fin.ext (by simp [i₀, hval])))
          simp [x_match, hne_val]
        · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
      · have h0 : ∀ i : D, x_match i j = 0 := fun i ↦ by
          dsimp only [x_match]
          split_ifs with h
          · exact False.elim (hj (h.1 ▸ h.2))
          · rfl
        simp [h0]
  have hmatch_lb : (m : ℝ) * (p₀ : ℝ) * a ≤ objE u ξ μ x_match := by
    let D₀ : Finset D := Finset.univ.filter (fun i ↦ (eD i).1 < m)
    have hD₀_card : D₀.card = m := by
      have hmD : m ≤ Fintype.card D := min_le_left _ _
      have hc : D₀.card = Fintype.card (Fin m) :=
        Finset.card_bij (fun i hi ↦ ⟨(eD i).1, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ eD.injective (Fin.ext (Fin.mk.inj h)))
          (fun k _ ↦ ⟨eD.symm ⟨k.1, lt_of_lt_of_le k.2 hmD⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩)
      simpa using hc
    rw [objE_def]
    calc
      (m : ℝ) * (p₀ : ℝ) * a = ∑ _i ∈ D₀, (p₀ : ℝ) * a := by
            rw [Finset.sum_const, hD₀_card, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ i ∈ D₀, valE u ξ μ x_match i := Finset.sum_le_sum fun i hi ↦ by
            have him : (eD i).1 < m := (Finset.mem_filter.mp hi).2
            let j₀ : S := eS.symm ⟨(eD i).1, lt_of_lt_of_le him (min_le_right _ _)⟩
            have hact : activeSupSet x_match i = {j₀} := by
              ext j
              rw [mem_activeSupSet_iff, Finset.mem_singleton]
              refine ⟨fun hx1 ↦ ?_, fun hjj ↦ ?_⟩
              · dsimp only [x_match] at hx1
                split_ifs at hx1 with h
                · exact eS.injective (Fin.ext (by simp [j₀, h.1]))
                · norm_num at hx1
              · rw [hjj]
                exact ite_eq_left_iff.mpr fun hnot ↦
                  False.elim (hnot ⟨by simp [j₀], him⟩)
            rw [valE_singleton_eq (ha.trans (hu i j₀)) (hLaw i j₀) hact]
            exact mul_le_mul_of_nonneg_left (hu i j₀) p₀.2.1
      _ ≤ ∑ i : D, valE u ξ μ x_match i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D₀) fun i _ _ ↦ by
              rw [valE_def]
              exact integral_nonneg fun ω ↦ by
                rw [demandMaxUtil_def]
                exact subsetMaxUtil_nonneg u ξ _ i ω
  exact hmatch_lb.trans (hx_star.2 x_match hx_feas)

/-- Parametric lower bound on `[DAP]` approximation gap (Section EC.1.3, proof of Proposition 1):
`1 - (|AD'| * b) / (min(|D|, |S|) * p₀ * a) ≤ approxGap u ξ μ x_star xD`. -/
theorem dap_approxGap_lower_bound [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} (hθ : 1 ≤ θ) (hD : 1 ≤ Fintype.card D) (hS : 1 ≤ Fintype.card S)
    {p₀ : unitInterval} (hp₀ : 0 < (p₀ : ℝ)) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {AD' : Finset D} (hcap : Fintype.card S ≤ AD'.card * θ) {u : D → S → ℝ}
    (hu_in : ∀ i ∈ AD', ∀ j : S, u i j = b) (hu_out : ∀ i ∉ AD', ∀ j : S, u i j = a)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : D → S → Ω → ℝ}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    {x_star xD : D → S → ℝ} (hx_star : IsOptimalSP θ u ξ μ x_star)
    (hxD : IsOptimalDAP θ u (fun _ _ ↦ (p₀ : ℝ)) xD) :
    0 < objE u ξ μ x_star ∧
      1 - ((AD'.card : ℝ) * b) /
          (((min (Fintype.card D) (Fintype.card S) : ℕ) : ℝ) * (p₀ : ℝ) * a) ≤
        approxGap u ξ μ x_star xD := by
  have hu : ∀ i j, a ≤ u i j := fun i j ↦ by
    by_cases hi : i ∈ AD'
    · rw [hu_in i hi j]; exact hab.le
    · rw [hu_out i hi j]
  have hmin_pos : (0 : ℝ) < ((min (Fintype.card D) (Fintype.card S) : ℕ) : ℝ) * (p₀ : ℝ) * a :=
    mul_pos (mul_pos (by exact_mod_cast lt_min hD hS) hp₀) ha
  have hstar_lb := min_card_mul_le_objE_of_isOptimalSP hθ ha.le hu hLaw hx_star
  have hstar_pos : 0 < objE u ξ μ x_star := hmin_pos.trans_le hstar_lb
  have hxD_ub := objE_le_of_isOptimalDAP hp₀ (ha.le.trans hab.le) hab hcap hu_in hu_out hLaw hxD
  have hratio : objE u ξ μ xD / objE u ξ μ x_star ≤
      ((AD'.card : ℝ) * b) /
        (((min (Fintype.card D) (Fintype.card S) : ℕ) : ℝ) * (p₀ : ℝ) * a) :=
    (div_le_div_of_nonneg_right hxD_ub hstar_pos.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (ha.le.trans hab.le))
        hmin_pos hstar_lb)
  refine ⟨hstar_pos, ?_⟩
  rw [approxGap_def, sub_div, div_self hstar_pos.ne']
  linarith

/-- **Proposition 1 (Section 3.2.1)**: for any utility interval `[a, b]` (`0 < a < b`),
homogeneous acceptance probability `p₀ ∈ (0, 1]`, and gap tolerance `δ > 0`, there exists a
recommend-to-match instance with independent Bernoulli(`p₀`) acceptances where the approximation
gap of every `[DAP]` optimal solution exceeds `1 - δ`. -/
theorem prop_unbound {a b : ℝ} (ha : 0 < a) (hab : a < b) {p₀ : unitInterval}
    (hp₀ : 0 < (p₀ : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N θ : ℕ), 1 ≤ N ∧ 1 ≤ θ ∧
      ∃ u : Fin N → Fin N → ℝ, (∀ i j, a ≤ u i j ∧ u i j ≤ b) ∧
        let Ω := (Fin N × Fin N → ℝ)
        let μ : Measure Ω := Measure.pi (fun _ : Fin N × Fin N ↦ Ber((1 : ℝ), 0, p₀))
        let ξ : Fin N → Fin N → Ω → ℝ := fun i j ω ↦ ω (i, j)
        IsProbabilityMeasure μ ∧
          (∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ) ∧
          iIndepFun (fun (e : Fin N × Fin N) (ω : Ω) ↦ ξ e.1 e.2 ω) μ ∧
          (∃ x_star, IsOptimalSP θ u ξ μ x_star) ∧
          (∃ xD, IsOptimalDAP θ u (fun _ _ ↦ (p₀ : ℝ)) xD) ∧
          ∀ x_star xD, IsOptimalSP θ u ξ μ x_star →
            IsOptimalDAP θ u (fun _ _ ↦ (p₀ : ℝ)) xD →
            0 < objE u ξ μ x_star ∧ 1 - δ < approxGap u ξ μ x_star xD := by
  obtain ⟨k, hk⟩ := exists_nat_gt (b / (δ * (p₀ : ℝ) * a))
  let θ : ℕ := max 2 k
  have hθ1 : 1 ≤ θ := le_trans (by omega) (le_max_left 2 k)
  let i₀ : Fin θ := ⟨0, by omega⟩
  let u : Fin θ → Fin θ → ℝ := fun i _ ↦ if i = i₀ then b else a
  have hu_bounds : ∀ i j, a ≤ u i j ∧ u i j ≤ b := fun i j ↦ by
    dsimp only [u]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  let Ω := (Fin θ × Fin θ → ℝ)
  let μ : Measure Ω := Measure.pi (fun _ : Fin θ × Fin θ ↦ Ber((1 : ℝ), 0, p₀))
  let ξ : Fin θ → Fin θ → Ω → ℝ := fun i j ω ↦ ω (i, j)
  have hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ :=
    fun i j ↦ hasLaw_eval_pi_bernoulli p₀ i j
  have hbound : b / ((θ : ℝ) * (p₀ : ℝ) * a) < δ := by
    have hlt : b / (δ * (p₀ : ℝ) * a) < (θ : ℝ) :=
      hk.trans_le (by exact_mod_cast le_max_right 2 k)
    have hden_pos : 0 < δ * (p₀ : ℝ) * a := mul_pos (mul_pos hδ hp₀) ha
    have hθ_pos : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ1
    rw [div_lt_iff₀ (mul_pos (mul_pos hθ_pos hp₀) ha)]
    linarith [(div_lt_iff₀ hden_pos).mp hlt]
  refine ⟨θ, θ, hθ1, hθ1, u, hu_bounds, inferInstance, hLaw,
    iIndepFun_eval_pi_bernoulli p₀, exists_isOptimalSP θ u ξ μ,
    exists_isOptimalDAP θ u (fun _ _ ↦ (p₀ : ℝ)), ?_⟩
  intro x_star xD hx_star hxD
  have hgap := dap_approxGap_lower_bound (D := Fin θ) (S := Fin θ) (θ := θ) hθ1
    (by simp; omega) (by simp; omega) hp₀ ha hab (AD' := {i₀}) (by simp)
    (fun i hi j ↦ by simp [Finset.mem_singleton.mp hi, u])
    (fun i hi j ↦ by simp [Finset.mem_singleton.not.mp hi, u])
    hLaw hx_star hxD
  have hmin : ((min (Fintype.card (Fin θ)) (Fintype.card (Fin θ)) : ℕ) : ℝ) = (θ : ℝ) := by
    simp
  have hcard : (({i₀} : Finset (Fin θ)).card : ℝ) = 1 := by simp
  rw [hmin, hcard, one_mul] at hgap
  exact ⟨hgap.1, by linarith⟩

end PropUnbound

/-! ### Deterministic inner maximization policy [DIMP], Big-M MILP, and [DIMP-LP] reduction -/

section DIMPFormulation

variable {D S Ω : Type*}

/-- Per-demand deterministic inner maximization value `max_{j ∈ A^S} p_{ij} u_{ij} x_{ij}`. -/
noncomputable def demandDIMPVal [Fintype S] (u p x : D → S → ℝ) (i : D) : ℝ :=
  Finset.univ.fold max 0 (fun j ↦ p i j * u i j * x i j)

lemma demandDIMPVal_def [Fintype S] (u p x : D → S → ℝ) (i : D) :
    demandDIMPVal u p x i = Finset.univ.fold max 0 (fun j ↦ p i j * u i j * x i j) := rfl

lemma demandDIMPVal_nonneg [Fintype S] (u p x : D → S → ℝ) (i : D) :
    0 ≤ demandDIMPVal u p x i :=
  fold_max_nonneg_aux Finset.univ _

lemma le_demandDIMPVal [Fintype S] (u p x : D → S → ℝ) (i : D) (j : S) :
    p i j * u i j * x i j ≤ demandDIMPVal u p x i := by
  rw [demandDIMPVal_def]
  exact le_fold_max_of_mem_aux Finset.univ (fun k ↦ p i k * u i k * x i k) (Finset.mem_univ j)

lemma demandDIMPVal_le_iff [Fintype S] (u p x : D → S → ℝ) (i : D) (c : ℝ) :
    demandDIMPVal u p x i ≤ c ↔ 0 ≤ c ∧ ∀ j : S, p i j * u i j * x i j ≤ c := by
  rw [demandDIMPVal_def, fold_max_le_iff_aux]; simp

/-- Objective function of `[DIMP]`: `∑ i ∈ A^D, max_{j ∈ A^S} p_{ij} u_{ij} x_{ij}`. -/
noncomputable def objDIMP [Fintype D] [Fintype S] (u p x : D → S → ℝ) : ℝ :=
  ∑ i : D, demandDIMPVal u p x i

lemma objDIMP_def [Fintype D] [Fintype S] (u p x : D → S → ℝ) :
    objDIMP u p x = ∑ i : D, demandDIMPVal u p x i := rfl

/-- Optimality predicate for `[DIMP]` over binary feasible recommendations `IsFeasibleRec θ x`. -/
def IsOptimalDIMP [Fintype D] [Fintype S] (θ : ℕ) (u p x : D → S → ℝ) : Prop :=
  IsFeasibleRec θ x ∧ ∀ x', IsFeasibleRec θ x' → objDIMP u p x' ≤ objDIMP u p x

lemma isOptimalDIMP_def [Fintype D] [Fintype S] (θ : ℕ) (u p x : D → S → ℝ) :
    IsOptimalDIMP θ u p x =
      (IsFeasibleRec θ x ∧ ∀ x', IsFeasibleRec θ x' → objDIMP u p x' ≤ objDIMP u p x) := rfl

@[simp]
lemma isOptimalDIMP_iff [Fintype D] [Fintype S] {θ : ℕ} {u p x : D → S → ℝ} :
    IsOptimalDIMP θ u p x ↔
      IsFeasibleRec θ x ∧ ∀ x', IsFeasibleRec θ x' → objDIMP u p x' ≤ objDIMP u p x := .rfl

/-- `[DIMP]` always admits an optimal binary recommendation matrix. -/
theorem exists_isOptimalDIMP [Fintype D] [Fintype S] (θ : ℕ) (u p : D → S → ℝ) :
    ∃ x : D → S → ℝ, IsOptimalDIMP θ u p x :=
  exists_max_on_isFeasibleRec θ (objDIMP u p)

/-- Big-M MILP linearization constraints for `[DIMP]` (Section 3.2.2). -/
def IsFeasibleDIMPMILP [Fintype D] [Fintype S] (θ : ℕ) (u p : D → S → ℝ) (M : D → ℝ)
    (x z : D → S → ℝ) (v : D → ℝ) : Prop :=
  IsFeasibleRec θ x ∧
    (∀ i j, z i j ≤ x i j) ∧
    (∀ i, ∑ j : S, z i j ≤ 1) ∧
    (∀ i j, v i ≤ p i j * u i j + M i * (1 - z i j)) ∧
    (∀ i, v i ≤ M i * ∑ j : S, z i j) ∧
    (∀ i, 0 ≤ v i) ∧
    (∀ i j, z i j = 0 ∨ z i j = 1)

lemma isFeasibleDIMPMILP_def [Fintype D] [Fintype S] (θ : ℕ) (u p : D → S → ℝ) (M : D → ℝ)
    (x z : D → S → ℝ) (v : D → ℝ) :
    IsFeasibleDIMPMILP θ u p M x z v =
      (IsFeasibleRec θ x ∧ (∀ i j, z i j ≤ x i j) ∧ (∀ i, ∑ j : S, z i j ≤ 1) ∧
        (∀ i j, v i ≤ p i j * u i j + M i * (1 - z i j)) ∧
        (∀ i, v i ≤ M i * ∑ j : S, z i j) ∧ (∀ i, 0 ≤ v i) ∧
        (∀ i j, z i j = 0 ∨ z i j = 1)) := rfl

@[simp]
lemma isFeasibleDIMPMILP_iff [Fintype D] [Fintype S] {θ : ℕ} {u p : D → S → ℝ} {M : D → ℝ}
    {x z : D → S → ℝ} {v : D → ℝ} :
    IsFeasibleDIMPMILP θ u p M x z v ↔
      IsFeasibleRec θ x ∧ (∀ i j, z i j ≤ x i j) ∧ (∀ i, ∑ j : S, z i j ≤ 1) ∧
        (∀ i j, v i ≤ p i j * u i j + M i * (1 - z i j)) ∧
        (∀ i, v i ≤ M i * ∑ j : S, z i j) ∧ (∀ i, 0 ≤ v i) ∧
        (∀ i j, z i j = 0 ∨ z i j = 1) := .rfl

/-- Objective of the Big-M MILP linearization of `[DIMP]`. -/
def objDIMPMILP [Fintype D] (v : D → ℝ) : ℝ := ∑ i : D, v i

lemma objDIMPMILP_def [Fintype D] (v : D → ℝ) : objDIMPMILP v = ∑ i : D, v i := rfl

/-- Optimality predicate for the Big-M MILP linearization of `[DIMP]`. -/
def IsOptimalDIMPMILP [Fintype D] [Fintype S] (θ : ℕ) (u p : D → S → ℝ) (M : D → ℝ)
    (x z : D → S → ℝ) (v : D → ℝ) : Prop :=
  IsFeasibleDIMPMILP θ u p M x z v ∧
    ∀ x' z' v', IsFeasibleDIMPMILP θ u p M x' z' v' → objDIMPMILP v' ≤ objDIMPMILP v

lemma isOptimalDIMPMILP_def [Fintype D] [Fintype S] (θ : ℕ) (u p : D → S → ℝ) (M : D → ℝ)
    (x z : D → S → ℝ) (v : D → ℝ) :
    IsOptimalDIMPMILP θ u p M x z v =
      (IsFeasibleDIMPMILP θ u p M x z v ∧
        ∀ x' z' v', IsFeasibleDIMPMILP θ u p M x' z' v' →
          objDIMPMILP v' ≤ objDIMPMILP v) := rfl

@[simp]
lemma isOptimalDIMPMILP_iff [Fintype D] [Fintype S] {θ : ℕ} {u p : D → S → ℝ} {M : D → ℝ}
    {x z : D → S → ℝ} {v : D → ℝ} :
    IsOptimalDIMPMILP θ u p M x z v ↔
      IsFeasibleDIMPMILP θ u p M x z v ∧
        ∀ x' z' v', IsFeasibleDIMPMILP θ u p M x' z' v' →
          objDIMPMILP v' ≤ objDIMPMILP v := .rfl

/-- Every binary feasible `x` lifts to a Big-M MILP feasible `(x, z, v)` attaining
`objDIMP u p x`. -/
theorem exists_isFeasibleDIMPMILP_of_isFeasibleRec [Fintype D] [Fintype S] {θ : ℕ}
    {u p : D → S → ℝ} {M : D → ℝ} (hnonneg : ∀ i j, 0 ≤ p i j * u i j)
    (hM : ∀ i j, p i j * u i j ≤ M i) {x : D → S → ℝ} (hx : IsFeasibleRec θ x) :
    ∃ z v, IsFeasibleDIMPMILP θ u p M x z v ∧ objDIMPMILP v = objDIMP u p x := by
  classical
  have hrow : ∀ i : D, ∃ (zi : S → ℝ) (vi : ℝ),
      (∀ j, zi j ≤ x i j) ∧ (∑ j : S, zi j ≤ 1) ∧
      (∀ j, vi ≤ p i j * u i j + M i * (1 - zi j)) ∧ (vi ≤ M i * ∑ j : S, zi j) ∧
      (0 ≤ vi) ∧ (∀ j, zi j = 0 ∨ zi j = 1) ∧ vi = demandDIMPVal u p x i := by
    intro i
    by_cases hact : (activeSupSet x i).Nonempty
    · obtain ⟨jstar, hjstar, hjmax⟩ :=
        (activeSupSet x i).exists_max_image (fun j ↦ p i j * u i j) hact
      have hxjstar : x i jstar = 1 := mem_activeSupSet_iff.mp hjstar
      refine ⟨fun j ↦ if j = jstar then 1 else 0, p i jstar * u i jstar,
        fun j ↦ ?_, by simp, fun j ↦ ?_, ?_, hnonneg i jstar,
        fun j ↦ by dsimp only; split_ifs <;> simp, ?_⟩
      · dsimp only; split_ifs with hj
        · rw [hj, hxjstar]
        · exact hx.nonneg i j
      · dsimp only; split_ifs with hj
        · simp [hj]
        · linarith [hM i jstar, hnonneg i j]
      · simpa using hM i jstar
      · refine le_antisymm (by simpa [hxjstar] using le_demandDIMPVal u p x i jstar) ?_
        rw [demandDIMPVal_le_iff]
        refine ⟨hnonneg i jstar, fun j ↦ ?_⟩
        rcases hx.1 i j with h0 | h1
        · simp [h0, hnonneg i jstar]
        · simpa [h1] using hjmax j (mem_activeSupSet_iff.mpr h1)
    · have hx0 : ∀ j : S, x i j = 0 := fun j ↦ (hx.1 i j).resolve_right fun h1 ↦
        hact ⟨j, mem_activeSupSet_iff.mpr h1⟩
      refine ⟨fun _ ↦ 0, 0, fun j ↦ by simp [hx0 j], by simp, fun j ↦ ?_, by simp, le_rfl,
        fun _ ↦ Or.inl rfl, ?_⟩
      · linarith [hnonneg i j, hM i j]
      · refine le_antisymm (demandDIMPVal_nonneg u p x i) ?_
        rw [demandDIMPVal_le_iff]
        exact ⟨le_rfl, fun j ↦ by simp [hx0 j]⟩
  choose z v hz_x hz_sum hv_u hv_M hv_0 hz_bin hv_eq using hrow
  exact ⟨z, v, ⟨hx, hz_x, hz_sum, hv_u, hv_M, hv_0, hz_bin⟩,
    by simp [objDIMPMILP_def, objDIMP_def, hv_eq]⟩

/-- Every Big-M MILP feasible `(x, z, v)` satisfies `objDIMPMILP v ≤ objDIMP u p x`. -/
theorem objDIMPMILP_le_objDIMP_of_isFeasibleDIMPMILP [Fintype D] [Fintype S] {θ : ℕ}
    {u p : D → S → ℝ} {M : D → ℝ} {x z : D → S → ℝ} {v : D → ℝ}
    (hfeas : IsFeasibleDIMPMILP θ u p M x z v) :
    objDIMPMILP v ≤ objDIMP u p x := by
  rw [objDIMPMILP_def, objDIMP_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hzero : ∀ j : S, z i j = 0
  · have hsum0 : ∑ j : S, z i j = 0 := Finset.sum_eq_zero fun j _ ↦ hzero j
    have hv0 : v i = 0 := le_antisymm (by simpa [hsum0] using hfeas.2.2.2.2.1 i)
      (hfeas.2.2.2.2.2.1 i)
    rw [hv0]
    exact demandDIMPVal_nonneg u p x i
  · push Not at hzero
    obtain ⟨j₀, hj₀⟩ := hzero
    have hz1 : z i j₀ = 1 := (hfeas.2.2.2.2.2.2 i j₀).resolve_left hj₀
    have hx1 : x i j₀ = 1 := le_antisymm (hfeas.1.le_one i j₀) (hz1 ▸ hfeas.2.1 i j₀)
    have hvu : v i ≤ p i j₀ * u i j₀ := by simpa [hz1] using hfeas.2.2.2.1 i j₀
    exact (by simpa [hx1] using hvu : v i ≤ p i j₀ * u i j₀ * x i j₀).trans
      (le_demandDIMPVal u p x i j₀)

/-- The Big-M MILP linearization of `[DIMP]` always admits an optimal solution. -/
theorem exists_isOptimalDIMPMILP [Fintype D] [Fintype S] (θ : ℕ) (u p : D → S → ℝ) (M : D → ℝ)
    (hnonneg : ∀ i j, 0 ≤ p i j * u i j) (hM : ∀ i j, p i j * u i j ≤ M i) :
    ∃ x z v, IsOptimalDIMPMILP θ u p M x z v := by
  obtain ⟨x, hx⟩ := exists_isOptimalDIMP θ u p
  obtain ⟨z, v, hfeas, hobj⟩ := exists_isFeasibleDIMPMILP_of_isFeasibleRec hnonneg hM hx.1
  exact ⟨x, z, v, hfeas, fun x' _ _ hfeas' ↦
    (objDIMPMILP_le_objDIMP_of_isFeasibleDIMPMILP hfeas').trans ((hx.2 x' hfeas'.1).trans hobj.ge)⟩

/-- Optimal objective values of `[DIMP]` and its Big-M MILP coincide. -/
theorem objDIMPMILP_eq_objDIMP_of_isOptimal [Fintype D] [Fintype S] {θ : ℕ} {u p : D → S → ℝ}
    {M : D → ℝ} (hnonneg : ∀ i j, 0 ≤ p i j * u i j) (hM : ∀ i j, p i j * u i j ≤ M i)
    {x x' z' : D → S → ℝ} {v' : D → ℝ} (hdimp : IsOptimalDIMP θ u p x)
    (hmilp : IsOptimalDIMPMILP θ u p M x' z' v') :
    objDIMPMILP v' = objDIMP u p x := by
  refine le_antisymm
    ((objDIMPMILP_le_objDIMP_of_isFeasibleDIMPMILP hmilp.1).trans (hdimp.2 x' hmilp.1.1)) ?_
  obtain ⟨z, v, hfeas, hobj⟩ := exists_isFeasibleDIMPMILP_of_isFeasibleRec hnonneg hM hdimp.1
  exact hobj.symm.trans_le (hmilp.2 x z v hfeas)

/-- The set of optimal `x`-solutions of `[DIMP]` coincides with the `x`-projection of the set of
optimal solutions of its Big-M MILP linearization. -/
theorem isOptimalDIMP_iff_exists_isOptimalDIMPMILP [Fintype D] [Fintype S] {θ : ℕ}
    {u p : D → S → ℝ} {M : D → ℝ} (hnonneg : ∀ i j, 0 ≤ p i j * u i j)
    (hM : ∀ i j, p i j * u i j ≤ M i) (x : D → S → ℝ) :
    IsOptimalDIMP θ u p x ↔ ∃ z v, IsOptimalDIMPMILP θ u p M x z v := by
  constructor
  · intro hdimp
    obtain ⟨z, v, hfeas, hobj⟩ := exists_isFeasibleDIMPMILP_of_isFeasibleRec hnonneg hM hdimp.1
    exact ⟨z, v, hfeas, fun x' _ _ hfeas' ↦
      (objDIMPMILP_le_objDIMP_of_isFeasibleDIMPMILP hfeas').trans
        ((hdimp.2 x' hfeas'.1).trans hobj.ge)⟩
  · rintro ⟨z, v, hmilp⟩
    refine ⟨hmilp.1.1, fun x' hx' ↦ ?_⟩
    obtain ⟨z', v', hfeas', hobj'⟩ := exists_isFeasibleDIMPMILP_of_isFeasibleRec hnonneg hM hx'
    exact hobj'.symm.trans_le
      ((hmilp.2 x' z' v' hfeas').trans (objDIMPMILP_le_objDIMP_of_isFeasibleDIMPMILP hmilp.1))

/-- When each demand is recommended to at most one supplier (`IsFeasibleRec 1 x`) and weighted
utilities are nonnegative, `[DIMP]` and `[DAP]` objectives coincide. -/
theorem objDIMP_eq_objDAP_of_isFeasibleRec_one [Fintype D] [Fintype S] {u p : D → S → ℝ}
    (hnonneg : ∀ i j, 0 ≤ p i j * u i j) {x : D → S → ℝ} (hx : IsFeasibleRec 1 x) :
    objDIMP u p x = objDAP u p x := by
  classical
  rw [objDIMP_def, objDAP_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (card_activeSupSet_le hx i) with h0 | h1
  · have hemp : activeSupSet x i = ∅ := Finset.card_eq_zero.mp h0
    have hx0 : ∀ j : S, x i j = 0 := fun j ↦ (hx.1 i j).resolve_right fun h1' ↦ by
      have hm := mem_activeSupSet_iff.mpr h1'
      rw [hemp] at hm
      exact Finset.notMem_empty j hm
    have hdimp0 : demandDIMPVal u p x i = 0 := le_antisymm
      (demandDIMPVal_le_iff u p x i 0 |>.mpr ⟨le_rfl, fun j ↦ by simp [hx0 j]⟩)
      (demandDIMPVal_nonneg u p x i)
    simp [hdimp0, hx0]
  · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h1
    have hxj0 : x i j₀ = 1 := mem_activeSupSet_iff.mp (hj₀ ▸ Finset.mem_singleton_self j₀)
    have hx_other : ∀ j : S, j ≠ j₀ → x i j = 0 := fun j hne ↦
      (hx.1 i j).resolve_right fun h1' ↦ hne (Finset.mem_singleton.mp
        (hj₀ ▸ mem_activeSupSet_iff.mpr h1'))
    have hdimp_eq : demandDIMPVal u p x i = p i j₀ * u i j₀ := by
      refine le_antisymm ?_ (by simpa [hxj0] using le_demandDIMPVal u p x i j₀)
      rw [demandDIMPVal_le_iff]
      refine ⟨hnonneg i j₀, fun j ↦ ?_⟩
      by_cases hjj : j = j₀
      · subst hjj; simp [hxj0]
      · simp [hx_other j hjj, hnonneg i j₀]
    rw [hdimp_eq, Finset.sum_eq_single j₀]
    · simp [hxj0]
    · intro j _ hne; simp [hx_other j hne]
    · intro hj; exact False.elim (hj (Finset.mem_univ j₀))

/-- Pruning any `IsFeasibleRec θ x` down to its highest-weighted-utility supplier per demand yields
a `1`-recommendation feasible matrix `x'` (`IsFeasibleRec 1 x'`) with the same `[DIMP]` objective
(and equal `[DAP]` objective). -/
theorem exists_isFeasibleRec_one_eq_objDIMP [Fintype D] [Fintype S] {θ : ℕ} {u p : D → S → ℝ}
    (hnonneg : ∀ i j, 0 ≤ p i j * u i j) {x : D → S → ℝ} (hx : IsFeasibleRec θ x) :
    ∃ x' : D → S → ℝ, IsFeasibleRec 1 x' ∧ objDIMP u p x' = objDIMP u p x ∧
      objDAP u p x' = objDIMP u p x := by
  classical
  have hrow : ∀ i : D, ∃ xi' : S → ℝ,
      (∀ j, xi' j = 0 ∨ xi' j = 1) ∧ (∑ j : S, xi' j ≤ 1) ∧ (∀ j, xi' j ≤ x i j) ∧
      Finset.univ.fold max 0 (fun j ↦ p i j * u i j * xi' j) = demandDIMPVal u p x i := by
    intro i
    by_cases hact : (activeSupSet x i).Nonempty
    · obtain ⟨jstar, hjstar, hjmax⟩ :=
        (activeSupSet x i).exists_max_image (fun j ↦ p i j * u i j) hact
      have hxjstar : x i jstar = 1 := mem_activeSupSet_iff.mp hjstar
      refine ⟨fun j ↦ if j = jstar then 1 else 0,
        fun j ↦ by dsimp only; split_ifs <;> simp, by simp, fun j ↦ ?_, ?_⟩
      · dsimp only; split_ifs with h
        · rw [h, hxjstar]
        · exact hx.nonneg i j
      · refine le_antisymm ?_ ?_
        · rw [fold_max_le_iff_aux]
          refine ⟨demandDIMPVal_nonneg u p x i, fun j _ ↦ ?_⟩
          dsimp only; split_ifs with h
          · rw [h, mul_one]; simpa [hxjstar] using le_demandDIMPVal u p x i jstar
          · simpa using demandDIMPVal_nonneg u p x i
        · rw [demandDIMPVal_le_iff]
          refine ⟨fold_max_nonneg_aux Finset.univ _, fun j ↦ ?_⟩
          rcases hx.1 i j with h0 | h1
          · simp [h0, fold_max_nonneg_aux]
          · have hle := hjmax j (mem_activeSupSet_iff.mpr h1)
            have hle' := le_fold_max_of_mem_aux Finset.univ
              (fun k ↦ p i k * u i k * (if k = jstar then 1 else 0)) (Finset.mem_univ jstar)
            simp only [ite_true, mul_one] at hle'
            simpa [h1] using hle.trans hle'
    · have hx0 : ∀ j : S, x i j = 0 := fun j ↦ (hx.1 i j).resolve_right fun h1 ↦
        hact ⟨j, mem_activeSupSet_iff.mpr h1⟩
      refine ⟨fun _ ↦ 0, fun _ ↦ Or.inl rfl, by simp, fun j ↦ by simp [hx0 j], ?_⟩
      rw [demandDIMPVal_def]
      congr 1; ext j; simp [hx0 j]
  choose x' hx'_bin hx'_row hx'_le hx'_val using hrow
  have hx'1 : IsFeasibleRec 1 x' :=
    ⟨hx'_bin, fun i ↦ by simpa using hx'_row i,
      fun j ↦ (Finset.sum_le_sum fun i _ ↦ hx'_le i j).trans (hx.2.2 j)⟩
  have hobj_dimp : objDIMP u p x' = objDIMP u p x := by
    rw [objDIMP_def, objDIMP_def]
    exact Finset.sum_congr rfl fun i _ ↦ hx'_val i
  exact ⟨x', hx'1, hobj_dimp,
    (objDIMP_eq_objDAP_of_isFeasibleRec_one hnonneg hx'1).symm.trans hobj_dimp⟩

/-- A `[DIMP]` optimal solution obtained via the reduced single-recommendation policy
(`IsFeasibleRec 1 x` and `IsOptimalDIMP θ u p x`, corresponding to `[DIMP-LP]`). -/
def IsOptimalDIMPReduced [Fintype D] [Fintype S] (θ : ℕ) (u p x : D → S → ℝ) : Prop :=
  IsFeasibleRec 1 x ∧ IsOptimalDIMP θ u p x

lemma isOptimalDIMPReduced_def [Fintype D] [Fintype S] (θ : ℕ) (u p x : D → S → ℝ) :
    IsOptimalDIMPReduced θ u p x = (IsFeasibleRec 1 x ∧ IsOptimalDIMP θ u p x) := rfl

@[simp]
lemma isOptimalDIMPReduced_iff [Fintype D] [Fintype S] {θ : ℕ} {u p x : D → S → ℝ} :
    IsOptimalDIMPReduced θ u p x ↔ IsFeasibleRec 1 x ∧ IsOptimalDIMP θ u p x := .rfl

private lemma isFeasibleRec_mono {θ₁ θ₂ : ℕ} [Fintype D] [Fintype S] (hθ : θ₁ ≤ θ₂)
    {x : D → S → ℝ} (hx : IsFeasibleRec θ₁ x) : IsFeasibleRec θ₂ x :=
  ⟨hx.1, fun i ↦ (hx.2.1 i).trans (by exact_mod_cast hθ), hx.2.2⟩

/-- When `1 ≤ θ` and `p * u ≥ 0`, reduced `[DIMP]` optimality coincides with binary `[DAP]`
optimality at `θ = 1`. -/
theorem isOptimalDIMPReduced_iff_isOptimalDAP_one [Fintype D] [Fintype S] {θ : ℕ}
    (hθ : 1 ≤ θ) {u p : D → S → ℝ} (hnonneg : ∀ i j, 0 ≤ p i j * u i j)
    {x : D → S → ℝ} :
    IsOptimalDIMPReduced θ u p x ↔ IsOptimalDAP 1 u p x := by
  constructor
  · rintro ⟨hx1, -, hxopt⟩
    refine ⟨hx1, fun x' hx' ↦ ?_⟩
    rw [← objDIMP_eq_objDAP_of_isFeasibleRec_one hnonneg hx1,
      ← objDIMP_eq_objDAP_of_isFeasibleRec_one hnonneg hx']
    exact hxopt x' (isFeasibleRec_mono hθ hx')
  · rintro ⟨hx1, hxopt⟩
    refine ⟨hx1, isFeasibleRec_mono hθ hx1, fun x' hx' ↦ ?_⟩
    obtain ⟨x'', hx''1, -, hdap_eq⟩ := exists_isFeasibleRec_one_eq_objDIMP hnonneg hx'
    rw [objDIMP_eq_objDAP_of_isFeasibleRec_one hnonneg hx1, ← hdap_eq]
    exact hxopt x'' hx''1

/-- When `1 ≤ θ` and `p * u ≥ 0`, `IsOptimalDIMPReduced θ u p x` holds if and only if `x` is
binary and optimal for the unit-capacity LP `[DIMP-LP]` (`IsOptimalDAPFrac 1 u p x`). -/
theorem isOptimalDIMPReduced_iff_isOptimalDAPFrac_binary [Fintype D] [Fintype S] {θ : ℕ}
    (hθ : 1 ≤ θ) {u p : D → S → ℝ} (hnonneg : ∀ i j, 0 ≤ p i j * u i j)
    {x : D → S → ℝ} :
    IsOptimalDIMPReduced θ u p x ↔
      (∀ i j, x i j = 0 ∨ x i j = 1) ∧ IsOptimalDAPFrac 1 u p x := by
  rw [isOptimalDIMPReduced_iff_isOptimalDAP_one hθ hnonneg]
  exact ⟨fun h ↦ ⟨h.1.1, h.to_isOptimalDAPFrac⟩,
    fun ⟨hbin, hfrac⟩ ↦ ⟨⟨hbin, hfrac.1.2.1, hfrac.1.2.2⟩,
      fun x' hx' ↦ hfrac.2 x' hx'.to_isFeasibleFrac⟩⟩

/-- Existence of a binary reduced `[DIMP]` optimal solution that is simultaneously optimal for
the fractional `[DIMP-LP]` linear program (`IsOptimalDAPFrac 1`). -/
theorem exists_isOptimalDIMPReduced [Fintype D] [Fintype S] {θ : ℕ} (hθ : 1 ≤ θ)
    {u p : D → S → ℝ} (hnonneg : ∀ i j, 0 ≤ p i j * u i j) :
    ∃ xM : D → S → ℝ, IsOptimalDIMPReduced θ u p xM ∧ IsOptimalDAPFrac 1 u p xM := by
  obtain ⟨xM, hxM⟩ := exists_isOptimalDAP 1 u p
  exact ⟨xM, (isOptimalDIMPReduced_iff_isOptimalDAP_one hθ hnonneg).mpr hxM,
    hxM.to_isOptimalDAPFrac⟩

/-- Optimal objective values of `[DIMP]`, its Big-M MILP, binary `[DIMP-LP]`, and fractional
`[DIMP-LP]` all coincide when `1 ≤ θ` and `0 ≤ p i j * u i j ≤ M i`. -/
theorem objDIMP_eq_objDIMPMILP_eq_objDAP_one_of_isOptimal [Fintype D] [Fintype S] {θ : ℕ}
    (hθ : 1 ≤ θ) {u p : D → S → ℝ} {M : D → ℝ} (hnonneg : ∀ i j, 0 ≤ p i j * u i j)
    (hM : ∀ i j, p i j * u i j ≤ M i)
    {xDIMP xMILP zMILP xLPBin xLPFrac : D → S → ℝ} {vMILP : D → ℝ}
    (hdimp : IsOptimalDIMP θ u p xDIMP)
    (hmilp : IsOptimalDIMPMILP θ u p M xMILP zMILP vMILP)
    (hbin : IsOptimalDAP 1 u p xLPBin)
    (hfrac : IsOptimalDAPFrac 1 u p xLPFrac) :
    objDIMP u p xDIMP = objDIMPMILP vMILP ∧
      objDIMPMILP vMILP = objDAP u p xLPBin ∧
      objDAP u p xLPBin = objDAP u p xLPFrac := by
  have h1 : objDIMP u p xDIMP = objDIMPMILP vMILP :=
    (objDIMPMILP_eq_objDIMP_of_isOptimal hnonneg hM hdimp hmilp).symm
  have hred : IsOptimalDIMPReduced θ u p xLPBin :=
    (isOptimalDIMPReduced_iff_isOptimalDAP_one hθ hnonneg).mpr hbin
  have h2 : objDIMP u p xDIMP = objDAP u p xLPBin := by
    have heq_dimp : objDIMP u p xDIMP = objDIMP u p xLPBin :=
      le_antisymm (hred.2.2 xDIMP hdimp.1) (hdimp.2 xLPBin hred.2.1)
    rw [heq_dimp, objDIMP_eq_objDAP_of_isFeasibleRec_one hnonneg hbin.1]
  exact ⟨h1, h1.symm.trans h2, objDAP_eq_of_isOptimal hbin hfrac⟩

/-- Expected `[SP]` objective upper bound for any single-recommendation policy
(`IsFeasibleRec 1 x`) under Bernoulli(`p₀`) acceptances and `0 ≤ u i j ≤ b i`:
`objE u ξ μ x ≤ ∑ i : D, (p₀ : ℝ) * b i`. -/
theorem objE_le_of_isFeasibleRec_one [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {p₀ : unitInterval} {u : D → S → ℝ} {b : D → ℝ}
    (hu : ∀ i j, 0 ≤ u i j ∧ u i j ≤ b i) (hb : ∀ i, 0 ≤ b i)
    {μ : Measure Ω} {ξ : D → S → Ω → ℝ}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    {x : D → S → ℝ} (hx : IsFeasibleRec 1 x) :
    objE u ξ μ x ≤ ∑ i : D, (p₀ : ℝ) * b i := by
  classical
  rw [objE_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (card_activeSupSet_le hx i) with h0 | h1
  · rw [valE_eq_subsetValE, Finset.card_eq_zero.mp h0, subsetValE_def]
    simp only [subsetMaxUtil_empty, integral_zero]
    exact mul_nonneg p₀.2.1 (hb i)
  · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h1
    let _ : IsProbabilityMeasure μ := (hLaw i j₀).isProbabilityMeasure
    rw [valE_singleton_eq (hu i j₀).1 (hLaw i j₀) hj₀]
    exact mul_le_mul_of_nonneg_left (hu i j₀).2 p₀.2.1

end DIMPFormulation

/-! ### Proposition 2 (Section 3.2.2): Unbounded approximation gap of `[DIMP]` -/

section PropDapNew

variable {D S Ω : Type*}

private lemma sum_rankProb_eq_one_sub_pow (p : ℝ) (θ : ℕ) :
    ∑ r : Fin θ, p * (1 - p) ^ r.1 = 1 - (1 - p) ^ θ := by
  have hterm : ∀ r : ℕ, p * (1 - p) ^ r = (1 - p) ^ r - (1 - p) ^ (r + 1) := fun r ↦ by ring
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ p * (1 - p) ^ r)]
  simp_rw [hterm]
  simpa using Finset.sum_range_sub' (fun r ↦ (1 - p) ^ r) θ

/-- Lower bound on `objE u ξ μ x_star` when `θ * |D| ≤ |S|` (`γ ≥ θ`) and `a ≤ u i j`:
`|D| * (1 - (1 - p₀) ^ θ) * a ≤ objE u ξ μ x_star`. -/
theorem card_mul_one_sub_pow_le_objE_of_isOptimalSP [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} (hγ : θ * Fintype.card D ≤ Fintype.card S) {p₀ : unitInterval} {a : ℝ}
    (ha : 0 ≤ a) {u : D → S → ℝ} (hu : ∀ i j, a ≤ u i j)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : D → S → Ω → ℝ}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {x_star : D → S → ℝ} (hx_star : IsOptimalSP θ u ξ μ x_star) :
    (Fintype.card D : ℝ) * (1 - (1 - (p₀ : ℝ)) ^ θ) * a ≤ objE u ξ μ x_star := by
  classical
  let eD : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let eS : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let x_blk : D → S → ℝ := fun i j ↦
    if (eD i).1 * θ ≤ (eS j).1 ∧ (eS j).1 < ((eD i).1 + 1) * θ then 1 else 0
  have hcard_act : ∀ i : D, (activeSupSet x_blk i).card = θ := fun i ↦ by
    have hlt_S : ∀ r : Fin θ, (eD i).1 * θ + r.1 < Fintype.card S := fun r ↦ by
      have h1 : (eD i).1 * θ + r.1 < (eD i).1 * θ + θ := Nat.add_lt_add_left r.isLt _
      have h2 : (eD i).1 * θ + θ = ((eD i).1 + 1) * θ := by ring
      have h3 : ((eD i).1 + 1) * θ ≤ Fintype.card D * θ := Nat.mul_le_mul_right θ (eD i).isLt
      have h4 : Fintype.card D * θ ≤ Fintype.card S := by simpa [Nat.mul_comm] using hγ
      exact h1.trans_le (h2 ▸ h3.trans h4)
    have heq : (activeSupSet x_blk i).card = Fintype.card (Fin θ) :=
      Finset.card_bij
        (fun j hj ↦ ⟨(eS j).1 - (eD i).1 * θ, by
          have hxj : x_blk i j = 1 := mem_activeSupSet_iff.mp hj
          dsimp only [x_blk] at hxj
          split_ifs at hxj with h
          · have hlt : (eS j).1 < (eD i).1 * θ + θ := by linarith [h.2]
            omega
          · norm_num at hxj⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have hx1 : x_blk i j₁ = 1 := mem_activeSupSet_iff.mp hj₁
          have hx2 : x_blk i j₂ = 1 := mem_activeSupSet_iff.mp hj₂
          dsimp only [x_blk] at hx1 hx2
          split_ifs at hx1 with h1 <;> [skip; norm_num at hx1]
          split_ifs at hx2 with h2 <;> [skip; norm_num at hx2]
          exact eS.injective (Fin.ext (by have := Fin.mk.inj h; omega)))
        (fun r _ ↦ ⟨eS.symm ⟨(eD i).1 * θ + r.1, hlt_S r⟩,
          mem_activeSupSet_iff.mpr (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (by
            have hr2 : (eD i).1 * θ + r.1 < ((eD i).1 + 1) * θ := by nlinarith [r.isLt]
            simp [hr2]))),
          by ext; simp⟩)
    simpa using heq
  have hx_feas : IsFeasibleRec θ x_blk := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · dsimp only [x_blk]; split_ifs <;> simp
    · have hsum_ind : ∑ j : S, x_blk i j = ((activeSupSet x_blk i).card : ℝ) := by
        have heq : ∑ j : S, x_blk i j = ∑ j : S, if x_blk i j = 1 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [x_blk]
            by_cases h : (eD i).1 * θ ≤ (eS j).1 ∧ (eS j).1 < ((eD i).1 + 1) * θ <;>
              simp [h]
        rw [heq, Finset.sum_boole]
        congr 1
      rw [hsum_ind, hcard_act i]
    · by_cases hex : ∃ i₀ : D, (eD i₀).1 * θ ≤ (eS j).1 ∧ (eS j).1 < ((eD i₀).1 + 1) * θ
      · obtain ⟨i₀, hi₀⟩ := hex
        rw [Finset.sum_eq_single i₀]
        · exact le_of_eq (ite_eq_left_iff.mpr fun h ↦ False.elim (h hi₀))
        · intro i _ hne
          refine ite_eq_right_iff.mpr fun hi ↦ False.elim (hne (eD.injective (Fin.ext ?_)))
          by_contra hne_val
          rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
          · have hle : ((eD i).1 + 1) * θ ≤ (eD i₀).1 * θ := Nat.mul_le_mul_right θ hlt
            omega
          · have hle : ((eD i₀).1 + 1) * θ ≤ (eD i).1 * θ := Nat.mul_le_mul_right θ hgt
            omega
        · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
      · push Not at hex
        have h0 : ∀ i : D, x_blk i j = 0 := fun i ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt.mpr (hex i h.1))
        simp [h0]
  have hblk_lb : (Fintype.card D : ℝ) * (1 - (1 - (p₀ : ℝ)) ^ θ) * a ≤ objE u ξ μ x_blk := by
    rw [objE_def]
    calc
      (Fintype.card D : ℝ) * (1 - (1 - (p₀ : ℝ)) ^ θ) * a
          = ∑ _i : D, (1 - (1 - (p₀ : ℝ)) ^ θ) * a := by simp [mul_assoc]
      _ ≤ ∑ i : D, valE u ξ μ x_blk i := Finset.sum_le_sum fun i _ ↦ by
            obtain ⟨ord, hanti⟩ := exists_descending_equiv_aux (u i) (activeSupSet x_blk i)
            rw [valE_eq_sum_rank_homo (fun j ↦ ha.trans (hu i j)) (hLaw i) (hIndep i)
              x_blk ord hanti]
            have hsum_lb :
                ∑ r : Fin (activeSupSet x_blk i).card,
                    ((p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ r.1) * a ≤
                  ∑ r : Fin (activeSupSet x_blk i).card,
                    ((p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ r.1) * u i (ord r).1 :=
              Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hu i _)
                (mul_nonneg p₀.2.1 (pow_nonneg (sub_nonneg.mpr p₀.2.2) r.1))
            refine le_trans ?_ hsum_lb
            rw [← Finset.sum_mul, sum_rankProb_eq_one_sub_pow (p₀ : ℝ) (activeSupSet x_blk i).card,
              hcard_act i]
  exact hblk_lb.trans (hx_star.2 x_blk hx_feas)

/-- Parametric lower bound on the `[DIMP]` approximation gap (Section EC.1.4, proof of
Proposition 2): when `1 < θ`, `|D| ≥ 1`, `γ ≥ θ`, `0 < a ≤ u i j ≤ b`, and `p₀ ∈ (0, 1]`, any
reduced `[DIMP-LP]` policy `xM` (`IsFeasibleRec 1 xM`) satisfies
`1 - (p₀ * b) / ((1 - (1 - p₀) ^ θ) * a) ≤ approxGap u ξ μ x_star xM`. -/
theorem dimp_approxGap_lower_bound [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} (hθ : 1 < θ) (hD : 1 ≤ Fintype.card D) (hγ : (θ : ℝ) ≤ supplyDemandRatio D S)
    {a b : ℝ} (ha : 0 < a) {u : D → S → ℝ} (hu : ∀ i j, a ≤ u i j ∧ u i j ≤ b)
    {p₀ : unitInterval} (hp₀ : 0 < (p₀ : ℝ)) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : D → S → Ω → ℝ} (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {x_star xM : D → S → ℝ} (hx_star : IsOptimalSP θ u ξ μ x_star) (hxM : IsFeasibleRec 1 xM) :
    0 < objE u ξ μ x_star ∧
      1 - ((p₀ : ℝ) * b) / ((1 - (1 - (p₀ : ℝ)) ^ θ) * a) ≤ approxGap u ξ μ x_star xM := by
  have hD_pos : (0 : ℝ) < (Fintype.card D : ℝ) := by exact_mod_cast hD
  have hcap : θ * Fintype.card D ≤ Fintype.card S := by
    rw [supplyDemandRatio_def, le_div_iff₀ hD_pos] at hγ
    exact_mod_cast hγ
  have hq_pos : 0 < 1 - (1 - (p₀ : ℝ)) ^ θ :=
    sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr p₀.2.2) (sub_lt_self 1 hp₀) (by omega))
  have hden_pos : 0 < (1 - (1 - (p₀ : ℝ)) ^ θ) * a := mul_pos hq_pos ha
  have hlb := card_mul_one_sub_pow_le_objE_of_isOptimalSP hcap ha.le (fun i j ↦ (hu i j).1)
    hLaw hIndep hx_star
  have hstar_pos : 0 < objE u ξ μ x_star :=
    (mul_pos (mul_pos hD_pos hq_pos) ha).trans_le (by simpa [mul_assoc] using hlb)
  have hS_pos : 0 < Fintype.card S := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) hD) hcap
  let _ : Nonempty D := Fintype.card_pos_iff.mp hD
  let _ : Nonempty S := Fintype.card_pos_iff.mp hS_pos
  have hb_nn : 0 ≤ b := ha.le.trans ((hu (Classical.arbitrary D) (Classical.arbitrary S)).1.trans
    (hu (Classical.arbitrary D) (Classical.arbitrary S)).2)
  have hxM_ub : objE u ξ μ xM ≤ (Fintype.card D : ℝ) * ((p₀ : ℝ) * b) := by
    simpa using objE_le_of_isFeasibleRec_one (b := fun _ ↦ b)
      (fun i j ↦ ⟨ha.le.trans (hu i j).1, (hu i j).2⟩) (fun _ ↦ hb_nn) hLaw hxM
  have hratio : objE u ξ μ xM / objE u ξ μ x_star ≤
      ((p₀ : ℝ) * b) / ((1 - (1 - (p₀ : ℝ)) ^ θ) * a) := by
    have hlb' : (Fintype.card D : ℝ) * ((1 - (1 - (p₀ : ℝ)) ^ θ) * a) ≤ objE u ξ μ x_star := by
      simpa [mul_assoc] using hlb
    calc
      objE u ξ μ xM / objE u ξ μ x_star
          ≤ ((Fintype.card D : ℝ) * ((p₀ : ℝ) * b)) / objE u ξ μ x_star :=
            div_le_div_of_nonneg_right hxM_ub hstar_pos.le
      _ ≤ ((Fintype.card D : ℝ) * ((p₀ : ℝ) * b)) /
            ((Fintype.card D : ℝ) * ((1 - (1 - (p₀ : ℝ)) ^ θ) * a)) :=
            div_le_div_of_nonneg_left (mul_nonneg hD_pos.le (mul_nonneg p₀.2.1 hb_nn))
              (mul_pos hD_pos hden_pos) hlb'
      _ = ((p₀ : ℝ) * b) / ((1 - (1 - (p₀ : ℝ)) ^ θ) * a) := mul_div_mul_left _ _ hD_pos.ne'
  refine ⟨hstar_pos, ?_⟩
  rw [approxGap_def, sub_div, div_self hstar_pos.ne']
  linarith

/-- **Proposition 2 (Section 3.2.2, `[DIMP-LP]` form)**: for any utility interval `[a, b]`
(`0 < a ≤ b`) and gap tolerance `δ > 0`, there exist `θ > 1`, finite demand/supply sets with
`γ ≥ θ`, homogeneous acceptance probability `p₀ ∈ (0, 1]`, utilities in `[a, b]`, and independent
Bernoulli(`p₀`) acceptances such that every `[SP]` optimal policy has positive objective and every
reduced `[DIMP-LP]` policy has approximation gap strictly greater than `1 - δ`. -/
theorem prop_dapnew {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (θ : ℕ) (D S : Type) (_ : Fintype D) (_ : Fintype S),
      1 < θ ∧ 1 ≤ Fintype.card D ∧ (θ : ℝ) ≤ supplyDemandRatio D S ∧
      ∃ p₀ : unitInterval, 0 < (p₀ : ℝ) ∧
        ∃ u : D → S → ℝ, (∀ i j, a ≤ u i j ∧ u i j ≤ b) ∧
          let Ω := (D × S → ℝ)
          let μ : Measure Ω := Measure.pi (fun _ : D × S ↦ Ber((1 : ℝ), 0, p₀))
          let ξ : D → S → Ω → ℝ := fun i j ω ↦ ω (i, j)
          IsProbabilityMeasure μ ∧
            (∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ) ∧
            iIndepFun (fun (e : D × S) (ω : Ω) ↦ ξ e.1 e.2 ω) μ ∧
            (∃ x_star, IsOptimalSP θ u ξ μ x_star) ∧
            (∃ xM, IsOptimalDIMPReduced θ u (fun _ _ ↦ (p₀ : ℝ)) xM ∧
              IsOptimalDAPFrac 1 u (fun _ _ ↦ (p₀ : ℝ)) xM) ∧
            ∀ x_star xM, IsOptimalSP θ u ξ μ x_star →
              IsOptimalDIMPReduced θ u (fun _ _ ↦ (p₀ : ℝ)) xM →
              0 < objE u ξ μ x_star ∧ 1 - δ < approxGap u ξ μ x_star xM := by
  have hb_pos : 0 < b := ha.trans_le hab
  let p_val : ℝ := min (1 / 2) (a * δ / (4 * b))
  have hp_pos : 0 < p_val := lt_min (by norm_num) (div_pos (mul_pos ha hδ) (by linarith))
  let p₀ : unitInterval := ⟨p_val, hp_pos.le, (min_le_left _ _).trans (by norm_num)⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / p_val)
  let θ : ℕ := max 2 k
  have hθ1 : 1 < θ := lt_of_lt_of_le (by omega) (le_max_left 2 k)
  have hθp : 1 ≤ (θ : ℝ) * (p₀ : ℝ) :=
    ((div_lt_iff₀ hp_pos).mp (hk.trans_le (by exact_mod_cast le_max_right 2 k))).le
  have hexp_bound : (1 - (p₀ : ℝ)) ^ θ ≤ 1 / 2 := by
    have hbase : 1 - (p₀ : ℝ) ≤ Real.exp (-(p₀ : ℝ)) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(p₀ : ℝ))
    have hpow : (1 - (p₀ : ℝ)) ^ θ ≤ (Real.exp (-(p₀ : ℝ))) ^ θ :=
      pow_le_pow_left₀ (sub_nonneg.mpr p₀.2.2) hbase θ
    have hnat : (Real.exp (-(p₀ : ℝ))) ^ θ = Real.exp (-((θ : ℝ) * (p₀ : ℝ))) := by
      rw [← Real.exp_nat_mul]; ring_nf
    have hexp_le : Real.exp (-((θ : ℝ) * (p₀ : ℝ))) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      simpa [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
    have hexp1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) h2e
    exact hpow.trans (hnat.symm ▸ hexp_le.trans hexp1)
  have hq_ge : 1 / 2 ≤ 1 - (1 - (p₀ : ℝ)) ^ θ := by linarith
  have hterm_lt : ((p₀ : ℝ) * b) / ((1 - (1 - (p₀ : ℝ)) ^ θ) * a) < δ := by
    have hpb_le : (p₀ : ℝ) * b ≤ a * δ / 4 := by
      calc
        (p₀ : ℝ) * b ≤ (a * δ / (4 * b)) * b :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hb_pos.le
        _ = a * δ / 4 := by field_simp
    have hden_ge : a / 2 ≤ (1 - (1 - (p₀ : ℝ)) ^ θ) * a := by
      linarith [mul_le_mul_of_nonneg_right hq_ge ha.le]
    calc
      ((p₀ : ℝ) * b) / ((1 - (1 - (p₀ : ℝ)) ^ θ) * a)
          ≤ (a * δ / 4) / (a / 2) := div_le_div₀ (by positivity) hpb_le (by linarith) hden_ge
      _ = δ / 2 := by field_simp; norm_num
      _ < δ := by linarith
  let u : Fin 1 → Fin θ → ℝ := fun _ _ ↦ a
  let Ω := (Fin 1 × Fin θ → ℝ)
  let μ : Measure Ω := Measure.pi (fun _ : Fin 1 × Fin θ ↦ Ber((1 : ℝ), 0, p₀))
  let ξ : Fin 1 → Fin θ → Ω → ℝ := fun i j ω ↦ ω (i, j)
  have hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ :=
    fun i j ↦ hasLaw_eval_pi_bernoulli p₀ i j
  have hγ : (θ : ℝ) ≤ supplyDemandRatio (Fin 1) (Fin θ) := by simp [supplyDemandRatio_def]
  refine ⟨θ, Fin 1, Fin θ, inferInstance, inferInstance, hθ1, by simp, hγ, p₀, hp_pos,
    u, fun _ _ ↦ ⟨le_rfl, hab⟩, inferInstance, hLaw, iIndepFun_eval_pi_bernoulli p₀,
    exists_isOptimalSP θ u ξ μ,
    exists_isOptimalDIMPReduced (by omega : 1 ≤ θ) (fun _ _ ↦ mul_nonneg p₀.2.1 ha.le), ?_⟩
  intro x_star xM hx_star hxM
  have hgap := dimp_approxGap_lower_bound hθ1 (by simp) hγ ha (fun _ _ ↦ ⟨le_rfl, hab⟩) hp_pos
    hLaw (fun i ↦ iIndepFun_row_eval_pi_bernoulli p₀ i) hx_star hxM.1
  exact ⟨hgap.1, by linarith⟩

end PropDapNew

end Papers.arxiv_2510_19122
