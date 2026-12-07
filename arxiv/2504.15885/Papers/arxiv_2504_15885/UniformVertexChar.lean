module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koppány István Encz, Monaldo Mastrolilli,
   Eleonora Vercesi, "Branch-and-Bound Algorithms as Polynomial-time Approximation Schemes",
   arXiv:2504.15885 (v3), https://arxiv.org/abs/2504.15885. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15885.SchedulingPolytope
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Set.Subsingleton

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniform Machine Vertex Characterization

Formalization in Lean with standard axioms of the uniform parallel machine processing time matrix,
the unpruned linear programming relaxation polyhedron, signed bipartite walk flows, and the
forest-and-slack extreme-point characterization for both the parametric pruning polyhedron and the
unpruned polyhedron (`arXiv:2504.15885v3`, Section 4 and Appendix A).

## Main declarations

- **Uniform processing matrix and unpruned LP polyhedron**: `uniformMatrix`, `uniformMatrix_def`,
  `uniformMatrix_apply`, `unprunedLPMS`, `unprunedLPMS_def`, `mem_unprunedLPMS`,
  `partialLPMS_subset_unprunedLPMS`, `le_one_of_mem_unprunedLPMS`, `convex_unprunedLPMS`,
  `isCompact_unprunedLPMS`, and `exists_extremePoint_unprunedLPMS_of_nonempty`.
- **Signed bipartite walk flows**: `stepFlow`, `stepFlow_def`, `walkFlow`,
  `walkFlow_eq_zero_of_notMem_edges`, `walkFlow_eq_zero_of_notMem_support`,
  `walkFlow_eq_zero_of_not_adj`, `sum_walkFlow_job`, `sum_walkFlow_mach`, and
  `walkFlow_mem_of_isTrail`.
- **Uniform vertex characterization and two-slack path pushing**:
  `mem_extremePoints_partialLPMS_iff_uniform`, `mem_extremePoints_unprunedLPMS_iff_uniform`,
  `exists_extremePoint_partialLPMS_of_two_slack_path`, and
  `exists_extremePoint_unprunedLPMS_of_two_slack_path`.

## Source correspondence

- Uniform processing times $p_{j,i} = p_j / s_i$: `uniformMatrix`.
- Unpruned makespan LP relaxation: `unprunedLPMS`.
- Extreme-point characterization (`\label{vertex_char}` in `js_fptas_proof.tex`, proved in
  Appendix A `proofs_appendix.tex`): `mem_extremePoints_partialLPMS_iff_uniform` and
  `mem_extremePoints_unprunedLPMS_iff_uniform`.

## Formalization Notes

None in this module (the longest-fractional-job statement discrepancy is documented and resolved in
`Papers.arxiv_2504_15885.UniformLongestFrac`).
-/

public section

namespace Papers.arxiv_2504_15885

open Finset

/-! ### Uniform Processing Time Matrix and Unpruned LP Polyhedron -/

/-- The uniform parallel machine processing time matrix `P j i = p j / s i` determined by job
processing requirements `p` and machine speeds `s`. -/
noncomputable def uniformMatrix {n m : ℕ} (p : Fin n → ℝ) (s : Fin m → ℝ) :
    Fin n → Fin m → ℝ :=
  fun j i => p j / s i

/-- Definitional unfolding of `uniformMatrix`. -/
theorem uniformMatrix_def {n m : ℕ} (p : Fin n → ℝ) (s : Fin m → ℝ) :
    uniformMatrix p s = fun j i => p j / s i := by rfl

/-- Coordinate evaluation of `uniformMatrix`. -/
@[simp, grind =]
theorem uniformMatrix_apply {n m : ℕ} (p : Fin n → ℝ) (s : Fin m → ℝ) (j : Fin n) (i : Fin m) :
    uniformMatrix p s j i = p j / s i := by rfl

/-- Uniform processing times are entrywise nonnegative when job requirements `p` and machine speeds
`s` are nonnegative. -/
theorem uniformMatrix_nonneg {n m : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 ≤ s i) (j : Fin n) (i : Fin m) :
    0 ≤ uniformMatrix p s j i :=
  div_nonneg (hp j) (hs i)

/-- The unpruned linear programming relaxation polyhedron for parallel machine scheduling with
processing time matrix `P`, machine overheads `t`, and makespan bound `T`, omitting the
parametric pruning zero-fixing constraints. -/
def unprunedLPMS {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) (T : ℝ) :
    Set (Fin n → Fin m → ℝ) :=
  { x | (∀ j i, 0 ≤ x j i) ∧
        (∀ j, ∑ i, x j i = 1) ∧
        (∀ i, t i + ∑ j, P j i * x j i ≤ T) }

/-- Definitional unfolding of `unprunedLPMS`. -/
theorem unprunedLPMS_def {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) (T : ℝ) :
    unprunedLPMS P t T =
      { x | (∀ j i, 0 ≤ x j i) ∧
            (∀ j, ∑ i, x j i = 1) ∧
            (∀ i, t i + ∑ j, P j i * x j i ≤ T) } := by rfl

/-- Membership characterization for `unprunedLPMS`. -/
theorem mem_unprunedLPMS {n m : ℕ} {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ} {T : ℝ}
    {x : Fin n → Fin m → ℝ} :
    x ∈ unprunedLPMS P t T ↔
      (∀ j i, 0 ≤ x j i) ∧
      (∀ j, ∑ i, x j i = 1) ∧
      (∀ i, t i + ∑ j, P j i * x j i ≤ T) := by rfl

/-- Every point of the parametric pruning polyhedron `partialLPMS P t T` belongs to the
unpruned polyhedron `unprunedLPMS P t T`. -/
theorem partialLPMS_subset_unprunedLPMS {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ)
    (T : ℝ) :
    partialLPMS P t T ⊆ unprunedLPMS P t T := by
  intro x hx; rw [mem_partialLPMS] at hx; exact ⟨hx.1, hx.2.2.1, hx.2.2.2⟩

/-- Every entry of a feasible solution in `unprunedLPMS` is at most `1`. -/
theorem le_one_of_mem_unprunedLPMS {n m : ℕ} {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ} {T : ℝ}
    {x : Fin n → Fin m → ℝ} (hx : x ∈ unprunedLPMS P t T) (j : Fin n) (i : Fin m) :
    x j i ≤ 1 := by
  rw [mem_unprunedLPMS] at hx
  exact (Finset.single_le_sum (fun i' _ => hx.1 j i') (Finset.mem_univ i)).trans_eq (hx.2.1 j)

/-- The unpruned polyhedron `unprunedLPMS P t T` is convex over `ℝ`. -/
theorem convex_unprunedLPMS {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) (T : ℝ) :
    Convex ℝ (unprunedLPMS P t T) := by
  intro x hx y hy a b ha hb hab
  rw [mem_unprunedLPMS] at hx hy ⊢
  refine ⟨fun j i => add_nonneg (mul_nonneg ha (hx.1 j i)) (mul_nonneg hb (hy.1 j i)),
    fun j => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2.1 j, hy.2.1 j]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
    rw [Finset.sum_add_distrib]
    have hxa : ∑ j : Fin n, P j i * (a * x j i) = a * ∑ j : Fin n, P j i * x j i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have hyb : ∑ j : Fin n, P j i * (b * y j i) = b * ∑ j : Fin n, P j i * y j i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hxa, hyb]
    have h1 := mul_le_mul_of_nonneg_left (hx.2.2 i) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.2.2 i) hb
    have htab : a * t i + b * t i = t i := by rw [← add_mul, hab, one_mul]
    have hTab : a * T + b * T = T := by rw [← add_mul, hab, one_mul]
    linarith

/-- The unpruned polyhedron `unprunedLPMS P t T` is compact in `Fin n → Fin m → ℝ`. -/
theorem isCompact_unprunedLPMS {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) (T : ℝ) :
    IsCompact (unprunedLPMS P t T) := by
  let box : Set (Fin n → Fin m → ℝ) :=
    Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin m => Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : unprunedLPMS P t T ⊆ box := fun x hx j _ i _ =>
    ⟨(mem_unprunedLPMS.mp hx).1 j i, le_one_of_mem_unprunedLPMS hx j i⟩
  have h1 : IsClosed (⋂ j : Fin n, ⋂ i : Fin m, { x : Fin n → Fin m → ℝ | 0 ≤ x j i }) :=
    isClosed_iInter fun j => isClosed_iInter fun i =>
      isClosed_le continuous_const ((continuous_apply i).comp (continuous_apply j))
  have h3 : IsClosed (⋂ j : Fin n, { x : Fin n → Fin m → ℝ | ∑ i, x j i = 1 }) :=
    isClosed_iInter fun j => isClosed_eq
      (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).comp (continuous_apply j))
      continuous_const
  have h4 : IsClosed (⋂ i : Fin m, { x : Fin n → Fin m → ℝ | t i + ∑ j, P j i * x j i ≤ T }) :=
    isClosed_iInter fun i => isClosed_le
      (continuous_const.add (continuous_finsetSum Finset.univ fun j _ =>
        continuous_const.mul ((continuous_apply i).comp (continuous_apply j))))
      continuous_const
  have heq : unprunedLPMS P t T =
      (⋂ j : Fin n, ⋂ i : Fin m, { x : Fin n → Fin m → ℝ | 0 ≤ x j i }) ∩
      (⋂ j : Fin n, { x : Fin n → Fin m → ℝ | ∑ i, x j i = 1 }) ∩
      (⋂ i : Fin m, { x : Fin n → Fin m → ℝ | t i + ∑ j, P j i * x j i ≤ T }) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, mem_unprunedLPMS,
      and_assoc]
  exact hbox.of_isClosed_subset (heq ▸ (h1.inter h3).inter h4) hsub

/-- Every nonempty `unprunedLPMS` polyhedron possesses at least one extreme point. -/
theorem exists_extremePoint_unprunedLPMS_of_nonempty {n m : ℕ} {P : Fin n → Fin m → ℝ}
    {t : Fin m → ℝ} {T : ℝ} (hne : (unprunedLPMS P t T).Nonempty) :
    (Set.extremePoints ℝ (unprunedLPMS P t T)).Nonempty :=
  (isCompact_unprunedLPMS P t T).extremePoints_nonempty hne

/-! ### Perturbation Characterization of LP Extreme Points -/

private def IsScheduleLP (pruned : Bool) {n m : ℕ} (P : Fin n → Fin m → ℝ)
    (t : Fin m → ℝ) (T : ℝ) (x : Fin n → Fin m → ℝ) : Prop :=
  (∀ j i, 0 ≤ x j i) ∧ (pruned = true → ∀ j i, P j i > T → x j i = 0) ∧
  (∀ j, ∑ i, x j i = 1) ∧ (∀ i, t i + ∑ j, P j i * x j i ≤ T)

private lemma setOf_isScheduleLP_true {n m : ℕ} (P : Fin n → Fin m → ℝ)
    (t : Fin m → ℝ) (T : ℝ) : { x | IsScheduleLP true P t T x } = partialLPMS P t T := by
  ext x; simp [IsScheduleLP, mem_partialLPMS]

private lemma setOf_isScheduleLP_false {n m : ℕ} (P : Fin n → Fin m → ℝ)
    (t : Fin m → ℝ) (T : ℝ) : { x | IsScheduleLP false P t T x } = unprunedLPMS P t T := by
  ext x; simp [IsScheduleLP, mem_unprunedLPMS]

private lemma isScheduleLP_true_iff {n m : ℕ} {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ}
    {T : ℝ} {x : Fin n → Fin m → ℝ} : IsScheduleLP true P t T x ↔ x ∈ partialLPMS P t T := by
  simp [IsScheduleLP, mem_partialLPMS]

private lemma isScheduleLP_false_iff {n m : ℕ} {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ}
    {T : ℝ} {x : Fin n → Fin m → ℝ} : IsScheduleLP false P t T x ↔ x ∈ unprunedLPMS P t T := by
  simp [IsScheduleLP, mem_unprunedLPMS]

private lemma le_one_of_isScheduleLP {pruned : Bool} {n m : ℕ} {P : Fin n → Fin m → ℝ}
    {t : Fin m → ℝ} {T : ℝ} {x : Fin n → Fin m → ℝ}
    (hx : IsScheduleLP pruned P t T x) (j : Fin n) (i : Fin m) : x j i ≤ 1 :=
  (Finset.single_le_sum (fun i' _ => hx.1 j i') (Finset.mem_univ i)).trans_eq (hx.2.2.1 j)

private lemma fracCompletion_le_of_isScheduleLP {pruned : Bool} {n m : ℕ}
    {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ} {T : ℝ} {x : Fin n → Fin m → ℝ}
    (hx : IsScheduleLP pruned P t T x) (i : Fin m) : fracCompletion P t x i ≤ T := by
  rw [fracCompletion_def]; exact hx.2.2.2 i

private lemma add_smul_mem_isScheduleLP {pruned : Bool} {n m : ℕ} {P : Fin n → Fin m → ℝ}
    {t : Fin m → ℝ} {T' : ℝ} {x δ : Fin n → Fin m → ℝ}
    (hx : IsScheduleLP pruned P t T' x)
    (hsupp : ∀ j i, ¬ (0 < x j i ∧ x j i < 1) → δ j i = 0)
    (hrow : ∀ j, ∑ i, δ j i = 0)
    (hcol : ∀ i, fracCompletion P t x i = T' → ∑ j, P j i * δ j i = 0)
    {c : ℝ}
    (hc_entry : ∀ j i, 0 < x j i ∧ x j i < 1 → |c| * |δ j i| ≤ x j i)
    (hc_load : ∀ i, fracCompletion P t x i < T' →
      |c| * |∑ j, P j i * δ j i| ≤ T' - fracCompletion P t x i) :
    IsScheduleLP pruned P t T' (x + c • δ) := by
  refine ⟨fun j i => ?_, fun hp j i hP => ?_, fun j => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hfrac : 0 < x j i ∧ x j i < 1
    · have h1 := neg_le_abs (c * δ j i); rw [abs_mul] at h1; linarith [hc_entry j i hfrac]
    · rw [hsupp j i hfrac, mul_zero, add_zero]; exact hx.1 j i
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hx0 : x j i = 0 := hx.2.1 hp j i hP
    rw [hx0, hsupp j i (by simp [hx0]), mul_zero, add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.2.1 j, hrow j, mul_zero, add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
    rw [Finset.sum_add_distrib]
    have hsum : ∑ j : Fin n, P j i * (c * δ j i) = c * ∑ j : Fin n, P j i * δ j i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, ← add_assoc, ← fracCompletion_def P t x i]
    rcases lt_or_eq_of_le (fracCompletion_le_of_isScheduleLP hx i) with hlt | heq
    · have hle : c * ∑ j : Fin n, P j i * δ j i ≤ |c| * |∑ j : Fin n, P j i * δ j i| := by
        rw [← abs_mul]; exact le_abs_self _
      linarith [hc_load i hlt]
    · rw [hcol i heq, mul_zero, add_zero, heq]

private lemma eq_zero_of_extremePoint_isScheduleLP {pruned : Bool} {n m : ℕ}
    {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ} {T' : ℝ} {x δ : Fin n → Fin m → ℝ}
    (hx : x ∈ Set.extremePoints ℝ { y | IsScheduleLP pruned P t T' y })
    (hsupp : ∀ j i, ¬ (0 < x j i ∧ x j i < 1) → δ j i = 0)
    (hrow : ∀ j, ∑ i, δ j i = 0)
    (hcol : ∀ i, fracCompletion P t x i = T' → ∑ j, P j i * δ j i = 0) :
    δ = 0 := by
  classical
  by_contra hδ
  obtain ⟨p₀, hp₀⟩ : ∃ p : Fin n × Fin m, δ p.1 p.2 ≠ 0 := by
    by_contra! hall; exact hδ (funext fun j => funext fun i => hall (j, i))
  let E := Finset.univ.filter (fun p : Fin n × Fin m => 0 < x p.1 p.2 ∧ x p.1 p.2 < 1)
  have hE : E.Nonempty := ⟨p₀, by
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_not.mp fun hnot => hp₀ (hsupp p₀.1 p₀.2 hnot)⟩
  let m₀ : ℝ := E.inf' hE (fun p => x p.1 p.2)
  have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff hE).mpr fun p hp => (Finset.mem_filter.mp hp).2.1
  let M : ℝ := 1 + ∑ p : Fin n × Fin m, |δ p.1 p.2|
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ p : Fin n × Fin m, |δ p.1 p.2| := Finset.sum_nonneg fun p _ => abs_nonneg _
    linarith
  let machBound : Fin m → ℝ := fun i =>
    if fracCompletion P t x i < T' then
      (T' - fracCompletion P t x i) / (1 + |∑ j, P j i * δ j i|)
    else 1
  let B : Finset ℝ := insert (m₀ / M) (Finset.univ.image machBound)
  have hB : B.Nonempty := Finset.insert_nonempty _ _
  let ε : ℝ := B.inf' hB id
  have hε_pos : 0 < ε := by
    rw [Finset.lt_inf'_iff]; intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact div_pos hm₀_pos hM_pos
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr_img
      dsimp only [machBound]; split_ifs with hlt
      · exact div_pos (sub_pos.mpr hlt) (by linarith [abs_nonneg (∑ j, P j i * δ j i)])
      · exact zero_lt_one
  have hε_le_mM : ε ≤ m₀ / M := Finset.inf'_le id (Finset.mem_insert_self _ _)
  have hε_le_mach : ∀ i : Fin m, ε ≤ machBound i := fun i =>
    Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hbound_entry : ∀ j i, 0 < x j i ∧ x j i < 1 → ε * |δ j i| ≤ x j i := by
    intro j i hfrac
    have hm₀_le : m₀ ≤ x j i :=
      Finset.inf'_le (fun p : Fin n × Fin m => x p.1 p.2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, i), hfrac⟩)
    have hδ_le : |δ j i| ≤ M := by
      have hsingle := Finset.single_le_sum (f := fun p : Fin n × Fin m => |δ p.1 p.2|)
        (fun p _ => abs_nonneg _) (Finset.mem_univ (j, i))
      linarith
    exact (mul_le_mul hε_le_mM hδ_le (abs_nonneg _) (div_pos hm₀_pos hM_pos).le).trans
      ((div_mul_cancel₀ m₀ hM_pos.ne').le.trans hm₀_le)
  have hbound_load : ∀ i, fracCompletion P t x i < T' →
      ε * |∑ j, P j i * δ j i| ≤ T' - fracCompletion P t x i := by
    intro i hlt
    let denom : ℝ := 1 + |∑ j, P j i * δ j i|
    have hdenom_pos : 0 < denom := by linarith [abs_nonneg (∑ j, P j i * δ j i)]
    have hle_mb : ε ≤ (T' - fracCompletion P t x i) / denom := by
      have h1 := hε_le_mach i; simp only [machBound, hlt, ↓reduceIte] at h1; exact h1
    exact (mul_le_mul hle_mb (by linarith) (abs_nonneg _)
      (div_pos (sub_pos.mpr hlt) hdenom_pos).le).trans_eq (div_mul_cancel₀ _ hdenom_pos.ne')
  have hx_mem : IsScheduleLP pruned P t T' x := extremePoints_subset hx
  have hx_pos := add_smul_mem_isScheduleLP hx_mem hsupp hrow hcol
    (fun j i h => by rw [abs_of_pos hε_pos]; exact hbound_entry j i h)
    (fun i h => by rw [abs_of_pos hε_pos]; exact hbound_load i h)
  have hx_neg := add_smul_mem_isScheduleLP hx_mem hsupp hrow hcol
    (fun j i h => by rw [abs_neg, abs_of_pos hε_pos]; exact hbound_entry j i h)
    (fun i h => by rw [abs_neg, abs_of_pos hε_pos]; exact hbound_load i h)
  have hseg : x ∈ openSegment ℝ (x + ε • δ) (x + (-ε) • δ) :=
    ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num,
      by ext j i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  have heq : x + ε • δ = x := ((mem_extremePoints.mp hx).2 _ hx_pos _ hx_neg hseg).1
  exact hδ ((smul_eq_zero.mp (add_eq_left.mp heq)).resolve_left hε_pos.ne')

private lemma exists_ne_zero_perturbation_of_not_extremePoint {pruned : Bool} {n m : ℕ}
    {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ} {T' : ℝ} {x : Fin n → Fin m → ℝ}
    (hx : IsScheduleLP pruned P t T' x)
    (hnot : x ∉ Set.extremePoints ℝ { y | IsScheduleLP pruned P t T' y }) :
    ∃ δ : Fin n → Fin m → ℝ, δ ≠ 0 ∧
      (∀ j i, ¬ (0 < x j i ∧ x j i < 1) → δ j i = 0) ∧
      (∀ j, ∑ i, δ j i = 0) ∧
      (∀ i, fracCompletion P t x i = T' → ∑ j, P j i * δ j i = 0) := by
  have hx_set : x ∈ { y | IsScheduleLP pruned P t T' y } := hx
  rw [mem_extremePoints] at hnot; push Not at hnot
  obtain ⟨x₁, hx₁, x₂, hx₂, hseg, hne⟩ := hnot hx_set
  wlog hx1_ne : x₁ ≠ x generalizing x₁ x₂
  · rw [not_ne_iff] at hx1_ne
    exact this x₂ hx₂ x₁ hx₁ (openSegment_symm ℝ x₁ x₂ ▸ hseg)
      (fun h => absurd h (hne hx1_ne)) (hne hx1_ne)
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  have hx₁_mem : IsScheduleLP pruned P t T' x₁ := hx₁
  have hx₂_mem : IsScheduleLP pruned P t T' x₂ := hx₂
  refine ⟨x₁ - x, sub_ne_zero.mpr hx1_ne, fun j i hnot_frac => ?_, fun j => ?_, fun i hi => ?_⟩
  · have hcomb_ji : a * x₁ j i + b * x₂ j i = x j i := congr_fun (congr_fun hcomb j) i
    simp only [Pi.sub_apply, sub_eq_zero]
    rw [not_and_or, not_lt, not_lt] at hnot_frac
    rcases hnot_frac with hle0 | hge1
    · have hx0 : x j i = 0 := le_antisymm hle0 (hx.1 j i)
      have ha_nn := mul_nonneg ha.le (hx₁_mem.1 j i)
      have hb_nn := mul_nonneg hb.le (hx₂_mem.1 j i)
      rw [hx0]
      exact (mul_eq_zero.mp (by linarith : a * x₁ j i = 0)).resolve_left ha.ne'
    · have hx1 : x j i = 1 := le_antisymm (le_one_of_isScheduleLP hx j i) hge1
      have ha_nn := mul_nonneg ha.le (sub_nonneg.mpr (le_one_of_isScheduleLP hx₁_mem j i))
      have hb_nn := mul_nonneg hb.le (sub_nonneg.mpr (le_one_of_isScheduleLP hx₂_mem j i))
      have hsum1 : a * (1 - x₁ j i) + b * (1 - x₂ j i) = 0 := by
        calc a * (1 - x₁ j i) + b * (1 - x₂ j i)
            = (a + b) - (a * x₁ j i + b * x₂ j i) := by ring
          _ = 0 := by rw [hab, hcomb_ji, hx1, sub_self]
      linarith [(mul_eq_zero.mp (by linarith : a * (1 - x₁ j i) = 0)).resolve_left ha.ne']
  · simp only [Pi.sub_apply]
    rw [Finset.sum_sub_distrib, hx₁_mem.2.2.1 j, hx.2.2.1 j, sub_self]
  · have hfc_comb :
        a * fracCompletion P t x₁ i + b * fracCompletion P t x₂ i = fracCompletion P t x i := by
      simp only [fracCompletion_def]
      have hsum_comb : ∑ j : Fin n, P j i * x j i =
          a * (∑ j : Fin n, P j i * x₁ j i) + b * (∑ j : Fin n, P j i * x₂ j i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hji : a * x₁ j i + b * x₂ j i = x j i := congr_fun (congr_fun hcomb j) i
        rw [← hji]; ring
      rw [hsum_comb]
      calc a * (t i + ∑ j : Fin n, P j i * x₁ j i) + b * (t i + ∑ j : Fin n, P j i * x₂ j i)
          = (a + b) * t i +
            (a * (∑ j : Fin n, P j i * x₁ j i) + b * (∑ j : Fin n, P j i * x₂ j i)) := by ring
        _ = t i + (a * (∑ j : Fin n, P j i * x₁ j i) + b * (∑ j : Fin n, P j i * x₂ j i)) := by
            rw [hab, one_mul]
    have ha_nn := mul_nonneg ha.le (sub_nonneg.mpr (fracCompletion_le_of_isScheduleLP hx₁_mem i))
    have hb_nn := mul_nonneg hb.le (sub_nonneg.mpr (fracCompletion_le_of_isScheduleLP hx₂_mem i))
    have hsum0 : a * (T' - fracCompletion P t x₁ i) + b * (T' - fracCompletion P t x₂ i) = 0 := by
      calc a * (T' - fracCompletion P t x₁ i) + b * (T' - fracCompletion P t x₂ i)
          = (a + b) * T' - (a * fracCompletion P t x₁ i + b * fracCompletion P t x₂ i) := by ring
        _ = 0 := by rw [hab, one_mul, hfc_comb, hi, sub_self]
    have hfc1_eq : fracCompletion P t x₁ i = T' := by
      linarith [(mul_eq_zero.mp (by linarith : a * (T' - fracCompletion P t x₁ i) = 0)).resolve_left
        ha.ne']
    have hdiff : ∑ j : Fin n, P j i * (x₁ j i - x j i) =
        fracCompletion P t x₁ i - fracCompletion P t x i := by
      simp only [fracCompletion_def, mul_sub, Finset.sum_sub_distrib]; ring
    simp only [Pi.sub_apply]; rw [hdiff, hfc1_eq, hi, sub_self]

private lemma extremePoints_isScheduleLP_iff_no_perturbation {pruned : Bool} {n m : ℕ}
    {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ} {T' : ℝ} {x : Fin n → Fin m → ℝ}
    (hx : IsScheduleLP pruned P t T' x) :
    x ∈ Set.extremePoints ℝ { y | IsScheduleLP pruned P t T' y } ↔
      ¬ ∃ δ : Fin n → Fin m → ℝ, δ ≠ 0 ∧
        (∀ j i, ¬ (0 < x j i ∧ x j i < 1) → δ j i = 0) ∧
        (∀ j, ∑ i, δ j i = 0) ∧
        (∀ i, fracCompletion P t x i = T' → ∑ j, P j i * δ j i = 0) :=
  ⟨fun hxt ⟨_, hδ, hsupp, hrow, hcol⟩ =>
      hδ (eq_zero_of_extremePoint_isScheduleLP hxt hsupp hrow hcol),
    fun hno => by_contra fun hnot => hno (exists_ne_zero_perturbation_of_not_extremePoint hx hnot)⟩

/-! ### Signed Walk Flows on Bipartite Fractional Support Graphs -/

/-- The signed incidence contribution of a directed step `u → v` in `Fin n ⊕ Fin m` at coordinate
`(j, i)`: `+1` on `Sum.inl j → Sum.inr i`, `-1` on `Sum.inr i → Sum.inl j`, and `0` otherwise. -/
def stepFlow {n m : ℕ} (u v : Fin n ⊕ Fin m) (j : Fin n) (i : Fin m) : ℝ :=
  (if u = Sum.inl j ∧ v = Sum.inr i then 1 else 0) -
  (if u = Sum.inr i ∧ v = Sum.inl j then 1 else 0)

/-- Definitional unfolding of `stepFlow`. -/
theorem stepFlow_def {n m : ℕ} (u v : Fin n ⊕ Fin m) (j : Fin n) (i : Fin m) :
    stepFlow u v j i =
      (if u = Sum.inl j ∧ v = Sum.inr i then 1 else 0) -
      (if u = Sum.inr i ∧ v = Sum.inl j then 1 else 0) := by rfl

@[simp]
theorem stepFlow_inl_inr {n m : ℕ} (j' j : Fin n) (i' i : Fin m) :
    stepFlow (Sum.inl j') (Sum.inr i') j i = if j' = j ∧ i' = i then 1 else 0 := by
  simp [stepFlow]

@[simp]
theorem stepFlow_inr_inl {n m : ℕ} (i' : Fin m) (j' j : Fin n) (i : Fin m) :
    stepFlow (Sum.inr i') (Sum.inl j') j i = -(if i' = i ∧ j' = j then 1 else 0) := by
  simp [stepFlow]

@[simp]
theorem stepFlow_inl_inl {n m : ℕ} (j₁ j₂ j : Fin n) (i : Fin m) :
    stepFlow (Sum.inl j₁) (Sum.inl j₂) j i = 0 := by
  simp [stepFlow]

@[simp]
theorem stepFlow_inr_inr {n m : ℕ} (i₁ i₂ : Fin m) (j : Fin n) (i : Fin m) :
    stepFlow (Sum.inr i₁) (Sum.inr i₂) j i = 0 := by
  simp [stepFlow]

/-- The signed edge-incidence flow induced by a walk `w` on `Fin n ⊕ Fin m`, summing `stepFlow`
along all traversed steps. -/
def walkFlow {n m : ℕ} {G : SimpleGraph (Fin n ⊕ Fin m)} :
    ∀ {u v : Fin n ⊕ Fin m}, G.Walk u v → Fin n → Fin m → ℝ
  | _, _, .nil, _, _ => 0
  | u, _, @SimpleGraph.Walk.cons _ _ _ w _ _ p, j, i => stepFlow u w j i + walkFlow p j i

@[simp]
theorem walkFlow_nil {n m : ℕ} {G : SimpleGraph (Fin n ⊕ Fin m)}
    (u : Fin n ⊕ Fin m) (j : Fin n) (i : Fin m) :
    walkFlow (SimpleGraph.Walk.nil : G.Walk u u) j i = 0 := by rfl

@[simp]
theorem walkFlow_cons {n m : ℕ} {G : SimpleGraph (Fin n ⊕ Fin m)}
    {u w v : Fin n ⊕ Fin m} (h : G.Adj u w) (p : G.Walk w v) (j : Fin n) (i : Fin m) :
    walkFlow (SimpleGraph.Walk.cons h p) j i = stepFlow u w j i + walkFlow p j i := by rfl

/-- `walkFlow` vanishes on any pair `(j, i)` whose undirected edge is not traversed by `w`. -/
theorem walkFlow_eq_zero_of_notMem_edges {n m : ℕ} {G : SimpleGraph (Fin n ⊕ Fin m)} :
    ∀ {u v : Fin n ⊕ Fin m} (w : G.Walk u v) {j : Fin n} {i : Fin m},
      s(Sum.inl j, Sum.inr i) ∉ w.edges → walkFlow w j i = 0
  | _, _, .nil, _, _, _ => rfl
  | u, _, @SimpleGraph.Walk.cons _ _ _ b _ _ p, j, i, hnot => by
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
    have hstep : stepFlow u b j i = 0 := by
      dsimp only [stepFlow]; split_ifs <;> simp_all [Sym2.eq_swap]
    rw [walkFlow_cons, hstep, zero_add, walkFlow_eq_zero_of_notMem_edges p hnot.2]

/-- `walkFlow` vanishes on every coordinate of a job `j` not visited by `w`. -/
theorem walkFlow_eq_zero_of_notMem_support {n m : ℕ} {G : SimpleGraph (Fin n ⊕ Fin m)} :
    ∀ {u v : Fin n ⊕ Fin m} (w : G.Walk u v) {j : Fin n} (i : Fin m),
      Sum.inl j ∉ w.support → walkFlow w j i = 0
  | _, _, .nil, _, _, _ => rfl
  | u, _, @SimpleGraph.Walk.cons _ _ _ b _ _ p, j, i, hnot => by
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hnot
    have hstep : stepFlow u b j i = 0 := by
      have h1 : ¬ (u = Sum.inl j ∧ b = Sum.inr i) := fun h => hnot.1 h.1.symm
      have h2 : ¬ (u = Sum.inr i ∧ b = Sum.inl j) := fun h => hnot.2 (h.2 ▸ p.start_mem_support)
      simp [stepFlow, h1, h2]
    rw [walkFlow_cons, hstep, zero_add, walkFlow_eq_zero_of_notMem_support p i hnot.2]

/-- `walkFlow` vanishes on non-edges of `G`. -/
theorem walkFlow_eq_zero_of_not_adj {n m : ℕ} {G : SimpleGraph (Fin n ⊕ Fin m)}
    {u v : Fin n ⊕ Fin m} (w : G.Walk u v) {j : Fin n} {i : Fin m}
    (hadj : ¬ G.Adj (Sum.inl j) (Sum.inr i)) : walkFlow w j i = 0 :=
  walkFlow_eq_zero_of_notMem_edges w fun hmem => hadj (w.adj_of_mem_edges hmem)

private lemma sum_stepFlow_job {n m : ℕ} {G : SimpleGraph (Fin n ⊕ Fin m)}
    (hll : ∀ j₁ j₂, ¬ G.Adj (Sum.inl j₁) (Sum.inl j₂))
    {u v : Fin n ⊕ Fin m} (hadj : G.Adj u v) (j : Fin n) :
    ∑ i : Fin m, stepFlow u v j i =
      (if u = Sum.inl j then 1 else 0) - (if v = Sum.inl j then 1 else 0) := by
  rcases u with j' | i' <;> rcases v with j'' | i''
  · exact False.elim (hll j' j'' hadj)
  · by_cases hj : j' = j <;> simp [hj]
  · by_cases hj : j'' = j
    · rw [hj]; simp
    · simp [hj]
  · simp

private lemma sum_stepFlow_mach {n m : ℕ} {G : SimpleGraph (Fin n ⊕ Fin m)}
    (hrr : ∀ i₁ i₂, ¬ G.Adj (Sum.inr i₁) (Sum.inr i₂))
    {u v : Fin n ⊕ Fin m} (hadj : G.Adj u v) (i : Fin m) :
    ∑ j : Fin n, stepFlow u v j i =
      (if v = Sum.inr i then 1 else 0) - (if u = Sum.inr i then 1 else 0) := by
  rcases u with j' | i' <;> rcases v with j'' | i''
  · simp
  · by_cases hi : i'' = i <;> simp [hi]
  · by_cases hi : i' = i
    · rw [hi]; simp
    · simp [hi]
  · exact False.elim (hrr i' i'' hadj)

/-- Telescoping row-sum identity for `walkFlow` at job `j` on a graph with no job–job edges. -/
theorem sum_walkFlow_job {n m : ℕ} {G : SimpleGraph (Fin n ⊕ Fin m)}
    (hll : ∀ j₁ j₂, ¬ G.Adj (Sum.inl j₁) (Sum.inl j₂)) :
    ∀ {u v : Fin n ⊕ Fin m} (w : G.Walk u v) (j : Fin n),
      ∑ i : Fin m, walkFlow w j i =
        (if u = Sum.inl j then 1 else 0) - (if v = Sum.inl j then 1 else 0)
  | _, _, .nil, _ => by simp
  | u, _, @SimpleGraph.Walk.cons _ _ _ b _ hadj p, j => by
    simp only [walkFlow_cons]
    rw [Finset.sum_add_distrib, sum_stepFlow_job hll hadj j, sum_walkFlow_job hll p j]; ring

/-- Telescoping column-sum identity for `walkFlow` at machine `i` on a graph with no
machine–machine edges. -/
theorem sum_walkFlow_mach {n m : ℕ} {G : SimpleGraph (Fin n ⊕ Fin m)}
    (hrr : ∀ i₁ i₂, ¬ G.Adj (Sum.inr i₁) (Sum.inr i₂)) :
    ∀ {u v : Fin n ⊕ Fin m} (w : G.Walk u v) (i : Fin m),
      ∑ j : Fin n, walkFlow w j i =
        (if v = Sum.inr i then 1 else 0) - (if u = Sum.inr i then 1 else 0)
  | _, _, .nil, _ => by simp
  | u, _, @SimpleGraph.Walk.cons _ _ _ b _ hadj p, i => by
    simp only [walkFlow_cons]
    rw [Finset.sum_add_distrib, sum_stepFlow_mach hrr hadj i, sum_walkFlow_mach hrr p i]; ring

private lemma walkFlow_ne_zero_of_isCycle {n m : ℕ} {G : SimpleGraph (Fin n ⊕ Fin m)}
    (hll : ∀ j₁ j₂, ¬ G.Adj (Sum.inl j₁) (Sum.inl j₂))
    (hrr : ∀ i₁ i₂, ¬ G.Adj (Sum.inr i₁) (Sum.inr i₂))
    {u : Fin n ⊕ Fin m} (c : G.Walk u u) (hc : c.IsCycle) : walkFlow c ≠ 0 := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ b _ hadj p =>
    have hnot := (SimpleGraph.Walk.isTrail_cons hadj p).mp hc.isCircuit.isTrail |>.2
    rcases u with j₀ | i₀ <;> rcases b with j₁ | i₁
    · exact False.elim (hll j₀ j₁ hadj)
    · have hp0 := walkFlow_eq_zero_of_notMem_edges p hnot
      intro hzero; have hval := congr_fun (congr_fun hzero j₀) i₁
      rw [walkFlow_cons, hp0] at hval; simp at hval
    · have hp0 := walkFlow_eq_zero_of_notMem_edges p (by rwa [Sym2.eq_swap])
      intro hzero; have hval := congr_fun (congr_fun hzero j₁) i₀
      rw [walkFlow_cons, hp0] at hval; simp at hval
    · exact False.elim (hrr i₀ i₁ hadj)

/-- Every coordinate of `walkFlow w` along a trail `w` lies in `{-1, 0, 1}`. -/
theorem walkFlow_mem_of_isTrail {n m : ℕ} {G : SimpleGraph (Fin n ⊕ Fin m)} :
    ∀ {u v : Fin n ⊕ Fin m} (w : G.Walk u v), w.IsTrail →
      ∀ j i, walkFlow w j i = -1 ∨ walkFlow w j i = 0 ∨ walkFlow w j i = 1
  | _, _, .nil, _, _, _ => Or.inr (Or.inl rfl)
  | u, _, @SimpleGraph.Walk.cons _ _ _ b _ hadj p, htrail, j, i => by
    rw [SimpleGraph.Walk.isTrail_cons] at htrail
    by_cases heq : s(u, b) = s(Sum.inl j, Sum.inr i)
    · rw [walkFlow_cons, walkFlow_eq_zero_of_notMem_edges p (heq ▸ htrail.2), add_zero]
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · right; right; simp
      · left; simp
    · have hstep : stepFlow u b j i = 0 := by
        dsimp only [stepFlow]; split_ifs <;> simp_all [Sym2.eq_swap]
      rw [walkFlow_cons, hstep, zero_add]; exact walkFlow_mem_of_isTrail p htrail.1 j i

/-! ### Uniform Machine Vertex Characterization -/

private lemma exists_flow_of_not_acyclic_or_two_slack {n m : ℕ}
    (p : Fin n → ℝ) (s : Fin m → ℝ) (t : Fin m → ℝ) (T' : ℝ) (x : Fin n → Fin m → ℝ)
    (hnot : ¬ ((fracGraph x).IsAcyclic ∧
      ∀ c : (fracGraph x).ConnectedComponent,
        Set.Subsingleton
          { i : Fin m | Sum.inr i ∈ c.supp ∧ fracCompletion (uniformMatrix p s) t x i < T' })) :
    ∃ η : Fin n → Fin m → ℝ, η ≠ 0 ∧
      (∀ j i, ¬ (0 < x j i ∧ x j i < 1) → η j i = 0) ∧
      (∀ j, ∑ i, η j i = 0) ∧
      (∀ i, fracCompletion (uniformMatrix p s) t x i = T' → ∑ j, η j i = 0) := by
  rw [not_and_or] at hnot
  rcases hnot with hcyc | htwo
  · obtain ⟨u, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hcyc
    refine ⟨walkFlow c, walkFlow_ne_zero_of_isCycle (not_fracGraph_adj_inl_inl x)
      (not_fracGraph_adj_inr_inr x) c hc, fun j i hnot_frac => ?_, fun j => ?_, fun i _ => ?_⟩
    · exact walkFlow_eq_zero_of_not_adj c ((fracGraph_adj_inl_inr x j i).not.mp hnot_frac)
    · rw [sum_walkFlow_job (not_fracGraph_adj_inl_inl x) c j, sub_self]
    · rw [sum_walkFlow_mach (not_fracGraph_adj_inr_inr x) c i, sub_self]
  · push Not at htwo
    obtain ⟨c, i₁, hi₁, i₂, hi₂, hne⟩ := htwo
    obtain ⟨q, _⟩ := (SimpleGraph.ConnectedComponent.exact (hi₁.1.trans hi₂.1.symm)).exists_isPath
    refine ⟨walkFlow q, ?_, fun j i hnot_frac => ?_, fun j => ?_, fun i hi_eq => ?_⟩
    · intro hzero
      have hsum := sum_walkFlow_mach (not_fracGraph_adj_inr_inr x) q i₂
      rw [Finset.sum_eq_zero fun j _ => congr_fun (congr_fun hzero j) i₂] at hsum
      simp [hne] at hsum
    · exact walkFlow_eq_zero_of_not_adj q ((fracGraph_adj_inl_inr x j i).not.mp hnot_frac)
    · rw [sum_walkFlow_job (not_fracGraph_adj_inl_inl x) q j]; simp
    · rw [sum_walkFlow_mach (not_fracGraph_adj_inr_inr x) q i]
      have hne1 : i₁ ≠ i := fun h => by subst h; exact lt_irrefl T' (hi_eq ▸ hi₁.2)
      have hne2 : i₂ ≠ i := fun h => by subst h; exact lt_irrefl T' (hi_eq ▸ hi₂.2)
      simp [hne1, hne2]

private lemma flow_eq_zero_of_acyclic_and_subsingleton {n m : ℕ}
    (p : Fin n → ℝ) (s : Fin m → ℝ) (t : Fin m → ℝ) (T' : ℝ) (x : Fin n → Fin m → ℝ)
    (hle_T : ∀ i, fracCompletion (uniformMatrix p s) t x i ≤ T')
    (hacyc : (fracGraph x).IsAcyclic)
    (hsub : ∀ c : (fracGraph x).ConnectedComponent,
      Set.Subsingleton
        { i : Fin m | Sum.inr i ∈ c.supp ∧ fracCompletion (uniformMatrix p s) t x i < T' })
    {η : Fin n → Fin m → ℝ}
    (hsupp : ∀ j i, ¬ (0 < x j i ∧ x j i < 1) → η j i = 0)
    (hjob : ∀ j, ∑ i, η j i = 0)
    (hmach : ∀ i, fracCompletion (uniformMatrix p s) t x i = T' → ∑ j, η j i = 0) :
    η = 0 := by
  classical
  by_contra hη
  obtain ⟨⟨j₀, i₀⟩, hη₀⟩ : ∃ q : Fin n × Fin m, η q.1 q.2 ≠ 0 := by
    by_contra! hall; exact hη (funext fun j => funext fun i => hall (j, i))
  let H : SimpleGraph (Fin n ⊕ Fin m) :=
    { Adj := fun u v => match u, v with
        | Sum.inl j, Sum.inr i => η j i ≠ 0
        | Sum.inr i, Sum.inl j => η j i ≠ 0
        | _, _ => False
      symm := ⟨fun u v h => by rcases u with j | i <;> rcases v with j' | i' <;> simp_all⟩
      loopless := ⟨fun u h => by rcases u with j | i <;> simp_all⟩ }
  have hHG : H ≤ fracGraph x := by
    rintro (j | i) (j' | i') huv
    · exact False.elim huv
    · rw [fracGraph_adj_inl_inr]; exact not_not.mp fun hnot => huv (hsupp j i' hnot)
    · rw [fracGraph_adj_inr_inl]; exact not_not.mp fun hnot => huv (hsupp j' i hnot)
    · exact False.elim huv
  let cH : H.ConnectedComponent := H.connectedComponentMk (Sum.inl j₀)
  have hTree : cH.toSimpleGraph.IsTree := (hacyc.anti hHG).isTree_connectedComponent cH
  have hnontriv : Nontrivial cH :=
    ⟨⟨⟨Sum.inl j₀, rfl⟩, ⟨Sum.inr i₀, cH.mem_supp_of_adj_mem_supp rfl (by simpa [H] using hη₀)⟩,
      fun h => by injection h with h'; cases h'⟩⟩
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, huv_ne, hdeg_u, hdeg_v⟩ := hTree.exists_ne_and_degree_eq_one
  have H_deg_one_of_cH : ∀ z (hz : z ∈ cH), cH.toSimpleGraph.degree ⟨z, hz⟩ = 1 →
      ∃! w : Fin n ⊕ Fin m, H.Adj z w := by
    intro z hz hdeg
    obtain ⟨⟨w₀, _⟩, hadj₀, huniq₀⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp hdeg
    exact ⟨w₀, hadj₀, fun w hadj =>
      congrArg Subtype.val (huniq₀ ⟨w, cH.mem_supp_of_adj_mem_supp hz hadj⟩ hadj)⟩
  have mach_slack_of_deg_one : ∀ z (hz : z ∈ cH), cH.toSimpleGraph.degree ⟨z, hz⟩ = 1 →
      ∃ i : Fin m, z = Sum.inr i ∧ fracCompletion (uniformMatrix p s) t x i < T' := by
    intro z hz hdeg
    rcases z with j | i
    · exfalso
      obtain ⟨w, hadj, huniq⟩ := H_deg_one_of_cH (Sum.inl j) hz hdeg
      rcases w with j' | i'
      · exact hadj
      · have hsum : ∑ i : Fin m, η j i = η j i' := Finset.sum_eq_single i'
          (fun i _ hne => by_contra fun hnz => hne (Sum.inr.inj (huniq (Sum.inr i) hnz)))
          (fun h => absurd (Finset.mem_univ _) h)
        exact hadj (hsum ▸ hjob j)
    · refine ⟨i, rfl, ?_⟩
      obtain ⟨w, hadj, huniq⟩ := H_deg_one_of_cH (Sum.inr i) hz hdeg
      rcases w with j' | i'
      · have hsum : ∑ j : Fin n, η j i = η j' i := Finset.sum_eq_single j'
          (fun j _ hne => by_contra fun hnz => hne (Sum.inl.inj (huniq (Sum.inl j) hnz)))
          (fun h => absurd (Finset.mem_univ _) h)
        exact lt_of_le_of_ne (hle_T i) fun heq => hadj (hsum ▸ hmach i heq)
      · exact False.elim hadj
  obtain ⟨i₁, rfl, hi₁_slack⟩ := mach_slack_of_deg_one u hu hdeg_u
  obtain ⟨i₂, rfl, hi₂_slack⟩ := mach_slack_of_deg_one v hv hdeg_v
  have hi_ne : i₁ ≠ i₂ := fun h => huv_ne (Subtype.ext (by simp [h]))
  have hreach_G : (fracGraph x).Reachable (Sum.inr i₁) (Sum.inr i₂) :=
    (SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)).mono hHG
  exact hi_ne (hsub ((fracGraph x).connectedComponentMk (Sum.inr i₁))
    ⟨rfl, hi₁_slack⟩ ⟨(SimpleGraph.ConnectedComponent.sound hreach_G).symm, hi₂_slack⟩)

private lemma mem_extremePoints_isScheduleLP_iff_uniform {pruned : Bool} {n m : ℕ}
    {p : Fin n → ℝ} (hp : ∀ j, 0 < p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    {t : Fin m → ℝ} {T' : ℝ} {x : Fin n → Fin m → ℝ}
    (hx : IsScheduleLP pruned (uniformMatrix p s) t T' x) :
    x ∈ Set.extremePoints ℝ { y | IsScheduleLP pruned (uniformMatrix p s) t T' y } ↔
      (fracGraph x).IsAcyclic ∧
      ∀ c : (fracGraph x).ConnectedComponent,
        Set.Subsingleton
          { i : Fin m | Sum.inr i ∈ c.supp ∧ fracCompletion (uniformMatrix p s) t x i < T' } := by
  rw [extremePoints_isScheduleLP_iff_no_perturbation hx]
  constructor
  · intro hno; by_contra hnot
    obtain ⟨η, hη_ne, hsupp, hjob, hmach⟩ :=
      exists_flow_of_not_acyclic_or_two_slack p s t T' x hnot
    let δ : Fin n → Fin m → ℝ := fun j i => η j i / p j
    refine hno ⟨δ, ?_, fun j i hnot_frac => ?_, fun j => ?_, fun i hi => ?_⟩
    · intro hδ0; apply hη_ne; ext j i
      exact (div_eq_zero_iff.mp (congr_fun (congr_fun hδ0 j) i)).resolve_right (hp j).ne'
    · dsimp only [δ]; rw [hsupp j i hnot_frac, zero_div]
    · dsimp only [δ]; simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hjob j, zero_mul]
    · have heq : ∑ j : Fin n, uniformMatrix p s j i * δ j i = (∑ j : Fin n, η j i) / s i := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [δ]; rw [uniformMatrix_apply]; field_simp [(hp j).ne']
      rw [heq, hmach i hi, zero_div]
  · rintro ⟨hacyc, hsub⟩ ⟨δ, hδ_ne, hsupp, hrow, hcol⟩
    let η : Fin n → Fin m → ℝ := fun j i => p j * δ j i
    have hη0 : η = 0 := by
      refine flow_eq_zero_of_acyclic_and_subsingleton p s t T' x
        (fracCompletion_le_of_isScheduleLP hx) hacyc hsub
        (fun j i hnot_frac => ?_) (fun j => ?_) (fun i hi => ?_)
      · dsimp only [η]; rw [hsupp j i hnot_frac, mul_zero]
      · dsimp only [η]; rw [← Finset.mul_sum, hrow j, mul_zero]
      · have heq : ∑ j : Fin n, η j i = s i * ∑ j : Fin n, uniformMatrix p s j i * δ j i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [η]; rw [uniformMatrix_apply]; field_simp [(hs i).ne']
        rw [heq, hcol i hi, mul_zero]
    apply hδ_ne; ext j i
    exact (mul_eq_zero.mp (congr_fun (congr_fun hη0 j) i)).resolve_left (hp j).ne'

/-- Characterization of the extreme points of `partialLPMS (uniformMatrix p s) t T'` on uniform
parallel machines: for positive job processing requirements `p` and positive machine speeds `s`,
a feasible point `x` is an extreme point if and only if its fractional support graph `fracGraph x`
is acyclic and every connected component of `fracGraph x` contains at most one machine whose
fractional completion time is strictly less than `T'`. -/
theorem mem_extremePoints_partialLPMS_iff_uniform {n m : ℕ}
    {p : Fin n → ℝ} (hp : ∀ j, 0 < p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    {t : Fin m → ℝ} {T' : ℝ}
    {x : Fin n → Fin m → ℝ} (hx : x ∈ partialLPMS (uniformMatrix p s) t T') :
    x ∈ Set.extremePoints ℝ (partialLPMS (uniformMatrix p s) t T') ↔
      (fracGraph x).IsAcyclic ∧
      ∀ c : (fracGraph x).ConnectedComponent,
        Set.Subsingleton
          { i : Fin m | Sum.inr i ∈ c.supp ∧ fracCompletion (uniformMatrix p s) t x i < T' } := by
  rw [← setOf_isScheduleLP_true]
  exact mem_extremePoints_isScheduleLP_iff_uniform hp hs (isScheduleLP_true_iff.mpr hx)

/-- Characterization of the extreme points of the unpruned uniform LP polyhedron
`unprunedLPMS (uniformMatrix p s) t T'`: for positive job processing requirements `p` and positive
machine speeds `s`, a feasible point `x` is an extreme point if and only if `fracGraph x` is
acyclic and every connected component of `fracGraph x` contains at most one machine whose
fractional completion time is strictly less than `T'`. -/
theorem mem_extremePoints_unprunedLPMS_iff_uniform {n m : ℕ}
    {p : Fin n → ℝ} (hp : ∀ j, 0 < p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    {t : Fin m → ℝ} {T' : ℝ}
    {x : Fin n → Fin m → ℝ} (hx : x ∈ unprunedLPMS (uniformMatrix p s) t T') :
    x ∈ Set.extremePoints ℝ (unprunedLPMS (uniformMatrix p s) t T') ↔
      (fracGraph x).IsAcyclic ∧
      ∀ c : (fracGraph x).ConnectedComponent,
        Set.Subsingleton
          { i : Fin m | Sum.inr i ∈ c.supp ∧ fracCompletion (uniformMatrix p s) t x i < T' } := by
  rw [← setOf_isScheduleLP_false]
  exact mem_extremePoints_isScheduleLP_iff_uniform hp hs (isScheduleLP_false_iff.mpr hx)

/-! ### Path Pushing Along a Unique Slack-Machine Path -/

private lemma mem_extremePoints_uniform_iff_reachable {pruned : Bool} {n m : ℕ}
    {p : Fin n → ℝ} (hp : ∀ j, 0 < p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    {t : Fin m → ℝ} {T' : ℝ} {x : Fin n → Fin m → ℝ}
    (hx : IsScheduleLP pruned (uniformMatrix p s) t T' x) :
    x ∈ Set.extremePoints ℝ { y | IsScheduleLP pruned (uniformMatrix p s) t T' y } ↔
      (fracGraph x).IsAcyclic ∧
      ∀ i₁ i₂ : Fin m,
        fracCompletion (uniformMatrix p s) t x i₁ < T' →
        fracCompletion (uniformMatrix p s) t x i₂ < T' →
        (fracGraph x).Reachable (Sum.inr i₁) (Sum.inr i₂) → i₁ = i₂ := by
  rw [mem_extremePoints_isScheduleLP_iff_uniform hp hs hx]
  refine and_congr_right fun _ => ⟨fun hsub i₁ i₂ h1 h2 hreach => ?_, fun hreach c => ?_⟩
  · exact hsub ((fracGraph x).connectedComponentMk (Sum.inr i₁))
      ⟨rfl, h1⟩ ⟨(SimpleGraph.ConnectedComponent.sound hreach).symm, h2⟩
  · intro i₁ hi₁ i₂ hi₂
    exact hreach i₁ i₂ hi₁.2 hi₂.2 (SimpleGraph.ConnectedComponent.exact (hi₁.1.trans hi₂.1.symm))

private lemma not_reachable_deleteEdges_of_path {V : Type*} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {u v : V} (q : G.Walk u v) (hq : q.IsPath)
    {a b : V} (he : s(a, b) ∈ q.edges) :
    ¬ (G.deleteEdges {s(a, b)}).Reachable u v := by
  classical
  rintro ⟨r⟩
  let r' := r.toPath
  let q_map : G.Path u v :=
    ⟨r'.1.mapLe (G.deleteEdges_le {s(a, b)}), r'.isPath.mapLe (G.deleteEdges_le {s(a, b)})⟩
  have heq_edges : q_map.1.edges = q.edges :=
    congrArg SimpleGraph.Walk.edges
      (congrArg Subtype.val ((hacyc.subsingleton_path u v).elim q_map ⟨q, hq⟩))
  have he_map : s(a, b) ∈ q_map.1.edges := heq_edges ▸ he
  simp only [q_map, SimpleGraph.Walk.edges_map, SimpleGraph.Hom.coe_ofLE, Sym2.map_id,
    List.map_id_fun, id_eq] at he_map
  exact (SimpleGraph.deleteEdges_adj.mp (r'.1.adj_of_mem_edges he_map)).2
    (Set.mem_singleton s(a, b))

private lemma exists_extremePoint_of_two_slack_path {pruned : Bool} {n m : ℕ}
    {p : Fin n → ℝ} (hp : ∀ j, 0 < p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    {t : Fin m → ℝ} {T' : ℝ} {x₀ : Fin n → Fin m → ℝ}
    (hx₀ : IsScheduleLP pruned (uniformMatrix p s) t T' x₀)
    (hacyc : (fracGraph x₀).IsAcyclic)
    {a b : Fin m} (hab : a ≠ b)
    (ha_slack : fracCompletion (uniformMatrix p s) t x₀ a < T')
    (hb_slack : fracCompletion (uniformMatrix p s) t x₀ b < T')
    (R : (fracGraph x₀).Path (Sum.inr a) (Sum.inr b))
    (huniq_slack : ∀ i₁ i₂ : Fin m,
      fracCompletion (uniformMatrix p s) t x₀ i₁ < T' →
      fracCompletion (uniformMatrix p s) t x₀ i₂ < T' →
      (fracGraph x₀).Reachable (Sum.inr i₁) (Sum.inr i₂) →
      i₁ = i₂ ∨ (i₁ = a ∧ i₂ = b) ∨ (i₁ = b ∧ i₂ = a)) :
    ∃ y ∈ Set.extremePoints ℝ { z | IsScheduleLP pruned (uniformMatrix p s) t T' z },
      ∃ θ : ℝ, 0 < θ ∧
        (∀ k : Fin n, Sum.inl k ∉ R.1.support → y k = x₀ k) ∧
        (∀ k : Fin n, ∀ i : Fin m, y k i = x₀ k i + θ * walkFlow R.1 k i * (1 / p k)) ∧
        (∀ i : Fin m, i ≠ a → i ≠ b → fracCompletion (uniformMatrix p s) t y i =
          fracCompletion (uniformMatrix p s) t x₀ i) := by
  classical
  let η : Fin n → Fin m → ℝ := walkFlow R.1
  let δ : Fin n → Fin m → ℝ := fun k i => η k i / p k
  have hη_edge : ∀ k i, η k i ≠ 0 → s(Sum.inl k, Sum.inr i) ∈ R.1.edges := fun k i hne =>
    by_contra fun hnot => hne (walkFlow_eq_zero_of_notMem_edges R.1 hnot)
  have hη_adj : ∀ k i, η k i ≠ 0 → (fracGraph x₀).Adj (Sum.inl k) (Sum.inr i) := fun k i hne =>
    R.1.edges_subset_edgeSet (hη_edge k i hne)
  have hη_vals := walkFlow_mem_of_isTrail R.1 R.isPath.isTrail
  have hrow : ∀ k, ∑ i, δ k i = 0 := fun k => by
    simp only [δ, div_eq_mul_inv, ← Finset.sum_mul, η,
      sum_walkFlow_job (not_fracGraph_adj_inl_inl x₀) R.1 k]
    simp
  have hcol : ∀ i, ∑ k, uniformMatrix p s k i * δ k i =
      ((if i = b then 1 else 0) - (if i = a then 1 else 0)) / s i := by
    intro i
    have heq : ∑ k : Fin n, uniformMatrix p s k i * δ k i = (∑ k : Fin n, η k i) / s i := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [δ]; rw [uniformMatrix_apply]; field_simp [(hp k).ne']
    rw [heq, sum_walkFlow_mach (not_fracGraph_adj_inr_inr x₀) R.1 i]; simp [eq_comm]
  let negEdges := Finset.univ.filter (fun q : Fin n × Fin m => η q.1 q.2 = -1)
  let B_mach : ℝ := (T' - fracCompletion (uniformMatrix p s) t x₀ b) * s b
  let S_bounds : Finset ℝ := insert B_mach (negEdges.image (fun q => x₀ q.1 q.2 * p q.1))
  have hS_ne : S_bounds.Nonempty := Finset.insert_nonempty _ _
  let θ : ℝ := S_bounds.inf' hS_ne id
  have hθ_pos : 0 < θ := by
    rw [Finset.lt_inf'_iff]; intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact mul_pos (sub_pos.mpr hb_slack) (hs b)
    · obtain ⟨q, hq_mem, rfl⟩ := Finset.mem_image.mp hr_img
      exact mul_pos ((fracGraph_adj_inl_inr x₀ q.1 q.2).mp
        (hη_adj q.1 q.2 (by rw [(Finset.mem_filter.mp hq_mem).2]; norm_num))).1 (hp q.1)
  have hθ_le_mach : θ ≤ B_mach := Finset.inf'_le id (Finset.mem_insert_self _ _)
  have hθ_le_edge : ∀ k i, η k i = -1 → θ ≤ x₀ k i * p k := fun k i hη_eq =>
    Finset.inf'_le id (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (k, i), hη_eq⟩)))
  let y : Fin n → Fin m → ℝ := x₀ + θ • δ
  have hy_fc : ∀ i : Fin m, fracCompletion (uniformMatrix p s) t y i =
      fracCompletion (uniformMatrix p s) t x₀ i +
        θ * (((if i = b then 1 else 0) - (if i = a then 1 else 0)) / s i) := by
    intro i; simp only [fracCompletion_def, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
    rw [Finset.sum_add_distrib]
    have hsum : ∑ k : Fin n, uniformMatrix p s k i * (θ * δ k i) =
        θ * ∑ k : Fin n, uniformMatrix p s k i * δ k i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, hcol i]; ring
  have hy_mem : IsScheduleLP pruned (uniformMatrix p s) t T' y := by
    refine ⟨fun k i => ?_, fun hpruned k i hgt => ?_, fun k => ?_, fun i => ?_⟩
    · simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, δ, η]
      rcases hη_vals k i with hneg | hzero | hpos
      · rw [hneg]
        have h1 : θ / p k ≤ x₀ k i := (div_le_iff₀ (hp k)).mpr (hθ_le_edge k i hneg)
        have h2 : θ * (-1 / p k) = -(θ / p k) := by ring
        linarith
      · rw [hzero, zero_div, mul_zero, add_zero]; exact hx₀.1 k i
      · rw [hpos]; exact add_nonneg (hx₀.1 k i)
          (mul_nonneg hθ_pos.le (div_nonneg zero_le_one (hp k).le))
    · simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, δ]
      have hx0 : x₀ k i = 0 := hx₀.2.1 hpruned k i hgt
      have hη0 : η k i = 0 := by_contra fun hne => by
        have hpos := ((fracGraph_adj_inl_inr x₀ k i).mp (hη_adj k i hne)).1; linarith
      rw [hx0, hη0, zero_div, mul_zero, add_zero]
    · simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx₀.2.2.1 k, hrow k, mul_zero, add_zero]
    · rw [← fracCompletion_def, hy_fc i]
      by_cases hib : i = b
      · rw [hib]; simp only [↓reduceIte, hab.symm, sub_zero]
        have hle : θ * (1 / s b) ≤ T' - fracCompletion (uniformMatrix p s) t x₀ b := by
          rw [← div_eq_mul_one_div]; exact (div_le_iff₀ (hs b)).mpr hθ_le_mach
        linarith
      · by_cases hia : i = a
        · rw [hia]; simp only [hab, ↓reduceIte, zero_sub]
          have h1 : 0 ≤ θ / s a := div_nonneg hθ_pos.le (hs a).le
          have h2 : θ * (-1 / s a) = -(θ / s a) := by ring
          linarith
        · simp only [hib, hia, ↓reduceIte, sub_self, zero_div, mul_zero, add_zero]
          exact fracCompletion_le_of_isScheduleLP hx₀ i
  have hy_le_G : fracGraph y ≤ fracGraph x₀ := by
    intro u v huv
    rcases u with k | i <;> rcases v with k' | i'
    · exact False.elim huv
    · by_cases hη0 : η k i' = 0
      · have hy_eq : y k i' = x₀ k i' := by simp [y, δ, hη0]
        rwa [fracGraph_adj_inl_inr, ← hy_eq, ← fracGraph_adj_inl_inr]
      · exact hη_adj k i' hη0
    · by_cases hη0 : η k' i = 0
      · have hy_eq : y k' i = x₀ k' i := by simp [y, δ, hη0]
        rwa [fracGraph_adj_inr_inl, ← hy_eq, ← fracGraph_adj_inr_inl]
      · exact (hη_adj k' i hη0).symm
    · exact False.elim huv
  have hy_slack_imp : ∀ i : Fin m, fracCompletion (uniformMatrix p s) t y i < T' →
      fracCompletion (uniformMatrix p s) t x₀ i < T' := by
    intro i hi
    by_cases hia : i = a
    · exact hia ▸ ha_slack
    · by_cases hib : i = b
      · exact hib ▸ hb_slack
      · rw [hy_fc i] at hi
        simp only [hia, hib, ↓reduceIte, sub_self, zero_div, mul_zero, add_zero] at hi; exact hi
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := Finset.exists_mem_eq_inf' hS_ne id
  have hθ_cases : θ = B_mach ∨ ∃ k₀ i₀, η k₀ i₀ = -1 ∧ θ = x₀ k₀ i₀ * p k₀ := by
    rcases Finset.mem_insert.mp hr₀_mem with rfl | hr₀_img
    · exact Or.inl hr₀_eq
    · obtain ⟨⟨k₀, i₀⟩, hq_mem, rfl⟩ := Finset.mem_image.mp hr₀_img
      exact Or.inr ⟨k₀, i₀, (Finset.mem_filter.mp hq_mem).2, hr₀_eq⟩
  have hy_ext : y ∈ Set.extremePoints ℝ { z | IsScheduleLP pruned (uniformMatrix p s) t T' z } := by
    rw [mem_extremePoints_uniform_iff_reachable hp hs hy_mem]
    refine ⟨hacyc.anti hy_le_G, fun i₁ i₂ h1 h2 hreach => ?_⟩
    have hnot_reach_del : ∀ k₀ i₀, η k₀ i₀ = -1 → θ = x₀ k₀ i₀ * p k₀ →
        ¬ (fracGraph y).Reachable (Sum.inr a) (Sum.inr b) := by
      intro k₀ i₀ hη_neg hedge_eq hr
      have hy0 : y k₀ i₀ = 0 := by
        simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, δ, hη_neg, hedge_eq]
        field_simp [(hp k₀).ne']; ring
      have hy_le_del : fracGraph y ≤ (fracGraph x₀).deleteEdges {s(Sum.inl k₀, Sum.inr i₀)} := by
        intro u v huv
        refine SimpleGraph.deleteEdges_adj.mpr ⟨hy_le_G huv, fun hmem => ?_⟩
        rw [Set.mem_singleton_iff] at hmem
        rcases u with k | i <;> rcases v with k' | i'
        · exact not_fracGraph_adj_inl_inl y k k' huv
        · rcases Sym2.eq_iff.mp hmem with ⟨huk, hvi⟩ | ⟨huk, _⟩
          · rw [Sum.inl.inj huk, Sum.inr.inj hvi, fracGraph_adj_inl_inr, hy0] at huv; linarith
          · cases huk
        · rcases Sym2.eq_iff.mp hmem with ⟨hui, _⟩ | ⟨hui, hvk⟩
          · cases hui
          · rw [Sum.inl.inj hvk, Sum.inr.inj hui, fracGraph_adj_inr_inl, hy0] at huv; linarith
        · exact not_fracGraph_adj_inr_inr y i i' huv
      exact not_reachable_deleteEdges_of_path hacyc R.1 R.isPath
        (hη_edge k₀ i₀ (by rw [hη_neg]; norm_num)) (hr.mono hy_le_del)
    have hcases := huniq_slack i₁ i₂ (hy_slack_imp i₁ h1) (hy_slack_imp i₂ h2) (hreach.mono hy_le_G)
    rcases hcases with h12 | ⟨h1a, h2b⟩ | ⟨h1b, h2a⟩
    · exact h12
    · exfalso; rcases hθ_cases with hmach_eq | ⟨k₀, i₀, hη_neg, hedge_eq⟩
      · have hb2 := hy_fc b; simp only [↓reduceIte, hab.symm, sub_zero] at hb2
        have heq_b : θ * (1 / s b) = T' - fracCompletion (uniformMatrix p s) t x₀ b := by
          dsimp only [B_mach] at hmach_eq; rw [hmach_eq]; field_simp [(hs b).ne']
        rw [h2b] at h2; linarith
      · exact hnot_reach_del k₀ i₀ hη_neg hedge_eq (h1a ▸ h2b ▸ hreach)
    · exfalso; rcases hθ_cases with hmach_eq | ⟨k₀, i₀, hη_neg, hedge_eq⟩
      · have hb1 := hy_fc b; simp only [↓reduceIte, hab.symm, sub_zero] at hb1
        have heq_b : θ * (1 / s b) = T' - fracCompletion (uniformMatrix p s) t x₀ b := by
          dsimp only [B_mach] at hmach_eq; rw [hmach_eq]; field_simp [(hs b).ne']
        rw [h1b] at h1; linarith
      · exact hnot_reach_del k₀ i₀ hη_neg hedge_eq (h1b ▸ h2a ▸ hreach.symm)
  refine ⟨y, hy_ext, θ, hθ_pos, fun k hk => ?_, fun k i => ?_, fun i hia hib => ?_⟩
  · ext i; simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, δ, η]
    rw [walkFlow_eq_zero_of_notMem_support R.1 i hk, zero_div, mul_zero, add_zero]
  · simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, δ, η, one_div]; ring
  · rw [hy_fc i]; simp [hia, hib]

/-- Pushing flow in `partialLPMS` along the unique path `R` connecting two distinct slack machines
`a ≠ b` in an acyclic fractional support graph `fracGraph x₀` (when `{a, b}` is the only reachable
pair of distinct slack machines) reaches an extreme point `y` of `partialLPMS`. -/
theorem exists_extremePoint_partialLPMS_of_two_slack_path {n m : ℕ}
    {p : Fin n → ℝ} (hp : ∀ j, 0 < p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    {t : Fin m → ℝ} {T' : ℝ} {x₀ : Fin n → Fin m → ℝ}
    (hx₀ : x₀ ∈ partialLPMS (uniformMatrix p s) t T')
    (hacyc : (fracGraph x₀).IsAcyclic)
    {a b : Fin m} (hab : a ≠ b)
    (ha_slack : fracCompletion (uniformMatrix p s) t x₀ a < T')
    (hb_slack : fracCompletion (uniformMatrix p s) t x₀ b < T')
    (R : (fracGraph x₀).Path (Sum.inr a) (Sum.inr b))
    (huniq_slack : ∀ i₁ i₂ : Fin m,
      fracCompletion (uniformMatrix p s) t x₀ i₁ < T' →
      fracCompletion (uniformMatrix p s) t x₀ i₂ < T' →
      (fracGraph x₀).Reachable (Sum.inr i₁) (Sum.inr i₂) →
      i₁ = i₂ ∨ (i₁ = a ∧ i₂ = b) ∨ (i₁ = b ∧ i₂ = a)) :
    ∃ y ∈ Set.extremePoints ℝ (partialLPMS (uniformMatrix p s) t T'),
      ∃ θ : ℝ, 0 < θ ∧
        (∀ k : Fin n, Sum.inl k ∉ R.1.support → y k = x₀ k) ∧
        (∀ k : Fin n, ∀ i : Fin m, y k i = x₀ k i + θ * walkFlow R.1 k i * (1 / p k)) ∧
        (∀ i : Fin m, i ≠ a → i ≠ b → fracCompletion (uniformMatrix p s) t y i =
          fracCompletion (uniformMatrix p s) t x₀ i) := by
  rw [← setOf_isScheduleLP_true]
  exact exists_extremePoint_of_two_slack_path hp hs (isScheduleLP_true_iff.mpr hx₀) hacyc hab
    ha_slack hb_slack R huniq_slack

/-- Pushing flow in `unprunedLPMS` along the unique path `R` connecting two distinct slack machines
`a ≠ b` in an acyclic fractional support graph `fracGraph x₀` (when `{a, b}` is the only reachable
pair of distinct slack machines) reaches an extreme point `y` of `unprunedLPMS`. -/
theorem exists_extremePoint_unprunedLPMS_of_two_slack_path {n m : ℕ}
    {p : Fin n → ℝ} (hp : ∀ j, 0 < p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    {t : Fin m → ℝ} {T' : ℝ} {x₀ : Fin n → Fin m → ℝ}
    (hx₀ : x₀ ∈ unprunedLPMS (uniformMatrix p s) t T')
    (hacyc : (fracGraph x₀).IsAcyclic)
    {a b : Fin m} (hab : a ≠ b)
    (ha_slack : fracCompletion (uniformMatrix p s) t x₀ a < T')
    (hb_slack : fracCompletion (uniformMatrix p s) t x₀ b < T')
    (R : (fracGraph x₀).Path (Sum.inr a) (Sum.inr b))
    (huniq_slack : ∀ i₁ i₂ : Fin m,
      fracCompletion (uniformMatrix p s) t x₀ i₁ < T' →
      fracCompletion (uniformMatrix p s) t x₀ i₂ < T' →
      (fracGraph x₀).Reachable (Sum.inr i₁) (Sum.inr i₂) →
      i₁ = i₂ ∨ (i₁ = a ∧ i₂ = b) ∨ (i₁ = b ∧ i₂ = a)) :
    ∃ y ∈ Set.extremePoints ℝ (unprunedLPMS (uniformMatrix p s) t T'),
      ∃ θ : ℝ, 0 < θ ∧
        (∀ k : Fin n, Sum.inl k ∉ R.1.support → y k = x₀ k) ∧
        (∀ k : Fin n, ∀ i : Fin m, y k i = x₀ k i + θ * walkFlow R.1 k i * (1 / p k)) ∧
        (∀ i : Fin m, i ≠ a → i ≠ b → fracCompletion (uniformMatrix p s) t y i =
          fracCompletion (uniformMatrix p s) t x₀ i) := by
  rw [← setOf_isScheduleLP_false]
  exact exists_extremePoint_of_two_slack_path hp hs (isScheduleLP_false_iff.mpr hx₀) hacyc hab
    ha_slack hb_slack R huniq_slack

end Papers.arxiv_2504_15885
