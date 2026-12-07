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

public import Papers.arxiv_2504_15885.UniformVertexChar

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Longest Fractional Job Pivot on Uniform Parallel Machines

Formalization in Lean with standard axioms of the longest-fractional-job extreme-point pivot
analysis on uniform parallel machines (`arXiv:2504.15885v3`, Section 4 and Appendix A): a
counterexample to the unguarded heterogeneous-speed parametric-pruning claim satisfying all
standing integrality assumptions, followed by repaired extreme-point pivot theorems when a longest
job is allowed on every machine, when all machines have equal speed, or when parametric pruning is
omitted.

## Main declarations

- **Counterexample on heterogeneous uniform machines**: `longestFrac_counterexample`.
- **Repaired longest-fractional-job pivot theorems**:
  `exists_extremePoint_longest_frac_of_allowed`, `exists_extremePoint_longest_frac_identical`, and
  `exists_extremePoint_longest_frac_unpruned`.

## Source correspondence

- Longest fractional job claim (`\label{longest_frac}` in `js_fptas_proof.tex`, proved in
  Appendix A `proofs_appendix.tex`): counterexample `longestFrac_counterexample`, repaired
  uniform theorem `exists_extremePoint_longest_frac_of_allowed`, identical-machine corollary
  `exists_extremePoint_longest_frac_identical`, and unpruned corollary
  `exists_extremePoint_longest_frac_unpruned`.

## Formalization Notes

In `js_fptas_proof.tex` (`arXiv:2504.15885v3`), the longest
fractional job statement asserts that at the minimal feasible integer makespan $T'$, if an
extreme point $\bm{x}^*$ of $\mathrm{PARTIAL\text{-}LP\text{-}MS}_m(\bm{P}, \bm{t}, T')$ has
at least one fractional job, then there exists an extreme point $\hat{\bm{x}}$ of the same
polyhedron in which a longest job $j_{\max}$ is fractional. On heterogeneous uniform machines
with unequal speeds $s_i$ satisfying $s_i \mid p_j$ for all $j, i$, $j_{\max}$ can be allowed on a
fast machine ($p_{j_{\max}} / s_1 \le T'$) while exceeding $T'$ on a slower machine
($p_{j_{\max}} / s_2 > T'$), forcing every feasible point of
$\mathrm{PARTIAL\text{-}LP\text{-}MS}_m(\bm{P}, \bm{t}, T')$ to set $x_{j_{\max}, 2} = 0$ and
assign $j_{\max}$ integrally to machine $1$ (`longestFrac_counterexample`). The conclusion holds
when $j_{\max}$ is allowed on every machine (`exists_extremePoint_longest_frac_of_allowed`), in
particular when all machine speeds are equal (`exists_extremePoint_longest_frac_identical`), as
well as for the unpruned relaxation `unprunedLPMS` (`exists_extremePoint_longest_frac_unpruned`).
Furthermore, when $j_{\max}$ is integrally assigned to a slack machine whose component in
$G(\bm{x}^*)$ is isolated while the chosen fractional job's component also contains a slack
machine, the single four-coordinate perturbation in Appendix A can produce a non-vertex point on an
edge of the polyhedron, requiring an additional path-pushing step along the unique path between the
two slack machines to reach an extreme point.
-/

public section

namespace Papers.arxiv_2504_15885

open Finset

/-! ### Counterexample on Heterogeneous Uniform Machines -/

/-- Counterexample to the unguarded longest-fractional-job pivot claim on heterogeneous uniform
machines satisfying all standing integrality assumptions: for `p = ![2, 2, 4] : Fin 3 → ℕ`,
`s = ![2, 1] : Fin 2 → ℕ`, and `t = ![0, 0] : Fin 2 → ℕ`, every processing time `p j / s i` is a
positive integer (`s i ∣ p j`), the minimal feasible integer threshold is `T' = 3`,
`xStar = ![![0, 1], ![1 / 2, 1 / 2], ![1, 0]]` is an extreme point of `partialLPMS` at `T' = 3`
with `(fracJobs xStar).Nonempty`, and job `2` is the unique longest job, yet `p 2 / s 1 = 4 > 3`
forces job `2` to be integrally assigned to machine `0` in every feasible point of `partialLPMS`
at `T' = 3`. -/
theorem longestFrac_counterexample :
    let p : Fin 3 → ℕ | 0 => 2 | 1 => 2 | 2 => 4
    let s : Fin 2 → ℕ | 0 => 2 | 1 => 1
    let t : Fin 2 → ℕ | 0 => 0 | 1 => 0
    let P := uniformMatrix (fun j => (p j : ℝ)) (fun i => (s i : ℝ))
    let tR : Fin 2 → ℝ := fun i => (t i : ℝ)
    let xStar : Fin 3 → Fin 2 → ℝ
      | 0, 0 => 0 | 0, 1 => 1
      | 1, 0 => 1 / 2 | 1, 1 => 1 / 2
      | 2, 0 => 1 | 2, 1 => 0
    ((∀ j, 0 < p j) ∧ (∀ i, 0 < s i) ∧ (∀ j i, s i ∣ p j)) ∧
    ((partialLPMS P tR (3 : ℕ)).Nonempty ∧
      ∀ T : ℕ, T < 3 → ¬ (partialLPMS P tR T).Nonempty) ∧
    (xStar ∈ Set.extremePoints ℝ (partialLPMS P tR (3 : ℕ)) ∧
      (fracJobs xStar).Nonempty) ∧
    ((∀ j : Fin 3, p j ≤ p 2) ∧
      (∀ j : Fin 3, p j = p 2 → j = 2) ∧
      ∀ xHat ∈ partialLPMS P tR (3 : ℕ), (2 : Fin 3) ∉ fracJobs xHat) := by
  intro p s t P tR xStar
  simp only [Nat.cast_ofNat]
  have h_fixed : ∀ y ∈ partialLPMS P tR 3, y 2 1 = 0 ∧ y 2 0 = 1 := by
    intro y hy; rw [mem_partialLPMS] at hy
    have h21 : y 2 1 = 0 := hy.2.1 2 1 (by norm_num [P, uniformMatrix_apply, p, s])
    have h20 : y 2 0 = 1 := by have hs2 := hy.2.2.1 2; rw [Fin.sum_univ_two] at hs2; linarith
    exact ⟨h21, h20⟩
  have hxStar_mem : xStar ∈ partialLPMS P tR 3 := by
    rw [mem_partialLPMS]
    refine ⟨fun j i => ?_, fun j i hgt => ?_, fun j => ?_, fun i => ?_⟩
    · fin_cases j <;> fin_cases i <;> norm_num [xStar]
    · fin_cases j <;> fin_cases i <;>
        first | rfl | exact absurd hgt (by norm_num [P, uniformMatrix_apply, p, s])
    · fin_cases j <;> (simp only [Fin.sum_univ_two, xStar]; norm_num)
    · fin_cases i <;>
        (simp only [Fin.sum_univ_three, P, uniformMatrix_apply, p, s, tR, t, xStar]; norm_num)
  have hmin : ∀ T : ℕ, T < 3 → ¬ (partialLPMS P tR T).Nonempty := by
    rintro T hT ⟨x, hx⟩; rw [mem_partialLPMS] at hx
    have hT_le : (T : ℝ) ≤ (2 : ℕ) := Nat.cast_le.mpr (by omega)
    push_cast at hT_le
    have h21 : x 2 1 = 0 := hx.2.1 2 1 (by simp [P, uniformMatrix_apply, p, s]; linarith)
    have h20 : x 2 0 = 1 := by have hs2 := hx.2.2.1 2; rw [Fin.sum_univ_two] at hs2; linarith
    have hm0 := hx.2.2.2 0
    simp only [Fin.sum_univ_three, P, uniformMatrix_apply, p, s, tR, t, h20] at hm0
    norm_num at hm0
    have h00 : x 0 0 = 0 := by linarith [hx.1 0 0, hx.1 1 0]
    have h10 : x 1 0 = 0 := by linarith [hx.1 0 0, hx.1 1 0]
    have h01 : x 0 1 = 1 := by have hs0 := hx.2.2.1 0; rw [Fin.sum_univ_two] at hs0; linarith
    have h11 : x 1 1 = 1 := by have hs1 := hx.2.2.1 1; rw [Fin.sum_univ_two] at hs1; linarith
    have hm1 := hx.2.2.2 1
    simp only [Fin.sum_univ_three, P, uniformMatrix_apply, p, s, tR, t, h01, h11, h21] at hm1
    norm_num at hm1; linarith
  have hxStar_ext : xStar ∈ Set.extremePoints ℝ (partialLPMS P tR 3) := by
    rw [mem_extremePoints]
    refine ⟨hxStar_mem, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ => ?_⟩
    have h_eq : ∀ y ∈ partialLPMS P tR 3, y 0 0 = 0 → y 1 1 ≤ 1 / 2 := by
      intro y hy hy00
      obtain ⟨hy21, _⟩ := h_fixed y hy
      rw [mem_partialLPMS] at hy
      have hy01 : y 0 1 = 1 := by have hs0 := hy.2.2.1 0; rw [Fin.sum_univ_two] at hs0; linarith
      have hm1 := hy.2.2.2 1
      simp only [Fin.sum_univ_three, P, uniformMatrix_apply, p, s, tR, t, hy01, hy21] at hm1
      norm_num at hm1; linarith
    obtain ⟨h1_21, h1_20⟩ := h_fixed x₁ hx₁; obtain ⟨h2_21, h2_20⟩ := h_fixed x₂ hx₂
    have hx₁_m := mem_partialLPMS.mp hx₁; have hx₂_m := mem_partialLPMS.mp hx₂
    have hcomb00 : a * x₁ 0 0 + b * x₂ 0 0 = 0 := by
      simpa [xStar] using congr_fun (congr_fun hcomb 0) 0
    have ha00 := mul_nonneg ha.le (hx₁_m.1 0 0); have hb00 := mul_nonneg hb.le (hx₂_m.1 0 0)
    have h1_00 : x₁ 0 0 = 0 := (mul_eq_zero.mp (by linarith : a * x₁ 0 0 = 0)).resolve_left ha.ne'
    have h2_00 : x₂ 0 0 = 0 := (mul_eq_zero.mp (by linarith : b * x₂ 0 0 = 0)).resolve_left hb.ne'
    have h1_01 : x₁ 0 1 = 1 := by have hs0 := hx₁_m.2.2.1 0; rw [Fin.sum_univ_two] at hs0; linarith
    have h2_01 : x₂ 0 1 = 1 := by have hs0 := hx₂_m.2.2.1 0; rw [Fin.sum_univ_two] at hs0; linarith
    have h1_le := h_eq x₁ hx₁ h1_00; have h2_le := h_eq x₂ hx₂ h2_00
    have hcomb11 : a * x₁ 1 1 + b * x₂ 1 1 = 1 / 2 := by
      simpa [xStar] using congr_fun (congr_fun hcomb 1) 1
    have ha11 := mul_nonneg ha.le (sub_nonneg.mpr h1_le)
    have hb11 := mul_nonneg hb.le (sub_nonneg.mpr h2_le)
    have hsum0 : a * (1 / 2 - x₁ 1 1) + b * (1 / 2 - x₂ 1 1) = 0 := by
      calc a * (1 / 2 - x₁ 1 1) + b * (1 / 2 - x₂ 1 1)
          = (a + b) * (1 / 2) - (a * x₁ 1 1 + b * x₂ 1 1) := by ring
        _ = 0 := by rw [hab, hcomb11]; ring
    have h1_11 : x₁ 1 1 = 1 / 2 := by
      linarith [(mul_eq_zero.mp (by linarith : a * (1 / 2 - x₁ 1 1) = 0)).resolve_left ha.ne']
    have h2_11 : x₂ 1 1 = 1 / 2 := by
      linarith [(mul_eq_zero.mp (by linarith : b * (1 / 2 - x₂ 1 1) = 0)).resolve_left hb.ne']
    have h1_10 : x₁ 1 0 = 1 / 2 := by
      have hs1 := hx₁_m.2.2.1 1; rw [Fin.sum_univ_two] at hs1; linarith
    have h2_10 : x₂ 1 0 = 1 / 2 := by
      have hs1 := hx₂_m.2.2.1 1; rw [Fin.sum_univ_two] at hs1; linarith
    refine ⟨?_, ?_⟩
    · ext j i; fin_cases j <;> fin_cases i <;>
        simp [xStar, h1_00, h1_01, h1_10, h1_11, h1_20, h1_21]
    · ext j i; fin_cases j <;> fin_cases i <;>
        simp [xStar, h2_00, h2_01, h2_10, h2_11, h2_20, h2_21]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨⟨xStar, hxStar_mem⟩, hmin⟩, ⟨hxStar_ext, ?_⟩, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> decide
  · intro i; fin_cases i <;> decide
  · intro j i; fin_cases j <;> fin_cases i <;> decide
  · exact ⟨1, mem_fracJobs.mpr ⟨0, by norm_num [xStar]⟩⟩
  · intro j; fin_cases j <;> decide
  · intro j hj; fin_cases j <;> simp_all [p]
  · intro xHat hxHat hfrac2
    obtain ⟨h21, h20⟩ := h_fixed xHat hxHat
    obtain ⟨i, hi0, hi1⟩ := mem_fracJobs.mp hfrac2
    fin_cases i
    · change 0 < xHat 2 0 at hi0; change xHat 2 0 < 1 at hi1; linarith
    · change 0 < xHat 2 1 at hi0; change xHat 2 1 < 1 at hi1; linarith

/-! ### Graph Surgery and Path-Pushing Helpers -/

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

private lemma le_one_of_isScheduleLP {pruned : Bool} {n m : ℕ} {P : Fin n → Fin m → ℝ}
    {t : Fin m → ℝ} {T : ℝ} {x : Fin n → Fin m → ℝ}
    (hx : IsScheduleLP pruned P t T x) (j : Fin n) (i : Fin m) : x j i ≤ 1 :=
  (Finset.single_le_sum (fun i' _ => hx.1 j i') (Finset.mem_univ i)).trans_eq (hx.2.2.1 j)

private lemma fracCompletion_le_of_isScheduleLP {pruned : Bool} {n m : ℕ}
    {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ} {T : ℝ} {x : Fin n → Fin m → ℝ}
    (hx : IsScheduleLP pruned P t T x) (i : Fin m) : fracCompletion P t x i ≤ T := by
  rw [fracCompletion_def]; exact hx.2.2.2 i

private lemma add_le_sum_pair {m : ℕ} (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i)
    {a b : Fin m} (hab : a ≠ b) : f a + f b ≤ ∑ i : Fin m, f i := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, b}) (fun i _ _ => hf i)
  rwa [Finset.sum_pair hab] at h

private lemma eq_zero_of_eq_one {m : ℕ} (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hsum : ∑ i, f i = 1) {a b : Fin m} (ha : f a = 1) (hab : b ≠ a) : f b = 0 := by
  have h := add_le_sum_pair f hf hab.symm; linarith [hf b]

private lemma not_mem_fracJobs_of_eq_one {n m : ℕ} (x : Fin n → Fin m → ℝ)
    (hx : ∀ j i, 0 ≤ x j i) (hsum : ∀ j, ∑ i, x j i = 1)
    {j : Fin n} {i₁ : Fin m} (h1 : x j i₁ = 1) : j ∉ fracJobs x := by
  rw [mem_fracJobs]
  rintro ⟨i, hi0, hi1⟩
  by_cases hi : i = i₁
  · rw [hi, h1] at hi1; exact lt_irrefl 1 hi1
  · rw [eq_zero_of_eq_one (x j) (hx j) (hsum j) h1 hi] at hi0; exact lt_irrefl 0 hi0

private lemma exists_ne_mem_of_one_lt_card {α : Type*}
    {s : Finset α} (hs : 1 < s.card) (a : α) : ∃ b ∈ s, b ≠ a := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hs
  by_cases hxa : x = a
  · exact ⟨y, hy, fun hya => hxy (hxa.trans hya.symm)⟩
  · exact ⟨x, hx, hxa⟩

private lemma two_le_card_fracNeighbors_lp {pruned : Bool} {n m : ℕ} {P : Fin n → Fin m → ℝ}
    {t : Fin m → ℝ} {T : ℝ} {x : Fin n → Fin m → ℝ} (hx : IsScheduleLP pruned P t T x)
    {j : Fin n} (hj : j ∈ fracJobs x) : 2 ≤ (fracNeighbors x j).card := by
  by_contra! hlt
  obtain ⟨i, hi⟩ := mem_fracJobs.mp hj
  have hcard : (fracNeighbors x j).card = 1 := by
    have hpos := Finset.Nonempty.card_pos ⟨i, mem_fracNeighbors.mpr hi⟩; omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨h0, h1⟩ := mem_fracNeighbors.mp (hi₀ ▸ Finset.mem_singleton_self i₀)
  have hother : ∀ i' : Fin m, i' ≠ i₀ → x j i' = 0 := by
    intro i' hne_i
    have hnot : i' ∉ fracNeighbors x j := by rw [hi₀, Finset.mem_singleton]; exact hne_i
    rw [mem_fracNeighbors, not_and_or, not_lt, not_lt] at hnot
    exact hnot.elim (fun h => le_antisymm h (hx.1 j i'))
      (fun h => absurd (eq_zero_of_eq_one (x j) (hx.1 j) (hx.2.2.1 j)
        (le_antisymm (le_one_of_isScheduleLP hx j i') h) hne_i.symm) h0.ne')
  have hsum_eq : ∑ i' : Fin m, x j i' = x j i₀ :=
    Finset.sum_eq_single i₀ (fun i' _ hne_i => hother i' hne_i)
      (fun h => absurd (Finset.mem_univ _) h)
  rw [hx.2.2.1 j] at hsum_eq; linarith

private lemma exists_unique_one_of_not_mem_fracJobs_lp {pruned : Bool} {n m : ℕ}
    {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ} {T : ℝ} {x : Fin n → Fin m → ℝ}
    (hx : IsScheduleLP pruned P t T x) {j : Fin n} (hj : j ∉ fracJobs x) :
    ∃! i : Fin m, x j i = 1 := by
  have h01 : ∀ i : Fin m, x j i = 0 ∨ x j i = 1 := by
    intro i
    have hnot : ¬ (0 < x j i ∧ x j i < 1) := fun h => hj (mem_fracJobs.mpr ⟨i, h⟩)
    rw [not_and_or, not_lt, not_lt] at hnot
    exact hnot.imp (fun h => le_antisymm h (hx.1 j i))
      (fun h => le_antisymm (le_one_of_isScheduleLP hx j i) h)
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin m, x j i = 1 := by
    by_contra! hall
    have hsum : ∑ i : Fin m, x j i = 0 :=
      Finset.sum_eq_zero fun i _ => (h01 i).resolve_right (hall i)
    linarith [hx.2.2.1 j]
  refine ⟨i₀, hi₀, fun i hi => by_contra fun hne => ?_⟩
  linarith [add_le_sum_pair (x j) (hx.1 j) hne, hx.2.2.1 j]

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
  have hiff : x ∈ Set.extremePoints ℝ { y | IsScheduleLP pruned (uniformMatrix p s) t T' y } ↔
      (fracGraph x).IsAcyclic ∧
      ∀ c : (fracGraph x).ConnectedComponent,
        Set.Subsingleton
          { i : Fin m | Sum.inr i ∈ c.supp ∧ fracCompletion (uniformMatrix p s) t x i < T' } := by
    cases pruned
    · rw [setOf_isScheduleLP_false]
      exact mem_extremePoints_unprunedLPMS_iff_uniform hp hs
        (by simpa [IsScheduleLP, mem_unprunedLPMS] using hx)
    · rw [setOf_isScheduleLP_true]
      exact mem_extremePoints_partialLPMS_iff_uniform hp hs
        (by simpa [IsScheduleLP, mem_partialLPMS] using hx)
  rw [hiff]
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

private lemma walk_eq_or_adj_end {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → u = v ∨ ∃ b, G.Adj b v
  | _, _, .nil => Or.inl rfl
  | u, _, .cons hadj p =>
    (walk_eq_or_adj_end p).elim (fun h => Or.inr ⟨u, h ▸ hadj⟩) Or.inr

private lemma not_mem_support_of_no_adj {V : Type*} {G : SimpleGraph V} {w : V}
    (hw : ∀ z, ¬ G.Adj z w) : ∀ {u v : V} (p : G.Walk u v), u ≠ w → w ∉ p.support
  | _, _, .nil, hu, hmem => hu (List.mem_singleton.mp hmem).symm
  | _, _, @SimpleGraph.Walk.cons _ _ _ b _ hadj p, hu, hmem => by
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
    rcases hmem with rfl | hin
    · exact hu rfl
    · exact not_mem_support_of_no_adj hw p (fun h => hw _ (h ▸ hadj)) hin

private lemma not_reachable_of_isolated {V : Type*} {G : SimpleGraph V}
    {w : V} (hw : ∀ z, ¬ G.Adj w z) {a : V} (haw : a ≠ w) : ¬ G.Reachable a w := by
  rintro ⟨p⟩
  rcases walk_eq_or_adj_end p with rfl | ⟨b, hadj⟩
  · exact haw rfl
  · exact hw b hadj.symm

private lemma isAcyclic_sup_edge_of_isolated {V : Type*} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {w : V} (hw : ∀ z, ¬ G.Adj w z) (a : V) (haw : a ≠ w) :
    (G ⊔ SimpleGraph.edge a w).IsAcyclic :=
  hacyc.sup_edge_of_not_reachable (not_reachable_of_isolated hw haw)

private lemma path_sup_edge_ne_of_isolated {V : Type*} {G : SimpleGraph V}
    {w : V} (hw : ∀ z, ¬ G.Adj w z) {a : V} :
    ∀ {u v : V} (p : (G ⊔ SimpleGraph.edge a w).Walk u v),
      p.IsPath → u ≠ w → v ≠ w → G.Reachable u v
  | _, _, .nil, _, _, _ => SimpleGraph.Reachable.refl _
  | u, _, @SimpleGraph.Walk.cons _ _ _ b _ hadj r, hp, huw, hvw => by
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hadj
    rcases hadj with hadj_G | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact (SimpleGraph.Adj.reachable hadj_G).trans
        (path_sup_edge_ne_of_isolated hw r hp.of_cons (fun h => hw u (h ▸ hadj_G.symm)) hvw)
    · cases r with
      | nil => exact False.elim (hvw rfl)
      | @cons _ c _ hadj_r r' =>
        rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hadj_r
        rcases hadj_r with hadj_G | ⟨⟨_, h2⟩ | ⟨_, rfl⟩, hwc⟩
        · exact False.elim (hw c hadj_G)
        · exact False.elim (hwc h2.symm)
        · have hnd := hp.support_nodup
          rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact False.elim (hnd.1 (List.mem_cons_of_mem _ r'.start_mem_support))
    · exact False.elim (huw rfl)

private lemma reachable_sup_edge_ne_of_isolated {V : Type*} {G : SimpleGraph V}
    {w : V} (hw : ∀ z, ¬ G.Adj w z) {a u v : V}
    (hr : (G ⊔ SimpleGraph.edge a w).Reachable u v) (huw : u ≠ w) (hvw : v ≠ w) :
    G.Reachable u v := by
  classical
  obtain ⟨p, hp⟩ := hr.exists_isPath
  exact path_sup_edge_ne_of_isolated hw p hp huw hvw

private lemma reachable_sup_edge_of_isolated_right {V : Type*} {G : SimpleGraph V}
    {w : V} (hw : ∀ z, ¬ G.Adj w z) (a z : V) (hzw : z ≠ w) :
    (G ⊔ SimpleGraph.edge a w).Reachable w z ↔ G.Reachable a z := by
  constructor
  · rintro ⟨p⟩
    cases p with
    | nil => exact False.elim (hzw rfl)
    | @cons _ b _ hadj q =>
      rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hadj
      rcases hadj with hadj_G | ⟨⟨_, h2⟩ | ⟨_, rfl⟩, hwb⟩
      · exact False.elim (hw b hadj_G)
      · exact False.elim (hwb h2.symm)
      · exact reachable_sup_edge_ne_of_isolated hw ⟨q⟩ hwb.symm hzw
  · intro hreach
    by_cases haw : a = w
    · exact haw ▸ hreach.mono le_sup_left
    · have hadj : (G ⊔ SimpleGraph.edge a w).Adj a w :=
        Or.inr (by simp [SimpleGraph.edge_adj, haw])
      exact (SimpleGraph.Adj.reachable hadj).symm.trans (hreach.mono le_sup_left)

private lemma walk_sup_two_edges_from_w {V : Type*} {G : SimpleGraph V}
    {w : V} (hw : ∀ z, ¬ G.Adj w z) {u₁ u₂ c : V}
    (r : (G ⊔ SimpleGraph.edge u₁ w ⊔ SimpleGraph.edge w u₂).Walk w c) (hcw : c ≠ w) :
    ∃ (d : V) (r' : (G ⊔ SimpleGraph.edge u₁ w ⊔ SimpleGraph.edge w u₂).Walk d c),
      (d = u₁ ∨ d = u₂) ∧ r'.length ≤ r.length := by
  cases r with
  | nil => exact False.elim (hcw rfl)
  | @cons _ d _ hadj r' =>
    rw [SimpleGraph.sup_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
      SimpleGraph.edge_adj] at hadj
    rcases hadj with (hG | ⟨⟨_, h2⟩ | ⟨_, hd⟩, hwd⟩) | ⟨⟨_, hd⟩ | ⟨_, h2⟩, hwd⟩
    · exact False.elim (hw d hG)
    · exact False.elim (hwd h2.symm)
    · exact ⟨d, r', Or.inl hd, Nat.le_succ _⟩
    · exact ⟨d, r', Or.inr hd, Nat.le_succ _⟩
    · exact False.elim (hwd h2.symm)

private lemma step_sup_two_edges_w {V : Type*} {G : SimpleGraph V}
    {w : V} (hw : ∀ z, ¬ G.Adj w z) {u₁ u₂ a y : V} (ha : a = u₁ ∨ a = u₂)
    (r_w : (G ⊔ SimpleGraph.edge u₁ w ⊔ SimpleGraph.edge w u₂).Walk w y) (hyw : y ≠ w)
    (ihr : ∀ d : V, (d = u₁ ∨ d = u₂) →
      ∀ r' : (G ⊔ SimpleGraph.edge u₁ w ⊔ SimpleGraph.edge w u₂).Walk d y,
      r'.length ≤ r_w.length →
      G.Reachable d y ∨ (G.Reachable d u₁ ∧ G.Reachable u₂ y) ∨
        (G.Reachable d u₂ ∧ G.Reachable u₁ y)) :
    G.Reachable a y ∨ (G.Reachable a u₁ ∧ G.Reachable u₂ y) ∨
      (G.Reachable a u₂ ∧ G.Reachable u₁ y) := by
  obtain ⟨d, r', hd, hle⟩ := walk_sup_two_edges_from_w hw r_w hyw
  have h := ihr d hd r' hle
  rcases ha with rfl | rfl <;> rcases hd with rfl | rfl
  · exact h
  · rcases h with h0 | ⟨_, h2⟩ | ⟨_, h2⟩
    · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h0⟩)
    · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2⟩)
    · exact Or.inl h2
  · rcases h with h0 | ⟨_, h2⟩ | ⟨_, h2⟩
    · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h0⟩)
    · exact Or.inl h2
    · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h2⟩)
  · exact h

private lemma reachable_sup_two_edges_of_isolated {V : Type*} {G : SimpleGraph V}
    {w : V} (hw : ∀ z, ¬ G.Adj w z) {u₁ u₂ : V} (hu₁ : u₁ ≠ w) (hu₂ : u₂ ≠ w)
    {x y : V} (hx : x ≠ w) (hy : y ≠ w)
    (hreach : (G ⊔ SimpleGraph.edge u₁ w ⊔ SimpleGraph.edge w u₂).Reachable x y) :
    G.Reachable x y ∨
      (G.Reachable x u₁ ∧ G.Reachable u₂ y) ∨
      (G.Reachable x u₂ ∧ G.Reachable u₁ y) := by
  obtain ⟨p⟩ := hreach
  have hmain : ∀ k : ℕ, ∀ x : V, ∀ p : (G ⊔ SimpleGraph.edge u₁ w ⊔ SimpleGraph.edge w u₂).Walk x y,
      p.length = k → x ≠ w →
      G.Reachable x y ∨ (G.Reachable x u₁ ∧ G.Reachable u₂ y) ∨
        (G.Reachable x u₂ ∧ G.Reachable u₁ y) := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x p hlen hxw
      cases p with
      | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
      | @cons _ b _ hadj r =>
        rw [SimpleGraph.Walk.length_cons] at hlen
        rw [SimpleGraph.sup_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
          SimpleGraph.edge_adj] at hadj
        rcases hadj with (hadj_G | ⟨⟨rfl, rfl⟩ | ⟨rfl, _⟩, _⟩) | ⟨⟨rfl, _⟩ | ⟨rfl, rfl⟩, _⟩
        · have hbw : b ≠ w := fun h => hw x (h ▸ hadj_G.symm)
          rcases ih r.length (hlen ▸ Nat.lt_succ_self _) b r rfl hbw with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ((SimpleGraph.Adj.reachable hadj_G).trans h)
          · exact Or.inr (Or.inl ⟨(SimpleGraph.Adj.reachable hadj_G).trans h1, h2⟩)
          · exact Or.inr (Or.inr ⟨(SimpleGraph.Adj.reachable hadj_G).trans h1, h2⟩)
        · exact step_sup_two_edges_w hw (Or.inl rfl) r hy fun d hd r' hle =>
            ih r'.length (lt_of_le_of_lt hle (hlen ▸ Nat.lt_succ_self _)) d r' rfl
              (hd.elim (· ▸ hu₁) (· ▸ hu₂))
        · exact False.elim (hxw rfl)
        · exact False.elim (hxw rfl)
        · exact step_sup_two_edges_w hw (Or.inr rfl) r hy fun d hd r' hle =>
            ih r'.length (lt_of_le_of_lt hle (hlen ▸ Nat.lt_succ_self _)) d r' rfl
              (hd.elim (· ▸ hu₁) (· ▸ hu₂))
  exact hmain p.length x p rfl hx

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
  cases pruned
  · rw [setOf_isScheduleLP_false]
    exact exists_extremePoint_unprunedLPMS_of_two_slack_path hp hs
      (by simpa [IsScheduleLP, mem_unprunedLPMS] using hx₀) hacyc hab ha_slack hb_slack R
      huniq_slack
  · rw [setOf_isScheduleLP_true]
    exact exists_extremePoint_partialLPMS_of_two_slack_path hp hs
      (by simpa [IsScheduleLP, mem_partialLPMS] using hx₀) hacyc hab ha_slack hb_slack R
      huniq_slack

private noncomputable def pivotVec {n m : ℕ} (p : Fin n → ℝ) (v : Fin n → Fin m → ℝ)
    (jMax j : Fin n) (i₁ i₂ : Fin m) : Fin n → Fin m → ℝ :=
  let ε₁ := v j i₂ * (p j / p jMax)
  fun k i =>
    if k = jMax ∧ i = i₁ then 1 - ε₁
    else if k = jMax ∧ i = i₂ then ε₁
    else if k = j ∧ i = i₁ then v j i₁ + v j i₂
    else if k = j ∧ i = i₂ then 0
    else v k i

private lemma pivotVec_jMax_eq {n m : ℕ} (p : Fin n → ℝ) (v : Fin n → Fin m → ℝ)
    (jMax j : Fin n) (i₁ i₂ i : Fin m) :
    pivotVec p v jMax j i₁ i₂ jMax i =
      if i = i₁ then 1 - v j i₂ * (p j / p jMax)
      else if i = i₂ then v j i₂ * (p j / p jMax) else v jMax i := by
  dsimp only [pivotVec]; split_ifs <;> simp_all

private lemma pivotVec_j_eq {n m : ℕ} (p : Fin n → ℝ) (v : Fin n → Fin m → ℝ)
    {jMax j : Fin n} (hj : j ≠ jMax) (i₁ i₂ i : Fin m) :
    pivotVec p v jMax j i₁ i₂ j i =
      if i = i₁ then v j i₁ + v j i₂ else if i = i₂ then 0 else v j i := by simp [pivotVec, hj]

private lemma pivotVec_eq_of_ne {n m : ℕ} (p : Fin n → ℝ) (v : Fin n → Fin m → ℝ)
    {jMax j k : Fin n} (hkMax : k ≠ jMax) {i₁ i₂ i : Fin m}
    (hki1 : ¬ (k = j ∧ i = i₁)) (hki2 : ¬ (k = j ∧ i = i₂)) :
    pivotVec p v jMax j i₁ i₂ k i = v k i := by simp [pivotVec, hkMax, hki1, hki2]

private lemma pivotVec_fc {n m : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 < p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (t : Fin m → ℝ)
    (v : Fin n → Fin m → ℝ) {jMax j : Fin n} (hj_ne : j ≠ jMax)
    {i₁ i₂ : Fin m} (hi_ne : i₁ ≠ i₂) (hvi₁ : v jMax i₁ = 1)
    (hvjMax_other : ∀ i : Fin m, i ≠ i₁ → v jMax i = 0) (i : Fin m) :
    fracCompletion (uniformMatrix p s) t (pivotVec p v jMax j i₁ i₂) i =
      fracCompletion (uniformMatrix p s) t v i := by
  simp only [fracCompletion_def]; congr 1
  have hsum_split : ∀ (f : Fin n → ℝ),
      ∑ k : Fin n, f k = f jMax + f j + ∑ k ∈ (Finset.univ.erase jMax).erase j, f k := fun f => by
    have h1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ jMax)).symm
    have h2 := (Finset.add_sum_erase (Finset.univ.erase jMax) f
      (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩)).symm
    linarith
  rw [hsum_split (fun k => uniformMatrix p s k i * pivotVec p v jMax j i₁ i₂ k i),
      hsum_split (fun k => uniformMatrix p s k i * v k i)]
  have hrest : ∑ k ∈ (Finset.univ.erase jMax).erase j,
        uniformMatrix p s k i * pivotVec p v jMax j i₁ i₂ k i =
      ∑ k ∈ (Finset.univ.erase jMax).erase j, uniformMatrix p s k i * v k i :=
    Finset.sum_congr rfl fun k hk => by
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hkjMax : k ≠ jMax := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [pivotVec_eq_of_ne p v hkjMax (fun h => hkj h.1) (fun h => hkj h.1)]
  rw [hrest, pivotVec_jMax_eq, pivotVec_j_eq p v hj_ne]
  by_cases hi1 : i = i₁
  · subst hi1; simp only [↓reduceIte, hvi₁, uniformMatrix_apply]
    field_simp [(hp jMax).ne', (hs i).ne']; ring
  · by_cases hi2 : i = i₂
    · subst hi2; simp only [hi1, ↓reduceIte, hvjMax_other i hi_ne.symm, uniformMatrix_apply]
      field_simp [(hp jMax).ne', (hs i).ne']; ring
    · simp only [hi1, hi2, ↓reduceIte]

private lemma pivotVec_mem {pruned : Bool} {n m : ℕ}
    {p : Fin n → ℝ} (hp : ∀ j, 0 < p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    {t : Fin m → ℝ} {T' : ℝ}
    {jMax : Fin n} (hjMax_max : ∀ j, p j ≤ p jMax)
    (hjMax_allowed : pruned = true → ∀ i, uniformMatrix p s jMax i ≤ T')
    {v : Fin n → Fin m → ℝ} (hv_mem : IsScheduleLP pruned (uniformMatrix p s) t T' v)
    {j : Fin n} (hj_ne : j ≠ jMax)
    {i₁ i₂ : Fin m} (hi_ne : i₁ ≠ i₂) (hvi₁ : v jMax i₁ = 1)
    (hvjMax_other : ∀ i : Fin m, i ≠ i₁ → v jMax i = 0)
    (hi₂_frac : 0 < v j i₂ ∧ v j i₂ < 1) :
    IsScheduleLP pruned (uniformMatrix p s) t T' (pivotVec p v jMax j i₁ i₂) := by
  have hε₁_pos : 0 < v j i₂ * (p j / p jMax) := mul_pos hi₂_frac.1 (div_pos (hp j) (hp jMax))
  have hε₁_lt : v j i₂ * (p j / p jMax) < 1 := lt_of_le_of_lt
    (mul_le_of_le_one_right hi₂_frac.1.le ((div_le_one (hp jMax)).mpr (hjMax_max j))) hi₂_frac.2
  refine ⟨fun k i => ?_, fun hpruned k i hgt => ?_, fun k => ?_, fun i => ?_⟩
  · dsimp only [pivotVec]; split_ifs
    · linarith
    · exact hε₁_pos.le
    · exact add_nonneg (hv_mem.1 j i₁) hi₂_frac.1.le
    · exact le_rfl
    · exact hv_mem.1 k i
  · have hjMax_i1_le : uniformMatrix p s jMax i₁ ≤ T' := by
      by_contra! hgt1; have hv0 := hv_mem.2.1 hpruned jMax i₁ hgt1; linarith
    dsimp only [pivotVec]; split_ifs with h1 h2 h3 h4
    · rw [h1.1, h1.2] at hgt; linarith
    · rw [h2.1, h2.2] at hgt; linarith [hjMax_allowed hpruned i₂]
    · have hle2 : uniformMatrix p s j i₁ ≤ uniformMatrix p s jMax i₁ := by
        simp only [uniformMatrix_apply]; exact div_le_div_of_nonneg_right (hjMax_max j) (hs i₁).le
      rw [h3.1, h3.2] at hgt; linarith
    · rfl
    · exact hv_mem.2.1 hpruned k i hgt
  · have hsum_split : ∀ (f : Fin m → ℝ),
        ∑ i : Fin m, f i = f i₁ + f i₂ + ∑ i ∈ (Finset.univ.erase i₁).erase i₂, f i := fun f => by
      have h1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₁)).symm
      have h2 := (Finset.add_sum_erase (Finset.univ.erase i₁) f
        (Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i₂⟩)).symm
      linarith
    rw [hsum_split (pivotVec p v jMax j i₁ i₂ k)]
    by_cases hkMax : k = jMax
    · rw [hkMax]; simp_rw [pivotVec_jMax_eq]
      have hrest : ∑ i ∈ (Finset.univ.erase i₁).erase i₂,
          (if i = i₁ then 1 - v j i₂ * (p j / p jMax)
           else if i = i₂ then v j i₂ * (p j / p jMax) else v jMax i) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hii2 := (Finset.mem_erase.mp hi).1
          have hii1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [hii1, hii2, hvjMax_other i hii1]
      simp [hi_ne.symm, hrest]
    · by_cases hkj : k = j
      · rw [hkj]
        have hrest : ∑ i ∈ (Finset.univ.erase i₁).erase i₂,
            pivotVec p v jMax j i₁ i₂ j i =
            ∑ i ∈ (Finset.univ.erase i₁).erase i₂, v j i :=
          Finset.sum_congr rfl fun i hi => by
            have hii2 := (Finset.mem_erase.mp hi).1
            have hii1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            simp [pivotVec_j_eq p v hj_ne, hii1, hii2]
        rw [hrest]
        simp only [pivotVec_j_eq p v hj_ne, hi_ne.symm, ↓reduceIte, add_zero,
          ← hsum_split (v j), hv_mem.2.2.1 j]
      · have heq : pivotVec p v jMax j i₁ i₂ k = v k :=
          funext fun i => pivotVec_eq_of_ne p v hkMax (fun h => hkj h.1) (fun h => hkj h.1)
        simp only [heq]; rw [← hsum_split (v k), hv_mem.2.2.1 k]
  · rw [← fracCompletion_def, pivotVec_fc hp hs t v hj_ne hi_ne hvi₁ hvjMax_other i]
    exact fracCompletion_le_of_isScheduleLP hv_mem i

private lemma pivotVec_jMax_mem_fracJobs {n m : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 < p j)
    (v : Fin n → Fin m → ℝ) {jMax j : Fin n} (hjMax_max : p j ≤ p jMax)
    (i₁ i₂ : Fin m) (hi₂_frac : 0 < v j i₂ ∧ v j i₂ < 1) :
    jMax ∈ fracJobs (pivotVec p v jMax j i₁ i₂) := by
  rw [mem_fracJobs]
  have hε₁_pos : 0 < v j i₂ * (p j / p jMax) := mul_pos hi₂_frac.1 (div_pos (hp j) (hp jMax))
  have hε₁_lt : v j i₂ * (p j / p jMax) < 1 := lt_of_le_of_lt
    (mul_le_of_le_one_right hi₂_frac.1.le ((div_le_one (hp jMax)).mpr hjMax_max)) hi₂_frac.2
  exact ⟨i₁, by rw [pivotVec_jMax_eq]; simp; linarith, by rw [pivotVec_jMax_eq]; simp; linarith⟩

private lemma pivotVec_le_sup {n m : ℕ} (v : Fin n → Fin m → ℝ)
    {jMax j : Fin n} (hj_ne : j ≠ jMax) {i₁ i₂ : Fin m} (hi_ne : i₁ ≠ i₂) (p : Fin n → ℝ) :
    fracGraph (pivotVec p v jMax j i₁ i₂) ≤
      ((fracGraph v).deleteEdges {s(Sum.inl j, Sum.inr i₂)}) ⊔
        SimpleGraph.edge (Sum.inl j) (Sum.inr i₁) ⊔
        SimpleGraph.edge (Sum.inr i₁) (Sum.inl jMax) ⊔
        SimpleGraph.edge (Sum.inl jMax) (Sum.inr i₂) := by
  intro u v' huv
  have hadj_aux : ∀ k i, (fracGraph (pivotVec p v jMax j i₁ i₂)).Adj (Sum.inl k) (Sum.inr i) →
      (((fracGraph v).deleteEdges {s(Sum.inl j, Sum.inr i₂)}) ⊔
        SimpleGraph.edge (Sum.inl j) (Sum.inr i₁) ⊔
        SimpleGraph.edge (Sum.inr i₁) (Sum.inl jMax) ⊔
        SimpleGraph.edge (Sum.inl jMax) (Sum.inr i₂)).Adj (Sum.inl k) (Sum.inr i) := by
    intro k i hki; rw [fracGraph_adj_inl_inr] at hki
    by_cases hkMax : k = jMax
    · subst hkMax; rw [pivotVec_jMax_eq] at hki
      by_cases hi1 : i = i₁
      · subst hi1; simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      · by_cases hi2 : i = i₂
        · subst hi2; simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
        · simp only [hi1, hi2, ↓reduceIte] at hki
          simp [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, hki, hj_ne.symm]
    · by_cases hki1 : k = j ∧ i = i₁
      · rcases hki1 with ⟨rfl, rfl⟩; simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      · by_cases hki2 : k = j ∧ i = i₂
        · rcases hki2 with ⟨rfl, rfl⟩
          simp only [pivotVec_j_eq p v hj_ne, hi_ne.symm, ↓reduceIte] at hki
          linarith
        · rw [pivotVec_eq_of_ne p v hkMax hki1 hki2] at hki
          simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          refine Or.inl (Or.inl (Or.inl ⟨(fracGraph_adj_inl_inr v k i).mpr hki, fun heq => ?_⟩))
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact hki2 ⟨Sum.inl.inj h1, Sum.inr.inj h2⟩
          · cases h1
  rcases u with k | i <;> rcases v' with k' | i'
  · exact False.elim (not_fracGraph_adj_inl_inl _ k k' huv)
  · exact hadj_aux k i' huv
  · exact (hadj_aux k' i huv.symm).symm
  · exact False.elim (not_fracGraph_adj_inr_inr _ i i' huv)

private lemma pivotVec_graph_not_adj {n m : ℕ} (p : Fin n → ℝ)
    (v : Fin n → Fin m → ℝ) (hv_acyc : (fracGraph v).IsAcyclic)
    {jMax j : Fin n} (hj_ne : j ≠ jMax) (hvjMax_not_frac : jMax ∉ fracJobs v)
    {i₁ i₂ : Fin m} (hi_ne : i₁ ≠ i₂)
    (hi₂_frac : 0 < v j i₂ ∧ v j i₂ < 1)
    (hno_adj_i1 : ∀ k : Fin n, ¬ (fracGraph v).Adj (Sum.inl k) (Sum.inr i₁)) :
    let xHat := pivotVec p v jMax j i₁ i₂
    let H₀ := (fracGraph v).deleteEdges {s(Sum.inl j, Sum.inr i₂)}
    (H₀ ≤ fracGraph xHat) ∧
    (fracGraph xHat).IsAcyclic ∧
    (∀ x₁ x₂ : Fin m,
      (fracGraph xHat).Reachable (Sum.inr x₁) (Sum.inr x₂) →
      (fracGraph v).Reachable (Sum.inr x₁) (Sum.inr x₂) ∨
      (x₁ = i₁ ∧ (fracGraph v).Reachable (Sum.inl j) (Sum.inr x₂)) ∨
      (x₂ = i₁ ∧ (fracGraph v).Reachable (Sum.inl j) (Sum.inr x₁))) := by
  intro xHat H₀
  have hH₀_acyc : H₀.IsAcyclic := hv_acyc.anti (SimpleGraph.deleteEdges_le _)
  have hw_jMax : ∀ z, ¬ H₀.Adj (Sum.inl jMax) z := by
    rintro (k | i) hadj
    · exact not_fracGraph_adj_inl_inl v jMax k (SimpleGraph.deleteEdges_le _ hadj)
    · exact hvjMax_not_frac (mem_fracJobs.mpr ⟨i, (fracGraph_adj_inl_inr v jMax i).mp
        (SimpleGraph.deleteEdges_le _ hadj)⟩)
  have hw_i1 : ∀ z, ¬ H₀.Adj (Sum.inr i₁) z := by
    rintro (k | i) hadj
    · exact hno_adj_i1 k (SimpleGraph.deleteEdges_le _ hadj).symm
    · exact not_fracGraph_adj_inr_inr v i₁ i (SimpleGraph.deleteEdges_le _ hadj)
  have hadj_ji2 := (fracGraph_adj_inl_inr v j i₂).mpr hi₂_frac
  have hp_path : (SimpleGraph.Walk.cons hadj_ji2
      (SimpleGraph.Walk.nil (G := fracGraph v) (u := Sum.inr i₂))).IsPath :=
    SimpleGraph.Walk.IsPath.mk' (by simp)
  have hnreach_j_i2 : ¬ H₀.Reachable (Sum.inl j) (Sum.inr i₂) :=
    not_reachable_deleteEdges_of_path hv_acyc _ hp_path (by simp)
  let H₁ := H₀ ⊔ SimpleGraph.edge (Sum.inl j) (Sum.inr i₁)
  have hH₁_acyc := isAcyclic_sup_edge_of_isolated hH₀_acyc hw_i1 (Sum.inl j) (by simp)
  have hnreach_i1_i2 : ¬ H₁.Reachable (Sum.inr i₁) (Sum.inr i₂) := by
    rw [reachable_sup_edge_of_isolated_right hw_i1 (Sum.inl j) (Sum.inr i₂) (by simp [hi_ne.symm])]
    exact hnreach_j_i2
  have hw1_jMax : ∀ z, ¬ H₁.Adj (Sum.inl jMax) z := by
    intro z hadj; rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hadj
    rcases hadj with hadj_0 | ⟨⟨h1, _⟩ | ⟨h2, _⟩, _⟩
    · exact hw_jMax z hadj_0
    · exact hj_ne (Sum.inl.inj h1).symm
    · cases h2
  let H₂ := H₁ ⊔ SimpleGraph.edge (Sum.inr i₁) (Sum.inl jMax)
  have hH₂_acyc := isAcyclic_sup_edge_of_isolated hH₁_acyc hw1_jMax (Sum.inr i₁) (by simp)
  have hnreach_jMax_i2 : ¬ H₂.Reachable (Sum.inl jMax) (Sum.inr i₂) := by
    rw [reachable_sup_edge_of_isolated_right hw1_jMax (Sum.inr i₁) (Sum.inr i₂) (by simp)]
    exact hnreach_i1_i2
  let H₃ := H₂ ⊔ SimpleGraph.edge (Sum.inl jMax) (Sum.inr i₂)
  have hH₃_acyc : H₃.IsAcyclic := hH₂_acyc.sup_edge_of_not_reachable hnreach_jMax_i2
  have hH₀_le_xHat : H₀ ≤ fracGraph xHat := by
    intro u v' huv
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at huv
    rcases u with k | i <;> rcases v' with k' | i'
    · exact False.elim (not_fracGraph_adj_inl_inl v k k' huv.1)
    · have hkMax : k ≠ jMax := fun hk => by
        rw [hk] at huv
        exact hvjMax_not_frac (mem_fracJobs.mpr ⟨i', (fracGraph_adj_inl_inr v jMax i').mp huv.1⟩)
      have hki1 : ¬ (k = j ∧ i' = i₁) := fun ⟨h1, h2⟩ => hno_adj_i1 j (h1 ▸ h2 ▸ huv.1)
      have hki2 : ¬ (k = j ∧ i' = i₂) := fun ⟨h1, h2⟩ => huv.2 (by rw [h1, h2])
      dsimp only [xHat]; rw [fracGraph_adj_inl_inr, pivotVec_eq_of_ne p v hkMax hki1 hki2]
      exact (fracGraph_adj_inl_inr v k i').mp huv.1
    · have hkMax : k' ≠ jMax := fun hk => by
        rw [hk] at huv
        exact hvjMax_not_frac
          (mem_fracJobs.mpr ⟨i, (fracGraph_adj_inl_inr v jMax i).mp huv.1.symm⟩)
      have hki1 : ¬ (k' = j ∧ i = i₁) := fun ⟨h1, h2⟩ => hno_adj_i1 j (h1 ▸ h2 ▸ huv.1.symm)
      have hki2 : ¬ (k' = j ∧ i = i₂) := fun ⟨h1, h2⟩ => huv.2 (by rw [h1, h2, Sym2.eq_swap])
      dsimp only [xHat]; rw [fracGraph_adj_inr_inl, pivotVec_eq_of_ne p v hkMax hki1 hki2]
      exact (fracGraph_adj_inr_inl v i k').mp huv.1
    · exact False.elim (not_fracGraph_adj_inr_inr v i i' huv.1)
  have hxHat_le_H₃ : fracGraph xHat ≤ H₃ := pivotVec_le_sup v hj_ne hi_ne p
  have h_i1_iff : ∀ y : Fin m, y ≠ i₁ →
      H₁.Reachable (Sum.inr i₁) (Sum.inr y) → (fracGraph v).Reachable (Sum.inl j) (Sum.inr y) :=
    fun y hy hr =>
      ((reachable_sup_edge_of_isolated_right hw_i1 (Sum.inl j) (Sum.inr y)
        (fun h => hy (Sum.inr.inj h))).mp hr).mono (SimpleGraph.deleteEdges_le _)
  have h_ne_i1 : ∀ y₁ y₂ : Fin m, y₁ ≠ i₁ → y₂ ≠ i₁ →
      H₁.Reachable (Sum.inr y₁) (Sum.inr y₂) →
      (fracGraph v).Reachable (Sum.inr y₁) (Sum.inr y₂) := fun y₁ y₂ hy1 hy2 hr =>
    (reachable_sup_edge_ne_of_isolated hw_i1 hr (fun h => hy1 (Sum.inr.inj h))
      (fun h => hy2 (Sum.inr.inj h))).mono (SimpleGraph.deleteEdges_le _)
  have h_from_i2 : ∀ y : Fin m, H₁.Reachable (Sum.inr i₂) (Sum.inr y) →
      (fracGraph v).Reachable (Sum.inl j) (Sum.inr y) := fun y hr => by
    have hy : y ≠ i₁ := fun h => hnreach_i1_i2 (h ▸ hr).symm
    exact (SimpleGraph.Adj.reachable hadj_ji2).trans (h_ne_i1 i₂ y hi_ne.symm hy hr)
  refine ⟨hH₀_le_xHat, hH₃_acyc.anti hxHat_le_H₃, fun x₁ x₂ hreach => ?_⟩
  rcases reachable_sup_two_edges_of_isolated hw1_jMax (by simp) (by simp) (by simp) (by simp)
      (hreach.mono hxHat_le_H₃) with h_dir | ⟨hA, hB⟩ | ⟨hA, hB⟩
  · by_cases hx1 : x₁ = i₁
    · by_cases hx2 : x₂ = i₁
      · exact Or.inl (hx1 ▸ hx2 ▸ SimpleGraph.Reachable.refl _)
      · exact Or.inr (Or.inl ⟨hx1, h_i1_iff x₂ hx2 (hx1 ▸ h_dir)⟩)
    · by_cases hx2 : x₂ = i₁
      · exact Or.inr (Or.inr ⟨hx2, h_i1_iff x₁ hx1 (hx2 ▸ h_dir).symm⟩)
      · exact Or.inl (h_ne_i1 x₁ x₂ hx1 hx2 h_dir)
  · by_cases hx1 : x₁ = i₁
    · exact Or.inr (Or.inl ⟨hx1, h_from_i2 x₂ hB⟩)
    · exact Or.inl ((h_i1_iff x₁ hx1 hA.symm).symm.trans (h_from_i2 x₂ hB))
  · by_cases hx2 : x₂ = i₁
    · exact Or.inr (Or.inr ⟨hx2, h_from_i2 x₁ hA.symm⟩)
    · exact Or.inl ((h_from_i2 x₁ hA.symm).symm.trans (h_i1_iff x₂ hx2 hB))

private lemma walk_transfer_deleteEdges {V : Type*} {G H : SimpleGraph V} {e : Sym2 V}
    (hGH : G.deleteEdges {e} ≤ H) :
    ∀ {u v : V} (q : G.Walk u v), e ∉ q.edges → ∃ q' : H.Walk u v, q'.support = q.support
  | _, _, .nil, _ => ⟨.nil, rfl⟩
  | a, _, @SimpleGraph.Walk.cons _ _ _ b _ hadj r, he => by
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at he
    obtain ⟨r', hr'⟩ := walk_transfer_deleteEdges hGH r he.2
    have hadj' : H.Adj a b :=
      hGH (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, fun h => he.1 (by simp_all)⟩)
    exact ⟨.cons hadj' r', by simp [hr']⟩

private lemma pivot_step_no_two_slack {pruned : Bool} {n m : ℕ}
    {p : Fin n → ℝ} (hp : ∀ j, 0 < p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    {t : Fin m → ℝ} {T' : ℝ}
    {jMax : Fin n} (hjMax_max : ∀ j, p j ≤ p jMax)
    (hjMax_allowed : pruned = true → ∀ i, uniformMatrix p s jMax i ≤ T')
    (v : Fin n → Fin m → ℝ)
    (hv : v ∈ Set.extremePoints ℝ { y | IsScheduleLP pruned (uniformMatrix p s) t T' y })
    (i₁ : Fin m) (hvi₁ : v jMax i₁ = 1)
    (j : Fin n)
    (i₂ : Fin m) (hi₂_frac : 0 < v j i₂ ∧ v j i₂ < 1) (hi_ne : i₁ ≠ i₂)
    (hcase : (fracGraph v).Adj (Sum.inl j) (Sum.inr i₁) ∨
      ((∀ k : Fin n, ¬ (fracGraph v).Adj (Sum.inl k) (Sum.inr i₁)) ∧
        ¬ (fracCompletion (uniformMatrix p s) t v i₁ < T' ∧
          ∃ i₃ : Fin m, fracCompletion (uniformMatrix p s) t v i₃ < T' ∧
            (fracGraph v).Reachable (Sum.inl j) (Sum.inr i₃)))) :
    ∃ xHat ∈ Set.extremePoints ℝ { y | IsScheduleLP pruned (uniformMatrix p s) t T' y },
      jMax ∈ fracJobs xHat := by
  classical
  have hv_mem := extremePoints_subset hv
  obtain ⟨hv_acyc, hv_reach⟩ := (mem_extremePoints_uniform_iff_reachable hp hs hv_mem).mp hv
  have hj_ne : j ≠ jMax := by
    intro hj_eq; rw [hj_eq] at hi₂_frac
    linarith [add_le_sum_pair (v jMax) (hv_mem.1 jMax) hi_ne, hv_mem.2.2.1 jMax]
  have hvjMax_other : ∀ i : Fin m, i ≠ i₁ → v jMax i = 0 := fun i hnei =>
    eq_zero_of_eq_one (v jMax) (hv_mem.1 jMax) (hv_mem.2.2.1 jMax) hvi₁ hnei
  have hvjMax_not_frac := not_mem_fracJobs_of_eq_one v hv_mem.1 hv_mem.2.2.1 hvi₁
  let xHat := pivotVec p v jMax j i₁ i₂
  have hxHat_mem := pivotVec_mem hp hs hjMax_max hjMax_allowed hv_mem hj_ne hi_ne hvi₁
    hvjMax_other hi₂_frac
  refine ⟨xHat, ?_, pivotVec_jMax_mem_fracJobs hp v (hjMax_max j) i₁ i₂ hi₂_frac⟩
  rw [mem_extremePoints_uniform_iff_reachable hp hs hxHat_mem]
  rcases hcase with hadj1 | ⟨hno_adj_i1, hno_two⟩
  · have hadj2 := (fracGraph_adj_inl_inr v j i₂).mpr hi₂_frac
    have hle : fracGraph xHat ≤
        ((fracGraph v).deleteEdges {s(Sum.inl j, Sum.inr i₂)}) ⊔
          SimpleGraph.edge (Sum.inr i₁) (Sum.inl jMax) ⊔
          SimpleGraph.edge (Sum.inl jMax) (Sum.inr i₂) := by
      refine (pivotVec_le_sup v hj_ne hi_ne p).trans ?_
      intro a b hab
      simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj, SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff] at hab ⊢
      rcases hab with ((hdel | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩) | h2) | h3
      · exact Or.inl (Or.inl hdel)
      · exact Or.inl (Or.inl ⟨hadj1, by simp [hi_ne]⟩)
      · exact Or.inl (Or.inl ⟨hadj1.symm, by simp [hi_ne]⟩)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    have hw0 : ∀ z, ¬ (fracGraph v).Adj (Sum.inl jMax) z := by
      rintro (k | i) hadj_v
      · exact not_fracGraph_adj_inl_inl v jMax k hadj_v
      · exact hvjMax_not_frac (mem_fracJobs.mpr ⟨i, (fracGraph_adj_inl_inr v jMax i).mp hadj_v⟩)
    have h12 : (fracGraph v).Reachable (Sum.inr i₁) (Sum.inr i₂) :=
      (SimpleGraph.Adj.reachable hadj1.symm).trans (SimpleGraph.Adj.reachable hadj2)
    let q12 : (fracGraph v).Walk (Sum.inr i₁) (Sum.inr i₂) :=
      SimpleGraph.Walk.cons hadj1.symm (SimpleGraph.Walk.cons hadj2
        (SimpleGraph.Walk.nil (G := fracGraph v) (u := Sum.inr i₂)))
    have hq12_path : q12.IsPath := SimpleGraph.Walk.IsPath.mk' (by simp [q12, hi_ne])
    have hw0_del : ∀ z, ¬ ((fracGraph v).deleteEdges {s(Sum.inl j, Sum.inr i₂)}).Adj
        (Sum.inl jMax) z := fun z hadj => hw0 z (SimpleGraph.deleteEdges_le _ hadj)
    refine ⟨(hv_acyc.anti (SimpleGraph.deleteEdges_le _) |>.sup_edge_of_not_reachable
      (not_reachable_of_isolated hw0_del (by simp)) |>.sup_edge_of_not_reachable (by
        rw [reachable_sup_edge_of_isolated_right hw0_del (Sum.inr i₁) (Sum.inr i₂) (by simp)]
        exact not_reachable_deleteEdges_of_path hv_acyc q12 hq12_path (by simp [q12]))).anti hle,
      fun x₁ x₂ hx₁ hx₂ hreach => ?_⟩
    rw [pivotVec_fc hp hs t v hj_ne hi_ne hvi₁ hvjMax_other x₁] at hx₁
    rw [pivotVec_fc hp hs t v hj_ne hi_ne hvi₁ hvjMax_other x₂] at hx₂
    have hle' : ((fracGraph v).deleteEdges {s(Sum.inl j, Sum.inr i₂)}) ⊔
        SimpleGraph.edge (Sum.inr i₁) (Sum.inl jMax) ⊔
        SimpleGraph.edge (Sum.inl jMax) (Sum.inr i₂) ≤
        (fracGraph v) ⊔ SimpleGraph.edge (Sum.inr i₁) (Sum.inl jMax) ⊔
        SimpleGraph.edge (Sum.inl jMax) (Sum.inr i₂) :=
      sup_le (sup_le ((SimpleGraph.deleteEdges_le _).trans (le_sup_left.trans le_sup_left))
        (le_sup_right.trans le_sup_left)) le_sup_right
    rcases reachable_sup_two_edges_of_isolated hw0 (by simp) (by simp) (by simp) (by simp)
        (hreach.mono (hle.trans hle')) with h | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact hv_reach x₁ x₂ hx₁ hx₂ h
    · exact hv_reach x₁ x₂ hx₁ hx₂ (hA.trans (h12.trans hB))
    · exact hv_reach x₁ x₂ hx₁ hx₂ (hA.trans (h12.symm.trans hB))
  · obtain ⟨_, hacyc_xHat, hreach_xHat⟩ := pivotVec_graph_not_adj p v hv_acyc
      hj_ne hvjMax_not_frac hi_ne hi₂_frac hno_adj_i1
    refine ⟨hacyc_xHat, fun x₁ x₂ hx₁ hx₂ hreach => ?_⟩
    rw [pivotVec_fc hp hs t v hj_ne hi_ne hvi₁ hvjMax_other x₁] at hx₁
    rw [pivotVec_fc hp hs t v hj_ne hi_ne hvi₁ hvjMax_other x₂] at hx₂
    rcases hreach_xHat x₁ x₂ hreach with hv_r | ⟨rfl, hr⟩ | ⟨rfl, hr⟩
    · exact hv_reach x₁ x₂ hx₁ hx₂ hv_r
    · exact False.elim (hno_two ⟨hx₁, x₂, hx₂, hr⟩)
    · exact False.elim (hno_two ⟨hx₂, x₁, hx₁, hr⟩)

private lemma exists_extremePoint_longest_frac_aux {pruned : Bool} {n m : ℕ}
    {p : Fin n → ℝ} (hp : ∀ j, 0 < p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    {t : Fin m → ℝ} {T' : ℝ}
    {jMax : Fin n} (hjMax_max : ∀ j, p j ≤ p jMax)
    (hjMax_allowed : pruned = true → ∀ i, uniformMatrix p s jMax i ≤ T')
    {xStar : Fin n → Fin m → ℝ}
    (hxStar : xStar ∈ Set.extremePoints ℝ { y | IsScheduleLP pruned (uniformMatrix p s) t T' y })
    (hfrac : (fracJobs xStar).Nonempty) :
    ∃ xHat ∈ Set.extremePoints ℝ { y | IsScheduleLP pruned (uniformMatrix p s) t T' y },
      jMax ∈ fracJobs xHat := by
  classical
  by_cases hjMax_frac : jMax ∈ fracJobs xStar
  · exact ⟨xStar, hxStar, hjMax_frac⟩
  have hxStar_mem := extremePoints_subset hxStar
  obtain ⟨i₁, hi₁_val, _⟩ := exists_unique_one_of_not_mem_fracJobs_lp hxStar_mem hjMax_frac
  obtain ⟨hxStar_acyc, hxStar_reach⟩ :=
    (mem_extremePoints_uniform_iff_reachable hp hs hxStar_mem).mp hxStar
  by_cases h_adj_i1 : ∃ j ∈ fracJobs xStar, (fracGraph xStar).Adj (Sum.inl j) (Sum.inr i₁)
  · obtain ⟨j, hj, hadj1⟩ := h_adj_i1
    obtain ⟨i₂, hi₂_mem, hi_ne⟩ :=
      exists_ne_mem_of_one_lt_card (two_le_card_fracNeighbors_lp hxStar_mem hj) i₁
    exact pivot_step_no_two_slack hp hs hjMax_max hjMax_allowed xStar hxStar i₁ hi₁_val j i₂
      (mem_fracNeighbors.mp hi₂_mem) hi_ne.symm (Or.inl hadj1)
  · push Not at h_adj_i1
    have hno_adj_i1 : ∀ k : Fin n, ¬ (fracGraph xStar).Adj (Sum.inl k) (Sum.inr i₁) :=
      fun k hadj => h_adj_i1 k
        (mem_fracJobs.mpr ⟨i₁, (fracGraph_adj_inl_inr xStar k i₁).mp hadj⟩) hadj
    obtain ⟨j, hj⟩ := hfrac
    have hcard := two_le_card_fracNeighbors_lp hxStar_mem hj
    by_cases htwo : fracCompletion (uniformMatrix p s) t xStar i₁ < T' ∧
        ∃ i₃ : Fin m, fracCompletion (uniformMatrix p s) t xStar i₃ < T' ∧
          (fracGraph xStar).Reachable (Sum.inl j) (Sum.inr i₃)
    · rcases htwo with ⟨hi₁_slack, i₃, hi₃_slack, hreach_j⟩
      obtain ⟨i₂, hi₂_mem, hi₂_ne_i₃⟩ := exists_ne_mem_of_one_lt_card hcard i₃
      have hi₂_frac := mem_fracNeighbors.mp hi₂_mem
      have hadj_ji2 := (fracGraph_adj_inl_inr xStar j i₂).mpr hi₂_frac
      have hi₁_ne_i₂ : i₁ ≠ i₂ := fun h => hno_adj_i1 j (h ▸ hadj_ji2)
      have hi₁_ne_i₃ : i₁ ≠ i₃ := by
        intro h13; obtain ⟨q⟩ := hreach_j
        rcases walk_eq_or_adj_end q with heq | ⟨b, hadj⟩
        · cases heq
        · rcases b with k | i
          · exact hno_adj_i1 k (h13 ▸ hadj)
          · exact not_fracGraph_adj_inr_inr xStar i i₃ (h13 ▸ hadj)
      have hi₂_tight : fracCompletion (uniformMatrix p s) t xStar i₂ = T' := by
        by_contra hne_T
        exact hi₂_ne_i₃ (hxStar_reach i₂ i₃
          (lt_of_le_of_ne (fracCompletion_le_of_isScheduleLP hxStar_mem i₂) hne_T) hi₃_slack
          ((SimpleGraph.Adj.reachable hadj_ji2.symm).trans hreach_j))
      have hj_ne : j ≠ jMax := fun h => hjMax_frac (h ▸ hj)
      have hxStar_jMax_other : ∀ i : Fin m, i ≠ i₁ → xStar jMax i = 0 := fun i hnei =>
        eq_zero_of_eq_one (xStar jMax) (hxStar_mem.1 jMax) (hxStar_mem.2.2.1 jMax) hi₁_val hnei
      let xHat := pivotVec p xStar jMax j i₁ i₂
      have hxHat_mem := pivotVec_mem hp hs hjMax_max hjMax_allowed hxStar_mem hj_ne hi₁_ne_i₂
        hi₁_val hxStar_jMax_other hi₂_frac
      obtain ⟨hH₀_le, hxHat_acyc, hreach_xHat⟩ := pivotVec_graph_not_adj p xStar
        hxStar_acyc hj_ne hjMax_frac hi₁_ne_i₂ hi₂_frac hno_adj_i1
      have hxHat_uniq_slack : ∀ x₁ x₂ : Fin m,
          fracCompletion (uniformMatrix p s) t xHat x₁ < T' →
          fracCompletion (uniformMatrix p s) t xHat x₂ < T' →
          (fracGraph xHat).Reachable (Sum.inr x₁) (Sum.inr x₂) →
          x₁ = x₂ ∨ (x₁ = i₁ ∧ x₂ = i₃) ∨ (x₁ = i₃ ∧ x₂ = i₁) := by
        intro x₁ x₂ hx₁ hx₂ hreach
        rw [pivotVec_fc hp hs t xStar hj_ne hi₁_ne_i₂ hi₁_val hxStar_jMax_other x₁] at hx₁
        rw [pivotVec_fc hp hs t xStar hj_ne hi₁_ne_i₂ hi₁_val hxStar_jMax_other x₂] at hx₂
        rcases hreach_xHat x₁ x₂ hreach with hv_r | ⟨rfl, hr⟩ | ⟨rfl, hr⟩
        · exact Or.inl (hxStar_reach x₁ x₂ hx₁ hx₂ hv_r)
        · exact Or.inr (Or.inl ⟨rfl, hxStar_reach x₂ i₃ hx₂ hi₃_slack (hr.symm.trans hreach_j)⟩)
        · exact Or.inr (Or.inr ⟨hxStar_reach x₁ i₃ hx₁ hi₃_slack (hr.symm.trans hreach_j), rfl⟩)
      have hi1_slack_xHat : fracCompletion (uniformMatrix p s) t xHat i₁ < T' := by
        rw [pivotVec_fc hp hs t xStar hj_ne hi₁_ne_i₂ hi₁_val hxStar_jMax_other i₁]; exact hi₁_slack
      have hi3_slack_xHat : fracCompletion (uniformMatrix p s) t xHat i₃ < T' := by
        rw [pivotVec_fc hp hs t xStar hj_ne hi₁_ne_i₂ hi₁_val hxStar_jMax_other i₃]; exact hi₃_slack
      have hε₁_pos : 0 < xStar j i₂ * (p j / p jMax) :=
        mul_pos hi₂_frac.1 (div_pos (hp j) (hp jMax))
      have hε₁_lt : xStar j i₂ * (p j / p jMax) < 1 := lt_of_le_of_lt
        (mul_le_of_le_one_right hi₂_frac.1.le ((div_le_one (hp jMax)).mpr (hjMax_max j)))
        hi₂_frac.2
      have hadj_xHat_i1_jMax : (fracGraph xHat).Adj (Sum.inr i₁) (Sum.inl jMax) := by
        rw [fracGraph_adj_inr_inl]; dsimp only [xHat]; rw [pivotVec_jMax_eq]
        simp; constructor <;> linarith
      have hadj_xHat_jMax_i2 : (fracGraph xHat).Adj (Sum.inl jMax) (Sum.inr i₂) := by
        rw [fracGraph_adj_inl_inr]; dsimp only [xHat]; rw [pivotVec_jMax_eq]
        simp [hi₁_ne_i₂.symm, hε₁_pos, hε₁_lt]
      have hxStar_ji1 : xStar j i₁ = 0 := by_contra fun hnz => hno_adj_i1 j
        ((fracGraph_adj_inl_inr xStar j i₁).mpr ⟨lt_of_le_of_ne (hxStar_mem.1 j i₁) (Ne.symm hnz),
          by linarith [add_le_sum_pair (xStar j) (hxStar_mem.1 j) hi₁_ne_i₂,
            hxStar_mem.2.2.1 j]⟩)
      have hadj_xHat_i1_j : (fracGraph xHat).Adj (Sum.inr i₁) (Sum.inl j) := by
        rw [fracGraph_adj_inr_inl]; dsimp only [xHat]; rw [pivotVec_j_eq p xStar hj_ne]
        simp [hxStar_ji1, hi₂_frac.1, hi₂_frac.2]
      have hno_adj_xStar_jMax : ∀ z, ¬ (fracGraph xStar).Adj z (Sum.inl jMax) := by
        rintro (k | i) hadj
        · exact not_fracGraph_adj_inl_inl xStar k jMax hadj
        · exact hjMax_frac
            (mem_fracJobs.mpr ⟨i, (fracGraph_adj_inl_inr xStar jMax i).mp hadj.symm⟩)
      have hno_adj_xStar_i1 : ∀ z, ¬ (fracGraph xStar).Adj z (Sum.inr i₁) := by
        rintro (k | i) hadj
        · exact hno_adj_i1 k hadj
        · exact not_fracGraph_adj_inr_inr xStar i i₁ hadj
      obtain ⟨Q, hQ_path⟩ := hreach_j.exists_isPath
      let e_del : Sym2 (Fin n ⊕ Fin m) := s(Sum.inl j, Sum.inr i₂)
      by_cases he_in_Q : e_del ∈ Q.edges
      · cases Q with
        | @cons _ w _ hadj_w q' =>
          have hw_eq : w = Sum.inr i₂ := by
            by_contra hw_ne
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he_in_Q
            rcases he_in_Q with heq | he_q'
            · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact hw_ne h2.symm
              · cases h2
            · have hin : Sum.inl j ∈ q'.support :=
                SimpleGraph.Walk.mem_support_iff_exists_mem_edges.mpr
                  (Or.inr ⟨e_del, he_q', by simp [e_del]⟩)
              have hnodup := hQ_path.support_nodup; rw [SimpleGraph.Walk.support_cons] at hnodup
              exact (List.nodup_cons.mp hnodup).1 hin
          subst hw_eq
          have hq'_nodup : q'.support.Nodup := (List.nodup_cons.mp hQ_path.support_nodup).2
          have hj_not_q' : Sum.inl j ∉ q'.support := (List.nodup_cons.mp hQ_path.support_nodup).1
          have he_not_q' : e_del ∉ q'.edges := fun hin => hj_not_q'
            (SimpleGraph.Walk.mem_support_iff_exists_mem_edges.mpr
              (Or.inr ⟨e_del, hin, by simp [e_del]⟩))
          obtain ⟨q'_xHat, hq'_supp⟩ := walk_transfer_deleteEdges hH₀_le q' he_not_q'
          have hjMax_not_q' : Sum.inl jMax ∉ q'.support :=
            not_mem_support_of_no_adj hno_adj_xStar_jMax q' (by simp)
          let R_walk : (fracGraph xHat).Walk (Sum.inr i₁) (Sum.inr i₃) :=
            SimpleGraph.Walk.cons hadj_xHat_i1_jMax
              (SimpleGraph.Walk.cons hadj_xHat_jMax_i2 q'_xHat)
          have hR_path : R_walk.IsPath := by
            apply SimpleGraph.Walk.IsPath.mk'
            rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, hq'_supp,
              List.nodup_cons, List.nodup_cons]
            refine ⟨fun hin => ?_, ⟨hjMax_not_q', hq'_nodup⟩⟩
            rcases List.mem_cons.mp hin with heq | hin'
            · cases heq
            · exact not_mem_support_of_no_adj hno_adj_xStar_i1 q'
                (fun h => hi₁_ne_i₂ (Sum.inr.inj h).symm) hin'
          obtain ⟨y, hy_ext, θ, hθ_pos, hy_untouched, hy_coords, hy_fc⟩ :=
            exists_extremePoint_of_two_slack_path hp hs hxHat_mem hxHat_acyc hi₁_ne_i₃
              hi1_slack_xHat hi3_slack_xHat ⟨R_walk, hR_path⟩ hxHat_uniq_slack
          by_cases hjMax_y : jMax ∈ fracJobs y
          · exact ⟨y, hy_ext, hjMax_y⟩
          · have hy_mem := extremePoints_subset hy_ext
            obtain ⟨i_y, hyi_y, _⟩ := exists_unique_one_of_not_mem_fracJobs_lp hy_mem hjMax_y
            have hy_jMax_i1_lt : y jMax i₁ < 1 := by
              rw [hy_coords jMax i₁]
              have hq0 := walkFlow_eq_zero_of_notMem_support q'_xHat i₁ (hq'_supp ▸ hjMax_not_q')
              have hwf : walkFlow R_walk jMax i₁ = -1 := by
                simp [R_walk, hq0, hi₁_ne_i₂.symm]
              rw [hwf]
              have hpos_div : 0 < 1 / p jMax := div_pos zero_lt_one (hp jMax)
              have hxHat_lt : xHat jMax i₁ < 1 := by
                dsimp only [xHat]; rw [pivotVec_jMax_eq]; simp; linarith
              nlinarith
            have hy_jMax_other : ∀ i : Fin m, i ≠ i₁ → i ≠ i₂ → y jMax i = 0 := by
              intro i h1 h2; rw [hy_coords jMax i]
              have hq0 := walkFlow_eq_zero_of_notMem_support q'_xHat i (hq'_supp ▸ hjMax_not_q')
              have hwf : walkFlow R_walk jMax i = 0 := by
                simp [R_walk, hq0, h1.symm, h2.symm]
              dsimp only [xHat]; rw [pivotVec_jMax_eq]; simp only [h1, h2, ↓reduceIte]
              rw [hxStar_jMax_other i h1, hwf]; ring
            have hi_y_eq : i_y = i₂ := by
              by_contra hne2
              by_cases hne1 : i_y = i₁
              · rw [hne1] at hyi_y; linarith
              · linarith [hy_jMax_other i_y hne1 hne2]
            rw [hi_y_eq] at hyi_y
            have hj_y : j ∈ fracJobs y := by
              have hj_not_R : Sum.inl j ∉ R_walk.support := by
                rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, hq'_supp]
                simp [hj_not_q', hj_ne]
              rw [mem_fracJobs, hy_untouched j hj_not_R, ← mem_fracJobs, mem_fracJobs]
              refine ⟨i₁, ?_, ?_⟩
              · rw [pivotVec_j_eq p xStar hj_ne]; simp; linarith [hxStar_mem.1 j i₁, hi₂_frac.1]
              · rw [pivotVec_j_eq p xStar hj_ne]; simp; linarith
            have hy_fc_i2 : fracCompletion (uniformMatrix p s) t y i₂ = T' := by
              rw [hy_fc i₂ hi₁_ne_i₂.symm hi₂_ne_i₃,
                pivotVec_fc hp hs t xStar hj_ne hi₁_ne_i₂ hi₁_val hxStar_jMax_other i₂,
                hi₂_tight]
            by_cases h_adj_i2 : ∃ k ∈ fracJobs y, (fracGraph y).Adj (Sum.inl k) (Sum.inr i₂)
            · obtain ⟨k, hk, hadj_k⟩ := h_adj_i2
              obtain ⟨i_y2, hi_y2_frac, hi2_ne_iy2⟩ := exists_ne_mem_of_one_lt_card
                (two_le_card_fracNeighbors_lp hy_mem hk) i₂
              exact pivot_step_no_two_slack hp hs hjMax_max hjMax_allowed y hy_ext i₂ hyi_y k
                i_y2 (mem_fracNeighbors.mp hi_y2_frac) hi2_ne_iy2.symm (Or.inl hadj_k)
            · push Not at h_adj_i2
              have hno_adj_y_i2 : ∀ k : Fin n, ¬ (fracGraph y).Adj (Sum.inl k) (Sum.inr i₂) :=
                fun k hadj => h_adj_i2 k
                  (mem_fracJobs.mpr ⟨i₂, (fracGraph_adj_inl_inr y k i₂).mp hadj⟩) hadj
              obtain ⟨i_y2, hi_y2_frac, hi2_ne_iy2⟩ := exists_ne_mem_of_one_lt_card
                (two_le_card_fracNeighbors_lp hy_mem hj_y) i₂
              exact pivot_step_no_two_slack hp hs hjMax_max hjMax_allowed y hy_ext i₂ hyi_y j
                i_y2 (mem_fracNeighbors.mp hi_y2_frac) hi2_ne_iy2.symm
                (Or.inr ⟨hno_adj_y_i2, fun ⟨h2_sl, _⟩ => by linarith⟩)
      · obtain ⟨Q_xHat, hQ_supp⟩ := walk_transfer_deleteEdges hH₀_le Q he_in_Q
        let R_walk : (fracGraph xHat).Walk (Sum.inr i₁) (Sum.inr i₃) :=
          SimpleGraph.Walk.cons hadj_xHat_i1_j Q_xHat
        have hR_path : R_walk.IsPath := by
          apply SimpleGraph.Walk.IsPath.mk'
          rw [SimpleGraph.Walk.support_cons, hQ_supp, List.nodup_cons]
          exact ⟨not_mem_support_of_no_adj hno_adj_xStar_i1 Q (by simp), hQ_path.support_nodup⟩
        have hjMax_not_R : Sum.inl jMax ∉ R_walk.support := by
          rw [SimpleGraph.Walk.support_cons, hQ_supp, List.mem_cons]
          rintro (heq | hin)
          · cases heq
          · exact not_mem_support_of_no_adj hno_adj_xStar_jMax Q
              (fun h => hj_ne (Sum.inl.inj h)) hin
        obtain ⟨y, hy_ext, _, _, hy_untouched, _, _⟩ :=
          exists_extremePoint_of_two_slack_path hp hs hxHat_mem hxHat_acyc hi₁_ne_i₃
            hi1_slack_xHat hi3_slack_xHat ⟨R_walk, hR_path⟩ hxHat_uniq_slack
        refine ⟨y, hy_ext, ?_⟩
        rw [mem_fracJobs, hy_untouched jMax hjMax_not_R, ← mem_fracJobs]
        exact pivotVec_jMax_mem_fracJobs hp xStar (hjMax_max j) i₁ i₂ hi₂_frac
    · obtain ⟨i₂, hi₂_mem, hi_ne⟩ := exists_ne_mem_of_one_lt_card hcard i₁
      exact pivot_step_no_two_slack hp hs hjMax_max hjMax_allowed xStar hxStar i₁ hi₁_val j i₂
        (mem_fracNeighbors.mp hi₂_mem) hi_ne.symm (Or.inr ⟨hno_adj_i1, htwo⟩)

/-! ### Repaired Longest-Fractional-Job Pivot Theorems -/

/-- Repaired longest-fractional-job pivot theorem for the parametric pruning polyhedron on uniform
parallel machines: if a longest job `jMax` (`∀ j, p j ≤ p jMax`) is allowed on every machine
(`∀ i, uniformMatrix p s jMax i ≤ T'`) and `xStar` is an extreme point of
`partialLPMS (uniformMatrix p s) t T'` with at least one fractional job, then there exists an
extreme point `xHat` of `partialLPMS (uniformMatrix p s) t T'` in which `jMax` is fractional. -/
theorem exists_extremePoint_longest_frac_of_allowed {n m : ℕ}
    {p : Fin n → ℝ} (hp : ∀ j, 0 < p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    {t : Fin m → ℝ} {T' : ℝ}
    {jMax : Fin n} (hjMax_max : ∀ j, p j ≤ p jMax)
    (hjMax_allowed : ∀ i, uniformMatrix p s jMax i ≤ T')
    {xStar : Fin n → Fin m → ℝ}
    (hxStar : xStar ∈ Set.extremePoints ℝ (partialLPMS (uniformMatrix p s) t T'))
    (hfrac : (fracJobs xStar).Nonempty) :
    ∃ xHat ∈ Set.extremePoints ℝ (partialLPMS (uniformMatrix p s) t T'),
      jMax ∈ fracJobs xHat := by
  have hxStar' :
      xStar ∈ Set.extremePoints ℝ { y | IsScheduleLP true (uniformMatrix p s) t T' y } := by
    rwa [setOf_isScheduleLP_true]
  obtain ⟨xHat, hxHat, hjMax⟩ := exists_extremePoint_longest_frac_aux (pruned := true) hp hs
    hjMax_max (fun _ => hjMax_allowed) hxStar' hfrac
  rw [setOf_isScheduleLP_true] at hxHat
  exact ⟨xHat, hxHat, hjMax⟩

/-- Identical-machine corollary of the longest-fractional-job pivot theorem: when all machines have
equal speed (`∀ i₁ i₂, s i₁ = s i₂`), any extreme point `xStar` of
`partialLPMS (uniformMatrix p s) t T'` having at least one fractional job can be replaced by an
extreme point `xHat` of the same polyhedron in which a longest job `jMax` is fractional. -/
theorem exists_extremePoint_longest_frac_identical {n m : ℕ}
    {p : Fin n → ℝ} (hp : ∀ j, 0 < p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (hs_const : ∀ i₁ i₂, s i₁ = s i₂)
    {t : Fin m → ℝ} {T' : ℝ}
    {jMax : Fin n} (hjMax_max : ∀ j, p j ≤ p jMax)
    {xStar : Fin n → Fin m → ℝ}
    (hxStar : xStar ∈ Set.extremePoints ℝ (partialLPMS (uniformMatrix p s) t T'))
    (hfrac : (fracJobs xStar).Nonempty) :
    ∃ xHat ∈ Set.extremePoints ℝ (partialLPMS (uniformMatrix p s) t T'),
      jMax ∈ fracJobs xHat := by
  have hxStar_mem := (mem_partialLPMS.mp (extremePoints_subset hxStar))
  have hex_pos : ∃ i₀ : Fin m, 0 < xStar jMax i₀ := by
    by_contra! hall
    have hsum_le : ∑ i : Fin m, xStar jMax i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
    linarith [hxStar_mem.2.2.1 jMax]
  obtain ⟨i₀, hi₀⟩ := hex_pos
  have hi₀_le : uniformMatrix p s jMax i₀ ≤ T' := by
    by_contra! hgt
    have hx0 := hxStar_mem.2.1 jMax i₀ hgt
    linarith
  have hjMax_allowed : ∀ i : Fin m, uniformMatrix p s jMax i ≤ T' := by
    intro i
    have heq : uniformMatrix p s jMax i = uniformMatrix p s jMax i₀ := by
      simp only [uniformMatrix_apply, hs_const i i₀]
    linarith
  exact exists_extremePoint_longest_frac_of_allowed hp hs hjMax_max hjMax_allowed hxStar hfrac

/-- Unpruned uniform LP corollary of the longest-fractional-job pivot theorem: in
`unprunedLPMS (uniformMatrix p s) t T'`, any extreme point `xStar` having at least one fractional
job can be replaced by an extreme point `xHat` of the same polyhedron in which a longest job
`jMax` is fractional, without requiring `jMax` to fit within `T'` on every machine. -/
theorem exists_extremePoint_longest_frac_unpruned {n m : ℕ}
    {p : Fin n → ℝ} (hp : ∀ j, 0 < p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    {t : Fin m → ℝ} {T' : ℝ}
    {jMax : Fin n} (hjMax_max : ∀ j, p j ≤ p jMax)
    {xStar : Fin n → Fin m → ℝ}
    (hxStar : xStar ∈ Set.extremePoints ℝ (unprunedLPMS (uniformMatrix p s) t T'))
    (hfrac : (fracJobs xStar).Nonempty) :
    ∃ xHat ∈ Set.extremePoints ℝ (unprunedLPMS (uniformMatrix p s) t T'),
      jMax ∈ fracJobs xHat := by
  have hxStar' :
      xStar ∈ Set.extremePoints ℝ { y | IsScheduleLP false (uniformMatrix p s) t T' y } := by
    rwa [setOf_isScheduleLP_false]
  obtain ⟨xHat, hxHat, hjMax⟩ := exists_extremePoint_longest_frac_aux (pruned := false) hp hs
    hjMax_max (fun h => Bool.noConfusion h) hxStar' hfrac
  rw [setOf_isScheduleLP_false] at hxHat
  exact ⟨xHat, hxHat, hjMax⟩

end Papers.arxiv_2504_15885
