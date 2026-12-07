module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Jinia Ghosh,
   "Boxicity and Cubicity of Divisor Graphs and Power Graphs", arXiv:2501.16233 (v2),
   https://arxiv.org/abs/2501.16233. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16233.Boxicity
public import Papers.arxiv_2501_16233.ProductGraphs

/-!
# Upper Bounds on Boxicity and Cubicity of $\mathrm{TCC}(m_1, \dots, m_d)$

This module formalizes Section 3 and the upper-bound theorems of L. Sunil Chandran and Jinia Ghosh,
*"Boxicity and Cubicity of Divisor Graphs and Power Graphs"*
([arXiv:2501.16233v2](https://arxiv.org/abs/2501.16233)), establishing upper bounds on the
cubicity and boxicity of $\mathrm{TCC}(m_1, \dots, m_d)$ and $\mathrm{TC}(H_d)$:

1. Base cases $d \le 1$: $\mathrm{box}(\mathrm{TCC}(m)) = \mathrm{cub}(\mathrm{TCC}(m)) = 0$;
2. Type 1 lifted unit interval supergraphs and Type 2 constant-length threshold unit interval
   supergraphs on the product poset decomposing $\mathrm{TCC}(a_1, \dots, a_s)$, yielding the
   inductive bound $\mathrm{cub}(\mathrm{TCC}(a_1, \dots, a_s)) \le
   \mathrm{cub}(\mathrm{TCC}(a_1, \dots, a_{s-1})) + a_s$ (handling both $S > 0$ and the generalized
   $S = 0$ case where $a_i \in \mathbb{N}$ may vanish);
3. The tail-sum bound $\mathrm{cub}(\mathrm{TCC}(a_1, \dots, a_s)) \le \sum_{i=2}^s a_i$,
   coordinate reversal yielding $\mathrm{box}(\mathrm{TCC}(m_1, \dots, m_d)) \le
   \mathrm{cub}(\mathrm{TCC}(m_1, \dots, m_d)) \le \sum_{i=1}^{d-1} m_i$ for arbitrary (not
   necessarily monotone) $m : \mathrm{Fin}\,d \to \mathbb{N}$, and the hypercube specialization
   $\mathrm{box}(\mathrm{TC}(H_d)) \le \mathrm{cub}(\mathrm{TC}(H_d)) \le d - 1$;
4. Exact cubicity of $\overline{K_3}$ (`1`) versus the claw $K_{1,3} = \overline{K_3} \vee K_1$
   (`2`), demonstrating that adjoining a universal vertex need not preserve cubicity in general;
5. Concrete non-vacuity witnesses on $\mathrm{TCC}(2, 3, 5, 7)$ and $\mathrm{TC}(H_4)$.

## Main declarations

- **Base cases (`d ≤ 1`)**:
  `Papers.arxiv_2501_16233.boxicity_tccGraph_eq_zero_of_le_one`,
  `Papers.arxiv_2501_16233.cubicity_tccGraph_eq_zero_of_le_one`.
- **Type 1 lifted unit interval supergraphs**:
  `Papers.arxiv_2501_16233.type1UnitIntervalGraph`,
  `Papers.arxiv_2501_16233.isUnitIntervalGraph_type1UnitIntervalGraph`,
  `Papers.arxiv_2501_16233.comparabilityGraph_le_type1UnitIntervalGraph`,
  `Papers.arxiv_2501_16233.not_type1UnitIntervalGraph_adj_of_not_adj`,
  `Papers.arxiv_2501_16233.exists_not_type1UnitIntervalGraph_adj_of_not_adj`.
- **Type 2 threshold unit interval supergraphs**:
  `Papers.arxiv_2501_16233.coordBoundSum`,
  `Papers.arxiv_2501_16233.tupleSum`,
  `Papers.arxiv_2501_16233.tupleSum_le_coordBoundSum`,
  `Papers.arxiv_2501_16233.tupleSum_mono`,
  `Papers.arxiv_2501_16233.tupleSum_strictMono`,
  `Papers.arxiv_2501_16233.type2Interval`,
  `Papers.arxiv_2501_16233.type2UnitIntervalGraph`,
  `Papers.arxiv_2501_16233.isUnitIntervalGraph_type2UnitIntervalGraph`,
  `Papers.arxiv_2501_16233.comparabilityGraph_le_type2UnitIntervalGraph`,
  `Papers.arxiv_2501_16233.exists_not_type2UnitIntervalGraph_adj`.
- **Inductive step, upper bound, and hypercube corollary**:
  `Papers.arxiv_2501_16233.cubicity_comparabilityGraph_prod_le`,
  `Papers.arxiv_2501_16233.cubicity_tccGraph_le_init_add`,
  `Papers.arxiv_2501_16233.cubicity_tccGraph_le_sum_tail`,
  `Papers.arxiv_2501_16233.theorem_one_upper_bound`,
  `Papers.arxiv_2501_16233.corollary_one_hypercube`.
- **Universal-vertex cubicity counterexample**:
  `Papers.arxiv_2501_16233.cubicity_bot_fin_three`,
  `Papers.arxiv_2501_16233.not_isUnitIntervalGraph_claw`,
  `Papers.arxiv_2501_16233.cubicity_claw_eq_two`,
  `Papers.arxiv_2501_16233.cubicity_claw_ne_cubicity_bot_fin_three`.
- **Benchmark non-vacuity witnesses**:
  `Papers.arxiv_2501_16233.cubicity_tccGraph_two_three_five_seven_le`,
  `Papers.arxiv_2501_16233.cubicity_tcHypercube_four_le`.

## Source correspondence

Anchored to `main.tex` (lines 305–309, 416–430, and 508–613):
- Base case $d \le 1$ (lines 417, 611):
  `boxicity_tccGraph_eq_zero_of_le_one`, `cubicity_tccGraph_eq_zero_of_le_one`.
- `\label{type 1 interval graphs are supergraphs}` & `\label{type 1 interval graphs and non-edge}`
  (lines 530–556): `type1UnitIntervalGraph`, `isUnitIntervalGraph_type1UnitIntervalGraph`,
  `comparabilityGraph_le_type1UnitIntervalGraph`, `not_type1UnitIntervalGraph_adj_of_not_adj`,
  `exists_not_type1UnitIntervalGraph_adj_of_not_adj`.
- `\label{Type 2 interval graphs are supergraphs}` & `\label{Type 2 interval graphs and non-edge}`
  (lines 560–607): `coordBoundSum`, `tupleSum`, `type2Interval`, `type2UnitIntervalGraph`,
  `isUnitIntervalGraph_type2UnitIntervalGraph`, `comparabilityGraph_le_type2UnitIntervalGraph`,
  `exists_not_type2UnitIntervalGraph_adj`.
- `\label{inductive process}` (lines 512–515, 608–609):
  `cubicity_comparabilityGraph_prod_le`, `cubicity_tccGraph_le_init_add`.
- `\label{upper bound}` (lines 419–423, 611–612):
  `cubicity_tccGraph_le_sum_tail`, `theorem_one_upper_bound`.
- `\label{hypercube}` (lines 425–429): `corollary_one_hypercube`.
- Universal-vertex formalization note on Section 1.4 (line 305):
  `cubicity_bot_fin_three`, `not_isUnitIntervalGraph_claw`, `cubicity_claw_eq_two`,
  `cubicity_claw_ne_cubicity_bot_fin_three`.

## Formalization Notes

- **Universal vertices and cubicity in Section 1.4 (`main.tex:305`)**: The prose remark on line 305
  states that removing universal vertices preserves cubicity in general by mapping universal
  vertices to very large cubes. Because unit cubes have fixed side length $1$, adjoining a universal
  vertex can increase cubicity, as shown by $\overline{K_3}$ (`cubicity_bot_fin_three`) versus
  $K_{1,3} = \overline{K_3} \vee K_1$ (`cubicity_claw_eq_two`,
  `cubicity_claw_ne_cubicity_bot_fin_three`). For the specific hypercube graphs of lines 307–309,
  $\mathrm{cub}(\mathrm{TC}(H_s)) = \mathrm{cub}(\mathrm{TC}^*(H_s)) = s - 1$ nevertheless holds
  (proved in `MainResults.lean`).
-/

@[expose] public section

open Papers.arxiv_2501_16233

/-! ### Base cases (`d ≤ 1`) -/

/-- For `d ≤ 1`, `tccGraph m` is a complete graph and therefore has boxicity `0`. -/
theorem Papers.arxiv_2501_16233.boxicity_tccGraph_eq_zero_of_le_one {d : ℕ} (hd : d ≤ 1)
    (m : Fin d → ℕ) : boxicity (tccGraph m) = 0 := by
  rw [tccGraph_eq_top_of_le_one hd m, boxicity_top]

/-- For `d ≤ 1`, `tccGraph m` is a complete graph and therefore has cubicity `0`. -/
theorem Papers.arxiv_2501_16233.cubicity_tccGraph_eq_zero_of_le_one {d : ℕ} (hd : d ≤ 1)
    (m : Fin d → ℕ) : cubicity (tccGraph m) = 0 := by
  rw [tccGraph_eq_top_of_le_one hd m, cubicity_top]

/-! ### Type 1 lifted unit interval supergraphs -/

/-- Lifting a graph `H : SimpleGraph W` to `W × Q` along `Prod.fst` so that fibers of `Prod.fst`
induce cliques: distinct vertices `p ≠ q` are adjacent iff `p.1 = q.1` or `H.Adj p.1 q.1`. -/
def Papers.arxiv_2501_16233.type1UnitIntervalGraph (Q : Type*) {W : Type*}
    (H : SimpleGraph W) : SimpleGraph (W × Q) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ H.Adj p.1 q.1)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦
    ⟨hne.symm, h.elim (fun heq ↦ Or.inl heq.symm) (fun hadj ↦ Or.inr hadj.symm)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `type1UnitIntervalGraph`. -/
theorem Papers.arxiv_2501_16233.type1UnitIntervalGraph_def (Q : Type*) {W : Type*}
    (H : SimpleGraph W) :
    type1UnitIntervalGraph Q H =
      { Adj := fun p q ↦ p ≠ q ∧ (p.1 = q.1 ∨ H.Adj p.1 q.1)
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦
          ⟨hne.symm, h.elim (fun heq ↦ Or.inl heq.symm) (fun hadj ↦ Or.inr hadj.symm)⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.type1UnitIntervalGraph_adj {Q W : Type*}
    {H : SimpleGraph W} {p q : W × Q} :
    (type1UnitIntervalGraph Q H).Adj p q ↔ p ≠ q ∧ (p.1 = q.1 ∨ H.Adj p.1 q.1) := Iff.rfl

/-- Lifting a unit interval graph `H : SimpleGraph W` along `Prod.fst` yields a unit interval graph
on `W × Q`, witnessed by composing a unit interval representation of `H` with `Prod.fst`. -/
theorem Papers.arxiv_2501_16233.isUnitIntervalGraph_type1UnitIntervalGraph (Q : Type*)
    {W : Type*} {H : SimpleGraph W} (hH : IsUnitIntervalGraph H) :
    IsUnitIntervalGraph (type1UnitIntervalGraph Q H) := by
  rw [isUnitIntervalGraph_iff] at hH ⊢
  obtain ⟨r, hr⟩ := hH
  rw [isUnitIntervalRep_iff] at hr
  refine ⟨fun p ↦ r p.1, isUnitIntervalRep_iff.mpr ⟨fun p ↦ hr.1 p.1, fun {p q} hpq ↦ ?_⟩⟩
  rw [type1UnitIntervalGraph_adj]
  by_cases h1 : p.1 = q.1
  · simp only [hpq, ne_eq, not_false_eq_true, h1, true_or, and_self, Set.inter_self, true_iff]
    exact (hr.1 q.1).nonempty
  · simp only [hpq, ne_eq, not_false_eq_true, h1, false_or, true_and]
    exact hr.2 h1

/-- Every supergraph `H` of `comparabilityGraph W` lifts via `type1UnitIntervalGraph Q H` to a
supergraph of `comparabilityGraph (W × Q)`. -/
theorem Papers.arxiv_2501_16233.comparabilityGraph_le_type1UnitIntervalGraph
    (Q : Type*) [LE Q] {W : Type*} [LE W] {H : SimpleGraph W}
    (hle : comparabilityGraph W ≤ H) :
    comparabilityGraph (W × Q) ≤ type1UnitIntervalGraph Q H := by
  intro p q hadj
  rw [comparabilityGraph_adj] at hadj
  rw [type1UnitIntervalGraph_adj]
  refine ⟨hadj.1, ?_⟩
  by_cases h1 : p.1 = q.1
  · exact Or.inl h1
  · refine Or.inr (hle (comparabilityGraph_adj.mpr ⟨h1, ?_⟩))
    rcases hadj.2 with hpq | hqp
    · exact Or.inl hpq.1
    · exact Or.inr hqp.1

/-- If `p.1` and `q.1` are distinct and non-adjacent in `H`, then `p` and `q` are non-adjacent in
`type1UnitIntervalGraph Q H`. -/
theorem Papers.arxiv_2501_16233.not_type1UnitIntervalGraph_adj_of_not_adj {Q W : Type*}
    {H : SimpleGraph W} {p q : W × Q} (hne : p.1 ≠ q.1) (hnot : ¬ H.Adj p.1 q.1) :
    ¬ (type1UnitIntervalGraph Q H).Adj p q := by
  rw [type1UnitIntervalGraph_adj]
  rintro ⟨_, h1 | hadj⟩
  · exact hne h1
  · exact hnot hadj

/-- If `I : Fin k → SimpleGraph W` has intersection `G`, then for any pair `p, q : W × Q` whose
first coordinates form a non-edge of `G` (`p.1 ≠ q.1` and `¬ G.Adj p.1 q.1`), at least one lifted
graph `type1UnitIntervalGraph Q (I i)` separates `p` and `q`. -/
theorem Papers.arxiv_2501_16233.exists_not_type1UnitIntervalGraph_adj_of_not_adj
    (Q : Type*) {W : Type*} {G : SimpleGraph W} {k : ℕ} {I : Fin k → SimpleGraph W}
    (hinf : (⨅ i, I i) = G) {p q : W × Q} (hne : p.1 ≠ q.1) (hnot : ¬ G.Adj p.1 q.1) :
    ∃ i : Fin k, ¬ (type1UnitIntervalGraph Q (I i)).Adj p q := by
  have hnot_inf : ¬ (⨅ i, I i).Adj p.1 q.1 := by rwa [hinf]
  rw [SimpleGraph.iInf_adj, not_and_or] at hnot_inf
  rcases hnot_inf with hall | hne'
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    exact ⟨i, not_type1UnitIntervalGraph_adj_of_not_adj hne hi⟩
  · exact (hne' hne).elim

/-! ### Type 2 constant-length threshold unit interval supergraphs -/

/-- Sum `S = ∑ i, a i` of coordinate upper bounds on `Fin r`. -/
def Papers.arxiv_2501_16233.coordBoundSum {r : ℕ} (a : Fin r → ℕ) : ℕ :=
  ∑ i : Fin r, a i

/-- Definitional expansion of `coordBoundSum`. -/
theorem Papers.arxiv_2501_16233.coordBoundSum_def {r : ℕ} (a : Fin r → ℕ) :
    coordBoundSum a = ∑ i : Fin r, a i := rfl

/-- Coordinate sum `|x| = ∑ i, (x i : ℕ)` of a grid tuple `x : ∀ i : Fin r, Fin (a i + 1)`. -/
def Papers.arxiv_2501_16233.tupleSum {r : ℕ} {a : Fin r → ℕ}
    (x : ∀ i : Fin r, Fin (a i + 1)) : ℕ :=
  ∑ i : Fin r, (x i : ℕ)

/-- Definitional expansion of `tupleSum`. -/
theorem Papers.arxiv_2501_16233.tupleSum_def {r : ℕ} {a : Fin r → ℕ}
    (x : ∀ i : Fin r, Fin (a i + 1)) :
    tupleSum x = ∑ i : Fin r, (x i : ℕ) := rfl

/-- Every tuple `x : ∀ i : Fin r, Fin (a i + 1)` has coordinate sum at most `coordBoundSum a`. -/
theorem Papers.arxiv_2501_16233.tupleSum_le_coordBoundSum {r : ℕ} {a : Fin r → ℕ}
    (x : ∀ i : Fin r, Fin (a i + 1)) : tupleSum x ≤ coordBoundSum a :=
  Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp (x i).isLt

/-- Monotonicity of `tupleSum` with respect to the componentwise partial order. -/
theorem Papers.arxiv_2501_16233.tupleSum_mono {r : ℕ} {a : Fin r → ℕ}
    {x y : ∀ i : Fin r, Fin (a i + 1)} (hxy : x ≤ y) : tupleSum x ≤ tupleSum y :=
  Finset.sum_le_sum fun i _ ↦ hxy i

/-- Strict monotonicity of `tupleSum` with respect to the strict componentwise order. -/
theorem Papers.arxiv_2501_16233.tupleSum_strictMono {r : ℕ} {a : Fin r → ℕ}
    {x y : ∀ i : Fin r, Fin (a i + 1)} (hxy : x < y) : tupleSum x < tupleSum y := by
  obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact Finset.sum_lt_sum (fun j _ ↦ hle j)
    ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) (fun hval ↦ hi (Fin.ext hval))⟩

/-- Constant-length closed interval assigned to `p = (x, b)` at threshold `t : Fin last`
(corresponding to threshold `t.1 + 1`): `[|x|, |x| + S]` when `(b : ℕ) ≤ t.1`, and
`[|x| - S, |x|]` when `t.1 + 1 ≤ (b : ℕ)`, where `S = coordBoundSum a`. -/
def Papers.arxiv_2501_16233.type2Interval {r last : ℕ} (a : Fin r → ℕ) (t : Fin last)
    (p : (∀ i : Fin r, Fin (a i + 1)) × Fin (last + 1)) : Set ℝ :=
  if (p.2 : ℕ) ≤ t.1 then
    Set.Icc (tupleSum p.1 : ℝ) ((tupleSum p.1 : ℝ) + (coordBoundSum a : ℝ))
  else
    Set.Icc ((tupleSum p.1 : ℝ) - (coordBoundSum a : ℝ)) (tupleSum p.1 : ℝ)

/-- Definitional expansion of `type2Interval`. -/
theorem Papers.arxiv_2501_16233.type2Interval_def {r last : ℕ} (a : Fin r → ℕ)
    (t : Fin last) (p : (∀ i : Fin r, Fin (a i + 1)) × Fin (last + 1)) :
    type2Interval a t p =
      if (p.2 : ℕ) ≤ t.1 then
        Set.Icc (tupleSum p.1 : ℝ) ((tupleSum p.1 : ℝ) + (coordBoundSum a : ℝ))
      else
        Set.Icc ((tupleSum p.1 : ℝ) - (coordBoundSum a : ℝ)) (tupleSum p.1 : ℝ) := rfl

/-- Evaluation of `type2Interval` when `(p.2 : ℕ) ≤ t.1`. -/
theorem Papers.arxiv_2501_16233.type2Interval_of_le {r last : ℕ} {a : Fin r → ℕ}
    {t : Fin last} {p : (∀ i : Fin r, Fin (a i + 1)) × Fin (last + 1)}
    (h : (p.2 : ℕ) ≤ t.1) :
    type2Interval a t p =
      Set.Icc (tupleSum p.1 : ℝ) ((tupleSum p.1 : ℝ) + (coordBoundSum a : ℝ)) := by
  simp only [type2Interval_def, h, ↓reduceIte]

/-- Evaluation of `type2Interval` when `t.1 + 1 ≤ (p.2 : ℕ)`. -/
theorem Papers.arxiv_2501_16233.type2Interval_of_add_one_le {r last : ℕ} {a : Fin r → ℕ}
    {t : Fin last} {p : (∀ i : Fin r, Fin (a i + 1)) × Fin (last + 1)}
    (h : t.1 + 1 ≤ (p.2 : ℕ)) :
    type2Interval a t p =
      Set.Icc ((tupleSum p.1 : ℝ) - (coordBoundSum a : ℝ)) (tupleSum p.1 : ℝ) := by
  have hn : ¬ (p.2 : ℕ) ≤ t.1 := by omega
  simp only [type2Interval_def, hn, ↓reduceIte]

/-- The threshold intersection graph on `(∀ i : Fin r, Fin (a i + 1)) × Fin (last + 1)` induced by
`type2Interval a t`. -/
def Papers.arxiv_2501_16233.type2UnitIntervalGraph {r last : ℕ} (a : Fin r → ℕ)
    (t : Fin last) : SimpleGraph ((∀ i : Fin r, Fin (a i + 1)) × Fin (last + 1)) where
  Adj p q := p ≠ q ∧ (type2Interval a t p ∩ type2Interval a t q).Nonempty
  symm := ⟨fun _ _ ⟨hne, hint⟩ ↦ ⟨hne.symm, by rwa [Set.inter_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `type2UnitIntervalGraph`. -/
theorem Papers.arxiv_2501_16233.type2UnitIntervalGraph_def {r last : ℕ} (a : Fin r → ℕ)
    (t : Fin last) :
    type2UnitIntervalGraph a t =
      { Adj := fun p q ↦ p ≠ q ∧ (type2Interval a t p ∩ type2Interval a t q).Nonempty
        symm := ⟨fun _ _ ⟨hne, hint⟩ ↦ ⟨hne.symm, by rwa [Set.inter_comm]⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.type2UnitIntervalGraph_adj {r last : ℕ} {a : Fin r → ℕ}
    {t : Fin last} {p q : (∀ i : Fin r, Fin (a i + 1)) × Fin (last + 1)} :
    (type2UnitIntervalGraph a t).Adj p q ↔
      p ≠ q ∧ (type2Interval a t p ∩ type2Interval a t q).Nonempty := Iff.rfl

/-- When `0 < coordBoundSum a`, `type2UnitIntervalGraph a t` is a unit interval graph, obtained by
rescaling its constant-length closed interval representation via
`isUnitIntervalGraph_of_constLengthRep`. -/
theorem Papers.arxiv_2501_16233.isUnitIntervalGraph_type2UnitIntervalGraph {r last : ℕ}
    {a : Fin r → ℕ} (hS : 0 < coordBoundSum a) (t : Fin last) :
    IsUnitIntervalGraph (type2UnitIntervalGraph a t) := by
  have hSR : (0 : ℝ) < (coordBoundSum a : ℝ) := Nat.cast_pos.mpr hS
  let leftEnd : (∀ i : Fin r, Fin (a i + 1)) × Fin (last + 1) → ℝ := fun p ↦
    if (p.2 : ℕ) ≤ t.1 then (tupleSum p.1 : ℝ)
    else (tupleSum p.1 : ℝ) - (coordBoundSum a : ℝ)
  have hIcc : ∀ p, type2Interval a t p =
      Set.Icc (leftEnd p) (leftEnd p + (coordBoundSum a : ℝ)) := fun p ↦ by
    dsimp only [type2Interval, leftEnd]
    split_ifs
    · rfl
    · rw [sub_add_cancel]
  refine isUnitIntervalGraph_of_constLengthRep hSR leftEnd fun {p q} hpq ↦ ?_
  simp only [type2UnitIntervalGraph_adj, hpq, ne_eq, not_false_eq_true, true_and, hIcc]

private lemma type2Interval_inter_nonempty_of_le {r last : ℕ} {a : Fin r → ℕ} (t : Fin last)
    {p q : (∀ i : Fin r, Fin (a i + 1)) × Fin (last + 1)} (hpq : p ≤ q) :
    (type2Interval a t p ∩ type2Interval a t q).Nonempty := by
  have hxS : (tupleSum p.1 : ℝ) ≤ (coordBoundSum a : ℝ) := by
    exact_mod_cast tupleSum_le_coordBoundSum p.1
  have hyS : (tupleSum q.1 : ℝ) ≤ (coordBoundSum a : ℝ) := by
    exact_mod_cast tupleSum_le_coordBoundSum q.1
  have hxy : (tupleSum p.1 : ℝ) ≤ (tupleSum q.1 : ℝ) := by
    exact_mod_cast tupleSum_mono hpq.1
  have hx0 : (0 : ℝ) ≤ (tupleSum p.1 : ℝ) := Nat.cast_nonneg _
  have hy0 : (0 : ℝ) ≤ (tupleSum q.1 : ℝ) := Nat.cast_nonneg _
  have hb : (p.2 : ℕ) ≤ (q.2 : ℕ) := hpq.2
  dsimp only [type2Interval]
  by_cases hp : (p.2 : ℕ) ≤ t.1 <;> by_cases hq : (q.2 : ℕ) ≤ t.1
  · simp only [hp, hq, ↓reduceIte]
    exact ⟨(coordBoundSum a : ℝ), ⟨hxS, by linarith⟩, ⟨hyS, by linarith⟩⟩
  · simp only [hp, hq, ↓reduceIte]
    exact ⟨(tupleSum p.1 : ℝ), ⟨le_rfl, by linarith⟩, ⟨by linarith, hxy⟩⟩
  · omega
  · simp only [hp, hq, ↓reduceIte]
    exact ⟨0, ⟨by linarith, hx0⟩, ⟨by linarith, hy0⟩⟩

/-- Every threshold graph `type2UnitIntervalGraph a t` is a supergraph of the product comparability
graph `comparabilityGraph ((∀ i : Fin r, Fin (a i + 1)) × Fin (last + 1))`. -/
theorem Papers.arxiv_2501_16233.comparabilityGraph_le_type2UnitIntervalGraph {r last : ℕ}
    (a : Fin r → ℕ) (t : Fin last) :
    comparabilityGraph ((∀ i : Fin r, Fin (a i + 1)) × Fin (last + 1)) ≤
      type2UnitIntervalGraph a t := by
  intro p q hadj
  rw [comparabilityGraph_adj] at hadj
  rw [type2UnitIntervalGraph_adj]
  refine ⟨hadj.1, ?_⟩
  rcases hadj.2 with hpq | hqp
  · exact type2Interval_inter_nonempty_of_le t hpq
  · rw [Set.inter_comm]
    exact type2Interval_inter_nonempty_of_le t hqp

private lemma exists_not_type2UnitIntervalGraph_adj_of_gt_of_lt {r last : ℕ} {a : Fin r → ℕ}
    {p q : (∀ i : Fin r, Fin (a i + 1)) × Fin (last + 1)}
    (h1 : q.1 < p.1) (h2 : p.2 < q.2) :
    ∃ t : Fin last, ¬ (type2UnitIntervalGraph a t).Adj p q := by
  have hlt_last : (p.2 : ℕ) < last := by
    have hq_lt : (q.2 : ℕ) < last + 1 := q.2.isLt
    have hpq_lt : (p.2 : ℕ) < (q.2 : ℕ) := h2
    omega
  let t : Fin last := ⟨(p.2 : ℕ), hlt_last⟩
  refine ⟨t, ?_⟩
  rw [type2UnitIntervalGraph_adj]
  rintro ⟨_, z, hzp, hzq⟩
  rw [type2Interval_of_le (le_rfl : (p.2 : ℕ) ≤ t.1)] at hzp
  rw [type2Interval_of_add_one_le (Nat.succ_le_of_lt h2 : t.1 + 1 ≤ (q.2 : ℕ))] at hzq
  have hsum_lt : (tupleSum q.1 : ℝ) < (tupleSum p.1 : ℝ) := by
    exact_mod_cast tupleSum_strictMono h1
  linarith [hzp.1, hzq.2]

/-- For any non-edge `{p, q}` of the product comparability graph whose prefix coordinates `p.1` and
`q.1` are comparable and distinct (`(tccGraph a).Adj p.1 q.1`), some threshold graph
`type2UnitIntervalGraph a t` separates `p` and `q`. -/
theorem Papers.arxiv_2501_16233.exists_not_type2UnitIntervalGraph_adj {r last : ℕ}
    {a : Fin r → ℕ} {p q : (∀ i : Fin r, Fin (a i + 1)) × Fin (last + 1)}
    (hnot : ¬ (comparabilityGraph ((∀ i : Fin r, Fin (a i + 1)) × Fin (last + 1))).Adj p q)
    (hcomp : (tccGraph a).Adj p.1 q.1) :
    ∃ t : Fin last, ¬ (type2UnitIntervalGraph a t).Adj p q := by
  rw [tccGraph_adj_iff_lt] at hcomp
  rcases hcomp with hlt | hgt
  · have hpq_ne : p ≠ q := fun heq ↦ hlt.ne (congrArg Prod.fst heq)
    have hnot_le : ¬ p.2 ≤ q.2 := fun h2 ↦
      hnot (comparabilityGraph_adj.mpr ⟨hpq_ne, Or.inl ⟨hlt.le, h2⟩⟩)
    obtain ⟨t, ht⟩ := exists_not_type2UnitIntervalGraph_adj_of_gt_of_lt hlt (lt_of_not_ge hnot_le)
    exact ⟨t, fun hadj ↦ ht hadj.symm⟩
  · have hpq_ne : p ≠ q := fun heq ↦ hgt.ne' (congrArg Prod.fst heq)
    have hnot_ge : ¬ q.2 ≤ p.2 := fun h2 ↦
      hnot (comparabilityGraph_adj.mpr ⟨hpq_ne, Or.inr ⟨hgt.le, h2⟩⟩)
    exact exists_not_type2UnitIntervalGraph_adj_of_gt_of_lt hgt (lt_of_not_ge hnot_ge)

/-! ### Inductive cubicity bound, tail sum, Theorem 1, and Corollary 1 -/

/-- Product-poset form of the inductive cubicity bound: combining `cubicity (tccGraph a)` Type 1
lifted unit interval supergraphs with `last` Type 2 threshold unit interval supergraphs bounds the
cubicity of `comparabilityGraph ((∀ i : Fin r, Fin (a i + 1)) × Fin (last + 1))` by
`cubicity (tccGraph a) + last`. -/
theorem Papers.arxiv_2501_16233.cubicity_comparabilityGraph_prod_le {r : ℕ}
    (a : Fin r → ℕ) (last : ℕ) :
    cubicity (comparabilityGraph ((∀ i : Fin r, Fin (a i + 1)) × Fin (last + 1))) ≤
      cubicity (tccGraph a) + last := by
  rcases Nat.eq_zero_or_pos (coordBoundSum a) with hS0 | hS
  · have ha0 : ∀ i : Fin r, a i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff.mp hS0) i (Finset.mem_univ i)
    have hsub : ∀ x y : ∀ i : Fin r, Fin (a i + 1), x = y := fun x y ↦ by
      ext i
      have hx : (x i : ℕ) < a i + 1 := (x i).isLt
      have hy : (y i : ℕ) < a i + 1 := (y i).isLt
      have hai := ha0 i
      omega
    have htop : comparabilityGraph ((∀ i : Fin r, Fin (a i + 1)) × Fin (last + 1)) = ⊤ := by
      ext p q
      simp only [comparabilityGraph_adj, SimpleGraph.top_adj]
      refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
      have h1 : p.1 = q.1 := hsub p.1 q.1
      rcases le_total p.2 q.2 with h2 | h2
      · exact Or.inl ⟨h1.le, h2⟩
      · exact Or.inr ⟨h1.symm.le, h2⟩
    rw [htop, cubicity_top]
    exact Nat.zero_le _
  · obtain ⟨I', hI', hinf⟩ :=
      hasCubeRep_iff_exists_iInf_unitIntervalGraph.mp (hasCubeRep_cubicity (tccGraph a))
    let k := cubicity (tccGraph a)
    let J : Fin (k + last) →
        SimpleGraph ((∀ i : Fin r, Fin (a i + 1)) × Fin (last + 1)) := fun idx ↦
      Sum.elim (fun i ↦ type1UnitIntervalGraph (Fin (last + 1)) (I' i))
        (fun t ↦ type2UnitIntervalGraph a t) (finSumFinEquiv.symm idx)
    refine cubicity_le_of_supergraph_sep J (fun idx ↦ ?_) (fun idx ↦ ?_)
      (fun {p q} hpq hnot ↦ ?_)
    · dsimp only [J]
      rcases finSumFinEquiv.symm idx with i | t
      · exact isUnitIntervalGraph_type1UnitIntervalGraph (Fin (last + 1)) (hI' i)
      · exact isUnitIntervalGraph_type2UnitIntervalGraph hS t
    · dsimp only [J]
      rcases finSumFinEquiv.symm idx with i | t
      · refine comparabilityGraph_le_type1UnitIntervalGraph (Fin (last + 1)) ?_
        rw [← tccGraph_eq_comparabilityGraph]
        intro x y hadj
        have hadj' : (⨅ s, I' s).Adj x y := hinf.symm ▸ hadj
        exact (SimpleGraph.iInf_adj.mp hadj').1 i
      · exact comparabilityGraph_le_type2UnitIntervalGraph a t
    · have hpq1 : p.1 ≠ q.1 := fun h1 ↦ hnot <| comparabilityGraph_adj.mpr ⟨hpq, by
        rcases le_total p.2 q.2 with h2 | h2
        · exact Or.inl ⟨h1.le, h2⟩
        · exact Or.inr ⟨h1.symm.le, h2⟩⟩
      by_cases hcomp : (tccGraph a).Adj p.1 q.1
      · obtain ⟨t, ht⟩ := exists_not_type2UnitIntervalGraph_adj hnot hcomp
        refine ⟨finSumFinEquiv (.inr t), ?_⟩
        simpa only [J, Equiv.symm_apply_apply, Sum.elim_inr] using ht
      · obtain ⟨i, hi⟩ := exists_not_type1UnitIntervalGraph_adj_of_not_adj
          (Fin (last + 1)) hinf hpq1 hcomp
        refine ⟨finSumFinEquiv (.inl i), ?_⟩
        simpa only [J, Equiv.symm_apply_apply, Sum.elim_inl] using hi

private lemma cubicity_tccGraph_congr_eq {s₁ s₂ : ℕ} (hs : s₁ = s₂) {a₁ : Fin s₁ → ℕ}
    {a₂ : Fin s₂ → ℕ} (ha : ∀ i : Fin s₁, a₁ i = a₂ (i.cast hs)) :
    cubicity (tccGraph a₁) = cubicity (tccGraph a₂) := by
  subst hs
  have h : a₁ = a₂ := funext ha
  subst h
  rfl

/-- Inductive cubicity bound: for `2 ≤ s` and any `a : Fin s → ℕ`,
$$\mathrm{cub}(\mathrm{TCC}(a_1, \dots, a_s)) \le
  \mathrm{cub}(\mathrm{TCC}(a_1, \dots, a_{s-1})) + a_s.$$ -/
theorem Papers.arxiv_2501_16233.cubicity_tccGraph_le_init_add {s : ℕ} (hs : 2 ≤ s)
    (a : Fin s → ℕ) :
    cubicity (tccGraph a) ≤
      cubicity (tccGraph (fun i : Fin (s - 1) ↦ a ⟨i.1, by omega⟩)) + a ⟨s - 1, by omega⟩ := by
  let aInit : Fin (s - 1) → ℕ := fun i ↦ a ⟨i.1, by omega⟩
  let aLast : ℕ := a ⟨s - 1, by omega⟩
  have hs_eq : s = (s - 1) + 1 := by omega
  have hcongr : cubicity (tccGraph a) = cubicity (tccGraph (Fin.snoc aInit aLast)) :=
    cubicity_tccGraph_congr_eq hs_eq fun i ↦ by
      by_cases hi : i.1 < s - 1
      · have hcast : i.cast hs_eq = (⟨i.1, hi⟩ : Fin (s - 1)).castSucc := Fin.ext rfl
        rw [hcast, Fin.snoc_castSucc]
      · have hval : i.1 = s - 1 := by omega
        have hcast : i.cast hs_eq = Fin.last (s - 1) := Fin.ext hval
        rw [hcast, Fin.snoc_last]
        exact congrArg a (Fin.ext hval)
  rw [hcongr, cubicity_congr (tccGraphSnocIsoComparabilityProd aInit aLast)]
  exact cubicity_comparabilityGraph_prod_le aInit aLast

/-- Tail-sum upper bound on cubicity: for `1 ≤ s` and any `a : Fin s → ℕ`,
$$\mathrm{cub}(\mathrm{TCC}(a_1, \dots, a_s)) \le \sum_{i=2}^s a_i.$$ -/
theorem Papers.arxiv_2501_16233.cubicity_tccGraph_le_sum_tail :
    ∀ {s : ℕ} (hs : 1 ≤ s) (a : Fin s → ℕ),
      cubicity (tccGraph a) ≤ ∑ i : Fin (s - 1), a ⟨i.1 + 1, by omega⟩
  | 0, hs, _ => absurd hs (by decide)
  | 1, _, a => by
    rw [cubicity_tccGraph_eq_zero_of_le_one le_rfl a]
    exact Nat.zero_le _
  | m + 2, _, a => by
    have hstep := cubicity_tccGraph_le_init_add (by omega : 2 ≤ m + 2) a
    have hih := cubicity_tccGraph_le_sum_tail (by omega : 1 ≤ m + 1)
      (fun i : Fin (m + 1) ↦ a ⟨i.1, by omega⟩)
    have hsum : (∑ i : Fin m, a ⟨i.1 + 1, by omega⟩) + a ⟨m + 1, by omega⟩ =
        ∑ i : Fin (m + 1), a ⟨i.1 + 1, by omega⟩ :=
      (Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦ a ⟨i.1 + 1, by omega⟩)).symm
    exact hstep.trans ((Nat.add_le_add_right hih _).trans_eq hsum)

/-- Upper bound on the boxicity and cubicity of $\mathrm{TCC}(m_1, \dots, m_d)$: for `2 ≤ d` and
any `m : Fin d → ℕ`,
$$\mathrm{box}(\mathrm{TCC}(m)) \le \mathrm{cub}(\mathrm{TCC}(m)) \le \sum_{i=1}^{d-1} m_i.$$
Reversing the coordinates via `tccGraphRevIso` converts `cubicity_tccGraph_le_sum_tail` directly
into the prefix sum $\sum_{i=1}^{d-1} m_i$ unconditionally, generalizing the monotone case
$m_1 \le \dots \le m_d$. -/
theorem Papers.arxiv_2501_16233.theorem_one_upper_bound {d : ℕ} (hd : 2 ≤ d)
    (m : Fin d → ℕ) :
    boxicity (tccGraph m) ≤ cubicity (tccGraph m) ∧
      cubicity (tccGraph m) ≤ ∑ i : Fin (d - 1), m ⟨i.1, by omega⟩ := by
  refine ⟨boxicity_le_cubicity (tccGraph m), ?_⟩
  rw [cubicity_congr (tccGraphRevIso m)]
  refine (cubicity_tccGraph_le_sum_tail (by omega : 1 ≤ d) (m ∘ Fin.revPerm)).trans_eq ?_
  have hterm : ∀ i : Fin (d - 1),
      (m ∘ Fin.revPerm) ⟨i.1 + 1, by omega⟩ =
        m ⟨((Fin.revPerm : Equiv.Perm (Fin (d - 1))) i).1, by omega⟩ := fun i ↦ by
    apply congrArg m
    ext
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  simp only [hterm]
  exact Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (d - 1)))
    (fun j : Fin (d - 1) ↦ m ⟨j.1, by omega⟩)

/-- Hypercube specialization: for every `d : ℕ`,
$$\mathrm{box}(\mathrm{TC}(H_d)) \le \mathrm{cub}(\mathrm{TC}(H_d)) \le d - 1.$$ -/
theorem Papers.arxiv_2501_16233.corollary_one_hypercube (d : ℕ) :
    boxicity (tcHypercube d) ≤ cubicity (tcHypercube d) ∧
      cubicity (tcHypercube d) ≤ d - 1 := by
  refine ⟨boxicity_le_cubicity (tcHypercube d), ?_⟩
  rw [tcHypercube_def]
  by_cases hd : d ≤ 1
  · rw [cubicity_tccGraph_eq_zero_of_le_one hd]
    exact Nat.zero_le _
  · have h := (theorem_one_upper_bound (by omega : 2 ≤ d) (fun _ : Fin d ↦ 1)).2
    simpa using h

/-! ### Universal-vertex cubicity counterexample ($\overline{K_3}$ vs. $K_{1,3}$) -/

/-- The edgeless graph $\overline{K_3}$ on `Fin 3` has cubicity `1`. -/
theorem Papers.arxiv_2501_16233.cubicity_bot_fin_three :
    cubicity (⊥ : SimpleGraph (Fin 3)) = 1 := by
  have hne : (⊥ : SimpleGraph (Fin 3)) ≠ ⊤ := by
    intro h
    have hadj : (⊥ : SimpleGraph (Fin 3)).Adj 0 1 :=
      h ▸ (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
    exact hadj
  have hpos : 1 ≤ cubicity (⊥ : SimpleGraph (Fin 3)) := cubicity_pos_iff.mpr hne
  have hle : cubicity (⊥ : SimpleGraph (Fin 3)) ≤ 1 := by
    rw [cubicity_le_one_iff, isUnitIntervalGraph_iff]
    refine ⟨fun u ↦ Set.Icc (2 * (u : ℝ)) (2 * (u : ℝ) + 1),
      isUnitIntervalRep_iff.mpr ⟨fun u ↦ isUnitInterval_Icc (2 * (u : ℝ)), fun {u v} huv ↦ ?_⟩⟩
    simp only [SimpleGraph.bot_adj, false_iff]
    rintro ⟨x, hxu, hxv⟩
    have huv_nat : (u : ℕ) + 1 ≤ (v : ℕ) ∨ (v : ℕ) + 1 ≤ (u : ℕ) := by
      have hne_val : (u : ℕ) ≠ (v : ℕ) := fun h ↦ huv (Fin.ext h)
      omega
    rcases huv_nat with hlt | hgt
    · have hltR : (u : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast hlt
      linarith [hxu.2, hxv.1]
    · have hgtR : (v : ℝ) + 1 ≤ (u : ℝ) := by exact_mod_cast hgt
      linarith [hxu.1, hxv.2]
  omega

/-- The claw graph $K_{1,3} = \overline{K_3} \vee K_1$ is not a unit interval graph: three pairwise
disjoint unit intervals cannot all intersect a single unit interval `[c, c + 1]`. -/
theorem Papers.arxiv_2501_16233.not_isUnitIntervalGraph_claw :
    ¬ IsUnitIntervalGraph ((⊥ : SimpleGraph (Fin 3)).join (⊤ : SimpleGraph Unit)) := by
  rw [isUnitIntervalGraph_iff]
  rintro ⟨f, hf⟩
  rw [isUnitIntervalRep_iff] at hf
  obtain ⟨hf_unit, hf_adj⟩ := hf
  obtain ⟨c, hc⟩ := isUnitInterval_iff.mp (hf_unit (.inr ()))
  choose a ha using fun i : Fin 3 ↦ isUnitInterval_iff.mp (hf_unit (.inl i))
  have hbound : ∀ i : Fin 3, c - 1 ≤ a i ∧ a i ≤ c + 1 := fun i ↦ by
    obtain ⟨x, hxi, hxc⟩ :=
      (hf_adj Sum.inl_ne_inr).mp (SimpleGraph.join_adj_inl_inr i ())
    rw [ha i] at hxi
    rw [hc] at hxc
    exact ⟨by linarith [hxc.1, hxi.2], by linarith [hxi.1, hxc.2]⟩
  have hsep : ∀ i j : Fin 3, i ≠ j → a i + 1 < a j ∨ a j + 1 < a i := fun i j hij ↦ by
    have hnot_adj : ¬ ((⊥ : SimpleGraph (Fin 3)).join (⊤ : SimpleGraph Unit)).Adj
        (.inl i) (.inl j) := by
      simp
    have hdisj : ¬ (f (.inl i) ∩ f (.inl j)).Nonempty :=
      mt (hf_adj (fun h ↦ hij (Sum.inl.inj h))).mpr hnot_adj
    rw [ha i, ha j] at hdisj
    by_contra h
    push Not at h
    exact hdisj ⟨max (a i) (a j),
      ⟨le_max_left _ _, max_le (by linarith) h.1⟩,
      ⟨le_max_right _ _, max_le h.2 (by linarith)⟩⟩
  have hb0 := hbound 0
  have hb1 := hbound 1
  have hb2 := hbound 2
  have h01 := hsep 0 1 (by decide)
  have h02 := hsep 0 2 (by decide)
  have h12 := hsep 1 2 (by decide)
  rcases le_total (a 0) c with h0 | h0 <;>
    rcases le_total (a 1) c with h1 | h1 <;>
    rcases le_total (a 2) c with h2 | h2
  · rcases h01 with h | h <;> linarith
  · rcases h01 with h | h <;> linarith
  · rcases h02 with h | h <;> linarith
  · rcases h12 with h | h <;> linarith
  · rcases h12 with h | h <;> linarith
  · rcases h02 with h | h <;> linarith
  · rcases h01 with h | h <;> linarith
  · rcases h01 with h | h <;> linarith

/-- Adjoining a single universal vertex to $\overline{K_3}$ produces the claw graph $K_{1,3}$,
which has cubicity `2`. -/
theorem Papers.arxiv_2501_16233.cubicity_claw_eq_two :
    cubicity ((⊥ : SimpleGraph (Fin 3)).join (⊤ : SimpleGraph Unit)) = 2 := by
  let G := (⊥ : SimpleGraph (Fin 3)).join (⊤ : SimpleGraph Unit)
  change cubicity G = 2
  have hgt1 : ¬ cubicity G ≤ 1 := by
    rw [cubicity_le_one_iff]
    exact not_isUnitIntervalGraph_claw
  let leftEnd : Fin 2 → Fin 3 ⊕ Unit → ℝ := fun k x ↦
    if k = 0 then
      match x with
      | .inl 0 => 0
      | .inl 1 => 2
      | .inl 2 => 1
      | .inr () => 1
    else
      match x with
      | .inl 0 => 0
      | .inl 1 => 0
      | .inl 2 => 2
      | .inr () => 1
  let g : Fin 2 → Fin 3 ⊕ Unit → Set ℝ := fun k x ↦ Set.Icc (leftEnd k x) (leftEnd k x + 1)
  let I : Fin 2 → SimpleGraph (Fin 3 ⊕ Unit) := fun k ↦
    { Adj := fun x y ↦ x ≠ y ∧ (g k x ∩ g k y).Nonempty
      symm := ⟨fun _ _ ⟨hne, hint⟩ ↦ ⟨hne.symm, by rwa [Set.inter_comm]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hle2 : cubicity G ≤ 2 := by
    refine cubicity_le_of_supergraph_sep I (fun k ↦ ?_) (fun k ↦ ?_) (fun {x y} hxy hnot ↦ ?_)
    · rw [isUnitIntervalGraph_iff]
      refine ⟨g k, isUnitIntervalRep_iff.mpr ⟨fun x ↦ isUnitInterval_Icc (leftEnd k x),
        fun {x y} hne ↦ ?_⟩⟩
      simp only [I, hne, ne_eq, not_false_eq_true, true_and]
    · intro x y hadj
      refine ⟨G.ne_of_adj hadj, ?_⟩
      fin_cases k <;> rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
      · simp [G] at hadj
      · fin_cases i
        · exact ⟨1, by dsimp only [g, leftEnd]; norm_num⟩
        · exact ⟨2, by dsimp only [g, leftEnd]; norm_num⟩
        · exact ⟨1, by dsimp only [g, leftEnd]; norm_num⟩
      · fin_cases j
        · exact ⟨1, by dsimp only [g, leftEnd]; norm_num⟩
        · exact ⟨2, by dsimp only [g, leftEnd]; norm_num⟩
        · exact ⟨1, by dsimp only [g, leftEnd]; norm_num⟩
      · exact (G.ne_of_adj hadj rfl).elim
      · simp [G] at hadj
      · fin_cases i
        · exact ⟨1, by dsimp only [g, leftEnd]; norm_num⟩
        · exact ⟨1, by dsimp only [g, leftEnd]; norm_num⟩
        · exact ⟨2, by dsimp only [g, leftEnd]; norm_num⟩
      · fin_cases j
        · exact ⟨1, by dsimp only [g, leftEnd]; norm_num⟩
        · exact ⟨1, by dsimp only [g, leftEnd]; norm_num⟩
        · exact ⟨2, by dsimp only [g, leftEnd]; norm_num⟩
      · exact (G.ne_of_adj hadj rfl).elim
    · rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
      · have hij : i ≠ j := fun h ↦ hxy (congrArg Sum.inl h)
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact ⟨0, fun ⟨_, z, hz1, hz2⟩ ↦ by norm_num [g, leftEnd] at hz1 hz2; linarith⟩
        · exact ⟨1, fun ⟨_, z, hz1, hz2⟩ ↦ by norm_num [g, leftEnd] at hz1 hz2; linarith⟩
        · exact ⟨0, fun ⟨_, z, hz1, hz2⟩ ↦ by norm_num [g, leftEnd] at hz1 hz2; linarith⟩
        · exact (hij rfl).elim
        · exact ⟨1, fun ⟨_, z, hz1, hz2⟩ ↦ by norm_num [g, leftEnd] at hz1 hz2; linarith⟩
        · exact ⟨1, fun ⟨_, z, hz1, hz2⟩ ↦ by norm_num [g, leftEnd] at hz1 hz2; linarith⟩
        · exact ⟨1, fun ⟨_, z, hz1, hz2⟩ ↦ by norm_num [g, leftEnd] at hz1 hz2; linarith⟩
        · exact (hij rfl).elim
      · exact (hnot (SimpleGraph.join_adj_inl_inr i ())).elim
      · exact (hnot (SimpleGraph.join_adj_inr_inl () j)).elim
      · exact (hxy rfl).elim
  omega

/-- Adding a universal vertex to $\overline{K_3}$ strictly changes its cubicity (`2 ≠ 1`). -/
theorem Papers.arxiv_2501_16233.cubicity_claw_ne_cubicity_bot_fin_three :
    cubicity ((⊥ : SimpleGraph (Fin 3)).join (⊤ : SimpleGraph Unit)) ≠
      cubicity (⊥ : SimpleGraph (Fin 3)) := by
  rw [cubicity_claw_eq_two, cubicity_bot_fin_three]
  decide

/-! ### Benchmark non-vacuity witnesses -/

/-- Benchmark witness on `m = ![2, 3, 5, 7]` (`d = 4`):
`cubicity (tccGraph ![2, 3, 5, 7]) ≤ 2 + 3 + 5 = 10`. -/
theorem Papers.arxiv_2501_16233.cubicity_tccGraph_two_three_five_seven_le :
    cubicity (tccGraph ![2, 3, 5, 7]) ≤ 10 := by
  have h := (theorem_one_upper_bound (by decide : 2 ≤ 4) ![2, 3, 5, 7]).2
  have hsum : (∑ i : Fin (4 - 1), (![2, 3, 5, 7] : Fin 4 → ℕ) ⟨i.1, by omega⟩) = 10 := by decide
  rwa [hsum] at h

/-- Benchmark witness on `d = 4`: `cubicity (tcHypercube 4) ≤ 3`. -/
theorem Papers.arxiv_2501_16233.cubicity_tcHypercube_four_le :
    cubicity (tcHypercube 4) ≤ 3 :=
  (corollary_one_hypercube 4).2

end
