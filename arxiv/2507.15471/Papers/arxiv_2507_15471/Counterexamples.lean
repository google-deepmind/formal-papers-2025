module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetkar Jha, Mingyao Li, Ian Barnett,
   "Multiple Hypothesis Testing To Estimate The Number Of Communities in Stochastic Block
   Models", arXiv:2507.15471 (v2), https://arxiv.org/abs/2507.15471. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15471.SpectralBounds

/-!
# Counterexample SBM Family and Shared Probability Helpers

Explicit dense balanced assortative 2-community SBM family `(gAlt, G_dense)` satisfying all standing
hypotheses (`IsBlockProbMatrix`, `IsAssortative`, strict `(0, 1)` entries, and
`IsBalancedPartition`), together with shared summation and convergence helpers used to refute
Theorem `\label{asm.power}` and Corollary `\label{hatk}`.

## Main declarations

* `Papers.arxiv_2507_15471.G_dense`, `Papers.arxiv_2507_15471.gAlt`: dense balanced
  assortative 2-block SBM (`9 / 10` within-block, `3 / 5` between-block) with
  `isBlockProbMatrix_G_dense`, `isAssortative_G_dense`, `G_dense_mem_Ioo`, and
  `isBalancedPartition_gAlt`.
* `Papers.arxiv_2507_15471.two_mul_sum_nonDiagSym2Finset`,
  `Papers.arxiv_2507_15471.tendsto_prob_subset_zero`,
  `Papers.arxiv_2507_15471.card_fin_one_fiber`: shared edge-sum, union-bound, and single-block
  fiber cardinality lemmas.

## Source correspondence

* `main.tex` (`arXiv:2507.15471v2`):
  Section 2, Assumption `\label{A1}`, Theorem `\label{asm.power}`
  (`main.tex:380-386`), and Corollary `\label{hatk}` (`main.tex:432-437`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2507_15471

/-! ### Dense 2-Community Counterexample SBM -/

/-- Dense assortative 2-community block-probability matrix (`9 / 10` within-block, `3 / 5`
between-block). -/
noncomputable def G_dense : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun k k' ↦ if k = k' then (9 / 10 : ℝ) else 3 / 5

/-- Definitional expansion of `G_dense`. -/
theorem G_dense_def :
    G_dense = Matrix.of fun k k' : Fin 2 ↦ if k = k' then (9 / 10 : ℝ) else 3 / 5 := by
  unfold G_dense; rfl

/-- Entry evaluation of `G_dense`. -/
@[simp]
theorem G_dense_apply (k k' : Fin 2) :
    G_dense k k' = if k = k' then (9 / 10 : ℝ) else 3 / 5 := by
  rw [G_dense_def, Matrix.of_apply]

/-- Alternating balanced 2-community assignment on `Fin (n + 1)`. -/
def gAlt (n : ℕ) : Fin (n + 1) → Fin 2 :=
  fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩

/-- Definitional expansion of `gAlt`. -/
theorem gAlt_def (n : ℕ) :
    gAlt n = fun i : Fin (n + 1) ↦ ⟨i.1 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ := by
  unfold gAlt; rfl

/-- Pointwise evaluation of `gAlt`. -/
@[simp]
theorem gAlt_apply (n : ℕ) (i : Fin (n + 1)) :
    gAlt n i = ⟨i.1 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ := by
  unfold gAlt; rfl

/-- `G_dense` is a valid block-probability matrix. -/
theorem isBlockProbMatrix_G_dense : IsBlockProbMatrix G_dense := by
  refine (isBlockProbMatrix_iff _).mpr ⟨?_, fun k k' ↦ ?_⟩
  · ext i j; simp [eq_comm]
  · simp only [G_dense_apply]
    split_ifs <;> norm_num

/-- `G_dense` is strictly assortative (`3 / 5 < 9 / 10`). -/
theorem isAssortative_G_dense : IsAssortative G_dense := by
  rw [isAssortative_iff]
  intro i j hij
  simp only [G_dense_apply, ↓reduceIte, hij]
  norm_num

/-- Every entry of `G_dense` lies strictly inside `(0, 1)`. -/
theorem G_dense_mem_Ioo (k k' : Fin 2) : G_dense k k' ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [G_dense_apply]
  split_ifs <;> norm_num

/-! ### Parity Cardinalities and Balancedness -/

/-- Alternating 2-block assignment on `Fin N`. -/
def gAlt0 (N : ℕ) : Fin N → Fin 2 :=
  fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩

/-- Definitional expansion of `gAlt0`. -/
theorem gAlt0_def (N : ℕ) :
    gAlt0 N = fun i : Fin N ↦ ⟨i.1 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ := by
  unfold gAlt0; rfl

/-- Pointwise evaluation of `gAlt0`. -/
@[simp]
theorem gAlt0_apply (N : ℕ) (i : Fin N) :
    gAlt0 N i = ⟨i.1 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ := by
  unfold gAlt0; rfl

/-- Count of vertices assigned to community `0` by `gAlt0 N`. -/
theorem card_filter_gAlt0_zero (N : ℕ) :
    (Finset.univ.filter (fun i : Fin N ↦ gAlt0 N i = 0)).card = (N + 1) / 2 := by
  trans (Finset.range ((N + 1) / 2)).card
  · refine Finset.card_bij (fun (i : Fin N) _ ↦ i.1 / 2) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gAlt0_apply, Fin.ext_iff] at hi
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gAlt0_apply, Fin.ext_iff] at hi₁ hi₂
      exact Fin.ext (by omega)
    · intro q hq
      have hq' := Finset.mem_range.mp hq
      exact ⟨⟨2 * q, by omega⟩, by simp, by simp⟩
  · exact Finset.card_range ((N + 1) / 2)

/-- Count of vertices assigned to community `1` by `gAlt0 N`. -/
theorem card_filter_gAlt0_one (N : ℕ) :
    (Finset.univ.filter (fun i : Fin N ↦ gAlt0 N i = 1)).card = N / 2 := by
  trans (Finset.range (N / 2)).card
  · refine Finset.card_bij (fun (i : Fin N) _ ↦ i.1 / 2) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gAlt0_apply, Fin.ext_iff] at hi
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gAlt0_apply, Fin.ext_iff] at hi₁ hi₂
      exact Fin.ext (by omega)
    · intro q hq
      have hq' := Finset.mem_range.mp hq
      exact ⟨⟨2 * q + 1, by omega⟩, by simp, by simp; omega⟩
  · exact Finset.card_range (N / 2)

/-- For every `1 ≤ n` (i.e. at least `2` vertices), `gAlt n` is balanced with constants
`(1 / 2, 2)`. -/
theorem isBalancedPartition_gAlt (n : ℕ) (hn : 1 ≤ n) :
    IsBalancedPartition (1 / 2) 2 (gAlt n) := by
  refine (isBalancedPartition_iff (1 / 2) 2 (gAlt n)).mpr ⟨by norm_num, by norm_num, fun k ↦ ?_⟩
  have hge : ∀ i : Fin (n + 1), gAlt n i = gAlt0 (n + 1) i := fun _ ↦ rfl
  simp_rw [hge]
  have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  rcases hk with rfl | rfl
  · rw [card_filter_gAlt0_zero (n + 1)]
    have h1 : (n + 1 : ℝ) ≤ 4 * ((((n + 1 + 1) / 2 : ℕ) : ℝ)) := by
      exact_mod_cast (by omega : n + 1 ≤ 4 * ((n + 1 + 1) / 2))
    have h2 : (((n + 1 + 1) / 2 : ℕ) : ℝ) ≤ (n + 1 : ℝ) := by
      exact_mod_cast (by omega : (n + 1 + 1) / 2 ≤ n + 1)
    push_cast
    constructor <;> linarith
  · rw [card_filter_gAlt0_one (n + 1)]
    have h1 : (n + 1 : ℝ) ≤ 4 * ((((n + 1) / 2 : ℕ) : ℝ)) := by
      exact_mod_cast (by omega : n + 1 ≤ 4 * ((n + 1) / 2))
    have h2 : (((n + 1) / 2 : ℕ) : ℝ) ≤ (n + 1 : ℝ) := by
      exact_mod_cast (by omega : (n + 1) / 2 ≤ n + 1)
    push_cast
    constructor <;> linarith

/-! ### Shared Summation, Union-Bound, and Single-Block Helpers -/

/-- Double sum over symmetric pairs expressed via unordered non-diagonal pairs `Sym2`. -/
theorem two_mul_sum_nonDiagSym2Finset {N : ℕ} (F : Fin N → Fin N → ℝ)
    (hF : ∀ i j, F i j = F j i) :
    2 * ∑ e ∈ SimpleGraph.nonDiagSym2Finset (Fin N), Sym2.lift ⟨F, hF⟩ e =
      (∑ i : Fin N, ∑ j : Fin N, F i j) - ∑ i : Fin N, F i i := by
  classical
  let P_lt : Finset (Fin N × Fin N) := Finset.univ.filter (fun p ↦ p.1 < p.2)
  let P_gt : Finset (Fin N × Fin N) := Finset.univ.filter (fun p ↦ p.2 < p.1)
  have hbij : ∑ e ∈ SimpleGraph.nonDiagSym2Finset (Fin N), Sym2.lift ⟨F, hF⟩ e =
      ∑ p ∈ P_lt, F p.1 p.2 := by
    refine (Finset.sum_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact SimpleGraph.mem_nonDiagSym2Finset_iff.mpr (by simp [hp.2.ne])
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exact absurd (h1 ▸ hp₁.2) (not_lt.mpr (h2 ▸ hp₂.2.le))
    · intro e he
      rw [SimpleGraph.mem_nonDiagSym2Finset_iff] at he
      induction e using Sym2.ind with | _ u v =>
      rw [Sym2.mk_isDiag_iff] at he
      rcases lt_or_gt_of_ne he with huv | hvu
      · exact ⟨(u, v), by simp [P_lt, huv], rfl⟩
      · exact ⟨(v, u), by simp [P_lt, hvu], Sym2.eq_swap⟩
    · intro p _; rfl
  have hsym : ∑ p ∈ P_lt, F p.1 p.2 = ∑ p ∈ P_gt, F p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_lt, P_gt] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro q hq; exact ⟨(q.2, q.1), by simpa [P_lt, P_gt] using hq, rfl⟩
    · intro p _; exact hF p.1 p.2
  have hdisj : Disjoint P_lt P_gt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_filter.mp hp1).2.asymm (Finset.mem_filter.mp hp2).2
  have hunion : P_lt ∪ P_gt = Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P_lt, P_gt]
    exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩
  have htwo : 2 * ∑ e ∈ SimpleGraph.nonDiagSym2Finset (Fin N), Sym2.lift ⟨F, hF⟩ e =
      (∑ p ∈ P_lt, F p.1 p.2) + ∑ p ∈ P_gt, F p.1 p.2 := by
    rw [hbij, two_mul, hsym]
  rw [htwo, ← Finset.sum_union hdisj, hunion]
  have hsplit : ∑ p : Fin N × Fin N, F p.1 p.2 =
      (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2), F p.1 p.2) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2), F p.1 p.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin N × Fin N ↦ p.1 ≠ p.2)]
    simp
  have hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2), F p.1 p.2 =
      ∑ i : Fin N, F i i := by
    refine (Finset.sum_bij (fun i _ ↦ (i, i)) ?_ ?_ ?_ ?_).symm
    · intro i _; simp
    · intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).1
    · intro p hp; exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Finset.mem_filter.mp hp).2⟩
    · intro i _; rfl
  rw [Fintype.sum_prod_type] at hsplit
  linarith

/-- Union-bound convergence to zero for events covered eventually by `B₁ n ∪ B₂ n` on
`n`-indexed probability spaces. -/
theorem tendsto_prob_subset_zero {α : ℕ → Type*} {mα : ∀ n, MeasurableSpace (α n)}
    {P : ∀ n, Measure (α n)} [∀ n, IsProbabilityMeasure (P n)]
    {E B₁ B₂ : ∀ n, Set (α n)} {u₁ u₂ : ℕ → ℝ}
    (hsub : ∀ᶠ n in atTop, E n ⊆ B₁ n ∪ B₂ n)
    (hb₁ : ∀ᶠ n in atTop, (P n).real (B₁ n) ≤ u₁ n)
    (hb₂ : ∀ᶠ n in atTop, (P n).real (B₂ n) ≤ u₂ n)
    (hu₁ : Tendsto u₁ atTop (𝓝 0)) (hu₂ : Tendsto u₂ atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real (E n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hu₁.add hu₂) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hsub, hb₁, hb₂] with n hs h1 h2
  calc (P n).real (E n)
      ≤ (P n).real (B₁ n ∪ B₂ n) := measureReal_mono hs
    _ ≤ (P n).real (B₁ n) + (P n).real (B₂ n) := measureReal_union_le _ _
    _ ≤ u₁ n + u₂ n := add_le_add h1 h2

/-- Every function `Fin (n + 1) → Fin 1` assigns all `n + 1` vertices to community `0`. -/
theorem card_fin_one_fiber {n : ℕ} (f : Fin (n + 1) → Fin 1) :
    Fintype.card {v : Fin (n + 1) // f v = 0} = n + 1 := by
  let e : {v : Fin (n + 1) // f v = 0} ≃ Fin (n + 1) :=
    ⟨Subtype.val, fun i ↦ ⟨i, Fin.eq_zero _⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

end Papers.arxiv_2507_15471
