module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Shetty, Supriyo Dutta, Palak Chawla,
   Akshaya Jayashankar, Jordi Riu, Jan Nogué, K. Sugisaki, V. S. Prasannaa, "Do quantum linear
   solvers offer advantage for networks-based system of linear equations?", arXiv:2509.00913
   (v1), https://arxiv.org/abs/2509.00913. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.ArcReversal
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Probability.Combinatorics.BinomialRandomDigraph
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2509_00913.GeneralizedHypercube
public import Papers.arxiv_2509_00913.NetworkLinearSystems

/-!
# Directed Graph Survey and Source/Sink Elimination (Section S.5.B, Algorithm 1)

Formalizes Section S.5.B, Table IV, Figure S.10(o), and Algorithm 1 from Shetty et al., *"Do
quantum linear solvers offer advantage for networks-based system of linear equations?"*
(`arXiv:2509.00913v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_00913.directedPaleyGraph`,
  `Papers.arxiv_2509_00913.directedPaleyGraph_isOrientationOf`,
  `Papers.arxiv_2509_00913.hasNoSourceOrSink_directedPaleyGraph`,
  `Papers.arxiv_2509_00913.systemSize_blockDilation_directedPaleyGraph`,
  `Papers.arxiv_2509_00913.matrixSparsity_blockDilation_directedPaleyGraph`,
  `Papers.arxiv_2509_00913.finiteConditionNumber_blockDilation_directedPaleyGraph`:
  Paley directed graphs for $p \equiv 3 \pmod 4$, showing zero sources/sinks, sparsity $p - 1$,
  and $\kappa(H(B)) = 1$ (Section S.5.B.1 (1)).
* `Papers.arxiv_2509_00913.directedHypercubeGraph`,
  `Papers.arxiv_2509_00913.directedHypercubeGraph_isOrientationOf`,
  `Papers.arxiv_2509_00913.isSource_directedHypercubeGraph_iff`,
  `Papers.arxiv_2509_00913.isSink_directedHypercubeGraph_iff`,
  `Papers.arxiv_2509_00913.systemSize_blockDilation_directedHypercubeGraph`,
  `Papers.arxiv_2509_00913.matrixSparsity_blockDilation_directedHypercubeGraph`,
  `Papers.arxiv_2509_00913.finiteConditionNumber_blockDilation_directedHypercubeGraph`:
  directed hypercube orientation of $G_2^n$ with unique source/sink, $N' = 2^n + n 2^{n-1}$,
  sparsity $\max(n, 2)$, and $\kappa(H(B)) = \sqrt{n}$ (Section S.5.B.1 (2)).
* `Papers.arxiv_2509_00913.addArc`, `Papers.arxiv_2509_00913.reverseArc_pos_degrees`,
  `Papers.arxiv_2509_00913.modifyArcs`, `Papers.arxiv_2509_00913.addArcs`,
  `Papers.arxiv_2509_00913.degOneElim_isOriented_and_pos`,
  `Papers.arxiv_2509_00913.alg1_branch1_empty_sources_sinks`,
  `Papers.arxiv_2509_00913.alg1_branch2_empty_sources`,
  `Papers.arxiv_2509_00913.alg1_branch3_empty_sinks`,
  `Papers.arxiv_2509_00913.transitiveTournamentFin3`,
  `Papers.arxiv_2509_00913.alg1_branch4_transitiveTournamentFin3_counterexample`,
  `Papers.arxiv_2509_00913.alg1_branches4_5_addArcs_iff`,
  `Papers.arxiv_2509_00913.directedHypercubeGraph_alg1_elim`,
  `Papers.arxiv_2509_00913.binomialRandomMeasure_real_isSource`,
  `Papers.arxiv_2509_00913.binomialRandomMeasure_real_isSink`:
  Algorithm 1 source/sink elimination branches (using `Digraph.IsSource`, `Digraph.IsSink`,
  `Digraph.IsSourceFree`, `Digraph.IsSinkFree`, and `Digraph.reverseArc`), the 3-vertex transitive
  tournament counterexample and sharp equivalence for Lines 21–27, directed hypercube
  instantiation, and directed $G_{n,p}$ source/sink probabilities (Section S.5.B.2).

## Source correspondence

* Section S.5.B (Algorithm 1), Table IV, and Figure S.10(o).
-/

public section
namespace Papers.arxiv_2509_00913
open scoped Matrix

/-! ### 1. Paley Directed Graphs (`S.5.B.1 (1)`) -/
section PaleyGraph
/-- Paley directed graph on `ZMod p`: arc `(u, v)` iff `u ≠ v` and `IsSquare (u - v)`. -/
@[expose, nolint defsWithUnderscore] def directedPaleyGraph (p : ℕ) : Digraph (ZMod p) where
  Adj u v := u ≠ v ∧ IsSquare (u - v)
/-- Definitional expansion of `directedPaleyGraph`. -/
theorem directedPaleyGraph_def (p : ℕ) :
    directedPaleyGraph p = ⟨fun u v ↦ u ≠ v ∧ IsSquare (u - v)⟩ := rfl
/-- Adjacency characterization for `directedPaleyGraph`. -/
@[simp, grind =] theorem directedPaleyGraph_adj {p : ℕ} {u v : ZMod p} :
    (directedPaleyGraph p).Adj u v ↔ u ≠ v ∧ IsSquare (u - v) := Iff.rfl
@[nolint defsWithUnderscore]
instance instDecidableRelDirectedPaleyGraphAdj (p : ℕ) [NeZero p] :
    DecidableRel (directedPaleyGraph p).Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ∃ x : ZMod p, u - v = x * x))

/-- Every vertex of `directedPaleyGraph p` (`p ≠ 0`) has equal in-degree and out-degree. -/
theorem directedPaleyGraph_inDegree_eq_outDegree {p : ℕ} [NeZero p] (v : ZMod p) :
    (directedPaleyGraph p).inDegree v = (directedPaleyGraph p).outDegree v := by
  classical
  have heqv : ∀ a : ZMod p, 2 * v - a = v ↔ a = v :=
    fun a ↦ ⟨fun h ↦ by linear_combination -h, fun h ↦ by subst h; ring⟩
  rw [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  refine Finset.card_bij (fun u _ ↦ 2 * v - u) ?_ (fun _ _ _ _ h ↦ by linear_combination -h) ?_
  · intro u hu; rcases (Finset.mem_filter.mp hu).2 with ⟨hne, hsq⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hne ((heqv u).mp h.symm),
      by rwa [show v - (2 * v - u) = u - v by ring]⟩
  · intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨hne, hsq⟩
    exact ⟨2 * v - w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hne ((heqv w).mp h).symm,
      by rwa [show (2 * v - w) - v = v - w by ring]⟩, by ring⟩

/-- For a prime `p ≡ 3 (mod 4)`, `directedPaleyGraph p` is oriented. -/
theorem directedPaleyGraph_isOriented {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    (directedPaleyGraph p).IsOriented := by
  rintro u v ⟨hne, x, hux⟩ ⟨_, y, hvy⟩
  have hx0 : x ≠ 0 := fun hx ↦ sub_ne_zero.mpr hne (by rw [hux, hx, mul_zero])
  have hsq : x ^ 2 = -y ^ 2 := by rw [pow_two, pow_two, ← hux, ← hvy]; ring
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq hx0 hsq hp3

/-- For a prime `p ≡ 3 (mod 4)`, `directedPaleyGraph p` orients `(⊤ : SimpleGraph (ZMod p))`. -/
theorem directedPaleyGraph_isOrientationOf {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    (directedPaleyGraph p).IsOrientationOf (⊤ : SimpleGraph (ZMod p)) := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨directedPaleyGraph_isOriented hp3, ?_⟩
  ext u v; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
    directedPaleyGraph_adj, SimpleGraph.top_adj]
  refine ⟨fun ⟨hne, _⟩ ↦ hne, fun hne ↦ ⟨hne, ?_⟩⟩
  by_cases hsq : IsSquare (u - v)
  · exact Or.inl ⟨hne, hsq⟩
  · refine Or.inr ⟨hne.symm, (quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hne.symm)).mp ?_⟩
    have h1 : quadraticChar (ZMod p) (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr
      (mt ZMod.exists_sq_eq_neg_one_iff.mp (not_not.mpr hp3))
    rw [show v - u = (-1) * (u - v) by ring, map_mul, h1,
      quadraticChar_neg_one_iff_not_isSquare.mpr hsq]; norm_num

/-- Every vertex of `directedPaleyGraph p` (`p` prime, `p % 4 = 3`) has in-degree `(p-1)/2`. -/
theorem directedPaleyGraph_inDegree {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) (v : ZMod p) :
    (directedPaleyGraph p).inDegree v = (p - 1) / 2 := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hsum := (directedPaleyGraph_isOrientationOf hp3).outDegree_add_inDegree v
  have hdeg : (⊤ : SimpleGraph (ZMod p)).degree v = p - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_top,
      Finset.card_compl, Finset.card_singleton, ZMod.card p]
  have heq := directedPaleyGraph_inDegree_eq_outDegree (p := p) v; omega

/-- Every vertex of `directedPaleyGraph p` (`p` prime, `p % 4 = 3`) has out-degree `(p-1)/2`. -/
theorem directedPaleyGraph_outDegree {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) (v : ZMod p) :
    (directedPaleyGraph p).outDegree v = (p - 1) / 2 := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [← directedPaleyGraph_inDegree_eq_outDegree, directedPaleyGraph_inDegree hp3]

/-- For a prime `p ≡ 3 (mod 4)`, `directedPaleyGraph p` has no source and no sink vertices. -/
theorem hasNoSourceOrSink_directedPaleyGraph {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    HasNoSourceOrSink (directedPaleyGraph p) := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le; rw [hasNoSourceOrSink_iff]; intro v
  rw [directedPaleyGraph_inDegree hp3, directedPaleyGraph_outDegree hp3]; constructor <;> omega

/-- Exact arc count of `directedPaleyGraph p`: `p * ((p - 1) / 2)`. -/
theorem arcCount_directedPaleyGraph {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    (directedPaleyGraph p).arcCount = p * ((p - 1) / 2) := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [← Digraph.sum_outDegree_eq_arcCount]; simp [directedPaleyGraph_outDegree hp3, ZMod.card p]

/-- Exact block-dilation system size of `directedPaleyGraph p`: `p + p * ((p - 1) / 2)`. -/
theorem systemSize_blockDilation_directedPaleyGraph {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    systemSize (Matrix.blockDilation (digraphArcIncMatrix ℝ (directedPaleyGraph p))) =
      p + p * ((p - 1) / 2) := by
  rw [systemSize_blockDilation_digraphArcIncMatrix, ZMod.card p, arcCount_directedPaleyGraph hp3]

private lemma matrixSparsity_blockDilation_of_totalDeg_const {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOriented)
    (hne : D ≠ ⊥) (k : ℕ) (hsum : ∀ v : V, D.inDegree v + D.outDegree v = k) :
    matrixSparsity (Matrix.blockDilation (digraphArcIncMatrix ℝ D)) = max k 2 := by
  rw [matrixSparsity_blockDilation_digraphArcIncMatrix hD hne]
  have hsup : Finset.univ.sup (fun v ↦ D.inDegree v + D.outDegree v) = k :=
    le_antisymm (Finset.sup_le fun v _ ↦ (hsum v).le) (le_trans (hsum (Classical.arbitrary V)).ge
      (Finset.le_sup (f := fun v ↦ D.inDegree v + D.outDegree v) (Finset.mem_univ _)))
  change max (Finset.univ.sup fun v ↦ D.inDegree v + D.outDegree v) 2 = max k 2; rw [hsup]

/-- Exact block-dilation matrix sparsity of `directedPaleyGraph p`: `p - 1`. -/
theorem matrixSparsity_blockDilation_directedPaleyGraph {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    matrixSparsity (Matrix.blockDilation (digraphArcIncMatrix ℝ (directedPaleyGraph p))) =
      p - 1 := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨w, hw⟩ := Digraph.outDegree_pos_iff.mp
    ((hasNoSourceOrSink_iff _).mp (hasNoSourceOrSink_directedPaleyGraph hp3) 0).2
  rw [matrixSparsity_blockDilation_of_totalDeg_const (directedPaleyGraph_isOriented hp3)
    (fun hbot ↦ by rw [hbot] at hw; exact hw) (p - 1) fun v ↦ by
      rw [directedPaleyGraph_inDegree hp3, directedPaleyGraph_outDegree hp3]; omega,
    max_eq_left (by omega)]

private lemma finiteConditionNumber_lapMatrix_top {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] : finiteConditionNumber ((⊤ : SimpleGraph V).lapMatrix ℝ) = 1 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  let n : ℝ := (Fintype.card V : ℝ); have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hmul : ∀ v : V → ℝ, ∑ j : V, v j = 0 →
      ((⊤ : SimpleGraph V).lapMatrix ℝ) *ᵥ v = n • v := fun v hv ↦ funext fun i ↦ by
    rw [SimpleGraph.lapMatrix_mulVec_apply', SimpleGraph.neighborFinset_top,
      show ({i}ᶜ : Finset V) = Finset.univ.erase i by ext j; simp [ne_comm],
      Finset.sum_erase_eq_sub (Finset.mem_univ i), sub_self, sub_zero, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hv, sub_zero]
    simp [Pi.smul_apply, smul_eq_mul, n]
  have hspec : ∀ μ : ℝ, μ ∈ spectrum ℝ ((⊤ : SimpleGraph V).lapMatrix ℝ) ↔
      ∃ v ≠ 0, ((⊤ : SimpleGraph V).lapMatrix ℝ) *ᵥ v = μ • v := fun μ ↦ by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff,
      ← Matrix.exists_mulVec_eq_zero_iff]
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero, eq_comm]
  let v₀ : V → ℝ := fun i ↦ (if i = a then 1 else 0) - (if i = b then 1 else 0)
  have hn_mem : n ∈ nonzeroAbsSpectrum ((⊤ : SimpleGraph V).lapMatrix ℝ) :=
    ⟨n, ⟨(hspec n).mpr ⟨v₀, fun h0 ↦ by have ha := congrFun h0 a; simp [v₀, hab] at ha,
      hmul v₀ (by simp [v₀, Finset.sum_sub_distrib])⟩, hn_pos.ne'⟩, abs_of_pos hn_pos⟩
  refine finiteConditionNumber_eq_one_of_eq hn_mem fun x ⟨μ, ⟨hμ, hμ0⟩, hx⟩ ↦ ?_
  obtain ⟨v, hv0, hLv⟩ := (hspec μ).mp hμ
  have hv_sum0 : ∑ i : V, v i = 0 := by
    have hsum := sum_eq_zero_of_lapMatrix_mulVec_eq (⊤ : SimpleGraph V) hLv
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left hμ0
  rw [← hx, smul_left_injective ℝ hv0 (hLv.symm.trans (hmul v hv_sum0)), abs_of_pos hn_pos]

/-- Block-dilation condition number of `directedPaleyGraph p` (`p` prime, `p % 4 = 3`) is `1`
(Table IV, Fig. S.10(o)). -/
theorem finiteConditionNumber_blockDilation_directedPaleyGraph {p : ℕ} [Fact p.Prime]
    (hp3 : p % 4 = 3) :
    finiteConditionNumber (Matrix.blockDilation (digraphArcIncMatrix ℝ (directedPaleyGraph p))) =
      1 := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [isOrientationOf_finiteConditionNumber_blockDilation
    (directedPaleyGraph_isOrientationOf hp3), finiteConditionNumber_lapMatrix_top, Real.sqrt_one]
end PaleyGraph

/-! ### 2. Directed Hypercube Graphs (`S.5.B.1 (2)`) -/
section DirectedHypercube
/-- $n$-dimensional directed hypercube graph on `Fin n → Fin 2`. -/
@[expose, nolint defsWithUnderscore]
def directedHypercubeGraph (n : ℕ) : Digraph (Fin n → Fin 2) where
  Adj x y := hammingDist x y = 1 ∧ hammingDist x 0 < hammingDist y 0
/-- Definitional expansion of `directedHypercubeGraph`. -/
theorem directedHypercubeGraph_def (n : ℕ) : directedHypercubeGraph n =
    ⟨fun x y ↦ hammingDist x y = 1 ∧ hammingDist x 0 < hammingDist y 0⟩ := rfl
/-- Adjacency characterization for `directedHypercubeGraph`. -/
@[simp, grind =] theorem directedHypercubeGraph_adj {n : ℕ} {x y : Fin n → Fin 2} :
    (directedHypercubeGraph n).Adj x y ↔
      hammingDist x y = 1 ∧ hammingDist x 0 < hammingDist y 0 := Iff.rfl
@[nolint defsWithUnderscore]
instance instDecidableRelDirectedHypercubeGraphAdj (n : ℕ) :
    DecidableRel (directedHypercubeGraph n).Adj := fun x y ↦
  inferInstanceAs (Decidable (hammingDist x y = 1 ∧ hammingDist x 0 < hammingDist y 0))

private lemma finTwo_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private lemma hammingDist_update_one {n : ℕ} {x : Fin n → Fin 2} {i : Fin n} (hxi : x i = 0) :
    hammingDist (Function.update x i 1) 0 = hammingDist x 0 + 1 := by
  have hfilt : Finset.univ.filter (fun j : Fin n ↦
      Function.update x i 1 j ≠ (0 : Fin n → Fin 2) j) =
      insert i (Finset.univ.filter fun j : Fin n ↦ x j ≠ (0 : Fin n → Fin 2) j) := by
    ext j; by_cases hji : j = i <;> simp [hji, hxi]
  simp only [hammingDist]; rw [hfilt, Finset.card_insert_of_notMem (by simp [hxi])]

private lemma hammingDist_update_zero {n : ℕ} {x : Fin n → Fin 2} {i : Fin n} (hxi : x i = 1) :
    hammingDist x 0 = hammingDist (Function.update x i 0) 0 + 1 := by
  conv_lhs => rw [show x = Function.update (Function.update x i 0) i 1 from
    funext fun j ↦ by by_cases hji : j = i <;> simp [hji, hxi]]
  exact hammingDist_update_one (by simp)

private lemma hammingDist_eq_one_dichotomy {n : ℕ} {x y : Fin n → Fin 2}
    (hdist : hammingDist x y = 1) : (∃ i, x i = 0 ∧ y = Function.update x i 1) ∨
      (∃ i, x i = 1 ∧ y = Function.update x i 0) := by
  obtain ⟨i, hne, heq⟩ :=
    generalizedHypercube_adj.mp (generalizedHypercube_adj_iff_hammingDist_eq_one.mpr hdist)
  have hy : y = Function.update x i (y i) :=
    funext fun j ↦ by by_cases hji : j = i <;> simp [hji, fun h ↦ (heq j h).symm]
  rcases finTwo_eq_zero_or_one (x i) with hxi | hxi
  · exact Or.inl ⟨i, hxi,
      ((finTwo_eq_zero_or_one (y i)).resolve_left (by rw [hxi] at hne; exact hne.symm)) ▸ hy⟩
  · exact Or.inr ⟨i, hxi,
      ((finTwo_eq_zero_or_one (y i)).resolve_right (by rw [hxi] at hne; exact hne.symm)) ▸ hy⟩

/-- Outgoing adjacency in `directedHypercubeGraph n`: flipping one `0`-coordinate to `1`. -/
theorem directedHypercubeGraph_adj_right_iff {n : ℕ} {x y : Fin n → Fin 2} :
    (directedHypercubeGraph n).Adj x y ↔ ∃ i : Fin n, x i = 0 ∧ y = Function.update x i 1 := by
  constructor
  · rintro ⟨hdist, _⟩; rcases hammingDist_eq_one_dichotomy hdist with h | ⟨i, hxi, rfl⟩
    exacts [h, by have := hammingDist_update_zero hxi; omega]
  · rintro ⟨i, hxi, rfl⟩; refine ⟨(generalizedHypercube_adj_iff_hammingDist_eq_one).mp
      (SimpleGraph.adj_uniformHammingGraph_update x i (by simp [hxi])), ?_⟩
    rw [hammingDist_update_one hxi]; omega

private lemma directedHypercubeGraph_adj_left_iff {n : ℕ} {u x : Fin n → Fin 2} :
    (directedHypercubeGraph n).Adj u x ↔ ∃ i : Fin n, x i = 1 ∧ u = Function.update x i 0 := by
  rw [directedHypercubeGraph_adj_right_iff]; constructor
  · rintro ⟨i, hui, hx⟩
    exact ⟨i, by rw [hx]; simp, funext fun j ↦ by by_cases hji : j = i <;> simp [hji, hx, hui]⟩
  · rintro ⟨i, hxi, rfl⟩
    exact ⟨i, by simp, funext fun j ↦ by by_cases hji : j = i <;> simp [hji, hxi]⟩

/-- `directedHypercubeGraph n` is oriented. -/
theorem directedHypercubeGraph_isOriented (n : ℕ) :
    (directedHypercubeGraph n).IsOriented := fun _ _ h1 h2 ↦ lt_asymm h1.2 h2.2

/-- `directedHypercubeGraph n` is an orientation of `generalizedHypercube 2 n`. -/
theorem directedHypercubeGraph_isOrientationOf (n : ℕ) :
    (directedHypercubeGraph n).IsOrientationOf (generalizedHypercube 2 n) := by
  refine ⟨directedHypercubeGraph_isOriented n, ?_⟩
  ext x y; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
    directedHypercubeGraph_adj, generalizedHypercube_adj_iff_hammingDist_eq_one]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim (·.1) (fun h' ↦ (hammingDist_comm x y).trans h'.1), fun hdist ↦ ?_⟩
  refine ⟨fun heq ↦ by subst heq; simp at hdist, ?_⟩
  rcases hammingDist_eq_one_dichotomy hdist with ⟨i, hxi, rfl⟩ | ⟨i, hxi, rfl⟩
  · exact Or.inl ⟨hdist, by rw [hammingDist_update_one hxi]; omega⟩
  · exact Or.inr ⟨(hammingDist_comm x _).symm.trans hdist,
      by have := hammingDist_update_zero hxi; omega⟩

/-- Every vertex `x` in `directedHypercubeGraph n` has in-degree equal to `hammingDist x 0`. -/
theorem directedHypercubeGraph_inDegree (n : ℕ) (x : Fin n → Fin 2) :
    (directedHypercubeGraph n).inDegree x = hammingDist x 0 := by
  rw [Digraph.inDegree_eq_card_filter, hammingDist]
  refine (Finset.card_bij (fun i _ ↦ Function.update x i 0) ?_ ?_ ?_).symm
  · intro i hi; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact directedHypercubeGraph_adj_left_iff.mpr
      ⟨i, (finTwo_eq_zero_or_one (x i)).resolve_left (Finset.mem_filter.mp hi).2, rfl⟩
  · intro i₁ hi₁ i₂ _ heq
    have hx₁ := (finTwo_eq_zero_or_one (x i₁)).resolve_left (Finset.mem_filter.mp hi₁).2
    by_contra hne; have hv := congrFun heq i₁; simp [Function.update_of_ne hne, hx₁] at hv
  · intro u hu; obtain ⟨i, hxi, rfl⟩ :=
      directedHypercubeGraph_adj_left_iff.mp (Finset.mem_filter.mp hu).2
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hxi]⟩, rfl⟩

/-- Every vertex `x` in `directedHypercubeGraph n` has out-degree `n - hammingDist x 0`. -/
theorem directedHypercubeGraph_outDegree (n : ℕ) (x : Fin n → Fin 2) :
    (directedHypercubeGraph n).outDegree x = n - hammingDist x 0 := by
  have hsum := (directedHypercubeGraph_isOrientationOf n).outDegree_add_inDegree x
  rw [degree_generalizedHypercube, directedHypercubeGraph_inDegree] at hsum; omega

/-- The unique source vertex of `directedHypercubeGraph n` is `0`. -/
theorem isSource_directedHypercubeGraph_iff (n : ℕ) (x : Fin n → Fin 2) :
    (directedHypercubeGraph n).IsSource x ↔ x = 0 := by
  rw [Digraph.isSource_iff_inDegree_eq_zero, directedHypercubeGraph_inDegree, hammingDist_eq_zero]

/-- The unique sink vertex of `directedHypercubeGraph n` is `fun _ ↦ 1`. -/
theorem isSink_directedHypercubeGraph_iff (n : ℕ) (x : Fin n → Fin 2) :
    (directedHypercubeGraph n).IsSink x ↔ x = fun _ ↦ 1 := by
  rw [Digraph.isSink_iff_outDegree_eq_zero, directedHypercubeGraph_outDegree]
  have hle : hammingDist x 0 ≤ n := (hammingDist_le_card_fintype).trans_eq (Fintype.card_fin n)
  constructor
  · intro hsub
    have hcard : (Finset.univ.filter fun i : Fin n ↦ x i ≠ (0 : Fin n → Fin 2) i).card =
        Fintype.card (Fin n) := by rw [Fintype.card_fin]; change hammingDist x 0 = n; omega
    have hmem := Finset.eq_univ_iff_forall.mp (Finset.eq_univ_of_card _ hcard)
    exact funext fun i ↦
      (finTwo_eq_zero_or_one (x i)).resolve_left (Finset.mem_filter.mp (hmem i)).2
  · rintro rfl; have hc : hammingDist (fun _ : Fin n ↦ (1 : Fin 2)) 0 = n := by
      rw [hammingDist, Finset.filter_true_of_mem (fun _ _ ↦ by simp), Finset.card_univ,
        Fintype.card_fin]
    omega

/-- `directedHypercubeGraph n` fails `HasNoSourceOrSink` because `0` is a source. -/
theorem not_hasNoSourceOrSink_directedHypercubeGraph (n : ℕ) :
    ¬ HasNoSourceOrSink (directedHypercubeGraph n) :=
  fun h ↦ h.1 0 ((isSource_directedHypercubeGraph_iff n 0).mpr rfl)

/-- Exact arc count, system size, sparsity, and condition number of `directedHypercubeGraph n`. -/
theorem arcCount_directedHypercubeGraph (n : ℕ) :
    (directedHypercubeGraph n).arcCount = n * 2 ^ (n - 1) := by
  rw [(directedHypercubeGraph_isOrientationOf n).arcCount_eq_card_edgeFinset,
    (generalizedHypercubeTwoIsoHypercube n).card_edgeFinset_eq,
    SimpleGraph.card_edgeFinset_hypercubeGraph]

/-- Exact block-dilation system size of `directedHypercubeGraph n`: `2 ^ n + n * 2 ^ (n - 1)`. -/
theorem systemSize_blockDilation_directedHypercubeGraph (n : ℕ) :
    systemSize (Matrix.blockDilation (digraphArcIncMatrix ℝ (directedHypercubeGraph n))) =
      2 ^ n + n * 2 ^ (n - 1) := by
  rw [systemSize_blockDilation_digraphArcIncMatrix, card_generalizedHypercube_vertex,
    arcCount_directedHypercubeGraph]

/-- Exact block-dilation matrix sparsity of `directedHypercubeGraph n` (`1 ≤ n`): `max n 2`. -/
theorem matrixSparsity_blockDilation_directedHypercubeGraph {n : ℕ} (hn : 1 ≤ n) :
    matrixSparsity (Matrix.blockDilation (digraphArcIncMatrix ℝ (directedHypercubeGraph n))) =
      max n 2 := by
  obtain ⟨y, hy⟩ := Digraph.outDegree_pos_iff.mp (by
    rw [directedHypercubeGraph_outDegree, hammingDist_self, Nat.sub_zero]; exact hn :
    0 < (directedHypercubeGraph n).outDegree 0)
  exact matrixSparsity_blockDilation_of_totalDeg_const (directedHypercubeGraph_isOriented n)
    (fun hbot ↦ by rw [hbot] at hy; exact hy) n fun x ↦ by
      have h := (directedHypercubeGraph_isOrientationOf n).outDegree_add_inDegree x
      rw [degree_generalizedHypercube] at h; omega

/-- Block-dilation condition number of `directedHypercubeGraph n` (`1 ≤ n`) is `Real.sqrt n`
(Table IV, Fig. 4(a)). -/
theorem finiteConditionNumber_blockDilation_directedHypercubeGraph {n : ℕ} (hn : 1 ≤ n) :
    finiteConditionNumber
        (Matrix.blockDilation (digraphArcIncMatrix ℝ (directedHypercubeGraph n))) =
      Real.sqrt n := by
  rw [isOrientationOf_finiteConditionNumber_blockDilation
    (directedHypercubeGraph_isOrientationOf n),
    finiteConditionNumber_lapMatrix_generalizedHypercube (by decide) hn]
end DirectedHypercube

/-! ### 3. Algorithm 1 and Erdős–Rényi Directed Graphs (`S.5.B.2`) -/
section AlgorithmOne
variable {V : Type*}

/-- Add a directed arc `(u, v)` to `D`. -/
@[expose, nolint defsWithUnderscore] def addArc (D : Digraph V) (u v : V) : Digraph V where
  Adj x y := D.Adj x y ∨ (x = u ∧ y = v)
/-- Definitional expansion of `addArc`. -/
theorem addArc_def (D : Digraph V) (u v : V) :
    addArc D u v = ⟨fun x y ↦ D.Adj x y ∨ (x = u ∧ y = v)⟩ := rfl
/-- Adjacency characterization for `addArc`. -/
@[simp, grind =] theorem addArc_adj (D : Digraph V) (u v x y : V) :
    (addArc D u v).Adj x y ↔ D.Adj x y ∨ (x = u ∧ y = v) := Iff.rfl
@[nolint defsWithUnderscore]
instance instDecidableRelAddArcAdj (D : Digraph V) [DecidableEq V] [DecidableRel D.Adj]
    (u v : V) : DecidableRel (addArc D u v).Adj := fun x y ↦
  inferInstanceAs (Decidable (D.Adj x y ∨ (x = u ∧ y = v)))
/-- Adding an arc `(u, v)` with `u ≠ v` and `¬ D.Adj v u` preserves `IsOriented`. -/
theorem addArc_isOriented {D : Digraph V} (hD : D.IsOriented) {u v : V} (huv : u ≠ v)
    (hrev : ¬ D.Adj v u) : (addArc D u v).IsOriented := by
  rintro x y (hxy | ⟨rfl, rfl⟩) (hyx | ⟨hx, hy⟩)
  exacts [hD hxy hyx, (hrev (hx ▸ hy ▸ hxy)).elim, hrev hyx, huv hx.symm]

/-- Reversing `(u, v)` via `Digraph.reverseArc` leaves `u`, `v` non-source/non-sink when
`1 < outDegree u, inDegree v`. -/
theorem reverseArc_pos_degrees [Fintype V] {D : Digraph V} (hD : D.IsOriented) {u v : V}
    (huv : D.Adj u v) (hu : 1 < D.outDegree u) (hv : 1 < D.inDegree v) :
    0 < (D.reverseArc u v).inDegree u ∧ 0 < (D.reverseArc u v).outDegree u ∧
      0 < (D.reverseArc u v).inDegree v ∧ 0 < (D.reverseArc u v).outDegree v := by
  have hvu : ¬ D.Adj v u := hD huv
  rw [Digraph.inDegree_reverseArc_left huv hvu, Digraph.outDegree_reverseArc_left huv hvu,
    Digraph.inDegree_reverseArc_right huv hvu, Digraph.outDegree_reverseArc_right huv hvu]
  omega

/-- Simultaneous arc addition (`toAdd`) and arc reversal (`toRev`) on `D : Digraph V`. -/
@[expose, nolint defsWithUnderscore]
def modifyArcs (D : Digraph V) (toAdd toRev : Finset (V × V)) : Digraph V where
  Adj x y := (D.Adj x y ∧ (x, y) ∉ toRev) ∨ (x, y) ∈ toAdd ∨ (y, x) ∈ toRev
/-- Definitional expansion of `modifyArcs`. -/
theorem modifyArcs_def (D : Digraph V) (toAdd toRev : Finset (V × V)) :
    modifyArcs D toAdd toRev =
      ⟨fun x y ↦ (D.Adj x y ∧ (x, y) ∉ toRev) ∨ (x, y) ∈ toAdd ∨ (y, x) ∈ toRev⟩ := rfl
/-- Adjacency characterization for `modifyArcs`. -/
@[simp, grind =] theorem modifyArcs_adj (D : Digraph V) (toAdd toRev : Finset (V × V)) (x y : V) :
    (modifyArcs D toAdd toRev).Adj x y ↔
      (D.Adj x y ∧ (x, y) ∉ toRev) ∨ (x, y) ∈ toAdd ∨ (y, x) ∈ toRev := Iff.rfl
@[nolint defsWithUnderscore]
instance instDecidableRelModifyArcsAdj (D : Digraph V) [DecidableEq V] [DecidableRel D.Adj]
    (toAdd toRev : Finset (V × V)) : DecidableRel (modifyArcs D toAdd toRev).Adj := fun x y ↦
  inferInstanceAs (Decidable ((D.Adj x y ∧ (x, y) ∉ toRev) ∨ (x, y) ∈ toAdd ∨ (y, x) ∈ toRev))
/-- Simultaneous arc addition `addArcs D S` is `modifyArcs D S ∅`. -/
@[nolint defsWithUnderscore]
abbrev addArcs (D : Digraph V) (S : Finset (V × V)) : Digraph V := modifyArcs D S ∅

/-- `modifyArcs D toAdd toRev` preserves `IsOriented` under non-conflict conditions. -/
theorem modifyArcs_isOriented {D : Digraph V} (hD : D.IsOriented) {toAdd toRev : Finset (V × V)}
    (hrev_adj : ∀ p ∈ toRev, D.Adj p.1 p.2) (hadd_no_adj : ∀ p ∈ toAdd, ¬ D.Adj p.2 p.1)
    (hadd_no_symm : ∀ p ∈ toAdd, (p.2, p.1) ∉ toAdd)
    (hadd_not_rev : ∀ p ∈ toAdd, (p.1, p.2) ∉ toRev) :
    (modifyArcs D toAdd toRev).IsOriented := by
  intro x y hxy hyx
  rcases hxy with ⟨hxyD, hxy_nr⟩ | hxy_a | hxy_r <;>
    rcases hyx with ⟨hyxD, hyx_nr⟩ | hyx_a | hyx_r
  exacts [hD hxyD hyxD, hadd_no_adj (y, x) hyx_a hxyD, hxy_nr hyx_r,
    hadd_no_adj (x, y) hxy_a hyxD, hadd_no_symm (x, y) hxy_a hyx_a,
    hadd_not_rev (x, y) hxy_a hyx_r, hyx_nr hxy_r, hadd_not_rev (y, x) hyx_a hxy_r,
    hD (hrev_adj (y, x) hxy_r) (hrev_adj (x, y) hyx_r)]

/-- On a finite vertex type of size `≥ 3`, any `{v, u}` leaves `y ∉ {v, u}` (Alg. 1 L5/L8). -/
theorem exists_ne_pair_of_three_le [Fintype V] (hcard : 3 ≤ Fintype.card V) (v u : V) :
    ∃ y : V, y ≠ v ∧ y ≠ u := by
  classical
  obtain ⟨y, hy⟩ : (Finset.univ \ ({v, u} : Finset V)).Nonempty := Finset.sdiff_nonempty.mpr
    fun h ↦ not_le_of_gt (lt_of_le_of_lt Finset.card_le_two (by rw [Finset.card_univ]; omega))
      (Finset.card_le_card h)
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  exact ⟨y, hy.2.1, hy.2.2⟩

private lemma degOneElim_in [Fintype V] {D : Digraph V} (hD : D.IsOriented) {v : V}
    (hin : D.inDegree v = 1) : ∃ u : V, D.Adj u v ∧ ∀ y : V, y ≠ v → y ≠ u →
      (addArc D v y).IsOriented ∧ 0 < (addArc D v y).inDegree v ∧
        0 < (addArc D v y).outDegree v ∧ ∀ w, D.inDegree w ≤ (addArc D v y).inDegree w ∧
          D.outDegree w ≤ (addArc D v y).outDegree w := by
  classical
  obtain ⟨u, huv⟩ := Digraph.inDegree_pos_iff.mp (by omega : 0 < D.inDegree v)
  have huniq : ∀ x, D.Adj x v → x = u := fun x hx ↦ by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by rw [← Digraph.inDegree_eq_card_filter D v, hin])
    have hm : ∀ z, D.Adj z v → z ∈ ({a} : Finset V) :=
      fun z hz ↦ by rw [← ha]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
    exact (Finset.mem_singleton.mp (hm x hx)).trans (Finset.mem_singleton.mp (hm u huv)).symm
  refine ⟨u, huv, fun y hyv hyu ↦ ?_⟩; have hle : D ≤ addArc D v y := fun _ _ h ↦ Or.inl h
  exact ⟨addArc_isOriented hD hyv.symm (fun hy ↦ hyu (huniq y hy)),
    lt_of_lt_of_le (by omega) (Digraph.inDegree_mono hle v), Digraph.outDegree_pos_iff.mpr
    ⟨y, Or.inr ⟨rfl, rfl⟩⟩, fun w ↦ ⟨Digraph.inDegree_mono hle w, Digraph.outDegree_mono hle w⟩⟩

/-- **Algorithm 1 (Lines 2–10)**: eliminating a total-degree-`1` vertex `v` preserves
`IsOriented`, makes `v` non-source/non-sink, and never decreases any degree. -/
theorem degOneElim_isOriented_and_pos [Fintype V] {D : Digraph V} (hD : D.IsOriented) {v : V}
    (hdeg : D.inDegree v + D.outDegree v = 1) :
    (D.inDegree v = 1 → ∃ u : V, D.Adj u v ∧ ∀ y : V, y ≠ v → y ≠ u →
      (addArc D v y).IsOriented ∧ 0 < (addArc D v y).inDegree v ∧
        0 < (addArc D v y).outDegree v ∧ ∀ w, D.inDegree w ≤ (addArc D v y).inDegree w ∧
          D.outDegree w ≤ (addArc D v y).outDegree w) ∧
    (D.inDegree v ≠ 1 → ∃ u : V, D.Adj v u ∧ ∀ y : V, y ≠ v → y ≠ u →
      (addArc D y v).IsOriented ∧ 0 < (addArc D y v).inDegree v ∧
        0 < (addArc D y v).outDegree v ∧ ∀ w, D.inDegree w ≤ (addArc D y v).inDegree w ∧
          D.outDegree w ≤ (addArc D y v).outDegree w) := by
  refine ⟨degOneElim_in hD, fun hne ↦ ?_⟩
  obtain ⟨u, huv, hstep⟩ := degOneElim_in (Digraph.isOriented_reverse_iff.mpr hD)
    (show D.reverse.inDegree v = 1 by rw [Digraph.inDegree_reverse]; omega)
  refine ⟨u, huv, fun y hyv hyu ↦ ?_⟩
  have hrev_eq : (addArc D.reverse v y).reverse = addArc D y v := by
    ext a b; simp [addArc_adj, and_comm]
  have ⟨hor, hin, hout, hmono⟩ := hstep y hyv hyu
  exact ⟨by rwa [← Digraph.isOriented_reverse_iff, hrev_eq] at hor,
    by rwa [← Digraph.outDegree_reverse, ← hrev_eq, Digraph.outDegree_reverse],
    by rwa [← Digraph.inDegree_reverse, ← hrev_eq, Digraph.inDegree_reverse],
    fun w ↦ by simpa [← hrev_eq] using (hmono w).symm⟩

/-- **Algorithm 1 (Lines 13–14, Branch 1)**: empty `source` and `sink`. -/
theorem alg1_branch1_empty_sources_sinks {D : Digraph V} (hD : D.IsOriented)
    (hsrc : D.IsSourceFree) (hsink : D.IsSinkFree) :
    D.IsOriented ∧ HasNoSourceOrSink D := ⟨hD, ⟨hsrc, hsink⟩⟩

/-- **Algorithm 1 (Lines 15–17, Branch 2)**: on any finite nonempty oriented digraph `D` with
empty `source` list (`D.IsSourceFree`), there exist arc additions `toAdd` from sinks into
`list1 = {u | ¬ D.IsSink u}` and arc reversals `toRev` from out-degree `> 1` vertices in `list1`
into sinks such that `modifyArcs D toAdd toRev` remains oriented and has no sources or sinks. -/
theorem alg1_branch2_empty_sources [Fintype V] [Nonempty V] {D : Digraph V}
    (hD : D.IsOriented) (hnosrc : D.IsSourceFree) :
    ∃ toAdd toRev : Finset (V × V),
      (∀ p ∈ toAdd, D.IsSink p.1 ∧ ¬ D.IsSink p.2 ∧ ¬ D.Adj p.2 p.1) ∧
      (∀ p ∈ toRev, D.Adj p.1 p.2 ∧ ¬ D.IsSink p.1 ∧ D.IsSink p.2 ∧ 1 < D.outDegree p.1) ∧
      (modifyArcs D toAdd toRev).IsOriented ∧ HasNoSourceOrSink (modifyArcs D toAdd toRev) := by
  classical
  by_cases hsf : D.IsSinkFree
  · exact ⟨∅, ∅, by simp, by simp, by
      have hid : modifyArcs D ∅ ∅ = D := by ext x y; simp
      rw [hid]; exact ⟨hD, ⟨hnosrc, hsf⟩⟩⟩
  · have hns_ex : ∃ u₁ : V, ¬ D.IsSink u₁ := by
      obtain ⟨v₀⟩ := ‹Nonempty V›
      obtain ⟨u₁, hu₁⟩ := Digraph.isSourceFree_iff.mp hnosrc v₀
      exact ⟨u₁, fun hs ↦ hs v₀ hu₁⟩
    obtain ⟨u₁, hu₁⟩ := hns_ex
    obtain ⟨u₀, hu₀u₁⟩ := Digraph.isSourceFree_iff.mp hnosrc u₁
    have hu₀ : ¬ D.IsSink u₀ := fun hs ↦ hs u₁ hu₀u₁
    have hu₀_ne_u₁ : u₀ ≠ u₁ := hD.isLoopless.ne_of_adj hu₀u₁
    let P (s : V) : Prop := D.IsSink s ∧ ∃ u : V, ¬ D.IsSink u ∧ ¬ D.Adj u s
    let Q (s : V) : Prop := D.IsSink s ∧ ∀ u : V, ¬ D.IsSink u → D.Adj u s
    let toAdd : Finset (V × V) :=
      (Finset.univ.filter P).image fun s ↦
        if hs : P s then (s, hs.2.choose) else (s, s)
    let toRev : Finset (V × V) :=
      (Finset.univ.filter Q).image fun s ↦ (u₀, s)
    have hadd_mem : ∀ p ∈ toAdd, D.IsSink p.1 ∧ ¬ D.IsSink p.2 ∧ ¬ D.Adj p.2 p.1 := by
      intro p hp
      obtain ⟨s, hs_mem, rfl⟩ := Finset.mem_image.mp hp
      have hs : P s := (Finset.mem_filter.mp hs_mem).2
      simp only [hs, ↓reduceDIte]
      exact ⟨hs.1, hs.2.choose_spec.1, hs.2.choose_spec.2⟩
    have hrev_mem :
        ∀ p ∈ toRev, D.Adj p.1 p.2 ∧ ¬ D.IsSink p.1 ∧ D.IsSink p.2 ∧ 1 < D.outDegree p.1 := by
      intro p hp
      obtain ⟨s, hs_mem, rfl⟩ := Finset.mem_image.mp hp
      have hs : Q s := (Finset.mem_filter.mp hs_mem).2
      have hadj : D.Adj u₀ s := hs.2 u₀ hu₀
      have hne_su₁ : s ≠ u₁ := fun h ↦ hu₁ (h ▸ hs.1)
      have hout2 : 1 < D.outDegree u₀ := by
        rw [Digraph.outDegree_eq_card_filter]
        exact Finset.one_lt_card.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩,
          u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀u₁⟩, hne_su₁⟩
      exact ⟨hadj, hu₀, hs.1, hout2⟩
    have hor : (modifyArcs D toAdd toRev).IsOriented :=
      modifyArcs_isOriented hD
        (fun p hp ↦ (hrev_mem p hp).1)
        (fun p hp ↦ (hadd_mem p hp).2.2)
        (fun p hp hsym ↦ (hadd_mem p hp).2.1 (hadd_mem (p.2, p.1) hsym).1)
        (fun p hp hmr ↦ (hadd_mem p hp).1 p.2 (hrev_mem p hmr).1)
    refine ⟨toAdd, toRev, hadd_mem, hrev_mem, hor, ⟨?_, ?_⟩⟩
    · rw [Digraph.isSourceFree_iff]
      intro w
      by_cases hQw : Q w
      · refine ⟨u₁, Or.inl ⟨hQw.2 u₁ hu₁, fun hmr ↦ ?_⟩⟩
        obtain ⟨s, _, heq⟩ := Finset.mem_image.mp hmr
        exact hu₀_ne_u₁ (Prod.mk.inj heq).1
      · obtain ⟨z, hzw⟩ := Digraph.isSourceFree_iff.mp hnosrc w
        refine ⟨z, Or.inl ⟨hzw, fun hmr ↦ ?_⟩⟩
        obtain ⟨s, hs_mem, heq⟩ := Finset.mem_image.mp hmr
        exact hQw ((Prod.mk.inj heq).2 ▸ (Finset.mem_filter.mp hs_mem).2)
    · rw [Digraph.isSinkFree_iff]
      intro w
      by_cases hsw : D.IsSink w
      · by_cases hPw : P w
        · refine ⟨hPw.2.choose, Or.inr (Or.inl ?_)⟩
          refine Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPw⟩, ?_⟩
          simp [hPw]
        · have hQw : Q w := ⟨hsw, fun u hu ↦ by
            by_contra hna; exact hPw ⟨hsw, u, hu, hna⟩⟩
          exact ⟨u₀, Or.inr (Or.inr
            (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQw⟩, rfl⟩))⟩
      · by_cases hw0 : w = u₀
        · subst hw0
          refine ⟨u₁, Or.inl ⟨hu₀u₁, fun hmr ↦ ?_⟩⟩
          obtain ⟨s, hs_mem, heq⟩ := Finset.mem_image.mp hmr
          exact hu₁ ((Prod.mk.inj heq).2 ▸ (Finset.mem_filter.mp hs_mem).2.1)
        · obtain ⟨z, hwz⟩ : ∃ z, D.Adj w z := by
            by_contra hnone; push Not at hnone; exact hsw hnone
          refine ⟨z, Or.inl ⟨hwz, fun hmr ↦ ?_⟩⟩
          obtain ⟨s, _, heq⟩ := Finset.mem_image.mp hmr
          exact hw0 (Prod.mk.inj heq).1.symm

/-- **Algorithm 1 (Lines 18–20, Branch 3)**: on any finite nonempty oriented digraph `D` with empty
`sink` list (`D.IsSinkFree`), there exist arc additions `toAdd` from `list2 = {v | ¬ D.IsSource v}`
into sources and arc reversals `toRev` from sources into in-degree `> 1` vertices of `list2` such
that `modifyArcs D toAdd toRev` remains oriented and has no sources or sinks. -/
theorem alg1_branch3_empty_sinks [Fintype V] [Nonempty V] {D : Digraph V}
    (hD : D.IsOriented) (hnosink : D.IsSinkFree) :
    ∃ toAdd toRev : Finset (V × V),
      (∀ p ∈ toAdd, ¬ D.IsSource p.1 ∧ D.IsSource p.2 ∧ ¬ D.Adj p.2 p.1) ∧
      (∀ p ∈ toRev, D.Adj p.1 p.2 ∧ D.IsSource p.1 ∧ ¬ D.IsSource p.2 ∧ 1 < D.inDegree p.2) ∧
      (modifyArcs D toAdd toRev).IsOriented ∧ HasNoSourceOrSink (modifyArcs D toAdd toRev) := by
  classical
  obtain ⟨A', R', hA', hR', hor', hns'⟩ := alg1_branch2_empty_sources
    (Digraph.isOriented_reverse_iff.mpr hD) (Digraph.isSourceFree_reverse_iff.mpr hnosink)
  let toAdd := A'.image Prod.swap
  let toRev := R'.image Prod.swap
  have hrev_eq : (modifyArcs D.reverse A' R').reverse = modifyArcs D toAdd toRev := by
    ext x y
    simp only [Digraph.reverse_adj, modifyArcs_adj, toAdd, toRev, Finset.mem_image, Prod.swap,
      Prod.exists]
    constructor
    · rintro (⟨hxy, hnr⟩ | ha | hr)
      · exact Or.inl ⟨hxy, fun ⟨a, b, hab, heq⟩ ↦
          hnr ((Prod.mk.inj heq).1 ▸ (Prod.mk.inj heq).2 ▸ hab)⟩
      · exact Or.inr (Or.inl ⟨y, x, ha, rfl⟩)
      · exact Or.inr (Or.inr ⟨x, y, hr, rfl⟩)
    · rintro (⟨hxy, hnr⟩ | ⟨a, b, ha, heq⟩ | ⟨a, b, hr, heq⟩)
      · exact Or.inl ⟨hxy, fun h ↦ hnr ⟨y, x, h, rfl⟩⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact Or.inr (Or.inl ha)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact Or.inr (Or.inr hr)
  refine ⟨toAdd, toRev, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have h := hA' q hq
    simpa [Digraph.isSink_reverse_iff] using ⟨h.2.1, h.1, h.2.2⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have h := hR' q hq
    simpa [Digraph.isSink_reverse_iff, Digraph.outDegree_reverse] using
      ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
  · rw [← hrev_eq]; exact Digraph.isOriented_reverse_iff.mpr hor'
  · rw [hasNoSourceOrSink_def, ← hrev_eq, Digraph.isSourceFree_reverse_iff,
      Digraph.isSinkFree_reverse_iff]
    exact ⟨hns'.2, hns'.1⟩

/-- The 3-vertex transitive tournament $T_3$ (`0 → 1, 0 → 2, 1 → 2` on `Fin 3`). -/
@[expose, nolint defsWithUnderscore] def transitiveTournamentFin3 : Digraph (Fin 3) where
  Adj u v := u < v

@[simp] theorem transitiveTournamentFin3_adj (u v : Fin 3) :
    transitiveTournamentFin3.Adj u v ↔ u < v := Iff.rfl

@[nolint defsWithUnderscore]
instance instDecidableRelTransitiveTournamentFin3Adj :
    DecidableRel transitiveTournamentFin3.Adj := fun u v ↦
  inferInstanceAs (Decidable (u < v))

/-- **Counterexample to Algorithm 1 Lines 21–23 (`main.tex:1453-1455`)**: on
`transitiveTournamentFin3`, every vertex already has `inDegree + outDegree = 2` (so Lines 2–10
leave `T_3` unchanged), `0` is the unique source, and `2` is the unique sink
(`|source| = |sink| = 1`, entering Branch 4 at Line 21), yet `T_3.Adj 0 2` holds, so **no** subset
`S` of sink-to-source arcs can eliminate sources and sinks while keeping `addArcs T_3 S` oriented
(free of bi-directed edges). -/
theorem alg1_branch4_transitiveTournamentFin3_counterexample :
    transitiveTournamentFin3.IsOriented ∧
    (∀ v : Fin 3,
      transitiveTournamentFin3.inDegree v + transitiveTournamentFin3.outDegree v = 2) ∧
    (∀ v : Fin 3, transitiveTournamentFin3.IsSource v ↔ v = 0) ∧
    (∀ v : Fin 3, transitiveTournamentFin3.IsSink v ↔ v = 2) ∧
    ¬ ∃ S : Finset (Fin 3 × Fin 3),
        (∀ p ∈ S, transitiveTournamentFin3.IsSink p.1 ∧ transitiveTournamentFin3.IsSource p.2) ∧
        (addArcs transitiveTournamentFin3 S).IsOriented ∧
        HasNoSourceOrSink (addArcs transitiveTournamentFin3 S) := by
  have hor : transitiveTournamentFin3.IsOriented := fun u v h1 h2 ↦ lt_asymm h1 h2
  have hdeg : ∀ v : Fin 3,
      transitiveTournamentFin3.inDegree v + transitiveTournamentFin3.outDegree v = 2 := fun v ↦ by
    rw [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
    fin_cases v <;> decide
  have hsrc : ∀ v : Fin 3, transitiveTournamentFin3.IsSource v ↔ v = 0 := fun v ↦ by
    rw [Digraph.isSource_iff_inDegree_eq_zero, Digraph.inDegree_eq_card_filter]
    fin_cases v <;> decide
  have hsink : ∀ v : Fin 3, transitiveTournamentFin3.IsSink v ↔ v = 2 := fun v ↦ by
    rw [Digraph.isSink_iff_outDegree_eq_zero, Digraph.outDegree_eq_card_filter]
    fin_cases v <;> decide
  refine ⟨hor, hdeg, hsrc, hsink, ?_⟩
  rintro ⟨S, hS_sub, hS_or, hS_ns⟩
  obtain ⟨u, hu0⟩ := Digraph.isSourceFree_iff.mp hS_ns.1 0
  simp only [modifyArcs_adj, Finset.notMem_empty, not_false_eq_true, and_true, or_false] at hu0
  rcases hu0 with hlt | hmem
  · exact (Fin.not_lt_zero u) hlt
  · have h20 := hS_sub (u, 0) hmem
    have hu2 : u = 2 := (hsink u).mp h20.1
    subst hu2
    have h02_add : (addArcs transitiveTournamentFin3 S).Adj 0 2 :=
      Or.inl ⟨by decide, Finset.notMem_empty _⟩
    have h20_add : (addArcs transitiveTournamentFin3 S).Adj 2 0 := Or.inr (Or.inl hmem)
    exact hS_or h02_add h20_add

/-- **Repaired Algorithm 1 Branches 4 & 5 (Lines 21–27)**: on any finite oriented digraph `D`
without isolated vertices (`∀ x, ¬ (D.IsSource x ∧ D.IsSink x)`, guaranteed after Lines 2–10
whenever `|V| ≥ 3` and `D` has no isolated vertices), there exists a sink-to-source arc set `S`
such that `addArcs D S` is oriented and source/sink-free **if and only if** every source has a
non-adjacent sink and every sink has a non-adjacent source. -/
theorem alg1_branches4_5_addArcs_iff [Finite V] {D : Digraph V}
    (hD : D.IsOriented) (hno_iso : ∀ x : V, ¬ (D.IsSource x ∧ D.IsSink x)) :
    (∃ S : Finset (V × V),
      (∀ p ∈ S, D.IsSink p.1 ∧ D.IsSource p.2) ∧
      (addArcs D S).IsOriented ∧ HasNoSourceOrSink (addArcs D S)) ↔
    (∀ w : V, D.IsSource w → ∃ v : V, D.IsSink v ∧ ¬ D.Adj w v) ∧
      (∀ v : V, D.IsSink v → ∃ w : V, D.IsSource w ∧ ¬ D.Adj w v) := by
  classical
  cases nonempty_fintype V
  constructor
  · rintro ⟨S, hS_sub, hS_or, hS_ns⟩
    refine ⟨fun w hw ↦ ?_, fun v hv ↦ ?_⟩
    · obtain ⟨v, hvw⟩ := Digraph.isSourceFree_iff.mp hS_ns.1 w
      simp only [modifyArcs_adj, Finset.notMem_empty, not_false_eq_true, and_true, or_false] at hvw
      rcases hvw with hDvw | hmem
      · exact (hw v hDvw).elim
      · exact ⟨v, (hS_sub (v, w) hmem).1, fun hwv ↦
          hS_or (Or.inl ⟨hwv, Finset.notMem_empty _⟩) (Or.inr (Or.inl hmem))⟩
    · obtain ⟨w, hvw⟩ := Digraph.isSinkFree_iff.mp hS_ns.2 v
      simp only [modifyArcs_adj, Finset.notMem_empty, not_false_eq_true, and_true, or_false] at hvw
      rcases hvw with hDvw | hmem
      · exact (hv w hDvw).elim
      · exact ⟨w, (hS_sub (v, w) hmem).2, fun hwv ↦
          hS_or (Or.inl ⟨hwv, Finset.notMem_empty _⟩) (Or.inr (Or.inl hmem))⟩
  · rintro ⟨hsrc_cov, hsink_cov⟩
    let S : Finset (V × V) :=
      Finset.univ.filter fun p : V × V ↦ D.IsSink p.1 ∧ D.IsSource p.2 ∧ ¬ D.Adj p.2 p.1
    refine ⟨S, fun p hp ↦ ⟨(Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2.1⟩, ?_,
      ⟨?_, ?_⟩⟩
    · refine modifyArcs_isOriented hD (fun _ h ↦ (Finset.notMem_empty _ h).elim)
        (fun p hp ↦ (Finset.mem_filter.mp hp).2.2.2)
        (fun p hp hsym ↦ hno_iso p.1 ⟨(Finset.mem_filter.mp hsym).2.2.1,
          (Finset.mem_filter.mp hp).2.1⟩)
        (fun _ _ h ↦ Finset.notMem_empty _ h)
    · rw [Digraph.isSourceFree_iff]
      intro w
      by_cases hw : D.IsSource w
      · obtain ⟨v, hv, hna⟩ := hsrc_cov w hw
        exact ⟨v, Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hw, hna⟩))⟩
      · obtain ⟨u, huw⟩ : ∃ u, D.Adj u w := by
          by_contra hnone; push Not at hnone; exact hw hnone
        exact ⟨u, Or.inl ⟨huw, Finset.notMem_empty _⟩⟩
    · rw [Digraph.isSinkFree_iff]
      intro v
      by_cases hv : D.IsSink v
      · obtain ⟨w, hw, hna⟩ := hsink_cov v hv
        exact ⟨w, Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hw, hna⟩))⟩
      · obtain ⟨w, hvw⟩ : ∃ w, D.Adj v w := by
          by_contra hnone; push Not at hnone; exact hv hnone
        exact ⟨w, Or.inl ⟨hvw, Finset.notMem_empty _⟩⟩

/-- Algorithm 1 on `directedHypercubeGraph n` (`2 ≤ n`): adding `(fun _ ↦ 1, 0)` eliminates
all sources and sinks while preserving orientation. -/
theorem directedHypercubeGraph_alg1_elim {n : ℕ} (hn : 2 ≤ n) :
    let D' := addArc (directedHypercubeGraph n) (fun _ ↦ 1) 0
    D'.IsOriented ∧ HasNoSourceOrSink D' := by
  intro D'
  have hne : (fun _ : Fin n ↦ (1 : Fin 2)) ≠ 0 :=
    fun h ↦ by have h0 := congrFun h ⟨0, by omega⟩; simp at h0
  have hnoadj : ¬ (directedHypercubeGraph n).Adj 0 (fun _ ↦ 1) := fun h ↦ by
    have h1 : hammingDist (0 : Fin n → Fin 2) (fun _ ↦ 1) = 1 := h.1
    rw [hammingDist, Finset.filter_true_of_mem (fun _ _ ↦ by simp), Finset.card_univ,
      Fintype.card_fin] at h1; omega
  have hle : directedHypercubeGraph n ≤ D' := fun _ _ h ↦ Or.inl h
  refine ⟨addArc_isOriented (directedHypercubeGraph_isOriented n) hne hnoadj,
    (hasNoSourceOrSink_iff D').mpr fun x ↦ ⟨?_, ?_⟩⟩
  · by_cases hx : x = 0
    · subst hx; exact Digraph.inDegree_pos_iff.mpr ⟨fun _ ↦ 1, Or.inr ⟨rfl, rfl⟩⟩
    · refine lt_of_lt_of_le (Nat.pos_of_ne_zero fun h0 ↦ hx ?_) (Digraph.inDegree_mono hle x)
      exact (isSource_directedHypercubeGraph_iff n x).mp
        (Digraph.isSource_iff_inDegree_eq_zero.mpr h0)
  · by_cases hx : x = fun _ ↦ 1
    · subst hx; exact Digraph.outDegree_pos_iff.mpr ⟨0, Or.inr ⟨rfl, rfl⟩⟩
    · refine lt_of_lt_of_le (Nat.pos_of_ne_zero fun h0 ↦ hx ?_) (Digraph.outDegree_mono hle x)
      exact (isSink_directedHypercubeGraph_iff n x).mp
        (Digraph.isSink_iff_outDegree_eq_zero.mpr h0)

private theorem binomialRandomMeasure_isLoopless_eq_one (V : Type*) [Countable V]
    (p : unitInterval) :
    Digraph.binomialRandomMeasure V p {D : Digraph V | D.IsLoopless} = 1 :=
  Digraph.binomialRandomMeasure_isLoopless p

private lemma binomialRandomMeasure_real_star {V : Type*} [Fintype V] (p : unitInterval) (v : V)
    (g : V → V × V) (hg : Function.Injective g) (hne : ∀ u, u ≠ v → (g u).1 ≠ (g u).2)
    (E : Set (Digraph V))
    (hE : ∀ D : Digraph V, D.IsLoopless → (D ∈ E ↔ ∀ u ≠ v, g u ∉ D.arcSet)) :
    (Digraph.binomialRandomMeasure V p).real E = (1 - (p : ℝ)) ^ (Fintype.card V - 1) := by
  classical
  let C : Finset (V × V) := (Finset.univ.erase v).image g
  have hC_off : (C : Set (V × V)) ⊆ Digraph.offDiagSet V := fun q hq ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    exact hne u (Finset.mem_erase.mp hu).1
  have hae : E =ᵐ[Digraph.binomialRandomMeasure V p]
      {D : Digraph V | Disjoint (C : Set (V × V)) D.arcSet} := by
    filter_upwards [Digraph.ae_isLoopless_binomialRandomMeasure (V := V) p] with D hloop
    rw [hE D hloop, Set.disjoint_left]
    refine ⟨fun h q hq hadj ↦ ?_, fun h u huv hadj ↦
      h (Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩, rfl⟩) hadj⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    exact h u (Finset.mem_erase.mp hu).1 hadj
  rw [MeasureTheory.measureReal_def, MeasureTheory.measure_congr hae,
    ← MeasureTheory.measureReal_def, Digraph.binomialRandomMeasure_real_disjoint_arcSet p hC_off,
    Finset.card_image_of_injective _ hg, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ]

/-- Probability that `v` is a source under `Digraph.binomialRandomMeasure V p`. -/
theorem binomialRandomMeasure_real_isSource {V : Type*} [Fintype V] (p : unitInterval) (v : V) :
    (Digraph.binomialRandomMeasure V p).real {D : Digraph V | D.IsSource v} =
      (1 - (p : ℝ)) ^ (Fintype.card V - 1) :=
  binomialRandomMeasure_real_star p v (·, v) (fun _ _ h ↦ (Prod.mk.inj h).1) (fun _ h ↦ h) _
    fun D hloop ↦ by
      simp only [Set.mem_ofPred_eq, Digraph.isSource_iff, Digraph.mem_arcSet_iff]
      exact ⟨fun h u _ ↦ h u, fun h u hadj ↦ h u (hloop.ne_of_adj hadj) hadj⟩

/-- Probability that `v` is a sink under `Digraph.binomialRandomMeasure V p`. -/
theorem binomialRandomMeasure_real_isSink {V : Type*} [Fintype V] (p : unitInterval) (v : V) :
    (Digraph.binomialRandomMeasure V p).real {D : Digraph V | D.IsSink v} =
      (1 - (p : ℝ)) ^ (Fintype.card V - 1) :=
  binomialRandomMeasure_real_star p v (v, ·) (fun _ _ h ↦ (Prod.mk.inj h).2) (fun _ h ↦ h.symm) _
    fun D hloop ↦ by
      simp only [Set.mem_ofPred_eq, Digraph.isSink_iff, Digraph.mem_arcSet_iff]
      exact ⟨fun h u _ ↦ h u, fun h u hadj ↦ h u (hloop.ne_of_adj hadj).symm hadj⟩

/-- Source/sink probabilities in the Sec. S.5.B.2 directed $G_{n,p}$ (`p = 4 / 5`). -/
theorem binomialRandomMeasure_real_isSource_pointEight {V : Type*} [Fintype V] (v : V) :
    let p8 : unitInterval := ⟨4 / 5, by norm_num, by norm_num⟩
    (Digraph.binomialRandomMeasure V p8).real {D : Digraph V | D.IsSource v} =
        (1 / 5 : ℝ) ^ (Fintype.card V - 1) ∧
      (Digraph.binomialRandomMeasure V p8).real {D : Digraph V | D.IsSink v} =
        (1 / 5 : ℝ) ^ (Fintype.card V - 1) := by
  intro p8; rw [binomialRandomMeasure_real_isSource, binomialRandomMeasure_real_isSink]
  norm_num [p8]
end AlgorithmOne
end Papers.arxiv_2509_00913
end
