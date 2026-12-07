module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bergamaschi, Sara Venturini,
   Francesco Tudisco, Francesco Rinaldi, "An Efficient Network-aware Direct Search Method for
   Influence Maximization", arXiv:2508.12164 (v2), https://arxiv.org/abs/2508.12164. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TauCeti.Order.Lattice.Submodular
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The General Information Propagation (GIP) Model and Algorithm 1

Formalizes Section 3, Section 3.2 (`GIP Model`), Algorithm 1 (`propalgo`), and non-submodularity
of GIP influence (Sections 5–6) of Bergamaschi, Venturini, Tudisco, and Rinaldi,
*An Efficient Network-aware Direct Search Method for Influence Maximization* (arXiv:2508.12164v2),
using standard Lean axioms.

## Main declarations

* `IsGraphWeight`, `avgEdgeWeight`: graph weight admissibility, `\alpha`, edge-sum identity.
* `gipClip`, `gipLowerBound`, `gipUpperBound`: clipping `f_{j,t}` and threshold bounds.
* `gipState`, `gipNodeInfluence`, `gipTotalInfluence`, `gipSetInfluence`: GIP trajectory
  `\eqref{gip}`, infinite-horizon objective `\eqref{obj}`, summability, and monotonicity.
* `activeNodes`, `potentialNodes`, `gipPropStep`, `gipPropIterate`: repaired Algorithm 1
  (`gipPropIterate_invariant`, `gipPropIterate_terminates`).
* `gipPropStepLiteral`, `gipPropIterateLiteral`, `literalAlg1_omits_initial_seed`,
  `literalAlg1_shifted_threshold`: literal Algorithm 1 errata witnesses.
* `exists_gipSetInfluence_not_isSubmodular`: non-submodularity on `path3Graph`.

## Formalization Notes

Algorithm 1 (`\label{propalgo}`, lines 231–255) has two literal discrepancies: (1) line 238 sets
`s ← 0` and only adds `(1 - \gamma)^{t+1} x_j(t+1)`, omitting `\sum_j x_j(0)` in `\eqref{obj}`;
(2) line 244 writes `f_{j,t}` instead of `f_{j,t+1}` as in `\eqref{gip}`.
-/

public section

namespace Papers.arxiv_2508_12164

open Filter Finset
open scoped Topology

section GraphWeights

variable {V : Type*}

/-- Valid edge-weight matrix for an undirected simple graph: nonnegative, symmetric, and
strictly positive iff the two vertices are adjacent. -/
def IsGraphWeight (G : SimpleGraph V) (W : V → V → ℝ) : Prop :=
  (∀ i j, 0 ≤ W i j) ∧ (∀ i j, W i j = W j i) ∧ (∀ i j, 0 < W i j ↔ G.Adj i j)

/-- Unapplied definitional characterization of `IsGraphWeight`. -/
theorem isGraphWeight_def (G : SimpleGraph V) (W : V → V → ℝ) : IsGraphWeight G W ↔
    (∀ i j, 0 ≤ W i j) ∧ (∀ i j, W i j = W j i) ∧ (∀ i j, 0 < W i j ↔ G.Adj i j) := Iff.rfl

/-- Simp characterization of `IsGraphWeight`. -/
@[simp] theorem isGraphWeight_iff (G : SimpleGraph V) (W : V → V → ℝ) : IsGraphWeight G W ↔
    (∀ i j, 0 ≤ W i j) ∧ (∀ i j, W i j = W j i) ∧ (∀ i j, 0 < W i j ↔ G.Adj i j) := Iff.rfl

/-- Nonnegativity of entries of a valid graph weight matrix. -/
theorem IsGraphWeight.nonneg {G : SimpleGraph V} {W : V → V → ℝ} (hW : IsGraphWeight G W)
    (i j : V) : 0 ≤ W i j := hW.1 i j

/-- Symmetry of a valid graph weight matrix. -/
theorem IsGraphWeight.symm {G : SimpleGraph V} {W : V → V → ℝ} (hW : IsGraphWeight G W)
    (i j : V) : W i j = W j i := hW.2.1 i j

/-- Positive weight iff adjacency in `G`. -/
theorem IsGraphWeight.adj_iff {G : SimpleGraph V} {W : V → V → ℝ} (hW : IsGraphWeight G W)
    (i j : V) : 0 < W i j ↔ G.Adj i j := hW.2.2 i j

/-- Non-adjacent vertex pairs have zero weight. -/
theorem IsGraphWeight.eq_zero_of_not_adj {G : SimpleGraph V} {W : V → V → ℝ}
    (hW : IsGraphWeight G W) {i j : V} (hadj : ¬G.Adj i j) : W i j = 0 :=
  le_antisymm (not_lt.mp ((hW.adj_iff i j).not.mpr hadj)) (hW.nonneg i j)

/-- Diagonal entries vanish by looplessness of `G`. -/
theorem IsGraphWeight.diag_zero {G : SimpleGraph V} {W : V → V → ℝ} (hW : IsGraphWeight G W)
    (i : V) : W i i = 0 := hW.eq_zero_of_not_adj (G.loopless.irrefl i)

/-- Average edge weight `\alpha` via neighbor sums and total degree. -/
noncomputable def avgEdgeWeight [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) : ℝ :=
  (∑ i : V, ∑ j ∈ G.neighborFinset i, W i j) / (∑ i : V, (G.neighborFinset i).card : ℝ)

/-- Unapplied definitional equality for `avgEdgeWeight`. -/
theorem avgEdgeWeight_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    avgEdgeWeight G = fun W ↦ (∑ i : V, ∑ j ∈ G.neighborFinset i, W i j) /
      (∑ i : V, (G.neighborFinset i).card : ℝ) := (rfl)

/-- Applied evaluation rule for `avgEdgeWeight`. -/
@[simp] theorem avgEdgeWeight_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) : avgEdgeWeight G W = (∑ i : V, ∑ j ∈ G.neighborFinset i, W i j) /
      (∑ i : V, (G.neighborFinset i).card : ℝ) := (rfl)

private lemma dart_edge_fiber_eq_pair [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(u, v)) =
      {⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} := by
  ext ⟨⟨a, b⟩, hab⟩
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | h <;> rw [h] <;> [rfl; exact Sym2.eq_swap]⟩
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Double-counting identity: summing symmetric `W` over neighbor sets equals `2` times the sum
over undirected edges `G.edgeFinset`. -/
theorem sum_neighborFinset_eq_two_mul_sum_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (hsymm : ∀ i j, W i j = W j i) :
    (∑ i : V, ∑ j ∈ G.neighborFinset i, W i j) =
      2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨W, hsymm⟩ e := by
  classical
  have h1 : (∑ d : G.Dart, W d.fst d.snd) = ∑ i : V, ∑ j ∈ G.neighborFinset i, W i j := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.fst) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_bij (fun d _ ↦ d.snd)
      (fun d hd ↦ (G.mem_neighborFinset i d.snd).mpr <| by
        simpa [(Finset.mem_filter.mp hd).2] using d.adj)
      (fun d₁ hd₁ d₂ hd₂ hsnd ↦ SimpleGraph.Dart.ext _ _
        (Prod.ext ((Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm) hsnd))
      (fun j hj ↦ ⟨⟨(i, j), (G.mem_neighborFinset i j).mp hj⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2])
  have h2 : (∑ d : G.Dart, W d.fst d.snd) = 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨W, hsymm⟩ e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := SimpleGraph.Dart.edge) (t := G.edgeFinset)
      (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      have hne : (⟨(u, v), huv⟩ : G.Dart) ≠ ⟨(v, u), huv.symm⟩ := fun h ↦
        G.ne_of_adj huv (congrArg (fun d : G.Dart ↦ d.fst) h)
      rw [dart_edge_fiber_eq_pair huv, Finset.sum_pair hne]
      change W u v + W v u = 2 * W u v; rw [hsymm v u, two_mul]
  exact h1.symm.trans h2

/-- Agreement of `avgEdgeWeight` with the undirected edge average in eq. `\eqref{treshold-bound}`
when `W` is symmetric. -/
theorem avgEdgeWeight_eq_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (hsymm : ∀ i j, W i j = W j i) : avgEdgeWeight G W =
      (∑ e ∈ G.edgeFinset, Sym2.lift ⟨W, hsymm⟩ e) / (G.edgeFinset.card : ℝ) := by
  rw [avgEdgeWeight_apply, sum_neighborFinset_eq_two_mul_sum_edgeFinset G W hsymm]
  have hnat : (∑ i : V, (G.neighborFinset i).card) = 2 * G.edgeFinset.card := by
    simpa only [SimpleGraph.card_neighborFinset_eq_degree] using G.sum_degrees_eq_twice_card_edges
  have hdeg : (∑ i : V, (G.neighborFinset i).card : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast hnat
  rw [hdeg, mul_div_mul_left _ _ two_ne_zero]

/-- Nonnegativity of `avgEdgeWeight` when all entries of `W` are nonnegative. -/
theorem avgEdgeWeight_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : V → V → ℝ} (hW : ∀ i j, 0 ≤ W i j) : 0 ≤ avgEdgeWeight G W :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hW i j)
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Positivity of `avgEdgeWeight` on a connected nontrivial finite graph with `IsGraphWeight`. -/
theorem avgEdgeWeight_pos [Fintype V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : V → V → ℝ} (hG : G.Connected) (hW : IsGraphWeight G W) : 0 < avgEdgeWeight G W := by
  rw [avgEdgeWeight_apply]; obtain ⟨v⟩ := hG.nonempty
  have hdeg : 0 < (G.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hG.preconnected.degree_pos_of_nontrivial v
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hdeg
  exact div_pos
    (Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hW.nonneg i j)
      ⟨v, Finset.mem_univ v, Finset.sum_pos' (fun j _ ↦ hW.nonneg v j)
        ⟨u, hu, (hW.adj_iff v u).mpr ((G.mem_neighborFinset v u).mp hu)⟩⟩)
    (Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _) ⟨v, Finset.mem_univ v, Nat.cast_pos.mpr hdeg⟩)

end GraphWeights

section ClipAndBounds

variable {V : Type*}

/-- Piecewise clipping map `f_{j,t}(x)` from eq. `\eqref{gip}`. -/
noncomputable def gipClip (l h x : ℝ) : ℝ := if x < l then 0 else if x < h then x else h

/-- Unapplied definitional equality for `gipClip`. -/
theorem gipClip_def : gipClip = fun l h x ↦ if x < l then 0 else if x < h then x else h := (rfl)

/-- Applied evaluation rule for `gipClip`. -/
theorem gipClip_apply (l h x : ℝ) :
    gipClip l h x = if x < l then 0 else if x < h then x else h := (rfl)

/-- Below `l`, `gipClip l h x = 0`. -/
@[simp] theorem gipClip_of_lt {l h x : ℝ} (hx : x < l) : gipClip l h x = 0 := by
  rw [gipClip_apply, ite_eq_left_iff.mpr fun hn ↦ absurd hx hn]

/-- Inside `[l, h)`, `gipClip l h x = x`. -/
@[simp] theorem gipClip_of_mem {l h x : ℝ} (hl : l ≤ x) (hh : x < h) : gipClip l h x = x := by
  rw [gipClip_apply, ite_eq_right_iff.mpr fun hlt ↦ absurd hl (not_le_of_gt hlt),
    ite_eq_left_iff.mpr fun hn ↦ absurd hh hn]

/-- At or above `h` (and `l ≤ x`), `gipClip l h x = h`. -/
@[simp] theorem gipClip_of_ge {l h x : ℝ} (hl : l ≤ x) (hh : h ≤ x) : gipClip l h x = h := by
  rw [gipClip_apply, ite_eq_right_iff.mpr fun hlt ↦ absurd hl (not_le_of_gt hlt),
    ite_eq_right_iff.mpr fun hht ↦ absurd hh (not_le_of_gt hht)]

/-- Nonnegativity of `gipClip` when `0 ≤ l` and `0 ≤ h`. -/
theorem gipClip_nonneg {l h x : ℝ} (hl : 0 ≤ l) (hh : 0 ≤ h) : 0 ≤ gipClip l h x := by
  rw [gipClip_apply]; split_ifs <;> linarith

/-- Upper bound `gipClip l h x ≤ h` when `0 ≤ h`. -/
theorem gipClip_le {l h x : ℝ} (hh : 0 ≤ h) : gipClip l h x ≤ h := by
  rw [gipClip_apply]; split_ifs <;> linarith

/-- Clipping never exceeds a nonnegative input `x`. -/
theorem gipClip_le_self {l h x : ℝ} (hx : 0 ≤ x) : gipClip l h x ≤ x := by
  rw [gipClip_apply]; split_ifs <;> linarith

/-- Zero clips to `0` whenever `0 ≤ h`. -/
@[simp] theorem gipClip_zero {l h : ℝ} (hh : 0 ≤ h) : gipClip l h 0 = 0 := by
  rw [gipClip_apply]; split_ifs <;> linarith

/-- Monotonicity of `gipClip l h` when `0 ≤ l ≤ h`. -/
theorem gipClip_mono {l h x y : ℝ} (hl : 0 ≤ l) (hlh : l ≤ h) (hxy : x ≤ y) :
    gipClip l h x ≤ gipClip l h y := by
  rw [gipClip_apply, gipClip_apply]; split_ifs <;> linarith

/-- Positive clipped output implies the input meets `l`. -/
theorem le_of_gipClip_pos {l h x : ℝ} (hx : 0 < gipClip l h x) : l ≤ x := by
  by_contra hlt; rw [not_le] at hlt; rw [gipClip_of_lt hlt] at hx; exact lt_irrefl 0 hx

/-- Lower threshold schedule `l_{j,t} = (\theta_{l,j} \alpha)^t l_{j,0}` from
`\eqref{treshold-bound}`. -/
noncomputable def gipLowerBound (α : ℝ) (θl l₀ : V → ℝ) (j : V) (t : ℕ) : ℝ :=
  (θl j * α) ^ t * l₀ j

/-- Unapplied definitional equality for `gipLowerBound`. -/
theorem gipLowerBound_def (α : ℝ) (θl l₀ : V → ℝ) :
    gipLowerBound α θl l₀ = fun j t ↦ (θl j * α) ^ t * l₀ j := (rfl)

/-- Applied evaluation rule for `gipLowerBound`. -/
@[simp] theorem gipLowerBound_apply (α : ℝ) (θl l₀ : V → ℝ) (j : V) (t : ℕ) :
    gipLowerBound α θl l₀ j t = (θl j * α) ^ t * l₀ j := (rfl)

/-- Upper threshold schedule `h_{j,t} = \theta_{h,j} \theta_{l,j}^{t-1} \alpha^t h_{j,0}` from
`\eqref{treshold-bound}`. -/
noncomputable def gipUpperBound (α : ℝ) (θl θh h₀ : V → ℝ) (j : V) (t : ℕ) : ℝ :=
  θh j * θl j ^ (t - 1) * α ^ t * h₀ j

/-- Unapplied definitional equality for `gipUpperBound`. -/
theorem gipUpperBound_def (α : ℝ) (θl θh h₀ : V → ℝ) :
    gipUpperBound α θl θh h₀ = fun j t ↦ θh j * θl j ^ (t - 1) * α ^ t * h₀ j := (rfl)

/-- Applied evaluation rule for `gipUpperBound`. -/
@[simp] theorem gipUpperBound_apply (α : ℝ) (θl θh h₀ : V → ℝ) (j : V) (t : ℕ) :
    gipUpperBound α θl θh h₀ j t = θh j * θl j ^ (t - 1) * α ^ t * h₀ j := (rfl)

/-- Nonnegativity of `gipLowerBound`. -/
theorem gipLowerBound_nonneg {α : ℝ} {θl l₀ : V → ℝ} {j : V} (hα : 0 ≤ α) (hθl : 0 ≤ θl j)
    (hl₀ : 0 ≤ l₀ j) (t : ℕ) : 0 ≤ gipLowerBound α θl l₀ j t := by
  rw [gipLowerBound_apply]; positivity

/-- Nonnegativity of `gipUpperBound`. -/
theorem gipUpperBound_nonneg {α : ℝ} {θl θh h₀ : V → ℝ} {j : V} (hα : 0 ≤ α) (hθl : 0 ≤ θl j)
    (hθh : 0 ≤ θh j) (hh₀ : 0 ≤ h₀ j) (t : ℕ) : 0 ≤ gipUpperBound α θl θh h₀ j t := by
  rw [gipUpperBound_apply]; positivity

/-- For `t ≥ 1`, `gipLowerBound ≤ gipUpperBound` under `0 ≤ \alpha`, `0 ≤ \theta_l ≤ \theta_h`,
and `0 < l₀ ≤ h₀`. -/
theorem gipLowerBound_le_gipUpperBound {α : ℝ} {θl θh l₀ h₀ : V → ℝ} {j : V} {t : ℕ}
    (ht : 1 ≤ t) (hα : 0 ≤ α) (hθl : 0 ≤ θl j) (hθlh : θl j ≤ θh j) (hl₀ : 0 < l₀ j)
    (hlh₀ : l₀ j ≤ h₀ j) : gipLowerBound α θl l₀ j t ≤ gipUpperBound α θl θh h₀ j t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [gipLowerBound_apply, gipUpperBound_apply, Nat.add_sub_cancel]
  have heq1 : (θl j * α) ^ (k + 1) * l₀ j = θl j * (θl j ^ k * α ^ (k + 1) * l₀ j) := by
    rw [mul_pow, pow_succ (θl j) k]; ring
  have heq2 : θh j * θl j ^ k * α ^ (k + 1) * h₀ j =
      θh j * (θl j ^ k * α ^ (k + 1) * h₀ j) := by ring
  rw [heq1, heq2]
  have hterm : 0 ≤ θl j ^ k * α ^ (k + 1) * l₀ j := by have := hl₀.le; positivity
  exact mul_le_mul hθlh (mul_le_mul_of_nonneg_left hlh₀ (by positivity)) hterm (hθl.trans hθlh)

/-- `gipLowerBound` converges to `0` as `t → ∞` when `0 ≤ \theta_{l,j} \alpha < 1`. -/
theorem tendsto_gipLowerBound {α : ℝ} {θl l₀ : V → ℝ} {j : V} (hα : 0 ≤ α) (hθl : 0 ≤ θl j)
    (hconv : θl j * α < 1) : Tendsto (gipLowerBound α θl l₀ j) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hθl hα) hconv).mul_const (l₀ j)
  rw [zero_mul] at h; exact h.congr fun t ↦ (gipLowerBound_apply α θl l₀ j t).symm

/-- `gipUpperBound` converges to `0` as `t → ∞` when `0 ≤ \theta_{l,j} \alpha < 1`. -/
theorem tendsto_gipUpperBound {α : ℝ} {θl θh h₀ : V → ℝ} {j : V} (hα : 0 ≤ α) (hθl : 0 ≤ θl j)
    (hconv : θl j * α < 1) : Tendsto (gipUpperBound α θl θh h₀ j) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hmul : Tendsto (fun k : ℕ ↦ (θh j * α * h₀ j) * (θl j * α) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hθl hα) hconv).const_mul _
  refine hmul.congr fun k ↦ ?_
  simp only [gipUpperBound_apply, Nat.add_sub_cancel]; rw [mul_pow, pow_succ α k]; ring

end ClipAndBounds

section Dynamics

variable {V : Type*}

/-- Discrete-time GIP state evolution `x(t)` from eq. `\eqref{gip}`. -/
noncomputable def gipState [Fintype V] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (x₀ : V → ℝ) :
    ℕ → V → ℝ
  | 0 => x₀
  | t + 1 => fun j ↦ gipClip (l j (t + 1)) (h j (t + 1))
      (∑ i : V, W i j * gipState W l h x₀ t i)

/-- At `t = 0`, `gipState` equals `x₀`. -/
@[simp] theorem gipState_zero [Fintype V] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (x₀ : V → ℝ) :
    gipState W l h x₀ 0 = x₀ := (rfl)

/-- Unapplied recurrence step for `gipState` at `t + 1`. -/
theorem gipState_succ [Fintype V] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (x₀ : V → ℝ) (t : ℕ) :
    gipState W l h x₀ (t + 1) =
      fun j ↦ gipClip (l j (t + 1)) (h j (t + 1)) (∑ i : V, W i j * gipState W l h x₀ t i) :=
  (rfl)

/-- Applied recurrence step for `gipState` at `t + 1`. -/
@[simp] theorem gipState_succ_apply [Fintype V] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (x₀ : V → ℝ)
    (t : ℕ) (j : V) : gipState W l h x₀ (t + 1) j =
      gipClip (l j (t + 1)) (h j (t + 1)) (∑ i : V, W i j * gipState W l h x₀ t i) := (rfl)

/-- For `t ≥ 1`, `gipState` is nonnegative whenever thresholds for `t ≥ 1` are nonnegative. -/
theorem gipState_nonneg_of_pos [Fintype V] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (x₀ : V → ℝ)
    (hl : ∀ j t, 1 ≤ t → 0 ≤ l j t) (hh : ∀ j t, 1 ≤ t → 0 ≤ h j t) :
    ∀ {t}, 1 ≤ t → ∀ j, 0 ≤ gipState W l h x₀ t j := by
  intro t ht j; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; rw [gipState_succ_apply]
  exact gipClip_nonneg (hl j (k + 1) (Nat.succ_pos k)) (hh j (k + 1) (Nat.succ_pos k))

/-- Nonnegativity of `gipState` for all `t ≥ 0`. -/
theorem gipState_nonneg [Fintype V] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (x₀ : V → ℝ)
    (hx : ∀ j, 0 ≤ x₀ j) (hl : ∀ j t, 1 ≤ t → 0 ≤ l j t)
    (hh : ∀ j t, 1 ≤ t → 0 ≤ h j t) (t : ℕ) (j : V) : 0 ≤ gipState W l h x₀ t j := by
  cases t with
  | zero => exact hx j
  | succ k => exact gipState_nonneg_of_pos W l h x₀ hl hh (Nat.succ_pos k) j

/-- For `t ≥ 1`, `gipState W l h x₀ t j ≤ h j t` when `0 ≤ h j t`. -/
theorem gipState_le_upper [Fintype V] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (x₀ : V → ℝ)
    (hh : ∀ j t, 1 ≤ t → 0 ≤ h j t) {t : ℕ} (ht : 1 ≤ t) (j : V) :
    gipState W l h x₀ t j ≤ h j t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; rw [gipState_succ_apply]
  exact gipClip_le (hh j (k + 1) (Nat.succ_pos k))

/-- Monotonicity of `gipState` in `x₀` when `W ≥ 0` and `0 ≤ l ≤ h` for `t ≥ 1`. -/
theorem gipState_mono [Fintype V] {W : V → V → ℝ} {l h : V → ℕ → ℝ} {x₀ y₀ : V → ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (hl : ∀ j t, 1 ≤ t → 0 ≤ l j t)
    (hlh : ∀ j t, 1 ≤ t → l j t ≤ h j t) (hxy : ∀ j, x₀ j ≤ y₀ j) :
    ∀ t j, gipState W l h x₀ t j ≤ gipState W l h y₀ t j := by
  intro t; induction t with
  | zero => exact hxy
  | succ k ih =>
      intro j; rw [gipState_succ_apply, gipState_succ_apply]
      exact gipClip_mono (hl j (k + 1) (Nat.succ_pos k)) (hlh j (k + 1) (Nat.succ_pos k))
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ih i) (hW i j))

/-- Discounted influence `s_j(x₀) = ∑' t, (1 - \gamma)^t x_j(t)` on node `j` (line 129). -/
noncomputable def gipNodeInfluence [Fintype V] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (γ : ℝ)
    (x₀ : V → ℝ) (j : V) : ℝ := ∑' t : ℕ, (1 - γ) ^ t * gipState W l h x₀ t j

/-- Unapplied definitional equality for `gipNodeInfluence`. -/
theorem gipNodeInfluence_def [Fintype V] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (γ : ℝ)
    (x₀ : V → ℝ) :
    gipNodeInfluence W l h γ x₀ = fun j ↦ ∑' t : ℕ, (1 - γ) ^ t * gipState W l h x₀ t j := (rfl)

/-- Applied evaluation rule for `gipNodeInfluence`. -/
@[simp] theorem gipNodeInfluence_apply [Fintype V] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (γ : ℝ)
    (x₀ : V → ℝ) (j : V) :
    gipNodeInfluence W l h γ x₀ j = ∑' t : ℕ, (1 - γ) ^ t * gipState W l h x₀ t j := (rfl)

/-- Cumulative network influence `s(x₀) = ∑_j s_j(x₀)` from eq. `\eqref{obj}`. -/
noncomputable def gipTotalInfluence [Fintype V] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (γ : ℝ)
    (x₀ : V → ℝ) : ℝ := ∑ j : V, gipNodeInfluence W l h γ x₀ j

/-- Unapplied definitional equality for `gipTotalInfluence`. -/
theorem gipTotalInfluence_def [Fintype V] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (γ : ℝ) :
    gipTotalInfluence W l h γ = fun x₀ ↦ ∑ j : V, gipNodeInfluence W l h γ x₀ j := (rfl)

/-- Applied evaluation rule for `gipTotalInfluence`. -/
@[simp] theorem gipTotalInfluence_apply [Fintype V] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (γ : ℝ)
    (x₀ : V → ℝ) : gipTotalInfluence W l h γ x₀ = ∑ j : V, gipNodeInfluence W l h γ x₀ j := (rfl)

/-- Seed-set influence `s(h₀ \odot z_S)` from eq. `\eqref{final}`. -/
noncomputable def gipSetInfluence [Fintype V] [DecidableEq V] (W : V → V → ℝ)
    (l h : V → ℕ → ℝ) (γ : ℝ) (h₀ : V → ℝ) (S : Finset V) : ℝ :=
  gipTotalInfluence W l h γ (fun j ↦ if j ∈ S then h₀ j else 0)

/-- Unapplied definitional equality for `gipSetInfluence`. -/
theorem gipSetInfluence_def [Fintype V] [DecidableEq V] (W : V → V → ℝ) (l h : V → ℕ → ℝ)
    (γ : ℝ) (h₀ : V → ℝ) : gipSetInfluence W l h γ h₀ =
      fun S ↦ gipTotalInfluence W l h γ (fun j ↦ if j ∈ S then h₀ j else 0) := (rfl)

/-- Applied evaluation rule for `gipSetInfluence`. -/
@[simp] theorem gipSetInfluence_apply [Fintype V] [DecidableEq V] (W : V → V → ℝ)
    (l h : V → ℕ → ℝ) (γ : ℝ) (h₀ : V → ℝ) (S : Finset V) :
    gipSetInfluence W l h γ h₀ S =
      gipTotalInfluence W l h γ (fun j ↦ if j ∈ S then h₀ j else 0) := (rfl)

/-- Geometric summability of the discounted trajectory when `0 ≤ \gamma ≤ 1` and `h` is
bounded by `gipUpperBound` with `\theta_{l,j} \alpha < 1`. -/
theorem summable_gipState_of_upper [Fintype V] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (x₀ : V → ℝ)
    {α γ : ℝ} {θl θh h₀ : V → ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hl : ∀ j t, 1 ≤ t → 0 ≤ l j t) (hh : ∀ j t, 1 ≤ t → 0 ≤ h j t)
    (hle : ∀ j t, 1 ≤ t → h j t ≤ gipUpperBound α θl θh h₀ j t)
    (hα : 0 ≤ α) (hθl : ∀ j, 0 ≤ θl j) (hconv : ∀ j, θl j * α < 1) (j : V) :
    Summable fun t : ℕ ↦ (1 - γ) ^ t * gipState W l h x₀ t j := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg (sub_nonneg.mpr hγ₁) (k + 1))
      (gipState_nonneg_of_pos W l h x₀ hl hh (Nat.succ_pos k) j))
    (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (mul_nonneg (hθl j) hα) (hconv j)).mul_left (θh j * α * h₀ j))
  have hpow : (1 - γ) ^ (k + 1) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hγ₁) (sub_le_self 1 hγ₀)
  have hstate := (gipState_le_upper W l h x₀ hh (Nat.succ_pos k) j).trans
    (hle j (k + 1) (Nat.succ_pos k))
  have hst_nn := gipState_nonneg_of_pos W l h x₀ hl hh (Nat.succ_pos k) j
  refine ((mul_le_mul hpow hstate hst_nn zero_le_one).trans_eq (one_mul _)).trans_eq ?_
  simp only [gipUpperBound_apply, Nat.add_sub_cancel]; rw [mul_pow, pow_succ α k]; ring

/-- Geometric summability of the discounted node trajectory under `gipLowerBound` and
`gipUpperBound`. -/
theorem summable_gipState_geom [Fintype V] (W : V → V → ℝ) {α γ : ℝ} {θl θh l₀ h₀ : V → ℝ}
    (x₀ : V → ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hα : 0 ≤ α) (hθl : ∀ j, 0 ≤ θl j)
    (hθlh : ∀ j, θl j ≤ θh j) (hl₀ : ∀ j, 0 < l₀ j) (hlh₀ : ∀ j, l₀ j ≤ h₀ j)
    (hconv : ∀ j, θl j * α < 1) (j : V) :
    Summable fun t : ℕ ↦
      (1 - γ) ^ t * gipState W (gipLowerBound α θl l₀) (gipUpperBound α θl θh h₀) x₀ t j :=
  summable_gipState_of_upper W (gipLowerBound α θl l₀) (gipUpperBound α θl θh h₀) x₀
    hγ₀ hγ₁ (fun j _ _ ↦ gipLowerBound_nonneg hα (hθl j) (hl₀ j).le _)
    (fun j _ _ ↦ gipUpperBound_nonneg hα (hθl j) ((hθl j).trans (hθlh j))
      ((hl₀ j).le.trans (hlh₀ j)) _) (fun _ _ _ ↦ le_rfl) hα hθl hconv j

/-- Rewrites `gipTotalInfluence` as a single time series when each node trajectory is summable. -/
theorem gipTotalInfluence_eq_tsum_sum [Fintype V] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (γ : ℝ)
    (x₀ : V → ℝ) (hs : ∀ j : V, Summable fun t : ℕ ↦ (1 - γ) ^ t * gipState W l h x₀ t j) :
    gipTotalInfluence W l h γ x₀ =
      ∑' t : ℕ, (1 - γ) ^ t * ∑ j : V, gipState W l h x₀ t j := by
  rw [gipTotalInfluence_apply]
  have hswap := (Summable.tsum_finsetSum (s := Finset.univ)
    (f := fun j t ↦ (1 - γ) ^ t * gipState W l h x₀ t j) (fun j _ ↦ hs j)).symm
  simp only [gipNodeInfluence_apply]
  exact hswap.trans (tsum_congr fun t ↦ by rw [Finset.mul_sum])

/-- Nonnegativity of `gipNodeInfluence`. -/
theorem gipNodeInfluence_nonneg [Fintype V] (W : V → V → ℝ) (l h : V → ℕ → ℝ) {γ : ℝ}
    (x₀ : V → ℝ) (hγ₁ : γ ≤ 1) (hx : ∀ j, 0 ≤ x₀ j) (hl : ∀ j t, 1 ≤ t → 0 ≤ l j t)
    (hh : ∀ j t, 1 ≤ t → 0 ≤ h j t) (j : V) : 0 ≤ gipNodeInfluence W l h γ x₀ j :=
  tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg (sub_nonneg.mpr hγ₁) t)
    (gipState_nonneg W l h x₀ hx hl hh t j)

/-- Nonnegativity of `gipTotalInfluence`. -/
theorem gipTotalInfluence_nonneg [Fintype V] (W : V → V → ℝ) (l h : V → ℕ → ℝ) {γ : ℝ}
    (x₀ : V → ℝ) (hγ₁ : γ ≤ 1) (hx : ∀ j, 0 ≤ x₀ j) (hl : ∀ j t, 1 ≤ t → 0 ≤ l j t)
    (hh : ∀ j t, 1 ≤ t → 0 ≤ h j t) : 0 ≤ gipTotalInfluence W l h γ x₀ :=
  Finset.sum_nonneg fun j _ ↦ gipNodeInfluence_nonneg W l h x₀ hγ₁ hx hl hh j

/-- Monotonicity of `gipTotalInfluence` given summability of both trajectories. -/
theorem gipTotalInfluence_mono_of_summable [Fintype V] {W : V → V → ℝ} {l h : V → ℕ → ℝ}
    {γ : ℝ} {x₀ y₀ : V → ℝ} (hγ₁ : γ ≤ 1) (hW : ∀ i j, 0 ≤ W i j)
    (hl : ∀ j t, 1 ≤ t → 0 ≤ l j t) (hlh : ∀ j t, 1 ≤ t → l j t ≤ h j t)
    (hxy : ∀ j, x₀ j ≤ y₀ j)
    (hsx : ∀ j, Summable fun t : ℕ ↦ (1 - γ) ^ t * gipState W l h x₀ t j)
    (hsy : ∀ j, Summable fun t : ℕ ↦ (1 - γ) ^ t * gipState W l h y₀ t j) :
    gipTotalInfluence W l h γ x₀ ≤ gipTotalInfluence W l h γ y₀ :=
  Finset.sum_le_sum fun j _ ↦ (hsx j).tsum_le_tsum
    (fun t ↦ mul_le_mul_of_nonneg_left (gipState_mono hW hl hlh hxy t j)
      (pow_nonneg (sub_nonneg.mpr hγ₁) t)) (hsy j)

/-- Monotonicity of `gipTotalInfluence` under the GIP threshold schedule. -/
theorem gipTotalInfluence_mono [Fintype V] {W : V → V → ℝ} {α γ : ℝ} {θl θh l₀ h₀ x₀ y₀ : V → ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hW : ∀ i j, 0 ≤ W i j) (hα : 0 ≤ α) (hθl : ∀ j, 0 ≤ θl j)
    (hθlh : ∀ j, θl j ≤ θh j) (hl₀ : ∀ j, 0 < l₀ j) (hlh₀ : ∀ j, l₀ j ≤ h₀ j)
    (hconv : ∀ j, θl j * α < 1) (hxy : ∀ j, x₀ j ≤ y₀ j) :
    gipTotalInfluence W (gipLowerBound α θl l₀) (gipUpperBound α θl θh h₀) γ x₀ ≤
      gipTotalInfluence W (gipLowerBound α θl l₀) (gipUpperBound α θl θh h₀) γ y₀ :=
  gipTotalInfluence_mono_of_summable hγ₁ hW
    (fun j _ _ ↦ gipLowerBound_nonneg hα (hθl j) (hl₀ j).le _)
    (fun j _ ht ↦ gipLowerBound_le_gipUpperBound ht hα (hθl j) (hθlh j) (hl₀ j) (hlh₀ j)) hxy
    (summable_gipState_geom W x₀ hγ₀ hγ₁ hα hθl hθlh hl₀ hlh₀ hconv)
    (summable_gipState_geom W y₀ hγ₀ hγ₁ hα hθl hθlh hl₀ hlh₀ hconv)

/-- Nonnegativity of `gipSetInfluence`. -/
theorem gipSetInfluence_nonneg [Fintype V] [DecidableEq V] (W : V → V → ℝ) (l h : V → ℕ → ℝ)
    {γ : ℝ} (h₀ : V → ℝ) (hγ₁ : γ ≤ 1) (hh₀ : ∀ j, 0 ≤ h₀ j) (hl : ∀ j t, 1 ≤ t → 0 ≤ l j t)
    (hh : ∀ j t, 1 ≤ t → 0 ≤ h j t) (S : Finset V) : 0 ≤ gipSetInfluence W l h γ h₀ S :=
  gipTotalInfluence_nonneg W l h _ hγ₁
    (fun j ↦ by split_ifs <;> [exact hh₀ j; exact le_rfl]) hl hh

/-- Monotonicity of `gipSetInfluence` under subset inclusion given summability. -/
theorem gipSetInfluence_mono_of_summable [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    {l h : V → ℕ → ℝ} {γ : ℝ} {h₀ : V → ℝ} {S T : Finset V} (hST : S ⊆ T) (hγ₁ : γ ≤ 1)
    (hW : ∀ i j, 0 ≤ W i j) (hh₀ : ∀ j, 0 ≤ h₀ j) (hl : ∀ j t, 1 ≤ t → 0 ≤ l j t)
    (hlh : ∀ j t, 1 ≤ t → l j t ≤ h j t)
    (hsS : ∀ j, Summable fun t : ℕ ↦
      (1 - γ) ^ t * gipState W l h (fun i ↦ if i ∈ S then h₀ i else 0) t j)
    (hsT : ∀ j, Summable fun t : ℕ ↦
      (1 - γ) ^ t * gipState W l h (fun i ↦ if i ∈ T then h₀ i else 0) t j) :
    gipSetInfluence W l h γ h₀ S ≤ gipSetInfluence W l h γ h₀ T := by
  refine gipTotalInfluence_mono_of_summable hγ₁ hW hl hlh (fun j ↦ ?_) hsS hsT
  split_ifs with h1 h2 h2 <;> [exact le_rfl; exact absurd (hST h1) h2; exact hh₀ j; exact le_rfl]

/-- Monotonicity of `gipSetInfluence` under subset inclusion for the GIP threshold schedule. -/
theorem gipSetInfluence_mono [Fintype V] [DecidableEq V] {W : V → V → ℝ} {α γ : ℝ}
    {θl θh l₀ h₀ : V → ℝ} {S T : Finset V} (hST : S ⊆ T) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hW : ∀ i j, 0 ≤ W i j) (hα : 0 ≤ α) (hθl : ∀ j, 0 ≤ θl j) (hθlh : ∀ j, θl j ≤ θh j)
    (hl₀ : ∀ j, 0 < l₀ j) (hlh₀ : ∀ j, l₀ j ≤ h₀ j) (hconv : ∀ j, θl j * α < 1) :
    gipSetInfluence W (gipLowerBound α θl l₀) (gipUpperBound α θl θh h₀) γ h₀ S ≤
      gipSetInfluence W (gipLowerBound α θl l₀) (gipUpperBound α θl θh h₀) γ h₀ T :=
  gipSetInfluence_mono_of_summable hST hγ₁ hW (fun j ↦ (hl₀ j).le.trans (hlh₀ j))
    (fun j _ _ ↦ gipLowerBound_nonneg hα (hθl j) (hl₀ j).le _)
    (fun j _ ht ↦ gipLowerBound_le_gipUpperBound ht hα (hθl j) (hθlh j) (hl₀ j) (hlh₀ j))
    (summable_gipState_geom W _ hγ₀ hγ₁ hα hθl hθlh hl₀ hlh₀ hconv)
    (summable_gipState_geom W _ hγ₀ hγ₁ hα hθl hθlh hl₀ hlh₀ hconv)

end Dynamics

section Algorithm1

variable {V : Type*}

/-- Active node set `A_t = {j ∈ V | 0 < x_j(t)}`. -/
noncomputable def activeNodes [Fintype V] (x : V → ℝ) : Finset V :=
  @Finset.filter V (fun j ↦ 0 < x j) (Classical.decPred _) Finset.univ

/-- Definitional equality for `activeNodes`. -/
theorem activeNodes_def [Fintype V] : (activeNodes : (V → ℝ) → Finset V) =
    fun x ↦ @Finset.filter V (fun j ↦ 0 < x j) (Classical.decPred _) Finset.univ := (rfl)

/-- Membership characterization for `activeNodes`. -/
@[simp] theorem mem_activeNodes_iff [Fintype V] (x : V → ℝ) (j : V) :
    j ∈ activeNodes x ↔ 0 < x j := by simp [activeNodes]

/-- Potentially activated neighbor set `N_t = ⋃_{j ∈ A_t} N(j)`. -/
def potentialNodes [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) : Finset V := A.biUnion (fun v ↦ G.neighborFinset v)

/-- Unapplied definitional equality for `potentialNodes`. -/
theorem potentialNodes_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    potentialNodes G = fun A ↦ A.biUnion (fun v ↦ G.neighborFinset v) := (rfl)

/-- Membership characterization for `potentialNodes`. -/
@[simp] theorem mem_potentialNodes_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (j : V) :
    j ∈ potentialNodes G A ↔ ∃ i ∈ A, G.Adj i j := by simp [potentialNodes]

/-- One step of repaired Algorithm 1 using `f_{j, t+1}`. -/
noncomputable def gipPropStep [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (l h : V → ℕ → ℝ) (γ : ℝ)
    (state : ℕ × (V → ℝ) × Finset V × Finset V × ℝ) :
    ℕ × (V → ℝ) × Finset V × Finset V × ℝ :=
  let (t, x, A, N, s) := state
  let x' := fun j ↦
    if j ∈ N then gipClip (l j (t + 1)) (h j (t + 1)) (∑ i ∈ A, W i j * x i) else 0
  let A' := @Finset.filter V (fun j ↦ 0 < x' j) (Classical.decPred _) N
  (t + 1, x', A', A'.biUnion (fun v ↦ G.neighborFinset v), s + ∑ j ∈ A', (1 - γ) ^ (t + 1) * x' j)

/-- Unapplied definitional equality for `gipPropStep`. -/
theorem gipPropStep_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (l h : V → ℕ → ℝ) (γ : ℝ) : gipPropStep G W l h γ = fun state ↦
      let (t, x, A, N, s) := state
      let x' := fun j ↦
        if j ∈ N then gipClip (l j (t + 1)) (h j (t + 1)) (∑ i ∈ A, W i j * x i) else 0
      let A' := @Finset.filter V (fun j ↦ 0 < x' j) (Classical.decPred _) N
      (t + 1, x', A', A'.biUnion (fun v ↦ G.neighborFinset v),
        s + ∑ j ∈ A', (1 - γ) ^ (t + 1) * x' j) := (rfl)

/-- Applied evaluation rule for `gipPropStep`. -/
@[simp] theorem gipPropStep_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (γ : ℝ)
    (t : ℕ) (x : V → ℝ) (A N : Finset V) (s : ℝ) : gipPropStep G W l h γ (t, x, A, N, s) =
      let x' := fun j ↦
        if j ∈ N then gipClip (l j (t + 1)) (h j (t + 1)) (∑ i ∈ A, W i j * x i) else 0
      let A' := @Finset.filter V (fun j ↦ 0 < x' j) (Classical.decPred _) N
      (t + 1, x', A', A'.biUnion (fun v ↦ G.neighborFinset v),
        s + ∑ j ∈ A', (1 - γ) ^ (t + 1) * x' j) := (rfl)

/-- `k`-step iterate of repaired Algorithm 1 initialized at `s₀ = ∑ j, x₀ j`. -/
noncomputable def gipPropIterate [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (γ : ℝ) (x₀ : V → ℝ) :
    ℕ → ℕ × (V → ℝ) × Finset V × Finset V × ℝ
  | 0 => (0, x₀, activeNodes x₀, potentialNodes G (activeNodes x₀), ∑ j : V, x₀ j)
  | k + 1 => gipPropStep G W l h γ (gipPropIterate G W l h γ x₀ k)

/-- Base case (`k = 0`) of `gipPropIterate`. -/
@[simp] theorem gipPropIterate_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (γ : ℝ) (x₀ : V → ℝ) :
    gipPropIterate G W l h γ x₀ 0 =
      (0, x₀, activeNodes x₀, potentialNodes G (activeNodes x₀), ∑ j : V, x₀ j) := (rfl)

/-- Recursive step (`k + 1`) of `gipPropIterate`. -/
theorem gipPropIterate_succ [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (l h : V → ℕ → ℝ) (γ : ℝ) (x₀ : V → ℝ) (k : ℕ) :
    gipPropIterate G W l h γ x₀ (k + 1) =
      gipPropStep G W l h γ (gipPropIterate G W l h γ x₀ k) := (rfl)

/-- Exact invariant of repaired Algorithm 1 matching `gipState`, active/potential sets, and the
`(k + 1)`-term partial sum of `\eqref{obj}`. -/
theorem gipPropIterate_invariant [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W : V → V → ℝ} (hW : IsGraphWeight G W) (l h : V → ℕ → ℝ) (γ : ℝ)
    {x₀ : V → ℝ} (hx : ∀ j, 0 ≤ x₀ j) (hl : ∀ j t, 1 ≤ t → 0 ≤ l j t)
    (hh : ∀ j t, 1 ≤ t → 0 ≤ h j t) (k : ℕ) :
    gipPropIterate G W l h γ x₀ k =
      (k, gipState W l h x₀ k, activeNodes (gipState W l h x₀ k),
        potentialNodes G (activeNodes (gipState W l h x₀ k)),
        ∑ t ∈ Finset.range (k + 1), (1 - γ) ^ t * ∑ j : V, gipState W l h x₀ t j) := by
  induction k with
  | zero => simp [gipPropIterate_zero]
  | succ m ih =>
      rw [gipPropIterate_succ, ih, gipPropStep_apply]; dsimp only
      set x := gipState W l h x₀ m
      have hx_nn := gipState_nonneg W l h x₀ hx hl hh m
      have hx'_nn := gipState_nonneg W l h x₀ hx hl hh (m + 1)
      have hact : ∀ j, (∑ i ∈ activeNodes x, W i j * x i) = ∑ i : V, W i j * x i := fun j ↦ by
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        intro i _ hi
        have hzi : x i = 0 := le_antisymm (by simpa [mem_activeNodes_iff] using hi) (hx_nn i)
        rw [hzi, mul_zero]
      have hx_eq : (fun j ↦ if j ∈ potentialNodes G (activeNodes x) then
          gipClip (l j (m + 1)) (h j (m + 1)) (∑ i ∈ activeNodes x, W i j * x i) else 0) =
          gipState W l h x₀ (m + 1) := by
        ext j; split_ifs with hj
        · rw [hact, gipState_succ_apply]
        · rw [gipState_succ_apply, ← hact, Finset.sum_eq_zero,
            gipClip_zero (hh j (m + 1) (Nat.succ_pos m))]
          intro i hi
          have hn : ¬G.Adj i j := fun ha ↦ hj ((mem_potentialNodes_iff G _ j).mpr ⟨i, hi, ha⟩)
          rw [hW.eq_zero_of_not_adj hn, zero_mul]
      have hA_eq : @Finset.filter V (fun j ↦ 0 < if j ∈ potentialNodes G (activeNodes x) then
          gipClip (l j (m + 1)) (h j (m + 1)) (∑ i ∈ activeNodes x, W i j * x i) else 0)
          (Classical.decPred _) (potentialNodes G (activeNodes x)) =
          activeNodes (gipState W l h x₀ (m + 1)) := by
        ext j; simp only [Finset.mem_filter, mem_activeNodes_iff, congrFun hx_eq j]
        refine ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨?_, hp⟩⟩
        by_contra hnot
        have hz : gipState W l h x₀ (m + 1) j = 0 := by simpa [hnot] using (congrFun hx_eq j).symm
        exact lt_irrefl 0 (hz ▸ hp)
      have hstep : (∑ j ∈ activeNodes (gipState W l h x₀ (m + 1)),
          (1 - γ) ^ (m + 1) * gipState W l h x₀ (m + 1) j) =
          (1 - γ) ^ (m + 1) * ∑ j : V, gipState W l h x₀ (m + 1) j := by
        rw [Finset.mul_sum]; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        have hzj : gipState W l h x₀ (m + 1) j = 0 :=
          le_antisymm (by simpa [mem_activeNodes_iff] using hj) (hx'_nn j)
        rw [hzj, mul_zero]
      have hcongr : (∑ j ∈ activeNodes (gipState W l h x₀ (m + 1)),
          (1 - γ) ^ (m + 1) * if j ∈ potentialNodes G (activeNodes x) then
            gipClip (l j (m + 1)) (h j (m + 1)) (∑ i ∈ activeNodes x, W i j * x i) else 0) =
          ∑ j ∈ activeNodes (gipState W l h x₀ (m + 1)),
            (1 - γ) ^ (m + 1) * gipState W l h x₀ (m + 1) j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [congrFun hx_eq j]
      refine Prod.ext rfl (Prod.ext hx_eq (Prod.ext hA_eq (Prod.ext (by rw [hA_eq]; rfl) ?_)))
      rw [hA_eq, hcongr, hstep,
        ← Finset.sum_range_succ (fun t ↦ (1 - γ) ^ t * ∑ j : V, gipState W l h x₀ t j)]

/-- Finite-step termination of repaired Algorithm 1 for every `\varepsilon > 0`. -/
theorem gipPropIterate_terminates [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W : V → V → ℝ} (hW : IsGraphWeight G W) {γ : ℝ}
    {θl θh l₀ h₀ x₀ : V → ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hθl : ∀ j, 0 ≤ θl j)
    (hθlh : ∀ j, θl j ≤ θh j) (hl₀ : ∀ j, 0 < l₀ j) (hlh₀ : ∀ j, l₀ j ≤ h₀ j)
    (hconv : ∀ j, θl j * avgEdgeWeight G W < 1) (hx : ∀ j, 0 ≤ x₀ j) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ,
      let st := gipPropIterate G W (gipLowerBound (avgEdgeWeight G W) θl l₀)
        (gipUpperBound (avgEdgeWeight G W) θl θh h₀) γ x₀ T
      (∀ j : V, |(1 - γ) ^ T * st.2.1 j| ≤ ε) ∧
        Real.sqrt (∑ j : V, ((1 - γ) ^ T * st.2.1 j) ^ 2) ≤ ε ∧
        |st.2.2.2.2 - gipTotalInfluence W (gipLowerBound (avgEdgeWeight G W) θl l₀)
          (gipUpperBound (avgEdgeWeight G W) θl θh h₀) γ x₀| ≤ ε := by
  let α := avgEdgeWeight G W; let l := gipLowerBound α θl l₀
  let h := gipUpperBound α θl θh h₀
  have hα := avgEdgeWeight_nonneg G (fun i j ↦ hW.nonneg i j)
  have hl_nn : ∀ j t, 1 ≤ t → 0 ≤ l j t :=
    fun j t _ ↦ gipLowerBound_nonneg hα (hθl j) (hl₀ j).le t
  have hh_nn : ∀ j t, 1 ≤ t → 0 ≤ h j t := fun j t _ ↦
    gipUpperBound_nonneg hα (hθl j) ((hθl j).trans (hθlh j)) ((hl₀ j).le.trans (hlh₀ j)) t
  have hs := summable_gipState_geom W x₀ hγ₀ hγ₁ hα hθl hθlh hl₀ hlh₀ hconv
  have hsum_all : Summable fun t : ℕ ↦ (1 - γ) ^ t * ∑ j : V, gipState W l h x₀ t j :=
    (summable_sum fun j _ ↦ hs j).congr fun t ↦ (Finset.mul_sum _ _ _).symm
  let δ := ε / ((Fintype.card V : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hev_coord : ∀ᶠ T in atTop, ∀ j : V, |(1 - γ) ^ T * gipState W l h x₀ T j| ≤ δ := by
    rw [eventually_all]; intro j
    filter_upwards [(hs j).tendsto_atTop_zero.eventually
      (Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ)] with T hT
    exact abs_le.mpr hT
  have hev_sum : ∀ᶠ T in atTop,
      |(∑ t ∈ Finset.range (T + 1), (1 - γ) ^ t * ∑ j : V, gipState W l h x₀ t j) -
        gipTotalInfluence W l h γ x₀| ≤ ε := by
    have htend : Tendsto
        (fun T : ℕ ↦ ∑ t ∈ Finset.range (T + 1), (1 - γ) ^ t * ∑ j : V, gipState W l h x₀ t j)
        atTop (𝓝 (gipTotalInfluence W l h γ x₀)) := by
      rw [gipTotalInfluence_eq_tsum_sum W l h γ x₀ hs]
      exact (tendsto_add_atTop_iff_nat 1).mpr hsum_all.hasSum.tendsto_sum_nat
    filter_upwards [htend.eventually (Metric.closedBall_mem_nhds _ hε)] with T hT
    simpa [Metric.mem_closedBall, Real.dist_eq] using hT
  obtain ⟨T, hT_coord, hT_sum⟩ := (hev_coord.and hev_sum).exists
  have hinv := gipPropIterate_invariant hW l h γ hx hl_nn hh_nn T
  have hst_x : (gipPropIterate G W l h γ x₀ T).2.1 = gipState W l h x₀ T := by rw [hinv]
  have hst_s : (gipPropIterate G W l h γ x₀ T).2.2.2.2 =
      ∑ t ∈ Finset.range (T + 1), (1 - γ) ^ t * ∑ j : V, gipState W l h x₀ t j := by rw [hinv]
  refine ⟨T, fun j ↦ ?_, ?_, hst_s ▸ hT_sum⟩
  · have hcard : (1 : ℝ) ≤ (Fintype.card V : ℝ) + 1 := by
      have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _; linarith
    exact hst_x ▸ (hT_coord j).trans (div_le_self hε.le hcard)
  · rw [hst_x, Real.sqrt_le_left hε.le]
    have hsq : (∑ j : V, ((1 - γ) ^ T * gipState W l h x₀ T j) ^ 2) ≤ ∑ _j : V, δ ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hT_coord j) 2
    refine hsq.trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow, mul_div_assoc',
      mul_div_right_comm]
    have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    exact mul_le_of_le_one_left (sq_nonneg ε) (div_le_one_of_le₀ (by nlinarith) (by positivity))

/-- Literal Algorithm 1 step using `f_{j, t}` (line 244) without the `t + 1` index correction. -/
noncomputable def gipPropStepLiteral [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (γ : ℝ)
    (state : ℕ × (V → ℝ) × Finset V × Finset V × ℝ) :
    ℕ × (V → ℝ) × Finset V × Finset V × ℝ :=
  let (t, x, A, N, s) := state
  let x' := fun j ↦ if j ∈ N then gipClip (l j t) (h j t) (∑ i ∈ A, W i j * x i) else 0
  let A' := @Finset.filter V (fun j ↦ 0 < x' j) (Classical.decPred _) N
  (t + 1, x', A', A'.biUnion (fun v ↦ G.neighborFinset v), s + ∑ j ∈ A', (1 - γ) ^ (t + 1) * x' j)

/-- Unapplied definitional equality for `gipPropStepLiteral`. -/
theorem gipPropStepLiteral_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (γ : ℝ) :
    gipPropStepLiteral G W l h γ = fun state ↦
      let (t, x, A, N, s) := state
      let x' := fun j ↦ if j ∈ N then gipClip (l j t) (h j t) (∑ i ∈ A, W i j * x i) else 0
      let A' := @Finset.filter V (fun j ↦ 0 < x' j) (Classical.decPred _) N
      (t + 1, x', A', A'.biUnion (fun v ↦ G.neighborFinset v),
        s + ∑ j ∈ A', (1 - γ) ^ (t + 1) * x' j) := (rfl)

/-- Applied evaluation rule for `gipPropStepLiteral`. -/
@[simp] theorem gipPropStepLiteral_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (γ : ℝ) (t : ℕ) (x : V → ℝ)
    (A N : Finset V) (s : ℝ) : gipPropStepLiteral G W l h γ (t, x, A, N, s) =
      let x' := fun j ↦ if j ∈ N then gipClip (l j t) (h j t) (∑ i ∈ A, W i j * x i) else 0
      let A' := @Finset.filter V (fun j ↦ 0 < x' j) (Classical.decPred _) N
      (t + 1, x', A', A'.biUnion (fun v ↦ G.neighborFinset v),
        s + ∑ j ∈ A', (1 - γ) ^ (t + 1) * x' j) := (rfl)

/-- Literal Algorithm 1 iterate initialized at `s ← 0` (line 238) and `f_{j, t}` (line 244). -/
noncomputable def gipPropIterateLiteral [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (γ : ℝ) (x₀ : V → ℝ) :
    ℕ → ℕ × (V → ℝ) × Finset V × Finset V × ℝ
  | 0 => (0, x₀, activeNodes x₀, potentialNodes G (activeNodes x₀), 0)
  | k + 1 => gipPropStepLiteral G W l h γ (gipPropIterateLiteral G W l h γ x₀ k)

/-- Base case (`k = 0`) of `gipPropIterateLiteral`. -/
@[simp] theorem gipPropIterateLiteral_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (γ : ℝ) (x₀ : V → ℝ) :
    gipPropIterateLiteral G W l h γ x₀ 0 =
      (0, x₀, activeNodes x₀, potentialNodes G (activeNodes x₀), 0) := (rfl)

/-- Recursive step (`k + 1`) of `gipPropIterateLiteral`. -/
theorem gipPropIterateLiteral_succ [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (l h : V → ℕ → ℝ) (γ : ℝ) (x₀ : V → ℝ) (k : ℕ) :
    gipPropIterateLiteral G W l h γ x₀ (k + 1) =
      gipPropStepLiteral G W l h γ (gipPropIterateLiteral G W l h γ x₀ k) := (rfl)

end Algorithm1

section Counterexamples

/-- Concrete connected 3-node path graph `0 — 1 — 2` on `Fin 3`. -/
def path3Graph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- Adjacency characterization for `path3Graph`. -/
@[simp] theorem path3Graph_adj_iff (i j : Fin 3) : path3Graph.Adj i j ↔
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := Iff.rfl

/-- Decidable adjacency instance for `path3Graph`. -/
instance instDecidableRelPath3GraphAdj : DecidableRel path3Graph.Adj :=
  fun i j ↦ decidable_of_iff _ (path3Graph_adj_iff i j).symm

/-- `path3Graph` is connected. -/
theorem path3Graph_connected : path3Graph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : path3Graph.Adj 0 1 := (path3Graph_adj_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
  have h12 : path3Graph.Adj 1 2 :=
    (path3Graph_adj_iff 1 2).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have r0 : ∀ w : Fin 3, path3Graph.Reachable 0 w := fun w ↦ by
    fin_cases w <;> [exact SimpleGraph.Reachable.rfl; exact h01.reachable;
      exact h01.reachable.trans h12.reachable]
  exact (r0 u).symm.trans (r0 v)

private lemma path3Graph_avgEdgeWeight_const (c : ℝ) :
    avgEdgeWeight path3Graph (fun i j ↦ if path3Graph.Adj i j then c else 0) = c := by
  rw [avgEdgeWeight_apply]
  have h0 : path3Graph.neighborFinset 0 = {1} := by ext j; fin_cases j <;> simp
  have h1 : path3Graph.neighborFinset 1 = {0, 2} := by ext j; fin_cases j <;> simp
  have h2 : path3Graph.neighborFinset 2 = {1} := by ext j; fin_cases j <;> simp
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  simp only [Fin.sum_univ_three, h0, h1, h2, Finset.sum_singleton, Finset.card_singleton]
  rw [Finset.sum_pair h02, Finset.card_pair h02]; simp [path3Graph_adj_iff]; ring

private lemma path3Graph_isGraphWeight_const {c : ℝ} (hc : 0 < c) :
    IsGraphWeight path3Graph (fun i j ↦ if path3Graph.Adj i j then c else 0) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · dsimp only; split_ifs <;> linarith
  · simp only [path3Graph.adj_comm]
  · dsimp only; split_ifs with h
    · exact iff_of_true hc h
    · exact iff_of_false (not_lt.mpr le_rfl) h

private lemma path3_adj_sum (c : ℝ) (x : Fin 3 → ℝ) (j : Fin 3) :
    (∑ i : Fin 3, (if path3Graph.Adj i j then c else 0) * x i) =
      if j = 0 then c * x 1 else if j = 1 then c * x 0 + c * x 2 else c * x 1 := by
  rw [Fin.sum_univ_three]; fin_cases j <;> simp [path3Graph_adj_iff]

private lemma path3_state_zero_ge {W : Fin 3 → Fin 3 → ℝ} {l h : Fin 3 → ℕ → ℝ} {x₀ : Fin 3 → ℝ}
    (hh : ∀ j t, 1 ≤ t → 0 ≤ h j t) {k : ℕ} (hk : gipState W l h x₀ k = 0) :
    ∀ t, k ≤ t → gipState W l h x₀ t = 0 := by
  intro t ht; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction m with
  | zero => simpa using hk
  | succ n ih =>
      ext j; rw [Nat.succ_add, gipState_succ_apply, ih (by omega)]
      simp [gipClip_zero (hh j (n + k + 1) (by omega))]

private lemma path3_nodeInfluence_eq_sum {W : Fin 3 → Fin 3 → ℝ} {l h : Fin 3 → ℕ → ℝ} {γ : ℝ}
    {x₀ : Fin 3 → ℝ} {k : ℕ} (hk : ∀ t, k ≤ t → gipState W l h x₀ t = 0) (j : Fin 3) :
    gipNodeInfluence W l h γ x₀ j =
      ∑ t ∈ Finset.range k, (1 - γ) ^ t * gipState W l h x₀ t j :=
  tsum_eq_sum fun t ht ↦ by
    rw [hk t (not_lt.mp (Finset.mem_range.not.mp ht)), Pi.zero_apply, mul_zero]

/-- Erratum 1 witness: literal Algorithm 1 sets `s ← 0` (line 238), omitting `∑ j, x₀ j` from
eq. `\eqref{obj}`. On `path3Graph`, `gipPropIterateLiteral` returns `s = 0` at every step `k`
while `gipTotalInfluence = ∑ j, x₀ j = 1` and `gipPropIterate` returns `1`. -/
theorem literalAlg1_omits_initial_seed :
    ∃ (W : Fin 3 → Fin 3 → ℝ) (l₀ h₀ θl θh x₀ : Fin 3 → ℝ) (γ : ℝ),
      IsGraphWeight path3Graph W ∧ path3Graph.Connected ∧
      (∀ j, 0 < l₀ j ∧ l₀ j ≤ h₀ j) ∧ (∀ j, 0 < θl j ∧ θl j ≤ θh j) ∧
      (∀ j, θl j * avgEdgeWeight path3Graph W < 1) ∧ 0 < γ ∧ γ < 1 ∧
      x₀ ≠ 0 ∧ (∀ j, x₀ j = 0 ∨ l₀ j ≤ x₀ j ∧ x₀ j ≤ h₀ j) ∧
      let l := gipLowerBound (avgEdgeWeight path3Graph W) θl l₀
      let h := gipUpperBound (avgEdgeWeight path3Graph W) θl θh h₀
      gipTotalInfluence W l h γ x₀ = ∑ j, x₀ j ∧ (∑ j, x₀ j) = 1 ∧
      ∀ k : ℕ, (gipPropIterateLiteral path3Graph W l h γ x₀ k).2.2.2.2 = 0 ∧
        (gipPropIterate path3Graph W l h γ x₀ k).2.2.2.2 = ∑ j, x₀ j := by
  let W : Fin 3 → Fin 3 → ℝ := fun i j ↦ if path3Graph.Adj i j then (1 / 4 : ℝ) else 0
  let l₀ : Fin 3 → ℝ := fun _ ↦ 1; let h₀ : Fin 3 → ℝ := fun _ ↦ 1
  let θl : Fin 3 → ℝ := fun _ ↦ 2; let θh : Fin 3 → ℝ := fun _ ↦ 2
  let x₀ : Fin 3 → ℝ := ![1, 0, 0]; let γ : ℝ := 1 / 2
  have hα : avgEdgeWeight path3Graph W = 1 / 4 := path3Graph_avgEdgeWeight_const (1 / 4)
  refine ⟨W, l₀, h₀, θl, θh, x₀, γ, path3Graph_isGraphWeight_const (by norm_num),
    path3Graph_connected, fun _ ↦ ⟨by norm_num, le_rfl⟩, fun _ ↦ ⟨by norm_num, le_rfl⟩,
    fun _ ↦ by rw [hα]; norm_num, by norm_num, by norm_num,
    fun hz ↦ by have := congrFun hz 0; simp [x₀] at this,
    fun j ↦ by fin_cases j <;> simp [x₀, l₀, h₀], ?_⟩
  dsimp only
  set l := gipLowerBound (avgEdgeWeight path3Graph W) θl l₀
  set h := gipUpperBound (avgEdgeWeight path3Graph W) θl θh h₀
  have hl_val : ∀ j t, l j t = (1 / 2 : ℝ) ^ t := fun j t ↦ by
    simp only [l, gipLowerBound_apply, hα, θl, l₀]; norm_num
  have hh_nn : ∀ j t, 1 ≤ t → 0 ≤ h j t := fun j t _ ↦ by
    simp only [h, gipUpperBound_apply, hα, θl, θh, h₀]; positivity
  have hx1 : gipState W l h x₀ 1 = 0 := by
    ext j; rw [gipState_succ_apply, gipState_zero, path3_adj_sum (1 / 4) x₀ j]
    refine gipClip_of_lt ?_; rw [hl_val]; fin_cases j <;> simp [x₀]; norm_num
  have hx_ge1 := path3_state_zero_ge hh_nn hx1
  refine ⟨?_, by simp [Fin.sum_univ_three, x₀], fun k ↦ ?_⟩
  · rw [gipTotalInfluence_apply]
    simp only [path3_nodeInfluence_eq_sum hx_ge1, Finset.range_one, Finset.sum_singleton,
      pow_zero, one_mul, gipState_zero]
  · have hlit1 : gipPropIterateLiteral path3Graph W l h γ x₀ 1 = (1, 0, ∅, ∅, 0) := by
      have hA0 : activeNodes x₀ = {0} := by ext j; fin_cases j <;> simp [x₀]
      have hN0 : potentialNodes path3Graph {0} = {1} := by ext j; fin_cases j <;> simp
      rw [gipPropIterateLiteral_succ, gipPropIterateLiteral_zero, hA0, hN0,
        gipPropStepLiteral_apply]
      have hx' : (fun j : Fin 3 ↦ if j ∈ ({1} : Finset (Fin 3)) then
          gipClip (l j 0) (h j 0) (∑ i ∈ ({0} : Finset (Fin 3)), W i j * x₀ i) else 0) = 0 := by
        ext j; fin_cases j
        · simp
        · suffices gipClip (l 1 0) (h 1 0) (1 / 4) = 0 by simpa [W, x₀]
          rw [hl_val]; exact gipClip_of_lt (by norm_num)
        · simp
      have hA' : @Finset.filter (Fin 3) (fun j ↦ 0 < if j ∈ ({1} : Finset (Fin 3)) then
          gipClip (l j 0) (h j 0) (∑ i ∈ ({0} : Finset (Fin 3)), W i j * x₀ i) else 0)
          (Classical.decPred _) {1} = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro j _; rw [congrFun hx' j]; exact not_lt.mpr le_rfl
      dsimp only
      refine Prod.ext rfl (Prod.ext hx' (Prod.ext hA' (Prod.ext ?_ ?_)))
      · dsimp only; rw [hA', Finset.biUnion_empty]
      · dsimp only; rw [hA', Finset.sum_empty, zero_add]
    have hlit_succ : ∀ m : ℕ,
        gipPropIterateLiteral path3Graph W l h γ x₀ (m + 1) = (m + 1, 0, ∅, ∅, 0) := by
      intro m; induction m with
      | zero => exact hlit1
      | succ r ihr =>
          rw [gipPropIterateLiteral_succ, ihr, gipPropStepLiteral_apply]; dsimp only
          simp [Finset.filter_empty]; rfl
    have hW4 : IsGraphWeight path3Graph W := path3Graph_isGraphWeight_const (by norm_num)
    have hx_nn : ∀ j : Fin 3, 0 ≤ x₀ j := fun j ↦ by fin_cases j <;> simp [x₀]
    have hinv := gipPropIterate_invariant hW4 l h γ hx_nn
      (fun j _ _ ↦ by rw [hl_val]; positivity) hh_nn k
    refine ⟨by cases k with | zero => rfl | succ m => rw [hlit_succ m], ?_⟩
    rw [hinv]; dsimp only; rw [Finset.sum_range_succ']
    have htail : (∑ t ∈ Finset.range k,
        (1 - γ) ^ (t + 1) * ∑ j : Fin 3, gipState W l h x₀ (t + 1) j) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by rw [hx_ge1 (t + 1) (Nat.succ_pos t)]; simp
    rw [htail, zero_add, pow_zero, one_mul, gipState_zero]

/-- Erratum 2 witness: literal Algorithm 1 line 244 uses `f_{j,t}` instead of `f_{j,t+1}` from
eq. `\eqref{gip}`. On `path3Graph`, at `t = 0` literal Algorithm 1 gives `x(1)_1 = 0` whereas
`\eqref{gip}` gives `x(1)_1 = 1 / 2`. -/
theorem literalAlg1_shifted_threshold :
    ∃ (W : Fin 3 → Fin 3 → ℝ) (l₀ h₀ θl θh x₀ : Fin 3 → ℝ) (γ : ℝ),
      IsGraphWeight path3Graph W ∧ path3Graph.Connected ∧
      (∀ j, 0 < l₀ j ∧ l₀ j ≤ h₀ j) ∧ (∀ j, 0 < θl j ∧ θl j ≤ θh j) ∧
      (∀ j, θl j * avgEdgeWeight path3Graph W < 1) ∧ 0 < γ ∧ γ < 1 ∧
      (∀ j, x₀ j = 0 ∨ l₀ j ≤ x₀ j ∧ x₀ j ≤ h₀ j) ∧
      let l := gipLowerBound (avgEdgeWeight path3Graph W) θl l₀
      let h := gipUpperBound (avgEdgeWeight path3Graph W) θl θh h₀
      (∀ j, l j 0 = l₀ j ∧ h j 0 = h₀ j) ∧
      (gipPropIterateLiteral path3Graph W l h γ x₀ 1).2.1 1 = 0 ∧
      gipState W l h x₀ 1 1 = 1 / 2 ∧
      (gipPropIterateLiteral path3Graph W l h γ x₀ 1).2.1 ≠ gipState W l h x₀ 1 := by
  let W : Fin 3 → Fin 3 → ℝ := fun i j ↦ if path3Graph.Adj i j then (1 / 2 : ℝ) else 0
  let l₀ : Fin 3 → ℝ := fun _ ↦ 1; let h₀ : Fin 3 → ℝ := fun _ ↦ 1
  let θl : Fin 3 → ℝ := fun _ ↦ 1; let θh : Fin 3 → ℝ := fun _ ↦ 1
  let x₀ : Fin 3 → ℝ := ![1, 0, 0]; let γ : ℝ := 1 / 2
  have hα : avgEdgeWeight path3Graph W = 1 / 2 := path3Graph_avgEdgeWeight_const (1 / 2)
  refine ⟨W, l₀, h₀, θl, θh, x₀, γ, path3Graph_isGraphWeight_const (by norm_num),
    path3Graph_connected, fun _ ↦ ⟨by norm_num, le_rfl⟩, fun _ ↦ ⟨by norm_num, le_rfl⟩,
    fun _ ↦ by rw [hα]; norm_num, by norm_num, by norm_num,
    fun j ↦ by fin_cases j <;> simp [x₀, l₀, h₀], ?_⟩
  dsimp only
  set l := gipLowerBound (avgEdgeWeight path3Graph W) θl l₀
  set h := gipUpperBound (avgEdgeWeight path3Graph W) θl θh h₀
  have hl0' : ∀ j, l j 0 = l₀ j := fun j ↦ by simp [l, gipLowerBound_apply]
  have hh0' : ∀ j, h j 0 = h₀ j := fun j ↦ by simp [h, gipUpperBound_apply, θh]
  have hl1' : l 1 1 = 1 / 2 := by simp only [l, gipLowerBound_apply, hα, θl, l₀]; norm_num
  have hh1' : h 1 1 = 1 / 2 := by simp only [h, gipUpperBound_apply, hα, θl, θh, h₀]; norm_num
  have hlit1 : (gipPropIterateLiteral path3Graph W l h γ x₀ 1).2.1 1 = 0 := by
    have hA0 : activeNodes x₀ = {0} := by ext j; fin_cases j <;> simp [x₀]
    have hN0 : potentialNodes path3Graph {0} = {1} := by ext j; fin_cases j <;> simp
    rw [gipPropIterateLiteral_succ, gipPropIterateLiteral_zero, hA0, hN0,
      gipPropStepLiteral_apply]
    have hsum : ∑ i ∈ ({0} : Finset (Fin 3)), W i 1 * x₀ i = 1 / 2 := by simp [W, x₀]
    simp only [Finset.mem_singleton_self, ite_true, hsum, hl0' 1]
    exact gipClip_of_lt (by norm_num [l₀])
  have hstate1 : gipState W l h x₀ 1 1 = 1 / 2 := by
    rw [gipState_succ_apply, gipState_zero, path3_adj_sum (1 / 2) x₀ 1]
    have hsum : (if (1 : Fin 3) = 0 then (1 / 2 : ℝ) * x₀ 1 else if (1 : Fin 3) = 1 then
        (1 / 2 : ℝ) * x₀ 0 + (1 / 2 : ℝ) * x₀ 2 else (1 / 2 : ℝ) * x₀ 1) = 1 / 2 := by simp [x₀]
    rw [hsum, gipClip_of_ge hl1'.le hh1'.le, hh1']
  refine ⟨fun j ↦ ⟨hl0' j, hh0' j⟩, hlit1, hstate1, fun heq ↦ ?_⟩
  have h1 := congrFun heq 1; rw [hlit1, hstate1] at h1; norm_num at h1

/-- Non-submodularity of GIP influence (Sections 5–6, lines 639 and 679) on `path3Graph` with
all standing GIP hypotheses (`\theta_l = 2`, `\theta_h = 50`). -/
theorem exists_gipSetInfluence_not_isSubmodular :
    ∃ (W : Fin 3 → Fin 3 → ℝ) (l₀ h₀ θl θh : Fin 3 → ℝ) (γ : ℝ),
      IsGraphWeight path3Graph W ∧ path3Graph.Connected ∧
      (∀ j, 0 < l₀ j ∧ l₀ j ≤ h₀ j) ∧ (∀ j, 0 < θl j ∧ θl j ≤ θh j) ∧
      (∀ j, θl j * avgEdgeWeight path3Graph W < 1) ∧ 0 < γ ∧ γ < 1 ∧
      ¬TauCeti.IsSubmodular
        (gipSetInfluence W (gipLowerBound (avgEdgeWeight path3Graph W) θl l₀)
          (gipUpperBound (avgEdgeWeight path3Graph W) θl θh h₀) γ h₀) := by
  let W : Fin 3 → Fin 3 → ℝ := fun i j ↦ if path3Graph.Adj i j then (1 / 4 : ℝ) else 0
  let l₀ : Fin 3 → ℝ := fun _ ↦ 1; let h₀ : Fin 3 → ℝ := fun _ ↦ 1
  let θl : Fin 3 → ℝ := fun _ ↦ 2; let θh : Fin 3 → ℝ := fun _ ↦ 50
  let γ : ℝ := 1 / 2
  have hα : avgEdgeWeight path3Graph W = 1 / 4 := path3Graph_avgEdgeWeight_const (1 / 4)
  refine ⟨W, l₀, h₀, θl, θh, γ, path3Graph_isGraphWeight_const (by norm_num),
    path3Graph_connected, fun _ ↦ ⟨by norm_num, le_rfl⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩,
    fun _ ↦ by rw [hα]; norm_num, by norm_num, by norm_num, ?_⟩
  set l := gipLowerBound (avgEdgeWeight path3Graph W) θl l₀
  set h := gipUpperBound (avgEdgeWeight path3Graph W) θl θh h₀
  have hl_val : ∀ j t, l j t = (1 / 2 : ℝ) ^ t := fun j t ↦ by
    simp only [l, gipLowerBound_apply, hα, θl, l₀]; norm_num
  have hh_val : ∀ j t, h j t = 50 * 2 ^ (t - 1) * (1 / 4 : ℝ) ^ t := fun j t ↦ by
    simp only [h, gipUpperBound_apply, hα, θl, θh, h₀, mul_one]
  have hh_nn : ∀ j t, 1 ≤ t → 0 ≤ h j t := fun j t _ ↦ by rw [hh_val]; positivity
  intro hsub
  have hineq := hsub.apply ({0} : Finset (Fin 3)) ({2} : Finset (Fin 3))
  have hinter : ({0} : Finset (Fin 3)) ⊓ ({2} : Finset (Fin 3)) = ∅ := by decide
  have hunion : ({0} : Finset (Fin 3)) ⊔ ({2} : Finset (Fin 3)) = ({0, 2} : Finset (Fin 3)) := rfl
  rw [hinter, hunion] at hineq
  have hf_empty : gipSetInfluence W l h γ h₀ ∅ = 0 := by
    have hz := path3_state_zero_ge hh_nn (rfl : gipState W l h (fun _ ↦ 0) 0 = 0)
    rw [gipSetInfluence_apply, gipTotalInfluence_apply]
    simp only [Finset.notMem_empty, ite_false]
    simp only [path3_nodeInfluence_eq_sum hz, Finset.range_zero, Finset.sum_empty,
      Finset.sum_const_zero]
  have hf_single : ∀ s₀ : Fin 3, (s₀ = 0 ∨ s₀ = 2) → gipSetInfluence W l h γ h₀ {s₀} = 1 := by
    intro s₀ hs₀
    have hx1 : gipState W l h (fun j ↦ if j ∈ ({s₀} : Finset _) then h₀ j else 0) 1 = 0 := by
      ext j; rw [gipState_succ_apply, gipState_zero, path3_adj_sum (1 / 4) _ j]
      refine gipClip_of_lt ?_; rw [hl_val]
      rcases hs₀ with rfl | rfl <;> fin_cases j <;> simp [h₀] <;> norm_num
    have hx_ge1 := path3_state_zero_ge hh_nn hx1
    rw [gipSetInfluence_apply, gipTotalInfluence_apply]
    simp only [path3_nodeInfluence_eq_sum hx_ge1, Finset.range_one, Finset.sum_singleton,
      pow_zero, one_mul, gipState_zero]
    rcases hs₀ with rfl | rfl <;> simp [h₀]
  have hu1 :
      gipState W l h (fun j ↦ if j ∈ ({0, 2} : Finset (Fin 3)) then h₀ j else 0) 1 =
        ![0, 1 / 2, 0] := by
    ext j; rw [gipState_succ_apply, gipState_zero, path3_adj_sum (1 / 4) _ j]
    fin_cases j
    · simp [h₀, hl_val]
    · have hsum : (1 / 4 : ℝ) * (if (0 : Fin 3) ∈ ({0, 2} : Finset _) then h₀ 0 else 0) +
          (1 / 4) * (if (2 : Fin 3) ∈ ({0, 2} : Finset _) then h₀ 2 else 0) = 1 / 2 := by
        simp [h₀]; norm_num
      change gipClip (l 1 1) (h 1 1) ((1 / 4 : ℝ) * (if (0 : Fin 3) ∈ ({0, 2} : Finset _) then
        h₀ 0 else 0) + (1 / 4) * (if (2 : Fin 3) ∈ ({0, 2} : Finset _) then h₀ 2 else 0)) = _
      rw [hsum, gipClip_of_mem (by rw [hl_val]; norm_num) (by rw [hh_val]; norm_num)]; simp
    · simp [h₀, hl_val]
  have hu2 :
      gipState W l h (fun j ↦ if j ∈ ({0, 2} : Finset (Fin 3)) then h₀ j else 0) 2 = 0 := by
    ext j; rw [gipState_succ_apply, hu1, path3_adj_sum (1 / 4) ![0, (1 / 2 : ℝ), 0] j]
    refine gipClip_of_lt ?_; rw [hl_val]; fin_cases j <;> norm_num
  have hu_ge2 := path3_state_zero_ge hh_nn hu2
  have hf_union : gipSetInfluence W l h γ h₀ {0, 2} = 9 / 4 := by
    rw [gipSetInfluence_apply, gipTotalInfluence_apply]
    simp only [path3_nodeInfluence_eq_sum hu_ge2, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, pow_zero, one_mul, pow_one, gipState_zero, hu1]
    simp [Fin.sum_univ_three, h₀, γ]; norm_num
  rw [hf_union, hf_empty, hf_single 0 (Or.inl rfl), hf_single 2 (Or.inr rfl)] at hineq
  norm_num at hineq

end Counterexamples

end Papers.arxiv_2508_12164
