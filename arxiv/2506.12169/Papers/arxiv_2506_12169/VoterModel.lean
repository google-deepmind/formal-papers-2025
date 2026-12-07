module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Federico Capannoli, Diego
   Garlaschelli, Rajat Subhra Hazra, "Voter model on heterogeneous directed networks",
   arXiv:2506.12169v3, https://arxiv.org/abs/2506.12169v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import PaperLib.Probability.InteractingParticleSystem.SpinConfiguration
public import PaperLib.Probability.MixingCutoff.ContinuousChain

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Voter Model, Random Walk Kernel, Invariant Measures, and Consensus Time on Directed Networks

This module formalizes the foundational network, continuous-time random walk, pull voter model,
invariant-measure classification, and consensus-time theory under standard Lean axioms for
`arXiv:2506.12169v3`:

1. **Finite directed multigraphs and continuous-time random walks**:
   edge-multiplicity directed multigraphs `DirectedMultigraph`, out- and in-degrees, neighbor sets,
   structural graph classes (`HasPosOutDeg`, `IsLoopless`, `IsSymmetric`, `IsEulerian`,
   `IsOutRegular`, `IsBiRegular`, `IsStronglyConnected`), normalized random-walk transition rates
   `rwRate` and step matrix `rwStepMatrix`, continuous-time generator `rwGenerator` and conservative
   rate matrix `rwRateMatrix`, unique stationary distribution `rwStationaryDist`, and mean-field
   summary statistics (`maxExitRate`, `maxStationaryMass`, `diagStationaryMass`, `rwMixingTime`).
2. **Pull voter model and invariant-measure classification**:
   single-site pull opinion updates `voterUpdate`, configuration transition kernel `voterRate`,
   infinitesimal generator `voterGenerator` and its exact vertex-pair sum identity, spin-flip
   equivariance (`voterGenerator_comp_flipConfig`, `jumpSemigroup_voterRate_comp_flipConfig`),
   monochromatic absorbing states `allZero` and `allOne`, reachability of consensus on finite
   strongly connected networks, and characterization of all jump-invariant finite and probability
   measures as mixtures of `Measure.dirac allZero` and `Measure.dirac allOne`.
3. **Consensus survival, exponential tail bounds, and Poisson-equation characterization**:
   non-consensus indicator `nonConsensusInd`, survival probabilities `consensusSurvivalFrom` and
   `consensusSurvival`, expected consensus times `expectedConsensusTimeFrom` and
   `expectedConsensusTime`, complement-density symmetry (`consensusSurvival_symm`,
   `expectedConsensusTime_symm`), monotonicity, uniform exponential decay on strongly connected
   networks, and exact evaluation via solutions of `-voterGenerator G h = 1` off
   `{allZero, allOne}`.
4. **Compiled-source discrepancy witnesses**:
   concrete witnesses on strongly connected multigraphs with minimum in- and out-degree `2`
   verifying the coordinate-update typo (`literalPaperVoterUpdate`) and the edge-multiplicity vs
   neighbor-count distinction (`outDeg` vs `outNeighbors.card`).

## Main declarations

* `Papers.arxiv_2506_12169.DirectedMultigraph`,
  `Papers.arxiv_2506_12169.DirectedMultigraph.rwRate`,
  `Papers.arxiv_2506_12169.DirectedMultigraph.rwStepMatrix`,
  `Papers.arxiv_2506_12169.DirectedMultigraph.rwGenerator`,
  `Papers.arxiv_2506_12169.DirectedMultigraph.rwStationaryDist`,
  `Papers.arxiv_2506_12169.DirectedMultigraph.diagStationaryMass`,
  `Papers.arxiv_2506_12169.DirectedMultigraph.rwMixingTime`.
* `Papers.arxiv_2506_12169.voterUpdate`, `Papers.arxiv_2506_12169.voterRate`,
  `Papers.arxiv_2506_12169.voterGenerator`, `Papers.arxiv_2506_12169.voterGenerator_eq_sum`,
  `Papers.arxiv_2506_12169.jumpSemigroup_voterRate_comp_flipConfig`,
  `Papers.arxiv_2506_12169.IsMonochromatic`,
  `Papers.arxiv_2506_12169.isJumpInvariant_voterRate_iff_supported`,
  `Papers.arxiv_2506_12169.eq_dirac_comb_of_isJumpInvariant`.
* `Papers.arxiv_2506_12169.consensusSurvivalFrom`,
  `Papers.arxiv_2506_12169.consensusSurvival`,
  `Papers.arxiv_2506_12169.expectedConsensusTimeFrom`,
  `Papers.arxiv_2506_12169.expectedConsensusTime`,
  `Papers.arxiv_2506_12169.consensusSurvival_symm`,
  `Papers.arxiv_2506_12169.exists_consensusSurvivalFrom_le_exp`,
  `Papers.arxiv_2506_12169.expectedConsensusTimeFrom_eq_of_poisson`,
  `Papers.arxiv_2506_12169.expectedConsensusTime_eq_integral_of_poisson`.
* `Papers.arxiv_2506_12169.literalPaperVoterUpdate`,
  `Papers.arxiv_2506_12169.literalPaperVoterUpdate_discrepancy_fin_three`,
  `Papers.arxiv_2506_12169.outNeighbors_card_lt_outDeg_fin_two`.

## Source correspondence

* Section I (lines 649–653): voter model consensus and invariant Dirac measures on monochromatic
  states.
* Section II.A: voter generator, random-walk transition rates,
  consensus time under $\mathrm{Bern}(u)^{\otimes V}$, continuous-time random walk, unique
  stationary distribution $\pi$, and mixing time $t_{\mathrm{mix}}$.
* Sections IV–V: summary quantities
  $q_{\max}$, $\pi_{\max}$, $\pi_\Delta$, and $t_{\mathrm{mix}}$.

## Formalization Notes

* Section II.A, unnumbered display (lines 744–748): the printed update formula sets
  $\eta^{x \to y}(z) = \eta(x)$ for all $z \ne x$, overwriting uninvolved vertices rather than
  preserving $\eta(z)$; `voterUpdate` formalizes the intended pull update
  `Function.update η x (η y)` and `literalPaperVoterUpdate_discrepancy_fin_three` exhibits a
  strongly connected 2-regular multigraph on `Fin 3` where the printed formula alters uninvolved
  spins and breaks mean conservation.
* Section II.A, line 742 vs Section II.B, line 794: line 742 glosses $d^+_x$ as the number of
  out-neighbor vertices while $A(x,y)$ counts directed edge multiplicity (so
  $q(x,y) = A(x,y)/d^+_x$ would fail to sum to $1$ on multigraphs, witnessed by
  `outNeighbors_card_lt_outDeg_fin_two`); `outDeg` uses the Section II.B edge-multiplicity sum
  $\sum_y A(x,y)$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset
open scoped BigOperators Matrix ENNReal Topology unitInterval

namespace Papers.arxiv_2506_12169

/-! ### 1. Finite Directed Multigraphs and Continuous-Time Random Walk -/

/-- A directed multigraph on vertex type `V`, represented by its directed edge-multiplicity matrix
`adj x y` counting directed edges from `x` to `y` (including self-loops when `x = y`). -/
@[ext]
structure DirectedMultigraph (V : Type*) where
  /-- Number of directed edges from `x` to `y`. -/
  adj : V → V → ℕ

namespace DirectedMultigraph

section DegreesAndPredicates
variable {V : Type*}

/-- Out-degree $d^+_x = \sum_{y \in V} A(x, y)$ of vertex `x` counting edge multiplicities. -/
def outDeg [Fintype V] (G : DirectedMultigraph V) (x : V) : ℕ := ∑ y : V, G.adj x y
theorem outDeg_def [Fintype V] (G : DirectedMultigraph V) (x : V) :
    G.outDeg x = ∑ y : V, G.adj x y := rfl

/-- In-degree $d^-_y = \sum_{x \in V} A(x, y)$ of vertex `y` counting edge multiplicities. -/
def inDeg [Fintype V] (G : DirectedMultigraph V) (y : V) : ℕ := ∑ x : V, G.adj x y
theorem inDeg_def [Fintype V] (G : DirectedMultigraph V) (y : V) :
    G.inDeg y = ∑ x : V, G.adj x y := rfl

/-- Handshaking identity $\sum_x d^+_x = \sum_y d^-_y$ for any finite directed multigraph. -/
theorem sum_outDeg_eq_sum_inDeg [Fintype V] (G : DirectedMultigraph V) :
    ∑ x : V, G.outDeg x = ∑ y : V, G.inDeg y := Finset.sum_comm

theorem adj_le_outDeg [Fintype V] (G : DirectedMultigraph V) (x y : V) :
    G.adj x y ≤ G.outDeg x :=
  Finset.single_le_sum (f := fun z ↦ G.adj x z) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ y)

theorem adj_le_inDeg [Fintype V] (G : DirectedMultigraph V) (x y : V) :
    G.adj x y ≤ G.inDeg y :=
  Finset.single_le_sum (f := fun z ↦ G.adj z y) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)

/-- Set of distinct out-neighbors `{y ∈ V | 0 < G.adj x y}` of vertex `x`. -/
def outNeighbors [Fintype V] (G : DirectedMultigraph V) (x : V) : Finset V :=
  Finset.univ.filter (fun y ↦ 0 < G.adj x y)

@[simp, grind =] theorem mem_outNeighbors [Fintype V] (G : DirectedMultigraph V) (x y : V) :
    y ∈ G.outNeighbors x ↔ 0 < G.adj x y := by simp [outNeighbors]

/-- Set of distinct in-neighbors `{x ∈ V | 0 < G.adj x y}` of vertex `y`. -/
def inNeighbors [Fintype V] (G : DirectedMultigraph V) (y : V) : Finset V :=
  Finset.univ.filter (fun x ↦ 0 < G.adj x y)

@[simp, grind =] theorem mem_inNeighbors [Fintype V] (G : DirectedMultigraph V) (y x : V) :
    x ∈ G.inNeighbors y ↔ 0 < G.adj x y := by simp [inNeighbors]

/-- The number of distinct out-neighbors of `x` is at most its out-degree `outDeg x`. -/
theorem card_outNeighbors_le_outDeg [Fintype V] (G : DirectedMultigraph V) (x : V) :
    (G.outNeighbors x).card ≤ G.outDeg x := by
  calc (G.outNeighbors x).card = ∑ y ∈ G.outNeighbors x, 1 := by simp
    _ ≤ ∑ y ∈ G.outNeighbors x, G.adj x y :=
        Finset.sum_le_sum fun y hy ↦ Nat.succ_le_of_lt ((G.mem_outNeighbors x y).mp hy)
    _ ≤ ∑ y : V, G.adj x y := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- The number of distinct in-neighbors of `y` is at most its in-degree `inDeg y`. -/
theorem card_inNeighbors_le_inDeg [Fintype V] (G : DirectedMultigraph V) (y : V) :
    (G.inNeighbors y).card ≤ G.inDeg y := by
  calc (G.inNeighbors y).card = ∑ x ∈ G.inNeighbors y, 1 := by simp
    _ ≤ ∑ x ∈ G.inNeighbors y, G.adj x y :=
        Finset.sum_le_sum fun x hx ↦ Nat.succ_le_of_lt ((G.mem_inNeighbors y x).mp hx)
    _ ≤ ∑ x : V, G.adj x y := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- Every vertex has strictly positive out-degree $d^+_x > 0$. -/
def HasPosOutDeg [Fintype V] (G : DirectedMultigraph V) : Prop := ∀ x : V, 0 < G.outDeg x
@[simp, grind =] theorem hasPosOutDeg_iff [Fintype V] (G : DirectedMultigraph V) :
    G.HasPosOutDeg ↔ ∀ x : V, 0 < G.outDeg x := Iff.rfl

/-- Absence of self-loops: $A(x, x) = 0$ for every vertex `x`. -/
def IsLoopless (G : DirectedMultigraph V) : Prop := ∀ x : V, G.adj x x = 0
@[simp, grind =] theorem isLoopless_iff (G : DirectedMultigraph V) :
    G.IsLoopless ↔ ∀ x : V, G.adj x x = 0 := Iff.rfl

/-- Undirected (symmetric) edge multiplicities: $A(x, y) = A(y, x)$ for all `x, y`. -/
def IsSymmetric (G : DirectedMultigraph V) : Prop := ∀ x y : V, G.adj x y = G.adj y x
@[simp, grind =] theorem isSymmetric_iff (G : DirectedMultigraph V) :
    G.IsSymmetric ↔ ∀ x y : V, G.adj x y = G.adj y x := Iff.rfl

/-- Degree balance $d^+_x = d^-_x$ at every vertex `x`. -/
def IsEulerian [Fintype V] (G : DirectedMultigraph V) : Prop := ∀ x : V, G.outDeg x = G.inDeg x
@[simp, grind =] theorem isEulerian_iff [Fintype V] (G : DirectedMultigraph V) :
    G.IsEulerian ↔ ∀ x : V, G.outDeg x = G.inDeg x := Iff.rfl

theorem IsSymmetric.isEulerian [Fintype V] {G : DirectedMultigraph V} (hsym : G.IsSymmetric) :
    G.IsEulerian := fun x ↦ Finset.sum_congr rfl fun y _ ↦ hsym x y

/-- Constant out-degree $d^+_x = d$ at every vertex `x`. -/
def IsOutRegular [Fintype V] (G : DirectedMultigraph V) (d : ℕ) : Prop := ∀ x : V, G.outDeg x = d
@[simp, grind =] theorem isOutRegular_iff [Fintype V] (G : DirectedMultigraph V) (d : ℕ) :
    G.IsOutRegular d ↔ ∀ x : V, G.outDeg x = d := Iff.rfl

/-- Constant out-degree and in-degree $d^+_x = d^-_x = d$ at every vertex `x`. -/
def IsBiRegular [Fintype V] (G : DirectedMultigraph V) (d : ℕ) : Prop :=
  ∀ x : V, G.outDeg x = d ∧ G.inDeg x = d
@[simp, grind =] theorem isBiRegular_iff [Fintype V] (G : DirectedMultigraph V) (d : ℕ) :
    G.IsBiRegular d ↔ ∀ x : V, G.outDeg x = d ∧ G.inDeg x = d := Iff.rfl

theorem IsBiRegular.isOutRegular [Fintype V] {G : DirectedMultigraph V} {d : ℕ}
    (h : G.IsBiRegular d) : G.IsOutRegular d := fun x ↦ (h x).1
theorem IsBiRegular.isEulerian [Fintype V] {G : DirectedMultigraph V} {d : ℕ}
    (h : G.IsBiRegular d) : G.IsEulerian := fun x ↦ (h x).1.trans (h x).2.symm

/-- Strong connectivity: between any two vertices `x, y` there is a finite directed path of
positive-multiplicity edges. -/
def IsStronglyConnected (G : DirectedMultigraph V) : Prop :=
  ∀ x y : V, Relation.ReflTransGen (fun u v ↦ 0 < G.adj u v) x y
@[simp, grind =] theorem isStronglyConnected_iff (G : DirectedMultigraph V) :
    G.IsStronglyConnected ↔ ∀ x y : V, Relation.ReflTransGen (fun u v ↦ 0 < G.adj u v) x y :=
  Iff.rfl

/-- On a nontrivial finite vertex set, every strongly connected directed multigraph has strictly
positive out-degree at every vertex. -/
theorem IsStronglyConnected.hasPosOutDeg [Fintype V] [Nontrivial V] {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) : G.HasPosOutDeg := fun x ↦ by
  obtain ⟨y, hxy⟩ := exists_ne x
  rcases Relation.ReflTransGen.cases_head (hconn x y) with rfl | ⟨z, hxz, _⟩
  · exact absurd rfl hxy
  · exact lt_of_lt_of_le hxz (G.adj_le_outDeg x z)

theorem HasPosOutDeg.exists_adj_pos [Fintype V] {G : DirectedMultigraph V}
    (hpos : G.HasPosOutDeg) (x : V) : ∃ y : V, 0 < G.adj x y := by
  obtain ⟨y, _, hy⟩ := (Finset.sum_pos_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp (hpos x)
  exact ⟨y, hy⟩

end DegreesAndPredicates

section RandomWalk
variable {V : Type*} [Fintype V]

/-- Normalized random-walk transition rate $q(x, y) = A(x, y) / d^+_x$. -/
def rwRate (G : DirectedMultigraph V) (x y : V) : ℝ := (G.adj x y : ℝ) / (G.outDeg x : ℝ)
theorem rwRate_def (G : DirectedMultigraph V) (x y : V) :
    G.rwRate x y = (G.adj x y : ℝ) / (G.outDeg x : ℝ) := rfl

theorem rwRate_nonneg (G : DirectedMultigraph V) (x y : V) : 0 ≤ G.rwRate x y :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem hasNonnegOffDiag_rwRate (G : DirectedMultigraph V) :
    ProbabilityTheory.HasNonnegOffDiag G.rwRate :=
  ProbabilityTheory.hasNonnegOffDiag_of_nonneg G.rwRate_nonneg

theorem rwRate_pos_iff {G : DirectedMultigraph V} (hpos : G.HasPosOutDeg) (x y : V) :
    0 < G.rwRate x y ↔ 0 < G.adj x y := by
  rw [rwRate_def, div_pos_iff_of_pos_right (Nat.cast_pos.mpr (hpos x)), Nat.cast_pos]

/-- Under `HasPosOutDeg`, the outgoing random-walk rates from any vertex `x` sum to `1`. -/
theorem sum_rwRate_eq_one {G : DirectedMultigraph V} (hpos : G.HasPosOutDeg) (x : V) :
    ∑ y : V, G.rwRate x y = 1 := by
  simp_rw [rwRate_def, ← Finset.sum_div, ← Nat.cast_sum, ← outDeg_def]
  exact div_self (Nat.cast_ne_zero.mpr (hpos x).ne')

/-- Discrete-time random-walk transition matrix $P_G(x, y) = q(x, y)$. -/
def rwStepMatrix (G : DirectedMultigraph V) : Matrix V V ℝ := Matrix.of G.rwRate
@[simp, grind =] theorem rwStepMatrix_apply (G : DirectedMultigraph V) (x y : V) :
    G.rwStepMatrix x y = G.rwRate x y := rfl

theorem isStochasticMatrix_rwStepMatrix {G : DirectedMultigraph V} (hpos : G.HasPosOutDeg) :
    ProbabilityTheory.IsStochasticMatrix G.rwStepMatrix :=
  ⟨fun x y ↦ G.rwRate_nonneg x y, G.sum_rwRate_eq_one hpos⟩

private theorem exists_pow_rwStepMatrix_pos_of_reflTransGen [DecidableEq V]
    {G : DirectedMultigraph V} {x y : V}
    (hp : Relation.ReflTransGen (fun u v ↦ 0 < G.adj u v) x y) :
    ∃ m : ℕ, 0 < (G.rwStepMatrix ^ m) x y := by
  induction hp with
  | refl => exact ⟨0, by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨m, hm⟩ := ih
    have hbc_rate : 0 < G.rwStepMatrix b c := div_pos (Nat.cast_pos.mpr hbc)
      (Nat.cast_pos.mpr (lt_of_lt_of_le hbc (G.adj_le_outDeg b c)))
    exact ⟨m + 1, by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos'
        (fun z _ ↦ mul_nonneg (Matrix.pow_apply_nonneg G.rwRate_nonneg m x z) (G.rwRate_nonneg z c))
        ⟨b, Finset.mem_univ b, mul_pos hm hbc_rate⟩⟩

/-- For any strongly connected directed multigraph with positive out-degrees, `G.rwStepMatrix` is
irreducible. -/
theorem isIrreducible_rwStepMatrix {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) :
    G.rwStepMatrix.IsIrreducible := by
  classical
  have hnn : ∀ i j, 0 ≤ G.rwStepMatrix i j := fun i j ↦ G.rwRate_nonneg i j
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]; intro i j
  obtain ⟨z, hiz⟩ := hpos.exists_adj_pos i
  obtain ⟨m, hm⟩ := exists_pow_rwStepMatrix_pos_of_reflTransGen (hconn z j)
  refine ⟨1 + m, by omega, ?_⟩
  rw [pow_add, pow_one, Matrix.mul_apply]
  exact Finset.sum_pos' (fun u _ ↦ mul_nonneg (hnn i u) (Matrix.pow_apply_nonneg hnn m u j))
    ⟨z, Finset.mem_univ z, mul_pos ((G.rwRate_pos_iff hpos i z).mpr hiz) hm⟩

theorem IsStronglyConnected.isIrreducible_rwStepMatrix [Nontrivial V] {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) : G.rwStepMatrix.IsIrreducible :=
  G.isIrreducible_rwStepMatrix hconn hconn.hasPosOutDeg

/-- Continuous-time random-walk generator $(\mathcal{L}_{\mathrm{rw}} f)(x) =
\sum_{y \in V} q(x, y)(f(y) - f(x))$. -/
def rwGenerator (G : DirectedMultigraph V) (f : V → ℝ) (x : V) : ℝ :=
  ProbabilityTheory.jumpGenerator G.rwRate f x
theorem rwGenerator_def (G : DirectedMultigraph V) (f : V → ℝ) :
    G.rwGenerator f = ProbabilityTheory.jumpGenerator G.rwRate f := rfl
@[simp, grind =] theorem rwGenerator_apply (G : DirectedMultigraph V) (f : V → ℝ) (x : V) :
    G.rwGenerator f x = ∑ y : V, G.rwRate x y * (f y - f x) := rfl

/-- Conservative continuous-time random-walk rate matrix $Q_{\mathrm{rw}} = Q_{q}$. -/
def rwRateMatrix (G : DirectedMultigraph V) : Matrix V V ℝ :=
  ProbabilityTheory.jumpRateMatrix G.rwRate
theorem rwRateMatrix_def (G : DirectedMultigraph V) :
    G.rwRateMatrix = ProbabilityTheory.jumpRateMatrix G.rwRate := rfl

/-- Under `HasPosOutDeg`, the conservative random-walk rate matrix equals $P_G - I$. -/
theorem rwRateMatrix_eq_rwStepMatrix_sub_one [DecidableEq V] {G : DirectedMultigraph V}
    (hpos : G.HasPosOutDeg) :
    G.rwRateMatrix = G.rwStepMatrix - (1 : Matrix V V ℝ) := by
  ext x y; rw [rwRateMatrix_def]
  by_cases hxy : x = y
  · subst hxy
    rw [ProbabilityTheory.jumpRateMatrix_diag, Matrix.sub_apply, rwStepMatrix_apply,
      Matrix.one_apply_eq]
    have hsum := G.sum_rwRate_eq_one hpos x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at hsum; linarith
  · rw [ProbabilityTheory.jumpRateMatrix_of_ne G.rwRate hxy, Matrix.sub_apply, rwStepMatrix_apply,
      Matrix.one_apply_ne hxy, sub_zero]

/-- Canonical stationary distribution $\pi_G$ of the random walk on `G`. -/
def rwStationaryDist (G : DirectedMultigraph V) : V → ℝ := G.rwStepMatrix.stationaryDist
theorem rwStationaryDist_def (G : DirectedMultigraph V) :
    G.rwStationaryDist = G.rwStepMatrix.stationaryDist := rfl

theorem rwStationaryDist_pos {G : DirectedMultigraph V} (hconn : G.IsStronglyConnected)
    (hpos : G.HasPosOutDeg) (x : V) : 0 < G.rwStationaryDist x :=
  Matrix.stationaryDist_pos (G.isIrreducible_rwStepMatrix hconn hpos) x

theorem isProbDist_rwStationaryDist [Nonempty V] {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) :
    ProbabilityTheory.IsProbDist G.rwStationaryDist :=
  Matrix.isProbDist_stationaryDist (G.isIrreducible_rwStepMatrix hconn hpos)

theorem isStationaryMeasure_rwStationaryDist {G : DirectedMultigraph V} (hpos : G.HasPosOutDeg) :
    ProbabilityTheory.IsStationaryMeasure G.rwStepMatrix G.rwStationaryDist :=
  Matrix.isStationaryMeasure_stationaryDist (G.isStochasticMatrix_rwStepMatrix hpos)

theorem eq_rwStationaryDist_of_isStationaryMeasure {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) {π : V → ℝ}
    (hstat : ProbabilityTheory.IsStationaryMeasure G.rwStepMatrix π)
    (hprob : ProbabilityTheory.IsProbDist π) : π = G.rwStationaryDist :=
  Matrix.eq_stationaryDist_of_isStationaryMeasure (G.isStochasticMatrix_rwStepMatrix hpos)
    (G.isIrreducible_rwStepMatrix hconn hpos) hstat hprob

theorem isJumpInvariant_rwStationaryDist [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : DirectedMultigraph V} (hconn : G.IsStronglyConnected)
    (hpos : G.HasPosOutDeg) :
    ProbabilityTheory.IsJumpInvariant
      (G.isProbDist_rwStationaryDist hconn hpos).toPMF.toMeasure G.rwRate := by
  classical
  let hprob := G.isProbDist_rwStationaryDist hconn hpos
  rw [ProbabilityTheory.isJumpInvariant_iff_vecMul_jumpRateMatrix, ← rwRateMatrix_def,
    G.rwRateMatrix_eq_rwStepMatrix_sub_one hpos]
  have hreal : (fun y : V ↦ hprob.toPMF.toMeasure.real {y}) = G.rwStationaryDist := funext fun y ↦
    by rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
        ProbabilityTheory.IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hprob.nonneg y)]
  rw [hreal]; exact (G.isStationaryMeasure_rwStationaryDist hpos).vecMul_sub_one_eq_zero

/-- Maximum off-diagonal exit rate $q_{\max} = \max_{x \in V} \sum_{y \ne x} q(x, y)$ (`0` if `V`
is empty). -/
def maxExitRate (G : DirectedMultigraph V) : ℝ := by
  classical
  exact if h : (Finset.univ : Finset V).Nonempty then
    Finset.univ.sup' h (fun x ↦ ∑ y ∈ Finset.univ.erase x, G.rwRate x y) else 0

theorem maxExitRate_eq_sup' [Nonempty V] [DecidableEq V] (G : DirectedMultigraph V) :
    G.maxExitRate = Finset.univ.sup' Finset.univ_nonempty
      (fun x ↦ ∑ y ∈ Finset.univ.erase x, G.rwRate x y) := by
  rw [maxExitRate]; split_ifs with h
  · exact Finset.sup'_congr Finset.univ_nonempty rfl fun x _ ↦
      Finset.sum_congr (by ext y; simp) fun _ _ ↦ rfl
  · exact absurd Finset.univ_nonempty h

theorem maxExitRate_mem_Icc {G : DirectedMultigraph V} (hpos : G.HasPosOutDeg) :
    0 ≤ G.maxExitRate ∧ G.maxExitRate ≤ 1 := by
  classical
  by_cases hV : Nonempty V
  · rw [G.maxExitRate_eq_sup']; obtain ⟨x₀⟩ := hV
    refine ⟨(Finset.sum_nonneg fun y _ ↦ G.rwRate_nonneg x₀ y).trans
        (Finset.le_sup' (f := fun x ↦ ∑ y ∈ Finset.univ.erase x, G.rwRate x y)
          (Finset.mem_univ x₀)), Finset.sup'_le _ _ fun x _ ↦ ?_⟩
    exact (Finset.sum_le_univ_sum_of_nonneg fun y ↦ G.rwRate_nonneg x y).trans
      (G.sum_rwRate_eq_one hpos x).le
  · simp [maxExitRate, show ¬ (Finset.univ : Finset V).Nonempty from fun ⟨x, _⟩ ↦ hV ⟨x⟩]

/-- Maximum stationary probability $\pi_{\max} = \max_{x \in V} \pi_G(x)$ (`0` if `V` is empty). -/
def maxStationaryMass (G : DirectedMultigraph V) : ℝ :=
  if h : (Finset.univ : Finset V).Nonempty then Finset.univ.sup' h G.rwStationaryDist else 0

theorem maxStationaryMass_eq_sup' [Nonempty V] (G : DirectedMultigraph V) :
    G.maxStationaryMass = Finset.univ.sup' Finset.univ_nonempty G.rwStationaryDist := by
  simp [maxStationaryMass, Finset.univ_nonempty]

theorem rwStationaryDist_le_maxStationaryMass [Nonempty V] (G : DirectedMultigraph V) (x : V) :
    G.rwStationaryDist x ≤ G.maxStationaryMass := by
  rw [G.maxStationaryMass_eq_sup']; exact Finset.le_sup' G.rwStationaryDist (Finset.mem_univ x)

/-- Diagonal stationary concentration $\pi_\Delta = \sum_{x \in V} \pi_G(x)^2$. -/
def diagStationaryMass (G : DirectedMultigraph V) : ℝ := ∑ x : V, G.rwStationaryDist x ^ 2
theorem diagStationaryMass_def (G : DirectedMultigraph V) :
    G.diagStationaryMass = ∑ x : V, G.rwStationaryDist x ^ 2 := rfl

theorem one_div_card_le_diagStationaryMass [Nonempty V] {G : DirectedMultigraph V}
    (hprob : ProbabilityTheory.IsProbDist G.rwStationaryDist) :
    1 / (Fintype.card V : ℝ) ≤ G.diagStationaryMass := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), diagStationaryMass_def]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset V)
    (r := G.rwStationaryDist) (f := fun _ : V ↦ (1 : ℝ))
    (g := fun x : V ↦ G.rwStationaryDist x ^ 2)
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ le_of_eq (one_mul _).symm)
  simp only [hprob.sum_eq_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hcs
  linarith

theorem diagStationaryMass_pos [Nonempty V] {G : DirectedMultigraph V}
    (hprob : ProbabilityTheory.IsProbDist G.rwStationaryDist) : 0 < G.diagStationaryMass :=
  (div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)).trans_le
    (G.one_div_card_le_diagStationaryMass hprob)

theorem diagStationaryMass_le_maxStationaryMass {G : DirectedMultigraph V}
    (hprob : ProbabilityTheory.IsProbDist G.rwStationaryDist) :
    G.diagStationaryMass ≤ G.maxStationaryMass := by
  have : Nonempty V := hprob.nonempty
  calc ∑ x : V, G.rwStationaryDist x ^ 2
      = ∑ x : V, G.rwStationaryDist x * G.rwStationaryDist x :=
        Finset.sum_congr rfl fun _ _ ↦ sq _
    _ ≤ ∑ x : V, G.rwStationaryDist x * G.maxStationaryMass :=
        Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (G.rwStationaryDist_le_maxStationaryMass x) (hprob.nonneg x)
    _ = G.maxStationaryMass := by rw [← Finset.sum_mul, hprob.sum_eq_one, one_mul]

/-- Continuous-time random-walk mixing time $t_{\mathrm{mix}} = t_{\mathrm{mix}}(1 / 4)$. -/
def rwMixingTime [DecidableEq V] (G : DirectedMultigraph V) : ℝ :=
  G.rwRateMatrix.ctmcMixingTime G.rwStationaryDist (1 / 4)
theorem rwMixingTime_def [DecidableEq V] (G : DirectedMultigraph V) :
    G.rwMixingTime = G.rwRateMatrix.ctmcMixingTime G.rwStationaryDist (1 / 4) := rfl
theorem rwMixingTime_nonneg [DecidableEq V] (G : DirectedMultigraph V) : 0 ≤ G.rwMixingTime :=
  Matrix.ctmcMixingTime_nonneg _ _ _

end RandomWalk

end DirectedMultigraph

/-! ### 2. Pull Voter Model, Monochromatic States, and Invariant Measures -/

section VoterModel

variable {V : Type*}

/-- Single-step pull voter update $\eta^{x \to y}$ setting coordinate `x` to `η y` while leaving
all other coordinates unchanged. -/
def voterUpdate [DecidableEq V] (η : V → Bool) (x y : V) : V → Bool :=
  Function.update η x (η y)

/-- Definitional expansion of `voterUpdate`. -/
theorem voterUpdate_def [DecidableEq V] (η : V → Bool) (x y : V) :
    voterUpdate η x y = Function.update η x (η y) := rfl

/-- Evaluating `voterUpdate η x y` at the updated vertex `x` yields `η y`. -/
@[simp, grind =]
theorem voterUpdate_same [DecidableEq V] (η : V → Bool) (x y : V) :
    voterUpdate η x y x = η y := by
  simp [voterUpdate_def]

/-- Evaluating `voterUpdate η x y` at any vertex `z ≠ x` preserves `η z`. -/
@[simp, grind =]
theorem voterUpdate_of_ne [DecidableEq V] (η : V → Bool) {x y z : V} (hzx : z ≠ x) :
    voterUpdate η x y z = η z := by
  simp [voterUpdate_def, hzx]

/-- Updating vertex `x` from itself leaves the configuration unchanged. -/
@[simp, grind =]
theorem voterUpdate_self [DecidableEq V] (η : V → Bool) (x : V) :
    voterUpdate η x x = η :=
  Function.update_eq_self x η

/-- Updating `x` from `y` when `η x = η y` leaves `η` unchanged. -/
theorem voterUpdate_eq_self_of_eq [DecidableEq V] {η : V → Bool} {x y : V} (hxy : η x = η y) :
    voterUpdate η x y = η := by
  rw [voterUpdate_def, ← hxy, Function.update_eq_self]

/-- Pull voter updates commute with the global spin-flip involution `flipConfig`. -/
@[simp, grind =]
theorem voterUpdate_flipConfig [DecidableEq V] (η : V → Bool) (x y : V) :
    voterUpdate (ProbabilityTheory.flipConfig η) x y =
      ProbabilityTheory.flipConfig (voterUpdate η x y) := by
  ext z; by_cases hzx : z = x <;> simp [hzx]

/-- All-zeros monochromatic configuration $\bar{0} : V \to \mathrm{Bool}$. -/
def allZero : V → Bool := fun _ ↦ false

theorem allZero_def : (allZero : V → Bool) = fun _ ↦ false := rfl

@[simp, grind =] theorem allZero_apply (x : V) : (allZero : V → Bool) x = false := rfl

/-- All-ones monochromatic configuration $\bar{1} : V \to \mathrm{Bool}$. -/
def allOne : V → Bool := fun _ ↦ true

theorem allOne_def : (allOne : V → Bool) = fun _ ↦ true := rfl

@[simp, grind =] theorem allOne_apply (x : V) : (allOne : V → Bool) x = true := rfl

@[simp] theorem flipConfig_allZero : ProbabilityTheory.flipConfig (allZero : V → Bool) = allOne :=
  rfl
@[simp] theorem flipConfig_allOne : ProbabilityTheory.flipConfig (allOne : V → Bool) = allZero :=
  rfl

@[simp] theorem flipConfig_eq_allOne_iff {η : V → Bool} :
    ProbabilityTheory.flipConfig η = allOne ↔ η = allZero :=
  ⟨fun h ↦ by rw [← ProbabilityTheory.flipConfig_flipConfig η, h, flipConfig_allOne],
   fun h ↦ by rw [h, flipConfig_allZero]⟩

@[simp] theorem flipConfig_eq_allZero_iff {η : V → Bool} :
    ProbabilityTheory.flipConfig η = allZero ↔ η = allOne :=
  ⟨fun h ↦ by rw [← ProbabilityTheory.flipConfig_flipConfig η, h, flipConfig_allZero],
   fun h ↦ by rw [h, flipConfig_allOne]⟩

theorem allZero_ne_allOne [Nonempty V] : (allZero : V → Bool) ≠ allOne := fun h ↦ by
  simpa using congrFun h (Classical.arbitrary V)

@[simp] theorem voterUpdate_allZero [DecidableEq V] (x y : V) :
    voterUpdate (allZero : V → Bool) x y = allZero := voterUpdate_eq_self_of_eq rfl

@[simp] theorem voterUpdate_allOne [DecidableEq V] (x y : V) :
    voterUpdate (allOne : V → Bool) x y = allOne := voterUpdate_eq_self_of_eq rfl

/-- Monochromaticity predicate $\eta \in \{\bar{0}, \bar{1}\}$. -/
def IsMonochromatic (η : V → Bool) : Prop := η = allZero ∨ η = allOne

theorem isMonochromatic_def (η : V → Bool) : IsMonochromatic η = (η = allZero ∨ η = allOne) := rfl

@[simp, grind =] theorem isMonochromatic_iff {η : V → Bool} :
    IsMonochromatic η ↔ η = allZero ∨ η = allOne := Iff.rfl

theorem isMonochromatic_allZero : IsMonochromatic (allZero : V → Bool) := Or.inl rfl
theorem isMonochromatic_allOne : IsMonochromatic (allOne : V → Bool) := Or.inr rfl

theorem isMonochromatic_flipConfig {η : V → Bool} :
    IsMonochromatic (ProbabilityTheory.flipConfig η) ↔ IsMonochromatic η := by
  simp [isMonochromatic_iff, or_comm]

/-- Any non-monochromatic configuration takes both Boolean values `false` and `true`. -/
theorem exists_false_and_true_of_not_isMonochromatic {η : V → Bool} (h : ¬ IsMonochromatic η) :
    (∃ u : V, η u = false) ∧ (∃ v : V, η v = true) := by
  rw [isMonochromatic_iff, not_or] at h
  refine ⟨by by_contra hno; push Not at hno
             exact h.2 (funext fun x ↦ Bool.eq_true_of_not_eq_false (hno x)),
    by by_contra hno; push Not at hno
       exact h.1 (funext fun x ↦ Bool.eq_false_iff.mpr (hno x))⟩

/-- Transition rate kernel of the pull voter model on `(V → Bool)`:
$q_{\mathrm{vm}}(\eta, \xi) = \sum_{x, y \in V} \mathbf{1}_{\eta^{x \to y} = \xi}\, q(x, y)$. -/
def voterRate [Fintype V] [DecidableEq V] (G : DirectedMultigraph V) (η ξ : V → Bool) : ℝ :=
  ∑ x : V, ∑ y : V, if voterUpdate η x y = ξ then G.rwRate x y else 0

theorem voterRate_def [Fintype V] [DecidableEq V] (G : DirectedMultigraph V) (η ξ : V → Bool) :
    voterRate G η ξ = ∑ x : V, ∑ y : V, if voterUpdate η x y = ξ then G.rwRate x y else 0 := rfl

theorem voterRate_nonneg [Fintype V] [DecidableEq V] (G : DirectedMultigraph V) (η ξ : V → Bool) :
    0 ≤ voterRate G η ξ :=
  Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ by
    split_ifs <;> [exact G.rwRate_nonneg x y; exact le_rfl]

theorem hasNonnegOffDiag_voterRate [Fintype V] [DecidableEq V] (G : DirectedMultigraph V) :
    ProbabilityTheory.HasNonnegOffDiag (voterRate G) :=
  ProbabilityTheory.hasNonnegOffDiag_of_nonneg (voterRate_nonneg G)

theorem voterRate_voterUpdate_pos [Fintype V] [DecidableEq V] {G : DirectedMultigraph V}
    (η : V → Bool) {x y : V} (hq : 0 < G.rwRate x y) :
    0 < voterRate G η (voterUpdate η x y) := by
  rw [voterRate_def]
  refine Finset.sum_pos' (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ by
      split_ifs <;> [exact G.rwRate_nonneg u v; exact le_rfl]) ⟨x, Finset.mem_univ x, ?_⟩
  exact Finset.sum_pos' (fun v _ ↦ by split_ifs <;> [exact G.rwRate_nonneg x v; exact le_rfl])
    ⟨y, Finset.mem_univ y, by simp [hq]⟩

theorem voterRate_allZero_of_ne [Fintype V] [DecidableEq V] (G : DirectedMultigraph V)
    {ξ : V → Bool} (hξ : allZero ≠ ξ) : voterRate G allZero ξ = 0 := by
  rw [voterRate_def]; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hξ]

theorem voterRate_allOne_of_ne [Fintype V] [DecidableEq V] (G : DirectedMultigraph V)
    {ξ : V → Bool} (hξ : allOne ≠ ξ) : voterRate G allOne ξ = 0 := by
  rw [voterRate_def]; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hξ]

/-- Infinitesimal generator $\mathcal{L}_{\mathrm{vm}}$ of the pull voter model, defined via
`ProbabilityTheory.jumpGenerator (voterRate G)`. -/
def voterGenerator [Fintype V] [DecidableEq V] (G : DirectedMultigraph V)
    (f : (V → Bool) → ℝ) (η : V → Bool) : ℝ :=
  ProbabilityTheory.jumpGenerator (voterRate G) f η

theorem voterGenerator_def [Fintype V] [DecidableEq V] (G : DirectedMultigraph V)
    (f : (V → Bool) → ℝ) :
    voterGenerator G f = ProbabilityTheory.jumpGenerator (voterRate G) f := rfl

/-- Exact vertex-pair sum formula for the voter model generator:
$(\mathcal{L}_{\mathrm{vm}} f)(\eta) =
\sum_{x \in V} \sum_{y \in V} q(x, y) (f(\eta^{x \to y}) - f(\eta))$. -/
theorem voterGenerator_eq_sum [Fintype V] [DecidableEq V] (G : DirectedMultigraph V)
    (f : (V → Bool) → ℝ) (η : V → Bool) :
    voterGenerator G f η =
      ∑ x : V, ∑ y : V, G.rwRate x y * (f (voterUpdate η x y) - f η) := by
  rw [voterGenerator, ProbabilityTheory.jumpGenerator_apply]
  simp_rw [voterRate_def, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp [ite_mul]

@[simp]
theorem voterGenerator_allZero [Fintype V] [DecidableEq V] (G : DirectedMultigraph V)
    (f : (V → Bool) → ℝ) : voterGenerator G f allZero = 0 := by
  rw [voterGenerator_eq_sum]; simp

@[simp]
theorem voterGenerator_allOne [Fintype V] [DecidableEq V] (G : DirectedMultigraph V)
    (f : (V → Bool) → ℝ) : voterGenerator G f allOne = 0 := by
  rw [voterGenerator_eq_sum]; simp

theorem jumpSemigroup_voterRate_eq_self_of_absorbing [Fintype V] [DecidableEq V]
    (G : DirectedMultigraph V) {η : V → Bool}
    (habs : ∀ ξ : V → Bool, η ≠ ξ → voterRate G η ξ = 0)
    (f : (V → Bool) → ℝ) (t : ℝ) :
    ProbabilityTheory.jumpSemigroup (voterRate G) t f η = f η := by
  have hgen : ∀ g : (V → Bool) → ℝ, ProbabilityTheory.jumpGenerator (voterRate G) g η = 0 := by
    intro g; rw [ProbabilityTheory.jumpGenerator_eq_sum_erase]
    exact Finset.sum_eq_zero fun ξ hξ ↦ by
      rw [habs ξ (Finset.ne_of_mem_erase hξ).symm, zero_mul]
  have hderiv (s : ℝ) :
      HasDerivAt (fun u ↦ ProbabilityTheory.jumpSemigroup (voterRate G) u f η) 0 s := by
    simpa only [hgen (ProbabilityTheory.jumpSemigroup (voterRate G) s f)] using
      ProbabilityTheory.hasDerivAt_jumpSemigroup (voterRate G) f η s
  simpa using is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

@[simp]
theorem jumpSemigroup_voterRate_allZero [Fintype V] [DecidableEq V] (G : DirectedMultigraph V)
    (f : (V → Bool) → ℝ) (t : ℝ) :
    ProbabilityTheory.jumpSemigroup (voterRate G) t f allZero = f allZero :=
  jumpSemigroup_voterRate_eq_self_of_absorbing G (fun _ ↦ voterRate_allZero_of_ne G) f t

@[simp]
theorem jumpSemigroup_voterRate_allOne [Fintype V] [DecidableEq V] (G : DirectedMultigraph V)
    (f : (V → Bool) → ℝ) (t : ℝ) :
    ProbabilityTheory.jumpSemigroup (voterRate G) t f allOne = f allOne :=
  jumpSemigroup_voterRate_eq_self_of_absorbing G (fun _ ↦ voterRate_allOne_of_ne G) f t

/-- Spin-flip equivariance of `voterGenerator`:
$(\mathcal{L}_{\mathrm{vm}} (f \circ \mathrm{flip}))(\eta) =
(\mathcal{L}_{\mathrm{vm}} f)(\mathrm{flip}(\eta))$. -/
theorem voterGenerator_comp_flipConfig [Fintype V] [DecidableEq V] (G : DirectedMultigraph V)
    (f : (V → Bool) → ℝ) (η : V → Bool) :
    voterGenerator G (fun ξ ↦ f (ProbabilityTheory.flipConfig ξ)) η =
      voterGenerator G f (ProbabilityTheory.flipConfig η) := by
  simp_rw [voterGenerator_eq_sum, voterUpdate_flipConfig]

/-- Spin-flip equivariance of the continuous-time voter semigroup:
$(P_t^{\mathrm{vm}} (f \circ \mathrm{flip}))(\eta) =
(P_t^{\mathrm{vm}} f)(\mathrm{flip}(\eta))$. -/
theorem jumpSemigroup_voterRate_comp_flipConfig [Fintype V] [DecidableEq V]
    (G : DirectedMultigraph V) (t : ℝ) (f : (V → Bool) → ℝ) (η : V → Bool) :
    ProbabilityTheory.jumpSemigroup (voterRate G) t
      (fun ξ ↦ f (ProbabilityTheory.flipConfig ξ)) η =
      ProbabilityTheory.jumpSemigroup (voterRate G) t f (ProbabilityTheory.flipConfig η) := by
  have hpow : ∀ (n : ℕ) (ξ : V → Bool),
      (ProbabilityTheory.unifStepCLM (voterRate G) ^ n)
        (fun ζ ↦ f (ProbabilityTheory.flipConfig ζ)) ξ =
      (ProbabilityTheory.unifStepCLM (voterRate G) ^ n) f
        (ProbabilityTheory.flipConfig ξ) := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro ξ
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        show (ProbabilityTheory.unifStepCLM (voterRate G) ^ m)
            (fun ζ ↦ f (ProbabilityTheory.flipConfig ζ)) =
            fun ζ ↦ (ProbabilityTheory.unifStepCLM (voterRate G) ^ m) f
              (ProbabilityTheory.flipConfig ζ) from funext ih,
        ProbabilityTheory.unifStepCLM_apply, ProbabilityTheory.unifStepCLM_apply]
      exact congrArg (fun r ↦ _ + _ * r) (voterGenerator_comp_flipConfig G _ ξ)
  exact (ProbabilityTheory.hasSum_jumpSemigroup_unif (voterRate G) t _ η).unique <|
    (ProbabilityTheory.hasSum_jumpSemigroup_unif (voterRate G) t f
      (ProbabilityTheory.flipConfig η)).congr_fun fun n ↦ by rw [hpow n η]

/-- The Dirac measure at `allZero` is jump-invariant for the voter model on any finite directed
multigraph. -/
theorem isJumpInvariant_dirac_allZero [Fintype V] [DecidableEq V] (G : DirectedMultigraph V) :
    ProbabilityTheory.IsJumpInvariant (Measure.dirac (allZero : V → Bool)) (voterRate G) := by
  intro g
  rw [integral_dirac' _ allZero (measurable_of_finite _).stronglyMeasurable,
    ← congrFun (voterGenerator_def G g) allZero, voterGenerator_allZero]

/-- The Dirac measure at `allOne` is jump-invariant for the voter model on any finite directed
multigraph. -/
theorem isJumpInvariant_dirac_allOne [Fintype V] [DecidableEq V] (G : DirectedMultigraph V) :
    ProbabilityTheory.IsJumpInvariant (Measure.dirac (allOne : V → Bool)) (voterRate G) := by
  intro g
  rw [integral_dirac' _ allOne (measurable_of_finite _).stronglyMeasurable,
    ← congrFun (voterGenerator_def G g) allOne, voterGenerator_allOne]

private theorem exists_edge_into_set_of_stronglyConnected [Fintype V]
    {G : DirectedMultigraph V} (hconn : G.IsStronglyConnected)
    {A : Finset V} (hAne : A.Nonempty) (hAnu : A ≠ Finset.univ) :
    ∃ x ∉ A, ∃ y ∈ A, 0 < G.adj x y := by
  classical
  obtain ⟨y₀, hy₀⟩ := hAne
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∉ A := by
    by_contra hall; push Not at hall
    exact hAnu (Finset.eq_univ_iff_forall.mpr hall)
  have hstep : ∀ {u v : V}, Relation.ReflTransGen (fun a b ↦ 0 < G.adj a b) u v →
      u ∉ A → v ∈ A → ∃ x ∉ A, ∃ y ∈ A, 0 < G.adj x y := by
    intro u v huv
    induction huv with
    | refl => intro hu hv; exact absurd hv hu
    | @tail w z _ hwz ih =>
      intro hu hz
      by_cases hw : w ∈ A
      · exact ih hu hw
      · exact ⟨w, hw, z, hz, hwz⟩
  exact hstep (hconn x₀ y₀) hx₀ hy₀

/-- On a strongly connected directed multigraph with positive out-degrees, every configuration `η`
having at least one vertex of spin `b` can reach the monochromatic configuration `fun _ ↦ b` via a
finite chain of strictly positive `voterRate` transitions. -/
theorem reachable_monochromatic_of_exists_eq [Fintype V] [DecidableEq V]
    {G : DirectedMultigraph V} (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg)
    (b : Bool) :
    ∀ η : V → Bool, (∃ v : V, η v = b) →
      Relation.ReflTransGen (fun ξ₁ ξ₂ ↦ 0 < voterRate G ξ₁ ξ₂) η (fun _ ↦ b) := by
  suffices hcard : ∀ k : ℕ, ∀ η : V → Bool,
      (Finset.univ.filter (fun z ↦ η z ≠ b)).card = k → (∃ v : V, η v = b) →
      Relation.ReflTransGen (fun ξ₁ ξ₂ ↦ 0 < voterRate G ξ₁ ξ₂) η (fun _ ↦ b) by
    intro η hη; exact hcard _ η rfl hη
  intro k; induction k with
  | zero =>
    intro η hk _
    have hEq : η = fun _ ↦ b := funext fun z ↦ by
      by_contra hne
      exact Finset.card_eq_zero.mp hk ▸ Finset.notMem_empty z <| by simp [hne]
    subst hEq; exact Relation.ReflTransGen.refl
  | succ m ih =>
    intro η hk ⟨v₀, hv₀⟩
    let A : Finset V := Finset.univ.filter (fun z ↦ η z = b)
    have hAne : A.Nonempty := ⟨v₀, by simp [A, hv₀]⟩
    have hAnu : A ≠ Finset.univ := fun huniv ↦ by
      have hpos_card : 0 < (Finset.univ.filter (fun z ↦ η z ≠ b)).card := by omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos_card
      have hwA : w ∈ A := huniv ▸ Finset.mem_univ w
      exact (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hwA).2
    obtain ⟨x, hxA, y, hyA, hxy⟩ := exists_edge_into_set_of_stronglyConnected hconn hAne hAnu
    have hyb : η y = b := (Finset.mem_filter.mp hyA).2
    have hxb : η x ≠ b := fun h ↦ hxA (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    let η' := voterUpdate η x y
    have hrate : 0 < voterRate G η η' :=
      voterRate_voterUpdate_pos η ((G.rwRate_pos_iff hpos x y).mpr hxy)
    have hfilt : Finset.univ.filter (fun z ↦ η' z ≠ b) =
        (Finset.univ.filter (fun z ↦ η z ≠ b)).erase x := by
      ext z; by_cases hzx : z = x <;> [subst hzx; skip] <;> simp [η', *]
    have hk' : (Finset.univ.filter (fun z ↦ η' z ≠ b)).card = m := by
      rw [hfilt, Finset.card_erase_of_mem (by simp [hxb]), hk, Nat.add_sub_cancel]
    exact Relation.ReflTransGen.head hrate (ih η' hk' ⟨x, by simp [η', hyb]⟩)

/-- Every non-monochromatic configuration can reach both `allZero` and `allOne` via positive
`voterRate` transitions on a strongly connected directed multigraph with positive out-degrees. -/
theorem reachable_allZero_and_allOne_of_not_isMonochromatic [Fintype V] [DecidableEq V]
    {G : DirectedMultigraph V} (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg)
    {η : V → Bool} (hη : ¬ IsMonochromatic η) :
    Relation.ReflTransGen (fun ξ₁ ξ₂ ↦ 0 < voterRate G ξ₁ ξ₂) η allZero ∧
      Relation.ReflTransGen (fun ξ₁ ξ₂ ↦ 0 < voterRate G ξ₁ ξ₂) η allOne :=
  let ⟨hf, ht⟩ := exists_false_and_true_of_not_isMonochromatic hη
  ⟨reachable_monochromatic_of_exists_eq hconn hpos false η hf,
   reachable_monochromatic_of_exists_eq hconn hpos true η ht⟩

private theorem measureReal_eq_zero_along_path {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {μ : Measure S} [IsFiniteMeasure μ] {q : S → S → ℝ}
    (hq : ProbabilityTheory.HasNonnegOffDiag q) (hinv : ProbabilityTheory.IsJumpInvariant μ q)
    {a b : S} (hp : Relation.ReflTransGen (fun u v ↦ 0 < q u v) a b) :
    μ.real {b} = 0 → μ.real {a} = 0 := by
  induction hp with
  | refl => exact id
  | @tail u v _ huv ih =>
    intro hv0
    have hu0 : μ.real {u} = 0 := by
      by_cases huv_eq : u = v
      · subst huv_eq; exact hv0
      · have hprod := ProbabilityTheory.measureReal_mul_eq_zero_of_isJumpInvariant hq hinv hv0
          (Ne.symm huv_eq)
        exact (mul_eq_zero.mp hprod).resolve_right huv.ne'
    exact ih hu0

/-- Under `IsJumpInvariant μ (voterRate G)` on a strongly connected multigraph with positive
out-degrees, every non-monochromatic configuration has zero singleton mass. -/
theorem measureReal_singleton_eq_zero_of_isJumpInvariant_voterRate [Fintype V] [DecidableEq V]
    {G : DirectedMultigraph V} (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg)
    {μ : Measure (V → Bool)} [IsFiniteMeasure μ]
    (hinv : ProbabilityTheory.IsJumpInvariant μ (voterRate G))
    {η : V → Bool} (hη : ¬ IsMonochromatic η) :
    μ.real {η} = 0 := by
  have : MeasurableSingletonClass (V → Bool) :=
    ⟨fun _ ↦ (ProbabilityTheory.measurableSpace_pi_bool_eq_top (ι := V)) ▸ trivial⟩
  have hbal0 := hinv.sum_erase_measureReal_mul_eq allZero
  have hsum0 : ∑ ξ ∈ Finset.univ.erase (allZero : V → Bool), voterRate G allZero ξ = 0 :=
    Finset.sum_eq_zero fun ξ hξ ↦ voterRate_allZero_of_ne G (Finset.ne_of_mem_erase hξ).symm
  rw [hsum0, mul_zero] at hbal0
  have hin0 : ∀ ξ ∈ Finset.univ.erase (allZero : V → Bool),
      μ.real {ξ} * voterRate G ξ allZero = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun ξ _ ↦
      mul_nonneg measureReal_nonneg (voterRate_nonneg G ξ allZero)).mp hbal0
  have hlast : ∀ {a b : V → Bool},
      Relation.ReflTransGen (fun ξ₁ ξ₂ ↦ 0 < voterRate G ξ₁ ξ₂) a b →
      b = allZero → a ≠ allZero → μ.real {a} = 0 := by
    intro a b hab
    induction hab with
    | refl => intro hb ha; exact absurd hb ha
    | @tail u v hau huv ih =>
      intro hv ha; subst hv
      by_cases hu : u = allZero
      · exact ih hu ha
      · have hu_mem : u ∈ Finset.univ.erase (allZero : V → Bool) :=
          Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩
        have hu0 : μ.real {u} = 0 := (mul_eq_zero.mp (hin0 u hu_mem)).resolve_right huv.ne'
        exact measureReal_eq_zero_along_path (hasNonnegOffDiag_voterRate G) hinv hau hu0
  exact hlast (reachable_allZero_and_allOne_of_not_isMonochromatic hconn hpos hη).1 rfl
    (fun h ↦ hη (Or.inl h))

/-- **Full Invariant-Measure Classification Theorem** (finite-measure form): on any finite strongly
connected directed multigraph `G` with positive out-degrees, a finite measure `μ` on `V → Bool` is
jump-invariant for the pull voter model if and only if every non-monochromatic configuration has
measure zero (`μ ({allZero, allOne}ᶜ) = 0`). -/
theorem isJumpInvariant_voterRate_iff_supported [Fintype V] [DecidableEq V]
    {G : DirectedMultigraph V} (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg)
    (μ : Measure (V → Bool)) [IsFiniteMeasure μ] :
    ProbabilityTheory.IsJumpInvariant μ (voterRate G) ↔
      μ ({allZero, allOne} : Set (V → Bool))ᶜ = 0 := by
  classical
  have : MeasurableSingletonClass (V → Bool) :=
    ⟨fun _ ↦ (ProbabilityTheory.measurableSpace_pi_bool_eq_top (ι := V)) ▸ trivial⟩
  constructor
  · intro hinv
    have hreal0 : (μ ({allZero, allOne} : Set (V → Bool))ᶜ).toReal = 0 := by
      rw [← Measure.real_def]
      let S : Finset (V → Bool) := Finset.univ.filter (fun η ↦ ¬ IsMonochromatic η)
      have hS : (S : Set (V → Bool)) = ({allZero, allOne} : Set (V → Bool))ᶜ := by
        ext η; simp [S, not_or]
      rw [← hS, ← MeasureTheory.sum_measureReal_singleton]
      exact Finset.sum_eq_zero fun η hη ↦
        measureReal_singleton_eq_zero_of_isJumpInvariant_voterRate hconn hpos hinv
          (Finset.mem_filter.mp hη).2
    exact ((ENNReal.toReal_eq_zero_iff _).mp hreal0).resolve_right (measure_ne_top μ _)
  · intro hsupp
    rw [ProbabilityTheory.isJumpInvariant_iff_sum]; intro g
    refine Finset.sum_eq_zero fun η _ ↦ ?_
    by_cases hmono : IsMonochromatic η
    · rcases hmono with rfl | rfl
      · rw [← congrFun (voterGenerator_def G g) allZero, voterGenerator_allZero, mul_zero]
      · rw [← congrFun (voterGenerator_def G g) allOne, voterGenerator_allOne, mul_zero]
    · have hsub : ({η} : Set (V → Bool)) ⊆ ({allZero, allOne} : Set (V → Bool))ᶜ := by
        intro ξ hξ; rw [Set.mem_singleton_iff.mp hξ]
        simp [IsMonochromatic] at hmono; simp [hmono]
      simp [Measure.real, measure_mono_null hsub hsupp]

/-- **Full Invariant-Measure Classification Theorem** (Dirac mixture form): on any nontrivial
finite strongly connected directed multigraph `G`, a measure `μ` on `V → Bool` with
`[IsFiniteMeasure μ]` satisfies `IsJumpInvariant μ (voterRate G)` if and only if
`μ = μ {allOne} • Measure.dirac allOne + μ {allZero} • Measure.dirac allZero`. -/
theorem eq_dirac_comb_of_isJumpInvariant [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : DirectedMultigraph V} (hconn : G.IsStronglyConnected)
    (μ : Measure (V → Bool)) [IsFiniteMeasure μ] :
    ProbabilityTheory.IsJumpInvariant μ (voterRate G) ↔
      μ = μ {allOne} • Measure.dirac allOne + μ {allZero} • Measure.dirac allZero := by
  have : DiscreteMeasurableSpace (V → Bool) :=
    ⟨fun _ ↦ (ProbabilityTheory.measurableSpace_pi_bool_eq_top (ι := V)) ▸ trivial⟩
  rw [isJumpInvariant_voterRate_iff_supported hconn hconn.hasPosOutDeg μ]
  constructor
  · intro hsupp
    ext A _
    have hdecomp : A = (A ∩ {allOne}) ∪ (A ∩ {allZero}) ∪ (A ∩ ({allZero, allOne})ᶜ) := by
      ext η; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff,
        Set.mem_compl_iff, Set.mem_insert_iff]; tauto
    have hdisj1 : Disjoint (A ∩ {allOne}) (A ∩ {allZero}) := by
      rw [Set.disjoint_left]
      intro η h1 h0; exact allZero_ne_allOne (h0.2.symm.trans h1.2)
    have hnull : μ (A ∩ ({allZero, allOne})ᶜ) = 0 :=
      measure_mono_null Set.inter_subset_right hsupp
    have hunion : μ A = μ (A ∩ {allOne}) + μ (A ∩ {allZero}) := by
      conv_lhs => rw [hdecomp]
      rw [measure_union (by
          rw [Set.disjoint_left]; intro η h12 hc
          rcases h12 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hc) MeasurableSet.of_discrete,
        hnull, add_zero, measure_union hdisj1 MeasurableSet.of_discrete]
    rw [hunion, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul, smul_eq_mul]
    congr 1
    · by_cases h1 : allOne ∈ A
      · rw [show A ∩ {allOne} = {allOne} by ext η; simp [h1]]; simp [h1]
      · rw [show A ∩ {allOne} = ∅ by ext η; simp [h1]]; simp [h1]
    · by_cases h0 : allZero ∈ A
      · rw [show A ∩ {allZero} = {allZero} by ext η; simp [h0]]; simp [h0]
      · rw [show A ∩ {allZero} = ∅ by ext η; simp [h0]]; simp [h0]
  · intro hEq; rw [hEq]; simp

end VoterModel

/-! ### 3. Consensus Survival, Exponential Tail Bounds, and Poisson Equation -/

section ConsensusTime

section NonConsensusInd
variable {V : Type*}

/-- Indicator observable $\mathbf{1}_{\eta \notin \{\bar{0}, \bar{1}\}}$ of non-consensus states. -/
def nonConsensusInd (η : V → Bool) : ℝ :=
  @ite ℝ (η = allZero ∨ η = allOne) (Classical.propDecidable _) 0 1

theorem nonConsensusInd_def (η : V → Bool) :
    nonConsensusInd η =
      @ite ℝ (η = allZero ∨ η = allOne) (Classical.propDecidable _) 0 1 := rfl

@[simp] theorem nonConsensusInd_allZero : nonConsensusInd (allZero : V → Bool) = 0 := by
  simp [nonConsensusInd]

@[simp] theorem nonConsensusInd_allOne : nonConsensusInd (allOne : V → Bool) = 0 := by
  simp [nonConsensusInd]

theorem nonConsensusInd_of_not_isMonochromatic {η : V → Bool} (hη : ¬ IsMonochromatic η) :
    nonConsensusInd η = 1 := by
  rw [isMonochromatic_iff] at hη; simp [nonConsensusInd, hη]

theorem nonConsensusInd_nonneg (η : V → Bool) : 0 ≤ nonConsensusInd η := by
  rw [nonConsensusInd]; split_ifs <;> norm_num

theorem nonConsensusInd_le_one (η : V → Bool) : nonConsensusInd η ≤ 1 := by
  rw [nonConsensusInd]; split_ifs <;> norm_num

/-- Global spin-flip leaves `nonConsensusInd` invariant. -/
@[simp]
theorem nonConsensusInd_flipConfig (η : V → Bool) :
    nonConsensusInd (ProbabilityTheory.flipConfig η) = nonConsensusInd η := by
  by_cases h : IsMonochromatic η
  · rcases h with rfl | rfl <;> simp
  · rw [nonConsensusInd_of_not_isMonochromatic h,
      nonConsensusInd_of_not_isMonochromatic (mt isMonochromatic_flipConfig.mp h)]

end NonConsensusInd

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Consensus survival probability $\mathbf{P}_\eta(\tau_{\mathrm{cons}} > t) =
(P_t^{\mathrm{vm}} \mathbf{1}_{\notin \{\bar{0}, \bar{1}\}})(\eta)$ from configuration `η`. -/
def consensusSurvivalFrom (G : DirectedMultigraph V) (η : V → Bool) (t : ℝ) : ℝ :=
  ProbabilityTheory.jumpSemigroup (voterRate G) t nonConsensusInd η

theorem consensusSurvivalFrom_def (G : DirectedMultigraph V) (η : V → Bool) (t : ℝ) :
    consensusSurvivalFrom G η t =
      ProbabilityTheory.jumpSemigroup (voterRate G) t nonConsensusInd η := rfl

@[simp] theorem consensusSurvivalFrom_zero (G : DirectedMultigraph V) (η : V → Bool) :
    consensusSurvivalFrom G η 0 = nonConsensusInd η := by simp [consensusSurvivalFrom]

@[simp] theorem consensusSurvivalFrom_allZero (G : DirectedMultigraph V) (t : ℝ) :
    consensusSurvivalFrom G allZero t = 0 := by simp [consensusSurvivalFrom]

@[simp] theorem consensusSurvivalFrom_allOne (G : DirectedMultigraph V) (t : ℝ) :
    consensusSurvivalFrom G allOne t = 0 := by simp [consensusSurvivalFrom]

theorem consensusSurvivalFrom_nonneg (G : DirectedMultigraph V) (η : V → Bool) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ consensusSurvivalFrom G η t :=
  ProbabilityTheory.jumpSemigroup_nonneg (hasNonnegOffDiag_voterRate G) ht nonConsensusInd_nonneg η

theorem consensusSurvivalFrom_le_one (G : DirectedMultigraph V) (η : V → Bool) {t : ℝ}
    (ht : 0 ≤ t) : consensusSurvivalFrom G η t ≤ 1 := by
  rw [consensusSurvivalFrom_def]
  simpa [ProbabilityTheory.jumpSemigroup_const] using
    ProbabilityTheory.jumpSemigroup_mono (hasNonnegOffDiag_voterRate G) ht nonConsensusInd_le_one η

/-- `nonConsensusInd` is superharmonic (`voterGenerator G nonConsensusInd ≤ 0`). -/
theorem voterGenerator_nonConsensusInd_nonpos (G : DirectedMultigraph V) (η : V → Bool) :
    voterGenerator G nonConsensusInd η ≤ 0 := by
  by_cases hmono : IsMonochromatic η
  · rcases hmono with rfl | rfl <;> simp
  · rw [voterGenerator_eq_sum]
    refine Finset.sum_nonpos fun x _ ↦ Finset.sum_nonpos fun y _ ↦
      mul_nonpos_of_nonneg_of_nonpos (G.rwRate_nonneg x y) ?_
    rw [nonConsensusInd_of_not_isMonochromatic hmono]
    linarith [nonConsensusInd_le_one (voterUpdate η x y)]

/-- Survival probability `t ↦ consensusSurvivalFrom G η t` is antitone on `[0, ∞)`. -/
theorem consensusSurvivalFrom_antitoneOn (G : DirectedMultigraph V) (η : V → Bool) :
    AntitoneOn (consensusSurvivalFrom G η) (Set.Ici 0) := by
  intro s hs t ht hst
  have hgen_le : ∀ ξ, ProbabilityTheory.jumpSemigroup (voterRate G) (t - s) nonConsensusInd ξ ≤
      nonConsensusInd ξ := fun ξ ↦ by
    have hd : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt
        (fun r ↦ ProbabilityTheory.jumpSemigroup (voterRate G) r nonConsensusInd ξ)
        (ProbabilityTheory.jumpSemigroup (voterRate G) u
          (ProbabilityTheory.jumpGenerator (voterRate G) nonConsensusInd) ξ) u :=
      fun u _ ↦ ProbabilityTheory.hasDerivAt_jumpSemigroup_backward (voterRate G) nonConsensusInd
        ξ u
    have hnp : ∀ u ∈ Set.Ici (0 : ℝ), ProbabilityTheory.jumpSemigroup (voterRate G) u
        (ProbabilityTheory.jumpGenerator (voterRate G) nonConsensusInd) ξ ≤ 0 := fun u hu ↦ by
      rw [← voterGenerator_def]
      simpa using ProbabilityTheory.jumpSemigroup_mono (hasNonnegOffDiag_voterRate G) hu
        (g := 0) (fun ζ ↦ voterGenerator_nonConsensusInd_nonpos G ζ) ξ
    have hanti := antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hd u (interior_subset hu)).deriv ▸ hnp u (interior_subset hu))
    simpa using hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (sub_nonneg.mpr hst))
      (sub_nonneg.mpr hst)
  calc consensusSurvivalFrom G η t
      = ProbabilityTheory.jumpSemigroup (voterRate G) (s + (t - s)) nonConsensusInd η := by
          rw [consensusSurvivalFrom_def, add_sub_cancel]
    _ = ProbabilityTheory.jumpSemigroup (voterRate G) s
          (ProbabilityTheory.jumpSemigroup (voterRate G) (t - s) nonConsensusInd) η := by
          rw [ProbabilityTheory.jumpSemigroup_apply_add]
    _ ≤ consensusSurvivalFrom G η s :=
        ProbabilityTheory.jumpSemigroup_mono (hasNonnegOffDiag_voterRate G) hs hgen_le η

theorem abs_jumpSemigroup_voterRate_le_norm_mul_consensusSurvivalFrom (G : DirectedMultigraph V)
    {f : (V → Bool) → ℝ} (hf0 : f allZero = 0) (hf1 : f allOne = 0) (η : V → Bool)
    {t : ℝ} (ht : 0 ≤ t) :
    |ProbabilityTheory.jumpSemigroup (voterRate G) t f η| ≤
      ‖f‖ * consensusSurvivalFrom G η t := by
  have hpt : ∀ ξ : V → Bool, |f ξ| ≤ ‖f‖ * nonConsensusInd ξ := fun ξ ↦ by
    by_cases hmono : IsMonochromatic ξ
    · rcases hmono with rfl | rfl <;> simp [hf0, hf1]
    · rw [nonConsensusInd_of_not_isMonochromatic hmono, mul_one]; exact norm_le_pi_norm f ξ
  have hupper := ProbabilityTheory.jumpSemigroup_mono (hasNonnegOffDiag_voterRate G) ht
    (fun ξ ↦ (abs_le.mp (hpt ξ)).2) η
  have hlower := ProbabilityTheory.jumpSemigroup_mono (hasNonnegOffDiag_voterRate G) ht
    (f := fun ξ ↦ -(‖f‖ * nonConsensusInd ξ)) (g := f) (fun ξ ↦ (abs_le.mp (hpt ξ)).1) η
  have hsmul : ProbabilityTheory.jumpSemigroup (voterRate G) t
      (fun ξ ↦ ‖f‖ * nonConsensusInd ξ) η = ‖f‖ * consensusSurvivalFrom G η t :=
    congrFun (ContinuousLinearMap.map_smul (ProbabilityTheory.jumpSemigroup (voterRate G) t)
      ‖f‖ nonConsensusInd) η
  have hneg : ProbabilityTheory.jumpSemigroup (voterRate G) t
      (fun ξ ↦ -(‖f‖ * nonConsensusInd ξ)) η = -(‖f‖ * consensusSurvivalFrom G η t) := by
    rw [show (fun ξ ↦ -(‖f‖ * nonConsensusInd ξ)) = -(fun ξ ↦ ‖f‖ * nonConsensusInd ξ) from rfl,
      map_neg, Pi.neg_apply, hsmul]
  rw [abs_le]; exact ⟨hneg ▸ hlower, hsmul ▸ hupper⟩

private theorem jumpSemigroup_pos_of_reflTransGen {S : Type*} [Fintype S] {q : S → S → ℝ}
    (hq : ProbabilityTheory.HasNonnegOffDiag q) {a b : S}
    (hp : Relation.ReflTransGen (fun u v ↦ 0 < q u v) a b) {t : ℝ} (ht : 0 < t)
    {g : S → ℝ} (hg_nn : ∀ z, 0 ≤ g z) (hgb : 0 < g b) :
    0 < ProbabilityTheory.jumpSemigroup q t g a := by
  have hstep_pos : ∀ {u v : S}, 0 < q u v → ∀ {f : S → ℝ}, (∀ z, 0 ≤ f z) → 0 < f v →
      0 < ProbabilityTheory.unifStepCLM q f u := by
    intro u v huv f hf hfv; classical
    have hs_bound : ∑ y ∈ Finset.univ.erase u, q u y < ProbabilityTheory.unifClockRate q := by
      have h1 := (Finset.sum_le_sum fun y (_ : y ∈ Finset.univ.erase u) ↦ le_abs_self (q u y))
        |>.trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)
      have h2 := Finset.single_le_sum (f := fun w : S ↦ ∑ y, |q w y|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u)
      rw [ProbabilityTheory.unifClockRate_def]; linarith
    set s := ∑ y ∈ Finset.univ.erase u, q u y
    have hcoef : 0 < 1 - (ProbabilityTheory.unifClockRate q)⁻¹ * s := by
      rw [sub_pos, inv_mul_eq_div, div_lt_one (ProbabilityTheory.unifClockRate_pos q)]
      exact hs_bound
    by_cases huv_eq : u = v
    · subst huv_eq
      have hmono := ProbabilityTheory.unifStepCLM_mono hq
        (f := fun z ↦ if z = u then f u else 0) (g := f)
        (fun z ↦ by split_ifs with h <;> [exact h ▸ le_rfl; exact hf z]) u
      rw [ProbabilityTheory.unifStepCLM_apply, ProbabilityTheory.jumpGenerator_eq_sum_erase]
        at hmono
      have hsum : ∑ y ∈ Finset.univ.erase u,
          q u y * ((if y = u then f u else 0) - f u) = -(s * f u) := by
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun y hy ↦ by simp [Finset.ne_of_mem_erase hy]
      simp only [↓reduceIte] at hmono; rw [hsum] at hmono
      exact (mul_pos hcoef hfv).trans_le (by linarith)
    · rw [ProbabilityTheory.unifStepCLM_apply, ProbabilityTheory.jumpGenerator_eq_sum_erase]
      have hsplit : f u + (ProbabilityTheory.unifClockRate q)⁻¹ *
          ∑ y ∈ Finset.univ.erase u, q u y * (f y - f u) =
          (1 - (ProbabilityTheory.unifClockRate q)⁻¹ * s) * f u +
            (ProbabilityTheory.unifClockRate q)⁻¹ *
              ∑ y ∈ Finset.univ.erase u, q u y * f y := by
        simp only [s, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
      have hterm : 0 < (ProbabilityTheory.unifClockRate q)⁻¹ *
          ∑ y ∈ Finset.univ.erase u, q u y * f y :=
        mul_pos (inv_pos.mpr (ProbabilityTheory.unifClockRate_pos q))
          (Finset.sum_pos' (fun y hy ↦ mul_nonneg (hq (Finset.ne_of_mem_erase hy).symm) (hf y))
            ⟨v, Finset.mem_erase.mpr ⟨Ne.symm huv_eq, Finset.mem_univ v⟩, mul_pos huv hfv⟩)
      rw [hsplit]; linarith [mul_nonneg hcoef.le (hf u)]
  have hex_pow : ∃ n : ℕ, 0 < (ProbabilityTheory.unifStepCLM q ^ n) g a := by
    induction hp generalizing g with
    | refl => exact ⟨0, hgb⟩
    | @tail u v _ huv ih =>
      obtain ⟨n, hn⟩ := ih (g := ProbabilityTheory.unifStepCLM q g)
        (ProbabilityTheory.unifStepCLM_nonneg hq hg_nn) (hstep_pos huv hg_nn hgb)
      exact ⟨n + 1, by rwa [pow_succ, mul_apply_eq_comp]⟩
  obtain ⟨n, hn⟩ := hex_pow
  have hhas := ProbabilityTheory.hasSum_jumpSemigroup_unif q t g a
  have hnn : ∀ m : ℕ, 0 ≤ Real.exp (-ProbabilityTheory.unifClockRate q * t) *
      ((ProbabilityTheory.unifClockRate q * t) ^ m / (m.factorial : ℝ)) *
      ((ProbabilityTheory.unifStepCLM q ^ m) g a) := fun m ↦
    mul_nonneg (mul_nonneg (Real.exp_nonneg _)
      (div_nonneg (pow_nonneg (mul_nonneg (ProbabilityTheory.unifClockRate_pos q).le ht.le) m)
        (Nat.cast_nonneg _)))
      (ProbabilityTheory.unifStepCLM_pow_nonneg hq m hg_nn a)
  have hpos_n : 0 < Real.exp (-ProbabilityTheory.unifClockRate q * t) *
      ((ProbabilityTheory.unifClockRate q * t) ^ n / (n.factorial : ℝ)) *
      ((ProbabilityTheory.unifStepCLM q ^ n) g a) :=
    mul_pos (mul_pos (Real.exp_pos _)
      (div_pos (pow_pos (mul_pos (ProbabilityTheory.unifClockRate_pos q) ht) n)
        (Nat.cast_pos.mpr (Nat.factorial_pos n)))) hn
  exact hpos_n.trans_le (by simpa using sum_le_hasSum ({n} : Finset ℕ) (fun m _ ↦ hnn m) hhas)

/-- Uniform exponential decay of `consensusSurvivalFrom` on any finite strongly connected
directed multigraph with positive out-degrees. -/
theorem exists_consensusSurvivalFrom_le_exp {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) :
    ∃ C > 0, ∃ c > 0, ∀ t : ℝ, 0 ≤ t → ∀ η : V → Bool,
      consensusSurvivalFrom G η t ≤ C * Real.exp (-c * t) := by
  have hlt1 : ∀ η : V → Bool, consensusSurvivalFrom G η 1 < 1 := fun η ↦ by
    by_cases hmono : IsMonochromatic η
    · rcases hmono with rfl | rfl <;> simp
    · let hit : (V → Bool) → ℝ := fun ξ ↦ if ξ = allZero ∨ ξ = allOne then 1 else 0
      have hpart : nonConsensusInd + hit = fun _ ↦ (1 : ℝ) := by
        ext ξ; dsimp only [Pi.add_apply, nonConsensusInd, hit]; split_ifs <;> norm_num
      have hsum : consensusSurvivalFrom G η 1 +
          ProbabilityTheory.jumpSemigroup (voterRate G) 1 hit η = 1 := by
        have h1 := congrFun (map_add (ProbabilityTheory.jumpSemigroup (voterRate G) 1)
          nonConsensusInd hit) η
        rw [hpart, ProbabilityTheory.jumpSemigroup_const] at h1; exact h1.symm
      have hhit_pos : 0 < ProbabilityTheory.jumpSemigroup (voterRate G) 1 hit η :=
        jumpSemigroup_pos_of_reflTransGen (hasNonnegOffDiag_voterRate G)
          (reachable_allZero_and_allOne_of_not_isMonochromatic hconn hpos hmono).1 one_pos
          (fun ξ ↦ by dsimp only [hit]; split_ifs <;> norm_num) (by simp [hit])
      linarith
  let α_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun η ↦ consensusSurvivalFrom G η 1)
  have hα_lt : α_max < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun η _ ↦ hlt1 η
  let α : ℝ := max α_max (1 / 2)
  have hα_pos : 0 < α := by positivity
  have hα1 : α < 1 := max_lt hα_lt (by norm_num)
  have hstep1 : ∀ η : V → Bool, consensusSurvivalFrom G η 1 ≤ α := fun η ↦
    (Finset.le_sup' (f := fun ξ ↦ consensusSurvivalFrom G ξ 1) (Finset.mem_univ η)).trans
      (le_max_left _ _)
  have hpow : ∀ (n : ℕ) (η : V → Bool), consensusSurvivalFrom G η n ≤ α ^ n := by
    intro n; induction n with
    | zero => intro η; simp [nonConsensusInd_le_one η]
    | succ m ih =>
      intro η
      rw [consensusSurvivalFrom_def, show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring,
        ProbabilityTheory.jumpSemigroup_apply_add]
      calc ProbabilityTheory.jumpSemigroup (voterRate G) (m : ℝ)
            (ProbabilityTheory.jumpSemigroup (voterRate G) 1 nonConsensusInd) η
          ≤ ProbabilityTheory.jumpSemigroup (voterRate G) (m : ℝ)
              (fun ξ ↦ α * nonConsensusInd ξ) η := by
            refine ProbabilityTheory.jumpSemigroup_mono (hasNonnegOffDiag_voterRate G)
              (Nat.cast_nonneg m) (fun ξ ↦ ?_) η
            by_cases hm : IsMonochromatic ξ
            · rcases hm with rfl | rfl <;> simp
            · rw [nonConsensusInd_of_not_isMonochromatic hm, mul_one]; exact hstep1 ξ
        _ = α * consensusSurvivalFrom G η m :=
            congrFun (ContinuousLinearMap.map_smul
              (ProbabilityTheory.jumpSemigroup (voterRate G) (m : ℝ)) α nonConsensusInd) η
        _ ≤ α * α ^ m := mul_le_mul_of_nonneg_left (ih η) hα_pos.le
        _ = α ^ (m + 1) := (pow_succ' α m).symm
  let c : ℝ := -Real.log α
  have hc_pos : 0 < c := neg_pos.mpr (Real.log_neg hα_pos hα1)
  refine ⟨α⁻¹, inv_pos.mpr hα_pos, c, hc_pos, fun t ht η ↦ ?_⟩
  let n : ℕ := ⌊t⌋₊
  have htn1 : t ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one t).le
  calc consensusSurvivalFrom G η t
      ≤ consensusSurvivalFrom G η n :=
        consensusSurvivalFrom_antitoneOn G η (Nat.cast_nonneg n) ht (Nat.floor_le ht)
    _ ≤ α ^ n := hpow n η
    _ = α⁻¹ * Real.exp (-c * ((n : ℝ) + 1)) := by
        have hexp : Real.exp (-c) = α := by simp [c, Real.exp_log hα_pos]
        rw [show -c * ((n : ℝ) + 1) = -c * (n : ℝ) + (-c) by ring, Real.exp_add,
          mul_comm (-c) (n : ℝ), Real.exp_nat_mul, hexp]
        field_simp [hα_pos.ne']
    _ ≤ α⁻¹ * Real.exp (-c * t) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (inv_nonneg.mpr hα_pos.le)

/-- Consensus survival probability $\mathbf{P}_u(\tau^u_{\mathrm{cons}} > t)$ from an initial
$\mathrm{Bern}(u)^{\otimes V}$ product distribution. -/
def consensusSurvival (G : DirectedMultigraph V) (u : unitInterval) (t : ℝ) : ℝ :=
  ∫ η, consensusSurvivalFrom G η t ∂(ProbabilityTheory.bernoulliHomMeasure V u)

theorem consensusSurvival_def (G : DirectedMultigraph V) (u : unitInterval) (t : ℝ) :
    consensusSurvival G u t =
      ∫ η, consensusSurvivalFrom G η t ∂(ProbabilityTheory.bernoulliHomMeasure V u) := rfl

/-- Expected consensus time $\mathbf{E}_\eta[\tau_{\mathrm{cons}}] =
\int_0^\infty \mathbf{P}_\eta(\tau_{\mathrm{cons}} > t)\,\mathrm{d}t$ from configuration `η`. -/
def expectedConsensusTimeFrom (G : DirectedMultigraph V) (η : V → Bool) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), consensusSurvivalFrom G η t

theorem expectedConsensusTimeFrom_def (G : DirectedMultigraph V) (η : V → Bool) :
    expectedConsensusTimeFrom G η = ∫ t in Set.Ioi (0 : ℝ), consensusSurvivalFrom G η t := rfl

/-- Expected consensus time $\mathbf{E}_u[\tau^u_{\mathrm{cons}}] =
\int_0^\infty \mathbf{P}_u(\tau^u_{\mathrm{cons}} > t)\,\mathrm{d}t$ under initial law
$\mathrm{Bern}(u)^{\otimes V}$. -/
def expectedConsensusTime (G : DirectedMultigraph V) (u : unitInterval) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), consensusSurvival G u t

theorem expectedConsensusTime_def (G : DirectedMultigraph V) (u : unitInterval) :
    expectedConsensusTime G u = ∫ t in Set.Ioi (0 : ℝ), consensusSurvival G u t := rfl

theorem consensusSurvival_nonneg (G : DirectedMultigraph V) (u : unitInterval) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ consensusSurvival G u t :=
  integral_nonneg fun η ↦ consensusSurvivalFrom_nonneg G η ht

theorem consensusSurvival_le_one (G : DirectedMultigraph V) (u : unitInterval) {t : ℝ}
    (ht : 0 ≤ t) : consensusSurvival G u t ≤ 1 := by
  have : MeasurableSingletonClass (V → Bool) :=
    ⟨fun _ ↦ (ProbabilityTheory.measurableSpace_pi_bool_eq_top (ι := V)) ▸ trivial⟩
  calc ∫ η, consensusSurvivalFrom G η t ∂(ProbabilityTheory.bernoulliHomMeasure V u)
      ≤ ∫ _, (1 : ℝ) ∂(ProbabilityTheory.bernoulliHomMeasure V u) :=
        integral_mono_of_nonneg (ae_of_all _ fun η ↦ consensusSurvivalFrom_nonneg G η ht)
          (integrable_const 1) (ae_of_all _ fun η ↦ consensusSurvivalFrom_le_one G η ht)
    _ = 1 := by simp

theorem continuous_consensusSurvival (G : DirectedMultigraph V) (u : unitInterval) :
    Continuous (consensusSurvival G u) := by
  have hsum : consensusSurvival G u = fun t ↦
      ∑ η : V → Bool,
        (∏ i, if η i then (u : ℝ) else 1 - (u : ℝ)) * consensusSurvivalFrom G η t := by
    ext t; rw [consensusSurvival_def, ProbabilityTheory.bernoulliHomMeasure_def,
      ProbabilityTheory.integral_bernoulliProdMeasure_fintype, tsum_fintype]
  rw [hsum]
  exact continuous_finsetSum Finset.univ fun η _ ↦ continuous_const.mul
    (ProbabilityTheory.continuous_jumpSemigroup_eval (voterRate G) nonConsensusInd η)

private theorem tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t : ℝ ↦ t * c) atTop atTop :=
    Filter.Tendsto.atTop_mul_const hc tendsto_id
  have hneg : Tendsto (fun t : ℝ ↦ -(t * c)) atTop atBot := tendsto_neg_atTop_atBot.comp hlin
  exact (Real.tendsto_exp_atBot.comp hneg).congr fun t ↦ by dsimp; ring_nf

private theorem integrableOn_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Set.Ioi 0) := by
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s ↦ -c⁻¹ * Real.exp (-c * s)) (Real.exp (-c * t)) t := fun t _ ↦ by
    have hd := ((hasDerivAt_id t).const_mul (-c)).exp.const_mul (-c⁻¹)
    refine hd.congr_deriv ?_; dsimp only [id]; field_simp [hc.ne']
  have htend : Tendsto (fun s ↦ -c⁻¹ * Real.exp (-c * s)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_atTop hc).const_mul (-c⁻¹)
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t _ ↦ Real.exp_nonneg _) htend

/-- Integrability of `consensusSurvivalFrom G η` on `(0, ∞)` on any finite strongly connected
multigraph with positive out-degrees. -/
theorem integrableOn_consensusSurvivalFrom {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) (η : V → Bool) :
    IntegrableOn (consensusSurvivalFrom G η) (Set.Ioi 0) := by
  obtain ⟨C, _, c, hc, hbound⟩ := exists_consensusSurvivalFrom_le_exp hconn hpos
  have hexp_int := (integrableOn_exp_neg_mul_Ioi hc).const_mul C
  have hcont : Continuous (consensusSurvivalFrom G η) :=
    ProbabilityTheory.continuous_jumpSemigroup_eval (voterRate G) nonConsensusInd η
  refine hexp_int.mono' hcont.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (consensusSurvivalFrom_nonneg G η (le_of_lt ht))]
  exact hbound t (le_of_lt ht) η

/-- Integrability of `consensusSurvival G u` on `(0, ∞)` on any finite strongly connected
multigraph with positive out-degrees. -/
theorem integrableOn_consensusSurvival {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) (u : unitInterval) :
    IntegrableOn (consensusSurvival G u) (Set.Ioi 0) := by
  obtain ⟨C, _, c, hc, hbound⟩ := exists_consensusSurvivalFrom_le_exp hconn hpos
  have hexp_int := (integrableOn_exp_neg_mul_Ioi hc).const_mul C
  refine hexp_int.mono' (continuous_consensusSurvival G u).aestronglyMeasurable.restrict ?_
  have : MeasurableSingletonClass (V → Bool) :=
    ⟨fun _ ↦ (ProbabilityTheory.measurableSpace_pi_bool_eq_top (ι := V)) ▸ trivial⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (consensusSurvival_nonneg G u (le_of_lt ht))]
  calc ∫ η, consensusSurvivalFrom G η t ∂(ProbabilityTheory.bernoulliHomMeasure V u)
      ≤ ∫ _, C * Real.exp (-c * t) ∂(ProbabilityTheory.bernoulliHomMeasure V u) :=
        integral_mono_of_nonneg (ae_of_all _ fun η ↦ consensusSurvivalFrom_nonneg G η (le_of_lt ht))
          (integrable_const _) (ae_of_all _ fun η ↦ hbound t (le_of_lt ht) η)
    _ = C * Real.exp (-c * t) := by simp

theorem expectedConsensusTime_nonneg (G : DirectedMultigraph V) (u : unitInterval) :
    0 ≤ expectedConsensusTime G u := by
  rw [expectedConsensusTime_def]
  exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦ consensusSurvival_nonneg G u (le_of_lt ht)

/-- Pointwise spin-flip symmetry of `consensusSurvivalFrom`. -/
@[simp]
theorem consensusSurvivalFrom_flipConfig (G : DirectedMultigraph V) (η : V → Bool) (t : ℝ) :
    consensusSurvivalFrom G (ProbabilityTheory.flipConfig η) t = consensusSurvivalFrom G η t := by
  rw [consensusSurvivalFrom_def, ← jumpSemigroup_voterRate_comp_flipConfig]
  simp_rw [nonConsensusInd_flipConfig]; rfl

/-- Initial-density complement symmetry $\mathbf{P}_{1-u}(\tau^{1-u}_{\mathrm{cons}} > t) =
\mathbf{P}_u(\tau^u_{\mathrm{cons}} > t)$ under `unitInterval.symm`. -/
@[simp]
theorem consensusSurvival_symm (G : DirectedMultigraph V) (u : unitInterval) (t : ℝ) :
    consensusSurvival G (unitInterval.symm u) t = consensusSurvival G u t := by
  rw [consensusSurvival_def, ← ProbabilityTheory.map_flipConfig_bernoulliHomMeasure,
    integral_map ProbabilityTheory.measurable_flipConfig.aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
  simp_rw [consensusSurvivalFrom_flipConfig]; rfl

/-- Initial-density complement symmetry $\mathbf{E}_{1-u}[\tau^{1-u}_{\mathrm{cons}}] =
\mathbf{E}_u[\tau^u_{\mathrm{cons}}]$ under `unitInterval.symm`. -/
@[simp]
theorem expectedConsensusTime_symm (G : DirectedMultigraph V) (u : unitInterval) :
    expectedConsensusTime G (unitInterval.symm u) = expectedConsensusTime G u := by
  simp_rw [expectedConsensusTime_def, consensusSurvival_symm]

/-- **Poisson-equation characterization of pointwise expected consensus time**: if `h` vanishes on
`allZero` and `allOne` and satisfies `-voterGenerator G h η = 1` on all non-monochromatic states
`η`, then `expectedConsensusTimeFrom G η = h η`. -/
theorem expectedConsensusTimeFrom_eq_of_poisson {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg)
    {h : (V → Bool) → ℝ} (h0 : h allZero = 0) (h1 : h allOne = 0)
    (hpoiss : ∀ η : V → Bool, ¬ IsMonochromatic η → -voterGenerator G h η = 1)
    (η : V → Bool) :
    expectedConsensusTimeFrom G η = h η := by
  have hgen_eq : ProbabilityTheory.jumpGenerator (voterRate G) h = -nonConsensusInd := by
    ext ξ; rw [← congrFun (voterGenerator_def G h) ξ, Pi.neg_apply]
    by_cases hm : IsMonochromatic ξ
    · rcases hm with rfl | rfl <;> simp
    · rw [nonConsensusInd_of_not_isMonochromatic hm]; linarith [hpoiss ξ hm]
  let g : ℝ → ℝ := fun t ↦ ProbabilityTheory.jumpSemigroup (voterRate G) t h η
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (-consensusSurvivalFrom G η t) t := fun t _ ↦ by
    have hd := ProbabilityTheory.hasDerivAt_jumpSemigroup_backward (voterRate G) h η t
    rwa [hgen_eq, map_neg, Pi.neg_apply, ← consensusSurvivalFrom_def] at hd
  obtain ⟨C, _, c, hc, hbound⟩ := exists_consensusSurvivalFrom_le_exp hconn hpos
  have htend : Tendsto g atTop (𝓝 0) := by
    have hzero : Tendsto (fun t : ℝ ↦ ‖h‖ * (C * Real.exp (-c * t))) atTop (𝓝 0) := by
      simpa using ((tendsto_exp_neg_mul_atTop hc).const_mul C).const_mul ‖h‖
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs]
    exact (abs_jumpSemigroup_voterRate_le_norm_mul_consensusSurvivalFrom G h0 h1 η ht).trans
      (mul_le_mul_of_nonneg_left (hbound t ht η) (norm_nonneg h))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_consensusSurvivalFrom hconn hpos η).neg htend
  have hg0 : g 0 = h η := by simp [g]
  rw [hg0, zero_sub] at hftc
  rw [expectedConsensusTimeFrom_def]
  linarith [integral_neg (μ := volume.restrict (Set.Ioi (0 : ℝ))) (consensusSurvivalFrom G η)]

/-- **Poisson-equation formula for Bernoulli-initialized expected consensus time**: if `h` solves
the consensus Poisson boundary value problem on a finite strongly connected network `G`, then
`expectedConsensusTime G u = ∫ η, h η ∂(bernoulliHomMeasure V u)`. -/
theorem expectedConsensusTime_eq_integral_of_poisson {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg)
    {h : (V → Bool) → ℝ} (h0 : h allZero = 0) (h1 : h allOne = 0)
    (hpoiss : ∀ η : V → Bool, ¬ IsMonochromatic η → -voterGenerator G h η = 1)
    (u : unitInterval) :
    expectedConsensusTime G u = ∫ η, h η ∂(ProbabilityTheory.bernoulliHomMeasure V u) := by
  let w : (V → Bool) → ℝ := fun η ↦ ∏ i, if η i then (u : ℝ) else 1 - (u : ℝ)
  have hsurv : ∀ t : ℝ, consensusSurvival G u t =
      ∑ η : V → Bool, w η * consensusSurvivalFrom G η t := fun t ↦ by
    rw [consensusSurvival_def, ProbabilityTheory.bernoulliHomMeasure_def,
      ProbabilityTheory.integral_bernoulliProdMeasure_fintype, tsum_fintype]
  rw [expectedConsensusTime_def, show (∫ t in Set.Ioi (0 : ℝ), consensusSurvival G u t) =
      ∫ t in Set.Ioi (0 : ℝ), ∑ η : V → Bool, w η * consensusSurvivalFrom G η t by
      simp_rw [hsurv],
    integral_finsetSum Finset.univ fun η _ ↦
      (integrableOn_consensusSurvivalFrom hconn hpos η).const_mul (w η)]
  simp_rw [integral_const_mul, ← expectedConsensusTimeFrom_def,
    expectedConsensusTimeFrom_eq_of_poisson hconn hpos h0 h1 hpoiss]
  rw [ProbabilityTheory.bernoulliHomMeasure_def,
    ProbabilityTheory.integral_bernoulliProdMeasure_fintype, tsum_fintype]

end ConsensusTime

/-! ### 4. Compiled-Source Discrepancy Witnesses -/

section DiscrepancyWitnesses

/-- Literal coordinate-overwrite update formula setting coordinate `x` to `η y` and setting every
other coordinate `z ≠ x` to `η x`. -/
def literalPaperVoterUpdate {V : Type*} [DecidableEq V] (η : V → Bool) (x y z : V) : Bool :=
  if z = x then η y else η x

/-- Bidirectional loopless 3-cycle on `Fin 3` in which every vertex has out-degree `2` and
in-degree `2`, loopless and strongly connected. -/
def biCycleFinThree : DirectedMultigraph (Fin 3) where
  adj x y := if x ≠ y then 1 else 0

/-- Concrete witness on `biCycleFinThree` (`|V| = 3`, strongly connected, loopless, constant
out-degree and in-degree `2 ≥ 2`) showing that `literalPaperVoterUpdate` overwrites uninvolved
vertices (`z = 2`) and fails to preserve stationary-weighted opinion mass even on a symmetric
regular graph. -/
theorem literalPaperVoterUpdate_discrepancy_fin_three :
    biCycleFinThree.IsStronglyConnected ∧
    biCycleFinThree.IsLoopless ∧
    biCycleFinThree.IsBiRegular 2 ∧
    ∃ (η : Fin 3 → Bool) (x y z : Fin 3),
      0 < biCycleFinThree.adj x y ∧ z ≠ x ∧ z ≠ y ∧
      literalPaperVoterUpdate η x y z ≠ η z ∧
      voterUpdate η x y z = η z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases hxy : x = y
    · subst hxy; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [biCycleFinThree, hxy])
  · intro x; simp [biCycleFinThree]
  · intro x; fin_cases x <;> decide
  · refine ⟨![false, false, true], 0, 1, 2, by decide, by decide, by decide, by decide, by decide⟩

/-- Parallel-edge loopless 2-vertex multigraph with `A(0, 1) = A(1, 0) = 2` (strongly connected,
loopless, constant out-degree and in-degree `2 ≥ 2`) witnessing that distinct out-neighbor
cardinality `(outNeighbors x).card = 1` strictly undercounts `outDeg x = 2`, so dividing
`A(x, y)` by `(outNeighbors x).card` yields row sum `2 ≠ 1`. -/
def doubleEdgeFinTwo : DirectedMultigraph (Fin 2) where
  adj x y := if x ≠ y then 2 else 0

@[simp, grind =] theorem doubleEdgeFinTwo_adj (x y : Fin 2) :
    doubleEdgeFinTwo.adj x y = if x ≠ y then 2 else 0 := rfl

theorem isLoopless_doubleEdgeFinTwo : doubleEdgeFinTwo.IsLoopless := fun x ↦ by simp

theorem isSymmetric_doubleEdgeFinTwo : doubleEdgeFinTwo.IsSymmetric := fun x y ↦ by
  fin_cases x <;> fin_cases y <;> rfl

theorem isBiRegular_doubleEdgeFinTwo : doubleEdgeFinTwo.IsBiRegular 2 := fun x ↦ by
  fin_cases x <;> decide

/-- Witness on `doubleEdgeFinTwo` that `(outNeighbors 0).card = 1 < 2 = outDeg 0` and normalizing
`adj 0 y` by `(outNeighbors 0).card` gives outgoing sum `2` rather than `1`. -/
theorem outNeighbors_card_lt_outDeg_fin_two :
    doubleEdgeFinTwo.IsStronglyConnected ∧
    doubleEdgeFinTwo.IsLoopless ∧
    doubleEdgeFinTwo.IsBiRegular 2 ∧
    (doubleEdgeFinTwo.outNeighbors 0).card = 1 ∧
    doubleEdgeFinTwo.outDeg 0 = 2 ∧
    (∑ y : Fin 2, (doubleEdgeFinTwo.adj 0 y : ℝ) /
      ((doubleEdgeFinTwo.outNeighbors 0).card : ℝ)) = 2 := by
  refine ⟨?_, isLoopless_doubleEdgeFinTwo, isBiRegular_doubleEdgeFinTwo, by decide, by decide, ?_⟩
  · intro x y
    by_cases hxy : x = y
    · subst hxy; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single
        (by fin_cases x <;> fin_cases y <;> simp_all)
  · have hcard : (doubleEdgeFinTwo.outNeighbors 0).card = 1 := by decide
    rw [hcard, Fin.sum_univ_two]
    norm_num

end DiscrepancyWitnesses

end Papers.arxiv_2506_12169

end
