module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Tian, Y. Zheng, Xiaoting Wang, Ching-Yi
   Lai, "Enhancing Fault-Tolerant Surface Code Decoding with Iterative Lattice Reweighting",
   arXiv:2509.06756 (v2), https://arxiv.org/abs/2509.06756. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06756.NoiseModel
public import Papers.arxiv_2509_06756.PauliStabilizer
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Decoding Lattices, MWPM, and Iterative Reweighting MWPM (IRMWPM)

Formalizes weighted decoding lattices on `SimpleGraph`, matching subgraphs via
`SimpleGraph.Subgraph.IsMatching`, minimum-weight matching selection (MWPM), symmetric
dual-lattice reweighting, the alternating IRMWPM iteration trajectory (Section II.A and
Algorithm 1), the joint reweighted matching potential $W_j$ and $W_{j+0.5}$ (Eqs. (2)–(5)),
and the code-capacity unit-weight specialization $W_j = \mathrm{wt}(\hat{E}^{(j)})$.

## Main declarations

- `Papers.arxiv_2509_06756.subgraphEdgeFinset`,
  `Papers.arxiv_2509_06756.DecodingLattice`,
  `Papers.arxiv_2509_06756.DecodingLattice.matchingWeight`,
  `Papers.arxiv_2509_06756.DecodingLattice.IsMinWeightMatching`.
- `Papers.arxiv_2509_06756.SymmetricReweightingSystem`,
  `Papers.arxiv_2509_06756.SymmetricReweightingSystem.reweightZ`,
  `Papers.arxiv_2509_06756.SymmetricReweightingSystem.reweightX`,
  `Papers.arxiv_2509_06756.SymmetricReweightingSystem.jointWeight`,
  `Papers.arxiv_2509_06756.SymmetricReweightingSystem.jointWeight_symm`.
- `Papers.arxiv_2509_06756.IRMWPMOrbit`,
  `Papers.arxiv_2509_06756.IRMWPMOrbit.weightFull`,
  `Papers.arxiv_2509_06756.IRMWPMOrbit.weightHalf`,
  `Papers.arxiv_2509_06756.irmwpmRunBounded`.
- `Papers.arxiv_2509_06756.CodeCapacityModel`,
  `Papers.arxiv_2509_06756.CodeCapacityModel.jointWeight_eq_pauliWeight`.

## Source correspondence

- `main_v1.4.tex` (`arXiv:2509.06756v2`, Eqs. (2)–(5), Fig. 4): decoding lattices, MWPM, symmetric
  reweighting, IRMWPM iteration, Algorithm 1 stopping rule, and 2D code-capacity model.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_06756

open SimpleGraph QuantumInformation

/-! ### 1. Weighted Decoding Lattices and Matchings on `SimpleGraph` -/

section WeightedLattice

/-- Canonical finite set of edges of a subgraph `M : Subgraph G` on a finite vertex type `V`. -/
noncomputable def subgraphEdgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M : Subgraph G) : Finset (Sym2 V) :=
  @Finset.filter (Sym2 V) (· ∈ M.edgeSet) (Classical.decPred _) Finset.univ

@[simp]
lemma mem_subgraphEdgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : Subgraph G} {e : Sym2 V} :
    e ∈ subgraphEdgeFinset M ↔ e ∈ M.edgeSet := by
  simp [subgraphEdgeFinset]

/-- A finite weighted decoding lattice on vertex type `V`, equipped with an underlying simple
graph `graph : SimpleGraph V` and non-negative edge weights `weight : Sym2 V → ℝ`. -/
structure DecodingLattice (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Underlying undirected decoding graph. -/
  graph : SimpleGraph V
  /-- Decidable adjacency on `graph`. -/
  decAdj : DecidableRel graph.Adj
  /-- Non-negative edge weight function (e.g. `1` in code capacity or `-Real.log P` in
  circuit-level noise). -/
  weight : Sym2 V → ℝ
  /-- Edge weights are non-negative. -/
  weight_nonneg : ∀ e : Sym2 V, 0 ≤ weight e

attribute [local instance] DecodingLattice.decAdj

namespace DecodingLattice

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total weight $\mathrm{wt}(\mathcal{L}, \mathcal{M}) = \sum_{e \in \mathcal{M}} w(e)$ of a
matching subgraph `M` on `L`. -/
noncomputable def matchingWeight (L : DecodingLattice V) (M : Subgraph L.graph) : ℝ :=
  ∑ e ∈ subgraphEdgeFinset M, L.weight e

lemma matchingWeight_nonneg (L : DecodingLattice V) (M : Subgraph L.graph) :
    0 ≤ L.matchingWeight M :=
  Finset.sum_nonneg fun e _ ↦ L.weight_nonneg e

/-- `M` is a minimum-weight matching on `L` within the admissible syndrome-matching family
`Adm`. -/
def IsMinWeightMatching (L : DecodingLattice V) (Adm : Set (Subgraph L.graph))
    (M : Subgraph L.graph) : Prop :=
  M ∈ Adm ∧ ∀ M' ∈ Adm, L.matchingWeight M ≤ L.matchingWeight M'

lemma IsMinWeightMatching.le_of_mem {L : DecodingLattice V} {Adm : Set (Subgraph L.graph)}
    {M M' : Subgraph L.graph} (hM : L.IsMinWeightMatching Adm M) (hM' : M' ∈ Adm) :
    L.matchingWeight M ≤ L.matchingWeight M' :=
  hM.2 M' hM'

end DecodingLattice

end WeightedLattice

/-! ### 2. Symmetric Dual-Lattice Reweighting System -/

section SymmetricReweighting

/-- A coupled primal-dual decoding system `(L_X0, L_Z0)` with admissible matching families
`admX`, `admZ` and a symmetric pairwise edge-correlation discount `coupling eX eZ ≥ 0`
(implementing both code-capacity `0/1` reweighting and circuit-level `-Real.log P(dual | primal)`
reweighting). -/
structure SymmetricReweightingSystem (VX VZ : Type*)
    [Fintype VX] [DecidableEq VX] [Fintype VZ] [DecidableEq VZ] where
  /-- Initial $X$-error decoding lattice $\mathcal{L}_X^{(0)}$. -/
  latticeX0 : DecodingLattice VX
  /-- Initial $Z$-error decoding lattice $\mathcal{L}_Z^{(0)}$. -/
  latticeZ0 : DecodingLattice VZ
  /-- Admissible $X$-matchings matching the observed $Z$-syndrome $S_Z$. -/
  admX : Set (Subgraph latticeX0.graph)
  /-- Admissible $Z$-matchings matching the observed $X$-syndrome $S_X$. -/
  admZ : Set (Subgraph latticeZ0.graph)
  /-- Every admissible $X$-subgraph is a valid matching (`Subgraph.IsMatching`). -/
  admX_isMatching : ∀ MX ∈ admX, MX.IsMatching
  /-- Every admissible $Z$-subgraph is a valid matching (`Subgraph.IsMatching`). -/
  admZ_isMatching : ∀ MZ ∈ admZ, MZ.IsMatching
  /-- Non-empty admissible matching sets. -/
  admX_nonempty : admX.Nonempty
  admZ_nonempty : admZ.Nonempty
  /-- Symmetric correlation discount $c(e_X, e_Z) \ge 0$ subtracted when dual edge is matched. -/
  coupling : Sym2 VX → Sym2 VZ → ℝ
  coupling_nonneg : ∀ eX eZ, 0 ≤ coupling eX eZ
  /-- Reweighted $X$-edge weights remain non-negative for every admissible $Z$-matching. -/
  reweightX_nonneg : ∀ MZ ∈ admZ, ∀ eX : Sym2 VX,
    0 ≤ latticeX0.weight eX - ∑ eZ ∈ subgraphEdgeFinset MZ, coupling eX eZ
  /-- Reweighted $Z$-edge weights remain non-negative for every admissible $X$-matching. -/
  reweightZ_nonneg : ∀ MX ∈ admX, ∀ eZ : Sym2 VZ,
    0 ≤ latticeZ0.weight eZ - ∑ eX ∈ subgraphEdgeFinset MX, coupling eX eZ

namespace SymmetricReweightingSystem

variable {VX VZ : Type*} [Fintype VX] [DecidableEq VX] [Fintype VZ] [DecidableEq VZ]

/-- Reweighted $Z$-lattice $\mathcal{L}_Z(\mathcal{M}_X)$ conditioned on an $X$-matching
`MX ∈ sys.admX`. -/
noncomputable def reweightZ (sys : SymmetricReweightingSystem VX VZ)
    (MX : Subgraph sys.latticeX0.graph) (hMX : MX ∈ sys.admX) : DecodingLattice VZ where
  graph := sys.latticeZ0.graph
  decAdj := sys.latticeZ0.decAdj
  weight := fun eZ ↦ sys.latticeZ0.weight eZ - ∑ eX ∈ subgraphEdgeFinset MX, sys.coupling eX eZ
  weight_nonneg := sys.reweightZ_nonneg MX hMX

/-- Reweighted $X$-lattice $\mathcal{L}_X(\mathcal{M}_Z)$ conditioned on a $Z$-matching
`MZ ∈ sys.admZ`. -/
noncomputable def reweightX (sys : SymmetricReweightingSystem VX VZ)
    (MZ : Subgraph sys.latticeZ0.graph) (hMZ : MZ ∈ sys.admZ) : DecodingLattice VX where
  graph := sys.latticeX0.graph
  decAdj := sys.latticeX0.decAdj
  weight := fun eX ↦ sys.latticeX0.weight eX - ∑ eZ ∈ subgraphEdgeFinset MZ, sys.coupling eX eZ
  weight_nonneg := sys.reweightX_nonneg MZ hMZ

/-- Joint reweighted matching weight $W(\mathcal{M}_X, \mathcal{M}_Z)$ (Eqs. (2)–(5)). -/
noncomputable def jointWeight (sys : SymmetricReweightingSystem VX VZ)
    (MX : Subgraph sys.latticeX0.graph) (hMX : MX ∈ sys.admX)
    (MZ : Subgraph sys.latticeZ0.graph) : ℝ :=
  sys.latticeX0.matchingWeight MX + (sys.reweightZ MX hMX).matchingWeight MZ

lemma jointWeight_def (sys : SymmetricReweightingSystem VX VZ)
    (MX : Subgraph sys.latticeX0.graph) (hMX : MX ∈ sys.admX)
    (MZ : Subgraph sys.latticeZ0.graph) :
    sys.jointWeight MX hMX MZ =
      sys.latticeX0.matchingWeight MX + (sys.reweightZ MX hMX).matchingWeight MZ := rfl

/-- Symmetry of the joint reweighted matching objective (Eqs. (2) = (3) and (4) = (5)):
the primal-first and dual-first reweighted matching weights are identical. -/
theorem jointWeight_symm (sys : SymmetricReweightingSystem VX VZ)
    (MX : Subgraph sys.latticeX0.graph) (hMX : MX ∈ sys.admX)
    (MZ : Subgraph sys.latticeZ0.graph) (hMZ : MZ ∈ sys.admZ) :
    sys.jointWeight MX hMX MZ =
      sys.latticeZ0.matchingWeight MZ + (sys.reweightX MZ hMZ).matchingWeight MX := by
  simp only [jointWeight, DecodingLattice.matchingWeight, reweightZ, reweightX]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm]
  ring

end SymmetricReweightingSystem

end SymmetricReweighting

/-! ### 3. IRMWPM Iterative Trajectory and Algorithm 1 -/

section IRMWPMIteration

variable {VX VZ : Type*} [Fintype VX] [DecidableEq VX] [Fintype VZ] [DecidableEq VZ]

/-- An IRMWPM execution trace `(MX j, MZ j)` on `sys` satisfying the alternating MWPM updates of
Section II.A and Fig. 1:
- `MX 0` is a minimum-weight matching on $\mathcal{L}_X^{(0)}$;
- `MZ 0` is a minimum-weight matching on $\mathcal{L}_Z^{(0)}$;
- `MZ (j + 1)` is a minimum-weight matching on $\mathcal{L}_Z^{(j+1)}$;
- `MX (j + 1)` is a minimum-weight matching on $\mathcal{L}_X^{(j+1)}$. -/
structure IRMWPMOrbit (sys : SymmetricReweightingSystem VX VZ) where
  /-- $X$-matching $\mathcal{M}_X^{(j)}$ after $j$ full iterations. -/
  matchX : ℕ → Subgraph sys.latticeX0.graph
  /-- $Z$-matching $\mathcal{M}_Z^{(j)}$ after $j$ full iterations. -/
  matchZ : ℕ → Subgraph sys.latticeZ0.graph
  /-- Every `matchX j` is admissible. -/
  matchX_mem : ∀ j : ℕ, matchX j ∈ sys.admX
  /-- Every `matchZ j` is admissible. -/
  matchZ_mem : ∀ j : ℕ, matchZ j ∈ sys.admZ
  /-- Initial $X$-matching minimizes $\mathcal{L}_X^{(0)}$. -/
  initX_min : sys.latticeX0.IsMinWeightMatching sys.admX (matchX 0)
  /-- Initial $Z$-matching minimizes $\mathcal{L}_Z^{(0)}$. -/
  initZ_min : sys.latticeZ0.IsMinWeightMatching sys.admZ (matchZ 0)
  /-- Half-step $Z$-update minimizes $\mathcal{L}_Z(\mathcal{M}_X^{(j)})$. -/
  stepZ_min : ∀ j : ℕ,
    (sys.reweightZ (matchX j) (matchX_mem j)).IsMinWeightMatching sys.admZ (matchZ (j + 1))
  /-- Full-step $X$-update minimizes $\mathcal{L}_X(\mathcal{M}_Z^{(j+1)})$. -/
  stepX_min : ∀ j : ℕ,
    (sys.reweightX (matchZ (j + 1)) (matchZ_mem (j + 1))).IsMinWeightMatching sys.admX
      (matchX (j + 1))

namespace IRMWPMOrbit

/-- Full-iteration weight $W_j$ associated with $(\mathcal{M}_X^{(j)}, \mathcal{M}_Z^{(j)})$. -/
noncomputable def weightFull {sys : SymmetricReweightingSystem VX VZ}
    (orb : IRMWPMOrbit sys) (j : ℕ) : ℝ :=
  sys.jointWeight (orb.matchX j) (orb.matchX_mem j) (orb.matchZ j)

lemma weightFull_def {sys : SymmetricReweightingSystem VX VZ}
    (orb : IRMWPMOrbit sys) (j : ℕ) :
    orb.weightFull j = sys.jointWeight (orb.matchX j) (orb.matchX_mem j) (orb.matchZ j) := rfl

/-- Half-iteration weight $W_{j+0.5}$ associated with
$(\mathcal{M}_X^{(j)}, \mathcal{M}_Z^{(j+1)})$. -/
noncomputable def weightHalf {sys : SymmetricReweightingSystem VX VZ}
    (orb : IRMWPMOrbit sys) (j : ℕ) : ℝ :=
  sys.jointWeight (orb.matchX j) (orb.matchX_mem j) (orb.matchZ (j + 1))

lemma weightHalf_def {sys : SymmetricReweightingSystem VX VZ}
    (orb : IRMWPMOrbit sys) (j : ℕ) :
    orb.weightHalf j =
      sys.jointWeight (orb.matchX j) (orb.matchX_mem j) (orb.matchZ (j + 1)) := rfl

end IRMWPMOrbit

/-- Repeat-detection stopping predicate from Algorithm 1: at round
`k`, either $\mathcal{M}_X^{(k+1)}$ appeared at some $j \le k$ or $\mathcal{M}_Z^{(k+1)}$
appeared at some $l \le k$. -/
def irmwpmRepeatStop {sys : SymmetricReweightingSystem VX VZ}
    (orb : IRMWPMOrbit sys) (k : ℕ) : Prop :=
  (∃ j ≤ k, orb.matchX (k + 1) = orb.matchX j) ∨
    (∃ l ≤ k, orb.matchZ (k + 1) = orb.matchZ l)

/-- Forward `while k < T` loop helper for Algorithm 1: scans indices
`k, k + 1, ..., T - 1` in order and returns `(MX (j + 1), MZ (j + 1))` at the first `j ≥ k` with
`j < T` satisfying `irmwpmRepeatStop`, or `(MX T, MZ T)` if no such index exists. -/
noncomputable def irmwpmRunAux {sys : SymmetricReweightingSystem VX VZ}
    (orb : IRMWPMOrbit sys) (T k : ℕ) :
    Subgraph sys.latticeX0.graph × Subgraph sys.latticeZ0.graph := by
  classical
  exact if hk : k < T then
    if irmwpmRepeatStop orb k then (orb.matchX (k + 1), orb.matchZ (k + 1))
    else irmwpmRunAux orb T (k + 1)
  else (orb.matchX T, orb.matchZ T)
termination_by T - k

/-- Bounded execution of Algorithm 1 (`T_max` iterations) returning the first iterate
`(MX (k + 1), MZ (k + 1))` with `k < T` satisfying `irmwpmRepeatStop`, or `(MX T, MZ T)` when
`T` is reached without stopping. -/
noncomputable def irmwpmRunBounded {sys : SymmetricReweightingSystem VX VZ}
    (orb : IRMWPMOrbit sys) (T : ℕ) :
    Subgraph sys.latticeX0.graph × Subgraph sys.latticeZ0.graph :=
  irmwpmRunAux orb T 0

lemma irmwpmRunBounded_zero {sys : SymmetricReweightingSystem VX VZ}
    (orb : IRMWPMOrbit sys) :
    irmwpmRunBounded orb 0 = (orb.matchX 0, orb.matchZ 0) := by
  rw [irmwpmRunBounded, irmwpmRunAux]
  simp

private lemma irmwpmRunAux_exists_index {sys : SymmetricReweightingSystem VX VZ}
    (orb : IRMWPMOrbit sys) (T : ℕ) :
    ∀ d k : ℕ, T - k = d → ∃ m ≤ T, irmwpmRunAux orb T k = (orb.matchX m, orb.matchZ m)
  | 0, k, hd => by
    have hnot : ¬k < T := by omega
    rw [irmwpmRunAux]
    simp only [hnot, ↓reduceDIte]
    exact ⟨T, le_rfl, rfl⟩
  | d + 1, k, hd => by
    classical
    have hk : k < T := by omega
    rw [irmwpmRunAux]
    simp only [hk, ↓reduceDIte]
    split_ifs with hstop
    · exact ⟨k + 1, hk, rfl⟩
    · exact irmwpmRunAux_exists_index orb T d (k + 1) (by omega)

lemma irmwpmRunBounded_exists_index {sys : SymmetricReweightingSystem VX VZ}
    (orb : IRMWPMOrbit sys) (T : ℕ) :
    ∃ m ≤ T, irmwpmRunBounded orb T = (orb.matchX m, orb.matchZ m) :=
  irmwpmRunAux_exists_index orb T T 0 (Nat.sub_zero T)

lemma irmwpmRunBounded_mem {sys : SymmetricReweightingSystem VX VZ}
    (orb : IRMWPMOrbit sys) (T : ℕ) :
    (irmwpmRunBounded orb T).1 ∈ sys.admX ∧ (irmwpmRunBounded orb T).2 ∈ sys.admZ := by
  obtain ⟨m, _, hm⟩ := irmwpmRunBounded_exists_index orb T
  rw [hm]
  exact ⟨orb.matchX_mem m, orb.matchZ_mem m⟩

private lemma irmwpmRunAux_stops_at_first {sys : SymmetricReweightingSystem VX VZ}
    (orb : IRMWPMOrbit sys) {T k : ℕ} (hkT : k < T)
    (hstop : irmwpmRepeatStop orb k) (hfirst : ∀ j < k, ¬irmwpmRepeatStop orb j) :
    ∀ d i : ℕ, k - i = d → i ≤ k →
      irmwpmRunAux orb T i = (orb.matchX (k + 1), orb.matchZ (k + 1))
  | 0, i, hd, hik => by
    classical
    obtain rfl : i = k := by omega
    rw [irmwpmRunAux]
    simp [hkT, hstop]
  | d + 1, i, hd, hik => by
    classical
    have hik_lt : i < k := by omega
    have hiT : i < T := Nat.lt_trans hik_lt hkT
    rw [irmwpmRunAux]
    simp only [hiT, hfirst i hik_lt, ↓reduceDIte, ↓reduceIte]
    exact irmwpmRunAux_stops_at_first orb hkT hstop hfirst d (i + 1) (by omega) hik_lt

lemma irmwpmRunBounded_stops_at_first {sys : SymmetricReweightingSystem VX VZ}
    (orb : IRMWPMOrbit sys) {T k : ℕ} (hkT : k < T)
    (hstop : irmwpmRepeatStop orb k) (hfirst : ∀ j < k, ¬irmwpmRepeatStop orb j) :
    irmwpmRunBounded orb T = (orb.matchX (k + 1), orb.matchZ (k + 1)) :=
  irmwpmRunAux_stops_at_first orb hkT hstop hfirst k 0 (Nat.sub_zero k) (Nat.zero_le k)

private lemma irmwpmRunAux_eq_of_no_stop {sys : SymmetricReweightingSystem VX VZ}
    (orb : IRMWPMOrbit sys) (T : ℕ) (hno : ∀ j < T, ¬irmwpmRepeatStop orb j) :
    ∀ d i : ℕ, T - i = d → i ≤ T →
      irmwpmRunAux orb T i = (orb.matchX T, orb.matchZ T)
  | 0, i, hd, hiT => by
    obtain rfl : i = T := by omega
    rw [irmwpmRunAux]
    simp
  | d + 1, i, hd, hiT => by
    classical
    have hi_lt : i < T := by omega
    rw [irmwpmRunAux]
    simp only [hi_lt, hno i hi_lt, ↓reduceDIte, ↓reduceIte]
    exact irmwpmRunAux_eq_of_no_stop orb T hno d (i + 1) (by omega) hi_lt

lemma irmwpmRunBounded_eq_of_no_stop {sys : SymmetricReweightingSystem VX VZ}
    (orb : IRMWPMOrbit sys) (T : ℕ) (hno : ∀ j < T, ¬irmwpmRepeatStop orb j) :
    irmwpmRunBounded orb T = (orb.matchX T, orb.matchZ T) :=
  irmwpmRunAux_eq_of_no_stop orb T hno T 0 (Nat.sub_zero T) (Nat.zero_le T)

end IRMWPMIteration

/-! ### 4. Code-Capacity Unit-Weight Model ($W_j = \mathrm{wt}(\hat{E}^{(j)})$) -/

section CodeCapacityModel

/-- Code-capacity decoding model on `n` data qubits: each edge `eX` in `GX` and `eZ` in `GZ`
maps either to a single data qubit `some q` (weight `1`) or to a boundary virtual edge `none`
(weight `0`), with dual-conditioned weight reweighted from `1` to `0` when both `MX` and `MZ`
select the same data qubit `q`. -/
structure CodeCapacityModel (n : ℕ) (VX VZ : Type*)
    [Fintype VX] [DecidableEq VX] [Fintype VZ] [DecidableEq VZ] where
  /-- $X$-decoding graph. -/
  graphX : SimpleGraph VX
  /-- Decidable adjacency on `graphX`. -/
  decAdjX : DecidableRel graphX.Adj
  /-- $Z$-decoding graph. -/
  graphZ : SimpleGraph VZ
  /-- Decidable adjacency on `graphZ`. -/
  decAdjZ : DecidableRel graphZ.Adj
  /-- Data qubit associated with each $X$-decoding edge (`none` for boundary/virtual edges). -/
  qubitOfX : Sym2 VX → Option (Fin n)
  /-- Data qubit associated with each $Z$-decoding edge (`none` for boundary/virtual edges). -/
  qubitOfZ : Sym2 VZ → Option (Fin n)
  /-- Admissible $X$-matchings. -/
  admX : Set (Subgraph graphX)
  /-- Admissible $Z$-matchings. -/
  admZ : Set (Subgraph graphZ)
  admX_isMatching : ∀ MX ∈ admX, MX.IsMatching
  admZ_isMatching : ∀ MZ ∈ admZ, MZ.IsMatching
  admX_nonempty : admX.Nonempty
  admZ_nonempty : admZ.Nonempty
  /-- In any admissible matching, distinct edges cover distinct data qubits. -/
  admX_qubit_inj : ∀ MX ∈ admX, ∀ e₁ ∈ MX.edgeSet, ∀ e₂ ∈ MX.edgeSet,
    ∀ q : Fin n, qubitOfX e₁ = some q → qubitOfX e₂ = some q → e₁ = e₂
  admZ_qubit_inj : ∀ MZ ∈ admZ, ∀ e₁ ∈ MZ.edgeSet, ∀ e₂ ∈ MZ.edgeSet,
    ∀ q : Fin n, qubitOfZ e₁ = some q → qubitOfZ e₂ = some q → e₁ = e₂

attribute [local instance] CodeCapacityModel.decAdjX CodeCapacityModel.decAdjZ

namespace CodeCapacityModel

variable {n : ℕ} {VX VZ : Type*} [Fintype VX] [DecidableEq VX] [Fintype VZ] [DecidableEq VZ]

/-- Data-qubit support set of an $X$-matching `MX`. -/
noncomputable def supportX (M : CodeCapacityModel n VX VZ) (MX : Subgraph M.graphX) :
    Finset (Fin n) :=
  (subgraphEdgeFinset MX).biUnion fun e ↦ (M.qubitOfX e).toFinset

lemma supportX_def (M : CodeCapacityModel n VX VZ) (MX : Subgraph M.graphX) :
    M.supportX MX = (subgraphEdgeFinset MX).biUnion fun e ↦ (M.qubitOfX e).toFinset := rfl

/-- Data-qubit support set of a $Z$-matching `MZ`. -/
noncomputable def supportZ (M : CodeCapacityModel n VX VZ) (MZ : Subgraph M.graphZ) :
    Finset (Fin n) :=
  (subgraphEdgeFinset MZ).biUnion fun e ↦ (M.qubitOfZ e).toFinset

lemma supportZ_def (M : CodeCapacityModel n VX VZ) (MZ : Subgraph M.graphZ) :
    M.supportZ MZ = (subgraphEdgeFinset MZ).biUnion fun e ↦ (M.qubitOfZ e).toFinset := rfl

/-- Joint $n$-qubit Pauli correction $\hat{E} = \hat{E}_X \hat{E}_Z$ induced by `(MX, MZ)`. -/
noncomputable def pauliCorrection (M : CodeCapacityModel n VX VZ)
    (MX : Subgraph M.graphX) (MZ : Subgraph M.graphZ) : pauliQubitGroup n :=
  mkPauli 0 (fun q ↦ decide (q ∈ M.supportX MX)) (fun q ↦ decide (q ∈ M.supportZ MZ))

lemma pauliCorrection_def (M : CodeCapacityModel n VX VZ)
    (MX : Subgraph M.graphX) (MZ : Subgraph M.graphZ) :
    M.pauliCorrection MX MZ =
      mkPauli 0 (fun q ↦ decide (q ∈ M.supportX MX)) (fun q ↦ decide (q ∈ M.supportZ MZ)) := rfl

lemma pauliWeight_pauliCorrection (M : CodeCapacityModel n VX VZ)
    (MX : Subgraph M.graphX) (MZ : Subgraph M.graphZ) :
    pauliWeight (M.pauliCorrection MX MZ) = (M.supportX MX ∪ M.supportZ MZ).card := by
  rw [pauliCorrection, pauliWeight_mkPauli]
  congr 1
  ext q
  simp

/-- Symmetric qubit-incidence coupling between $X$- and $Z$-decoding edges (`1` if both edges
map to the same data qubit, `0` otherwise). -/
noncomputable def qubitCoupling (M : CodeCapacityModel n VX VZ)
    (eX : Sym2 VX) (eZ : Sym2 VZ) : ℝ :=
  match M.qubitOfX eX, M.qubitOfZ eZ with
  | some q1, some q2 => if q1 = q2 then 1 else 0
  | _, _ => 0

lemma qubitCoupling_nonneg (M : CodeCapacityModel n VX VZ)
    (eX : Sym2 VX) (eZ : Sym2 VZ) : 0 ≤ M.qubitCoupling eX eZ := by
  dsimp only [qubitCoupling]
  cases M.qubitOfX eX <;> cases M.qubitOfZ eZ
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · simp only
    split_ifs <;> norm_num

/-- Induced `SymmetricReweightingSystem` with initial edge weight `1` on data-qubit edges (`0` on
boundary edges) and correlation discount `1` when `eX` and `eZ` act on the same data qubit
(so matched dual edges are reweighted from `1` to `0`, Section II.A.1). -/
noncomputable def toReweightingSystem (M : CodeCapacityModel n VX VZ) :
    SymmetricReweightingSystem VX VZ where
  latticeX0 :=
    { graph := M.graphX
      decAdj := M.decAdjX
      weight := fun eX ↦ if (M.qubitOfX eX).isSome then 1 else 0
      weight_nonneg := fun eX ↦ by split_ifs <;> norm_num }
  latticeZ0 :=
    { graph := M.graphZ
      decAdj := M.decAdjZ
      weight := fun eZ ↦ if (M.qubitOfZ eZ).isSome then 1 else 0
      weight_nonneg := fun eZ ↦ by split_ifs <;> norm_num }
  admX := M.admX
  admZ := M.admZ
  admX_isMatching := M.admX_isMatching
  admZ_isMatching := M.admZ_isMatching
  admX_nonempty := M.admX_nonempty
  admZ_nonempty := M.admZ_nonempty
  coupling := M.qubitCoupling
  coupling_nonneg := M.qubitCoupling_nonneg
  reweightX_nonneg := fun MZ hMZ eX ↦ by
    cases hqx : M.qubitOfX eX with
    | none => simp [hqx, qubitCoupling]
    | some q =>
      have hsub :
          ((subgraphEdgeFinset MZ).filter fun eZ ↦ M.qubitOfZ eZ = some q).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro e₁ he₁ e₂ he₂
        simp only [Finset.mem_filter, mem_subgraphEdgeFinset] at he₁ he₂
        exact M.admZ_qubit_inj MZ hMZ e₁ he₁.1 e₂ he₂.1 q he₁.2 he₂.2
      have hsum_eq :
          (∑ eZ ∈ subgraphEdgeFinset MZ, M.qubitCoupling eX eZ) =
            (((subgraphEdgeFinset MZ).filter fun eZ ↦ M.qubitOfZ eZ = some q).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun eZ _ ↦ ?_
        simp only [qubitCoupling, hqx]
        cases hqz : M.qubitOfZ eZ with
        | none => simp
        | some q2 =>
          by_cases hqq : q = q2
          · subst hqq; simp
          · simp [hqq, Ne.symm hqq]
      have hle1 : (∑ eZ ∈ subgraphEdgeFinset MZ, M.qubitCoupling eX eZ) ≤ 1 := by
        rw [hsum_eq]
        exact_mod_cast hsub
      simpa [hqx] using hle1
  reweightZ_nonneg := fun MX hMX eZ ↦ by
    cases hqz : M.qubitOfZ eZ with
    | none => simp [hqz, qubitCoupling]
    | some q =>
      have hsub :
          ((subgraphEdgeFinset MX).filter fun eX ↦ M.qubitOfX eX = some q).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro e₁ he₁ e₂ he₂
        simp only [Finset.mem_filter, mem_subgraphEdgeFinset] at he₁ he₂
        exact M.admX_qubit_inj MX hMX e₁ he₁.1 e₂ he₂.1 q he₁.2 he₂.2
      have hsum_eq :
          (∑ eX ∈ subgraphEdgeFinset MX, M.qubitCoupling eX eZ) =
            (((subgraphEdgeFinset MX).filter fun eX ↦ M.qubitOfX eX = some q).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun eX _ ↦ ?_
        simp only [qubitCoupling, hqz]
        cases hqx : M.qubitOfX eX with
        | none => simp
        | some q1 =>
          by_cases hqq : q1 = q
          · subst hqq; simp
          · simp [hqq]
      have hle1 : (∑ eX ∈ subgraphEdgeFinset MX, M.qubitCoupling eX eZ) ≤ 1 := by
        rw [hsum_eq]
        exact_mod_cast hsub
      simpa [hqz] using hle1

lemma card_supportX (M : CodeCapacityModel n VX VZ)
    {MX : Subgraph M.graphX} (hMX : MX ∈ M.admX) :
    ((M.supportX MX).card : ℝ) = M.toReweightingSystem.latticeX0.matchingWeight MX := by
  simp only [supportX, toReweightingSystem, DecodingLattice.matchingWeight]
  rw [Finset.card_biUnion]
  · rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    cases M.qubitOfX e <;> simp
  · intro e₁ he₁ e₂ he₂ hne
    simp only [Finset.mem_coe, mem_subgraphEdgeFinset] at he₁ he₂
    simp only [Function.onFun, Finset.disjoint_left, Option.mem_toFinset]
    intro q hq₁ hq₂
    exact hne (M.admX_qubit_inj MX hMX e₁ he₁ e₂ he₂ q hq₁ hq₂)

lemma card_supportZ (M : CodeCapacityModel n VX VZ)
    {MZ : Subgraph M.graphZ} (hMZ : MZ ∈ M.admZ) :
    ((M.supportZ MZ).card : ℝ) = M.toReweightingSystem.latticeZ0.matchingWeight MZ := by
  simp only [supportZ, toReweightingSystem, DecodingLattice.matchingWeight]
  rw [Finset.card_biUnion]
  · rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    cases M.qubitOfZ e <;> simp
  · intro e₁ he₁ e₂ he₂ hne
    simp only [Finset.mem_coe, mem_subgraphEdgeFinset] at he₁ he₂
    simp only [Function.onFun, Finset.disjoint_left, Option.mem_toFinset]
    intro q hq₁ hq₂
    exact hne (M.admZ_qubit_inj MZ hMZ e₁ he₁ e₂ he₂ q hq₁ hq₂)

/-- In the code-capacity model, the joint reweighted matching weight
$W(\mathcal{M}_X, \mathcal{M}_Z)$ equals the exact Pauli weight $\mathrm{wt}(\hat{E}_X \hat{E}_Z)$
of the joint correction. -/
theorem jointWeight_eq_pauliWeight (M : CodeCapacityModel n VX VZ)
    {MX : Subgraph M.graphX} (hMX : MX ∈ M.admX)
    {MZ : Subgraph M.graphZ} (hMZ : MZ ∈ M.admZ) :
    M.toReweightingSystem.jointWeight MX hMX MZ =
      (pauliWeight (M.pauliCorrection MX MZ) : ℝ) := by
  classical
  rw [pauliWeight_pauliCorrection]
  have hunion :
      ((M.supportX MX ∪ M.supportZ MZ).card : ℝ) =
        ((M.supportX MX).card : ℝ) + ((M.supportZ MZ).card : ℝ) -
          ((M.supportX MX ∩ M.supportZ MZ).card : ℝ) := by
    have h := Finset.card_union_add_card_inter (M.supportX MX) (M.supportZ MZ)
    have h' : ((M.supportX MX ∪ M.supportZ MZ).card : ℝ) +
        ((M.supportX MX ∩ M.supportZ MZ).card : ℝ) =
        ((M.supportX MX).card : ℝ) + ((M.supportZ MZ).card : ℝ) := by
      exact_mod_cast h
    linarith
  rw [hunion, M.card_supportX hMX, M.card_supportZ hMZ]
  simp only [SymmetricReweightingSystem.jointWeight, DecodingLattice.matchingWeight,
    SymmetricReweightingSystem.reweightZ]
  rw [Finset.sum_sub_distrib]
  suffices hinter :
      ((M.supportX MX ∩ M.supportZ MZ).card : ℝ) =
        ∑ eZ ∈ subgraphEdgeFinset MZ,
          ∑ eX ∈ subgraphEdgeFinset MX,
            M.toReweightingSystem.coupling eX eZ by
    rw [hinter, add_sub_assoc]
    rfl
  have hbij :
      (M.supportX MX ∩ M.supportZ MZ).card =
        ((subgraphEdgeFinset MZ ×ˢ subgraphEdgeFinset MX).filter fun p ↦
            ∃ q, M.qubitOfX p.2 = some q ∧ M.qubitOfZ p.1 = some q).card := by
    refine Finset.card_bij
      (fun q hq ↦
        let hqx : ∃ eX ∈ subgraphEdgeFinset MX, q ∈ (M.qubitOfX eX).toFinset := by
          simpa [supportX] using (Finset.mem_inter.mp hq).1
        let hqz : ∃ eZ ∈ subgraphEdgeFinset MZ, q ∈ (M.qubitOfZ eZ).toFinset := by
          simpa [supportZ] using (Finset.mem_inter.mp hq).2
        (Classical.choose hqz, Classical.choose hqx))
      ?_ ?_ ?_
    · intro q hq
      let hqx : ∃ eX ∈ subgraphEdgeFinset MX, q ∈ (M.qubitOfX eX).toFinset := by
        simpa [supportX] using (Finset.mem_inter.mp hq).1
      let hqz : ∃ eZ ∈ subgraphEdgeFinset MZ, q ∈ (M.qubitOfZ eZ).toFinset := by
        simpa [supportZ] using (Finset.mem_inter.mp hq).2
      have hxspec := Classical.choose_spec hqx
      have hzspec := Classical.choose_spec hqz
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hzspec.1, hxspec.1⟩, q, Option.mem_toFinset.mp hxspec.2,
        Option.mem_toFinset.mp hzspec.2⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      let hqx₁ : ∃ eX ∈ subgraphEdgeFinset MX, q₁ ∈ (M.qubitOfX eX).toFinset := by
        simpa [supportX] using (Finset.mem_inter.mp hq₁).1
      let hqx₂ : ∃ eX ∈ subgraphEdgeFinset MX, q₂ ∈ (M.qubitOfX eX).toFinset := by
        simpa [supportX] using (Finset.mem_inter.mp hq₂).1
      have h1 : M.qubitOfX (Classical.choose hqx₁) = some q₁ :=
        Option.mem_toFinset.mp (Classical.choose_spec hqx₁).2
      have h2 : M.qubitOfX (Classical.choose hqx₂) = some q₂ :=
        Option.mem_toFinset.mp (Classical.choose_spec hqx₂).2
      have hchoose : Classical.choose hqx₁ = Classical.choose hqx₂ := congrArg Prod.snd heq
      rw [hchoose] at h1
      exact Option.some.inj (h1.symm.trans h2)
    · intro ⟨eZ, eX⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, mem_subgraphEdgeFinset] at hp
      obtain ⟨⟨heZ, heX⟩, q, hqx, hqz⟩ := hp
      have hqmem : q ∈ M.supportX MX ∩ M.supportZ MZ := by
        simp only [supportX, supportZ, Finset.mem_inter, Finset.mem_biUnion,
          mem_subgraphEdgeFinset, Option.mem_toFinset]
        exact ⟨⟨eX, heX, hqx⟩, ⟨eZ, heZ, hqz⟩⟩
      refine ⟨q, hqmem, ?_⟩
      let hqx' : ∃ eX ∈ subgraphEdgeFinset MX, q ∈ (M.qubitOfX eX).toFinset := by
        simpa [supportX] using (Finset.mem_inter.mp hqmem).1
      let hqz' : ∃ eZ ∈ subgraphEdgeFinset MZ, q ∈ (M.qubitOfZ eZ).toFinset := by
        simpa [supportZ] using (Finset.mem_inter.mp hqmem).2
      have hxspec := Classical.choose_spec hqx'
      have hzspec := Classical.choose_spec hqz'
      refine Prod.ext ?_ ?_
      · exact M.admZ_qubit_inj MZ hMZ _ (mem_subgraphEdgeFinset.mp hzspec.1) eZ heZ q
          (Option.mem_toFinset.mp hzspec.2) hqz
      · exact M.admX_qubit_inj MX hMX _ (mem_subgraphEdgeFinset.mp hxspec.1) eX heX q
          (Option.mem_toFinset.mp hxspec.2) hqx
  rw [hbij, Finset.card_filter, Finset.sum_product, Nat.cast_sum]
  refine Finset.sum_congr rfl fun eZ _ ↦ ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun eX _ ↦ ?_
  simp only [toReweightingSystem, qubitCoupling]
  cases hqx : M.qubitOfX eX <;> cases hqz : M.qubitOfZ eZ
  · simp
  · simp
  · simp
  · rename_i q1 q2
    by_cases hqq : q1 = q2
    · subst hqq; simp
    · dsimp only
      rw [ite_eq_right hqq, ite_eq_right (by simpa using Ne.symm hqq), Nat.cast_zero]

end CodeCapacityModel

end CodeCapacityModel

end Papers.arxiv_2509_06756
