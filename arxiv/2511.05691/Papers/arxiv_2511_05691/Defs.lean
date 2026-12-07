module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Broderick, Ali Jadbabaie, Vanessa
   Lin, Manuel Quintero, Arnab Sarker, Sean R. Sinclair, "Network and Risk Analysis of Surety
   Bonds", arXiv:2511.05691 (v2), https://arxiv.org/abs/2511.05691. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.ContractorNetwork.Basic

/-!
# Contractor Surety Networks, Two-Step Contraction, and Directed Path Depth

This module formalizes the network primitives, node classifications, two-step operator-norm
contraction, and directed path depth of `arXiv:2511.05691v2` by instantiating the general
`Digraph.ContractorNetwork` and `Digraph.maxPathLength` foundations from
`PaperLib.Combinatorics.Digraph.ContractorNetwork.Basic` inside
`namespace Papers.«arxiv-2511.05691»`:

1. **Contractor networks (`ContractorNetwork`)**: directed graph `G = (V, E)` (`Digraph V`) where
   an arc `digraph.Adj j i` represents a bonded contract from principal `j` to obligee `i`,
   row-substochastic contract weight matrix `W`, idiosyncratic risk scores `r`, failure propagation
   exposures `α`, and financial loss-given-default vector `β`, together with the three-way role
   partition into pure principals, intermediaries, and pure obligees.
2. **Two-step contraction (`lem:second_norm_bounded`)**: $\ell_\infty$-induced operator norm bound
   `‖(A * W) ^ 2‖ < 1` and power decay `(A * W) ^ t → 0`.
3. **Directed path depth (`maxPathLength`)**: maximum simple directed path length on finite
   digraphs, walk bounds on directed acyclic graphs, and nilpotence / terminal-column support of
   `A * W` on directed acyclic contractor networks.

## Main declarations

- `Papers.«arxiv-2511.05691».ContractorNetwork`
- `Papers.«arxiv-2511.05691».ContractorNetwork.IsPurePrincipal`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.IsPureObligee`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.IsIntermediary`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.IsPrincipal`
- `Papers.«arxiv-2511.05691».ContractorNetwork.exposureMatrix`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.propMatrix`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.norm_propMatrix_sq_lt_one`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.tendsto_propMatrix_pow_zero`
- `Papers.«arxiv-2511.05691».length_lt_card_of_isPath`,
  `Papers.«arxiv-2511.05691».maxPathLength`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.maxPathLength`

## Source correspondence

- `parts/preliminary.tex` (`\label{sec:preliminary}`, lines 4–19,
  53–56): network primitives, node roles, and loss-given-default parameters.
- `parts/notation.tex` (`\label{app:notation}`, Table 1).
- `parts/mean_field_analysis.tex` (`\label{lem:second_norm_bounded}`,
  lines 64–67) and `parts/app_mean_field_proofs.tex` (lines 24–39, 114–119).
-/

public section

namespace Papers.arxiv_2511_05691

open Filter Finset Matrix
open scoped Topology NNReal

/-! ### 1. Contractor Surety Networks and Node Roles -/

/-- A surety contractor network `G = (V, E)` on a finite node set `V`, reusing the canonical
`Digraph.ContractorNetwork` structure. -/
abbrev ContractorNetwork := Digraph.ContractorNetwork

namespace ContractorNetwork

section Roles

variable {V : Type*} [Fintype V] (net : ContractorNetwork V)

/-- Node `i` is a *pure principal* if it has no incoming edges (`δ_in(i) = ∅`). -/
abbrev IsPurePrincipal (i : V) : Prop :=
  Digraph.ContractorNetwork.IsPurePrincipal net i

lemma isPurePrincipal_def (i : V) :
    net.IsPurePrincipal i = (net.digraph.inNeighborSet i = ∅) :=
  Digraph.ContractorNetwork.isPurePrincipal_def net i

lemma isPurePrincipal_iff {i : V} :
    net.IsPurePrincipal i ↔ net.digraph.inNeighborSet i = ∅ :=
  Digraph.ContractorNetwork.isPurePrincipal_iff net

/-- Node `i` is a *pure obligee* if it has no outgoing edges (`δ_out(i) = ∅`). -/
abbrev IsPureObligee (i : V) : Prop :=
  Digraph.ContractorNetwork.IsPureObligee net i

lemma isPureObligee_def (i : V) :
    net.IsPureObligee i = (net.digraph.outNeighborSet i = ∅) :=
  Digraph.ContractorNetwork.isPureObligee_def net i

lemma isPureObligee_iff {i : V} :
    net.IsPureObligee i ↔ net.digraph.outNeighborSet i = ∅ :=
  Digraph.ContractorNetwork.isPureObligee_iff net

/-- Node `i` is an *intermediary* if it has both incoming and outgoing edges. -/
abbrev IsIntermediary (i : V) : Prop :=
  Digraph.ContractorNetwork.IsIntermediary net i

lemma isIntermediary_def (i : V) :
    net.IsIntermediary i =
      (net.digraph.inNeighborSet i ≠ ∅ ∧ net.digraph.outNeighborSet i ≠ ∅) :=
  Digraph.ContractorNetwork.isIntermediary_def net i

lemma isIntermediary_iff {i : V} :
    net.IsIntermediary i ↔
      net.digraph.inNeighborSet i ≠ ∅ ∧ net.digraph.outNeighborSet i ≠ ∅ :=
  Digraph.ContractorNetwork.isIntermediary_iff net

/-- Node `i` belongs to `N = V \ O` (pure principals and intermediaries) when it is not a pure
obligee (`δ_out(i) ≠ ∅`). -/
abbrev IsPrincipal (i : V) : Prop :=
  Digraph.ContractorNetwork.IsPrincipal net i

lemma isPrincipal_def (i : V) :
    net.IsPrincipal i = ¬ net.IsPureObligee i :=
  Digraph.ContractorNetwork.isPrincipal_def net i

lemma isPrincipal_iff {i : V} :
    net.IsPrincipal i ↔ net.digraph.outNeighborSet i ≠ ∅ :=
  Digraph.ContractorNetwork.isPrincipal_iff net

/-- Finite set of incoming neighbors `δ_in(i) = {j : V | (j, i) ∈ E}` of node `i`. -/
noncomputable abbrev inNeighborFinset (i : V) : Finset V :=
  Digraph.ContractorNetwork.inNeighborFinset net i

lemma mem_inNeighborFinset {i j : V} :
    j ∈ net.inNeighborFinset i ↔ net.digraph.Adj j i :=
  Digraph.ContractorNetwork.mem_inNeighborFinset net

/-- Finite set of outgoing neighbors `δ_out(i) = {k : V | (i, k) ∈ E}` of node `i`. -/
noncomputable abbrev outNeighborFinset (i : V) : Finset V :=
  Digraph.ContractorNetwork.outNeighborFinset net i

lemma mem_outNeighborFinset {i k : V} :
    k ∈ net.outNeighborFinset i ↔ net.digraph.Adj i k :=
  Digraph.ContractorNetwork.mem_outNeighborFinset net

lemma inNeighborFinset_eq_empty_iff {i : V} :
    net.inNeighborFinset i = ∅ ↔ net.IsPurePrincipal i :=
  Digraph.ContractorNetwork.inNeighborFinset_eq_empty_iff net

lemma outNeighborFinset_eq_empty_iff {i : V} :
    net.outNeighborFinset i = ∅ ↔ net.IsPureObligee i :=
  Digraph.ContractorNetwork.outNeighborFinset_eq_empty_iff net

/-- Weight `w_{ij}` vanishes whenever `j` is not an in-neighbor of `i`. -/
lemma weight_eq_zero_of_not_adj {i j : V} (h : ¬ net.digraph.Adj j i) :
    net.weight i j = 0 :=
  Digraph.ContractorNetwork.weight_eq_zero_of_not_adj net h

/-- Summing `w_{ij} * f j` over `δ_in(i)` agrees with summing over all `j : V`. -/
lemma sum_inNeighborFinset_weight_mul (i : V) (f : V → ℝ) :
    ∑ j ∈ net.inNeighborFinset i, net.weight i j * f j = ∑ j : V, net.weight i j * f j :=
  Digraph.ContractorNetwork.sum_inNeighborFinset_weight_mul net i f

/-- Every pure obligee has at least one incoming neighbor (`δ_in(i) ≠ ∅`). -/
lemma inNeighborSet_nonempty_of_isPureObligee {i : V} (hi : net.IsPureObligee i) :
    (net.digraph.inNeighborSet i).Nonempty :=
  Digraph.ContractorNetwork.inNeighborSet_nonempty_of_isPureObligee net hi

/-- Every pure obligee has a nonempty `inNeighborFinset`. -/
lemma inNeighborFinset_nonempty_of_isPureObligee {i : V} (hi : net.IsPureObligee i) :
    (net.inNeighborFinset i).Nonempty :=
  Digraph.ContractorNetwork.inNeighborFinset_nonempty_of_isPureObligee net hi

/-- Pure principals and pure obligees are disjoint: no node is isolated. -/
lemma not_isPureObligee_of_isPurePrincipal {i : V} (hi : net.IsPurePrincipal i) :
    ¬ net.IsPureObligee i :=
  Digraph.ContractorNetwork.not_isPureObligee_of_isPurePrincipal net hi

/-- Every pure principal has outgoing edges (`i ∈ N`). -/
lemma isPrincipal_of_isPurePrincipal {i : V} (hi : net.IsPurePrincipal i) :
    net.IsPrincipal i :=
  Digraph.ContractorNetwork.isPrincipal_of_isPurePrincipal net hi

/-- Every intermediary belongs to `N = V \ O`. -/
lemma isPrincipal_of_isIntermediary {i : V} (hi : net.IsIntermediary i) :
    net.IsPrincipal i :=
  Digraph.ContractorNetwork.isPrincipal_of_isIntermediary net hi

/-- A node belongs to `N` iff it is either a pure principal or an intermediary. -/
lemma isPrincipal_iff_purePrincipal_or_intermediary {i : V} :
    net.IsPrincipal i ↔ net.IsPurePrincipal i ∨ net.IsIntermediary i :=
  Digraph.ContractorNetwork.isPrincipal_iff_purePrincipal_or_intermediary net

/-- Exhaustive three-way role partition of any node `i : V`. -/
lemma role_trichotomy (i : V) :
    net.IsPurePrincipal i ∨ net.IsIntermediary i ∨ net.IsPureObligee i :=
  Digraph.ContractorNetwork.role_trichotomy net i

/-- Any in-neighbor `j` of a node `i` (equivalently `w_{ij} > 0`) is not a pure obligee. -/
lemma isPrincipal_of_adj {i j : V} (hadj : net.digraph.Adj j i) :
    net.IsPrincipal j :=
  Digraph.ContractorNetwork.isPrincipal_of_adj net hadj

lemma isPrincipal_of_weight_pos {i j : V} (hw : 0 < net.weight i j) :
    net.IsPrincipal j :=
  Digraph.ContractorNetwork.isPrincipal_of_weight_pos net hw

/-- Pure principals have zero incoming weights (`w_{ij} = 0` for all `j`). -/
lemma weight_eq_zero_of_isPurePrincipal {i : V} (hi : net.IsPurePrincipal i) (j : V) :
    net.weight i j = 0 :=
  Digraph.ContractorNetwork.weight_eq_zero_of_isPurePrincipal net hi j

/-- Every node has exposure `0 ≤ α_i`. -/
lemma exposure_nonneg (i : V) : 0 ≤ net.exposure i :=
  Digraph.ContractorNetwork.exposure_nonneg net i

/-- Every node has exposure `α_i ≤ 1`. -/
lemma exposure_le_one (i : V) : net.exposure i ≤ 1 :=
  Digraph.ContractorNetwork.exposure_le_one net i

/-- Every non-pure-obligee (`i ∈ N`) has exposure strictly less than `1`. -/
lemma exposure_lt_one_of_isPrincipal {i : V} (hi : net.IsPrincipal i) :
    net.exposure i < 1 :=
  Digraph.ContractorNetwork.exposure_lt_one_of_isPrincipal net hi

/-- Every node has idiosyncratic risk `0 ≤ r_i`. -/
lemma risk_nonneg (i : V) : 0 ≤ net.risk i :=
  Digraph.ContractorNetwork.risk_nonneg net i

/-- Every node has idiosyncratic risk `r_i < 1`. -/
lemma risk_lt_one (i : V) : net.risk i < 1 :=
  Digraph.ContractorNetwork.risk_lt_one net i

lemma risk_le_one (i : V) : net.risk i ≤ 1 :=
  Digraph.ContractorNetwork.risk_le_one net i

/-- The contract weight matrix `W` is row-substochastic. -/
lemma isRowSubstochastic_weight : net.weight.IsRowSubstochastic :=
  Digraph.ContractorNetwork.isRowSubstochastic_weight net

end Roles

/-! ### 2. Propagation Matrix and Two-Step Operator-Norm Contraction -/

section PropagationMatrix

open scoped Matrix.Norms.Operator

variable {V : Type*} [Fintype V] [DecidableEq V] (net : ContractorNetwork V)

/-- Diagonal exposure matrix `A = diag(α)`. -/
abbrev exposureMatrix : Matrix V V ℝ :=
  Digraph.ContractorNetwork.exposureMatrix net

lemma exposureMatrix_def : net.exposureMatrix = Matrix.diagonal net.exposure :=
  Digraph.ContractorNetwork.exposureMatrix_def net

lemma exposureMatrix_apply_same (i : V) :
    net.exposureMatrix i i = net.exposure i :=
  Digraph.ContractorNetwork.exposureMatrix_apply_same net i

lemma exposureMatrix_apply (i j : V) :
    net.exposureMatrix i j = if i = j then net.exposure i else 0 :=
  Digraph.ContractorNetwork.exposureMatrix_apply net i j

/-- One-step risk propagation operator `A * W`. -/
abbrev propMatrix : Matrix V V ℝ :=
  Digraph.ContractorNetwork.propMatrix net

lemma propMatrix_def : net.propMatrix = net.exposureMatrix * net.weight :=
  Digraph.ContractorNetwork.propMatrix_def net

lemma propMatrix_apply (i j : V) :
    net.propMatrix i j = net.exposure i * net.weight i j :=
  Digraph.ContractorNetwork.propMatrix_apply net i j

lemma propMatrix_nonneg (i j : V) : 0 ≤ net.propMatrix i j :=
  Digraph.ContractorNetwork.propMatrix_nonneg net i j

lemma isRowSubstochastic_propMatrix : net.propMatrix.IsRowSubstochastic :=
  Digraph.ContractorNetwork.isRowSubstochastic_propMatrix net

/-- The $\ell_\infty$-induced operator norm of `A * W` is at most `1`. -/
lemma norm_propMatrix_le_one : ‖net.propMatrix‖ ≤ 1 :=
  Digraph.ContractorNetwork.norm_propMatrix_le_one net

/-- Every row sum of `(A * W)^2` is strictly less than `1`. -/
lemma rowSum_propMatrix_sq_lt_one (i : V) :
    ∑ j : V, (net.propMatrix ^ 2) i j < 1 :=
  Digraph.ContractorNetwork.rowSum_propMatrix_sq_lt_one net i

/-- Two-step operator-norm contraction (`\label{lem:second_norm_bounded}`): `‖(A * W)^2‖ < 1` in
the $\ell_\infty$-induced matrix norm. -/
theorem norm_propMatrix_sq_lt_one :
    ‖(net.exposureMatrix * net.weight) ^ 2‖ < 1 :=
  Digraph.ContractorNetwork.norm_propMatrix_sq_lt_one net

/-- Submultiplicative two-step norm bound `‖(A * W)^t‖ ≤ ‖(A * W)^2‖ ^ (t / 2)`. -/
lemma norm_propMatrix_pow_le (t : ℕ) :
    ‖(net.exposureMatrix * net.weight) ^ t‖ ≤
      ‖(net.exposureMatrix * net.weight) ^ 2‖ ^ (t / 2) :=
  Digraph.ContractorNetwork.norm_propMatrix_pow_le net t

/-- Powers `(A * W)^t` converge to `0` as `t → ∞` (`\label{lem:second_norm_bounded}`). -/
theorem tendsto_propMatrix_pow_zero :
    Tendsto (fun t : ℕ ↦ (net.exposureMatrix * net.weight) ^ t) atTop (𝓝 0) :=
  Digraph.ContractorNetwork.tendsto_propMatrix_pow_zero net

end PropagationMatrix

end ContractorNetwork

/-! ### 3. Directed Path Depth on Finite Digraphs and Acyclic Support -/

section DagDepth

/-- Every simple directed path in a finite digraph has length strictly less than
`Fintype.card V`. -/
lemma length_lt_card_of_isPath {V : Type*} [Fintype V] {D : Digraph V} {u v : V}
    {p : TauCeti.ArrowWalk D.AdjHom u v} (hp : p.IsPath) :
    p.length < Fintype.card V :=
  Digraph.length_lt_card_of_isPath hp

/-- Maximum length of a simple directed path in a digraph `D`. -/
noncomputable abbrev maxPathLength {V : Type*} (D : Digraph V) : ℕ :=
  Digraph.maxPathLength D

lemma maxPathLength_def {V : Type*} (D : Digraph V) :
    maxPathLength D =
      sSup {k : ℕ | ∃ u v : V, ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.IsPath ∧ p.length = k} :=
  Digraph.maxPathLength_def D

/-- Every simple directed path in a finite digraph `D` has length at most `maxPathLength D`. -/
lemma length_le_maxPathLength_of_isPath {V : Type*} [Finite V] {D : Digraph V} {u v : V}
    {p : TauCeti.ArrowWalk D.AdjHom u v} (hp : p.IsPath) :
    p.length ≤ maxPathLength D :=
  Digraph.length_le_maxPathLength_of_isPath hp

/-- In an acyclic finite digraph, *every* directed walk has length at most `maxPathLength D`. -/
lemma length_le_maxPathLength_of_isAcyclic {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) :
    p.length ≤ maxPathLength D :=
  Digraph.length_le_maxPathLength_of_isAcyclic hD p

/-- On a nonempty finite digraph, `maxPathLength D` is attained by a simple directed path. -/
lemma exists_isPath_length_eq_maxPathLength {V : Type*} [Finite V] [Nonempty V] (D : Digraph V) :
    ∃ u v : V, ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.IsPath ∧ p.length = maxPathLength D :=
  Digraph.exists_isPath_length_eq_maxPathLength D

namespace ContractorNetwork

variable {V : Type*} [Fintype V]

/-- Maximum directed path length `d` of the contractor network's underlying digraph. -/
noncomputable abbrev maxPathLength (net : ContractorNetwork V) : ℕ :=
  Digraph.ContractorNetwork.maxPathLength net

lemma maxPathLength_def (net : ContractorNetwork V) :
    net.maxPathLength = Papers.arxiv_2511_05691.maxPathLength net.digraph :=
  Digraph.ContractorNetwork.maxPathLength_def net

/-- Every nonempty acyclic contractor network has strictly positive maximum path length `d > 0`. -/
lemma maxPathLength_pos_of_isAcyclic [Nonempty V] (net : ContractorNetwork V)
    (hDAG : net.digraph.IsAcyclic) :
    0 < net.maxPathLength :=
  Digraph.ContractorNetwork.maxPathLength_pos_of_isAcyclic net hDAG

/-- If `(A * W)^t_{ij} ≠ 0`, there exists a directed walk of length `t` from `j` to `i` in `G`. -/
lemma exists_arrowWalk_of_propMatrix_pow_ne_zero [DecidableEq V] (net : ContractorNetwork V)
    {t : ℕ} {i j : V} (hne : (net.propMatrix ^ t) i j ≠ 0) :
    ∃ p : TauCeti.ArrowWalk net.digraph.AdjHom j i, p.length = t :=
  Digraph.ContractorNetwork.exists_arrowWalk_of_propMatrix_pow_ne_zero net hne

/-- On a directed acyclic contractor network, `(A * W)^t = 0` for all `t > d`. -/
theorem propMatrix_pow_eq_zero_of_gt_maxPathLength [DecidableEq V] (net : ContractorNetwork V)
    (hDAG : net.digraph.IsAcyclic) {t : ℕ} (ht : net.maxPathLength < t) :
    net.propMatrix ^ t = 0 :=
  Digraph.ContractorNetwork.propMatrix_pow_eq_zero_of_gt_maxPathLength net hDAG ht

/-- On a directed acyclic contractor network, every nonzero column of `(A * W)^d` is a pure
principal (`α_j = 0`), so `(A * W)^d * (I - A) = (A * W)^d`. -/
theorem propMatrix_pow_maxPathLength_mul_one_sub_exposureMatrix [DecidableEq V]
    (net : ContractorNetwork V) (hDAG : net.digraph.IsAcyclic) :
    net.propMatrix ^ net.maxPathLength * (1 - net.exposureMatrix) =
      net.propMatrix ^ net.maxPathLength :=
  Digraph.ContractorNetwork.propMatrix_pow_maxPathLength_mul_one_sub_exposureMatrix net hDAG

end ContractorNetwork

end DagDepth

end Papers.arxiv_2511_05691
