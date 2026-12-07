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

public import PaperLib.Probability.ConfigurationModel.Basic
public import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Frechet
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2506_12169.DegreeAsymptotics
public import Papers.arxiv_2506_12169.VoterModel
public import TauCeti.Probability.Distributions.Uniform.Finite

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Undirected and Directed Configuration Models, Stationary Distributions, and Pareto Extremes

This module formalizes the random-graph ensembles, stationary-distribution properties,
permutation-coupled power-law bi-degree sampling, high-probability asymptotic predicates, and
rescaled maximum-degree Fréchet asymptotics from Section II.B of Avena, Capannoli, Garlaschelli,
and Hazra, *Voter model on heterogeneous directed networks* (`arXiv:2506.12169v3`), under standard
Lean axioms:

1. **Undirected Configuration Model multigraphs and deterministic reversible stationary laws**:
   stub-multiplicity multigraph `cmToMultigraph` associated with a pairing configuration
   `C : ProbabilityTheory.ConfigurationModel.Configuration d`, symmetry, exact stub-degree
   identities `(cmToMultigraph C).outDeg = d` and `(cmToMultigraph C).inDeg = d`, even self-loop
   stub counts, equivalence of strong connectivity with connectivity of the erased simple graph
   `C.toSimpleGraph`, degree-proportional probability vector `degStationaryDist`, detailed balance,
   and realization-independent identity `(cmToMultigraph C).rwStationaryDist = degStationaryDist d`.
2. **Directed Configuration Model (`DCMConfig`, `dcmToMultigraph`, `dcmProb`, `dcmPMF`)**:
   graphical bi-degree balance `IsGraphicalBiDegree` ($\sum_x d^+_x = \sum_x d^-_x$), outgoing tail
   stubs `OutStub` and incoming head stubs `InStub`, uniform bijections `DCMConfig dOut dIn` of
   exact cardinality $m!$, multigraph realization `dcmToMultigraph` with exact out-degree `dOut`
   and in-degree `dIn`, uniform probability `dcmProb` and probability mass function `dcmPMF` with
   single-stub-pair probability $1 / m$, deterministic stationary law `degStationaryDist d` in the
   Eulerian case `dOut = dIn`, and an explicit non-Eulerian witness on `Fin 3` with minimum degree
   $2$ where two strongly connected loopless realizations induce distinct `rwStationaryDist` and
   distinct `diagStationaryMass`.
3. **Asymptotic high-probability events, Pareto ensembles, permutation-coupled bi-degrees, and
   Fréchet scaling of $d_{\max}$**:
   asymptotic event predicate `WithHighProbability` ($\mathbb{P}_n(E_n) \to 1$), product Pareto law
   `paretoSeqMeasure` and discretized integer law `paretoNatSeqMeasure` with minimum-degree lower
   bounds, permutation-coupled out-degree map `permOutDeg` preserving graphicality, empirical
   moments, degree floor, and i.i.d. marginal law under random (in particular uniform)
   permutations, exact Fréchet convergence of $d_{\max} / (x_{\min} n^{1/\alpha})$ and
   $d_{\max} / n^{1/\alpha}$, and stochastic tightness
   $d_{\max} = \Theta_{\mathsf{P}}(n^{1/\alpha})$.

## Main declarations

* `Papers.arxiv_2506_12169.cmToMultigraph`,
  `Papers.arxiv_2506_12169.cmToMultigraph_isSymmetric`,
  `Papers.arxiv_2506_12169.outDeg_cmToMultigraph`,
  `Papers.arxiv_2506_12169.inDeg_cmToMultigraph`,
  `Papers.arxiv_2506_12169.isStronglyConnected_cmToMultigraph_iff`,
  `Papers.arxiv_2506_12169.degStationaryDist`,
  `Papers.arxiv_2506_12169.isReversibleMeasure_degStationaryDist_of_isSymmetric`,
  `Papers.arxiv_2506_12169.rwStationaryDist_cmToMultigraph_eq`.
* `Papers.arxiv_2506_12169.IsGraphicalBiDegree`,
  `Papers.arxiv_2506_12169.OutStub`, `Papers.arxiv_2506_12169.InStub`,
  `Papers.arxiv_2506_12169.DCMConfig`, `Papers.arxiv_2506_12169.nonempty_dcmConfig_iff`,
  `Papers.arxiv_2506_12169.card_dcmConfig`, `Papers.arxiv_2506_12169.dcmToMultigraph`,
  `Papers.arxiv_2506_12169.outDeg_dcmToMultigraph`,
  `Papers.arxiv_2506_12169.inDeg_dcmToMultigraph`,
  `Papers.arxiv_2506_12169.dcmProb`, `Papers.arxiv_2506_12169.dcmPMF`,
  `Papers.arxiv_2506_12169.dcmProb_apply_eq`,
  `Papers.arxiv_2506_12169.rwStationaryDist_dcmToMultigraph_eulerian`,
  `Papers.arxiv_2506_12169.exists_nonEulerian_dcmConfig_rwStationaryDist_ne`.
* `Papers.arxiv_2506_12169.WithHighProbability`,
  `Papers.arxiv_2506_12169.paretoSeqMeasure`,
  `Papers.arxiv_2506_12169.floorDegSeq`, `Papers.arxiv_2506_12169.paretoNatSeqMeasure`,
  `Papers.arxiv_2506_12169.permOutDeg`,
  `Papers.arxiv_2506_12169.isGraphicalBiDegree_permOutDeg`,
  `Papers.arxiv_2506_12169.map_permOutDeg_prod_uniformOn`,
  `Papers.arxiv_2506_12169.maxRealDeg`,
  `Papers.arxiv_2506_12169.tendsto_paretoSeqMeasure_forall_div_le`,
  `Papers.arxiv_2506_12169.tendsto_maxRealDeg_div_rpow`,
  `Papers.arxiv_2506_12169.exists_pos_eventually_maxRealDeg_mem_Icc`.

## Source correspondence

* Section II.B (`\label{subsection:CM defs}`, lines 784–789):
  `cmToMultigraph`, `outDeg_cmToMultigraph`, `inDeg_cmToMultigraph`,
  `even_adj_self_cmToMultigraph`, and `isStronglyConnected_cmToMultigraph_iff`.
* Section II.B (`\label{graphical}`, lines 790–797): `IsGraphicalBiDegree`, `OutStub`, `InStub`,
  `DCMConfig`, `nonempty_dcmConfig_iff`, `card_dcmConfig`, `dcmToMultigraph`,
  `outDeg_dcmToMultigraph`, `inDeg_dcmToMultigraph`, `dcmProb`, `dcmPMF`, and `dcmProb_apply_eq`.
* Section II.B (`\label{eq: Pareto}`, lines 798–816): `paretoSeqMeasure`, `floorDegSeq`,
  `paretoNatSeqMeasure`, `permOutDeg`, `isGraphicalBiDegree_permOutDeg`,
  `map_permOutDeg_prod_uniformOn`, `WithHighProbability`, `maxRealDeg`,
  `tendsto_paretoSeqMeasure_forall_div_le`, `tendsto_maxRealDeg_div_rpow`, and
  `exists_pos_eventually_maxRealDeg_mem_Icc`.
* Section II.B.1 (*Stationary measure and mixing*, lines 818–823): `degStationaryDist`,
  `isReversibleMeasure_degStationaryDist_of_isSymmetric`, `rwStationaryDist_cmToMultigraph_eq`,
  `rwStationaryDist_dcmToMultigraph_eulerian`, and
  `exists_nonEulerian_dcmConfig_rwStationaryDist_ne`.

## Formalization Notes

None in Section II.B. Note on Equation `\eqref{eq: d_max asymptotic}` (line 809): for general
threshold $x_{\min} > 0$, rescaling $d_{\max}$ by $x_{\min} n^{1/\alpha}$ converges to the
unit-scale Fréchet law $\Phi_\alpha$ (`tendsto_paretoSeqMeasure_forall_div_le`), whereas rescaling
by $n^{1/\alpha}$ alone converges to the scale-$x_{\min}$ Fréchet law with cumulative distribution
function $y \mapsto \exp(-(y / x_{\min})^{-\alpha})$ on $(0, \infty)$
(`tendsto_maxRealDeg_div_rpow`), coinciding with $\Phi_\alpha$ at $x_{\min} = 1$
(`tendsto_maxRealDeg_div_rpow_one`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2506_12169

/-! ### 1. Undirected Configuration Model Multigraph and Deterministic Stationary Distribution -/

section UndirectedCM

open ProbabilityTheory.ConfigurationModel

variable {V : Type*}

/-- Directed multigraph induced by an undirected configuration-model pairing `C : Configuration d`:
`adj x y` counts stubs at `x` whose paired partner under `C` lies at `y`. -/
def cmToMultigraph {d : V → ℕ} (C : Configuration d) : DirectedMultigraph V where
  adj x y := by
    classical
    exact #(Finset.univ.filter (fun s : Fin (d x) ↦ (C ⟨x, s⟩).1 = y))

theorem cmToMultigraph_def {d : V → ℕ} (C : Configuration d) :
    cmToMultigraph C =
      { adj := fun x y ↦ by
          classical
          exact #(Finset.univ.filter (fun s : Fin (d x) ↦ (C ⟨x, s⟩).1 = y)) } := rfl

@[simp, grind =]
theorem cmToMultigraph_adj [DecidableEq V] {d : V → ℕ} (C : Configuration d) (x y : V) :
    (cmToMultigraph C).adj x y =
      #(Finset.univ.filter (fun s : Fin (d x) ↦ (C ⟨x, s⟩).1 = y)) := by
  simp only [cmToMultigraph]
  congr 1; ext s; simp

private def cmPartnerStubEquiv {d : V → ℕ} (C : Configuration d) (x y : V) :
    {s : Fin (d x) // (C ⟨x, s⟩).1 = y} ≃ {t : Fin (d y) // (C ⟨y, t⟩).1 = x} :=
  ({ toFun := fun ⟨s, hs⟩ ↦ ⟨⟨x, s⟩, rfl, hs⟩
     invFun := fun ⟨⟨_, s⟩, rfl, hs⟩ ↦ ⟨s, hs⟩
     left_inv := fun ⟨_, _⟩ ↦ rfl
     right_inv := fun ⟨⟨_, _⟩, rfl, _⟩ ↦ rfl } :
    {s : Fin (d x) // (C ⟨x, s⟩).1 = y} ≃ {u : Stub d // u.1 = x ∧ (C u).1 = y}).trans <|
  ({ toFun := fun ⟨u, hx, hy⟩ ↦ ⟨C u, hy, by rw [C.apply_apply]; exact hx⟩
     invFun := fun ⟨v, hy, hx⟩ ↦ ⟨C v, hx, by rw [C.apply_apply]; exact hy⟩
     left_inv := fun ⟨u, _, _⟩ ↦ Subtype.ext (C.apply_apply u)
     right_inv := fun ⟨v, _, _⟩ ↦ Subtype.ext (C.apply_apply v) } :
    {u : Stub d // u.1 = x ∧ (C u).1 = y} ≃ {v : Stub d // v.1 = y ∧ (C v).1 = x}).trans
  { toFun := fun ⟨⟨_, t⟩, rfl, hx⟩ ↦ ⟨t, hx⟩
    invFun := fun ⟨t, hx⟩ ↦ ⟨⟨y, t⟩, rfl, hx⟩
    left_inv := fun ⟨⟨_, _⟩, rfl, _⟩ ↦ rfl
    right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Every undirected configuration-model pairing `C` induces a symmetric multigraph. -/
theorem cmToMultigraph_isSymmetric {d : V → ℕ} (C : Configuration d) :
    (cmToMultigraph C).IsSymmetric := fun x y ↦ by
  classical
  rw [cmToMultigraph_adj, cmToMultigraph_adj, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (cmPartnerStubEquiv C x y)

/-- At every vertex `x`, the self-loop stub multiplicity `(cmToMultigraph C).adj x x` is even,
since `C` restricts to a fixed-point-free involution on self-paired stubs at `x`. -/
theorem even_adj_self_cmToMultigraph {d : V → ℕ} (C : Configuration d) (x : V) :
    Even ((cmToMultigraph C).adj x x) := by
  classical
  rw [cmToMultigraph_adj, ← Fintype.card_subtype]
  let e := cmPartnerStubEquiv C x x
  have hinv : ∀ u : {s : Fin (d x) // (C ⟨x, s⟩).1 = x}, e (e u) = u := fun ⟨s, hs⟩ ↦ by
    apply Subtype.ext
    have h := C.apply_apply ⟨x, s⟩
    rcases h1 : C ⟨x, s⟩ with ⟨w, t⟩
    have hw : w = x := by simpa [h1] using hs
    subst hw
    have h2 : C ⟨w, t⟩ = ⟨w, s⟩ := by simpa [h1] using h
    have he1 : e ⟨s, hs⟩ = ⟨t, congrArg Sigma.fst h2⟩ := by simp [e, cmPartnerStubEquiv, h1]
    rw [he1]
    simp [e, cmPartnerStubEquiv, h2]
  have hfp : ∀ u : {s : Fin (d x) // (C ⟨x, s⟩).1 = x}, e u ≠ u := fun ⟨s, hs⟩ heq ↦ by
    rcases h1 : C ⟨x, s⟩ with ⟨w, t⟩
    have hw : w = x := by simpa [h1] using hs
    subst hw
    have he1 : (e ⟨s, hs⟩).1 = t := by simp [e, cmPartnerStubEquiv, h1]
    have hts : t = s := he1.symm.trans (congrArg Subtype.val heq)
    subst hts
    exact C.apply_ne_self ⟨w, t⟩ h1
  exact FixedPointFreeInvolution.even_card (FixedPointFreeInvolution.ofFun e hinv hfp)

/-- Every realization `cmToMultigraph C` has exact stub out-degree `d x` at every vertex `x`. -/
@[simp, grind =]
theorem outDeg_cmToMultigraph [Fintype V] {d : V → ℕ} (C : Configuration d) (x : V) :
    (cmToMultigraph C).outDeg x = d x := by
  classical
  rw [DirectedMultigraph.outDeg_def]
  simp_rw [cmToMultigraph_adj]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun s : Fin (d x) ↦ (C ⟨x, s⟩).1) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← hfib, Finset.card_univ, Fintype.card_fin]

/-- Every realization `cmToMultigraph C` has exact stub in-degree `d x` at every vertex `x`. -/
@[simp, grind =]
theorem inDeg_cmToMultigraph [Fintype V] {d : V → ℕ} (C : Configuration d) (x : V) :
    (cmToMultigraph C).inDeg x = d x :=
  ((cmToMultigraph_isSymmetric C).isEulerian x).symm.trans (outDeg_cmToMultigraph C x)

/-- Every realization `cmToMultigraph C` is Eulerian. -/
theorem cmToMultigraph_isEulerian [Fintype V] {d : V → ℕ} (C : Configuration d) :
    (cmToMultigraph C).IsEulerian :=
  (cmToMultigraph_isSymmetric C).isEulerian

theorem hasPosOutDeg_cmToMultigraph_iff [Fintype V] {d : V → ℕ} (C : Configuration d) :
    (cmToMultigraph C).HasPosOutDeg ↔ ∀ x : V, 0 < d x := by
  simp [DirectedMultigraph.hasPosOutDeg_iff]

/-- Positive directed edge multiplicity from `x` to `y` in `cmToMultigraph C` holds iff some stub
at `x` is paired with a stub at `y`. -/
theorem adj_cmToMultigraph_pos_iff {d : V → ℕ} (C : Configuration d) (x y : V) :
    0 < (cmToMultigraph C).adj x y ↔ ∃ s : Fin (d x), (C ⟨x, s⟩).1 = y := by
  classical
  rw [cmToMultigraph_adj, Finset.card_pos, Finset.filter_nonempty_iff]
  simp

/-- Off the diagonal (`x ≠ y`), `cmToMultigraph C` has a positive-multiplicity edge from `x` to `y`
if and only if `x` and `y` are adjacent in the erased simple graph `C.toSimpleGraph`. -/
theorem adj_cmToMultigraph_pos_iff_toSimpleGraph_adj {d : V → ℕ} (C : Configuration d)
    {x y : V} (hxy : x ≠ y) :
    0 < (cmToMultigraph C).adj x y ↔ C.toSimpleGraph.Adj x y := by
  rw [adj_cmToMultigraph_pos_iff, Configuration.toSimpleGraph_adj, and_iff_right hxy]

/-- Directed reachability in `cmToMultigraph C` coincides with reachability in `C.toSimpleGraph`. -/
theorem reflTransGen_cmToMultigraph_iff_reachable {d : V → ℕ} (C : Configuration d) (x y : V) :
    Relation.ReflTransGen (fun u v ↦ 0 < (cmToMultigraph C).adj u v) x y ↔
      C.toSimpleGraph.Reachable x y := by
  constructor
  · intro hp
    induction hp with
    | refl => exact SimpleGraph.Reachable.refl x
    | @tail b c _ hbc ih =>
      by_cases hne : b = c
      · exact hne ▸ ih
      · exact ih.trans ((adj_cmToMultigraph_pos_iff_toSimpleGraph_adj C hne).mp hbc).reachable
  · rintro ⟨w⟩
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | @cons u v z huv _ ih =>
      exact Relation.ReflTransGen.head
        ((adj_cmToMultigraph_pos_iff_toSimpleGraph_adj C huv.ne).mpr huv) ih

/-- Strong connectivity of `cmToMultigraph C` is equivalent to preconnectivity of `C.toSimpleGraph`.
-/
theorem isStronglyConnected_cmToMultigraph_iff_preconnected {d : V → ℕ} (C : Configuration d) :
    (cmToMultigraph C).IsStronglyConnected ↔ C.toSimpleGraph.Preconnected :=
  forall₂_congr (reflTransGen_cmToMultigraph_iff_reachable C)

/-- On a nonempty vertex set, `cmToMultigraph C` is strongly connected if and only if the erased
simple graph `C.toSimpleGraph` is connected. -/
theorem isStronglyConnected_cmToMultigraph_iff [Nonempty V] {d : V → ℕ} (C : Configuration d) :
    (cmToMultigraph C).IsStronglyConnected ↔ C.toSimpleGraph.Connected := by
  rw [SimpleGraph.connected_iff, isStronglyConnected_cmToMultigraph_iff_preconnected,
    and_iff_left ‹Nonempty V›]

end UndirectedCM

section DegStationaryDist

open ProbabilityTheory.ConfigurationModel

variable {V : Type*} [Fintype V]

/-- Deterministic degree-proportional distribution $\pi_{\mathbf{d}}(x) = d_x / \sum_{y \in V} d_y$.
-/
def degStationaryDist (d : V → ℕ) (x : V) : ℝ :=
  (d x : ℝ) / (∑ y : V, (d y : ℝ))

theorem degStationaryDist_def (d : V → ℕ) :
    degStationaryDist d = fun x ↦ (d x : ℝ) / (∑ y : V, (d y : ℝ)) := rfl

@[simp, grind =]
theorem degStationaryDist_apply (d : V → ℕ) (x : V) :
    degStationaryDist d x = (d x : ℝ) / (∑ y : V, (d y : ℝ)) := rfl

theorem degStationaryDist_eq_div_totalEdges (d : V → ℕ) (x : V) :
    degStationaryDist d x = (d x : ℝ) / (totalEdges d : ℝ) := by
  rw [degStationaryDist_apply, totalEdges_def, Nat.cast_sum]

theorem degStationaryDist_nonneg (d : V → ℕ) (x : V) : 0 ≤ degStationaryDist d x :=
  div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

theorem degStationaryDist_pos {d : V → ℕ} {x : V} (hx : 0 < d x) :
    0 < degStationaryDist d x :=
  div_pos (Nat.cast_pos.mpr hx)
    (Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _) ⟨x, Finset.mem_univ x, Nat.cast_pos.mpr hx⟩)

/-- Whenever at least one vertex has positive degree, `degStationaryDist d` is a probability
distribution on `V`. -/
theorem isProbDist_degStationaryDist {d : V → ℕ} (hd : ∃ x : V, 0 < d x) :
    IsProbDist (degStationaryDist d) := by
  rcases hd with ⟨x₀, hx₀⟩
  have hsum_pos : 0 < ∑ y : V, (d y : ℝ) :=
    Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _) ⟨x₀, Finset.mem_univ x₀, Nat.cast_pos.mpr hx₀⟩
  refine ⟨degStationaryDist_nonneg d, ?_⟩
  simp_rw [degStationaryDist_apply, ← Finset.sum_div]
  exact div_self hsum_pos.ne'

/-- Exact identity $\sum_{x \in V} \pi_{\mathbf{d}}(x)^2 = \frac{m_2}{|V| m_1^2}$ relating the
squared degree-proportional stationary mass to the first two empirical degree moments. -/
theorem sum_sq_degStationaryDist_eq [Nonempty V] {d : V → ℕ} (hd : ∃ x : V, 0 < d x) :
    ∑ x : V, (degStationaryDist d x) ^ 2 =
      empDegMoment d 2 / ((Fintype.card V : ℝ) * (empDegMoment d 1) ^ 2) := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm1 : empDegMoment d 1 ≠ 0 := (empDegMoment_pos_of_exists_pos hd 1).ne'
  have hsum : ∑ x : V, (d x : ℝ) = (Fintype.card V : ℝ) * empDegMoment d 1 := by
    simp [empDegMoment_def, pow_one, mul_div_cancel₀ _ hcard]
  simp_rw [degStationaryDist_apply, div_pow, ← Finset.sum_div]
  rw [hsum, empDegMoment_def d 2]
  field_simp [hcard, hm1]

/-- Detailed balance $\pi(x)\,q(x, y) = \pi(y)\,q(y, x)$ for `degStationaryDist G.outDeg` on any
symmetric directed multigraph `G` with positive out-degrees. -/
theorem degStationaryDist_mul_rwRate_comm {G : DirectedMultigraph V}
    (hsym : G.IsSymmetric) (hpos : G.HasPosOutDeg) (x y : V) :
    degStationaryDist G.outDeg x * G.rwRate x y =
      degStationaryDist G.outDeg y * G.rwRate y x := by
  have hx : (G.outDeg x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos x).ne'
  have hy : (G.outDeg y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos y).ne'
  simp only [degStationaryDist_apply, DirectedMultigraph.rwRate_def]
  rw [div_mul_div_cancel₀' hx, div_mul_div_cancel₀' hy, hsym x y]

/-- For any symmetric directed multigraph `G` with `G.HasPosOutDeg`, `degStationaryDist G.outDeg`
is a reversible measure for `G.rwStepMatrix`. -/
theorem isReversibleMeasure_degStationaryDist_of_isSymmetric {G : DirectedMultigraph V}
    (hsym : G.IsSymmetric) (hpos : G.HasPosOutDeg) :
    IsReversibleMeasure G.rwStepMatrix (degStationaryDist G.outDeg) :=
  fun x y ↦ degStationaryDist_mul_rwRate_comm hsym hpos x y

/-- For any symmetric directed multigraph `G` with `G.HasPosOutDeg`, `degStationaryDist G.outDeg`
is a stationary measure for `G.rwStepMatrix`. -/
theorem isStationaryMeasure_degStationaryDist_of_isSymmetric {G : DirectedMultigraph V}
    (hsym : G.IsSymmetric) (hpos : G.HasPosOutDeg) :
    IsStationaryMeasure G.rwStepMatrix (degStationaryDist G.outDeg) :=
  (isReversibleMeasure_degStationaryDist_of_isSymmetric hsym hpos).isStationaryMeasure
    (G.isStochasticMatrix_rwStepMatrix hpos)

/-- For any strongly connected symmetric directed multigraph `G` with `G.HasPosOutDeg`, the unique
stationary distribution `G.rwStationaryDist` equals `degStationaryDist G.outDeg`. -/
theorem rwStationaryDist_eq_degStationaryDist_of_isSymmetric {G : DirectedMultigraph V}
    (hsym : G.IsSymmetric) (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) :
    G.rwStationaryDist = degStationaryDist G.outDeg := by
  by_cases hV : Nonempty V
  · obtain ⟨x₀⟩ := hV
    exact (G.eq_rwStationaryDist_of_isStationaryMeasure hconn hpos
      (isStationaryMeasure_degStationaryDist_of_isSymmetric hsym hpos)
      (isProbDist_degStationaryDist ⟨x₀, hpos x₀⟩)).symm
  · exact funext fun x ↦ (hV ⟨x⟩).elim

/-- For every undirected configuration-model realization `C : Configuration d` with positive degrees
`∀ x, 0 < d x`, the deterministic measure `degStationaryDist d` satisfies detailed balance for
`(cmToMultigraph C).rwStepMatrix` independently of the random pairing `C`. -/
theorem isReversibleMeasure_cmToMultigraph {d : V → ℕ} (hd : ∀ x : V, 0 < d x)
    (C : Configuration d) :
    IsReversibleMeasure (cmToMultigraph C).rwStepMatrix (degStationaryDist d) := by
  have hpos : (cmToMultigraph C).HasPosOutDeg := (hasPosOutDeg_cmToMultigraph_iff C).mpr hd
  have hdeg : (cmToMultigraph C).outDeg = d := funext (outDeg_cmToMultigraph C)
  simpa only [hdeg] using
    isReversibleMeasure_degStationaryDist_of_isSymmetric (cmToMultigraph_isSymmetric C) hpos

/-- For every undirected configuration-model realization `C : Configuration d` with positive degrees
`∀ x, 0 < d x`, `degStationaryDist d` is stationary for `(cmToMultigraph C).rwStepMatrix`
independently of `C`. -/
theorem isStationaryMeasure_cmToMultigraph {d : V → ℕ} (hd : ∀ x : V, 0 < d x)
    (C : Configuration d) :
    IsStationaryMeasure (cmToMultigraph C).rwStepMatrix (degStationaryDist d) :=
  (isReversibleMeasure_cmToMultigraph hd C).isStationaryMeasure
    ((cmToMultigraph C).isStochasticMatrix_rwStepMatrix
      ((hasPosOutDeg_cmToMultigraph_iff C).mpr hd))

/-- For every strongly connected undirected configuration-model realization `C : Configuration d`
with positive degrees, `(cmToMultigraph C).rwStationaryDist` equals the deterministic
degree-proportional law `degStationaryDist d`. -/
theorem rwStationaryDist_cmToMultigraph_eq {d : V → ℕ} (hd : ∀ x : V, 0 < d x)
    {C : Configuration d} (hconn : (cmToMultigraph C).IsStronglyConnected) :
    (cmToMultigraph C).rwStationaryDist = degStationaryDist d := by
  have hpos : (cmToMultigraph C).HasPosOutDeg := (hasPosOutDeg_cmToMultigraph_iff C).mpr hd
  have hdeg : (cmToMultigraph C).outDeg = d := funext (outDeg_cmToMultigraph C)
  simpa only [hdeg] using
    rwStationaryDist_eq_degStationaryDist_of_isSymmetric (cmToMultigraph_isSymmetric C) hconn hpos

/-- Connectedness version of `rwStationaryDist_cmToMultigraph_eq` phrased via `C.toSimpleGraph`. -/
theorem rwStationaryDist_cmToMultigraph_eq_of_connected [Nonempty V] {d : V → ℕ}
    (hd : ∀ x : V, 0 < d x) {C : Configuration d} (hconn : C.toSimpleGraph.Connected) :
    (cmToMultigraph C).rwStationaryDist = degStationaryDist d :=
  rwStationaryDist_cmToMultigraph_eq hd ((isStronglyConnected_cmToMultigraph_iff C).mpr hconn)

/-- On any strongly connected undirected configuration-model realization `C : Configuration d` with
positive degrees, the diagonal stationary mass $\pi_\Delta$ is deterministic and equals
$m_2 / (|V| m_1^2)$. -/
theorem diagStationaryMass_cmToMultigraph_eq [Nonempty V] {d : V → ℕ} (hd : ∀ x : V, 0 < d x)
    {C : Configuration d} (hconn : (cmToMultigraph C).IsStronglyConnected) :
    (cmToMultigraph C).diagStationaryMass =
      empDegMoment d 2 / ((Fintype.card V : ℝ) * (empDegMoment d 1) ^ 2) := by
  obtain ⟨x₀⟩ := ‹Nonempty V›
  rw [DirectedMultigraph.diagStationaryMass_def, rwStationaryDist_cmToMultigraph_eq hd hconn]
  exact sum_sq_degStationaryDist_eq ⟨x₀, hd x₀⟩

end DegStationaryDist

section UndirectedCMWitness

open ProbabilityTheory.ConfigurationModel

private def cmHetDeg : Fin 3 → ℕ := ![2, 2, 4]

private def cmHetPartner : Stub cmHetDeg → Stub cmHetDeg
  | ⟨0, ⟨0, _⟩⟩ => ⟨2, ⟨0, by decide⟩⟩ | ⟨0, ⟨1, _⟩⟩ => ⟨2, ⟨1, by decide⟩⟩
  | ⟨1, ⟨0, _⟩⟩ => ⟨2, ⟨2, by decide⟩⟩ | ⟨1, ⟨1, _⟩⟩ => ⟨2, ⟨3, by decide⟩⟩
  | ⟨2, ⟨0, _⟩⟩ => ⟨0, ⟨0, by decide⟩⟩ | ⟨2, ⟨1, _⟩⟩ => ⟨0, ⟨1, by decide⟩⟩
  | ⟨2, ⟨2, _⟩⟩ => ⟨1, ⟨0, by decide⟩⟩ | ⟨2, ⟨3, _⟩⟩ => ⟨1, ⟨1, by decide⟩⟩

private def cmHetConfig : Configuration cmHetDeg :=
  FixedPointFreeInvolution.ofFun cmHetPartner
    (fun ⟨x, s⟩ ↦ by fin_cases x <;> fin_cases s <;> rfl)
    (fun ⟨x, s⟩ ↦ by fin_cases x <;> fin_cases s <;> decide)

/-- Non-vacuity witness on `Fin 3` with heterogeneous degree sequence $(2, 2, 4)$: `cmHetConfig`
induces a loopless strongly connected multigraph whose erased simple graph is connected, with
stationary law $(1/4, 1/4, 1/2)$ and diagonal concentration $\pi_\Delta = 3/8$. -/
theorem exists_heterogeneous_cmToMultigraph_fin_three :
    ∃ (d : Fin 3 → ℕ) (C : Configuration d),
      (∀ x : Fin 3, 2 ≤ d x) ∧ d 0 ≠ d 2 ∧
      (cmToMultigraph C).IsLoopless ∧ C.toSimpleGraph.Connected ∧
      (cmToMultigraph C).rwStationaryDist = ![(1 : ℝ) / 4, 1 / 4, 1 / 2] ∧
      (cmToMultigraph C).diagStationaryMass = 3 / 8 := by
  have h02 : 0 < (cmToMultigraph cmHetConfig).adj 0 2 := by rw [cmToMultigraph_adj]; decide
  have h20 : 0 < (cmToMultigraph cmHetConfig).adj 2 0 := by rw [cmToMultigraph_adj]; decide
  have h12 : 0 < (cmToMultigraph cmHetConfig).adj 1 2 := by rw [cmToMultigraph_adj]; decide
  have h21 : 0 < (cmToMultigraph cmHetConfig).adj 2 1 := by rw [cmToMultigraph_adj]; decide
  have hx2 : ∀ x : Fin 3, Relation.ReflTransGen
      (fun u v ↦ 0 < (cmToMultigraph cmHetConfig).adj u v) x 2 := fun x ↦ by
    fin_cases x
    · exact .single h02
    · exact .single h12
    · exact .refl
  have h2y : ∀ y : Fin 3, Relation.ReflTransGen
      (fun u v ↦ 0 < (cmToMultigraph cmHetConfig).adj u v) 2 y := fun y ↦ by
    fin_cases y
    · exact .single h20
    · exact .single h21
    · exact .refl
  have hsc : (cmToMultigraph cmHetConfig).IsStronglyConnected := fun x y ↦ (hx2 x).trans (h2y y)
  have hd_pos : ∀ x : Fin 3, 0 < cmHetDeg x := fun x ↦ by fin_cases x <;> decide
  have hrw : (cmToMultigraph cmHetConfig).rwStationaryDist = ![(1 : ℝ) / 4, 1 / 4, 1 / 2] := by
    rw [rwStationaryDist_cmToMultigraph_eq hd_pos hsc]
    ext x; rw [degStationaryDist_apply, Fin.sum_univ_three]
    fin_cases x <;> norm_num [cmHetDeg]
  refine ⟨cmHetDeg, cmHetConfig, fun x ↦ by fin_cases x <;> decide, by decide,
    (DirectedMultigraph.isLoopless_iff _).mpr fun x ↦ by
      rw [cmToMultigraph_adj]; fin_cases x <;> decide,
    (isStronglyConnected_cmToMultigraph_iff cmHetConfig).mp hsc, hrw, ?_⟩
  rw [DirectedMultigraph.diagStationaryMass_def, hrw, Fin.sum_univ_three]; norm_num

end UndirectedCMWitness

/-! ### 2. Directed Configuration Model and Eulerian vs Non-Eulerian Stationary Laws -/

section DirectedCM

variable {V : Type*}

/-- Graphical balance condition $\sum_{x \in V} d^+_x = \sum_{x \in V} d^-_x$ ensuring equal total
counts of outgoing tails and incoming heads. -/
def IsGraphicalBiDegree [Fintype V] (dOut dIn : V → ℕ) : Prop :=
  ∑ x : V, dOut x = ∑ x : V, dIn x

theorem isGraphicalBiDegree_def [Fintype V] (dOut dIn : V → ℕ) :
    IsGraphicalBiDegree dOut dIn = (∑ x : V, dOut x = ∑ x : V, dIn x) := rfl

@[simp, grind =]
theorem isGraphicalBiDegree_iff [Fintype V] {dOut dIn : V → ℕ} :
    IsGraphicalBiDegree dOut dIn ↔ ∑ x : V, dOut x = ∑ x : V, dIn x := Iff.rfl

theorem isGraphicalBiDegree_refl [Fintype V] (d : V → ℕ) : IsGraphicalBiDegree d d := rfl

theorem IsGraphicalBiDegree.symm [Fintype V] {dOut dIn : V → ℕ}
    (h : IsGraphicalBiDegree dOut dIn) : IsGraphicalBiDegree dIn dOut := Eq.symm h

theorem IsGraphicalBiDegree.totalEdges_eq [Fintype V] {dOut dIn : V → ℕ}
    (h : IsGraphicalBiDegree dOut dIn) : totalEdges dOut = totalEdges dIn := h

theorem IsGraphicalBiDegree.empOutMoment_one_eq [Fintype V] {dOut dIn : V → ℕ}
    (h : IsGraphicalBiDegree dOut dIn) : empOutMoment dOut 1 = empInMoment dIn 1 := by
  simp only [empOutMoment_def, empInMoment_def, empDegMoment_def, pow_one]
  rw [← Nat.cast_sum, ← Nat.cast_sum, h]

/-- Outgoing half-edges (tails) `Σ x : V, Fin (dOut x)` of a directed bi-degree sequence. -/
abbrev OutStub (dOut : V → ℕ) : Type _ := Σ x : V, Fin (dOut x)

/-- Incoming half-edges (heads) `Σ x : V, Fin (dIn x)` of a directed bi-degree sequence. -/
abbrev InStub (dIn : V → ℕ) : Type _ := Σ x : V, Fin (dIn x)

theorem card_outStub [Fintype V] (dOut : V → ℕ) :
    Fintype.card (OutStub dOut) = totalEdges dOut := by
  simp [OutStub, totalEdges_def]

theorem card_inStub [Fintype V] (dIn : V → ℕ) :
    Fintype.card (InStub dIn) = totalEdges dIn := by
  simp [InStub, totalEdges_def]

/-- A configuration in the Directed Configuration Model $\mathrm{DCM}(\mathbf{d}^+, \mathbf{d}^-)$:
a bijection matching every outgoing tail in `OutStub dOut` to a unique incoming head in
`InStub dIn`. -/
abbrev DCMConfig (dOut dIn : V → ℕ) : Type _ := OutStub dOut ≃ InStub dIn

/-- `DCMConfig dOut dIn` is nonempty if and only if `(dOut, dIn)` satisfies `IsGraphicalBiDegree`.
-/
@[scoped simp]
theorem nonempty_dcmConfig_iff [Fintype V] {dOut dIn : V → ℕ} :
    Nonempty (DCMConfig dOut dIn) ↔ IsGraphicalBiDegree dOut dIn := by
  rw [← Fintype.card_eq, card_outStub, card_inStub, totalEdges_def, totalEdges_def,
    isGraphicalBiDegree_iff]

/-- Under `IsGraphicalBiDegree dOut dIn`, the number of directed configurations equals $m!$ where
$m = \sum_{x \in V} d^-_x$ is `totalEdges dIn`. -/
theorem card_dcmConfig [Fintype V] [DecidableEq V] {dOut dIn : V → ℕ}
    (h : IsGraphicalBiDegree dOut dIn) :
    Fintype.card (DCMConfig dOut dIn) = (totalEdges dIn).factorial := by
  obtain ⟨e⟩ := nonempty_dcmConfig_iff.mpr h
  rw [Fintype.card_congr (Equiv.equivCongr e (Equiv.refl (InStub dIn))), Fintype.card_perm,
    card_inStub]

theorem card_dcmConfig_pos [Fintype V] [DecidableEq V] {dOut dIn : V → ℕ}
    (h : IsGraphicalBiDegree dOut dIn) :
    0 < Fintype.card (DCMConfig dOut dIn) := by
  rw [card_dcmConfig h]; exact Nat.factorial_pos _

theorem card_dcmConfig_of_not_isGraphicalBiDegree [Fintype V] [DecidableEq V] {dOut dIn : V → ℕ}
    (h : ¬ IsGraphicalBiDegree dOut dIn) :
    Fintype.card (DCMConfig dOut dIn) = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun ω ↦ h (nonempty_dcmConfig_iff.mp ⟨ω⟩)⟩

/-- Directed multigraph induced by a tail-to-head bijection `ω : DCMConfig dOut dIn`: `adj x y`
counts tails at `x` matched by `ω` to heads at `y` (allowing parallel edges and self-loops). -/
def dcmToMultigraph {dOut dIn : V → ℕ} (ω : DCMConfig dOut dIn) : DirectedMultigraph V where
  adj x y := by
    classical
    exact #(Finset.univ.filter (fun s : Fin (dOut x) ↦ (ω ⟨x, s⟩).1 = y))

theorem dcmToMultigraph_def {dOut dIn : V → ℕ} (ω : DCMConfig dOut dIn) :
    dcmToMultigraph ω =
      { adj := fun x y ↦ by
          classical
          exact #(Finset.univ.filter (fun s : Fin (dOut x) ↦ (ω ⟨x, s⟩).1 = y)) } := rfl

@[simp, grind =]
theorem dcmToMultigraph_adj [DecidableEq V] {dOut dIn : V → ℕ}
    (ω : DCMConfig dOut dIn) (x y : V) :
    (dcmToMultigraph ω).adj x y =
      #(Finset.univ.filter (fun s : Fin (dOut x) ↦ (ω ⟨x, s⟩).1 = y)) := by
  simp only [dcmToMultigraph]
  congr 1; ext s; simp

/-- Every realization `dcmToMultigraph ω` has exact out-degree `dOut x` at every vertex `x`. -/
@[simp, grind =]
theorem outDeg_dcmToMultigraph [Fintype V] {dOut dIn : V → ℕ}
    (ω : DCMConfig dOut dIn) (x : V) :
    (dcmToMultigraph ω).outDeg x = dOut x := by
  classical
  rw [DirectedMultigraph.outDeg_def]
  simp_rw [dcmToMultigraph_adj]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun s : Fin (dOut x) ↦ (ω ⟨x, s⟩).1) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← hfib, Finset.card_univ, Fintype.card_fin]

/-- Every realization `dcmToMultigraph ω` has exact in-degree `dIn y` at every vertex `y`. -/
@[simp, grind =]
theorem inDeg_dcmToMultigraph [Fintype V] {dOut dIn : V → ℕ}
    (ω : DCMConfig dOut dIn) (y : V) :
    (dcmToMultigraph ω).inDeg y = dIn y := by
  classical
  rw [DirectedMultigraph.inDeg_def]
  simp_rw [dcmToMultigraph_adj, ← Fintype.card_subtype]
  rw [← Fintype.card_sigma]
  let e₁ : (Σ x : V, {s : Fin (dOut x) // (ω ⟨x, s⟩).1 = y}) ≃
      {u : OutStub dOut // (ω u).1 = y} :=
    { toFun := fun ⟨x, s, hs⟩ ↦ ⟨⟨x, s⟩, hs⟩
      invFun := fun ⟨⟨x, s⟩, hs⟩ ↦ ⟨x, s, hs⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let e₂ : {u : OutStub dOut // (ω u).1 = y} ≃ {v : InStub dIn // v.1 = y} :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨ω u, hu⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨ω.symm v, by simpa using hv⟩
      left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (ω.symm_apply_apply u)
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (ω.apply_symm_apply v) }
  let e₃ : {v : InStub dIn // v.1 = y} ≃ Fin (dIn y) :=
    { toFun := fun ⟨⟨_, t⟩, rfl⟩ ↦ t
      invFun := fun t ↦ ⟨⟨y, t⟩, rfl⟩
      left_inv := fun ⟨⟨_, _⟩, rfl⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  simpa using Fintype.card_congr (e₁.trans (e₂.trans e₃))

theorem hasPosOutDeg_dcmToMultigraph_iff [Fintype V] {dOut dIn : V → ℕ}
    (ω : DCMConfig dOut dIn) :
    (dcmToMultigraph ω).HasPosOutDeg ↔ ∀ x : V, 0 < dOut x := by
  simp [DirectedMultigraph.hasPosOutDeg_iff]

theorem isEulerian_dcmToMultigraph_iff [Fintype V] {dOut dIn : V → ℕ}
    (ω : DCMConfig dOut dIn) :
    (dcmToMultigraph ω).IsEulerian ↔ dOut = dIn := by
  simp [DirectedMultigraph.isEulerian_iff, funext_iff]

theorem isBiRegular_dcmToMultigraph_iff [Fintype V] {dOut dIn : V → ℕ}
    (ω : DCMConfig dOut dIn) (d : ℕ) :
    (dcmToMultigraph ω).IsBiRegular d ↔ ∀ x : V, dOut x = d ∧ dIn x = d := by
  simp [DirectedMultigraph.isBiRegular_iff]

theorem adj_dcmToMultigraph_pos_iff {dOut dIn : V → ℕ} (ω : DCMConfig dOut dIn) (x y : V) :
    0 < (dcmToMultigraph ω).adj x y ↔ ∃ s : Fin (dOut x), (ω ⟨x, s⟩).1 = y := by
  classical
  rw [dcmToMultigraph_adj, Finset.card_pos, Finset.filter_nonempty_iff]
  simp

/-- Uniform probability $\Pr_{\mathrm{DCM}(\mathbf{d}^+, \mathbf{d}^-)}(P)$ of an event `P` over all
bijections `DCMConfig dOut dIn`. -/
def dcmProb [Fintype V] [DecidableEq V] (dOut dIn : V → ℕ)
    (P : DCMConfig dOut dIn → Prop) [DecidablePred P] : ℝ :=
  (#(Finset.univ.filter P) : ℝ) / (Fintype.card (DCMConfig dOut dIn) : ℝ)

theorem dcmProb_def [Fintype V] [DecidableEq V] (dOut dIn : V → ℕ)
    (P : DCMConfig dOut dIn → Prop) [DecidablePred P] :
    dcmProb dOut dIn P =
      (#(Finset.univ.filter P) : ℝ) / (Fintype.card (DCMConfig dOut dIn) : ℝ) := rfl

theorem dcmProb_nonneg [Fintype V] [DecidableEq V] (dOut dIn : V → ℕ)
    (P : DCMConfig dOut dIn → Prop) [DecidablePred P] :
    0 ≤ dcmProb dOut dIn P := by rw [dcmProb_def]; positivity

theorem dcmProb_le_one [Fintype V] [DecidableEq V] (dOut dIn : V → ℕ)
    (P : DCMConfig dOut dIn → Prop) [DecidablePred P] :
    dcmProb dOut dIn P ≤ 1 := by
  rw [dcmProb_def]
  rcases Nat.eq_zero_or_pos (Fintype.card (DCMConfig dOut dIn)) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)

theorem dcmProb_compl [Fintype V] [DecidableEq V] {dOut dIn : V → ℕ}
    (h : IsGraphicalBiDegree dOut dIn) (P : DCMConfig dOut dIn → Prop) [DecidablePred P] :
    dcmProb dOut dIn (fun ω ↦ ¬ P ω) = 1 - dcmProb dOut dIn P := by
  rw [dcmProb_def, dcmProb_def, eq_sub_iff_add_eq, ← add_div,
    div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (card_dcmConfig_pos h).ne')]
  norm_cast
  rw [add_comm, Finset.card_filter_add_card_filter_not (s := Finset.univ) P, Finset.card_univ]

theorem dcmProb_mono [Fintype V] [DecidableEq V] {dOut dIn : V → ℕ}
    {P Q : DCMConfig dOut dIn → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ ω, P ω → Q ω) :
    dcmProb dOut dIn P ≤ dcmProb dOut dIn Q := by
  rw [dcmProb_def, dcmProb_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun ω hω ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hPQ ω (Finset.mem_filter.mp hω).2⟩))
    (Nat.cast_nonneg _)

theorem dcmProb_union_le [Fintype V] [DecidableEq V] (dOut dIn : V → ℕ)
    (P Q : DCMConfig dOut dIn → Prop) [DecidablePred P] [DecidablePred Q] :
    dcmProb dOut dIn (fun ω ↦ P ω ∨ Q ω) ≤ dcmProb dOut dIn P + dcmProb dOut dIn Q := by
  rw [dcmProb_def, dcmProb_def, dcmProb_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  norm_cast
  calc #(Finset.univ.filter (fun ω ↦ P ω ∨ Q ω))
      = #(Finset.univ.filter P ∪ Finset.univ.filter Q) := by congr 1; ext ω; simp
    _ ≤ #(Finset.univ.filter P) + #(Finset.univ.filter Q) := Finset.card_union_le _ _

/-- Canonical uniform `PMF` on `DCMConfig dOut dIn` under `IsGraphicalBiDegree dOut dIn`. -/
def dcmPMF [Fintype V] [DecidableEq V] {dOut dIn : V → ℕ}
    (h : IsGraphicalBiDegree dOut dIn) : PMF (DCMConfig dOut dIn) :=
  PMF.ofFintype (fun _ ↦ ((Fintype.card (DCMConfig dOut dIn) : ℝ≥0∞))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (card_dcmConfig_pos h).ne')
      (ENNReal.natCast_ne_top _))

@[simp, grind =]
theorem dcmPMF_apply [Fintype V] [DecidableEq V] {dOut dIn : V → ℕ}
    (h : IsGraphicalBiDegree dOut dIn) (ω : DCMConfig dOut dIn) :
    dcmPMF h ω = ((totalEdges dIn).factorial : ℝ≥0∞)⁻¹ := by
  rw [dcmPMF, PMF.ofFintype_apply, card_dcmConfig h]

private def equivFixPointEquiv {α β : Type*} [DecidableEq α] [DecidableEq β] (u : α) (v : β) :
    {ω : α ≃ β // ω u = v} ≃ ({x : α // x ≠ u} ≃ {y : β // y ≠ v}) where
  toFun := fun ⟨ω, hω⟩ ↦
    { toFun := fun ⟨x, hx⟩ ↦ ⟨ω x, fun hy ↦ hx (ω.injective (hy.trans hω.symm))⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨ω.symm y, fun hx ↦ hy (by rw [← hω, ← hx, ω.apply_symm_apply])⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (ω.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (ω.apply_symm_apply y) }
  invFun τ :=
    ⟨{ toFun := fun x ↦ if hx : x = u then v else (τ ⟨x, hx⟩).1
       invFun := fun y ↦ if hy : y = v then u else (τ.symm ⟨y, hy⟩).1
       left_inv := fun x ↦ by
         by_cases hx : x = u
         · subst hx; simp
         · simp [hx, (τ ⟨x, hx⟩).2]
       right_inv := fun y ↦ by
         by_cases hy : y = v
         · subst hy; simp
         · simp [hy, (τ.symm ⟨y, hy⟩).2] },
     by simp⟩
  left_inv := fun ⟨ω, hω⟩ ↦ by
    apply Subtype.ext; ext x
    by_cases hx : x = u
    · subst hx; simp [hω]
    · simp [hx]
  right_inv τ := by
    ext ⟨x, hx⟩; simp [hx]

/-- Under `IsGraphicalBiDegree dOut dIn`, a fixed tail `u` is matched to a fixed head `v` with
uniform probability $1 / m$ where $m = \sum_{x \in V} d^-_x$. -/
theorem dcmProb_apply_eq [Fintype V] [DecidableEq V] {dOut dIn : V → ℕ}
    (h : IsGraphicalBiDegree dOut dIn) (u : OutStub dOut) (v : InStub dIn) :
    dcmProb dOut dIn (fun ω ↦ ω u = v) = 1 / (totalEdges dIn : ℝ) := by
  have hm_pos : 0 < totalEdges dIn := by
    rw [← card_inStub]; exact Fintype.card_pos_iff.mpr ⟨v⟩
  have hcard_u : Fintype.card {x : OutStub dOut // x ≠ u} = totalEdges dIn - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, card_outStub, h.totalEdges_eq]
  have hcard_v : Fintype.card {y : InStub dIn // y ≠ v} = totalEdges dIn - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, card_inStub]
  obtain ⟨e⟩ : Nonempty ({x : OutStub dOut // x ≠ u} ≃ {y : InStub dIn // y ≠ v}) :=
    Fintype.card_eq.mp (hcard_u.trans hcard_v.symm)
  have hfilt : #(Finset.univ.filter (fun ω : DCMConfig dOut dIn ↦ ω u = v)) =
      (totalEdges dIn - 1).factorial := by
    rw [← Fintype.card_subtype, Fintype.card_congr (equivFixPointEquiv u v),
      Fintype.card_congr (Equiv.equivCongr e (Equiv.refl _)), Fintype.card_perm, hcard_v]
  rw [dcmProb_def, hfilt, card_dcmConfig h,
    show totalEdges dIn = (totalEdges dIn - 1) + 1 by omega, Nat.factorial_succ]
  push_cast
  have hfac_ne : ((totalEdges dIn - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hm_ne : ((totalEdges dIn - 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hfac_ne, hm_ne]

end DirectedCM

section EulerianVsNonEulerian

variable {V : Type*} [Fintype V]

/-- On any Eulerian directed multigraph (`∀ x, G.outDeg x = G.inDeg x`) with positive out-degrees,
the degree-proportional distribution `degStationaryDist G.outDeg` is stationary for `G.rwStepMatrix`
even when `G` is not symmetric. -/
theorem isStationaryMeasure_degStationaryDist_of_isEulerian {G : DirectedMultigraph V}
    (heul : G.IsEulerian) (hpos : G.HasPosOutDeg) :
    IsStationaryMeasure G.rwStepMatrix (degStationaryDist G.outDeg) := by
  ext y
  simp only [Matrix.vecMul, dotProduct, degStationaryDist_apply,
    DirectedMultigraph.rwStepMatrix_apply, DirectedMultigraph.rwRate_def]
  have hterm : ∀ x : V,
      (G.outDeg x : ℝ) / (∑ z : V, (G.outDeg z : ℝ)) * ((G.adj x y : ℝ) / (G.outDeg x : ℝ)) =
        (G.adj x y : ℝ) / (∑ z : V, (G.outDeg z : ℝ)) :=
    fun x ↦ div_mul_div_cancel₀' (Nat.cast_ne_zero.mpr (hpos x).ne') _ _
  simp_rw [hterm, ← Finset.sum_div, ← Nat.cast_sum, ← DirectedMultigraph.inDeg_def, ← heul y]

/-- On any strongly connected Eulerian directed multigraph with positive out-degrees,
`G.rwStationaryDist` equals `degStationaryDist G.outDeg`. -/
theorem rwStationaryDist_eq_degStationaryDist_of_isEulerian {G : DirectedMultigraph V}
    (heul : G.IsEulerian) (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) :
    G.rwStationaryDist = degStationaryDist G.outDeg := by
  by_cases hV : Nonempty V
  · obtain ⟨x₀⟩ := hV
    exact (G.eq_rwStationaryDist_of_isStationaryMeasure hconn hpos
      (isStationaryMeasure_degStationaryDist_of_isEulerian heul hpos)
      (isProbDist_degStationaryDist ⟨x₀, hpos x₀⟩)).symm
  · exact funext fun x ↦ (hV ⟨x⟩).elim

/-- **Eulerian DCM determinism**: for any strongly connected realization `ω : DCMConfig d d` with
equal out- and in-degree sequences `dOut = dIn = d` and `∀ x, 0 < d x`, the stationary distribution
`(dcmToMultigraph ω).rwStationaryDist` equals `degStationaryDist d` independently of `ω`. -/
theorem rwStationaryDist_dcmToMultigraph_eulerian {d : V → ℕ} (hd : ∀ x : V, 0 < d x)
    {ω : DCMConfig d d} (hconn : (dcmToMultigraph ω).IsStronglyConnected) :
    (dcmToMultigraph ω).rwStationaryDist = degStationaryDist d := by
  have heul : (dcmToMultigraph ω).IsEulerian := (isEulerian_dcmToMultigraph_iff ω).mpr rfl
  have hpos : (dcmToMultigraph ω).HasPosOutDeg := (hasPosOutDeg_dcmToMultigraph_iff ω).mpr hd
  have hdeg : (dcmToMultigraph ω).outDeg = d := funext (outDeg_dcmToMultigraph ω)
  simpa only [hdeg] using rwStationaryDist_eq_degStationaryDist_of_isEulerian heul hconn hpos

/-- Any two strongly connected realizations of an Eulerian DCM ensemble `DCMConfig d d` with
positive degrees share the exact same random-walk stationary distribution. -/
theorem rwStationaryDist_dcmToMultigraph_eulerian_eq {d : V → ℕ} (hd : ∀ x : V, 0 < d x)
    {ω₁ ω₂ : DCMConfig d d} (hconn₁ : (dcmToMultigraph ω₁).IsStronglyConnected)
    (hconn₂ : (dcmToMultigraph ω₂).IsStronglyConnected) :
    (dcmToMultigraph ω₁).rwStationaryDist = (dcmToMultigraph ω₂).rwStationaryDist :=
  (rwStationaryDist_dcmToMultigraph_eulerian hd hconn₁).trans
    (rwStationaryDist_dcmToMultigraph_eulerian hd hconn₂).symm

end EulerianVsNonEulerian

section NonEulerianWitness

/-- Non-Eulerian out-degree sequence $(2, 2, 3)$ on `Fin 3` with total stub count $7$. -/
def nonEulerianOutDeg : Fin 3 → ℕ := ![2, 2, 3]

/-- Non-Eulerian in-degree sequence $(3, 2, 2)$ on `Fin 3` with total stub count $7$. -/
def nonEulerianInDeg : Fin 3 → ℕ := ![3, 2, 2]

private def outStubEquivFin7 : OutStub nonEulerianOutDeg ≃ Fin 7 where
  toFun
    | ⟨0, ⟨0, _⟩⟩ => 0 | ⟨0, ⟨1, _⟩⟩ => 1 | ⟨1, ⟨0, _⟩⟩ => 2 | ⟨1, ⟨1, _⟩⟩ => 3
    | ⟨2, ⟨0, _⟩⟩ => 4 | ⟨2, ⟨1, _⟩⟩ => 5 | ⟨2, ⟨2, _⟩⟩ => 6
  invFun
    | 0 => ⟨0, ⟨0, by decide⟩⟩ | 1 => ⟨0, ⟨1, by decide⟩⟩
    | 2 => ⟨1, ⟨0, by decide⟩⟩ | 3 => ⟨1, ⟨1, by decide⟩⟩
    | 4 => ⟨2, ⟨0, by decide⟩⟩ | 5 => ⟨2, ⟨1, by decide⟩⟩ | 6 => ⟨2, ⟨2, by decide⟩⟩
  left_inv := fun ⟨x, s⟩ ↦ by fin_cases x <;> fin_cases s <;> rfl
  right_inv := fun i ↦ by fin_cases i <;> rfl

private def inStubEquivFin7 : InStub nonEulerianInDeg ≃ Fin 7 where
  toFun
    | ⟨0, ⟨0, _⟩⟩ => 0 | ⟨0, ⟨1, _⟩⟩ => 1 | ⟨0, ⟨2, _⟩⟩ => 2
    | ⟨1, ⟨0, _⟩⟩ => 3 | ⟨1, ⟨1, _⟩⟩ => 4 | ⟨2, ⟨0, _⟩⟩ => 5 | ⟨2, ⟨1, _⟩⟩ => 6
  invFun
    | 0 => ⟨0, ⟨0, by decide⟩⟩ | 1 => ⟨0, ⟨1, by decide⟩⟩ | 2 => ⟨0, ⟨2, by decide⟩⟩
    | 3 => ⟨1, ⟨0, by decide⟩⟩ | 4 => ⟨1, ⟨1, by decide⟩⟩
    | 5 => ⟨2, ⟨0, by decide⟩⟩ | 6 => ⟨2, ⟨1, by decide⟩⟩
  left_inv := fun ⟨x, s⟩ ↦ by fin_cases x <;> fin_cases s <;> rfl
  right_inv := fun i ↦ by fin_cases i <;> rfl

private def nonEulerianConfig₁ : DCMConfig nonEulerianOutDeg nonEulerianInDeg :=
  outStubEquivFin7.trans <|
    (((Equiv.swap (0 : Fin 7) 3).trans (Equiv.swap 3 5)).trans
      (Equiv.addRight (5 : Fin 7))).trans inStubEquivFin7.symm

private def nonEulerianConfig₂ : DCMConfig nonEulerianOutDeg nonEulerianInDeg :=
  outStubEquivFin7.trans <| (Equiv.addRight (5 : Fin 7)).trans inStubEquivFin7.symm

private theorem adj_nonEulerianConfig₁ :
    (dcmToMultigraph nonEulerianConfig₁).adj = !![0, 1, 1; 1, 0, 1; 2, 1, 0] := by
  ext x y; rw [dcmToMultigraph_adj]; fin_cases x <;> fin_cases y <;> decide

private theorem adj_nonEulerianConfig₂ :
    (dcmToMultigraph nonEulerianConfig₂).adj = !![0, 0, 2; 2, 0, 0; 1, 2, 0] := by
  ext x y; rw [dcmToMultigraph_adj]; fin_cases x <;> fin_cases y <;> decide

private theorem isStronglyConnected_nonEulerianConfig₁ :
    (dcmToMultigraph nonEulerianConfig₁).IsStronglyConnected := fun x y ↦ by
  by_cases hxy : x = y
  · subst hxy; exact Relation.ReflTransGen.refl
  · refine Relation.ReflTransGen.single ?_
    rw [adj_nonEulerianConfig₁]
    fin_cases x <;> fin_cases y <;> simp_all

private theorem isStronglyConnected_nonEulerianConfig₂ :
    (dcmToMultigraph nonEulerianConfig₂).IsStronglyConnected := by
  have h02 : 0 < (dcmToMultigraph nonEulerianConfig₂).adj 0 2 := by
    rw [adj_nonEulerianConfig₂]; decide
  have h20 : 0 < (dcmToMultigraph nonEulerianConfig₂).adj 2 0 := by
    rw [adj_nonEulerianConfig₂]; decide
  have h21 : 0 < (dcmToMultigraph nonEulerianConfig₂).adj 2 1 := by
    rw [adj_nonEulerianConfig₂]; decide
  have h10 : 0 < (dcmToMultigraph nonEulerianConfig₂).adj 1 0 := by
    rw [adj_nonEulerianConfig₂]; decide
  have hx2 : ∀ x : Fin 3, Relation.ReflTransGen
      (fun u v ↦ 0 < (dcmToMultigraph nonEulerianConfig₂).adj u v) x 2 := fun x ↦ by
    fin_cases x
    · exact .single h02
    · exact .tail (.single h10) h02
    · exact .refl
  have h2y : ∀ y : Fin 3, Relation.ReflTransGen
      (fun u v ↦ 0 < (dcmToMultigraph nonEulerianConfig₂).adj u v) 2 y := fun y ↦ by
    fin_cases y
    · exact .single h20
    · exact .single h21
    · exact .refl
  exact fun x y ↦ (hx2 x).trans (h2y y)

private theorem rwStationaryDist_nonEulerianConfig₁ :
    (dcmToMultigraph nonEulerianConfig₁).rwStationaryDist =
      ![(10 : ℝ) / 27, 8 / 27, 9 / 27] := by
  have hpos : (dcmToMultigraph nonEulerianConfig₁).HasPosOutDeg :=
    (hasPosOutDeg_dcmToMultigraph_iff nonEulerianConfig₁).mpr fun x ↦ by
      fin_cases x <;> decide
  symm
  refine (dcmToMultigraph nonEulerianConfig₁).eq_rwStationaryDist_of_isStationaryMeasure
    isStronglyConnected_nonEulerianConfig₁ hpos ?_ ?_
  · ext y
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      DirectedMultigraph.rwStepMatrix_apply, DirectedMultigraph.rwRate_def]
    simp_rw [outDeg_dcmToMultigraph, adj_nonEulerianConfig₁]
    fin_cases y <;> norm_num [nonEulerianOutDeg]
  · refine ⟨fun x ↦ by fin_cases x <;> norm_num, ?_⟩
    rw [Fin.sum_univ_three]; norm_num

private theorem rwStationaryDist_nonEulerianConfig₂ :
    (dcmToMultigraph nonEulerianConfig₂).rwStationaryDist =
      ![(3 : ℝ) / 8, 1 / 4, 3 / 8] := by
  have hpos : (dcmToMultigraph nonEulerianConfig₂).HasPosOutDeg :=
    (hasPosOutDeg_dcmToMultigraph_iff nonEulerianConfig₂).mpr fun x ↦ by
      fin_cases x <;> decide
  symm
  refine (dcmToMultigraph nonEulerianConfig₂).eq_rwStationaryDist_of_isStationaryMeasure
    isStronglyConnected_nonEulerianConfig₂ hpos ?_ ?_
  · ext y
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      DirectedMultigraph.rwStepMatrix_apply, DirectedMultigraph.rwRate_def]
    simp_rw [outDeg_dcmToMultigraph, adj_nonEulerianConfig₂]
    fin_cases y <;> norm_num [nonEulerianOutDeg]
  · refine ⟨fun x ↦ by fin_cases x <;> norm_num, ?_⟩
    rw [Fin.sum_univ_three]; norm_num

/-- **Non-Eulerian realization dependence of $\pi$ and $\pi_\Delta$**: on `Fin 3`, there exists a
non-Eulerian graphical bi-degree sequence `(dOut, dIn)` satisfying the standing minimum-degree floor
`∀ x, 2 ≤ dOut x ∧ 2 ≤ dIn x` and two loopless strongly connected realizations
`ω₁, ω₂ : DCMConfig dOut dIn` whose random walks have distinct stationary distributions
`rwStationaryDist` (`![10/27, 8/27, 9/27]` vs `![3/8, 1/4, 3/8]`) and distinct diagonal stationary
concentrations `diagStationaryMass` (`245/729` vs `11/32`). -/
theorem exists_nonEulerian_dcmConfig_rwStationaryDist_ne :
    ∃ (dOut dIn : Fin 3 → ℕ),
      IsGraphicalBiDegree dOut dIn ∧
      dOut ≠ dIn ∧
      (∀ x : Fin 3, 2 ≤ dOut x ∧ 2 ≤ dIn x) ∧
      ∃ ω₁ ω₂ : DCMConfig dOut dIn,
        (dcmToMultigraph ω₁).IsLoopless ∧
        (dcmToMultigraph ω₂).IsLoopless ∧
        (dcmToMultigraph ω₁).IsStronglyConnected ∧
        (dcmToMultigraph ω₂).IsStronglyConnected ∧
        (dcmToMultigraph ω₁).rwStationaryDist ≠ (dcmToMultigraph ω₂).rwStationaryDist ∧
        (dcmToMultigraph ω₁).diagStationaryMass ≠ (dcmToMultigraph ω₂).diagStationaryMass := by
  refine ⟨nonEulerianOutDeg, nonEulerianInDeg, by rw [isGraphicalBiDegree_iff]; decide,
    fun h ↦ by have := congrFun h 0; norm_num [nonEulerianOutDeg, nonEulerianInDeg] at this,
    fun x ↦ by fin_cases x <;> decide,
    nonEulerianConfig₁, nonEulerianConfig₂,
    (DirectedMultigraph.isLoopless_iff _).mpr fun x ↦ by
      rw [adj_nonEulerianConfig₁]; fin_cases x <;> rfl,
    (DirectedMultigraph.isLoopless_iff _).mpr fun x ↦ by
      rw [adj_nonEulerianConfig₂]; fin_cases x <;> rfl,
    isStronglyConnected_nonEulerianConfig₁,
    isStronglyConnected_nonEulerianConfig₂, ?_, ?_⟩
  · intro heq
    have h0 := congrFun heq 0
    rw [rwStationaryDist_nonEulerianConfig₁, rwStationaryDist_nonEulerianConfig₂] at h0
    norm_num at h0
  · rw [DirectedMultigraph.diagStationaryMass_def, DirectedMultigraph.diagStationaryMass_def,
      rwStationaryDist_nonEulerianConfig₁, rwStationaryDist_nonEulerianConfig₂,
      Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num

end NonEulerianWitness

/-! ### 3. High-Probability Events, Pareto Degree Ensembles, Permutation Coupling, and $d_{\max}$ -/

section WithHighProbability

/-- A sequence of events `E n ⊆ Ω n` holds **with high probability** (`w.h.p.`) with respect to
measures `P n` if `(P n).real (E n) → 1` as `n → ∞`. -/
def WithHighProbability {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (E : ∀ n, Set (Ω n)) : Prop :=
  Tendsto (fun n ↦ (P n).real (E n)) atTop (𝓝 1)

theorem withHighProbability_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (E : ∀ n, Set (Ω n)) :
    WithHighProbability P E = Tendsto (fun n ↦ (P n).real (E n)) atTop (𝓝 1) := rfl

@[simp, grind =]
theorem withHighProbability_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {E : ∀ n, Set (Ω n)} :
    WithHighProbability P E ↔ Tendsto (fun n ↦ (P n).real (E n)) atTop (𝓝 1) := Iff.rfl

/-- Under probability measures `P n`, `Set.univ` holds with high probability. -/
theorem WithHighProbability.univ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} (hP : ∀ᶠ n in atTop, IsProbabilityMeasure (P n)) :
    WithHighProbability P (fun _ ↦ Set.univ) :=
  tendsto_const_nhds.congr' (hP.mono fun n hn ↦ by
    let _ := hn; exact probReal_univ.symm)

/-- Monotonicity of `WithHighProbability` under eventual set inclusion for probability measures. -/
theorem WithHighProbability.mono {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {E₁ E₂ : ∀ n, Set (Ω n)}
    (hP : ∀ᶠ n in atTop, IsProbabilityMeasure (P n))
    (hE₁ : WithHighProbability P E₁) (hsub : ∀ᶠ n in atTop, E₁ n ⊆ E₂ n) :
    WithHighProbability P E₂ :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hE₁ tendsto_const_nhds
    ((hP.and hsub).mono fun n ⟨hn, hs⟩ ↦ by
      let _ := hn; exact measureReal_mono hs)
    (hP.mono fun n hn ↦ by
      let _ := hn; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

/-- For measurable events under probability measures, `WithHighProbability P E` holds iff the
complementary probabilities `(P n).real (E n)ᶜ` converge to `0`. -/
theorem withHighProbability_iff_tendsto_compl_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {E : ∀ n, Set (Ω n)}
    (hP : ∀ᶠ n in atTop, IsProbabilityMeasure (P n))
    (hmeas : ∀ᶠ n in atTop, MeasurableSet (E n)) :
    WithHighProbability P E ↔ Tendsto (fun n ↦ (P n).real (E n)ᶜ) atTop (𝓝 0) := by
  have hcongr : (fun n ↦ (P n).real (E n)ᶜ) =ᶠ[atTop] fun n ↦ 1 - (P n).real (E n) :=
    (hP.and hmeas).mono fun n ⟨hn, hm⟩ ↦ by
      let _ := hn; dsimp only; rw [measureReal_compl hm, probReal_univ]
  rw [tendsto_congr' hcongr, withHighProbability_iff]
  constructor
  · intro h; simpa using tendsto_const_nhds (x := (1 : ℝ)).sub h
  · intro h; simpa [sub_sub_cancel] using tendsto_const_nhds (x := (1 : ℝ)).sub h

/-- Closure of `WithHighProbability` under finite intersection of measurable events. -/
theorem WithHighProbability.inter {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {E₁ E₂ : ∀ n, Set (Ω n)}
    (hP : ∀ᶠ n in atTop, IsProbabilityMeasure (P n))
    (hm₁ : ∀ᶠ n in atTop, MeasurableSet (E₁ n))
    (hm₂ : ∀ᶠ n in atTop, MeasurableSet (E₂ n))
    (h₁ : WithHighProbability P E₁) (h₂ : WithHighProbability P E₂) :
    WithHighProbability P (fun n ↦ E₁ n ∩ E₂ n) := by
  rw [withHighProbability_iff_tendsto_compl_zero hP
    ((hm₁.and hm₂).mono fun _ ⟨h1, h2⟩ ↦ h1.inter h2)]
  have hc₁ := (withHighProbability_iff_tendsto_compl_zero hP hm₁).mp h₁
  have hc₂ := (withHighProbability_iff_tendsto_compl_zero hP hm₂).mp h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hc₁.add hc₂)
    (Eventually.of_forall fun n ↦ measureReal_nonneg)
    (Eventually.of_forall fun n ↦ ?_)
  rw [compl_inter]
  exact measureReal_union_le (E₁ n)ᶜ (E₂ n)ᶜ

end WithHighProbability

section ParetoAndPermutationCoupling

/-- Product Pareto measure $\mathsf{P}_\alpha = \mathrm{Pareto}(x_{\min}, \alpha)^{\otimes n}$
modeling i.i.d. continuous power-law degree sequences on `Fin n`. -/
def paretoSeqMeasure (xMin α : ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ paretoMeasure xMin α)

theorem paretoSeqMeasure_def (xMin α : ℝ) (n : ℕ) :
    paretoSeqMeasure xMin α n = Measure.pi (fun _ : Fin n ↦ paretoMeasure xMin α) := rfl

/-- For `0 < xMin` and `0 < α`, `paretoSeqMeasure xMin α n` is a Borel probability measure on
`Fin n → ℝ`. -/
theorem isProbabilityMeasure_paretoSeqMeasure {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α)
    (n : ℕ) : IsProbabilityMeasure (paretoSeqMeasure xMin α n) := by
  let _ := isProbabilityMeasure_paretoMeasure hxMin hα
  rw [paretoSeqMeasure_def]
  infer_instance

/-- Under `paretoSeqMeasure xMin α n`, each coordinate `d ↦ d i` has marginal law
`paretoMeasure xMin α`. -/
theorem hasLaw_eval_paretoSeqMeasure {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α)
    {n : ℕ} (i : Fin n) :
    HasLaw (fun d : Fin n → ℝ ↦ d i) (paretoMeasure xMin α) (paretoSeqMeasure xMin α n) := by
  let _ := isProbabilityMeasure_paretoMeasure hxMin hα
  exact (measurePreserving_eval (fun _ : Fin n ↦ paretoMeasure xMin α) i).hasLaw

/-- Under `paretoSeqMeasure xMin α n`, the coordinates `fun d ↦ d i` (`i : Fin n`) are mutually
independent. -/
theorem iIndepFun_paretoSeqMeasure {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α) (n : ℕ) :
    iIndepFun (fun (i : Fin n) (d : Fin n → ℝ) ↦ d i) (paretoSeqMeasure xMin α n) := by
  let _ := isProbabilityMeasure_paretoMeasure hxMin hα
  exact iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id

/-- Almost surely under `paretoSeqMeasure xMin α n` (`0 < xMin`, `0 < α`), every coordinate is at
least `xMin`. -/
theorem ae_forall_ge_paretoSeqMeasure {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α) (n : ℕ) :
    ∀ᵐ d ∂paretoSeqMeasure xMin α n, ∀ i : Fin n, xMin ≤ d i := by
  let _ := isProbabilityMeasure_paretoMeasure hxMin hα
  rw [eventually_all]
  intro i
  exact (measurePreserving_eval (fun _ : Fin n ↦ paretoMeasure xMin α) i).quasiMeasurePreserving.ae
    (TauCeti.Probability.ae_paretoMeasure_mem_Ici xMin α)

/-- Coordinatewise floor discretization `i ↦ ⌊d i⌋₊` mapping continuous real degrees to integer
stub counts. -/
def floorDegSeq {n : ℕ} (d : Fin n → ℝ) : Fin n → ℕ :=
  fun i ↦ ⌊d i⌋₊

theorem floorDegSeq_def {n : ℕ} (d : Fin n → ℝ) :
    floorDegSeq d = fun i ↦ ⌊d i⌋₊ := rfl

@[simp, grind =]
theorem floorDegSeq_apply {n : ℕ} (d : Fin n → ℝ) (i : Fin n) :
    floorDegSeq d i = ⌊d i⌋₊ := rfl

@[fun_prop]
theorem measurable_floorDegSeq (n : ℕ) : Measurable (floorDegSeq (n := n)) :=
  measurable_pi_iff.mpr fun i ↦ Nat.measurable_floor.comp (measurable_pi_apply i)

/-- Induced law on integer degree sequences `Fin n → ℕ` obtained by coordinatewise flooring of
`paretoSeqMeasure xMin α n`. -/
def paretoNatSeqMeasure (xMin α : ℝ) (n : ℕ) : Measure (Fin n → ℕ) :=
  (paretoSeqMeasure xMin α n).map floorDegSeq

theorem paretoNatSeqMeasure_def (xMin α : ℝ) (n : ℕ) :
    paretoNatSeqMeasure xMin α n = (paretoSeqMeasure xMin α n).map floorDegSeq := rfl

theorem paretoNatSeqMeasure_eq_pi {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α) (n : ℕ) :
    paretoNatSeqMeasure xMin α n =
      Measure.pi (fun _ : Fin n ↦ (paretoMeasure xMin α).map Nat.floor) := by
  let _ := isProbabilityMeasure_paretoMeasure hxMin hα
  rw [paretoNatSeqMeasure_def, paretoSeqMeasure_def]
  exact (measurePreserving_pi (fun _ : Fin n ↦ paretoMeasure xMin α)
    (fun _ : Fin n ↦ (paretoMeasure xMin α).map Nat.floor)
    fun _ ↦ ⟨Nat.measurable_floor, rfl⟩).map_eq

theorem isProbabilityMeasure_paretoNatSeqMeasure {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α)
    (n : ℕ) : IsProbabilityMeasure (paretoNatSeqMeasure xMin α n) := by
  let _ := isProbabilityMeasure_paretoSeqMeasure hxMin hα n
  exact ⟨by rw [paretoNatSeqMeasure_def,
    Measure.map_apply (measurable_floorDegSeq n) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

/-- Whenever `(k : ℝ) ≤ xMin` (`0 < xMin`, `0 < α`), almost surely under `paretoSeqMeasure xMin α n`
every discretized integer degree `floorDegSeq d i` is at least `k`. -/
theorem ae_forall_le_floorDegSeq {xMin α : ℝ} {k : ℕ} (hxMin : 0 < xMin) (hα : 0 < α)
    (hk : (k : ℝ) ≤ xMin) (n : ℕ) :
    ∀ᵐ d ∂paretoSeqMeasure xMin α n, ∀ i : Fin n, k ≤ floorDegSeq d i :=
  (ae_forall_ge_paretoSeqMeasure hxMin hα n).mono fun _ hd i ↦ Nat.le_floor (hk.trans (hd i))

/-- Permutation-coupled out-degree sequence `d^+_x = d^-_{σ(x)}` used in the $\alpha$-DCM ensemble
to guarantee exact graphicality while preserving the marginal degree distribution. -/
def permOutDeg {V : Type*} (dIn : V → ℕ) (σ : Equiv.Perm V) : V → ℕ :=
  dIn ∘ σ

theorem permOutDeg_def {V : Type*} (dIn : V → ℕ) (σ : Equiv.Perm V) :
    permOutDeg dIn σ = dIn ∘ σ := rfl

@[simp, grind =]
theorem permOutDeg_apply {V : Type*} (dIn : V → ℕ) (σ : Equiv.Perm V) (x : V) :
    permOutDeg dIn σ x = dIn (σ x) := rfl

@[simp]
theorem totalEdges_permOutDeg {V : Type*} [Fintype V] (dIn : V → ℕ) (σ : Equiv.Perm V) :
    totalEdges (permOutDeg dIn σ) = totalEdges dIn :=
  Equiv.sum_comp σ dIn

/-- For every in-degree vector `dIn` and every vertex permutation `σ`, the pair
`(permOutDeg dIn σ, dIn)` satisfies the graphical bi-degree condition `IsGraphicalBiDegree`. -/
theorem isGraphicalBiDegree_permOutDeg {V : Type*} [Fintype V] (dIn : V → ℕ) (σ : Equiv.Perm V) :
    IsGraphicalBiDegree (permOutDeg dIn σ) dIn :=
  Equiv.sum_comp σ dIn

/-- Consequently, `DCMConfig (permOutDeg dIn σ) dIn` is nonempty for every `dIn` and `σ`. -/
theorem nonempty_dcmConfig_permOutDeg {V : Type*} [Finite V] (dIn : V → ℕ) (σ : Equiv.Perm V) :
    Nonempty (DCMConfig (permOutDeg dIn σ) dIn) := by
  let _ := Fintype.ofFinite V
  exact nonempty_dcmConfig_iff.mpr (isGraphicalBiDegree_permOutDeg dIn σ)

/-- Permutation coupling preserves every empirical degree moment:
`empOutMoment (permOutDeg dIn σ) k = empInMoment dIn k`. -/
@[simp]
theorem empOutMoment_permOutDeg {V : Type*} [Fintype V] (dIn : V → ℕ) (σ : Equiv.Perm V) (k : ℕ) :
    empOutMoment (permOutDeg dIn σ) k = empInMoment dIn k := by
  simp only [empOutMoment_def, empInMoment_def, empDegMoment_def, permOutDeg_apply]
  rw [Equiv.sum_comp σ (fun x : V ↦ (dIn x : ℝ) ^ k)]

/-- Permutation coupling preserves the empirical inverse degree moment `empOutInvMoment`. -/
@[simp]
theorem empOutInvMoment_permOutDeg {V : Type*} [Fintype V] (dIn : V → ℕ) (σ : Equiv.Perm V) :
    empOutInvMoment (permOutDeg dIn σ) = empOutInvMoment dIn := by
  simp only [empOutInvMoment_def, permOutDeg_apply]
  rw [Equiv.sum_comp σ (fun x : V ↦ (dIn x : ℝ)⁻¹)]

/-- Permutation coupling preserves any uniform minimum-degree lower bound `m ≤ dIn x`. -/
theorem le_permOutDeg_of_forall_le {V : Type*} {dIn : V → ℕ} {m : ℕ}
    (hm : ∀ x : V, m ≤ dIn x) (σ : Equiv.Perm V) (x : V) :
    m ≤ permOutDeg dIn σ x :=
  hm (σ x)

/-- Any fixed coordinate permutation `d ↦ d ∘ σ` preserves any i.i.d. product measure
`Measure.pi (fun _ : V ↦ μ)`. -/
theorem map_comp_perm_pi {V β : Type*} [Fintype V] [MeasurableSpace β] (μ : Measure β)
    [SigmaFinite μ] (σ : Equiv.Perm V) :
    (Measure.pi fun _ : V ↦ μ).map (fun d : V → β ↦ d ∘ σ) = Measure.pi fun _ : V ↦ μ := by
  have heq : (fun d : V → β ↦ d ∘ σ) =
      (MeasurableEquiv.piCongrLeft (fun _ : V ↦ β) σ.symm : (V → β) → (V → β)) := by
    ext d x
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rw [heq]
  exact Measure.pi_map_piCongrLeft σ.symm (fun _ : V ↦ μ)

private theorem measurable_comp_perm_prod {V β : Type*} [Finite V] [MeasurableSpace β]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)] :
    Measurable (fun p : (V → β) × Equiv.Perm V ↦ p.1 ∘ p.2) := by
  classical
  intro s hs
  have hpre : (fun p : (V → β) × Equiv.Perm V ↦ p.1 ∘ p.2) ⁻¹' s =
      ⋃ σ : Equiv.Perm V, ((fun d : V → β ↦ d ∘ σ) ⁻¹' s) ×ˢ ({σ} : Set (Equiv.Perm V)) := by
    ext ⟨d, τ⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨τ, h, rfl⟩, fun ⟨_, h, hτ⟩ ↦ hτ ▸ h⟩
  rw [hpre]
  refine MeasurableSet.iUnion fun σ ↦ ?_
  have hm : Measurable (fun d : V → β ↦ d ∘ σ) :=
    measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (σ x)
  exact (hm hs).prod (measurableSet_singleton σ)

/-- Under any independent random permutation law `Q` on `Equiv.Perm V` (`[IsProbabilityMeasure Q]`),
permuting an i.i.d. sequence `dIn ~ μ^⊗V` produces `permOutDeg` with the exact same marginal law
`μ^⊗V`. -/
theorem map_comp_perm_prod_eq {β : Type*} [MeasurableSpace β] (μ : Measure β) [SigmaFinite μ]
    {V : Type*} [Fintype V] [MeasurableSpace (Equiv.Perm V)]
    [MeasurableSingletonClass (Equiv.Perm V)] (Q : Measure (Equiv.Perm V))
    [IsProbabilityMeasure Q] :
    ((Measure.pi fun _ : V ↦ μ).prod Q).map (fun p : (V → β) × Equiv.Perm V ↦ p.1 ∘ p.2) =
      Measure.pi fun _ : V ↦ μ := by
  classical
  ext s hs
  rw [Measure.map_apply measurable_comp_perm_prod hs]
  have hpre : (fun p : (V → β) × Equiv.Perm V ↦ p.1 ∘ p.2) ⁻¹' s =
      ⋃ σ : Equiv.Perm V, ((fun d : V → β ↦ d ∘ σ) ⁻¹' s) ×ˢ ({σ} : Set (Equiv.Perm V)) := by
    ext ⟨d, τ⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨τ, h, rfl⟩, fun ⟨_, h, hτ⟩ ↦ hτ ▸ h⟩
  rw [hpre, measure_iUnion]
  · have hterm : ∀ σ : Equiv.Perm V,
        ((Measure.pi fun _ : V ↦ μ).prod Q)
          (((fun d : V → β ↦ d ∘ σ) ⁻¹' s) ×ˢ ({σ} : Set (Equiv.Perm V))) =
        (Measure.pi fun _ : V ↦ μ) s * Q {σ} := fun σ ↦ by
      rw [Measure.prod_prod]
      have hm : Measurable (fun d : V → β ↦ d ∘ σ) :=
        measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (σ x)
      rw [← Measure.map_apply hm hs, map_comp_perm_pi μ σ]
    simp_rw [hterm, ENNReal.tsum_mul_left]
    have hsumQ : (∑' σ : Equiv.Perm V, Q {σ}) = 1 := by
      rw [← measure_iUnion (fun _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun σ ↦ measurableSet_singleton σ),
        show (⋃ σ : Equiv.Perm V, ({σ} : Set (Equiv.Perm V))) = Set.univ by ext; simp,
        measure_univ]
    rw [hsumQ, mul_one]
  · intro σ₁ σ₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨_, τ⟩ h1 h2
    exact hne ((Set.mem_singleton_iff.mp h1.2).symm.trans (Set.mem_singleton_iff.mp h2.2))
  · intro σ
    have hm : Measurable (fun d : V → β ↦ d ∘ σ) :=
      measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (σ x)
    exact (hm hs).prod (measurableSet_singleton σ)

/-- **Marginal preservation of $\alpha$-DCM permutation coupling**: when `dIn` is sampled from
`paretoNatSeqMeasure xMin α n` and `σ` is sampled independently and uniformly from
`Equiv.Perm (Fin n)`, both the in-degree sequence `p.1` and the permutation-coupled out-degree
sequence `permOutDeg p.1 p.2` have the exact law `paretoNatSeqMeasure xMin α n`. -/
theorem map_permOutDeg_prod_uniformOn {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α) (n : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    ((paretoNatSeqMeasure xMin α n).prod
        (uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))).map Prod.fst =
      paretoNatSeqMeasure xMin α n ∧
    ((paretoNatSeqMeasure xMin α n).prod
        (uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))).map
          (fun p : (Fin n → ℕ) × Equiv.Perm (Fin n) ↦ permOutDeg p.1 p.2) =
      paretoNatSeqMeasure xMin α n := by
  let _ := isProbabilityMeasure_paretoMeasure hxMin hα
  let _ := isProbabilityMeasure_paretoNatSeqMeasure hxMin hα n
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))) :=
    isProbabilityMeasure_uniformOn' Set.finite_univ Set.univ_nonempty MeasurableSet.univ
  refine ⟨by simp [Measure.map_fst_prod], ?_⟩
  rw [paretoNatSeqMeasure_eq_pi hxMin hα n]
  have _ : IsProbabilityMeasure ((paretoMeasure xMin α).map Nat.floor) :=
    ⟨by rw [Measure.map_apply Nat.measurable_floor MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  exact map_comp_perm_prod_eq ((paretoMeasure xMin α).map Nat.floor)
    (uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))

end ParetoAndPermutationCoupling

section MaxDegreeFrechet

/-- Maximum coordinate $d_{\max} = \max_{i \in \mathrm{Fin}\,n} d_i$ of `d : Fin n → ℝ` (`0` when
`n = 0`). -/
def maxRealDeg {n : ℕ} (d : Fin n → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then Finset.univ.sup' h d else 0

theorem maxRealDeg_def {n : ℕ} (d : Fin n → ℝ) :
    maxRealDeg d =
      if h : (Finset.univ : Finset (Fin n)).Nonempty then Finset.univ.sup' h d else 0 := rfl

@[simp]
theorem maxRealDeg_zero (d : Fin 0 → ℝ) : maxRealDeg d = 0 := by
  rw [maxRealDeg_def]; split_ifs with h
  · exact Fin.elim0 h.choose
  · rfl

theorem maxRealDeg_eq_sup' {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ) :
    maxRealDeg d = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) d := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  rw [maxRealDeg_def, dite_eq_left hne]

@[simp, grind =]
theorem maxRealDeg_le_iff {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ) (z : ℝ) :
    maxRealDeg d ≤ z ↔ ∀ i : Fin n, d i ≤ z := by
  rw [maxRealDeg_eq_sup' hn, Finset.sup'_le_iff]
  simp

theorem le_maxRealDeg {n : ℕ} (d : Fin n → ℝ) (i : Fin n) : d i ≤ maxRealDeg d := by
  rw [maxRealDeg_eq_sup' i.pos]
  exact Finset.le_sup' d (Finset.mem_univ i)

@[fun_prop]
theorem measurable_maxRealDeg (n : ℕ) : Measurable (maxRealDeg (n := n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (funext maxRealDeg_zero) ▸ measurable_const
  · let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have heq : (maxRealDeg (n := n)) = fun d : Fin n → ℝ ↦ ⨆ i : Fin n, d i := by
      ext d; rw [maxRealDeg_eq_sup' hn, Finset.sup'_univ_eq_ciSup]
    rw [heq]
    exact Measurable.iSup fun i ↦ measurable_pi_apply i

/-- Exact finite-`n` cumulative distribution identity for `maxRealDeg` under
`paretoSeqMeasure xMin α n`: for `n ≥ 1`,
`ℙ(maxRealDeg d ≤ z) = cdf (paretoMeasure xMin α) z ^ n`. -/
theorem measureReal_maxRealDeg_le {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α)
    {n : ℕ} (hn : 0 < n) (z : ℝ) :
    (paretoSeqMeasure xMin α n).real {d : Fin n → ℝ | maxRealDeg d ≤ z} =
      cdf (paretoMeasure xMin α) z ^ n := by
  let _ := isProbabilityMeasure_paretoMeasure hxMin hα
  have hset : {d : Fin n → ℝ | maxRealDeg d ≤ z} =
      Set.univ.pi (fun _ : Fin n ↦ Set.Iic z) := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_true_left,
      maxRealDeg_le_iff hn]
  rw [hset, paretoSeqMeasure_def, Measure.real, Measure.pi_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow, cdf_eq_real, Measure.real]

/-- **Rescaled Pareto maximum convergence to standard Fréchet**: for `0 < xMin`, `0 < α`, and any
`y : ℝ`, the joint tail event `{d : Fin n → ℝ | ∀ i, d i / (xMin * n^{1/α}) ≤ y}` under
`paretoSeqMeasure xMin α n` converges in probability to `cdf (frechetMeasure α) y`. -/
theorem tendsto_paretoSeqMeasure_forall_div_le {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α)
    (y : ℝ) :
    Tendsto (fun n : ℕ ↦ (paretoSeqMeasure xMin α n).real
        {d : Fin n → ℝ | ∀ i : Fin n, d i / (xMin * (n : ℝ) ^ (1 / α)) ≤ y})
      atTop (𝓝 (cdf (frechetMeasure α) y)) := by
  have hdoa := (inMaxDomainOfAttractionAlong_iff.mp
    (inMaxDomainOfAttractionAlong_paretoMeasure hxMin hα)).2.2.2 y
    (continuous_cdf_frechetMeasure hα).continuousAt
  refine hdoa.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hscale_pos : 0 < xMin * (n : ℝ) ^ (1 / α) :=
    mul_pos hxMin (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
  have hset : {d : Fin n → ℝ | ∀ i : Fin n, d i / (xMin * (n : ℝ) ^ (1 / α)) ≤ y} =
      {d : Fin n → ℝ | maxRealDeg d ≤ xMin * (n : ℝ) ^ α⁻¹ * y} := by
    ext d
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, maxRealDeg_le_iff hn]
    refine forall_congr' fun i ↦ ?_
    rw [div_le_iff₀ hscale_pos, one_div, mul_comm y]
  rw [Pi.zero_apply, zero_add, hset, measureReal_maxRealDeg_le hxMin hα hn]

/-- Equivalent `maxRealDeg` form of `tendsto_paretoSeqMeasure_forall_div_le`:
`maxRealDeg d / (xMin * n^{1/α})` converges in cumulative distribution function to
`frechetMeasure α`. -/
theorem tendsto_maxRealDeg_div_mul_rpow {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ (paretoSeqMeasure xMin α n).real
        {d : Fin n → ℝ | maxRealDeg d / (xMin * (n : ℝ) ^ (1 / α)) ≤ y})
      atTop (𝓝 (cdf (frechetMeasure α) y)) := by
  refine (tendsto_paretoSeqMeasure_forall_div_le hxMin hα y).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hscale_pos : 0 < xMin * (n : ℝ) ^ (1 / α) :=
    mul_pos hxMin (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
  congr 1; ext d
  simp only [Set.mem_ofPred_eq, div_le_iff₀ hscale_pos, maxRealDeg_le_iff hn]

/-- **Unscaled $n^{1/\alpha}$ Fréchet limit of $d_{\max}$**: for `0 < xMin`, `0 < α`, and any
`y : ℝ`, `ℙ(d_max / n^{1/α} ≤ y) → cdf (frechetMeasure α) (y / xMin)`, which equals
`exp (-((y / xMin) ^ (-α)))` for `y > 0` and `0` for `y ≤ 0`. -/
theorem tendsto_maxRealDeg_div_rpow {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ (paretoSeqMeasure xMin α n).real
        {d : Fin n → ℝ | maxRealDeg d / (n : ℝ) ^ (1 / α) ≤ y})
      atTop (𝓝 (cdf (frechetMeasure α) (y / xMin))) := by
  refine (tendsto_maxRealDeg_div_mul_rpow hxMin hα (y / xMin)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn_pos : 0 < (n : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hscale_pos : 0 < xMin * (n : ℝ) ^ (1 / α) := mul_pos hxMin hn_pos
  congr 1; ext d
  simp only [Set.mem_ofPred_eq, div_le_iff₀ hscale_pos, div_le_iff₀ hn_pos]
  constructor <;> intro h
  · calc maxRealDeg d ≤ y / xMin * (xMin * (n : ℝ) ^ (1 / α)) := h
      _ = y * (n : ℝ) ^ (1 / α) := by field_simp [hxMin.ne']
  · calc maxRealDeg d ≤ y * (n : ℝ) ^ (1 / α) := h
      _ = y / xMin * (xMin * (n : ℝ) ^ (1 / α)) := by field_simp [hxMin.ne']

/-- Explicit exponential right-tail form of `tendsto_maxRealDeg_div_rpow` for `y > 0`:
`ℙ(d_max / n^{1/α} ≤ y) → exp (-((y / xMin) ^ (-α)))`. -/
theorem tendsto_maxRealDeg_div_rpow_of_pos {xMin α y : ℝ} (hxMin : 0 < xMin) (hα : 0 < α)
    (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦ (paretoSeqMeasure xMin α n).real
        {d : Fin n → ℝ | maxRealDeg d / (n : ℝ) ^ (1 / α) ≤ y})
      atTop (𝓝 (Real.exp (-((y / xMin) ^ (-α))))) := by
  have h := tendsto_maxRealDeg_div_rpow hxMin hα y
  rwa [cdf_frechetMeasure hα, ite_eq_left (div_pos hy hxMin)] at h

/-- At `xMin = 1`, `d_max / n^{1/α}` converges in cumulative distribution function directly to
`frechetMeasure α`. -/
theorem tendsto_maxRealDeg_div_rpow_one {α : ℝ} (hα : 0 < α) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ (paretoSeqMeasure 1 α n).real
        {d : Fin n → ℝ | maxRealDeg d / (n : ℝ) ^ (1 / α) ≤ y})
      atTop (𝓝 (cdf (frechetMeasure α) y)) := by
  simpa [div_one] using tendsto_maxRealDeg_div_rpow zero_lt_one hα y

/-- **Stochastic order $d_{\max} = \Theta_{\mathsf{P}}(n^{1/\alpha})$**: for `0 < xMin`, `0 < α`,
and every `ε > 0`, there exist `0 < c ≤ C` such that eventually
`ℙ(c * n^{1/α} ≤ maxRealDeg d ∧ maxRealDeg d ≤ C * n^{1/α}) ≥ 1 - ε`. -/
theorem exists_pos_eventually_maxRealDeg_mem_Icc {xMin α ε : ℝ} (hxMin : 0 < xMin) (hα : 0 < α)
    (hε : 0 < ε) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      1 - ε ≤ (paretoSeqMeasure xMin α n).real
        {d : Fin n → ℝ | c * (n : ℝ) ^ (1 / α) ≤ maxRealDeg d ∧
          maxRealDeg d ≤ C * (n : ℝ) ^ (1 / α)} := by
  have hlim0 : Tendsto (fun z : ℝ ↦ Real.exp (-(z ^ (-α)))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hα)))
  have hlim_top : Tendsto (fun z : ℝ ↦ Real.exp (-(z ^ (-α)))) atTop (𝓝 1) := by
    rw [show (1 : ℝ) = Real.exp (-0) by simp]
    exact Real.continuous_exp.continuousAt.tendsto.comp (tendsto_rpow_neg_atTop hα).neg
  obtain ⟨z₁, hz₁_pos, hz₁_lt⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and
    (hlim0.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 3)))).exists
  obtain ⟨z₂, hz₂_pos, hz₂_gt⟩ := ((eventually_gt_atTop (max z₁ 1)).and
    (hlim_top.eventually (Ioi_mem_nhds (by linarith : 1 - ε / 3 < 1)))).exists
  let c : ℝ := xMin * z₁
  let C : ℝ := xMin * z₂
  have hc_pos : 0 < c := mul_pos hxMin hz₁_pos
  have hz₂_gt_z₁ : z₁ < z₂ := (le_max_left z₁ 1).trans_lt hz₂_pos
  have hC_pos : 0 < C := mul_pos hxMin (hz₁_pos.trans hz₂_gt_z₁)
  have hc_lt_C : c < C := mul_lt_mul_of_pos_left hz₂_gt_z₁ hxMin
  have hlim_c : Tendsto (fun n : ℕ ↦ (paretoSeqMeasure xMin α n).real
      {d : Fin n → ℝ | maxRealDeg d / (n : ℝ) ^ (1 / α) ≤ c})
      atTop (𝓝 (Real.exp (-(z₁ ^ (-α))))) := by
    simpa [c, mul_div_cancel_left₀ z₁ hxMin.ne'] using
      tendsto_maxRealDeg_div_rpow_of_pos hxMin hα hc_pos
  have hlim_C : Tendsto (fun n : ℕ ↦ (paretoSeqMeasure xMin α n).real
      {d : Fin n → ℝ | maxRealDeg d / (n : ℝ) ^ (1 / α) ≤ C})
      atTop (𝓝 (Real.exp (-(z₂ ^ (-α))))) := by
    simpa [C, mul_div_cancel_left₀ z₂ hxMin.ne'] using
      tendsto_maxRealDeg_div_rpow_of_pos hxMin hα hC_pos
  have hdiff := hlim_C.sub hlim_c
  refine ⟨c, hc_pos, C, hC_pos, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    hdiff.eventually (Ioi_mem_nhds (by linarith : 1 - ε < Real.exp (-(z₂ ^ (-α))) -
      Real.exp (-(z₁ ^ (-α)))))] with n hn hgt
  let _ := isProbabilityMeasure_paretoSeqMeasure hxMin hα n
  set s := (n : ℝ) ^ (1 / α)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  let A : Set (Fin n → ℝ) := {d | maxRealDeg d / s ≤ c}
  let B : Set (Fin n → ℝ) := {d | maxRealDeg d / s ≤ C}
  have hAB : A ⊆ B := fun d hd ↦ le_trans hd hc_lt_C.le
  have hmA : MeasurableSet A :=
    measurableSet_le ((measurable_maxRealDeg n).div_const s) measurable_const
  have hsub : B \ A ⊆ {d : Fin n → ℝ | c * s ≤ maxRealDeg d ∧ maxRealDeg d ≤ C * s} := by
    intro d ⟨hdB, hdA⟩
    have hc_lt : c < maxRealDeg d / s := not_le.mp hdA
    exact ⟨((lt_div_iff₀ hs_pos).mp hc_lt).le, (div_le_iff₀ hs_pos).mp hdB⟩
  have hsdiff : (paretoSeqMeasure xMin α n).real B - (paretoSeqMeasure xMin α n).real A =
      (paretoSeqMeasure xMin α n).real (B \ A) :=
    (measureReal_sdiff hAB hmA).symm
  exact hgt.le.trans ((le_of_eq hsdiff).trans (measureReal_mono hsub))

end MaxDegreeFrechet

end Papers.arxiv_2506_12169
