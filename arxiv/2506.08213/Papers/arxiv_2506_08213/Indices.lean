module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Artem Kornosov, "Degree
   Sequence of Albertson and σ-Indices on Trees of Order n ≥ 3", arXiv:2506.08213,
   https://arxiv.org/abs/2506.08213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MultiStar
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import PaperLib.Combinatorics.TopologicalIndex.Irregularity
public import PaperLib.Combinatorics.TopologicalIndex.PowerIrregularity

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

/-!
# Degree-Based Topological Irregularity Indices on Finite Simple Graphs

Core definitions and structural identities for the degree-based graph irregularity invariants
studied in Section 1 of Hamoud and Kornosov (`arXiv:2506.08213v3`):
the Albertson irregularity index $\mathrm{irr}(G)$, the $\sigma$-irregularity index
$\sigma(G)$, the first and second Zagreb indices $M_1(G)$ and $M_2(G)$ (reusing
`SimpleGraph.firstZagrebIndex` and `SimpleGraph.secondZagrebIndex`), the total irregularity
$\mathrm{irr}_T(G)$, the modified total $\sigma$-index $\sigma_t(G)$, and the
Collatz--Sinogowitz spectral irregularity $\lambda_1(G) - \bar{d}(G)$ (via
`SimpleGraph.adjSpectralRadius`, `SimpleGraph.avgDegree`, and `SimpleGraph.averageDegree`),
together with exact coercion
bridges to canonical `SimpleGraph.albertsonIrregularity`, `SimpleGraph.sigmaIrregularity`,
`SimpleGraph.sigmaTotalIrregularity`, and `SimpleGraph.sigmaTotalPowerIrregularity`.

## Main declarations

- **Edge weights and graph indices**:
  `Papers.arxiv_2506_08213.edgeImbalance`, `Papers.arxiv_2506_08213.albertsonIndex`,
  `Papers.arxiv_2506_08213.coe_albertsonIndex_eq`,
  `Papers.arxiv_2506_08213.edgeSqImbalance`, `Papers.arxiv_2506_08213.sigmaIndex`,
  `Papers.arxiv_2506_08213.coe_sigmaIndex_eq`,
  `Papers.arxiv_2506_08213.edgeDegreeProd`,
  `Papers.arxiv_2506_08213.coe_sum_edgeDegreeProd_eq_secondZagrebIndex`,
  `Papers.arxiv_2506_08213.totalIrregularity`,
  `Papers.arxiv_2506_08213.coe_totalIrregularity_eq`,
  `Papers.arxiv_2506_08213.totalSigmaIndex`,
  `Papers.arxiv_2506_08213.coe_totalSigmaIndex_eq`,
  `Papers.arxiv_2506_08213.collatzSinogowitzIrregularity`,
  `Papers.arxiv_2506_08213.collatzSinogowitzIrregularity_eq_adjEigenvalues_zero_sub`,
  `Papers.arxiv_2506_08213.avgDegree_eq_averageDegree`,
  `Papers.arxiv_2506_08213.collatzSinogowitzIrregularity_eq_sub_averageDegree`.
- **Dart and neighbor-sum identities**:
  `Papers.arxiv_2506_08213.two_mul_sum_edgeFinset_sym2`,
  `Papers.arxiv_2506_08213.sum_neighborFinset_comm`,
  `Papers.arxiv_2506_08213.two_mul_albertsonIndex`,
  `Papers.arxiv_2506_08213.two_mul_sigmaIndex`,
  `Papers.arxiv_2506_08213.two_mul_secondZagrebIndex`,
  `Papers.arxiv_2506_08213.sigmaIndex_add_two_mul_secondZagrebIndex`,
  `Papers.arxiv_2506_08213.sigmaIrregularity_add_two_mul_secondZagrebIndex`,
  `Papers.arxiv_2506_08213.two_mul_totalIrregularity`,
  `Papers.arxiv_2506_08213.two_mul_totalSigmaIndex`,
  `Papers.arxiv_2506_08213.albertsonIndex_le_sigmaIndex`,
  `Papers.arxiv_2506_08213.sigmaIndex_le_totalSigmaIndex`.
- **Isomorphism invariance and regular/extremal graph evaluations**:
  `Papers.arxiv_2506_08213.Iso.albertsonIndex_eq`,
  `Papers.arxiv_2506_08213.Iso.sigmaIndex_eq`,
  `Papers.arxiv_2506_08213.Iso.totalIrregularity_eq`,
  `Papers.arxiv_2506_08213.Iso.totalSigmaIndex_eq`,
  `Papers.arxiv_2506_08213.Iso.collatzSinogowitzIrregularity_eq`,
  `Papers.arxiv_2506_08213.albertsonIndex_eq_zero_of_isRegularOfDegree`,
  `Papers.arxiv_2506_08213.sigmaIndex_eq_zero_of_isRegularOfDegree`,
  `Papers.arxiv_2506_08213.albertsonIndex_bot`, `Papers.arxiv_2506_08213.sigmaIndex_bot`,
  `Papers.arxiv_2506_08213.albertsonIndex_top`, `Papers.arxiv_2506_08213.sigmaIndex_top`.

## Source correspondence

Corresponds to Section 1 (`\section{Introduction}`) and Section 2 (`\section{Preliminaries}`)
of `main.tex` (`arXiv:2506.08213v3`):
- Edge imbalance $\mathrm{imb}(uv) = \lvert d_u - d_v \rvert$ and Albertson irregularity
  $\mathrm{irr}(G) = \sum_{uv \in E(G)} \lvert d_u(G) - d_v(G) \rvert$:
  `edgeImbalance`, `albertsonIndex`, `SimpleGraph.albertsonIrregularity`.
- First and second Zagreb indices $M_1(G) = \sum_{v \in V} d_v^2$ and
  $M_2(G) = \sum_{uv \in E(G)} d_u(G) d_v(G)$: `SimpleGraph.firstZagrebIndex`
  (`firstZagrebIndex_eq_sum_degree_sq`), `SimpleGraph.secondZagrebIndex`.
- Total irregularity
  $\mathrm{irr}_T(G) = \sum_{\{u, v\} \subseteq V} \lvert d_u - d_v \rvert$:
  `totalIrregularity`, `SimpleGraph.sigmaTotalPowerIrregularity 1`.
- Sigma irregularity $\sigma(G) = \sum_{uv \in E(G)} (d_u(G) - d_v(G))^2$ and modified total
  sigma index $\sigma_t(G) = \frac{1}{2} \sum_{(u, v) \in V^2} (d_u - d_v)^2$:
  `sigmaIndex`, `SimpleGraph.sigmaIrregularity`, `totalSigmaIndex`,
  `SimpleGraph.sigmaTotalIrregularity`.
- Spectral irregularity $\lambda_1(G) - \bar{d}(G)$:
  `collatzSinogowitzIrregularity`.

## Formalization notes

None in this module; see `Papers/arxiv_2506_08213/Errata.lean` and
`Papers/arxiv_2506_08213/README.md` (`## Formalization Notes`) for downstream source
discrepancies.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2506_08213

/-! ### 1. Definitions of Degree-Based Topological Indices -/

section Definitions

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The edge imbalance $\lvert \deg_G(u) - \deg_G(v) \rvert$ of an unordered pair `e : Sym2 V`
in a finite simple graph `G`. -/
@[expose] def edgeImbalance (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u v ↦ (G.degree u - G.degree v) + (G.degree v - G.degree u),
    fun _ _ ↦ Nat.add_comm _ _⟩ e

lemma edgeImbalance_def (e : Sym2 V) :
    edgeImbalance G e =
      Sym2.lift ⟨fun u v ↦ (G.degree u - G.degree v) + (G.degree v - G.degree u),
        fun _ _ ↦ Nat.add_comm _ _⟩ e := rfl

@[simp, grind =]
lemma edgeImbalance_mk (u v : V) :
    edgeImbalance G s(u, v) = (G.degree u - G.degree v) + (G.degree v - G.degree u) := rfl

lemma edgeImbalance_mk_eq_natAbs (u v : V) :
    edgeImbalance G s(u, v) = Int.natAbs ((G.degree u : ℤ) - (G.degree v : ℤ)) := by
  dsimp only [edgeImbalance_mk]
  omega

/-- The Albertson irregularity index
$\mathrm{irr}(G) = \sum_{uv \in E(G)} \lvert \deg_G(u) - \deg_G(v) \rvert$ of a finite
simple graph `G`. -/
@[expose] def albertsonIndex : ℕ :=
  ∑ e ∈ G.edgeFinset, edgeImbalance G e

lemma albertsonIndex_def :
    albertsonIndex G = ∑ e ∈ G.edgeFinset, edgeImbalance G e := rfl

/-- The squared degree difference $(\deg_G(u) - \deg_G(v))^2$ of an unordered pair `e : Sym2 V`
in a finite simple graph `G`. -/
@[expose] def edgeSqImbalance (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u v ↦ ((G.degree u - G.degree v) + (G.degree v - G.degree u)) ^ 2,
    fun _ _ ↦ by dsimp only; rw [Nat.add_comm]⟩ e

lemma edgeSqImbalance_def (e : Sym2 V) :
    edgeSqImbalance G e =
      Sym2.lift ⟨fun u v ↦ ((G.degree u - G.degree v) + (G.degree v - G.degree u)) ^ 2,
        fun _ _ ↦ by dsimp only; rw [Nat.add_comm]⟩ e := rfl

@[simp, grind =]
lemma edgeSqImbalance_mk (u v : V) :
    edgeSqImbalance G s(u, v) =
      ((G.degree u - G.degree v) + (G.degree v - G.degree u)) ^ 2 := rfl

lemma coe_edgeSqImbalance_mk (u v : V) :
    (edgeSqImbalance G s(u, v) : ℤ) = ((G.degree u : ℤ) - (G.degree v : ℤ)) ^ 2 := by
  dsimp only [edgeSqImbalance_mk]
  by_cases h : G.degree v ≤ G.degree u
  · have h1 : G.degree v - G.degree u = 0 := Nat.sub_eq_zero_of_le h
    rw [h1, add_zero, Nat.cast_pow, Nat.cast_sub h]
  · have h' : G.degree u ≤ G.degree v := Nat.le_of_not_ge h
    have h1 : G.degree u - G.degree v = 0 := Nat.sub_eq_zero_of_le h'
    rw [h1, zero_add, Nat.cast_pow, Nat.cast_sub h']
    ring

/-- The $\sigma$-irregularity index
$\sigma(G) = \sum_{uv \in E(G)} (\deg_G(u) - \deg_G(v))^2$ of a finite simple graph `G`. -/
@[expose] def sigmaIndex : ℕ :=
  ∑ e ∈ G.edgeFinset, edgeSqImbalance G e

lemma sigmaIndex_def :
    sigmaIndex G = ∑ e ∈ G.edgeFinset, edgeSqImbalance G e := rfl

/-- The natural-number endpoint degree product $\deg_G(u)\deg_G(v)$ of an unordered pair
`e : Sym2 V` in a finite simple graph `G`. -/
@[expose] def edgeDegreeProd (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u v ↦ G.degree u * G.degree v, fun _ _ ↦ mul_comm _ _⟩ e

lemma edgeDegreeProd_def (e : Sym2 V) :
    edgeDegreeProd G e =
      Sym2.lift ⟨fun u v ↦ G.degree u * G.degree v, fun _ _ ↦ mul_comm _ _⟩ e := rfl

@[simp, grind =]
lemma edgeDegreeProd_mk (u v : V) :
    edgeDegreeProd G s(u, v) = G.degree u * G.degree v := rfl

/-- Coercion bridge between the natural-number edge degree-product sum and the canonical
`SimpleGraph.secondZagrebIndex : ℝ`. -/
lemma coe_sum_edgeDegreeProd_eq_secondZagrebIndex :
    ((∑ e ∈ G.edgeFinset, edgeDegreeProd G e : ℕ) : ℝ) = G.secondZagrebIndex := by
  rw [secondZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
  push_cast
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v => simp [edgeDegreeProd_mk]

/-- The total irregularity
$\mathrm{irr}_T(G) = \sum_{\{u, v\} \subseteq V} \lvert \deg_G(u) - \deg_G(v) \rvert$,
defined as half the ordered-pair sum over `V × V` (which is always even). -/
@[expose] def totalIrregularity : ℕ :=
  (∑ u : V, ∑ v : V, ((G.degree u - G.degree v) + (G.degree v - G.degree u))) / 2

lemma totalIrregularity_def :
    totalIrregularity G =
      (∑ u : V, ∑ v : V, ((G.degree u - G.degree v) + (G.degree v - G.degree u))) / 2 := rfl

/-- The modified total $\sigma$-index
$\sigma_t(G) = \frac{1}{2} \sum_{(u, v) \in V^2} (\deg_G(u) - \deg_G(v))^2$, defined as half
the ordered-pair sum over `V × V` (which is always even). -/
@[expose] def totalSigmaIndex : ℕ :=
  (∑ u : V, ∑ v : V, ((G.degree u - G.degree v) + (G.degree v - G.degree u)) ^ 2) / 2

lemma totalSigmaIndex_def :
    totalSigmaIndex G =
      (∑ u : V, ∑ v : V, ((G.degree u - G.degree v) + (G.degree v - G.degree u)) ^ 2) / 2 := rfl

/-- The Collatz--Sinogowitz spectral irregularity $\lambda_1(G) - \bar{d}(G)$ of a finite
simple graph `G`, reusing canonical `SimpleGraph.adjSpectralRadius` and
`SimpleGraph.avgDegree`. -/
@[expose] noncomputable def collatzSinogowitzIrregularity : ℝ :=
  G.adjSpectralRadius - G.avgDegree

lemma collatzSinogowitzIrregularity_def :
    collatzSinogowitzIrregularity G = G.adjSpectralRadius - G.avgDegree := rfl

lemma collatzSinogowitzIrregularity_eq_adjEigenvalues_zero_sub
    [DecidableEq V] [Nonempty V] :
    collatzSinogowitzIrregularity G = G.adjEigenvalues ⟨0, Fintype.card_pos⟩ - G.avgDegree := by
  rw [collatzSinogowitzIrregularity_def, adjSpectralRadius_eq_adjEigenvalues_zero]

/-- Bridge between the vertex-degree-sum average degree `SimpleGraph.avgDegree` and the
canonical edge-count average degree `SimpleGraph.averageDegree`. -/
theorem avgDegree_eq_averageDegree : G.avgDegree = G.averageDegree := by
  rw [avgDegree_def, averageDegree_eq_sum_degrees_div]

/-- Equivalent form of `collatzSinogowitzIrregularity` in terms of canonical
`SimpleGraph.averageDegree`. -/
theorem collatzSinogowitzIrregularity_eq_sub_averageDegree :
    collatzSinogowitzIrregularity G = G.adjSpectralRadius - G.averageDegree := by
  rw [collatzSinogowitzIrregularity_def, avgDegree_eq_averageDegree]

end Definitions

/-! ### 2. Dart-Sum and Neighbor-Sum Identities -/

section DartSums

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Double-counting edge weights via darts: for any symmetric weight `w : V → V → ℕ`, twice the
sum of `Sym2.lift ⟨w, hw⟩` over `G.edgeFinset` equals the sum over all vertices `u` and neighbors
`v ∈ G.neighborFinset u` of `w u v`. -/
theorem two_mul_sum_edgeFinset_sym2 (w : V → V → ℕ) (hw : ∀ u v, w u v = w v u) :
    2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, w u v := by
  classical
  have hdart_edge : ∑ d : G.Dart, Sym2.lift ⟨w, hw⟩ d.edge =
      2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.edge) (t := G.edgeFinset)
      (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hconst : ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e),
        Sym2.lift ⟨w, hw⟩ d.edge =
        ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), Sym2.lift ⟨w, hw⟩ e :=
      Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
    rw [hconst, Finset.sum_const, G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he), smul_eq_mul]
  have hdart_fst : ∑ d : G.Dart, Sym2.lift ⟨w, hw⟩ d.edge =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, w u v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.toProd.1) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [G.dart_fst_fiber u, Finset.sum_image (fun a _ b _ h ↦ G.dartOfNeighborSet_injective u h)]
    refine Finset.sum_bij (fun (x : G.neighborSet u) _ ↦ (x : V))
      (fun x _ ↦ (mem_neighborFinset G u x).mpr x.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, (mem_neighborFinset G u v).mp hv⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  exact hdart_edge.symm.trans hdart_fst

/-- Symmetry of ordered neighbor summation in a simple graph. -/
theorem sum_neighborFinset_comm (f : V → V → ℕ) :
    ∑ u : V, ∑ v ∈ G.neighborFinset u, f u v =
      ∑ v : V, ∑ u ∈ G.neighborFinset v, f u v := by
  classical
  have hrew : ∀ u : V, ∑ v ∈ G.neighborFinset u, f u v =
      ∑ v : V, if G.Adj u v then f u v else 0 := by
    intro u
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (s₁ := G.neighborFinset u)
      (s₂ := Finset.univ.filter (fun v ↦ G.Adj u v)) ?_ fun _ _ ↦ rfl
    ext v
    simp [mem_neighborFinset]
  have hrew2 : ∀ v : V, ∑ u ∈ G.neighborFinset v, f u v =
      ∑ u : V, if G.Adj u v then f u v else 0 := by
    intro v
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (s₁ := G.neighborFinset v)
      (s₂ := Finset.univ.filter (fun u ↦ G.Adj u v)) ?_ fun _ _ ↦ rfl
    ext u
    simp [mem_neighborFinset, adj_comm]
  simp_rw [hrew, hrew2]
  exact Finset.sum_comm

/-- Twice the Albertson index equals the ordered neighbor sum of degree imbalances. -/
theorem two_mul_albertsonIndex :
    2 * albertsonIndex G =
      ∑ u : V, ∑ v ∈ G.neighborFinset u,
        ((G.degree u - G.degree v) + (G.degree v - G.degree u)) :=
  two_mul_sum_edgeFinset_sym2 G _ (fun _ _ ↦ Nat.add_comm _ _)

/-- Twice the $\sigma$-index equals the ordered neighbor sum of squared degree imbalances. -/
theorem two_mul_sigmaIndex :
    2 * sigmaIndex G =
      ∑ u : V, ∑ v ∈ G.neighborFinset u,
        ((G.degree u - G.degree v) + (G.degree v - G.degree u)) ^ 2 :=
  two_mul_sum_edgeFinset_sym2 G _ (fun _ _ ↦ by rw [Nat.add_comm])

/-- Twice the canonical second Zagreb index equals the ordered neighbor sum of degree products. -/
theorem two_mul_secondZagrebIndex :
    2 * G.secondZagrebIndex =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, (G.degree u : ℝ) * (G.degree v : ℝ) := by
  rw [← coe_sum_edgeDegreeProd_eq_secondZagrebIndex]
  have h2 : 2 * ∑ e ∈ G.edgeFinset, edgeDegreeProd G e =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree u * G.degree v :=
    two_mul_sum_edgeFinset_sym2 G _ (fun _ _ ↦ mul_comm _ _)
  exact_mod_cast h2

/-- Fundamental identity relating the $\sigma$-index, canonical second Zagreb index, and cubed
degrees: $\sigma(G) + 2 M_2(G) = \sum_{v \in V} \deg_G(v)^3$. -/
theorem sigmaIndex_add_two_mul_secondZagrebIndex :
    (sigmaIndex G : ℝ) + 2 * G.secondZagrebIndex = ∑ v : V, (G.degree v : ℝ) ^ 3 := by
  have h2nat : 2 * (sigmaIndex G + 2 * ∑ e ∈ G.edgeFinset, edgeDegreeProd G e) =
      2 * ∑ v : V, G.degree v ^ 3 := by
    have h2s := two_mul_sum_edgeFinset_sym2 G (fun u v ↦ G.degree u * G.degree v)
      (fun _ _ ↦ mul_comm _ _)
    rw [Nat.mul_add, two_mul_sigmaIndex, ← mul_assoc, mul_comm 2 2, mul_assoc,
      show (∑ e ∈ G.edgeFinset, edgeDegreeProd G e) =
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ G.degree u * G.degree v,
          fun _ _ ↦ mul_comm _ _⟩ e from rfl,
      h2s, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hvertex : ∑ u : V,
        ((∑ v ∈ G.neighborFinset u, ((G.degree u - G.degree v) + (G.degree v - G.degree u)) ^ 2) +
          2 * ∑ v ∈ G.neighborFinset u, G.degree u * G.degree v) =
        ∑ u : V, ∑ v ∈ G.neighborFinset u, (G.degree u ^ 2 + G.degree v ^ 2) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      zify
      have h1 := coe_edgeSqImbalance_mk G u v
      dsimp only [edgeSqImbalance_mk] at h1
      rw [← Nat.cast_add, ← Nat.cast_pow, h1]
      ring
    rw [hvertex]
    have hsplit : ∑ u : V, ∑ v ∈ G.neighborFinset u, (G.degree u ^ 2 + G.degree v ^ 2) =
        (∑ u : V, ∑ _v ∈ G.neighborFinset u, G.degree u ^ 2) +
          (∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v ^ 2) := by
      simp_rw [Finset.sum_add_distrib]
    rw [hsplit]
    have hfirst : ∑ u : V, ∑ _v ∈ G.neighborFinset u, G.degree u ^ 2 = ∑ u : V, G.degree u ^ 3 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul]
      ring
    have hsecond : ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v ^ 2 = ∑ v : V, G.degree v ^ 3 := by
      rw [sum_neighborFinset_comm G (fun _ v ↦ G.degree v ^ 2)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul]
      ring
    rw [hfirst, hsecond, ← two_mul]
  have hnat : sigmaIndex G + 2 * ∑ e ∈ G.edgeFinset, edgeDegreeProd G e =
      ∑ v : V, G.degree v ^ 3 := by omega
  rw [← coe_sum_edgeDegreeProd_eq_secondZagrebIndex]
  exact_mod_cast hnat

private lemma even_sum_symm_zero_diag (f : V → V → ℕ) (hsymm : ∀ u v, f u v = f v u)
    (hdiag : ∀ u, f u u = 0) :
    Even (∑ u : V, ∑ v : V, f u v) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let P : Finset (V × V) := Finset.univ ×ˢ Finset.univ
  let L : Finset (V × V) := P.filter (fun p ↦ (e p.1).1 < (e p.2).1)
  let U : Finset (V × V) := P.filter (fun p ↦ (e p.2).1 < (e p.1).1)
  let D : Finset (V × V) := P.filter (fun p ↦ (e p.1).1 = (e p.2).1)
  have hsumP : ∑ u : V, ∑ v : V, f u v = ∑ p ∈ P, f p.1 p.2 := by
    rw [Finset.sum_product]
  have hLU_disj : Disjoint L U := Finset.disjoint_left.mpr fun p hL hU ↦ by
    simp only [L, U, Finset.mem_filter] at hL hU
    omega
  have hLUD_disj : Disjoint (L ∪ U) D := Finset.disjoint_left.mpr fun p hLU hD ↦ by
    simp only [Finset.mem_union] at hLU
    simp only [L, U, D, Finset.mem_filter] at hLU hD
    rcases hLU with hL | hU <;> omega
  have hpart : (L ∪ U) ∪ D = P := by
    ext p
    simp only [Finset.mem_union]
    simp only [L, U, D, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self]
    constructor
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    · intro hp
      rcases lt_trichotomy (e p.1).1 (e p.2).1 with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨hp, h1⟩)
      · exact Or.inr ⟨hp, h2⟩
      · exact Or.inl (Or.inr ⟨hp, h3⟩)
  have hD_zero : ∑ p ∈ D, f p.1 p.2 = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [D, Finset.mem_filter] at hp
    have heq : p.1 = p.2 := e.injective (Fin.ext hp.2)
    rw [heq, hdiag]
  have hLU_eq : ∑ p ∈ U, f p.1 p.2 = ∑ p ∈ L, f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [U, L, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_self, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [U, L, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_self, true_and] at hp ⊢
      exact hp
    · intro p _
      exact hsymm p.1 p.2
  rw [hsumP, ← hpart, Finset.sum_union hLUD_disj, Finset.sum_union hLU_disj, hLU_eq, hD_zero,
    add_zero, ← two_mul]
  exact even_two_mul _

/-- Twice the total irregularity equals the ordered-pair degree-difference sum. -/
theorem two_mul_totalIrregularity :
    2 * totalIrregularity G =
      ∑ u : V, ∑ v : V, ((G.degree u - G.degree v) + (G.degree v - G.degree u)) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp
    (even_sum_symm_zero_diag _ (fun _ _ ↦ Nat.add_comm _ _) (fun _ ↦ by simp)))

/-- Twice the modified total $\sigma$-index equals the ordered-pair squared degree-difference
sum. -/
theorem two_mul_totalSigmaIndex :
    2 * totalSigmaIndex G =
      ∑ u : V, ∑ v : V, ((G.degree u - G.degree v) + (G.degree v - G.degree u)) ^ 2 :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp
    (even_sum_symm_zero_diag _ (fun _ _ ↦ by rw [Nat.add_comm]) (fun _ ↦ by simp)))

/-- Coercion bridge between the natural-number Albertson index `albertsonIndex G` and canonical
`SimpleGraph.albertsonIrregularity G : ℝ`. -/
@[simp, norm_cast]
theorem coe_albertsonIndex_eq :
    (albertsonIndex G : ℝ) = G.albertsonIrregularity := by
  rw [albertsonIndex_def, G.albertsonIrregularity_eq_sum_edgeFinset]
  push_cast
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeImbalance_mk]
    simp only [Sym2.lift_mk]
    rcases le_total (G.degree u) (G.degree v) with h | h
    · have h0 : G.degree u - G.degree v = 0 := Nat.sub_eq_zero_of_le h
      rw [h0, zero_add, Nat.cast_sub h, abs_of_nonpos] <;>
        [ring; exact sub_nonpos.mpr (Nat.cast_le.mpr h)]
    · have h0 : G.degree v - G.degree u = 0 := Nat.sub_eq_zero_of_le h
      rw [h0, add_zero, Nat.cast_sub h, abs_of_nonneg]
      exact sub_nonneg.mpr (Nat.cast_le.mpr h)

/-- Coercion bridge between the natural-number $\sigma$-index `sigmaIndex G` and canonical
`SimpleGraph.sigmaIrregularity G : ℝ`. -/
@[simp, norm_cast]
theorem coe_sigmaIndex_eq :
    (sigmaIndex G : ℝ) = G.sigmaIrregularity := by
  rw [sigmaIndex_def, G.sigmaIrregularity_eq_sum_edgeFinset]
  push_cast
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have h1 := congrArg (Int.cast (R := ℝ)) (coe_edgeSqImbalance_mk G u v)
    simpa using h1

/-- Canonical `SimpleGraph.sigmaIrregularity` counterpart of
`sigmaIndex_add_two_mul_secondZagrebIndex`:
$\sigma(G) + 2 M_2(G) = \sum_{v \in V} \deg_G(v)^3$. -/
theorem sigmaIrregularity_add_two_mul_secondZagrebIndex :
    G.sigmaIrregularity + 2 * G.secondZagrebIndex = ∑ v : V, (G.degree v : ℝ) ^ 3 := by
  rw [← coe_sigmaIndex_eq G]
  exact sigmaIndex_add_two_mul_secondZagrebIndex G

/-- Coercion bridge between the natural-number total irregularity `totalIrregularity G` and
canonical `SimpleGraph.sigmaTotalPowerIrregularity 1 G : ℝ`. -/
@[simp, norm_cast]
theorem coe_totalIrregularity_eq :
    (totalIrregularity G : ℝ) = G.sigmaTotalPowerIrregularity 1 := by
  have h1 : (2 : ℝ) * (totalIrregularity G : ℝ) =
      ∑ u : V, ∑ v : V, |(G.degree u : ℝ) - (G.degree v : ℝ)| ^ (1 : ℝ) := by
    have hnat : ((2 * totalIrregularity G : ℕ) : ℝ) =
        ((∑ u : V, ∑ v : V,
          ((G.degree u - G.degree v) + (G.degree v - G.degree u)) : ℕ) : ℝ) :=
      congrArg Nat.cast (two_mul_totalIrregularity G)
    push_cast at hnat ⊢
    rw [hnat]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Real.rpow_one]
    rcases le_total (G.degree u) (G.degree v) with h | h
    · have h0 : G.degree u - G.degree v = 0 := Nat.sub_eq_zero_of_le h
      rw [h0, Nat.cast_zero, zero_add, Nat.cast_sub h, abs_of_nonpos] <;>
        [ring; exact sub_nonpos.mpr (Nat.cast_le.mpr h)]
    · have h0 : G.degree v - G.degree u = 0 := Nat.sub_eq_zero_of_le h
      rw [h0, Nat.cast_zero, add_zero, Nat.cast_sub h, abs_of_nonneg]
      exact sub_nonneg.mpr (Nat.cast_le.mpr h)
  have h2 := G.two_mul_sigmaTotalPowerIrregularity_eq_sum_pairs (p := 1) zero_lt_one
  linarith

/-- Coercion bridge between the natural-number total $\sigma$-index `totalSigmaIndex G` and
canonical `SimpleGraph.sigmaTotalIrregularity G : ℝ`. -/
@[simp, norm_cast]
theorem coe_totalSigmaIndex_eq :
    (totalSigmaIndex G : ℝ) = G.sigmaTotalIrregularity := by
  have h1 : (2 : ℝ) * (totalSigmaIndex G : ℝ) =
      ∑ u : V, ∑ v : V, ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 := by
    have hnat : ((2 * totalSigmaIndex G : ℕ) : ℝ) =
        ((∑ u : V, ∑ v : V,
          ((G.degree u - G.degree v) + (G.degree v - G.degree u)) ^ 2 : ℕ) : ℝ) :=
      congrArg Nat.cast (two_mul_totalSigmaIndex G)
    push_cast at hnat ⊢
    rw [hnat]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rcases le_total (G.degree u) (G.degree v) with h | h
    · have h0 : G.degree u - G.degree v = 0 := Nat.sub_eq_zero_of_le h
      rw [h0, Nat.cast_zero, zero_add, Nat.cast_sub h]
      ring
    · have h0 : G.degree v - G.degree u = 0 := Nat.sub_eq_zero_of_le h
      rw [h0, Nat.cast_zero, add_zero, Nat.cast_sub h]
  have h2 := G.two_mul_sigmaTotalIrregularity_eq_sum_pairs
  linarith

/-- The Albertson irregularity index never exceeds the $\sigma$-irregularity index. -/
theorem albertsonIndex_le_sigmaIndex : albertsonIndex G ≤ sigmaIndex G := by
  have h : (albertsonIndex G : ℝ) ≤ (sigmaIndex G : ℝ) := by
    rw [coe_albertsonIndex_eq, coe_sigmaIndex_eq]
    exact G.albertsonIrregularity_le_sigmaIrregularity
  exact_mod_cast h

/-- The $\sigma$-irregularity index never exceeds the modified total $\sigma$-index. -/
theorem sigmaIndex_le_totalSigmaIndex : sigmaIndex G ≤ totalSigmaIndex G := by
  have h : (sigmaIndex G : ℝ) ≤ (totalSigmaIndex G : ℝ) := by
    rw [coe_sigmaIndex_eq, coe_totalSigmaIndex_eq]
    exact G.sigmaIrregularity_le_sigmaTotalIrregularity
  exact_mod_cast h

end DartSums

/-! ### 3. Isomorphism Invariance and Regular Graph Vanishing -/

section InvarianceAndRegular

variable {V W : Type*} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

private lemma sum_neighborFinset_iso (e : G ≃g H) (u : V) (f : W → ℕ) :
    ∑ v ∈ G.neighborFinset u, f (e.toEquiv v) =
      ∑ w ∈ H.neighborFinset (e.toEquiv u), f w := by
  refine Finset.sum_bij (fun v _ ↦ e.toEquiv v) ?_ ?_ ?_ ?_
  · intro v hv
    rw [mem_neighborFinset] at hv ⊢
    exact e.map_rel_iff.mpr hv
  · intro v₁ _ v₂ _ h
    exact e.injective h
  · intro w hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [mem_neighborFinset] at hw ⊢
    have h1 : H.Adj (e u) (e (e.symm w)) := by simpa using hw
    exact e.map_rel_iff.mp h1
  · intro _ _
    rfl

/-- Graph isomorphisms preserve `albertsonIndex`. -/
theorem Iso.albertsonIndex_eq (e : G ≃g H) :
    albertsonIndex G = albertsonIndex H := by
  have h2 : 2 * albertsonIndex G = 2 * albertsonIndex H := by
    rw [two_mul_albertsonIndex, two_mul_albertsonIndex]
    refine Fintype.sum_equiv e.toEquiv _ _ fun u ↦ ?_
    rw [← sum_neighborFinset_iso e u
      (fun w ↦ (H.degree (e.toEquiv u) - H.degree w) + (H.degree w - H.degree (e.toEquiv u)))]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [e.degree_eq]
  omega

/-- Graph isomorphisms preserve `sigmaIndex`. -/
theorem Iso.sigmaIndex_eq (e : G ≃g H) :
    sigmaIndex G = sigmaIndex H := by
  have h2 : 2 * sigmaIndex G = 2 * sigmaIndex H := by
    rw [two_mul_sigmaIndex, two_mul_sigmaIndex]
    refine Fintype.sum_equiv e.toEquiv _ _ fun u ↦ ?_
    rw [← sum_neighborFinset_iso e u
      (fun w ↦ ((H.degree (e.toEquiv u) - H.degree w) +
        (H.degree w - H.degree (e.toEquiv u))) ^ 2)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [e.degree_eq]
  omega

/-- Graph isomorphisms preserve `totalIrregularity`. -/
theorem Iso.totalIrregularity_eq (e : G ≃g H) :
    totalIrregularity G = totalIrregularity H := by
  have h2 : 2 * totalIrregularity G = 2 * totalIrregularity H := by
    rw [two_mul_totalIrregularity, two_mul_totalIrregularity]
    refine Fintype.sum_equiv e.toEquiv _ _ fun u ↦ ?_
    refine Fintype.sum_equiv e.toEquiv _ _ fun v ↦ ?_
    simp [e.degree_eq]
  omega

/-- Graph isomorphisms preserve `totalSigmaIndex`. -/
theorem Iso.totalSigmaIndex_eq (e : G ≃g H) :
    totalSigmaIndex G = totalSigmaIndex H := by
  have h2 : 2 * totalSigmaIndex G = 2 * totalSigmaIndex H := by
    rw [two_mul_totalSigmaIndex, two_mul_totalSigmaIndex]
    refine Fintype.sum_equiv e.toEquiv _ _ fun u ↦ ?_
    refine Fintype.sum_equiv e.toEquiv _ _ fun v ↦ ?_
    simp [e.degree_eq]
  omega

/-- Graph isomorphisms preserve `collatzSinogowitzIrregularity`. -/
theorem Iso.collatzSinogowitzIrregularity_eq (e : G ≃g H) :
    collatzSinogowitzIrregularity G = collatzSinogowitzIrregularity H := by
  rw [collatzSinogowitzIrregularity_def, collatzSinogowitzIrregularity_def,
    e.adjSpectralRadius_eq, e.avgDegree_eq]

/-- Every regular simple graph has `albertsonIndex G = 0`. -/
theorem albertsonIndex_eq_zero_of_isRegularOfDegree {d : ℕ} (hd : G.IsRegularOfDegree d) :
    albertsonIndex G = 0 := by
  rw [albertsonIndex_def]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => simp [edgeImbalance_mk, hd.degree_eq u, hd.degree_eq v]

/-- Every regular simple graph has `sigmaIndex G = 0`. -/
theorem sigmaIndex_eq_zero_of_isRegularOfDegree {d : ℕ} (hd : G.IsRegularOfDegree d) :
    sigmaIndex G = 0 := by
  rw [sigmaIndex_def]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => simp [edgeSqImbalance_mk, hd.degree_eq u, hd.degree_eq v]

/-- The edgeless graph `⊥` has `albertsonIndex = 0`. -/
@[simp]
theorem albertsonIndex_bot : albertsonIndex (⊥ : SimpleGraph V) = 0 :=
  albertsonIndex_eq_zero_of_isRegularOfDegree IsRegularOfDegree.bot

/-- The edgeless graph `⊥` has `sigmaIndex = 0`. -/
@[simp]
theorem sigmaIndex_bot : sigmaIndex (⊥ : SimpleGraph V) = 0 :=
  sigmaIndex_eq_zero_of_isRegularOfDegree IsRegularOfDegree.bot

/-- The complete graph `⊤` has `albertsonIndex = 0`. -/
@[simp]
theorem albertsonIndex_top [DecidableEq V] : albertsonIndex (⊤ : SimpleGraph V) = 0 :=
  albertsonIndex_eq_zero_of_isRegularOfDegree IsRegularOfDegree.top

/-- The complete graph `⊤` has `sigmaIndex = 0`. -/
@[simp]
theorem sigmaIndex_top [DecidableEq V] : sigmaIndex (⊤ : SimpleGraph V) = 0 :=
  sigmaIndex_eq_zero_of_isRegularOfDegree IsRegularOfDegree.top

end InvarianceAndRegular

end Papers.arxiv_2506_08213
