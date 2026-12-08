module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani,
   "On Fair and Tolerant Colorings of Graphs", arXiv:2511.14871,
   https://arxiv.org/abs/2511.14871 (2025-11-21). Original paper copyright (c) 2025
   Saeed Shaebani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import Papers.arxiv_2511_14871.Prerequisites.Combinatorics.SimpleGraph.FairTolerantColoring
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Definitions and Section 1 Preliminaries for `arXiv:2511.14871`

This module provides the Section 1 definitions, cited Beers–Mulas prerequisites, and canonical
graph families for Saeed Shaebani, *On Fair and Tolerant Colorings of Graphs*
(`arXiv:2511.14871`, `FAT_3rd_Edition_Arxiv.tex`), strictly inside
`namespace Papers.arxiv_2511_14871` and built directly on canonical `Mathlib` and `PaperLib`
carriers (`SimpleGraph.crownGraph`, `SimpleGraph.corona`, `SimpleGraph.cliqueWithPendant`,
`SimpleGraph.sigmaGraph`, `SimpleGraph.sum`).
-/

public section

namespace Papers.arxiv_2511_14871

open Function SimpleGraph

/-! ### 1. Section 1 Definitions and Cited Beers–Mulas Prerequisites -/

/-- Number of neighbors of `v` in `G` belonging to `S ⊆ V`, $e_G(v, S) := |S \cap N_G(v)|$. -/
public noncomputable abbrev neighborInterCard {V : Type*} (G : SimpleGraph V) (v : V)
    (S : Set V) : ℕ :=
  SimpleGraph.neighborInterCard G v S

/-- Fair and Tolerant (FAT) coloring `c : V → γ` of `G` with parameters `α, β ∈ [0, 1]`. -/
public abbrev IsFairTolerantColoringWith {V γ : Type*} (G : SimpleGraph V)
    (c : V → γ) (α β : ℝ) : Prop :=
  SimpleGraph.IsFairTolerantColoringWith G c α β

/-- Partition formulation of a Fair and Tolerant coloring with parameters `α, β ∈ [0, 1]`. -/
public abbrev IsFairTolerantPartitionWith {V ι : Type*} (G : SimpleGraph V)
    (P : ι → Set V) (α β : ℝ) : Prop :=
  SimpleGraph.IsFairTolerantPartitionWith G P α β

/-- Fair and Tolerant vertex coloring `c : V → γ` (for some `α, β ∈ [0, 1]`). -/
public abbrev IsFairTolerantColoring {V γ : Type*} (G : SimpleGraph V)
    (c : V → γ) : Prop :=
  SimpleGraph.IsFairTolerantColoring G c

/-- Predicate asserting that `G` admits a Fair and Tolerant coloring with `k` colors. -/
public abbrev IsFairTolerantColorable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  SimpleGraph.IsFairTolerantColorable G k

/-- The FAT chromatic number $\chi^{\mathrm{FAT}}(G)$. -/
public noncomputable abbrev fatChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  SimpleGraph.fatChromaticNumber G

/-- Parameter relation $\beta + (k - 1)\alpha = 1$ at any positive-degree vertex (Section 1,
`lines 199–206`, citing Beers–Mulas). -/
public theorem beta_add_sub_one_mul_alpha_eq_one {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {c : V → Fin k} {α β : ℝ} (hc : G.IsFairTolerantColoringWith c α β) {v : V}
    (hv : 0 < (G.neighborSet v).ncard) :
    β + ((k : ℝ) - 1) * α = 1 :=
  hc.beta_add_sub_one_mul_alpha_eq_one hv

/-- Every finite nonempty simple graph has $1 \le \chi^{\mathrm{FAT}}(G)$ (Section 1,
`lines 210–217`). -/
public theorem one_le_fatChromaticNumber {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    1 ≤ G.fatChromaticNumber :=
  SimpleGraph.one_le_fatChromaticNumber G

/-- Every finite simple graph has $\chi^{\mathrm{FAT}}(G) \le |V(G)|$ (Section 1,
`lines 213–217`). -/
public theorem fatChromaticNumber_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.fatChromaticNumber ≤ Fintype.card V :=
  SimpleGraph.fatChromaticNumber_le_card G

/-- Remark 1 (`lines 221–230`): monochromatic maps satisfy the `(0, 1)` FAT degree equations
for all `1 ≤ k`, but fail surjectivity whenever `2 ≤ k` or `V` is empty. -/
public theorem monochromatic_fat_degree_eqs {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) :
    let c : V → Fin k := fun _ ↦ ⟨0, hk⟩
    (∀ (v : V) (r : Fin k), c v ≠ r →
        (G.neighborInterCard v (c ⁻¹' {r}) : ℝ) = 0 * ((G.neighborSet v).ncard : ℝ)) ∧
      (∀ v : V,
        (G.neighborInterCard v (c ⁻¹' {c v}) : ℝ) = 1 * ((G.neighborSet v).ncard : ℝ)) ∧
      (2 ≤ k → ¬ Surjective c) ∧ (IsEmpty V → ¬ Surjective c) :=
  SimpleGraph.monochromatic_fat_degree_eqs G hk

/-- Beers–Mulas trichotomy on connected graphs (Section 1, `lines 233–242`): there exist finite
connected simple graphs $G_1, G_2, G_3$ with $\chi^{\mathrm{FAT}}(G_1) < \chi(G_1)$,
$\chi^{\mathrm{FAT}}(G_2) = \chi(G_2)$, and $\chi^{\mathrm{FAT}}(G_3) > \chi(G_3)$. -/
public theorem exists_connected_fatChromaticNumber_trichotomy :
    ∃ (n₁ n₂ n₃ : ℕ) (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))
      (G₃ : SimpleGraph (Fin n₃)), G₁.Connected ∧ G₂.Connected ∧ G₃.Connected ∧
        G₁.fatChromaticNumber < G₁.chromaticNumber.toNat ∧
        G₂.fatChromaticNumber = G₂.chromaticNumber.toNat ∧
        G₃.fatChromaticNumber > G₃.chromaticNumber.toNat :=
  SimpleGraph.exists_connected_fatChromaticNumber_trichotomy

/-- Beers–Mulas trichotomy on finite nonempty graphs (Section 1, `lines 233–242`). -/
public theorem exists_fatChromaticNumber_trichotomy :
    ∃ (n₁ n₂ n₃ : ℕ) (_ : NeZero n₁) (_ : NeZero n₂) (_ : NeZero n₃)
      (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂)) (G₃ : SimpleGraph (Fin n₃)),
      G₁.fatChromaticNumber < G₁.chromaticNumber.toNat ∧
        G₂.fatChromaticNumber = G₂.chromaticNumber.toNat ∧
        G₃.fatChromaticNumber > G₃.chromaticNumber.toNat :=
  SimpleGraph.exists_fatChromaticNumber_trichotomy

/-- Component lower bound (Section 2.1 Remark 3, `lines 550–554`): the number of connected
components of a finite simple graph lower-bounds $\chi^{\mathrm{FAT}}(G)$. -/
public theorem natCard_connectedComponent_le_fatChromaticNumber {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    Nat.card G.ConnectedComponent ≤ G.fatChromaticNumber :=
  SimpleGraph.natCard_connectedComponent_le_fatChromaticNumber G

/-- Every finite nonempty disconnected simple graph has $\chi^{\mathrm{FAT}}(G) > 1$
(Section 2.1 Remark 3, `lines 554–555`). -/
public theorem one_lt_fatChromaticNumber_of_not_connected {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hnot : ¬ G.Connected) :
    1 < G.fatChromaticNumber :=
  SimpleGraph.one_lt_fatChromaticNumber_of_not_connected hnot

/-- Beers–Mulas connected minimum-degree bound (Section 2.2, `lines 593–594`, `721–722`,
`822–824`): $\chi^{\mathrm{FAT}}(G) \le \delta(G) + 1$ for every finite connected graph `G`. -/
public theorem fatChromaticNumber_le_minDegree_add_one_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.fatChromaticNumber ≤ G.minDegree + 1 :=
  SimpleGraph.fatChromaticNumber_le_minDegree_add_one_of_connected hG

/-! ### 2. Canonical Graph Families Used in Sections 2 and 3 -/

/-- Disjoint union of `m` cliques of order `k` (Theorem 2.1),
instantiated via `SimpleGraph.sigmaGraph`. -/
public abbrev uniformDisjointCliquesGraph (m k : ℕ) :
    SimpleGraph (Σ _ : Fin m, Fin k) :=
  SimpleGraph.sigmaGraph (fun _ : Fin m ↦ (⊤ : SimpleGraph (Fin k)))

theorem uniformDisjointCliquesGraph_def (m k : ℕ) :
    uniformDisjointCliquesGraph m k =
      SimpleGraph.sigmaGraph (fun _ : Fin m ↦ (⊤ : SimpleGraph (Fin k))) :=
  rfl

/-- Disjoint union of `L₁ - 1` cliques of order `L₁` and one clique of order `L₂` (Theorem 2.2),
instantiated via `SimpleGraph.sigmaGraph` and `SimpleGraph.sum`. -/
public abbrev splitDisjointCliquesGraph (L₁ L₂ : ℕ) :
    SimpleGraph ((Σ _ : Fin (L₁ - 1), Fin L₁) ⊕ Fin L₂) :=
  uniformDisjointCliquesGraph (L₁ - 1) L₁ ⊕g (⊤ : SimpleGraph (Fin L₂))

theorem splitDisjointCliquesGraph_def (L₁ L₂ : ℕ) :
    splitDisjointCliquesGraph L₁ L₂ =
      uniformDisjointCliquesGraph (L₁ - 1) L₁ ⊕g (⊤ : SimpleGraph (Fin L₂)) :=
  rfl

/-- Crown bipartite graph $K_{n,n} - M$ on `Fin 2 × Fin n` (Theorem 2.3 $G_1$), instantiated via
canonical `SimpleGraph.crownGraph`. -/
public abbrev crownBipartiteGraph (n : ℕ) : SimpleGraph (Fin 2 × Fin n) :=
  SimpleGraph.crownGraph n

theorem crownBipartiteGraph_def (n : ℕ) :
    crownBipartiteGraph n = SimpleGraph.crownGraph n :=
  rfl

/-- Clique $K_n$ with `(n - 1) / 2` pendant triangles attached at each vertex (Theorem 2.3
$G_2$), instantiated via `SimpleGraph.corona` and `SimpleGraph.sigmaGraph`. -/
public abbrev cliquePendantTrianglesGraph (n : ℕ) :
    SimpleGraph (Fin n ⊕ (Fin n × (Σ _ : Fin ((n - 1) / 2), Fin 2))) :=
  (⊤ : SimpleGraph (Fin n)).corona
    (SimpleGraph.sigmaGraph fun _ : Fin ((n - 1) / 2) ↦ (⊤ : SimpleGraph (Fin 2)))

theorem cliquePendantTrianglesGraph_def (n : ℕ) :
    cliquePendantTrianglesGraph n =
      (⊤ : SimpleGraph (Fin n)).corona
        (SimpleGraph.sigmaGraph fun _ : Fin ((n - 1) / 2) ↦ (⊤ : SimpleGraph (Fin 2))) :=
  rfl

/-- Clique $K_n$ with one pendant vertex attached to vertex `0` (Theorem 3.1 $G_2$),
instantiated via canonical `SimpleGraph.cliqueWithPendant (n + 1)`. -/
public abbrev cliquePendantEdgeGraph (n : ℕ) :
    SimpleGraph (Fin ((n + 1) - 1) ⊕ Fin 1) :=
  SimpleGraph.cliqueWithPendant (n + 1)

theorem cliquePendantEdgeGraph_def (n : ℕ) :
    cliquePendantEdgeGraph n = SimpleGraph.cliqueWithPendant (n + 1) :=
  rfl

end Papers.arxiv_2511_14871
