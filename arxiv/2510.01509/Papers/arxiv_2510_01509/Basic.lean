module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Füredi, András Imolay, Ádám
   Schweitzer, "Clique Number of XOR-Powers of Kneser Graphs", arXiv:2510.01509v1,
   https://arxiv.org/abs/2510.01509, DOI: https://doi.org/10.37236/14969. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SimpleGraph.XorProduct
public import Mathlib.Combinatorics.SetFamily.Intersecting

/-!
# Kneser XOR-Power Clique Numbers and Semi-Intersecting Families

This module formalizes the foundational definitions, boundary values, monotonicity laws, exact
hypergraph correspondence, base evaluation `f_2(n, 1) = n`, and concrete non-vacuity and
sharpness witnesses for XOR powers of Kneser graphs from Füredi, Imolay, and Schweitzer,
*Clique number of xor-powers of Kneser graphs*
(`Furedi_Imolay_Schweitzer_kneser_xor_products.tex`, Section 1),
under standard Lean axioms:

1. **Kneser XOR-power clique number (`kneserXorCliqueNum`)**: defines
   $f_\ell(n, k) := \omega(KG(n, k)^{\cdot \ell})$ on canonical `SimpleGraph` carriers
   (`kneserGraph` and `xorPow`), proves cardinality-invariance (`kneserXorCliqueNum_eq_of_card_eq`),
   boundary identities at $\ell = 0$, $k = 0$, $\ell = 1$, $\ell = 2$, and $n < k$, monotonicity in
   $n$ and $\ell$ (with exact nonemptiness guards), and the baseline lower bound
   $\lfloor n/k \rfloor \le f_2(n, k)$.
2. **Semi-intersecting families (`IsSemiIntersecting`)**: formalizes $\ell$-semi-intersecting
   families on pairwise disjoint base sets $A_i$ (including reindexing along equivalences and
   embedding maps) and establishes the exact correspondence between $m$-cliques in
   `SimpleGraph.piXorProd (fun i ↦ SimpleGraph.kneserGraph (Fin (n i)) k)` (and
   `kneserXorCliqueNum`) and $\ell$-semi-intersecting families of size $m$, uniformly covering
   the degenerate boundaries $k = 0$ and empty index types `IsEmpty ι`.
3. **Base value `f_2(n, 1) = n` and witnesses**: verifies $f_2(n, 1) = n$ and concrete sharpness
   and non-vacuity witnesses on `Fin 2 × Fin 2`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2510.01509»`:
- **Kneser XOR-power clique number**:
  `kneserXorCliqueNum`, `kneserXorCliqueNum_def`, `kneserXorCliqueNum_eq_of_card_eq`,
  `kneserXorCliqueNum_zero_left`, `kneserXorCliqueNum_zero_right`, `kneserXorCliqueNum_one`,
  `kneserXorCliqueNum_two`, `kneserXorCliqueNum_mono_mid`, `kneserXorCliqueNum_mono_left_of_pos`,
  `kneserXorCliqueNum_mono_left_of_le`, `kneserXorCliqueNum_eq_zero_of_lt`,
  `max_cliqueNum_kneserGraph_le_xorProd`, `div_le_cliqueNum_kneserGraph_xorProd`,
  `div_le_kneserXorCliqueNum_two`, `kneserXorCliqueNum_two_one`.
- **Semi-intersecting families**:
  `IsSemiIntersecting`, `isSemiIntersecting_def`, `isSemiIntersecting_iff`,
  `IsSemiIntersecting.empty`, `IsSemiIntersecting.pairwise_disjoint`,
  `IsSemiIntersecting.subset_biUnion`, `IsSemiIntersecting.card_inter_eq`,
  `IsSemiIntersecting.odd_card_disjoint`, `IsSemiIntersecting.mono`,
  `IsSemiIntersecting.card_eq`, `IsSemiIntersecting.not_disjoint_of_ne`,
  `IsSemiIntersecting.isIntersecting_of_even`, `IsSemiIntersecting.image_map`,
  `IsSemiIntersecting.reindex`, `exists_isNClique_piXorProd_of_isSemiIntersecting`,
  `card_le_piXorProd_cliqueNum_of_isSemiIntersecting`,
  `exists_isSemiIntersecting_of_isNClique_piXorProd`,
  `isNClique_piXorProd_kneserGraph_iff_exists_isSemiIntersecting`,
  `card_le_kneserXorCliqueNum_of_isSemiIntersecting`,
  `exists_isSemiIntersecting_card_eq_piXorProd_cliqueNum`,
  `exists_isSemiIntersecting_card_eq_kneserXorCliqueNum`.
- **Witnesses**:
  `finTwo_semiIntersecting_witness`, `kneserXor_finTwo_sharpness_witness`.

## Source correspondence

Corresponds to `Furedi_Imolay_Schweitzer_kneser_xor_products.tex`
(Section 1):
- Section 1.2: `kneserXorCliqueNum`, `\label{eq111}` (`div_le_kneserXorCliqueNum_two`,
  `div_le_cliqueNum_kneserGraph_xorProd`, `max_cliqueNum_kneserGraph_le_xorProd`), and the $k = 1$
  value `kneserXorCliqueNum_two_one`.
- Section 1.5: `IsSemiIntersecting` and the clique-hypergraph correspondence theorems
  (`isNClique_piXorProd_kneserGraph_iff_exists_isSemiIntersecting`,
  `exists_isSemiIntersecting_card_eq_kneserXorCliqueNum`, etc.).
-/

public section

namespace Papers.arxiv_2510_01509

open Finset Function SimpleGraph

/-! ### 1. Kneser XOR-Power Clique Numbers, Boundary Values, and Monotonicity -/

private lemma cliqueNum_le_of_embedding {V W : Type*} [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} (f : H ↪g G) : H.cliqueNum ≤ G.cliqueNum := by
  classical
  obtain ⟨s, hs⟩ := H.exists_isNClique_cliqueNum
  have hcl : G.IsClique ((s.map f.toEmbedding : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    exact f.map_adj_iff.mpr (hs.isClique hu hv fun huv ↦ hxy (congrArg f huv))
  simpa [hs.card_eq] using hcl.card_le_cliqueNum

@[instance_reducible]
private def uniqueFinsetCardZero (V : Type*) : Unique {s : Finset V // s.card = 0} where
  default := ⟨∅, Finset.card_empty⟩
  uniq s := Subtype.ext (Finset.card_eq_zero.mp s.2)

/-- The clique number $f_\ell(n, k) = \omega(KG(n, k)^{\cdot \ell})$ of the $\ell$-th XOR power
of the Kneser graph on `Fin n` with $k$-element subsets. -/
noncomputable def kneserXorCliqueNum (ℓ n k : ℕ) : ℕ :=
  ((kneserGraph (Fin n) k).xorPow ℓ).cliqueNum

/-- Definitional unfolding of `kneserXorCliqueNum`. -/
theorem kneserXorCliqueNum_def (ℓ n k : ℕ) :
    kneserXorCliqueNum ℓ n k = ((kneserGraph (Fin n) k).xorPow ℓ).cliqueNum := by rfl

/-- For any finite vertex base type `V` of cardinality `n`, the clique number of
`(kneserGraph V k).xorPow ℓ` equals `kneserXorCliqueNum ℓ n k`. -/
theorem kneserXorCliqueNum_eq_of_card_eq {V : Type*} [Fintype V] {ℓ n k : ℕ}
    (hcard : Fintype.card V = n) :
    ((kneserGraph V k).xorPow ℓ).cliqueNum = kneserXorCliqueNum ℓ n k :=
  cliqueNum_eq_of_iso ((kneserGraphIso (Fintype.equivFinOfCardEq hcard) k).xorPowCongr ℓ)

/-- The `0`-th XOR power of any Kneser graph has clique number `1`. -/
@[simp, grind =]
theorem kneserXorCliqueNum_zero_left (n k : ℕ) : kneserXorCliqueNum 0 n k = 1 := by
  rw [kneserXorCliqueNum_def, xorPow_zero, cliqueNum_bot]

/-- The $\ell$-th XOR power of `KG(n, 0)` has clique number `1` (the `0`-element subset `{∅}`
forms a singleton vertex set). -/
@[simp, grind =]
theorem kneserXorCliqueNum_zero_right (ℓ n : ℕ) : kneserXorCliqueNum ℓ n 0 = 1 := by
  have : Unique {s : Finset (Fin n) // s.card = 0} := uniqueFinsetCardZero (Fin n)
  rw [kneserXorCliqueNum_def, kneserGraph_zero, xorPow_bot, cliqueNum_bot]

/-- For `1 ≤ k`, `f_1(n, k) = ⌊n / k⌋`. -/
theorem kneserXorCliqueNum_one {n k : ℕ} (hk : 1 ≤ k) : kneserXorCliqueNum 1 n k = n / k := by
  rw [kneserXorCliqueNum_def, cliqueNum_xorPow_one, cliqueNum_kneserGraph hk, Fintype.card_fin]

/-- Characterization of `f_2(n, k)` via the binary XOR product `KG(n, k) · KG(n, k)`. -/
theorem kneserXorCliqueNum_two (n k : ℕ) :
    kneserXorCliqueNum 2 n k =
      ((kneserGraph (Fin n) k).xorProd (kneserGraph (Fin n) k)).cliqueNum :=
  (kneserGraph (Fin n) k).cliqueNum_xorPow_two

/-- Monotonicity of `kneserXorCliqueNum` in the base set size `n`. -/
theorem kneserXorCliqueNum_mono_mid {ℓ n₁ n₂ k : ℕ} (hn : n₁ ≤ n₂) :
    kneserXorCliqueNum ℓ n₁ k ≤ kneserXorCliqueNum ℓ n₂ k :=
  cliqueNum_le_of_embedding ((kneserGraphMap (Fin.castLEEmb hn) k).xorPowMap ℓ)

/-- Monotonicity of `kneserXorCliqueNum` in positive XOR-power exponents `1 ≤ ℓ₁ ≤ ℓ₂`. -/
theorem kneserXorCliqueNum_mono_left_of_pos {ℓ₁ ℓ₂ n k : ℕ} (h₁ : 1 ≤ ℓ₁) (h : ℓ₁ ≤ ℓ₂) :
    kneserXorCliqueNum ℓ₁ n k ≤ kneserXorCliqueNum ℓ₂ n k :=
  (kneserGraph (Fin n) k).cliqueNum_xorPow_mono_of_pos h₁ h

/-- Monotonicity of `kneserXorCliqueNum` in all exponents `ℓ₁ ≤ ℓ₂` when `k ≤ n` (ensuring
`kneserGraph (Fin n) k` has nonempty vertex set). -/
theorem kneserXorCliqueNum_mono_left_of_le {ℓ₁ ℓ₂ n k : ℕ} (hk : k ≤ n) (h : ℓ₁ ≤ ℓ₂) :
    kneserXorCliqueNum ℓ₁ n k ≤ kneserXorCliqueNum ℓ₂ n k := by
  have : Nonempty {s : Finset (Fin n) // s.card = k} :=
    ⟨⟨Finset.univ.map (Fin.castLEEmb hk), by simp⟩⟩
  exact (kneserGraph (Fin n) k).cliqueNum_xorPow_mono h

/-- For `1 ≤ k`, `1 ≤ ℓ`, and `n < k`, the `k`-uniform Kneser graph on `Fin n` has no vertices,
so `f_ℓ(n, k) = 0`. -/
theorem kneserXorCliqueNum_eq_zero_of_lt {ℓ n k : ℕ} (_hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hnk : n < k) :
    kneserXorCliqueNum ℓ n k = 0 := by
  have : IsEmpty {s : Finset (Fin n) // s.card = k} := ⟨fun ⟨s, hs⟩ ↦ by
    have hle : s.card ≤ n := by simpa using s.card_le_univ
    omega⟩
  have : IsEmpty (Fin ℓ → {s : Finset (Fin n) // s.card = k}) :=
    ⟨fun f ↦ IsEmpty.false (f ⟨0, hℓ⟩)⟩
  rw [kneserXorCliqueNum_def, cliqueNum_of_isEmpty]

/-- Specialization of `max_cliqueNum_le_cliqueNum_xorProd` to Kneser graphs with nonempty vertex
sets (`k₁ ≤ |V|` and `k₂ ≤ |W|`). -/
theorem max_cliqueNum_kneserGraph_le_xorProd {V W : Type*} [Fintype V] [Fintype W] {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≤ Fintype.card V) (hk₂ : k₂ ≤ Fintype.card W) :
    max (kneserGraph V k₁).cliqueNum (kneserGraph W k₂).cliqueNum ≤
      ((kneserGraph V k₁).xorProd (kneserGraph W k₂)).cliqueNum := by
  classical
  obtain ⟨s₁, -, hs₁⟩ := Finset.exists_subset_card_eq (Finset.card_univ (α := V) ▸ hk₁)
  obtain ⟨s₂, -, hs₂⟩ := Finset.exists_subset_card_eq (Finset.card_univ (α := W) ▸ hk₂)
  have : Nonempty {s : Finset V // s.card = k₁} := ⟨⟨s₁, hs₁⟩⟩
  have : Nonempty {s : Finset W // s.card = k₂} := ⟨⟨s₂, hs₂⟩⟩
  exact max_cliqueNum_le_cliqueNum_xorProd (kneserGraph V k₁) (kneserGraph W k₂)

/-- Baseline lower bound for the binary XOR product of Kneser graphs: for `1 ≤ k`,
`⌊n / k⌋ ≤ ω(KG(n, k) · KG(n, k))`. -/
theorem div_le_cliqueNum_kneserGraph_xorProd {n k : ℕ} (hk : 1 ≤ k) :
    n / k ≤ ((kneserGraph (Fin n) k).xorProd (kneserGraph (Fin n) k)).cliqueNum := by
  by_cases hkn : k ≤ n
  · have hmax := max_cliqueNum_kneserGraph_le_xorProd (V := Fin n) (W := Fin n)
      (by simpa using hkn) (by simpa using hkn)
    have hkn_eq : (kneserGraph (Fin n) k).cliqueNum = n / k := by
      simpa using cliqueNum_kneserGraph (V := Fin n) hk
    exact hkn_eq ▸ (le_max_left _ _).trans hmax
  · rw [Nat.div_eq_of_lt (not_le.mp hkn)]
    exact Nat.zero_le _

/-- Baseline lower bound for `f_2(n, k)`: for `1 ≤ k`, `⌊n / k⌋ ≤ f_2(n, k)`. -/
theorem div_le_kneserXorCliqueNum_two {n k : ℕ} (hk : 1 ≤ k) :
    n / k ≤ kneserXorCliqueNum 2 n k := by
  rw [kneserXorCliqueNum_two]
  exact div_le_cliqueNum_kneserGraph_xorProd hk

/-! ### 2. Semi-Intersecting Families and Exact Clique Correspondence -/

section SemiIntersecting

private lemma biUnion_inter_eq_of_subset {ι α : Type*} [Fintype ι] [DecidableEq α]
    {A : ι → Finset α} {S : Finset α} (hS : S ⊆ Finset.univ.biUnion A) :
    Finset.univ.biUnion (fun i ↦ S ∩ A i) = S := by
  ext x
  simp only [mem_biUnion, mem_univ, true_and, mem_inter]
  refine ⟨fun ⟨_, hxS, _⟩ ↦ hxS, fun hxS ↦ ?_⟩
  obtain ⟨i, -, hxA⟩ := mem_biUnion.mp (hS hxS)
  exact ⟨i, hxS, hxA⟩

/-- An `ι`-semi-intersecting family `𝒮` with parameter `k` on pairwise disjoint base sets
`A : ι → Finset α`: every `S ∈ 𝒮` is contained in `⋃ i, A i` with `|S ∩ A i| = k` for all `i`,
and any two distinct `S, T ∈ 𝒮` are disjoint in `A i` for an odd number of indices `i : ι`. -/
def IsSemiIntersecting {ι α : Type*} [Fintype ι] [DecidableEq α]
    (A : ι → Finset α) (k : ℕ) (𝒮 : Finset (Finset α)) : Prop :=
  Pairwise (Disjoint on A) ∧
    (∀ S ∈ 𝒮, S ⊆ Finset.univ.biUnion A ∧ ∀ i, (S ∩ A i).card = k) ∧
    (∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ≠ T →
      Odd (Finset.univ.filter fun i ↦ Disjoint (S ∩ A i) (T ∩ A i)).card)

/-- Definitional unfolding of `IsSemiIntersecting`. -/
theorem isSemiIntersecting_def {ι α : Type*} [Fintype ι] [DecidableEq α]
    (A : ι → Finset α) (k : ℕ) (𝒮 : Finset (Finset α)) :
    IsSemiIntersecting A k 𝒮 =
      (Pairwise (Disjoint on A) ∧
        (∀ S ∈ 𝒮, S ⊆ Finset.univ.biUnion A ∧ ∀ i, (S ∩ A i).card = k) ∧
        (∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ≠ T →
          Odd (Finset.univ.filter fun i ↦ Disjoint (S ∩ A i) (T ∩ A i)).card)) := by rfl

@[simp, grind =]
theorem isSemiIntersecting_iff {ι α : Type*} [Fintype ι] [DecidableEq α]
    (A : ι → Finset α) (k : ℕ) (𝒮 : Finset (Finset α)) :
    IsSemiIntersecting A k 𝒮 ↔
      Pairwise (Disjoint on A) ∧
        (∀ S ∈ 𝒮, S ⊆ Finset.univ.biUnion A ∧ ∀ i, (S ∩ A i).card = k) ∧
        (∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ≠ T →
          Odd (Finset.univ.filter fun i ↦ Disjoint (S ∩ A i) (T ∩ A i)).card) := by
  exact Iff.rfl

/-- The empty family is semi-intersecting whenever the base sets are pairwise disjoint. -/
theorem IsSemiIntersecting.empty {ι α : Type*} [Fintype ι] [DecidableEq α]
    {A : ι → Finset α} (k : ℕ) (hdisj : Pairwise (Disjoint on A)) :
    IsSemiIntersecting A k ∅ := by
  simp [hdisj]

section Accessors

variable {ι α : Type*} [Fintype ι] [DecidableEq α] {A : ι → Finset α} {k : ℕ}
  {𝒮 : Finset (Finset α)}

/-- Base sets of a semi-intersecting family are pairwise disjoint. -/
theorem IsSemiIntersecting.pairwise_disjoint (h : IsSemiIntersecting A k 𝒮) :
    Pairwise (Disjoint on A) := h.1

/-- Every member of a semi-intersecting family is contained in the union of the base sets. -/
theorem IsSemiIntersecting.subset_biUnion (h : IsSemiIntersecting A k 𝒮) {S : Finset α}
    (hS : S ∈ 𝒮) : S ⊆ Finset.univ.biUnion A :=
  (h.2.1 S hS).1

/-- Every member of a semi-intersecting family meets each base set in exactly `k` elements. -/
theorem IsSemiIntersecting.card_inter_eq (h : IsSemiIntersecting A k 𝒮) {S : Finset α}
    (hS : S ∈ 𝒮) (i : ι) : (S ∩ A i).card = k :=
  (h.2.1 S hS).2 i

/-- Distinct members of a semi-intersecting family are disjoint on an odd number of base sets. -/
theorem IsSemiIntersecting.odd_card_disjoint (h : IsSemiIntersecting A k 𝒮) {S T : Finset α}
    (hS : S ∈ 𝒮) (hT : T ∈ 𝒮) (hST : S ≠ T) :
    Odd (Finset.univ.filter fun i ↦ Disjoint (S ∩ A i) (T ∩ A i)).card :=
  h.2.2 S hS T hT hST

/-- Any subfamily of a semi-intersecting family is again semi-intersecting. -/
theorem IsSemiIntersecting.mono {𝒯 : Finset (Finset α)} (h : IsSemiIntersecting A k 𝒮)
    (hsub : 𝒯 ⊆ 𝒮) : IsSemiIntersecting A k 𝒯 :=
  ⟨h.1, fun S hS ↦ h.2.1 S (hsub hS), fun S hS T hT hST ↦ h.2.2 S (hsub hS) T (hsub hT) hST⟩

/-- Every member of an `ι`-semi-intersecting family has cardinality `Fintype.card ι * k`. -/
theorem IsSemiIntersecting.card_eq (h : IsSemiIntersecting A k 𝒮) {S : Finset α}
    (hS : S ∈ 𝒮) : S.card = Fintype.card ι * k := by
  have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset ι) : Set ι) fun i ↦ S ∩ A i :=
    fun i _ j _ hij ↦ (h.pairwise_disjoint hij).mono inter_subset_right inter_subset_right
  calc
    S.card = (Finset.univ.biUnion fun i ↦ S ∩ A i).card := by
      rw [biUnion_inter_eq_of_subset (h.subset_biUnion hS)]
    _ = ∑ i : ι, (S ∩ A i).card := card_biUnion hpw
    _ = ∑ _i : ι, k := sum_congr rfl fun i _ ↦ h.card_inter_eq hS i
    _ = Fintype.card ι * k := by simp

/-- When `Fintype.card ι` is even, any two distinct members of a semi-intersecting family intersect
non-trivially. -/
theorem IsSemiIntersecting.not_disjoint_of_ne (h : IsSemiIntersecting A k 𝒮)
    (heven : Even (Fintype.card ι)) {S T : Finset α} (hS : S ∈ 𝒮) (hT : T ∈ 𝒮)
    (hST : S ≠ T) : ¬ Disjoint S T := by
  let F := Finset.univ.filter fun i ↦ Disjoint (S ∩ A i) (T ∩ A i)
  have hodd : Odd F.card := h.odd_card_disjoint hS hT hST
  have hne : F ≠ Finset.univ := by
    intro heq
    have hcard : F.card = Fintype.card ι := by rw [heq, card_univ]
    rw [hcard] at hodd
    exact Nat.not_odd_iff_even.mpr heven hodd
  have hss : F ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ F, hne⟩
  obtain ⟨i, -, hiF⟩ := exists_of_ssubset hss
  simp only [F, mem_filter, mem_univ, true_and] at hiF
  intro hdisj
  exact hiF (hdisj.mono inter_subset_left inter_subset_left)

/-- When `Fintype.card ι` is even and positive and `1 ≤ k`, a semi-intersecting family is an
intersecting family in the sense of `Set.Intersecting`. Both `0 < Fintype.card ι` and `1 ≤ k` are
necessary to rule out `∅ ∈ 𝒮`. -/
theorem IsSemiIntersecting.isIntersecting_of_even (h : IsSemiIntersecting A k 𝒮)
    (heven : Even (Fintype.card ι)) (hpos : 0 < Fintype.card ι) (hk : 1 ≤ k) :
    (𝒮 : Set (Finset α)).Intersecting := by
  intro S hS T hT
  by_cases hST : S = T
  · subst hST
    intro hdisj
    have hcard : S.card = Fintype.card ι * k := h.card_eq (mem_coe.mp hS)
    have hne : S ≠ ∅ := by
      rw [← nonempty_iff_ne_empty, ← card_pos, hcard]
      exact Nat.mul_pos hpos hk
    exact hne (Disjoint.eq_bot_of_self hdisj)
  · exact h.not_disjoint_of_ne heven (mem_coe.mp hS) (mem_coe.mp hT) hST

end Accessors

/-- Mapping a semi-intersecting family and its base sets along an embedding `f : α ↪ β` preserves
the semi-intersecting property. -/
theorem IsSemiIntersecting.image_map {ι α β : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β]
    {A : ι → Finset α} {k : ℕ} {𝒮 : Finset (Finset α)} (h : IsSemiIntersecting A k 𝒮)
    (f : α ↪ β) :
    IsSemiIntersecting (fun i ↦ (A i).map f) k (𝒮.image (Finset.map f)) := by
  refine ⟨fun i j hij ↦ (disjoint_map f).mpr (h.pairwise_disjoint hij), ?_, ?_⟩
  · intro S' hS'
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hS'
    refine ⟨?_, fun i ↦ ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      obtain ⟨i, -, hxA⟩ := mem_biUnion.mp (h.subset_biUnion hS hx)
      exact mem_biUnion.mpr ⟨i, mem_univ i, mem_map.mpr ⟨x, hxA, rfl⟩⟩
    · rw [← map_inter, card_map, h.card_inter_eq hS i]
  · intro S' hS' T' hT' hne
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hS'
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hT'
    have hST : S ≠ T := fun heq ↦ hne (congrArg (Finset.map f) heq)
    have heqF : (Finset.univ.filter fun i ↦
        Disjoint (S.map f ∩ (A i).map f) (T.map f ∩ (A i).map f)) =
        Finset.univ.filter fun i ↦ Disjoint (S ∩ A i) (T ∩ A i) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, ← map_inter, disjoint_map]
    rw [heqF]
    exact h.odd_card_disjoint hS hT hST

/-- Reindexing the base sets of a semi-intersecting family along an equivalence `e : ι' ≃ ι`
preserves the semi-intersecting property. -/
theorem IsSemiIntersecting.reindex {ι ι' α : Type*} [Fintype ι] [Fintype ι'] [DecidableEq α]
    {A : ι → Finset α} {k : ℕ} {𝒮 : Finset (Finset α)} (h : IsSemiIntersecting A k 𝒮)
    (e : ι' ≃ ι) : IsSemiIntersecting (A ∘ e) k 𝒮 := by
  refine ⟨fun i j hij ↦ h.pairwise_disjoint (e.injective.ne hij), ?_, ?_⟩
  · intro S hS
    refine ⟨?_, fun i' ↦ h.card_inter_eq hS (e i')⟩
    intro x hx
    obtain ⟨i, -, hxA⟩ := mem_biUnion.mp (h.subset_biUnion hS hx)
    refine mem_biUnion.mpr ⟨e.symm i, mem_univ _, ?_⟩
    simpa [Function.comp_apply] using hxA
  · intro S hS T hT hST
    have hcard :
        (Finset.univ.filter fun i' : ι' ↦
          Disjoint (S ∩ (A ∘ e) i') (T ∩ (A ∘ e) i')).card =
          (Finset.univ.filter fun i : ι ↦ Disjoint (S ∩ A i) (T ∩ A i)).card := by
      refine Finset.card_bij (fun i' _ ↦ e i') ?_ ?_ ?_
      · intro i' hi'
        simpa [Function.comp_apply] using hi'
      · intro i₁ _ i₂ _ h12
        exact e.injective h12
      · intro i hi
        refine ⟨e.symm i, ?_, by simp⟩
        simpa [Function.comp_apply] using hi
    rw [hcard]
    exact h.odd_card_disjoint hS hT hST

private noncomputable def baseEquivFin {α : Type*} {s : Finset α} {m : ℕ}
    (hs : s.card = m) : Fin m ≃ s :=
  (Fintype.equivFinOfCardEq (by simp [hs])).symm

private noncomputable def baseEmb {α : Type*} {s : Finset α} {m : ℕ}
    (hs : s.card = m) : Fin m ↪ α :=
  (baseEquivFin hs).toEmbedding.trans (Function.Embedding.subtype _)

private lemma mem_range_baseEmb_iff {α : Type*} {s : Finset α} {m : ℕ} (hs : s.card = m)
    {a : α} : (∃ j : Fin m, baseEmb hs j = a) ↔ a ∈ s := by
  refine ⟨?_, fun ha ↦ ?_⟩
  · rintro ⟨j, rfl⟩
    exact (baseEquivFin hs j).2
  · refine ⟨(baseEquivFin hs).symm ⟨a, ha⟩, ?_⟩
    simp [baseEmb]

private lemma map_pullBack_eq_inter {α : Type*} [DecidableEq α] {s S : Finset α} {m : ℕ}
    (hs : s.card = m) :
    (Finset.univ.filter fun j : Fin m ↦ baseEmb hs j ∈ S).map (baseEmb hs) = S ∩ s := by
  ext a
  simp only [mem_map, mem_filter, mem_univ, true_and, mem_inter]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hjS, rfl⟩
    exact ⟨hjS, (baseEquivFin hs j).2⟩
  · rintro ⟨haS, has⟩
    obtain ⟨j, rfl⟩ := (mem_range_baseEmb_iff hs).mpr has
    exact ⟨j, haS, rfl⟩

/-- Every `ι`-semi-intersecting family `𝒮` on base sets of sizes `n i` yields an `𝒮.card`-clique
in `SimpleGraph.piXorProd (fun i ↦ SimpleGraph.kneserGraph (Fin (n i)) k)`. -/
theorem exists_isNClique_piXorProd_of_isSemiIntersecting {ι α : Type*} [Fintype ι]
    [DecidableEq α] {A : ι → Finset α} {n : ι → ℕ} {k : ℕ} {𝒮 : Finset (Finset α)}
    (h𝒮 : IsSemiIntersecting A k 𝒮) (hcard : ∀ i, (A i).card = n i) :
    ∃ C, (piXorProd fun i ↦ kneserGraph (Fin (n i)) k).IsNClique 𝒮.card C := by
  classical
  let emb (i : ι) : Fin (n i) ↪ α := baseEmb (hcard i)
  let pull (S : Finset α) (i : ι) : Finset (Fin (n i)) :=
    Finset.univ.filter fun j ↦ emb i j ∈ S
  have hmap (S : Finset α) (i : ι) : (pull S i).map (emb i) = S ∩ A i :=
    map_pullBack_eq_inter (hcard i)
  have hpull_card (S : {S : Finset α // S ∈ 𝒮}) (i : ι) : (pull S.1 i).card = k := by
    rw [← card_map (emb i), hmap, h𝒮.card_inter_eq S.2 i]
  let toVert (S : {S : Finset α // S ∈ 𝒮}) : ∀ i, {s : Finset (Fin (n i)) // s.card = k} :=
    fun i ↦ ⟨pull S.1 i, hpull_card S i⟩
  have htoVert_inj : Injective toVert := by
    intro S T hST
    refine Subtype.ext ?_
    rw [← biUnion_inter_eq_of_subset (h𝒮.subset_biUnion S.2),
      ← biUnion_inter_eq_of_subset (h𝒮.subset_biUnion T.2)]
    refine biUnion_congr rfl fun i _ ↦ ?_
    have hi := congrArg Subtype.val (congrFun hST i)
    rw [← hmap S.1 i, ← hmap T.1 i]
    exact congrArg (Finset.map (emb i)) hi
  let C := 𝒮.attach.map ⟨toVert, htoVert_inj⟩
  refine ⟨C, fun x hx y hy hxy ↦ ?_, by simp [C]⟩
  obtain ⟨S, -, rfl⟩ := mem_map.mp (mem_coe.mp hx)
  obtain ⟨T, -, rfl⟩ := mem_map.mp (mem_coe.mp hy)
  dsimp only [Function.Embedding.coeFn_mk] at hxy ⊢
  have hST : S.1 ≠ T.1 := fun heq ↦ hxy (congrArg toVert (Subtype.ext heq))
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exfalso
    apply hST
    rw [← biUnion_inter_eq_of_subset (h𝒮.subset_biUnion S.2),
      ← biUnion_inter_eq_of_subset (h𝒮.subset_biUnion T.2)]
    refine biUnion_congr rfl fun i _ ↦ ?_
    have hS0 := card_eq_zero.mp (h𝒮.card_inter_eq S.2 i)
    have hT0 := card_eq_zero.mp (h𝒮.card_inter_eq T.2 i)
    exact hS0.trans hT0.symm
  · rw [piXorProd_adj_iff_odd_card_filter]
    have heqF : (Finset.univ.filter fun i ↦
        (kneserGraph (Fin (n i)) k).Adj (toVert S i) (toVert T i)) =
        Finset.univ.filter fun i ↦ Disjoint (S.1 ∩ A i) (T.1 ∩ A i) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, kneserGraph_adj_iff_disjoint hk]
      change Disjoint (pull S.1 i) (pull T.1 i) ↔ Disjoint (S.1 ∩ A i) (T.1 ∩ A i)
      rw [← hmap S.1 i, ← hmap T.1 i, disjoint_map]
    rw [heqF]
    exact h𝒮.odd_card_disjoint S.2 T.2 hST

/-- The cardinality of an `ι`-semi-intersecting family on base sets of sizes `n i` is at most
the clique number of `SimpleGraph.piXorProd (fun i ↦ SimpleGraph.kneserGraph (Fin (n i)) k)`. -/
theorem card_le_piXorProd_cliqueNum_of_isSemiIntersecting {ι α : Type*} [Fintype ι]
    [DecidableEq α] {A : ι → Finset α} {n : ι → ℕ} {k : ℕ} {𝒮 : Finset (Finset α)}
    (h𝒮 : IsSemiIntersecting A k 𝒮) (hcard : ∀ i, (A i).card = n i) :
    𝒮.card ≤ (piXorProd fun i ↦ kneserGraph (Fin (n i)) k).cliqueNum := by
  obtain ⟨C, hC⟩ := exists_isNClique_piXorProd_of_isSemiIntersecting h𝒮 hcard
  exact hC.card_eq ▸ hC.isClique.card_le_cliqueNum

/-- Given any pairwise disjoint base sets `A : ι → Finset α` with `(A i).card = n i`, every
`m`-clique in `SimpleGraph.piXorProd (fun i ↦ SimpleGraph.kneserGraph (Fin (n i)) k)` yields an
`ι`-semi-intersecting family `𝒮` of cardinality `m` (including `k = 0` and empty `ι`). -/
theorem exists_isSemiIntersecting_of_isNClique_piXorProd {ι α : Type*} [Fintype ι]
    [DecidableEq α] {A : ι → Finset α} {n : ι → ℕ} {k m : ℕ}
    (hdisj : Pairwise (Disjoint on A)) (hcard : ∀ i, (A i).card = n i)
    {C : Finset (∀ i, {s : Finset (Fin (n i)) // s.card = k})}
    (hC : (piXorProd fun i ↦ kneserGraph (Fin (n i)) k).IsNClique m C) :
    ∃ 𝒮 : Finset (Finset α), IsSemiIntersecting A k 𝒮 ∧ 𝒮.card = m := by
  classical
  let emb (i : ι) : Fin (n i) ↪ α := baseEmb (hcard i)
  let toSet (x : ∀ i, {s : Finset (Fin (n i)) // s.card = k}) : Finset α :=
    Finset.univ.biUnion fun i ↦ (x i).1.map (emb i)
  have hsub_A (x : ∀ i, {s : Finset (Fin (n i)) // s.card = k}) (i : ι) :
      (x i).1.map (emb i) ⊆ A i := by
    intro a ha
    obtain ⟨j, -, rfl⟩ := mem_map.mp ha
    exact (baseEquivFin (hcard i) j).2
  have hinter (x : ∀ i, {s : Finset (Fin (n i)) // s.card = k}) (i : ι) :
      toSet x ∩ A i = (x i).1.map (emb i) := by
    ext a
    simp only [toSet, mem_inter, mem_biUnion, mem_univ, true_and]
    refine ⟨?_, fun ha ↦ ⟨⟨i, ha⟩, hsub_A x i ha⟩⟩
    rintro ⟨⟨j, haj⟩, hai⟩
    by_cases hij : j = i
    · subst hij; exact haj
    · exact absurd hai (disjoint_left.mp (hdisj hij) (hsub_A x j haj))
  have htoSet_inj : Injective toSet := by
    intro x y hxy
    funext i
    have hi := congrArg (· ∩ A i) hxy
    rw [hinter x i, hinter y i] at hi
    exact Subtype.ext (Finset.map_injective (emb i) hi)
  let 𝒮 := C.map ⟨toSet, htoSet_inj⟩
  refine ⟨𝒮, ⟨hdisj, ?_, ?_⟩, by simp [𝒮, hC.card_eq]⟩
  · intro S hS
    obtain ⟨x, _, rfl⟩ := mem_map.mp hS
    dsimp only [Function.Embedding.coeFn_mk]
    refine ⟨?_, fun i ↦ by rw [hinter x i, card_map, (x i).2]⟩
    intro a ha
    obtain ⟨i, -, hai⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨i, mem_univ i, hsub_A x i hai⟩
  · intro S hS T hT hST
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hS
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hT
    dsimp only [Function.Embedding.coeFn_mk] at hST ⊢
    have hxy : x ≠ y := fun heq ↦ hST (congrArg toSet heq)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exfalso
      apply hxy
      funext i
      exact Subtype.ext ((card_eq_zero.mp (x i).2).trans (card_eq_zero.mp (y i).2).symm)
    · have hadj := hC.isClique (mem_coe.mpr hx) (mem_coe.mpr hy) hxy
      rw [piXorProd_adj_iff_odd_card_filter] at hadj
      have heqF : (Finset.univ.filter fun i ↦ Disjoint (toSet x ∩ A i) (toSet y ∩ A i)) =
          Finset.univ.filter fun i ↦ (kneserGraph (Fin (n i)) k).Adj (x i) (y i) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, kneserGraph_adj_iff_disjoint hk, hinter x i,
          hinter y i, disjoint_map]
      rwa [heqF]

/-- Exact equivalence between the existence of an `m`-clique in
`SimpleGraph.piXorProd (fun i ↦ SimpleGraph.kneserGraph (Fin (n i)) k)` and the existence of an
`m`-element semi-intersecting family on pairwise disjoint base sets of sizes `n i`. -/
theorem isNClique_piXorProd_kneserGraph_iff_exists_isSemiIntersecting
    {ι α : Type*} [Fintype ι] [DecidableEq α] {A : ι → Finset α} {n : ι → ℕ} {k m : ℕ}
    (hdisj : Pairwise (Disjoint on A)) (hcard : ∀ i, (A i).card = n i) :
    (∃ C, (piXorProd fun i ↦ kneserGraph (Fin (n i)) k).IsNClique m C) ↔
      ∃ 𝒮 : Finset (Finset α), IsSemiIntersecting A k 𝒮 ∧ 𝒮.card = m :=
  ⟨fun ⟨_, hC⟩ ↦ exists_isSemiIntersecting_of_isNClique_piXorProd hdisj hcard hC,
    fun ⟨_, h𝒮, hm⟩ ↦ hm ▸ exists_isNClique_piXorProd_of_isSemiIntersecting h𝒮 hcard⟩

/-- Every `ι`-semi-intersecting family with `|ι| = ℓ` and `|A i| = n` has cardinality at most
`kneserXorCliqueNum ℓ n k`. -/
theorem card_le_kneserXorCliqueNum_of_isSemiIntersecting {ι α : Type*} [Fintype ι]
    [DecidableEq α] {A : ι → Finset α} {ℓ n k : ℕ} {𝒮 : Finset (Finset α)}
    (h𝒮 : IsSemiIntersecting A k 𝒮) (hℓ : Fintype.card ι = ℓ) (hcard : ∀ i, (A i).card = n) :
    𝒮.card ≤ kneserXorCliqueNum ℓ n k := by
  have hiso : (piXorProd fun _ : ι ↦ kneserGraph (Fin n) k) ≃g
      (kneserGraph (Fin n) k).xorPow ℓ :=
    piXorProdCongr (Fintype.equivFinOfCardEq hℓ) fun _ ↦ SimpleGraph.Iso.refl
  have hcl : (piXorProd fun _ : ι ↦ kneserGraph (Fin n) k).cliqueNum =
      kneserXorCliqueNum ℓ n k := by
    rw [kneserXorCliqueNum_def, xorPow_def]
    exact cliqueNum_eq_of_iso hiso
  exact hcl ▸ card_le_piXorProd_cliqueNum_of_isSemiIntersecting h𝒮 hcard

/-- Realization of the clique number of
`SimpleGraph.piXorProd (fun i ↦ SimpleGraph.kneserGraph (Fin (n i)) k)` by a semi-intersecting
family on the canonical disjoint union `Σ i, Fin (n i)`. -/
theorem exists_isSemiIntersecting_card_eq_piXorProd_cliqueNum {ι : Type*} [Fintype ι]
    [DecidableEq ι] (n : ι → ℕ) (k : ℕ) :
    ∃ 𝒮 : Finset (Finset (Σ i, Fin (n i))),
      IsSemiIntersecting (fun i ↦ Finset.univ.map ⟨Sigma.mk i, sigma_mk_injective⟩) k 𝒮 ∧
        𝒮.card = (piXorProd fun i ↦ kneserGraph (Fin (n i)) k).cliqueNum := by
  let A : ι → Finset (Σ i, Fin (n i)) :=
    fun i ↦ Finset.univ.map ⟨Sigma.mk i, sigma_mk_injective⟩
  have hdisj : Pairwise (Disjoint on A) := by
    intro i j hij
    refine disjoint_left.mpr fun x hxi hxj ↦ ?_
    obtain ⟨u, -, rfl⟩ := mem_map.mp hxi
    obtain ⟨v, -, hv⟩ := mem_map.mp hxj
    exact hij (congrArg Sigma.fst hv).symm
  have hcard : ∀ i, (A i).card = n i := fun i ↦ by simp [A]
  obtain ⟨C, hC⟩ := (piXorProd fun i ↦ kneserGraph (Fin (n i)) k).exists_isNClique_cliqueNum
  exact exists_isSemiIntersecting_of_isNClique_piXorProd hdisj hcard hC

/-- Realization of `kneserXorCliqueNum ℓ n k` by an `ℓ`-semi-intersecting family on the
canonical product blocks `Fin ℓ × Fin n`. -/
theorem exists_isSemiIntersecting_card_eq_kneserXorCliqueNum (ℓ n k : ℕ) :
    ∃ 𝒮 : Finset (Finset (Fin ℓ × Fin n)),
      IsSemiIntersecting
        (fun i : Fin ℓ ↦ Finset.univ.map ⟨Prod.mk i, Prod.mk_right_injective i⟩) k 𝒮 ∧
        𝒮.card = kneserXorCliqueNum ℓ n k := by
  let A : Fin ℓ → Finset (Fin ℓ × Fin n) :=
    fun i ↦ Finset.univ.map ⟨Prod.mk i, Prod.mk_right_injective i⟩
  have hdisj : Pairwise (Disjoint on A) := by
    intro i j hij
    refine disjoint_left.mpr fun x hxi hxj ↦ ?_
    obtain ⟨u, -, rfl⟩ := mem_map.mp hxi
    obtain ⟨v, -, hv⟩ := mem_map.mp hxj
    exact hij (congrArg Prod.fst hv).symm
  have hcard : ∀ i, (A i).card = n := fun i ↦ by simp [A]
  obtain ⟨C, hC⟩ := ((kneserGraph (Fin n) k).xorPow ℓ).exists_isNClique_cliqueNum
  rw [← kneserXorCliqueNum_def] at hC
  exact exists_isSemiIntersecting_of_isNClique_piXorProd hdisj hcard
    (by simpa only [xorPow_def] using hC)

end SemiIntersecting

/-! ### 3. Base Case `f_2(n, 1) = n` and Concrete Witnesses -/

private lemma card_le_of_isSemiIntersecting_fin_two_one {α : Type*} [DecidableEq α]
    {A : Fin 2 → Finset α} {𝒮 : Finset (Finset α)} (h𝒮 : IsSemiIntersecting A 1 𝒮)
    {n : ℕ} (hA0 : (A 0).card ≤ n) (hA1 : (A 1).card ≤ n) : 𝒮.card ≤ n := by
  classical
  rcases 𝒮.eq_empty_or_nonempty with rfl | ⟨S₀, hS₀⟩
  · simp
  · have hinter_eq (S T : Finset α) (hS : S ∈ 𝒮) (hT : T ∈ 𝒮) :
        S ∩ A 0 = T ∩ A 0 ∨ S ∩ A 1 = T ∩ A 1 := by
      by_cases hST : S = T
      · subst hST; exact Or.inl rfl
      · have hodd := h𝒮.odd_card_disjoint hS hT hST
        let F := Finset.univ.filter fun i : Fin 2 ↦ Disjoint (S ∩ A i) (T ∩ A i)
        have hnot_both : ¬ (Disjoint (S ∩ A 0) (T ∩ A 0) ∧ Disjoint (S ∩ A 1) (T ∩ A 1)) := by
          intro ⟨h0, h1⟩
          have hF : F = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦ by
            fin_cases i <;> simp [F, h0, h1]
          have hcard2 : F.card = 2 := by rw [hF]; decide
          rw [hcard2] at hodd
          exact (by decide : ¬ Odd 2) hodd
        have not_disj_eq {u v : Finset α} (hu : u.card = 1) (hv : v.card = 1)
            (hnd : ¬ Disjoint u v) : u = v := by
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hu
          obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hv
          subst ha; subst hb
          by_contra hne
          exact hnd (Finset.disjoint_singleton.mpr fun hab ↦ hne (congrArg _ hab))
        by_cases h0 : Disjoint (S ∩ A 0) (T ∩ A 0)
        · exact Or.inr (not_disj_eq (h𝒮.card_inter_eq hS 1) (h𝒮.card_inter_eq hT 1)
            fun h1 ↦ hnot_both ⟨h0, h1⟩)
        · exact Or.inl (not_disj_eq (h𝒮.card_inter_eq hS 0) (h𝒮.card_inter_eq hT 0) h0)
    have hsplit : (∀ T ∈ 𝒮, T ∩ A 0 = S₀ ∩ A 0) ∨ (∀ T ∈ 𝒮, T ∩ A 1 = S₀ ∩ A 1) := by
      by_cases h0 : ∀ T ∈ 𝒮, T ∩ A 0 = S₀ ∩ A 0
      · exact Or.inl h0
      · right
        push Not at h0
        obtain ⟨T₁, hT₁, hne0⟩ := h0
        have hT₁1 : T₁ ∩ A 1 = S₀ ∩ A 1 := (hinter_eq T₁ S₀ hT₁ hS₀).resolve_left hne0
        intro T hT
        by_contra hne1
        have hTS₀ : T ∩ A 0 = S₀ ∩ A 0 := (hinter_eq T S₀ hT hS₀).resolve_right hne1
        have hTT₁ : T ∩ A 0 = T₁ ∩ A 0 :=
          (hinter_eq T T₁ hT hT₁).resolve_right (fun heq ↦ hne1 (heq.trans hT₁1))
        exact hne0 (hTT₁.symm.trans hTS₀)
    have hmem_pair (S : Finset α) (hS : S ∈ 𝒮) : S = (S ∩ A 0) ∪ (S ∩ A 1) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim And.left And.left⟩
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (h𝒮.subset_biUnion hS hx)
      fin_cases i
      · exact Or.inl ⟨hx, hi⟩
      · exact Or.inr ⟨hx, hi⟩
    have hbound (j : Fin 2) (hfix : ∀ T ∈ 𝒮, T ∩ A (1 - j) = S₀ ∩ A (1 - j)) :
        𝒮.card ≤ (A j).card := by
      let f : {T : Finset α // T ∈ 𝒮} → α := fun T ↦
        (Finset.card_eq_one.mp (h𝒮.card_inter_eq T.2 j)).choose
      have hf_spec (T : {T : Finset α // T ∈ 𝒮}) : T.1 ∩ A j = {f T} :=
        (Finset.card_eq_one.mp (h𝒮.card_inter_eq T.2 j)).choose_spec
      have hf_mem (T : {T : Finset α // T ∈ 𝒮}) : f T ∈ A j := by
        have hmem : f T ∈ T.1 ∩ A j := by rw [hf_spec T]; exact Finset.mem_singleton_self _
        exact (Finset.mem_inter.mp hmem).2
      have hf_inj : Injective f := by
        intro T₁ T₂ hfeq
        refine Subtype.ext ?_
        rw [hmem_pair T₁.1 T₁.2, hmem_pair T₂.1 T₂.2]
        have h01 : T₁.1 ∩ A j = T₂.1 ∩ A j := by rw [hf_spec T₁, hf_spec T₂, hfeq]
        have h10 : T₁.1 ∩ A (1 - j) = T₂.1 ∩ A (1 - j) :=
          (hfix T₁.1 T₁.2).trans (hfix T₂.1 T₂.2).symm
        fin_cases j
        · exact congrArg₂ (· ∪ ·) h01 h10
        · exact congrArg₂ (· ∪ ·) h10 h01
      calc
        𝒮.card = 𝒮.attach.card := (Finset.card_attach).symm
        _ = (𝒮.attach.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ (A j).card := Finset.card_le_card fun a ha ↦ by
          obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp ha
          exact hf_mem T
    rcases hsplit with h0 | h1
    · exact (hbound 1 h0).trans hA1
    · exact (hbound 0 h1).trans hA0

/-- Exact value for the `2`-nd XOR power of complete graphs: `f_2(n, 1) = n`. -/
theorem kneserXorCliqueNum_two_one (n : ℕ) : kneserXorCliqueNum 2 n 1 = n := by
  refine le_antisymm ?_ ?_
  · obtain ⟨𝒮, h𝒮, hcard⟩ := exists_isSemiIntersecting_card_eq_kneserXorCliqueNum 2 n 1
    rw [← hcard]
    exact card_le_of_isSemiIntersecting_fin_two_one h𝒮 (by simp) (by simp)
  · simpa using div_le_kneserXorCliqueNum_two (n := n) (k := 1) le_rfl

/-- Non-vacuity and sharpness witness on `Fin 2 × Fin 2`:
1. The `2`-element family `{{(0, 0), (1, 0)}, {(0, 0), (1, 1)}}` is `2`-semi-intersecting with
   `k = 1`, attaining `f_2(2, 1) = 2`.
2. The `2`-element family `{{(0, 0), (1, 0)}, {(0, 1), (1, 1)}}` is NOT `2`-semi-intersecting
   (its members are disjoint on both base sets, an even count `2`).
3. At `k = 0`, `{∅}` is `2`-semi-intersecting yet NOT `Set.Intersecting`, witnessing the sharpness
   of `1 ≤ k` in `IsSemiIntersecting.isIntersecting_of_even`. -/
theorem finTwo_semiIntersecting_witness :
    let A : Fin 2 → Finset (Fin 2 × Fin 2) :=
      fun i ↦ Finset.univ.map ⟨Prod.mk i, Prod.mk_right_injective i⟩
    let 𝒮pos : Finset (Finset (Fin 2 × Fin 2)) := {{(0, 0), (1, 0)}, {(0, 0), (1, 1)}}
    let 𝒮neg : Finset (Finset (Fin 2 × Fin 2)) := {{(0, 0), (1, 0)}, {(0, 1), (1, 1)}}
    IsSemiIntersecting A 1 𝒮pos ∧ 𝒮pos.card = 2 ∧
      kneserXorCliqueNum 2 2 1 = 2 ∧
      ¬ IsSemiIntersecting A 1 𝒮neg ∧
      IsSemiIntersecting A 0 ({∅} : Finset (Finset (Fin 2 × Fin 2))) ∧
      ¬ (({∅} : Finset (Finset (Fin 2 × Fin 2))) : Set (Finset (Fin 2 × Fin 2))).Intersecting := by
  intro A 𝒮pos 𝒮neg
  have hdisj : Pairwise (Disjoint on A) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  refine ⟨?_, by decide, kneserXorCliqueNum_two_one 2, ?_, ?_, ?_⟩
  · rw [isSemiIntersecting_iff]
    refine ⟨hdisj, ?_, ?_⟩
    · intro S hS
      fin_cases hS <;> decide
    · intro S hS T hT hST
      fin_cases hS <;> fin_cases hT <;> revert hST <;> decide
  · rw [isSemiIntersecting_iff]
    rintro ⟨-, -, hodd⟩
    have h0 := hodd {(0, 0), (1, 0)} (by decide) {(0, 1), (1, 1)} (by decide) (by decide)
    revert h0
    decide
  · rw [isSemiIntersecting_iff]
    refine ⟨hdisj, ?_, ?_⟩
    · intro S hS
      fin_cases hS; decide
    · intro S hS T hT hST
      fin_cases hS; fin_cases hT; exact absurd rfl hST
  · simp [Set.intersecting_singleton]

/-- Sharpness witness for the `1 ≤ k` division guard: `f_2(2, 0) = 1`, whereas totalized natural
number division evaluates `2 / 0 = 0`. -/
theorem kneserXor_finTwo_sharpness_witness :
    kneserXorCliqueNum 2 2 0 = 1 ∧ (2 / 0 : ℕ) = 0 :=
  ⟨kneserXorCliqueNum_zero_right 2 2, Nat.div_zero 2⟩

end Papers.arxiv_2510_01509
