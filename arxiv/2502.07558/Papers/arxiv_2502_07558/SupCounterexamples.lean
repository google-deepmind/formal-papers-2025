module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Savostianov, Michael T. Schaub,
   Nicola Guglielmi, Francesco Tudisco, "Efficient Sparsification of Simplicial Complexes via
   Local Densities of States", arXiv:2502.07558 (v2), https://arxiv.org/abs/2502.07558. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07558.ErrorPropagation

/-!
# Theorem 4.5 Inside-Expectation Supremum Counterexample

Counterexample demonstrating that moving the edge supremum `sup_σ` inside the expectation `𝔼[·]`
in Theorem 4.5 (`\label{thm:error}`, `ex_article.tex`, lines 543–571) fails under the theorem's
`N_z` bound without an additional `log m_{k+1}` factor: on `s` disjoint 3-cycles
`disjointTriangleComplex s = ⨆_{a=1}^s C_3` (`k = 0`, `m_0 = m_1 = 3 s`, `β_0 = s ≤ m_0 / 2`,
unit weights, `lamMax = 3`, `δ_gap = 1`), for every `0 < δ < 1`, the thresholds `M = ⌈24 / δ⌉`
and `N_z = ⌈64 / (π² δ²)⌉` are independent of `s`, and for all sufficiently large `s` every
Rademacher matrix `Z` satisfying the hypotheses of `thm_error_gerRamp_fixed_denom` violates
`𝔼[max_σ |p̂_σ - p_σ|] > δ / m_1`.

## Main declarations

- `Papers.«arxiv-2502.07558».disjointTriangleVertex`,
  `Papers.«arxiv-2502.07558».disjointTriangleFaces`,
  `Papers.«arxiv-2502.07558».disjointTriangleComplex`,
  `Papers.«arxiv-2502.07558».mem_disjointTriangleComplex_iff`,
  `Papers.«arxiv-2502.07558».disjointTriangleComplex_edge_nonempty`,
  `Papers.«arxiv-2502.07558».faceCount_disjointTriangleComplex_zero`,
  `Papers.«arxiv-2502.07558».faceCount_disjointTriangleComplex_one`
- `Papers.«arxiv-2502.07558».counterexample_thm_error_sup_inside_expectation`

## Source correspondence

- `ex_article.tex`: Section 4.4, Theorem 4.5 (`\label{thm:error}`,
  lines 543–571).
-/

public section

noncomputable section

open Finset Matrix MeasureTheory Polynomial ProbabilityTheory
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2502_07558

attribute [local instance] instFintypeRealizationCell

section DisjointTriangleComplex

/-- Vertex index `3 * a + i` in `Fin (3 * s)` for the `i`-th vertex of 3-cycle block `a`. -/
def disjointTriangleVertex (s : ℕ) (a : Fin s) (i : Fin 3) : Fin (3 * s) :=
  ⟨3 * (a : ℕ) + (i : ℕ), by omega⟩

private lemma disjointTriangleVertex_inj {s : ℕ} {a₁ a₂ : Fin s} {i₁ i₂ : Fin 3}
    (h : disjointTriangleVertex s a₁ i₁ = disjointTriangleVertex s a₂ i₂) :
    a₁ = a₂ ∧ i₁ = i₂ := by
  have hv := congrArg Fin.val h
  dsimp only [disjointTriangleVertex] at hv
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private def blockFaces (s : ℕ) (a : Fin s) : Finset (Finset (Fin (3 * s))) :=
  { {disjointTriangleVertex s a 0}, {disjointTriangleVertex s a 1},
    {disjointTriangleVertex s a 2},
    {disjointTriangleVertex s a 0, disjointTriangleVertex s a 1},
    {disjointTriangleVertex s a 0, disjointTriangleVertex s a 2},
    {disjointTriangleVertex s a 1, disjointTriangleVertex s a 2} }

/-- Face set of `s` vertex-disjoint 3-cycles `⨆_{a=1}^s C_3` on `Fin (3 * s)`. -/
def disjointTriangleFaces (s : ℕ) : Finset (Finset (Fin (3 * s))) :=
  Finset.univ.biUnion (blockFaces s)

private lemma nonempty_subset_singleton {α : Type*} {x : α} {τ : Finset α}
    (hτ : τ ⊆ {x}) (hne : τ.Nonempty) : τ = {x} := by
  ext z; constructor
  · intro hz; exact hτ hz
  · intro hz
    rw [Finset.mem_singleton.mp hz]
    obtain ⟨w, hw⟩ := hne
    rwa [Finset.mem_singleton.mp (hτ hw)] at hw

private lemma nonempty_subset_pair {α : Type*} [DecidableEq α] {x y : α} {τ : Finset α}
    (hτ : τ ⊆ {x, y}) (hne : τ.Nonempty) : τ = {x} ∨ τ = {y} ∨ τ = {x, y} := by
  by_cases hx : x ∈ τ <;> by_cases hy : y ∈ τ
  · right; right; ext z
    exact ⟨fun hz ↦ hτ hz, fun hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · rwa [Finset.mem_singleton.mp hz]⟩
  · left; ext z; constructor
    · intro hz
      rcases Finset.mem_insert.mp (hτ hz) with rfl | hzy
      · exact Finset.mem_singleton_self _
      · exact absurd (Finset.mem_singleton.mp hzy ▸ hz) hy
    · intro hz; rwa [Finset.mem_singleton.mp hz]
  · right; left; ext z; constructor
    · intro hz
      rcases Finset.mem_insert.mp (hτ hz) with rfl | hzy
      · exact absurd hz hx
      · exact hzy
    · intro hz; rwa [Finset.mem_singleton.mp hz]
  · exfalso
    obtain ⟨w, hw⟩ := hne
    rcases Finset.mem_insert.mp (hτ hw) with rfl | hwy
    · exact hx hw
    · exact hy (Finset.mem_singleton.mp hwy ▸ hw)

/-- Simplicial complex consisting of `s` disjoint 3-cycles on `Fin (3 * s)`. -/
def disjointTriangleComplex (s : ℕ) : AbstractSimplicialComplex (Fin (3 * s)) where
  faces := disjointTriangleFaces s
  isRelLowerSet_faces := by
    intro σ hσ
    change σ ∈ disjointTriangleFaces s at hσ
    rw [disjointTriangleFaces, Finset.mem_biUnion] at hσ
    obtain ⟨a, _, hmem⟩ := hσ
    have hsub : ∀ τ, τ ⊆ σ → τ.Nonempty → τ ∈ blockFaces s a := by
      intro τ hτ hne
      simp only [blockFaces, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (nonempty_subset_singleton hτ hne)
      · exact Or.inr (Or.inl (nonempty_subset_singleton hτ hne))
      · exact Or.inr (Or.inr (Or.inl (nonempty_subset_singleton hτ hne)))
      · rcases nonempty_subset_pair hτ hne with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rcases nonempty_subset_pair hτ hne with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · rcases nonempty_subset_pair hτ hne with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    have hneσ : σ.Nonempty := by
      simp only [blockFaces, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.singleton_nonempty _
      · exact Finset.singleton_nonempty _
      · exact Finset.singleton_nonempty _
      · exact Finset.insert_nonempty _ _
      · exact Finset.insert_nonempty _ _
      · exact Finset.insert_nonempty _ _
    refine ⟨hneσ, fun τ hτσ hneτ ↦ ?_⟩
    change τ ∈ disjointTriangleFaces s
    rw [disjointTriangleFaces, Finset.mem_biUnion]
    exact ⟨a, Finset.mem_univ a, hsub τ hτσ hneτ⟩
  singleton_mem := by
    intro v
    change ({v} : Finset (Fin (3 * s))) ∈ disjointTriangleFaces s
    rw [disjointTriangleFaces, Finset.mem_biUnion]
    let a : Fin s := ⟨(v : ℕ) / 3, Nat.div_lt_of_lt_mul (by omega)⟩
    refine ⟨a, Finset.mem_univ a, ?_⟩
    have hmod : (v : ℕ) % 3 = 0 ∨ (v : ℕ) % 3 = 1 ∨ (v : ℕ) % 3 = 2 := by omega
    simp only [blockFaces, Finset.mem_insert, Finset.mem_singleton]
    rcases hmod with h0 | h1 | h2
    · left; congr 1; exact Fin.ext (by dsimp [disjointTriangleVertex, a]; omega)
    · right; left; congr 1; exact Fin.ext (by dsimp [disjointTriangleVertex, a]; omega)
    · right; right; left; congr 1; exact Fin.ext (by dsimp [disjointTriangleVertex, a]; omega)

/-- Membership characterization for `disjointTriangleComplex s`. -/
theorem mem_disjointTriangleComplex_iff (s : ℕ) (σ : Finset (Fin (3 * s))) :
    σ ∈ disjointTriangleComplex s ↔
      ∃ a : Fin s,
        σ = {disjointTriangleVertex s a 0} ∨
        σ = {disjointTriangleVertex s a 1} ∨
        σ = {disjointTriangleVertex s a 2} ∨
        σ = {disjointTriangleVertex s a 0, disjointTriangleVertex s a 1} ∨
        σ = {disjointTriangleVertex s a 0, disjointTriangleVertex s a 2} ∨
        σ = {disjointTriangleVertex s a 1, disjointTriangleVertex s a 2} := by
  change σ ∈ disjointTriangleFaces s ↔ _
  simp only [disjointTriangleFaces, Finset.mem_biUnion, Finset.mem_univ, true_and, blockFaces,
    Finset.mem_insert, Finset.mem_singleton]

private def edgePair : Fin 3 → Fin 3 × Fin 3
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (1, 2)

private lemma edgePair_lt (j : Fin 3) : ((edgePair j).1 : ℕ) < (edgePair j).2 := by
  fin_cases j <;> decide

private def dtVert (s : ℕ) (a : Fin s) (i : Fin 3) :
    (disjointTriangleComplex s).RealizationCell 0 :=
  ⟨⟨{disjointTriangleVertex s a i}, by
    rw [mem_disjointTriangleComplex_iff]
    refine ⟨a, ?_⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))⟩, Finset.card_singleton _⟩

private def dtEdge (s : ℕ) (a : Fin s) (j : Fin 3) :
    (disjointTriangleComplex s).RealizationCell 1 :=
  let u := disjointTriangleVertex s a (edgePair j).1
  let v := disjointTriangleVertex s a (edgePair j).2
  have huv : u ≠ v := by
    intro h
    have hlt := edgePair_lt j
    have hv := congrArg Fin.val h
    dsimp only [u, v, disjointTriangleVertex] at hv
    omega
  ⟨⟨{u, v}, by
    rw [mem_disjointTriangleComplex_iff]
    refine ⟨a, ?_⟩
    fin_cases j
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩, Finset.card_pair huv⟩

/-- Nonemptiness of the edge set of `disjointTriangleComplex s` for `0 < s`. -/
theorem disjointTriangleComplex_edge_nonempty {s : ℕ} (hs : 0 < s) :
    Nonempty ((disjointTriangleComplex s).RealizationCell 1) :=
  ⟨dtEdge s ⟨0, hs⟩ 0⟩

private lemma dtVert_inj {s : ℕ} {a₁ a₂ : Fin s} {i₁ i₂ : Fin 3}
    (h : dtVert s a₁ i₁ = dtVert s a₂ i₂) : a₁ = a₂ ∧ i₁ = i₂ := by
  have hval : ({disjointTriangleVertex s a₁ i₁} : Finset (Fin (3 * s))) =
      {disjointTriangleVertex s a₂ i₂} :=
    congrArg (fun c : (disjointTriangleComplex s).RealizationCell 0 ↦ c.1.1) h
  have hmem : disjointTriangleVertex s a₁ i₁ ∈
      ({disjointTriangleVertex s a₂ i₂} : Finset (Fin (3 * s))) := by
    rw [← hval]; exact Finset.mem_singleton_self _
  exact disjointTriangleVertex_inj (Finset.mem_singleton.mp hmem)

private lemma dtVert_surjective (s : ℕ) :
    Function.Surjective (fun p : Fin s × Fin 3 ↦ dtVert s p.1 p.2) := by
  intro c
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp c.2
  let a : Fin s := ⟨(v : ℕ) / 3, Nat.div_lt_of_lt_mul (by omega)⟩
  let i : Fin 3 := ⟨(v : ℕ) % 3, Nat.mod_lt _ (by decide)⟩
  refine ⟨(a, i), AbstractSimplicialComplex.RealizationCell.ext ?_⟩
  rw [hv]
  change ({disjointTriangleVertex s a i} : Finset (Fin (3 * s))) = {v}
  congr 1
  exact Fin.ext (by dsimp [disjointTriangleVertex, a, i]; omega)

private lemma dtEdge_inj {s : ℕ} {a₁ a₂ : Fin s} {j₁ j₂ : Fin 3}
    (h : dtEdge s a₁ j₁ = dtEdge s a₂ j₂) : a₁ = a₂ ∧ j₁ = j₂ := by
  have hval : (dtEdge s a₁ j₁).1.1 = (dtEdge s a₂ j₂).1.1 :=
    congrArg (fun c : (disjointTriangleComplex s).RealizationCell 1 ↦ c.1.1) h
  have hmem1 : disjointTriangleVertex s a₁ (edgePair j₁).1 ∈ (dtEdge s a₂ j₂).1.1 := by
    rw [← hval]; exact Finset.mem_insert_self _ _
  have hmem2 : disjointTriangleVertex s a₁ (edgePair j₁).2 ∈ (dtEdge s a₂ j₂).1.1 := by
    rw [← hval]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [dtEdge, Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
  have ha : a₁ = a₂ := by
    rcases hmem1 with h1 | h1
    · exact (disjointTriangleVertex_inj h1).1
    · exact (disjointTriangleVertex_inj h1).1
  refine ⟨ha, ?_⟩
  subst ha
  fin_cases j₁ <;> fin_cases j₂
  · rfl
  all_goals
    first
    | rfl
    | (exfalso
       rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
       all_goals
         have e1 := congrArg Fin.val (disjointTriangleVertex_inj h1).2
         have e2 := congrArg Fin.val (disjointTriangleVertex_inj h2).2
         dsimp only [edgePair] at e1 e2
         omega)

private lemma dtEdge_surjective (s : ℕ) :
    Function.Surjective (fun p : Fin s × Fin 3 ↦ dtEdge s p.1 p.2) := by
  intro c
  have hc := (mem_disjointTriangleComplex_iff s c.1.1).mp c.1.2
  have hcard : c.1.1.card = 2 := c.2
  obtain ⟨a, hmem⟩ := hc
  rcases hmem with h | h | h | h | h | h
  · exfalso; rw [h, Finset.card_singleton] at hcard; omega
  · exfalso; rw [h, Finset.card_singleton] at hcard; omega
  · exfalso; rw [h, Finset.card_singleton] at hcard; omega
  · exact ⟨(a, 0), AbstractSimplicialComplex.RealizationCell.ext h.symm⟩
  · exact ⟨(a, 1), AbstractSimplicialComplex.RealizationCell.ext h.symm⟩
  · exact ⟨(a, 2), AbstractSimplicialComplex.RealizationCell.ext h.symm⟩

private def dtVertEquiv (s : ℕ) :
    Fin s × Fin 3 ≃ (disjointTriangleComplex s).RealizationCell 0 :=
  Equiv.ofBijective _ ⟨fun _ _ h ↦ Prod.ext (dtVert_inj h).1 (dtVert_inj h).2, dtVert_surjective s⟩

private def dtEdgeEquiv (s : ℕ) :
    Fin s × Fin 3 ≃ (disjointTriangleComplex s).RealizationCell 1 :=
  Equiv.ofBijective _ ⟨fun _ _ h ↦ Prod.ext (dtEdge_inj h).1 (dtEdge_inj h).2, dtEdge_surjective s⟩

/-- Vertex count of `disjointTriangleComplex s` is `3 * s`. -/
theorem faceCount_disjointTriangleComplex_zero (s : ℕ) :
    (disjointTriangleComplex s).faceCount 0 = 3 * s := by
  rw [← card_realizationCell_eq_faceCount, ← Fintype.card_congr (dtVertEquiv s),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Edge count of `disjointTriangleComplex s` is `3 * s`. -/
theorem faceCount_disjointTriangleComplex_one (s : ℕ) :
    (disjointTriangleComplex s).faceCount 1 = 3 * s := by
  rw [← card_realizationCell_eq_faceCount, ← Fintype.card_congr (dtEdgeEquiv s),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

private lemma dtEdge_vertices (s : ℕ) (b : Fin s) (j : Fin 3) :
    (dtEdge s b j).vertexEmbedding 0 = disjointTriangleVertex s b (edgePair j).1 ∧
      (dtEdge s b j).vertexEmbedding 1 = disjointTriangleVertex s b (edgePair j).2 := by
  have hm0 : (dtEdge s b j).vertexEmbedding 0 ∈
      ({disjointTriangleVertex s b (edgePair j).1,
        disjointTriangleVertex s b (edgePair j).2} : Finset (Fin (3 * s))) :=
    (dtEdge s b j).vertexEmbedding_mem 0
  have hm1 : (dtEdge s b j).vertexEmbedding 1 ∈
      ({disjointTriangleVertex s b (edgePair j).1,
        disjointTriangleVertex s b (edgePair j).2} : Finset (Fin (3 * s))) :=
    (dtEdge s b j).vertexEmbedding_mem 1
  have hlt : ((dtEdge s b j).vertexEmbedding 0 : ℕ) < (dtEdge s b j).vertexEmbedding 1 :=
    (dtEdge s b j).strictMono_vertexEmbedding (by decide)
  have hlt_pair : (disjointTriangleVertex s b (edgePair j).1 : ℕ) <
      disjointTriangleVertex s b (edgePair j).2 := by
    have := edgePair_lt j
    dsimp [disjointTriangleVertex]
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm0 hm1
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private lemma dtEdge_faces (s : ℕ) (b : Fin s) (j : Fin 3) :
    (dtEdge s b j).face 0 = dtVert s b (edgePair j).2 ∧
      (dtEdge s b j).face 1 = dtVert s b (edgePair j).1 := by
  obtain ⟨hv0, hv1⟩ := dtEdge_vertices s b j
  have hne : disjointTriangleVertex s b (edgePair j).1 ≠
      disjointTriangleVertex s b (edgePair j).2 := by
    intro h
    have := edgePair_lt j
    have hv := congrArg Fin.val h
    dsimp [disjointTriangleVertex] at hv
    omega
  refine ⟨AbstractSimplicialComplex.RealizationCell.ext ?_,
    AbstractSimplicialComplex.RealizationCell.ext ?_⟩
  · rw [AbstractSimplicialComplex.RealizationCell.face_val, hv0]
    change ({disjointTriangleVertex s b (edgePair j).1,
        disjointTriangleVertex s b (edgePair j).2} : Finset _).erase
      (disjointTriangleVertex s b (edgePair j).1) = {disjointTriangleVertex s b (edgePair j).2}
    ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hz1, rfl | rfl⟩ <;> [exact absurd rfl hz1; rfl]
    · rintro rfl; exact ⟨hne.symm, Or.inr rfl⟩
  · rw [AbstractSimplicialComplex.RealizationCell.face_val, hv1]
    change ({disjointTriangleVertex s b (edgePair j).1,
        disjointTriangleVertex s b (edgePair j).2} : Finset _).erase
      (disjointTriangleVertex s b (edgePair j).2) = {disjointTriangleVertex s b (edgePair j).1}
    ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hz2, rfl | rfl⟩ <;> [rfl; exact absurd rfl hz2]
    · rintro rfl; exact ⟨hne, Or.inl rfl⟩

private lemma boundaryMatrix_disjointTriangle (s : ℕ) (a b : Fin s) (i j : Fin 3) :
    boundaryMatrix (disjointTriangleComplex s) 0 (dtVert s a i) (dtEdge s b j) =
      if a = b then
        match j, i with
        | 0, 0 => -1 | 0, 1 => 1 | 0, 2 => 0
        | 1, 0 => -1 | 1, 1 => 0 | 1, 2 => 1
        | 2, 0 => 0  | 2, 1 => -1 | 2, 2 => 1
      else 0 := by
  obtain ⟨hf0, hf1⟩ := dtEdge_faces s b j
  simp only [boundaryMatrix_apply, TauCeti.OrderedSimplicialChain.boundary_single,
    Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  rw [Fin.sum_univ_two, hf0, hf1]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have hinj : ∀ r₁ r₂ : Fin 3, (dtVert s a r₁ = dtVert s a r₂) ↔ (r₁ = r₂) := fun r₁ r₂ ↦
      ⟨fun h ↦ (dtVert_inj h).2, fun h ↦ by rw [h]⟩
    fin_cases j <;> fin_cases i <;> simp [edgePair, hinj]
  · simp only [hab, ↓reduceIte]
    have hne1 : dtVert s b (edgePair j).2 ≠ dtVert s a i := fun h ↦ hab (dtVert_inj h).1.symm
    have hne2 : dtVert s b (edgePair j).1 ≠ dtVert s a i := fun h ↦ hab (dtVert_inj h).1.symm
    simp [hne1, hne2]

private lemma dt_downLaplacian_apply (s : ℕ) (a b : Fin s) (i j : Fin 3) :
    weightedDownLaplacian (disjointTriangleComplex s)
        (disjointTriangleComplex s).unitSimplicialWeight 1 (dtEdge s a i) (dtEdge s b j) =
      if a = b then
        if i = j then 2
        else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
        else -1
      else 0 := by
  have hW : ∀ m : ℕ, weightDiagMatrix (disjointTriangleComplex s)
      (disjointTriangleComplex s).unitSimplicialWeight m = 1 := fun m ↦ by
    rw [weightDiagMatrix_def]; convert Matrix.diagonal_one with τ; simp
  rw [weightedDownLaplacian_succ, weightedBoundaryMatrix_def, hW 0, hW 1, inv_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_apply,
    ← Fintype.sum_equiv (dtVertEquiv s) _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
  change ∑ c : Fin s, ∑ r : Fin 3,
      boundaryMatrix (disjointTriangleComplex s) 0 (dtVert s c r) (dtEdge s a i) *
        boundaryMatrix (disjointTriangleComplex s) 0 (dtVert s c r) (dtEdge s b j) = _
  simp_rw [boundaryMatrix_disjointTriangle]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> norm_num
    · intro c _ hca; simp [hca]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hca : c = a
    · subst hca; simp [hab]
    · simp [hca]

private lemma dt_scaled_idemp (s : ℕ) :
    let K := disjointTriangleComplex s
    let w := K.unitSimplicialWeight
    let H := kidScaledOperator (weightedDownLaplacian K w 1) 3
    H * H = H := by
  intro K w H
  have hH_def : ∀ x y, H x y =
      (3 : ℝ)⁻¹ * weightedDownLaplacian (disjointTriangleComplex s)
        (disjointTriangleComplex s).unitSimplicialWeight 1 x y := fun x y ↦ by
    dsimp only [H, K, w]
    rw [kidScaledOperator_def, Matrix.smul_apply, smul_eq_mul]
  ext σ₁ σ₂
  obtain ⟨⟨a, i⟩, rfl⟩ := dtEdge_surjective s σ₁
  obtain ⟨⟨b, j⟩, rfl⟩ := dtEdge_surjective s σ₂
  rw [Matrix.mul_apply, ← Fintype.sum_equiv (dtEdgeEquiv s) _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
  change ∑ c : Fin s, ∑ r : Fin 3,
      H (dtEdge s a i) (dtEdge s c r) * H (dtEdge s c r) (dtEdge s b j) =
    H (dtEdge s a i) (dtEdge s b j)
  dsimp only [K] at *
  simp_rw [hH_def, dt_downLaplacian_apply]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · rw [Fin.sum_univ_three]
      simp only [↓reduceIte]
      fin_cases i <;> fin_cases j <;> norm_num
    · intro c _ hca
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp [Ne.symm hca]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · simp only [hab, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hac : a = c
    · subst hac; simp [hab]
    · simp [hac]

private lemma le_one_of_idemp {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.IsHermitian) (hHH : H * H = H) : H ≤ 1 := by
  have hH_symm : Hᵀ = H := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hH
  have hid : (1 - H)ᴴ * (1 - H) = 1 - H := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one,
      hH_symm]
    calc (1 - H) * (1 - H) = 1 - H - H + H * H := by noncomm_ring
      _ = 1 - H := by rw [hHH]; abel
  rw [Matrix.le_iff, ← hid]
  exact Matrix.posSemidef_conjTranspose_mul_self (1 - H)

private lemma eigenvalue_ge_one_of_idemp {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.IsHermitian) (hHH : H * H = H) (i : n) (hne : hH.eigenvalues i ≠ 0) :
    (1 : ℝ) ≤ hH.eigenvalues i := by
  set U : Matrix n n ℝ := ↑hH.eigenvectorUnitary
  set lam : n → ℝ := hH.eigenvalues
  set x : n → ℝ := fun j ↦ U j i
  have hUtU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hx_norm : x ⬝ᵥ x = 1 := by
    simpa [x, dotProduct, Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, conj_trivial]
      using congrFun (congrFun hUtU i) i
  have hH_cfc : H = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * star U := by
    rw [← cfc_id ℝ H, hH.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
  have hUt_x : star U *ᵥ x = Pi.single i 1 := by
    ext k; simpa [x, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply,
      Pi.single_apply, eq_comm] using congrFun (congrFun hUtU k) i
  have hHx : H *ᵥ x = lam i • x := by
    rw [hH_cfc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUt_x]
    ext j
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · simp [x, mul_comm]
    · intro k _ hk; simp [hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsq : (lam i ^ 2) • x = lam i • x := by
    calc (lam i ^ 2) • x = lam i • (lam i • x) := by rw [smul_smul]; ring_nf
      _ = lam i • (H *ᵥ x) := by rw [← hHx]
      _ = H *ᵥ (lam i • x) := (Matrix.mulVec_smul H (lam i) x).symm
      _ = H *ᵥ (H *ᵥ x) := by rw [← hHx]
      _ = (H * H) *ᵥ x := Matrix.mulVec_mulVec x H H
      _ = lam i • x := by rw [hHH, hHx]
  have hlam_sq : lam i ^ 2 = lam i := by
    have hdot := congrArg (fun v ↦ x ⬝ᵥ v) hsq
    simpa [dotProduct_smul, smul_eq_mul, hx_norm] using hdot
  have h01 : lam i = 0 ∨ lam i = 1 := by
    have : lam i * (lam i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases h01 with h0 | h1
  · exact absurd h0 hne
  · exact h1.ge

private lemma eq_zero_of_transpose_mul_eq_zero' {m n : Type*} [Fintype m]
    {X : Matrix m n ℝ} (hX : Xᵀ * X = 0) : X = 0 := by
  ext r c
  have hdiag : (Xᵀ * X) c c = 0 := by rw [hX, Matrix.zero_apply]
  rw [Matrix.mul_apply] at hdiag
  simp only [Matrix.transpose_apply] at hdiag
  by_contra hrc
  have hpos : 0 < ∑ i : m, X i c * X i c :=
    Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨r, Finset.mem_univ r, mul_self_pos.mpr hrc⟩
  linarith

private lemma moorePenrose_of_scaled_idemp {m n : Type*} [Fintype m] [Fintype n]
    {B : Matrix m n ℝ} {H : Matrix n n ℝ} (hH : H.IsHermitian)
    (hH_eq : H = (1 / 3 : ℝ) • (Bᵀ * B)) (hHH : H * H = H) :
    B.pinv = (1 / 3 : ℝ) • Bᵀ := by
  have hH_symm : Hᵀ = H := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hH
  have hBB_eq : Bᵀ * B = (3 : ℝ) • H := by
    rw [hH_eq, smul_smul]; norm_num
  have hBH_zero : (B * H - B)ᵀ * (B * H - B) = 0 := by
    have h1 : (B * H - B)ᵀ * (B * H - B) =
        Hᵀ * (Bᵀ * B) * H - Hᵀ * (Bᵀ * B) - (Bᵀ * B) * H + Bᵀ * B := by
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_assoc]
      abel
    rw [h1, hH_symm, hBB_eq]
    simp only [Matrix.mul_smul, Matrix.smul_mul, hHH]
    abel
  have hBH : B * H = B := sub_eq_zero.mp (eq_zero_of_transpose_mul_eq_zero' hBH_zero)
  have hHBt : H * Bᵀ = Bᵀ := by
    calc H * Bᵀ = Hᵀ * Bᵀ := by rw [hH_symm]
      _ = (B * H)ᵀ := (Matrix.transpose_mul B H).symm
      _ = Bᵀ := by rw [hBH]
  symm; refine Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc B Bᵀ B, ← Matrix.mul_smul,
      ← hH_eq, hBH]
  · calc ((1 / 3 : ℝ) • Bᵀ) * B * ((1 / 3 : ℝ) • Bᵀ)
        = ((1 / 3 : ℝ) • (Bᵀ * B)) * ((1 / 3 : ℝ) • Bᵀ) := by rw [Matrix.smul_mul]
      _ = H * ((1 / 3 : ℝ) • Bᵀ) := by rw [← hH_eq]
      _ = (1 / 3 : ℝ) • (H * Bᵀ) := by rw [Matrix.mul_smul]
      _ = (1 / 3 : ℝ) • Bᵀ := by rw [hHBt]
  · change (B * ((1 / 3 : ℝ) • Bᵀ))ᴴ = B * ((1 / 3 : ℝ) • Bᵀ)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · change (((1 / 3 : ℝ) • Bᵀ) * B)ᴴ = ((1 / 3 : ℝ) • Bᵀ) * B
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.smul_mul, ← hH_eq, hH_symm]

private lemma dt_moorePenrose_eq (s : ℕ) :
    let K := disjointTriangleComplex s
    let w := K.unitSimplicialWeight
    let B := weightedBoundaryMatrix K w 0
    B.pinv = (1 / 3 : ℝ) • Bᵀ := by
  intro K w B
  set H := kidScaledOperator (weightedDownLaplacian K w 1) 3
  have hH_eq : H = (1 / 3 : ℝ) • (Bᵀ * B) := by
    rw [show H = kidScaledOperator (weightedDownLaplacian K w 1) 3 from rfl,
      kidScaledOperator_def, weightedDownLaplacian_succ,
      show B = weightedBoundaryMatrix K w 0 from rfl]
    norm_num
  exact moorePenrose_of_scaled_idemp
    (posSemidef_kidScaledOperator_down K w 0 (by norm_num)).isHermitian hH_eq (dt_scaled_idemp s)

private lemma dt_ger_vals (s : ℕ) (hs : 0 < s) :
    let K := disjointTriangleComplex s
    let w := K.unitSimplicialWeight
    (∀ σ, weightedGER K w 0 σ = 2 / 3) ∧
      (∑ σ : K.RealizationCell 1, weightedGER K w 0 σ = 2 * (s : ℝ)) ∧
      (∀ σ, gerSamplingProb K w 0 σ = 1 / (3 * (s : ℝ))) ∧
      K.bettiNumber ℝ 0 = s := by
  intro K w
  have hw : K.IsPositiveSimplicialWeight w :=
    K.isPositiveSimplicialWeight_unitSimplicialWeight
  have hger : ∀ σ, weightedGER K w 0 σ = 2 / 3 := fun σ ↦ by
    obtain ⟨⟨a, j⟩, rfl⟩ := dtEdge_surjective s σ
    rw [weightedGER_def, weightedUpLaplacian_def, transpose_mul_pinv_mul_self_mul,
      dt_moorePenrose_eq s, Matrix.smul_mul, ← weightedDownLaplacian_succ, Matrix.smul_apply,
      smul_eq_mul, dt_downLaplacian_apply]
    simp only [↓reduceIte]
    norm_num
  have hsum : ∑ σ : K.RealizationCell 1, weightedGER K w 0 σ = 2 * (s : ℝ) := by
    simp only [hger, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [card_realizationCell_eq_faceCount, faceCount_disjointTriangleComplex_one,
      Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hprob : ∀ σ, gerSamplingProb K w 0 σ = 1 / (3 * (s : ℝ)) := fun σ ↦ by
    rw [gerSamplingProb_def, hger, hsum]
    have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
    field_simp [hs0]
  have hbetti : K.bettiNumber ℝ 0 = s := by
    have halt := sum_weightedGER_eq_alternating_range K hw 0
    rw [hsum, Finset.sum_range_one, Nat.sub_zero, pow_zero, one_mul,
      faceCount_disjointTriangleComplex_zero, Nat.cast_mul, Nat.cast_ofNat] at halt
    exact_mod_cast (by linarith : (K.bettiNumber ℝ 0 : ℝ) = s)
  exact ⟨hger, hsum, hprob, hbetti⟩

end DisjointTriangleComplex

section Theorem45SupCounterexample

private lemma measurable_finset_sup' {Ω α : Type*} [MeasurableSpace Ω] {s : Finset α}
    (hs : s.Nonempty) (φ : α → Ω → ℝ) (hφ : ∀ a ∈ s, Measurable (φ a)) :
    Measurable (fun ω ↦ s.sup' hs (fun a ↦ φ a ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s _ ih =>
    by_cases hse : s.Nonempty
    · have hrew : (fun ω ↦ (insert a s).sup' (Finset.insert_nonempty a s) (fun b ↦ φ b ω)) =
          fun ω ↦ max (φ a ω) (s.sup' hse (fun b ↦ φ b ω)) := by
        funext ω; exact Finset.sup'_insert hse (fun b ↦ φ b ω)
      rw [hrew]
      exact (hφ a (Finset.mem_insert_self a s)).max
        (ih hse fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb))
    · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hse
      simpa using hφ a (Finset.mem_insert_self a ∅)

private lemma aeval_eq_of_idemp {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hHH : H * H = H) (P : ℝ[X]) :
    Polynomial.aeval H P = P.eval 0 • (1 : Matrix n n ℝ) + (P.eval 1 - P.eval 0) • H := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add, hp, hq, add_smul]
    have hsub : (p.eval 1 + q.eval 1 - (p.eval 0 + q.eval 0)) • H =
        (p.eval 1 - p.eval 0) • H + (q.eval 1 - q.eval 0) • H := by
      rw [← add_smul]; congr 1; ring
    rw [hsub]; abel
  | monomial k a =>
    cases k with
    | zero =>
      simp only [Polynomial.monomial_zero_left, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        Polynomial.eval_C, sub_self, zero_smul, add_zero]
    | succ m =>
      have hpow : H ^ (m + 1) = H := by
        clear a
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, ih, hHH]
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, hpow]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (Nat.succ_ne_zero m), one_pow, mul_zero, mul_one, zero_smul, sub_zero, zero_add]

private lemma korovkinChebyshevPoly_eval_zero_of_odd' {g : ℝ → ℝ}
    (hg_odd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, g (-x) = -g x) (M : ℕ) :
    (korovkinChebyshevPoly M g).eval 0 = 0 := by
  rw [korovkinChebyshevPoly_def, chebyshevCoeff_even_eq_zero_of_odd hg_odd Even.zero,
    Polynomial.eval_add, Polynomial.eval_C, mul_zero, zero_add]
  have hms := map_sum (Polynomial.evalRingHom (0 : ℝ))
    (fun m : ℕ ↦ Polynomial.C (korovkinCoeff M m * chebyshevCoeff g m) *
      Polynomial.Chebyshev.T ℝ m) (Finset.Icc 1 M)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] at hms
  rw [hms]; refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hm : Even m
  · rw [chebyshevCoeff_even_eq_zero_of_odd hg_odd hm, mul_zero, zero_mul]
  · obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hm
    have hT0 : (Polynomial.Chebyshev.T ℝ ((2 * r + 1 : ℕ) : ℤ)).eval (0 : ℝ) = 0 :=
      Polynomial.Chebyshev.T_eval_zero_of_odd (R := ℝ) ⟨(r : ℤ), by push_cast; ring⟩
    rw [hT0, mul_zero]

private lemma rademacher_prob_eq_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hmeas : Measurable X) (hmean : ∫ ω, X ω ∂P = 0)
    (hrad : ∀ᵐ ω ∂P, X ω ^ 2 = 1) :
    P.real {ω | X ω = 1} = 1 / 2 ∧ P.real {ω | X ω = -1} = 1 / 2 := by
  let A : Set Ω := {ω | X ω = 1}
  let B : Set Ω := {ω | X ω = -1}
  have hA : MeasurableSet A := hmeas (measurableSet_singleton 1)
  have hB : MeasurableSet B := hmeas (measurableSet_singleton (-1))
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
    change X ω = 1 at h1; change X ω = -1 at h2; linarith
  have hae_mem : ∀ᵐ ω ∂P, ω ∈ A ∪ B := by
    filter_upwards [hrad] with ω hω
    exact sq_eq_one_iff.mp hω
  have hunion_one : P.real (A ∪ B) = 1 := by
    have huniv : A ∪ B =ᵐ[P] (Set.univ : Set Ω) := by
      filter_upwards [hae_mem] with ω hω
      exact iff_of_true hω (Set.mem_univ ω)
    exact (measureReal_congr huniv).trans probReal_univ
  have hsum : P.real A + P.real B = 1 := by
    rw [← measureReal_union hAB hB, hunion_one]
  have hX_ae : X =ᵐ[P] fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω +
      B.indicator (fun _ ↦ (-1 : ℝ)) ω := by
    filter_upwards [hrad] with ω hω
    rcases sq_eq_one_iff.mp hω with h1 | h1
    · have ha : ω ∈ A := h1
      have hb : ω ∉ B := Set.disjoint_left.mp hAB ha
      rw [Set.indicator_of_mem ha, Set.indicator_of_notMem hb, h1, add_zero]
    · have hb : ω ∈ B := h1
      have ha : ω ∉ A := Set.disjoint_right.mp hAB hb
      rw [Set.indicator_of_notMem ha, Set.indicator_of_mem hb, h1, zero_add]
  have hint_eq : ∫ ω, X ω ∂P = P.real A - P.real B := by
    rw [integral_congr_ae hX_ae, integral_add
      ((integrable_const (1 : ℝ)).indicator hA) ((integrable_const (-1 : ℝ)).indicator hB),
      integral_indicator_const _ hA, integral_indicator_const _ hB, smul_eq_mul, smul_eq_mul]
    ring
  rw [hmean] at hint_eq
  exact ⟨by linarith, by linarith⟩

private lemma dt_sup_expectation_lower {δ : ℝ} (hδ0 : 0 < δ) (M Nz : ℕ)
    (hM_eq : M = Nat.ceil (24 / δ)) (hNz_eq : Nz = Nat.ceil (64 / (Real.pi ^ 2 * δ ^ 2)))
    (s : ℕ) (hs_pos : 0 < s) (hs_pow : (1 - (1 / 8 : ℝ) ^ Nz) ^ s < 1 - δ) :
    (disjointTriangleComplex s).IsPositiveSimplicialWeight
      (disjointTriangleComplex s).unitSimplicialWeight ∧
    signedSimplexCount (disjointTriangleComplex s) ((0 : ℕ) - 1 : ℤ) +
        ((disjointTriangleComplex s).bettiNumber ℝ 0 : ℝ) ≤
      ((disjointTriangleComplex s).faceCount 0 : ℝ) / 2 ∧
    0 < (disjointTriangleComplex s).faceCount 0 ∧
    0 < (disjointTriangleComplex s).faceCount 1 ∧
    weightedDownLaplacian (disjointTriangleComplex s)
        (disjointTriangleComplex s).unitSimplicialWeight 1 ≤ (3 : ℝ) • 1 ∧
    (∀ i,
      (posSemidef_kidScaledOperator_down (disjointTriangleComplex s)
        (disjointTriangleComplex s).unitSimplicialWeight 0 (lamMax := 3)
        (by norm_num)).isHermitian.eigenvalues i ≠ 0 →
      (1 : ℝ) ≤
        (posSemidef_kidScaledOperator_down (disjointTriangleComplex s)
          (disjointTriangleComplex s).unitSimplicialWeight 0 (lamMax := 3)
          (by norm_num)).isHermitian.eigenvalues i) ∧
    1 ≤ M ∧
    24 * (1 / (1 : ℝ)) *
      (((disjointTriangleComplex s).faceCount 1 : ℝ) /
        (δ * ((disjointTriangleComplex s).faceCount 0 : ℝ))) ≤ (M : ℝ) ∧
    0 < Nz ∧
    (64 / Real.pi ^ 2) *
      (((disjointTriangleComplex s).faceCount 1 : ℝ) ^ 2 /
        (δ ^ 2 * ((disjointTriangleComplex s).faceCount 0 : ℝ) ^ 2)) ≤ (Nz : ℝ) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (Z : Ω → Matrix ((disjointTriangleComplex s).RealizationCell 1) (Fin Nz) ℝ),
        iIndepFun
          (fun p : (disjointTriangleComplex s).RealizationCell 1 × Fin Nz ↦
            fun ω ↦ Z ω p.1 p.2) P →
        (∀ j c, Measurable fun ω ↦ Z ω j c) →
        (∀ j c, ∫ ω, Z ω j c ∂P = 0) →
        (∀ j c, ∀ᵐ ω ∂P, (Z ω j c) ^ 2 = 1) →
        let pHat := fun ω σ ↦
          kidKPMDiagEst (gerRamp 1) M Nz
            (kidScaledOperator
              (weightedDownLaplacian (disjointTriangleComplex s)
                (disjointTriangleComplex s).unitSimplicialWeight 1) 3) (Z ω) σ /
            ∑ τ : (disjointTriangleComplex s).RealizationCell 1,
              weightedGER (disjointTriangleComplex s)
                (disjointTriangleComplex s).unitSimplicialWeight 0 τ
        δ / ((disjointTriangleComplex s).faceCount 1 : ℝ) <
          ∫ ω, Finset.univ.sup'
            (Finset.univ_nonempty_iff.mpr (disjointTriangleComplex_edge_nonempty hs_pos))
            (fun σ : (disjointTriangleComplex s).RealizationCell 1 ↦
              |pHat ω σ -
                gerSamplingProb (disjointTriangleComplex s)
                  (disjointTriangleComplex s).unitSimplicialWeight 0 σ|) ∂P) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (Z : Ω → Matrix ((disjointTriangleComplex s).RealizationCell 1) (Fin Nz) ℝ),
        IsProbabilityMeasure P ∧
        iIndepFun
          (fun p : (disjointTriangleComplex s).RealizationCell 1 × Fin Nz ↦
            fun ω ↦ Z ω p.1 p.2) P ∧
        (∀ j c, Measurable fun ω ↦ Z ω j c) ∧
        (∀ j c, ∫ ω, Z ω j c ∂P = 0) ∧
        (∀ j c, ∀ᵐ ω ∂P, (Z ω j c) ^ 2 = 1)) := by
  let K := disjointTriangleComplex s
  let w := K.unitSimplicialWeight
  let H := kidScaledOperator (weightedDownLaplacian K w 1) 3
  have hNz_pos : 0 < Nz := hNz_eq ▸ Nat.ceil_pos.mpr (by positivity)
  have hM_ge : 1 ≤ M := hM_eq ▸ Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
  let p0 : ℝ := (1 / 8 : ℝ) ^ Nz
  have hw : K.IsPositiveSimplicialWeight w :=
    K.isPositiveSimplicialWeight_unitSimplicialWeight
  have hvals := dt_ger_vals s hs_pos
  have hdense : signedSimplexCount K ((0 : ℕ) - 1 : ℤ) + (K.bettiNumber ℝ 0 : ℝ) ≤
      (K.faceCount 0 : ℝ) / 2 := by
    rw [show ((0 : ℕ) - 1 : ℤ) = (-1 : ℤ) by rfl, signedSimplexCount_neg_one, zero_add,
      hvals.2.2.2, faceCount_disjointTriangleComplex_zero, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hm0 : 0 < K.faceCount 0 := by
    rw [faceCount_disjointTriangleComplex_zero]; omega
  have hm1 : 0 < K.faceCount 1 := by
    rw [faceCount_disjointTriangleComplex_one]; omega
  have hle_scaled : H ≤ 1 :=
    le_one_of_idemp (posSemidef_kidScaledOperator_down K w 0 (by norm_num)).isHermitian
      (dt_scaled_idemp s)
  have hle : weightedDownLaplacian K w 1 ≤ (3 : ℝ) • 1 := by
    have hsm := smul_le_smul_of_nonneg_left hle_scaled (by norm_num : (0 : ℝ) ≤ 3)
    simpa only [show H = kidScaledOperator (weightedDownLaplacian K w 1) 3 from rfl,
      kidScaledOperator_def, smul_smul, show (3 : ℝ) * (3 : ℝ)⁻¹ = 1 by norm_num,
      one_smul] using hsm
  have hgap : ∀ i,
      (posSemidef_kidScaledOperator_down K w 0 (lamMax := 3) (by norm_num)).isHermitian.eigenvalues
        i ≠ 0 →
      (1 : ℝ) ≤
        (posSemidef_kidScaledOperator_down K w 0 (lamMax := 3)
          (by norm_num)).isHermitian.eigenvalues i := fun i hne ↦
    eigenvalue_ge_one_of_idemp
      (posSemidef_kidScaledOperator_down K w 0 (lamMax := 3) (by norm_num)).isHermitian
      (dt_scaled_idemp s) i hne
  have hM_bound :
      24 * (1 / (1 : ℝ)) * ((K.faceCount 1 : ℝ) / (δ * (K.faceCount 0 : ℝ))) ≤ (M : ℝ) := by
    rw [faceCount_disjointTriangleComplex_zero, faceCount_disjointTriangleComplex_one, hM_eq]
    have hpos : (0 : ℝ) < (3 * s : ℕ) := by exact_mod_cast (by omega : 0 < 3 * s)
    rw [show 24 * (1 / (1 : ℝ)) * (((3 * s : ℕ) : ℝ) / (δ * ((3 * s : ℕ) : ℝ))) = 24 / δ by
      field_simp [hpos.ne', hδ0.ne']]
    exact Nat.le_ceil (24 / δ)
  have hNz_bound : (64 / Real.pi ^ 2) *
      ((K.faceCount 1 : ℝ) ^ 2 / (δ ^ 2 * (K.faceCount 0 : ℝ) ^ 2)) ≤ (Nz : ℝ) := by
    rw [faceCount_disjointTriangleComplex_zero, faceCount_disjointTriangleComplex_one,
      hNz_eq]
    have hpos : (0 : ℝ) < (3 * s : ℕ) := by exact_mod_cast (by omega : 0 < 3 * s)
    rw [show (64 / Real.pi ^ 2) *
        (((3 * s : ℕ) : ℝ) ^ 2 / (δ ^ 2 * ((3 * s : ℕ) : ℝ) ^ 2)) = 64 / (Real.pi ^ 2 * δ ^ 2) by
      field_simp [hpos.ne', hδ0.ne', Real.pi_ne_zero]]
    exact Nat.le_ceil (64 / (Real.pi ^ 2 * δ ^ 2))
  refine ⟨hw, hdense, hm0, hm1, hle, hgap, hM_ge, hM_bound, hNz_pos, hNz_bound,
    ?_, exists_rademacher_matrix_space (n := K.RealizationCell 1) Nz⟩
  intro Ω _ P _ Z hindep hmeas hmean hrad pHat
  let Qp : ℝ[X] := korovkinChebyshevPoly M (gerRamp 1)
  have hQp0 : Qp.eval 0 = 0 :=
    korovkinChebyshevPoly_eval_zero_of_odd' (fun x _ ↦ gerRamp_neg one_pos x) M
  have haeval_H : Polynomial.aeval H Qp = Qp.eval 1 • H := by
    rw [aeval_eq_of_idemp (dt_scaled_idemp s) Qp, hQp0, zero_smul, zero_add, sub_zero]
  have hH_def : ∀ x y, H x y =
      (3 : ℝ)⁻¹ * weightedDownLaplacian (disjointTriangleComplex s)
        (disjointTriangleComplex s).unitSimplicialWeight 1 x y := fun x y ↦ by
    dsimp only [H, K, w]
    rw [kidScaledOperator_def, Matrix.smul_apply, smul_eq_mul]
  have hker_row : ∀ (a : Fin s) (v : K.RealizationCell 1 → ℝ),
      v (dtEdge s a 0) = 1 → v (dtEdge s a 1) = -1 → v (dtEdge s a 2) = 1 →
      (H *ᵥ v) (dtEdge s a 0) = 0 := by
    intro a v hv0 hv1 hv2
    rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv (dtEdgeEquiv s) _ _ fun _ ↦ rfl,
      Fintype.sum_prod_type]
    change ∑ c : Fin s, ∑ r : Fin 3, H (dtEdge s a 0) (dtEdge s c r) * v (dtEdge s c r) = 0
    simp_rw [hH_def, dt_downLaplacian_apply]
    rw [Finset.sum_eq_single a]
    · rw [Fin.sum_univ_three]
      simp only [↓reduceIte, hv0, hv1, hv2]
      norm_num
    · intro c _ hca
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp [Ne.symm hca]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  let blockFin (a : Fin s) : Finset (K.RealizationCell 1 × Fin Nz) :=
    ({dtEdge s a 0, dtEdge s a 1, dtEdge s a 2} : Finset (K.RealizationCell 1)) ×ˢ
      (Finset.univ : Finset (Fin Nz))
  let targetVal (p : K.RealizationCell 1 × Fin Nz) : Set ℝ :=
    {if (dtEdgeEquiv s |>.symm p.1).2 = 1 then (-1 : ℝ) else 1}
  let E (a : Fin s) : Set Ω :=
    ⋂ p ∈ blockFin a, (fun ω ↦ Z ω p.1 p.2) ⁻¹' targetVal p
  have hsymm_eq : ∀ (a : Fin s) (r : Fin 3), (dtEdgeEquiv s |>.symm (dtEdge s a r)) = (a, r) :=
    fun a r ↦ (dtEdgeEquiv s).symm_apply_apply (a, r)
  have hE_char : ∀ a ω, ω ∈ E a ↔ ∀ c : Fin Nz,
      Z ω (dtEdge s a 0) c = 1 ∧ Z ω (dtEdge s a 1) c = -1 ∧ Z ω (dtEdge s a 2) c = 1 := by
    intro a ω
    simp only [E, blockFin, Set.mem_iInter, Set.mem_preimage, targetVal, Finset.mem_product,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, and_true, Set.mem_singleton_iff]
    constructor
    · intro h c
      have h0 := h (dtEdge s a 0, c) (Or.inl rfl)
      have h1 := h (dtEdge s a 1, c) (Or.inr (Or.inl rfl))
      have h2 := h (dtEdge s a 2, c) (Or.inr (Or.inr rfl))
      dsimp only at h0 h1 h2
      rw [hsymm_eq a 0] at h0; rw [hsymm_eq a 1] at h1; rw [hsymm_eq a 2] at h2
      norm_num at h0 h1 h2
      exact ⟨h0, h1, h2⟩
    · rintro h ⟨σ, c⟩ hmem
      dsimp only at hmem
      rcases hmem with rfl | rfl | rfl
      · rw [hsymm_eq a 0]; norm_num; exact (h c).1
      · rw [hsymm_eq a 1]; norm_num; exact (h c).2.1
      · rw [hsymm_eq a 2]; norm_num; exact (h c).2.2
  have hE_meas : ∀ a : Fin s, MeasurableSet (E a) := fun a ↦
    Finset.measurableSet_biInter _ fun p _ ↦ (hmeas p.1 p.2) (measurableSet_singleton _)
  have hblock_disj : ∀ a b : Fin s, a ≠ b → Disjoint (blockFin a) (blockFin b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    rintro ⟨σ, c⟩ hma hmb
    simp only [blockFin, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_univ, and_true] at hma hmb
    rcases hma with rfl | rfl | rfl <;> rcases hmb with h2 | h2 | h2
    all_goals exact hab (dtEdge_inj h2.symm).1.symm
  have hpair_prob : ∀ p : K.RealizationCell 1 × Fin Nz,
      P.real ((fun ω ↦ Z ω p.1 p.2) ⁻¹' targetVal p) = 1 / 2 := by
    intro p
    obtain ⟨hp1, hpn1⟩ := rademacher_prob_eq_half (hmeas p.1 p.2) (hmean p.1 p.2) (hrad p.1 p.2)
    by_cases hr : (dtEdgeEquiv s |>.symm p.1).2 = 1
    · simp only [targetVal, hr, ↓reduceIte]; exact hpn1
    · simp only [targetVal, hr, ↓reduceIte]; exact hp1
  have hE_prob : ∀ a : Fin s, P.real (E a) = p0 := by
    intro a
    have hm := hindep.measure_inter_preimage_eq_mul (blockFin a) (sets := targetVal)
      (fun _ _ ↦ measurableSet_singleton _)
    have hr : P.real (E a) =
        ∏ p ∈ blockFin a, P.real ((fun ω ↦ Z ω p.1 p.2) ⁻¹' targetVal p) := by
      dsimp only [E]
      rw [MeasureTheory.measureReal_def, hm, ENNReal.toReal_prod]
      rfl
    simp_rw [hpair_prob, Finset.prod_const] at hr
    have hcard : (blockFin a).card = 3 * Nz := by
      have hne01 : dtEdge s a 0 ≠ dtEdge s a 1 := fun h ↦ by
        have := (dtEdge_inj h).2; revert this; decide
      have hne02 : dtEdge s a 0 ≠ dtEdge s a 2 := fun h ↦ by
        have := (dtEdge_inj h).2; revert this; decide
      have hne12 : dtEdge s a 1 ≠ dtEdge s a 2 := fun h ↦ by
        have := (dtEdge_inj h).2; revert this; decide
      dsimp only [blockFin]
      rw [Finset.card_product, Finset.card_fin, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne12]
      · simp [hne01, hne02]
    rw [hr, hcard, pow_mul, show ((1 / 2 : ℝ) ^ 3) = 1 / 8 by norm_num]
  have hE_indep : ProbabilityTheory.iIndepSet E P := by
    refine (ProbabilityTheory.iIndepSet_iff_meas_biInter hE_meas).mpr fun u ↦ ?_
    have hrew : (⋂ a ∈ u, E a) =
        ⋂ p ∈ u.biUnion blockFin, (fun ω ↦ Z ω p.1 p.2) ⁻¹' targetVal p := by
      ext ω
      dsimp only [E]
      simp only [Set.mem_iInter, Finset.mem_biUnion]
      exact ⟨fun h p ⟨a, ha, hp⟩ ↦ h a ha p hp, fun h a ha p hp ↦ h p ⟨a, ha, hp⟩⟩
    rw [hrew, hindep.measure_inter_preimage_eq_mul _ (fun _ _ ↦ measurableSet_singleton _),
      Finset.prod_biUnion (fun a _ b _ hab ↦ hblock_disj a b hab)]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    exact (hindep.measure_inter_preimage_eq_mul (blockFin a)
      (fun _ _ ↦ measurableSet_singleton _)).symm
  have hE_union_meas : MeasurableSet (⋃ a : Fin s, E a) := MeasurableSet.iUnion hE_meas
  have hE_union_prob : P.real (⋃ a : Fin s, E a) = 1 - (1 - p0) ^ s := by
    have hcompl : P (⋂ a ∈ (Finset.univ : Finset (Fin s)), (E a)ᶜ) =
        ∏ a ∈ (Finset.univ : Finset (Fin s)), P ((E a)ᶜ) :=
      (ProbabilityTheory.iIndepSet_iff E P).mp hE_indep Finset.univ
        (fun a _ ↦ (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (E a))).compl)
    have hcompl_eq : (⋃ a : Fin s, E a)ᶜ = ⋂ a ∈ (Finset.univ : Finset (Fin s)), (E a)ᶜ := by
      ext ω; simp
    have hcompl_real : P.real (⋃ a : Fin s, E a) = 1 - P.real (⋃ a : Fin s, E a)ᶜ := by
      have hc := MeasureTheory.measureReal_compl (μ := P) hE_union_meas
      rw [MeasureTheory.probReal_univ] at hc
      linarith
    rw [hcompl_real, MeasureTheory.measureReal_def, hcompl_eq, hcompl, ENNReal.toReal_prod]
    have hterm : ∀ a : Fin s, (P ((E a)ᶜ)).toReal = 1 - p0 := fun a ↦ by
      rw [← MeasureTheory.measureReal_def, MeasureTheory.measureReal_compl (μ := P) (hE_meas a),
        MeasureTheory.probReal_univ, hE_prob a]
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprob_gt : δ < P.real (⋃ a : Fin s, E a) := by
    rw [hE_union_prob]; linarith
  let hne_edges : (Finset.univ : Finset (K.RealizationCell 1)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (disjointTriangleComplex_edge_nonempty hs_pos)
  let F : Ω → ℝ := fun ω ↦ Finset.univ.sup' hne_edges
    (fun σ : K.RealizationCell 1 ↦ |pHat ω σ - gerSamplingProb K w 0 σ|)
  have hF_meas : Measurable F := by
    refine measurable_finset_sup' hne_edges _ fun σ _ ↦ ?_
    refine continuous_abs.measurable.comp ((?_ : Measurable fun ω ↦ pHat ω σ).sub measurable_const)
    simp only [pHat, kidKPMDiagEst_def, hutchinsonDiagMatrixEst_apply, Matrix.mulVec, dotProduct,
      hutchinsonDiagSample_def]
    exact (measurable_const.mul (Finset.measurable_sum _ fun c _ ↦
      (hmeas σ c).mul
        (Finset.measurable_sum _ fun τ _ ↦ measurable_const.mul (hmeas τ c)))).div_const _
  have hF_bd : ∃ C : ℝ, ∀ᵐ ω ∂P, ‖F ω‖ ≤ C := by
    have hae : ∀ᵐ ω ∂P, ∀ σ c, |Z ω σ c| = 1 :=
      ae_all_iff.mpr fun σ ↦ ae_all_iff.mpr fun c ↦ by
        filter_upwards [hrad σ c] with ω hω
        exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, hω, one_pow])
    let S := ∑ τ : K.RealizationCell 1, weightedGER K w 0 τ
    let B : K.RealizationCell 1 → ℝ := fun σ ↦
      |S|⁻¹ * ∑ τ : K.RealizationCell 1, |(Polynomial.aeval H Qp) σ τ| +
        |gerSamplingProb K w 0 σ|
    refine ⟨Finset.univ.sup' hne_edges B, ?_⟩
    filter_upwards [hae] with ω hω
    have hF_nn : 0 ≤ F ω := by
      dsimp only [F]
      exact le_trans (abs_nonneg _)
        (Finset.le_sup' (fun σ ↦ |pHat ω σ - gerSamplingProb K w 0 σ|)
          (Finset.mem_univ (dtEdge s ⟨0, hs_pos⟩ 0)))
    rw [Real.norm_of_nonneg hF_nn]
    refine Finset.sup'_le hne_edges _ fun σ _ ↦ ?_
    have hterm : |pHat ω σ - gerSamplingProb K w 0 σ| ≤ B σ := by
      dsimp only [B]
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      have hNz_r : (0 : ℝ) < (Nz : ℝ) := by exact_mod_cast hNz_pos
      have hsum_le : |∑ c : Fin Nz, Z ω σ c * ∑ τ, (Polynomial.aeval H Qp) σ τ * Z ω τ c| ≤
          (Nz : ℝ) * ∑ τ, |(Polynomial.aeval H Qp) σ τ| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ c : Fin Nz, |Z ω σ c * ∑ τ, (Polynomial.aeval H Qp) σ τ * Z ω τ c|
            ≤ ∑ _c : Fin Nz, ∑ τ, |(Polynomial.aeval H Qp) σ τ| := by
              refine Finset.sum_le_sum fun c _ ↦ ?_
              rw [abs_mul, hω σ c, one_mul]
              exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun τ _ ↦ by rw [abs_mul, hω τ c, mul_one])
          _ = (Nz : ℝ) * ∑ τ, |(Polynomial.aeval H Qp) σ τ| := by
              simp [Finset.sum_const, nsmul_eq_mul]
      calc |pHat ω σ|
          = |((Nz : ℝ)⁻¹ * ∑ c : Fin Nz, Z ω σ c * ∑ τ, (Polynomial.aeval H Qp) σ τ * Z ω τ c) /
              S| := by
            dsimp only [pHat, S, Qp]
            rw [kidKPMDiagEst_def, hutchinsonDiagMatrixEst_apply]
            simp only [hutchinsonDiagSample_def, Matrix.mulVec, dotProduct]
            rfl
        _ = |S|⁻¹ *
              ((Nz : ℝ)⁻¹ *
                |∑ c : Fin Nz, Z ω σ c * ∑ τ, (Polynomial.aeval H Qp) σ τ * Z ω τ c|) := by
            rw [abs_div, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg Nz)),
              div_eq_mul_inv, mul_comm _ |S|⁻¹]
        _ ≤ |S|⁻¹ * ((Nz : ℝ)⁻¹ * ((Nz : ℝ) * ∑ τ, |(Polynomial.aeval H Qp) σ τ|)) := by
            gcongr
        _ = |S|⁻¹ * ∑ τ, |(Polynomial.aeval H Qp) σ τ| := by
            rw [← mul_assoc (Nz : ℝ)⁻¹, inv_mul_cancel₀ hNz_r.ne', one_mul]
    exact hterm.trans (Finset.le_sup' B (Finset.mem_univ σ))
  obtain ⟨C, hFC⟩ := hF_bd
  have hF_int : Integrable F P := Integrable.of_bound hF_meas.aestronglyMeasurable C hFC
  have hpt_lower : ∀ ω ∈ ⋃ a : Fin s, E a, (1 / (3 * (s : ℝ))) ≤ F ω := by
    rintro ω ⟨_, ⟨a, rfl⟩, haω⟩
    have hZ_eq := (hE_char a ω).mp haω
    have hkid0 : kidKPMDiagEst (gerRamp 1) M Nz H (Z ω) (dtEdge s a 0) = 0 := by
      rw [kidKPMDiagEst_def, hutchinsonDiagMatrixEst_apply]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun c _ ↦ ?_)
      rw [hutchinsonDiagSample_def, haeval_H, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
        hker_row a (fun τ ↦ Z ω τ c) (hZ_eq c).1 (hZ_eq c).2.1 (hZ_eq c).2.2, mul_zero, mul_zero]
    have hp0_eq : pHat ω (dtEdge s a 0) = 0 := by
      dsimp only [pHat]; rw [hkid0, zero_div]
    have hval : |pHat ω (dtEdge s a 0) - gerSamplingProb K w 0 (dtEdge s a 0)| =
        1 / (3 * (s : ℝ)) := by
      rw [hp0_eq, zero_sub, abs_neg, hvals.2.2.1 (dtEdge s a 0), abs_of_pos (by positivity)]
    exact hval ▸ Finset.le_sup' (fun σ ↦ |pHat ω σ - gerSamplingProb K w 0 σ|)
      (Finset.mem_univ (dtEdge s a 0))
  let G : Ω → ℝ := (⋃ a : Fin s, E a).indicator fun _ ↦ (1 / (3 * (s : ℝ)))
  have hG_int : Integrable G P := (integrable_const _).indicator hE_union_meas
  have hG_le_F : ∀ ω, G ω ≤ F ω := fun ω ↦ by
    by_cases hω : ω ∈ ⋃ a : Fin s, E a
    · simp only [G, Set.indicator_of_mem hω]; exact hpt_lower ω hω
    · simp only [G, Set.indicator_of_notMem hω]
      exact le_trans (abs_nonneg _)
        (Finset.le_sup' (fun σ ↦ |pHat ω σ - gerSamplingProb K w 0 σ|)
          (Finset.mem_univ (dtEdge s ⟨0, hs_pos⟩ 0)))
  have hE_int : (1 / (3 * (s : ℝ))) * P.real (⋃ a : Fin s, E a) ≤ ∫ ω, F ω ∂P := by
    have hm := integral_mono hG_int hF_int hG_le_F
    rwa [integral_indicator_const _ hE_union_meas, smul_eq_mul, mul_comm] at hm
  have htarget_lt : δ / (K.faceCount 1 : ℝ) <
      (1 / (3 * (s : ℝ))) * P.real (⋃ a : Fin s, E a) := by
    rw [faceCount_disjointTriangleComplex_one, Nat.cast_mul, Nat.cast_ofNat]
    have hs_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    calc δ / (3 * (s : ℝ)) = (1 / (3 * (s : ℝ))) * δ := by ring
      _ < (1 / (3 * (s : ℝ))) * P.real (⋃ a : Fin s, E a) :=
          mul_lt_mul_of_pos_left hprob_gt (by positivity)
  exact htarget_lt.trans_le hE_int

/-- **Counterexample (supremum inside expectation in Theorem 4.5, `ex_article.tex`, lines
543–571)**: on `s = n + 1` disjoint 3-cycles `K_s = ⨆_{a=1}^s C_3` (`k = 0`, `m_0 = m_1 = 3 s`,
`m_{-1} + β_0 = s ≤ m_0 / 2`, unit weights, `H = L_1^↓ / 3`, `g = gerRamp 1`), for every
`0 < δ < 1`, setting `M = ⌈24 / δ⌉` and `N_z = ⌈64 / (π² δ²)⌉` (both independent of `s`), there
exists `s > 0` such that every hypothesis of `thm_error_gerRamp_fixed_denom` holds jointly on `K_s`
(with canonical Rademacher probability spaces guaranteed by `exists_rademacher_matrix_space`), yet
for **every** i.i.d. Rademacher sign matrix `Z`, `𝔼[max_σ |p̂_σ - p_σ|] > δ / m_1`. -/
theorem counterexample_thm_error_sup_inside_expectation {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let M : ℕ := Nat.ceil (24 / δ)
    let Nz : ℕ := Nat.ceil (64 / (Real.pi ^ 2 * δ ^ 2))
    ∃ n : ℕ,
      (disjointTriangleComplex (n + 1)).IsPositiveSimplicialWeight
        (disjointTriangleComplex (n + 1)).unitSimplicialWeight ∧
      signedSimplexCount (disjointTriangleComplex (n + 1)) ((0 : ℕ) - 1 : ℤ) +
          ((disjointTriangleComplex (n + 1)).bettiNumber ℝ 0 : ℝ) ≤
        ((disjointTriangleComplex (n + 1)).faceCount 0 : ℝ) / 2 ∧
      0 < (disjointTriangleComplex (n + 1)).faceCount 0 ∧
      0 < (disjointTriangleComplex (n + 1)).faceCount 1 ∧
      weightedDownLaplacian (disjointTriangleComplex (n + 1))
        (disjointTriangleComplex (n + 1)).unitSimplicialWeight 1 ≤ (3 : ℝ) • 1 ∧
      (∀ i,
        (posSemidef_kidScaledOperator_down (disjointTriangleComplex (n + 1))
          (disjointTriangleComplex (n + 1)).unitSimplicialWeight 0 (lamMax := 3)
          (by norm_num)).isHermitian.eigenvalues i ≠ 0 →
        (1 : ℝ) ≤
          (posSemidef_kidScaledOperator_down (disjointTriangleComplex (n + 1))
            (disjointTriangleComplex (n + 1)).unitSimplicialWeight 0 (lamMax := 3)
            (by norm_num)).isHermitian.eigenvalues i) ∧
      1 ≤ M ∧
      24 * (1 / (1 : ℝ)) *
        (((disjointTriangleComplex (n + 1)).faceCount 1 : ℝ) /
          (δ * ((disjointTriangleComplex (n + 1)).faceCount 0 : ℝ))) ≤ (M : ℝ) ∧
      0 < Nz ∧
      (64 / Real.pi ^ 2) *
        (((disjointTriangleComplex (n + 1)).faceCount 1 : ℝ) ^ 2 /
          (δ ^ 2 * ((disjointTriangleComplex (n + 1)).faceCount 0 : ℝ) ^ 2)) ≤ (Nz : ℝ) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          (Z : Ω → Matrix ((disjointTriangleComplex (n + 1)).RealizationCell 1) (Fin Nz) ℝ),
          iIndepFun
            (fun p : (disjointTriangleComplex (n + 1)).RealizationCell 1 × Fin Nz ↦
              fun ω ↦ Z ω p.1 p.2) P →
          (∀ j c, Measurable fun ω ↦ Z ω j c) →
          (∀ j c, ∫ ω, Z ω j c ∂P = 0) →
          (∀ j c, ∀ᵐ ω ∂P, (Z ω j c) ^ 2 = 1) →
          let pHat := fun ω σ ↦
            kidKPMDiagEst (gerRamp 1) M Nz
              (kidScaledOperator
                (weightedDownLaplacian (disjointTriangleComplex (n + 1))
                  (disjointTriangleComplex (n + 1)).unitSimplicialWeight 1) 3) (Z ω) σ /
              ∑ τ : (disjointTriangleComplex (n + 1)).RealizationCell 1,
                weightedGER (disjointTriangleComplex (n + 1))
                  (disjointTriangleComplex (n + 1)).unitSimplicialWeight 0 τ
          δ / ((disjointTriangleComplex (n + 1)).faceCount 1 : ℝ) <
            ∫ ω, Finset.univ.sup'
              (Finset.univ_nonempty_iff.mpr
                (disjointTriangleComplex_edge_nonempty (Nat.succ_pos n)))
              (fun σ : (disjointTriangleComplex (n + 1)).RealizationCell 1 ↦
                |pHat ω σ -
                  gerSamplingProb (disjointTriangleComplex (n + 1))
                    (disjointTriangleComplex (n + 1)).unitSimplicialWeight 0 σ|) ∂P) ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
          (Z : Ω → Matrix ((disjointTriangleComplex (n + 1)).RealizationCell 1) (Fin Nz) ℝ),
          IsProbabilityMeasure P ∧
          iIndepFun
            (fun p : (disjointTriangleComplex (n + 1)).RealizationCell 1 × Fin Nz ↦
              fun ω ↦ Z ω p.1 p.2) P ∧
          (∀ j c, Measurable fun ω ↦ Z ω j c) ∧
          (∀ j c, ∫ ω, Z ω j c ∂P = 0) ∧
          (∀ j c, ∀ᵐ ω ∂P, (Z ω j c) ^ 2 = 1)) := by
  intro M Nz
  have hNz_pos : 0 < Nz := Nat.ceil_pos.mpr (by positivity)
  let p0 : ℝ := (1 / 8 : ℝ) ^ Nz
  have hp0_pos : 0 < p0 := by dsimp [p0]; positivity
  obtain ⟨s₀, hs₀_pow⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 - δ by linarith)
    (show 1 - p0 < 1 by linarith)
  have hs₀_pos : 0 < s₀ := by
    by_contra hs0
    have hs_eq : s₀ = 0 := by omega
    rw [hs_eq, pow_zero] at hs₀_pow
    linarith
  let n : ℕ := s₀ - 1
  have hs_eq_n : n + 1 = s₀ := Nat.succ_pred_eq_of_pos hs₀_pos
  exact ⟨n, dt_sup_expectation_lower hδ0 M Nz rfl rfl (n + 1) (Nat.succ_pos n)
    (hs_eq_n.symm ▸ hs₀_pow)⟩

end Theorem45SupCounterexample

end Papers.arxiv_2502_07558
