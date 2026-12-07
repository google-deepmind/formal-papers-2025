module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Asheesh Kumar Yadav, Himanshu Kumar,
Saurabh Verma, and Bilel Selmi, "Barnsley-Navascués fractal operators on Banach spaces on the
Sierpiński gasket", arXiv:2508.14436 (v2), https://arxiv.org/abs/2508.14436.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Papers.arxiv_2508_14436.FractalInterpolation

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The Kigami Energy Space on the Sierpiński Gasket

This module formalizes the level-$n$ graph energies $\mathcal{E}_n(g)$, the exact $1/5$–$2/5$
harmonic subdivision identity, harmonic extensions, and the Kigami energy space
$\mathrm{dom}(\mathcal{E}) = \{g \in C(SG, \mathbb{R}) \mid \mathcal{E}(g) < \infty\}$ as an
infinite-dimensional real Banach space from Section 3.3 of Asheesh Kumar Yadav, Himanshu Kumar,
Saurabh Verma, and Bilel Selmi, *Barnsley-Navascués fractal operators on Banach spaces on the
Sierpiński gasket* (`arXiv:2508.14436v2`).

## Main declarations

- **Level-$n$ graph adjacency and graph energy**:
  `Papers.arxiv_2508_14436.sgGraphAdj`, `Papers.arxiv_2508_14436.sgCellEnergy`,
  `Papers.arxiv_2508_14436.sgGraphEnergy`, `Papers.arxiv_2508_14436.sgEdgeSq`,
  `Papers.arxiv_2508_14436.sgGraphEdges`,
  `Papers.arxiv_2508_14436.sgGraphEnergy_eq_sum_sgGraphEdges`,
  `Papers.arxiv_2508_14436.sgGraphEnergy_step_le`,
  `Papers.arxiv_2508_14436.monotone_sgGraphEnergy`, `Papers.arxiv_2508_14436.sgEnergy`,
  `Papers.arxiv_2508_14436.IsHarmonicOnSG`.
- **Harmonic extension and the Banach space `EnergySpace`**:
  `Papers.arxiv_2508_14436.sgHarmonicExt`,
  `Papers.arxiv_2508_14436.isHarmonicOnSG_sgHarmonicExt`,
  `Papers.arxiv_2508_14436.EnergySpace`,
  `Papers.arxiv_2508_14436.not_finiteDimensional_energySpace`.

## Source correspondence

- Level-$n$ graph adjacency $x \sim_n y$, graph energy $\mathcal{E}_n(f) = (5/3)^n \sum_{x \sim_n y}
  (f(x) - f(y))^2$, monotonicity, energy $\mathcal{E}(f) = \lim_{n \to \infty} \mathcal{E}_n(f)$,
  harmonic functions, and Banach space $\mathrm{dom}(\mathcal{E})$
  (`main2.tex`, Section 3.3, lines 450–477, `arXiv:2508.14436v2`):
  `sgGraphAdj`, `sgCellEnergy`, `sgGraphEnergy`, `sgGraphEnergy_eq_sum_sgGraphEdges`,
  `sgGraphEnergy_step_le`, `sgEnergy`, `IsHarmonicOnSG`, `sgHarmonicExt`, `EnergySpace`,
  `not_finiteDimensional_energySpace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_14436

open Dynamics Filter Set TopologicalSpace
open scoped Topology

section GraphEnergy

/-- Level-$n$ graph adjacency $x \sim_n y$ on $SG$: $x \ne y$ and $x, y$ are boundary images
$L_w(p_i), L_w(p_j)$ of a common level-$n$ cell $L_w(SG)$. -/
def sgGraphAdj (n : ℕ) (x y : sierpinskiGasket) : Prop :=
  x ≠ y ∧ ∃ (w : Fin n → Fin 3) (i j : Fin 3),
    x = sgSubMap w (sgVertexPt i) ∧ y = sgSubMap w (sgVertexPt j)

lemma sgGraphAdj_symm {n : ℕ} {x y : sierpinskiGasket} (h : sgGraphAdj n x y) : sgGraphAdj n y x :=
  ⟨h.1.symm, let ⟨w, i, j, hx, hy⟩ := h.2; ⟨w, j, i, hy, hx⟩⟩

lemma sgGraphAdj_irrefl (n : ℕ) (x : sierpinskiGasket) : ¬ sgGraphAdj n x x := fun h ↦ h.1 rfl

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private lemma list_ofFn_cons {n : ℕ} (k : Fin 3) (w : Fin n → Fin 3) :
    List.ofFn (Fin.cons k w) = k :: List.ofFn w :=
  List.ext_getElem (by simp) fun i _ _ ↦ by cases i <;> simp

private lemma list_ofFn_append {m n : ℕ} (w : Fin m → Fin 3) (u : Fin n → Fin 3) :
    List.ofFn (Fin.append w u) = List.ofFn w ++ List.ofFn u :=
  List.ext_getElem (by simp) fun i _ _ ↦ by
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, Fin.append, Fin.addCases]
    split_ifs with h <;> simp

private lemma list_ofFn_snoc {n : ℕ} (w : Fin n → Fin 3) (k : Fin 3) :
    List.ofFn (Fin.snoc w k) = List.ofFn w ++ [k] :=
  List.ext_getElem (by simp) fun i h1 _ ↦ by
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_singleton,
      Fin.snoc]
    split_ifs with h
    · simp
    · simp at h1; have hi : i = n := by omega
      subst hi; simp

private lemma sgSubMap_sgVertexPt_injective {n : ℕ} (w : Fin n → Fin 3) :
    Function.Injective (fun i : Fin 3 ↦ sgSubMap w (sgVertexPt i)) := fun _ _ h ↦
  sgVertex_injective (sgTupleMap_injective w (congr_arg Subtype.val h))

private lemma sgMap_sgVertex_eq_iff {i j a b : Fin 3} (hij : i ≠ j) :
    sgMap i (sgVertex a) = sgMap j (sgVertex b) ↔ a = j ∧ b = i := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, sgMap_apply, sgMap_apply, add_comm]⟩
  have h0 : (sgVertex a).ofLp 0 + (sgVertex i).ofLp 0 =
      (sgVertex b).ofLp 0 + (sgVertex j).ofLp 0 := by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp only [sgMap_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at this; linarith
  have h1 : (sgVertex a).ofLp 1 + (sgVertex i).ofLp 1 =
      (sgVertex b).ofLp 1 + (sgVertex j).ofLp 1 := by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
    simp only [sgMap_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at this; linarith
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    first | exact absurd rfl hij |
      (rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
        simp only [sgVertex_zero, sgVertex_one, sgVertex_two, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h0 h1 <;>
        first | exact ⟨rfl, rfl⟩ | linarith)

private lemma subsingleton_inter_sgMap_image {i j : Fin 3} (hij : i ≠ j) :
    Set.Subsingleton ((sgMap i '' sierpinskiGasket) ∩ (sgMap j '' sierpinskiGasket)) := by
  let w₁ : Fin 1 → Fin 3 := fun _ ↦ i
  let w₂ : Fin 1 → Fin 3 := fun _ ↦ j
  have hwne : w₁ ≠ w₂ := fun h ↦ hij (congr_fun h 0)
  have hcell : (sgMap i '' sierpinskiGasket) ∩ (sgMap j '' sierpinskiGasket) =
      sgCell w₁ ∩ sgCell w₂ := by
    simp [sgCell_def, sgTupleMap_def, w₁, w₂]
  intro x hx y hy
  rw [hcell, sgCell_inter_sgCell_eq_of_ne hwne] at hx hy
  rcases hx with ⟨⟨_, ⟨a₁, rfl⟩, hxa⟩, ⟨_, ⟨b₁, rfl⟩, hxb⟩⟩
  rcases hy with ⟨⟨_, ⟨a₂, rfl⟩, hya⟩, ⟨_, ⟨b₂, rfl⟩, hyb⟩⟩
  simp only [sgTupleMap_def, w₁, w₂, List.ofFn_succ, List.ofFn_zero, wordMap_singleton]
    at hxa hxb hya hyb
  rw [← hxa, ← hya, ((sgMap_sgVertex_eq_iff hij).mp (hxa.trans hxb.symm)).1,
    ((sgMap_sgVertex_eq_iff hij).mp (hya.trans hyb.symm)).1]

private lemma sgCell_cons_eq {n : ℕ} (a : Fin 3) (w : Fin n → Fin 3) :
    sgCell (Fin.cons a w) = sgMap a '' sgCell w := by
  simp [sgCell_def, sgTupleMap_def, image_comp]

private lemma subsingleton_inter_sgCell_of_ne :
    ∀ {n : ℕ} {w₁ w₂ : Fin n → Fin 3}, w₁ ≠ w₂ →
      Set.Subsingleton (sgCell w₁ ∩ sgCell w₂)
  | 0, w₁, w₂, hne => (hne (Subsingleton.elim w₁ w₂)).elim
  | n + 1, w₁, w₂, hne => by
    rw [← Fin.cons_self_tail w₁, ← Fin.cons_self_tail w₂, sgCell_cons_eq, sgCell_cons_eq]
    rcases eq_or_ne (w₁ 0) (w₂ 0) with h0 | h0
    · rw [h0]
      have htail : Fin.tail w₁ ≠ Fin.tail w₂ := fun ht ↦ hne (by
        rw [← Fin.cons_self_tail w₁, ← Fin.cons_self_tail w₂, h0, ht])
      intro x ⟨⟨y₁, hy₁, hxy₁⟩, ⟨y₂, hy₂, hxy₂⟩⟩ y ⟨⟨z₁, hz₁, hzy₁⟩, ⟨z₂, hz₂, hzy₂⟩⟩
      have hy : y₂ = y₁ := isInjectiveIFS_sgMap (w₂ 0) (hxy₂.trans hxy₁.symm)
      have hz : z₂ = z₁ := isInjectiveIFS_sgMap (w₂ 0) (hzy₂.trans hzy₁.symm)
      rw [← hxy₁, ← hzy₁,
        subsingleton_inter_sgCell_of_ne htail ⟨hy₁, hy ▸ hy₂⟩ ⟨hz₁, hz ▸ hz₂⟩]
    · intro x hx y hy
      have hsub : (sgMap (w₁ 0) '' sgCell (Fin.tail w₁)) ∩
          (sgMap (w₂ 0) '' sgCell (Fin.tail w₂)) ⊆
          (sgMap (w₁ 0) '' sierpinskiGasket) ∩ (sgMap (w₂ 0) '' sierpinskiGasket) :=
        inter_subset_inter (image_mono (sgCell_subset_sierpinskiGasket _))
          (image_mono (sgCell_subset_sierpinskiGasket _))
      exact subsingleton_inter_sgMap_image h0 (hsub hx) (hsub hy)

private lemma eq_of_sgSubMap_sgVertexPt_eq {n : ℕ} {w₁ w₂ : Fin n → Fin 3}
    {i₁ j₁ i₂ j₂ : Fin 3} (hij : i₁ ≠ j₁)
    (hx : sgSubMap w₁ (sgVertexPt i₁) = sgSubMap w₂ (sgVertexPt i₂))
    (hy : sgSubMap w₁ (sgVertexPt j₁) = sgSubMap w₂ (sgVertexPt j₂)) :
    w₁ = w₂ := by
  by_contra hne
  have hx₁ : (sgSubMap w₁ (sgVertexPt i₁)).1 ∈ sgCell w₁ ∩ sgCell w₂ :=
    ⟨⟨sgVertex i₁, sgVertex_mem_sierpinskiGasket i₁, rfl⟩,
      hx ▸ ⟨sgVertex i₂, sgVertex_mem_sierpinskiGasket i₂, rfl⟩⟩
  have hy₁ : (sgSubMap w₁ (sgVertexPt j₁)).1 ∈ sgCell w₁ ∩ sgCell w₂ :=
    ⟨⟨sgVertex j₁, sgVertex_mem_sierpinskiGasket j₁, rfl⟩,
      hy ▸ ⟨sgVertex j₂, sgVertex_mem_sierpinskiGasket j₂, rfl⟩⟩
  exact hij (sgSubMap_sgVertexPt_injective w₁
    (Subtype.ext (subsingleton_inter_sgCell_of_ne hne hx₁ hy₁)))

/-- Squared difference $(g(x) - g(y))^2$ on unordered pairs $\{x, y\} \in \mathrm{Sym}^2(SG)$. -/
noncomputable def sgEdgeSq (g : C(sierpinskiGasket, ℝ)) : Sym2 sierpinskiGasket → ℝ :=
  Sym2.lift ⟨fun x y ↦ (g x - g y) ^ 2, fun x y ↦ by ring⟩

@[simp, grind =] lemma sgEdgeSq_mk (g : C(sierpinskiGasket, ℝ)) (x y : sierpinskiGasket) :
    sgEdgeSq g s(x, y) = (g x - g y) ^ 2 := rfl

/-- The finite set of unordered level-$n$ edges $\{x, y\}$ with $x \sim_n y$ on $SG$. -/
noncomputable def sgGraphEdges (n : ℕ) : Finset (Sym2 sierpinskiGasket) := by
  classical
  exact Finset.univ.biUnion fun w : Fin n → Fin 3 ↦
    ({s(sgSubMap w (sgVertexPt 0), sgSubMap w (sgVertexPt 1)),
      s(sgSubMap w (sgVertexPt 1), sgSubMap w (sgVertexPt 2)),
      s(sgSubMap w (sgVertexPt 2), sgSubMap w (sgVertexPt 0))} : Finset (Sym2 sierpinskiGasket))

lemma mem_sgGraphEdges_iff {n : ℕ} {e : Sym2 sierpinskiGasket} :
    e ∈ sgGraphEdges n ↔ ∃ x y : sierpinskiGasket, e = s(x, y) ∧ sgGraphAdj n x y := by
  classical
  simp only [sgGraphEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨w, h | h | h⟩
    · exact ⟨_, _, h, fun heq ↦ absurd (sgSubMap_sgVertexPt_injective w heq) (by decide),
        ⟨w, 0, 1, rfl, rfl⟩⟩
    · exact ⟨_, _, h, fun heq ↦ absurd (sgSubMap_sgVertexPt_injective w heq) (by decide),
        ⟨w, 1, 2, rfl, rfl⟩⟩
    · exact ⟨_, _, h, fun heq ↦ absurd (sgSubMap_sgVertexPt_injective w heq) (by decide),
        ⟨w, 2, 0, rfl, rfl⟩⟩
  · rintro ⟨x, y, rfl, hne, w, i, j, rfl, rfl⟩
    have hij : i ≠ j := fun h ↦ hne (by rw [h])
    refine ⟨w, ?_⟩
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    · exact absurd rfl hij
    · exact Or.inl rfl
    · exact Or.inr (Or.inr Sym2.eq_swap)
    · exact Or.inl Sym2.eq_swap
    · exact absurd rfl hij
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact absurd rfl hij

/-- Unscaled triangle energy of $g \in C(SG, \mathbb{R})$ on the level-$n$ cell $L_w(SG)$. -/
noncomputable def sgCellEnergy (g : C(sierpinskiGasket, ℝ)) {n : ℕ} (w : Fin n → Fin 3) : ℝ :=
  (g (sgSubMap w (sgVertexPt 0)) - g (sgSubMap w (sgVertexPt 1))) ^ 2 +
  (g (sgSubMap w (sgVertexPt 1)) - g (sgSubMap w (sgVertexPt 2))) ^ 2 +
  (g (sgSubMap w (sgVertexPt 2)) - g (sgSubMap w (sgVertexPt 0))) ^ 2

lemma sgCellEnergy_def (g : C(sierpinskiGasket, ℝ)) {n : ℕ} (w : Fin n → Fin 3) :
    sgCellEnergy g w =
      (g (sgSubMap w (sgVertexPt 0)) - g (sgSubMap w (sgVertexPt 1))) ^ 2 +
      (g (sgSubMap w (sgVertexPt 1)) - g (sgSubMap w (sgVertexPt 2))) ^ 2 +
      (g (sgSubMap w (sgVertexPt 2)) - g (sgSubMap w (sgVertexPt 0))) ^ 2 := rfl

/-- Level-$n$ graph energy $\mathcal{E}_n(g) = (5/3)^n \sum_{w \in (\mathrm{Fin}\,3)^n}
\mathcal{E}_{\mathrm{cell}}(g, w)$ on $SG$. -/
noncomputable def sgGraphEnergy (n : ℕ) (g : C(sierpinskiGasket, ℝ)) : ℝ :=
  ((5 / 3 : ℝ) ^ n) * ∑ w : Fin n → Fin 3, sgCellEnergy g w

lemma sgGraphEnergy_def (n : ℕ) (g : C(sierpinskiGasket, ℝ)) :
    sgGraphEnergy n g = ((5 / 3 : ℝ) ^ n) * ∑ w : Fin n → Fin 3, sgCellEnergy g w := rfl

/-- Equivalence between `sgGraphEnergy n g` and $(5/3)^n \sum_{\{x, y\} \in \Lambda_n}
(g(x) - g(y))^2$ over unordered level-$n$ graph edges. -/
theorem sgGraphEnergy_eq_sum_sgGraphEdges (n : ℕ) (g : C(sierpinskiGasket, ℝ)) :
    sgGraphEnergy n g = ((5 / 3 : ℝ) ^ n) * ∑ e ∈ sgGraphEdges n, sgEdgeSq g e := by
  classical
  have hdisj : (↑(Finset.univ : Finset (Fin n → Fin 3)) : Set (Fin n → Fin 3)).PairwiseDisjoint
      fun w ↦ ({s(sgSubMap w (sgVertexPt 0), sgSubMap w (sgVertexPt 1)),
        s(sgSubMap w (sgVertexPt 1), sgSubMap w (sgVertexPt 2)),
        s(sgSubMap w (sgVertexPt 2), sgSubMap w (sgVertexPt 0))} :
        Finset (Sym2 sierpinskiGasket)) := by
    intro w₁ _ w₂ _ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    have hw : ∀ (w : Fin n → Fin 3) {z : Sym2 sierpinskiGasket},
        z ∈ ({s(sgSubMap w (sgVertexPt 0), sgSubMap w (sgVertexPt 1)),
          s(sgSubMap w (sgVertexPt 1), sgSubMap w (sgVertexPt 2)),
          s(sgSubMap w (sgVertexPt 2), sgSubMap w (sgVertexPt 0))} :
          Finset (Sym2 sierpinskiGasket)) →
        ∃ i j : Fin 3, i ≠ j ∧ z = s(sgSubMap w (sgVertexPt i), sgSubMap w (sgVertexPt j)) := by
      intro w z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨0, 1, by decide, rfl⟩
      · exact ⟨1, 2, by decide, rfl⟩
      · exact ⟨2, 0, by decide, rfl⟩
    rcases hw w₁ he₁ with ⟨i₁, j₁, hij₁, rfl⟩
    rcases hw w₂ he₂ with ⟨i₂, j₂, hij₂, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hne (eq_of_sgSubMap_sgVertexPt_eq hij₁ h1 h2)
  rw [sgGraphEnergy_def, sgGraphEdges, Finset.sum_biUnion hdisj]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hinj := sgSubMap_sgVertexPt_injective w
  have h01_12 : s(sgSubMap w (sgVertexPt 0), sgSubMap w (sgVertexPt 1)) ≠
      s(sgSubMap w (sgVertexPt 1), sgSubMap w (sgVertexPt 2)) := by
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd (hinj h) (by decide)
  have h01_20 : s(sgSubMap w (sgVertexPt 0), sgSubMap w (sgVertexPt 1)) ≠
      s(sgSubMap w (sgVertexPt 2), sgSubMap w (sgVertexPt 0)) := by
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact absurd (hinj h) (by decide)
  have h12_20 : s(sgSubMap w (sgVertexPt 1), sgSubMap w (sgVertexPt 2)) ≠
      s(sgSubMap w (sgVertexPt 2), sgSubMap w (sgVertexPt 0)) := by
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd (hinj h) (by decide)
  rw [Finset.sum_insert (by simp [h01_12, h01_20]),
    Finset.sum_insert (by simp [h12_20]),
    Finset.sum_singleton, sgEdgeSq_mk, sgEdgeSq_mk, sgEdgeSq_mk, sgCellEnergy_def]
  ring

@[simp, grind =] lemma sgGraphEnergy_zero (g : C(sierpinskiGasket, ℝ)) :
    sgGraphEnergy 0 g =
      (g (sgVertexPt 0) - g (sgVertexPt 1)) ^ 2 +
      (g (sgVertexPt 1) - g (sgVertexPt 2)) ^ 2 +
      (g (sgVertexPt 2) - g (sgVertexPt 0)) ^ 2 := by
  rw [sgGraphEnergy_def, pow_zero, one_mul, Fintype.sum_unique]
  simp only [sgCellEnergy_def, sgSubMap_apply, sgTupleMap_def, List.ofFn_zero, wordMap_nil]
  rfl

lemma sgCellEnergy_nonneg (g : C(sierpinskiGasket, ℝ)) {n : ℕ} (w : Fin n → Fin 3) :
    0 ≤ sgCellEnergy g w := by
  rw [sgCellEnergy_def]; positivity

theorem sgGraphEnergy_nonneg (n : ℕ) (g : C(sierpinskiGasket, ℝ)) :
    0 ≤ sgGraphEnergy n g :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ ↦ sgCellEnergy_nonneg g w)

@[simp] lemma sgCellEnergy_zero_fn {n : ℕ} (w : Fin n → Fin 3) :
    sgCellEnergy (0 : C(sierpinskiGasket, ℝ)) w = 0 := by simp [sgCellEnergy_def]
@[simp] theorem sgGraphEnergy_zero_fn (n : ℕ) :
    sgGraphEnergy n (0 : C(sierpinskiGasket, ℝ)) = 0 := by simp [sgGraphEnergy_def]
@[simp] lemma sgCellEnergy_const (c : ℝ) {n : ℕ} (w : Fin n → Fin 3) :
    sgCellEnergy (ContinuousMap.const sierpinskiGasket c) w = 0 := by simp [sgCellEnergy_def]
@[simp] theorem sgGraphEnergy_const (n : ℕ) (c : ℝ) :
    sgGraphEnergy n (ContinuousMap.const sierpinskiGasket c) = 0 := by simp [sgGraphEnergy_def]
@[simp] lemma sgCellEnergy_neg (g : C(sierpinskiGasket, ℝ)) {n : ℕ} (w : Fin n → Fin 3) :
    sgCellEnergy (-g) w = sgCellEnergy g w := by
  simp only [sgCellEnergy_def, ContinuousMap.neg_apply]; ring
@[simp] theorem sgGraphEnergy_neg (n : ℕ) (g : C(sierpinskiGasket, ℝ)) :
    sgGraphEnergy n (-g) = sgGraphEnergy n g := by simp [sgGraphEnergy_def]

@[simp] lemma sgCellEnergy_smul (c : ℝ) (g : C(sierpinskiGasket, ℝ)) {n : ℕ} (w : Fin n → Fin 3) :
    sgCellEnergy (c • g) w = c ^ 2 * sgCellEnergy g w := by
  simp only [sgCellEnergy_def, ContinuousMap.smul_apply, smul_eq_mul]; ring

@[simp] theorem sgGraphEnergy_smul (n : ℕ) (c : ℝ) (g : C(sierpinskiGasket, ℝ)) :
    sgGraphEnergy n (c • g) = c ^ 2 * sgGraphEnergy n g := by
  simp only [sgGraphEnergy_def, sgCellEnergy_smul, ← Finset.mul_sum]; ring

lemma sgCellEnergy_add_le (g₁ g₂ : C(sierpinskiGasket, ℝ)) {n : ℕ} (w : Fin n → Fin 3) :
    sgCellEnergy (g₁ + g₂) w ≤ 2 * sgCellEnergy g₁ w + 2 * sgCellEnergy g₂ w := by
  simp only [sgCellEnergy_def, ContinuousMap.add_apply]
  nlinarith [sq_nonneg ((g₁ (sgSubMap w (sgVertexPt 0)) - g₁ (sgSubMap w (sgVertexPt 1))) -
      (g₂ (sgSubMap w (sgVertexPt 0)) - g₂ (sgSubMap w (sgVertexPt 1)))),
    sq_nonneg ((g₁ (sgSubMap w (sgVertexPt 1)) - g₁ (sgSubMap w (sgVertexPt 2))) -
      (g₂ (sgSubMap w (sgVertexPt 1)) - g₂ (sgSubMap w (sgVertexPt 2)))),
    sq_nonneg ((g₁ (sgSubMap w (sgVertexPt 2)) - g₁ (sgSubMap w (sgVertexPt 0))) -
      (g₂ (sgSubMap w (sgVertexPt 2)) - g₂ (sgSubMap w (sgVertexPt 0))))]

theorem sgGraphEnergy_add_le (n : ℕ) (g₁ g₂ : C(sierpinskiGasket, ℝ)) :
    sgGraphEnergy n (g₁ + g₂) ≤ 2 * sgGraphEnergy n g₁ + 2 * sgGraphEnergy n g₂ := by
  simp only [sgGraphEnergy_def]
  have hsum : ∑ w : Fin n → Fin 3, sgCellEnergy (g₁ + g₂) w ≤
      2 * ∑ w : Fin n → Fin 3, sgCellEnergy g₁ w +
        2 * ∑ w : Fin n → Fin 3, sgCellEnergy g₂ w := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun w _ ↦ sgCellEnergy_add_le g₁ g₂ w
  nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 5 / 3) n]

theorem sqrt_sgGraphEnergy_add_le (n : ℕ) (g₁ g₂ : C(sierpinskiGasket, ℝ)) :
    Real.sqrt (sgGraphEnergy n (g₁ + g₂)) ≤
      Real.sqrt (sgGraphEnergy n g₁) + Real.sqrt (sgGraphEnergy n g₂) := by
  let c : ℝ := Real.sqrt ((5 / 3 : ℝ) ^ n)
  have hc2 : c ^ 2 = (5 / 3 : ℝ) ^ n := Real.sq_sqrt (by positivity)
  let e1 : (Fin n → Fin 3) × Fin 3 → ℝ := fun p ↦
    c * (g₁ (sgSubMap p.1 (sgVertexPt p.2)) - g₁ (sgSubMap p.1 (sgVertexPt (p.2 + 1))))
  let e2 : (Fin n → Fin 3) × Fin 3 → ℝ := fun p ↦
    c * (g₂ (sgSubMap p.1 (sgVertexPt p.2)) - g₂ (sgSubMap p.1 (sgVertexPt (p.2 + 1))))
  have hrep : ∀ g : C(sierpinskiGasket, ℝ), sgGraphEnergy n g =
      ∑ p : (Fin n → Fin 3) × Fin 3,
        (c * (g (sgSubMap p.1 (sgVertexPt p.2)) -
          g (sgSubMap p.1 (sgVertexPt (p.2 + 1))))) ^ 2 := by
    intro g
    rw [sgGraphEnergy_def, Fintype.sum_prod_type, ← hc2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Fin.sum_univ_three, sgCellEnergy_def]
    simp only [Fin.reduceAdd]; ring
  have hnonneg1 : 0 ≤ ∑ p : (Fin n → Fin 3) × Fin 3, e1 p ^ 2 :=
    Finset.sum_nonneg (s := Finset.univ) fun p _ ↦ sq_nonneg (e1 p)
  have hnonneg2 : 0 ≤ ∑ p : (Fin n → Fin 3) × Fin 3, e2 p ^ 2 :=
    Finset.sum_nonneg (s := Finset.univ) fun p _ ↦ sq_nonneg (e2 p)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ e1 e2
  have hprod : ∑ p, e1 p * e2 p ≤ Real.sqrt (∑ p, e1 p ^ 2) * Real.sqrt (∑ p, e2 p ^ 2) := by
    by_cases hneg : ∑ p, e1 p * e2 p ≤ 0
    · exact hneg.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · push Not at hneg
      have hsq : (∑ p, e1 p * e2 p) ^ 2 ≤
          (Real.sqrt (∑ p, e1 p ^ 2) * Real.sqrt (∑ p, e2 p ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hnonneg1, Real.sq_sqrt hnonneg2]; exact hcs
      nlinarith [mul_nonneg (Real.sqrt_nonneg (∑ p, e1 p ^ 2)) (Real.sqrt_nonneg (∑ p, e2 p ^ 2))]
  have hquad : ∑ p, (e1 p + e2 p) ^ 2 ≤
      (Real.sqrt (∑ p, e1 p ^ 2) + Real.sqrt (∑ p, e2 p ^ 2)) ^ 2 := by
    have hexp : ∑ p, (e1 p + e2 p) ^ 2 =
        ∑ p, e1 p ^ 2 + 2 * ∑ p, e1 p * e2 p + ∑ p, e2 p ^ 2 := by
      simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    nlinarith [Real.sq_sqrt hnonneg1, Real.sq_sqrt hnonneg2]
  have h12 : sgGraphEnergy n (g₁ + g₂) = ∑ p, (e1 p + e2 p) ^ 2 := by
    rw [hrep (g₁ + g₂)]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [e1, e2, ContinuousMap.add_apply]; ring
  rw [h12, hrep g₁, hrep g₂]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hquad⟩

end GraphEnergy

section SubdivisionAndHarmonic

/-- Single-branch self-map $L_k : SG \to SG$ for $k \in \mathrm{Fin}\,3$. -/
noncomputable def sgBranchMap (k : Fin 3) : C(sierpinskiGasket, sierpinskiGasket) :=
  sgSubMap (fun _ : Fin 1 ↦ k)

@[simp] lemma coe_sgBranchMap_apply (k : Fin 3) (x : sierpinskiGasket) :
    (sgBranchMap k x : EuclideanSpace ℝ (Fin 2)) = sgMap k x.1 := by
  simp [sgBranchMap, sgSubMap_apply, sgTupleMap_def]

private lemma sgBranchMap_vertex_mid_01 :
    sgBranchMap 0 (sgVertexPt 1) = sgBranchMap 1 (sgVertexPt 0) := by
  ext1; simp [sgMap_apply, add_comm]
private lemma sgBranchMap_vertex_mid_12 :
    sgBranchMap 1 (sgVertexPt 2) = sgBranchMap 2 (sgVertexPt 1) := by
  ext1; simp [sgMap_apply, add_comm]
private lemma sgBranchMap_vertex_mid_20 :
    sgBranchMap 2 (sgVertexPt 0) = sgBranchMap 0 (sgVertexPt 2) := by
  ext1; simp [sgMap_apply, add_comm]
private lemma sgBranchMap_vertex_self (k : Fin 3) :
    sgBranchMap k (sgVertexPt k) = sgVertexPt k := sgSubMap_const_sgVertexPt 1 k

lemma sgSubMap_append {m n : ℕ} (w : Fin m → Fin 3) (u : Fin n → Fin 3)
    (x : sierpinskiGasket) :
    sgSubMap (Fin.append w u) x = sgSubMap w (sgSubMap u x) := by
  ext1; simp only [coe_sgSubMap_apply, sgTupleMap_def, list_ofFn_append, wordMap_append,
    Function.comp_apply]

private lemma sgSubMap_snoc {n : ℕ} (w : Fin n → Fin 3) (k : Fin 3) (x : sierpinskiGasket) :
    sgSubMap (Fin.snoc w k) x = sgSubMap w (sgBranchMap k x) := by
  ext1; simp only [coe_sgSubMap_apply, coe_sgBranchMap_apply, sgTupleMap_def, list_ofFn_snoc,
    wordMap_append, wordMap_singleton, Function.comp_apply]

private lemma sgSubMap_cons {n : ℕ} (k : Fin 3) (w : Fin n → Fin 3) (x : sierpinskiGasket) :
    sgSubMap (Fin.cons k w) x = sgBranchMap k (sgSubMap w x) := by
  ext1; simp only [coe_sgSubMap_apply, coe_sgBranchMap_apply, sgTupleMap_def, list_ofFn_cons,
    wordMap_cons, Function.comp_apply]

private lemma harmonic_subdivision_identity (a b c x y z : ℝ) :
    ((a - x) ^ 2 + (x - z) ^ 2 + (z - a) ^ 2) +
    ((x - b) ^ 2 + (b - y) ^ 2 + (y - x) ^ 2) +
    ((z - y) ^ 2 + (y - c) ^ 2 + (c - z) ^ 2) -
    (3 / 5 : ℝ) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) =
    2 * ((x - (2 * a + 2 * b + c) / 5) ^ 2 +
         (y - (2 * b + 2 * c + a) / 5) ^ 2 +
         (z - (2 * c + 2 * a + b) / 5) ^ 2) +
    ((x - (2 * a + 2 * b + c) / 5) - (y - (2 * b + 2 * c + a) / 5)) ^ 2 +
    ((y - (2 * b + 2 * c + a) / 5) - (z - (2 * c + 2 * a + b) / 5)) ^ 2 +
    ((z - (2 * c + 2 * a + b) / 5) - (x - (2 * a + 2 * b + c) / 5)) ^ 2 := by
  ring

private lemma cell_subdivision_le (g : C(sierpinskiGasket, ℝ)) {n : ℕ} (w : Fin n → Fin 3) :
    (3 / 5 : ℝ) * sgCellEnergy g w ≤ ∑ k : Fin 3, sgCellEnergy g (Fin.snoc w k) := by
  rw [Fin.sum_univ_three]
  simp only [sgCellEnergy_def, sgSubMap_snoc, sgBranchMap_vertex_self, sgBranchMap_vertex_mid_01,
    sgBranchMap_vertex_mid_12, sgBranchMap_vertex_mid_20]
  set a := g (sgSubMap w (sgVertexPt 0))
  set b := g (sgSubMap w (sgVertexPt 1))
  set c := g (sgSubMap w (sgVertexPt 2))
  set x := g (sgSubMap w (sgBranchMap 1 (sgVertexPt 0)))
  set y := g (sgSubMap w (sgBranchMap 2 (sgVertexPt 1)))
  set z := g (sgSubMap w (sgBranchMap 0 (sgVertexPt 2)))
  have hid := harmonic_subdivision_identity a b c x y z
  have hnonneg : 0 ≤
      2 * ((x - (2 * a + 2 * b + c) / 5) ^ 2 + (y - (2 * b + 2 * c + a) / 5) ^ 2 +
        (z - (2 * c + 2 * a + b) / 5) ^ 2) +
      ((x - (2 * a + 2 * b + c) / 5) - (y - (2 * b + 2 * c + a) / 5)) ^ 2 +
      ((y - (2 * b + 2 * c + a) / 5) - (z - (2 * c + 2 * a + b) / 5)) ^ 2 +
      ((z - (2 * c + 2 * a + b) / 5) - (x - (2 * a + 2 * b + c) / 5)) ^ 2 := by positivity
  linarith

/-- Monotonicity $\mathcal{E}_n(g) \le \mathcal{E}_{n+1}(g)$ of the level-$n$ graph energy on
$SG$. -/
theorem sgGraphEnergy_step_le (n : ℕ) (g : C(sierpinskiGasket, ℝ)) :
    sgGraphEnergy n g ≤ sgGraphEnergy (n + 1) g := by
  rw [sgGraphEnergy_def, sgGraphEnergy_def]
  have hsplit : ∑ w : Fin (n + 1) → Fin 3, sgCellEnergy g w =
      ∑ w : Fin n → Fin 3, ∑ k : Fin 3, sgCellEnergy g (Fin.snoc w k) := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Fin 3))
      (fun p : Fin 3 × (Fin n → Fin 3) ↦ sgCellEnergy g (Fin.snoc p.2 p.1))
      (fun w : Fin (n + 1) → Fin 3 ↦ sgCellEnergy g w) (fun _ ↦ rfl)).symm
  rw [hsplit]
  have hsum : (3 / 5 : ℝ) * ∑ w : Fin n → Fin 3, sgCellEnergy g w ≤
      ∑ w : Fin n → Fin 3, ∑ k : Fin 3, sgCellEnergy g (Fin.snoc w k) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦ cell_subdivision_le g w
  have hpow : ((5 / 3 : ℝ) ^ n) = ((5 / 3 : ℝ) ^ (n + 1)) * (3 / 5 : ℝ) := by rw [pow_succ]; ring
  rw [hpow, mul_assoc]; exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Non-decreasing monotonicity $m \le n \implies \mathcal{E}_m(g) \le \mathcal{E}_n(g)$ of the
level-$n$ graph energies. -/
theorem monotone_sgGraphEnergy (g : C(sierpinskiGasket, ℝ)) :
    Monotone (fun n : ℕ ↦ sgGraphEnergy n g) :=
  monotone_nat_of_le_succ fun n ↦ sgGraphEnergy_step_le n g

/-- Total Kigami energy $\mathcal{E}(g) = \sup_{n \in \mathbb{N}} \mathcal{E}_n(g)$ on $SG$. -/
noncomputable def sgEnergy (g : C(sierpinskiGasket, ℝ)) : ℝ :=
  sSup (Set.range fun n : ℕ ↦ sgGraphEnergy n g)

lemma sgEnergy_def (g : C(sierpinskiGasket, ℝ)) :
    sgEnergy g = sSup (Set.range fun n : ℕ ↦ sgGraphEnergy n g) := rfl

theorem sgEnergy_nonneg (g : C(sierpinskiGasket, ℝ)) : 0 ≤ sgEnergy g := by
  by_cases hbdd : BddAbove (Set.range fun n : ℕ ↦ sgGraphEnergy n g)
  · exact (sgGraphEnergy_nonneg 0 g).trans (le_csSup hbdd ⟨0, rfl⟩)
  · rw [sgEnergy_def, Real.sSup_of_not_bddAbove hbdd]

@[simp] theorem sgEnergy_zero : sgEnergy (0 : C(sierpinskiGasket, ℝ)) = 0 := by
  simp [sgEnergy_def, Set.range_const]
@[simp] theorem sgEnergy_const (c : ℝ) :
    sgEnergy (ContinuousMap.const sierpinskiGasket c) = 0 := by
  simp [sgEnergy_def, Set.range_const]
@[simp] theorem sgEnergy_neg (g : C(sierpinskiGasket, ℝ)) : sgEnergy (-g) = sgEnergy g := by
  simp [sgEnergy_def]

open scoped Pointwise in
@[simp] theorem sgEnergy_smul (c : ℝ) (g : C(sierpinskiGasket, ℝ)) :
    sgEnergy (c • g) = c ^ 2 * sgEnergy g := by
  have hr : (Set.range fun n : ℕ ↦ sgGraphEnergy n (c • g)) =
      (c ^ 2) • (Set.range fun n : ℕ ↦ sgGraphEnergy n g) := by
    ext y
    simp only [Set.mem_range, sgGraphEnergy_smul, Set.mem_smul_set, smul_eq_mul,
      exists_exists_eq_and]
  rw [sgEnergy_def, sgEnergy_def, hr, Real.sSup_smul_of_nonneg (sq_nonneg c), smul_eq_mul]

/-- Harmonicity predicate on $SG$: $\mathcal{E}_n(g) = \mathcal{E}_{n+1}(g)$ for all
$n \in \mathbb{N}$. -/
def IsHarmonicOnSG (g : C(sierpinskiGasket, ℝ)) : Prop :=
  ∀ n : ℕ, sgGraphEnergy n g = sgGraphEnergy (n + 1) g

/-- One-step $1/5$–$2/5$ harmonic subdivision rule on a cell triangle boundary value
`u : Fin 3 → ℝ`. -/
noncomputable def subHarmonic (k : Fin 3) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  match k with
  | 0 => ![u 0, (2 * u 0 + 2 * u 1 + u 2) / 5, (2 * u 0 + u 1 + 2 * u 2) / 5]
  | 1 => ![(2 * u 0 + 2 * u 1 + u 2) / 5, u 1, (u 0 + 2 * u 1 + 2 * u 2) / 5]
  | 2 => ![(2 * u 0 + u 1 + 2 * u 2) / 5, (u 0 + 2 * u 1 + 2 * u 2) / 5, u 2]

private lemma subHarmonic_self (k : Fin 3) (u : Fin 3 → ℝ) : subHarmonic k u k = u k := by
  rcases fin3_cases k with rfl | rfl | rfl <;> simp [subHarmonic]

private lemma subHarmonic_symm {a b : Fin 3} (hab : a ≠ b) (u : Fin 3 → ℝ) :
    subHarmonic a u b = subHarmonic b u a := by
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
    simp_all [subHarmonic]

/-- Iterated level-$n$ harmonic boundary values on the cell $L_w(SG)$ generated from $V_0$ values
`u : Fin 3 → ℝ`. -/
noncomputable def sgHarmonicVal (u : Fin 3 → ℝ) : ∀ {n : ℕ}, (Fin n → Fin 3) → Fin 3 → ℝ
  | 0, _ => u
  | n + 1, w => subHarmonic (w (Fin.last n)) (sgHarmonicVal u (fun i : Fin n ↦ w i.castSucc))

private lemma sgHarmonicVal_cons (u : Fin 3 → ℝ) :
    ∀ {n : ℕ} (a : Fin 3) (v : Fin n → Fin 3),
      sgHarmonicVal u (Fin.cons a v) = sgHarmonicVal (subHarmonic a u) v
  | 0, a, v => by
    have h0 : (Fin.cons a v : Fin 1 → Fin 3) (Fin.last 0) = a := rfl
    have hv : (fun i : Fin 0 ↦ (Fin.cons a v : Fin 1 → Fin 3) i.castSucc) = v := by
      ext i; exact Fin.elim0 i
    change subHarmonic ((Fin.cons a v : Fin 1 → Fin 3) (Fin.last 0))
        (sgHarmonicVal u (fun i : Fin 0 ↦ (Fin.cons a v : Fin 1 → Fin 3) i.castSucc)) =
      sgHarmonicVal (subHarmonic a u) v
    rw [h0, hv]; rfl
  | n + 1, a, v => by
    have hlast : (Fin.cons a v : Fin (n + 2) → Fin 3) (Fin.last (n + 1)) = v (Fin.last n) := rfl
    have hinit : (fun i : Fin (n + 1) ↦ (Fin.cons a v : Fin (n + 2) → Fin 3) i.castSucc) =
        Fin.cons a (fun i : Fin n ↦ v i.castSucc) := by
      ext i; cases i using Fin.cases <;> rfl
    change subHarmonic ((Fin.cons a v : Fin (n + 2) → Fin 3) (Fin.last (n + 1)))
        (sgHarmonicVal u (fun i : Fin (n + 1) ↦ (Fin.cons a v : Fin (n + 2) → Fin 3) i.castSucc)) =
      subHarmonic (v (Fin.last n)) (sgHarmonicVal (subHarmonic a u) (fun i : Fin n ↦ v i.castSucc))
    rw [hlast, hinit, sgHarmonicVal_cons u a (fun i : Fin n ↦ v i.castSucc)]

private lemma sgHarmonicVal_const (u : Fin 3 → ℝ) (n : ℕ) (a : Fin 3) :
    sgHarmonicVal u (fun _ : Fin n ↦ a) a = u a := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    have hconst : (fun _ : Fin (n + 1) ↦ a) = Fin.cons a (fun _ : Fin n ↦ a) := by
      ext i; cases i using Fin.cases <;> rfl
    rw [hconst, sgHarmonicVal_cons, ih, subHarmonic_self]

private lemma sgTupleMap_eq_sgVertex_iff {n : ℕ} (w : Fin n → Fin 3) (i j : Fin 3) :
    sgTupleMap w (sgVertex i) = sgVertex j ↔ i = j ∧ ∀ m : Fin n, w m = j := by
  induction n with
  | zero =>
    simp only [sgTupleMap_def, List.ofFn_zero, wordMap_nil, id_eq]
    exact ⟨fun h ↦ ⟨sgVertex_injective h, fun m ↦ Fin.elim0 m⟩, fun ⟨h, _⟩ ↦ by rw [h]⟩
  | succ n ih =>
    rw [← Fin.cons_self_tail w]
    simp only [sgTupleMap_def, list_ofFn_cons, wordMap_cons, Function.comp_apply]
    constructor
    · intro h
      have h0 : sgMap (w 0) (sgTupleMap (Fin.tail w) (sgVertex i)) = sgMap j (sgVertex j) := by
        rwa [sgMap_sgVertex_self]
      rcases eq_or_ne (w 0) j with hw0 | hw0
      · rw [hw0] at h0
        obtain ⟨hij, htail⟩ := (ih (Fin.tail w)).mp (isInjectiveIFS_sgMap j h0)
        refine ⟨hij, fun m ↦ ?_⟩
        cases m using Fin.cases with
        | zero => exact hw0
        | succ m => exact htail m
      · exfalso
        have h1 : sgMap (w 0) (sgTupleMap (Fin.tail w) (sgVertex i)) ∈
            (sgMap (w 0) '' sierpinskiGasket) ∩ (sgMap j '' sierpinskiGasket) :=
          ⟨⟨_, sgTupleMap_mem_sierpinskiGasket _ (sgVertex_mem_sierpinskiGasket i), rfl⟩,
            ⟨sgVertex j, sgVertex_mem_sierpinskiGasket j, h0.symm⟩⟩
        have h2 : sgMap (w 0) (sgVertex j) ∈
            (sgMap (w 0) '' sierpinskiGasket) ∩ (sgMap j '' sierpinskiGasket) :=
          ⟨⟨sgVertex j, sgVertex_mem_sierpinskiGasket j, rfl⟩,
            ⟨sgVertex (w 0), sgVertex_mem_sierpinskiGasket (w 0), by simp [sgMap_apply, add_comm]⟩⟩
        obtain ⟨hij, htail⟩ := (ih (Fin.tail w)).mp
          (isInjectiveIFS_sgMap (w 0) (subsingleton_inter_sgMap_image hw0 h1 h2))
        rcases hij with rfl
        have h0_eq : sgMap (w 0) (sgVertex i) = sgVertex i := by
          have : sgTupleMap (Fin.tail w) (sgVertex i) = sgVertex i :=
            (ih (Fin.tail w)).mpr ⟨rfl, htail⟩
          rw [← sgTupleMap_def, this] at h; exact h
        conv_rhs at h0_eq => rw [← sgMap_sgVertex_self i]
        exact hw0 ((sgMap_sgVertex_eq_iff hw0).mp h0_eq).2.symm
    · rintro ⟨rfl, hall⟩
      have hconst : Fin.cons (w 0) (Fin.tail w) = fun _ : Fin (n + 1) ↦ i := funext hall
      have hval := sgTupleMap_const_sgVertex (n + 1) i
      rw [← hconst, sgTupleMap_def, list_ofFn_cons, wordMap_cons, Function.comp_apply] at hval
      exact hval

private lemma sgHarmonicVal_overlap (u : Fin 3 → ℝ) :
    ∀ {n : ℕ} {w₁ w₂ : Fin n → Fin 3} {i₁ i₂ : Fin 3},
      sgSubMap w₁ (sgVertexPt i₁) = sgSubMap w₂ (sgVertexPt i₂) →
      sgHarmonicVal u w₁ i₁ = sgHarmonicVal u w₂ i₂
  | 0, w₁, w₂, i₁, i₂, h => by
    have hi : i₁ = i₂ := sgSubMap_sgVertexPt_injective w₁
      (h.trans (congr_arg (fun w ↦ sgSubMap w (sgVertexPt i₂)) (Subsingleton.elim w₂ w₁)))
    rw [Subsingleton.elim w₁ w₂, hi]
  | n + 1, w₁, w₂, i₁, i₂, h => by
    rw [← Fin.cons_self_tail w₁, ← Fin.cons_self_tail w₂, sgHarmonicVal_cons, sgHarmonicVal_cons]
    have hval : sgMap (w₁ 0) (sgTupleMap (Fin.tail w₁) (sgVertex i₁)) =
        sgMap (w₂ 0) (sgTupleMap (Fin.tail w₂) (sgVertex i₂)) := by
      have h' : sgTupleMap w₁ (sgVertex i₁) = sgTupleMap w₂ (sgVertex i₂) :=
        congr_arg Subtype.val h
      rw [← Fin.cons_self_tail w₁, ← Fin.cons_self_tail w₂] at h'
      simpa only [sgTupleMap_def, list_ofFn_cons, wordMap_cons, Function.comp_apply] using h'
    rcases eq_or_ne (w₁ 0) (w₂ 0) with hw0 | hw0
    · rw [hw0] at hval ⊢
      exact sgHarmonicVal_overlap (subHarmonic (w₂ 0) u)
        (Subtype.ext (isInjectiveIFS_sgMap (w₂ 0) hval))
    · have h1 : sgMap (w₁ 0) (sgTupleMap (Fin.tail w₁) (sgVertex i₁)) ∈
          (sgMap (w₁ 0) '' sierpinskiGasket) ∩ (sgMap (w₂ 0) '' sierpinskiGasket) :=
        ⟨⟨_, sgTupleMap_mem_sierpinskiGasket _ (sgVertex_mem_sierpinskiGasket i₁), rfl⟩,
          ⟨_, sgTupleMap_mem_sierpinskiGasket _ (sgVertex_mem_sierpinskiGasket i₂), hval.symm⟩⟩
      have h2 : sgMap (w₁ 0) (sgVertex (w₂ 0)) ∈
          (sgMap (w₁ 0) '' sierpinskiGasket) ∩ (sgMap (w₂ 0) '' sierpinskiGasket) :=
        ⟨⟨sgVertex (w₂ 0), sgVertex_mem_sierpinskiGasket (w₂ 0), rfl⟩,
          ⟨sgVertex (w₁ 0), sgVertex_mem_sierpinskiGasket (w₁ 0), by simp [sgMap_apply, add_comm]⟩⟩
      have h3 : sgMap (w₂ 0) (sgVertex (w₁ 0)) ∈
          (sgMap (w₁ 0) '' sierpinskiGasket) ∩ (sgMap (w₂ 0) '' sierpinskiGasket) :=
        ⟨⟨sgVertex (w₂ 0), sgVertex_mem_sierpinskiGasket (w₂ 0), by simp [sgMap_apply, add_comm]⟩,
          ⟨sgVertex (w₁ 0), sgVertex_mem_sierpinskiGasket (w₁ 0), rfl⟩⟩
      obtain ⟨hi₁, htail₁⟩ := (sgTupleMap_eq_sgVertex_iff (Fin.tail w₁) i₁ (w₂ 0)).mp
        (isInjectiveIFS_sgMap (w₁ 0) (subsingleton_inter_sgMap_image hw0 h1 h2))
      obtain ⟨hi₂, htail₂⟩ := (sgTupleMap_eq_sgVertex_iff (Fin.tail w₂) i₂ (w₁ 0)).mp
        (isInjectiveIFS_sgMap (w₂ 0) (subsingleton_inter_sgMap_image hw0 (hval ▸ h1) h3))
      rw [hi₁, hi₂, show Fin.tail w₁ = fun _ ↦ w₂ 0 from funext htail₁,
        show Fin.tail w₂ = fun _ ↦ w₁ 0 from funext htail₂,
        sgHarmonicVal_const, sgHarmonicVal_const, subHarmonic_symm hw0 u]

private lemma sgCellGlue_hover {n : ℕ} (f : (Fin n → Fin 3) → C(sierpinskiGasket, ℝ))
    (hf : ∀ ⦃w₁ w₂ : Fin n → Fin 3⦄ ⦃i₁ i₂ : Fin 3⦄,
      sgSubMap w₁ (sgVertexPt i₁) = sgSubMap w₂ (sgVertexPt i₂) →
      f w₁ (sgVertexPt i₁) = f w₂ (sgVertexPt i₂))
    ⦃w₁ w₂ : Fin n → Fin 3⦄ ⦃x : sierpinskiGasket⦄
    (hx₁ : x ∈ ({y : sierpinskiGasket | y.1 ∈ sgCell w₁}))
    (hx₂ : x ∈ ({y : sierpinskiGasket | y.1 ∈ sgCell w₂})) :
    (let _ := Classical.decPred fun w : Fin n → Fin 3 ↦ x.1 ∈ sgCell w
     if hx : x.1 ∈ sgCell w₁ then
       f w₁ ⟨sgTupleInvMap w₁ x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ else 0) =
    (let _ := Classical.decPred fun w : Fin n → Fin 3 ↦ x.1 ∈ sgCell w
     if hx : x.1 ∈ sgCell w₂ then
       f w₂ ⟨sgTupleInvMap w₂ x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ else 0) := by
  classical
  rcases eq_or_ne w₁ w₂ with rfl | hne
  · rfl
  · have hinter : x.1 ∈ sgTupleMap w₁ '' sgBoundarySet ∩ sgTupleMap w₂ '' sgBoundarySet := by
      rw [← sgCell_inter_sgCell_eq_of_ne hne]; exact ⟨hx₁, hx₂⟩
    rcases hinter with ⟨⟨_, ⟨i₁, rfl⟩, hx_eq₁⟩, ⟨_, ⟨i₂, rfl⟩, hx_eq₂⟩⟩
    have hu₁ : (⟨sgTupleInvMap w₁ x.1, sgTupleInvMap_mem_sierpinskiGasket hx₁⟩ :
        sierpinskiGasket) = sgVertexPt i₁ := Subtype.ext (by simp [← hx_eq₁])
    have hu₂ : (⟨sgTupleInvMap w₂ x.1, sgTupleInvMap_mem_sierpinskiGasket hx₂⟩ :
        sierpinskiGasket) = sgVertexPt i₂ := Subtype.ext (by simp [← hx_eq₂])
    simp only [hu₁, hu₂]
    split_ifs with h1 h2
    · exact hf (Subtype.ext (hx_eq₁.trans hx_eq₂.symm))
    · exact absurd hx₂ h2
    · exact absurd hx₁ h1
    · exact absurd hx₁ h1

/-- Continuous cellwise gluing of local functions `f w : C(SG, ℝ)` agreeing at shared level-$n$
cell boundary vertices. -/
noncomputable def sgCellGlue {n : ℕ} (f : (Fin n → Fin 3) → C(sierpinskiGasket, ℝ))
    (hf : ∀ ⦃w₁ w₂ : Fin n → Fin 3⦄ ⦃i₁ i₂ : Fin 3⦄,
      sgSubMap w₁ (sgVertexPt i₁) = sgSubMap w₂ (sgVertexPt i₂) →
      f w₁ (sgVertexPt i₁) = f w₂ (sgVertexPt i₂)) : C(sierpinskiGasket, ℝ) := by
  classical
  let S : (Fin n → Fin 3) → Set sierpinskiGasket := fun w ↦ {x | x.1 ∈ sgCell w}
  let br : (Fin n → Fin 3) → sierpinskiGasket → ℝ := fun w x ↦
    if hx : x.1 ∈ sgCell w then
      f w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩
    else 0
  exact ⟨Set.piecewiseCover S br 0,
    Set.continuous_piecewiseCover_of_iUnion_eq_univ
      (fun w ↦ (isCompact_sgCell w).isClosed.preimage continuous_subtype_val)
      (eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr (exists_mem_sgCell x))
      (fun w₁ w₂ x hx₁ hx₂ ↦ by simpa [br] using sgCellGlue_hover f hf hx₁ hx₂)
      (fun w ↦ by
        rw [continuousOn_iff_continuous_domRestrict]
        let inv : S w → sierpinskiGasket :=
          fun y ↦ ⟨sgTupleInvMap w y.1.1, sgTupleInvMap_mem_sierpinskiGasket y.2⟩
        have hinv : Continuous inv :=
          ((continuous_sgTupleInvMap w).comp
            (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
        have heq : (S w).domRestrict (br w) = fun y : S w ↦ f w (inv y) :=
          funext fun y ↦ dite_eq_left y.2
        rw [heq]; exact (f w).continuous.comp hinv)⟩

private lemma sgCellGlue_of_mem {n : ℕ} (f : (Fin n → Fin 3) → C(sierpinskiGasket, ℝ))
    (hf : ∀ ⦃w₁ w₂ : Fin n → Fin 3⦄ ⦃i₁ i₂ : Fin 3⦄,
      sgSubMap w₁ (sgVertexPt i₁) = sgSubMap w₂ (sgVertexPt i₂) →
      f w₁ (sgVertexPt i₁) = f w₂ (sgVertexPt i₂))
    {w : Fin n → Fin 3} {x : sierpinskiGasket} (hx : x.1 ∈ sgCell w) :
    sgCellGlue f hf x = f w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ := by
  classical
  change Set.piecewiseCover (fun w' : Fin n → Fin 3 ↦ {y : sierpinskiGasket | y.1 ∈ sgCell w'})
    (fun w' y ↦ if hy : y.1 ∈ sgCell w' then
      f w' ⟨sgTupleInvMap w' y.1, sgTupleInvMap_mem_sierpinskiGasket hy⟩ else 0) 0 x = _
  rw [Set.piecewiseCover_of_mem
    (S := fun w' : Fin n → Fin 3 ↦ {y : sierpinskiGasket | y.1 ∈ sgCell w'})
    (fun w₁ w₂ y hy₁ hy₂ ↦ by simpa using sgCellGlue_hover f hf hy₁ hy₂) hx]
  simp only [hx, ↓reduceDIte]

private lemma sgCellGlue_sgSubMap {n : ℕ} (f : (Fin n → Fin 3) → C(sierpinskiGasket, ℝ))
    (hf : ∀ ⦃w₁ w₂ : Fin n → Fin 3⦄ ⦃i₁ i₂ : Fin 3⦄,
      sgSubMap w₁ (sgVertexPt i₁) = sgSubMap w₂ (sgVertexPt i₂) →
      f w₁ (sgVertexPt i₁) = f w₂ (sgVertexPt i₂))
    (w : Fin n → Fin 3) (u : sierpinskiGasket) : sgCellGlue f hf (sgSubMap w u) = f w u := by
  have hx : (sgSubMap w u).1 ∈ sgCell w := ⟨u.1, u.2, rfl⟩
  rw [sgCellGlue_of_mem f hf hx]; congr 1; ext1; simp

/-- Level-$n$ piecewise affine harmonic approximant on $SG$ with boundary values `u : Fin 3 → ℝ`. -/
noncomputable def sgHarmonicApprox (u : Fin 3 → ℝ) (n : ℕ) : C(sierpinskiGasket, ℝ) :=
  sgCellGlue (fun w : Fin n → Fin 3 ↦ sgAffineInterp (sgHarmonicVal u w))
    (fun _ _ _ _ h ↦ by simp only [sgAffineInterp_sgVertexPt]; exact sgHarmonicVal_overlap u h)

private lemma sgHarmonicApprox_of_mem (u : Fin 3 → ℝ) {n : ℕ}
    {w : Fin n → Fin 3} {x : sierpinskiGasket} (hx : x.1 ∈ sgCell w) :
    sgHarmonicApprox u n x = sgAffineInterp (sgHarmonicVal u w)
      ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ := sgCellGlue_of_mem _ _ hx

private lemma sgHarmonicApprox_sgSubMap_sgVertexPt (u : Fin 3 → ℝ) {n : ℕ}
    (w : Fin n → Fin 3) (i : Fin 3) :
    sgHarmonicApprox u n (sgSubMap w (sgVertexPt i)) = sgHarmonicVal u w i := by
  rw [sgHarmonicApprox, sgCellGlue_sgSubMap, sgAffineInterp_sgVertexPt]

private lemma sgHarmonicApprox_succ_sgBranchMap (u : Fin 3 → ℝ) (n : ℕ) (a : Fin 3)
    (x : sierpinskiGasket) :
    sgHarmonicApprox u (n + 1) (sgBranchMap a x) = sgHarmonicApprox (subHarmonic a u) n x := by
  rcases exists_mem_sgCell (N := n) x with ⟨v, y, hy, hyx⟩
  have hsub : x = sgSubMap v ⟨y, hy⟩ := Subtype.ext hyx.symm
  rw [hsub, ← sgSubMap_cons, sgHarmonicApprox, sgHarmonicApprox, sgCellGlue_sgSubMap,
    sgCellGlue_sgSubMap, sgHarmonicVal_cons]

private def osc3 (u : Fin 3 → ℝ) : ℝ :=
  max (max (u 0) (u 1)) (u 2) - min (min (u 0) (u 1)) (u 2)

private lemma osc3_nonneg (u : Fin 3 → ℝ) : 0 ≤ osc3 u := by
  dsimp [osc3]
  linarith [(min_le_left (min (u 0) (u 1)) (u 2)).trans (min_le_left (u 0) (u 1)),
    (le_max_left (u 0) (u 1)).trans (le_max_left (max (u 0) (u 1)) (u 2))]

private lemma osc3_subHarmonic_le (k : Fin 3) (u : Fin 3 → ℝ) :
    osc3 (subHarmonic k u) ≤ (3 / 5 : ℝ) * osc3 u := by
  dsimp [osc3]
  set M := max (max (u 0) (u 1)) (u 2)
  set m := min (min (u 0) (u 1)) (u 2)
  have hm0 : m ≤ u 0 := (min_le_left _ _).trans (min_le_left (u 0) (u 1))
  have hm1 : m ≤ u 1 := (min_le_left _ _).trans (min_le_right (u 0) (u 1))
  have hm2 : m ≤ u 2 := min_le_right _ _
  have hM0 : u 0 ≤ M := (le_max_left (u 0) (u 1)).trans (le_max_left _ _)
  have hM1 : u 1 ≤ M := (le_max_right (u 0) (u 1)).trans (le_max_left _ _)
  have hM2 : u 2 ≤ M := le_max_right _ _
  rcases fin3_cases k with rfl | rfl | rfl <;>
    simp only [subHarmonic, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  · have hmax := max_le (max_le (by linarith : u 0 ≤ (2 * u 0 + 3 * M) / 5)
      (by linarith : (2 * u 0 + 2 * u 1 + u 2) / 5 ≤ (2 * u 0 + 3 * M) / 5))
      (by linarith : (2 * u 0 + u 1 + 2 * u 2) / 5 ≤ (2 * u 0 + 3 * M) / 5)
    have hmin := le_min (le_min (by linarith : (2 * u 0 + 3 * m) / 5 ≤ u 0)
      (by linarith : (2 * u 0 + 3 * m) / 5 ≤ (2 * u 0 + 2 * u 1 + u 2) / 5))
      (by linarith : (2 * u 0 + 3 * m) / 5 ≤ (2 * u 0 + u 1 + 2 * u 2) / 5)
    linarith
  · have hmax := max_le
      (max_le (by linarith : (2 * u 0 + 2 * u 1 + u 2) / 5 ≤ (2 * u 1 + 3 * M) / 5)
        (by linarith : u 1 ≤ (2 * u 1 + 3 * M) / 5))
      (by linarith : (u 0 + 2 * u 1 + 2 * u 2) / 5 ≤ (2 * u 1 + 3 * M) / 5)
    have hmin := le_min (le_min
      (by linarith : (2 * u 1 + 3 * m) / 5 ≤ (2 * u 0 + 2 * u 1 + u 2) / 5)
      (by linarith : (2 * u 1 + 3 * m) / 5 ≤ u 1))
      (by linarith : (2 * u 1 + 3 * m) / 5 ≤ (u 0 + 2 * u 1 + 2 * u 2) / 5)
    linarith
  · have hmax := max_le
      (max_le (by linarith : (2 * u 0 + u 1 + 2 * u 2) / 5 ≤ (2 * u 2 + 3 * M) / 5)
        (by linarith : (u 0 + 2 * u 1 + 2 * u 2) / 5 ≤ (2 * u 2 + 3 * M) / 5))
      (by linarith : u 2 ≤ (2 * u 2 + 3 * M) / 5)
    have hmin := le_min (le_min
      (by linarith : (2 * u 2 + 3 * m) / 5 ≤ (2 * u 0 + u 1 + 2 * u 2) / 5)
      (by linarith : (2 * u 2 + 3 * m) / 5 ≤ (u 0 + 2 * u 1 + 2 * u 2) / 5))
      (by linarith : (2 * u 2 + 3 * m) / 5 ≤ u 2)
    linarith

private lemma osc3_sgHarmonicVal_le (u : Fin 3 → ℝ) :
    ∀ {n : ℕ} (w : Fin n → Fin 3), osc3 (sgHarmonicVal u w) ≤ (3 / 5 : ℝ) ^ n * osc3 u
  | 0, _ => by simp [sgHarmonicVal]
  | n + 1, w => by
    simp only [sgHarmonicVal, pow_succ']
    rw [mul_assoc]
    exact (osc3_subHarmonic_le (w (Fin.last n))
      (sgHarmonicVal u (fun i : Fin n ↦ w i.castSucc))).trans
      (mul_le_mul_of_nonneg_left
        (osc3_sgHarmonicVal_le u (fun i : Fin n ↦ w i.castSucc)) (by norm_num : (0 : ℝ) ≤ 3 / 5))

private lemma sgCodingMap_triangle_bounds (ω : ℕ → Fin 3) :
    0 ≤ (sgCodingMap ω).ofLp 1 ∧
    (sgCodingMap ω).ofLp 1 ≤ Real.sqrt 3 * (sgCodingMap ω).ofLp 0 ∧
    (sgCodingMap ω).ofLp 1 ≤ Real.sqrt 3 * (1 - (sgCodingMap ω).ofLp 0) := by
  have hsum1 : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
    have h1 : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n ↦ (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) :=
      funext fun n ↦ pow_succ (1 / 2 : ℝ) n
    rw [h1, tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hsumm : ∀ f : ℕ → ℝ, (∀ n, |f n| ≤ 2) →
      Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * f n) := by
    intro f hf
    have hdom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * 2) := by
      have h1 : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * 2) = fun n ↦ (1 / 2 : ℝ) ^ n :=
        funext fun n ↦ by rw [pow_succ]; ring
      rw [h1]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_norm_bounded hdom fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1))]
    exact mul_le_mul_of_nonneg_left (hf n) (by positivity)
  have hhas : ∀ j : Fin 2,
      HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (sgVertex (ω n)).ofLp j)
        ((sgCodingMap ω).ofLp j) := fun j ↦ by
    rw [sgCodingMap_def]
    have hsum_eq : ∀ s : Finset ℕ,
        (∑ x ∈ s, (1 / 2 : ℝ) ^ (x + 1) • sgVertex (ω x)).ofLp j =
          ∑ x ∈ s, (1 / 2 : ℝ) ^ (x + 1) * (sgVertex (ω x)).ofLp j := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    have htend : Tendsto
        (fun s : Finset ℕ ↦ ∑ x ∈ s, (1 / 2 : ℝ) ^ (x + 1) * (sgVertex (ω x)).ofLp j)
        atTop (𝓝 ((sgCodingMap ω).ofLp j)) := by
      simp_rw [← hsum_eq]
      exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).continuousAt.tendsto.comp
        (summable_sgCodingTerm ω).hasSum
    exact htend
  have hc0 := (hhas 0).tsum_eq.symm
  have hc1 := (hhas 1).tsum_eq.symm
  have h3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h3_le : Real.sqrt 3 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hb0 : ∀ n, |(sgVertex (ω n)).ofLp 0| ≤ 2 := fun n ↦ by
    rcases fin3_cases (ω n) with h0 | h0 | h0 <;> rw [h0]
    · simp
    · simp
    · simp; norm_num
  have hb1 : ∀ n, |(sgVertex (ω n)).ofLp 1| ≤ 2 := fun n ↦ by
    rcases fin3_cases (ω n) with h0 | h0 | h0 <;> rw [h0]
    · simp
    · simp
    · simp only [sgVertex_two, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [abs_div, abs_of_nonneg h3, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hc1]; refine tsum_nonneg fun n ↦ mul_nonneg (by positivity) ?_
    rcases fin3_cases (ω n) with h0 | h0 | h0 <;> rw [h0]
    · simp
    · simp
    · simp only [sgVertex_two, Matrix.cons_val_one, Matrix.cons_val_zero]; positivity
  · rw [hc0, hc1, ← tsum_mul_left, ← sub_nonneg,
      ← (Summable.tsum_sub ((hsumm _ hb0).mul_left _) (hsumm _ hb1))]
    rw [show (fun n : ℕ ↦ Real.sqrt 3 * ((1 / 2 : ℝ) ^ (n + 1) * (sgVertex (ω n)).ofLp 0) -
        (1 / 2 : ℝ) ^ (n + 1) * (sgVertex (ω n)).ofLp 1) =
        fun n ↦ (1 / 2 : ℝ) ^ (n + 1) *
          (Real.sqrt 3 * (sgVertex (ω n)).ofLp 0 - (sgVertex (ω n)).ofLp 1) from
      funext fun n ↦ by ring]
    refine tsum_nonneg fun n ↦ mul_nonneg (by positivity) ?_
    rcases fin3_cases (ω n) with h0 | h0 | h0 <;> rw [h0]
    · simp
    · simp
    · simp; linarith
  · have h1sub : 1 - (sgCodingMap ω).ofLp 0 =
        ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (1 - (sgVertex (ω n)).ofLp 0) := by
      have hs1 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
        simpa only [mul_one] using hsumm (fun _ ↦ (1 : ℝ)) (fun _ ↦ by norm_num)
      have hs0 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (sgVertex (ω n)).ofLp 0) :=
        hsumm (fun n ↦ (sgVertex (ω n)).ofLp 0) hb0
      conv_lhs => rw [← hsum1, hc0]
      rw [← (Summable.tsum_sub hs1 hs0)]
      refine tsum_congr fun n ↦ by ring
    have hs10 : Summable (fun n : ℕ ↦
        (1 / 2 : ℝ) ^ (n + 1) * (1 - (sgVertex (ω n)).ofLp 0)) :=
      hsumm (fun n ↦ 1 - (sgVertex (ω n)).ofLp 0) fun n ↦ by
        have := abs_sub (1 : ℝ) ((sgVertex (ω n)).ofLp 0)
        rcases fin3_cases (ω n) with h0 | h0 | h0 <;> rw [h0]
        · simp at this ⊢
        · simp at this ⊢
        · simp at this ⊢; norm_num
    rw [h1sub, hc1, ← tsum_mul_left, ← sub_nonneg,
      ← (Summable.tsum_sub (hs10.mul_left _) (hsumm (fun n ↦ (sgVertex (ω n)).ofLp 1) hb1))]
    rw [show (fun n : ℕ ↦ Real.sqrt 3 *
          ((1 / 2 : ℝ) ^ (n + 1) * (1 - (sgVertex (ω n)).ofLp 0)) -
        (1 / 2 : ℝ) ^ (n + 1) * (sgVertex (ω n)).ofLp 1) =
        fun n ↦ (1 / 2 : ℝ) ^ (n + 1) *
          (Real.sqrt 3 * (1 - (sgVertex (ω n)).ofLp 0) - (sgVertex (ω n)).ofLp 1) from
      funext fun n ↦ by ring]
    refine tsum_nonneg fun n ↦ mul_nonneg (by positivity) ?_
    rcases fin3_cases (ω n) with h0 | h0 | h0 <;> rw [h0]
    · simp
    · simp
    · simp; linarith

private lemma sgAffineInterp_bounds (u : Fin 3 → ℝ) (x : sierpinskiGasket) :
    min (min (u 0) (u 1)) (u 2) ≤ sgAffineInterp u x ∧
      sgAffineInterp u x ≤ max (max (u 0) (u 1)) (u 2) := by
  have hx_range : x.1 ∈ Set.range sgCodingMap := by rw [isCodingMap_sgCodingMap.1]; exact x.2
  rcases hx_range with ⟨ω, hω⟩
  have hb := sgCodingMap_triangle_bounds ω
  rw [hω] at hb
  have h3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let t0 : ℝ := 1 - x.1.ofLp 0 - x.1.ofLp 1 / Real.sqrt 3
  let t1 : ℝ := x.1.ofLp 0 - x.1.ofLp 1 / Real.sqrt 3
  let t2 : ℝ := 2 * x.1.ofLp 1 / Real.sqrt 3
  have ht0 : 0 ≤ t0 := by
    dsimp [t0]
    rw [sub_sub, sub_nonneg, ← le_sub_iff_add_le', div_le_iff₀ h3_pos]
    linarith [hb.2.2]
  have ht1 : 0 ≤ t1 := by dsimp [t1]; rw [sub_nonneg, div_le_iff₀ h3_pos]; linarith [hb.2.1]
  have ht2 : 0 ≤ t2 := by
    dsimp [t2]; exact div_nonneg (mul_nonneg (by norm_num) hb.1) h3_pos.le
  have htsum : t0 + t1 + t2 = 1 := by dsimp [t0, t1, t2]; ring
  have hcomb : sgAffineInterp u x = t0 * u 0 + t1 * u 1 + t2 * u 2 := by
    rw [sgAffineInterp_def]; dsimp [t0, t1, t2]; field_simp [h3_pos.ne']; ring
  set M := max (max (u 0) (u 1)) (u 2)
  set m := min (min (u 0) (u 1)) (u 2)
  have hm0 : m ≤ u 0 := (min_le_left _ _).trans (min_le_left (u 0) (u 1))
  have hm1 : m ≤ u 1 := (min_le_left _ _).trans (min_le_right (u 0) (u 1))
  have hm2 : m ≤ u 2 := min_le_right _ _
  have hM0 : u 0 ≤ M := (le_max_left (u 0) (u 1)).trans (le_max_left _ _)
  have hM1 : u 1 ≤ M := (le_max_right (u 0) (u 1)).trans (le_max_left _ _)
  have hM2 : u 2 ≤ M := le_max_right _ _
  have hm_id : m = (t0 + t1 + t2) * m := by rw [htsum, one_mul]
  have hM_id : M = (t0 + t1 + t2) * M := by rw [htsum, one_mul]
  rw [hcomb]; exact ⟨by nlinarith, by nlinarith⟩

private lemma sgHarmonicVal_step_bounds (u : Fin 3 → ℝ) (k : ℕ) {n : ℕ}
    (w : Fin n → Fin 3) (v : Fin k → Fin 3) :
    min (min (sgHarmonicVal u w 0) (sgHarmonicVal u w 1)) (sgHarmonicVal u w 2) ≤
      min (min (sgHarmonicVal u (Fin.append w v) 0) (sgHarmonicVal u (Fin.append w v) 1))
        (sgHarmonicVal u (Fin.append w v) 2) ∧
    max (max (sgHarmonicVal u (Fin.append w v) 0) (sgHarmonicVal u (Fin.append w v) 1))
      (sgHarmonicVal u (Fin.append w v) 2) ≤
    max (max (sgHarmonicVal u w 0) (sgHarmonicVal u w 1)) (sgHarmonicVal u w 2) := by
  induction k with
  | zero =>
    have happ : Fin.append w v = w := by
      funext i; simp only [Fin.append, Fin.addCases]
      split_ifs with h
      · exact congr_arg w (Fin.ext rfl)
      · omega
    rw [happ]; exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    have happ : Fin.append w v = Fin.snoc (Fin.append w (fun i : Fin k ↦ v i.castSucc))
        (v (Fin.last k)) := by
      ext i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · rw [Fin.append_left]
        have hcast : Fin.castAdd (k + 1) a = (Fin.castAdd k a).castSucc := rfl
        rw [hcast, Fin.snoc_castSucc, Fin.append_left]
      · rw [Fin.append_right]
        refine Fin.lastCases ?_ (fun c ↦ ?_) b
        · have hlast : Fin.natAdd n (Fin.last k) = Fin.last (n + k) := rfl
          simp [hlast]
        · have hsucc : Fin.natAdd n c.castSucc = (Fin.natAdd n c).castSucc := rfl
          rw [hsucc, Fin.snoc_castSucc, Fin.append_right]
    have hval : sgHarmonicVal u (Fin.append w v) =
        subHarmonic (v (Fin.last k))
          (sgHarmonicVal u (Fin.append w (fun i : Fin k ↦ v i.castSucc))) := by
      rw [happ]; simp [sgHarmonicVal]
    rw [hval]
    obtain ⟨hmin_ih, hmax_ih⟩ := ih (fun i : Fin k ↦ v i.castSucc)
    set z := sgHarmonicVal u (Fin.append w (fun i : Fin k ↦ v i.castSucc))
    set M := max (max (z 0) (z 1)) (z 2)
    set m := min (min (z 0) (z 1)) (z 2)
    have hm0 : m ≤ z 0 := (min_le_left _ _).trans (min_le_left (z 0) (z 1))
    have hm1 : m ≤ z 1 := (min_le_left _ _).trans (min_le_right (z 0) (z 1))
    have hm2 : m ≤ z 2 := min_le_right _ _
    have hM0 : z 0 ≤ M := (le_max_left (z 0) (z 1)).trans (le_max_left _ _)
    have hM1 : z 1 ≤ M := (le_max_right (z 0) (z 1)).trans (le_max_left _ _)
    have hM2 : z 2 ≤ M := le_max_right _ _
    have hstep : m ≤ min (min (subHarmonic (v (Fin.last k)) z 0)
        (subHarmonic (v (Fin.last k)) z 1)) (subHarmonic (v (Fin.last k)) z 2) ∧
        max (max (subHarmonic (v (Fin.last k)) z 0) (subHarmonic (v (Fin.last k)) z 1))
          (subHarmonic (v (Fin.last k)) z 2) ≤ M := by
      rcases fin3_cases (v (Fin.last k)) with h0 | h0 | h0 <;>
        simp only [h0, subHarmonic, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
          Fin.succ_zero_eq_one] <;>
        exact ⟨le_min (le_min (by linarith) (by linarith)) (by linarith),
          max_le (max_le (by linarith) (by linarith)) (by linarith)⟩
    exact ⟨hmin_ih.trans hstep.1, hstep.2.trans hmax_ih⟩

private lemma dist_sgHarmonicApprox_le (u : Fin 3 → ℝ) {n m : ℕ} (hnm : n ≤ m) :
    dist (sgHarmonicApprox u m) (sgHarmonicApprox u n) ≤ (3 / 5 : ℝ) ^ n * osc3 u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  refine (ContinuousMap.dist_le (mul_nonneg (by positivity) (osc3_nonneg u))).mpr fun x ↦ ?_
  rcases exists_mem_sgCell (N := n) x with ⟨w, y, hy, hyx⟩
  rcases exists_mem_sgCell (N := k) (⟨y, hy⟩ : sierpinskiGasket) with ⟨v, z, hz, hzy⟩
  have hxwv : x.1 ∈ sgCell (Fin.append w v) := by
    refine ⟨z, hz, ?_⟩
    have hzy' : sgTupleMap v z = y := hzy
    have happ_val : sgTupleMap (Fin.append w v) z = sgTupleMap w (sgTupleMap v z) := by
      simp only [sgTupleMap_def, list_ofFn_append, wordMap_append, Function.comp_apply]
    rw [happ_val, hzy', hyx]
  rw [sgHarmonicApprox_of_mem u hxwv, sgHarmonicApprox_of_mem u ⟨y, hy, hyx⟩, Real.dist_eq]
  obtain ⟨hb1_lo, hb1_hi⟩ := sgAffineInterp_bounds (sgHarmonicVal u (Fin.append w v))
    ⟨sgTupleInvMap (Fin.append w v) x.1, sgTupleInvMap_mem_sierpinskiGasket hxwv⟩
  obtain ⟨hb2_lo, hb2_hi⟩ := sgAffineInterp_bounds (sgHarmonicVal u w)
    ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket ⟨y, hy, hyx⟩⟩
  obtain ⟨hv_lo, hv_hi⟩ := sgHarmonicVal_step_bounds u k w v
  have hosc := osc3_sgHarmonicVal_le u w
  dsimp [osc3] at hosc ⊢
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

lemma cauchySeq_sgHarmonicApprox (u : Fin 3 → ℝ) :
    CauchySeq (sgHarmonicApprox u) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have htend : Tendsto (fun n : ℕ ↦ (3 / 5 : ℝ) ^ n * osc3 u) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (3 / 5 : ℝ) < 1)).mul_const (osc3 u)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hNN : (3 / 5 : ℝ) ^ N * osc3 u < ε / 2 := by
    have := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (osc3_nonneg u))] at this
    exact this
  calc dist (sgHarmonicApprox u m) (sgHarmonicApprox u n)
      ≤ dist (sgHarmonicApprox u m) (sgHarmonicApprox u N) +
        dist (sgHarmonicApprox u n) (sgHarmonicApprox u N) := dist_triangle_right _ _ _
    _ ≤ (3 / 5 : ℝ) ^ N * osc3 u + (3 / 5 : ℝ) ^ N * osc3 u :=
        add_le_add (dist_sgHarmonicApprox_le u hm) (dist_sgHarmonicApprox_le u hn)
    _ < ε := by linarith

/-- Harmonic extension $h_u \in C(SG, \mathbb{R})$ of prescribed boundary values
$u : \mathrm{Fin}\,3 \to \mathbb{R}$ on $V_0$, constructed as the uniform limit of iterated
$1/5$–$2/5$ harmonic subdivisions. -/
noncomputable def sgHarmonicExt (u : Fin 3 → ℝ) : C(sierpinskiGasket, ℝ) := by
  have := (ContinuousMap.isometryEquivBoundedOfCompact sierpinskiGasket ℝ).completeSpace
  exact Classical.choose (cauchySeq_tendsto_of_complete (cauchySeq_sgHarmonicApprox u))

private lemma tendsto_sgHarmonicApprox (u : Fin 3 → ℝ) :
    Tendsto (sgHarmonicApprox u) atTop (𝓝 (sgHarmonicExt u)) := by
  have := (ContinuousMap.isometryEquivBoundedOfCompact sierpinskiGasket ℝ).completeSpace
  exact Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchySeq_sgHarmonicApprox u))

private def appendConstWord {n : ℕ} (w : Fin n → Fin 3) (i : Fin 3) :
    (k : ℕ) → (Fin (n + k) → Fin 3)
  | 0 => w
  | k + 1 => Fin.snoc (appendConstWord w i k) i

private lemma sgSubMap_appendConstWord {n : ℕ} (w : Fin n → Fin 3) (i : Fin 3) (k : ℕ) :
    sgSubMap (appendConstWord w i k) (sgVertexPt i) = sgSubMap w (sgVertexPt i) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [appendConstWord, sgSubMap_snoc, sgBranchMap_vertex_self, ih]

private lemma sgHarmonicVal_appendConstWord (u : Fin 3 → ℝ) {n : ℕ}
    (w : Fin n → Fin 3) (i : Fin 3) (k : ℕ) :
    sgHarmonicVal u (appendConstWord w i k) i = sgHarmonicVal u w i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [appendConstWord, sgHarmonicVal, Fin.snoc_last, Fin.snoc_castSucc]
    rw [subHarmonic_self]; exact ih

private lemma sgHarmonicExt_sgSubMap_sgVertexPt (u : Fin 3 → ℝ) {n : ℕ}
    (w : Fin n → Fin 3) (i : Fin 3) :
    sgHarmonicExt u (sgSubMap w (sgVertexPt i)) = sgHarmonicVal u w i := by
  have hev : Tendsto (fun m : ℕ ↦ sgHarmonicApprox u m (sgSubMap w (sgVertexPt i))) atTop
      (𝓝 (sgHarmonicExt u (sgSubMap w (sgVertexPt i)))) :=
    ((continuous_eval_const (sgSubMap w (sgVertexPt i))).tendsto _).comp
      (tendsto_sgHarmonicApprox u)
  have hconst : ∀ m : ℕ, m ≥ n →
      sgHarmonicApprox u m (sgSubMap w (sgVertexPt i)) = sgHarmonicVal u w i := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [← sgSubMap_appendConstWord w i k, sgHarmonicApprox_sgSubMap_sgVertexPt,
      sgHarmonicVal_appendConstWord]
  exact tendsto_nhds_unique hev
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n, fun m hm ↦ (hconst m hm).symm⟩))

@[simp] theorem sgHarmonicExt_sgVertexPt (u : Fin 3 → ℝ) (i : Fin 3) :
    sgHarmonicExt u (sgVertexPt i) = u i := by
  have h0 := sgHarmonicExt_sgSubMap_sgVertexPt u (fun _ : Fin 0 ↦ (0 : Fin 3)) i
  have hpt : sgSubMap (fun _ : Fin 0 ↦ (0 : Fin 3)) (sgVertexPt i) = sgVertexPt i :=
    Subtype.ext (sgTupleMap_const_sgVertex 0 i)
  rwa [hpt] at h0

theorem sgHarmonicExt_comp_sgBranchMap (u : Fin 3 → ℝ) (a : Fin 3) :
    (sgHarmonicExt u).comp (sgBranchMap a) = sgHarmonicExt (subHarmonic a u) := by
  ext x
  have h1 : Tendsto (fun n : ℕ ↦ sgHarmonicApprox u (n + 1) (sgBranchMap a x)) atTop
      (𝓝 (sgHarmonicExt u (sgBranchMap a x))) :=
    (((continuous_eval_const (sgBranchMap a x)).tendsto _).comp
      (tendsto_sgHarmonicApprox u)).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ ↦ sgHarmonicApprox (subHarmonic a u) n x) atTop
      (𝓝 (sgHarmonicExt (subHarmonic a u) x)) :=
    ((continuous_eval_const x).tendsto _).comp
      (tendsto_sgHarmonicApprox (subHarmonic a u))
  have heq : (fun n : ℕ ↦ sgHarmonicApprox u (n + 1) (sgBranchMap a x)) =
      fun n : ℕ ↦ sgHarmonicApprox (subHarmonic a u) n x :=
    funext fun n ↦ sgHarmonicApprox_succ_sgBranchMap u n a x
  rw [heq] at h1; exact tendsto_nhds_unique h1 h2

lemma sgGraphEnergy_succ_eq_sum (m : ℕ) (g : C(sierpinskiGasket, ℝ)) :
    sgGraphEnergy (m + 1) g =
      (5 / 3 : ℝ) * ∑ a : Fin 3, sgGraphEnergy m (g.comp (sgBranchMap a)) := by
  rw [sgGraphEnergy_def (m + 1)]
  simp_rw [sgGraphEnergy_def m]
  rw [← Finset.mul_sum]
  have hsum : ∑ w : Fin (m + 1) → Fin 3, sgCellEnergy g w =
      ∑ a : Fin 3, ∑ v : Fin m → Fin 3, sgCellEnergy (g.comp (sgBranchMap a)) v := by
    rw [← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin 3))
      (fun p : Fin 3 × (Fin m → Fin 3) ↦ sgCellEnergy (g.comp (sgBranchMap p.1)) p.2)
      (fun w : Fin (m + 1) → Fin 3 ↦ sgCellEnergy g w)
      fun p ↦ ?_).symm
    simp only [Fin.consEquiv_apply, sgCellEnergy_def, sgSubMap_cons, ContinuousMap.comp_apply]
  rw [hsum, pow_succ', mul_assoc]

lemma sgGraphEnergy_add_eq_sum (M k : ℕ) (g : C(sierpinskiGasket, ℝ)) :
    sgGraphEnergy (M + k) g =
      ((5 / 3 : ℝ) ^ M) * ∑ w : Fin M → Fin 3, sgGraphEnergy k (g.comp (sgSubMap w)) := by
  induction M generalizing g with
  | zero =>
    rw [zero_add, pow_zero, one_mul, Fintype.sum_unique]
    congr 1
  | succ M ih =>
    have hadd : M + 1 + k = M + k + 1 := by omega
    rw [hadd, sgGraphEnergy_succ_eq_sum]
    simp_rw [ih]
    have hsum : ∑ w : Fin (M + 1) → Fin 3, sgGraphEnergy k (g.comp (sgSubMap w)) =
        ∑ a : Fin 3, ∑ v : Fin M → Fin 3,
          sgGraphEnergy k ((g.comp (sgBranchMap a)).comp (sgSubMap v)) := by
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (M + 1) ↦ Fin 3))
        (fun p : Fin 3 × (Fin M → Fin 3) ↦
          sgGraphEnergy k ((g.comp (sgBranchMap p.1)).comp (sgSubMap p.2)))
        (fun w : Fin (M + 1) → Fin 3 ↦ sgGraphEnergy k (g.comp (sgSubMap w)))
        fun p ↦ ?_).symm
      congr 1; ext x; simp [Fin.consEquiv_apply, sgSubMap_cons]
    rw [hsum, pow_succ', ← Finset.mul_sum]
    ring

/-- Every harmonic extension `sgHarmonicExt u` satisfies `IsHarmonicOnSG`. -/
theorem isHarmonicOnSG_sgHarmonicExt (u : Fin 3 → ℝ) :
    IsHarmonicOnSG (sgHarmonicExt u) := by
  intro n
  induction n generalizing u with
  | zero =>
    rw [sgGraphEnergy_zero, sgGraphEnergy_succ_eq_sum 0, Fin.sum_univ_three]
    simp only [sgGraphEnergy_zero, ContinuousMap.comp_apply, sgHarmonicExt_sgVertexPt]
    have hv : ∀ (k i : Fin 3),
        sgHarmonicExt u (sgBranchMap k (sgVertexPt i)) = subHarmonic k u i := by
      intro k i; dsimp [sgBranchMap]; rw [sgHarmonicExt_sgSubMap_sgVertexPt]; rfl
    simp [hv, subHarmonic]; ring
  | succ n ih =>
    rw [sgGraphEnergy_succ_eq_sum n (sgHarmonicExt u),
      sgGraphEnergy_succ_eq_sum (n + 1) (sgHarmonicExt u)]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [sgHarmonicExt_comp_sgBranchMap]; exact ih (subHarmonic a u)

end SubdivisionAndHarmonic

section EnergyBanachSpace

/-- The Kigami energy space $\mathrm{dom}(\mathcal{E}) = \{g \in C(SG, \mathbb{R}) \mid
\mathcal{E}(g) < \infty\}$ on the Sierpiński gasket. -/
@[ext]
structure EnergySpace where
  /-- The underlying continuous function on the Sierpiński gasket. -/
  val : C(sierpinskiGasket, ℝ)
  /-- Boundedness of the sequence of level-$n$ graph energies $\mathcal{E}_n(g)$. -/
  bddAbove : BddAbove (Set.range fun n : ℕ ↦ sgGraphEnergy n val)

lemma sgGraphEnergy_le_sgEnergy (g : EnergySpace) (n : ℕ) :
    sgGraphEnergy n g.val ≤ sgEnergy g.val :=
  le_csSup g.bddAbove ⟨n, rfl⟩

theorem tendsto_sgGraphEnergy (g : EnergySpace) :
    Tendsto (fun n : ℕ ↦ sgGraphEnergy n g.val) atTop (𝓝 (sgEnergy g.val)) :=
  tendsto_atTop_isLUB (monotone_sgGraphEnergy g.val) (isLUB_csSup ⟨_, ⟨0, rfl⟩⟩ g.bddAbove)

lemma bddAbove_sgGraphEnergy_add (g₁ g₂ : EnergySpace) :
    BddAbove (Set.range fun n : ℕ ↦ sgGraphEnergy n (g₁.val + g₂.val)) := by
  refine ⟨2 * sgEnergy g₁.val + 2 * sgEnergy g₂.val, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (sgGraphEnergy_add_le n g₁.val g₂.val).trans
    (add_le_add (mul_le_mul_of_nonneg_left (sgGraphEnergy_le_sgEnergy g₁ n) (by norm_num))
      (mul_le_mul_of_nonneg_left (sgGraphEnergy_le_sgEnergy g₂ n) (by norm_num)))

lemma bddAbove_sgGraphEnergy_smul (c : ℝ) (g : EnergySpace) :
    BddAbove (Set.range fun n : ℕ ↦ sgGraphEnergy n (c • g.val)) := by
  refine ⟨c ^ 2 * sgEnergy g.val, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [sgGraphEnergy_smul]
  exact mul_le_mul_of_nonneg_left (sgGraphEnergy_le_sgEnergy g n) (sq_nonneg c)

instance instZeroEnergySpace : Zero EnergySpace where
  zero := ⟨0, ⟨0, by rintro _ ⟨n, rfl⟩; simp⟩⟩

instance instNontrivialEnergySpace : Nontrivial EnergySpace where
  exists_pair_ne := ⟨0, ⟨ContinuousMap.const sierpinskiGasket 1, ⟨0, by
    rintro _ ⟨n, rfl⟩; dsimp only; rw [sgGraphEnergy_const]⟩⟩, fun h ↦ by
    have h0 := congr_arg (fun g : EnergySpace ↦ g.val (sgVertexPt 0)) h
    change (0 : C(sierpinskiGasket, ℝ)) (sgVertexPt 0) = (1 : ℝ) at h0
    simp at h0⟩

instance instAddEnergySpace : Add EnergySpace where
  add g₁ g₂ := ⟨g₁.val + g₂.val, bddAbove_sgGraphEnergy_add g₁ g₂⟩

instance instNegEnergySpace : Neg EnergySpace where
  neg g := ⟨-g.val, by simpa only [sgGraphEnergy_neg] using g.bddAbove⟩

instance instSubEnergySpace : Sub EnergySpace where
  sub g₁ g₂ := ⟨g₁.val - g₂.val, by
    rw [sub_eq_add_neg]; exact bddAbove_sgGraphEnergy_add g₁ (-g₂)⟩

instance instSMulNatEnergySpace : SMul ℕ EnergySpace where
  smul n g := ⟨n • g.val, by
    simpa only [Nat.cast_smul_eq_nsmul ℝ n g.val] using bddAbove_sgGraphEnergy_smul (n : ℝ) g⟩

instance instSMulIntEnergySpace : SMul ℤ EnergySpace where
  smul z g := ⟨z • g.val, by
    simpa only [Int.cast_smul_eq_zsmul ℝ z g.val] using bddAbove_sgGraphEnergy_smul (z : ℝ) g⟩

instance instSMulRealEnergySpace : SMul ℝ EnergySpace where
  smul c g := ⟨c • g.val, bddAbove_sgGraphEnergy_smul c g⟩

@[simp] lemma zero_val : (0 : EnergySpace).val = 0 := rfl
@[simp] lemma add_val (g₁ g₂ : EnergySpace) : (g₁ + g₂).val = g₁.val + g₂.val := rfl
@[simp] lemma neg_val (g : EnergySpace) : (-g).val = -g.val := rfl
@[simp] lemma sub_val (g₁ g₂ : EnergySpace) : (g₁ - g₂).val = g₁.val - g₂.val := rfl
@[simp] lemma smul_val (c : ℝ) (g : EnergySpace) : (c • g).val = c • g.val := rfl

instance instAddCommGroupEnergySpace : AddCommGroup EnergySpace where
  add_assoc a b c := EnergySpace.ext (add_assoc a.val b.val c.val)
  zero_add a := EnergySpace.ext (zero_add a.val)
  add_zero a := EnergySpace.ext (add_zero a.val)
  nsmul n a := n • a
  nsmul_zero a := EnergySpace.ext (zero_nsmul a.val)
  nsmul_succ n a := EnergySpace.ext (succ_nsmul a.val n)
  zsmul z a := z • a
  zsmul_zero' a := EnergySpace.ext (zero_zsmul a.val)
  zsmul_succ' n a := EnergySpace.ext (by
    change (Int.ofNat n.succ) • a.val = (Int.ofNat n) • a.val + a.val
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n a := EnergySpace.ext (by
    change -(((n + 1 : ℕ) : ℤ) • a.val) = -((n.succ : ℕ) • a.val)
    rw [natCast_zsmul])
  neg_add_cancel a := EnergySpace.ext (neg_add_cancel a.val)
  add_comm a b := EnergySpace.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := EnergySpace.ext (sub_eq_add_neg a.val b.val)

theorem sqrt_sgEnergy_add_le (g₁ g₂ : EnergySpace) :
    Real.sqrt (sgEnergy (g₁.val + g₂.val)) ≤
      Real.sqrt (sgEnergy g₁.val) + Real.sqrt (sgEnergy g₂.val) := by
  have hbound : sgEnergy (g₁.val + g₂.val) ≤
      (Real.sqrt (sgEnergy g₁.val) + Real.sqrt (sgEnergy g₂.val)) ^ 2 := by
    refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨n, rfl⟩
    have hn : Real.sqrt (sgGraphEnergy n (g₁.val + g₂.val)) ≤
        Real.sqrt (sgEnergy g₁.val) + Real.sqrt (sgEnergy g₂.val) :=
      (Papers.arxiv_2508_14436.sqrt_sgGraphEnergy_add_le n g₁.val g₂.val).trans
        (add_le_add (Real.sqrt_le_sqrt (sgGraphEnergy_le_sgEnergy g₁ n))
          (Real.sqrt_le_sqrt (sgGraphEnergy_le_sgEnergy g₂ n)))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2
    rwa [Real.sq_sqrt (sgGraphEnergy_nonneg n _)] at hsq
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hbound⟩

/-- Energy-space group norm $\|g\|_{\mathcal{E}} = \|g\|_\infty + \sqrt{\mathcal{E}(g)}$. -/
noncomputable def energyGroupNorm : AddGroupNorm EnergySpace where
  toFun g := ‖g.val‖ + Real.sqrt (sgEnergy g.val)
  map_zero' := by simp
  add_le' g₁ g₂ := by
    simp only [add_val]; linarith [norm_add_le g₁.val g₂.val, sqrt_sgEnergy_add_le g₁ g₂]
  neg' g := by simp only [neg_val, norm_neg, sgEnergy_neg]
  eq_zero_of_map_eq_zero' g h := EnergySpace.ext (norm_eq_zero.mp (by
    linarith [norm_nonneg g.val, Real.sqrt_nonneg (sgEnergy g.val)]))

noncomputable instance instNormedAddCommGroupEnergySpace : NormedAddCommGroup EnergySpace :=
  energyGroupNorm.toNormedAddCommGroup

lemma norm_energySpace_def (g : EnergySpace) : ‖g‖ = ‖g.val‖ + Real.sqrt (sgEnergy g.val) := rfl
lemma norm_val_le_norm (g : EnergySpace) : ‖g.val‖ ≤ ‖g‖ :=
  le_add_of_nonneg_right (Real.sqrt_nonneg _)
lemma sqrt_sgEnergy_le_norm (g : EnergySpace) : Real.sqrt (sgEnergy g.val) ≤ ‖g‖ :=
  le_add_of_nonneg_left (norm_nonneg _)

instance instModuleRealEnergySpace : Module ℝ EnergySpace where
  one_smul a := EnergySpace.ext (one_smul ℝ a.val)
  mul_smul c₁ c₂ a := EnergySpace.ext (mul_smul c₁ c₂ a.val)
  smul_zero c := EnergySpace.ext (by simp [smul_zero])
  smul_add c a b := EnergySpace.ext (by simp [smul_add])
  add_smul c₁ c₂ a := EnergySpace.ext (by simp [add_smul])
  zero_smul a := EnergySpace.ext (by simp)

instance instNormedSpaceRealEnergySpace : NormedSpace ℝ EnergySpace where
  toModule := instModuleRealEnergySpace
  norm_smul_le c g := by
    simp only [norm_energySpace_def, smul_val, norm_smul, sgEnergy_smul,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
    ring_nf; exact le_rfl

instance instCompleteSpaceEnergySpace : CompleteSpace EnergySpace := by
  have := (ContinuousMap.isometryEquivBoundedOfCompact sierpinskiGasket ℝ).completeSpace
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_val : CauchySeq (fun n ↦ (u n).val) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 : dist (u m).val (u n).val ≤ dist (u m) (u n) := by
      simpa only [dist_eq_norm, sub_val] using norm_val_le_norm (u m - u n)
    exact h1.trans_lt (hN m hm n hn)
  obtain ⟨g_lim, hg_lim⟩ := cauchySeq_tendsto_of_complete hu_val
  obtain ⟨C, hC⟩ := hu.isBounded_range.subset_closedBall 0
  have hcont0 : ∀ m : ℕ, Continuous (fun f : C(sierpinskiGasket, ℝ) ↦ sgGraphEnergy m f) := by
    intro m
    simp_rw [sgGraphEnergy_def, sgCellEnergy_def]
    have hsum_cont : ∀ s : Finset (Fin m → Fin 3),
        Continuous (fun f : C(sierpinskiGasket, ℝ) ↦ ∑ w ∈ s,
          ((f (sgSubMap w (sgVertexPt 0)) - f (sgSubMap w (sgVertexPt 1))) ^ 2 +
          (f (sgSubMap w (sgVertexPt 1)) - f (sgSubMap w (sgVertexPt 2))) ^ 2 +
          (f (sgSubMap w (sgVertexPt 2)) - f (sgSubMap w (sgVertexPt 0))) ^ 2)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((((continuous_eval_const _).sub (continuous_eval_const _)).pow 2 |>.add
          (((continuous_eval_const _).sub (continuous_eval_const _)).pow 2)).add
          (((continuous_eval_const _).sub (continuous_eval_const _)).pow 2)).add ih
    exact continuous_const.mul (hsum_cont Finset.univ)
  have hbdd_lim : BddAbove (Set.range fun m : ℕ ↦ sgGraphEnergy m g_lim) := by
    refine ⟨C ^ 2, ?_⟩; rintro _ ⟨m, rfl⟩
    refine le_of_tendsto' (((hcont0 m).tendsto g_lim).comp hg_lim) fun n ↦ ?_
    have hnorm_n : ‖u n‖ ≤ C := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hC ⟨n, rfl⟩
    have h1 : Real.sqrt (sgGraphEnergy m (u n).val) ≤ C :=
      (Real.sqrt_le_sqrt (sgGraphEnergy_le_sgEnergy (u n) m)).trans
        ((sqrt_sgEnergy_le_norm (u n)).trans hnorm_n)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (sgGraphEnergy_nonneg m _)] at hsq
  refine ⟨⟨g_lim, hbdd_lim⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hg_lim (ε / 3) hε3
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hu (ε / 3) hε3
  refine ⟨max N₁ N₂, fun p hp ↦ ?_⟩
  have hval_lt : ‖(u p).val - g_lim‖ < ε / 3 := by
    simpa only [dist_eq_norm] using hN₁ p ((le_max_left _ _).trans hp)
  have henergy_le : Real.sqrt (sgEnergy ((u p).val - g_lim)) ≤ ε / 3 := by
    have hsq : sgEnergy ((u p).val - g_lim) ≤ (ε / 3) ^ 2 := by
      refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_; rintro _ ⟨m, rfl⟩
      refine le_of_tendsto
        ((((hcont0 m).comp (continuous_const.sub continuous_id)).tendsto g_lim).comp hg_lim) ?_
      filter_upwards [eventually_ge_atTop N₂] with q hq
      have hq_lt : Real.sqrt (sgGraphEnergy m ((u p).val - (u q).val)) ≤ ε / 3 :=
        ((Real.sqrt_le_sqrt (sgGraphEnergy_le_sgEnergy (u p - u q) m)).trans
          (sqrt_sgEnergy_le_norm (u p - u q))).trans
          (by simpa only [dist_eq_norm] using hN₂ p ((le_max_right _ _).trans hp) q hq :
            ‖u p - u q‖ < ε / 3).le
      have hsq' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hq_lt 2
      rwa [Real.sq_sqrt (sgGraphEnergy_nonneg m _)] at hsq'
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  rw [dist_eq_norm, norm_energySpace_def, sub_val]; linarith

private noncomputable def sgPiecewiseHarmonic {M : ℕ} (B : sgVertexSet M → ℝ) :
    C(sierpinskiGasket, ℝ) :=
  sgCellGlue
    (fun w : Fin M → Fin 3 ↦ sgHarmonicExt fun i ↦
      B ⟨sgTupleMap w (sgVertex i), sgTupleMap_sgVertex_mem_sgVertexSet w i⟩)
    (fun w₁ w₂ i₁ i₂ h ↦ by
      simp only [sgHarmonicExt_sgVertexPt]
      exact congr_arg B (Subtype.ext (congr_arg (Subtype.val : sierpinskiGasket → _) h)))

private lemma sgPiecewiseHarmonic_comp_sgSubMap {M : ℕ} (B : sgVertexSet M → ℝ)
    (w : Fin M → Fin 3) :
    (sgPiecewiseHarmonic B).comp (sgSubMap w) = sgHarmonicExt fun i ↦
      B ⟨sgTupleMap w (sgVertex i), sgTupleMap_sgVertex_mem_sgVertexSet w i⟩ := by
  ext u; simp only [sgPiecewiseHarmonic, ContinuousMap.comp_apply, sgCellGlue_sgSubMap]

private noncomputable def sgPiecewiseHarmonicEnergy {M : ℕ} (B : sgVertexSet M → ℝ) :
    EnergySpace := by
  refine ⟨sgPiecewiseHarmonic B, ⟨sgGraphEnergy M (sgPiecewiseHarmonic B), ?_⟩⟩
  rintro _ ⟨n, rfl⟩; dsimp only
  by_cases hle : n ≤ M
  · exact monotone_sgGraphEnergy _ hle
  · push Not at hle
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle.le
    clear hle
    rw [sgGraphEnergy_add_eq_sum M k (sgPiecewiseHarmonic B)]
    have hconst : ∑ w : Fin M → Fin 3,
        sgGraphEnergy k ((sgPiecewiseHarmonic B).comp (sgSubMap w)) =
        ∑ w : Fin M → Fin 3, sgGraphEnergy 0 ((sgPiecewiseHarmonic B).comp (sgSubMap w)) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [sgPiecewiseHarmonic_comp_sgSubMap]
      induction k with
      | zero => rfl
      | succ k ih => rw [← ih, ← isHarmonicOnSG_sgHarmonicExt _ k]
    rw [hconst, ← sgGraphEnergy_add_eq_sum M 0 (sgPiecewiseHarmonic B), add_zero]

private lemma sgPiecewiseHarmonicEnergy_sgVertexSet {M : ℕ} (B : sgVertexSet M → ℝ)
    (v : sgVertexSet M) :
    (sgPiecewiseHarmonicEnergy B).val ⟨v.1, sgVertexSet_subset_sierpinskiGasket M v.2⟩ = B v := by
  have hv : v.1 ∈ ⋃ w : Fin M → Fin 3, sgTupleMap w '' sgBoundarySet :=
    (sgVertexSet_eq_iUnion_sgTupleMap M).subset v.2
  rcases mem_iUnion.mp hv with ⟨w, _, ⟨i, rfl⟩, hv_eq⟩
  have hpt : (⟨v.1, sgVertexSet_subset_sierpinskiGasket M v.2⟩ : sierpinskiGasket) =
      sgSubMap w (sgVertexPt i) := Subtype.ext hv_eq.symm
  change sgPiecewiseHarmonic B ⟨v.1, sgVertexSet_subset_sierpinskiGasket M v.2⟩ = B v
  rw [hpt]
  have hcomp := congr_arg (fun f : C(sierpinskiGasket, ℝ) ↦ f (sgVertexPt i))
    (sgPiecewiseHarmonic_comp_sgSubMap B w)
  simp only [ContinuousMap.comp_apply, sgHarmonicExt_sgVertexPt] at hcomp
  rw [hcomp]; exact congr_arg B (Subtype.ext hv_eq)

private lemma sgTupleMap_zero_injective (M : ℕ) :
    Function.Injective (fun w : Fin M → Fin 3 ↦ sgTupleMap w (sgVertex 0)) := by
  induction M with
  | zero => intro w₁ w₂ _; exact Subsingleton.elim w₁ w₂
  | succ M ih =>
    intro w₁ w₂ hval
    rw [← Fin.cons_self_tail w₁, ← Fin.cons_self_tail w₂] at hval ⊢
    simp only [sgTupleMap_def, list_ofFn_cons, wordMap_cons, Function.comp_apply] at hval
    rcases eq_or_ne (w₁ 0) (w₂ 0) with hw0 | hw0
    · rw [hw0] at hval ⊢; rw [ih (isInjectiveIFS_sgMap (w₂ 0) hval)]
    · exfalso
      have h1 : sgMap (w₁ 0) (sgTupleMap (Fin.tail w₁) (sgVertex 0)) ∈
          (sgMap (w₁ 0) '' sierpinskiGasket) ∩ (sgMap (w₂ 0) '' sierpinskiGasket) :=
        ⟨⟨_, sgTupleMap_mem_sierpinskiGasket _ (sgVertex_mem_sierpinskiGasket 0), rfl⟩,
          ⟨_, sgTupleMap_mem_sierpinskiGasket _ (sgVertex_mem_sierpinskiGasket 0), hval.symm⟩⟩
      have h2 : sgMap (w₁ 0) (sgVertex (w₂ 0)) ∈
          (sgMap (w₁ 0) '' sierpinskiGasket) ∩ (sgMap (w₂ 0) '' sierpinskiGasket) :=
        ⟨⟨sgVertex (w₂ 0), sgVertex_mem_sierpinskiGasket (w₂ 0), rfl⟩,
          ⟨sgVertex (w₁ 0), sgVertex_mem_sierpinskiGasket (w₁ 0), by simp [sgMap_apply, add_comm]⟩⟩
      have h3 : sgMap (w₂ 0) (sgVertex (w₁ 0)) ∈
          (sgMap (w₁ 0) '' sierpinskiGasket) ∩ (sgMap (w₂ 0) '' sierpinskiGasket) :=
        ⟨⟨sgVertex (w₂ 0), sgVertex_mem_sierpinskiGasket (w₂ 0), by simp [sgMap_apply, add_comm]⟩,
          ⟨sgVertex (w₁ 0), sgVertex_mem_sierpinskiGasket (w₁ 0), rfl⟩⟩
      obtain ⟨h0_eq1, _⟩ := (sgTupleMap_eq_sgVertex_iff (Fin.tail w₁) 0 (w₂ 0)).mp
        (isInjectiveIFS_sgMap (w₁ 0) (subsingleton_inter_sgMap_image hw0 h1 h2))
      obtain ⟨h0_eq2, _⟩ := (sgTupleMap_eq_sgVertex_iff (Fin.tail w₂) 0 (w₁ 0)).mp
        (isInjectiveIFS_sgMap (w₂ 0) (subsingleton_inter_sgMap_image hw0 (hval ▸ h1) h3))
      exact hw0 (h0_eq2.symm.trans h0_eq1)

/-- The Kigami energy space `EnergySpace` is infinite-dimensional over $\mathbb{R}$. -/
theorem not_finiteDimensional_energySpace : ¬ FiniteDimensional ℝ EnergySpace := by
  intro hfin
  let M : ℕ := Module.finrank ℝ EnergySpace + 1
  let : Fintype (sgVertexSet M) := (finite_sgVertexSet M).fintype
  let ev : EnergySpace →ₗ[ℝ] (sgVertexSet M → ℝ) :=
    { toFun := fun g v ↦ g.val ⟨v.1, sgVertexSet_subset_sierpinskiGasket M v.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective ev := fun B ↦
    ⟨sgPiecewiseHarmonicEnergy B, funext fun v ↦ sgPiecewiseHarmonicEnergy_sgVertexSet B v⟩
  have hfin_le : Module.finrank ℝ (sgVertexSet M → ℝ) ≤ Module.finrank ℝ EnergySpace := by
    rw [← finrank_top ℝ (sgVertexSet M → ℝ), ← LinearMap.range_eq_top.mpr hsurj]
    exact LinearMap.finrank_range_le ev
  have hinj : Function.Injective (fun w : Fin M → Fin 3 ↦
      (⟨sgTupleMap w (sgVertex 0), sgTupleMap_sgVertex_mem_sgVertexSet w 0⟩ : sgVertexSet M)) :=
    fun _ _ heq ↦ sgTupleMap_zero_injective M (congr_arg Subtype.val heq)
  have hcard : 3 ^ M ≤ Module.finrank ℝ (sgVertexSet M → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card]
    simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  have hpow : M < 3 ^ M :=
    (Nat.lt_two_pow_self (n := M)).trans_le (Nat.pow_le_pow_left (by norm_num) M)
  omega

end EnergyBanachSpace

end Papers.arxiv_2508_14436
