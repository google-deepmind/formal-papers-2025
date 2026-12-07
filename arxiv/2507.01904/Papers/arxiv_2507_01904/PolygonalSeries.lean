module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. B. Alkalaev, Semyon Mandrygin,
   "Multipoint conformal integrals in $D$ dimensions. Part II: Polygons and basis functions",
   arXiv:2507.01904 (v1), https://arxiv.org/abs/2507.01904. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01904.CrossRatios
public import PaperLib.Analysis.SpecialFunctions.AppellF4

import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Polygonal Functions, Basis Functions, Reduction, and Reconstruction Sums

Formalizes Sections 3.4 and 2.1 ("Polygonal functions" and "Reconstruction") of Alkalaev and
Mandrygin (`arXiv:2507.01904v2`) under standard Lean axioms: transianic exponents, series
coefficients (`polygonalCoeff`) and exact sign invariant (`polygonalCoeff_sign_eq`), polygonal
and basis functions (`polygonalFunction`, `basisFunction`), the $n = 3$ star-triangle identity,
conformal covariance (`\eqref{in_transform}`), cyclic equivariance (`\eqref{2.9}`), dimension
reduction at $a_n = 0$ (`\eqref{reduction}`), and non-repeating orbit reconstruction sums
(`\eqref{rep1}`, `\eqref{conj_fin}`).

## Source correspondence

* `Arxiv_1.tex` (`arXiv:2507.01904v2`), Sections 2.1 and 3.4:
  `\eqref{in_transform}`, `\eqref{rep1}`, `\eqref{2.9}`, `\eqref{rep2}`, `\eqref{conj_fin}`,
  `\eqref{bare_n_1}`, `\eqref{bare_n_2}`, `\eqref{bare_n_3}`, `\eqref{reduction}`.
-/

public section

namespace Papers.arxiv_2507_01904

open Finset Polynomial SpecialFunctions

/-! ### 1. Transianic Vertex and Triangle-Edge Exponents -/
section Exponents

/-- Vertex exponent $M_l = \sum_p b_l^{(p)} m_p$ for diagrams containing `l`. -/
def polygonalVertexExp {n : ℕ} (t : OrderedTriple n) (l : Fin n)
    (m : Fin (algCrossRatios n t).length → ℕ) : ℕ :=
  ∑ p : Fin (algCrossRatios n t).length, if l ∈ (algCrossRatios n t)[p].vertices then m p else 0
theorem polygonalVertexExp_def {n : ℕ} (t : OrderedTriple n) (l : Fin n) :
    polygonalVertexExp t l = fun m ↦ ∑ p : Fin (algCrossRatios n t).length,
      if l ∈ (algCrossRatios n t)[p].vertices then m p else 0 := by with_unfolding_all rfl
@[simp] theorem polygonalVertexExp_apply {n : ℕ} (t : OrderedTriple n) (l : Fin n)
    (m : Fin (algCrossRatios n t).length → ℕ) : polygonalVertexExp t l m = ∑ p,
      if l ∈ (algCrossRatios n t)[p].vertices then m p else 0 := by with_unfolding_all rfl

/-- Integer cast of `polygonalVertexExp` via `transianicVertexMatrix` (`\eqref{bare_n_3}`). -/
theorem polygonalVertexExp_cast_int {n : ℕ} (t : OrderedTriple n) (l : Fin n)
    (m : Fin (algCrossRatios n t).length → ℕ) : (polygonalVertexExp t l m : ℤ) =
      ∑ p : Fin (algCrossRatios n t).length, transianicVertexMatrix n t l p * (m p : ℤ) := by
  rw [polygonalVertexExp_apply, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [transianicVertexMatrix_apply, transianicVertexIndex_apply]; split_ifs <;> simp

/-- Triangle-edge exponent $M_{qr} = \sum_p b_{qr}^{(p)} m_p$ for `e : Fin 3`. -/
def polygonalEdgeExp {n : ℕ} (t : OrderedTriple n) (e : Fin 3)
    (m : Fin (algCrossRatios n t).length → ℕ) : ℤ :=
  ∑ p : Fin (algCrossRatios n t).length, transianicTriangleMatrix n t e p * (m p : ℤ)
theorem polygonalEdgeExp_def {n : ℕ} (t : OrderedTriple n) (e : Fin 3) :
    polygonalEdgeExp t e = fun m ↦ ∑ p : Fin (algCrossRatios n t).length,
      transianicTriangleMatrix n t e p * (m p : ℤ) := by with_unfolding_all rfl
@[simp] theorem polygonalEdgeExp_apply {n : ℕ} (t : OrderedTriple n) (e : Fin 3)
    (m : Fin (algCrossRatios n t).length → ℕ) : polygonalEdgeExp t e m =
      ∑ p, transianicTriangleMatrix n t e p * (m p : ℤ) := by with_unfolding_all rfl

/-- Edge exponent $M_{ij}$ along `(t.i, t.j)`. -/
theorem polygonalEdgeExp_zero {n : ℕ} (t : OrderedTriple n)
    (m : Fin (algCrossRatios n t).length → ℕ) : polygonalEdgeExp t 0 m =
      ∑ p, transianicEdgeIndex (algCrossRatios n t)[p] s(t.i, t.j) * (m p : ℤ) := by
  simp [polygonalEdgeExp_apply, transianicTriangleMatrix_apply, transianicTriangleEdge_zero]

/-- Edge exponent $M_{jk}$ along `(t.j, t.k)`. -/
theorem polygonalEdgeExp_one {n : ℕ} (t : OrderedTriple n)
    (m : Fin (algCrossRatios n t).length → ℕ) : polygonalEdgeExp t 1 m =
      ∑ p, transianicEdgeIndex (algCrossRatios n t)[p] s(t.j, t.k) * (m p : ℤ) := by
  simp [polygonalEdgeExp_apply, transianicTriangleMatrix_apply, transianicTriangleEdge_one]

/-- Edge exponent $M_{ki}$ along `(t.k, t.i)`. -/
theorem polygonalEdgeExp_two {n : ℕ} (t : OrderedTriple n)
    (m : Fin (algCrossRatios n t).length → ℕ) : polygonalEdgeExp t 2 m =
      ∑ p, transianicEdgeIndex (algCrossRatios n t)[p] s(t.k, t.i) * (m p : ℤ) := by
  simp [polygonalEdgeExp_apply, transianicTriangleMatrix_apply, transianicTriangleEdge_two]

end Exponents

/-! ### 2. Series Coefficients, Sign Invariant, Polygonal and Basis Functions -/
section PolygonalAndBasis

/-- Series coefficient $\mathrm{A}^{\langle ijk \rangle}(\mathbf{a} \mid \mathbf{m})$
(eq. `\eqref{bare_n_2}`). -/
noncomputable def polygonalCoeff (D : ℝ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (m : Fin (algCrossRatios n t).length → ℕ) : ℝ :=
  (∏ l ∈ Finset.univ \ t.toFinset, (-1 : ℝ) ^ polygonalVertexExp t l m *
      (ascPochhammer ℝ (polygonalVertexExp t l m)).eval (a l)) /
    (intPochhammer (1 + cycIntervalDualSum D a t.i t.j) (polygonalEdgeExp t 0 m) *
      intPochhammer (1 + cycIntervalDualSum D a t.j t.k) (polygonalEdgeExp t 1 m) *
      intPochhammer (1 + cycIntervalDualSum D a t.k t.i) (polygonalEdgeExp t 2 m))
theorem polygonalCoeff_def (D : ℝ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ) :
    polygonalCoeff D t a = fun m ↦ (∏ l ∈ Finset.univ \ t.toFinset,
        (-1 : ℝ) ^ polygonalVertexExp t l m *
          (ascPochhammer ℝ (polygonalVertexExp t l m)).eval (a l)) /
      (intPochhammer (1 + cycIntervalDualSum D a t.i t.j) (polygonalEdgeExp t 0 m) *
        intPochhammer (1 + cycIntervalDualSum D a t.j t.k) (polygonalEdgeExp t 1 m) *
        intPochhammer (1 + cycIntervalDualSum D a t.k t.i) (polygonalEdgeExp t 2 m)) := by
  with_unfolding_all rfl
@[simp] theorem polygonalCoeff_apply (D : ℝ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (m : Fin (algCrossRatios n t).length → ℕ) : polygonalCoeff D t a m =
      (∏ l ∈ Finset.univ \ t.toFinset, (-1 : ℝ) ^ polygonalVertexExp t l m *
          (ascPochhammer ℝ (polygonalVertexExp t l m)).eval (a l)) /
        (intPochhammer (1 + cycIntervalDualSum D a t.i t.j) (polygonalEdgeExp t 0 m) *
          intPochhammer (1 + cycIntervalDualSum D a t.j t.k) (polygonalEdgeExp t 1 m) *
          intPochhammer (1 + cycIntervalDualSum D a t.k t.i) (polygonalEdgeExp t 2 m)) := by
  with_unfolding_all rfl

/-- Normalization `polygonalCoeff D t a 0 = 1`. -/
theorem polygonalCoeff_zero (D : ℝ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ) :
    polygonalCoeff D t a 0 = 1 := by simp [polygonalCoeff_apply]

private theorem chamberTriple_spec' {n : ℕ} (t : OrderedTriple n) (s : Fin 3) :
    let u := (chamberTriple t s).1; let v := (chamberTriple t s).2.1
    let w := (chamberTriple t s).2.2
    u ∈ t.toFinset ∧ v ∈ t.toFinset ∧ w ∈ t.toFinset ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  fin_cases s <;>
    simp [t.hij.ne, t.hik.ne, t.hjk.ne, t.hij.ne.symm, t.hik.ne.symm, t.hjk.ne.symm]

private theorem algCrossRatios_sdiff_inter {n : ℕ} {t : OrderedTriple n}
    {d : CrossRatioDiagram n} (hd : d ∈ algCrossRatios n t) :
    ((d.vertices \ t.toFinset).card = 1 ∧ (d.vertices ∩ t.toFinset).card = 3 ∧
      d.isQuad = true) ∨ ((d.vertices \ t.toFinset).card = 2 ∧
        ((d.vertices ∩ t.toFinset).card ≤ 2 ∨ d.isQuad = false)) := by
  rw [algCrossRatios_def, List.mem_flatMap] at hd; rcases hd with ⟨m, _, hm_mem⟩
  rw [algCrossRatiosFor_def] at hm_mem; split_ifs at hm_mem with hm
  · simp at hm_mem
  · let uvw := chamberTriple t (chamberOf t m)
    obtain ⟨hu_in, hv_in, hw_in, huv, huw, hvw⟩ := chamberTriple_spec' t (chamberOf t m)
    have hs1 {a b c : Fin n} (ha : a ∈ t.toFinset) (hb : b ∈ t.toFinset) (hc : c ∈ t.toFinset) :
        ({a, b, c, m} : Finset (Fin n)) \ t.toFinset = {m} ∧
          ({a, b, c, m} : Finset (Fin n)) ∩ t.toFinset = {a, b, c} := by
      refine ⟨?_, ?_⟩ <;> ext x <;>
        simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      · exact ⟨by rintro ⟨rfl | rfl | rfl | rfl, hx⟩ <;> tauto, fun h ↦ ⟨by tauto, h ▸ hm⟩⟩
      · exact ⟨by rintro ⟨rfl | rfl | rfl | rfl, _⟩ <;> tauto,
          by rintro (rfl | rfl | rfl) <;> simp [ha, hb, hc]⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and] at hm_mem
    rcases hm_mem with (rfl | rfl) | ⟨p, ⟨hpn, hpm⟩, rfl⟩
    · obtain ⟨h1, h2⟩ := hs1 hu_in hv_in hw_in
      exact Or.inl ⟨by simp [h1], by simp [h2, huv, huw, hvw], CrossRatioDiagram.isQuad_quad ..⟩
    · obtain ⟨h1, h2⟩ := hs1 hw_in hv_in hu_in
      exact Or.inl ⟨by simp [h1], by simp [h2, hvw.symm, huw.symm, huv.symm],
        CrossRatioDiagram.isQuad_quad ..⟩
    · have hs2 {s : Finset (Fin n)} (hs : ∀ x ∈ s, x ∈ ({p, m} : Finset (Fin n)) ∨ x ∈ t.toFinset)
          (hp_in : p ∈ s) (hm_in : m ∈ s) : s \ t.toFinset = {p, m} := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
        exact ⟨fun ⟨hxs, hxt⟩ ↦ by rcases hs x hxs with h | h; exacts [h, absurd h hxt],
          by rintro (rfl | rfl) <;> simp [*]⟩
      split_ifs
      · have hset := hs2 (s := {uvw.1, uvw.2.1, uvw.2.2, p, m}) (fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> tauto) (by simp) (by simp)
        exact Or.inr ⟨by rw [CrossRatioDiagram.vertices_cubic, hset, Finset.card_pair hpm.ne],
          Or.inr (CrossRatioDiagram.isQuad_cubic ..)⟩
      · have hvp := vertexOfChamber_mem_toFinset t (chamberOf t p)
        let q := vertexOfChamber t (chamberOf t p)
        have hset := hs2 (s := {q, uvw.2.1, p, m}) (fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl | rfl <;> tauto) (by simp) (by simp)
        have hsub : CrossRatioDiagram.vertices (.quad q uvw.2.1 p m) ∩ t.toFinset ⊆
            {q, uvw.2.1} := fun x hx ↦ by
          simp only [CrossRatioDiagram.vertices_quad, Finset.mem_inter, Finset.mem_insert,
            Finset.mem_singleton] at hx ⊢
          rcases hx with ⟨rfl | rfl | rfl | rfl, _⟩ <;> tauto
        exact Or.inr ⟨by rw [CrossRatioDiagram.vertices_quad, hset, Finset.card_pair hpm.ne],
          Or.inl ((Finset.card_le_card hsub).trans Finset.card_le_two)⟩

/-- Every diagram in `algCrossRatios n t` has `1` or `2` external vertices outside
`t.toFinset`. -/
theorem card_vertices_sdiff_toFinset_of_mem_algCrossRatios {n : ℕ} {t : OrderedTriple n}
    {d : CrossRatioDiagram n} (hd : d ∈ algCrossRatios n t) :
    (d.vertices \ t.toFinset).card = 1 ∨ (d.vertices \ t.toFinset).card = 2 := by
  rcases algCrossRatios_sdiff_inter hd with h | h <;> [exact Or.inl h.1; exact Or.inr h.1]

/-- Characterization of single-external-vertex diagrams (`${}^1\mathbf{U}$`). -/
theorem card_vertices_sdiff_toFinset_eq_one_iff {n : ℕ} {t : OrderedTriple n}
    {d : CrossRatioDiagram n} (hd : d ∈ algCrossRatios n t) :
    (d.vertices \ t.toFinset).card = 1 ↔ (d.vertices ∩ t.toFinset).card = 3 ∧ d.isQuad = true := by
  rcases algCrossRatios_sdiff_inter hd with ⟨h1, h3, hq⟩ | ⟨h2, hlt | hnq⟩
  · simp [h1, h3, hq]
  · exact ⟨fun h ↦ by omega, fun ⟨h3, _⟩ ↦ by omega⟩
  · simp [h2, hnq]

/-- Exact sign invariant for `polygonalCoeff`: two-external-vertex diagrams drop out of
$(-1)^{M_l}$. -/
theorem polygonalCoeff_sign_eq {n : ℕ} (t : OrderedTriple n)
    (m : Fin (algCrossRatios n t).length → ℕ) :
    (∏ l ∈ Finset.univ \ t.toFinset, (-1 : ℝ) ^ polygonalVertexExp t l m) =
      (-1 : ℝ) ^ ∑ p : Fin (algCrossRatios n t).length,
        if ((algCrossRatios n t)[p].vertices \ t.toFinset).card = 1 then m p else 0 := by
  have hexp : ∑ l ∈ Finset.univ \ t.toFinset, polygonalVertexExp t l m =
      ∑ p : Fin (algCrossRatios n t).length,
        ((algCrossRatios n t)[p].vertices \ t.toFinset).card * m p := by
    simp_rw [polygonalVertexExp_apply]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; congr 2; ext l; simp [and_comm]
  rw [Finset.prod_pow_eq_pow_sum, hexp, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hp : (algCrossRatios n t)[p] ∈ algCrossRatios n t := by
    simpa only [Fin.getElem_fin] using List.getElem_mem p.isLt
  rcases card_vertices_sdiff_toFinset_of_mem_algCrossRatios hp with h1 | h2
  · simp only [Fin.getElem_fin] at h1; simp [h1]
  · simp only [Fin.getElem_fin] at h2; simp [h2, pow_mul]

/-- Multi-index summand of the polygonal hypergeometric series (eq. `\eqref{bare_n_1}`). -/
noncomputable def polygonalTerm (D : ℝ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (y : Fin (algCrossRatios n t).length → ℝ) (m : Fin (algCrossRatios n t).length → ℕ) : ℝ :=
  polygonalCoeff D t a m * ∏ p, y p ^ m p / (m p).factorial
theorem polygonalTerm_def (D : ℝ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (y : Fin (algCrossRatios n t).length → ℝ) : polygonalTerm D t a y = fun m ↦
      polygonalCoeff D t a m * ∏ p, y p ^ m p / (m p).factorial := by with_unfolding_all rfl
@[simp] theorem polygonalTerm_apply (D : ℝ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (y : Fin (algCrossRatios n t).length → ℝ) (m : Fin (algCrossRatios n t).length → ℕ) :
    polygonalTerm D t a y m = polygonalCoeff D t a m * ∏ p, y p ^ m p / (m p).factorial := by
  with_unfolding_all rfl

/-- Constant-term normalization `polygonalTerm D t a y 0 = 1`. -/
theorem polygonalTerm_zero (D : ℝ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (y : Fin (algCrossRatios n t).length → ℝ) : polygonalTerm D t a y 0 = 1 := by
  simp [polygonalTerm_apply]

/-- Polygonal hypergeometric function $\mathrm{H}_n^{\langle ijk \rangle}(\mathbf{a} \mid
\mathbf{y})$ (`\eqref{bare_n_1}`). -/
noncomputable def polygonalFunction (D : ℝ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (y : Fin (algCrossRatios n t).length → ℝ) : ℝ :=
  ∑' m : Fin (algCrossRatios n t).length → ℕ, polygonalTerm D t a y m
theorem polygonalFunction_def (D : ℝ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ) :
    polygonalFunction D t a = fun y ↦ ∑' m, polygonalTerm D t a y m := by with_unfolding_all rfl
@[simp] theorem polygonalFunction_apply (D : ℝ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (y : Fin (algCrossRatios n t).length → ℝ) :
    polygonalFunction D t a y = ∑' m, polygonalTerm D t a y m := by with_unfolding_all rfl

/-- Origin normalization `polygonalFunction D t a 0 = 1`. -/
theorem polygonalFunction_zero (D : ℝ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ) :
    polygonalFunction D t a 0 = 1 := by
  rw [polygonalFunction_apply, tsum_eq_single 0 (fun m hm ↦ ?_), polygonalTerm_zero]
  have hex : ∃ p, m p ≠ 0 := by by_contra h; push Not at h; exact hm (funext h)
  rcases hex with ⟨p, hp⟩
  rw [polygonalTerm_apply, Finset.prod_eq_zero (Finset.mem_univ p) (by simp [zero_pow hp]),
    mul_zero]

/-- Ordered cross-ratio vector $\bm{\Upsilon}_n^{\langle ijk \rangle}(\mathbf{x})$. -/
noncomputable def polygonalCrossRatioVec {D n : ℕ} (t : OrderedTriple n)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) : Fin (algCrossRatios n t).length → ℝ :=
  fun p ↦ (algCrossRatios n t)[p].eval x
theorem polygonalCrossRatioVec_def {D n : ℕ} (t : OrderedTriple n) :
    polygonalCrossRatioVec (D := D) t = fun x p ↦ (algCrossRatios n t)[p].eval x := by
  with_unfolding_all rfl
@[simp] theorem polygonalCrossRatioVec_apply {D n : ℕ} (t : OrderedTriple n)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (p : Fin (algCrossRatios n t).length) :
    polygonalCrossRatioVec t x p = (algCrossRatios n t)[p].eval x := by with_unfolding_all rfl

/-- Evaluated polygonal function $\mathrm{H}_n^{\langle ijk \rangle}(\mathbf{a} \mid
\bm{\Upsilon}_n^{\langle ijk \rangle}(\mathbf{x}))$. -/
noncomputable def polygonalFunctionEval (D : ℕ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) : ℝ :=
  polygonalFunction (D : ℝ) t a (polygonalCrossRatioVec t x)
theorem polygonalFunctionEval_def (D : ℕ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ) :
    polygonalFunctionEval D t a = fun x ↦
      polygonalFunction (D : ℝ) t a (polygonalCrossRatioVec t x) := by with_unfolding_all rfl
@[simp] theorem polygonalFunctionEval_apply (D : ℕ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) : polygonalFunctionEval D t a x =
      polygonalFunction (D : ℝ) t a (polygonalCrossRatioVec t x) := by with_unfolding_all rfl

/-- Basis function $\Phi_n^{\langle ijk \rangle}(\mathbf{a} \mid \mathbf{x})$ (`\eqref{rep2}`).
-/
noncomputable def basisFunction (D : ℕ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) : ℝ :=
  triangleFactor (D : ℝ) a t * legFactor t a x * polygonalFunctionEval D t a x
theorem basisFunction_def (D : ℕ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ) :
    basisFunction D t a = fun x ↦
      triangleFactor (D : ℝ) a t * legFactor t a x * polygonalFunctionEval D t a x := by
  with_unfolding_all rfl
@[simp] theorem basisFunction_apply (D : ℕ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) : basisFunction D t a x =
      triangleFactor (D : ℝ) a t * legFactor t a x * polygonalFunctionEval D t a x := by
  with_unfolding_all rfl

end PolygonalAndBasis

/-! ### 3. Three-Point Specialization ($n = 3$) -/
section ThreePoint

/-- At $n = 3$ there are no cross-ratios, so `polygonalFunction D t a y = 1`. -/
theorem polygonalFunction_three_eq_one (D : ℝ) (t : OrderedTriple 3) (a : Fin 3 → ℝ)
    (y : Fin (algCrossRatios 3 t).length → ℝ) : polygonalFunction D t a y = 1 := by
  have hlen : (algCrossRatios 3 t).length = 0 := by simpa using length_algCrossRatios 3 t
  rw [polygonalFunction_apply, tsum_eq_single (0 : Fin (algCrossRatios 3 t).length → ℕ)]
  · exact polygonalTerm_zero D t a y
  · intro m hm; exfalso; apply hm; ext p
    have hlt : p.1 < 0 := hlen ▸ p.isLt; exact absurd hlt (Nat.not_lt_zero _)

/-- At $n = 3$, `polygonalFunctionEval D t a x = 1`. -/
theorem polygonalFunctionEval_three_eq_one (D : ℕ) (t : OrderedTriple 3) (a : Fin 3 → ℝ)
    (x : Fin 3 → EuclideanSpace ℝ (Fin D)) : polygonalFunctionEval D t a x = 1 :=
  polygonalFunction_three_eq_one (D : ℝ) t a (polygonalCrossRatioVec t x)

/-- At $n = 3$, `basisFunction` reduces to `triangleFactor * legFactor`. -/
theorem basisFunction_three_eq_triangleFactor_mul_legFactor (D : ℕ) (t : OrderedTriple 3)
    (a : Fin 3 → ℝ) (x : Fin 3 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D t a x = triangleFactor (D : ℝ) a t * legFactor t a x := by
  rw [basisFunction_apply, polygonalFunctionEval_three_eq_one, mul_one]

/-- At $n = 3$, `basisFunction` equals `conformalIntegral D 3 a x`. -/
theorem basisFunction_three_eq_conformalIntegral {D : ℕ} (hD : 0 < D) (t : OrderedTriple 3)
    {a : Fin 3 → ℝ} {x : Fin 3 → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    (ha_pos : ∀ i, 0 < a i) (ha_lt : ∀ i, a i < (D : ℝ) / 2)
    (ha : IsConformalWeights (D := D) a) : basisFunction D t a x = conformalIntegral D 3 a x := by
  have hsub : Subsingleton (OrderedTriple 3) :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [OrderedTriple.card_eq_choose]; norm_num)
  rw [basisFunction_three_eq_triangleFactor_mul_legFactor,
    Subsingleton.elim t ⟨0, 1, 2, by decide, by decide⟩]
  exact triangleFactor_mul_legFactor_three_eq_conformalIntegral hD hx ha_pos ha_lt ha

end ThreePoint

/-! ### 4. Conformal Covariance -/
section ConformalCovariance

/-- General conformal invariance of `CrossRatioDiagram.eval` on valid diagrams. -/
theorem CrossRatioDiagram.eval_conformal {D n : ℕ} {d : CrossRatioDiagram n} (hd : d.IsValid)
    {x x' : Fin n → EuclideanSpace ℝ (Fin D)} {Ω : Fin n → ℝ} (hΩ : ∀ i, 0 < Ω i)
    (hcov : ∀ i j, i ≠ j → sqDist x' i j = Ω i * Ω j * sqDist x i j) : d.eval x' = d.eval x := by
  cases d with
  | quad => obtain ⟨h12, h13, h14, _, h24, h34⟩ := (isValid_quad_iff _ _ _ _).mp hd
            simpa only [eval_quad] using quadCrossRatio_conformal hΩ hcov h13 h24 h12 h34
  | cubic => obtain ⟨h12, h13, _, _, h23, h24, h25, _, _, h45⟩ :=
               (isValid_cubic_iff _ _ _ _ _).mp hd
             simpa only [eval_cubic] using
               cubicCrossRatio_conformal hΩ hcov h13 h24 h25 h12 h23 h45

/-- Translation invariance of `CrossRatioDiagram.eval`. -/
theorem CrossRatioDiagram.eval_add {D n : ℕ} (d : CrossRatioDiagram n)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (v : EuclideanSpace ℝ (Fin D)) :
    d.eval (fun i ↦ x i + v) = d.eval x := by
  cases d with
  | quad => simpa only [eval_quad] using quadCrossRatio_add x v _ _ _ _
  | cubic => simpa only [eval_cubic] using cubicCrossRatio_add x v _ _ _ _ _

/-- Orthogonal invariance of `CrossRatioDiagram.eval`. -/
theorem CrossRatioDiagram.eval_linearIsometry {D n : ℕ} (d : CrossRatioDiagram n)
    (x : Fin n → EuclideanSpace ℝ (Fin D))
    (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)) :
    d.eval (fun i ↦ U (x i)) = d.eval x := by
  cases d with
  | quad => simpa only [eval_quad] using quadCrossRatio_linearIsometry x U _ _ _ _
  | cubic => simpa only [eval_cubic] using cubicCrossRatio_linearIsometry x U _ _ _ _ _

/-- Positive dilation invariance of `CrossRatioDiagram.eval`. -/
theorem CrossRatioDiagram.eval_smul {D n : ℕ} (d : CrossRatioDiagram n)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) {c : ℝ} (hc : 0 < c) :
    d.eval (fun i ↦ c • x i) = d.eval x := by
  cases d with
  | quad => simpa only [eval_quad] using quadCrossRatio_smul x hc _ _ _ _
  | cubic => simpa only [eval_cubic] using cubicCrossRatio_smul x hc _ _ _ _ _

/-- Unit-sphere Euclidean inversion invariance of `CrossRatioDiagram.eval`. -/
theorem CrossRatioDiagram.eval_inversion {D n : ℕ} (d : CrossRatioDiagram n)
    {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : ∀ i, x i ≠ 0) :
    d.eval (fun i ↦ EuclideanSpace.inversion (x i)) = d.eval x := by
  cases d with
  | quad => simpa only [eval_quad] using quadCrossRatio_inversion hx _ _ _ _
  | cubic => simpa only [eval_cubic] using cubicCrossRatio_inversion hx _ _ _ _ _

/-- General conformal invariance of `polygonalCrossRatioVec`. -/
theorem polygonalCrossRatioVec_conformal {D n : ℕ} (t : OrderedTriple n)
    {x x' : Fin n → EuclideanSpace ℝ (Fin D)} {Ω : Fin n → ℝ} (hΩ : ∀ i, 0 < Ω i)
    (hcov : ∀ i j, i ≠ j → sqDist x' i j = Ω i * Ω j * sqDist x i j) :
    polygonalCrossRatioVec t x' = polygonalCrossRatioVec t x :=
  funext fun p ↦ CrossRatioDiagram.eval_conformal (isValid_of_mem_algCrossRatios
    (by simpa only [Fin.getElem_fin] using List.getElem_mem p.isLt)) hΩ hcov
theorem polygonalCrossRatioVec_add {D n : ℕ} (t : OrderedTriple n)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (v : EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec t (fun i ↦ x i + v) = polygonalCrossRatioVec t x :=
  funext fun p ↦ (algCrossRatios n t)[p].eval_add x v
theorem polygonalCrossRatioVec_linearIsometry {D n : ℕ} (t : OrderedTriple n)
    (x : Fin n → EuclideanSpace ℝ (Fin D))
    (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec t (fun i ↦ U (x i)) = polygonalCrossRatioVec t x :=
  funext fun p ↦ (algCrossRatios n t)[p].eval_linearIsometry x U
theorem polygonalCrossRatioVec_smul {D n : ℕ} (t : OrderedTriple n)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) {c : ℝ} (hc : 0 < c) :
    polygonalCrossRatioVec t (fun i ↦ c • x i) = polygonalCrossRatioVec t x :=
  funext fun p ↦ (algCrossRatios n t)[p].eval_smul x hc
theorem polygonalCrossRatioVec_inversion {D n : ℕ} (t : OrderedTriple n)
    {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : ∀ i, x i ≠ 0) :
    polygonalCrossRatioVec t (fun i ↦ EuclideanSpace.inversion (x i)) =
      polygonalCrossRatioVec t x :=
  funext fun p ↦ (algCrossRatios n t)[p].eval_inversion hx

/-- General conformal invariance of `polygonalFunctionEval`. -/
theorem polygonalFunctionEval_conformal {D n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    {x x' : Fin n → EuclideanSpace ℝ (Fin D)} {Ω : Fin n → ℝ} (hΩ : ∀ i, 0 < Ω i)
    (hcov : ∀ i j, i ≠ j → sqDist x' i j = Ω i * Ω j * sqDist x i j) :
    polygonalFunctionEval D t a x' = polygonalFunctionEval D t a x := by
  simp only [polygonalFunctionEval_apply, polygonalCrossRatioVec_conformal t hΩ hcov]
theorem polygonalFunctionEval_add {D n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (v : EuclideanSpace ℝ (Fin D)) :
    polygonalFunctionEval D t a (fun i ↦ x i + v) = polygonalFunctionEval D t a x := by
  simp only [polygonalFunctionEval_apply, polygonalCrossRatioVec_add]
theorem polygonalFunctionEval_linearIsometry {D n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D))
    (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)) :
    polygonalFunctionEval D t a (fun i ↦ U (x i)) = polygonalFunctionEval D t a x := by
  simp only [polygonalFunctionEval_apply, polygonalCrossRatioVec_linearIsometry]
theorem polygonalFunctionEval_smul {D n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) {c : ℝ} (hc : 0 < c) :
    polygonalFunctionEval D t a (fun i ↦ c • x i) = polygonalFunctionEval D t a x := by
  simp only [polygonalFunctionEval_apply, polygonalCrossRatioVec_smul _ _ hc]
theorem polygonalFunctionEval_inversion {D n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : ∀ i, x i ≠ 0) :
    polygonalFunctionEval D t a (fun i ↦ EuclideanSpace.inversion (x i)) =
      polygonalFunctionEval D t a x := by
  simp only [polygonalFunctionEval_apply, polygonalCrossRatioVec_inversion _ hx]

/-- General conformal covariance of `basisFunction` (`\eqref{in_transform}`). -/
theorem basisFunction_conformal {D n : ℕ} (t : OrderedTriple n) {a : Fin n → ℝ}
    (ha : IsConformalWeights (D := D) a) {x x' : Fin n → EuclideanSpace ℝ (Fin D)}
    {Ω : Fin n → ℝ} (hΩ : ∀ i, 0 < Ω i)
    (hcov : ∀ i j, i ≠ j → sqDist x' i j = Ω i * Ω j * sqDist x i j) :
    basisFunction D t a x' = (∏ i : Fin n, (Ω i) ^ (-a i)) * basisFunction D t a x := by
  rw [basisFunction_apply, basisFunction_apply, legFactor_conformal t ha hΩ hcov,
    polygonalFunctionEval_conformal t a hΩ hcov]; ring
theorem basisFunction_add {D n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (v : EuclideanSpace ℝ (Fin D)) :
    basisFunction D t a (fun i ↦ x i + v) = basisFunction D t a x := by
  rw [basisFunction_apply, basisFunction_apply, legFactor_add, polygonalFunctionEval_add]
theorem basisFunction_linearIsometry {D n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D))
    (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)) :
    basisFunction D t a (fun i ↦ U (x i)) = basisFunction D t a x := by
  rw [basisFunction_apply, basisFunction_apply, legFactor_linearIsometry,
    polygonalFunctionEval_linearIsometry]
theorem basisFunction_smul {D n : ℕ} (t : OrderedTriple n) {a : Fin n → ℝ}
    (ha : IsConformalWeights (D := D) a) (x : Fin n → EuclideanSpace ℝ (Fin D)) {c : ℝ}
    (hc : 0 < c) : basisFunction D t a (fun i ↦ c • x i) =
      (∏ i : Fin n, c ^ (-a i)) * basisFunction D t a x := by
  rw [basisFunction_apply, basisFunction_apply, legFactor_smul t ha x hc,
    polygonalFunctionEval_smul _ _ _ hc]; ring
theorem basisFunction_inversion {D n : ℕ} (t : OrderedTriple n) {a : Fin n → ℝ}
    (ha : IsConformalWeights (D := D) a) {x : Fin n → EuclideanSpace ℝ (Fin D)}
    (hx : ∀ i, x i ≠ 0) : basisFunction D t a (fun i ↦ EuclideanSpace.inversion (x i)) =
      (∏ i : Fin n, (‖x i‖ ^ 2) ^ a i) * basisFunction D t a x := by
  rw [basisFunction_apply, basisFunction_apply, legFactor_inversion t ha hx,
    polygonalFunctionEval_inversion _ _ hx]; ring

end ConformalCovariance

/-! ### 5. Cyclic Equivariance -/
section CyclicEquivariance

private theorem fin_sub_val {n : ℕ} (a b : Fin n) : ((a - b : Fin n) : ℕ) =
    if (b : ℕ) ≤ (a : ℕ) then (a : ℕ) - (b : ℕ) else (a : ℕ) + n - (b : ℕ) := by
  have := a.isLt; have := b.isLt; have h := Fin.intCast_val_sub_eq_sub_add_ite a b
  split_ifs with hba <;> simp only [show b ≤ a ↔ (b : ℕ) ≤ (a : ℕ) from Iff.rfl, hba,
    ↓reduceIte] at h <;> omega

private theorem cycAction_cases {n : ℕ} (m : ℕ) (t : OrderedTriple n) :
    ((cycAction m t).i = (cycShift n ^ m) t.i ∧ (cycAction m t).j = (cycShift n ^ m) t.j ∧
      (cycAction m t).k = (cycShift n ^ m) t.k) ∨
    ((cycAction m t).i = (cycShift n ^ m) t.j ∧ (cycAction m t).j = (cycShift n ^ m) t.k ∧
      (cycAction m t).k = (cycShift n ^ m) t.i) ∨
    ((cycAction m t).i = (cycShift n ^ m) t.k ∧ (cycAction m t).j = (cycShift n ^ m) t.i ∧
      (cycAction m t).k = (cycShift n ^ m) t.j) := by
  have : NeZero n := t.i.neZero
  have hdiff (u v : Fin n) : (cycShift n ^ m) u - (cycShift n ^ m) v = u - v := by
    simp only [cycShift_pow_apply]; abel
  have hord {x y z : Fin n} (hxy : x < y) (hyz : y < z) :
      ((y - x : Fin n) : ℕ) < ((z - x : Fin n) : ℕ) := by
    have : (x : ℕ) < y := hxy; have : (y : ℕ) < z := hyz; have := z.isLt
    simp only [fin_sub_val]; split_ifs <;> omega
  have hgs := hord (cycAction m t).hij (cycAction m t).hjk
  have hmem (w : Fin n) (hw : w ∈ (cycAction m t).toFinset) : w = (cycShift n ^ m) t.i ∨
      w = (cycShift n ^ m) t.j ∨ w = (cycShift n ^ m) t.k := by
    rw [cycAction_toFinset, Finset.mem_image] at hw
    rcases hw with ⟨y, hy, rfl⟩; rw [OrderedTriple.mem_toFinset] at hy; tauto
  rcases hmem _ ((OrderedTriple.mem_toFinset _ _).mpr (Or.inl rfl)) with hi | hi | hi <;>
    rcases hmem _ ((OrderedTriple.mem_toFinset _ _).mpr (Or.inr (Or.inl rfl))) with
      hj | hj | hj <;>
    rcases hmem _ ((OrderedTriple.mem_toFinset _ _).mpr (Or.inr (Or.inr rfl))) with hk | hk | hk
  all_goals first
    | exact absurd (hi.trans hj.symm) (cycAction m t).hij.ne
    | exact absurd (hi.trans hk.symm) (cycAction m t).hik.ne
    | exact absurd (hj.trans hk.symm) (cycAction m t).hjk.ne
    | exact Or.inl ⟨hi, hj, hk⟩ | exact Or.inr (Or.inl ⟨hi, hj, hk⟩)
    | exact Or.inr (Or.inr ⟨hi, hj, hk⟩)
    | (exfalso; rw [hi, hj, hk, hdiff, hdiff] at hgs
       have : (t.i : ℕ) < t.j := t.hij; have : (t.j : ℕ) < t.k := t.hjk; have := t.k.isLt
       simp only [fin_sub_val] at hgs; split_ifs at hgs <;> omega)

private theorem polygonalVertexExp_cycAction (r : ℕ) {n : ℕ} (t : OrderedTriple n) (l : Fin n)
    (m : Fin (algCrossRatios n (cycAction r t)).length → ℕ) :
    polygonalVertexExp (cycAction r t) ((cycShift n ^ r) l) m =
      polygonalVertexExp t l (m ∘ algCrossRatios_cycAction_equiv r t) := by
  rw [polygonalVertexExp_apply, polygonalVertexExp_apply]
  refine (Fintype.sum_equiv (algCrossRatios_cycAction_equiv r t) _ _ fun p ↦ ?_).symm
  have hmem : (∃ x ∈ (algCrossRatios n t)[p].vertices,
      (cycShift n ^ r) x = (cycShift n ^ r) l) ↔ l ∈ (algCrossRatios n t)[p].vertices :=
    ⟨fun ⟨_, hx, he⟩ ↦ (cycShift n ^ r).injective he ▸ hx, fun hl ↦ ⟨l, hl, rfl⟩⟩
  simp only [algCrossRatios_cycAction_equiv_vertices r t p, Finset.mem_image,
    Function.comp_apply, hmem]

private theorem sum_transianicEdgeIndex_cycAction (r : ℕ) {n : ℕ} (t : OrderedTriple n)
    (m : Fin (algCrossRatios n (cycAction r t)).length → ℕ) (u v : Fin n) :
    (∑ q, transianicEdgeIndex (algCrossRatios n (cycAction r t))[q]
        s((cycShift n ^ r) u, (cycShift n ^ r) v) * (m q : ℤ)) =
      ∑ p, transianicEdgeIndex (algCrossRatios n t)[p] s(u, v) *
        ((m ∘ algCrossRatios_cycAction_equiv r t) p : ℤ) := by
  refine (Fintype.sum_equiv (algCrossRatios_cycAction_equiv r t) _ _ fun p ↦ ?_).symm
  dsimp only [Function.comp_apply]; congr 1
  have hm (E : Finset (Sym2 (Fin n))) : Sym2.map (cycShift n ^ r) s(u, v) ∈
      E.image (Sym2.map (cycShift n ^ r)) ↔ s(u, v) ∈ E := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨_, he, h⟩ ↦ Sym2.map.injective (cycShift n ^ r).injective h ▸ he,
      fun h ↦ ⟨s(u, v), h, rfl⟩⟩
  simp only [transianicEdgeIndex_apply, algCrossRatios_cycAction_equiv_greenEdges r t p,
    algCrossRatios_cycAction_equiv_orangeEdges r t p,
    show s((cycShift n ^ r) u, (cycShift n ^ r) v) = Sym2.map (cycShift n ^ r) s(u, v) from rfl,
    hm]

/-- Cyclic equivariance of `polygonalCoeff` under `algCrossRatios_cycAction_equiv`. -/
theorem polygonalCoeff_cycAction (r : ℕ) (D : ℝ) {n : ℕ} (t : OrderedTriple n)
    (a : Fin n → ℝ) (m : Fin (algCrossRatios n (cycAction r t)).length → ℕ) :
    polygonalCoeff D (cycAction r t) a m =
      polygonalCoeff D t (permConfig (cycShift n ^ r) a)
        (m ∘ algCrossRatios_cycAction_equiv r t) := by
  let g := cycShift n ^ r
  have hsdiff : Finset.univ \ (cycAction r t).toFinset = (Finset.univ \ t.toFinset).image g := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
      cycAction_toFinset]
    refine ⟨fun hx ↦ ⟨g.symm x, fun h ↦ hx ⟨g.symm x, h, Equiv.apply_symm_apply _ x⟩,
      Equiv.apply_symm_apply _ x⟩,
      fun ⟨_, hy, he⟩ ⟨_, hz, hzy⟩ ↦ hy (g.injective (hzy.trans he.symm) ▸ hz)⟩
  have hnum : (∏ l ∈ Finset.univ \ (cycAction r t).toFinset,
        (-1 : ℝ) ^ polygonalVertexExp (cycAction r t) l m *
          (ascPochhammer ℝ (polygonalVertexExp (cycAction r t) l m)).eval (a l)) =
      ∏ l ∈ Finset.univ \ t.toFinset,
        (-1 : ℝ) ^ polygonalVertexExp t l (m ∘ algCrossRatios_cycAction_equiv r t) *
          (ascPochhammer ℝ (polygonalVertexExp t l
            (m ∘ algCrossRatios_cycAction_equiv r t))).eval (permConfig g a l) := by
    rw [hsdiff, Finset.prod_image (fun _ _ _ _ h ↦ g.injective h)]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [polygonalVertexExp_cycAction, permConfig_apply]
  have hedge (e e' : Fin 3) (u v : Fin n)
      (he : transianicTriangleEdge (cycAction r t) e = s((cycShift n ^ r) u, (cycShift n ^ r) v))
      (he' : transianicTriangleEdge t e' = s(u, v)) : polygonalEdgeExp (cycAction r t) e m =
        polygonalEdgeExp t e' (m ∘ algCrossRatios_cycAction_equiv r t) := by
    simp only [polygonalEdgeExp_apply, transianicTriangleMatrix_apply, he, he']
    exact sum_transianicEdgeIndex_cycAction r t m u v
  rw [polygonalCoeff_apply, polygonalCoeff_apply, hnum]; congr 1
  rcases cycAction_cases r t with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ <;>
    [rw [hedge 0 0 t.i t.j (by simp [hi, hj]) (by simp),
        hedge 1 1 t.j t.k (by simp [hj, hk]) (by simp),
        hedge 2 2 t.k t.i (by simp [hk, hi]) (by simp), hi, hj, hk];
      rw [hedge 0 1 t.j t.k (by simp [hi, hj]) (by simp),
        hedge 1 2 t.k t.i (by simp [hj, hk]) (by simp),
        hedge 2 0 t.i t.j (by simp [hk, hi]) (by simp), hi, hj, hk];
      rw [hedge 0 2 t.k t.i (by simp [hi, hj]) (by simp),
        hedge 1 0 t.i t.j (by simp [hj, hk]) (by simp),
        hedge 2 1 t.j t.k (by simp [hk, hi]) (by simp), hi, hj, hk]] <;>
    simp only [cycIntervalDualSum_cycShift_pow] <;> ring

/-- Cyclic equivariance of `polygonalTerm` under `algCrossRatios_cycAction_equiv`. -/
theorem polygonalTerm_cycAction (r : ℕ) (D : ℝ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (y : Fin (algCrossRatios n (cycAction r t)).length → ℝ)
    (m : Fin (algCrossRatios n (cycAction r t)).length → ℕ) :
    polygonalTerm D (cycAction r t) a y m = polygonalTerm D t (permConfig (cycShift n ^ r) a)
      (y ∘ algCrossRatios_cycAction_equiv r t) (m ∘ algCrossRatios_cycAction_equiv r t) := by
  rw [polygonalTerm_apply, polygonalTerm_apply, polygonalCoeff_cycAction]
  congr 1; exact (Fintype.prod_equiv (algCrossRatios_cycAction_equiv r t) _ _ fun _ ↦ rfl).symm

/-- Cyclic equivariance of `polygonalFunction` under `algCrossRatios_cycAction_equiv`. -/
theorem polygonalFunction_cycAction (r : ℕ) (D : ℝ) {n : ℕ} (t : OrderedTriple n)
    (a : Fin n → ℝ) (y : Fin (algCrossRatios n (cycAction r t)).length → ℝ) :
    polygonalFunction D (cycAction r t) a y = polygonalFunction D t
      (permConfig (cycShift n ^ r) a) (y ∘ algCrossRatios_cycAction_equiv r t) := by
  let e := algCrossRatios_cycAction_equiv r t
  let eqv : (Fin (algCrossRatios n (cycAction r t)).length → ℕ) ≃
      (Fin (algCrossRatios n t).length → ℕ) :=
    ⟨fun m p ↦ m (e p), fun m q ↦ m (e.symm q),
      fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
  rw [polygonalFunction_apply, polygonalFunction_apply, ← eqv.tsum_eq]
  exact tsum_congr fun m ↦ polygonalTerm_cycAction r D t a y m

/-- Cyclic equivariance of `polygonalFunctionEval`. -/
theorem polygonalFunctionEval_cycAction (r D : ℕ) {n : ℕ} (t : OrderedTriple n)
    (a : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    polygonalFunctionEval D (cycAction r t) a x = polygonalFunctionEval D t
      (permConfig (cycShift n ^ r) a) (permConfig (cycShift n ^ r) x) := by
  rw [polygonalFunctionEval_apply, polygonalFunctionEval_apply, polygonalFunction_cycAction]
  congr 1; funext p; exact algCrossRatios_cycAction_equiv_eval r t p x

/-- Cyclic equivariance of `basisFunction` (`\eqref{2.9}`, `\eqref{conj_fin}`). -/
theorem basisFunction_cycAction (r D : ℕ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    basisFunction D (cycAction r t) a x =
      basisFunction D t (permConfig (cycShift n ^ r) a) (permConfig (cycShift n ^ r) x) := by
  rw [basisFunction_apply, basisFunction_apply, triangleFactor_cycAction, legFactor_cycAction,
    polygonalFunctionEval_cycAction]

end CyclicEquivariance

/-! ### 6. Dimension Reduction $n + 1 \to n$ -/
section Reduction

private theorem castSucc_eq_mk {n : ℕ} (t : OrderedTriple n) :
    t.castSucc = ⟨t.i.castSucc, t.j.castSucc, t.k.castSucc,
      Fin.castSucc_lt_castSucc_iff.mpr t.hij, Fin.castSucc_lt_castSucc_iff.mpr t.hjk⟩ := by
  apply OrderedTriple.toFinset_injective
  rw [OrderedTriple.castSucc_toFinset, OrderedTriple.toFinset_def, OrderedTriple.toFinset_def]
  simp [Finset.image_insert]

private theorem cycIntervalDualSum_castSucc {n : ℕ} (D : ℝ) (t₀ : OrderedTriple n)
    {a : Fin (n + 1) → ℝ} (ha : a (Fin.last n) = 0) :
    cycIntervalDualSum D a t₀.castSucc.i t₀.castSucc.j =
        cycIntervalDualSum D (fun l ↦ a l.castSucc) t₀.i t₀.j ∧
      cycIntervalDualSum D a t₀.castSucc.j t₀.castSucc.k =
        cycIntervalDualSum D (fun l ↦ a l.castSucc) t₀.j t₀.k ∧
      cycIntervalDualSum D a t₀.castSucc.k t₀.castSucc.i =
        cycIntervalDualSum D (fun l ↦ a l.castSucc) t₀.k t₀.i := by
  let a₀ : Fin n → ℝ := fun l ↦ a l.castSucc
  have hIcc (u v : Fin n) (huv : u ≤ v) :
      cycIntervalSum a u.castSucc v.castSucc = cycIntervalSum a₀ u v := by
    rw [cycIntervalSum_of_le a (Fin.castSucc_le_castSucc_iff.mpr huv), cycIntervalSum_of_le a₀ huv]
    have himg : Finset.Icc u.castSucc v.castSucc = (Finset.Icc u v).image Fin.castSucc := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨x.1, lt_of_le_of_lt h2 v.isLt⟩, ⟨h1, h2⟩, Fin.ext rfl⟩,
        fun ⟨_, ⟨h1, h2⟩, hx⟩ ↦ hx ▸ ⟨h1, h2⟩⟩
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)]
  have hki : cycIntervalSum a t₀.k.castSucc t₀.i.castSucc = cycIntervalSum a₀ t₀.k t₀.i := by
    rw [cycIntervalSum_of_lt a (Fin.castSucc_lt_castSucc_iff.mpr t₀.hik),
      cycIntervalSum_of_lt a₀ t₀.hik]
    have hIic : Finset.Iic t₀.i.castSucc = (Finset.Iic t₀.i).image Fin.castSucc := by
      ext x; simp only [Finset.mem_Iic, Finset.mem_image]
      exact ⟨fun h ↦ ⟨⟨x.1, lt_of_le_of_lt h t₀.i.isLt⟩, h, Fin.ext rfl⟩,
        fun ⟨_, hl, hx⟩ ↦ hx ▸ hl⟩
    have hIci : Finset.Ici t₀.k.castSucc =
        insert (Fin.last n) ((Finset.Ici t₀.k).image Fin.castSucc) := by
      ext x; simp only [Finset.mem_Ici, Finset.mem_insert, Finset.mem_image]
      refine ⟨fun h ↦ ?_, by rintro (rfl | ⟨_, hl, rfl⟩); exacts [Fin.le_last _, hl]⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp x.isLt) with hlt | heq
      exacts [Or.inr ⟨⟨x.1, hlt⟩, h, Fin.ext rfl⟩, Or.inl (Fin.ext heq)]
    rw [hIic, hIci, Finset.sum_insert (fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨l, _, hl⟩; exact Fin.castSucc_ne_last l hl),
      ha, zero_add, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h),
      Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)]
  have hi := congrArg OrderedTriple.i (castSucc_eq_mk t₀)
  have hj := congrArg OrderedTriple.j (castSucc_eq_mk t₀)
  have hk := congrArg OrderedTriple.k (castSucc_eq_mk t₀)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [cycIntervalDualSum_apply, hi, hj, hk]
  exacts [congrArg (D / 2 - ·) (hIcc _ _ t₀.hij.le),
    congrArg (D / 2 - ·) (hIcc _ _ t₀.hjk.le), congrArg (D / 2 - ·) hki]

private theorem sum_castLE_eq {α : Type*} [AddCommMonoid α] {m n : ℕ} (hle : m ≤ n)
    (f : Fin n → α) (hf : ∀ q : Fin n, m ≤ q.1 → f q = 0) :
    ∑ q : Fin n, f q = ∑ p : Fin m, f (Fin.castLE hle p) :=
  (Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hle)))
    fun q _ hq ↦ hf q (Nat.le_of_not_lt fun hlt ↦ hq (Finset.mem_map.mpr
      ⟨⟨q.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩))).symm.trans (Finset.sum_map _ _ f)

private theorem prod_castLE_eq {α : Type*} [CommMonoid α] {m n : ℕ} (hle : m ≤ n)
    (f : Fin n → α) (hf : ∀ q : Fin n, m ≤ q.1 → f q = 1) :
    ∏ q : Fin n, f q = ∏ p : Fin m, f (Fin.castLE hle p) :=
  (Finset.prod_subset (Finset.subset_univ ((Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hle)))
    fun q _ hq ↦ hf q (Nat.le_of_not_lt fun hlt ↦ hq (Finset.mem_map.mpr
      ⟨⟨q.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩))).symm.trans (Finset.prod_map _ _ f)

/-- Dimension reduction $n + 1 \to n$ for `polygonalFunction` at $a_n = 0$ along `castSucc`
(`\eqref{reduction}`). -/
theorem polygonalFunction_reduction_castSucc (D : ℝ) {n : ℕ} (t₀ : OrderedTriple n)
    {a : Fin (n + 1) → ℝ} (ha : a (Fin.last n) = 0)
    (y : Fin (algCrossRatios (n + 1) t₀.castSucc).length → ℝ)
    (y₀ : Fin (algCrossRatios n t₀).length → ℝ)
    (hy : ∀ p : Fin (algCrossRatios n t₀).length,
      y (Fin.castLE (by simpa only [List.length_map] using
        (algCrossRatios_isPrefix t₀).length_le) p) = y₀ p) :
    polygonalFunction D t₀.castSucc a y =
      polygonalFunction D t₀ (fun l ↦ a l.castSucc) y₀ := by
  have hle : (algCrossRatios n t₀).length ≤ (algCrossRatios (n + 1) t₀.castSucc).length := by
    simpa only [List.length_map] using (algCrossRatios_isPrefix t₀).length_le
  let embed : (Fin (algCrossRatios n t₀).length → ℕ) →
      (Fin (algCrossRatios (n + 1) t₀.castSucc).length → ℕ) :=
    fun m₀ q ↦ if h : q.1 < (algCrossRatios n t₀).length then m₀ ⟨q.1, h⟩ else 0
  have hinj : Function.Injective embed := fun m₁ m₂ h ↦ funext fun p ↦ by
    simpa [embed, p.isLt] using congrFun h (Fin.castLE hle p)
  have hlast_not : Fin.last n ∉ t₀.castSucc.toFinset := by
    rw [OrderedTriple.castSucc_toFinset, Finset.mem_image]
    rintro ⟨l, _, hl⟩; exact Fin.castSucc_ne_last l hl
  have htr := transianic_embed t₀
  have hvanish : ∀ m ∉ Set.range embed, polygonalTerm D t₀.castSucc a y m = 0 := by
    intro m hm
    have hex : ∃ q : Fin (algCrossRatios (n + 1) t₀.castSucc).length,
        (algCrossRatios n t₀).length ≤ q.1 ∧ m q ≠ 0 := by
      by_contra h; push Not at h
      refine hm ⟨fun p ↦ m (Fin.castLE hle p), funext fun q ↦ ?_⟩
      dsimp only [embed]; split_ifs with hq <;> [rfl; exact (h q (Nat.le_of_not_lt hq)).symm]
    rcases hex with ⟨q, hq_le, hq_ne⟩
    have hq_mat := htr.2.1 q (length_algCrossRatios n t₀ ▸ hq_le)
    rw [transianicVertexMatrix_apply, transianicVertexIndex_apply] at hq_mat
    have hmem_last : Fin.last n ∈ (algCrossRatios (n + 1) t₀.castSucc)[q].vertices := by
      by_contra hnot; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hq_mat
      exact absurd hq_mat (by decide)
    have hpos : 0 < polygonalVertexExp t₀.castSucc (Fin.last n) m := by
      rw [polygonalVertexExp_apply]
      have hterm := Finset.single_le_sum (s := Finset.univ)
        (f := fun p : Fin (algCrossRatios (n + 1) t₀.castSucc).length ↦
          if Fin.last n ∈ (algCrossRatios (n + 1) t₀.castSucc)[p].vertices then m p else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem_last h] at hterm; omega
    have hpoch : (ascPochhammer ℝ (polygonalVertexExp t₀.castSucc (Fin.last n) m)).eval
        (a (Fin.last n)) = 0 := by
      rw [ha, ← intPochhammer_natCast, intPochhammer_zero_left_natCast,
        ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne']
    rw [polygonalTerm_apply, polygonalCoeff_apply,
      Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlast_not⟩)
        (by rw [hpoch, mul_zero]), zero_div, zero_mul]
  have hmatch (m₀ : Fin (algCrossRatios n t₀).length → ℕ) :
      polygonalTerm D t₀.castSucc a y (embed m₀) =
        polygonalTerm D t₀ (fun l ↦ a l.castSucc) y₀ m₀ := by
    have hv_zero : polygonalVertexExp t₀.castSucc (Fin.last n) (embed m₀) = 0 := by
      rw [polygonalVertexExp_apply]; refine Finset.sum_eq_zero fun q _ ↦ ?_
      dsimp only [embed]; split_ifs with hq hq' <;> [skip; rfl; rfl]
      have h0 := htr.1 ⟨q.1, hq'⟩; dsimp only at h0
      rw [transianicVertexMatrix_apply, transianicVertexIndex_apply,
        show Fin.castLE hle ⟨q.1, hq'⟩ = q from Fin.ext rfl,
        ite_eq_left_iff.mpr fun h ↦ absurd hq h] at h0
      exact absurd h0 (by decide)
    have hv_eq (l : Fin n) :
        polygonalVertexExp t₀.castSucc l.castSucc (embed m₀) = polygonalVertexExp t₀ l m₀ := by
      rw [polygonalVertexExp_apply, polygonalVertexExp_apply,
        sum_castLE_eq hle _ fun q hq ↦ by simp [embed, Nat.not_lt.mpr hq]]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hl := htr.2.2.1 l p; dsimp only at hl
      rw [transianicVertexMatrix_apply, transianicVertexMatrix_apply,
        transianicVertexIndex_apply, transianicVertexIndex_apply] at hl
      have hiff : l.castSucc ∈ (algCrossRatios (n + 1) t₀.castSucc)[Fin.castLE hle p].vertices ↔
          l ∈ (algCrossRatios n t₀)[p].vertices := by split_ifs at hl with h1 h2 h2 <;> simp_all
      simp only [embed, Fin.val_castLE, p.isLt, ↓reduceDIte, Fin.eta, hiff]
    have he_eq (e : Fin 3) :
        polygonalEdgeExp t₀.castSucc e (embed m₀) = polygonalEdgeExp t₀ e m₀ := by
      rw [polygonalEdgeExp_apply, polygonalEdgeExp_apply,
        sum_castLE_eq hle _ fun q hq ↦ by simp [embed, Nat.not_lt.mpr hq]]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have htr_e := htr.2.2.2 e p; dsimp only at htr_e
      simp only [embed, Fin.val_castLE, p.isLt, ↓reduceDIte, Fin.eta, htr_e]
    have hsdiff : Finset.univ \ t₀.castSucc.toFinset =
        insert (Fin.last n) ((Finset.univ \ t₀.toFinset).image Fin.castSucc) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image, OrderedTriple.castSucc_toFinset]
      rcases Fin.eq_castSucc_or_eq_last x with ⟨l, rfl⟩ | rfl
      · simp [Fin.castSucc_ne_last, Fin.castSucc_inj]
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ⟨y, _, hy⟩ ↦ Fin.castSucc_ne_last y hy⟩
    have hnum : (∏ l ∈ Finset.univ \ t₀.castSucc.toFinset,
          (-1 : ℝ) ^ polygonalVertexExp t₀.castSucc l (embed m₀) *
            (ascPochhammer ℝ (polygonalVertexExp t₀.castSucc l (embed m₀))).eval (a l)) =
        ∏ l ∈ Finset.univ \ t₀.toFinset, (-1 : ℝ) ^ polygonalVertexExp t₀ l m₀ *
          (ascPochhammer ℝ (polygonalVertexExp t₀ l m₀)).eval (a l.castSucc) := by
      rw [hsdiff, Finset.prod_insert (fun h ↦ by
          rcases Finset.mem_image.mp h with ⟨l, _, hl⟩; exact Fin.castSucc_ne_last l hl),
        hv_zero, pow_zero, one_mul, ascPochhammer_zero, eval_one, one_mul,
        Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)]
      exact Finset.prod_congr rfl fun l _ ↦ by rw [hv_eq l]
    have hpow : (∏ q : Fin (algCrossRatios (n + 1) t₀.castSucc).length,
          y q ^ embed m₀ q / (embed m₀ q).factorial) =
        ∏ p : Fin (algCrossRatios n t₀).length, y₀ p ^ m₀ p / (m₀ p).factorial := by
      rw [prod_castLE_eq hle _ fun q hq ↦ by simp [embed, Nat.not_lt.mpr hq]]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      simp only [embed, Fin.val_castLE, p.isLt, ↓reduceDIte, Fin.eta, ← hy p]
    obtain ⟨hd0, hd1, hd2⟩ := cycIntervalDualSum_castSucc D t₀ ha
    rw [polygonalTerm_apply, polygonalTerm_apply, polygonalCoeff_apply, polygonalCoeff_apply,
      hnum, he_eq 0, he_eq 1, he_eq 2, hd0, hd1, hd2, hpow]
  rw [polygonalFunction_apply, polygonalFunction_apply,
    ← hinj.tsum_eq (Function.support_subset_iff'.mpr hvanish)]
  exact tsum_congr hmatch

/-- Dimension reduction $n + 1 \to n$ for `polygonalFunction` at $a_n = 0$ for triples
avoiding `Fin.last n`. -/
theorem polygonalFunction_reduction_castPred (D : ℝ) {n : ℕ} (t : OrderedTriple (n + 1))
    (hk : (t.k : ℕ) + 1 < n + 1) {a : Fin (n + 1) → ℝ} (ha : a (Fin.last n) = 0)
    (y : Fin (algCrossRatios (n + 1) t).length → ℝ)
    (y₀ : Fin (algCrossRatios n (t.castPred hk)).length → ℝ)
    (hy : ∀ p : Fin (algCrossRatios n (t.castPred hk)).length,
      y (Fin.castLE (by simpa only [List.length_map] using
        (algCrossRatios_castPred_isPrefix t hk).length_le) p) = y₀ p) :
    polygonalFunction D t a y = polygonalFunction D (t.castPred hk) (fun l ↦ a l.castSucc) y₀ := by
  let t₀ := t.castPred hk
  suffices h : ∀ (t' : OrderedTriple (n + 1)) (ht' : t' = t₀.castSucc)
      (y' : Fin (algCrossRatios (n + 1) t').length → ℝ),
      (∀ p : Fin (algCrossRatios n t₀).length,
        y' (Fin.castLE (by rw [ht']; simpa only [List.length_map] using
          (algCrossRatios_isPrefix t₀).length_le) p) = y₀ p) →
      polygonalFunction D t' a y' = polygonalFunction D t₀ (fun l ↦ a l.castSucc) y₀ from
    h t (OrderedTriple.castSucc_castPred t hk).symm y hy
  rintro t' rfl y' hy'; exact polygonalFunction_reduction_castSucc D t₀ ha y' y₀ hy'

/-- Dimension reduction $n + 1 \to n$ for `polygonalFunction` at $a_n = 0$ on master triples
(`\eqref{reduction}`). -/
theorem polygonalFunction_reduction (D : ℝ) {n : ℕ} (hn : 3 ≤ n)
    {t : OrderedTriple (n + 1)} (ht : t ∈ masterTripleSet (n + 1))
    {a : Fin (n + 1) → ℝ} (ha : a (Fin.last n) = 0)
    (y : Fin (algCrossRatios (n + 1) t).length → ℝ)
    (y₀ : Fin (algCrossRatios n
      (t.castPred (masterTripleSet_k_lt_pred (by omega) ht))).length → ℝ)
    (hy : ∀ p, y (Fin.castLE (by simpa only [List.length_map] using
      (algCrossRatios_castPred_isPrefix t
        (masterTripleSet_k_lt_pred (by omega) ht)).length_le) p) = y₀ p) :
    polygonalFunction D t a y = polygonalFunction D
      (t.castPred (masterTripleSet_k_lt_pred (by omega) ht)) (fun l ↦ a l.castSucc) y₀ :=
  polygonalFunction_reduction_castPred D t (masterTripleSet_k_lt_pred (by omega) ht) ha y y₀ hy

/-- Dimension reduction $n + 1 \to n$ for `polygonalFunctionEval` at $a_n = 0$. -/
theorem polygonalFunctionEval_reduction_castPred (D : ℕ) {n : ℕ} (t : OrderedTriple (n + 1))
    (hk : (t.k : ℕ) + 1 < n + 1) {a : Fin (n + 1) → ℝ} (ha : a (Fin.last n) = 0)
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin D)) : polygonalFunctionEval D t a x =
      polygonalFunctionEval D (t.castPred hk) (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) := by
  let t₀ := t.castPred hk
  suffices h : ∀ (t' : OrderedTriple (n + 1)), t' = t₀.castSucc →
      polygonalFunctionEval D t' a x =
        polygonalFunctionEval D t₀ (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) from
    h t (OrderedTriple.castSucc_castPred t hk).symm
  rintro t' rfl; rw [polygonalFunctionEval_apply, polygonalFunctionEval_apply]
  refine polygonalFunction_reduction_castSucc (D : ℝ) t₀ ha _ _ fun p ↦ ?_
  rw [polygonalCrossRatioVec_apply, polygonalCrossRatioVec_apply]
  simp_rw [Fin.getElem_fin, Fin.val_castLE]
  rw [algCrossRatios_prefix t₀ p.1 p.isLt, CrossRatioDiagram.eval_map]

/-- Dimension reduction $n + 1 \to n$ for `polygonalFunctionEval` on master triples. -/
theorem polygonalFunctionEval_reduction (D : ℕ) {n : ℕ} (hn : 3 ≤ n)
    {t : OrderedTriple (n + 1)} (ht : t ∈ masterTripleSet (n + 1))
    {a : Fin (n + 1) → ℝ} (ha : a (Fin.last n) = 0)
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin D)) : polygonalFunctionEval D t a x =
      polygonalFunctionEval D (t.castPred (masterTripleSet_k_lt_pred (by omega) ht))
        (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) :=
  polygonalFunctionEval_reduction_castPred D t (masterTripleSet_k_lt_pred (by omega) ht) ha x

end Reduction

/-! ### 7. Non-Repeating Orbit Sums and Reconstruction Conjecture -/
section Reconstruction

private theorem cycAction_mod_local {n : ℕ} (m : ℕ) (t : OrderedTriple n) :
    cycAction m t = cycAction (m % n) t := by
  apply OrderedTriple.toFinset_injective; rw [cycAction_toFinset, cycAction_toFinset]
  exact Finset.image_congr fun x _ ↦
    Fin.ext (by rw [val_cycShift_pow, val_cycShift_pow, Nat.add_mod_mod])

private theorem mem_orbit_iff_exists_cycAction_local {n : ℕ} (t s : OrderedTriple n) :
    s ∈ MulAction.orbit (Multiplicative (ZMod n)) t ↔ ∃ m < n, cycAction m t = s := by
  rcases n with _ | n
  · exact t.i.elim0
  · refine ⟨fun ⟨g, hg⟩ ↦ ⟨(Multiplicative.toAdd g).val, ZMod.val_lt _, hg⟩, fun ⟨m, _, hm⟩ ↦ ?_⟩
    refine ⟨Multiplicative.ofAdd (m : ZMod (n + 1)), ?_⟩
    change cycAction (m : ZMod (n + 1)).val t = s
    rw [ZMod.val_natCast, ← cycAction_mod_local m t, hm]

/-- Finite $\mathbb{Z}_n$-orbit of `t : OrderedTriple n`. -/
def cycOrbitFinset {n : ℕ} (t : OrderedTriple n) : Finset (OrderedTriple n) :=
  (Finset.range n).image (fun m ↦ cycAction m t)
theorem cycOrbitFinset_def {n : ℕ} (t : OrderedTriple n) :
    cycOrbitFinset t = (Finset.range n).image (fun m ↦ cycAction m t) := by with_unfolding_all rfl

/-- Membership in `cycOrbitFinset t` via `MulAction.orbit`. -/
theorem mem_cycOrbitFinset {n : ℕ} (t s : OrderedTriple n) :
    s ∈ cycOrbitFinset t ↔ s ∈ MulAction.orbit (Multiplicative (ZMod n)) t := by
  rw [cycOrbitFinset_def, Finset.mem_image, mem_orbit_iff_exists_cycAction_local]
  exact ⟨fun ⟨m, hm, h⟩ ↦ ⟨m, Finset.mem_range.mp hm, h⟩,
    fun ⟨m, hm, h⟩ ↦ ⟨m, Finset.mem_range.mpr hm, h⟩⟩

/-- Cardinality of `cycOrbitFinset t` equals the $\mathbb{Z}_n$-orbit cardinality. -/
theorem card_cycOrbitFinset {n : ℕ} (t : OrderedTriple n) :
    (cycOrbitFinset t).card = Nat.card (MulAction.orbit (Multiplicative (ZMod n)) t) := by
  classical
  have heq : cycOrbitFinset t = (MulAction.orbit (Multiplicative (ZMod n)) t).toFinset := by
    ext s; rw [mem_cycOrbitFinset, Set.mem_toFinset]
  rw [heq, Set.toFinset_card, Nat.card_eq_fintype_card]

/-- Disjoint union of `cycOrbitFinset t` over `t ∈ masterTripleSet n` covers `OrderedTriple n`.
-/
theorem cycOrbitFinset_biUnion_eq_univ {n : ℕ} :
    (masterTripleSet n).biUnion (cycOrbitFinset (n := n)) = Finset.univ := by
  ext t; simp only [Finset.mem_biUnion, mem_cycOrbitFinset, Finset.mem_univ, iff_true]
  obtain ⟨s, ⟨hs_mem, hs_orb⟩, _⟩ := existsUnique_mem_masterTripleSet_of_orbit t
  exact ⟨s, hs_mem, (MulAction.orbit_eq_iff.mpr hs_orb).symm ▸ MulAction.mem_orbit_self _⟩

/-- Orbits of distinct master triples in `masterTripleSet n` are pairwise disjoint. -/
theorem cycOrbitFinset_pairwiseDisjoint {n : ℕ} :
    ((masterTripleSet n : Set (OrderedTriple n))).PairwiseDisjoint (cycOrbitFinset (n := n)) := by
  intro s₁ hs₁ s₂ hs₂ hne; rw [Function.onFun, Finset.disjoint_left]
  intro t ht₁ ht₂; rw [mem_cycOrbitFinset] at ht₁ ht₂
  have horb1 : s₁ ∈ MulAction.orbit (Multiplicative (ZMod n)) t :=
    (MulAction.orbit_eq_iff.mpr ht₁).symm ▸ MulAction.mem_orbit_self _
  have horb2 : s₂ ∈ MulAction.orbit (Multiplicative (ZMod n)) t :=
    (MulAction.orbit_eq_iff.mpr ht₂).symm ▸ MulAction.mem_orbit_self _
  obtain ⟨_, _, hu⟩ := existsUnique_mem_masterTripleSet_of_orbit t
  exact hne ((hu s₁ ⟨hs₁, horb1⟩).trans (hu s₂ ⟨hs₂, horb2⟩).symm)

/-- Non-repeating sum of basis functions over the $\mathbb{Z}_n$-orbit of `t`. -/
noncomputable def nonRepeatingOrbitSum (D : ℕ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ s ∈ cycOrbitFinset t, basisFunction D s a x
theorem nonRepeatingOrbitSum_def (D : ℕ) {n : ℕ} (t : OrderedTriple n) :
    nonRepeatingOrbitSum D t = fun a x ↦ ∑ s ∈ cycOrbitFinset t, basisFunction D s a x := by
  with_unfolding_all rfl
@[simp] theorem nonRepeatingOrbitSum_apply (D : ℕ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    nonRepeatingOrbitSum D t a x = ∑ s ∈ cycOrbitFinset t, basisFunction D s a x := by
  with_unfolding_all rfl

/-- Non-repeating reconstruction sum `\eqref{conj_fin}` over master triples `T_n`. -/
noncomputable def nonRepeatingReconstructionSum (D n : ℕ) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ t ∈ masterTripleSet n, nonRepeatingOrbitSum D t a x
theorem nonRepeatingReconstructionSum_def (D n : ℕ) : nonRepeatingReconstructionSum D n =
    fun a x ↦ ∑ t ∈ masterTripleSet n, nonRepeatingOrbitSum D t a x := by with_unfolding_all rfl
@[simp] theorem nonRepeatingReconstructionSum_apply (D n : ℕ) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) : nonRepeatingReconstructionSum D n a x =
      ∑ t ∈ masterTripleSet n, nonRepeatingOrbitSum D t a x := by with_unfolding_all rfl

/-- Equivalence between `\eqref{conj_fin}` and the sum over all ordered triples `\eqref{rep1}`.
-/
theorem nonRepeatingReconstructionSum_eq_sum_orderedTriple (D n : ℕ) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    nonRepeatingReconstructionSum D n a x = ∑ t : OrderedTriple n, basisFunction D t a x := by
  rw [nonRepeatingReconstructionSum_apply]; simp_rw [nonRepeatingOrbitSum_apply]
  rw [← Finset.sum_biUnion cycOrbitFinset_pairwiseDisjoint, cycOrbitFinset_biUnion_eq_univ]

/-- For a non-equilateral triple, `nonRepeatingOrbitSum` equals the full $n$-term cyclic sum. -/
theorem nonRepeatingOrbitSum_of_not_equilateral (D : ℕ) {n : ℕ} {t : OrderedTriple n}
    (ht : ¬ IsEquilateral t) (a : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    nonRepeatingOrbitSum D t a x = ∑ m ∈ Finset.range n, basisFunction D (cycAction m t) a x := by
  rw [nonRepeatingOrbitSum_apply, cycOrbitFinset_def, Finset.sum_image]
  exact Finset.injOn_of_card_image_eq (by
    rw [← cycOrbitFinset_def, card_cycOrbitFinset,
      card_orbit_cycAction_of_three_dvd_ne t.i.pos ht, Finset.card_range])

private theorem cycAction_equilateral_step {n : ℕ} {t : OrderedTriple n} (ht : IsEquilateral t) :
    cycAction (n / 3) t = t := by
  obtain ⟨h3, hj_eq, hk_eq⟩ := (isEquilateral_iff t).mp ht
  have h3q : 3 * (n / 3) = n := Nat.mul_div_cancel' h3
  have hni := t.i.isLt; have hnj := t.j.isLt; have hnk := t.k.isLt
  have hsi : (cycShift n ^ (n / 3)) t.i = t.j :=
    Fin.ext (by rw [val_cycShift_pow, ← hj_eq, Nat.mod_eq_of_lt hnj])
  have hsj : (cycShift n ^ (n / 3)) t.j = t.k := Fin.ext (by
    rw [val_cycShift_pow, hj_eq, show (t.i : ℕ) + n / 3 + n / 3 = (t.i : ℕ) + 2 * (n / 3) by ring,
      ← hk_eq, Nat.mod_eq_of_lt hnk])
  have hsk : (cycShift n ^ (n / 3)) t.k = t.i := Fin.ext (by
    rw [val_cycShift_pow, hk_eq, show (t.i : ℕ) + 2 * (n / 3) + n / 3 = (t.i : ℕ) + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hni])
  apply OrderedTriple.toFinset_injective; rw [cycAction_toFinset]
  apply Finset.eq_of_subset_of_card_le
  · intro y hy; rw [Finset.mem_image] at hy; rcases hy with ⟨x, hx, rfl⟩
    rw [OrderedTriple.mem_toFinset] at hx; rcases hx with rfl | rfl | rfl <;> simp [hsi, hsj, hsk]
  · rw [Finset.card_image_of_injective _ (cycShift n ^ (n / 3)).injective]

private theorem cycAction_equilateral_add_mul {n : ℕ} {t : OrderedTriple n}
    (ht : IsEquilateral t) (r k : ℕ) : cycAction (r + k * (n / 3)) t = cycAction r t := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← add_assoc, cycAction_add, cycAction_equilateral_step ht, ih]

/-- For an equilateral triple ($3 \mid n$), `nonRepeatingOrbitSum` equals the shortened
$(n / 3)$-term cyclic sum. -/
theorem nonRepeatingOrbitSum_equilateral (D : ℕ) {n : ℕ} {t : OrderedTriple n}
    (ht : IsEquilateral t) (a : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    nonRepeatingOrbitSum D t a x =
      ∑ m ∈ Finset.range (n / 3), basisFunction D (cycAction m t) a x := by
  have hn3 : 3 ≤ n := by have := t.hij; have := t.hjk; have := t.k.isLt; omega
  have hq0 : 0 < n / 3 := by omega
  have himg : cycOrbitFinset t = (Finset.range (n / 3)).image (fun m ↦ cycAction m t) := by
    rw [cycOrbitFinset_def]; ext s; simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨m, _, rfl⟩; refine ⟨m % (n / 3), Nat.mod_lt m hq0, ?_⟩
      have hdiv : m % (n / 3) + (m / (n / 3)) * (n / 3) = m := by rw [mul_comm, Nat.mod_add_div]
      conv_rhs => rw [← hdiv]
      exact (cycAction_equilateral_add_mul ht (m % (n / 3)) (m / (n / 3))).symm
    · rintro ⟨m, hm, rfl⟩; exact ⟨m, by omega, rfl⟩
  rw [nonRepeatingOrbitSum_apply, himg, Finset.sum_image]
  exact Finset.injOn_of_card_image_eq (by
    rw [← himg, card_cycOrbitFinset, card_orbit_cycAction_equilateral hn3 ht, Finset.card_range])

/-- Threefold repetition identity on an equilateral orbit. -/
theorem three_mul_nonRepeatingOrbitSum_equilateral (D : ℕ) {n : ℕ} {t : OrderedTriple n}
    (ht : IsEquilateral t) (a : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    3 * nonRepeatingOrbitSum D t a x =
      ∑ m ∈ Finset.range n, basisFunction D (cycAction m t) a x := by
  have h3q : n = n / 3 + (n / 3 + n / 3) := by
    have := Nat.mul_div_cancel' ((isEquilateral_iff t).mp ht).1; omega
  rw [show Finset.range n = Finset.range (n / 3 + (n / 3 + n / 3)) from congrArg Finset.range h3q,
    Finset.sum_range_add, Finset.sum_range_add]
  have hshift (m : ℕ) : cycAction (n / 3 + m) t = cycAction m t := by
    rw [add_comm (n / 3) m, cycAction_add, cycAction_equilateral_step ht]
  simp_rw [hshift, ← nonRepeatingOrbitSum_equilateral D ht a x]; ring

/-- When $3 \nmid n$, `nonRepeatingReconstructionSum` equals the double sum (`\eqref{conj_fin}`).
-/
theorem nonRepeatingReconstructionSum_eq_sum_range_of_not_three_dvd (D : ℕ) {n : ℕ}
    (h3 : ¬ 3 ∣ n) (a : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    nonRepeatingReconstructionSum D n a x =
      ∑ m ∈ Finset.range n, ∑ t ∈ masterTripleSet n, basisFunction D (cycAction m t) a x := by
  rw [nonRepeatingReconstructionSum_apply]
  have hterm : ∀ t ∈ masterTripleSet n,
      nonRepeatingOrbitSum D t a x = ∑ m ∈ Finset.range n, basisFunction D (cycAction m t) a x :=
    fun t _ ↦ nonRepeatingOrbitSum_of_not_equilateral D
      (fun h ↦ h3 ((isEquilateral_iff t).mp h).1) a x
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]

/-- Cyclic shift invariance of each `nonRepeatingOrbitSum`. -/
theorem nonRepeatingOrbitSum_cycAction (r D : ℕ) {n : ℕ} (t : OrderedTriple n)
    (a : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    nonRepeatingOrbitSum D t (permConfig (cycShift n ^ r) a) (permConfig (cycShift n ^ r) x) =
      nonRepeatingOrbitSum D t a x := by
  have hlt := Nat.mod_lt r t.i.pos
  have hmem (k : ℕ) (s : OrderedTriple n) (hs : s ∈ cycOrbitFinset t) :
      cycAction k s ∈ cycOrbitFinset t := by
    rw [mem_cycOrbitFinset, mem_orbit_iff_exists_cycAction_local] at hs ⊢
    rcases hs with ⟨m, _, rfl⟩; rw [← cycAction_add, cycAction_mod_local]
    exact ⟨(k + m) % n, Nat.mod_lt _ t.i.pos, rfl⟩
  have hl (s : OrderedTriple n) : cycAction (n - r % n) (cycAction r s) = s := by
    rw [← cycAction_add, cycAction_mod_local, ← Nat.add_mod_mod,
      show n - r % n + r % n = n by omega, Nat.mod_self, cycAction_zero]
  have hr (s : OrderedTriple n) : cycAction r (cycAction (n - r % n) s) = s := by
    rw [← cycAction_add, cycAction_mod_local, ← Nat.mod_add_mod,
      show r % n + (n - r % n) = n by omega, Nat.mod_self, cycAction_zero]
  rw [nonRepeatingOrbitSum_apply, nonRepeatingOrbitSum_apply]
  refine Finset.sum_bij' (fun s _ ↦ cycAction r s) (fun s _ ↦ cycAction (n - r % n) s)
    (fun s hs ↦ hmem r s hs) (fun s hs ↦ hmem (n - r % n) s hs)
    (fun s _ ↦ hl s) (fun s _ ↦ hr s) (fun s _ ↦ (basisFunction_cycAction r D s a x).symm)

/-- Cyclic shift invariance of `nonRepeatingReconstructionSum`. -/
theorem nonRepeatingReconstructionSum_cycAction (r D n : ℕ) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    nonRepeatingReconstructionSum D n (permConfig (cycShift n ^ r) a)
        (permConfig (cycShift n ^ r) x) = nonRepeatingReconstructionSum D n a x := by
  rw [nonRepeatingReconstructionSum_apply, nonRepeatingReconstructionSum_apply]
  exact Finset.sum_congr rfl fun t _ ↦ nonRepeatingOrbitSum_cycAction r D t a x

/-- General conformal covariance of `nonRepeatingReconstructionSum`. -/
theorem nonRepeatingReconstructionSum_conformal (D n : ℕ) {a : Fin n → ℝ}
    (ha : IsConformalWeights (D := D) a) {x x' : Fin n → EuclideanSpace ℝ (Fin D)}
    {Ω : Fin n → ℝ} (hΩ : ∀ i, 0 < Ω i)
    (hcov : ∀ i j, i ≠ j → sqDist x' i j = Ω i * Ω j * sqDist x i j) :
    nonRepeatingReconstructionSum D n a x' =
      (∏ i : Fin n, (Ω i) ^ (-a i)) * nonRepeatingReconstructionSum D n a x := by
  rw [nonRepeatingReconstructionSum_eq_sum_orderedTriple,
    nonRepeatingReconstructionSum_eq_sum_orderedTriple, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ basisFunction_conformal t ha hΩ hcov
theorem nonRepeatingReconstructionSum_add (D n : ℕ) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (v : EuclideanSpace ℝ (Fin D)) :
    nonRepeatingReconstructionSum D n a (fun i ↦ x i + v) =
      nonRepeatingReconstructionSum D n a x := by
  rw [nonRepeatingReconstructionSum_eq_sum_orderedTriple,
    nonRepeatingReconstructionSum_eq_sum_orderedTriple]
  exact Finset.sum_congr rfl fun t _ ↦ basisFunction_add t a x v
theorem nonRepeatingReconstructionSum_linearIsometry (D n : ℕ) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D))
    (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)) :
    nonRepeatingReconstructionSum D n a (fun i ↦ U (x i)) =
      nonRepeatingReconstructionSum D n a x := by
  rw [nonRepeatingReconstructionSum_eq_sum_orderedTriple,
    nonRepeatingReconstructionSum_eq_sum_orderedTriple]
  exact Finset.sum_congr rfl fun t _ ↦ basisFunction_linearIsometry t a x U
theorem nonRepeatingReconstructionSum_smul (D n : ℕ) {a : Fin n → ℝ}
    (ha : IsConformalWeights (D := D) a) (x : Fin n → EuclideanSpace ℝ (Fin D)) {c : ℝ}
    (hc : 0 < c) : nonRepeatingReconstructionSum D n a (fun i ↦ c • x i) =
      (∏ i : Fin n, c ^ (-a i)) * nonRepeatingReconstructionSum D n a x := by
  rw [nonRepeatingReconstructionSum_eq_sum_orderedTriple,
    nonRepeatingReconstructionSum_eq_sum_orderedTriple, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ basisFunction_smul t ha x hc
theorem nonRepeatingReconstructionSum_inversion (D n : ℕ) {a : Fin n → ℝ}
    (ha : IsConformalWeights (D := D) a) {x : Fin n → EuclideanSpace ℝ (Fin D)}
    (hx : ∀ i, x i ≠ 0) :
    nonRepeatingReconstructionSum D n a (fun i ↦ EuclideanSpace.inversion (x i)) =
      (∏ i : Fin n, (‖x i‖ ^ 2) ^ a i) * nonRepeatingReconstructionSum D n a x := by
  rw [nonRepeatingReconstructionSum_eq_sum_orderedTriple,
    nonRepeatingReconstructionSum_eq_sum_orderedTriple, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ basisFunction_inversion t ha hx

/-- Pointwise reconstruction identity (`\eqref{conj_fin}`, `\eqref{rep1}`). -/
def ReconstructionIdentityAt (D n : ℕ) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) : Prop :=
  conformalIntegral D n a x = nonRepeatingReconstructionSum D n a x
theorem reconstructionIdentityAt_def (D n : ℕ) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) : ReconstructionIdentityAt D n a x =
      (conformalIntegral D n a x = nonRepeatingReconstructionSum D n a x) := by
  with_unfolding_all rfl
@[simp] theorem reconstructionIdentityAt_iff (D n : ℕ) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) : ReconstructionIdentityAt D n a x ↔
      conformalIntegral D n a x = nonRepeatingReconstructionSum D n a x := by rfl

theorem ReconstructionIdentityAt.add {D n : ℕ} {a : Fin n → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin D)} (h : ReconstructionIdentityAt D n a x)
    (v : EuclideanSpace ℝ (Fin D)) : ReconstructionIdentityAt D n a (fun i ↦ x i + v) := by
  rw [reconstructionIdentityAt_iff, conformalIntegral_add,
    nonRepeatingReconstructionSum_add]; exact h
theorem ReconstructionIdentityAt.linearIsometry {D n : ℕ} {a : Fin n → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin D)} (h : ReconstructionIdentityAt D n a x)
    (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)) :
    ReconstructionIdentityAt D n a (fun i ↦ U (x i)) := by
  rw [reconstructionIdentityAt_iff, conformalIntegral_linearIsometry,
    nonRepeatingReconstructionSum_linearIsometry]; exact h
theorem ReconstructionIdentityAt.smul {D n : ℕ} {a : Fin n → ℝ}
    (ha : IsConformalWeights (D := D) a) {x : Fin n → EuclideanSpace ℝ (Fin D)}
    (h : ReconstructionIdentityAt D n a x) {c : ℝ} (hc : 0 < c) :
    ReconstructionIdentityAt D n a (fun i ↦ c • x i) := by
  rw [reconstructionIdentityAt_iff, conformalIntegral_smul ha x hc,
    nonRepeatingReconstructionSum_smul D n ha x hc, h]
theorem ReconstructionIdentityAt.inversion {D n : ℕ} (hD : 0 < D) {a : Fin n → ℝ}
    (ha : IsConformalWeights (D := D) a) {x : Fin n → EuclideanSpace ℝ (Fin D)}
    (hx : ∀ i, x i ≠ 0) (h : ReconstructionIdentityAt D n a x) :
    ReconstructionIdentityAt D n a (fun i ↦ EuclideanSpace.inversion (x i)) := by
  rw [reconstructionIdentityAt_iff, conformalIntegral_inversion hD ha hx,
    nonRepeatingReconstructionSum_inversion D n ha hx, h]
theorem ReconstructionIdentityAt.cycAction {D n : ℕ} {a : Fin n → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin D)} (h : ReconstructionIdentityAt D n a x) (r : ℕ) :
    ReconstructionIdentityAt D n (permConfig (cycShift n ^ r) a)
      (permConfig (cycShift n ^ r) x) := by
  rw [reconstructionIdentityAt_iff, conformalIntegral_permConfig,
    nonRepeatingReconstructionSum_cycAction]; exact h

/-- Unconditional reconstruction identity at $n = 3$ via the star-triangle identity. -/
theorem reconstructionIdentityAt_three {D : ℕ} (hD : 0 < D) {a : Fin 3 → ℝ}
    {x : Fin 3 → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    (ha_pos : ∀ i, 0 < a i) (ha_lt : ∀ i, a i < (D : ℝ) / 2)
    (ha : IsConformalWeights (D := D) a) : ReconstructionIdentityAt D 3 a x := by
  have hsub : Subsingleton (OrderedTriple 3) :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [OrderedTriple.card_eq_choose]; norm_num)
  let t₀ : OrderedTriple 3 := ⟨0, 1, 2, by decide, by decide⟩
  rw [reconstructionIdentityAt_iff, nonRepeatingReconstructionSum_eq_sum_orderedTriple,
    Finset.sum_eq_single t₀ (fun t _ ht ↦ absurd (Subsingleton.elim t t₀) ht)
      (fun h ↦ absurd (Finset.mem_univ t₀) h)]
  exact (basisFunction_three_eq_conformalIntegral hD t₀ hx ha_pos ha_lt ha).symm

/-- Reconstruction Conjecture (`\eqref{conj_fin}`) for fixed weights `a` across `U`. -/
def ReconstructionConjectureOn (D n : ℕ) (a : Fin n → ℝ)
    (U : Set (Fin n → EuclideanSpace ℝ (Fin D))) : Prop :=
  ∀ x ∈ U, ReconstructionIdentityAt D n a x
theorem reconstructionConjectureOn_def (D n : ℕ) (a : Fin n → ℝ)
    (U : Set (Fin n → EuclideanSpace ℝ (Fin D))) : ReconstructionConjectureOn D n a U =
      (∀ x ∈ U, ReconstructionIdentityAt D n a x) := by with_unfolding_all rfl
@[simp] theorem reconstructionConjectureOn_iff (D n : ℕ) (a : Fin n → ℝ)
    (U : Set (Fin n → EuclideanSpace ℝ (Fin D))) : ReconstructionConjectureOn D n a U ↔
      ∀ x ∈ U, ReconstructionIdentityAt D n a x := by rfl

/-- Unconditional verification of `ReconstructionConjectureOn` at $n = 3$ on injective triples. -/
theorem reconstructionConjectureOn_three {D : ℕ} (hD : 0 < D) {a : Fin 3 → ℝ}
    (ha_pos : ∀ i, 0 < a i) (ha_lt : ∀ i, a i < (D : ℝ) / 2)
    (ha : IsConformalWeights (D := D) a) (U : Set (Fin 3 → EuclideanSpace ℝ (Fin D)))
    (hU : ∀ x ∈ U, Function.Injective x) : ReconstructionConjectureOn D 3 a U :=
  fun _ hx ↦ reconstructionIdentityAt_three hD (hU _ hx) ha_pos ha_lt ha

end Reconstruction

end Papers.arxiv_2507_01904
