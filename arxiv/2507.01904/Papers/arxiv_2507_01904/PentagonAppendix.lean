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

public import Papers.arxiv_2507_01904.PolygonalSeries

import Mathlib.Data.Finset.Sort

/-!
# Pentagon Appendix B.1: Explicit Non-Master Polygonal Functions

Formalizes the eight non-master pentagon ordered triples of Appendix B.1
in Alkalaev and Mandrygin (`arXiv:2507.01904v2`) belonging to the two $\mathbb{Z}_5$-orbits:
* Orbit $\{\mathbb{Z}_5 \circ \langle 123 \rangle\}$: $\langle 234 \rangle$, $\langle 345 \rangle$,
  $\langle 145 \rangle$, $\langle 125 \rangle$.
* Orbit $\{\mathbb{Z}_5 \circ \langle 124 \rangle\}$: $\langle 235 \rangle$, $\langle 134 \rangle$,
  $\langle 245 \rangle$, $\langle 135 \rangle$.

For each non-master triple, this module establishes the paper-to-algorithm cross-ratio index
bijection, the explicit leg-factor formula, the five explicit cross-ratios together with their
cyclic shift relation to the orbit's master triple, and the explicit 5-fold hypergeometric
polygonal series, all under standard Lean axioms.

## Source correspondence

* `Arxiv_1.tex` (`arXiv:2507.01904v2`), Appendix B.1:
  - Orbit $\{\mathbb{Z}_5 \circ \langle 123 \rangle\}$: `\eqref{V5_234}`–`\eqref{cross_5_125}`.
  - Orbit $\{\mathbb{Z}_5 \circ \langle 124 \rangle\}$: `\eqref{V5_235}`–`\eqref{cross_5_135}`.
-/

public section

namespace Papers.arxiv_2507_01904

open Finset Polynomial SpecialFunctions

/-! ### Private Helpers for $n = 5$ Appendix B.1 Calculations -/

private def mkFin5 {α : Type*} (x0 x1 x2 x3 x4 : α) : Fin 5 → α
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4

private theorem fin5_cases (x : Fin 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  rcases x with ⟨_ | _ | _ | _ | _ | _, _⟩ <;> first
    | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr rfl))) | omega

private theorem card_sdiff_eq_five (s : Finset (Fin 5)) : (Finset.univ \ s).card = 5 - s.card := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

private def cycArr5 (r : ℕ) (a : Fin 5) : Fin 5 := ⟨(a.1 + r) % 5, Nat.mod_lt _ (by decide)⟩

private theorem cycShift5_apply (r : ℕ) (a : Fin 5) : (cycShift 5 ^ r) a = cycArr5 r a :=
  Fin.ext (by rw [val_cycShift_pow]; rfl)

private theorem legFactor_five_eq {D : ℕ} (t : OrderedTriple 5) (a : Fin 5 → ℝ)
    (x : Fin 5 → EuclideanSpace ℝ (Fin D)) (c0 c1 c2 : Finset (Fin 5))
    (hc0 : ∀ p : Fin 5, (t.j < p ∧ p < t.k) ↔ p ∈ c0)
    (hc1 : ∀ p : Fin 5, (t.k < p ∨ p < t.i) ↔ p ∈ c1)
    (hc2 : ∀ p : Fin 5, (t.i < p ∧ p < t.j) ↔ p ∈ c2) :
    legFactor t a x =
      (sqDist x t.i t.j) ^ cycIntervalDualSum (D : ℝ) a t.i t.j *
        (sqDist x t.j t.k) ^ cycIntervalDualSum (D : ℝ) a t.j t.k *
        (sqDist x t.k t.i) ^ cycIntervalDualSum (D : ℝ) a t.k t.i *
        ((∏ p ∈ c0, (sqDist x t.i p) ^ (-a p)) *
          (∏ p ∈ c1, (sqDist x t.j p) ^ (-a p)) *
          (∏ p ∈ c2, (sqDist x t.k p) ^ (-a p))) := by
  have h0 : openChamber t 0 = c0 := by ext p; rw [mem_openChamber_zero_iff]; exact hc0 p
  have h1 : openChamber t 1 = c1 := by ext p; rw [mem_openChamber_one_iff]; exact hc1 p
  have h2 : openChamber t 2 = c2 := by ext p; rw [mem_openChamber_two_iff]; exact hc2 p
  rw [legFactor_apply, h0, h1, h2]; ring

private theorem list_finRange_five_flatMap {α : Type*} (f : Fin 5 → List α) (p₀ p₁ : Fin 5)
    (h01 : p₀ < p₁) (hz : ∀ x : Fin 5, x ≠ p₀ → x ≠ p₁ → f x = []) :
    (List.finRange 5).flatMap f = f p₀ ++ f p₁ := by
  have hfr : List.finRange 5 = [0, 1, 2, 3, 4] := by decide
  rw [hfr]
  rcases fin5_cases p₀ with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases p₁ with rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd h01 (by decide) | simp [hz]

private def inChamberB5 (t : OrderedTriple 5) (s : Fin 3) (p : Fin 5) : Bool :=
  match s with
  | 0 => decide (t.j < p ∧ p < t.k)
  | 1 => decide (t.k < p ∨ p < t.i)
  | 2 => decide (t.i < p ∧ p < t.j)

private theorem inChamberB5_iff (t : OrderedTriple 5) (s : Fin 3) (p : Fin 5) :
    inChamberB5 t s p = true ↔ p ∈ openChamber t s := by
  rcases s with ⟨_ | _ | _ | _, hlt⟩
  · rw [show (⟨0, hlt⟩ : Fin 3) = 0 from rfl, mem_openChamber_zero_iff]; simp [inChamberB5]
  · rw [show (⟨1, hlt⟩ : Fin 3) = 1 from rfl, mem_openChamber_one_iff]; simp [inChamberB5]
  · rw [show (⟨2, hlt⟩ : Fin 3) = 2 from rfl, mem_openChamber_two_iff]; simp [inChamberB5]
  · omega

private def algPairCondB5 (t : OrderedTriple 5) (p₀ p₁ : Fin 5) (s₀ s₁ : Fin 3) : Bool :=
  decide (p₀ < p₁) && !(p₀ == t.i || p₀ == t.j || p₀ == t.k) &&
    !(p₁ == t.i || p₁ == t.j || p₁ == t.k) &&
    inChamberB5 t s₀ p₀ && inChamberB5 t s₁ p₁

private theorem algCrossRatios_five_eq (t : OrderedTriple 5)
    (p₀ p₁ : Fin 5) (s₀ s₁ : Fin 3) (hcond : algPairCondB5 t p₀ p₁ s₀ s₁ = true) :
    algCrossRatios 5 t =
      let uvw0 := chamberTriple t s₀; let uvw1 := chamberTriple t s₁
      [.quad uvw0.1 uvw0.2.1 uvw0.2.2 p₀, .quad uvw0.2.2 uvw0.2.1 uvw0.1 p₀,
        .quad uvw1.1 uvw1.2.1 uvw1.2.2 p₁, .quad uvw1.2.2 uvw1.2.1 uvw1.1 p₁,
        if s₀ = s₁ then .cubic uvw1.1 uvw1.2.1 uvw1.2.2 p₀ p₁
        else .quad (vertexOfChamber t s₀) uvw1.2.1 p₀ p₁] := by
  simp only [algPairCondB5, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, decide_eq_true_eq, inChamberB5_iff] at hcond
  obtain ⟨⟨⟨⟨h01, ⟨⟨hp0i, hp0j⟩, hp0k⟩⟩, ⟨⟨hp1i, hp1j⟩, hp1k⟩⟩, hc0⟩, hc1⟩ := hcond
  have hnot (p : Fin 5) (h : (p ≠ t.i ∧ p ≠ t.j) ∧ p ≠ t.k) : p ∉ t.toFinset := by
    rw [OrderedTriple.mem_toFinset]
    rintro (rfl | rfl | rfl) <;> [exact h.1.1 rfl; exact h.1.2 rfl; exact h.2 rfl]
  have hp0 := hnot p₀ ⟨⟨hp0i, hp0j⟩, hp0k⟩
  have hp1 := hnot p₁ ⟨⟨hp1i, hp1j⟩, hp1k⟩
  have huniv : ∀ x : Fin 5, x ≠ p₀ → x ≠ p₁ → x ∈ t.toFinset := fun x hx0 hx1 ↦ by
    by_contra hxt
    have hsub : ({x, p₀, p₁} : Finset (Fin 5)) ⊆ Finset.univ \ t.toFinset := fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> simp [Finset.mem_sdiff, hxt, hp0, hp1]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_triple_eq_three_iff.mpr ⟨hx0, hx1, h01.ne⟩,
      card_sdiff_eq_five, t.card_toFinset] at hle
    omega
  have hflt0 : Finset.univ.filter (fun q : Fin 5 ↦ q ∉ t.toFinset ∧ q < p₀) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro q hq; rw [Finset.mem_filter] at hq
    exact hq.2.1 (huniv q hq.2.2.ne (hq.2.2.trans h01).ne)
  have hflt1 : Finset.univ.filter (fun q : Fin 5 ↦ q ∉ t.toFinset ∧ q < p₁) = {p₀} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨hqn, hqp⟩ ↦ ?_, by rintro rfl; exact ⟨hp0, h01⟩⟩
    by_contra hq0; exact hqn (huniv q hq0 hqp.ne)
  have hch0 : chamberOf t p₀ = s₀ := (mem_openChamber_iff_chamberOf_eq hp0 s₀).mp hc0
  have hch1 : chamberOf t p₁ = s₁ := (mem_openChamber_iff_chamberOf_eq hp1 s₁).mp hc1
  have hfor0 : algCrossRatiosFor 5 t p₀ = let uvw0 := chamberTriple t s₀
      [.quad uvw0.1 uvw0.2.1 uvw0.2.2 p₀, .quad uvw0.2.2 uvw0.2.1 uvw0.1 p₀] := by
    simp only [algCrossRatiosFor_def, hp0, ↓reduceIte, hch0, hflt0,
      Finset.sort_empty, List.map_nil, List.append_nil]
  have hfor1 : algCrossRatiosFor 5 t p₁ = let uvw1 := chamberTriple t s₁
      [.quad uvw1.1 uvw1.2.1 uvw1.2.2 p₁, .quad uvw1.2.2 uvw1.2.1 uvw1.1 p₁,
        if s₀ = s₁ then .cubic uvw1.1 uvw1.2.1 uvw1.2.2 p₀ p₁
        else .quad (vertexOfChamber t s₀) uvw1.2.1 p₀ p₁] := by
    simp only [algCrossRatiosFor_def, hp1, ↓reduceIte, hch1, hflt1,
      Finset.sort_singleton, List.map_singleton, hch0]; split_ifs <;> rfl
  rw [algCrossRatios_def, list_finRange_five_flatMap (algCrossRatiosFor 5 t) p₀ p₁ h01
    fun x hx0 hx1 ↦ algCrossRatiosFor_of_mem (huniv x hx0 hx1), hfor0, hfor1]
  rfl

private def pairEqB5 (a b c d : Fin 5) : Bool := (a == c && b == d) || (a == d && b == c)

private theorem pairEqB5_iff_sym2_eq (a b c d : Fin 5) :
    pairEqB5 a b c d = true ↔ s(a, b) = s(c, d) := by
  simp only [pairEqB5, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Sym2.eq_iff]

private theorem sqDist_sym2_eq {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D))
    {a b c d : Fin n} (h : s(a, b) = s(c, d)) : sqDist x a b = sqDist x c d := by
  rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact sqDist_comm x a b]

private def pairEdgesMatchB5 (x₁ y₁ x₂ y₂ u₁ v₁ u₂ v₂ : Fin 5) : Bool :=
  (pairEqB5 x₁ y₁ u₁ v₁ && pairEqB5 x₂ y₂ u₂ v₂) ||
  (pairEqB5 x₁ y₁ u₂ v₂ && pairEqB5 x₂ y₂ u₁ v₁)

private theorem mul2_of_pairEdgesMatchB5 {D : ℕ} (x : Fin 5 → EuclideanSpace ℝ (Fin D))
    {x₁ y₁ x₂ y₂ u₁ v₁ u₂ v₂ : Fin 5}
    (h : pairEdgesMatchB5 x₁ y₁ x₂ y₂ u₁ v₁ u₂ v₂ = true) :
    sqDist x x₁ y₁ * sqDist x x₂ y₂ = sqDist x u₁ v₁ * sqDist x u₂ v₂ := by
  simp only [pairEdgesMatchB5, Bool.or_eq_true, Bool.and_eq_true, pairEqB5_iff_sym2_eq] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [sqDist_sym2_eq x h1, sqDist_sym2_eq x h2]
  rw [mul_comm]

private def triEdgesMatchB5 (x₁ y₁ x₂ y₂ x₃ y₃ u₁ v₁ u₂ v₂ u₃ v₃ : Fin 5) : Bool :=
  (pairEqB5 x₁ y₁ u₁ v₁ && pairEqB5 x₂ y₂ u₂ v₂ && pairEqB5 x₃ y₃ u₃ v₃) ||
  (pairEqB5 x₁ y₁ u₁ v₁ && pairEqB5 x₂ y₂ u₃ v₃ && pairEqB5 x₃ y₃ u₂ v₂) ||
  (pairEqB5 x₁ y₁ u₂ v₂ && pairEqB5 x₂ y₂ u₁ v₁ && pairEqB5 x₃ y₃ u₃ v₃) ||
  (pairEqB5 x₁ y₁ u₂ v₂ && pairEqB5 x₂ y₂ u₃ v₃ && pairEqB5 x₃ y₃ u₁ v₁) ||
  (pairEqB5 x₁ y₁ u₃ v₃ && pairEqB5 x₂ y₂ u₁ v₁ && pairEqB5 x₃ y₃ u₂ v₂) ||
  (pairEqB5 x₁ y₁ u₃ v₃ && pairEqB5 x₂ y₂ u₂ v₂ && pairEqB5 x₃ y₃ u₁ v₁)

private theorem mul3_of_triEdgesMatchB5 {D : ℕ} (x : Fin 5 → EuclideanSpace ℝ (Fin D))
    {x₁ y₁ x₂ y₂ x₃ y₃ u₁ v₁ u₂ v₂ u₃ v₃ : Fin 5}
    (h : triEdgesMatchB5 x₁ y₁ x₂ y₂ x₃ y₃ u₁ v₁ u₂ v₂ u₃ v₃ = true) :
    sqDist x x₁ y₁ * sqDist x x₂ y₂ * sqDist x x₃ y₃ =
      sqDist x u₁ v₁ * sqDist x u₂ v₂ * sqDist x u₃ v₃ := by
  simp only [triEdgesMatchB5, Bool.or_eq_true, Bool.and_eq_true, pairEqB5_iff_sym2_eq] at h
  rcases h with (((((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) |
      ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) <;>
    rw [sqDist_sym2_eq x h1, sqDist_sym2_eq x h2, sqDist_sym2_eq x h3] <;> ring

private def diagramMatchesQuadB5 (d : CrossRatioDiagram 5)
    (u₁ v₁ u₂ v₂ p₁ q₁ p₂ q₂ : Fin 5) : Bool :=
  match d with
  | .quad a b c d => pairEdgesMatchB5 a b c d u₁ v₁ u₂ v₂ && pairEdgesMatchB5 a c b d p₁ q₁ p₂ q₂
  | .cubic _ _ _ _ _ => false

private def diagramMatchesCubicB5 (d : CrossRatioDiagram 5)
    (u₁ v₁ u₂ v₂ u₃ v₃ p₁ q₁ p₂ q₂ p₃ q₃ : Fin 5) : Bool :=
  match d with
  | .quad _ _ _ _ => false
  | .cubic a b c d e =>
      triEdgesMatchB5 a b b c d e u₁ v₁ u₂ v₂ u₃ v₃ &&
      triEdgesMatchB5 a c b d b e p₁ q₁ p₂ q₂ p₃ q₃

private def sameEvalDiagramB5 : CrossRatioDiagram 5 → CrossRatioDiagram 5 → Bool
  | d₁, .quad a' b' c' d' => diagramMatchesQuadB5 d₁ a' b' c' d' a' c' b' d'
  | d₁, .cubic a' b' c' d' e' => diagramMatchesCubicB5 d₁ a' b' b' c' d' e' a' c' b' d' b' e'

private theorem eval_quad_of_match5 {D : ℕ} (x : Fin 5 → EuclideanSpace ℝ (Fin D))
    {d : CrossRatioDiagram 5} {u₁ v₁ u₂ v₂ p₁ q₁ p₂ q₂ : Fin 5}
    (hm : diagramMatchesQuadB5 d u₁ v₁ u₂ v₂ p₁ q₁ p₂ q₂ = true) :
    d.eval x = (sqDist x u₁ v₁ * sqDist x u₂ v₂) / (sqDist x p₁ q₁ * sqDist x p₂ q₂) := by
  cases d with
  | cubic => cases hm
  | quad a b c d =>
      simp only [diagramMatchesQuadB5, Bool.and_eq_true] at hm
      rw [CrossRatioDiagram.eval_quad, quadCrossRatio_apply,
        mul2_of_pairEdgesMatchB5 x hm.1, mul2_of_pairEdgesMatchB5 x hm.2]

private theorem eval_cubic_of_match5 {D : ℕ} (x : Fin 5 → EuclideanSpace ℝ (Fin D))
    {d : CrossRatioDiagram 5} {u₁ v₁ u₂ v₂ u₃ v₃ p₁ q₁ p₂ q₂ p₃ q₃ : Fin 5}
    (hm : diagramMatchesCubicB5 d u₁ v₁ u₂ v₂ u₃ v₃ p₁ q₁ p₂ q₂ p₃ q₃ = true) :
    d.eval x = (sqDist x u₁ v₁ * sqDist x u₂ v₂ * sqDist x u₃ v₃) /
      (sqDist x p₁ q₁ * sqDist x p₂ q₂ * sqDist x p₃ q₃) := by
  cases d with
  | quad => cases hm
  | cubic a b c d e =>
      simp only [diagramMatchesCubicB5, Bool.and_eq_true] at hm
      rw [CrossRatioDiagram.eval_cubic, cubicCrossRatio_apply,
        mul3_of_triEdgesMatchB5 x hm.1, mul3_of_triEdgesMatchB5 x hm.2]

private theorem eval_eq_of_sameEvalDiagramB5 {D : ℕ} (x : Fin 5 → EuclideanSpace ℝ (Fin D))
    {d₁ d₂ : CrossRatioDiagram 5} (h : sameEvalDiagramB5 d₁ d₂ = true) :
    d₁.eval x = d₂.eval x := by
  cases d₂
  · rw [eval_quad_of_match5 x h, CrossRatioDiagram.eval_quad, quadCrossRatio_apply]
  · rw [eval_cubic_of_match5 x h, CrossRatioDiagram.eval_cubic, cubicCrossRatio_apply]

private theorem list_getElem_eq_getD_of_eq {α : Type*} {L₁ L₂ : List α} (hL : L₁ = L₂)
    (i : ℕ) (hi : i < L₁.length) (d : α) : L₁[i] = L₂.getD i d := by
  subst hL; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem polygonalCrossRatioVec_eq_getD5 {D : ℕ} (x : Fin 5 → EuclideanSpace ℝ (Fin D))
    {t : OrderedTriple 5} {L : List (CrossRatioDiagram 5)} (ht : algCrossRatios 5 t = L)
    (q : Fin (algCrossRatios 5 t).length) (idx : ℕ) (hq : (q : ℕ) = idx) :
    polygonalCrossRatioVec t x q = (L.getD idx (.quad 0 0 0 0)).eval x := by
  rw [polygonalCrossRatioVec_apply, Fin.getElem_fin,
    list_getElem_eq_getD_of_eq ht q.1 q.isLt (.quad 0 0 0 0), hq]

private theorem cq5 {D : ℕ} {x : Fin 5 → EuclideanSpace ℝ (Fin D)}
    {t : OrderedTriple 5} {L : List (CrossRatioDiagram 5)} (ht : algCrossRatios 5 t = L)
    {e : Fin 5 ≃ Fin (algCrossRatios 5 t).length} {perm : Fin 5 → Fin 5}
    (he : ∀ q : Fin 5, (e q : ℕ) = (perm q : ℕ)) (p : Fin 5)
    {u₁ v₁ u₂ v₂ p₁ q₁ p₂ q₂ : Fin 5}
    (hm : diagramMatchesQuadB5 (L.getD (perm p : ℕ) (.quad 0 0 0 0))
      u₁ v₁ u₂ v₂ p₁ q₁ p₂ q₂ = true) :
    polygonalCrossRatioVec t x (e p) =
      (sqDist x u₁ v₁ * sqDist x u₂ v₂) / (sqDist x p₁ q₁ * sqDist x p₂ q₂) := by
  rw [polygonalCrossRatioVec_eq_getD5 x ht (e p) (perm p : ℕ) (he p), eval_quad_of_match5 x hm]

private theorem cc5 {D : ℕ} {x : Fin 5 → EuclideanSpace ℝ (Fin D)}
    {t : OrderedTriple 5} {L : List (CrossRatioDiagram 5)} (ht : algCrossRatios 5 t = L)
    {e : Fin 5 ≃ Fin (algCrossRatios 5 t).length} {perm : Fin 5 → Fin 5}
    (he : ∀ q : Fin 5, (e q : ℕ) = (perm q : ℕ)) (p : Fin 5)
    {u₁ v₁ u₂ v₂ u₃ v₃ p₁ q₁ p₂ q₂ p₃ q₃ : Fin 5}
    (hm : diagramMatchesCubicB5 (L.getD (perm p : ℕ) (.quad 0 0 0 0))
      u₁ v₁ u₂ v₂ u₃ v₃ p₁ q₁ p₂ q₂ p₃ q₃ = true) :
    polygonalCrossRatioVec t x (e p) =
      (sqDist x u₁ v₁ * sqDist x u₂ v₂ * sqDist x u₃ v₃) /
        (sqDist x p₁ q₁ * sqDist x p₂ q₂ * sqDist x p₃ q₃) := by
  rw [polygonalCrossRatioVec_eq_getD5 x ht (e p) (perm p : ℕ) (he p), eval_cubic_of_match5 x hm]

private def mapDiagram5 (g : Fin 5 → Fin 5) : CrossRatioDiagram 5 → CrossRatioDiagram 5
  | .quad a b c d => .quad (g a) (g b) (g c) (g d)
  | .cubic a b c d e => .cubic (g a) (g b) (g c) (g d) (g e)

private theorem mapDiagram5_eq (g : Fin 5 → Fin 5) (d : CrossRatioDiagram 5) :
    mapDiagram5 g d = d.map g := by
  cases d <;> simp [mapDiagram5, CrossRatioDiagram.map_quad, CrossRatioDiagram.map_cubic]

private theorem cs5 {D : ℕ} {x : Fin 5 → EuclideanSpace ℝ (Fin D)}
    {t s : OrderedTriple 5} {L₁ L₂ : List (CrossRatioDiagram 5)}
    (ht : algCrossRatios 5 t = L₁) (hs : algCrossRatios 5 s = L₂)
    {e₁ : Fin 5 → Fin (algCrossRatios 5 t).length} {perm₁ : Fin 5 → Fin 5}
    (he₁ : ∀ q : Fin 5, (e₁ q : ℕ) = (perm₁ q : ℕ))
    {e₂ : Fin 5 → Fin (algCrossRatios 5 s).length} {perm₂ : Fin 5 → Fin 5}
    (he₂ : ∀ q : Fin 5, (e₂ q : ℕ) = (perm₂ q : ℕ)) (r : ℕ)
    (hall : (List.finRange 5).all (fun p ↦
      sameEvalDiagramB5 (L₁.getD (perm₁ p : ℕ) (.quad 0 0 0 0))
        (mapDiagram5 (cycArr5 r) (L₂.getD (perm₂ p : ℕ) (.quad 0 0 0 0)))) = true) :
    ∀ p : Fin 5,
      polygonalCrossRatioVec t x (e₁ p) =
        polygonalCrossRatioVec s (permConfig (cycShift 5 ^ r) x) (e₂ p) := by
  intro p
  rw [polygonalCrossRatioVec_eq_getD5 x ht (e₁ p) (perm₁ p : ℕ) (he₁ p),
    polygonalCrossRatioVec_eq_getD5 (permConfig (cycShift 5 ^ r) x) hs (e₂ p) (perm₂ p : ℕ)
      (he₂ p)]
  rw [List.all_eq_true] at hall
  have hsame := hall p (List.mem_finRange p)
  have hmap_eq :
      (L₂.getD (perm₂ p : ℕ) (.quad 0 0 0 0)).eval (permConfig (cycShift 5 ^ r) x) =
        (mapDiagram5 (cycArr5 r) (L₂.getD (perm₂ p : ℕ) (.quad 0 0 0 0))).eval x := by
    rw [mapDiagram5_eq, CrossRatioDiagram.eval_map]
    congr 1; funext i; rw [permConfig_apply, cycShift5_apply]
  rw [hmap_eq]; exact eval_eq_of_sameEvalDiagramB5 x hsame

private def diagramHasVertexB5 (d : CrossRatioDiagram 5) (w : Fin 5) : Bool :=
  match d with
  | .quad a b c d => w == a || w == b || w == c || w == d
  | .cubic a b c d e => w == a || w == b || w == c || w == d || w == e

private theorem diagramHasVertexB5_iff (d : CrossRatioDiagram 5) (w : Fin 5) :
    diagramHasVertexB5 d w = true ↔ w ∈ d.vertices := by
  cases d <;> simp [diagramHasVertexB5, CrossRatioDiagram.vertices_quad,
    CrossRatioDiagram.vertices_cubic, or_assoc]

private def diagramExtCountOneB5 (ti tj tk : Fin 5) (d : CrossRatioDiagram 5) : Bool :=
  (List.finRange 5).countP
    (fun v ↦ diagramHasVertexB5 d v && !(v == ti || v == tj || v == tk)) == 1

private theorem diagramExtCountOneB5_iff (t : OrderedTriple 5) (d : CrossRatioDiagram 5) :
    diagramExtCountOneB5 t.i t.j t.k d = true ↔ (d.vertices \ t.toFinset).card = 1 := by
  let P : Fin 5 → Bool := fun v ↦ diagramHasVertexB5 d v && !(v == t.i || v == t.j || v == t.k)
  have hset : d.vertices \ t.toFinset = Finset.univ.filter (fun v ↦ P v = true) := by
    ext v; simp only [P, Finset.mem_sdiff, OrderedTriple.mem_toFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      beq_eq_false_iff_ne, diagramHasVertexB5_iff]; tauto
  have hcnt : (Finset.univ.filter (fun v ↦ P v = true)).card = (List.finRange 5).countP P := by
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
    congr 1; ext v; simp
  rw [diagramExtCountOneB5, beq_iff_eq, hset, hcnt]

private def diagramEdgeIndexZ5 (d : CrossRatioDiagram 5) (u v : Fin 5) : ℤ :=
  match d with
  | .quad a b c d =>
      if pairEqB5 a b u v || pairEqB5 c d u v then 1
      else if pairEqB5 a c u v || pairEqB5 b d u v then -1 else 0
  | .cubic a b c d e =>
      if pairEqB5 a b u v || pairEqB5 b c u v || pairEqB5 d e u v then 1
      else if pairEqB5 a c u v || pairEqB5 b d u v || pairEqB5 b e u v then -1 else 0

private theorem mem_pair_sym2_iff_pairEqB5 (u v a b c d : Fin 5) :
    s(u, v) ∈ ({s(a, b), s(c, d)} : Finset (Sym2 (Fin 5))) ↔
      (pairEqB5 a b u v || pairEqB5 c d u v) = true := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Bool.or_eq_true, pairEqB5_iff_sym2_eq]
  exact or_congr ⟨Eq.symm, Eq.symm⟩ ⟨Eq.symm, Eq.symm⟩

private theorem mem_triple_sym2_iff_pairEqB5 (u v a b c d e f : Fin 5) :
    s(u, v) ∈ ({s(a, b), s(c, d), s(e, f)} : Finset (Sym2 (Fin 5))) ↔
      (pairEqB5 a b u v || pairEqB5 c d u v || pairEqB5 e f u v) = true := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Bool.or_eq_true, pairEqB5_iff_sym2_eq]
  constructor
  · rintro (h | h | h) <;> [exact Or.inl (Or.inl h.symm); exact Or.inl (Or.inr h.symm);
      exact Or.inr h.symm]
  · rintro ((h | h) | h) <;> [exact Or.inl h.symm; exact Or.inr (Or.inl h.symm);
      exact Or.inr (Or.inr h.symm)]

private theorem diagramEdgeIndexZ5_eq (d : CrossRatioDiagram 5) (u v : Fin 5) :
    diagramEdgeIndexZ5 d u v = transianicEdgeIndex d s(u, v) := by
  cases d <;> simp only [diagramEdgeIndexZ5, transianicEdgeIndex_apply,
    CrossRatioDiagram.greenEdges_quad, CrossRatioDiagram.orangeEdges_quad,
    CrossRatioDiagram.greenEdges_cubic, CrossRatioDiagram.orangeEdges_cubic,
    mem_pair_sym2_iff_pairEqB5, mem_triple_sym2_iff_pairEqB5]

private def perm5_234 : Fin 5 → Fin 5 := mkFin5 2 3 0 1 4
private def perm5_235 : Fin 5 → Fin 5 := mkFin5 2 3 1 0 4
private def perm5_swap23 : Fin 5 → Fin 5 := mkFin5 0 1 3 2 4

private theorem he_id5 (t : OrderedTriple 5) (q : Fin 5) :
    ((finCongr (by rw [length_algCrossRatios]) q : Fin (algCrossRatios 5 t).length) : ℕ) =
      (id q : ℕ) := rfl

private theorem he_swap23_5 (t : OrderedTriple 5) (q : Fin 5) :
    ((finCongr (by rw [length_algCrossRatios]) (Equiv.swap (2 : Fin 5) 3 q) :
        Fin (algCrossRatios 5 t).length) : ℕ) =
      (perm5_swap23 q : ℕ) := by
  change (Equiv.swap (2 : Fin 5) 3 q : ℕ) = (perm5_swap23 q : ℕ); revert q; decide

private theorem sum_fin5_nat (f : Fin 5 → ℕ) :
    ∑ p : Fin 5, f p = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_five]

private theorem sum_fin5_int (f : Fin 5 → ℤ) :
    ∑ p : Fin 5, f p = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_five]

private theorem sum_mkFin5_int (x0 x1 x2 x3 x4 : ℤ) (m : Fin 5 → ℕ) :
    (∑ p : Fin 5, mkFin5 x0 x1 x2 x3 x4 p * (m p : ℤ)) =
      x0 * m 0 + x1 * m 1 + x2 * m 2 + x3 * m 3 + x4 * m 4 := by
  rw [sum_fin5_int]; rfl

private def pfChkB5 (t : OrderedTriple 5) (L : List (CrossRatioDiagram 5))
    (perm : Fin 5 → Fin 5) (w₀ w₁ : Fin 5) (c₀ c₁ c₂ : Fin 5 → ℤ) : Bool :=
  (w₀ != w₁ &&
    !(w₀ == t.i || w₀ == t.j || w₀ == t.k) &&
    !(w₁ == t.i || w₁ == t.j || w₁ == t.k)) &&
  (List.finRange 5).all (fun p ↦
    let d := L.getD (perm p : ℕ) (.quad 0 0 0 0)
    (diagramHasVertexB5 d w₀ == (p == 0 || p == 1 || p == 4)) &&
    (diagramHasVertexB5 d w₁ == (p == 2 || p == 3 || p == 4)) &&
    (diagramExtCountOneB5 t.i t.j t.k d == (p == 0 || p == 1 || p == 2 || p == 3)) &&
    (diagramEdgeIndexZ5 d t.i t.j == c₀ p) &&
    (diagramEdgeIndexZ5 d t.j t.k == c₁ p) &&
    (diagramEdgeIndexZ5 d t.k t.i == c₂ p))

private theorem polygonalFunction_five_eq {D : ℝ} {t : OrderedTriple 5} {a : Fin 5 → ℝ}
    {y : Fin 5 → ℝ} {e : Fin 5 ≃ Fin (algCrossRatios 5 t).length}
    {L : List (CrossRatioDiagram 5)} (ht : algCrossRatios 5 t = L)
    {perm : Fin 5 → Fin 5} (he : ∀ p : Fin 5, (e p : ℕ) = (perm p : ℕ))
    (w₀ w₁ : Fin 5) (c₀ c₁ c₂ : Fin 5 → ℤ)
    (hchk : pfChkB5 t L perm w₀ w₁ c₀ c₁ c₂ = true)
    {exp₀ exp₁ exp₂ : (Fin 5 → ℕ) → ℤ}
    (hexp : ∀ m : Fin 5 → ℕ,
      (∑ p : Fin 5, c₀ p * (m p : ℤ)) = exp₀ m ∧
      (∑ p : Fin 5, c₁ p * (m p : ℤ)) = exp₁ m ∧
      (∑ p : Fin 5, c₂ p * (m p : ℤ)) = exp₂ m) :
    polygonalFunction D t a (y ∘ e.symm) =
      ∑' m : Fin 5 → ℕ,
        (∏ l : Fin 5, y l ^ m l / (m l).factorial) *
          (((-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3) *
              (ascPochhammer ℝ (m 0 + m 1 + m 4)).eval (a w₀) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4)).eval (a w₁)) /
            (intPochhammer (1 + cycIntervalDualSum D a t.i t.j) (exp₀ m) *
              intPochhammer (1 + cycIntervalDualSum D a t.j t.k) (exp₁ m) *
              intPochhammer (1 + cycIntervalDualSum D a t.k t.i) (exp₂ m))) := by
  simp only [pfChkB5, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    bne_iff_ne, beq_eq_false_iff_ne] at hchk
  obtain ⟨⟨⟨hw01, ⟨⟨hw0i, hw0j⟩, hw0k⟩⟩, ⟨⟨hw1i, hw1j⟩, hw1k⟩⟩, hall⟩ := hchk
  have hnot (w : Fin 5) (h : (w ≠ t.i ∧ w ≠ t.j) ∧ w ≠ t.k) : w ∉ t.toFinset := by
    rw [OrderedTriple.mem_toFinset]
    rintro (rfl | rfl | rfl) <;> [exact h.1.1 rfl; exact h.1.2 rfl; exact h.2 rfl]
  have hw0 := hnot w₀ ⟨⟨hw0i, hw0j⟩, hw0k⟩
  have hw1 := hnot w₁ ⟨⟨hw1i, hw1j⟩, hw1k⟩
  have hsdiff : Finset.univ \ t.toFinset = {w₀, w₁} := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz; rw [Finset.mem_sdiff] at hz; by_contra hnotz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnotz; push Not at hnotz
      have hsub : ({z, w₀, w₁} : Finset (Fin 5)) ⊆ Finset.univ \ t.toFinset := fun u hu ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> simp [Finset.mem_sdiff, hz.2, hw0, hw1]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_triple_eq_three_iff.mpr ⟨hnotz.1, hnotz.2, hw01⟩,
        card_sdiff_eq_five, t.card_toFinset] at hcard
      omega
    · rw [Finset.card_pair hw01, card_sdiff_eq_five, t.card_toFinset]
  rw [List.all_eq_true] at hall
  have hdiag (p : Fin 5) : (algCrossRatios 5 t)[e p] = L.getD (perm p : ℕ) (.quad 0 0 0 0) := by
    rw [Fin.getElem_fin, list_getElem_eq_getD_of_eq ht (e p).1 (e p).isLt (.quad 0 0 0 0), he p]
  have hp_all (p : Fin 5) := hall p (List.mem_finRange p)
  simp only [Bool.and_eq_true, beq_iff_eq] at hp_all
  let eqv : (Fin 5 → ℕ) ≃ (Fin (algCrossRatios 5 t).length → ℕ) :=
    ⟨fun m q ↦ m (e.symm q), fun m p ↦ m (e p),
      fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
  rw [polygonalFunction_apply, ← eqv.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  let k : Fin (algCrossRatios 5 t).length → ℕ := fun q ↦ m (e.symm q)
  change polygonalTerm D t a (y ∘ e.symm) k = _
  have hv_sum (w : Fin 5) (P : Fin 5 → Prop) [DecidablePred P]
      (hwP : ∀ p : Fin 5, w ∈ (algCrossRatios 5 t)[e p].vertices ↔ P p) :
      polygonalVertexExp t w k = ∑ p : Fin 5, if P p then m p else 0 := by
    rw [polygonalVertexExp_apply]
    refine (Fintype.sum_equiv e (fun p : Fin 5 ↦ if P p then m p else 0) _ fun p ↦ ?_).symm
    have hp := hwP p; simp only [k, Equiv.symm_apply_apply, Fin.getElem_fin] at hp ⊢
    rw [if_congr hp.symm rfl rfl]
  have hv_w0 : polygonalVertexExp t w₀ k = m 0 + m 1 + m 4 := by
    rw [hv_sum w₀ (fun p ↦ p = 0 ∨ p = 1 ∨ p = 4) (fun p ↦ by
      rw [hdiag p, ← diagramHasVertexB5_iff, (hp_all p).1.1.1.1.1]
      simp [Bool.or_eq_true, beq_iff_eq, or_assoc]), sum_fin5_nat]; simp
  have hv_w1 : polygonalVertexExp t w₁ k = m 2 + m 3 + m 4 := by
    rw [hv_sum w₁ (fun p ↦ p = 2 ∨ p = 3 ∨ p = 4) (fun p ↦ by
      rw [hdiag p, ← diagramHasVertexB5_iff, (hp_all p).1.1.1.1.2]
      simp [Bool.or_eq_true, beq_iff_eq, or_assoc]), sum_fin5_nat]; simp
  have hsign_eq : (∏ l ∈ Finset.univ \ t.toFinset, (-1 : ℝ) ^ polygonalVertexExp t l k) =
      (-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3) := by
    rw [polygonalCoeff_sign_eq]; congr 1
    have hsum_eq : (∑ q : Fin (algCrossRatios 5 t).length,
          if ((algCrossRatios 5 t)[q].vertices \ t.toFinset).card = 1 then k q else 0) =
        ∑ p : Fin 5,
          if ((algCrossRatios 5 t)[e p].vertices \ t.toFinset).card = 1 then m p else 0 :=
      (Fintype.sum_equiv e (fun p : Fin 5 ↦
        if ((algCrossRatios 5 t)[e p].vertices \ t.toFinset).card = 1 then m p else 0)
        _ fun p ↦ by simp only [k, Equiv.symm_apply_apply, Fin.getElem_fin]).symm
    have hiff (p : Fin 5) : ((algCrossRatios 5 t)[e p].vertices \ t.toFinset).card = 1 ↔
        (p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) := by
      rw [hdiag p, ← diagramExtCountOneB5_iff t, (hp_all p).1.1.1.2]
      simp [Bool.or_eq_true, beq_iff_eq, or_assoc]
    rw [hsum_eq]; simp_rw [hiff, sum_fin5_nat]; simp
  have hedge_eq (s : Fin 3) (c : Fin 5 → ℤ) (exp : (Fin 5 → ℕ) → ℤ)
      (hce : ∀ p : Fin 5, transianicTriangleMatrix 5 t s (e p) = c p)
      (hx : (∑ p : Fin 5, c p * (m p : ℤ)) = exp m) : polygonalEdgeExp t s k = exp m := by
    rw [polygonalEdgeExp_apply, ← hx]
    refine (Fintype.sum_equiv e (fun p : Fin 5 ↦ c p * (m p : ℤ)) _ fun p ↦ ?_).symm
    rw [← hce p]; simp [k]
  have hc0 (p : Fin 5) : transianicTriangleMatrix 5 t 0 (e p) = c₀ p := by
    rw [transianicTriangleMatrix_apply, transianicTriangleEdge_zero, hdiag p,
      ← diagramEdgeIndexZ5_eq]; exact (hp_all p).1.1.2
  have hc1 (p : Fin 5) : transianicTriangleMatrix 5 t 1 (e p) = c₁ p := by
    rw [transianicTriangleMatrix_apply, transianicTriangleEdge_one, hdiag p,
      ← diagramEdgeIndexZ5_eq]; exact (hp_all p).1.2
  have hc2 (p : Fin 5) : transianicTriangleMatrix 5 t 2 (e p) = c₂ p := by
    rw [transianicTriangleMatrix_apply, transianicTriangleEdge_two, hdiag p,
      ← diagramEdgeIndexZ5_eq]; exact (hp_all p).2
  have hpow : (∏ q, (y ∘ e.symm) q ^ k q / (k q).factorial) =
      ∏ l : Fin 5, y l ^ m l / (m l).factorial :=
    (Fintype.prod_equiv e (fun p : Fin 5 ↦ y p ^ m p / (m p).factorial) _
      fun p ↦ by simp [k]).symm
  have hpoch_prod : (∏ l ∈ Finset.univ \ t.toFinset,
        (ascPochhammer ℝ (polygonalVertexExp t l k)).eval (a l)) =
      (ascPochhammer ℝ (m 0 + m 1 + m 4)).eval (a w₀) *
        (ascPochhammer ℝ (m 2 + m 3 + m 4)).eval (a w₁) := by
    rw [hsdiff, Finset.prod_pair hw01, hv_w0, hv_w1]
  rw [polygonalTerm_apply, polygonalCoeff_apply, Finset.prod_mul_distrib, hsign_eq, hpoch_prod,
    hedge_eq 0 c₀ exp₀ hc0 (hexp m).1, hedge_eq 1 c₁ exp₁ hc1 (hexp m).2.1,
    hedge_eq 2 c₂ exp₂ hc2 (hexp m).2.2, hpow]; ring

private theorem algCrossRatios_master5_123 :
    algCrossRatios 5 ⟨0, 1, 2, by decide, by decide⟩ =
      [.quad 0 1 2 3, .quad 2 1 0 3, .quad 0 1 2 4, .quad 2 1 0 4, .cubic 0 1 2 3 4] := by
  simpa using algCrossRatios_five_eq ⟨0, 1, 2, by decide, by decide⟩ 3 4 1 1 (by decide)

private theorem algCrossRatios_master5_124 :
    algCrossRatios 5 ⟨0, 1, 3, by decide, by decide⟩ =
      [.quad 3 0 1 2, .quad 1 0 3 2, .quad 0 1 3 4, .quad 3 1 0 4, .quad 0 1 2 4] := by
  simpa using algCrossRatios_five_eq ⟨0, 1, 3, by decide, by decide⟩ 2 4 0 1 (by decide)

private def c5_123_0 : Fin 5 → ℤ := mkFin5 1 0 1 0 1
private def c5_123_1 : Fin 5 → ℤ := mkFin5 0 1 0 1 1
private def c5_123_2 : Fin 5 → ℤ := mkFin5 (-1) (-1) (-1) (-1) (-1)
private theorem c5_123_0_def : c5_123_0 = mkFin5 1 0 1 0 1 := rfl
private theorem c5_123_1_def : c5_123_1 = mkFin5 0 1 0 1 1 := rfl
private theorem c5_123_2_def : c5_123_2 = mkFin5 (-1) (-1) (-1) (-1) (-1) := rfl

private theorem sum_c5_123 (m : Fin 5 → ℕ) :
    (∑ p : Fin 5, c5_123_0 p * (m p : ℤ)) = (m 0 : ℤ) + m 2 + m 4 ∧
    (∑ p : Fin 5, c5_123_1 p * (m p : ℤ)) = (m 1 : ℤ) + m 3 + m 4 ∧
    (∑ p : Fin 5, c5_123_2 p * (m p : ℤ)) = -(m 0 : ℤ) - m 1 - m 2 - m 3 - m 4 := by
  simp_rw [c5_123_0_def, c5_123_1_def, c5_123_2_def, sum_mkFin5_int]
  exact ⟨by ring, by ring, by ring⟩

private def c5_124_0 : Fin 5 → ℤ := mkFin5 0 1 0 1 1
private def c5_124_1 : Fin 5 → ℤ := mkFin5 (-1) (-1) 1 0 0
private def c5_124_2 : Fin 5 → ℤ := mkFin5 1 0 (-1) (-1) 0
private theorem c5_124_0_def : c5_124_0 = mkFin5 0 1 0 1 1 := rfl
private theorem c5_124_1_def : c5_124_1 = mkFin5 (-1) (-1) 1 0 0 := rfl
private theorem c5_124_2_def : c5_124_2 = mkFin5 1 0 (-1) (-1) 0 := rfl

private theorem sum_c5_124 (m : Fin 5 → ℕ) :
    (∑ p : Fin 5, c5_124_0 p * (m p : ℤ)) = (m 1 : ℤ) + m 3 + m 4 ∧
    (∑ p : Fin 5, c5_124_1 p * (m p : ℤ)) = (m 2 : ℤ) - m 0 - m 1 ∧
    (∑ p : Fin 5, c5_124_2 p * (m p : ℤ)) = (m 0 : ℤ) - m 2 - m 3 := by
  simp_rw [c5_124_0_def, c5_124_1_def, c5_124_2_def, sum_mkFin5_int]
  exact ⟨by ring, by ring, by ring⟩

/-! ### 1. Orbit $\{\mathbb{Z}_5 \circ \langle 123 \rangle\}$ (`Arxiv_1.tex:2270–2385`) -/

section PentagonOrbit123

/-- Paper-to-algorithm cross-ratio index equivalence for $\langle 234 \rangle$. -/
def paperToAlg_pentagon_234 :
    Fin 5 ≃ Fin (algCrossRatios 5 ⟨1, 2, 3, by decide, by decide⟩).length :=
  ((Equiv.swap (0 : Fin 5) 2).trans (Equiv.swap 1 3)).trans
    (finCongr (by rw [length_algCrossRatios]))

/-- Unfolding identity for `paperToAlg_pentagon_234`. -/
theorem paperToAlg_pentagon_234_def :
    paperToAlg_pentagon_234 =
      ((Equiv.swap (0 : Fin 5) 2).trans (Equiv.swap 1 3)).trans
        (finCongr (by rw [length_algCrossRatios])) := by with_unfolding_all rfl

private theorem val_paperToAlg_pentagon_234 (p : Fin 5) :
    (paperToAlg_pentagon_234 p : ℕ) = (perm5_234 p : ℕ) := by
  rw [paperToAlg_pentagon_234_def]
  change (Equiv.swap (1 : Fin 5) 3 (Equiv.swap (0 : Fin 5) 2 p) : ℕ) = (perm5_234 p : ℕ)
  revert p; decide

/-- Explicit leg-factor formula for $\langle 234 \rangle$ (`\eqref{V5_234}`). -/
theorem legFactor_pentagon_234 (D : ℕ) (a : Fin 5 → ℝ)
    (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    legFactor ⟨1, 2, 3, by decide, by decide⟩ a x =
      (sqDist x 1 2) ^ cycIntervalDualSum (D : ℝ) a 1 2 *
        (sqDist x 2 3) ^ cycIntervalDualSum (D : ℝ) a 2 3 *
        (sqDist x 3 1) ^ cycIntervalDualSum (D : ℝ) a 3 1 *
        (sqDist x 2 4) ^ (-a 4) * (sqDist x 0 2) ^ (-a 0) := by
  rw [legFactor_five_eq _ a x ∅ {4, 0} ∅ (by decide) (by decide) (by decide),
    Finset.prod_empty, Finset.prod_pair (by decide), sqDist_comm x 2 0]; ring

private theorem algCrossRatios_pentagon_234 :
    algCrossRatios 5 ⟨1, 2, 3, by decide, by decide⟩ =
      [.quad 1 2 3 0, .quad 3 2 1 0, .quad 1 2 3 4, .quad 3 2 1 4, .cubic 1 2 3 0 4] := by
  simpa using algCrossRatios_five_eq ⟨1, 2, 3, by decide, by decide⟩ 0 4 1 1 (by decide)

/-- Explicit five cross-ratios and $\langle 123 \rangle$ shift for $\langle 234 \rangle$
(`\eqref{cross_5_234}`). -/
theorem crossRatios_pentagon_234 {D : ℕ} (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec ⟨1, 2, 3, by decide, by decide⟩ x (paperToAlg_pentagon_234 0) =
        (sqDist x 1 2 * sqDist x 3 4) / (sqDist x 1 3 * sqDist x 2 4) ∧
      polygonalCrossRatioVec ⟨1, 2, 3, by decide, by decide⟩ x (paperToAlg_pentagon_234 1) =
        (sqDist x 2 3 * sqDist x 1 4) / (sqDist x 1 3 * sqDist x 2 4) ∧
      polygonalCrossRatioVec ⟨1, 2, 3, by decide, by decide⟩ x (paperToAlg_pentagon_234 2) =
        (sqDist x 1 2 * sqDist x 0 3) / (sqDist x 1 3 * sqDist x 0 2) ∧
      polygonalCrossRatioVec ⟨1, 2, 3, by decide, by decide⟩ x (paperToAlg_pentagon_234 3) =
        (sqDist x 2 3 * sqDist x 0 1) / (sqDist x 1 3 * sqDist x 0 2) ∧
      polygonalCrossRatioVec ⟨1, 2, 3, by decide, by decide⟩ x (paperToAlg_pentagon_234 4) =
        (sqDist x 1 2 * sqDist x 2 3 * sqDist x 0 4) /
          (sqDist x 1 3 * sqDist x 2 4 * sqDist x 0 2) ∧
      (∀ p : Fin 5, polygonalCrossRatioVec ⟨1, 2, 3, by decide, by decide⟩ x
          (paperToAlg_pentagon_234 p) =
        polygonalCrossRatioVec ⟨0, 1, 2, by decide, by decide⟩
          (permConfig (cycShift 5 ^ 1) x) (finCongr (by rw [length_algCrossRatios]) p)) :=
  let ht := algCrossRatios_pentagon_234; let he := val_paperToAlg_pentagon_234
  ⟨cq5 ht he 0 (by decide), cq5 ht he 1 (by decide), cq5 ht he 2 (by decide),
    cq5 ht he 3 (by decide), cc5 ht he 4 (by decide),
    cs5 ht algCrossRatios_master5_123 he (he_id5 _) 1 (by decide)⟩

/-- Explicit 5-fold polygonal series for $\langle 234 \rangle$ (`\eqref{H5_234}`). -/
theorem polygonalFunction_pentagon_234 (D : ℝ) (a : Fin 5 → ℝ) (y : Fin 5 → ℝ) :
    polygonalFunction D ⟨1, 2, 3, by decide, by decide⟩ a
        (y ∘ (paperToAlg_pentagon_234).symm) =
      ∑' m : Fin 5 → ℕ,
        (∏ l : Fin 5, y l ^ m l / (m l).factorial) *
          (((-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3) *
              (ascPochhammer ℝ (m 0 + m 1 + m 4)).eval (a 4) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4)).eval (a 0)) /
            (intPochhammer (1 + cycIntervalDualSum D a 1 2) ((m 0 : ℤ) + m 2 + m 4) *
              intPochhammer (1 + cycIntervalDualSum D a 2 3) ((m 1 : ℤ) + m 3 + m 4) *
              intPochhammer (1 + cycIntervalDualSum D a 3 1)
                (-(m 0 : ℤ) - m 1 - m 2 - m 3 - m 4))) :=
  polygonalFunction_five_eq algCrossRatios_pentagon_234 val_paperToAlg_pentagon_234 4 0
    c5_123_0 c5_123_1 c5_123_2 (by decide) sum_c5_123

/-- Paper-to-algorithm cross-ratio index equivalence for $\langle 345 \rangle$. -/
def paperToAlg_pentagon_345 :
    Fin 5 ≃ Fin (algCrossRatios 5 ⟨2, 3, 4, by decide, by decide⟩).length :=
  finCongr (by rw [length_algCrossRatios])

/-- Unfolding identity for `paperToAlg_pentagon_345`. -/
theorem paperToAlg_pentagon_345_def :
    paperToAlg_pentagon_345 = finCongr (by rw [length_algCrossRatios]) := by with_unfolding_all rfl

private theorem val_paperToAlg_pentagon_345 (p : Fin 5) :
    (paperToAlg_pentagon_345 p : ℕ) = (id p : ℕ) := by
  rw [paperToAlg_pentagon_345_def]; rfl

/-- Explicit leg-factor formula for $\langle 345 \rangle$ (`\eqref{V5_345}`). -/
theorem legFactor_pentagon_345 (D : ℕ) (a : Fin 5 → ℝ)
    (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    legFactor ⟨2, 3, 4, by decide, by decide⟩ a x =
      (sqDist x 2 3) ^ cycIntervalDualSum (D : ℝ) a 2 3 *
        (sqDist x 3 4) ^ cycIntervalDualSum (D : ℝ) a 3 4 *
        (sqDist x 4 2) ^ cycIntervalDualSum (D : ℝ) a 4 2 *
        (sqDist x 0 3) ^ (-a 0) * (sqDist x 1 3) ^ (-a 1) := by
  rw [legFactor_five_eq _ a x ∅ {0, 1} ∅ (by decide) (by decide) (by decide),
    Finset.prod_empty, Finset.prod_pair (by decide), sqDist_comm x 3 0, sqDist_comm x 3 1]; ring

private theorem algCrossRatios_pentagon_345 :
    algCrossRatios 5 ⟨2, 3, 4, by decide, by decide⟩ =
      [.quad 2 3 4 0, .quad 4 3 2 0, .quad 2 3 4 1, .quad 4 3 2 1, .cubic 2 3 4 0 1] := by
  simpa using algCrossRatios_five_eq ⟨2, 3, 4, by decide, by decide⟩ 0 1 1 1 (by decide)

/-- Explicit five cross-ratios and $\langle 123 \rangle$ shift for $\langle 345 \rangle$
(`\eqref{cross_5_345}`). -/
theorem crossRatios_pentagon_345 {D : ℕ} (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec ⟨2, 3, 4, by decide, by decide⟩ x (paperToAlg_pentagon_345 0) =
        (sqDist x 2 3 * sqDist x 0 4) / (sqDist x 2 4 * sqDist x 0 3) ∧
      polygonalCrossRatioVec ⟨2, 3, 4, by decide, by decide⟩ x (paperToAlg_pentagon_345 1) =
        (sqDist x 3 4 * sqDist x 0 2) / (sqDist x 2 4 * sqDist x 0 3) ∧
      polygonalCrossRatioVec ⟨2, 3, 4, by decide, by decide⟩ x (paperToAlg_pentagon_345 2) =
        (sqDist x 2 3 * sqDist x 1 4) / (sqDist x 2 4 * sqDist x 1 3) ∧
      polygonalCrossRatioVec ⟨2, 3, 4, by decide, by decide⟩ x (paperToAlg_pentagon_345 3) =
        (sqDist x 3 4 * sqDist x 1 2) / (sqDist x 2 4 * sqDist x 1 3) ∧
      polygonalCrossRatioVec ⟨2, 3, 4, by decide, by decide⟩ x (paperToAlg_pentagon_345 4) =
        (sqDist x 2 3 * sqDist x 3 4 * sqDist x 0 1) /
          (sqDist x 2 4 * sqDist x 0 3 * sqDist x 1 3) ∧
      (∀ p : Fin 5, polygonalCrossRatioVec ⟨2, 3, 4, by decide, by decide⟩ x
          (paperToAlg_pentagon_345 p) =
        polygonalCrossRatioVec ⟨0, 1, 2, by decide, by decide⟩
          (permConfig (cycShift 5 ^ 2) x) (finCongr (by rw [length_algCrossRatios]) p)) :=
  let ht := algCrossRatios_pentagon_345; let he := val_paperToAlg_pentagon_345
  ⟨cq5 ht he 0 (by decide), cq5 ht he 1 (by decide), cq5 ht he 2 (by decide),
    cq5 ht he 3 (by decide), cc5 ht he 4 (by decide),
    cs5 ht algCrossRatios_master5_123 he (he_id5 _) 2 (by decide)⟩

/-- Explicit 5-fold polygonal series for $\langle 345 \rangle$ (`\eqref{H5_345}`). -/
theorem polygonalFunction_pentagon_345 (D : ℝ) (a : Fin 5 → ℝ) (y : Fin 5 → ℝ) :
    polygonalFunction D ⟨2, 3, 4, by decide, by decide⟩ a
        (y ∘ (paperToAlg_pentagon_345).symm) =
      ∑' m : Fin 5 → ℕ,
        (∏ l : Fin 5, y l ^ m l / (m l).factorial) *
          (((-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3) *
              (ascPochhammer ℝ (m 0 + m 1 + m 4)).eval (a 0) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4)).eval (a 1)) /
            (intPochhammer (1 + cycIntervalDualSum D a 2 3) ((m 0 : ℤ) + m 2 + m 4) *
              intPochhammer (1 + cycIntervalDualSum D a 3 4) ((m 1 : ℤ) + m 3 + m 4) *
              intPochhammer (1 + cycIntervalDualSum D a 4 2)
                (-(m 0 : ℤ) - m 1 - m 2 - m 3 - m 4))) :=
  polygonalFunction_five_eq algCrossRatios_pentagon_345 val_paperToAlg_pentagon_345 0 1
    c5_123_0 c5_123_1 c5_123_2 (by decide) sum_c5_123

/-- Paper-to-algorithm cross-ratio index equivalence for $\langle 145 \rangle$. -/
def paperToAlg_pentagon_145 :
    Fin 5 ≃ Fin (algCrossRatios 5 ⟨0, 3, 4, by decide, by decide⟩).length :=
  finCongr (by rw [length_algCrossRatios])

/-- Unfolding identity for `paperToAlg_pentagon_145`. -/
theorem paperToAlg_pentagon_145_def :
    paperToAlg_pentagon_145 = finCongr (by rw [length_algCrossRatios]) := by with_unfolding_all rfl

private theorem val_paperToAlg_pentagon_145 (p : Fin 5) :
    (paperToAlg_pentagon_145 p : ℕ) = (id p : ℕ) := by
  rw [paperToAlg_pentagon_145_def]; rfl

/-- Explicit leg-factor formula for $\langle 145 \rangle$ (`\eqref{V5_145}`). -/
theorem legFactor_pentagon_145 (D : ℕ) (a : Fin 5 → ℝ)
    (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    legFactor ⟨0, 3, 4, by decide, by decide⟩ a x =
      (sqDist x 3 4) ^ cycIntervalDualSum (D : ℝ) a 3 4 *
        (sqDist x 4 0) ^ cycIntervalDualSum (D : ℝ) a 4 0 *
        (sqDist x 0 3) ^ cycIntervalDualSum (D : ℝ) a 0 3 *
        (sqDist x 1 4) ^ (-a 1) * (sqDist x 2 4) ^ (-a 2) := by
  rw [legFactor_five_eq _ a x ∅ ∅ {1, 2} (by decide) (by decide) (by decide),
    Finset.prod_empty, Finset.prod_pair (by decide), sqDist_comm x 4 1, sqDist_comm x 4 2]; ring

private theorem algCrossRatios_pentagon_145 :
    algCrossRatios 5 ⟨0, 3, 4, by decide, by decide⟩ =
      [.quad 3 4 0 1, .quad 0 4 3 1, .quad 3 4 0 2, .quad 0 4 3 2, .cubic 3 4 0 1 2] := by
  simpa using algCrossRatios_five_eq ⟨0, 3, 4, by decide, by decide⟩ 1 2 2 2 (by decide)

/-- Explicit five cross-ratios and $\langle 123 \rangle$ shift for $\langle 145 \rangle$
(`\eqref{cross_5_145}`). -/
theorem crossRatios_pentagon_145 {D : ℕ} (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec ⟨0, 3, 4, by decide, by decide⟩ x (paperToAlg_pentagon_145 0) =
        (sqDist x 3 4 * sqDist x 0 1) / (sqDist x 0 3 * sqDist x 1 4) ∧
      polygonalCrossRatioVec ⟨0, 3, 4, by decide, by decide⟩ x (paperToAlg_pentagon_145 1) =
        (sqDist x 0 4 * sqDist x 1 3) / (sqDist x 0 3 * sqDist x 1 4) ∧
      polygonalCrossRatioVec ⟨0, 3, 4, by decide, by decide⟩ x (paperToAlg_pentagon_145 2) =
        (sqDist x 3 4 * sqDist x 0 2) / (sqDist x 0 3 * sqDist x 2 4) ∧
      polygonalCrossRatioVec ⟨0, 3, 4, by decide, by decide⟩ x (paperToAlg_pentagon_145 3) =
        (sqDist x 0 4 * sqDist x 2 3) / (sqDist x 0 3 * sqDist x 2 4) ∧
      polygonalCrossRatioVec ⟨0, 3, 4, by decide, by decide⟩ x (paperToAlg_pentagon_145 4) =
        (sqDist x 3 4 * sqDist x 0 4 * sqDist x 1 2) /
          (sqDist x 0 3 * sqDist x 1 4 * sqDist x 2 4) ∧
      (∀ p : Fin 5, polygonalCrossRatioVec ⟨0, 3, 4, by decide, by decide⟩ x
          (paperToAlg_pentagon_145 p) =
        polygonalCrossRatioVec ⟨0, 1, 2, by decide, by decide⟩
          (permConfig (cycShift 5 ^ 3) x) (finCongr (by rw [length_algCrossRatios]) p)) :=
  let ht := algCrossRatios_pentagon_145; let he := val_paperToAlg_pentagon_145
  ⟨cq5 ht he 0 (by decide), cq5 ht he 1 (by decide), cq5 ht he 2 (by decide),
    cq5 ht he 3 (by decide), cc5 ht he 4 (by decide),
    cs5 ht algCrossRatios_master5_123 he (he_id5 _) 3 (by decide)⟩

/-- Explicit 5-fold polygonal series for $\langle 145 \rangle$ (`\eqref{H5_145}`). -/
theorem polygonalFunction_pentagon_145 (D : ℝ) (a : Fin 5 → ℝ) (y : Fin 5 → ℝ) :
    polygonalFunction D ⟨0, 3, 4, by decide, by decide⟩ a
        (y ∘ (paperToAlg_pentagon_145).symm) =
      ∑' m : Fin 5 → ℕ,
        (∏ l : Fin 5, y l ^ m l / (m l).factorial) *
          (((-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3) *
              (ascPochhammer ℝ (m 0 + m 1 + m 4)).eval (a 1) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4)).eval (a 2)) /
            (intPochhammer (1 + cycIntervalDualSum D a 3 4) ((m 0 : ℤ) + m 2 + m 4) *
              intPochhammer (1 + cycIntervalDualSum D a 4 0) ((m 1 : ℤ) + m 3 + m 4) *
              intPochhammer (1 + cycIntervalDualSum D a 0 3)
                (-(m 0 : ℤ) - m 1 - m 2 - m 3 - m 4))) :=
  (polygonalFunction_five_eq algCrossRatios_pentagon_145 val_paperToAlg_pentagon_145 1 2
    c5_123_2 c5_123_0 c5_123_1 (by decide)
    fun m ↦ ⟨(sum_c5_123 m).2.2, (sum_c5_123 m).1, (sum_c5_123 m).2.1⟩).trans
    (tsum_congr fun _ ↦ by ring)

/-- Paper-to-algorithm cross-ratio index equivalence for $\langle 125 \rangle$. -/
def paperToAlg_pentagon_125 :
    Fin 5 ≃ Fin (algCrossRatios 5 ⟨0, 1, 4, by decide, by decide⟩).length :=
  finCongr (by rw [length_algCrossRatios])

/-- Unfolding identity for `paperToAlg_pentagon_125`. -/
theorem paperToAlg_pentagon_125_def :
    paperToAlg_pentagon_125 = finCongr (by rw [length_algCrossRatios]) := by with_unfolding_all rfl

private theorem val_paperToAlg_pentagon_125 (p : Fin 5) :
    (paperToAlg_pentagon_125 p : ℕ) = (id p : ℕ) := by
  rw [paperToAlg_pentagon_125_def]; rfl

/-- Explicit leg-factor formula for $\langle 125 \rangle$ (`\eqref{V5_125}`). -/
theorem legFactor_pentagon_125 (D : ℕ) (a : Fin 5 → ℝ)
    (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    legFactor ⟨0, 1, 4, by decide, by decide⟩ a x =
      (sqDist x 4 0) ^ cycIntervalDualSum (D : ℝ) a 4 0 *
        (sqDist x 0 1) ^ cycIntervalDualSum (D : ℝ) a 0 1 *
        (sqDist x 1 4) ^ cycIntervalDualSum (D : ℝ) a 1 4 *
        (sqDist x 0 2) ^ (-a 2) * (sqDist x 0 3) ^ (-a 3) := by
  rw [legFactor_five_eq _ a x {2, 3} ∅ ∅ (by decide) (by decide) (by decide),
    Finset.prod_empty, Finset.prod_pair (by decide)]; ring

private theorem algCrossRatios_pentagon_125 :
    algCrossRatios 5 ⟨0, 1, 4, by decide, by decide⟩ =
      [.quad 4 0 1 2, .quad 1 0 4 2, .quad 4 0 1 3, .quad 1 0 4 3, .cubic 4 0 1 2 3] := by
  simpa using algCrossRatios_five_eq ⟨0, 1, 4, by decide, by decide⟩ 2 3 0 0 (by decide)

/-- Explicit five cross-ratios and $\langle 123 \rangle$ shift for $\langle 125 \rangle$
(`\eqref{cross_5_125}`). -/
theorem crossRatios_pentagon_125 {D : ℕ} (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec ⟨0, 1, 4, by decide, by decide⟩ x (paperToAlg_pentagon_125 0) =
        (sqDist x 0 4 * sqDist x 1 2) / (sqDist x 1 4 * sqDist x 0 2) ∧
      polygonalCrossRatioVec ⟨0, 1, 4, by decide, by decide⟩ x (paperToAlg_pentagon_125 1) =
        (sqDist x 0 1 * sqDist x 2 4) / (sqDist x 1 4 * sqDist x 0 2) ∧
      polygonalCrossRatioVec ⟨0, 1, 4, by decide, by decide⟩ x (paperToAlg_pentagon_125 2) =
        (sqDist x 0 4 * sqDist x 1 3) / (sqDist x 1 4 * sqDist x 0 3) ∧
      polygonalCrossRatioVec ⟨0, 1, 4, by decide, by decide⟩ x (paperToAlg_pentagon_125 3) =
        (sqDist x 0 1 * sqDist x 3 4) / (sqDist x 1 4 * sqDist x 0 3) ∧
      polygonalCrossRatioVec ⟨0, 1, 4, by decide, by decide⟩ x (paperToAlg_pentagon_125 4) =
        (sqDist x 0 4 * sqDist x 0 1 * sqDist x 2 3) /
          (sqDist x 1 4 * sqDist x 0 2 * sqDist x 0 3) ∧
      (∀ p : Fin 5, polygonalCrossRatioVec ⟨0, 1, 4, by decide, by decide⟩ x
          (paperToAlg_pentagon_125 p) =
        polygonalCrossRatioVec ⟨0, 1, 2, by decide, by decide⟩
          (permConfig (cycShift 5 ^ 4) x) (finCongr (by rw [length_algCrossRatios]) p)) :=
  let ht := algCrossRatios_pentagon_125; let he := val_paperToAlg_pentagon_125
  ⟨cq5 ht he 0 (by decide), cq5 ht he 1 (by decide), cq5 ht he 2 (by decide),
    cq5 ht he 3 (by decide), cc5 ht he 4 (by decide),
    cs5 ht algCrossRatios_master5_123 he (he_id5 _) 4 (by decide)⟩

/-- Explicit 5-fold polygonal series for $\langle 125 \rangle$ (`\eqref{H5_125}`). -/
theorem polygonalFunction_pentagon_125 (D : ℝ) (a : Fin 5 → ℝ) (y : Fin 5 → ℝ) :
    polygonalFunction D ⟨0, 1, 4, by decide, by decide⟩ a
        (y ∘ (paperToAlg_pentagon_125).symm) =
      ∑' m : Fin 5 → ℕ,
        (∏ l : Fin 5, y l ^ m l / (m l).factorial) *
          (((-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3) *
              (ascPochhammer ℝ (m 0 + m 1 + m 4)).eval (a 2) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4)).eval (a 3)) /
            (intPochhammer (1 + cycIntervalDualSum D a 4 0) ((m 0 : ℤ) + m 2 + m 4) *
              intPochhammer (1 + cycIntervalDualSum D a 0 1) ((m 1 : ℤ) + m 3 + m 4) *
              intPochhammer (1 + cycIntervalDualSum D a 1 4)
                (-(m 0 : ℤ) - m 1 - m 2 - m 3 - m 4))) :=
  (polygonalFunction_five_eq algCrossRatios_pentagon_125 val_paperToAlg_pentagon_125 2 3
    c5_123_1 c5_123_2 c5_123_0 (by decide)
    fun m ↦ ⟨(sum_c5_123 m).2.1, (sum_c5_123 m).2.2, (sum_c5_123 m).1⟩).trans
    (tsum_congr fun _ ↦ by ring)

end PentagonOrbit123

/-! ### 2. Orbit $\{\mathbb{Z}_5 \circ \langle 124 \rangle\}$ (`Arxiv_1.tex:2389–2511`) -/

section PentagonOrbit124

/-- Paper-to-algorithm cross-ratio index equivalence for $\langle 235 \rangle$. -/
def paperToAlg_pentagon_235 :
    Fin 5 ≃ Fin (algCrossRatios 5 ⟨1, 2, 4, by decide, by decide⟩).length :=
  (((Equiv.swap (0 : Fin 5) 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 0 1)).trans
    (finCongr (by rw [length_algCrossRatios]))

/-- Unfolding identity for `paperToAlg_pentagon_235`. -/
theorem paperToAlg_pentagon_235_def :
    paperToAlg_pentagon_235 =
      (((Equiv.swap (0 : Fin 5) 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 0 1)).trans
        (finCongr (by rw [length_algCrossRatios])) := by with_unfolding_all rfl

private theorem val_paperToAlg_pentagon_235 (p : Fin 5) :
    (paperToAlg_pentagon_235 p : ℕ) = (perm5_235 p : ℕ) := by
  rw [paperToAlg_pentagon_235_def]
  change (Equiv.swap (0 : Fin 5) 1
    (Equiv.swap (1 : Fin 5) 3 (Equiv.swap (0 : Fin 5) 2 p)) : ℕ) = (perm5_235 p : ℕ)
  revert p; decide

/-- Explicit leg-factor formula for $\langle 235 \rangle$ (`\eqref{V5_235}`). -/
theorem legFactor_pentagon_235 (D : ℕ) (a : Fin 5 → ℝ)
    (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    legFactor ⟨1, 2, 4, by decide, by decide⟩ a x =
      (sqDist x 1 2) ^ cycIntervalDualSum (D : ℝ) a 1 2 *
        (sqDist x 2 4) ^ cycIntervalDualSum (D : ℝ) a 2 4 *
        (sqDist x 4 1) ^ cycIntervalDualSum (D : ℝ) a 4 1 *
        (sqDist x 1 3) ^ (-a 3) * (sqDist x 0 2) ^ (-a 0) := by
  rw [legFactor_five_eq _ a x {3} {0} ∅ (by decide) (by decide) (by decide),
    Finset.prod_singleton, Finset.prod_singleton, Finset.prod_empty, sqDist_comm x 2 0]; ring

private theorem algCrossRatios_pentagon_235 :
    algCrossRatios 5 ⟨1, 2, 4, by decide, by decide⟩ =
      [.quad 1 2 4 0, .quad 4 2 1 0, .quad 4 1 2 3, .quad 2 1 4 3, .quad 2 1 0 3] := by
  simpa using algCrossRatios_five_eq ⟨1, 2, 4, by decide, by decide⟩ 0 3 1 0 (by decide)

/-- Explicit five cross-ratios and $\langle 124 \rangle$ shift for $\langle 235 \rangle$
(`\eqref{cross_5_235}`). -/
theorem crossRatios_pentagon_235 {D : ℕ} (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec ⟨1, 2, 4, by decide, by decide⟩ x (paperToAlg_pentagon_235 0) =
        (sqDist x 2 3 * sqDist x 1 4) / (sqDist x 1 3 * sqDist x 2 4) ∧
      polygonalCrossRatioVec ⟨1, 2, 4, by decide, by decide⟩ x (paperToAlg_pentagon_235 1) =
        (sqDist x 1 2 * sqDist x 3 4) / (sqDist x 1 3 * sqDist x 2 4) ∧
      polygonalCrossRatioVec ⟨1, 2, 4, by decide, by decide⟩ x (paperToAlg_pentagon_235 2) =
        (sqDist x 2 4 * sqDist x 0 1) / (sqDist x 1 4 * sqDist x 0 2) ∧
      polygonalCrossRatioVec ⟨1, 2, 4, by decide, by decide⟩ x (paperToAlg_pentagon_235 3) =
        (sqDist x 1 2 * sqDist x 0 4) / (sqDist x 1 4 * sqDist x 0 2) ∧
      polygonalCrossRatioVec ⟨1, 2, 4, by decide, by decide⟩ x (paperToAlg_pentagon_235 4) =
        (sqDist x 1 2 * sqDist x 0 3) / (sqDist x 1 3 * sqDist x 0 2) ∧
      (∀ p : Fin 5, polygonalCrossRatioVec ⟨1, 2, 4, by decide, by decide⟩ x
          (paperToAlg_pentagon_235 p) =
        polygonalCrossRatioVec ⟨0, 1, 3, by decide, by decide⟩ (permConfig (cycShift 5 ^ 1) x)
          (finCongr (by rw [length_algCrossRatios]) (Equiv.swap (2 : Fin 5) 3 p))) :=
  let ht := algCrossRatios_pentagon_235; let he := val_paperToAlg_pentagon_235
  ⟨cq5 ht he 0 (by decide), cq5 ht he 1 (by decide), cq5 ht he 2 (by decide),
    cq5 ht he 3 (by decide), cq5 ht he 4 (by decide),
    cs5 ht algCrossRatios_master5_124 he (he_swap23_5 _) 1 (by decide)⟩

/-- Explicit 5-fold polygonal series for $\langle 235 \rangle$ (`\eqref{H5_235}`). -/
theorem polygonalFunction_pentagon_235 (D : ℝ) (a : Fin 5 → ℝ) (y : Fin 5 → ℝ) :
    polygonalFunction D ⟨1, 2, 4, by decide, by decide⟩ a
        (y ∘ (paperToAlg_pentagon_235).symm) =
      ∑' m : Fin 5 → ℕ,
        (∏ l : Fin 5, y l ^ m l / (m l).factorial) *
          (((-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3) *
              (ascPochhammer ℝ (m 0 + m 1 + m 4)).eval (a 3) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4)).eval (a 0)) /
            (intPochhammer (1 + cycIntervalDualSum D a 1 2) ((m 1 : ℤ) + m 3 + m 4) *
              intPochhammer (1 + cycIntervalDualSum D a 2 4) ((m 2 : ℤ) - m 0 - m 1) *
              intPochhammer (1 + cycIntervalDualSum D a 4 1) ((m 0 : ℤ) - m 2 - m 3))) :=
  polygonalFunction_five_eq algCrossRatios_pentagon_235 val_paperToAlg_pentagon_235 3 0
    c5_124_0 c5_124_1 c5_124_2 (by decide) sum_c5_124

/-- Paper-to-algorithm cross-ratio index equivalence for $\langle 134 \rangle$. -/
def paperToAlg_pentagon_134 :
    Fin 5 ≃ Fin (algCrossRatios 5 ⟨0, 2, 3, by decide, by decide⟩).length :=
  (((Equiv.swap (0 : Fin 5) 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 0 1)).trans
    (finCongr (by rw [length_algCrossRatios]))

/-- Unfolding identity for `paperToAlg_pentagon_134`. -/
theorem paperToAlg_pentagon_134_def :
    paperToAlg_pentagon_134 =
      (((Equiv.swap (0 : Fin 5) 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 0 1)).trans
        (finCongr (by rw [length_algCrossRatios])) := by with_unfolding_all rfl

private theorem val_paperToAlg_pentagon_134 (p : Fin 5) :
    (paperToAlg_pentagon_134 p : ℕ) = (perm5_235 p : ℕ) := by
  rw [paperToAlg_pentagon_134_def]
  change (Equiv.swap (0 : Fin 5) 1
    (Equiv.swap (1 : Fin 5) 3 (Equiv.swap (0 : Fin 5) 2 p)) : ℕ) = (perm5_235 p : ℕ)
  revert p; decide

/-- Explicit leg-factor formula for $\langle 134 \rangle$ (`\eqref{V5_134}`). -/
theorem legFactor_pentagon_134 (D : ℕ) (a : Fin 5 → ℝ)
    (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    legFactor ⟨0, 2, 3, by decide, by decide⟩ a x =
      (sqDist x 2 3) ^ cycIntervalDualSum (D : ℝ) a 2 3 *
        (sqDist x 3 0) ^ cycIntervalDualSum (D : ℝ) a 3 0 *
        (sqDist x 0 2) ^ cycIntervalDualSum (D : ℝ) a 0 2 *
        (sqDist x 2 4) ^ (-a 4) * (sqDist x 1 3) ^ (-a 1) := by
  rw [legFactor_five_eq _ a x ∅ {4} {1} (by decide) (by decide) (by decide),
    Finset.prod_empty, Finset.prod_singleton, Finset.prod_singleton, sqDist_comm x 3 1]; ring

private theorem algCrossRatios_pentagon_134 :
    algCrossRatios 5 ⟨0, 2, 3, by decide, by decide⟩ =
      [.quad 2 3 0 1, .quad 0 3 2 1, .quad 0 2 3 4, .quad 3 2 0 4, .quad 3 2 1 4] := by
  simpa using algCrossRatios_five_eq ⟨0, 2, 3, by decide, by decide⟩ 1 4 2 1 (by decide)

/-- Explicit five cross-ratios and $\langle 124 \rangle$ shift for $\langle 134 \rangle$
(`\eqref{cross_5_134}`). -/
theorem crossRatios_pentagon_134 {D : ℕ} (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec ⟨0, 2, 3, by decide, by decide⟩ x (paperToAlg_pentagon_134 0) =
        (sqDist x 3 4 * sqDist x 0 2) / (sqDist x 2 4 * sqDist x 0 3) ∧
      polygonalCrossRatioVec ⟨0, 2, 3, by decide, by decide⟩ x (paperToAlg_pentagon_134 1) =
        (sqDist x 2 3 * sqDist x 0 4) / (sqDist x 2 4 * sqDist x 0 3) ∧
      polygonalCrossRatioVec ⟨0, 2, 3, by decide, by decide⟩ x (paperToAlg_pentagon_134 2) =
        (sqDist x 0 3 * sqDist x 1 2) / (sqDist x 0 2 * sqDist x 1 3) ∧
      polygonalCrossRatioVec ⟨0, 2, 3, by decide, by decide⟩ x (paperToAlg_pentagon_134 3) =
        (sqDist x 2 3 * sqDist x 0 1) / (sqDist x 0 2 * sqDist x 1 3) ∧
      polygonalCrossRatioVec ⟨0, 2, 3, by decide, by decide⟩ x (paperToAlg_pentagon_134 4) =
        (sqDist x 2 3 * sqDist x 1 4) / (sqDist x 2 4 * sqDist x 1 3) ∧
      (∀ p : Fin 5, polygonalCrossRatioVec ⟨0, 2, 3, by decide, by decide⟩ x
          (paperToAlg_pentagon_134 p) =
        polygonalCrossRatioVec ⟨0, 1, 3, by decide, by decide⟩ (permConfig (cycShift 5 ^ 2) x)
          (finCongr (by rw [length_algCrossRatios]) (Equiv.swap (2 : Fin 5) 3 p))) :=
  let ht := algCrossRatios_pentagon_134; let he := val_paperToAlg_pentagon_134
  ⟨cq5 ht he 0 (by decide), cq5 ht he 1 (by decide), cq5 ht he 2 (by decide),
    cq5 ht he 3 (by decide), cq5 ht he 4 (by decide),
    cs5 ht algCrossRatios_master5_124 he (he_swap23_5 _) 2 (by decide)⟩

/-- Explicit 5-fold polygonal series for $\langle 134 \rangle$ (`\eqref{H5_134}`). -/
theorem polygonalFunction_pentagon_134 (D : ℝ) (a : Fin 5 → ℝ) (y : Fin 5 → ℝ) :
    polygonalFunction D ⟨0, 2, 3, by decide, by decide⟩ a
        (y ∘ (paperToAlg_pentagon_134).symm) =
      ∑' m : Fin 5 → ℕ,
        (∏ l : Fin 5, y l ^ m l / (m l).factorial) *
          (((-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3) *
              (ascPochhammer ℝ (m 0 + m 1 + m 4)).eval (a 4) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4)).eval (a 1)) /
            (intPochhammer (1 + cycIntervalDualSum D a 2 3) ((m 1 : ℤ) + m 3 + m 4) *
              intPochhammer (1 + cycIntervalDualSum D a 3 0) ((m 2 : ℤ) - m 0 - m 1) *
              intPochhammer (1 + cycIntervalDualSum D a 0 2) ((m 0 : ℤ) - m 2 - m 3))) :=
  (polygonalFunction_five_eq algCrossRatios_pentagon_134 val_paperToAlg_pentagon_134 4 1
    c5_124_2 c5_124_0 c5_124_1 (by decide)
    fun m ↦ ⟨(sum_c5_124 m).2.2, (sum_c5_124 m).1, (sum_c5_124 m).2.1⟩).trans
    (tsum_congr fun _ ↦ by ring)

/-- Paper-to-algorithm cross-ratio index equivalence for $\langle 245 \rangle$. -/
def paperToAlg_pentagon_245 :
    Fin 5 ≃ Fin (algCrossRatios 5 ⟨1, 3, 4, by decide, by decide⟩).length :=
  (Equiv.swap (2 : Fin 5) 3).trans (finCongr (by rw [length_algCrossRatios]))

/-- Unfolding identity for `paperToAlg_pentagon_245`. -/
theorem paperToAlg_pentagon_245_def :
    paperToAlg_pentagon_245 =
      (Equiv.swap (2 : Fin 5) 3).trans (finCongr (by rw [length_algCrossRatios])) := by
  with_unfolding_all rfl

private theorem val_paperToAlg_pentagon_245 (p : Fin 5) :
    (paperToAlg_pentagon_245 p : ℕ) = (perm5_swap23 p : ℕ) := by
  rw [paperToAlg_pentagon_245_def]
  change (Equiv.swap (2 : Fin 5) 3 p : ℕ) = (perm5_swap23 p : ℕ); revert p; decide

/-- Explicit leg-factor formula for $\langle 245 \rangle$ (`\eqref{V5_245}`). -/
theorem legFactor_pentagon_245 (D : ℕ) (a : Fin 5 → ℝ)
    (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    legFactor ⟨1, 3, 4, by decide, by decide⟩ a x =
      (sqDist x 3 4) ^ cycIntervalDualSum (D : ℝ) a 3 4 *
        (sqDist x 4 1) ^ cycIntervalDualSum (D : ℝ) a 4 1 *
        (sqDist x 1 3) ^ cycIntervalDualSum (D : ℝ) a 1 3 *
        (sqDist x 0 3) ^ (-a 0) * (sqDist x 2 4) ^ (-a 2) := by
  rw [legFactor_five_eq _ a x ∅ {0} {2} (by decide) (by decide) (by decide),
    Finset.prod_empty, Finset.prod_singleton, Finset.prod_singleton,
    sqDist_comm x 3 0, sqDist_comm x 4 2]; ring

private theorem algCrossRatios_pentagon_245 :
    algCrossRatios 5 ⟨1, 3, 4, by decide, by decide⟩ =
      [.quad 1 3 4 0, .quad 4 3 1 0, .quad 3 4 1 2, .quad 1 4 3 2, .quad 3 4 0 2] := by
  simpa using algCrossRatios_five_eq ⟨1, 3, 4, by decide, by decide⟩ 0 2 1 2 (by decide)

/-- Explicit five cross-ratios and $\langle 124 \rangle$ shift for $\langle 245 \rangle$
(`\eqref{cross_5_245}`). -/
theorem crossRatios_pentagon_245 {D : ℕ} (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec ⟨1, 3, 4, by decide, by decide⟩ x (paperToAlg_pentagon_245 0) =
        (sqDist x 0 4 * sqDist x 1 3) / (sqDist x 0 3 * sqDist x 1 4) ∧
      polygonalCrossRatioVec ⟨1, 3, 4, by decide, by decide⟩ x (paperToAlg_pentagon_245 1) =
        (sqDist x 3 4 * sqDist x 0 1) / (sqDist x 0 3 * sqDist x 1 4) ∧
      polygonalCrossRatioVec ⟨1, 3, 4, by decide, by decide⟩ x (paperToAlg_pentagon_245 2) =
        (sqDist x 1 4 * sqDist x 2 3) / (sqDist x 1 3 * sqDist x 2 4) ∧
      polygonalCrossRatioVec ⟨1, 3, 4, by decide, by decide⟩ x (paperToAlg_pentagon_245 3) =
        (sqDist x 3 4 * sqDist x 1 2) / (sqDist x 1 3 * sqDist x 2 4) ∧
      polygonalCrossRatioVec ⟨1, 3, 4, by decide, by decide⟩ x (paperToAlg_pentagon_245 4) =
        (sqDist x 3 4 * sqDist x 0 2) / (sqDist x 0 3 * sqDist x 2 4) ∧
      (∀ p : Fin 5, polygonalCrossRatioVec ⟨1, 3, 4, by decide, by decide⟩ x
          (paperToAlg_pentagon_245 p) =
        polygonalCrossRatioVec ⟨0, 1, 3, by decide, by decide⟩ (permConfig (cycShift 5 ^ 3) x)
          (finCongr (by rw [length_algCrossRatios]) (Equiv.swap (2 : Fin 5) 3 p))) :=
  let ht := algCrossRatios_pentagon_245; let he := val_paperToAlg_pentagon_245
  ⟨cq5 ht he 0 (by decide), cq5 ht he 1 (by decide), cq5 ht he 2 (by decide),
    cq5 ht he 3 (by decide), cq5 ht he 4 (by decide),
    cs5 ht algCrossRatios_master5_124 he (he_swap23_5 _) 3 (by decide)⟩

/-- Explicit 5-fold polygonal series for $\langle 245 \rangle$ (`\eqref{H5_245}`). -/
theorem polygonalFunction_pentagon_245 (D : ℝ) (a : Fin 5 → ℝ) (y : Fin 5 → ℝ) :
    polygonalFunction D ⟨1, 3, 4, by decide, by decide⟩ a
        (y ∘ (paperToAlg_pentagon_245).symm) =
      ∑' m : Fin 5 → ℕ,
        (∏ l : Fin 5, y l ^ m l / (m l).factorial) *
          (((-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3) *
              (ascPochhammer ℝ (m 0 + m 1 + m 4)).eval (a 0) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4)).eval (a 2)) /
            (intPochhammer (1 + cycIntervalDualSum D a 3 4) ((m 1 : ℤ) + m 3 + m 4) *
              intPochhammer (1 + cycIntervalDualSum D a 4 1) ((m 2 : ℤ) - m 0 - m 1) *
              intPochhammer (1 + cycIntervalDualSum D a 1 3) ((m 0 : ℤ) - m 2 - m 3))) :=
  (polygonalFunction_five_eq algCrossRatios_pentagon_245 val_paperToAlg_pentagon_245 0 2
    c5_124_2 c5_124_0 c5_124_1 (by decide)
    fun m ↦ ⟨(sum_c5_124 m).2.2, (sum_c5_124 m).1, (sum_c5_124 m).2.1⟩).trans
    (tsum_congr fun _ ↦ by ring)

/-- Paper-to-algorithm cross-ratio index equivalence for $\langle 135 \rangle$. -/
def paperToAlg_pentagon_135 :
    Fin 5 ≃ Fin (algCrossRatios 5 ⟨0, 2, 4, by decide, by decide⟩).length :=
  (Equiv.swap (2 : Fin 5) 3).trans (finCongr (by rw [length_algCrossRatios]))

/-- Unfolding identity for `paperToAlg_pentagon_135`. -/
theorem paperToAlg_pentagon_135_def :
    paperToAlg_pentagon_135 =
      (Equiv.swap (2 : Fin 5) 3).trans (finCongr (by rw [length_algCrossRatios])) := by
  with_unfolding_all rfl

private theorem val_paperToAlg_pentagon_135 (p : Fin 5) :
    (paperToAlg_pentagon_135 p : ℕ) = (perm5_swap23 p : ℕ) := by
  rw [paperToAlg_pentagon_135_def]
  change (Equiv.swap (2 : Fin 5) 3 p : ℕ) = (perm5_swap23 p : ℕ); revert p; decide

/-- Explicit leg-factor formula for $\langle 135 \rangle$ (`\eqref{V5_135}`). -/
theorem legFactor_pentagon_135 (D : ℕ) (a : Fin 5 → ℝ)
    (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    legFactor ⟨0, 2, 4, by decide, by decide⟩ a x =
      (sqDist x 4 0) ^ cycIntervalDualSum (D : ℝ) a 4 0 *
        (sqDist x 0 2) ^ cycIntervalDualSum (D : ℝ) a 0 2 *
        (sqDist x 2 4) ^ cycIntervalDualSum (D : ℝ) a 2 4 *
        (sqDist x 1 4) ^ (-a 1) * (sqDist x 0 3) ^ (-a 3) := by
  rw [legFactor_five_eq _ a x {3} ∅ {1} (by decide) (by decide) (by decide),
    Finset.prod_singleton, Finset.prod_empty, Finset.prod_singleton, sqDist_comm x 4 1]; ring

private theorem algCrossRatios_pentagon_135 :
    algCrossRatios 5 ⟨0, 2, 4, by decide, by decide⟩ =
      [.quad 2 4 0 1, .quad 0 4 2 1, .quad 4 0 2 3, .quad 2 0 4 3, .quad 4 0 1 3] := by
  simpa using algCrossRatios_five_eq ⟨0, 2, 4, by decide, by decide⟩ 1 3 2 0 (by decide)

/-- Explicit five cross-ratios and $\langle 124 \rangle$ shift for $\langle 135 \rangle$
(`\eqref{cross_5_135}`). -/
theorem crossRatios_pentagon_135 {D : ℕ} (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec ⟨0, 2, 4, by decide, by decide⟩ x (paperToAlg_pentagon_135 0) =
        (sqDist x 0 1 * sqDist x 2 4) / (sqDist x 1 4 * sqDist x 0 2) ∧
      polygonalCrossRatioVec ⟨0, 2, 4, by decide, by decide⟩ x (paperToAlg_pentagon_135 1) =
        (sqDist x 0 4 * sqDist x 1 2) / (sqDist x 1 4 * sqDist x 0 2) ∧
      polygonalCrossRatioVec ⟨0, 2, 4, by decide, by decide⟩ x (paperToAlg_pentagon_135 2) =
        (sqDist x 0 2 * sqDist x 3 4) / (sqDist x 2 4 * sqDist x 0 3) ∧
      polygonalCrossRatioVec ⟨0, 2, 4, by decide, by decide⟩ x (paperToAlg_pentagon_135 3) =
        (sqDist x 0 4 * sqDist x 2 3) / (sqDist x 2 4 * sqDist x 0 3) ∧
      polygonalCrossRatioVec ⟨0, 2, 4, by decide, by decide⟩ x (paperToAlg_pentagon_135 4) =
        (sqDist x 0 4 * sqDist x 1 3) / (sqDist x 1 4 * sqDist x 0 3) ∧
      (∀ p : Fin 5, polygonalCrossRatioVec ⟨0, 2, 4, by decide, by decide⟩ x
          (paperToAlg_pentagon_135 p) =
        polygonalCrossRatioVec ⟨0, 1, 3, by decide, by decide⟩ (permConfig (cycShift 5 ^ 4) x)
          (finCongr (by rw [length_algCrossRatios]) (Equiv.swap (2 : Fin 5) 3 p))) :=
  let ht := algCrossRatios_pentagon_135; let he := val_paperToAlg_pentagon_135
  ⟨cq5 ht he 0 (by decide), cq5 ht he 1 (by decide), cq5 ht he 2 (by decide),
    cq5 ht he 3 (by decide), cq5 ht he 4 (by decide),
    cs5 ht algCrossRatios_master5_124 he (he_swap23_5 _) 4 (by decide)⟩

/-- Explicit 5-fold polygonal series for $\langle 135 \rangle$ (`\eqref{H5_135}`). -/
theorem polygonalFunction_pentagon_135 (D : ℝ) (a : Fin 5 → ℝ) (y : Fin 5 → ℝ) :
    polygonalFunction D ⟨0, 2, 4, by decide, by decide⟩ a
        (y ∘ (paperToAlg_pentagon_135).symm) =
      ∑' m : Fin 5 → ℕ,
        (∏ l : Fin 5, y l ^ m l / (m l).factorial) *
          (((-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3) *
              (ascPochhammer ℝ (m 0 + m 1 + m 4)).eval (a 1) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4)).eval (a 3)) /
            (intPochhammer (1 + cycIntervalDualSum D a 4 0) ((m 1 : ℤ) + m 3 + m 4) *
              intPochhammer (1 + cycIntervalDualSum D a 0 2) ((m 2 : ℤ) - m 0 - m 1) *
              intPochhammer (1 + cycIntervalDualSum D a 2 4) ((m 0 : ℤ) - m 2 - m 3))) :=
  (polygonalFunction_five_eq algCrossRatios_pentagon_135 val_paperToAlg_pentagon_135 1 3
    c5_124_1 c5_124_2 c5_124_0 (by decide)
    fun m ↦ ⟨(sum_c5_124 m).2.1, (sum_c5_124 m).2.2, (sum_c5_124 m).1⟩).trans
    (tsum_congr fun _ ↦ by ring)

end PentagonOrbit124

end Papers.arxiv_2507_01904
