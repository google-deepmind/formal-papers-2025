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
# Hexagon Appendix B.2: Orbits $\langle 123 \rangle$ and $\langle 124 \rangle$

Formalizes the ten non-master hexagon ordered triples of Appendix B.2 in Alkalaev and Mandrygin
(`arXiv:2507.01904v2`) belonging to the $\mathbb{Z}_6$-orbits of the master triples
$\langle 123 \rangle$ and $\langle 124 \rangle$:
* Orbit $\{\mathbb{Z}_6 \circ \langle 123 \rangle\}$: $\langle 234 \rangle$,
  $\langle 345 \rangle$, $\langle 456 \rangle$, $\langle 156 \rangle$, $\langle 126 \rangle$.
* Orbit $\{\mathbb{Z}_6 \circ \langle 124 \rangle\}$: $\langle 235 \rangle$,
  $\langle 346 \rangle$, $\langle 145 \rangle$, $\langle 256 \rangle$, $\langle 136 \rangle$.

For each triple, this module establishes the paper-to-algorithm cross-ratio index bijection, the
explicit leg-factor formula, the nine cross-ratios and cyclic shift relation to the orbit's
master triple, the 9-fold hypergeometric polygonal series, and the cyclic basis-function identity,
all under standard Lean axioms.

## Source correspondence

* `Arxiv_1.tex` (`arXiv:2507.01904v2`), Appendix B.2:
  - Orbit $\{\mathbb{Z}_6 \circ \langle 123 \rangle\}$: `\eqref{V_6_234}`–`\eqref{cross_6_126}`.
  - Orbit $\{\mathbb{Z}_6 \circ \langle 124 \rangle\}$: `\eqref{V_6_235}`–`\eqref{cross_6_136}`.
  - Cyclic basis-function relations: `\eqref{basis_6_orbit_123}`, `\eqref{basis_6_orbit_124}`.
-/

public section

namespace Papers.arxiv_2507_01904

open Finset Polynomial SpecialFunctions

/-! ### Private Helpers for $n = 6$ Appendix B.2 Calculations -/

private def mkFin9 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 : α) : Fin 9 → α
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4
  | 5 => x5 | 6 => x6 | 7 => x7 | 8 => x8

private theorem fin6_cases (x : Fin 6) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  rcases x with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> first
    | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) | omega

private def permOf9 (f g : Fin 9 → Fin 9) (hl : ∀ p : Fin 9, g (f p) = p)
    (hr : ∀ p : Fin 9, f (g p) = p) : Equiv.Perm (Fin 9) := ⟨f, g, hl, hr⟩

private theorem card_sdiff_eq_six (s : Finset (Fin 6)) : (Finset.univ \ s).card = 6 - s.card := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

private theorem cycShift_pow_val_eq_six (r : ℕ) (a b : Fin 6) (h : (a.1 + r) % 6 = b.1) :
    (cycShift 6 ^ r) a = b := Fin.ext (by rw [val_cycShift_pow]; exact h)

private theorem cycAction_eq_of_mem_six (r : ℕ) (t s : OrderedTriple 6)
    (hi : (cycShift 6 ^ r) t.i ∈ s.toFinset) (hj : (cycShift 6 ^ r) t.j ∈ s.toFinset)
    (hk : (cycShift 6 ^ r) t.k ∈ s.toFinset) : cycAction r t = s := by
  apply OrderedTriple.toFinset_injective; rw [cycAction_toFinset]
  apply Finset.eq_of_subset_of_card_le
  · intro y hy; rw [Finset.mem_image] at hy; rcases hy with ⟨x, hx, rfl⟩
    rw [OrderedTriple.mem_toFinset] at hx; rcases hx with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_image_of_injective _ (cycShift 6 ^ r).injective, t.card_toFinset,
      s.card_toFinset]

private theorem cycAction_eq_of_vals_six (r : ℕ) (t s : OrderedTriple 6)
    (hi : (t.i.1 + r) % 6 = s.i.1 ∨ (t.i.1 + r) % 6 = s.j.1 ∨ (t.i.1 + r) % 6 = s.k.1)
    (hj : (t.j.1 + r) % 6 = s.i.1 ∨ (t.j.1 + r) % 6 = s.j.1 ∨ (t.j.1 + r) % 6 = s.k.1)
    (hk : (t.k.1 + r) % 6 = s.i.1 ∨ (t.k.1 + r) % 6 = s.j.1 ∨ (t.k.1 + r) % 6 = s.k.1) :
    cycAction r t = s := by
  have mem_of : ∀ {a : Fin 6},
      ((a.1 + r) % 6 = s.i.1 ∨ (a.1 + r) % 6 = s.j.1 ∨ (a.1 + r) % 6 = s.k.1) →
      (cycShift 6 ^ r) a ∈ s.toFinset := fun {a} ha ↦ by
    rw [OrderedTriple.mem_toFinset]
    rcases ha with h | h | h
    · exact Or.inl (cycShift_pow_val_eq_six r a s.i h)
    · exact Or.inr (Or.inl (cycShift_pow_val_eq_six r a s.j h))
    · exact Or.inr (Or.inr (cycShift_pow_val_eq_six r a s.k h))
  exact cycAction_eq_of_mem_six r t s (mem_of hi) (mem_of hj) (mem_of hk)

private def cycArr6 (r : ℕ) (a : Fin 6) : Fin 6 := ⟨(a.1 + r) % 6, Nat.mod_lt _ (by decide)⟩

private theorem cycShift6_apply (r : ℕ) (a : Fin 6) : (cycShift 6 ^ r) a = cycArr6 r a :=
  Fin.ext (by rw [val_cycShift_pow]; rfl)

private theorem legFactor_six_eq {D : ℕ} (t : OrderedTriple 6) (a : Fin 6 → ℝ)
    (x : Fin 6 → EuclideanSpace ℝ (Fin D)) (c0 c1 c2 : Finset (Fin 6))
    (hc0 : ∀ p : Fin 6, (t.j < p ∧ p < t.k) ↔ p ∈ c0)
    (hc1 : ∀ p : Fin 6, (t.k < p ∨ p < t.i) ↔ p ∈ c1)
    (hc2 : ∀ p : Fin 6, (t.i < p ∧ p < t.j) ↔ p ∈ c2) :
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

private theorem list_finRange_six_flatMap {α : Type*} (f : Fin 6 → List α) (p₀ p₁ p₂ : Fin 6)
    (h01 : p₀ < p₁) (h12 : p₁ < p₂) (hz : ∀ x : Fin 6, x ≠ p₀ → x ≠ p₁ → x ≠ p₂ → f x = []) :
    (List.finRange 6).flatMap f = f p₀ ++ f p₁ ++ f p₂ := by
  have hfr : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
  rw [hfr]
  rcases fin6_cases p₀ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_cases p₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd h01 (by decide)
    | (rcases fin6_cases p₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd h12 (by decide)
        | simp [hz, List.append_assoc])

private def inChamberB (t : OrderedTriple 6) (s : Fin 3) (p : Fin 6) : Bool :=
  match s with
  | 0 => decide (t.j < p ∧ p < t.k)
  | 1 => decide (t.k < p ∨ p < t.i)
  | 2 => decide (t.i < p ∧ p < t.j)

private theorem inChamberB_iff (t : OrderedTriple 6) (s : Fin 3) (p : Fin 6) :
    inChamberB t s p = true ↔ p ∈ openChamber t s := by
  rcases s with ⟨_ | _ | _ | _, hlt⟩
  · rw [show (⟨0, hlt⟩ : Fin 3) = 0 from rfl, mem_openChamber_zero_iff]; simp [inChamberB]
  · rw [show (⟨1, hlt⟩ : Fin 3) = 1 from rfl, mem_openChamber_one_iff]; simp [inChamberB]
  · rw [show (⟨2, hlt⟩ : Fin 3) = 2 from rfl, mem_openChamber_two_iff]; simp [inChamberB]
  · omega

private def algTripleCondB (t : OrderedTriple 6) (p₀ p₁ p₂ : Fin 6) (s₀ s₁ s₂ : Fin 3) : Bool :=
  decide (p₀ < p₁ ∧ p₁ < p₂) && !(p₀ == t.i || p₀ == t.j || p₀ == t.k) &&
    !(p₁ == t.i || p₁ == t.j || p₁ == t.k) && !(p₂ == t.i || p₂ == t.j || p₂ == t.k) &&
    inChamberB t s₀ p₀ && inChamberB t s₁ p₁ && inChamberB t s₂ p₂

private theorem algCrossRatios_six_eq (t : OrderedTriple 6)
    (p₀ p₁ p₂ : Fin 6) (s₀ s₁ s₂ : Fin 3)
    (hcond : algTripleCondB t p₀ p₁ p₂ s₀ s₁ s₂ = true) :
    algCrossRatios 6 t =
      let uvw0 := chamberTriple t s₀; let uvw1 := chamberTriple t s₁
      let uvw2 := chamberTriple t s₂
      [.quad uvw0.1 uvw0.2.1 uvw0.2.2 p₀, .quad uvw0.2.2 uvw0.2.1 uvw0.1 p₀,
        .quad uvw1.1 uvw1.2.1 uvw1.2.2 p₁, .quad uvw1.2.2 uvw1.2.1 uvw1.1 p₁,
        if s₀ = s₁ then .cubic uvw1.1 uvw1.2.1 uvw1.2.2 p₀ p₁
        else .quad (vertexOfChamber t s₀) uvw1.2.1 p₀ p₁,
        .quad uvw2.1 uvw2.2.1 uvw2.2.2 p₂, .quad uvw2.2.2 uvw2.2.1 uvw2.1 p₂,
        if s₀ = s₂ then .cubic uvw2.1 uvw2.2.1 uvw2.2.2 p₀ p₂
        else .quad (vertexOfChamber t s₀) uvw2.2.1 p₀ p₂,
        if s₁ = s₂ then .cubic uvw2.1 uvw2.2.1 uvw2.2.2 p₁ p₂
        else .quad (vertexOfChamber t s₁) uvw2.2.1 p₁ p₂] := by
  simp only [algTripleCondB, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, decide_eq_true_eq, inChamberB_iff] at hcond
  obtain ⟨⟨⟨⟨⟨⟨⟨h01, h12⟩, ⟨⟨hp0i, hp0j⟩, hp0k⟩⟩, ⟨⟨hp1i, hp1j⟩, hp1k⟩⟩, ⟨⟨hp2i, hp2j⟩, hp2k⟩⟩,
    hc0⟩, hc1⟩, hc2⟩ := hcond
  have hnot (p : Fin 6) (h : (p ≠ t.i ∧ p ≠ t.j) ∧ p ≠ t.k) : p ∉ t.toFinset := by
    rw [OrderedTriple.mem_toFinset]
    rintro (rfl | rfl | rfl) <;> [exact h.1.1 rfl; exact h.1.2 rfl; exact h.2 rfl]
  have hp0 := hnot p₀ ⟨⟨hp0i, hp0j⟩, hp0k⟩
  have hp1 := hnot p₁ ⟨⟨hp1i, hp1j⟩, hp1k⟩
  have hp2 := hnot p₂ ⟨⟨hp2i, hp2j⟩, hp2k⟩
  have huniv : ∀ x : Fin 6, x ≠ p₀ → x ≠ p₁ → x ≠ p₂ → x ∈ t.toFinset := fun x hx0 hx1 hx2 ↦ by
    by_contra hxt
    have hsub : ({x, p₀, p₁, p₂} : Finset (Fin 6)) ⊆ Finset.univ \ t.toFinset := fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp [Finset.mem_sdiff, hxt, hp0, hp1, hp2]
    have h3 : ({p₀, p₁, p₂} : Finset (Fin 6)).card = 3 :=
      Finset.card_triple_eq_three_iff.mpr ⟨h01.ne, (h01.trans h12).ne, h12.ne⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hx0, hx1, hx2]), h3,
      card_sdiff_eq_six, t.card_toFinset] at hle
    omega
  have hflt0 : Finset.univ.filter (fun q : Fin 6 ↦ q ∉ t.toFinset ∧ q < p₀) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro q hq; rw [Finset.mem_filter] at hq
    exact hq.2.1 (huniv q hq.2.2.ne (hq.2.2.trans h01).ne (hq.2.2.trans (h01.trans h12)).ne)
  have hflt1 : Finset.univ.filter (fun q : Fin 6 ↦ q ∉ t.toFinset ∧ q < p₁) = {p₀} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨hqn, hqp⟩ ↦ ?_, by rintro rfl; exact ⟨hp0, h01⟩⟩
    by_contra hq0; exact hqn (huniv q hq0 hqp.ne (hqp.trans h12).ne)
  have hflt2 : Finset.univ.filter (fun q : Fin 6 ↦ q ∉ t.toFinset ∧ q < p₂) = {p₀, p₁} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨hqn, hqp⟩ ↦ ?_,
      by rintro (rfl | rfl) <;> [exact ⟨hp0, h01.trans h12⟩; exact ⟨hp1, h12⟩]⟩
    by_contra hq01; push Not at hq01; exact hqn (huniv q hq01.1 hq01.2 hqp.ne)
  have hsort2 : (({p₀, p₁} : Finset (Fin 6)).sort (· ≤ ·)) = [p₀, p₁] := by
    rw [show ({p₀, p₁} : Finset (Fin 6)) = [p₀, p₁].toFinset by simp]
    exact (List.toFinset_sort (· ≤ ·) (by simp [h01.ne])).mpr (by simp [h01.le])
  have hch0 : chamberOf t p₀ = s₀ := (mem_openChamber_iff_chamberOf_eq hp0 s₀).mp hc0
  have hch1 : chamberOf t p₁ = s₁ := (mem_openChamber_iff_chamberOf_eq hp1 s₁).mp hc1
  have hch2 : chamberOf t p₂ = s₂ := (mem_openChamber_iff_chamberOf_eq hp2 s₂).mp hc2
  have hfor0 : algCrossRatiosFor 6 t p₀ = let uvw0 := chamberTriple t s₀
      [.quad uvw0.1 uvw0.2.1 uvw0.2.2 p₀, .quad uvw0.2.2 uvw0.2.1 uvw0.1 p₀] := by
    simp only [algCrossRatiosFor_def, hp0, ↓reduceIte, hch0, hflt0,
      Finset.sort_empty, List.map_nil, List.append_nil]
  have hfor1 : algCrossRatiosFor 6 t p₁ = let uvw1 := chamberTriple t s₁
      [.quad uvw1.1 uvw1.2.1 uvw1.2.2 p₁, .quad uvw1.2.2 uvw1.2.1 uvw1.1 p₁,
        if s₀ = s₁ then .cubic uvw1.1 uvw1.2.1 uvw1.2.2 p₀ p₁
        else .quad (vertexOfChamber t s₀) uvw1.2.1 p₀ p₁] := by
    simp only [algCrossRatiosFor_def, hp1, ↓reduceIte, hch1, hflt1,
      Finset.sort_singleton, List.map_singleton, hch0]; split_ifs <;> rfl
  have hfor2 : algCrossRatiosFor 6 t p₂ = let uvw2 := chamberTriple t s₂
      [.quad uvw2.1 uvw2.2.1 uvw2.2.2 p₂, .quad uvw2.2.2 uvw2.2.1 uvw2.1 p₂,
        if s₀ = s₂ then .cubic uvw2.1 uvw2.2.1 uvw2.2.2 p₀ p₂
        else .quad (vertexOfChamber t s₀) uvw2.2.1 p₀ p₂,
        if s₁ = s₂ then .cubic uvw2.1 uvw2.2.1 uvw2.2.2 p₁ p₂
        else .quad (vertexOfChamber t s₁) uvw2.2.1 p₁ p₂] := by
    simp only [algCrossRatiosFor_def, hp2, ↓reduceIte, hch2, hflt2, hsort2,
      List.map_cons, List.map_nil, hch0, hch1]; split_ifs <;> rfl
  rw [algCrossRatios_def, list_finRange_six_flatMap (algCrossRatiosFor 6 t) p₀ p₁ p₂ h01 h12
    fun x hx0 hx1 hx2 ↦ algCrossRatiosFor_of_mem (huniv x hx0 hx1 hx2), hfor0, hfor1, hfor2]
  rfl

private def pairEqB (a b c d : Fin 6) : Bool := (a == c && b == d) || (a == d && b == c)

private theorem pairEqB_iff_sym2_eq (a b c d : Fin 6) :
    pairEqB a b c d = true ↔ s(a, b) = s(c, d) := by
  simp only [pairEqB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Sym2.eq_iff]

private theorem sqDist_sym2_eq {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D))
    {a b c d : Fin n} (h : s(a, b) = s(c, d)) : sqDist x a b = sqDist x c d := by
  rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact sqDist_comm x a b]

private def pairEdgesMatchB (x₁ y₁ x₂ y₂ u₁ v₁ u₂ v₂ : Fin 6) : Bool :=
  (pairEqB x₁ y₁ u₁ v₁ && pairEqB x₂ y₂ u₂ v₂) ||
  (pairEqB x₁ y₁ u₂ v₂ && pairEqB x₂ y₂ u₁ v₁)

private theorem mul2_of_pairEdgesMatchB {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D))
    {x₁ y₁ x₂ y₂ u₁ v₁ u₂ v₂ : Fin 6}
    (h : pairEdgesMatchB x₁ y₁ x₂ y₂ u₁ v₁ u₂ v₂ = true) :
    sqDist x x₁ y₁ * sqDist x x₂ y₂ = sqDist x u₁ v₁ * sqDist x u₂ v₂ := by
  simp only [pairEdgesMatchB, Bool.or_eq_true, Bool.and_eq_true, pairEqB_iff_sym2_eq] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [sqDist_sym2_eq x h1, sqDist_sym2_eq x h2]
  rw [mul_comm]

private def triEdgesMatchB (x₁ y₁ x₂ y₂ x₃ y₃ u₁ v₁ u₂ v₂ u₃ v₃ : Fin 6) : Bool :=
  (pairEqB x₁ y₁ u₁ v₁ && pairEqB x₂ y₂ u₂ v₂ && pairEqB x₃ y₃ u₃ v₃) ||
  (pairEqB x₁ y₁ u₁ v₁ && pairEqB x₂ y₂ u₃ v₃ && pairEqB x₃ y₃ u₂ v₂) ||
  (pairEqB x₁ y₁ u₂ v₂ && pairEqB x₂ y₂ u₁ v₁ && pairEqB x₃ y₃ u₃ v₃) ||
  (pairEqB x₁ y₁ u₂ v₂ && pairEqB x₂ y₂ u₃ v₃ && pairEqB x₃ y₃ u₁ v₁) ||
  (pairEqB x₁ y₁ u₃ v₃ && pairEqB x₂ y₂ u₁ v₁ && pairEqB x₃ y₃ u₂ v₂) ||
  (pairEqB x₁ y₁ u₃ v₃ && pairEqB x₂ y₂ u₂ v₂ && pairEqB x₃ y₃ u₁ v₁)

private theorem mul3_of_triEdgesMatchB {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D))
    {x₁ y₁ x₂ y₂ x₃ y₃ u₁ v₁ u₂ v₂ u₃ v₃ : Fin 6}
    (h : triEdgesMatchB x₁ y₁ x₂ y₂ x₃ y₃ u₁ v₁ u₂ v₂ u₃ v₃ = true) :
    sqDist x x₁ y₁ * sqDist x x₂ y₂ * sqDist x x₃ y₃ =
      sqDist x u₁ v₁ * sqDist x u₂ v₂ * sqDist x u₃ v₃ := by
  simp only [triEdgesMatchB, Bool.or_eq_true, Bool.and_eq_true, pairEqB_iff_sym2_eq] at h
  rcases h with (((((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) |
      ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) <;>
    rw [sqDist_sym2_eq x h1, sqDist_sym2_eq x h2, sqDist_sym2_eq x h3] <;> ring

private def diagramMatchesQuadB (d : CrossRatioDiagram 6)
    (u₁ v₁ u₂ v₂ p₁ q₁ p₂ q₂ : Fin 6) : Bool :=
  match d with
  | .quad a b c d => pairEdgesMatchB a b c d u₁ v₁ u₂ v₂ && pairEdgesMatchB a c b d p₁ q₁ p₂ q₂
  | .cubic _ _ _ _ _ => false

private def diagramMatchesCubicB (d : CrossRatioDiagram 6)
    (u₁ v₁ u₂ v₂ u₃ v₃ p₁ q₁ p₂ q₂ p₃ q₃ : Fin 6) : Bool :=
  match d with
  | .quad _ _ _ _ => false
  | .cubic a b c d e =>
      triEdgesMatchB a b b c d e u₁ v₁ u₂ v₂ u₃ v₃ &&
      triEdgesMatchB a c b d b e p₁ q₁ p₂ q₂ p₃ q₃

private def sameEvalDiagramB : CrossRatioDiagram 6 → CrossRatioDiagram 6 → Bool
  | d₁, .quad a' b' c' d' => diagramMatchesQuadB d₁ a' b' c' d' a' c' b' d'
  | d₁, .cubic a' b' c' d' e' => diagramMatchesCubicB d₁ a' b' b' c' d' e' a' c' b' d' b' e'

private theorem eval_quad_of_match {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D))
    {d : CrossRatioDiagram 6} {u₁ v₁ u₂ v₂ p₁ q₁ p₂ q₂ : Fin 6}
    (hm : diagramMatchesQuadB d u₁ v₁ u₂ v₂ p₁ q₁ p₂ q₂ = true) :
    d.eval x = (sqDist x u₁ v₁ * sqDist x u₂ v₂) / (sqDist x p₁ q₁ * sqDist x p₂ q₂) := by
  cases d with
  | cubic => cases hm
  | quad a b c d =>
      simp only [diagramMatchesQuadB, Bool.and_eq_true] at hm
      rw [CrossRatioDiagram.eval_quad, quadCrossRatio_apply,
        mul2_of_pairEdgesMatchB x hm.1, mul2_of_pairEdgesMatchB x hm.2]

private theorem eval_cubic_of_match {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D))
    {d : CrossRatioDiagram 6} {u₁ v₁ u₂ v₂ u₃ v₃ p₁ q₁ p₂ q₂ p₃ q₃ : Fin 6}
    (hm : diagramMatchesCubicB d u₁ v₁ u₂ v₂ u₃ v₃ p₁ q₁ p₂ q₂ p₃ q₃ = true) :
    d.eval x = (sqDist x u₁ v₁ * sqDist x u₂ v₂ * sqDist x u₃ v₃) /
      (sqDist x p₁ q₁ * sqDist x p₂ q₂ * sqDist x p₃ q₃) := by
  cases d with
  | quad => cases hm
  | cubic a b c d e =>
      simp only [diagramMatchesCubicB, Bool.and_eq_true] at hm
      rw [CrossRatioDiagram.eval_cubic, cubicCrossRatio_apply,
        mul3_of_triEdgesMatchB x hm.1, mul3_of_triEdgesMatchB x hm.2]

private theorem eval_eq_of_sameEvalDiagramB {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D))
    {d₁ d₂ : CrossRatioDiagram 6} (h : sameEvalDiagramB d₁ d₂ = true) :
    d₁.eval x = d₂.eval x := by
  cases d₂
  · rw [eval_quad_of_match x h, CrossRatioDiagram.eval_quad, quadCrossRatio_apply]
  · rw [eval_cubic_of_match x h, CrossRatioDiagram.eval_cubic, cubicCrossRatio_apply]

private theorem list_getElem_eq_getD_of_eq {α : Type*} {L₁ L₂ : List α} (hL : L₁ = L₂)
    (i : ℕ) (hi : i < L₁.length) (d : α) : L₁[i] = L₂.getD i d := by
  subst hL; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem polygonalCrossRatioVec_eq_getD {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D))
    {t : OrderedTriple 6} {L : List (CrossRatioDiagram 6)} (ht : algCrossRatios 6 t = L)
    (q : Fin (algCrossRatios 6 t).length) (idx : ℕ) (hq : (q : ℕ) = idx) :
    polygonalCrossRatioVec t x q = (L.getD idx (.quad 0 0 0 0)).eval x := by
  rw [polygonalCrossRatioVec_apply, Fin.getElem_fin,
    list_getElem_eq_getD_of_eq ht q.1 q.isLt (.quad 0 0 0 0), hq]

private theorem cq {D : ℕ} {x : Fin 6 → EuclideanSpace ℝ (Fin D)}
    {t : OrderedTriple 6} {L : List (CrossRatioDiagram 6)} (ht : algCrossRatios 6 t = L)
    {e : Fin 9 ≃ Fin (algCrossRatios 6 t).length} {perm : Fin 9 → Fin 9}
    (he : ∀ q : Fin 9, (e q : ℕ) = (perm q : ℕ)) (p : Fin 9)
    {u₁ v₁ u₂ v₂ p₁ q₁ p₂ q₂ : Fin 6}
    (hm : diagramMatchesQuadB (L.getD (perm p : ℕ) (.quad 0 0 0 0))
      u₁ v₁ u₂ v₂ p₁ q₁ p₂ q₂ = true) :
    polygonalCrossRatioVec t x (e p) =
      (sqDist x u₁ v₁ * sqDist x u₂ v₂) / (sqDist x p₁ q₁ * sqDist x p₂ q₂) := by
  rw [polygonalCrossRatioVec_eq_getD x ht (e p) (perm p : ℕ) (he p), eval_quad_of_match x hm]

private theorem cc {D : ℕ} {x : Fin 6 → EuclideanSpace ℝ (Fin D)}
    {t : OrderedTriple 6} {L : List (CrossRatioDiagram 6)} (ht : algCrossRatios 6 t = L)
    {e : Fin 9 ≃ Fin (algCrossRatios 6 t).length} {perm : Fin 9 → Fin 9}
    (he : ∀ q : Fin 9, (e q : ℕ) = (perm q : ℕ)) (p : Fin 9)
    {u₁ v₁ u₂ v₂ u₃ v₃ p₁ q₁ p₂ q₂ p₃ q₃ : Fin 6}
    (hm : diagramMatchesCubicB (L.getD (perm p : ℕ) (.quad 0 0 0 0))
      u₁ v₁ u₂ v₂ u₃ v₃ p₁ q₁ p₂ q₂ p₃ q₃ = true) :
    polygonalCrossRatioVec t x (e p) =
      (sqDist x u₁ v₁ * sqDist x u₂ v₂ * sqDist x u₃ v₃) /
        (sqDist x p₁ q₁ * sqDist x p₂ q₂ * sqDist x p₃ q₃) := by
  rw [polygonalCrossRatioVec_eq_getD x ht (e p) (perm p : ℕ) (he p), eval_cubic_of_match x hm]

private def mapDiagram6 (g : Fin 6 → Fin 6) : CrossRatioDiagram 6 → CrossRatioDiagram 6
  | .quad a b c d => .quad (g a) (g b) (g c) (g d)
  | .cubic a b c d e => .cubic (g a) (g b) (g c) (g d) (g e)

private theorem mapDiagram6_eq (g : Fin 6 → Fin 6) (d : CrossRatioDiagram 6) :
    mapDiagram6 g d = d.map g := by
  cases d <;> simp [mapDiagram6, CrossRatioDiagram.map_quad, CrossRatioDiagram.map_cubic]

private theorem cs {D : ℕ} {x : Fin 6 → EuclideanSpace ℝ (Fin D)}
    {t s : OrderedTriple 6} {L₁ L₂ : List (CrossRatioDiagram 6)}
    (ht : algCrossRatios 6 t = L₁) (hs : algCrossRatios 6 s = L₂)
    {e₁ : Fin 9 → Fin (algCrossRatios 6 t).length} {perm₁ : Fin 9 → Fin 9}
    (he₁ : ∀ q : Fin 9, (e₁ q : ℕ) = (perm₁ q : ℕ))
    {e₂ : Fin 9 → Fin (algCrossRatios 6 s).length} {perm₂ : Fin 9 → Fin 9}
    (he₂ : ∀ q : Fin 9, (e₂ q : ℕ) = (perm₂ q : ℕ)) (r : ℕ)
    (hall : (List.finRange 9).all (fun p ↦
      sameEvalDiagramB (L₁.getD (perm₁ p : ℕ) (.quad 0 0 0 0))
        (mapDiagram6 (cycArr6 r) (L₂.getD (perm₂ p : ℕ) (.quad 0 0 0 0)))) = true) :
    ∀ p : Fin 9,
      polygonalCrossRatioVec t x (e₁ p) =
        polygonalCrossRatioVec s (permConfig (cycShift 6 ^ r) x) (e₂ p) := by
  intro p
  rw [polygonalCrossRatioVec_eq_getD x ht (e₁ p) (perm₁ p : ℕ) (he₁ p),
    polygonalCrossRatioVec_eq_getD (permConfig (cycShift 6 ^ r) x) hs (e₂ p) (perm₂ p : ℕ)
      (he₂ p)]
  rw [List.all_eq_true] at hall
  have hsame := hall p (List.mem_finRange p)
  have hmap_eq :
      (L₂.getD (perm₂ p : ℕ) (.quad 0 0 0 0)).eval (permConfig (cycShift 6 ^ r) x) =
        (mapDiagram6 (cycArr6 r) (L₂.getD (perm₂ p : ℕ) (.quad 0 0 0 0))).eval x := by
    rw [mapDiagram6_eq, CrossRatioDiagram.eval_map]
    congr 1; funext i; rw [permConfig_apply, cycShift6_apply]
  rw [hmap_eq]; exact eval_eq_of_sameEvalDiagramB x hsame

private def diagramHasVertexB (d : CrossRatioDiagram 6) (w : Fin 6) : Bool :=
  match d with
  | .quad a b c d => w == a || w == b || w == c || w == d
  | .cubic a b c d e => w == a || w == b || w == c || w == d || w == e

private theorem diagramHasVertexB_iff (d : CrossRatioDiagram 6) (w : Fin 6) :
    diagramHasVertexB d w = true ↔ w ∈ d.vertices := by
  cases d <;> simp [diagramHasVertexB, CrossRatioDiagram.vertices_quad,
    CrossRatioDiagram.vertices_cubic, or_assoc]

private def diagramExtCountOneB (ti tj tk : Fin 6) (d : CrossRatioDiagram 6) : Bool :=
  (List.finRange 6).countP
    (fun v ↦ diagramHasVertexB d v && !(v == ti || v == tj || v == tk)) == 1

private theorem diagramExtCountOneB_iff (t : OrderedTriple 6) (d : CrossRatioDiagram 6) :
    diagramExtCountOneB t.i t.j t.k d = true ↔ (d.vertices \ t.toFinset).card = 1 := by
  let P : Fin 6 → Bool := fun v ↦ diagramHasVertexB d v && !(v == t.i || v == t.j || v == t.k)
  have hset : d.vertices \ t.toFinset = Finset.univ.filter (fun v ↦ P v = true) := by
    ext v; simp only [P, Finset.mem_sdiff, OrderedTriple.mem_toFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      beq_eq_false_iff_ne, diagramHasVertexB_iff]; tauto
  have hcnt : (Finset.univ.filter (fun v ↦ P v = true)).card = (List.finRange 6).countP P := by
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange 6).filter _)]
    congr 1; ext v; simp
  rw [diagramExtCountOneB, beq_iff_eq, hset, hcnt]

private def diagramEdgeIndexZ (d : CrossRatioDiagram 6) (u v : Fin 6) : ℤ :=
  match d with
  | .quad a b c d =>
      if pairEqB a b u v || pairEqB c d u v then 1
      else if pairEqB a c u v || pairEqB b d u v then -1 else 0
  | .cubic a b c d e =>
      if pairEqB a b u v || pairEqB b c u v || pairEqB d e u v then 1
      else if pairEqB a c u v || pairEqB b d u v || pairEqB b e u v then -1 else 0

private theorem mem_pair_sym2_iff_pairEqB (u v a b c d : Fin 6) :
    s(u, v) ∈ ({s(a, b), s(c, d)} : Finset (Sym2 (Fin 6))) ↔
      (pairEqB a b u v || pairEqB c d u v) = true := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Bool.or_eq_true, pairEqB_iff_sym2_eq]
  exact or_congr ⟨Eq.symm, Eq.symm⟩ ⟨Eq.symm, Eq.symm⟩

private theorem mem_triple_sym2_iff_pairEqB (u v a b c d e f : Fin 6) :
    s(u, v) ∈ ({s(a, b), s(c, d), s(e, f)} : Finset (Sym2 (Fin 6))) ↔
      (pairEqB a b u v || pairEqB c d u v || pairEqB e f u v) = true := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Bool.or_eq_true, pairEqB_iff_sym2_eq]
  constructor
  · rintro (h | h | h) <;> [exact Or.inl (Or.inl h.symm); exact Or.inl (Or.inr h.symm);
      exact Or.inr h.symm]
  · rintro ((h | h) | h) <;> [exact Or.inl h.symm; exact Or.inr (Or.inl h.symm);
      exact Or.inr (Or.inr h.symm)]

private theorem diagramEdgeIndexZ_eq (d : CrossRatioDiagram 6) (u v : Fin 6) :
    diagramEdgeIndexZ d u v = transianicEdgeIndex d s(u, v) := by
  cases d <;> simp only [diagramEdgeIndexZ, transianicEdgeIndex_apply,
    CrossRatioDiagram.greenEdges_quad, CrossRatioDiagram.orangeEdges_quad,
    CrossRatioDiagram.greenEdges_cubic, CrossRatioDiagram.orangeEdges_cubic,
    mem_pair_sym2_iff_pairEqB, mem_triple_sym2_iff_pairEqB]

private def permA : Fin 9 → Fin 9 := mkFin9 2 3 5 6 8 0 1 4 7
private def permAInv : Fin 9 → Fin 9 := mkFin9 5 6 0 1 7 2 3 8 4
private def permC : Fin 9 → Fin 9 := mkFin9 2 3 6 5 8 0 1 4 7
private def permCInv : Fin 9 → Fin 9 := mkFin9 5 6 0 1 7 3 2 8 4
private def permD : Fin 9 → Fin 9 := mkFin9 5 6 1 0 7 2 3 8 4
private def permDInv : Fin 9 → Fin 9 := mkFin9 3 2 5 6 8 0 1 4 7
private def permE : Fin 9 → Fin 9 := mkFin9 0 1 3 2 4 5 6 7 8

private theorem he_id (t : OrderedTriple 6) (q : Fin 9) :
    ((finCongr (by rw [length_algCrossRatios]) q : Fin (algCrossRatios 6 t).length) : ℕ) =
      (id q : ℕ) := rfl

private theorem he_swap23 (t : OrderedTriple 6) (q : Fin 9) :
    ((finCongr (by rw [length_algCrossRatios]) (Equiv.swap (2 : Fin 9) 3 q) :
        Fin (algCrossRatios 6 t).length) : ℕ) =
      (permE q : ℕ) := by
  change (Equiv.swap (2 : Fin 9) 3 q : ℕ) = (permE q : ℕ); revert q; decide

private theorem sum_fin9_nat (f : Fin 9 → ℕ) :
    ∑ p : Fin 9, f p = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  change f 0 + (f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8) = _; ring

private theorem sum_fin9_int (f : Fin 9 → ℤ) :
    ∑ p : Fin 9, f p = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  change f 0 + (f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8) = _; ring

private theorem sum_mkFin9_int (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℤ) (m : Fin 9 → ℕ) :
    (∑ p : Fin 9, mkFin9 x0 x1 x2 x3 x4 x5 x6 x7 x8 p * (m p : ℤ)) =
      x0 * m 0 + x1 * m 1 + x2 * m 2 + x3 * m 3 + x4 * m 4 +
        x5 * m 5 + x6 * m 6 + x7 * m 7 + x8 * m 8 := by
  rw [sum_fin9_int]; rfl

private def pfChkB (t : OrderedTriple 6) (L : List (CrossRatioDiagram 6))
    (perm : Fin 9 → Fin 9) (w₀ w₁ w₂ : Fin 6) (c₀ c₁ c₂ : Fin 9 → ℤ) : Bool :=
  (w₀ != w₁ && w₀ != w₂ && w₁ != w₂ &&
    !(w₀ == t.i || w₀ == t.j || w₀ == t.k) &&
    !(w₁ == t.i || w₁ == t.j || w₁ == t.k) &&
    !(w₂ == t.i || w₂ == t.j || w₂ == t.k)) &&
  (List.finRange 9).all (fun p ↦
    let d := L.getD (perm p : ℕ) (.quad 0 0 0 0)
    (diagramHasVertexB d w₀ == (p == 0 || p == 1 || p == 4 || p == 7)) &&
    (diagramHasVertexB d w₁ == (p == 2 || p == 3 || p == 4 || p == 8)) &&
    (diagramHasVertexB d w₂ == (p == 5 || p == 6 || p == 7 || p == 8)) &&
    (diagramExtCountOneB t.i t.j t.k d ==
      (p == 0 || p == 1 || p == 2 || p == 3 || p == 5 || p == 6)) &&
    (diagramEdgeIndexZ d t.i t.j == c₀ p) &&
    (diagramEdgeIndexZ d t.j t.k == c₁ p) &&
    (diagramEdgeIndexZ d t.k t.i == c₂ p))

private theorem polygonalFunction_six_eq {D : ℝ} {t : OrderedTriple 6} {a : Fin 6 → ℝ}
    {y : Fin 9 → ℝ} {e : Fin 9 ≃ Fin (algCrossRatios 6 t).length}
    {L : List (CrossRatioDiagram 6)} (ht : algCrossRatios 6 t = L)
    {perm : Fin 9 → Fin 9} (he : ∀ p : Fin 9, (e p : ℕ) = (perm p : ℕ))
    (w₀ w₁ w₂ : Fin 6) (c₀ c₁ c₂ : Fin 9 → ℤ)
    (hchk : pfChkB t L perm w₀ w₁ w₂ c₀ c₁ c₂ = true)
    {exp₀ exp₁ exp₂ : (Fin 9 → ℕ) → ℤ}
    (hexp : ∀ m : Fin 9 → ℕ,
      (∑ p : Fin 9, c₀ p * (m p : ℤ)) = exp₀ m ∧
      (∑ p : Fin 9, c₁ p * (m p : ℤ)) = exp₁ m ∧
      (∑ p : Fin 9, c₂ p * (m p : ℤ)) = exp₂ m) :
    polygonalFunction D t a (y ∘ e.symm) =
      ∑' m : Fin 9 → ℕ,
        (∏ l : Fin 9, y l ^ m l / (m l).factorial) *
          (((ascPochhammer ℝ (m 0 + m 1 + m 4 + m 7)).eval (a w₀) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4 + m 8)).eval (a w₁) *
              (ascPochhammer ℝ (m 5 + m 6 + m 7 + m 8)).eval (a w₂) *
              (-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3 + m 5 + m 6)) /
            (intPochhammer (1 + cycIntervalDualSum D a t.i t.j) (exp₀ m) *
              intPochhammer (1 + cycIntervalDualSum D a t.j t.k) (exp₁ m) *
              intPochhammer (1 + cycIntervalDualSum D a t.k t.i) (exp₂ m))) := by
  simp only [pfChkB, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    bne_iff_ne, beq_eq_false_iff_ne] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hw01, hw02⟩, hw12⟩, ⟨⟨hw0i, hw0j⟩, hw0k⟩⟩,
    ⟨⟨hw1i, hw1j⟩, hw1k⟩⟩, ⟨⟨hw2i, hw2j⟩, hw2k⟩⟩, hall⟩ := hchk
  have hw_ne : w₀ ≠ w₁ ∧ w₀ ≠ w₂ ∧ w₁ ≠ w₂ := ⟨hw01, hw02, hw12⟩
  have hnot (w : Fin 6) (h : (w ≠ t.i ∧ w ≠ t.j) ∧ w ≠ t.k) : w ∉ t.toFinset := by
    rw [OrderedTriple.mem_toFinset]
    rintro (rfl | rfl | rfl) <;> [exact h.1.1 rfl; exact h.1.2 rfl; exact h.2 rfl]
  have hw0 := hnot w₀ ⟨⟨hw0i, hw0j⟩, hw0k⟩
  have hw1 := hnot w₁ ⟨⟨hw1i, hw1j⟩, hw1k⟩
  have hw2 := hnot w₂ ⟨⟨hw2i, hw2j⟩, hw2k⟩
  have hsdiff : Finset.univ \ t.toFinset = {w₀, w₁, w₂} := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz; rw [Finset.mem_sdiff] at hz; by_contra hnotz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnotz; push Not at hnotz
      have hsub : ({z, w₀, w₁, w₂} : Finset (Fin 6)) ⊆ Finset.univ \ t.toFinset := fun u hu ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> simp [Finset.mem_sdiff, hz.2, hw0, hw1, hw2]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hnotz.1, hnotz.2.1, hnotz.2.2]),
        Finset.card_triple_eq_three_iff.mpr hw_ne, card_sdiff_eq_six, t.card_toFinset] at hcard
      omega
    · rw [Finset.card_triple_eq_three_iff.mpr hw_ne, card_sdiff_eq_six, t.card_toFinset]
  rw [List.all_eq_true] at hall
  have hdiag (p : Fin 9) : (algCrossRatios 6 t)[e p] = L.getD (perm p : ℕ) (.quad 0 0 0 0) := by
    rw [Fin.getElem_fin, list_getElem_eq_getD_of_eq ht (e p).1 (e p).isLt (.quad 0 0 0 0),
      he p]
  have hp_all (p : Fin 9) := hall p (List.mem_finRange p)
  simp only [Bool.and_eq_true, beq_iff_eq] at hp_all
  let eqv : (Fin 9 → ℕ) ≃ (Fin (algCrossRatios 6 t).length → ℕ) :=
    ⟨fun m q ↦ m (e.symm q), fun m p ↦ m (e p),
      fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
  rw [polygonalFunction_apply, ← eqv.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  let k : Fin (algCrossRatios 6 t).length → ℕ := fun q ↦ m (e.symm q)
  change polygonalTerm D t a (y ∘ e.symm) k = _
  have hv_sum (w : Fin 6) (P : Fin 9 → Prop) [DecidablePred P]
      (hwP : ∀ p : Fin 9, w ∈ (algCrossRatios 6 t)[e p].vertices ↔ P p) :
      polygonalVertexExp t w k = ∑ p : Fin 9, if P p then m p else 0 := by
    rw [polygonalVertexExp_apply]
    refine (Fintype.sum_equiv e (fun p : Fin 9 ↦ if P p then m p else 0) _ fun p ↦ ?_).symm
    have hp := hwP p; simp only [k, Equiv.symm_apply_apply, Fin.getElem_fin] at hp ⊢
    rw [if_congr hp.symm rfl rfl]
  have hv_w0 : polygonalVertexExp t w₀ k = m 0 + m 1 + m 4 + m 7 := by
    rw [hv_sum w₀ (fun p ↦ p = 0 ∨ p = 1 ∨ p = 4 ∨ p = 7) (fun p ↦ by
      rw [hdiag p, ← diagramHasVertexB_iff, (hp_all p).1.1.1.1.1.1]
      simp [Bool.or_eq_true, beq_iff_eq, or_assoc]), sum_fin9_nat]; simp
  have hv_w1 : polygonalVertexExp t w₁ k = m 2 + m 3 + m 4 + m 8 := by
    rw [hv_sum w₁ (fun p ↦ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 8) (fun p ↦ by
      rw [hdiag p, ← diagramHasVertexB_iff, (hp_all p).1.1.1.1.1.2]
      simp [Bool.or_eq_true, beq_iff_eq, or_assoc]), sum_fin9_nat]; simp
  have hv_w2 : polygonalVertexExp t w₂ k = m 5 + m 6 + m 7 + m 8 := by
    rw [hv_sum w₂ (fun p ↦ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8) (fun p ↦ by
      rw [hdiag p, ← diagramHasVertexB_iff, (hp_all p).1.1.1.1.2]
      simp [Bool.or_eq_true, beq_iff_eq, or_assoc]), sum_fin9_nat]; simp
  have hsign_eq : (∏ l ∈ Finset.univ \ t.toFinset, (-1 : ℝ) ^ polygonalVertexExp t l k) =
      (-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3 + m 5 + m 6) := by
    rw [polygonalCoeff_sign_eq]; congr 1
    have hsum_eq : (∑ q : Fin (algCrossRatios 6 t).length,
          if ((algCrossRatios 6 t)[q].vertices \ t.toFinset).card = 1 then k q else 0) =
        ∑ p : Fin 9,
          if ((algCrossRatios 6 t)[e p].vertices \ t.toFinset).card = 1 then m p else 0 :=
      (Fintype.sum_equiv e (fun p : Fin 9 ↦
        if ((algCrossRatios 6 t)[e p].vertices \ t.toFinset).card = 1 then m p else 0)
        _ fun p ↦ by simp only [k, Equiv.symm_apply_apply, Fin.getElem_fin]).symm
    have hiff (p : Fin 9) : ((algCrossRatios 6 t)[e p].vertices \ t.toFinset).card = 1 ↔
        (p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 6) := by
      rw [hdiag p, ← diagramExtCountOneB_iff t, (hp_all p).1.1.1.2]
      simp [Bool.or_eq_true, beq_iff_eq, or_assoc]
    rw [hsum_eq]; simp_rw [hiff, sum_fin9_nat]; simp
  have hedge_eq (s : Fin 3) (c : Fin 9 → ℤ) (exp : (Fin 9 → ℕ) → ℤ)
      (hce : ∀ p : Fin 9, transianicTriangleMatrix 6 t s (e p) = c p)
      (hx : (∑ p : Fin 9, c p * (m p : ℤ)) = exp m) : polygonalEdgeExp t s k = exp m := by
    rw [polygonalEdgeExp_apply, ← hx]
    refine (Fintype.sum_equiv e (fun p : Fin 9 ↦ c p * (m p : ℤ)) _ fun p ↦ ?_).symm
    rw [← hce p]; simp [k]
  have hc0 (p : Fin 9) : transianicTriangleMatrix 6 t 0 (e p) = c₀ p := by
    rw [transianicTriangleMatrix_apply, transianicTriangleEdge_zero, hdiag p,
      ← diagramEdgeIndexZ_eq]; exact (hp_all p).1.1.2
  have hc1 (p : Fin 9) : transianicTriangleMatrix 6 t 1 (e p) = c₁ p := by
    rw [transianicTriangleMatrix_apply, transianicTriangleEdge_one, hdiag p,
      ← diagramEdgeIndexZ_eq]; exact (hp_all p).1.2
  have hc2 (p : Fin 9) : transianicTriangleMatrix 6 t 2 (e p) = c₂ p := by
    rw [transianicTriangleMatrix_apply, transianicTriangleEdge_two, hdiag p,
      ← diagramEdgeIndexZ_eq]; exact (hp_all p).2
  have hpow : (∏ q, (y ∘ e.symm) q ^ k q / (k q).factorial) =
      ∏ l : Fin 9, y l ^ m l / (m l).factorial :=
    (Fintype.prod_equiv e (fun p : Fin 9 ↦ y p ^ m p / (m p).factorial) _
      fun p ↦ by simp [k]).symm
  have hpoch_prod : (∏ l ∈ Finset.univ \ t.toFinset,
        (ascPochhammer ℝ (polygonalVertexExp t l k)).eval (a l)) =
      (ascPochhammer ℝ (m 0 + m 1 + m 4 + m 7)).eval (a w₀) *
        (ascPochhammer ℝ (m 2 + m 3 + m 4 + m 8)).eval (a w₁) *
        (ascPochhammer ℝ (m 5 + m 6 + m 7 + m 8)).eval (a w₂) := by
    rw [hsdiff, Finset.prod_insert (by simp [hw_ne.1, hw_ne.2.1]),
      Finset.prod_insert (by simp [hw_ne.2.2]), Finset.prod_singleton,
      hv_w0, hv_w1, hv_w2, mul_assoc]
  rw [polygonalTerm_apply, polygonalCoeff_apply, Finset.prod_mul_distrib, hsign_eq, hpoch_prod,
    hedge_eq 0 c₀ exp₀ hc0 (hexp m).1, hedge_eq 1 c₁ exp₁ hc1 (hexp m).2.1,
    hedge_eq 2 c₂ exp₂ hc2 (hexp m).2.2, hpow]; ring

private def cycTripleMatchB (r : ℕ) (master s : OrderedTriple 6) : Bool :=
  let ok (u : Fin 6) :=
    (u.1 + r) % 6 == s.i.1 || (u.1 + r) % 6 == s.j.1 || (u.1 + r) % 6 == s.k.1
  ok master.i && ok master.j && ok master.k

private theorem bf_six {D : ℕ} (r : ℕ) {master s : OrderedTriple 6} {a : Fin 6 → ℝ}
    {x : Fin 6 → EuclideanSpace ℝ (Fin D)} (h : cycTripleMatchB r master s = true) :
    basisFunction D s a x =
      basisFunction D master (permConfig (cycShift 6 ^ r) a) (permConfig (cycShift 6 ^ r) x) := by
  simp only [cycTripleMatchB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, or_assoc] at h
  rw [← cycAction_eq_of_vals_six r master s h.1.1 h.1.2 h.2, basisFunction_cycAction]

private theorem algCrossRatios_master_123 : algCrossRatios 6 ⟨0, 1, 2, by decide, by decide⟩ =
    [.quad 0 1 2 3, .quad 2 1 0 3, .quad 0 1 2 4, .quad 2 1 0 4, .cubic 0 1 2 3 4,
      .quad 0 1 2 5, .quad 2 1 0 5, .cubic 0 1 2 3 5, .cubic 0 1 2 4 5] := by
  simpa using algCrossRatios_six_eq ⟨0, 1, 2, by decide, by decide⟩ 3 4 5 1 1 1 (by decide)

private theorem algCrossRatios_master_124 : algCrossRatios 6 ⟨0, 1, 3, by decide, by decide⟩ =
    [.quad 3 0 1 2, .quad 1 0 3 2, .quad 0 1 3 4, .quad 3 1 0 4, .quad 0 1 2 4,
      .quad 0 1 3 5, .quad 3 1 0 5, .quad 0 1 2 5, .cubic 0 1 3 4 5] := by
  simpa using algCrossRatios_six_eq ⟨0, 1, 3, by decide, by decide⟩ 2 4 5 0 1 1 (by decide)

private def c123_0 : Fin 9 → ℤ := mkFin9 1 0 1 0 1 1 0 1 1
private def c123_1 : Fin 9 → ℤ := mkFin9 0 1 0 1 1 0 1 1 1
private def c123_2 : Fin 9 → ℤ := mkFin9 (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1)
private theorem c123_0_def : c123_0 = mkFin9 1 0 1 0 1 1 0 1 1 := rfl
private theorem c123_1_def : c123_1 = mkFin9 0 1 0 1 1 0 1 1 1 := rfl
private theorem c123_2_def : c123_2 = mkFin9 (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) := rfl

private theorem sum_c123 (m : Fin 9 → ℕ) :
    (∑ p : Fin 9, c123_0 p * (m p : ℤ)) = (m 0 : ℤ) + m 2 + m 4 + m 5 + m 7 + m 8 ∧
    (∑ p : Fin 9, c123_1 p * (m p : ℤ)) = (m 1 : ℤ) + m 3 + m 4 + m 6 + m 7 + m 8 ∧
    (∑ p : Fin 9, c123_2 p * (m p : ℤ)) =
      -(m 0 : ℤ) - m 1 - m 2 - m 3 - m 4 - m 5 - m 6 - m 7 - m 8 := by
  simp_rw [c123_0_def, c123_1_def, c123_2_def, sum_mkFin9_int]; exact ⟨by ring, by ring, by ring⟩

private def c124_0 : Fin 9 → ℤ := mkFin9 0 1 0 1 1 1 0 1 1
private def c124_1 : Fin 9 → ℤ := mkFin9 (-1) (-1) 1 0 0 0 1 0 1
private def c124_2 : Fin 9 → ℤ := mkFin9 1 0 (-1) (-1) 0 (-1) (-1) 0 (-1)
private theorem c124_0_def : c124_0 = mkFin9 0 1 0 1 1 1 0 1 1 := rfl
private theorem c124_1_def : c124_1 = mkFin9 (-1) (-1) 1 0 0 0 1 0 1 := rfl
private theorem c124_2_def : c124_2 = mkFin9 1 0 (-1) (-1) 0 (-1) (-1) 0 (-1) := rfl

private theorem sum_c124 (m : Fin 9 → ℕ) :
    (∑ p : Fin 9, c124_0 p * (m p : ℤ)) = (m 1 : ℤ) + m 3 + m 4 + m 5 + m 7 + m 8 ∧
    (∑ p : Fin 9, c124_1 p * (m p : ℤ)) = -(m 0 : ℤ) - m 1 + m 2 + m 6 + m 8 ∧
    (∑ p : Fin 9, c124_2 p * (m p : ℤ)) = (m 0 : ℤ) - m 2 - m 3 - m 5 - m 6 - m 8 := by
  simp_rw [c124_0_def, c124_1_def, c124_2_def, sum_mkFin9_int]; exact ⟨by ring, by ring, by ring⟩

/-! ### 1. Orbit $\{\mathbb{Z}_6 \circ \langle 123 \rangle\}$ (`Arxiv_1.tex:2519–2749`) -/

section Orbit123

/-- Paper-to-algorithm cross-ratio index equivalence for $\langle 234 \rangle$. -/
def paperToAlg_hex_234 :
    Fin 9 ≃ Fin (algCrossRatios 6 ⟨1, 2, 3, by decide, by decide⟩).length :=
  (permOf9 permA permAInv (by decide) (by decide)).trans
    (finCongr (by rw [length_algCrossRatios]))
private theorem val_paperToAlg_hex_234 (p : Fin 9) :
    (paperToAlg_hex_234 p : ℕ) = (permA p : ℕ) := rfl

/-- Explicit leg-factor formula for the hexagon triple $\langle 234 \rangle$. -/
theorem legFactor_hex_234 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    legFactor ⟨1, 2, 3, by decide, by decide⟩ a x =
      (sqDist x 1 2) ^ cycIntervalDualSum (D : ℝ) a 1 2 *
        (sqDist x 2 3) ^ cycIntervalDualSum (D : ℝ) a 2 3 *
        (sqDist x 3 1) ^ cycIntervalDualSum (D : ℝ) a 3 1 *
        (sqDist x 2 4) ^ (-a 4) * (sqDist x 2 5) ^ (-a 5) * (sqDist x 0 2) ^ (-a 0) := by
  rw [legFactor_six_eq _ a x ∅ {4, 5, 0} ∅ (by decide) (by decide) (by decide),
    Finset.prod_empty, Finset.prod_insert (by decide), Finset.prod_pair (by decide),
    sqDist_comm x 2 0]; ring

private theorem algCrossRatios_hex_234 : algCrossRatios 6 ⟨1, 2, 3, by decide, by decide⟩ =
    [.quad 1 2 3 0, .quad 3 2 1 0, .quad 1 2 3 4, .quad 3 2 1 4, .cubic 1 2 3 0 4,
      .quad 1 2 3 5, .quad 3 2 1 5, .cubic 1 2 3 0 5, .cubic 1 2 3 4 5] := by
  simpa using algCrossRatios_six_eq ⟨1, 2, 3, by decide, by decide⟩ 0 4 5 1 1 1 (by decide)

/-- Nine cross-ratios and $\langle 123 \rangle$ shift for $\langle 234 \rangle$. -/
theorem crossRatios_hex_234 {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec ⟨1, 2, 3, by decide, by decide⟩ x (paperToAlg_hex_234 0) =
        (sqDist x 1 2 * sqDist x 3 4) / (sqDist x 1 3 * sqDist x 2 4) ∧
      polygonalCrossRatioVec ⟨1, 2, 3, by decide, by decide⟩ x (paperToAlg_hex_234 1) =
        (sqDist x 2 3 * sqDist x 1 4) / (sqDist x 1 3 * sqDist x 2 4) ∧
      polygonalCrossRatioVec ⟨1, 2, 3, by decide, by decide⟩ x (paperToAlg_hex_234 2) =
        (sqDist x 1 2 * sqDist x 3 5) / (sqDist x 1 3 * sqDist x 2 5) ∧
      polygonalCrossRatioVec ⟨1, 2, 3, by decide, by decide⟩ x (paperToAlg_hex_234 3) =
        (sqDist x 2 3 * sqDist x 1 5) / (sqDist x 1 3 * sqDist x 2 5) ∧
      polygonalCrossRatioVec ⟨1, 2, 3, by decide, by decide⟩ x (paperToAlg_hex_234 4) =
        (sqDist x 1 2 * sqDist x 2 3 * sqDist x 4 5) /
          (sqDist x 1 3 * sqDist x 2 4 * sqDist x 2 5) ∧
      polygonalCrossRatioVec ⟨1, 2, 3, by decide, by decide⟩ x (paperToAlg_hex_234 5) =
        (sqDist x 1 2 * sqDist x 0 3) / (sqDist x 1 3 * sqDist x 0 2) ∧
      polygonalCrossRatioVec ⟨1, 2, 3, by decide, by decide⟩ x (paperToAlg_hex_234 6) =
        (sqDist x 2 3 * sqDist x 0 1) / (sqDist x 1 3 * sqDist x 0 2) ∧
      polygonalCrossRatioVec ⟨1, 2, 3, by decide, by decide⟩ x (paperToAlg_hex_234 7) =
        (sqDist x 1 2 * sqDist x 2 3 * sqDist x 0 4) /
          (sqDist x 1 3 * sqDist x 2 4 * sqDist x 0 2) ∧
      polygonalCrossRatioVec ⟨1, 2, 3, by decide, by decide⟩ x (paperToAlg_hex_234 8) =
        (sqDist x 1 2 * sqDist x 2 3 * sqDist x 0 5) /
          (sqDist x 0 2 * sqDist x 1 3 * sqDist x 2 5) ∧
      (∀ p : Fin 9, polygonalCrossRatioVec ⟨1, 2, 3, by decide, by decide⟩ x
          (paperToAlg_hex_234 p) =
        polygonalCrossRatioVec ⟨0, 1, 2, by decide, by decide⟩
          (permConfig (cycShift 6 ^ 1) x) (finCongr (by rw [length_algCrossRatios]) p)) :=
  let ht := algCrossRatios_hex_234; let he := val_paperToAlg_hex_234
  ⟨cq ht he 0 (by decide), cq ht he 1 (by decide), cq ht he 2 (by decide),
    cq ht he 3 (by decide), cc ht he 4 (by decide), cq ht he 5 (by decide),
    cq ht he 6 (by decide), cc ht he 7 (by decide), cc ht he 8 (by decide),
    cs ht algCrossRatios_master_123 he (he_id _) 1 (by decide)⟩

/-- Explicit 9-fold polygonal series for $\langle 234 \rangle$. -/
theorem polygonalFunction_hex_234 (D : ℝ) (a : Fin 6 → ℝ) (y : Fin 9 → ℝ) :
    polygonalFunction D ⟨1, 2, 3, by decide, by decide⟩ a (y ∘ (paperToAlg_hex_234).symm) =
      ∑' m : Fin 9 → ℕ,
        (∏ l : Fin 9, y l ^ m l / (m l).factorial) *
          (((ascPochhammer ℝ (m 0 + m 1 + m 4 + m 7)).eval (a 4) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4 + m 8)).eval (a 5) *
              (ascPochhammer ℝ (m 5 + m 6 + m 7 + m 8)).eval (a 0) *
              (-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3 + m 5 + m 6)) /
            (intPochhammer (1 + cycIntervalDualSum D a 1 2)
                ((m 0 : ℤ) + m 2 + m 4 + m 5 + m 7 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 2 3)
                ((m 1 : ℤ) + m 3 + m 4 + m 6 + m 7 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 3 1)
                (-(m 0 : ℤ) - m 1 - m 2 - m 3 - m 4 - m 5 - m 6 - m 7 - m 8))) :=
  polygonalFunction_six_eq algCrossRatios_hex_234 val_paperToAlg_hex_234 4 5 0
    c123_0 c123_1 c123_2 (by decide) sum_c123

/-- Cyclic basis-function relation for $\langle 234 \rangle$. -/
theorem basisFunction_hex_234 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D ⟨1, 2, 3, by decide, by decide⟩ a x =
      basisFunction D ⟨0, 1, 2, by decide, by decide⟩
        (permConfig (cycShift 6 ^ 1) a) (permConfig (cycShift 6 ^ 1) x) := bf_six 1 (by decide)

/-- Paper-to-algorithm cross-ratio index equivalence for $\langle 345 \rangle$. -/
def paperToAlg_hex_345 :
    Fin 9 ≃ Fin (algCrossRatios 6 ⟨2, 3, 4, by decide, by decide⟩).length :=
  (permOf9 permAInv permA (by decide) (by decide)).trans
    (finCongr (by rw [length_algCrossRatios]))
private theorem val_paperToAlg_hex_345 (p : Fin 9) :
    (paperToAlg_hex_345 p : ℕ) = (permAInv p : ℕ) := rfl

/-- Explicit leg-factor formula for the hexagon triple $\langle 345 \rangle$. -/
theorem legFactor_hex_345 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    legFactor ⟨2, 3, 4, by decide, by decide⟩ a x =
      (sqDist x 2 3) ^ cycIntervalDualSum (D : ℝ) a 2 3 *
        (sqDist x 3 4) ^ cycIntervalDualSum (D : ℝ) a 3 4 *
        (sqDist x 4 2) ^ cycIntervalDualSum (D : ℝ) a 4 2 *
        (sqDist x 3 5) ^ (-a 5) * (sqDist x 0 3) ^ (-a 0) * (sqDist x 1 3) ^ (-a 1) := by
  rw [legFactor_six_eq _ a x ∅ {5, 0, 1} ∅ (by decide) (by decide) (by decide),
    Finset.prod_empty, Finset.prod_insert (by decide), Finset.prod_pair (by decide),
    sqDist_comm x 3 0, sqDist_comm x 3 1]; ring

private theorem algCrossRatios_hex_345 : algCrossRatios 6 ⟨2, 3, 4, by decide, by decide⟩ =
    [.quad 2 3 4 0, .quad 4 3 2 0, .quad 2 3 4 1, .quad 4 3 2 1, .cubic 2 3 4 0 1,
      .quad 2 3 4 5, .quad 4 3 2 5, .cubic 2 3 4 0 5, .cubic 2 3 4 1 5] := by
  simpa using algCrossRatios_six_eq ⟨2, 3, 4, by decide, by decide⟩ 0 1 5 1 1 1 (by decide)

/-- Nine cross-ratios and $\langle 123 \rangle$ shift for $\langle 345 \rangle$. -/
theorem crossRatios_hex_345 {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec ⟨2, 3, 4, by decide, by decide⟩ x (paperToAlg_hex_345 0) =
        (sqDist x 2 3 * sqDist x 4 5) / (sqDist x 3 5 * sqDist x 2 4) ∧
      polygonalCrossRatioVec ⟨2, 3, 4, by decide, by decide⟩ x (paperToAlg_hex_345 1) =
        (sqDist x 3 4 * sqDist x 2 5) / (sqDist x 3 5 * sqDist x 2 4) ∧
      polygonalCrossRatioVec ⟨2, 3, 4, by decide, by decide⟩ x (paperToAlg_hex_345 2) =
        (sqDist x 2 3 * sqDist x 0 4) / (sqDist x 0 3 * sqDist x 2 4) ∧
      polygonalCrossRatioVec ⟨2, 3, 4, by decide, by decide⟩ x (paperToAlg_hex_345 3) =
        (sqDist x 3 4 * sqDist x 0 2) / (sqDist x 0 3 * sqDist x 2 4) ∧
      polygonalCrossRatioVec ⟨2, 3, 4, by decide, by decide⟩ x (paperToAlg_hex_345 4) =
        (sqDist x 2 3 * sqDist x 3 4 * sqDist x 0 5) /
          (sqDist x 0 3 * sqDist x 2 4 * sqDist x 3 5) ∧
      polygonalCrossRatioVec ⟨2, 3, 4, by decide, by decide⟩ x (paperToAlg_hex_345 5) =
        (sqDist x 2 3 * sqDist x 1 4) / (sqDist x 1 3 * sqDist x 2 4) ∧
      polygonalCrossRatioVec ⟨2, 3, 4, by decide, by decide⟩ x (paperToAlg_hex_345 6) =
        (sqDist x 3 4 * sqDist x 1 2) / (sqDist x 1 3 * sqDist x 2 4) ∧
      polygonalCrossRatioVec ⟨2, 3, 4, by decide, by decide⟩ x (paperToAlg_hex_345 7) =
        (sqDist x 2 3 * sqDist x 3 4 * sqDist x 1 5) /
          (sqDist x 1 3 * sqDist x 2 4 * sqDist x 3 5) ∧
      polygonalCrossRatioVec ⟨2, 3, 4, by decide, by decide⟩ x (paperToAlg_hex_345 8) =
        (sqDist x 0 1 * sqDist x 2 3 * sqDist x 3 4) /
          (sqDist x 0 3 * sqDist x 1 3 * sqDist x 2 4) ∧
      (∀ p : Fin 9, polygonalCrossRatioVec ⟨2, 3, 4, by decide, by decide⟩ x
          (paperToAlg_hex_345 p) =
        polygonalCrossRatioVec ⟨0, 1, 2, by decide, by decide⟩
          (permConfig (cycShift 6 ^ 2) x) (finCongr (by rw [length_algCrossRatios]) p)) :=
  let ht := algCrossRatios_hex_345; let he := val_paperToAlg_hex_345
  ⟨cq ht he 0 (by decide), cq ht he 1 (by decide), cq ht he 2 (by decide),
    cq ht he 3 (by decide), cc ht he 4 (by decide), cq ht he 5 (by decide),
    cq ht he 6 (by decide), cc ht he 7 (by decide), cc ht he 8 (by decide),
    cs ht algCrossRatios_master_123 he (he_id _) 2 (by decide)⟩

/-- Explicit 9-fold polygonal series for $\langle 345 \rangle$. -/
theorem polygonalFunction_hex_345 (D : ℝ) (a : Fin 6 → ℝ) (y : Fin 9 → ℝ) :
    polygonalFunction D ⟨2, 3, 4, by decide, by decide⟩ a (y ∘ (paperToAlg_hex_345).symm) =
      ∑' m : Fin 9 → ℕ,
        (∏ l : Fin 9, y l ^ m l / (m l).factorial) *
          (((ascPochhammer ℝ (m 0 + m 1 + m 4 + m 7)).eval (a 5) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4 + m 8)).eval (a 0) *
              (ascPochhammer ℝ (m 5 + m 6 + m 7 + m 8)).eval (a 1) *
              (-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3 + m 5 + m 6)) /
            (intPochhammer (1 + cycIntervalDualSum D a 2 3)
                ((m 0 : ℤ) + m 2 + m 4 + m 5 + m 7 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 3 4)
                ((m 1 : ℤ) + m 3 + m 4 + m 6 + m 7 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 4 2)
                (-(m 0 : ℤ) - m 1 - m 2 - m 3 - m 4 - m 5 - m 6 - m 7 - m 8))) :=
  polygonalFunction_six_eq algCrossRatios_hex_345 val_paperToAlg_hex_345 5 0 1
    c123_0 c123_1 c123_2 (by decide) sum_c123

/-- Cyclic basis-function relation for $\langle 345 \rangle$. -/
theorem basisFunction_hex_345 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D ⟨2, 3, 4, by decide, by decide⟩ a x =
      basisFunction D ⟨0, 1, 2, by decide, by decide⟩
        (permConfig (cycShift 6 ^ 2) a) (permConfig (cycShift 6 ^ 2) x) := bf_six 2 (by decide)

/-- Paper-to-algorithm cross-ratio index equivalence for $\langle 456 \rangle$. -/
def paperToAlg_hex_456 :
    Fin 9 ≃ Fin (algCrossRatios 6 ⟨3, 4, 5, by decide, by decide⟩).length :=
  finCongr (by rw [length_algCrossRatios])
private theorem val_paperToAlg_hex_456 (p : Fin 9) :
    (paperToAlg_hex_456 p : ℕ) = (id p : ℕ) := rfl

/-- Explicit leg-factor formula for the hexagon triple $\langle 456 \rangle$. -/
theorem legFactor_hex_456 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    legFactor ⟨3, 4, 5, by decide, by decide⟩ a x =
      (sqDist x 3 4) ^ cycIntervalDualSum (D : ℝ) a 3 4 *
        (sqDist x 4 5) ^ cycIntervalDualSum (D : ℝ) a 4 5 *
        (sqDist x 5 3) ^ cycIntervalDualSum (D : ℝ) a 5 3 *
        (sqDist x 0 4) ^ (-a 0) * (sqDist x 1 4) ^ (-a 1) * (sqDist x 2 4) ^ (-a 2) := by
  rw [legFactor_six_eq _ a x ∅ {0, 1, 2} ∅ (by decide) (by decide) (by decide),
    Finset.prod_empty, Finset.prod_insert (by decide), Finset.prod_pair (by decide),
    sqDist_comm x 4 0, sqDist_comm x 4 1, sqDist_comm x 4 2]; ring

private theorem algCrossRatios_hex_456 : algCrossRatios 6 ⟨3, 4, 5, by decide, by decide⟩ =
    [.quad 3 4 5 0, .quad 5 4 3 0, .quad 3 4 5 1, .quad 5 4 3 1, .cubic 3 4 5 0 1,
      .quad 3 4 5 2, .quad 5 4 3 2, .cubic 3 4 5 0 2, .cubic 3 4 5 1 2] := by
  simpa using algCrossRatios_six_eq ⟨3, 4, 5, by decide, by decide⟩ 0 1 2 1 1 1 (by decide)

/-- Nine cross-ratios and $\langle 123 \rangle$ shift for $\langle 456 \rangle$. -/
theorem crossRatios_hex_456 {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec ⟨3, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_456 0) =
        (sqDist x 3 4 * sqDist x 0 5) / (sqDist x 3 5 * sqDist x 0 4) ∧
      polygonalCrossRatioVec ⟨3, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_456 1) =
        (sqDist x 4 5 * sqDist x 0 3) / (sqDist x 3 5 * sqDist x 0 4) ∧
      polygonalCrossRatioVec ⟨3, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_456 2) =
        (sqDist x 3 4 * sqDist x 1 5) / (sqDist x 3 5 * sqDist x 1 4) ∧
      polygonalCrossRatioVec ⟨3, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_456 3) =
        (sqDist x 4 5 * sqDist x 1 3) / (sqDist x 3 5 * sqDist x 1 4) ∧
      polygonalCrossRatioVec ⟨3, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_456 4) =
        (sqDist x 3 4 * sqDist x 4 5 * sqDist x 0 1) /
          (sqDist x 0 4 * sqDist x 1 4 * sqDist x 3 5) ∧
      polygonalCrossRatioVec ⟨3, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_456 5) =
        (sqDist x 3 4 * sqDist x 2 5) / (sqDist x 3 5 * sqDist x 2 4) ∧
      polygonalCrossRatioVec ⟨3, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_456 6) =
        (sqDist x 4 5 * sqDist x 2 3) / (sqDist x 3 5 * sqDist x 2 4) ∧
      polygonalCrossRatioVec ⟨3, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_456 7) =
        (sqDist x 0 2 * sqDist x 3 4 * sqDist x 4 5) /
          (sqDist x 0 4 * sqDist x 2 4 * sqDist x 3 5) ∧
      polygonalCrossRatioVec ⟨3, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_456 8) =
        (sqDist x 1 2 * sqDist x 3 4 * sqDist x 4 5) /
          (sqDist x 3 5 * sqDist x 1 4 * sqDist x 2 4) ∧
      (∀ p : Fin 9, polygonalCrossRatioVec ⟨3, 4, 5, by decide, by decide⟩ x
          (paperToAlg_hex_456 p) =
        polygonalCrossRatioVec ⟨0, 1, 2, by decide, by decide⟩
          (permConfig (cycShift 6 ^ 3) x) (finCongr (by rw [length_algCrossRatios]) p)) :=
  let ht := algCrossRatios_hex_456; let he := val_paperToAlg_hex_456
  ⟨cq ht he 0 (by decide), cq ht he 1 (by decide), cq ht he 2 (by decide),
    cq ht he 3 (by decide), cc ht he 4 (by decide), cq ht he 5 (by decide),
    cq ht he 6 (by decide), cc ht he 7 (by decide), cc ht he 8 (by decide),
    cs ht algCrossRatios_master_123 he (he_id _) 3 (by decide)⟩

/-- Explicit 9-fold polygonal series for $\langle 456 \rangle$. -/
theorem polygonalFunction_hex_456 (D : ℝ) (a : Fin 6 → ℝ) (y : Fin 9 → ℝ) :
    polygonalFunction D ⟨3, 4, 5, by decide, by decide⟩ a (y ∘ (paperToAlg_hex_456).symm) =
      ∑' m : Fin 9 → ℕ,
        (∏ l : Fin 9, y l ^ m l / (m l).factorial) *
          (((ascPochhammer ℝ (m 0 + m 1 + m 4 + m 7)).eval (a 0) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4 + m 8)).eval (a 1) *
              (ascPochhammer ℝ (m 5 + m 6 + m 7 + m 8)).eval (a 2) *
              (-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3 + m 5 + m 6)) /
            (intPochhammer (1 + cycIntervalDualSum D a 3 4)
                ((m 0 : ℤ) + m 2 + m 4 + m 5 + m 7 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 4 5)
                ((m 1 : ℤ) + m 3 + m 4 + m 6 + m 7 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 5 3)
                (-(m 0 : ℤ) - m 1 - m 2 - m 3 - m 4 - m 5 - m 6 - m 7 - m 8))) :=
  polygonalFunction_six_eq algCrossRatios_hex_456 val_paperToAlg_hex_456 0 1 2
    c123_0 c123_1 c123_2 (by decide) sum_c123

/-- Cyclic basis-function relation for $\langle 456 \rangle$. -/
theorem basisFunction_hex_456 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D ⟨3, 4, 5, by decide, by decide⟩ a x =
      basisFunction D ⟨0, 1, 2, by decide, by decide⟩
        (permConfig (cycShift 6 ^ 3) a) (permConfig (cycShift 6 ^ 3) x) := bf_six 3 (by decide)

/-- Paper-to-algorithm cross-ratio index equivalence for $\langle 156 \rangle$. -/
def paperToAlg_hex_156 :
    Fin 9 ≃ Fin (algCrossRatios 6 ⟨0, 4, 5, by decide, by decide⟩).length :=
  finCongr (by rw [length_algCrossRatios])
private theorem val_paperToAlg_hex_156 (p : Fin 9) :
    (paperToAlg_hex_156 p : ℕ) = (id p : ℕ) := rfl

/-- Explicit leg-factor formula for the hexagon triple $\langle 156 \rangle$. -/
theorem legFactor_hex_156 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    legFactor ⟨0, 4, 5, by decide, by decide⟩ a x =
      (sqDist x 4 5) ^ cycIntervalDualSum (D : ℝ) a 4 5 *
        (sqDist x 5 0) ^ cycIntervalDualSum (D : ℝ) a 5 0 *
        (sqDist x 0 4) ^ cycIntervalDualSum (D : ℝ) a 0 4 *
        (sqDist x 1 5) ^ (-a 1) * (sqDist x 2 5) ^ (-a 2) * (sqDist x 3 5) ^ (-a 3) := by
  rw [legFactor_six_eq _ a x ∅ ∅ {1, 2, 3} (by decide) (by decide) (by decide),
    Finset.prod_empty, Finset.prod_insert (by decide), Finset.prod_pair (by decide),
    sqDist_comm x 5 1, sqDist_comm x 5 2, sqDist_comm x 5 3]; ring

private theorem algCrossRatios_hex_156 : algCrossRatios 6 ⟨0, 4, 5, by decide, by decide⟩ =
    [.quad 4 5 0 1, .quad 0 5 4 1, .quad 4 5 0 2, .quad 0 5 4 2, .cubic 4 5 0 1 2,
      .quad 4 5 0 3, .quad 0 5 4 3, .cubic 4 5 0 1 3, .cubic 4 5 0 2 3] := by
  simpa using algCrossRatios_six_eq ⟨0, 4, 5, by decide, by decide⟩ 1 2 3 2 2 2 (by decide)

/-- Nine cross-ratios and $\langle 123 \rangle$ shift for $\langle 156 \rangle$. -/
theorem crossRatios_hex_156 {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec ⟨0, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_156 0) =
        (sqDist x 4 5 * sqDist x 0 1) / (sqDist x 1 5 * sqDist x 0 4) ∧
      polygonalCrossRatioVec ⟨0, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_156 1) =
        (sqDist x 0 5 * sqDist x 1 4) / (sqDist x 1 5 * sqDist x 0 4) ∧
      polygonalCrossRatioVec ⟨0, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_156 2) =
        (sqDist x 4 5 * sqDist x 0 2) / (sqDist x 2 5 * sqDist x 0 4) ∧
      polygonalCrossRatioVec ⟨0, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_156 3) =
        (sqDist x 0 5 * sqDist x 2 4) / (sqDist x 2 5 * sqDist x 0 4) ∧
      polygonalCrossRatioVec ⟨0, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_156 4) =
        (sqDist x 4 5 * sqDist x 0 5 * sqDist x 1 2) /
          (sqDist x 0 4 * sqDist x 1 5 * sqDist x 2 5) ∧
      polygonalCrossRatioVec ⟨0, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_156 5) =
        (sqDist x 4 5 * sqDist x 0 3) / (sqDist x 3 5 * sqDist x 0 4) ∧
      polygonalCrossRatioVec ⟨0, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_156 6) =
        (sqDist x 0 5 * sqDist x 3 4) / (sqDist x 3 5 * sqDist x 0 4) ∧
      polygonalCrossRatioVec ⟨0, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_156 7) =
        (sqDist x 1 3 * sqDist x 4 5 * sqDist x 0 5) /
          (sqDist x 0 4 * sqDist x 1 5 * sqDist x 3 5) ∧
      polygonalCrossRatioVec ⟨0, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_156 8) =
        (sqDist x 2 3 * sqDist x 4 5 * sqDist x 0 5) /
          (sqDist x 3 5 * sqDist x 0 4 * sqDist x 2 5) ∧
      (∀ p : Fin 9, polygonalCrossRatioVec ⟨0, 4, 5, by decide, by decide⟩ x
          (paperToAlg_hex_156 p) =
        polygonalCrossRatioVec ⟨0, 1, 2, by decide, by decide⟩
          (permConfig (cycShift 6 ^ 4) x) (finCongr (by rw [length_algCrossRatios]) p)) :=
  let ht := algCrossRatios_hex_156; let he := val_paperToAlg_hex_156
  ⟨cq ht he 0 (by decide), cq ht he 1 (by decide), cq ht he 2 (by decide),
    cq ht he 3 (by decide), cc ht he 4 (by decide), cq ht he 5 (by decide),
    cq ht he 6 (by decide), cc ht he 7 (by decide), cc ht he 8 (by decide),
    cs ht algCrossRatios_master_123 he (he_id _) 4 (by decide)⟩

/-- Explicit 9-fold polygonal series for $\langle 156 \rangle$. -/
theorem polygonalFunction_hex_156 (D : ℝ) (a : Fin 6 → ℝ) (y : Fin 9 → ℝ) :
    polygonalFunction D ⟨0, 4, 5, by decide, by decide⟩ a (y ∘ (paperToAlg_hex_156).symm) =
      ∑' m : Fin 9 → ℕ,
        (∏ l : Fin 9, y l ^ m l / (m l).factorial) *
          (((ascPochhammer ℝ (m 0 + m 1 + m 4 + m 7)).eval (a 1) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4 + m 8)).eval (a 2) *
              (ascPochhammer ℝ (m 5 + m 6 + m 7 + m 8)).eval (a 3) *
              (-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3 + m 5 + m 6)) /
            (intPochhammer (1 + cycIntervalDualSum D a 4 5)
                ((m 0 : ℤ) + m 2 + m 4 + m 5 + m 7 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 5 0)
                ((m 1 : ℤ) + m 3 + m 4 + m 6 + m 7 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 0 4)
                (-(m 0 : ℤ) - m 1 - m 2 - m 3 - m 4 - m 5 - m 6 - m 7 - m 8))) :=
  (polygonalFunction_six_eq algCrossRatios_hex_156 val_paperToAlg_hex_156 1 2 3 c123_2 c123_0
    c123_1 (by decide) fun m ↦ ⟨(sum_c123 m).2.2, (sum_c123 m).1, (sum_c123 m).2.1⟩).trans
    (tsum_congr fun m ↦ by ring)

/-- Cyclic basis-function relation for $\langle 156 \rangle$. -/
theorem basisFunction_hex_156 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D ⟨0, 4, 5, by decide, by decide⟩ a x =
      basisFunction D ⟨0, 1, 2, by decide, by decide⟩
        (permConfig (cycShift 6 ^ 4) a) (permConfig (cycShift 6 ^ 4) x) := bf_six 4 (by decide)

/-- Paper-to-algorithm cross-ratio index equivalence for $\langle 126 \rangle$. -/
def paperToAlg_hex_126 :
    Fin 9 ≃ Fin (algCrossRatios 6 ⟨0, 1, 5, by decide, by decide⟩).length :=
  finCongr (by rw [length_algCrossRatios])
private theorem val_paperToAlg_hex_126 (p : Fin 9) :
    (paperToAlg_hex_126 p : ℕ) = (id p : ℕ) := rfl

/-- Explicit leg-factor formula for the hexagon triple $\langle 126 \rangle$. -/
theorem legFactor_hex_126 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    legFactor ⟨0, 1, 5, by decide, by decide⟩ a x =
      (sqDist x 5 0) ^ cycIntervalDualSum (D : ℝ) a 5 0 *
        (sqDist x 0 1) ^ cycIntervalDualSum (D : ℝ) a 0 1 *
        (sqDist x 1 5) ^ cycIntervalDualSum (D : ℝ) a 1 5 *
        (sqDist x 0 2) ^ (-a 2) * (sqDist x 0 3) ^ (-a 3) * (sqDist x 0 4) ^ (-a 4) := by
  rw [legFactor_six_eq _ a x {2, 3, 4} ∅ ∅ (by decide) (by decide) (by decide),
    Finset.prod_empty, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; ring

private theorem algCrossRatios_hex_126 : algCrossRatios 6 ⟨0, 1, 5, by decide, by decide⟩ =
    [.quad 5 0 1 2, .quad 1 0 5 2, .quad 5 0 1 3, .quad 1 0 5 3, .cubic 5 0 1 2 3,
      .quad 5 0 1 4, .quad 1 0 5 4, .cubic 5 0 1 2 4, .cubic 5 0 1 3 4] := by
  simpa using algCrossRatios_six_eq ⟨0, 1, 5, by decide, by decide⟩ 2 3 4 0 0 0 (by decide)

/-- Nine cross-ratios and $\langle 123 \rangle$ shift for $\langle 126 \rangle$. -/
theorem crossRatios_hex_126 {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec ⟨0, 1, 5, by decide, by decide⟩ x (paperToAlg_hex_126 0) =
        (sqDist x 0 5 * sqDist x 1 2) / (sqDist x 1 5 * sqDist x 0 2) ∧
      polygonalCrossRatioVec ⟨0, 1, 5, by decide, by decide⟩ x (paperToAlg_hex_126 1) =
        (sqDist x 2 5 * sqDist x 0 1) / (sqDist x 1 5 * sqDist x 0 2) ∧
      polygonalCrossRatioVec ⟨0, 1, 5, by decide, by decide⟩ x (paperToAlg_hex_126 2) =
        (sqDist x 0 5 * sqDist x 1 3) / (sqDist x 1 5 * sqDist x 0 3) ∧
      polygonalCrossRatioVec ⟨0, 1, 5, by decide, by decide⟩ x (paperToAlg_hex_126 3) =
        (sqDist x 3 5 * sqDist x 0 1) / (sqDist x 1 5 * sqDist x 0 3) ∧
      polygonalCrossRatioVec ⟨0, 1, 5, by decide, by decide⟩ x (paperToAlg_hex_126 4) =
        (sqDist x 0 1 * sqDist x 2 3 * sqDist x 0 5) /
          (sqDist x 0 2 * sqDist x 1 5 * sqDist x 0 3) ∧
      polygonalCrossRatioVec ⟨0, 1, 5, by decide, by decide⟩ x (paperToAlg_hex_126 5) =
        (sqDist x 0 5 * sqDist x 1 4) / (sqDist x 1 5 * sqDist x 0 4) ∧
      polygonalCrossRatioVec ⟨0, 1, 5, by decide, by decide⟩ x (paperToAlg_hex_126 6) =
        (sqDist x 0 1 * sqDist x 4 5) / (sqDist x 1 5 * sqDist x 0 4) ∧
      polygonalCrossRatioVec ⟨0, 1, 5, by decide, by decide⟩ x (paperToAlg_hex_126 7) =
        (sqDist x 0 1 * sqDist x 2 4 * sqDist x 0 5) /
          (sqDist x 0 4 * sqDist x 1 5 * sqDist x 0 2) ∧
      polygonalCrossRatioVec ⟨0, 1, 5, by decide, by decide⟩ x (paperToAlg_hex_126 8) =
        (sqDist x 3 4 * sqDist x 0 1 * sqDist x 0 5) /
          (sqDist x 0 3 * sqDist x 0 4 * sqDist x 1 5) ∧
      (∀ p : Fin 9, polygonalCrossRatioVec ⟨0, 1, 5, by decide, by decide⟩ x
          (paperToAlg_hex_126 p) =
        polygonalCrossRatioVec ⟨0, 1, 2, by decide, by decide⟩
          (permConfig (cycShift 6 ^ 5) x) (finCongr (by rw [length_algCrossRatios]) p)) :=
  let ht := algCrossRatios_hex_126; let he := val_paperToAlg_hex_126
  ⟨cq ht he 0 (by decide), cq ht he 1 (by decide), cq ht he 2 (by decide),
    cq ht he 3 (by decide), cc ht he 4 (by decide), cq ht he 5 (by decide),
    cq ht he 6 (by decide), cc ht he 7 (by decide), cc ht he 8 (by decide),
    cs ht algCrossRatios_master_123 he (he_id _) 5 (by decide)⟩

/-- Explicit 9-fold polygonal series for $\langle 126 \rangle$. -/
theorem polygonalFunction_hex_126 (D : ℝ) (a : Fin 6 → ℝ) (y : Fin 9 → ℝ) :
    polygonalFunction D ⟨0, 1, 5, by decide, by decide⟩ a (y ∘ (paperToAlg_hex_126).symm) =
      ∑' m : Fin 9 → ℕ,
        (∏ l : Fin 9, y l ^ m l / (m l).factorial) *
          (((ascPochhammer ℝ (m 0 + m 1 + m 4 + m 7)).eval (a 2) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4 + m 8)).eval (a 3) *
              (ascPochhammer ℝ (m 5 + m 6 + m 7 + m 8)).eval (a 4) *
              (-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3 + m 5 + m 6)) /
            (intPochhammer (1 + cycIntervalDualSum D a 5 0)
                ((m 0 : ℤ) + m 2 + m 4 + m 5 + m 7 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 0 1)
                ((m 1 : ℤ) + m 3 + m 4 + m 6 + m 7 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 1 5)
                (-(m 0 : ℤ) - m 1 - m 2 - m 3 - m 4 - m 5 - m 6 - m 7 - m 8))) :=
  (polygonalFunction_six_eq algCrossRatios_hex_126 val_paperToAlg_hex_126 2 3 4 c123_1 c123_2
    c123_0 (by decide) fun m ↦ ⟨(sum_c123 m).2.1, (sum_c123 m).2.2, (sum_c123 m).1⟩).trans
    (tsum_congr fun m ↦ by ring)

/-- Cyclic basis-function relation for $\langle 126 \rangle$. -/
theorem basisFunction_hex_126 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D ⟨0, 1, 5, by decide, by decide⟩ a x =
      basisFunction D ⟨0, 1, 2, by decide, by decide⟩
        (permConfig (cycShift 6 ^ 5) a) (permConfig (cycShift 6 ^ 5) x) := bf_six 5 (by decide)

end Orbit123

/-! ### 2. Orbit $\{\mathbb{Z}_6 \circ \langle 124 \rangle\}$ (`Arxiv_1.tex:2750–2976`) -/

section Orbit124

/-- Paper-to-algorithm cross-ratio index equivalence for $\langle 235 \rangle$. -/
def paperToAlg_hex_235 :
    Fin 9 ≃ Fin (algCrossRatios 6 ⟨1, 2, 4, by decide, by decide⟩).length :=
  (permOf9 permC permCInv (by decide) (by decide)).trans
    (finCongr (by rw [length_algCrossRatios]))
private theorem val_paperToAlg_hex_235 (p : Fin 9) :
    (paperToAlg_hex_235 p : ℕ) = (permC p : ℕ) := rfl

/-- Explicit leg-factor formula for the hexagon triple $\langle 235 \rangle$. -/
theorem legFactor_hex_235 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    legFactor ⟨1, 2, 4, by decide, by decide⟩ a x =
      (sqDist x 1 2) ^ cycIntervalDualSum (D : ℝ) a 1 2 *
        (sqDist x 2 4) ^ cycIntervalDualSum (D : ℝ) a 2 4 *
        (sqDist x 4 1) ^ cycIntervalDualSum (D : ℝ) a 4 1 *
        (sqDist x 1 3) ^ (-a 3) * (sqDist x 2 5) ^ (-a 5) * (sqDist x 0 2) ^ (-a 0) := by
  rw [legFactor_six_eq _ a x {3} {5, 0} ∅ (by decide) (by decide) (by decide),
    Finset.prod_singleton, Finset.prod_pair (by decide), Finset.prod_empty,
    sqDist_comm x 2 0]; ring

private theorem algCrossRatios_hex_235 : algCrossRatios 6 ⟨1, 2, 4, by decide, by decide⟩ =
    [.quad 1 2 4 0, .quad 4 2 1 0, .quad 4 1 2 3, .quad 2 1 4 3, .quad 2 1 0 3,
      .quad 1 2 4 5, .quad 4 2 1 5, .cubic 1 2 4 0 5, .quad 1 2 3 5] := by
  simpa using algCrossRatios_six_eq ⟨1, 2, 4, by decide, by decide⟩ 0 3 5 1 0 1 (by decide)

/-- Nine cross-ratios and $\langle 124 \rangle$ shift for $\langle 235 \rangle$. -/
theorem crossRatios_hex_235 {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec ⟨1, 2, 4, by decide, by decide⟩ x (paperToAlg_hex_235 0) =
        (sqDist x 2 3 * sqDist x 1 4) / (sqDist x 2 4 * sqDist x 1 3) ∧
      polygonalCrossRatioVec ⟨1, 2, 4, by decide, by decide⟩ x (paperToAlg_hex_235 1) =
        (sqDist x 1 2 * sqDist x 3 4) / (sqDist x 2 4 * sqDist x 1 3) ∧
      polygonalCrossRatioVec ⟨1, 2, 4, by decide, by decide⟩ x (paperToAlg_hex_235 2) =
        (sqDist x 2 4 * sqDist x 1 5) / (sqDist x 2 5 * sqDist x 1 4) ∧
      polygonalCrossRatioVec ⟨1, 2, 4, by decide, by decide⟩ x (paperToAlg_hex_235 3) =
        (sqDist x 1 2 * sqDist x 4 5) / (sqDist x 2 5 * sqDist x 1 4) ∧
      polygonalCrossRatioVec ⟨1, 2, 4, by decide, by decide⟩ x (paperToAlg_hex_235 4) =
        (sqDist x 1 2 * sqDist x 3 5) / (sqDist x 1 3 * sqDist x 2 5) ∧
      polygonalCrossRatioVec ⟨1, 2, 4, by decide, by decide⟩ x (paperToAlg_hex_235 5) =
        (sqDist x 1 2 * sqDist x 0 4) / (sqDist x 1 4 * sqDist x 0 2) ∧
      polygonalCrossRatioVec ⟨1, 2, 4, by decide, by decide⟩ x (paperToAlg_hex_235 6) =
        (sqDist x 2 4 * sqDist x 0 1) / (sqDist x 1 4 * sqDist x 0 2) ∧
      polygonalCrossRatioVec ⟨1, 2, 4, by decide, by decide⟩ x (paperToAlg_hex_235 7) =
        (sqDist x 1 2 * sqDist x 0 3) / (sqDist x 1 3 * sqDist x 0 2) ∧
      polygonalCrossRatioVec ⟨1, 2, 4, by decide, by decide⟩ x (paperToAlg_hex_235 8) =
        (sqDist x 1 2 * sqDist x 2 4 * sqDist x 0 5) /
          (sqDist x 1 4 * sqDist x 2 5 * sqDist x 0 2) ∧
      (∀ p : Fin 9, polygonalCrossRatioVec ⟨1, 2, 4, by decide, by decide⟩ x
          (paperToAlg_hex_235 p) =
        polygonalCrossRatioVec ⟨0, 1, 3, by decide, by decide⟩ (permConfig (cycShift 6 ^ 1) x)
          (finCongr (by rw [length_algCrossRatios]) (Equiv.swap (2 : Fin 9) 3 p))) :=
  let ht := algCrossRatios_hex_235; let he := val_paperToAlg_hex_235
  ⟨cq ht he 0 (by decide), cq ht he 1 (by decide), cq ht he 2 (by decide),
    cq ht he 3 (by decide), cq ht he 4 (by decide), cq ht he 5 (by decide),
    cq ht he 6 (by decide), cq ht he 7 (by decide), cc ht he 8 (by decide),
    cs ht algCrossRatios_master_124 he (he_swap23 _) 1 (by decide)⟩

/-- Explicit 9-fold polygonal series for $\langle 235 \rangle$. -/
theorem polygonalFunction_hex_235 (D : ℝ) (a : Fin 6 → ℝ) (y : Fin 9 → ℝ) :
    polygonalFunction D ⟨1, 2, 4, by decide, by decide⟩ a (y ∘ (paperToAlg_hex_235).symm) =
      ∑' m : Fin 9 → ℕ,
        (∏ l : Fin 9, y l ^ m l / (m l).factorial) *
          (((ascPochhammer ℝ (m 0 + m 1 + m 4 + m 7)).eval (a 3) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4 + m 8)).eval (a 5) *
              (ascPochhammer ℝ (m 5 + m 6 + m 7 + m 8)).eval (a 0) *
              (-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3 + m 5 + m 6)) /
            (intPochhammer (1 + cycIntervalDualSum D a 1 2)
                ((m 1 : ℤ) + m 3 + m 4 + m 5 + m 7 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 2 4)
                (-(m 0 : ℤ) - m 1 + m 2 + m 6 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 4 1)
                ((m 0 : ℤ) - m 2 - m 3 - m 5 - m 6 - m 8))) :=
  polygonalFunction_six_eq algCrossRatios_hex_235 val_paperToAlg_hex_235 3 5 0
    c124_0 c124_1 c124_2 (by decide) sum_c124

/-- Cyclic basis-function relation for $\langle 235 \rangle$. -/
theorem basisFunction_hex_235 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D ⟨1, 2, 4, by decide, by decide⟩ a x =
      basisFunction D ⟨0, 1, 3, by decide, by decide⟩
        (permConfig (cycShift 6 ^ 1) a) (permConfig (cycShift 6 ^ 1) x) := bf_six 1 (by decide)

/-- Paper-to-algorithm cross-ratio index equivalence for $\langle 346 \rangle$. -/
def paperToAlg_hex_346 :
    Fin 9 ≃ Fin (algCrossRatios 6 ⟨2, 3, 5, by decide, by decide⟩).length :=
  (permOf9 permD permDInv (by decide) (by decide)).trans
    (finCongr (by rw [length_algCrossRatios]))
private theorem val_paperToAlg_hex_346 (p : Fin 9) :
    (paperToAlg_hex_346 p : ℕ) = (permD p : ℕ) := rfl

/-- Explicit leg-factor formula for the hexagon triple $\langle 346 \rangle$. -/
theorem legFactor_hex_346 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    legFactor ⟨2, 3, 5, by decide, by decide⟩ a x =
      (sqDist x 2 3) ^ cycIntervalDualSum (D : ℝ) a 2 3 *
        (sqDist x 3 5) ^ cycIntervalDualSum (D : ℝ) a 3 5 *
        (sqDist x 5 2) ^ cycIntervalDualSum (D : ℝ) a 5 2 *
        (sqDist x 2 4) ^ (-a 4) * (sqDist x 0 3) ^ (-a 0) * (sqDist x 1 3) ^ (-a 1) := by
  rw [legFactor_six_eq _ a x {4} {0, 1} ∅ (by decide) (by decide) (by decide),
    Finset.prod_singleton, Finset.prod_pair (by decide), Finset.prod_empty,
    sqDist_comm x 3 0, sqDist_comm x 3 1]; ring

private theorem algCrossRatios_hex_346 : algCrossRatios 6 ⟨2, 3, 5, by decide, by decide⟩ =
    [.quad 2 3 5 0, .quad 5 3 2 0, .quad 2 3 5 1, .quad 5 3 2 1, .cubic 2 3 5 0 1,
      .quad 5 2 3 4, .quad 3 2 5 4, .quad 3 2 0 4, .quad 3 2 1 4] := by
  simpa using algCrossRatios_six_eq ⟨2, 3, 5, by decide, by decide⟩ 0 1 4 1 1 0 (by decide)

/-- Nine cross-ratios and $\langle 124 \rangle$ shift for $\langle 346 \rangle$. -/
theorem crossRatios_hex_346 {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec ⟨2, 3, 5, by decide, by decide⟩ x (paperToAlg_hex_346 0) =
        (sqDist x 3 4 * sqDist x 2 5) / (sqDist x 3 5 * sqDist x 2 4) ∧
      polygonalCrossRatioVec ⟨2, 3, 5, by decide, by decide⟩ x (paperToAlg_hex_346 1) =
        (sqDist x 2 3 * sqDist x 4 5) / (sqDist x 3 5 * sqDist x 2 4) ∧
      polygonalCrossRatioVec ⟨2, 3, 5, by decide, by decide⟩ x (paperToAlg_hex_346 2) =
        (sqDist x 3 5 * sqDist x 0 2) / (sqDist x 0 3 * sqDist x 2 5) ∧
      polygonalCrossRatioVec ⟨2, 3, 5, by decide, by decide⟩ x (paperToAlg_hex_346 3) =
        (sqDist x 2 3 * sqDist x 0 5) / (sqDist x 0 3 * sqDist x 2 5) ∧
      polygonalCrossRatioVec ⟨2, 3, 5, by decide, by decide⟩ x (paperToAlg_hex_346 4) =
        (sqDist x 2 3 * sqDist x 0 4) / (sqDist x 2 4 * sqDist x 0 3) ∧
      polygonalCrossRatioVec ⟨2, 3, 5, by decide, by decide⟩ x (paperToAlg_hex_346 5) =
        (sqDist x 2 3 * sqDist x 1 5) / (sqDist x 2 5 * sqDist x 1 3) ∧
      polygonalCrossRatioVec ⟨2, 3, 5, by decide, by decide⟩ x (paperToAlg_hex_346 6) =
        (sqDist x 3 5 * sqDist x 1 2) / (sqDist x 2 5 * sqDist x 1 3) ∧
      polygonalCrossRatioVec ⟨2, 3, 5, by decide, by decide⟩ x (paperToAlg_hex_346 7) =
        (sqDist x 2 3 * sqDist x 1 4) / (sqDist x 2 4 * sqDist x 1 3) ∧
      polygonalCrossRatioVec ⟨2, 3, 5, by decide, by decide⟩ x (paperToAlg_hex_346 8) =
        (sqDist x 2 3 * sqDist x 3 5 * sqDist x 0 1) /
          (sqDist x 2 5 * sqDist x 0 3 * sqDist x 1 3) ∧
      (∀ p : Fin 9, polygonalCrossRatioVec ⟨2, 3, 5, by decide, by decide⟩ x
          (paperToAlg_hex_346 p) =
        polygonalCrossRatioVec ⟨0, 1, 3, by decide, by decide⟩ (permConfig (cycShift 6 ^ 2) x)
          (finCongr (by rw [length_algCrossRatios]) (Equiv.swap (2 : Fin 9) 3 p))) :=
  let ht := algCrossRatios_hex_346; let he := val_paperToAlg_hex_346
  ⟨cq ht he 0 (by decide), cq ht he 1 (by decide), cq ht he 2 (by decide),
    cq ht he 3 (by decide), cq ht he 4 (by decide), cq ht he 5 (by decide),
    cq ht he 6 (by decide), cq ht he 7 (by decide), cc ht he 8 (by decide),
    cs ht algCrossRatios_master_124 he (he_swap23 _) 2 (by decide)⟩

/-- Explicit 9-fold polygonal series for $\langle 346 \rangle$. -/
theorem polygonalFunction_hex_346 (D : ℝ) (a : Fin 6 → ℝ) (y : Fin 9 → ℝ) :
    polygonalFunction D ⟨2, 3, 5, by decide, by decide⟩ a (y ∘ (paperToAlg_hex_346).symm) =
      ∑' m : Fin 9 → ℕ,
        (∏ l : Fin 9, y l ^ m l / (m l).factorial) *
          (((ascPochhammer ℝ (m 0 + m 1 + m 4 + m 7)).eval (a 4) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4 + m 8)).eval (a 0) *
              (ascPochhammer ℝ (m 5 + m 6 + m 7 + m 8)).eval (a 1) *
              (-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3 + m 5 + m 6)) /
            (intPochhammer (1 + cycIntervalDualSum D a 2 3)
                ((m 1 : ℤ) + m 3 + m 4 + m 5 + m 7 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 3 5)
                (-(m 0 : ℤ) - m 1 + m 2 + m 6 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 5 2)
                ((m 0 : ℤ) - m 2 - m 3 - m 5 - m 6 - m 8))) :=
  polygonalFunction_six_eq algCrossRatios_hex_346 val_paperToAlg_hex_346 4 0 1
    c124_0 c124_1 c124_2 (by decide) sum_c124

/-- Cyclic basis-function relation for $\langle 346 \rangle$. -/
theorem basisFunction_hex_346 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D ⟨2, 3, 5, by decide, by decide⟩ a x =
      basisFunction D ⟨0, 1, 3, by decide, by decide⟩
        (permConfig (cycShift 6 ^ 2) a) (permConfig (cycShift 6 ^ 2) x) := bf_six 2 (by decide)

/-- Paper-to-algorithm cross-ratio index equivalence for $\langle 145 \rangle$. -/
def paperToAlg_hex_145 :
    Fin 9 ≃ Fin (algCrossRatios 6 ⟨0, 3, 4, by decide, by decide⟩).length :=
  (permOf9 permD permDInv (by decide) (by decide)).trans
    (finCongr (by rw [length_algCrossRatios]))
private theorem val_paperToAlg_hex_145 (p : Fin 9) :
    (paperToAlg_hex_145 p : ℕ) = (permD p : ℕ) := rfl

/-- Explicit leg-factor formula for the hexagon triple $\langle 145 \rangle$. -/
theorem legFactor_hex_145 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    legFactor ⟨0, 3, 4, by decide, by decide⟩ a x =
      (sqDist x 3 4) ^ cycIntervalDualSum (D : ℝ) a 3 4 *
        (sqDist x 4 0) ^ cycIntervalDualSum (D : ℝ) a 4 0 *
        (sqDist x 0 3) ^ cycIntervalDualSum (D : ℝ) a 0 3 *
        (sqDist x 3 5) ^ (-a 5) * (sqDist x 1 4) ^ (-a 1) * (sqDist x 2 4) ^ (-a 2) := by
  rw [legFactor_six_eq _ a x ∅ {5} {1, 2} (by decide) (by decide) (by decide),
    Finset.prod_empty, Finset.prod_singleton, Finset.prod_pair (by decide),
    sqDist_comm x 4 1, sqDist_comm x 4 2]; ring

private theorem algCrossRatios_hex_145 : algCrossRatios 6 ⟨0, 3, 4, by decide, by decide⟩ =
    [.quad 3 4 0 1, .quad 0 4 3 1, .quad 3 4 0 2, .quad 0 4 3 2, .cubic 3 4 0 1 2,
      .quad 0 3 4 5, .quad 4 3 0 5, .quad 4 3 1 5, .quad 4 3 2 5] := by
  simpa using algCrossRatios_six_eq ⟨0, 3, 4, by decide, by decide⟩ 1 2 5 2 2 1 (by decide)

/-- Nine cross-ratios and $\langle 124 \rangle$ shift for $\langle 145 \rangle$. -/
theorem crossRatios_hex_145 {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec ⟨0, 3, 4, by decide, by decide⟩ x (paperToAlg_hex_145 0) =
        (sqDist x 4 5 * sqDist x 0 3) / (sqDist x 0 4 * sqDist x 3 5) ∧
      polygonalCrossRatioVec ⟨0, 3, 4, by decide, by decide⟩ x (paperToAlg_hex_145 1) =
        (sqDist x 3 4 * sqDist x 0 5) / (sqDist x 0 4 * sqDist x 3 5) ∧
      polygonalCrossRatioVec ⟨0, 3, 4, by decide, by decide⟩ x (paperToAlg_hex_145 2) =
        (sqDist x 0 4 * sqDist x 1 3) / (sqDist x 1 4 * sqDist x 0 3) ∧
      polygonalCrossRatioVec ⟨0, 3, 4, by decide, by decide⟩ x (paperToAlg_hex_145 3) =
        (sqDist x 3 4 * sqDist x 0 1) / (sqDist x 1 4 * sqDist x 0 3) ∧
      polygonalCrossRatioVec ⟨0, 3, 4, by decide, by decide⟩ x (paperToAlg_hex_145 4) =
        (sqDist x 3 4 * sqDist x 1 5) / (sqDist x 3 5 * sqDist x 1 4) ∧
      polygonalCrossRatioVec ⟨0, 3, 4, by decide, by decide⟩ x (paperToAlg_hex_145 5) =
        (sqDist x 3 4 * sqDist x 0 2) / (sqDist x 0 3 * sqDist x 2 4) ∧
      polygonalCrossRatioVec ⟨0, 3, 4, by decide, by decide⟩ x (paperToAlg_hex_145 6) =
        (sqDist x 0 4 * sqDist x 2 3) / (sqDist x 0 3 * sqDist x 2 4) ∧
      polygonalCrossRatioVec ⟨0, 3, 4, by decide, by decide⟩ x (paperToAlg_hex_145 7) =
        (sqDist x 3 4 * sqDist x 2 5) / (sqDist x 3 5 * sqDist x 2 4) ∧
      polygonalCrossRatioVec ⟨0, 3, 4, by decide, by decide⟩ x (paperToAlg_hex_145 8) =
        (sqDist x 3 4 * sqDist x 0 4 * sqDist x 1 2) /
          (sqDist x 0 3 * sqDist x 1 4 * sqDist x 2 4) ∧
      (∀ p : Fin 9, polygonalCrossRatioVec ⟨0, 3, 4, by decide, by decide⟩ x
          (paperToAlg_hex_145 p) =
        polygonalCrossRatioVec ⟨0, 1, 3, by decide, by decide⟩ (permConfig (cycShift 6 ^ 3) x)
          (finCongr (by rw [length_algCrossRatios]) (Equiv.swap (2 : Fin 9) 3 p))) :=
  let ht := algCrossRatios_hex_145; let he := val_paperToAlg_hex_145
  ⟨cq ht he 0 (by decide), cq ht he 1 (by decide), cq ht he 2 (by decide),
    cq ht he 3 (by decide), cq ht he 4 (by decide), cq ht he 5 (by decide),
    cq ht he 6 (by decide), cq ht he 7 (by decide), cc ht he 8 (by decide),
    cs ht algCrossRatios_master_124 he (he_swap23 _) 3 (by decide)⟩

/-- Explicit 9-fold polygonal series for $\langle 145 \rangle$. -/
theorem polygonalFunction_hex_145 (D : ℝ) (a : Fin 6 → ℝ) (y : Fin 9 → ℝ) :
    polygonalFunction D ⟨0, 3, 4, by decide, by decide⟩ a (y ∘ (paperToAlg_hex_145).symm) =
      ∑' m : Fin 9 → ℕ,
        (∏ l : Fin 9, y l ^ m l / (m l).factorial) *
          (((ascPochhammer ℝ (m 0 + m 1 + m 4 + m 7)).eval (a 5) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4 + m 8)).eval (a 1) *
              (ascPochhammer ℝ (m 5 + m 6 + m 7 + m 8)).eval (a 2) *
              (-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3 + m 5 + m 6)) /
            (intPochhammer (1 + cycIntervalDualSum D a 3 4)
                ((m 1 : ℤ) + m 3 + m 4 + m 5 + m 7 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 4 0)
                (-(m 0 : ℤ) - m 1 + m 2 + m 6 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 0 3)
                ((m 0 : ℤ) - m 2 - m 3 - m 5 - m 6 - m 8))) :=
  (polygonalFunction_six_eq algCrossRatios_hex_145 val_paperToAlg_hex_145 5 1 2 c124_2 c124_0
    c124_1 (by decide) fun m ↦ ⟨(sum_c124 m).2.2, (sum_c124 m).1, (sum_c124 m).2.1⟩).trans
    (tsum_congr fun m ↦ by ring)

/-- Cyclic basis-function relation for $\langle 145 \rangle$. -/
theorem basisFunction_hex_145 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D ⟨0, 3, 4, by decide, by decide⟩ a x =
      basisFunction D ⟨0, 1, 3, by decide, by decide⟩
        (permConfig (cycShift 6 ^ 3) a) (permConfig (cycShift 6 ^ 3) x) := bf_six 3 (by decide)

/-- Paper-to-algorithm cross-ratio index equivalence for $\langle 256 \rangle$. -/
def paperToAlg_hex_256 :
    Fin 9 ≃ Fin (algCrossRatios 6 ⟨1, 4, 5, by decide, by decide⟩).length :=
  (permOf9 permE permE (by decide) (by decide)).trans
    (finCongr (by rw [length_algCrossRatios]))
private theorem val_paperToAlg_hex_256 (p : Fin 9) :
    (paperToAlg_hex_256 p : ℕ) = (permE p : ℕ) := rfl

/-- Explicit leg-factor formula for the hexagon triple $\langle 256 \rangle$. -/
theorem legFactor_hex_256 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    legFactor ⟨1, 4, 5, by decide, by decide⟩ a x =
      (sqDist x 4 5) ^ cycIntervalDualSum (D : ℝ) a 4 5 *
        (sqDist x 5 1) ^ cycIntervalDualSum (D : ℝ) a 5 1 *
        (sqDist x 1 4) ^ cycIntervalDualSum (D : ℝ) a 1 4 *
        (sqDist x 0 4) ^ (-a 0) * (sqDist x 2 5) ^ (-a 2) * (sqDist x 3 5) ^ (-a 3) := by
  rw [legFactor_six_eq _ a x ∅ {0} {2, 3} (by decide) (by decide) (by decide),
    Finset.prod_empty, Finset.prod_singleton, Finset.prod_pair (by decide),
    sqDist_comm x 4 0, sqDist_comm x 5 2, sqDist_comm x 5 3]; ring

private theorem algCrossRatios_hex_256 : algCrossRatios 6 ⟨1, 4, 5, by decide, by decide⟩ =
    [.quad 1 4 5 0, .quad 5 4 1 0, .quad 4 5 1 2, .quad 1 5 4 2, .quad 4 5 0 2,
      .quad 4 5 1 3, .quad 1 5 4 3, .quad 4 5 0 3, .cubic 4 5 1 2 3] := by
  simpa using algCrossRatios_six_eq ⟨1, 4, 5, by decide, by decide⟩ 0 2 3 1 2 2 (by decide)

/-- Nine cross-ratios and $\langle 124 \rangle$ shift for $\langle 256 \rangle$. -/
theorem crossRatios_hex_256 {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec ⟨1, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_256 0) =
        (sqDist x 0 5 * sqDist x 1 4) / (sqDist x 1 5 * sqDist x 0 4) ∧
      polygonalCrossRatioVec ⟨1, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_256 1) =
        (sqDist x 4 5 * sqDist x 0 1) / (sqDist x 1 5 * sqDist x 0 4) ∧
      polygonalCrossRatioVec ⟨1, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_256 2) =
        (sqDist x 1 5 * sqDist x 2 4) / (sqDist x 2 5 * sqDist x 1 4) ∧
      polygonalCrossRatioVec ⟨1, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_256 3) =
        (sqDist x 4 5 * sqDist x 1 2) / (sqDist x 2 5 * sqDist x 1 4) ∧
      polygonalCrossRatioVec ⟨1, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_256 4) =
        (sqDist x 4 5 * sqDist x 0 2) / (sqDist x 0 4 * sqDist x 2 5) ∧
      polygonalCrossRatioVec ⟨1, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_256 5) =
        (sqDist x 4 5 * sqDist x 1 3) / (sqDist x 1 4 * sqDist x 3 5) ∧
      polygonalCrossRatioVec ⟨1, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_256 6) =
        (sqDist x 1 5 * sqDist x 3 4) / (sqDist x 1 4 * sqDist x 3 5) ∧
      polygonalCrossRatioVec ⟨1, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_256 7) =
        (sqDist x 4 5 * sqDist x 0 3) / (sqDist x 0 4 * sqDist x 3 5) ∧
      polygonalCrossRatioVec ⟨1, 4, 5, by decide, by decide⟩ x (paperToAlg_hex_256 8) =
        (sqDist x 4 5 * sqDist x 1 5 * sqDist x 2 3) /
          (sqDist x 1 4 * sqDist x 2 5 * sqDist x 3 5) ∧
      (∀ p : Fin 9, polygonalCrossRatioVec ⟨1, 4, 5, by decide, by decide⟩ x
          (paperToAlg_hex_256 p) =
        polygonalCrossRatioVec ⟨0, 1, 3, by decide, by decide⟩ (permConfig (cycShift 6 ^ 4) x)
          (finCongr (by rw [length_algCrossRatios]) (Equiv.swap (2 : Fin 9) 3 p))) :=
  let ht := algCrossRatios_hex_256; let he := val_paperToAlg_hex_256
  ⟨cq ht he 0 (by decide), cq ht he 1 (by decide), cq ht he 2 (by decide),
    cq ht he 3 (by decide), cq ht he 4 (by decide), cq ht he 5 (by decide),
    cq ht he 6 (by decide), cq ht he 7 (by decide), cc ht he 8 (by decide),
    cs ht algCrossRatios_master_124 he (he_swap23 _) 4 (by decide)⟩

/-- Explicit 9-fold polygonal series for $\langle 256 \rangle$. -/
theorem polygonalFunction_hex_256 (D : ℝ) (a : Fin 6 → ℝ) (y : Fin 9 → ℝ) :
    polygonalFunction D ⟨1, 4, 5, by decide, by decide⟩ a (y ∘ (paperToAlg_hex_256).symm) =
      ∑' m : Fin 9 → ℕ,
        (∏ l : Fin 9, y l ^ m l / (m l).factorial) *
          (((ascPochhammer ℝ (m 0 + m 1 + m 4 + m 7)).eval (a 0) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4 + m 8)).eval (a 2) *
              (ascPochhammer ℝ (m 5 + m 6 + m 7 + m 8)).eval (a 3) *
              (-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3 + m 5 + m 6)) /
            (intPochhammer (1 + cycIntervalDualSum D a 4 5)
                ((m 1 : ℤ) + m 3 + m 4 + m 5 + m 7 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 5 1)
                (-(m 0 : ℤ) - m 1 + m 2 + m 6 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 1 4)
                ((m 0 : ℤ) - m 2 - m 3 - m 5 - m 6 - m 8))) :=
  (polygonalFunction_six_eq algCrossRatios_hex_256 val_paperToAlg_hex_256 0 2 3 c124_2 c124_0
    c124_1 (by decide) fun m ↦ ⟨(sum_c124 m).2.2, (sum_c124 m).1, (sum_c124 m).2.1⟩).trans
    (tsum_congr fun m ↦ by ring)

/-- Cyclic basis-function relation for $\langle 256 \rangle$. -/
theorem basisFunction_hex_256 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D ⟨1, 4, 5, by decide, by decide⟩ a x =
      basisFunction D ⟨0, 1, 3, by decide, by decide⟩
        (permConfig (cycShift 6 ^ 4) a) (permConfig (cycShift 6 ^ 4) x) := bf_six 4 (by decide)

/-- Paper-to-algorithm cross-ratio index equivalence for $\langle 136 \rangle$. -/
def paperToAlg_hex_136 :
    Fin 9 ≃ Fin (algCrossRatios 6 ⟨0, 2, 5, by decide, by decide⟩).length :=
  (permOf9 permE permE (by decide) (by decide)).trans
    (finCongr (by rw [length_algCrossRatios]))
private theorem val_paperToAlg_hex_136 (p : Fin 9) :
    (paperToAlg_hex_136 p : ℕ) = (permE p : ℕ) := rfl

/-- Explicit leg-factor formula for the hexagon triple $\langle 136 \rangle$. -/
theorem legFactor_hex_136 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    legFactor ⟨0, 2, 5, by decide, by decide⟩ a x =
      (sqDist x 5 0) ^ cycIntervalDualSum (D : ℝ) a 5 0 *
        (sqDist x 0 2) ^ cycIntervalDualSum (D : ℝ) a 0 2 *
        (sqDist x 2 5) ^ cycIntervalDualSum (D : ℝ) a 2 5 *
        (sqDist x 1 5) ^ (-a 1) * (sqDist x 0 3) ^ (-a 3) * (sqDist x 0 4) ^ (-a 4) := by
  rw [legFactor_six_eq _ a x {3, 4} ∅ {1} (by decide) (by decide) (by decide),
    Finset.prod_pair (by decide), Finset.prod_empty, Finset.prod_singleton,
    sqDist_comm x 5 1]; ring

private theorem algCrossRatios_hex_136 : algCrossRatios 6 ⟨0, 2, 5, by decide, by decide⟩ =
    [.quad 2 5 0 1, .quad 0 5 2 1, .quad 5 0 2 3, .quad 2 0 5 3, .quad 5 0 1 3,
      .quad 5 0 2 4, .quad 2 0 5 4, .quad 5 0 1 4, .cubic 5 0 2 3 4] := by
  simpa using algCrossRatios_six_eq ⟨0, 2, 5, by decide, by decide⟩ 1 3 4 2 0 0 (by decide)

/-- Nine cross-ratios and $\langle 124 \rangle$ shift for $\langle 136 \rangle$. -/
theorem crossRatios_hex_136 {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec ⟨0, 2, 5, by decide, by decide⟩ x (paperToAlg_hex_136 0) =
        (sqDist x 0 1 * sqDist x 2 5) / (sqDist x 0 2 * sqDist x 1 5) ∧
      polygonalCrossRatioVec ⟨0, 2, 5, by decide, by decide⟩ x (paperToAlg_hex_136 1) =
        (sqDist x 0 5 * sqDist x 1 2) / (sqDist x 0 2 * sqDist x 1 5) ∧
      polygonalCrossRatioVec ⟨0, 2, 5, by decide, by decide⟩ x (paperToAlg_hex_136 2) =
        (sqDist x 0 2 * sqDist x 3 5) / (sqDist x 0 3 * sqDist x 2 5) ∧
      polygonalCrossRatioVec ⟨0, 2, 5, by decide, by decide⟩ x (paperToAlg_hex_136 3) =
        (sqDist x 0 5 * sqDist x 2 3) / (sqDist x 0 3 * sqDist x 2 5) ∧
      polygonalCrossRatioVec ⟨0, 2, 5, by decide, by decide⟩ x (paperToAlg_hex_136 4) =
        (sqDist x 0 5 * sqDist x 1 3) / (sqDist x 1 5 * sqDist x 0 3) ∧
      polygonalCrossRatioVec ⟨0, 2, 5, by decide, by decide⟩ x (paperToAlg_hex_136 5) =
        (sqDist x 0 5 * sqDist x 2 4) / (sqDist x 2 5 * sqDist x 0 4) ∧
      polygonalCrossRatioVec ⟨0, 2, 5, by decide, by decide⟩ x (paperToAlg_hex_136 6) =
        (sqDist x 0 2 * sqDist x 4 5) / (sqDist x 2 5 * sqDist x 0 4) ∧
      polygonalCrossRatioVec ⟨0, 2, 5, by decide, by decide⟩ x (paperToAlg_hex_136 7) =
        (sqDist x 0 5 * sqDist x 1 4) / (sqDist x 1 5 * sqDist x 0 4) ∧
      polygonalCrossRatioVec ⟨0, 2, 5, by decide, by decide⟩ x (paperToAlg_hex_136 8) =
        (sqDist x 0 5 * sqDist x 0 2 * sqDist x 3 4) /
          (sqDist x 2 5 * sqDist x 0 3 * sqDist x 0 4) ∧
      (∀ p : Fin 9, polygonalCrossRatioVec ⟨0, 2, 5, by decide, by decide⟩ x
          (paperToAlg_hex_136 p) =
        polygonalCrossRatioVec ⟨0, 1, 3, by decide, by decide⟩ (permConfig (cycShift 6 ^ 5) x)
          (finCongr (by rw [length_algCrossRatios]) (Equiv.swap (2 : Fin 9) 3 p))) :=
  let ht := algCrossRatios_hex_136; let he := val_paperToAlg_hex_136
  ⟨cq ht he 0 (by decide), cq ht he 1 (by decide), cq ht he 2 (by decide),
    cq ht he 3 (by decide), cq ht he 4 (by decide), cq ht he 5 (by decide),
    cq ht he 6 (by decide), cq ht he 7 (by decide), cc ht he 8 (by decide),
    cs ht algCrossRatios_master_124 he (he_swap23 _) 5 (by decide)⟩

/-- Explicit 9-fold polygonal series for $\langle 136 \rangle$. -/
theorem polygonalFunction_hex_136 (D : ℝ) (a : Fin 6 → ℝ) (y : Fin 9 → ℝ) :
    polygonalFunction D ⟨0, 2, 5, by decide, by decide⟩ a (y ∘ (paperToAlg_hex_136).symm) =
      ∑' m : Fin 9 → ℕ,
        (∏ l : Fin 9, y l ^ m l / (m l).factorial) *
          (((ascPochhammer ℝ (m 0 + m 1 + m 4 + m 7)).eval (a 1) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4 + m 8)).eval (a 3) *
              (ascPochhammer ℝ (m 5 + m 6 + m 7 + m 8)).eval (a 4) *
              (-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3 + m 5 + m 6)) /
            (intPochhammer (1 + cycIntervalDualSum D a 5 0)
                ((m 1 : ℤ) + m 3 + m 4 + m 5 + m 7 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 0 2)
                (-(m 0 : ℤ) - m 1 + m 2 + m 6 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 2 5)
                ((m 0 : ℤ) - m 2 - m 3 - m 5 - m 6 - m 8))) :=
  (polygonalFunction_six_eq algCrossRatios_hex_136 val_paperToAlg_hex_136 1 3 4 c124_1 c124_2
    c124_0 (by decide) fun m ↦ ⟨(sum_c124 m).2.1, (sum_c124 m).2.2, (sum_c124 m).1⟩).trans
    (tsum_congr fun m ↦ by ring)

/-- Cyclic basis-function relation for $\langle 136 \rangle$. -/
theorem basisFunction_hex_136 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D ⟨0, 2, 5, by decide, by decide⟩ a x =
      basisFunction D ⟨0, 1, 3, by decide, by decide⟩
        (permConfig (cycShift 6 ^ 5) a) (permConfig (cycShift 6 ^ 5) x) := bf_six 5 (by decide)

end Orbit124

end Papers.arxiv_2507_01904
