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
# Hexagon ($n = 6$) Conformal Integral (§4.3)

Formalizes Section 4.3 (`\label{sec:hex}`, `Arxiv_1.tex:1480-1954`) of Alkalaev and Mandrygin
(`arXiv:2507.01904v2`) under standard Lean axioms (the sixteen non-master basis functions of
Appendix B.2 live in `HexagonAppendixA` and `HexagonAppendixB`):

1. All 20 ordered triples in $R_6$ (`\eqref{R_6}`), their four $\mathbb{Z}_6$-orbits of sizes
   $6 + 6 + 6 + 2 = 20$, orbit shortening on the equilateral triples $\langle 135 \rangle$ and
   $\langle 246 \rangle$, and the four-element master triple set
   $T_6 = \{\langle 123 \rangle, \langle 124 \rangle, \langle 125 \rangle, \langle 135 \rangle\}$.
2. Master triangle-factors `\eqref{S_6}` and, for each of the four master triples, open chambers
   (matching `fig:triangles_hexagon`), leg-factors `\eqref{V_6_123}`–`\eqref{V_6_135}`,
   paper-to-algorithm cross-ratio index bijections, nine cross-ratios
   `\eqref{cross_6_123}`–`\eqref{cross_6_135}`, prefix inclusions $Y_5^t \subset Y_6^t$ (plus
   absence of cubic cross-ratios for $\langle 135 \rangle$), transianic matrices, 9-fold
   hypergeometric polygonal series `\eqref{H6_123}`–`\eqref{H6_135}`, and $a_6 = 0$ dimension
   reductions to the pentagon ($n = 5$).
3. The 20-term hexagon reconstruction sum (`\eqref{hexagon_reconstruction}`) and the
   equilateral-orbit multiplicity discrepancy: the first line of `\eqref{hexagon_reconstruction}`
   writes an ordinary equality for the 6-fold cyclic sum over the four master functions instead of
   the non-repeating sum $\overset{\mathrm{nr}}{=}$, which overcounts the equilateral orbit
   $\{\langle 135 \rangle, \langle 246 \rangle\}$ by a factor of $3$. We prove the exact
   discrepancy identity, a non-totalized leading ($y = 0$) counterexample with strictly positive
   conformal weights and zero Gamma poles, and a direct `basisFunction` counterexample on the
   $a_2 = a_4 = a_6 = 0$ reduction boundary.
-/

public section

namespace Papers.arxiv_2507_01904

open Finset Polynomial SpecialFunctions

/-! ### Private Helpers for $n = 6$ Calculations -/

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

private theorem list_finRange_six_flatMap {α : Type*} (f : Fin 6 → List α) (p₀ p₁ p₂ : Fin 6)
    (h01 : p₀ < p₁) (h12 : p₁ < p₂) (hz : ∀ x : Fin 6, x ≠ p₀ → x ≠ p₁ → x ≠ p₂ → f x = []) :
    (List.finRange 6).flatMap f = f p₀ ++ f p₁ ++ f p₂ := by
  rw [show List.finRange 6 = [0, 1, 2, 3, 4, 5] by decide]
  rcases fin6_cases p₀ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_cases p₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd h01 (by decide) |
      (rcases fin6_cases p₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd h12 (by decide) | simp [hz, List.append_assoc])

private def cycTripleMatchB6 (r : ℕ) (t s : OrderedTriple 6) : Bool :=
  let ok (u : Fin 6) :=
    (u.1 + r) % 6 == s.i.1 || (u.1 + r) % 6 == s.j.1 || (u.1 + r) % 6 == s.k.1
  ok t.i && ok t.j && ok t.k

private theorem ca6 {r : ℕ} {t s : OrderedTriple 6} (h : cycTripleMatchB6 r t s = true) :
    cycAction r t = s := by
  simp only [cycTripleMatchB6, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, or_assoc] at h
  have mem_of {a : Fin 6}
      (ha : (a.1 + r) % 6 = s.i.1 ∨ (a.1 + r) % 6 = s.j.1 ∨ (a.1 + r) % 6 = s.k.1) :
      (cycShift 6 ^ r) a ∈ s.toFinset := by
    have mk {b : Fin 6} (hb : (a.1 + r) % 6 = b.1) : (cycShift 6 ^ r) a = b :=
      Fin.ext (by rw [val_cycShift_pow]; exact hb)
    rw [OrderedTriple.mem_toFinset]; rcases ha with h1 | h1 | h1
    exacts [Or.inl (mk h1), Or.inr (Or.inl (mk h1)), Or.inr (Or.inr (mk h1))]
  apply OrderedTriple.toFinset_injective; rw [cycAction_toFinset]
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by
    rw [Finset.card_image_of_injective _ (cycShift 6 ^ r).injective, t.card_toFinset,
      s.card_toFinset])
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  rw [OrderedTriple.mem_toFinset] at hx
  rcases hx with rfl | rfl | rfl <;> [exact mem_of h.1.1; exact mem_of h.1.2; exact mem_of h.2]

private def cmpTriple6B (t s : OrderedTriple 6) : Bool :=
  let st := t.i.1 + t.j.1 + t.k.1; let ss := s.i.1 + s.j.1 + s.k.1
  decide (st < ss ∨ (st = ss ∧
    (t.i.1 < s.i.1 ∨ (t.i.1 = s.i.1 ∧ (t.j.1 < s.j.1 ∨ (t.j.1 = s.j.1 ∧ t.k.1 ≤ s.k.1))))))

private theorem isMaster_of_cyc6 {t t1 t2 t3 t4 t5 : OrderedTriple 6}
    (h1 : cycAction 1 t = t1) (h2 : cycAction 2 t = t2) (h3 : cycAction 3 t = t3)
    (h4 : cycAction 4 t = t4) (h5 : cycAction 5 t = t5)
    (hb : (cmpTriple6B t t1 && cmpTriple6B t t2 && cmpTriple6B t t3 &&
      cmpTriple6B t t4 && cmpTriple6B t t5) = true) : IsMasterTriple t := by
  have cle {u v : OrderedTriple 6} (h : cmpTriple6B u v = true) :
      u.sumVal < v.sumVal ∨ (u.sumVal = v.sumVal ∧ u ≤ v) := by
    simp only [cmpTriple6B, decide_eq_true_eq] at h
    rw [OrderedTriple.sumVal_def, OrderedTriple.sumVal_def]
    rcases h with hlt | ⟨heq, hi | ⟨hi, hj | ⟨hj, hk⟩⟩⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, le_of_lt (OrderedTriple.lt_iff.mpr (Or.inl hi))⟩
    · exact Or.inr ⟨by omega, le_of_lt (OrderedTriple.lt_iff.mpr (Or.inr ⟨Fin.ext hi, Or.inl hj⟩))⟩
    · by_cases hk' : u.k.1 < v.k.1
      · exact Or.inr ⟨by omega, le_of_lt (OrderedTriple.lt_iff.mpr
          (Or.inr ⟨Fin.ext hi, Or.inr ⟨Fin.ext hj, hk'⟩⟩))⟩
      · exact Or.inr ⟨by omega, le_of_eq (OrderedTriple.ext_iff.mpr
          ⟨Fin.ext hi, Fin.ext hj, Fin.ext (by omega)⟩)⟩
  simp only [Bool.and_eq_true] at hb
  rw [isMasterTriple_iff]; intro m
  have hm : cycAction m t = cycAction (m % 6) t := by
    apply OrderedTriple.toFinset_injective; rw [cycAction_toFinset, cycAction_toFinset]
    exact Finset.image_congr fun x _ ↦
      Fin.ext (by rw [val_cycShift_pow, val_cycShift_pow, Nat.add_mod_mod])
  rw [hm]
  rcases (by omega : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5)
    with h | h | h | h | h | h <;> rw [h]
  · rw [cycAction_zero]; exact Or.inr ⟨rfl, le_rfl⟩
  · rw [h1]; exact cle hb.1.1.1.1
  · rw [h2]; exact cle hb.1.1.1.2
  · rw [h3]; exact cle hb.1.1.2
  · rw [h4]; exact cle hb.1.2
  · rw [h5]; exact cle hb.2

private theorem oc0 {t : OrderedTriple 6} {c : Finset (Fin 6)}
    (h : (List.finRange 6).all (fun p ↦ decide (t.j < p ∧ p < t.k) == decide (p ∈ c)) = true) :
    openChamber t 0 = c := by
  ext p; rw [mem_openChamber_zero_iff]
  simpa only [beq_iff_eq, decide_eq_decide] using List.all_eq_true.mp h p (List.mem_finRange p)

private theorem oc1 {t : OrderedTriple 6} {c : Finset (Fin 6)}
    (h : (List.finRange 6).all (fun p ↦ decide (t.k < p ∨ p < t.i) == decide (p ∈ c)) = true) :
    openChamber t 1 = c := by
  ext p; rw [mem_openChamber_one_iff]
  simpa only [beq_iff_eq, decide_eq_decide] using List.all_eq_true.mp h p (List.mem_finRange p)

private theorem oc2 {t : OrderedTriple 6} {c : Finset (Fin 6)}
    (h : (List.finRange 6).all (fun p ↦ decide (t.i < p ∧ p < t.j) == decide (p ∈ c)) = true) :
    openChamber t 2 = c := by
  ext p; rw [mem_openChamber_two_iff]
  simpa only [beq_iff_eq, decide_eq_decide] using List.all_eq_true.mp h p (List.mem_finRange p)

private theorem legFactor_six_eq {D : ℕ} (t : OrderedTriple 6) (a : Fin 6 → ℝ)
    (x : Fin 6 → EuclideanSpace ℝ (Fin D)) (c0 c1 c2 : Finset (Fin 6))
    (h0 : openChamber t 0 = c0) (h1 : openChamber t 1 = c1) (h2 : openChamber t 2 = c2) :
    legFactor t a x =
      (sqDist x t.i t.j) ^ cycIntervalDualSum (D : ℝ) a t.i t.j *
        (sqDist x t.j t.k) ^ cycIntervalDualSum (D : ℝ) a t.j t.k *
        (sqDist x t.k t.i) ^ cycIntervalDualSum (D : ℝ) a t.k t.i *
        ((∏ p ∈ c0, (sqDist x t.i p) ^ (-a p)) *
          (∏ p ∈ c1, (sqDist x t.j p) ^ (-a p)) *
          (∏ p ∈ c2, (sqDist x t.k p) ^ (-a p))) := by
  rw [legFactor_apply, h0, h1, h2]; ring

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

private theorem algCrossRatios_six_eq (t : OrderedTriple 6) (p₀ p₁ p₂ : Fin 6)
    (s₀ s₁ s₂ : Fin 3) (hcond : algTripleCondB t p₀ p₁ p₂ s₀ s₁ s₂ = true) :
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
  have hp0 := hnot p₀ ⟨⟨hp0i, hp0j⟩, hp0k⟩; have hp1 := hnot p₁ ⟨⟨hp1i, hp1j⟩, hp1k⟩
  have hp2 := hnot p₂ ⟨⟨hp2i, hp2j⟩, hp2k⟩
  have huniv : ∀ x : Fin 6, x ≠ p₀ → x ≠ p₁ → x ≠ p₂ → x ∈ t.toFinset := fun x hx0 hx1 hx2 ↦ by
    by_contra hxt
    have hsub : ({x, p₀, p₁, p₂} : Finset (Fin 6)) ⊆ Finset.univ \ t.toFinset := fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp [Finset.mem_sdiff, hxt, hp0, hp1, hp2]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hx0, hx1, hx2]),
      Finset.card_triple_eq_three_iff.mpr ⟨h01.ne, (h01.trans h12).ne, h12.ne⟩,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      t.card_toFinset] at hle
    omega
  have hflt0 : Finset.univ.filter (fun q : Fin 6 ↦ q ∉ t.toFinset ∧ q < p₀) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro q hq; rw [Finset.mem_filter] at hq
    exact hq.2.1 (huniv q hq.2.2.ne (hq.2.2.trans h01).ne (hq.2.2.trans (h01.trans h12)).ne)
  have hflt1 : Finset.univ.filter (fun q : Fin 6 ↦ q ∉ t.toFinset ∧ q < p₁) = {p₀} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨hqn, hqp⟩ ↦ by_contra fun hq0 ↦ hqn (huniv q hq0 hqp.ne (hqp.trans h12).ne),
      by rintro rfl; exact ⟨hp0, h01⟩⟩
  have hflt2 : Finset.univ.filter (fun q : Fin 6 ↦ q ∉ t.toFinset ∧ q < p₂) = {p₀, p₁} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨hqn, hqp⟩ ↦ ?_,
      by rintro (rfl | rfl) <;> [exact ⟨hp0, h01.trans h12⟩; exact ⟨hp1, h12⟩]⟩
    by_contra hq01; push Not at hq01; exact hqn (huniv q hq01.1 hq01.2 hqp.ne)
  have hsort2 : (({p₀, p₁} : Finset (Fin 6)).sort (· ≤ ·)) = [p₀, p₁] := by
    rw [show ({p₀, p₁} : Finset (Fin 6)) = [p₀, p₁].toFinset by simp]
    exact (List.toFinset_sort (· ≤ ·) (by simp [h01.ne])).mpr (by simp [h01.le])
  rw [algCrossRatios_def, list_finRange_six_flatMap (algCrossRatiosFor 6 t) p₀ p₁ p₂ h01 h12
    fun x hx0 hx1 hx2 ↦ algCrossRatiosFor_of_mem (huniv x hx0 hx1 hx2)]
  simp only [algCrossRatiosFor_def, hp0, hp1, hp2, ↓reduceIte,
    (mem_openChamber_iff_chamberOf_eq hp0 s₀).mp hc0,
    (mem_openChamber_iff_chamberOf_eq hp1 s₁).mp hc1,
    (mem_openChamber_iff_chamberOf_eq hp2 s₂).mp hc2,
    hflt0, hflt1, hflt2, Finset.sort_empty, Finset.sort_singleton, hsort2,
    List.map_nil, List.map_cons, List.append_nil]
  split_ifs <;> rfl

private def pairEqB (a b c d : Fin 6) : Bool := (a == c && b == d) || (a == d && b == c)

private theorem pairEqB_iff (a b c d : Fin 6) : pairEqB a b c d = true ↔ s(a, b) = s(c, d) := by
  simp only [pairEqB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Sym2.eq_iff]

private theorem sqDist_sym2_eq {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D))
    {a b c d : Fin n} (h : s(a, b) = s(c, d)) : sqDist x a b = sqDist x c d := by
  rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact sqDist_comm x a b]

private def pairEdgesMatchB (x₁ y₁ x₂ y₂ u₁ v₁ u₂ v₂ : Fin 6) : Bool :=
  (pairEqB x₁ y₁ u₁ v₁ && pairEqB x₂ y₂ u₂ v₂) ||
  (pairEqB x₁ y₁ u₂ v₂ && pairEqB x₂ y₂ u₁ v₁)

private def triEdgesMatchB (x₁ y₁ x₂ y₂ x₃ y₃ u₁ v₁ u₂ v₂ u₃ v₃ : Fin 6) : Bool :=
  (pairEqB x₁ y₁ u₁ v₁ && pairEqB x₂ y₂ u₂ v₂ && pairEqB x₃ y₃ u₃ v₃) ||
  (pairEqB x₁ y₁ u₁ v₁ && pairEqB x₂ y₂ u₃ v₃ && pairEqB x₃ y₃ u₂ v₂) ||
  (pairEqB x₁ y₁ u₂ v₂ && pairEqB x₂ y₂ u₁ v₁ && pairEqB x₃ y₃ u₃ v₃) ||
  (pairEqB x₁ y₁ u₂ v₂ && pairEqB x₂ y₂ u₃ v₃ && pairEqB x₃ y₃ u₁ v₁) ||
  (pairEqB x₁ y₁ u₃ v₃ && pairEqB x₂ y₂ u₁ v₁ && pairEqB x₃ y₃ u₂ v₂) ||
  (pairEqB x₁ y₁ u₃ v₃ && pairEqB x₂ y₂ u₂ v₂ && pairEqB x₃ y₃ u₁ v₁)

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

private theorem mul2_of_pairEdgesMatchB {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D))
    {x₁ y₁ x₂ y₂ u₁ v₁ u₂ v₂ : Fin 6}
    (h : pairEdgesMatchB x₁ y₁ x₂ y₂ u₁ v₁ u₂ v₂ = true) :
    sqDist x x₁ y₁ * sqDist x x₂ y₂ = sqDist x u₁ v₁ * sqDist x u₂ v₂ := by
  simp only [pairEdgesMatchB, Bool.or_eq_true, Bool.and_eq_true, pairEqB_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [sqDist_sym2_eq x h1, sqDist_sym2_eq x h2]
  rw [mul_comm]

private theorem mul3_of_triEdgesMatchB {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D))
    {x₁ y₁ x₂ y₂ x₃ y₃ u₁ v₁ u₂ v₂ u₃ v₃ : Fin 6}
    (h : triEdgesMatchB x₁ y₁ x₂ y₂ x₃ y₃ u₁ v₁ u₂ v₂ u₃ v₃ = true) :
    sqDist x x₁ y₁ * sqDist x x₂ y₂ * sqDist x x₃ y₃ =
      sqDist x u₁ v₁ * sqDist x u₂ v₂ * sqDist x u₃ v₃ := by
  simp only [triEdgesMatchB, Bool.or_eq_true, Bool.and_eq_true, pairEqB_iff] at h
  rcases h with (((((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) |
      ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) <;>
    rw [sqDist_sym2_eq x h1, sqDist_sym2_eq x h2, sqDist_sym2_eq x h3] <;> ring

private theorem polygonalCrossRatioVec_eq_getD {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D))
    {t : OrderedTriple 6} {L : List (CrossRatioDiagram 6)} (ht : algCrossRatios 6 t = L)
    (q : Fin (algCrossRatios 6 t).length) (idx : ℕ) (hq : (q : ℕ) = idx) :
    polygonalCrossRatioVec t x q = (L.getD idx (.quad 0 0 0 0)).eval x := by
  have hget : (algCrossRatios 6 t)[q.1] = L.getD q.1 (.quad 0 0 0 0) := by
    subst ht; simp [List.getD_eq_getElem?_getD]
  rw [polygonalCrossRatioVec_apply, Fin.getElem_fin, hget, hq]

private theorem cq {D : ℕ} {x : Fin 6 → EuclideanSpace ℝ (Fin D)}
    {t : OrderedTriple 6} {L : List (CrossRatioDiagram 6)} (ht : algCrossRatios 6 t = L)
    {e : Fin 9 ≃ Fin (algCrossRatios 6 t).length} {perm : Fin 9 → Fin 9}
    (he : ∀ q : Fin 9, (e q : ℕ) = (perm q : ℕ)) (p : Fin 9)
    {u₁ v₁ u₂ v₂ p₁ q₁ p₂ q₂ : Fin 6}
    (hm : diagramMatchesQuadB (L.getD (perm p : ℕ) (.quad 0 0 0 0))
      u₁ v₁ u₂ v₂ p₁ q₁ p₂ q₂ = true) :
    polygonalCrossRatioVec t x (e p) =
      (sqDist x u₁ v₁ * sqDist x u₂ v₂) / (sqDist x p₁ q₁ * sqDist x p₂ q₂) := by
  rw [polygonalCrossRatioVec_eq_getD x ht (e p) (perm p : ℕ) (he p)]
  cases hd : L.getD (perm p : ℕ) (.quad 0 0 0 0) with
  | cubic => rw [hd] at hm; cases hm
  | quad a b c d =>
      rw [hd] at hm; simp only [diagramMatchesQuadB, Bool.and_eq_true] at hm
      rw [CrossRatioDiagram.eval_quad, quadCrossRatio_apply,
        mul2_of_pairEdgesMatchB x hm.1, mul2_of_pairEdgesMatchB x hm.2]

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
  rw [polygonalCrossRatioVec_eq_getD x ht (e p) (perm p : ℕ) (he p)]
  cases hd : L.getD (perm p : ℕ) (.quad 0 0 0 0) with
  | quad => rw [hd] at hm; cases hm
  | cubic a b c d e' =>
      rw [hd] at hm; simp only [diagramMatchesCubicB, Bool.and_eq_true] at hm
      rw [CrossRatioDiagram.eval_cubic, cubicCrossRatio_apply,
        mul3_of_triEdgesMatchB x hm.1, mul3_of_triEdgesMatchB x hm.2]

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

private theorem diagramEdgeIndexZ_eq (d : CrossRatioDiagram 6) (u v : Fin 6) :
    diagramEdgeIndexZ d u v = transianicEdgeIndex d s(u, v) := by
  have hp (a b c d : Fin 6) :
      s(u, v) ∈ ({s(a, b), s(c, d)} : Finset (Sym2 (Fin 6))) ↔
        (pairEqB a b u v || pairEqB c d u v) = true := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Bool.or_eq_true, pairEqB_iff]
    exact or_congr ⟨Eq.symm, Eq.symm⟩ ⟨Eq.symm, Eq.symm⟩
  have ht (a b c d e f : Fin 6) :
      s(u, v) ∈ ({s(a, b), s(c, d), s(e, f)} : Finset (Sym2 (Fin 6))) ↔
        (pairEqB a b u v || pairEqB c d u v || pairEqB e f u v) = true := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Bool.or_eq_true, pairEqB_iff]
    constructor
    · rintro (h | h | h) <;> [exact Or.inl (Or.inl h.symm); exact Or.inl (Or.inr h.symm);
        exact Or.inr h.symm]
    · rintro ((h | h) | h) <;> [exact Or.inl h.symm; exact Or.inr (Or.inl h.symm);
        exact Or.inr (Or.inr h.symm)]
  cases d <;> simp only [diagramEdgeIndexZ, transianicEdgeIndex_apply,
    CrossRatioDiagram.greenEdges_quad, CrossRatioDiagram.orangeEdges_quad,
    CrossRatioDiagram.greenEdges_cubic, CrossRatioDiagram.orangeEdges_cubic, hp, ht]

private theorem tvm_six_eq {t : OrderedTriple 6} {L : List (CrossRatioDiagram 6)}
    (ht : algCrossRatios 6 t = L) {e : Fin 9 ≃ Fin (algCrossRatios 6 t).length}
    {perm : Fin 9 → Fin 9} (he : ∀ p : Fin 9, (e p : ℕ) = (perm p : ℕ))
    (M : Fin 6 → Fin 9 → ℤ)
    (hchk : (List.finRange 6).all (fun l ↦ (List.finRange 9).all (fun p ↦
      (if diagramHasVertexB (L.getD (perm p : ℕ) (.quad 0 0 0 0)) l then (1 : ℤ) else 0) ==
        M l p)) = true) (l : Fin 6) (p : Fin 9) :
    transianicVertexMatrix 6 t l (e p) = M l p := by
  have hp := beq_iff_eq.mp ((List.all_eq_true.mp ((List.all_eq_true.mp hchk) l
    (List.mem_finRange l))) p (List.mem_finRange p))
  have hget : (algCrossRatios 6 t)[(e p).1] = L.getD (e p).1 (.quad 0 0 0 0) := by
    subst ht; simp [List.getD_eq_getElem?_getD]
  rw [transianicVertexMatrix_apply, transianicVertexIndex_apply, Fin.getElem_fin, hget, he p, ← hp]
  exact if_congr (diagramHasVertexB_iff _ _).symm rfl rfl

private theorem ttm_six_eq {t : OrderedTriple 6} {L : List (CrossRatioDiagram 6)}
    (ht : algCrossRatios 6 t = L) {e : Fin 9 ≃ Fin (algCrossRatios 6 t).length}
    {perm : Fin 9 → Fin 9} (he : ∀ p : Fin 9, (e p : ℕ) = (perm p : ℕ))
    (c0 c1 c2 : Fin 9 → ℤ)
    (hchk : (List.finRange 9).all (fun p ↦
      let d := L.getD (perm p : ℕ) (.quad 0 0 0 0)
      (diagramEdgeIndexZ d t.i t.j == c0 p) &&
      (diagramEdgeIndexZ d t.j t.k == c1 p) &&
      (diagramEdgeIndexZ d t.k t.i == c2 p)) = true) (s : Fin 3) (p : Fin 9) :
    transianicTriangleMatrix 6 t s (e p) =
      if s = 0 then c0 p else if s = 1 then c1 p else c2 p := by
  have hp := List.all_eq_true.mp hchk p (List.mem_finRange p)
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  have hdiag : (algCrossRatios 6 t)[e p] = L.getD (perm p : ℕ) (.quad 0 0 0 0) := by
    have hget : (algCrossRatios 6 t)[(e p).1] = L.getD (e p).1 (.quad 0 0 0 0) := by
      subst ht; simp [List.getD_eq_getElem?_getD]
    rw [Fin.getElem_fin, hget, he p]
  rcases s with ⟨_ | _ | _ | _, hlt⟩
  · rw [show (⟨0, hlt⟩ : Fin 3) = 0 from rfl, transianicTriangleMatrix_apply,
      transianicTriangleEdge_zero, hdiag, ← diagramEdgeIndexZ_eq, hp.1.1]; rfl
  · rw [show (⟨1, hlt⟩ : Fin 3) = 1 from rfl, transianicTriangleMatrix_apply,
      transianicTriangleEdge_one, hdiag, ← diagramEdgeIndexZ_eq, hp.1.2]; rfl
  · rw [show (⟨2, hlt⟩ : Fin 3) = 2 from rfl, transianicTriangleMatrix_apply,
      transianicTriangleEdge_two, hdiag, ← diagramEdgeIndexZ_eq, hp.2]; rfl
  · omega

private def permSwap23 : Fin 9 → Fin 9 := mkFin9 0 1 3 2 4 5 6 7 8

private theorem sum_fin9_nat (f : Fin 9 → ℕ) :
    ∑ p : Fin 9, f p = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  change f 0 + (f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8) = _; ring

private theorem sum_mkFin9_int (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℤ) (m : Fin 9 → ℕ) :
    (∑ p : Fin 9, mkFin9 x0 x1 x2 x3 x4 x5 x6 x7 x8 p * (m p : ℤ)) =
      x0 * m 0 + x1 * m 1 + x2 * m 2 + x3 * m 3 + x4 * m 4 +
        x5 * m 5 + x6 * m 6 + x7 * m 7 + x8 * m 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  change mkFin9 x0 x1 x2 x3 x4 x5 x6 x7 x8 0 * (m 0 : ℤ) +
    (mkFin9 x0 x1 x2 x3 x4 x5 x6 x7 x8 1 * (m 1 : ℤ) +
     mkFin9 x0 x1 x2 x3 x4 x5 x6 x7 x8 2 * (m 2 : ℤ) +
     mkFin9 x0 x1 x2 x3 x4 x5 x6 x7 x8 3 * (m 3 : ℤ) +
     mkFin9 x0 x1 x2 x3 x4 x5 x6 x7 x8 4 * (m 4 : ℤ) +
     mkFin9 x0 x1 x2 x3 x4 x5 x6 x7 x8 5 * (m 5 : ℤ) +
     mkFin9 x0 x1 x2 x3 x4 x5 x6 x7 x8 6 * (m 6 : ℤ) +
     mkFin9 x0 x1 x2 x3 x4 x5 x6 x7 x8 7 * (m 7 : ℤ) +
     mkFin9 x0 x1 x2 x3 x4 x5 x6 x7 x8 8 * (m 8 : ℤ)) = _
  simp only [mkFin9]; ring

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
  have hw0 := hnot w₀ ⟨⟨hw0i, hw0j⟩, hw0k⟩; have hw1 := hnot w₁ ⟨⟨hw1i, hw1j⟩, hw1k⟩
  have hw2 := hnot w₂ ⟨⟨hw2i, hw2j⟩, hw2k⟩
  have hsdiff : Finset.univ \ t.toFinset = {w₀, w₁, w₂} := by
    refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) (by
      rw [Finset.card_triple_eq_three_iff.mpr hw_ne, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin, t.card_toFinset])
    rw [Finset.mem_sdiff] at hz; by_contra hnotz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnotz; push Not at hnotz
    have hcard := Finset.card_le_card (s := ({z, w₀, w₁, w₂} : Finset (Fin 6)))
      (t := Finset.univ \ t.toFinset) fun u hu ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> simp [Finset.mem_sdiff, hz.2, hw0, hw1, hw2]
    rw [Finset.card_insert_of_notMem (by simp [hnotz.1, hnotz.2.1, hnotz.2.2]),
      Finset.card_triple_eq_three_iff.mpr hw_ne, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin, t.card_toFinset] at hcard
    omega
  rw [List.all_eq_true] at hall
  have hdiag (p : Fin 9) : (algCrossRatios 6 t)[e p] = L.getD (perm p : ℕ) (.quad 0 0 0 0) := by
    have hget : (algCrossRatios 6 t)[(e p).1] = L.getD (e p).1 (.quad 0 0 0 0) := by
      subst ht; simp [List.getD_eq_getElem?_getD]
    rw [Fin.getElem_fin, hget, he p]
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

private theorem cs6 (t₀ : OrderedTriple 5) (t : OrderedTriple 6)
    (h : ({t₀.i.castSucc, t₀.j.castSucc, t₀.k.castSucc} : Finset (Fin 6)) =
      {t.i, t.j, t.k}) : t₀.castSucc = t := by
  apply OrderedTriple.toFinset_injective
  rw [OrderedTriple.castSucc_toFinset, OrderedTriple.toFinset_def, OrderedTriple.toFinset_def]
  simpa only [Finset.image_insert, Finset.image_singleton] using h

private theorem cross_prefix_hex {D : ℕ} (t₀ : OrderedTriple 5) (t : OrderedTriple 6)
    (ht : t₀.castSucc = t) (x : Fin 6 → EuclideanSpace ℝ (Fin D))
    (p : Fin (algCrossRatios 5 t₀).length) :
    polygonalCrossRatioVec t x
      (Fin.castLE (by rw [length_algCrossRatios, length_algCrossRatios]; decide) p) =
      polygonalCrossRatioVec t₀ (fun l ↦ x l.castSucc) p := by
  subst ht; simp only [polygonalCrossRatioVec_apply, Fin.getElem_fin, Fin.val_castLE]
  rw [algCrossRatios_prefix t₀ p.1 p.isLt, CrossRatioDiagram.eval_map]

private theorem reduction_hex (D : ℝ) (t₀ : OrderedTriple 5) (t : OrderedTriple 6)
    (ht : t₀.castSucc = t) {a : Fin 6 → ℝ} (ha : a 5 = 0)
    (y : Fin (algCrossRatios 6 t).length → ℝ)
    (y₀ : Fin (algCrossRatios 5 t₀).length → ℝ)
    (hy : ∀ p : Fin (algCrossRatios 5 t₀).length,
      y (Fin.castLE (by rw [length_algCrossRatios, length_algCrossRatios]; decide) p) = y₀ p) :
    polygonalFunction D t a y = polygonalFunction D t₀ (fun l ↦ a l.castSucc) y₀ := by
  subst ht; exact polygonalFunction_reduction_castSucc D t₀ ha y y₀ hy

private theorem reductionEval_hex (D : ℕ) (t₀ : OrderedTriple 5) (t : OrderedTriple 6)
    (ht : t₀.castSucc = t) {a : Fin 6 → ℝ} (ha : a 5 = 0)
    (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    polygonalFunctionEval D t a x =
      polygonalFunctionEval D t₀ (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) := by
  rw [polygonalFunctionEval_apply, polygonalFunctionEval_apply]
  exact reduction_hex (D : ℝ) t₀ t ht ha _ _ fun p ↦ cross_prefix_hex t₀ t ht x p

/-! ### 1. Ordered Triples $R_6$, $\mathbb{Z}_6$-Orbits, Orbit Shortening, and $T_6$ -/

section HexagonTriples

/-- Hexagon triple $\langle 123 \rangle = (0, 1, 2)$ in $R_6$ (`\eqref{R_6}`). -/
def t_6_123 : OrderedTriple 6 := ⟨0, 1, 2, by decide, by decide⟩
theorem t_6_123_def : t_6_123 = ⟨0, 1, 2, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_6_123_i : t_6_123.i = 0 := by with_unfolding_all rfl
theorem t_6_123_j : t_6_123.j = 1 := by with_unfolding_all rfl
theorem t_6_123_k : t_6_123.k = 2 := by with_unfolding_all rfl
/-- Hexagon triple $\langle 234 \rangle = (1, 2, 3)$ in $R_6$ (`\eqref{R_6}`). -/
def t_6_234 : OrderedTriple 6 := ⟨1, 2, 3, by decide, by decide⟩
theorem t_6_234_def : t_6_234 = ⟨1, 2, 3, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_6_234_i : t_6_234.i = 1 := by with_unfolding_all rfl
theorem t_6_234_j : t_6_234.j = 2 := by with_unfolding_all rfl
theorem t_6_234_k : t_6_234.k = 3 := by with_unfolding_all rfl
/-- Hexagon triple $\langle 345 \rangle = (2, 3, 4)$ in $R_6$ (`\eqref{R_6}`). -/
def t_6_345 : OrderedTriple 6 := ⟨2, 3, 4, by decide, by decide⟩
theorem t_6_345_def : t_6_345 = ⟨2, 3, 4, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_6_345_i : t_6_345.i = 2 := by with_unfolding_all rfl
theorem t_6_345_j : t_6_345.j = 3 := by with_unfolding_all rfl
theorem t_6_345_k : t_6_345.k = 4 := by with_unfolding_all rfl
/-- Hexagon triple $\langle 456 \rangle = (3, 4, 5)$ in $R_6$ (`\eqref{R_6}`). -/
def t_6_456 : OrderedTriple 6 := ⟨3, 4, 5, by decide, by decide⟩
theorem t_6_456_def : t_6_456 = ⟨3, 4, 5, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_6_456_i : t_6_456.i = 3 := by with_unfolding_all rfl
theorem t_6_456_j : t_6_456.j = 4 := by with_unfolding_all rfl
theorem t_6_456_k : t_6_456.k = 5 := by with_unfolding_all rfl
/-- Hexagon triple $\langle 156 \rangle = (0, 4, 5)$ in $R_6$ (`\eqref{R_6}`). -/
def t_6_156 : OrderedTriple 6 := ⟨0, 4, 5, by decide, by decide⟩
theorem t_6_156_def : t_6_156 = ⟨0, 4, 5, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_6_156_i : t_6_156.i = 0 := by with_unfolding_all rfl
theorem t_6_156_j : t_6_156.j = 4 := by with_unfolding_all rfl
theorem t_6_156_k : t_6_156.k = 5 := by with_unfolding_all rfl
/-- Hexagon triple $\langle 126 \rangle = (0, 1, 5)$ in $R_6$ (`\eqref{R_6}`). -/
def t_6_126 : OrderedTriple 6 := ⟨0, 1, 5, by decide, by decide⟩
theorem t_6_126_def : t_6_126 = ⟨0, 1, 5, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_6_126_i : t_6_126.i = 0 := by with_unfolding_all rfl
theorem t_6_126_j : t_6_126.j = 1 := by with_unfolding_all rfl
theorem t_6_126_k : t_6_126.k = 5 := by with_unfolding_all rfl

/-- Hexagon triple $\langle 124 \rangle = (0, 1, 3)$ in $R_6$ (`\eqref{R_6}`). -/
def t_6_124 : OrderedTriple 6 := ⟨0, 1, 3, by decide, by decide⟩
theorem t_6_124_def : t_6_124 = ⟨0, 1, 3, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_6_124_i : t_6_124.i = 0 := by with_unfolding_all rfl
theorem t_6_124_j : t_6_124.j = 1 := by with_unfolding_all rfl
theorem t_6_124_k : t_6_124.k = 3 := by with_unfolding_all rfl
/-- Hexagon triple $\langle 235 \rangle = (1, 2, 4)$ in $R_6$ (`\eqref{R_6}`). -/
def t_6_235 : OrderedTriple 6 := ⟨1, 2, 4, by decide, by decide⟩
theorem t_6_235_def : t_6_235 = ⟨1, 2, 4, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_6_235_i : t_6_235.i = 1 := by with_unfolding_all rfl
theorem t_6_235_j : t_6_235.j = 2 := by with_unfolding_all rfl
theorem t_6_235_k : t_6_235.k = 4 := by with_unfolding_all rfl
/-- Hexagon triple $\langle 346 \rangle = (2, 3, 5)$ in $R_6$ (`\eqref{R_6}`). -/
def t_6_346 : OrderedTriple 6 := ⟨2, 3, 5, by decide, by decide⟩
theorem t_6_346_def : t_6_346 = ⟨2, 3, 5, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_6_346_i : t_6_346.i = 2 := by with_unfolding_all rfl
theorem t_6_346_j : t_6_346.j = 3 := by with_unfolding_all rfl
theorem t_6_346_k : t_6_346.k = 5 := by with_unfolding_all rfl
/-- Hexagon triple $\langle 145 \rangle = (0, 3, 4)$ in $R_6$ (`\eqref{R_6}`). -/
def t_6_145 : OrderedTriple 6 := ⟨0, 3, 4, by decide, by decide⟩
theorem t_6_145_def : t_6_145 = ⟨0, 3, 4, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_6_145_i : t_6_145.i = 0 := by with_unfolding_all rfl
theorem t_6_145_j : t_6_145.j = 3 := by with_unfolding_all rfl
theorem t_6_145_k : t_6_145.k = 4 := by with_unfolding_all rfl
/-- Hexagon triple $\langle 256 \rangle = (1, 4, 5)$ in $R_6$ (`\eqref{R_6}`). -/
def t_6_256 : OrderedTriple 6 := ⟨1, 4, 5, by decide, by decide⟩
theorem t_6_256_def : t_6_256 = ⟨1, 4, 5, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_6_256_i : t_6_256.i = 1 := by with_unfolding_all rfl
theorem t_6_256_j : t_6_256.j = 4 := by with_unfolding_all rfl
theorem t_6_256_k : t_6_256.k = 5 := by with_unfolding_all rfl
/-- Hexagon triple $\langle 136 \rangle = (0, 2, 5)$ in $R_6$ (`\eqref{R_6}`). -/
def t_6_136 : OrderedTriple 6 := ⟨0, 2, 5, by decide, by decide⟩
theorem t_6_136_def : t_6_136 = ⟨0, 2, 5, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_6_136_i : t_6_136.i = 0 := by with_unfolding_all rfl
theorem t_6_136_j : t_6_136.j = 2 := by with_unfolding_all rfl
theorem t_6_136_k : t_6_136.k = 5 := by with_unfolding_all rfl

/-- Hexagon triple $\langle 125 \rangle = (0, 1, 4)$ in $R_6$ (`\eqref{R_6}`). -/
def t_6_125 : OrderedTriple 6 := ⟨0, 1, 4, by decide, by decide⟩
theorem t_6_125_def : t_6_125 = ⟨0, 1, 4, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_6_125_i : t_6_125.i = 0 := by with_unfolding_all rfl
theorem t_6_125_j : t_6_125.j = 1 := by with_unfolding_all rfl
theorem t_6_125_k : t_6_125.k = 4 := by with_unfolding_all rfl
/-- Hexagon triple $\langle 236 \rangle = (1, 2, 5)$ in $R_6$ (`\eqref{R_6}`). -/
def t_6_236 : OrderedTriple 6 := ⟨1, 2, 5, by decide, by decide⟩
theorem t_6_236_def : t_6_236 = ⟨1, 2, 5, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_6_236_i : t_6_236.i = 1 := by with_unfolding_all rfl
theorem t_6_236_j : t_6_236.j = 2 := by with_unfolding_all rfl
theorem t_6_236_k : t_6_236.k = 5 := by with_unfolding_all rfl
/-- Hexagon triple $\langle 134 \rangle = (0, 2, 3)$ in $R_6$ (`\eqref{R_6}`). -/
def t_6_134 : OrderedTriple 6 := ⟨0, 2, 3, by decide, by decide⟩
theorem t_6_134_def : t_6_134 = ⟨0, 2, 3, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_6_134_i : t_6_134.i = 0 := by with_unfolding_all rfl
theorem t_6_134_j : t_6_134.j = 2 := by with_unfolding_all rfl
theorem t_6_134_k : t_6_134.k = 3 := by with_unfolding_all rfl
/-- Hexagon triple $\langle 245 \rangle = (1, 3, 4)$ in $R_6$ (`\eqref{R_6}`). -/
def t_6_245 : OrderedTriple 6 := ⟨1, 3, 4, by decide, by decide⟩
theorem t_6_245_def : t_6_245 = ⟨1, 3, 4, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_6_245_i : t_6_245.i = 1 := by with_unfolding_all rfl
theorem t_6_245_j : t_6_245.j = 3 := by with_unfolding_all rfl
theorem t_6_245_k : t_6_245.k = 4 := by with_unfolding_all rfl
/-- Hexagon triple $\langle 356 \rangle = (2, 4, 5)$ in $R_6$ (`\eqref{R_6}`). -/
def t_6_356 : OrderedTriple 6 := ⟨2, 4, 5, by decide, by decide⟩
theorem t_6_356_def : t_6_356 = ⟨2, 4, 5, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_6_356_i : t_6_356.i = 2 := by with_unfolding_all rfl
theorem t_6_356_j : t_6_356.j = 4 := by with_unfolding_all rfl
theorem t_6_356_k : t_6_356.k = 5 := by with_unfolding_all rfl
/-- Hexagon triple $\langle 146 \rangle = (0, 3, 5)$ in $R_6$ (`\eqref{R_6}`). -/
def t_6_146 : OrderedTriple 6 := ⟨0, 3, 5, by decide, by decide⟩
theorem t_6_146_def : t_6_146 = ⟨0, 3, 5, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_6_146_i : t_6_146.i = 0 := by with_unfolding_all rfl
theorem t_6_146_j : t_6_146.j = 3 := by with_unfolding_all rfl
theorem t_6_146_k : t_6_146.k = 5 := by with_unfolding_all rfl

/-- Equilateral hexagon triple $\langle 135 \rangle = (0, 2, 4)$ in $R_6$ (`\eqref{R_6}`). -/
def t_6_135 : OrderedTriple 6 := ⟨0, 2, 4, by decide, by decide⟩
theorem t_6_135_def : t_6_135 = ⟨0, 2, 4, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_6_135_i : t_6_135.i = 0 := by with_unfolding_all rfl
theorem t_6_135_j : t_6_135.j = 2 := by with_unfolding_all rfl
theorem t_6_135_k : t_6_135.k = 4 := by with_unfolding_all rfl
/-- Equilateral hexagon triple $\langle 246 \rangle = (1, 3, 5)$ in $R_6$ (`\eqref{R_6}`). -/
def t_6_246 : OrderedTriple 6 := ⟨1, 3, 5, by decide, by decide⟩
theorem t_6_246_def : t_6_246 = ⟨1, 3, 5, by decide, by decide⟩ := by with_unfolding_all rfl
theorem t_6_246_i : t_6_246.i = 1 := by with_unfolding_all rfl
theorem t_6_246_j : t_6_246.j = 3 := by with_unfolding_all rfl
theorem t_6_246_k : t_6_246.k = 5 := by with_unfolding_all rfl

/-- Cyclic shift equalities generating the four $\mathbb{Z}_6$-orbits of $R_6$ (`\eqref{R_6}`). -/
theorem cycAction_one_t_6_123 : cycAction 1 t_6_123 = t_6_234 := ca6 (by with_unfolding_all decide)
theorem cycAction_two_t_6_123 : cycAction 2 t_6_123 = t_6_345 := ca6 (by with_unfolding_all decide)
theorem cycAction_three_t_6_123 : cycAction 3 t_6_123 = t_6_456 :=
    ca6 (by with_unfolding_all decide)
theorem cycAction_four_t_6_123 : cycAction 4 t_6_123 = t_6_156 := ca6 (by with_unfolding_all decide)
theorem cycAction_five_t_6_123 : cycAction 5 t_6_123 = t_6_126 := ca6 (by with_unfolding_all decide)
theorem cycAction_one_t_6_124 : cycAction 1 t_6_124 = t_6_235 := ca6 (by with_unfolding_all decide)
theorem cycAction_two_t_6_124 : cycAction 2 t_6_124 = t_6_346 := ca6 (by with_unfolding_all decide)
theorem cycAction_three_t_6_124 : cycAction 3 t_6_124 = t_6_145 :=
    ca6 (by with_unfolding_all decide)
theorem cycAction_four_t_6_124 : cycAction 4 t_6_124 = t_6_256 := ca6 (by with_unfolding_all decide)
theorem cycAction_five_t_6_124 : cycAction 5 t_6_124 = t_6_136 := ca6 (by with_unfolding_all decide)
theorem cycAction_one_t_6_125 : cycAction 1 t_6_125 = t_6_236 := ca6 (by with_unfolding_all decide)
theorem cycAction_two_t_6_125 : cycAction 2 t_6_125 = t_6_134 := ca6 (by with_unfolding_all decide)
theorem cycAction_three_t_6_125 : cycAction 3 t_6_125 = t_6_245 :=
    ca6 (by with_unfolding_all decide)
theorem cycAction_four_t_6_125 : cycAction 4 t_6_125 = t_6_356 := ca6 (by with_unfolding_all decide)
theorem cycAction_five_t_6_125 : cycAction 5 t_6_125 = t_6_146 := ca6 (by with_unfolding_all decide)
theorem cycAction_one_t_6_135 : cycAction 1 t_6_135 = t_6_246 := ca6 (by with_unfolding_all decide)
theorem cycAction_two_t_6_135 : cycAction 2 t_6_135 = t_6_135 := ca6 (by with_unfolding_all decide)
theorem cycAction_three_t_6_135 : cycAction 3 t_6_135 = t_6_246 :=
    ca6 (by with_unfolding_all decide)
theorem cycAction_four_t_6_135 : cycAction 4 t_6_135 = t_6_135 := ca6 (by with_unfolding_all decide)
theorem cycAction_five_t_6_135 : cycAction 5 t_6_135 = t_6_246 := ca6 (by with_unfolding_all decide)

/-- Explicit 20-element enumeration of $R_6$ (`\eqref{R_6}`). -/
theorem orderedTripleSet_six : orderedTripleSet 6 =
    {t_6_123, t_6_234, t_6_345, t_6_456, t_6_156, t_6_126,
      t_6_124, t_6_235, t_6_346, t_6_145, t_6_256, t_6_136,
      t_6_125, t_6_236, t_6_134, t_6_245, t_6_356, t_6_146,
      t_6_135, t_6_246} := by
  refine (Finset.eq_of_subset_of_card_le (fun t _ ↦ mem_orderedTripleSet t) ?_).symm
  rw [card_orderedTripleSet]
  have hinj : Function.Injective (fun t : OrderedTriple 6 ↦ (t.i, t.j, t.k)) := by
    intro a b h; rw [OrderedTriple.ext_iff]
    exact ⟨congrArg Prod.fst h, congrArg (fun p ↦ p.2.1) h, congrArg (fun p ↦ p.2.2) h⟩
  rw [← Finset.card_image_of_injective _ hinj]
  simp only [Finset.image_insert, Finset.image_singleton,
    t_6_123_i, t_6_123_j, t_6_123_k, t_6_234_i, t_6_234_j, t_6_234_k,
    t_6_345_i, t_6_345_j, t_6_345_k, t_6_456_i, t_6_456_j, t_6_456_k,
    t_6_156_i, t_6_156_j, t_6_156_k, t_6_126_i, t_6_126_j, t_6_126_k,
    t_6_124_i, t_6_124_j, t_6_124_k, t_6_235_i, t_6_235_j, t_6_235_k,
    t_6_346_i, t_6_346_j, t_6_346_k, t_6_145_i, t_6_145_j, t_6_145_k,
    t_6_256_i, t_6_256_j, t_6_256_k, t_6_136_i, t_6_136_j, t_6_136_k,
    t_6_125_i, t_6_125_j, t_6_125_k, t_6_236_i, t_6_236_j, t_6_236_k,
    t_6_134_i, t_6_134_j, t_6_134_k, t_6_245_i, t_6_245_j, t_6_245_k,
    t_6_356_i, t_6_356_j, t_6_356_k, t_6_146_i, t_6_146_j, t_6_146_k,
    t_6_135_i, t_6_135_j, t_6_135_k, t_6_246_i, t_6_246_j, t_6_246_k]
  decide

theorem card_orderedTripleSet_six : (orderedTripleSet 6).card = 20 := by rw [card_orderedTripleSet]

/-- Orbit shortening: $\langle 135 \rangle$ and $\langle 246 \rangle$ are equilateral triples. -/
theorem isEquilateral_t_6_135 : IsEquilateral t_6_135 := by
  rw [isEquilateral_iff, t_6_135_i, t_6_135_j, t_6_135_k]; decide
theorem isEquilateral_t_6_246 : IsEquilateral t_6_246 := by
  rw [isEquilateral_iff, t_6_246_i, t_6_246_j, t_6_246_k]; decide
theorem not_isEquilateral_t_6_123 : ¬ IsEquilateral t_6_123 := by
  rw [isEquilateral_iff, t_6_123_i, t_6_123_j, t_6_123_k]; decide
theorem not_isEquilateral_t_6_124 : ¬ IsEquilateral t_6_124 := by
  rw [isEquilateral_iff, t_6_124_i, t_6_124_j, t_6_124_k]; decide
theorem not_isEquilateral_t_6_125 : ¬ IsEquilateral t_6_125 := by
  rw [isEquilateral_iff, t_6_125_i, t_6_125_j, t_6_125_k]; decide

/-- Orbit cardinalities: $6$ for $\langle 123 \rangle, \langle 124 \rangle, \langle 125 \rangle$
and shortened cardinality $2$ for $\langle 135 \rangle$. -/
theorem card_cycOrbitFinset_t_6_123 : (cycOrbitFinset t_6_123).card = 6 := by
  rw [card_cycOrbitFinset, card_orbit_cycAction_of_three_dvd_ne (by decide)
    not_isEquilateral_t_6_123]
theorem card_cycOrbitFinset_t_6_124 : (cycOrbitFinset t_6_124).card = 6 := by
  rw [card_cycOrbitFinset, card_orbit_cycAction_of_three_dvd_ne (by decide)
    not_isEquilateral_t_6_124]
theorem card_cycOrbitFinset_t_6_125 : (cycOrbitFinset t_6_125).card = 6 := by
  rw [card_cycOrbitFinset, card_orbit_cycAction_of_three_dvd_ne (by decide)
    not_isEquilateral_t_6_125]
theorem card_cycOrbitFinset_t_6_135 : (cycOrbitFinset t_6_135).card = 2 := by
  rw [card_cycOrbitFinset, card_orbit_cycAction_equilateral (by decide) isEquilateral_t_6_135]

private theorem master_six_ne :
    t_6_123 ≠ t_6_124 ∧ t_6_123 ≠ t_6_125 ∧ t_6_123 ≠ t_6_135 ∧
    t_6_124 ≠ t_6_125 ∧ t_6_124 ≠ t_6_135 ∧ t_6_125 ≠ t_6_135 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg OrderedTriple.k h; rw [t_6_123_k, t_6_124_k] at this; revert this; decide
  · have := congrArg OrderedTriple.k h; rw [t_6_123_k, t_6_125_k] at this; revert this; decide
  · have := congrArg OrderedTriple.k h; rw [t_6_123_k, t_6_135_k] at this; revert this; decide
  · have := congrArg OrderedTriple.k h; rw [t_6_124_k, t_6_125_k] at this; revert this; decide
  · have := congrArg OrderedTriple.k h; rw [t_6_124_k, t_6_135_k] at this; revert this; decide
  · have := congrArg OrderedTriple.j h; rw [t_6_125_j, t_6_135_j] at this; revert this; decide

/-- Explicit four-element master triple set $T_6 = \{\langle 123\rangle, \langle 124\rangle,
\langle 125\rangle, \langle 135\rangle\}$. -/
theorem masterTripleSet_six : masterTripleSet 6 = {t_6_123, t_6_124, t_6_125, t_6_135} := by
  have hm123 : IsMasterTriple t_6_123 := isMaster_of_cyc6 cycAction_one_t_6_123
    cycAction_two_t_6_123 cycAction_three_t_6_123 cycAction_four_t_6_123
    cycAction_five_t_6_123 (by with_unfolding_all decide)
  have hm124 : IsMasterTriple t_6_124 := isMaster_of_cyc6 cycAction_one_t_6_124
    cycAction_two_t_6_124 cycAction_three_t_6_124 cycAction_four_t_6_124
    cycAction_five_t_6_124 (by with_unfolding_all decide)
  have hm125 : IsMasterTriple t_6_125 := isMaster_of_cyc6 cycAction_one_t_6_125
    cycAction_two_t_6_125 cycAction_three_t_6_125 cycAction_four_t_6_125
    cycAction_five_t_6_125 (by with_unfolding_all decide)
  have hm135 : IsMasterTriple t_6_135 := isMaster_of_cyc6 cycAction_one_t_6_135
    cycAction_two_t_6_135 cycAction_three_t_6_135 cycAction_four_t_6_135
    cycAction_five_t_6_135 (by with_unfolding_all decide)
  have huniq {s t : OrderedTriple 6} {m : ℕ} (hm : m < 6) (hs : IsMasterTriple s)
      (heq : cycAction m s = t) (ht : IsMasterTriple t) : t = s := by
    have horb : t ∈ MulAction.orbit (Multiplicative (ZMod 6)) s := by
      rw [← mem_cycOrbitFinset, cycOrbitFinset_def]
      exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, heq⟩
    have hsorb : s ∈ MulAction.orbit (Multiplicative (ZMod 6)) t :=
      (MulAction.orbit_eq_iff.mpr horb).symm ▸ MulAction.mem_orbit_self s
    obtain ⟨_, _, hu⟩ := existsUnique_mem_masterTripleSet_of_orbit t
    exact (hu t ⟨(mem_masterTripleSet t).mpr ht, MulAction.mem_orbit_self t⟩).trans
      (hu s ⟨(mem_masterTripleSet s).mpr hs, hsorb⟩).symm
  ext t; rw [mem_masterTripleSet]; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ht
    have hmem := mem_orderedTripleSet t; rw [orderedTripleSet_six] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl (huniq (m := 1) (by decide) hm123 cycAction_one_t_6_123 ht)
    · exact Or.inl (huniq (m := 2) (by decide) hm123 cycAction_two_t_6_123 ht)
    · exact Or.inl (huniq (m := 3) (by decide) hm123 cycAction_three_t_6_123 ht)
    · exact Or.inl (huniq (m := 4) (by decide) hm123 cycAction_four_t_6_123 ht)
    · exact Or.inl (huniq (m := 5) (by decide) hm123 cycAction_five_t_6_123 ht)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl (huniq (m := 1) (by decide) hm124 cycAction_one_t_6_124 ht))
    · exact Or.inr (Or.inl (huniq (m := 2) (by decide) hm124 cycAction_two_t_6_124 ht))
    · exact Or.inr (Or.inl (huniq (m := 3) (by decide) hm124 cycAction_three_t_6_124 ht))
    · exact Or.inr (Or.inl (huniq (m := 4) (by decide) hm124 cycAction_four_t_6_124 ht))
    · exact Or.inr (Or.inl (huniq (m := 5) (by decide) hm124 cycAction_five_t_6_124 ht))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inl (huniq (m := 1) (by decide) hm125 cycAction_one_t_6_125 ht)))
    · exact Or.inr (Or.inr (Or.inl (huniq (m := 2) (by decide) hm125 cycAction_two_t_6_125 ht)))
    · exact Or.inr (Or.inr (Or.inl (huniq (m := 3) (by decide) hm125 cycAction_three_t_6_125 ht)))
    · exact Or.inr (Or.inr (Or.inl (huniq (m := 4) (by decide) hm125 cycAction_four_t_6_125 ht)))
    · exact Or.inr (Or.inr (Or.inl (huniq (m := 5) (by decide) hm125 cycAction_five_t_6_125 ht)))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inr (huniq (m := 1) (by decide) hm135 cycAction_one_t_6_135 ht)))
  · rintro (rfl | rfl | rfl | rfl) <;> assumption

theorem card_masterTripleSet_six : (masterTripleSet 6).card = 4 := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := master_six_ne
  rw [masterTripleSet_six, Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]

end HexagonTriples

/-! ### 2. Master Triangle-Factors (`\eqref{S_6}`) -/

section MasterTriangleFactors

theorem triangleFactor_hex_123 (D : ℝ) (a : Fin 6 → ℝ) :
    triangleFactor D a t_6_123 =
      (Real.Gamma (-cycIntervalDualSum D a 0 1) * Real.Gamma (-cycIntervalDualSum D a 1 2) *
          Real.Gamma (-cycIntervalDualSum D a 2 0)) /
        (Real.Gamma (a 0) * Real.Gamma (a 1) * Real.Gamma (a 2)) := by
  rw [triangleFactor_def, t_6_123_i, t_6_123_j, t_6_123_k]
theorem triangleFactor_hex_124 (D : ℝ) (a : Fin 6 → ℝ) :
    triangleFactor D a t_6_124 =
      (Real.Gamma (-cycIntervalDualSum D a 0 1) * Real.Gamma (-cycIntervalDualSum D a 1 3) *
          Real.Gamma (-cycIntervalDualSum D a 3 0)) /
        (Real.Gamma (a 0) * Real.Gamma (a 1) * Real.Gamma (a 3)) := by
  rw [triangleFactor_def, t_6_124_i, t_6_124_j, t_6_124_k]
theorem triangleFactor_hex_125 (D : ℝ) (a : Fin 6 → ℝ) :
    triangleFactor D a t_6_125 =
      (Real.Gamma (-cycIntervalDualSum D a 0 1) * Real.Gamma (-cycIntervalDualSum D a 1 4) *
          Real.Gamma (-cycIntervalDualSum D a 4 0)) /
        (Real.Gamma (a 0) * Real.Gamma (a 1) * Real.Gamma (a 4)) := by
  rw [triangleFactor_def, t_6_125_i, t_6_125_j, t_6_125_k]
theorem triangleFactor_hex_135 (D : ℝ) (a : Fin 6 → ℝ) :
    triangleFactor D a t_6_135 =
      (Real.Gamma (-cycIntervalDualSum D a 0 2) * Real.Gamma (-cycIntervalDualSum D a 2 4) *
          Real.Gamma (-cycIntervalDualSum D a 4 0)) /
        (Real.Gamma (a 0) * Real.Gamma (a 2) * Real.Gamma (a 4)) := by
  rw [triangleFactor_def, t_6_135_i, t_6_135_j, t_6_135_k]

end MasterTriangleFactors

/-! ### 3. Master Triple $\langle 123 \rangle$ (`Arxiv_1.tex:1582-1641`, `\eqref{H6_123}`) -/

section Master123

theorem openChamber_hex_123_zero : openChamber t_6_123 0 = ∅ := oc0 (by with_unfolding_all decide)
theorem openChamber_hex_123_one : openChamber t_6_123 1 = {3, 4, 5} :=
  oc1 (by with_unfolding_all decide)
theorem openChamber_hex_123_two : openChamber t_6_123 2 = ∅ := oc2 (by with_unfolding_all decide)
theorem chamberCard_hex_123 :
    chamberCard t_6_123 0 = 0 ∧ chamberCard t_6_123 1 = 3 ∧ chamberCard t_6_123 2 = 0 := by
  rw [chamberCard_apply, chamberCard_apply, chamberCard_apply,
    openChamber_hex_123_zero, openChamber_hex_123_one, openChamber_hex_123_two]; simp
theorem legFactor_hex_123 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    legFactor t_6_123 a x =
      (sqDist x 0 1) ^ cycIntervalDualSum (D : ℝ) a 0 1 *
        (sqDist x 1 2) ^ cycIntervalDualSum (D : ℝ) a 1 2 *
        (sqDist x 2 0) ^ cycIntervalDualSum (D : ℝ) a 2 0 *
        (sqDist x 1 3) ^ (-a 3) * (sqDist x 1 4) ^ (-a 4) * (sqDist x 1 5) ^ (-a 5) := by
  rw [legFactor_six_eq t_6_123 a x _ _ _ openChamber_hex_123_zero openChamber_hex_123_one
    openChamber_hex_123_two, t_6_123_i, t_6_123_j, t_6_123_k, Finset.prod_empty,
    Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; ring
theorem algCrossRatios_hex_123 : algCrossRatios 6 t_6_123 =
    [.quad 0 1 2 3, .quad 2 1 0 3, .quad 0 1 2 4, .quad 2 1 0 4, .cubic 0 1 2 3 4,
      .quad 0 1 2 5, .quad 2 1 0 5, .cubic 0 1 2 3 5, .cubic 0 1 2 4 5] := by
  simpa [t_6_123_def] using algCrossRatios_six_eq t_6_123 3 4 5 1 1 1 (by with_unfolding_all decide)
/-- Paper-to-algorithm cross-ratio index equivalence for $\langle 123\rangle$. -/
def paperToAlg_hex_123 : Fin 9 ≃ Fin (algCrossRatios 6 t_6_123).length :=
  finCongr (by rw [length_algCrossRatios])
theorem paperToAlg_hex_123_def :
    paperToAlg_hex_123 = finCongr (by rw [length_algCrossRatios]) := by with_unfolding_all rfl
@[simp] theorem val_paperToAlg_hex_123 (p : Fin 9) : (paperToAlg_hex_123 p : ℕ) = p.1 := by
  rw [paperToAlg_hex_123_def]; rfl
theorem crossRatios_hex_123 {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec t_6_123 x (paperToAlg_hex_123 0) =
        (sqDist x 0 1 * sqDist x 2 3) / (sqDist x 0 2 * sqDist x 1 3) ∧
      polygonalCrossRatioVec t_6_123 x (paperToAlg_hex_123 1) =
        (sqDist x 1 2 * sqDist x 0 3) / (sqDist x 0 2 * sqDist x 1 3) ∧
      polygonalCrossRatioVec t_6_123 x (paperToAlg_hex_123 2) =
        (sqDist x 0 1 * sqDist x 2 4) / (sqDist x 0 2 * sqDist x 1 4) ∧
      polygonalCrossRatioVec t_6_123 x (paperToAlg_hex_123 3) =
        (sqDist x 1 2 * sqDist x 0 4) / (sqDist x 0 2 * sqDist x 1 4) ∧
      polygonalCrossRatioVec t_6_123 x (paperToAlg_hex_123 4) =
        (sqDist x 0 1 * sqDist x 1 2 * sqDist x 3 4) /
          (sqDist x 0 2 * sqDist x 1 3 * sqDist x 1 4) ∧
      polygonalCrossRatioVec t_6_123 x (paperToAlg_hex_123 5) =
        (sqDist x 0 1 * sqDist x 2 5) / (sqDist x 0 2 * sqDist x 1 5) ∧
      polygonalCrossRatioVec t_6_123 x (paperToAlg_hex_123 6) =
        (sqDist x 1 2 * sqDist x 0 5) / (sqDist x 0 2 * sqDist x 1 5) ∧
      polygonalCrossRatioVec t_6_123 x (paperToAlg_hex_123 7) =
        (sqDist x 0 1 * sqDist x 1 2 * sqDist x 3 5) /
          (sqDist x 0 2 * sqDist x 1 3 * sqDist x 1 5) ∧
      polygonalCrossRatioVec t_6_123 x (paperToAlg_hex_123 8) =
        (sqDist x 0 1 * sqDist x 1 2 * sqDist x 4 5) /
          (sqDist x 0 2 * sqDist x 1 4 * sqDist x 1 5) :=
  let ht := algCrossRatios_hex_123; let he := val_paperToAlg_hex_123
  ⟨cq ht he 0 (by decide), cq ht he 1 (by decide), cq ht he 2 (by decide),
    cq ht he 3 (by decide), cc ht he 4 (by decide), cq ht he 5 (by decide),
    cq ht he 6 (by decide), cc ht he 7 (by decide), cc ht he 8 (by decide)⟩
theorem castSucc_hex_123 :
    (⟨0, 1, 2, by decide, by decide⟩ : OrderedTriple 5).castSucc = t_6_123 :=
  cs6 _ _ (by with_unfolding_all decide)
theorem algCrossRatios_hex_123_isPrefix :
    ((algCrossRatios 5 ⟨0, 1, 2, by decide, by decide⟩).map
        (CrossRatioDiagram.map Fin.castSucc)) <+:
      algCrossRatios 6 t_6_123 :=
  castSucc_hex_123 ▸ algCrossRatios_isPrefix _
theorem crossRatios_hex_123_prefix {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D))
    (p : Fin (algCrossRatios 5 ⟨0, 1, 2, by decide, by decide⟩).length) :
    polygonalCrossRatioVec t_6_123 x
      (Fin.castLE (by rw [length_algCrossRatios, length_algCrossRatios]; decide) p) =
      polygonalCrossRatioVec (⟨0, 1, 2, by decide, by decide⟩ : OrderedTriple 5)
        (fun l ↦ x l.castSucc) p :=
  cross_prefix_hex _ _ castSucc_hex_123 x p
theorem transianicVertexMatrix_hex_123 (l : Fin 6) (p : Fin 9) :
    transianicVertexMatrix 6 t_6_123 l (paperToAlg_hex_123 p) =
      if l = 3 then ![1, 1, 0, 0, 1, 0, 0, 1, 0] p
      else if l = 4 then ![0, 0, 1, 1, 1, 0, 0, 0, 1] p
      else if l = 5 then ![0, 0, 0, 0, 0, 1, 1, 1, 1] p else 1 :=
  tvm_six_eq algCrossRatios_hex_123 val_paperToAlg_hex_123
    (fun l p ↦ if l = 3 then ![1, 1, 0, 0, 1, 0, 0, 1, 0] p
      else if l = 4 then ![0, 0, 1, 1, 1, 0, 0, 0, 1] p
      else if l = 5 then ![0, 0, 0, 0, 0, 1, 1, 1, 1] p else 1)
    (by with_unfolding_all decide) l p
theorem transianicTriangleMatrix_hex_123 (e : Fin 3) (p : Fin 9) :
    transianicTriangleMatrix 6 t_6_123 e (paperToAlg_hex_123 p) =
      if e = 0 then ![1, 0, 1, 0, 1, 1, 0, 1, 1] p
      else if e = 1 then ![0, 1, 0, 1, 1, 0, 1, 1, 1] p
      else ![-1, -1, -1, -1, -1, -1, -1, -1, -1] p :=
  ttm_six_eq algCrossRatios_hex_123 val_paperToAlg_hex_123 _ _ _ (by with_unfolding_all decide) e p
theorem polygonalFunction_hex_123 (D : ℝ) (a : Fin 6 → ℝ) (y : Fin 9 → ℝ) :
    polygonalFunction D t_6_123 a (y ∘ (paperToAlg_hex_123).symm) =
      ∑' m : Fin 9 → ℕ,
        (∏ l : Fin 9, y l ^ m l / (m l).factorial) *
          (((ascPochhammer ℝ (m 0 + m 1 + m 4 + m 7)).eval (a 3) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4 + m 8)).eval (a 4) *
              (ascPochhammer ℝ (m 5 + m 6 + m 7 + m 8)).eval (a 5) *
              (-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3 + m 5 + m 6)) /
            (intPochhammer (1 + cycIntervalDualSum D a 0 1)
                ((m 0 : ℤ) + m 2 + m 4 + m 5 + m 7 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 1 2)
                ((m 1 : ℤ) + m 3 + m 4 + m 6 + m 7 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 2 0)
                (-(m 0 : ℤ) - m 1 - m 2 - m 3 - m 4 - m 5 - m 6 - m 7 - m 8))) :=
  polygonalFunction_six_eq algCrossRatios_hex_123 val_paperToAlg_hex_123 3 4 5
    (mkFin9 1 0 1 0 1 1 0 1 1) (mkFin9 0 1 0 1 1 0 1 1 1)
    (mkFin9 (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1)) (by with_unfolding_all decide)
    fun m ↦ by simp_rw [sum_mkFin9_int]; exact ⟨by ring, by ring, by ring⟩
theorem polygonalFunction_hex_123_reduction (D : ℝ) {a : Fin 6 → ℝ} (ha : a 5 = 0)
    (y : Fin (algCrossRatios 6 t_6_123).length → ℝ)
    (y₀ : Fin (algCrossRatios 5 ⟨0, 1, 2, by decide, by decide⟩).length → ℝ)
    (hy : ∀ p : Fin (algCrossRatios 5 ⟨0, 1, 2, by decide, by decide⟩).length,
      y (Fin.castLE (by rw [length_algCrossRatios, length_algCrossRatios]; decide) p) = y₀ p) :
    polygonalFunction D t_6_123 a y =
      polygonalFunction D (⟨0, 1, 2, by decide, by decide⟩ : OrderedTriple 5)
        (fun l ↦ a l.castSucc) y₀ :=
  reduction_hex D _ _ castSucc_hex_123 ha y y₀ hy
theorem polygonalFunctionEval_hex_123_reduction (D : ℕ) {a : Fin 6 → ℝ} (ha : a 5 = 0)
    (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    polygonalFunctionEval D t_6_123 a x =
      polygonalFunctionEval D (⟨0, 1, 2, by decide, by decide⟩ : OrderedTriple 5)
        (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) :=
  reductionEval_hex D _ _ castSucc_hex_123 ha x

end Master123

/-! ### 4. Master Triple $\langle 124 \rangle$ (`Arxiv_1.tex:1643-1693`, `\eqref{H6_124}`) -/

section Master124

theorem openChamber_hex_124_zero : openChamber t_6_124 0 = {2} := oc0 (by with_unfolding_all decide)
theorem openChamber_hex_124_one : openChamber t_6_124 1 = {4, 5} :=
  oc1 (by with_unfolding_all decide)
theorem openChamber_hex_124_two : openChamber t_6_124 2 = ∅ := oc2 (by with_unfolding_all decide)
theorem chamberCard_hex_124 :
    chamberCard t_6_124 0 = 1 ∧ chamberCard t_6_124 1 = 2 ∧ chamberCard t_6_124 2 = 0 := by
  rw [chamberCard_apply, chamberCard_apply, chamberCard_apply,
    openChamber_hex_124_zero, openChamber_hex_124_one, openChamber_hex_124_two]; simp
theorem legFactor_hex_124 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    legFactor t_6_124 a x =
      (sqDist x 0 1) ^ cycIntervalDualSum (D : ℝ) a 0 1 *
        (sqDist x 1 3) ^ cycIntervalDualSum (D : ℝ) a 1 3 *
        (sqDist x 3 0) ^ cycIntervalDualSum (D : ℝ) a 3 0 *
        (sqDist x 0 2) ^ (-a 2) * (sqDist x 1 4) ^ (-a 4) * (sqDist x 1 5) ^ (-a 5) := by
  rw [legFactor_six_eq t_6_124 a x _ _ _ openChamber_hex_124_zero openChamber_hex_124_one
    openChamber_hex_124_two, t_6_124_i, t_6_124_j, t_6_124_k, Finset.prod_singleton,
    Finset.prod_pair (by decide), Finset.prod_empty]; ring
theorem algCrossRatios_hex_124 : algCrossRatios 6 t_6_124 =
    [.quad 3 0 1 2, .quad 1 0 3 2, .quad 0 1 3 4, .quad 3 1 0 4, .quad 0 1 2 4,
      .quad 0 1 3 5, .quad 3 1 0 5, .quad 0 1 2 5, .cubic 0 1 3 4 5] := by
  simpa [t_6_124_def] using algCrossRatios_six_eq t_6_124 2 4 5 0 1 1 (by with_unfolding_all decide)
/-- Paper-to-algorithm cross-ratio index equivalence for $\langle 124\rangle$. -/
def paperToAlg_hex_124 : Fin 9 ≃ Fin (algCrossRatios 6 t_6_124).length :=
  (Equiv.swap (2 : Fin 9) 3).trans (finCongr (by rw [length_algCrossRatios]))
theorem paperToAlg_hex_124_def :
    paperToAlg_hex_124 =
      (Equiv.swap (2 : Fin 9) 3).trans (finCongr (by rw [length_algCrossRatios])) := by
  with_unfolding_all rfl
@[simp] theorem val_paperToAlg_hex_124 (p : Fin 9) :
    (paperToAlg_hex_124 p : ℕ) = (Equiv.swap (2 : Fin 9) 3 p : ℕ) := by
  rw [paperToAlg_hex_124_def]; rfl
private theorem val_paperToAlg_hex_124_perm (p : Fin 9) :
    (paperToAlg_hex_124 p : ℕ) = (permSwap23 p : ℕ) := by
  rw [val_paperToAlg_hex_124]; revert p; decide
theorem crossRatios_hex_124 {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec t_6_124 x (paperToAlg_hex_124 0) =
        (sqDist x 1 2 * sqDist x 0 3) / (sqDist x 0 2 * sqDist x 1 3) ∧
      polygonalCrossRatioVec t_6_124 x (paperToAlg_hex_124 1) =
        (sqDist x 0 1 * sqDist x 2 3) / (sqDist x 0 2 * sqDist x 1 3) ∧
      polygonalCrossRatioVec t_6_124 x (paperToAlg_hex_124 2) =
        (sqDist x 1 3 * sqDist x 0 4) / (sqDist x 0 3 * sqDist x 1 4) ∧
      polygonalCrossRatioVec t_6_124 x (paperToAlg_hex_124 3) =
        (sqDist x 0 1 * sqDist x 3 4) / (sqDist x 0 3 * sqDist x 1 4) ∧
      polygonalCrossRatioVec t_6_124 x (paperToAlg_hex_124 4) =
        (sqDist x 0 1 * sqDist x 2 4) / (sqDist x 0 2 * sqDist x 1 4) ∧
      polygonalCrossRatioVec t_6_124 x (paperToAlg_hex_124 5) =
        (sqDist x 0 1 * sqDist x 3 5) / (sqDist x 0 3 * sqDist x 1 5) ∧
      polygonalCrossRatioVec t_6_124 x (paperToAlg_hex_124 6) =
        (sqDist x 1 3 * sqDist x 0 5) / (sqDist x 0 3 * sqDist x 1 5) ∧
      polygonalCrossRatioVec t_6_124 x (paperToAlg_hex_124 7) =
        (sqDist x 0 1 * sqDist x 2 5) / (sqDist x 0 2 * sqDist x 1 5) ∧
      polygonalCrossRatioVec t_6_124 x (paperToAlg_hex_124 8) =
        (sqDist x 0 1 * sqDist x 1 3 * sqDist x 4 5) /
          (sqDist x 0 3 * sqDist x 1 4 * sqDist x 1 5) :=
  let ht := algCrossRatios_hex_124; let he := val_paperToAlg_hex_124_perm
  ⟨cq ht he 0 (by decide), cq ht he 1 (by decide), cq ht he 2 (by decide),
    cq ht he 3 (by decide), cq ht he 4 (by decide), cq ht he 5 (by decide),
    cq ht he 6 (by decide), cq ht he 7 (by decide), cc ht he 8 (by decide)⟩
theorem castSucc_hex_124 :
    (⟨0, 1, 3, by decide, by decide⟩ : OrderedTriple 5).castSucc = t_6_124 :=
  cs6 _ _ (by with_unfolding_all decide)
theorem algCrossRatios_hex_124_isPrefix :
    ((algCrossRatios 5 ⟨0, 1, 3, by decide, by decide⟩).map
        (CrossRatioDiagram.map Fin.castSucc)) <+:
      algCrossRatios 6 t_6_124 :=
  castSucc_hex_124 ▸ algCrossRatios_isPrefix _
theorem crossRatios_hex_124_prefix {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D))
    (p : Fin (algCrossRatios 5 ⟨0, 1, 3, by decide, by decide⟩).length) :
    polygonalCrossRatioVec t_6_124 x
      (Fin.castLE (by rw [length_algCrossRatios, length_algCrossRatios]; decide) p) =
      polygonalCrossRatioVec (⟨0, 1, 3, by decide, by decide⟩ : OrderedTriple 5)
        (fun l ↦ x l.castSucc) p :=
  cross_prefix_hex _ _ castSucc_hex_124 x p
theorem transianicVertexMatrix_hex_124 (l : Fin 6) (p : Fin 9) :
    transianicVertexMatrix 6 t_6_124 l (paperToAlg_hex_124 p) =
      if l = 2 then ![1, 1, 0, 0, 1, 0, 0, 1, 0] p
      else if l = 3 then ![1, 1, 1, 1, 0, 1, 1, 0, 1] p
      else if l = 4 then ![0, 0, 1, 1, 1, 0, 0, 0, 1] p
      else if l = 5 then ![0, 0, 0, 0, 0, 1, 1, 1, 1] p else 1 :=
  tvm_six_eq algCrossRatios_hex_124 val_paperToAlg_hex_124_perm
    (fun l p ↦ if l = 2 then ![1, 1, 0, 0, 1, 0, 0, 1, 0] p
      else if l = 3 then ![1, 1, 1, 1, 0, 1, 1, 0, 1] p
      else if l = 4 then ![0, 0, 1, 1, 1, 0, 0, 0, 1] p
      else if l = 5 then ![0, 0, 0, 0, 0, 1, 1, 1, 1] p else 1)
    (by with_unfolding_all decide) l p
theorem transianicTriangleMatrix_hex_124 (e : Fin 3) (p : Fin 9) :
    transianicTriangleMatrix 6 t_6_124 e (paperToAlg_hex_124 p) =
      if e = 0 then ![0, 1, 0, 1, 1, 1, 0, 1, 1] p
      else if e = 1 then ![-1, -1, 1, 0, 0, 0, 1, 0, 1] p
      else ![1, 0, -1, -1, 0, -1, -1, 0, -1] p :=
  ttm_six_eq algCrossRatios_hex_124 val_paperToAlg_hex_124_perm _ _ _
    (by with_unfolding_all decide) e p
theorem polygonalFunction_hex_124 (D : ℝ) (a : Fin 6 → ℝ) (y : Fin 9 → ℝ) :
    polygonalFunction D t_6_124 a (y ∘ (paperToAlg_hex_124).symm) =
      ∑' m : Fin 9 → ℕ,
        (∏ l : Fin 9, y l ^ m l / (m l).factorial) *
          (((ascPochhammer ℝ (m 0 + m 1 + m 4 + m 7)).eval (a 2) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4 + m 8)).eval (a 4) *
              (ascPochhammer ℝ (m 5 + m 6 + m 7 + m 8)).eval (a 5) *
              (-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3 + m 5 + m 6)) /
            (intPochhammer (1 + cycIntervalDualSum D a 0 1)
                ((m 1 : ℤ) + m 3 + m 4 + m 5 + m 7 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 1 3)
                (-(m 0 : ℤ) - m 1 + m 2 + m 6 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 3 0)
                ((m 0 : ℤ) - m 2 - m 3 - m 5 - m 6 - m 8))) :=
  polygonalFunction_six_eq algCrossRatios_hex_124 val_paperToAlg_hex_124_perm 2 4 5
    (mkFin9 0 1 0 1 1 1 0 1 1) (mkFin9 (-1) (-1) 1 0 0 0 1 0 1)
    (mkFin9 1 0 (-1) (-1) 0 (-1) (-1) 0 (-1)) (by with_unfolding_all decide)
    fun m ↦ by simp_rw [sum_mkFin9_int]; exact ⟨by ring, by ring, by ring⟩
theorem polygonalFunction_hex_124_reduction (D : ℝ) {a : Fin 6 → ℝ} (ha : a 5 = 0)
    (y : Fin (algCrossRatios 6 t_6_124).length → ℝ)
    (y₀ : Fin (algCrossRatios 5 ⟨0, 1, 3, by decide, by decide⟩).length → ℝ)
    (hy : ∀ p : Fin (algCrossRatios 5 ⟨0, 1, 3, by decide, by decide⟩).length,
      y (Fin.castLE (by rw [length_algCrossRatios, length_algCrossRatios]; decide) p) = y₀ p) :
    polygonalFunction D t_6_124 a y =
      polygonalFunction D (⟨0, 1, 3, by decide, by decide⟩ : OrderedTriple 5)
        (fun l ↦ a l.castSucc) y₀ :=
  reduction_hex D _ _ castSucc_hex_124 ha y y₀ hy
theorem polygonalFunctionEval_hex_124_reduction (D : ℕ) {a : Fin 6 → ℝ} (ha : a 5 = 0)
    (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    polygonalFunctionEval D t_6_124 a x =
      polygonalFunctionEval D (⟨0, 1, 3, by decide, by decide⟩ : OrderedTriple 5)
        (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) :=
  reductionEval_hex D _ _ castSucc_hex_124 ha x

end Master124

/-! ### 5. Master Triple $\langle 125 \rangle$ (`Arxiv_1.tex:1695-1749`, `\eqref{H6_125}`) -/

section Master125

theorem openChamber_hex_125_zero : openChamber t_6_125 0 = {2, 3} :=
  oc0 (by with_unfolding_all decide)
theorem openChamber_hex_125_one : openChamber t_6_125 1 = {5} := oc1 (by with_unfolding_all decide)
theorem openChamber_hex_125_two : openChamber t_6_125 2 = ∅ := oc2 (by with_unfolding_all decide)
theorem chamberCard_hex_125 :
    chamberCard t_6_125 0 = 2 ∧ chamberCard t_6_125 1 = 1 ∧ chamberCard t_6_125 2 = 0 := by
  rw [chamberCard_apply, chamberCard_apply, chamberCard_apply,
    openChamber_hex_125_zero, openChamber_hex_125_one, openChamber_hex_125_two]; simp
theorem legFactor_hex_125 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    legFactor t_6_125 a x =
      (sqDist x 0 1) ^ cycIntervalDualSum (D : ℝ) a 0 1 *
        (sqDist x 1 4) ^ cycIntervalDualSum (D : ℝ) a 1 4 *
        (sqDist x 4 0) ^ cycIntervalDualSum (D : ℝ) a 4 0 *
        (sqDist x 0 2) ^ (-a 2) * (sqDist x 0 3) ^ (-a 3) * (sqDist x 1 5) ^ (-a 5) := by
  rw [legFactor_six_eq t_6_125 a x _ _ _ openChamber_hex_125_zero openChamber_hex_125_one
    openChamber_hex_125_two, t_6_125_i, t_6_125_j, t_6_125_k, Finset.prod_pair (by decide),
    Finset.prod_singleton, Finset.prod_empty]; ring
theorem algCrossRatios_hex_125 : algCrossRatios 6 t_6_125 =
    [.quad 4 0 1 2, .quad 1 0 4 2, .quad 4 0 1 3, .quad 1 0 4 3, .cubic 4 0 1 2 3,
      .quad 0 1 4 5, .quad 4 1 0 5, .quad 0 1 2 5, .quad 0 1 3 5] := by
  simpa [t_6_125_def] using algCrossRatios_six_eq t_6_125 2 3 5 0 0 1 (by with_unfolding_all decide)
/-- Paper-to-algorithm cross-ratio index equivalence for $\langle 125\rangle$. -/
def paperToAlg_hex_125 : Fin 9 ≃ Fin (algCrossRatios 6 t_6_125).length :=
  finCongr (by rw [length_algCrossRatios])
theorem paperToAlg_hex_125_def :
    paperToAlg_hex_125 = finCongr (by rw [length_algCrossRatios]) := by with_unfolding_all rfl
@[simp] theorem val_paperToAlg_hex_125 (p : Fin 9) : (paperToAlg_hex_125 p : ℕ) = p.1 := by
  rw [paperToAlg_hex_125_def]; rfl
theorem crossRatios_hex_125 {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec t_6_125 x (paperToAlg_hex_125 0) =
        (sqDist x 1 2 * sqDist x 0 4) / (sqDist x 0 2 * sqDist x 1 4) ∧
      polygonalCrossRatioVec t_6_125 x (paperToAlg_hex_125 1) =
        (sqDist x 0 1 * sqDist x 2 4) / (sqDist x 0 2 * sqDist x 1 4) ∧
      polygonalCrossRatioVec t_6_125 x (paperToAlg_hex_125 2) =
        (sqDist x 1 3 * sqDist x 0 4) / (sqDist x 0 3 * sqDist x 1 4) ∧
      polygonalCrossRatioVec t_6_125 x (paperToAlg_hex_125 3) =
        (sqDist x 0 1 * sqDist x 3 4) / (sqDist x 0 3 * sqDist x 1 4) ∧
      polygonalCrossRatioVec t_6_125 x (paperToAlg_hex_125 4) =
        (sqDist x 0 1 * sqDist x 0 4 * sqDist x 2 3) /
          (sqDist x 0 2 * sqDist x 0 3 * sqDist x 1 4) ∧
      polygonalCrossRatioVec t_6_125 x (paperToAlg_hex_125 5) =
        (sqDist x 0 1 * sqDist x 4 5) / (sqDist x 1 5 * sqDist x 0 4) ∧
      polygonalCrossRatioVec t_6_125 x (paperToAlg_hex_125 6) =
        (sqDist x 1 4 * sqDist x 0 5) / (sqDist x 1 5 * sqDist x 0 4) ∧
      polygonalCrossRatioVec t_6_125 x (paperToAlg_hex_125 7) =
        (sqDist x 0 1 * sqDist x 2 5) / (sqDist x 0 2 * sqDist x 1 5) ∧
      polygonalCrossRatioVec t_6_125 x (paperToAlg_hex_125 8) =
        (sqDist x 0 1 * sqDist x 3 5) / (sqDist x 0 3 * sqDist x 1 5) :=
  let ht := algCrossRatios_hex_125; let he := val_paperToAlg_hex_125
  ⟨cq ht he 0 (by decide), cq ht he 1 (by decide), cq ht he 2 (by decide),
    cq ht he 3 (by decide), cc ht he 4 (by decide), cq ht he 5 (by decide),
    cq ht he 6 (by decide), cq ht he 7 (by decide), cq ht he 8 (by decide)⟩
theorem castSucc_hex_125 :
    (⟨0, 1, 4, by decide, by decide⟩ : OrderedTriple 5).castSucc = t_6_125 :=
  cs6 _ _ (by with_unfolding_all decide)
theorem algCrossRatios_hex_125_isPrefix :
    ((algCrossRatios 5 ⟨0, 1, 4, by decide, by decide⟩).map
        (CrossRatioDiagram.map Fin.castSucc)) <+:
      algCrossRatios 6 t_6_125 :=
  castSucc_hex_125 ▸ algCrossRatios_isPrefix _
theorem crossRatios_hex_125_prefix {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D))
    (p : Fin (algCrossRatios 5 ⟨0, 1, 4, by decide, by decide⟩).length) :
    polygonalCrossRatioVec t_6_125 x
      (Fin.castLE (by rw [length_algCrossRatios, length_algCrossRatios]; decide) p) =
      polygonalCrossRatioVec (⟨0, 1, 4, by decide, by decide⟩ : OrderedTriple 5)
        (fun l ↦ x l.castSucc) p :=
  cross_prefix_hex _ _ castSucc_hex_125 x p
theorem transianicVertexMatrix_hex_125 (l : Fin 6) (p : Fin 9) :
    transianicVertexMatrix 6 t_6_125 l (paperToAlg_hex_125 p) =
      if l = 2 then ![1, 1, 0, 0, 1, 0, 0, 1, 0] p
      else if l = 3 then ![0, 0, 1, 1, 1, 0, 0, 0, 1] p
      else if l = 4 then ![1, 1, 1, 1, 1, 1, 1, 0, 0] p
      else if l = 5 then ![0, 0, 0, 0, 0, 1, 1, 1, 1] p else 1 :=
  tvm_six_eq algCrossRatios_hex_125 val_paperToAlg_hex_125
    (fun l p ↦ if l = 2 then ![1, 1, 0, 0, 1, 0, 0, 1, 0] p
      else if l = 3 then ![0, 0, 1, 1, 1, 0, 0, 0, 1] p
      else if l = 4 then ![1, 1, 1, 1, 1, 1, 1, 0, 0] p
      else if l = 5 then ![0, 0, 0, 0, 0, 1, 1, 1, 1] p else 1)
    (by with_unfolding_all decide) l p
theorem transianicTriangleMatrix_hex_125 (e : Fin 3) (p : Fin 9) :
    transianicTriangleMatrix 6 t_6_125 e (paperToAlg_hex_125 p) =
      if e = 0 then ![0, 1, 0, 1, 1, 1, 0, 1, 1] p
      else if e = 1 then ![-1, -1, -1, -1, -1, 0, 1, 0, 0] p
      else ![1, 0, 1, 0, 1, -1, -1, 0, 0] p :=
  ttm_six_eq algCrossRatios_hex_125 val_paperToAlg_hex_125 _ _ _
    (by with_unfolding_all decide) e p
theorem polygonalFunction_hex_125 (D : ℝ) (a : Fin 6 → ℝ) (y : Fin 9 → ℝ) :
    polygonalFunction D t_6_125 a (y ∘ (paperToAlg_hex_125).symm) =
      ∑' m : Fin 9 → ℕ,
        (∏ l : Fin 9, y l ^ m l / (m l).factorial) *
          (((ascPochhammer ℝ (m 0 + m 1 + m 4 + m 7)).eval (a 2) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4 + m 8)).eval (a 3) *
              (ascPochhammer ℝ (m 5 + m 6 + m 7 + m 8)).eval (a 5) *
              (-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3 + m 5 + m 6)) /
            (intPochhammer (1 + cycIntervalDualSum D a 0 1)
                ((m 1 : ℤ) + m 3 + m 4 + m 5 + m 7 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 1 4)
                (-(m 0 : ℤ) - m 1 - m 2 - m 3 - m 4 + m 6) *
              intPochhammer (1 + cycIntervalDualSum D a 4 0)
                ((m 0 : ℤ) + m 2 + m 4 - m 5 - m 6))) :=
  polygonalFunction_six_eq algCrossRatios_hex_125 val_paperToAlg_hex_125 2 3 5
    (mkFin9 0 1 0 1 1 1 0 1 1) (mkFin9 (-1) (-1) (-1) (-1) (-1) 0 1 0 0)
    (mkFin9 1 0 1 0 1 (-1) (-1) 0 0) (by with_unfolding_all decide)
    fun m ↦ by simp_rw [sum_mkFin9_int]; exact ⟨by ring, by ring, by ring⟩
theorem polygonalFunction_hex_125_reduction (D : ℝ) {a : Fin 6 → ℝ} (ha : a 5 = 0)
    (y : Fin (algCrossRatios 6 t_6_125).length → ℝ)
    (y₀ : Fin (algCrossRatios 5 ⟨0, 1, 4, by decide, by decide⟩).length → ℝ)
    (hy : ∀ p : Fin (algCrossRatios 5 ⟨0, 1, 4, by decide, by decide⟩).length,
      y (Fin.castLE (by rw [length_algCrossRatios, length_algCrossRatios]; decide) p) = y₀ p) :
    polygonalFunction D t_6_125 a y =
      polygonalFunction D (⟨0, 1, 4, by decide, by decide⟩ : OrderedTriple 5)
        (fun l ↦ a l.castSucc) y₀ :=
  reduction_hex D _ _ castSucc_hex_125 ha y y₀ hy
theorem polygonalFunctionEval_hex_125_reduction (D : ℕ) {a : Fin 6 → ℝ} (ha : a 5 = 0)
    (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    polygonalFunctionEval D t_6_125 a x =
      polygonalFunctionEval D (⟨0, 1, 4, by decide, by decide⟩ : OrderedTriple 5)
        (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) :=
  reductionEval_hex D _ _ castSucc_hex_125 ha x

end Master125

/-! ### 6. Master Triple $\langle 135 \rangle$ (`Arxiv_1.tex:1751-1800`, `\eqref{H6_135}`) -/

section Master135

theorem openChamber_hex_135_zero : openChamber t_6_135 0 = {3} := oc0 (by with_unfolding_all decide)
theorem openChamber_hex_135_one : openChamber t_6_135 1 = {5} := oc1 (by with_unfolding_all decide)
theorem openChamber_hex_135_two : openChamber t_6_135 2 = {1} := oc2 (by with_unfolding_all decide)
theorem chamberCard_hex_135 :
    chamberCard t_6_135 0 = 1 ∧ chamberCard t_6_135 1 = 1 ∧ chamberCard t_6_135 2 = 1 := by
  rw [chamberCard_apply, chamberCard_apply, chamberCard_apply,
    openChamber_hex_135_zero, openChamber_hex_135_one, openChamber_hex_135_two]; simp
theorem legFactor_hex_135 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    legFactor t_6_135 a x =
      (sqDist x 0 2) ^ cycIntervalDualSum (D : ℝ) a 0 2 *
        (sqDist x 2 4) ^ cycIntervalDualSum (D : ℝ) a 2 4 *
        (sqDist x 4 0) ^ cycIntervalDualSum (D : ℝ) a 4 0 *
        (sqDist x 0 3) ^ (-a 3) * (sqDist x 2 5) ^ (-a 5) * (sqDist x 1 4) ^ (-a 1) := by
  rw [legFactor_six_eq t_6_135 a x _ _ _ openChamber_hex_135_zero openChamber_hex_135_one
    openChamber_hex_135_two, t_6_135_i, t_6_135_j, t_6_135_k, Finset.prod_singleton,
    Finset.prod_singleton, Finset.prod_singleton, sqDist_comm x 4 1]; ring
theorem algCrossRatios_hex_135 : algCrossRatios 6 t_6_135 =
    [.quad 2 4 0 1, .quad 0 4 2 1, .quad 4 0 2 3, .quad 2 0 4 3, .quad 4 0 1 3,
      .quad 0 2 4 5, .quad 4 2 0 5, .quad 4 2 1 5, .quad 0 2 3 5] := by
  simpa [t_6_135_def] using algCrossRatios_six_eq t_6_135 1 3 5 2 0 1 (by with_unfolding_all decide)
theorem all_quad_hex_135 : ∀ d ∈ algCrossRatios 6 t_6_135, d.isQuad = true := by
  rw [algCrossRatios_hex_135]; intro d hd
  rcases (by simpa using hd : d = .quad 2 4 0 1 ∨ d = .quad 0 4 2 1 ∨ d = .quad 4 0 2 3 ∨
    d = .quad 2 0 4 3 ∨ d = .quad 4 0 1 3 ∨ d = .quad 0 2 4 5 ∨ d = .quad 4 2 0 5 ∨
    d = .quad 4 2 1 5 ∨ d = .quad 0 2 3 5) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem no_cubic_hex_135 : ∀ d ∈ algCrossRatios 6 t_6_135, d.isCubic = false := by
  rw [algCrossRatios_hex_135]; intro d hd
  rcases (by simpa using hd : d = .quad 2 4 0 1 ∨ d = .quad 0 4 2 1 ∨ d = .quad 4 0 2 3 ∨
    d = .quad 2 0 4 3 ∨ d = .quad 4 0 1 3 ∨ d = .quad 0 2 4 5 ∨ d = .quad 4 2 0 5 ∨
    d = .quad 4 2 1 5 ∨ d = .quad 0 2 3 5) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
/-- Paper-to-algorithm cross-ratio index equivalence for $\langle 135\rangle$. -/
def paperToAlg_hex_135 : Fin 9 ≃ Fin (algCrossRatios 6 t_6_135).length :=
  (Equiv.swap (2 : Fin 9) 3).trans (finCongr (by rw [length_algCrossRatios]))
theorem paperToAlg_hex_135_def :
    paperToAlg_hex_135 =
      (Equiv.swap (2 : Fin 9) 3).trans (finCongr (by rw [length_algCrossRatios])) := by
  with_unfolding_all rfl
@[simp] theorem val_paperToAlg_hex_135 (p : Fin 9) :
    (paperToAlg_hex_135 p : ℕ) = (Equiv.swap (2 : Fin 9) 3 p : ℕ) := by
  rw [paperToAlg_hex_135_def]; rfl
private theorem val_paperToAlg_hex_135_perm (p : Fin 9) :
    (paperToAlg_hex_135 p : ℕ) = (permSwap23 p : ℕ) := by
  rw [val_paperToAlg_hex_135]; revert p; decide
theorem crossRatios_hex_135 {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    polygonalCrossRatioVec t_6_135 x (paperToAlg_hex_135 0) =
        (sqDist x 2 4 * sqDist x 0 1) / (sqDist x 1 4 * sqDist x 0 2) ∧
      polygonalCrossRatioVec t_6_135 x (paperToAlg_hex_135 1) =
        (sqDist x 0 4 * sqDist x 1 2) / (sqDist x 0 2 * sqDist x 1 4) ∧
      polygonalCrossRatioVec t_6_135 x (paperToAlg_hex_135 2) =
        (sqDist x 0 2 * sqDist x 3 4) / (sqDist x 0 3 * sqDist x 2 4) ∧
      polygonalCrossRatioVec t_6_135 x (paperToAlg_hex_135 3) =
        (sqDist x 0 4 * sqDist x 2 3) / (sqDist x 0 3 * sqDist x 2 4) ∧
      polygonalCrossRatioVec t_6_135 x (paperToAlg_hex_135 4) =
        (sqDist x 0 4 * sqDist x 1 3) / (sqDist x 0 3 * sqDist x 1 4) ∧
      polygonalCrossRatioVec t_6_135 x (paperToAlg_hex_135 5) =
        (sqDist x 0 2 * sqDist x 4 5) / (sqDist x 0 4 * sqDist x 2 5) ∧
      polygonalCrossRatioVec t_6_135 x (paperToAlg_hex_135 6) =
        (sqDist x 2 4 * sqDist x 0 5) / (sqDist x 0 4 * sqDist x 2 5) ∧
      polygonalCrossRatioVec t_6_135 x (paperToAlg_hex_135 7) =
        (sqDist x 2 4 * sqDist x 1 5) / (sqDist x 1 4 * sqDist x 2 5) ∧
      polygonalCrossRatioVec t_6_135 x (paperToAlg_hex_135 8) =
        (sqDist x 0 2 * sqDist x 3 5) / (sqDist x 0 3 * sqDist x 2 5) :=
  let ht := algCrossRatios_hex_135; let he := val_paperToAlg_hex_135_perm
  ⟨cq ht he 0 (by decide), cq ht he 1 (by decide), cq ht he 2 (by decide),
    cq ht he 3 (by decide), cq ht he 4 (by decide), cq ht he 5 (by decide),
    cq ht he 6 (by decide), cq ht he 7 (by decide), cq ht he 8 (by decide)⟩
theorem castSucc_hex_135 :
    (⟨0, 2, 4, by decide, by decide⟩ : OrderedTriple 5).castSucc = t_6_135 :=
  cs6 _ _ (by with_unfolding_all decide)
theorem algCrossRatios_hex_135_isPrefix :
    ((algCrossRatios 5 ⟨0, 2, 4, by decide, by decide⟩).map
        (CrossRatioDiagram.map Fin.castSucc)) <+:
      algCrossRatios 6 t_6_135 :=
  castSucc_hex_135 ▸ algCrossRatios_isPrefix _
theorem crossRatios_hex_135_prefix {D : ℕ} (x : Fin 6 → EuclideanSpace ℝ (Fin D))
    (p : Fin (algCrossRatios 5 ⟨0, 2, 4, by decide, by decide⟩).length) :
    polygonalCrossRatioVec t_6_135 x
      (Fin.castLE (by rw [length_algCrossRatios, length_algCrossRatios]; decide) p) =
      polygonalCrossRatioVec (⟨0, 2, 4, by decide, by decide⟩ : OrderedTriple 5)
        (fun l ↦ x l.castSucc) p :=
  cross_prefix_hex _ _ castSucc_hex_135 x p
theorem transianicVertexMatrix_hex_135 (l : Fin 6) (p : Fin 9) :
    transianicVertexMatrix 6 t_6_135 l (paperToAlg_hex_135 p) =
      if l = 0 then ![1, 1, 1, 1, 1, 1, 1, 0, 1] p
      else if l = 1 then ![1, 1, 0, 0, 1, 0, 0, 1, 0] p
      else if l = 2 then ![1, 1, 1, 1, 0, 1, 1, 1, 1] p
      else if l = 3 then ![0, 0, 1, 1, 1, 0, 0, 0, 1] p
      else if l = 4 then ![1, 1, 1, 1, 1, 1, 1, 1, 0] p
      else ![0, 0, 0, 0, 0, 1, 1, 1, 1] p :=
  tvm_six_eq algCrossRatios_hex_135 val_paperToAlg_hex_135_perm
    (fun l p ↦ if l = 0 then ![1, 1, 1, 1, 1, 1, 1, 0, 1] p
      else if l = 1 then ![1, 1, 0, 0, 1, 0, 0, 1, 0] p
      else if l = 2 then ![1, 1, 1, 1, 0, 1, 1, 1, 1] p
      else if l = 3 then ![0, 0, 1, 1, 1, 0, 0, 0, 1] p
      else if l = 4 then ![1, 1, 1, 1, 1, 1, 1, 1, 0] p
      else ![0, 0, 0, 0, 0, 1, 1, 1, 1] p)
    (by with_unfolding_all decide) l p
theorem transianicTriangleMatrix_hex_135 (e : Fin 3) (p : Fin 9) :
    transianicTriangleMatrix 6 t_6_135 e (paperToAlg_hex_135 p) =
      if e = 0 then ![-1, -1, 1, 0, 0, 1, 0, 0, 1] p
      else if e = 1 then ![1, 0, -1, -1, 0, 0, 1, 1, 0] p
      else ![0, 1, 0, 1, 1, -1, -1, 0, 0] p :=
  ttm_six_eq algCrossRatios_hex_135 val_paperToAlg_hex_135_perm _ _ _
    (by with_unfolding_all decide) e p
theorem polygonalFunction_hex_135 (D : ℝ) (a : Fin 6 → ℝ) (y : Fin 9 → ℝ) :
    polygonalFunction D t_6_135 a (y ∘ (paperToAlg_hex_135).symm) =
      ∑' m : Fin 9 → ℕ,
        (∏ l : Fin 9, y l ^ m l / (m l).factorial) *
          (((ascPochhammer ℝ (m 0 + m 1 + m 4 + m 7)).eval (a 1) *
              (ascPochhammer ℝ (m 2 + m 3 + m 4 + m 8)).eval (a 3) *
              (ascPochhammer ℝ (m 5 + m 6 + m 7 + m 8)).eval (a 5) *
              (-1 : ℝ) ^ (m 0 + m 1 + m 2 + m 3 + m 5 + m 6)) /
            (intPochhammer (1 + cycIntervalDualSum D a 0 2)
                (-(m 0 : ℤ) - m 1 + m 2 + m 5 + m 8) *
              intPochhammer (1 + cycIntervalDualSum D a 2 4)
                ((m 0 : ℤ) - m 2 - m 3 + m 6 + m 7) *
              intPochhammer (1 + cycIntervalDualSum D a 4 0)
                ((m 1 : ℤ) + m 3 + m 4 - m 5 - m 6))) :=
  polygonalFunction_six_eq algCrossRatios_hex_135 val_paperToAlg_hex_135_perm 1 3 5
    (mkFin9 (-1) (-1) 1 0 0 1 0 0 1) (mkFin9 1 0 (-1) (-1) 0 0 1 1 0)
    (mkFin9 0 1 0 1 1 (-1) (-1) 0 0) (by with_unfolding_all decide)
    fun m ↦ by simp_rw [sum_mkFin9_int]; exact ⟨by ring, by ring, by ring⟩
theorem polygonalFunction_hex_135_reduction (D : ℝ) {a : Fin 6 → ℝ} (ha : a 5 = 0)
    (y : Fin (algCrossRatios 6 t_6_135).length → ℝ)
    (y₀ : Fin (algCrossRatios 5 ⟨0, 2, 4, by decide, by decide⟩).length → ℝ)
    (hy : ∀ p : Fin (algCrossRatios 5 ⟨0, 2, 4, by decide, by decide⟩).length,
      y (Fin.castLE (by rw [length_algCrossRatios, length_algCrossRatios]; decide) p) = y₀ p) :
    polygonalFunction D t_6_135 a y =
      polygonalFunction D (⟨0, 2, 4, by decide, by decide⟩ : OrderedTriple 5)
        (fun l ↦ a l.castSucc) y₀ :=
  reduction_hex D _ _ castSucc_hex_135 ha y y₀ hy
theorem polygonalFunctionEval_hex_135_reduction (D : ℕ) {a : Fin 6 → ℝ} (ha : a 5 = 0)
    (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    polygonalFunctionEval D t_6_135 a x =
      polygonalFunctionEval D (⟨0, 2, 4, by decide, by decide⟩ : OrderedTriple 5)
        (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) :=
  reductionEval_hex D _ _ castSucc_hex_135 ha x

end Master135

end Papers.arxiv_2507_01904
