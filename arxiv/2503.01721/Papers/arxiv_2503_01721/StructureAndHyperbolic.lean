module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Lorenz, Marc Christian Zimmermann,
   "Diameter and Girth of Representation Graphs of Quadratic Forms", arXiv:2503.01721v1,
   https://arxiv.org/abs/2503.01721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01721.ValueSetCounts
public import Mathlib.FieldTheory.Finite.GaloisField

import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.LinearAlgebra.QuadraticForm.Basis

/-!
# First Examples, Structural Diameter Bounds, `a = 0`, and Hyperbolic Planes

This module formalizes Sections 3.1, 3.3, 3.4, and 3.5 of Nico Lorenz and Marc Christian
Zimmermann, *Diameter and Girth of Representation Graphs of Quadratic Forms*
(`arXiv:2503.01721v1`):

- **Section 3.1 (`sec:first:examples`)**:
  - `1`-dimensional forms `⟨b⟩` over arbitrary and finite fields (`G_{⟨b⟩, a}` isolated when
    `a * b ∉ (Fˣ)²`, `p^(m - 1)` components of length `p` over `𝔽_{p^m}` when `a * b ∈ 𝔽_pˣ²`).
  - Hyperbolic planes `ℍ = [0, 0]` over `𝔽_2`, `𝔽_3`, `𝔽_4`, and `𝔽_5`, including the connected
    component of `(0, 0)` in `G_{ℍ, 1}` over `𝔽_2` (`2` vertices, Figure 1(a)) and `𝔽_4` (`K_4`,
    Figure 1(b)).
  - The `2`-dimensional anisotropic form `[1, 1]` over `𝔽_2` (`G_{[1, 1], 0} = ⊥`,
    `G_{[1, 1], 1} = K_4`).
- **Section 3.3 (`lem:symmetryreduction`, `lem:VectorsInHyperbolicSpaces`,
  `cor:BoundIsotropicDiameter`, `lem:universal:extension`)**:
  - Lemma 3.4: `iso(q)` preserves walk lengths, `edist(v₁, w₁) = edist(v₂, w₂)` when
    `q(w₁ - v₁) = q(w₂ - v₂)` (`v₁ ≠ w₁, v₂ ≠ w₂`), and `ediam(G_{q, a})` is the supremum of
    `edist(0, v_b)` over `b ∈ D̃(q)`.
  - Lemma 3.5: every vector `v` in an isotropic polar-nondegenerate quadratic space lies in a
    `2`-dimensional subspace on which `q` is equivalent to `ℍ`.
  - Corollary 3.6: `ediam(G_{q, a}) ≤ ediam(G_{ℍ, a})` for every isotropic `q`.
  - Proposition 3.7: if `q'` is universal and `G_{q', a}` is connected, then `G_{q' ⊥ q'', a}` is
    connected.
- **Section 3.4 (`prop:isotropic:diameter`)**:
  - Proposition 3.8: `ediam(G_{q, 0}) = ⊤` for anisotropic `q` (`dim ≥ 1`), and
    `ediam(G_{q, 0}) = 2` (so `G_{q, 0}` is connected) for isotropic polar-nondegenerate `q`.
- **Section 3.5 (`lem:hyp:group:generators`, `prop:hyp:plane:connected`, `lem:Va+VaCapV0trivial`)**:
  - Lemma 3.9: `{(x, x⁻¹) | x ∈ Fˣ}` generates `F²` whenever `|F| ≥ 5` (finite or infinite).
  - Proposition 3.10: `G_{ℍ, a}` (`a ≠ 0`) is connected iff `|F| ≥ 5`; when `|F| ≥ 5`,
    `edist(0, v) ≤ 3` for all isotropic `v` and `ediam(G_{ℍ, a}) ≤ 4`.
  - Lemma 3.11: `(V_a + V_a) ∩ V_0 = {0}` in dimension `2` (`a ≠ 0`), whence `ediam(G_{ℍ, a}) ≥ 3`.
-/

public section

namespace Papers.arxiv_2503_01721

open QuadraticMap

section FirstExamples

/-- **Section 3.1 (`1`-dimensional forms, disconnected case)**: if `a * b` is not a square in `F`,
then `G_{⟨b⟩, a}` has no edges (`repGraph ... a = ⊥`). -/
theorem repGraph_weightedSumSquares_one_eq_bot_of_not_isSquare {F : Type*} [Field F]
    {b a : F} (hnsq : ¬ IsSquare (a * b)) :
    repGraph (QuadraticMap.weightedSumSquares F ![b]) a = ⊥ := by
  ext x y
  simp only [repGraph_adj, SimpleGraph.bot_adj, iff_false, not_and]
  intro _ hxy
  apply hnsq
  simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_one, Matrix.cons_val_zero,
    smul_eq_mul, Pi.sub_apply] at hxy
  refine ⟨(x 0 - y 0) * b, ?_⟩
  calc a * b = (b * ((x 0 - y 0) * (x 0 - y 0))) * b := by rw [hxy]
    _ = (x 0 - y 0) * b * ((x 0 - y 0) * b) := by ring

/-- **Section 3.1 (`1`-dimensional forms over `𝔽_{p^m}`)**: when `F` has `p ^ m` elements (`p`
odd prime, `m ≥ 1`), `b ≠ 0`, `a ≠ 0`, and `IsSquare (a * b)`, `G_{⟨b⟩, a}` has `p ^ (m - 1)`
connected components and is connected iff `m = 1`. -/
theorem natCard_connectedComponent_weightedSumSquares_one_of_finite {F : Type*} [Field F]
    [Finite F] {p m : ℕ} [Fact p.Prime] (hcard : Nat.card F = p ^ m)
    {b a : F} (hb : b ≠ 0) (ha : a ≠ 0) (hsq : IsSquare (a * b)) :
    Nat.card (repGraph (QuadraticMap.weightedSumSquares F ![b]) a).ConnectedComponent =
        p ^ (m - 1) ∧
      ((repGraph (QuadraticMap.weightedSumSquares F ![b]) a).Connected ↔ m = 1) := by
  cases nonempty_fintype F
  rcases hsq with ⟨c, hcsq⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp only [mul_zero] at hcsq
    exact mul_ne_zero ha hb hcsq
  have hm1 : 1 ≤ m := by
    by_contra! hm0
    interval_cases m
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    rw [← Nat.card_eq_fintype_card, hcard, pow_zero] at h1
    omega
  let r : F := c * b⁻¹
  have hr0 : r ≠ 0 := mul_ne_zero hc0 (inv_ne_zero hb)
  have hr_mem : (![r] : Fin 1 → F) ∈ valueSet (QuadraticMap.weightedSumSquares F ![b]) a := by
    simp only [mem_valueSet, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_one,
      Matrix.cons_val_zero, smul_eq_mul, r]
    calc b * (c * b⁻¹ * (c * b⁻¹)) = (b * b⁻¹) * (c * c) * b⁻¹ := by ring
      _ = (a * b) * b⁻¹ := by rw [mul_inv_cancel₀ hb, one_mul, ← hcsq]
      _ = a := mul_inv_cancel_right₀ hb a
  have hval_eq : valueSet (QuadraticMap.weightedSumSquares F ![b]) a =
      {![r], ![-r]} := by
    ext x
    simp only [mem_valueSet, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_one,
      Matrix.cons_val_zero, smul_eq_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hsq' : (x 0) ^ 2 = r ^ 2 := by
        calc (x 0) ^ 2 = (b * (x 0 * x 0)) * b⁻¹ := by
              rw [mul_comm b, mul_assoc, mul_inv_cancel₀ hb, mul_one, _root_.sq]
          _ = a * b⁻¹ := by rw [hx]
          _ = (a * b) * (b⁻¹) ^ 2 := by
              rw [mul_assoc, _root_.sq, ← mul_assoc b, mul_inv_cancel₀ hb, one_mul]
          _ = r ^ 2 := by rw [hcsq]; simp [r]; ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hpos | hneg
      · left; ext i; fin_cases i; exact hpos
      · right; ext i; fin_cases i; exact hneg
    · rintro (rfl | rfl)
      · simpa [mem_valueSet, QuadraticMap.weightedSumSquares_apply] using hr_mem
      · simpa [mem_valueSet, QuadraticMap.weightedSumSquares_apply] using neg_mem_valueSet hr_mem
  have hchar : CharP F p := by
    obtain ⟨q, hcharq, n, hq_prime, hcardq⟩ := FiniteField.card' F
    have hpow_eq : q ^ (n : ℕ) = p ^ m := by
      rw [← hcardq, ← Nat.card_eq_fintype_card, hcard]
    have hdvd : q ∣ p ^ m := by
      rw [← hpow_eq]
      exact dvd_pow_self q n.ne_zero
    have hqp : q = p := ((Nat.prime_dvd_prime_iff_eq hq_prime Fact.out).mp
      (hq_prime.dvd_of_dvd_pow hdvd))
    rwa [← hqp]
  let φ : ZMod p →+ (Fin 1 → F) :=
    { toFun := fun k ↦ ![ZMod.castHom dvd_rfl F k * r]
      map_zero' := by ext i; fin_cases i; simp
      map_add' := fun k₁ k₂ ↦ by ext i; fin_cases i; simp [add_mul] }
  have hφ_inj : Function.Injective φ := by
    intro k₁ k₂ h
    have h0 : ZMod.castHom dvd_rfl F k₁ * r = ZMod.castHom dvd_rfl F k₂ * r := congrFun h 0
    exact (ZMod.castHom_injective (R := F)) (mul_right_cancel₀ hr0 h0)
  have hclosure : AddSubgroup.closure (valueSet (QuadraticMap.weightedSumSquares F ![b]) a) =
      φ.range := by
    rw [hval_eq]
    refine le_antisymm ?_ ?_
    · rw [AddSubgroup.closure_le]
      rintro x (rfl | rfl)
      · exact ⟨1, by ext i; fin_cases i; simp [φ]⟩
      · exact ⟨-1, by ext i; fin_cases i; simp [φ]⟩
    · rintro _ ⟨k, rfl⟩
      have h1 : (![r] : Fin 1 → F) ∈ AddSubgroup.closure ({![r], ![-r]} : Set (Fin 1 → F)) :=
        AddSubgroup.subset_closure (by simp)
      have hsmul : k.val • (![r] : Fin 1 → F) ∈
          AddSubgroup.closure ({![r], ![-r]} : Set (Fin 1 → F)) :=
        nsmul_mem h1 k.val
      convert hsmul using 1
      ext i; fin_cases i
      change (ZMod.castHom dvd_rfl F k) * r = (k.val • (![r] : Fin 1 → F)) 0
      simp only [Pi.smul_apply, Matrix.cons_val_zero, nsmul_eq_mul]
      congr 1
      rw [← ZMod.natCast_zmod_val k, map_natCast, ZMod.natCast_zmod_val]
  have hrange_card : Nat.card φ.range = p := by
    change Nat.card (Set.range φ) = p
    rw [Nat.card_congr (Equiv.ofInjective φ hφ_inj).symm, Nat.card_zmod]
  have hidx := AddSubgroup.index_mul_card (AddSubgroup.closure
    (valueSet (QuadraticMap.weightedSumSquares F ![b]) a))
  rw [hclosure, hrange_card, Nat.card_fun, Nat.card_fin, pow_one, hcard] at hidx
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hpow : p ^ (m - 1) * p = p ^ m := by
    conv_rhs => rw [← Nat.sub_add_cancel hm1, pow_succ]
  have hcomp : Nat.card (repGraph (QuadraticMap.weightedSumSquares F ![b]) a).ConnectedComponent =
      p ^ (m - 1) := by
    rw [natCard_connectedComponent_repGraph, hclosure]
    exact Nat.eq_of_mul_eq_mul_right hp_pos (hidx.trans hpow.symm)
  refine ⟨hcomp, ?_⟩
  rw [connected_repGraph_iff_closure_eq_top, ← AddSubgroup.index_eq_one,
    ← natCard_connectedComponent_repGraph, hcomp]
  constructor
  · intro h
    by_contra hm_ne
    have hgt : 1 < p ^ (m - 1) := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
    omega
  · rintro rfl
    simp

/-- **Section 3.1 & Table 2 (`1`-dimensional forms over prime fields `𝔽_p`)**: when `|F| = p` is
an odd prime, `b ≠ 0`, `a ≠ 0`, and `IsSquare (a * b)`, `G_{⟨b⟩, a}` is a `p`-cycle and has
diameter `(p - 1) / 2`. -/
theorem ediam_repGraph_weightedSumSquares_one_prime {F : Type*} [Field F] [Finite F]
    [Invertible (2 : F)] {p : ℕ} [Fact p.Prime] (hcard : Nat.card F = p)
    {b a : F} (hb : b ≠ 0) (ha : a ≠ 0) (hsq : IsSquare (a * b)) :
    (repGraph (QuadraticMap.weightedSumSquares F ![b]) a).ediam = ((p - 1) / 2 : ℕ) := by
  cases nonempty_fintype F
  rcases hsq with ⟨c, hcsq⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp only [mul_zero] at hcsq
    exact mul_ne_zero ha hb hcsq
  have hp_prime : p.Prime := Fact.out
  have hchar : CharP F p := by
    obtain ⟨q, hcharq, n, hq_prime, hcardq⟩ := FiniteField.card' F
    have hpow_eq : q ^ (n : ℕ) = p := by
      rw [← hcardq, ← Nat.card_eq_fintype_card, hcard]
    have hdvd : q ∣ p := by
      rw [← hpow_eq]
      exact dvd_pow_self q n.ne_zero
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp hdvd
    rwa [← hqp]
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    have h20 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    exact Invertible.ne_zero (2 : F) h20
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp_ne2
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  let r : F := c * b⁻¹
  have hr0 : r ≠ 0 := mul_ne_zero hc0 (inv_ne_zero hb)
  have hval_eq : valueSet (QuadraticMap.weightedSumSquares F ![b]) a = {![r], ![-r]} := by
    ext x
    simp only [mem_valueSet, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_one,
      Matrix.cons_val_zero, smul_eq_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hsq' : (x 0) ^ 2 = r ^ 2 := by
        calc (x 0) ^ 2 = (b * (x 0 * x 0)) * b⁻¹ := by
              rw [mul_comm b, mul_assoc, mul_inv_cancel₀ hb, mul_one, _root_.sq]
          _ = a * b⁻¹ := by rw [hx]
          _ = (a * b) * (b⁻¹) ^ 2 := by
              rw [mul_assoc, _root_.sq, ← mul_assoc b, mul_inv_cancel₀ hb, one_mul]
          _ = r ^ 2 := by rw [hcsq]; simp [r]; ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hpos | hneg
      · left; ext i; fin_cases i; exact hpos
      · right; ext i; fin_cases i; exact hneg
    · rintro (rfl | rfl)
      · simp only [Matrix.cons_val_zero, r]
        calc b * (c * b⁻¹ * (c * b⁻¹)) = (b * b⁻¹) * (c * c) * b⁻¹ := by ring
          _ = (a * b) * b⁻¹ := by rw [mul_inv_cancel₀ hb, one_mul, ← hcsq]
          _ = a := mul_inv_cancel_right₀ hb a
      · simp only [Matrix.cons_val_zero, r]
        calc b * (-(c * b⁻¹) * -(c * b⁻¹)) = (b * b⁻¹) * (c * c) * b⁻¹ := by ring
          _ = (a * b) * b⁻¹ := by rw [mul_inv_cancel₀ hb, one_mul, ← hcsq]
          _ = a := mul_inv_cancel_right₀ hb a
  let φ : ZMod p →+ (Fin 1 → F) :=
    { toFun := fun k ↦ ![ZMod.castHom dvd_rfl F k * r]
      map_zero' := by ext i; fin_cases i; simp
      map_add' := fun k₁ k₂ ↦ by ext i; fin_cases i; simp [add_mul] }
  have hφ_inj : Function.Injective φ := by
    intro k₁ k₂ h
    have h0 : ZMod.castHom dvd_rfl F k₁ * r = ZMod.castHom dvd_rfl F k₂ * r := congrFun h 0
    exact (ZMod.castHom_injective (R := F)) (mul_right_cancel₀ hr0 h0)
  have hφ_bij : Function.Bijective φ := by
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, ?_⟩
    rw [ZMod.card, Fintype.card_fun, Fintype.card_fin, pow_one, ← Nat.card_eq_fintype_card, hcard]
  let eAdd : ZMod p ≃+ (Fin 1 → F) := AddEquiv.ofBijective φ hφ_bij
  have himg : eAdd '' ({(1 : ZMod p), -1} : Set (ZMod p)) =
      valueSet (QuadraticMap.weightedSumSquares F ![b]) a := by
    rw [hval_eq]
    ext y
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl | rfl, rfl⟩
      · left; ext i; fin_cases i; simp [eAdd, φ]
      · right; ext i; fin_cases i; simp [eAdd, φ]
    · rintro (rfl | rfl)
      · exact ⟨1, Or.inl rfl, by ext i; fin_cases i; simp [eAdd, φ]⟩
      · exact ⟨-1, Or.inr rfl, by ext i; fin_cases i; simp [eAdd, φ]⟩
  let iso : SimpleGraph.addCayley ({(1 : ZMod p), -1} : Set (ZMod p)) ≃g
      repGraph (QuadraticMap.weightedSumSquares F ![b]) a :=
    SimpleGraph.addCayleyIsoOfImageEq eAdd himg
  rw [SimpleGraph.Iso.ediam_eq iso, SimpleGraph.ediam_addCayley_eq_iSup_edist_zero]
  set G := SimpleGraph.addCayley ({(1 : ZMod p), -1} : Set (ZMod p))
  have hadj_step : ∀ x : ZMod p, G.Adj x (x + 1) := fun x ↦ by
    rw [SimpleGraph.addCayley_adj]
    refine ⟨fun h ↦ one_ne_zero (add_left_cancel (h.symm.trans (add_zero x).symm)), ?_⟩
    left
    have : -x + (x + 1) = 1 := by abel
    simp [this]
  have hadj_step_neg : ∀ x : ZMod p, G.Adj x (x - 1) := fun x ↦ by
    rw [SimpleGraph.addCayley_adj]
    refine ⟨fun h ↦ one_ne_zero (sub_eq_self.mp h.symm), ?_⟩
    left
    have : -x + (x - 1) = -1 := by abel
    simp [this]
  have hwalk_nat : ∀ n : ℕ, G.edist 0 (n : ZMod p) ≤ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      calc G.edist 0 ((k + 1 : ℕ) : ZMod p)
          ≤ G.edist 0 (k : ZMod p) + G.edist (k : ZMod p) ((k : ZMod p) + 1) := by
            simpa [Nat.cast_add, Nat.cast_one] using SimpleGraph.edist_triangle
        _ ≤ (k : ℕ∞) + 1 := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr (hadj_step (k : ZMod p))]
            gcongr
        _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  have hwalk_neg : ∀ n : ℕ, G.edist 0 (-(n : ZMod p)) ≤ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      have hcast : -((k + 1 : ℕ) : ZMod p) = -(k : ZMod p) - 1 := by push_cast; ring
      rw [hcast]
      calc G.edist 0 (-(k : ZMod p) - 1)
          ≤ G.edist 0 (-(k : ZMod p)) + G.edist (-(k : ZMod p)) (-(k : ZMod p) - 1) :=
            SimpleGraph.edist_triangle
        _ ≤ (k : ℕ∞) + 1 := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr (hadj_step_neg (-(k : ZMod p)))]
            gcongr
        _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  have hle : (⨆ v : ZMod p, G.edist 0 v) ≤ ((p - 1) / 2 : ℕ) := by
    refine iSup_le fun v ↦ ?_
    have hv_lt : v.val < p := ZMod.val_lt v
    by_cases hhalf : v.val ≤ (p - 1) / 2
    · calc G.edist 0 v = G.edist 0 (v.val : ZMod p) := by rw [ZMod.natCast_zmod_val]
        _ ≤ (v.val : ℕ∞) := hwalk_nat v.val
        _ ≤ ((p - 1) / 2 : ℕ) := Nat.cast_le.mpr hhalf
    · obtain ⟨t, ht⟩ := hp_odd
      have hcomp : p - v.val ≤ (p - 1) / 2 := by omega
      have hneg_eq : -((p - v.val : ℕ) : ZMod p) = v := by
        rw [Nat.cast_sub (le_of_lt hv_lt), ZMod.natCast_self, zero_sub, neg_neg,
          ZMod.natCast_zmod_val]
      calc G.edist 0 v = G.edist 0 (-((p - v.val : ℕ) : ZMod p)) := by rw [hneg_eq]
        _ ≤ ((p - v.val : ℕ) : ℕ∞) := hwalk_neg (p - v.val)
        _ ≤ ((p - 1) / 2 : ℕ) := Nat.cast_le.mpr hcomp
  have hge : (((p - 1) / 2 : ℕ) : ℕ∞) ≤ ⨆ v : ZMod p, G.edist 0 v := by
    set m := (p - 1) / 2
    refine le_trans ?_ (le_iSup (fun v : ZMod p ↦ G.edist 0 v) (m : ZMod p))
    have hwalk_bound : ∀ {u w : ZMod p} (P : G.Walk u w),
        ∃ z : ℤ, w - u = (z : ZMod p) ∧ z.natAbs ≤ P.length := by
      intro u w P
      induction P with
      | nil => exact ⟨0, by simp, by simp⟩
      | @cons a b c hab P ih =>
        obtain ⟨z, hz, hlen⟩ := ih
        rw [SimpleGraph.addCayley_adj] at hab
        have hba : b - a = 1 ∨ b - a = -1 := by
          rcases hab.2 with h1 | h2
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, neg_add_eq_sub] at h1
            exact h1
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, neg_add_eq_sub] at h2
            rcases h2 with h2 | h2
            · right; linear_combination -h2
            · left; linear_combination -h2
        rcases hba with h1 | h1
        · refine ⟨z + 1, ?_, ?_⟩
          · push_cast; linear_combination hz + h1
          · simp only [SimpleGraph.Walk.length_cons]
            omega
        · refine ⟨z - 1, ?_, ?_⟩
          · push_cast; linear_combination hz + h1
          · simp only [SimpleGraph.Walk.length_cons]
            omega
    have hnot_lt : ¬ G.edist 0 (m : ZMod p) < (m : ℕ∞) := by
      intro hlt
      have hreach : G.Reachable 0 (m : ZMod p) := by
        rw [← SimpleGraph.edist_ne_top_iff_reachable]
        exact (hlt.trans_le le_top).ne
      obtain ⟨P, hP⟩ := hreach.exists_walk_length_eq_edist
      obtain ⟨z, hz, habs⟩ := hwalk_bound P
      have hPlen : P.length < m := by
        rw [← hP] at hlt
        exact Nat.cast_lt.mp hlt
      have habs_lt : z.natAbs < m := lt_of_le_of_lt habs hPlen
      rw [sub_zero] at hz
      have hdvd : (p : ℤ) ∣ (m : ℤ) - z := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact sub_eq_zero.mpr hz
      have hpos : 0 < (m : ℤ) - z := by omega
      have hlt_p : (m : ℤ) - z < p := by omega
      have hle_div := Int.le_of_dvd hpos hdvd
      omega
    exact not_lt.mp hnot_lt
  exact le_antisymm hle hge

/-- **Section 3.1 (Figure 1(a), `𝔽_2` hyperbolic plane)**: over `ZMod 2`, `G_{ℍ, 1}` has `2`
connected components, and `(0, 0)` is adjacent only to `(1, 1)`. -/
theorem hyperbolicPlane₂_zmod_two_components :
    valueSet (hyperbolicPlane₂ (ZMod 2)) 1 = {![1, 1]} ∧
      Nat.card (repGraph (hyperbolicPlane₂ (ZMod 2)) 1).ConnectedComponent = 2 := by
  have hval : valueSet (hyperbolicPlane₂ (ZMod 2)) 1 = {![1, 1]} := by
    have hdec : ∀ x : Fin 2 → ZMod 2, x 0 * x 1 = 1 ↔ x = ![1, 1] := by decide
    ext x
    simpa [mem_valueSet, hyperbolicPlane₂_apply] using hdec x
  refine ⟨hval, ?_⟩
  rw [natCard_connectedComponent_repGraph, hval, ← AddSubgroup.zmultiples_eq_closure]
  have hidx := AddSubgroup.index_mul_card (AddSubgroup.zmultiples (![1, 1] : Fin 2 → ZMod 2))
  have hcard_z : Nat.card (AddSubgroup.zmultiples (![1, 1] : Fin 2 → ZMod 2)) = 2 := by
    rw [Nat.card_zmultiples]
    exact (addOrderOf_eq_iff (by norm_num)).mpr
      ⟨by decide, fun m hm hpos ↦ by interval_cases m; decide⟩
  rw [hcard_z] at hidx
  have htot : Nat.card (Fin 2 → ZMod 2) = 4 := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    norm_num
  rw [htot] at hidx
  omega

/-- **Section 3.1 (`𝔽_3` hyperbolic plane)**: over `ZMod 3`, `G_{ℍ, 1}` has `3` connected
components (`V_1 = {(1, 1), (2, 2)}`). -/
theorem hyperbolicPlane₂_zmod_three_components :
    valueSet (hyperbolicPlane₂ (ZMod 3)) 1 = {![1, 1], ![2, 2]} ∧
      Nat.card (repGraph (hyperbolicPlane₂ (ZMod 3)) 1).ConnectedComponent = 3 := by
  have hval : valueSet (hyperbolicPlane₂ (ZMod 3)) 1 = {![1, 1], ![2, 2]} := by
    have hdec : ∀ x : Fin 2 → ZMod 3, x 0 * x 1 = 1 ↔ x = ![1, 1] ∨ x = ![2, 2] := by decide
    ext x
    simpa [mem_valueSet, hyperbolicPlane₂_apply] using hdec x
  refine ⟨hval, ?_⟩
  rw [natCard_connectedComponent_repGraph, hval]
  have hcl : AddSubgroup.closure ({![1, 1], ![2, 2]} : Set (Fin 2 → ZMod 3)) =
      AddSubgroup.zmultiples (![1, 1] : Fin 2 → ZMod 3) := by
    refine le_antisymm ?_ ?_
    · rw [AddSubgroup.closure_le]
      rintro x (rfl | rfl)
      · exact AddSubgroup.mem_zmultiples _
      · exact ⟨2, by decide⟩
    · rw [AddSubgroup.zmultiples_le]
      exact AddSubgroup.subset_closure (by simp)
  rw [hcl]
  have hidx := AddSubgroup.index_mul_card (AddSubgroup.zmultiples (![1, 1] : Fin 2 → ZMod 3))
  have hcard_z : Nat.card (AddSubgroup.zmultiples (![1, 1] : Fin 2 → ZMod 3)) = 3 := by
    rw [Nat.card_zmultiples]
    exact (addOrderOf_eq_iff (by norm_num)).mpr
      ⟨by decide, fun m hm hpos ↦ by interval_cases m <;> decide⟩
  rw [hcard_z] at hidx
  have htot : Nat.card (Fin 2 → ZMod 3) = 9 := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    norm_num
  rw [htot] at hidx
  omega

local instance instFactPrimeFive_StructureAndHyperbolic : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Section 3.1 (`𝔽_5` hyperbolic plane)**: over `ZMod 5`, `G_{ℍ, 1}` is connected (`V_1`
generates `(ZMod 5)²`). -/
theorem hyperbolicPlane₂_zmod_five_connected :
    valueSet (hyperbolicPlane₂ (ZMod 5)) 1 = {![1, 1], ![4, 4], ![2, 3], ![3, 2]} ∧
      (repGraph (hyperbolicPlane₂ (ZMod 5)) 1).Connected := by
  have hval : valueSet (hyperbolicPlane₂ (ZMod 5)) 1 = {![1, 1], ![4, 4], ![2, 3], ![3, 2]} := by
    have hdec : ∀ x : Fin 2 → ZMod 5,
        x 0 * x 1 = 1 ↔ x = ![1, 1] ∨ x = ![4, 4] ∨ x = ![2, 3] ∨ x = ![3, 2] := by decide
    ext x
    simpa [mem_valueSet, hyperbolicPlane₂_apply] using hdec x
  refine ⟨hval, ?_⟩
  rw [connected_repGraph_iff_closure_eq_top, hval, AddSubgroup.eq_top_iff']
  intro x
  have h11 : (![1, 1] : Fin 2 → ZMod 5) ∈
      AddSubgroup.closure ({![1, 1], ![4, 4], ![2, 3], ![3, 2]} : Set (Fin 2 → ZMod 5)) :=
    AddSubgroup.subset_closure (by simp)
  have h23 : (![2, 3] : Fin 2 → ZMod 5) ∈
      AddSubgroup.closure ({![1, 1], ![4, 4], ![2, 3], ![3, 2]} : Set (Fin 2 → ZMod 5)) :=
    AddSubgroup.subset_closure (by simp)
  have he1 : (![1, 0] : Fin 2 → ZMod 5) = 3 • (![1, 1] : Fin 2 → ZMod 5) +
      4 • (![2, 3] : Fin 2 → ZMod 5) := by decide
  have he2 : (![0, 1] : Fin 2 → ZMod 5) = 3 • (![1, 1] : Fin 2 → ZMod 5) +
      1 • (![2, 3] : Fin 2 → ZMod 5) := by decide
  have hme1 : (![1, 0] : Fin 2 → ZMod 5) ∈
      AddSubgroup.closure ({![1, 1], ![4, 4], ![2, 3], ![3, 2]} : Set (Fin 2 → ZMod 5)) := by
    rw [he1]; exact add_mem (nsmul_mem h11 3) (nsmul_mem h23 4)
  have hme2 : (![0, 1] : Fin 2 → ZMod 5) ∈
      AddSubgroup.closure ({![1, 1], ![4, 4], ![2, 3], ![3, 2]} : Set (Fin 2 → ZMod 5)) := by
    rw [he2]; exact add_mem (nsmul_mem h11 3) (nsmul_mem h23 1)
  have hx_eq : x = (x 0).val • (![1, 0] : Fin 2 → ZMod 5) +
      (x 1).val • (![0, 1] : Fin 2 → ZMod 5) := by
    ext i; fin_cases i <;> simp [nsmul_eq_mul]
  rw [hx_eq]
  exact add_mem (nsmul_mem hme1 _) (nsmul_mem hme2 _)

/-- **Section 3.1 (Figure 1(b), `𝔽_4` hyperbolic plane)**: over `GaloisField 2 2` (`𝔽_4`),
`V_1 ∪ {0}` is a `4`-element subgroup of `𝔽_4²`, so `G_{ℍ, 1}` has `4` connected components and
the component of `(0, 0)` is a `K_4`. -/
theorem hyperbolicPlane₂_gf4_components :
    Nat.card (valueSet (hyperbolicPlane₂ (GaloisField 2 2)) 1) = 3 ∧
      Nat.card (repGraph (hyperbolicPlane₂ (GaloisField 2 2)) 1).ConnectedComponent = 4 ∧
      ∀ x ∈ insert (0 : Fin 2 → GaloisField 2 2) (valueSet (hyperbolicPlane₂ (GaloisField 2 2)) 1),
        ∀ y ∈ insert (0 : Fin 2 → GaloisField 2 2)
            (valueSet (hyperbolicPlane₂ (GaloisField 2 2)) 1),
          x ≠ y → (repGraph (hyperbolicPlane₂ (GaloisField 2 2)) 1).Adj x y := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hnat4 : Nat.card (GaloisField 2 2) = 4 := by
    simpa using GaloisField.card 2 2 (by decide)
  have hcard4 : Fintype.card (GaloisField 2 2) = 4 := Nat.card_eq_fintype_card.symm.trans hnat4
  have hv1 : Nat.card (valueSet (hyperbolicPlane₂ (GaloisField 2 2)) 1) = 3 := by
    rw [(natCard_valueSet_hyperbolicPlane₂ (GaloisField 2 2)).2 1 one_ne_zero, hnat4]
  refine ⟨hv1, ?_⟩
  let H : AddSubgroup (Fin 2 → GaloisField 2 2) :=
    { carrier := insert 0 (valueSet (hyperbolicPlane₂ (GaloisField 2 2)) 1)
      zero_mem' := Set.mem_insert 0 _
      add_mem' := by
        intro u v hu hv
        have hchar2 : ∀ a : GaloisField 2 2, a + a = 0 := CharTwo.add_self_eq_zero
        have hcube : ∀ a : GaloisField 2 2, a ≠ 0 → a ^ 3 = 1 := by
          intro a ha
          have hu' : (Units.mk0 a ha) ^ 3 = 1 := by
            have := pow_card_eq_one (x := Units.mk0 a ha)
            rw [Fintype.card_units, hcard4] at this
            exact this
          exact congrArg Units.val hu'
        rcases Set.mem_insert_iff.mp hu with rfl | hu1
        · simpa using hv
        · rcases Set.mem_insert_iff.mp hv with rfl | hv1'
          · simpa using hu
          · by_cases huv : u = v
            · subst huv
              left
              ext i; fin_cases i <;> simp [hchar2]
            · right
              simp only [mem_valueSet, hyperbolicPlane₂_apply] at hu1 hv1' ⊢
              have hu0 : u 0 ≠ 0 := fun h0 ↦ by simp [h0] at hu1
              have hv0 : v 0 ≠ 0 := fun h0 ↦ by simp [h0] at hv1'
              have hu_inv : u 1 = (u 0)⁻¹ := by
                calc u 1 = (u 0)⁻¹ * (u 0 * u 1) := by
                      rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
                  _ = (u 0)⁻¹ := by rw [hu1, mul_one]
              have hv_inv : v 1 = (v 0)⁻¹ := by
                calc v 1 = (v 0)⁻¹ * (v 0 * v 1) := by
                      rw [← mul_assoc, inv_mul_cancel₀ hv0, one_mul]
                  _ = (v 0)⁻¹ := by rw [hv1', mul_one]
              have hne0 : u 0 ≠ v 0 := fun h0 ↦ huv (by
                ext i; fin_cases i
                · exact h0
                · change u 1 = v 1; rw [hu_inv, hv_inv, h0])
              have hratio0 : u 0 * (v 0)⁻¹ ≠ 0 := mul_ne_zero hu0 (inv_ne_zero hv0)
              have hratio1 : u 0 * (v 0)⁻¹ ≠ 1 := fun h1 ↦ hne0 <| by
                calc u 0 = (u 0 * (v 0)⁻¹) * v 0 := by
                      rw [mul_assoc, inv_mul_cancel₀ hv0, mul_one]
                  _ = v 0 := by rw [h1, one_mul]
              have hq3 : (u 0 * (v 0)⁻¹) ^ 3 - 1 = 0 := sub_eq_zero.mpr (hcube _ hratio0)
              have hfac : (u 0 * (v 0)⁻¹ - 1) *
                  ((u 0 * (v 0)⁻¹) ^ 2 + u 0 * (v 0)⁻¹ + 1) = 0 := by
                linear_combination hq3
              have hquad : (u 0 * (v 0)⁻¹) ^ 2 + u 0 * (v 0)⁻¹ + 1 = 0 :=
                (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hratio1)
              have hsq_eq : (u 0 * (v 0)⁻¹) ^ 2 = v 0 * (u 0)⁻¹ := by
                have h3 := hcube (u 0 * (v 0)⁻¹) hratio0
                calc (u 0 * (v 0)⁻¹) ^ 2 =
                      (u 0 * (v 0)⁻¹) ^ 3 * (u 0 * (v 0)⁻¹)⁻¹ := by
                        conv_rhs => rw [pow_succ]
                        rw [mul_assoc, mul_inv_cancel₀ hratio0, mul_one]
                  _ = 1 * (u 0 * (v 0)⁻¹)⁻¹ := by rw [h3]
                  _ = v 0 * (u 0)⁻¹ := by rw [one_mul, mul_inv, inv_inv, mul_comm]
              rw [Pi.add_apply, Pi.add_apply, hu_inv, hv_inv]
              have h1 : u 0 * (u 0)⁻¹ = 1 := mul_inv_cancel₀ hu0
              have h2 : v 0 * (v 0)⁻¹ = 1 := mul_inv_cancel₀ hv0
              calc (u 0 + v 0) * ((u 0)⁻¹ + (v 0)⁻¹)
                  = u 0 * (u 0)⁻¹ + u 0 * (v 0)⁻¹ + v 0 * (u 0)⁻¹ + v 0 * (v 0)⁻¹ := by ring
                _ = 1 + (u 0 * (v 0)⁻¹ + (u 0 * (v 0)⁻¹) ^ 2) + 1 := by
                      rw [h1, h2, hsq_eq]; ring
                _ = 1 := by linear_combination hquad
      neg_mem' := fun {u} hu ↦ by
        have hchar2 : ∀ a : GaloisField 2 2, a + a = 0 := CharTwo.add_self_eq_zero
        have hneg : -u = u := neg_eq_iff_add_eq_zero.mpr (by ext i; fin_cases i <;> simp [hchar2])
        rwa [hneg] }
  have hcl : AddSubgroup.closure (valueSet (hyperbolicPlane₂ (GaloisField 2 2)) 1) = H := by
    refine le_antisymm ?_ ?_
    · rw [AddSubgroup.closure_le]
      exact fun x hx ↦ Set.mem_insert_of_mem 0 hx
    · rintro x (rfl | hx)
      · exact zero_mem _
      · exact AddSubgroup.subset_closure hx
  have hH_card : Nat.card H = 4 := by
    have h0_not :
        (0 : Fin 2 → GaloisField 2 2) ∉ valueSet (hyperbolicPlane₂ (GaloisField 2 2)) 1 := by
      simp
    have hset :
        Nat.card ((insert (0 : Fin 2 → GaloisField 2 2)
          (valueSet (hyperbolicPlane₂ (GaloisField 2 2)) 1) :
            Set (Fin 2 → GaloisField 2 2))) = 4 := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, Set.toFinset_insert,
        Finset.card_insert_of_notMem (by simp [h0_not]), Set.toFinset_card,
        ← Nat.card_eq_fintype_card, hv1]
    exact hset
  have hK4 : ∀ x ∈ (H : Set (Fin 2 → GaloisField 2 2)),
      ∀ y ∈ (H : Set (Fin 2 → GaloisField 2 2)),
      x ≠ y → (repGraph (hyperbolicPlane₂ (GaloisField 2 2)) 1).Adj x y := by
    intro x hx y hy hxy
    rw [repGraph_adj]
    refine ⟨hxy, ?_⟩
    have hmem : x - y ∈ H := sub_mem hx hy
    rcases Set.mem_insert_iff.mp hmem with h0 | hv
    · exact absurd (sub_eq_zero.mp h0) hxy
    · exact hv
  refine ⟨?_, hK4⟩
  rw [natCard_connectedComponent_repGraph, hcl]
  have hidx := AddSubgroup.index_mul_card H
  rw [hH_card, Nat.card_fun, hnat4, Nat.card_fin] at hidx
  omega

/-- **Section 3.1 (anisotropic form `[1, 1]` over `𝔽_2`)**: over `ZMod 2`, `G_{[1, 1], 0} = ⊥`
and `G_{[1, 1], 1} = ⊤` (`K_4`). -/
theorem binaryQuadForm_one_one_zmod_two :
    repGraph (binaryQuadForm (1 : ZMod 2) 1) 0 = ⊥ ∧
      repGraph (binaryQuadForm (1 : ZMod 2) 1) 1 = ⊤ := by
  have h0 : ∀ x y : Fin 2 → ZMod 2,
      x ≠ y → (x 0 - y 0) ^ 2 + (x 0 - y 0) * (x 1 - y 1) + (x 1 - y 1) ^ 2 ≠ 0 := by decide
  have h1 : ∀ x y : Fin 2 → ZMod 2,
      x ≠ y → (x 0 - y 0) ^ 2 + (x 0 - y 0) * (x 1 - y 1) + (x 1 - y 1) ^ 2 = 1 := by decide
  constructor
  · ext x y
    simp only [repGraph_adj, SimpleGraph.bot_adj, iff_false, not_and, binaryQuadForm_apply,
      Pi.sub_apply, one_mul]
    exact h0 x y
  · ext x y
    simp only [repGraph_adj, SimpleGraph.top_adj, and_iff_left_iff_imp, binaryQuadForm_apply,
      Pi.sub_apply, one_mul]
    exact h1 x y

end FirstExamples

section StructuralDiameterAndZero

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- **Lemma 3.4(1) (`lem:symmetryreduction:1`)**: every affine isometry
`φ = affineIsoRepGraph q a v σ` acts on walks and paths in `G_{q, a}` preserving their lengths and
path property. -/
theorem affineIsoRepGraph_walk_length_and_isPath (q : QuadraticForm F V) (a : F) (v : V)
    (σ : TauCeti.QuadraticMap.orthogonalGroup q) {u w : V} (p : (repGraph q a).Walk u w) :
    (p.map (affineIsoRepGraph q a v σ).toHom).length = p.length ∧
      (p.IsPath → (p.map (affineIsoRepGraph q a v σ).toHom).IsPath) :=
  ⟨p.length_map _, fun hp ↦ hp.map (affineIsoRepGraph q a v σ).injective⟩

/-- **Lemma 3.4(2) (`lem:symmetryreduction:2`)**: if `w₁ - v₁ ≠ 0`, `w₂ - v₂ ≠ 0`, and
`q (w₁ - v₁) = q (w₂ - v₂)`, then `edist v₁ w₁ = edist v₂ w₂` in `G_{q, a}`. -/
theorem edist_repGraph_eq_of_map_sub_eq [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (a : F)
    {v₁ v₂ w₁ w₂ : V} (hne₁ : w₁ - v₁ ≠ 0) (hne₂ : w₂ - v₂ ≠ 0)
    (heq : q (w₁ - v₁) = q (w₂ - v₂)) :
    (repGraph q a).edist v₁ w₁ = (repGraph q a).edist v₂ w₂ := by
  obtain ⟨σ, hσ, hmap⟩ := exists_orthogonalGroup_apply_eq hq hne₁ hne₂ heq
  let φ : repGraph q a ≃g repGraph q a := affineIsoRepGraph q a v₂ ⟨σ, hσ⟩
  have hφ0 : φ 0 = v₂ := by simp [φ]
  have hφ1 : φ (w₁ - v₁) = w₂ := by
    simp only [φ, affineIsoRepGraph_apply]
    rw [hmap]
    abel
  rw [repGraph_def, SimpleGraph.edist_addCayley_eq_zero_sub (u := v₁), ← repGraph_def,
    ← φ.edist_eq, hφ0, hφ1]

/-- **Lemma 3.4(3) (`lem:symmetryreduction:3`, translation form)**: `ediam(G_{q, a})` equals the
supremum of `edist(0, v)` over all `v ∈ V`. -/
theorem ediam_repGraph_eq_iSup_nonzero (q : QuadraticForm F V) (a : F) :
    (repGraph q a).ediam = ⨆ v : V, (repGraph q a).edist 0 v := by
  rw [repGraph_def, SimpleGraph.ediam_addCayley_eq_iSup_edist_zero]

/-- **Lemma 3.4(3) (`lem:symmetryreduction:3`, exact `D̃(q)` form)**: for polar-nondegenerate `q` on
finite-dimensional `V` and any choice of representatives `v_b ∈ V \ {0}` with `q (v_b) = b` for
each `b ∈ D̃(q)`, `ediam(G_{q, a}) = ⨆ b : D̃(q), edist(0, v_b)`. -/
theorem ediam_repGraph_eq_iSup_nonzeroRepSet [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (a : F)
    (v : nonzeroRepSet q → V) (hv : ∀ b : nonzeroRepSet q, v b ≠ 0 ∧ q (v b) = b.1) :
    (repGraph q a).ediam = ⨆ b : nonzeroRepSet q, (repGraph q a).edist 0 (v b) := by
  rw [ediam_repGraph_eq_iSup_nonzero]
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun b ↦ le_iSup (fun y : V ↦ _) (v b))
  by_cases hx0 : x = 0
  · subst hx0
    simp
  · let b : nonzeroRepSet q := ⟨q x, ⟨x, hx0, rfl⟩⟩
    have hdist : (repGraph q a).edist 0 x = (repGraph q a).edist 0 (v b) :=
      edist_repGraph_eq_of_map_sub_eq hq a (by simpa using hx0) (by simpa using (hv b).1)
        (by simpa [b] using (hv b).2.symm)
    rw [hdist]
    exact le_iSup (fun c : nonzeroRepSet q ↦ (repGraph q a).edist 0 (v c)) b

/-- **Lemma 3.5 (`lem:VectorsInHyperbolicSpaces`)**: if `q` is polar-nondegenerate and isotropic
(`¬ q.Anisotropic`) on finite-dimensional `V`, then every vector `v : V` belongs to a
`2`-dimensional subspace `W` such that `q.restrict W` is equivalent to `hyperbolicPlane₂ F`. -/
theorem exists_submodule_equivalent_hyperbolicPlane₂ [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (hiso : ¬ q.Anisotropic) (v : V) :
    ∃ W : Submodule F V, v ∈ W ∧ (q.restrict W).Equivalent (hyperbolicPlane₂ F) := by
  rw [QuadraticMap.not_anisotropic_iff_exists] at hiso
  obtain ⟨u, hu0, huq⟩ := hiso
  obtain ⟨w, hwq, huw⟩ := exists_hyperbolicPair hq hu0 huq
  let W' := Submodule.span F ({u, w} : Set V)
  let eH : (hyperbolicPlane₂ F).IsometryEquiv (q.restrict W') :=
    isometryEquivHyperbolicPlane₂OfPair huq hwq huw
  have heqW' : (q.restrict W').Equivalent (hyperbolicPlane₂ F) := ⟨eH.symm⟩
  by_cases hv0 : v = 0
  · subst hv0
    exact ⟨W', zero_mem W', heqW'⟩
  · let z : W' := eH ![q v, 1]
    have hqz : q z.1 = q v := by
      have hz := eH.map_app ![q v, 1]
      change q z.1 = hyperbolicPlane₂ F ![q v, 1] at hz
      simpa using hz
    have hz0 : z.1 ≠ 0 := by
      intro h0
      have h1 : (eH ![q v, 1] : W') = eH 0 := by
        rw [map_zero]
        exact Subtype.ext h0
      have hvec : (![q v, 1] : Fin 2 → F) = 0 := eH.injective h1
      exact one_ne_zero (congrFun hvec 1)
    obtain ⟨σ, hσ, hmap⟩ := exists_orthogonalGroup_apply_eq hq hz0 hv0 hqz
    let W := W'.map (σ : V →ₗ[F] V)
    refine ⟨W, ⟨z.1, z.2, hmap⟩, ?_⟩
    have hbij : (q.restrict W').IsometryEquiv (q.restrict W) :=
      { toLinearEquiv :=
          { toFun := fun x ↦ ⟨σ x.1, ⟨x.1, x.2, rfl⟩⟩
            invFun := fun y ↦ ⟨σ.symm y.1, by
              rcases y.2 with ⟨x, hx, hxy⟩
              rw [← hxy]
              simpa using hx⟩
            map_add' := fun _ _ ↦ Subtype.ext (map_add σ _ _)
            map_smul' := fun _ _ ↦ Subtype.ext (map_smul σ _ _)
            left_inv := fun _ ↦ Subtype.ext (σ.symm_apply_apply _)
            right_inv := fun _ ↦ Subtype.ext (σ.apply_symm_apply _) }
        map_app' := fun x ↦ TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup hσ x.1 }
    exact ⟨hbij.symm.trans eH.symm⟩

/-- **Corollary 3.6 (`cor:BoundIsotropicDiameter`)**: if `q` is polar-nondegenerate and isotropic
on finite-dimensional `V`, then `ediam(G_{q, a}) ≤ ediam(G_{ℍ, a})` for all `a : F`. -/
theorem ediam_repGraph_le_hyperbolicPlane₂ [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (hiso : ¬ q.Anisotropic) (a : F) :
    (repGraph q a).ediam ≤ (repGraph (hyperbolicPlane₂ F) a).ediam := by
  rw [ediam_repGraph_eq_iSup_nonzero]
  refine iSup_le fun v ↦ ?_
  obtain ⟨W, hvW, heq⟩ := exists_submodule_equivalent_hyperbolicPlane₂ hq hiso v
  obtain ⟨e⟩ := heq
  let φ : repGraph (q.restrict W) a ≃g repGraph (hyperbolicPlane₂ F) a :=
    repGraphIsoOfIsometryEquiv e a
  let emb : repGraph (q.restrict W) a →g repGraph q a :=
    { toFun := Subtype.val
      map_rel' := by
        intro x y hxy
        rw [repGraph_adj] at hxy ⊢
        exact ⟨fun h ↦ hxy.1 (Subtype.ext h), hxy.2⟩ }
  calc (repGraph q a).edist 0 v = (repGraph q a).edist (emb 0) (emb ⟨v, hvW⟩) := rfl
    _ ≤ (repGraph (q.restrict W) a).edist 0 ⟨v, hvW⟩ := emb.edist_le 0 ⟨v, hvW⟩
    _ = (repGraph (hyperbolicPlane₂ F) a).edist (φ 0) (φ ⟨v, hvW⟩) := (φ.edist_eq 0 ⟨v, hvW⟩).symm
    _ ≤ (repGraph (hyperbolicPlane₂ F) a).ediam := SimpleGraph.edist_le_ediam

/-- **Section 3.3 (side note on orthogonal sums)**: if `G_{q₁, a}` and `G_{q₂, a}` are both
connected, then `G_{q₁ ⊥ q₂, a}` is also connected. -/
theorem connected_repGraph_prod_of_connected {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂] {q₁ : QuadraticForm F V₁} {q₂ : QuadraticForm F V₂} {a : F}
    (h₁ : (repGraph q₁ a).Connected) (h₂ : (repGraph q₂ a).Connected) :
    (repGraph (q₁.prod q₂) a).Connected := by
  rw [connected_repGraph_iff_closure_eq_top] at h₁ h₂ ⊢
  rw [AddSubgroup.eq_top_iff']
  rintro ⟨v, w⟩
  have hv : (v, (0 : V₂)) ∈ AddSubgroup.closure (valueSet (q₁.prod q₂) a) := by
    let ι₁ : V₁ →+ V₁ × V₂ := AddMonoidHom.inl V₁ V₂
    have hmap : (AddSubgroup.closure (valueSet q₁ a)).map ι₁ ≤
        AddSubgroup.closure (valueSet (q₁.prod q₂) a) := by
      rw [AddSubgroup.map_le_iff_le_comap, AddSubgroup.closure_le]
      intro x hx
      exact AddSubgroup.subset_closure (by
        simpa [ι₁, mem_valueSet, QuadraticMap.prod_apply] using hx)
    exact hmap (AddSubgroup.mem_map_of_mem ι₁ (by rw [h₁]; trivial))
  have hw : ((0 : V₁), w) ∈ AddSubgroup.closure (valueSet (q₁.prod q₂) a) := by
    let ι₂ : V₂ →+ V₁ × V₂ := AddMonoidHom.inr V₁ V₂
    have hmap : (AddSubgroup.closure (valueSet q₂ a)).map ι₂ ≤
        AddSubgroup.closure (valueSet (q₁.prod q₂) a) := by
      rw [AddSubgroup.map_le_iff_le_comap, AddSubgroup.closure_le]
      intro y hy
      exact AddSubgroup.subset_closure (by
        simpa [ι₂, mem_valueSet, QuadraticMap.prod_apply] using hy)
    exact hmap (AddSubgroup.mem_map_of_mem ι₂ (by rw [h₂]; trivial))
  have hsum : (v, w) = (v, (0 : V₂)) + ((0 : V₁), w) := by ext <;> simp
  rw [hsum]
  exact add_mem hv hw

/-- **Proposition 3.7 (`lem:universal:extension`)**: if `q'` is universal (`∀ b, q'.Represents b`)
and `G_{q', a}` is connected, then `G_{q' ⊥ q'', a}` is also connected. -/
theorem connected_repGraph_prod_of_universal {V' V'' : Type*} [AddCommGroup V'] [Module F V']
    [AddCommGroup V''] [Module F V''] {q' : QuadraticForm F V'} {q'' : QuadraticForm F V''}
    {a : F} (huniv : ∀ b : F, q'.Represents b) (hconn : (repGraph q' a).Connected) :
    (repGraph (q'.prod q'') a).Connected := by
  rw [connected_repGraph_iff_closure_eq_top] at hconn ⊢
  rw [AddSubgroup.eq_top_iff']
  rintro ⟨v, w⟩
  obtain ⟨v', hv'⟩ := (QuadraticMap.represents_iff q' (a - q'' w)).mp (huniv (a - q'' w))
  have hadj : (v', w) ∈ valueSet (q'.prod q'') a := by
    simp only [mem_valueSet, QuadraticMap.prod_apply, hv', sub_add_cancel]
  have h1 : (v', w) ∈ AddSubgroup.closure (valueSet (q'.prod q'') a) :=
    AddSubgroup.subset_closure hadj
  have hsub : (v - v', (0 : V'')) ∈ AddSubgroup.closure (valueSet (q'.prod q'') a) := by
    let ι : V' →+ V' × V'' := AddMonoidHom.inl V' V''
    have hmem : v - v' ∈ AddSubgroup.closure (valueSet q' a) := by
      rw [hconn]; trivial
    have himg : ι (v - v') ∈ (AddSubgroup.closure (valueSet q' a)).map ι :=
      AddSubgroup.mem_map_of_mem ι hmem
    have hmap_le : (AddSubgroup.closure (valueSet q' a)).map ι ≤
        AddSubgroup.closure (valueSet (q'.prod q'') a) := by
      rw [AddSubgroup.map_le_iff_le_comap, AddSubgroup.closure_le]
      intro u hu
      exact AddSubgroup.subset_closure (by
        simpa [ι, mem_valueSet, QuadraticMap.prod_apply] using hu)
    exact hmap_le himg
  have hsum : (v, w) = (v', w) + (v - v', (0 : V'')) := by
    ext <;> simp
  rw [hsum]
  exact add_mem h1 hsub

/-- **Proposition 3.8 (`prop:isotropic:diameter`, anisotropic case)**: if `q` is anisotropic on a
nontrivial space `V`, then `G_{q, 0} = ⊥` and `ediam(G_{q, 0}) = ⊤`. -/
theorem ediam_repGraph_zero_of_anisotropic [Nontrivial V] {q : QuadraticForm F V}
    (haniso : q.Anisotropic) :
    repGraph q 0 = ⊥ ∧ (repGraph q 0).ediam = ⊤ := by
  have hbot : repGraph q 0 = ⊥ := by
    ext x y
    simp only [repGraph_adj, SimpleGraph.bot_adj, iff_false, not_and]
    intro hne hxy
    exact hne (sub_eq_zero.mp (haniso (x - y) hxy))
  refine ⟨hbot, ?_⟩
  rw [hbot]
  exact SimpleGraph.ediam_bot

/-- **Proposition 3.8 (`prop:isotropic:diameter`, isotropic case)**: over any field `F`, if `q` is
polar-nondegenerate and isotropic on finite-dimensional `V`, then `ediam(G_{q, 0}) = 2` and
`G_{q, 0}` is connected. -/
theorem ediam_repGraph_zero_of_not_anisotropic [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (hiso : ¬ q.Anisotropic) :
    (repGraph q 0).ediam = 2 ∧ (repGraph q 0).Connected := by
  have hH_le : (repGraph (hyperbolicPlane₂ F) 0).ediam ≤ 2 := by
    rw [ediam_repGraph_eq_iSup_nonzero]
    refine iSup_le fun v ↦ ?_
    by_cases hv : hyperbolicPlane₂ F v = 0
    · by_cases hv0 : v = 0
      · subst hv0; simp
      · have hadj : (repGraph (hyperbolicPlane₂ F) 0).Adj 0 v := by
          rw [repGraph_adj]
          exact ⟨Ne.symm hv0, by simpa using hv⟩
        calc (repGraph (hyperbolicPlane₂ F) 0).edist 0 v = 1 :=
              SimpleGraph.edist_eq_one_iff_adj.mpr hadj
          _ ≤ 2 := by norm_num
    · let u : Fin 2 → F := ![v 0, 0]
      have hadj1 : (repGraph (hyperbolicPlane₂ F) 0).Adj 0 u := by
        rw [repGraph_adj]
        refine ⟨fun h0 ↦ hv (by
          have h00 : v 0 = 0 := (congrFun h0 0).symm
          simp [hyperbolicPlane₂_apply, h00]), ?_⟩
        simp [u]
      have hadj2 : (repGraph (hyperbolicPlane₂ F) 0).Adj u v := by
        rw [repGraph_adj]
        refine ⟨fun huv ↦ hv (by
          have h1 : (0 : F) = v 1 := congrFun huv 1
          simp [hyperbolicPlane₂_apply, ← h1]), ?_⟩
        simp only [u, hyperbolicPlane₂_apply, Pi.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, sub_self, zero_mul]
      calc (repGraph (hyperbolicPlane₂ F) 0).edist 0 v ≤
            (repGraph (hyperbolicPlane₂ F) 0).edist 0 u +
              (repGraph (hyperbolicPlane₂ F) 0).edist u v := SimpleGraph.edist_triangle
        _ = 1 + 1 := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj1,
              SimpleGraph.edist_eq_one_iff_adj.mpr hadj2]
        _ = 2 := by norm_num
  have hle2 : (repGraph q 0).ediam ≤ 2 :=
    (ediam_repGraph_le_hyperbolicPlane₂ hq hiso 0).trans hH_le
  have hge2 : (2 : ℕ∞) ≤ (repGraph q 0).ediam := by
    rw [QuadraticMap.not_anisotropic_iff_exists] at hiso
    obtain ⟨u, hu0, huq⟩ := hiso
    obtain ⟨w, hwq, huw⟩ := exists_hyperbolicPair hq hu0 huq
    have hadj_not : ¬ (repGraph q 0).Adj 0 (u + w) := by
      rw [repGraph_adj, not_and]
      intro _ h0
      rw [zero_sub, QuadraticMap.map_neg, QuadraticMap.map_add (⇑q), huq, hwq, huw,
        zero_add, zero_add] at h0
      exact one_ne_zero h0
    have hne0 : (0 : V) ≠ u + w := by
      intro h0
      have hpol := congrArg (fun z ↦ QuadraticMap.polar q u z) h0
      simp only [QuadraticMap.polar_zero_right, QuadraticMap.polar_add_right,
        QuadraticMap.polar_self, huq, huw, nsmul_eq_mul, mul_zero, zero_add] at hpol
      exact zero_ne_one hpol
    have hd_ne0 : (repGraph q 0).edist 0 (u + w) ≠ 0 :=
      mt SimpleGraph.edist_eq_zero_iff.mp hne0
    have hd_ne1 : (repGraph q 0).edist 0 (u + w) ≠ 1 :=
      mt SimpleGraph.edist_eq_one_iff_adj.mp hadj_not
    have hd_le2 : (repGraph q 0).edist 0 (u + w) ≤ 2 :=
      SimpleGraph.edist_le_ediam.trans hle2
    have hcases : (repGraph q 0).edist 0 (u + w) = 0 ∨
        (repGraph q 0).edist 0 (u + w) = 1 ∨
        (repGraph q 0).edist 0 (u + w) = 2 := by
      rcases eq_top_or_lt_top ((repGraph q 0).edist 0 (u + w)) with htop | hlt
      · rw [htop] at hd_le2; cases hd_le2
      · lift (repGraph q 0).edist 0 (u + w) to ℕ using hlt.ne with n
        norm_cast at hd_le2 hd_ne0 hd_ne1
        have hn : n = 0 ∨ n = 1 ∨ n = 2 := by omega
        rcases hn with rfl | rfl | rfl <;> simp
    rcases hcases with h0 | h1 | h2
    · exact absurd h0 hd_ne0
    · exact absurd h1 hd_ne1
    · exact h2 ▸ SimpleGraph.edist_le_ediam
  have hediam : (repGraph q 0).ediam = 2 := le_antisymm hle2 hge2
  refine ⟨hediam, ?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v ↦ ?_⟩
  rw [← SimpleGraph.edist_ne_top_iff_reachable]
  intro htop
  have hle := SimpleGraph.edist_le_ediam (G := repGraph q 0) (u := 0) (v := v)
  rw [htop, hediam] at hle
  cases hle

end StructuralDiameterAndZero

section HyperbolicPlaneSection

/-- **Lemma 3.9 (`lem:hyp:group:generators`)**: over any field `F` with at least `5` elements
(finite or infinite), every vector `(0, f)` and `(f, 0)` in `F²` is a sum/difference of at most `3`
elements of `V_{ℍ, 1} = {(x, x⁻¹) | x ≠ 0}`, and `V_{ℍ, 1}` generates `F²`. -/
theorem hyperbolicPlane₂_three_steps_axis_and_closure_eq_top {F : Type*} [Field F]
    (hcard : Infinite F ∨ 5 ≤ Nat.card F) :
    (∀ f : F, (repGraph (hyperbolicPlane₂ F) 1).edist 0 ![0, f] ≤ 3) ∧
      (∀ f : F, (repGraph (hyperbolicPlane₂ F) 1).edist 0 ![f, 0] ≤ 3) ∧
      AddSubgroup.closure (valueSet (hyperbolicPlane₂ F) 1) = ⊤ := by
  classical
  have hex_y : ∃ y : F, y ≠ 0 ∧ y + 1 ≠ 0 ∧ y ^ 2 + y + 1 ≠ 0 := by
    by_contra! hall
    have hsub : ∀ y : F, y ∈ ({0, -1} : Finset F) ∨
        y ∈ (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial F).roots := by
      intro y
      by_cases hy0 : y = 0
      · left; simp [hy0]
      · by_cases hy1 : y + 1 = 0
        · left; simp [eq_neg_of_add_eq_zero_left hy1]
        · right
          rw [Polynomial.mem_roots (by
            intro hp
            have hcoeff := congrArg (fun p : Polynomial F ↦ p.coeff 2) hp
            simp [Polynomial.coeff_X, Polynomial.coeff_one] at hcoeff)]
          simp [hall y hy0 hy1]
    let S : Finset F :=
      {0, -1} ∪ (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial F).roots.toFinset
    have hS_univ : ∀ y : F, y ∈ S := by
      intro y
      rcases hsub y with h1 | h2
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr h2)
    let hFT : Fintype F := ⟨S, hS_univ⟩
    have hfin : Finite F := Finite.of_fintype F
    rcases hcard with hinf | h5
    · exact not_finite F
    · have hS_le : S.card ≤ 4 := by
        have h1 : ({0, -1} : Finset F).card ≤ 2 := Finset.card_le_two
        have h2 : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial F).roots.toFinset.card ≤ 2 := by
          calc _ ≤ (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial F).roots.card :=
                Multiset.toFinset_card_le _
            _ ≤ (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial F).natDegree :=
                Polynomial.card_roots' _
            _ ≤ 2 := by compute_degree!
        exact (Finset.card_union_le _ _).trans (by omega)
      have hcard_le : Nat.card F ≤ 4 := by
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
        have huniv_eq : (Finset.univ : Finset F) = S := by
          ext y; simp [hS_univ y]
        rw [huniv_eq]
        exact hS_le
      omega
  obtain ⟨y, hy0, hy1, hy_quad⟩ := hex_y
  set s₀ : F := 1 + y⁻¹ - (1 + y)⁻¹
  have hy1' : 1 + y ≠ 0 := by rwa [add_comm]
  have hs₀_ne : s₀ ≠ 0 := by
    intro hs0
    apply hy_quad
    have hmul : y * (1 + y) * s₀ = 0 := by rw [hs0, mul_zero]
    have hid : y * (1 + y) * s₀ = y ^ 2 + y + 1 := by
      simp only [s₀]
      calc y * (1 + y) * (1 + y⁻¹ - (1 + y)⁻¹) =
            y * (1 + y) + (1 + y) * (y * y⁻¹) - y * ((1 + y) * (1 + y)⁻¹) := by ring
        _ = y * (1 + y) + (1 + y) * 1 - y * 1 := by
            rw [mul_inv_cancel₀ hy0, mul_inv_cancel₀ hy1']
        _ = y ^ 2 + y + 1 := by ring
    rwa [hid] at hmul
  have hv_mem : ∀ x : F, x ≠ 0 → (![x, x⁻¹] : Fin 2 → F) ∈ valueSet (hyperbolicPlane₂ F) 1 := by
    intro x hx0
    simp only [mem_valueSet, hyperbolicPlane₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact mul_inv_cancel₀ hx0
  have haxis2 : ∀ f : F, (repGraph (hyperbolicPlane₂ F) 1).edist 0 ![0, f] ≤ 3 := by
    intro f
    by_cases hf0 : f = 0
    · subst hf0
      have hz : (![0, 0] : Fin 2 → F) = 0 := by ext i; fin_cases i <;> rfl
      rw [hz, SimpleGraph.edist_self]
      exact bot_le
    · set c : F := s₀ * f⁻¹
      have hc0 : c ≠ 0 := mul_ne_zero hs₀_ne (inv_ne_zero hf0)
      have hcy : c * y ≠ 0 := mul_ne_zero hc0 hy0
      have hc1y : c * (1 + y) ≠ 0 := mul_ne_zero hc0 hy1'
      let u₁ : Fin 2 → F := ![c, c⁻¹]
      let u₂ : Fin 2 → F := ![c * y, (c * y)⁻¹]
      let u₃ : Fin 2 → F := ![c * (1 + y), (c * (1 + y))⁻¹]
      have hadj1 : (repGraph (hyperbolicPlane₂ F) 1).Adj 0 u₁ := by
        rw [repGraph_adj]
        refine ⟨fun h0 ↦ hc0 (congrFun h0 0).symm, ?_⟩
        rw [zero_sub, QuadraticMap.map_neg]
        exact hv_mem c hc0
      have hadj2 : (repGraph (hyperbolicPlane₂ F) 1).Adj u₁ (u₁ + u₂) := by
        rw [repGraph_adj]
        refine ⟨fun h0 ↦ hcy (by
          have : (u₁ + u₂) 0 - u₁ 0 = 0 := sub_eq_zero.mpr (congrFun h0.symm 0)
          simpa [u₁, u₂] using this), ?_⟩
        have hsub : u₁ - (u₁ + u₂) = -u₂ := by abel
        rw [hsub, QuadraticMap.map_neg]
        exact hv_mem (c * y) hcy
      have hsum_eq : u₁ + u₂ - u₃ = ![0, f] := by
        ext i; fin_cases i
        · change c + c * y - c * (1 + y) = 0
          ring
        · change c⁻¹ + (c * y)⁻¹ - (c * (1 + y))⁻¹ = f
          simp only [c]
          calc (s₀ * f⁻¹)⁻¹ + (s₀ * f⁻¹ * y)⁻¹ - (s₀ * f⁻¹ * (1 + y))⁻¹ =
                f * (s₀⁻¹ * (1 + y⁻¹ - (1 + y)⁻¹)) := by
                  simp only [mul_inv, inv_inv]
                  ring
            _ = f * (s₀⁻¹ * s₀) := rfl
            _ = f := by rw [inv_mul_cancel₀ hs₀_ne, mul_one]
      have hadj3 : (repGraph (hyperbolicPlane₂ F) 1).Adj (u₁ + u₂) ![0, f] := by
        rw [← hsum_eq, repGraph_adj]
        refine ⟨fun h0 ↦ hc1y (by
          have : (u₁ + u₂) 0 - (u₁ + u₂ - u₃) 0 = 0 := sub_eq_zero.mpr (congrFun h0 0)
          simpa [u₁, u₂, u₃] using this), ?_⟩
        have hsub : (u₁ + u₂) - (u₁ + u₂ - u₃) = u₃ := by abel
        rw [hsub]
        exact hv_mem (c * (1 + y)) hc1y
      calc (repGraph (hyperbolicPlane₂ F) 1).edist 0 ![0, f]
          ≤ (repGraph (hyperbolicPlane₂ F) 1).edist 0 (u₁ + u₂) +
              (repGraph (hyperbolicPlane₂ F) 1).edist (u₁ + u₂) ![0, f] :=
            SimpleGraph.edist_triangle
        _ ≤ ((repGraph (hyperbolicPlane₂ F) 1).edist 0 u₁ +
              (repGraph (hyperbolicPlane₂ F) 1).edist u₁ (u₁ + u₂)) +
              (repGraph (hyperbolicPlane₂ F) 1).edist (u₁ + u₂) ![0, f] := by
            gcongr; exact SimpleGraph.edist_triangle
        _ = 1 + 1 + 1 := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj1,
              SimpleGraph.edist_eq_one_iff_adj.mpr hadj2,
              SimpleGraph.edist_eq_one_iff_adj.mpr hadj3]
        _ = 3 := by norm_num
  let swapH : (hyperbolicPlane₂ F).IsometryEquiv (hyperbolicPlane₂ F) :=
    { toLinearEquiv :=
        { toFun := fun x ↦ ![x 1, x 0]
          invFun := fun x ↦ ![x 1, x 0]
          map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
          map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
          left_inv := fun _ ↦ by ext i; fin_cases i <;> simp
          right_inv := fun _ ↦ by ext i; fin_cases i <;> simp }
      map_app' := fun x ↦ by simp [mul_comm] }
  let φ : repGraph (hyperbolicPlane₂ F) 1 ≃g repGraph (hyperbolicPlane₂ F) 1 :=
    repGraphIsoOfIsometryEquiv swapH 1
  have haxis1 : ∀ f : F, (repGraph (hyperbolicPlane₂ F) 1).edist 0 ![f, 0] ≤ 3 := by
    intro f
    have h0 : φ 0 = 0 := by ext i; fin_cases i <;> rfl
    have hf : φ ![0, f] = ![f, 0] := by ext i; fin_cases i <;> rfl
    rw [← h0, ← hf, φ.edist_eq]
    exact haxis2 f
  refine ⟨haxis2, haxis1, ?_⟩
  rw [← connected_repGraph_iff_closure_eq_top, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun x ↦ ?_⟩
  have hx1 : (repGraph (hyperbolicPlane₂ F) 1).Reachable 0 ![x 0, 0] := by
    rw [← SimpleGraph.edist_ne_top_iff_reachable]
    exact ne_top_of_le_ne_top (by decide) (haxis1 (x 0))
  have hx2 : (repGraph (hyperbolicPlane₂ F) 1).Reachable ![x 0, 0] x := by
    let τ := SimpleGraph.addCayleyAddLeftIso (valueSet (hyperbolicPlane₂ F) 1) ![x 0, 0]
    have hreach0 : (repGraph (hyperbolicPlane₂ F) 1).Reachable 0 ![0, x 1] := by
      rw [← SimpleGraph.edist_ne_top_iff_reachable]
      exact ne_top_of_le_ne_top (by decide) (haxis2 (x 1))
    have hmap : (repGraph (hyperbolicPlane₂ F) 1).Reachable (τ 0) (τ ![0, x 1]) :=
      hreach0.map τ.toHom
    have hτ0 : τ 0 = ![x 0, 0] := by simp [τ, SimpleGraph.addCayleyAddLeftIso]
    have hτ1 : τ ![0, x 1] = x := by
      ext i; fin_cases i <;> simp [τ, SimpleGraph.addCayleyAddLeftIso]
    rwa [hτ0, hτ1] at hmap
  exact hx1.trans hx2

private theorem not_connected_hyperbolicPlane₂_of_card_le_four {F : Type*} [Field F] [Finite F]
    (hcard : Nat.card F ≤ 4) :
    ¬ (repGraph (hyperbolicPlane₂ F) 1).Connected := by
  classical
  cases nonempty_fintype F
  have hcardF : Fintype.card F ≤ 4 := by rwa [← Nat.card_eq_fintype_card]
  have hf2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [connected_repGraph_iff_closure_eq_top]
  intro htop
  have hlt : Fintype.card F = 2 ∨ Fintype.card F = 3 ∨ Fintype.card F = 4 := by omega
  rcases hlt with h2 | h3 | h4
  · have hV : valueSet (hyperbolicPlane₂ F) 1 ⊆ {![(1 : F), 1]} := by
      intro x hx
      simp only [mem_valueSet, hyperbolicPlane₂_apply] at hx
      have hx0 : x 0 ≠ 0 := fun h0 ↦ by simp [h0] at hx
      have hx1 : x 1 ≠ 0 := fun h0 ↦ by simp [h0] at hx
      have hunit : ∀ a : F, a ≠ 0 → a = 1 := fun a ha ↦ by
        have h1 := pow_card_eq_one (x := Units.mk0 a ha)
        rw [Fintype.card_units, h2] at h1
        simpa using congrArg Units.val h1
      simp only [Set.mem_singleton_iff]
      ext i; fin_cases i
      · exact hunit (x 0) hx0
      · exact hunit (x 1) hx1
    let diag : AddSubgroup (Fin 2 → F) :=
      { carrier := {x | x 0 = x 1}
        zero_mem' := rfl
        add_mem' := fun hx hy ↦ by simp only [Set.mem_ofPred_eq, Pi.add_apply]; rw [hx, hy]
        neg_mem' := fun hx ↦ by simp only [Set.mem_ofPred_eq, Pi.neg_apply]; rw [hx] }
    have hle : AddSubgroup.closure (valueSet (hyperbolicPlane₂ F) 1) ≤ diag := by
      rw [AddSubgroup.closure_le]
      intro x hx
      have := hV hx; simp only [Set.mem_singleton_iff] at this; subst this; rfl
    have hmem : (![(1 : F), 0] : Fin 2 → F) ∈ diag := hle (htop ▸ trivial)
    exact one_ne_zero hmem
  · have hV : valueSet (hyperbolicPlane₂ F) 1 ⊆ {x : Fin 2 → F | x 0 = x 1} := by
      intro x hx
      simp only [mem_valueSet, hyperbolicPlane₂_apply] at hx
      have hx0 : x 0 ≠ 0 := fun h0 ↦ by simp [h0] at hx
      have hsq : (x 0) ^ 2 = 1 := by
        have h1 := pow_card_eq_one (x := Units.mk0 (x 0) hx0)
        rw [Fintype.card_units, h3] at h1
        simpa [_root_.sq] using congrArg Units.val h1
      change x 0 = x 1
      calc x 0 = x 0 * 1 := (mul_one _).symm
        _ = x 0 * (x 0 * x 1) := by rw [hx]
        _ = (x 0) ^ 2 * x 1 := by ring
        _ = x 1 := by rw [hsq, one_mul]
    let diag : AddSubgroup (Fin 2 → F) :=
      { carrier := {x | x 0 = x 1}
        zero_mem' := rfl
        add_mem' := fun hx hy ↦ by simp only [Set.mem_ofPred_eq, Pi.add_apply]; rw [hx, hy]
        neg_mem' := fun hx ↦ by simp only [Set.mem_ofPred_eq, Pi.neg_apply]; rw [hx] }
    have hle : AddSubgroup.closure (valueSet (hyperbolicPlane₂ F) 1) ≤ diag := by
      rw [AddSubgroup.closure_le]
      exact hV
    have hmem : (![(1 : F), 0] : Fin 2 → F) ∈ diag := hle (htop ▸ trivial)
    exact one_ne_zero hmem
  · have hchar2 : CharP F 2 := by
      obtain ⟨q, hcharq, n, hq_prime, hcardq⟩ := FiniteField.card' F
      have hpow_eq : q ^ (n : ℕ) = 2 ^ 2 := by
        rw [← hcardq, h4]
        norm_num
      have hdvd : q ∣ 2 ^ 2 := by
        rw [← hpow_eq]
        exact dvd_pow_self q n.ne_zero
      have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp
        (hq_prime.dvd_of_dvd_pow hdvd)
      rwa [← hq2]
    have hadd2 : ∀ a : F, a + a = 0 := CharTwo.add_self_eq_zero
    have hcube : ∀ a : F, a ≠ 0 → a ^ 3 = 1 := fun a ha ↦ by
      have h1 := pow_card_eq_one (x := Units.mk0 a ha)
      rw [Fintype.card_units, h4] at h1
      exact congrArg Units.val h1
    let H : AddSubgroup (Fin 2 → F) :=
      { carrier := insert 0 (valueSet (hyperbolicPlane₂ F) 1)
        zero_mem' := Set.mem_insert 0 _
        add_mem' := by
          intro u v hu hv
          rcases Set.mem_insert_iff.mp hu with rfl | hu1
          · simpa using hv
          · rcases Set.mem_insert_iff.mp hv with rfl | hv1'
            · simpa using hu
            · by_cases huv : u = v
              · subst huv
                left; ext i; fin_cases i <;> simp [hadd2]
              · right
                simp only [mem_valueSet, hyperbolicPlane₂_apply] at hu1 hv1' ⊢
                have hu0 : u 0 ≠ 0 := fun h0 ↦ by simp [h0] at hu1
                have hv0 : v 0 ≠ 0 := fun h0 ↦ by simp [h0] at hv1'
                have hu_inv : u 1 = (u 0)⁻¹ := by
                  calc u 1 = (u 0)⁻¹ * (u 0 * u 1) := by
                        rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
                    _ = (u 0)⁻¹ := by rw [hu1, mul_one]
                have hv_inv : v 1 = (v 0)⁻¹ := by
                  calc v 1 = (v 0)⁻¹ * (v 0 * v 1) := by
                        rw [← mul_assoc, inv_mul_cancel₀ hv0, one_mul]
                    _ = (v 0)⁻¹ := by rw [hv1', mul_one]
                have hne0 : u 0 ≠ v 0 := fun h0 ↦ huv (by
                  ext i; fin_cases i
                  · exact h0
                  · change u 1 = v 1; rw [hu_inv, hv_inv, h0])
                have hratio0 : u 0 * (v 0)⁻¹ ≠ 0 := mul_ne_zero hu0 (inv_ne_zero hv0)
                have hratio1 : u 0 * (v 0)⁻¹ ≠ 1 := fun h1 ↦ hne0 <| by
                  calc u 0 = (u 0 * (v 0)⁻¹) * v 0 := by
                        rw [mul_assoc, inv_mul_cancel₀ hv0, mul_one]
                    _ = v 0 := by rw [h1, one_mul]
                have hq3 : (u 0 * (v 0)⁻¹) ^ 3 - 1 = 0 := sub_eq_zero.mpr (hcube _ hratio0)
                have hfac : (u 0 * (v 0)⁻¹ - 1) *
                    ((u 0 * (v 0)⁻¹) ^ 2 + u 0 * (v 0)⁻¹ + 1) = 0 := by
                  linear_combination hq3
                have hquad : (u 0 * (v 0)⁻¹) ^ 2 + u 0 * (v 0)⁻¹ + 1 = 0 :=
                  (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hratio1)
                have hsq_eq : (u 0 * (v 0)⁻¹) ^ 2 = v 0 * (u 0)⁻¹ := by
                  have h3 := hcube (u 0 * (v 0)⁻¹) hratio0
                  calc (u 0 * (v 0)⁻¹) ^ 2 =
                        (u 0 * (v 0)⁻¹) ^ 3 * (u 0 * (v 0)⁻¹)⁻¹ := by
                          conv_rhs => rw [pow_succ]
                          rw [mul_assoc, mul_inv_cancel₀ hratio0, mul_one]
                    _ = 1 * (u 0 * (v 0)⁻¹)⁻¹ := by rw [h3]
                    _ = v 0 * (u 0)⁻¹ := by rw [one_mul, mul_inv, inv_inv, mul_comm]
                rw [Pi.add_apply, Pi.add_apply, hu_inv, hv_inv]
                have h1 : u 0 * (u 0)⁻¹ = 1 := mul_inv_cancel₀ hu0
                have h2' : v 0 * (v 0)⁻¹ = 1 := mul_inv_cancel₀ hv0
                calc (u 0 + v 0) * ((u 0)⁻¹ + (v 0)⁻¹)
                    = u 0 * (u 0)⁻¹ + u 0 * (v 0)⁻¹ + v 0 * (u 0)⁻¹ + v 0 * (v 0)⁻¹ := by ring
                  _ = 1 + (u 0 * (v 0)⁻¹ + (u 0 * (v 0)⁻¹) ^ 2) + 1 := by
                        rw [h1, h2', hsq_eq]; ring
                  _ = 1 := by linear_combination hquad
        neg_mem' := fun {u} hu ↦ by
          have hneg : -u = u := neg_eq_iff_add_eq_zero.mpr (by ext i; fin_cases i <;> simp [hadd2])
          rwa [hneg] }
    have hle : AddSubgroup.closure (valueSet (hyperbolicPlane₂ F) 1) ≤ H := by
      rw [AddSubgroup.closure_le]
      exact fun x hx ↦ Set.mem_insert_of_mem 0 hx
    have hmem : (![(1 : F), 0] : Fin 2 → F) ∈ H := hle (htop ▸ trivial)
    rcases Set.mem_insert_iff.mp hmem with h0 | h1
    · exact one_ne_zero (congrFun h0 0)
    · simp only [mem_valueSet, hyperbolicPlane₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero] at h1
      exact zero_ne_one h1

/-- **Proposition 3.10 (`prop:hyp:plane:connected`)**: for `a ≠ 0` in any field `F`:
1. `G_{ℍ, a}` is connected iff `F` has at least `5` elements (`Infinite F ∨ 5 ≤ Nat.card F`).
2. When `F` has at least `5` elements, `edist 0 v ≤ 3` for every isotropic vector `v` and
   `ediam(G_{ℍ, a}) ≤ 4`. -/
theorem hyperbolicPlane₂_connected_iff_and_ediam_le_four {F : Type*} [Field F]
    {a : F} (ha : a ≠ 0) :
    ((repGraph (hyperbolicPlane₂ F) a).Connected ↔ Infinite F ∨ 5 ≤ Nat.card F) ∧
      ((Infinite F ∨ 5 ≤ Nat.card F) →
        (∀ v : Fin 2 → F, hyperbolicPlane₂ F v = 0 →
          (repGraph (hyperbolicPlane₂ F) a).edist 0 v ≤ 3) ∧
        (repGraph (hyperbolicPlane₂ F) a).ediam ≤ 4) := by
  let u : Fˣ := Units.mk0 a ha
  let eSim : ((u : F) • hyperbolicPlane₂ F).IsometryEquiv (hyperbolicPlane₂ F) :=
    { toLinearEquiv :=
        { toFun := fun x ↦ ![(u : F) * x 0, x 1]
          invFun := fun x ↦ ![(u : F)⁻¹ * x 0, x 1]
          map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
          map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [mul_left_comm]
          left_inv := fun x ↦ by ext i; fin_cases i <;> simp
          right_inv := fun x ↦ by ext i; fin_cases i <;> simp }
      map_app' := fun x ↦ by
        simp only [hyperbolicPlane₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_apply,
          smul_eq_mul]
        ring }
  let φ : repGraph (hyperbolicPlane₂ F) 1 ≃g repGraph (hyperbolicPlane₂ F) a :=
    SimpleGraph.addCayleyIsoOfImageEq eSim.toLinearEquiv.toAddEquiv <| by
      ext y
      simp only [Set.mem_image, mem_valueSet]
      refine ⟨?_, fun hy ↦ ⟨eSim.symm y, ?_, eSim.apply_symm_apply y⟩⟩
      · rintro ⟨x, hx, rfl⟩
        have h := eSim.map_app x
        change hyperbolicPlane₂ F (eSim x) = a * hyperbolicPlane₂ F x at h
        change hyperbolicPlane₂ F (eSim x) = a
        rw [h, hx, mul_one]
      · have h := eSim.map_app (eSim.symm y)
        rw [eSim.apply_symm_apply] at h
        change hyperbolicPlane₂ F y = a * hyperbolicPlane₂ F (eSim.symm y) at h
        calc hyperbolicPlane₂ F (eSim.symm y)
            = a⁻¹ * (a * hyperbolicPlane₂ F (eSim.symm y)) := by
              rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
          _ = a⁻¹ * a := by rw [← h, hy]
          _ = 1 := inv_mul_cancel₀ ha
  have hφ0 : φ 0 = 0 := map_zero eSim.toLinearEquiv.toAddEquiv
  refine ⟨?_, ?_⟩
  · constructor
    · intro hconn
      have hconn1 : (repGraph (hyperbolicPlane₂ F) 1).Connected := φ.symm.connected_iff.mp hconn
      by_contra! hle
      rcases hle with ⟨hfin, hlt5⟩
      exact not_connected_hyperbolicPlane₂_of_card_le_four (by omega) hconn1
    · intro hcard
      have hconn1 : (repGraph (hyperbolicPlane₂ F) 1).Connected :=
        (connected_repGraph_iff_closure_eq_top _ _).mpr
          (hyperbolicPlane₂_three_steps_axis_and_closure_eq_top hcard).2.2
      exact φ.connected_iff.mp hconn1
  · intro hcard
    obtain ⟨hax2, hax1, _⟩ := hyperbolicPlane₂_three_steps_axis_and_closure_eq_top hcard
    have hiso1 : ∀ v : Fin 2 → F, hyperbolicPlane₂ F v = 0 →
        (repGraph (hyperbolicPlane₂ F) 1).edist 0 v ≤ 3 := by
      intro v hv
      simp only [hyperbolicPlane₂_apply] at hv
      rcases mul_eq_zero.mp hv with hv0 | hv1
      · have hv_eq : v = ![0, v 1] := by ext i; fin_cases i <;> simp [hv0]
        rw [hv_eq]
        exact hax2 (v 1)
      · have hv_eq : v = ![v 0, 0] := by ext i; fin_cases i <;> simp [hv1]
        rw [hv_eq]
        exact hax1 (v 0)
    have hediam1 : (repGraph (hyperbolicPlane₂ F) 1).ediam ≤ 4 := by
      rw [ediam_repGraph_eq_iSup_nonzero]
      refine iSup_le fun v ↦ ?_
      by_cases hv0 : v = 0
      · subst hv0; simp
      · set b := hyperbolicPlane₂ F v
        have hvb_ne : (![b, 1] : Fin 2 → F) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 1)
        have hdist_eq : (repGraph (hyperbolicPlane₂ F) 1).edist 0 v =
            (repGraph (hyperbolicPlane₂ F) 1).edist 0 ![b, 1] :=
          edist_repGraph_eq_of_map_sub_eq (isNondegeneratePolar_hyperbolicPlane₂ F) 1
            (by simp [hv0]) (by simp [hvb_ne]) (by simp [b])
        rw [hdist_eq]
        have hadj : (repGraph (hyperbolicPlane₂ F) 1).Adj ![b - 1, 0] ![b, 1] := by
          rw [repGraph_adj]
          refine ⟨fun h0 ↦ one_ne_zero (congrFun h0 1).symm, ?_⟩
          simp [hyperbolicPlane₂_apply]
        calc (repGraph (hyperbolicPlane₂ F) 1).edist 0 ![b, 1]
            ≤ (repGraph (hyperbolicPlane₂ F) 1).edist 0 ![b - 1, 0] +
                (repGraph (hyperbolicPlane₂ F) 1).edist ![b - 1, 0] ![b, 1] :=
              SimpleGraph.edist_triangle
          _ ≤ 3 + 1 := by
              rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
              gcongr
              exact hax1 (b - 1)
          _ = 4 := by norm_num
    refine ⟨fun v hv ↦ ?_, ?_⟩
    · have hv_iso : hyperbolicPlane₂ F (eSim.symm v) = 0 := by
        have h := eSim.map_app (eSim.symm v)
        rw [eSim.apply_symm_apply] at h
        change hyperbolicPlane₂ F v = a * hyperbolicPlane₂ F (eSim.symm v) at h
        rw [hv] at h
        exact (mul_eq_zero.mp h.symm).resolve_left ha
      have hφ_symm : φ (eSim.symm v) = v := eSim.apply_symm_apply v
      rw [← hφ0, ← hφ_symm, φ.edist_eq]
      exact hiso1 (eSim.symm v) hv_iso
    · rw [SimpleGraph.Iso.ediam_eq φ]
      exact hediam1

/-- **Lemma 3.11 (`lem:Va+VaCapV0trivial`)**: over any field `F`, for a polar-nondegenerate
`2`-dimensional quadratic form `q` and `a ≠ 0`, `(V_a + V_a) ∩ V_0 = {0}`. -/
theorem add_valueSet_inter_zero_eq_singleton_zero {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {q : QuadraticForm F V} (hq : IsNondegeneratePolar q)
    (hdim : Module.finrank F V = 2) {a : F} (ha : a ≠ 0) :
    ∀ u ∈ valueSet q a, ∀ v ∈ valueSet q a, q (u + v) = 0 → u + v = 0 := by
  intro u hu v hv hsum
  simp only [mem_valueSet] at hu hv
  have hpol_uv : QuadraticMap.polar q u v = -(2 * a) := by
    have h := QuadraticMap.map_add (⇑q) u v
    rw [hsum, hu, hv] at h
    linear_combination -h
  have horth_u : QuadraticMap.polar q (u + v) u = 0 := by
    rw [QuadraticMap.polar_add_left, QuadraticMap.polar_self, QuadraticMap.polar_comm q v u,
      hpol_uv, hu, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have horth_v : QuadraticMap.polar q (u + v) v = 0 := by
    rw [QuadraticMap.polar_add_left, QuadraticMap.polar_self, hpol_uv, hv, nsmul_eq_mul,
      Nat.cast_ofNat]
    ring
  by_cases hli : LinearIndependent F ![u, v]
  · have hspan : Submodule.span F ({u, v} : Set V) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
      have hrng : Submodule.span F (Set.range (![u, v] : Fin 2 → V)) =
          Submodule.span F ({u, v} : Set V) := by
        simp [Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
      rw [hdim, ← hrng, finrank_span_eq_card hli, Fintype.card_fin]
    rw [isNondegeneratePolar_iff] at hq
    refine hq (u + v) fun x ↦ ?_
    have hx : x ∈ Submodule.span F ({u, v} : Set V) := hspan ▸ Submodule.mem_top
    rcases Submodule.mem_span_pair.mp hx with ⟨c₁, c₂, rfl⟩
    rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_smul_right, horth_u, horth_v]
    simp
  · rw [Fintype.linearIndependent_iff] at hli
    push Not at hli
    obtain ⟨g, hcomb, i, hgi⟩ := hli
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hcomb
    have hu0 : u ≠ 0 := fun h0 ↦ ha (by rw [← hu, h0, map_zero])
    have hv0 : v ≠ 0 := fun h0 ↦ ha (by rw [← hv, h0, map_zero])
    have hg0 : g 0 ≠ 0 := by
      intro h0
      rw [h0, zero_smul, zero_add] at hcomb
      have hg1 : g 1 = 0 := (smul_eq_zero.mp hcomb).resolve_right hv0
      fin_cases i
      · exact hgi h0
      · exact hgi hg1
    have hg1 : g 1 ≠ 0 := by
      intro h1
      rw [h1, zero_smul, add_zero] at hcomb
      have hg0' : g 0 = 0 := (smul_eq_zero.mp hcomb).resolve_right hu0
      exact hg0 hg0'
    have hv_eq : v = (-(g 1)⁻¹ * g 0) • u := by
      have h1 : g 1 • v = -(g 0 • u) := eq_neg_of_add_eq_zero_right hcomb
      calc v = (g 1)⁻¹ • (g 1 • v) := (inv_smul_smul₀ hg1 v).symm
        _ = (g 1)⁻¹ • (-(g 0 • u)) := by rw [h1]
        _ = (-(g 1)⁻¹ * g 0) • u := by rw [smul_neg, smul_smul, ← neg_smul, neg_mul]
    set lam : F := 1 + (-(g 1)⁻¹ * g 0)
    have huv_eq : u + v = lam • u := by
      rw [hv_eq, show lam • u = (1 : F) • u + (-(g 1)⁻¹ * g 0) • u from add_smul _ _ _, one_smul]
    rw [huv_eq, q.map_smul, hu, smul_eq_mul] at hsum
    have hlam0 : lam = 0 := mul_self_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right ha)
    rw [huv_eq, hlam0, zero_smul]

/-- **Lemma 3.11 (`lem:Va+VaCapV0trivial`, diameter lower bound)**: over any field `F` and `a ≠ 0`,
`ediam(G_{ℍ, a}) ≥ 3`. -/
theorem three_le_ediam_hyperbolicPlane₂ {F : Type*} [Field F] {a : F} (ha : a ≠ 0) :
    (3 : ℕ∞) ≤ (repGraph (hyperbolicPlane₂ F) a).ediam := by
  let w : Fin 2 → F := ![1, 0]
  have hw0 : w ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hqw : hyperbolicPlane₂ F w = 0 := by simp [w]
  refine le_trans ?_
    (SimpleGraph.edist_le_ediam (G := repGraph (hyperbolicPlane₂ F) a) (u := 0) (v := w))
  by_contra! hlt
  have hreach : (repGraph (hyperbolicPlane₂ F) a).Reachable 0 w := by
    rw [← SimpleGraph.edist_ne_top_iff_reachable]
    exact (hlt.trans_le le_top).ne
  obtain ⟨P, hP⟩ := hreach.exists_walk_length_eq_edist
  have hlen : P.length < 3 := by
    rw [← hP] at hlt
    exact Nat.cast_lt.mp hlt
  have hno : ∀ {x y : Fin 2 → F} (Q : (repGraph (hyperbolicPlane₂ F) a).Walk x y),
      Q.length < 3 → x = 0 → y = w → False := by
    intro x y Q hQ hx hy
    cases Q with
    | nil => exact hw0 (hy.symm.trans hx)
    | @cons _ u _ hadj1 Q1 =>
      subst hx
      cases Q1 with
      | nil =>
        subst hy
        rw [repGraph_adj] at hadj1
        rw [zero_sub, QuadraticMap.map_neg, hqw] at hadj1
        exact ha hadj1.2.symm
      | @cons _ v _ hadj2 Q2 =>
        cases Q2 with
        | nil =>
          subst hy
          rw [repGraph_adj] at hadj1 hadj2
          have hu_mem : u ∈ valueSet (hyperbolicPlane₂ F) a := by
            simpa [mem_valueSet, zero_sub, QuadraticMap.map_neg] using hadj1.2
          have hwu_mem : w - u ∈ valueSet (hyperbolicPlane₂ F) a := by
            have h := hadj2.2
            rw [← neg_sub, QuadraticMap.map_neg] at h
            exact h
          have hsum : u + (w - u) = w := by abel
          have hzero := add_valueSet_inter_zero_eq_singleton_zero
            (isNondegeneratePolar_hyperbolicPlane₂ F) (Module.finrank_fin_fun F) ha
            u hu_mem (w - u) hwu_mem (by rw [hsum]; exact hqw)
          exact hw0 (hsum.symm.trans hzero)
        | cons _ _ =>
          simp only [SimpleGraph.Walk.length_cons] at hQ
          omega
  exact hno P hlen rfl rfl

end HyperbolicPlaneSection

end Papers.arxiv_2503_01721

end
