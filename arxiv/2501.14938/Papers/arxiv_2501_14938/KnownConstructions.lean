/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Jasper, Dustin G. Mixon, "Nearly tight
   weighted 2-designs in complex projective spaces of every dimension", arXiv:2501.14938,
   https://arxiv.org/abs/2501.14938. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14938.BodmannHaas

import Mathlib.Algebra.IsPrimePow
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Known Upper Bounds on Weighted `2`-Designs (`arXiv:2501.14938`)

Roy--Scott bound via Sidon sets on `Additive H × F` and Iverson--King--Mixon bound via
Carathéodory's theorem on trace-one Hermitian operators over `Sym^2(ℂ^d)`.

## Main declarations

* `minWeightedTwoDesignSize_le_of_isPrimePow_mul_add_one`: `n(d) ≤ k * d ^ 2 + 2 * d` whenever
  `k * d + 1` is a prime power (`1 ≤ k`, `1 ≤ d`).
* `minWeightedTwoDesignSize_le_choose_sq`: `n(d) ≤ ((d + 1).choose 2) ^ 2` for `1 ≤ d`.

## Source correspondence

* `main.tex` (`arXiv:2501.14938`):
  * `\label{prop.known constructions}` part (b) (`main.tex:82`, Roy--Scott 2007):
    `minWeightedTwoDesignSize_le_of_isPrimePow_mul_add_one`.
  * `\label{prop.known constructions}` part (e) (`main.tex:88`, Iverson--King--Mixon 2021):
    `minWeightedTwoDesignSize_le_choose_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_14938

open scoped BigOperators ComplexOrder

/-! ### 1. Roy--Scott Bound -/

section RoyScottBound

/-- Roy--Scott bound: whenever `k * d + 1` is a prime power with `1 ≤ k` and `1 ≤ d`,
`n(d) ≤ k * d ^ 2 + 2 * d`. -/
theorem minWeightedTwoDesignSize_le_of_isPrimePow_mul_add_one {k d : ℕ}
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hq : IsPrimePow (k * d + 1)) :
    minWeightedTwoDesignSize d ≤ k * d ^ 2 + 2 * d := by
  classical
  obtain ⟨p, m, hp, hm, hpm⟩ := (isPrimePow_nat_iff (k * d + 1)).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p m
  have : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = k * d + 1 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p m hm.ne', hpm]
  have hcardUnits : Fintype.card Fˣ = k * d := by
    rw [Fintype.card_units, hcardF, Nat.add_sub_cancel]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  let htop_equiv : ↥(Subgroup.zpowers g) ≃ Fˣ :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, hg x⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hord_g : orderOf g = k * d := by
    rw [← Fintype.card_zpowers, Fintype.card_congr htop_equiv, hcardUnits]
  let h₀ : Fˣ := g ^ k
  have hord_h0 : orderOf h₀ = d := by
    rw [orderOf_pow_of_dvd (by omega : k ≠ 0) (hord_g ▸ ⟨d, rfl⟩), hord_g,
      Nat.mul_div_cancel_left d hk]
  let H : Subgroup Fˣ := Subgroup.zpowers h₀
  have hcardH : Fintype.card H = d := by
    rw [Fintype.card_zpowers, hord_h0]
  let embed : H → Additive H × F := fun h ↦ (Additive.ofMul h, ((h : Fˣ) : F))
  have hembed_inj : Function.Injective embed := fun a b hab ↦
    Additive.ofMul.injective (Prod.ext_iff.mp hab).1
  have hval_inj : Function.Injective (fun h : H ↦ ((h : Fˣ) : F)) :=
    Units.val_injective.comp Subtype.coe_injective
  let S : Finset (Additive H × F) := Finset.univ.image embed
  have hScard : S.card = d := by
    rw [Finset.card_image_of_injective _ hembed_inj, Finset.card_univ, hcardH]
  have hSne : S.Nonempty := Finset.card_pos.mp (hScard.symm ▸ hd)
  have hSidon : Set.IsAddSidon (S : Set (Additive H × F)) := by
    intro _ ha _ hb _ hc _ hd' habcd
    simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ, true_and] at ha hb hc hd'
    rcases ha with ⟨a, rfl⟩
    rcases hb with ⟨b, rfl⟩
    rcases hc with ⟨c, rfl⟩
    rcases hd' with ⟨d', rfl⟩
    have hprod : (Additive.ofMul a, ((a : Fˣ) : F)) + (Additive.ofMul b, ((b : Fˣ) : F)) =
        (Additive.ofMul c, ((c : Fˣ) : F)) + (Additive.ofMul d', ((d' : Fˣ) : F)) := habcd
    have h1 : a * b = c * d' := Additive.ofMul.injective (Prod.ext_iff.mp hprod).1
    have hmul : ((a : Fˣ) : F) * ((b : Fˣ) : F) = ((c : Fˣ) : F) * ((d' : Fˣ) : F) := by
      have hmul_u : ((a : Fˣ) * (b : Fˣ) : Fˣ) = (c : Fˣ) * (d' : Fˣ) := congrArg Subtype.val h1
      simpa [Units.val_mul] using congrArg Units.val hmul_u
    have hsum : ((a : Fˣ) : F) + ((b : Fˣ) : F) = ((c : Fˣ) : F) + ((d' : Fˣ) : F) :=
      (Prod.ext_iff.mp hprod).2
    have hpoly : (((a : Fˣ) : F) - ((c : Fˣ) : F)) * (((a : Fˣ) : F) - ((d' : Fˣ) : F)) = 0 := by
      calc (((a : Fˣ) : F) - ((c : Fˣ) : F)) * (((a : Fˣ) : F) - ((d' : Fˣ) : F))
          = ((a : Fˣ) : F) ^ 2 - (((c : Fˣ) : F) + ((d' : Fˣ) : F)) * ((a : Fˣ) : F) +
              ((c : Fˣ) : F) * ((d' : Fˣ) : F) := by ring
        _ = ((a : Fˣ) : F) ^ 2 - (((a : Fˣ) : F) + ((b : Fˣ) : F)) * ((a : Fˣ) : F) +
              ((a : Fˣ) : F) * ((b : Fˣ) : F) := by rw [hsum, hmul]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hpoly with hac | had'
    · have hac_eq : a = c := hval_inj (sub_eq_zero.mp hac)
      have hbd'_eq : b = d' := hval_inj (by
        have heq := hsum
        rw [hac_eq] at heq
        exact add_left_cancel heq)
      exact Or.inl ⟨by rw [hac_eq], by rw [hbd'_eq]⟩
    · have had'_eq : a = d' := hval_inj (sub_eq_zero.mp had')
      have hbc_eq : b = c := hval_inj (by
        have heq := hsum
        rw [had'_eq, add_comm ((c : Fˣ) : F)] at heq
        exact add_left_cancel heq)
      exact Or.inr ⟨by rw [had'_eq], by rw [hbc_eq]⟩
  have hle := minWeightedTwoDesignSize_le_of_isAddSidon hSne hSidon
  rw [hScard, Fintype.card_prod, Fintype.card_congr Additive.toMul, hcardH, hcardF] at hle
  calc minWeightedTwoDesignSize d
      ≤ d * (k * d + 1) + d := hle
    _ = k * d ^ 2 + 2 * d := by ring

end RoyScottBound

/-! ### 2. Carathéodory Bound -/

noncomputable section CaratheodoryBound

private abbrev SymIdx (d : ℕ) : Type :=
  { p : Fin d × Fin d // p.1 ≤ p.2 }

private lemma card_symIdx (d : ℕ) : Fintype.card (SymIdx d) = (d + 1).choose 2 := by
  let e : SymIdx d ≃ Σ j : Fin d, Fin (j.1 + 1) :=
    { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨j, ⟨i.1, Nat.lt_succ_of_le hij⟩⟩
      invFun := fun ⟨j, i⟩ ↦ ⟨⟨⟨i.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.2) j.2⟩, j⟩,
        Nat.le_of_lt_succ i.2⟩
      left_inv := fun ⟨⟨i, j⟩, _⟩ ↦ rfl
      right_inv := fun ⟨j, i⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  clear e
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right, add_comm]

private def symLift {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) (p : SymIdx d) : ℂ :=
  if p.1.1 = p.1.2 then x p.1.1 * x p.1.1 else (Real.sqrt 2 : ℂ) * (x p.1.1 * x p.1.2)

private lemma sum_symLift_mul_star {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) (hx : ‖x‖ = 1) :
    (∑ p : SymIdx d, symLift x p * star (symLift x p)) = 1 := by
  let f : Fin d → ℂ := fun i ↦ x i * star (x i)
  have hf_sum : (∑ i : Fin d, f i) = 1 := by
    have hn := EuclideanSpace.norm_sq_eq x
    rw [hx, one_pow] at hn
    have hre : (∑ i : Fin d, f i) = ((∑ i : Fin d, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [f]
      rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
    rw [hre, ← hn, Complex.ofReal_one]
  let g : Fin d → Fin d → ℂ := fun i j ↦
    if i = j then f i * f j else if i < j then 2 * (f i * f j) else 0
  have hsym : (∑ p : SymIdx d, symLift x p * star (symLift x p)) =
      ∑ i : Fin d, ∑ j : Fin d, g i j := by
    have hsplit : (∑ i : Fin d, ∑ j : Fin d, g i j) =
        ∑ p : Fin d × Fin d, if p.1 ≤ p.2 then
          (if p.1 = p.2 then f p.1 * f p.2 else 2 * (f p.1 * f p.2)) else 0 := by
      rw [← Fintype.sum_prod_type' (f := g)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [g]
      by_cases hle : p.1 ≤ p.2
      · by_cases heq : p.1 = p.2
        · simp [heq]
        · have hlt : p.1 < p.2 := lt_of_le_of_ne hle heq
          simp [hle, heq, hlt]
      · have hne : p.1 ≠ p.2 := fun h ↦ hle h.le
        have hnotlt : ¬ p.1 < p.2 := fun h ↦ hle h.le
        simp [hle, hne, hnotlt]
    rw [hsplit, ← Finset.sum_filter]
    let e : SymIdx d ≃ ({p : Fin d × Fin d | p.1 ≤ p.2} : Finset (Fin d × Fin d)) :=
      { toFun := fun ⟨p, hp⟩ ↦ ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
        invFun := fun ⟨p, hp⟩ ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Finset.sum_attach (Finset.filter (fun p : Fin d × Fin d ↦ p.1 ≤ p.2) Finset.univ)]
    refine Fintype.sum_equiv e _ _ fun p ↦ ?_
    have h2 : (Real.sqrt 2 : ℂ) * star (Real.sqrt 2 : ℂ) = 2 := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num)]
      norm_num
    change symLift x p * star (symLift x p) =
      if p.1.1 = p.1.2 then f p.1.1 * f p.1.2 else 2 * (f p.1.1 * f p.1.2)
    by_cases heq : p.1.1 = p.1.2
    · simp only [symLift, heq, ↓reduceIte, star_mul', f]
      ring
    · simp only [symLift, heq, ↓reduceIte, f]
      calc (Real.sqrt 2 : ℂ) * (x p.1.1 * x p.1.2) *
              star ((Real.sqrt 2 : ℂ) * (x p.1.1 * x p.1.2))
          = ((Real.sqrt 2 : ℂ) * star (Real.sqrt 2 : ℂ)) *
              (x p.1.1 * star (x p.1.1) * (x p.1.2 * star (x p.1.2))) := by
              rw [star_mul', star_mul']
              ring
        _ = 2 * (x p.1.1 * star (x p.1.1) * (x p.1.2 * star (x p.1.2))) := by rw [h2]
  have htwo : 2 * (∑ i : Fin d, ∑ j : Fin d, g i j) = 2 := by
    have hswap : (∑ i : Fin d, ∑ j : Fin d, g i j) + (∑ i : Fin d, ∑ j : Fin d, g j i) =
        ∑ i : Fin d, ∑ j : Fin d, (g i j + g j i) := by
      simp_rw [Finset.sum_add_distrib]
    have hcomm : (∑ i : Fin d, ∑ j : Fin d, g j i) = ∑ i : Fin d, ∑ j : Fin d, g i j :=
      Finset.sum_comm
    have hpair : ∀ i j : Fin d, g i j + g j i = 2 * (f i * f j) := fun i j ↦ by
      dsimp only [g]
      rcases lt_trichotomy i j with hij | rfl | hij
      · have hij' : i ≠ j := hij.ne
        have hji' : j ≠ i := hij.ne'
        have hnot : ¬ j < i := hij.asymm
        simp [hij, hij', hji', hnot]
      · simp; ring
      · have hij' : i ≠ j := hij.ne'
        have hji' : j ≠ i := hij.ne
        have hnot : ¬ i < j := hij.asymm
        simp [hij, hij', hji', hnot, mul_comm (f j) (f i)]
    calc 2 * (∑ i : Fin d, ∑ j : Fin d, g i j)
        = (∑ i : Fin d, ∑ j : Fin d, g i j) + (∑ i : Fin d, ∑ j : Fin d, g j i) := by
            rw [hcomm, two_mul]
      _ = ∑ i : Fin d, ∑ j : Fin d, (g i j + g j i) := hswap
      _ = ∑ i : Fin d, ∑ j : Fin d, 2 * (f i * f j) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpair i j
      _ = 2 * ((∑ i : Fin d, f i) * (∑ j : Fin d, f j)) := by
            calc ∑ i : Fin d, ∑ j : Fin d, 2 * (f i * f j)
                = ∑ i : Fin d, 2 * (f i * ∑ j : Fin d, f j) := by
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
              _ = 2 * ∑ i : Fin d, f i * ∑ j : Fin d, f j := by rw [Finset.mul_sum]
              _ = 2 * ((∑ i : Fin d, f i) * (∑ j : Fin d, f j)) := by rw [Finset.sum_mul]
      _ = 2 := by rw [hf_sum, mul_one, mul_one]
  rw [hsym]
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (htwo.trans (mul_one 2).symm)

private def symLiftMat {d m : ℕ} (e : SymIdx d ≃ Fin m) (x : EuclideanSpace ℂ (Fin d)) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.vecMulVec (symLift x ∘ e.symm) (star (symLift x ∘ e.symm))

private lemma symLiftMat_posSemidef {d m : ℕ} (e : SymIdx d ≃ Fin m)
    (x : EuclideanSpace ℂ (Fin d)) :
    (symLiftMat e x).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

private lemma symLiftMat_trace {d m : ℕ} (e : SymIdx d ≃ Fin m)
    (x : EuclideanSpace ℂ (Fin d)) (hx : ‖x‖ = 1) :
    (symLiftMat e x).trace = 1 := by
  rw [Matrix.trace]
  simp only [Matrix.diag, symLiftMat, Matrix.vecMulVec_apply, Pi.star_apply, Function.comp_apply]
  rw [e.symm.sum_comp (fun p ↦ symLift x p * star (symLift x p))]
  exact sum_symLift_mul_star x hx

private lemma sum_symLiftMat_eq_one_of_isWeightedTwoDesign {d m n : ℕ} (e : SymIdx d ≃ Fin m)
    {x : Fin n → EuclideanSpace ℂ (Fin d)} {w : Fin n → ℝ} (hxw : IsWeightedTwoDesign d n x w) :
    (∑ k : Fin n, (w k : ℂ) • symLiftMat e (x k)) = (1 : Matrix (Fin m) (Fin m) ℂ) := by
  rw [isWeightedTwoDesign_iff, isWeightedTwoDesignOn_iff_matrix_entries] at hxw
  ext a b
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, symLiftMat, Matrix.vecMulVec_apply, Pi.star_apply,
    Function.comp_apply]
  set p := e.symm a
  set q := e.symm b
  have hpq : a = b ↔ p = q := by
    simp [p, q]
  simp only [hpq]
  have hsqrt2 : (Real.sqrt 2 : ℂ) * star (Real.sqrt 2 : ℂ) = 2 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h2d := hxw.2.2 p.1.1 p.1.2 q.1.1 q.1.2
  by_cases hp : p.1.1 = p.1.2 <;> by_cases hq : q.1.1 = q.1.2
  · simp only [symLift, ite_eq_left hp, ite_eq_left hq]
    have h2d' : (∑ k : Fin n, (w k : ℂ) * ((x k p.1.1 * x k p.1.1) *
        star (x k q.1.1 * x k q.1.1))) =
        (1 / 2 : ℂ) * ((if p.1.1 = q.1.1 ∧ p.1.2 = q.1.2 then (1 : ℂ) else 0) +
          (if p.1.1 = q.1.2 ∧ p.1.2 = q.1.1 then (1 : ℂ) else 0)) := by
      have h0 : (∑ k : Fin n, (w k : ℂ) * (x k p.1.1 * x k p.1.1) *
          star (x k q.1.1 * x k q.1.1)) =
          (1 / 2 : ℂ) * ((if p.1.1 = q.1.1 ∧ p.1.2 = q.1.2 then (1 : ℂ) else 0) +
            (if p.1.1 = q.1.2 ∧ p.1.2 = q.1.1 then (1 : ℂ) else 0)) := by
        simpa [hp, hq] using h2d
      simpa [mul_assoc] using h0
    rw [h2d']
    by_cases hpq' : p = q
    · rw [hpq']
      rw [ite_eq_left (⟨rfl, rfl⟩ : q.1.1 = q.1.1 ∧ q.1.2 = q.1.2),
        ite_eq_left (⟨hq, hq.symm⟩ : q.1.1 = q.1.2 ∧ q.1.2 = q.1.1),
        ite_eq_left (rfl : q = q)]
      norm_num
    · have hp1 : p.1.1 ≠ q.1.1 := fun h ↦
        hpq' (Subtype.ext (Prod.ext h (hp.symm.trans (h.trans hq))))
      have hnot1 : ¬ (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun ⟨h1, _⟩ ↦ hp1 h1
      have hnot2 : ¬ (p.1.1 = q.1.2 ∧ p.1.2 = q.1.1) := fun ⟨h1, _⟩ ↦ hp1 (h1.trans hq.symm)
      rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hpq']
      norm_num
  · have hpq' : p ≠ q := fun h ↦ hq (h ▸ hp)
    have hnot1 : ¬ (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun ⟨h1, h2⟩ ↦
      hq (h1.symm.trans (hp.trans h2))
    have hnot2 : ¬ (p.1.1 = q.1.2 ∧ p.1.2 = q.1.1) := fun ⟨h1, h2⟩ ↦
      hq (h2.symm.trans (hp.symm.trans h1))
    simp only [symLift, ite_eq_left hp, ite_eq_right hq]
    have h2d' : (∑ k : Fin n, (w k : ℂ) * (x k p.1.1 * x k p.1.1) *
        star (x k q.1.1 * x k q.1.2)) = 0 := by
      have h0 : (∑ k : Fin n, (w k : ℂ) * (x k p.1.1 * x k p.1.2) *
          star (x k q.1.1 * x k q.1.2)) = 0 := by
        simpa [hnot1, hnot2] using h2d
      simpa [← hp] using h0
    have hrew : (∑ k : Fin n, (w k : ℂ) * ((x k p.1.1 * x k p.1.1) *
        star ((Real.sqrt 2 : ℂ) * (x k q.1.1 * x k q.1.2)))) =
        star (Real.sqrt 2 : ℂ) * ∑ k : Fin n, (w k : ℂ) * (x k p.1.1 * x k p.1.1) *
          star (x k q.1.1 * x k q.1.2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_mul']
      ring
    rw [hrew, h2d', mul_zero, ite_eq_right hpq']
  · have hpq' : p ≠ q := fun h ↦ hp (h ▸ hq)
    have hnot1 : ¬ (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun ⟨h1, h2⟩ ↦
      hp (h1.trans (hq.trans h2.symm))
    have hnot2 : ¬ (p.1.1 = q.1.2 ∧ p.1.2 = q.1.1) := fun ⟨h1, h2⟩ ↦
      hp (h1.trans (hq.symm.trans h2.symm))
    simp only [symLift, ite_eq_right hp, ite_eq_left hq]
    have h2d' : (∑ k : Fin n, (w k : ℂ) * (x k p.1.1 * x k p.1.2) *
        star (x k q.1.1 * x k q.1.1)) = 0 := by
      have h0 : (∑ k : Fin n, (w k : ℂ) * (x k p.1.1 * x k p.1.2) *
          star (x k q.1.1 * x k q.1.2)) = 0 := by
        simpa [hnot1, hnot2] using h2d
      simpa [← hq] using h0
    have hrew : (∑ k : Fin n, (w k : ℂ) * (((Real.sqrt 2 : ℂ) * (x k p.1.1 * x k p.1.2)) *
        star (x k q.1.1 * x k q.1.1))) =
        (Real.sqrt 2 : ℂ) * ∑ k : Fin n, (w k : ℂ) * (x k p.1.1 * x k p.1.2) *
          star (x k q.1.1 * x k q.1.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew, h2d', mul_zero, ite_eq_right hpq']
  · simp only [symLift, ite_eq_right hp, ite_eq_right hq]
    have hrew : (∑ k : Fin n, (w k : ℂ) * (((Real.sqrt 2 : ℂ) * (x k p.1.1 * x k p.1.2)) *
        star ((Real.sqrt 2 : ℂ) * (x k q.1.1 * x k q.1.2)))) =
        ((Real.sqrt 2 : ℂ) * star (Real.sqrt 2 : ℂ)) *
          ∑ k : Fin n, (w k : ℂ) * (x k p.1.1 * x k p.1.2) * star (x k q.1.1 * x k q.1.2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [star_mul']; ring
    rw [hrew, hsqrt2, h2d]
    have hplt : p.1.1 < p.1.2 := lt_of_le_of_ne p.2 hp
    have hqlt : q.1.1 < q.1.2 := lt_of_le_of_ne q.2 hq
    have hno_cross : ¬ (p.1.1 = q.1.2 ∧ p.1.2 = q.1.1) := fun ⟨h1, h2⟩ ↦ by
      rw [h1, h2] at hplt
      exact lt_irrefl _ (hplt.trans hqlt)
    by_cases hpq' : p = q
    · rw [hpq']
      have hnot : ¬ (q.1.1 = q.1.2 ∧ q.1.2 = q.1.1) := fun ⟨h1, _⟩ ↦ hq h1
      rw [ite_eq_left (⟨rfl, rfl⟩ : q.1.1 = q.1.1 ∧ q.1.2 = q.1.2),
        ite_eq_right hnot, ite_eq_left (rfl : q = q)]
      norm_num
    · have hnot1 : ¬ (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun ⟨h1, h2⟩ ↦
        hpq' (Subtype.ext (Prod.ext h1 h2))
      rw [ite_eq_right hnot1, ite_eq_right hno_cross, ite_eq_right hpq']
      norm_num

private lemma isWeightedTwoDesignOn_of_sum_symLiftMat {d m : ℕ} {ι : Type*} [Fintype ι]
    (e : SymIdx d ≃ Fin m) {x : ι → EuclideanSpace ℂ (Fin d)} {w : ι → ℝ}
    (hx : ∀ i, ‖x i‖ = 1) (hw : ∀ i, 0 ≤ w i)
    (hsum : (∑ i : ι, (w i : ℂ) • symLiftMat e (x i)) = (1 : Matrix (Fin m) (Fin m) ℂ)) :
    IsWeightedTwoDesignOn (Fin d) ι x w := by
  rw [isWeightedTwoDesignOn_iff_matrix_entries]
  refine ⟨hx, hw, fun s s' t t' ↦ ?_⟩
  let p : SymIdx d := if h : s ≤ s' then ⟨(s, s'), h⟩ else ⟨(s', s), le_of_not_ge h⟩
  let q : SymIdx d := if h : t ≤ t' then ⟨(t, t'), h⟩ else ⟨(t', t), le_of_not_ge h⟩
  have hx_p : ∀ i : ι, x i p.1.1 * x i p.1.2 = x i s * x i s' := fun i ↦ by
    dsimp only [p]
    split_ifs
    · rfl
    · ring
  have hx_q : ∀ i : ι, x i q.1.1 * x i q.1.2 = x i t * x i t' := fun i ↦ by
    dsimp only [q]
    split_ifs
    · rfl
    · ring
  have hp_eq : p.1.1 = p.1.2 ↔ s = s' := by
    dsimp only [p]
    split_ifs <;> simp [eq_comm]
  have hq_eq : q.1.1 = q.1.2 ↔ t = t' := by
    dsimp only [q]
    split_ifs <;> simp [eq_comm]
  have hsym_p : ∀ i : ι, symLift (x i) p =
      if s = s' then x i s * x i s' else (Real.sqrt 2 : ℂ) * (x i s * x i s') := fun i ↦ by
    by_cases hss' : s = s'
    · have hp12 : p.1.1 = p.1.2 := hp_eq.mpr hss'
      simp only [symLift, ite_eq_left hp12, ite_eq_left hss']
      have hi := hx_p i
      rw [← hp12] at hi
      exact hi
    · have hp12 : p.1.1 ≠ p.1.2 := fun h ↦ hss' (hp_eq.mp h)
      simp only [symLift, ite_eq_right hp12, ite_eq_right hss', hx_p i]
  have hsym_q : ∀ i : ι, symLift (x i) q =
      if t = t' then x i t * x i t' else (Real.sqrt 2 : ℂ) * (x i t * x i t') := fun i ↦ by
    by_cases htt' : t = t'
    · have hq12 : q.1.1 = q.1.2 := hq_eq.mpr htt'
      simp only [symLift, ite_eq_left hq12, ite_eq_left htt']
      have hi := hx_q i
      rw [← hq12] at hi
      exact hi
    · have hq12 : q.1.1 ≠ q.1.2 := fun h ↦ htt' (hq_eq.mp h)
      simp only [symLift, ite_eq_right hq12, ite_eq_right htt', hx_q i]
  have hpq_iff : p = q ↔ (s = t ∧ s' = t') ∨ (s = t' ∧ s' = t) := by
    dsimp only [p, q]
    split_ifs with hs ht <;> simp only [Subtype.ext_iff, Prod.mk.injEq, Fin.ext_iff] <;> omega
  have hmat := congrFun (congrFun hsum (e p)) (e q)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, symLiftMat, Matrix.vecMulVec_apply,
    Pi.star_apply, Function.comp_apply, Equiv.symm_apply_apply, Matrix.one_apply,
    e.apply_eq_iff_eq, hsym_p, hsym_q, hpq_iff] at hmat
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqrt2 : (Real.sqrt 2 : ℂ) * star (Real.sqrt 2 : ℂ) = 2 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  by_cases hss' : s = s' <;> by_cases htt' : t = t'
  · simp only [ite_eq_left hss', ite_eq_left htt'] at hmat
    have hsum_eq : (∑ i : ι, (w i : ℂ) * (x i s * x i s') * star (x i t * x i t')) =
        if (s = t ∧ s' = t') ∨ (s = t' ∧ s' = t) then (1 : ℂ) else 0 := by
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hmat
      ring
    rw [hsum_eq]
    subst hss' htt'
    by_cases hst : s = t <;> simp [hst]; norm_num
  · have hnot1 : ¬ (s = t ∧ s' = t') := fun ⟨h1, h2⟩ ↦ htt' (h1.symm.trans (hss'.trans h2))
    have hnot2 : ¬ (s = t' ∧ s' = t) := fun ⟨h1, h2⟩ ↦ htt' (h2.symm.trans (hss'.symm.trans h1))
    simp only [ite_eq_left hss', ite_eq_right htt', ite_eq_right (not_or.mpr ⟨hnot1, hnot2⟩)]
      at hmat
    have hmul : star (Real.sqrt 2 : ℂ) *
        (∑ i : ι, (w i : ℂ) * (x i s * x i s') * star (x i t * x i t')) = 0 := by
      calc star (Real.sqrt 2 : ℂ) *
              ∑ i : ι, (w i : ℂ) * (x i s * x i s') * star (x i t * x i t')
          = ∑ i : ι, (w i : ℂ) * ((x i s * x i s') *
              star ((Real.sqrt 2 : ℂ) * (x i t * x i t'))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [star_mul']
              ring
        _ = 0 := hmat
    have hzero : (∑ i : ι, (w i : ℂ) * (x i s * x i s') * star (x i t * x i t')) = 0 :=
      mul_left_cancel₀ (star_ne_zero.mpr hsqrt2_ne) (hmul.trans (mul_zero _).symm)
    rw [hzero, ite_eq_right hnot1, ite_eq_right hnot2]
    norm_num
  · have hnot1 : ¬ (s = t ∧ s' = t') := fun ⟨h1, h2⟩ ↦ hss' (h1.trans (htt'.trans h2.symm))
    have hnot2 : ¬ (s = t' ∧ s' = t) := fun ⟨h1, h2⟩ ↦ hss' (h1.trans (htt'.symm.trans h2.symm))
    simp only [ite_eq_right hss', ite_eq_left htt', ite_eq_right (not_or.mpr ⟨hnot1, hnot2⟩)]
      at hmat
    have hmul : (Real.sqrt 2 : ℂ) *
        (∑ i : ι, (w i : ℂ) * (x i s * x i s') * star (x i t * x i t')) = 0 := by
      calc (Real.sqrt 2 : ℂ) *
              ∑ i : ι, (w i : ℂ) * (x i s * x i s') * star (x i t * x i t')
          = ∑ i : ι, (w i : ℂ) * (((Real.sqrt 2 : ℂ) * (x i s * x i s')) *
              star (x i t * x i t')) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := hmat
    have hzero : (∑ i : ι, (w i : ℂ) * (x i s * x i s') * star (x i t * x i t')) = 0 :=
      mul_left_cancel₀ hsqrt2_ne (hmul.trans (mul_zero _).symm)
    rw [hzero, ite_eq_right hnot1, ite_eq_right hnot2]
    norm_num
  · simp only [ite_eq_right hss', ite_eq_right htt'] at hmat
    have hmul : (2 : ℂ) *
        (∑ i : ι, (w i : ℂ) * (x i s * x i s') * star (x i t * x i t')) =
        if (s = t ∧ s' = t') ∨ (s = t' ∧ s' = t) then (1 : ℂ) else 0 := by
      calc (2 : ℂ) *
              ∑ i : ι, (w i : ℂ) * (x i s * x i s') * star (x i t * x i t')
          = ((Real.sqrt 2 : ℂ) * star (Real.sqrt 2 : ℂ)) *
              ∑ i : ι, (w i : ℂ) * (x i s * x i s') * star (x i t * x i t') := by
              rw [hsqrt2]
        _ = ∑ i : ι, (w i : ℂ) * (((Real.sqrt 2 : ℂ) * (x i s * x i s')) *
              star ((Real.sqrt 2 : ℂ) * (x i t * x i t'))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [star_mul']
              ring
        _ = if (s = t ∧ s' = t') ∨ (s = t' ∧ s' = t) then (1 : ℂ) else 0 := hmat
    have hsum_eq : (∑ i : ι, (w i : ℂ) * (x i s * x i s') * star (x i t * x i t')) =
        (1 / 2 : ℂ) * (if (s = t ∧ s' = t') ∨ (s = t' ∧ s' = t) then (1 : ℂ) else 0) := by
      apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
      rw [hmul]
      ring
    rw [hsum_eq]
    by_cases h1 : s = t ∧ s' = t' <;> by_cases h2 : s = t' ∧ s' = t
    · exfalso; exact hss' (h1.1.trans h2.2.symm)
    · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2, add_zero]
    · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, zero_add]
    · rw [ite_eq_right (not_or.mpr ⟨h1, h2⟩), ite_eq_right h1, ite_eq_right h2, add_zero,
        mul_zero]

private abbrev HermCoordTarget (m : ℕ) : Type :=
  ({i : Fin m // i.1 + 1 < m} → ℝ) × ({q : Fin m × Fin m // q.1 < q.2} → ℂ)

private def tracelessHermCoords (m : ℕ) :
    Matrix (Fin m) (Fin m) ℂ →ₗ[ℝ] HermCoordTarget m where
  toFun A := (fun i ↦ (A i.1 i.1).re, fun q ↦ A q.1.1 q.1.2)
  map_add' A B := by
    refine Prod.ext ?_ ?_ <;> ext _ <;> simp
  map_smul' r A := by
    refine Prod.ext ?_ ?_ <;> ext _ <;> simp [Complex.real_smul]

private lemma finrank_hermCoordTarget_add_one {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank ℝ (HermCoordTarget m) + 1 = m ^ 2 := by
  have hcard1 : Fintype.card {i : Fin m // i.1 + 1 < m} = m - 1 := by
    let e : {i : Fin m // i.1 + 1 < m} ≃ Fin (m - 1) :=
      { toFun := fun i ↦ ⟨i.1.1, by omega⟩
        invFun := fun j ↦
          have hj := j.2
          ⟨⟨j.1, by omega⟩, by change j.1 + 1 < m; omega⟩
        left_inv := fun ⟨i, _⟩ ↦ rfl
        right_inv := fun ⟨j, _⟩ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hcard2 : 2 * Fintype.card {q : Fin m × Fin m // q.1 < q.2} = m * (m - 1) := by
    let eSwap : {q : Fin m × Fin m // q.2 < q.1} ≃ {q : Fin m × Fin m // q.1 < q.2} :=
      { toFun := fun ⟨⟨a, b⟩, hab⟩ ↦ ⟨⟨b, a⟩, hab⟩
        invFun := fun ⟨⟨a, b⟩, hab⟩ ↦ ⟨⟨b, a⟩, hab⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    let eSplit : {q : Fin m × Fin m // q.1 ≠ q.2} ≃
        {q : Fin m × Fin m // q.1 < q.2} ⊕ {q : Fin m × Fin m // q.2 < q.1} :=
      { toFun := fun ⟨q, hne⟩ ↦
          if hlt : q.1 < q.2 then Sum.inl ⟨q, hlt⟩
          else Sum.inr ⟨q, lt_of_le_of_ne (le_of_not_gt hlt) hne.symm⟩
        invFun := fun s ↦ match s with
          | Sum.inl ⟨q, hlt⟩ => ⟨q, hlt.ne⟩
          | Sum.inr ⟨q, hgt⟩ => ⟨q, hgt.ne'⟩
        left_inv := fun ⟨q, hne⟩ ↦ by
          by_cases hlt : q.1 < q.2 <;> simp [hlt]
        right_inv := fun s ↦ by
          rcases s with ⟨q, hlt⟩ | ⟨q, hgt⟩
          · simp [hlt]
          · simp [hgt.asymm] }
    let eAll : (Fin m × Fin m) ≃ Fin m ⊕ {q : Fin m × Fin m // q.1 ≠ q.2} :=
      { toFun := fun q ↦
          if heq : q.1 = q.2 then Sum.inl q.1 else Sum.inr ⟨q, heq⟩
        invFun := fun s ↦ match s with
          | Sum.inl i => (i, i)
          | Sum.inr ⟨q, _⟩ => q
        left_inv := fun ⟨a, b⟩ ↦ by
          by_cases hab : a = b <;> simp [hab]
        right_inv := fun s ↦ by
          rcases s with i | ⟨q, hne⟩
          · simp
          · simp [hne] }
    have hneq : Fintype.card {q : Fin m × Fin m // q.1 ≠ q.2} =
        2 * Fintype.card {q : Fin m × Fin m // q.1 < q.2} := by
      rw [Fintype.card_congr eSplit, Fintype.card_sum, Fintype.card_congr eSwap, two_mul]
    have hall : m * m = m + Fintype.card {q : Fin m × Fin m // q.1 ≠ q.2} := by
      calc m * m = Fintype.card (Fin m × Fin m) := by simp
        _ = m + Fintype.card {q : Fin m × Fin m // q.1 ≠ q.2} := by
            rw [Fintype.card_congr eAll, Fintype.card_sum, Fintype.card_fin]
    rw [← hneq]
    have hsub : m * m - m = m * (m - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  dsimp only [HermCoordTarget]
  rw [Module.finrank_prod, Module.finrank_pi (R := ℝ),
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Complex.finrank_real_complex, hcard1, mul_comm _ 2, hcard2]
  calc (m - 1) + m * (m - 1) + 1
      = (m + 1) * (m - 1) + 1 := by ring
    _ = m ^ 2 := by
        zify [hm]
        ring

private lemma eq_of_tracelessHermCoords_eq {m : ℕ} (hm : 1 ≤ m)
    {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (htr : A.trace = B.trace)
    (hcoords : tracelessHermCoords m A = tracelessHermCoords m B) :
    A = B := by
  have hdiag_im : ∀ {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian) (i : Fin m),
      (M i i).im = 0 := fun hM i ↦ by
    have h := congrFun (congrFun hM.eq i) i
    have him := congrArg Complex.im h
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at him
    linarith
  have hlt_eq : ∀ i j : Fin m, i < j → A i j = B i j := fun i j hij ↦
    congrFun (congrArg Prod.snd hcoords) ⟨(i, j), hij⟩
  have hdiag_lt : ∀ i : Fin m, i.1 + 1 < m → A i i = B i i := fun i hi ↦ by
    have hre : (A i i).re = (B i i).re := congrFun (congrArg Prod.fst hcoords) ⟨i, hi⟩
    exact Complex.ext hre ((hdiag_im hA i).trans (hdiag_im hB i).symm)
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt_eq i j hij
  · by_cases hi : i.1 + 1 < m
    · exact hdiag_lt i hi
    · have him1 : i.1 = m - 1 := by omega
      have hA_tr : A.trace = A i i + ∑ k ∈ Finset.univ.erase i, A k k := by
        rw [Matrix.trace]
        dsimp only [Matrix.diag]
        exact (Finset.add_sum_erase Finset.univ (fun k ↦ A k k) (Finset.mem_univ i)).symm
      have hB_tr : B.trace = B i i + ∑ k ∈ Finset.univ.erase i, B k k := by
        rw [Matrix.trace]
        dsimp only [Matrix.diag]
        exact (Finset.add_sum_erase Finset.univ (fun k ↦ B k k) (Finset.mem_univ i)).symm
      have hsum_eq : (∑ k ∈ Finset.univ.erase i, A k k) =
          ∑ k ∈ Finset.univ.erase i, B k k := by
        refine Finset.sum_congr rfl fun k hk ↦ hdiag_lt k ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hval_ne : k.1 ≠ i.1 := fun h ↦ hki (Fin.ext h)
        omega
      rw [hA_tr, hB_tr, hsum_eq] at htr
      exact add_right_cancel htr
  · have hAji : A i j = star (A j i) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA.eq i) j).symm
    have hBji : B i j = star (B j i) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hB.eq i) j).symm
    rw [hAji, hBji, hlt_eq j i hji]

/-- Iverson--King--Mixon Carathéodory bound: for every `1 ≤ d`,
`n(d) ≤ ((d + 1).choose 2) ^ 2`. -/
theorem minWeightedTwoDesignSize_le_choose_sq {d : ℕ} (hd : 1 ≤ d) :
    minWeightedTwoDesignSize d ≤ ((d + 1).choose 2) ^ 2 := by
  classical
  obtain ⟨n, x, w, hxw⟩ := exists_isWeightedTwoDesign_of_pos hd
  have hx_norm : ∀ k : Fin n, ‖x k‖ = 1 :=
    (isWeightedTwoDesignOn_iff.mp (isWeightedTwoDesign_iff.mp hxw)).1
  let m : ℕ := Fintype.card (SymIdx d)
  let e : SymIdx d ≃ Fin m := Fintype.equivFin (SymIdx d)
  have hm_eq : m = (d + 1).choose 2 := card_symIdx d
  have hm_pos : 1 ≤ m := by
    rw [hm_eq]
    calc 1 = Nat.choose 2 2 := by decide
      _ ≤ (d + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_c_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_sym := sum_symLiftMat_eq_one_of_isWeightedTwoDesign e hxw
  have hsum_w : (∑ k : Fin n, w k) = (m : ℝ) := by
    have htr := congrArg Matrix.trace hsum_sym
    rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at htr
    have htr' : ((∑ k : Fin n, w k : ℝ) : ℂ) = (m : ℂ) := by
      rw [Complex.ofReal_sum]
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans htr
      rw [Matrix.trace_smul, smul_eq_mul, symLiftMat_trace e (x k) (hx_norm k), mul_one]
    exact Complex.ofReal_injective htr'
  let u₀ : Fin n → ℝ := fun k ↦ w k / (m : ℝ)
  have hu₀_nonneg : ∀ k : Fin n, 0 ≤ u₀ k := fun k ↦ by
    have hw_nn : 0 ≤ w k := (isWeightedTwoDesignOn_iff.mp (isWeightedTwoDesign_iff.mp hxw)).2.1 k
    dsimp only [u₀]
    positivity
  have hu₀_sum : ∑ k : Fin n, u₀ k = 1 := by
    simp_rw [u₀, ← Finset.sum_div, hsum_w, div_self hm_ne]
  let P : Matrix (Fin m) (Fin m) ℂ := ((m : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin m) (Fin m) ℂ)
  have hreal_smul : ∀ (r : ℝ) (M : Matrix (Fin m) (Fin m) ℂ),
      r • M = ((r : ℝ) : ℂ) • M := fun r M ↦ by
    ext a b
    simp [Complex.real_smul]
  have hP_sum : (∑ k : Fin n, u₀ k • symLiftMat e (x k)) = P := by
    calc ∑ k : Fin n, u₀ k • symLiftMat e (x k)
        = ∑ k : Fin n, ((u₀ k : ℝ) : ℂ) • symLiftMat e (x k) := by
            refine Finset.sum_congr rfl fun k _ ↦ hreal_smul _ _
      _ = ((m : ℂ)⁻¹) • ∑ k : Fin n, (w k : ℂ) • symLiftMat e (x k) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [smul_smul]
            congr 1
            dsimp only [u₀]
            push_cast
            ring
      _ = P := by
            rw [hsum_sym]
            symm
            simpa [P] using hreal_smul (m : ℝ)⁻¹ (1 : Matrix (Fin m) (Fin m) ℂ)
  have hconv : tracelessHermCoords m P ∈
      convexHull ℝ (Set.range fun k : Fin n ↦ tracelessHermCoords m (symLiftMat e (x k))) := by
    refine mem_convexHull_of_exists_fintype u₀
      (fun k ↦ tracelessHermCoords m (symLiftMat e (x k))) hu₀_nonneg hu₀_sum
      (fun k ↦ ⟨k, rfl⟩) ?_
    simp_rw [← map_smul (tracelessHermCoords m)]
    rw [← map_sum (tracelessHermCoords m), hP_sum]
  obtain ⟨ι, hιfin, z, u, hz_range, hz_aff, hu_pos, hu_sum, hz_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hconv
  have hz_mem : ∀ i : ι, ∃ k : Fin n,
      tracelessHermCoords m (symLiftMat e (x k)) = z i := fun i ↦ hz_range ⟨i, rfl⟩
  choose idx hidx using hz_mem
  let M : Matrix (Fin m) (Fin m) ℂ := ∑ i : ι, u i • symLiftMat e (x (idx i))
  have hM_herm : M.IsHermitian := by
    have hpsd : M.PosSemidef := by
      dsimp only [M]
      have hrewrite : (∑ i : ι, u i • symLiftMat e (x (idx i))) =
          ∑ i : ι, ((u i : ℝ) : ℂ) • symLiftMat e (x (idx i)) :=
        Finset.sum_congr rfl fun i _ ↦ hreal_smul _ _
      rw [hrewrite]
      exact Matrix.posSemidef_sum Finset.univ fun i _ ↦
        (symLiftMat_posSemidef e _).smul (Complex.nonneg_iff.mpr ⟨(hu_pos i).le, rfl⟩)
    exact hpsd.isHermitian
  have hP_herm : P.IsHermitian := by
    have hpsd : P.PosSemidef := by
      dsimp only [P]
      rw [hreal_smul]
      exact Matrix.PosSemidef.one.smul
        (Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr (Nat.cast_nonneg m), rfl⟩)
    exact hpsd.isHermitian
  have hM_tr : M.trace = 1 := by
    dsimp only [M]
    have hrewrite : (∑ i : ι, u i • symLiftMat e (x (idx i))) =
        ∑ i : ι, ((u i : ℝ) : ℂ) • symLiftMat e (x (idx i)) :=
      Finset.sum_congr rfl fun i _ ↦ hreal_smul _ _
    rw [hrewrite, Matrix.trace_sum]
    have h1 : (∑ i : ι, (((u i : ℝ) : ℂ) • symLiftMat e (x (idx i))).trace) =
        ∑ i : ι, (u i : ℂ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.trace_smul, smul_eq_mul, symLiftMat_trace e _ (hx_norm _), mul_one]
    rw [h1, ← Complex.ofReal_sum, hu_sum, Complex.ofReal_one]
  have hP_tr : P.trace = 1 := by
    dsimp only [P]
    rw [hreal_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin]
    push_cast
    exact inv_mul_cancel₀ hm_c_ne
  have hM_coords : tracelessHermCoords m M = tracelessHermCoords m P := by
    dsimp only [M]
    rw [map_sum]
    have hterms : (∑ i : ι, (tracelessHermCoords m) (u i • symLiftMat e (x (idx i)))) =
        ∑ i : ι, u i • z i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hidx i]
    rw [hterms, hz_eq]
  have hM_eq_P : M = P :=
    eq_of_tracelessHermCoords_eq hm_pos hM_herm hP_herm (hM_tr.trans hP_tr.symm) hM_coords
  let x' : ι → EuclideanSpace ℂ (Fin d) := fun i ↦ x (idx i)
  let w' : ι → ℝ := fun i ↦ (m : ℝ) * u i
  have hw'_nonneg : ∀ i : ι, 0 ≤ w' i := fun i ↦ by
    have : 0 < u i := hu_pos i
    dsimp only [w']
    positivity
  have hsum' : (∑ i : ι, (w' i : ℂ) • symLiftMat e (x' i)) = (1 : Matrix (Fin m) (Fin m) ℂ) := by
    have hscaled := congrArg (fun A : Matrix (Fin m) (Fin m) ℂ ↦ (m : ℂ) • A) hM_eq_P
    have hLHS : (m : ℂ) • M = ∑ i : ι, (w' i : ℂ) • symLiftMat e (x' i) := by
      dsimp only [M]
      have hrewrite : (∑ i : ι, u i • symLiftMat e (x (idx i))) =
          ∑ i : ι, ((u i : ℝ) : ℂ) • symLiftMat e (x (idx i)) :=
        Finset.sum_congr rfl fun i _ ↦ hreal_smul _ _
      rw [hrewrite, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
      congr 1
      dsimp only [w', x']
      push_cast
      rfl
    have hRHS : (m : ℂ) • P = (1 : Matrix (Fin m) (Fin m) ℂ) := by
      dsimp only [P]
      rw [hreal_smul, smul_smul]
      push_cast
      rw [mul_inv_cancel₀ hm_c_ne, one_smul]
    exact hLHS.symm.trans (hscaled.trans hRHS)
  have hdes' := isWeightedTwoDesignOn_of_sum_symLiftMat e (fun i ↦ hx_norm (idx i)) hw'_nonneg hsum'
  have hle_card :=
    minWeightedTwoDesignSize_le_card_of_isWeightedTwoDesignOn (Fintype.card_fin d) hdes'
  have hcard_le : Fintype.card ι ≤ m ^ 2 := by
    calc Fintype.card ι
        ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 := hz_aff.card_le_finrank_succ
      _ ≤ Module.finrank ℝ (HermCoordTarget m) + 1 :=
          Nat.add_le_add_right (Submodule.finrank_le _) 1
      _ = m ^ 2 := finrank_hermCoordTarget_add_one hm_pos
  calc minWeightedTwoDesignSize d
      ≤ Fintype.card ι := hle_card
    _ ≤ m ^ 2 := hcard_le
    _ = ((d + 1).choose 2) ^ 2 := by rw [hm_eq]

end CaratheodoryBound

end Papers.arxiv_2501_14938

