module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvira Lupoian, "Modular Units on $X_{1}(
   p)$ and Quotients of the Cuspidal Group", arXiv:2502.04084 (v1),
   https://arxiv.org/abs/2502.04084. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.ModularUnits
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Papers.arxiv_2502_04084.KubertLangCosets35

import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Asymptotics

/-!
# Holomorphic Level-35 Counterexample Modular Unit (`klCounterexample`)

Construction of the holomorphic nonvanishing square-root unit `klCounterexample` of level
$\Gamma(35)$, proof of exact $\Gamma(35)$-invariance via the 192-coset coboundary check in
`KubertLangCosets35.lean`, cusp asymptotics, and `ModularForm.IsModularUnit` descent.
-/

public section

open Complex Filter Matrix
open UpperHalfPlane hiding I
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open scoped BigOperators Manifold MatrixGroups Real Topology

namespace Papers.arxiv_2502_04084.KL35

private lemma dsk_mul_inv (s : Bool) (k : Fin 3) :
    ((if s then (-1 : ZMod 35) else 1) * (16 : ZMod 35) ^ (k : ℕ)) *
      ((if s then (-1 : ZMod 35) else 1) * (11 : ZMod 35) ^ (k : ℕ)) = 1 := by
  cases s <;> fin_cases k <;> decide

private lemma sl2Action_coset_sum (γ δ : SL(2, ℤ)) :
    let m := matList35[cosetOfSL2Z γ]!
    let B : Matrix (Fin 2) (Fin 2) (ZMod 35) := !![m.1, m.2.1; m.2.2.1, m.2.2.2]
    ∑ y : Fin 2 → ZMod 35,
        (klWeight y : ℂ) * TorsionEisenstein.torsionPeriodCocycle 35 δ
          (TorsionEisenstein.sl2Action γ⁻¹ y) =
      ∑ y : Fin 2 → ZMod 35,
        (klWeight y : ℂ) * TorsionEisenstein.torsionPeriodCocycle 35 δ (B.adjugate.mulVec y) := by
  intro m B
  have hu := cosetOfSL2Z_lt γ
  obtain ⟨_, _, _, _, hdet_nat, _, _⟩ := matList35_spec hu
  have hB_det : B.det = 1 := by
    rw [Matrix.det_fin_two]
    dsimp [B]
    have hmod := congrArg (Nat.cast : ℕ → ZMod 35) hdet_nat
    have hbc : ((35 - m.2.1 : ℕ) : ZMod 35) = -(m.2.1 : ZMod 35) := by
      rw [Nat.cast_sub (matList35_spec hu).2.1.le, show ((35 : ℕ) : ZMod 35) = 0 from by decide,
        zero_sub]
    have hmul : (m.1 : ZMod 35) * (m.2.2.2 : ZMod 35) - (m.2.1 : ZMod 35) * (m.2.2.1 : ZMod 35) =
        ((m.1 * m.2.2.2 + (35 - m.2.1) * m.2.2.1 : ℕ) : ZMod 35) := by
      push_cast; rw [hbc]; ring
    rw [hmul, ← ZMod.natCast_mod]
    simpa [m, ZMod.natCast_mod] using hmod
  obtain ⟨s, k, hck, hek⟩ := coset_dbar_witness γ
  let dsk : ZMod 35 := (if s then (-1 : ZMod 35) else 1) * (16 : ZMod 35) ^ (k : ℕ)
  let dskInv : ZMod 35 := (if s then (-1 : ZMod 35) else 1) * (11 : ZMod 35) ^ (k : ℕ)
  have hd_inv : dsk * dskInv = 1 := dsk_mul_inv s k
  let D : Matrix (Fin 2) (Fin 2) (ZMod 35) := !![dskInv, 0; 0, dsk]
  have hD_det : D.det = 1 := by
    rw [Matrix.det_fin_two]; simpa [D, mul_comm] using hd_inv
  let M : Matrix (Fin 2) (Fin 2) (ZMod 35) :=
    (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod 35))
  have hM_det : M.det = 1 := by
    have hd' := congrArg (Int.castRingHom (ZMod 35)) γ.det_coe
    rw [Matrix.det_fin_two, map_one, map_sub, map_mul, map_mul] at hd'
    simpa [M, Matrix.det_fin_two] using hd'
  let DB := D * B
  have hDB_det : DB.det = 1 := by simp [DB, Matrix.det_mul, hD_det, hB_det]
  have hDB10 : DB 1 0 = M 1 0 := by
    cases s <;> simp [DB, D, B, M, m, dsk, hck]
  have hDB11 : DB 1 1 = M 1 1 := by
    cases s <;> simp [DB, D, B, M, m, dsk, hek]
  let U := M * DB.adjugate
  have hU10 : U 1 0 = 0 := by
    simp [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, hDB10, hDB11]; ring
  have hU11 : U 1 1 = 1 := by
    have h' : DB.det = DB 0 0 * DB 1 1 - DB 0 1 * DB 1 0 := Matrix.det_fin_two DB
    calc U 1 1 = M 1 0 * (-DB 0 1) + M 1 1 * DB 0 0 := by
          simp [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
      _ = DB 0 0 * DB 1 1 - DB 0 1 * DB 1 0 := by rw [hDB10, hDB11]; ring
      _ = 1 := h' ▸ hDB_det
  have hU_det : U.det = 1 := by
    simp [U, Matrix.det_mul, hM_det, Matrix.det_adjugate, hDB_det]
  have hU00 : U 0 0 = 1 := by
    have h' := Matrix.det_fin_two U
    rw [hU10, hU11, mul_one, mul_zero, sub_zero] at h'
    exact h'.symm.trans hU_det
  let t : ℕ := (U 0 1).val
  let T35 : Matrix (Fin 2) (Fin 2) (ZMod 35) := !![1, 1; 0, 1]
  have hT35_pow (n : ℕ) : T35 ^ n = !![1, (n : ZMod 35); 0, 1] := by
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, ih]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [T35, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hU_eq : U = T35 ^ t := by
    rw [hT35_pow]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hU00, hU10, hU11, t]
  have hM_eq : M = T35 ^ t * DB := by
    calc M = M * (DB.adjugate * DB) := by
          rw [Matrix.adjugate_mul, hDB_det, _root_.one_smul, mul_one]
      _ = U * DB := (Matrix.mul_assoc M DB.adjugate DB).symm
      _ = T35 ^ t * DB := by rw [hU_eq]
  have hMinv : ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod 35)) =
      M.adjugate := by
    have h1 : M * (((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map
        (Int.castRingHom (ZMod 35))) = 1 := by
      rw [← Matrix.map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ (map_zero _) (map_one _)]
    calc (((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod 35)))
        = (M.adjugate * M) * _ := by rw [Matrix.adjugate_mul, hM_det, _root_.one_smul, one_mul]
      _ = M.adjugate * (M * _) := Matrix.mul_assoc _ _ _
      _ = M.adjugate := by rw [h1, mul_one]
  have hTinv : (T35 ^ t) * ((T35.adjugate) ^ t) = 1 := by
    have hT_det : T35.det = 1 := by rw [Matrix.det_fin_two]; simp [T35]
    induction t with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc T35,
        Matrix.mul_adjugate, hT_det, _root_.one_smul, one_mul, ih]
  have hTinv' : T35.adjugate ^ t * T35 ^ t = 1 := by
    have hT_det : T35.det = 1 := by rw [Matrix.det_fin_two]; simp [T35]
    induction t with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ, Matrix.mul_assoc, ← Matrix.mul_assoc (T35.adjugate ^ n),
        ih, one_mul, Matrix.adjugate_mul, hT_det, _root_.one_smul]
  have hMadj : M.adjugate = B.adjugate * D.adjugate * (T35.adjugate ^ t) := by
    have h1 : (B.adjugate * D.adjugate * (T35.adjugate ^ t)) * M = 1 := by
      rw [hM_eq]
      calc (B.adjugate * D.adjugate * (T35.adjugate ^ t)) * (T35 ^ t * (D * B))
          = B.adjugate * D.adjugate * ((T35.adjugate ^ t * T35 ^ t) * (D * B)) := by
            simp only [Matrix.mul_assoc]
        _ = B.adjugate * ((D.adjugate * D) * B) := by
            rw [hTinv', one_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.adjugate_mul, hD_det, _root_.one_smul, one_mul, Matrix.adjugate_mul, hB_det,
              _root_.one_smul]
    calc M.adjugate = 1 * M.adjugate := (one_mul _).symm
      _ = (B.adjugate * D.adjugate * (T35.adjugate ^ t) * M) * M.adjugate := by rw [h1]
      _ = B.adjugate * D.adjugate * (T35.adjugate ^ t) * (M * M.adjugate) := by
          simp only [Matrix.mul_assoc]
      _ = B.adjugate * D.adjugate * (T35.adjugate ^ t) := by
          rw [Matrix.mul_adjugate, hM_det, _root_.one_smul, mul_one]
  have hTadj_eq (v : Fin 2 → ZMod 35) :
      T35.adjugate.mulVec v = TorsionEisenstein.sl2Action ModularGroup.T⁻¹ v := by
    rw [TorsionEisenstein.sl2Action_T_inv]
    ext i; fin_cases i <;>
      simp [T35, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        sub_eq_add_neg]
  let TEquiv : (Fin 2 → ZMod 35) ≃ (Fin 2 → ZMod 35) :=
    { toFun := (T35.adjugate ^ t).mulVec
      invFun := (T35 ^ t).mulVec
      left_inv := fun v ↦ by rw [Matrix.mulVec_mulVec, hTinv, Matrix.one_mulVec]
      right_inv := fun v ↦ by rw [Matrix.mulVec_mulVec, hTinv', Matrix.one_mulVec] }
  have hkl_T (n : ℕ) (v : Fin 2 → ZMod 35) :
      klWeight ((T35.adjugate ^ n).mulVec v) = klWeight v := by
    induction n generalizing v with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, ih, hTadj_eq, klWeight_T_inv]
  have hD_adj_eq (v : Fin 2 → ZMod 35) :
      D.adjugate.mulVec v = (if s then (-1 : ZMod 35) else 1) •
        (![(16 : ZMod 35) ^ (k : ℕ) * v 0, (11 : ZMod 35) ^ (k : ℕ) * v 1]) := by
    ext i; fin_cases i <;>
      simp [D, dsk, dskInv, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hk_mul_inv : (11 : ZMod 35) ^ (k : ℕ) * (16 : ZMod 35) ^ (k : ℕ) = 1 := by
    fin_cases k <;> decide
  have hk_inv_mul : (16 : ZMod 35) ^ (k : ℕ) * (11 : ZMod 35) ^ (k : ℕ) = 1 := by
    fin_cases k <;> decide
  let DkEquiv : (Fin 2 → ZMod 35) ≃ (Fin 2 → ZMod 35) :=
    { toFun := fun v ↦ ![(16 : ZMod 35) ^ (k : ℕ) * v 0, (11 : ZMod 35) ^ (k : ℕ) * v 1]
      invFun := fun v ↦ ![(11 : ZMod 35) ^ (k : ℕ) * v 0, (16 : ZMod 35) ^ (k : ℕ) * v 1]
      left_inv := fun v ↦ by
        ext i; fin_cases i <;> simp [← mul_assoc, hk_mul_inv, hk_inv_mul]
      right_inv := fun v ↦ by
        ext i; fin_cases i <;> simp [← mul_assoc, hk_mul_inv, hk_inv_mul] }
  have hkl_Dk (v : Fin 2 → ZMod 35) : klWeight (DkEquiv v) = klWeight v := by
    have hinv_kl (w : Fin 2 → ZMod 35) :
        klWeight ![(16 : ZMod 35) * w 0, (11 : ZMod 35) * w 1] = klWeight w := by
      have h1 : ![(16 : ZMod 35) * w 0, (11 : ZMod 35) * w 1] =
          ![11 * (11 * w 0), 16 * (16 * w 1)] := by
        ext i; fin_cases i
        · dsimp; rw [← mul_assoc, show (11 : ZMod 35) * 11 = 16 from rfl]
        · dsimp; rw [← mul_assoc, show (16 : ZMod 35) * 16 = 11 from rfl]
      rw [h1]
      exact (klWeight_D11 ![11 * w 0, 16 * w 1]).trans (klWeight_D11 w)
    fin_cases k
    · simpa [DkEquiv] using congrArg klWeight (by ext i; fin_cases i <;> simp :
        ![(16 : ZMod 35) ^ 0 * v 0, (11 : ZMod 35) ^ 0 * v 1] = v)
    · simpa [DkEquiv] using hinv_kl v
    · have h2 : ![(16 : ZMod 35) ^ 2 * v 0, (11 : ZMod 35) ^ 2 * v 1] =
          ![11 * v 0, 16 * v 1] := by
        ext i; fin_cases i <;> simp [show (16 : ZMod 35) ^ 2 = 11 from by decide,
          show (11 : ZMod 35) ^ 2 = 16 from by decide]
      change klWeight ![(16 : ZMod 35) ^ 2 * v 0, (11 : ZMod 35) ^ 2 * v 1] = klWeight v
      rw [h2]
      exact klWeight_D11 v
  have hact (y : Fin 2 → ZMod 35) :
      TorsionEisenstein.sl2Action γ⁻¹ y =
        B.adjugate.mulVec (D.adjugate.mulVec (TEquiv y)) := by
    rw [TorsionEisenstein.sl2Action_def, hMinv, hMadj, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    rfl
  simp_rw [hact]
  have h1 : (∑ y : Fin 2 → ZMod 35,
        (klWeight y : ℂ) * TorsionEisenstein.torsionPeriodCocycle 35 δ
          (B.adjugate.mulVec (D.adjugate.mulVec (TEquiv y)))) =
      ∑ z : Fin 2 → ZMod 35,
        (klWeight z : ℂ) * TorsionEisenstein.torsionPeriodCocycle 35 δ
          (B.adjugate.mulVec (D.adjugate.mulVec z)) := by
    have hsum := TEquiv.sum_comp fun z ↦
      (klWeight z : ℂ) * TorsionEisenstein.torsionPeriodCocycle 35 δ
        (B.adjugate.mulVec (D.adjugate.mulVec z))
    have hkl_teq (y : Fin 2 → ZMod 35) : klWeight (TEquiv y) = klWeight y := hkl_T t y
    simpa only [hkl_teq] using hsum
  rw [h1]
  have hD_neg (z : Fin 2 → ZMod 35) :
      (klWeight z : ℂ) * TorsionEisenstein.torsionPeriodCocycle 35 δ
          (B.adjugate.mulVec (D.adjugate.mulVec z)) =
        (klWeight z : ℂ) * TorsionEisenstein.torsionPeriodCocycle 35 δ
          (B.adjugate.mulVec (DkEquiv z)) := by
    by_cases hz : klWeight z = 0
    · simp [hz]
    · have hzne : z ≠ 0 := ne_zero_of_klWeight_ne_zero hz
      have hDk0 : DkEquiv 0 = 0 := by ext i; fin_cases i <;> simp [DkEquiv]
      have hDkne : B.adjugate.mulVec (DkEquiv z) ≠ 0 := by
        intro h0
        have h1' := congrArg B.mulVec h0
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hB_det, _root_.one_smul,
          Matrix.one_mulVec, Matrix.mulVec_zero] at h1'
        exact hzne (DkEquiv.injective (h1'.trans hDk0.symm))
      rw [hD_adj_eq]
      cases s
      · simp [DkEquiv]
      · rw [show (if (true : Bool) = true then (-1 : ZMod 35) else 1) = -1 from rfl,
          _root_.neg_smul, _root_.one_smul, Matrix.mulVec_neg]
        change (klWeight z : ℂ) * TorsionEisenstein.torsionPeriodCocycle 35 δ
            (-(B.adjugate.mulVec (DkEquiv z))) = _
        rw [torsionPeriodCocycle_neg δ hDkne]
  simp_rw [hD_neg]
  have h2 := DkEquiv.sum_comp fun z ↦
    (klWeight z : ℂ) * TorsionEisenstein.torsionPeriodCocycle 35 δ (B.adjugate.mulVec z)
  simpa only [hkl_Dk] using h2

private lemma mul_list_sum {α R : Type*} [NonUnitalNonAssocSemiring R] (c : R) (l : List α)
    (f : α → R) : c * (l.map f).sum = (l.map fun x ↦ c * f x).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [mul_add, ih]

private lemma twentyNineFourHundred_mul_cocycle_S (x : Fin 2 → ZMod 35) (hx : x ≠ 0) :
    (29400 : ℂ) * TorsionEisenstein.torsionPeriodCocycle 35 ModularGroup.S x =
      (if (x 0).val = 0 ∨ (x 1).val = 0 then (0 : ℤ)
        else 48 * ((x 0).val : ℤ) * ((x 1).val : ℤ) + 14700 -
          840 * (((x 0).val : ℤ) + ((x 1).val : ℤ))) := by
  rw [TorsionEisenstein.torsionPeriodCocycle_S hx]
  have hpb (z : ZMod 35) :
      Real.periodicBernoulli 1 ((z.val : ℝ) / ((35 : ℕ) : ℝ)) =
        if z.val = 0 then 0 else (z.val : ℝ) / 35 - 1 / 2 := by
    have hfr : Int.fract ((z.val : ℝ) / ((35 : ℕ) : ℝ)) = (z.val : ℝ) / ((35 : ℕ) : ℝ) :=
      Int.fract_eq_self.mpr ⟨by positivity,
        (div_lt_one (by norm_num)).mpr (by exact_mod_cast z.val_lt)⟩
    rw [Real.periodicBernoulli_one, hfr]
    by_cases hz : z.val = 0
    · simp [hz]
    · have hne : (z.val : ℝ) / ((35 : ℕ) : ℝ) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr hz) (by norm_num)
      simp only [hz, hne, ↓reduceIte]
      norm_num
  rw [hpb (x 0), hpb (x 1)]
  by_cases h0 : (x 0).val = 0 <;> by_cases h1 : (x 1).val = 0
  · exact absurd (by ext i; fin_cases i <;> simp [(ZMod.val_eq_zero _).mp, h0, h1]) hx
  · simp [h0, h1]
  · simp [h0, h1]
  · simp only [h0, h1, ↓reduceIte, or_self]
    push_cast
    ring

private lemma twentyNineFourHundred_mul_cocycle_T (x : Fin 2 → ZMod 35) (hx : x ≠ 0) :
    (29400 : ℂ) * TorsionEisenstein.torsionPeriodCocycle 35 ModularGroup.T x =
      (24 * ((x 1).val : ℤ) * ((x 1).val : ℤ) + 4900 - 840 * ((x 1).val : ℤ) : ℤ) := by
  rw [TorsionEisenstein.torsionPeriodCocycle_T hx]
  have hfr : Int.fract (((x 1).val : ℝ) / ((35 : ℕ) : ℝ)) =
      ((x 1).val : ℝ) / ((35 : ℕ) : ℝ) :=
    Int.fract_eq_self.mpr ⟨by positivity,
      (div_lt_one (by norm_num)).mpr (by exact_mod_cast (x 1).val_lt)⟩
  rw [Real.periodicBernoulli_eq_bernoulliFun_fract (by simp), hfr, bernoulliFun_two]
  push_cast
  ring

private lemma sumChunkS35_mod (a b c e : ℕ) (_ha : a < 35) (hb : b < 35) (hc : c < 35)
    (_he : e < 35) (hd : (a * e + (35 - b) * c) % 35 = 1) (ch : List (ℕ × ℕ × Bool))
    (hch : ∀ p ∈ ch, p.1 < 35 ∧ p.2.1 < 35 ∧ klCoord35 p ≠ 0) :
    let B : Matrix (Fin 2) (Fin 2) (ZMod 35) := !![a, b; c, e]
    ∃ K : ℤ,
      (29400 : ℂ) * (ch.map fun p ↦ (if p.2.2 then (1 : ℂ) else -1) *
          TorsionEisenstein.torsionPeriodCocycle 35 ModularGroup.S
            (B.adjugate.mulVec (klCoord35 p))).sum =
        ((sumChunkS35 e ((35 - b) % 35) ((35 - c) % 35) a ch : ℤ) : ℂ) +
          117600 * (K : ℂ) := by
  intro B
  have hB_det : B.det = 1 := by
    rw [Matrix.det_fin_two]; dsimp [B]
    have hbc : ((35 - b : ℕ) : ZMod 35) = -(b : ZMod 35) := by
      rw [Nat.cast_sub hb.le, show ((35 : ℕ) : ZMod 35) = 0 from by decide, zero_sub]
    have hmul : (a : ZMod 35) * (e : ZMod 35) - (b : ZMod 35) * (c : ZMod 35) =
        ((a * e + (35 - b) * c : ℕ) : ZMod 35) := by push_cast; rw [hbc]; ring
    rw [hmul, ← ZMod.natCast_mod, hd]; rfl
  rw [sumChunkS35_eq_sum, mul_list_sum]
  induction ch with
  | nil => exact ⟨0, by simp⟩
  | cons p ch ih =>
    obtain ⟨_, _, hpne⟩ := hch p List.mem_cons_self
    obtain ⟨K, hK⟩ := ih fun q hq ↦ hch q (List.mem_cons_of_mem _ hq)
    have hx_ne : B.adjugate.mulVec (klCoord35 p) ≠ 0 := by
      intro h0
      have h1 := congrArg B.mulVec h0
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hB_det, _root_.one_smul, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact hpne h1
    have hx0 : (B.adjugate.mulVec (klCoord35 p) 0).val =
        (e * p.1 + ((35 - b) % 35) * p.2.1) % 35 := by
      have hnegb : (-(b : ZMod 35)) = (((35 - b) % 35 : ℕ) : ZMod 35) := by
        rw [← ZMod.natCast_zmod_val (-(b : ZMod 35)), zmod35_neg_val, ZMod.val_natCast,
          Nat.mod_eq_of_lt hb]
      simp only [B, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, klCoord35_zero, klCoord35_one,
        hnegb, ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]
    have hx1 : (B.adjugate.mulVec (klCoord35 p) 1).val =
        (((35 - c) % 35) * p.1 + a * p.2.1) % 35 := by
      have hnegc : (-(c : ZMod 35)) = (((35 - c) % 35 : ℕ) : ZMod 35) := by
        rw [← ZMod.natCast_zmod_val (-(c : ZMod 35)), zmod35_neg_val, ZMod.val_natCast,
          Nat.mod_eq_of_lt hc]
      simp only [B, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, klCoord35_zero, klCoord35_one,
        hnegc, ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]
    let x0 := (e * p.1 + (35 - b) % 35 * p.2.1) % 35
    let x1 := ((35 - c) % 35 * p.1 + a * p.2.1) % 35
    have hbnd := termS35_bounds (Nat.mod_lt _ (by decide) : x0 < 35)
      (Nat.mod_lt _ (by decide) : x1 < 35)
    have hterm_eq : ∃ k : ℤ,
        (29400 : ℂ) * ((if p.2.2 then (1 : ℂ) else -1) *
            TorsionEisenstein.torsionPeriodCocycle 35 ModularGroup.S
              (B.adjugate.mulVec (klCoord35 p))) =
          (((if p.2.2 then (if x0 == 0 || x1 == 0 then 0 else
              48 * x0 * x1 + 132300 - 840 * (x0 + x1))
            else 235200 - (if x0 == 0 || x1 == 0 then 0 else
              48 * x0 * x1 + 132300 - 840 * (x0 + x1)) : ℕ) : ℤ) : ℂ) +
            117600 * (k : ℂ) := by
      rw [show (29400 : ℂ) * ((if p.2.2 then (1 : ℂ) else -1) * _) =
          (if p.2.2 then (1 : ℂ) else -1) *
            ((29400 : ℂ) * TorsionEisenstein.torsionPeriodCocycle 35 ModularGroup.S
              (B.adjugate.mulVec (klCoord35 p))) from by ring,
        twentyNineFourHundred_mul_cocycle_S _ hx_ne, hx0, hx1]
      change ∃ k : ℤ, (if p.2.2 then (1 : ℂ) else -1) *
          (if x0 = 0 ∨ x1 = 0 then (0 : ℤ)
            else 48 * (x0 : ℤ) * (x1 : ℤ) + 14700 - 840 * ((x0 : ℤ) + (x1 : ℤ))) =
          (((if p.2.2 then (if x0 == 0 || x1 == 0 then 0 else
              48 * x0 * x1 + 132300 - 840 * (x0 + x1))
            else 235200 - (if x0 == 0 || x1 == 0 then 0 else
              48 * x0 * x1 + 132300 - 840 * (x0 + x1)) : ℕ) : ℤ) : ℂ) + 117600 * (k : ℂ)
      by_cases hzero : x0 = 0 ∨ x1 = 0
      · have hzbool : (x0 == 0 || x1 == 0) = true := by rcases hzero with h | h <;> simp [h]
        cases p.2.2
        · refine ⟨-2, ?_⟩; simp [hzero, hzbool]; norm_num
        · refine ⟨0, ?_⟩; simp [hzero, hzbool]
      · have hzbool : (x0 == 0 || x1 == 0) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
          exact not_or.mp hzero
        have hsub1 : ((48 * x0 * x1 + 132300 - 840 * (x0 + x1) : ℕ) : ℂ) =
            48 * (x0 : ℂ) * (x1 : ℂ) + 132300 - 840 * ((x0 : ℂ) + (x1 : ℂ)) := by
          have h' := congrArg (Int.cast : ℤ → ℂ) (Int.ofNat_sub hbnd.1)
          push_cast at h'
          exact h'
        have hsub2 : ((235200 - (48 * x0 * x1 + 132300 - 840 * (x0 + x1)) : ℕ) : ℂ) =
            235200 - (48 * (x0 : ℂ) * (x1 : ℂ) + 132300 - 840 * ((x0 : ℂ) + (x1 : ℂ))) := by
          have h' := congrArg (Int.cast : ℤ → ℂ) (Int.ofNat_sub hbnd.2)
          push_cast at h'
          rw [hsub1] at h'
          exact h'
        cases p.2.2
        · refine ⟨-1, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, hzero, hzbool, Int.cast_natCast]
          rw [hsub2]; push_cast; ring
        · refine ⟨-1, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, hzero, hzbool, Int.cast_natCast]
          rw [hsub1]; push_cast; ring
    obtain ⟨k, hk⟩ := hterm_eq
    dsimp only [x0, x1] at hk
    refine ⟨K + k, ?_⟩
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [hk, hK]
    push_cast
    ring

private lemma sumChunkT35_mod (a b c e : ℕ) (_ha : a < 35) (hb : b < 35) (hc : c < 35)
    (_he : e < 35) (hd : (a * e + (35 - b) * c) % 35 = 1) (ch : List (ℕ × ℕ × Bool))
    (hch : ∀ p ∈ ch, p.1 < 35 ∧ p.2.1 < 35 ∧ klCoord35 p ≠ 0) :
    let B : Matrix (Fin 2) (Fin 2) (ZMod 35) := !![a, b; c, e]
    ∃ K : ℤ,
      (29400 : ℂ) * (ch.map fun p ↦ (if p.2.2 then (1 : ℂ) else -1) *
          TorsionEisenstein.torsionPeriodCocycle 35 ModularGroup.T
            (B.adjugate.mulVec (klCoord35 p))).sum =
        ((sumChunkT35 ((35 - c) % 35) a ch : ℤ) : ℂ) + 117600 * (K : ℂ) := by
  intro B
  have hB_det : B.det = 1 := by
    rw [Matrix.det_fin_two]; dsimp [B]
    have hbc : ((35 - b : ℕ) : ZMod 35) = -(b : ZMod 35) := by
      rw [Nat.cast_sub hb.le, show ((35 : ℕ) : ZMod 35) = 0 from by decide, zero_sub]
    have hmul : (a : ZMod 35) * (e : ZMod 35) - (b : ZMod 35) * (c : ZMod 35) =
        ((a * e + (35 - b) * c : ℕ) : ZMod 35) := by push_cast; rw [hbc]; ring
    rw [hmul, ← ZMod.natCast_mod, hd]; rfl
  rw [sumChunkT35_eq_sum, mul_list_sum]
  induction ch with
  | nil => exact ⟨0, by simp⟩
  | cons p ch ih =>
    obtain ⟨_, _, hpne⟩ := hch p List.mem_cons_self
    obtain ⟨K, hK⟩ := ih fun q hq ↦ hch q (List.mem_cons_of_mem _ hq)
    have hx_ne : B.adjugate.mulVec (klCoord35 p) ≠ 0 := by
      intro h0
      have h1 := congrArg B.mulVec h0
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hB_det, _root_.one_smul, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact hpne h1
    have hx1 : (B.adjugate.mulVec (klCoord35 p) 1).val =
        (((35 - c) % 35) * p.1 + a * p.2.1) % 35 := by
      have hnegc : (-(c : ZMod 35)) = (((35 - c) % 35 : ℕ) : ZMod 35) := by
        rw [← ZMod.natCast_zmod_val (-(c : ZMod 35)), zmod35_neg_val, ZMod.val_natCast,
          Nat.mod_eq_of_lt hc]
      simp only [B, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, klCoord35_zero, klCoord35_one,
        hnegc, ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]
    let x1 := ((35 - c) % 35 * p.1 + a * p.2.1) % 35
    have hbnd := termT35_bounds (Nat.mod_lt _ (by decide) : x1 < 35)
    have hterm_eq : ∃ k : ℤ,
        (29400 : ℂ) * ((if p.2.2 then (1 : ℂ) else -1) *
            TorsionEisenstein.torsionPeriodCocycle 35 ModularGroup.T
              (B.adjugate.mulVec (klCoord35 p))) =
          (((if p.2.2 then 24 * x1 * x1 + 122500 - 840 * x1
            else 235200 - (24 * x1 * x1 + 122500 - 840 * x1) : ℕ) : ℤ) : ℂ) +
            117600 * (k : ℂ) := by
      rw [show (29400 : ℂ) * ((if p.2.2 then (1 : ℂ) else -1) * _) =
          (if p.2.2 then (1 : ℂ) else -1) *
            ((29400 : ℂ) * TorsionEisenstein.torsionPeriodCocycle 35 ModularGroup.T
              (B.adjugate.mulVec (klCoord35 p))) from by ring,
        twentyNineFourHundred_mul_cocycle_T _ hx_ne, hx1]
      change ∃ k : ℤ, (if p.2.2 then (1 : ℂ) else -1) *
          ((24 * (x1 : ℤ) * (x1 : ℤ) + 4900 - 840 * (x1 : ℤ) : ℤ) : ℂ) =
          (((if p.2.2 then 24 * x1 * x1 + 122500 - 840 * x1
            else 235200 - (24 * x1 * x1 + 122500 - 840 * x1) : ℕ) : ℤ) : ℂ) +
            117600 * (k : ℂ)
      have hsub1 : ((24 * x1 * x1 + 122500 - 840 * x1 : ℕ) : ℂ) =
          24 * (x1 : ℂ) * (x1 : ℂ) + 122500 - 840 * (x1 : ℂ) := by
        have h' := congrArg (Int.cast : ℤ → ℂ) (Int.ofNat_sub hbnd.1)
        push_cast at h'
        exact h'
      have hsub2 : ((235200 - (24 * x1 * x1 + 122500 - 840 * x1) : ℕ) : ℂ) =
          235200 - (24 * (x1 : ℂ) * (x1 : ℂ) + 122500 - 840 * (x1 : ℂ)) := by
        have h' := congrArg (Int.cast : ℤ → ℂ) (Int.ofNat_sub hbnd.2)
        push_cast at h'
        rw [hsub1] at h'
        exact h'
      cases p.2.2
      · refine ⟨-1, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_natCast]
        rw [hsub2]; push_cast; ring
      · refine ⟨-1, ?_⟩
        simp only [↓reduceIte, Int.cast_natCast]
        rw [hsub1]; push_cast; ring
    obtain ⟨k, hk⟩ := hterm_eq
    dsimp only [x1] at hk
    refine ⟨K + k, ?_⟩
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [hk, hK]
    push_cast
    ring

private noncomputable def cocycleExp (γ : SL(2, ℤ)) : ℂ :=
  Complex.exp ((Real.pi * Complex.I / 2) *
    ∑ x : Fin 2 → ZMod 35, (klWeight x : ℂ) * TorsionEisenstein.torsionPeriodCocycle 35 γ x)

private noncomputable def stepExp (γ : SL(2, ℤ)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (alpList35[cosetOfSL2Z γ]! : ℂ) / 140)

private lemma cocycleExp_step_S_or_T (γ δ : SL(2, ℤ))
    (hδ : δ = ModularGroup.S ∨ δ = ModularGroup.T) :
    cocycleExp (γ * δ) = cocycleExp γ * (stepExp (γ * δ) * (stepExp γ)⁻¹) := by
  have hc_sum :
      (∑ x : Fin 2 → ZMod 35, (klWeight x : ℂ) *
          TorsionEisenstein.torsionPeriodCocycle 35 (γ * δ) x) =
        (∑ x : Fin 2 → ZMod 35, (klWeight x : ℂ) *
          TorsionEisenstein.torsionPeriodCocycle 35 γ x) +
        (∑ x : Fin 2 → ZMod 35, (klWeight x : ℂ) *
          TorsionEisenstein.torsionPeriodCocycle 35 δ (TorsionEisenstein.sl2Action γ⁻¹ x)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : klWeight x = 0
    · simp [hx]
    · rw [TorsionEisenstein.torsionPeriodCocycle_mul (ne_zero_of_klWeight_ne_zero hx) γ δ, mul_add]
  rw [cocycleExp, hc_sum, mul_add, Complex.exp_add, ← cocycleExp]
  congr 1
  rw [sl2Action_coset_sum γ δ]
  have hu := cosetOfSL2Z_lt γ
  obtain ⟨ha, hb, hc, he, hd, hvS, hvT⟩ := matList35_spec hu
  have hrc := rowCheck35_mod_spec hu
  let m := matList35[cosetOfSL2Z γ]!
  have hsum_chunks : ∀ (f : (ℕ × ℕ × Bool) → ℂ) (g : List (ℕ × ℕ × Bool) → ℕ)
      (_hchunk : ∀ ch ∈ suppChunks35, ∃ K : ℤ,
        (29400 : ℂ) * (ch.map f).sum = ((g ch : ℤ) : ℂ) + 117600 * (K : ℂ)),
      ∃ K : ℤ,
        (29400 : ℂ) * (suppChunks35.map fun ch ↦ (ch.map f).sum).sum =
          (((suppChunks35.map g).sum : ℕ) : ℂ) + 117600 * (K : ℂ) := by
    intro f g hchunk
    rw [mul_list_sum]
    have hex : ∀ L : List (List (ℕ × ℕ × Bool)),
        (∀ ch ∈ L, ∃ K : ℤ,
          (29400 : ℂ) * (ch.map f).sum = ((g ch : ℤ) : ℂ) + 117600 * (K : ℂ)) →
        ∃ K : ℤ,
          (L.map fun ch ↦ (29400 : ℂ) * (ch.map f).sum).sum =
            (((L.map g).sum : ℕ) : ℂ) + 117600 * (K : ℂ) := by
      intro L hL
      induction L with
      | nil => exact ⟨0, by simp⟩
      | cons ch L ih =>
        obtain ⟨k, hk⟩ := hL ch List.mem_cons_self
        obtain ⟨K, hK⟩ := ih fun c hc ↦ hL c (List.mem_cons_of_mem _ hc)
        refine ⟨k + K, ?_⟩
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        rw [hk, hK]; push_cast; ring
    simpa [List.map_map, Function.comp_def] using hex suppChunks35 hchunk
  have exp_of_mod (S : ℂ) (n v : ℕ) (hv_lt : v < 192)
      (hmod : (n + (140 - alpList35[v]! + alpList35[cosetOfSL2Z γ]!) * 840) % 117600 = 0)
      (hS : ∃ K : ℤ, (29400 : ℂ) * S = (n : ℂ) + 117600 * (K : ℂ)) :
      Complex.exp ((Real.pi * Complex.I / 2) * S) =
        Complex.exp (2 * Real.pi * Complex.I * (alpList35[v]! : ℂ) / 140) * (stepExp γ)⁻¹ := by
    obtain ⟨K, hK⟩ := hS
    have hav : alpList35[v]! < 140 := alpList35_lt _ (by
      rw [getElem!_pos alpList35 _ (by rw [lists35_len.2.1]; exact hv_lt)]
      exact List.getElem_mem _)
    have hdvd_nat : 117600 ∣ n + (140 - alpList35[v]! + alpList35[cosetOfSL2Z γ]!) * 840 :=
      Nat.dvd_of_mod_eq_zero hmod
    have hdvd : (117600 : ℤ) ∣
        (n : ℤ) + (140 - (alpList35[v]! : ℤ) + (alpList35[cosetOfSL2Z γ]! : ℤ)) * 840 := by
      have h1 := Int.natCast_dvd_natCast.mpr hdvd_nat
      push_cast [Int.ofNat_sub hav.le] at h1
      exact h1
    obtain ⟨Q, hQ⟩ := hdvd
    have hS_eq : S = (((alpList35[v]! : ℤ) - (alpList35[cosetOfSL2Z γ]! : ℤ) : ℤ) : ℂ) / 35 +
        4 * ((K + Q - 1 : ℤ) : ℂ) := by
      apply mul_left_cancel₀ (by norm_num : (29400 : ℂ) ≠ 0)
      have hQ' : (n : ℂ) = 117600 * (Q : ℂ) -
          (140 - (alpList35[v]! : ℂ) + (alpList35[cosetOfSL2Z γ]! : ℂ)) * 840 := by
        have hq := congrArg (Int.cast : ℤ → ℂ) hQ
        push_cast at hq
        linear_combination hq
      rw [hK, hQ']; push_cast; ring
    rw [hS_eq, mul_add, Complex.exp_add,
      show (Real.pi * Complex.I / 2) * (4 * ((K + Q - 1 : ℤ) : ℂ)) =
        ((K + Q - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) from by ring,
      Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow, mul_one, stepExp,
      ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; push_cast; ring
  rcases hδ with rfl | rfl
  · rw [stepExp, cosetOfSL2Z_S γ, sum_klWeight_mul_complex]
    refine exp_of_mod _ (sumS35 m.2.2.2 ((35 - m.2.1) % 35) ((35 - m.2.2.1) % 35) m.1)
      (stepSList35[cosetOfSL2Z γ]!) hvS hrc.1 ?_
    rw [sumS35_eq_sum]
    exact hsum_chunks _ (sumChunkS35 m.2.2.2 ((35 - m.2.1) % 35) ((35 - m.2.2.1) % 35) m.1)
      fun ch hch ↦ sumChunkS35_mod m.1 m.2.1 m.2.2.1 m.2.2.2 ha hb hc he hd ch
        fun p hp ↦ suppChunks35_elem_spec hch hp
  · rw [stepExp, cosetOfSL2Z_T γ, sum_klWeight_mul_complex]
    refine exp_of_mod _ (sumT35 ((35 - m.2.2.1) % 35) m.1)
      (stepTList35[cosetOfSL2Z γ]!) hvT hrc.2 ?_
    rw [sumT35_eq_sum]
    exact hsum_chunks _ (sumChunkT35 ((35 - m.2.2.1) % 35) m.1)
      fun ch hch ↦ sumChunkT35_mod m.1 m.2.1 m.2.2.1 m.2.2.2 ha hb hc he hd ch
        fun p hp ↦ suppChunks35_elem_spec hch hp

private lemma cocycleExp_eq_stepExp (γ : SL(2, ℤ)) : cocycleExp γ = stepExp γ := by
  have hgen : ∀ δ ∈ Subgroup.closure
      ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)),
      ∀ g : SL(2, ℤ), cocycleExp (g * δ) * (stepExp (g * δ))⁻¹ =
        cocycleExp g * (stepExp g)⁻¹ := by
    intro δ hδ
    induction hδ using Subgroup.closure_induction with
    | mem d hd =>
      intro g
      rw [cocycleExp_step_S_or_T g d hd]
      have hne : stepExp (g * d) ≠ 0 := Complex.exp_ne_zero _
      field_simp [hne]
    | one => intro g; simp
    | mul d₁ d₂ _ _ ih₁ ih₂ => intro g; rw [← mul_assoc, ih₂ (g * d₁), ih₁ g]
    | inv d _ ih =>
      intro g; have h := ih (g * d⁻¹)
      rw [mul_assoc, inv_mul_cancel, mul_one] at h; exact h.symm
  have h1 := hgen γ (_root_.SpecialLinearGroup.SL2Z_generators ▸ Subgroup.mem_top γ) 1
  have hc1 : cocycleExp 1 = 1 := by simp [cocycleExp, torsionPeriodCocycle_one]
  have hs1 : stepExp 1 = 1 := by rw [stepExp, cosetOfSL2Z_one, alpList35_zero]; simp
  rw [one_mul, hc1, hs1, inv_one, mul_one] at h1
  have hne : stepExp γ ≠ 0 := Complex.exp_ne_zero _
  calc cocycleExp γ = cocycleExp γ * ((stepExp γ)⁻¹ * stepExp γ) := by
        rw [inv_mul_cancel₀ hne, mul_one]
    _ = (cocycleExp γ * (stepExp γ)⁻¹) * stepExp γ := (mul_assoc _ _ _).symm
    _ = stepExp γ := by rw [h1, one_mul]

private lemma cocycleExp_eq_one_of_mem_Gamma35 {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 35) : cocycleExp γ = 1 := by
  rw [cocycleExp_eq_stepExp γ, stepExp]
  have hγ_mem := (CongruenceSubgroup.Gamma_mem).mp hγ
  rw [cosetOfSL2Z_eq_zero_of_bottom hγ_mem.2.2.1 hγ_mem.2.2.2, alpList35_zero]
  simp

/-- Explicit holomorphic square-root unit on `X(35)` witnessing the failure of the unguarded
Kubert--Lang converse statement at composite level `N = 35`. -/
noncomputable def klCounterexample (τ : ℍ) : ℂ :=
  Complex.exp ((Real.pi * Complex.I / 2) *
    ∑ x : Fin 2 → ZMod 35, (klWeight x : ℂ) * TorsionEisenstein.torsionG2Antideriv 35 x τ)

private lemma klCounterexample_ne_zero (τ : ℍ) : klCounterexample τ ≠ 0 :=
  Complex.exp_ne_zero _

private lemma mdifferentiable_klCounterexample :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) klCounterexample := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  let F : ℂ → ℂ := fun w ↦ Complex.exp ((Real.pi * Complex.I / 2) *
    ∑ x : Fin 2 → ZMod 35, (klWeight x : ℂ) *
      (if klWeight x = 0 then 0 else
        if hw : 0 < w.im then TorsionEisenstein.torsionG2Antideriv 35 x ⟨w, hw⟩ else 0))
  have hF_diff : DifferentiableAt ℂ F z := by
    dsimp only [F]
    refine DifferentiableAt.cexp (DifferentiableAt.const_mul ?_ _)
    refine DifferentiableAt.fun_sum fun x _ ↦ DifferentiableAt.const_mul ?_ _
    by_cases hwx : klWeight x = 0
    · simp only [hwx, ↓reduceIte]; exact differentiableAt_const _
    · simp only [hwx, ↓reduceIte]
      exact (TorsionEisenstein.hasDerivAt_torsionG2Antideriv
        (ne_zero_of_klWeight_ne_zero hwx) ⟨z, hz⟩).differentiableAt
  have hEq : F =ᶠ[𝓝 z] (klCounterexample ∘ ⇑UpperHalfPlane.ofComplex) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
    dsimp only [F, Function.comp_apply, klCounterexample]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    congr 2
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hwx : klWeight x = 0
    · simp [hwx]
    · simp [hwx, hw]
  exact (hF_diff.congr_of_eventuallyEq hEq.symm).differentiableWithinAt

private lemma klCounterexample_smul_Gamma35 {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 35) (τ : ℍ) :
    klCounterexample (γ • τ) = klCounterexample τ := by
  have hact : ∀ x : Fin 2 → ZMod 35, TorsionEisenstein.sl2Action γ⁻¹ x = x := by
    intro x
    have hinv : γ⁻¹ ∈ CongruenceSubgroup.Gamma 35 := (CongruenceSubgroup.Gamma 35).inv_mem hγ
    have hmat : ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod 35)) =
        1 :=
      congrArg (fun g : SL(2, ZMod 35) ↦ (g : Matrix (Fin 2) (Fin 2) (ZMod 35)))
        ((CongruenceSubgroup.Gamma_mem').mp hinv)
    rw [TorsionEisenstein.sl2Action_def, hmat, Matrix.one_mulVec]
  have hsum : (∑ x : Fin 2 → ZMod 35, (klWeight x : ℂ) *
        TorsionEisenstein.torsionG2Antideriv 35 x (γ • τ)) =
      (∑ x : Fin 2 → ZMod 35, (klWeight x : ℂ) *
        TorsionEisenstein.torsionPeriodCocycle 35 γ x) +
      (∑ x : Fin 2 → ZMod 35, (klWeight x : ℂ) *
        TorsionEisenstein.torsionG2Antideriv 35 x τ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : klWeight x = 0
    · simp [hx]
    · have hx0 := ne_zero_of_klWeight_ne_zero hx
      rw [TorsionEisenstein.torsionPeriodCocycle_eq_of_mem hx0 γ τ, hact x]
      ring
  rw [klCounterexample, hsum, mul_add, Complex.exp_add]
  change cocycleExp γ * klCounterexample τ = klCounterexample τ
  rw [cocycleExp_eq_one_of_mem_Gamma35 hγ, one_mul]

/-- Siegel vector `((x 1).val / 35, -(x 0).val / 35)` corresponding to `x : Fin 2 → ZMod 35`. -/
noncomputable def siegelVec35 (x : Fin 2 → ZMod 35) : Fin 2 → ℝ :=
  ![((x 1).val : ℝ) / 35, -((x 0).val : ℝ) / 35]

/-- First coordinate of `siegelVec35`. -/
@[simp] lemma siegelVec35_zero (x : Fin 2 → ZMod 35) :
    siegelVec35 x 0 = ((x 1).val : ℝ) / 35 := by
  simp [siegelVec35]

/-- Second coordinate of `siegelVec35`. -/
@[simp] lemma siegelVec35_one (x : Fin 2 → ZMod 35) :
    siegelVec35 x 1 = -((x 0).val : ℝ) / 35 := by
  simp [siegelVec35]

private noncomputable def phase35 (x : Fin 2 → ZMod 35) : ℂ :=
  if x 1 = 0 then Complex.I
  else -Complex.exp (Real.pi * Complex.I * (((x 0).val : ℝ) / 35) *
    (((x 1).val : ℝ) / 35 - 1))

private lemma phase35_ne_zero (x : Fin 2 → ZMod 35) : phase35 x ≠ 0 := by
  dsimp [phase35]
  split_ifs
  · exact Complex.I_ne_zero
  · exact neg_ne_zero.mpr (Complex.exp_ne_zero _)

private noncomputable def const35 : ℂ :=
  ∏ x ∈ suppFinset35, phase35 x ^ klWeight x

private lemma const35_ne_zero : const35 ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun x _ ↦ zpow_ne_zero _ (phase35_ne_zero x)

private lemma siegelVec35_nonIntegral {x : Fin 2 → ZMod 35} (hx : x ≠ 0) :
    ∀ t : Fin 2 → ℤ, siegelVec35 x ≠ fun j ↦ (t j : ℝ) := by
  intro t ht
  apply hx
  ext j
  fin_cases j
  · have h1 := congrFun ht 1
    simp only [siegelVec35, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    have ht1 : -((x 0).val : ℤ) = 35 * t 1 := by exact_mod_cast (by linarith :
      -((x 0).val : ℝ) = 35 * (t 1 : ℝ))
    have h0 : (x 0).val = 0 := by have := (x 0).val_lt; omega
    exact (ZMod.val_eq_zero _).mp h0
  · have h0 := congrFun ht 0
    simp only [siegelVec35, Matrix.cons_val_zero] at h0
    have ht0 : ((x 1).val : ℤ) = 35 * t 0 := by exact_mod_cast (by linarith :
      ((x 1).val : ℝ) = 35 * (t 0 : ℝ))
    have h1 : (x 1).val = 0 := by have := (x 1).val_lt; omega
    exact (ZMod.val_eq_zero _).mp h1

private lemma klCounterexample_sq (τ : ℍ) :
    klCounterexample τ ^ 2 = const35 *
      ∏ x ∈ suppFinset35, TauCeti.ModularForm.siegelFunction (siegelVec35 x) τ ^ klWeight x := by
  have hfilter :
      (∑ x : Fin 2 → ZMod 35, (klWeight x : ℂ) *
          TorsionEisenstein.torsionG2Antideriv 35 x τ) =
        ∑ x ∈ suppFinset35, (klWeight x : ℂ) *
          TorsionEisenstein.torsionG2Antideriv 35 x τ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    rw [mem_suppFinset35, not_not] at hx
    simp [hx]
  rw [klCounterexample, ← Complex.exp_nat_mul, Nat.cast_ofNat, hfilter,
    show (2 : ℂ) * ((Real.pi * Complex.I / 2) * _) =
      ∑ x ∈ suppFinset35, ((klWeight x : ℤ) : ℂ) *
        (Real.pi * Complex.I * TorsionEisenstein.torsionG2Antideriv 35 x τ) from by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring,
    Complex.exp_sum]
  have hterm : ∀ x ∈ suppFinset35,
      Complex.exp (((klWeight x : ℤ) : ℂ) *
          (Real.pi * Complex.I * TorsionEisenstein.torsionG2Antideriv 35 x τ)) =
        phase35 x ^ klWeight x *
          TauCeti.ModularForm.siegelFunction (siegelVec35 x) τ ^ klWeight x := by
    intro x hx
    have hwx : klWeight x ≠ 0 := mem_suppFinset35.mp hx
    rw [Complex.exp_int_mul,
      TorsionEisenstein.cexp_pi_I_torsionG2Antideriv (ne_zero_of_klWeight_ne_zero hwx) τ,
      mul_zpow]
    dsimp only [phase35, siegelVec35]
    simp [neg_div]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  rfl

private lemma not_int_vecMul_add_floor35 {r : Fin 2 → ℝ}
    (hr : ∀ t : Fin 2 → ℤ, r ≠ fun j ↦ (t j : ℝ)) (γ : SL(2, ℤ)) :
    ∀ t : Fin 2 → ℤ,
      ![Int.fract ((r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0),
        (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 1] ≠
        fun j ↦ (t j : ℝ) := by
  intro t ht
  let M : Matrix (Fin 2) (Fin 2) ℝ := (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  let N : Matrix (Fin 2) (Fin 2) ℝ := (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  let v : Fin 2 → ℤ := ![t 0 + ⌊(r ᵥ* M) 0⌋, t 1]
  have hv : r ᵥ* M = fun j ↦ (v j : ℝ) := by
    ext j; fin_cases j
    · have h0 := congrFun ht 0; simp only [Matrix.cons_val_zero] at h0
      change (r ᵥ* M) 0 = (v 0 : ℝ)
      have hfl := Int.fract_add_floor ((r ᵥ* M) 0)
      dsimp only [M] at hfl
      rw [h0] at hfl
      dsimp only [v, Matrix.cons_val_zero]
      push_cast
      exact hfl.symm
    · simpa [M, v] using congrFun ht 1
  have hMN : M * N = 1 := by
    simp only [M, N, ← Matrix.map_mul]
    rw [show (γ : Matrix (Fin 2) (Fin 2) ℤ) * (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) = 1 from by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one],
      Matrix.map_one _ (map_zero _) (map_one _)]
  refine hr (v ᵥ* (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)) ?_
  calc r = r ᵥ* (M * N) := by rw [hMN, Matrix.vecMul_one]
    _ = (r ᵥ* M) ᵥ* N := (Matrix.vecMul_vecMul r M N).symm
    _ = (fun j ↦ (v j : ℝ)) ᵥ* N := by rw [hv]
    _ = fun k ↦ ((v ᵥ* (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)) k : ℝ) := by
      ext k; simp [N, Matrix.vecMul, dotProduct]

/-- Exact asymptotic limit of `‖klCounterexample (γ • τ)‖ / ‖q‖^α` at every cusp `γ ∞`. -/
theorem tendsto_norm_klCounterexample_div_rpow (γ : SL(2, ℤ)) :
    ∃ L : ℝ, L ≠ 0 ∧
      Tendsto (fun τ : ℍ ↦
          ‖klCounterexample (γ • τ)‖ /
            ‖Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))‖ ^
              ((1 / 4 : ℝ) * ∑ x ∈ suppFinset35, (klWeight x : ℝ) * bernoulliFun 2 (Int.fract
                ((siegelVec35 x ᵥ*
                  (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0))))
        atImInfty (𝓝 L) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  let v : (Fin 2 → ZMod 35) → Fin 2 → ℝ := fun x ↦ siegelVec35 x ᵥ* M
  let v' : (Fin 2 → ZMod 35) → Fin 2 → ℝ := fun x ↦ ![Int.fract (v x 0), v x 1]
  let L_x : (Fin 2 → ZMod 35) → ℝ :=
    fun x ↦ if v' x 0 = 0 then ‖1 - Complex.exp (2 * Real.pi * Complex.I * v' x 1)‖ else 1
  have hL_x : ∀ x ∈ suppFinset35, 0 < L_x x := fun x hx ↦ by
    have hxne : x ≠ 0 := ne_zero_of_klWeight_ne_zero (mem_suppFinset35.mp hx)
    dsimp [L_x]; split_ifs with hz
    · refine norm_pos_iff.mpr ?_
      simpa only [ofReal_zero, zero_mul, zero_add] using
        TauCeti.UpperHalfPlane.one_sub_exp_two_pi_I_ne_zero (x := 0) (y := v' x 1)
          (τ := Complex.I) (by simp) fun k _ hk ↦
            not_int_vecMul_add_floor35 (siegelVec35_nonIntegral hxne) γ ![0, k]
              (by ext j; fin_cases j <;> simp_all [v', v, M])
    · exact one_pos
  let L₀ : ℝ := ‖const35‖ * ∏ x ∈ suppFinset35, L_x x ^ klWeight x
  have hL₀ : 0 < L₀ := mul_pos (norm_pos_iff.mpr const35_ne_zero)
    (Finset.prod_pos fun x hx ↦ zpow_pos (hL_x x hx) _)
  obtain ⟨ε, hε12, hε⟩ := TauCeti.ModularForm.exists_siegelFunction_smul_eq_mul γ
  have hε_norm : ‖ε‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg ε) (n := 12) (by norm_num)).mp
      (by rw [← norm_pow, hε12, norm_one])
  have hnorm_x (x : Fin 2 → ZMod 35) (τ : ℍ) :
      ‖TauCeti.ModularForm.siegelFunction (siegelVec35 x) ↑(γ • τ)‖ =
        ‖TauCeti.ModularForm.siegelFunction (v' x) τ‖ := by
    have hv_eq : v x = v' x + fun j ↦ ((![⌊v x 0⌋, 0] : Fin 2 → ℤ) j : ℝ) := by
      ext j; fin_cases j <;> simp [v', Int.fract_add_floor]
    rw [hε (siegelVec35 x) τ, norm_mul, hε_norm, one_mul]
    change ‖TauCeti.ModularForm.siegelFunction (v x) τ‖ = _
    rw [hv_eq, TauCeti.ModularForm.siegelFunction_add_intCast _ _ τ.im_pos, norm_mul, norm_mul,
      norm_zpow, norm_neg, norm_one, _root_.one_zpow, one_mul, Complex.norm_exp]
    simp [Complex.I_re, Complex.I_im]
  let u : ℍ → ℝ := fun τ ↦ ‖Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))‖
  have hu_pos (τ : ℍ) : 0 < u τ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  let α2 : ℝ := (1 / 2 : ℝ) *
    ∑ x ∈ suppFinset35, (klWeight x : ℝ) * bernoulliFun 2 (Int.fract (v x 0))
  have hsq_tend : Tendsto (fun τ : ℍ ↦
      (‖klCounterexample (γ • τ)‖ / u τ ^ (α2 / 2)) ^ 2) atImInfty (𝓝 L₀) := by
    have hfun : (fun τ : ℍ ↦ (‖klCounterexample (γ • τ)‖ / u τ ^ (α2 / 2)) ^ 2) =
        fun τ : ℍ ↦ ‖const35‖ * ∏ x ∈ suppFinset35,
          (‖TauCeti.ModularForm.siegelFunction (v' x) τ‖ /
            u τ ^ (bernoulliFun 2 (v' x 0) / 2)) ^ klWeight x := by
      funext τ
      rw [div_pow, ← norm_pow, klCounterexample_sq, norm_mul, norm_prod,
        ← Real.rpow_natCast, ← Real.rpow_mul (hu_pos τ).le, Nat.cast_ofNat,
        div_mul_cancel₀ _ two_ne_zero, mul_div_assoc]
      congr 1
      have hden : u τ ^ α2 =
          ∏ x ∈ suppFinset35, (u τ ^ (bernoulliFun 2 (v' x 0) / 2)) ^ klWeight x := by
        dsimp [α2]
        rw [Finset.mul_sum, Real.rpow_sum_of_pos (hu_pos τ)]
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        rw [show v' x 0 = Int.fract (v x 0) from rfl,
          show (1 / 2 : ℝ) * ((klWeight x : ℝ) * bernoulliFun 2 (Int.fract (v x 0))) =
            (bernoulliFun 2 (Int.fract (v x 0)) / 2) * (klWeight x : ℝ) by ring,
          Real.rpow_mul (hu_pos τ).le, Real.rpow_intCast]
      rw [hden, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [norm_zpow, hnorm_x, div_zpow]
    rw [hfun]
    refine (tendsto_finsetProd suppFinset35 fun x hx ↦
      (TauCeti.ModularForm.tendsto_norm_siegelFunction_div_rpow (Int.fract_nonneg _)
        (Int.fract_lt_one _)).zpow₀ _ (Or.inl (hL_x x hx).ne')).const_mul ‖const35‖
  refine ⟨Real.sqrt L₀, (Real.sqrt_pos.mpr hL₀).ne', ?_⟩
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hsq_tend
  refine hsqrt.congr fun τ ↦ ?_
  dsimp only [Function.comp_apply, α2]
  rw [Real.sqrt_sq (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (hu_pos τ).le _))]
  congr 2; ring

/-- `klCounterexample` is a modular unit for `Γ(35)`, proved under standard Lean axioms. -/
theorem klCounterexample_isModularUnit :
    ModularForm.IsModularUnit (CongruenceSubgroup.Gamma 35) klCounterexample := by
  refine (ModularForm.isModularUnit_iff_mdifferentiable (CongruenceSubgroup.Gamma 35)).mpr
    ⟨mdifferentiable_klCounterexample, klCounterexample_ne_zero,
      fun γ hγ τ ↦ klCounterexample_smul_Gamma35 hγ τ, fun C ↦ ?_⟩
  obtain ⟨γ, rfl⟩ := Subgroup.cuspOrbitOfSL2Z_surjective (H := CongruenceSubgroup.Gamma 35) C
  obtain ⟨D, hDc, hDσ⟩ := ((CongruenceSubgroup.Gamma 35).isCuspPoint_map_sl2zToPSL2R_smul_infty
    γ).exists_cuspDatum (σ := (sl2zToPSL2R γ)⁻¹)
    (inv_smul_smul (sl2zToPSL2R γ) (OnePoint.infty : OnePoint ℝ))
  obtain ⟨L, -, htend⟩ := tendsto_norm_klCounterexample_div_rpow γ
  let α : ℝ := (1 / 4 : ℝ) * ∑ x ∈ suppFinset35, (klWeight x : ℝ) * bernoulliFun 2 (Int.fract
    ((siegelVec35 x ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0))
  let K : ℤ := ⌈-(D.width * α)⌉
  refine ⟨D, K, Subtype.ext (by simp [hDc]), Asymptotics.IsBigO.of_bound (|L| + 1) ?_⟩
  have hsmul (τ : ℍ) : D.scaling⁻¹ • τ = γ • τ := by
    rw [hDσ, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]
  have htend' : Tendsto (fun τ : ℍ ↦
      ‖klCounterexample (D.scaling⁻¹ • τ)‖ /
        ‖Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))‖ ^ α) atImInfty (𝓝 L) := by
    simpa only [hsmul] using htend
  filter_upwards [htend'.eventually (Metric.ball_mem_nhds L zero_lt_one)] with τ hτ
  have h1 : ‖klCounterexample (D.scaling⁻¹ • τ)‖ /
      ‖Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))‖ ^ α ≤ |L| + 1 := by
    linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hτ)).2, le_abs_self L]
  have hmul : ‖klCounterexample (D.scaling⁻¹ • τ)‖ ≤
      (|L| + 1) * ‖Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))‖ ^ α :=
    (div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (Complex.exp_ne_zero _)) _)).mp h1
  have hexp_le : ‖Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))‖ ^ α ≤
      Real.exp (2 * Real.pi * (K : ℝ) * τ.im / D.width) := by
    rw [TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul, ← Real.exp_mul, Real.exp_le_exp]
    have hdiv : -α ≤ (K : ℝ) / D.width :=
      (le_div_iff₀ D.width_pos).mpr (by linarith [Int.le_ceil (-(D.width * α))])
    have hmul_im := mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ 2 * Real.pi * τ.im)
    simp only [coe_im]; ring_nf at hmul_im ⊢; linarith
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hmul.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))

end Papers.arxiv_2502_04084.KL35
