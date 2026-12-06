module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Vargas-Montoya, "On the Algebraic
   Independence of $E$- and $G$-Functions, I: A $p$-adic Criterion", arXiv:2502.00768,
   https://arxiv.org/abs/2502.00768. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00768.GenericDisc

import Mathlib.Data.Nat.Choose.Dvd
import TauCeti.NumberTheory.Padics.Factorial
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Dwork's Frobenius Radius-Boosting and Generic-Disc Shearing Transfer

Differential shearing invariance of `HasGenericDiscSolution` and Dwork's Frobenius radius-boosting
theorem showing that any matrix $A \in M_n(E_K)$ admitting an invertible Frobenius shearing matrix
$H \in \mathrm{GL}_n(E_{\mathbb{C}_p})$ of positive period $h > 0$ possesses an invertible
generic-disc solution matrix on $D(t, 1^-)$.

## Source correspondence

`arXiv:2502.00768v3`, Section 5 (`def_m_p`), Proposition 1(c) (`lemm_paso_base`),
Section 5.2, and Section 6.2.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_00768

open Filter LaurentSeries
open scoped Topology PowerSeries Polynomial Matrix

universe u

section DworkFrobeniusTransfer

local instance instCharZeroAnalyticFrob {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] : CharZero (AnalyticElement K) :=
  charZero_of_injective_algebraMap (algebraMap K (AnalyticElement K)).injective

private lemma mat_map_one {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] {n : ℕ} (f : R₁ →+* R₂) :
    (1 : Matrix (Fin n) (Fin n) R₁).map f = 1 := f.mapMatrix.map_one

private lemma mat_map_mul {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] {n : ℕ} (f : R₁ →+* R₂)
    (A B : Matrix (Fin n) (Fin n) R₁) : A.map f * B.map f = (A * B).map f :=
  (f.mapMatrix.map_mul A B).symm

private lemma eulerDeriv_matrix_mul {L : Type u} [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] {n : ℕ} (M N : Matrix (Fin n) (Fin n) (AnalyticElement L)) :
    (M * N).map AnalyticElement.eulerDeriv =
      M.map AnalyticElement.eulerDeriv * N + M * N.map AnalyticElement.eulerDeriv :=
  Matrix.ext fun i j ↦ by
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
      Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    rw [add_comm]; exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) rfl

private lemma norm_natCast_padic_analytic (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ‖(m : AnalyticElement ℂ_[p])‖ = ‖(m : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℂ_[p] (AnalyticElement ℂ_[p])) m, norm_algebraMap',
    ← map_natCast (algebraMap ℚ_[p] ℂ_[p]) m, norm_algebraMap']

private noncomputable def genericDiscSeriesHom {L : Type u} [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] : AnalyticElement L →+* (AnalyticElement L)⟦X⟧ where
  toFun f := (genericDiscHom f : (AnalyticElement L)⟦X⟧)
  map_one' := congrArg Subtype.val (genericDiscHom (L := L)).map_one
  map_zero' := congrArg Subtype.val (genericDiscHom (L := L)).map_zero
  map_add' f g := congrArg Subtype.val ((genericDiscHom (L := L)).map_add f g)
  map_mul' f g := congrArg Subtype.val ((genericDiscHom (L := L)).map_mul f g)

private lemma formalGenericSol_of_shearing {L : Type u} [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] [CharZero L] {n : ℕ} {A B : Matrix (Fin n) (Fin n) (AnalyticElement L)}
    (H : (Matrix (Fin n) (Fin n) (AnalyticElement L))ˣ)
    (hH : (H : Matrix (Fin n) (Fin n) (AnalyticElement L)).map AnalyticElement.eulerDeriv =
      A * (H : Matrix (Fin n) (Fin n) _) - (H : Matrix (Fin n) (Fin n) _) * B) :
    formalGenericSol A =
      (H : Matrix (Fin n) (Fin n) _).map genericDiscSeriesHom * formalGenericSol B *
        (↑H⁻¹ : Matrix (Fin n) (Fin n) _).map PowerSeries.C ∧
    (↑(formalGenericSolUnit A)⁻¹ : Matrix (Fin n) (Fin n) (AnalyticElement L)⟦X⟧) =
      (H : Matrix (Fin n) (Fin n) _).map PowerSeries.C *
        (↑(formalGenericSolUnit B)⁻¹ : Matrix (Fin n) (Fin n) (AnalyticElement L)⟦X⟧) *
        (↑H⁻¹ : Matrix (Fin n) (Fin n) _).map genericDiscSeriesHom := by
  set H_m : Matrix (Fin n) (Fin n) (AnalyticElement L) := H.val
  set H_i : Matrix (Fin n) (Fin n) (AnalyticElement L) := (H⁻¹).val
  have hHH : H_m * H_i = 1 := Units.mul_inv H
  have hHiH : H_i * H_m = 1 := Units.inv_mul H
  let ι₁ := genericDiscSeriesHom (L := L)
  have hι₁ : (Subtype.val ∘ genericDiscHom : AnalyticElement L → (AnalyticElement L)⟦X⟧) = ι₁ := rfl
  let W := H_m.map ι₁ * formalGenericSol B * H_i.map PowerSeries.C
  have hdH : matShiftedEulerDeriv (H_m.map ι₁) = A.map ι₁ * H_m.map ι₁ - H_m.map ι₁ * B.map ι₁ := by
    have h1 : matShiftedEulerDeriv (H_m.map ι₁) = (H_m.map AnalyticElement.eulerDeriv).map ι₁ :=
      Matrix.ext fun i k ↦ by
        rw [matShiftedEulerDeriv_apply, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply]
        change psShiftedEulerDeriv _ (genericDiscHom (H_m i k)).val =
          (genericDiscHom (AnalyticElement.eulerDeriv (H_m i k))).val
        rw [← coe_genericDiscEulerDeriv, genericDiscEulerDeriv_genericDiscHom]
    rw [h1, hH]; exact Matrix.ext fun i k ↦ by simp [Matrix.mul_apply]
  have hW_ode : matShiftedEulerDeriv W = A.map (Subtype.val ∘ genericDiscHom) * W := by
    dsimp [W]
    rw [matShiftedEulerDeriv_mul, matShiftedEulerDeriv_mul, matShiftedEulerDeriv_map_C, mul_zero,
      add_zero, hdH, matShiftedEulerDeriv_formalGenericSol, ← hι₁, sub_mul]
    simp only [mul_assoc, sub_add_cancel]
  have hW0 : matEvalZero W = 1 := by
    have hevH : matEvalZero (H_m.map ι₁) = H_m := Matrix.ext fun i k ↦ by
      rw [matEvalZero_apply, Matrix.map_apply]; exact constantCoeff_genericDiscHom (H_m i k)
    dsimp [W]; rw [matEvalZero_mul, matEvalZero_mul, hevH, matEvalZero_formalGenericSol, mul_one,
      matEvalZero_map_C, hHH]
  have hfgs : formalGenericSol A = W := by
    have h := eq_formalGenericSol_mul_of_matShiftedEulerDeriv hW_ode
    rwa [hW0, mat_map_one PowerSeries.C, mul_one, eq_comm] at h
  refine ⟨hfgs, ?_⟩
  let V := H_m.map PowerSeries.C * (↑(formalGenericSolUnit B)⁻¹ : Matrix (Fin n) (Fin n) _) *
    H_i.map ι₁
  have hmul : formalGenericSol A * V = 1 := by
    rw [hfgs]; dsimp [W, V]
    have hC : H_i.map PowerSeries.C * H_m.map PowerSeries.C = 1 := by
      rw [mat_map_mul PowerSeries.C, hHiH, mat_map_one PowerSeries.C]
    have hB :
        formalGenericSol B * (↑(formalGenericSolUnit B)⁻¹ : Matrix (Fin n) (Fin n) _) = 1 := by
      rw [← coe_formalGenericSolUnit B]; exact Units.mul_inv (formalGenericSolUnit B)
    have hI : H_m.map ι₁ * H_i.map ι₁ = 1 := by rw [mat_map_mul ι₁, hHH, mat_map_one ι₁]
    calc H_m.map ι₁ * formalGenericSol B * H_i.map PowerSeries.C *
          (H_m.map PowerSeries.C * (↑(formalGenericSolUnit B)⁻¹ : Matrix _ _ _) * H_i.map ι₁)
        = H_m.map ι₁ * (formalGenericSol B * ((H_i.map PowerSeries.C * H_m.map PowerSeries.C) *
            (↑(formalGenericSolUnit B)⁻¹ : Matrix _ _ _))) * H_i.map ι₁ := by simp only [mul_assoc]
      _ = 1 := by rw [hC, one_mul, hB, mul_one, hI]
  calc (↑(formalGenericSolUnit A)⁻¹ : Matrix (Fin n) (Fin n) _)
      = (↑(formalGenericSolUnit A)⁻¹ : Matrix (Fin n) (Fin n) _) * (formalGenericSol A * V) := by
          rw [hmul, mul_one]
    _ = V := by rw [← mul_assoc, ← coe_formalGenericSolUnit A, Units.inv_mul, one_mul]

/-- Differential shearing equivalence: if $\delta H = A H - H B$ for
$H \in \mathrm{GL}_n(E_{\mathbb{C}_p})$, then
`HasGenericDiscSolution p A ↔ HasGenericDiscSolution p B`. -/
theorem hasGenericDiscSolution_of_equiv {p : ℕ} [Fact p.Prime] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])}
    (H : (Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p]))ˣ)
    (hH : (H : Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])).map AnalyticElement.eulerDeriv =
      A * (H : Matrix (Fin n) (Fin n) _) - (H : Matrix (Fin n) (Fin n) _) * B) :
    HasGenericDiscSolution p A ↔ HasGenericDiscSolution p B := by
  have hmul_disc : ∀ {M N : Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])⟦X⟧},
      (∀ i k, (M i k).OnOpenDisc 1) → (∀ i k, (N i k).OnOpenDisc 1) →
      ∀ i k, ((M * N) i k).OnOpenDisc 1 := fun hM hN i k ↦ by
    rw [Matrix.mul_apply]; exact PowerSeries.OnOpenDisc.sum fun m _ ↦ (hM i m).mul (hN m k)
  have hι_disc : ∀ M : Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p]),
      ∀ i k, ((M.map genericDiscSeriesHom) i k).OnOpenDisc 1 := fun M i k ↦
    PowerSeries.OnOpenDisc.mem_subring.mp (genericDiscHom (M i k)).2
  have hdir : ∀ {A' B' : Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])}
      (G : (Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p]))ˣ),
      (G : Matrix (Fin n) (Fin n) _).map AnalyticElement.eulerDeriv =
        A' * (G : Matrix (Fin n) (Fin n) _) - (G : Matrix (Fin n) (Fin n) _) * B' →
      HasGenericDiscSolution p B' → HasGenericDiscSolution p A' := by
    intro A' B' G hG hB'
    obtain ⟨hfgs, hinv⟩ := formalGenericSol_of_shearing G hG
    obtain ⟨h1, h2⟩ := (hasGenericDiscSolution_iff_formalGenericSol p B').mp hB'
    rw [hasGenericDiscSolution_iff_formalGenericSol]
    refine ⟨fun i k ↦ ?_, fun i k ↦ ?_⟩
    · rw [hfgs]
      exact hmul_disc (hmul_disc (hι_disc G.val) h1) (fun _ _ ↦ PowerSeries.onOpenDisc_C _) i k
    · rw [hinv]
      exact hmul_disc (hmul_disc (fun _ _ ↦ PowerSeries.onOpenDisc_C _) h2) (hι_disc (G⁻¹).val) i k
  refine ⟨fun hA ↦ hdir H⁻¹ ?_ hA, hdir H hH⟩
  have h0 : (H.val * (H⁻¹).val).map AnalyticElement.eulerDeriv = 0 := by
    rw [Units.mul_inv]; exact Matrix.ext fun i k ↦ by
      by_cases h : i = k <;> simp [h, Derivation.map_one_eq_zero]
  rw [eulerDeriv_matrix_mul, hH, sub_mul, mul_assoc, Units.mul_inv, mul_one] at h0
  have hmulL := congrArg ((H⁻¹).val * ·) (eq_neg_of_add_eq_zero_right h0)
  simpa only [mul_neg, neg_sub, mul_sub, ← mul_assoc, Units.inv_mul, one_mul] using hmulL

private noncomputable def wSubstSeries (R : Type*) [CommRing R] (q : ℕ) : R⟦X⟧ :=
  (1 + PowerSeries.X) ^ q - 1

private lemma constantCoeff_wSubstSeries (R : Type*) [CommRing R] (q : ℕ) :
    PowerSeries.constantCoeff (wSubstSeries R q) = 0 := by
  rcases q with _ | q <;> simp [wSubstSeries]

private lemma hasSubst_wSubstSeries (R : Type*) [CommRing R] (q : ℕ) :
    PowerSeries.HasSubst (wSubstSeries R q) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_wSubstSeries R q)

private lemma psShiftedEulerDeriv_subst_wSubstSeries {R : Type*} [CommRing R] {q : ℕ}
    (hq : 0 < q) (g : R⟦X⟧) :
    psShiftedEulerDeriv R (PowerSeries.subst (wSubstSeries R q) g) =
      (q : R) • PowerSeries.subst (wSubstSeries R q) (psShiftedEulerDeriv R g) := by
  have hsmul : ∀ (c : R) (f : R⟦X⟧), c • f = PowerSeries.C c * f := fun c f ↦ by
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply]; rfl
  have hd1X : ∀ m : ℕ, PowerSeries.derivative ((1 + PowerSeries.X : R⟦X⟧) ^ (m + 1)) =
      ((m + 1 : ℕ) : R) • (1 + PowerSeries.X) ^ m := fun m ↦ by
    induction m with
    | zero =>
      rw [zero_add, pow_one, pow_zero, Nat.cast_one, one_smul, map_add,
        PowerSeries.derivative_one, PowerSeries.derivative_X, zero_add]
    | succ m ih =>
      rw [pow_succ ((1 + PowerSeries.X : R⟦X⟧)) (m + 1), Derivation.leibniz, map_add,
        PowerSeries.derivative_one, PowerSeries.derivative_X, zero_add, smul_eq_mul, smul_eq_mul,
        ih, hsmul, hsmul]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
  have hsub := hasSubst_wSubstSeries R q
  have hdw : PowerSeries.derivative (wSubstSeries R q) =
      (q : R) • (1 + PowerSeries.X) ^ (q - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    simp only [wSubstSeries, map_sub, PowerSeries.derivative_one, sub_zero]
    exact hd1X m
  have h1w : PowerSeries.subst (wSubstSeries R q) (1 + PowerSeries.X : R⟦X⟧) =
      (1 + PowerSeries.X) ^ q := by
    rw [← PowerSeries.coe_substAlgHom hsub, map_add, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hsub]; simp [wSubstSeries]
  have hpow : (1 + PowerSeries.X : R⟦X⟧) * (1 + PowerSeries.X) ^ (q - 1) =
      (1 + PowerSeries.X) ^ q := by
    conv_rhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hq), pow_succ']
  rw [psShiftedEulerDeriv_eq, PowerSeries.derivative_subst hsub, hdw, hsmul,
    psShiftedEulerDeriv_eq, PowerSeries.subst_mul hsub, h1w, hsmul]
  calc (1 + PowerSeries.X) * (PowerSeries.subst (wSubstSeries R q) (PowerSeries.derivative g) *
        (PowerSeries.C (q : R) * (1 + PowerSeries.X) ^ (q - 1)))
      = PowerSeries.C (q : R) * (((1 + PowerSeries.X) * (1 + PowerSeries.X) ^ (q - 1)) *
          PowerSeries.subst (wSubstSeries R q) (PowerSeries.derivative g)) := by ring
    _ = PowerSeries.C (q : R) * ((1 + PowerSeries.X) ^ q *
          PowerSeries.subst (wSubstSeries R q) (PowerSeries.derivative g)) := by rw [hpow]

private lemma sum_intBinom_wSubstSeries (d : ℤ) (q j : ℕ) :
    (∑ m ∈ Finset.range (j + 1), intBinom d m * ((wSubstSeries ℤ q) ^ m).coeff j) =
      intBinom ((q : ℤ) * d) j := by
  have hsub := hasSubst_wSubstSeries ℤ q
  let φ : ℤ⟦X⟧ →* ℤ⟦X⟧ := (PowerSeries.substAlgHom hsub).toRingHom.toMonoidHom
  have hφ_apply : ∀ f : ℤ⟦X⟧, φ f = PowerSeries.subst (wSubstSeries ℤ q) f := fun f ↦
    congr_fun (PowerSeries.coe_substAlgHom hsub) f
  have hφ_u : Units.map φ oneAddXUnitZ = oneAddXUnitZ ^ (q : ℤ) := by
    apply Units.ext
    rw [Units.coe_map, hφ_apply, coe_oneAddXUnitZ, zpow_natCast, Units.val_pow_eq_pow_val,
      coe_oneAddXUnitZ, ← PowerSeries.coe_substAlgHom hsub, map_add, map_one,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_X hsub]; simp [wSubstSeries]
  have hd_eq : PowerSeries.subst (wSubstSeries ℤ q) ((oneAddXUnitZ ^ d : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) =
      ((oneAddXUnitZ ^ ((q : ℤ) * d) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) := by
    rw [← hφ_apply, ← Units.coe_map φ, map_zpow, hφ_u, ← zpow_mul]
  have hc := congrArg (PowerSeries.coeff j) hd_eq
  rw [PowerSeries.coeff_subst_eq_sum_range _ (constantCoeff_wSubstSeries ℤ q) j] at hc
  simpa only [intBinom_def, smul_eq_mul] using hc

private lemma coeff_toAmice_iterate_frobeniusLift {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (p : ℕ) (hp : p ≠ 0) (σ : K →+* K) (hσ : ∀ x, ‖σ x‖ = ‖x‖)
    (h : ℕ) (f : AnalyticElement K) (k : ℤ) :
    (AnalyticElement.toAmice ((AnalyticElement.frobeniusLift p hp σ hσ)^[h] f)).coeff k =
      if ((p ^ h : ℕ) : ℤ) ∣ k then (σ^[h]) ((AnalyticElement.toAmice f).coeff (k / (p ^ h : ℕ)))
      else 0 := by
  induction h generalizing k with
  | zero => simp
  | succ h ih =>
    have hpow_z : ((p ^ (h + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ h : ℕ) : ℤ) := by
      rw [pow_succ', Nat.cast_mul]
    rw [Function.iterate_succ_apply', AnalyticElement.coeff_toAmice_frobeniusLift]
    by_cases hpk : (p : ℤ) ∣ k
    · obtain ⟨m, rfl⟩ := hpk
      have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc ⟨m, rfl⟩).elim, Int.mul_ediv_cancel_left _ hpZ, ih]
      by_cases hph : ((p ^ h : ℕ) : ℤ) ∣ m
      · obtain ⟨d, rfl⟩ := hph
        have hphZ : ((p ^ h : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (pow_ne_zero h hp)
        have hdvd : ((p ^ (h + 1) : ℕ) : ℤ) ∣ (p : ℤ) * (((p ^ h : ℕ) : ℤ) * d) :=
          ⟨d, by rw [hpow_z, mul_assoc]⟩
        have hdiv : ((p : ℤ) * (((p ^ h : ℕ) : ℤ) * d)) / ((p ^ (h + 1) : ℕ) : ℤ) = d := by
          rw [← mul_assoc, ← hpow_z,
            Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (pow_ne_zero _ hp))]
        rw [ite_eq_left_iff.mpr fun hc ↦ (hc ⟨d, rfl⟩).elim, Int.mul_ediv_cancel_left _ hphZ,
          ite_eq_left_iff.mpr fun hc ↦ (hc hdvd).elim, hdiv, Function.iterate_succ_apply']
      · have hndvd : ¬ ((p ^ (h + 1) : ℕ) : ℤ) ∣ (p : ℤ) * m := fun ⟨d, hd⟩ ↦ hph ⟨d, by
          rw [hpow_z, mul_assoc] at hd; exact mul_left_cancel₀ hpZ hd⟩
        rw [ite_eq_right_iff.mpr fun hc ↦ (hph hc).elim,
          ite_eq_right_iff.mpr fun hc ↦ (hndvd hc).elim, map_zero]
    · have hndvd : ¬ ((p ^ (h + 1) : ℕ) : ℤ) ∣ k := fun ⟨d, hd⟩ ↦
        hpk ⟨((p ^ h : ℕ) : ℤ) * d, by rw [hd, hpow_z, mul_assoc]⟩
      rw [ite_eq_right_iff.mpr fun hc ↦ (hpk hc).elim,
        ite_eq_right_iff.mpr fun hc ↦ (hndvd hc).elim]

private lemma genericDiscHom_map_subst_wSubstSeries {L₁ L₂ : Type*}
    [NormedField L₁] [IsUltrametricDist L₁] [CompleteSpace L₁]
    [NormedField L₂] [IsUltrametricDist L₂] [CompleteSpace L₂]
    (q : ℕ) (hq : 0 < q) (ψ : AnalyticElement L₁ →+* AnalyticElement L₂) (ψ₀ : L₁ →+* L₂)
    (hψ_coeff : ∀ (f : AnalyticElement L₁) (k : ℤ),
      (AnalyticElement.toAmice (ψ f)).coeff k =
        if (q : ℤ) ∣ k then ψ₀ ((AnalyticElement.toAmice f).coeff (k / (q : ℤ))) else 0)
    (f : AnalyticElement L₁) :
    PowerSeries.subst (wSubstSeries (AnalyticElement L₂) q)
        (PowerSeries.map ψ (genericDiscHom f : (AnalyticElement L₁)⟦X⟧)) =
      (genericDiscHom (ψ f) : (AnalyticElement L₂)⟦X⟧) := by
  refine PowerSeries.ext fun j ↦ AnalyticElement.toAmice_injective (AmiceRing.ext fun k ↦ ?_)
  rw [PowerSeries.coeff_subst_eq_sum_range _ (constantCoeff_wSubstSeries _ q) j,
    coeff_genericDiscHom, toAmice_analyticScaledHasse, coeff_scaledHasse, hψ_coeff]
  have hsum_amice : ∀ (m_lim : ℕ) (F : ℕ → AnalyticElement L₂),
      (AnalyticElement.toAmice (∑ m ∈ Finset.range m_lim, F m)).coeff k =
        ∑ m ∈ Finset.range m_lim, (AnalyticElement.toAmice (F m)).coeff k := fun m_lim F ↦ by
    induction m_lim with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, map_add, AmiceRing.coeff_add, Finset.sum_range_succ, ih]
  rw [hsum_amice]
  have hw_int : ∀ m : ℕ, ((wSubstSeries (AnalyticElement L₂) q) ^ m).coeff j =
      (((wSubstSeries ℤ q ^ m).coeff j : ℤ) : AnalyticElement L₂) := fun m ↦ by
    have hmap : PowerSeries.map (Int.castRingHom (AnalyticElement L₂)) (wSubstSeries ℤ q ^ m) =
        wSubstSeries (AnalyticElement L₂) q ^ m := by simp [wSubstSeries, map_pow, map_sub, map_add]
    rw [← hmap, PowerSeries.coeff_map, Int.coe_castRingHom]
  have hint_mul : ∀ (z : ℤ) (g : AnalyticElement L₂),
      (AnalyticElement.toAmice ((z : AnalyticElement L₂) * g)).coeff k =
        (z : L₂) * (AnalyticElement.toAmice g).coeff k := fun z g ↦ by
    rw [show (z : AnalyticElement L₂) * g = (z : L₂) • g by rw [Algebra.smul_def, map_intCast],
      map_smul, AmiceRing.coeff_smul]
  by_cases hqk : (q : ℤ) ∣ k
  · obtain ⟨d, rfl⟩ := hqk
    have hqZ : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne'
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc ⟨d, rfl⟩).elim, Int.mul_ediv_cancel_left _ hqZ]
    have hterm : ∀ m ∈ Finset.range (j + 1),
        (AnalyticElement.toAmice ((PowerSeries.map ψ (genericDiscHom f)).coeff m •
          ((wSubstSeries (AnalyticElement L₂) q) ^ m).coeff j)).coeff ((q : ℤ) * d) =
        ((intBinom d m * ((wSubstSeries ℤ q) ^ m).coeff j : ℤ) : L₂) *
          ψ₀ ((AnalyticElement.toAmice f).coeff d) := fun m _ ↦ by
      rw [smul_eq_mul, PowerSeries.coeff_map, coeff_genericDiscHom, hw_int, mul_comm, hint_mul,
        hψ_coeff, ite_eq_left_iff.mpr fun hc ↦ (hc ⟨d, rfl⟩).elim, Int.mul_ediv_cancel_left _ hqZ,
        toAmice_analyticScaledHasse, coeff_scaledHasse, map_mul, map_intCast, Int.cast_mul]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Int.cast_sum, sum_intBinom_wSubstSeries d q]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (hqk hc).elim, mul_zero]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [smul_eq_mul, PowerSeries.coeff_map, coeff_genericDiscHom, hw_int, mul_comm, hint_mul,
      hψ_coeff, ite_eq_right_iff.mpr fun hc ↦ (hqk hc).elim, mul_zero]

private lemma formalGenericSol_nsmul_map_eq_subst {L₁ L₂ : Type*}
    [NormedField L₁] [IsUltrametricDist L₁] [CompleteSpace L₁] [CharZero L₁]
    [NormedField L₂] [IsUltrametricDist L₂] [CompleteSpace L₂] [CharZero L₂]
    {n q : ℕ} (hq : 0 < q) (ψ : AnalyticElement L₁ →+* AnalyticElement L₂) (ψ₀ : L₁ →+* L₂)
    (hψ_coeff : ∀ (f : AnalyticElement L₁) (k : ℤ),
      (AnalyticElement.toAmice (ψ f)).coeff k =
        if (q : ℤ) ∣ k then ψ₀ ((AnalyticElement.toAmice f).coeff (k / (q : ℤ))) else 0)
    (A : Matrix (Fin n) (Fin n) (AnalyticElement L₁)) :
    formalGenericSol ((q : AnalyticElement L₂) • A.map ψ) =
      ((formalGenericSol A).map (PowerSeries.map ψ)).map
        (PowerSeries.subst (wSubstSeries (AnalyticElement L₂) q)) ∧
    (↑(formalGenericSolUnit ((q : AnalyticElement L₂) • A.map ψ))⁻¹ :
        Matrix (Fin n) (Fin n) (AnalyticElement L₂)⟦X⟧) =
      (((↑(formalGenericSolUnit A)⁻¹ : Matrix (Fin n) (Fin n) (AnalyticElement L₁)⟦X⟧).map
        (PowerSeries.map ψ)).map (PowerSeries.subst (wSubstSeries (AnalyticElement L₂) q))) := by
  have hsub := hasSubst_wSubstSeries (AnalyticElement L₂) q
  let Φ : (AnalyticElement L₁)⟦X⟧ →+* (AnalyticElement L₂)⟦X⟧ :=
    (PowerSeries.substAlgHom hsub).toRingHom.comp (PowerSeries.map ψ)
  have hΦ_apply : ∀ g : (AnalyticElement L₁)⟦X⟧,
      Φ g = PowerSeries.subst (wSubstSeries (AnalyticElement L₂) q) (PowerSeries.map ψ g) :=
    fun g ↦ congr_fun (PowerSeries.coe_substAlgHom hsub) (PowerSeries.map ψ g)
  have hps_map : ∀ g : (AnalyticElement L₁)⟦X⟧,
      psShiftedEulerDeriv (AnalyticElement L₂) (PowerSeries.map ψ g) =
        PowerSeries.map ψ (psShiftedEulerDeriv (AnalyticElement L₁) g) := fun g ↦ by
    ext k; simp [coeff_psShiftedEulerDeriv]
  let W : Matrix (Fin n) (Fin n) (AnalyticElement L₂)⟦X⟧ := (formalGenericSol A).map Φ
  have hW_ode : matShiftedEulerDeriv W =
      ((q : AnalyticElement L₂) • A.map ψ).map (Subtype.val ∘ genericDiscHom) * W := by
    have hstep1 : matShiftedEulerDeriv W =
        (q : AnalyticElement L₂) • (matShiftedEulerDeriv (formalGenericSol A)).map Φ :=
      Matrix.ext fun i k ↦ by
        simp only [W, matShiftedEulerDeriv_apply, Matrix.map_apply, Matrix.smul_apply, hΦ_apply,
          psShiftedEulerDeriv_subst_wSubstSeries hq, hps_map]
    have hstep2 : (A.map (Subtype.val ∘ genericDiscHom)).map Φ =
        (A.map ψ).map (Subtype.val ∘ genericDiscHom) :=
      Matrix.ext fun i k ↦ by
        rw [Matrix.map_apply, Matrix.map_apply, hΦ_apply]
        exact genericDiscHom_map_subst_wSubstSeries q hq ψ ψ₀ hψ_coeff (A i k)
    rw [hstep1, matShiftedEulerDeriv_formalGenericSol, ← mat_map_mul Φ, hstep2, ← smul_mul_assoc]
    congr 1; exact Matrix.ext fun i k ↦ by
      simp only [Matrix.smul_apply, Matrix.map_apply, Function.comp_apply]
      ext m; simp [smul_eq_mul, map_natCast]
  have hW0 : matEvalZero W = 1 := Matrix.ext fun i k ↦ by
    rw [matEvalZero_apply, show W i k = Φ (formalGenericSol A i k) from rfl, hΦ_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_subst_eq_sum_range _ (constantCoeff_wSubstSeries (AnalyticElement L₂) q) 0,
      Finset.sum_range_one, pow_zero, PowerSeries.coeff_one]
    simp only [↓reduceIte, smul_eq_mul, mul_one, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, ← matEvalZero_apply, matEvalZero_formalGenericSol]
    by_cases h : i = k <;> simp [Matrix.one_apply, h]
  have hfgs : formalGenericSol ((q : AnalyticElement L₂) • A.map ψ) = W := by
    have h := eq_formalGenericSol_mul_of_matShiftedEulerDeriv hW_ode
    rwa [hW0, mat_map_one PowerSeries.C, mul_one, eq_comm] at h
  have hW_map : W = ((formalGenericSol A).map (PowerSeries.map ψ)).map
      (PowerSeries.subst (wSubstSeries (AnalyticElement L₂) q)) :=
    Matrix.ext fun i k ↦ hΦ_apply _
  have hmul : formalGenericSol ((q : AnalyticElement L₂) • A.map ψ) *
      ((↑(formalGenericSolUnit A)⁻¹ : Matrix (Fin n) (Fin n) _).map Φ) = 1 := by
    rw [hfgs, mat_map_mul Φ, ← coe_formalGenericSolUnit A, Units.mul_inv, mat_map_one Φ]
  refine ⟨hfgs.trans hW_map, ?_⟩
  have hinv_Φ : (↑(formalGenericSolUnit ((q : AnalyticElement L₂) • A.map ψ))⁻¹ :
      Matrix (Fin n) (Fin n) _) =
      ((↑(formalGenericSolUnit A)⁻¹ : Matrix (Fin n) (Fin n) _).map Φ) := by
    calc (↑(formalGenericSolUnit ((q : AnalyticElement L₂) • A.map ψ))⁻¹ : Matrix (Fin n) (Fin n) _)
        = (↑(formalGenericSolUnit ((q : AnalyticElement L₂) • A.map ψ))⁻¹ :
            Matrix (Fin n) (Fin n) _) *
            (formalGenericSol ((q : AnalyticElement L₂) • A.map ψ) *
              ((↑(formalGenericSolUnit A)⁻¹ : Matrix (Fin n) (Fin n) _).map Φ)) := by
            rw [hmul, mul_one]
      _ = ((↑(formalGenericSolUnit A)⁻¹ : Matrix (Fin n) (Fin n) _).map Φ) := by
            rw [← mul_assoc, ← coe_formalGenericSolUnit, Units.inv_mul, one_mul]
  exact hinv_Φ.trans (Matrix.ext fun i k ↦ hΦ_apply _)

private lemma exists_pos_onOpenDisc_formalGenericSol {p : ℕ} [Fact p.Prime] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ ≤ 1 ∧
      (∀ i k : Fin n, (formalGenericSol A i k).OnOpenDisc R₀) ∧
      (∀ i k : Fin n, ((↑(formalGenericSolUnit A)⁻¹ :
        Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])⟦X⟧) i k).OnOpenDisc R₀) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  let M : ℝ := max 1 (matMaxNorm A)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hiter : ∀ j : ℕ, matMaxNorm (christolIterMat A j) ≤ M ^ j := fun j ↦ by
    induction j with
    | zero => simpa using matMaxNorm_one_le
    | succ j ih =>
      rw [christolIterMat_succ]
      have hd : matMaxNorm ((christolIterMat A j).map AnalyticElement.eulerDeriv) ≤ M ^ (j + 1) :=
        ((matMaxNorm_le_iff (matMaxNorm_nonneg _)).mpr fun i k ↦
          (AnalyticElement.norm_eulerDeriv_le _).trans
            (norm_entry_le_matMaxNorm (christolIterMat A j) i k)).trans
          (ih.trans (pow_le_pow_right₀ hM1 (Nat.le_succ j)))
      have hj1 : matMaxNorm
          ((j : AnalyticElement ℂ_[p]) • (1 : Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p]))) ≤
            1 := (matMaxNorm_le_iff zero_le_one).mpr fun i k ↦ by
          by_cases h : i = k
          · subst h; simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
            exact IsUltrametricDist.norm_natCast_le_one _ j
          · simp [h]
      have hsubM : matMaxNorm (A - (j : AnalyticElement ℂ_[p]) • 1) ≤ M :=
        (matMaxNorm_sub_le_max _ _).trans (max_le (le_max_right _ _) (hj1.trans hM1))
      exact (matMaxNorm_add_le_max _ _).trans (max_le hd (by
        rw [pow_succ]; exact (matMaxNorm_mul_le _ _).trans
          (mul_le_mul ih hsubM (matMaxNorm_nonneg _) (pow_nonneg hM0 j))))
  let C_A : ℝ := (p : ℝ) ^ (1 / ((p : ℝ) - 1)) * M
  have hC1 : 1 ≤ C_A := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hp1.le (by positivity)) hM1
  have hC_pos : 0 < C_A := zero_lt_one.trans_le hC1
  let U := formalGenericSol A
  let V : Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])⟦X⟧ := ↑(formalGenericSolUnit A)⁻¹
  have hU_bd : ∀ j : ℕ, matMaxNorm (Matrix.of fun i k ↦ (U i k).coeff j) ≤ C_A ^ j := fun j ↦ by
    refine (matMaxNorm_le_iff (pow_nonneg hC_pos.le j)).mpr fun i k ↦ ?_
    rw [Matrix.of_apply, coeff_formalGenericSol, norm_mul, norm_inv, norm_natCast_padic_analytic]
    have hinv_le : ‖(j.factorial : ℚ_[p])‖⁻¹ ≤ ((p : ℝ) ^ (1 / ((p : ℝ) - 1))) ^ j :=
      (inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Padic.rpow_neg_div_le_norm_factorial (p := p) j)).trans_eq (by
        rw [Real.rpow_neg (by positivity), inv_inv, ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity)]; congr 1; ring)
    rw [show C_A ^ j = ((p : ℝ) ^ (1 / ((p : ℝ) - 1))) ^ j * M ^ j from mul_pow _ _ j]
    exact mul_le_mul hinv_le ((norm_entry_le_matMaxNorm _ i k).trans (hiter j))
      (norm_nonneg _) (by positivity)
  have hUV : U * V = 1 := by
    dsimp [U, V]; rw [← coe_formalGenericSolUnit A]; exact Units.mul_inv (formalGenericSolUnit A)
  have hV_bd : ∀ j : ℕ, matMaxNorm (Matrix.of fun i k ↦ (V i k).coeff j) ≤ C_A ^ j := fun j ↦ by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | j
      · have hV0 : matEvalZero V = 1 := by
          have h0 := congrArg matEvalZero hUV
          rwa [matEvalZero_mul, matEvalZero_formalGenericSol, one_mul, matEvalZero_one] at h0
        refine (matMaxNorm_le_iff zero_le_one).mpr fun i k ↦ ?_
        rw [Matrix.of_apply, PowerSeries.coeff_zero_eq_constantCoeff, ← matEvalZero_apply, hV0]
        by_cases h : i = k <;> simp [Matrix.one_apply, h]
      · refine (matMaxNorm_le_iff (pow_nonneg hC_pos.le (j + 1))).mpr fun i k ↦ ?_
        have h0 := congrArg (PowerSeries.coeff (j + 1)) (congr_fun (congr_fun hUV i) k)
        have h1_zero : ((1 : Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])⟦X⟧) i k).coeff
            (j + 1) = 0 := by by_cases h : i = k <;> simp [Matrix.one_apply, h]
        rw [h1_zero, Matrix.mul_apply, map_sum] at h0
        simp_rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h0
        rw [Finset.sum_comm, Finset.sum_range_succ' _ (j + 1)] at h0
        have hhead :
            ∑ x : Fin n, (U i x).coeff 0 * (V x k).coeff (j + 1) = (V i k).coeff (j + 1) := by
          rw [Finset.sum_eq_single i (fun b _ hb ↦ ?_) (by simp)]
          · rw [PowerSeries.coeff_zero_eq_constantCoeff, ← matEvalZero_apply,
              matEvalZero_formalGenericSol, Matrix.one_apply_eq, one_mul]
          · rw [PowerSeries.coeff_zero_eq_constantCoeff, ← matEvalZero_apply,
              matEvalZero_formalGenericSol, Matrix.one_apply_ne' hb, zero_mul]
        rw [Nat.sub_zero, hhead, add_comm] at h0
        rw [Matrix.of_apply, eq_neg_of_add_eq_zero_left h0, norm_neg]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hC_pos.le _)
          fun a ha ↦ IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hC_pos.le _)
          fun m _ ↦ ?_
        have haj : a < j + 1 := Finset.mem_range.mp ha
        rw [Nat.succ_sub_succ_eq_sub, norm_mul]
        exact (mul_le_mul ((matMaxNorm_le_iff (pow_nonneg hC_pos.le _)).mp (hU_bd (a + 1)) i m)
          ((matMaxNorm_le_iff (pow_nonneg hC_pos.le _)).mp (ih (j - a) (by omega)) m k)
          (norm_nonneg _) (pow_nonneg hC_pos.le _)).trans_eq
          (by rw [← pow_add, show a + 1 + (j - a) = j + 1 by omega])
  have hconv : ∀ F : (AnalyticElement ℂ_[p])⟦X⟧,
      (∀ j : ℕ, ‖F.coeff j‖ ≤ C_A ^ j) → F.OnOpenDisc C_A⁻¹ := fun F hF ↦
    PowerSeries.onOpenDisc_iff_forall_hasGaussNorm.mpr fun r hr0 hrC ↦
      ⟨1, Set.forall_mem_range.mpr fun j ↦ by
        have hcr : C_A * r ≤ 1 :=
          ((mul_lt_mul_of_pos_left hrC hC_pos).trans_eq (mul_inv_cancel₀ hC_pos.ne')).le
        exact (mul_le_mul_of_nonneg_right (hF j) (pow_nonneg hr0.le j)).trans
          ((mul_pow C_A r j).symm.trans_le (pow_le_one₀ (mul_nonneg hC_pos.le hr0.le) hcr))⟩
  exact ⟨C_A⁻¹, inv_pos.mpr hC_pos, inv_le_one_of_one_le₀ hC1,
    fun i k ↦ hconv _ fun j ↦ (matMaxNorm_le_iff (pow_nonneg hC_pos.le j)).mp (hU_bd j) i k,
    fun i k ↦ hconv _ fun j ↦ (matMaxNorm_le_iff (pow_nonneg hC_pos.le j)).mp (hV_bd j) i k⟩

private lemma norm_coeff_subst_mul_pow_le {R : Type*} [NormedField R] [IsUltrametricDist R]
    {f w : R⟦X⟧} {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) (hw0 : w.constantCoeff = 0)
    (hw_rest : w.IsRestricted s) (hw_gn : w.gaussNorm norm s ≤ r)
    (hf : f.HasGaussNorm norm r) (k : ℕ) :
    ‖PowerSeries.coeff k (PowerSeries.subst w f)‖ * s ^ k ≤ f.gaussNorm norm r := by
  have hpow : ∀ a : ℕ, (w ^ a).gaussNorm norm s ≤ r ^ a := fun a ↦ by
    induction a with
    | zero =>
      have h1 := congrArg NNReal.toReal (TauCeti.PowerSeries.gaussValuation (R := R) hs).map_one
      rw [TauCeti.PowerSeries.coe_gaussValuation, Subring.coe_one, NNReal.coe_one] at h1
      rw [pow_zero, pow_zero, h1]
    | succ a iha =>
      rw [pow_succ, TauCeti.PowerSeries.gaussNorm_mul_of_isRestricted hs (hw_rest.pow a) hw_rest,
        pow_succ]
      exact mul_le_mul iha hw_gn (PowerSeries.gaussNorm_nonneg norm s _ norm_nonneg)
        (pow_nonneg hr a)
  rw [PowerSeries.coeff_subst_eq_sum_range f hw0 k]
  have hbd : ∀ a ∈ Finset.range (k + 1),
      ‖f.coeff a • (w ^ a).coeff k‖ * s ^ k ≤ f.gaussNorm norm r := fun a _ ↦ by
    rw [smul_eq_mul, norm_mul, mul_assoc]
    have h1 := (PowerSeries.le_gaussNorm norm s _
      (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted (hw_rest.pow a)) k).trans (hpow a)
    exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans
      (PowerSeries.le_gaussNorm norm r f hf a)
  have hsum := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (PowerSeries.gaussNorm_nonneg norm r f norm_nonneg)
      (inv_nonneg.mpr (pow_nonneg hs.le k)))
    fun a ha ↦ (le_mul_inv_iff₀ (pow_pos hs k)).mpr (hbd a ha)
  exact mul_le_of_le_div₀ (PowerSeries.gaussNorm_nonneg norm r f norm_nonneg)
    (pow_nonneg hs.le k) (by simpa [div_eq_mul_inv] using hsum)

private lemma gaussNorm_wSubstSeries_pow_le {p : ℕ} [Fact p.Prime] {h : ℕ} (hh : 0 < h)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    (wSubstSeries (AnalyticElement ℂ_[p]) (p ^ h)).gaussNorm norm s ≤
      max (s ^ p) ((p : ℝ)⁻¹ * s) := by
  have hp : p.Prime := Fact.out
  have hpoly : ∀ q : ℕ, wSubstSeries (AnalyticElement ℂ_[p]) q =
      (((1 + Polynomial.X : (AnalyticElement ℂ_[p])[X]) ^ q - 1 : _[X]) :
        (AnalyticElement ℂ_[p])⟦X⟧) := fun q ↦ by
    simp [wSubstSeries, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_add]
  have hrest : ∀ (q : ℕ) (r : ℝ), (wSubstSeries (AnalyticElement ℂ_[p]) q).IsRestricted r :=
    fun q r ↦ by rw [hpoly q]; exact TauCeti.PowerSeries.isRestricted_polynomial _
  have hbase : ∀ {t : ℝ}, 0 ≤ t → t < 1 →
      (wSubstSeries (AnalyticElement ℂ_[p]) p).gaussNorm norm t ≤
        max (t ^ p) ((p : ℝ)⁻¹ * t) := fun {t} ht0 ht1 ↦ by
    rw [PowerSeries.gaussNorm_eq]; refine ciSup_le fun k ↦ ?_
    rw [hpoly p, Polynomial.coeff_coe, Polynomial.coeff_sub, Polynomial.coeff_one_add_X_pow,
      Polynomial.coeff_one]
    by_cases hk0 : k = 0
    · subst hk0; simp [ht0]
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hk0 hc).elim, sub_zero]
      by_cases hkp : k = p
      · subst hkp; simp
      · by_cases hlt : k < p
        · have hdvd : (p : ℤ) ∣ (p.choose k : ℤ) :=
            Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self hk0 hlt)
          have hnc : ‖(p.choose k : AnalyticElement ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
            rw [norm_natCast_padic_analytic]
            simpa [zpow_neg_one] using
              (Padic.norm_int_le_pow_iff_dvd (p := p) (p.choose k : ℤ) 1).mpr (by simpa using hdvd)
          have htk : t ^ k ≤ t :=
            (pow_le_pow_of_le_one ht0 ht1.le (Nat.one_le_iff_ne_zero.mpr hk0)).trans_eq (pow_one t)
          exact (mul_le_mul hnc htk (pow_nonneg ht0 k) (by positivity)).trans (le_max_right _ _)
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, norm_zero, zero_mul]
          exact le_max_of_le_left (pow_nonneg ht0 p)
  let φ : ℝ → ℝ := fun t ↦ max (t ^ p) ((p : ℝ)⁻¹ * t)
  have hφ_le : ∀ {t : ℝ}, 0 ≤ t → t < 1 → φ t ≤ t := fun {t} ht0 ht1 ↦
    max_le ((pow_le_pow_of_le_one ht0 ht1.le hp.pos).trans_eq (pow_one t))
      (mul_le_of_le_one_left ht0 (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  induction m with
  | zero => rw [pow_one]; exact hbase hs0 hs1
  | succ m ih =>
    have hcomp : wSubstSeries (AnalyticElement ℂ_[p]) (p ^ (m + 1 + 1)) =
        PowerSeries.subst (wSubstSeries (AnalyticElement ℂ_[p]) (p ^ (m + 1)))
          (wSubstSeries (AnalyticElement ℂ_[p]) p) := by
      have hsub := hasSubst_wSubstSeries (AnalyticElement ℂ_[p]) (p ^ (m + 1))
      rw [← PowerSeries.coe_substAlgHom hsub]
      change (1 + PowerSeries.X : (AnalyticElement ℂ_[p])⟦X⟧) ^ (p ^ (m + 1 + 1)) - 1 =
        PowerSeries.substAlgHom hsub ((1 + PowerSeries.X : (AnalyticElement ℂ_[p])⟦X⟧) ^ p - 1)
      rw [map_sub, map_one, map_pow, map_add, map_one, PowerSeries.coe_substAlgHom,
        PowerSeries.subst_X hsub]; simp [wSubstSeries, ← pow_mul, ← pow_succ]
    set t := (wSubstSeries (AnalyticElement ℂ_[p]) (p ^ (m + 1))).gaussNorm norm s
    have ht0 : 0 ≤ t := PowerSeries.gaussNorm_nonneg norm s _ norm_nonneg
    have ht_le : t ≤ φ s := ih (Nat.succ_pos m)
    have ht1 : t < 1 := ht_le.trans_lt ((hφ_le hs0 hs1).trans_lt hs1)
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · rw [PowerSeries.gaussNorm_eq]; refine ciSup_le fun k ↦ ?_
      rcases k with _ | k
      · simp [constantCoeff_wSubstSeries, hp.ne_zero]
      · simp [zero_pow (Nat.succ_ne_zero k)]
    · rw [hcomp, PowerSeries.gaussNorm_eq]
      refine (ciSup_le fun k ↦ norm_coeff_subst_mul_pow_le hs_pos ht0
        (constantCoeff_wSubstSeries _ _) (hrest _ s) le_rfl
        (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted (hrest _ t)) k).trans
        ((hbase ht0 ht1).trans (max_le_max (pow_le_pow_left₀ ht0 (ht_le.trans (hφ_le hs0 hs1)) p)
          (mul_le_mul_of_nonneg_left (ht_le.trans (hφ_le hs0 hs1)) (by positivity))))

/-- **Dwork's Frobenius radius-boosting theorem**: if $A \in M_n(E_K)$ admits an invertible
shearing matrix $H \in \mathrm{GL}_n(E_{\mathbb{C}_p})$ satisfying
$\delta H = A H - p^h H A^{\varphi^h}$ ($h > 0$), then $\delta U = A U$ has an invertible
generic-disc solution on $D(t, 1^-)$. -/
theorem hasGenericDiscSolution_of_frobeniusEquiv {p : ℕ} [Fact p.Prime]
    {K : IntermediateField ℚ_[p] ℂ_[p]} {n h : ℕ} (hh : 0 < h) [CompleteSpace K]
    (σ : K →+* K) (hσ : ∀ x : K, ‖σ x‖ = ‖x‖)
    {A : Matrix (Fin n) (Fin n) (AnalyticElement K)}
    {H : (Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p]))ˣ}
    (hH : (H : Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])).map AnalyticElement.eulerDeriv =
      A.map (analyticToPadicComplex K) * (H : Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])) -
        ((p : AnalyticElement ℂ_[p]) ^ h) •
          ((H : Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])) *
            (A.map ((AnalyticElement.frobeniusLift p (Fact.out : p.Prime).ne_zero σ hσ)^[h])).map
              (analyticToPadicComplex K))) :
    HasGenericDiscSolution p (A.map (analyticToPadicComplex K)) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  set A_Cp := A.map (analyticToPadicComplex K)
  let φ_h : AnalyticElement K →+* AnalyticElement K :=
    (AnalyticElement.frobeniusLift p hp.ne_zero σ hσ) ^ h
  let σ_h : K →+* K := σ ^ h
  let ψ : AnalyticElement K →+* AnalyticElement ℂ_[p] := (analyticToPadicComplex K).comp φ_h
  have hφ_norm : ∀ (m : ℕ) (x : AnalyticElement K),
      ‖((AnalyticElement.frobeniusLift p hp.ne_zero σ hσ)^[m]) x‖ = ‖x‖ := fun m x ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', AnalyticElement.norm_frobeniusLift, ih]
  have hψ_norm : ∀ x : AnalyticElement K, ‖ψ x‖ = ‖x‖ := fun x ↦ by
    change ‖analyticToPadicComplex K (φ_h x)‖ = ‖x‖
    rw [norm_analyticToPadicComplex, RingHom.coe_pow]; exact hφ_norm h x
  have hι_norm : ∀ x : AnalyticElement K, ‖analyticToPadicComplex K x‖ = ‖x‖ :=
    norm_analyticToPadicComplex K
  have hι_sol := formalGenericSol_nsmul_map_eq_subst one_pos (analyticToPadicComplex K)
    (algebraMap K ℂ_[p]) (fun f k ↦ by
      rw [coeff_toAmice_analyticToPadicComplex]; simp) A
  have hX_subst : ∀ g : (AnalyticElement ℂ_[p])⟦X⟧,
      PowerSeries.subst (wSubstSeries (AnalyticElement ℂ_[p]) 1) g = g := fun g ↦ by
    have hw1 : wSubstSeries (AnalyticElement ℂ_[p]) 1 = PowerSeries.X := by simp [wSubstSeries]
    refine PowerSeries.ext fun k ↦ ?_
    rw [hw1, PowerSeries.coeff_subst_eq_sum_range g (by simp) k]
    rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [PowerSeries.coeff_X_pow, hb.symm])
      (fun hk ↦ (hk (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim)]
    simp [PowerSeries.coeff_X_pow]
  have hfgs_ι : formalGenericSol A_Cp =
      (formalGenericSol A).map (PowerSeries.map (analyticToPadicComplex K)) := by
    have h1 := hι_sol.1; rw [Nat.cast_one, one_smul] at h1
    exact h1.trans (Matrix.ext fun i k ↦ hX_subst _)
  have hinv_ι : (↑(formalGenericSolUnit A_Cp)⁻¹ : Matrix (Fin n) (Fin n) _) =
      (↑(formalGenericSolUnit A)⁻¹ : Matrix (Fin n) (Fin n) _).map
        (PowerSeries.map (analyticToPadicComplex K)) := by
    have h2 := hι_sol.2; rw [Nat.cast_one, one_smul] at h2
    exact h2.trans (Matrix.ext fun i k ↦ hX_subst _)
  have hψ_sol := formalGenericSol_nsmul_map_eq_subst (pow_pos hp.pos h) ψ
    ((algebraMap K ℂ_[p]).comp σ_h) (fun f k ↦ by
      change (AnalyticElement.toAmice (analyticToPadicComplex K (φ_h f))).coeff k = _
      rw [coeff_toAmice_analyticToPadicComplex,
        show (φ_h : AnalyticElement K → AnalyticElement K) =
          (AnalyticElement.frobeniusLift p hp.ne_zero σ hσ)^[h] from RingHom.coe_pow _ h,
        coeff_toAmice_iterate_frobeniusLift]
      split_ifs <;> simp [σ_h, RingHom.coe_pow]) A
  let B := ((p ^ h : ℕ) : AnalyticElement ℂ_[p]) • A.map ψ
  have hH_B : (H : Matrix (Fin n) (Fin n) _).map AnalyticElement.eulerDeriv =
      A_Cp * (H : Matrix (Fin n) (Fin n) _) - (H : Matrix (Fin n) (Fin n) _) * B := by
    have hmap_eq : (A.map ((AnalyticElement.frobeniusLift p hp.ne_zero σ hσ)^[h])).map
        (analyticToPadicComplex K) = A.map ψ :=
      Matrix.ext fun i k ↦ by simp [ψ, φ_h, RingHom.coe_pow]
    rw [hH, hmap_eq, ← Matrix.mul_smul, ← Nat.cast_pow]
  obtain ⟨hfgs_sh, hinv_sh⟩ := formalGenericSol_of_shearing H hH_B
  let boost : ℝ → ℝ := fun R ↦ min 1 (min ((p : ℝ) * R) (R ^ (1 / (p : ℝ))))
  let P_rad : ℝ → Prop := fun R ↦
    (∀ i k : Fin n, (formalGenericSol A_Cp i k).OnOpenDisc R) ∧
    (∀ i k : Fin n, ((↑(formalGenericSolUnit A_Cp)⁻¹ :
      Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])⟦X⟧) i k).OnOpenDisc R)
  have hsubst_boost : ∀ {R : ℝ}, 0 < R → ∀ g : (AnalyticElement K)⟦X⟧,
      (PowerSeries.map (analyticToPadicComplex K) g).OnOpenDisc R →
      PowerSeries.OnOpenDisc (boost R)
        (PowerSeries.subst (wSubstSeries (AnalyticElement ℂ_[p]) (p ^ h))
          (PowerSeries.map ψ g)) := by
    intro R hR0 g hg
    have hgψ : (PowerSeries.map ψ g).OnOpenDisc R :=
      PowerSeries.onOpenDisc_iff.mpr fun r hr0 hrR ↦ by
        rw [PowerSeries.isRestricted_iff']
        simpa [PowerSeries.coeff_map, hψ_norm, hι_norm] using
          (PowerSeries.isRestricted_iff' r _).mp (PowerSeries.onOpenDisc_iff.mp hg r hr0 hrR)
    refine PowerSeries.onOpenDisc_iff_forall_hasGaussNorm.mpr fun s hs0 hs_lt ↦ ?_
    have hs1 : s < 1 := hs_lt.trans_le (min_le_left _ _)
    have hs_min : s < min ((p : ℝ) * R) (R ^ (1 / (p : ℝ))) := hs_lt.trans_le (min_le_right _ _)
    have hsp : s ^ p < R := by
      calc s ^ p = s ^ (p : ℝ) := (Real.rpow_natCast s p).symm
        _ < (R ^ (1 / (p : ℝ))) ^ (p : ℝ) :=
            Real.rpow_lt_rpow hs0.le (hs_min.trans_le (min_le_right _ _)) (by positivity)
        _ = R := by rw [← Real.rpow_mul hR0.le, one_div_mul_cancel (by positivity), Real.rpow_one]
    have hps : (p : ℝ)⁻¹ * s < R :=
      (inv_mul_lt_iff₀ (by positivity)).mpr (hs_min.trans_le (min_le_left _ _))
    obtain ⟨r, hgn_r, hrR⟩ := exists_between
      ((gaussNorm_wSubstSeries_pow_le hh hs0.le hs1).trans_lt (max_lt hsp hps))
    have hr0 : 0 < r := lt_of_le_of_lt (PowerSeries.gaussNorm_nonneg norm s _ norm_nonneg) hgn_r
    have hw_rest : (wSubstSeries (AnalyticElement ℂ_[p]) (p ^ h)).IsRestricted s := by
      rw [show wSubstSeries (AnalyticElement ℂ_[p]) (p ^ h) =
        (((1 + Polynomial.X : (AnalyticElement ℂ_[p])[X]) ^ (p ^ h) - 1 : _[X]) : _⟦X⟧) by
        simp [wSubstSeries, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_add]]
      exact TauCeti.PowerSeries.isRestricted_polynomial _
    exact ⟨(PowerSeries.map ψ g).gaussNorm norm r, Set.forall_mem_range.mpr fun k ↦
      norm_coeff_subst_mul_pow_le hs0 hr0.le (constantCoeff_wSubstSeries _ _) hw_rest hgn_r.le
        (PowerSeries.onOpenDisc_iff_forall_hasGaussNorm.mp hgψ r hr0 hrR) k⟩
  have hstep_P : ∀ {R : ℝ}, 0 < R → P_rad R → P_rad (boost R) := by
    intro R hR0 ⟨hU, hV⟩
    have hmul_R : ∀ {M N : Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])⟦X⟧},
        (∀ i k, (M i k).OnOpenDisc (boost R)) → (∀ i k, (N i k).OnOpenDisc (boost R)) →
        ∀ i k, ((M * N) i k).OnOpenDisc (boost R) := fun hM hN i k ↦ by
      rw [Matrix.mul_apply]; exact PowerSeries.OnOpenDisc.sum fun m _ ↦ (hM i m).mul (hN m k)
    have hι_R : ∀ M : Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p]),
        ∀ i k, ((M.map genericDiscSeriesHom) i k).OnOpenDisc (boost R) := fun M i k ↦
      (PowerSeries.OnOpenDisc.mem_subring.mp (genericDiscHom (M i k)).2).mono (min_le_left _ _)
    have hHB : ∀ i k, ((formalGenericSol B) i k).OnOpenDisc (boost R) := fun i k ↦ by
      rw [hψ_sol.1, Matrix.map_apply, Matrix.map_apply]
      exact hsubst_boost hR0 _ (by simpa [hfgs_ι] using hU i k)
    have hVB : ∀ i k, ((↑(formalGenericSolUnit B)⁻¹ :
        Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])⟦X⟧) i k).OnOpenDisc (boost R) := fun i k ↦ by
      rw [hψ_sol.2, Matrix.map_apply, Matrix.map_apply]
      exact hsubst_boost hR0 _ (by simpa [hinv_ι] using hV i k)
    refine ⟨fun i k ↦ ?_, fun i k ↦ ?_⟩
    · rw [hfgs_sh]
      exact hmul_R (hmul_R (hι_R H.val) hHB) (fun _ _ ↦ PowerSeries.onOpenDisc_C _) i k
    · rw [hinv_sh]
      exact hmul_R (hmul_R (fun _ _ ↦ PowerSeries.onOpenDisc_C _) hVB) (hι_R (H⁻¹).val) i k
  obtain ⟨R₀, hR₀_pos, hR₀_le1, hP₀⟩ := exists_pos_onOpenDisc_formalGenericSol A_Cp
  have hboost_bounds : ∀ {R : ℝ}, 0 < R → R ≤ 1 → R ≤ boost R ∧ boost R ≤ 1 := fun {R} hR0 hR1 ↦
    ⟨le_min hR1 (le_min (le_mul_of_one_le_left hR0.le hp1.le) (by
      conv_lhs => rw [← Real.rpow_one R]
      exact Real.rpow_le_rpow_of_exponent_ge hR0 hR1
        ((one_div (p : ℝ)).trans_le (inv_le_one_of_one_le₀ hp1.le)))), min_le_left _ _⟩
  let seq : ℕ → ℝ := fun m ↦ boost^[m] R₀
  have hseq_mem : ∀ m : ℕ, 0 < seq m ∧ seq m ≤ 1 ∧ P_rad (seq m) := fun m ↦ by
    induction m with
    | zero => exact ⟨hR₀_pos, hR₀_le1, hP₀⟩
    | succ m ih =>
      obtain ⟨hm0, hm1, hPm⟩ := ih; have hb := hboost_bounds hm0 hm1
      have hsucc : seq (m + 1) = boost (seq m) := Function.iterate_succ_apply' boost m R₀
      rw [hsucc]; exact ⟨hm0.trans_le hb.1, hb.2, hstep_P hm0 hPm⟩
  have hseq_mono : Monotone seq := monotone_nat_of_le_succ fun m ↦ by
    rw [show seq (m + 1) = boost (seq m) from Function.iterate_succ_apply' boost m R₀]
    exact (hboost_bounds (hseq_mem m).1 (hseq_mem m).2.1).1
  have hbdd : BddAbove (Set.range seq) := ⟨1, Set.forall_mem_range.mpr fun m ↦ (hseq_mem m).2.1⟩
  let L := ⨆ m : ℕ, seq m
  have hL_pos : 0 < L := hR₀_pos.trans_le (le_ciSup hbdd 0)
  have hlim : Tendsto seq atTop (𝓝 L) := tendsto_atTop_ciSup hseq_mono hbdd
  have hcont : ContinuousAt boost L :=
    continuousAt_const.min ((continuousAt_const.mul continuousAt_id).min
      (continuousAt_id.rpow continuousAt_const (Or.inl hL_pos.ne')))
  have hfix : boost L = L := tendsto_nhds_unique
    ((hcont.tendsto.comp hlim).congr fun m ↦ by simp [seq, Function.iterate_succ_apply'])
    (hlim.comp (tendsto_add_atTop_nat 1))
  have hL_eq1 : L = 1 := by
    by_contra hne
    have hlt1 : L < 1 := lt_of_le_of_ne (ciSup_le fun m ↦ (hseq_mem m).2.1) hne
    have h2 : L < L ^ (1 / (p : ℝ)) := by
      have hp_inv_pos : (0 : ℝ) < 1 / (p : ℝ) := by positivity
      have h3 := Real.rpow_lt_rpow (Real.rpow_nonneg hL_pos.le _)
        (Real.rpow_lt_rpow_of_exponent_gt hL_pos hlt1 hp1) hp_inv_pos
      rwa [← Real.rpow_mul hL_pos.le, mul_one_div_cancel (by positivity), Real.rpow_one] at h3
    exact (lt_min hlt1 (lt_min (lt_mul_of_one_lt_left hL_pos hp1) h2)).ne' hfix
  rw [hL_eq1] at hlim; rw [hasGenericDiscSolution_iff_formalGenericSol]
  refine ⟨fun i k ↦ PowerSeries.onOpenDisc_iff.mpr fun r hr0 hr1 ↦ ?_,
    fun i k ↦ PowerSeries.onOpenDisc_iff.mpr fun r hr0 hr1 ↦ ?_⟩
  · obtain ⟨m, hm⟩ := (hlim.eventually (lt_mem_nhds hr1)).exists
    exact PowerSeries.onOpenDisc_iff.mp ((hseq_mem m).2.2.1 i k) r hr0 hm
  · obtain ⟨m, hm⟩ := (hlim.eventually (lt_mem_nhds hr1)).exists
    exact PowerSeries.onOpenDisc_iff.mp ((hseq_mem m).2.2.2 i k) r hr0 hm

end DworkFrobeniusTransfer

end Papers.arxiv_2502_00768
