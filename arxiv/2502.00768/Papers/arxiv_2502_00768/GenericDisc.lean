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

public import PaperLib.RingTheory.LaurentSeries.AnalyticElement
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2502_00768.UniformPart
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic

import TauCeti.NumberTheory.Padics.Factorial
import TauCeti.RingTheory.PowerSeries.HasseDeriv.Basic

/-!
# Generic-Disc Taylor Shift, Christol Iterations, and the Class $\mathcal{M}_K$

Generic-disc Taylor shift $\iota_1 : E_L \to \mathcal{O}(D(t, 1^-))$ ($z \mapsto t(1 + w)$),
Christol iteration matrices $A_j$, formal generic-disc fundamental solutions $U_A$, Christol's
iteration-matrix convergence lemma $\lim_{j \to \infty} \lVert A_j \rVert = 0$, and the matrix
class $\mathcal{M}_K$ (`MemMK`).

## Source correspondence

`arXiv:2502.00768v3`, Definition 1 (`def_m_p`) and Lemma 2 (`lemm_paso_0`, eq. `eq_lim`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_00768

open Filter LaurentSeries
open scoped Topology PowerSeries Polynomial Matrix NNReal

universe u

/-! ### 1. Generalized integer binomials and the generic-disc Taylor shift -/

section IntBinom
private lemma isUnit_oneAddXZ : IsUnit (1 + PowerSeries.X : ℤ⟦X⟧) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- The formal power series `1 + X` bundled as a unit of `ℤ⟦X⟧`. -/
noncomputable def oneAddXUnitZ : (ℤ⟦X⟧)ˣ := isUnit_oneAddXZ.unit
@[simp] theorem coe_oneAddXUnitZ : (oneAddXUnitZ : ℤ⟦X⟧) = 1 + PowerSeries.X :=
  isUnit_oneAddXZ.unit_spec

/-- Generalized integer binomial coefficient $\binom{n}{k} = [X^k](1 + X)^n \in \mathbb{Z}$. -/
noncomputable def intBinom (n : ℤ) (k : ℕ) : ℤ :=
  PowerSeries.coeff k ((oneAddXUnitZ ^ n : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)

/-- Explicit formula for `intBinom`. -/
theorem intBinom_def (n : ℤ) (k : ℕ) :
    intBinom n k = PowerSeries.coeff k ((oneAddXUnitZ ^ n : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) := by rfl

@[simp] theorem intBinom_zero_right (n : ℤ) : intBinom n 0 = 1 := by
  let φ : (ℤ⟦X⟧)ˣ →* ℤˣ := Units.map (PowerSeries.constantCoeff (R := ℤ)).toMonoidHom
  have h1 : φ oneAddXUnitZ = 1 := Units.ext (by simp [φ])
  have hn : (φ (oneAddXUnitZ ^ n)).val = 1 := by rw [map_zpow, h1, one_zpow, Units.val_one]
  rwa [intBinom_def, PowerSeries.coeff_zero_eq_constantCoeff_apply]

@[simp] theorem intBinom_zero_left (k : ℕ) : intBinom 0 k = if k = 0 then 1 else 0 := by
  simp [intBinom, PowerSeries.coeff_one]

/-- On nonnegative integers, `intBinom (m : ℤ) k` agrees with `Nat.choose m k`. -/
theorem intBinom_natCast (m k : ℕ) : intBinom (m : ℤ) k = m.choose k := by
  rw [intBinom_def, zpow_natCast, Units.val_pow_eq_pow_val, coe_oneAddXUnitZ]
  have hcoe : (1 + PowerSeries.X : ℤ⟦X⟧) ^ m = (((1 + Polynomial.X : ℤ[X]) ^ m : ℤ[X]) : ℤ⟦X⟧) := by
    simp [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  rw [hcoe, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

/-- Every generalized binomial coefficient has norm at most `1` in an ultrametric ring. -/
theorem norm_intBinom_le_one (R : Type*) [NormedRing R] [IsUltrametricDist R] [NormOneClass R]
    (n : ℤ) (k : ℕ) : ‖(intBinom n k : R)‖ ≤ 1 :=
  IsUltrametricDist.norm_intCast_le_one R (intBinom n k)

/-- Vandermonde convolution for generalized integer binomial coefficients. -/
theorem sum_antidiagonal_intBinom (a b : ℤ) (k : ℕ) :
    ∑ ij ∈ Finset.antidiagonal k, intBinom a ij.1 * intBinom b ij.2 = intBinom (a + b) k := by
  rw [intBinom_def, zpow_add, Units.val_mul, PowerSeries.coeff_mul]; rfl

/-- Shifted Euler derivation `(1 + X) * d⁄dX` on formal power series `R⟦X⟧`. -/
noncomputable def psShiftedEulerDeriv (R : Type*) [CommRing R] : Derivation R R⟦X⟧ R⟦X⟧ :=
  (1 + PowerSeries.X : R⟦X⟧) • PowerSeries.derivative (R := R)

/-- Explicit formula for `psShiftedEulerDeriv`. -/
theorem psShiftedEulerDeriv_eq (R : Type*) [CommRing R] (g : R⟦X⟧) :
    psShiftedEulerDeriv R g = (1 + PowerSeries.X) * PowerSeries.derivative g := by
  simp [psShiftedEulerDeriv, smul_eq_mul]

@[simp] theorem coeff_psShiftedEulerDeriv {R : Type*} [CommRing R] (k : ℕ) (g : R⟦X⟧) :
    (psShiftedEulerDeriv R g).coeff k =
      ((k + 1 : ℕ) : R) * g.coeff (k + 1) + (k : R) * g.coeff k := by
  rw [psShiftedEulerDeriv_eq, add_mul, one_mul, map_add, PowerSeries.coeff_derivative]
  cases k with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ k => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

@[simp] theorem psShiftedEulerDeriv_C {R : Type*} [CommRing R] (c : R) :
    psShiftedEulerDeriv R (PowerSeries.C c) = 0 := by
  ext k; rw [coeff_psShiftedEulerDeriv]; rcases k with _ | k <;> simp [PowerSeries.coeff_C]

@[simp] theorem psShiftedEulerDeriv_one_add_X {R : Type*} [CommRing R] :
    psShiftedEulerDeriv R (1 + PowerSeries.X) = 1 + PowerSeries.X := by
  rw [psShiftedEulerDeriv_eq, map_add, PowerSeries.derivative_one, PowerSeries.derivative_X,
    zero_add, mul_one]

private lemma psShiftedEulerDeriv_oneAddXUnitZ_zpow (n : ℤ) :
    psShiftedEulerDeriv ℤ ((oneAddXUnitZ ^ n : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) =
      n • ((oneAddXUnitZ ^ n : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) := by
  have hnat : ∀ m : ℕ, psShiftedEulerDeriv ℤ ((oneAddXUnitZ ^ (m : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) =
      (m : ℤ) • ((oneAddXUnitZ ^ (m : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) := fun m ↦ by
    induction m with
    | zero => simp [Derivation.map_one_eq_zero]
    | succ m ih =>
      rw [Nat.cast_succ, zpow_add_one, Units.val_mul, coe_oneAddXUnitZ, Derivation.leibniz,
        psShiftedEulerDeriv_one_add_X, ih, smul_eq_mul, smul_eq_mul]; ring
  cases n with
  | ofNat m => exact hnat m
  | negSucc m =>
    set k : ℕ := m + 1
    change psShiftedEulerDeriv ℤ ((oneAddXUnitZ ^ (-(k : ℤ)) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) =
      (-(k : ℤ)) • ((oneAddXUnitZ ^ (-(k : ℤ)) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)
    set uPos : ℤ⟦X⟧ := ((oneAddXUnitZ ^ (k : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)
    set uNeg : ℤ⟦X⟧ := ((oneAddXUnitZ ^ (-(k : ℤ)) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)
    have hmul : uPos * uNeg = 1 := by
      dsimp [uPos, uNeg]; rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    have hd := congrArg (psShiftedEulerDeriv ℤ) hmul
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, hnat k, smul_eq_mul, smul_eq_mul,
      zsmul_eq_mul] at hd
    have hd' : uNeg * (uPos * psShiftedEulerDeriv ℤ uNeg + uNeg * ((k : ℤ) * uPos)) = uNeg * 0 :=
      congrArg (uNeg * ·) hd
    rw [mul_zero, mul_add, ← mul_assoc uNeg uPos, mul_comm uNeg uPos, hmul, one_mul,
      show uNeg * (uNeg * ((k : ℤ) * uPos)) = (k : ℤ) * ((uPos * uNeg) * uNeg) by ring,
      hmul, one_mul] at hd'
    rw [zsmul_eq_mul, Int.cast_neg, neg_mul, eq_neg_iff_add_eq_zero]; exact hd'

/-- Differential recurrence `(k + 1) * intBinom n (k + 1) + k * intBinom n k = n * intBinom n k`. -/
theorem mul_intBinom_succ_add_mul_intBinom (n : ℤ) (k : ℕ) :
    ((k + 1 : ℕ) : ℤ) * intBinom n (k + 1) + (k : ℤ) * intBinom n k = n * intBinom n k := by
  simpa [coeff_psShiftedEulerDeriv, intBinom_def, zsmul_eq_mul] using
    congrArg (PowerSeries.coeff k) (psShiftedEulerDeriv_oneAddXUnitZ_zpow n)

/-- Falling-step recurrence `(k + 1) * intBinom n (k + 1) = (n - k) * intBinom n k`. -/
theorem mul_intBinom_succ (n : ℤ) (k : ℕ) :
    ((k + 1 : ℕ) : ℤ) * intBinom n (k + 1) = (n - (k : ℤ)) * intBinom n k := by
  linarith [mul_intBinom_succ_add_mul_intBinom n k]
end IntBinom

section AmiceShift
variable {L : Type u} [NormedField L] [IsUltrametricDist L]
private noncomputable def scaledHasseLinear (k : ℕ) : AmiceRing L →ₗ[L] AmiceRing L where
  toFun f :=
    { coeff := fun n ↦ (intBinom n k : L) * f.coeff n
      tendsto_neg_coeff := Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp f.tendsto_neg_coeff ε hε
        refine ⟨N, fun m hm ↦ ?_⟩; rw [dist_zero_right, norm_mul]
        exact (mul_le_mul_of_nonneg_right (norm_intBinom_le_one L _ k) (norm_nonneg _)).trans_lt
          (by rw [one_mul]; simpa [dist_zero_right] using hN m hm)
      bddAbove_norm_coeff := ⟨‖f‖, Set.forall_mem_range.mpr fun n ↦ (norm_mul _ _).le.trans <|
        (mul_le_mul_of_nonneg_right (norm_intBinom_le_one L n k) (norm_nonneg _)).trans
          (by rw [one_mul]; exact AmiceRing.norm_coeff_le_norm f n)⟩ }
  map_add' f g := AmiceRing.ext fun n ↦ mul_add _ (f.coeff n) (g.coeff n)
  map_smul' c f := AmiceRing.ext fun n ↦ by simp [mul_left_comm]

/-- Continuous $L$-linear Hasse-Euler operator
$f \mapsto \sum_{n \in \mathbb{Z}} \binom{n}{k} f_n Z^n$ on `AmiceRing L`. -/
noncomputable def scaledHasse (k : ℕ) : AmiceRing L →L[L] AmiceRing L :=
  (scaledHasseLinear (L := L) k).mkContinuous 1 fun f ↦ by
    rw [one_mul]; exact AmiceRing.norm_le_iff.mpr fun n ↦ (norm_mul _ _).le.trans <|
      (mul_le_mul_of_nonneg_right (norm_intBinom_le_one L n k) (norm_nonneg _)).trans
        (by rw [one_mul]; exact AmiceRing.norm_coeff_le_norm f n)

@[simp] theorem coeff_scaledHasse (k : ℕ) (f : AmiceRing L) (n : ℤ) :
    (scaledHasse k f).coeff n = (intBinom n k : L) * f.coeff n := by rfl

/-- `scaledHasse k` is norm-contracting (`‖scaledHasse k f‖ ≤ ‖f‖`). -/
theorem norm_scaledHasse_le (k : ℕ) (f : AmiceRing L) : ‖scaledHasse k f‖ ≤ ‖f‖ :=
  AmiceRing.norm_le_iff.mpr fun n ↦ (norm_mul _ _).le.trans <|
    (mul_le_mul_of_nonneg_right (norm_intBinom_le_one L n k) (norm_nonneg _)).trans
      (by rw [one_mul]; exact AmiceRing.norm_coeff_le_norm f n)

@[simp] theorem scaledHasse_zero_apply (f : AmiceRing L) : scaledHasse 0 f = f :=
  AmiceRing.ext fun n ↦ by simp
theorem scaledHasse_zero : scaledHasse (L := L) 0 = ContinuousLinearMap.id L (AmiceRing L) := by
  ext f n; simp
end AmiceShift

section GenericDiscShift
variable {L : Type u} [NormedField L] [IsUltrametricDist L] [CompleteSpace L]

/-- Vandermonde-Leibniz rule for `scaledHasse` on products in `AmiceRing L`. -/
theorem scaledHasse_mul (k : ℕ) (f g : AmiceRing L) :
    scaledHasse k (f * g) =
      ∑ ij ∈ Finset.antidiagonal k, scaledHasse ij.1 f * scaledHasse ij.2 g := by
  apply AmiceRing.ext; intro n
  have hsum_coeff :
      (∑ ij ∈ Finset.antidiagonal k, scaledHasse ij.1 f * scaledHasse ij.2 g).coeff n =
        ∑ ij ∈ Finset.antidiagonal k, (scaledHasse ij.1 f * scaledHasse ij.2 g).coeff n := by
    induction (Finset.antidiagonal k) using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, AmiceRing.coeff_add, ih]
  have htsum_sum := (hasSum_sum fun ij (_ : ij ∈ Finset.antidiagonal k) ↦
    (AmiceRing.summable_coeff_mul_coeff (scaledHasse ij.1 f) (scaledHasse ij.2 g) n).hasSum
    ).tsum_eq.symm
  rw [hsum_coeff, coeff_scaledHasse, AmiceRing.coeff_mul, ← tsum_mul_left]
  simp_rw [AmiceRing.coeff_mul]; rw [htsum_sum]; refine tsum_congr fun m ↦ ?_
  have hv := congrArg (Int.cast (R := L)) (sum_antidiagonal_intBinom m (n - m) k)
  rw [show m + (n - m) = n by omega, Int.cast_sum] at hv
  rw [← hv, Finset.sum_mul]; refine Finset.sum_congr rfl fun ij _ ↦ ?_
  simp only [coeff_scaledHasse, Int.cast_mul]; ring

/-- Isometric generic-disc Taylor ring homomorphism
$\mathcal{A}_L \to \mathcal{A}_L\llbracket X \rrbracket_{\le 1}$ sending
$f(Z) \mapsto \sum_{k \ge 0} (\mathrm{scaledHasse}\, k\, f) X^k$. -/
noncomputable def amiceGenericTaylor :
    AmiceRing L →+* PowerSeries.HasGaussNorm.subring (AmiceRing L) 1 where
  toFun f := ⟨PowerSeries.mk fun k ↦ scaledHasse k f,
    PowerSeries.HasGaussNorm.mem_subring_one_iff.mpr ⟨‖f‖, Set.forall_mem_range.mpr fun k ↦ by
      rw [PowerSeries.coeff_mk]; exact norm_scaledHasse_le k f⟩⟩
  map_one' := Subtype.ext <| PowerSeries.ext fun k ↦ by
    rw [PowerSeries.coeff_mk, Subring.coe_one, PowerSeries.coeff_one]; apply AmiceRing.ext; intro n
    rw [coeff_scaledHasse, AmiceRing.coeff_one]
    by_cases hk : k = 0 <;> by_cases hn : n = 0 <;> simp [hk, hn, AmiceRing.coeff_one]
  map_zero' := Subtype.ext <| PowerSeries.ext fun k ↦ by simp
  map_add' f g := Subtype.ext <| PowerSeries.ext fun k ↦ by simp
  map_mul' f g := Subtype.ext <| PowerSeries.ext fun k ↦ by
    simp [PowerSeries.coeff_mul, scaledHasse_mul]

@[simp] theorem coeff_amiceGenericTaylor (f : AmiceRing L) (k : ℕ) :
    (amiceGenericTaylor f : (AmiceRing L)⟦X⟧).coeff k = scaledHasse k f := by
  change (PowerSeries.mk fun m ↦ scaledHasse m f).coeff k = scaledHasse k f; simp
@[simp] theorem norm_amiceGenericTaylor (f : AmiceRing L) : ‖amiceGenericTaylor f‖ = ‖f‖ := by
  refine le_antisymm (TauCeti.PowerSeries.HasGaussNorm.norm_le_iff.mpr fun k ↦
    by simpa using norm_scaledHasse_le k f) ?_
  simpa using TauCeti.PowerSeries.HasGaussNorm.norm_coeff_mul_pow_le (amiceGenericTaylor f) 0

private lemma scaledHasse_ofPolynomial_mem_range (k : ℕ) (P : L[X]) :
    scaledHasse k (AmiceRing.ofPolynomial P) ∈ Set.range (AmiceRing.ofPolynomial (K := L)) := by
  let Pk : L[X] :=
    ∑ m ∈ Finset.range (P.natDegree + 1), Polynomial.monomial m ((m.choose k : L) * P.coeff m)
  refine ⟨Pk, AmiceRing.ext fun n ↦ ?_⟩
  rw [AmiceRing.coeff_ofPolynomial, coeff_scaledHasse, AmiceRing.coeff_ofPolynomial]
  split_ifs with hn
  · simp only [Pk, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hle : n.toNat < P.natDegree + 1
    · rw [Finset.sum_eq_single n.toNat (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ (hb h).elim)
        (fun h ↦ (h (Finset.mem_range.mpr hle)).elim), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      have hcast : (intBinom n k : L) = ((n.toNat).choose k : L) := by
        conv_lhs => rw [← Int.toNat_of_nonneg hn, intBinom_natCast, Int.cast_natCast]
      rw [hcast]
    · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun h ↦ by
          have := Finset.mem_range.mp hb; omega,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  · rw [mul_zero]

private lemma scaledHasse_ofRatFunc_mem_range (k : ℕ) (r : RatFunc L) :
    scaledHasse k (AmiceRing.ofRatFunc r) ∈ Set.range (AmiceRing.ofRatFunc (K := L)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let R : Subring (AmiceRing L) := (AmiceRing.ofRatFunc (K := L)).toRingHom.range
    change scaledHasse k (AmiceRing.ofRatFunc r) ∈ R
    have hpoly : ∀ (j : ℕ) (P : L[X]), scaledHasse j (AmiceRing.ofPolynomial P) ∈ R := fun j P ↦ by
      obtain ⟨Q, hQ⟩ := scaledHasse_ofPolynomial_mem_range j P
      exact ⟨algebraMap L[X] (RatFunc L) Q, by rw [← hQ, ← AmiceRing.ofRatFunc_algebraMap]; rfl⟩
    have hrel : AmiceRing.ofPolynomial r.denom * AmiceRing.ofRatFunc r =
        AmiceRing.ofPolynomial r.num := by
      conv_lhs => rhs; rw [← r.num_div_denom]
      exact AmiceRing.ofRatFunc_div_mul_ofPolynomial r.num r.denom_ne_zero
    have hk_eq := congrArg (scaledHasse k) hrel
    have hmem0 : (0, k) ∈ Finset.antidiagonal k := Finset.mem_antidiagonal.mpr (zero_add k)
    rw [scaledHasse_mul, ← Finset.insert_erase hmem0,
      Finset.sum_insert (Finset.notMem_erase _ _), scaledHasse_zero_apply] at hk_eq
    have hS_mem : (∑ ij ∈ (Finset.antidiagonal k).erase (0, k),
        scaledHasse ij.1 (AmiceRing.ofPolynomial r.denom) *
          scaledHasse ij.2 (AmiceRing.ofRatFunc r)) ∈ R := R.sum_mem fun ij hij ↦ by
      have := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hij)
      have hne := Finset.ne_of_mem_erase hij
      exact R.mul_mem (hpoly ij.1 r.denom)
        (ih ij.2 (by by_contra hge; exact hne (Prod.ext (by omega) (by omega))))
    have hprod_mem :
        AmiceRing.ofPolynomial r.denom * scaledHasse k (AmiceRing.ofRatFunc r) ∈ R := by
      rw [eq_sub_of_add_eq hk_eq]; exact R.sub_mem (hpoly k r.num) hS_mem
    have hden_ne : algebraMap L[X] (RatFunc L) r.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero r.denom_ne_zero
    have hcancel : AmiceRing.ofRatFunc (algebraMap L[X] (RatFunc L) r.denom)⁻¹ *
        (AmiceRing.ofPolynomial r.denom * scaledHasse k (AmiceRing.ofRatFunc r)) =
        scaledHasse k (AmiceRing.ofRatFunc r) := by
      rw [← mul_assoc, ← AmiceRing.ofRatFunc_algebraMap, ← map_mul, inv_mul_cancel₀ hden_ne,
        map_one, one_mul]
    rw [← hcancel]; exact R.mul_mem ⟨_, rfl⟩ hprod_mem

/-- Continuous $L$-linear Hasse-Euler operator on `AnalyticElement L` induced by `scaledHasse k`. -/
noncomputable def analyticScaledHasse (k : ℕ) : AnalyticElement L →L[L] AnalyticElement L :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨scaledHasse k f.val,
        closure_mono (by rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩; exact scaledHasse_ofRatFunc_mem_range k r)
          (image_closure_subset_closure_image (scaledHasse k).continuous ⟨f.val, f.2, rfl⟩)⟩
      map_add' := fun f g ↦ AnalyticElement.ext (map_add (scaledHasse k) f.val g.val)
      map_smul' := fun c f ↦ AnalyticElement.ext (map_smul (scaledHasse k) c f.val) }
    1 fun f ↦ by rw [one_mul]; exact norm_scaledHasse_le k f.val

@[simp] theorem val_analyticScaledHasse (k : ℕ) (f : AnalyticElement L) :
    (analyticScaledHasse k f).val = scaledHasse k f.val := by rfl
theorem toAmice_analyticScaledHasse (k : ℕ) (f : AnalyticElement L) :
    AnalyticElement.toAmice (analyticScaledHasse k f) =
      scaledHasse k (AnalyticElement.toAmice f) := by rfl

/-- `analyticScaledHasse k` is norm-contracting (`‖analyticScaledHasse k f‖ ≤ ‖f‖`). -/
theorem norm_analyticScaledHasse_le (k : ℕ) (f : AnalyticElement L) :
    ‖analyticScaledHasse k f‖ ≤ ‖f‖ := norm_scaledHasse_le k f.val

@[simp] theorem analyticScaledHasse_zero_apply (f : AnalyticElement L) :
    analyticScaledHasse 0 f = f := by apply AnalyticElement.toAmice_injective; simp
theorem analyticScaledHasse_zero :
    analyticScaledHasse (L := L) 0 = ContinuousLinearMap.id L (AnalyticElement L) := by ext f; simp

@[simp] theorem analyticScaledHasse_one (k : ℕ) :
    analyticScaledHasse k (1 : AnalyticElement L) = if k = 0 then 1 else 0 := by
  apply AnalyticElement.toAmice_injective; apply AmiceRing.ext; intro n
  rw [toAmice_analyticScaledHasse, coeff_scaledHasse]; split_ifs with hk
  · subst hk; simp
  · change (intBinom n k : L) * (1 : AmiceRing L).coeff n = 0
    rw [AmiceRing.coeff_one]; split_ifs with hn <;> [(subst hn; simp [hk]); simp]

@[simp] theorem analyticScaledHasse_algebraMap (k : ℕ) (c : L) :
    analyticScaledHasse k (algebraMap L (AnalyticElement L) c) =
      if k = 0 then algebraMap L (AnalyticElement L) c else 0 := by
  have hc : algebraMap L (AnalyticElement L) c = c • (1 : AnalyticElement L) := by
    rw [Algebra.smul_def, mul_one]
  rw [hc, map_smul, analyticScaledHasse_one]; split_ifs <;> simp [Algebra.smul_def]

/-- Vandermonde-Leibniz rule for `analyticScaledHasse` on products in `AnalyticElement L`. -/
theorem analyticScaledHasse_mul (k : ℕ) (f g : AnalyticElement L) :
    analyticScaledHasse k (f * g) =
      ∑ ij ∈ Finset.antidiagonal k, analyticScaledHasse ij.1 f * analyticScaledHasse ij.2 g := by
  apply AnalyticElement.toAmice_injective
  rw [toAmice_analyticScaledHasse, map_mul, scaledHasse_mul, map_sum]; rfl

/-- Differential identity `(k + 1) • Δ_{k+1} f + k • Δ_k f = Δ_k (δ f)` on `AnalyticElement L`. -/
theorem add_nsmul_analyticScaledHasse (k : ℕ) (f : AnalyticElement L) :
    ((k + 1 : ℕ) : AnalyticElement L) * analyticScaledHasse (k + 1) f +
      (k : AnalyticElement L) * analyticScaledHasse k f =
        analyticScaledHasse k (AnalyticElement.eulerDeriv f) := by
  apply AnalyticElement.toAmice_injective; apply AmiceRing.ext; intro n
  have h1 : ∀ (m : ℕ) (g : AnalyticElement L),
      (AnalyticElement.toAmice ((m : AnalyticElement L) * g)).coeff n =
        (m : L) * (AnalyticElement.toAmice g).coeff n := fun m g ↦ by
    rw [show (m : AnalyticElement L) * g = (m : L) • g by rw [Algebra.smul_def, map_natCast],
      map_smul, AmiceRing.coeff_smul]
  rw [map_add, AmiceRing.coeff_add, h1, h1, toAmice_analyticScaledHasse,
    toAmice_analyticScaledHasse, toAmice_analyticScaledHasse, AnalyticElement.toAmice_eulerDeriv,
    coeff_scaledHasse, coeff_scaledHasse, coeff_scaledHasse, AmiceRing.coeff_eulerDeriv,
    AnalyticElement.toAmice_apply]
  have hrec := congrArg (Int.cast (R := L)) (mul_intBinom_succ_add_mul_intBinom n k)
  push_cast at hrec ⊢; linear_combination f.val.coeff n * hrec

/-- Falling-step recurrence `(k + 1) * Δ_{k+1} f = δ (Δ_k f) - k * Δ_k f` on `AnalyticElement L`. -/
theorem mul_analyticScaledHasse_succ (k : ℕ) (f : AnalyticElement L) :
    ((k + 1 : ℕ) : AnalyticElement L) * analyticScaledHasse (k + 1) f =
      AnalyticElement.eulerDeriv (analyticScaledHasse k f) -
        (k : AnalyticElement L) * analyticScaledHasse k f := by
  have hcomm : AnalyticElement.eulerDeriv (analyticScaledHasse k f) =
      analyticScaledHasse k (AnalyticElement.eulerDeriv f) :=
    AnalyticElement.toAmice_injective (AmiceRing.ext fun n ↦ by
      simp only [AnalyticElement.toAmice_eulerDeriv, toAmice_analyticScaledHasse,
        AmiceRing.coeff_eulerDeriv, coeff_scaledHasse]; ring)
  rw [hcomm, ← add_nsmul_analyticScaledHasse]; ring

/-- `analyticScaledHasse k` preserves `DiscAnalyticElement`. -/
theorem analyticScaledHasse_mem_discAnalyticElement {L' : Type*}
    [NormedField L'] [IsUltrametricDist L'] [CompleteSpace L'] [IsAlgClosed L'] [Algebra L L']
    (hLL' : ∀ x : L, ‖algebraMap L L' x‖ = ‖x‖) (k : ℕ) {f : AnalyticElement L}
    (hf : f ∈ DiscAnalyticElement L L') :
    analyticScaledHasse k f ∈ DiscAnalyticElement L L' := by
  rw [mem_discAnalyticElement_iff hLL'] at hf ⊢
  intro n hn; rw [toAmice_analyticScaledHasse, coeff_scaledHasse, hf n hn, mul_zero]

/-- Generic-disc Taylor shift $\iota_1 : E_L \to \mathrm{OnOpenDisc.subring}\, E_L\, 1$ sending
$f(z) \mapsto f(t(1 + X)) = \sum_{k \ge 0} (\mathrm{analyticScaledHasse}\, k\, f) X^k$. -/
noncomputable def genericDiscHom :
    AnalyticElement L →+* PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1 where
  toFun f := ⟨PowerSeries.mk fun k ↦ analyticScaledHasse k f,
    PowerSeries.OnOpenDisc.mem_subring.mpr <| PowerSeries.onOpenDisc_of_bddAbove_norm_coeff
      ⟨‖f‖, Set.forall_mem_range.mpr fun k ↦ by
        rw [PowerSeries.coeff_mk]; exact norm_analyticScaledHasse_le k f⟩⟩
  map_one' := Subtype.ext <| PowerSeries.ext fun k ↦ by simp [PowerSeries.coeff_one]
  map_zero' := Subtype.ext <| PowerSeries.ext fun k ↦ by simp
  map_add' f g := Subtype.ext <| PowerSeries.ext fun k ↦ by simp
  map_mul' f g := Subtype.ext <| PowerSeries.ext fun k ↦ by
    simp [PowerSeries.coeff_mul, analyticScaledHasse_mul]

@[simp] theorem coeff_genericDiscHom (f : AnalyticElement L) (k : ℕ) :
    (genericDiscHom f : (AnalyticElement L)⟦X⟧).coeff k = analyticScaledHasse k f := by
  change (PowerSeries.mk fun m ↦ analyticScaledHasse m f).coeff k = analyticScaledHasse k f; simp
@[simp] theorem constantCoeff_genericDiscHom (f : AnalyticElement L) :
    PowerSeries.constantCoeff (genericDiscHom f : (AnalyticElement L)⟦X⟧) = f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_genericDiscHom,
    analyticScaledHasse_zero_apply]

/-- `genericDiscHom` is injective since its constant term recovers `f`. -/
theorem genericDiscHom_injective : Function.Injective (genericDiscHom (L := L)) := fun _ _ h ↦ by
  simpa using congrArg (fun x : PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1 ↦
    PowerSeries.constantCoeff (x : (AnalyticElement L)⟦X⟧)) h

/-- For every radius `r ∈ [0, 1]`, the Gauss norm of `genericDiscHom f` at `r` equals `‖f‖`. -/
theorem gaussNorm_genericDiscHom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (f : AnalyticElement L) :
    (genericDiscHom f : (AnalyticElement L)⟦X⟧).gaussNorm norm r = ‖f‖ := by
  rw [TauCeti.PowerSeries.gaussNorm_eq_of_forall_le (s := 0) fun k ↦ ?_]
  · simp
  · simp only [coeff_genericDiscHom, analyticScaledHasse_zero_apply, pow_zero, mul_one]
    exact (mul_le_mul (norm_analyticScaledHasse_le k f) (pow_le_one₀ hr0 hr1)
      (pow_nonneg hr0 k) (norm_nonneg f)).trans_eq (mul_one ‖f‖)

/-- The Euler derivation $(1 + X) \frac{d}{dX}$ on `OnOpenDisc.subring (AnalyticElement L) 1`. -/
noncomputable def genericDiscEulerDeriv :
    Derivation ℤ (PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1)
      (PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1) where
  toFun g := ⟨psShiftedEulerDeriv (AnalyticElement L) g.1, by
    rw [PowerSeries.OnOpenDisc.mem_subring, psShiftedEulerDeriv_eq]
    exact (PowerSeries.onOpenDisc_one.add PowerSeries.onOpenDisc_X).mul
      (PowerSeries.OnOpenDisc.mem_subring.mp g.2).derivative⟩
  map_add' f g := Subtype.ext <| map_add (psShiftedEulerDeriv (AnalyticElement L)) f.1 g.1
  map_smul' c f := Subtype.ext <| map_zsmul (psShiftedEulerDeriv (AnalyticElement L)) c f.1
  map_one_eq_zero' := Subtype.ext <| (psShiftedEulerDeriv (AnalyticElement L)).map_one_eq_zero
  leibniz' f g := Subtype.ext <| (psShiftedEulerDeriv (AnalyticElement L)).leibniz f.1 g.1

@[simp] theorem coe_genericDiscEulerDeriv
    (g : PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1) :
    (genericDiscEulerDeriv g : (AnalyticElement L)⟦X⟧) =
      psShiftedEulerDeriv (AnalyticElement L) g := by rfl

/-- Fundamental intertwining identity $(1 + X)\frac{d}{dX}(\iota_1(f)) = \iota_1(\delta f)$. -/
@[simp] theorem genericDiscEulerDeriv_genericDiscHom (f : AnalyticElement L) :
    genericDiscEulerDeriv (genericDiscHom f) = genericDiscHom (AnalyticElement.eulerDeriv f) := by
  apply Subtype.ext; ext k
  rw [coe_genericDiscEulerDeriv, coeff_psShiftedEulerDeriv, coeff_genericDiscHom,
    coeff_genericDiscHom, coeff_genericDiscHom, add_nsmul_analyticScaledHasse]
end GenericDiscShift

/-! ### 2. Matrix sup norm, Christol iteration matrices, formal solutions, and $\mathcal{M}_K$ -/

section MatrixNormAndShiftedDeriv
private noncomputable def matMaxNNNorm {R : Type*} [SeminormedAddCommGroup R] {ι κ : Type*}
    [Fintype ι] [Fintype κ] (M : Matrix ι κ R) : ℝ≥0 :=
  (Finset.univ : Finset (ι × κ)).sup fun ij ↦ ‖M ij.1 ij.2‖₊

/-- Entrywise maximum norm $\lVert M \rVert = \max_{i, j} \lVert M_{i, j} \rVert$ of a finite
matrix (`0` when the index type is empty). -/
noncomputable def matMaxNorm {R : Type*} [SeminormedAddCommGroup R] {ι κ : Type*}
    [Fintype ι] [Fintype κ] (M : Matrix ι κ R) : ℝ := (matMaxNNNorm M : ℝ)

theorem matMaxNorm_nonneg {R : Type*} [SeminormedAddCommGroup R] {ι κ : Type*}
    [Fintype ι] [Fintype κ] (M : Matrix ι κ R) : 0 ≤ matMaxNorm M :=
  NNReal.coe_nonneg (matMaxNNNorm M)

theorem norm_entry_le_matMaxNorm {R : Type*} [SeminormedAddCommGroup R] {ι κ : Type*}
    [Fintype ι] [Fintype κ] (M : Matrix ι κ R) (i : ι) (j : κ) : ‖M i j‖ ≤ matMaxNorm M := by
  change (‖M i j‖₊ : ℝ) ≤ (matMaxNNNorm M : ℝ)
  exact_mod_cast Finset.le_sup (f := fun ij : ι × κ ↦ ‖M ij.1 ij.2‖₊) (Finset.mem_univ (i, j))

/-- `matMaxNorm M ≤ r` (`0 ≤ r`) iff every entry of `M` has norm at most `r`. -/
theorem matMaxNorm_le_iff {R : Type*} [SeminormedAddCommGroup R] {ι κ : Type*}
    [Fintype ι] [Fintype κ] {M : Matrix ι κ R} {r : ℝ} (hr : 0 ≤ r) :
    matMaxNorm M ≤ r ↔ ∀ i j, ‖M i j‖ ≤ r := by
  refine ⟨fun h i j ↦ (norm_entry_le_matMaxNorm M i j).trans h, fun h ↦ ?_⟩
  change (matMaxNNNorm M : ℝ) ≤ ((⟨r, hr⟩ : ℝ≥0) : ℝ)
  exact NNReal.coe_le_coe.mpr (Finset.sup_le fun ij _ ↦ show ‖M ij.1 ij.2‖ ≤ r from h ij.1 ij.2)

@[simp] theorem matMaxNorm_zero {R : Type*} [SeminormedAddCommGroup R] {ι κ : Type*}
    [Fintype ι] [Fintype κ] : matMaxNorm (0 : Matrix ι κ R) = 0 := by
  simp [matMaxNorm, matMaxNNNorm]
@[simp] theorem matMaxNorm_neg {R : Type*} [SeminormedAddCommGroup R] {ι κ : Type*}
    [Fintype ι] [Fintype κ] (M : Matrix ι κ R) : matMaxNorm (-M) = matMaxNorm M := by
  simp [matMaxNorm, matMaxNNNorm]

theorem matMaxNorm_add_le_max {R : Type*} [SeminormedAddCommGroup R] [IsUltrametricDist R]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (M N : Matrix ι κ R) :
    matMaxNorm (M + N) ≤ max (matMaxNorm M) (matMaxNorm N) :=
  (matMaxNorm_le_iff (le_max_of_le_left (matMaxNorm_nonneg M))).mpr fun i j ↦
    (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le_max (norm_entry_le_matMaxNorm M i j) (norm_entry_le_matMaxNorm N i j))

theorem matMaxNorm_sub_le_max {R : Type*} [SeminormedAddCommGroup R] [IsUltrametricDist R]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (M N : Matrix ι κ R) :
    matMaxNorm (M - N) ≤ max (matMaxNorm M) (matMaxNorm N) := by
  rw [sub_eq_add_neg, ← matMaxNorm_neg N]; exact matMaxNorm_add_le_max M (-N)

theorem matMaxNorm_mul_le {R : Type*} [NormedRing R] [IsUltrametricDist R]
    {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] (M : Matrix ι κ R) (N : Matrix κ μ R) :
    matMaxNorm (M * N) ≤ matMaxNorm M * matMaxNorm N :=
  (matMaxNorm_le_iff (mul_nonneg (matMaxNorm_nonneg M) (matMaxNorm_nonneg N))).mpr fun i j ↦ by
    rw [Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg (matMaxNorm_nonneg M) (matMaxNorm_nonneg N)) fun k _ ↦ ?_
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_entry_le_matMaxNorm M i k)
      (norm_entry_le_matMaxNorm N k j) (norm_nonneg _) (matMaxNorm_nonneg M))

theorem matMaxNorm_one_le {R : Type*} [NormedRing R] [NormOneClass R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] : matMaxNorm (1 : Matrix ι ι R) ≤ 1 :=
  (matMaxNorm_le_iff zero_le_one).mpr fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- Entrywise shifted Euler derivation `(1 + X) * d⁄dX` on matrices over `R⟦X⟧`. -/
noncomputable def matShiftedEulerDeriv {R : Type*} [CommRing R] {ι κ : Type*}
    (M : Matrix ι κ R⟦X⟧) : Matrix ι κ R⟦X⟧ := M.map (psShiftedEulerDeriv R)
@[simp] theorem matShiftedEulerDeriv_apply {R : Type*} [CommRing R] {ι κ : Type*}
    (M : Matrix ι κ R⟦X⟧) (i : ι) (j : κ) :
    matShiftedEulerDeriv M i j = psShiftedEulerDeriv R (M i j) := by rfl
@[simp] theorem matShiftedEulerDeriv_sub {R : Type*} [CommRing R] {ι κ : Type*}
    (M N : Matrix ι κ R⟦X⟧) :
    matShiftedEulerDeriv (M - N) = matShiftedEulerDeriv M - matShiftedEulerDeriv N :=
  Matrix.ext fun i j ↦ map_sub (psShiftedEulerDeriv R) (M i j) (N i j)
@[simp] theorem matShiftedEulerDeriv_map_C {R : Type*} [CommRing R] {ι κ : Type*}
    (M : Matrix ι κ R) : matShiftedEulerDeriv (M.map PowerSeries.C) = 0 :=
  Matrix.ext fun i j ↦ psShiftedEulerDeriv_C (M i j)

/-- Matrix Leibniz rule for `matShiftedEulerDeriv`. -/
theorem matShiftedEulerDeriv_mul {R : Type*} [CommRing R] {ι κ μ : Type*} [Fintype κ]
    (M : Matrix ι κ R⟦X⟧) (N : Matrix κ μ R⟦X⟧) :
    matShiftedEulerDeriv (M * N) = matShiftedEulerDeriv M * N + M * matShiftedEulerDeriv N :=
  Matrix.ext fun i j ↦ by
    simp only [matShiftedEulerDeriv_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
      Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    rw [add_comm]; exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) rfl

/-- Entrywise generic-disc Euler derivation on matrices over
`OnOpenDisc.subring (AnalyticElement L) 1`. -/
noncomputable def matOnOpenDiscEulerDeriv {L : Type u} [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] {ι κ : Type*}
    (M : Matrix ι κ (PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1)) :
    Matrix ι κ (PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1) :=
  M.map genericDiscEulerDeriv

@[simp] theorem coe_matOnOpenDiscEulerDeriv {L : Type u} [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] {ι κ : Type*}
    (M : Matrix ι κ (PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1)) :
    (matOnOpenDiscEulerDeriv M).map Subtype.val = matShiftedEulerDeriv (M.map Subtype.val) := by
  ext i j k; rfl
end MatrixNormAndShiftedDeriv

section ChristolIterAndFormalSol
local instance instCharZeroAnalyticElement {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] : CharZero (AnalyticElement K) :=
  charZero_of_injective_algebraMap (algebraMap K (AnalyticElement K)).injective

variable {L : Type u} [NormedField L] [IsUltrametricDist L] [CompleteSpace L]

/-- Christol iteration matrices $A_j(z)$ defined by $A_0 = I$ and
$A_{j+1} = \delta A_j + A_j (A - j I)$. -/
noncomputable def christolIterMat {n : ℕ} (A : Matrix (Fin n) (Fin n) (AnalyticElement L)) :
    ℕ → Matrix (Fin n) (Fin n) (AnalyticElement L)
  | 0 => 1
  | j + 1 => (christolIterMat A j).map AnalyticElement.eulerDeriv +
      christolIterMat A j * (A - (j : AnalyticElement L) • 1)

@[simp] theorem christolIterMat_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) (AnalyticElement L)) :
    christolIterMat A 0 = 1 := by rfl
theorem christolIterMat_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) (AnalyticElement L)) (j : ℕ) :
    christolIterMat A (j + 1) = (christolIterMat A j).map AnalyticElement.eulerDeriv +
      christolIterMat A j * (A - (j : AnalyticElement L) • 1) := by rfl

private lemma eulerDeriv_matrix_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) (AnalyticElement L)) :
    (M * N).map AnalyticElement.eulerDeriv =
      M.map AnalyticElement.eulerDeriv * N + M * N.map AnalyticElement.eulerDeriv :=
  Matrix.ext fun i j ↦ by
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
      Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    rw [add_comm]; exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) rfl

private noncomputable def scaledFallDeriv (a : ℕ) (f : AnalyticElement L) : AnalyticElement L :=
  (a.factorial : AnalyticElement L) * analyticScaledHasse a f
private lemma eulerDeriv_natCast (m : ℕ) :
    AnalyticElement.eulerDeriv (m : AnalyticElement L) = 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, map_add, ih, Derivation.map_one_eq_zero, add_zero]
private lemma scaledFallDeriv_zero (f : AnalyticElement L) : scaledFallDeriv 0 f = f := by
  simp [scaledFallDeriv]
private lemma scaledFallDeriv_succ (a : ℕ) (f : AnalyticElement L) :
    scaledFallDeriv (a + 1) f = AnalyticElement.eulerDeriv (scaledFallDeriv a f) -
        (a : AnalyticElement L) * scaledFallDeriv a f := by
  dsimp [scaledFallDeriv]; rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc,
    mul_left_comm ((a + 1 : ℕ) : AnalyticElement L), mul_analyticScaledHasse_succ, mul_sub]
  rw [Derivation.leibniz, eulerDeriv_natCast, smul_zero, add_zero, smul_eq_mul]; ring

private lemma christolIterMat_succ_add_nsmul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AnalyticElement L)) (j : ℕ) :
    christolIterMat A (j + 1) + (j : AnalyticElement L) • christolIterMat A j =
      ∑ a ∈ Finset.range (j + 1),
        (j.choose a : AnalyticElement L) •
          (A.map (scaledFallDeriv a) * christolIterMat A (j - a)) := by
  have hstep : ∀ m : ℕ, christolIterMat A (m + 1) + (m : AnalyticElement L) • christolIterMat A m =
      (christolIterMat A m).map AnalyticElement.eulerDeriv + christolIterMat A m * A := fun m ↦ by
    rw [christolIterMat_succ, mul_sub, Matrix.mul_smul, mul_one]; abel
  induction j with
  | zero =>
    rw [hstep 0, christolIterMat_zero, one_mul, Finset.sum_range_one, Nat.choose_self, Nat.sub_self,
      Nat.cast_one, one_smul, christolIterMat_zero, mul_one]
    have h0 : (1 : Matrix (Fin n) (Fin n) (AnalyticElement L)).map AnalyticElement.eulerDeriv = 0 :=
      Matrix.ext fun i k ↦ by by_cases h : i = k <;> simp [h, Derivation.map_one_eq_zero]
    rw [h0, zero_add]; exact Matrix.ext fun i k ↦ (scaledFallDeriv_zero (A i k)).symm
  | succ j ih =>
    rw [hstep (j + 1), eq_sub_of_add_eq ih, sub_mul]
    have hmap_sub : ∀ X Y : Matrix (Fin n) (Fin n) (AnalyticElement L),
        (X - Y).map AnalyticElement.eulerDeriv =
          X.map AnalyticElement.eulerDeriv - Y.map AnalyticElement.eulerDeriv :=
      fun X Y ↦ Matrix.ext fun r c ↦ map_sub AnalyticElement.eulerDeriv (X r c) (Y r c)
    have hmap_smul : ∀ (m : ℕ) (X : Matrix (Fin n) (Fin n) (AnalyticElement L)),
        ((m : AnalyticElement L) • X).map AnalyticElement.eulerDeriv =
          (m : AnalyticElement L) • X.map AnalyticElement.eulerDeriv := fun _ X ↦
      Matrix.ext fun _ _ ↦ by
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Derivation.leibniz, eulerDeriv_natCast, smul_zero, add_zero, smul_eq_mul]
    have hmap_sum : ∀ (s : Finset ℕ) (F : ℕ → Matrix (Fin n) (Fin n) (AnalyticElement L)),
        (∑ a ∈ s, F a).map AnalyticElement.eulerDeriv =
          ∑ a ∈ s, (F a).map AnalyticElement.eulerDeriv := fun _ _ ↦
      Matrix.ext fun _ _ ↦ by simp [Matrix.sum_apply]
    rw [hmap_sub, hmap_smul, hmap_sum]
    let term (a b : ℕ) := A.map (scaledFallDeriv a) * christolIterMat A b
    have hterm : ∀ a ∈ Finset.range (j + 1),
        ((j.choose a : AnalyticElement L) • term a (j - a)).map AnalyticElement.eulerDeriv +
        ((j.choose a : AnalyticElement L) • term a (j - a)) * A =
        (j.choose a : AnalyticElement L) • term (a + 1) (j - a) +
        (j.choose a : AnalyticElement L) • term a (j + 1 - a) +
        (j : AnalyticElement L) • ((j.choose a : AnalyticElement L) • term a (j - a)) :=
      fun a ha ↦ by
      have haj : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      dsimp [term]
      rw [hmap_smul, eulerDeriv_matrix_mul, smul_mul_assoc, ← smul_add, add_assoc, mul_assoc,
        ← mul_add, ← hstep (j - a), show j - a + 1 = j + 1 - a by omega]
      have hda : (A.map (scaledFallDeriv a)).map AnalyticElement.eulerDeriv =
          A.map (scaledFallDeriv (a + 1)) + (a : AnalyticElement L) • A.map (scaledFallDeriv a) :=
        Matrix.ext fun _ _ ↦ by simp [scaledFallDeriv_succ]
      rw [hda, add_mul, smul_mul_assoc, mul_add, Matrix.mul_smul,
        add_assoc (A.map (scaledFallDeriv (a + 1)) * _),
        show (a : AnalyticElement L) • (A.map (scaledFallDeriv a) * christolIterMat A (j - a)) +
          (A.map (scaledFallDeriv a) * christolIterMat A (j + 1 - a) +
            ((j - a : ℕ) : AnalyticElement L) •
              (A.map (scaledFallDeriv a) * christolIterMat A (j - a))) =
          A.map (scaledFallDeriv a) * christolIterMat A (j + 1 - a) +
            (j : AnalyticElement L) • (A.map (scaledFallDeriv a) * christolIterMat A (j - a)) by
          rw [add_left_comm, ← add_smul, ← Nat.cast_add, Nat.add_sub_of_le haj]]
      simp [smul_add, smul_comm (j : AnalyticElement L), add_assoc]
    have hcancel :
        (∑ a ∈ Finset.range (j + 1),
          ((j.choose a : AnalyticElement L) • term a (j - a)).map AnalyticElement.eulerDeriv -
          (j : AnalyticElement L) • (christolIterMat A j).map AnalyticElement.eulerDeriv) +
        ((∑ a ∈ Finset.range (j + 1), (j.choose a : AnalyticElement L) • term a (j - a)) * A -
          ((j : AnalyticElement L) • christolIterMat A j) * A) =
        (∑ a ∈ Finset.range (j + 1), (j.choose a : AnalyticElement L) • term (a + 1) (j - a)) +
        (∑ a ∈ Finset.range (j + 1), (j.choose a : AnalyticElement L) • term a (j + 1 - a)) := by
      rw [Finset.sum_mul, smul_mul_assoc (j : AnalyticElement L), sub_add_sub_comm,
        ← Finset.sum_add_distrib, ← smul_add, Finset.sum_congr rfl hterm,
        Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, ← ih, ← hstep j]
      abel
    change _ = ∑ a ∈ Finset.range (j + 1 + 1),
      ((j + 1).choose a : AnalyticElement L) • term a (j + 1 - a)
    rw [hcancel]
    conv_lhs => rw [Finset.sum_range_succ _ j, Finset.sum_range_succ' _ j]
    conv_rhs => rw [Finset.sum_range_succ' _ (j + 1), Finset.sum_range_succ _ j]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul, Nat.sub_zero,
      Nat.sub_self, term, christolIterMat_zero, mul_one]
    have hmid : (∑ x ∈ Finset.range j, (j.choose x : AnalyticElement L) •
        (A.map (scaledFallDeriv (x + 1)) * christolIterMat A (j - x))) +
        (∑ k ∈ Finset.range j, (j.choose (k + 1) : AnalyticElement L) •
          (A.map (scaledFallDeriv (k + 1)) * christolIterMat A (j + 1 - (k + 1)))) =
        ∑ x ∈ Finset.range j, ((j + 1).choose (x + 1) : AnalyticElement L) •
          (A.map (scaledFallDeriv (x + 1)) * christolIterMat A (j + 1 - (x + 1))) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub, ← add_smul, ← Nat.cast_add, Nat.choose_succ_succ]
    rw [← hmid]; abel

/-- Formal generic-disc fundamental matrix $U_A(X) = \sum_{j \ge 0} \frac{1}{j!} A_j(z) X^j$ in
`Matrix (Fin n) (Fin n) (AnalyticElement L)⟦X⟧`. -/
noncomputable def formalGenericSol {n : ℕ} (A : Matrix (Fin n) (Fin n) (AnalyticElement L)) :
    Matrix (Fin n) (Fin n) (AnalyticElement L)⟦X⟧ :=
  Matrix.of fun i k ↦ PowerSeries.mk fun j ↦
    (j.factorial : AnalyticElement L)⁻¹ * christolIterMat A j i k

@[simp] theorem coeff_formalGenericSol {n : ℕ} (A : Matrix (Fin n) (Fin n) (AnalyticElement L))
    (i k : Fin n) (j : ℕ) :
    (formalGenericSol A i k).coeff j =
      (j.factorial : AnalyticElement L)⁻¹ * christolIterMat A j i k := by simp [formalGenericSol]

@[simp] theorem matEvalZero_formalGenericSol {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AnalyticElement L)) : matEvalZero (formalGenericSol A) = 1 :=
  Matrix.ext fun i k ↦ by
    rw [matEvalZero_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalGenericSol]
    simp

/-- `formalGenericSol A` is invertible as a formal power-series matrix. -/
theorem isUnit_formalGenericSol {n : ℕ} (A : Matrix (Fin n) (Fin n) (AnalyticElement L)) :
    IsUnit (formalGenericSol A) :=
  isUnit_of_matEvalZero_eq_one (matEvalZero_formalGenericSol A)

/-- `formalGenericSol A` bundled as a unit in `(Matrix (Fin n) (Fin n) (AnalyticElement L)⟦X⟧)ˣ`. -/
noncomputable def formalGenericSolUnit {n : ℕ} (A : Matrix (Fin n) (Fin n) (AnalyticElement L)) :
    (Matrix (Fin n) (Fin n) (AnalyticElement L)⟦X⟧)ˣ := (isUnit_formalGenericSol A).unit

@[simp] theorem coe_formalGenericSolUnit {n : ℕ} (A : Matrix (Fin n) (Fin n) (AnalyticElement L)) :
    (formalGenericSolUnit A : Matrix (Fin n) (Fin n) (AnalyticElement L)⟦X⟧) =
      formalGenericSol A := (isUnit_formalGenericSol A).unit_spec

variable [CharZero L]

/-- `formalGenericSol A` solves $(1 + X) \frac{d}{dX} U = \iota_1(A) U$. -/
theorem matShiftedEulerDeriv_formalGenericSol {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AnalyticElement L)) :
    matShiftedEulerDeriv (formalGenericSol A) =
      A.map (Subtype.val ∘ genericDiscHom) * formalGenericSol A := by
  refine Matrix.ext fun i k ↦ PowerSeries.ext fun j ↦ ?_
  rw [matShiftedEulerDeriv_apply, coeff_psShiftedEulerDeriv, coeff_formalGenericSol,
    coeff_formalGenericSol, Matrix.mul_apply, map_sum]
  have hj_fac : (j.factorial : AnalyticElement L) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hj1_fac : ((j + 1 : ℕ) : AnalyticElement L) * ((j + 1).factorial : AnalyticElement L)⁻¹ =
      (j.factorial : AnalyticElement L)⁻¹ := by
    have hne : ((j + 1 : ℕ) : AnalyticElement L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [← mul_assoc ((j + 1 : ℕ) : AnalyticElement L), hj1_fac]
  have hlhs : (j.factorial : AnalyticElement L)⁻¹ * christolIterMat A (j + 1) i k +
      (j : AnalyticElement L) * ((j.factorial : AnalyticElement L)⁻¹ * christolIterMat A j i k) =
      (j.factorial : AnalyticElement L)⁻¹ *
        (christolIterMat A (j + 1) + (j : AnalyticElement L) • christolIterMat A j) i k := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hlhs, christolIterMat_succ_add_nsmul A j, Matrix.sum_apply, Finset.mul_sum]
  simp_rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a ha ↦ ?_
  have haj : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hchoose : (j.factorial : AnalyticElement L)⁻¹ * (j.choose a : AnalyticElement L) *
      (a.factorial : AnalyticElement L) = ((j - a).factorial : AnalyticElement L)⁻¹ := by
    have hja : ((j - a).factorial : AnalyticElement L) ≠ 0 :=
      Nat.cast_ne_zero.mpr (j - a).factorial_ne_zero
    have hcast : (j.choose a : AnalyticElement L) * a.factorial * (j - a).factorial =
        j.factorial := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial haj]
    apply mul_right_cancel₀ hja
    rw [inv_mul_cancel₀ hja, show (j.factorial : AnalyticElement L)⁻¹ * (j.choose a : _) *
        a.factorial * (j - a).factorial = (j.factorial : AnalyticElement L)⁻¹ *
        ((j.choose a : _) * a.factorial * (j - a).factorial) by ring, hcast, inv_mul_cancel₀ hj_fac]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Function.comp_apply,
    Matrix.map_apply, coeff_genericDiscHom, coeff_formalGenericSol, scaledFallDeriv]
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  calc (j.factorial : AnalyticElement L)⁻¹ * ((j.choose a : AnalyticElement L) *
        ((a.factorial : AnalyticElement L) * analyticScaledHasse a (A i m) *
          christolIterMat A (j - a) m k))
      = ((j.factorial : AnalyticElement L)⁻¹ * (j.choose a : AnalyticElement L) *
          (a.factorial : AnalyticElement L)) * analyticScaledHasse a (A i m) *
          christolIterMat A (j - a) m k := by ring
    _ = analyticScaledHasse a (A i m) *
          (((j - a).factorial : AnalyticElement L)⁻¹ * christolIterMat A (j - a) m k) := by
        rw [hchoose]; ring

/-- Uniqueness of solutions to $(1 + X) \frac{d}{dX} W = \iota_1(A) W$ over
`(AnalyticElement L)⟦X⟧`: every formal solution equals `formalGenericSol A * (W(0)).map C`. -/
theorem eq_formalGenericSol_mul_of_matShiftedEulerDeriv {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (AnalyticElement L)}
    {W : Matrix (Fin n) (Fin n) (AnalyticElement L)⟦X⟧}
    (hW : matShiftedEulerDeriv W = A.map (Subtype.val ∘ genericDiscHom) * W) :
    W = formalGenericSol A * (matEvalZero W).map PowerSeries.C := by
  suffices hzero : ∀ D : Matrix (Fin n) (Fin n) (AnalyticElement L)⟦X⟧,
      matEvalZero D = 0 →
      matShiftedEulerDeriv D = A.map (Subtype.val ∘ genericDiscHom) * D → D = 0 by
    apply sub_eq_zero.mp; refine hzero _ (by simp) ?_
    rw [matShiftedEulerDeriv_sub, hW, matShiftedEulerDeriv_mul,
      matShiftedEulerDeriv_formalGenericSol, matShiftedEulerDeriv_map_C, mul_zero, add_zero,
      mul_assoc, mul_sub]
  intro D hD0 hD
  have hcoeff : ∀ j : ℕ, ∀ i k : Fin n, (D i k).coeff j = 0 := fun j ↦ by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | j
      · intro i k
        rw [PowerSeries.coeff_zero_eq_constantCoeff, ← matEvalZero_apply, hD0, Matrix.zero_apply]
      · intro i k
        have heq := congrArg (PowerSeries.coeff j) (congr_fun (congr_fun hD i) k)
        rw [matShiftedEulerDeriv_apply, coeff_psShiftedEulerDeriv, Matrix.mul_apply, map_sum,
          ih j (Nat.lt_succ_self j) i k, mul_zero, add_zero] at heq
        have hrhs : (∑ m : Fin n, (A.map (Subtype.val ∘ genericDiscHom) i m * D m k).coeff j) = 0 :=
          Finset.sum_eq_zero fun m _ ↦ by
            rw [PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun ab hab ↦ ?_
            have := Finset.mem_antidiagonal.mp hab; rw [ih ab.2 (by omega) m k, mul_zero]
        rw [hrhs] at heq
        exact (mul_eq_zero.mp heq).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
  exact Matrix.ext fun i k ↦ PowerSeries.ext fun j ↦ by simp [hcoeff j i k]
end ChristolIterAndFormalSol

section GenericDiscPadicAndMK
private lemma mat_map_one {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] {n : ℕ} (f : R₁ →+* R₂) :
    (1 : Matrix (Fin n) (Fin n) R₁).map f = 1 := f.mapMatrix.map_one
private lemma mat_map_mul {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] {n : ℕ} (f : R₁ →+* R₂)
    (A B : Matrix (Fin n) (Fin n) R₁) : A.map f * B.map f = (A * B).map f :=
  (f.mapMatrix.map_mul A B).symm

/-- Existence of an invertible generic-disc solution matrix
$U \in \mathrm{GL}_n(\mathcal{O}(D(t, 1^-)))$ to $(1 + X) \frac{d}{dX} U = \iota_1(A) U$ over
$E_{\mathbb{C}_p}$. -/
def HasGenericDiscSolution (p : ℕ) [Fact p.Prime] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])) : Prop :=
  ∃ U : (Matrix (Fin n) (Fin n) (PowerSeries.OnOpenDisc.subring (AnalyticElement ℂ_[p]) 1))ˣ,
    matOnOpenDiscEulerDeriv (U : Matrix (Fin n) (Fin n) _) =
      A.map genericDiscHom * (U : Matrix (Fin n) (Fin n) _)

/-- Unfolding characterization of `HasGenericDiscSolution p A`. -/
@[simp] theorem hasGenericDiscSolution_iff (p : ℕ) [Fact p.Prime] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])) :
    HasGenericDiscSolution p A ↔
      ∃ U : (Matrix (Fin n) (Fin n) (PowerSeries.OnOpenDisc.subring (AnalyticElement ℂ_[p]) 1))ˣ,
        matOnOpenDiscEulerDeriv (U : Matrix (Fin n) (Fin n) _) =
          A.map genericDiscHom * (U : Matrix (Fin n) (Fin n) _) := by rfl

/-- `HasGenericDiscSolution p A` holds if and only if both `formalGenericSol A` and its inverse
have all entries converging on the open unit disc `OnOpenDisc 1`. -/
theorem hasGenericDiscSolution_iff_formalGenericSol (p : ℕ) [Fact p.Prime] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])) :
    HasGenericDiscSolution p A ↔
      (∀ i k : Fin n, (formalGenericSol A i k).OnOpenDisc 1) ∧
      (∀ i k : Fin n,
        ((↑(formalGenericSolUnit A)⁻¹ :
          Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])⟦X⟧) i k).OnOpenDisc 1) := by
  let sub := (PowerSeries.OnOpenDisc.subring (AnalyticElement ℂ_[p]) 1).subtype
  have hinj : Function.Injective (sub.mapMatrix (m := Fin n)) := fun X Y h ↦
    Matrix.ext fun i k ↦ Subtype.ext (congr_fun (congr_fun h i) k)
  refine ⟨?_, ?_⟩
  · rintro ⟨U, hU⟩
    let U_ps : Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])⟦X⟧ := U.val.map sub
    let V_ps : Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])⟦X⟧ := (U⁻¹).val.map sub
    have hUV : U_ps * V_ps = 1 := by rw [mat_map_mul sub, Units.mul_inv, mat_map_one sub]
    have hC0_inv : matEvalZero U_ps * matEvalZero V_ps = 1 := by
      rw [← matEvalZero_mul, hUV, matEvalZero_one]
    have hU_ode : matShiftedEulerDeriv U_ps = A.map (Subtype.val ∘ genericDiscHom) * U_ps := by
      calc matShiftedEulerDeriv U_ps
          = (matOnOpenDiscEulerDeriv U.val).map sub := Matrix.ext fun _ _ ↦ rfl
        _ = (A.map genericDiscHom * U.val).map sub := by rw [hU]
        _ = A.map (Subtype.val ∘ genericDiscHom) * U_ps := by rw [← mat_map_mul sub]; rfl
    have hU_eq := eq_formalGenericSol_mul_of_matShiftedEulerDeriv hU_ode
    have hfgs : formalGenericSol A = U_ps * (matEvalZero V_ps).map PowerSeries.C := by
      calc formalGenericSol A
          = formalGenericSol A * ((matEvalZero U_ps * matEvalZero V_ps).map PowerSeries.C) := by
            rw [hC0_inv, mat_map_one PowerSeries.C, mul_one]
        _ = U_ps * (matEvalZero V_ps).map PowerSeries.C := by
            rw [← mat_map_mul PowerSeries.C, ← mul_assoc, ← hU_eq]
    have hinv_eq : (↑(formalGenericSolUnit A)⁻¹ : Matrix _ _ _) =
        (matEvalZero U_ps).map PowerSeries.C * V_ps := by
      have hmul_inv : formalGenericSol A * ((matEvalZero U_ps).map PowerSeries.C * V_ps) = 1 := by
        rw [← mul_assoc, ← hU_eq, hUV]
      calc (↑(formalGenericSolUnit A)⁻¹ : Matrix _ _ _)
          = (↑(formalGenericSolUnit A)⁻¹ : Matrix _ _ _) *
              (formalGenericSol A * ((matEvalZero U_ps).map PowerSeries.C * V_ps)) := by
            rw [hmul_inv, mul_one]
        _ = (matEvalZero U_ps).map PowerSeries.C * V_ps := by
            rw [← mul_assoc, ← coe_formalGenericSolUnit A, Units.inv_mul, one_mul]
    have hmul_disc : ∀ {M N : Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])⟦X⟧},
        (∀ i k, (M i k).OnOpenDisc 1) → (∀ i k, (N i k).OnOpenDisc 1) →
        ∀ i k, ((M * N) i k).OnOpenDisc 1 := fun hM hN i k ↦ by
      rw [Matrix.mul_apply]; exact PowerSeries.OnOpenDisc.sum fun m _ ↦ (hM i m).mul (hN m k)
    refine ⟨fun i k ↦ ?_, fun i k ↦ ?_⟩
    · rw [hfgs]
      exact hmul_disc (fun r c ↦ PowerSeries.OnOpenDisc.mem_subring.mp (U.val r c).2)
        (fun _ _ ↦ PowerSeries.onOpenDisc_C _) i k
    · rw [hinv_eq]
      exact hmul_disc (fun _ _ ↦ PowerSeries.onOpenDisc_C _)
        (fun r c ↦ PowerSeries.OnOpenDisc.mem_subring.mp ((U⁻¹).val r c).2) i k
  · rintro ⟨h1, h2⟩
    let U_m : Matrix (Fin n) (Fin n) (PowerSeries.OnOpenDisc.subring (AnalyticElement ℂ_[p]) 1) :=
      Matrix.of fun i k ↦ ⟨formalGenericSol A i k, PowerSeries.OnOpenDisc.mem_subring.mpr (h1 i k)⟩
    let V_m : Matrix (Fin n) (Fin n) (PowerSeries.OnOpenDisc.subring (AnalyticElement ℂ_[p]) 1) :=
      Matrix.of fun i k ↦ ⟨(↑(formalGenericSolUnit A)⁻¹ : Matrix _ _ _) i k,
        PowerSeries.OnOpenDisc.mem_subring.mpr (h2 i k)⟩
    have hUV : U_m * V_m = 1 :=
      hinj (by rw [map_mul, map_one]; exact Units.mul_inv (formalGenericSolUnit A))
    have hVU : V_m * U_m = 1 :=
      hinj (by rw [map_mul, map_one]; exact Units.inv_mul (formalGenericSolUnit A))
    refine ⟨⟨U_m, V_m, hUV, hVU⟩, hinj ?_⟩
    rw [RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
    exact matShiftedEulerDeriv_formalGenericSol A

private lemma norm_natCast_padic_analytic (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ‖(m : AnalyticElement ℂ_[p])‖ = ‖(m : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℂ_[p] (AnalyticElement ℂ_[p])) m, norm_algebraMap',
    ← map_natCast (algebraMap ℚ_[p] ℂ_[p]) m, norm_algebraMap']

/-- **Christol's convergence lemma** (entrywise): if `HasGenericDiscSolution p A`, then for every
`i, k : Fin n`, $\lim_{j \to \infty} \lVert A_j(z)_{i, k} \rVert = 0$. -/
theorem tendsto_norm_christolIterMat_apply_zero (p : ℕ) [Fact p.Prime] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])}
    (hsol : HasGenericDiscSolution p A) (i k : Fin n) :
    Tendsto (fun j : ℕ ↦ ‖christolIterMat A j i k‖) atTop (𝓝 0) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < p := by positivity
  let r : ℝ := (p : ℝ) ^ (-(1 / (2 * (p : ℝ))))
  have hr0 : 0 < r := Real.rpow_pos_of_pos hp_pos _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos (by positivity))
  have hdisc := (hasGenericDiscSolution_iff_formalGenericSol p A).mp hsol |>.1 i k
  have hrest :=
    (PowerSeries.isRestricted_iff' r _).mp (PowerSeries.onOpenDisc_iff.mp hdisc r hr0 hr1)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrest
  filter_upwards [eventually_ge_atTop (2 * p)] with j hj
  rw [coeff_formalGenericSol, norm_mul, norm_inv, norm_natCast_padic_analytic]
  have hfac_le : ‖(j.factorial : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((j / p : ℕ) : ℝ)) := by
    have hnorm_eq := TauCeti.norm_factorial_eq_norm_factorial_div_mul_pow (p := p) 1 j
    simp only [Finset.sum_range_one, zero_add, pow_one, PadicInt.norm_p] at hnorm_eq
    have hcast : ‖(j.factorial : ℚ_[p])‖ = ‖(j.factorial : ℤ_[p])‖ := by
      simpa using (@PadicInt.norm_def p _ (j.factorial : ℤ_[p])).symm
    rw [hcast, hnorm_eq, Real.rpow_neg hp_pos.le, Real.rpow_natCast, inv_pow]
    exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)
  have hfac_pos : 0 < ‖(j.factorial : ℚ_[p])‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
  have hdiv : (j : ℝ) / (p : ℝ) - 1 ≤ ((j / p : ℕ) : ℝ) := by
    rw [div_sub_one hp_pos.ne', div_le_iff₀ hp_pos]
    have := Nat.div_add_mod j p; have := Nat.mod_lt j hp.pos
    have : (j : ℝ) < (((j / p : ℕ) : ℝ) + 1) * (p : ℝ) := by
      exact_mod_cast (by nlinarith : j < (j / p + 1) * p)
    linarith
  have hinv_ge : (p : ℝ) ^ ((j : ℝ) / (p : ℝ) - 1) ≤ ‖(j.factorial : ℚ_[p])‖⁻¹ :=
    (Real.rpow_le_rpow_of_exponent_le hp1.le hdiv).trans
      ((by rw [Real.rpow_neg hp_pos.le, inv_inv] :
        (p : ℝ) ^ (((j / p : ℕ) : ℝ)) = ((p : ℝ) ^ (-((j / p : ℕ) : ℝ)))⁻¹).trans_le
        (inv_anti₀ hfac_pos hfac_le))
  have hr_pow : r ^ j = (p : ℝ) ^ (-((j : ℝ) / (2 * (p : ℝ)))) := by
    dsimp [r]; rw [← Real.rpow_natCast _ j, ← Real.rpow_mul hp_pos.le]; congr 1; ring
  have hone : 1 ≤ ‖(j.factorial : ℚ_[p])‖⁻¹ * r ^ j := by
    calc (1 : ℝ) = (p : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (p : ℝ) ^ ((j : ℝ) / (2 * (p : ℝ)) - 1) := by
          refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
          have hj_le : (2 : ℝ) * (p : ℝ) ≤ j := by exact_mod_cast hj
          rw [sub_nonneg, one_le_div (by positivity)]; linarith
      _ = (p : ℝ) ^ ((j : ℝ) / (p : ℝ) - 1) * r ^ j := by
          rw [hr_pow, ← Real.rpow_add hp_pos]; congr 1; ring
      _ ≤ ‖(j.factorial : ℚ_[p])‖⁻¹ * r ^ j :=
          mul_le_mul_of_nonneg_right hinv_ge (pow_nonneg hr0.le j)
  calc ‖christolIterMat A j i k‖ = 1 * ‖christolIterMat A j i k‖ := (one_mul _).symm
    _ ≤ (‖(j.factorial : ℚ_[p])‖⁻¹ * r ^ j) * ‖christolIterMat A j i k‖ :=
        mul_le_mul_of_nonneg_right hone (norm_nonneg _)
    _ = (‖(j.factorial : ℚ_[p])‖⁻¹ * ‖christolIterMat A j i k‖) * r ^ j := by ring

/-- **Christol's convergence lemma** (matrix sup norm): if `HasGenericDiscSolution p A`, then
$\lim_{j \to \infty} \lVert A_j(z) \rVert = 0$. -/
theorem tendsto_matMaxNorm_christolIterMat_zero (p : ℕ) [Fact p.Prime] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])} (hsol : HasGenericDiscSolution p A) :
    Tendsto (fun j : ℕ ↦ matMaxNorm (christolIterMat A j)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_all.mpr fun ij : Fin n × Fin n ↦
    (tendsto_norm_christolIterMat_apply_zero p hsol ij.1 ij.2).eventually
      (gt_mem_nhds (half_pos hε)))
  refine ⟨N, fun j hj ↦ ?_⟩; rw [dist_zero_right, Real.norm_of_nonneg (matMaxNorm_nonneg _)]
  exact ((matMaxNorm_le_iff (half_pos hε).le).mpr fun i k ↦ (hN j hj (i, k)).le).trans_lt
    (half_lt_self hε)

private lemma norm_algebraMap_intermediateField {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) (x : K) : ‖algebraMap K ℂ_[p] x‖ = ‖x‖ := rfl

/-- Canonical isometric embedding `AnalyticElement K →+* AnalyticElement ℂ_[p]` for a complete
intermediate field `ℚ_[p] ≤ K ≤ ℂ_[p]`. -/
noncomputable def analyticToPadicComplex {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] :
    AnalyticElement K →+* AnalyticElement ℂ_[p] :=
  AnalyticElement.map (algebraMap K ℂ_[p]) (norm_algebraMap_intermediateField K)

@[simp] theorem norm_analyticToPadicComplex {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] (f : AnalyticElement K) :
    ‖analyticToPadicComplex K f‖ = ‖f‖ :=
  AnalyticElement.norm_map (algebraMap K ℂ_[p]) (norm_algebraMap_intermediateField K) f

@[simp] theorem coeff_val_analyticToPadicComplex {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] (f : AnalyticElement K) (k : ℤ) :
    (analyticToPadicComplex K f).val.coeff k = algebraMap K ℂ_[p] (f.val.coeff k) := by
  rw [analyticToPadicComplex, AnalyticElement.val_map, AmiceRing.coeff_map]

theorem coeff_toAmice_analyticToPadicComplex {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] (f : AnalyticElement K) (k : ℤ) :
    (AnalyticElement.toAmice (analyticToPadicComplex K f)).coeff k =
      algebraMap K ℂ_[p] ((AnalyticElement.toAmice f).coeff k) := by
  rw [analyticToPadicComplex, AnalyticElement.toAmice_map, AmiceRing.coeff_map]

/-- Constant Laurent coefficient $f_0$ of an analytic element (`f(0)` when $f \in E_{0, L}$). -/
noncomputable def analyticEvalZero {L : Type u} [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] (f : AnalyticElement L) : L :=
  (AnalyticElement.toAmice f).coeff 0

@[simp] theorem analyticEvalZero_apply {L : Type u} [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] (f : AnalyticElement L) :
    analyticEvalZero f = (AnalyticElement.toAmice f).coeff 0 := by rfl

theorem analyticEvalZero_analyticToPadicComplex {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] (f : AnalyticElement K) :
    analyticEvalZero (analyticToPadicComplex K f) = algebraMap K ℂ_[p] (analyticEvalZero f) := by
  rw [analyticEvalZero, analyticEvalZero, analyticToPadicComplex, AnalyticElement.toAmice_map,
    AmiceRing.coeff_map]

/-- Over an algebraically closed field, a square matrix `M` satisfies `M ^ n = 0` iff all of its
eigenvalues are `0`. -/
theorem pow_eq_zero_iff_forall_hasEigenvalue_eq_zero {F : Type*} [Field F] [IsAlgClosed F]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    M ^ n = 0 ↔ ∀ μ : F, Module.End.HasEigenvalue (Matrix.toLin' M) μ → μ = 0 := by
  refine ⟨fun hnil μ hμ ↦ ?_, fun heig ↦ ?_⟩
  · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hμ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (hv0 (Subsingleton.elim v 0)).elim
    · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv
      have hpow : ∀ k : ℕ, (M ^ k) *ᵥ v = (μ ^ k) • v := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, ← pow_succ]
      have h0 := hpow n; rw [hnil, Matrix.zero_mulVec, eq_comm, smul_eq_zero] at h0
      exact (pow_eq_zero_iff hn.ne').mp (h0.resolve_right hv0)
  · have hmon : M.charpoly.Monic := M.charpoly_monic
    have hsp : M.charpoly.Splits := IsAlgClosed.splits M.charpoly
    have hroots : ∀ a ∈ M.charpoly.roots, a = 0 := fun a ha ↦ by
      have hdet : (Matrix.scalar (Fin n) a - M).det = 0 := by
        rw [← Matrix.eval_charpoly]; exact (Polynomial.mem_roots hmon.ne_zero).mp ha
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      refine heig a ((Submodule.ne_bot_iff _).mpr ⟨v, ?_, hv0⟩)
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      have hsc : Matrix.scalar (Fin n) a *ᵥ v = a • v := funext fun i ↦ by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i
          (fun b _ hb ↦ by simp [Matrix.scalar_apply, hb.symm]) (by simp)]; simp
      rw [Matrix.sub_mulVec, hsc, sub_eq_zero] at hv; exact hv.symm
    have hchar : M.charpoly = Polynomial.X ^ n := by
      have hprod := hsp.eq_prod_roots_of_monic hmon
      have hmap : M.charpoly.roots.map (fun a ↦ Polynomial.X - Polynomial.C a) =
          Multiset.replicate M.charpoly.roots.card (Polynomial.X : F[X]) := by
        rw [Multiset.eq_replicate]; refine ⟨by simp, fun q hq ↦ ?_⟩
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hq; simp [hroots a ha]
      rw [hmap, Multiset.prod_replicate, ← hsp.natDegree_eq_card_roots,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hprod
      exact hprod
    have hch := Matrix.aeval_self_charpoly M
    rwa [hchar, map_pow, Polynomial.aeval_X] at hch

/-- The class $\mathcal{M}_K$ (`def_m_p`): square matrices $A \in M_n(E_{0, K})$ such that all
eigenvalues of $A(0)$ vanish and $\delta U = A U$ admits an invertible generic-disc solution on
$D(t, 1^-)$. -/
def MemMK (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AnalyticElement K)) : Prop :=
  (∀ i j : Fin n, A i j ∈ DiscAnalyticElement K ℂ_[p]) ∧
  (A.map analyticEvalZero) ^ n = 0 ∧
  HasGenericDiscSolution p (A.map (analyticToPadicComplex K))

/-- Unfolding characterization of `MemMK p K A`. -/
theorem memMK_iff (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) (AnalyticElement K)) :
    MemMK p K A ↔ (∀ i j : Fin n, A i j ∈ DiscAnalyticElement K ℂ_[p]) ∧
      (A.map analyticEvalZero) ^ n = 0 ∧
      HasGenericDiscSolution p (A.map (analyticToPadicComplex K)) := Iff.rfl

/-- Equivalence of `MemMK` with the condition that every eigenvalue of $A(0)$ in $\mathbb{C}_p$ is
zero (`def_m_p`(ii)). -/
theorem memMK_iff_eigenvalues (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] {n : ℕ} (A : Matrix (Fin n) (Fin n) (AnalyticElement K)) :
    MemMK p K A ↔
      (∀ i j : Fin n, A i j ∈ DiscAnalyticElement K ℂ_[p]) ∧
      (∀ μ : ℂ_[p],
        Module.End.HasEigenvalue
          (Matrix.toLin' ((A.map analyticEvalZero).map (algebraMap K ℂ_[p]))) μ → μ = 0) ∧
      HasGenericDiscSolution p (A.map (analyticToPadicComplex K)) := by
  refine and_congr_right' (and_congr_left' ?_)
  rw [← pow_eq_zero_iff_forall_hasEigenvalue_eq_zero]
  let φ := (algebraMap K ℂ_[p]).mapMatrix (m := Fin n)
  have hinj : Function.Injective φ := fun X Y h ↦
    Matrix.ext fun i j ↦ (algebraMap K ℂ_[p]).injective (congr_fun (congr_fun h i) j)
  have hpow_eq : φ ((A.map analyticEvalZero) ^ n) =
      ((A.map analyticEvalZero).map (algebraMap K ℂ_[p])) ^ n := map_pow φ _ n
  exact ⟨fun h ↦ by rw [← hpow_eq, h, map_zero], fun h ↦ hinj (by rw [hpow_eq, map_zero, h])⟩
end GenericDiscPadicAndMK

end Papers.arxiv_2502_00768
