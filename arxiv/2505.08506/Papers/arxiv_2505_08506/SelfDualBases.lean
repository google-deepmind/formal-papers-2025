module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duy Ho, Trygve Johnsen, "On the
   hull-variation problem of equivalent vector rank metric codes", arXiv:2505.08506 (v2),
   https://arxiv.org/abs/2505.08506v2, DOI: https://doi.org/10.3934/amc.2026005. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08506.AssociatedCodes
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Explicit Finite Field Extensions and Self-Dual Bases

This module constructs explicit non-degenerate finite field extensions `L / F` and verifies concrete
self-dual bases (`IsSelfDualBasis`) across all characteristic and cardinality regimes considered in
Sections 3 and 4 of Duy Ho and Trygve Johnsen, *On the hull-variation problem of equivalent vector
rank-metric codes* (`arXiv:2505.08506v2`), under standard Lean axioms:

1. **Quaternary field `\mathbb{F}_4 / \mathbb{F}_2` (`q = 2` even, `m = 2`)**: `F4` as
   `AdjoinRoot (X^2 + X + 1)` over `ZMod 2`, generator `f4Omega` (`\omega^2 = \omega + 1`,
   `\omega^3 = 1`), and self-dual basis `f4SelfDualBasis = (\omega, \omega^2)`.
2. **Cubic ternary field `\mathbb{F}_{27} / \mathbb{F}_3` (`q = 3` odd, `m = 3` odd)**: `F27` as
   `AdjoinRoot (X^3 + X^2 + X + 2)` over `ZMod 3`, generator `f27Alpha`, and self-dual basis
   `f27SelfDualBasis = (\alpha^2, 1 + 2 \alpha, \alpha + \alpha^2)`.
3. **Quadratic extension `\mathbb{F}_{16} / \mathbb{F}_4` (`q = 4 > 3` even, `m = 2`)**: `F16` as
   `AdjoinRoot (X^2 + X + \omega)` over `F4`, generator `f16Beta`, and self-dual basis
   `f16SelfDualBasis = (\beta, \beta + 1)`.

## Main declarations

* `f4Poly`, `F4`, `card_f4`, `three_lt_card_f4`, `finrank_f4`, `f4Omega`, `f4Omega_sq`,
  `f4Omega_cube`, `f4SelfDualBasis`, `isSelfDualBasis_f4SelfDualBasis`.
* `f27Poly`, `F27`, `card_f27`, `finrank_f27`, `f27Alpha`, `f27SelfDualBasis`,
  `isSelfDualBasis_f27SelfDualBasis`.
* `f16Poly`, `F16`, `card_f16`, `finrank_f16`, `f16Beta`, `f16Beta_sq`, `f16SelfDualBasis`,
  `isSelfDualBasis_f16SelfDualBasis`.

## Source correspondence

* `Hull201025__3_.tex`:
  * Section 2.4 & Section 4, self-dual basis regime (lines 351–357, 957–962):
    `f4SelfDualBasis`, `isSelfDualBasis_f4SelfDualBasis`,
    `f27SelfDualBasis`, `isSelfDualBasis_f27SelfDualBasis`,
    `f16SelfDualBasis`, `isSelfDualBasis_f16SelfDualBasis`.
  * Section 3, Examples 1 & 2, field `\mathbb{F}_4 = \{0, 1, \omega, \omega^2\}` (lines 586, 844):
    `F4`, `f4Omega`, `f4Omega_sq`, `f4Omega_cube`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2505_08506

/-! ### Private trace-orthonormal basis and `AdjoinRoot` helpers -/

private lemma linearIndependent_of_trace_orthonormal {F L : Type*} [Field F] [CommRing L]
    [Algebra F L] {m : ℕ} {v : Fin m → L}
    (hv : ∀ i j : Fin m, Algebra.trace F L (v i * v j) = if i = j then 1 else 0) :
    LinearIndependent F v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have htr : Algebra.trace F L ((∑ i : Fin m, c i • v i) * v j) = 0 := by
    rw [hc, zero_mul, map_zero]
  rw [Finset.sum_mul] at htr
  simp only [Algebra.smul_mul_assoc, map_sum, map_smul, smul_eq_mul, hv] at htr
  simpa using htr

private def basisOfTraceOrthonormal {F L : Type*} [Field F] [CommRing L] [Algebra F L]
    [FiniteDimensional F L] {m : ℕ} (hfin : Module.finrank F L = m) (v : Fin m → L)
    (hv : ∀ i j : Fin m, Algebra.trace F L (v i * v j) = if i = j then 1 else 0) :
    Module.Basis (Fin m) F L :=
  basisOfLinearIndependentOfCardEqFinrank' v
    (linearIndependent_of_trace_orthonormal hv) (by rw [Fintype.card_fin, hfin])

private lemma trace_adjoinRoot_root {K : Type*} [Field K] {f : Polynomial K} (hf : f.Monic)
    (hd : 0 < f.natDegree) :
    Algebra.trace K (AdjoinRoot f) (AdjoinRoot.root f) = -f.nextCoeff := by
  have hf0 : f ≠ 0 := hf.ne_zero
  let pb := AdjoinRoot.powerBasis hf0
  have hdeg : f.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hf0]; exact Nat.cast_ne_zero.mpr hd.ne'
  have _ : Nontrivial (AdjoinRoot f) := AdjoinRoot.nontrivial f hdeg
  have htr := pb.trace_gen_eq_nextCoeff_minpoly
  rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic hf hf0] at htr
  simpa [pb] using htr

private lemma trace_natCast_mul {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]
    (n : ℕ) (x : L) :
    Algebra.trace K L ((n : L) * x) = (n : K) * Algebra.trace K L x := by
  rw [← map_natCast (algebraMap K L) n, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-! ### 1. Explicit finite field `\mathbb{F}_4` and self-dual basis `(\omega, \omega^2)` -/

/-- The defining polynomial `X^2 + X + 1` of `\mathbb{F}_4` over `ZMod 2`. -/
def f4Poly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 2 + Polynomial.X + 1

private lemma f4Poly_def :
    f4Poly = Polynomial.X ^ 2 + Polynomial.X + 1 := rfl

private lemma monic_f4Poly : f4Poly.Monic := by
  rw [f4Poly_def, add_assoc]
  exact Polynomial.monic_X_pow_add
    (lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (by compute_degree!) (by compute_degree!)))

private lemma natDegree_f4Poly : f4Poly.natDegree = 2 := by
  rw [f4Poly_def]
  compute_degree!

/-- `f4Poly` is nonzero in `(ZMod 2)[X]`. -/
theorem f4Poly_ne_zero : f4Poly ≠ 0 :=
  monic_f4Poly.ne_zero

/-- The polynomial `X^2 + X + 1` is irreducible over `ZMod 2`. -/
theorem irreducible_f4Poly : Irreducible f4Poly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x ↦ ?_
  · rw [natDegree_f4Poly]; decide
  · rw [f4Poly_def, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    fin_cases x <;> decide

/-- `Fact` instance recording irreducibility of `f4Poly`. -/
instance instFactIrreducibleF4Poly : Fact (Irreducible f4Poly) :=
  ⟨irreducible_f4Poly⟩

/-- Explicit finite field `\mathbb{F}_4 = (ZMod 2)[X] / (X^2 + X + 1)` of order `4`. -/
abbrev F4 : Type :=
  AdjoinRoot f4Poly

/-- Finite-type structure on `F4` via coordinates in the power basis over `ZMod 2`. -/
instance instFintypeF4 : Fintype F4 :=
  Fintype.ofEquiv (Fin (AdjoinRoot.powerBasis f4Poly_ne_zero).dim → ZMod 2)
    (AdjoinRoot.powerBasis f4Poly_ne_zero).basis.equivFun.symm.toEquiv

/-- `F4` is finite-dimensional over `ZMod 2`. -/
instance instFiniteDimensionalZModTwoF4 : FiniteDimensional (ZMod 2) F4 :=
  monic_f4Poly.finite_adjoinRoot

/-- The cardinality of `F4` is `4`. -/
theorem card_f4 : Fintype.card F4 = 4 := by
  let pb := AdjoinRoot.powerBasis f4Poly_ne_zero
  change @Fintype.card F4 (Fintype.ofEquiv _ pb.basis.equivFun.symm.toEquiv) = 4
  rw [Fintype.ofEquiv_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simp [pb, natDegree_f4Poly]

/-- `F4` has strictly more than `3` elements (`|F4| = 4 > 3`). -/
theorem three_lt_card_f4 : 3 < Fintype.card F4 := by
  rw [card_f4]; omega

/-- The `ZMod 2`-dimension of `F4` equals `2`. -/
theorem finrank_f4 : Module.finrank (ZMod 2) F4 = 2 := by
  rw [(AdjoinRoot.powerBasis f4Poly_ne_zero).finrank]
  simp [natDegree_f4Poly]

/-- The distinguished generator `\omega \in F4` satisfying `\omega^2 = \omega + 1`. -/
def f4Omega : F4 :=
  AdjoinRoot.root f4Poly

private lemma f4Omega_def : f4Omega = AdjoinRoot.root f4Poly := rfl

/-- Characteristic-`2` identity `(2 : F4) = 0`. -/
theorem f4_two_eq_zero : (2 : F4) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) F4) 2, show (2 : ZMod 2) = 0 by decide, map_zero]

/-- Defining polynomial relation `\omega^2 + \omega + 1 = 0` in `F4`. -/
theorem f4_omega_rel : f4Omega ^ 2 + f4Omega + 1 = 0 := by
  have h := AdjoinRoot.eval₂_root f4Poly
  rw [f4Poly_def, Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_one] at h
  exact h

/-- Defining quadratic relation `\omega^2 = \omega + 1` in `F4`. -/
theorem f4Omega_sq : f4Omega ^ 2 = f4Omega + 1 := by
  linear_combination f4_omega_rel - f4Omega * f4_two_eq_zero - f4_two_eq_zero

/-- Multiplicative order-`3` identity `\omega^3 = 1` in `F4`. -/
theorem f4Omega_cube : f4Omega ^ 3 = 1 := by
  linear_combination (f4Omega - 1) * f4_omega_rel

/-- `\omega` is nonzero in `F4`. -/
theorem f4Omega_ne_zero : f4Omega ≠ 0 := fun h ↦
  one_ne_zero (by linear_combination f4_omega_rel - (f4Omega + 1) * h)

/-- `\omega` is distinct from `1` in `F4`. -/
theorem f4Omega_ne_one : f4Omega ≠ 1 := fun h ↦
  one_ne_zero (by linear_combination f4_omega_rel - (f4Omega + 2) * h - f4_two_eq_zero)

/-- `1 + \omega` is nonzero in `F4`. -/
theorem one_add_f4Omega_ne_zero : (1 : F4) + f4Omega ≠ 0 := fun h ↦
  f4Omega_ne_one (by linear_combination h - f4_two_eq_zero)

/-- The field trace `\mathrm{Tr}_{F4 / \mathbb{F}_2}(1)` vanishes. -/
theorem trace_f4_one : Algebra.trace (ZMod 2) F4 1 = 0 := by
  have h := Algebra.trace_algebraMap_of_basis
    (AdjoinRoot.powerBasis f4Poly_ne_zero).basis (1 : ZMod 2)
  rw [map_one, Fintype.card_fin, AdjoinRoot.powerBasis_dim, natDegree_f4Poly] at h
  exact h.trans (by decide)

/-- The field trace `\mathrm{Tr}_{F4 / \mathbb{F}_2}(\omega)` equals `1`. -/
theorem trace_f4Omega : Algebra.trace (ZMod 2) F4 f4Omega = 1 := by
  have htr : Algebra.trace (ZMod 2) F4 f4Omega = -f4Poly.nextCoeff :=
    trace_adjoinRoot_root monic_f4Poly (by rw [natDegree_f4Poly]; omega)
  have hnc : f4Poly.nextCoeff = 1 := by
    rw [Polynomial.nextCoeff_of_natDegree_pos (by rw [natDegree_f4Poly]; omega), natDegree_f4Poly,
      f4Poly_def]
    simp [Polynomial.coeff_one]
  rw [htr, hnc]; decide

/-- The field trace `\mathrm{Tr}_{F4 / \mathbb{F}_2}(\omega^2)` equals `1`. -/
theorem trace_f4Omega_sq : Algebra.trace (ZMod 2) F4 (f4Omega ^ 2) = 1 := by
  rw [f4Omega_sq, map_add, trace_f4Omega, trace_f4_one, add_zero]

private def f4BasisVec : Fin 2 → F4
  | 0 => f4Omega
  | 1 => f4Omega ^ 2

private lemma f4_selfDual_trace (i j : Fin 2) :
    Algebra.trace (ZMod 2) F4 (f4BasisVec i * f4BasisVec j) = if i = j then 1 else 0 := by
  have h3 : Algebra.trace (ZMod 2) F4 (f4Omega ^ 3) = 0 := by rw [f4Omega_cube, trace_f4_one]
  have h4 : Algebra.trace (ZMod 2) F4 (f4Omega ^ 4) = 1 := by
    rw [show f4Omega ^ 4 = f4Omega ^ 3 * f4Omega by ring, f4Omega_cube, one_mul, trace_f4Omega]
  fin_cases i <;> fin_cases j <;> dsimp [f4BasisVec]
  · rw [← sq, trace_f4Omega_sq]
  · rw [show f4Omega * f4Omega ^ 2 = f4Omega ^ 3 by ring, h3]
  · rw [show f4Omega ^ 2 * f4Omega = f4Omega ^ 3 by ring, h3]
  · rw [show f4Omega ^ 2 * f4Omega ^ 2 = f4Omega ^ 4 by ring, h4]

/-- The self-dual `ZMod 2`-basis `(\omega, \omega^2)` of `F4`. -/
def f4SelfDualBasis : Module.Basis (Fin 2) (ZMod 2) F4 :=
  basisOfTraceOrthonormal finrank_f4 f4BasisVec f4_selfDual_trace

@[simp]
theorem f4SelfDualBasis_apply (i : Fin 2) :
    f4SelfDualBasis i = ![f4Omega, f4Omega ^ 2] i := by
  simp only [f4SelfDualBasis, basisOfTraceOrthonormal, coe_basisOfLinearIndependentOfCardEqFinrank']
  fin_cases i <;> rfl

/-- `f4SelfDualBasis = (\omega, \omega^2)` is a self-dual `ZMod 2`-basis of `F4`. -/
theorem isSelfDualBasis_f4SelfDualBasis : IsSelfDualBasis f4SelfDualBasis := by
  rw [isSelfDualBasis_iff, areTraceDualBases_iff]
  intro i j
  rw [f4SelfDualBasis_apply, f4SelfDualBasis_apply]
  have h := f4_selfDual_trace i j
  fin_cases i <;> fin_cases j <;> exact h

/-! ### 2. Odd-characteristic self-dual basis witness: `\mathbb{F}_{27} / \mathbb{F}_3` -/

/-- The defining cubic polynomial `X^3 + X^2 + X + 2` of `\mathbb{F}_{27}` over `ZMod 3`. -/
def f27Poly : Polynomial (ZMod 3) :=
  Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 2

private lemma f27Poly_def :
    f27Poly = Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 2 := rfl

private lemma monic_f27Poly : f27Poly.Monic := by
  rw [f27Poly_def, add_assoc, add_assoc]
  exact Polynomial.monic_X_pow_add
    (lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (by compute_degree!)
        (lt_of_le_of_lt (Polynomial.degree_add_le _ _)
          (max_lt (by compute_degree!) (by compute_degree!)))))

private lemma natDegree_f27Poly : f27Poly.natDegree = 3 := by
  rw [f27Poly_def]
  compute_degree!

/-- `f27Poly` is nonzero in `(ZMod 3)[X]`. -/
theorem f27Poly_ne_zero : f27Poly ≠ 0 :=
  monic_f27Poly.ne_zero

/-- The cubic `X^3 + X^2 + X + 2` is irreducible over `ZMod 3`. -/
theorem irreducible_f27Poly : Irreducible f27Poly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x ↦ ?_
  · rw [natDegree_f27Poly]; decide
  · rw [f27Poly_def, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_add,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    fin_cases x <;> decide

/-- `Fact` instance recording irreducibility of `f27Poly`. -/
instance instFactIrreducibleF27Poly : Fact (Irreducible f27Poly) :=
  ⟨irreducible_f27Poly⟩

/-- Explicit finite field `\mathbb{F}_{27} = (ZMod 3)[X] / (X^3 + X^2 + X + 2)` of order `27`. -/
abbrev F27 : Type :=
  AdjoinRoot f27Poly

/-- Finite-type structure on `F27` via coordinates in the power basis over `ZMod 3`. -/
instance instFintypeF27 : Fintype F27 :=
  Fintype.ofEquiv (Fin (AdjoinRoot.powerBasis f27Poly_ne_zero).dim → ZMod 3)
    (AdjoinRoot.powerBasis f27Poly_ne_zero).basis.equivFun.symm.toEquiv

/-- `F27` is finite-dimensional over `ZMod 3`. -/
instance instFiniteDimensionalZModThreeF27 : FiniteDimensional (ZMod 3) F27 :=
  monic_f27Poly.finite_adjoinRoot

/-- The cardinality of `F27` is `27`. -/
theorem card_f27 : Fintype.card F27 = 27 := by
  let pb := AdjoinRoot.powerBasis f27Poly_ne_zero
  change @Fintype.card F27 (Fintype.ofEquiv _ pb.basis.equivFun.symm.toEquiv) = 27
  rw [Fintype.ofEquiv_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simp [pb, natDegree_f27Poly]

/-- The `ZMod 3`-dimension of `F27` equals `3`. -/
theorem finrank_f27 : Module.finrank (ZMod 3) F27 = 3 := by
  rw [(AdjoinRoot.powerBasis f27Poly_ne_zero).finrank]
  simp [natDegree_f27Poly]

/-- The adjoined root `\alpha \in F27` of `X^3 + X^2 + X + 2`. -/
def f27Alpha : F27 :=
  AdjoinRoot.root f27Poly

/-- Characteristic-`3` identity `(3 : F27) = 0`. -/
theorem f27_three_eq_zero : (3 : F27) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 3) F27) 3, show (3 : ZMod 3) = 0 by decide, map_zero]

/-- Defining cubic relation `\alpha^3 + \alpha^2 + \alpha + 2 = 0` in `F27`. -/
theorem f27_alpha_rel : f27Alpha ^ 3 + f27Alpha ^ 2 + f27Alpha + 2 = 0 := by
  have h := AdjoinRoot.eval₂_root f27Poly
  rw [f27Poly_def, Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_add,
    Polynomial.eval₂_X_pow, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat] at h
  exact h

private lemma f27Alpha_cube : f27Alpha ^ 3 = 2 * f27Alpha ^ 2 + 2 * f27Alpha + 1 := by
  linear_combination f27_alpha_rel - (f27Alpha ^ 2 + f27Alpha + 1) * f27_three_eq_zero

private lemma trace_f27_one : Algebra.trace (ZMod 3) F27 1 = 0 := by
  have h := Algebra.trace_algebraMap_of_basis
    (AdjoinRoot.powerBasis f27Poly_ne_zero).basis (1 : ZMod 3)
  rw [map_one, Fintype.card_fin, AdjoinRoot.powerBasis_dim, natDegree_f27Poly] at h
  exact h.trans (by decide)

private lemma trace_f27Alpha : Algebra.trace (ZMod 3) F27 f27Alpha = 2 := by
  have htr : Algebra.trace (ZMod 3) F27 f27Alpha = -f27Poly.nextCoeff :=
    trace_adjoinRoot_root monic_f27Poly (by rw [natDegree_f27Poly]; omega)
  have hnc : f27Poly.nextCoeff = 1 := by
    have hd : 0 < f27Poly.natDegree := by rw [natDegree_f27Poly]; omega
    rw [Polynomial.nextCoeff_of_natDegree_pos hd, natDegree_f27Poly, f27Poly_def]
    simp [Polynomial.coeff_X]
  rw [htr, hnc]; decide

private lemma f27_frobenius_rel :
    (f27Alpha ^ 3) ^ 3 + (f27Alpha ^ 3) ^ 2 + f27Alpha ^ 3 + 2 = 0 := by
  have hmul3 : ∀ x : F27, 3 * x = 0 := fun x ↦ by rw [f27_three_eq_zero, zero_mul]
  have hpow3 : ∀ a b : F27, (a + b) ^ 3 = a ^ 3 + b ^ 3 := fun a b ↦ by
    calc (a + b) ^ 3 = a ^ 3 + b ^ 3 + (3 * (a ^ 2 * b) + 3 * (a * b ^ 2)) := by ring
      _ = a ^ 3 + b ^ 3 := by rw [hmul3, hmul3]; ring
  have h2pow3 : (2 : F27) ^ 3 = 2 := by
    calc (2 : F27) ^ 3 = 2 + 2 * (3 * 1) := by ring
      _ = 2 := by rw [hmul3]; ring
  have hcube0 : (f27Alpha ^ 3 + f27Alpha ^ 2 + f27Alpha + 2) ^ 3 = 0 := by
    rw [f27_alpha_rel]; ring
  rw [hpow3, hpow3, hpow3, h2pow3, ← pow_mul, ← pow_mul, mul_comm 2 3, pow_mul] at hcube0
  simpa only [← pow_mul] using hcube0

private lemma trace_f27Alpha_cube : Algebra.trace (ZMod 3) F27 (f27Alpha ^ 3) = 2 := by
  have hroot3 : Polynomial.aeval (f27Alpha ^ 3) f27Poly = 0 := by
    dsimp only [f27Poly]
    simp only [map_add, map_pow, Polynomial.aeval_X, map_ofNat]
    exact f27_frobenius_rel
  let φ : F27 →ₐ[ZMod 3] F27 :=
    AdjoinRoot.liftAlgHom f27Poly (Algebra.ofId (ZMod 3) F27) (f27Alpha ^ 3) hroot3
  let e : F27 ≃ₐ[ZMod 3] F27 :=
    AlgEquiv.ofBijective φ (Finite.injective_iff_bijective.mp φ.toRingHom.injective)
  have he : e f27Alpha = f27Alpha ^ 3 := AdjoinRoot.liftAlgHom_root f27Poly _ (f27Alpha ^ 3) hroot3
  rw [← he, Algebra.trace_eq_of_algEquiv e f27Alpha, trace_f27Alpha]

private lemma trace_f27Alpha_sq : Algebra.trace (ZMod 3) F27 (f27Alpha ^ 2) = 2 := by
  have hexp : Algebra.trace (ZMod 3) F27 (f27Alpha ^ 3) =
      2 * Algebra.trace (ZMod 3) F27 (f27Alpha ^ 2) + 2 * 2 + 0 := by
    rw [f27Alpha_cube, map_add, map_add,
      show (2 : F27) * f27Alpha ^ 2 = ((2 : ℕ) : F27) * f27Alpha ^ 2 from rfl,
      show (2 : F27) * f27Alpha = ((2 : ℕ) : F27) * f27Alpha from rfl,
      trace_natCast_mul 2, trace_natCast_mul 2, trace_f27Alpha, trace_f27_one]
    rfl
  rw [trace_f27Alpha_cube] at hexp
  have hcheck : ∀ t : ZMod 3, 2 = 2 * t + 2 * 2 + 0 → t = 2 := by decide
  exact hcheck _ hexp

private lemma trace_f27Alpha_pow_four : Algebra.trace (ZMod 3) F27 (f27Alpha ^ 4) = 1 := by
  have hmul3 : ∀ x : F27, 3 * x = 0 := fun x ↦ by rw [f27_three_eq_zero, zero_mul]
  have h4 : f27Alpha ^ 4 = ((2 : ℕ) : F27) * f27Alpha + ((2 : ℕ) : F27) * 1 := by
    calc f27Alpha ^ 4
        = f27Alpha * f27Alpha ^ 3 := by ring
      _ = f27Alpha * (2 * f27Alpha ^ 2 + 2 * f27Alpha + 1) := by rw [f27Alpha_cube]
      _ = 2 * f27Alpha ^ 3 + 2 * f27Alpha ^ 2 + f27Alpha := by ring
      _ = 2 * (2 * f27Alpha ^ 2 + 2 * f27Alpha + 1) + 2 * f27Alpha ^ 2 + f27Alpha := by
          rw [f27Alpha_cube]
      _ = 2 * f27Alpha + 2 + 2 * (3 * f27Alpha ^ 2) + 3 * f27Alpha := by ring
      _ = ((2 : ℕ) : F27) * f27Alpha + ((2 : ℕ) : F27) * 1 := by
          rw [hmul3, hmul3]; push_cast; ring
  rw [h4, map_add, trace_natCast_mul 2, trace_natCast_mul 2, trace_f27Alpha, trace_f27_one]
  decide

private def f27BasisVec : Fin 3 → F27
  | 0 => f27Alpha ^ 2
  | 1 => 1 + 2 * f27Alpha
  | 2 => f27Alpha + f27Alpha ^ 2

private lemma f27_selfDual_trace (i j : Fin 3) :
    Algebra.trace (ZMod 3) F27 (f27BasisVec i * f27BasisVec j) = if i = j then 1 else 0 := by
  have htr_lin (c0 c1 c2 c3 c4 : ℕ) :
      Algebra.trace (ZMod 3) F27
        ((c0 : F27) * 1 + (c1 : F27) * f27Alpha + (c2 : F27) * f27Alpha ^ 2 +
          (c3 : F27) * f27Alpha ^ 3 + (c4 : F27) * f27Alpha ^ 4) =
        (c1 : ZMod 3) * 2 + (c2 : ZMod 3) * 2 + (c3 : ZMod 3) * 2 + (c4 : ZMod 3) * 1 := by
    simp only [map_add, trace_natCast_mul, trace_f27_one, trace_f27Alpha, trace_f27Alpha_sq,
      trace_f27Alpha_cube, trace_f27Alpha_pow_four, mul_zero, zero_add]
  fin_cases i <;> fin_cases j <;> dsimp [f27BasisVec]
  · rw [show f27Alpha ^ 2 * f27Alpha ^ 2 =
        ((0 : ℕ) : F27) * 1 + ((0 : ℕ) : F27) * f27Alpha + ((0 : ℕ) : F27) * f27Alpha ^ 2 +
          ((0 : ℕ) : F27) * f27Alpha ^ 3 + ((1 : ℕ) : F27) * f27Alpha ^ 4 by push_cast; ring,
      htr_lin]
    decide
  · rw [show f27Alpha ^ 2 * (1 + 2 * f27Alpha) =
        ((0 : ℕ) : F27) * 1 + ((0 : ℕ) : F27) * f27Alpha + ((1 : ℕ) : F27) * f27Alpha ^ 2 +
          ((2 : ℕ) : F27) * f27Alpha ^ 3 + ((0 : ℕ) : F27) * f27Alpha ^ 4 by push_cast; ring,
      htr_lin]
    decide
  · rw [show f27Alpha ^ 2 * (f27Alpha + f27Alpha ^ 2) =
        ((0 : ℕ) : F27) * 1 + ((0 : ℕ) : F27) * f27Alpha + ((0 : ℕ) : F27) * f27Alpha ^ 2 +
          ((1 : ℕ) : F27) * f27Alpha ^ 3 + ((1 : ℕ) : F27) * f27Alpha ^ 4 by push_cast; ring,
      htr_lin]
    decide
  · rw [show (1 + 2 * f27Alpha) * f27Alpha ^ 2 =
        ((0 : ℕ) : F27) * 1 + ((0 : ℕ) : F27) * f27Alpha + ((1 : ℕ) : F27) * f27Alpha ^ 2 +
          ((2 : ℕ) : F27) * f27Alpha ^ 3 + ((0 : ℕ) : F27) * f27Alpha ^ 4 by push_cast; ring,
      htr_lin]
    decide
  · rw [show (1 + 2 * f27Alpha) * (1 + 2 * f27Alpha) =
        ((1 : ℕ) : F27) * 1 + ((4 : ℕ) : F27) * f27Alpha + ((4 : ℕ) : F27) * f27Alpha ^ 2 +
          ((0 : ℕ) : F27) * f27Alpha ^ 3 + ((0 : ℕ) : F27) * f27Alpha ^ 4 by push_cast; ring,
      htr_lin]
    decide
  · rw [show (1 + 2 * f27Alpha) * (f27Alpha + f27Alpha ^ 2) =
        ((0 : ℕ) : F27) * 1 + ((1 : ℕ) : F27) * f27Alpha + ((3 : ℕ) : F27) * f27Alpha ^ 2 +
          ((2 : ℕ) : F27) * f27Alpha ^ 3 + ((0 : ℕ) : F27) * f27Alpha ^ 4 by push_cast; ring,
      htr_lin]
    decide
  · rw [show (f27Alpha + f27Alpha ^ 2) * f27Alpha ^ 2 =
        ((0 : ℕ) : F27) * 1 + ((0 : ℕ) : F27) * f27Alpha + ((0 : ℕ) : F27) * f27Alpha ^ 2 +
          ((1 : ℕ) : F27) * f27Alpha ^ 3 + ((1 : ℕ) : F27) * f27Alpha ^ 4 by push_cast; ring,
      htr_lin]
    decide
  · rw [show (f27Alpha + f27Alpha ^ 2) * (1 + 2 * f27Alpha) =
        ((0 : ℕ) : F27) * 1 + ((1 : ℕ) : F27) * f27Alpha + ((3 : ℕ) : F27) * f27Alpha ^ 2 +
          ((2 : ℕ) : F27) * f27Alpha ^ 3 + ((0 : ℕ) : F27) * f27Alpha ^ 4 by push_cast; ring,
      htr_lin]
    decide
  · rw [show (f27Alpha + f27Alpha ^ 2) * (f27Alpha + f27Alpha ^ 2) =
        ((0 : ℕ) : F27) * 1 + ((0 : ℕ) : F27) * f27Alpha + ((1 : ℕ) : F27) * f27Alpha ^ 2 +
          ((2 : ℕ) : F27) * f27Alpha ^ 3 + ((1 : ℕ) : F27) * f27Alpha ^ 4 by push_cast; ring,
      htr_lin]
    decide

/-- Explicit self-dual `ZMod 3`-basis `(\alpha^2, 1 + 2 \alpha, \alpha + \alpha^2)` of `F27`. -/
def f27SelfDualBasis : Module.Basis (Fin 3) (ZMod 3) F27 :=
  basisOfTraceOrthonormal finrank_f27 f27BasisVec f27_selfDual_trace

@[simp]
theorem f27SelfDualBasis_apply (i : Fin 3) :
    f27SelfDualBasis i = ![f27Alpha ^ 2, 1 + 2 * f27Alpha, f27Alpha + f27Alpha ^ 2] i := by
  simp only [f27SelfDualBasis, basisOfTraceOrthonormal,
    coe_basisOfLinearIndependentOfCardEqFinrank']
  fin_cases i <;> rfl

/-- `f27SelfDualBasis` is a self-dual `ZMod 3`-basis of `F27` (`q = 3` odd, `m = 3 > 1` odd). -/
theorem isSelfDualBasis_f27SelfDualBasis : IsSelfDualBasis f27SelfDualBasis := by
  rw [isSelfDualBasis_iff, areTraceDualBases_iff]
  intro i j
  rw [f27SelfDualBasis_apply, f27SelfDualBasis_apply]
  have h := f27_selfDual_trace i j
  fin_cases i <;> fin_cases j <;> exact h

/-! ### 3. `q > 3` self-dual basis witness: `\mathbb{F}_{16} / \mathbb{F}_4` -/

/-- The defining quadratic polynomial `X^2 + X + \omega` of `\mathbb{F}_{16}` over `F4`. -/
def f16Poly : Polynomial F4 :=
  Polynomial.X ^ 2 + Polynomial.X + Polynomial.C f4Omega

private lemma f16Poly_def :
    f16Poly = Polynomial.X ^ 2 + Polynomial.X + Polynomial.C f4Omega := rfl

private lemma monic_f16Poly : f16Poly.Monic := by
  rw [f16Poly_def, add_assoc]
  exact Polynomial.monic_X_pow_add
    (lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (by compute_degree!) (by compute_degree!)))

private lemma natDegree_f16Poly : f16Poly.natDegree = 2 := by
  rw [f16Poly_def]
  compute_degree!

/-- `f16Poly` is nonzero in `F4[X]`. -/
theorem f16Poly_ne_zero : f16Poly ≠ 0 :=
  monic_f16Poly.ne_zero

private lemma zmod_two_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

private lemma f4_cases (x : F4) :
    x = 0 ∨ x = 1 ∨ x = f4Omega ∨ x = f4Omega ^ 2 := by
  have hx := f4SelfDualBasis.sum_repr x
  rw [Fin.sum_univ_two, f4SelfDualBasis_apply, f4SelfDualBasis_apply] at hx
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hx
  rcases zmod_two_eq_zero_or_one (f4SelfDualBasis.repr x 0) with hc0 | hc0 <;>
    rcases zmod_two_eq_zero_or_one (f4SelfDualBasis.repr x 1) with hc1 | hc1 <;>
    rw [hc0, hc1] at hx
  · left; simpa using hx.symm
  · right; right; right; simpa using hx.symm
  · right; right; left; simpa using hx.symm
  · right; left
    have hsum : (1 : ZMod 2) • f4Omega + (1 : ZMod 2) • f4Omega ^ 2 = 1 := by
      simp only [one_smul]
      linear_combination f4_omega_rel - f4_two_eq_zero
    exact hx.symm.trans hsum

/-- The polynomial `X^2 + X + \omega` is irreducible over `F4`. -/
theorem irreducible_f16Poly : Irreducible f16Poly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x ↦ ?_
  · rw [natDegree_f16Poly]; decide
  · rw [f16Poly_def, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    have hmul2 : ∀ y : F4, 2 * y = 0 := fun y ↦ by rw [f4_two_eq_zero, zero_mul]
    rcases f4_cases x with rfl | rfl | rfl | rfl
    · simpa using f4Omega_ne_zero
    · have h : (1 : F4) ^ 2 + 1 + f4Omega = f4Omega := by
        calc (1 : F4) ^ 2 + 1 + f4Omega = 2 * 1 + f4Omega := by ring
          _ = f4Omega := by rw [hmul2, zero_add]
      rw [h]; exact f4Omega_ne_zero
    · have h : f4Omega ^ 2 + f4Omega + f4Omega = 1 + f4Omega := by
        calc f4Omega ^ 2 + f4Omega + f4Omega
            = (f4Omega + 1) + 2 * f4Omega := by rw [f4Omega_sq]; ring
          _ = 1 + f4Omega := by rw [hmul2, add_zero, add_comm]
      rw [h]; exact one_add_f4Omega_ne_zero
    · have h : (f4Omega ^ 2) ^ 2 + f4Omega ^ 2 + f4Omega = 1 + f4Omega := by
        calc (f4Omega ^ 2) ^ 2 + f4Omega ^ 2 + f4Omega
            = (f4Omega + 1) ^ 2 + (f4Omega + 1) + f4Omega := by rw [f4Omega_sq]
          _ = f4Omega ^ 2 + 2 * f4Omega + 1 + 2 * f4Omega + 1 := by ring
          _ = (f4Omega + 1) + 2 * f4Omega + 2 * f4Omega + 2 * 1 := by rw [f4Omega_sq]; ring
          _ = 1 + f4Omega := by rw [hmul2 f4Omega, hmul2 1]; ring
      rw [h]; exact one_add_f4Omega_ne_zero

/-- `Fact` instance recording irreducibility of `f16Poly`. -/
instance instFactIrreducibleF16Poly : Fact (Irreducible f16Poly) :=
  ⟨irreducible_f16Poly⟩

/-- Explicit finite field `\mathbb{F}_{16} = F4[X] / (X^2 + X + \omega)` of order `16`. -/
abbrev F16 : Type :=
  AdjoinRoot f16Poly

/-- Finite-type structure on `F16` via coordinates in the power basis over `F4`. -/
instance instFintypeF16 : Fintype F16 :=
  Fintype.ofEquiv (Fin (AdjoinRoot.powerBasis f16Poly_ne_zero).dim → F4)
    (AdjoinRoot.powerBasis f16Poly_ne_zero).basis.equivFun.symm.toEquiv

/-- `F16` is finite-dimensional over `F4`. -/
instance instFiniteDimensionalF4F16 : FiniteDimensional F4 F16 :=
  monic_f16Poly.finite_adjoinRoot

/-- The cardinality of `F16` is `16`. -/
theorem card_f16 : Fintype.card F16 = 16 := by
  let pb := AdjoinRoot.powerBasis f16Poly_ne_zero
  change @Fintype.card F16 (Fintype.ofEquiv _ pb.basis.equivFun.symm.toEquiv) = 16
  rw [Fintype.ofEquiv_card, Fintype.card_fun, card_f4, Fintype.card_fin]
  simp [pb, natDegree_f16Poly]

/-- The `F4`-dimension of `F16` equals `2`. -/
theorem finrank_f16 : Module.finrank F4 F16 = 2 := by
  rw [(AdjoinRoot.powerBasis f16Poly_ne_zero).finrank]
  simp [natDegree_f16Poly]

/-- The adjoined root `\beta \in F16` of `X^2 + X + \omega`. -/
def f16Beta : F16 :=
  AdjoinRoot.root f16Poly

/-- Characteristic-`2` identity `(2 : F16) = 0`. -/
theorem f16_two_eq_zero : (2 : F16) = 0 := by
  rw [← map_ofNat (algebraMap F4 F16) 2, f4_two_eq_zero, map_zero]

/-- Defining quadratic relation `\beta^2 = \beta + \omega` in `F16`. -/
theorem f16Beta_sq : f16Beta ^ 2 = f16Beta + algebraMap F4 F16 f4Omega := by
  have hroot : f16Beta ^ 2 + f16Beta + algebraMap F4 F16 f4Omega = 0 := by
    have h := AdjoinRoot.eval₂_root f16Poly
    rw [f16Poly_def, Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C] at h
    exact h
  linear_combination hroot - f16Beta * f16_two_eq_zero -
    (algebraMap F4 F16 f4Omega) * f16_two_eq_zero

private lemma trace_f16_algebraMap (c : F4) : Algebra.trace F4 F16 (algebraMap F4 F16 c) = 0 := by
  have h := Algebra.trace_algebraMap_of_basis
    (AdjoinRoot.powerBasis f16Poly_ne_zero).basis c
  rw [Fintype.card_fin, AdjoinRoot.powerBasis_dim, natDegree_f16Poly, two_smul] at h
  exact h.trans (by linear_combination c * f4_two_eq_zero)

private lemma trace_f16Beta : Algebra.trace F4 F16 f16Beta = 1 := by
  have htr : Algebra.trace F4 F16 f16Beta = -f16Poly.nextCoeff :=
    trace_adjoinRoot_root monic_f16Poly (by rw [natDegree_f16Poly]; omega)
  have hnc : f16Poly.nextCoeff = 1 := by
    have hd : 0 < f16Poly.natDegree := by rw [natDegree_f16Poly]; omega
    rw [Polynomial.nextCoeff_of_natDegree_pos hd, natDegree_f16Poly, f16Poly_def]
    simp [Polynomial.coeff_X]
  rw [htr, hnc]
  linear_combination -f4_two_eq_zero

private def f16BasisVec : Fin 2 → F16
  | 0 => f16Beta
  | 1 => f16Beta + 1

private lemma f16_selfDual_trace (i j : Fin 2) :
    Algebra.trace F4 F16 (f16BasisVec i * f16BasisVec j) = if i = j then 1 else 0 := by
  have htr1 : Algebra.trace F4 F16 1 = 0 := by simpa using trace_f16_algebraMap 1
  have htr_sq : Algebra.trace F4 F16 (f16Beta ^ 2) = 1 := by
    rw [f16Beta_sq, map_add, trace_f16Beta, trace_f16_algebraMap, add_zero]
  fin_cases i <;> fin_cases j <;> dsimp [f16BasisVec]
  · rw [← sq, htr_sq]
  · have h : f16Beta * (f16Beta + 1) = algebraMap F4 F16 f4Omega := by
      linear_combination f16Beta_sq + f16Beta * f16_two_eq_zero
    rw [h, trace_f16_algebraMap]
  · have h : (f16Beta + 1) * f16Beta = algebraMap F4 F16 f4Omega := by
      linear_combination f16Beta_sq + f16Beta * f16_two_eq_zero
    rw [h, trace_f16_algebraMap]
  · have h : (f16Beta + 1) * (f16Beta + 1) = f16Beta ^ 2 + 1 := by
      linear_combination f16Beta * f16_two_eq_zero
    rw [h, map_add, htr_sq, htr1, add_zero]

/-- Explicit self-dual `F4`-basis `(\beta, \beta + 1)` of `F16`. -/
def f16SelfDualBasis : Module.Basis (Fin 2) F4 F16 :=
  basisOfTraceOrthonormal finrank_f16 f16BasisVec f16_selfDual_trace

@[simp]
theorem f16SelfDualBasis_apply (i : Fin 2) :
    f16SelfDualBasis i = ![f16Beta, f16Beta + 1] i := by
  simp only [f16SelfDualBasis, basisOfTraceOrthonormal,
    coe_basisOfLinearIndependentOfCardEqFinrank']
  fin_cases i <;> rfl

/-- `f16SelfDualBasis = (\beta, \beta + 1)` is a self-dual `F4`-basis of `F16`
(`q = 4 > 3`, `m = 2 > 1`). -/
theorem isSelfDualBasis_f16SelfDualBasis : IsSelfDualBasis f16SelfDualBasis := by
  rw [isSelfDualBasis_iff, areTraceDualBases_iff]
  intro i j
  rw [f16SelfDualBasis_apply, f16SelfDualBasis_apply]
  have h := f16_selfDual_trace i j
  fin_cases i <;> fin_cases j <;> exact h

end Papers.arxiv_2505_08506
