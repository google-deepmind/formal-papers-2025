module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. L. Krapivsky, J. M. Luck, "Regularized
   products of Gauss and Eisenstein integers and primes", arXiv:2510.24271,
   https://arxiv.org/abs/2510.24271. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Zsqrtd.EisensteinPrimes
public import PaperLib.NumberTheory.LSeries.HurwitzDirichlet
public import PaperLib.NumberTheory.LSeries.HurwitzZetaDeriv

import PaperLib.Analysis.SpecialFunctions.GammaMultiplication
import PaperLib.NumberTheory.Zsqrtd.EisensteinNormRepresentation
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.ZMod

/-!
# Regularized Product of Nonzero Eisenstein Integers and Dedekind Zeta Function

Formalization of Section 4.1 (and Equation (6) in Section 1) of P. L. Krapivsky and
J. M. Luck, "Regularized products of Gauss and Eisenstein integers and primes",
`arXiv:2510.24271` (`1.tex`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Units, coordinate bridge, and 6-element orbit** (`1.tex` lines 439–457):
   explicit equivalence `eisensteinCoordEquiv` sending `(a, b) ↦ ⟨a - b, b⟩` from `ℤ × ℤ`
   to `QuadraticAlgebra.EisensteinInt`, matching the norm `a ^ 2 - a * b + b ^ 2`,
   multiplication by `ρ = 1 + ω_tex`, the 6-step orbit, and the 6 Eisenstein units
   (`eisenstein_units_eq_unitFinset`, `card_eisensteinUnits_eq_six`).
2. **Mod-3 character `chi3` and `L3`** (`\ref{chi3def}`, `\ref{l3h}`):
   the odd primitive Dirichlet character modulo `3`, its alternating pair series, and its
   Hurwitz zeta representation `(3 ^ (-s)) * (ζ(s, 1/3) - ζ(s, 2/3))`.
3. **Eisenstein Dedekind zeta `zeta3Sum` and factorization** (`\ref{z32def}`, `\ref{z3factor}`):
   convergence of `∑' z ≠ 0, N(z)^(-s)` for `Re(s) > 1` and factorization
   `zeta3 s = 6 * riemannZeta s * L3 s` via the Euler–Gauss norm representation count.
4. **Euler product and partial prime products** (`\ref{l3zz}`, `\ref{z3132def}`, `\ref{z3132z}`):
   the partial prime zeta products `zeta31` and `zeta32`, the identity
   `zeta31 s * zeta32 s = (1 - 3 ^ (-s)) * riemannZeta s`, and
   `L3 s = zeta31 s * zeta32 (2 * s) / zeta32 s`.
5. **Special values at `s = 0` and regularized product `|P_3|`**
   (`\ref{l3res}`, `\ref{zeta3res}`, `\ref{p3}`):
   exact evaluation of `L3 0`, `deriv L3 0`, `zeta3 0`, `deriv zeta3 0`,
   `eisensteinIntRegProdSq`, and `eisensteinIntRegProdAbs`.

## Source correspondence

- `1.tex` (§1 eq. (6), lines 97–102; §4.1, lines 436–540).
-/

public section

namespace Papers.arxiv_2510_24271

open Complex
open QuadraticAlgebra (EisensteinInt)
open scoped QuadraticAlgebra Topology

/-! ### 1. Units, coordinate bridge, and 6-element orbit -/

/-- Coordinate equivalence `(a, b) ↦ ⟨a - b, b⟩` from `ℤ × ℤ` to
`QuadraticAlgebra.EisensteinInt`, matching `a + b * exp (2 * π * i / 3)`. -/
def eisensteinCoordEquiv : ℤ × ℤ ≃ EisensteinInt where
  toFun p := ⟨p.1 - p.2, p.2⟩
  invFun z := (z.re + z.im, z.im)
  left_inv p := by ext <;> simp
  right_inv z := by ext <;> simp

/-- Definitional formula for `eisensteinCoordEquiv`. -/
theorem eisensteinCoordEquiv_def :
    (eisensteinCoordEquiv : ℤ × ℤ → EisensteinInt) = fun p ↦ ⟨p.1 - p.2, p.2⟩ := by rfl

/-- Pointwise evaluation formula for `eisensteinCoordEquiv`. -/
@[simp] theorem eisensteinCoordEquiv_apply (p : ℤ × ℤ) :
    eisensteinCoordEquiv p = ⟨p.1 - p.2, p.2⟩ := by rfl

/-- Pointwise evaluation formula for `eisensteinCoordEquiv.symm`. -/
@[simp] theorem eisensteinCoordEquiv_symm_apply (z : EisensteinInt) :
    eisensteinCoordEquiv.symm z = (z.re + z.im, z.im) := by rfl

/-- `eisensteinCoordEquiv` sends `(0, 0)` to `0`. -/
theorem eisensteinCoordEquiv_zero : eisensteinCoordEquiv (0, 0) = 0 := by
  ext <;> simp

/-- `eisensteinCoordEquiv p = 0` iff `p = (0, 0)`. -/
theorem eisensteinCoordEquiv_eq_zero_iff (p : ℤ × ℤ) :
    eisensteinCoordEquiv p = 0 ↔ p = (0, 0) := by
  rw [← eisensteinCoordEquiv.eq_symm_apply]
  simp

/-- The algebraic norm of `eisensteinCoordEquiv (a, b)` equals `a ^ 2 - a * b + b ^ 2`. -/
theorem eisensteinCoordEquiv_norm (a b : ℤ) :
    (eisensteinCoordEquiv (a, b)).norm = a ^ 2 - a * b + b ^ 2 := by
  rw [eisensteinCoordEquiv_apply, EisensteinInt.norm_mk]
  ring

/-- The natural norm of `eisensteinCoordEquiv (a, b)` cast to `ℤ` equals
`a ^ 2 - a * b + b ^ 2`. -/
theorem natNorm_eisensteinCoordEquiv (a b : ℤ) :
    ((eisensteinCoordEquiv (a, b)).natNorm : ℤ) = a ^ 2 - a * b + b ^ 2 := by
  rw [EisensteinInt.coe_natNorm, eisensteinCoordEquiv_norm]

/-- Lattice action `(a, b) ↦ (a - b, a)` corresponding to multiplication by the sixth root
of unity `ρ = 1 + exp (2 * π * i / 3)`. -/
def mulByRho (p : ℤ × ℤ) : ℤ × ℤ := (p.1 - p.2, p.1)

/-- Definitional formula for `mulByRho`. -/
theorem mulByRho_def : mulByRho = fun p : ℤ × ℤ ↦ (p.1 - p.2, p.1) := by rfl

/-- Pointwise evaluation formula for `mulByRho`. -/
@[simp] theorem mulByRho_apply (p : ℤ × ℤ) : mulByRho p = (p.1 - p.2, p.1) := by rfl

/-- Multiplication by `QuadraticAlgebra.omega` in `EisensteinInt` acts on coordinates by
`(a, b) ↦ (a - b, a)`. -/
theorem omega_mul_eisensteinCoordEquiv (a b : ℤ) :
    (ω : EisensteinInt) * eisensteinCoordEquiv (a, b) = eisensteinCoordEquiv (a - b, a) := by
  ext <;> simp

/-- Coordinate-pair form of `omega_mul_eisensteinCoordEquiv`. -/
theorem omega_mul_eisensteinCoordEquiv_pair (p : ℤ × ℤ) :
    (ω : EisensteinInt) * eisensteinCoordEquiv p = eisensteinCoordEquiv (mulByRho p) := by
  simpa only [mulByRho_apply] using omega_mul_eisensteinCoordEquiv p.1 p.2

/-- Exact 6-step lattice orbit under `mulByRho`. -/
theorem mulByRho_orbit (a b : ℤ) :
    mulByRho (a, b) = (a - b, a) ∧
      mulByRho^[2] (a, b) = (-b, a - b) ∧
      mulByRho^[3] (a, b) = (-a, -b) ∧
      mulByRho^[4] (a, b) = (b - a, -a) ∧
      mulByRho^[5] (a, b) = (b, b - a) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [Function.iterate_succ_apply'] <;> ring

/-- Multiplication by `ρ` has period `6` on `ℤ × ℤ`. -/
theorem mulByRho_iterate_six (p : ℤ × ℤ) : mulByRho^[6] p = p := by
  rcases p with ⟨a, b⟩
  ext <;> simp [Function.iterate_succ_apply']

/-- The sixth power of `ω : EisensteinInt` equals `1`. -/
theorem omega_pow_six_eq_one : (ω : EisensteinInt) ^ 6 = 1 := by
  ext <;> decide

/-- For every nonzero `(a, b) ∈ ℤ × ℤ`, the 6 iterates of `mulByRho` are pairwise distinct and
form a 6-element orbit. -/
theorem card_mulByRho_orbit_of_ne_zero {a b : ℤ} (hab : (a, b) ≠ (0, 0)) :
    ((Finset.range 6).image (fun k ↦ mulByRho^[k] (a, b))).card = 6 := by
  rw [Finset.card_image_of_injOn]
  · simp
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
    have horb := mulByRho_orbit a b
    interval_cases k₁ <;> interval_cases k₂ <;>
      simp only [Function.iterate_zero, id_eq, Function.iterate_one, horb.1, horb.2.1,
        horb.2.2.1, horb.2.2.2.1, horb.2.2.2.2, Prod.mk.injEq] at heq <;>
      first | rfl | exact absurd (Prod.ext (by omega) (by omega)) hab

/-- The 6 units of `EisensteinInt` are `{1, ω, ω - 1, -1, -ω, 1 - ω}` (matching `1, ρ, ω, -1,
-ρ, -ω` under `eisensteinCoordEquiv`) and form `EisensteinInt.unitFinset`. -/
theorem eisenstein_units_eq_unitFinset :
    ({1, (ω : EisensteinInt), ω - 1, -1, -ω, 1 - ω} : Finset EisensteinInt) =
      EisensteinInt.unitFinset ∧
      (Finset.range 6).image (fun k ↦ eisensteinCoordEquiv (mulByRho^[k] (1, 0))) =
        EisensteinInt.unitFinset := by
  constructor <;> decide

/-- `EisensteinInt` has exactly `6` units. -/
theorem card_eisensteinUnits_eq_six : EisensteinInt.unitFinset.card = 6 :=
  EisensteinInt.card_unitFinset

/-! ### 2. Mod-3 Dirichlet character `chi3` and `L3` -/

/-- The unique odd primitive Dirichlet character modulo `3`, with values `0 ↦ 0`, `1 ↦ 1`,
and `2 ↦ -1`. -/
noncomputable def chi3 : DirichletCharacter ℂ 3 := DirichletCharacter.oddCharModThree

/-- Definitional formula for `chi3`. -/
theorem chi3_def : chi3 = DirichletCharacter.oddCharModThree := by rfl

/-- Pointwise evaluation formula for `chi3` on `ZMod 3`. -/
theorem chi3_apply (x : ZMod 3) :
    chi3 x = if x = 0 then 0 else if x = 1 then 1 else -1 := by rfl

/-- `chi3 0 = 0`. -/
@[simp] theorem chi3_zero : chi3 0 = 0 := by
  rw [chi3_def]; exact DirichletCharacter.oddCharModThree.map_zero' (by decide)

/-- `chi3 1 = 1`. -/
theorem chi3_one : chi3 1 = 1 := map_one chi3

/-- `chi3 2 = -1`. -/
@[simp] theorem chi3_two : chi3 2 = -1 := by
  rw [chi3_def]; exact DirichletCharacter.oddCharModThree_two

/-- Value of `chi3` at a natural number `n : ℕ` via `n % 3`. -/
theorem chi3_natCast (n : ℕ) :
    chi3 n = if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1 := by
  have hmod : (n : ZMod 3) = ((n % 3 : ℕ) : ZMod 3) := by
    symm; exact ZMod.natCast_mod n 3
  rw [hmod]
  rcases Nat.mod_lt n (by decide : 0 < 3) with h0
  interval_cases h : n % 3 <;> simp

/-- `chi3` is nonprincipal. -/
theorem chi3_ne_one : chi3 ≠ 1 := by
  rw [chi3_def]; exact DirichletCharacter.oddCharModThree_ne_one

/-- `chi3` is quadratic (`{0, 1, -1}`-valued). -/
theorem chi3_isQuadratic : chi3.IsQuadratic := by
  rw [chi3_def]; exact DirichletCharacter.isQuadratic_oddCharModThree

/-- The continued Dirichlet `L`-function `L_3(s) = L(s, chi3)`. -/
noncomputable def L3 (s : ℂ) : ℂ := DirichletCharacter.LFunction chi3 s

/-- Definitional formula for `L3`. -/
theorem L3_def : L3 = fun s ↦ DirichletCharacter.LFunction chi3 s := by rfl

/-- Pointwise evaluation formula for `L3`. -/
@[simp] theorem L3_apply (s : ℂ) : L3 s = DirichletCharacter.LFunction chi3 s := by rfl

/-- Hurwitz zeta representation of `L3`: for every `s : ℂ`,
`L3 s = 3 ^ (-s) * (hurwitzZeta (1 / 3) s - hurwitzZeta (2 / 3) s)`. -/
theorem L3_eq_sub_hurwitzZeta (s : ℂ) :
    L3 s = (3 : ℂ) ^ (-s) *
      (HurwitzZeta.hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) s -
        HurwitzZeta.hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) s) := by
  rw [L3_apply, DirichletCharacter.LFunction, ZMod.LFunction]
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have h01 : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by decide
  have h12 : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) := by decide
  rw [huniv, Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
  have hz1 : ZMod.toAddCircle (1 : ZMod 3) = ((1 / 3 : ℝ) : UnitAddCircle) := by
    rw [show (1 : ZMod 3) = ((1 : ℕ) : ZMod 3) by rfl, ZMod.toAddCircle_natCast]
    norm_num
  have hz2 : ZMod.toAddCircle (2 : ZMod 3) = ((2 / 3 : ℝ) : UnitAddCircle) := by
    rw [show (2 : ZMod 3) = ((2 : ℕ) : ZMod 3) by rfl, ZMod.toAddCircle_natCast]
    norm_num
  rw [chi3_zero, chi3_one, chi3_two, hz1, hz2]
  simp only [Nat.cast_ofNat, zero_mul, zero_add, one_mul, neg_one_mul, ← sub_eq_add_neg]

/-- Alternating residue-pair series for `L3 s` when `1 < s.re`. -/
theorem hasSum_L3_pair {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun m : ℕ ↦ ((3 * m + 1 : ℂ) ^ (-s) - (3 * m + 2 : ℂ) ^ (-s))) (L3 s) := by
  have h1 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
    (a := 1 / 3) ⟨by norm_num, by norm_num⟩ hs
  have h2 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
    (a := 2 / 3) ⟨by norm_num, by norm_num⟩ hs
  have hsub := (h1.sub h2).mul_left ((3 : ℂ) ^ (-s))
  rw [← L3_eq_sub_hurwitzZeta s] at hsub
  refine hsub.congr_fun fun m ↦ ?_
  have hcpow (c : ℝ) (hc : 0 ≤ c) :
      (3 : ℂ) ^ (-s) * (1 / ((m : ℂ) + (c : ℂ)) ^ s) =
        (((3 * (m : ℝ) + 3 * c : ℝ) : ℂ)) ^ (-s) := by
    have hmc : 0 ≤ (m : ℝ) + c := by positivity
    rw [one_div, ← Complex.cpow_neg,
      show (m : ℂ) + (c : ℂ) = (((m : ℝ) + c : ℝ) : ℂ) by push_cast; rfl,
      show (3 : ℂ) = (((3 : ℝ) : ℂ)) by norm_cast,
      ← Complex.mul_cpow_ofReal_nonneg (by norm_num) hmc]
    congr 1
    push_cast
    ring
  rw [mul_sub, hcpow (1 / 3) (by norm_num), hcpow (2 / 3) (by norm_num)]
  congr 2 <;> push_cast <;> ring

/-! ### 3. Eisenstein Dedekind zeta `zeta3Sum`, `zeta3`, and factorization -/

/-- The Dedekind zeta series of `QuadraticAlgebra.EisensteinInt`, summed over nonzero
Eisenstein integers. -/
noncomputable def zeta3Sum (s : ℂ) : ℂ :=
  ∑' z : {z : EisensteinInt // z ≠ 0}, (z.1.natNorm : ℂ) ^ (-s)

/-- Definitional formula for `zeta3Sum`. -/
theorem zeta3Sum_def :
    zeta3Sum = fun s ↦ ∑' z : {z : EisensteinInt // z ≠ 0}, (z.1.natNorm : ℂ) ^ (-s) := by rfl

/-- Pointwise evaluation formula for `zeta3Sum`. -/
@[simp] theorem zeta3Sum_apply (s : ℂ) :
    zeta3Sum s = ∑' z : {z : EisensteinInt // z ≠ 0}, (z.1.natNorm : ℂ) ^ (-s) := by rfl

/-- Lattice-coordinate form of `zeta3Sum`: summing over `(a, b) ≠ (0, 0)` with weight
`(a ^ 2 - a * b + b ^ 2) ^ (-s)`. -/
theorem zeta3Sum_eq_coord (s : ℂ) :
    zeta3Sum s =
      ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)},
        ((p.1.1 ^ 2 - p.1.1 * p.1.2 + p.1.2 ^ 2 : ℤ) : ℂ) ^ (-s) := by
  let e : {p : ℤ × ℤ // p ≠ (0, 0)} ≃ {z : EisensteinInt // z ≠ 0} :=
    { toFun p := ⟨eisensteinCoordEquiv p.1, (eisensteinCoordEquiv_eq_zero_iff p.1).not.mpr p.2⟩
      invFun z := ⟨eisensteinCoordEquiv.symm z.1, fun h ↦ z.2 (by
        have hz : z.1 = eisensteinCoordEquiv (0, 0) := by
          rw [← h]; exact (eisensteinCoordEquiv.apply_symm_apply z.1).symm
        simpa using hz)⟩
      left_inv p := Subtype.ext (eisensteinCoordEquiv.left_inv p.1)
      right_inv z := Subtype.ext (eisensteinCoordEquiv.right_inv z.1) }
  rw [zeta3Sum_apply, ← e.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  dsimp [e]
  rw [← Int.cast_natCast, natNorm_eisensteinCoordEquiv]

/-- Analytic continuation of the Dedekind zeta function of `EisensteinInt`:
`zeta3 s = 6 * riemannZeta s * L3 s`. -/
noncomputable def zeta3 (s : ℂ) : ℂ := 6 * riemannZeta s * L3 s

/-- Definitional formula for `zeta3`. -/
theorem zeta3_def : zeta3 = fun s ↦ 6 * riemannZeta s * L3 s := by rfl

/-- Pointwise evaluation formula for `zeta3`. -/
@[simp] theorem zeta3_apply (s : ℂ) : zeta3 s = 6 * riemannZeta s * L3 s := by rfl

private lemma chi3_zetaMul_prime_pow (p k : ℕ) (hp : p.Prime) :
    chi3.zetaMul (p ^ k) =
      if p = 3 then 1
      else if p % 3 = 1 then (k + 1 : ℂ)
      else if Even k then 1 else 0 := by
  simp only [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply,
    Nat.sum_divisors_prime_pow hp]
  have hpow : ∀ i : ℕ, toArithmeticFunction (chi3 ·) (p ^ i) = (chi3 p) ^ i := by
    intro i
    dsimp [toArithmeticFunction]
    rw [ite_eq_right (pow_ne_zero i hp.ne_zero), Nat.cast_pow, map_pow]
  simp_rw [hpow]
  by_cases hp3 : p = 3
  · subst hp3
    have h3 : chi3 (3 : ℕ) = 0 := by
      rw [show ((3 : ℕ) : ZMod 3) = 0 by decide, chi3_zero]
    simp only [↓reduceIte, h3]
    rw [Finset.sum_range_succ', pow_zero]
    simp
  · simp only [hp3, ↓reduceIte]
    have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
      have hdiv : ¬ 3 ∣ p := fun h ↦
        hp3 (((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm)
      omega
    rcases hmod with h1 | h2
    · have hp_one : (p : ZMod 3) = 1 := by
        rw [← ZMod.natCast_mod, h1]; rfl
      simp [h1, hp_one, chi3_one]
    · have hp_two : (p : ZMod 3) = 2 := by
        rw [← ZMod.natCast_mod, h2]; rfl
      have hne1 : p % 3 ≠ 1 := by omega
      simp only [hne1, ↓reduceIte, hp_two, chi3_two, neg_one_geom_sum, Nat.even_add_one, ite_not]

private lemma normRepCount_eq_six_mul_zetaMul {n : ℕ} (hn : 0 < n) :
    (EisensteinInt.normRepCount n : ℂ) = 6 * chi3.zetaMul n := by
  have hmult : chi3.zetaMul n = ∏ p ∈ n.primeFactors, chi3.zetaMul (p ^ n.factorization p) := by
    have hm := DirichletCharacter.isMultiplicative_zetaMul chi3
    have hprod : ∀ (S : Finset ℕ) (f : ℕ → ℕ),
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → Nat.Coprime (f p) (f q)) →
        chi3.zetaMul (∏ p ∈ S, f p) = ∏ p ∈ S, chi3.zetaMul (f p) := by
      classical
      intro S f hcop
      induction S using Finset.induction with
      | empty => simp [hm.1]
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          hm.2 (Nat.Coprime.prod_right fun b hb ↦
            hcop a (Finset.mem_insert_self a S) b (Finset.mem_insert_of_mem hb)
              (fun h ↦ ha (h ▸ hb))),
          ih (fun p hp q hq hpq ↦
            hcop p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq) hpq)]
    conv_lhs =>
      rw [← Nat.prod_factorization_pow_eq_self hn.ne', Finsupp.prod, Nat.support_factorization]
    exact hprod _ _ fun p hp q hq hpq ↦ Nat.coprime_pow_primes _ _
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hpq
  by_cases heven : ∀ q : ℕ, q.Prime → q % 3 = 2 → Even (n.factorization q)
  · rw [EisensteinInt.normRepCount_eq_six_mul_prod hn heven, hmult]
    push_cast
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p ↦ p % 3 = 1)]
    have hrest :
        ∏ p ∈ n.primeFactors with ¬ p % 3 = 1, chi3.zetaMul (p ^ n.factorization p) = 1 := by
      refine Finset.prod_eq_one fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp.1
      rw [chi3_zetaMul_prime_pow p (n.factorization p) hprime]
      by_cases hp3 : p = 3
      · simp [hp3]
      · have hp2 : p % 3 = 2 := by
          have hdiv : ¬ 3 ∣ p := fun h ↦
            hp3 (((hprime.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm)
          omega
        simp [hp3, hp2, heven p hprime hp2]
    rw [hrest, mul_one]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp.1
    rw [chi3_zetaMul_prime_pow p (n.factorization p) hprime]
    have hp3 : p ≠ 3 := by intro h; subst h; omega
    simp [hp3, hp.2]
  · push Not at heven
    obtain ⟨q, hq, hq2, hq_odd⟩ := heven
    have hq_nodd : ¬ Even (n.factorization q) := Nat.not_even_iff_odd.mpr hq_odd
    rw [EisensteinInt.normRepCount_eq_zero_of_odd_mod_three_eq_two hn hq hq2 hq_odd,
      Nat.cast_zero, hmult]
    have hq_mem : q ∈ n.primeFactors := by
      rw [Nat.mem_primeFactors]
      refine ⟨hq, ?_, hn.ne'⟩
      exact Nat.dvd_of_factorization_pos (by rcases hq_odd with ⟨t, ht⟩; omega)
    have hq3 : q ≠ 3 := by intro h; subst h; omega
    have hq_zero : chi3.zetaMul (q ^ n.factorization q) = 0 := by
      rw [chi3_zetaMul_prime_pow q (n.factorization q) hq]
      simp [hq3, hq2, hq_nodd]
    rw [Finset.prod_eq_zero hq_mem hq_zero, mul_zero]

private lemma card_natNorm_fiber {n : ℕ} (hn : 0 < n) :
    Finite {z : {z : EisensteinInt // z ≠ 0} // z.1.natNorm = n} ∧
      ∑' _ : {z : {z : EisensteinInt // z ≠ 0} // z.1.natNorm = n}, (1 : ℝ) =
        (EisensteinInt.normRepCount n : ℝ) := by
  let S := EisensteinInt.normElementSet n
  have hS_fin : S.Finite := EisensteinInt.normElementSet_finite hn
  let e : {z : {z : EisensteinInt // z ≠ 0} // z.1.natNorm = n} ≃ S :=
    { toFun z := ⟨z.1.1, z.2⟩
      invFun w := ⟨⟨w.1, fun h0 ↦ by
        have hw : w.1.natNorm = n := w.2
        rw [h0, map_zero] at hw
        exact hn.ne' hw.symm⟩, w.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have : Fintype S := hS_fin.fintype
  have hfin : Finite {z : {z : EisensteinInt // z ≠ 0} // z.1.natNorm = n} :=
    Finite.of_equiv S e.symm
  refine ⟨hfin, ?_⟩
  let : Fintype {z : {z : EisensteinInt // z ≠ 0} // z.1.natNorm = n} := Fintype.ofFinite _
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_congr e, EisensteinInt.normRepCount_eq_ncard_normElementSet,
    Set.ncard_eq_toFinset_card' S, Set.toFinset_card]

/-- The Dedekind zeta series `zeta3Sum` is absolutely summable for `1 < s.re`. -/
theorem summable_zeta3Sum {s : ℂ} (hs : 1 < s.re) :
    Summable (fun z : {z : EisensteinInt // z ≠ 0} ↦ (z.1.natNorm : ℂ) ^ (-s)) := by
  let Z := {z : EisensteinInt // z ≠ 0}
  let π : Z → ℕ := fun z ↦ z.1.natNorm
  let g : Z → ℂ := fun z ↦ (z.1.natNorm : ℂ) ^ (-s)
  refine Summable.of_norm ?_
  rw [← (Equiv.sigmaFiberEquiv π).summable_iff]
  refine summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _) |>.mpr ⟨?_, ?_⟩
  · intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have : IsEmpty {z : Z // π z = 0} :=
        ⟨fun z ↦ z.1.2 (EisensteinInt.natNorm_eq_zero_iff.mp z.2)⟩
      exact summable_empty
    · have := (card_natNorm_fiber (Nat.pos_of_ne_zero hn)).1
      exact Summable.of_finite
  · have hsum_zetaMul : Summable (fun n : ℕ ↦ 6 * ‖LSeries.term chi3.zetaMul s n‖) :=
      ((summable_norm_iff.mpr (chi3.LSeriesSummable_zetaMul hs)).mul_left 6)
    refine hsum_zetaMul.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · have : IsEmpty {z : Z // π z = 0} :=
        ⟨fun z ↦ z.1.2 (EisensteinInt.natNorm_eq_zero_iff.mp z.2)⟩
      rw [tsum_empty, LSeries.term_zero, _root_.norm_zero, mul_zero]
    · have hfib := card_natNorm_fiber (Nat.pos_of_ne_zero hn)
      have := hfib.1
      have hterm : ∀ z : {z : Z // π z = n},
          ‖(((Equiv.sigmaFiberEquiv π ⟨n, z⟩).1 : EisensteinInt).natNorm : ℂ) ^ (-s)‖ =
            ‖(n : ℂ) ^ (-s)‖ * (1 : ℝ) := fun z ↦ by
        rw [Equiv.sigmaFiberEquiv_apply, show z.1.1.natNorm = n from z.2, mul_one]
      have hrhs : (∑' z : {z : Z // π z = n},
          ‖(((Equiv.sigmaFiberEquiv π ⟨n, z⟩).1 : EisensteinInt).natNorm : ℂ) ^ (-s)‖) =
            (EisensteinInt.normRepCount n : ℝ) * ‖(n : ℂ) ^ (-s)‖ := by
        rw [tsum_congr hterm, tsum_mul_left, hfib.2, mul_comm]
      rw [hrhs, LSeries.term_of_ne_zero hn, Complex.cpow_neg, div_eq_mul_inv, norm_mul,
        ← norm_mul, ← Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 6), ← norm_mul,
        ← mul_assoc, Complex.ofReal_ofNat,
        show (6 : ℂ) * chi3.zetaMul n = (EisensteinInt.normRepCount n : ℂ) from
          (normRepCount_eq_six_mul_zetaMul (Nat.pos_of_ne_zero hn)).symm,
        norm_mul, Complex.norm_natCast]

/-- Factorization of the Eisenstein Dedekind zeta function (`1 < s.re`):
`zeta3Sum s = 6 * riemannZeta s * L3 s`. -/
theorem zeta3Sum_eq_zeta3 {s : ℂ} (hs : 1 < s.re) : zeta3Sum s = zeta3 s := by
  let Z := {z : EisensteinInt // z ≠ 0}
  let π : Z → ℕ := fun z ↦ z.1.natNorm
  let g : Z → ℂ := fun z ↦ (z.1.natNorm : ℂ) ^ (-s)
  have hsum_g : Summable g := summable_zeta3Sum hs
  have hsum_sig : Summable (g ∘ Equiv.sigmaFiberEquiv π) :=
    (Equiv.sigmaFiberEquiv π).summable_iff.mpr hsum_g
  have hfib_sum : ∀ n : ℕ,
      Summable (fun z : {z : Z // π z = n} ↦ g (Equiv.sigmaFiberEquiv π ⟨n, z⟩)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have : IsEmpty {z : Z // π z = 0} :=
        ⟨fun z ↦ z.1.2 (EisensteinInt.natNorm_eq_zero_iff.mp z.2)⟩
      exact summable_empty
    · have := (card_natNorm_fiber (Nat.pos_of_ne_zero hn)).1
      exact Summable.of_finite
  have hzeta3Sum : zeta3Sum s = 6 * LSeries chi3.zetaMul s := by
    have hsig := hsum_sig.tsum_sigma' hfib_sum
    simp only [Function.comp_apply] at hsig
    rw [zeta3Sum_apply, ← (Equiv.sigmaFiberEquiv π).tsum_eq g, hsig,
      LSeries, ← (chi3.LSeriesSummable_zetaMul hs).tsum_mul_left 6]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · have : IsEmpty {z : Z // π z = 0} :=
        ⟨fun z ↦ z.1.2 (EisensteinInt.natNorm_eq_zero_iff.mp z.2)⟩
      rw [tsum_empty, LSeries.term_zero, mul_zero]
    · have hfib := card_natNorm_fiber (Nat.pos_of_ne_zero hn)
      have := hfib.1
      have hterm : ∀ z : {z : Z // π z = n},
          g (Equiv.sigmaFiberEquiv π ⟨n, z⟩) = (n : ℂ) ^ (-s) := fun z ↦ by
        dsimp [g, Equiv.sigmaFiberEquiv]
        rw [show z.1.1.natNorm = n from z.2]
      simp_rw [hterm]
      have hcard := congrArg (fun x : ℝ ↦ (x : ℂ)) hfib.2
      simp only [Complex.ofReal_tsum, Complex.ofReal_one, Complex.ofReal_natCast] at hcard
      have hsum_one : ∑' _ : {z : Z // π z = n}, (n : ℂ) ^ (-s) =
          (EisensteinInt.normRepCount n : ℂ) * (n : ℂ) ^ (-s) := by
        rw [← mul_one ((n : ℂ) ^ (-s)), tsum_mul_left, hcard, mul_one, mul_comm]
      rw [hsum_one, normRepCount_eq_six_mul_zetaMul (Nat.pos_of_ne_zero hn),
        LSeries.term_of_ne_zero hn, Complex.cpow_neg, div_eq_mul_inv]
      ring
  have hconv : LSeries chi3.zetaMul s = riemannZeta s * L3 s := by
    rw [DirichletCharacter.zetaMul, ← ArithmeticFunction.coe_mul, LSeries_convolution',
      L3_apply, chi3.LFunction_eq_LSeries hs]
    · congr 1
      · simp_rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs,
          ← ArithmeticFunction.natCoe_apply]
      · exact (LSeries_congr chi3.apply_eq_toArithmeticFunction_apply s).symm
    · exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
    · exact (LSeriesSummable_congr _ fun hn ↦
        (chi3.apply_eq_toArithmeticFunction_apply hn).symm).mpr <|
        ZMod.LSeriesSummable_of_one_lt_re chi3 hs
  rw [hzeta3Sum, hconv, zeta3_apply, mul_assoc]

/-! ### 4. Euler product and partial prime products `zeta31`, `zeta32` -/

/-- Partial prime zeta product over rational primes `p ≡ 1 (mod 3)`. -/
noncomputable def zeta31 (s : ℂ) : ℂ :=
  ∏' p : {p : Nat.Primes // (p : ℕ) % 3 = 1}, (1 - (p.1 : ℂ) ^ (-s))⁻¹

/-- Definitional formula for `zeta31`. -/
theorem zeta31_def :
    zeta31 = fun s ↦ ∏' p : {p : Nat.Primes // (p : ℕ) % 3 = 1}, (1 - (p.1 : ℂ) ^ (-s))⁻¹ := by
  rfl

/-- Pointwise evaluation formula for `zeta31`. -/
@[simp] theorem zeta31_apply (s : ℂ) :
    zeta31 s = ∏' p : {p : Nat.Primes // (p : ℕ) % 3 = 1}, (1 - (p.1 : ℂ) ^ (-s))⁻¹ := by rfl

/-- Partial prime zeta product over rational primes `p ≡ 2 (mod 3)`. -/
noncomputable def zeta32 (s : ℂ) : ℂ :=
  ∏' p : {p : Nat.Primes // (p : ℕ) % 3 = 2}, (1 - (p.1 : ℂ) ^ (-s))⁻¹

/-- Definitional formula for `zeta32`. -/
theorem zeta32_def :
    zeta32 = fun s ↦ ∏' p : {p : Nat.Primes // (p : ℕ) % 3 = 2}, (1 - (p.1 : ℂ) ^ (-s))⁻¹ := by
  rfl

/-- Pointwise evaluation formula for `zeta32`. -/
@[simp] theorem zeta32_apply (s : ℂ) :
    zeta32 s = ∏' p : {p : Nat.Primes // (p : ℕ) % 3 = 2}, (1 - (p.1 : ℂ) ^ (-s))⁻¹ := by rfl

private lemma summable_primes_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes ↦ (p : ℂ) ^ (-s)) := by
  have hnorm : Summable (fun n : ℕ ↦ ‖(n : ℂ) ^ (-s)‖) := by
    convert (Real.summable_nat_rpow_inv.mpr hs) with n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re hs)),
        norm_zero, Nat.cast_zero, Real.zero_rpow (by linarith), inv_zero]
    · rw [← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)),
        Complex.neg_re, Real.rpow_neg (Nat.cast_nonneg n)]
  exact (hnorm.of_norm).comp_injective Nat.Primes.coe_nat_injective

private lemma hasProd_inv_one_sub_primes {α : Type*} (f : α → Nat.Primes)
    (hf : Function.Injective f) (c : α → ℂ) (hc_norm : ∀ x, ‖c x‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun x ↦ (1 - c x * (f x : ℂ) ^ (-s))⁻¹)
      (Complex.exp (∑' x, -Complex.log (1 - c x * (f x : ℂ) ^ (-s)))) := by
  have hsum_pow : Summable (fun x ↦ c x * (f x : ℂ) ^ (-s)) := by
    refine Summable.of_norm_bounded (g := fun x ↦ ‖(f x : ℂ) ^ (-s)‖) ?_ ?_
    · exact ((summable_primes_cpow hs).norm).comp_injective hf
    · intro x
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc_norm x)
  have hlt : ∀ x, ‖c x * (f x : ℂ) ^ (-s)‖ < 1 := by
    intro x
    have h2 : (2 : ℝ) ≤ (f x : ℕ) := by exact_mod_cast (f x).2.two_le
    have hp_pos : (0 : ℝ) < (f x : ℕ) := Nat.cast_pos.mpr (f x).2.pos
    have hpow_lt : ‖((f x : ℕ) : ℂ) ^ (-s)‖ < 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    exact (norm_mul_le (c x) _).trans_lt
      (lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hc_norm x)) hpow_lt)
  have hne : ∀ x, 1 - c x * (f x : ℂ) ^ (-s) ≠ 0 := fun x h ↦ by
    have := hlt x
    rw [← sub_eq_zero.mp h, NormOneClass.norm_one] at this
    exact lt_irrefl 1 this
  have hsum_log : Summable (fun x ↦ -Complex.log (1 - c x * (f x : ℂ) ^ (-s))) :=
    hsum_pow.clog_one_sub.neg
  exact hsum_log.hasSum.cexp.congr_fun fun x ↦ by
    dsimp only [Function.comp_apply]
    rw [Complex.exp_neg, Complex.exp_log (hne x)]

private lemma multipliable_and_ne_zero_inv_one_sub {α : Type*} (f : α → Nat.Primes)
    (hf : Function.Injective f) (c : α → ℂ) (hc_norm : ∀ x, ‖c x‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    Multipliable (fun x ↦ (1 - c x * (f x : ℂ) ^ (-s))⁻¹) ∧
      ∏' x, (1 - c x * (f x : ℂ) ^ (-s))⁻¹ ≠ 0 := by
  have hp := hasProd_inv_one_sub_primes f hf c hc_norm hs
  exact ⟨hp.multipliable, hp.tprod_eq ▸ Complex.exp_ne_zero _⟩

/-- `zeta31` is a convergent Euler product for `1 < s.re`. -/
theorem multipliable_zeta31 {s : ℂ} (hs : 1 < s.re) :
    Multipliable (fun p : {p : Nat.Primes // (p : ℕ) % 3 = 1} ↦ (1 - (p.1 : ℂ) ^ (-s))⁻¹) := by
  simpa using (multipliable_and_ne_zero_inv_one_sub
    (Subtype.val : {p : Nat.Primes // (p : ℕ) % 3 = 1} → Nat.Primes)
    Subtype.coe_injective (fun _ ↦ (1 : ℂ)) (fun _ ↦ by norm_num) hs).1

/-- `zeta32` is a convergent Euler product for `1 < s.re`. -/
theorem multipliable_zeta32 {s : ℂ} (hs : 1 < s.re) :
    Multipliable (fun p : {p : Nat.Primes // (p : ℕ) % 3 = 2} ↦ (1 - (p.1 : ℂ) ^ (-s))⁻¹) := by
  simpa using (multipliable_and_ne_zero_inv_one_sub
    (Subtype.val : {p : Nat.Primes // (p : ℕ) % 3 = 2} → Nat.Primes)
    Subtype.coe_injective (fun _ ↦ (1 : ℂ)) (fun _ ↦ by norm_num) hs).1

/-- `zeta31 s` does not vanish for `1 < s.re`. -/
theorem zeta31_ne_zero {s : ℂ} (hs : 1 < s.re) : zeta31 s ≠ 0 := by
  simpa [zeta31_apply] using (multipliable_and_ne_zero_inv_one_sub
    (Subtype.val : {p : Nat.Primes // (p : ℕ) % 3 = 1} → Nat.Primes)
    Subtype.coe_injective (fun _ ↦ (1 : ℂ)) (fun _ ↦ by norm_num) hs).2

/-- `zeta32 s` does not vanish for `1 < s.re`. -/
theorem zeta32_ne_zero {s : ℂ} (hs : 1 < s.re) : zeta32 s ≠ 0 := by
  simpa [zeta32_apply] using (multipliable_and_ne_zero_inv_one_sub
    (Subtype.val : {p : Nat.Primes // (p : ℕ) % 3 = 2} → Nat.Primes)
    Subtype.coe_injective (fun _ ↦ (1 : ℂ)) (fun _ ↦ by norm_num) hs).2

private def primesNeThreeEquiv :
    {p : Nat.Primes // (p : ℕ) ≠ 3} ≃
      {p : Nat.Primes // (p : ℕ) % 3 = 1} ⊕ {p : Nat.Primes // (p : ℕ) % 3 = 2} where
  toFun p :=
    if h : (p.1 : ℕ) % 3 = 1 then Sum.inl ⟨p.1, h⟩
    else Sum.inr ⟨p.1, by
      have hp_prime := p.1.2
      have hdiv : ¬ 3 ∣ (p.1 : ℕ) := fun hd ↦
        p.2 (((hp_prime.eq_one_or_self_of_dvd 3 hd).resolve_left (by decide)).symm)
      omega⟩
  invFun
    | Sum.inl p => ⟨p.1, fun h ↦ by omega⟩
    | Sum.inr p => ⟨p.1, fun h ↦ by omega⟩
  left_inv p := by
    dsimp only
    split_ifs <;> rfl
  right_inv
    | Sum.inl p => by simp [p.2]
    | Sum.inr p => by simp [show ¬ ((p.1 : ℕ) % 3 = 1) by omega]

private lemma tprod_primes_split (f : Nat.Primes → ℂ)
    (h3_ne : Multipliable (fun p : {p : Nat.Primes // (p : ℕ) ≠ 3} ↦ f p.1))
    (h1 : Multipliable (fun p : {p : Nat.Primes // (p : ℕ) % 3 = 1} ↦ f p.1))
    (h2 : Multipliable (fun p : {p : Nat.Primes // (p : ℕ) % 3 = 2} ↦ f p.1)) :
    ∏' p : Nat.Primes, f p =
      f ⟨3, Nat.prime_three⟩ *
        ((∏' p : {p : Nat.Primes // (p : ℕ) % 3 = 1}, f p.1) *
          ∏' p : {p : Nat.Primes // (p : ℕ) % 3 = 2}, f p.1) := by
  let S : Set Nat.Primes := {⟨3, Nat.prime_three⟩}
  have hS : Multipliable (f ∘ (↑) : S → ℂ) := Set.finite_singleton _ |>.multipliable f
  let eCompl : {p : Nat.Primes // (p : ℕ) ≠ 3} ≃ ↑Sᶜ :=
    Equiv.subtypeEquivRight fun p ↦
      not_congr ⟨fun h ↦ Set.mem_singleton_iff.mpr (Subtype.ext h),
        fun h ↦ congrArg Subtype.val (Set.mem_singleton_iff.mp h)⟩
  have hSc : Multipliable (f ∘ (↑) : ↑Sᶜ → ℂ) := (eCompl.multipliable_iff).mp h3_ne
  have hS_val : (∏' x : S, f x) = f ⟨3, Nat.prime_three⟩ := by
    dsimp only [S]
    exact tprod_singleton _ _
  rw [← hS.tprod_mul_tprod_compl hSc, hS_val, ← eCompl.tprod_eq,
    ← primesNeThreeEquiv.symm.tprod_eq]
  have hsum_ne := Multipliable.tprod_sum
    (f := fun x : {p : Nat.Primes // (p : ℕ) % 3 = 1} ⊕ {p : Nat.Primes // (p : ℕ) % 3 = 2} ↦
      f (primesNeThreeEquiv.symm x).1)
    h1 h2
  exact congrArg (f ⟨3, Nat.prime_three⟩ * ·) hsum_ne

/-- Product identity for the partial prime zeta functions (`1 < s.re`):
`zeta31 s * zeta32 s = (1 - 3 ^ (-s)) * riemannZeta s`. -/
theorem zeta31_mul_zeta32 {s : ℂ} (hs : 1 < s.re) :
    zeta31 s * zeta32 s = (1 - (3 : ℂ) ^ (-s)) * riemannZeta s := by
  have hm_ne := (multipliable_and_ne_zero_inv_one_sub
    (Subtype.val : {p : Nat.Primes // (p : ℕ) ≠ 3} → Nat.Primes)
    Subtype.coe_injective (fun _ ↦ (1 : ℂ)) (fun _ ↦ by norm_num) hs).1
  have hsplit := tprod_primes_split (fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-s))⁻¹)
    (by simpa using hm_ne) (multipliable_zeta31 hs) (multipliable_zeta32 hs)
  rw [riemannZeta_eulerProduct_tprod hs] at hsplit
  have h3_ne : 1 - (3 : ℂ) ^ (-s) ≠ 0 := by
    intro h
    have hnorm : ‖(3 : ℂ) ^ (-s)‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    have hlt : ‖(3 : ℂ) ^ (-s)‖ < 1 := by
      rw [show (3 : ℂ) = (((3 : ℝ) : ℂ)) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact hlt.ne hnorm
  calc
    zeta31 s * zeta32 s
      = (1 - (3 : ℂ) ^ (-s)) * ((1 - (3 : ℂ) ^ (-s))⁻¹ * (zeta31 s * zeta32 s)) := by
        rw [← mul_assoc, mul_inv_cancel₀ h3_ne, one_mul]
    _ = (1 - (3 : ℂ) ^ (-s)) * riemannZeta s := by
        congr 1
        simpa [zeta31_apply, zeta32_apply] using hsplit.symm

/-- Euler product for `L3 s` restricted to rational primes `p ≠ 3` (`1 < s.re`). -/
theorem L3_eulerProduct_ne_three {s : ℂ} (hs : 1 < s.re) :
    ∏' p : {p : Nat.Primes // (p : ℕ) ≠ 3}, (1 - chi3 p * (p.1 : ℂ) ^ (-s))⁻¹ = L3 s := by
  have hL := (DirichletCharacter.LSeries_eulerProduct_tprod chi3 hs).trans
    (DirichletCharacter.LFunction_eq_LSeries chi3 hs).symm
  let f : Nat.Primes → ℂ := fun p ↦ (1 - chi3 p * (p : ℂ) ^ (-s))⁻¹
  let S : Set Nat.Primes := {⟨3, Nat.prime_three⟩}
  have hS : Multipliable (f ∘ (↑) : S → ℂ) := Set.finite_singleton _ |>.multipliable f
  let eCompl : {p : Nat.Primes // (p : ℕ) ≠ 3} ≃ ↑Sᶜ :=
    Equiv.subtypeEquivRight fun p ↦
      not_congr ⟨fun h ↦ Set.mem_singleton_iff.mpr (Subtype.ext h),
        fun h ↦ congrArg Subtype.val (Set.mem_singleton_iff.mp h)⟩
  have hm_ne : Multipliable (fun p : {p : Nat.Primes // (p : ℕ) ≠ 3} ↦ f p.1) :=
    (multipliable_and_ne_zero_inv_one_sub
      (Subtype.val : {p : Nat.Primes // (p : ℕ) ≠ 3} → Nat.Primes)
      Subtype.coe_injective (fun p ↦ chi3 p.1) (fun p ↦ chi3.norm_le_one p.1) hs).1
  have hSc : Multipliable (f ∘ (↑) : ↑Sᶜ → ℂ) := (eCompl.multipliable_iff).mp hm_ne
  have h3 : f ⟨3, Nat.prime_three⟩ = 1 := by
    dsimp [f]
    have h3z : (3 : ZMod 3) = 0 := by decide
    simp [h3z]
  have hS_val : (∏' x : S, f x) = f ⟨3, Nat.prime_three⟩ := by
    dsimp only [S]
    exact tprod_singleton _ _
  have hprod := hS.tprod_mul_tprod_compl hSc
  rw [hS_val, h3, one_mul, ← eCompl.tprod_eq, hL, ← L3_apply] at hprod
  exact hprod

/-- Partial prime zeta representation of `L3 s` (`1 < s.re`):
`L3 s = zeta31 s * zeta32 (2 * s) / zeta32 s`. -/
theorem L3_eq_partial {s : ℂ} (hs : 1 < s.re) :
    L3 s = zeta31 s * zeta32 (2 * s) / zeta32 s := by
  let f : Nat.Primes → ℂ := fun p ↦ (1 - chi3 p * (p : ℂ) ^ (-s))⁻¹
  have hm1 : Multipliable (fun p : {p : Nat.Primes // (p : ℕ) % 3 = 1} ↦ f p.1) :=
    (multipliable_and_ne_zero_inv_one_sub
      (Subtype.val : {p : Nat.Primes // (p : ℕ) % 3 = 1} → Nat.Primes)
      Subtype.coe_injective (fun p ↦ chi3 p.1) (fun p ↦ chi3.norm_le_one p.1) hs).1
  have hm2 : Multipliable (fun p : {p : Nat.Primes // (p : ℕ) % 3 = 2} ↦ f p.1) :=
    (multipliable_and_ne_zero_inv_one_sub
      (Subtype.val : {p : Nat.Primes // (p : ℕ) % 3 = 2} → Nat.Primes)
      Subtype.coe_injective (fun p ↦ chi3 p.1) (fun p ↦ chi3.norm_le_one p.1) hs).1
  have hL_split : L3 s =
      (∏' p : {p : Nat.Primes // (p : ℕ) % 3 = 1}, f p.1) *
        ∏' p : {p : Nat.Primes // (p : ℕ) % 3 = 2}, f p.1 := by
    rw [← L3_eulerProduct_ne_three hs, ← primesNeThreeEquiv.symm.tprod_eq]
    exact Multipliable.tprod_sum
      (f := fun x : {p : Nat.Primes // (p : ℕ) % 3 = 1} ⊕ {p : Nat.Primes // (p : ℕ) % 3 = 2} ↦
        f (primesNeThreeEquiv.symm x).1)
      hm1 hm2
  have h1 : ∏' p : {p : Nat.Primes // (p : ℕ) % 3 = 1}, f p.1 = zeta31 s := by
    rw [zeta31_apply]
    refine tprod_congr fun p ↦ ?_
    have hp1 : ((p.1 : ℕ) : ZMod 3) = 1 := by
      rw [← ZMod.natCast_mod, p.2]; rfl
    simp [f, hp1, chi3_one]
  have h2_mul :
      zeta32 s * (∏' p : {p : Nat.Primes // (p : ℕ) % 3 = 2}, f p.1) = zeta32 (2 * s) := by
    rw [zeta32_apply, zeta32_apply, ← (multipliable_zeta32 hs).tprod_mul hm2]
    refine tprod_congr fun p ↦ ?_
    have hp2 : ((p.1 : ℕ) : ZMod 3) = 2 := by
      rw [← ZMod.natCast_mod, p.2]; rfl
    have hchi : chi3 (p.1 : ℕ) = -1 := by rw [hp2, chi3_two]
    have hp_ne : (p.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.1.2.ne_zero
    have hsq : (p.1 : ℂ) ^ (-s) * (p.1 : ℂ) ^ (-s) = (p.1 : ℂ) ^ (-(2 * s)) := by
      rw [← Complex.cpow_add _ _ hp_ne]
      congr 1
      ring
    simp only [f, hchi, neg_one_mul, sub_neg_eq_add, ← mul_inv]
    congr 1
    rw [show (1 - (p.1 : ℂ) ^ (-s)) * (1 + (p.1 : ℂ) ^ (-s)) =
        1 - (p.1 : ℂ) ^ (-s) * (p.1 : ℂ) ^ (-s) by ring, hsq]
  have hz32_ne : zeta32 s ≠ 0 := zeta32_ne_zero hs
  rw [hL_split, h1, eq_div_iff hz32_ne]
  calc
    zeta31 s * (∏' p : {p : Nat.Primes // (p : ℕ) % 3 = 2}, f p.1) * zeta32 s
      = zeta31 s * (zeta32 s * ∏' p : {p : Nat.Primes // (p : ℕ) % 3 = 2}, f p.1) := by ring
    _ = zeta31 s * zeta32 (2 * s) := by rw [h2_mul]

/-! ### 5. Special values at `s = 0` and regularized product `|P_3|` -/

/-- Exact value `L3 0 = 1 / 3`. -/
theorem L3_zero_eq : L3 0 = 1 / 3 := by
  rw [L3_eq_sub_hurwitzZeta 0, neg_zero, Complex.cpow_zero, one_mul,
    HurwitzZeta.hurwitzZeta_apply_zero_of_mem_Ioo ⟨by norm_num, by norm_num⟩,
    HurwitzZeta.hurwitzZeta_apply_zero_of_mem_Ioo ⟨by norm_num, by norm_num⟩]
  norm_num

/-- `HasDerivAt` for `L3` at `s = 0`. -/
theorem hasDerivAt_L3_zero :
    HasDerivAt L3
      (Real.log (Real.Gamma (1 / 3) / ((3 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (2 / 3))) : ℂ) 0 := by
  have hL_eq : L3 = fun s ↦ (3 : ℂ) ^ (-s) *
      (HurwitzZeta.hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) s -
        HurwitzZeta.hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) s) :=
    funext L3_eq_sub_hurwitzZeta
  rw [hL_eq]
  have hd_pow : HasDerivAt (fun s : ℂ ↦ (3 : ℂ) ^ (-s)) (-Complex.log (3 : ℂ)) 0 :=
    ((hasDerivAt_id (0 : ℂ)).neg.const_cpow (Or.inl (by norm_num))).congr_deriv (by simp)
  have hd1 := HurwitzZeta.hasDerivAt_hurwitzZeta_zero
    (x := 1 / 3) ⟨by norm_num, by norm_num⟩
  have hd2 := HurwitzZeta.hasDerivAt_hurwitzZeta_zero
    (x := 2 / 3) ⟨by norm_num, by norm_num⟩
  have hmul := hd_pow.mul (hd1.sub hd2)
  refine hmul.congr_deriv ?_
  have h01 := HurwitzZeta.hurwitzZeta_apply_zero_of_mem_Ioo
    (x := 1 / 3) ⟨by norm_num, by norm_num⟩
  have h02 := HurwitzZeta.hurwitzZeta_apply_zero_of_mem_Ioo
    (x := 2 / 3) ⟨by norm_num, by norm_num⟩
  dsimp only [Pi.sub_apply]
  rw [neg_zero, Complex.cpow_zero, one_mul, h01, h02,
    show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]
  have hΓ1 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hΓ2 : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have h3pow : 0 < (3 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hlog_eq : Real.log (Real.Gamma (1 / 3) / ((3 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (2 / 3))) =
      Real.log (Real.Gamma (1 / 3)) - (1 / 3 * Real.log 3 + Real.log (Real.Gamma (2 / 3))) := by
    rw [Real.log_div hΓ1.ne' (mul_pos h3pow hΓ2).ne', Real.log_mul h3pow.ne' hΓ2.ne',
      Real.log_rpow (by norm_num)]
  rw [hlog_eq]
  push_cast
  ring

/-- Derivative of `L3` at `s = 0`:
`deriv L3 0 = Real.log (Real.Gamma (1 / 3) / (3 ^ (1 / 3) * Real.Gamma (2 / 3)))`. -/
theorem deriv_L3_zero :
    deriv L3 0 =
      (Real.log (Real.Gamma (1 / 3) / ((3 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (2 / 3))) : ℂ) :=
  hasDerivAt_L3_zero.deriv

/-- Exact value `zeta3 0 = -1`. -/
theorem zeta3_zero_eq : zeta3 0 = -1 := by
  rw [zeta3_apply, riemannZeta_zero, L3_zero_eq]
  norm_num

/-- `HasDerivAt` for `zeta3` at `s = 0`. -/
theorem hasDerivAt_zeta3_zero :
    HasDerivAt zeta3
      (Real.log (3 * Real.Gamma (2 / 3) ^ 3 / (2 * Real.pi * Real.Gamma (1 / 3) ^ 3)) : ℂ) 0 := by
  have hζ_eq : zeta3 = fun s ↦ (6 * riemannZeta s) * L3 s := by
    ext s; rw [zeta3_apply]
  rw [hζ_eq]
  have hd_riem : HasDerivAt riemannZeta (-Complex.log (2 * Real.pi) / 2) 0 := by
    have hd := (differentiableAt_riemannZeta (by norm_num : (0 : ℂ) ≠ 1)).hasDerivAt
    rwa [deriv_riemannZeta_zero] at hd
  have hmul := (hd_riem.const_mul (6 : ℂ)).mul hasDerivAt_L3_zero
  refine hmul.congr_deriv ?_
  rw [riemannZeta_zero, L3_zero_eq]
  have hlog2pi : Complex.log (2 * Real.pi) = (Real.log (2 * Real.pi) : ℂ) := by
    rw [show (2 * (Real.pi : ℂ)) = (((2 * Real.pi : ℝ) : ℂ)) by push_cast; rfl,
      Complex.ofReal_log (by positivity)]
  have hΓ1 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hΓ2 : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have h3pow : 0 < (3 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hlogL : Real.log (Real.Gamma (1 / 3) / ((3 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (2 / 3))) =
      Real.log (Real.Gamma (1 / 3)) - (1 / 3 * Real.log 3 + Real.log (Real.Gamma (2 / 3))) := by
    rw [Real.log_div hΓ1.ne' (mul_pos h3pow hΓ2).ne', Real.log_mul h3pow.ne' hΓ2.ne',
      Real.log_rpow (by norm_num)]
  have hlogZ : Real.log (3 * Real.Gamma (2 / 3) ^ 3 / (2 * Real.pi * Real.Gamma (1 / 3) ^ 3)) =
      Real.log 3 + 3 * Real.log (Real.Gamma (2 / 3)) -
        (Real.log (2 * Real.pi) + 3 * Real.log (Real.Gamma (1 / 3))) := by
    rw [Real.log_div (mul_pos (by norm_num) (pow_pos hΓ2 3)).ne'
        (mul_pos h2pi (pow_pos hΓ1 3)).ne',
      Real.log_mul (by norm_num) (pow_pos hΓ2 3).ne',
      Real.log_mul h2pi.ne' (pow_pos hΓ1 3).ne',
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hlog2pi, hlogL, hlogZ]
  push_cast
  ring

/-- Derivative of `zeta3` at `s = 0`:
`deriv zeta3 0 = Real.log (3 * Γ(2/3)^3 / (2π * Γ(1/3)^3))`. -/
theorem deriv_zeta3_zero :
    deriv zeta3 0 =
      (Real.log (3 * Real.Gamma (2 / 3) ^ 3 / (2 * Real.pi * Real.Gamma (1 / 3) ^ 3)) : ℂ) :=
  hasDerivAt_zeta3_zero.deriv

/-- Zeta-regularized squared product `|P_3|^2 = exp (-ζ_3'(0))` over nonzero Eisenstein
integers. -/
noncomputable def eisensteinIntRegProdSq : ℝ := Real.exp (-(deriv zeta3 0).re)

/-- Definitional formula for `eisensteinIntRegProdSq`. -/
theorem eisensteinIntRegProdSq_def :
    eisensteinIntRegProdSq = Real.exp (-(deriv zeta3 0).re) := by rfl

/-- Zeta-regularized modulus `|P_3| = √(exp (-ζ_3'(0)))` over nonzero Eisenstein integers. -/
noncomputable def eisensteinIntRegProdAbs : ℝ := Real.sqrt eisensteinIntRegProdSq

/-- Definitional formula for `eisensteinIntRegProdAbs`. -/
theorem eisensteinIntRegProdAbs_def :
    eisensteinIntRegProdAbs = Real.sqrt eisensteinIntRegProdSq := by rfl

/-- Ratio evaluation of `|P_3|^2` in terms of `Γ(1/3)` and `Γ(2/3)`. -/
theorem eisensteinIntRegProdSq_eq_gammaRatio :
    eisensteinIntRegProdSq =
      2 * Real.pi * Real.Gamma (1 / 3) ^ 3 / (3 * Real.Gamma (2 / 3) ^ 3) := by
  have hΓ1 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hΓ2 : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hnum : 0 < 3 * Real.Gamma (2 / 3) ^ 3 := by positivity
  have hden : 0 < 2 * Real.pi * Real.Gamma (1 / 3) ^ 3 := by positivity
  rw [eisensteinIntRegProdSq_def, deriv_zeta3_zero, Complex.ofReal_re, Real.exp_neg,
    Real.exp_log (div_pos hnum hden), inv_div]

/-- Simplified evaluation of `|P_3|^2`:
`eisensteinIntRegProdSq = Real.sqrt 3 * Real.Gamma (1 / 3) ^ 6 / (4 * Real.pi ^ 2)`. -/
theorem eisensteinIntRegProdSq_eq :
    eisensteinIntRegProdSq = Real.sqrt 3 * Real.Gamma (1 / 3) ^ 6 / (4 * Real.pi ^ 2) := by
  rw [eisensteinIntRegProdSq_eq_gammaRatio]
  have hΓ1 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hΓ2 : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hsqrt : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hrefl : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) * Real.sqrt 3 = 2 * Real.pi := by
    rw [Real.Gamma_one_third_mul_Gamma_two_thirds, div_mul_cancel₀ _ hsqrt]
  have hΓ2_eq : Real.Gamma (2 / 3) = 2 * Real.pi / (Real.sqrt 3 * Real.Gamma (1 / 3)) := by
    rw [eq_div_iff (mul_ne_zero hsqrt hΓ1.ne')]
    linear_combination hrefl
  rw [hΓ2_eq]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hΓ1.ne', hpi, hsqrt]
  rw [hsq]
  ring

/-- Exact evaluation of the zeta-regularized product modulus `|P_3|`:
`|P_3| = 3 ^ (1 / 4) * Γ(1 / 3) ^ 3 / (2 * π)`. -/
theorem eisensteinIntRegProdAbs_eq :
    eisensteinIntRegProdAbs =
      (3 : ℝ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 3) ^ 3 / (2 * Real.pi) := by
  rw [eisensteinIntRegProdAbs_def, eisensteinIntRegProdSq_eq]
  have hΓ1 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (Real.sqrt_nonneg 3),
    show Real.Gamma (1 / 3) ^ 6 = (Real.Gamma (1 / 3) ^ 3) ^ 2 by ring,
    Real.sqrt_sq (pow_nonneg hΓ1.le 3),
    show (4 * Real.pi ^ 2 : ℝ) = (2 * Real.pi) ^ 2 by ring,
    Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by norm_num)]
  norm_num

end Papers.arxiv_2510_24271
