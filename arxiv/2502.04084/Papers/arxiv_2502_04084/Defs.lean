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

public import PaperLib.LinearAlgebra.Matrix.AntiCirculant
public import PaperLib.NumberTheory.ModularForms.ModularUnits
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic

import Mathlib.Data.Int.GCD
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Modular Units on $X_1(p)$ and the Cuspidal Group

Core parameters, modular curve and cusp carriers, Siegel-function building blocks and explicit
modular unit families, Bernoulli constants and divisor matrices, and cuspidal divisor and unit
subgroups for the formalization of Lupoian (arXiv:2502.04084v1), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2502_04084.PrimeData`: prime $p \ge 5$ with a fixed primitive root $\alpha$
  modulo $p$, derived parameters `n`, `lastIdx`, `β`, `γ`, and concrete witnesses `five`, `seven`,
  `eleven`.
* `Papers.arxiv_2502_04084.X1`, `Papers.arxiv_2502_04084.X1Cusp`,
  `PrimeData.gammaP`, `PrimeData.gammaQ`, `PrimeData.cuspOrbitP`, `PrimeData.cuspOrbitQ`,
  `PrimeData.pointP`, `PrimeData.pointQ`: compactified modular curve $X_1(p)$ and parametrized
  cusps $P_i, Q_i$.
* `PrimeData.siegelE`, `PrimeData.siegelF`, `PrimeData.unitG`, `PrimeData.unitH`,
  `PrimeData.unitI`, `PrimeData.unitIn`: Siegel-function products $E_i, F_i$ and modular unit
  families $G_i, H_i, I_1, \dots, I_n$.
* `PrimeData.bernA`, `PrimeData.matN`, `PrimeData.matM`, `PrimeData.matBl`, `PrimeData.matA`,
  `PrimeData.matB`, `PrimeData.matDiv`: Bernoulli constants $a_i$, anti-circulant and two-block
  matrices, and the integral divisor matrix $M = (AB)^T$.
* `Papers.arxiv_2502_04084.Div_c`, `Papers.arxiv_2502_04084.F_p`,
  `Papers.arxiv_2502_04084.Div_c_infty`, `Papers.arxiv_2502_04084.F_infty`,
  `Papers.arxiv_2502_04084.principalDiv_c`, `Papers.arxiv_2502_04084.C_1`: cuspidal divisor
  and modular unit groups and the cuspidal group $\mathcal{C}_1(p)$.
-/

public section

open Matrix
open UpperHalfPlane hiding I
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open scoped BigOperators MatrixGroups

namespace Papers.arxiv_2502_04084

/-! ### 1. Prime Data and Arithmetic Parameters -/

/-- A prime `p ≥ 5` together with an integer `α` whose reduction modulo `p` is a primitive
`(p - 1)`-th root of unity. -/
@[ext]
structure PrimeData where
  /-- The prime level `p`. -/
  p : ℕ
  /-- Primality of `p`. -/
  hp : p.Prime
  /-- Lower bound `5 ≤ p`. -/
  hp5 : 5 ≤ p
  /-- An integer generating `(ℤ / pℤ)ˣ`. -/
  α : ℤ
  /-- The reduction of `α` modulo `p` has multiplicative order `p - 1`. -/
  hα : IsPrimitiveRoot (α : ZMod p) (p - 1)

namespace PrimeData

instance instFactPrime (d : PrimeData) : Fact d.p.Prime := ⟨d.hp⟩

instance instNeZeroP (d : PrimeData) : NeZero d.p := ⟨d.hp.ne_zero⟩

/-- Half the number of cusps: `n = (p - 1) / 2`. -/
@[expose] def n (d : PrimeData) : ℕ := (d.p - 1) / 2

theorem n_def (d : PrimeData) : d.n = (d.p - 1) / 2 := rfl

/-- The prime `p ≥ 5` is odd. -/
theorem p_odd (d : PrimeData) : Odd d.p :=
  d.hp.odd_of_ne_two (by have := d.hp5; omega)

/-- The prime `p ≥ 5` is coprime to `6`. -/
theorem coprime_p_six (d : PrimeData) : Nat.Coprime d.p 6 := by
  have h2 : ¬ 2 ∣ d.p := by
    intro hdvd
    rcases d.hp.eq_one_or_self_of_dvd 2 hdvd with h | h <;> have := d.hp5 <;> omega
  have h3 : ¬ 3 ∣ d.p := by
    intro hdvd
    rcases d.hp.eq_one_or_self_of_dvd 3 hdvd with h | h <;> have := d.hp5 <;> omega
  have hc2 : Nat.Coprime d.p 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2 |>.symm
  have hc3 : Nat.Coprime d.p 3 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3 |>.symm
  exact hc2.mul_right hc3

/-- `2 * n = p - 1`. -/
theorem two_mul_n (d : PrimeData) : 2 * d.n = d.p - 1 := by
  rcases d.p_odd with ⟨k, hk⟩
  change 2 * ((d.p - 1) / 2) = d.p - 1
  omega

/-- `2 ≤ n` since `5 ≤ p`. -/
theorem two_le_n (d : PrimeData) : 2 ≤ d.n := by
  have := d.two_mul_n; have := d.hp5; omega

/-- `0 < n`. -/
theorem n_pos (d : PrimeData) : 0 < d.n := by
  have := d.two_le_n; omega

instance instNeZeroN (d : PrimeData) : NeZero d.n := ⟨d.n_pos.ne'⟩

/-- The final index `n - 1` in `Fin d.n`. -/
def lastIdx (d : PrimeData) : Fin d.n := ⟨d.n - 1, Nat.sub_lt d.n_pos Nat.one_pos⟩

theorem lastIdx_def (d : PrimeData) :
    d.lastIdx = ⟨d.n - 1, Nat.sub_lt d.n_pos Nat.one_pos⟩ := by rfl

@[simp]
theorem val_lastIdx (d : PrimeData) : (d.lastIdx : ℕ) = d.n - 1 := by rfl

/-- The unique `β ∈ {1, -1, 5, -5}` satisfying `p ≡ β (mod 12)`. -/
def β (d : PrimeData) : ℤ :=
  if d.p % 12 = 1 then 1 else if d.p % 12 = 5 then 5 else if d.p % 12 = 7 then -5 else -1

theorem beta_def (d : PrimeData) :
    d.β = if d.p % 12 = 1 then 1 else if d.p % 12 = 5 then 5
      else if d.p % 12 = 7 then -5 else -1 := by rfl

/-- A prime `p ≥ 5` lies in `{1, 5, 7, 11}` modulo `12`. -/
theorem p_mod_twelve_cases (d : PrimeData) :
    d.p % 12 = 1 ∨ d.p % 12 = 5 ∨ d.p % 12 = 7 ∨ d.p % 12 = 11 := by
  have hc := d.coprime_p_six
  have h2 : ¬ 2 ∣ d.p := fun h ↦ by
    have : 2 ∣ Nat.gcd d.p 6 := Nat.dvd_gcd h (by norm_num)
    rw [hc.gcd_eq_one] at this; omega
  have h3 : ¬ 3 ∣ d.p := fun h ↦ by
    have : 3 ∣ Nat.gcd d.p 6 := Nat.dvd_gcd h (by norm_num)
    rw [hc.gcd_eq_one] at this; omega
  omega

/-- `d.β ∈ {1, -1, 5, -5}`. -/
theorem beta_mem (d : PrimeData) : d.β ∈ ({1, -1, 5, -5} : Set ℤ) := by
  rw [beta_def]
  split_ifs <;> simp

/-- `12 ∣ p - β`. -/
theorem twelve_dvd_p_sub_beta (d : PrimeData) : (12 : ℤ) ∣ (d.p : ℤ) - d.β := by
  rw [beta_def]
  rcases d.p_mod_twelve_cases with h | h | h | h <;> simp [h] <;> omega

/-- Uniqueness of `β ∈ {1, -1, 5, -5}` with `12 ∣ p - β`. -/
theorem beta_unique (d : PrimeData) {b : ℤ} (hb : b ∈ ({1, -1, 5, -5} : Set ℤ))
    (hdvd : (12 : ℤ) ∣ (d.p : ℤ) - b) : b = d.β := by
  have hsub : (12 : ℤ) ∣ d.β - b := by
    have h := dvd_sub hdvd d.twelve_dvd_p_sub_beta
    simpa [sub_sub_sub_cancel_left] using h
  have hβ := d.beta_mem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb hβ
  rcases hb with rfl | rfl | rfl | rfl <;> rcases hβ with h | h | h | h <;> rw [h] at hsub ⊢ <;>
    omega

/-- `12 ∣ p * β - 1`. -/
theorem twelve_dvd_p_mul_beta_sub_one (d : PrimeData) : (12 : ℤ) ∣ (d.p : ℤ) * d.β - 1 := by
  rw [beta_def]
  rcases d.p_mod_twelve_cases with h | h | h | h <;> simp [h] <;> omega

/-- `12 ∣ p^2 - 1`. -/
theorem twelve_dvd_p_sq_sub_one (d : PrimeData) : (12 : ℤ) ∣ (d.p : ℤ) ^ 2 - 1 := by
  refine Int.dvd_of_emod_eq_zero ?_
  rcases d.p_mod_twelve_cases with h | h | h | h
  · have : (d.p : ℤ) % 12 = 1 := by exact_mod_cast h
    rw [sq, Int.sub_emod, Int.mul_emod, this]; norm_num
  · have : (d.p : ℤ) % 12 = 5 := by exact_mod_cast h
    rw [sq, Int.sub_emod, Int.mul_emod, this]; norm_num
  · have : (d.p : ℤ) % 12 = 7 := by exact_mod_cast h
    rw [sq, Int.sub_emod, Int.mul_emod, this]; norm_num
  · have : (d.p : ℤ) % 12 = 11 := by exact_mod_cast h
    rw [sq, Int.sub_emod, Int.mul_emod, this]; norm_num

/-- Modular inverse of `α` modulo `p`, chosen concretely as `γ = α ^ (p - 2)`. -/
def γ (d : PrimeData) : ℤ := d.α ^ (d.p - 2)

theorem gamma_def (d : PrimeData) : d.γ = d.α ^ (d.p - 2) := by rfl

/-- `α` is nonzero modulo `p`. -/
theorem alpha_zmod_ne_zero (d : PrimeData) : (d.α : ZMod d.p) ≠ 0 := by
  intro h0
  have hpow := d.hα.pow_eq_one
  have hp1 : d.p - 1 ≠ 0 := by have := d.hp5; omega
  rw [h0, zero_pow hp1] at hpow
  exact zero_ne_one hpow

/-- `p` does not divide `α ^ k` for any `k : ℕ`. -/
theorem not_p_dvd_alpha_pow (d : PrimeData) (k : ℕ) : ¬ (d.p : ℤ) ∣ d.α ^ k := by
  intro hdvd
  have hz : ((d.α ^ k : ℤ) : ZMod d.p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  rw [Int.cast_pow] at hz
  exact pow_ne_zero k d.alpha_zmod_ne_zero hz

/-- `α * γ ≡ 1 [ZMOD p]`. -/
theorem alpha_mul_gamma_modEq (d : PrimeData) : d.α * d.γ ≡ 1 [ZMOD d.p] := by
  rw [← ZMod.intCast_eq_intCast_iff, gamma_def]
  push_cast
  rw [← pow_succ', show d.p - 2 + 1 = d.p - 1 by have := d.hp5; omega]
  exact d.hα.pow_eq_one

/-- `(α : ZMod p) ^ n = -1`. -/
theorem alpha_pow_n_eq_neg_one (d : PrimeData) : (d.α : ZMod d.p) ^ d.n = -1 := by
  have hsq : ((d.α : ZMod d.p) ^ d.n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, d.two_mul_n]
    exact d.hα.pow_eq_one
  rcases sq_eq_one_iff.mp hsq with h1 | hneg
  · exfalso
    have hdvd : d.p - 1 ∣ d.n := d.hα.dvd_of_pow_eq_one d.n h1
    have hle : d.p - 1 ≤ d.n := Nat.le_of_dvd d.n_pos hdvd
    have := d.two_mul_n; have := d.n_pos; omega
  · exact hneg

/-- Helper to verify `IsPrimitiveRoot (a : ZMod p) k` by reducing to residues `< k`. -/
private theorem isPrimitiveRoot_zmod_of_decide {p k : ℕ} (hk : 0 < k) {a : ZMod p}
    (hpow : a ^ k = 1) (hlt : ∀ r : Fin k, 0 < (r : ℕ) → a ^ (r : ℕ) ≠ 1) :
    IsPrimitiveRoot a k := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨hpow, fun l hl ↦ ?_⟩
  by_contra hndvd
  have hrem_pos : 0 < l % k := Nat.pos_of_ne_zero (fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0))
  have hrem_lt : l % k < k := Nat.mod_lt l hk
  have hrem_eq : a ^ (l % k) = 1 := by
    have hdiv := Nat.div_add_mod l k
    rw [← hdiv, pow_add, pow_mul, hpow, one_pow, one_mul] at hl
    exact hl
  exact hlt ⟨l % k, hrem_lt⟩ hrem_pos hrem_eq

/-- Concrete non-vacuity witness: `p = 5`, `α = 2`. -/
def five : PrimeData where
  p := 5
  hp := by decide
  hp5 := by decide
  α := 2
  hα := isPrimitiveRoot_zmod_of_decide (by decide) (by decide) fun r hr ↦ by
    fin_cases r <;> simp at hr <;> decide

/-- Concrete non-vacuity witness: `p = 7`, `α = 3`. -/
def seven : PrimeData where
  p := 7
  hp := by decide
  hp5 := by decide
  α := 3
  hα := isPrimitiveRoot_zmod_of_decide (by decide) (by decide) fun r hr ↦ by
    fin_cases r <;> simp at hr <;> decide

/-- Concrete non-vacuity witness: `p = 11`, `α = 2`. -/
def eleven : PrimeData where
  p := 11
  hp := by decide
  hp5 := by decide
  α := 2
  hα := isPrimitiveRoot_zmod_of_decide (by decide) (by decide) fun r hr ↦ by
    fin_cases r <;> simp at hr <;> decide

end PrimeData

/-! ### 2. Modular Curve $X_1(p)$ and Parametrized Cusps -/

/-- The compactified modular curve `X₁(p)`. -/
abbrev X1 (p : ℕ) : Type :=
  ((CongruenceSubgroup.Gamma1 p).map sl2zToPSL2R).CompactifiedQuotient

/-- The type of cusp orbits of `Γ₁(p)`. -/
abbrev X1Cusp (p : ℕ) : Type :=
  ((CongruenceSubgroup.Gamma1 p).map sl2zToPSL2R).CuspOrbit

namespace PrimeData

/-- `Int.gcd (α ^ k) p = 1` for every `k : ℕ`. -/
private theorem int_gcd_alpha_pow_p (d : PrimeData) (k : ℕ) :
    Int.gcd (d.α ^ k) (d.p : ℤ) = 1 := by
  have hdvd : Int.gcd (d.α ^ k) (d.p : ℤ) ∣ d.p := by
    have h := Int.gcd_dvd_right (d.α ^ k) (d.p : ℤ)
    exact Int.natCast_dvd_natCast.mp h
  rcases d.hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp
  · exact h1
  · exfalso
    have h1 := Int.gcd_dvd_left (d.α ^ k) (d.p : ℤ)
    rw [hp] at h1
    exact d.not_p_dvd_alpha_pow k h1

/-- Explicit Bézout matrix `γ_{P_i} = !![α^i, a_i; p, b_i] ∈ SL(2, ℤ)` mapping `∞` to `α^i / p`. -/
def gammaP (d : PrimeData) (i : Fin d.n) : SL(2, ℤ) :=
  ⟨!![d.α ^ (i : ℕ), -Int.gcdB (d.α ^ (i : ℕ)) d.p;
      (d.p : ℤ), Int.gcdA (d.α ^ (i : ℕ)) d.p], by
    rw [Matrix.det_fin_two_of]
    have hbez := Int.gcd_eq_gcd_ab (d.α ^ (i : ℕ)) (d.p : ℤ)
    rw [d.int_gcd_alpha_pow_p i, Nat.cast_one] at hbez
    linarith⟩

/-- Explicit Bézout matrix `γ_{Q_i} = !![p, -b_i; α^i, -a_i] ∈ SL(2, ℤ)` mapping `∞` to
`p / α^i`. -/
def gammaQ (d : PrimeData) (i : Fin d.n) : SL(2, ℤ) :=
  ⟨!![(d.p : ℤ), -Int.gcdA (d.α ^ (i : ℕ)) d.p;
      d.α ^ (i : ℕ), Int.gcdB (d.α ^ (i : ℕ)) d.p], by
    rw [Matrix.det_fin_two_of]
    have hbez := Int.gcd_eq_gcd_ab (d.α ^ (i : ℕ)) (d.p : ℤ)
    rw [d.int_gcd_alpha_pow_p i, Nat.cast_one] at hbez
    linarith⟩

@[simp]
theorem gammaP_apply_zero_zero (d : PrimeData) (i : Fin d.n) :
    d.gammaP i 0 0 = d.α ^ (i : ℕ) := by rfl

@[simp]
theorem gammaP_apply_one_zero (d : PrimeData) (i : Fin d.n) :
    d.gammaP i 1 0 = d.p := by rfl

@[simp]
theorem gammaQ_apply_zero_zero (d : PrimeData) (i : Fin d.n) :
    d.gammaQ i 0 0 = d.p := by rfl

@[simp]
theorem gammaQ_apply_one_zero (d : PrimeData) (i : Fin d.n) :
    d.gammaQ i 1 0 = d.α ^ (i : ℕ) := by rfl

theorem gammaQ_apply_zero_one (d : PrimeData) (i : Fin d.n) :
    d.gammaQ i 0 1 = -(d.gammaP i 1 1) := by rfl

theorem gammaQ_apply_one_one (d : PrimeData) (i : Fin d.n) :
    d.gammaQ i 1 1 = -(d.gammaP i 0 1) := by
  change Int.gcdB (d.α ^ (i : ℕ)) d.p = -(-Int.gcdB (d.α ^ (i : ℕ)) d.p)
  ring

/-- The cusp orbit `P_i` on `X₁(p)`, represented by `α^i / p`. -/
noncomputable def cuspOrbitP (d : PrimeData) (i : Fin d.n) : X1Cusp d.p :=
  (CongruenceSubgroup.Gamma1 d.p).cuspOrbitOfSL2Z (d.gammaP i)

theorem cuspOrbitP_def (d : PrimeData) (i : Fin d.n) :
    d.cuspOrbitP i = (CongruenceSubgroup.Gamma1 d.p).cuspOrbitOfSL2Z (d.gammaP i) := by rfl

/-- The cusp orbit `Q_i` on `X₁(p)`, represented by `p / α^i`. -/
noncomputable def cuspOrbitQ (d : PrimeData) (i : Fin d.n) : X1Cusp d.p :=
  (CongruenceSubgroup.Gamma1 d.p).cuspOrbitOfSL2Z (d.gammaQ i)

theorem cuspOrbitQ_def (d : PrimeData) (i : Fin d.n) :
    d.cuspOrbitQ i = (CongruenceSubgroup.Gamma1 d.p).cuspOrbitOfSL2Z (d.gammaQ i) := by rfl

/-- The cusp point `P_i` on the compactified modular curve `X₁(p)`. -/
noncomputable def pointP (d : PrimeData) (i : Fin d.n) : X1 d.p :=
  Subgroup.CompactifiedQuotient.ofCusp (d.cuspOrbitP i)

theorem pointP_def (d : PrimeData) (i : Fin d.n) :
    d.pointP i = Subgroup.CompactifiedQuotient.ofCusp (d.cuspOrbitP i) := by rfl

/-- The cusp point `Q_i` on the compactified modular curve `X₁(p)`. -/
noncomputable def pointQ (d : PrimeData) (i : Fin d.n) : X1 d.p :=
  Subgroup.CompactifiedQuotient.ofCusp (d.cuspOrbitQ i)

theorem pointQ_def (d : PrimeData) (i : Fin d.n) :
    d.pointQ i = Subgroup.CompactifiedQuotient.ofCusp (d.cuspOrbitQ i) := by rfl

/-! ### 3. Siegel Building Blocks and Explicit Modular Unit Families -/

/-- The Siegel-function product `E_i(τ) = g_{(α^i/p, 0)}(τ) ∏_{j=0}^{p-2} g_{(α^i/p, α^j/p)}(τ)`.
-/
noncomputable def siegelE (d : PrimeData) (i : Fin d.n) (τ : ℍ) : ℂ :=
  TauCeti.ModularForm.siegelFunction ![(d.α : ℝ) ^ (i : ℕ) / d.p, 0] τ *
    ∏ j ∈ Finset.range (d.p - 1),
      TauCeti.ModularForm.siegelFunction
        ![(d.α : ℝ) ^ (i : ℕ) / d.p, (d.α : ℝ) ^ j / d.p] τ

theorem siegelE_def (d : PrimeData) (i : Fin d.n) (τ : ℍ) :
    d.siegelE i τ =
      TauCeti.ModularForm.siegelFunction ![(d.α : ℝ) ^ (i : ℕ) / d.p, 0] τ *
        ∏ j ∈ Finset.range (d.p - 1),
          TauCeti.ModularForm.siegelFunction
            ![(d.α : ℝ) ^ (i : ℕ) / d.p, (d.α : ℝ) ^ j / d.p] τ := by rfl

/-- The Siegel function `F_i(τ) = g_{(0, α^i/p)}(τ)`. -/
noncomputable def siegelF (d : PrimeData) (i : Fin d.n) (τ : ℍ) : ℂ :=
  TauCeti.ModularForm.siegelFunction ![0, (d.α : ℝ) ^ (i : ℕ) / d.p] τ

theorem siegelF_def (d : PrimeData) (i : Fin d.n) (τ : ℍ) :
    d.siegelF i τ =
      TauCeti.ModularForm.siegelFunction ![0, (d.α : ℝ) ^ (i : ℕ) / d.p] τ := by rfl

/-- The modular unit family `G_0, ..., G_{n-1}` on `X₁(p)`. -/
noncomputable def unitG (d : PrimeData) (i : Fin d.n) (τ : ℍ) : ℂ :=
  if (i : ℕ) < d.n - 1 then
    d.siegelE i τ *
      d.siegelE d.lastIdx τ ^ (-(d.α ^ (2 * (i : ℕ) + 2))) *
      d.siegelF d.lastIdx τ ^ ((d.p : ℤ) * (d.α ^ (2 * (i : ℕ) + 2) - 1))
  else
    d.siegelE d.lastIdx τ ^ (d.p : ℤ) * d.siegelF d.lastIdx τ ^ (-d.β * (d.p : ℤ))

theorem unitG_def (d : PrimeData) (i : Fin d.n) (τ : ℍ) :
    d.unitG i τ =
      if (i : ℕ) < d.n - 1 then
        d.siegelE i τ *
          d.siegelE d.lastIdx τ ^ (-(d.α ^ (2 * (i : ℕ) + 2))) *
          d.siegelF d.lastIdx τ ^ ((d.p : ℤ) * (d.α ^ (2 * (i : ℕ) + 2) - 1))
      else
        d.siegelE d.lastIdx τ ^ (d.p : ℤ) * d.siegelF d.lastIdx τ ^ (-d.β * (d.p : ℤ)) := by rfl

@[simp]
theorem unitG_of_lt (d : PrimeData) {i : Fin d.n} (hi : (i : ℕ) < d.n - 1) (τ : ℍ) :
    d.unitG i τ =
      d.siegelE i τ *
        d.siegelE d.lastIdx τ ^ (-(d.α ^ (2 * (i : ℕ) + 2))) *
        d.siegelF d.lastIdx τ ^ ((d.p : ℤ) * (d.α ^ (2 * (i : ℕ) + 2) - 1)) := by
  simp only [unitG_def, hi, ↓reduceIte]

@[simp]
theorem unitG_lastIdx (d : PrimeData) (τ : ℍ) :
    d.unitG d.lastIdx τ =
      d.siegelE d.lastIdx τ ^ (d.p : ℤ) * d.siegelF d.lastIdx τ ^ (-d.β * (d.p : ℤ)) := by
  simp [unitG_def]

/-- The modular unit family `H_0, ..., H_{n-1}` on `X₁(p)`. -/
noncomputable def unitH (d : PrimeData) (i : Fin d.n) (τ : ℍ) : ℂ :=
  if (i : ℕ) < d.n - 1 then
    d.siegelF i τ *
      d.siegelF d.lastIdx τ ^
        (-(d.α ^ (2 * (i : ℕ) + 2)) + (d.p : ℤ) * d.β * (d.α ^ (2 * (i : ℕ) + 2) - 1))
  else
    d.siegelF d.lastIdx τ ^ (12 * (d.p : ℤ))

theorem unitH_def (d : PrimeData) (i : Fin d.n) (τ : ℍ) :
    d.unitH i τ =
      if (i : ℕ) < d.n - 1 then
        d.siegelF i τ *
          d.siegelF d.lastIdx τ ^
            (-(d.α ^ (2 * (i : ℕ) + 2)) + (d.p : ℤ) * d.β * (d.α ^ (2 * (i : ℕ) + 2) - 1))
      else
        d.siegelF d.lastIdx τ ^ (12 * (d.p : ℤ)) := by rfl

@[simp]
theorem unitH_of_lt (d : PrimeData) {i : Fin d.n} (hi : (i : ℕ) < d.n - 1) (τ : ℍ) :
    d.unitH i τ =
      d.siegelF i τ *
        d.siegelF d.lastIdx τ ^
          (-(d.α ^ (2 * (i : ℕ) + 2)) + (d.p : ℤ) * d.β * (d.α ^ (2 * (i : ℕ) + 2) - 1)) := by
  simp only [unitH_def, hi, ↓reduceIte]

@[simp]
theorem unitH_lastIdx (d : PrimeData) (τ : ℍ) :
    d.unitH d.lastIdx τ = d.siegelF d.lastIdx τ ^ (12 * (d.p : ℤ)) := by
  simp [unitH_def]

/-- The modular unit family `I_1, ..., I_{n-1}` supported on the infinity cusps `P_0, ..., P_{n-1}`,
indexed by `k : Fin (d.n - 1)` corresponding to `i = k.1 + 1 ∈ {1, ..., n - 1}`. -/
noncomputable def unitI (d : PrimeData) (k : Fin (d.n - 1)) (τ : ℍ) : ℂ :=
  if h : (k : ℕ) < d.n - 2 then
    d.siegelE ⟨k.1, by omega⟩ τ *
      d.siegelE ⟨k.1 + 1, by omega⟩ τ ^ (-d.γ ^ 2 - 1) *
      d.siegelE ⟨k.1 + 2, by omega⟩ τ ^ (d.γ ^ 2)
  else
    (d.siegelE ⟨d.n - 2, by have := d.two_le_n; omega⟩ τ * (d.siegelE d.lastIdx τ)⁻¹) ^ d.p

theorem unitI_def (d : PrimeData) (k : Fin (d.n - 1)) (τ : ℍ) :
    d.unitI k τ =
      if h : (k : ℕ) < d.n - 2 then
        d.siegelE ⟨k.1, by omega⟩ τ *
          d.siegelE ⟨k.1 + 1, by omega⟩ τ ^ (-d.γ ^ 2 - 1) *
          d.siegelE ⟨k.1 + 2, by omega⟩ τ ^ (d.γ ^ 2)
      else
        (d.siegelE ⟨d.n - 2, by have := d.two_le_n; omega⟩ τ *
          (d.siegelE d.lastIdx τ)⁻¹) ^ d.p := by
  rfl

@[simp]
theorem unitI_of_lt (d : PrimeData) {k : Fin (d.n - 1)} (hk : (k : ℕ) < d.n - 2) (τ : ℍ) :
    d.unitI k τ =
      d.siegelE ⟨k.1, by omega⟩ τ *
        d.siegelE ⟨k.1 + 1, by omega⟩ τ ^ (-d.γ ^ 2 - 1) *
        d.siegelE ⟨k.1 + 2, by omega⟩ τ ^ (d.γ ^ 2) := by
  simp only [unitI_def, hk, ↓reduceDIte]

@[simp]
theorem unitI_last (d : PrimeData) (τ : ℍ) :
    d.unitI ⟨d.n - 2, by have := d.two_le_n; omega⟩ τ =
      (d.siegelE ⟨d.n - 2, by have := d.two_le_n; omega⟩ τ * (d.siegelE d.lastIdx τ)⁻¹) ^ d.p := by
  simp [unitI_def]

/-- Every nonzero square in `ZMod p` equals `α ^ (2 * m)` for a unique `m : Fin d.n`. -/
theorem existsUnique_alpha_pow_two_mul_eq (d : PrimeData) {c : ZMod d.p} (hc0 : c ≠ 0)
    (hsq : IsSquare c) : ∃! m : Fin d.n, (d.α : ZMod d.p) ^ (2 * (m : ℕ)) = c := by
  rcases hsq with ⟨x, rfl⟩
  have hx0 : x ≠ 0 := fun h ↦ hc0 (by simp [h])
  have hcard : Fintype.card (ZMod d.p)ˣ = d.p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime d.hp]
  let uα : (ZMod d.p)ˣ := Units.mk0 (d.α : ZMod d.p) d.alpha_zmod_ne_zero
  let ux : (ZMod d.p)ˣ := Units.mk0 x hx0
  have hord : orderOf uα = Fintype.card (ZMod d.p)ˣ := by
    rw [hcard, ← orderOf_units, Units.val_mk0]
    exact d.hα.eq_orderOf.symm
  have hmem : ux ∈ Subgroup.zpowers uα := by
    have htop : Subgroup.zpowers uα = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, Nat.card_eq_fintype_card, hord])
    rw [htop]; trivial
  rw [Subgroup.mem_zpowers_iff] at hmem
  rcases hmem with ⟨k, hk⟩
  have hxk : ∃ t : ℕ, (d.α : ZMod d.p) ^ t = x := by
    let p1 : ℤ := ((d.p - 1 : ℕ) : ℤ)
    refine ⟨(k % p1).toNat, ?_⟩
    have hp1_pos : (0 : ℤ) < p1 := by dsimp [p1]; have := d.hp5; omega
    have hnonneg : 0 ≤ k % p1 := Int.emod_nonneg k hp1_pos.ne'
    have hpow_z : uα ^ (k % p1) = ux := by
      have hdiv := Int.mul_ediv_add_emod k p1
      have h1 : uα ^ p1 = 1 := by
        dsimp [p1]
        rw [zpow_natCast]
        ext; simp [uα, d.hα.pow_eq_one]
      rw [← hdiv, _root_.zpow_add, _root_.zpow_mul, h1, _root_.one_zpow, one_mul] at hk
      exact hk
    have hcast : ((k % p1).toNat : ℤ) = k % p1 := Int.toNat_of_nonneg hnonneg
    have hval := congrArg Units.val hpow_z
    rw [← hcast, zpow_natCast] at hval
    simpa [uα, ux] using hval
  rcases hxk with ⟨t, ht⟩
  refine ⟨⟨t % d.n, Nat.mod_lt t d.n_pos⟩, ?_, ?_⟩
  · have hdiv := Nat.div_add_mod t d.n
    have h2 : 2 * t = (d.p - 1) * (t / d.n) + 2 * (t % d.n) := by
      calc 2 * t = 2 * (d.n * (t / d.n) + t % d.n) := by rw [hdiv]
        _ = (2 * d.n) * (t / d.n) + 2 * (t % d.n) := by ring
        _ = (d.p - 1) * (t / d.n) + 2 * (t % d.n) := by rw [d.two_mul_n]
    calc (d.α : ZMod d.p) ^ (2 * (t % d.n))
        = ((d.α : ZMod d.p) ^ (d.p - 1)) ^ (t / d.n) * (d.α : ZMod d.p) ^ (2 * (t % d.n)) := by
          rw [d.hα.pow_eq_one, one_pow, one_mul]
      _ = (d.α : ZMod d.p) ^ (2 * t) := by rw [← pow_mul, ← pow_add, ← h2]
      _ = x * x := by rw [two_mul, pow_add, ht]
  · intro m hm
    apply Fin.ext
    have heq : (d.α : ZMod d.p) ^ (2 * (m : ℕ)) = (d.α : ZMod d.p) ^ (2 * (t % d.n)) := by
      rw [hm]
      have hdiv := Nat.div_add_mod t d.n
      have h2 : 2 * t = (d.p - 1) * (t / d.n) + 2 * (t % d.n) := by
        calc 2 * t = 2 * (d.n * (t / d.n) + t % d.n) := by rw [hdiv]
          _ = (2 * d.n) * (t / d.n) + 2 * (t % d.n) := by ring
          _ = (d.p - 1) * (t / d.n) + 2 * (t % d.n) := by rw [d.two_mul_n]
      calc x * x = (d.α : ZMod d.p) ^ (2 * t) := by rw [two_mul, pow_add, ht]
        _ = ((d.α : ZMod d.p) ^ (d.p - 1)) ^ (t / d.n) * (d.α : ZMod d.p) ^ (2 * (t % d.n)) := by
          rw [← pow_mul, ← pow_add, ← h2]
        _ = (d.α : ZMod d.p) ^ (2 * (t % d.n)) := by rw [d.hα.pow_eq_one, one_pow, one_mul]
    have hlt1 : 2 * (m : ℕ) < d.p - 1 := by have := d.two_mul_n; omega
    have hlt2 : 2 * (t % d.n) < d.p - 1 := by
      have := d.two_mul_n; have := Nat.mod_lt t d.n_pos; omega
    have h2eq : 2 * (m : ℕ) = 2 * (t % d.n) :=
      d.hα.injOn_pow (Finset.mem_range.mpr hlt1) (Finset.mem_range.mpr hlt2) heq
    exact Nat.eq_of_mul_eq_mul_left (by decide) h2eq

/-- When `p % 8 = 3`, `-2` is a nonzero square modulo `p`, hence equals `α ^ (2 * m)` for a unique
`m : Fin d.n`. -/
theorem exists_alpha_pow_two_mul_eq_neg_two (d : PrimeData) (hp3 : d.p % 8 = 3) :
    ∃ m : Fin d.n, (d.α : ZMod d.p) ^ (2 * (m : ℕ)) = -2 := by
  have hp2 : d.p ≠ 2 := by have := d.hp5; omega
  have hleg_neg : legendreSym d.p (-1 : ℤ) = -1 := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four (by omega)]
  have hleg_two : legendreSym d.p (2 : ℤ) = -1 := by
    rw [legendreSym.at_two hp2]
    have h8 : ((d.p : ℕ) : ZMod 8) = 3 := by
      rw [← ZMod.natCast_mod, hp3]; norm_num
    rw [h8]; decide
  have hleg : legendreSym d.p (-2 : ℤ) = 1 := by
    rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by norm_num, legendreSym.mul, hleg_neg, hleg_two]
    norm_num
  have hsq : IsSquare (-2 : ZMod d.p) := by
    have := (legendreSym.eq_one_iff d.p (by
      intro h0
      have hdvd : (d.p : ℤ) ∣ -2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-2 : ℤ) d.p).mp (by
        simpa using h0)
      have : (d.p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) (dvd_neg.mp hdvd)
      have := d.hp5; omega)).mp hleg
    simpa using this
  have hne0 : (-2 : ZMod d.p) ≠ 0 := by
    intro h0
    have hdvd : (d.p : ℤ) ∣ -2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-2 : ℤ) d.p).mp (by
      simpa using h0)
    have : (d.p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) (dvd_neg.mp hdvd)
    have := d.hp5; omega
  exact (d.existsUnique_alpha_pow_two_mul_eq hne0 hsq).exists

/-- When `p % 8 = 7`, `2` is a nonzero square modulo `p`, hence equals `α ^ (2 * m)` for a unique
`m : Fin d.n`. -/
theorem exists_alpha_pow_two_mul_eq_two (d : PrimeData) (hp7 : d.p % 8 = 7) :
    ∃ m : Fin d.n, (d.α : ZMod d.p) ^ (2 * (m : ℕ)) = 2 := by
  have hp2 : d.p ≠ 2 := by have := d.hp5; omega
  have hsq : IsSquare (2 : ZMod d.p) := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr hp7)
  have hne0 : (2 : ZMod d.p) ≠ 0 := by
    intro h0
    have hdvd : d.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 d.p).mp (by simpa)
    have : d.p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have := d.hp5; omega
  exact (d.existsUnique_alpha_pow_two_mul_eq hne0 hsq).exists

/-- The additional rational-divisor modular unit `I_n(τ)` extending `I_1, ..., I_{n-1}` across the
three residue classes `p % 4 = 1`, `p % 8 = 3`, `p % 8 = 7`. -/
noncomputable def unitIn (d : PrimeData) (τ : ℍ) : ℂ :=
  if d.p % 4 = 1 then
    (d.siegelE 0 τ * d.siegelE ⟨d.n / 2, Nat.div_lt_self d.n_pos (by norm_num)⟩ τ) ^ 6
  else if h3 : d.p % 8 = 3 then
    let m := Classical.choose (d.exists_alpha_pow_two_mul_eq_neg_two h3)
    d.siegelE 0 τ ^ 8 * d.siegelE m τ ^ 4
  else if h7 : d.p % 8 = 7 then
    let m := Classical.choose (d.exists_alpha_pow_two_mul_eq_two h7)
    d.siegelE 0 τ ^ 24 * d.siegelE m τ ^ (-12 : ℤ)
  else
    1

theorem unitIn_of_mod_four_eq_one (d : PrimeData) (h1 : d.p % 4 = 1) (τ : ℍ) :
    d.unitIn τ =
      (d.siegelE 0 τ * d.siegelE ⟨d.n / 2, Nat.div_lt_self d.n_pos (by norm_num)⟩ τ) ^ 6 := by
  simp only [unitIn, h1, ↓reduceIte]

theorem unitIn_of_mod_eight_eq_three (d : PrimeData) (h3 : d.p % 8 = 3) :
    ∃ m : Fin d.n, (d.α : ZMod d.p) ^ (2 * (m : ℕ)) = -2 ∧
      ∀ τ : ℍ, d.unitIn τ = d.siegelE 0 τ ^ 8 * d.siegelE m τ ^ 4 := by
  refine ⟨Classical.choose (d.exists_alpha_pow_two_mul_eq_neg_two h3),
    Classical.choose_spec (d.exists_alpha_pow_two_mul_eq_neg_two h3), fun τ ↦ ?_⟩
  have h4 : d.p % 4 ≠ 1 := by omega
  simp only [unitIn, h4, h3, ↓reduceIte, ↓reduceDIte]

theorem unitIn_of_mod_eight_eq_seven (d : PrimeData) (h7 : d.p % 8 = 7) :
    ∃ m : Fin d.n, (d.α : ZMod d.p) ^ (2 * (m : ℕ)) = 2 ∧
      ∀ τ : ℍ, d.unitIn τ = d.siegelE 0 τ ^ 24 * d.siegelE m τ ^ (-12 : ℤ) := by
  refine ⟨Classical.choose (d.exists_alpha_pow_two_mul_eq_two h7),
    Classical.choose_spec (d.exists_alpha_pow_two_mul_eq_two h7), fun τ ↦ ?_⟩
  have h4 : d.p % 4 ≠ 1 := by omega
  have h3 : d.p % 8 ≠ 3 := by omega
  simp only [unitIn, h4, ↓reduceIte]
  simp only [h3, ↓reduceDIte]
  simp only [h7, ↓reduceDIte]

/-! ### 4. Bernoulli Constants and Divisor Matrices -/

/-- The rational Bernoulli constant `a_i = (p / 2) * B_2({α^i / p})`. -/
noncomputable def bernA (d : PrimeData) (i : Fin d.n) : ℚ :=
  (d.p : ℚ) / 2 * (Polynomial.bernoulli 2).eval (Int.fract ((d.α : ℚ) ^ (i : ℕ) / d.p))

theorem bernA_def (d : PrimeData) (i : Fin d.n) :
    d.bernA i =
      (d.p : ℚ) / 2 * (Polynomial.bernoulli 2).eval (Int.fract ((d.α : ℚ) ^ (i : ℕ) / d.p)) := by
  rfl

private theorem eval_bernoulli_two (x : ℚ) :
    (Polynomial.bernoulli 2).eval x = x ^ 2 - x + 1 / 6 := by
  rw [Polynomial.bernoulli_def]
  simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two]
  ring

/-- Coercion of `bernA` to `ℝ`, expressed via `bernoulliFun 2`. -/
theorem bernA_cast_real (d : PrimeData) (i : Fin d.n) :
    (d.bernA i : ℝ) =
      (d.p : ℝ) / 2 * bernoulliFun 2 (Int.fract ((d.α : ℝ) ^ (i : ℕ) / d.p)) := by
  rw [bernA_def, eval_bernoulli_two, bernoulliFun_two]
  push_cast
  ring

/-- The shifted anti-circulant matrix `N` with first row `(a_0 - 1/12, ..., a_{n-1} - 1/12)`. -/
noncomputable def matN (d : PrimeData) : Matrix (Fin d.n) (Fin d.n) ℚ :=
  Matrix.antiCirculant (fun k ↦ d.bernA k - 1 / 12)

theorem matN_def (d : PrimeData) :
    d.matN = Matrix.antiCirculant (fun k ↦ d.bernA k - 1 / 12) := by rfl

@[simp]
theorem matN_apply (d : PrimeData) (i j : Fin d.n) :
    d.matN i j = d.bernA (i + j) - 1 / 12 := by rfl

/-- The anti-circulant matrix `M = Circ(a_0, ..., a_{n-1})`. -/
noncomputable def matM (d : PrimeData) : Matrix (Fin d.n) (Fin d.n) ℚ :=
  Matrix.antiCirculant d.bernA

theorem matM_def (d : PrimeData) :
    d.matM = Matrix.antiCirculant d.bernA := by rfl

@[simp]
theorem matM_apply (d : PrimeData) (i j : Fin d.n) :
    d.matM i j = d.bernA (i + j) := by rfl

/-- The `2n × 2n` two-block constant-coupled matrix `Bl(M, 1/12)`. -/
noncomputable def matBl (d : PrimeData) : Matrix (Fin d.n ⊕ Fin d.n) (Fin d.n ⊕ Fin d.n) ℚ :=
  Matrix.twoBlockConst d.matM (1 / 12)

theorem matBl_def (d : PrimeData) :
    d.matBl = Matrix.twoBlockConst d.matM (1 / 12) := by rfl

@[simp]
theorem matBl_apply_inl_inl (d : PrimeData) (i j : Fin d.n) :
    d.matBl (Sum.inl i) (Sum.inl j) = d.bernA (i + j) := by rfl

@[simp]
theorem matBl_apply_inl_inr (d : PrimeData) (i j : Fin d.n) :
    d.matBl (Sum.inl i) (Sum.inr j) = 1 / 12 := by rfl

@[simp]
theorem matBl_apply_inr_inl (d : PrimeData) (i j : Fin d.n) :
    d.matBl (Sum.inr i) (Sum.inl j) = 1 / 12 := by rfl

@[simp]
theorem matBl_apply_inr_inr (d : PrimeData) (i j : Fin d.n) :
    d.matBl (Sum.inr i) (Sum.inr j) = d.bernA (i + j) := by rfl

/-- The `(p - 2) × (p - 2)` upper-triangular integer exponent matrix `A` expressing
`G_0, ..., G_{n-1}, H_1, ..., H_{n-1}` in terms of `E_0, ..., E_{n-1}, F_1, ..., F_{n-1}`. -/
def matA (d : PrimeData) : Matrix (Fin (d.p - 2)) (Fin (d.p - 2)) ℤ :=
  Matrix.of fun r c ↦
    if r.1 < d.n - 1 then
      if c.1 = r.1 then 1
      else if c.1 = d.n - 1 then -(d.α ^ (2 * r.1 + 2))
      else if c.1 = d.p - 3 then (d.p : ℤ) * (d.α ^ (2 * r.1 + 2) - 1)
      else 0
    else if r.1 = d.n - 1 then
      if c.1 = d.n - 1 then (d.p : ℤ)
      else if c.1 = d.p - 3 then -d.β * (d.p : ℤ)
      else 0
    else if r.1 < d.p - 3 then
      if c.1 = r.1 then 1
      else if c.1 = d.p - 3 then
        -(d.α ^ (2 * (r.1 - d.n + 1) + 2)) +
          (d.p : ℤ) * d.β * (d.α ^ (2 * (r.1 - d.n + 1) + 2) - 1)
      else 0
    else
      if c.1 = d.p - 3 then 12 * (d.p : ℤ) else 0

theorem matA_def (d : PrimeData) :
    d.matA = Matrix.of fun r c ↦
      if r.1 < d.n - 1 then
        if c.1 = r.1 then 1
        else if c.1 = d.n - 1 then -(d.α ^ (2 * r.1 + 2))
        else if c.1 = d.p - 3 then (d.p : ℤ) * (d.α ^ (2 * r.1 + 2) - 1)
        else 0
      else if r.1 = d.n - 1 then
        if c.1 = d.n - 1 then (d.p : ℤ)
        else if c.1 = d.p - 3 then -d.β * (d.p : ℤ)
        else 0
      else if r.1 < d.p - 3 then
        if c.1 = r.1 then 1
        else if c.1 = d.p - 3 then
          -(d.α ^ (2 * (r.1 - d.n + 1) + 2)) +
            (d.p : ℤ) * d.β * (d.α ^ (2 * (r.1 - d.n + 1) + 2) - 1)
        else 0
      else
        if c.1 = d.p - 3 then 12 * (d.p : ℤ) else 0 := by rfl

/-- The `(p - 2) × (p - 2)` rational matrix `B` giving the orders of `E_0, ..., E_{n-1}, F_1, ...,
F_{n-1}` at the cusps `P_0, ..., P_{n-1}, Q_0, ..., Q_{n-2}`. -/
noncomputable def matB (d : PrimeData) : Matrix (Fin (d.p - 2)) (Fin (d.p - 2)) ℚ :=
  Matrix.of fun (r c : Fin (d.p - 2)) ↦
    if hr : r.1 < d.n then
      if hc : c.1 < d.n then d.bernA (⟨r.1, hr⟩ + ⟨c.1, hc⟩)
      else 1 / 12
    else
      if c.1 < d.n then 1 / 12
      else
        have h1 : r.1 - d.n + 1 < d.n := by have := d.two_mul_n; omega
        have h2 : c.1 - d.n < d.n := by have := d.two_mul_n; omega
        d.bernA (⟨r.1 - d.n + 1, h1⟩ + ⟨c.1 - d.n, h2⟩)

theorem matB_def (d : PrimeData) :
    d.matB = Matrix.of fun (r c : Fin (d.p - 2)) ↦
      if hr : r.1 < d.n then
        if hc : c.1 < d.n then d.bernA (⟨r.1, hr⟩ + ⟨c.1, hc⟩)
        else 1 / 12
      else
        if c.1 < d.n then 1 / 12
        else
          have h1 : r.1 - d.n + 1 < d.n := by have := d.two_mul_n; omega
          have h2 : c.1 - d.n < d.n := by have := d.two_mul_n; omega
          d.bernA (⟨r.1 - d.n + 1, h1⟩ + ⟨c.1 - d.n, h2⟩) := by rfl

/-- Integer divisor matrix `M` of size `(p - 2) × (p - 2)` whose columns give the divisor
coefficients of `G_0, ..., G_{n-1}, H_1, ..., H_{n-1}` in the basis
`P_0 - Q_{n-1}, ..., P_{n-1} - Q_{n-1}, Q_0 - Q_{n-1}, ..., Q_{n-2} - Q_{n-1}`. -/
noncomputable def matDiv (d : PrimeData) : Matrix (Fin (d.p - 2)) (Fin (d.p - 2)) ℤ :=
  Matrix.of fun r c ↦ ((d.matA.map (Int.cast : ℤ → ℚ) * d.matB) c r).num

theorem matDiv_def (d : PrimeData) :
    d.matDiv = Matrix.of fun r c ↦ ((d.matA.map (Int.cast : ℤ → ℚ) * d.matB) c r).num := by rfl

private theorem bernA_eq_int_div_p_add (d : PrimeData) (i : Fin d.n) :
    ∃ s : ℤ, d.bernA i = (s : ℚ) / d.p + (d.p : ℚ) / 12 ∧
      ((2 * s : ℤ) : ZMod d.p) = (d.α : ZMod d.p) ^ (2 * (i : ℕ)) := by
  let a : ℤ := d.α ^ (i : ℕ)
  let r : ℤ := a % (d.p : ℤ)
  have hp_pos : (0 : ℤ) < d.p := by exact_mod_cast d.hp.pos
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg a hp_pos.ne'
  have hr_lt : r < d.p := Int.emod_lt_of_pos a hp_pos
  have hfract : Int.fract ((d.α : ℚ) ^ (i : ℕ) / d.p) = (r : ℚ) / d.p := by
    have ha : ((d.α : ℚ) ^ (i : ℕ)) = (a : ℚ) := by simp [a]
    rw [ha]
    have hdiv : (a : ℚ) / d.p = (r : ℚ) / d.p + (a / (d.p : ℤ) : ℤ) := by
      have h := Int.mul_ediv_add_emod a (d.p : ℤ)
      have hq : (a : ℚ) = (d.p : ℚ) * (a / (d.p : ℤ) : ℤ) + (r : ℚ) := by exact_mod_cast h.symm
      have hpq : (d.p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.hp.ne_zero
      field_simp [hpq]; linarith
    rw [hdiv, Int.fract_add_intCast, Int.fract_eq_self.mpr]
    refine ⟨div_nonneg (by exact_mod_cast hr_nonneg) (by exact_mod_cast hp_pos.le), ?_⟩
    exact (div_lt_one (by exact_mod_cast hp_pos)).mpr (by exact_mod_cast hr_lt)
  have heven : (2 : ℤ) ∣ r * (r - d.p) := by
    rcases d.p_odd with ⟨k, hk⟩
    have hpk : (d.p : ℤ) = 2 * k + 1 := by exact_mod_cast hk
    rcases Int.even_or_odd r with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m * (r - d.p), by rw [hm]; ring⟩
    · exact ⟨r * (m - k), by rw [hm, hpk]; ring⟩
  rcases heven with ⟨s, hs⟩
  refine ⟨s, ?_, ?_⟩
  · rw [bernA_def, eval_bernoulli_two, hfract]
    have hpq : (d.p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.hp.ne_zero
    have hsq : (r : ℚ) * ((r : ℚ) - d.p) = 2 * (s : ℚ) := by exact_mod_cast hs
    field_simp [hpq]
    nlinarith [hsq]
  · have h2s : 2 * s = r * (r - d.p) := hs.symm
    rw [h2s]
    have hr_zmod : (r : ZMod d.p) = (a : ZMod d.p) := by
      rw [ZMod.intCast_eq_intCast_iff]
      exact Int.mod_modEq a d.p
    push_cast
    rw [hr_zmod, ZMod.natCast_self, sub_zero]
    simp [a, two_mul, pow_add]

private theorem exists_int_bernA_sub_pow (d : PrimeData) (i j : Fin d.n) :
    ∃ z : ℤ,
      d.bernA (i + j) - (d.α : ℚ) ^ (2 * (i : ℕ) + 2) * d.bernA (d.lastIdx + j) +
        (d.p : ℚ) * ((d.α : ℚ) ^ (2 * (i : ℕ) + 2) - 1) / 12 = (z : ℚ) := by
  obtain ⟨s₁, hs₁, hmod₁⟩ := d.bernA_eq_int_div_p_add (i + j)
  obtain ⟨s₂, hs₂, hmod₂⟩ := d.bernA_eq_int_div_p_add (d.lastIdx + j)
  have hpow_eq : (d.α : ZMod d.p) ^ (2 * ((i + j : Fin d.n) : ℕ)) =
      (d.α : ZMod d.p) ^ (2 * (i : ℕ) + 2) *
        (d.α : ZMod d.p) ^ (2 * ((d.lastIdx + j : Fin d.n) : ℕ)) := by
    have hpow_mod (x : ℕ) : (d.α : ZMod d.p) ^ (2 * (x % d.n)) = (d.α : ZMod d.p) ^ (2 * x) := by
      have hdiv := Nat.div_add_mod x d.n
      have h2 : 2 * x = (d.p - 1) * (x / d.n) + 2 * (x % d.n) := by
        calc 2 * x = 2 * (d.n * (x / d.n) + x % d.n) := by rw [hdiv]
          _ = (2 * d.n) * (x / d.n) + 2 * (x % d.n) := by ring
          _ = (d.p - 1) * (x / d.n) + 2 * (x % d.n) := by rw [d.two_mul_n]
      calc (d.α : ZMod d.p) ^ (2 * (x % d.n))
          = 1 ^ (x / d.n) * (d.α : ZMod d.p) ^ (2 * (x % d.n)) := by rw [one_pow, one_mul]
        _ = ((d.α : ZMod d.p) ^ (d.p - 1)) ^ (x / d.n) * (d.α : ZMod d.p) ^ (2 * (x % d.n)) := by
          rw [d.hα.pow_eq_one]
        _ = (d.α : ZMod d.p) ^ (2 * x) := by rw [← pow_mul, ← pow_add, ← h2]
    simp only [Fin.val_add, val_lastIdx, hpow_mod]
    rw [← pow_add]
    have hexp : 2 * (i : ℕ) + 2 + 2 * (d.n - 1 + (j : ℕ)) =
        (d.p - 1) + 2 * ((i : ℕ) + (j : ℕ)) := by
      have := d.two_mul_n; have := d.n_pos; omega
    rw [hexp, pow_add, d.hα.pow_eq_one, one_mul]
  have hz : ((2 * (s₁ - d.α ^ (2 * (i : ℕ) + 2) * s₂) : ℤ) : ZMod d.p) = 0 := by
    push_cast
    have h1 : (2 : ZMod d.p) * (s₁ : ZMod d.p) = (d.α : ZMod d.p) ^ (2 * ((i + j : Fin d.n) : ℕ)) :=
      by simpa using hmod₁
    have h2 : (2 : ZMod d.p) * (s₂ : ZMod d.p) =
        (d.α : ZMod d.p) ^ (2 * ((d.lastIdx + j : Fin d.n) : ℕ)) := by
      simpa using hmod₂
    calc (2 : ZMod d.p) * ((s₁ : ZMod d.p) - (d.α : ZMod d.p) ^ (2 * (i : ℕ) + 2) * (s₂ : ZMod d.p))
        = (2 * (s₁ : ZMod d.p)) - (d.α : ZMod d.p) ^ (2 * (i : ℕ) + 2) * (2 * (s₂ : ZMod d.p)) := by
          ring
      _ = 0 := by rw [h1, h2, hpow_eq, sub_self]
  have h2ne : (2 : ZMod d.p) ≠ 0 := by
    intro h0
    have hdvd : d.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 d.p).mp (by simpa)
    have : d.p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have := d.hp5; omega
  have hz' : ((s₁ - d.α ^ (2 * (i : ℕ) + 2) * s₂ : ℤ) : ZMod d.p) = 0 := by
    push_cast at hz ⊢
    exact (mul_eq_zero.mp hz).resolve_left h2ne
  obtain ⟨z, hz_eq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz'
  refine ⟨z, ?_⟩
  rw [hs₁, hs₂]
  have hpq : (d.p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.hp.ne_zero
  have hzq : (s₁ : ℚ) - (d.α : ℚ) ^ (2 * (i : ℕ) + 2) * (s₂ : ℚ) = (d.p : ℚ) * (z : ℚ) := by
    exact_mod_cast hz_eq
  field_simp [hpq]
  linarith [hzq]

private theorem matB_lt_lt (d : PrimeData) {r c : Fin (d.p - 2)} (hr : r.1 < d.n)
    (hc : c.1 < d.n) : d.matB r c = d.bernA (⟨r.1, hr⟩ + ⟨c.1, hc⟩) := by
  simp only [matB_def, Matrix.of_apply, hr, hc, ↓reduceDIte]

private theorem matB_lt_ge (d : PrimeData) {r c : Fin (d.p - 2)} (hr : r.1 < d.n)
    (hc : ¬ c.1 < d.n) : d.matB r c = 1 / 12 := by
  simp only [matB_def, Matrix.of_apply, hr, hc, ↓reduceDIte]

private theorem matB_ge_lt (d : PrimeData) {r c : Fin (d.p - 2)} (hr : ¬ r.1 < d.n)
    (hc : c.1 < d.n) : d.matB r c = 1 / 12 := by
  simp only [matB_def, Matrix.of_apply, hr, hc, ↓reduceDIte, ↓reduceIte]

private theorem matB_ge_ge (d : PrimeData) {r c : Fin (d.p - 2)} (hr : ¬ r.1 < d.n)
    (hc : ¬ c.1 < d.n) :
    d.matB r c =
      d.bernA (⟨r.1 - d.n + 1, by have := d.two_mul_n; omega⟩ +
        ⟨c.1 - d.n, by have := d.two_mul_n; omega⟩) := by
  simp only [matB_def, Matrix.of_apply, hr, hc, ↓reduceDIte, ↓reduceIte]

/-- Every entry of `(matA * matB)ᵀ` is an integer, so casting `matDiv` to `ℚ` recovers
`(matA.map Int.cast * matB)ᵀ`. -/
theorem matDiv_map_ratCast (d : PrimeData) :
    d.matDiv.map (Int.cast : ℤ → ℚ) = (d.matA.map (Int.cast : ℤ → ℚ) * d.matB)ᵀ := by
  ext r c
  rw [Matrix.map_apply, matDiv_def, Matrix.of_apply, Matrix.transpose_apply]
  suffices h : ∃ z : ℤ, (d.matA.map (Int.cast : ℤ → ℚ) * d.matB) c r = (z : ℚ) by
    rcases h with ⟨z, hz⟩
    rw [hz]; simp
  have hlast_lt : d.n - 1 < d.p - 2 := by have := d.two_mul_n; have := d.two_le_n; omega
  have htop_lt : d.p - 3 < d.p - 2 := by have := d.hp5; omega
  let idxLast : Fin (d.p - 2) := ⟨d.n - 1, hlast_lt⟩
  let idxTop : Fin (d.p - 2) := ⟨d.p - 3, htop_lt⟩
  have hne_lt : idxLast ≠ idxTop := by
    intro h; have := congrArg Fin.val h; dsimp [idxLast, idxTop] at this
    have := d.two_mul_n; have := d.two_le_n; omega
  have htop_ge_n : ¬ (idxTop.1 < d.n) := by
    dsimp [idxTop]; have := d.two_mul_n; have := d.two_le_n; omega
  have hlast_lt_n : idxLast.1 < d.n := Nat.sub_lt d.n_pos Nat.one_pos
  have hidxTop_sub : ∀ (hr : ¬ r.1 < d.n),
      (⟨idxTop.1 - d.n + 1, by dsimp [idxTop]; have := d.two_mul_n; omega⟩ : Fin d.n) =
        d.lastIdx := by
    intro _; apply Fin.ext; dsimp [idxTop]; rw [val_lastIdx]
    have := d.two_mul_n; have := d.two_le_n; omega
  have hidxLast_eq : (⟨idxLast.1, hlast_lt_n⟩ : Fin d.n) = d.lastIdx := by
    apply Fin.ext; dsimp [idxLast]; rw [val_lastIdx]
  rw [Matrix.mul_apply]
  have hsum_eval : ∀ (f : Fin (d.p - 2) → ℚ),
      (∀ k, k ≠ c → k ≠ idxLast → k ≠ idxTop → f k = 0) →
      (c = idxTop → f idxLast = 0) →
      (∑ k : Fin (d.p - 2), f k) =
        if c = idxTop then f idxTop
        else if c = idxLast then f idxLast + f idxTop
        else f c + f idxLast + f idxTop := by
    intro f hf htop_last
    split_ifs with h1 h2
    · rw [Finset.sum_eq_single idxTop]
      · intro k _ hk
        by_cases hkl : k = idxLast
        · rw [hkl]; exact htop_last h1
        · exact hf k (by rw [h1]; exact hk) hkl hk
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idxLast),
        Finset.sum_eq_single idxTop]
      · intro k hk hkt
        exact hf k (by rw [h2]; exact (Finset.mem_erase.mp hk).1)
          (Finset.mem_erase.mp hk).1 hkt
      · intro hm; exact absurd (Finset.mem_erase.mpr ⟨hne_lt.symm, Finset.mem_univ _⟩) hm
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm h2, Finset.mem_univ _⟩),
        Finset.sum_eq_single idxTop]
      · ring
      · intro k hk hkt
        have hk1 := Finset.mem_erase.mp hk
        have hk2 := Finset.mem_erase.mp hk1.2
        exact hf k hk2.1 hk1.1 hkt
      · intro hm
        exact absurd (Finset.mem_erase.mpr ⟨hne_lt.symm,
          Finset.mem_erase.mpr ⟨Ne.symm h1, Finset.mem_univ _⟩⟩) hm
  have hsupp : ∀ k : Fin (d.p - 2), k ≠ c → k ≠ idxLast → k ≠ idxTop →
      (d.matA.map (Int.cast : ℤ → ℚ)) c k * d.matB k r = 0 := by
    intro k hkc hkl hkt
    have h1 : k.1 ≠ c.1 := fun h ↦ hkc (Fin.ext h)
    have h2 : k.1 ≠ d.n - 1 := fun h ↦ hkl (Fin.ext h)
    have h3 : k.1 ≠ d.p - 3 := fun h ↦ hkt (Fin.ext h)
    simp [matA_def, h1, h2, h3]
  have htop_last : c = idxTop →
      (d.matA.map (Int.cast : ℤ → ℚ)) c idxLast * d.matB idxLast r = 0 := by
    intro hc_eq
    subst hc_eq
    have h1 : ¬ d.p - 3 < d.n - 1 := by have := d.two_mul_n; have := d.two_le_n; omega
    have h2 : d.p - 3 ≠ d.n - 1 := by have := d.two_mul_n; have := d.two_le_n; omega
    have h3 : d.n - 1 ≠ d.p - 3 := h2.symm
    simp [matA_def, idxTop, idxLast, h1, h2, h3]
  rw [hsum_eval _ hsupp htop_last]
  obtain ⟨q1, hq1⟩ := d.twelve_dvd_p_sub_beta
  obtain ⟨q2, hq2⟩ := d.twelve_dvd_p_mul_beta_sub_one
  obtain ⟨q3, hq3⟩ := d.twelve_dvd_p_sq_sub_one
  have hq1' : (d.p : ℚ) - (d.β : ℚ) = 12 * (q1 : ℚ) := by exact_mod_cast hq1
  have hq2' : (d.p : ℚ) * (d.β : ℚ) - 1 = 12 * (q2 : ℚ) := by exact_mod_cast hq2
  have hq3' : (d.p : ℚ) ^ 2 - 1 = 12 * (q3 : ℚ) := by exact_mod_cast hq3
  have hβ : (d.β : ℚ) = (d.p : ℚ) - 12 * (q1 : ℚ) := by linarith [hq1']
  have hp2 : (d.p : ℚ) ^ 2 = 12 * (q3 : ℚ) + 1 := by linarith [hq3']
  split_ifs with hc_top hc_last
  · subst hc_top
    have hcA : (d.matA.map (Int.cast : ℤ → ℚ)) idxTop idxTop = 12 * (d.p : ℚ) := by
      have : ¬ (d.p - 3 < d.n - 1) := by have := d.two_mul_n; have := d.two_le_n; omega
      have : ¬ (d.p - 3 = d.n - 1) := by have := d.two_mul_n; have := d.two_le_n; omega
      simp [matA_def, idxTop, ‹¬ (d.p - 3 < d.n - 1)›, ‹¬ (d.p - 3 = d.n - 1)›]
    rw [hcA]
    by_cases hr : r.1 < d.n
    · rw [d.matB_ge_lt htop_ge_n hr]; exact ⟨d.p, by push_cast; ring⟩
    · rw [d.matB_ge_ge htop_ge_n hr, hidxTop_sub hr]
      obtain ⟨s, hs, -⟩ :=
        d.bernA_eq_int_div_p_add (d.lastIdx + ⟨r.1 - d.n, by have := d.two_mul_n; omega⟩)
      rw [hs]
      have hpq : (d.p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.hp.ne_zero
      refine ⟨12 * s + (d.p : ℤ) ^ 2, ?_⟩
      push_cast; field_simp [hpq]
  · subst hc_last
    have hAl : (d.matA.map (Int.cast : ℤ → ℚ)) idxLast idxLast = (d.p : ℚ) := by
      simp [matA_def, idxLast]
    have hAt : (d.matA.map (Int.cast : ℤ → ℚ)) idxLast idxTop = -(d.β : ℚ) * (d.p : ℚ) := by
      have : d.p - 3 ≠ d.n - 1 := by have := d.two_mul_n; have := d.two_le_n; omega
      simp [matA_def, idxLast, idxTop, this]
    rw [hAl, hAt]
    by_cases hr : r.1 < d.n
    · rw [d.matB_lt_lt hlast_lt_n hr, hidxLast_eq, d.matB_ge_lt htop_ge_n hr]
      obtain ⟨s, hs, -⟩ := d.bernA_eq_int_div_p_add (d.lastIdx + ⟨r.1, hr⟩)
      rw [hs]
      have hpq : (d.p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.hp.ne_zero
      refine ⟨s + (d.p : ℤ) * q1, ?_⟩
      push_cast; field_simp [hpq]; rw [hβ]; ring
    · rw [d.matB_lt_ge hlast_lt_n hr, d.matB_ge_ge htop_ge_n hr, hidxTop_sub hr]
      obtain ⟨s, hs, -⟩ :=
        d.bernA_eq_int_div_p_add (d.lastIdx + ⟨r.1 - d.n, by have := d.two_mul_n; omega⟩)
      rw [hs]
      have hpq : (d.p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.hp.ne_zero
      refine ⟨-d.β * s - (d.p : ℤ) * q2, ?_⟩
      push_cast; field_simp [hpq]
      linear_combination -(d.p : ℚ) * hq2'
  · by_cases hc_lt : c.1 < d.n - 1
    · have hc_lt_n : c.1 < d.n := by omega
      have hAc : (d.matA.map (Int.cast : ℤ → ℚ)) c c = 1 := by
        simp [matA_def, hc_lt]
      have hAl : (d.matA.map (Int.cast : ℤ → ℚ)) c idxLast = -((d.α : ℚ) ^ (2 * c.1 + 2)) := by
        have : d.n - 1 ≠ c.1 := by omega
        simp [matA_def, idxLast, hc_lt, this]
      have hAt : (d.matA.map (Int.cast : ℤ → ℚ)) c idxTop =
          (d.p : ℚ) * ((d.α : ℚ) ^ (2 * c.1 + 2) - 1) := by
        have h1 : d.p - 3 ≠ c.1 := by have := d.two_mul_n; omega
        have h2 : d.p - 3 ≠ d.n - 1 := by have := d.two_mul_n; have := d.two_le_n; omega
        simp [matA_def, idxTop, hc_lt, h1, h2]
      rw [hAc, hAl, hAt]
      by_cases hr : r.1 < d.n
      · rw [d.matB_lt_lt hc_lt_n hr, d.matB_lt_lt hlast_lt_n hr, hidxLast_eq,
          d.matB_ge_lt htop_ge_n hr]
        obtain ⟨z, hz⟩ := d.exists_int_bernA_sub_pow ⟨c.1, hc_lt_n⟩ ⟨r.1, hr⟩
        refine ⟨z, ?_⟩
        dsimp only at hz
        linarith
      · rw [d.matB_lt_ge hc_lt_n hr, d.matB_lt_ge hlast_lt_n hr, d.matB_ge_ge htop_ge_n hr,
          hidxTop_sub hr]
        obtain ⟨s, hs, -⟩ :=
          d.bernA_eq_int_div_p_add (d.lastIdx + ⟨r.1 - d.n, by have := d.two_mul_n; omega⟩)
        rw [hs]
        have hpq : (d.p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.hp.ne_zero
        refine ⟨(d.α ^ (2 * c.1 + 2) - 1) * (s + q3), ?_⟩
        push_cast; field_simp [hpq]; rw [hp2]; ring
    · have hc_ge : d.n ≤ c.1 := by
        have : c.1 ≠ d.n - 1 := fun h ↦ hc_last (Fin.ext h)
        omega
      have hc_not_lt_n : ¬ c.1 < d.n := by omega
      have hc_lt_top : c.1 < d.p - 3 := by
        have : c.1 ≠ d.p - 3 := fun h ↦ hc_top (Fin.ext h)
        omega
      let ic : Fin d.n := ⟨c.1 - d.n + 1, by have := d.two_mul_n; omega⟩
      have hAc : (d.matA.map (Int.cast : ℤ → ℚ)) c c = 1 := by
        have hne : c.1 ≠ d.n - 1 := by have := d.n_pos; omega
        simp [matA_def, hc_lt, hne, hc_lt_top]
      have hAl : (d.matA.map (Int.cast : ℤ → ℚ)) c idxLast = 0 := by
        have hne1 : c.1 ≠ d.n - 1 := by have := d.n_pos; omega
        have hne2 : d.n - 1 ≠ c.1 := by have := d.n_pos; omega
        have hne3 : d.n - 1 ≠ d.p - 3 := by have := d.two_mul_n; have := d.two_le_n; omega
        simp [matA_def, idxLast, hc_lt, hne1, hc_lt_top, hne2, hne3]
      have hAt : (d.matA.map (Int.cast : ℤ → ℚ)) c idxTop =
          -((d.α : ℚ) ^ (2 * (ic : ℕ) + 2)) +
            (d.p : ℚ) * (d.β : ℚ) * ((d.α : ℚ) ^ (2 * (ic : ℕ) + 2) - 1) := by
        have hne1 : c.1 ≠ d.n - 1 := by have := d.n_pos; omega
        have hne2 : d.p - 3 ≠ c.1 := by omega
        simp [matA_def, idxTop, hc_lt, hne1, hc_lt_top, hne2, ic]
      rw [hAc, hAl, hAt, zero_mul, add_zero]
      by_cases hr : r.1 < d.n
      · rw [d.matB_ge_lt hc_not_lt_n hr, d.matB_ge_lt htop_ge_n hr]
        refine ⟨(d.α ^ (2 * (ic : ℕ) + 2) - 1) * q2, ?_⟩
        push_cast
        calc 1 * (1 / 12 : ℚ) +
              (-((d.α : ℚ) ^ (2 * ic.1 + 2)) +
                (d.p : ℚ) * d.β * ((d.α : ℚ) ^ (2 * ic.1 + 2) - 1)) * (1 / 12)
            = (((d.p : ℚ) * d.β - 1) * ((d.α : ℚ) ^ (2 * ic.1 + 2) - 1)) / 12 := by ring
          _ = (12 * (q2 : ℚ) * ((d.α : ℚ) ^ (2 * ic.1 + 2) - 1)) / 12 := by rw [hq2']
          _ = ((d.α : ℚ) ^ (2 * ic.1 + 2) - 1) * q2 := by ring
      · rw [d.matB_ge_ge hc_not_lt_n hr, d.matB_ge_ge htop_ge_n hr, hidxTop_sub hr]
        let jr : Fin d.n := ⟨r.1 - d.n, by have := d.two_mul_n; omega⟩
        obtain ⟨z, hz⟩ := d.exists_int_bernA_sub_pow ic jr
        obtain ⟨s, hs, -⟩ := d.bernA_eq_int_div_p_add (d.lastIdx + jr)
        have hpq : (d.p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.hp.ne_zero
        refine ⟨z + d.β * (d.α ^ (2 * (ic : ℕ) + 2) - 1) * s +
            (d.p : ℤ) * (d.α ^ (2 * (ic : ℕ) + 2) - 1) * q2, ?_⟩
        have hcomb : d.bernA (ic + jr) +
            (-((d.α : ℚ) ^ (2 * (ic : ℕ) + 2)) +
              (d.p : ℚ) * (d.β : ℚ) * ((d.α : ℚ) ^ (2 * (ic : ℕ) + 2) - 1)) *
              d.bernA (d.lastIdx + jr) =
            (d.bernA (ic + jr) - (d.α : ℚ) ^ (2 * (ic : ℕ) + 2) * d.bernA (d.lastIdx + jr) +
              (d.p : ℚ) * ((d.α : ℚ) ^ (2 * (ic : ℕ) + 2) - 1) / 12) +
            (d.p : ℚ) * (d.β : ℚ) * ((d.α : ℚ) ^ (2 * (ic : ℕ) + 2) - 1) *
              ((s : ℚ) / d.p + (d.p : ℚ) / 12) -
            (d.p : ℚ) * ((d.α : ℚ) ^ (2 * (ic : ℕ) + 2) - 1) / 12 := by
          rw [← hs]; ring
        rw [show (1 : ℚ) * d.bernA (ic + jr) = d.bernA (ic + jr) from one_mul _]
        rw [hcomb, hz]
        push_cast
        field_simp [hpq]
        calc (z : ℚ) * 12 +
              (d.β : ℚ) * ((d.α : ℚ) ^ (2 * ic.1 + 2) - 1) * ((s : ℚ) * 12 + d.p ^ 2) -
              (d.p : ℚ) * ((d.α : ℚ) ^ (2 * ic.1 + 2) - 1)
            = 12 * (z : ℚ) + 12 * (d.β : ℚ) * ((d.α : ℚ) ^ (2 * ic.1 + 2) - 1) * (s : ℚ) +
                ((d.p : ℚ) * d.β - 1) * (d.p : ℚ) * ((d.α : ℚ) ^ (2 * ic.1 + 2) - 1) := by ring
          _ = 12 * ((z : ℚ) + (d.β : ℚ) * ((d.α : ℚ) ^ (2 * ic.1 + 2) - 1) * (s : ℚ) +
                (d.p : ℚ) * ((d.α : ℚ) ^ (2 * ic.1 + 2) - 1) * (q2 : ℚ)) := by
              rw [hq2']; ring

end PrimeData

/-! ### 5. Cuspidal Divisor and Modular Unit Groups -/

/-- The group `Div_c(p)` of degree-zero divisors on `X₁(p)` supported on cusps. -/
noncomputable abbrev Div_c (d : PrimeData) : AddSubgroup (WeilDivisor (X1 d.p)) :=
  ModularForm.cuspidalDivisors (CongruenceSubgroup.Gamma1 d.p)

theorem Div_c_def (d : PrimeData) :
    Div_c d = ModularForm.cuspidalDivisors (CongruenceSubgroup.Gamma1 d.p) := by rfl

theorem mem_Div_c (d : PrimeData) {D : WeilDivisor (X1 d.p)} :
    D ∈ Div_c d ↔ WeilDivisor.degree D = 0 ∧
      (D.support : Set (X1 d.p)) ⊆ Set.range Subgroup.CompactifiedQuotient.ofCusp :=
  ModularForm.mem_cuspidalDivisors

/-- The group `F(p)` of modular units on `X₁(p)`. -/
noncomputable abbrev F_p (d : PrimeData) : Subgroup (MeromorphicFunction (X1 d.p))ˣ :=
  ModularForm.modularUnitSubgroup (CongruenceSubgroup.Gamma1 d.p)

theorem F_p_def (d : PrimeData) :
    F_p d = ModularForm.modularUnitSubgroup (CongruenceSubgroup.Gamma1 d.p) := by rfl

/-- The subgroup `Div_c^∞(p)` of degree-zero cuspidal divisors supported on `P_0, ..., P_{n-1}`. -/
noncomputable def Div_c_infty (d : PrimeData) : AddSubgroup (Div_c d) where
  carrier :=
    {D : Div_c d | ((D : WeilDivisor (X1 d.p)).support : Set (X1 d.p)) ⊆ Set.range d.pointP}
  zero_mem' := fun _ hx ↦ by simp [Finsupp.support_zero] at hx
  add_mem' {D E} hD hE := by
    classical
    refine (Finset.coe_subset.mpr Finsupp.support_add).trans ?_
    rw [Finset.coe_union]
    exact Set.union_subset hD hE
  neg_mem' {D} hD := by
    change (((-D : Div_c d) : WeilDivisor (X1 d.p)).support : Set (X1 d.p)) ⊆
      Set.range d.pointP
    rw [AddSubgroup.coe_neg, Finsupp.support_neg]
    exact hD

@[simp]
theorem mem_Div_c_infty (d : PrimeData) {D : Div_c d} :
    D ∈ Div_c_infty d ↔
      ((D : WeilDivisor (X1 d.p)).support : Set (X1 d.p)) ⊆ Set.range d.pointP :=
  Iff.rfl

/-- The subgroup `F^∞(p)` of modular units whose divisor lies in `Div_c^∞(p)`. -/
noncomputable def F_infty (d : PrimeData) : Subgroup (F_p d) where
  carrier := {u : F_p d |
    ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p) (Additive.ofMul u) ∈
      Div_c_infty d}
  one_mem' := by
    change ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p) 0 ∈ Div_c_infty d
    rw [map_zero]
    exact (Div_c_infty d).zero_mem
  mul_mem' {u v} hu hv := by
    change ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
      (Additive.ofMul u + Additive.ofMul v) ∈ Div_c_infty d
    rw [map_add]
    exact (Div_c_infty d).add_mem hu hv
  inv_mem' {u} hu := by
    change ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
      (-Additive.ofMul u) ∈ Div_c_infty d
    rw [map_neg]
    exact (Div_c_infty d).neg_mem hu

@[simp]
theorem mem_F_infty (d : PrimeData) {u : F_p d} :
    u ∈ F_infty d ↔
      ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p) (Additive.ofMul u) ∈
        Div_c_infty d :=
  Iff.rfl

/-- The subgroup of principal cuspidal divisors `div(F(p)) ≤ Div_c(p)`. -/
noncomputable abbrev principalDiv_c (d : PrimeData) : AddSubgroup (Div_c d) :=
  (ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)).range

theorem principalDiv_c_def (d : PrimeData) :
    principalDiv_c d =
      (ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)).range := by rfl

/-- The cuspidal group `C₁(p) = Div_c(p) / div(F(p))`. -/
abbrev C_1 (d : PrimeData) : Type :=
  Div_c d ⧸ principalDiv_c d

end Papers.arxiv_2502_04084
