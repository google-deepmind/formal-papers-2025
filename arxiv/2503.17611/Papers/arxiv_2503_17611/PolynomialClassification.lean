module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhixon Macías, "On continuous polynomials
   of the Macías space", arXiv:2503.17611 (arXiv:2503.17611v2),
   https://arxiv.org/abs/2503.17611v2. Original paper copyright (c) 2025 Jhixon Macías, licensed
   under Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2503_17611.CongruenceContinuity

import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination

/-!
# Classification of Continuous Polynomials on the Macías Space

This module proves that the only continuous polynomials on the Macías space `MaciasSpace` (`M(ℕ)`)
are the monomials `a x^n` with `a : ℕ+` and `n : ℕ` (including constant polynomials when `n = 0`):

1. **Positive families**: continuity of constant polynomials (`continuous_const_poly`), pure powers
   `x^n` (`continuous_monic_pow_poly`), products of continuous polynomials (`continuous_mul_poly`,
   `continuous_mul_of_continuous`), and arbitrary positive monomials `a x^n`
   (`continuous_monomial_poly`), together with positive exponential functions `a^x`
   (`continuous_const_pow`).
2. **Discontinuity obstructions**: multiplying a discontinuous polynomial by `x^k` preserves
   discontinuity (`not_continuous_pow_mul_of_not_continuous`), and any polynomial with `a₀ ≠ 0`
   and at least one `aᵢ ≠ 0` (`i ≥ 1`) is discontinuous (`not_continuous_of_coeff_zero_ne_zero`).
3. **Complete classification theorem**: a nonzero polynomial `f : Polynomial ℕ` induces a continuous
   map on `MaciasSpace` if and only if `f = Polynomial.C a * Polynomial.X ^ n` for some `a : ℕ+`
   and `n : ℕ` (`continuous_poly_iff_exists_monomial`), answering the main classification question.
4. **Shifted exponential maps**: exact continuity characterization `continuous_shifted_exp_iff`
   for `x ↦ a^x + b` (`a, b : ℕ+`), proving continuity if and only if `a = 1`, along with the
   `a = 1, b = 2` counterexample and congruence-preservation counterexample to the Section 4
   remark.

## Main declarations

- `Papers.arxiv_2503_17611.continuous_const_poly`
- `Papers.arxiv_2503_17611.continuous_monic_pow_poly`
- `Papers.arxiv_2503_17611.continuous_mul_poly`
- `Papers.arxiv_2503_17611.continuous_mul_of_continuous`
- `Papers.arxiv_2503_17611.continuous_monomial_poly`
- `Papers.arxiv_2503_17611.not_continuous_pow_mul_of_not_continuous`
- `Papers.arxiv_2503_17611.not_continuous_of_coeff_zero_ne_zero`
- `Papers.arxiv_2503_17611.continuous_poly_iff_exists_monomial`
- `Papers.arxiv_2503_17611.continuous_const_pow`
- `Papers.arxiv_2503_17611.shiftedExpMap`
- `Papers.arxiv_2503_17611.continuous_shifted_exp_iff`
- `Papers.arxiv_2503_17611.continuous_one_pow_add_two`
- `Papers.arxiv_2503_17611.not_congruence_preserving_two_pow_add_one`

## Source correspondence

- Specification file: `refcon.tex` (`arXiv:2503.17611v2`):
  - `\label{lem4}`: `continuous_const_poly`.
  - `\label{lem5}`: `continuous_monic_pow_poly`.
  - `\label{lemextra}`: `continuous_mul_poly`.
  - `\label{cor2}`: `continuous_monomial_poly`.
  - `\label{ques1}`, `\label{thcontinuo}`: `continuous_poly_iff_exists_monomial`.
  - `\label{lem7}`: `not_continuous_pow_mul_of_not_continuous`.
  - `\label{lem8}`: `not_continuous_of_coeff_zero_ne_zero`.
  - Section 4 (`Final comment`): `continuous_const_pow`, `shiftedExpMap`,
    `continuous_shifted_exp_iff`, `continuous_one_pow_add_two`,
    `not_congruence_preserving_two_pow_add_one`.

## Formalization Notes

See `README.md#formalization-notes` for a statement discrepancy in Section 4 (`refcon.tex`,
`arXiv:2503.17611v2`) regarding shifted exponential functions $x \mapsto a^x + b$ at $a = 1$
and the congruence-preservation condition of `\label{thfinal}`.
-/

@[expose] public section

namespace Papers.arxiv_2503_17611

open Set Topology

/-! ### Private Arithmetic Helpers -/

private lemma coeff_zero_le_eval_one (g : Polynomial ℕ) : g.coeff 0 ≤ g.eval 1 := by
  by_cases h0 : 0 ∈ g.support
  · rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    simpa only [one_pow, mul_one] using
      Finset.single_le_sum (fun k _ ↦ Nat.zero_le (g.coeff k)) h0
  · simp [Polynomial.notMem_support_iff.mp h0]

private lemma eval_zero_nat (p : Polynomial ℕ) : p.eval 0 = p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => cases n <;> simp

private lemma dvd_coeff_zero_of_dvd_of_dvd_eval (g : Polynomial ℕ) {p x : ℕ}
    (hpx : p ∣ x) (hpg : p ∣ g.eval x) : p ∣ g.coeff 0 := by
  let gℤ : Polynomial ℤ := g.map (Nat.castRingHom ℤ)
  have hsub : (x : ℤ) - 0 ∣ gℤ.eval (x : ℤ) - gℤ.eval 0 :=
    Polynomial.sub_dvd_eval_sub (x : ℤ) 0 gℤ
  have heval_x : gℤ.eval (x : ℤ) = ((g.eval x : ℕ) : ℤ) := by
    simp [gℤ]
  have heval_0 : gℤ.eval 0 = ((g.coeff 0 : ℕ) : ℤ) := by
    simp [gℤ, eval_zero_nat]
  rw [sub_zero, heval_x, heval_0] at hsub
  have hdiff : (p : ℤ) ∣ ((g.eval x : ℕ) : ℤ) - ((g.coeff 0 : ℕ) : ℤ) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hpx) hsub
  have h0 : (p : ℤ) ∣ ((g.coeff 0 : ℕ) : ℤ) := by
    have h1 := dvd_sub (Int.natCast_dvd_natCast.mpr hpg) hdiff
    rwa [sub_sub_cancel] at h1
  exact Int.natCast_dvd_natCast.mp h0

private lemma not_continuous_pow_mul_of_pos_deg_coeff_zero_ne_zero (m : ℕ)
    (g : Polynomial ℕ) (hg_pos : 0 < g.natDegree) (hg0 : g.coeff 0 ≠ 0) :
    ¬ Continuous (polyMap ((Polynomial.X : Polynomial ℕ) ^ m * g)
      (mul_ne_zero (pow_ne_zero m Polynomial.X_ne_zero) (fun h ↦ hg0 (by simp [h])))) := by
  have hg : g ≠ 0 := fun h ↦ hg0 (by simp [h])
  have hxm : (Polynomial.X : Polynomial ℕ) ^ m ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
  have hprod : (Polynomial.X : Polynomial ℕ) ^ m * g ≠ 0 := mul_ne_zero hxm hg
  intro hcont
  obtain ⟨p, ⟨hp, n, _, hpdvd⟩, hgt⟩ :=
    (schur_prime_divisors_infinite g hg_pos).exists_gt (g.eval 1)
  have hS := ((continuous_poly_iff _ hprod).mp hcont) p hp
  let pPos : ℕ+ := ⟨p, hp.pos⟩
  let S : Set MaciasSpace :=
    polyMap ((Polynomial.X : Polynomial ℕ) ^ m * g) hprod ⁻¹' MaciasSpace.sigma pPos
  let y : MaciasSpace := MaciasSpace.ofNat (n.val + p) (by omega)
  have hmod : y.natVal ≡ (⟨n⟩ : MaciasSpace).natVal [MOD p] := by
    simp [y, Nat.ModEq, Nat.add_mod_right]
  have hmod_g : (polyMap g hg y).natVal ≡ (polyMap g hg ⟨n⟩).natVal [MOD p] :=
    polyMap_modEq g hg pPos y ⟨n⟩ hmod
  have hpdvd_g : p ∣ g.eval (n.val + p) :=
    (Nat.ModEq.dvd_iff hmod_g dvd_rfl).mpr hpdvd
  have hy_not_S : y ∉ S := by
    intro hyS
    rw [Set.mem_preimage, MaciasSpace.mem_sigma_iff, natVal_polyMap, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, MaciasSpace.natVal_ofNat, PNat.mk_coe] at hyS
    exact hp.not_dvd_one (hyS.gcd_eq_one ▸
      Nat.dvd_gcd dvd_rfl (dvd_mul_of_dvd_right hpdvd_g _))
  have h1S : (1 : MaciasSpace) ∈ S := by
    have h1_cop : Nat.Coprime p (g.eval 1) := by
      refine hp.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      have h1_pos : 0 < g.eval 1 := eval_pos_of_ne_zero g hg Nat.one_pos
      exact absurd (Nat.le_of_dvd h1_pos hd) (not_le_of_gt hgt)
    rw [Set.mem_preimage, MaciasSpace.mem_sigma_iff, natVal_polyMap, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, MaciasSpace.natVal_one, one_pow, one_mul,
      PNat.mk_coe]
    exact h1_cop
  have hS_sigma : S = MaciasSpace.sigma pPos := by
    rcases hS with h1 | h2 | h3
    · exact h1
    · exfalso
      have hyS : y ∈ S := by
        change y ∈ polyMap ((Polynomial.X : Polynomial ℕ) ^ m * g) hprod ⁻¹' MaciasSpace.sigma pPos
        rw [h2]
        exact Set.mem_univ _
      exact hy_not_S hyS
    · exfalso
      change (1 : MaciasSpace) ∈
        polyMap ((Polynomial.X : Polynomial ℕ) ^ m * g) hprod ⁻¹' MaciasSpace.sigma pPos at h1S
      rw [h3] at h1S
      exact h1S
  have hy_not_σ : y ∉ MaciasSpace.sigma pPos := hS_sigma ▸ hy_not_S
  have hpy : p ∣ n.val + p := by
    by_contra hndvd
    exact hy_not_σ (hp.coprime_iff_not_dvd.mpr hndvd)
  have hpdvd_g0 : p ∣ g.coeff 0 := dvd_coeff_zero_of_dvd_of_dvd_eval g hpy hpdvd_g
  have hle0 : g.coeff 0 ≤ g.eval 1 := coeff_zero_le_eval_one g
  have hp_le : p ≤ g.coeff 0 := Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) hpdvd_g0
  omega

/-! ### Continuous Polynomial Families -/

/-- Every constant positive integer polynomial is continuous in `MaciasSpace`. -/
theorem continuous_const_poly (a : ℕ+) :
    Continuous (polyMap (Polynomial.C (a : ℕ)) (Polynomial.C_ne_zero.mpr a.ne_zero)) := by
  have heq : polyMap (Polynomial.C (a : ℕ)) (Polynomial.C_ne_zero.mpr a.ne_zero) =
      fun _ ↦ MaciasSpace.ofNat (a : ℕ) a.pos := by
    funext x
    apply MaciasSpace.natVal_injective
    simp
  rw [heq]
  exact continuous_const

/-- Every pure monomial `x^n` (`n : ℕ`) is continuous in `MaciasSpace`. -/
theorem continuous_monic_pow_poly (n : ℕ) :
    Continuous (polyMap ((Polynomial.X : Polynomial ℕ) ^ n)
      (pow_ne_zero n Polynomial.X_ne_zero)) := by
  rw [continuous_poly_iff]
  intro p hp
  let pPos : ℕ+ := ⟨p, hp.pos⟩
  change polyMap ((Polynomial.X : Polynomial ℕ) ^ n) _ ⁻¹' MaciasSpace.sigma pPos =
      MaciasSpace.sigma pPos ∨
    polyMap ((Polynomial.X : Polynomial ℕ) ^ n) _ ⁻¹' MaciasSpace.sigma pPos = Set.univ ∨
    polyMap ((Polynomial.X : Polynomial ℕ) ^ n) _ ⁻¹' MaciasSpace.sigma pPos = ∅
  by_cases hn : n = 0
  · subst hn
    right; left
    ext x
    rw [Set.mem_preimage, MaciasSpace.mem_sigma_iff, natVal_polyMap]
    simp
  · left
    ext x
    rw [Set.mem_preimage, MaciasSpace.mem_sigma_iff, MaciasSpace.mem_sigma_iff, natVal_polyMap]
    simp [Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hn)]

/-- The product of two continuous polynomials on `MaciasSpace` is continuous. -/
theorem continuous_mul_poly (f g : Polynomial ℕ) (hf : f ≠ 0) (hg : g ≠ 0)
    (hfc : Continuous (polyMap f hf)) (hgc : Continuous (polyMap g hg)) :
    Continuous (polyMap (f * g) (mul_ne_zero hf hg)) := by
  have heq : polyMap (f * g) (mul_ne_zero hf hg) = fun x ↦ polyMap f hf x * polyMap g hg x := by
    ext x
    rw [polyMap_mul]
  rw [heq]
  exact hfc.mul hgc

/-- Since `MaciasSpace` is a topological monoid under multiplication, the pointwise product of
any two continuous maps into `MaciasSpace` is continuous. -/
theorem continuous_mul_of_continuous {X : Type*} [TopologicalSpace X]
    {f g : X → MaciasSpace} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ f x * g x) :=
  hf.mul hg

/-- Every positive monomial `a x^n` with `a : ℕ+` and `n : ℕ` is continuous in `MaciasSpace`. -/
theorem continuous_monomial_poly (a : ℕ+) (n : ℕ) :
    Continuous (polyMap (Polynomial.C (a : ℕ) * (Polynomial.X : Polynomial ℕ) ^ n)
      (mul_ne_zero (Polynomial.C_ne_zero.mpr a.ne_zero)
        (pow_ne_zero n Polynomial.X_ne_zero))) :=
  continuous_mul_poly _ _ _ _ (continuous_const_poly a) (continuous_monic_pow_poly n)

/-! ### Discontinuity Obstructions and Full Classification -/

/-- Any polynomial `f : Polynomial ℕ` with nonzero constant term `a₀ ≠ 0` and at least one
nonzero higher coefficient `aᵢ ≠ 0` (`i ≥ 1`) is discontinuous in `MaciasSpace`. -/
theorem not_continuous_of_coeff_zero_ne_zero (f : Polynomial ℕ)
    (ha0 : f.coeff 0 ≠ 0) (hi : ∃ i : ℕ, 0 < i ∧ f.coeff i ≠ 0) :
    ¬ Continuous (polyMap f (fun h ↦ ha0 (by simp [h]))) := by
  rcases hi with ⟨i, hi_pos, hi_ne⟩
  have hdeg_pos : 0 < f.natDegree :=
    lt_of_lt_of_le hi_pos (Polynomial.le_natDegree_of_ne_zero hi_ne)
  have hf : f ≠ 0 := fun h ↦ ha0 (by simp [h])
  have hprod : (Polynomial.X : Polynomial ℕ) ^ 0 * f ≠ 0 :=
    mul_ne_zero (pow_ne_zero 0 Polynomial.X_ne_zero) hf
  have heq : polyMap ((Polynomial.X : Polynomial ℕ) ^ 0 * f) hprod = polyMap f hf := by
    ext x
    simp
  intro hcont
  rw [← heq] at hcont
  exact not_continuous_pow_mul_of_pos_deg_coeff_zero_ne_zero 0 f hdeg_pos ha0 hcont

/-- Multiplying a discontinuous polynomial `f : Polynomial ℕ` by `x^k` (`k : ℕ`) yields a
discontinuous polynomial in `MaciasSpace`. -/
theorem not_continuous_pow_mul_of_not_continuous (k : ℕ)
    (f : Polynomial ℕ) (hf : f ≠ 0) (hdisc : ¬ Continuous (polyMap f hf)) :
    ¬ Continuous (polyMap ((Polynomial.X : Polynomial ℕ) ^ k * f)
      (mul_ne_zero (pow_ne_zero k Polynomial.X_ne_zero) hf)) := by
  let r : ℕ := f.natTrailingDegree
  have hdvd : (Polynomial.X : Polynomial ℕ) ^ r ∣ f :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd ↦
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  rcases hdvd with ⟨g, hg_eq⟩
  have hprod_r : (Polynomial.X : Polynomial ℕ) ^ r * g ≠ 0 := hg_eq ▸ hf
  have hg : g ≠ 0 := right_ne_zero_of_mul hprod_r
  have hcoeff : g.coeff 0 ≠ 0 := by
    have hmul0 : ((Polynomial.X : Polynomial ℕ) ^ r * g).coeff (0 + r) = g.coeff 0 :=
      Polynomial.coeff_X_pow_mul g r 0
    rw [zero_add, ← hg_eq] at hmul0
    rw [← hmul0]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hf
  by_cases hg_deg : g.natDegree = 0
  · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hg_deg
    have hc_ne : c ≠ 0 := fun hc0 ↦ hg (by rw [← hc, hc0, Polynomial.C_0])
    exfalso
    apply hdisc
    have hmono := continuous_monomial_poly ⟨c, Nat.pos_of_ne_zero hc_ne⟩ r
    have hpoly_eq : f =
        Polynomial.C ((⟨c, Nat.pos_of_ne_zero hc_ne⟩ : ℕ+) : ℕ) *
          (Polynomial.X : Polynomial ℕ) ^ r := by
      rw [hg_eq, ← hc, mul_comm]
    have heq_fn : polyMap f hf =
        polyMap (Polynomial.C ((⟨c, Nat.pos_of_ne_zero hc_ne⟩ : ℕ+) : ℕ) *
          (Polynomial.X : Polynomial ℕ) ^ r)
          (mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne)
            (pow_ne_zero r Polynomial.X_ne_zero)) := by
      ext x
      simp [hpoly_eq]
    rw [heq_fn]
    exact hmono
  · have hg_pos : 0 < g.natDegree := Nat.pos_of_ne_zero hg_deg
    have hprod_ne : (Polynomial.X : Polynomial ℕ) ^ (k + r) * g ≠ 0 :=
      mul_ne_zero (pow_ne_zero (k + r) Polynomial.X_ne_zero) hg
    have heq_fn : polyMap ((Polynomial.X : Polynomial ℕ) ^ k * f)
          (mul_ne_zero (pow_ne_zero k Polynomial.X_ne_zero) hf) =
        polyMap ((Polynomial.X : Polynomial ℕ) ^ (k + r) * g) hprod_ne := by
      ext x
      simp [hg_eq, pow_add, mul_assoc]
    intro hcont
    rw [heq_fn] at hcont
    exact not_continuous_pow_mul_of_pos_deg_coeff_zero_ne_zero (k + r) g hg_pos hcoeff hcont

/-- **Complete classification of continuous polynomials on `MaciasSpace`**: a nonzero polynomial
`f : Polynomial ℕ` induces a continuous map on `MaciasSpace` if and only if `f` is a positive
monomial `a x^n` with `a : ℕ+` and `n : ℕ`. -/
theorem continuous_poly_iff_exists_monomial (f : Polynomial ℕ) (hf : f ≠ 0) :
    Continuous (polyMap f hf) ↔
      ∃ (a : ℕ+) (n : ℕ), f = Polynomial.C (a : ℕ) * (Polynomial.X : Polynomial ℕ) ^ n := by
  constructor
  · intro hcont
    let r : ℕ := f.natTrailingDegree
    have hdvd : (Polynomial.X : Polynomial ℕ) ^ r ∣ f :=
      Polynomial.X_pow_dvd_iff.mpr fun d hd ↦
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
    rcases hdvd with ⟨g, hg_eq⟩
    have hprod_r : (Polynomial.X : Polynomial ℕ) ^ r * g ≠ 0 := hg_eq ▸ hf
    have hg : g ≠ 0 := right_ne_zero_of_mul hprod_r
    have hcoeff : g.coeff 0 ≠ 0 := by
      have hmul0 : ((Polynomial.X : Polynomial ℕ) ^ r * g).coeff (0 + r) = g.coeff 0 :=
        Polynomial.coeff_X_pow_mul g r 0
      rw [zero_add, ← hg_eq] at hmul0
      rw [← hmul0]
      exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hf
    by_cases hg_deg : g.natDegree = 0
    · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hg_deg
      have hc_ne : c ≠ 0 := fun hc0 ↦ hg (by rw [← hc, hc0, Polynomial.C_0])
      refine ⟨⟨c, Nat.pos_of_ne_zero hc_ne⟩, r, ?_⟩
      rw [hg_eq, ← hc, mul_comm]
      rfl
    · exfalso
      have hg_pos : 0 < g.natDegree := Nat.pos_of_ne_zero hg_deg
      have hg_disc : ¬ Continuous (polyMap g hg) :=
        not_continuous_of_coeff_zero_ne_zero g hcoeff
          ⟨g.natDegree, hg_pos, Polynomial.leadingCoeff_ne_zero.mpr hg⟩
      have heq_fn : polyMap ((Polynomial.X : Polynomial ℕ) ^ r * g) hprod_r =
          polyMap f hf := by
        ext x
        simp [hg_eq]
      exact not_continuous_pow_mul_of_not_continuous r g hg hg_disc (heq_fn ▸ hcont)
  · rintro ⟨a, n, rfl⟩
    exact continuous_monomial_poly a n

/-! ### Exponential Maps on `MaciasSpace` -/

/-- Every exponential function `x ↦ a^x` with `a : ℕ+` is continuous in `MaciasSpace`. -/
theorem continuous_const_pow (a : ℕ+) :
    Continuous (fun x : MaciasSpace ↦
      MaciasSpace.ofNat ((a : ℕ) ^ x.natVal) (pow_pos a.pos x.natVal)) := by
  rw [continuous_generateFrom_iff]
  rintro U ⟨n, rfl⟩
  by_cases hcop : Nat.Coprime (n : ℕ) (a : ℕ)
  · have heq : (fun x : MaciasSpace ↦
        MaciasSpace.ofNat ((a : ℕ) ^ x.natVal) (pow_pos a.pos x.natVal)) ⁻¹'
          MaciasSpace.sigma n = Set.univ := by
      rw [Set.ext_iff]
      intro x
      simp only [Set.mem_preimage, MaciasSpace.mem_sigma_iff, MaciasSpace.natVal_ofNat,
        Set.mem_univ, iff_true]
      exact hcop.pow_right x.natVal
    rw [heq]
    exact isOpen_univ
  · rw [Nat.coprime_iff_gcd_eq_one] at hcop
    obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hcop
    have hpn : p ∣ (n : ℕ) := hpgcd.trans (Nat.gcd_dvd_left _ _)
    have hpa : p ∣ (a : ℕ) := hpgcd.trans (Nat.gcd_dvd_right _ _)
    have heq : (fun x : MaciasSpace ↦
        MaciasSpace.ofNat ((a : ℕ) ^ x.natVal) (pow_pos a.pos x.natVal)) ⁻¹'
          MaciasSpace.sigma n = ∅ := by
      rw [Set.ext_iff]
      intro x
      simp only [Set.mem_preimage, MaciasSpace.mem_sigma_iff, MaciasSpace.natVal_ofNat,
        Set.mem_empty_iff_false, iff_false]
      intro hcn
      exact hp.not_dvd_one (hcn.gcd_eq_one ▸ Nat.dvd_gcd hpn
        (dvd_trans hpa (dvd_pow_self (a : ℕ) x.natVal_ne_zero)))
    rw [heq]
    exact isOpen_empty

/-- Shifted exponential map `x ↦ a^x + b` (`a, b : ℕ+`) as a self-map of `MaciasSpace`. -/
def shiftedExpMap (a b : ℕ+) (x : MaciasSpace) : MaciasSpace :=
  MaciasSpace.ofNat ((a : ℕ) ^ x.natVal + (b : ℕ)) (by positivity)

/-- Definitional unfolding of `shiftedExpMap`. -/
theorem shiftedExpMap_def (a b : ℕ+) (x : MaciasSpace) :
    shiftedExpMap a b x = MaciasSpace.ofNat ((a : ℕ) ^ x.natVal + (b : ℕ)) (by positivity) :=
  rfl

@[simp, grind =]
theorem natVal_shiftedExpMap (a b : ℕ+) (x : MaciasSpace) :
    (shiftedExpMap a b x).natVal = (a : ℕ) ^ x.natVal + (b : ℕ) :=
  rfl

private lemma exists_prime_dvd_pow_add_not_dvd (a b : ℕ+) (ha : 2 ≤ (a : ℕ)) :
    ∃ (x₀ : ℕ+) (p : ℕ), p.Prime ∧ p ∣ (a : ℕ) ^ (x₀ : ℕ) + (b : ℕ) ∧
      ¬ p ∣ (a : ℕ) ∧ ¬ p ∣ (b : ℕ) + 1 := by
  let Q : Finset ℕ := ((b : ℕ) + 1).primeFactors.filter (fun p ↦ ¬ p ∣ (a : ℕ))
  let L : ℕ := ∏ p ∈ Q, Nat.totient (p ^ (((a : ℕ) + (b : ℕ)).factorization p + 1))
  have hL_pos : 0 < L := by
    refine Finset.prod_pos fun p hp ↦ Nat.totient_pos.mpr ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    exact pow_pos hp_prime.pos _
  let M : ℕ := (b : ℕ) * ((a : ℕ) + (b : ℕ))
  have hM_pos : 0 < M := by positivity
  let t : ℕ := M + 1
  let x₀ : ℕ+ := ⟨1 + t * L, by positivity⟩
  let N : ℕ := (a : ℕ) ^ (x₀ : ℕ) + (b : ℕ)
  have hN_pos : 0 < N := by positivity
  have hM_lt_N : M < N := by
    have hx_lt : (x₀ : ℕ) < 2 ^ (x₀ : ℕ) := Nat.lt_two_pow_self
    have hpow_le : 2 ^ (x₀ : ℕ) ≤ (a : ℕ) ^ (x₀ : ℕ) := Nat.pow_le_pow_left ha (x₀ : ℕ)
    have htL : M < (x₀ : ℕ) := by
      have : M + 1 ≤ t * L := Nat.le_mul_of_pos_right t hL_pos
      simp only [x₀, PNat.mk_coe]
      omega
    omega
  have hfac_a : ∀ p : ℕ, p.Prime → p ∣ (a : ℕ) →
      N.factorization p ≤ (b : ℕ).factorization p := by
    intro p hp hpa
    let k : ℕ := (b : ℕ).factorization p
    have hk_not_dvd : ¬ p ^ (k + 1) ∣ (b : ℕ) :=
      Nat.pow_succ_factorization_not_dvd b.ne_zero hp
    have hk_le : k + 1 ≤ (x₀ : ℕ) := by
      have hpk_le : p ^ k ≤ (b : ℕ) := Nat.le_of_dvd b.pos (Nat.ordProj_dvd (b : ℕ) p)
      have hk_lt : k < p ^ k := Nat.lt_pow_self hp.one_lt
      have hb_le_M : (b : ℕ) ≤ M := Nat.le_mul_of_pos_right (b : ℕ) (by positivity)
      have htL : M + 1 ≤ t * L := Nat.le_mul_of_pos_right t hL_pos
      simp only [x₀, PNat.mk_coe]
      omega
    have hpk_dvd_a : p ^ (k + 1) ∣ (a : ℕ) ^ (x₀ : ℕ) :=
      dvd_trans (pow_dvd_pow p hk_le) (pow_dvd_pow_of_dvd hpa (x₀ : ℕ))
    have hpk_not_N : ¬ p ^ (k + 1) ∣ N := fun hdvd ↦
      hk_not_dvd ((Nat.dvd_add_right hpk_dvd_a).mp hdvd)
    exact Nat.lt_succ_iff.mp
      (Nat.not_le.mp (mt (hp.pow_dvd_iff_le_factorization hN_pos.ne').mpr hpk_not_N))
  have hfac_b1 : ∀ p : ℕ, p.Prime → ¬ p ∣ (a : ℕ) → p ∣ (b : ℕ) + 1 →
      N.factorization p ≤ ((a : ℕ) + (b : ℕ)).factorization p := by
    intro p hp hpa hpb1
    have hpQ : p ∈ Q := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, hpb1, Nat.succ_ne_zero _⟩, hpa⟩
    let m : ℕ := ((a : ℕ) + (b : ℕ)).factorization p
    have hm_not_dvd : ¬ p ^ (m + 1) ∣ (a : ℕ) + (b : ℕ) :=
      Nat.pow_succ_factorization_not_dvd (by positivity) hp
    have htot_dvd : Nat.totient (p ^ (m + 1)) ∣ L :=
      Finset.dvd_prod_of_mem
        (fun q ↦ Nat.totient (q ^ (((a : ℕ) + (b : ℕ)).factorization q + 1))) hpQ
    rcases dvd_mul_of_dvd_right htot_dvd t with ⟨q, hq⟩
    have hcop : Nat.Coprime (a : ℕ) (p ^ (m + 1)) :=
      (hp.coprime_iff_not_dvd.mpr hpa).symm.pow_right (m + 1)
    have hmod_tot : (a : ℕ) ^ Nat.totient (p ^ (m + 1)) ≡ 1 [MOD p ^ (m + 1)] :=
      Nat.ModEq.pow_totient hcop
    have hmod_pow : (a : ℕ) ^ (t * L) ≡ 1 [MOD p ^ (m + 1)] := by
      rw [hq, pow_mul]
      simpa using hmod_tot.pow q
    have hmod_x0 : (a : ℕ) ^ (x₀ : ℕ) ≡ (a : ℕ) [MOD p ^ (m + 1)] := by
      have hx_eq : (x₀ : ℕ) = 1 + t * L := rfl
      have hpow_eq : (a : ℕ) ^ (x₀ : ℕ) = (a : ℕ) * (a : ℕ) ^ (t * L) := by
        rw [hx_eq, pow_add, pow_one]
      rw [hpow_eq]
      have hmul := hmod_pow.mul_left (a : ℕ)
      simpa using hmul
    have hmod_N : N ≡ (a : ℕ) + (b : ℕ) [MOD p ^ (m + 1)] :=
      hmod_x0.add_right (b : ℕ)
    have hpm_not_N : ¬ p ^ (m + 1) ∣ N :=
      mt (Nat.ModEq.dvd_iff hmod_N dvd_rfl).mp hm_not_dvd
    exact Nat.lt_succ_iff.mp
      (Nat.not_le.mp (mt (hp.pow_dvd_iff_le_factorization hN_pos.ne').mpr hpm_not_N))
  have hex_not_le : ¬ ∀ p : ℕ, N.factorization p ≤ M.factorization p := by
    intro hle
    have hNM : N ∣ M := (Nat.factorization_le_iff_dvd hN_pos.ne' hM_pos.ne').mp hle
    exact absurd (Nat.le_of_dvd hM_pos hNM) (not_le_of_gt hM_lt_N)
  push Not at hex_not_le
  obtain ⟨p, hp_gt⟩ := hex_not_le
  have hp_fac_ne : N.factorization p ≠ 0 := by omega
  have hp_mem : p ∈ N.primeFactors :=
    Nat.support_factorization N ▸ Finsupp.mem_support_iff.mpr hp_fac_ne
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp_mem
  have hM_fac :
      M.factorization p = (b : ℕ).factorization p + ((a : ℕ) + (b : ℕ)).factorization p := by
    rw [Nat.factorization_mul b.ne_zero (by positivity), Finsupp.coe_add, Pi.add_apply]
  have hpa : ¬ p ∣ (a : ℕ) := by
    intro hdvd
    have hle := hfac_a p hp hdvd
    omega
  have hpb1 : ¬ p ∣ (b : ℕ) + 1 := by
    intro hdvd
    have hle := hfac_b1 p hp hpa hdvd
    omega
  exact ⟨x₀, p, hp, hpdvd, hpa, hpb1⟩

private lemma not_continuous_shifted_exp_of_prime (a b x₀ : ℕ+) (p : ℕ) (hp : p.Prime)
    (hdvd : p ∣ (a : ℕ) ^ (x₀ : ℕ) + (b : ℕ)) (hpa : ¬ p ∣ (a : ℕ))
    (hpb1 : ¬ p ∣ (b : ℕ) + 1) :
    ¬ Continuous (shiftedExpMap a b) := by
  intro hcont
  let _ : Fact p.Prime := ⟨hp⟩
  let pPos : ℕ+ := ⟨p, hp.pos⟩
  let U : Set MaciasSpace := shiftedExpMap a b ⁻¹' MaciasSpace.sigma pPos
  have hU_open : IsOpen U := (MaciasSpace.isOpen_sigma pPos).preimage hcont
  have ha_ne : ((a : ℕ) : ZMod p) ≠ 0 := fun h ↦
    hpa ((ZMod.natCast_eq_zero_iff (a : ℕ) p).mp h)
  let u : (ZMod p)ˣ := Units.mk0 ((a : ℕ) : ZMod p) ha_ne
  let d : ℕ := orderOf u
  have hd_pos : 0 < d := orderOf_pos u
  have hud : ((a : ℕ) : ZMod p) ^ d = 1 := by
    have hpow : (u ^ d : (ZMod p)ˣ) = 1 := pow_orderOf_eq_one u
    have hval : ((u ^ d : (ZMod p)ˣ) : ZMod p) = 1 := by rw [hpow, Units.val_one]
    simpa [u] using hval
  have hpb1_ne : (((b : ℕ) + 1 : ℕ) : ZMod p) ≠ 0 := fun h ↦
    hpb1 ((ZMod.natCast_eq_zero_iff ((b : ℕ) + 1) p).mp h)
  have hd_mem : MaciasSpace.ofNat d hd_pos ∈ U := by
    rw [Set.mem_preimage, MaciasSpace.mem_sigma_iff, natVal_shiftedExpMap,
      MaciasSpace.natVal_ofNat, PNat.mk_coe]
    refine hp.coprime_iff_not_dvd.mpr fun hpd ↦ hpb1_ne ?_
    have hz : (((a : ℕ) ^ d + (b : ℕ) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hpd
    push_cast at hz ⊢
    rw [hud] at hz
    linear_combination hz
  have hprog_not_mem : ∀ k : ℕ,
      MaciasSpace.ofNat ((x₀ : ℕ) + d * k) (by positivity) ∉ U := by
    intro k hkU
    rw [Set.mem_preimage, MaciasSpace.mem_sigma_iff, natVal_shiftedExpMap,
      MaciasSpace.natVal_ofNat, PNat.mk_coe] at hkU
    have hpd_k : p ∣ (a : ℕ) ^ ((x₀ : ℕ) + d * k) + (b : ℕ) := by
      refine (ZMod.natCast_eq_zero_iff _ p).mp ?_
      have hx0_z : (((a : ℕ) ^ (x₀ : ℕ) + (b : ℕ) : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
      push_cast at hx0_z ⊢
      rw [pow_add, pow_mul, hud, one_pow, mul_one]
      exact hx0_z
    exact hp.not_dvd_one (hkU.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpd_k)
  let g : ℕ := Nat.gcd (x₀ : ℕ) d
  have hno_sigma : ∀ y ∈ U, g ∣ y.natVal → False := by
    intro y hyU hgy
    obtain ⟨n, hyn, hnU⟩ := MaciasSpace.exists_sigma_subset hU_open hyU
    have hcop_ny : Nat.Coprime (n : ℕ) y.natVal := hyn
    have hcop_ng : Nat.Coprime (n : ℕ) g := hcop_ny.coprime_dvd_right hgy
    let k : ℕ := ∏ q ∈ (n : ℕ).primeFactors.filter (fun q ↦ ¬ q ∣ (x₀ : ℕ)), q
    let z : MaciasSpace := MaciasSpace.ofNat ((x₀ : ℕ) + d * k) (by positivity)
    have hz_sigma : z ∈ MaciasSpace.sigma n := by
      rw [MaciasSpace.mem_sigma_iff, MaciasSpace.natVal_ofNat]
      refine Nat.coprime_of_dvd fun q hq hqn hqz ↦ ?_
      by_cases hqx : q ∣ (x₀ : ℕ)
      · have hqdk : q ∣ d * k := (Nat.dvd_add_right hqx).mp hqz
        have hqk_not : ¬ q ∣ k := by
          have hcop : Nat.Coprime q k := by
            refine Nat.Coprime.prod_right fun r hr ↦ ?_
            have hr_filt := Finset.mem_filter.mp hr
            have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_filt.1
            have hne : q ≠ r := fun h ↦ hr_filt.2 (h ▸ hqx)
            exact (Nat.coprime_primes hq hr_prime).mpr hne
          exact hq.coprime_iff_not_dvd.mp hcop
        have hqd : q ∣ d := (hq.dvd_mul.mp hqdk).resolve_right hqk_not
        have hqg : q ∣ g := Nat.dvd_gcd hqx hqd
        exact hq.not_dvd_one (hcop_ng.gcd_eq_one ▸ Nat.dvd_gcd hqn hqg)
      · have hq_filt : q ∈ (n : ℕ).primeFactors.filter (fun r ↦ ¬ r ∣ (x₀ : ℕ)) :=
          Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqn, n.ne_zero⟩, hqx⟩
        have hqk : q ∣ k := Finset.dvd_prod_of_mem _ hq_filt
        have hqx' : q ∣ (x₀ : ℕ) := (Nat.dvd_add_left (dvd_mul_of_dvd_right hqk d)).mp hqz
        exact hqx hqx'
    exact hprog_not_mem k (hnU hz_sigma)
  by_cases hg1 : 1 < g
  · exact hno_sigma (MaciasSpace.ofNat d hd_pos) hd_mem (Nat.gcd_dvd_right (x₀ : ℕ) d)
  · have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (x₀ : ℕ) hd_pos
    have hg_eq : g = 1 := by omega
    by_cases hab : p ∣ (a : ℕ) + (b : ℕ)
    · have hpb : ¬ p ∣ (b : ℕ) := fun hpb ↦ hpa ((Nat.dvd_add_left hpb).mp hab)
      have hb_ne : ((b : ℕ) : ZMod p) ≠ 0 := fun h ↦
        hpb ((ZMod.natCast_eq_zero_iff (b : ℕ) p).mp h)
      have h2_mem : MaciasSpace.ofNat 2 (by decide) ∈ U := by
        rw [Set.mem_preimage, MaciasSpace.mem_sigma_iff, natVal_shiftedExpMap,
          MaciasSpace.natVal_ofNat, PNat.mk_coe]
        refine hp.coprime_iff_not_dvd.mpr fun hp2 ↦ ?_
        have hab_z : (((a : ℕ) + (b : ℕ) : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ p).mpr hab
        have ha2_z : (((a : ℕ) ^ 2 + (b : ℕ) : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ p).mpr hp2
        push_cast at hab_z ha2_z
        have ha_eq : ((a : ℕ) : ZMod p) = -((b : ℕ) : ZMod p) := eq_neg_of_add_eq_zero_left hab_z
        have hprod0 : ((b : ℕ) : ZMod p) * (((b : ℕ) + 1 : ℕ) : ZMod p) = 0 := by
          push_cast
          linear_combination ha2_z - (((a : ℕ) : ZMod p) - ((b : ℕ) : ZMod p)) * ha_eq
        rcases mul_eq_zero.mp hprod0 with h0 | h0
        · exact hb_ne h0
        · exact hpb1_ne h0
      obtain ⟨n, _, hnU⟩ := MaciasSpace.exists_sigma_subset hU_open h2_mem
      have h1U : (1 : MaciasSpace) ∈ U := hnU (MaciasSpace.one_mem_sigma n)
      rw [Set.mem_preimage, MaciasSpace.mem_sigma_iff, natVal_shiftedExpMap,
        MaciasSpace.natVal_one, pow_one, PNat.mk_coe] at h1U
      exact hp.not_dvd_one (h1U.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hab)
    · have h1U : (1 : MaciasSpace) ∈ U := by
        rw [Set.mem_preimage, MaciasSpace.mem_sigma_iff, natVal_shiftedExpMap,
          MaciasSpace.natVal_one, pow_one, PNat.mk_coe]
        exact hp.coprime_iff_not_dvd.mpr hab
      exact hno_sigma 1 h1U (hg_eq ▸ one_dvd _)

/-- **Sharp continuity characterization for shifted exponentials**: for `a, b : ℕ+`, the shifted
exponential map `x ↦ a^x + b` is continuous in `MaciasSpace` if and only if `a = 1`. -/
theorem continuous_shifted_exp_iff (a b : ℕ+) :
    Continuous (shiftedExpMap a b) ↔ a = 1 := by
  constructor
  · intro hcont
    by_contra ha1
    have ha2 : 2 ≤ (a : ℕ) := by
      have := a.pos
      have hne : (a : ℕ) ≠ 1 := fun h ↦ ha1 (PNat.eq h)
      omega
    obtain ⟨x₀, p, hp, hdvd, hpa, hpb1⟩ := exists_prime_dvd_pow_add_not_dvd a b ha2
    exact not_continuous_shifted_exp_of_prime a b x₀ p hp hdvd hpa hpb1 hcont
  · rintro rfl
    have heq : shiftedExpMap 1 b = fun _ ↦ MaciasSpace.ofNat (1 + (b : ℕ)) (by positivity) := by
      funext x
      exact MaciasSpace.ext (PNat.eq (by simp [shiftedExpMap_def]))
    rw [heq]
    exact continuous_const

/-- Counterexample witnessing continuity of `x ↦ 1^x + 2` in `MaciasSpace` (`a = 1`, `b = 2`,
`a ≠ b`). -/
theorem continuous_one_pow_add_two : Continuous (shiftedExpMap 1 2) :=
  (continuous_shifted_exp_iff 1 2).mpr rfl

/-- Counterexample witnessing that `x ↦ 2^x + 1` is not congruence-preserving modulo `3`:
`1 ≡ 4 [MOD 3]`, yet `2^1 + 1 = 3` and `2^4 + 1 = 17` are not congruent modulo `3`. -/
theorem not_congruence_preserving_two_pow_add_one :
    ¬ (∀ (n : ℕ+) (x y : MaciasSpace),
      x.natVal ≡ y.natVal [MOD (n : ℕ)] →
      (shiftedExpMap 2 1 x).natVal ≡ (shiftedExpMap 2 1 y).natVal [MOD (n : ℕ)]) := by
  intro h
  exact absurd (h 3 (MaciasSpace.ofNat 1) (MaciasSpace.ofNat 4) (by decide)) (by decide)

end Papers.arxiv_2503_17611
