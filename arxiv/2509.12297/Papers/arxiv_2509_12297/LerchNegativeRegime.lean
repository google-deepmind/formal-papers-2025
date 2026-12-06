module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Fuchs, "The Fejér-Dirichlet Lift:
   Entire Functions and $ζ$-Factorization Identities", arXiv:2509.12297 (v1),
   https://arxiv.org/abs/2509.12297v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12297.PrimeIndicator
public import Papers.arxiv_2509_12297.PolylogZeta
public import Papers.arxiv_2509_12297.PeriodicNormalizer
public import PaperLib.NumberTheory.LSeries.LerchZeta
public import PaperLib.NumberTheory.LSeries.HurwitzLerchZeta
public import PaperLib.NumberTheory.LSeries.HurwitzDirichlet
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Lerch--$L$ Bridge, Divisor Balance, Phase Locking, and the Negative Regime $q < -1$

Formalizes Sections 6.3--6.4 (`subsec:lerch-L-bridge`, `sec:qlessminus1`) and Appendix G
(`app:q-negative`, `prop:qlessminus1-dirichlet`) of `arXiv:2509.12297v1`
(`fejer_kernel_lift.tex`), proved under standard Lean axioms.

## Main declarations

* `LSeries_cexp_eq_hurwitzZeta_sum`, `LSeries_cexp_coprime_eq_sum_LFunction`,
  `LSeries_cexp_eq_sum_divisors_LFunction`: Hurwitz zeta and repaired Dirichlet $L$-function
  decompositions on the unit circle (`prop:lerch-L-unit`).
* `polylog_inv_eq_hurwitzLerchZeta_sum`, `tendsto_polylog_inv_nhdsGT_one`: repaired Lerch
  deformation with $m^{-s}$ and continuous $R \downarrow 1$ limit (`prop:lerch-deformation`).
* `weightedResidueSum`, `primeIndicator_eq_residue_sum`, `primeIndicator_I_eight`,
  `primeIndicator_eq_zero_iff_prime_of_two_le_norm`: divisor balance (`lem:residue-balance`) and
  special cases / $|q| \ge 2$ composite suppression (`cor:special-cases`).
* `sharpIndicator_eq_zero_phase_condition`, `sharpIndicator_eq_zero_tan`,
  `sharpIndicator_neg_eq_zero_tan`,
  `sharpIndicator_two_mul_exp_pi_div_four_three_eq_zero_and_phase_locking_fails`: repaired
  phase-locking relation and complex-$q$ counterexample (`prop:phase-locking`).
* `weightedEta`, `LSeries_fejerSum_neg_ge_two`, `LSeries_primeIndicator_neg_ge_two`,
  `LSeries_primeIndicator_neg_two_ne_omitted_inv`, `primeIndicator_neg_eq_zero_of_prime`:
  weighted alternating $\eta_Q(s)$ and $q = -Q < -1$ identities (`prop:qlessminus1-dirichlet`,
  `lem:qlessminus1-prime`).

## Source correspondence (`arXiv:2509.12297v1`)

* Sections 6.3--6.4 (`subsec:lerch-L-bridge`, `sec:qlessminus1`) and Appendix G (`app:q-negative`).

## Formalization Notes

* `prop:lerch-L-unit` (L1492): repaired with $\varphi(m)^{-1}$, no extra $m^{-s}$, and $\gcd$-split
  over $d \mid m$; `prop:lerch-deformation` (L1511): restores $m^{-s}$; `prop:phase-locking`
  (L1570): requires $\mathrm{Im}\,S_q(x) = 0$ and $\cos(\theta x) \ne 0$; Appendix G (L2886):
  retains $1/Q - \eta_Q(s)$ from L1626 (witnesses in `LerchNegativeRegime.lean` and
  `ErrataDetails.lean`).
-/

public section

namespace Papers.arxiv_2509_12297

open Complex Real Finset Filter Set
open scoped Topology LSeries.notation

/-! ### Auxiliary Helpers -/

private lemma cexp_neg_two_pi_I_mul_div_mod {m : ℕ} [NeZero m] (a n : ℕ) :
    Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (n : ℂ) / (m : ℂ)) =
      Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * ((n % m : ℕ) : ℂ) / (m : ℂ)) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hdiv : (n : ℕ) = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
  have hk_cast : ((-(a * (n / m) : ℕ) : ℤ) : ℂ) = -((a : ℂ) * ((n / m : ℕ) : ℂ)) := by
    push_cast; rfl
  have harg : -2 * (π : ℂ) * I * (a : ℂ) * (n : ℂ) / (m : ℂ) =
      -2 * (π : ℂ) * I * (a : ℂ) * ((n % m : ℕ) : ℂ) / (m : ℂ) +
        ((-(a * (n / m) : ℕ) : ℤ) : ℂ) * (2 * (π : ℂ) * I) := by
    rw [hk_cast]
    conv_lhs => rw [hdiv]
    push_cast
    field_simp [hm0]
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma cexp_neg_two_pi_I_mul_div_zmod {m : ℕ} [NeZero m] (a n : ℕ) (j : ZMod m)
    (hj : (n : ZMod m) = j) :
    Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (n : ℂ) / (m : ℂ)) =
      Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (j.val : ℂ) / (m : ℂ)) := by
  have hval : n % m = j.val := by rw [← hj, ZMod.val_natCast]
  rw [cexp_neg_two_pi_I_mul_div_mod (m := m) a n, hval]

private lemma norm_cexp_neg_two_pi_I_mul_div (m a n : ℕ) :
    ‖Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (n : ℂ) / (m : ℂ))‖ = 1 := by
  have harg : -2 * (π : ℂ) * I * (a : ℂ) * (n : ℂ) / (m : ℂ) =
      ((-2 * π * (a : ℝ) * (n : ℝ) / (m : ℝ) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma one_lt_norm_neg_ofReal {Q : ℝ} (hQ : 1 < Q) : 1 < ‖(-Q : ℂ)‖ := by
  simpa [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ Q)] using hQ

private lemma cpow_neg_natCast_lnr (q : ℂ) (i : ℕ) : q ^ (-(i : ℂ)) = (q⁻¹) ^ i := by
  rw [Complex.cpow_neg, Complex.cpow_natCast, inv_pow]

/-! ### 1. Unit-Circle Lerch--$L$ Bridge (`prop:lerch-L-unit`) -/

private lemma LSeriesSummable_cexp_neg_two_pi_I (m a : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (n : ℂ) / (m : ℂ))) s :=
  LSeriesSummable_of_bounded_of_one_lt_re
    (fun n _ ↦ by rw [norm_cexp_neg_two_pi_I_mul_div]) hs

/-- Identification of the unit-circle rational-angle Dirichlet series with
$\mathrm{Li}_s(e^{-2\pi \mathrm{i} a / m})$ for $\Re s > 1$. -/
theorem LSeries_cexp_eq_polylog (m a : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (n : ℂ) / (m : ℂ))) s =
      Complex.polylog s (Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ))) := by
  have hsum := LSeriesSummable_cexp_neg_two_pi_I m a hs
  rw [LSeries, hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add, Complex.polylog_def]
  refine tsum_congr fun n ↦ ?_
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), ← Complex.exp_nat_mul]
  congr 1
  · congr 1; push_cast; ring
  · push_cast; rfl

/-- Unit-circle Lerch--$L$ bridge (`prop:lerch-L-unit`, first equality):
$\sum_{n \ge 1} e^{-2\pi \mathrm{i} a n / m} n^{-s}
= m^{-s} \sum_{r=1}^m e^{-2\pi \mathrm{i} a r / m} \zeta(s, r / m)$ for $m \ge 1$ and $\Re s > 1$.
-/
theorem LSeries_cexp_eq_hurwitzZeta_sum {m : ℕ} [NeZero m] (a : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (n : ℂ) / (m : ℂ))) s =
      (m : ℂ) ^ (-s) * ∑ r ∈ Finset.Icc 1 m,
        Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (r : ℂ) / (m : ℂ)) *
          HurwitzZeta.hurwitzZeta (((r : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) s := by
  let Φ : ZMod m → ℂ := fun j ↦
    Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (j.val : ℂ) / (m : ℂ))
  have hcongr : LSeries
      (fun n ↦ Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (n : ℂ) / (m : ℂ))) s =
      LSeries (fun n ↦ Φ (n : ZMod m)) s :=
    LSeries_congr (fun {n} _ ↦ cexp_neg_two_pi_I_mul_div_zmod a n (n : ZMod m) rfl) s
  rw [hcongr, ← ZMod.LFunction_eq_LSeries Φ hs, ZMod.LFunction]
  congr 1
  symm
  refine Finset.sum_nbij' (fun r : ℕ ↦ (r : ZMod m))
    (fun j : ZMod m ↦ if j.val = 0 then m else j.val)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro j _
    rw [Finset.mem_Icc]
    split_ifs with h0
    · exact ⟨NeZero.pos m, le_rfl⟩
    · exact ⟨Nat.pos_of_ne_zero h0, (ZMod.val_lt j).le⟩
  · intro r hr
    rw [Finset.mem_Icc] at hr
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · simp
    · have hval : ((r : ZMod m)).val = r := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      rw [hval, ite_eq_right_iff.mpr (by omega)]
  · intro j _
    split_ifs with h0
    · rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val j, h0, Nat.cast_zero]
    · rw [ZMod.natCast_zmod_val]
  · intro r _
    dsimp only [Φ]
    rw [← cexp_neg_two_pi_I_mul_div_zmod a r (r : ZMod m) rfl, ZMod.toAddCircle_natCast]

/-- Unit-circle polylogarithm--Hurwitz zeta bridge (`prop:lerch-L-unit`) for
$q = e^{2\pi \mathrm{i} a / m}$ and $\Re s > 1$. -/
theorem polylog_inv_exp_two_pi_I_eq_hurwitzZeta_sum {m : ℕ} [NeZero m] (a : ℕ) {s : ℂ}
    (hs : 1 < s.re) :
    Complex.polylog s (1 / Complex.exp (2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ))) =
      (m : ℂ) ^ (-s) * ∑ r ∈ Finset.Icc 1 m,
        Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (r : ℂ) / (m : ℂ)) *
          HurwitzZeta.hurwitzZeta (((r : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) s := by
  have hexp : 1 / Complex.exp (2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ)) =
      Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ)) := by
    rw [one_div, ← Complex.exp_neg]; congr 1; ring
  rw [hexp, ← LSeries_cexp_eq_polylog m a hs, LSeries_cexp_eq_hurwitzZeta_sum a hs]

/-- Repaired coprime `$L$`-combination (`prop:lerch-L-unit`, coprime part):
summing over $\gcd(n, m) = 1$ yields the character average with the $\varphi(m)^{-1}$ factor. -/
theorem LSeries_cexp_coprime_eq_sum_LFunction {m : ℕ} [NeZero m] (a : ℕ) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (fun n ↦ if Nat.Coprime n m
        then Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (n : ℂ) / (m : ℂ)) else 0) s =
      (m.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ m,
        (∑ u : (ZMod m)ˣ, χ⁻¹ (u : ZMod m) *
          Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * ((u : ZMod m).val : ℂ) / (m : ℂ))) *
          χ.LFunction s := by
  let c : (ZMod m)ˣ → ℂ := fun u ↦
    Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * ((u : ZMod m).val : ℂ) / (m : ℂ))
  let f : (ZMod m)ˣ → ℕ → ℂ := fun u n ↦ if (n : ZMod m) = (u : ZMod m) then 1 else 0
  have hpt : (fun n : ℕ ↦ if Nat.Coprime n m
      then Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (n : ℂ) / (m : ℂ)) else 0) =
      ∑ u : (ZMod m)ˣ, c u • f u := by
    ext n
    rw [Finset.sum_apply]
    by_cases hcop : Nat.Coprime n m
    · have hu : IsUnit (n : ZMod m) := (ZMod.isUnit_iff_coprime n m).mpr hcop
      let u₀ : (ZMod m)ˣ := hu.unit
      have hu₀ : (u₀ : ZMod m) = (n : ZMod m) := hu.unit_spec
      rw [ite_eq_left hcop, Finset.sum_eq_single u₀]
      · simp only [Pi.smul_apply, smul_eq_mul, f, hu₀, ↓reduceIte, mul_one]
        exact cexp_neg_two_pi_I_mul_div_zmod a n (u₀ : ZMod m) hu₀.symm
      · intro u _ hne
        have hne' : (n : ZMod m) ≠ (u : ZMod m) := fun heq ↦
          hne (Units.ext (by rw [hu₀, heq]))
        simp [f, hne']
      · intro hmem; exact absurd (Finset.mem_univ u₀) hmem
    · have hnot : ¬ IsUnit (n : ZMod m) := fun hu ↦
        hcop ((ZMod.isUnit_iff_coprime n m).mp hu)
      rw [ite_eq_right hcop]
      symm
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hne : (n : ZMod m) ≠ (u : ZMod m) := fun heq ↦ hnot (heq ▸ u.isUnit)
      simp [f, hne]
  rw [hpt, LSeries_sum (fun (u : (ZMod m)ˣ) _ ↦
    (HurwitzZeta.LSeriesSummable_indicator_zmod (u : ZMod m) hs).smul (c u))]
  have hterm : ∀ u : (ZMod m)ˣ, LSeries (c u • f u) s =
      c u * ((m.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ m,
        χ⁻¹ (u : ZMod m) * χ.LFunction s) := fun u ↦ by
    rw [LSeries_smul, HurwitzZeta.LSeries_indicator_zmod_eq_sum_LFunction u.isUnit hs]
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u]
  calc ∑ u : (ZMod m)ˣ, c u * ((m.totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ m, χ⁻¹ (u : ZMod m) * χ.LFunction s)
    _ = ∑ u : (ZMod m)ˣ, (m.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ m, (χ⁻¹ (u : ZMod m) * c u) * χ.LFunction s := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [mul_left_comm, Finset.mul_sum]
          refine congrArg ((m.totient : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun χ _ ↦ by ring)
    _ = (m.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ m,
        (∑ u : (ZMod m)ˣ, χ⁻¹ (u : ZMod m) * c u) * χ.LFunction s := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          refine congrArg ((m.totient : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun χ _ ↦ ?_)
          rw [Finset.sum_mul]

/-- Local instance providing `NeZero (m / d.1)` for divisors `d` of `m ≠ 0`. -/
local instance instNeZeroDivMemDivisors {m : ℕ} [NeZero m] (d : m.divisors) :
    NeZero (m / d.1) :=
  ⟨Nat.div_ne_zero_iff.mpr ⟨(Nat.pos_of_mem_divisors d.2).ne',
    Nat.le_of_dvd (NeZero.pos m) (Nat.dvd_of_mem_divisors d.2)⟩⟩

/-- Full repaired $\gcd$-split of `prop:lerch-L-unit` over `d ∈ m.divisors`:
partitioning $n \ge 1$ by $d = \gcd(n, m)$ yields a finite linear combination of Dirichlet
$L$-functions of moduli $m / d$, weighted by $d^{-s} \varphi(m / d)^{-1}$. -/
theorem LSeries_cexp_eq_sum_divisors_LFunction {m : ℕ} [NeZero m] (a : ℕ) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (fun n ↦ Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (n : ℂ) / (m : ℂ))) s =
      ∑ d ∈ m.divisors.attach, (d.1 : ℂ) ^ (-s) * ((m / d.1).totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ (m / d.1),
          (∑ u : (ZMod (m / d.1))ˣ, χ⁻¹ (u : ZMod (m / d.1)) *
            Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) *
              ((u : ZMod (m / d.1)).val : ℂ) / ((m / d.1 : ℕ) : ℂ))) * χ.LFunction s := by
  let g : ℕ → ℕ → ℂ := fun d n ↦
    if n.gcd m = d then Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (n : ℂ) / (m : ℂ)) else 0
  have hsplit : (fun n : ℕ ↦ Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (n : ℂ) / (m : ℂ))) =
      ∑ d ∈ m.divisors.attach, g d.1 := by
    ext n
    rw [Finset.sum_apply]
    have hmem : n.gcd m ∈ m.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n m, NeZero.ne m⟩
    rw [Finset.sum_eq_single ⟨n.gcd m, hmem⟩]
    · simp [g]
    · intro d _ hne
      have hne' : n.gcd m ≠ d.1 := fun heq ↦ hne (Subtype.ext heq.symm)
      simp [g, hne']
    · intro hmem'; exact absurd (Finset.mem_attach _ ⟨n.gcd m, hmem⟩) hmem'
  have hg_sum : ∀ d ∈ m.divisors.attach, LSeriesSummable (g d.1) s := fun d _ ↦
    LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ by
      dsimp only [g]
      split_ifs
      · rw [norm_cexp_neg_two_pi_I_mul_div]
      · simp) hs
  rw [hsplit, LSeries_sum hg_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hd_pos : 0 < d.1 := Nat.pos_of_mem_divisors d.2
  have hd_dvd : d.1 ∣ m := Nat.dvd_of_mem_divisors d.2
  have hm_eq : m = d.1 * (m / d.1) := (Nat.mul_div_cancel' hd_dvd).symm
  have hd_ne : d.1 ≠ 0 := hd_pos.ne'
  have hmul_inj : Function.Injective (fun k : ℕ ↦ d.1 * k) := fun _ _ h ↦ mul_left_cancel₀ hd_ne h
  have hsupp : Function.support (LSeries.term (g d.1) s) ⊆ Set.range (fun k : ℕ ↦ d.1 * k) := by
    intro n hn
    rw [Function.mem_support, ne_eq, LSeries.term_def] at hn
    split_ifs at hn with hn0
    · exact absurd rfl hn
    · dsimp only [g] at hn
      split_ifs at hn with hgcd
      · exact ⟨n / d.1, Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_left n m)⟩
      · simp at hn
  rw [LSeries, ← hmul_inj.tsum_eq hsupp]
  conv_rhs => rw [mul_assoc, ← LSeries_cexp_coprime_eq_sum_LFunction (m := m / d.1) a hs]
  have hterm_eq : ∀ k : ℕ, LSeries.term (g d.1) s (d.1 * k) =
      (d.1 : ℂ) ^ (-s) * LSeries.term (fun k ↦ if Nat.Coprime k (m / d.1)
        then Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (k : ℂ) / ((m / d.1 : ℕ) : ℂ)) else 0)
        s k := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hdk0 : d.1 * k ≠ 0 := mul_ne_zero hd_ne hk0
      have hgcd_iff : (d.1 * k).gcd m = d.1 ↔ Nat.Coprime k (m / d.1) := by
        have hgcd_eq : (d.1 * k).gcd m = d.1 * k.gcd (m / d.1) := by
          conv_lhs => rhs; rw [hm_eq]
          exact Nat.gcd_mul_left d.1 k (m / d.1)
        rw [hgcd_eq]
        exact ⟨fun h ↦ mul_left_cancel₀ hd_ne (by simpa [mul_one] using h),
          fun h ↦ by rw [h.gcd_eq_one, mul_one]⟩
      rw [LSeries.term_of_ne_zero hdk0, LSeries.term_of_ne_zero hk0]
      dsimp only [g]
      simp only [hgcd_iff]
      split_ifs
      · have hdC : (d.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
        have hmC : (m : ℂ) = (d.1 : ℂ) * ((m / d.1 : ℕ) : ℂ) := by exact_mod_cast hm_eq
        have hcpow : ((d.1 * k : ℕ) : ℂ) ^ s = (d.1 : ℂ) ^ s * (k : ℂ) ^ s := by
          push_cast
          exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) s
        have hexp : Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * ((d.1 * k : ℕ) : ℂ) / (m : ℂ)) =
            Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (k : ℂ) / ((m / d.1 : ℕ) : ℂ)) := by
          congr 1
          rw [hmC]
          push_cast
          field_simp [hdC]
        rw [hexp, hcpow, Complex.cpow_neg]
        ring
      · simp
  simp_rw [hterm_eq, tsum_mul_left, LSeries]

/-- Polylogarithm form of the full repaired $\gcd$-split (`prop:lerch-L-unit`) for $\Re s > 1$. -/
theorem polylog_inv_exp_two_pi_I_eq_sum_divisors_LFunction {m : ℕ} [NeZero m] (a : ℕ) {s : ℂ}
    (hs : 1 < s.re) :
    Complex.polylog s (1 / Complex.exp (2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ))) =
      ∑ d ∈ m.divisors.attach, (d.1 : ℂ) ^ (-s) * ((m / d.1).totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ (m / d.1),
          (∑ u : (ZMod (m / d.1))ˣ, χ⁻¹ (u : ZMod (m / d.1)) *
            Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) *
              ((u : ZMod (m / d.1)).val : ℂ) / ((m / d.1 : ℕ) : ℂ))) * χ.LFunction s := by
  have hexp : 1 / Complex.exp (2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ)) =
      Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ)) := by
    rw [one_div, ← Complex.exp_neg]; congr 1; ring
  rw [hexp, ← LSeries_cexp_eq_polylog m a hs, LSeries_cexp_eq_sum_divisors_LFunction a hs]

/-- For the principal character $\chi = 1$, the twisted unit sum in `prop:lerch-L-unit` equals
Ramanujan's sum $c_m(a) = \text{ZMod.ramanujanSum}\; m\; a$. -/
theorem sum_units_one_inv_mul_cexp_eq_ramanujanSum (m : ℕ) [NeZero m] (a : ℕ) :
    (∑ u : (ZMod m)ˣ, (1 : DirichletCharacter ℂ m)⁻¹ (u : ZMod m) *
        Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * ((u : ZMod m).val : ℂ) / (m : ℂ))) =
      ZMod.ramanujanSum m (a : ZMod m) := by
  rw [← ZMod.ramanujanSum_neg (a : ZMod m), ZMod.ramanujanSum_eq_sum_units]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [inv_one, MulChar.one_apply u.isUnit, one_mul, ZMod.stdAddChar_apply]
  let x : ℤ := -(a : ℤ) * ((u : ZMod m).val : ℤ)
  have hx : (-((a : ZMod m)) * (u : ZMod m)) = (x : ZMod m) := by
    dsimp only [x]
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hx, ZMod.toCircle_intCast]
  congr 1
  dsimp only [x]
  push_cast
  ring

/-- Non-vacuity check at $m = 2, a = 1$ ($\theta = \pi$, $q = -1$): `prop:lerch-L-unit` evaluates to
$-(1 - 2^{1 - s})\,\zeta(s) = \sum_{n \ge 1} (-1)^n n^{-s}$ for $\Re s > 1$. -/
theorem LSeries_cexp_two_one_eq_neg_dirichletEta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ Complex.exp (-2 * (π : ℂ) * I * (1 : ℂ) * (n : ℂ) / (2 : ℂ))) s =
      -((1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) := by
  have hL := LSeries_cexp_eq_polylog 2 1 hs
  simp only [Nat.cast_one, Nat.cast_ofNat] at hL
  rw [hL]
  have hexp : Complex.exp (-2 * (π : ℂ) * I * (1 : ℂ) / (2 : ℂ)) = -1 := by
    rw [show -2 * (π : ℂ) * I * (1 : ℂ) / (2 : ℂ) = -((π : ℂ) * I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hexp, Complex.polylog_def]
  have hsum : ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ s) =
      -(∑' n : ℕ, PaperLib.DirichletEta.dirichletEtaTerm s n) := by
    rw [← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    rw [PaperLib.DirichletEta.dirichletEtaTerm_def, pow_succ', neg_one_mul, neg_div]
  rw [hsum, PaperLib.DirichletEta.tsum_dirichletEtaTerm_eq_one_sub_two_cpow_mul_riemannZeta hs]

/-! ### 2. Repaired Lerch Deformation (`prop:lerch-deformation`) -/

/-- Repaired Lerch deformation (`prop:lerch-deformation`, restoring the missing $m^{-s}$ factor):
for $R > 1$, $m \ge 1$, $a \in \mathbb{N}$, and all $s \in \mathbb{C}$,
$\mathrm{Li}_s(q^{-1}) = m^{-s} \sum_{r=1}^m e^{-2\pi \mathrm{i} a r / m} R^{-r}
\Phi(R^{-m}, s, r / m)$ where $q = R e^{2\pi \mathrm{i} a / m}$. -/
theorem polylog_inv_eq_hurwitzLerchZeta_sum {R : ℝ} (hR : 1 < R) {m : ℕ} (hm : 1 ≤ m) (a : ℕ)
    (s : ℂ) :
    Complex.polylog s (1 / ((R : ℂ) * Complex.exp (2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ)))) =
      (m : ℂ) ^ (-s) * ∑ r ∈ Finset.Icc 1 m,
        Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (r : ℂ) / (m : ℂ)) * (R : ℂ) ^ (-(r : ℂ)) *
          hurwitzLerchZeta ((R : ℂ) ^ (-(m : ℂ))) s ((r : ℂ) / (m : ℂ)) := by
  have hR0 : 0 < R := by linarith
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0.ne'
  have hm0 : m ≠ 0 := by omega
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  let q : ℂ := (R : ℂ) * Complex.exp (2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ))
  have hq_norm : ‖1 / q‖ < 1 := by
    have hnorm_exp : ‖Complex.exp (2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ))‖ = 1 := by
      have harg : 2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ) =
          ((2 * π * (a : ℝ) / (m : ℝ) : ℝ) : ℂ) * I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [one_div, norm_inv, norm_mul, hnorm_exp, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hR0.le]
    exact inv_lt_one_of_one_lt₀ hR
  have hRm_norm : ‖(R : ℂ) ^ (-(m : ℂ))‖ < 1 := by
    rw [cpow_neg_natCast_lnr, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    exact pow_lt_one₀ (inv_nonneg.mpr hR0.le) (inv_lt_one_of_one_lt₀ hR) hm0
  let F : ℕ → ℂ := fun n ↦ (1 / q) ^ (n + 1) / ((n + 1 : ℂ) ^ s)
  have hF_sum : Summable F := Complex.summable_polylog_term s hq_norm
  let G : ℕ → ℕ → ℂ := fun r n ↦ if n % m + 1 = r then F n else 0
  have hsplit : ∀ n : ℕ, F n = ∑ r ∈ Finset.Icc 1 m, G r n := fun n ↦ by
    have hmem : n % m + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, Nat.mod_lt n hm⟩
    rw [Finset.sum_eq_single (n % m + 1)]
    · simp [G]
    · intro r _ hne; simp [G, hne.symm]
    · intro habs; exact absurd hmem habs
  have hG_sum : ∀ r ∈ Finset.Icc 1 m, Summable (G r) := fun r _ ↦
    Summable.of_norm_bounded hF_sum.norm fun n ↦ by
      dsimp only [G]
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg (F n)
  rw [Complex.polylog_def]
  change ∑' n : ℕ, F n = _
  simp_rw [hsplit]
  rw [Summable.tsum_finsetSum hG_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  have hinj : Function.Injective (fun k : ℕ ↦ m * k + r - 1) := fun k₁ k₂ h ↦ by
    dsimp only at h
    have : m * k₁ + r = m * k₂ + r := by omega
    exact mul_left_cancel₀ hm0 (add_right_cancel this)
  have hsupp : Function.support (G r) ⊆ Set.range (fun k : ℕ ↦ m * k + r - 1) := by
    intro n hn
    rw [Function.mem_support, ne_eq] at hn
    dsimp only [G] at hn
    split_ifs at hn with hmod
    · refine ⟨n / m, ?_⟩
      have hdiv : m * (n / m) + n % m = n := Nat.div_add_mod n m
      dsimp only
      rw [← hmod, ← add_assoc, Nat.add_sub_cancel, hdiv]
    · exact absurd rfl hn
  rw [← hinj.tsum_eq hsupp]
  have ha_ne : ∀ k : ℕ, (k : ℂ) + (r : ℂ) / (m : ℂ) ≠ 0 := fun k heq ↦ by
    have hre := congrArg Complex.re heq
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hdiv_re : ((r : ℂ) / (m : ℂ)).re = (r : ℝ) / (m : ℝ) := by
      have : (r : ℂ) / (m : ℂ) = (((r : ℝ) / (m : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [div_pos hr_pos hm_pos]
  have hL := (hasSum_hurwitzLerchZeta_of_norm_lt_one hRm_norm s ha_ne).tsum_eq
  rw [← hL, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hmod : (m * k + r - 1) % m + 1 = r := by
    have h1 : m * k + r - 1 = m * k + (r - 1) := by omega
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r - 1 < m)]
    omega
  have hk_eq : m * k + r - 1 + 1 = m * k + r := by omega
  dsimp only [G, F]
  rw [ite_eq_left hmod, hk_eq]
  have hnum : (1 / q) ^ (m * k + r) =
      Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (r : ℂ) / (m : ℂ)) * (R : ℂ) ^ (-(r : ℂ)) *
        ((R : ℂ) ^ (-(m : ℂ))) ^ k := by
    have hq_inv : 1 / q = (R : ℂ)⁻¹ * Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ)) := by
      dsimp only [q]
      rw [one_div, mul_inv, ← Complex.exp_neg, mul_comm]; ring_nf
    have hexp : (Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ))) ^ (m * k + r) =
        Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (r : ℂ) / (m : ℂ)) := by
      rw [← Complex.exp_nat_mul]
      have hk_cast : ((-(a * k : ℕ) : ℤ) : ℂ) = -((a : ℂ) * (k : ℂ)) := by push_cast; rfl
      have harg : ((m * k + r : ℕ) : ℂ) * (-2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ)) =
          -2 * (π : ℂ) * I * (a : ℂ) * (r : ℂ) / (m : ℂ) +
            ((-(a * k : ℕ) : ℤ) : ℂ) * (2 * (π : ℂ) * I) := by
        rw [hk_cast]; push_cast; field_simp [hmC]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hq_inv, mul_pow, hexp, pow_add, pow_mul, ← cpow_neg_natCast_lnr, ← cpow_neg_natCast_lnr]
    ring
  have hden : ((m * k + r : ℕ) : ℂ) ^ s =
      (m : ℂ) ^ s * ((k : ℂ) + (r : ℂ) / (m : ℂ)) ^ s := by
    have hsplit_r : ((m * k + r : ℕ) : ℂ) =
        (((m : ℝ) : ℂ) * (((k : ℝ) + (r : ℝ) / (m : ℝ) : ℝ) : ℂ)) := by
      push_cast; field_simp [hmC]
    rw [hsplit_r, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (by positivity) s]
    push_cast; rfl
  have hk_eq' : ((m * k + r - 1 : ℕ) : ℂ) + 1 = ((m * k + r : ℕ) : ℂ) := by
    exact_mod_cast hk_eq
  rw [hk_eq', hden, hnum, Complex.cpow_neg (m : ℂ) s]
  have hm_cpow : (m : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hmC)
  field_simp [hm_cpow]

/-- Repaired Lerch deformation (`prop:lerch-deformation`) with explicit `q` parameter. -/
theorem polylog_inv_eq_hurwitzLerchZeta_sum_of_eq {R : ℝ} (hR : 1 < R) {m : ℕ} (hm : 1 ≤ m)
    (a : ℕ) (s : ℂ) {q : ℂ}
    (hq : q = (R : ℂ) * Complex.exp (2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ))) :
    Complex.polylog s (1 / q) =
      (m : ℂ) ^ (-s) * ∑ r ∈ Finset.Icc 1 m,
        Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (r : ℂ) / (m : ℂ)) * (R : ℂ) ^ (-(r : ℂ)) *
          hurwitzLerchZeta ((R : ℂ) ^ (-(m : ℂ))) s ((r : ℂ) / (m : ℂ)) := by
  subst hq; exact polylog_inv_eq_hurwitzLerchZeta_sum hR hm a s

/-- Continuity of the Lerch transcendent factor $\Phi(R^{-m}, s, r / m) \to \zeta(s, r / m)$ as
$R \downarrow 1$ for $\Re s > 1$ and $1 \le r \le m$. -/
theorem tendsto_hurwitzLerchZeta_rpow_neg {m : ℕ} (hm : 1 ≤ m) {r : ℕ} (hr1 : 1 ≤ r)
    (hrm : r ≤ m) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun R : ℝ ↦ hurwitzLerchZeta ((R : ℂ) ^ (-(m : ℂ))) s ((r : ℂ) / (m : ℂ)))
      (𝓝[>] 1) (𝓝 (HurwitzZeta.hurwitzZeta (((r : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) s)) := by
  have hr_mem : (r : ℝ) / (m : ℝ) ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨div_pos (Nat.cast_pos.mpr hr1) (Nat.cast_pos.mpr hm), ?_⟩
    exact (div_le_one (Nat.cast_pos.mpr hm)).mpr (by exact_mod_cast hrm)
  have ha_ne : ∀ n : ℕ, (n : ℂ) + (r : ℂ) / (m : ℂ) ≠ 0 := fun n heq ↦ by
    have hre := congrArg Complex.re heq
    have hdiv : ((r : ℂ) / (m : ℂ)).re = (r : ℝ) / (m : ℝ) := by
      have : (r : ℂ) / (m : ℂ) = (((r : ℝ) / (m : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [hr_mem.1, n.cast_nonneg (α := ℝ)]
  have h1_eq : HurwitzZeta.hurwitzZeta (((r : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) s =
      hurwitzLerchZeta 1 s ((r : ℂ) / (m : ℂ)) := by
    have h := hurwitzLerchZeta_one_eq_hurwitzZeta hr_mem hs
    push_cast at h
    exact h.symm
  rw [h1_eq, hurwitzLerchZeta_of_forall_add_ne_zero 1 s ha_ne]
  let f : ℝ → ℕ → ℂ := fun R n ↦
    (((R : ℂ) ^ (-(m : ℂ))) ^ n) / ((n : ℂ) + (r : ℂ) / (m : ℂ)) ^ s
  let g : ℕ → ℂ := fun n ↦ (1 : ℂ) ^ n / ((n : ℂ) + (r : ℂ) / (m : ℂ)) ^ s
  let bound : ℕ → ℝ := fun n ↦ ‖g n‖
  have h_sum : Summable bound :=
    (summable_hurwitzLerchTerm_of_norm_le_one_of_one_lt_re (z := 1) (by simp) hs ha_ne).norm
  have h_ev : (fun R : ℝ ↦ hurwitzLerchZeta ((R : ℂ) ^ (-(m : ℂ))) s ((r : ℂ) / (m : ℂ))) =ᶠ[𝓝[>] 1]
      fun R : ℝ ↦ ∑' n : ℕ, f R n := by
    filter_upwards [self_mem_nhdsWithin] with R _
    exact hurwitzLerchZeta_of_forall_add_ne_zero _ s ha_ne
  have h_lim : Tendsto (fun R : ℝ ↦ ∑' n : ℕ, f R n) (𝓝[>] 1) (𝓝 (∑' n : ℕ, g n)) := by
    refine tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] 1) h_sum ?_ ?_
    · intro n
      have hpow : Tendsto (fun R : ℝ ↦ ((R : ℂ) ^ (-(m : ℂ))) ^ n) (𝓝[>] 1) (𝓝 ((1 : ℂ) ^ n)) := by
        have hbase : Tendsto (fun R : ℝ ↦ ((R : ℂ)⁻¹) ^ m) (𝓝[>] 1) (𝓝 ((1 : ℂ)⁻¹ ^ m)) := by
          refine (((ContinuousAt.inv₀ (Complex.continuous_ofReal.continuousAt (x := 1))
            (by norm_num)).pow m).tendsto).mono_left nhdsWithin_le_nhds
        simpa [cpow_neg_natCast_lnr] using hbase.pow n
      exact hpow.div_const _
    · filter_upwards [self_mem_nhdsWithin] with R (hR : 1 < R) n
      have hR0 : 0 < R := by linarith
      have hnorm : ‖((R : ℂ) ^ (-(m : ℂ))) ^ n‖ ≤ 1 := by
        rw [cpow_neg_natCast_lnr, norm_pow, norm_pow, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hR0.le]
        exact pow_le_one₀ (pow_nonneg (inv_nonneg.mpr hR0.le) _)
          (pow_le_one₀ (inv_nonneg.mpr hR0.le) (inv_le_one_of_one_le₀ hR.le))
      dsimp only [f, g, bound]
      rw [norm_div, norm_div, one_pow, norm_one]
      exact div_le_div_of_nonneg_right hnorm (norm_nonneg _)
  exact h_lim.congr' h_ev.symm

/-- Continuous deformation limit as $R \downarrow 1$ (`prop:lerch-deformation`, $\Re s > 1$):
$\mathrm{Li}_s((R e^{2\pi \mathrm{i} a / m})^{-1}) \to
m^{-s} \sum_{r=1}^m e^{-2\pi \mathrm{i} a r / m} \zeta(s, r / m)$. -/
theorem tendsto_polylog_inv_nhdsGT_one {m : ℕ} [NeZero m] (a : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Tendsto
      (fun R : ℝ ↦
        Complex.polylog s (1 / ((R : ℂ) * Complex.exp (2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ)))))
      (𝓝[>] 1)
      (𝓝 ((m : ℂ) ^ (-s) * ∑ r ∈ Finset.Icc 1 m,
        Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (r : ℂ) / (m : ℂ)) *
          HurwitzZeta.hurwitzZeta (((r : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) s)) := by
  have hm : 1 ≤ m := NeZero.pos m
  have h_ev :
      (fun R : ℝ ↦
        Complex.polylog s (1 / ((R : ℂ) * Complex.exp (2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ)))))
      =ᶠ[𝓝[>] 1]
      (fun R : ℝ ↦ (m : ℂ) ^ (-s) * ∑ r ∈ Finset.Icc 1 m,
        Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (r : ℂ) / (m : ℂ)) * (R : ℂ) ^ (-(r : ℂ)) *
          hurwitzLerchZeta ((R : ℂ) ^ (-(m : ℂ))) s ((r : ℂ) / (m : ℂ))) := by
    filter_upwards [self_mem_nhdsWithin] with R hR
    exact polylog_inv_eq_hurwitzLerchZeta_sum hR hm a s
  have hsum : Tendsto
      (fun R : ℝ ↦ (m : ℂ) ^ (-s) * ∑ r ∈ Finset.Icc 1 m,
        Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (r : ℂ) / (m : ℂ)) * (R : ℂ) ^ (-(r : ℂ)) *
          hurwitzLerchZeta ((R : ℂ) ^ (-(m : ℂ))) s ((r : ℂ) / (m : ℂ)))
      (𝓝[>] 1)
      (𝓝 ((m : ℂ) ^ (-s) * ∑ r ∈ Finset.Icc 1 m,
        Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (r : ℂ) / (m : ℂ)) *
          HurwitzZeta.hurwitzZeta (((r : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) s)) := by
    refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun r hr ↦ ?_)
    rw [Finset.mem_Icc] at hr
    have hRr : Tendsto (fun R : ℝ ↦ (R : ℂ) ^ (-(r : ℂ))) (𝓝[>] 1) (𝓝 (1 : ℂ)) := by
      have h1 : Tendsto (fun R : ℝ ↦ ((R : ℂ)⁻¹) ^ r) (𝓝[>] 1) (𝓝 ((1 : ℂ)⁻¹ ^ r)) :=
        (((ContinuousAt.inv₀ (Complex.continuous_ofReal.continuousAt (x := 1))
          (by norm_num)).pow r).tendsto).mono_left nhdsWithin_le_nhds
      simpa [cpow_neg_natCast_lnr] using h1
    have hΦ := tendsto_hurwitzLerchZeta_rpow_neg hm hr.1 hr.2 hs
    simpa [mul_assoc] using (tendsto_const_nhds.mul hRr).mul hΦ
  exact hsum.congr' h_ev.symm

/-- Continuous deformation limit of $\mathrm{Li}_s(q^{-1})$ as $R \downarrow 1$ to the unit-circle
Dirichlet series `LSeries` (`prop:lerch-deformation`, $\Re s > 1$). -/
theorem tendsto_polylog_inv_nhdsGT_one_eq_LSeries {m : ℕ} [NeZero m] (a : ℕ) {s : ℂ}
    (hs : 1 < s.re) :
    Tendsto
      (fun R : ℝ ↦
        Complex.polylog s (1 / ((R : ℂ) * Complex.exp (2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ)))))
      (𝓝[>] 1)
      (𝓝 (LSeries (fun n ↦ Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (n : ℂ) / (m : ℂ))) s)) := by
  rw [LSeries_cexp_eq_hurwitzZeta_sum a hs]
  exact tendsto_polylog_inv_nhdsGT_one a hs

/-! ### 3. Residue-Weighted Divisor Balance & Special Cases
(`lem:residue-balance`, `cor:special-cases`) -/

/-- Weighted residue divisor sum
$S_r(n; R) = \sum_{d \mid n,\, 2 \le d < n,\, d \equiv r \pmod m} R^{-d}$
(`lem:residue-balance`). -/
noncomputable def weightedResidueSum (n m r : ℕ) (R : ℝ) : ℝ :=
  ∑ d ∈ n.divisors with 2 ≤ d ∧ d < n ∧ d % m = r, R ^ (-(d : ℝ))

/-- Definitional unfolding of `weightedResidueSum`. -/
theorem weightedResidueSum_def (n m r : ℕ) (R : ℝ) :
    weightedResidueSum n m r R =
      ∑ d ∈ n.divisors with 2 ≤ d ∧ d < n ∧ d % m = r, R ^ (-(d : ℝ)) := by rfl

/-- Vanishing of `weightedResidueSum` at `n = 0`. -/
@[simp] theorem weightedResidueSum_zero (m r : ℕ) (R : ℝ) :
    weightedResidueSum 0 m r R = 0 := by
  simp [weightedResidueSum_def]

/-- Vanishing of `weightedResidueSum` at `n = 1`. -/
@[simp] theorem weightedResidueSum_one (m r : ℕ) (R : ℝ) :
    weightedResidueSum 1 m r R = 0 := by
  rw [weightedResidueSum_def]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [Finset.mem_filter, Nat.divisors_one, Finset.mem_singleton] at hd
  omega

/-- Vanishing of `weightedResidueSum` at every prime `p`. -/
@[simp] theorem weightedResidueSum_prime {p : ℕ} (hp : p.Prime) (m r : ℕ) (R : ℝ) :
    weightedResidueSum p m r R = 0 := by
  rw [weightedResidueSum_def]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [Finset.mem_filter, hp.divisors, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd.1 with rfl | rfl <;> omega

/-- Nonnegativity of `weightedResidueSum` for `0 ≤ R`. -/
theorem weightedResidueSum_nonneg (n m r : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ weightedResidueSum n m r R := by
  rw [weightedResidueSum_def]
  exact Finset.sum_nonneg fun d _ ↦ Real.rpow_nonneg hR _

/-- Residue-weighted divisor balance (`lem:residue-balance`):
for $q = R e^{2\pi \mathrm{i} a / m}$ with $R > 0$, $m \ge 1$, and $n \ge 2$,
$\mathfrak{F}(n, q) = (q - 1) q \sum_{r=0}^{m-1} e^{-2\pi \mathrm{i} a r / m} S_r(n; R)$. -/
theorem primeIndicator_eq_residue_sum {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 1 ≤ m) (a : ℕ)
    {n : ℕ} (hn : 2 ≤ n) {q : ℂ}
    (hq : q = (R : ℂ) * Complex.exp (2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ))) :
    primeIndicator q (n : ℂ) =
      (q - 1) * q * ∑ r ∈ Finset.range m,
        Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (r : ℂ) / (m : ℂ)) *
          (weightedResidueSum n m r R : ℂ) := by
  have hm0 : m ≠ 0 := by omega
  have : NeZero m := ⟨hm0⟩
  rw [primeIndicator_natCast q hn]
  congr 1
  have hterm : ∀ d : ℕ, q ^ (-(d : ℂ)) =
      Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * ((d % m : ℕ) : ℂ) / (m : ℂ)) *
        ((R ^ (-(d : ℝ)) : ℝ) : ℂ) := fun d ↦ by
    have hq_inv : q⁻¹ = (R : ℂ)⁻¹ * Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ)) := by
      rw [hq, mul_inv, ← Complex.exp_neg, mul_comm]; ring_nf
    have hexp : (Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ))) ^ d =
        Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * ((d % m : ℕ) : ℂ) / (m : ℂ)) := by
      rw [← Complex.exp_nat_mul, ← cexp_neg_two_pi_I_mul_div_mod a d]
      congr 1; ring
    have hRpow : ((R : ℂ)⁻¹) ^ d = ((R ^ (-(d : ℝ)) : ℝ) : ℂ) := by
      rw [Real.rpow_neg hR.le, Real.rpow_natCast, inv_pow]; push_cast; rfl
    rw [cpow_neg_natCast_lnr, hq_inv, mul_pow, hexp, hRpow, mul_comm]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range m) (g := fun d ↦ d % m)
      (fun _ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hm))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [weightedResidueSum_def, Complex.ofReal_sum, Finset.mul_sum, Finset.filter_filter]
  simp_rw [and_assoc]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_filter] at hd
  rw [hd.2.2.2]

/-- Orthogonality criterion for integer zeros (`lem:residue-balance`):
for $q = R e^{2\pi \mathrm{i} a / m}$ with $R > 0$, $q \ne 1$, $m \ge 1$, and $n \ge 2$,
$\mathfrak{F}(n, q) = 0$ if and only if
$\sum_{r=0}^{m-1} e^{-2\pi \mathrm{i} a r / m} S_r(n; R) = 0$. -/
theorem primeIndicator_eq_zero_iff_residue_sum_eq_zero {R : ℝ} (hR : 0 < R) {m : ℕ}
    (hm : 1 ≤ m) (a : ℕ) {n : ℕ} (hn : 2 ≤ n) {q : ℂ}
    (hq : q = (R : ℂ) * Complex.exp (2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ))) (hq1 : q ≠ 1) :
    primeIndicator q (n : ℂ) = 0 ↔
      ∑ r ∈ Finset.range m,
        Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (r : ℂ) / (m : ℂ)) *
          (weightedResidueSum n m r R : ℂ) = 0 := by
  have hq0 : q ≠ 0 := by
    rw [hq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _)
  have hpre : (q - 1) * q ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hq1) hq0
  rw [primeIndicator_eq_residue_sum hR hm a hn hq, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hpre, fun h ↦ Or.inr h⟩

/-- Orthogonality criterion when `1 < R` (`q ≠ 1` holds automatically since `1 < ‖q‖`). -/
theorem primeIndicator_eq_zero_iff_residue_sum_eq_zero_of_one_lt {R : ℝ} (hR : 1 < R) {m : ℕ}
    (hm : 1 ≤ m) (a : ℕ) {n : ℕ} (hn : 2 ≤ n) {q : ℂ}
    (hq : q = (R : ℂ) * Complex.exp (2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ))) :
    primeIndicator q (n : ℂ) = 0 ↔
      ∑ r ∈ Finset.range m,
        Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (r : ℂ) / (m : ℂ)) *
          (weightedResidueSum n m r R : ℂ) = 0 := by
  have hq1 : q ≠ 1 := fun heq ↦ by
    have hnorm : ‖q‖ = R := by
      have harg : 2 * (π : ℂ) * I * (a : ℂ) / (m : ℂ) =
          ((2 * π * (a : ℝ) / (m : ℝ) : ℝ) : ℂ) * I := by push_cast; ring
      rw [hq, norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    rw [heq, norm_one] at hnorm; linarith
  exact primeIndicator_eq_zero_iff_residue_sum_eq_zero (by linarith) hm a hn hq hq1

/-- Special case (i) of `cor:special-cases`: at $m = 1, a = 0, R > 1$, the single residue sum
$S_0(n; R)$ is strictly positive for composite $n \ge 2$, recovering
`primeIndicator_eq_zero_iff_prime`. -/
theorem primeIndicator_eq_zero_iff_prime_of_modOne {R : ℝ} (hR : 1 < R) {n : ℕ} (hn : 2 ≤ n) :
    primeIndicator (R : ℂ) (n : ℂ) = 0 ↔ n.Prime := by
  have hq : (R : ℂ) =
      (R : ℂ) * Complex.exp (2 * (π : ℂ) * I * ((0 : ℕ) : ℂ) / ((1 : ℕ) : ℂ)) := by simp
  rw [primeIndicator_eq_zero_iff_residue_sum_eq_zero_of_one_lt hR le_rfl 0 hn hq]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_mul, zero_div,
    Complex.exp_zero, one_mul, Complex.ofReal_eq_zero, weightedResidueSum_def, Nat.mod_one,
    and_true]
  constructor
  · intro hsum
    by_contra hnp
    let d := n.minFac
    have hd_prime : d.Prime := Nat.minFac_prime (by omega)
    have hd_mem : d ∈ n.divisors.filter (fun k ↦ 2 ≤ k ∧ k < n) :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.minFac_dvd n, by omega⟩,
        hd_prime.two_le, lt_of_le_of_ne (Nat.le_of_dvd (by omega) (Nat.minFac_dvd n))
          fun h ↦ hnp (h ▸ hd_prime)⟩
    have hpos : 0 < ∑ k ∈ n.divisors with 2 ≤ k ∧ k < n, R ^ (-(k : ℝ)) :=
      Finset.sum_pos' (fun k _ ↦ Real.rpow_nonneg (by linarith) _)
        ⟨d, hd_mem, Real.rpow_pos_of_pos (by linarith) _⟩
    linarith
  · intro hp
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [Finset.mem_filter, hp.divisors, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd.1 with rfl | rfl <;> omega

/-- Special case (ii) of `cor:special-cases`: at $q = -1$ ($m = 2, a = 1, R = 1$),
$\mathfrak{F}(n, -1) = 2 (S_0(n; 1) - S_1(n; 1))$. -/
theorem primeIndicator_neg_one_eq_sub_weightedResidueSum {n : ℕ} (hn : 2 ≤ n) :
    primeIndicator (-1 : ℂ) (n : ℂ) =
      2 * ((weightedResidueSum n 2 0 1 : ℂ) - (weightedResidueSum n 2 1 1 : ℂ)) := by
  have hq : (-1 : ℂ) =
      ((1 : ℝ) : ℂ) * Complex.exp (2 * (π : ℂ) * I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) := by
    rw [Complex.ofReal_one, one_mul,
      show 2 * (π : ℂ) * I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) = (π : ℂ) * I by push_cast; ring,
      Complex.exp_pi_mul_I]
  rw [primeIndicator_eq_residue_sum zero_lt_one (by decide : 1 ≤ 2) 1 hn hq]
  have hrange : Finset.range 2 = {0, 1} := by decide
  rw [hrange, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_mul, Nat.cast_one, mul_one,
    Nat.cast_ofNat]
  rw [show -2 * (π : ℂ) * I / (2 : ℂ) = -((π : ℂ) * I) by ring, Complex.exp_neg,
    Complex.exp_pi_mul_I, inv_neg, inv_one]
  ring

/-- Special case (ii) of `cor:special-cases` (`lem:qminus1-integer-zeros`):
for $n \ge 2$, $\mathfrak{F}(n, -1) = 0 \iff n$ is prime or $v_2(n) = 1$
($2 \mid n \land 4 \nmid n$). -/
theorem primeIndicator_neg_one_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) :
    primeIndicator (-1 : ℂ) (n : ℂ) = 0 ↔ n.Prime ∨ (Even n ∧ ¬ 4 ∣ n) := by
  rw [primeIndicator_neg_one_eq_sub_weightedResidueSum hn, mul_eq_zero,
    or_iff_right (by norm_num : (2 : ℂ) ≠ 0), sub_eq_zero, Complex.ofReal_inj]
  have hcount : ∀ r : ℕ, weightedResidueSum n 2 r 1 =
      ((n.divisors.filter fun d ↦ 2 ≤ d ∧ d < n ∧ d % 2 = r).card : ℝ) := fun r ↦ by
    rw [weightedResidueSum_def]
    simp only [Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcount 0, hcount 1, Nat.cast_inj]
  set E := n.divisors.filter fun d ↦ 2 ≤ d ∧ d < n ∧ d % 2 = 0
  set O := n.divisors.filter fun d ↦ 2 ≤ d ∧ d < n ∧ d % 2 = 1
  by_cases hev : Even n
  · obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hev
    have hk0 : k ≠ 0 := by omega
    by_cases hk_even : Even k
    · have h4 : 4 ∣ 2 * k := by obtain ⟨t, rfl⟩ := even_iff_two_dvd.mp hk_even; exact ⟨t, by ring⟩
      have hk_ge2 : 2 ≤ k := by obtain ⟨t, rfl⟩ := even_iff_two_dvd.mp hk_even; omega
      have hne_p : ¬ (2 * k).Prime := fun hp ↦ by
        rcases hp.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 k) with h | h <;> omega
      have hcard : O.card < E.card := by
        have hinj : O.card ≤ (E.erase 2).card := by
          refine Finset.card_le_card_of_injOn (fun d ↦ 2 * d) ?_ ?_
          · intro d hd
            simp only [O, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
            have hd_odd : Odd d := Nat.odd_iff.mpr hd.2.2.2
            have hd_dvd_k : d ∣ k :=
              (Nat.coprime_two_right.mpr hd_odd).dvd_of_dvd_mul_left hd.1.1
            have h2d_lt : 2 * d < 2 * k := by
              have hle : d ≤ k := Nat.le_of_dvd (by omega) hd_dvd_k
              have hne : d ≠ k := fun heq ↦ by
                rw [heq] at hd_odd; exact (Nat.not_odd_iff_even.mpr hk_even) hd_odd
              omega
            simp only [E, Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors]
            refine ⟨by omega, ⟨mul_dvd_mul_left 2 hd_dvd_k, by omega⟩, by omega, h2d_lt, ?_⟩
            exact Nat.mul_mod_right 2 d
          · intro d₁ _ d₂ _ h; dsimp only at h; omega
        have h2_mem : 2 ∈ E := by
          simp only [E, Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨dvd_mul_right 2 k, by omega⟩, le_rfl, by omega, by decide⟩
        have hlt := Finset.card_erase_lt_of_mem h2_mem
        omega
      have hev' : Even (2 * k) := even_iff_two_dvd.mpr (dvd_mul_right 2 k)
      simp only [hev', h4, not_true_eq_false, and_false, hne_p, or_self, iff_false]
      omega
    · have hk_odd : Odd k := Nat.not_even_iff_odd.mp hk_even
      have h4 : ¬ 4 ∣ 2 * k := fun ⟨t, ht⟩ ↦ by
        have : Even k := even_iff_two_dvd.mpr ⟨t, by omega⟩
        exact hk_even this
      have hev' : Even (2 * k) := even_iff_two_dvd.mpr (dvd_mul_right 2 k)
      simp only [hev', h4, not_false_eq_true, and_true, or_true, iff_true]
      refine Finset.card_bij (fun d _ ↦ if d = 2 then k else d / 2) ?_ ?_ ?_
      · intro d hd
        simp only [E, O, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
        split_ifs with hd2
        · exact ⟨⟨dvd_mul_left k 2, by omega⟩, by omega, by omega, Nat.odd_iff.mp hk_odd⟩
        · have hd_even : 2 ∣ d := Nat.dvd_of_mod_eq_zero hd.2.2.2
          obtain ⟨q, rfl⟩ := hd_even
          have hq_dvd : q ∣ k := (mul_dvd_mul_iff_left (by omega : (2 : ℕ) ≠ 0)).mp hd.1.1
          have hq_odd : q % 2 = 1 := by
            by_contra hq0
            have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
            exact h4 ((mul_dvd_mul_left 2 h2q).trans hd.1.1)
          rw [Nat.mul_div_right q (by omega)]
          exact ⟨⟨hq_dvd.trans (dvd_mul_left k 2), by omega⟩, by omega, by omega, hq_odd⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [E, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
        split_ifs at heq with h1 h2
        · rw [h1, h2]
        · exfalso
          have h2d₂ : 2 ∣ d₂ := Nat.dvd_of_mod_eq_zero hd₂.2.2.2
          obtain ⟨q, rfl⟩ := h2d₂
          have heq' : k = q := by simpa using heq
          omega
        · exfalso
          have h2d₁ : 2 ∣ d₁ := Nat.dvd_of_mod_eq_zero hd₁.2.2.2
          obtain ⟨q, rfl⟩ := h2d₁
          have heq' : q = k := by simpa using heq
          omega
        · omega
      · intro q hq
        simp only [E, O, Finset.mem_filter, Nat.mem_divisors] at hq ⊢
        have hq_dvd : q ∣ k :=
          (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hq.2.2.2)).dvd_of_dvd_mul_left hq.1.1
        by_cases hqk : q = k
        · refine ⟨2, ?_, by simp [hqk]⟩
          exact ⟨⟨dvd_mul_right 2 k, by omega⟩, le_rfl, by omega, by decide⟩
        · refine ⟨2 * q, ?_, ?_⟩
          · refine ⟨⟨mul_dvd_mul_left 2 hq_dvd, by omega⟩, by omega, ?_, by omega⟩
            have hq_le : q ≤ k := Nat.le_of_dvd (by omega) hq_dvd
            omega
          · rw [ite_eq_right (by omega)]; omega
  · have hn_odd : n % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hev)
    have hE0 : E = ∅ := Finset.filter_eq_empty_iff.mpr fun d hd ↦ by
      rw [Nat.mem_divisors] at hd
      intro hmem
      have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero hmem.2.2
      have h2n : 2 ∣ n := h2d.trans hd.1
      omega
    have hO_eq : O = n.divisors.filter fun d ↦ 2 ≤ d ∧ d < n := by
      ext d
      simp only [O, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨fun ⟨hd, h2, hlt, _⟩ ↦ ⟨hd, h2, hlt⟩, fun ⟨hd, h2, hlt⟩ ↦ ⟨hd, h2, hlt, ?_⟩⟩
      by_contra hmod
      have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
      have h2n : 2 ∣ n := h2d.trans hd.1
      omega
    rw [hE0, Finset.card_empty, hO_eq]
    simp only [hev, false_and, or_false]
    constructor
    · intro hcard
      by_contra hnp
      let d := n.minFac
      have hd_prime : d.Prime := Nat.minFac_prime (by omega)
      have hd_mem : d ∈ n.divisors.filter (fun k ↦ 2 ≤ k ∧ k < n) :=
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.minFac_dvd n, by omega⟩,
          hd_prime.two_le, lt_of_le_of_ne (Nat.le_of_dvd (by omega) (Nat.minFac_dvd n))
            fun h ↦ hnp (h ▸ hd_prime)⟩
      have hpos : 0 < (n.divisors.filter fun k ↦ 2 ≤ k ∧ k < n).card :=
        Finset.card_pos.mpr ⟨d, hd_mem⟩
      omega
    · intro hp
      have hempty : (n.divisors.filter fun d ↦ 2 ≤ d ∧ d < n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d hd
        rw [hp.divisors, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl <;> omega
      rw [hempty, Finset.card_empty]

/-- Special case (iii) of `cor:special-cases`: $n = 8$ is a composite integer zero for $q = i$. -/
theorem primeIndicator_I_eight : primeIndicator Complex.I (8 : ℂ) = 0 := by
  have hdiv : ((8 : ℕ).divisors.filter fun d ↦ 2 ≤ d ∧ d < 8) = {2, 4} := by decide
  rw [show (8 : ℂ) = ((8 : ℕ) : ℂ) by norm_num, primeIndicator_natCast Complex.I (by decide),
    hdiv, Finset.sum_pair (by decide : (2 : ℕ) ≠ 4), cpow_neg_natCast_lnr, cpow_neg_natCast_lnr,
    Complex.inv_I]
  norm_num [pow_succ, Complex.I_sq]

/-- Special case (iii) of `cor:special-cases`: $n = 8$ is a composite integer zero for $q = -i$. -/
theorem primeIndicator_neg_I_eight : primeIndicator (-Complex.I) (8 : ℂ) = 0 := by
  have hdiv : ((8 : ℕ).divisors.filter fun d ↦ 2 ≤ d ∧ d < 8) = {2, 4} := by decide
  rw [show (8 : ℂ) = ((8 : ℕ) : ℂ) by norm_num, primeIndicator_natCast (-Complex.I) (by decide),
    hdiv, Finset.sum_pair (by decide : (2 : ℕ) ≠ 4), cpow_neg_natCast_lnr, cpow_neg_natCast_lnr,
    inv_neg, Complex.inv_I, neg_neg]
  norm_num [pow_succ, Complex.I_sq]

/-- Composite integer zeros are completely suppressed once $|q| \ge 2$ (`cor:special-cases` (iv)):
for any $q \in \mathbb{C}$ with $2 \le \|q\|$ and any integer $n \ge 2$,
$\mathfrak{F}(n, q) = 0 \iff n$ is prime. -/
theorem primeIndicator_eq_zero_iff_prime_of_two_le_norm {q : ℂ} (hq : 2 ≤ ‖q‖) {n : ℕ}
    (hn : 2 ≤ n) :
    primeIndicator q (n : ℂ) = 0 ↔ n.Prime := by
  constructor
  · intro hz
    by_contra hnp
    have hq_gt : 1 < ‖q‖ := by linarith
    have hq0 : q ≠ 0 := norm_pos_iff.mp (by linarith)
    have hq1 : q - 1 ≠ 0 := fun h ↦ by
      have : ‖q‖ = 1 := by rw [sub_eq_zero.mp h, norm_one]
      linarith
    rw [primeIndicator_natCast q hn, mul_eq_zero] at hz
    have hsum0 : ∑ d ∈ n.divisors with 2 ≤ d ∧ d < n, q ^ (-(d : ℂ)) = 0 :=
      hz.resolve_left (mul_ne_zero hq1 hq0)
    set S := n.divisors.filter fun d ↦ 2 ≤ d ∧ d < n
    let d₀ := n.minFac
    have hd₀_prime : d₀.Prime := Nat.minFac_prime (by omega)
    have hd₀_mem : d₀ ∈ S := Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.minFac_dvd n, by omega⟩, hd₀_prime.two_le,
        lt_of_le_of_ne (Nat.le_of_dvd (by omega) (Nat.minFac_dvd n)) fun h ↦ hnp (h ▸ hd₀_prime)⟩
    have hsplit : q ^ (-(d₀ : ℂ)) + ∑ d ∈ S.erase d₀, q ^ (-(d : ℂ)) = 0 := by
      rwa [Finset.add_sum_erase S (fun d ↦ q ^ (-(d : ℂ))) hd₀_mem]
    have hnorm_eq : ‖q ^ (-(d₀ : ℂ))‖ = ‖∑ d ∈ S.erase d₀, q ^ (-(d : ℂ))‖ := by
      rw [eq_neg_of_add_eq_zero_left hsplit, norm_neg]
    let r : ℝ := ‖q‖⁻¹
    have hr_pos : 0 < r := inv_pos.mpr (by linarith)
    have hr_le : r ≤ 1 / 2 := by
      dsimp only [r]; rw [one_div]; exact inv_anti₀ zero_lt_two hq
    have hr_lt : r < 1 := by linarith
    have hsub_ico : S.erase d₀ ⊆ Finset.Ico (d₀ + 1) n := by
      intro d hd
      rw [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors] at hd
      have hmin_le : d₀ ≤ d := Nat.minFac_le_of_dvd hd.2.2.1 hd.2.1.1
      exact Finset.mem_Ico.mpr ⟨by omega, hd.2.2.2⟩
    have htail_le : ‖∑ d ∈ S.erase d₀, q ^ (-(d : ℂ))‖ ≤
        ∑ d ∈ Finset.Ico (d₀ + 1) n, r ^ d := by
      calc ‖∑ d ∈ S.erase d₀, q ^ (-(d : ℂ))‖
        _ ≤ ∑ d ∈ S.erase d₀, ‖q ^ (-(d : ℂ))‖ := norm_sum_le _ _
        _ = ∑ d ∈ S.erase d₀, r ^ d := Finset.sum_congr rfl fun d _ ↦ by
              rw [cpow_neg_natCast_lnr, norm_pow, norm_inv]
        _ ≤ ∑ d ∈ Finset.Ico (d₀ + 1) n, r ^ d :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun _ _ _ ↦ pow_nonneg hr_pos.le _
    have hico_lt : ∑ d ∈ Finset.Ico (d₀ + 1) n, r ^ d < r ^ d₀ := by
      by_cases hne : d₀ + 1 < n
      · have hrew : ∑ d ∈ Finset.Ico (d₀ + 1) n, r ^ d =
            r ^ (d₀ + 1) * ∑ k ∈ Finset.range (n - (d₀ + 1)), r ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun d _ ↦ d - (d₀ + 1))
            (fun d hd ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hd; omega))
            (fun d₁ hd₁ d₂ hd₂ h ↦ by rw [Finset.mem_Ico] at hd₁ hd₂; omega)
            (fun k hk ↦ ⟨k + (d₀ + 1), Finset.mem_Ico.mpr
              ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩, by omega⟩)
            (fun d hd ↦ by
              rw [Finset.mem_Ico] at hd
              rw [← pow_add, show d₀ + 1 + (d - (d₀ + 1)) = d by omega])
        rw [hrew, geom_sum_eq hr_lt.ne]
        have hk_pos : 0 < r ^ (n - (d₀ + 1)) := pow_pos hr_pos _
        have h1r_pos : 0 < 1 - r := by linarith
        have hnum_lt : (r ^ (n - (d₀ + 1)) - 1) / (r - 1) < 1 / (1 - r) := by
          rw [← neg_div_neg_eq, neg_sub, neg_sub]
          exact div_lt_div_of_pos_right (by linarith) h1r_pos
        have hr_div_le : r / (1 - r) ≤ 1 := (div_le_one h1r_pos).mpr (by linarith)
        calc r ^ (d₀ + 1) * ((r ^ (n - (d₀ + 1)) - 1) / (r - 1))
          _ < r ^ (d₀ + 1) * (1 / (1 - r)) := mul_lt_mul_of_pos_left hnum_lt (pow_pos hr_pos _)
          _ = r ^ d₀ * (r / (1 - r)) := by rw [pow_succ]; ring
          _ ≤ r ^ d₀ * 1 := mul_le_mul_of_nonneg_left hr_div_le (pow_nonneg hr_pos.le _)
          _ = r ^ d₀ := mul_one _
      · have hempty : Finset.Ico (d₀ + 1) n = ∅ := Finset.Ico_eq_empty (by omega)
        rw [hempty, Finset.sum_empty]
        exact pow_pos hr_pos d₀
    have hd₀_norm : ‖q ^ (-(d₀ : ℂ))‖ = r ^ d₀ := by
      rw [cpow_neg_natCast_lnr, norm_pow, norm_inv]
    linarith
  · exact primeIndicator_eq_zero_of_prime q

/-- Tangent-matched suppression for $|q| \ge 2$:
$\mathfrak{F}^{\sharp}(n, q) = 0 \iff n$ is prime for every $2 \le n$ (`cor:special-cases` (iv)). -/
theorem sharpIndicator_eq_zero_iff_prime_of_two_le_norm {q : ℂ} (hq : 2 ≤ ‖q‖) {n : ℕ}
    (hn : 2 ≤ n) :
    sharpIndicator q (n : ℂ) = 0 ↔ n.Prime := by
  rw [sharpIndicator_natCast]
  exact primeIndicator_eq_zero_iff_prime_of_two_le_norm hq hn

/-! ### 4. Repaired Phase-Locking Condition (`prop:phase-locking`) -/

/-- For negative real parameters $q = -Q$ ($Q \in \mathbb{R}$) and real $x \in \mathbb{R}$,
`rawSum (-Q : ℂ) (x : ℂ)` is real-valued, i.e. its imaginary part vanishes unconditionally. -/
theorem rawSum_neg_ofReal_im (Q x : ℝ) : (rawSum (-Q : ℂ) (x : ℂ)).im = 0 := by
  have hreal : rawSum (-Q : ℂ) (x : ℂ) =
      ((∑' i : ℕ, if i < 2 then (0 : ℝ) else ((-Q)⁻¹ ^ i) * phiReal x i : ℝ) : ℂ) := by
    rw [rawSum_def, Complex.ofReal_tsum]
    refine tsum_congr fun i ↦ ?_
    split_ifs
    · simp
    · rw [cpow_neg_natCast_lnr, ← ofReal_phiReal]
      push_cast; rfl
  rw [hreal, Complex.ofReal_im]

/-- Repaired phase-locking condition (`prop:phase-locking`, general complex case):
if $q = R e^{\mathrm{i}\theta}$ with $R > 0$, $\theta = \arg q$, $\mathfrak{F}^{\sharp}(x, q) = 0$
for $x \in \mathbb{R}$, AND $\Im S_q(x) = 0$, then
$\cos(\theta x)\,\theta S_1(x) = \sin(\theta x)(1 + (\log R)\,S_1(x))$. -/
theorem sharpIndicator_eq_zero_phase_condition {q : ℂ} {R θ x : ℝ} (hR : 0 < R)
    (hq : q = (R : ℂ) * Complex.exp (I * (θ : ℂ))) (hθ : θ = Complex.arg q)
    (hz : sharpIndicator q (x : ℂ) = 0) (him : (rawSum q (x : ℂ)).im = 0) :
    Real.cos (θ * x) * (θ * periodicNormalizer x) =
      Real.sin (θ * x) * (1 + Real.log R * periodicNormalizer x) := by
  by_cases hq1 : q = 1
  · have hθ0 : θ = 0 := by rw [hθ, hq1, Complex.arg_one]
    simp [hθ0]
  · have hq0 : q ≠ 0 := by
      rw [hq]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _)
    have hpre : (q - 1) * q ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hq1) hq0
    rw [sharpIndicator_eq_mul, mul_eq_zero] at hz
    have hdiff : rawSum q (x : ℂ) =
        q ^ (-(x : ℂ)) * (1 + Complex.log q * periodicNormalizerC (x : ℂ)) :=
      sub_eq_zero.mp (hz.resolve_left hpre)
    have hnorm : ‖q‖ = R := by
      rw [hq, norm_mul, mul_comm I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hR.le]
    have hlog : Complex.log q = (Real.log R : ℂ) + (θ : ℂ) * I := by
      apply Complex.ext
      · simp [Complex.log_re, hnorm]
      · simp [Complex.log_im, hθ]
    have hpow : q ^ (-(x : ℂ)) = ((R ^ (-x) : ℝ) : ℂ) *
        ((Real.cos (θ * x) : ℂ) - (Real.sin (θ * x) : ℂ) * I) := by
      rw [Complex.cpow_def_of_ne_zero hq0, hlog]
      have harg : ((Real.log R : ℂ) + (θ : ℂ) * I) * -(x : ℂ) =
          ((-Real.log R * x : ℝ) : ℂ) + ((-(θ * x) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp,
        Real.rpow_def_of_pos hR, Real.cos_neg, Real.sin_neg,
        show Real.log R * -x = -Real.log R * x by ring]
      push_cast
      ring
    have hcorr_im : (q ^ (-(x : ℂ)) * (1 + Complex.log q * periodicNormalizerC (x : ℂ))).im =
        R ^ (-x) * (Real.cos (θ * x) * (θ * periodicNormalizer x) -
          Real.sin (θ * x) * (1 + Real.log R * periodicNormalizer x)) := by
      rw [hpow, hlog, ← ofReal_periodicNormalizer]
      have hbr : (1 : ℂ) + ((Real.log R : ℂ) + (θ : ℂ) * I) * (periodicNormalizer x : ℂ) =
          (((1 + Real.log R * periodicNormalizer x : ℝ) : ℂ)) +
            (((θ * periodicNormalizer x : ℝ) : ℂ)) * I := by
        push_cast; ring
      rw [hbr]
      simp only [mul_assoc]
      rw [Complex.im_ofReal_mul]
      simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im]
      ring
    have him0 : (q ^ (-(x : ℂ)) * (1 + Complex.log q * periodicNormalizerC (x : ℂ))).im = 0 := by
      rw [← hdiff, him]
    rw [hcorr_im, mul_eq_zero] at him0
    exact sub_eq_zero.mp (him0.resolve_left (Real.rpow_pos_of_pos hR _).ne')

/-- Tangent form of the repaired phase-locking condition (`prop:phase-locking`, general complex
case). -/
theorem sharpIndicator_eq_zero_tan {q : ℂ} {R θ x : ℝ} (hR : 0 < R)
    (hq : q = (R : ℂ) * Complex.exp (I * (θ : ℂ))) (hθ : θ = Complex.arg q)
    (hz : sharpIndicator q (x : ℂ) = 0) (him : (rawSum q (x : ℂ)).im = 0)
    (hcos : Real.cos (θ * x) ≠ 0) (hden : 1 + Real.log R * periodicNormalizer x ≠ 0) :
    Real.tan (θ * x) = θ * periodicNormalizer x / (1 + Real.log R * periodicNormalizer x) := by
  have hrel := sharpIndicator_eq_zero_phase_condition hR hq hθ hz him
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos hden]
  linarith

/-- Unconditional phase-locking condition (`prop:phase-locking`) for negative real parameters
$q = -Q$ ($Q > 1$): since `rawSum (-Q : ℂ) (x : ℂ)` is real,
$\mathfrak{F}^{\sharp}(x, -Q) = 0$ implies
$\cos(\pi x)\,\pi S_1(x) = \sin(\pi x)(1 + (\log Q)\,S_1(x))$. -/
theorem sharpIndicator_neg_eq_zero_phase_condition {Q : ℝ} (hQ : 1 < Q) {x : ℝ}
    (hz : sharpIndicator (-Q : ℂ) (x : ℂ) = 0) :
    Real.cos (π * x) * (π * periodicNormalizer x) =
      Real.sin (π * x) * (1 + Real.log Q * periodicNormalizer x) := by
  have hQ0 : 0 < Q := by linarith
  have hq : (-Q : ℂ) = (Q : ℂ) * Complex.exp (I * (π : ℂ)) := by
    rw [mul_comm I (π : ℂ), Complex.exp_pi_mul_I]; ring
  have hθ : π = Complex.arg (-Q : ℂ) := by
    rw [show (-Q : ℂ) = ((-Q : ℝ) : ℂ) by push_cast; rfl,
      Complex.arg_ofReal_of_neg (by linarith : -Q < 0)]
  exact sharpIndicator_eq_zero_phase_condition hQ0 hq hθ hz (rawSum_neg_ofReal_im Q x)

/-- Tangent form of `prop:phase-locking` for negative real parameters $q = -Q$ ($Q > 1$). -/
theorem sharpIndicator_neg_eq_zero_tan {Q : ℝ} (hQ : 1 < Q) {x : ℝ}
    (hz : sharpIndicator (-Q : ℂ) (x : ℂ) = 0) (hcos : Real.cos (π * x) ≠ 0)
    (hden : 1 + Real.log Q * periodicNormalizer x ≠ 0) :
    Real.tan (π * x) = π * periodicNormalizer x / (1 + Real.log Q * periodicNormalizer x) := by
  have hrel := sharpIndicator_neg_eq_zero_phase_condition hQ hz
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos hden]
  linarith

/-- Reduction of the phase-locking condition at $q = -1$ ($R = 1, \theta = \pi$, L1573--1575)
to $\sin^3(\pi x) = 0$, forcing $x \in \mathbb{Z}$. -/
theorem phase_condition_neg_one_iff_sin_cube (x : ℝ) :
    (Real.cos (π * x) * (π * periodicNormalizer x) =
      Real.sin (π * x) * (1 + Real.log 1 * periodicNormalizer x)) ↔
      Real.sin (π * x) ^ 3 = 0 := by
  rw [Real.log_one, zero_mul, add_zero, mul_one, periodicNormalizer_def]
  have hS : π * (Real.sin (2 * π * x) / (2 * π)) = Real.sin (π * x) * Real.cos (π * x) := by
    rw [show 2 * π * x = 2 * (π * x) by ring, Real.sin_two_mul]
    field_simp [Real.pi_ne_zero]
  rw [hS]
  have htrig : Real.cos (π * x) * (Real.sin (π * x) * Real.cos (π * x)) - Real.sin (π * x) =
      -(Real.sin (π * x) ^ 3) := by
    have hcs := Real.sin_sq_add_cos_sq (π * x)
    calc Real.cos (π * x) * (Real.sin (π * x) * Real.cos (π * x)) - Real.sin (π * x)
      _ = Real.sin (π * x) * (Real.cos (π * x) ^ 2 - 1) := by ring
      _ = Real.sin (π * x) * (-(Real.sin (π * x) ^ 2)) := by
            congr 1; linarith
      _ = -(Real.sin (π * x) ^ 3) := by ring
  constructor
  · intro h
    rw [sub_eq_zero.mpr h] at htrig
    linarith
  · intro h
    rw [h, neg_zero, sub_eq_zero] at htrig
    exact htrig

/-- Non-real counterexample showing why `(rawSum q (x : ℂ)).im = 0` is essential in
`prop:phase-locking`: for $q = 2 e^{\mathrm{i}\pi / 4}$ and the prime $x = 3$,
$\mathfrak{F}^{\sharp}(3, q) = 0$, yet $\Im S_q(3) \ne 0$ and the phase-locking relation fails. -/
theorem sharpIndicator_two_mul_exp_pi_div_four_three_eq_zero_and_phase_locking_fails :
    let q : ℂ := (2 : ℂ) * Complex.exp (I * ((π / 4 : ℝ) : ℂ))
    1 < ‖q‖ ∧ Complex.arg q = π / 4 ∧ sharpIndicator q (3 : ℂ) = 0 ∧
      (rawSum q (3 : ℂ)).im ≠ 0 ∧
      Real.cos ((π / 4 : ℝ) * 3) * ((π / 4 : ℝ) * periodicNormalizer 3) ≠
        Real.sin ((π / 4 : ℝ) * 3) * (1 + Real.log 2 * periodicNormalizer 3) := by
  intro q
  have harg_eq : Complex.arg q = π / 4 := by
    have hmem : (π / 4 : ℝ) ∈ Set.Ioc (-π) π :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hq_rew : q = ((2 : ℝ) : ℂ) * (Complex.cos (π / 4 : ℝ) + Complex.sin (π / 4 : ℝ) * I) := by
      dsimp only [q]
      rw [mul_comm I _, Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      push_cast; rfl
    rw [hq_rew]
    exact Complex.arg_mul_cos_add_sin_mul_I zero_lt_two hmem
  have hnorm : ‖q‖ = 2 := by
    dsimp only [q]
    rw [norm_mul, mul_comm I _, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_ofNat]
  have hz : sharpIndicator q (3 : ℂ) = 0 := by
    simpa using sharpIndicator_eq_zero_of_prime q Nat.prime_three
  have him : (rawSum q (3 : ℂ)).im ≠ 0 := by
    have hq0 : q ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; norm_num)
    have hq1 : q ≠ 1 := fun h ↦ by rw [h, norm_one] at hnorm; norm_num at hnorm
    have hz' := hz
    rw [sharpIndicator_eq_mul, mul_eq_zero] at hz'
    have hraw : rawSum q (3 : ℂ) = q ^ (-((3 : ℕ) : ℂ)) := by
      have h0 := sub_eq_zero.mp (hz'.resolve_left (mul_ne_zero (sub_ne_zero.mpr hq1) hq0))
      have hper : periodicNormalizerC (3 : ℂ) = 0 := by
        rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, ← ofReal_periodicNormalizer]
        have hp3 : periodicNormalizer (3 : ℝ) = 0 := by simpa using periodicNormalizer_natCast 3
        rw [hp3, Complex.ofReal_zero]
      rw [hper, mul_zero, add_zero, mul_one] at h0
      rw [show ((3 : ℕ) : ℂ) = (3 : ℂ) by norm_num]
      exact h0
    rw [hraw, cpow_neg_natCast_lnr]
    have hpow : q ^ (3 : ℕ) = 8 * Complex.exp (I * ((3 * π / 4 : ℝ) : ℂ)) := by
      dsimp only [q]
      rw [mul_pow, show (2 : ℂ) ^ 3 = 8 by norm_num, ← Complex.exp_nat_mul]
      congr 1; congr 1; push_cast; ring
    have hqinv : (q⁻¹) ^ (3 : ℕ) = (8⁻¹ : ℂ) * Complex.exp (((-(3 * π / 4) : ℝ) : ℂ) * I) := by
      rw [inv_pow, hpow, mul_inv, ← Complex.exp_neg]
      congr 1; congr 1; push_cast; ring
    rw [hqinv, Complex.exp_ofReal_mul_I]
    have hsin : Real.sin (-(3 * π / 4)) < 0 := by
      rw [Real.sin_neg, neg_lt_zero, show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.sin_pi_sub]
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have him_val : ((8⁻¹ : ℂ) * (((Real.cos (-(3 * π / 4)) : ℝ) : ℂ) +
        ((Real.sin (-(3 * π / 4)) : ℝ) : ℂ) * I)).im = 8⁻¹ * Real.sin (-(3 * π / 4)) := by
      simp only [show (8⁻¹ : ℂ) = ((8⁻¹ : ℝ) : ℂ) by norm_num,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
    rw [him_val]
    exact mul_ne_zero (by norm_num) hsin.ne
  have hfail : Real.cos ((π / 4 : ℝ) * 3) * ((π / 4 : ℝ) * periodicNormalizer 3) ≠
      Real.sin ((π / 4 : ℝ) * 3) * (1 + Real.log 2 * periodicNormalizer 3) := by
    have hS0 : periodicNormalizer (3 : ℝ) = 0 := by
      simpa using periodicNormalizer_natCast 3
    rw [hS0, mul_zero, mul_zero, mul_zero, add_zero, mul_one]
    have hsin_pos : 0 < Real.sin ((π / 4 : ℝ) * 3) := by
      rw [show (π / 4 : ℝ) * 3 = π - π / 4 by ring, Real.sin_pi_sub]
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    exact hsin_pos.ne
  exact ⟨by rw [hnorm]; norm_num, harg_eq, hz, him, hfail⟩

/-! ### 5. Negative Real Parameters $q = -Q < -1$ (`sec:qlessminus1`) -/

/-- Weighted alternating Dirichlet eta function (`sec:qlessminus1`):
$\eta_Q(s) = \sum_{n \ge 1} \frac{(-1)^{n-1}}{Q^n n^s}$ (entire for $Q > 1$). -/
noncomputable def weightedEta (Q : ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n / ((Q : ℂ) ^ (n + 1) * ((n + 1 : ℕ) : ℂ) ^ s)

/-- Definitional unfolding of `weightedEta`. -/
theorem weightedEta_def (Q : ℝ) (s : ℂ) :
    weightedEta Q s =
      ∑' n : ℕ, (-1 : ℂ) ^ n / ((Q : ℂ) ^ (n + 1) * ((n + 1 : ℕ) : ℂ) ^ s) := by rfl

/-- Absolute summability of the defining series of `weightedEta Q s` for `1 < Q`. -/
theorem summable_norm_weightedEta_term {Q : ℝ} (hQ : 1 < Q) (s : ℂ) :
    Summable (fun n : ℕ ↦ ‖(-1 : ℂ) ^ n / ((Q : ℂ) ^ (n + 1) * ((n + 1 : ℕ) : ℂ) ^ s)‖) := by
  have hnorm : ‖-1 / (Q : ℂ)‖ < 1 := by
    rw [norm_div, norm_neg, norm_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact (div_lt_one (by linarith)).mpr hQ
  refine (Complex.summable_norm_polylog_term s hnorm).congr fun n ↦ ?_
  have hterm : (-1 / (Q : ℂ)) ^ (n + 1) / ((n + 1 : ℂ) ^ s) =
      -((-1 : ℂ) ^ n / ((Q : ℂ) ^ (n + 1) * ((n + 1 : ℕ) : ℂ) ^ s)) := by
    rw [div_pow, pow_succ (-1 : ℂ), pow_succ (Q : ℂ)]; push_cast; ring
  rw [hterm, norm_neg]

/-- Summability of the defining series of `weightedEta Q s` for `1 < Q`. -/
theorem summable_weightedEta_term {Q : ℝ} (hQ : 1 < Q) (s : ℂ) :
    Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n / ((Q : ℂ) ^ (n + 1) * ((n + 1 : ℕ) : ℂ) ^ s)) :=
  (summable_norm_weightedEta_term hQ s).of_norm

/-- Polylogarithm relation (`sec:qlessminus1`): $\eta_Q(s) = -\mathrm{Li}_s(-1 / Q)$ for $Q > 1$. -/
theorem weightedEta_eq_neg_polylog {Q : ℝ} (hQ : 1 < Q) (s : ℂ) :
    weightedEta Q s = -Complex.polylog s (-1 / (Q : ℂ)) := by
  have hnorm : ‖-1 / (Q : ℂ)‖ < 1 := by
    rw [norm_div, norm_neg, norm_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact (div_lt_one (by linarith)).mpr hQ
  have hsum : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n / ((Q : ℂ) ^ (n + 1) * ((n + 1 : ℕ) : ℂ) ^ s))
      (-Complex.polylog s (-1 / (Q : ℂ))) := by
    rw [Complex.polylog_def]
    refine (Complex.summable_polylog_term s hnorm).hasSum.neg.congr_fun fun n ↦ ?_
    rw [div_pow, pow_succ (-1 : ℂ), pow_succ (Q : ℂ)]; push_cast; ring
  rw [weightedEta_def, hsum.tsum_eq]

/-- Hurwitz--Lerch relation for `weightedEta`:
$\eta_Q(s) = Q^{-1}\,\Phi(-1 / Q, s, 1)$ for $Q > 1$. -/
theorem weightedEta_eq_mul_hurwitzLerchZeta {Q : ℝ} (hQ : 1 < Q) (s : ℂ) :
    weightedEta Q s = (1 / (Q : ℂ)) * hurwitzLerchZeta (-1 / (Q : ℂ)) s 1 := by
  have hnorm : ‖-1 / (Q : ℂ)‖ < 1 := by
    rw [norm_div, norm_neg, norm_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact (div_lt_one (by linarith)).mpr hQ
  have hsum := hasSum_polylog_hurwitzLerchZeta hnorm s
  have hpoly : Complex.polylog s (-1 / (Q : ℂ)) =
      (-1 / (Q : ℂ)) * hurwitzLerchZeta (-1 / (Q : ℂ)) s 1 :=
    (Complex.hasSum_polylog s hnorm).unique hsum
  rw [weightedEta_eq_neg_polylog hQ s, hpoly]
  ring

/-- Entireness of $s \mapsto \eta_Q(s)$ on $\mathbb{C}$ for $Q > 1$ (`sec:qlessminus1`). -/
theorem differentiable_weightedEta {Q : ℝ} (hQ : 1 < Q) :
    Differentiable ℂ (weightedEta Q) := by
  intro s₀
  let R : ℝ := ‖s₀‖ + 1
  obtain ⟨k, hk⟩ := exists_nat_ge R
  let U : Set ℂ := Metric.ball 0 R
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hs₀U : s₀ ∈ U := by simp only [U, Metric.mem_ball, dist_zero_right, R]; linarith
  have hQ_pos : 0 < Q := by linarith
  let f : ℕ → ℂ → ℂ := fun n s ↦
    ((-1 : ℂ) ^ n / (Q : ℂ) ^ (n + 1)) * ((n + 1 : ℕ) : ℂ) ^ (-s)
  let u : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ) ^ k) * Q⁻¹ ^ (n + 1)
  have hu : Summable u := by
    have hnorm : ‖Q⁻¹‖ < 1 := by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hQ_pos.le)]
      exact inv_lt_one_of_one_lt₀ hQ
    have hbase := summable_pow_mul_geometric_of_norm_lt_one k hnorm
    simpa [u, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hbase
  have hf_diff : ∀ n : ℕ, DifferentiableOn ℂ (f n) U := fun n ↦ by
    have hn0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact ((differentiable_id.neg.const_cpow (Or.inl hn0)).const_mul _).differentiableOn
  have hf_le : ∀ (n : ℕ) (s : ℂ), s ∈ U → ‖f n s‖ ≤ u n := fun n s hs ↦ by
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
    have hs_re : -s.re ≤ (k : ℝ) := by
      rw [Metric.mem_ball, dist_zero_right] at hs
      have := (Complex.abs_re_le_norm s).trans_lt hs
      linarith [(abs_lt.mp this).1]
    have hcast : ((n + 1 : ℕ) : ℂ) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
    dsimp only [f, u]
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hQ_pos.le, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      Complex.neg_re, one_div, inv_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le h1 hs_re).trans_eq (Real.rpow_natCast _ k)
  have hfn : weightedEta Q = fun s ↦ ∑' n : ℕ, f n s := funext fun s ↦ by
    rw [weightedEta_def]
    refine tsum_congr fun n ↦ ?_
    dsimp only [f]
    rw [Complex.cpow_neg, ← div_eq_mul_inv, div_div]
  rw [hfn]
  exact (Complex.differentiableOn_tsum_of_summable_norm hu hf_diff hU_open hf_le).differentiableAt
    (hU_open.mem_nhds hs₀U)

/-- Entireness of $\mathfrak{F}(z, -Q)$ for $Q > 1$ (`sec:qlessminus1`). -/
theorem differentiable_primeIndicator_neg {Q : ℝ} (hQ : 1 < Q) :
    Differentiable ℂ (primeIndicator (-Q : ℂ)) :=
  differentiable_primeIndicator (one_lt_norm_neg_ofReal hQ)

/-- Exact divisor-sum evaluation of $\mathfrak{F}(n, -Q)$ at integers $n \ge 2$:
$\mathfrak{F}(n, -Q) = Q (Q + 1) \sum_{d \mid n,\, 2 \le d < n} (-Q)^{-d}$ (`sec:qlessminus1`). -/
theorem primeIndicator_neg_natCast (Q : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    primeIndicator (-Q : ℂ) (n : ℂ) =
      (Q : ℂ) * ((Q : ℂ) + 1) * ∑ d ∈ n.divisors with 2 ≤ d ∧ d < n, (-Q : ℂ) ^ (-(d : ℂ)) := by
  rw [primeIndicator_natCast (-Q : ℂ) hn]
  congr 1; ring

/-- Dirichlet series factorization for the Fejér sum in the negative regime $q = -Q < -1$
(`prop:qlessminus1-dirichlet`):
$\sum_{n \ge 2} \mathfrak{S}(n, -Q) n^{-s} = Q(Q + 1)\,\zeta(s)\,(1/Q - \eta_Q(s))$ for $\Re s > 1$.
-/
theorem LSeries_fejerSum_neg_ge_two {Q : ℝ} (hQ : 1 < Q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ if n < 2 then 0 else fejerSum (-Q : ℂ) (n : ℂ)) s =
      (Q : ℂ) * ((Q : ℂ) + 1) * riemannZeta s * (1 / (Q : ℂ) - weightedEta Q s) := by
  rw [LSeries_fejerSum_ge_two (one_lt_norm_neg_ofReal hQ) hs]
  have hpre : ((-Q : ℂ) - 1) * (-Q : ℂ) = (Q : ℂ) * ((Q : ℂ) + 1) := by ring
  have hfac : Complex.polylog s (1 / (-Q : ℂ)) - (-Q : ℂ)⁻¹ =
      1 / (Q : ℂ) - weightedEta Q s := by
    rw [show (1 / (-Q : ℂ)) = (-1 / (Q : ℂ)) by ring,
      show (-Q : ℂ)⁻¹ = -(1 / (Q : ℂ)) by ring,
      weightedEta_eq_neg_polylog hQ s]
    ring
  rw [hpre, hfac]

/-- Repaired Dirichlet series factorization for the prime indicator in the negative regime
$q = -Q < -1$ (`prop:qlessminus1-dirichlet`, matching L1626 with $1/Q - \eta_Q(s)$):
$\sum_{n \ge 2} \mathfrak{F}(n, -Q) n^{-s} = Q(Q + 1)(\zeta(s) - 1)(1/Q - \eta_Q(s))$
for $\Re s > 1$. -/
theorem LSeries_primeIndicator_neg_ge_two {Q : ℝ} (hQ : 1 < Q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ if n < 2 then 0 else primeIndicator (-Q : ℂ) (n : ℂ)) s =
      (Q : ℂ) * ((Q : ℂ) + 1) * (riemannZeta s - 1) * (1 / (Q : ℂ) - weightedEta Q s) := by
  rw [LSeries_primeIndicator_ge_two (one_lt_norm_neg_ofReal hQ) hs]
  have hpre : ((-Q : ℂ) - 1) * (-Q : ℂ) = (Q : ℂ) * ((Q : ℂ) + 1) := by ring
  have hfac : Complex.polylog s (1 / (-Q : ℂ)) - (-Q : ℂ)⁻¹ =
      1 / (Q : ℂ) - weightedEta Q s := by
    rw [show (1 / (-Q : ℂ)) = (-1 / (Q : ℂ)) by ring,
      show (-Q : ℂ)⁻¹ = -(1 / (Q : ℂ)) by ring,
      weightedEta_eq_neg_polylog hQ s]
    ring
  rw [hpre, hfac]

/-- Explicit example $q = -2$ ($Q = 2$) of `prop:qlessminus1-dirichlet` (L1631--1636) for
`fejerSum`: $\sum_{n \ge 2} \mathfrak{S}(n, -2) n^{-s} = 6\,\zeta(s)(1/2 - \eta_2(s))$. -/
theorem LSeries_fejerSum_neg_two {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ if n < 2 then 0 else fejerSum (-2 : ℂ) (n : ℂ)) s =
      6 * riemannZeta s * (1 / 2 - weightedEta 2 s) := by
  simpa [show (2 : ℂ) * ((2 : ℂ) + 1) = 6 by norm_num,
    show (-((2 : ℝ) : ℂ)) = (-2 : ℂ) by norm_num] using
    LSeries_fejerSum_neg_ge_two (Q := 2) one_lt_two hs

/-- Explicit example $q = -2$ ($Q = 2$) of `prop:qlessminus1-dirichlet` (L1631--1636) for
`primeIndicator`: $\sum_{n \ge 2} \mathfrak{F}(n, -2) n^{-s} = 6\,(\zeta(s) - 1)(1/2 - \eta_2(s))$.
-/
theorem LSeries_primeIndicator_neg_two {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ if n < 2 then 0 else primeIndicator (-2 : ℂ) (n : ℂ)) s =
      6 * (riemannZeta s - 1) * (1 / 2 - weightedEta 2 s) := by
  simpa [show (2 : ℂ) * ((2 : ℂ) + 1) = 6 by norm_num,
    show (-((2 : ℝ) : ℂ)) = (-2 : ℂ) by norm_num] using
    LSeries_primeIndicator_neg_ge_two (Q := 2) one_lt_two hs

/-- Witness showing that Appendix G (`app:q-negative`, L2882--2886) omits the $1 / Q$ term:
at $Q = 2$ and $s = 2$, the Dirichlet series differs from $6(\zeta(2) - 1)(-\eta_2(2))$. -/
theorem LSeries_primeIndicator_neg_two_ne_omitted_inv :
    LSeries (fun n ↦ if n < 2 then 0 else primeIndicator (-2 : ℂ) (n : ℂ)) 2 ≠
      2 * (2 + 1) * (riemannZeta 2 - 1) * (-weightedEta 2 2) := by
  rw [LSeries_primeIndicator_neg_two (by norm_num : 1 < (2 : ℂ).re)]
  intro heq
  have hzeta_gt : 1 < (riemannZeta 2).re := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num : 1 < (2 : ℂ).re)]
    have hsumR : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (2 : ℕ)) := by
      have h := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h
    have htsum : ∑' n : ℕ, 1 / ((n + 1 : ℂ) ^ (2 : ℂ)) =
        ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (2 : ℕ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      have h2 : ((2 : ℂ)) = ((2 : ℕ) : ℂ) := by norm_num
      rw [h2, Complex.cpow_natCast]; push_cast; rfl
    have h1 : Summable (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ (2 : ℕ)) :=
      (summable_nat_add_iff 1).mpr hsumR
    have htail : 0 < ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ (2 : ℕ) := by
      have hnn : 0 ≤ ∑' n : ℕ, 1 / (((n + 1 + 1 : ℕ) : ℝ) + 1) ^ (2 : ℕ) :=
        tsum_nonneg fun _ ↦ by positivity
      rw [h1.tsum_eq_zero_add]
      have hterm0 : (0 : ℝ) < 1 / (((0 + 1 : ℕ) : ℝ) + 1) ^ (2 : ℕ) := by norm_num
      linarith
    rw [htsum, Complex.ofReal_re, hsumR.tsum_eq_zero_add]
    have h00 : 1 / ((0 : ℝ) + 1) ^ (2 : ℕ) = 1 := by norm_num
    rw [Nat.cast_zero, h00]
    linarith
  have hzeta1 : riemannZeta 2 - 1 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hne0 : (6 : ℂ) * (riemannZeta 2 - 1) ≠ 0 := mul_ne_zero (by norm_num) hzeta1
  have hsub : 6 * (riemannZeta 2 - 1) * (1 / 2 : ℂ) = 0 := by
    calc 6 * (riemannZeta 2 - 1) * (1 / 2 : ℂ)
      _ = 6 * (riemannZeta 2 - 1) * (1 / 2 - weightedEta 2 2) -
            2 * (2 + 1) * (riemannZeta 2 - 1) * (-weightedEta 2 2) := by ring
      _ = 0 := sub_eq_zero.mpr heq
  rw [mul_eq_zero] at hsub
  rcases hsub with h | h
  · exact hne0 h
  · norm_num at h

/-- Prime-vanishing property in the negative regime (`lem:qlessminus1-prime`):
$\mathfrak{F}(p, -Q) = 0$ for every prime $p$ and $Q \in \mathbb{R}$. -/
theorem primeIndicator_neg_eq_zero_of_prime (Q : ℝ) {p : ℕ} (hp : p.Prime) :
    primeIndicator (-Q : ℂ) (p : ℂ) = 0 :=
  primeIndicator_eq_zero_of_prime (-Q : ℂ) hp

/-- Sharp prime-vanishing property in the negative regime (Remark L1647):
$\mathfrak{F}^{\sharp}(p, -Q) = 0$ for every prime $p$ and $Q \in \mathbb{R}$. -/
theorem sharpIndicator_neg_eq_zero_of_prime (Q : ℝ) {p : ℕ} (hp : p.Prime) :
    sharpIndicator (-Q : ℂ) (p : ℂ) = 0 :=
  sharpIndicator_eq_zero_of_prime (-Q : ℂ) hp

/-- Tangent matching at integers for $q = -Q < -1$ (Remark L1647):
$\mathfrak{F}^{\sharp}'(m, -Q) = 0$ for every $m \in \mathbb{Z}$ when $Q > 1$. -/
theorem hasDerivAt_sharpIndicator_neg_intCast {Q : ℝ} (hQ : 1 < Q) (m : ℤ) :
    HasDerivAt (sharpIndicator (-Q : ℂ)) 0 (m : ℂ) :=
  hasDerivAt_sharpIndicator_intCast (one_lt_norm_neg_ofReal hQ) m

/-- Derivative form of tangent matching at integers for $q = -Q < -1$. -/
@[simp] theorem deriv_sharpIndicator_neg_intCast {Q : ℝ} (hQ : 1 < Q) (m : ℤ) :
    deriv (sharpIndicator (-Q : ℂ)) (m : ℂ) = 0 :=
  (hasDerivAt_sharpIndicator_neg_intCast hQ m).deriv

/-- Composite positive sign witness at $Q = 2, n = 4$ (`lem:qlessminus1-prime`, L1637):
$\mathfrak{F}(4, -2) = 3 / 2 > 0$. -/
theorem primeIndicator_neg_two_four :
    primeIndicator (-2 : ℂ) (4 : ℂ) = 3 / 2 ∧
      0 < (primeIndicator (-2 : ℂ) (4 : ℂ)).re ∧
      (primeIndicator (-2 : ℂ) (4 : ℂ)).im = 0 := by
  have hdiv : ((4 : ℕ).divisors.filter fun d ↦ 2 ≤ d ∧ d < 4) = {2} := by decide
  have hval : primeIndicator (-2 : ℂ) (4 : ℂ) = 3 / 2 := by
    rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, primeIndicator_natCast (-2 : ℂ) (by decide),
      hdiv, Finset.sum_singleton, cpow_neg_natCast_lnr]
    norm_num
  refine ⟨hval, ?_, ?_⟩ <;> rw [hval] <;> norm_num

/-- Composite negative sign witness at $Q = 2, n = 9$ (`lem:qlessminus1-prime`, L1637):
$\mathfrak{F}(9, -2) = -3 / 4 < 0$, confirming sign alternation at composites when $Q > 1$. -/
theorem primeIndicator_neg_two_nine :
    primeIndicator (-2 : ℂ) (9 : ℂ) = -(3 / 4) ∧
      (primeIndicator (-2 : ℂ) (9 : ℂ)).re < 0 ∧
      (primeIndicator (-2 : ℂ) (9 : ℂ)).im = 0 := by
  have hdiv : ((9 : ℕ).divisors.filter fun d ↦ 2 ≤ d ∧ d < 9) = {3} := by decide
  have hval : primeIndicator (-2 : ℂ) (9 : ℂ) = -(3 / 4) := by
    rw [show (9 : ℂ) = ((9 : ℕ) : ℂ) by norm_num, primeIndicator_natCast (-2 : ℂ) (by decide),
      hdiv, Finset.sum_singleton, cpow_neg_natCast_lnr]
    norm_num
  refine ⟨hval, ?_, ?_⟩ <;> rw [hval] <;> norm_num

end Papers.arxiv_2509_12297
