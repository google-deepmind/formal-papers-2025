module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runfeng Liu, Qi Wang, "On the
   cross-correlation properties of large-size families of Costas arrays", arXiv:2506.12559,
   https://arxiv.org/abs/2506.12559. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Runfeng Liu and Qi Wang,
"On the cross-correlation properties of large-size families of Costas arrays",
arXiv:2506.12559 (v2), https://arxiv.org/abs/2506.12559.
Original paper copyright (c) 2025 Runfeng Liu and Qi Wang, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

import PaperLib.NumberTheory.ExponentialSum.KummerCount
import PaperLib.NumberTheory.ExponentialSum.MonicLSeries
import TauCeti.FieldTheory.FunctionField.Place.Extension.Radical
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Residue
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Kummer.Extension

/-!
# Kummer Function-Field Covers and Power-Factorization Lemmas for the Weil Bound

This module establishes the algebraic-closure power-factorization equivalences, root-multiplicity
identities, Kummer function-field irreducibility and exact-constant-field criteria over
$\mathbb{F}_p(X)$, and the $p = 5$ sharpness counterexamples supporting the Weil multiplicative
character sum bound (Lemma 2, `\label{lem-weilbound}` of `arXiv:2506.12559v2`, `fca-rev.tex`):
* `counterexample_weil_bound_unscaled_power_mod_five`: concrete counterexample at $p = 5$
  showing that merely excluding unscaled powers $g(x)^m \in \mathbb{F}_p[x]$ fails when
  $f(x) = c g(x)^m$ has a non-$m$-th-power leading coefficient $c \in \mathbb{F}_p^\times$.
* `counterexample_weil_bound_splittingField_power_mod_five`: shows the same witness also fails to
  be an $m$-th power over `f.SplittingField`, demonstrating why the algebraic closure
  `AlgebraicClosure (ZMod p)` (or scalar scaling $c g(x)^m$) is required.
* `exists_C_mul_pow_iff_exists_map_eq_pow_algebraicClosure` and
  `not_exists_C_mul_pow_iff_not_exists_map_eq_pow_algebraicClosure`: algebraic equivalence between
  $f = c g^m$ over $\mathbb{F}_p$ and $f = h^m$ over $\overline{\mathbb{F}_p}$.
* `card_toFinset_roots_map_splittingField_eq_sum_natDegree`: the number of distinct roots of
  $f \ne 0$ in `f.SplittingField` equals the sum of degrees of its distinct monic irreducible
  factors over $\mathbb{F}_p$.
* `irreducible_X_pow_sub_C_ratFunc_poly` and `isIntegrallyClosedIn_adjoinRoot_ratFunc_poly`:
  irreducibility of $Y^d - f(X)$ over $\mathbb{F}_p(X)$ and exactness of the constant field
  $\mathbb{F}_p$ in the Kummer extension $\mathbb{F}_p(X)[Y]/(Y^d - f(X))$.

## Main declarations

* `Papers.«arxiv-2506.12559».counterexample_weil_bound_unscaled_power_mod_five`
* `Papers.«arxiv-2506.12559».counterexample_weil_bound_splittingField_power_mod_five`
* `Papers.«arxiv-2506.12559».exists_C_mul_pow_of_map_eq_pow`
* `Papers.«arxiv-2506.12559».exists_C_mul_pow_iff_exists_map_eq_pow_algebraicClosure`
* `Papers.«arxiv-2506.12559».not_exists_C_mul_pow_iff_not_exists_map_eq_pow_algebraicClosure`
* `Papers.«arxiv-2506.12559».card_toFinset_roots_map_splittingField_eq_sum_natDegree`
* `Papers.«arxiv-2506.12559».irreducible_X_pow_sub_C_ratFunc_poly`
* `Papers.«arxiv-2506.12559».isIntegrallyClosedIn_adjoinRoot_ratFunc_poly`

## Source correspondence

Section `\label{sec-pre}` of `fca-rev.tex` (`arXiv:2506.12559v2`):
* Lemma 2 (`\label{lem-weilbound}`, lines 241–247): hypotheses, sharpness counterexamples, and
  Kummer function-field cover prerequisites.

## Formalization notes

In `fca-rev.tex` (`arXiv:2506.12559v2`, Section 2, Lemma 2,
line 242), the cited condition from Lidl and Niederreiter (1997, Theorem 5.41) that
$f \in \mathbb{F}_p[x]$ is not of the form $c g(x)^m$ (or equivalently not an $m$-th power over
$\overline{\mathbb{F}_p}[x]$) is stated as "suppose that $f$ is not an $m$-th power of a
polynomial". Without allowing a scalar factor $c \in \mathbb{F}_p$ (or working over
$\overline{\mathbb{F}_p}[x]$), the literal condition over $\mathbb{F}_p[x]$ (and even over the
splitting field of $f$) admits counterexamples such as $f(x) = 2(x - 1)^2 \in \mathbb{F}_5[x]$
with the quadratic character $\psi$ of order $m = 2$, $a = 1$, and $d = 1$.
-/

@[expose] public section

namespace Papers.arxiv_2506_12559

open Polynomial Finset TauCeti
open scoped BigOperators IntermediateField

/-! ### 1. Counterexamples at `p = 5` to the unscaled and splitting-field power hypotheses -/

section Counterexamples

private def leg5 (x : ZMod 5) : ℤ :=
  if x = 0 then 0 else if x = 1 ∨ x = 4 then 1 else -1

private lemma leg5_one : leg5 1 = 1 := by decide
private lemma leg5_two : leg5 2 = -1 := by decide
private lemma leg5_mul (a b : ZMod 5) : leg5 (a * b) = leg5 a * leg5 b := by revert a b; decide
private lemma leg5_sq_unit (u : (ZMod 5)ˣ) : leg5 (u : ZMod 5) ^ 2 = 1 := by revert u; decide
private lemma sq_ne_two_mod_five (c : ZMod 5) : c ^ 2 ≠ 2 := by revert c; decide
private lemma two_ne_zero_mod_five : (2 : ZMod 5) ≠ 0 := by decide

private noncomputable def leg5MulChar : MulChar (ZMod 5) ℂ where
  toFun x := (leg5 x : ℂ)
  map_one' := by simp [leg5_one]
  map_mul' a b := by rw [leg5_mul a b, Int.cast_mul]
  map_nonunit' a ha := by
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    simp [not_ne_iff.mp fun h ↦ ha (isUnit_iff_ne_zero.mpr h), leg5]

private lemma orderOf_leg5MulChar : orderOf leg5MulChar = 2 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hsq : leg5MulChar ^ 2 = 1 := by
    ext u; rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    change ((leg5 (u : ZMod 5) : ℤ) : ℂ) ^ 2 = 1
    rw [← Int.cast_pow, leg5_sq_unit u, Int.cast_one]
  have hne1 : leg5MulChar ≠ 1 := fun h ↦ by
    have h2 : leg5MulChar 2 = 1 := by
      rw [h, MulChar.one_apply (isUnit_iff_ne_zero.mpr two_ne_zero_mod_five)]
    change ((leg5 2 : ℤ) : ℂ) = 1 at h2; rw [leg5_two] at h2; norm_num at h2
  have hpos := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by omega, hsq⟩)
  have hle := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hsq)
  have hne1_ord : orderOf leg5MulChar ≠ 1 := fun h ↦ hne1 (orderOf_eq_one_iff.mp h)
  omega

private lemma norm_sum_counterexample_poly :
    ‖∑ x : ZMod 5, leg5MulChar ((1 : ZMod 5) * (C (2 : ZMod 5) * (X - 1) ^ 2).eval x)‖ = 4 := by
  have hsum : (∑ x : ZMod 5, leg5 ((1 : ZMod 5) * (2 * (x - 1) ^ 2))) = -4 := by decide
  have heq : (∑ x : ZMod 5, leg5MulChar ((1 : ZMod 5) *
      (C (2 : ZMod 5) * (X - 1) ^ 2).eval x)) = -4 := by
    rw [sum_congr rfl fun x _ ↦ show _ = ((leg5 ((1 : ZMod 5) * (2 * (x - 1) ^ 2)) : ℤ) : ℂ) by
      simp [leg5MulChar], ← Int.cast_sum, hsum]
    norm_num
  rw [heq, norm_neg]; norm_num

attribute [local instance 10] Classical.decEq Classical.propDecidable

private lemma counterexample_poly_ne_zero : (C (2 : ZMod 5) * (X - 1) ^ 2 : (ZMod 5)[X]) ≠ 0 :=
  fun h0 ↦ two_ne_zero_mod_five (by
    simpa using congrArg (fun g : (ZMod 5)[X] ↦ g.eval 0) h0)

private lemma counterexample_poly_leadingCoeff :
    (C (2 : ZMod 5) * (X - 1) ^ 2 : (ZMod 5)[X]).leadingCoeff = 2 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [leadingCoeff_mul, leadingCoeff_C, ← map_one C,
    ((monic_X_sub_C (1 : ZMod 5)).pow 2).leadingCoeff, mul_one]

private lemma roots_toFinset_counterexample_poly :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let f : (ZMod 5)[X] := C (2 : ZMod 5) * (X - 1) ^ 2
    f.roots.toFinset = ({1} : Finset (ZMod 5)) ∧
      (f.map (algebraMap (ZMod 5) f.SplittingField)).roots.toFinset =
        ({1} : Finset f.SplittingField) := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro _ f
  have hf_ne := counterexample_poly_ne_zero
  refine ⟨?_, ?_⟩
  · ext x; rw [Multiset.mem_toFinset, mem_roots hf_ne, IsRoot.def, mem_singleton]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]
    exact ⟨fun hx ↦ sub_eq_zero.mp (eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp hx).resolve_left two_ne_zero_mod_five)), by rintro rfl; simp⟩
  · ext z; rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hf_ne), IsRoot.def,
      eval_map, mem_singleton]
    simp only [f, eval₂_mul, eval₂_C, eval₂_pow, eval₂_sub, eval₂_X, eval₂_one]
    refine ⟨fun hz ↦ (mul_eq_zero.mp hz).elim
      (fun h20 ↦ absurd ((algebraMap (ZMod 5) f.SplittingField).injective
        (h20.trans (map_zero _).symm)) two_ne_zero_mod_five)
      (fun hz1 ↦ sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz1)), by rintro rfl; simp⟩

/-- **Counterexample to the unscaled $\mathbb{F}_p[X]$ power hypothesis (`p = 5`)**:
at $p = 5$, taking $\psi$ to be the Legendre character of order $m = 2$,
$f(X) = 2(X - 1)^2 \in \mathbb{F}_5[X]$, and $a = 1$, $f$ has $d = 1$ distinct root and is not a
square in $\mathbb{F}_5[X]$, yet $\left|\sum_{x \in \mathbb{F}_5} \psi(a f(x))\right| = 4 > 0 =
(d - 1)\sqrt{5}$. -/
theorem counterexample_weil_bound_unscaled_power_mod_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (ψ : MulChar (ZMod 5) ℂ) (f : (ZMod 5)[X]) (a : ZMod 5),
      orderOf ψ = 2 ∧
      1 < orderOf ψ ∧
      f.roots.toFinset.card = 1 ∧
      (f.map (algebraMap (ZMod 5) f.SplittingField)).roots.toFinset.card = 1 ∧
      (¬ ∃ g : (ZMod 5)[X], f = g ^ orderOf ψ) ∧
      ‖∑ x : ZMod 5, ψ (a * f.eval x)‖ = 4 ∧
      ((1 : ℝ) - 1) * Real.sqrt 5 < ‖∑ x : ZMod 5, ψ (a * f.eval x)‖ := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let f : (ZMod 5)[X] := C (2 : ZMod 5) * (X - 1) ^ 2
  have hroots := roots_toFinset_counterexample_poly
  have hnot_pow : ¬ ∃ g : (ZMod 5)[X], f = g ^ orderOf leg5MulChar := by
    rintro ⟨g, hg⟩; rw [orderOf_leg5MulChar] at hg
    have hlc := congrArg leadingCoeff hg
    rw [counterexample_poly_leadingCoeff, leadingCoeff_pow] at hlc
    exact sq_ne_two_mod_five g.leadingCoeff hlc.symm
  refine ⟨leg5MulChar, f, 1, orderOf_leg5MulChar, by rw [orderOf_leg5MulChar]; decide,
    by rw [hroots.1, card_singleton], by rw [hroots.2, card_singleton],
    hnot_pow, norm_sum_counterexample_poly, by rw [norm_sum_counterexample_poly]; norm_num⟩

/-- **Counterexample to replacing `AlgebraicClosure (ZMod p)` by `f.SplittingField`**:
for the same witness at $p = 5$ with $f(X) = 2(X - 1)^2$, $f$ splits already over $\mathbb{F}_5$,
so $f.\mathrm{SplittingField} \simeq \mathbb{F}_5$ and $2$ remains a nonsquare there; hence $f$
is not a square in $f.\mathrm{SplittingField}[X]$ either, while the character sum has norm $4 > 0$.
-/
theorem counterexample_weil_bound_splittingField_power_mod_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (ψ : MulChar (ZMod 5) ℂ) (f : (ZMod 5)[X]) (a : ZMod 5),
      orderOf ψ = 2 ∧
      (f.map (algebraMap (ZMod 5) f.SplittingField)).roots.toFinset.card = 1 ∧
      (¬ ∃ g : f.SplittingField[X],
        f.map (algebraMap (ZMod 5) f.SplittingField) = g ^ orderOf ψ) ∧
      ‖∑ x : ZMod 5, ψ (a * f.eval x)‖ = 4 ∧
      ((1 : ℝ) - 1) * Real.sqrt 5 < ‖∑ x : ZMod 5, ψ (a * f.eval x)‖ := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let f : (ZMod 5)[X] := C (2 : ZMod 5) * (X - 1) ^ 2
  have hroots := roots_toFinset_counterexample_poly
  have hnot_pow : ¬ ∃ g : f.SplittingField[X],
      f.map (algebraMap (ZMod 5) f.SplittingField) = g ^ orderOf leg5MulChar := by
    rintro ⟨g, hg⟩; rw [orderOf_leg5MulChar] at hg
    let ι := algebraMap (ZMod 5) f.SplittingField
    have hroot_sub : f.rootSet f.SplittingField ⊆ (⊥ : Subalgebra (ZMod 5) f.SplittingField) := by
      intro z hz
      rw [mem_rootSet_of_ne counterexample_poly_ne_zero] at hz
      have hmem : z ∈ (f.map ι).roots.toFinset := by
        rwa [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero counterexample_poly_ne_zero),
          IsRoot.def, eval_map]
      rw [hroots.2, mem_singleton] at hmem; exact hmem ▸ one_mem _
    have hadj_le := Algebra.adjoin_le hroot_sub
    rw [Polynomial.SplittingField.adjoin_rootSet] at hadj_le
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hadj_le trivial : g.leadingCoeff ∈ ⊥)
    have hlc := congrArg leadingCoeff hg
    rw [Polynomial.leadingCoeff_map_of_injective ι.injective, counterexample_poly_leadingCoeff,
      leadingCoeff_pow, ← hc, ← map_pow] at hlc
    exact sq_ne_two_mod_five c (ι.injective hlc).symm
  refine ⟨leg5MulChar, f, 1, orderOf_leg5MulChar, by rw [hroots.2, card_singleton], hnot_pow,
    norm_sum_counterexample_poly, by rw [norm_sum_counterexample_poly]; norm_num⟩

end Counterexamples

attribute [local instance 10] Classical.decEq Classical.propDecidable

/-! ### 2. Normalized factorization, algebraic-closure power equivalence, and root counts -/

section AlgebraicEquivalence

variable {p : ℕ} [Fact p.Prime]

/-- Canonical factorization of a polynomial `f : (ZMod p)[X]` into its leading coefficient times
the product of its distinct normalized irreducible factors raised to their multiplicities. -/
theorem eq_leadingCoeff_mul_prod_count {f : (ZMod p)[X]} :
    f = C f.leadingCoeff *
      ∏ q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
        q ^ (UniqueFactorizationMonoid.normalizedFactors f).count q := by
  conv_lhs => rw [← Polynomial.leadingCoeff_mul_prod_normalizedFactors f]
  congr 1
  exact Finset.prod_multiset_count _

/-- Every member of `(UniqueFactorizationMonoid.normalizedFactors f).toFinset` for `f ≠ 0` is
irreducible, monic, divides `f`, and has multiplicity at least `1`. -/
theorem mem_normalizedFactors_props {f q : (ZMod p)[X]} (hf : f ≠ 0)
    (hq : q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset) :
    Irreducible q ∧ q.Monic ∧ q ∣ f ∧
      1 ≤ (UniqueFactorizationMonoid.normalizedFactors f).count q := by
  have hmem := Multiset.mem_toFinset.mp hq
  obtain ⟨hirr, hmon, hdvd⟩ := (Polynomial.mem_normalizedFactors_iff hf).mp hmem
  exact ⟨hirr, hmon, hdvd, Multiset.count_pos.mpr hmem⟩

/-- Over any field extension $K$ of $\mathbb{F}_p$, if $f$ maps to an $m$-th power in $K[X]$
for $m > 0$, then $f = c g_0^m$ already in $\mathbb{F}_p[X]$. -/
theorem exists_C_mul_pow_of_map_eq_pow {K : Type*} [Field K] [Algebra (ZMod p) K] {m : ℕ}
    (hm : 0 < m) {f : (ZMod p)[X]} {g : K[X]} (hg : f.map (algebraMap (ZMod p) K) = g ^ m) :
    ∃ (c : ZMod p) (g₀ : (ZMod p)[X]), f = C c * g₀ ^ m := by
  by_cases hf0 : f = 0
  · exact ⟨0, 0, by simp [hf0, zero_pow hm.ne']⟩
  let nf := UniqueFactorizationMonoid.normalizedFactors f
  let S := nf.toFinset
  let ι := algebraMap (ZMod p) K
  have hdvd_count : ∀ q ∈ S, m ∣ nf.count q := by
    intro q hq
    obtain ⟨hq_irr, hq_mon, _, _⟩ := mem_normalizedFactors_props hf0 hq
    have hqm_sqf : Squarefree (q.map ι) :=
      (PerfectField.separable_of_irreducible hq_irr).map.squarefree
    have hqm_nu : ¬ IsUnit (q.map ι) := by
      rw [Polynomial.isUnit_iff_degree_eq_zero,
        degree_eq_natDegree (Polynomial.map_ne_zero hq_irr.ne_zero),
        Polynomial.natDegree_map_eq_of_injective ι.injective]
      exact_mod_cast (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hq_irr)).ne'
    obtain ⟨r, hr_irr, hr_dvd⟩ :=
      WfDvdMonoid.exists_irreducible_factor hqm_nu (Polynomial.map_ne_zero hq_irr.ne_zero)
    have hr_prime : Prime r := hr_irr.prime
    have hfin_q : FiniteMultiplicity r (q.map ι) :=
      .of_not_isUnit hr_irr.not_isUnit (Polynomial.map_ne_zero hq_irr.ne_zero)
    have hmult_q : multiplicity r (q.map ι) = 1 := by
      have h1 : 1 ≤ multiplicity r (q.map ι) := by
        rwa [← hfin_q.pow_dvd_iff_le_multiplicity, pow_one]
      have hlt : multiplicity r (q.map ι) < 2 := by
        rw [hfin_q.multiplicity_lt_iff_not_dvd, sq]; exact fun h ↦ hr_irr.not_isUnit (hqm_sqf r h)
      omega
    have hmap_fac : f.map ι =
        C (ι f.leadingCoeff) * (q.map ι) ^ nf.count q *
          ∏ q' ∈ S.erase q, (q'.map ι) ^ nf.count q' := by
      have hfac : f = C f.leadingCoeff * q ^ nf.count q * ∏ q' ∈ S.erase q, q' ^ nf.count q' := by
        conv_lhs => rw [eq_leadingCoeff_mul_prod_count (f := f)]
        rw [mul_assoc]; exact congrArg _ (mul_prod_erase S (fun q' ↦ q' ^ nf.count q') hq).symm
      simpa [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_prod] using
        congrArg (Polynomial.map ι) hfac
    have hndvd_c : ¬ r ∣ C (ι f.leadingCoeff) := fun hd ↦ hr_irr.not_isUnit (isUnit_of_dvd_unit hd
      (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using leadingCoeff_ne_zero.mpr hf0))))
    have hndvd_rest : ¬ r ∣ ∏ q' ∈ S.erase q, (q'.map ι) ^ nf.count q' := fun hd ↦ by
      obtain ⟨q', hq'mem, hq'dvd⟩ := Prime.exists_mem_finset_dvd hr_prime hd
      obtain ⟨hq'_irr, hq'_mon, _, _⟩ := mem_normalizedFactors_props hf0 (mem_of_mem_erase hq'mem)
      have hcop := hq_irr.coprime_iff_not_dvd.mpr fun hdvd ↦ (ne_of_mem_erase hq'mem).symm
        (eq_of_monic_of_associated hq_mon hq'_mon (hq_irr.associated_of_dvd hq'_irr hdvd))
      exact hr_irr.not_isUnit ((hcop.map (Polynomial.mapRingHom ι)).isUnit_of_dvd' hr_dvd
        (hr_prime.dvd_of_dvd_pow hq'dvd))
    have hfin_f : FiniteMultiplicity r (f.map ι) :=
      .of_not_isUnit hr_irr.not_isUnit (Polynomial.map_ne_zero hf0)
    have hfin_cq : FiniteMultiplicity r (C (ι f.leadingCoeff) * (q.map ι) ^ nf.count q) :=
      .of_not_isUnit hr_irr.not_isUnit (mul_ne_zero
        (C_ne_zero.mpr (by simpa using leadingCoeff_ne_zero.mpr hf0))
        (pow_ne_zero _ (Polynomial.map_ne_zero hq_irr.ne_zero)))
    have hmult_f : multiplicity r (f.map ι) = nf.count q := by
      rw [hmap_fac, multiplicity_mul hr_prime (hmap_fac ▸ hfin_f),
        multiplicity_mul hr_prime hfin_cq, multiplicity_eq_zero_of_not_dvd hndvd_c,
        multiplicity_eq_zero_of_not_dvd hndvd_rest, multiplicity_pow hr_prime, hmult_q,
        zero_add, add_zero, mul_one]
    rw [hg, multiplicity_pow hr_prime] at hmult_f
    exact ⟨multiplicity r g, hmult_f.symm⟩
  refine ⟨f.leadingCoeff, ∏ q ∈ S, q ^ (nf.count q / m), ?_⟩
  conv_lhs => rw [eq_leadingCoeff_mul_prod_count (f := f)]
  dsimp only [S, nf]; rw [← Finset.prod_pow]
  exact congrArg (C f.leadingCoeff * ·)
    (prod_congr rfl fun q hq ↦ by rw [← pow_mul, Nat.div_mul_cancel (hdvd_count q hq)])

/-- Algebraic equivalence between $f \in \mathbb{F}_p[X]$ being of the form $c g^m$ and
$f$ being an $m$-th power over $\overline{\mathbb{F}_p}[X]$ (for $m > 0$). -/
theorem exists_C_mul_pow_iff_exists_map_eq_pow_algebraicClosure {m : ℕ} (hm : 0 < m)
    (f : (ZMod p)[X]) :
    (∃ (c : ZMod p) (g : (ZMod p)[X]), f = C c * g ^ m) ↔
      ∃ g : (AlgebraicClosure (ZMod p))[X],
        f.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) = g ^ m := by
  refine ⟨?_, fun ⟨g, hg⟩ ↦ exists_C_mul_pow_of_map_eq_pow hm hg⟩
  rintro ⟨c, g, rfl⟩
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (ι c) hm
  exact ⟨C γ * g.map ι, by
    rw [mul_pow, ← C_pow, hγ, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow]⟩

/-- Negated equivalence between `¬ ∃ c g, f = C c * g ^ m` and not being an $m$-th power over
`AlgebraicClosure (ZMod p)`. -/
theorem not_exists_C_mul_pow_iff_not_exists_map_eq_pow_algebraicClosure {m : ℕ} (hm : 0 < m)
    (f : (ZMod p)[X]) :
    (¬ ∃ (c : ZMod p) (g : (ZMod p)[X]), f = C c * g ^ m) ↔
      ¬ ∃ g : (AlgebraicClosure (ZMod p))[X],
        f.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) = g ^ m :=
  not_congr (exists_C_mul_pow_iff_exists_map_eq_pow_algebraicClosure hm f)

private lemma card_toFinset_roots_map_eq_sum_natDegree {K : Type*} [Field K] [Algebra (ZMod p) K]
    {f : (ZMod p)[X]} (hf : f ≠ 0) (hsp : (f.map (algebraMap (ZMod p) K)).Splits) :
    (f.map (algebraMap (ZMod p) K)).roots.toFinset.card =
      ∑ q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset, q.natDegree := by
  let ι := algebraMap (ZMod p) K; let nf := UniqueFactorizationMonoid.normalizedFactors f
  let S := nf.toFinset; have hmap_ne : f.map ι ≠ 0 := Polynomial.map_ne_zero hf
  have hmap_fac : f.map ι = C (ι f.leadingCoeff) * ∏ q ∈ S, (q.map ι) ^ nf.count q := by
    simpa [nf, S, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_prod]
      using congrArg (Polynomial.map ι) (eq_leadingCoeff_mul_prod_count (f := f))
  have hroots_eq : (f.map ι).roots.toFinset = S.biUnion fun q ↦ (q.map ι).roots.toFinset := by
    ext z; rw [Multiset.mem_toFinset, mem_roots hmap_ne, IsRoot.def, mem_biUnion]
    have hc_ne : ι f.leadingCoeff ≠ 0 := by simpa using leadingCoeff_ne_zero.mpr hf
    refine ⟨fun hz ↦ ?_, fun ⟨q, hqS, hz⟩ ↦ ?_⟩
    · rw [hmap_fac, eval_mul, eval_C, eval_prod] at hz
      obtain ⟨q, hqS, hq0⟩ := prod_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hc_ne)
      rw [eval_pow] at hq0
      exact ⟨q, hqS, Multiset.mem_toFinset.mpr ((mem_roots (Polynomial.map_ne_zero
        (mem_normalizedFactors_props hf hqS).1.ne_zero)).mpr (eq_zero_of_pow_eq_zero hq0))⟩
    · obtain ⟨hq_irr, _, _, _⟩ := mem_normalizedFactors_props hf hqS
      rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hq_irr.ne_zero),
        IsRoot.def] at hz
      rw [hmap_fac, eval_mul, eval_C, eval_prod,
        prod_eq_zero hqS (by simp [eval_pow, hz, Multiset.mem_toFinset.mp hqS]), mul_zero]
  have hdisj : Set.PairwiseDisjoint (S : Set (ZMod p)[X])
      (fun q ↦ (q.map ι).roots.toFinset) := by
    intro q₁ hq₁ q₂ hq₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨hq₁_irr, hq₁_mon, _, _⟩ := mem_normalizedFactors_props hf hq₁
    obtain ⟨hq₂_irr, hq₂_mon, _, _⟩ := mem_normalizedFactors_props hf hq₂
    have hcop := hq₁_irr.coprime_iff_not_dvd.mpr fun hdvd ↦
      hne (eq_of_monic_of_associated hq₁_mon hq₂_mon (hq₁_irr.associated_of_dvd hq₂_irr hdvd))
    rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hq₁_irr.ne_zero),
      IsRoot.def] at hz₁
    rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hq₂_irr.ne_zero),
      IsRoot.def] at hz₂
    obtain ⟨a, b, hab⟩ := hcop.map (Polynomial.mapRingHom ι)
    have hev := congrArg (eval z) hab
    simp only [eval_add, eval_mul, Polynomial.coe_mapRingHom, hz₁, hz₂, mul_zero, add_zero,
      eval_one] at hev
    exact zero_ne_one hev
  rw [hroots_eq, Finset.card_biUnion hdisj]
  refine sum_congr rfl fun q hqS ↦ ?_
  obtain ⟨hq_irr, _, hqd, _⟩ := mem_normalizedFactors_props hf hqS
  have hsep := (PerfectField.separable_of_irreducible hq_irr).map (f := ι)
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),
    ← (hsp.of_dvd hmap_ne (Polynomial.map_dvd ι hqd)).natDegree_eq_card_roots,
    Polynomial.natDegree_map_eq_of_injective ι.injective]

/-- For any nonzero $f \in \mathbb{F}_p[X]$, the number of distinct roots of $f$ in its splitting
field equals the sum of degrees of its distinct monic irreducible factors over $\mathbb{F}_p$. -/
theorem card_toFinset_roots_map_splittingField_eq_sum_natDegree {f : (ZMod p)[X]} (hf : f ≠ 0) :
    (f.map (algebraMap (ZMod p) f.SplittingField)).roots.toFinset.card =
      ∑ q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset, q.natDegree :=
  card_toFinset_roots_map_eq_sum_natDegree hf (Polynomial.SplittingField.splits f)

end AlgebraicEquivalence

/-! ### 3. Kummer cover for monic polynomials with reduced exponents -/

section KummerCoverGeneral

variable {p : ℕ} [Fact p.Prime]

private lemma multiplicity_eq_count_normalizedFactors {f q : (ZMod p)[X]} (hf : f ≠ 0)
    (hq : q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset) :
    multiplicity q f = (UniqueFactorizationMonoid.normalizedFactors f).count q := by
  let nf := UniqueFactorizationMonoid.normalizedFactors f
  let S := nf.toFinset
  obtain ⟨hq_irr, hq_mon, _, _⟩ := mem_normalizedFactors_props hf hq
  have hfac : f = q ^ nf.count q * (C f.leadingCoeff * ∏ q' ∈ S.erase q, q' ^ nf.count q') := by
    conv_lhs => rw [eq_leadingCoeff_mul_prod_count (f := f)]
    rw [← mul_prod_erase S (fun q' ↦ q' ^ nf.count q') hq]; ring
  have hndvd : ¬ q ∣ C f.leadingCoeff * ∏ q' ∈ S.erase q, q' ^ nf.count q' := fun hd ↦ by
    rcases hq_irr.prime.dvd_or_dvd hd with hdc | hdp
    · exact hq_irr.not_isUnit (isUnit_of_dvd_unit hdc
        (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf))))
    · obtain ⟨q', hq'mem, hq'dvd⟩ := Prime.exists_mem_finset_dvd hq_irr.prime hdp
      obtain ⟨hq'_irr, hq'_mon, _, _⟩ := mem_normalizedFactors_props hf (mem_of_mem_erase hq'mem)
      exact (ne_of_mem_erase hq'mem) (eq_of_monic_of_associated hq'_mon hq_mon
        (hq_irr.associated_of_dvd hq'_irr (hq_irr.prime.dvd_of_dvd_pow hq'dvd)).symm)
  have hfin_f : FiniteMultiplicity q f := .of_not_isUnit hq_irr.not_isUnit hf
  conv_lhs =>
    rw [hfac, multiplicity_mul hq_irr.prime (hfac ▸ hfin_f),
      multiplicity_eq_zero_of_not_dvd hndvd, add_zero]
  exact multiplicity_pow_self hq_irr.ne_zero hq_irr.not_isUnit (nf.count q)

private lemma exists_place_ord_not_dvd_of_prime_dvd {d : ℕ} {f : (ZMod p)[X]} (hf : f ≠ 0)
    (hcop : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ d →
      ∃ q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
        ¬ ℓ ∣ (UniqueFactorizationMonoid.normalizedFactors f).count q)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓd : ℓ ∣ d) :
    ∃ P : Place (ZMod p) (RatFunc (ZMod p)),
      ¬ (ℓ : ℤ) ∣ P.ord (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) f) := by
  obtain ⟨q, hq, hq_nd⟩ := hcop ℓ hℓ hℓd
  obtain ⟨hq_irr, _, _, _⟩ := mem_normalizedFactors_props hf hq
  refine ⟨Place.adicOfIrreducible hq_irr, ?_⟩
  rw [Place.ord_adicOfIrreducible_algebraMap hq_irr, multiplicity_eq_count_normalizedFactors hf hq]
  exact_mod_cast hq_nd

/-- For any divisor `d ∣ p - 1` with `d > 0` and nonzero `f : (ZMod p)[X]` whose irreducible factor
multiplicities are not all divisible by any prime `ℓ ∣ d`, the Kummer polynomial
`X ^ d - C f` is irreducible over `RatFunc (ZMod p)`. -/
theorem irreducible_X_pow_sub_C_ratFunc_poly {d : ℕ} (hd_pos : 0 < d) (hd : d ∣ p - 1)
    {f : (ZMod p)[X]} (hf : f ≠ 0)
    (hcop : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ d →
      ∃ q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
        ¬ ℓ ∣ (UniqueFactorizationMonoid.normalizedFactors f).count q) :
    Irreducible (X ^ d - C (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) f) :
      (RatFunc (ZMod p))[X]) := by
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  obtain ⟨ζ, hζ⟩ := ExponentialSum.exists_isPrimitiveRoot_of_dvd_card_sub_one
    (F := ZMod p) hd_pos (by simpa [ZMod.card] using hd)
  refine TauCeti.X_pow_sub_C_irreducible_of_isPrimitiveRoot
    (hζ.map_of_injective (algebraMap (ZMod p) (RatFunc (ZMod p))).injective) fun ℓ hℓ hℓd c hc ↦ ?_
  obtain ⟨P, hP⟩ := exists_place_ord_not_dvd_of_prime_dvd hf hcop hℓ hℓd
  exact hP ⟨P.ord c, by rw [← hc, P.ord_pow]⟩

/-- Under the same reduced-multiplicity condition, `ZMod p` is integrally closed in the Kummer
function field `AdjoinRoot (X ^ d - C f)` over `RatFunc (ZMod p)`. -/
theorem isIntegrallyClosedIn_adjoinRoot_ratFunc_poly {d : ℕ} (hd_pos : 0 < d) (hd : d ∣ p - 1)
    {f : (ZMod p)[X]} (hf : f ≠ 0)
    (hcop : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ d →
      ∃ q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
        ¬ ℓ ∣ (UniqueFactorizationMonoid.normalizedFactors f).count q)
    [Fact (Irreducible (X ^ d - C (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) f) :
      (RatFunc (ZMod p))[X]))] :
    IsIntegrallyClosedIn (ZMod p)
      (AdjoinRoot (X ^ d - C (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) f) :
        (RatFunc (ZMod p))[X])) := by
  let F := RatFunc (ZMod p); let u : F := algebraMap (ZMod p)[X] F f
  let K := AdjoinRoot (X ^ d - C u : F[X]); let y : K := AdjoinRoot.root (X ^ d - C u : F[X])
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  have hF : IsFunctionField (ZMod p) F := IsFunctionField.ratFunc (ZMod p)
  have hmon : (X ^ d - C u : F[X]).Monic := monic_X_pow_sub_C u hd_pos.ne'
  have hy_pow : y ^ d = algebraMap F K u := by
    have h0 := AdjoinRoot.eval₂_root (X ^ d - C u : F[X])
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h0; exact sub_eq_zero.mp h0
  have hgen : F⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  let _ : FiniteDimensional F K := (AdjoinRoot.powerBasis hmon.ne_zero).finite
  have hfin : Module.finrank F K = d := by
    rw [(AdjoinRoot.powerBasis hmon.ne_zero).finrank, AdjoinRoot.powerBasis_dim hmon.ne_zero,
      natDegree_X_pow_sub_C]
  obtain ⟨ζ, hζ⟩ := ExponentialSum.exists_isPrimitiveRoot_of_dvd_card_sub_one
    (F := ZMod p) hd_pos (by simpa [ZMod.card] using hd)
  refine isIntegrallyClosedIn_iff_forall_isAlgebraic.mpr fun c hc ↦ ?_
  let k' := (ZMod p)⟮c⟯; let E := constantCompositum F k' K
  let _ : FiniteDimensional (ZMod p) k' := IntermediateField.adjoin.finiteDimensional hc.isIntegral
  have _ : Finite k' := Module.finite_of_finite (ZMod p)
  let _ : Algebra.IsSeparable (ZMod p) k' := inferInstance
  let _ : Algebra k' E := constantCompositumAlgebra F k' K
  have _ : IsScalarTower (ZMod p) k' E := isScalarTower_base_constantCompositum (ZMod p) F k' K
  have _ : IsScalarTower k' E K := isScalarTower_constantCompositum F k' K
  have hcomp : constantCompositum F k' E = ⊤ := (constantCompositum_eq_top_iff F k' K E).mpr rfl
  let _ : FiniteDimensional F E :=
    finiteDimensional_of_constantCompositum_eq_top (k := ZMod p) hcomp
  let _ : FiniteDimensional E K := FiniteDimensional.right F E K
  have hK_gen : E⟮y⟯ = ⊤ := top_unique fun z _ ↦
    (IntermediateField.adjoin_le_iff.mpr fun w hw ↦ by
      simp only [Set.mem_singleton_iff] at hw; subst hw
      exact IntermediateField.mem_adjoin_simple_self E y : F⟮y⟯ ≤ (E⟮y⟯).restrictScalars _)
      (by rw [hgen]; trivial)
  have hζE := (hζ.map_of_injective (algebraMap (ZMod p) F).injective).map_of_injective
    (algebraMap F E).injective
  obtain ⟨w, _, hw_pow⟩ := TauCeti.exists_pow_finrank_eq_algebraMap hζE
    (by rw [hy_pow, ← IsScalarTower.algebraMap_apply F E K]) hK_gen
  let m := Module.finrank E K; let r := Module.finrank F E
  have hrm : r * m = d := (Module.finrank_mul_finrank F E K).trans hfin
  rw [show d / m = r by rw [← hrm, Nat.mul_div_cancel _ Module.finrank_pos]] at hw_pow
  have hr1 : r = 1 := by
    by_contra hrne1
    obtain ⟨ℓ, hℓ, hℓr⟩ := Nat.exists_prime_and_dvd hrne1
    obtain ⟨P, hP⟩ := exists_place_ord_not_dvd_of_prime_dvd hf hcop hℓ (hℓr.trans ⟨m, hrm.symm⟩)
    obtain ⟨Q_F, hQF⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ZMod p) (F' := E)
      hF hF.finite_extension P
    let Q : Place k' E := Place.constantsEquiv (ZMod p) k' E Q_F
    have he1 : Q_F.ramificationIdx F = 1 := by
      simpa only [Q, Place.ramificationIdx_def, Place.valuation_constantsEquiv] using
        Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := ZMod p) hcomp Q
    have hord_eq : Q_F.ord (algebraMap F E u) = P.ord u := by
      have h := Place.ord_algebraMap_restrict (k := ZMod p) (k' := ZMod p) (F := F) (F' := E) Q_F u
      change Q_F.restrict (ZMod p) F = P at hQF
      rwa [he1, hQF, Nat.cast_one, one_mul] at h
    exact hP (dvd_trans (Int.natCast_dvd_natCast.mpr hℓr)
      ⟨Q_F.ord w, by rw [← hord_eq, ← hw_pow, Q_F.ord_pow]⟩)
  have hcE : c ∈ E := algebraMap_mem_constantCompositum F k' K
    ⟨c, IntermediateField.mem_adjoin_simple_self (ZMod p) c⟩
  rw [IntermediateField.finrank_eq_one_iff.mp hr1, IntermediateField.mem_bot] at hcE
  obtain ⟨g, hg⟩ := hcE
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp
    (isIntegral_algebraMap_iff.mp (hg ▸ hc.isIntegral))
  exact ⟨a, by rw [IsScalarTower.algebraMap_apply (ZMod p) F K, ha, hg]⟩

end KummerCoverGeneral

end Papers.arxiv_2506_12559
