module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Azizul Hoque, "Fields
   with small class group in the family $\mathbb{Q}(\sqrt{9m^2+2m})$", arXiv:2504.02319 (v1),
   https://arxiv.org/abs/2504.02319. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2504_02319.PartialZetaValues

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.Tactic.NormNum.Prime

/-!
# Small Class Groups and Class Number Lower Bounds in $\mathbb{Q}(\sqrt{9m^2 + 2m})$

This module formalizes the Section 3 class-group comparisons, the Siegel–Zagier complete Dedekind
zeta evaluation at $s = -1$, the structure and divisor-sum characterization of order-$4$ class
groups, the strengthened unconditional bound $h(9m^2 + 2m) \ge 6$ via Pell descent under standard
Lean axioms, and the main theorem of Kalyan Chakraborty and Azizul Hoque, *"Fields with small
class group in the family $\mathbb{Q}(\sqrt{9m^2+2m})$"* (`arXiv:2504.02319v1`).

The partial and complete Dedekind zeta evaluations at $s = -1$ import the Lang and Siegel–Zagier
formulas from `PaperLib.NumberTheory.PartialDedekindZeta.RealQuadraticZeta` (built on
`PaperLib.NumberTheory.PartialDedekindZeta.Defs`), whereas the ideal-product identity
$\mathfrak{a}_2 \mathfrak{c}_m = (3m + \sqrt{9m^2 + 2m})$ at $p = m$ and the Pell-descent proof of
$\mathcal{B}^4 \ne 1$ and $h(9m^2 + 2m) \ne 4$ are proved under standard Lean axioms.

## Main declarations

- **Siegel–Zagier complete zeta formula at $s = -1$**: `thmA_siegel_zagier`,
  `dedekindZetaC_km_neg_one`.
- **Ideal-class comparisons, orders, unconditional $h(9m^2 + 2m) \ge 4$, and sharp $p < m$
  dichotomy**: `classA_ne_classP`, `orderOf_classA`, `even_classNumber_km`, `classB_ne_classP`,
  `classC_ne_classP`, `orderOf_classC`, `classA_ne_classB`, `classC_ne_classB`,
  `four_le_classNumber_km`, `classC_ne_classA_of_lt`, `idealA_mul_idealC_eq_span_of_eq`,
  `classC_eq_classA_of_eq`, `classC_ne_classA_iff_lt`, `counterexample_m5_classC_eq_classA`,
  `not_forall_classC_ne_classA`, `partialZeta_m5_classC_eq_classA`.
- **Analytic characterization of order-$4$ class groups for $p < m$**:
  `sixty_mul_sum_partialZeta_eq`, `thm1_order_four_of_lt`.
- **Pell descent for $\mathcal{B}^4 \ne 1$, strengthened bound $h(9m^2 + 2m) \ge 6$, and main
  theorems**: `classB_pow_four_ne_one`, `classNumber_km_ne_four`, `six_le_classNumber_km`,
  `thm1_repaired`, `thm1`, `kmAlgEquivOfMinpoly`, `classNumber_eq_km_of_minpoly`,
  `thm1_repaired_of_numberField`, `thm1_of_numberField`, `intended_domain_witness_m5`,
  `intended_domain_witness_m35`, `counterexample_m35_eq205_scaling_ne`,
  `counterexample_m35_sixty_mul_sum_partialZeta_ne`.

## Source correspondence

- Theorem A (`\label{thmazeta1}`, `main.tex`, lines 191–195, 200–203): `thmA_siegel_zagier`,
  `dedekindZetaC_km_neg_one`.
- Section 3 non-principality, class-order, and pairwise distinctness steps (`main.tex`,
  lines 182–188): `classA_ne_classP`, `orderOf_classA`, `even_classNumber_km`, `classB_ne_classP`,
  `classC_ne_classP`, `orderOf_classC`, `classA_ne_classB`, `classC_ne_classB`,
  `four_le_classNumber_km`, `classC_ne_classA_of_lt`, `classC_ne_classA_iff_lt`.
- Section 3 order-$4$ group structure and divisor-sum derivation for composite $m$ (`main.tex`,
  lines 187–206): `sixty_mul_sum_partialZeta_eq`, `thm1_order_four_of_lt`.
- Theorem 1.1 (`\label{thm1}`, `main.tex`, lines 76–84): `thm1`, `thm1_repaired`,
  `thm1_of_numberField`, `thm1_repaired_of_numberField`, together with `classB_pow_four_ne_one`,
  `classNumber_km_ne_four`, and `six_le_classNumber_km`.

## Formalization notes

1. **Coincidence $\mathcal{C} = \mathcal{A}$ when $p = m$ (`arXiv:2504.02319v1`, Section 3,
   lines 185–188)**: When $m$ itself is prime and $p = m$ is its sole prime divisor, the ramified
   ideals $\mathfrak{a}_2 = (2, 1 + \sqrt{9m^2 + 2m})$ and $\mathfrak{c}_m = (m, \sqrt{9m^2 + 2m})$
   satisfy $\mathfrak{a}_2 \mathfrak{c}_m = (3m + \sqrt{9m^2 + 2m})$
   (`idealA_mul_idealC_eq_span_of_eq`), so $\mathcal{C} = \mathcal{A}$ (`classC_eq_classA_of_eq`,
   witnessed at $m = p = 5$, $d = 235$ in `counterexample_m5_classC_eq_classA`) rather than being
   distinct; distinctness holds if and only if $p < m$ (`classC_ne_classA_iff_lt`). Nevertheless,
   $\{\mathcal{P}, \mathcal{A}, \mathcal{B}\}$ has $3$ distinct classes and $2 \mid h(9m^2 + 2m)$
   (`even_classNumber_km`), yielding $h(9m^2 + 2m) \ge 4$ unconditionally
   (`four_le_classNumber_km`), and Pell descent on $x^2 - (9m^2 + 2m) y^2 = 81$ proves
   $\mathcal{B}^4 \ne 1$ (`classB_pow_four_ne_one`), hence $h(9m^2 + 2m) \ne 4$
   (`classNumber_km_ne_four`) and $h(9m^2 + 2m) \ge 6$ (`six_le_classNumber_km`) for all admissible
   $m$.
2. **Final coefficient $+3p^2$ versus $+9p^2$ when multiplying Equation (2.4) by $60$
   (`arXiv:2504.02319v1`, Section 3, line 205, and Theorem 1.1(ii), line 81)**: Multiplying
   $\zeta_{k_m}(-1, \mathcal{C}) = \frac{108m^3 + 36m^2 + 27p^4 m + 30p^2 m + 9p^4}{180p^2}$ by $60$
   divides every numerator coefficient by $3$, giving $+3p^2$ for the final term
   (`sixty_mul_sum_partialZeta_eq`, `thm1_order_four_of_lt`, `thm1_repaired`; witnessed on the
   composite admissible case $m = 35, p = 5, d = 11095$ in
   `counterexample_m35_sixty_mul_sum_partialZeta_ne`) rather than $+9p^2$. Because
   $h(9m^2 + 2m) \ne 4$ holds for all admissible $m$, the conditional implication in `thm1` is also
   true as stated.
-/

public section

open scoped nonZeroDivisors NumberField

namespace Papers.arxiv_2504_02319

/-! ### 1. Siegel–Zagier Formula at $s = -1$ and Specialization to $k_m$ -/

/-- **Siegel–Zagier divisor-sum formula at $s = -1$** for a real quadratic number field $K$ of
discriminant $D = \mathrm{discr}(K)$:
$\zeta_K(-1) = \frac{1}{60} \sum_{|b| < \sqrt{D},\, b^2 \equiv D \pmod{4}}
\sigma_1((D - b^2) / 4)$. -/
theorem thmA_siegel_zagier
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (hK : Module.finrank ℚ K = 2) :
    TauCeti.LFunctions.dedekindZetaC K (-1) =
      (1 / 60 : ℂ) *
        ∑ᶠ b : {b : ℤ // |(b : ℝ)| < Real.sqrt (NumberField.discr K : ℝ) ∧
            b ^ 2 ≡ NumberField.discr K [ZMOD 4]},
          (ArithmeticFunction.sigma 1 ((NumberField.discr K - b.1 ^ 2) / 4).toNat : ℂ) :=
  NumberField.dedekindZetaC_neg_one_eq_siegel_zagier K hK

private lemma abs_lt_sqrt_radicand_iff {m : ℕ} {ℓ : ℤ} :
    |(ℓ : ℝ)| < Real.sqrt (9 * (m : ℝ) ^ 2 + 2 * (m : ℝ)) ↔
      ℓ.natAbs ^ 2 < 9 * m ^ 2 + 2 * m := by
  rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
  have hcast : ((ℓ.natAbs ^ 2 : ℕ) : ℝ) = (ℓ : ℝ) ^ 2 := by
    rw [Nat.cast_pow, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  have hrhs : ((9 * m ^ 2 + 2 * m : ℕ) : ℝ) = 9 * (m : ℝ) ^ 2 + 2 * (m : ℝ) := by
    push_cast; rfl
  rw [← hcast, ← hrhs]
  exact Nat.cast_lt

private lemma finite_radicand_divisor_subtype (m : ℕ) :
    Finite {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (9 * (m : ℝ) ^ 2 + 2 * (m : ℝ))} := by
  set d : ℤ := 9 * (m : ℤ) ^ 2 + 2 * (m : ℤ)
  let S : Finset ℤ := (Finset.Icc (-d) d).filter (fun ℓ : ℤ ↦ ℓ.natAbs ^ 2 < 9 * m ^ 2 + 2 * m)
  refine Finite.of_injective
    (fun ℓ : {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (9 * (m : ℝ) ^ 2 + 2 * (m : ℝ))} ↦
      (⟨ℓ.1, Finset.mem_filter.mpr ⟨?_, abs_lt_sqrt_radicand_iff.mp ℓ.2⟩⟩ : S)) ?_
  · have hlt : ℓ.1.natAbs ^ 2 < 9 * m ^ 2 + 2 * m := abs_lt_sqrt_radicand_iff.mp ℓ.2
    have hle_nat : ℓ.1.natAbs ≤ 9 * m ^ 2 + 2 * m := by nlinarith
    have habs : |ℓ.1| ≤ d := by
      have hZ : (ℓ.1.natAbs : ℤ) ≤ ((9 * m ^ 2 + 2 * m : ℕ) : ℤ) := Int.ofNat_le.mpr hle_nat
      have hd : ((9 * m ^ 2 + 2 * m : ℕ) : ℤ) = d := by simp [d]
      rwa [Int.natCast_natAbs, hd] at hZ
    exact Finset.mem_Icc.mpr (abs_le.mp habs)
  · rintro ⟨a, _⟩ ⟨b, _⟩ h
    cases h
    rfl

/-- **Even-discriminant Siegel–Zagier specialization for $k_m = \mathbb{Q}(\sqrt{9m^2 + 2m})$**:
since $\mathrm{discr}(k_m) = 4(9m^2 + 2m)$, every contributing $b$ is even ($b = 2\ell$) and
$\zeta_{k_m}(-1) = \frac{1}{60} \sum_{|\ell| < \sqrt{9m^2 + 2m}} \sigma_1(9m^2 + 2m - \ell^2)$. -/
theorem dedekindZetaC_km_neg_one {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    TauCeti.LFunctions.dedekindZetaC (km m hm_pos) (-1) =
      (1 / 60 : ℂ) *
        ∑ᶠ ℓ : {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (9 * (m : ℝ) ^ 2 + 2 * (m : ℝ))},
          (ArithmeticFunction.sigma 1 (9 * m ^ 2 + 2 * m - ℓ.1.natAbs ^ 2) : ℂ) := by
  rw [NumberField.dedekindZetaC_neg_one_of_discr_eq_four_mul (km m hm_pos) (finrank_km m hm_pos)
    (radicand_pos hm_pos) (discr_km hm_pos hm_odd hsf)]
  congr 1
  have hradR : (radicand m : ℝ) = 9 * (m : ℝ) ^ 2 + 2 * (m : ℝ) := by
    rw [radicand_def]; push_cast; rfl
  let e : {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (radicand m : ℝ)} ≃
      {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (9 * (m : ℝ) ^ 2 + 2 * (m : ℝ))} :=
    Equiv.subtypeEquivRight fun ℓ ↦ by rw [hradR]
  rw [← finsum_comp_equiv e.symm]
  refine finsum_congr fun ℓ ↦ ?_
  have hlt : ℓ.1.natAbs ^ 2 < 9 * m ^ 2 + 2 * m := abs_lt_sqrt_radicand_iff.mp ℓ.2
  have htoNat : (radicand m - (e.symm ℓ).1 ^ 2).toNat = 9 * m ^ 2 + 2 * m - ℓ.1.natAbs ^ 2 := by
    have heq : (e.symm ℓ).1 = ℓ.1 := rfl
    have hsq : ℓ.1 ^ 2 = ((ℓ.1.natAbs ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast (Int.natAbs_sq ℓ.1).symm
    have hd : radicand m = ((9 * m ^ 2 + 2 * m : ℕ) : ℤ) := by rw [radicand_def]; push_cast; rfl
    rw [heq, hsq, hd]
    omega
  rw [htoNat]

/-! ### 2. Ideal-Class Comparisons, Orders, Unconditional Bound $h \ge 4$, and $p < m$ Dichotomy -/

/-- The ramified class $\mathcal{A}$ above $2$ is non-principal for every odd $m \equiv 2 \pmod{3}$
with $9m^2 + 2m$ squarefree. -/
theorem classA_ne_classP {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    classA hm_pos hm_odd hsf ≠ classP m hm_pos := fun h ↦ by
  have hzeta := congrArg (fun c ↦ NumberField.partialDedekindZetaC (km m hm_pos) c (-1)) h
  rw [partialZeta_classA hm_pos hm_odd hsf, partialZeta_classP hm_pos hm_odd hsf] at hzeta
  have hrat : (27 * (m : ℚ) ^ 3 + 9 * (m : ℚ) ^ 2 + 138 * (m : ℚ) + 36) / 180 =
      (108 * (m : ℚ) ^ 3 + 36 * (m : ℚ) ^ 2 + 57 * (m : ℚ) + 9) / 180 :=
    Rat.cast_injective hzeta
  have hm5 : (5 : ℚ) ≤ (m : ℚ) := by exact_mod_cast five_le_of_admissible hm_odd hm_mod
  nlinarith

/-- The ideal class $\mathcal{A}$ has exact order $2$ in $\mathrm{Cl}(\mathcal{O}_{k_m})$. -/
theorem orderOf_classA {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    orderOf (classA hm_pos hm_odd hsf) = 2 :=
  orderOf_eq_prime (classA_sq_eq_one hm_pos hm_odd hsf)
    (by rw [← classP_def]; exact classA_ne_classP hm_pos hm_odd hm_mod hsf)

/-- The class number $h(9m^2 + 2m)$ is even for every odd $m \equiv 2 \pmod{3}$ with $9m^2 + 2m$
squarefree. -/
theorem even_classNumber_km {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    Even (NumberField.classNumber (km m hm_pos)) := by
  change Even (Fintype.card (ClassGroup (𝓞 (km m hm_pos))))
  rw [even_iff_two_dvd, ← orderOf_classA hm_pos hm_odd hm_mod hsf]
  exact orderOf_dvd_card

/-- The split prime class $\mathcal{B}$ above $3$ is non-principal. -/
theorem classB_ne_classP {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    classB hm_pos hm_odd hm_mod hsf ≠ classP m hm_pos := fun h ↦ by
  have hzeta := congrArg (fun c ↦ NumberField.partialDedekindZetaC (km m hm_pos) c (-1)) h
  rw [partialZeta_classB hm_pos hm_odd hm_mod hsf, partialZeta_classP hm_pos hm_odd hsf] at hzeta
  have hrat : (12 * (m : ℚ) ^ 3 + 4 * (m : ℚ) ^ 2 + 113 * (m : ℚ) + 1) / 180 =
      (108 * (m : ℚ) ^ 3 + 36 * (m : ℚ) ^ 2 + 57 * (m : ℚ) + 9) / 180 :=
    Rat.cast_injective hzeta
  have hm5 : (5 : ℚ) ≤ (m : ℚ) := by exact_mod_cast five_le_of_admissible hm_odd hm_mod
  nlinarith

/-- For every prime divisor $p \mid m$, the ramified class $\mathcal{C}$ above $p$ is
non-principal. -/
theorem classC_ne_classP {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {p : ℕ} (hp_prime : p.Prime) (hp_dvd : p ∣ m) :
    classC hm_pos hm_odd hsf hp_prime hp_dvd ≠ classP m hm_pos := fun h ↦ by
  have hzeta := congrArg (fun c ↦ NumberField.partialDedekindZetaC (km m hm_pos) c (-1)) h
  rw [partialZeta_classC hm_pos hm_odd hsf hp_prime hp_dvd,
    partialZeta_classP hm_pos hm_odd hsf] at hzeta
  have hrat : (108 * (m : ℚ) ^ 3 + 36 * (m : ℚ) ^ 2 + 27 * (p : ℚ) ^ 4 * (m : ℚ) +
        30 * (p : ℚ) ^ 2 * (m : ℚ) + 9 * (p : ℚ) ^ 4) / (180 * (p : ℚ) ^ 2) =
      (108 * (m : ℚ) ^ 3 + 36 * (m : ℚ) ^ 2 + 57 * (m : ℚ) + 9) / 180 :=
    Rat.cast_injective hzeta
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
  have hpm : (p : ℚ) ≤ (m : ℚ) := by exact_mod_cast Nat.le_of_dvd hm_pos hp_dvd
  have hp_ne : (p : ℚ) ≠ 0 := by linarith
  have hclear :
      9 * ((p : ℚ) ^ 2 - 1) * (3 * (m : ℚ) + 1) * (4 * (m : ℚ) ^ 2 - (p : ℚ) ^ 2) = 0 := by
    have hsub := congrArg (fun x : ℚ ↦ 180 * (p : ℚ) ^ 2 * x) hrat
    field_simp at hsub
    linarith
  have h1 : 0 < (p : ℚ) ^ 2 - 1 := by nlinarith
  have h2 : 0 < 3 * (m : ℚ) + 1 := by linarith
  have h3 : 0 < 4 * (m : ℚ) ^ 2 - (p : ℚ) ^ 2 := by nlinarith
  have hpos :
      0 < 9 * ((p : ℚ) ^ 2 - 1) * (3 * (m : ℚ) + 1) * (4 * (m : ℚ) ^ 2 - (p : ℚ) ^ 2) := by
    positivity
  linarith

/-- For every prime divisor $p \mid m$, the ramified ideal class $\mathcal{C}$ has exact order $2$
in $\mathrm{Cl}(\mathcal{O}_{k_m})$. -/
theorem orderOf_classC {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {p : ℕ} (hp_prime : p.Prime) (hp_dvd : p ∣ m) :
    orderOf (classC hm_pos hm_odd hsf hp_prime hp_dvd) = 2 :=
  orderOf_eq_prime (classC_sq_eq_one hm_pos hm_odd hsf hp_prime hp_dvd)
    (by rw [← classP_def]; exact classC_ne_classP hm_pos hm_odd hsf hp_prime hp_dvd)

/-- The ideal classes $\mathcal{A}$ and $\mathcal{B}$ are distinct. -/
theorem classA_ne_classB {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    classA hm_pos hm_odd hsf ≠ classB hm_pos hm_odd hm_mod hsf := fun h ↦ by
  have hzeta := congrArg (fun c ↦ NumberField.partialDedekindZetaC (km m hm_pos) c (-1)) h
  rw [partialZeta_classA hm_pos hm_odd hsf, partialZeta_classB hm_pos hm_odd hm_mod hsf] at hzeta
  have hrat : (27 * (m : ℚ) ^ 3 + 9 * (m : ℚ) ^ 2 + 138 * (m : ℚ) + 36) / 180 =
      (12 * (m : ℚ) ^ 3 + 4 * (m : ℚ) ^ 2 + 113 * (m : ℚ) + 1) / 180 :=
    Rat.cast_injective hzeta
  have hmQ : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
  nlinarith

/-- For every prime divisor $p \mid m$, the ideal classes $\mathcal{C}$ and $\mathcal{B}$ are
distinct. -/
theorem classC_ne_classB {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {p : ℕ} (hp_prime : p.Prime) (hp_dvd : p ∣ m) :
    classC hm_pos hm_odd hsf hp_prime hp_dvd ≠ classB hm_pos hm_odd hm_mod hsf := fun h ↦ by
  have hzeta := congrArg (fun c ↦ NumberField.partialDedekindZetaC (km m hm_pos) c (-1)) h
  rw [partialZeta_classC hm_pos hm_odd hsf hp_prime hp_dvd,
    partialZeta_classB hm_pos hm_odd hm_mod hsf] at hzeta
  have hrat : (108 * (m : ℚ) ^ 3 + 36 * (m : ℚ) ^ 2 + 27 * (p : ℚ) ^ 4 * (m : ℚ) +
        30 * (p : ℚ) ^ 2 * (m : ℚ) + 9 * (p : ℚ) ^ 4) / (180 * (p : ℚ) ^ 2) =
      (12 * (m : ℚ) ^ 3 + 4 * (m : ℚ) ^ 2 + 113 * (m : ℚ) + 1) / 180 :=
    Rat.cast_injective hzeta
  have hp_gt3 : 3 < p := three_lt_prime_of_dvd_admissible hm_odd hm_mod hp_prime hp_dvd
  have hp_ne4 : p ≠ 4 := fun hp4 ↦ by subst hp4; exact absurd hp_prime (by decide)
  have hp5 : 5 ≤ p := by omega
  have hpQ5 : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp5
  have hp_ne : (p : ℚ) ≠ 0 := by linarith
  have hdiff : (108 * (m : ℚ) ^ 3 + 36 * (m : ℚ) ^ 2 + 27 * (p : ℚ) ^ 4 * (m : ℚ) +
        30 * (p : ℚ) ^ 2 * (m : ℚ) + 9 * (p : ℚ) ^ 4) -
      (p : ℚ) ^ 2 * (12 * (m : ℚ) ^ 3 + 4 * (m : ℚ) ^ 2 + 113 * (m : ℚ) + 1) = 0 := by
    have hsub := congrArg (fun x : ℚ ↦ 180 * (p : ℚ) ^ 2 * x) hrat
    field_simp at hsub
    linarith
  obtain ⟨k, rfl⟩ := hp_dvd
  have hk_pos : 0 < k := Nat.pos_of_mul_pos_left hm_pos
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_pos) with rfl | hk2
  · simp only [mul_one, Nat.cast_mul, Nat.cast_one] at hdiff
    have hpos :
        (0 : ℚ) < (p : ℚ) ^ 2 * (15 * (p : ℚ) ^ 3 + 5 * (p : ℚ) ^ 2 + 25 * (p : ℚ) + 35) := by
      positivity
    linarith
  · have hkQ2 : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk2
    set u : ℚ := (k : ℚ) - 2
    set v : ℚ := (p : ℚ) - 5
    have hu : 0 ≤ u := by linarith
    have hv : 0 ≤ v := by linarith
    have hp_eq : (p : ℚ) = v + 5 := by ring
    have hk_eq : (k : ℚ) = u + 2 := by ring
    push_cast at hdiff
    rw [hp_eq, hk_eq] at hdiff
    have hneg :
        (108 * ((v + 5) * (u + 2)) ^ 3 + 36 * ((v + 5) * (u + 2)) ^ 2 +
            27 * (v + 5) ^ 4 * ((v + 5) * (u + 2)) + 30 * (v + 5) ^ 2 * ((v + 5) * (u + 2)) +
            9 * (v + 5) ^ 4) -
          (v + 5) ^ 2 * (12 * ((v + 5) * (u + 2)) ^ 3 + 4 * ((v + 5) * (u + 2)) ^ 2 +
            113 * ((v + 5) * (u + 2)) + 1) =
        -(v + 5) ^ 2 *
          ((1792 + 2522 * v + 637 * v ^ 2 + 42 * v ^ 3) +
            (8816 + 7722 * v + 1771 * v ^ 2 + 117 * v ^ 3) * u +
            (5824 + 4792 * v + 1084 * v ^ 2 + 72 * v ^ 3) * u ^ 2 +
            (960 + 792 * v + 180 * v ^ 2 + 12 * v ^ 3) * u ^ 3) := by
      ring
    rw [hneg] at hdiff
    have hpos : (0 : ℚ) < (v + 5) ^ 2 *
        ((1792 + 2522 * v + 637 * v ^ 2 + 42 * v ^ 3) +
          (8816 + 7722 * v + 1771 * v ^ 2 + 117 * v ^ 3) * u +
          (5824 + 4792 * v + 1084 * v ^ 2 + 72 * v ^ 3) * u ^ 2 +
          (960 + 792 * v + 180 * v ^ 2 + 12 * v ^ 3) * u ^ 3) := by
      positivity
    linarith

/-- **Unconditional lower bound $h(9m^2 + 2m) \ge 4$**: for every odd integer $m \equiv 2 \pmod{3}$
with $9m^2 + 2m$ squarefree, the three pairwise distinct classes
$\mathcal{P}, \mathcal{A}, \mathcal{B}$ force $h(9m^2 + 2m) \ge 3$, and parity
$2 \mid h(9m^2 + 2m)$ yields $h(9m^2 + 2m) \ge 4$. -/
theorem four_le_classNumber_km {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    4 ≤ NumberField.classNumber (km m hm_pos) := by
  classical
  set P := classP m hm_pos
  set A := classA hm_pos hm_odd hsf
  set B := classB hm_pos hm_odd hm_mod hsf
  have hAP : A ≠ P := classA_ne_classP hm_pos hm_odd hm_mod hsf
  have hBP : B ≠ P := classB_ne_classP hm_pos hm_odd hm_mod hsf
  have hAB : A ≠ B := classA_ne_classB hm_pos hm_odd hm_mod hsf
  let S : Finset (ClassGroup (𝓞 (km m hm_pos))) := {P, A, B}
  have hP_not : P ∉ ({A, B} : Finset (ClassGroup (𝓞 (km m hm_pos)))) := by
    simp [hAP.symm, hBP.symm]
  have hA_not : A ∉ ({B} : Finset (ClassGroup (𝓞 (km m hm_pos)))) := by simp [hAB]
  have hcardS : S.card = 3 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem hP_not, Finset.card_insert_of_notMem hA_not,
      Finset.card_singleton]
  have h3 : 3 ≤ NumberField.classNumber (km m hm_pos) := by
    change 3 ≤ Fintype.card (ClassGroup (𝓞 (km m hm_pos)))
    rw [← hcardS]
    exact Finset.card_le_univ S
  obtain ⟨t, ht⟩ := even_classNumber_km hm_pos hm_odd hm_mod hsf
  omega

/-- When $p < m$ is a proper prime divisor of $m$, $\mathcal{C} \ne \mathcal{A}$, since
$180 p^2 (\zeta_{k_m}(-1, \mathcal{A}) - \zeta_{k_m}(-1, \mathcal{C})) =
9(3m + 1)(p^2 - 4)(m^2 - p^2) > 0$. -/
theorem classC_ne_classA_of_lt {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {p : ℕ} (hp_prime : p.Prime) (hp_dvd : p ∣ m)
    (hp_lt : p < m) :
    classC hm_pos hm_odd hsf hp_prime hp_dvd ≠ classA hm_pos hm_odd hsf := fun h ↦ by
  have hzeta := congrArg (fun c ↦ NumberField.partialDedekindZetaC (km m hm_pos) c (-1)) h
  rw [partialZeta_classC hm_pos hm_odd hsf hp_prime hp_dvd,
    partialZeta_classA hm_pos hm_odd hsf] at hzeta
  have hrat : (108 * (m : ℚ) ^ 3 + 36 * (m : ℚ) ^ 2 + 27 * (p : ℚ) ^ 4 * (m : ℚ) +
        30 * (p : ℚ) ^ 2 * (m : ℚ) + 9 * (p : ℚ) ^ 4) / (180 * (p : ℚ) ^ 2) =
      (27 * (m : ℚ) ^ 3 + 9 * (m : ℚ) ^ 2 + 138 * (m : ℚ) + 36) / 180 :=
    Rat.cast_injective hzeta
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hm_odd
    obtain ⟨q, hq⟩ := hp_dvd
    omega
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (show 3 ≤ p by omega)
  have hpm : (p : ℚ) < (m : ℚ) := by exact_mod_cast hp_lt
  have hp_ne : (p : ℚ) ≠ 0 := by linarith
  have hfact :
      9 * (3 * (m : ℚ) + 1) * ((p : ℚ) ^ 2 - 4) * ((m : ℚ) ^ 2 - (p : ℚ) ^ 2) = 0 := by
    have hsub := congrArg (fun x : ℚ ↦ 180 * (p : ℚ) ^ 2 * x) hrat
    field_simp at hsub
    linarith
  have h1 : 0 < 3 * (m : ℚ) + 1 := by linarith
  have h2 : 0 < (p : ℚ) ^ 2 - 4 := by nlinarith
  have h3 : 0 < (m : ℚ) ^ 2 - (p : ℚ) ^ 2 := by nlinarith
  have hpos :
      0 < 9 * (3 * (m : ℚ) + 1) * ((p : ℚ) ^ 2 - 4) * ((m : ℚ) ^ 2 - (p : ℚ) ^ 2) := by
    positivity
  linarith

/-- **Explicit principal-product identity at $p = m$** (under standard Lean axioms):
$(2, 1 + \sqrt{9m^2 + 2m}) \cdot (m, \sqrt{9m^2 + 2m}) = (3m + \sqrt{9m^2 + 2m})$ in
$\mathcal{O}_{k_m}$. -/
theorem idealA_mul_idealC_eq_span_of_eq {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    idealA hm_pos hm_odd hsf * idealC hm_pos hm_odd hsf m =
      Ideal.span {3 * (m : 𝓞 (km m hm_pos)) + sqrtRadicand hm_pos hm_odd hsf} := by
  let _ : Fact (¬ IsSquare (radicand m)) := ⟨not_isSquare_radicand hm_pos⟩
  set I := idealA hm_pos hm_odd hsf
  set J := idealC hm_pos hm_odd hsf m
  set α : 𝓞 (km m hm_pos) := 3 * (m : 𝓞 (km m hm_pos)) + sqrtRadicand hm_pos hm_odd hsf
  have hm_odd_ex : ∃ k : ℕ, m = 2 * k + 1 := hm_odd
  obtain ⟨k, hk⟩ := hm_odd_ex
  have hm_cast : (m : 𝓞 (km m hm_pos)) = 2 * (k : 𝓞 (km m hm_pos)) + 1 := by
    exact_mod_cast hk
  have h2I : (2 : 𝓞 (km m hm_pos)) ∈ I := by
    dsimp [I]; rw [idealA_def]; exact Ideal.subset_span (by simp)
  have h1wI : 1 + sqrtRadicand hm_pos hm_odd hsf ∈ I := by
    dsimp [I]; rw [idealA_def]; exact Ideal.subset_span (by simp)
  have hmJ : (m : 𝓞 (km m hm_pos)) ∈ J := by
    dsimp [J]; rw [idealC_def]; exact Ideal.subset_span (by simp)
  have hwJ : sqrtRadicand hm_pos hm_odd hsf ∈ J := by
    dsimp [J]; rw [idealC_def]; exact Ideal.subset_span (by simp)
  have hαI : α ∈ I := by
    have hdecomp : α = (3 * (k : 𝓞 (km m hm_pos)) + 1) * 2 +
        (1 + sqrtRadicand hm_pos hm_odd hsf) := by
      dsimp [α]; rw [hm_cast]; ring
    rw [hdecomp]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h2I) h1wI
  have hαJ : α ∈ J := Ideal.add_mem _ (Ideal.mul_mem_left _ _ hmJ) hwJ
  have hle : Ideal.span {α} ≤ I * J := by
    rw [Ideal.span_singleton_le_iff_mem]
    have hα_comb : α = α * (m : 𝓞 (km m hm_pos)) - (k : 𝓞 (km m hm_pos)) * (2 * α) := by
      rw [hm_cast]; ring
    rw [hα_comb]
    exact Ideal.sub_mem _ (Ideal.mul_mem_mul hαI hmJ)
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h2I hαJ))
  have hα_symm : α = (ringOfIntegersKmEquiv hm_pos hm_odd hsf).symm ⟨3 * (m : ℤ), 1⟩ := by
    apply (ringOfIntegersKmEquiv hm_pos hm_odd hsf).injective
    have hα_int : α = algebraMap ℤ (𝓞 (km m hm_pos)) (3 * (m : ℤ)) +
        sqrtRadicand hm_pos hm_odd hsf := by
      dsimp [α]; push_cast; rfl
    rw [AlgEquiv.apply_symm_apply, hα_int, map_add, AlgEquiv.commutes, sqrtRadicand_def,
      AlgEquiv.apply_symm_apply]
    ext
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.algebraMap_re,
        QuadraticAlgebra.re_omega]
      ring
    · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.algebraMap_im,
        QuadraticAlgebra.im_omega]
      ring
  have hnorm_α : Ideal.absNorm (Ideal.span {α}) = 2 * m := by
    have hnorm_int : Algebra.norm ℤ α = -((2 * m : ℕ) : ℤ) := by
      have hq : Algebra.norm ℤ α =
          (⟨3 * (m : ℤ), 1⟩ : QuadraticAlgebra ℤ (radicand m) 0).re ^ 2 -
            radicand m * (⟨3 * (m : ℤ), 1⟩ : QuadraticAlgebra ℤ (radicand m) 0).im ^ 2 := by
        rw [hα_symm]
        exact QuadraticAlgebra.norm_ringOfIntegersEquiv_symm (squarefree_radicand hsf)
          (by rw [radicand_mod_four hm_odd]; decide) ⟨3 * (m : ℤ), 1⟩
      rw [hq]
      change (3 * (m : ℤ)) ^ 2 - radicand m * 1 ^ 2 = -((2 * m : ℕ) : ℤ)
      rw [radicand_def]; push_cast; ring
    rw [Ideal.absNorm_span_singleton, hnorm_int, Int.natAbs_neg, Int.natAbs_natCast]
  have hnorm_IJ : Ideal.absNorm (I * J) = 2 * m := by
    rw [map_mul, absNorm_idealA hm_pos hm_odd hsf, absNorm_idealC hm_pos hm_odd hsf (dvd_refl m)]
  obtain ⟨M, hM⟩ := Ideal.dvd_iff_le.mpr hle
  have hmul_norm := congrArg Ideal.absNorm hM
  rw [hnorm_α, map_mul, hnorm_IJ] at hmul_norm
  have hM_one : Ideal.absNorm M = 1 := by
    have h2m_pos : 0 < 2 * m := by omega
    nlinarith
  rw [Ideal.absNorm_eq_one_iff.mp hM_one, Ideal.mul_top] at hM
  exact hM.symm

/-- **Coincidence $\mathcal{C} = \mathcal{A}$ when $p = m$** (under standard Lean axioms): if
$m$ is prime and $p = m$, then $\mathcal{A} \cdot \mathcal{C} = 1$ and $\mathcal{A}^2 = 1$ force
$\mathcal{C} = \mathcal{A}$. -/
theorem classC_eq_classA_of_eq {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {p : ℕ} (hp_prime : p.Prime) (hp_dvd : p ∣ m)
    (hp_eq : p = m) :
    classC hm_pos hm_odd hsf hp_prime hp_dvd = classA hm_pos hm_odd hsf := by
  subst hp_eq
  have hprod_one : classA hm_pos hm_odd hsf * classC hm_pos hm_odd hsf hp_prime hp_dvd = 1 := by
    rw [classA_def, classC_def, ← map_mul, ClassGroup.mk0_eq_one_iff]
    exact ⟨⟨3 * (p : 𝓞 (km p hm_pos)) + sqrtRadicand hm_pos hm_odd hsf, by
      change idealA hm_pos hm_odd hsf * idealC hm_pos hm_odd hsf p = _
      rw [idealA_mul_idealC_eq_span_of_eq hm_pos hm_odd hsf,
        Ideal.span_singleton_eq_span_singleton]⟩⟩
  calc classC hm_pos hm_odd hsf hp_prime hp_dvd
      = 1 * classC hm_pos hm_odd hsf hp_prime hp_dvd := (one_mul _).symm
    _ = classA hm_pos hm_odd hsf ^ 2 * classC hm_pos hm_odd hsf hp_prime hp_dvd := by
        rw [classA_sq_eq_one hm_pos hm_odd hsf]
    _ = classA hm_pos hm_odd hsf *
          (classA hm_pos hm_odd hsf * classC hm_pos hm_odd hsf hp_prime hp_dvd) := by
        rw [sq, mul_assoc]
    _ = classA hm_pos hm_odd hsf := by rw [hprod_one, mul_one]

/-- **Sharp distinctness equivalence for $\mathcal{C}$ and $\mathcal{A}$**: for any prime divisor
$p \mid m$, $\mathcal{C} \ne \mathcal{A}$ if and only if $p < m$. -/
theorem classC_ne_classA_iff_lt {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {p : ℕ} (hp_prime : p.Prime) (hp_dvd : p ∣ m) :
    classC hm_pos hm_odd hsf hp_prime hp_dvd ≠ classA hm_pos hm_odd hsf ↔ p < m := by
  refine ⟨fun hne ↦ ?_, classC_ne_classA_of_lt hm_pos hm_odd hsf hp_prime hp_dvd⟩
  have hle : p ≤ m := Nat.le_of_dvd hm_pos hp_dvd
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exact absurd (classC_eq_classA_of_eq hm_pos hm_odd hsf hp_prime hp_dvd heq) hne

private lemma squarefree_235 : Squarefree (9 * 5 ^ 2 + 2 * 5) := by
  rw [show 9 * 5 ^ 2 + 2 * 5 = 5 * 47 by norm_num, Nat.squarefree_mul_iff]
  exact ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree,
    (by norm_num : Nat.Prime 47).squarefree⟩

/-- **Concrete boundary counterexample at $m = 5, p = 5$ ($9 \cdot 5^2 + 2 \cdot 5 = 235$)**
(under standard Lean axioms): all standing and local hypotheses ($0 < 5$, $\mathrm{Odd}\; 5$,
$5 \equiv 2 \pmod{3}$, $\mathrm{Squarefree}\; 235$, $5$ prime, $5 \le 5$, $5 \mid 5$) hold
simultaneously, yet $\mathcal{C} = \mathcal{A}$ in $\mathrm{Cl}(\mathcal{O}_{k_5})$. -/
theorem counterexample_m5_classC_eq_classA :
    ∃ (hm_pos : 0 < 5) (hm_odd : Odd 5) (hsf : Squarefree (9 * 5 ^ 2 + 2 * 5))
      (hp_prime : Nat.Prime 5) (hp_dvd : 5 ∣ 5),
      5 % 3 = 2 ∧ 5 ≤ 5 ∧
        classC hm_pos hm_odd hsf hp_prime hp_dvd = classA hm_pos hm_odd hsf :=
  ⟨by decide, by decide, squarefree_235, by norm_num, dvd_rfl, by decide, le_rfl,
    classC_eq_classA_of_eq (by decide) (by decide) squarefree_235 (by norm_num) dvd_rfl rfl⟩

/-- **Refutation of universal distinctness $\mathcal{C} \ne \mathcal{A}$** (under standard Lean
axioms): it is not true that $\mathcal{C} \ne \mathcal{A}$ holds for every odd integer
$m \equiv 2 \pmod{3}$ with $9m^2 + 2m$ squarefree and every prime divisor $p \ge 5$ of $m$. -/
theorem not_forall_classC_ne_classA :
    ¬ (∀ (m : ℕ) (hm_pos : 0 < m) (hm_odd : Odd m), m % 3 = 2 →
        ∀ (hsf : Squarefree (9 * m ^ 2 + 2 * m)) (p : ℕ) (hp_prime : p.Prime),
          5 ≤ p → ∀ (hp_dvd : p ∣ m),
          classC hm_pos hm_odd hsf hp_prime hp_dvd ≠ classA hm_pos hm_odd hsf) := by
  intro hforall
  obtain ⟨hm_pos, hm_odd, hsf, hp_prime, hp_dvd, hm_mod, hp_ge5, heq⟩ :=
    counterexample_m5_classC_eq_classA
  exact hforall 5 hm_pos hm_odd hm_mod hsf 5 hp_prime hp_ge5 hp_dvd heq

/-- **Partial Dedekind zeta value at the boundary witness $m = 5, p = 5$**: both $\mathcal{C}$ and
$\mathcal{A}$ evaluate to $\zeta_{k_5}(-1, \mathcal{C}) = \zeta_{k_5}(-1, \mathcal{A}) =
\frac{721}{30}$. -/
theorem partialZeta_m5_classC_eq_classA :
    ∃ (hm_pos : 0 < 5) (hm_odd : Odd 5) (hsf : Squarefree (9 * 5 ^ 2 + 2 * 5))
      (hp_prime : Nat.Prime 5) (hp_dvd : 5 ∣ 5),
      NumberField.partialDedekindZetaC (km 5 hm_pos)
          (classC hm_pos hm_odd hsf hp_prime hp_dvd) (-1) = (721 / 30 : ℂ) ∧
        NumberField.partialDedekindZetaC (km 5 hm_pos)
          (classA hm_pos hm_odd hsf) (-1) = (721 / 30 : ℂ) := by
  have hm_pos : 0 < 5 := by decide
  have hm_odd : Odd 5 := by decide
  have hsf : Squarefree (9 * 5 ^ 2 + 2 * 5) := squarefree_235
  have hp_prime : Nat.Prime 5 := by norm_num
  have hp_dvd : 5 ∣ 5 := dvd_rfl
  have heq : classC hm_pos hm_odd hsf hp_prime hp_dvd = classA hm_pos hm_odd hsf :=
    classC_eq_classA_of_eq hm_pos hm_odd hsf hp_prime hp_dvd rfl
  have hzA : NumberField.partialDedekindZetaC (km 5 hm_pos)
      (classA hm_pos hm_odd hsf) (-1) = (721 / 30 : ℂ) := by
    rw [partialZeta_classA hm_pos hm_odd hsf]; norm_num
  exact ⟨hm_pos, hm_odd, hsf, hp_prime, hp_dvd, heq ▸ hzA, hzA⟩

/-! ### 3. Analytic Characterization of Order-$4$ Class Groups for Composite $m$ ($p < m$) -/

/-- Explicit rational sum of $60$ times the four partial Dedekind zeta values
$\zeta_{k_m}(-1, \mathcal{P}) + \zeta_{k_m}(-1, \mathcal{A}) + \zeta_{k_m}(-1, \mathcal{B}) +
\zeta_{k_m}(-1, \mathcal{C})$: multiplying the final term $\frac{9p^4}{180p^2}$ of
$\zeta_{k_m}(-1, \mathcal{C})$ by $60$ produces $+3p^2$. -/
theorem sixty_mul_sum_partialZeta_eq {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hm_mod : m % 3 = 2) (hsf : Squarefree (9 * m ^ 2 + 2 * m))
    {p : ℕ} (hp_prime : p.Prime) (hp_dvd : p ∣ m) :
    (60 : ℂ) * (NumberField.partialDedekindZetaC (km m hm_pos) (classP m hm_pos) (-1) +
        NumberField.partialDedekindZetaC (km m hm_pos) (classA hm_pos hm_odd hsf) (-1) +
        NumberField.partialDedekindZetaC (km m hm_pos) (classB hm_pos hm_odd hm_mod hsf) (-1) +
        NumberField.partialDedekindZetaC (km m hm_pos)
          (classC hm_pos hm_odd hsf hp_prime hp_dvd) (-1)) =
      ((1 / 3 * (147 * (m : ℚ) ^ 3 + 49 * (m : ℚ) ^ 2 + 308 * (m : ℚ) + 46) +
          (m : ℚ) ^ 2 / (p : ℚ) ^ 2 * (36 * (m : ℚ) + 12) +
          9 * (m : ℚ) * (p : ℚ) ^ 2 + 10 * (m : ℚ) + 3 * (p : ℚ) ^ 2 : ℚ) : ℂ) := by
  rw [partialZeta_classP hm_pos hm_odd hsf, partialZeta_classA hm_pos hm_odd hsf,
    partialZeta_classB hm_pos hm_odd hm_mod hsf,
    partialZeta_classC hm_pos hm_odd hsf hp_prime hp_dvd]
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hrat : (60 : ℚ) * (((108 * (m : ℚ) ^ 3 + 36 * (m : ℚ) ^ 2 + 57 * (m : ℚ) + 9) / 180) +
        ((27 * (m : ℚ) ^ 3 + 9 * (m : ℚ) ^ 2 + 138 * (m : ℚ) + 36) / 180) +
        ((12 * (m : ℚ) ^ 3 + 4 * (m : ℚ) ^ 2 + 113 * (m : ℚ) + 1) / 180) +
        ((108 * (m : ℚ) ^ 3 + 36 * (m : ℚ) ^ 2 + 27 * (p : ℚ) ^ 4 * (m : ℚ) +
          30 * (p : ℚ) ^ 2 * (m : ℚ) + 9 * (p : ℚ) ^ 4) / (180 * (p : ℚ) ^ 2))) =
      1 / 3 * (147 * (m : ℚ) ^ 3 + 49 * (m : ℚ) ^ 2 + 308 * (m : ℚ) + 46) +
        (m : ℚ) ^ 2 / (p : ℚ) ^ 2 * (36 * (m : ℚ) + 12) +
        9 * (m : ℚ) * (p : ℚ) ^ 2 + 10 * (m : ℚ) + 3 * (p : ℚ) ^ 2 := by
    field_simp
    ring
  exact_mod_cast hrat

private lemma zmod_two_pow_val_add {G : Type*} [CommGroup G] {g : G} (hg : g ^ 2 = 1)
    (a b : ZMod 2) : g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  fin_cases a <;> fin_cases b
  · change g ^ 0 = g ^ 0 * g ^ 0; simp
  · change g ^ 1 = g ^ 0 * g ^ 1; simp
  · change g ^ 1 = g ^ 1 * g ^ 0; simp
  · change g ^ 0 = g ^ 1 * g ^ 1; simpa [sq] using hg.symm

/-- **Analytic Klein-four structure and divisor-sum identity for composite $m$ ($p < m$)**: when
$h(9m^2 + 2m) = 4$ and $p \ge 5$ is a proper prime divisor $p < m$ of $m$, the four pairwise
distinct classes $\{\mathcal{P}, \mathcal{A}, \mathcal{B}, \mathcal{C}\}$ exhaust
$\mathrm{Cl}(\mathcal{O}_{k_m})$, partial-zeta comparison forces $\mathcal{B}^{-1} = \mathcal{B}$
and $\mathrm{Cl}(\mathcal{O}_{k_m}) \simeq \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$,
and summing $\zeta_{k_m}(-1, \cdot)$ against the Siegel–Zagier formula yields the closed-form
divisor sum. -/
theorem thm1_order_four_of_lt {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m))
    (h4 : NumberField.classNumber (km m hm_pos) = 4)
    {p : ℕ} (hp_prime : p.Prime) (hp_ge5 : 5 ≤ p) (hp_dvd : p ∣ m) (hp_lt : p < m) :
    Nonempty (ClassGroup (𝓞 (km m hm_pos)) ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
      ∑ᶠ ℓ : {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (9 * (m : ℝ) ^ 2 + 2 * (m : ℝ))},
          (ArithmeticFunction.sigma 1 (9 * m ^ 2 + 2 * m - ℓ.1.natAbs ^ 2) : ℚ) =
        1 / 3 * (147 * (m : ℚ) ^ 3 + 49 * (m : ℚ) ^ 2 + 308 * (m : ℚ) + 46) +
          (m : ℚ) ^ 2 / (p : ℚ) ^ 2 * (36 * (m : ℚ) + 12) +
          9 * (m : ℚ) * (p : ℚ) ^ 2 + 10 * (m : ℚ) + 3 * (p : ℚ) ^ 2 := by
  classical
  set P := classP m hm_pos
  set A := classA hm_pos hm_odd hsf
  set B := classB hm_pos hm_odd hm_mod hsf
  set C := classC hm_pos hm_odd hsf hp_prime hp_dvd
  have hP1 : P = 1 := classP_def m hm_pos
  have hAP : A ≠ P := classA_ne_classP hm_pos hm_odd hm_mod hsf
  have hBP : B ≠ P := classB_ne_classP hm_pos hm_odd hm_mod hsf
  have hCP : C ≠ P := classC_ne_classP hm_pos hm_odd hsf hp_prime hp_dvd
  have hAB : A ≠ B := classA_ne_classB hm_pos hm_odd hm_mod hsf
  have hCB : C ≠ B := classC_ne_classB hm_pos hm_odd hm_mod hsf hp_prime hp_dvd
  have hCA : C ≠ A := classC_ne_classA_of_lt hm_pos hm_odd hsf hp_prime hp_dvd hp_lt
  have hP_not : P ∉ ({A, B, C} : Finset (ClassGroup (𝓞 (km m hm_pos)))) := by
    simp [hAP.symm, hBP.symm, hCP.symm]
  have hA_not : A ∉ ({B, C} : Finset (ClassGroup (𝓞 (km m hm_pos)))) := by
    simp [hAB, hCA.symm]
  have hB_not : B ∉ ({C} : Finset (ClassGroup (𝓞 (km m hm_pos)))) := by
    simp [hCB.symm]
  let S : Finset (ClassGroup (𝓞 (km m hm_pos))) := {P, A, B, C}
  have hcardS : S.card = 4 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem hP_not, Finset.card_insert_of_notMem hA_not,
      Finset.card_insert_of_notMem hB_not, Finset.card_singleton]
  have huniv : S = Finset.univ :=
    Finset.eq_univ_of_card S (hcardS.trans h4.symm)
  have hmem_cases : ∀ x : ClassGroup (𝓞 (km m hm_pos)), x = P ∨ x = A ∨ x = B ∨ x = C := fun x ↦ by
    have hx : x ∈ S := huniv ▸ Finset.mem_univ x
    simpa [S] using hx
  have hB_inv_eq : B⁻¹ = B := by
    rcases hmem_cases B⁻¹ with h1 | hA | hB | hC
    · have hB1 : B = P := by rw [← inv_inv B, h1, hP1, inv_one]
      exact absurd hB1 hBP
    · have hz := congrArg (fun c ↦ NumberField.partialDedekindZetaC (km m hm_pos) c (-1)) hA
      rw [partialZeta_classB_inv hm_pos hm_odd hm_mod hsf,
        partialZeta_classA hm_pos hm_odd hsf] at hz
      have hrat := Rat.cast_injective hz
      have hmQ : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
      nlinarith
    · exact hB
    · have hz := congrArg (fun c ↦ NumberField.partialDedekindZetaC (km m hm_pos) c (-1)) hC
      rw [partialZeta_classB_inv hm_pos hm_odd hm_mod hsf,
        ← partialZeta_classB hm_pos hm_odd hm_mod hsf] at hz
      have hC_inv : C⁻¹ = C := inv_eq_of_mul_eq_one_right (by
        simpa [sq] using classC_sq_eq_one hm_pos hm_odd hsf hp_prime hp_dvd)
      have hBC : C = B := by rw [← hC_inv, ← hC, inv_inv]
      exact absurd hBC hCB
  have hA_sq : A ^ 2 = 1 := classA_sq_eq_one hm_pos hm_odd hsf
  have hB_sq : B ^ 2 = 1 := by
    calc B ^ 2 = B * B := sq B
      _ = B⁻¹ * B := by rw [hB_inv_eq]
      _ = 1 := inv_mul_cancel B
  let φ : Multiplicative (ZMod 2 × ZMod 2) →* ClassGroup (𝓞 (km m hm_pos)) :=
    { toFun := fun u ↦ A ^ (Multiplicative.toAdd u).1.val * B ^ (Multiplicative.toAdd u).2.val
      map_one' := by simp
      map_mul' := fun u v ↦ by
        rw [toAdd_mul, Prod.fst_add, Prod.snd_add, zmod_two_pow_val_add hA_sq,
          zmod_two_pow_val_add hB_sq, mul_mul_mul_comm] }
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro u hu
    rw [MonoidHom.mem_ker] at hu
    rcases u with ⟨a, b⟩
    fin_cases a <;> fin_cases b
    · rfl
    · change A ^ 0 * B ^ 1 = 1 at hu
      rw [pow_zero, one_mul, pow_one] at hu
      exact absurd (hu.trans hP1.symm) hBP
    · change A ^ 1 * B ^ 0 = 1 at hu
      rw [pow_one, pow_zero, mul_one] at hu
      exact absurd (hu.trans hP1.symm) hAP
    · change A ^ 1 * B ^ 1 = 1 at hu
      rw [pow_one, pow_one] at hu
      have hAB_eq : A = B := by
        calc A = A * (B * B⁻¹) := by rw [mul_inv_cancel, mul_one]
          _ = (A * B) * B⁻¹ := (mul_assoc A B B⁻¹).symm
          _ = B := by rw [hu, one_mul, hB_inv_eq]
      exact absurd hAB_eq hAB
  have hcard_eq : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) =
      Fintype.card (ClassGroup (𝓞 (km m hm_pos))) := by
    have hV4 : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by decide
    rw [hV4]
    exact h4.symm
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_eq⟩
  refine ⟨⟨(MulEquiv.ofBijective φ hφ_bij).symm⟩, ?_⟩
  have hsum_zeta : ∑ X : ClassGroup (𝓞 (km m hm_pos)),
      NumberField.partialDedekindZetaC (km m hm_pos) X (-1) =
        TauCeti.LFunctions.dedekindZetaC (km m hm_pos) (-1) :=
    NumberField.sum_partialDedekindZetaC_eq_dedekindZetaC (by norm_num : (-1 : ℂ) ≠ 1)
  have hsum_four : ∑ X : ClassGroup (𝓞 (km m hm_pos)),
      NumberField.partialDedekindZetaC (km m hm_pos) X (-1) =
        NumberField.partialDedekindZetaC (km m hm_pos) P (-1) +
          NumberField.partialDedekindZetaC (km m hm_pos) A (-1) +
          NumberField.partialDedekindZetaC (km m hm_pos) B (-1) +
          NumberField.partialDedekindZetaC (km m hm_pos) C (-1) := by
    rw [← huniv]
    dsimp [S]
    rw [Finset.sum_insert hP_not, Finset.sum_insert hA_not, Finset.sum_insert hB_not,
      Finset.sum_singleton]
    ring
  rw [hsum_four, dedekindZetaC_km_neg_one hm_pos hm_odd hsf] at hsum_zeta
  have h60 := congrArg (fun z : ℂ ↦ (60 : ℂ) * z) hsum_zeta.symm
  rw [show (60 : ℂ) * ((1 / 60 : ℂ) *
        ∑ᶠ ℓ : {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (9 * (m : ℝ) ^ 2 + 2 * (m : ℝ))},
          (ArithmeticFunction.sigma 1 (9 * m ^ 2 + 2 * m - ℓ.1.natAbs ^ 2) : ℂ)) =
      ∑ᶠ ℓ : {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (9 * (m : ℝ) ^ 2 + 2 * (m : ℝ))},
        (ArithmeticFunction.sigma 1 (9 * m ^ 2 + 2 * m - ℓ.1.natAbs ^ 2) : ℂ) by ring,
    sixty_mul_sum_partialZeta_eq hm_pos hm_odd hm_mod hsf hp_prime hp_dvd] at h60
  let _ : Finite {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (9 * (m : ℝ) ^ 2 + 2 * (m : ℝ))} :=
    finite_radicand_divisor_subtype m
  let _ : Fintype {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (9 * (m : ℝ) ^ 2 + 2 * (m : ℝ))} :=
    Fintype.ofFinite _
  have hp_pos_q : (0 : ℚ) < (p : ℚ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 5) hp_ge5
  have hcast_sum :
      (∑ᶠ ℓ : {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (9 * (m : ℝ) ^ 2 + 2 * (m : ℝ))},
        (ArithmeticFunction.sigma 1 (9 * m ^ 2 + 2 * m - ℓ.1.natAbs ^ 2) : ℂ)) =
      ((∑ᶠ ℓ : {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (9 * (m : ℝ) ^ 2 + 2 * (m : ℝ))},
        (ArithmeticFunction.sigma 1 (9 * m ^ 2 + 2 * m - ℓ.1.natAbs ^ 2) : ℚ) : ℚ) : ℂ) := by
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Rat.cast_sum]
    simp
  rw [hcast_sum] at h60
  have hrat_eq := Rat.cast_injective h60
  linarith [hp_pos_q]

/-! ### 4. Pell Descent for $\mathcal{B}^4 \ne 1$, Bound $h(9m^2 + 2m) \ge 6$, and Main Theorem -/

private lemma sq_emod_four_zero_or_one' (a : ℤ) : (a ^ 2) % 4 = 0 ∨ (a ^ 2) % 4 = 1 := by
  have hm : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have heq : a = 4 * (a / 4) + a % 4 := (Int.mul_ediv_add_emod a 4).symm
  rcases hm with h | h | h | h <;> rw [heq, h] <;> ring_nf <;> omega

private lemma pell_norm_ne_neg_81 {m : ℕ} (hm_odd : Odd m) (x y : ℤ) :
    x ^ 2 - radicand m * y ^ 2 ≠ -81 := fun h ↦ by
  have hmod : (x ^ 2 - radicand m * y ^ 2) % 4 = (-81 : ℤ) % 4 := congrArg (· % 4) h
  rw [Int.sub_emod, Int.mul_emod, radicand_mod_four hm_odd] at hmod
  rcases sq_emod_four_zero_or_one' x with hx | hx <;>
    rcases sq_emod_four_zero_or_one' y with hy | hy <;> rw [hx, hy] at hmod <;> omega

private lemma admissible_small_or_ge_23 {m : ℕ} (hm_odd : Odd m) (hm_mod : m % 3 = 2) :
    m = 5 ∨ m = 11 ∨ m = 17 ∨ 23 ≤ m := by
  obtain ⟨k, rfl⟩ := hm_odd
  omega

private lemma not_sq_eq_radicand_add_81 {m : ℕ} (hm_odd : Odd m) (hm_mod : m % 3 = 2) (x : ℤ) :
    x ^ 2 ≠ radicand m + 81 := fun h ↦ by
  have habs : |x| * |x| = 9 * (m : ℤ) ^ 2 + 2 * (m : ℤ) + 81 := by
    rw [← sq, sq_abs, h, radicand_def]
  have hnn : 0 ≤ |x| := abs_nonneg x
  rcases admissible_small_or_ge_23 hm_odd hm_mod with rfl | rfl | rfl | hm23
  · push_cast at habs
    by_cases hle : |x| ≤ 17
    · nlinarith
    · have hge : 18 ≤ |x| := by omega
      nlinarith
  · push_cast at habs
    by_cases hle : |x| ≤ 34
    · nlinarith
    · have hge : 35 ≤ |x| := by omega
      nlinarith
  · push_cast at habs
    by_cases hle : |x| ≤ 52
    · nlinarith
    · have hge : 53 ≤ |x| := by omega
      nlinarith
  · have hmZ : (23 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm23
    by_cases hle : |x| ≤ 3 * (m : ℤ)
    · nlinarith
    · have hge : 3 * (m : ℤ) + 1 ≤ |x| := by omega
      nlinarith

private lemma not_sq_eq_four_mul_radicand_add_81 {m : ℕ} (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (x : ℤ) : x ^ 2 ≠ 4 * radicand m + 81 := fun h ↦ by
  have habs : |x| * |x| = 36 * (m : ℤ) ^ 2 + 8 * (m : ℤ) + 81 := by
    rw [← sq, sq_abs, h, radicand_def]; ring
  have hnn : 0 ≤ |x| := abs_nonneg x
  rcases admissible_small_or_ge_23 hm_odd hm_mod with rfl | rfl | rfl | hm23
  · push_cast at habs
    by_cases hle : |x| ≤ 31
    · nlinarith
    · have hge : 32 ≤ |x| := by omega
      nlinarith
  · push_cast at habs
    by_cases hle : |x| ≤ 67
    · nlinarith
    · have hge : 68 ≤ |x| := by omega
      nlinarith
  · push_cast at habs
    by_cases hle : |x| ≤ 103
    · nlinarith
    · have hge : 104 ≤ |x| := by omega
      nlinarith
  · have hmZ : (23 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm23
    by_cases hle : |x| ≤ 6 * (m : ℤ)
    · nlinarith
    · have hge : 6 * (m : ℤ) + 1 ≤ |x| := by omega
      nlinarith

private lemma dvd_of_dvd_abs {d z : ℤ} (h : d ∣ |z|) : d ∣ z := by
  rcases le_or_gt 0 z with hz | hz
  · rwa [abs_of_nonneg hz] at h
  · rw [abs_of_neg hz] at h
    exact dvd_neg.mp h

private lemma no_primitive_pell_81 {m : ℕ} (hm_odd : Odd m) (hm_mod : m % 3 = 2) :
    ∀ n : ℕ, ∀ x y : ℤ, y.natAbs = n → x ^ 2 - radicand m * y ^ 2 = 81 →
      ¬ (3 ∣ x ∧ 3 ∣ y) → False := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x y hyn hpell hndvd
    rcases eq_or_ne n 0 with rfl | hn0
    · have hy0 : y = 0 := Int.natAbs_eq_zero.mp hyn
      subst hy0
      have hx81 : (x - 9) * (x + 9) = 0 := by linarith
      rcases mul_eq_zero.mp hx81 with hx9 | hx9
      · exact hndvd ⟨⟨3, by omega⟩, dvd_zero 3⟩
      · exact hndvd ⟨⟨-3, by omega⟩, dvd_zero 3⟩
    · rcases eq_or_ne n 1 with rfl | hn1
      · have hysq : y ^ 2 = 1 := by
          have hZ : ((y.natAbs : ℤ) ^ 2) = y ^ 2 := Int.natAbs_sq y
          rw [hyn] at hZ; norm_num at hZ; exact hZ.symm
        have hx_eq : x ^ 2 = radicand m + 81 := by rw [hysq, mul_one] at hpell; linarith
        exact not_sq_eq_radicand_add_81 hm_odd hm_mod x hx_eq
      · rcases eq_or_ne n 2 with rfl | hn2
        · have hysq : y ^ 2 = 4 := by
            have hZ : ((y.natAbs : ℤ) ^ 2) = y ^ 2 := Int.natAbs_sq y
            rw [hyn] at hZ; norm_num at hZ; exact hZ.symm
          have hx_eq : x ^ 2 = 4 * radicand m + 81 := by
            rw [hysq, mul_comm (radicand m) 4] at hpell; linarith
          exact not_sq_eq_four_mul_radicand_add_81 hm_odd hm_mod x hx_eq
        · have hn3 : 3 ≤ n := by omega
          set x₀ : ℤ := |x|
          set y₀ : ℤ := |y|
          have hx₀_nn : 0 ≤ x₀ := abs_nonneg x
          have hy₀_eq : y₀ = (n : ℤ) := by
            dsimp [y₀]; rw [← Int.natCast_natAbs, hyn]
          have hy₀_ge3 : 3 ≤ y₀ := by rw [hy₀_eq]; exact_mod_cast hn3
          have hpell₀ : x₀ ^ 2 - radicand m * y₀ ^ 2 = 81 := by
            dsimp [x₀, y₀]; rwa [sq_abs, sq_abs]
          have hndvd₀ : ¬ (3 ∣ x₀ ∧ 3 ∣ y₀) := fun ⟨hx3, hy3⟩ ↦
            hndvd ⟨dvd_of_dvd_abs hx3, dvd_of_dvd_abs hy3⟩
          set x' : ℤ := (9 * (m : ℤ) + 1) * x₀ - 3 * radicand m * y₀
          set y' : ℤ := 3 * x₀ - (9 * (m : ℤ) + 1) * y₀
          have hpell' : x' ^ 2 - radicand m * y' ^ 2 = 81 := by
            have hunit : (9 * (m : ℤ) + 1) ^ 2 - 9 * radicand m = 1 := by
              rw [radicand_def]; ring
            calc x' ^ 2 - radicand m * y' ^ 2
                = ((9 * (m : ℤ) + 1) ^ 2 - 9 * radicand m) *
                    (x₀ ^ 2 - radicand m * y₀ ^ 2) := by
                  dsimp [x', y']; ring
              _ = 81 := by rw [hunit, one_mul, hpell₀]
          have hndvd' : ¬ (3 ∣ x' ∧ 3 ∣ y') := fun ⟨hx', hy'⟩ ↦ by
            have hx₀3 : 3 ∣ x₀ := by
              have hrel : x₀ = x' + 3 * (radicand m * y₀ - 3 * (m : ℤ) * x₀) := by
                dsimp [x']; ring
              rw [hrel]
              exact dvd_add hx' (dvd_mul_right 3 _)
            have hy₀3 : 3 ∣ y₀ := by
              have hrel : y₀ = -y' + 3 * (x₀ - 3 * (m : ℤ) * y₀) := by
                dsimp [y']; ring
              rw [hrel]
              exact dvd_add hy'.neg_right (dvd_mul_right 3 _)
            exact hndvd₀ ⟨hx₀3, hy₀3⟩
          have hm5 : (5 : ℤ) ≤ (m : ℤ) := by
            exact_mod_cast five_le_of_admissible hm_odd hm_mod
          have hlo_sq : (9 * (m : ℤ) * y₀) ^ 2 < (3 * x₀) ^ 2 := by
            have h9 : (3 * x₀) ^ 2 = (9 * (m : ℤ) * y₀) ^ 2 + 18 * (m : ℤ) * y₀ ^ 2 + 729 := by
              have hp := hpell₀; rw [radicand_def] at hp; linear_combination 9 * hp
            have hpos : 0 < 18 * (m : ℤ) * y₀ ^ 2 := by positivity
            linarith
          have hhi_sq : (3 * x₀) ^ 2 < ((9 * (m : ℤ) + 2) * y₀) ^ 2 := by
            have hdiff : ((9 * (m : ℤ) + 2) * y₀) ^ 2 - (3 * x₀) ^ 2 =
                (18 * (m : ℤ) + 4) * y₀ ^ 2 - 729 := by
              have hp := hpell₀; rw [radicand_def] at hp; linear_combination -9 * hp
            have hy₀_sq : 9 ≤ y₀ ^ 2 := by nlinarith
            nlinarith
          have hlo : 9 * (m : ℤ) * y₀ < 3 * x₀ := by
            by_contra hle
            push Not at hle
            nlinarith
          have hhi : 3 * x₀ < (9 * (m : ℤ) + 2) * y₀ := by
            by_contra hge
            push Not at hge
            have hnn_rhs : 0 ≤ (9 * (m : ℤ) + 2) * y₀ := by positivity
            nlinarith
          have hy'_lt : y'.natAbs < n := by
            have h1 : -y₀ < y' := by dsimp [y']; linarith
            have h2 : y' < y₀ := by dsimp [y']; linarith
            rw [hy₀_eq] at h1 h2
            omega
          exact ih y'.natAbs hy'_lt x' y' rfl hpell' hndvd'

/-- **Non-principality of $\mathfrak{b}^4$ in $\mathrm{Cl}(\mathcal{O}_{k_m})$** (under standard
Lean axioms): for every odd integer $m \equiv 2 \pmod{3}$ with $9m^2 + 2m$ squarefree,
$\mathcal{B}^4 \ne 1$. -/
theorem classB_pow_four_ne_one {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    classB hm_pos hm_odd hm_mod hsf ^ 4 ≠ 1 := fun hpow ↦ by
  let _ : Fact (¬ IsSquare (radicand m)) := ⟨not_isSquare_radicand hm_pos⟩
  rw [classB_def, ← map_pow, ClassGroup.mk0_eq_one_iff] at hpow
  obtain ⟨⟨γ, hspan_eq⟩⟩ := hpow
  change idealB hm_pos hm_odd hsf ^ 4 = Ideal.span {γ} at hspan_eq
  replace hspan_eq := hspan_eq.symm
  have h3_not_dvd : ¬ ((3 : 𝓞 (km m hm_pos)) ∣ γ) := fun h3γ ↦ by
    have hspan_le : Ideal.span {γ} ≤ Ideal.span {(3 : 𝓞 (km m hm_pos))} :=
      Ideal.span_singleton_le_span_singleton.mpr h3γ
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hspan_le
    rw [← span_three_eq_idealB_mul_conj hm_pos hm_odd hm_mod hsf, hspan_eq, mul_assoc] at hJ
    have hpow4 : idealB hm_pos hm_odd hsf ^ 4 =
        idealB hm_pos hm_odd hsf * idealB hm_pos hm_odd hsf ^ 3 := by ring
    rw [hpow4] at hJ
    have hcancel : idealB hm_pos hm_odd hsf ^ 3 = idealBConj hm_pos hm_odd hsf * J :=
      mul_left_cancel₀ (idealB_ne_bot hm_pos hm_odd hm_mod hsf) hJ
    have hdvd3 : idealBConj hm_pos hm_odd hsf ∣ idealB hm_pos hm_odd hsf ^ 3 := ⟨J, hcancel⟩
    have hle_conj : idealB hm_pos hm_odd hsf ≤ idealBConj hm_pos hm_odd hsf := fun z hz ↦
      (isMaximal_idealBConj hm_pos hm_odd hm_mod hsf).isPrime.mem_of_pow_mem 3
        (Ideal.le_of_dvd hdvd3 (Ideal.pow_mem_pow hz 3))
    have heq_conj : idealB hm_pos hm_odd hsf = idealBConj hm_pos hm_odd hsf :=
      (isMaximal_idealB hm_pos hm_odd hm_mod hsf).eq_of_le
        (isMaximal_idealBConj hm_pos hm_odd hm_mod hsf).ne_top hle_conj
    exact idealB_ne_idealBConj hm_pos hm_odd hm_mod hsf heq_conj
  set e := ringOfIntegersKmEquiv hm_pos hm_odd hsf
  set x : ℤ := (e γ).re
  set y : ℤ := (e γ).im
  have hγ_symm : γ = e.symm ⟨x, y⟩ := by
    have hmk : (⟨x, y⟩ : QuadraticAlgebra ℤ (radicand m) 0) = e γ := by ext <;> rfl
    rw [hmk, e.symm_apply_apply]
  have hndvd : ¬ (3 ∣ x ∧ 3 ∣ y) := fun ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ ↦ h3_not_dvd <| by
    refine ⟨e.symm ⟨x₁, y₁⟩, ?_⟩
    rw [hγ_symm]
    have h3mk : (⟨x, y⟩ : QuadraticAlgebra ℤ (radicand m) 0) =
        algebraMap ℤ (QuadraticAlgebra ℤ (radicand m) 0) 3 * ⟨x₁, y₁⟩ := by
      ext
      · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re,
          QuadraticAlgebra.algebraMap_im]
        linarith
      · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
          QuadraticAlgebra.algebraMap_im]
        linarith
    have h3O : algebraMap ℤ (𝓞 (km m hm_pos)) 3 = (3 : 𝓞 (km m hm_pos)) := by
      rw [algebraMap_int_eq]; rfl
    rw [h3mk, map_mul, AlgEquiv.commutes, h3O]
  have hnorm_natAbs : (x ^ 2 - radicand m * y ^ 2).natAbs = 81 := by
    have hnorm_γ : Algebra.norm ℤ γ = x ^ 2 - radicand m * y ^ 2 := by
      rw [hγ_symm]
      exact QuadraticAlgebra.norm_ringOfIntegersEquiv_symm (squarefree_radicand hsf)
        (by rw [radicand_mod_four hm_odd]; decide) ⟨x, y⟩
    have habs_span : Ideal.absNorm (Ideal.span {γ}) = 81 := by
      rw [hspan_eq, map_pow, absNorm_idealB hm_pos hm_odd hm_mod hsf]
      norm_num
    rw [← hnorm_γ, ← Ideal.absNorm_span_singleton, habs_span]
  have hpell : x ^ 2 - radicand m * y ^ 2 = 81 := by
    have hcases : x ^ 2 - radicand m * y ^ 2 = (81 : ℕ) ∨
        x ^ 2 - radicand m * y ^ 2 = -(81 : ℕ) :=
      Int.natAbs_eq_iff.mp hnorm_natAbs
    rcases hcases with hpos | hneg
    · exact_mod_cast hpos
    · exact absurd (by exact_mod_cast hneg) (pell_norm_ne_neg_81 hm_odd x y)
  exact no_primitive_pell_81 hm_odd hm_mod y.natAbs x y rfl hpell hndvd

/-- **Exclusion of class number $4$** (under standard Lean axioms): for every odd integer
$m \equiv 2 \pmod{3}$ with $9m^2 + 2m$ squarefree, $h(9m^2 + 2m) \ne 4$. -/
theorem classNumber_km_ne_four {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    NumberField.classNumber (km m hm_pos) ≠ 4 := fun h4 ↦ by
  have hpow : classB hm_pos hm_odd hm_mod hsf ^ NumberField.classNumber (km m hm_pos) = 1 :=
    pow_card_eq_one
  rw [h4] at hpow
  exact classB_pow_four_ne_one hm_pos hm_odd hm_mod hsf hpow

/-- **Strengthened class number lower bound $h(9m^2 + 2m) \ge 6$**: combining $h(9m^2 + 2m) \ge 4$,
$2 \mid h(9m^2 + 2m)$, and $h(9m^2 + 2m) \ne 4$ yields $6 \le h(9m^2 + 2m)$ for every odd
$m \equiv 2 \pmod{3}$ with $9m^2 + 2m$ squarefree. -/
theorem six_le_classNumber_km {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    6 ≤ NumberField.classNumber (km m hm_pos) := by
  have hge4 := four_le_classNumber_km hm_pos hm_odd hm_mod hsf
  have hne4 := classNumber_km_ne_four hm_pos hm_odd hm_mod hsf
  obtain ⟨t, ht⟩ := even_classNumber_km hm_pos hm_odd hm_mod hsf
  omega

/-- **Repaired main theorem for $k_m = \mathbb{Q}(\sqrt{9m^2 + 2m})$** (with the exact $+3p^2$
coefficient from $60 \cdot \zeta_{k_m}(-1, \mathcal{C})$): proves $h(9m^2 + 2m) \ge 4$, invokes the
analytic partial-zeta and Siegel–Zagier proof `thm1_order_four_of_lt` on all composite cases
$p < m$, and closes the prime boundary $p = m$ via `classNumber_km_ne_four`. -/
theorem thm1_repaired {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    4 ≤ NumberField.classNumber (km m hm_pos) ∧
      (NumberField.classNumber (km m hm_pos) = 4 →
        Nonempty (ClassGroup (𝓞 (km m hm_pos)) ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
          ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ m →
            ∑ᶠ ℓ : {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (9 * (m : ℝ) ^ 2 + 2 * (m : ℝ))},
                (ArithmeticFunction.sigma 1 (9 * m ^ 2 + 2 * m - ℓ.1.natAbs ^ 2) : ℚ) =
              1 / 3 * (147 * (m : ℚ) ^ 3 + 49 * (m : ℚ) ^ 2 + 308 * (m : ℚ) + 46) +
                (m : ℚ) ^ 2 / (p : ℚ) ^ 2 * (36 * (m : ℚ) + 12) +
                9 * (m : ℚ) * (p : ℚ) ^ 2 + 10 * (m : ℚ) + 3 * (p : ℚ) ^ 2) := by
  refine ⟨four_le_classNumber_km hm_pos hm_odd hm_mod hsf, fun h4 ↦ ⟨?_, ?_⟩⟩
  · by_cases hm_prime : m.Prime
    · exact absurd h4 (classNumber_km_ne_four hm_pos hm_odd hm_mod hsf)
    · have hm5 : 5 ≤ m := five_le_of_admissible hm_odd hm_mod
      have hm_ne1 : m ≠ 1 := by omega
      have hp_prime : m.minFac.Prime := Nat.minFac_prime hm_ne1
      have hp_dvd : m.minFac ∣ m := Nat.minFac_dvd m
      have hp_gt3 : 3 < m.minFac :=
        three_lt_prime_of_dvd_admissible hm_odd hm_mod hp_prime hp_dvd
      have hp_ne4 : m.minFac ≠ 4 := fun h ↦ by rw [h] at hp_prime; exact absurd hp_prime (by decide)
      have hp_ge5 : 5 ≤ m.minFac := by omega
      have hp_lt : m.minFac < m :=
        lt_of_le_of_ne (Nat.minFac_le hm_pos) fun heq ↦ hm_prime (heq ▸ hp_prime)
      exact (thm1_order_four_of_lt hm_pos hm_odd hm_mod hsf h4 hp_prime hp_ge5 hp_dvd hp_lt).1
  · intro p hp_prime hp_ge5 hp_dvd
    rcases lt_or_eq_of_le (Nat.le_of_dvd hm_pos hp_dvd) with hp_lt | hp_eq
    · exact (thm1_order_four_of_lt hm_pos hm_odd hm_mod hsf h4 hp_prime hp_ge5 hp_dvd hp_lt).2
    · exact absurd (hp_eq ▸ h4) (classNumber_km_ne_four (hp_eq ▸ hm_pos) (hp_eq ▸ hm_odd)
        (hp_eq ▸ hm_mod) (hp_eq ▸ hsf))

/-- **Main theorem for $k_m = \mathbb{Q}(\sqrt{9m^2 + 2m})$**: for every odd integer
$m \equiv 2 \pmod{3}$ with $9m^2 + 2m$ squarefree, $h(9m^2 + 2m) \ge 4$, and if
$h(9m^2 + 2m) = 4$ then $\mathrm{Cl}(\mathcal{O}_{k_m}) \simeq \mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z}$ and the stated divisor-sum equation holds for every prime divisor
$p \ge 5$ of $m$. -/
theorem thm1 {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    4 ≤ NumberField.classNumber (km m hm_pos) ∧
      (NumberField.classNumber (km m hm_pos) = 4 →
        Nonempty (ClassGroup (𝓞 (km m hm_pos)) ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
          ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ m →
            ∑ᶠ ℓ : {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (9 * (m : ℝ) ^ 2 + 2 * (m : ℝ))},
                (ArithmeticFunction.sigma 1 (9 * m ^ 2 + 2 * m - ℓ.1.natAbs ^ 2) : ℚ) =
              1 / 3 * (147 * (m : ℚ) ^ 3 + 49 * (m : ℚ) ^ 2 + 308 * (m : ℚ) + 46) +
                (m : ℚ) ^ 2 / (p : ℚ) ^ 2 * (36 * (m : ℚ) + 12) +
                9 * (m : ℚ) * (p : ℚ) ^ 2 + 10 * (m : ℚ) + 9 * (p : ℚ) ^ 2) := by
  refine ⟨four_le_classNumber_km hm_pos hm_odd hm_mod hsf, fun h4 ↦ ?_⟩
  refine ⟨(thm1_repaired hm_pos hm_odd hm_mod hsf).2 h4 |>.1, fun p hp_prime hp_ge5 hp_dvd ↦ ?_⟩
  rcases lt_or_eq_of_le (Nat.le_of_dvd hm_pos hp_dvd) with hp_lt | hp_eq
  · obtain ⟨⟨eV4⟩, -⟩ :=
      thm1_order_four_of_lt hm_pos hm_odd hm_mod hsf h4 hp_prime hp_ge5 hp_dvd hp_lt
    have hv4_pow : ∀ u : Multiplicative (ZMod 2 × ZMod 2), u ^ 4 = 1 := by decide
    have hB4 : classB hm_pos hm_odd hm_mod hsf ^ 4 = 1 :=
      eV4.injective (by rw [map_pow, map_one]; exact hv4_pow _)
    exact absurd hB4 (classB_pow_four_ne_one hm_pos hm_odd hm_mod hsf)
  · exact absurd (hp_eq ▸ h4) (classNumber_km_ne_four (hp_eq ▸ hm_pos) (hp_eq ▸ hm_odd)
      (hp_eq ▸ hm_mod) (hp_eq ▸ hsf))

/-! ### 5. Presentation-Independent Transfer to Arbitrary Quadratic Number Fields -/

/-- Canonical $\mathbb{Q}$-algebra isomorphism $K \simeq_{\mathbb{Q}} k_m$ for any number field $K$
generated over $\mathbb{Q}$ by an algebraic integer $\theta \in \mathcal{O}_K$ with minimal
polynomial $X^2 - (9m^2 + 2m)$. -/
noncomputable def kmAlgEquivOfMinpoly (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm_pos : 0 < m) {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C (radicand m))
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    K ≃ₐ[ℚ] km m hm_pos := by
  have hθ_sq : (θ : K) * (θ : K) =
      ((radicand m : ℤ) : ℚ) • (1 : K) + (0 : ℚ) • (θ : K) := by
    rw [← sq, NumberField.coe_gen_sq_ratCast hmin, Algebra.smul_def, mul_one, zero_smul, add_zero]
  let f : QuadraticAlgebra ℚ ((radicand m : ℤ) : ℚ) 0 →ₐ[ℚ] K :=
    QuadraticAlgebra.lift ⟨(θ : K), hθ_sq⟩
  let f' : km m hm_pos →ₐ[ℚ] K := f
  have hf_surj : Function.Surjective f' := fun x ↦ by
    obtain ⟨a, b, rfl⟩ := NumberField.exists_eq_add_mul_gen hmin hgen x
    refine ⟨(kmEquiv m hm_pos).symm ⟨b, a⟩, ?_⟩
    change f ⟨b, a⟩ = _
    simp [f, QuadraticAlgebra.lift_apply_apply, Algebra.smul_def]
  exact (AlgEquiv.ofBijective f' ⟨f'.toRingHom.injective, hf_surj⟩).symm

/-- Any number field $K = \mathbb{Q}(\theta)$ with $\mathrm{minpoly}_{\mathbb{Z}}(\theta) =
X^2 - (9m^2 + 2m)$ has the same class number as $k_m$. -/
theorem classNumber_eq_km_of_minpoly (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm_pos : 0 < m) {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C (radicand m))
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    NumberField.classNumber K = NumberField.classNumber (km m hm_pos) := by
  let eO : 𝓞 K ≃+* 𝓞 (km m hm_pos) :=
    NumberField.RingOfIntegers.mapRingEquiv (kmAlgEquivOfMinpoly K hm_pos hmin hgen).toRingEquiv
  exact Fintype.card_congr (ClassGroup.mulEquiv eO).toEquiv

/-- Presentation-independent version of `thm1_repaired` for any quadratic number field
$K = \mathbb{Q}(\theta)$ with $\mathrm{minpoly}_{\mathbb{Z}}(\theta) = X^2 - (9m^2 + 2m)$. -/
theorem thm1_repaired_of_numberField (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C (radicand m))
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    4 ≤ NumberField.classNumber K ∧
      (NumberField.classNumber K = 4 →
        Nonempty (ClassGroup (𝓞 K) ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
          ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ m →
            ∑ᶠ ℓ : {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (9 * (m : ℝ) ^ 2 + 2 * (m : ℝ))},
                (ArithmeticFunction.sigma 1 (9 * m ^ 2 + 2 * m - ℓ.1.natAbs ^ 2) : ℚ) =
              1 / 3 * (147 * (m : ℚ) ^ 3 + 49 * (m : ℚ) ^ 2 + 308 * (m : ℚ) + 46) +
                (m : ℚ) ^ 2 / (p : ℚ) ^ 2 * (36 * (m : ℚ) + 12) +
                9 * (m : ℚ) * (p : ℚ) ^ 2 + 10 * (m : ℚ) + 3 * (p : ℚ) ^ 2) := by
  have hcard := classNumber_eq_km_of_minpoly K hm_pos hmin hgen
  let eO : 𝓞 K ≃+* 𝓞 (km m hm_pos) :=
    NumberField.RingOfIntegers.mapRingEquiv (kmAlgEquivOfMinpoly K hm_pos hmin hgen).toRingEquiv
  let eCl : ClassGroup (𝓞 K) ≃* ClassGroup (𝓞 (km m hm_pos)) := ClassGroup.mulEquiv eO
  obtain ⟨hge4, himp⟩ := thm1_repaired hm_pos hm_odd hm_mod hsf
  refine ⟨hcard.symm ▸ hge4, fun hK4 ↦ ?_⟩
  obtain ⟨⟨eV4⟩, hsum⟩ := himp (hcard ▸ hK4)
  exact ⟨⟨eCl.trans eV4⟩, hsum⟩

/-- **Presentation-independent main theorem** for any number field $K = \mathbb{Q}(\theta)$
presented by an algebraic integer $\theta \in \mathcal{O}_K$ with minimal polynomial
$X^2 - (9m^2 + 2m)$. -/
theorem thm1_of_numberField (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C (radicand m))
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    4 ≤ NumberField.classNumber K ∧
      (NumberField.classNumber K = 4 →
        Nonempty (ClassGroup (𝓞 K) ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
          ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ m →
            ∑ᶠ ℓ : {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (9 * (m : ℝ) ^ 2 + 2 * (m : ℝ))},
                (ArithmeticFunction.sigma 1 (9 * m ^ 2 + 2 * m - ℓ.1.natAbs ^ 2) : ℚ) =
              1 / 3 * (147 * (m : ℚ) ^ 3 + 49 * (m : ℚ) ^ 2 + 308 * (m : ℚ) + 46) +
                (m : ℚ) ^ 2 / (p : ℚ) ^ 2 * (36 * (m : ℚ) + 12) +
                9 * (m : ℚ) * (p : ℚ) ^ 2 + 10 * (m : ℚ) + 9 * (p : ℚ) ^ 2) := by
  have hcard := classNumber_eq_km_of_minpoly K hm_pos hmin hgen
  let eO : 𝓞 K ≃+* 𝓞 (km m hm_pos) :=
    NumberField.RingOfIntegers.mapRingEquiv (kmAlgEquivOfMinpoly K hm_pos hmin hgen).toRingEquiv
  let eCl : ClassGroup (𝓞 K) ≃* ClassGroup (𝓞 (km m hm_pos)) := ClassGroup.mulEquiv eO
  obtain ⟨hge4, himp⟩ := thm1 hm_pos hm_odd hm_mod hsf
  refine ⟨hcard.symm ▸ hge4, fun hK4 ↦ ?_⟩
  obtain ⟨⟨eV4⟩, hsum⟩ := himp (hcard ▸ hK4)
  exact ⟨⟨eCl.trans eV4⟩, hsum⟩

/-! ### 6. Concrete Intended-Domain Non-Vacuity Witnesses ($m = 5$ and $m = 35$) -/

/-- **Intended-domain witness at $m = 5$ ($d = 235 = 5 \cdot 47$)**: verifies joint consistency of
all family hypotheses for prime $m = 5$ and instantiates `classB_pow_four_ne_one`,
`four_le_classNumber_km`, `six_le_classNumber_km`, `classNumber_km_ne_four`, and `thm1`. -/
theorem intended_domain_witness_m5 :
    ∃ (hm_pos : 0 < 5) (hm_odd : Odd 5) (hm_mod : 5 % 3 = 2)
      (hsf : Squarefree (9 * 5 ^ 2 + 2 * 5)),
      classB hm_pos hm_odd hm_mod hsf ^ 4 ≠ 1 ∧
        4 ≤ NumberField.classNumber (km 5 hm_pos) ∧
        6 ≤ NumberField.classNumber (km 5 hm_pos) ∧
        NumberField.classNumber (km 5 hm_pos) ≠ 4 ∧
        (NumberField.classNumber (km 5 hm_pos) = 4 →
          Nonempty (ClassGroup (𝓞 (km 5 hm_pos)) ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
            ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ 5 →
              ∑ᶠ ℓ : {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (9 * (5 : ℝ) ^ 2 + 2 * (5 : ℝ))},
                  (ArithmeticFunction.sigma 1 (9 * 5 ^ 2 + 2 * 5 - ℓ.1.natAbs ^ 2) : ℚ) =
                1 / 3 * (147 * (5 : ℚ) ^ 3 + 49 * (5 : ℚ) ^ 2 + 308 * (5 : ℚ) + 46) +
                  (5 : ℚ) ^ 2 / (p : ℚ) ^ 2 * (36 * (5 : ℚ) + 12) +
                  9 * (5 : ℚ) * (p : ℚ) ^ 2 + 10 * (5 : ℚ) + 9 * (p : ℚ) ^ 2) := by
  have hm_pos : 0 < 5 := by decide
  have hm_odd : Odd 5 := by decide
  have hm_mod : 5 % 3 = 2 := by decide
  have hsf : Squarefree (9 * 5 ^ 2 + 2 * 5) := squarefree_235
  obtain ⟨h4, himp⟩ := thm1 hm_pos hm_odd hm_mod hsf
  exact ⟨hm_pos, hm_odd, hm_mod, hsf,
    classB_pow_four_ne_one hm_pos hm_odd hm_mod hsf,
    h4, six_le_classNumber_km hm_pos hm_odd hm_mod hsf,
    classNumber_km_ne_four hm_pos hm_odd hm_mod hsf, himp⟩

private lemma squarefree_11095 : Squarefree (9 * 35 ^ 2 + 2 * 35) := by
  have hsf_7_317 : Squarefree (7 * 317) :=
    Nat.squarefree_mul_iff.mpr
      ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree,
        (by norm_num : Nat.Prime 317).squarefree⟩
  rw [show 9 * 35 ^ 2 + 2 * 35 = 5 * (7 * 317) by norm_num, Nat.squarefree_mul_iff]
  exact ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, hsf_7_317⟩

/-- **Intended-domain composite witness at $m = 35, p = 5 < 35$ ($d = 11095 = 5 \cdot 7 \cdot
317$)**: verifies joint consistency of all family and proper-prime-divisor hypotheses on a
composite admissible parameter, establishes pairwise distinctness of all four classes
$\mathcal{P}, \mathcal{A}, \mathcal{B}, \mathcal{C}$ in $\mathrm{Cl}(\mathcal{O}_{k_{35}})$, and
instantiates `four_le_classNumber_km`, `six_le_classNumber_km`, and `thm1`. -/
theorem intended_domain_witness_m35 :
    ∃ (hm_pos : 0 < 35) (hm_odd : Odd 35) (hm_mod : 35 % 3 = 2)
      (hsf : Squarefree (9 * 35 ^ 2 + 2 * 35))
      (hp_prime : Nat.Prime 5) (hp_dvd : 5 ∣ 35),
      5 ≤ 5 ∧ 5 < 35 ∧
        classC hm_pos hm_odd hsf hp_prime hp_dvd ≠ classA hm_pos hm_odd hsf ∧
        classC hm_pos hm_odd hsf hp_prime hp_dvd ≠ classB hm_pos hm_odd hm_mod hsf ∧
        4 ≤ NumberField.classNumber (km 35 hm_pos) ∧
        6 ≤ NumberField.classNumber (km 35 hm_pos) ∧
        (NumberField.classNumber (km 35 hm_pos) = 4 →
          Nonempty (ClassGroup (𝓞 (km 35 hm_pos)) ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
            ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ 35 →
              ∑ᶠ ℓ : {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (9 * (35 : ℝ) ^ 2 + 2 * (35 : ℝ))},
                  (ArithmeticFunction.sigma 1 (9 * 35 ^ 2 + 2 * 35 - ℓ.1.natAbs ^ 2) : ℚ) =
                1 / 3 * (147 * (35 : ℚ) ^ 3 + 49 * (35 : ℚ) ^ 2 + 308 * (35 : ℚ) + 46) +
                  (35 : ℚ) ^ 2 / (p : ℚ) ^ 2 * (36 * (35 : ℚ) + 12) +
                  9 * (35 : ℚ) * (p : ℚ) ^ 2 + 10 * (35 : ℚ) + 9 * (p : ℚ) ^ 2) := by
  have hm_pos : 0 < 35 := by decide
  have hm_odd : Odd 35 := by decide
  have hm_mod : 35 % 3 = 2 := by decide
  have hsf : Squarefree (9 * 35 ^ 2 + 2 * 35) := squarefree_11095
  have hp_prime : Nat.Prime 5 := by norm_num
  have hp_dvd : 5 ∣ 35 := by norm_num
  have hp_lt : 5 < 35 := by decide
  obtain ⟨h4, himp⟩ := thm1 hm_pos hm_odd hm_mod hsf
  exact ⟨hm_pos, hm_odd, hm_mod, hsf, hp_prime, hp_dvd, le_rfl, hp_lt,
    classC_ne_classA_of_lt hm_pos hm_odd hsf hp_prime hp_dvd hp_lt,
    classC_ne_classB hm_pos hm_odd hm_mod hsf hp_prime hp_dvd,
    h4, six_le_classNumber_km hm_pos hm_odd hm_mod hsf, himp⟩

/-- **Concrete counterexample at $m = 35, p = 5 < 35$ ($d = 11095$) to the $+9p^2$ scaling of
Equations (2.1)–(2.4)** (under standard Lean axioms): all standing and composite-case assumptions
hold on $k_{35}$ (including $h(11095) \ne 4$), and $60$ times the sum of the four rational
expressions in Equations (2.1)–(2.4) equals $2195120 \ne 2195270$ (the $+9p^2$ value). -/
theorem counterexample_m35_eq205_scaling_ne :
    ∃ (hm_pos : 0 < 35) (hm_odd : Odd 35) (hm_mod : 35 % 3 = 2)
      (hsf : Squarefree (9 * 35 ^ 2 + 2 * 35))
      (hp_prime : Nat.Prime 5) (hp_dvd : 5 ∣ 35),
      5 ≤ 5 ∧ 5 < 35 ∧
        classC hm_pos hm_odd hsf hp_prime hp_dvd ^ 2 = 1 ∧
        classB hm_pos hm_odd hm_mod hsf ^ 4 ≠ 1 ∧
        NumberField.classNumber (km 35 hm_pos) ≠ 4 ∧
        (60 : ℚ) * (((108 * (35 : ℚ) ^ 3 + 36 * (35 : ℚ) ^ 2 + 57 * (35 : ℚ) + 9) / 180) +
            ((27 * (35 : ℚ) ^ 3 + 9 * (35 : ℚ) ^ 2 + 138 * (35 : ℚ) + 36) / 180) +
            ((12 * (35 : ℚ) ^ 3 + 4 * (35 : ℚ) ^ 2 + 113 * (35 : ℚ) + 1) / 180) +
            ((108 * (35 : ℚ) ^ 3 + 36 * (35 : ℚ) ^ 2 + 27 * (5 : ℚ) ^ 4 * (35 : ℚ) +
              30 * (5 : ℚ) ^ 2 * (35 : ℚ) + 9 * (5 : ℚ) ^ 4) / (180 * (5 : ℚ) ^ 2))) ≠
          1 / 3 * (147 * (35 : ℚ) ^ 3 + 49 * (35 : ℚ) ^ 2 + 308 * (35 : ℚ) + 46) +
            (35 : ℚ) ^ 2 / (5 : ℚ) ^ 2 * (36 * (35 : ℚ) + 12) +
            9 * (35 : ℚ) * (5 : ℚ) ^ 2 + 10 * (35 : ℚ) + 9 * (5 : ℚ) ^ 2 := by
  refine ⟨by decide, by decide, by decide, squarefree_11095, by norm_num, by norm_num, le_rfl,
    by decide,
    classC_sq_eq_one (by decide) (by decide) squarefree_11095 (by norm_num) (by norm_num),
    classB_pow_four_ne_one (by decide) (by decide) (by decide) squarefree_11095,
    classNumber_km_ne_four (by decide) (by decide) (by decide) squarefree_11095, ?_⟩
  norm_num

/-- **Concrete witness at $m = 35, p = 5 < 35$ ($d = 11095$) for the $+3p^2$ versus $+9p^2$
partial-zeta sum scaling**: all standing and composite-case assumptions hold ($\mathcal{P},
\mathcal{A}, \mathcal{B}, \mathcal{C}$ pairwise distinct), and $60(\zeta_{k_{35}}(-1, \mathcal{P}) +
\zeta_{k_{35}}(-1, \mathcal{A}) + \zeta_{k_{35}}(-1, \mathcal{B}) +
\zeta_{k_{35}}(-1, \mathcal{C})) = 2195120$, which differs by $6p^2 = 150$ from the $+9p^2$
expression ($2195270$). -/
theorem counterexample_m35_sixty_mul_sum_partialZeta_ne :
    ∃ (hm_pos : 0 < 35) (hm_odd : Odd 35) (hm_mod : 35 % 3 = 2)
      (hsf : Squarefree (9 * 35 ^ 2 + 2 * 35))
      (hp_prime : Nat.Prime 5) (hp_dvd : 5 ∣ 35),
      5 ≤ 5 ∧ 5 < 35 ∧
        classC hm_pos hm_odd hsf hp_prime hp_dvd ≠ classA hm_pos hm_odd hsf ∧
        (60 : ℂ) * (NumberField.partialDedekindZetaC (km 35 hm_pos) (classP 35 hm_pos) (-1) +
            NumberField.partialDedekindZetaC (km 35 hm_pos) (classA hm_pos hm_odd hsf) (-1) +
            NumberField.partialDedekindZetaC (km 35 hm_pos) (classB hm_pos hm_odd hm_mod hsf) (-1) +
            NumberField.partialDedekindZetaC (km 35 hm_pos)
              (classC hm_pos hm_odd hsf hp_prime hp_dvd) (-1)) = (2195120 : ℂ) ∧
        (60 : ℂ) * (NumberField.partialDedekindZetaC (km 35 hm_pos) (classP 35 hm_pos) (-1) +
            NumberField.partialDedekindZetaC (km 35 hm_pos) (classA hm_pos hm_odd hsf) (-1) +
            NumberField.partialDedekindZetaC (km 35 hm_pos) (classB hm_pos hm_odd hm_mod hsf) (-1) +
            NumberField.partialDedekindZetaC (km 35 hm_pos)
              (classC hm_pos hm_odd hsf hp_prime hp_dvd) (-1)) ≠
          ((1 / 3 * (147 * (35 : ℚ) ^ 3 + 49 * (35 : ℚ) ^ 2 + 308 * (35 : ℚ) + 46) +
              (35 : ℚ) ^ 2 / (5 : ℚ) ^ 2 * (36 * (35 : ℚ) + 12) +
              9 * (35 : ℚ) * (5 : ℚ) ^ 2 + 10 * (35 : ℚ) + 9 * (5 : ℚ) ^ 2 : ℚ) : ℂ) := by
  have hm_pos : 0 < 35 := by decide
  have hm_odd : Odd 35 := by decide
  have hm_mod : 35 % 3 = 2 := by decide
  have hsf : Squarefree (9 * 35 ^ 2 + 2 * 35) := squarefree_11095
  have hp_prime : Nat.Prime 5 := by norm_num
  have hp_dvd : 5 ∣ 35 := by norm_num
  have hp_lt : 5 < 35 := by decide
  have hval :
      (60 : ℂ) * (NumberField.partialDedekindZetaC (km 35 hm_pos) (classP 35 hm_pos) (-1) +
          NumberField.partialDedekindZetaC (km 35 hm_pos) (classA hm_pos hm_odd hsf) (-1) +
          NumberField.partialDedekindZetaC (km 35 hm_pos) (classB hm_pos hm_odd hm_mod hsf) (-1) +
          NumberField.partialDedekindZetaC (km 35 hm_pos)
            (classC hm_pos hm_odd hsf hp_prime hp_dvd) (-1)) = (2195120 : ℂ) := by
    rw [sixty_mul_sum_partialZeta_eq hm_pos hm_odd hm_mod hsf hp_prime hp_dvd]
    norm_num
  exact ⟨hm_pos, hm_odd, hm_mod, hsf, hp_prime, hp_dvd, le_rfl, hp_lt,
    classC_ne_classA_of_lt hm_pos hm_odd hsf hp_prime hp_dvd hp_lt, hval,
    by rw [hval]; norm_num⟩

end Papers.arxiv_2504_02319
