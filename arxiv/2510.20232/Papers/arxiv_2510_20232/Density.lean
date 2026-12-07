module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khai-Hoan Nguyen-Dang, Nguyen Thai Hung,
   "α-monogeneity of pure number fields: criterion and density", arXiv:2510.20232v3,
   https://arxiv.org/abs/2510.20232v2, DOI: https://doi.org/10.1142/S1793042126501228. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20232.Criterion
public import Papers.arxiv_2510_20232.LocalObstruction
public import Papers.arxiv_2510_20232.SquarefreeAP

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.NormNum.Prime
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Natural Density for $\alpha$-Monogenic Pure Number Fields

Formalizes the Section 1 and Section 3 natural-density results for $\alpha$-monogenic pure number
fields $K = \mathbb{Q}(\alpha)$ with $\alpha^n = m$ ($n \ge 2$), unconditionally under standard
Lean axioms.

## Main declarations

* `exists_pureGenerator_of_irreducible`: pure number field $K = \mathbb{Q}[X]/(X^n - m)$ and
  generator $\alpha \in \mathcal{O}_K$ ($n \ge 2$).
* `deltaN`, `alphaMonogenicParamSet`, `badPatternSet`, `goodLocalSet`, `exactPatternSet`,
  `apAlphaMonogenicSet`, `lambdaAP`, `sfModSquarefreeSet`: density constants and parameter sets.
* `exists_crt_finset`: finite Chinese remainder theorem over pairwise coprime moduli.
* `hasTwoSidedDensity_alphaMonogenicParamSet`, `hasOneSidedDensity_alphaMonogenicParamSet`,
  `twoSidedCount_alphaMonogenicParamSet_sub_isBigO`,
  `oneSidedCount_alphaMonogenicParamSet_sub_isBigO`: global density $\delta_n$ and $O_n(X^{1/2})$
  interval counts.
* `hasTwoSidedDensity_apAlphaMonogenicSet`, `exists_modEq_forcing_alphaMonogenic`,
  `hasTwoSidedDensity_exactPatternSet`,
  `hasRelTwoSidedDensity_sfModSquarefreeSet_sdiff_badLocalSet`: AP densities, forcing progressions,
  pattern independence, and mod-$p$ conditional densities.

## Source correspondence

From `revised_IJNT_2.tex`, Sections `\label{sec:intro}` and
`\label{sec:density}`:
* `\label{eq:BP-density}`, `\label{eq:Gn-density}`: `hasTwoSidedDensity_badPatternSet`,
  `hasTwoSidedDensity_goodLocalSet` (and one-sided versions)
* `\label{thm:density}`, `\label{thm:intro-density}`, `\label{cor:interval-count}`:
  `deltaN`, `alphaMonogenicParamSet`, `hasTwoSidedDensity_alphaMonogenicParamSet`,
  `hasOneSidedDensity_alphaMonogenicParamSet`, `twoSidedCount_alphaMonogenicParamSet_sub_isBigO`,
  `hasRelOneSidedDensity_alphaMonogenicParamSet_squarefreeIntSet`, `deltaN_eq_of_primeFactors_eq`
* `\label{ex:degree-specific-density}`, `\label{rem:cubic}`, `\label{ex:monotonicity}`:
  `deltaN_two`..`deltaN_six`, `deltaN_antitone_of_dvd`,
  `mem_alphaMonogenicParamSet_two_iff`..`mem_alphaMonogenicParamSet_six_iff`
* `\label{cor:AP-density}`, `\label{ex:quartic-AP}`, `\label{cor:full-AP}`:
  `apAlphaMonogenicSet`, `lambdaAP`, `hasTwoSidedDensity_apAlphaMonogenicSet`,
  `hasTwoSidedDensity_quartic_mod_four_three`, `exists_modEq_forcing_alphaMonogenic`
* `\label{prop:obstruction-patterns}`, `\label{prop:conditional-local}`:
  `exactPatternSet`, `hasTwoSidedDensity_exactPatternSet`,
  `hasRelTwoSidedDensity_badPatternSet_squarefreeIntSet`, `sfModSquarefreeSet`,
  `hasRelTwoSidedDensity_sfModSquarefreeSet_sdiff_badLocalSet`
-/

@[expose] public section

namespace Papers.arxiv_2510_20232

open Asymptotics Filter Polynomial NumberField
open scoped NumberField Topology

/-! ### Section 1: Pure Generators, Densities, and Parameter Sets -/

section Definitions

private theorem exists_pureGenerator_aux (n : ℕ) (hn : 2 ≤ n) (m : ℤ)
    [hf : Fact (Irreducible (X ^ n - C (m : ℚ)))] :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : 𝓞 K), IsPureGenerator n m α := by
  let f : ℚ[X] := X ^ n - C (m : ℚ); let K := AdjoinRoot f
  have _hchar : CharZero K := charZero_of_injective_ringHom (AdjoinRoot.coe_injective' (f := f))
  have hsub : (DivisionRing.toRatAlgebra : Algebra ℚ K) = AdjoinRoot.instAlgebra f :=
    Subsingleton.elim _ _
  have hfd : FiniteDimensional ℚ K := by
    rw [hsub]; exact Module.Finite.of_basis (AdjoinRoot.powerBasis hf.out.ne_zero).basis
  let x : K := AdjoinRoot.root f
  have hx : x ^ n = (m : K) := by
    change AdjoinRoot.root (X ^ n - C (m : ℚ)) ^ n = (m : K)
    rw [AdjoinRoot.root_X_pow_sub_C_pow]; exact map_intCast (AdjoinRoot.of f) m
  let α : 𝓞 K := ⟨x, IsIntegral.of_pow (by omega : 0 < n)
    (by rw [hx, ← eq_intCast (algebraMap ℤ K) m]; exact isIntegral_algebraMap)⟩
  have hadj : Algebra.adjoin ℚ ({(α : K)} : Set K) = ⊤ := by
    change @Algebra.adjoin ℚ K _ _ DivisionRing.toRatAlgebra {x} = ⊤
    rw [hsub]; exact AdjoinRoot.adjoinRoot_eq_top (f := f)
  exact ⟨K, inferInstance, ⟨⟩, α, (isPureGenerator_iff n m α).mpr ⟨hn, hf.out, hx, hadj⟩⟩

/-- Every irreducible pure polynomial $X^n - m$ ($n \ge 2$) admits a pure number field $K$ and
pure generator $\alpha \in \mathcal{O}_K$ with $\alpha^n = m$. -/
theorem exists_pureGenerator_of_irreducible {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hirr : Irreducible (Polynomial.X ^ n - Polynomial.C (m : ℚ))) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : 𝓞 K), IsPureGenerator n m α :=
  @exists_pureGenerator_aux n hn m ⟨hirr⟩

/-- Natural density $\delta_n = \frac{6}{\pi^2} \prod_{p \mid n} \frac{p}{p + 1}$ of
$\alpha$-monogenic pure parameters of degree $n$. -/
noncomputable def deltaN (n : ℕ) : ℝ :=
  (6 / Real.pi ^ 2) * ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) + 1))

/-- Definitional unfolding of `deltaN`. -/
theorem deltaN_def (n : ℕ) :
    deltaN n = (6 / Real.pi ^ 2) * ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) + 1)) := rfl

/-- Positivity of `deltaN n` for every `n : ℕ`. -/
theorem deltaN_pos (n : ℕ) : 0 < deltaN n :=
  mul_pos (by positivity [Real.pi_pos]) <| Finset.prod_pos fun p hp ↦ by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    positivity

/-- `deltaN n` depends only on `n.primeFactors` (hence only on $\mathrm{rad}(n)$). -/
theorem deltaN_eq_of_primeFactors_eq {n₁ n₂ : ℕ} (h : n₁.primeFactors = n₂.primeFactors) :
    deltaN n₁ = deltaN n₂ := by rw [deltaN_def, deltaN_def, h]

/-- `deltaN n` depends only on the radical $\prod_{p \mid n} p$. -/
theorem deltaN_eq_of_rad_eq {n₁ n₂ : ℕ}
    (hrad : ∏ p ∈ n₁.primeFactors, p = ∏ p ∈ n₂.primeFactors, p) :
    deltaN n₁ = deltaN n₂ := by
  apply deltaN_eq_of_primeFactors_eq; ext p
  have hmem : ∀ s t : Finset ℕ, (∀ q ∈ s, q.Prime) → (∀ q ∈ t, q.Prime) →
      (∏ q ∈ s, q = ∏ q ∈ t, q) → p ∈ s → p ∈ t := fun s t hs ht heq hp ↦
    let ⟨q, hq, hpq⟩ := (Nat.prime_iff.mp (hs p hp)).exists_mem_finset_dvd
      (heq ▸ Finset.dvd_prod_of_mem _ hp)
    ((Nat.dvd_prime (ht q hq)).mp hpq).resolve_left (hs p hp).ne_one ▸ hq
  exact ⟨hmem _ _ (fun _ ↦ Nat.prime_of_mem_primeFactors) (fun _ ↦ Nat.prime_of_mem_primeFactors)
    hrad, hmem _ _ (fun _ ↦ Nat.prime_of_mem_primeFactors) (fun _ ↦ Nat.prime_of_mem_primeFactors)
    hrad.symm⟩

/-- The parameter set $\mathcal{M}_n$ of nonzero integers $m$ for which $X^n - m$ is irreducible
over $\mathbb{Q}$ and admits an $\alpha$-monogenic pure generator. -/
def alphaMonogenicParamSet (n : ℕ) : Set ℤ :=
  {m : ℤ | m ≠ 0 ∧ Irreducible (Polynomial.X ^ n - Polynomial.C (m : ℚ)) ∧
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : 𝓞 K),
      IsPureGenerator n m α ∧ IsAlphaMonogenic α}

/-- Definitional unfolding of `alphaMonogenicParamSet`. -/
theorem alphaMonogenicParamSet_def (n : ℕ) :
    alphaMonogenicParamSet n =
      {m : ℤ | m ≠ 0 ∧ Irreducible (Polynomial.X ^ n - Polynomial.C (m : ℚ)) ∧
        ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : 𝓞 K),
          IsPureGenerator n m α ∧ IsAlphaMonogenic α} := rfl

/-- If `m ∈ alphaMonogenicParamSet n`, then every pure generator $\alpha$ with $\alpha^n = m$
satisfies $\mathbb{Z}[\alpha] = \mathcal{O}_K$. -/
theorem isAlphaMonogenic_of_mem_alphaMonogenicParamSet {n : ℕ} {m : ℤ} {K : Type*} [Field K]
    [NumberField K] {α : 𝓞 K} (hm : m ∈ alphaMonogenicParamSet n)
    (hα : IsPureGenerator n m α) : IsAlphaMonogenic α := by
  rcases hm with ⟨_, _, _, _, _, α₀, hα₀, hmono₀⟩
  exact (isAlphaMonogenic_iff_squarefree_and_zmod hα).mpr
    ((isAlphaMonogenic_iff_squarefree_and_zmod hα₀).mp hmono₀)

/-- Membership in `alphaMonogenicParamSet n` from any pure generator witness $\alpha$. -/
theorem mem_alphaMonogenicParamSet_of_isPureGenerator {n : ℕ} {m : ℤ} {K : Type*} [Field K]
    [NumberField K] {α : 𝓞 K} (hα : IsPureGenerator n m α) (hmono : IsAlphaMonogenic α) :
    m ∈ alphaMonogenicParamSet n := by
  obtain ⟨K₀, _, _, α₀, hα₀⟩ := exists_pureGenerator_of_irreducible hα.two_le hα.irreducible_rat
  exact ⟨hα.ne_zero, hα.irreducible_rat, K₀, inferInstance, inferInstance, α₀, hα₀,
    (isAlphaMonogenic_iff_squarefree_and_zmod hα₀).mpr
      ((isAlphaMonogenic_iff_squarefree_and_zmod hα).mp hmono)⟩

/-- Universal characterization of `alphaMonogenicParamSet n` for $n \ge 2$. -/
theorem mem_alphaMonogenicParamSet_iff_forall {n : ℕ} (hn : 2 ≤ n) {m : ℤ} :
    m ∈ alphaMonogenicParamSet n ↔
      m ≠ 0 ∧ Irreducible (Polynomial.X ^ n - Polynomial.C (m : ℚ)) ∧
        ∀ (K : Type) [Field K] [NumberField K] (α : 𝓞 K),
          IsPureGenerator n m α → IsAlphaMonogenic α := by
  refine ⟨fun hm ↦ ⟨hm.1, hm.2.1, fun K _ _ α hα ↦
    isAlphaMonogenic_of_mem_alphaMonogenicParamSet hm hα⟩, fun ⟨hm0, hirr, hall⟩ ↦ ?_⟩
  obtain ⟨K, _, _, α, hα⟩ := exists_pureGenerator_of_irreducible hn hirr
  exact ⟨hm0, hirr, K, inferInstance, inferInstance, α, hα, hall K α hα⟩

/-- Squarefree integers lying in `badLocalSet p` for all `p ∈ P` ($\mathcal{B}_P$). -/
def badPatternSet (P : Finset ℕ) : Set ℤ := squarefreeIntSet ∩ ⋂ p ∈ P, badLocalSet p

/-- Definitional unfolding of `badPatternSet`. -/
theorem badPatternSet_def (P : Finset ℕ) :
    badPatternSet P = squarefreeIntSet ∩ ⋂ p ∈ P, badLocalSet p := rfl

/-- Membership characterization of `badPatternSet`. -/
@[simp, grind =] theorem mem_badPatternSet_iff {P : Finset ℕ} {m : ℤ} :
    m ∈ badPatternSet P ↔ m ∈ squarefreeIntSet ∧ ∀ p ∈ P, m ∈ badLocalSet p := by
  simp [badPatternSet_def]

/-- Squarefree integers avoiding `badLocalSet p` for all $p \mid n$ ($\mathcal{G}_n$). -/
def goodLocalSet (n : ℕ) : Set ℤ := squarefreeIntSet ∩ ⋂ p ∈ n.primeFactors, (badLocalSet p)ᶜ

/-- Definitional unfolding of `goodLocalSet`. -/
theorem goodLocalSet_def (n : ℕ) :
    goodLocalSet n = squarefreeIntSet ∩ ⋂ p ∈ n.primeFactors, (badLocalSet p)ᶜ := rfl

/-- Membership characterization of `goodLocalSet`. -/
@[simp, grind =] theorem mem_goodLocalSet_iff {n : ℕ} {m : ℤ} :
    m ∈ goodLocalSet n ↔ m ∈ squarefreeIntSet ∧ ∀ p ∈ n.primeFactors, m ∉ badLocalSet p := by
  simp [goodLocalSet_def]

/-- Exact local obstruction pattern set $\mathcal{F}_T$ for $T \subseteq P_n$. -/
def exactPatternSet (n : ℕ) (T : Finset ℕ) : Set ℤ :=
  squarefreeIntSet ∩ (⋂ p ∈ T, badLocalSet p) ∩ ⋂ p ∈ n.primeFactors \ T, (badLocalSet p)ᶜ

/-- Definitional unfolding of `exactPatternSet`. -/
theorem exactPatternSet_def (n : ℕ) (T : Finset ℕ) :
    exactPatternSet n T =
      squarefreeIntSet ∩ (⋂ p ∈ T, badLocalSet p) ∩ ⋂ p ∈ n.primeFactors \ T, (badLocalSet p)ᶜ :=
  rfl

/-- Membership characterization of `exactPatternSet`. -/
@[simp, grind =] theorem mem_exactPatternSet_iff {n : ℕ} {T : Finset ℕ} {m : ℤ} :
    m ∈ exactPatternSet n T ↔ m ∈ squarefreeIntSet ∧ (∀ p ∈ T, m ∈ badLocalSet p) ∧
      ∀ p ∈ n.primeFactors \ T, m ∉ badLocalSet p := by simp [exactPatternSet_def, and_assoc]

/-- For $T \subseteq n.\mathrm{primeFactors}$, `exactPatternSet n T` equals the set of
$m \in \mathcal{S}$ whose set of bad primes in $P_n$ is exactly $T$. -/
theorem mem_exactPatternSet_iff_filter_eq {n : ℕ} {T : Finset ℕ} (hT : T ⊆ n.primeFactors)
    {m : ℤ} :
    m ∈ exactPatternSet n T ↔ m ∈ squarefreeIntSet ∧
      (by classical exact n.primeFactors.filter (fun p ↦ m ∈ badLocalSet p)) = T := by
  classical
  rw [mem_exactPatternSet_iff]; refine and_congr_right fun _ ↦ ?_
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_sdiff]
  exact ⟨fun ⟨h1, h2⟩ p ↦ ⟨fun ⟨hpn, hmp⟩ ↦ by_contra fun hpT ↦ h2 p ⟨hpn, hpT⟩ hmp,
      fun hpT ↦ ⟨hT hpT, h1 p hpT⟩⟩,
    fun heq ↦ ⟨fun p hpT ↦ ((heq p).mpr hpT).2, fun p ⟨hpn, hpT⟩ hmp ↦ hpT ((heq p).mp ⟨hpn, hmp⟩)⟩⟩

/-- For $n \ge 2$, $\mathcal{M}_n = \mathcal{G}_n \cap \mathcal{I}_n$. -/
theorem alphaMonogenicParamSet_eq_goodLocalSet_inter_pureIrredSet {n : ℕ} (hn : 2 ≤ n) :
    alphaMonogenicParamSet n = goodLocalSet n ∩ pureIrredSet n := by
  ext m; simp only [Set.mem_inter_iff, mem_goodLocalSet_iff, mem_squarefreeIntSet_iff,
    mem_pureIrredSet_iff]
  refine ⟨fun ⟨hm0, hirr, _, _, _, α, hα, hmono⟩ ↦ ?_, fun ⟨⟨⟨hm0, hsqf⟩, hgood⟩, _, hirr⟩ ↦ ?_⟩
  · obtain ⟨hsqf, hzmod⟩ := (isAlphaMonogenic_iff_squarefree_and_zmod hα).mp hmono
    refine ⟨⟨⟨hm0, hsqf⟩, fun p hp ↦ ?_⟩, hm0, hirr⟩
    have hp' := Nat.prime_of_mem_primeFactors hp
    rw [mem_badLocalSet_iff hp'.ne_zero]; exact hzmod p hp' (Nat.dvd_of_mem_primeFactors hp)
  · obtain ⟨K, _, _, α, hα⟩ := exists_pureGenerator_of_irreducible hn hirr
    refine ⟨hm0, hirr, K, inferInstance, inferInstance, α, hα,
      (isAlphaMonogenic_iff_squarefree_and_zmod hα).mpr ⟨hsqf, fun p hp hpn ↦ ?_⟩⟩
    simpa [mem_badLocalSet_iff hp.ne_zero] using
      hgood p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩)

/-- Arithmetic-progression slice $\mathcal{M}_n(q, a) = \{m \equiv a \pmod q\} \cap \mathcal{M}_n$.
-/
def apAlphaMonogenicSet (n q : ℕ) (a : ℤ) : Set ℤ :=
  {m : ℤ | m ≡ a [ZMOD q]} ∩ alphaMonogenicParamSet n

/-- Definitional unfolding of `apAlphaMonogenicSet`. -/
theorem apAlphaMonogenicSet_def (n q : ℕ) (a : ℤ) :
    apAlphaMonogenicSet n q a = {m : ℤ | m ≡ a [ZMOD q]} ∩ alphaMonogenicParamSet n := rfl

/-- Membership characterization of `apAlphaMonogenicSet`. -/
@[simp, grind =] theorem mem_apAlphaMonogenicSet_iff {n q : ℕ} {a m : ℤ} :
    m ∈ apAlphaMonogenicSet n q a ↔ m ≡ a [ZMOD q] ∧ m ∈ alphaMonogenicParamSet n := Iff.rfl

/-- Local $p$-adic density factor $\lambda_p(q, a)$ in an arithmetic progression modulo $q$. -/
noncomputable def lambdaAP (p q : ℕ) (a : ℤ) : ℝ :=
  if ¬ p ∣ q then (p : ℝ) / ((p : ℝ) + 1)
  else if ¬ p ^ 2 ∣ q then ((p : ℝ) - 1) / (p : ℝ)
  else if (a : ZMod (p ^ 2)) ∈ frobeniusFixedZMod p then 0 else 1

/-- Definitional unfolding of `lambdaAP`. -/
theorem lambdaAP_def (p q : ℕ) (a : ℤ) :
    lambdaAP p q a = if ¬ p ∣ q then (p : ℝ) / ((p : ℝ) + 1)
      else if ¬ p ^ 2 ∣ q then ((p : ℝ) - 1) / (p : ℝ)
      else if (a : ZMod (p ^ 2)) ∈ frobeniusFixedZMod p then 0 else 1 := rfl

/-- Evaluation of `lambdaAP` when $p \nmid q$. -/
theorem lambdaAP_of_not_dvd {p q : ℕ} (a : ℤ) (h : ¬ p ∣ q) :
    lambdaAP p q a = (p : ℝ) / ((p : ℝ) + 1) := by rw [lambdaAP_def, ite_eq_left h]

/-- Evaluation of `lambdaAP` when $p \mid q$ and $p^2 \nmid q$. -/
theorem lambdaAP_of_dvd_of_not_sq_dvd {p q : ℕ} (a : ℤ) (h1 : p ∣ q) (h2 : ¬ p ^ 2 ∣ q) :
    lambdaAP p q a = ((p : ℝ) - 1) / (p : ℝ) := by
  rw [lambdaAP_def, ite_eq_right (not_not.mpr h1), ite_eq_left h2]

/-- Evaluation of `lambdaAP` when $p^2 \mid q$. -/
theorem lambdaAP_of_sq_dvd {p q : ℕ} (a : ℤ) (h2 : p ^ 2 ∣ q) :
    lambdaAP p q a = if (a : ZMod (p ^ 2)) ∈ frobeniusFixedZMod p then 0 else 1 := by
  rw [lambdaAP_def, ite_eq_right (not_not.mpr (dvd_trans (dvd_pow_self p two_ne_zero) h2)),
    ite_eq_right (not_not.mpr h2)]

/-- Squarefree integers in a fixed residue class $a \pmod p$ ($\mathcal{S}_a$). -/
def sfModSquarefreeSet (p : ℕ) (a : ZMod p) : Set ℤ :=
  {m ∈ squarefreeIntSet | (m : ZMod p) = a}

/-- Definitional unfolding of `sfModSquarefreeSet`. -/
theorem sfModSquarefreeSet_def (p : ℕ) (a : ZMod p) :
    sfModSquarefreeSet p a = {m ∈ squarefreeIntSet | (m : ZMod p) = a} := rfl

/-- Membership characterization of `sfModSquarefreeSet`. -/
@[simp, grind =] theorem mem_sfModSquarefreeSet_iff {p : ℕ} {a : ZMod p} {m : ℤ} :
    m ∈ sfModSquarefreeSet p a ↔ m ∈ squarefreeIntSet ∧ (m : ZMod p) = a := Iff.rfl

end Definitions

/-! ### Section 2: Finite CRT and Inclusion–Exclusion Counting Engine -/

section CountingEngine

/-- Finite Chinese remainder theorem over a `Finset` of pairwise coprime moduli `m i ≥ 1`. -/
theorem exists_crt_finset {ι : Type*} (s : Finset ι) (m : ι → ℕ) (hm : ∀ i ∈ s, 1 ≤ m i)
    (hcop : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (m i) (m j)) (x : ∀ i, ZMod (m i)) :
    ∃ a : ℤ, (∀ i ∈ s, (a : ZMod (m i)) = x i) ∧
      ∀ k : ℤ, (∀ i ∈ s, (k : ZMod (m i)) = x i) ↔
        (k : ZMod (∏ i ∈ s, m i)) = (a : ZMod (∏ i ∈ s, m i)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨0, fun _ hi ↦ by simp at hi, fun k ↦ ?_⟩
    have hs : Subsingleton (ZMod (∏ i ∈ (∅ : Finset ι), m i)) := by
      rw [Finset.prod_empty]; infer_instance
    exact ⟨fun _ ↦ hs.elim _ _, fun _ _ hi ↦ by simp at hi⟩
  | @insert i s his ih =>
    have hm_s : ∀ j ∈ s, 1 ≤ m j := fun j hj ↦ hm j (Finset.mem_insert_of_mem hj)
    obtain ⟨a₀, ha₀_res, ha₀_iff⟩ :=
      ih hm_s (hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert i s)))
    obtain ⟨a, hai, has, ha_iff⟩ := exists_crt_int (hm i (Finset.mem_insert_self i s))
      (Nat.succ_le_of_lt (Finset.prod_pos hm_s)) (Nat.coprime_prod_right_iff.mpr fun j hj ↦
        hcop (Finset.mem_coe.mpr (Finset.mem_insert_self i s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) (fun heq ↦ his (heq ▸ hj)))
      (x i) (a₀ : ZMod (∏ j ∈ s, m j))
    refine ⟨a, fun j hj ↦ (Finset.mem_insert.mp hj).elim (· ▸ hai) fun hjs ↦ ?_,
      fun k ↦ by rw [Finset.forall_mem_insert, ha₀_iff k, ha_iff k, Finset.prod_insert his]⟩
    exact ((ZMod.intCast_eq_intCast_iff a a₀ (m j)).mpr (Int.modEq_iff_dvd.mpr
      (dvd_trans (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem m hjs))
        (Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff a a₀ _).mp has))))).trans
      (ha₀_res j hjs)

/-- Scaling law for `sfDensityCoeff` when multiplying `q` by a prime `p ∣ q`. -/
theorem sfDensityCoeff_mul_prime_of_dvd {q p : ℕ} (hq : 1 ≤ q) (hp : p.Prime) (hpq : p ∣ q) :
    sfDensityCoeff (q * p) = sfDensityCoeff q / (p : ℝ) := by
  rw [sfDensityCoeff_def, sfDensityCoeff_def, show (q * p).primeFactors = q.primeFactors by
    rw [Nat.primeFactors_mul (by omega) hp.ne_zero, hp.primeFactors]
    exact Finset.union_eq_left.mpr
      (Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨hp, hpq, by omega⟩)),
    Nat.cast_mul]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpi : Real.pi ^ 2 ≠ 0 := by positivity [Real.pi_pos]
  field_simp [hq0, hp0, hpi]

private def badAPSet (q : ℕ) (a : ℤ) (P : Finset ℕ) : Set ℤ :=
  {m : ℤ | m ≡ a [ZMOD q] ∧ Squarefree m} ∩ ⋂ p ∈ P, badLocalSet p

private def mixedAPSet (q : ℕ) (a : ℤ) (T V : Finset ℕ) : Set ℤ :=
  {m : ℤ | m ≡ a [ZMOD q] ∧ Squarefree m} ∩ (⋂ p ∈ T, badLocalSet p) ∩
    ⋂ p ∈ V, (badLocalSet p)ᶜ

private lemma modEq_dvd_of_modEq {m n : ℕ} (h : m ∣ n) {x y : ℤ} (hxy : x ≡ y [ZMOD n]) :
    x ≡ y [ZMOD m] :=
  Int.modEq_iff_dvd.mpr (dvd_trans (Int.natCast_dvd_natCast.mpr h) (Int.modEq_iff_dvd.mp hxy))

private lemma intCast_zmod_eq_of_modEq_dvd {m n : ℕ} (h : m ∣ n) {x y : ℤ}
    (hxy : x ≡ y [ZMOD n]) : (x : ZMod m) = (y : ZMod m) :=
  (ZMod.intCast_eq_intCast_iff x y m).mpr (modEq_dvd_of_modEq h hxy)

private lemma modEq_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) {x y : ℤ}
    (hm : x ≡ y [ZMOD m]) (hn : x ≡ y [ZMOD n]) : x ≡ y [ZMOD (m * n)] := by
  rw [Int.modEq_iff_dvd]
  exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)).mul_dvd
    (Int.modEq_iff_dvd.mp hm) (Int.modEq_iff_dvd.mp hn)

private lemma gcd_eq_one_of_prime_not_dvd {x : ℤ} {N : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ N → ¬ (p : ℤ) ∣ x) : Int.gcd x N = 1 :=
  (Nat.coprime_iff_gcd_eq_one.mp (Nat.coprime_of_dvd fun p hp hpx hpN ↦
    h p hp hpN (Int.natCast_dvd.mpr hpx)) : x.natAbs.gcd N = 1)

private lemma not_dvd_of_modEq_dvd_of_gcd {x r : ℤ} {D Q p : ℕ} (hp : p.Prime)
    (hpD : p ∣ D) (hDQ : D ∣ Q) (hxr : x ≡ r [ZMOD D]) (hgcd : Int.gcd r Q = 1) :
    ¬ (p : ℤ) ∣ x := fun hpx ↦ by
  have hpgcd : p ∣ Int.gcd r Q := Int.dvd_gcd ((dvd_sub_right hpx).mp
    (dvd_trans (Int.natCast_dvd_natCast.mpr hpD) (Int.modEq_iff_dvd.mp hxr.symm)))
    (Int.natCast_dvd_natCast.mpr (hpD.trans hDQ))
  rw [hgcd] at hpgcd; exact hp.not_dvd_one hpgcd

private lemma dvd_mul_pow_iff_of_prime_ne {ℓ p Q : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime)
    (hℓp : ℓ ≠ p) (k : ℕ) :
    (ℓ ∣ Q * p ^ k ↔ ℓ ∣ Q) ∧ (ℓ ^ 2 ∣ Q * p ^ k ↔ ℓ ^ 2 ∣ Q) :=
  ⟨⟨fun h ↦ (((Nat.coprime_primes hℓ hp).mpr hℓp).pow_right k).dvd_of_dvd_mul_right h,
      (dvd_mul_of_dvd_left · _)⟩,
   ⟨fun h ↦ ((((Nat.coprime_primes hℓ hp).mpr hℓp).pow_left 2).pow_right k).dvd_of_dvd_mul_right h,
      (dvd_mul_of_dvd_left · _)⟩⟩

private lemma exists_crt_decomposition_badAPSet (q : ℕ) (hq : 1 ≤ q) (a : ℤ)
    (ha : Int.gcd a q = 1) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∃ (Q : ℕ) (_ : 1 ≤ Q) (_ : q ∣ Q)
      (_ : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ P → (ℓ ∣ Q ↔ ℓ ∣ q) ∧ (ℓ ^ 2 ∣ Q ↔ ℓ ^ 2 ∣ q))
      (S : Finset ℤ),
      (∀ r ∈ S, Int.gcd r Q = 1) ∧ (∀ r ∈ S, r ≡ a [ZMOD q]) ∧
      ((S : Set ℤ).Pairwise fun r₁ r₂ ↦ ¬ r₁ ≡ r₂ [ZMOD Q]) ∧
      badAPSet q a P = (⋃ r ∈ S, {m : ℤ | m ≡ r [ZMOD Q] ∧ Squarefree m}) ∧
      (S.card : ℝ) * sfDensityCoeff Q = sfDensityCoeff q * ∏ p ∈ P, (1 - lambdaAP p q a) := by
  classical
  induction P using Finset.induction with
  | empty =>
    exact ⟨q, hq, dvd_rfl, fun _ _ _ ↦ ⟨Iff.rfl, Iff.rfl⟩, {a},
      fun r hr ↦ (Finset.mem_singleton.mp hr) ▸ ha, fun r hr ↦ by rw [Finset.mem_singleton.mp hr],
      by simp, by ext m; simp [badAPSet], by simp⟩
  | @insert p P hpP ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    obtain ⟨Q, hQ1, hqQ, hfac, S, hgcd_S, hmod_S, hpair_S, heq_S, hdens_S⟩ :=
      ih fun ℓ hℓ ↦ hP ℓ (Finset.mem_insert_of_mem hℓ)
    have hbad_ins : badAPSet q a (insert p P) = badAPSet q a P ∩ badLocalSet p := by
      ext m; simp [badAPSet]; tauto
    obtain ⟨hpdvd_eq, hp2dvd_eq⟩ := hfac p hp hpP
    have hfac_k : ∀ k ℓ : ℕ, ℓ.Prime → ℓ ∉ insert p P →
        (ℓ ∣ Q * p ^ k ↔ ℓ ∣ q) ∧ (ℓ ^ 2 ∣ Q * p ^ k ↔ ℓ ^ 2 ∣ q) := fun k ℓ hℓ hℓins ↦
      have hd := dvd_mul_pow_iff_of_prime_ne (Q := Q) hℓ hp
        (fun h ↦ hℓins (h ▸ Finset.mem_insert_self p P)) k
      have hf := hfac ℓ hℓ fun h ↦ hℓins (Finset.mem_insert_of_mem h)
      ⟨hd.1.trans hf.1, hd.2.trans hf.2⟩
    by_cases hp2q : p ^ 2 ∣ q
    · have hm_a : ∀ r ∈ S, ∀ m : ℤ, m ≡ r [ZMOD Q] →
          (m : ZMod (p ^ 2)) = (a : ZMod (p ^ 2)) := fun r hr m hm ↦
        (intCast_zmod_eq_of_modEq_dvd (hp2dvd_eq.mpr hp2q) hm).trans
          (intCast_zmod_eq_of_modEq_dvd hp2q (hmod_S r hr))
      by_cases ha_fixed : (a : ZMod (p ^ 2)) ∈ frobeniusFixedZMod p
      · refine ⟨Q, hQ1, hqQ, fun ℓ hℓ h ↦ hfac ℓ hℓ (fun h' ↦ h (Finset.mem_insert_of_mem h')),
          S, hgcd_S, hmod_S, hpair_S, ?_, by rw [Finset.prod_insert hpP, lambdaAP_of_sq_dvd a hp2q,
            ite_eq_left ha_fixed, sub_zero, one_mul, hdens_S]⟩
        rw [hbad_ins, heq_S]; ext m
        simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        exact ⟨(·.1), fun ⟨r, hr, hmr, hsq⟩ ↦ ⟨⟨r, hr, hmr, hsq⟩, by
          rw [badLocalSet_def, Set.mem_ofPred_eq, hm_a r hr m hmr]; exact ha_fixed⟩⟩
      · refine ⟨Q, hQ1, hqQ, fun ℓ hℓ h ↦ hfac ℓ hℓ (fun h' ↦ h (Finset.mem_insert_of_mem h')),
          ∅, by simp, by simp, by simp, ?_, by rw [Finset.prod_insert hpP,
            lambdaAP_of_sq_dvd a hp2q, ite_eq_right ha_fixed, sub_self]; simp⟩
        rw [hbad_ins, heq_S]; ext m
        simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop,
          Finset.notMem_empty, false_and, exists_false, iff_false, not_and]
        rintro ⟨r, hr, hmr, _⟩ hbad
        rw [badLocalSet_def, Set.mem_ofPred_eq, hm_a r hr m hmr] at hbad; exact ha_fixed hbad
    · by_cases hpq : p ∣ q
      · obtain ⟨Q₀, hQ₀⟩ := hpdvd_eq.mpr hpq; obtain ⟨q₀, hq₀⟩ := hpq
        have hQ₀' : Q = Q₀ * p := hQ₀.trans (mul_comm _ _)
        have hq₀' : q = q₀ * p := hq₀.trans (mul_comm _ _)
        have hQ₀1 : 1 ≤ Q₀ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hQ₀; omega
        have hcop : Nat.Coprime Q₀ p := (hp.coprime_iff_not_dvd.mpr fun ⟨t, ht⟩ ↦
          hp2q (hp2dvd_eq.mp ⟨t, by rw [hQ₀, ht]; ring⟩)).symm
        have hQmul : Q * p = Q₀ * p ^ 2 := by rw [hQ₀']; ring
        have hex := existsUnique_lift_frobenius_prime_pow hp (by omega : 1 ≤ 2) (a : ZMod p)
        let u_p := hex.choose; have hu := hex.choose_spec
        let hc := fun r : ZMod Q₀ ↦
          exists_crt_int hQ₀1 (Nat.succ_le_of_lt (pow_pos hp.pos 2)) (hcop.pow_right 2) r u_p
        let lift2 : ℤ → ℤ := fun r ↦ (hc (r : ZMod Q₀)).choose
        have hl2 := fun r : ℤ ↦ (hc (r : ZMod Q₀)).choose_spec
        have hcast_p : ∀ k : ℤ, (ZMod.cast (k : ZMod (p ^ 2)) : ZMod p) = (k : ZMod p) :=
          fun k ↦ by rw [← ZMod.castHom_apply (h := dvd_pow_self p two_ne_zero), map_intCast]
        have hl2_p : ∀ r : ℤ, ((lift2 r : ℤ) : ZMod p) = (a : ZMod p) := fun r ↦ by
          rw [← hcast_p, (hl2 r).2.1, hu.1.1]
        have hpair2 : ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ ≠ r₂ → ¬ lift2 r₁ ≡ lift2 r₂ [ZMOD (Q * p : ℕ)] :=
          fun r₁ hr₁ r₂ hr₂ hne hmod ↦ hpair_S hr₁ hr₂ hne (hQ₀' ▸ modEq_mul_of_coprime hcop
            (by have h1 := modEq_dvd_of_modEq (dvd_mul_right Q₀ (p ^ 2)) (hQmul ▸ hmod)
                rwa [← ZMod.intCast_eq_intCast_iff, (hl2 r₁).1, (hl2 r₂).1,
                  ZMod.intCast_eq_intCast_iff] at h1)
            ((modEq_dvd_of_modEq ⟨q₀, hq₀⟩ (hmod_S r₁ hr₁)).trans
              (modEq_dvd_of_modEq ⟨q₀, hq₀⟩ (hmod_S r₂ hr₂)).symm))
        have hq₀Q₀ : q₀ ∣ Q₀ := by
          obtain ⟨t, ht⟩ := hqQ; rw [hq₀', hQ₀'] at ht
          exact ⟨t, mul_right_cancel₀ hp.ne_zero (by linear_combination ht)⟩
        refine ⟨Q * p, Nat.mul_pos hQ1 hp.pos, dvd_mul_of_dvd_left hqQ p, by simpa using hfac_k 1,
          S.image lift2, fun r' hr' ↦ ?_, fun r' hr' ↦ ?_, fun r₁ hr₁ r₂ hr₂ hne hmod ↦ ?_, ?_, ?_⟩
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
          refine gcd_eq_one_of_prime_not_dvd fun ℓ hℓ hℓQp hpl ↦ ?_
          rw [hQmul] at hℓQp; rcases hℓ.dvd_mul.mp hℓQp with hℓQ₀ | hℓp2
          · exact not_dvd_of_modEq_dvd_of_gcd hℓ hℓQ₀ ⟨p, hQ₀'⟩
              ((ZMod.intCast_eq_intCast_iff _ _ _).mp (hl2 r).1) (hgcd_S r hr) hpl
          · rw [((Nat.dvd_prime hp).mp (hℓ.dvd_of_dvd_pow hℓp2)).resolve_left hℓ.ne_one] at hpl
            have hpgcd : p ∣ Int.gcd a q := Int.dvd_gcd ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp
              (by rw [← hl2_p r, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hpl))
              (Int.natCast_dvd_natCast.mpr ⟨q₀, hq₀⟩)
            rw [ha] at hpgcd; exact hp.not_dvd_one hpgcd
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
          exact hq₀' ▸ modEq_mul_of_coprime (hp.coprime_iff_not_dvd.mpr fun ⟨t, ht⟩ ↦ hp2q
            ⟨t, by rw [hq₀, ht]; ring⟩).symm ((modEq_dvd_of_modEq hq₀Q₀
              ((ZMod.intCast_eq_intCast_iff _ _ _).mp (hl2 r).1)).trans
              (modEq_dvd_of_modEq ⟨p, hq₀'⟩ (hmod_S r hr)))
            ((ZMod.intCast_eq_intCast_iff _ _ _).mp (hl2_p r))
        · obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hr₁
          obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hr₂
          exact hpair2 u₁ hu₁ u₂ hu₂ (fun heq ↦ hne (congrArg lift2 heq)) hmod
        · rw [hbad_ins, heq_S]; ext m
          simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop,
            Finset.mem_image]
          refine ⟨fun ⟨⟨r, hr, hmr, hsq⟩, hbad⟩ ↦ ⟨lift2 r, ⟨r, hr, rfl⟩, ?_, hsq⟩,
            fun ⟨_, ⟨r, hr, rfl⟩, hm_lift, hsq⟩ ↦ ?_⟩
          · rw [hQmul, ← ZMod.intCast_eq_intCast_iff]
            exact (hl2 r).2.2 m |>.mp ⟨intCast_zmod_eq_of_modEq_dvd ⟨p, hQ₀'⟩ hmr,
              hu.2 (m : ZMod (p ^ 2)) ⟨(hcast_p m).trans ((intCast_zmod_eq_of_modEq_dvd ⟨Q₀, hQ₀⟩
                hmr).trans (intCast_zmod_eq_of_modEq_dvd ⟨q₀, hq₀⟩ (hmod_S r hr))),
                (mem_badLocalSet_iff hp.ne_zero).mp hbad⟩⟩
          · rw [hQmul, ← ZMod.intCast_eq_intCast_iff] at hm_lift
            obtain ⟨hm_Q₀, hm_up⟩ := (hl2 r).2.2 m |>.mpr hm_lift
            exact ⟨⟨r, hr, hQ₀' ▸ modEq_mul_of_coprime hcop ((ZMod.intCast_eq_intCast_iff _ _ _).mp
              hm_Q₀) (by rw [← ZMod.intCast_eq_intCast_iff, ← hcast_p m, hm_up, hu.1.1]
                         exact (intCast_zmod_eq_of_modEq_dvd ⟨q₀, hq₀⟩ (hmod_S r hr)).symm),
              hsq⟩, by rw [mem_badLocalSet_iff hp.ne_zero, hm_up]; exact hu.1.2⟩
        · have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          rw [Finset.card_image_of_injOn (fun r₁ hr₁ r₂ hr₂ heq ↦ by_contra fun hne ↦
              hpair2 r₁ hr₁ r₂ hr₂ hne (by rw [heq])), sfDensityCoeff_mul_prime_of_dvd hQ1 hp
              (hpdvd_eq.mpr ⟨q₀, hq₀⟩), Finset.prod_insert hpP, lambdaAP_of_dvd_of_not_sq_dvd a
              ⟨q₀, hq₀⟩ hp2q, show (S.card : ℝ) * (sfDensityCoeff Q / (p : ℝ)) =
                ((S.card : ℝ) * sfDensityCoeff Q) / (p : ℝ) by ring, hdens_S]
          field_simp [hp_ne]; ring
      · have hnpQ : ¬ p ∣ Q := fun h ↦ hpq (hpdvd_eq.mp h)
        have hcop2 : Nat.Coprime Q (p ^ 2) := (hp.coprime_iff_not_dvd.mpr hnpQ).symm.pow_right 2
        let T_p : Finset (ZMod (p ^ 2)) := (frobeniusFixedZMod p).erase 0
        let hc3 := fun r u ↦
          exists_crt_int hQ1 (Nat.succ_le_of_lt (pow_pos hp.pos 2)) hcop2 (r : ZMod Q) u
        let lift3 : ℤ × ZMod (p ^ 2) → ℤ := fun ⟨r, u⟩ ↦ (hc3 r u).choose
        have hl3 := fun r u ↦ (hc3 r u).choose_spec
        have hpair3 : ∀ r₁ ∈ S, ∀ u₁ : ZMod (p ^ 2), ∀ r₂ ∈ S, ∀ u₂ : ZMod (p ^ 2),
            (r₁, u₁) ≠ (r₂, u₂) → ¬ lift3 (r₁, u₁) ≡ lift3 (r₂, u₂) [ZMOD (Q * p ^ 2 : ℕ)] :=
          fun r₁ hr₁ u₁ r₂ hr₂ u₂ hne hmod ↦ hne (Prod.ext
            (by_contra fun hne_r ↦ hpair_S hr₁ hr₂ hne_r (by
              have h1 := modEq_dvd_of_modEq (dvd_mul_right Q (p ^ 2)) hmod
              rwa [← ZMod.intCast_eq_intCast_iff, (hl3 r₁ u₁).1, (hl3 r₂ u₂).1,
                ZMod.intCast_eq_intCast_iff] at h1))
            (by have h1 := modEq_dvd_of_modEq (dvd_mul_left (p ^ 2) Q) hmod
                rwa [← ZMod.intCast_eq_intCast_iff, (hl3 r₁ u₁).2.1, (hl3 r₂ u₂).2.1] at h1))
        refine ⟨Q * p ^ 2, Nat.mul_pos hQ1 (pow_pos hp.pos 2), dvd_mul_of_dvd_left hqQ (p ^ 2),
          hfac_k 2, (S ×ˢ T_p).image lift3, fun r' hr' ↦ ?_, fun r' hr' ↦ ?_,
          fun r₁ hr₁ r₂ hr₂ hne hmod ↦ ?_, ?_, ?_⟩
        · obtain ⟨⟨r, u⟩, hru, rfl⟩ := Finset.mem_image.mp hr'
          obtain ⟨hr, hu⟩ := Finset.mem_product.mp hru
          refine gcd_eq_one_of_prime_not_dvd fun ℓ hℓ hℓQp2 hpl ↦ ?_
          rcases hℓ.dvd_mul.mp hℓQp2 with hℓQ | hℓp2
          · exact not_dvd_of_modEq_dvd_of_gcd hℓ hℓQ dvd_rfl
              ((ZMod.intCast_eq_intCast_iff _ _ _).mp (hl3 r u).1) (hgcd_S r hr) hpl
          · rw [((Nat.dvd_prime hp).mp (hℓ.dvd_of_dvd_pow hℓp2)).resolve_left hℓ.ne_one] at hpl
            have hcu : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) u = 0 := by
              rw [← (hl3 r u).2.1, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hpl
            have : Fact p.Prime := ⟨hp⟩
            exact (hcu ▸ (isUnit_of_mem_erase_zero_frobeniusFixedZMod hp hu).map _).ne_zero rfl
        · obtain ⟨⟨r, u⟩, hru, rfl⟩ := Finset.mem_image.mp hr'
          exact (modEq_dvd_of_modEq hqQ ((ZMod.intCast_eq_intCast_iff _ _ _).mp
            (hl3 r u).1)).trans (hmod_S r (Finset.mem_product.mp hru).1)
        · obtain ⟨⟨r₁', u₁⟩, h₁, rfl⟩ := Finset.mem_image.mp hr₁
          obtain ⟨⟨r₂', u₂⟩, h₂, rfl⟩ := Finset.mem_image.mp hr₂
          exact hpair3 r₁' (Finset.mem_product.mp h₁).1 u₁ r₂' (Finset.mem_product.mp h₂).1 u₂
            (fun heq ↦ hne (congrArg lift3 heq)) hmod
        · rw [hbad_ins, heq_S]; ext m
          simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop,
            Finset.mem_image, Finset.mem_product]
          refine ⟨fun ⟨⟨r, hr, hmr, hsq⟩, hbad⟩ ↦ ⟨lift3 (r, (m : ZMod (p ^ 2))),
            ⟨⟨r, (m : ZMod (p ^ 2))⟩, ⟨hr, Finset.mem_erase.mpr ⟨fun hz ↦ by
              rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_pow, sq] at hz
              exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (hsq (p : ℤ) hz),
              (mem_frobeniusFixedZMod_iff hp.ne_zero).mpr
                ((mem_badLocalSet_iff hp.ne_zero).mp hbad)⟩⟩, rfl⟩,
            by rw [← ZMod.intCast_eq_intCast_iff]
               exact (hl3 r (m : ZMod (p ^ 2))).2.2 m |>.mp
                 ⟨(ZMod.intCast_eq_intCast_iff _ _ _).mpr hmr, rfl⟩, hsq⟩,
            fun ⟨_, ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩, hm_lift, hsq⟩ ↦ ?_⟩
          rw [← ZMod.intCast_eq_intCast_iff] at hm_lift
          obtain ⟨hm_Q, hm_u⟩ := (hl3 r u).2.2 m |>.mpr hm_lift
          exact ⟨⟨r, hr, (ZMod.intCast_eq_intCast_iff _ _ _).mp hm_Q, hsq⟩,
            by rw [badLocalSet_def, Set.mem_ofPred_eq, hm_u]; exact (Finset.mem_erase.mp hu).2⟩
        · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          have hsub : (p : ℝ) - 1 ≠ 0 := by linarith
          have hadd : (p : ℝ) + 1 ≠ 0 := by linarith
          rw [Finset.card_image_of_injOn (by
              rintro ⟨r₁, u₁⟩ h₁ ⟨r₂, u₂⟩ h₂ heq
              simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h₁ h₂
              exact by_contra fun hne ↦ hpair3 r₁ h₁.1 u₁ r₂ h₂.1 u₂ hne (by rw [heq])),
            Finset.card_product, Nat.cast_mul, card_erase_zero_frobeniusFixedZMod hp,
            Nat.cast_sub hp.one_le, Nat.cast_one, sfDensityCoeff_mul_prime_sq hQ1 hp hnpQ,
            Finset.prod_insert hpP, lambdaAP_of_not_dvd a hpq, show (p : ℝ) ^ 2 - 1 =
              ((p : ℝ) - 1) * ((p : ℝ) + 1) by ring, show (S.card : ℝ) * ((p : ℝ) - 1) *
              (1 / (((p : ℝ) - 1) * ((p : ℝ) + 1)) * sfDensityCoeff Q) = ((S.card : ℝ) *
              sfDensityCoeff Q) * (((p : ℝ) - 1) / (((p : ℝ) - 1) * ((p : ℝ) + 1))) by ring,
            hdens_S]
          field_simp [hsub, hadd]; ring

private lemma count_badAPSet_sub_isBigO_gen {cnt : Set ℤ → ℝ → ℕ} (k : ℝ)
    (hunion : ∀ (s : Finset ℤ) (f : ℤ → Set ℤ),
      (s : Set ℤ).PairwiseDisjoint f → ∀ X, cnt (⋃ r ∈ s, f r) X = ∑ r ∈ s, cnt (f r) X)
    (hbase : ∀ {Q : ℕ} (_ : 1 ≤ Q) {r : ℤ} (_ : Int.gcd r Q = 1),
      (fun X : ℝ ↦ (cnt {m : ℤ | m ≡ r [ZMOD Q] ∧ Squarefree m} X : ℝ) -
        k * sfDensityCoeff Q * X) =O[atTop] fun X : ℝ ↦ X ^ (1 / 2 : ℝ))
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (ha : Int.gcd a q = 1) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (fun X : ℝ ↦ (cnt (badAPSet q a P) X : ℝ) -
        k * (sfDensityCoeff q * ∏ p ∈ P, (1 - lambdaAP p q a)) * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  obtain ⟨Q, hQ1, _, _, S, hgcd_S, _, hpair_S, heq_S, hdens_S⟩ :=
    exists_crt_decomposition_badAPSet q hq a ha P hP
  refine (IsBigO.sum (s := S) fun r hr ↦ hbase hQ1 (hgcd_S r hr)).congr' ?_ EventuallyEq.rfl
  filter_upwards with X
  let f : ℤ → Set ℤ := fun r ↦ {m : ℤ | m ≡ r [ZMOD Q] ∧ Squarefree m}
  have hdisj : (S : Set ℤ).PairwiseDisjoint f := fun r₁ hr₁ r₂ hr₂ hne ↦
    Set.disjoint_left.mpr fun m hm₁ hm₂ ↦ hpair_S hr₁ hr₂ hne (hm₁.1.symm.trans hm₂.1)
  rw [Finset.sum_apply, heq_S, hunion S f hdisj X, Nat.cast_sum, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul,
    show (S.card : ℝ) * (k * sfDensityCoeff Q * X) = k * ((S.card : ℝ) * sfDensityCoeff Q) * X
      by ring, hdens_S]

private lemma card_filter_inter_sdiff_eq_sum_powerset (I : Finset ℤ) (A : Set ℤ)
    (B : ℕ → Set ℤ) (V : Finset ℕ) [DecidablePred (· ∈ A)] [∀ p, DecidablePred (· ∈ B p)] :
    ((I.filter fun m ↦ m ∈ A ∧ ∀ p ∈ V, m ∉ B p).card : ℝ) =
      ∑ J ∈ V.powerset, (-1 : ℝ) ^ J.card *
        ((I.filter fun m ↦ m ∈ A ∧ ∀ p ∈ J, m ∈ B p).card : ℝ) := by
  have hcast : ∀ {P : Prop} [Decidable P],
      ((if P then (1 : ℕ) else 0 : ℕ) : ℝ) = if P then (1 : ℝ) else 0 :=
    fun {_} _ ↦ by split_ifs <;> simp
  simp only [Finset.card_filter, Nat.cast_sum]; simp_rw [hcast]
  rw [Finset.sum_congr rfl (fun m _ ↦ show (if m ∈ A ∧ ∀ p ∈ V, m ∉ B p then (1 : ℝ) else 0) =
      ∑ J ∈ V.powerset, (-1 : ℝ) ^ J.card * (if m ∈ A ∧ ∀ p ∈ J, m ∈ B p then (1 : ℝ) else 0)
    from by
      by_cases hmA : m ∈ A
      · have h0 : (if m ∈ A ∧ ∀ p ∈ V, m ∉ B p then (1 : ℝ) else 0) =
            ∏ p ∈ V, ((1 : ℝ) - if m ∈ B p then 1 else 0) := by
          by_cases hmV : ∀ p ∈ V, m ∉ B p
          · rw [ite_eq_left ⟨hmA, hmV⟩, Finset.prod_eq_one fun p hp ↦ by
              rw [ite_eq_right (hmV p hp), sub_zero]]
          · push Not at hmV; obtain ⟨p₀, hp₀, hmB⟩ := hmV
            rw [ite_eq_right (fun h ↦ h.2 p₀ hp₀ hmB),
              Finset.prod_eq_zero hp₀ (by rw [ite_eq_left hmB, sub_self])]
        rw [h0, Finset.prod_sub]; refine Finset.sum_congr rfl fun J _ ↦ ?_
        simp only [Finset.prod_const_one]; split_ifs with hAJ
        · rw [Finset.prod_eq_one fun p hp ↦ ite_eq_left (hAJ.2 p hp)]; ring
        · simp only [not_and, not_forall] at hAJ; obtain ⟨p₀, hp₀, hmB⟩ := hAJ hmA
          rw [Finset.prod_eq_zero hp₀ (ite_eq_right (by simpa using hmB))]; ring
      · simp [hmA]), Finset.sum_comm]
  exact Finset.sum_congr rfl fun J _ ↦ by rw [Finset.mul_sum]

private lemma count_inter_compl_eq_sum_powerset_gen {cnt : Set ℤ → ℝ → ℕ} (A : Set ℤ)
    (B : ℕ → Set ℤ) (V : Finset ℕ) (X : ℝ) (I : Finset ℤ)
    (hcount : ∀ (Q : Set ℤ) [DecidablePred (· ∈ Q)], cnt Q X = (I.filter fun m ↦ m ∈ Q).card) :
    (cnt (A ∩ ⋂ p ∈ V, (B p)ᶜ) X : ℝ) =
      ∑ J ∈ V.powerset, (-1 : ℝ) ^ J.card * (cnt (A ∩ ⋂ p ∈ J, B p) X : ℝ) := by
  classical
  rw [hcount (A ∩ ⋂ p ∈ V, (B p)ᶜ), show (I.filter fun m ↦ m ∈ A ∩ ⋂ p ∈ V, (B p)ᶜ) =
      I.filter fun m ↦ m ∈ A ∧ ∀ p ∈ V, m ∉ B p by ext m; simp,
    card_filter_inter_sdiff_eq_sum_powerset]
  exact Finset.sum_congr rfl fun J _ ↦ by
    rw [hcount (A ∩ ⋂ p ∈ J, B p), show (I.filter fun m ↦ m ∈ A ∩ ⋂ p ∈ J, B p) =
      I.filter fun m ↦ m ∈ A ∧ ∀ p ∈ J, m ∈ B p by ext m; simp]

private lemma twoSidedCount_inter_compl_eq_sum_powerset (A : Set ℤ) (B : ℕ → Set ℤ)
    (V : Finset ℕ) (X : ℝ) :
    (twoSidedCount (A ∩ ⋂ p ∈ V, (B p)ᶜ) X : ℝ) =
      ∑ J ∈ V.powerset, (-1 : ℝ) ^ J.card * (twoSidedCount (A ∩ ⋂ p ∈ J, B p) X : ℝ) :=
  count_inter_compl_eq_sum_powerset_gen A B V X ((Finset.Icc (-⌊X⌋) ⌊X⌋).filter (· ≠ 0))
    fun Q _ ↦ by rw [twoSidedCount_eq_finset_card]; congr 1; ext m; simp [and_comm, and_left_comm]

private lemma oneSidedCount_inter_compl_eq_sum_powerset (A : Set ℤ) (B : ℕ → Set ℤ)
    (V : Finset ℕ) (X : ℝ) :
    (oneSidedCount (A ∩ ⋂ p ∈ V, (B p)ᶜ) X : ℝ) =
      ∑ J ∈ V.powerset, (-1 : ℝ) ^ J.card * (oneSidedCount (A ∩ ⋂ p ∈ J, B p) X : ℝ) :=
  count_inter_compl_eq_sum_powerset_gen A B V X ((Finset.Icc 1 ⌊X⌋₊).image (Nat.cast : ℕ → ℤ))
    fun Q _ ↦ by
      rw [oneSidedCount_eq_finset_card, Finset.filter_image,
        Finset.card_image_of_injective _ (Nat.cast_injective (R := ℤ))]

private lemma count_mixedAPSet_sub_isBigO_gen {cnt : Set ℤ → ℝ → ℕ} (k : ℝ)
    (hcompl : ∀ (A : Set ℤ) (B : ℕ → Set ℤ) (V : Finset ℕ) (X : ℝ),
      (cnt (A ∩ ⋂ p ∈ V, (B p)ᶜ) X : ℝ) =
        ∑ J ∈ V.powerset, (-1 : ℝ) ^ J.card * (cnt (A ∩ ⋂ p ∈ J, B p) X : ℝ))
    (hbad : ∀ {q : ℕ} (_ : 1 ≤ q) {a : ℤ} (_ : Int.gcd a q = 1) (P : Finset ℕ)
      (_ : ∀ p ∈ P, p.Prime),
      (fun X : ℝ ↦ (cnt (badAPSet q a P) X : ℝ) -
        k * (sfDensityCoeff q * ∏ p ∈ P, (1 - lambdaAP p q a)) * X) =O[atTop]
        fun X : ℝ ↦ X ^ (1 / 2 : ℝ))
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (ha : Int.gcd a q = 1) {T V : Finset ℕ} (hTV : Disjoint T V)
    (hT : ∀ p ∈ T, p.Prime) (hV : ∀ p ∈ V, p.Prime) :
    (fun X : ℝ ↦ (cnt (mixedAPSet q a T V) X : ℝ) -
        k * (sfDensityCoeff q * (∏ p ∈ T, (1 - lambdaAP p q a)) *
          ∏ p ∈ V, lambdaAP p q a) * X) =O[atTop] fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  refine (IsBigO.sum (s := V.powerset) fun J hJ ↦ (hbad hq ha (T ∪ J) fun p hp ↦
    (Finset.mem_union.mp hp).elim (hT p) (fun hpJ ↦ hV p (Finset.mem_powerset.mp hJ hpJ))
    ).const_mul_left ((-1 : ℝ) ^ J.card)).congr' ?_ EventuallyEq.rfl
  filter_upwards with X
  rw [Finset.sum_apply, show mixedAPSet q a T V = badAPSet q a T ∩ ⋂ p ∈ V, (badLocalSet p)ᶜ
      from rfl, hcompl (badAPSet q a T) badLocalSet V X]
  simp_rw [show ∀ J : Finset ℕ, badAPSet q a T ∩ ⋂ p ∈ J, badLocalSet p = badAPSet q a (T ∪ J)
    from fun J ↦ by ext m; simp [badAPSet, Finset.mem_union, or_imp, forall_and, and_assoc],
    mul_sub, Finset.sum_sub_distrib]
  congr 1
  have hpow : ∑ J ∈ V.powerset, (-1 : ℝ) ^ J.card *
      (sfDensityCoeff q * ∏ p ∈ T ∪ J, (1 - lambdaAP p q a)) =
      sfDensityCoeff q * (∏ p ∈ T, (1 - lambdaAP p q a)) * ∏ p ∈ V, lambdaAP p q a := by
    calc ∑ J ∈ V.powerset, (-1 : ℝ) ^ J.card *
          (sfDensityCoeff q * ∏ p ∈ T ∪ J, (1 - lambdaAP p q a))
        = ∑ J ∈ V.powerset, (sfDensityCoeff q * ∏ p ∈ T, (1 - lambdaAP p q a)) *
            ∏ p ∈ J, (lambdaAP p q a - 1) := Finset.sum_congr rfl fun J hJ ↦ by
          rw [Finset.prod_union (hTV.mono_right (Finset.mem_powerset.mp hJ)),
            show (-1 : ℝ) ^ J.card * (sfDensityCoeff q * ((∏ p ∈ T, (1 - lambdaAP p q a)) *
              ∏ p ∈ J, (1 - lambdaAP p q a))) =
              (sfDensityCoeff q * ∏ p ∈ T, (1 - lambdaAP p q a)) *
                ((-1 : ℝ) ^ J.card * ∏ p ∈ J, (1 - lambdaAP p q a)) by ring, ← Finset.prod_neg]
          congr 1; exact Finset.prod_congr rfl fun p _ ↦ by ring
      _ = (sfDensityCoeff q * ∏ p ∈ T, (1 - lambdaAP p q a)) *
            ∏ p ∈ V, (1 + (lambdaAP p q a - 1)) := by rw [← Finset.mul_sum, Finset.prod_one_add]
      _ = sfDensityCoeff q * (∏ p ∈ T, (1 - lambdaAP p q a)) * ∏ p ∈ V, lambdaAP p q a := by
          congr 1; exact Finset.prod_congr rfl fun p _ ↦ by ring
  rw [← hpow, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun J _ ↦ by ring

private lemma twoSidedCount_mixedAPSet_sub_isBigO {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (ha : Int.gcd a q = 1) {T V : Finset ℕ} (hTV : Disjoint T V)
    (hT : ∀ p ∈ T, p.Prime) (hV : ∀ p ∈ V, p.Prime) :
    (fun X : ℝ ↦ (twoSidedCount (mixedAPSet q a T V) X : ℝ) -
        2 * (sfDensityCoeff q * (∏ p ∈ T, (1 - lambdaAP p q a)) *
          ∏ p ∈ V, lambdaAP p q a) * X) =O[atTop] fun X : ℝ ↦ X ^ (1 / 2 : ℝ) :=
  count_mixedAPSet_sub_isBigO_gen 2 twoSidedCount_inter_compl_eq_sum_powerset
    (count_badAPSet_sub_isBigO_gen 2 twoSidedCount_biUnion_finset
      fun hQ _ hgcd ↦ twoSidedCount_squarefree_modEq_sub_isBigO hQ hgcd) hq ha hTV hT hV

private lemma oneSidedCount_mixedAPSet_sub_isBigO {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (ha : Int.gcd a q = 1) {T V : Finset ℕ} (hTV : Disjoint T V)
    (hT : ∀ p ∈ T, p.Prime) (hV : ∀ p ∈ V, p.Prime) :
    (fun X : ℝ ↦ (oneSidedCount (mixedAPSet q a T V) X : ℝ) - (sfDensityCoeff q *
        (∏ p ∈ T, (1 - lambdaAP p q a)) * ∏ p ∈ V, lambdaAP p q a) * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  have hbase1 : ∀ {Q : ℕ} (_ : 1 ≤ Q) {r : ℤ} (_ : Int.gcd r Q = 1),
      (fun X : ℝ ↦ (oneSidedCount {m : ℤ | m ≡ r [ZMOD Q] ∧ Squarefree m} X : ℝ) -
        1 * sfDensityCoeff Q * X) =O[atTop] fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := fun {_} hQ {_} hgcd ↦
    by simpa only [one_mul] using oneSidedCount_squarefree_modEq_sub_isBigO hQ hgcd
  simpa only [one_mul] using count_mixedAPSet_sub_isBigO_gen 1
    oneSidedCount_inter_compl_eq_sum_powerset
    (count_badAPSet_sub_isBigO_gen 1 oneSidedCount_biUnion_finset hbase1) hq ha hTV hT hV

private lemma one_sub_lambdaAP_one {p : ℕ} (hp : p.Prime) :
    1 - lambdaAP p 1 0 = 1 / ((p : ℝ) + 1) := by
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  rw [lambdaAP_of_not_dvd 0 hp.not_dvd_one]; field_simp [hp1]; ring

private lemma lambdaAP_one {p : ℕ} (hp : p.Prime) :
    lambdaAP p 1 0 = (p : ℝ) / ((p : ℝ) + 1) := lambdaAP_of_not_dvd 0 hp.not_dvd_one

private lemma badPatternSet_eq_mixedAPSet (P : Finset ℕ) : badPatternSet P = mixedAPSet 1 0 P ∅ :=
  by ext m; simp [badPatternSet_def, mixedAPSet, squarefreeIntSet_eq, Int.modEq_one]

private lemma goodLocalSet_eq_mixedAPSet (n : ℕ) : goodLocalSet n =
    mixedAPSet 1 0 ∅ n.primeFactors := by
  ext m; simp [goodLocalSet_def, mixedAPSet, squarefreeIntSet_eq, Int.modEq_one]

private lemma exactPatternSet_eq_mixedAPSet (n : ℕ) (T : Finset ℕ) : exactPatternSet n T =
    mixedAPSet 1 0 T (n.primeFactors \ T) := by
  ext m; simp [exactPatternSet_def, mixedAPSet, squarefreeIntSet_eq, Int.modEq_one]

end CountingEngine

/-! ### Section 3: Global Density and Interval Counts -/

section GlobalDensity

private lemma isBigO_inter_pureIrred {cnt : Set ℤ → ℝ → ℕ} {A : Set ℤ} {c : ℝ} {n : ℕ}
    (hA : (fun X : ℝ ↦ (cnt A X : ℝ) - c * X) =O[atTop] fun X : ℝ ↦ X ^ (1 / 2 : ℝ))
    (hirr : (fun X : ℝ ↦ (cnt A X : ℝ) - (cnt (A ∩ pureIrredSet n) X : ℝ)) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ)) :
    (fun X : ℝ ↦ (cnt (A ∩ pureIrredSet n) X : ℝ) - c * X) =O[atTop] fun X : ℝ ↦ X ^ (1 / 2 : ℝ) :=
  (hA.add hirr.neg_left).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl

private lemma six_div_pi_sq_ne_zero : (6 / Real.pi ^ 2 : ℝ) ≠ 0 := by positivity [Real.pi_pos]

/-- Quantitative $O_P(X^{1/2})$ two-sided count asymptotic for `badPatternSet P`. -/
theorem twoSidedCount_badPatternSet_sub_isBigO {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (fun X : ℝ ↦ (twoSidedCount (badPatternSet P) X : ℝ) -
        2 * ((6 / Real.pi ^ 2) * ∏ p ∈ P, (1 / ((p : ℝ) + 1))) * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  simpa [badPatternSet_eq_mixedAPSet, sfDensityCoeff_one,
    Finset.prod_congr rfl fun p hp ↦ one_sub_lambdaAP_one (hP p hp)] using
    twoSidedCount_mixedAPSet_sub_isBigO (q := 1) le_rfl (a := 0) (by simp)
      (T := P) (V := ∅) (Finset.disjoint_empty_right P) hP (fun _ hp ↦ by simp at hp)

/-- Quantitative $O_P(X^{1/2})$ one-sided count asymptotic for `badPatternSet P`. -/
theorem oneSidedCount_badPatternSet_sub_isBigO {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (fun X : ℝ ↦ (oneSidedCount (badPatternSet P) X : ℝ) -
        ((6 / Real.pi ^ 2) * ∏ p ∈ P, (1 / ((p : ℝ) + 1))) * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  simpa [badPatternSet_eq_mixedAPSet, sfDensityCoeff_one,
    Finset.prod_congr rfl fun p hp ↦ one_sub_lambdaAP_one (hP p hp)] using
    oneSidedCount_mixedAPSet_sub_isBigO (q := 1) le_rfl (a := 0) (by simp)
      (T := P) (V := ∅) (Finset.disjoint_empty_right P) hP (fun _ hp ↦ by simp at hp)

/-- Two-sided natural density of `badPatternSet P`. -/
theorem hasTwoSidedDensity_badPatternSet {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    HasTwoSidedDensity (badPatternSet P) ((6 / Real.pi ^ 2) * ∏ p ∈ P, (1 / ((p : ℝ) + 1))) :=
  hasTwoSidedDensity_of_isBigO_rpow_half (twoSidedCount_badPatternSet_sub_isBigO hP)

/-- One-sided natural density of `badPatternSet P`. -/
theorem hasOneSidedDensity_badPatternSet {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    HasOneSidedDensity (badPatternSet P) ((6 / Real.pi ^ 2) * ∏ p ∈ P, (1 / ((p : ℝ) + 1))) :=
  hasOneSidedDensity_of_isBigO_rpow_half (oneSidedCount_badPatternSet_sub_isBigO hP)

/-- Quantitative $O_n(X^{1/2})$ two-sided count asymptotic for `goodLocalSet n`. -/
theorem twoSidedCount_goodLocalSet_sub_isBigO (n : ℕ) :
    (fun X : ℝ ↦ (twoSidedCount (goodLocalSet n) X : ℝ) - 2 * deltaN n * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  have hV : ∀ p ∈ n.primeFactors, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
  simpa [goodLocalSet_eq_mixedAPSet, deltaN_def, sfDensityCoeff_one,
    Finset.prod_congr rfl fun p hp ↦ lambdaAP_one (hV p hp)] using
    twoSidedCount_mixedAPSet_sub_isBigO (q := 1) le_rfl (a := 0) (by simp)
      (T := ∅) (V := n.primeFactors) (Finset.disjoint_empty_left _) (fun _ hp ↦ by simp at hp) hV

/-- Quantitative $O_n(X^{1/2})$ one-sided count asymptotic for `goodLocalSet n`. -/
theorem oneSidedCount_goodLocalSet_sub_isBigO (n : ℕ) :
    (fun X : ℝ ↦ (oneSidedCount (goodLocalSet n) X : ℝ) - deltaN n * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  have hV : ∀ p ∈ n.primeFactors, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
  simpa [goodLocalSet_eq_mixedAPSet, deltaN_def, sfDensityCoeff_one,
    Finset.prod_congr rfl fun p hp ↦ lambdaAP_one (hV p hp)] using
    oneSidedCount_mixedAPSet_sub_isBigO (q := 1) le_rfl (a := 0) (by simp)
      (T := ∅) (V := n.primeFactors) (Finset.disjoint_empty_left _) (fun _ hp ↦ by simp at hp) hV

/-- Two-sided natural density `deltaN n` of `goodLocalSet n`. -/
theorem hasTwoSidedDensity_goodLocalSet (n : ℕ) : HasTwoSidedDensity (goodLocalSet n) (deltaN n) :=
  hasTwoSidedDensity_of_isBigO_rpow_half (twoSidedCount_goodLocalSet_sub_isBigO n)

/-- One-sided natural density `deltaN n` of `goodLocalSet n`. -/
theorem hasOneSidedDensity_goodLocalSet (n : ℕ) : HasOneSidedDensity (goodLocalSet n) (deltaN n) :=
  hasOneSidedDensity_of_isBigO_rpow_half (oneSidedCount_goodLocalSet_sub_isBigO n)

/-- Quantitative $O_n(X^{1/2})$ two-sided parameter counting asymptotic for $\mathcal{M}_n$. -/
theorem twoSidedCount_alphaMonogenicParamSet_sub_isBigO {n : ℕ} (hn : 2 ≤ n) :
    (fun X : ℝ ↦ (twoSidedCount (alphaMonogenicParamSet n) X : ℝ) - 2 * deltaN n * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) :=
  (alphaMonogenicParamSet_eq_goodLocalSet_inter_pureIrredSet hn).symm ▸ isBigO_inter_pureIrred
    (twoSidedCount_goodLocalSet_sub_isBigO n) (twoSidedCount_inter_pureIrredSet_sub_isBigO hn _)

/-- Quantitative $O_n(X^{1/2})$ one-sided parameter counting asymptotic for $\mathcal{M}_n$. -/
theorem oneSidedCount_alphaMonogenicParamSet_sub_isBigO {n : ℕ} (hn : 2 ≤ n) :
    (fun X : ℝ ↦ (oneSidedCount (alphaMonogenicParamSet n) X : ℝ) - deltaN n * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) :=
  (alphaMonogenicParamSet_eq_goodLocalSet_inter_pureIrredSet hn).symm ▸ isBigO_inter_pureIrred
    (oneSidedCount_goodLocalSet_sub_isBigO n) (oneSidedCount_inter_pureIrredSet_sub_isBigO hn _)

/-- Global two-sided natural density `deltaN n` of `alphaMonogenicParamSet n` for $n \ge 2$. -/
theorem hasTwoSidedDensity_alphaMonogenicParamSet {n : ℕ} (hn : 2 ≤ n) :
    HasTwoSidedDensity (alphaMonogenicParamSet n) (deltaN n) :=
  hasTwoSidedDensity_of_isBigO_rpow_half (twoSidedCount_alphaMonogenicParamSet_sub_isBigO hn)

/-- Global one-sided natural density `deltaN n` of `alphaMonogenicParamSet n` for $n \ge 2$. -/
theorem hasOneSidedDensity_alphaMonogenicParamSet {n : ℕ} (hn : 2 ≤ n) :
    HasOneSidedDensity (alphaMonogenicParamSet n) (deltaN n) :=
  hasOneSidedDensity_of_isBigO_rpow_half (oneSidedCount_alphaMonogenicParamSet_sub_isBigO hn)

/-- Relative one-sided density of `alphaMonogenicParamSet n` inside `squarefreeIntSet`. -/
theorem hasRelOneSidedDensity_alphaMonogenicParamSet_squarefreeIntSet {n : ℕ} (hn : 2 ≤ n) :
    HasRelOneSidedDensity (alphaMonogenicParamSet n) squarefreeIntSet
      (∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) := by
  simpa [deltaN_def, mul_div_cancel_left₀ _ six_div_pi_sq_ne_zero] using
    hasRelOneSidedDensity_of_hasOneSidedDensity (hasOneSidedDensity_alphaMonogenicParamSet hn)
      hasOneSidedDensity_squarefreeIntSet six_div_pi_sq_ne_zero

/-- Relative two-sided density of `alphaMonogenicParamSet n` inside `squarefreeIntSet`. -/
theorem hasRelTwoSidedDensity_alphaMonogenicParamSet_squarefreeIntSet {n : ℕ} (hn : 2 ≤ n) :
    HasRelTwoSidedDensity (alphaMonogenicParamSet n) squarefreeIntSet
      (∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) := by
  simpa [deltaN_def, mul_div_cancel_left₀ _ six_div_pi_sq_ne_zero] using
    hasRelTwoSidedDensity_of_hasTwoSidedDensity (hasTwoSidedDensity_alphaMonogenicParamSet hn)
      hasTwoSidedDensity_squarefreeIntSet six_div_pi_sq_ne_zero

end GlobalDensity

/-! ### Section 4: Degree-Specific Densities and Monotonicity -/

section DegreeSpecific

/-- Degree-2 density $\delta_2 = 4 / \pi^2$. -/
theorem deltaN_two : deltaN 2 = 4 / Real.pi ^ 2 := by
  rw [deltaN_def, Nat.prime_two.primeFactors, Finset.prod_singleton]; norm_num; ring

/-- Degree-3 density $\delta_3 = 9 / (2 \pi^2)$. -/
theorem deltaN_three : deltaN 3 = 9 / (2 * Real.pi ^ 2) := by
  rw [deltaN_def, Nat.prime_three.primeFactors, Finset.prod_singleton]; norm_num; ring

/-- Degree-4 density $\delta_4 = 4 / \pi^2$. -/
theorem deltaN_four : deltaN 4 = 4 / Real.pi ^ 2 := by
  rw [deltaN_def, show (4 : ℕ).primeFactors = {2} by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.primeFactors_prime_pow two_ne_zero Nat.prime_two],
    Finset.prod_singleton]; norm_num; ring

/-- Degree-5 density $\delta_5 = 5 / \pi^2$. -/
theorem deltaN_five : deltaN 5 = 5 / Real.pi ^ 2 := by
  rw [deltaN_def, (by norm_num : Nat.Prime 5).primeFactors, Finset.prod_singleton]; norm_num

/-- Degree-6 density $\delta_6 = 3 / \pi^2$. -/
theorem deltaN_six : deltaN 6 = 3 / Real.pi ^ 2 := by
  rw [deltaN_def, show (6 : ℕ).primeFactors = {2, 3} by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.Coprime.primeFactors_mul (by decide),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]; rfl,
    Finset.prod_pair (by decide)]; norm_num; ring

/-- Monotonicity of `deltaN` under divisibility: if $n_2 \ne 0$ and $n_1 \mid n_2$, then
$\delta_{n_2} \le \delta_{n_1}$. -/
theorem deltaN_antitone_of_dvd {n₁ n₂ : ℕ} (hn₂ : n₂ ≠ 0) (hdvd : n₁ ∣ n₂) :
    deltaN n₂ ≤ deltaN n₁ := by
  rw [deltaN_def, deltaN_def, ← Finset.prod_sdiff (Nat.primeFactors_mono hdvd hn₂)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ by
    positivity) (Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun _ _ ↦ div_le_one_of_le₀
      (by linarith) (by positivity))) (by positivity)

private lemma mem_alphaMonogenicParamSet_of_equiv {n : ℕ} (hn : 2 ≤ n) {m : ℤ} {P : Prop}
    (hP : P → Squarefree m) (heq : ∀ {K : Type} [Field K] [NumberField K] {α : 𝓞 K},
      IsPureGenerator n m α → (IsAlphaMonogenic α ↔ P)) :
    m ∈ alphaMonogenicParamSet n ↔
      P ∧ Irreducible (Polynomial.X ^ n - Polynomial.C (m : ℚ)) := by
  refine ⟨fun ⟨_, hirr, _, _, _, α, hα, hmono⟩ ↦ ⟨(heq hα).mp hmono, hirr⟩, fun ⟨hp, hirr⟩ ↦ ?_⟩
  obtain ⟨K, _, _, α, hα⟩ := exists_pureGenerator_of_irreducible hn hirr
  exact ⟨(hP hp).ne_zero, hirr, K, inferInstance, inferInstance, α, hα, (heq hα).mpr hp⟩

/-- Explicit degree-2 membership criterion for `alphaMonogenicParamSet 2`. -/
theorem mem_alphaMonogenicParamSet_two_iff {m : ℤ} :
    m ∈ alphaMonogenicParamSet 2 ↔
      Squarefree m ∧ (m : ZMod 4) ≠ 1 ∧ Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) := by
  simpa [and_assoc] using mem_alphaMonogenicParamSet_of_equiv (n := 2) (by decide) (·.1)
    isAlphaMonogenic_two_iff

/-- Explicit degree-3 membership criterion for `alphaMonogenicParamSet 3`. -/
theorem mem_alphaMonogenicParamSet_three_iff {m : ℤ} :
    m ∈ alphaMonogenicParamSet 3 ↔ Squarefree m ∧ (m : ZMod 9) ≠ 1 ∧ (m : ZMod 9) ≠ -1 ∧
      Irreducible (Polynomial.X ^ 3 - Polynomial.C (m : ℚ)) := by
  simpa [and_assoc] using mem_alphaMonogenicParamSet_of_equiv (n := 3) (by decide) (·.1)
    isAlphaMonogenic_three_iff

/-- Explicit degree-4 membership criterion for `alphaMonogenicParamSet 4`. -/
theorem mem_alphaMonogenicParamSet_four_iff {m : ℤ} :
    m ∈ alphaMonogenicParamSet 4 ↔
      Squarefree m ∧ (m : ZMod 4) ≠ 1 ∧ Irreducible (Polynomial.X ^ 4 - Polynomial.C (m : ℚ)) := by
  simpa [and_assoc] using mem_alphaMonogenicParamSet_of_equiv (n := 4) (by decide) (·.1)
    isAlphaMonogenic_four_iff

/-- Explicit degree-5 membership criterion for `alphaMonogenicParamSet 5`. -/
theorem mem_alphaMonogenicParamSet_five_iff {m : ℤ} :
    m ∈ alphaMonogenicParamSet 5 ↔ Squarefree m ∧ (m : ZMod 25) ≠ 1 ∧ (m : ZMod 25) ≠ 7 ∧
      (m : ZMod 25) ≠ 18 ∧ (m : ZMod 25) ≠ 24 ∧
      Irreducible (Polynomial.X ^ 5 - Polynomial.C (m : ℚ)) := by
  simpa [and_assoc] using mem_alphaMonogenicParamSet_of_equiv (n := 5) (by decide) (·.1)
    isAlphaMonogenic_five_iff

/-- Explicit degree-6 membership criterion for `alphaMonogenicParamSet 6`. -/
theorem mem_alphaMonogenicParamSet_six_iff {m : ℤ} :
    m ∈ alphaMonogenicParamSet 6 ↔ Squarefree m ∧ (m : ZMod 4) ≠ 1 ∧ (m : ZMod 9) ≠ 1 ∧
      (m : ZMod 9) ≠ -1 ∧ Irreducible (Polynomial.X ^ 6 - Polynomial.C (m : ℚ)) := by
  simpa [and_assoc] using mem_alphaMonogenicParamSet_of_equiv (n := 6) (by decide) (·.1)
    isAlphaMonogenic_six_iff

end DegreeSpecific

/-! ### Section 5: Density in Arithmetic Progressions -/

section ArithmeticProgressions

/-- Scaling relation `(q : ℝ) * sfDensityCoeff q = (6 / π²) * ∏ ℓ ∈ q.primeFactors, (1 - ℓ^(-2))⁻¹`
for `1 ≤ q`. -/
theorem mul_sfDensityCoeff_eq {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) * sfDensityCoeff q =
      (6 / Real.pi ^ 2) * ∏ ℓ ∈ q.primeFactors, (1 - (ℓ : ℝ) ^ (-2 : ℤ))⁻¹ := by
  rw [sfDensityCoeff_def]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : Real.pi ^ 2 ≠ 0 := by positivity [Real.pi_pos]
  field_simp [hq0, hpi]

private lemma abs_card_Icc_mod_eq_sub_div_le_local (D r : ℕ) {X : ℝ} (hX : 1 ≤ X)
    (hD : 1 ≤ D) (hr : r < D) :
    |(((Finset.Icc 1 ⌊X⌋₊).filter fun k : ℕ ↦ k % D = r).card : ℝ) - X / (D : ℝ)| ≤ 2 := by
  let N := ⌊X⌋₊; let r' : ℕ := if r = 0 then D else r
  have hr'_le : 1 ≤ r' ∧ r' ≤ D := by dsimp only [r']; split_ifs <;> omega
  have hhi : ((Finset.Icc 1 N).filter fun k : ℕ ↦ k % D = r).card ≤ N / D + 1 :=
    (Finset.card_le_card (t := (Finset.range (N / D + 1)).image (fun t ↦ D * t + r)) fun k hk ↦
      by simp only [Finset.mem_filter, Finset.mem_Icc] at hk
         exact Finset.mem_image.mpr ⟨k / D, Finset.mem_range.mpr (Nat.lt_succ_of_le
           (Nat.div_le_div_right hk.1.2)), by have := Nat.div_add_mod k D; rwa [hk.2] at this⟩
      ).trans (Finset.card_image_le.trans (by simp))
  have hlo : N / D ≤ ((Finset.Icc 1 N).filter fun k : ℕ ↦ k % D = r).card := by
    have hcard := Finset.card_le_card (s := (Finset.range (N / D)).image (fun t ↦ D * t + r'))
      (t := (Finset.Icc 1 N).filter fun k : ℕ ↦ k % D = r) fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩; rw [Finset.mem_range] at ht
        have h1 : D * (t + 1) ≤ D * (N / D) := Nat.mul_le_mul_left D ht
        have h2 : D * (N / D) ≤ N := Nat.mul_div_le N D
        have h3 : D * t + r' ≤ D * (t + 1) := by rw [Nat.mul_add, mul_one]; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
        dsimp only [r']; split_ifs with hr0 <;> simp [hr0, Nat.mod_eq_of_lt hr]
    rwa [Finset.card_image_of_injective _ (fun _ _ h ↦
      mul_left_cancel₀ (by omega : D ≠ 0) (add_right_cancel h)), Finset.card_range] at hcard
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hfl_le : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hdiv_le : ((N / D : ℕ) : ℝ) ≤ (N : ℝ) / (D : ℝ) := by
    rw [le_div_iff₀ hDpos]; exact_mod_cast Nat.div_mul_le_self N D
  have hlt : N < (N / D + 1) * D := by linarith [Nat.lt_div_mul_add (a := N) hD]
  have hlt' : (N : ℝ) < (((N / D : ℕ) : ℝ) + 1) * (D : ℝ) := by exact_mod_cast hlt
  have hdiv_gt : (N : ℝ) / (D : ℝ) - 1 < ((N / D : ℕ) : ℝ) := by
    linarith [(div_lt_iff₀ hDpos).mpr hlt']
  have hXdiff : X / (D : ℝ) - (N : ℝ) / (D : ℝ) < 1 := by
    rw [← sub_div, div_lt_one hDpos]
    linarith [Nat.lt_floor_add_one X, show (1 : ℝ) ≤ (D : ℝ) by exact_mod_cast hD]
  have hXle : (N : ℝ) / (D : ℝ) ≤ X / (D : ℝ) := div_le_div_of_nonneg_right hfl_le hDpos.le
  rw [abs_le]; constructor <;> linarith [show ((N / D : ℕ) : ℝ) ≤
    (((Finset.Icc 1 N).filter fun k : ℕ ↦ k % D = r).card : ℝ) from by exact_mod_cast hlo,
    show (((Finset.Icc 1 N).filter fun k : ℕ ↦ k % D = r).card : ℝ) ≤
    ((N / D : ℕ) : ℝ) + 1 from by exact_mod_cast hhi]

/-- One-sided interval count error bound for an arithmetic progression `m ≡ a [ZMOD q]`. -/
theorem oneSidedCount_modEq_sub_isBigO {q : ℕ} (hq : 1 ≤ q) (a : ℤ) :
    (fun X : ℝ ↦ (oneSidedCount {m : ℤ | m ≡ a [ZMOD q]} X : ℝ) - (1 / (q : ℝ)) * X) =O[atTop]
      fun _ : ℝ ↦ (1 : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  let r : ℕ := (a : ZMod q).val; have hr : r < q := ZMod.val_lt _
  refine IsBigO.of_bound 2 (eventually_ge_atTop (1 : ℝ) |>.mono fun X hX ↦ ?_)
  have hfilt : ((Finset.Icc 1 ⌊X⌋₊).filter fun k : ℕ ↦ (k : ℤ) ∈ {m : ℤ | m ≡ a [ZMOD q]}) =
      (Finset.Icc 1 ⌊X⌋₊).filter fun k : ℕ ↦ k % q = r := by
    ext k; simp only [Finset.mem_filter, Set.mem_ofPred_eq]; refine and_congr_right fun _ ↦ ?_
    have hr_eq : ((r : ℤ) : ZMod q) = (a : ZMod q) := by
      rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val (a : ZMod q)
    rw [← ZMod.intCast_eq_intCast_iff, ← hr_eq, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hr]
  rw [oneSidedCount_eq_finset_card, hfilt, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one,
    one_div_mul_eq_div]
  exact abs_card_Icc_mod_eq_sub_div_le_local q r hX hq hr

/-- Two-sided interval count error bound for an arithmetic progression `m ≡ a [ZMOD q]`. -/
theorem twoSidedCount_modEq_sub_isBigO {q : ℕ} (hq : 1 ≤ q) (a : ℤ) :
    (fun X : ℝ ↦ (twoSidedCount {m : ℤ | m ≡ a [ZMOD q]} X : ℝ) - (2 / (q : ℝ)) * X) =O[atTop]
      fun _ : ℝ ↦ (1 : ℝ) := by
  have hneg : {m : ℤ | -m ∈ {k : ℤ | k ≡ a [ZMOD q]}} = {m : ℤ | m ≡ -a [ZMOD q]} := by
    ext m; exact ⟨fun hm ↦ by simpa using hm.neg, fun hm ↦ by simpa using hm.neg⟩
  refine ((oneSidedCount_modEq_sub_isBigO hq a).add
    (oneSidedCount_modEq_sub_isBigO hq (-a))).congr' ?_ EventuallyEq.rfl
  filter_upwards with X; rw [twoSidedCount_eq_oneSidedCount_add, hneg, Nat.cast_add]; ring

private lemma one_isBigO_rpow_half :
    (fun _ : ℝ ↦ (1 : ℝ)) =O[atTop] fun X : ℝ ↦ X ^ (1 / 2 : ℝ) :=
  IsBigO.of_bound 1 (eventually_ge_atTop (1 : ℝ) |>.mono fun X hX ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.one_le_rpow hX (by norm_num))

/-- One-sided natural density `1 / q` of the arithmetic progression `m ≡ a [ZMOD q]`. -/
theorem hasOneSidedDensity_modEq {q : ℕ} (hq : 1 ≤ q) (a : ℤ) :
    HasOneSidedDensity {m : ℤ | m ≡ a [ZMOD q]} (1 / (q : ℝ)) :=
  hasOneSidedDensity_of_isBigO_rpow_half
    ((oneSidedCount_modEq_sub_isBigO hq a).trans one_isBigO_rpow_half)

/-- Two-sided natural density `1 / q` of the arithmetic progression `m ≡ a [ZMOD q]`. -/
theorem hasTwoSidedDensity_modEq {q : ℕ} (hq : 1 ≤ q) (a : ℤ) :
    HasTwoSidedDensity {m : ℤ | m ≡ a [ZMOD q]} (1 / (q : ℝ)) :=
  hasTwoSidedDensity_of_isBigO_rpow_half
    (((twoSidedCount_modEq_sub_isBigO hq a).trans one_isBigO_rpow_half).congr'
      (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl)

private lemma count_apAlphaMonogenicSet_sub_isBigO_gen {cnt : Set ℤ → ℝ → ℕ} (k : ℝ)
    (hmix : ∀ {q : ℕ} (_ : 1 ≤ q) {a : ℤ} (_ : Int.gcd a q = 1) {T V : Finset ℕ}
      (_ : Disjoint T V) (_ : ∀ p ∈ T, p.Prime) (_ : ∀ p ∈ V, p.Prime),
      (fun X : ℝ ↦ (cnt (mixedAPSet q a T V) X : ℝ) -
        k * (sfDensityCoeff q * (∏ p ∈ T, (1 - lambdaAP p q a)) *
          ∏ p ∈ V, lambdaAP p q a) * X) =O[atTop] fun X : ℝ ↦ X ^ (1 / 2 : ℝ))
    (hirr : ∀ {n : ℕ} (_ : 2 ≤ n) (A : Set ℤ),
      (fun X : ℝ ↦ (cnt A X : ℝ) - (cnt (A ∩ pureIrredSet n) X : ℝ)) =O[atTop]
        fun X : ℝ ↦ X ^ (1 / 2 : ℝ))
    {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q) {a : ℤ} (ha : Int.gcd a q = 1) :
    (fun X : ℝ ↦ (cnt (apAlphaMonogenicSet n q a) X : ℝ) -
        k * (sfDensityCoeff q * ∏ p ∈ n.primeFactors, lambdaAP p q a) * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  rw [show apAlphaMonogenicSet n q a = mixedAPSet q a ∅ n.primeFactors ∩ pureIrredSet n by
    rw [apAlphaMonogenicSet_def, alphaMonogenicParamSet_eq_goodLocalSet_inter_pureIrredSet hn]
    ext m; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mixedAPSet, mem_goodLocalSet_iff,
      mem_squarefreeIntSet_iff, Set.mem_iInter, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, mem_pureIrredSet_iff]; tauto]
  exact isBigO_inter_pureIrred ((hmix hq ha (T := ∅) (V := n.primeFactors)
    (Finset.disjoint_empty_left _) (fun _ hp ↦ by simp at hp)
    (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)).congr'
    (Eventually.of_forall fun _ ↦ by simp only [Finset.prod_empty, mul_one]) EventuallyEq.rfl)
    (hirr hn _)

/-- Quantitative $O_{n,q}(X^{1/2})$ two-sided count asymptotic for `apAlphaMonogenicSet n q a`. -/
theorem twoSidedCount_apAlphaMonogenicSet_sub_isBigO {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q)
    {a : ℤ} (ha : Int.gcd a q = 1) :
    (fun X : ℝ ↦ (twoSidedCount (apAlphaMonogenicSet n q a) X : ℝ) -
        2 * (sfDensityCoeff q * ∏ p ∈ n.primeFactors, lambdaAP p q a) * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) :=
  count_apAlphaMonogenicSet_sub_isBigO_gen 2 (fun {_} hq' {_} ha' {_ _} hTV hT hV ↦
    twoSidedCount_mixedAPSet_sub_isBigO hq' ha' hTV hT hV)
    (fun {_} ↦ twoSidedCount_inter_pureIrredSet_sub_isBigO) hn hq ha

/-- Quantitative $O_{n,q}(X^{1/2})$ one-sided count asymptotic for `apAlphaMonogenicSet n q a`. -/
theorem oneSidedCount_apAlphaMonogenicSet_sub_isBigO {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q)
    {a : ℤ} (ha : Int.gcd a q = 1) :
    (fun X : ℝ ↦ (oneSidedCount (apAlphaMonogenicSet n q a) X : ℝ) -
        (sfDensityCoeff q * ∏ p ∈ n.primeFactors, lambdaAP p q a) * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  simpa only [one_mul] using count_apAlphaMonogenicSet_sub_isBigO_gen 1
    (fun {_} hq' {_} ha' {_ _} hTV hT hV ↦ by
      simpa only [one_mul] using oneSidedCount_mixedAPSet_sub_isBigO hq' ha' hTV hT hV)
    (fun {_} ↦ oneSidedCount_inter_pureIrredSet_sub_isBigO) hn hq ha

/-- Two-sided density of `apAlphaMonogenicSet n q a` in a reduced progression modulo `q ≥ 1`. -/
theorem hasTwoSidedDensity_apAlphaMonogenicSet {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q) {a : ℤ}
    (ha : Int.gcd a q = 1) : HasTwoSidedDensity (apAlphaMonogenicSet n q a)
      (sfDensityCoeff q * ∏ p ∈ n.primeFactors, lambdaAP p q a) :=
  hasTwoSidedDensity_of_isBigO_rpow_half (twoSidedCount_apAlphaMonogenicSet_sub_isBigO hn hq ha)

/-- One-sided density of `apAlphaMonogenicSet n q a` in a reduced progression modulo `q ≥ 1`. -/
theorem hasOneSidedDensity_apAlphaMonogenicSet {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q) {a : ℤ}
    (ha : Int.gcd a q = 1) : HasOneSidedDensity (apAlphaMonogenicSet n q a)
      (sfDensityCoeff q * ∏ p ∈ n.primeFactors, lambdaAP p q a) :=
  hasOneSidedDensity_of_isBigO_rpow_half (oneSidedCount_apAlphaMonogenicSet_sub_isBigO hn hq ha)

/-- Relative two-sided density of `apAlphaMonogenicSet n q a` modulo `q` (`m ≡ a [ZMOD q]`). -/
theorem hasRelTwoSidedDensity_apAlphaMonogenicSet {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q) {a : ℤ}
    (ha : Int.gcd a q = 1) :
    HasRelTwoSidedDensity (apAlphaMonogenicSet n q a) {m : ℤ | m ≡ a [ZMOD q]}
      ((q : ℝ) * sfDensityCoeff q * ∏ p ∈ n.primeFactors, lambdaAP p q a) := by
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    hasRelTwoSidedDensity_of_hasTwoSidedDensity (hasTwoSidedDensity_apAlphaMonogenicSet hn hq ha)
      (hasTwoSidedDensity_modEq hq a) (by positivity : 1 / (q : ℝ) ≠ 0)

/-- Relative one-sided density of `apAlphaMonogenicSet n q a` modulo `q` (`m ≡ a [ZMOD q]`). -/
theorem hasRelOneSidedDensity_apAlphaMonogenicSet {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q) {a : ℤ}
    (ha : Int.gcd a q = 1) :
    HasRelOneSidedDensity (apAlphaMonogenicSet n q a) {m : ℤ | m ≡ a [ZMOD q]}
      ((q : ℝ) * sfDensityCoeff q * ∏ p ∈ n.primeFactors, lambdaAP p q a) := by
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    hasRelOneSidedDensity_of_hasOneSidedDensity (hasOneSidedDensity_apAlphaMonogenicSet hn hq ha)
      (hasOneSidedDensity_modEq hq a) (by positivity : 1 / (q : ℝ) ≠ 0)

private lemma sfDensityCoeff_four : sfDensityCoeff 4 = 2 / Real.pi ^ 2 := by
  rw [sfDensityCoeff_def, show (4 : ℕ).primeFactors = {2} by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.primeFactors_prime_pow two_ne_zero Nat.prime_two],
    Finset.prod_singleton, show ((2 : ℕ) : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num]; norm_num; ring

private lemma quartic_mod_four_three_coeff :
    sfDensityCoeff 4 * ∏ p ∈ (4 : ℕ).primeFactors, lambdaAP p 4 3 = 2 / Real.pi ^ 2 := by
  rw [show (4 : ℕ).primeFactors = {2} by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.primeFactors_prime_pow two_ne_zero Nat.prime_two],
    Finset.prod_singleton, show lambdaAP 2 4 3 = 1 by
      rw [lambdaAP_of_sq_dvd 3 (by decide : 2 ^ 2 ∣ 4), ite_eq_right]; decide,
    mul_one, sfDensityCoeff_four]

/-- Two-sided density $2/\pi^2$ for quartic $\alpha$-monogenic parameters $m \equiv 3 \pmod 4$. -/
theorem hasTwoSidedDensity_quartic_mod_four_three :
    HasTwoSidedDensity (apAlphaMonogenicSet 4 4 3) (2 / Real.pi ^ 2) := by
  simpa [quartic_mod_four_three_coeff] using
    hasTwoSidedDensity_apAlphaMonogenicSet (n := 4) (q := 4) (a := 3) (by decide) (by decide)
      (by decide)

/-- One-sided density $2/\pi^2$ for quartic $\alpha$-monogenic parameters $m \equiv 3 \pmod 4$. -/
theorem hasOneSidedDensity_quartic_mod_four_three :
    HasOneSidedDensity (apAlphaMonogenicSet 4 4 3) (2 / Real.pi ^ 2) := by
  simpa [quartic_mod_four_three_coeff] using
    hasOneSidedDensity_apAlphaMonogenicSet (n := 4) (q := 4) (a := 3) (by decide) (by decide)
      (by decide)

/-- On $m \equiv 3 \pmod 4$, the local condition at $p = 2$ is automatic, leaving only
square-freeness and irreducibility of $X^4 - m$. -/
theorem mem_apAlphaMonogenicSet_four_four_three_iff {m : ℤ} :
    m ∈ apAlphaMonogenicSet 4 4 3 ↔
      m ≡ 3 [ZMOD 4] ∧ Squarefree m ∧ Irreducible (Polynomial.X ^ 4 - Polynomial.C (m : ℚ)) := by
  rw [mem_apAlphaMonogenicSet_iff, mem_alphaMonogenicParamSet_four_iff]
  refine ⟨fun ⟨hm, hsq, _, hirr⟩ ↦ ⟨hm, hsq, hirr⟩, fun ⟨hm, hsq, hirr⟩ ↦ ⟨hm, hsq, ?_, hirr⟩⟩
  rw [(ZMod.intCast_eq_intCast_iff m 3 4).mpr hm]; decide

/-- Squarefree integers $m \equiv 3 \pmod 4$ have two-sided density $2 / \pi^2$. -/
theorem hasTwoSidedDensity_squarefree_mod_four_three :
    HasTwoSidedDensity {m : ℤ | m ≡ 3 [ZMOD 4] ∧ Squarefree m} (2 / Real.pi ^ 2) := by
  simpa [sfDensityCoeff_four] using
    hasTwoSidedDensity_squarefree_modEq (q := 4) (a := 3) (by decide) (by decide)

private lemma fullMod_pos (n : ℕ) : 1 ≤ ∏ p ∈ n.primeFactors, p ^ 2 :=
  Finset.prod_pos fun _ hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos 2

private lemma prod_lambdaAP_fullMod_eq_one {n : ℕ} {a : ℤ}
    (ha : ∀ p ∈ n.primeFactors, (a : ZMod (p ^ 2)) ∉ frobeniusFixedZMod p) :
    (∏ p ∈ n.primeFactors, lambdaAP p (∏ q ∈ n.primeFactors, q ^ 2) a) = 1 :=
  Finset.prod_eq_one fun p hp ↦ by
    rw [lambdaAP_of_sq_dvd a (Finset.dvd_prod_of_mem (fun q ↦ q ^ 2) hp), ite_eq_right (ha p hp)]

/-- A class $a \pmod M$ ($M = \prod_{p \mid n} p^2$) avoiding all Frobenius fixed points forces
$\alpha$-monogeneity for every squarefree $m \equiv a \pmod M$ with $X^n - m$ irreducible. -/
theorem forcing_alphaMonogenic_of_modEq {n : ℕ} (hn : 2 ≤ n) {a : ℤ}
    (ha : ∀ p ∈ n.primeFactors, (a : ZMod (p ^ 2)) ∉ frobeniusFixedZMod p)
    {m : ℤ} (hm_mod : m ≡ a [ZMOD ((∏ p ∈ n.primeFactors, p ^ 2 : ℕ) : ℤ)])
    (hsqf : Squarefree m)
    {K : Type*} [Field K] [NumberField K] {α : 𝓞 K} (hα : IsPureGenerator n m α) :
    IsAlphaMonogenic α := by
  rw [isAlphaMonogenic_iff_squarefree_and_zmod hα]
  refine ⟨hsqf, fun p hp hpn ↦ ?_⟩
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
  have hm_eq := intCast_zmod_eq_of_modEq_dvd (Finset.dvd_prod_of_mem (fun q ↦ q ^ 2) hmem) hm_mod
  intro heq; apply ha p hmem; rwa [mem_frobeniusFixedZMod_iff hp.ne_zero, ← hm_eq]

/-- Two-sided density along any forcing progression modulo $M = \prod_{p \mid n} p^2$ avoiding all
local obstruction classes. -/
theorem hasTwoSidedDensity_apAlphaMonogenicSet_fullMod {n : ℕ} (hn : 2 ≤ n) {a : ℤ}
    (hgcd : Int.gcd a ((∏ p ∈ n.primeFactors, p ^ 2 : ℕ) : ℤ) = 1)
    (ha : ∀ p ∈ n.primeFactors, (a : ZMod (p ^ 2)) ∉ frobeniusFixedZMod p) :
    HasTwoSidedDensity (apAlphaMonogenicSet n (∏ p ∈ n.primeFactors, p ^ 2) a)
      (sfDensityCoeff (∏ p ∈ n.primeFactors, p ^ 2)) := by
  simpa [prod_lambdaAP_fullMod_eq_one ha] using
    hasTwoSidedDensity_apAlphaMonogenicSet hn (fullMod_pos n) hgcd

/-- One-sided density along any forcing progression modulo $M = \prod_{p \mid n} p^2$ avoiding all
local obstruction classes. -/
theorem hasOneSidedDensity_apAlphaMonogenicSet_fullMod {n : ℕ} (hn : 2 ≤ n) {a : ℤ}
    (hgcd : Int.gcd a ((∏ p ∈ n.primeFactors, p ^ 2 : ℕ) : ℤ) = 1)
    (ha : ∀ p ∈ n.primeFactors, (a : ZMod (p ^ 2)) ∉ frobeniusFixedZMod p) :
    HasOneSidedDensity (apAlphaMonogenicSet n (∏ p ∈ n.primeFactors, p ^ 2) a)
      (sfDensityCoeff (∏ p ∈ n.primeFactors, p ^ 2)) := by
  simpa [prod_lambdaAP_fullMod_eq_one ha] using
    hasOneSidedDensity_apAlphaMonogenicSet hn (fullMod_pos n) hgcd

/-- Existence of a coprime residue class modulo $M = \prod_{p \mid n} p^2$ forcing
$\alpha$-monogeneity on all squarefree irreducible pure parameters in the progression, with exact
density `sfDensityCoeff M`. -/
theorem exists_modEq_forcing_alphaMonogenic {n : ℕ} (hn : 2 ≤ n) :
    let M : ℕ := ∏ p ∈ n.primeFactors, p ^ 2
    ∃ a : ℤ, Int.gcd a M = 1 ∧
      (∀ p ∈ n.primeFactors, (a : ZMod (p ^ 2)) ∉ frobeniusFixedZMod p) ∧
      (∀ m : ℤ, m ≡ a [ZMOD M] → Squarefree m →
        Irreducible (Polynomial.X ^ n - Polynomial.C (m : ℚ)) →
        m ∈ apAlphaMonogenicSet n M a ∧ ∀ (K : Type) [Field K] [NumberField K] (α : 𝓞 K),
          IsPureGenerator n m α → IsAlphaMonogenic α) ∧
      HasTwoSidedDensity (apAlphaMonogenicSet n M a) (sfDensityCoeff M) ∧
      HasOneSidedDensity (apAlphaMonogenicSet n M a) (sfDensityCoeff M) := by
  intro M; let R : ℕ := ∏ p ∈ n.primeFactors, p; let a : ℤ := 1 + (R : ℤ)
  have ha_mod_p : ∀ p ∈ n.primeFactors, (a : ZMod p) = 1 := fun p hp ↦ by
    dsimp only [a]; rw [Int.cast_add, Int.cast_one, Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff R p).mpr (Finset.dvd_prod_of_mem id hp), add_zero]
  have hgcd : Int.gcd a M = 1 := gcd_eq_one_of_prime_not_dvd fun p hp hpM hpa ↦ by
    obtain ⟨q, hq, hpq⟩ := (Nat.prime_iff.mp hp).exists_mem_finset_dvd hpM
    rw [((Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq)).mp
      (hp.dvd_of_dvd_pow hpq)).resolve_left hp.ne_one] at hpa hp
    have hza : (a : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a q).mpr hpa
    rw [ha_mod_p q hq] at hza; have : Fact q.Prime := ⟨hp⟩; exact one_ne_zero hza
  have ha_nf : ∀ p ∈ n.primeFactors, (a : ZMod (p ^ 2)) ∉ frobeniusFixedZMod p := fun p hp hf ↦ by
    have hprime := Nat.prime_of_mem_primeFactors hp
    rw [mem_frobeniusFixedZMod_iff hprime.ne_zero] at hf
    obtain ⟨_, _, hx_uniq⟩ :=
      existsUnique_lift_frobenius_prime_pow hprime (by omega : 1 ≤ 2) (1 : ZMod p)
    have ha1 : (a : ZMod (p ^ 2)) = 1 := (hx_uniq (a : ZMod (p ^ 2)) ⟨by
      rw [← ZMod.castHom_apply (h := dvd_pow_self p two_ne_zero), map_intCast]
      exact ha_mod_p p hp, hf⟩).trans (hx_uniq 1 ⟨by simp, one_pow p⟩).symm
    have hR0 : ((R : ℤ) : ZMod (p ^ 2)) = 0 := add_left_cancel
      ((by simpa [a] using ha1 : (1 : ZMod (p ^ 2)) + _ = 1).trans (add_zero 1).symm)
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd_natCast] at hR0
    dsimp only [R] at hR0; rw [← Finset.mul_prod_erase n.primeFactors (fun q ↦ q) hp, sq] at hR0
    obtain ⟨q, hq, hpq⟩ := (Nat.prime_iff.mp hprime).exists_mem_finset_dvd
      ((Nat.mul_dvd_mul_iff_left hprime.pos).mp hR0)
    exact Finset.ne_of_mem_erase hq (((Nat.dvd_prime (Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase hq))).mp hpq).resolve_left hprime.ne_one).symm
  refine ⟨a, hgcd, ha_nf, fun m hm hsq hirr ↦ ?_,
    hasTwoSidedDensity_apAlphaMonogenicSet_fullMod hn hgcd ha_nf,
    hasOneSidedDensity_apAlphaMonogenicSet_fullMod hn hgcd ha_nf⟩
  have hall : ∀ (K : Type) [Field K] [NumberField K] (α : 𝓞 K),
      IsPureGenerator n m α → IsAlphaMonogenic α :=
    fun K _ _ α hα ↦ forcing_alphaMonogenic_of_modEq hn ha_nf hm hsq hα
  obtain ⟨K, _, _, α, hα⟩ := exists_pureGenerator_of_irreducible hn hirr
  exact ⟨⟨hm, mem_alphaMonogenicParamSet_of_isPureGenerator hα (hall K α hα)⟩, hall⟩

end ArithmeticProgressions

/-! ### Section 6: Local Obstruction Patterns and Conditional Densities -/

section PatternsAndConditioning

private lemma count_exactPatternSet_sub_isBigO_gen {cnt : Set ℤ → ℝ → ℕ} (k : ℝ)
    (hmix : ∀ {q : ℕ} (_ : 1 ≤ q) {a : ℤ} (_ : Int.gcd a q = 1) {T V : Finset ℕ}
      (_ : Disjoint T V) (_ : ∀ p ∈ T, p.Prime) (_ : ∀ p ∈ V, p.Prime),
      (fun X : ℝ ↦ (cnt (mixedAPSet q a T V) X : ℝ) - k * (sfDensityCoeff q *
        (∏ p ∈ T, (1 - lambdaAP p q a)) * ∏ p ∈ V, lambdaAP p q a) * X) =O[atTop]
        fun X : ℝ ↦ X ^ (1 / 2 : ℝ))
    {n : ℕ} {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    (fun X : ℝ ↦ (cnt (exactPatternSet n T) X : ℝ) - k * ((6 / Real.pi ^ 2) *
        (∏ p ∈ T, (1 / ((p : ℝ) + 1))) *
        (∏ p ∈ n.primeFactors \ T, ((p : ℝ) / ((p : ℝ) + 1)))) * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  have hTp : ∀ p ∈ T, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hT hp)
  have hVp : ∀ p ∈ n.primeFactors \ T, p.Prime :=
    fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
  have h := hmix (q := 1) le_rfl (a := 0) (by simp) disjoint_sdiff_self_right hTp hVp
  rwa [← exactPatternSet_eq_mixedAPSet, sfDensityCoeff_one,
    Finset.prod_congr rfl fun p hp ↦ one_sub_lambdaAP_one (hTp p hp),
    Finset.prod_congr rfl fun p hp ↦ lambdaAP_one (hVp p hp)] at h

/-- Quantitative $O_n(X^{1/2})$ two-sided count asymptotic for `exactPatternSet n T`. -/
theorem twoSidedCount_exactPatternSet_sub_isBigO {n : ℕ} {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    (fun X : ℝ ↦ (twoSidedCount (exactPatternSet n T) X : ℝ) -
        2 * ((6 / Real.pi ^ 2) * (∏ p ∈ T, (1 / ((p : ℝ) + 1))) *
          (∏ p ∈ n.primeFactors \ T, ((p : ℝ) / ((p : ℝ) + 1)))) * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) :=
  count_exactPatternSet_sub_isBigO_gen 2
    (fun {_} hq {_} ha {_ _} hTV hTp hVp ↦ twoSidedCount_mixedAPSet_sub_isBigO hq ha hTV hTp hVp) hT

/-- Quantitative $O_n(X^{1/2})$ one-sided count asymptotic for `exactPatternSet n T`. -/
theorem oneSidedCount_exactPatternSet_sub_isBigO {n : ℕ} {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    (fun X : ℝ ↦ (oneSidedCount (exactPatternSet n T) X : ℝ) -
        ((6 / Real.pi ^ 2) * (∏ p ∈ T, (1 / ((p : ℝ) + 1))) *
          (∏ p ∈ n.primeFactors \ T, ((p : ℝ) / ((p : ℝ) + 1)))) * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  simpa only [one_mul] using count_exactPatternSet_sub_isBigO_gen 1
    (fun {_} hq {_} ha {_ _} hTV hTp hVp ↦ by
      simpa only [one_mul] using oneSidedCount_mixedAPSet_sub_isBigO hq ha hTV hTp hVp) hT

/-- Two-sided natural density of the exact obstruction pattern set $\mathcal{F}_T$. -/
theorem hasTwoSidedDensity_exactPatternSet {n : ℕ} {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    HasTwoSidedDensity (exactPatternSet n T) ((6 / Real.pi ^ 2) *
      (∏ p ∈ T, (1 / ((p : ℝ) + 1))) * (∏ p ∈ n.primeFactors \ T, ((p : ℝ) / ((p : ℝ) + 1)))) :=
  hasTwoSidedDensity_of_isBigO_rpow_half (twoSidedCount_exactPatternSet_sub_isBigO hT)

/-- One-sided natural density of the exact obstruction pattern set $\mathcal{F}_T$. -/
theorem hasOneSidedDensity_exactPatternSet {n : ℕ} {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    HasOneSidedDensity (exactPatternSet n T) ((6 / Real.pi ^ 2) *
      (∏ p ∈ T, (1 / ((p : ℝ) + 1))) * (∏ p ∈ n.primeFactors \ T, ((p : ℝ) / ((p : ℝ) + 1)))) :=
  hasOneSidedDensity_of_isBigO_rpow_half (oneSidedCount_exactPatternSet_sub_isBigO hT)

/-- Two-sided natural density of $\mathcal{F}_T \cap \mathcal{I}_n$. -/
theorem hasTwoSidedDensity_exactPatternSet_inter_pureIrredSet {n : ℕ} (hn : 2 ≤ n)
    {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    HasTwoSidedDensity (exactPatternSet n T ∩ pureIrredSet n) ((6 / Real.pi ^ 2) *
      (∏ p ∈ T, (1 / ((p : ℝ) + 1))) * (∏ p ∈ n.primeFactors \ T, ((p : ℝ) / ((p : ℝ) + 1)))) :=
  hasTwoSidedDensity_of_isBigO_rpow_half (isBigO_inter_pureIrred
    (twoSidedCount_exactPatternSet_sub_isBigO hT)
    (twoSidedCount_inter_pureIrredSet_sub_isBigO hn _))

/-- One-sided natural density of $\mathcal{F}_T \cap \mathcal{I}_n$. -/
theorem hasOneSidedDensity_exactPatternSet_inter_pureIrredSet {n : ℕ} (hn : 2 ≤ n)
    {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    HasOneSidedDensity (exactPatternSet n T ∩ pureIrredSet n) ((6 / Real.pi ^ 2) *
      (∏ p ∈ T, (1 / ((p : ℝ) + 1))) * (∏ p ∈ n.primeFactors \ T, ((p : ℝ) / ((p : ℝ) + 1)))) :=
  hasOneSidedDensity_of_isBigO_rpow_half (isBigO_inter_pureIrred
    (oneSidedCount_exactPatternSet_sub_isBigO hT)
    (oneSidedCount_inter_pureIrredSet_sub_isBigO hn _))

private lemma hasRelTwoSided_pi {A : Set ℤ} {c : ℝ}
    (h : HasTwoSidedDensity A ((6 / Real.pi ^ 2) * c)) :
    HasRelTwoSidedDensity A squarefreeIntSet c := by
  simpa [mul_div_cancel_left₀ _ six_div_pi_sq_ne_zero] using
    hasRelTwoSidedDensity_of_hasTwoSidedDensity h hasTwoSidedDensity_squarefreeIntSet
      six_div_pi_sq_ne_zero

private lemma hasRelOneSided_pi {A : Set ℤ} {c : ℝ}
    (h : HasOneSidedDensity A ((6 / Real.pi ^ 2) * c)) :
    HasRelOneSidedDensity A squarefreeIntSet c := by
  simpa [mul_div_cancel_left₀ _ six_div_pi_sq_ne_zero] using
    hasRelOneSidedDensity_of_hasOneSidedDensity h hasOneSidedDensity_squarefreeIntSet
      six_div_pi_sq_ne_zero

/-- Independence of local obstruction classes relative to `squarefreeIntSet` (two-sided). -/
theorem hasRelTwoSidedDensity_badPatternSet_squarefreeIntSet {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime) :
    HasRelTwoSidedDensity (badPatternSet T) squarefreeIntSet (∏ p ∈ T, (1 / ((p : ℝ) + 1))) :=
  hasRelTwoSided_pi (hasTwoSidedDensity_badPatternSet hT)

/-- Independence of local obstruction classes relative to `squarefreeIntSet` (one-sided). -/
theorem hasRelOneSidedDensity_badPatternSet_squarefreeIntSet {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime) :
    HasRelOneSidedDensity (badPatternSet T) squarefreeIntSet (∏ p ∈ T, (1 / ((p : ℝ) + 1))) :=
  hasRelOneSided_pi (hasOneSidedDensity_badPatternSet hT)

/-- Independence of local obstruction classes intersected with `pureIrredSet n` relative to
`squarefreeIntSet` (two-sided). -/
theorem hasRelTwoSidedDensity_badPatternSet_inter_pureIrredSet_squarefreeIntSet {n : ℕ}
    (hn : 2 ≤ n) {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    HasRelTwoSidedDensity (badPatternSet T ∩ pureIrredSet n) squarefreeIntSet
      (∏ p ∈ T, (1 / ((p : ℝ) + 1))) :=
  hasRelTwoSided_pi (hasTwoSidedDensity_of_isBigO_rpow_half (isBigO_inter_pureIrred
    (twoSidedCount_badPatternSet_sub_isBigO hT) (twoSidedCount_inter_pureIrredSet_sub_isBigO hn _)))

/-- Independence of local obstruction classes intersected with `pureIrredSet n` relative to
`squarefreeIntSet` (one-sided). -/
theorem hasRelOneSidedDensity_badPatternSet_inter_pureIrredSet_squarefreeIntSet {n : ℕ}
    (hn : 2 ≤ n) {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    HasRelOneSidedDensity (badPatternSet T ∩ pureIrredSet n) squarefreeIntSet
      (∏ p ∈ T, (1 / ((p : ℝ) + 1))) :=
  hasRelOneSided_pi (hasOneSidedDensity_of_isBigO_rpow_half (isBigO_inter_pureIrred
    (oneSidedCount_badPatternSet_sub_isBigO hT) (oneSidedCount_inter_pureIrredSet_sub_isBigO hn _)))

private lemma sfModSquarefreeSet_zero_sdiff_badLocalSet {p : ℕ} (hp : p.Prime) :
    sfModSquarefreeSet p 0 \ badLocalSet p = sfModSquarefreeSet p 0 := by
  ext m; refine ⟨(·.1), fun hm ↦ ⟨hm, fun hbad ↦ ?_⟩⟩
  rcases hm with ⟨⟨_, hsqf⟩, hmp⟩; rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmp
  obtain ⟨k, rfl⟩ := hmp; rw [mem_badLocalSet_iff hp.ne_zero] at hbad
  have hp2 : (p : ℤ) ^ 2 ∣ (p : ℤ) * k := by
    rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hbad, Int.cast_mul,
      Int.cast_natCast, mul_pow, show (p : ZMod (p ^ 2)) ^ p = 0 by
        rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow p hp.two_le, zero_mul]
  rw [sq] at hp2; exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (hsqf (p : ℤ) hp2)

private lemma sfModSquarefreeSet_ne_zero_eq {p : ℕ} (hp : p.Prime) (a : ZMod p) :
    sfModSquarefreeSet p a = {m : ℤ | m ≡ (a.val : ℤ) [ZMOD p] ∧ Squarefree m} := by
  have : NeZero p := ⟨hp.ne_zero⟩
  ext m; simp only [mem_sfModSquarefreeSet_iff, mem_squarefreeIntSet_iff, Set.mem_ofPred_eq]
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact ⟨fun ⟨h, hm⟩ ↦ ⟨hm, h.2⟩, fun ⟨hm, hsq⟩ ↦ ⟨⟨hsq.ne_zero, hsq⟩, hm⟩⟩

private lemma gcd_val_prime_eq_one {p : ℕ} (hp : p.Prime) {a : ZMod p} (ha : a ≠ 0) :
    Int.gcd (a.val : ℤ) p = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  change (a.val : ℤ).natAbs.gcd (p : ℤ).natAbs = 1; rw [Int.natAbs_natCast, Int.natAbs_natCast]
  exact Nat.coprime_iff_gcd_eq_one.mp ((hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (ZMod.val_pos.mpr ha) (ZMod.val_lt a))).symm)

private lemma sfModSquarefreeSet_sdiff_mixedAP {p : ℕ} (hp : p.Prime) (a : ZMod p) :
    sfModSquarefreeSet p a \ badLocalSet p = mixedAPSet p (a.val : ℤ) ∅ {p} := by
  rw [sfModSquarefreeSet_ne_zero_eq hp a]; ext m; simp [mixedAPSet]

private lemma lambdaAP_prime_self {p : ℕ} (hp : p.Prime) (a : ℤ) :
    lambdaAP p p a = ((p : ℝ) - 1) / (p : ℝ) :=
  lambdaAP_of_dvd_of_not_sq_dvd _ dvd_rfl fun h ↦ by
    have := Nat.le_of_dvd hp.pos h; have := hp.two_le; nlinarith

/-- Conditional relative two-sided density of `sfModSquarefreeSet p a \ badLocalSet p` inside
$\mathcal{S}_a$: $1$ if $a = 0$, and $(p - 1) / p$ if $a \ne 0$. -/
theorem hasRelTwoSidedDensity_sfModSquarefreeSet_sdiff_badLocalSet {p : ℕ} (hp : p.Prime)
    (a : ZMod p) :
    HasRelTwoSidedDensity (sfModSquarefreeSet p a \ badLocalSet p) (sfModSquarefreeSet p a)
      (if a = 0 then 1 else ((p : ℝ) - 1) / (p : ℝ)) := by
  by_cases ha : a = 0
  · subst ha
    rw [ite_eq_left rfl, hasRelTwoSidedDensity_iff, sfModSquarefreeSet_zero_sdiff_badLocalSet hp]
    have hpos : ∀ᶠ X : ℝ in atTop, 0 < twoSidedCount (sfModSquarefreeSet p 0) X := by
      refine eventually_ge_atTop (p : ℝ) |>.mono fun X hX ↦ ?_
      have hfin : {m : ℤ | m ∈ sfModSquarefreeSet p 0 ∧ 0 < m.natAbs ∧ (m.natAbs : ℝ) ≤ X}.Finite :=
        (Finset.finite_toSet (Finset.Icc (-⌊X⌋) ⌊X⌋)).subset fun m ⟨_, _, hmX⟩ ↦
          Finset.mem_Icc.mpr
            (abs_le.mp (Int.le_floor.mpr (by simpa [Int.natCast_natAbs] using hmX)))
      exact (Set.ncard_pos hfin).mpr ⟨(p : ℤ), ⟨⟨Int.natCast_ne_zero.mpr hp.ne_zero,
        (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).squarefree⟩, by simp⟩,
        by simpa using hp.pos, by simpa using hX⟩
    exact ⟨hpos, tendsto_const_nhds.congr' (hpos.mono fun _ h ↦
      (div_self (Nat.cast_ne_zero.mpr h.ne')).symm)⟩
  · rw [ite_eq_right ha]
    have hgcd := gcd_val_prime_eq_one hp ha
    have hpc : sfDensityCoeff p ≠ 0 := (sfDensityCoeff_pos hp.pos).ne'
    have h1 : HasTwoSidedDensity (sfModSquarefreeSet p a \ badLocalSet p)
        (sfDensityCoeff p * (((p : ℝ) - 1) / (p : ℝ))) := by
      rw [sfModSquarefreeSet_sdiff_mixedAP hp a]
      simpa [Finset.prod_singleton, lambdaAP_prime_self hp] using
        hasTwoSidedDensity_of_isBigO_rpow_half (twoSidedCount_mixedAPSet_sub_isBigO hp.pos hgcd
          (T := ∅) (V := {p}) (Finset.disjoint_empty_left _) (fun _ h0 ↦ by simp at h0)
          (fun _ hq ↦ by simpa using (Finset.mem_singleton.mp hq) ▸ hp))
    have h2 : HasTwoSidedDensity (sfModSquarefreeSet p a) (sfDensityCoeff p) := by
      rw [sfModSquarefreeSet_ne_zero_eq hp]; exact hasTwoSidedDensity_squarefree_modEq hp.pos hgcd
    simpa [mul_div_cancel_left₀ _ hpc] using hasRelTwoSidedDensity_of_hasTwoSidedDensity h1 h2 hpc

/-- Conditional relative one-sided density of `sfModSquarefreeSet p a \ badLocalSet p` inside
$\mathcal{S}_a$: $1$ if $a = 0$, and $(p - 1) / p$ if $a \ne 0$. -/
theorem hasRelOneSidedDensity_sfModSquarefreeSet_sdiff_badLocalSet {p : ℕ} (hp : p.Prime)
    (a : ZMod p) :
    HasRelOneSidedDensity (sfModSquarefreeSet p a \ badLocalSet p) (sfModSquarefreeSet p a)
      (if a = 0 then 1 else ((p : ℝ) - 1) / (p : ℝ)) := by
  by_cases ha : a = 0
  · subst ha
    rw [ite_eq_left rfl, hasRelOneSidedDensity_iff, sfModSquarefreeSet_zero_sdiff_badLocalSet hp]
    have hpos : ∀ᶠ X : ℝ in atTop, 0 < oneSidedCount (sfModSquarefreeSet p 0) X := by
      refine eventually_ge_atTop (p : ℝ) |>.mono fun X hX ↦ ?_
      have hfin : {m : ℤ | m ∈ sfModSquarefreeSet p 0 ∧ 1 ≤ m ∧ (m : ℝ) ≤ X}.Finite :=
        (Finset.finite_toSet (Finset.Icc (1 : ℤ) ⌊X⌋)).subset fun m ⟨_, hm1, hmX⟩ ↦
          Finset.mem_Icc.mpr ⟨hm1, Int.le_floor.mpr hmX⟩
      exact (Set.ncard_pos hfin).mpr ⟨(p : ℤ), ⟨⟨Int.natCast_ne_zero.mpr hp.ne_zero,
        (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).squarefree⟩, by simp⟩,
        by exact_mod_cast hp.one_le, by simpa using hX⟩
    exact ⟨hpos, tendsto_const_nhds.congr' (hpos.mono fun _ h ↦
      (div_self (Nat.cast_ne_zero.mpr h.ne')).symm)⟩
  · rw [ite_eq_right ha]
    have hgcd := gcd_val_prime_eq_one hp ha
    have hpc : sfDensityCoeff p ≠ 0 := (sfDensityCoeff_pos hp.pos).ne'
    have h1 : HasOneSidedDensity (sfModSquarefreeSet p a \ badLocalSet p)
        (sfDensityCoeff p * (((p : ℝ) - 1) / (p : ℝ))) := by
      rw [sfModSquarefreeSet_sdiff_mixedAP hp a]
      simpa [Finset.prod_singleton, lambdaAP_prime_self hp] using
        hasOneSidedDensity_of_isBigO_rpow_half (oneSidedCount_mixedAPSet_sub_isBigO hp.pos hgcd
          (T := ∅) (V := {p}) (Finset.disjoint_empty_left _) (fun _ h0 ↦ by simp at h0)
          (fun _ hq ↦ by simpa using (Finset.mem_singleton.mp hq) ▸ hp))
    have h2 : HasOneSidedDensity (sfModSquarefreeSet p a) (sfDensityCoeff p) := by
      rw [sfModSquarefreeSet_ne_zero_eq hp]; exact hasOneSidedDensity_squarefree_modEq hp.pos hgcd
    simpa [mul_div_cancel_left₀ _ hpc] using hasRelOneSidedDensity_of_hasOneSidedDensity h1 h2 hpc

end PatternsAndConditioning

end Papers.arxiv_2510_20232
