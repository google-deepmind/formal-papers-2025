module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihad Fahs, Ibrahim Abou Faycal, Ibrahim
   Issa, "The Generalized Chernoff-Stein Lemma, Applications and Examples", arXiv:2501.12066
   (v2), https://arxiv.org/abs/2501.12066. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2501_12066.KLTypicalSet

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# The Generalized Chernoff–Stein Lemma

Formalizes Section IV (`sec:Main`) of Fahs, Abou Faycal, and Issa (`arXiv:2501.12066v2`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `optTypeTwoError` (`α < τ`) and `optTypeTwoErrorLe` (`α ≤ τ`).
- `lma_bnds_lower`, `not_lma_bnds_upper_unrestricted`, `lma_bnds_weak`, and `lma_bnds_strict_good`.
- `generalized_chernoff_stein_tendsto`, `generalized_chernoff_stein_isLittleO`,
  `generalized_chernoff_stein_of_Ioo`, and `iid_chernoff_stein`.

## Source correspondence
- `lma:BNDS`, `thm:GCSL`, the `o(D_n)` remark, and the i.i.d. Chernoff–Stein corollary in
  Section IV (`sec:Main`).

## Formalization notes
- `lma:BNDS` (`ISIT_arxiv.tex` L658–680): the upper bound fails under strict `α < τ` when `γ` is
  only `τ`-good (`not_lma_bnds_upper_unrestricted`); repaired via `α ≤ τ` (`lma_bnds_weak`) or
  `τ' < τ` (`lma_bnds_strict_good`). Theorem `thm:GCSL` holds unconditionally under `α < τ`.
-/

public section

open MeasureTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_12066

section OptTypeTwoError

variable {X : Type*} [MeasurableSpace X]

/-- Optimal Type-II error probability `β_τ = inf { q(B) | B measurable, p(Bᶜ) < τ }`. -/
@[expose] noncomputable def optTypeTwoError (p q : Measure X) (τ : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ B : Set X, MeasurableSet B ∧ p.real Bᶜ < τ ∧ q.real B = r}

/-- Weak variant of optimal Type-II error probability `inf { q(B) | B measurable, p(Bᶜ) ≤ τ }`. -/
@[expose] noncomputable def optTypeTwoErrorLe (p q : Measure X) (τ : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ B : Set X, MeasurableSet B ∧ p.real Bᶜ ≤ τ ∧ q.real B = r}

/-- Defining equation for `optTypeTwoError`. -/
theorem optTypeTwoError_def (p q : Measure X) (τ : ℝ) :
    optTypeTwoError p q τ =
      sInf {r : ℝ | ∃ B : Set X, MeasurableSet B ∧ p.real Bᶜ < τ ∧ q.real B = r} := rfl

/-- Defining equation for `optTypeTwoErrorLe`. -/
theorem optTypeTwoErrorLe_def (p q : Measure X) (τ : ℝ) :
    optTypeTwoErrorLe p q τ =
      sInf {r : ℝ | ∃ B : Set X, MeasurableSet B ∧ p.real Bᶜ ≤ τ ∧ q.real B = r} := rfl

private lemma bddBelow_optTypeTwoError (p q : Measure X) (τ : ℝ) :
    BddBelow {r : ℝ | ∃ B : Set X, MeasurableSet B ∧ p.real Bᶜ < τ ∧ q.real B = r} :=
  ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ ENNReal.toReal_nonneg⟩

private lemma bddBelow_optTypeTwoErrorLe (p q : Measure X) (τ : ℝ) :
    BddBelow {r : ℝ | ∃ B : Set X, MeasurableSet B ∧ p.real Bᶜ ≤ τ ∧ q.real B = r} :=
  ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ ENNReal.toReal_nonneg⟩

/-- `optTypeTwoError` is always nonnegative. -/
theorem optTypeTwoError_nonneg (p q : Measure X) (τ : ℝ) : 0 ≤ optTypeTwoError p q τ :=
  Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ ENNReal.toReal_nonneg

/-- `optTypeTwoErrorLe` is always nonnegative. -/
theorem optTypeTwoErrorLe_nonneg (p q : Measure X) (τ : ℝ) : 0 ≤ optTypeTwoErrorLe p q τ :=
  Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ ENNReal.toReal_nonneg

/-- `optTypeTwoErrorLe` is at most `optTypeTwoError` when `0 < τ`. -/
theorem optTypeTwoErrorLe_le_optTypeTwoError (p q : Measure X) {τ : ℝ} (hτ : 0 < τ) :
    optTypeTwoErrorLe p q τ ≤ optTypeTwoError p q τ :=
  csInf_le_csInf (bddBelow_optTypeTwoErrorLe p q τ)
    ⟨q.real Set.univ, Set.univ, .univ, by simpa using hτ, rfl⟩
    fun _ ⟨B, hB, hBp, hr⟩ ↦ ⟨B, hB, hBp.le, hr⟩

/-- Any feasible decision region `B` with `p.real Bᶜ < τ` bounds `optTypeTwoError` above. -/
theorem optTypeTwoError_le_of_lt {p q : Measure X} {τ : ℝ} {B : Set X}
    (hB : MeasurableSet B) (hBp : p.real Bᶜ < τ) :
    optTypeTwoError p q τ ≤ q.real B :=
  csInf_le (bddBelow_optTypeTwoError p q τ) ⟨B, hB, hBp, rfl⟩

/-- Any feasible decision region `B` with `p.real Bᶜ ≤ τ` bounds `optTypeTwoErrorLe` above. -/
theorem optTypeTwoErrorLe_le_of_le {p q : Measure X} {τ : ℝ} {B : Set X}
    (hB : MeasurableSet B) (hBp : p.real Bᶜ ≤ τ) :
    optTypeTwoErrorLe p q τ ≤ q.real B :=
  csInf_le (bddBelow_optTypeTwoErrorLe p q τ) ⟨B, hB, hBp, rfl⟩

/-- `optTypeTwoError` is antitone in the positive Type-I threshold `τ`. -/
theorem optTypeTwoError_antitone (p q : Measure X) {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) :
    optTypeTwoError p q τ₂ ≤ optTypeTwoError p q τ₁ :=
  csInf_le_csInf (bddBelow_optTypeTwoError p q τ₂)
    ⟨q.real Set.univ, Set.univ, .univ, by simpa using hτ₁, rfl⟩
    fun _ ⟨B, hB, hBp, hr⟩ ↦ ⟨B, hB, hBp.trans_le hτ, hr⟩

/-- `optTypeTwoErrorLe` is antitone in the nonnegative Type-I threshold `τ`. -/
theorem optTypeTwoErrorLe_antitone (p q : Measure X) {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) :
    optTypeTwoErrorLe p q τ₂ ≤ optTypeTwoErrorLe p q τ₁ :=
  csInf_le_csInf (bddBelow_optTypeTwoErrorLe p q τ₂)
    ⟨q.real Set.univ, Set.univ, .univ, by simpa using hτ₁, rfl⟩
    fun _ ⟨B, hB, hBp, hr⟩ ↦ ⟨B, hB, hBp.trans hτ, hr⟩

/-- Lower bound criterion for `optTypeTwoError` when `0 < τ`. -/
theorem le_optTypeTwoError_of_forall {p q : Measure X} {τ c : ℝ} (hτ : 0 < τ)
    (hc : ∀ B : Set X, MeasurableSet B → p.real Bᶜ < τ → c ≤ q.real B) :
    c ≤ optTypeTwoError p q τ :=
  le_csInf ⟨q.real Set.univ, Set.univ, .univ, by simpa using hτ, rfl⟩
    fun _ ⟨B, hB, hBp, hr⟩ ↦ hr ▸ hc B hB hBp

/-- Lower bound criterion for `optTypeTwoErrorLe` when `0 ≤ τ`. -/
theorem le_optTypeTwoErrorLe_of_forall {p q : Measure X} {τ c : ℝ} (hτ : 0 ≤ τ)
    (hc : ∀ B : Set X, MeasurableSet B → p.real Bᶜ ≤ τ → c ≤ q.real B) :
    c ≤ optTypeTwoErrorLe p q τ :=
  le_csInf ⟨q.real Set.univ, Set.univ, .univ, by simpa using hτ, rfl⟩
    fun _ ⟨B, hB, hBp, hr⟩ ↦ hr ▸ hc B hB hBp

/-- Single-level lower bound on `q.real B` for any measurable set `B` with `p.real Bᶜ ≤ τ` when
`klTypicalSet b p q δ` has `p`-probability at least `1 - ε`. -/
theorem rpow_mul_le_measureReal_of_compl_le {b : ℝ} (hb : 1 < b)
    {p q : Measure X} [IsProbabilityMeasure p] [IsFiniteMeasure q]
    (hkl : klDiv p q ≠ ∞) {δ ε τ : ℝ}
    (hgood : 1 - ε ≤ p.real (klTypicalSet b p q δ))
    {B : Set X} (hB : MeasurableSet B) (hBp : p.real Bᶜ ≤ τ) :
    (1 - ε - τ) * b ^ (-(klDivBase b p q + δ)) ≤ q.real B := by
  let A := klTypicalSet b p q δ
  have hsumB := measureReal_add_measureReal_compl (μ := p) hB
  rw [probReal_univ] at hsumB
  have hB_ge : 1 - τ ≤ p.real B := by linarith
  have hadd := measureReal_union_add_inter₀' (μ := p)
    (measurableSet_klTypicalSet b p q δ).nullMeasurableSet (t := B)
  have hAB_le : p.real (A ∪ B) ≤ 1 := by
    simp
  have hinter : 1 - ε - τ ≤ p.real (B ∩ A) := by
    rw [Set.inter_comm]; linarith
  have hle := (mul_le_mul_of_nonneg_left hinter
    (Real.rpow_pos_of_pos (zero_lt_one.trans hb) _).le).trans
    (rpow_mul_measureReal_inter_klTypicalSet_le hb hkl δ B)
  rw [mul_comm] at hle
  exact hle.trans (measureReal_mono Set.inter_subset_left)

/-- Single-level lower bound on `optTypeTwoError` from a `klTypicalSet` lower bound. -/
theorem le_optTypeTwoError_of_le_klTypicalSet {b : ℝ} (hb : 1 < b)
    {p q : Measure X} [IsProbabilityMeasure p] [IsFiniteMeasure q]
    (hkl : klDiv p q ≠ ∞) {δ ε τ : ℝ} (hτ : 0 < τ)
    (hgood : 1 - ε ≤ p.real (klTypicalSet b p q δ)) :
    (1 - ε - τ) * b ^ (-(klDivBase b p q + δ)) ≤ optTypeTwoError p q τ :=
  le_optTypeTwoError_of_forall hτ fun _ hB hBp ↦
    rpow_mul_le_measureReal_of_compl_le hb hkl hgood hB hBp.le

/-- Single-level lower bound on `optTypeTwoErrorLe` from a `klTypicalSet` lower bound. -/
theorem le_optTypeTwoErrorLe_of_le_klTypicalSet {b : ℝ} (hb : 1 < b)
    {p q : Measure X} [IsProbabilityMeasure p] [IsFiniteMeasure q]
    (hkl : klDiv p q ≠ ∞) {δ ε τ : ℝ} (hτ : 0 ≤ τ)
    (hgood : 1 - ε ≤ p.real (klTypicalSet b p q δ)) :
    (1 - ε - τ) * b ^ (-(klDivBase b p q + δ)) ≤ optTypeTwoErrorLe p q τ :=
  le_optTypeTwoErrorLe_of_forall hτ fun _ hB hBp ↦
    rpow_mul_le_measureReal_of_compl_le hb hkl hgood hB hBp

end OptTypeTwoError

section LmaBNDS

/-- Lower bound of Lemma (`lma:BNDS`), holding unconditionally under strict `α < τ`. -/
theorem lma_bnds_lower {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {b : ℝ} (hb : 1 < b) {p q : ∀ n, Measure (X n)}
    [∀ n, IsProbabilityMeasure (p n)] [∀ n, IsFiniteMeasure (q n)]
    {δ ε : ℕ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hgood : isKLGood b p q δ ε) (hkl : ∀ᶠ n in atTop, klDiv (p n) (q n) ≠ ∞) :
    ∀ᶠ n in atTop,
      (1 - ε n - τ) * b ^ (-(klDivBase b (p n) (q n) + δ n)) ≤ optTypeTwoError (p n) (q n) τ := by
  filter_upwards [hgood.eventually, hkl] with n hn hkl_n
  exact le_optTypeTwoError_of_le_klTypicalSet hb hkl_n hτ hn

/-- Upper bound of Lemma (`lma:BNDS`) for the weak optimal Type-II error `optTypeTwoErrorLe`
(`α ≤ τ`). -/
theorem lma_bnds_upper_le {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {b : ℝ} (hb : 1 < b) {p q : ∀ n, Measure (X n)}
    [∀ n, IsProbabilityMeasure (p n)]
    {γ : ℕ → ℝ} {τ : ℝ} (hgood : isKLGood b p q γ (fun _ ↦ τ)) :
    ∀ᶠ n in atTop,
      optTypeTwoErrorLe (p n) (q n) τ ≤ b ^ (-(klDivBase b (p n) (q n) - γ n)) := by
  filter_upwards [hgood.eventually] with n hn
  have hmeas := measurableSet_klTypicalSet b (p n) (q n) (γ n)
  have hsum := measureReal_add_measureReal_compl (μ := p n) hmeas
  rw [probReal_univ] at hsum
  exact (optTypeTwoErrorLe_le_of_le hmeas (by linarith)).trans
    (measureReal_klTypicalSet_le hb (p n) (q n) (γ n))

/-- Weak repair of Lemma (`lma:BNDS`): replacing strict `α < τ` by `α ≤ τ` yields both the
lower and upper bounds eventually. -/
theorem lma_bnds_weak {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {b : ℝ} (hb : 1 < b) {p q : ∀ n, Measure (X n)}
    [∀ n, IsProbabilityMeasure (p n)] [∀ n, IsFiniteMeasure (q n)]
    {δ ε γ : ℕ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hgood_δ : isKLGood b p q δ ε) (hgood_γ : isKLGood b p q γ (fun _ ↦ τ))
    (hkl : ∀ᶠ n in atTop, klDiv (p n) (q n) ≠ ∞) :
    ∀ᶠ n in atTop,
      (1 - ε n - τ) * b ^ (-(klDivBase b (p n) (q n) + δ n)) ≤
        optTypeTwoErrorLe (p n) (q n) τ ∧
      optTypeTwoErrorLe (p n) (q n) τ ≤ b ^ (-(klDivBase b (p n) (q n) - γ n)) := by
  filter_upwards [hgood_δ.eventually, hkl, lma_bnds_upper_le hb hgood_γ] with n hn_δ hkl_n hhi
  exact ⟨le_optTypeTwoErrorLe_of_le_klTypicalSet hb hkl_n hτ hn_δ, hhi⟩

/-- Strict-goodness repair of Lemma (`lma:BNDS`): if `γ` is `τ'`-good for some `τ' < τ`, both
bounds hold eventually for the strict optimal Type-II error `optTypeTwoError`. -/
theorem lma_bnds_strict_good {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {b : ℝ} (hb : 1 < b) {p q : ∀ n, Measure (X n)}
    [∀ n, IsProbabilityMeasure (p n)] [∀ n, IsFiniteMeasure (q n)]
    {δ ε γ : ℕ → ℝ} {τ τ' : ℝ} (hτ : 0 < τ) (hτ' : τ' < τ)
    (hgood_δ : isKLGood b p q δ ε) (hgood_γ : isKLGood b p q γ (fun _ ↦ τ'))
    (hkl : ∀ᶠ n in atTop, klDiv (p n) (q n) ≠ ∞) :
    ∀ᶠ n in atTop,
      (1 - ε n - τ) * b ^ (-(klDivBase b (p n) (q n) + δ n)) ≤ optTypeTwoError (p n) (q n) τ ∧
      optTypeTwoError (p n) (q n) τ ≤ b ^ (-(klDivBase b (p n) (q n) - γ n)) := by
  filter_upwards [lma_bnds_lower hb hτ hgood_δ hkl, hgood_γ.eventually] with n hlo hn_γ
  have hmeas := measurableSet_klTypicalSet b (p n) (q n) (γ n)
  have hsum := measureReal_add_measureReal_compl (μ := p n) hmeas
  rw [probReal_univ] at hsum
  exact ⟨hlo, (optTypeTwoError_le_of_lt hmeas (by linarith)).trans
    (measureReal_klTypicalSet_le hb (p n) (q n) (γ n))⟩

private def cexZero (n : ℕ) : Fin n → Bool := fun _ ↦ false

private def cexOne (n : ℕ) : Fin n → Bool := fun _ ↦ true

private noncomputable def cexP (n : ℕ) : Measure (Fin n → Bool) :=
  (3 / 4 : ℝ≥0∞) • Measure.dirac (cexZero n) + (1 / 4 : ℝ≥0∞) • Measure.dirac (cexOne n)

private noncomputable def cexQ (n : ℕ) : Measure (Fin n → Bool) :=
  (1 / 16 : ℝ≥0∞) • Measure.dirac (cexZero n) + (15 / 16 : ℝ≥0∞) • Measure.dirac (cexOne n)

private lemma cexZero_ne_cexOne {n : ℕ} (hn : 1 ≤ n) : cexZero n ≠ cexOne n := by
  intro h; have := congrFun h ⟨0, hn⟩; simp [cexZero, cexOne] at this

private lemma isProbabilityMeasure_cexP (n : ℕ) : IsProbabilityMeasure (cexP n) := by
  refine ⟨?_⟩
  simp only [cexP, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

private lemma isProbabilityMeasure_cexQ (n : ℕ) : IsProbabilityMeasure (cexQ n) := by
  refine ⟨?_⟩
  simp only [cexQ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 15 = 16 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

private lemma cexP_ac_cexQ (n : ℕ) : cexP n ≪ cexQ n := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hq ↦ ?_
  simp only [cexQ, add_apply, smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero] at hq
  have h1 : (1 / 16 : ℝ≥0∞) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨by norm_num, by norm_num⟩
  have h15 : (15 / 16 : ℝ≥0∞) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨by norm_num, by norm_num⟩
  rcases hq with ⟨h0 | h0, h1' | h1'⟩
  · exact absurd h0 h1
  · exact absurd h0 h1
  · exact absurd h1' h15
  · simp [cexP, h0, h1']

private lemma klDiv_cexP_cexQ_ne_top (n : ℕ) : klDiv (cexP n) (cexQ n) ≠ ∞ := by
  have := isProbabilityMeasure_cexP n
  exact klDiv_ne_top (cexP_ac_cexQ n) .of_finite

private lemma cexP_singleton_zero {n : ℕ} (hn : 1 ≤ n) :
    (cexP n) {cexZero n} = 3 / 4 := by
  have hne := cexZero_ne_cexOne hn
  simp [cexP, hne]

private lemma cexP_singleton_one {n : ℕ} (hn : 1 ≤ n) :
    (cexP n) {cexOne n} = 1 / 4 := by
  have hne := cexZero_ne_cexOne hn
  simp [cexP, hne.symm]

private lemma cexQ_singleton_zero {n : ℕ} (hn : 1 ≤ n) :
    (cexQ n) {cexZero n} = 1 / 16 := by
  have hne := cexZero_ne_cexOne hn
  simp [cexQ, hne]

private lemma cexQ_singleton_one {n : ℕ} (hn : 1 ≤ n) :
    (cexQ n) {cexOne n} = 15 / 16 := by
  have hne := cexZero_ne_cexOne hn
  simp [cexQ, hne.symm]

private lemma klDivBase_cexP_cexQ {n : ℕ} (hn : 1 ≤ n) :
    klDivBase 2 (cexP n) (cexQ n) =
      (3 / 4 : ℝ) * Real.logb 2 12 + (1 / 4 : ℝ) * Real.logb 2 (4 / 15) := by
  have := isProbabilityMeasure_cexP n
  have := isProbabilityMeasure_cexQ n
  rw [klDivBase_countable (klDiv_cexP_cexQ_ne_top n) (by simp)]
  have hne := cexZero_ne_cexOne hn
  rw [tsum_eq_sum (s := ({cexZero n, cexOne n} : Finset (Fin n → Bool)))]
  · rw [Finset.sum_pair hne, measureReal_def, measureReal_def, measureReal_def, measureReal_def,
      cexP_singleton_zero hn, cexP_singleton_one hn, cexQ_singleton_zero hn,
      cexQ_singleton_one hn]
    simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat]
    norm_num
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hx0 : cexP n {x} = 0 := by
      simp [cexP, hx.1, hx.2]
    simp [measureReal_def, hx0]

/-- Counterexample to the unrestricted upper bound of Lemma (`lma:BNDS`) under strict `α < τ`:
with `X n = Fin n → Bool`, `b = 2`, `τ = 1 / 4`, and `γ n = (1 / 4) * log₂ 45`, every hypothesis
of `lma:BNDS` holds, yet `2 ^ (-(D_n - γ_n)) < optTypeTwoError (p n) (q n) (1 / 4)` for all
`n ≥ 1`. -/
theorem not_lma_bnds_upper_unrestricted :
    ∃ (X : ℕ → Type) (_ : ∀ n, MeasurableSpace (X n)) (p q : ∀ n, Measure (X n))
      (γ : ℕ → ℝ) (τ b : ℝ),
      1 < b ∧ 0 < τ ∧ τ < 1 / 2 ∧ (∀ n, 0 < γ n) ∧
      (∀ n, IsProbabilityMeasure (p n) ∧ IsProbabilityMeasure (q n) ∧ klDiv (p n) (q n) ≠ ∞) ∧
      isKLGood b p q γ (fun _ ↦ τ) ∧
      ∀ n ≥ 1, b ^ (-(klDivBase b (p n) (q n) - γ n)) < optTypeTwoError (p n) (q n) τ := by
  let γ₀ : ℝ := (1 / 4 : ℝ) * Real.logb 2 45
  have hγ₀ : 0 < γ₀ := mul_pos (by norm_num) (Real.logb_pos (by norm_num) (by norm_num))
  have hlog_diff : Real.logb 2 12 - Real.logb 2 (4 / 15) = Real.logb 2 45 := by
    rw [← Real.logb_div (by norm_num) (by norm_num)]; norm_num
  refine ⟨fun n ↦ Fin n → Bool, fun _ ↦ inferInstance, cexP, cexQ, fun _ ↦ γ₀, 1 / 4, 2,
    by norm_num, by norm_num, by norm_num, fun _ ↦ hγ₀, ?_, ?_, ?_⟩
  · exact fun n ↦ ⟨isProbabilityMeasure_cexP n, isProbabilityMeasure_cexQ n,
      klDiv_cexP_cexQ_ne_top n⟩
  · rw [isKLGood_iff]
    refine (eventually_ge_atTop 1).mono fun n hn ↦ ?_
    have := isProbabilityMeasure_cexP n
    have := isProbabilityMeasure_cexQ n
    have hD := klDivBase_cexP_cexQ hn
    have hD_add : klDivBase 2 (cexP n) (cexQ n) + γ₀ = Real.logb 2 12 := by
      dsimp only [γ₀]; linarith
    have hD_sub : klDivBase 2 (cexP n) (cexQ n) - 3 * γ₀ = Real.logb 2 (4 / 15) := by
      dsimp only [γ₀]; linarith
    have hq0_ne : cexQ n {cexZero n} ≠ 0 := by
      rw [cexQ_singleton_zero hn]; exact ENNReal.div_ne_zero.mpr ⟨by norm_num, by norm_num⟩
    have hq1_ne : cexQ n {cexOne n} ≠ 0 := by
      rw [cexQ_singleton_one hn]; exact ENNReal.div_ne_zero.mpr ⟨by norm_num, by norm_num⟩
    have hrn0 : (cexP n).rnDeriv (cexQ n) (cexZero n) = (3 / 4 : ℝ≥0∞) / (1 / 16 : ℝ≥0∞) := by
      rw [Measure.rnDeriv_eq_measure_singleton_div hq0_ne (measure_ne_top _ _),
        cexP_singleton_zero hn, cexQ_singleton_zero hn]
    have hrn1 : (cexP n).rnDeriv (cexQ n) (cexOne n) = (1 / 4 : ℝ≥0∞) / (15 / 16 : ℝ≥0∞) := by
      rw [Measure.rnDeriv_eq_measure_singleton_div hq1_ne (measure_ne_top _ _),
        cexP_singleton_one hn, cexQ_singleton_one hn]
    have hx0_mem : cexZero n ∈ klTypicalSet 2 (cexP n) (cexQ n) γ₀ := by
      rw [mem_klTypicalSet_iff, hrn0]
      have h0 : (3 / 4 : ℝ≥0∞) / (1 / 16 : ℝ≥0∞) ≠ 0 :=
        ENNReal.div_ne_zero.mpr ⟨ENNReal.div_ne_zero.mpr ⟨by norm_num, by norm_num⟩,
          ENNReal.div_ne_top (by norm_num) (by norm_num)⟩
      have htop : (3 / 4 : ℝ≥0∞) / (1 / 16 : ℝ≥0∞) ≠ ∞ :=
        ENNReal.div_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
          (ENNReal.div_ne_zero.mpr ⟨by norm_num, by norm_num⟩)
      have htoReal : ((3 / 4 : ℝ≥0∞) / (1 / 16 : ℝ≥0∞)).toReal = 12 := by
        simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat]; norm_num
      rw [htoReal]
      exact ⟨h0, htop, by linarith, by linarith⟩
    have hx1_notMem : cexOne n ∉ klTypicalSet 2 (cexP n) (cexQ n) γ₀ := by
      rw [mem_klTypicalSet_iff, hrn1]
      have htoReal : ((1 / 4 : ℝ≥0∞) / (15 / 16 : ℝ≥0∞)).toReal = 4 / 15 := by
        simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat]; norm_num
      rw [htoReal]
      rintro ⟨_, _, hlo, _⟩; linarith
    have hp0 : (cexP n).real {cexZero n} = 3 / 4 := by
      rw [measureReal_def, cexP_singleton_zero hn]
      simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat]
    have hpc : (cexP n).real ({cexZero n, cexOne n} : Set (Fin n → Bool))ᶜ = 0 := by
      have h0 : cexP n ({cexZero n, cexOne n} : Set (Fin n → Bool))ᶜ = 0 := by simp [cexP]
      simp [measureReal_def, h0]
    have hsub : klTypicalSet 2 (cexP n) (cexQ n) γ₀ ⊆
        {cexZero n} ∪ ({cexZero n, cexOne n} : Set (Fin n → Bool))ᶜ := by
      intro x hx
      by_cases hx0 : x = cexZero n
      · exact Or.inl hx0
      · exact Or.inr fun h ↦ by
          rcases h with rfl | rfl
          · exact hx0 rfl
          · exact hx1_notMem hx
    have hp_eq : (cexP n).real (klTypicalSet 2 (cexP n) (cexQ n) γ₀) = 3 / 4 :=
      le_antisymm
        ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith)))
        (hp0.symm.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hx0_mem)))
    linarith
  · intro n hn
    have := isProbabilityMeasure_cexP n
    have := isProbabilityMeasure_cexQ n
    have hD := klDivBase_cexP_cexQ hn
    have hlog_mul : Real.logb 2 12 + Real.logb 2 (4 / 15) = Real.logb 2 (16 / 5) := by
      rw [← Real.logb_mul (by norm_num) (by norm_num)]; norm_num
    have hD_sub_pos : 0 < klDivBase 2 (cexP n) (cexQ n) - γ₀ := by
      have hpos : 0 < Real.logb 2 (16 / 5) := Real.logb_pos (by norm_num) (by norm_num)
      dsimp only [γ₀]; linarith
    have hrpow_lt : (2 : ℝ) ^ (-(klDivBase 2 (cexP n) (cexQ n) - γ₀)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hD_sub_pos)
    refine hrpow_lt.trans_le <| le_optTypeTwoError_of_forall (by norm_num) fun B _ hBp ↦ ?_
    have hp0 : (cexP n).real {cexZero n} = 3 / 4 := by
      rw [measureReal_def, cexP_singleton_zero hn]
      simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat]
    have hp1 : (cexP n).real {cexOne n} = 1 / 4 := by
      rw [measureReal_def, cexP_singleton_one hn]
      simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    have hx0B : cexZero n ∈ B := by
      by_contra hx0
      have hle : (cexP n).real {cexZero n} ≤ (cexP n).real Bᶜ :=
        measureReal_mono (Set.singleton_subset_iff.mpr hx0)
      linarith
    have hx1B : cexOne n ∈ B := by
      by_contra hx1
      have hle : (cexP n).real {cexOne n} ≤ (cexP n).real Bᶜ :=
        measureReal_mono (Set.singleton_subset_iff.mpr hx1)
      linarith
    have hpair : ({cexZero n, cexOne n} : Set (Fin n → Bool)) ⊆ B := by
      intro x hx
      rcases hx with rfl | rfl <;> assumption
    have hq_pair : (cexQ n).real ({cexZero n} ∪ {cexOne n}) = 1 := by
      rw [measureReal_union (Set.disjoint_singleton.mpr (cexZero_ne_cexOne hn))
        (measurableSet_singleton _), measureReal_def, measureReal_def,
        cexQ_singleton_zero hn, cexQ_singleton_one hn]
      simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat]; norm_num
    rw [Set.singleton_union] at hq_pair
    exact hq_pair.symm.trans_le (measureReal_mono hpair)

end LmaBNDS

section TheoremGCSL

private lemma eventually_optTypeTwoError_le_of_good_aux {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] {b : ℝ} (hb : 1 < b) {p q : ∀ n, Measure (X n)}
    (hp : ∀ᶠ n in atTop, IsProbabilityMeasure (p n))
    (hq : ∀ᶠ n in atTop, IsProbabilityMeasure (q n))
    {τ η : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hη : 0 < η)
    (hkl : ∀ᶠ n in atTop, klDiv (p n) (q n) ≠ ∞)
    (hD : Tendsto (fun n ↦ klDivBase b (p n) (q n)) atTop atTop)
    (hgood : ∀ ξ > 0, ∃ δ : ℕ → ℝ,
      isKLGood b p q δ (fun _ ↦ τ) ∧ ∀ᶠ n in atTop, δ n < ξ * klDivBase b (p n) (q n)) :
    ∀ᶠ n in atTop,
      optTypeTwoError (p n) (q n) τ ≤ 2 * b ^ (-((1 - η) * klDivBase b (p n) (q n))) := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  let ξ : ℝ := min η (τ * η / (2 * (1 - τ)))
  have hξ_pos : 0 < ξ := lt_min hη (div_pos (mul_pos hτ0 hη) (mul_pos two_pos (sub_pos.mpr hτ1)))
  have hξ_le_η : ξ ≤ η := min_le_left _ _
  have hξ_le_frac : ξ ≤ τ * η / (2 * (1 - τ)) := min_le_right _ _
  obtain ⟨δ, hgood_δ, hδ_lt⟩ := hgood ξ hξ_pos
  filter_upwards [hp, hq, hgood_δ.eventually, hδ_lt, hkl, (tendsto_atTop.mp hD) 1] with
    n hpn hqn hn_good hn_δ hkl_n hn_D1
  have : IsProbabilityMeasure (p n) := hpn
  have : IsProbabilityMeasure (q n) := hqn
  have hn_D : 0 < klDivBase b (p n) (q n) := lt_of_lt_of_le zero_lt_one hn_D1
  let A := klTypicalSet b (p n) (q n) (δ n)
  let D := klDivBase b (p n) (q n)
  have hA_meas : MeasurableSet A := measurableSet_klTypicalSet b (p n) (q n) (δ n)
  have hqA : (q n).real A ≤ b ^ (-((1 - η) * D)) := by
    refine (measureReal_klTypicalSet_le hb (p n) (q n) (δ n)).trans ?_
    refine Real.rpow_le_rpow_of_exponent_le hb.le ?_
    have hδη : δ n ≤ η * D := hn_δ.le.trans (mul_le_mul_of_nonneg_right hξ_le_η hn_D.le)
    linarith
  rcases lt_or_eq_of_le hn_good with hlt | heq
  · have hsum := measureReal_add_measureReal_compl (μ := p n) hA_meas
    rw [probReal_univ] at hsum
    have hBp : (p n).real Aᶜ < τ := by linarith
    have hopt := optTypeTwoError_le_of_lt (q := q n) hA_meas hBp
    exact hopt.trans (hqA.trans (le_mul_of_one_le_left
      (Real.rpow_pos_of_pos hb_pos _).le one_le_two))
  · let E : Set (X n) :=
      {x ∈ Aᶜ | (p n).rnDeriv (q n) x ≠ 0 ∧ (p n).rnDeriv (q n) x ≠ ∞ ∧
        (1 - η) * D < Real.logb b ((p n).rnDeriv (q n) x).toReal}
    have hrn := Measure.measurable_rnDeriv (p n) (q n)
    have hE_meas : MeasurableSet E :=
      hA_meas.compl.inter ((hrn (measurableSet_singleton 0)).compl.inter
        ((hrn (measurableSet_singleton ∞)).compl.inter
          (measurableSet_lt measurable_const (hrn.ennreal_toReal.log.div_const (Real.log b)))))
    have hE_pos : 0 < (p n).real E := by
      by_contra hE_le
      have hE0 : (p n).real E = 0 := le_antisymm (not_lt.mp hE_le) ENNReal.toReal_nonneg
      have hE_null : p n E = 0 := (measureReal_eq_zero_iff (measure_ne_top (p n) E)).mp hE0
      obtain ⟨hpq, hint⟩ := klDiv_ne_top_iff.mp hkl_n
      have hintZ : Integrable (fun x ↦ Real.logb b ((p n).rnDeriv (q n) x).toReal) (p n) :=
        (hint.div_const (Real.log b)).congr (.of_forall fun _ ↦ rfl)
      have hae_notE : ∀ᵐ x ∂p n, x ∉ E := ae_iff.mpr (by simpa using hE_null)
      have hae_Z : ∀ᵐ x ∂p n,
          Real.logb b ((p n).rnDeriv (q n) x).toReal ≤
            A.indicator (fun _ ↦ (1 + ξ) * D) x + Aᶜ.indicator (fun _ ↦ (1 - η) * D) x := by
        filter_upwards [hae_notE, Measure.rnDeriv_pos hpq,
          hpq.ae_le (Measure.rnDeriv_lt_top (p n) (q n))] with x hxE hx_pos hx_lt
        by_cases hxA : x ∈ A
        · simp only [Set.indicator_of_mem hxA,
            Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hxA), add_zero]
          exact hxA.2.2.2.trans (by nlinarith)
        · have hxAc : x ∈ Aᶜ := hxA
          simp only [Set.indicator_of_notMem hxA, Set.indicator_of_mem hxAc, zero_add]
          by_contra hnot
          exact hxE ⟨hxAc, hx_pos.ne', hx_lt.ne, lt_of_not_ge hnot⟩
      have hint_rhs : Integrable (fun x ↦
          A.indicator (fun _ ↦ (1 + ξ) * D) x + Aᶜ.indicator (fun _ ↦ (1 - η) * D) x) (p n) :=
        ((integrable_const _).indicator hA_meas).add
          ((integrable_const _).indicator hA_meas.compl)
      have hint_mono := integral_mono_ae hintZ hint_rhs hae_Z
      rw [← klDivBase_eq_integral_logb hpq (by simp),
        integral_add ((integrable_const _).indicator hA_meas)
          ((integrable_const _).indicator hA_meas.compl),
        integral_indicator hA_meas, integral_indicator hA_meas.compl, setIntegral_const,
        setIntegral_const, smul_eq_mul, smul_eq_mul] at hint_mono
      have hsum := measureReal_add_measureReal_compl (μ := p n) hA_meas
      rw [probReal_univ] at hsum
      have hpA : (p n).real A = 1 - τ := heq.symm
      have hpAc : (p n).real Aᶜ = τ := by linarith
      rw [hpA, hpAc] at hint_mono
      have h1τ : 0 < 1 - τ := sub_pos.mpr hτ1
      have hξ_mul : (1 - τ) * ξ ≤ τ * η / 2 := by
        calc
          (1 - τ) * ξ ≤ (1 - τ) * (τ * η / (2 * (1 - τ))) :=
            mul_le_mul_of_nonneg_left hξ_le_frac h1τ.le
          _ = τ * η / 2 := by field_simp [h1τ.ne']
      have hcoef : (1 - τ) * ((1 + ξ) * D) + τ * ((1 - η) * D) ≤ (1 - τ * η / 2) * D := by
        have : (1 - τ) * ((1 + ξ) * D) + τ * ((1 - η) * D) =
            (1 + (1 - τ) * ξ - τ * η) * D := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by linarith) hn_D.le
      have hlt_D : (1 - τ * η / 2) * D < D := by
        have hpos : 0 < τ * η / 2 := div_pos (mul_pos hτ0 hη) two_pos
        nlinarith
      linarith
    have hdisj : Disjoint A E := Set.disjoint_left.mpr fun _ hxA hxE ↦ hxE.1 hxA
    have hp_union : (p n).real (A ∪ E) = (p n).real A + (p n).real E :=
      measureReal_union hdisj hE_meas
    have hsum_union := measureReal_add_measureReal_compl (μ := p n) (hA_meas.union hE_meas)
    rw [probReal_univ] at hsum_union
    have hBp_lt : (p n).real (A ∪ E)ᶜ < τ := by linarith
    have hqE : (q n).real E ≤ b ^ (-((1 - η) * D)) := by
      have hc_pos : 0 < b ^ ((1 - η) * D) := Real.rpow_pos_of_pos hb_pos _
      have hmul : ENNReal.ofReal (b ^ ((1 - η) * D)) * q n E ≤ p n E :=
        (setLIntegral_const _ _).symm.trans_le <|
          (setLIntegral_mono' hE_meas fun _ hx ↦
            (ENNReal.ofReal_le_iff_le_toReal hx.2.2.1).mpr
              ((Real.le_logb_iff_rpow_le hb
                (ENNReal.toReal_pos hx.2.1 hx.2.2.1)).mp hx.2.2.2.le)).trans
            (Measure.setLIntegral_rnDeriv_le _)
      have hqE_enn : q n E ≤ ENNReal.ofReal (b ^ (-((1 - η) * D))) := by
        calc
          q n E = (ENNReal.ofReal (b ^ ((1 - η) * D)))⁻¹ *
              (ENNReal.ofReal (b ^ ((1 - η) * D)) * q n E) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel
              (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top, one_mul]
          _ ≤ (ENNReal.ofReal (b ^ ((1 - η) * D)))⁻¹ * 1 :=
            mul_le_mul_right (hmul.trans prob_le_one) _
          _ = ENNReal.ofReal (b ^ (-((1 - η) * D))) := by
            rw [mul_one, Real.rpow_neg hb_pos.le, ENNReal.ofReal_inv_of_pos hc_pos]
      exact ENNReal.toReal_le_of_le_ofReal (Real.rpow_pos_of_pos hb_pos _).le hqE_enn
    have hopt := optTypeTwoError_le_of_lt (q := q n) (hA_meas.union hE_meas) hBp_lt
    exact hopt.trans ((measureReal_union_le A E).trans (by linarith))

/-- Eventual exponential upper bound for `optTypeTwoError` under strict `α < τ` for any
`0 < τ < 1` and `η > 0`. -/
theorem eventually_optTypeTwoError_le_of_good {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {b : ℝ} (hb : 1 < b) {p q : ∀ n, Measure (X n)}
    [∀ n, IsProbabilityMeasure (p n)] [∀ n, IsProbabilityMeasure (q n)]
    {τ η : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hη : 0 < η)
    (hkl : ∀ᶠ n in atTop, klDiv (p n) (q n) ≠ ∞)
    (hD : Tendsto (fun n ↦ klDivBase b (p n) (q n)) atTop atTop)
    (hgood : ∀ ξ > 0, ∃ δ : ℕ → ℝ,
      isKLGood b p q δ (fun _ ↦ τ) ∧ ∀ᶠ n in atTop, δ n < ξ * klDivBase b (p n) (q n)) :
    ∀ᶠ n in atTop,
      optTypeTwoError (p n) (q n) τ ≤ 2 * b ^ (-((1 - η) * klDivBase b (p n) (q n))) :=
  eventually_optTypeTwoError_le_of_good_aux hb (.of_forall inferInstance)
    (.of_forall inferInstance) hτ0 hτ1 hη hkl hD hgood

/-- Positive eventual lower bound on `optTypeTwoError` in Theorem (`thm:GCSL`) when
`0 < τ < 1 / 2`. -/
theorem optTypeTwoError_pos_eventually {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {b : ℝ} (hb : 1 < b) {p q : ∀ n, Measure (X n)}
    [∀ n, IsProbabilityMeasure (p n)] [∀ n, IsFiniteMeasure (q n)]
    {δ : ℕ → ℝ} {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2)
    (hgood : isKLGood b p q δ (fun _ ↦ τ))
    (hkl : ∀ᶠ n in atTop, klDiv (p n) (q n) ≠ ∞) :
    ∀ᶠ n in atTop, 0 < optTypeTwoError (p n) (q n) τ := by
  filter_upwards [lma_bnds_lower hb hτ0 hgood hkl] with n hlo
  have hcoef : 0 < 1 - τ - τ := by linarith
  exact (mul_pos hcoef (Real.rpow_pos_of_pos (zero_lt_one.trans hb) _)).trans_le hlo

private lemma tendsto_neg_logb_optTypeTwoError_of_bounds {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] {b : ℝ} (hb : 1 < b) {p q : ∀ n, Measure (X n)}
    {τ ε₀ : ℝ} (hτ0 : 0 < τ) (hε₀ : 0 < ε₀) (hsum : ε₀ + τ < 1)
    (hp : ∀ᶠ n in atTop, IsProbabilityMeasure (p n))
    (hq : ∀ᶠ n in atTop, IsProbabilityMeasure (q n))
    (hkl : ∀ᶠ n in atTop, klDiv (p n) (q n) ≠ ∞)
    (hD : Tendsto (fun n ↦ klDivBase b (p n) (q n)) atTop atTop)
    (hgood_lo : ∀ ξ > 0, ∃ δ : ℕ → ℝ,
      isKLGood b p q δ (fun _ ↦ ε₀) ∧ ∀ᶠ n in atTop, δ n < ξ * klDivBase b (p n) (q n))
    (hgood_hi : ∀ ξ > 0, ∃ δ : ℕ → ℝ,
      isKLGood b p q δ (fun _ ↦ τ) ∧ ∀ᶠ n in atTop, δ n < ξ * klDivBase b (p n) (q n)) :
    Tendsto (fun n ↦
      (-Real.logb b (optTypeTwoError (p n) (q n) τ) - klDivBase b (p n) (q n)) /
        klDivBase b (p n) (q n)) atTop (𝓝 0) := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hb_ne : b ≠ 1 := hb.ne'
  rw [Metric.tendsto_atTop]
  intro η hη
  have hη2 : 0 < η / 2 := half_pos hη
  obtain ⟨δ, hgood_δ, hδ_lt⟩ := hgood_lo (η / 2) hη2
  have hhi := eventually_optTypeTwoError_le_of_good_aux hb hp hq hτ0 (by linarith) hη2 hkl hD
    hgood_hi
  let c₀ : ℝ := 1 - ε₀ - τ
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; linarith
  have hbound_lo : ∀ᶠ n in atTop, c₀ * b ^ (-(klDivBase b (p n) (q n) + δ n)) ≤
      optTypeTwoError (p n) (q n) τ := by
    filter_upwards [hp, hq, hgood_δ.eventually, hkl] with n hpn hqn hn hkl_n
    have : IsProbabilityMeasure (p n) := hpn
    have : IsProbabilityMeasure (q n) := hqn
    exact le_optTypeTwoError_of_le_klTypicalSet hb hkl_n hτ0 hn
  have hD_lo : ∀ᶠ n in atTop, (2 / η) * (|Real.logb b c₀| + 1) ≤ klDivBase b (p n) (q n) :=
    (tendsto_atTop.mp hD) _
  have hD_hi : ∀ᶠ n in atTop, (2 / η) * (|Real.logb b 2| + 1) ≤ klDivBase b (p n) (q n) :=
    (tendsto_atTop.mp hD) _
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    hbound_lo.and (hδ_lt.and (hhi.and (hD_lo.and (hD_hi.and ((tendsto_atTop.mp hD) 1)))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hlo_n, hδ_n, hhi_n, hD1, hD2, hD_ge1⟩ := hN n hn
  have hD_pos : 0 < klDivBase b (p n) (q n) := lt_of_lt_of_le zero_lt_one hD_ge1
  have hβ_pos : 0 < optTypeTwoError (p n) (q n) τ :=
    (mul_pos hc₀_pos (Real.rpow_pos_of_pos hb_pos _)).trans_le hlo_n
  have hlog_lo : Real.logb b c₀ - (klDivBase b (p n) (q n) + δ n) ≤
      Real.logb b (optTypeTwoError (p n) (q n) τ) := by
    have hmul_pos : 0 < c₀ * b ^ (-(klDivBase b (p n) (q n) + δ n)) :=
      mul_pos hc₀_pos (Real.rpow_pos_of_pos hb_pos _)
    have hlog := Real.logb_le_logb_of_le hb hmul_pos hlo_n
    rwa [Real.logb_mul hc₀_pos.ne' (Real.rpow_pos_of_pos hb_pos _).ne',
      Real.logb_rpow hb_pos hb_ne, ← sub_eq_add_neg] at hlog
  have hlog_hi : Real.logb b (optTypeTwoError (p n) (q n) τ) ≤
      Real.logb b 2 - (1 - η / 2) * klDivBase b (p n) (q n) := by
    have hlog := Real.logb_le_logb_of_le hb hβ_pos hhi_n
    rwa [Real.logb_mul two_pos.ne' (Real.rpow_pos_of_pos hb_pos _).ne',
      Real.logb_rpow hb_pos hb_ne, ← sub_eq_add_neg] at hlog
  have hneg_lo : -Real.logb b c₀ < (η / 2) * klDivBase b (p n) (q n) := by
    have h1 : -Real.logb b c₀ ≤ |Real.logb b c₀| := neg_le_abs _
    have h2 : |Real.logb b c₀| + 1 ≤ (η / 2) * klDivBase b (p n) (q n) := by
      have := mul_le_mul_of_nonneg_left hD1 hη2.le
      have h_eq : (η / 2) * ((2 / η) * (|Real.logb b c₀| + 1)) = |Real.logb b c₀| + 1 := by
        field_simp [hη.ne']
      linarith
    linarith
  have hneg_hi : Real.logb b 2 < (η / 2) * klDivBase b (p n) (q n) := by
    have h1 : Real.logb b 2 ≤ |Real.logb b 2| := le_abs_self _
    have h2 : |Real.logb b 2| + 1 ≤ (η / 2) * klDivBase b (p n) (q n) := by
      have := mul_le_mul_of_nonneg_left hD2 hη2.le
      have h_eq : (η / 2) * ((2 / η) * (|Real.logb b 2| + 1)) = |Real.logb b 2| + 1 := by
        field_simp [hη.ne']
      linarith
    linarith
  have hnum_ub : -Real.logb b (optTypeTwoError (p n) (q n) τ) - klDivBase b (p n) (q n) <
      η * klDivBase b (p n) (q n) := by linarith
  have hnum_lb : -(η * klDivBase b (p n) (q n)) <
      -Real.logb b (optTypeTwoError (p n) (q n) τ) - klDivBase b (p n) (q n) := by linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hD_pos, div_lt_iff₀ hD_pos, abs_lt]
  exact ⟨hnum_lb, hnum_ub⟩

/-- **Generalized Chernoff–Stein Lemma (`thm:GCSL`)**: for `1 < b`, `0 < τ < 1 / 2`, finite
divergences `klDiv (p n) (q n) ≠ ∞`, diverging `D_n → ∞`, and `τ`-good families with arbitrarily
small linear tolerance `δ_n < ξ D_n`, `(-log_b β_τ^[n] - D_n) / D_n → 0`. -/
theorem generalized_chernoff_stein_tendsto {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {b : ℝ} (hb : 1 < b) {p q : ∀ n, Measure (X n)}
    [∀ n, IsProbabilityMeasure (p n)] [∀ n, IsProbabilityMeasure (q n)]
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2)
    (hkl : ∀ᶠ n in atTop, klDiv (p n) (q n) ≠ ∞)
    (hD : Tendsto (fun n ↦ klDivBase b (p n) (q n)) atTop atTop)
    (hgood : ∀ ξ > 0, ∃ δ : ℕ → ℝ,
      isKLGood b p q δ (fun _ ↦ τ) ∧ ∀ᶠ n in atTop, δ n < ξ * klDivBase b (p n) (q n)) :
    Tendsto (fun n ↦
      (-Real.logb b (optTypeTwoError (p n) (q n) τ) - klDivBase b (p n) (q n)) /
        klDivBase b (p n) (q n)) atTop (𝓝 0) :=
  tendsto_neg_logb_optTypeTwoError_of_bounds hb hτ0 hτ0 (by linarith)
    (.of_forall inferInstance) (.of_forall inferInstance) hkl hD hgood hgood

/-- Little-o form of the Generalized Chernoff–Stein Lemma (`thm:GCSL`):
`-log_b β_τ^[n] - D_n = o(D_n)`. -/
theorem generalized_chernoff_stein_isLittleO {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {b : ℝ} (hb : 1 < b) {p q : ∀ n, Measure (X n)}
    [∀ n, IsProbabilityMeasure (p n)] [∀ n, IsProbabilityMeasure (q n)]
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2)
    (hkl : ∀ᶠ n in atTop, klDiv (p n) (q n) ≠ ∞)
    (hD : Tendsto (fun n ↦ klDivBase b (p n) (q n)) atTop atTop)
    (hgood : ∀ ξ > 0, ∃ δ : ℕ → ℝ,
      isKLGood b p q δ (fun _ ↦ τ) ∧ ∀ᶠ n in atTop, δ n < ξ * klDivBase b (p n) (q n)) :
    (fun n ↦ -Real.logb b (optTypeTwoError (p n) (q n) τ) - klDivBase b (p n) (q n))
      =o[atTop] fun n ↦ klDivBase b (p n) (q n) := by
  have htend := generalized_chernoff_stein_tendsto hb hτ0 hτ1 hkl hD hgood
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp htend c hc),
    (tendsto_atTop.mp hD) 1] with n hn hD1
  have hD_pos : 0 < klDivBase b (p n) (q n) := lt_of_lt_of_le zero_lt_one hD1
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hD_pos, div_lt_iff₀ hD_pos] at hn
  simpa [Real.norm_eq_abs, abs_of_pos hD_pos] using hn.le

/-- Ratio form of the Generalized Chernoff–Stein Lemma (`thm:GCSL`):
`-log_b β_τ^[n] / D_n → 1`. -/
theorem tendsto_neg_logb_optTypeTwoError_div_klDivBase
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {b : ℝ} (hb : 1 < b) {p q : ∀ n, Measure (X n)}
    [∀ n, IsProbabilityMeasure (p n)] [∀ n, IsProbabilityMeasure (q n)]
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2)
    (hkl : ∀ᶠ n in atTop, klDiv (p n) (q n) ≠ ∞)
    (hD : Tendsto (fun n ↦ klDivBase b (p n) (q n)) atTop atTop)
    (hgood : ∀ ξ > 0, ∃ δ : ℕ → ℝ,
      isKLGood b p q δ (fun _ ↦ τ) ∧ ∀ᶠ n in atTop, δ n < ξ * klDivBase b (p n) (q n)) :
    Tendsto (fun n ↦
      -Real.logb b (optTypeTwoError (p n) (q n) τ) / klDivBase b (p n) (q n))
      atTop (𝓝 1) := by
  have htend := (generalized_chernoff_stein_tendsto hb hτ0 hτ1 hkl hD hgood).add
    (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at htend
  refine htend.congr' <| ((tendsto_atTop.mp hD) 1).mono fun n hn ↦ ?_
  have hD_ne : klDivBase b (p n) (q n) ≠ 0 := (lt_of_lt_of_le zero_lt_one hn).ne'
  field_simp [hD_ne]; ring

/-- Remark after Theorem (`thm:GCSL`): a single `τ`-good family `δ` satisfying `δ n / D_n → 0`
implies the Generalized Chernoff–Stein Lemma. -/
theorem generalized_chernoff_stein_of_isLittleO {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {b : ℝ} (hb : 1 < b) {p q : ∀ n, Measure (X n)}
    [∀ n, IsProbabilityMeasure (p n)] [∀ n, IsProbabilityMeasure (q n)]
    {δ : ℕ → ℝ} {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2)
    (hkl : ∀ᶠ n in atTop, klDiv (p n) (q n) ≠ ∞)
    (hD : Tendsto (fun n ↦ klDivBase b (p n) (q n)) atTop atTop)
    (hgood : isKLGood b p q δ (fun _ ↦ τ))
    (hδ : Tendsto (fun n ↦ δ n / klDivBase b (p n) (q n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦
      (-Real.logb b (optTypeTwoError (p n) (q n) τ) - klDivBase b (p n) (q n)) /
        klDivBase b (p n) (q n)) atTop (𝓝 0) := by
  refine generalized_chernoff_stein_tendsto hb hτ0 hτ1 hkl hD fun ξ hξ ↦ ⟨δ, hgood, ?_⟩
  filter_upwards [(tendsto_order.mp hδ).2 ξ hξ, (tendsto_atTop.mp hD) 1] with n hn hD1
  exact (div_lt_iff₀ (lt_of_lt_of_le zero_lt_one hD1)).mp hn

/-- Little-o formulation of the remark after Theorem (`thm:GCSL`). -/
theorem generalized_chernoff_stein_isLittleO_of_isLittleO {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] {b : ℝ} (hb : 1 < b) {p q : ∀ n, Measure (X n)}
    [∀ n, IsProbabilityMeasure (p n)] [∀ n, IsProbabilityMeasure (q n)]
    {δ : ℕ → ℝ} {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2)
    (hkl : ∀ᶠ n in atTop, klDiv (p n) (q n) ≠ ∞)
    (hD : Tendsto (fun n ↦ klDivBase b (p n) (q n)) atTop atTop)
    (hgood : isKLGood b p q δ (fun _ ↦ τ))
    (hδ : δ =o[atTop] fun n ↦ klDivBase b (p n) (q n)) :
    (fun n ↦ -Real.logb b (optTypeTwoError (p n) (q n) τ) - klDivBase b (p n) (q n))
      =o[atTop] fun n ↦ klDivBase b (p n) (q n) := by
  refine generalized_chernoff_stein_isLittleO hb hτ0 hτ1 hkl hD fun ξ hξ ↦ ⟨δ, hgood, ?_⟩
  filter_upwards [hδ.def (half_pos hξ), (tendsto_atTop.mp hD) 1] with n hn hD1
  have hD_pos : 0 < klDivBase b (p n) (q n) := lt_of_lt_of_le zero_lt_one hD1
  have hle : δ n ≤ (ξ / 2) * klDivBase b (p n) (q n) := by
    have := (le_abs_self (δ n)).trans hn
    simpa [Real.norm_eq_abs, abs_of_pos hD_pos] using this
  exact hle.trans_lt (by nlinarith)

/-- Extended `τ ∈ (0, 1)` Generalized Chernoff–Stein Lemma assuming eventual probability measures
and `ε₀`-good families for all `ε₀ > 0`. -/
theorem generalized_chernoff_stein_of_Ioo_eventually {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] {b : ℝ} (hb : 1 < b) {p q : ∀ n, Measure (X n)}
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hp : ∀ᶠ n in atTop, IsProbabilityMeasure (p n))
    (hq : ∀ᶠ n in atTop, IsProbabilityMeasure (q n))
    (hkl : ∀ᶠ n in atTop, klDiv (p n) (q n) ≠ ∞)
    (hD : Tendsto (fun n ↦ klDivBase b (p n) (q n)) atTop atTop)
    (hgood : ∀ ξ > 0, ∀ ε₀ > 0, ∃ δ : ℕ → ℝ,
      isKLGood b p q δ (fun _ ↦ ε₀) ∧ ∀ᶠ n in atTop, δ n < ξ * klDivBase b (p n) (q n)) :
    Tendsto (fun n ↦
      (-Real.logb b (optTypeTwoError (p n) (q n) τ) - klDivBase b (p n) (q n)) /
        klDivBase b (p n) (q n)) atTop (𝓝 0) := by
  let ε₀ : ℝ := min τ ((1 - τ) / 2)
  have hε₀ : 0 < ε₀ := lt_min hτ0 (half_pos (sub_pos.mpr hτ1))
  have hsum : ε₀ + τ < 1 := by
    have : ε₀ ≤ (1 - τ) / 2 := min_le_right _ _
    linarith
  have hgood_τ : ∀ ξ > 0, ∃ δ : ℕ → ℝ,
      isKLGood b p q δ (fun _ ↦ τ) ∧ ∀ᶠ n in atTop, δ n < ξ * klDivBase b (p n) (q n) := by
    intro ξ hξ
    obtain ⟨δ, hδ_good, hδ_lt⟩ := hgood ξ hξ ε₀ hε₀
    refine ⟨δ, ?_, hδ_lt⟩
    rw [isKLGood_iff] at hδ_good ⊢
    filter_upwards [hδ_good] with n hn
    linarith [min_le_left τ ((1 - τ) / 2)]
  exact tendsto_neg_logb_optTypeTwoError_of_bounds hb hτ0 hε₀ hsum hp hq hkl hD
    (fun ξ hξ ↦ hgood ξ hξ ε₀ hε₀) hgood_τ

/-- Extended `τ ∈ (0, 1)` Generalized Chernoff–Stein Lemma when `ε₀`-good families with
arbitrarily small linear tolerance exist for all `ε₀ > 0`. -/
theorem generalized_chernoff_stein_of_Ioo {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {b : ℝ} (hb : 1 < b) {p q : ∀ n, Measure (X n)}
    [∀ n, IsProbabilityMeasure (p n)] [∀ n, IsProbabilityMeasure (q n)]
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hkl : ∀ᶠ n in atTop, klDiv (p n) (q n) ≠ ∞)
    (hD : Tendsto (fun n ↦ klDivBase b (p n) (q n)) atTop atTop)
    (hgood : ∀ ξ > 0, ∀ ε₀ > 0, ∃ δ : ℕ → ℝ,
      isKLGood b p q δ (fun _ ↦ ε₀) ∧ ∀ᶠ n in atTop, δ n < ξ * klDivBase b (p n) (q n)) :
    Tendsto (fun n ↦
      (-Real.logb b (optTypeTwoError (p n) (q n) τ) - klDivBase b (p n) (q n)) /
        klDivBase b (p n) (q n)) atTop (𝓝 0) :=
  generalized_chernoff_stein_of_Ioo_eventually hb hτ0 hτ1 (.of_forall inferInstance)
    (.of_forall inferInstance) hkl hD hgood

/-- **I.i.d. Chernoff–Stein Corollary** (Section IV, `sec:Main`): for i.i.d. product laws
`(p₁^n, q₁^n)` with finite positive KL divergence `0 < D_b(p₁ ‖ q₁)` (`b > 1`), the optimal
Type-II error exponent satisfies `-n⁻¹ log_b β_τ^[n] → D_b(p₁ ‖ q₁)` for every `τ ∈ (0, 1)`. -/
theorem iid_chernoff_stein {α : Type*} [MeasurableSpace α] {b : ℝ} (hb : 1 < b)
    {p₁ q₁ : Measure α} [IsProbabilityMeasure p₁] [IsProbabilityMeasure q₁]
    (hD : 0 < klDivBase b p₁ q₁) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    Tendsto (fun n : ℕ ↦
      -Real.logb b (optTypeTwoError (Measure.pi fun _ : Fin n ↦ p₁)
        (Measure.pi fun _ : Fin n ↦ q₁) τ) / (n : ℝ))
      atTop (𝓝 (klDivBase b p₁ q₁)) := by
  let P : ∀ n : ℕ, Measure (Fin n → α) := fun n ↦ Measure.pi fun _ : Fin n ↦ p₁
  let Q : ∀ n : ℕ, Measure (Fin n → α) := fun n ↦ Measure.pi fun _ : Fin n ↦ q₁
  have hkl₁ : klDiv p₁ q₁ ≠ ∞ := by
    intro htop
    have : klDivBase b p₁ q₁ = 0 := by simp [klDivBase_def, htop]
    linarith
  have hkl : ∀ᶠ n in atTop, klDiv (P n) (Q n) ≠ ∞ :=
    .of_forall fun n ↦ by
      rw [klDiv_pi_const]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hkl₁
  have hD_tend : Tendsto (fun n ↦ klDivBase b (P n) (Q n)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hD).congr fun n ↦
      (klDivBase_pi_const b p₁ q₁ n).symm
  have hgood : ∀ ξ > 0, ∀ ε₀ > 0, ∃ δ : ℕ → ℝ,
      isKLGood b P Q δ (fun _ ↦ ε₀) ∧ ∀ᶠ n in atTop, δ n < ξ * klDivBase b (P n) (Q n) := by
    intro ξ hξ ε₀ hε₀
    let ξ' : ℝ := (ξ / 2) * klDivBase b p₁ q₁
    have hξ' : 0 < ξ' := mul_pos (half_pos hξ) hD
    refine ⟨fun n ↦ (n : ℝ) * ξ', isKLGood_iid_linear b hkl₁ hξ' hε₀, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [klDivBase_pi_const]
    dsimp only [ξ']
    nlinarith [mul_pos hn_pos hD]
  have hmain := (generalized_chernoff_stein_of_Ioo hb hτ0 hτ1 hkl hD_tend hgood).mul_const
    (klDivBase b p₁ q₁) |>.add (tendsto_const_nhds (x := klDivBase b p₁ q₁))
  rw [zero_mul, zero_add] at hmain
  refine hmain.congr' <| (eventually_gt_atTop 0).mono fun n hn ↦ ?_
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  dsimp only [Function.comp_apply, P, Q]
  rw [klDivBase_pi_const]
  field_simp [hn_ne, hD.ne']; ring

end TheoremGCSL

end Papers.arxiv_2501_12066
