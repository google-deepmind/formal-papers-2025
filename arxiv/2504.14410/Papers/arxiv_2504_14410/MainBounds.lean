module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ly, Emina Soljanin, "On the
   Redundancy of Function-Correcting Codes over Finite Fields", arXiv:2504.14410 (v4),
   https://arxiv.org/abs/2504.14410v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryBCH
public import PaperLib.InformationTheory.Coding.FunctionCorrecting
public import Mathlib.Algebra.Field.ZMod

/-!
# Redundancy Bounds for Function-Correcting Codes over Finite Fields

This module formalizes Section 3 of Hoang Ly and Emina Soljanin, *On the Redundancy of
Function-Correcting Codes over Finite Fields* (`arXiv:2504.14410v4`, 2025), establishing
lower and upper bounds on the optimal redundancy `TauCeti.optimalFCCRedundancy f t` of
`(f, t)`-function-correcting codes over finite fields under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_14410.theorem1_binary_lower_bound`,
  `Papers.arxiv_2504_14410.theorem1_binary_upper_bound`,
  `Papers.arxiv_2504_14410.theorem1_binary_redundancy_bounds`: two-sided binary FCC
  redundancy bounds
  $2t \le r_f(k, t) < t \log_2(2k) / (1 - (t / k) \log_2 \mathrm{e})$ for $k \ge 2$, $t \ge 1$,
  and $(t / k) \log_2 \mathrm{e} < 1$.
* `Papers.arxiv_2504_14410.theorem2_finite_field_lower_bound`,
  `Papers.arxiv_2504_14410.theorem2_finite_field_eq_of_le_card`,
  `Papers.arxiv_2504_14410.theorem2_finite_field_bounds`: general finite-field lower bound
  $2t \le r_f(k, t)$ and large-field MDS equality $r_f(k, t) = 2t$ whenever $q \ge k + 2t$.
* `Papers.arxiv_2504_14410.section3_log_ineq`,
  `Papers.arxiv_2504_14410.conjecture1_all_fields_of_moderate_fields`: comparison inequality
  $2t \le t \log_2(2k) < t \log_2(2k) / (1 - (t / k) \log_2 \mathrm{e})$ and reduction of the
  all-fields upper bound to `TauCeti.ModerateFieldFCCConjecture`.
* `Papers.arxiv_2504_14410.errata_theorem1_counterexample_k2_t2`,
  `Papers.arxiv_2504_14410.errata_theorem1_counterexample_k2_t0`,
  `Papers.arxiv_2504_14410.errata_conjecture1_counterexample_k2_t2_q3`,
  `Papers.arxiv_2504_14410.errata_conjecture1_counterexample_k2_t2_q7`,
  `Papers.arxiv_2504_14410.errata_not_unconstrained_conjecture`: explicit counterexamples over
  `ZMod 2`, `ZMod 3`, and `ZMod 7` demonstrating why the omitted hypotheses $t \ge 1$ and
  $(t / k) \log_2 \mathrm{e} < 1$ are required.

## Source correspondence

* `ISTC.tex` (`arXiv:2504.14410v4`, Section 3):
  `\label{theo:bound_binary}` (Theorem 1),
  `\label{thm:bound_finite_field}` (Theorem 2),
  Section 3.3 logarithmic comparison and Conjecture 1.

## Formalization Notes

* In `ISTC.tex` (`arXiv:2504.14410v4`), Theorem 1 and Section 3.3 (including Conjecture 1) state
  the upper bound
  $r_f(k, t) < t \log_2(2k) / (1 - (t / k) \log_2 \mathrm{e})$ assuming only $k \ge 2$ and
  $|\mathrm{Im}(f)| \ge 2$, omitting both $t \ge 1$ and $(t / k) \log_2 \mathrm{e} < 1$.
  At $k = 2, t = 0$ over $\mathbb{F}_2$, both sides equal $0$ so the strict inequality fails;
  at $k = 2, t = 2$ over $\mathbb{F}_2$, $\mathbb{F}_3$, and $\mathbb{F}_7$,
  $(t / k) \log_2 \mathrm{e} = \log_2 \mathrm{e} > 1$ makes the right-hand side negative while
  $r_f(2, 2) \ge 4$.
-/

public section

namespace Papers.arxiv_2504_14410

local instance instFactPrimeTwoPaperMain : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instFactPrimeThreePaperMain : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance instFactPrimeSevenPaperMain : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-! ### Bounds on FCC over the binary field -/

section BinaryBounds

/-- Lower bound on binary FCC redundancy: for any function `f : (Fin k → ZMod 2) → Y` taking at
least two distinct values, every `(f, t)`-FCC has redundancy at least `2 * t`. -/
theorem theorem1_binary_lower_bound {k : ℕ} {Y : Type*}
    (f : (Fin k → ZMod 2) → Y) (t : ℕ) (hf : 2 ≤ (Set.range f).ncard) :
    2 * t ≤ TauCeti.optimalFCCRedundancy f t :=
  TauCeti.two_mul_le_optimalFCCRedundancy f t hf

/-- Repaired upper bound on binary FCC redundancy: for `2 ≤ k`, `1 ≤ t`,
`(t : ℝ) / k * Real.logb 2 (Real.exp 1) < 1`, and `2 ≤ (Set.range f).ncard`, the optimal binary
FCC redundancy satisfies
`optimalFCCRedundancy f t < t * Real.logb 2 (2 * k) / (1 - (t : ℝ) / k * Real.logb 2 (Real.exp 1))`.
-/
theorem theorem1_binary_upper_bound {k t : ℕ} {Y : Type*}
    (f : (Fin k → ZMod 2) → Y) (hk : 2 ≤ k) (ht : 1 ≤ t)
    (hlog : (t : ℝ) / k * Real.logb 2 (Real.exp 1) < 1) :
    (TauCeti.optimalFCCRedundancy f t : ℝ) <
      t * Real.logb 2 (2 * k) / (1 - (t : ℝ) / k * Real.logb 2 (Real.exp 1)) := by
  obtain ⟨r, c, hsys, hdist, hr⟩ :=
    TauCeti.exists_systematic_binary_code_redundancy_lt k t hk ht hlog
  have hfcc : TauCeti.IsFunctionCorrectingCode f t c :=
    (TauCeti.isFunctionCorrectingCode_iff f t c).mpr
      ⟨(TauCeti.isSystematicEncoder_def ⇑c).mpr hsys,
        fun u₁ u₂ hfu ↦ hdist u₁ u₂ fun h ↦ hfu (congrArg f h)⟩
  exact lt_of_le_of_lt (Nat.cast_le.mpr (TauCeti.optimalFCCRedundancy_le hfcc)) hr

/-- Combined two-sided redundancy bound for binary FCCs under `2 ≤ k`, `1 ≤ t`,
`(t : ℝ) / k * Real.logb 2 (Real.exp 1) < 1`, and `2 ≤ (Set.range f).ncard`. -/
theorem theorem1_binary_redundancy_bounds {k t : ℕ} {Y : Type*}
    (f : (Fin k → ZMod 2) → Y) (hk : 2 ≤ k) (ht : 1 ≤ t)
    (hlog : (t : ℝ) / k * Real.logb 2 (Real.exp 1) < 1)
    (hf : 2 ≤ (Set.range f).ncard) :
    2 * (t : ℝ) ≤ TauCeti.optimalFCCRedundancy f t ∧
      (TauCeti.optimalFCCRedundancy f t : ℝ) <
        t * Real.logb 2 (2 * k) / (1 - (t : ℝ) / k * Real.logb 2 (Real.exp 1)) :=
  ⟨by exact_mod_cast theorem1_binary_lower_bound f t hf,
    theorem1_binary_upper_bound f hk ht hlog⟩

end BinaryBounds

/-! ### Bounds and achievability over general finite fields -/

section FiniteFieldBounds

/-- General lower bound on FCC redundancy over any field `F`: for any function
`f : (Fin k → F) → Y` with `2 ≤ (Set.range f).ncard`, `2 * t ≤ optimalFCCRedundancy f t`. -/
theorem theorem2_finite_field_lower_bound
    {F Y : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (t : ℕ) (hf : 2 ≤ (Set.range f).ncard) :
    2 * t ≤ TauCeti.optimalFCCRedundancy f t :=
  TauCeti.two_mul_le_optimalFCCRedundancy f t hf

/-- Large-field MDS achievability for FCC redundancy: over any finite field `F` satisfying
`k + 2 * t ≤ Fintype.card F`, every function `f : (Fin k → F) → Y` with
`2 ≤ (Set.range f).ncard` has `optimalFCCRedundancy f t = 2 * t`. -/
theorem theorem2_finite_field_eq_of_le_card
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (t : ℕ) (hf : 2 ≤ (Set.range f).ncard)
    (hq : k + 2 * t ≤ Fintype.card F) :
    TauCeti.optimalFCCRedundancy f t = 2 * t :=
  TauCeti.optimalFCCRedundancy_eq_two_mul_of_le_card f t hf hq

/-- Combined lower bound and large-field MDS achievability for FCC redundancy over finite fields.
-/
theorem theorem2_finite_field_bounds
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (t : ℕ) (hf : 2 ≤ (Set.range f).ncard) :
    2 * t ≤ TauCeti.optimalFCCRedundancy f t ∧
      (k + 2 * t ≤ Fintype.card F → TauCeti.optimalFCCRedundancy f t = 2 * t) :=
  ⟨theorem2_finite_field_lower_bound f t hf,
    fun hq ↦ theorem2_finite_field_eq_of_le_card f t hf hq⟩

end FiniteFieldBounds

/-! ### Logarithmic comparison inequality and all-fields conjecture reduction -/

section ConjectureReduction

/-- Logarithmic comparison inequality connecting the large-field redundancy `2 * t` to the
binary upper bound: when `2 ≤ k`, `1 ≤ t`, and `(t : ℝ) / k * Real.logb 2 (Real.exp 1) < 1`,
`2 * (t : ℝ) ≤ t * Real.logb 2 (2 * k)` and
`t * Real.logb 2 (2 * k) < t * Real.logb 2 (2 * k) / (1 - (t : ℝ) / k * Real.logb 2 (Real.exp 1))`.
-/
theorem section3_log_ineq {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t)
    (hlog : (t : ℝ) / k * Real.logb 2 (Real.exp 1) < 1) :
    2 * (t : ℝ) ≤ t * Real.logb 2 (2 * k) ∧
      (t : ℝ) * Real.logb 2 (2 * k) <
        t * Real.logb 2 (2 * k) / (1 - (t : ℝ) / k * Real.logb 2 (Real.exp 1)) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have ht_pos : (0 : ℝ) < t := by positivity
  have h2k_ge : (4 : ℝ) ≤ 2 * (k : ℝ) := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hlog2k : (2 : ℝ) ≤ Real.logb 2 (2 * (k : ℝ)) := by
    calc (2 : ℝ)
        = (2 : ℕ) * Real.logb 2 2 := by
          rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
          norm_num
      _ = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := (Real.logb_pow 2 2 2).symm
      _ = Real.logb 2 4 := by norm_num
      _ ≤ Real.logb 2 (2 * (k : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2k_ge
  have hle : 2 * (t : ℝ) ≤ t * Real.logb 2 (2 * k) := by nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_e_pos : 0 < Real.logb 2 (Real.exp 1) := by
    rw [Real.logb, Real.log_exp]
    exact div_pos one_pos hlog2_pos
  set η : ℝ := (t : ℝ) / k * Real.logb 2 (Real.exp 1)
  have hη_pos : 0 < η := mul_pos (div_pos ht_pos hk_pos) hlogb_e_pos
  have h1η_pos : 0 < 1 - η := sub_pos.mpr hlog
  have hA_pos : 0 < (t : ℝ) * Real.logb 2 (2 * k) := by linarith
  have hlt : (t : ℝ) * Real.logb 2 (2 * k) < t * Real.logb 2 (2 * k) / (1 - η) :=
    (lt_div_iff₀ h1η_pos).mpr (by nlinarith)
  exact ⟨hle, hlt⟩

/-- Assuming `TauCeti.ModerateFieldFCCConjecture` for moderate finite fields
`Fintype.card F < k + 2 * t`, the logarithmic upper bound holds over every finite field `F`
whenever `2 ≤ k`, `1 ≤ t`, `(t : ℝ) / k * Real.logb 2 (Real.exp 1) < 1`, and
`2 ≤ (Set.range f).ncard`. -/
theorem conjecture1_all_fields_of_moderate_fields
    (hconj : TauCeti.ModerateFieldFCCConjecture)
    {F Y : Type*} [Field F] [Finite F] [DecidableEq F] {k t : ℕ}
    (f : (Fin k → F) → Y) (hk : 2 ≤ k) (ht : 1 ≤ t)
    (hlog : (t : ℝ) / k * Real.logb 2 (Real.exp 1) < 1)
    (hf : 2 ≤ (Set.range f).ncard) :
    (TauCeti.optimalFCCRedundancy f t : ℝ) <
      t * Real.logb 2 (2 * k) / (1 - (t : ℝ) / k * Real.logb 2 (Real.exp 1)) := by
  let _ : Fintype F := Fintype.ofFinite F
  by_cases hq : Fintype.card F < k + 2 * t
  · exact TauCeti.optimalFCCRedundancy_lt_of_moderateFieldFCCConjecture
      f hconj hk ht hlog hq hf
  · have hq_le : k + 2 * t ≤ Fintype.card F := Nat.not_lt.mp hq
    have heq : TauCeti.optimalFCCRedundancy f t = 2 * t :=
      theorem2_finite_field_eq_of_le_card f t hf hq_le
    obtain ⟨h1, h2⟩ := section3_log_ineq hk ht hlog
    rw [heq]
    push_cast
    exact lt_of_le_of_lt h1 h2

end ConjectureReduction

/-! ### Counterexamples to unguarded upper bounds on genuine finite-field carriers -/

section ErrataCounterexamples

private lemma ncard_range_proj_ge_two (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    2 ≤ (Set.range (fun u : Fin 2 → ZMod q ↦ u 0)).ncard := by
  have hrange : Set.range (fun u : Fin 2 → ZMod q ↦ u 0) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun a ↦ ⟨fun _ ↦ a, rfl⟩
  rw [hrange, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
  exact hq

private lemma rhs_k2_t2_neg :
    (2 : ℝ) * Real.logb 2 (2 * 2) / (1 - (2 : ℝ) / 2 * Real.logb 2 (Real.exp 1)) < 0 := by
  have hnum : 0 < (2 : ℝ) * Real.logb 2 (2 * 2) := by
    have h4 : (2 : ℝ) * 2 = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  have hden : 1 - (2 : ℝ) / 2 * Real.logb 2 (Real.exp 1) < 0 := by
    have h2exp : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      norm_num at h
      exact h
    have h1log : 1 < Real.logb 2 (Real.exp 1) := by
      have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) h2exp
      rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
    linarith
  exact div_neg_of_pos_of_neg hnum hden

private lemma not_lt_rhs_k2_t2 (r : ℕ) :
    ¬ ((r : ℝ) < (2 : ℝ) * Real.logb 2 (2 * 2) /
      (1 - (2 : ℝ) / 2 * Real.logb 2 (Real.exp 1))) := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  linarith [rhs_k2_t2_neg]

/-- Counterexample over `ZMod 2` at `k = 2, t = 2` for `f u = u 0`: `optimalFCCRedundancy f 2 = 4`,
while omitting `(t / k) * log₂ e < 1` makes the upper bound expression strictly negative. -/
theorem errata_theorem1_counterexample_k2_t2 :
    let f : (Fin 2 → ZMod 2) → ZMod 2 := fun u ↦ u 0
    2 ≤ (Set.range f).ncard ∧
      TauCeti.optimalFCCRedundancy f 2 = 4 ∧
      ¬ ((TauCeti.optimalFCCRedundancy f 2 : ℝ) <
        2 * Real.logb 2 (2 * 2) / (1 - (2 : ℝ) / 2 * Real.logb 2 (Real.exp 1))) := by
  intro f
  have hf : 2 ≤ (Set.range f).ncard := ncard_range_proj_ge_two 2 (by omega)
  have hlb : 4 ≤ TauCeti.optimalFCCRedundancy f 2 :=
    TauCeti.two_mul_le_optimalFCCRedundancy f 2 hf
  let c : (Fin 2 → ZMod 2) → (Fin (2 + 4) → ZMod 2) :=
    TauCeti.mkSystematicEncoder (fun v (_ : Fin 4) ↦ v 0)
  have hsys : TauCeti.IsSystematicEncoder c :=
    TauCeti.isSystematicEncoder_mkSystematicEncoder _
  have hfcc : TauCeti.IsFunctionCorrectingCode f 2 c := by
    refine (TauCeti.isFunctionCorrectingCode_iff f 2 c).mpr ⟨hsys, fun u₁ u₂ hfu ↦ ?_⟩
    have hmsg : 1 ≤ hammingDist u₁ u₂ :=
      hammingDist_pos.mpr fun h ↦ hfu (congrArg f h)
    have hred :
        hammingDist (TauCeti.redundancyPart c u₁) (TauCeti.redundancyPart c u₂) = 4 := by
      have hfilt : (Finset.univ.filter fun j : Fin 4 ↦
          TauCeti.redundancyPart c u₁ j ≠ TauCeti.redundancyPart c u₂ j) = Finset.univ := by
        ext j
        simp [c, f, hfu]
      rw [hammingDist, hfilt, Finset.card_univ, Fintype.card_fin]
    rw [hsys.hammingDist_eq u₁ u₂, hred]
    omega
  have hub : TauCeti.optimalFCCRedundancy f 2 ≤ 4 :=
    TauCeti.optimalFCCRedundancy_le hfcc
  exact ⟨hf, le_antisymm hub hlb, not_lt_rhs_k2_t2 _⟩

/-- Counterexample over `ZMod 2` at `k = 2, t = 0` for `f u = u 0`: `optimalFCCRedundancy f 0 = 0`,
and both sides of the upper bound equal `0`, falsifying strict inequality without `1 ≤ t`. -/
theorem errata_theorem1_counterexample_k2_t0 :
    let f : (Fin 2 → ZMod 2) → ZMod 2 := fun u ↦ u 0
    2 ≤ (Set.range f).ncard ∧
      TauCeti.optimalFCCRedundancy f 0 = 0 ∧
      ¬ ((TauCeti.optimalFCCRedundancy f 0 : ℝ) <
        0 * Real.logb 2 (2 * 2) / (1 - (0 : ℝ) / 2 * Real.logb 2 (Real.exp 1))) := by
  intro f
  have hf : 2 ≤ (Set.range f).ncard := ncard_range_proj_ge_two 2 (by omega)
  let c : (Fin 2 → ZMod 2) → (Fin (2 + 0) → ZMod 2) :=
    TauCeti.mkSystematicEncoder (fun _ ↦ Fin.elim0)
  have hsys : TauCeti.IsSystematicEncoder c :=
    TauCeti.isSystematicEncoder_mkSystematicEncoder _
  have hfcc : TauCeti.IsFunctionCorrectingCode f 0 c := by
    refine (TauCeti.isFunctionCorrectingCode_iff f 0 c).mpr ⟨hsys, fun u₁ u₂ hfu ↦ ?_⟩
    have hmsg : 1 ≤ hammingDist u₁ u₂ :=
      hammingDist_pos.mpr fun h ↦ hfu (congrArg f h)
    rw [hsys.hammingDist_eq u₁ u₂]
    omega
  have hred0 : TauCeti.optimalFCCRedundancy f 0 = 0 :=
    Nat.eq_zero_of_le_zero (TauCeti.optimalFCCRedundancy_le hfcc)
  refine ⟨hf, hred0, ?_⟩
  rw [hred0]
  simp

/-- Counterexample over `ZMod 3` (`3 < 2 + 2 * 2`) at `k = 2, t = 2` for `f u = u 0`:
`4 ≤ optimalFCCRedundancy f 2`, while omitting `(t / k) * log₂ e < 1` makes the upper bound
expression negative. -/
theorem errata_conjecture1_counterexample_k2_t2_q3 :
    let f : (Fin 2 → ZMod 3) → ZMod 3 := fun u ↦ u 0
    2 ≤ (Set.range f).ncard ∧
      4 ≤ TauCeti.optimalFCCRedundancy f 2 ∧
      ¬ ((TauCeti.optimalFCCRedundancy f 2 : ℝ) <
        2 * Real.logb 2 (2 * 2) / (1 - (2 : ℝ) / 2 * Real.logb 2 (Real.exp 1))) := by
  intro f
  have hf : 2 ≤ (Set.range f).ncard := ncard_range_proj_ge_two 3 (by omega)
  have hlb : 4 ≤ TauCeti.optimalFCCRedundancy f 2 :=
    TauCeti.two_mul_le_optimalFCCRedundancy f 2 hf
  exact ⟨hf, hlb, not_lt_rhs_k2_t2 _⟩

/-- Counterexample over `ZMod 7` (`2 + 2 * 2 ≤ 7`) at `k = 2, t = 2` for `f u = u 0`:
`optimalFCCRedundancy f 2 = 4`, while omitting `(t / k) * log₂ e < 1` makes the upper bound
expression negative. -/
theorem errata_conjecture1_counterexample_k2_t2_q7 :
    let f : (Fin 2 → ZMod 7) → ZMod 7 := fun u ↦ u 0
    2 ≤ (Set.range f).ncard ∧
      TauCeti.optimalFCCRedundancy f 2 = 4 ∧
      ¬ ((TauCeti.optimalFCCRedundancy f 2 : ℝ) <
        2 * Real.logb 2 (2 * 2) / (1 - (2 : ℝ) / 2 * Real.logb 2 (Real.exp 1))) := by
  intro f
  have hf : 2 ≤ (Set.range f).ncard := ncard_range_proj_ge_two 7 (by omega)
  have heq : TauCeti.optimalFCCRedundancy f 2 = 4 :=
    theorem2_finite_field_eq_of_le_card f 2 hf (by rw [ZMod.card]; omega)
  exact ⟨hf, heq, not_lt_rhs_k2_t2 _⟩

/-- Refutation of the unguarded moderate-field conjecture omitting `1 ≤ t` and
`(t / k) * log₂ e < 1`. -/
theorem errata_not_unconstrained_conjecture :
    ¬ (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (k t : ℕ) (Y : Type)
      (f : (Fin k → F) → Y),
      Fintype.card F < k + 2 * t → 2 ≤ (Set.range f).ncard →
      (TauCeti.optimalFCCRedundancy f t : ℝ) <
        t * Real.logb 2 (2 * k) / (1 - (t : ℝ) / k * Real.logb 2 (Real.exp 1))) := by
  intro hconj
  obtain ⟨hf, -, hnot⟩ := errata_conjecture1_counterexample_k2_t2_q3
  have hq : Fintype.card (ZMod 3) < 2 + 2 * 2 := by
    rw [ZMod.card]
    omega
  exact hnot (hconj (ZMod 3) 2 2 (ZMod 3) (fun u ↦ u 0) hq hf)

end ErrataCounterexamples

end Papers.arxiv_2504_14410
