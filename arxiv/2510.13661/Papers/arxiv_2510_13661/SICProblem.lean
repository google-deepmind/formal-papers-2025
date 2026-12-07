module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil M. Athanasakos, Nicholas
   Kalouptsidis, Hariprasad Manjunath, "Local Information-Theoretic Security via Euclidean
   Geometry", arXiv:2510.13661 (v2), https://arxiv.org/abs/2510.13661. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13661.Defs

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# The Secret Information Coupling Problem, Fundamental Bounds, and PUT Equivalence

Formalization of the original Secret Information Coupling (SIC) problem, its Data Processing
Inequality properties, compactness and extreme-value attainment, monotonicity, and Bayes-inversion
structural equivalence with the Privacy–Utility Trade-off (PUT) problem for Emmanouil M.
Athanasakos, Nicholas Kalouptsidis, and Hariprasad Manjunath, *Local Information-Theoretic Security
via Euclidean Geometry* (`arXiv:2510.13661v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_13661.channelMutualInfoNat_composeChannel_le`,
  `Papers.arxiv_2510_13661.isSICFeasible_iff_of_le`,
  `Papers.arxiv_2510_13661.sicOptUtility_eq_of_rate_le`:
  Data Processing Inequality for composed discrete channels and redundancy of the eavesdropper
  leakage constraint when `R ≤ Θ`.
- `Papers.arxiv_2510_13661.sic_utility_le_rate`,
  `Papers.arxiv_2510_13661.sic_leakage_le_rate`,
  `Papers.arxiv_2510_13661.sicFeasible_nonempty`,
  `Papers.arxiv_2510_13661.isGreatest_sicUtilitySet`,
  `Papers.arxiv_2510_13661.sicOptUtility_attained`,
  `Papers.arxiv_2510_13661.sicOptUtility_mono_rate`,
  `Papers.arxiv_2510_13661.sicOptUtility_mono_leakage`:
  rate upper bounds on achievable utility and leakage, nonemptiness of the feasible set,
  Weierstrass extreme-value attainment of $I^*(R, \Theta)$, and monotonicity in $R$ and $\Theta$.
- `Papers.arxiv_2510_13661.bayesInvertChannel`,
  `Papers.arxiv_2510_13661.pmfMutualInfo_putJointPMF_eq`,
  `Papers.arxiv_2510_13661.put_to_sic_feasible`,
  `Papers.arxiv_2510_13661.sic_to_put_feasible`,
  `Papers.arxiv_2510_13661.putOptUtility`,
  `Papers.arxiv_2510_13661.putOptUtility_eq_sicOptUtility`,
  `Papers.arxiv_2510_13661.channelMutualInfoNat_composeChannel_channelMix_le`:
  Bayes channel inversion, finite-alphabet PUT ↔ SIC equivalence preserving $I(U; X)$, $I(U; Y)$,
  and $I(U; Z)$, equality of optimal utilities, and convexity of composed mutual information in
  $P_{X|U}$ for fixed $P_U$.

## Source correspondence

- Section II-B Problem 1 (`prob:slic_original`, `ath_SIC_EIT_v12.tex:480-493`) and Remark 1
  (`rem:dpi_interplay`, `ath_SIC_EIT_v12.tex:497-499`):
  `channelMutualInfoNat_composeChannel_le`, `isSICFeasible_iff_of_le`,
  `sicOptUtility_eq_of_rate_le`.
- Section II-C Lemma 1 (`lem:slic_fundamental_props`, `eq:utility_cap_by_R`, `eq:leakage_cap_by_R`,
  `ath_SIC_EIT_v12.tex:505-530`):
  `sic_utility_le_rate`, `sic_leakage_le_rate`, `isGreatest_sicUtilitySet`,
  `sicOptUtility_attained`, `sicOptUtility_mono_rate`, `sicOptUtility_mono_leakage`.
- Section II-D Definition 1 (`def:put_general`, `ath_SIC_EIT_v12.tex:538-551`):
  `bayesInvertChannel`, `put_to_sic_feasible`, `sic_to_put_feasible`, `putOptUtility`,
  `putOptUtility_eq_sicOptUtility`, `channelMutualInfoNat_composeChannel_channelMix_le`.

## Formalization notes

None in this module; see `Papers/arxiv_2510_13661/README.md` (`## Formalization Notes` and
`## Refuted Key Results`) for paper-wide notes.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory
open PaperLib.InformationTheory (pmfMutualInfo)

namespace Papers.arxiv_2510_13661

/-! ### Data Processing Inequality and Leakage-Constraint Redundancy -/

section DataProcessing

variable {U X Y Z : Type*}

private lemma sum_mul_log_div_le [Fintype X] {a b : X → ℝ}
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hsupp : ∀ x, b x = 0 → a x = 0) :
    (∑ x : X, a x) * Real.log ((∑ x : X, a x) / (∑ x : X, b x)) ≤
      ∑ x : X, a x * Real.log (a x / b x) := by
  set A : ℝ := ∑ x : X, a x
  set B : ℝ := ∑ x : X, b x
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun x _ ↦ ha x
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun x _ ↦ hb x
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · have ha0 : ∀ x : X, a x = 0 := fun x ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ ha y).mp hA0.symm x (Finset.mem_univ x)
    simp [← hA0, ha0]
  · have hB_pos : 0 < B := by
      refine lt_of_le_of_ne hB_nn fun hB0 ↦ hA_pos.ne' ?_
      have hb0 : ∀ x : X, b x = 0 := fun x ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hb y).mp hB0.symm x (Finset.mem_univ x)
      exact Finset.sum_eq_zero fun x _ ↦ hsupp x (hb0 x)
    let q : X → ℝ := fun x ↦ (A / B) * b x
    have hq_nn : ∀ x : X, 0 ≤ q x := fun x ↦ mul_nonneg (div_pos hA_pos hB_pos).le (hb x)
    have hq_sum : ∑ x : X, q x = A := by
      dsimp only [q]
      rw [← Finset.mul_sum, div_mul_cancel₀ A hB_pos.ne']
    have hq_supp : ∀ x : X, q x = 0 → a x = 0 := fun x hqx ↦ by
      dsimp only [q] at hqx
      exact hsupp x ((mul_eq_zero.mp hqx).resolve_left (div_pos hA_pos hB_pos).ne')
    have hkl := discreteKLDiv_nonneg_of_sum_le ha hq_nn hq_sum.le hq_supp
    rw [discreteKLDiv_eq_sum] at hkl
    have hterm : ∀ x : X,
        a x * Real.log (a x / q x) =
          a x * Real.log (a x / b x) - a x * Real.log (A / B) := fun x ↦ by
      rcases (ha x).eq_or_lt with hax0 | hax_pos
      · simp [← hax0]
      · have hbx_pos : 0 < b x := lt_of_le_of_ne (hb x) fun hbx0 ↦
          hax_pos.ne' (hsupp x hbx0.symm)
        have hdiv : a x / q x = (a x / b x) / (A / B) := by
          dsimp only [q]
          field_simp [hbx_pos.ne', hA_pos.ne', hB_pos.ne']
        rw [hdiv, Real.log_div (div_pos hax_pos hbx_pos).ne' (div_pos hA_pos hB_pos).ne']
        ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul] at hkl
    linarith

private lemma discreteKLDiv_channelOutput_le [Fintype X] [Fintype Y]
    {p q : PMF X} (W : DiscreteChannel X Y)
    (hsupp : ∀ x : X, (q x).toReal = 0 → (p x).toReal = 0) :
    discreteKLDiv (fun y ↦ (channelOutputPMF p W y).toReal)
        (fun y ↦ (channelOutputPMF q W y).toReal) ≤
      discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) := by
  rw [discreteKLDiv_eq_sum]
  have hrow : ∀ y : Y,
      (channelOutputPMF p W y).toReal *
          Real.log ((channelOutputPMF p W y).toReal / (channelOutputPMF q W y).toReal) ≤
        ∑ x : X, (W x y).toReal *
          ((p x).toReal * Real.log ((p x).toReal / (q x).toReal)) := fun y ↦ by
    rw [toReal_channelOutputPMF_apply, toReal_channelOutputPMF_apply]
    have hls := sum_mul_log_div_le
      (a := fun x ↦ (p x).toReal * (W x y).toReal)
      (b := fun x ↦ (q x).toReal * (W x y).toReal)
      (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun x hbx ↦ by
        rcases mul_eq_zero.mp hbx with hqx | hwy
        · simp [hsupp x hqx]
        · simp [hwy])
    refine hls.trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
    by_cases hwy : (W x y).toReal = 0
    · simp [hwy]
    · rw [mul_div_mul_right _ _ hwy]
      ring
  calc ∑ y : Y, (channelOutputPMF p W y).toReal *
        Real.log ((channelOutputPMF p W y).toReal / (channelOutputPMF q W y).toReal)
      ≤ ∑ y : Y, ∑ x : X, (W x y).toReal *
          ((p x).toReal * Real.log ((p x).toReal / (q x).toReal)) :=
        Finset.sum_le_sum fun y _ ↦ hrow y
    _ = ∑ x : X, ∑ y : Y, (W x y).toReal *
          ((p x).toReal * Real.log ((p x).toReal / (q x).toReal)) := Finset.sum_comm
    _ = ∑ x : X, (∑ y : Y, (W x y).toReal) *
          ((p x).toReal * Real.log ((p x).toReal / (q x).toReal)) :=
        Finset.sum_congr rfl fun x _ ↦ (Finset.sum_mul _ _ _).symm
    _ = discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) := by
        simp_rw [(W _).sum_toReal_eq_one, one_mul]
        exact (discreteKLDiv_eq_sum _ _).symm

/-- Data Processing Inequality for discrete channel composition: for any Markov chain
$U \to X \to Y$ encoded by `pU : PMF U`, `W_XU : DiscreteChannel U X`, and
`W_YX : DiscreteChannel X Y`, one has $I(U; Y) \le I(U; X)$. -/
theorem channelMutualInfoNat_composeChannel_le [Fintype U] [Fintype X] [Fintype Y]
    (pU : PMF U) (W_XU : DiscreteChannel U X) (W_YX : DiscreteChannel X Y) :
    channelMutualInfoNat pU (composeChannel W_XU W_YX) ≤ channelMutualInfoNat pU W_XU := by
  rw [channelMutualInfoNat_eq_sum_discreteKLDiv, channelMutualInfoNat_eq_sum_discreteKLDiv]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rcases (ENNReal.toReal_nonneg (a := pU u)).eq_or_lt with hu0 | hu_pos
  · simp [← hu0]
  · rw [channelOutputPMF_composeChannel, composeChannel_apply]
    refine mul_le_mul_of_nonneg_left (discreteKLDiv_channelOutput_le W_YX fun x hx ↦ ?_) hu_pos.le
    rw [toReal_channelOutputPMF_apply] at hx
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun u' _ ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hx u (Finset.mem_univ u)
    exact (mul_eq_zero.mp hterm0).resolve_left hu_pos.ne'

/-- When $R \le \Theta$, the Data Processing Inequality $I(U; Z) \le I(U; X) \le R \le \Theta$
makes the eavesdropper leakage constraint in `IsSICFeasible` redundant. -/
theorem isSICFeasible_iff_of_le [Fintype U] [Fintype X] [Fintype Z]
    {pX : PMF X} {W_Z : DiscreteChannel X Z} {R Θ : ℝ} (hRΘ : R ≤ Θ)
    {pU : PMF U} {W_XU : DiscreteChannel U X} :
    IsSICFeasible pX W_Z R Θ pU W_XU ↔
      channelMutualInfoNat pU W_XU ≤ R ∧ channelOutputPMF pU W_XU = pX := by
  rw [isSICFeasible_iff]
  refine ⟨fun ⟨hR, _, hX⟩ ↦ ⟨hR, hX⟩, fun ⟨hR, hX⟩ ↦ ⟨hR, ?_, hX⟩⟩
  exact ((channelMutualInfoNat_composeChannel_le pU W_XU W_Z).trans hR).trans hRΘ

/-- Whenever `R ≤ Θ₁` and `R ≤ Θ₂`, the optimal SIC utility $I^*(R, \Theta)$ is independent of the
redundant leakage threshold. -/
theorem sicOptUtility_eq_of_rate_le (U : Type*) [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]
    (pX : PMF X) (W_Y : DiscreteChannel X Y) (W_Z : DiscreteChannel X Z)
    {R Θ₁ Θ₂ : ℝ} (h₁ : R ≤ Θ₁) (h₂ : R ≤ Θ₂) :
    sicOptUtility U pX W_Y W_Z R Θ₁ = sicOptUtility U pX W_Y W_Z R Θ₂ := by
  simp only [sicOptUtility_def, isSICFeasible_iff_of_le h₁, isSICFeasible_iff_of_le h₂]

end DataProcessing

/-! ### Fundamental Bounds, Attainment, and Monotonicity for the SIC Problem -/

section FundamentalProperties

variable {U X Y Z : Type*}

private def sicComposedMICont [Fintype U] [Fintype X] {T : Type*} [Fintype T]
    (W : DiscreteChannel X T) (pw : (U → ℝ) × (U → X → ℝ)) : ℝ :=
  (∑ t : T, Real.negMulLog (∑ u : U, pw.1 u * ∑ x : X, pw.2 u x * (W x t).toReal)) -
    ∑ u : U, pw.1 u * ∑ t : T, Real.negMulLog (∑ x : X, pw.2 u x * (W x t).toReal)

private lemma continuous_sicComposedMICont [Fintype U] [Fintype X] {T : Type*} [Fintype T]
    (W : DiscreteChannel X T) : Continuous (sicComposedMICont (U := U) W) := by
  unfold sicComposedMICont
  fun_prop

private lemma sicComposedMICont_eq [Fintype U] [Fintype X] {T : Type*} [Fintype T]
    (W : DiscreteChannel X T) (pU : PMF U) (W_XU : DiscreteChannel U X) :
    sicComposedMICont W (fun u ↦ (pU u).toReal, fun u x ↦ (W_XU u x).toReal) =
      channelMutualInfoNat pU (composeChannel W_XU W) := by
  unfold sicComposedMICont
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, pmfShannonEntropyReal_def]
  simp_rw [← toReal_composeChannel_apply, ← toReal_channelOutputPMF_apply,
    ← pmfShannonEntropyReal_def]

/-- For any feasible SIC pair $(P_U, P_{X|U})$, the achievable utility is upper bounded by the
encoding rate constraint: $I(U; Y) \le R$. -/
theorem sic_utility_le_rate [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]
    {pX : PMF X} (W_Y : DiscreteChannel X Y) {W_Z : DiscreteChannel X Z}
    {R Θ : ℝ} {pU : PMF U} {W_XU : DiscreteChannel U X}
    (hfeas : IsSICFeasible pX W_Z R Θ pU W_XU) :
    channelMutualInfoNat pU (composeChannel W_XU W_Y) ≤ R :=
  (channelMutualInfoNat_composeChannel_le pU W_XU W_Y).trans hfeas.1

/-- For any feasible SIC pair $(P_U, P_{X|U})$, the eavesdropper leakage is upper bounded by the
encoding rate constraint: $I(U; Z) \le R$. -/
theorem sic_leakage_le_rate [Fintype U] [Fintype X] [Fintype Z]
    {pX : PMF X} {W_Z : DiscreteChannel X Z}
    {R Θ : ℝ} {pU : PMF U} {W_XU : DiscreteChannel U X}
    (hfeas : IsSICFeasible pX W_Z R Θ pU W_XU) :
    channelMutualInfoNat pU (composeChannel W_XU W_Z) ≤ R :=
  (channelMutualInfoNat_composeChannel_le pU W_XU W_Z).trans hfeas.1

/-- For any input distribution `pU` and thresholds `0 ≤ R`, `0 ≤ Θ`, the trivial independent
coupling `W_XU := fun _ ↦ pX` is SIC-feasible. -/
theorem isSICFeasible_const [Fintype U] [Fintype X] [Fintype Z]
    (pX : PMF X) (W_Z : DiscreteChannel X Z) {R Θ : ℝ} (hR : 0 ≤ R) (hΘ : 0 ≤ Θ) (pU : PMF U) :
    IsSICFeasible pX W_Z R Θ pU (fun _ ↦ pX) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using hR
  · have hcomp : composeChannel (fun _ : U ↦ pX) W_Z = fun _ ↦ channelOutputPMF pX W_Z := rfl
    simpa [hcomp] using hΘ
  · rw [channelOutputPMF_def, PMF.bind_const]

/-- Nonemptiness of the SIC feasible set whenever `U` is nonempty and `0 ≤ R`, `0 ≤ Θ`. -/
theorem sicFeasible_nonempty (U : Type*) [Fintype U] [Nonempty U] [Fintype X] [Fintype Z]
    (pX : PMF X) (W_Z : DiscreteChannel X Z) {R Θ : ℝ} (hR : 0 ≤ R) (hΘ : 0 ≤ Θ) :
    ∃ (pU : PMF U) (W_XU : DiscreteChannel U X), IsSICFeasible pX W_Z R Θ pU W_XU := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  exact ⟨PMF.pure u₀, fun _ ↦ pX, isSICFeasible_const pX W_Z hR hΘ (PMF.pure u₀)⟩

/-- The set of achievable SIC utilities is bounded above by `Real.log (Fintype.card Y)`. -/
theorem bddAbove_sicUtilitySet (U : Type*) [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]
    (pX : PMF X) (W_Y : DiscreteChannel X Y) (W_Z : DiscreteChannel X Z) (R Θ : ℝ) :
    BddAbove {v : ℝ | ∃ (pU : PMF U) (W_XU : DiscreteChannel U X),
      IsSICFeasible pX W_Z R Θ pU W_XU ∧ v = channelMutualInfoNat pU (composeChannel W_XU W_Y)} :=
  ⟨Real.log (Fintype.card Y), by
    rintro _ ⟨pU, W_XU, _, rfl⟩
    exact channelMutualInfoNat_le_log_card_right pU (composeChannel W_XU W_Y)⟩

/-- Every feasible SIC pair achieves utility at most `sicOptUtility`. -/
theorem sic_utility_le_sicOptUtility [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]
    {pX : PMF X} (W_Y : DiscreteChannel X Y) {W_Z : DiscreteChannel X Z}
    {R Θ : ℝ} {pU : PMF U} {W_XU : DiscreteChannel U X}
    (hfeas : IsSICFeasible pX W_Z R Θ pU W_XU) :
    channelMutualInfoNat pU (composeChannel W_XU W_Y) ≤ sicOptUtility U pX W_Y W_Z R Θ :=
  le_csSup (bddAbove_sicUtilitySet U pX W_Y W_Z R Θ) ⟨pU, W_XU, hfeas, rfl⟩

/-- Optimal utility `sicOptUtility` is nonnegative whenever `U` is nonempty and `0 ≤ R`, `0 ≤ Θ`. -/
theorem sicOptUtility_nonneg (U : Type*) [Fintype U] [Nonempty U] [Fintype X] [Fintype Y]
    [Fintype Z] (pX : PMF X) (W_Y : DiscreteChannel X Y) (W_Z : DiscreteChannel X Z)
    {R Θ : ℝ} (hR : 0 ≤ R) (hΘ : 0 ≤ Θ) :
    0 ≤ sicOptUtility U pX W_Y W_Z R Θ := by
  obtain ⟨pU, W_XU, hfeas⟩ := sicFeasible_nonempty U pX W_Z hR hΘ
  exact (channelMutualInfoNat_nonneg pU (composeChannel W_XU W_Y)).trans
    (sic_utility_le_sicOptUtility W_Y hfeas)

/-- Optimal utility `sicOptUtility` is upper bounded by `R` whenever `U` is nonempty and
`0 ≤ R`, `0 ≤ Θ`. -/
theorem sicOptUtility_le_rate (U : Type*) [Fintype U] [Nonempty U] [Fintype X] [Fintype Y]
    [Fintype Z] (pX : PMF X) (W_Y : DiscreteChannel X Y) (W_Z : DiscreteChannel X Z)
    {R Θ : ℝ} (hR : 0 ≤ R) (hΘ : 0 ≤ Θ) :
    sicOptUtility U pX W_Y W_Z R Θ ≤ R := by
  obtain ⟨pU, W_XU, hfeas⟩ := sicFeasible_nonempty U pX W_Z hR hΘ
  refine csSup_le ⟨channelMutualInfoNat pU (composeChannel W_XU W_Y), ⟨pU, W_XU, hfeas, rfl⟩⟩ ?_
  rintro _ ⟨pU', W_XU', hfeas', rfl⟩
  exact sic_utility_le_rate W_Y hfeas'

/-- Weierstrass extreme-value attainment for `sicOptUtility`: for `[Nonempty U]`, `0 ≤ R`, and
`0 ≤ Θ`, the optimal utility $I^*(R, \Theta)$ is attained as the greatest element of the feasible
utility set. -/
theorem isGreatest_sicUtilitySet (U : Type*) [Fintype U] [Nonempty U] [Fintype X] [Fintype Y]
    [Fintype Z] (pX : PMF X) (W_Y : DiscreteChannel X Y) (W_Z : DiscreteChannel X Z)
    {R Θ : ℝ} (hR : 0 ≤ R) (hΘ : 0 ≤ Θ) :
    IsGreatest
      {v : ℝ | ∃ (pU : PMF U) (W_XU : DiscreteChannel U X),
        IsSICFeasible pX W_Z R Θ pU W_XU ∧ v = channelMutualInfoNat pU (composeChannel W_XU W_Y)}
      (sicOptUtility U pX W_Y W_Z R Θ) := by
  let ΦX : (U → ℝ) × (U → X → ℝ) → ℝ := fun pw ↦
    (∑ x : X, Real.negMulLog (∑ u : U, pw.1 u * pw.2 u x)) -
      ∑ u : U, pw.1 u * ∑ x : X, Real.negMulLog (pw.2 u x)
  have hΦX_cont : Continuous ΦX := by dsimp only [ΦX]; fun_prop
  have hΦY_cont : Continuous (sicComposedMICont (U := U) W_Y) := continuous_sicComposedMICont W_Y
  have hΦZ_cont : Continuous (sicComposedMICont (U := U) W_Z) := continuous_sicComposedMICont W_Z
  let embed : PMF U → DiscreteChannel U X → (U → ℝ) × (U → X → ℝ) :=
    fun pU W_XU ↦ (fun u ↦ (pU u).toReal, fun u x ↦ (W_XU u x).toReal)
  have hΦX_eq : ∀ (pU : PMF U) (W_XU : DiscreteChannel U X),
      ΦX (embed pU W_XU) = channelMutualInfoNat pU W_XU := fun pU W_XU ↦ by
    dsimp only [ΦX, embed]
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, pmfShannonEntropyReal_def]
    simp_rw [← toReal_channelOutputPMF_apply, ← pmfShannonEntropyReal_def]
  let F : Set ((U → ℝ) × (U → X → ℝ)) :=
    (⋂ u : U, {pw | 0 ≤ pw.1 u}) ∩ {pw | ∑ u : U, pw.1 u = 1} ∩
      (⋂ u : U, ⋂ x : X, {pw | 0 ≤ pw.2 u x}) ∩ (⋂ u : U, {pw | ∑ x : X, pw.2 u x = 1}) ∩
      {pw | ΦX pw ≤ R} ∩ {pw | sicComposedMICont W_Z pw ≤ Θ} ∩
      (⋂ x : X, {pw | ∑ u : U, pw.1 u * pw.2 u x = (pX x).toReal})
  have hF_closed : IsClosed F := by
    refine ((((((IsClosed.inter ?_ ?_).inter ?_).inter ?_).inter ?_).inter ?_).inter ?_)
    · exact isClosed_iInter fun u ↦ isClosed_le continuous_const (by fun_prop)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun u ↦ isClosed_iInter fun x ↦
        isClosed_le continuous_const (by fun_prop)
    · exact isClosed_iInter fun u ↦ isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_le hΦX_cont continuous_const
    · exact isClosed_le hΦZ_cont continuous_const
    · exact isClosed_iInter fun x ↦ isClosed_eq (by fun_prop) continuous_const
  have hF_sub : F ⊆ Set.Icc (0 : U → ℝ) 1 ×ˢ Set.Icc (0 : U → X → ℝ) 1 := by
    rintro ⟨p, w⟩ ⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hw0⟩, hw1⟩, _⟩, _⟩, _⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hp0 hp1 hw0 hw1
    refine ⟨⟨hp0, fun u ↦ ?_⟩, ⟨hw0, fun u x ↦ ?_⟩⟩
    · exact (Finset.single_le_sum (fun u' _ ↦ hp0 u') (Finset.mem_univ u)).trans_eq hp1
    · exact (Finset.single_le_sum (fun x' _ ↦ hw0 u x') (Finset.mem_univ x)).trans_eq (hw1 u)
  have hF_comp : IsCompact F :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hF_closed hF_sub
  have hembed_mem : ∀ {pU : PMF U} {W_XU : DiscreteChannel U X},
      IsSICFeasible pX W_Z R Θ pU W_XU → embed pU W_XU ∈ F := by
    intro pU W_XU ⟨hRate, hLeak, hCons⟩
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq, embed]
      exact fun _ ↦ ENNReal.toReal_nonneg
    · simpa only [Set.mem_ofPred_eq, embed] using pU.sum_toReal_eq_one
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq, embed]
      exact fun _ _ ↦ ENNReal.toReal_nonneg
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq, embed]
      exact fun u ↦ (W_XU u).sum_toReal_eq_one
    · simpa only [Set.mem_ofPred_eq, hΦX_eq] using hRate
    · simpa only [Set.mem_ofPred_eq, embed, sicComposedMICont_eq] using hLeak
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq, embed]
      intro x
      rw [← toReal_channelOutputPMF_apply, hCons]
  obtain ⟨pU_init, W_init, hinit⟩ := sicFeasible_nonempty U pX W_Z hR hΘ
  have hF_ne : F.Nonempty := ⟨embed pU_init W_init, hembed_mem hinit⟩
  obtain ⟨⟨p₀, w₀⟩, hmem₀, hmax₀⟩ := hF_comp.exists_isMaxOn hF_ne hΦY_cont.continuousOn
  obtain ⟨⟨⟨⟨⟨⟨hp₀_nn, hp₀_sum⟩, hw₀_nn⟩, hw₀_sum⟩, hR₀⟩, hΘ₀⟩, hCons₀⟩ := hmem₀
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hp₀_nn hp₀_sum hw₀_nn hw₀_sum hR₀ hΘ₀ hCons₀
  let pU₀ : PMF U := PMF.ofFintype (fun u ↦ ENNReal.ofReal (p₀ u)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ hp₀_nn u, hp₀_sum, ENNReal.ofReal_one])
  let W_XU₀ : DiscreteChannel U X := fun u ↦
    PMF.ofFintype (fun x ↦ ENNReal.ofReal (w₀ u x)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hw₀_nn u x, hw₀_sum u, ENNReal.ofReal_one])
  have hembed₀ : embed pU₀ W_XU₀ = (p₀, w₀) := by
    ext u
    · simp [embed, pU₀, ENNReal.toReal_ofReal (hp₀_nn u)]
    · rename_i x
      simp [embed, W_XU₀, ENNReal.toReal_ofReal (hw₀_nn u x)]
  have hfeas₀ : IsSICFeasible pX W_Z R Θ pU₀ W_XU₀ := by
    refine ⟨?_, ?_, ?_⟩
    · rwa [← hΦX_eq pU₀ W_XU₀, hembed₀]
    · rwa [← sicComposedMICont_eq W_Z pU₀ W_XU₀, show (fun u ↦ (pU₀ u).toReal,
        fun u x ↦ (W_XU₀ u x).toReal) = (p₀, w₀) from hembed₀]
    · ext x
      refine (ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF pU₀ W_XU₀).apply_ne_top x)
        (pX.apply_ne_top x)).mp ?_
      rw [toReal_channelOutputPMF_apply]
      have hterm : ∀ u : U, (pU₀ u).toReal * (W_XU₀ u x).toReal = p₀ u * w₀ u x := fun u ↦ by
        simp [pU₀, W_XU₀, ENNReal.toReal_ofReal (hp₀_nn u), ENNReal.toReal_ofReal (hw₀_nn u x)]
      simp_rw [hterm]
      exact hCons₀ x
  have hgreat : IsGreatest
      {v : ℝ | ∃ (pU : PMF U) (W_XU : DiscreteChannel U X),
        IsSICFeasible pX W_Z R Θ pU W_XU ∧ v = channelMutualInfoNat pU (composeChannel W_XU W_Y)}
      (channelMutualInfoNat pU₀ (composeChannel W_XU₀ W_Y)) := by
    refine ⟨⟨pU₀, W_XU₀, hfeas₀, rfl⟩, ?_⟩
    rintro _ ⟨pU, W_XU, hfeas, rfl⟩
    rw [← sicComposedMICont_eq W_Y pU W_XU, ← sicComposedMICont_eq W_Y pU₀ W_XU₀]
    change sicComposedMICont W_Y (embed pU W_XU) ≤ sicComposedMICont W_Y (embed pU₀ W_XU₀)
    rw [hembed₀]
    exact hmax₀ (hembed_mem hfeas)
  rwa [sicOptUtility_def, hgreat.csSup_eq]

/-- Existence of an optimal SIC solution: for `[Nonempty U]`, `0 ≤ R`, and `0 ≤ Θ`, there exist
`pU : PMF U` and `W_XU : DiscreteChannel U X` satisfying `IsSICFeasible` and achieving
`channelMutualInfoNat pU (composeChannel W_XU W_Y) = sicOptUtility U pX W_Y W_Z R Θ`. -/
theorem sicOptUtility_attained (U : Type*) [Fintype U] [Nonempty U] [Fintype X] [Fintype Y]
    [Fintype Z] (pX : PMF X) (W_Y : DiscreteChannel X Y) (W_Z : DiscreteChannel X Z)
    {R Θ : ℝ} (hR : 0 ≤ R) (hΘ : 0 ≤ Θ) :
    ∃ (pU : PMF U) (W_XU : DiscreteChannel U X),
      IsSICFeasible pX W_Z R Θ pU W_XU ∧
        channelMutualInfoNat pU (composeChannel W_XU W_Y) = sicOptUtility U pX W_Y W_Z R Θ := by
  obtain ⟨pU, W_XU, hfeas, heq⟩ := (isGreatest_sicUtilitySet U pX W_Y W_Z hR hΘ).1
  exact ⟨pU, W_XU, hfeas, heq.symm⟩

/-- For a fixed leakage threshold $\Theta \ge 0$, the optimal SIC utility $I^*(R, \Theta)$ is
non-decreasing in the encoding rate $R$. -/
theorem sicOptUtility_mono_rate (U : Type*) [Fintype U] [Nonempty U] [Fintype X] [Fintype Y]
    [Fintype Z] (pX : PMF X) (W_Y : DiscreteChannel X Y) (W_Z : DiscreteChannel X Z)
    {R₁ R₂ Θ : ℝ} (hR₁ : 0 ≤ R₁) (hΘ : 0 ≤ Θ) (hR : R₁ ≤ R₂) :
    sicOptUtility U pX W_Y W_Z R₁ Θ ≤ sicOptUtility U pX W_Y W_Z R₂ Θ := by
  obtain ⟨pU, W_XU, hfeas, heq⟩ := sicOptUtility_attained U pX W_Y W_Z hR₁ hΘ
  rw [← heq]
  exact sic_utility_le_sicOptUtility W_Y ⟨hfeas.1.trans hR, hfeas.2.1, hfeas.2.2⟩

/-- For a fixed encoding rate $R \ge 0$, the optimal SIC utility $I^*(R, \Theta)$ is non-decreasing
in the leakage threshold $\Theta$. -/
theorem sicOptUtility_mono_leakage (U : Type*) [Fintype U] [Nonempty U] [Fintype X] [Fintype Y]
    [Fintype Z] (pX : PMF X) (W_Y : DiscreteChannel X Y) (W_Z : DiscreteChannel X Z)
    {R Θ₁ Θ₂ : ℝ} (hR : 0 ≤ R) (hΘ₁ : 0 ≤ Θ₁) (hΘ : Θ₁ ≤ Θ₂) :
    sicOptUtility U pX W_Y W_Z R Θ₁ ≤ sicOptUtility U pX W_Y W_Z R Θ₂ := by
  obtain ⟨pU, W_XU, hfeas, heq⟩ := sicOptUtility_attained U pX W_Y W_Z hR hΘ₁
  rw [← heq]
  exact sic_utility_le_sicOptUtility W_Y ⟨hfeas.1, hfeas.2.1.trans hΘ, hfeas.2.2⟩

end FundamentalProperties

/-! ### PUT ↔ SIC Structural Equivalence and Conditional-Channel Convexity -/

section PUTEquivalence

variable {U X Y Z : Type*}

/-- Explicit Bayes-inverted backward channel $P_{X|Y}(x \mid y) = P_X(x) P_{Y|X}(y \mid x) /
P_Y(y)$ when $P_Y(y) \ne 0$, defaulting to $P_X$ on zero-probability outputs $P_Y(y) = 0$. -/
def bayesInvertChannel (p : PMF X) (W : DiscreteChannel X Y) : DiscreteChannel Y X := by
  classical
  exact fun y ↦
    if hy : channelOutputPMF p W y = 0 then p
    else
      ⟨fun x ↦ p x * W x y * (channelOutputPMF p W y)⁻¹,
        CompleteLattice.summable.hasSum_iff.2 <| by
          rw [ENNReal.tsum_mul_right, ← PMF.bind_apply, ← channelOutputPMF_def,
            ENNReal.mul_inv_cancel hy ((channelOutputPMF p W).apply_ne_top y)]⟩

/-- Definitional unfolding of `bayesInvertChannel`. -/
lemma bayesInvertChannel_def (p : PMF X) (W : DiscreteChannel X Y) :
    bayesInvertChannel p W =
      (by
        classical
        exact fun y ↦
          if hy : channelOutputPMF p W y = 0 then p
          else
            ⟨fun x ↦ p x * W x y * (channelOutputPMF p W y)⁻¹,
              CompleteLattice.summable.hasSum_iff.2 <| by
                rw [ENNReal.tsum_mul_right, ← PMF.bind_apply, ← channelOutputPMF_def,
                  ENNReal.mul_inv_cancel hy ((channelOutputPMF p W).apply_ne_top y)]⟩) := rfl

/-- On a zero-probability output `y`, `bayesInvertChannel p W y` defaults to `p`. -/
theorem bayesInvertChannel_apply_of_eq_zero (p : PMF X) (W : DiscreteChannel X Y) {y : Y}
    (hy : channelOutputPMF p W y = 0) :
    bayesInvertChannel p W y = p := by
  classical
  simp [bayesInvertChannel, hy]

/-- On a positive-probability output `y`, `bayesInvertChannel p W y x` equals Bayes' quotient
`p x * W x y / channelOutputPMF p W y`. -/
theorem bayesInvertChannel_apply_of_ne_zero (p : PMF X) (W : DiscreteChannel X Y) {y : Y}
    (hy : channelOutputPMF p W y ≠ 0) (x : X) :
    bayesInvertChannel p W y x = p x * W x y / channelOutputPMF p W y := by
  classical
  simp only [bayesInvertChannel, hy, ↓reduceDIte, div_eq_mul_inv]
  rfl

/-- Real-valued Bayes' rule formula for `bayesInvertChannel` on positive-probability outputs. -/
theorem toReal_bayesInvertChannel_apply (p : PMF X) (W : DiscreteChannel X Y) {y : Y}
    (hy : 0 < (channelOutputPMF p W y).toReal) (x : X) :
    (bayesInvertChannel p W y x).toReal =
      (p x).toReal * (W x y).toReal / (channelOutputPMF p W y).toReal := by
  have hy0 : channelOutputPMF p W y ≠ 0 := by
    intro h0
    simp [h0] at hy
  rw [bayesInvertChannel_apply_of_ne_zero p W hy0, ENNReal.toReal_div, ENNReal.toReal_mul]

/-- Pointwise Bayes' rule identity $P_Y(y) P_{X|Y}(x \mid y) = P_X(x) P_{Y|X}(y \mid x)$,
unconditional even on zero-probability outputs. -/
theorem channelOutput_mul_bayesInvertChannel (p : PMF X) (W : DiscreteChannel X Y)
    (y : Y) (x : X) :
    channelOutputPMF p W y * bayesInvertChannel p W y x = p x * W x y := by
  by_cases hy : channelOutputPMF p W y = 0
  · rw [hy, zero_mul]
    have hle : p x * W x y ≤ channelOutputPMF p W y := by
      rw [channelOutputPMF_def, PMF.bind_apply]
      exact le_tsum (fun a ↦ p a * W a y) x
    exact (le_antisymm (hle.trans_eq hy) zero_le).symm
  · rw [bayesInvertChannel_apply_of_ne_zero p W hy, div_eq_mul_inv, mul_comm (p x * W x y),
      ← mul_assoc, ENNReal.mul_inv_cancel hy ((channelOutputPMF p W).apply_ne_top y), one_mul]

/-- Bayes inversion swaps the coordinates of the joint distribution:
`(channelOutputPMF p W) ⋉ bayesInvertChannel p W = (p ⋉ W).map Prod.swap`. -/
theorem channelJointPMF_bayesInvertChannel (p : PMF X) (W : DiscreteChannel X Y) :
    channelJointPMF (channelOutputPMF p W) (bayesInvertChannel p W) =
      (channelJointPMF p W).map Prod.swap := by
  classical
  ext ⟨y, x⟩
  rw [channelJointPMF_apply, channelOutput_mul_bayesInvertChannel, PMF.map_apply,
    tsum_eq_single (x, y)]
  · simp [channelJointPMF_apply]
  · rintro ⟨x', y'⟩ hne
    have hneq : (y, x) ≠ (y', x') := fun h ↦
      hne (Prod.ext (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm)
    simp [hneq]

/-- Consistency of Bayes inversion: pushing the output marginal `channelOutputPMF p W` back through
`bayesInvertChannel p W` recovers the exact input distribution `p`. -/
@[simp]
theorem channelOutputPMF_bayesInvertChannel (p : PMF X) (W : DiscreteChannel X Y) :
    channelOutputPMF (channelOutputPMF p W) (bayesInvertChannel p W) = p := by
  rw [← map_snd_channelJointPMF, channelJointPMF_bayesInvertChannel, PMF.map_comp,
    show Prod.snd ∘ (Prod.swap : X × Y → Y × X) = Prod.fst from rfl, map_fst_channelJointPMF]

/-- Symmetry of natural-base mutual information under Bayes channel inversion. -/
theorem channelMutualInfoNat_bayesInvertChannel [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat (channelOutputPMF p W) (bayesInvertChannel p W) =
      channelMutualInfoNat p W := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [← toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat,
    ← toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat,
    channelJointPMF_bayesInvertChannel, ← PMF.toMeasure_map _ _ measurable_swap, mutualInfo_swap]

/-- Pointwise `tsum` formula for `putJointPMF`. -/
theorem putJointPMF_apply (pX : PMF X) (W_UX : DiscreteChannel X U) (W_S : DiscreteChannel X Z)
    (u : U) (s : Z) :
    putJointPMF pX W_UX W_S (u, s) = ∑' x : X, pX x * W_UX x u * W_S x s := by
  classical
  rw [putJointPMF_def, PMF.bind_apply]
  refine tsum_congr fun x ↦ ?_
  rw [PMF.bind_apply, tsum_eq_single u]
  · rw [PMF.map_apply, tsum_eq_single s]
    · simp [mul_assoc]
    · intro s' hs'
      simp [hs'.symm]
  · intro u' hu'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun s' ↦ by simp [hu'.symm], mul_zero]

/-- Finite-sum formula for `putJointPMF` on a finite alphabet `X`. -/
theorem putJointPMF_apply_fintype [Fintype X] (pX : PMF X) (W_UX : DiscreteChannel X U)
    (W_S : DiscreteChannel X Z) (u : U) (s : Z) :
    putJointPMF pX W_UX W_S (u, s) = ∑ x : X, pX x * W_UX x u * W_S x s := by
  rw [putJointPMF_apply, tsum_fintype]

/-- Markov-chain time reversal from PUT (`S ← X → U`) to SIC (`U → X → S`): the joint law
`putJointPMF pX W_UX W_S` coincides with the SIC composed joint law using `bayesInvertChannel`. -/
theorem putJointPMF_eq_channelJointPMF_composeChannel (pX : PMF X) (W_UX : DiscreteChannel X U)
    (W_S : DiscreteChannel X Z) :
    putJointPMF pX W_UX W_S =
      channelJointPMF (channelOutputPMF pX W_UX)
        (composeChannel (bayesInvertChannel pX W_UX) W_S) := by
  ext ⟨u, s⟩
  rw [putJointPMF_apply, channelJointPMF_apply, composeChannel_apply]
  rw [show channelOutputPMF (bayesInvertChannel pX W_UX u) W_S s =
      ∑' x : X, bayesInvertChannel pX W_UX u x * W_S x s from PMF.bind_apply _ _ _,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x ↦ ?_
  rw [← mul_assoc, channelOutput_mul_bayesInvertChannel]

/-- Markov-chain time reversal from SIC (`U → X → S`) to PUT (`S ← X → U`): given consistent
`(pU, W_XU)` with `channelOutputPMF pU W_XU = pX`, the SIC composed joint law coincides with
`putJointPMF pX (bayesInvertChannel pU W_XU) W_S`. -/
theorem channelJointPMF_composeChannel_eq_putJointPMF {pX : PMF X} {pU : PMF U}
    {W_XU : DiscreteChannel U X} (hX : channelOutputPMF pU W_XU = pX)
    (W_S : DiscreteChannel X Z) :
    channelJointPMF pU (composeChannel W_XU W_S) =
      putJointPMF pX (bayesInvertChannel pU W_XU) W_S := by
  ext ⟨u, s⟩
  rw [putJointPMF_apply, channelJointPMF_apply, composeChannel_apply]
  rw [show channelOutputPMF (W_XU u) W_S s = ∑' x : X, W_XU u x * W_S x s from PMF.bind_apply _ _ _,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x ↦ ?_
  rw [← hX, channelOutput_mul_bayesInvertChannel, mul_assoc]

/-- Exact equality between the finite-alphabet joint-PMF mutual information of `putJointPMF` and
the Bayes-inverted composed channel mutual information. -/
@[simp]
theorem pmfMutualInfo_putJointPMF_eq [Fintype U] [Fintype Y]
    (pX : PMF X) (W_UX : DiscreteChannel X U) (W_Y : DiscreteChannel X Y) :
    pmfMutualInfo (putJointPMF pX W_UX W_Y) =
      channelMutualInfoNat (channelOutputPMF pX W_UX)
        (composeChannel (bayesInvertChannel pX W_UX) W_Y) := by
  rw [putJointPMF_eq_channelJointPMF_composeChannel, pmfMutualInfo_channelJointPMF]

/-- PUT → SIC structural equivalence: every feasible PUT privacy mechanism
`W_UX : DiscreteChannel X U` induces, via Bayes inversion, a feasible SIC strategy `(pU, W_XU)`
preserving all three mutual informations $I(U; X)$, $I(U; Y)$, and $I(U; Z)$. -/
theorem put_to_sic_feasible [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]
    {pX : PMF X} (W_Y : DiscreteChannel X Y) {W_Z : DiscreteChannel X Z}
    {R Θ : ℝ} {W_UX : DiscreteChannel X U}
    (hfeas : IsPUTFeasible pX W_Z R Θ W_UX) :
    ∃ (pU : PMF U) (W_XU : DiscreteChannel U X),
      IsSICFeasible pX W_Z R Θ pU W_XU ∧
        channelMutualInfoNat pU W_XU = channelMutualInfoNat pX W_UX ∧
        pmfMutualInfo (putJointPMF pX W_UX W_Y) =
          channelMutualInfoNat pU (composeChannel W_XU W_Y) ∧
        pmfMutualInfo (putJointPMF pX W_UX W_Z) =
          channelMutualInfoNat pU (composeChannel W_XU W_Z) := by
  refine ⟨channelOutputPMF pX W_UX, bayesInvertChannel pX W_UX, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, channelOutputPMF_bayesInvertChannel pX W_UX⟩
    · rw [channelMutualInfoNat_bayesInvertChannel]
      exact hfeas.1
    · rw [← pmfMutualInfo_putJointPMF_eq pX W_UX W_Z]
      exact hfeas.2
  · exact channelMutualInfoNat_bayesInvertChannel pX W_UX
  · exact pmfMutualInfo_putJointPMF_eq pX W_UX W_Y
  · exact pmfMutualInfo_putJointPMF_eq pX W_UX W_Z

/-- SIC → PUT structural equivalence: every feasible SIC pair `(pU, W_XU)` induces, via Bayes
inversion, a feasible PUT privacy mechanism `W_UX` preserving all three mutual informations
$I(U; X)$, $I(U; Y)$, and $I(U; Z)$. -/
theorem sic_to_put_feasible [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]
    {pX : PMF X} (W_Y : DiscreteChannel X Y) {W_Z : DiscreteChannel X Z}
    {R Θ : ℝ} {pU : PMF U} {W_XU : DiscreteChannel U X}
    (hfeas : IsSICFeasible pX W_Z R Θ pU W_XU) :
    ∃ W_UX : DiscreteChannel X U,
      IsPUTFeasible pX W_Z R Θ W_UX ∧
        channelMutualInfoNat pX W_UX = channelMutualInfoNat pU W_XU ∧
        pmfMutualInfo (putJointPMF pX W_UX W_Y) =
          channelMutualInfoNat pU (composeChannel W_XU W_Y) ∧
        pmfMutualInfo (putJointPMF pX W_UX W_Z) =
          channelMutualInfoNat pU (composeChannel W_XU W_Z) := by
  let W_UX : DiscreteChannel X U := bayesInvertChannel pU W_XU
  have hX : channelOutputPMF pU W_XU = pX := hfeas.2.2
  have hUX_eq : channelMutualInfoNat pX W_UX = channelMutualInfoNat pU W_XU := by
    rw [← hX]
    exact channelMutualInfoNat_bayesInvertChannel pU W_XU
  refine ⟨W_UX, ?_, hUX_eq, ?_, ?_⟩
  · refine ⟨hUX_eq.le.trans hfeas.1, ?_⟩
    rw [← channelJointPMF_composeChannel_eq_putJointPMF hX W_Z, pmfMutualInfo_channelJointPMF]
    exact hfeas.2.1
  · rw [← channelJointPMF_composeChannel_eq_putJointPMF hX W_Y, pmfMutualInfo_channelJointPMF]
  · rw [← channelJointPMF_composeChannel_eq_putJointPMF hX W_Z, pmfMutualInfo_channelJointPMF]

/-- Optimal utility of the Privacy–Utility Trade-off (PUT) problem over representation alphabet
`U`. -/
def putOptUtility (U : Type*) [Fintype U] [Fintype X] [Fintype Y] [Fintype Z] (pX : PMF X)
    (W_Y : DiscreteChannel X Y) (W_S : DiscreteChannel X Z) (R_X Θ_S : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ W_UX : DiscreteChannel X U,
    IsPUTFeasible pX W_S R_X Θ_S W_UX ∧ v = pmfMutualInfo (putJointPMF pX W_UX W_Y)}

/-- Definitional unfolding of `putOptUtility`. -/
lemma putOptUtility_def (U : Type*) [Fintype U] [Fintype X] [Fintype Y] [Fintype Z] (pX : PMF X)
    (W_Y : DiscreteChannel X Y) (W_S : DiscreteChannel X Z) (R_X Θ_S : ℝ) :
    putOptUtility U pX W_Y W_S R_X Θ_S =
      sSup {v : ℝ | ∃ W_UX : DiscreteChannel X U,
        IsPUTFeasible pX W_S R_X Θ_S W_UX ∧
          v = pmfMutualInfo (putJointPMF pX W_UX W_Y)} := rfl

/-- Exact equality of optimal utilities between the canonical PUT problem and the SIC problem. -/
theorem putOptUtility_eq_sicOptUtility (U : Type*) [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]
    (pX : PMF X) (W_Y : DiscreteChannel X Y) (W_Z : DiscreteChannel X Z) (R Θ : ℝ) :
    putOptUtility U pX W_Y W_Z R Θ = sicOptUtility U pX W_Y W_Z R Θ := by
  rw [putOptUtility_def, sicOptUtility_def]
  congr 1
  ext v
  constructor
  · rintro ⟨W_UX, hfeas, rfl⟩
    obtain ⟨pU, W_XU, hsic, _, hY, _⟩ := put_to_sic_feasible W_Y hfeas
    exact ⟨pU, W_XU, hsic, hY⟩
  · rintro ⟨pU, W_XU, hfeas, rfl⟩
    obtain ⟨W_UX, hput, _, hY, _⟩ := sic_to_put_feasible W_Y hfeas
    exact ⟨W_UX, hput, hY.symm⟩

/-- Channel composition is affine in the first channel under convex mixtures. -/
theorem composeChannel_channelMix_left {a b : ℝ≥0} (hab : a + b = 1)
    (W₁ W₂ : DiscreteChannel U X) (W_YX : DiscreteChannel X Y) :
    composeChannel (channelMix hab W₁ W₂) W_YX =
      channelMix hab (composeChannel W₁ W_YX) (composeChannel W₂ W_YX) := by
  funext u
  exact channelOutputPMF_mix_left hab (W₁ u) (W₂ u) W_YX

/-- Convexity of the composed mutual information $I(U; Y)$ in the conditional channel $P_{X|U}$ for
a fixed source distribution $P_U$ and fixed downstream channel $P_{Y|X}$. -/
theorem channelMutualInfoNat_composeChannel_channelMix_le [Fintype U] [Fintype Y]
    {a b : ℝ≥0} (hab : a + b = 1) (pU : PMF U) (W₁ W₂ : DiscreteChannel U X)
    (W_YX : DiscreteChannel X Y) :
    channelMutualInfoNat pU (composeChannel (channelMix hab W₁ W₂) W_YX) ≤
      (a : ℝ) * channelMutualInfoNat pU (composeChannel W₁ W_YX) +
        (b : ℝ) * channelMutualInfoNat pU (composeChannel W₂ W_YX) := by
  rw [composeChannel_channelMix_left hab W₁ W₂ W_YX]
  exact channelMutualInfoNat_channelMix_le hab pU
    (composeChannel W₁ W_YX) (composeChannel W₂ W_YX)

end PUTEquivalence

end Papers.arxiv_2510_13661

end
