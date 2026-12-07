module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lóránt Nagy, Miklós Rásonyi, "On the
   utility problem in a market where price impact is transient", arXiv:2511.12093 (v2),
   https://arxiv.org/abs/2511.12093v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12093.SingleStepCutoff
public import PaperLib.MeasureTheory.Function.RandomSubsequence

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Floor

/-!
# Single-Step Measurable Selection and Induction Envelope Bounds

Formalizes Section 4 Lemmas `\ref{lemma::harmas}`, `\ref{optimal_H}`,
`\ref{x_bound}`, and `\ref{lemma::lower_bd}` of Lóránt Nagy and Miklós Rásonyi, *"On the utility
problem in a market where price impact is transient"* (`arXiv:2511.12093v2`), under standard Lean
axioms.

Given a pointwise conditional essential supremum version $G(\omega, x, j)$ of
$\mathrm{ess\,sup}_{H \in \Xi} L(\omega, x, j, H)$ from `SingleStepCutoff`:
1. We establish substitution stability `IsFamilyEssSup` for $\mathcal{H}$-measurable state inputs
   $(X, J)$ (`Lemma \ref{lemma::harmas}`) and construct an $\mathcal{H}$-measurable optimal
   action $H^*$ attaining $G(\omega, X(\omega), J(\omega)) = L(\omega, X(\omega), J(\omega),
   H^*(\omega))$ almost surely (`Lemma \ref{optimal_H}`) by compact-cell finite-range
   discretization, `exists_actionCutoff_le`, and Kabanov–Stricker measurable subsequence
   extraction (`exists_measurable_subseq_tendsto_trim_ae`).
2. We construct an $\mathcal{H}$-measurable, everywhere continuous, pathwise monotone upper
   envelope $\bar{G}(\omega, x) \le C$ tending to $-\infty$ as $x \to -\infty$
   (`Lemma \ref{x_bound}`), verifying `HasStepUpperEnvelope` at the preceding time step.
3. We establish a uniform local integrable lower bound $M_1 \in L^1(P, \mathcal{H})$ for
   $G(\omega, x + \kappa_{s+1}(\omega, (j_1, \ldots, j_{s+1})), j)$ on compact cubes
   $[-m, m]^{d+1}$ (`Lemma \ref{lemma::lower_bd}`), verifying `HasStepLowerBound` at the
   preceding time step.

## Main declarations

* `Papers.arxiv_2511_12093.actionPayoffFamilyComp`,
  `Papers.arxiv_2511_12093.isFamilyEssSup_comp_pointwiseEssSupVersion`,
  `Papers.arxiv_2511_12093.familyEssSup_comp_ae_eq`: substitution of $\mathcal{H}$-measurable
  state variables $(X, J)$ into the conditional essential supremum (`Lemma \ref{lemma::harmas}`).
* `Papers.arxiv_2511_12093.exists_optimal_action`: existence of an $\mathcal{H}$-measurable
  optimal action $H^*$ attaining $G(\omega, X(\omega), J(\omega))$ almost surely
  (`Lemma \ref{optimal_H}`).
* `Papers.arxiv_2511_12093.exists_upperEnvelope_of_pointwiseEssSup`,
  `Papers.arxiv_2511_12093.IsPointwiseEssSupVersion.hasStepUpperEnvelope_of_exists`,
  `Papers.arxiv_2511_12093.IsPointwiseEssSupVersion.hasStepUpperEnvelope`: action-independent
  upper envelope $\bar{G}(\omega, x)$ (`Lemma \ref{x_bound}`).
* `Papers.arxiv_2511_12093.exists_lowerBound_of_pointwiseEssSup`,
  `Papers.arxiv_2511_12093.IsPointwiseEssSupVersion.hasStepLowerBound`: uniform local integrable
  lower bound on compact cubes (`Lemma \ref{lemma::lower_bd}`).

## Source correspondence

Corresponds to `impfin.tex` (`arXiv:2511.12093v2`), Section 4
(`\label{single}`, lines 959–1274):
* `Lemma \ref{lemma::harmas}` and `\eqref{fin1}`–`\eqref{fin3}`: `actionPayoffFamilyComp`,
  `isFamilyEssSup_comp_pointwiseEssSupVersion`, `familyEssSup_comp_ae_eq`.
* `Lemma \ref{optimal_H}` and `\eqref{krokodil0}`–`\eqref{beka0}`: `exists_optimal_action`.
* `Lemma \ref{x_bound}`: `exists_upperEnvelope_of_pointwiseEssSup`,
  `IsPointwiseEssSupVersion.hasStepUpperEnvelope_of_exists`,
  `IsPointwiseEssSupVersion.hasStepUpperEnvelope`.
* `Lemma \ref{lemma::lower_bd}` and `\eqref{hamv}`: `exists_lowerBound_of_pointwiseEssSup`,
  `IsPointwiseEssSupVersion.hasStepLowerBound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_12093

open Bornology Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Substitution into Pointwise Essential Supremum and Optimal Action -/

section SubstitutionAndOptimalAction

variable {Ω : Type*}

/-- Family of $\mathcal{H}$-measurable action payoffs
$\{\omega \mapsto L(\omega, X(\omega), J(\omega), H(\omega)) \mid H : \Omega \to \mathbb{R},\,
\mathrm{Measurable}[\mathcal{H}]\, H\}$ at $\mathcal{H}$-measurable state variables $(X, J)$. -/
@[expose] def actionPayoffFamilyComp (ℋ : MeasurableSpace Ω) {d : ℕ}
    (L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ) (X : Ω → ℝ) (J : Ω → Fin d → ℝ) : Set (Ω → ℝ) :=
  {U : Ω → ℝ | ∃ H : Ω → ℝ, Measurable[ℋ] H ∧ U = fun ω ↦ L ω (X ω) (J ω) (H ω)}

/-- Definitional unfolding of `actionPayoffFamilyComp`. -/
theorem actionPayoffFamilyComp_def (ℋ : MeasurableSpace Ω) {d : ℕ}
    (L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ) (X : Ω → ℝ) (J : Ω → Fin d → ℝ) :
    actionPayoffFamilyComp ℋ L X J =
      {U : Ω → ℝ | ∃ H : Ω → ℝ, Measurable[ℋ] H ∧ U = fun ω ↦ L ω (X ω) (J ω) (H ω)} :=
  rfl

/-- Membership characterization for `actionPayoffFamilyComp`. -/
@[simp, grind =]
theorem mem_actionPayoffFamilyComp_iff {ℋ : MeasurableSpace Ω} {d : ℕ}
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} {X : Ω → ℝ} {J : Ω → Fin d → ℝ} {U : Ω → ℝ} :
    U ∈ actionPayoffFamilyComp ℋ L X J ↔
      ∃ H : Ω → ℝ, Measurable[ℋ] H ∧ U = fun ω ↦ L ω (X ω) (J ω) (H ω) :=
  Iff.rfl

/-- `actionPayoffFamilyComp` is nonempty, witnessed by the zero action $H \equiv 0$. -/
theorem actionPayoffFamilyComp_nonempty (ℋ : MeasurableSpace Ω) {d : ℕ}
    (L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ) (X : Ω → ℝ) (J : Ω → Fin d → ℝ) :
    (actionPayoffFamilyComp ℋ L X J).Nonempty :=
  ⟨fun ω ↦ L ω (X ω) (J ω) 0, 0, measurable_const, rfl⟩

private lemma actionPayoffFamilyComp_max_mem {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {M : TransientMarket P ℱ} {d : ℕ} {ℋ : MeasurableSpace Ω}
    {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ}
    (hL : IsCondExpVersion M d ℋ G₀ L) {X : Ω → ℝ} {J : Ω → Fin d → ℝ}
    (hX : Measurable[ℋ] X) (hJ : Measurable[ℋ] J)
    {U₁ U₂ : Ω → ℝ} (hU₁ : U₁ ∈ actionPayoffFamilyComp ℋ L X J)
    (hU₂ : U₂ ∈ actionPayoffFamilyComp ℋ L X J) :
    (fun ω ↦ max (U₁ ω) (U₂ ω)) ∈ actionPayoffFamilyComp ℋ L X J := by
  classical
  obtain ⟨H₁, hH₁, rfl⟩ := hU₁
  obtain ⟨H₂, hH₂, rfl⟩ := hU₂
  let H_sharp : Ω → ℝ := fun ω ↦
    if L ω (X ω) (J ω) (H₁ ω) ≤ L ω (X ω) (J ω) (H₂ ω) then H₂ ω else H₁ ω
  have h_set : MeasurableSet[ℋ]
      {ω : Ω | L ω (X ω) (J ω) (H₁ ω) ≤ L ω (X ω) (J ω) (H₂ ω)} :=
    measurableSet_le (hL.measurable_comp hX hJ hH₁) (hL.measurable_comp hX hJ hH₂)
  refine ⟨H_sharp, Measurable.ite h_set hH₂ hH₁, ?_⟩
  ext ω
  dsimp only [H_sharp]
  split_ifs with hle
  · exact max_eq_right hle
  · exact max_eq_left (le_of_not_ge hle)

private lemma isFamilyEssSup_comp_of_finite_range {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {M : TransientMarket P ℱ} {d : ℕ}
    {ℋ : MeasurableSpace Ω} {hℋ : ℋ ≤ mΩ}
    {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ}
    {G : Ω → ℝ → (Fin d → ℝ) → ℝ}
    (hL : IsCondExpVersion M d ℋ G₀ L)
    (hG : IsPointwiseEssSupVersion P d ℋ hℋ L G)
    {X₀ : Ω → ℝ} {J₀ : Ω → Fin d → ℝ}
    (hX₀ : Measurable[ℋ] X₀) (hJ₀ : Measurable[ℋ] J₀)
    (S : Finset (ℝ × (Fin d → ℝ))) (hS : ∀ ω : Ω, (X₀ ω, J₀ ω) ∈ S) :
    IsFamilyEssSup (P.trim hℋ) (actionPayoffFamilyComp ℋ L X₀ J₀)
      (fun ω ↦ G ω (X₀ ω) (J₀ ω)) := by
  let μ := P.trim hℋ
  refine (isFamilyEssSup_iff μ (actionPayoffFamilyComp ℋ L X₀ J₀)
    (fun ω ↦ G ω (X₀ ω) (J₀ ω))).mpr
    ⟨(hG.measurable_comp hX₀ hJ₀).aemeasurable, ?_, ?_⟩
  · rintro _ ⟨H, hH, rfl⟩
    have h_all_P : ∀ᵐ ω ∂P, ∀ p ∈ S, L ω p.1 p.2 (H ω) ≤ G ω p.1 p.2 :=
      (ae_ball_iff S.countable_toSet).mpr fun p _ ↦ hG.le_ae p.1 p.2 hH
    have h_P : (fun ω ↦ L ω (X₀ ω) (J₀ ω) (H ω)) ≤ᵐ[P] fun ω ↦ G ω (X₀ ω) (J₀ ω) :=
      h_all_P.mono fun ω hω ↦ hω (X₀ ω, J₀ ω) (hS ω)
    have h_bad : MeasurableSet[ℋ]
        {ω : Ω | ¬ L ω (X₀ ω) (J₀ ω) (H ω) ≤ G ω (X₀ ω) (J₀ ω)} :=
      (measurableSet_le (hL.measurable_comp hX₀ hJ₀ hH) (hG.measurable_comp hX₀ hJ₀)).compl
    rw [Filter.EventuallyLE, ae_iff, trim_measurableSet_eq hℋ h_bad]
    exact ae_iff.mp h_P
  · intro Z hZ hUZ
    let Z' : Ω → ℝ := hZ.mk Z
    have hZ'_meas : Measurable[ℋ] Z' := hZ.measurable_mk
    have hZZ' : Z =ᵐ[μ] Z' := hZ.ae_eq_mk
    have h_each : ∀ p ∈ S, ∀ᵐ ω ∂P, (X₀ ω, J₀ ω) = p → G ω p.1 p.2 ≤ Z' ω := by
      intro p _
      let E : Set Ω := {ω : Ω | (X₀ ω, J₀ ω) = p}
      have hE_meas : MeasurableSet[ℋ] E :=
        (hX₀.prodMk hJ₀) (measurableSet_singleton p)
      let Zp : Ω → ℝ := fun ω ↦ if ω ∈ E then Z' ω else G ω p.1 p.2
      have hZp_meas : Measurable[ℋ] Zp :=
        Measurable.ite hE_meas hZ'_meas
          (hG.measurable_comp measurable_const measurable_const)
      have hV_trim : ∀ V ∈ actionPayoffFamily ℋ L p.1 p.2, V ≤ᵐ[μ] Zp := by
        intro V hV
        obtain ⟨H, hH, rfl⟩ := mem_actionPayoffFamily_iff.mp hV
        have hU_mem : (fun ω ↦ L ω (X₀ ω) (J₀ ω) (H ω)) ∈ actionPayoffFamilyComp ℋ L X₀ J₀ :=
          ⟨H, hH, rfl⟩
        have hU_le_Z' : (fun ω ↦ L ω (X₀ ω) (J₀ ω) (H ω)) ≤ᵐ[P] Z' :=
          ae_of_ae_trim hℋ ((hUZ _ hU_mem).trans hZZ'.le)
        have hV_le_Zp_P : (fun ω ↦ L ω p.1 p.2 (H ω)) ≤ᵐ[P] Zp := by
          filter_upwards [hU_le_Z', hG.le_ae p.1 p.2 hH] with ω hω₁ hω₂
          dsimp only [Zp]
          split_ifs with hωE
          · have hX_eq : X₀ ω = p.1 := congrArg Prod.fst hωE
            have hJ_eq : J₀ ω = p.2 := congrArg Prod.snd hωE
            simpa only [hX_eq, hJ_eq] using hω₁
          · exact hω₂
        have h_bad_V : MeasurableSet[ℋ] {ω : Ω | ¬ L ω p.1 p.2 (H ω) ≤ Zp ω} :=
          (measurableSet_le (hL.measurable_comp measurable_const measurable_const hH)
            hZp_meas).compl
        rw [Filter.EventuallyLE, ae_iff, trim_measurableSet_eq hℋ h_bad_V]
        exact ae_iff.mp hV_le_Zp_P
      have hG_le_Zp : (fun ω ↦ G ω p.1 p.2) ≤ᵐ[P] Zp :=
        ae_of_ae_trim hℋ ((hG.isFamilyEssSup p.1 p.2).ae_le hZp_meas.aemeasurable hV_trim)
      filter_upwards [hG_le_Zp] with ω hω hωE
      have hmem : ω ∈ E := hωE
      simpa only [Zp, hmem, ↓reduceIte] using hω
    have h_all_P : (fun ω ↦ G ω (X₀ ω) (J₀ ω)) ≤ᵐ[P] Z' := by
      filter_upwards [(ae_ball_iff S.countable_toSet).mpr h_each] with ω hω
      exact hω (X₀ ω, J₀ ω) (hS ω) rfl
    have h_bad_G : MeasurableSet[ℋ] {ω : Ω | ¬ G ω (X₀ ω) (J₀ ω) ≤ Z' ω} :=
      (measurableSet_le (hG.measurable_comp hX₀ hJ₀) hZ'_meas).compl
    have h_trim_Z' : (fun ω ↦ G ω (X₀ ω) (J₀ ω)) ≤ᵐ[μ] Z' := by
      rw [Filter.EventuallyLE, ae_iff, trim_measurableSet_eq hℋ h_bad_G]
      exact ae_iff.mp h_all_P
    exact h_trim_Z'.trans hZZ'.symm.le

private noncomputable def gridUnit (n : ℕ) (x : ℝ) : ℝ :=
  min 1 (max 0 ((⌊((n : ℝ) + 1) * x⌋ : ℝ) / ((n : ℝ) + 1)))

private noncomputable def gridUnitSet (n : ℕ) : Finset ℝ :=
  (Finset.range (n + 2)).image (fun k : ℕ ↦ min 1 ((k : ℝ) / ((n : ℝ) + 1)))

private lemma measurable_gridUnit (n : ℕ) : Measurable (gridUnit n) := by
  have h1 : Measurable (fun x : ℝ ↦ (⌊((n : ℝ) + 1) * x⌋ : ℝ) / ((n : ℝ) + 1)) :=
    ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      (Int.measurable_floor.comp (measurable_const.mul measurable_id))).div_const _
  exact measurable_const.min (measurable_const.max h1)

private lemma gridUnit_mem_Icc (n : ℕ) (x : ℝ) : gridUnit n x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩

private lemma gridUnit_mem_gridUnitSet (n : ℕ) (x : ℝ) : gridUnit n x ∈ gridUnitSet n := by
  dsimp only [gridUnit, gridUnitSet]
  rw [Finset.mem_image]
  set z : ℤ := ⌊((n : ℝ) + 1) * x⌋
  by_cases hz0 : z ≤ 0
  · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    have hz_nonpos : (z : ℝ) ≤ 0 := by exact_mod_cast hz0
    have h_le : (z : ℝ) / ((n : ℝ) + 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hz_nonpos (by positivity)
    simp [max_eq_left h_le]
  · push Not at hz0
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hz0.le
    by_cases hkn : k < n + 2
    · refine ⟨k, Finset.mem_range.mpr hkn, ?_⟩
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) / ((n : ℝ) + 1) := by positivity
      simp [hk, max_eq_right hk_nn]
    · refine ⟨n + 1, Finset.mem_range.mpr (by omega), ?_⟩
      have hn1_le : ((n : ℝ) + 1) / ((n : ℝ) + 1) ≤ (z : ℝ) / ((n : ℝ) + 1) := by
        have hk_ge : (n + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show n + 1 ≤ k by omega)
        rw [hk, Int.cast_natCast]
        exact div_le_div_of_nonneg_right hk_ge (by positivity)
      have h_one : ((n : ℝ) + 1) / ((n : ℝ) + 1) = 1 := div_self (by positivity)
      rw [h_one] at hn1_le
      have h_ge1 : (1 : ℝ) ≤ max 0 ((z : ℝ) / ((n : ℝ) + 1)) := hn1_le.trans (le_max_right 0 _)
      rw [min_eq_left h_ge1]
      push_cast
      rw [h_one, min_self]

private lemma abs_gridUnit_sub_le (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |gridUnit n x - x| ≤ 1 / ((n : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set y : ℝ := ((n : ℝ) + 1) * x
  have hy0 : 0 ≤ y := mul_nonneg hn_pos.le hx0
  have hy_hi : y ≤ (n : ℝ) + 1 := by
    calc y = ((n : ℝ) + 1) * x := rfl
      _ ≤ ((n : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left hx1 hn_pos.le
      _ = (n : ℝ) + 1 := mul_one _
  have hfl_nn : (0 : ℝ) ≤ (⌊y⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hy0
  have hfl_le : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
  have hfl_gt : y < (⌊y⌋ : ℝ) + 1 := Int.lt_floor_add_one y
  have hq0 : 0 ≤ (⌊y⌋ : ℝ) / ((n : ℝ) + 1) := div_nonneg hfl_nn hn_pos.le
  have hqx : (⌊y⌋ : ℝ) / ((n : ℝ) + 1) ≤ x := by
    rw [div_le_iff₀ hn_pos]
    linarith [show x * ((n : ℝ) + 1) = y by ring]
  have hq1 : (⌊y⌋ : ℝ) / ((n : ℝ) + 1) ≤ 1 := hqx.trans hx1
  have hgu : gridUnit n x = (⌊y⌋ : ℝ) / ((n : ℝ) + 1) := by
    dsimp only [gridUnit]
    rw [max_eq_right hq0, min_eq_right hq1]
  rw [hgu, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hqx)]
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos]
  linarith [show x * ((n : ℝ) + 1) = y by ring]

private noncomputable def gridInterval (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  a + (b - a) * gridUnit n ((x - a) / (b - a))

private noncomputable def gridIntervalSet (a b : ℝ) (n : ℕ) : Finset ℝ :=
  (gridUnitSet n).image (fun u ↦ a + (b - a) * u)

private lemma measurable_gridInterval (a b : ℝ) (n : ℕ) : Measurable (gridInterval a b n) :=
  measurable_const.add
    (measurable_const.mul ((measurable_gridUnit n).comp ((measurable_id.sub_const a).div_const _)))

private lemma gridInterval_mem_Icc {a b : ℝ} (hab : a ≤ b) (n : ℕ) (x : ℝ) :
    gridInterval a b n x ∈ Set.Icc a b := by
  have hu := gridUnit_mem_Icc n ((x - a) / (b - a))
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  refine ⟨?_, ?_⟩
  · dsimp only [gridInterval]
    nlinarith [hu.1]
  · dsimp only [gridInterval]
    nlinarith [hu.2]

private lemma gridInterval_mem_gridIntervalSet (a b : ℝ) (n : ℕ) (x : ℝ) :
    gridInterval a b n x ∈ gridIntervalSet a b n :=
  Finset.mem_image_of_mem _ (gridUnit_mem_gridUnitSet n _)

private lemma abs_gridInterval_sub_le {a b : ℝ} (hab : a ≤ b) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    |gridInterval a b n x - x| ≤ (b - a) / ((n : ℝ) + 1) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [gridInterval, le_antisymm hx.2 hx.1]
  · have hba : 0 < b - a := sub_pos.mpr hlt
    have hu0 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) hba.le
    have hu1 : (x - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hx.2 a)
    have h_id : gridInterval a b n x - x =
        (b - a) * (gridUnit n ((x - a) / (b - a)) - (x - a) / (b - a)) := by
      dsimp only [gridInterval]
      field_simp
      ring
    rw [h_id, abs_mul, abs_of_pos hba]
    exact (mul_le_mul_of_nonneg_left (abs_gridUnit_sub_le n hu0 hu1) hba.le).trans_eq
      (mul_one_div (b - a) _)

private lemma exists_measurable_natFind_ge_set {ℋ : MeasurableSpace Ω}
    {B : ℕ → Set Ω} (hB_meas : ∀ k : ℕ, MeasurableSet[ℋ] (B k)) :
    ∃ τ : Ω → ℕ, Measurable[ℋ] τ ∧
      ∀ ω : Ω, (∃ k : ℕ, ω ∈ B k) → ω ∈ B (τ ω) := by
  classical
  let τ : Ω → ℕ := fun ω ↦ if h : ∃ k : ℕ, ω ∈ B k then Nat.find h else 0
  have hτ_spec : ∀ ω : Ω, (∃ k : ℕ, ω ∈ B k) → ω ∈ B (τ ω) := fun ω h ↦ by
    simp only [τ, h, ↓reduceDIte]
    exact Nat.find_spec h
  have h_singleton : ∀ k : ℕ, MeasurableSet[ℋ] (τ ⁻¹' {k}) := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · convert (hB_meas 0).union (MeasurableSet.iUnion hB_meas).compl using 1
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff,
        Set.mem_iUnion, not_exists, τ]
      by_cases h : ∃ n : ℕ, ω ∈ B n
      · simp only [h, ↓reduceDIte, Nat.find_eq_iff]
        refine ⟨fun ⟨h0, _⟩ ↦ Or.inl h0, ?_⟩
        rintro (h0 | hnone)
        · exact ⟨h0, fun j hj ↦ False.elim (Nat.not_lt_zero j hj)⟩
        · obtain ⟨n, hn⟩ := h
          exact False.elim (hnone n hn)
      · simp only [h, ↓reduceDIte, true_iff]
        exact Or.inr (not_exists.mp h)
    · convert (hB_meas k).inter (MeasurableSet.iInter fun j : Fin k ↦ (hB_meas j.1).compl)
        using 1
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff, τ]
      by_cases h : ∃ n : ℕ, ω ∈ B n
      · simp only [h, ↓reduceDIte, Nat.find_eq_iff]
        exact ⟨fun ⟨hk, hlt⟩ ↦ ⟨hk, fun j ↦ hlt j.1 j.2⟩,
          fun ⟨hk, hlt⟩ ↦ ⟨hk, fun j hj ↦ hlt ⟨j, hj⟩⟩⟩
      · simp only [h, ↓reduceDIte, hk0.symm, false_iff, not_and]
        exact fun hmem _ ↦ False.elim (h ⟨k, hmem⟩)
  have hτ_meas : Measurable[ℋ] τ := fun s _ ↦ by
    have h_pre : τ ⁻¹' s = ⋃ k : ℕ, if k ∈ s then τ ⁻¹' {k} else ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion]
      refine ⟨fun hmem ↦ ⟨τ ω, by simp [hmem]⟩, ?_⟩
      rintro ⟨k, hk⟩
      by_cases hks : k ∈ s
      · simp only [hks, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff] at hk
        rwa [hk]
      · simp [hks] at hk
    rw [h_pre]
    exact MeasurableSet.iUnion fun k ↦ by
      split_ifs
      · exact h_singleton k
      · exact @MeasurableSet.empty Ω ℋ
  exact ⟨τ, hτ_meas, hτ_spec⟩

private lemma exists_approx_action_of_finite_range {ℋ mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} {hℋ : ℋ ≤ mΩ}
    {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ}
    {G : Ω → ℝ → (Fin d → ℝ) → ℝ}
    (hL : IsCondExpVersion M d ℋ G₀ L)
    (hG : IsPointwiseEssSupVersion P d ℋ hℋ L G)
    {X₀ : Ω → ℝ} {J₀ : Ω → Fin d → ℝ}
    (hX₀ : Measurable[ℋ] X₀) (hJ₀ : Measurable[ℋ] J₀)
    (S : Finset (ℝ × (Fin d → ℝ))) (hS : ∀ ω : Ω, (X₀ ω, J₀ ω) ∈ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Ω → ℝ, Measurable[ℋ] H ∧
      ∀ᵐ ω ∂P, G ω (X₀ ω) (J₀ ω) - ε ≤ L ω (X₀ ω) (J₀ ω) (H ω) := by
  let μ := P.trim hℋ
  let 𝒰 := actionPayoffFamilyComp ℋ L X₀ J₀
  have h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable[ℋ] U μ := by
    rintro _ ⟨H, hH, rfl⟩
    exact (hL.measurable_comp hX₀ hJ₀ hH).aemeasurable
  have h_ess := isFamilyEssSup_comp_of_finite_range hL hG hX₀ hJ₀ S hS
  have hB : ∃ B : Ω → ℝ, AEMeasurable[ℋ] B μ ∧ ∀ U ∈ 𝒰, U ≤ᵐ[P] B :=
    ⟨fun ω ↦ G ω (X₀ ω) (J₀ ω), h_ess.aemeasurable,
      fun _ hU ↦ ae_of_ae_trim hℋ (h_ess.le_ae hU)⟩
  obtain ⟨u, hu_mem, _, hu_tend⟩ := exists_monotone_seq_tendsto_ae_familyEssSup_trim hℋ
    (actionPayoffFamilyComp_nonempty ℋ L X₀ J₀) h𝒰_meas hB
    (fun _ hU _ hV ↦ actionPayoffFamilyComp_max_mem hL hX₀ hJ₀ hU hV)
  have h_fam_ess : IsFamilyEssSup μ 𝒰 (familyEssSup μ 𝒰) :=
    isFamilyEssSup_familyEssSup (μ := μ) (actionPayoffFamilyComp_nonempty ℋ L X₀ J₀) h𝒰_meas
      ⟨fun ω ↦ G ω (X₀ ω) (J₀ ω), h_ess.aemeasurable, fun _ hU ↦ h_ess.le_ae hU⟩
  have h_fam_eq : familyEssSup μ 𝒰 =ᵐ[P] fun ω ↦ G ω (X₀ ω) (J₀ ω) :=
    ae_of_ae_trim hℋ (h_fam_ess.ae_eq h_ess)
  choose H_seq hH_seq_meas hH_seq_eq using fun k : ℕ ↦ hu_mem k
  let B : ℕ → Set Ω := fun k ↦
    {ω : Ω | G ω (X₀ ω) (J₀ ω) - ε ≤ L ω (X₀ ω) (J₀ ω) (H_seq k ω)}
  have hB_meas : ∀ k : ℕ, MeasurableSet[ℋ] (B k) := fun k ↦
    measurableSet_le ((hG.measurable_comp hX₀ hJ₀).sub measurable_const)
      (hL.measurable_comp hX₀ hJ₀ (hH_seq_meas k))
  obtain ⟨τ, hτ_meas, hτ_spec⟩ := exists_measurable_natFind_ge_set hB_meas
  let H_opt : Ω → ℝ := fun ω ↦ H_seq (τ ω) ω
  have hH_opt_meas : Measurable[ℋ] H_opt :=
    @measurable_comp_nat Ω ℝ ℋ _ H_seq hH_seq_meas τ hτ_meas
  refine ⟨H_opt, hH_opt_meas, ?_⟩
  filter_upwards [hu_tend, h_fam_eq] with ω hω_tend hω_eq
  rw [hω_eq] at hω_tend
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hω_tend) ε hε
  have hK_dist := abs_lt.mp (by simpa [Real.dist_eq] using hK K le_rfl)
  have h_ex : ∃ k : ℕ, ω ∈ B k := by
    refine ⟨K, ?_⟩
    have huK : u K ω = L ω (X₀ ω) (J₀ ω) (H_seq K ω) := congrFun (hH_seq_eq K) ω
    dsimp only [B, Set.mem_ofPred_eq]
    linarith
  exact hτ_spec ω h_ex

private lemma cell_optimal_and_upper_bound {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hd : d < M.T)
    (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    (hℋ_null : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℋ] s)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀)
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M d ℋ G₀ L)
    {G : Ω → ℝ → (Fin d → ℝ) → ℝ}
    (hG : IsPointwiseEssSupVersion P d ℋ (hℋ𝒢.trans h𝒢m) L G)
    (l : ℤ) (m : ℕ) {X : Ω → ℝ} {J : Ω → Fin d → ℝ}
    (hX : Measurable[ℋ] X) (hJ : Measurable[ℋ] J)
    (hX_cell : ∀ ω : Ω, X ω ∈ Set.Icc (l : ℝ) ((l : ℝ) + 1))
    (hJ_cell : ∀ (ω : Ω) (i : Fin d), |J ω i| ≤ (m : ℝ)) :
    (∃ Hbar : Ω → ℝ, Measurable[ℋ] Hbar ∧
      ∀ᵐ ω ∂P, G ω (X ω) (J ω) = L ω (X ω) (J ω) (Hbar ω)) ∧
    ∀ {H : Ω → ℝ}, Measurable[ℋ] H →
      ∀ᵐ ω ∂P, L ω (X ω) (J ω) (H ω) ≤ G ω (X ω) (J ω) := by
  have hℋ : ℋ ≤ mΩ := hℋ𝒢.trans h𝒢m
  let Xn : ℕ → Ω → ℝ := fun n ω ↦ gridInterval (l : ℝ) ((l : ℝ) + 1) n (X ω)
  let Jn : ℕ → Ω → Fin d → ℝ := fun n ω i ↦ gridInterval (-(m : ℝ)) (m : ℝ) n (J ω i)
  have hXn_meas : ∀ n : ℕ, Measurable[ℋ] (Xn n) := fun n ↦
    (measurable_gridInterval (l : ℝ) ((l : ℝ) + 1) n).comp hX
  have hJn_meas : ∀ n : ℕ, Measurable[ℋ] (Jn n) := fun n ↦
    (@measurable_pi_iff Ω (Fin d) (fun _ ↦ ℝ) ℋ _ (Jn n)).mpr fun i ↦
      (measurable_gridInterval (-(m : ℝ)) (m : ℝ) n).comp ((measurable_pi_apply i).comp hJ)
  let Sn : ℕ → Finset (ℝ × (Fin d → ℝ)) := fun n ↦
    gridIntervalSet (l : ℝ) ((l : ℝ) + 1) n ×ˢ
      Fintype.piFinset fun _ : Fin d ↦ gridIntervalSet (-(m : ℝ)) (m : ℝ) n
  have hSn_mem : ∀ (n : ℕ) (ω : Ω), (Xn n ω, Jn n ω) ∈ Sn n := fun n ω ↦
    Finset.mem_product.mpr ⟨gridInterval_mem_gridIntervalSet _ _ n (X ω),
      Fintype.mem_piFinset.mpr fun i ↦ gridInterval_mem_gridIntervalSet _ _ n (J ω i)⟩
  have hXn_tendsto : ∀ ω : Ω, Tendsto (fun n : ℕ ↦ Xn n ω) atTop (𝓝 (X ω)) := by
    intro ω
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat)
    intro n
    have h1 := abs_gridInterval_sub_le (by linarith : (l : ℝ) ≤ (l : ℝ) + 1) n (hX_cell ω)
    simpa [Xn, Real.norm_eq_abs] using h1
  have hJn_tendsto : ∀ ω : Ω, Tendsto (fun n : ℕ ↦ Jn n ω) atTop (𝓝 (J ω)) := by
    intro ω
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    have h_lim_zero : Tendsto (fun n : ℕ ↦ 2 * (m : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * (m : ℝ))
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ h_lim_zero)
    intro n
    have hji : J ω i ∈ Set.Icc (-(m : ℝ)) (m : ℝ) := abs_le.mp (hJ_cell ω i)
    have h1 := abs_gridInterval_sub_le (by linarith [Nat.cast_nonneg (α := ℝ) m] :
      -(m : ℝ) ≤ (m : ℝ)) n hji
    have h_diff : (m : ℝ) - -(m : ℝ) = 2 * (m : ℝ) := by ring
    rw [h_diff, div_eq_mul_one_div] at h1
    simpa [Jn, Real.norm_eq_abs] using h1
  have h_upper : ∀ {H : Ω → ℝ}, Measurable[ℋ] H →
      ∀ᵐ ω ∂P, L ω (X ω) (J ω) (H ω) ≤ G ω (X ω) (J ω) := by
    intro H hH
    have h_step : ∀ n : ℕ, ∀ᵐ ω ∂P,
        L ω (Xn n ω) (Jn n ω) (H ω) ≤ G ω (Xn n ω) (Jn n ω) := fun n ↦
      ae_of_ae_trim hℋ
        ((isFamilyEssSup_comp_of_finite_range hL hG (hXn_meas n) (hJn_meas n) (Sn n)
          (hSn_mem n)).le_ae ⟨H, hH, rfl⟩)
    filter_upwards [ae_all_iff.mpr h_step] with ω hω
    have hL_cont : Continuous (fun p : ℝ × (Fin d → ℝ) ↦ L ω p.1 p.2 (H ω)) :=
      (hL.continuous ω).comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    have hG_cont : Continuous (fun p : ℝ × (Fin d → ℝ) ↦ G ω p.1 p.2) := hG.continuous ω
    have h_pair : Tendsto (fun n : ℕ ↦ (Xn n ω, Jn n ω)) atTop (𝓝 (X ω, J ω)) := by
      rw [nhds_prod_eq]
      exact (hXn_tendsto ω).prodMk (hJn_tendsto ω)
    exact le_of_tendsto_of_tendsto (hL_cont.tendsto _ |>.comp h_pair)
      (hG_cont.tendsto _ |>.comp h_pair) (Eventually.of_forall hω)
  refine ⟨?_, h_upper⟩
  choose Hn hHn_meas hHn_ge using fun n : ℕ ↦
    exists_approx_action_of_finite_range hL hG (hXn_meas n) (hJn_meas n) (Sn n) (hSn_mem n)
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  obtain ⟨K, hK_meas, _, hK_cut⟩ := exists_actionCutoff_le hd hℋ𝒢 h𝒢m hℋ_null hA1 hA2 hA3 hL l m
  let Htilde : ℕ → Ω → ℝ := fun n ω ↦ if |Hn n ω| ≤ (K ω : ℝ) then Hn n ω else 0
  have hHtilde_meas : ∀ n : ℕ, Measurable[ℋ] (Htilde n) := fun n ↦
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp (hHn_meas n))
      (measurable_from_nat.comp hK_meas)) (hHn_meas n) measurable_const
  have hHtilde_bdd : ∀ (n : ℕ) (ω : Ω), ‖Htilde n ω‖ ≤ (K ω : ℝ) := fun n ω ↦ by
    dsimp only [Htilde]
    rw [Real.norm_eq_abs]
    split_ifs with h
    · exact h
    · simp
  have hHtilde_liminf : ∀ᵐ ω ∂P,
      liminf (fun n : ℕ ↦ (‖Htilde n ω‖ : EReal)) atTop < ⊤ :=
    Eventually.of_forall fun ω ↦
      (liminf_ereal_norm_lt_top_iff_frequently_nat_bounded (fun n ↦ Htilde n ω)).mpr
        ⟨K ω, fun N ↦ ⟨N, le_rfl, hHtilde_bdd N ω⟩⟩
  obtain ⟨subseq, Hbar, hsub_meas, hHbar_meas, hsub_lt, hsub_tend⟩ :=
    exists_measurable_subseq_tendsto_trim_ae hℋ hHtilde_meas hHtilde_liminf
  refine ⟨Hbar, hHbar_meas, ?_⟩
  have h_ge_G : ∀ᵐ ω ∂P, G ω (X ω) (J ω) ≤ L ω (X ω) (J ω) (Hbar ω) := by
    filter_upwards [ae_all_iff.mpr hHn_ge, hK_cut, hsub_tend] with ω hω_Hn hω_cut hω_sub
    have h_strict : StrictMono (fun r : ℕ ↦ subseq r ω) :=
      strictMono_nat_of_lt_succ (hsub_lt ω)
    have h_step : ∀ r : ℕ,
        G ω (Xn (subseq r ω) ω) (Jn (subseq r ω) ω) - 1 / ((subseq r ω : ℝ) + 1) ≤
          L ω (Xn (subseq r ω) ω) (Jn (subseq r ω) ω) (Htilde (subseq r ω) ω) := by
      intro r
      set n := subseq r ω
      have hXn_mem : Xn n ω ∈ Set.Icc (l : ℝ) ((l : ℝ) + 1) :=
        gridInterval_mem_Icc (by linarith : (l : ℝ) ≤ (l : ℝ) + 1) n (X ω)
      have hJn_mem : ∀ i : Fin d, |Jn n ω i| ≤ (m : ℝ) := fun i ↦
        abs_le.mpr (gridInterval_mem_Icc
          (by linarith [Nat.cast_nonneg (α := ℝ) m] : -(m : ℝ) ≤ (m : ℝ)) n (J ω i))
      exact (hω_Hn n).trans (hω_cut (Xn n ω) hXn_mem (Jn n ω) hJn_mem (Hn n ω))
    have h_lhs : Tendsto
        (fun r : ℕ ↦ G ω (Xn (subseq r ω) ω) (Jn (subseq r ω) ω) - 1 / ((subseq r ω : ℝ) + 1))
        atTop (𝓝 (G ω (X ω) (J ω))) := by
      have h_pair : Tendsto (fun r : ℕ ↦ (Xn (subseq r ω) ω, Jn (subseq r ω) ω)) atTop
          (𝓝 (X ω, J ω)) := by
        rw [nhds_prod_eq]
        exact ((hXn_tendsto ω).comp h_strict.tendsto_atTop).prodMk
          ((hJn_tendsto ω).comp h_strict.tendsto_atTop)
      have hG_lim : Tendsto (fun r : ℕ ↦ G ω (Xn (subseq r ω) ω) (Jn (subseq r ω) ω)) atTop
          (𝓝 (G ω (X ω) (J ω))) :=
        (hG.continuous ω).tendsto (X ω, J ω) |>.comp h_pair
      have h_eps : Tendsto (fun r : ℕ ↦ (1 : ℝ) / ((subseq r ω : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp h_strict.tendsto_atTop
      simpa using hG_lim.sub h_eps
    have h_rhs : Tendsto
        (fun r : ℕ ↦ L ω (Xn (subseq r ω) ω) (Jn (subseq r ω) ω) (Htilde (subseq r ω) ω))
        atTop (𝓝 (L ω (X ω) (J ω) (Hbar ω))) := by
      have h_triple : Tendsto
          (fun r : ℕ ↦ (Xn (subseq r ω) ω, (Jn (subseq r ω) ω, Htilde (subseq r ω) ω)))
          atTop (𝓝 (X ω, (J ω, Hbar ω))) := by
        rw [nhds_prod_eq, nhds_prod_eq]
        exact ((hXn_tendsto ω).comp h_strict.tendsto_atTop).prodMk
          (((hJn_tendsto ω).comp h_strict.tendsto_atTop).prodMk hω_sub)
      exact (hL.continuous ω).tendsto (X ω, (J ω, Hbar ω)) |>.comp h_triple
    exact le_of_tendsto_of_tendsto h_lhs h_rhs (Eventually.of_forall h_step)
  filter_upwards [h_ge_G, h_upper hHbar_meas] with ω h1 h2
  exact le_antisymm h1 h2

private noncomputable def clampCellX (l : ℤ) (x : ℝ) : ℝ :=
  max (l : ℝ) (min ((l : ℝ) + 1) x)

private noncomputable def clampCellJ {d : ℕ} (m : ℕ) (j : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ max (-(m : ℝ)) (min (m : ℝ) (j i))

private lemma clampCellX_mem_Icc (l : ℤ) (x : ℝ) :
    clampCellX l x ∈ Set.Icc (l : ℝ) ((l : ℝ) + 1) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampCellX_eq_of_floor_eq {l : ℤ} {x : ℝ} (hl : ⌊x⌋ = l) :
    clampCellX l x = x := by
  have h1 : (l : ℝ) ≤ x := hl ▸ Int.floor_le x
  have h2 : x ≤ (l : ℝ) + 1 := (hl ▸ (Int.lt_floor_add_one x).le)
  dsimp only [clampCellX]
  rw [min_eq_right h2, max_eq_right h1]

private lemma clampCellJ_abs_le {d : ℕ} (m : ℕ) (j : Fin d → ℝ) (i : Fin d) :
    |clampCellJ m j i| ≤ (m : ℝ) := by
  have hm : -(m : ℝ) ≤ (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  dsimp only [clampCellJ]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le hm (min_le_left _ _)⟩

private lemma clampCellJ_eq_of_ceil_eq {d : ℕ} {m : ℕ} {j : Fin d → ℝ}
    (hm : ⌈∑ i : Fin d, |j i|⌉₊ = m) :
    clampCellJ m j = j := by
  ext i
  have h_abs : |j i| ≤ (m : ℝ) :=
    (Finset.single_le_sum (fun k _ ↦ abs_nonneg (j k)) (Finset.mem_univ i)).trans
      (hm ▸ Nat.le_ceil _)
  obtain ⟨h1, h2⟩ := abs_le.mp h_abs
  dsimp only [clampCellJ]
  rw [min_eq_right h2, max_eq_right h1]

/-- `Lemma \ref{optimal_H}`: for any $\mathcal{H}$-measurable state variables $(X, J)$, there
exists an $\mathcal{H}$-measurable action $H^* : \Omega \to \mathbb{R}$ attaining
$G(\omega, X(\omega), J(\omega)) = L(\omega, X(\omega), J(\omega), H^*(\omega))$ almost surely. -/
theorem exists_optimal_action {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hd : d < M.T)
    (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    (hℋ_null : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℋ] s)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀)
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M d ℋ G₀ L)
    {G : Ω → ℝ → (Fin d → ℝ) → ℝ}
    (hG : IsPointwiseEssSupVersion P d ℋ (hℋ𝒢.trans h𝒢m) L G)
    {X : Ω → ℝ} {J : Ω → Fin d → ℝ} (hX : Measurable[ℋ] X) (hJ : Measurable[ℋ] J) :
    ∃ H_opt : Ω → ℝ, Measurable[ℋ] H_opt ∧
      ∀ᵐ ω ∂P, G ω (X ω) (J ω) = L ω (X ω) (J ω) (H_opt ω) := by
  let Xc : ℤ → Ω → ℝ := fun l ω ↦ clampCellX l (X ω)
  let Jc : ℕ → Ω → Fin d → ℝ := fun m ω ↦ clampCellJ m (J ω)
  have hXc_meas : ∀ l : ℤ, Measurable[ℋ] (Xc l) := fun l ↦
    (measurable_const.max (measurable_const.min hX))
  have hJc_meas : ∀ m : ℕ, Measurable[ℋ] (Jc m) := fun m ↦
    (@measurable_pi_iff Ω (Fin d) (fun _ ↦ ℝ) ℋ _ (Jc m)).mpr fun i ↦
      measurable_const.max (measurable_const.min ((measurable_pi_apply i).comp hJ))
  choose Hcell hHcell_meas hHcell_eq using fun p : ℤ × ℕ ↦
    (cell_optimal_and_upper_bound hd hℋ𝒢 h𝒢m hℋ_null hA1 hA2 hA3 hL hG p.1 p.2
      (hXc_meas p.1) (hJc_meas p.2)
      (fun ω ↦ clampCellX_mem_Icc p.1 (X ω)) (fun ω i ↦ clampCellJ_abs_le p.2 (J ω) i)).1
  let cellIdx : Ω → ℤ × ℕ := fun ω ↦ (⌊X ω⌋, ⌈∑ i : Fin d, |J ω i|⌉₊)
  have h_idx_meas : Measurable[ℋ] cellIdx :=
    (Int.measurable_floor.comp hX).prodMk
      (Nat.measurable_ceil.comp
        (Finset.measurable_sum Finset.univ fun i _ ↦
          continuous_abs.measurable.comp ((measurable_pi_apply i).comp hJ)))
  let H_opt : Ω → ℝ := fun ω ↦ Hcell (cellIdx ω) ω
  have hH_opt_meas : Measurable[ℋ] H_opt := by
    have h_prod : @Measurable (Ω × (ℤ × ℕ)) ℝ (ℋ.prod inferInstance) _
        (fun p : Ω × (ℤ × ℕ) ↦ Hcell p.2 p.1) :=
      @measurable_from_prod_countable_left Ω (ℤ × ℕ) ℝ ℋ _ _ _ _
        (fun p : Ω × (ℤ × ℕ) ↦ Hcell p.2 p.1) hHcell_meas
    exact h_prod.comp (measurable_id.prodMk h_idx_meas)
  refine ⟨H_opt, hH_opt_meas, ?_⟩
  filter_upwards [ae_all_iff.mpr hHcell_eq] with ω hω
  have hX_eq : Xc ⌊X ω⌋ ω = X ω := clampCellX_eq_of_floor_eq rfl
  have hJ_eq : Jc ⌈∑ i : Fin d, |J ω i|⌉₊ ω = J ω := clampCellJ_eq_of_ceil_eq rfl
  have h_at := hω (cellIdx ω)
  dsimp only [Xc, Jc, cellIdx, H_opt] at hX_eq hJ_eq h_at ⊢
  rwa [hX_eq, hJ_eq] at h_at

/-- `Lemma \ref{lemma::harmas}`: substituting $\mathcal{H}$-measurable state variables $(X, J)$
into $G$ yields a `(P.trim hℋ)`-essential supremum of `actionPayoffFamilyComp ℋ L X J`. -/
theorem isFamilyEssSup_comp_pointwiseEssSupVersion {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hd : d < M.T)
    (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    (hℋ_null : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℋ] s)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀)
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M d ℋ G₀ L)
    {G : Ω → ℝ → (Fin d → ℝ) → ℝ}
    (hG : IsPointwiseEssSupVersion P d ℋ (hℋ𝒢.trans h𝒢m) L G)
    {X : Ω → ℝ} {J : Ω → Fin d → ℝ} (hX : Measurable[ℋ] X) (hJ : Measurable[ℋ] J) :
    IsFamilyEssSup (P.trim (hℋ𝒢.trans h𝒢m)) (actionPayoffFamilyComp ℋ L X J)
      (fun ω ↦ G ω (X ω) (J ω)) := by
  have hℋ : ℋ ≤ mΩ := hℋ𝒢.trans h𝒢m
  let μ := P.trim hℋ
  let Xc : ℤ → Ω → ℝ := fun l ω ↦ clampCellX l (X ω)
  let Jc : ℕ → Ω → Fin d → ℝ := fun m ω ↦ clampCellJ m (J ω)
  have hXc_meas : ∀ l : ℤ, Measurable[ℋ] (Xc l) := fun l ↦
    (measurable_const.max (measurable_const.min hX))
  have hJc_meas : ∀ m : ℕ, Measurable[ℋ] (Jc m) := fun m ↦
    (@measurable_pi_iff Ω (Fin d) (fun _ ↦ ℝ) ℋ _ (Jc m)).mpr fun i ↦
      measurable_const.max (measurable_const.min ((measurable_pi_apply i).comp hJ))
  refine (isFamilyEssSup_iff μ (actionPayoffFamilyComp ℋ L X J)
    (fun ω ↦ G ω (X ω) (J ω))).mpr
    ⟨(hG.measurable_comp hX hJ).aemeasurable, ?_, ?_⟩
  · rintro _ ⟨H, hH, rfl⟩
    have h_cell : ∀ p : ℤ × ℕ, ∀ᵐ ω ∂P,
        L ω (Xc p.1 ω) (Jc p.2 ω) (H ω) ≤ G ω (Xc p.1 ω) (Jc p.2 ω) := fun p ↦
      (cell_optimal_and_upper_bound hd hℋ𝒢 h𝒢m hℋ_null hA1 hA2 hA3 hL hG p.1 p.2
        (hXc_meas p.1) (hJc_meas p.2)
        (fun ω ↦ clampCellX_mem_Icc p.1 (X ω)) (fun ω i ↦ clampCellJ_abs_le p.2 (J ω) i)).2 hH
    have h_all_P : (fun ω ↦ L ω (X ω) (J ω) (H ω)) ≤ᵐ[P] fun ω ↦ G ω (X ω) (J ω) := by
      filter_upwards [ae_all_iff.mpr h_cell] with ω hω
      have hX_eq : Xc ⌊X ω⌋ ω = X ω := clampCellX_eq_of_floor_eq rfl
      have hJ_eq : Jc ⌈∑ i : Fin d, |J ω i|⌉₊ ω = J ω := clampCellJ_eq_of_ceil_eq rfl
      have h_at := hω (⌊X ω⌋, ⌈∑ i : Fin d, |J ω i|⌉₊)
      dsimp only [Xc, Jc] at hX_eq hJ_eq h_at
      rwa [hX_eq, hJ_eq] at h_at
    have h_bad : MeasurableSet[ℋ]
        {ω : Ω | ¬ L ω (X ω) (J ω) (H ω) ≤ G ω (X ω) (J ω)} :=
      (measurableSet_le (hL.measurable_comp hX hJ hH) (hG.measurable_comp hX hJ)).compl
    rw [Filter.EventuallyLE, ae_iff, trim_measurableSet_eq hℋ h_bad]
    exact ae_iff.mp h_all_P
  · intro Z hZ hUZ
    obtain ⟨H_opt, hH_opt_meas, h_opt_ae⟩ :=
      exists_optimal_action hd hℋ𝒢 h𝒢m hℋ_null hA1 hA2 hA3 hL hG hX hJ
    have h_bad_opt : MeasurableSet[ℋ]
        {ω : Ω | ¬ G ω (X ω) (J ω) = L ω (X ω) (J ω) (H_opt ω)} :=
      (measurableSet_eq_fun (hG.measurable_comp hX hJ)
        (hL.measurable_comp hX hJ hH_opt_meas)).compl
    have h_opt_trim :
        (fun ω ↦ G ω (X ω) (J ω)) =ᵐ[μ] fun ω ↦ L ω (X ω) (J ω) (H_opt ω) := by
      rw [Filter.EventuallyEq, ae_iff, trim_measurableSet_eq hℋ h_bad_opt]
      exact ae_iff.mp h_opt_ae
    exact h_opt_trim.le.trans (hUZ _ ⟨H_opt, hH_opt_meas, rfl⟩)

/-- Pointwise $P$-a.s. identification of
`familyEssSup (P.trim hℋ) (actionPayoffFamilyComp ℋ L X J)` with
$\omega \mapsto G(\omega, X(\omega), J(\omega))$. -/
theorem familyEssSup_comp_ae_eq {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hd : d < M.T)
    (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    (hℋ_null : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℋ] s)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀)
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M d ℋ G₀ L)
    {G : Ω → ℝ → (Fin d → ℝ) → ℝ}
    (hG : IsPointwiseEssSupVersion P d ℋ (hℋ𝒢.trans h𝒢m) L G)
    {X : Ω → ℝ} {J : Ω → Fin d → ℝ} (hX : Measurable[ℋ] X) (hJ : Measurable[ℋ] J) :
    familyEssSup (P.trim (hℋ𝒢.trans h𝒢m)) (actionPayoffFamilyComp ℋ L X J) =ᵐ[P]
      fun ω ↦ G ω (X ω) (J ω) := by
  have hℋ : ℋ ≤ mΩ := hℋ𝒢.trans h𝒢m
  let μ := P.trim hℋ
  let 𝒰 := actionPayoffFamilyComp ℋ L X J
  have h_ess :=
    isFamilyEssSup_comp_pointwiseEssSupVersion hd hℋ𝒢 h𝒢m hℋ_null hA1 hA2 hA3 hL hG hX hJ
  have h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable[ℋ] U μ := by
    rintro _ ⟨H, hH, rfl⟩
    exact (hL.measurable_comp hX hJ hH).aemeasurable
  have hB : ∃ B : Ω → ℝ, AEMeasurable[ℋ] B μ ∧ ∀ U ∈ 𝒰, U ≤ᵐ[μ] B :=
    ⟨fun ω ↦ G ω (X ω) (J ω), h_ess.aemeasurable, fun _ hU ↦ h_ess.le_ae hU⟩
  have h_fam : IsFamilyEssSup μ 𝒰 (familyEssSup μ 𝒰) :=
    isFamilyEssSup_familyEssSup (μ := μ) (actionPayoffFamilyComp_nonempty ℋ L X J) h𝒰_meas hB
  exact ae_of_ae_trim hℋ (h_fam.ae_eq h_ess)

end SubstitutionAndOptimalAction

/-! ### 2. Action-Independent Upper Envelope (`Lemma \ref{x_bound}`) -/

section ActionIndependentUpperEnvelope

variable {Ω : Type*}

private lemma tendsto_atTop_of_antitone_subseq_selection {a : ℕ → ℝ} (ha : Antitone a)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) {l : ℝ}
    (hφ_lim : Tendsto (fun k ↦ a (φ k)) atTop (𝓝 l)) :
    Tendsto a atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop] at hφ_lim ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hφ_lim ε hε
  refine ⟨φ K, fun n hn ↦ ?_⟩
  have h_le_2 : a n ≤ a (φ K) := ha hn
  have h_le_1 : a (φ (K + n)) ≤ a n :=
    ha ((Nat.le_add_left n K).trans (hφ_mono.id_le (K + n)))
  have h_K_dist := abs_lt.mp (by simpa [Real.dist_eq] using hK K le_rfl)
  have h_Kn_dist := abs_lt.mp (by simpa [Real.dist_eq] using hK (K + n) (Nat.le_add_right K n))
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- `Lemma \ref{x_bound}`: there exists a jointly $(\mathcal{H} \otimes \mathcal{B}(\mathbb{R}))$-
measurable upper envelope $\bar{G} : \Omega \to \mathbb{R} \to \mathbb{R}$ that $P$-almost surely
tends to $-\infty$ as $x \to -\infty$, is continuous and nondecreasing in $x$, and satisfies
$G(\omega, x, j) \le \bar{G}(\omega, x) \le C$ for all $(x, j) \in \mathbb{R} \times \mathbb{R}^d$.
-/
theorem exists_upperEnvelope_of_pointwiseEssSup {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hd : d < M.T)
    (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀)
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M d ℋ G₀ L)
    {G : Ω → ℝ → (Fin d → ℝ) → ℝ}
    (hG : IsPointwiseEssSupVersion P d ℋ (hℋ𝒢.trans h𝒢m) L G) :
    ∃ Gbar : Ω → ℝ → ℝ,
      Measurable[ℋ.prod inferInstance] (Function.uncurry Gbar) ∧
        ∀ᵐ ω ∂P, Tendsto (Gbar ω) atBot atBot ∧ Continuous (Gbar ω) ∧ Monotone (Gbar ω) ∧
          (∀ (x : ℝ) (j : Fin d → ℝ), G ω x j ≤ Gbar ω x) ∧ (∀ x : ℝ, Gbar ω x ≤ C) := by
  have hℋm : ℋ ≤ mΩ := hℋ𝒢.trans h𝒢m
  have hd1_ge : 1 ≤ d + 1 := Nat.le_add_left 1 d
  have hd1_le : d + 1 ≤ M.T := hd
  let shiftMax : Ω → ℝ := fun ω ↦ (M.price (d + 1) ω) ^ 2 * M.depth (d + 1) ω / 4
  have h_shift_nonneg : ∀ ω : Ω, 0 ≤ shiftMax ω := fun ω ↦ by
    have hδ : 0 < M.depth (d + 1) ω := M.depth_pos (d + 1) hd1_ge hd1_le ω
    dsimp only [shiftMax]
    positivity
  have h_shift_meas : Measurable shiftMax :=
    (((M.price_measurable hd1_le).pow_const 2).mul
      (M.depth_measurable hd1_ge hd1_le)).div_const 4
  let Z₀ : Ω → (Fin 1 → ℝ) → ℝ := fun ω y ↦ Gbar₀ ω (y 0 + shiftMax ω)
  have hZ₀_cont : ∀ᵐ ω ∂P, Continuous (Z₀ ω) := by
    filter_upwards [hA2.ae_continuous] with ω hω
    exact hω.comp ((continuous_apply 0).add continuous_const)
  have hZ₀_meas : ∀ y : Fin 1 → ℝ, AEMeasurable (fun ω ↦ Z₀ ω y) P := fun y ↦
    (hA2.measurable.comp (measurable_id.prodMk (measurable_const.add h_shift_meas))).aemeasurable
  have hZ₀_loc : ∀ N : ℕ, ∃ B_N : Ω → ℝ, Integrable B_N P ∧
      ∀ᵐ ω ∂P, ∀ y : Fin 1 → ℝ, (∀ i : Fin 1, |y i| ≤ (N : ℝ)) → |Z₀ ω y| ≤ B_N ω := by
    intro N
    obtain ⟨L_N, hLN_int, _, hLN_ae⟩ := hA3.exists_singleStepPayoff_bound N
    refine ⟨fun ω ↦ |L_N ω| + |C|, hLN_int.abs.add (integrable_const |C|), ?_⟩
    filter_upwards [hLN_ae, hA2.ae_monotone, hA2.ae_le_envelope, hA2.ae_envelope_le] with
      ω hω_low hω_mono hω_le_env hω_env_le y hy
    have hN_nonneg : -(N : ℝ) ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have h_low_step : L_N ω ≤ Gbar₀ ω (-(N : ℝ)) := by
      have h1 := hω_low (-(N : ℝ)) (by simp) 0 (by simp) 0 (by simp)
      rw [singleStepPayoff_snoc_zero] at h1
      exact h1.trans (hω_le_env (-(N : ℝ)) (Fin.snoc 0 0))
    have h_arg_ge : -(N : ℝ) ≤ y 0 + shiftMax ω := by
      linarith [(abs_le.mp (hy 0)).1, h_shift_nonneg ω]
    have h_lo : L_N ω ≤ Z₀ ω y := h_low_step.trans (hω_mono h_arg_ge)
    have h_hi : Z₀ ω y ≤ C := hω_env_le (y 0 + shiftMax ω)
    rw [abs_le]
    exact ⟨by linarith [abs_nonneg C, neg_abs_le (L_N ω)],
      h_hi.trans ((le_abs_self C).trans (le_add_of_nonneg_left (abs_nonneg (L_N ω))))⟩
  obtain ⟨l, hl_cont, hl_meas, hl_cond⟩ :=
    exists_continuous_condExp_piReal 1 (m := ℋ) (P := P) hZ₀_cont hZ₀_meas hZ₀_loc
  let Gbar : Ω → ℝ → ℝ := fun ω x ↦ l ω (fun _ ↦ x)
  have hGbar_meas : Measurable[ℋ.prod inferInstance] (Function.uncurry Gbar) :=
    hl_meas.comp ((@measurable_fst Ω ℝ ℋ inferInstance).prodMk
      ((continuous_pi fun _ : Fin 1 ↦ continuous_id).measurable.comp
        (@measurable_snd Ω ℝ ℋ inferInstance)))
  have hGbar_cont : ∀ ω : Ω, Continuous (Gbar ω) := fun ω ↦
    (hl_cont ω).comp (continuous_pi fun _ : Fin 1 ↦ continuous_id)
  have hZ₀_int : ∀ x : ℝ, Integrable (fun ω ↦ Z₀ ω (fun _ ↦ x)) P := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    obtain ⟨B_N, hBN_int, hBN_ae⟩ := hZ₀_loc N
    exact Integrable.mono' hBN_int (hZ₀_meas (fun _ ↦ x)).aestronglyMeasurable
      (hBN_ae.mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω (fun _ ↦ x) fun _ ↦ hN)
  have hGbar_mono : ∀ᵐ ω ∂P, Monotone (Gbar ω) := by
    have h_rat : ∀ᵐ ω ∂P, ∀ (q₁ q₂ : ℚ), q₁ ≤ q₂ → Gbar ω (q₁ : ℝ) ≤ Gbar ω (q₂ : ℝ) := by
      rw [ae_all_iff]; intro q₁
      rw [ae_all_iff]; intro q₂
      by_cases hq : q₁ ≤ q₂
      · have h_mono_q :
            (fun ω ↦ Z₀ ω (fun _ ↦ (q₁ : ℝ))) ≤ᵐ[P] fun ω ↦ Z₀ ω (fun _ ↦ (q₂ : ℝ)) :=
          hA2.ae_monotone.mono fun ω hω ↦ by
            have hq_cast : (q₁ : ℝ) ≤ (q₂ : ℝ) := Rat.cast_le.mpr hq
            dsimp only [Z₀]
            exact hω (by linarith)
        have h_ce := condExp_mono (m := ℋ) (hZ₀_int (q₁ : ℝ)) (hZ₀_int (q₂ : ℝ)) h_mono_q
        filter_upwards [hl_cond (fun _ ↦ (q₁ : ℝ)), hl_cond (fun _ ↦ (q₂ : ℝ)), h_ce] with
          ω h1 h2 h3 _
        simpa only [Gbar, ← h1, ← h2] using h3
      · exact Eventually.of_forall fun _ hbad ↦ False.elim (hq hbad)
    filter_upwards [h_rat] with ω hω x₁ x₂ hx
    have h_approx : ∀ n : ℕ, ∃ (q₁ q₂ : ℚ), q₁ ≤ q₂ ∧
        |(q₁ : ℝ) - x₁| < 1 / ((n : ℝ) + 1) ∧ |(q₂ : ℝ) - x₂| < 1 / ((n : ℝ) + 1) := by
      intro n
      have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self x₁ hε)
      obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (lt_add_of_pos_right x₂ hε)
      exact ⟨q₁, q₂, Rat.cast_le.mp (hq₁_hi.le.trans (hx.trans hq₂_lo.le)),
        abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q₁ q₂ hq₁₂ hq₁_err hq₂_err using h_approx
    have h_lim : ∀ (x₀ : ℝ) (q : ℕ → ℚ),
        (∀ n : ℕ, |(q n : ℝ) - x₀| < 1 / ((n : ℝ) + 1)) →
        Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 x₀) := fun x₀ q hq ↦
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ by simpa [Real.norm_eq_abs] using (hq n).le)
          tendsto_one_div_add_atTop_nhds_zero_nat)
    exact le_of_tendsto_of_tendsto ((hGbar_cont ω).tendsto x₁ |>.comp (h_lim x₁ q₁ hq₁_err))
      ((hGbar_cont ω).tendsto x₂ |>.comp (h_lim x₂ q₂ hq₂_err))
      (Eventually.of_forall fun n ↦ hω (q₁ n) (q₂ n) (hq₁₂ n))
  have hGbar_le_C : ∀ᵐ ω ∂P, ∀ x : ℝ, Gbar ω x ≤ C := by
    have h_rat : ∀ᵐ ω ∂P, ∀ q : ℚ, Gbar ω (q : ℝ) ≤ C := by
      rw [ae_all_iff]; intro q
      have h_ce := condExp_mono (m := ℋ) (hZ₀_int (q : ℝ)) (integrable_const C)
        (hA2.ae_envelope_le.mono fun ω hω ↦ hω _)
      filter_upwards [hl_cond (fun _ ↦ (q : ℝ)), h_ce] with ω h1 h2
      have hC_eq : (P[fun _ : Ω ↦ C | ℋ]) ω = C := congrFun (condExp_const hℋm C) ω
      simpa only [Gbar, ← h1, hC_eq] using h2
    filter_upwards [h_rat] with ω hω x
    have h_approx : ∀ n : ℕ, ∃ q : ℚ, |(q : ℝ) - x| < 1 / ((n : ℝ) + 1) := by
      intro n
      have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_self x hε)
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq_err using h_approx
    have h_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 x) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ by simpa [Real.norm_eq_abs] using (hq_err n).le)
          tendsto_one_div_add_atTop_nhds_zero_nat)
    exact le_of_tendsto ((hGbar_cont ω).tendsto x |>.comp h_lim)
      (Eventually.of_forall fun n ↦ hω (q n))
  have hG_le_Gbar : ∀ᵐ ω ∂P, ∀ (x : ℝ) (j : Fin d → ℝ), G ω x j ≤ Gbar ω x := by
    have h_pt : ∀ (x : ℝ) (j : Fin d → ℝ), (fun ω ↦ G ω x j) ≤ᵐ[P] fun ω ↦ Gbar ω x := by
      intro x j
      have hGbar_x_meas : Measurable[ℋ] (fun ω ↦ Gbar ω x) :=
        hGbar_meas.comp (measurable_id.prodMk measurable_const)
      have hU_trim : ∀ U ∈ actionPayoffFamily ℋ L x j,
          U ≤ᵐ[P.trim hℋm] fun ω ↦ Gbar ω x := by
        intro U hU
        obtain ⟨H, hH, rfl⟩ := mem_actionPayoffFamily_iff.mp hU
        have h_bdd_step : ∀ n : ℕ, (fun ω ↦ L ω x j (if |H ω| ≤ (n : ℝ) then H ω else 0)) ≤ᵐ[P]
            fun ω ↦ Gbar ω x := by
          intro n
          let Hn : Ω → ℝ := fun ω ↦ if |H ω| ≤ (n : ℝ) then H ω else 0
          have hHn_meas : Measurable[ℋ] Hn :=
            Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hH) measurable_const)
              hH measurable_const
          obtain ⟨m₀, hm₀⟩ := exists_nat_ge (max (max |x| (n : ℝ)) (∑ i : Fin d, |j i|))
          have h_bdd_n : ∀ᵐ ω ∂P, |x| ≤ (m₀ : ℝ) ∧ (∀ i : Fin d, |j i| ≤ (m₀ : ℝ)) ∧
              |Hn ω| ≤ (m₀ : ℝ) := Eventually.of_forall fun ω ↦ by
            refine ⟨(le_max_left _ _).trans ((le_max_left _ _).trans hm₀), fun i ↦
              (Finset.single_le_sum (fun k _ ↦ abs_nonneg (j k)) (Finset.mem_univ i)).trans
                ((le_max_right _ _).trans hm₀), ?_⟩
            have hHn_le : |Hn ω| ≤ (n : ℝ) := by
              dsimp only [Hn]; split_ifs with h <;> simp [h]
            exact hHn_le.trans ((le_max_right _ _).trans ((le_max_left _ _).trans hm₀))
          have hV_int : Integrable (fun ω ↦ singleStepPayoff M d G₀ ω x j (Hn ω)) P := by
            obtain ⟨L_m, hLm_int, _, hLm_ae⟩ := hA3.exists_singleStepPayoff_bound m₀
            refine integrable_of_le_of_le
              (hA1.measurable_singleStepPayoff_comp M hd hℋ𝒢 h𝒢m
                measurable_const measurable_const hHn_meas).aestronglyMeasurable
              ?_ ?_ hLm_int (integrable_const C)
            · filter_upwards [hLm_ae, h_bdd_n] with ω hω hb
              exact hω x hb.1 j hb.2.1 (Hn ω) hb.2.2
            · filter_upwards [hA2.ae_singleStepPayoff_le_const M] with ω hω
              exact hω x j (Hn ω)
          have hV_le_Z₀ : (fun ω ↦ singleStepPayoff M d G₀ ω x j (Hn ω)) ≤ᵐ[P]
              fun ω ↦ Z₀ ω (fun _ ↦ x) := by
            filter_upwards [hA2.ae_le_envelope, hA2.ae_monotone] with ω hω_env hω_mono
            have h1 := hω_env (x + innovation M d ω (Fin.snoc j (Hn ω))) (Fin.snoc j (Hn ω))
            have h_inn : innovation M d ω (Fin.snoc j (Hn ω)) ≤ shiftMax ω :=
              (innovation_le_lambda M hd ω j (Hn ω)).trans
                (lambdaBound_le_max M hd1_ge hd1_le ω (Hn ω))
            refine h1.trans (hω_mono ?_)
            dsimp only [Z₀]
            linarith
          have h_ce_L := condExp_singleStepPayoff_ae_eq_of_bdd hd hℋ𝒢 h𝒢m hA1 hA2 hA3 hL
            measurable_const measurable_const hHn_meas h_bdd_n
          have h_ce_mono := condExp_mono (m := ℋ) hV_int (hZ₀_int x) hV_le_Z₀
          filter_upwards [h_ce_L, h_ce_mono, hl_cond (fun _ ↦ x)] with ω h1 h2 h3
          have hL_eq :
              L ω x j (Hn ω) = (P[fun ω' ↦ singleStepPayoff M d G₀ ω' x j (Hn ω') | ℋ]) ω :=
            h1.symm
          have hGbar_eq : (P[fun ω' ↦ Z₀ ω' (fun _ ↦ x) | ℋ]) ω = Gbar ω x := h3
          linarith
        have h_all_P : (fun ω ↦ L ω x j (H ω)) ≤ᵐ[P] fun ω ↦ Gbar ω x := by
          filter_upwards [ae_all_iff.mpr h_bdd_step] with ω hω
          obtain ⟨n, hn⟩ := exists_nat_ge |H ω|
          simpa [hn] using hω n
        have h_bad : MeasurableSet[ℋ] {ω : Ω | ¬ L ω x j (H ω) ≤ Gbar ω x} :=
          (measurableSet_le (hL.measurable_comp measurable_const measurable_const hH)
            hGbar_x_meas).compl
        rw [Filter.EventuallyLE, ae_iff, trim_measurableSet_eq hℋm h_bad]
        exact ae_iff.mp h_all_P
      exact ae_of_ae_trim hℋm ((hG.isFamilyEssSup x j).ae_le hGbar_x_meas.aemeasurable hU_trim)
    have h_rat : ∀ᵐ ω ∂P, ∀ p : ℚ × (Fin d → ℚ),
        G ω (p.1 : ℝ) (fun i ↦ (p.2 i : ℝ)) ≤ Gbar ω (p.1 : ℝ) :=
      ae_all_iff.mpr fun p ↦ h_pt (p.1 : ℝ) (fun i ↦ (p.2 i : ℝ))
    filter_upwards [h_rat] with ω hω x j
    have h_approx : ∀ k : ℕ, ∃ (qx : ℚ) (qj : Fin d → ℚ),
        |(qx : ℝ) - x| < 1 / ((k : ℝ) + 1) ∧
        ∀ i : Fin d, |(qj i : ℝ) - j i| < 1 / ((k : ℝ) + 1) := by
      intro k
      have hε : 0 < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨qx, hqx₁, hqx₂⟩ := exists_rat_btwn (sub_lt_self x hε)
      have h_j : ∀ i : Fin d, ∃ r : ℚ, |(r : ℝ) - j i| < 1 / ((k : ℝ) + 1) := fun i ↦ by
        obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (sub_lt_self (j i) hε)
        exact ⟨r, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      choose qj hqj using h_j
      exact ⟨qx, qj, abs_lt.mpr ⟨by linarith, by linarith⟩, hqj⟩
    choose qx qj hqx_err hqj_err using h_approx
    have h_lim_x : Tendsto (fun k : ℕ ↦ (qx k : ℝ)) atTop (𝓝 x) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ by simpa [Real.norm_eq_abs] using (hqx_err k).le)
          tendsto_one_div_add_atTop_nhds_zero_nat)
    have h_lim_j : Tendsto (fun k : ℕ ↦ (fun i : Fin d ↦ (qj k i : ℝ))) atTop (𝓝 j) :=
      tendsto_pi_nhds.mpr fun i ↦
        tendsto_iff_norm_sub_tendsto_zero.mpr
          (squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun k ↦ by simpa [Real.norm_eq_abs] using (hqj_err k i).le)
            tendsto_one_div_add_atTop_nhds_zero_nat)
    have ht := (hG.continuous ω).tendsto (x, j)
    rw [nhds_prod_eq] at ht
    exact le_of_tendsto_of_tendsto (ht.comp (h_lim_x.prodMk h_lim_j))
      ((hGbar_cont ω).tendsto x |>.comp h_lim_x)
      (Eventually.of_forall fun k ↦ hω (qx k, qj k))
  have hGbar_bot : ∀ᵐ ω ∂P, Tendsto (Gbar ω) atBot atBot := by
    have h_k : ∀ k : ℕ, ∀ᵐ ω ∂P,
        ∃ N : ℕ, Gbar ω (-(N : ℝ)) ≤ -((k : ℝ) + 1) + 1 := by
      intro k
      let K₀ : ℝ := (k : ℝ) + 1
      let W_seq : ℕ → Ω → ℝ := fun n ω ↦ max (Z₀ ω (fun _ ↦ -(n : ℝ))) (-K₀)
      have hW_meas : ∀ n : ℕ, Measurable (W_seq n) := fun n ↦
        (hA2.measurable.comp (measurable_id.prodMk (measurable_const.add h_shift_meas))).max
          measurable_const
      have hW_bound : ∀ n : ℕ, ∀ᵐ ω ∂P, ‖W_seq n ω‖ ≤ max |C| K₀ := by
        intro n
        filter_upwards [hA2.ae_envelope_le] with ω hω
        have h1 : -K₀ ≤ W_seq n ω := le_max_right _ _
        have h2 : W_seq n ω ≤ max C (-K₀) := max_le_max_right (-K₀) (hω _)
        have hK₀_nn : 0 ≤ K₀ := by positivity
        have hK₀_le : K₀ ≤ max |C| K₀ := le_max_right |C| K₀
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨(neg_le_neg hK₀_le).trans h1,
          h2.trans (max_le ((le_abs_self C).trans (le_max_left |C| K₀)) (by linarith))⟩
      have hW_int : ∀ n : ℕ, Integrable (W_seq n) P := fun n ↦
        Integrable.mono' (integrable_const (max |C| K₀)) (hW_meas n).aestronglyMeasurable
          (hW_bound n)
      have hW_anti : ∀ᵐ ω ∂P, Antitone (fun n ↦ W_seq n ω) := by
        filter_upwards [hA2.ae_monotone] with ω hω_mono n₁ n₂ hn
        have hn_le : -(n₂ : ℝ) ≤ -(n₁ : ℝ) := by
          have : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr hn
          linarith
        refine max_le_max_right (-K₀) (hω_mono ?_)
        dsimp only [Z₀]
        linarith
      have hW_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ W_seq n ω) atTop (𝓝 (-K₀)) := by
        filter_upwards [hA2.ae_tendsto_atBot] with ω hω_bot
        have h_arg_bot : Tendsto (fun n : ℕ ↦ -(n : ℝ) + shiftMax ω) atTop atBot :=
          (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_add
            tendsto_const_nhds
        have h_ev : ∀ᶠ n : ℕ in atTop, W_seq n ω = -K₀ := by
          filter_upwards [tendsto_atBot.mp (hω_bot.comp h_arg_bot) (-K₀)] with n hn
          exact max_eq_right hn
        exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)
      let Y_seq : ℕ → Ω → ℝ := fun n ↦ P[W_seq n | ℋ]
      have hY_anti : ∀ᵐ ω ∂P, Antitone (fun n ↦ Y_seq n ω) := by
        have h_step : ∀ n : ℕ, Y_seq (n + 1) ≤ᵐ[P] Y_seq n := fun n ↦
          condExp_mono (hW_int (n + 1)) (hW_int n) (hW_anti.mono fun _ hω ↦ hω (Nat.le_succ n))
        filter_upwards [ae_all_iff.mpr h_step] with ω hω
        exact antitone_nat_of_succ_le hω
      have hY_L1 : Tendsto (fun n ↦ condExpL1 hℋm P (W_seq n)) atTop
          (𝓝 (condExpL1 hℋm P (fun _ ↦ -K₀))) :=
        tendsto_condExpL1_of_dominated_convergence hℋm (fun _ ↦ max |C| K₀)
          (fun n ↦ (hW_meas n).aestronglyMeasurable) (integrable_const (max |C| K₀))
          hW_bound hW_lim
      obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hY_L1).exists_seq_tendsto_ae
      have hY_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y_seq n ω) atTop (𝓝 (-K₀)) := by
        have h_ce_eq : ∀ n : ℕ, Y_seq n =ᵐ[P] condExpL1 hℋm P (W_seq n) := fun n ↦
          condExp_ae_eq_condExpL1 hℋm (W_seq n)
        have h_lim_eq : (condExpL1 hℋm P (fun _ ↦ -K₀) : Ω → ℝ) =ᵐ[P] fun _ ↦ -K₀ :=
          (condExp_ae_eq_condExpL1 hℋm (fun _ ↦ -K₀)).symm.trans
            (EventuallyEq.of_eq (condExp_const hℋm (-K₀)))
        filter_upwards [hY_anti, ae_all_iff.mpr h_ce_eq, hφ_ae, h_lim_eq] with
          ω hω_anti hω_ce hω_φ hω_lim
        have h_sub : Tendsto (fun r ↦ Y_seq (φ r) ω) atTop (𝓝 (-K₀)) := by
          rw [← hω_lim]
          exact hω_φ.congr fun r ↦ (hω_ce (φ r)).symm
        exact tendsto_atTop_of_antitone_subseq_selection hω_anti hφ_mono h_sub
      have hGbar_le_Y : ∀ n : ℕ, (fun ω ↦ Gbar ω (-(n : ℝ))) ≤ᵐ[P] Y_seq n := by
        intro n
        have h_ce := condExp_mono (m := ℋ) (hZ₀_int (-(n : ℝ))) (hW_int n)
          (Eventually.of_forall fun ω ↦ le_max_left _ _)
        filter_upwards [hl_cond (fun _ ↦ -(n : ℝ)), h_ce] with ω h1 h2
        simpa only [Gbar, ← h1] using h2
      filter_upwards [hY_lim, ae_all_iff.mpr hGbar_le_Y] with ω hω_lim hω_le
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hω_lim) 1 zero_lt_one
      have hN_dist := abs_lt.mp (by simpa [Real.dist_eq] using hN N le_rfl)
      refine ⟨N, ?_⟩
      have h_le := hω_le N
      dsimp only [K₀] at hN_dist
      linarith
    filter_upwards [hGbar_mono, ae_all_iff.mpr h_k] with ω hω_mono hω_k
    rw [tendsto_atBot]
    intro M₀
    obtain ⟨k, hk⟩ := exists_nat_gt (-M₀)
    obtain ⟨N, hN⟩ := hω_k k
    filter_upwards [eventually_le_atBot (-(N : ℝ))] with x hx
    have h1 := hω_mono hx
    linarith
  refine ⟨Gbar, hGbar_meas, ?_⟩
  filter_upwards [hGbar_bot, hGbar_mono, hG_le_Gbar, hGbar_le_C] with ω h1 h2 h3 h4
  exact ⟨h1, hGbar_cont ω, h2, h3, h4⟩

/-- Projection of an action-independent upper envelope $\bar{G}$ satisfying the conclusion of
`exists_upperEnvelope_of_pointwiseEssSup` at $d = d' + 1$ to
`HasStepUpperEnvelope P d' C G Gbar`. -/
theorem IsPointwiseEssSupVersion.hasStepUpperEnvelope_of_exists {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {d' : ℕ} {ℋ : MeasurableSpace Ω} {hℋ : ℋ ≤ mΩ}
    {L : Ω → ℝ → (Fin (d' + 1) → ℝ) → ℝ → ℝ}
    {G : Ω → ℝ → (Fin (d' + 1) → ℝ) → ℝ}
    (_hG : IsPointwiseEssSupVersion P (d' + 1) ℋ hℋ L G)
    {C : ℝ} (hC : 0 < C) {Gbar : Ω → ℝ → ℝ}
    (hGbar_meas : Measurable[ℋ.prod inferInstance] (Function.uncurry Gbar))
    (hGbar_ae : ∀ᵐ ω ∂P, Tendsto (Gbar ω) atBot atBot ∧ Continuous (Gbar ω) ∧ Monotone (Gbar ω) ∧
      (∀ (x : ℝ) (j : Fin (d' + 1) → ℝ), G ω x j ≤ Gbar ω x) ∧ (∀ x : ℝ, Gbar ω x ≤ C)) :
    HasStepUpperEnvelope P d' C G Gbar :=
  hasStepUpperEnvelope_iff P d' C G Gbar |>.mpr
    ⟨hC, hGbar_meas.mono (MeasurableSpace.prod_mono hℋ le_rfl) le_rfl, hGbar_ae⟩

/-- Existence of a `HasStepUpperEnvelope P d' C G Gbar` witness when $d = d' + 1$. -/
theorem IsPointwiseEssSupVersion.hasStepUpperEnvelope {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d' : ℕ} (hd : d' + 1 < M.T)
    (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d' + 2) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P (d' + 1) 𝒢 G₀) (hA2 : HasStepUpperEnvelope P (d' + 1) C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M (d' + 1) 𝒢 G₀)
    {L : Ω → ℝ → (Fin (d' + 1) → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M (d' + 1) ℋ G₀ L)
    {G : Ω → ℝ → (Fin (d' + 1) → ℝ) → ℝ}
    (hG : IsPointwiseEssSupVersion P (d' + 1) ℋ (hℋ𝒢.trans h𝒢m) L G) :
    ∃ Gbar : Ω → ℝ → ℝ, HasStepUpperEnvelope P d' C G Gbar := by
  obtain ⟨Gbar, hGbar_meas, hGbar_ae⟩ :=
    exists_upperEnvelope_of_pointwiseEssSup hd hℋ𝒢 h𝒢m hA1 hA2 hA3 hL hG
  exact ⟨Gbar, hG.hasStepUpperEnvelope_of_exists hA2.C_pos hGbar_meas hGbar_ae⟩

end ActionIndependentUpperEnvelope

/-! ### 3. Uniform Local Lower Bound (`Lemma \ref{lemma::lower_bd}`) -/

section UniformLocalLowerBound

variable {Ω : Type*}

private noncomputable def clampBox (m : ℕ) (x : ℝ) : ℝ :=
  max (-(m : ℝ)) (min (m : ℝ) x)

private lemma clampBox_abs_le (m : ℕ) (x : ℝ) : |clampBox m x| ≤ (m : ℝ) := by
  have hm : -(m : ℝ) ≤ (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  dsimp only [clampBox]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le hm (min_le_left _ _)⟩

private lemma clampBox_eq_of_abs_le {m : ℕ} {x : ℝ} (hx : |x| ≤ (m : ℝ)) :
    clampBox m x = x := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  dsimp only [clampBox]
  rw [min_eq_right h2, max_eq_right h1]

private lemma abs_clampBox_sub_le (m : ℕ) (x y : ℝ) :
    |clampBox m x - clampBox m y| ≤ |x - y| := by
  have hm : -(m : ℝ) ≤ (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h_min : |min (m : ℝ) x - min (m : ℝ) y| ≤ |x - y| := by
    rcases le_total x (m : ℝ) with hx | hx <;> rcases le_total y (m : ℝ) with hy | hy
    · simp [min_eq_right hx, min_eq_right hy]
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · simp [min_eq_left hx, min_eq_left hy]
  set a := min (m : ℝ) x
  set b := min (m : ℝ) y
  have h_max : |max (-(m : ℝ)) a - max (-(m : ℝ)) b| ≤ |a - b| := by
    rcases le_total (-(m : ℝ)) a with ha | ha <;> rcases le_total (-(m : ℝ)) b with hb | hb
    · simp [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · simp [max_eq_left ha, max_eq_left hb]
  exact h_max.trans h_min

/-- `Lemma \ref{lemma::lower_bd}`: for any $m \in \mathbb{N}$, there exists an
$\mathcal{H}$-measurable $P$-integrable random variable $M_1$ such that $P$-almost surely,
$M_1(\omega) \le G(\omega, x + \kappa_{s+1}(\omega, (j_1, \ldots, j_{s+1})), j)$ simultaneously
for all $x \in [-m, m]$, all $j \in [-m, m]^d$, and all $s < d$. -/
theorem exists_lowerBound_of_pointwiseEssSup {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hd : d < M.T)
    (hℱℋ : ℱ d ≤ ℋ) (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀)
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M d ℋ G₀ L)
    {G : Ω → ℝ → (Fin d → ℝ) → ℝ}
    (hG : IsPointwiseEssSupVersion P d ℋ (hℋ𝒢.trans h𝒢m) L G)
    (m : ℕ) :
    ∃ M₁ : Ω → ℝ, Measurable[ℋ] M₁ ∧ Integrable M₁ P ∧
      ∀ᵐ ω ∂P, ∀ (x : ℝ), |x| ≤ (m : ℝ) →
        ∀ (j : Fin d → ℝ), (∀ i : Fin d, |j i| ≤ (m : ℝ)) →
          ∀ (s : ℕ) (hs : s < d),
            M₁ ω ≤ G ω (x + innovation M s ω (fun k : Fin (s + 1) ↦ j ⟨k.1, by omega⟩)) j := by
  have hℋm : ℋ ≤ mΩ := hℋ𝒢.trans h𝒢m
  obtain ⟨M₀, hM₀_int, _, hM₀_ae⟩ := (hasStepLowerBound_iff P M d 𝒢 G₀).mp hA3 m
  let M₁ : Ω → ℝ := P[M₀ | ℋ]
  refine ⟨M₁, stronglyMeasurable_condExp.measurable, integrable_condExp, ?_⟩
  have h_pt : ∀ (x : ℝ) (j : Fin d → ℝ) (s : ℕ) (hs : s < d),
      |x| ≤ (m : ℝ) → (∀ i : Fin d, |j i| ≤ (m : ℝ)) →
      ∀ᵐ ω ∂P, M₁ ω ≤
        G ω (x + innovation M s ω (fun k : Fin (s + 1) ↦ j ⟨k.1, by omega⟩)) j := by
    intro x j s hs hx hj
    let v : Fin (d + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) j 0
    have hv : ∀ i : Fin (d + 1), |v i| ≤ (m : ℝ) := by
      intro i
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · simp [v]
      · simpa only [v, Fin.snoc_castSucc] using hj k
    let j_sub : Fin (s + 1) → ℝ := fun k ↦ j ⟨k.1, by omega⟩
    have hv_sub : (fun k : Fin (s + 1) ↦ v ⟨k.1, by omega⟩) = j_sub := by
      ext k
      have h_cast : (⟨k.1, by omega⟩ : Fin (d + 1)) = (⟨k.1, by omega⟩ : Fin d).castSucc := rfl
      simp only [v, j_sub, h_cast, Fin.snoc_castSucc]
    let X_shift : Ω → ℝ := fun ω ↦ x + innovation M s ω j_sub
    have hX_shift_meas : Measurable[ℋ] X_shift :=
      measurable_const.add ((measurable_innovation M (hs.trans hd) j_sub).mono
        ((ℱ.mono (Nat.succ_le_of_lt hs)).trans hℱℋ) le_rfl)
    have hM₀_le_V : M₀ ≤ᵐ[P] fun ω ↦ singleStepPayoff M d G₀ ω (X_shift ω) j 0 := by
      filter_upwards [hM₀_ae] with ω hω
      have h1 := hω x hx v hv s hs.le
      rw [hv_sub] at h1
      simpa only [singleStepPayoff_snoc_zero, X_shift, v] using h1
    have hV_int : Integrable (fun ω ↦ singleStepPayoff M d G₀ ω (X_shift ω) j 0) P :=
      integrable_of_le_of_le
        (hA1.measurable_singleStepPayoff_comp M hd hℋ𝒢 h𝒢m
          hX_shift_meas measurable_const measurable_const).aestronglyMeasurable
        hM₀_le_V
        ((hA2.ae_singleStepPayoff_le_const M).mono fun ω hω ↦ hω (X_shift ω) j 0)
        hM₀_int (integrable_const C)
    have h_ce_mono := condExp_mono (m := ℋ) hM₀_int hV_int hM₀_le_V
    have h_ce_L := condExp_singleStepPayoff_ae_eq_of_integrable hd hℋ𝒢 h𝒢m hA1 hA2 hA3 hL
      hX_shift_meas measurable_const measurable_const hV_int
    have h_L_le_G : ∀ᵐ ω ∂P, ∀ x' : ℝ, L ω x' j 0 ≤ G ω x' j := by
      have h_rat : ∀ᵐ ω ∂P, ∀ q : ℚ, L ω (q : ℝ) j 0 ≤ G ω (q : ℝ) j :=
        ae_all_iff.mpr fun q ↦ hG.le_ae (q : ℝ) j measurable_const
      filter_upwards [h_rat] with ω hω x'
      have h_approx : ∀ k : ℕ, ∃ q : ℚ, |(q : ℝ) - x'| < 1 / ((k : ℝ) + 1) := by
        intro k
        have hε : 0 < 1 / ((k : ℝ) + 1) := by positivity
        obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_self x' hε)
        exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      choose q hq_err using h_approx
      have h_lim : Tendsto (fun k : ℕ ↦ (q k : ℝ)) atTop (𝓝 x') :=
        tendsto_iff_norm_sub_tendsto_zero.mpr
          (squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun k ↦ by simpa [Real.norm_eq_abs] using (hq_err k).le)
            tendsto_one_div_add_atTop_nhds_zero_nat)
      have hL_cont : Continuous (fun y : ℝ ↦ L ω y j 0) :=
        (hL.continuous ω).comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
      have hG_cont : Continuous (fun y : ℝ ↦ G ω y j) :=
        (hG.continuous ω).comp (continuous_id.prodMk continuous_const)
      exact le_of_tendsto_of_tendsto (hL_cont.tendsto x' |>.comp h_lim)
        (hG_cont.tendsto x' |>.comp h_lim) (Eventually.of_forall fun k ↦ hω (q k))
    filter_upwards [h_ce_mono, h_ce_L, h_L_le_G] with ω h1 h2 h3
    have hL_eq : L ω (X_shift ω) j 0 =
        (P[fun ω' ↦ singleStepPayoff M d G₀ ω' (X_shift ω') j 0 | ℋ]) ω := h2.symm
    exact h1.trans (hL_eq ▸ h3 (X_shift ω))
  have h_rat : ∀ᵐ ω ∂P, ∀ (s : Fin d) (p : ℚ × (Fin d → ℚ)),
      M₁ ω ≤ G ω (clampBox m (p.1 : ℝ) +
        innovation M s.1 ω (fun k : Fin (s.1 + 1) ↦ clampBox m (p.2 ⟨k.1, by omega⟩ : ℝ)))
        (fun i : Fin d ↦ clampBox m (p.2 i : ℝ)) := by
    rw [ae_all_iff]; intro s
    rw [ae_all_iff]; intro p
    exact h_pt (clampBox m (p.1 : ℝ)) (fun i : Fin d ↦ clampBox m (p.2 i : ℝ)) s.1 s.2
      (clampBox_abs_le m _) (fun i ↦ clampBox_abs_le m _)
  filter_upwards [h_rat] with ω hω x hx j hj s hs
  have h_approx : ∀ k : ℕ, ∃ (qx : ℚ) (qj : Fin d → ℚ),
      |(qx : ℝ) - x| < 1 / ((k : ℝ) + 1) ∧
      ∀ i : Fin d, |(qj i : ℝ) - j i| < 1 / ((k : ℝ) + 1) := by
    intro k
    have hε : 0 < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨qx, hqx₁, hqx₂⟩ := exists_rat_btwn (sub_lt_self x hε)
    have h_j : ∀ i : Fin d, ∃ r : ℚ, |(r : ℝ) - j i| < 1 / ((k : ℝ) + 1) := fun i ↦ by
      obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (sub_lt_self (j i) hε)
      exact ⟨r, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose qj hqj using h_j
    exact ⟨qx, qj, abs_lt.mpr ⟨by linarith, by linarith⟩, hqj⟩
  choose qx qj hqx_err hqj_err using h_approx
  let xk : ℕ → ℝ := fun k ↦ clampBox m (qx k : ℝ)
  let jk : ℕ → Fin d → ℝ := fun k i ↦ clampBox m (qj k i : ℝ)
  have hxk_tendsto : Tendsto xk atTop (𝓝 x) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat)
    intro k
    have h1 : |xk k - x| ≤ |(qx k : ℝ) - x| := by
      simpa only [xk, clampBox_eq_of_abs_le hx] using abs_clampBox_sub_le m (qx k : ℝ) x
    simpa [Real.norm_eq_abs] using h1.trans (hqx_err k).le
  have hjk_tendsto : Tendsto jk atTop (𝓝 j) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat)
    intro k
    have h1 : |jk k i - j i| ≤ |(qj k i : ℝ) - j i| := by
      simpa only [jk, clampBox_eq_of_abs_le (hj i)] using abs_clampBox_sub_le m (qj k i : ℝ) (j i)
    simpa [Real.norm_eq_abs] using h1.trans (hqj_err k i).le
  have h_sub_cont : Continuous (fun j' : Fin d → ℝ ↦
      innovation M s ω (fun k : Fin (s + 1) ↦ j' ⟨k.1, by omega⟩)) :=
    (continuous_innovation M s ω).comp
      (continuous_pi fun k : Fin (s + 1) ↦ continuous_apply (⟨k.1, by omega⟩ : Fin d))
  have h_arg_tendsto : Tendsto
      (fun k : ℕ ↦ (xk k + innovation M s ω (fun r : Fin (s + 1) ↦ jk k ⟨r.1, by omega⟩), jk k))
      atTop
      (𝓝 (x + innovation M s ω (fun r : Fin (s + 1) ↦ j ⟨r.1, by omega⟩), j)) := by
    convert (hxk_tendsto.add ((h_sub_cont.tendsto j).comp hjk_tendsto)).prodMk hjk_tendsto using 1
    · rfl
    · rw [nhds_prod_eq]
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (((hG.continuous ω).tendsto
      (x + innovation M s ω (fun r : Fin (s + 1) ↦ j ⟨r.1, by omega⟩), j)).comp h_arg_tendsto)
    (Eventually.of_forall fun k ↦ hω (⟨s, hs⟩ : Fin d) (qx k, qj k))

/-- Projection of `exists_lowerBound_of_pointwiseEssSup` at $d = d' + 1$ to
`HasStepLowerBound P M d' ℋ G`. -/
theorem IsPointwiseEssSupVersion.hasStepLowerBound {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d' : ℕ} (hd : d' + 1 < M.T)
    (hℱℋ : ℱ (d' + 1) ≤ ℋ) (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d' + 2) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P (d' + 1) 𝒢 G₀) (hA2 : HasStepUpperEnvelope P (d' + 1) C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M (d' + 1) 𝒢 G₀)
    {L : Ω → ℝ → (Fin (d' + 1) → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M (d' + 1) ℋ G₀ L)
    {G : Ω → ℝ → (Fin (d' + 1) → ℝ) → ℝ}
    (hG : IsPointwiseEssSupVersion P (d' + 1) ℋ (hℋ𝒢.trans h𝒢m) L G) :
    HasStepLowerBound P M d' ℋ G := by
  refine (hasStepLowerBound_iff P M d' ℋ G).mpr fun m ↦ ?_
  obtain ⟨M₁, hM₁_meas, hM₁_int, hM₁_ae⟩ :=
    exists_lowerBound_of_pointwiseEssSup hd hℱℋ hℋ𝒢 h𝒢m hA1 hA2 hA3 hL hG m
  refine ⟨M₁, hM₁_int, hM₁_meas, ?_⟩
  filter_upwards [hM₁_ae] with ω hω x hx v hv s hs
  exact hω x hx v hv s (Nat.lt_succ_of_le hs)

end UniformLocalLowerBound

end Papers.arxiv_2511_12093
