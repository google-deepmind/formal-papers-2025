module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Knaeble, Qinyun Lin, Erich
   Kummerfeld, Kenneth A. Frank, "Sensitivity Analysis of the Consistency Assumption",
   arXiv:2512.21379 (v1), https://arxiv.org/abs/2512.21379. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21379.Sensitivity

import Mathlib.Tactic

/-!
# Empirical Applications and Source Discrepancy Witnesses (`arXiv:2512.21379v1`, Section 4)

This module formalizes Section 4 ("Applications") of Brian Knaeble, Qinyun Lin, Erich Kummerfeld,
and Kenneth A. Frank, *"Sensitivity Analysis of the Consistency Assumption"* (`arXiv:2512.21379v1`),
together with concrete non-degenerate filtered probability-space instantiations and counterexamples
documenting the four mathematical discrepancies in `arXiv:2512.21379v1`.

## Main declarations

- **Concrete non-degenerate stochastic trial & study constructors**:
  - `Papers.arxiv_2512_21379.FiniteStageSpace`, `finiteThreeStageSpace`: uniform probability
    measure on `Bool × Fin m × Fin n` (`m ≥ 2`, `n ≥ 2`) with strictly nested filtration
    $\mathcal{F}_0 \subsetneq \mathcal{F}_1 \subsetneq \mathcal{F}_2$
    (`finiteThreeStageSpace_m₀_lt_m₁`, `finiteThreeStageSpace_m₁_lt_m₂`).
  - `Papers.arxiv_2512_21379.mkThresholdTrial`, `mkThresholdIso`: canonical `IndividualTrial` and
    `IntermediateIso` constructor with exact closed-form propensity, natural conditional prognosis,
    interventional prognosis, and conditional potential prognosis identities.
  - `Papers.arxiv_2512_21379.heterogeneousStudy`,
    `Papers.arxiv_2512_21379.heterogeneousStudy_joint_nonvacuity`: heterogeneous 4-unit
    population study simultaneously instantiating `HasProbabilisticAssignment`, `IntermediateIso`,
    `IsBackgroundLPFeasible`, `nonCausalEstimand_mem_bounds`, and
    `causalEstimand_mem_lp_shifted_bounds`.
- **Counterexample 1 (`Short.tex:358`, Eq. (16) strict inequality)**:
  - `Papers.arxiv_2512_21379.strictMainIntervalCounterexampleStudy`,
    `Papers.arxiv_2512_21379.not_strict_maininterval_at_f_eq_zero`: non-degenerate population
    study with $f = 0$ where $L - K = \tau = U - K$, refuting strict $L - K < \tau < U - K$ while
    confirming repaired $L - K \le \tau \le U - K$.
- **Eq. (8) Witness (`Short.tex:221, 251–264`, version unconfounding)**:
  - `Papers.arxiv_2512_21379.intvVersionUnconfoundedTrial`,
    `Papers.arxiv_2512_21379.intvVersionUnconfoundedStudy`,
    `Papers.arxiv_2512_21379.intvVersionUnconfounded_witness_and_counterexample`: non-degenerate
    consistent trial/study satisfying `IntermediateIso.IsInterventionalVersionUnconfounded` with
    $K = 0$ and $\tau = \psi = 1/2 \neq 0$, refuting the ambient-space reading
    `IndividualTrial.IsVersionUnconfounded`.
- **Section 4.1 — Golf application ("Does putting cause birdies?", Table 1)**:
  - `Papers.arxiv_2512_21379.golfData`, `golfF`, `golfG` and Table 1 summary identities
    (`RR = 10`, `RD = 9/100`).
  - Counterexample 2 (`Short.tex:433`): `golfNegWitness`, `lpMinBound_golf_le_neg`,
    `not_five_hundredths_le_lpMinBound_golf` ($L \le -232/825 < 0.05$), paired with dual/primal
    brackets `-3/10 ≤ lpMinBound ≤ -232/825` and `43/100 ≤ lpMaxBound ≤ 9/20`.
  - `Papers.arxiv_2512_21379.golfTrial`, `golfTrialIso`: golfer version-confounding witness with
    expected gain asymmetry, $\delta_{i,1} = 0$, and $K_i = \delta_{i,2} = 5/12 \ge 5/100$.
- **Section 4.2 — Marijuana & hard drug use (PATH study, Table 2)**:
  - `Papers.arxiv_2512_21379.drugData`, `drugF`, `drugG`, `drugData_relativeRisk_bounds`.
  - Rigorous LP brackets: `seven_fiftieths_le_lpMinBound_drug` ($0 < 7/50 \le L$),
    `lpMinBound_drug_le` ($L \le 4/25 = 0.16$), `lpMaxBound_drug_ge` ($0.515 = 103/200 \le U$),
    and `lpMaxBound_drug_le` ($U \le 53/100 = 0.53$).
  - `Papers.arxiv_2512_21379.drugTrial`, `drugTrialIso`: inconsistency-bias witness with
    $\delta_{i,1} \neq 0$, null causal effect $r_i(1) = r_i(0)$, and $K_i \ge 15/100$.
- **Section 4.3 — Vaccine effectiveness (BNT162b2, Table 3)**:
  - `Papers.arxiv_2512_21379.vaccineData`, exact Table 3 risk metrics, and Counterexample 3
    (`vaccineData_riskDiff_eq`, `vaccineData_riskDiff_ne_neg_sixty_four_ten_thousandths`).
  - `Papers.arxiv_2512_21379.lpBounds_vaccine_eq_riskDiff` and double-blind causal identification
    `causalEstimand_eq_vaccine_riskDiff_of_doubleBlind`.
  - General algebraic consequences of equation (21) $r_i(0) > r_{i|0} = r_{i|1} > r_i(1)$
    plus open-label precautionary/risk-compensation witness `vaccineOpenLabelTrial`.

## Source correspondence

Source: `Short.tex` (`arXiv:2512.21379v1`), Section 1.1
(lines 118–158), Section 3.2 (Eq. (16), line 358), and Section 4 (lines 422–509),
under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2512_21379

/-! ### 1. Non-Degenerate Filtered Sample Space and Threshold Trial Constructor -/

/-- Finite 3-stage sample space `Bool × Fin m × Fin n` where coordinate `1` represents stage-`0`
outset background, coordinate `2.1` represents stage-`1` treatment/version realization, and
coordinate `2.2` represents stage-`2` outcome realization. -/
abbrev FiniteStageSpace (m n : ℕ) : Type :=
  Bool × Fin m × Fin n

/-- Stage-`0` sub-$\sigma$-algebra generated by the background coordinate `ω.1`. -/
@[instance_reducible]
def stageZeroMeasurableSpace (m n : ℕ) : MeasurableSpace (FiniteStageSpace m n) :=
  MeasurableSpace.comap Prod.fst (⊤ : MeasurableSpace Bool)

/-- Stage-`1` sub-$\sigma$-algebra generated by `(ω.1, ω.2.1)`. -/
@[instance_reducible]
def stageOneMeasurableSpace (m n : ℕ) : MeasurableSpace (FiniteStageSpace m n) :=
  MeasurableSpace.comap (fun ω : FiniteStageSpace m n ↦ (ω.1, ω.2.1))
    (⊤ : MeasurableSpace (Bool × Fin m))

/-- Terminal stage-`2` $\sigma$-algebra `⊤` on `FiniteStageSpace m n`. -/
@[instance_reducible]
def stageTwoMeasurableSpace (m n : ℕ) : MeasurableSpace (FiniteStageSpace m n) :=
  ⊤

theorem stageZero_le_stageOne (m n : ℕ) :
    stageZeroMeasurableSpace m n ≤ stageOneMeasurableSpace m n := by
  rintro _ ⟨s, _, rfl⟩
  exact ⟨Prod.fst ⁻¹' s, trivial, rfl⟩

theorem stageOne_le_stageTwo (m n : ℕ) :
    stageOneMeasurableSpace m n ≤ stageTwoMeasurableSpace m n :=
  fun _ _ ↦ trivial

/-- Uniform probability measure `(2 * m * n)⁻¹ • count` on `FiniteStageSpace m n`. -/
noncomputable def finiteStageProb (m n : ℕ) :
    @Measure (FiniteStageSpace m n) (stageTwoMeasurableSpace m n) :=
  let _ : MeasurableSpace (FiniteStageSpace m n) := stageTwoMeasurableSpace m n
  ((2 * m * n : ℕ) : ℝ≥0∞)⁻¹ • Measure.count

theorem isProbabilityMeasure_finiteStageProb (m n : ℕ) [NeZero m] [NeZero n] :
    @IsProbabilityMeasure (FiniteStageSpace m n) (stageTwoMeasurableSpace m n)
      (finiteStageProb m n) := by
  let _ : MeasurableSpace (FiniteStageSpace m n) := stageTwoMeasurableSpace m n
  have _ : DiscreteMeasurableSpace (FiniteStageSpace m n) := ⟨fun _ ↦ trivial⟩
  constructor
  have hcard_pos : 2 * m * n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (NeZero.ne m)) (NeZero.ne n)
  have h0 : ((2 * m * n : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos
  have htop : ((2 * m * n : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have huniv : (Set.univ : Set (FiniteStageSpace m n)).encard = (2 * m * n : ℕ) := by
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, mul_assoc]
  change (((2 * m * n : ℕ) : ℝ≥0∞)⁻¹ • Measure.count) Set.univ = 1
  rw [smul_apply, Measure.count_apply MeasurableSet.univ, huniv, ENat.toENNReal_coe, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 htop

/-- Non-degenerate three-stage filtered probability space on `FiniteStageSpace m n`. -/
noncomputable def finiteThreeStageSpace (m n : ℕ) [NeZero m] [NeZero n] :
    ThreeStageSpace (FiniteStageSpace m n) :=
  ThreeStageSpace.ofNested (stageZeroMeasurableSpace m n) (stageOneMeasurableSpace m n)
    (stageTwoMeasurableSpace m n) (stageZero_le_stageOne m n) (stageOne_le_stageTwo m n)
    (finiteStageProb m n) (isProbabilityMeasure_finiteStageProb m n)

/-- Strict filtration growth $\mathcal{F}_0 \subsetneq \mathcal{F}_1$ whenever $m \ge 2$ and
$n \ge 1$. -/
theorem finiteThreeStageSpace_m₀_lt_m₁ {m n : ℕ} [NeZero m] [NeZero n] (hm : 2 ≤ m) :
    (finiteThreeStageSpace m n).m₀ < (finiteThreeStageSpace m n).m₁ := by
  refine lt_of_le_of_ne (finiteThreeStageSpace m n).hm₀₁ fun heq ↦ ?_
  let v₀ : Fin m := ⟨0, by omega⟩
  let v₁ : Fin m := ⟨1, by omega⟩
  let u₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let S : Set (FiniteStageSpace m n) := {ω | ω.2.1 = v₀}
  have hS₁ : MeasurableSet[(finiteThreeStageSpace m n).m₁] S :=
    ⟨{p : Bool × Fin m | p.2 = v₀}, trivial, rfl⟩
  rw [← heq] at hS₁
  rcases hS₁ with ⟨B, _, hB⟩
  have hmem₀ : (false, v₀, u₀) ∈ (Prod.fst ⁻¹' B : Set (FiniteStageSpace m n)) := by
    rw [hB]; exact rfl
  have hmem₁ : (false, v₁, u₀) ∈ (Prod.fst ⁻¹' B : Set (FiniteStageSpace m n)) := hmem₀
  rw [hB] at hmem₁
  have hv : v₁ = v₀ := hmem₁
  have hval : (1 : ℕ) = 0 := congrArg Fin.val hv
  omega

/-- Strict filtration growth $\mathcal{F}_1 \subsetneq \mathcal{F}_2$ whenever $m \ge 1$ and
$n \ge 2$. -/
theorem finiteThreeStageSpace_m₁_lt_m₂ {m n : ℕ} [NeZero m] [NeZero n] (hn : 2 ≤ n) :
    (finiteThreeStageSpace m n).m₁ < (finiteThreeStageSpace m n).m₂ := by
  refine lt_of_le_of_ne (finiteThreeStageSpace m n).hm₁₂ fun heq ↦ ?_
  let v₀ : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  let u₀ : Fin n := ⟨0, by omega⟩
  let u₁ : Fin n := ⟨1, by omega⟩
  let S : Set (FiniteStageSpace m n) := {ω | ω.2.2 = u₀}
  have hS₂ : MeasurableSet[(finiteThreeStageSpace m n).m₂] S := trivial
  rw [← heq] at hS₂
  rcases hS₂ with ⟨B, _, hB⟩
  have hmem₀ : (false, v₀, u₀) ∈
      ((fun ω : FiniteStageSpace m n ↦ (ω.1, ω.2.1)) ⁻¹' B) := by
    rw [hB]; exact rfl
  have hmem₁ : (false, v₀, u₁) ∈
      ((fun ω : FiniteStageSpace m n ↦ (ω.1, ω.2.1)) ⁻¹' B) := hmem₀
  rw [hB] at hmem₁
  have hu : u₁ = u₀ := hmem₁
  have hval : (1 : ℕ) = 0 := congrArg Fin.val hu
  omega

private theorem finiteStageProb_real_of_bool {m n : ℕ} (P : FiniteStageSpace m n → Bool) :
    let _ : MeasurableSpace (FiniteStageSpace m n) := stageTwoMeasurableSpace m n
    (finiteStageProb m n).real {ω | P ω = true} =
      ((Finset.univ.filter (fun ω : FiniteStageSpace m n ↦ P ω = true)).card : ℝ) /
        (2 * m * n : ℕ) := by
  let _ : MeasurableSpace (FiniteStageSpace m n) := stageTwoMeasurableSpace m n
  have _ : DiscreteMeasurableSpace (FiniteStageSpace m n) := ⟨fun _ ↦ trivial⟩
  have hS : ({ω : FiniteStageSpace m n | P ω = true}) =
      ↑(Finset.univ.filter (fun ω : FiniteStageSpace m n ↦ P ω = true)) := by
    ext ω; simp
  have hc : ({ω : FiniteStageSpace m n | P ω = true}).encard =
      (Finset.univ.filter (fun ω : FiniteStageSpace m n ↦ P ω = true)).card := by
    conv_lhs => rw [hS]
    exact Set.encard_coe_eq_coe_finsetCard _
  change (((2 * m * n : ℕ) : ℝ≥0∞)⁻¹ • Measure.count).real {ω | P ω = true} = _
  rw [measureReal_def, smul_apply, Measure.count_apply MeasurableSet.of_discrete, hc,
    ENat.toENNReal_coe, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, inv_mul_eq_div]

private def stageSliceEmbedding {m n : ℕ} (p : Bool × Fin m) :
    Fin n ↪ FiniteStageSpace m n where
  toFun u := (p.1, p.2, u)
  inj' _ _ h := by
    rcases Prod.mk.inj h with ⟨_, h2⟩
    exact (Prod.mk.inj h2).2

private theorem card_threshold_filter {m n : ℕ} (X : Bool → Fin m → Bool)
    (k : Bool → Fin m → ℕ) (hk : ∀ b v, X b v = true → k b v ≤ n) :
    (Finset.univ.filter
        (fun ω : FiniteStageSpace m n ↦
          (X ω.1 ω.2.1 && decide (ω.2.2.val < k ω.1 ω.2.1)) = true)).card =
      ∑ p : Bool × Fin m, if X p.1 p.2 = true then k p.1 p.2 else 0 := by
  have heq :
      (Finset.univ.filter
        (fun ω : FiniteStageSpace m n ↦
          (X ω.1 ω.2.1 && decide (ω.2.2.val < k ω.1 ω.2.1)) = true)) =
      ((Finset.univ : Finset (Bool × Fin m)).filter (fun p ↦ X p.1 p.2 = true)).biUnion
        (fun p ↦ (Finset.univ.filter (fun u : Fin n ↦ u.val < k p.1 p.2)).map
          (stageSliceEmbedding p)) := by
    ext ⟨b, v, u⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
      Finset.mem_biUnion, Finset.mem_map, Prod.exists]
    constructor
    · rintro ⟨hp, hu⟩
      exact ⟨b, v, hp, u, hu, rfl⟩
    · rintro ⟨b', v', hp, u', hu, hmk⟩
      rcases Prod.mk.inj hmk with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact ⟨hp, hu⟩
  rw [heq, Finset.card_biUnion, ← Finset.sum_filter]
  · refine Finset.sum_congr rfl fun ⟨b, v⟩ hp ↦ ?_
    rw [Finset.card_map]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hbij : (Finset.univ.filter (fun u : Fin n ↦ u.val < k b v)).card =
        (Finset.range (k b v)).card := by
      refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact Finset.mem_range.mpr hu
      · intro u₁ _ u₂ _ h; exact Fin.ext h
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨⟨j, lt_of_lt_of_le hj (hk b v hp)⟩, by simp [hj], rfl⟩
    rw [hbij, Finset.card_range]
  · rintro ⟨b₁, v₁⟩ _ ⟨b₂, v₂⟩ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ω h₁ h₂
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    rcases h₁ with ⟨u₁, _, rfl⟩
    rcases h₂ with ⟨u₂, _, heq'⟩
    rcases Prod.mk.inj heq' with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, _⟩
    exact hne rfl

/-- Canonical non-degenerate `IndividualTrial` on `FiniteStageSpace m n` specified by a stage-`1`
treatment rule `X : Bool → Fin m → Bool` and stage-`2` outcome count thresholds
`yNat, yFalse, yTrue : Bool → Fin m → ℕ` (bounded by `n`). -/
noncomputable def mkThresholdTrial (m n : ℕ) [NeZero m] [NeZero n]
    (X : Bool → Fin m → Bool)
    (yNat yFalse yTrue : Bool → Fin m → ℕ) :
    IndividualTrial (FiniteStageSpace m n) (FiniteStageSpace m n) (FiniteStageSpace m n) where
  nat := finiteThreeStageSpace m n
  intvFalse := finiteThreeStageSpace m n
  intvTrue := finiteThreeStageSpace m n
  initIsoFalse := MeasureSpaceIso.refl _ _
  initIsoTrue := MeasureSpaceIso.refl _ _
  treat ω := X ω.1 ω.2.1
  measurable_treat_m₁ := by
    intro s _
    exact ⟨(fun p : Bool × Fin m ↦ X p.1 p.2) ⁻¹' s, trivial, rfl⟩
  outcome ω := decide (ω.2.2.val < yNat ω.1 ω.2.1)
  measurable_outcome := fun _ _ ↦ trivial
  potFalse ω := decide (ω.2.2.val < yFalse ω.1 ω.2.1)
  measurable_potFalse := fun _ _ ↦ trivial
  potTrue ω := decide (ω.2.2.val < yTrue ω.1 ω.2.1)
  measurable_potTrue := fun _ _ ↦ trivial

/-- Canonical intermediate-time isomorphism (`first`) for `mkThresholdTrial`. -/
noncomputable def mkThresholdIso (m n : ℕ) [NeZero m] [NeZero n]
    (X : Bool → Fin m → Bool)
    (yNat yFalse yTrue : Bool → Fin m → ℕ) :
    IntermediateIso (mkThresholdTrial m n X yNat yFalse yTrue) where
  isoFalse := MeasureSpaceIso.refl _ _
  isoTrue := MeasureSpaceIso.refl _ _

/-- Closed-form propensity probability of `mkThresholdTrial`. -/
theorem mkThresholdTrial_propensity {m n : ℕ} [NeZero m] [NeZero n]
    (X : Bool → Fin m → Bool) (yNat yFalse yTrue : Bool → Fin m → ℕ) :
    (mkThresholdTrial m n X yNat yFalse yTrue).propensity =
      ((∑ p : Bool × Fin m, if X p.1 p.2 = true then (1 : ℕ) else 0 : ℕ) : ℝ) / (2 * m : ℕ) := by
  rw [IndividualTrial.propensity_def, IndividualTrial.treatEvent_def]
  change (finiteStageProb m n).real {ω | X ω.1 ω.2.1 = true} = _
  rw [finiteStageProb_real_of_bool (fun ω ↦ X ω.1 ω.2.1)]
  have h1 :
      (Finset.univ.filter (fun ω : FiniteStageSpace m n ↦ X ω.1 ω.2.1 = true)) =
      (Finset.univ.filter
        (fun ω : FiniteStageSpace m n ↦ (X ω.1 ω.2.1 && decide (ω.2.2.val < n)) = true)) := by
    ext ω; simp
  have hsum : (∑ p : Bool × Fin m, if X p.1 p.2 = true then n else 0) =
      (∑ p : Bool × Fin m, if X p.1 p.2 = true then 1 else 0) * n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [h1, card_threshold_filter X (fun _ _ ↦ n) (fun _ _ _ ↦ le_rfl), hsum]
  push_cast
  exact mul_div_mul_right _ _ hn0

/-- Closed-form control interventional prognosis $r_i(0)$ of `mkThresholdTrial`. -/
theorem mkThresholdTrial_intvPrognosis_false {m n : ℕ} [NeZero m] [NeZero n]
    (X : Bool → Fin m → Bool) (yNat yFalse yTrue : Bool → Fin m → ℕ)
    (hf : ∀ b v, yFalse b v ≤ n) :
    (mkThresholdTrial m n X yNat yFalse yTrue).intvPrognosis false =
      ((∑ p : Bool × Fin m, yFalse p.1 p.2 : ℕ) : ℝ) / (2 * m * n : ℕ) := by
  rw [IndividualTrial.intvPrognosis_false_eq_probReal]
  change (finiteStageProb m n).real {ω | decide (ω.2.2.val < yFalse ω.1 ω.2.1) = true} = _
  rw [finiteStageProb_real_of_bool (fun ω ↦ decide (ω.2.2.val < yFalse ω.1 ω.2.1))]
  have h1 :
      (Finset.univ.filter (fun ω : FiniteStageSpace m n ↦
        decide (ω.2.2.val < yFalse ω.1 ω.2.1) = true)) =
      (Finset.univ.filter (fun ω : FiniteStageSpace m n ↦
        ((fun _ _ ↦ true) ω.1 ω.2.1 && decide (ω.2.2.val < yFalse ω.1 ω.2.1)) = true)) := by
    ext ω; simp
  rw [h1, card_threshold_filter (fun _ _ ↦ true) yFalse (fun b v _ ↦ hf b v)]
  simp

/-- Closed-form active interventional prognosis $r_i(1)$ of `mkThresholdTrial`. -/
theorem mkThresholdTrial_intvPrognosis_true {m n : ℕ} [NeZero m] [NeZero n]
    (X : Bool → Fin m → Bool) (yNat yFalse yTrue : Bool → Fin m → ℕ)
    (ht : ∀ b v, yTrue b v ≤ n) :
    (mkThresholdTrial m n X yNat yFalse yTrue).intvPrognosis true =
      ((∑ p : Bool × Fin m, yTrue p.1 p.2 : ℕ) : ℝ) / (2 * m * n : ℕ) := by
  rw [IndividualTrial.intvPrognosis_true_eq_probReal]
  change (finiteStageProb m n).real {ω | decide (ω.2.2.val < yTrue ω.1 ω.2.1) = true} = _
  rw [finiteStageProb_real_of_bool (fun ω ↦ decide (ω.2.2.val < yTrue ω.1 ω.2.1))]
  have h1 :
      (Finset.univ.filter (fun ω : FiniteStageSpace m n ↦
        decide (ω.2.2.val < yTrue ω.1 ω.2.1) = true)) =
      (Finset.univ.filter (fun ω : FiniteStageSpace m n ↦
        ((fun _ _ ↦ true) ω.1 ω.2.1 && decide (ω.2.2.val < yTrue ω.1 ω.2.1)) = true)) := by
    ext ω; simp
  rw [h1, card_threshold_filter (fun _ _ ↦ true) yTrue (fun b v _ ↦ ht b v)]
  simp

private theorem setAverage_threshold_eq {m n : ℕ} [NeZero m] [NeZero n]
    (P : Bool → Fin m → Bool) (k : Bool → Fin m → ℕ)
    (hk : ∀ b v, P b v = true → k b v ≤ n) :
    (let _ : MeasurableSpace (FiniteStageSpace m n) := stageTwoMeasurableSpace m n
     ⨍ ω in {ω | P ω.1 ω.2.1 = true},
       boolToReal (decide (ω.2.2.val < k ω.1 ω.2.1)) ∂finiteStageProb m n) =
      ((∑ p : Bool × Fin m, if P p.1 p.2 = true then k p.1 p.2 else 0 : ℕ) : ℝ) /
        (((∑ p : Bool × Fin m, if P p.1 p.2 = true then (1 : ℕ) else 0 : ℕ) * n : ℕ) : ℝ) := by
  let _ : MeasurableSpace (FiniteStageSpace m n) := stageTwoMeasurableSpace m n
  have _ : DiscreteMeasurableSpace (FiniteStageSpace m n) := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (finiteStageProb m n) := isProbabilityMeasure_finiteStageProb m n
  rw [setAverage_eq, smul_eq_mul]
  have hind :
      (fun ω : FiniteStageSpace m n ↦ boolToReal (decide (ω.2.2.val < k ω.1 ω.2.1))) =
      {ω : FiniteStageSpace m n | ω.2.2.val < k ω.1 ω.2.1}.indicator
        (1 : FiniteStageSpace m n → ℝ) := by
    ext ω
    by_cases h : ω.2.2.val < k ω.1 ω.2.1 <;> simp [h]
  have hsetInt :
      ∫ ω in {ω | P ω.1 ω.2.1 = true},
          boolToReal (decide (ω.2.2.val < k ω.1 ω.2.1)) ∂finiteStageProb m n =
        (finiteStageProb m n).real
          {ω : FiniteStageSpace m n |
            (P ω.1 ω.2.1 && decide (ω.2.2.val < k ω.1 ω.2.1)) = true} := by
    rw [hind, ← integral_indicator MeasurableSet.of_discrete, Set.indicator_indicator,
      integral_indicator_one MeasurableSet.of_discrete]
    congr 1; ext ω; simp
  rw [hsetInt, finiteStageProb_real_of_bool (fun ω ↦ P ω.1 ω.2.1),
    finiteStageProb_real_of_bool (fun ω ↦ P ω.1 ω.2.1 && decide (ω.2.2.val < k ω.1 ω.2.1)),
    card_threshold_filter P k hk]
  have hc2 :
      (Finset.univ.filter (fun ω : FiniteStageSpace m n ↦ P ω.1 ω.2.1 = true)).card =
      (∑ p : Bool × Fin m, if P p.1 p.2 = true then 1 else 0) * n := by
    have h1 :
        (Finset.univ.filter (fun ω : FiniteStageSpace m n ↦ P ω.1 ω.2.1 = true)) =
        (Finset.univ.filter (fun ω : FiniteStageSpace m n ↦
          (P ω.1 ω.2.1 && decide (ω.2.2.val < n)) = true)) := by
      ext ω; simp
    rw [h1, card_threshold_filter P (fun _ _ ↦ n) (fun _ _ _ ↦ le_rfl), Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp
  rw [hc2]
  have hden : ((2 * m * n : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by decide) (NeZero.ne m)) (NeZero.ne n))
  rw [inv_div, div_mul_eq_mul_div, mul_div_cancel₀ _ hden, Nat.cast_mul]

/-- Closed-form natural conditional prognosis $r_{i|x}$ of `mkThresholdTrial`. -/
theorem mkThresholdTrial_natCondPrognosis {m n : ℕ} [NeZero m] [NeZero n]
    (X : Bool → Fin m → Bool) (yNat yFalse yTrue : Bool → Fin m → ℕ) (x : Bool)
    (hnat : ∀ b v, X b v = x → yNat b v ≤ n) :
    (mkThresholdTrial m n X yNat yFalse yTrue).natCondPrognosis x =
      ((∑ p : Bool × Fin m, if X p.1 p.2 = x then yNat p.1 p.2 else 0 : ℕ) : ℝ) /
        (((∑ p : Bool × Fin m, if X p.1 p.2 = x then (1 : ℕ) else 0 : ℕ) * n : ℕ) : ℝ) := by
  rw [IndividualTrial.natCondPrognosis_def, IndividualTrial.treatEvent_def]
  change (let _ : MeasurableSpace (FiniteStageSpace m n) := stageTwoMeasurableSpace m n
    ⨍ ω in {ω | X ω.1 ω.2.1 = x},
      boolToReal (decide (ω.2.2.val < yNat ω.1 ω.2.1)) ∂finiteStageProb m n) = _
  have heq : ({ω : FiniteStageSpace m n | X ω.1 ω.2.1 = x}) =
      {ω : FiniteStageSpace m n | (fun b v ↦ decide (X b v = x)) ω.1 ω.2.1 = true} := by
    ext ω; simp
  rw [heq, setAverage_threshold_eq (fun b v ↦ decide (X b v = x)) yNat
    (fun b v h ↦ hnat b v (of_decide_eq_true h))]
  simp only [decide_eq_true_eq]

/-- Closed-form conditional potential prognosis $E(Y_{i,0} \mid X_i = b)$ under `mkThresholdIso`. -/
theorem mkThresholdIso_condPotPrognosis_false {m n : ℕ} [NeZero m] [NeZero n]
    (X : Bool → Fin m → Bool) (yNat yFalse yTrue : Bool → Fin m → ℕ) (b : Bool)
    (hf : ∀ b₀ v, X b₀ v = b → yFalse b₀ v ≤ n) :
    (mkThresholdIso m n X yNat yFalse yTrue).condPotPrognosis false b =
      ((∑ p : Bool × Fin m, if X p.1 p.2 = b then yFalse p.1 p.2 else 0 : ℕ) : ℝ) /
        (((∑ p : Bool × Fin m, if X p.1 p.2 = b then (1 : ℕ) else 0 : ℕ) * n : ℕ) : ℝ) := by
  rw [IntermediateIso.condPotPrognosis_false_def, IntermediateIso.intvTreatFalse_def]
  change (let _ : MeasurableSpace (FiniteStageSpace m n) := stageTwoMeasurableSpace m n
    ⨍ ω₀ in {ω₀ | X ω₀.1 ω₀.2.1 = b},
      boolToReal (decide (ω₀.2.2.val < yFalse ω₀.1 ω₀.2.1)) ∂finiteStageProb m n) = _
  have heq : ({ω₀ : FiniteStageSpace m n | X ω₀.1 ω₀.2.1 = b}) =
      {ω₀ : FiniteStageSpace m n | (fun b₀ v ↦ decide (X b₀ v = b)) ω₀.1 ω₀.2.1 = true} := by
    ext ω₀; simp
  rw [heq, setAverage_threshold_eq (fun b₀ v ↦ decide (X b₀ v = b)) yFalse
    (fun b₀ v h ↦ hf b₀ v (of_decide_eq_true h))]
  simp only [decide_eq_true_eq]

/-- Closed-form conditional potential prognosis $E(Y_{i,1} \mid X_i = b)$ under `mkThresholdIso`. -/
theorem mkThresholdIso_condPotPrognosis_true {m n : ℕ} [NeZero m] [NeZero n]
    (X : Bool → Fin m → Bool) (yNat yFalse yTrue : Bool → Fin m → ℕ) (b : Bool)
    (ht : ∀ b₀ v, X b₀ v = b → yTrue b₀ v ≤ n) :
    (mkThresholdIso m n X yNat yFalse yTrue).condPotPrognosis true b =
      ((∑ p : Bool × Fin m, if X p.1 p.2 = b then yTrue p.1 p.2 else 0 : ℕ) : ℝ) /
        (((∑ p : Bool × Fin m, if X p.1 p.2 = b then (1 : ℕ) else 0 : ℕ) * n : ℕ) : ℝ) := by
  rw [IntermediateIso.condPotPrognosis_true_def, IntermediateIso.intvTreatTrue_def]
  change (let _ : MeasurableSpace (FiniteStageSpace m n) := stageTwoMeasurableSpace m n
    ⨍ ω₁ in {ω₁ | X ω₁.1 ω₁.2.1 = b},
      boolToReal (decide (ω₁.2.2.val < yTrue ω₁.1 ω₁.2.1)) ∂finiteStageProb m n) = _
  have heq : ({ω₁ : FiniteStageSpace m n | X ω₁.1 ω₁.2.1 = b}) =
      {ω₁ : FiniteStageSpace m n | (fun b₀ v ↦ decide (X b₀ v = b)) ω₁.1 ω₁.2.1 = true} := by
    ext ω₁; simp
  rw [heq, setAverage_threshold_eq (fun b₀ v ↦ decide (X b₀ v = b)) yTrue
    (fun b₀ v h ↦ ht b₀ v (of_decide_eq_true h))]
  simp only [decide_eq_true_eq]

/-- Helper identity evaluating `lpObjective` on a finite discrete measure on `UnitCube3`. -/
private theorem discreteCubeMeasure_objective {n : ℕ} {w : Fin n → ℝ}
    (hw_nonneg : ∀ k : Fin n, 0 ≤ w k) (hw_sum : ∑ k : Fin n, w k = 1)
    (pts : Fin n → UnitCube3) :
    lpObjective (⟨discreteCubeMeasure w pts,
      isProbabilityMeasure_discreteCubeMeasure hw_nonneg hw_sum pts⟩ :
        ProbabilityMeasure UnitCube3) =
      ∑ k : Fin n, w k * ((pts k).r1 - (pts k).r0) :=
  (lpObjective_def _).trans (integral_discreteCubeMeasure hw_nonneg pts _)

/-! ### 2. Joint Non-Vacuity and Counterexample 1 (`Short.tex:358`) -/

/-- Stage-1 treatment rule for Type-A units in `heterogeneousStudy` ($\pi_i = 1/4$). -/
def hetTypeAX (_b : Bool) (v : Fin 4) : Bool := decide (v.val < 1)

/-- Stage-2 natural outcome threshold for Type-A units ($r_{i|0} = 2/5, r_{i|1} = 4/5$). -/
def hetTypeAYNat (_b : Bool) (v : Fin 4) : ℕ := if v.val < 1 then 4 else 2

/-- Stage-2 control potential outcome threshold for Type-A units. -/
def hetTypeAYFalse (_b : Bool) (v : Fin 4) : ℕ := if v.val < 1 then 3 else 1

/-- Stage-2 active potential outcome threshold for Type-A units. -/
def hetTypeAYTrue (_b : Bool) (v : Fin 4) : ℕ := if v.val < 1 then 4 else 3

/-- Stage-1 treatment rule for Type-B units in `heterogeneousStudy` ($\pi_i = 3/4$). -/
def hetTypeBX (_b : Bool) (v : Fin 4) : Bool := decide (v.val < 3)

/-- Stage-2 natural outcome threshold for Type-B units ($r_{i|0} = 4/5, r_{i|1} = 2/5$). -/
def hetTypeBYNat (_b : Bool) (v : Fin 4) : ℕ := if v.val < 3 then 2 else 4

/-- Stage-2 control potential outcome threshold for Type-B units. -/
def hetTypeBYFalse (_b : Bool) (v : Fin 4) : ℕ := if v.val < 3 then 1 else 3

/-- Stage-2 active potential outcome threshold for Type-B units. -/
def hetTypeBYTrue (_b : Bool) (v : Fin 4) : ℕ := if v.val < 3 then 3 else 4

/-- Type-A individual trial ($\pi_i = 1/4, r_{i|0} = 2/5, r_{i|1} = 4/5$). -/
noncomputable def hetUnitATrial :
    IndividualTrial (FiniteStageSpace 4 5) (FiniteStageSpace 4 5) (FiniteStageSpace 4 5) :=
  mkThresholdTrial 4 5 hetTypeAX hetTypeAYNat hetTypeAYFalse hetTypeAYTrue

/-- Type-B individual trial ($\pi_i = 3/4, r_{i|0} = 4/5, r_{i|1} = 2/5$). -/
noncomputable def hetUnitBTrial :
    IndividualTrial (FiniteStageSpace 4 5) (FiniteStageSpace 4 5) (FiniteStageSpace 4 5) :=
  mkThresholdTrial 4 5 hetTypeBX hetTypeBYNat hetTypeBYFalse hetTypeBYTrue

private theorem hetUnitATrial_stats :
    hetUnitATrial.propensity = 1 / 4 ∧
      hetUnitATrial.natCondPrognosis false = 2 / 5 ∧
      hetUnitATrial.natCondPrognosis true = 4 / 5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hetUnitATrial, mkThresholdTrial_propensity]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, hetTypeAX]
    norm_num
  · rw [hetUnitATrial, mkThresholdTrial_natCondPrognosis _ _ _ _ false (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, hetTypeAX, hetTypeAYNat]
    norm_num
  · rw [hetUnitATrial, mkThresholdTrial_natCondPrognosis _ _ _ _ true (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, hetTypeAX, hetTypeAYNat]
    norm_num

private theorem hetUnitBTrial_stats :
    hetUnitBTrial.propensity = 3 / 4 ∧
      hetUnitBTrial.natCondPrognosis false = 4 / 5 ∧
      hetUnitBTrial.natCondPrognosis true = 2 / 5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hetUnitBTrial, mkThresholdTrial_propensity]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, hetTypeBX]
    norm_num
  · rw [hetUnitBTrial, mkThresholdTrial_natCondPrognosis _ _ _ _ false (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, hetTypeBX, hetTypeBYNat]
    norm_num
  · rw [hetUnitBTrial, mkThresholdTrial_natCondPrognosis _ _ _ _ true (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, hetTypeBX, hetTypeBYNat]
    norm_num

/-- Heterogeneous 4-unit `PopulationStudy` with non-constant propensities ($1/4$ and $3/4$),
strictly nested filtrations on every unit, intermediate-time isomorphisms (`first`), and balanced
observed contingency table $(1/4, 1/4, 1/4, 1/4)$. -/
noncomputable def heterogeneousStudy :
    PopulationStudy 4 (fun _ ↦ FiniteStageSpace 4 5) (fun _ ↦ FiniteStageSpace 4 5)
      (fun _ ↦ FiniteStageSpace 4 5) where
  unit i := if i.val < 2 then hetUnitATrial else hetUnitBTrial
  obsTreat := ![false, true, false, true]
  obsOutcome := ![true, true, false, false]

/-- Unit-level `IntermediateIso` (`first`) on every unit of `heterogeneousStudy`. -/
noncomputable def heterogeneousStudyIso (i : Fin 4) :
    IntermediateIso (heterogeneousStudy.unit i) := by
  dsimp only [heterogeneousStudy]
  split_ifs
  · exact mkThresholdIso 4 5 hetTypeAX hetTypeAYNat hetTypeAYFalse hetTypeAYTrue
  · exact mkThresholdIso 4 5 hetTypeBX hetTypeBYNat hetTypeBYFalse hetTypeBYTrue

/-- Unit coordinates $(\pi_i, r_{i|0}, r_{i|1}) \in C$ for `heterogeneousStudy`. -/
noncomputable def hetUnitPoint (i : Fin 4) : UnitCube3 :=
  if i.val < 2 then
    UnitCube3.mk (1 / 4) (2 / 5) (4 / 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else
    UnitCube3.mk (3 / 4) (4 / 5) (2 / 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem hetData_cells :
    let D := ContingencyData.ofPopulationStudy heterogeneousStudy
    D.p01 = 1 / 4 ∧ D.p11 = 1 / 4 ∧ D.p00 = 1 / 4 ∧ D.p10 = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [ContingencyData.ofPopulationStudy_p01, ContingencyData.ofPopulationStudy_p11,
      ContingencyData.ofPopulationStudy_p00, ContingencyData.ofPopulationStudy_p10,
      PopulationStudy.obsJointProb_def, PopulationStudy.popMeasure_real_apply,
      heterogeneousStudy]
    rw [Finset.card_filter]
    norm_num [Fin.sum_univ_four]

/-- **Joint Non-Vacuity Theorem**: `heterogeneousStudy` simultaneously satisfies
`HasProbabilisticAssignment`, unit-level `IntermediateIso`, empirical `IsBackgroundLPFeasible`
at $(f, g) = (1/16, 0)$, `nonCausalEstimand_mem_bounds`, and
`causalEstimand_mem_lp_shifted_bounds`. -/
theorem heterogeneousStudy_joint_nonvacuity :
    let D := ContingencyData.ofPopulationStudy heterogeneousStudy
    heterogeneousStudy.HasProbabilisticAssignment ∧
      IsBackgroundLPFeasible D (1 / 16) 0
        ⟨(PopulationStudy.popMeasure 4).map hetUnitPoint, inferInstance⟩ ∧
      (lpMinBound D (1 / 16) 0 ≤ heterogeneousStudy.nonCausalEstimand ∧
        heterogeneousStudy.nonCausalEstimand ≤ lpMaxBound D (1 / 16) 0) ∧
      (lpMinBound D (1 / 16) 0 - heterogeneousStudy.versionBias ≤
          heterogeneousStudy.causalEstimand ∧
        heterogeneousStudy.causalEstimand ≤
          lpMaxBound D (1 / 16) 0 - heterogeneousStudy.versionBias) := by
  intro D
  rcases hetUnitATrial_stats with ⟨ha_pi, ha_r0, ha_r1⟩
  rcases hetUnitBTrial_stats with ⟨hb_pi, hb_r0, hb_r1⟩
  rcases hetData_cells with ⟨hp01, hp11, hp00, hp10⟩
  have hpx : D.treatProb = 1 / 2 := by rw [ContingencyData.treatProb_def, hp11, hp10]; norm_num
  have hpy : D.outcomeProb = 1 / 2 := by
    rw [ContingencyData.outcomeProb_def, hp01, hp11]; norm_num
  have hprob : heterogeneousStudy.HasProbabilisticAssignment := by
    intro i; fin_cases i <;> simp [heterogeneousStudy, ha_pi, hb_pi] <;> norm_num
  have hpt : ∀ i : Fin 4,
      (hetUnitPoint i).pi = (heterogeneousStudy.unit i).propensity ∧
      (hetUnitPoint i).r0 = (heterogeneousStudy.unit i).natCondPrognosis false ∧
      (hetUnitPoint i).r1 = (heterogeneousStudy.unit i).natCondPrognosis true := by
    intro i; fin_cases i <;> simp [hetUnitPoint, heterogeneousStudy, ha_pi, ha_r0, ha_r1,
      hb_pi, hb_r0, hb_r1]
  have hfeas : IsBackgroundLPFeasible D (1 / 16) 0
      ⟨(PopulationStudy.popMeasure 4).map hetUnitPoint, inferInstance⟩ := by
    constructor <;> simp only [ProbabilityMeasure.coe_mk]
    · rw [integral_map (f := fun p : UnitCube3 ↦ (1 - p.pi) * p.r0)
        Measurable.of_discrete.aemeasurable
        ((measurable_const.sub UnitCube3.measurable_pi).mul
          UnitCube3.measurable_r0).aestronglyMeasurable,
        PopulationStudy.integral_popMeasure, hp01]
      norm_num [Fin.sum_univ_four, hetUnitPoint]
    · rw [integral_map (f := fun p : UnitCube3 ↦ p.pi * p.r1)
        Measurable.of_discrete.aemeasurable
        (UnitCube3.measurable_pi.mul UnitCube3.measurable_r1).aestronglyMeasurable,
        PopulationStudy.integral_popMeasure, hp11]
      norm_num [Fin.sum_univ_four, hetUnitPoint]
    · rw [integral_map (f := fun p : UnitCube3 ↦ (1 - p.pi) * (1 - p.r0))
        Measurable.of_discrete.aemeasurable
        ((measurable_const.sub UnitCube3.measurable_pi).mul
          (measurable_const.sub UnitCube3.measurable_r0)).aestronglyMeasurable,
        PopulationStudy.integral_popMeasure, hp00]
      norm_num [Fin.sum_univ_four, hetUnitPoint]
    · rw [integral_map (f := fun p : UnitCube3 ↦ p.pi * (1 - p.r1))
        Measurable.of_discrete.aemeasurable
        (UnitCube3.measurable_pi.mul
          (measurable_const.sub UnitCube3.measurable_r1)).aestronglyMeasurable,
        PopulationStudy.integral_popMeasure, hp10]
      norm_num [Fin.sum_univ_four, hetUnitPoint]
    · rw [integral_map (f := fun p : UnitCube3 ↦ (p.pi - D.treatProb) ^ 2)
        Measurable.of_discrete.aemeasurable
        ((UnitCube3.measurable_pi.sub measurable_const).pow_const 2).aestronglyMeasurable,
        PopulationStudy.integral_popMeasure, hpx]
      norm_num [Fin.sum_univ_four, hetUnitPoint]
    · rw [integral_map (f := fun p : UnitCube3 ↦ (p.cubePrognosis - D.outcomeProb) ^ 2)
        Measurable.of_discrete.aemeasurable
        ((UnitCube3.measurable_cubePrognosis.sub measurable_const).pow_const
          2).aestronglyMeasurable,
        PopulationStudy.integral_popMeasure, hpy]
      norm_num [Fin.sum_univ_four, hetUnitPoint, UnitCube3.cubePrognosis_def]
  exact ⟨hprob, hfeas,
    heterogeneousStudy.nonCausalEstimand_mem_bounds hetUnitPoint hpt hfeas,
    heterogeneousStudy.causalEstimand_mem_lp_shifted_bounds hetUnitPoint hpt hfeas⟩

/-- Stage-1 treatment rule for `equalPrognosisUnitTrial` ($\pi_i = 1/2$). -/
def eqCubeX (_b : Bool) (v : Fin 2) : Bool := decide (v.val = 1)

/-- Stage-2 natural outcome threshold for `equalPrognosisUnitTrial` ($r_{i|0} = r_{i|1} = 1/2$). -/
def eqCubeYNat (_b : Bool) (_v : Fin 2) : ℕ := 2

/-- Stage-2 control potential outcome threshold for `equalPrognosisUnitTrial` ($r_i(0) = 5/8$). -/
def eqCubeYFalse (_b : Bool) (v : Fin 2) : ℕ := if v.val = 1 then 3 else 2

/-- Stage-2 active potential outcome threshold for `equalPrognosisUnitTrial` ($r_i(1) = 3/8$). -/
def eqCubeYTrue (_b : Bool) (v : Fin 2) : ℕ := if v.val = 1 then 2 else 1

/-- Unit trial with $\pi_i = 1/2$, $r_{i|0} = r_{i|1} = 1/2$, $r_i(0) = 5/8$, $r_i(1) = 3/8$,
so $K_i = 1/4$ and $\tau_i = -1/4$. -/
noncomputable def equalPrognosisUnitTrial :
    IndividualTrial (FiniteStageSpace 2 4) (FiniteStageSpace 2 4) (FiniteStageSpace 2 4) :=
  mkThresholdTrial 2 4 eqCubeX eqCubeYNat eqCubeYFalse eqCubeYTrue

private theorem equalPrognosisUnitTrial_stats :
    equalPrognosisUnitTrial.propensity = 1 / 2 ∧
      equalPrognosisUnitTrial.natCondPrognosis false = 1 / 2 ∧
      equalPrognosisUnitTrial.natCondPrognosis true = 1 / 2 ∧
      equalPrognosisUnitTrial.intvPrognosis false = 5 / 8 ∧
      equalPrognosisUnitTrial.intvPrognosis true = 3 / 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [equalPrognosisUnitTrial, mkThresholdTrial_propensity]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, eqCubeX]
    norm_num
  · rw [equalPrognosisUnitTrial, mkThresholdTrial_natCondPrognosis _ _ _ _ false (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, eqCubeX, eqCubeYNat]
    norm_num
  · rw [equalPrognosisUnitTrial, mkThresholdTrial_natCondPrognosis _ _ _ _ true (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, eqCubeX, eqCubeYNat]
    norm_num
  · rw [equalPrognosisUnitTrial, mkThresholdTrial_intvPrognosis_false _ _ _ _ (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, eqCubeYFalse]
    norm_num
  · rw [equalPrognosisUnitTrial, mkThresholdTrial_intvPrognosis_true _ _ _ _ (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, eqCubeYTrue]
    norm_num

/-- **Counterexample 1 (`Short.tex:358`, Eq. (16) strict inequality)**:
4-unit `PopulationStudy` with $f = 0$, $g = 1/4$, $\pi_i = r_{i|0} = r_{i|1} = 1/2$, $K = 1/4$,
and $\tau = -1/4$. -/
noncomputable def strictMainIntervalCounterexampleStudy :
    PopulationStudy 4 (fun _ ↦ FiniteStageSpace 2 4) (fun _ ↦ FiniteStageSpace 2 4)
      (fun _ ↦ FiniteStageSpace 2 4) where
  unit _ := equalPrognosisUnitTrial
  obsTreat := ![false, true, false, true]
  obsOutcome := ![true, true, false, false]

private theorem strictCeData_cells :
    let D := ContingencyData.ofPopulationStudy strictMainIntervalCounterexampleStudy
    D.p01 = 1 / 4 ∧ D.p11 = 1 / 4 ∧ D.p00 = 1 / 4 ∧ D.p10 = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [ContingencyData.ofPopulationStudy_p01, ContingencyData.ofPopulationStudy_p11,
      ContingencyData.ofPopulationStudy_p00, ContingencyData.ofPopulationStudy_p10,
      PopulationStudy.obsJointProb_def, PopulationStudy.popMeasure_real_apply,
      strictMainIntervalCounterexampleStudy]
    rw [Finset.card_filter]
    norm_num [Fin.sum_univ_four]

/-- **Counterexample 1 refutation (`Short.tex:358`)**: at $f = 0$ and $g = 1/4$, the shifted
identification interval collapses to the single point $L - K = \tau = U - K = -1/4$, so the
strict inequality $L - K < \tau < U - K$ printed in `Short.tex:358` is false while the repaired
non-strict bound $L - K \le \tau \le U - K$ holds. -/
theorem not_strict_maininterval_at_f_eq_zero :
    let D := ContingencyData.ofPopulationStudy strictMainIntervalCounterexampleStudy
    let g : ℝ := 1 / 4
    strictMainIntervalCounterexampleStudy.HasProbabilisticAssignment ∧
      (lpMinBound D 0 g - strictMainIntervalCounterexampleStudy.versionBias =
        strictMainIntervalCounterexampleStudy.causalEstimand ∧
       strictMainIntervalCounterexampleStudy.causalEstimand =
        lpMaxBound D 0 g - strictMainIntervalCounterexampleStudy.versionBias) ∧
      ¬ (lpMinBound D 0 g - strictMainIntervalCounterexampleStudy.versionBias <
          strictMainIntervalCounterexampleStudy.causalEstimand ∧
        strictMainIntervalCounterexampleStudy.causalEstimand <
          lpMaxBound D 0 g - strictMainIntervalCounterexampleStudy.versionBias) := by
  intro D g
  rcases equalPrognosisUnitTrial_stats with ⟨hpi, hr0, hr1, hir0, hir1⟩
  rcases strictCeData_cells with ⟨hp01, hp11, hp00, hp10⟩
  have hprob : strictMainIntervalCounterexampleStudy.HasProbabilisticAssignment := by
    intro _; simp only [strictMainIntervalCounterexampleStudy, hpi]; norm_num
  have hbounds := lpBounds_eq_riskDiff_of_f_eq_zero (D := D) (g := g) (by norm_num [g])
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hrd : D.riskDiff = 0 := by
    rw [ContingencyData.riskDiff_def, ContingencyData.treatedRisk_def,
      ContingencyData.controlRisk_def, ContingencyData.treatProb_def, hp01, hp11, hp10]
    norm_num
  have hK : strictMainIntervalCounterexampleStudy.versionBias = 1 / 4 := by
    simp only [PopulationStudy.versionBias_def, IndividualTrial.versionBias_def,
      strictMainIntervalCounterexampleStudy, hr0, hr1, hir0, hir1]
    norm_num
  have htau : strictMainIntervalCounterexampleStudy.causalEstimand = -(1 / 4) := by
    simp only [PopulationStudy.causalEstimand_def, strictMainIntervalCounterexampleStudy,
      hir0, hir1]
    norm_num
  refine ⟨hprob, ⟨?_, ?_⟩, ?_⟩
  · rw [hbounds.1, hrd, hK, htau]; norm_num
  · rw [hbounds.2, hrd, hK, htau]; norm_num
  · rintro ⟨hlt, _⟩
    rw [hbounds.1, hrd, hK, htau] at hlt
    linarith

private theorem condExp_const_threshold_ae_eq {m n : ℕ} [NeZero m] [NeZero n]
    (k : ℕ) (hk : k ≤ n) :
    let _ : MeasurableSpace (FiniteStageSpace m n) := stageTwoMeasurableSpace m n
    (fun _ : FiniteStageSpace m n ↦ (k : ℝ) / n) =ᵐ[finiteStageProb m n]
      condExp (stageOneMeasurableSpace m n) (finiteStageProb m n)
        (fun ω ↦ boolToReal (decide (ω.2.2.val < k))) := by
  let _ : MeasurableSpace (FiniteStageSpace m n) := stageTwoMeasurableSpace m n
  have _ : DiscreteMeasurableSpace (FiniteStageSpace m n) := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (finiteStageProb m n) := isProbabilityMeasure_finiteStageProb m n
  have _ : SigmaFinite ((finiteStageProb m n).trim (stageOne_le_stageTwo m n)) :=
    (isFiniteMeasure_trim (stageOne_le_stageTwo m n)).toSigmaFinite
  have hf_int :
      Integrable (fun ω : FiniteStageSpace m n ↦ boolToReal (decide (ω.2.2.val < k)))
        (finiteStageProb m n) := by
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (boolToReal_nonneg _)]
    exact boolToReal_le_one _
  refine ae_eq_condExp_of_forall_setIntegral_eq (stageOne_le_stageTwo m n) hf_int
    (fun _ _ _ ↦ integrableOn_const) (fun s hs _ ↦ ?_)
    (aestronglyMeasurable_const (m := stageOneMeasurableSpace m n))
  rcases hs with ⟨t, _, rfl⟩
  let P : Bool → Fin m → Bool := fun b v ↦ @decide ((b, v) ∈ t) (Classical.propDecidable _)
  have hs_eq : (fun ω : FiniteStageSpace m n ↦ (ω.1, ω.2.1)) ⁻¹' t =
      {ω : FiniteStageSpace m n | P ω.1 ω.2.1 = true} := by
    ext ω
    simp [P]
  rw [hs_eq, setIntegral_const, smul_eq_mul, finiteStageProb_real_of_bool (fun ω ↦ P ω.1 ω.2.1)]
  have hc2 :
      (Finset.univ.filter (fun ω : FiniteStageSpace m n ↦ P ω.1 ω.2.1 = true)).card =
      (∑ p : Bool × Fin m, if P p.1 p.2 = true then 1 else 0) * n := by
    have h1 :
        (Finset.univ.filter (fun ω : FiniteStageSpace m n ↦ P ω.1 ω.2.1 = true)) =
        (Finset.univ.filter (fun ω : FiniteStageSpace m n ↦
          (P ω.1 ω.2.1 && decide (ω.2.2.val < n)) = true)) := by
      ext ω; simp
    rw [h1, card_threshold_filter P (fun _ _ ↦ n) (fun _ _ _ ↦ le_rfl), Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp
  have hind :
      (fun ω : FiniteStageSpace m n ↦ boolToReal (decide (ω.2.2.val < k))) =
      {ω : FiniteStageSpace m n | ω.2.2.val < k}.indicator (1 : FiniteStageSpace m n → ℝ) := by
    ext ω
    by_cases h : ω.2.2.val < k <;> simp [h]
  have hsetInt :
      ∫ ω in {ω | P ω.1 ω.2.1 = true},
          boolToReal (decide (ω.2.2.val < k)) ∂finiteStageProb m n =
        (finiteStageProb m n).real
          {ω : FiniteStageSpace m n | (P ω.1 ω.2.1 && decide (ω.2.2.val < k)) = true} := by
    rw [hind, ← integral_indicator MeasurableSet.of_discrete, Set.indicator_indicator,
      integral_indicator_one MeasurableSet.of_discrete]
    congr 1; ext ω; simp
  rw [hsetInt, finiteStageProb_real_of_bool
    (fun ω ↦ P ω.1 ω.2.1 && decide (ω.2.2.val < k)),
    card_threshold_filter P (fun _ _ ↦ k) (fun _ _ _ ↦ hk), hc2]
  have hsumk :
      (∑ p : Bool × Fin m, if P p.1 p.2 = true then k else 0) =
      (∑ p : Bool × Fin m, if P p.1 p.2 = true then 1 else 0) * k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp
  rw [hsumk]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  push_cast
  field_simp [hn0]

/-- Stage-`1` treatment rule for the Eq. (8) witness trial ($\pi_i = 1/2$). -/
def intvVerX (_b : Bool) (v : Fin 2) : Bool := decide (v.val = 1)

/-- Stage-`2` control potential outcome threshold ($r_i(0) = 1/4$, independent of stage `1`). -/
def intvVerYFalse (_b : Bool) (_v : Fin 2) : ℕ := 1

/-- Stage-`2` active potential outcome threshold ($r_i(1) = 3/4$, independent of stage `1`). -/
def intvVerYTrue (_b : Bool) (_v : Fin 2) : ℕ := 3

/-- Stage-`2` natural outcome threshold matching potential outcomes ($r_{i|0} = 1/4$,
$r_{i|1} = 3/4$). -/
def intvVerYNat (b : Bool) (v : Fin 2) : ℕ :=
  if intvVerX b v then intvVerYTrue b v else intvVerYFalse b v

/-- Non-degenerate consistent individual trial (`Short.tex:221, 251–264`, Eq. (8)) with
$0 < \pi_i = 1/2 < 1$, $r_{i|0} = r_i(0) = 1/4$, and $r_{i|1} = r_i(1) = 3/4$. -/
noncomputable def intvVersionUnconfoundedTrial :
    IndividualTrial (FiniteStageSpace 2 4) (FiniteStageSpace 2 4) (FiniteStageSpace 2 4) :=
  mkThresholdTrial 2 4 intvVerX intvVerYNat intvVerYFalse intvVerYTrue

/-- Intermediate-time isomorphism (`first`) for `intvVersionUnconfoundedTrial`. -/
noncomputable def intvVersionUnconfoundedIso :
    IntermediateIso intvVersionUnconfoundedTrial :=
  mkThresholdIso 2 4 intvVerX intvVerYNat intvVerYFalse intvVerYTrue

/-- 2-unit population study built from `intvVersionUnconfoundedTrial`. -/
noncomputable def intvVersionUnconfoundedStudy :
    PopulationStudy 2 (fun _ ↦ FiniteStageSpace 2 4) (fun _ ↦ FiniteStageSpace 2 4)
      (fun _ ↦ FiniteStageSpace 2 4) where
  unit _ := intvVersionUnconfoundedTrial
  obsTreat := ![false, true]
  obsOutcome := ![false, true]

/-- **Eq. (8) Witness and Refutation (`Short.tex:221, 251–264`)**:
`intvVersionUnconfoundedStudy` is consistent and satisfies the interventional stage-`1` condition
`IntermediateIso.IsInterventionalVersionUnconfounded` with $K = 0$ and $\tau = \psi = 1/2 \neq 0$,
whereas the ambient-space reading `IndividualTrial.IsVersionUnconfounded` is refuted because it
would force $r_{i|1} = r_{i|0}$ and $\psi = 0$. -/
theorem intvVersionUnconfounded_witness_and_counterexample :
    intvVersionUnconfoundedStudy.HasProbabilisticAssignment ∧
      intvVersionUnconfoundedStudy.IsConsistent ∧
      intvVersionUnconfoundedIso.IsInterventionalVersionUnconfounded ∧
      intvVersionUnconfoundedStudy.versionBias = 0 ∧
      intvVersionUnconfoundedStudy.nonCausalEstimand = 1 / 2 ∧
      intvVersionUnconfoundedStudy.causalEstimand = 1 / 2 ∧
      ¬ intvVersionUnconfoundedTrial.IsVersionUnconfounded ∧
      ¬ intvVersionUnconfoundedStudy.IsVersionUnconfounded := by
  have hpi : intvVersionUnconfoundedTrial.propensity = 1 / 2 := by
    rw [intvVersionUnconfoundedTrial, mkThresholdTrial_propensity]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, intvVerX]; norm_num
  have hr0 : intvVersionUnconfoundedTrial.natCondPrognosis false = 1 / 4 := by
    rw [intvVersionUnconfoundedTrial, mkThresholdTrial_natCondPrognosis _ _ _ _ false (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, intvVerX, intvVerYNat,
      intvVerYFalse, intvVerYTrue]
    norm_num
  have hr1 : intvVersionUnconfoundedTrial.natCondPrognosis true = 3 / 4 := by
    rw [intvVersionUnconfoundedTrial, mkThresholdTrial_natCondPrognosis _ _ _ _ true (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, intvVerX, intvVerYNat,
      intvVerYFalse, intvVerYTrue]
    norm_num
  have hir0 : intvVersionUnconfoundedTrial.intvPrognosis false = 1 / 4 := by
    rw [intvVersionUnconfoundedTrial, mkThresholdTrial_intvPrognosis_false _ _ _ _ (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, intvVerYFalse]; norm_num
  have hir1 : intvVersionUnconfoundedTrial.intvPrognosis true = 3 / 4 := by
    rw [intvVersionUnconfoundedTrial, mkThresholdTrial_intvPrognosis_true _ _ _ _ (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, intvVerYTrue]; norm_num
  have hprob : intvVersionUnconfoundedStudy.HasProbabilisticAssignment := by
    intro _; simp only [intvVersionUnconfoundedStudy, hpi]; norm_num
  have hcons_trial : intvVersionUnconfoundedTrial.IsConsistent := by
    rw [intvVersionUnconfoundedTrial.isConsistent_iff_prognosis_eq
      (by linarith) (by linarith)]
    intro x; cases x <;> [exact hr0.trans hir0.symm; exact hr1.trans hir1.symm]
  have hcons : intvVersionUnconfoundedStudy.IsConsistent := fun _ ↦ hcons_trial
  have hiso_unc : intvVersionUnconfoundedIso.IsInterventionalVersionUnconfounded := by
    have _ : @IsProbabilityMeasure (FiniteStageSpace 2 4) (stageTwoMeasurableSpace 2 4)
        (finiteStageProb 2 4) := isProbabilityMeasure_finiteStageProb 2 4
    rw [IntermediateIso.isInterventionalVersionUnconfounded_def]
    simp only [intvVersionUnconfoundedTrial, mkThresholdTrial, finiteThreeStageSpace,
      ThreeStageSpace.ofNested_m₁, ThreeStageSpace.ofNested_prob]
    refine ⟨?_, ?_⟩
    · have hae := condExp_const_threshold_ae_eq (m := 2) (n := 4) 1 (by decide)
      exact (indepFun_const_left (μ := finiteStageProb 2 4)
        ((1 : ℕ) / (4 : ℕ) : ℝ) intvVersionUnconfoundedIso.intvTreatFalse).congr
        hae Filter.EventuallyEq.rfl
    · have hae := condExp_const_threshold_ae_eq (m := 2) (n := 4) 3 (by decide)
      exact (indepFun_const_left (μ := finiteStageProb 2 4)
        ((3 : ℕ) / (4 : ℕ) : ℝ) intvVersionUnconfoundedIso.intvTreatTrue).congr
        hae Filter.EventuallyEq.rfl
  have hK : intvVersionUnconfoundedStudy.versionBias = 0 := by
    simp only [PopulationStudy.versionBias_def, IndividualTrial.versionBias_def,
      intvVersionUnconfoundedStudy, hr0, hr1, hir0, hir1]
    norm_num
  have hpsi : intvVersionUnconfoundedStudy.nonCausalEstimand = 1 / 2 := by
    simp only [PopulationStudy.nonCausalEstimand_def, intvVersionUnconfoundedStudy, hr0, hr1]
    norm_num
  have htau : intvVersionUnconfoundedStudy.causalEstimand = 1 / 2 := by
    simp only [PopulationStudy.causalEstimand_def, intvVersionUnconfoundedStudy, hir0, hir1]
    norm_num
  have hnot_trial : ¬ intvVersionUnconfoundedTrial.IsVersionUnconfounded := by
    intro hunc
    have heq := intvVersionUnconfoundedTrial.natCondPrognosis_true_eq_false_of_isVersionUnconfounded
      hunc (by linarith) (by linarith)
    linarith
  have hnot_study : ¬ intvVersionUnconfoundedStudy.IsVersionUnconfounded := by
    intro hunc
    exact hnot_trial (hunc 0)
  exact ⟨hprob, hcons, hiso_unc, hK, hpsi, htau, hnot_trial, hnot_study⟩

/-! ### 3. Section 4.1: Golf Application ("Does putting cause birdies?", Table 1) -/

/-- Contingency table data from Table 1 (`Short.tex:129–139`):
`p01 = 0.5%`, `p11 = 5%`, `p00 = 49.5%`, `p10 = 45%`. -/
noncomputable def golfData : ContingencyData where
  p01 := 1 / 200
  p11 := 1 / 20
  p00 := 99 / 200
  p10 := 9 / 20
  p01_nonneg := by norm_num
  p11_nonneg := by norm_num
  p00_nonneg := by norm_num
  p10_nonneg := by norm_num
  sum_eq_one := by norm_num

/-- Treatment variance bound $f = 0.125 = 1/8$ from Tjur's $50\%$ discrimination
(`Short.tex:433`). -/
noncomputable def golfF : ℝ := 1 / 8

/-- Outcome prognosis variance bound $g = 0.03 = 3/100$ from Tjur's $50\%$ discrimination
(`Short.tex:433`). -/
noncomputable def golfG : ℝ := 3 / 100

theorem golfData_treatProb : golfData.treatProb = 1 / 2 := by
  rw [ContingencyData.treatProb_def, golfData]; norm_num

theorem golfData_outcomeProb : golfData.outcomeProb = 11 / 200 := by
  rw [ContingencyData.outcomeProb_def, golfData]; norm_num

theorem golfData_treatedRisk : golfData.treatedRisk = 1 / 10 := by
  rw [ContingencyData.treatedRisk_def, golfData_treatProb, golfData]; norm_num

theorem golfData_controlRisk : golfData.controlRisk = 1 / 100 := by
  rw [ContingencyData.controlRisk_def, golfData_treatProb, golfData]; norm_num

theorem golfData_riskDiff : golfData.riskDiff = 9 / 100 := by
  rw [ContingencyData.riskDiff_def, golfData_treatedRisk, golfData_controlRisk]; norm_num

/-- Table 1 caption (`Short.tex:128`): relative risk $RR = 10$. -/
theorem golfData_relativeRisk : golfData.relativeRisk = 10 := by
  rw [ContingencyData.relativeRisk_def, golfData_treatedRisk, golfData_controlRisk]; norm_num

/-- Weights `![49/74, 25/74]` for `golfNegWitness`. -/
noncomputable def golfNegWeights : Fin 2 → ℝ := ![49 / 74, 25 / 74]

/-- Support points in `UnitCube3` for `golfNegWitness`. -/
noncomputable def golfNegPts : Fin 2 → UnitCube3 :=
  ![UnitCube3.mk (1 / 4) (1 / 300) (1 / 100) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    UnitCube3.mk (99 / 100) (99 / 100) (159 / 1100) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]

theorem golfNegWeights_nonneg : ∀ k : Fin 2, 0 ≤ golfNegWeights k := by
  intro k; fin_cases k <;> simp [golfNegWeights] <;> norm_num

theorem golfNegWeights_sum : ∑ k : Fin 2, golfNegWeights k = 1 := by
  norm_num [Fin.sum_univ_two, golfNegWeights]

/-- Two-point LP-feasible probability measure on `UnitCube3` achieving objective `-232 / 825`
(`≈ -0.2812`) for `golfData` at `(golfF, golfG) = (1/8, 3/100)`. -/
noncomputable def golfNegWitness : ProbabilityMeasure UnitCube3 :=
  ⟨discreteCubeMeasure golfNegWeights golfNegPts,
    isProbabilityMeasure_discreteCubeMeasure golfNegWeights_nonneg golfNegWeights_sum golfNegPts⟩

theorem golfNegWitness_feasible : IsBackgroundLPFeasible golfData golfF golfG golfNegWitness := by
  refine discreteCubeMeasure_feasible golfData golfF golfG
    golfNegWeights_nonneg golfNegWeights_sum golfNegPts ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [Fin.sum_univ_two, golfNegWeights, golfNegPts, golfData]
  · norm_num [Fin.sum_univ_two, golfNegWeights, golfNegPts, golfData]
  · norm_num [Fin.sum_univ_two, golfNegWeights, golfNegPts, golfData]
  · norm_num [Fin.sum_univ_two, golfNegWeights, golfNegPts, golfData]
  · rw [golfData_treatProb, golfF]
    norm_num [Fin.sum_univ_two, golfNegWeights, golfNegPts]
  · rw [golfData_outcomeProb, golfG]
    norm_num [Fin.sum_univ_two, golfNegWeights, golfNegPts, UnitCube3.cubePrognosis_def]

theorem lpObjective_golfNegWitness : lpObjective golfNegWitness = -(232 / 825) := by
  rw [golfNegWitness, discreteCubeMeasure_objective golfNegWeights_nonneg golfNegWeights_sum]
  norm_num [Fin.sum_univ_two, golfNegWeights, golfNegPts]

/-- **Counterexample 2 (`Short.tex:433`)**: `lpMinBound golfData golfF golfG ≤ -232 / 825`, hence
the paper's reported lower bound `0.05 ≤ ψ_min` is false on the open cube `UnitCube3`. -/
theorem lpMinBound_golf_le_neg : lpMinBound golfData golfF golfG ≤ -(232 / 825) :=
  lpObjective_golfNegWitness ▸ lpMinBound_le_lpObjective golfNegWitness_feasible

theorem not_five_hundredths_le_lpMinBound_golf :
    ¬ ((5 / 100 : ℝ) ≤ lpMinBound golfData golfF golfG) := by
  have h := lpMinBound_golf_le_neg
  linarith

/-- Dual lower bound `-3 / 10 ≤ lpMinBound golfData golfF golfG` (`-0.30 ≤ L`). -/
theorem neg_three_tenths_le_lpMinBound_golf :
    -(3 / 10 : ℝ) ≤ lpMinBound golfData golfF golfG := by
  refine le_lpMinBound ⟨golfNegWitness, golfNegWitness_feasible⟩ fun μ hμ ↦ ?_
  refine lpObjective_ge_of_four_corner_dual hμ (-(3 / 10)) (-(22 / 25)) (-(133 / 50)) 1 (9 / 5)
    (by norm_num) ?_ ?_ ?_ ?_
  · intro π _ _; rw [golfData_treatProb, golfData, golfF]; nlinarith [sq_nonneg (π - 23 / 90)]
  · intro π _ _; rw [golfData_treatProb, golfData, golfF]; nlinarith [sq_nonneg (π - 179 / 180)]
  · intro π _ _; rw [golfData_treatProb, golfData, golfF]; nlinarith [sq_nonneg (π - 8 / 15)]
  · intro π hπ0 hπ1; rw [golfData_treatProb, golfData, golfF]; nlinarith [sq_nonneg (π - 1)]

private noncomputable def golfUpperWeights : Fin 2 → ℝ := ![31 / 70, 39 / 70]

private noncomputable def golfUpperPts : Fin 2 → UnitCube3 :=
  ![UnitCube3.mk (11 / 100) (34259 / 2759000) (99 / 100) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    UnitCube3.mk (81 / 100) (1 / 1000) (1241 / 315900) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]

private theorem golfUpperWeights_nonneg : ∀ k : Fin 2, 0 ≤ golfUpperWeights k := by
  intro k; fin_cases k <;> simp [golfUpperWeights] <;> norm_num

private theorem golfUpperWeights_sum : ∑ k : Fin 2, golfUpperWeights k = 1 := by
  norm_num [Fin.sum_univ_two, golfUpperWeights]

private theorem golfUpperWitness_feasible :
    IsBackgroundLPFeasible golfData golfF golfG
      ⟨discreteCubeMeasure golfUpperWeights golfUpperPts,
        isProbabilityMeasure_discreteCubeMeasure golfUpperWeights_nonneg golfUpperWeights_sum
          golfUpperPts⟩ := by
  refine discreteCubeMeasure_feasible golfData golfF golfG
    golfUpperWeights_nonneg golfUpperWeights_sum golfUpperPts ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [Fin.sum_univ_two, golfUpperWeights, golfUpperPts, golfData]
  · norm_num [Fin.sum_univ_two, golfUpperWeights, golfUpperPts, golfData]
  · norm_num [Fin.sum_univ_two, golfUpperWeights, golfUpperPts, golfData]
  · norm_num [Fin.sum_univ_two, golfUpperWeights, golfUpperPts, golfData]
  · rw [golfData_treatProb, golfF]
    norm_num [Fin.sum_univ_two, golfUpperWeights, golfUpperPts]
  · rw [golfData_outcomeProb, golfG]
    norm_num [Fin.sum_univ_two, golfUpperWeights, golfUpperPts, UnitCube3.cubePrognosis_def]

/-- Primal upper witness (`Short.tex:433`): `43 / 100 ≤ lpMaxBound golfData golfF golfG`. -/
theorem forty_three_hundredths_le_lpMaxBound_golf :
    (43 / 100 : ℝ) ≤ lpMaxBound golfData golfF golfG := by
  have hle := lpObjective_le_lpMaxBound golfUpperWitness_feasible
  rw [discreteCubeMeasure_objective golfUpperWeights_nonneg golfUpperWeights_sum] at hle
  have hval : ∑ k : Fin 2, golfUpperWeights k * ((golfUpperPts k).r1 - (golfUpperPts k).r0) =
      3132751 / 7209000 := by
    norm_num [Fin.sum_univ_two, golfUpperWeights, golfUpperPts]
  linarith

/-- Dual upper bound (`Short.tex:433`): `lpMaxBound golfData golfF golfG ≤ 9 / 20` (`0.45`). -/
theorem lpMaxBound_golf_le_nine_twentieths :
    lpMaxBound golfData golfF golfG ≤ 9 / 20 := by
  refine lpMaxBound_le ⟨golfNegWitness, golfNegWitness_feasible⟩ fun μ hμ ↦ ?_
  refine lpObjective_le_of_four_corner_dual hμ (9 / 20) (-(97 / 100)) (-(51 / 50))
    (107 / 50) (38 / 25) (by norm_num) ?_ ?_ ?_ ?_
  · intro π _ _; rw [golfData_treatProb, golfData, golfF]; nlinarith [sq_nonneg (π - 249 / 304)]
  · intro π _ _; rw [golfData_treatProb, golfData, golfF]; nlinarith [sq_nonneg (π - 147 / 304)]
  · intro π _ _; rw [golfData_treatProb, golfData, golfF]; nlinarith [sq_nonneg (π - 35 / 304)]
  · intro π hπ0 hπ1; rw [golfData_treatProb, golfData, golfF]; nlinarith [sq_nonneg π]

/-- Golfer natural club selection rule (`v = 0` off-green chip, `v ∈ {1, 2}` on-green putt). -/
def golfX (_b : Bool) (v : Fin 3) : Bool := decide (v.val ≠ 0)

/-- Golfer birdie threshold under chipping (`v = 0` off-green: `1/4`, `v = 1` moderate: `1/4`,
`v = 2` close tap-in: `3/4`). -/
def golfYFalse (_b : Bool) (v : Fin 3) : ℕ :=
  if v.val = 0 then 1 else if v.val = 1 then 1 else 3

/-- Golfer birdie threshold under putting (`v = 0` off-green: `0`, `v ∈ {1, 2}` on-green: `3/4`). -/
def golfYTrue (_b : Bool) (v : Fin 3) : ℕ :=
  if v.val = 0 then 0 else 3

/-- Golfer natural birdie threshold matching `golfX` (`\delta_{i,1} = 0`). -/
def golfYNat (b : Bool) (v : Fin 3) : ℕ :=
  if golfX b v then golfYTrue b v else golfYFalse b v

/-- Golfer individual trial (`Short.tex:435–441`) with three ball-position versions (`v = 0`
off-green, `v = 1` moderate on-green, `v = 2` close tap-in): putting increases birdie chance on
moderate green positions ($3/4$ vs $1/4$) while chipping barely increases birdie off-green ($1/4$ vs
$0$). -/
noncomputable def golfTrial :
    IndividualTrial (FiniteStageSpace 3 4) (FiniteStageSpace 3 4) (FiniteStageSpace 3 4) :=
  mkThresholdTrial 3 4 golfX golfYNat golfYFalse golfYTrue

/-- Intermediate-time isomorphism (`first`) for `golfTrial` (`Short.tex:435`). -/
noncomputable def golfTrialIso : IntermediateIso golfTrial :=
  mkThresholdIso 3 4 golfX golfYNat golfYFalse golfYTrue

/-- Version-confounding verification for `golfTrial` (`Short.tex:438–441`):
expected gain asymmetry $r_{i|1} - r_i(1) > r_{i|0} - r_i(0)$, $\delta_{i,1} = 0$,
$r_{i|1} - E(Y_{i,1} \mid X_i = 0) > 0$, $r_{i|0} - E(Y_{i,0} \mid X_i = 1) < 0$, and
$K_i = \delta_{i,2} = 5/12 \ge 5/100$. -/
theorem golfTrial_version_confounding :
    golfTrial.propensity = 2 / 3 ∧
      golfTrial.intvPrognosis true - golfTrial.natCondPrognosis true <
        golfTrial.natCondPrognosis true - golfTrial.intvPrognosis true ∧
      golfTrial.natCondPrognosis false - golfTrial.intvPrognosis false <
        golfTrial.natCondPrognosis true - golfTrial.intvPrognosis true ∧
      golfTrialIso.inconsistencyBias = 0 ∧
      0 < golfTrial.natCondPrognosis true - golfTrialIso.condPotPrognosis true false ∧
      golfTrial.natCondPrognosis false - golfTrialIso.condPotPrognosis false true < 0 ∧
      golfTrialIso.versionEffectBias = 5 / 12 ∧
      golfTrial.versionBias = 5 / 12 ∧
      (5 / 100 : ℝ) ≤ golfTrial.versionBias := by
  have hpi : golfTrial.propensity = 2 / 3 := by
    rw [golfTrial, mkThresholdTrial_propensity]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, golfX]
    norm_num
  have hr0 : golfTrial.natCondPrognosis false = 1 / 4 := by
    rw [golfTrial, mkThresholdTrial_natCondPrognosis _ _ _ _ false (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, golfX, golfYNat, golfYFalse, golfYTrue]
    norm_num
  have hr1 : golfTrial.natCondPrognosis true = 3 / 4 := by
    rw [golfTrial, mkThresholdTrial_natCondPrognosis _ _ _ _ true (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, golfX, golfYNat, golfYFalse, golfYTrue]
    norm_num
  have hir0 : golfTrial.intvPrognosis false = 5 / 12 := by
    rw [golfTrial, mkThresholdTrial_intvPrognosis_false _ _ _ _ (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, golfYFalse]
    norm_num
  have hir1 : golfTrial.intvPrognosis true = 1 / 2 := by
    rw [golfTrial, mkThresholdTrial_intvPrognosis_true _ _ _ _ (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, golfYTrue]
    norm_num
  have hcf0 : golfTrialIso.condPotPrognosis false false = 1 / 4 := by
    dsimp only [golfTrialIso, golfTrial]
    rw [mkThresholdIso_condPotPrognosis_false _ _ _ _ false (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, golfX, golfYFalse]
    norm_num
  have hcf1 : golfTrialIso.condPotPrognosis false true = 1 / 2 := by
    dsimp only [golfTrialIso, golfTrial]
    rw [mkThresholdIso_condPotPrognosis_false _ _ _ _ true (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, golfX, golfYFalse]
    norm_num
  have hct0 : golfTrialIso.condPotPrognosis true false = 0 := by
    dsimp only [golfTrialIso, golfTrial]
    rw [mkThresholdIso_condPotPrognosis_true _ _ _ _ false (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, golfX, golfYTrue]
    norm_num
  have hct1 : golfTrialIso.condPotPrognosis true true = 3 / 4 := by
    dsimp only [golfTrialIso, golfTrial]
    rw [mkThresholdIso_condPotPrognosis_true _ _ _ _ true (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, golfX, golfYTrue]
    norm_num
  have hd1 : golfTrialIso.inconsistencyBias = 0 := by
    rw [IntermediateIso.inconsistencyBias_def, hpi, hr0, hr1, hcf0, hct1]; norm_num
  have hd2 : golfTrialIso.versionEffectBias = 5 / 12 := by
    rw [IntermediateIso.versionEffectBias_def, hpi, hr0, hr1, hcf1, hct0]; norm_num
  have hK : golfTrial.versionBias = 5 / 12 := by
    rw [IndividualTrial.versionBias_def, hr0, hr1, hir0, hir1]; norm_num
  refine ⟨hpi, ?_, ?_, hd1, ?_, ?_, hd2, hK, by linarith⟩
  · linarith
  · linarith
  · linarith
  · linarith

end Papers.arxiv_2512_21379

end
