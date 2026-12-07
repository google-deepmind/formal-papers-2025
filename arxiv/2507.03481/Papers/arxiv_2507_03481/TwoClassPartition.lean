module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AmirPouya Moeini, Albert Guillén i
   Fàbregas, "Class-Based Expurgation Attains Csiszár's Expurgated Source-Channel Exponent",
   arXiv:2507.03481 (v1), https://arxiv.org/abs/2507.03481. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03481.StrongDualityAndThreshold

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Two-Class Threshold Partition Attainment (`arXiv:2507.03481v3`)

Two-class cardinality-threshold achievability and attainment of Csiszár's second expurgated
JSCC exponent for Moeini and Guillén i Fàbregas,
*Class-Based Expurgation Attains Csiszár's Expurgated Source-Channel Exponent*
(`arXiv:2507.03481v3`, Sections III.C, VI.E):
* `lem_partition_linear_iff`, `eq_proof_partition_spurious_t_counterexample`
* `lem_partition_target`, `lem_partition` (Lemma `lem-partition`; see `PartitionCounterexample`
  for the zero-Bhattacharyya fixed-threshold counterexample)
* `cor_main`, `cor_main_fixed_two_class` (Corollary `cor-main`)
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2507_03481

/-! ### Two-Class Threshold Algebra and `eq-proof-partition` Repair -/

section ThresholdAlgebra

/-- Exact repaired threshold equivalence corresponding to `eq-proof-partition` in Section VI.E
(removing the spurious factor `t` on `sourceExpGallager lam₁ P_V` and handling both denominator
signs). -/
theorem lem_partition_linear_iff
    {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) (t : ℝ)
    (Q₁ Q₂ : PMF X) (lam₁ ρ₁ lam₂ ρ₂ R_i : ℝ) :
    (0 < (lam₂ - ρ₂) - (lam₁ - ρ₁) →
      ((exPrime W Q₂ ρ₂ + (lam₂ - ρ₂) * R_i - t * sourceExpGallager lam₂ P_V ≤
          exPrime W Q₁ ρ₁ + (lam₁ - ρ₁) * R_i - t * sourceExpGallager lam₁ P_V ↔
        R_i ≤ (exPrime W Q₁ ρ₁ - exPrime W Q₂ ρ₂ +
          t * (sourceExpGallager lam₂ P_V - sourceExpGallager lam₁ P_V)) /
          ((lam₂ - ρ₂) - (lam₁ - ρ₁))) ∧
      (exPrime W Q₁ ρ₁ + (lam₁ - ρ₁) * R_i - t * sourceExpGallager lam₁ P_V ≤
          exPrime W Q₂ ρ₂ + (lam₂ - ρ₂) * R_i - t * sourceExpGallager lam₂ P_V ↔
        (exPrime W Q₁ ρ₁ - exPrime W Q₂ ρ₂ +
          t * (sourceExpGallager lam₂ P_V - sourceExpGallager lam₁ P_V)) /
          ((lam₂ - ρ₂) - (lam₁ - ρ₁)) ≤ R_i))) ∧
    ((lam₂ - ρ₂) - (lam₁ - ρ₁) < 0 →
      ((exPrime W Q₂ ρ₂ + (lam₂ - ρ₂) * R_i - t * sourceExpGallager lam₂ P_V ≤
          exPrime W Q₁ ρ₁ + (lam₁ - ρ₁) * R_i - t * sourceExpGallager lam₁ P_V ↔
        (exPrime W Q₁ ρ₁ - exPrime W Q₂ ρ₂ +
          t * (sourceExpGallager lam₂ P_V - sourceExpGallager lam₁ P_V)) /
          ((lam₂ - ρ₂) - (lam₁ - ρ₁)) ≤ R_i) ∧
      (exPrime W Q₁ ρ₁ + (lam₁ - ρ₁) * R_i - t * sourceExpGallager lam₁ P_V ≤
          exPrime W Q₂ ρ₂ + (lam₂ - ρ₂) * R_i - t * sourceExpGallager lam₂ P_V ↔
        R_i ≤ (exPrime W Q₁ ρ₁ - exPrime W Q₂ ρ₂ +
          t * (sourceExpGallager lam₂ P_V - sourceExpGallager lam₁ P_V)) /
          ((lam₂ - ρ₂) - (lam₁ - ρ₁))))) := by
  refine ⟨fun hp ↦ ⟨⟨fun h ↦ (le_div_iff₀' hp).2 (by linarith),
      fun h ↦ by linarith [(le_div_iff₀' hp).1 h]⟩,
    ⟨fun h ↦ (div_le_iff₀' hp).2 (by linarith),
      fun h ↦ by linarith [(div_le_iff₀' hp).1 h]⟩⟩,
    fun hn ↦ ⟨⟨fun h ↦ (div_le_iff_of_neg' hn).2 (by linarith),
      fun h ↦ by linarith [(div_le_iff_of_neg' hn).1 h]⟩,
    ⟨fun h ↦ (le_div_iff_of_neg' hn).2 (by linarith),
      fun h ↦ by linarith [(le_div_iff_of_neg' hn).1 h]⟩⟩⟩

private lemma sourceExpGallager_uniform_bool (ρ : ℝ) (hρ : 0 ≤ ρ) :
    sourceExpGallager ρ (PMF.uniformFintype Bool) = ρ * Real.log 2 := by
  rw [sourceExpGallager_def, Fintype.sum_bool]
  have h1ρ : 0 < 1 + ρ := by linarith
  have hhalf : ∀ b : Bool, ((PMF.uniformFintype Bool) b).toReal = (2 : ℝ)⁻¹ := fun b ↦ by
    simp [PMF.uniformFintype_apply, ENNReal.toReal_inv]
  rw [hhalf true, hhalf false, ← two_mul,
    Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne',
    Real.log_rpow (by norm_num), Real.log_inv]
  field_simp; ring

/-- Counterexample showing that the literal rearrangement `eq-proof-partition` with the spurious
extra factor `t` multiplying `sourceExpGallager lam₁ P_V` can fail even when the class-assignment
inequality holds strictly with `0 < (lam₂ - ρ₂) - (lam₁ - ρ₁)` and `R_i ∈ [0, t log |V|]`. -/
theorem eq_proof_partition_spurious_t_counterexample :
    ∃ (t : ℝ) (P_V : PMF Bool) (W : DiscreteChannel Bool Bool)
      (Q₁ Q₂ : PMF Bool) (lam₁ ρ₁ lam₂ ρ₂ R_i : ℝ),
      0 < t ∧ 0 < lam₁ ∧ 1 ≤ ρ₁ ∧ 0 < lam₂ ∧ 1 ≤ ρ₂ ∧
      0 ≤ R_i ∧ R_i ≤ t * Real.log (Fintype.card Bool : ℝ) ∧
      0 < (lam₂ - ρ₂) - (lam₁ - ρ₁) ∧
      (exPrime W Q₂ ρ₂ + (lam₂ - ρ₂) * R_i - t * sourceExpGallager lam₂ P_V <
        exPrime W Q₁ ρ₁ + (lam₁ - ρ₁) * R_i - t * sourceExpGallager lam₁ P_V) ∧
      ¬ (R_i ≤ (exPrime W Q₁ ρ₁ - exPrime W Q₂ ρ₂ +
        t * (sourceExpGallager lam₂ P_V - t * sourceExpGallager lam₁ P_V)) /
        ((lam₂ - ρ₂) - (lam₁ - ρ₁))) := by
  let P_V : PMF Bool := PMF.uniformFintype Bool
  let W : DiscreteChannel Bool Bool :=
    InformationTheory.binarySymmetricChannel (1 / 5) (by norm_num) (by norm_num)
  let Q : PMF Bool := PMF.uniformFintype Bool
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2, P_V, W, Q, Q, 1, 1, 2, 1, Real.log 2, by norm_num, by norm_num, le_rfl,
    by norm_num, le_rfl, hlog.le, ?_, by norm_num, ?_, ?_⟩
  · simp only [Fintype.card_bool, Nat.cast_ofNat]; linarith
  · rw [sourceExpGallager_uniform_bool 1 (by norm_num),
      sourceExpGallager_uniform_bool 2 (by norm_num)]
    linarith
  · rw [sourceExpGallager_uniform_bool 1 (by norm_num),
      sourceExpGallager_uniform_bool 2 (by norm_num)]
    ring_nf; linarith

end ThresholdAlgebra

/-! ### Uniform Bhattacharyya Bounds and `ℓ¹`-Lipschitz Regularity -/

section PositiveBhattacharyya

private def bhattacharyyaDistMax {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun z : X × X ↦ bhattacharyyaDist W z.1 z.2)

private lemma bhattacharyyaDistMax_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) : 0 ≤ bhattacharyyaDistMax W := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact (bhattacharyyaDist_nonneg W x₀ x₀).trans
    (Finset.le_sup' (f := fun z : X × X ↦ bhattacharyyaDist W z.1 z.2) (mem_univ (x₀, x₀)))

private lemma exp_neg_bhattacharyyaDistMax_div_le {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] (W : DiscreteChannel X Y)
    (hZ : ∀ x x' : X, InformationTheory.bhattacharyyaCoeff W x x' ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ) (x x' : X) :
    Real.exp (-bhattacharyyaDistMax W / ρ) ≤
      (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) := by
  have hexp : Real.exp (-bhattacharyyaDistMax W / ρ) =
      (Real.exp (-bhattacharyyaDistMax W)) ^ (1 / ρ) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
  have hle : Real.exp (-bhattacharyyaDistMax W) ≤ InformationTheory.bhattacharyyaCoeff W x x' := by
    rw [← exp_neg_bhattacharyyaDist (hZ x x')]
    exact Real.exp_le_exp.2 (neg_le_neg (Finset.le_sup'
      (f := fun z : X × X ↦ bhattacharyyaDist W z.1 z.2) (mem_univ (x, x'))))
  exact hexp ▸ Real.rpow_le_rpow (Real.exp_pos _).le hle (by positivity)

private lemma sum_bhattacharyya_rpow_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (hZ : ∀ x x' : X, InformationTheory.bhattacharyyaCoeff W x x' ≠ 0)
    (Q' : PMF X) {ρ : ℝ} (hρ : 0 < ρ) (x : X) :
    Real.exp (-bhattacharyyaDistMax W / ρ) ≤
        ∑ x' : X, (Q' x').toReal * (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) ∧
      (∑ x' : X, (Q' x').toReal * (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ)) ≤ 1 :=
  ⟨by rw [show Real.exp (-bhattacharyyaDistMax W / ρ) =
          ∑ x' : X, (Q' x').toReal * Real.exp (-bhattacharyyaDistMax W / ρ) by
        rw [← Finset.sum_mul, Q'.sum_toReal_eq_one, one_mul]]
      exact Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_left
        (exp_neg_bhattacharyyaDistMax_div_le W hZ hρ x x') ENNReal.toReal_nonneg,
   by refine (Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_left
        (Real.rpow_le_one (InformationTheory.bhattacharyyaCoeff_nonneg W x x')
          (InformationTheory.bhattacharyyaCoeff_le_one W x x') (by positivity))
        ENNReal.toReal_nonneg).trans_eq ?_
      simp [Q'.sum_toReal_eq_one]⟩

private lemma exPrimeAux_eq_and_le_max {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y)
    (hZ : ∀ x x' : X, InformationTheory.bhattacharyyaCoeff W x x' ≠ 0)
    (Q Q' : PMF X) {ρ : ℝ} (hρ : 0 < ρ) :
    exPrimeAux W Q Q' ρ = ((-ρ * ∑ x : X, (Q x).toReal * Real.log (∑ x' : X, (Q' x').toReal *
          (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ)) : ℝ) : EReal) ∧
      ∀ x : X, 0 ≤ -ρ * Real.log (∑ x' : X, (Q' x').toReal *
        (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ)) ∧
        -ρ * Real.log (∑ x' : X, (Q' x').toReal *
          (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ)) ≤ bhattacharyyaDistMax W := by
  refine ⟨exPrimeAux_of_pos W Q Q' ρ fun x _ ↦
      lt_of_lt_of_le (Real.exp_pos _) (sum_bhattacharyya_rpow_bounds W hZ Q' hρ x).1,
    fun x ↦ ?_⟩
  obtain ⟨hlb, hub⟩ := sum_bhattacharyya_rpow_bounds W hZ Q' hρ x
  have hS_pos := lt_of_lt_of_le (Real.exp_pos _) hlb
  refine ⟨mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hρ.le) (Real.log_nonpos hS_pos.le hub), ?_⟩
  have hlog_ge : -bhattacharyyaDistMax W / ρ ≤ Real.log (∑ x' : X, (Q' x').toReal *
      (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ)) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlb
  exact (mul_le_mul_of_nonpos_left hlog_ge (neg_nonpos.2 hρ.le)).trans_eq (by field_simp)

private lemma exPrime_le_bhattacharyyaDistMax {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (hZ : ∀ x x' : X, InformationTheory.bhattacharyyaCoeff W x x' ≠ 0)
    (Q : PMF X) (ρ : ℝ) : exPrime W Q ρ ≤ bhattacharyyaDistMax W := by
  by_cases hρ : ρ ≤ 0
  · rw [exPrime_def, ite_eq_left hρ]; exact bhattacharyyaDistMax_nonneg W
  · push Not at hρ
    obtain ⟨heq, hpt⟩ := exPrimeAux_eq_and_le_max W hZ Q Q hρ
    have hle := coe_exPrime_le_exPrimeAux W Q Q hρ
    rw [heq, EReal.coe_le_coe_iff] at hle
    calc exPrime W Q ρ ≤ -ρ * ∑ x : X, (Q x).toReal * Real.log (∑ x' : X, (Q x').toReal *
            (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ)) := hle
      _ = ∑ x : X, (Q x).toReal * (-ρ * Real.log (∑ x' : X, (Q x').toReal *
            (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ))) := by
          rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ x : X, (Q x).toReal * bhattacharyyaDistMax W :=
          sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt x).2 ENNReal.toReal_nonneg
      _ = bhattacharyyaDistMax W := by rw [← Finset.sum_mul, Q.sum_toReal_eq_one, one_mul]

private lemma exPrime_abs_sub_le_l1 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (hZ : ∀ x x' : X, InformationTheory.bhattacharyyaCoeff W x x' ≠ 0)
    (Q₁ Q₂ : PMF X) (ρ : ℝ) :
    |exPrime W Q₁ ρ - exPrime W Q₂ ρ| ≤
      bhattacharyyaDistMax W * InformationTheory.pmfL1Dist Q₁ Q₂ := by
  by_cases hρ : ρ ≤ 0
  · rw [exPrime_def, ite_eq_left hρ, exPrime_def, ite_eq_left hρ, sub_self, abs_zero]
    exact mul_nonneg (bhattacharyyaDistMax_nonneg W) (InformationTheory.pmfL1Dist_nonneg Q₁ Q₂)
  · push Not at hρ
    have hdir : ∀ P₁ P₂ : PMF X, exPrime W P₁ ρ - exPrime W P₂ ρ ≤
        bhattacharyyaDistMax W * InformationTheory.pmfL1Dist P₁ P₂ := fun P₁ P₂ ↦ by
      suffices h : ((exPrime W P₁ ρ - bhattacharyyaDistMax W *
          InformationTheory.pmfL1Dist P₁ P₂ : ℝ) : EReal) ≤ ((exPrime W P₂ ρ : ℝ) : EReal) by
        linarith [EReal.coe_le_coe_iff.1 h]
      rw [coe_exPrime_eq_iInf W P₂ hρ]
      refine le_iInf fun Q' ↦ ?_
      obtain ⟨heq₁, hpt⟩ := exPrimeAux_eq_and_le_max W hZ P₁ Q' hρ
      obtain ⟨heq₂, _⟩ := exPrimeAux_eq_and_le_max W hZ P₂ Q' hρ
      have h1 := coe_exPrime_le_exPrimeAux W P₁ Q' hρ
      rw [heq₁, EReal.coe_le_coe_iff] at h1
      rw [heq₂, EReal.coe_le_coe_iff]
      let f : X → ℝ := fun x ↦ -ρ * Real.log (∑ x' : X, (Q' x').toReal *
        (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ))
      have hdiff : (-ρ * ∑ x : X, (P₁ x).toReal * Real.log (∑ x' : X, (Q' x').toReal *
            (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ))) -
          (-ρ * ∑ x : X, (P₂ x).toReal * Real.log (∑ x' : X, (Q' x').toReal *
            (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ))) =
          ∑ x : X, ((P₁ x).toReal - (P₂ x).toReal) * f x := by
        dsimp only [f]; rw [← mul_sub, ← sum_sub_distrib, Finset.mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
      have hbound : ∑ x : X, ((P₁ x).toReal - (P₂ x).toReal) * f x ≤
          bhattacharyyaDistMax W * InformationTheory.pmfL1Dist P₁ P₂ := by
        rw [InformationTheory.pmfL1Dist_def, Finset.mul_sum]
        refine sum_le_sum fun x _ ↦ ?_
        have hfx : |f x| ≤ bhattacharyyaDistMax W :=
          abs_le.2 ⟨by linarith [(hpt x).1, bhattacharyyaDistMax_nonneg W], (hpt x).2⟩
        calc ((P₁ x).toReal - (P₂ x).toReal) * f x
            ≤ |(P₁ x).toReal - (P₂ x).toReal| * |f x| := (le_abs_self _).trans_eq (abs_mul _ _)
          _ ≤ bhattacharyyaDistMax W * |(P₁ x).toReal - (P₂ x).toReal| :=
              (mul_le_mul_of_nonneg_left hfx (abs_nonneg _)).trans_eq (mul_comm _ _)
      linarith
    exact abs_sub_le_iff.2 ⟨hdir Q₁ Q₂,
      by rw [InformationTheory.pmfL1Dist_comm]; exact hdir Q₂ Q₁⟩

private lemma exPrimeGlobal_le_bhattacharyyaDistMax {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] (W : DiscreteChannel X Y)
    (hZ : ∀ x x' : X, InformationTheory.bhattacharyyaCoeff W x x' ≠ 0) (ρ : ℝ) :
    exPrimeGlobal W ρ ≤ bhattacharyyaDistMax W :=
  exPrimeGlobal_def W ρ ▸ csSup_le ⟨_, PMF.uniformFintype X, rfl⟩ fun _ ⟨Q, hQ⟩ ↦
    hQ ▸ exPrime_le_bhattacharyyaDistMax W hZ Q ρ

private lemma concaveHullIciOne_le_bhattacharyyaDistMax {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] (W : DiscreteChannel X Y) {g : ℝ → ℝ}
    (hg : ∀ ρ ≥ 1, g ρ ≤ bhattacharyyaDistMax W) (lam : ℝ) :
    concaveHullIciOne g lam ≤ (bhattacharyyaDistMax W : EReal) := by
  rw [concaveHullIciOne_def]
  refine iSup_le fun ⟨⟨r, w, ρ⟩, hw, hsw, hρ, _⟩ ↦ EReal.coe_le_coe_iff.2 ?_
  calc ∑ k : Fin r, w k * g (ρ k)
      ≤ ∑ k : Fin r, w k * bhattacharyyaDistMax W :=
        sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hg (ρ k) (hρ k)) (hw k)
    _ = bhattacharyyaDistMax W := by rw [← Finset.sum_mul, hsw, one_mul]

end PositiveBhattacharyya

/-! ### Two-Class Threshold Partition Achievability (`lem-partition`) -/

section TwoClassPartition

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma exPrimeFamily_eq_exPrime_fin2 {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (Q : Fin 2 → PMF X) (ρ : ℝ) :
    ∃ c : Fin 2, exPrimeFamily W Q ρ = exPrime W (Q c) ρ := by
  classical
  let s := (univ : Finset (Fin 2)).image (fun c : Fin 2 ↦ exPrime W (Q c) ρ)
  obtain ⟨c, _, hc⟩ := mem_image.1 (s.max'_mem ((univ_nonempty_iff.2 ⟨0⟩).image _))
  exact ⟨c, by rw [exPrimeFamily_def, dite_eq_left (by decide : 0 < 2)]; exact hc.symm⟩

private lemma exists_pair_empTypes_approx {X : Type*} [Fintype X]
    (Q : Fin 2 → PMF X) (σ : Equiv.Perm (Fin 2)) {n : ℕ → ℕ}
    (hn : ∀ r, 0 < n r) (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop) :
    ∃ Q_r : ℕ → Fin 2 → PMF X, (∀ r c, Q_r r c ∈ empTypes X (n r)) ∧
      (∀ r c, (Q_r r c).support ⊆ (Q (σ c)).support) ∧
      (∀ c x, Filter.Tendsto (fun r ↦ (Q_r r c x).toReal) Filter.atTop
        (nhds (Q (σ c) x).toReal)) := by
  obtain ⟨Q₀, h0m, h0s, _, h0t⟩ := exists_empTypes_seq_approx (Q (σ 0)) hn hn_top
  obtain ⟨Q₁, h1m, h1s, _, h1t⟩ := exists_empTypes_seq_approx (Q (σ 1)) hn hn_top
  let Q_r : ℕ → Fin 2 → PMF X := fun r c ↦ if c = 0 then Q₀ r else Q₁ r
  exact ⟨Q_r, fun r c ↦ by rcases fin2_cases c with rfl | rfl <;> simp [Q_r, h0m, h1m],
    fun r c ↦ by rcases fin2_cases c with rfl | rfl <;> simp [Q_r, h0s, h1s],
    fun c x ↦ by rcases fin2_cases c with rfl | rfl <;> simp [Q_r, h0t, h1t]⟩

private lemma two_class_threshold_single_dist_given
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t)
    (Q : Fin 2 → PMF X) (c_best : Fin 2) {lam : ℝ} (hlam : 1 ≤ lam)
    {k n : ℕ → ℕ} (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hrate : Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t))
    {Q_r : ℕ → Fin 2 → PMF X} (hQ_mem : ∀ r c, Q_r r c ∈ empTypes X (n r))
    (hQ0_supp : ∀ r, (Q_r r 0).support ⊆ (Q c_best).support)
    (hQ0_tend : ∀ x, Filter.Tendsto (fun r ↦ (Q_r r 0 x).toReal) Filter.atTop
      (nhds (Q c_best x).toReal)) :
    let R₀ : ℝ := t * Real.log (Fintype.card V : ℝ) + 1
    ∃ C : ∀ r, JSCCCode V X Y (k r) (n r),
      (∀ r v, (C r).encoder v ∈
        typeClassFin (hn r) (Q_r r ((thresholdPartition V (k r) (n r) (hk r) R₀).assign
          (empType (hk r) v)))) ∧
      ∀ E' : ℝ, E' < exPrime W (Q c_best) lam - t * sourceExpGallager lam P_V →
        ∀ᶠ r in Filter.atTop, jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E') := by
  classical
  intro R₀
  have hperm : twoClassThresholdPerm W (Q c_best) (Q c_best) lam lam = Equiv.refl (Fin 2) := by
    rw [twoClassThresholdPerm_def]
    exact ite_eq_right (by rintro (h | h); exacts [lt_irrefl lam h.1, lt_irrefl _ h.2])
  obtain ⟨C_step, hC_supp, hC_bound⟩ := two_class_threshold_step P_V W ht (Q c_best) (Q c_best)
    hlam le_rfl le_rfl (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1) (by ring) hk hn hn_top
    hrate (Q_r := fun r _ ↦ Q_r r 0) (fun r _ ↦ hQ_mem r 0)
    (fun r c ↦ by rw [hperm]; rcases fin2_cases c with rfl | rfl <;> exact hQ0_supp r)
    (fun c x ↦ by rw [hperm]; rcases fin2_cases c with rfl | rfl <;> exact hQ0_tend x)
  have hev_all0 : ∀ᶠ r in atTop, ∀ P : PMF V,
      (thresholdPartition V (k r) (n r) (hk r) R₀).assign P = 0 := by
    filter_upwards [(hrate.mul_const (Real.log (Fintype.card V : ℝ))).eventually
      (gt_mem_nhds (by change t * Real.log (Fintype.card V : ℝ) < R₀; dsimp only [R₀]; linarith))]
      with r hr P
    rw [thresholdPartition_assign_zero_iff]
    have hn_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.2 (hn r)
    have hk_le : (k r : ℝ) * Real.log (Fintype.card V : ℝ) ≤ (n r : ℝ) * R₀ := by
      have hmul := mul_le_mul_of_nonneg_left hr.le hn_pos.le
      rwa [show (n r : ℝ) * ((k r : ℝ) / (n r : ℝ) * Real.log (Fintype.card V : ℝ)) =
        (k r : ℝ) * Real.log (Fintype.card V : ℝ) by field_simp] at hmul
    exact (card_typeClassFin_le_exp (hk r) P).trans (Real.exp_le_exp.2
      ((mul_le_mul_of_nonneg_left (pmfShannonEntropyReal_le_log_card P)
        (Nat.cast_nonneg (k r))).trans hk_le))
  let C : ∀ r, JSCCCode V X Y (k r) (n r) := fun r ↦
    if h : ∀ P : PMF V, (thresholdPartition V (k r) (n r) (hk r) R₀).assign P = 0 then C_step r
    else ⟨fun v ↦ ((typeClassFin_nonempty_iff (hn r)
        (Q_r r ((thresholdPartition V (k r) (n r) (hk r) R₀).assign (empType (hk r) v)))).2
        (hQ_mem r _)).choose, fun _ _ ↦ P_V.support_nonempty.choose⟩
  refine ⟨C, fun r v ↦ ?_, fun E' hE' ↦ ?_⟩
  · dsimp only [C]; split_ifs with h0
    · have hc := hC_supp r v; rwa [h0 (empType (hk r) v)]
    · exact ((typeClassFin_nonempty_iff (hn r)
        (Q_r r ((thresholdPartition V (k r) (n r) (hk r) R₀).assign (empType (hk r) v)))).2
        (hQ_mem r _)).choose_spec
  · filter_upwards [hev_all0, hC_bound E' (by linarith)] with r hr hb
    dsimp only [C]; rwa [dite_eq_left hr]

private lemma two_class_single_dist_pack
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t)
    (Q : Fin 2 → PMF X) (c_best : Fin 2) {lam : ℝ} (hlam : 1 ≤ lam)
    (k n : ℕ → ℕ) (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hrate : Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t)) :
    let R₀ : ℝ := t * Real.log (Fintype.card V : ℝ) + 1
    let σ : Equiv.Perm (Fin 2) := if c_best = 0 then Equiv.refl (Fin 2) else Equiv.swap 0 1
    ∃ (Q_r : ℕ → Fin 2 → PMF X) (C : ∀ r, JSCCCode V X Y (k r) (n r)),
      (∀ r c, Q_r r c ∈ empTypes X (n r)) ∧
      (∀ r c, (Q_r r c).support ⊆ (Q (σ c)).support) ∧
      (∀ c x, Filter.Tendsto (fun r ↦ (Q_r r c x).toReal) Filter.atTop
        (nhds (Q (σ c) x).toReal)) ∧
      (∀ r v, (C r).encoder v ∈
        typeClassFin (hn r) (Q_r r ((thresholdPartition V (k r) (n r) (hk r) R₀).assign
          (empType (hk r) v)))) ∧
      ∀ E' : ℝ, E' < exPrime W (Q c_best) lam - t * sourceExpGallager lam P_V →
        ∀ᶠ r in Filter.atTop, jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E') := by
  intro R₀ σ
  have hσ0 : σ 0 = c_best := by rcases fin2_cases c_best with rfl | rfl <;> simp [σ]
  obtain ⟨Q_r, hQ_mem, hQ_supp, hQ_tend⟩ := exists_pair_empTypes_approx Q σ hn hn_top
  obtain ⟨C, hC_supp, hC_bound⟩ := two_class_threshold_single_dist_given P_V W ht Q c_best hlam
    hk hn hn_top hrate hQ_mem (fun r ↦ by simpa [hσ0] using hQ_supp r 0)
    (fun x ↦ by simpa [hσ0] using hQ_tend 0 x)
  exact ⟨Q_r, C, hQ_mem, hQ_supp, hQ_tend, hC_supp, hC_bound⟩

private lemma two_class_threshold_distinct_dist
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t)
    (Q : Fin 2 → PMF X) {c₀ c₁ : Fin 2} (hc_ne : c₀ ≠ c₁)
    {ρ₀ ρ₁ lam θ : ℝ} (h1ρ₀ : 1 ≤ ρ₀) (hρ₀l : ρ₀ ≤ lam) (hlρ₁ : lam ≤ ρ₁)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hcomb : (1 - θ) * ρ₀ + θ * ρ₁ = lam)
    {k n : ℕ → ℕ} (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hrate : Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t)) :
    let R₀ : ℝ := twoClassThresholdRate V W t (Q c₀) (Q c₁) ρ₀ ρ₁
    let τ : Equiv.Perm (Fin 2) := if c₀ = 0 then Equiv.refl (Fin 2) else Equiv.swap 0 1
    let σ : Equiv.Perm (Fin 2) := τ * twoClassThresholdPerm W (Q c₀) (Q c₁) ρ₀ ρ₁
    ∃ (Q_r : ℕ → Fin 2 → PMF X) (C : ∀ r, JSCCCode V X Y (k r) (n r)),
      (∀ r c, Q_r r c ∈ empTypes X (n r)) ∧
      (∀ r c, (Q_r r c).support ⊆ (Q (σ c)).support) ∧
      (∀ c x, Filter.Tendsto (fun r ↦ (Q_r r c x).toReal) Filter.atTop
        (nhds (Q (σ c) x).toReal)) ∧
      (∀ r v, (C r).encoder v ∈
        typeClassFin (hn r) (Q_r r ((thresholdPartition V (k r) (n r) (hk r) R₀).assign
          (empType (hk r) v)))) ∧
      ∀ E' : ℝ, E' < (1 - θ) * exPrime W (Q c₀) ρ₀ + θ * exPrime W (Q c₁) ρ₁ -
          t * sourceExpGallager lam P_V →
        ∀ᶠ r in Filter.atTop, jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E') := by
  intro R₀ τ σ
  have hτ0 : τ 0 = c₀ := by dsimp only [τ]; fin_cases c₀ <;> rfl
  have hτ1 : τ 1 = c₁ := by dsimp only [τ]; fin_cases c₀ <;> fin_cases c₁ <;> simp_all
  have hQ_eq : ∀ c : Fin 2, Q (σ c) = (fun i : Fin 2 ↦ if i = 0 then Q c₀ else Q c₁)
      (twoClassThresholdPerm W (Q c₀) (Q c₁) ρ₀ ρ₁ c) := fun c ↦ by
    dsimp only [σ]; rw [Equiv.Perm.mul_apply]
    rcases fin2_cases (twoClassThresholdPerm W (Q c₀) (Q c₁) ρ₀ ρ₁ c) with h0 | h1
    · rw [h0, hτ0]; rfl
    · rw [h1, hτ1]; rfl
  obtain ⟨Q_r, hQ_mem, hQ_supp, hQ_tend⟩ := exists_pair_empTypes_approx Q σ hn hn_top
  obtain ⟨C, hC_supp, hC_bound⟩ := two_class_threshold_step P_V W ht (Q c₀) (Q c₁)
    h1ρ₀ hρ₀l hlρ₁ hθ hcomb hk hn hn_top hrate hQ_mem
    (fun r c ↦ (hQ_supp r c).trans_eq (congrArg PMF.support (hQ_eq c)))
    (fun c x ↦ by simpa only [hQ_eq c] using hQ_tend c x)
  exact ⟨Q_r, C, hQ_mem, hQ_supp, hQ_tend, hC_supp, hC_bound⟩

private lemma ereal_lt_sub_iff_add_lt {a b : ℝ} {x : EReal} :
    (a : EReal) < x - (b : EReal) ↔ ((a + b : ℝ) : EReal) < x := by
  induction x with
  | bot => simp
  | top => simp only [EReal.top_sub_coe, EReal.coe_lt_top]
  | coe r =>
      rw [← EReal.coe_sub, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
      exact lt_sub_iff_add_lt

private lemma coe_le_of_forall_pos_sub_le {A : ℝ} {Y : EReal}
    (h : ∀ ε : ℝ, 0 < ε → ((A - ε : ℝ) : EReal) ≤ Y) : (A : EReal) ≤ Y := by
  induction Y with
  | bot => exact False.elim ((EReal.bot_lt_coe (A - 1)).not_ge (h 1 zero_lt_one))
  | top => exact le_top
  | coe y =>
    exact EReal.coe_le_coe_iff.2 (le_of_forall_pos_le_add fun ε hε ↦ by
      linarith [EReal.coe_le_coe_iff.1 (h ε hε)])

private lemma exPrimeFamily_continuousOn_Ici_one {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (Q : Fin 2 → PMF X) :
    ContinuousOn (exPrimeFamily W Q) (Set.Ici (1 : ℝ)) := by
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  let L : ℝ := Real.log (Fintype.card X : ℝ) + 1
  have hlogX : 0 ≤ Real.log (Fintype.card X : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hpos
    · simp [h0]
    · exact Real.log_nonneg (Nat.one_le_cast.2 hpos)
  have hL_pos : 0 < L := by linarith
  refine ⟨ε / L, div_pos hε hL_pos, fun y hy hdist ↦ ?_⟩
  have hlip := exPrimeFamily_lipschitz_Ioi W Q
    (lt_of_lt_of_le zero_lt_one (Set.mem_Ici.1 hx))
    (lt_of_lt_of_le zero_lt_one (Set.mem_Ici.1 hy))
  rw [Real.dist_eq] at hdist ⊢
  calc |exPrimeFamily W Q y - exPrimeFamily W Q x|
      ≤ Real.log (Fintype.card X : ℝ) * |y - x| := hlip
    _ ≤ L * |y - x| := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (abs_nonneg _)
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL_pos
    _ = ε := mul_div_cancel₀ ε hL_pos.ne'

private lemma uniformOnSupport_props {V : Type*} [Fintype V] (P_V : PMF V) :
    ∃ Q_u : PMF V, Q_u.support ⊆ P_V.support ∧
      pmfShannonEntropyReal Q_u = Real.log (P_V.support.ncard : ℝ) := by
  classical
  let S := P_V.support.toFinset
  have hS_ne : S.Nonempty := let ⟨v₀, hv₀⟩ := P_V.support_nonempty; ⟨v₀, Set.mem_toFinset.2 hv₀⟩
  let Q_u : PMF V := PMF.ofFintype (fun v ↦ if v ∈ S then ((S.card : ℝ≥0∞))⁻¹ else 0) (by
    rw [← Finset.sum_filter, show univ.filter (fun v : V ↦ v ∈ S) = S by ext; simp,
      Finset.sum_const, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS_ne.card_pos.ne') (ENNReal.natCast_ne_top _)])
  refine ⟨Q_u, fun v hv ↦ by
    rw [PMF.mem_support_iff] at hv ⊢; intro hp0; apply hv
    have hvS : v ∉ S := by simpa [S] using hp0
    simp [Q_u, hvS], ?_⟩
  rw [pmfShannonEntropyReal_def,
    (Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ by simp [Q_u, hv]).symm]
  have hterm : ∀ v ∈ S, Real.negMulLog (Q_u v).toReal = Real.log (S.card : ℝ) / (S.card : ℝ) :=
    fun v hv ↦ by
      rw [show (Q_u v).toReal = (S.card : ℝ)⁻¹ by simp [Q_u, hv, ENNReal.toReal_inv],
        Real.negMulLog, Real.log_inv]; ring
  rw [sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; dsimp only [S]
  rw [← Set.ncard_eq_toFinset_card' P_V.support]
  have : (P_V.support.ncard : ℝ) ≠ 0 := by
    rw [Set.ncard_eq_toFinset_card' P_V.support]; exact Nat.cast_ne_zero.mpr hS_ne.card_pos.ne'
  field_simp

/-- Unconditional target-wise two-class threshold achievability (`lem-partition` without bounded
Bhattacharyya overlap): for every `E' < dualPartitionExp P_V W t Q` (`= primalPartitionExp`),
there exist `R₀ > 0` and `σ : Equiv.Perm (Fin 2)` achieving `E'` via `thresholdPartition`. -/
theorem lem_partition_target
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t)
    (Q : Fin 2 → PMF X) {E' : ℝ} (hE' : (E' : EReal) < dualPartitionExp P_V W t Q) :
    ∃ (R₀ : ℝ) (σ : Equiv.Perm (Fin 2)), 0 < R₀ ∧
      ∀ (k n : ℕ → ℕ) (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r),
        Filter.Tendsto n Filter.atTop Filter.atTop →
        Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t) →
        ∃ (Q_r : ℕ → Fin 2 → PMF X) (C : ∀ r, JSCCCode V X Y (k r) (n r)),
          (∀ r c, Q_r r c ∈ empTypes X (n r)) ∧
          (∀ r c, (Q_r r c).support ⊆ (Q (σ c)).support) ∧
          (∀ c x, Filter.Tendsto (fun r ↦ (Q_r r c x).toReal) Filter.atTop
            (nhds (Q (σ c) x).toReal)) ∧
          (∀ r v, (C r).encoder v ∈
            typeClassFin (hn r) (Q_r r ((thresholdPartition V (k r) (n r) (hk r) R₀).assign
              (empType (hk r) v)))) ∧
          ∀ᶠ r in Filter.atTop,
            jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E') := by
  rw [dualPartitionExp_def, lt_iSup_iff] at hE'
  obtain ⟨⟨lam, hlam⟩, hE'_lam⟩ := hE'
  rw [exPrimeOverline_eq_concaveHullIciOne W Q hlam, ereal_lt_sub_iff_add_lt,
    concaveHullIciOne_eq_iSup_two_point (exPrimeFamily W Q) hlam, lt_iSup_iff] at hE'_lam
  obtain ⟨⟨⟨⟨ρ₀, ρ₁⟩, θ⟩, h1ρ₀, hρ₀l, hlρ₁, hθ, hcomb⟩, hval⟩ := hE'_lam
  rw [EReal.coe_lt_coe_iff] at hval; dsimp only at hval
  obtain ⟨c₀, hc₀⟩ := exPrimeFamily_eq_exPrime_fin2 W Q ρ₀
  obtain ⟨c₁, hc₁⟩ := exPrimeFamily_eq_exPrime_fin2 W Q ρ₁
  have hlt_exp : E' < (1 - θ) * exPrime W (Q c₀) ρ₀ + θ * exPrime W (Q c₁) ρ₁ -
      t * sourceExpGallager lam P_V := by rw [hc₀, hc₁] at hval; linarith
  have hlogV : 0 ≤ Real.log (Fintype.card V : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
  by_cases hc_eq : c₀ = c₁
  · subst hc_eq
    have hconc := (concaveOn_exPrime W (Q c₀)).2
      (Set.mem_Ioi.2 (by linarith [h1ρ₀] : 0 < ρ₀))
      (Set.mem_Ioi.2 (by linarith [h1ρ₀, hρ₀l, hlρ₁] : 0 < ρ₁))
      (sub_nonneg.2 hθ.2) hθ.1 (by ring)
    simp only [smul_eq_mul, hcomb] at hconc
    refine ⟨t * Real.log (Fintype.card V : ℝ) + 1,
      if c₀ = 0 then Equiv.refl (Fin 2) else Equiv.swap 0 1, by nlinarith,
      fun k n hk hn hn_top hrate ↦ ?_⟩
    obtain ⟨Q_r, C, h1, h2, h3, h4, h5⟩ :=
      two_class_single_dist_pack P_V W ht Q c₀ hlam k n hk hn hn_top hrate
    exact ⟨Q_r, C, h1, h2, h3, h4, h5 E' (by linarith)⟩
  · by_cases hρ_eq : ρ₀ = ρ₁
    · have hρ0_lam : ρ₀ = lam := le_antisymm hρ₀l (hρ_eq ▸ hlρ₁)
      have hρ1_lam : ρ₁ = lam := hρ_eq.symm.trans hρ0_lam
      rw [hρ0_lam, hρ1_lam] at hlt_exp
      let c_best : Fin 2 := if exPrime W (Q c₀) lam ≤ exPrime W (Q c₁) lam then c₁ else c₀
      have hmax : (1 - θ) * exPrime W (Q c₀) lam + θ * exPrime W (Q c₁) lam ≤
          exPrime W (Q c_best) lam := by dsimp only [c_best]; split_ifs <;> nlinarith [hθ.1, hθ.2]
      refine ⟨t * Real.log (Fintype.card V : ℝ) + 1,
        if c_best = 0 then Equiv.refl (Fin 2) else Equiv.swap 0 1, by nlinarith,
        fun k n hk hn hn_top hrate ↦ ?_⟩
      obtain ⟨Q_r, C, h1, h2, h3, h4, h5⟩ :=
        two_class_single_dist_pack P_V W ht Q c_best hlam k n hk hn hn_top hrate
      exact ⟨Q_r, C, h1, h2, h3, h4, h5 E' (by linarith)⟩
    · let τ : Equiv.Perm (Fin 2) := if c₀ = 0 then Equiv.refl (Fin 2) else Equiv.swap 0 1
      refine ⟨twoClassThresholdRate V W t (Q c₀) (Q c₁) ρ₀ ρ₁,
        τ * twoClassThresholdPerm W (Q c₀) (Q c₁) ρ₀ ρ₁,
        twoClassThresholdRate_pos V W ht (Q c₀) (Q c₁) ρ₀ ρ₁,
        fun k n hk hn hn_top hrate ↦ ?_⟩
      obtain ⟨Q_r, C, h1, h2, h3, h4, h5⟩ := two_class_threshold_distinct_dist P_V W ht Q hc_eq
        h1ρ₀ hρ₀l hlρ₁ hθ hcomb hk hn hn_top hrate
      exact ⟨Q_r, C, h1, h2, h3, h4, h5 E' hlt_exp⟩

/-- **Lemma `lem-partition`** (fixed threshold under `Z > 0`): under positive Bhattacharyya overlap
`∀ x x' : X, bhattacharyyaCoeff W x x' ≠ 0`, for any pair `Q : Fin 2 → PMF X` and `0 < t`,
there exist a single threshold rate `R₀ > 0` and a single permutation `σ : Equiv.Perm (Fin 2)`
(independent of target exponent `E'` and blocklengths `(k, n)`) such that two-class
`thresholdPartition` with `R₀` and quantized `Q ∘ σ` achieves `dualPartitionExp P_V W t Q`
(`= primalPartitionExp P_V W t Q`). Unconditionally without `hZ`, see `lem_partition_target`
(where `R₀` depends on `E'`) and `lem_partition_fixed_threshold_zero_bhatt_counterexample` (showing
fixed `(R₀, σ)` fails in general when `Z(x, x') = 0` is permitted). -/
theorem lem_partition
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t)
    (hZ : ∀ x x' : X, InformationTheory.bhattacharyyaCoeff W x x' ≠ 0) (Q : Fin 2 → PMF X) :
    ∃ (R₀ : ℝ) (σ : Equiv.Perm (Fin 2)), 0 < R₀ ∧
      ∀ (k n : ℕ → ℕ) (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r),
        Filter.Tendsto n Filter.atTop Filter.atTop →
        Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t) →
        ∃ (Q_r : ℕ → Fin 2 → PMF X) (C : ∀ r, JSCCCode V X Y (k r) (n r)),
          (∀ r c, Q_r r c ∈ empTypes X (n r)) ∧
          (∀ r c, (Q_r r c).support ⊆ (Q (σ c)).support) ∧
          (∀ c x, Filter.Tendsto (fun r ↦ (Q_r r c x).toReal) Filter.atTop
            (nhds (Q (σ c) x).toReal)) ∧
          (∀ r v, (C r).encoder v ∈
            typeClassFin (hn r) (Q_r r ((thresholdPartition V (k r) (n r) (hk r) R₀).assign
              (empType (hk r) v)))) ∧
          ∀ E' : ℝ, (E' : EReal) < dualPartitionExp P_V W t Q →
            ∀ᶠ r in Filter.atTop,
              jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E') := by
  classical
  have hlog_nn : 0 ≤ Real.log (Fintype.card X : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
  have hlip : ∃ L ≥ 0, ∀ ρ₁ ≥ 1, ∀ ρ₂ ≥ 1,
      |exPrimeFamily W Q ρ₂ - exPrimeFamily W Q ρ₁| ≤ L * |ρ₂ - ρ₁| :=
    ⟨Real.log (Fintype.card X : ℝ), hlog_nn,
      fun ρ₁ h₁ ρ₂ h₂ ↦ exPrimeFamily_lipschitz_Ioi W Q (by linarith) (by linarith)⟩
  have hfam_ub : ∀ ρ : ℝ, exPrimeFamily W Q ρ ≤ bhattacharyyaDistMax W := fun ρ ↦ by
    obtain ⟨c, hc⟩ := exPrimeFamily_eq_exPrime_fin2 W Q ρ
    exact hc ▸ exPrime_le_bhattacharyyaDistMax W hZ (Q c) ρ
  have hncard_pos : 1 ≤ P_V.support.ncard :=
    let ⟨v₀, hv₀⟩ := P_V.support_nonempty; (Set.ncard_pos (Set.toFinite _)).2 ⟨v₀, hv₀⟩
  rcases hncard_pos.eq_or_lt with h1 | hgt1
  · have hEs0 : ∀ lam ≥ 0, sourceExpGallager lam P_V = 0 := fun lam hlam ↦ by
      have h1' := sourceExpGallager_le_mul_log_card_support hlam P_V
      rw [← h1] at h1'; simp only [Nat.cast_one, Real.log_one, mul_zero] at h1'
      exact le_antisymm h1' (sourceExpGallager_nonneg hlam P_V)
    let S : Fin 2 → ℝ := fun c ↦ sSup (Set.range fun ρ : {ρ : ℝ // 1 ≤ ρ} ↦ exPrime W (Q c) ρ.1)
    have hS_bdd : ∀ c : Fin 2, BddAbove (Set.range fun ρ : {ρ : ℝ // 1 ≤ ρ} ↦
        exPrime W (Q c) ρ.1) := fun c ↦
      ⟨bhattacharyyaDistMax W, by rintro _ ⟨ρ, rfl⟩; exact exPrime_le_bhattacharyyaDistMax W hZ _ _⟩
    let c_best : Fin 2 := if S 0 ≤ S 1 then 1 else 0
    have hS_max : ∀ c : Fin 2, S c ≤ S c_best := fun c ↦ by
      fin_cases c <;> dsimp [c_best] <;> split_ifs <;> linarith
    have hdual_eq : dualPartitionExp P_V W t Q = (S c_best : EReal) := by
      refine le_antisymm ?_ (coe_le_of_forall_pos_sub_le fun ε hε ↦ ?_)
      · rw [dualPartitionExp_def]; refine iSup_le fun ⟨lam, hlam⟩ ↦ ?_
        rw [exPrimeOverline_eq_concaveHullIciOne W Q hlam, hEs0 lam (by linarith), mul_zero,
          EReal.coe_zero, sub_zero, concaveHullIciOne_def]
        refine iSup_le fun ⟨⟨r, w, ρ⟩, hw, hsw, hρ, _⟩ ↦ EReal.coe_le_coe_iff.2 ?_
        calc ∑ k : Fin r, w k * exPrimeFamily W Q (ρ k)
            ≤ ∑ k : Fin r, w k * S c_best := sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              (let ⟨ck, hck⟩ := exPrimeFamily_eq_exPrime_fin2 W Q (ρ k)
               hck ▸ (le_csSup (hS_bdd ck) ⟨⟨ρ k, hρ k⟩, rfl⟩).trans (hS_max ck)) (hw k)
          _ = S c_best := by rw [← Finset.sum_mul, hsw, one_mul]
      · obtain ⟨_, ⟨⟨ρ, hρ⟩, rfl⟩, hρ_gt⟩ := exists_lt_of_lt_csSup
          (s := Set.range fun ρ : {ρ : ℝ // 1 ≤ ρ} ↦ exPrime W (Q c_best) ρ.1)
          ⟨_, Set.mem_range.2 ⟨⟨1, le_rfl⟩, rfl⟩⟩ (sub_lt_self (S c_best) hε)
        have h2 : ((S c_best - ε : ℝ) : EReal) ≤
            exPrimeOverline W Q ρ - ((t * sourceExpGallager ρ P_V : ℝ) : EReal) := by
          rw [exPrimeOverline_eq_concaveHullIciOne W Q hρ, hEs0 ρ (by linarith), mul_zero,
            EReal.coe_zero, sub_zero]
          exact ((EReal.coe_le_coe_iff.2 hρ_gt.le).trans
            (EReal.coe_le_coe_iff.2 (exPrime_le_exPrimeFamily W Q ρ c_best))).trans
            (concaveHullIciOne_ge_self (exPrimeFamily W Q) hρ)
        exact h2.trans (dualPartitionExp_def P_V W t Q ▸ le_iSup (fun l : {l : ℝ // 1 ≤ l} ↦
          exPrimeOverline W Q l.1 - ((t * sourceExpGallager l.1 P_V : ℝ) : EReal)) ⟨ρ, hρ⟩)
    let R₀ : ℝ := t * Real.log (Fintype.card V : ℝ) + 1
    let σ : Equiv.Perm (Fin 2) := if c_best = 0 then Equiv.refl (Fin 2) else Equiv.swap 0 1
    have hσ0 : σ 0 = c_best := by rcases fin2_cases c_best with hcb | hcb <;> simp [σ, hcb]
    have hlogV : 0 ≤ Real.log (Fintype.card V : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
    refine ⟨R₀, σ, by dsimp only [R₀]; nlinarith, fun k n hk hn hn_top hrate ↦ ?_⟩
    obtain ⟨Q_r, hQ_mem, hQ_supp, hQ_tend⟩ := exists_pair_empTypes_approx Q σ hn hn_top
    let P_code : ∀ r, JSCCCode V X Y (k r) (n r) → Prop := fun r C' ↦
      ∀ v, C'.encoder v ∈ typeClassFin (hn r)
        (Q_r r ((thresholdPartition V (k r) (n r) (hk r) R₀).assign (empType (hk r) v)))
    have hne : ∀ r, ∃ c₀, P_code r c₀ := fun r ↦
      ⟨⟨fun v ↦ ((typeClassFin_nonempty_iff (hn r)
            (Q_r r ((thresholdPartition V (k r) (n r) (hk r) R₀).assign (empType (hk r) v)))).2
          (hQ_mem r _)).choose, fun _ _ ↦ P_V.support_nonempty.choose⟩,
      fun v ↦ ((typeClassFin_nonempty_iff (hn r)
          (Q_r r ((thresholdPartition V (k r) (n r) (hk r) R₀).assign (empType (hk r) v)))).2
        (hQ_mem r _)).choose_spec⟩
    obtain ⟨C, hC_code, hC_ach⟩ := exists_achievable_code_of_forall_lt P_V W P_code hne
      (dualPartitionExp P_V W t Q) fun E' hE' ↦ by
        rw [hdual_eq, EReal.coe_lt_coe_iff] at hE'
        obtain ⟨_, ⟨⟨ρ, hρ⟩, rfl⟩, hρ_gt⟩ := exists_lt_of_lt_csSup
          (s := Set.range fun ρ : {ρ : ℝ // 1 ≤ ρ} ↦ exPrime W (Q c_best) ρ.1)
          ⟨_, Set.mem_range.2 ⟨⟨1, le_rfl⟩, rfl⟩⟩ (show E' < S c_best from hE')
        obtain ⟨C', hC'_supp, hC'_bound⟩ := two_class_threshold_single_dist_given P_V W ht Q c_best
          hρ hk hn hn_top hrate hQ_mem (fun r ↦ by simpa [hσ0] using hQ_supp r 0)
          (fun x ↦ by simpa [hσ0] using hQ_tend 0 x)
        exact ⟨C', hC'_supp, hC'_bound E'
          (by rw [hEs0 ρ (by linarith), mul_zero, sub_zero]; exact hρ_gt)⟩
    exact ⟨Q_r, C, hQ_mem, hQ_supp, hQ_tend, hC_code, hC_ach⟩
  · have h2le : 2 ≤ P_V.support.ncard := hgt1
    obtain ⟨Q_u, hQu_supp, hQu_H⟩ := uniformOnSupport_props P_V
    let H₀ : ℝ := Real.log (P_V.support.ncard : ℝ)
    let D₀ : ℝ := discreteKLDiv (fun v ↦ (Q_u v).toReal) (fun v ↦ (P_V v).toReal)
    have hH₀_pos : 0 < H₀ := Real.log_pos (by exact_mod_cast lt_of_lt_of_le Nat.one_lt_two h2le)
    let φ : ℝ → ℝ := fun lam ↦
      (concaveHullIciOne (exPrimeFamily W Q) lam).toReal - t * sourceExpGallager lam P_V
    have hφ_cont : ContinuousOn φ (Set.Ici (1 : ℝ)) :=
      (continuousOn_toReal_concaveHullIciOne (exPrimeFamily W Q) hlip).sub
        (continuousOn_const.mul ((continuousOn_sourceExpGallager P_V).mono
          (fun x hx ↦ Set.mem_Ici.2 (by linarith [Set.mem_Ici.1 hx]))))
    have hch_ub : ∀ lam ≥ 1, (concaveHullIciOne (exPrimeFamily W Q) lam).toReal ≤
        bhattacharyyaDistMax W := fun lam hlam ↦ by
      have hle := concaveHullIciOne_le_bhattacharyyaDistMax W (fun ρ _ ↦ hfam_ub ρ) lam
      rwa [← EReal.coe_toReal (concaveHullIciOne_ne_top _ hlip lam)
        (concaveHullIciOne_ne_bot _ hlam), EReal.coe_le_coe_iff] at hle
    let Λ_max : ℝ := max 1 ((bhattacharyyaDistMax W + t * D₀ +
      t * sourceExpGallager 1 P_V + 1) / (t * H₀))
    obtain ⟨lamStar, hlamStar_mem, hlamStar_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨1, ⟨le_rfl, le_max_left _ _⟩⟩ (hφ_cont.mono (fun x hx ↦ Set.mem_Ici.2 hx.1))
    have hlamStar : 1 ≤ lamStar := hlamStar_mem.1
    have hφ_global : ∀ lam ≥ 1, φ lam ≤ φ lamStar := fun lam hlam ↦ by
      rcases le_or_gt lam Λ_max with hle | hgt
      · exact hlamStar_max ⟨hlam, hle⟩
      · have hEs_lb : lam * H₀ - D₀ ≤ sourceExpGallager lam P_V := by
          simpa [hQu_H] using
            mul_entropy_sub_klDiv_le_sourceExpGallager (by linarith) P_V Q_u hQu_supp
        have hch_1 : 0 ≤ (concaveHullIciOne (exPrimeFamily W Q) 1).toReal := by
          have h1 := (EReal.coe_le_coe_iff.2 (exPrimeFamily_bounds W Q zero_le_one).1).trans
            (concaveHullIciOne_ge_self (exPrimeFamily W Q) (le_rfl : (1 : ℝ) ≤ 1))
          rwa [← EReal.coe_toReal (concaveHullIciOne_ne_top _ hlip 1)
            (concaveHullIciOne_ne_bot _ le_rfl), EReal.coe_le_coe_iff] at h1
        have hmul_gt :=
          (div_lt_iff₀' (mul_pos ht hH₀_pos)).1 (lt_of_le_of_lt (le_max_right _ _) hgt)
        have h1 := hch_ub lam hlam
        exact (show φ lam < φ 1 by dsimp only [φ]; nlinarith [ht.le]).le.trans
          (hlamStar_max ⟨le_rfl, le_max_left _ _⟩)
    have hdual_eq : dualPartitionExp P_V W t Q = (φ lamStar : EReal) := by
      refine le_antisymm ?_ ?_
      · rw [dualPartitionExp_def]; refine iSup_le fun ⟨lam, hlam⟩ ↦ ?_
        rw [exPrimeOverline_eq_concaveHullIciOne W Q hlam,
          ← EReal.coe_toReal (concaveHullIciOne_ne_top _ hlip lam)
            (concaveHullIciOne_ne_bot _ hlam),
          ← EReal.coe_sub, EReal.coe_le_coe_iff]
        exact hφ_global lam hlam
      · rw [dualPartitionExp_def]; refine le_iSup_of_le ⟨lamStar, hlamStar⟩ ?_
        rw [exPrimeOverline_eq_concaveHullIciOne W Q hlamStar,
          ← EReal.coe_toReal (concaveHullIciOne_ne_top _ hlip lamStar)
            (concaveHullIciOne_ne_bot _ hlamStar), ← EReal.coe_sub]
    let g : ℝ → ℝ := exPrimeFamily W Q
    let HStar : ℝ := (concaveHullIciOne g lamStar).toReal
    have hg_le_H : g lamStar ≤ HStar := by
      have h := concaveHullIciOne_ge_self g hlamStar
      rwa [← EReal.coe_toReal (concaveHullIciOne_ne_top g hlip lamStar)
        (concaveHullIciOne_ne_bot g hlamStar), EReal.coe_le_coe_iff] at h
    rcases hg_le_H.eq_or_lt with hg_eq | hg_lt
    · obtain ⟨c_best, hc_best⟩ := exPrimeFamily_eq_exPrime_fin2 W Q lamStar
      have hval_eq :
          exPrime W (Q c_best) lamStar - t * sourceExpGallager lamStar P_V = φ lamStar := by
        dsimp only [φ, HStar, g] at hg_eq ⊢; rw [← hc_best, hg_eq]
      have hlogV : 0 ≤ Real.log (Fintype.card V : ℝ) :=
        Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
      refine ⟨t * Real.log (Fintype.card V : ℝ) + 1,
        if c_best = 0 then Equiv.refl (Fin 2) else Equiv.swap 0 1, by nlinarith,
        fun k n hk hn hn_top hrate ↦ ?_⟩
      obtain ⟨Q_r, C, h1, h2, h3, h4, h5⟩ :=
        two_class_single_dist_pack P_V W ht Q c_best hlamStar k n hk hn hn_top hrate
      refine ⟨Q_r, C, h1, h2, h3, h4, fun E' hE' ↦ ?_⟩
      rw [hdual_eq, EReal.coe_lt_coe_iff, ← hval_eq] at hE'; exact h5 E' hE'
    · let ε : ℝ := (HStar - g lamStar) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      let M₁ : ℝ := max lamStar (lamStar * (bhattacharyyaDistMax W + 1) / ε)
      let K : Set (ℝ × ℝ × ℝ) :=
        (Set.Icc (1 : ℝ) lamStar ×ˢ Set.Icc lamStar M₁ ×ˢ Set.Icc (0 : ℝ) 1) ∩
          {p : ℝ × ℝ × ℝ | (1 - p.2.2) * p.1 + p.2.2 * p.2.1 = lamStar}
      have hK_comp : IsCompact K :=
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
          (isClosed_eq (by fun_prop) continuous_const)
      have hK_ne : K.Nonempty := ⟨(lamStar, lamStar, 0),
        ⟨⟨⟨hlamStar, le_rfl⟩, ⟨le_rfl, le_max_left _ _⟩, ⟨le_rfl, zero_le_one⟩⟩, by simp⟩⟩
      let obj : ℝ × ℝ × ℝ → ℝ := fun p ↦ (1 - p.2.2) * g p.1 + p.2.2 * g p.2.1
      have hobj_cont : ContinuousOn obj K :=
        ((continuousOn_const.sub (continuous_snd.comp continuous_snd).continuousOn).mul
          ((exPrimeFamily_continuousOn_Ici_one W Q).comp continuous_fst.continuousOn
            fun p (hp : p ∈ K) ↦ Set.mem_Ici.2 hp.1.1.1)).add
          ((continuous_snd.comp continuous_snd).continuousOn.mul
            ((exPrimeFamily_continuousOn_Ici_one W Q).comp
              (continuous_fst.comp continuous_snd).continuousOn
              fun p (hp : p ∈ K) ↦ Set.mem_Ici.2 (hlamStar.trans hp.1.2.1.1)))
      obtain ⟨⟨rho0Star, rho1Star, thetaStar⟩, hpStar_mem, hpStar_max⟩ :=
        hK_comp.exists_isMaxOn hK_ne hobj_cont
      have hpStar_att : obj (rho0Star, rho1Star, thetaStar) = HStar := by
        refine le_antisymm ?_ ?_
        · have hle_sub : ((obj (rho0Star, rho1Star, thetaStar) : ℝ) : EReal) ≤
              concaveHullIciOne g lamStar := by
            rw [concaveHullIciOne_eq_iSup_two_point g hlamStar]
            exact le_iSup (fun p : {p : (ℝ × ℝ) × ℝ // 1 ≤ p.1.1 ∧ p.1.1 ≤ lamStar ∧
                lamStar ≤ p.1.2 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
                (1 - p.2) * p.1.1 + p.2 * p.1.2 = lamStar} ↦
              (((1 - p.1.2) * g p.1.1.1 + p.1.2 * g p.1.1.2 : ℝ) : EReal))
              ⟨((rho0Star, rho1Star), thetaStar), hpStar_mem.1.1.1, hpStar_mem.1.1.2,
                hpStar_mem.1.2.1.1, hpStar_mem.1.2.2, hpStar_mem.2⟩
          rwa [← EReal.coe_toReal (concaveHullIciOne_ne_top g hlip lamStar)
            (concaveHullIciOne_ne_bot g hlamStar), EReal.coe_le_coe_iff] at hle_sub
        · have hgood_bound : ∀ (r₀ r₁ θ : ℝ), 1 ≤ r₀ → r₀ ≤ lamStar → lamStar ≤ r₁ →
              θ ∈ Set.Icc (0 : ℝ) 1 → (1 - θ) * r₀ + θ * r₁ = lamStar →
              HStar - ε ≤ (1 - θ) * g r₀ + θ * g r₁ →
              (1 - θ) * g r₀ + θ * g r₁ ≤ obj (rho0Star, rho1Star, thetaStar) := by
            intro r₀ r₁ θ hr₀_1 hr₀_l hl_r₁ hθ hcomb _
            have hr₁_le : r₁ ≤ M₁ := by
              have hg_r0 : g r₀ ≤ g lamStar :=
                exPrimeFamily_mono_rho W Q (by linarith) hr₀_l
              have hg_r1 : g r₁ ≤ bhattacharyyaDistMax W := hfam_ub r₁
              have hgm_nn : 0 ≤ g lamStar :=
                (exPrimeFamily_bounds W Q (by linarith)).1
              have hd_nn := bhattacharyyaDistMax_nonneg W
              have hd1_pos : 0 < bhattacharyyaDistMax W + 1 := by linarith
              have hε_le : ε ≤ θ * (bhattacharyyaDistMax W + 1) := by
                have hsub : HStar - ε = g lamStar + ε := by dsimp only [ε]; ring
                have hm1 := mul_le_mul_of_nonneg_left hg_r0 (sub_nonneg.2 hθ.2)
                have hm2 := mul_le_mul_of_nonneg_left hg_r1 hθ.1
                nlinarith [hθ.1, hgm_nn]
              have hθ_lb : ε / (bhattacharyyaDistMax W + 1) ≤ θ := (div_le_iff₀ hd1_pos).2 hε_le
              have hθ_pos : 0 < θ := lt_of_lt_of_le (div_pos hε hd1_pos) hθ_lb
              have hθr1 : θ * r₁ ≤ lamStar := by
                nlinarith [mul_nonneg (sub_nonneg.2 hθ.2) (by linarith : 0 ≤ r₀)]
              calc r₁ ≤ lamStar * θ⁻¹ := by
                    simpa [div_eq_mul_inv] using (le_div_iff₀' hθ_pos).2 hθr1
                _ ≤ lamStar * ((bhattacharyyaDistMax W + 1) / ε) :=
                    mul_le_mul_of_nonneg_left (by
                      calc θ⁻¹ = 1 / θ := inv_eq_one_div θ
                        _ ≤ 1 / (ε / (bhattacharyyaDistMax W + 1)) :=
                            one_div_le_one_div_of_le (div_pos hε hd1_pos) hθ_lb
                        _ = (bhattacharyyaDistMax W + 1) / ε := one_div_div _ _) (by linarith)
                _ = lamStar * (bhattacharyyaDistMax W + 1) / ε := by ring
                _ ≤ M₁ := le_max_right _ _
            have hmem : (r₀, r₁, θ) ∈ K :=
              ⟨⟨⟨hr₀_1, hr₀_l⟩, ⟨hl_r₁, hr₁_le⟩, hθ⟩, Set.mem_ofPred.2 hcomb⟩
            exact Set.mem_ofPred.1 (hpStar_max hmem)
          have hstar_lb : HStar - ε ≤ obj (rho0Star, rho1Star, thetaStar) := by
            have hlt_ch : ((HStar - ε : ℝ) : EReal) < concaveHullIciOne g lamStar := by
              rw [← EReal.coe_toReal (concaveHullIciOne_ne_top g hlip lamStar)
                (concaveHullIciOne_ne_bot g hlamStar), EReal.coe_lt_coe_iff]
              linarith
            rw [concaveHullIciOne_eq_iSup_two_point g hlamStar, lt_iSup_iff] at hlt_ch
            obtain ⟨⟨⟨⟨r₀', r₁'⟩, θ'⟩, hr₀_1', hr₀_l', hl_r₁', hθ', hcomb'⟩, hgt'⟩ := hlt_ch
            rw [EReal.coe_lt_coe_iff] at hgt'
            dsimp only at hr₀_1' hr₀_l' hl_r₁' hθ' hcomb' hgt'
            exact hgt'.le.trans
              (hgood_bound r₀' r₁' θ' hr₀_1' hr₀_l' hl_r₁' hθ' hcomb' hgt'.le)
          have hch_le : concaveHullIciOne g lamStar ≤
              ((obj (rho0Star, rho1Star, thetaStar) : ℝ) : EReal) := by
            rw [concaveHullIciOne_eq_iSup_two_point g hlamStar]
            refine iSup_le fun ⟨⟨⟨r₀, r₁⟩, θ⟩, hr₀_1, hr₀_l, hl_r₁, hθ, hcomb⟩ ↦
              EReal.coe_le_coe_iff.2 ?_
            dsimp only at hr₀_1 hr₀_l hl_r₁ hθ hcomb ⊢
            by_cases hgood : HStar - ε ≤ (1 - θ) * g r₀ + θ * g r₁
            · exact hgood_bound r₀ r₁ θ hr₀_1 hr₀_l hl_r₁ hθ hcomb hgood
            · push Not at hgood
              exact hgood.le.trans hstar_lb
          rwa [← EReal.coe_toReal (concaveHullIciOne_ne_top g hlip lamStar)
            (concaveHullIciOne_ne_bot g hlamStar), EReal.coe_le_coe_iff] at hch_le
      obtain ⟨c0Star, hc0Star⟩ := exPrimeFamily_eq_exPrime_fin2 W Q rho0Star
      obtain ⟨c1Star, hc1Star⟩ := exPrimeFamily_eq_exPrime_fin2 W Q rho1Star
      have hc_ne : c0Star ≠ c1Star := by
        intro hc_eq
        have hconc := (concaveOn_exPrime W (Q c0Star)).2
          (Set.mem_Ioi.2 (by linarith [hpStar_mem.1.1.1] : 0 < rho0Star))
          (Set.mem_Ioi.2 (by linarith [hpStar_mem.1.2.1.1] : 0 < rho1Star))
          (sub_nonneg.2 hpStar_mem.1.2.2.2) hpStar_mem.1.2.2.1 (by ring)
        simp only [smul_eq_mul] at hconc; rw [hpStar_mem.2] at hconc
        have hobj_le : HStar ≤ exPrime W (Q c0Star) lamStar := by
          rw [← hpStar_att]; dsimp only [obj, g]; rw [hc0Star, hc1Star, ← hc_eq]; exact hconc
        linarith [exPrime_le_exPrimeFamily W Q lamStar c0Star]
      let τ : Equiv.Perm (Fin 2) := if c0Star = 0 then Equiv.refl (Fin 2) else Equiv.swap 0 1
      refine ⟨twoClassThresholdRate V W t (Q c0Star) (Q c1Star) rho0Star rho1Star,
        τ * twoClassThresholdPerm W (Q c0Star) (Q c1Star) rho0Star rho1Star,
        twoClassThresholdRate_pos V W ht (Q c0Star) (Q c1Star) rho0Star rho1Star,
        fun k n hk hn hn_top hrate ↦ ?_⟩
      obtain ⟨Q_r, C, h1, h2, h3, h4, h5⟩ := two_class_threshold_distinct_dist P_V W ht Q hc_ne
        hpStar_mem.1.1.1 hpStar_mem.1.1.2 hpStar_mem.1.2.1.1 hpStar_mem.1.2.2 hpStar_mem.2
        hk hn hn_top hrate
      refine ⟨Q_r, C, h1, h2, h3, h4, fun E' hE' ↦ ?_⟩
      rw [hdual_eq, EReal.coe_lt_coe_iff] at hE'
      have hval_eq : (1 - thetaStar) * exPrime W (Q c0Star) rho0Star +
          thetaStar * exPrime W (Q c1Star) rho1Star - t * sourceExpGallager lamStar P_V =
          φ lamStar := by
        rw [← hc0Star, ← hc1Star]
        change obj (rho0Star, rho1Star, thetaStar) - t * sourceExpGallager lamStar P_V =
          HStar - t * sourceExpGallager lamStar P_V
        rw [hpStar_att]
      exact h5 E' (hval_eq ▸ hE')

end TwoClassPartition

/-! ### Corollary `cor-main`: Two-Class Attainment of Csiszár's Second Exponent -/

section CorMain

private lemma tendsto_sum_fintype {ι : Type*} [Fintype ι] {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (h : ∀ i, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun r ↦ ∑ i : ι, f i r) atTop (nhds (∑ i : ι, g i)) := by
  classical
  have hs : ∀ s : Finset ι, Tendsto (fun r ↦ ∑ i ∈ s, f i r) atTop (nhds (∑ i ∈ s, g i)) :=
    fun s ↦ Finset.induction_on s (by simp) fun a s ha ih ↦ by
      simp_rw [sum_insert ha]; exact (h a).add ih
  exact hs Finset.univ

private lemma cor_main_witness
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t)
    (k n : ℕ → ℕ) (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hrate : Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t)) :
    ∃ (R₀ : ℕ → ℝ) (Q_type : ℕ → Fin 2 → PMF X) (C : ∀ r, JSCCCode V X Y (k r) (n r)),
      (∀ r, 0 < R₀ r) ∧ (∀ r c, Q_type r c ∈ empTypes X (n r)) ∧
      (∀ r v, (C r).encoder v ∈ typeClassFin (hn r)
        (Q_type r ((thresholdPartition V (k r) (n r) (hk r) (R₀ r)).assign
          (empType (hk r) v)))) ∧
      ∀ E' : ℝ, (E' : EReal) < csiszarSecondExp P_V W t →
        ∀ᶠ r in Filter.atTop, jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E') := by
  let P_code : ∀ r, JSCCCode V X Y (k r) (n r) → Prop := fun r C' ↦
    ∃ (R₀ : ℝ) (Q_type : Fin 2 → PMF X), 0 < R₀ ∧ (∀ c, Q_type c ∈ empTypes X (n r)) ∧
      ∀ v, C'.encoder v ∈ typeClassFin (hn r)
        (Q_type ((thresholdPartition V (k r) (n r) (hk r) R₀).assign (empType (hk r) v)))
  have hne : ∀ r, ∃ c₀, P_code r c₀ := fun r ↦ by
    obtain ⟨Q₀, hQ₀⟩ := empTypes_nonempty (α := X) (hn r)
    have hx : ∀ _ : Fin (k r) → V, ∃ x, x ∈ typeClassFin (hn r) Q₀ := fun _ ↦
      (typeClassFin_nonempty_iff (hn r) Q₀).2 hQ₀
    exact ⟨⟨fun v ↦ (hx v).choose, fun _ _ ↦ P_V.support_nonempty.choose⟩,
      1, fun _ ↦ Q₀, zero_lt_one, fun _ ↦ hQ₀, fun v ↦ (hx v).choose_spec⟩
  obtain ⟨C, hC_code, hC_ach⟩ := exists_achievable_code_of_forall_lt P_V W P_code hne
    (csiszarSecondExp P_V W t) fun E' hE' ↦ by
      rw [csiszarSecondExp_eq_dual P_V W ht, lt_iSup_iff] at hE'
      obtain ⟨⟨lam, hlam⟩, hE'_lam⟩ := hE'
      rw [concaveHullIciOne_exPrimeGlobal_eq_iSup_pair W hlam,
        ereal_lt_sub_iff_add_lt, lt_iSup_iff] at hE'_lam
      obtain ⟨Q, hQ_gt⟩ := hE'_lam
      rw [← ereal_lt_sub_iff_add_lt] at hQ_gt
      have hQ_dual : (E' : EReal) < dualPartitionExp P_V W t Q :=
        hQ_gt.trans_le (dualPartitionExp_def P_V W t Q ▸ le_iSup (fun l : {l : ℝ // 1 ≤ l} ↦
          exPrimeOverline W Q l.1 - ((t * sourceExpGallager l.1 P_V : ℝ) : EReal)) ⟨lam, hlam⟩)
      obtain ⟨R₀, _, hR₀_pos, hstep⟩ := lem_partition_target P_V W ht Q hQ_dual
      obtain ⟨Q_r, C', hQ_mem, _, _, hC'_supp, hC'_bound⟩ := hstep k n hk hn hn_top hrate
      exact ⟨C', fun r ↦ ⟨R₀, Q_r r, hR₀_pos, hQ_mem r, hC'_supp r⟩, hC'_bound⟩
  choose R₀ Q_type hR₀ hQ_type hC_type using hC_code
  exact ⟨R₀, Q_type, C, hR₀, hQ_type, hC_type, hC_ach⟩

/-- **Corollary `cor-main` (unconditional)**: two classes suffice to achieve Csiszár's second
expurgated JSCC exponent `csiszarSecondExp P_V W t` for any discrete memoryless source `P_V`,
any discrete memoryless channel `W`, and any rate `t > 0`, with a blocklength-indexed
`thresholdPartition` witness `(R₀ r, Q_type r)` along every sequence `(k r, n r)` (see
`cor_main_fixed_two_class` for fixed `(Q, R₀)` under `Z > 0`, and
`lem_partition_fixed_threshold_zero_bhatt_counterexample` for the `Z = 0` obstruction). -/
theorem cor_main
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t) :
    IsAchievableJSCCExponent P_V W t (csiszarSecondExp P_V W t) ∧
    ∀ (k n : ℕ → ℕ) (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r),
      Filter.Tendsto n Filter.atTop Filter.atTop →
      Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t) →
      ∃ (R₀ : ℕ → ℝ) (Q_type : ℕ → Fin 2 → PMF X)
        (C : ∀ r, JSCCCode V X Y (k r) (n r)),
        (∀ r, 0 < R₀ r) ∧
        (∀ r c, Q_type r c ∈ empTypes X (n r)) ∧
        (∀ r v, (C r).encoder v ∈ typeClassFin (hn r)
          (Q_type r ((thresholdPartition V (k r) (n r) (hk r) (R₀ r)).assign
            (empType (hk r) v)))) ∧
        ∀ E' : ℝ, (E' : EReal) < csiszarSecondExp P_V W t →
          ∀ᶠ r in Filter.atTop,
            jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E') :=
  ⟨(isAchievableJSCCExponent_def P_V W t _).mpr fun k n hk hn hn_top hrate ↦
    let ⟨_, _, C, _, _, _, hC_ach⟩ := cor_main_witness P_V W ht k n hk hn hn_top hrate; ⟨C, hC_ach⟩,
   cor_main_witness P_V W ht⟩

/-- **Corollary `cor-main` (fixed pair and fixed threshold under `Z > 0`)**: when all
pairwise channel Bhattacharyya coefficients are nonzero (`hZ`), a single fixed pair
`Q : Fin 2 → PMF X` and a single fixed threshold `R₀ > 0` independent of `(k, n)` and `E'` attain
`csiszarSecondExp P_V W t` via `thresholdPartition`. -/
theorem cor_main_fixed_two_class
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t)
    (hZ : ∀ x x' : X, InformationTheory.bhattacharyyaCoeff W x x' ≠ 0) :
    ∃ (Q : Fin 2 → PMF X) (R₀ : ℝ), 0 < R₀ ∧
      dualPartitionExp P_V W t Q = csiszarSecondExp P_V W t ∧
      primalPartitionExp P_V W t Q = csiszarSecondExp P_V W t ∧
      ∀ (k n : ℕ → ℕ) (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r),
        Filter.Tendsto n Filter.atTop Filter.atTop →
        Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t) →
        ∃ (Q_r : ℕ → Fin 2 → PMF X) (C : ∀ r, JSCCCode V X Y (k r) (n r)),
          (∀ r c, Q_r r c ∈ empTypes X (n r)) ∧
          (∀ r c, (Q_r r c).support ⊆ (Q c).support) ∧
          (∀ c x, Filter.Tendsto (fun r ↦ (Q_r r c x).toReal) Filter.atTop
            (nhds (Q c x).toReal)) ∧
          (∀ r v, (C r).encoder v ∈
            typeClassFin (hn r) (Q_r r ((thresholdPartition V (k r) (n r) (hk r) R₀).assign
              (empType (hk r) v)))) ∧
          ∀ E' : ℝ, (E' : EReal) < csiszarSecondExp P_V W t →
            ∀ᶠ r in Filter.atTop,
              jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E') := by
  classical
  have hlog_nn : 0 ≤ Real.log (Fintype.card X : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
  let Δ : Set (X → ℝ) := {q : X → ℝ | (∀ x, 0 ≤ q x) ∧ ∑ x : X, q x = 1}
  have hΔ_comp : IsCompact Δ := by
    refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset ?_ fun q ⟨ha, hb⟩ x _ ↦
      ⟨ha x, (single_le_sum (fun u _ ↦ ha u) (mem_univ x)).trans_eq hb⟩
    have h1 : IsClosed {q : X → ℝ | ∀ x, 0 ≤ q x} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)
    exact h1.inter (isClosed_eq (by fun_prop) continuous_const)
  let qToPMF : ∀ q ∈ Δ, PMF X := fun q hq ↦ PMF.ofFintype (fun x ↦ ENNReal.ofReal (q x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hq.1 x), hq.2, ENNReal.ofReal_one])
  have hqToPMF_real : ∀ q (hq : q ∈ Δ) x, (qToPMF q hq x).toReal = q x := fun q hq x ↦ by
    simp only [qToPMF, PMF.ofFintype_apply]; exact ENNReal.toReal_ofReal (hq.1 x)
  have hcs_ne_bot : csiszarSecondExp P_V W t ≠ ⊥ := by
    have h1 : ((exPrimeGlobal W 1 - t * sourceExpGallager 1 P_V : ℝ) : EReal) ≤
        csiszarSecondExp P_V W t := by
      rw [csiszarSecondExp_eq_dual P_V W ht]; refine le_iSup_of_le ⟨1, le_rfl⟩ ?_
      rw [EReal.coe_sub]; exact EReal.sub_le_sub (concaveHullIciOne_ge_self _ le_rfl) le_rfl
    exact (lt_of_lt_of_le (EReal.bot_lt_coe _) h1).ne'
  have hcs_ub : csiszarSecondExp P_V W t ≤ (bhattacharyyaDistMax W : EReal) := by
    rw [csiszarSecondExp_eq_dual P_V W ht]; refine iSup_le fun ⟨lam, _⟩ ↦ ?_
    have hch := concaveHullIciOne_le_bhattacharyyaDistMax W
      (fun ρ _ ↦ exPrimeGlobal_le_bhattacharyyaDistMax W hZ ρ) lam
    have hEs := mul_nonneg ht.le (sourceExpGallager_nonneg (by linarith) P_V)
    exact (EReal.sub_le_sub hch (EReal.coe_nonneg.2 hEs)).trans_eq (sub_zero _)
  let EStar : ℝ := (csiszarSecondExp P_V W t).toReal
  have hEStar_coe : (EStar : EReal) = csiszarSecondExp P_V W t :=
    EReal.coe_toReal (hcs_ub.trans_lt (EReal.coe_lt_top _)).ne hcs_ne_bot
  have hseq_ex : ∀ m : ℕ, ∃ Qm : Fin 2 → PMF X,
      ((EStar - 1 / ((m : ℝ) + 1) : ℝ) : EReal) ≤ dualPartitionExp P_V W t Qm := fun m ↦ by
    have hlt : ((EStar - 1 / ((m : ℝ) + 1) : ℝ) : EReal) < csiszarSecondExp P_V W t := by
      rw [← hEStar_coe, EReal.coe_lt_coe_iff]
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    rw [csiszarSecondExp_eq_dual P_V W ht, lt_iSup_iff] at hlt
    obtain ⟨⟨lam, hlam⟩, hlt_lam⟩ := hlt
    rw [concaveHullIciOne_exPrimeGlobal_eq_iSup_pair W hlam, ereal_lt_sub_iff_add_lt,
      lt_iSup_iff] at hlt_lam
    obtain ⟨Qm, hQm⟩ := hlt_lam; rw [← ereal_lt_sub_iff_add_lt] at hQm
    exact ⟨Qm, hQm.le.trans (dualPartitionExp_def P_V W t Qm ▸ le_iSup (fun l : {l : ℝ // 1 ≤ l} ↦
      exPrimeOverline W Qm l.1 - ((t * sourceExpGallager l.1 P_V : ℝ) : EReal)) ⟨lam, hlam⟩)⟩
  choose Qm hQm_bound using hseq_ex
  let p_seq : ℕ → (X → ℝ) × (X → ℝ) := fun m ↦
    (fun x ↦ (Qm m 0 x).toReal, fun x ↦ (Qm m 1 x).toReal)
  have hp_mem : ∀ m, p_seq m ∈ Δ ×ˢ Δ := fun m ↦
    ⟨⟨fun _ ↦ ENNReal.toReal_nonneg, (Qm m 0).sum_toReal_eq_one⟩,
      ⟨fun _ ↦ ENNReal.toReal_nonneg, (Qm m 1).sum_toReal_eq_one⟩⟩
  obtain ⟨⟨q0Star, q1Star⟩, hqStar_mem, φ, hφ_mono, hφ_tend⟩ :=
    (hΔ_comp.prod hΔ_comp).tendsto_subseq hp_mem
  let QStar : Fin 2 → PMF X := fun c ↦
    if c = 0 then qToPMF q0Star hqStar_mem.1 else qToPMF q1Star hqStar_mem.2
  have hQStar_tend : ∀ c : Fin 2,
      Tendsto (fun m ↦ InformationTheory.pmfL1Dist (Qm (φ m) c) (QStar c)) atTop (nhds 0) := by
    intro c
    have hx : ∀ x : X, Tendsto (fun m ↦ |(Qm (φ m) c x).toReal - (QStar c x).toReal|)
        atTop (nhds 0) := fun x ↦ by
      rcases fin2_cases c with rfl | rfl
      · have hc0 := ((continuous_apply x).comp continuous_fst).continuousAt.tendsto.comp hφ_tend
        have heq : (fun m ↦ |(Qm (φ m) 0 x).toReal - (QStar 0 x).toReal|) =
            fun m ↦ |(p_seq (φ m)).1 x - q0Star x| := by
          ext m; simp [p_seq, QStar, hqToPMF_real]
        rw [heq]; simpa [sub_self, abs_zero] using (hc0.sub_const (q0Star x)).abs
      · have hc1 := ((continuous_apply x).comp continuous_snd).continuousAt.tendsto.comp hφ_tend
        have heq : (fun m ↦ |(Qm (φ m) 1 x).toReal - (QStar 1 x).toReal|) =
            fun m ↦ |(p_seq (φ m)).2 x - q1Star x| := by
          ext m; simp [p_seq, QStar, hqToPMF_real]
        rw [heq]; simpa [sub_self, abs_zero] using (hc1.sub_const (q1Star x)).abs
    simp_rw [InformationTheory.pmfL1Dist_def]
    simpa [Finset.sum_const, smul_zero] using tendsto_sum_fintype hx
  have hdual_le : ∀ m : ℕ, dualPartitionExp P_V W t (Qm (φ m)) ≤ dualPartitionExp P_V W t QStar +
      ((bhattacharyyaDistMax W * max (InformationTheory.pmfL1Dist (Qm (φ m) 0) (QStar 0))
        (InformationTheory.pmfL1Dist (Qm (φ m) 1) (QStar 1)) : ℝ) : EReal) := by
    intro m
    let δ : ℝ := bhattacharyyaDistMax W * max (InformationTheory.pmfL1Dist (Qm (φ m) 0) (QStar 0))
      (InformationTheory.pmfL1Dist (Qm (φ m) 1) (QStar 1))
    have hfam_le : ∀ ρ : ℝ, exPrimeFamily W (Qm (φ m)) ρ ≤ exPrimeFamily W QStar ρ + δ := fun ρ ↦ by
      obtain ⟨c, hc⟩ := exPrimeFamily_eq_exPrime_fin2 W (Qm (φ m)) ρ; rw [hc]
      have hl1 : InformationTheory.pmfL1Dist (Qm (φ m) c) (QStar c) ≤
          max (InformationTheory.pmfL1Dist (Qm (φ m) 0) (QStar 0))
            (InformationTheory.pmfL1Dist (Qm (φ m) 1) (QStar 1)) := by
        rcases fin2_cases c with rfl | rfl <;> [exact le_max_left _ _; exact le_max_right _ _]
      linarith [(abs_sub_le_iff.1 (exPrime_abs_sub_le_l1 W hZ (Qm (φ m) c) (QStar c) ρ)).1,
        mul_le_mul_of_nonneg_left hl1 (bhattacharyyaDistMax_nonneg W),
        exPrime_le_exPrimeFamily W QStar ρ c]
    rw [dualPartitionExp_def]; refine iSup_le fun ⟨lam, hlam⟩ ↦ ?_
    have hlip_QStar : ∃ L ≥ 0, ∀ ρ₁ ≥ 1, ∀ ρ₂ ≥ 1,
        |exPrimeFamily W QStar ρ₂ - exPrimeFamily W QStar ρ₁| ≤ L * |ρ₂ - ρ₁| :=
      ⟨Real.log (Fintype.card X : ℝ), hlog_nn,
        fun ρ₁ _ ρ₂ _ ↦ exPrimeFamily_lipschitz_Ioi W QStar (by linarith) (by linarith)⟩
    have hch : concaveHullIciOne (exPrimeFamily W (Qm (φ m))) lam ≤
        concaveHullIciOne (exPrimeFamily W QStar) lam + (δ : EReal) := by
      rw [concaveHullIciOne_def]; refine iSup_le fun ⟨⟨r, w, ρ⟩, hw, hsw, hρ, hsρ⟩ ↦ ?_
      have h1 : (∑ k : Fin r, w k * exPrimeFamily W (Qm (φ m)) (ρ k)) ≤
          (∑ k : Fin r, w k * exPrimeFamily W QStar (ρ k)) + δ := by
        calc (∑ k : Fin r, w k * exPrimeFamily W (Qm (φ m)) (ρ k))
            ≤ ∑ k : Fin r, w k * (exPrimeFamily W QStar (ρ k) + δ) :=
              sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hfam_le (ρ k)) (hw k)
          _ = (∑ k : Fin r, w k * exPrimeFamily W QStar (ρ k)) + δ := by
              simp_rw [mul_add, sum_add_distrib, ← Finset.sum_mul, hsw, one_mul]
      have h2 : ((∑ k : Fin r, w k * exPrimeFamily W QStar (ρ k) : ℝ) : EReal) ≤
          concaveHullIciOne (exPrimeFamily W QStar) lam := by
        rw [concaveHullIciOne_def]
        exact le_iSup (fun c : {c : Σ r : ℕ, (Fin r → ℝ) × (Fin r → ℝ) // (∀ k, 0 ≤ c.2.1 k) ∧
            (∑ k, c.2.1 k = 1) ∧ (∀ k, 1 ≤ c.2.2 k) ∧ (∑ k, c.2.1 k * c.2.2 k = lam)} ↦
          ((∑ k, c.1.2.1 k * exPrimeFamily W QStar (c.1.2.2 k) : ℝ) : EReal))
          ⟨⟨r, w, ρ⟩, hw, hsw, hρ, hsρ⟩
      exact (EReal.coe_le_coe_iff.2 h1).trans (EReal.coe_add _ δ ▸ add_le_add h2 le_rfl)
    rw [exPrimeOverline_eq_concaveHullIciOne W (Qm (φ m)) hlam]
    have hsub_add : concaveHullIciOne (exPrimeFamily W QStar) lam + (δ : EReal) -
        ((t * sourceExpGallager lam P_V : ℝ) : EReal) =
        (concaveHullIciOne (exPrimeFamily W QStar) lam -
          ((t * sourceExpGallager lam P_V : ℝ) : EReal)) + (δ : EReal) := by
      rw [← EReal.coe_toReal (concaveHullIciOne_ne_top _ hlip_QStar lam)
        (concaveHullIciOne_ne_bot _ hlam)]
      norm_cast; ring
    have hQStar_le : concaveHullIciOne (exPrimeFamily W QStar) lam -
        ((t * sourceExpGallager lam P_V : ℝ) : EReal) ≤ dualPartitionExp P_V W t QStar := by
      rw [dualPartitionExp_def, ← exPrimeOverline_eq_concaveHullIciOne W QStar hlam]
      exact le_iSup (fun l : {l : ℝ // 1 ≤ l} ↦
        exPrimeOverline W QStar l.1 - ((t * sourceExpGallager l.1 P_V : ℝ) : EReal)) ⟨lam, hlam⟩
    exact ((EReal.sub_le_sub hch le_rfl).trans_eq hsub_add).trans (add_le_add hQStar_le le_rfl)
  have hQStar_eq : dualPartitionExp P_V W t QStar = csiszarSecondExp P_V W t := by
    refine le_antisymm ?_ ?_
    · rw [dualPartitionExp_def, csiszarSecondExp_eq_dual P_V W ht]
      refine iSup_mono fun ⟨lam, hlam⟩ ↦ EReal.sub_le_sub ?_ le_rfl
      rw [exPrimeOverline_eq_concaveHullIciOne W QStar hlam,
        concaveHullIciOne_exPrimeGlobal_eq_iSup_pair W hlam,
        ← exPrimeOverline_eq_concaveHullIciOne W QStar hlam]
      exact le_iSup (fun Q : Fin 2 → PMF X ↦ exPrimeOverline W Q lam) QStar
    · rw [← hEStar_coe]; refine coe_le_of_forall_pos_sub_le fun ε hε ↦ ?_
      have herr_tend : Tendsto (fun m ↦ 1 / ((φ m : ℝ) + 1) + bhattacharyyaDistMax W *
          max (InformationTheory.pmfL1Dist (Qm (φ m) 0) (QStar 0))
            (InformationTheory.pmfL1Dist (Qm (φ m) 1) (QStar 1))) atTop (nhds 0) := by
        have h1 : Tendsto (fun m ↦ 1 / ((φ m : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
        have h2 := ((hQStar_tend 0).max (hQStar_tend 1)).const_mul (bhattacharyyaDistMax W)
        simpa using h1.add h2
      obtain ⟨m, hm⟩ := (herr_tend.eventually (gt_mem_nhds hε)).exists
      have h1 := (hQm_bound (φ m)).trans (hdual_le m)
      have hQStar_ub : dualPartitionExp P_V W t QStar ≤ (bhattacharyyaDistMax W : EReal) := by
        rw [dualPartitionExp_def]; refine iSup_le fun ⟨lam, hlam⟩ ↦ ?_
        rw [exPrimeOverline_eq_concaveHullIciOne W QStar hlam]
        have hch := concaveHullIciOne_le_bhattacharyyaDistMax W (fun ρ _ ↦ by
          obtain ⟨c, hc⟩ := exPrimeFamily_eq_exPrime_fin2 W QStar ρ
          exact hc ▸ exPrime_le_bhattacharyyaDistMax W hZ (QStar c) ρ) lam
        have hEs := mul_nonneg ht.le (sourceExpGallager_nonneg (by linarith) P_V)
        exact (EReal.sub_le_sub hch (EReal.coe_nonneg.2 hEs)).trans_eq (sub_zero _)
      have hQStar_bot : dualPartitionExp P_V W t QStar ≠ ⊥ := by
        have hle := (hQm_bound (φ 0)).trans (hdual_le 0)
        rw [← EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
          (Or.inl (EReal.coe_ne_top _))] at hle
        exact (lt_of_lt_of_le (EReal.bot_lt_coe _) hle).ne'
      have hQStar_top : dualPartitionExp P_V W t QStar ≠ ⊤ :=
        (hQStar_ub.trans_lt (EReal.coe_lt_top _)).ne
      rw [← EReal.coe_toReal hQStar_top hQStar_bot, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      rw [← EReal.coe_toReal hQStar_top hQStar_bot, EReal.coe_le_coe_iff]; linarith
  obtain ⟨R₀, σ, hR₀_pos, hpart⟩ := lem_partition P_V W ht hZ QStar
  let Q_fix : Fin 2 → PMF X := QStar ∘ σ
  have hfam_eq : ∀ ρ : ℝ, exPrimeFamily W Q_fix ρ = exPrimeFamily W QStar ρ := fun ρ ↦ by
    apply le_antisymm
    · obtain ⟨c, hc⟩ := exPrimeFamily_eq_exPrime_fin2 W Q_fix ρ
      exact hc ▸ exPrime_le_exPrimeFamily W QStar ρ (σ c)
    · obtain ⟨c, hc⟩ := exPrimeFamily_eq_exPrime_fin2 W QStar ρ
      exact hc ▸ (exPrime_le_exPrimeFamily W Q_fix ρ (σ.symm c)).trans_eq' (by simp [Q_fix])
  have hdual_fix : dualPartitionExp P_V W t Q_fix = csiszarSecondExp P_V W t := by
    rw [← hQStar_eq, dualPartitionExp_def, dualPartitionExp_def]
    refine iSup_congr fun ⟨lam, hlam⟩ ↦ ?_
    rw [exPrimeOverline_eq_concaveHullIciOne W Q_fix hlam,
      exPrimeOverline_eq_concaveHullIciOne W QStar hlam, funext hfam_eq]
  refine ⟨Q_fix, R₀, hR₀_pos, hdual_fix,
    (primalPartitionExp_eq_dualPartitionExp P_V W ht (by decide) Q_fix).trans hdual_fix,
    fun k n hk hn hn_top hrate ↦ ?_⟩
  obtain ⟨Q_r, C, h1, h2, h3, h4, h5⟩ := hpart k n hk hn hn_top hrate
  exact ⟨Q_r, C, h1, h2, h3, h4, fun E' hE' ↦ h5 E' (hE'.trans_eq hQStar_eq.symm)⟩

end CorMain

end Papers.arxiv_2507_03481

end
