module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Jiang, Cong Ma, "The Adaptivity
   Barrier in Batched Nonparametric Bandits: Sharp Characterization of the Price of Unknown
   Margin", arXiv:2511.03708, https://arxiv.org/abs/2511.03708. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03708.Algorithm.CylinderHoeffding

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Literal `BaSEDB` Elimination Events, Repaired Lemma 19, and Counterexamples

Formalizes `underlineArms`, `overlineArms`, `paperGoodElimEvent`, `paperAncestorGoodEvent`,
repaired `lemma_clean_event_2` (`Lemma 19`), and both discrepancy counterexamples.
-/

public section

open Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2511_03708

/-! ### Constants and bracketing arm sets -/

/-- Lower bracketing constant `c_0 = 2 L d^{β / 2} + 1` (`main.tex:3378`). -/
noncomputable def c0Const (β L : ℝ) (d : ℕ) : ℝ := 2 * L * (d : ℝ) ^ (β / 2) + 1

/-- Definitional formula for `c0Const`. -/
theorem c0Const_def (β L : ℝ) (d : ℕ) : c0Const β L d = 2 * L * (d : ℝ) ^ (β / 2) + 1 := by rfl

/-- Positivity of `c0Const` whenever `0 ≤ L`. -/
theorem c0Const_pos {β L : ℝ} (hL : 0 ≤ L) (d : ℕ) : 0 < c0Const β L d := by
  rw [c0Const_def]; positivity

/-- Strict bound `2 L d^{β / 2} < c0Const β L d`. -/
theorem two_mul_rpow_lt_c0Const (β L : ℝ) (d : ℕ) :
    2 * L * (d : ℝ) ^ (β / 2) < c0Const β L d := by rw [c0Const_def]; linarith

/-- Upper bracketing constant `c_1 = 8 c_0` (`main.tex:3378`). -/
noncomputable def c1Const (β L : ℝ) (d : ℕ) : ℝ := 8 * c0Const β L d

/-- Definitional formula for `c1Const`. -/
theorem c1Const_def (β L : ℝ) (d : ℕ) : c1Const β L d = 8 * c0Const β L d := by rfl

/-- Positivity of `c1Const` whenever `0 ≤ L`. -/
theorem c1Const_pos {β L : ℝ} (hL : 0 ≤ L) (d : ℕ) : 0 < c1Const β L d := by
  rw [c1Const_def]; linarith [c0Const_pos (β := β) hL d]

/-- Ordering `c0Const β L d ≤ c1Const β L d` whenever `0 ≤ L`. -/
theorem c0Const_le_c1Const {β L : ℝ} (hL : 0 ≤ L) (d : ℕ) :
    c0Const β L d ≤ c1Const β L d := by rw [c1Const_def]; linarith [c0Const_pos (β := β) hL d]

/-- Lower bracketing arm set `\underline{\mathcal{I}}_C` (`main.tex:3372`). -/
noncomputable def underlineArms {d : ℕ} (P : ContextualBandit d) (g : ℕ → ℕ) (i : ℕ)
    (v : BinCoord d g i) (β L : ℝ) : Finset Bool :=
  @Finset.filter Bool (fun k ↦ ∀ x ∈ binCell d g i v,
    optReward P x - meanReward P k x ≤ c0Const β L d * (binWidth g i) ^ β)
    (Classical.decPred _) Finset.univ

/-- Membership characterization for `underlineArms`. -/
@[simp, grind =]
theorem mem_underlineArms_iff {d : ℕ} {P : ContextualBandit d} {g : ℕ → ℕ} {i : ℕ}
    {v : BinCoord d g i} {β L : ℝ} {k : Bool} : k ∈ underlineArms P g i v β L ↔
      ∀ x ∈ binCell d g i v,
        optReward P x - meanReward P k x ≤ c0Const β L d * (binWidth g i) ^ β := by
  classical simp [underlineArms]

/-- Nonemptiness of `underlineArms` under `(β, L)`-Hölder smoothness. -/
theorem underlineArms_nonempty_of_isHolderSmooth {d : ℕ} {P : ContextualBandit d} (g : ℕ → ℕ)
    (i : ℕ) (v : BinCoord d g i) {β L : ℝ} (hf : IsHolderSmooth (meanReward P) β L) :
    (underlineArms P g i v β L).Nonempty := by
  rcases nonempty_binCell d g i v with ⟨x₀, hx₀⟩
  refine ⟨if meanReward P false x₀ ≤ meanReward P true x₀ then true else false,
    mem_underlineArms_iff.mpr fun x hx ↦ ?_⟩
  have h1 := abs_le.mp (abs_sub_le_of_isHolderSmooth_of_mem_binCell hf true hx hx₀)
  have h2 := abs_le.mp (abs_sub_le_of_isHolderSmooth_of_mem_binCell hf false hx hx₀)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (two_mul_rpow_lt_c0Const β L d).le
    (Real.rpow_nonneg (binWidth_nonneg g i) β))
  rw [optReward_def, sub_le_iff_le_add]
  split_ifs with hle <;> exact max_le (by linarith) (by linarith)

/-- Upper bracketing arm set `\bar{\mathcal{I}}_C` (`main.tex:3375`). -/
noncomputable def overlineArms {d : ℕ} (P : ContextualBandit d) (g : ℕ → ℕ) (i : ℕ)
    (v : BinCoord d g i) (β L : ℝ) : Finset Bool :=
  @Finset.filter Bool (fun k ↦ ∀ x ∈ binCell d g i v,
    optReward P x - meanReward P k x ≤ c1Const β L d * (binWidth g i) ^ β)
    (Classical.decPred _) Finset.univ

/-- Membership characterization for `overlineArms`. -/
@[simp, grind =]
theorem mem_overlineArms_iff {d : ℕ} {P : ContextualBandit d} {g : ℕ → ℕ} {i : ℕ}
    {v : BinCoord d g i} {β L : ℝ} {k : Bool} : k ∈ overlineArms P g i v β L ↔
      ∀ x ∈ binCell d g i v,
        optReward P x - meanReward P k x ≤ c1Const β L d * (binWidth g i) ^ β := by
  classical simp [overlineArms]

/-- Inclusion `underlineArms ⊆ overlineArms` whenever `0 ≤ L` (`main.tex:3380`). -/
theorem underlineArms_subset_overlineArms {d : ℕ} {P : ContextualBandit d} (g : ℕ → ℕ) (i : ℕ)
    (v : BinCoord d g i) {β L : ℝ} (hL : 0 ≤ L) :
    underlineArms P g i v β L ⊆ overlineArms P g i v β L := fun _ hk ↦
  mem_overlineArms_iff.mpr fun x hx ↦ ((mem_underlineArms_iff.mp hk) x hx).trans
    (mul_le_mul_of_nonneg_right (c0Const_le_c1Const hL d)
      (Real.rpow_nonneg (binWidth_nonneg g i) β))

/-! ### Elimination events and measurability -/

/-- Good elimination event `\mathcal{A}_C` at batch `i`, bin `v` (`main.tex:3382`). -/
def paperGoodElimEvent (d T : ℕ) (P : ContextualBandit d) (g tGrid : ℕ → ℕ) (β L : ℝ)
    (i : ℕ) (v : BinCoord d g i) (obs : ObsVec d T) : Prop :=
  paperPreBatchArms d T g tGrid i v obs = {true, false} →
    underlineArms P g i v β L ⊆ paperPostBatchArms d T g tGrid i v obs ∧
      paperPostBatchArms d T g tGrid i v obs ⊆ overlineArms P g i v β L

/-- Definitional characterization of `paperGoodElimEvent`. -/
theorem paperGoodElimEvent_def (d T : ℕ) (P : ContextualBandit d) (g tGrid : ℕ → ℕ) (β L : ℝ)
    (i : ℕ) (v : BinCoord d g i) (obs : ObsVec d T) :
    paperGoodElimEvent d T P g tGrid β L i v obs ↔ (paperPreBatchArms d T g tGrid i v obs =
      {true, false} → underlineArms P g i v β L ⊆ paperPostBatchArms d T g tGrid i v obs ∧
        paperPostBatchArms d T g tGrid i v obs ⊆ overlineArms P g i v β L) := by rfl

/-- Ancestor good-elimination event `\mathcal{G}_C` (`main.tex:3382`). -/
def paperAncestorGoodEvent (d T : ℕ) (P : ContextualBandit d) (g tGrid : ℕ → ℕ) (β L : ℝ)
    (i : ℕ) (v : BinCoord d g i) (obs : ObsVec d T) : Prop :=
  ∀ (j : ℕ), 1 ≤ j → ∀ (hj : j < i),
    paperGoodElimEvent d T P g tGrid β L j (ancestorCoord d g (Nat.le_of_lt hj) v) obs

/-- Definitional characterization of `paperAncestorGoodEvent`. -/
theorem paperAncestorGoodEvent_def (d T : ℕ) (P : ContextualBandit d) (g tGrid : ℕ → ℕ)
    (β L : ℝ) (i : ℕ) (v : BinCoord d g i) (obs : ObsVec d T) :
    paperAncestorGoodEvent d T P g tGrid β L i v obs ↔ ∀ (j : ℕ), 1 ≤ j → ∀ (hj : j < i),
      paperGoodElimEvent d T P g tGrid β L j (ancestorCoord d g (Nat.le_of_lt hj) v) obs := by rfl

/-- Measurability of `paperGoodElimEvent` for `1 ≤ i`. -/
theorem measurableSet_paperGoodElimEvent (d T : ℕ) (P : ContextualBandit d) (g tGrid : ℕ → ℕ)
    (β L : ℝ) {i : ℕ} (hi : 1 ≤ i) (v : BinCoord d g i) :
    MeasurableSet {obs : ObsVec d T | paperGoodElimEvent d T P g tGrid β L i v obs} := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  let S : Set (Finset Bool) :=
    {A | underlineArms P g (m + 1) v β L ⊆ A ∧ A ⊆ overlineArms P g (m + 1) v β L}
  convert (measurableSet_eq_fun ((measurable_paperBatchArms d T g tGrid m).1 v)
    (measurable_const (a := ({true, false} : Finset Bool)))).compl.union
    (((measurable_paperBatchArms d T g tGrid m).2 v) (MeasurableSet.of_discrete (s := S))) using 1
  ext obs; simp [paperGoodElimEvent_def, S, imp_iff_not_or]

/-- Measurability of `paperAncestorGoodEvent`. -/
theorem measurableSet_paperAncestorGoodEvent (d T : ℕ) (P : ContextualBandit d)
    (g tGrid : ℕ → ℕ) (β L : ℝ) (i : ℕ) (v : BinCoord d g i) :
    MeasurableSet {obs : ObsVec d T | paperAncestorGoodEvent d T P g tGrid β L i v obs} := by
  simp_rw [paperAncestorGoodEvent_def, Set.ofPred_forall]; exact MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun hj1 ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_paperGoodElimEvent d T P g tGrid β L hj1 _

/-- Base case at depth `1`: `paperAncestorGoodEvent` holds vacuously. -/
@[simp]
theorem paperAncestorGoodEvent_one (d T : ℕ) (P : ContextualBandit d) (g tGrid : ℕ → ℕ)
    (β L : ℝ) (v : BinCoord d g 1) (obs : ObsVec d T) :
    paperAncestorGoodEvent d T P g tGrid β L 1 v obs := by
  rw [paperAncestorGoodEvent_def d T P]; exact fun _ hj hlt ↦ by omega

/-- Recursive step for `paperAncestorGoodEvent` at depth `m + 2`. -/
@[simp, grind =]
theorem paperAncestorGoodEvent_succ (d T : ℕ) (P : ContextualBandit d) (g tGrid : ℕ → ℕ)
    (β L : ℝ) (m : ℕ) (v : BinCoord d g (m + 2)) (obs : ObsVec d T) :
    paperAncestorGoodEvent d T P g tGrid β L (m + 2) v obs ↔
      paperAncestorGoodEvent d T P g tGrid β L (m + 1) (parentCoord d g (m + 1) v) obs ∧
        paperGoodElimEvent d T P g tGrid β L (m + 1) (parentCoord d g (m + 1) v) obs := by
  rw [paperAncestorGoodEvent_def, paperAncestorGoodEvent_def]
  refine ⟨fun h ↦ ⟨fun j hj1 hj2 ↦ ?_, ?_⟩, fun ⟨hanc, hgood⟩ j hj1 hj2 ↦ ?_⟩
  · simpa [ancestorCoord_step d g (Nat.le_of_lt hj2) v] using h j hj1 (by omega)
  · simpa [ancestorCoord_step d g (le_refl (m + 1)) v, ancestorCoord_rfl] using
      h (m + 1) (by omega) (Nat.lt_succ_self (m + 1))
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hlt | rfl <;>
      [simpa [ancestorCoord_step d g (Nat.le_of_lt hlt) v] using hanc j hj1 hlt;
       simpa [ancestorCoord_step d g (le_refl (m + 1)) v, ancestorCoord_rfl] using hgood]

/-- Whenever `paperAncestorGoodEvent` holds and `paperPreBatchArms` reduces to `{k}`, arm `k` is
optimal everywhere on `binCell d g i v`. -/
theorem optReward_eq_of_paperAncestorGoodEvent_preSingleton {d T : ℕ} {P : ContextualBandit d}
    {g tGrid : ℕ → ℕ} {β L : ℝ} (hf : IsHolderSmooth (meanReward P) β L)
    {i : ℕ} (hi : 1 ≤ i) {v : BinCoord d g i} {obs : ObsVec d T} {k : Bool}
    (hanc : paperAncestorGoodEvent d T P g tGrid β L i v obs)
    (hpre : paperPreBatchArms d T g tGrid i v obs = {k}) :
    ∀ x ∈ binCell d g i v, optReward P x = meanReward P k x := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  induction m with
  | zero => rw [paperPreBatchArms_one] at hpre; simpa using congrArg Finset.card hpre
  | succ m ih =>
    let u := parentCoord d g (m + 1) v
    rw [paperPreBatchArms_succ] at hpre; rw [paperAncestorGoodEvent_succ] at hanc
    by_cases hpair : paperPreBatchArms d T g tGrid (m + 1) u obs = {true, false}
    · have hnk : (!k) ∉ underlineArms P g (m + 1) u β L := fun hm ↦ by
        have := (hpre ▸ (hanc.2 hpair).1) hm; cases k <;> simp at this
      rw [mem_underlineArms_iff] at hnk; push Not at hnk; rcases hnk with ⟨y, hy, hgap⟩
      have hL0 := ((isHolderSmooth_def (meanReward P) β L).mp hf).2.2.1.le
      have hw := Real.rpow_nonneg (binWidth_nonneg g (m + 1)) β
      have hy_lt := lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (two_mul_rpow_lt_c0Const β L d).le hw) hgap
      have hopt_y : optReward P y = meanReward P k y := by
        have hpos := lt_of_le_of_lt (mul_nonneg (by positivity) hw) hy_lt
        rw [optReward_def] at hpos ⊢
        rcases max_choice (meanReward P true y) (meanReward P false y) with hm | hm <;>
          cases k <;> simp only [Bool.not_true, Bool.not_false] at hpos ⊢ <;> linarith
      rw [hopt_y] at hy_lt; intro x hx; have hxu := binCell_subset_parent d g (m + 1) v hx
      have h1 := abs_le.mp (abs_sub_le_of_isHolderSmooth_of_mem_binCell hf k hxu hy)
      have h2 := abs_le.mp (abs_sub_le_of_isHolderSmooth_of_mem_binCell hf (!k) hxu hy)
      rw [optReward_def]; cases k <;> simp only [Bool.not_true, Bool.not_false] at hy_lt h2 ⊢
      · exact max_eq_right (by linarith [h1.1, h2.2])
      · exact max_eq_left (by linarith [h1.1, h2.2])
    · rcases (by decide : ∀ s : Finset Bool, s.Nonempty → s ≠ {true, false} → ∃ k', s = {k'}) _
        (paperBatchArms_nonempty d T g tGrid (m + 1) u obs).1 hpair with ⟨k', hk'⟩
      have hpost : paperPostBatchArms d T g tGrid (m + 1) u obs = {k'} := by
        simp [paperPostBatchArms_eq_seEliminate d T g tGrid (by omega) u obs, hk', seEliminate_def]
      obtain rfl : k' = k := by simpa using hpost.symm.trans hpre
      exact fun x hx ↦ ih (by omega) hanc.1 hk' x (binCell_subset_parent d g (m + 1) v hx)

/-- On `paperAncestorGoodEvent`, if `2 ≤ i` and both arms reach batch `i`, the reward gap
everywhere on `binCell d g i v` is bounded by `c1Const β L d * (binWidth g (i - 1)) ^ β`. -/
theorem sub_le_c1Const_of_paperAncestorGoodEvent {d T : ℕ} {P : ContextualBandit d}
    {g tGrid : ℕ → ℕ} {β L : ℝ} {i : ℕ} (hi : 2 ≤ i) {v : BinCoord d g i} {obs : ObsVec d T}
    (hanc : paperAncestorGoodEvent d T P g tGrid β L i v obs)
    (hpre : paperPreBatchArms d T g tGrid i v obs = {true, false}) :
    ∀ x ∈ binCell d g i v,
      |meanReward P true x - meanReward P false x| ≤ c1Const β L d * (binWidth g (i - 1)) ^ β := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 from rfl]; let u := parentCoord d g (m + 1) v
  rw [paperPreBatchArms_succ] at hpre; rw [paperAncestorGoodEvent_succ] at hanc
  have hsub_pre : ({true, false} : Finset Bool) ⊆
      paperPreBatchArms d T g tGrid (m + 1) u obs := by
    rw [← hpre, paperPostBatchArms_eq_seEliminate d T g tGrid (by omega) u obs]
    exact seEliminate_subset _ _ _
  have hpre_u : paperPreBatchArms d T g tGrid (m + 1) u obs = {true, false} := by
    ext k; cases k <;> simp [hsub_pre (by simp : true ∈ _), hsub_pre (by simp : false ∈ _)]
  have hover := (hanc.2 hpre_u).2; rw [hpre] at hover; intro x hx
  have hxu := binCell_subset_parent d g (m + 1) v hx
  have h1 := mem_overlineArms_iff.mp (hover (Finset.mem_insert_self true {false})) x hxu
  have h2 := mem_overlineArms_iff.mp (hover (Finset.mem_insert_of_mem
    (Finset.mem_singleton_self false))) x hxu
  rw [optReward_def] at h1 h2
  exact abs_le.mpr ⟨by linarith [le_max_right (meanReward P true x) (meanReward P false x)],
    by linarith [le_max_left (meanReward P true x) (meanReward P false x)]⟩

/-! ### Repaired Lemma 19 -/

/-- **Repaired Lemma 19** (`main.tex:3384–3389`): failure bound
`P(E ∩ \mathcal{G}_C ∩ \mathcal{A}_C^c) ≤ 4 m_{C, i}^\star / (T w_i^d)`. -/
theorem lemma_clean_event_2 {d M T : ℕ} (hT : 1 ≤ T) (P : ContextualBandit d)
    {β L : ℝ} (hf : IsHolderSmooth (meanReward P) β L) {g tGrid : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l)
    (hv : IsValidBatchGrid M T tGrid) {i : ℕ} (hi : i ∈ Finset.Icc 1 (M - 1))
    (v : BinCoord d g i) (hpos : 0 < P.covariateLaw.real (binCell d g i v))
    (hm_two : (2 : ℝ) ≤ (1 / 2 : ℝ) * mStar P tGrid i (binCell d g i v))
    (hlog_ge : 1 ≤ 2 * (T : ℝ) * (binWidth g i) ^ d)
    (hcal_low : ∀ τ : ℕ, (1 / 2 : ℝ) * mStar P tGrid i (binCell d g i v) ≤ (τ : ℝ) →
      (τ : ℝ) ≤ (3 / 2 : ℝ) * mStar P tGrid i (binCell d g i v) →
      c0Const β L d * (binWidth g i) ^ β ≤
        (7 / 4 : ℝ) * √(Real.log (2 * (T : ℝ) * (binWidth g i) ^ d) / (τ : ℝ)))
    (hcal_upp : ∀ τ : ℕ, (1 / 2 : ℝ) * mStar P tGrid i (binCell d g i v) ≤ (τ : ℝ) →
      (τ : ℝ) ≤ (3 / 2 : ℝ) * mStar P tGrid i (binCell d g i v) →
      (25 / 4 : ℝ) * √(Real.log (2 * (T : ℝ) * (binWidth g i) ^ d) / (τ : ℝ)) ≤
        (14 * L * (d : ℝ) ^ (β / 2) + 8) * (binWidth g i) ^ β) :
    ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)).real
      {p : PolicySeed T × SampleSpace d T |
        let obs := (runPolicy (paperBaSEDBPolicy d M T g hg tGrid) p.1 p.2).2
        cleanVisitEvent P M g tGrid obs ∧ paperAncestorGoodEvent d T P g tGrid β L i v obs ∧
          ¬ paperGoodElimEvent d T P g tGrid β L i v obs} ≤
      4 * mStar P tGrid i (binCell d g i v) / ((T : ℝ) * (binWidth g i) ^ d) := by
  let pol := paperBaSEDBPolicy d M T g hg tGrid; let μ := Measure.pi fun _ : Fin T ↦ roundLaw P
  let C := binCell d g i v; let tStart := tGrid (i - 1); let tEnd := tGrid i
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hiM : i ≤ M := by have := (Finset.mem_Icc.mp hi).2; omega
  have hrun_m := measurable_snd.comp (measurable_runPolicy pol)
  have hS_m : MeasurableSet {p : PolicySeed T × SampleSpace d T |
      let obs := (runPolicy pol p.1 p.2).2
      cleanVisitEvent P M g tGrid obs ∧ paperAncestorGoodEvent d T P g tGrid β L i v obs ∧
        ¬ paperGoodElimEvent d T P g tGrid β L i v obs} :=
    (hrun_m (measurableSet_cleanVisitEvent P M g tGrid)).inter
      ((hrun_m (measurableSet_paperAncestorGoodEvent d T P g tGrid β L i v)).inter
        (hrun_m (measurableSet_paperGoodElimEvent d T P g tGrid β L hi1 v)).compl)
  have hTw_pos := mul_pos (Nat.cast_pos.mpr hT) (pow_pos (binWidth_pos hg i) d)
  refine prod_measureReal_le_of_forall hS_m
    (div_nonneg (mul_nonneg (by norm_num) (mStar_nonneg P tGrid i C)) hTw_pos.le) fun seed ↦ ?_
  have hvis : ∀ obs : ObsVec d T, cleanVisitEvent P M g tGrid obs →
      (1 / 2 : ℝ) * mStar P tGrid i C ≤ (binVisitCount C tStart tEnd obs : ℝ) ∧
        (binVisitCount C tStart tEnd obs : ℝ) ≤ (3 / 2 : ℝ) * mStar P tGrid i C := fun obs hc ↦
    (cleanVisitEvent_def P M g tGrid obs).mp hc i
      (Finset.Icc_subset_Icc_right (Nat.sub_le M 1) hi) v
  let bad (k : Bool) : Set (SampleSpace d T) := {ω : SampleSpace d T |
    let obs := (runPolicy pol seed ω).2
    cleanVisitEvent P M g tGrid obs ∧ paperPreBatchArms d T g tGrid i v obs = {true, false} ∧
    √(Real.log (2 * (T : ℝ) * (binWidth g i) ^ d) /
      (2 * (binArmCount C tStart tEnd k obs : ℝ))) ≤
      |binEmpMean C tStart tEnd k obs - binCondMean P C k|}
  have hsub : {ω : SampleSpace d T | (seed, ω) ∈ {p : PolicySeed T × SampleSpace d T |
      let obs := (runPolicy pol p.1 p.2).2
      cleanVisitEvent P M g tGrid obs ∧ paperAncestorGoodEvent d T P g tGrid β L i v obs ∧
        ¬ paperGoodElimEvent d T P g tGrid β L i v obs}} ⊆ bad true ∪ bad false := by
    intro ω ⟨hE, _, hnot⟩; rw [paperGoodElimEvent_def, not_imp] at hnot
    rcases hnot with ⟨hpre, hfail⟩; dsimp only [pol] at hE hpre hfail
    let obs := (runPolicy (paperBaSEDBPolicy d M T g hg tGrid) seed ω).2
    have hrr := paperBaSEDBPolicy_roundRobin_of_preArms_eq_pair hg hv hi1 hiM v seed ω hpre
    have hfst := paperBaSEDBPolicy_obs_fst hg hv seed ω
    have hcnt := binArmCount_of_roundRobin C tStart tEnd obs fun t ht1 ht2 hxt ↦ by
      dsimp only [obs] at hxt ⊢; rw [hrr t ht1 ht2 (hfst t ▸ hxt), roundRobinStep_def, funext hfst]
    by_contra hno
    have hdev : ∀ k : Bool, |binEmpMean C tStart tEnd k obs - binCondMean P C k| <
        √(Real.log (2 * (T : ℝ) * (binWidth g i) ^ d) /
          (2 * (binArmCount C tStart tEnd k obs : ℝ))) := fun k ↦ by
      by_contra hge; push Not at hge
      cases k <;> [exact hno (Or.inr ⟨hE, hpre, hge⟩); exact hno (Or.inl ⟨hE, hpre, hge⟩)]
    let τ := binVisitCount C tStart tEnd obs
    have hτ_ge2 : 2 ≤ τ := by exact_mod_cast hm_two.trans (hvis _ hE).1
    have hτ_pos : (0 : ℝ) < τ := by exact_mod_cast (by omega : 0 < τ)
    have hcal_l := hcal_low τ (hvis _ hE).1 (hvis _ hE).2
    have hcal_u := hcal_upp τ (hvis _ hE).1 (hvis _ hE).2
    let s := √(Real.log (2 * (T : ℝ) * (binWidth g i) ^ d) / (τ : ℝ))
    have hrad_true : √(Real.log (2 * (T : ℝ) * (binWidth g i) ^ d) /
        (2 * (binArmCount C tStart tEnd true obs : ℝ))) ≤ s :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (Real.log_nonneg hlog_ge) hτ_pos (by
        rw [hcnt.1]; exact_mod_cast (by omega : τ ≤ 2 * ((τ + 1) / 2))))
    have hrad_false : √(Real.log (2 * (T : ℝ) * (binWidth g i) ^ d) /
        (2 * (binArmCount C tStart tEnd false obs : ℝ))) ≤ (5 / 4 : ℝ) * s := by
      have hn : (16 : ℝ) * (τ : ℝ) ≤ 25 * (2 * (binArmCount C tStart tEnd false obs : ℝ)) := by
        rw [hcnt.2]; exact_mod_cast (by omega : 16 * τ ≤ 25 * (2 * (τ / 2)))
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4), ← Real.sqrt_mul (sq_nonneg _)]
      refine Real.sqrt_le_sqrt ((div_le_div_of_nonneg_left (Real.log_nonneg hlog_ge)
        (by positivity) (by linarith : (16 / 25 : ℝ) * τ ≤ _)).trans_eq (by ring))
    have hdev_t := abs_lt.mp (hdev true); have hdev_f := abs_lt.mp (hdev false)
    have hU : paperUncertaintyLevel d τ T (binWidth g i) = 4 * s := by
      rw [paperUncertaintyLevel_def, ite_eq_right_iff.mpr fun h ↦ by omega]
    have hpost_eq : paperPostBatchArms d T g tGrid i v obs =
        seEliminate {true, false} (fun k ↦ binEmpMean C tStart tEnd k obs) (4 * s) := by
      rw [paperPostBatchArms_eq_seEliminate d T g tGrid hi1 v obs, hpre]
      exact congrArg (seEliminate {true, false} _) hU
    suffices hgood : underlineArms P g i v β L ⊆ paperPostBatchArms d T g tGrid i v obs ∧
        paperPostBatchArms d T g tGrid i v obs ⊆ overlineArms P g i v β L from hfail hgood
    rw [hpost_eq, seEliminate_pair (by positivity : 0 ≤ 4 * s)]
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [mem_underlineArms_iff] at hk
      have hint (b : Bool) : IntegrableOn (meanReward P b) C P.covariateLaw :=
        (Integrable.of_mem_Icc 0 1 (measurable_meanReward P b).aemeasurable
          (Filter.Eventually.of_forall (meanReward_mem_Icc P b))).integrableOn
      have hcond_le :
          binCondMean P C (!k) - binCondMean P C k ≤ c0Const β L d * (binWidth g i) ^ β := by
        have hC0 : P.covariateLaw.real C ≠ 0 := hpos.ne'
        rw [binCondMean_def, binCondMean_def]; simp only [hC0, ↓reduceIte]
        rw [← sub_div, ← integral_sub (hint (!k)) (hint k), div_le_iff₀ hpos]
        refine (setIntegral_mono_on ((hint (!k)).sub (hint k))
          (let _ := P.isProbabilityMeasure_covariateLaw
           (integrable_const (c0Const β L d * (binWidth g i) ^ β)).integrableOn)
          (measurableSet_binCell d g i v) fun x hx ↦ ?_).trans_eq (by simp [C, mul_comm])
        have hopt : meanReward P (!k) x ≤ optReward P x := by
          rw [optReward_def]; cases k <;> [exact le_max_left _ _; exact le_max_right _ _]
        dsimp only [Pi.sub_apply]; linarith [hk x hx]
      have hemp_gap :
          binEmpMean C tStart tEnd (!k) obs - binEmpMean C tStart tEnd k obs < 4 * s := by
        cases k <;> simp only [Bool.not_true, Bool.not_false] at hcond_le ⊢ <;> linarith
      cases k <;> split_ifs <;> simp <;>
        simp only [Bool.not_true, Bool.not_false] at hemp_gap <;> linarith
    · rw [mem_overlineArms_iff]
      have hemp_le :
          binEmpMean C tStart tEnd (!k) obs - binEmpMean C tStart tEnd k obs ≤ 4 * s := by
        cases k <;> split_ifs at hk <;> simp at hk <;>
          simp only [Bool.not_true, Bool.not_false] <;> linarith
      have hcond_lt : binCondMean P C (!k) - binCondMean P C k < (25 / 4 : ℝ) * s := by
        cases k <;> simp only [Bool.not_true, Bool.not_false] at hemp_le ⊢ <;> linarith
      intro x hx
      have h1 := abs_le.mp (abs_binCondMean_sub_meanReward_le P hf hpos k hx)
      have h2 := abs_le.mp (abs_binCondMean_sub_meanReward_le P hf hpos (!k) hx)
      have hdiff_le :
          meanReward P (!k) x - meanReward P k x ≤ c1Const β L d * (binWidth g i) ^ β := by
        rw [c1Const_def, c0Const_def]; linarith [h1.2, h2.1]
      have hL0 := ((isHolderSmooth_def (meanReward P) β L).mp hf).2.2.1.le
      have hc1_nn := mul_nonneg (c1Const_pos (β := β) hL0 d).le
        (Real.rpow_nonneg (binWidth_nonneg g i) β)
      rw [optReward_def, sub_le_iff_le_add]
      cases k <;> simp only [Bool.not_true, Bool.not_false] at hdiff_le ⊢ <;>
        exact max_le (by linarith) (by linarith)
  have hbad_le (k : Bool) : μ.real (bad k) ≤
      mStar P tGrid i C / ((T : ℝ) * (binWidth g i) ^ d) := by
    let VSet := (batchFinset tStart tEnd T).powerset.filter fun V ↦ 1 ≤ (armPullIdx V k).card
    let rad : Finset (Fin T) → ℝ := fun V ↦
      √(Real.log (2 * (T : ℝ) * (binWidth g i) ^ d) / (2 * ((armPullIdx V k).card : ℝ)))
    have hrr : ∀ ω ∈ bad k, ∀ t : Fin T, tStart ≤ t.val → t.val < tEnd →
        (ω t).1 ∈ C → (runPolicy pol seed ω).2 t = roundRobinStep C tStart ω t := fun ω hω ↦
      paperBaSEDBPolicy_roundRobin_of_preArms_eq_pair hg hv hi1 hiM v seed ω hω.2.1
    refine (roundRobin_empMean_dev_mStar_le P pol hv (paperBaSEDBPolicy_obs_fst hg hv) hi1 hiM v
      k seed (bad k) VSet (Finset.filter_subset _ _) (fun _ hV ↦ (Finset.mem_filter.mp hV).2)
      rad (fun _ _ ↦ by positivity) (B := 1 / ((T : ℝ) * (binWidth g i) ^ d)) (by positivity)
      (fun V hV ↦ ?_) hrr fun V hVP ω ⟨hωB, hωC⟩ ↦ ?_).trans_eq (by ring)
    · have hk1 : (0 : ℝ) < ((armPullIdx V k).card : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hV).2
      rw [Real.sq_sqrt (div_nonneg (Real.log_nonneg hlog_ge) (by positivity)),
        show -2 * ((armPullIdx V k).card : ℝ) * (Real.log (2 * (T : ℝ) * (binWidth g i) ^ d) /
          (2 * ((armPullIdx V k).card : ℝ))) = -Real.log (2 * (T : ℝ) * (binWidth g i) ^ d) by
          field_simp [hk1.ne'], Real.exp_neg, Real.exp_log (by linarith)]
      exact (by field_simp [hTw_pos.ne'] :
        2 * (2 * (T : ℝ) * (binWidth g i) ^ d)⁻¹ = 1 / ((T : ℝ) * (binWidth g i) ^ d)).le
    · have hres := roundRobin_binEmpMean_eq_of_mem_cylSet tStart tEnd C
        (runPolicy pol seed ω).2 ω V (Finset.mem_powerset.mp hVP) hωC (hrr ω hωB)
        (paperBaSEDBPolicy_obs_fst hg hv seed ω)
      have hV2 : 2 ≤ V.card := by
        have h1 : (2 : ℝ) ≤ (V.card : ℝ) := by
          rw [← hres.1]; exact hm_two.trans (hvis _ hωB.1).1
        exact_mod_cast h1
      have := card_armPullIdx_eq V
      exact ⟨Finset.mem_filter.mpr ⟨hVP, by cases k <;> omega⟩,
        by simpa [rad, (hres.2 k).1] using hωB.2.2⟩
  have hm_div := div_nonneg (mStar_nonneg P tGrid i C) hTw_pos.le
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  exact (by linarith [hbad_le true, hbad_le false] : μ.real (bad true) + μ.real (bad false) ≤
    4 * (mStar P tGrid i C / ((T : ℝ) * (binWidth g i) ^ d))).trans_eq (by rw [mul_div_assoc])

/-! ### Compiling counterexamples for `## Formalization Notes` -/

private noncomputable def unifInterval (b : ℝ) : Set (Fin 1 → ℝ) :=
  Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) b

private noncomputable def unifCovariateLaw (b : ℝ) : Measure (Fin 1 → ℝ) :=
  ENNReal.ofReal b⁻¹ • (volume : Measure (Fin 1 → ℝ)).restrict (unifInterval b)

private lemma isProbabilityMeasure_unifCovariateLaw {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (unifCovariateLaw b) := ⟨by
  rw [unifCovariateLaw, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, unifInterval, volume_pi, Measure.pi_pi, Fin.prod_univ_one, Real.volume_Icc,
    sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.mpr hb.le), inv_mul_cancel₀ hb.ne',
    ENNReal.ofReal_one]⟩

private lemma unifCovariateLaw_compl_unitCube {b : ℝ} (hb1 : b ≤ 1) :
    unifCovariateLaw b (unitCube 1)ᶜ = 0 := by
  have hsub : unifInterval b ⊆ unitCube 1 := fun x hx ↦ mem_unitCube_iff.mpr fun j ↦
    ⟨(hx j (Set.mem_univ j)).1, (hx j (Set.mem_univ j)).2.trans hb1⟩
  rw [unifCovariateLaw, smul_apply, smul_eq_mul, Measure.restrict_apply
    (measurableSet_unitCube 1).compl, Set.disjoint_iff_inter_eq_empty.mp
    (Set.disjoint_compl_left_iff_subset.mpr hsub), measure_empty, mul_zero]

private lemma hasBoundedDensity_unifCovariateLaw {b : ℝ} (hb0 : 3 / 5 ≤ b) (hb1 : b ≤ 1) :
    HasBoundedDensity (unifCovariateLaw b) (1 / 4) 4 := by
  have hb : 0 < b := by linarith
  have hsup : (unifCovariateLaw b).support ⊆ unifInterval b :=
    Measure.support_subset_of_isClosed (isClosed_set_pi fun _ _ ↦ isClosed_Icc) (ae_iff.mpr (by
      have hms : MeasurableSet (unifInterval b) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
      change (unifCovariateLaw b) (unifInterval b)ᶜ = 0
      rw [unifCovariateLaw, smul_apply, smul_eq_mul, Measure.restrict_apply hms.compl,
        Set.compl_inter_self, measure_empty, mul_zero]))
  rw [hasBoundedDensity_def]; refine ⟨by norm_num, by norm_num, fun x hx r ⟨hr0, hr1⟩ ↦ ?_⟩
  have hxI := hsup hx 0 (Set.mem_univ 0); let lo := max 0 (x 0 - r); let hi := min b (x 0 + r)
  have hlohi : lo ≤ hi :=
    max_le (le_min hb.le (by linarith [hxI.1])) (le_min (by linarith [hxI.2]) (by linarith))
  have hinter : Metric.closedBall x r ∩ unifInterval b =
      Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc lo hi := by
    ext y; simp only [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr0.le,
      Pi.sub_apply, Real.norm_eq_abs, abs_le, unifInterval, Set.mem_inter_iff, Set.mem_pi,
      Set.mem_univ, forall_true_left, Set.mem_Icc, Fin.forall_fin_one]
    exact ⟨fun ⟨_, h3, h4⟩ ↦ ⟨max_le h3 (by linarith), le_min h4 (by linarith)⟩, fun ⟨h1, h2⟩ ↦
      ⟨⟨by linarith [le_max_right 0 (x 0 - r)], by linarith [min_le_right b (x 0 + r)]⟩,
        (le_max_left _ _).trans h1, h2.trans (min_le_left _ _)⟩⟩
  rw [measureReal_def, unifCovariateLaw, smul_apply, smul_eq_mul,
    Measure.restrict_apply Metric.isClosed_closedBall.measurableSet, hinter, volume_pi,
    Measure.pi_pi, Fin.prod_univ_one, Real.volume_Icc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hb.le),
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hb.le) (sub_nonneg.mpr hlohi))]
  have hlen_low : b * r ≤ hi - lo := by
    have := mul_le_of_le_one_right hb.le hr1; have := mul_le_of_le_one_left hr0.le hb1
    refine le_sub_iff_add_le.mpr (le_min ?_ ?_) <;>
      (dsimp only [lo]
       rcases max_choice 0 (x 0 - r) with h | h <;> rw [h] <;> linarith [hxI.1, hxI.2])
  have hbinv : b⁻¹ ≤ 5 / 3 := by rw [inv_le_iff_one_le_mul₀ hb]; linarith
  refine ⟨(by rw [pow_one, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]; linarith :
      (1 / 4 : ℝ) * r ^ 1 ≤ b⁻¹ * (b * r)).trans
      (mul_le_mul_of_nonneg_left hlen_low (inv_nonneg.mpr hb.le)),
    (mul_le_mul hbinv (by linarith [min_le_right b (x 0 + r), le_max_right 0 (x 0 - r)] :
      hi - lo ≤ 2 * r) (sub_nonneg.mpr hlohi) (by norm_num)).trans (by rw [pow_one]; linarith)⟩

private noncomputable def constDetBandit (b r1 r2 : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hr1 : r1 ∈ Set.Icc (0 : ℝ) 1) (hr2 : r2 ∈ Set.Icc (0 : ℝ) 1) : ContextualBandit 1 where
  covariateLaw := unifCovariateLaw b
  rewardKernel := Kernel.const (Fin 1 → ℝ) (Measure.dirac (r1, r2))
  isProbabilityMeasure_covariateLaw := isProbabilityMeasure_unifCovariateLaw hb0
  support_covariateLaw := unifCovariateLaw_compl_unitCube hb1
  isMarkovKernel_rewardKernel := inferInstance
  support_rewardKernel := fun _ ↦ by
    rw [Kernel.const_apply, Measure.dirac_apply' _ (measurableSet_Icc.prod measurableSet_Icc).compl]
    simp [Set.mem_compl_iff, hr1.1, hr1.2, hr2.1, hr2.2]

private lemma meanReward_constDetBandit {b r1 r2 : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hr1 : r1 ∈ Set.Icc (0 : ℝ) 1) (hr2 : r2 ∈ Set.Icc (0 : ℝ) 1) (k : Bool) (x : Fin 1 → ℝ) :
    meanReward (constDetBandit b r1 r2 hb0 hb1 hr1 hr2) k x = if k then r1 else r2 := by
  rw [meanReward_def]; change ∫ y : ℝ × ℝ, (if k then y.1 else y.2) ∂(Measure.dirac (r1, r2)) = _
  rw [integral_dirac]

private lemma constDetBandit_mem_envClass {b r1 r2 δ₀ : ℝ} (hb0 : 3 / 5 ≤ b) (hb1 : b ≤ 1)
    (hr1 : r1 ∈ Set.Icc (0 : ℝ) 1) (hr2 : r2 ∈ Set.Icc (0 : ℝ) 1)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hgap : δ₀ < |r1 - r2|) :
    constDetBandit b r1 r2 (by linarith) hb1 hr1 hr2 ∈ envClass 1 1 1 (1 / 4) 4 δ₀ 1 ⊤ := by
  rw [mem_envClass_iff]; refine ⟨hasBoundedDensity_unifCovariateLaw hb0 hb1, ?_, ?_⟩
  · rw [isHolderSmooth_def]; refine ⟨zero_lt_one, le_rfl, zero_lt_one, fun k x _ x' _ ↦ ?_⟩
    simp only [meanReward_constDetBandit, sub_self, abs_zero, one_mul, Real.rpow_one, norm_nonneg]
  · rw [hasMargin_def]; refine ⟨hδ₀, zero_lt_one, fun δ hδ ↦ ?_⟩; rw [marginBound_top]
    simp only [meanReward_constDetBandit, ↓reduceIte, Bool.false_eq_true]
    rw [Set.eq_empty_of_forall_notMem (s := {x : Fin 1 → ℝ | 0 < |r1 - r2| ∧ |r1 - r2| ≤ δ})
      fun _ hx ↦ not_lt_of_ge hx.2 (lt_of_le_of_lt hδ.2 hgap), measureReal_empty]

/-- **Discrepancy counterexample 1** (`Lemma 18`, `main.tex:3313`): with `P_X` uniform on
`[0, 3/5]`, `M = T = 2`, `g _ = 2`, bin `[1/2, 1]` has `mStar = 1/6 < 2/3` and `cleanVisitEvent`
has probability `0`. -/
theorem exists_grazing_bin_clean_event_1_counterexample :
    ∃ (T M : ℕ) (P : ContextualBandit 1) (g tGrid : ℕ → ℕ) (hg : ∀ l, 1 ≤ g l),
      2 ≤ M ∧ M ≤ T ∧ IsValidBatchGrid M T tGrid ∧
      P ∈ envClass 1 1 1 (1 / 4) 4 (1 / 4) 1 ⊤ ∧
      (∃ i ∈ Finset.Icc 1 M, ∃ v : BinCoord 1 g i,
        0 < P.covariateLaw.real (binCell 1 g i v)) ∧
      ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)).real
        {p : PolicySeed T × SampleSpace 1 T | cleanVisitEvent P M g tGrid
          (runPolicy (paperBaSEDBPolicy 1 M T g hg tGrid) p.1 p.2).2} < 1 - 1 / (T : ℝ) := by
  let g : ℕ → ℕ := fun _ ↦ 2; have hg : ∀ l, 1 ≤ g l := fun _ ↦ by norm_num
  let tGrid : ℕ → ℕ := id
  have hv : IsValidBatchGrid 2 2 tGrid :=
    (isValidBatchGrid_def 2 2 tGrid).mpr ⟨rfl, rfl, fun b _ ↦ Nat.lt_succ_self b⟩
  let P := constDetBandit (3 / 5) (3 / 4) (1 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  let v : BinCoord 1 g 1 := fun _ ↦ ⟨1, by simp [g, gridSideCount_def]⟩
  have hcell : binCell 1 g 1 v ∩ unifInterval (3 / 5) =
      Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (1 / 2 : ℝ) (3 / 5) := by
    ext x; simp only [Set.mem_inter_iff, mem_binCell_iff, Fin.forall_fin_one, v,
      coordInterval_def, show gridSideCount g 1 = 2 by simp [gridSideCount_def, g], ↓reduceIte,
      unifInterval, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
    norm_num; exact ⟨fun ⟨⟨h1, _⟩, ⟨_, h2⟩⟩ ↦ ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by linarith⟩, ⟨by linarith, h2⟩⟩⟩
  have hmass : P.covariateLaw.real (binCell 1 g 1 v) = 1 / 6 := by
    rw [measureReal_def]; change (unifCovariateLaw (3 / 5) (binCell 1 g 1 v)).toReal = 1 / 6
    rw [unifCovariateLaw, smul_apply, smul_eq_mul, Measure.restrict_apply
      (measurableSet_binCell 1 g 1 v), hcell, volume_pi, Measure.pi_pi, Fin.prod_univ_one,
      Real.volume_Icc]; norm_num [← ENNReal.ofReal_mul]
  have hmStar : mStar P tGrid 1 (binCell 1 g 1 v) = 1 / 6 := by rw [mStar_def, hmass]; simp [tGrid]
  have hemp : {p : PolicySeed 2 × SampleSpace 1 2 | cleanVisitEvent P 2 g tGrid
      (runPolicy (paperBaSEDBPolicy 1 2 2 g hg tGrid) p.1 p.2).2} = ∅ :=
    Set.eq_empty_of_forall_notMem fun p hc ↦ by
      have hv1 := (cleanVisitEvent_def P 2 g tGrid _).mp hc 1 (by simp) v; rw [hmStar] at hv1
      set m := binVisitCount (binCell 1 g 1 v) (tGrid 0) (tGrid 1)
        (runPolicy (paperBaSEDBPolicy 1 2 2 g hg tGrid) p.1 p.2).2
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h] at hv1; norm_num at hv1
      · linarith [hv1.2, (by exact_mod_cast h : (1 : ℝ) ≤ m)]
  refine ⟨2, 2, P, g, tGrid, hg, le_rfl, le_rfl, hv, constDetBandit_mem_envClass (b := 3 / 5)
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ⟨1, by simp, v, by linarith⟩, by rw [hemp, measureReal_empty]; norm_num⟩

/-- **Discrepancy counterexample 2** (`Lemma 19`, `main.tex:3384`): uniform `[0, 1]` covariates,
deterministic reward `(3/4, 1/2)`, `T = 2^30, t_1 = 2^15` violates the `4 mStar / (T w_1)` failure
bound. -/
theorem exists_holder_bias_clean_event_2_counterexample :
    ∃ (T M : ℕ) (P : ContextualBandit 1) (g tGrid : ℕ → ℕ) (hg : ∀ l, 1 ≤ g l)
      (i : ℕ) (v : BinCoord 1 g i),
      2 ≤ M ∧ M ≤ T ∧ i ∈ Finset.Icc 1 (M - 1) ∧ IsValidBatchGrid M T tGrid ∧
      P ∈ envClass 1 1 1 (1 / 4) 4 (1 / 8) 1 ⊤ ∧
      0 < P.covariateLaw.real (binCell 1 g i v) ∧
      (2 : ℝ) ≤ (1 / 2 : ℝ) * mStar P tGrid i (binCell 1 g i v) ∧
      1 ≤ 2 * (T : ℝ) * (binWidth g i) ^ 1 ∧
      4 * mStar P tGrid i (binCell 1 g i v) / ((T : ℝ) * (binWidth g i) ^ 1) <
        ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)).real
          {p : PolicySeed T × SampleSpace 1 T |
            let obs := (runPolicy (paperBaSEDBPolicy 1 M T g hg tGrid) p.1 p.2).2
            cleanVisitEvent P M g tGrid obs ∧ paperAncestorGoodEvent 1 T P g tGrid 1 1 i v obs ∧
              ¬ paperGoodElimEvent 1 T P g tGrid 1 1 i v obs} := by
  let T : ℕ := 2 ^ 30; let t₁ : ℕ := 2 ^ 15; let g : ℕ → ℕ := fun _ ↦ 2
  have hg : ∀ l, 1 ≤ g l := fun _ ↦ by norm_num
  let tGrid : ℕ → ℕ := fun k ↦ if k = 0 then 0 else if k = 1 then t₁ else T
  have hv : IsValidBatchGrid 2 T tGrid := (isValidBatchGrid_def 2 T tGrid).mpr
    ⟨rfl, by simp [tGrid], fun b hb ↦ by
      rcases b with _ | b
      · simp [tGrid, t₁]
      · simp [tGrid, t₁, T, (by omega : b = 0)]⟩
  let P := constDetBandit 1 (3 / 4) (1 / 2) zero_lt_one le_rfl (by norm_num) (by norm_num)
  have hmass_cell (j : ℕ) (u : BinCoord 1 g j) :
      P.covariateLaw.real (binCell 1 g j u) = binWidth g j := by
    have hN : (0 : ℝ) < gridSideCount g j := Nat.cast_pos.mpr (one_le_gridSideCount hg j)
    have hsub : binCell 1 g j u ⊆ unifInterval 1 := fun x hx k _ ↦
      mem_unitCube_iff.mp (binCell_subset_unitCube 1 g j u hx) k
    rw [measureReal_def]; change (unifCovariateLaw 1 (binCell 1 g j u)).toReal = _
    rw [unifCovariateLaw, smul_apply, smul_eq_mul, Measure.restrict_apply
      (measurableSet_binCell 1 g j u), Set.inter_eq_self_of_subset_left hsub, binCell_def,
      volume_pi, Measure.pi_pi, Fin.prod_univ_one, coordInterval_def, inv_one,
      ENNReal.ofReal_one, one_mul, binWidth_def]
    split_ifs with hlast
    · have : (gridSideCount g j : ℝ) = (u 0).val + 1 := by exact_mod_cast hlast.symm
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ((div_le_one hN).mpr
        (by exact_mod_cast (u 0).isLt.le)))]; field_simp [hN.ne']; linarith
    · rw [Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr
        (div_le_div_of_nonneg_right (by linarith) hN.le))]; ring
  let v : BinCoord 1 g 1 := fun _ ↦ ⟨0, by simp [g, gridSideCount_def]⟩
  have hw1 : binWidth g 1 = 1 / 2 := by simp [binWidth_def, gridSideCount_def, g]
  have hm1 : mStar P tGrid 1 (binCell 1 g 1 v) = 2 ^ 14 := by
    rw [mStar_def, hmass_cell, hw1]; norm_num [tGrid, t₁]
  have hlog2_lt : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) h2e
  have hm_pos : ∀ j ∈ Finset.Icc 1 2, ∀ u : BinCoord 1 g j,
      0 < P.covariateLaw.real (binCell 1 g j u) →
      12 * Real.log (2 * (T : ℝ) ^ 2) ≤ mStar P tGrid j (binCell 1 g j u) := fun j hj u _ ↦ by
    have hlogT : 12 * Real.log (2 * (T : ℝ) ^ 2) < 732 := by
      rw [show (2 : ℝ) * (T : ℝ) ^ 2 = (2 : ℝ) ^ 61 by norm_num [T], Real.log_pow]
      norm_num; linarith
    rcases (by have := Finset.mem_Icc.mp hj; omega : j = 1 ∨ j = 2) with rfl | rfl <;>
      [rw [mStar_def, hmass_cell, hw1]; rw [mStar_def, hmass_cell, show binWidth g 2 = 1 / 4 by
        simp [binWidth_def, gridSideCount_def, g]]] <;> norm_num [tGrid, t₁, T] at hlogT ⊢ <;>
      linarith
  have hclean_prob := lemma_clean_event_1 (by norm_num : 1 ≤ T) P
    (paperBaSEDBPolicy 1 2 T g hg tGrid) hg hv (paperBaSEDBPolicy_obs_fst hg hv) hm_pos
  have hae_det : ∀ᵐ p ∂((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)),
      ∀ t : Fin T, (p.2 t).2 = (3 / 4, 1 / 2) :=
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_all_iff.mpr fun t ↦
      (measurePreserving_eval (fun _ : Fin T ↦ roundLaw P) t).quasiMeasurePreserving.ae (by
        rw [roundLaw_def, Measure.ae_compProd_iff
          (measurableSet_eq_fun measurable_snd measurable_const)]
        exact Filter.Eventually.of_forall fun _ ↦ ae_iff.mpr (by
          have hms : MeasurableSet {a : ℝ × ℝ | ¬a = (3 / 4, 1 / 2)} :=
            (measurableSet_eq_fun measurable_id measurable_const).compl
          change (Measure.dirac ((3 / 4 : ℝ), (1 / 2 : ℝ))) {a | ¬a = (3 / 4, 1 / 2)} = 0
          rw [Measure.dirac_apply' _ hms]; simp)))
  let pol := paperBaSEDBPolicy 1 2 T g hg tGrid
  have hclean_sub : ∀ᵐ p ∂((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)),
      p ∈ {p : PolicySeed T × SampleSpace 1 T |
        cleanVisitEvent P 2 g tGrid (runPolicy pol p.1 p.2).2} →
      p ∈ {p : PolicySeed T × SampleSpace 1 T | let obs := (runPolicy pol p.1 p.2).2
        cleanVisitEvent P 2 g tGrid obs ∧ paperAncestorGoodEvent 1 T P g tGrid 1 1 1 v obs ∧
          ¬ paperGoodElimEvent 1 T P g tGrid 1 1 1 v obs} := by
    filter_upwards [hae_det] with ⟨seed, ω⟩ hdet hclean
    refine ⟨hclean, paperAncestorGoodEvent_one 1 T P g tGrid 1 1 v _, fun hgood ↦ ?_⟩
    let obs := (runPolicy pol seed ω).2; have hpre := paperPreBatchArms_one 1 T g tGrid v obs
    have hfalse_p : false ∈ paperPostBatchArms 1 T g tGrid 1 v obs := (hgood hpre).1
      (mem_underlineArms_iff.mpr fun x _ ↦ by
        rw [optReward_def, meanReward_constDetBandit, meanReward_constDetBandit, c0Const_def, hw1]
        norm_num)
    let C := binCell 1 g 1 v; let τ := binVisitCount C (tGrid 0) (tGrid 1) obs
    have hτ_ge : (8192 : ℝ) ≤ (τ : ℝ) := by
      have := ((cleanVisitEvent_def P 2 g tGrid _).mp hclean 1 (by simp) v).1; rw [hm1] at this
      linarith
    have hτ_nat : 8192 ≤ τ := by exact_mod_cast hτ_ge
    have hrr := paperBaSEDBPolicy_roundRobin_of_preArms_eq_pair hg hv le_rfl (by norm_num) v
      seed ω hpre
    have hfst := paperBaSEDBPolicy_obs_fst hg hv seed ω
    have hcnt := binArmCount_of_roundRobin C (tGrid 0) (tGrid 1) obs fun t ht1 ht2 hxt ↦ by
      dsimp only [obs] at hxt ⊢; rw [hrr t ht1 ht2 (hfst t ▸ hxt), roundRobinStep_def, funext hfst]
    change binArmCount C (tGrid 0) (tGrid 1) true obs = (τ + 1) / 2 ∧
      binArmCount C (tGrid 0) (tGrid 1) false obs = τ / 2 at hcnt
    have hemp_eq (k : Bool) :
        binEmpMean C (tGrid 0) (tGrid 1) k obs = if k then 3 / 4 else 1 / 2 := by
      have hk0 : binArmCount C (tGrid 0) (tGrid 1) k obs ≠ 0 := by cases k <;> omega
      rw [binEmpMean_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk0, binRewardSum_def]
      have hsum : (∑ t : Fin T, if tGrid 0 ≤ t.val ∧ t.val < tGrid 1 ∧ (obs t).2.1 = k then
            C.indicator (fun _ ↦ (obs t).2.2) (obs t).1 else 0) =
          (if k then (3 / 4 : ℝ) else 1 / 2) * (binArmCount C (tGrid 0) (tGrid 1) k obs : ℝ) := by
        rw [binArmCount_def, Nat.cast_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        rcases hv.mem_batchIndex t with ⟨hb, ht1, ht2⟩
        have hs := runPolicy_paperBaSEDBPolicy_eq hg hv seed ω hb ht1 ht2; change obs t = _ at hs
        have hobs2 : (obs t).2.2 = if (obs t).2.1 then 3 / 4 else 1 / 2 := by
          rw [hs]
          have h1 : (ω t).2.1 = 3 / 4 := congrArg Prod.fst (hdet t)
          have h2 : (ω t).2.2 = 1 / 2 := congrArg Prod.snd (hdet t)
          dsimp only; rw [h1, h2]
        by_cases ht : tGrid 0 ≤ t.val ∧ t.val < tGrid 1 ∧ (obs t).2.1 = k
        · by_cases hxc : (obs t).1 ∈ C <;> simp [ht, hxc, hobs2]
        · simp [ht]
      rw [hsum, mul_div_cancel_right₀ _ (by exact_mod_cast hk0)]
    have hU_lt : paperUncertaintyLevel 1 τ T (binWidth g 1) < 1 / 4 := by
      rw [paperUncertaintyLevel_def, ite_eq_right_iff.mpr fun h ↦ by omega, hw1]
      have hlt30 : ((30 : ℕ) : ℝ) * Real.log 2 < 30 := by norm_num; linarith
      have harg : Real.log (2 * (T : ℝ) * (1 / 2 : ℝ) ^ 1) / (τ : ℝ) < (1 / 16 : ℝ) ^ 2 := by
        rw [show 2 * (T : ℝ) * (1 / 2 : ℝ) ^ 1 = (2 : ℝ) ^ 30 by norm_num [T], Real.log_pow]
        exact (div_lt_div_of_pos_right hlt30 (by linarith)).trans_le
          ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hτ_ge).trans (by norm_num))
      linarith [(Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 16)).mpr harg]
    rw [paperPostBatchArms_eq_seEliminate 1 T g tGrid le_rfl v obs, hpre,
      seEliminate_pair (paperUncertaintyLevel_nonneg 1 τ T (binWidth g 1)), Nat.sub_self,
      hemp_eq true, hemp_eq false] at hfalse_p
    simp only [↓reduceIte, Bool.false_eq_true] at hfalse_p
    split_ifs at hfalse_p <;> [exact absurd hfalse_p (by decide); linarith; linarith]
  refine ⟨T, 2, P, g, tGrid, hg, 1, v, le_rfl, by norm_num [T], by simp, hv,
    constDetBandit_mem_envClass (b := 1) (by norm_num) le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    by rw [hmass_cell, hw1]; norm_num, by rw [hm1]; norm_num, by rw [hw1]; norm_num [T], ?_⟩
  rw [hm1, hw1]; refine (by norm_num [T] : 4 * (2 ^ 14 : ℝ) / ((T : ℝ) * (1 / 2 : ℝ) ^ 1) <
    1 - 1 / (T : ℝ)).trans_le (hclean_prob.trans ?_)
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hclean_sub)

/-- **Asymptotic non-vacuity witness for repaired Lemma 19 (`lemma_clean_event_2`)**: for every
`T₀ : ℕ`, there exist `T ≥ T₀`, `M = 2`, a valid batch grid `tGrid`, an environment `P` in
`envClass 1 1 1 (1 / 4) 4 (1 / 8) 1 ⊤`, and a bin `(1, v)` satisfying all calibration and
sample-size hypotheses of `lemma_clean_event_2` simultaneously. -/
theorem exists_lemma_clean_event_2_witness (T₀ : ℕ) :
    ∃ (T M : ℕ) (P : ContextualBandit 1) (g tGrid : ℕ → ℕ) (_hg : ∀ l, 1 ≤ g l)
      (i : ℕ) (v : BinCoord 1 g i),
      T₀ ≤ T ∧ 2 ≤ M ∧ M ≤ T ∧ IsValidBatchGrid M T tGrid ∧
      i ∈ Finset.Icc 1 (M - 1) ∧
      P ∈ envClass 1 1 1 (1 / 4) 4 (1 / 8) 1 ⊤ ∧
      0 < P.covariateLaw.real (binCell 1 g i v) ∧
      (2 : ℝ) ≤ (1 / 2 : ℝ) * mStar P tGrid i (binCell 1 g i v) ∧
      1 ≤ 2 * (T : ℝ) * (binWidth g i) ^ 1 ∧
      (∀ τ : ℕ, (1 / 2 : ℝ) * mStar P tGrid i (binCell 1 g i v) ≤ (τ : ℝ) →
        (τ : ℝ) ≤ (3 / 2 : ℝ) * mStar P tGrid i (binCell 1 g i v) →
        c0Const 1 1 1 * (binWidth g i) ^ (1 : ℝ) ≤
          (7 / 4 : ℝ) * √(Real.log (2 * (T : ℝ) * (binWidth g i) ^ 1) / (τ : ℝ))) ∧
      (∀ τ : ℕ, (1 / 2 : ℝ) * mStar P tGrid i (binCell 1 g i v) ≤ (τ : ℝ) →
        (τ : ℝ) ≤ (3 / 2 : ℝ) * mStar P tGrid i (binCell 1 g i v) →
        (25 / 4 : ℝ) * √(Real.log (2 * (T : ℝ) * (binWidth g i) ^ 1) / (τ : ℝ)) ≤
          (14 * 1 * ((1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) + 8) * (binWidth g i) ^ (1 : ℝ)) := by
  let k : ℕ := max T₀ 20
  let T : ℕ := 2 ^ k
  let g : ℕ → ℕ := fun _ ↦ 2
  have hg : ∀ l, 1 ≤ g l := fun _ ↦ by norm_num
  let tGrid : ℕ → ℕ := fun j ↦ if j = 0 then 0 else if j = 1 then k else T
  have hk20 : 20 ≤ k := le_max_right T₀ 20
  have hk_lt_T : k < T := Nat.lt_pow_self (by norm_num : 1 < 2)
  have hT0 : T₀ ≤ T := (le_max_left T₀ 20).trans hk_lt_T.le
  have h2T : 2 ≤ T := by omega
  have hv : IsValidBatchGrid 2 T tGrid := (isValidBatchGrid_def 2 T tGrid).mpr
    ⟨rfl, by simp [tGrid], fun b hb ↦ by
      rcases b with _ | b
      · simpa [tGrid] using (by omega : 0 < k)
      · simpa [tGrid, (by omega : b = 0)] using hk_lt_T⟩
  let P := constDetBandit 1 (3 / 4) (1 / 2) zero_lt_one le_rfl (by norm_num) (by norm_num)
  let v : BinCoord 1 g 1 := fun _ ↦ ⟨0, by simp [g, gridSideCount_def]⟩
  have hw1 : binWidth g 1 = 1 / 2 := by simp [binWidth_def, gridSideCount_def, g]
  have hcell : binCell 1 g 1 v ∩ unifInterval 1 =
      Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ico (0 : ℝ) (1 / 2) := by
    ext x; simp only [Set.mem_inter_iff, mem_binCell_iff, Fin.forall_fin_one, v,
      coordInterval_def, show gridSideCount g 1 = 2 by simp [gridSideCount_def, g],
      unifInterval, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc, Set.mem_Ico]
    norm_num; exact fun h1 h2 ↦ ⟨h1, by linarith⟩
  have hmass : P.covariateLaw.real (binCell 1 g 1 v) = 1 / 2 := by
    rw [measureReal_def]; change (unifCovariateLaw 1 (binCell 1 g 1 v)).toReal = 1 / 2
    rw [unifCovariateLaw, smul_apply, smul_eq_mul, Measure.restrict_apply
      (measurableSet_binCell 1 g 1 v), hcell, volume_pi, Measure.pi_pi, Fin.prod_univ_one,
      Real.volume_Ico, inv_one, ENNReal.ofReal_one, one_mul, sub_zero,
      ENNReal.toReal_ofReal (by norm_num)]
  have hm1 : mStar P tGrid 1 (binCell 1 g 1 v) = (k : ℝ) / 2 := by
    rw [mStar_def, hmass]; simp [tGrid]; ring
  have hk20_r : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk20
  have harg_eq : 2 * (T : ℝ) * (binWidth g 1) ^ 1 = (2 : ℝ) ^ k := by
    rw [hw1]; push_cast [T]; ring
  have hlog_eq : Real.log (2 * (T : ℝ) * (binWidth g 1) ^ 1) = (k : ℝ) * Real.log 2 := by
    rw [harg_eq, Real.log_pow]
  refine ⟨T, 2, P, g, tGrid, hg, 1, v, hT0, le_rfl, h2T, hv, by simp,
    constDetBandit_mem_envClass (b := 1) (by norm_num) le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    by rw [hmass]; norm_num, by rw [hm1]; linarith,
    by rw [harg_eq]; exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2), ?_, ?_⟩
  · intro τ hτ_lo hτ_hi
    rw [hm1] at hτ_lo hτ_hi
    have hτ_pos : (0 : ℝ) < (τ : ℝ) := by linarith
    have hc0 : c0Const 1 1 1 * (binWidth g 1) ^ (1 : ℝ) = 3 / 2 := by
      rw [c0Const_def, hw1, Nat.cast_one, Real.one_rpow, Real.rpow_one]; norm_num
    rw [hc0, hlog_eq]
    have hsq : (6 / 7 : ℝ) ^ 2 ≤ (k : ℝ) * Real.log 2 / (τ : ℝ) := by
      rw [le_div_iff₀ hτ_pos]
      nlinarith [Real.log_two_gt_d9]
    have hrt : (6 / 7 : ℝ) ≤ √((k : ℝ) * Real.log 2 / (τ : ℝ)) :=
      (Real.le_sqrt' (by norm_num : (0 : ℝ) < 6 / 7)).mpr hsq
    linarith
  · intro τ hτ_lo hτ_hi
    rw [hm1] at hτ_lo hτ_hi
    have hτ_pos : (0 : ℝ) < (τ : ℝ) := by linarith
    have hrhs : (14 * 1 * ((1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) + 8) * (binWidth g 1) ^ (1 : ℝ) = 11 := by
      rw [hw1, Nat.cast_one, Real.one_rpow, Real.rpow_one]; norm_num
    rw [hrhs, hlog_eq]
    have hsq : (k : ℝ) * Real.log 2 / (τ : ℝ) ≤ (44 / 25 : ℝ) ^ 2 := by
      rw [div_le_iff₀ hτ_pos]
      nlinarith [Real.log_two_lt_d9]
    have hrt : √((k : ℝ) * Real.log 2 / (τ : ℝ)) ≤ 44 / 25 :=
      (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 44 / 25)).mpr hsq
    linarith

end Papers.arxiv_2511_03708
