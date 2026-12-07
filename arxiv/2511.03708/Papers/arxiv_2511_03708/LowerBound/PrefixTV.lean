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

public import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import Papers.arxiv_2511_03708.LowerBound.HardInstances

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Prefix Causality, Bad-Batch Partition, Single-Bin TV, and Step 3 Le Cam Localization

Formalizes adaptive grid validity (`runPolicy_grid_zero`, `runPolicy_grid_last`,
`runPolicy_grid_strictMono`), prefix causality (`runPolicy_prefix_eq`, `runPolicy_arm_eq`), the
disjoint bad-batch partition `badBatchEvent`, the single-bin KL/TV bound
(`probTvDist_prefixSampleLaw_hardBandit_le`), and Step 3 Le Cam localization
(`step3_leCam_microBall_lower_bound`).

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):
- Section 5.1, Section 5.3 Steps 3–4, Appendix A.4, and Appendix C.2.
-/

public section

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_03708

/-! ### Prefix causality and valid adaptive grids -/

section PrefixCausality

private def foldPolicy {d M T : ℕ} (pol : BatchedPolicy d M T) (seed : PolicySeed T)
    (ω : SampleSpace d T) (k : ℕ) (hk : k ≤ M) : (Fin (M + 1) → ℕ) × ObsVec d T :=
  Fin.foldl k (fun st (b : Fin k) ↦ batchStep pol seed ω ⟨b.val, lt_of_lt_of_le b.isLt hk⟩ st)
    (fun _ ↦ 0, fun _ ↦ (0, false, 0))

private theorem foldPolicy_zero {d M T : ℕ} (pol : BatchedPolicy d M T) (seed : PolicySeed T)
    (ω : SampleSpace d T) :
    foldPolicy pol seed ω 0 (Nat.zero_le M) = (fun _ ↦ 0, fun _ ↦ (0, false, 0)) :=
  Fin.foldl_zero _ _

private theorem foldPolicy_succ {d M T : ℕ} (pol : BatchedPolicy d M T) (seed : PolicySeed T)
    (ω : SampleSpace d T) {k : ℕ} (hk : k + 1 ≤ M) : foldPolicy pol seed ω (k + 1) hk =
      batchStep pol seed ω ⟨k, hk⟩ (foldPolicy pol seed ω k (Nat.le_of_succ_le hk)) :=
  Fin.foldl_succ_last _ _

private def stepEnd {d M T : ℕ} (pol : BatchedPolicy d M T) (seed : PolicySeed T) (b : Fin M)
    (prev : ℕ) (obs : ObsVec d T) : ℕ :=
  if b.val + 1 = M then T
  else min (T - (M - 1 - b.val)) (max (prev + 1) (pol.nextEnd b seed (maskObs prev obs)))

private theorem stepEnd_lt {d M T : ℕ} (hMT : M ≤ T) (pol : BatchedPolicy d M T)
    (seed : PolicySeed T) (b : Fin M) {prev : ℕ} (hprev : prev ≤ T - (M - b.val))
    (obs : ObsVec d T) : prev < stepEnd pol seed b prev obs := by
  dsimp only [stepEnd]; split_ifs
  · omega
  · exact lt_min (by omega) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))

private theorem stepEnd_le {d M T : ℕ} (pol : BatchedPolicy d M T) (seed : PolicySeed T)
    (b : Fin M) (prev : ℕ) (obs : ObsVec d T) :
    stepEnd pol seed b prev obs ≤ T - (M - (b.val + 1)) := by
  dsimp only [stepEnd]; split_ifs <;> [omega; exact (min_le_left _ _).trans (by omega)]

private def batchObs {d M T : ℕ} (pol : BatchedPolicy d M T) (seed : PolicySeed T)
    (ω : SampleSpace d T) (prev tNext : ℕ) (obs : ObsVec d T) : ObsVec d T :=
  fun ℓ ↦ if prev ≤ ℓ.val ∧ ℓ.val < tNext then
    let a := pol.chooseArm ℓ seed (maskCtx ℓ fun s ↦ (ω s).1) (maskObs prev obs)
    ((ω ℓ).1, a, if a then (ω ℓ).2.1 else (ω ℓ).2.2) else obs ℓ

private theorem batchStep_eq {d M T : ℕ} (pol : BatchedPolicy d M T) (seed : PolicySeed T)
    (ω : SampleSpace d T) (b : Fin M) (st : (Fin (M + 1) → ℕ) × ObsVec d T) :
    batchStep pol seed ω b st =
      let prev := st.1 b.castSucc; let tNext := stepEnd pol seed b prev st.2
      (Function.update st.1 b.succ tNext, batchObs pol seed ω prev tNext st.2) := rfl

private theorem maskObs_apply {d T : ℕ} (k : ℕ) (v : ObsVec d T) (ℓ : Fin T) :
    maskObs k v ℓ = if ℓ.val < k then v ℓ else (0, false, 0) := rfl

private theorem maskCtx_apply {d T : ℕ} (t : Fin T) (X : Fin T → Fin d → ℝ) (ℓ : Fin T) :
    maskCtx t X ℓ = if ℓ ≤ t then X ℓ else 0 := rfl

private theorem foldPolicy_grid_inv {d M T : ℕ} (hMT : M ≤ T) (pol : BatchedPolicy d M T)
    (seed : PolicySeed T) (ω : SampleSpace d T) (k : ℕ) (hk : k ≤ M) :
    let st := foldPolicy pol seed ω k hk
    (∀ j : Fin (M + 1), j.val ≤ k → st.1 j ≤ T - (M - j.val)) ∧
    (∀ b : Fin M, b.val < k → st.1 b.castSucc < st.1 b.succ) ∧
    (∀ i j : Fin (M + 1), i ≤ j → j.val ≤ k → st.1 i ≤ st.1 j) ∧
    (∀ b : Fin M, b.val < k → ∀ t : Fin T, st.1 b.castSucc ≤ t.val → t.val < st.1 b.succ →
      (st.2 t).2.1 = pol.chooseArm t seed (maskCtx t fun s ↦ (ω s).1)
        (maskObs (st.1 b.castSucc) st.2)) := by
  induction k with
  | zero =>
    rw [foldPolicy_zero]; exact ⟨fun _ _ ↦ Nat.zero_le _, fun _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ ↦ le_rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨hbd_k, hlt_k, hmono_k, hobs_k⟩
    let st := foldPolicy pol seed ω k (Nat.le_of_succ_le hk); let bk : Fin M := ⟨k, hk⟩
    let prev := st.1 bk.castSucc; let tNext := stepEnd pol seed bk prev st.2
    let grid' := Function.update st.1 bk.succ tNext; let obs' := batchObs pol seed ω prev tNext st.2
    have hlt_step : prev < tNext :=
      stepEnd_lt hMT pol seed bk (by simpa [prev, st, bk] using hbd_k bk.castSucc) st.2
    have htNext_bd : tNext ≤ T - (M - (k + 1)) := stepEnd_le pol seed bk prev st.2
    have hmask_eq (b : Fin M) (hb : b.val ≤ k) :
        maskObs (st.1 b.castSucc) obs' = maskObs (st.1 b.castSucc) st.2 := funext fun ℓ ↦ by
      rw [maskObs_apply, maskObs_apply]; by_cases hℓ : ℓ.val < st.1 b.castSucc
      · have hle : st.1 b.castSucc ≤ prev := hmono_k _ _ (Fin.le_def.2 hb) le_rfl
        simp [hℓ, obs', batchObs, show ¬ (prev ≤ ℓ.val ∧ ℓ.val < tNext) by omega]
      · simp [hℓ]
    have hst : foldPolicy pol seed ω (k + 1) hk = (grid', obs') := by
      rw [foldPolicy_succ, batchStep_eq]
    dsimp only; rw [hst]; dsimp only
    refine ⟨fun j hj ↦ ?_, fun b hb ↦ ?_, fun i j hij hj ↦ ?_, fun b hb t ht1 ht2 ↦ ?_⟩
    · dsimp only [grid']; rw [Function.update_apply]; split_ifs with hjb
      · subst hjb; simpa [bk] using htNext_bd
      · exact hbd_k j (by have : j.val ≠ k + 1 := fun h ↦ hjb (Fin.ext h); omega)
    · dsimp only [grid']; rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp [bk]; omega)),
        Function.update_apply]; split_ifs with h2
      · obtain rfl : b = bk := Fin.ext (by simpa [bk] using congrArg Fin.val h2); exact hlt_step
      · exact hlt_k b (by have : b.val + 1 ≠ k + 1 := fun h ↦ h2 (Fin.ext h); omega)
    · dsimp only [grid']; simp only [Function.update_apply]
      by_cases hi : i = bk.succ <;> by_cases hj' : j = bk.succ <;> simp only [hi, hj', ↓reduceIte]
      · exact le_rfl
      · have h1 := Fin.le_def.1 hij; have : j.val ≠ k + 1 := fun h ↦ hj' (Fin.ext h)
        simp [hi, bk] at h1; omega
      · have h1 := Fin.le_def.1 hij; rw [hj'] at h1; have : i.val ≠ k + 1 := fun h ↦ hi (Fin.ext h)
        exact (hmono_k i bk.castSucc (Fin.le_def.2 (by
          change i.val ≤ k + 1 at h1; change i.val ≤ k; omega)) le_rfl).trans hlt_step.le
      · exact hmono_k i j hij (by have : j.val ≠ k + 1 := fun h ↦ hj' (Fin.ext h); omega)
    · change grid' b.castSucc ≤ t.val at ht1; change t.val < grid' b.succ at ht2
      dsimp only [grid'] at ht1 ht2 ⊢
      rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp [bk]; omega))] at ht1 ⊢
      rw [hmask_eq b (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | hEq
      · rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp [bk]; omega))] at ht2
        have hle : st.1 b.succ ≤ prev :=
          hmono_k b.succ bk.castSucc (Fin.le_def.2 (by simp [bk]; omega)) (by simp [bk])
        dsimp only [obs', batchObs]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
        exact hobs_k b hlt t ht1 ht2
      · obtain rfl : b = bk := Fin.ext hEq; rw [Function.update_self] at ht2
        dsimp only [obs', batchObs]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht1, ht2⟩ h]

theorem runPolicy_grid_zero {d M T : ℕ} (pol : BatchedPolicy d M T) (seed : PolicySeed T)
    (ω : SampleSpace d T) : (runPolicy pol seed ω).1 0 = 0 := by
  suffices ∀ (k : ℕ) (hk : k ≤ M), (foldPolicy pol seed ω k hk).1 0 = 0 from this M le_rfl
  intro k hk; induction k with
  | zero => rw [foldPolicy_zero]
  | succ k ih =>
    rw [foldPolicy_succ, batchStep_eq]; dsimp only
    rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]; exact ih (Nat.le_of_succ_le hk)

theorem runPolicy_grid_last {d M T : ℕ} (hM : 1 ≤ M) (pol : BatchedPolicy d M T)
    (seed : PolicySeed T) (ω : SampleSpace d T) : (runPolicy pol seed ω).1 (Fin.last M) = T := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  change (foldPolicy pol seed ω (m + 1) le_rfl).1 (Fin.last (m + 1)) = T
  rw [foldPolicy_succ, batchStep_eq]; dsimp only
  rw [show (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).succ = Fin.last (m + 1) from Fin.ext (by simp),
    Function.update_self]; simp [stepEnd]

theorem runPolicy_grid_strictMono {d M T : ℕ} (hMT : M ≤ T) (pol : BatchedPolicy d M T)
    (seed : PolicySeed T) (ω : SampleSpace d T) : StrictMono (runPolicy pol seed ω).1 :=
  Fin.strictMono_iff_lt_succ.2 fun b ↦ (foldPolicy_grid_inv hMT pol seed ω M le_rfl).2.1 b b.isLt

theorem runPolicy_arm_eq {d M T : ℕ} (hMT : M ≤ T) (pol : BatchedPolicy d M T)
    (seed : PolicySeed T) (ω : SampleSpace d T) (k : Fin M) {t : Fin T}
    (ht1 : (runPolicy pol seed ω).1 k.castSucc ≤ t.val)
    (ht2 : t.val < (runPolicy pol seed ω).1 k.succ) :
    ((runPolicy pol seed ω).2 t).2.1 = pol.chooseArm t seed (maskCtx t fun s ↦ (ω s).1)
      (maskObs ((runPolicy pol seed ω).1 k.castSucc) (runPolicy pol seed ω).2) :=
  (foldPolicy_grid_inv hMT pol seed ω M le_rfl).2.2.2 k k.isLt t ht1 ht2

/-- Extend a length-`n` prefix sample to `SampleSpace d T` by padding `(0, 0, 0)` on `t ≥ n`. -/
def extendPrefix {d T : ℕ} (n : ℕ) (ωp : Fin n → (Fin d → ℝ) × ℝ × ℝ) : SampleSpace d T :=
  fun t ↦ if ht : t.val < n then ωp ⟨t.val, ht⟩ else (0, 0, 0)

theorem extendPrefix_def {d T : ℕ} (n : ℕ) (ωp : Fin n → (Fin d → ℝ) × ℝ × ℝ) :
    extendPrefix (T := T) n ωp = fun t ↦ if ht : t.val < n then ωp ⟨t.val, ht⟩ else (0, 0, 0) :=
  by rfl

@[simp, grind =]
theorem extendPrefix_apply_lt {d T : ℕ} (n : ℕ) (ωp : Fin n → (Fin d → ℝ) × ℝ × ℝ)
    {t : Fin T} (ht : t.val < n) : extendPrefix n ωp t = ωp ⟨t.val, ht⟩ := by
  rw [extendPrefix_def]; simp [ht]

@[simp, grind =]
theorem extendPrefix_apply_ge {d T : ℕ} (n : ℕ) (ωp : Fin n → (Fin d → ℝ) × ℝ × ℝ)
    {t : Fin T} (ht : n ≤ t.val) : extendPrefix n ωp t = (0, 0, 0) := by
  rw [extendPrefix_def]; simp [Nat.not_lt.mpr ht]

theorem measurable_extendPrefix {d T : ℕ} (n : ℕ) :
    Measurable (extendPrefix (d := d) (T := T) n) := Measurable.of_eval fun t ↦ by
  by_cases ht : t.val < n
  · simp only [extendPrefix_def, ht, ↓reduceDIte]
    exact measurable_pi_apply _
  · simp only [extendPrefix_def, ht, ↓reduceDIte]
    exact measurable_const

/-- Truncate `SampleSpace d T` to its first `n` coordinates (padding `0` if `n > T`). -/
def truncPrefix {d T : ℕ} (n : ℕ) (ω : SampleSpace d T) : Fin n → (Fin d → ℝ) × ℝ × ℝ :=
  fun t ↦ if ht : t.val < T then ω ⟨t.val, ht⟩ else (0, 0, 0)

theorem truncPrefix_def {d T : ℕ} (n : ℕ) (ω : SampleSpace d T) :
    truncPrefix n ω = fun t ↦ if ht : t.val < T then ω ⟨t.val, ht⟩ else (0, 0, 0) := by rfl

theorem measurable_truncPrefix {d T : ℕ} (n : ℕ) :
    Measurable (truncPrefix (d := d) (T := T) n) := Measurable.of_eval fun t ↦ by
  by_cases ht : t.val < T
  · simp only [truncPrefix_def, ht, ↓reduceDIte]
    exact measurable_pi_apply _
  · simp only [truncPrefix_def, ht, ↓reduceDIte]
    exact measurable_const

@[grind =]
theorem extendPrefix_truncPrefix_apply_lt {d T : ℕ} (n : ℕ) (ω : SampleSpace d T)
    {t : Fin T} (ht : t.val < n) : extendPrefix n (truncPrefix n ω) t = ω t := by
  rw [extendPrefix_apply_lt n _ ht, truncPrefix_def]; simp [t.isLt]

private theorem foldPolicy_prefix_inv {d M T : ℕ} (hMT : M ≤ T) (pol : BatchedPolicy d M T)
    (n : ℕ) (seed : PolicySeed T) {ω₁ ω₂ : SampleSpace d T}
    (hω : ∀ t : Fin T, t.val < n → ω₁ t = ω₂ t) (k : ℕ) (hk : k ≤ M) :
    let st₁ := foldPolicy pol seed ω₁ k hk; let st₂ := foldPolicy pol seed ω₂ k hk
    (∀ j : Fin (M + 1), j.val ≤ k →
      ((st₁.1 j ≤ n ↔ st₂.1 j ≤ n) ∧ (st₁.1 j ≤ n → st₁.1 j = st₂.1 j))) ∧
    (∀ b : Fin M, b.val < k → st₁.1 b.castSucc ≤ n → st₁.1 b.succ = st₂.1 b.succ) ∧
    (∀ ℓ : Fin T, ℓ.val < n → st₁.2 ℓ = st₂.2 ℓ) := by
  induction k with
  | zero =>
    rw [foldPolicy_zero, foldPolicy_zero]
    exact ⟨fun _ _ ↦ ⟨Iff.rfl, fun _ ↦ rfl⟩, fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨hg_k, hs_k, ho_k⟩
    let st₁ := foldPolicy pol seed ω₁ k (Nat.le_of_succ_le hk)
    let st₂ := foldPolicy pol seed ω₂ k (Nat.le_of_succ_le hk)
    let bk : Fin M := ⟨k, hk⟩; let prev₁ := st₁.1 bk.castSucc; let prev₂ := st₂.1 bk.castSucc
    let tNext₁ := stepEnd pol seed bk prev₁ st₁.2; let tNext₂ := stepEnd pol seed bk prev₂ st₂.2
    let grid₁ := Function.update st₁.1 bk.succ tNext₁
    let grid₂ := Function.update st₂.1 bk.succ tNext₂
    let obs₁ := batchObs pol seed ω₁ prev₁ tNext₁ st₁.2
    let obs₂ := batchObs pol seed ω₂ prev₂ tNext₂ st₂.2
    have hst₁ : foldPolicy pol seed ω₁ (k + 1) hk = (grid₁, obs₁) := by
      rw [foldPolicy_succ, batchStep_eq]
    have hst₂ : foldPolicy pol seed ω₂ (k + 1) hk = (grid₂, obs₂) := by
      rw [foldPolicy_succ, batchStep_eq]
    have hlt₁ : prev₁ < tNext₁ := stepEnd_lt hMT pol seed bk (by simpa [prev₁, st₁, bk] using
      (foldPolicy_grid_inv hMT pol seed ω₁ k (Nat.le_of_succ_le hk)).1 bk.castSucc) st₁.2
    have hlt₂ : prev₂ < tNext₂ := stepEnd_lt hMT pol seed bk (by simpa [prev₂, st₂, bk] using
      (foldPolicy_grid_inv hMT pol seed ω₂ k (Nat.le_of_succ_le hk)).1 bk.castSucc) st₂.2
    have hprev : (prev₁ ≤ n ↔ prev₂ ≤ n) ∧ (prev₁ ≤ n → prev₁ = prev₂) :=
      hg_k bk.castSucc (by simp [bk])
    have hmask (hpre : prev₁ ≤ n) : maskObs prev₁ st₁.2 = maskObs prev₂ st₂.2 := by
      rw [← hprev.2 hpre]; refine funext fun s ↦ ?_; rw [maskObs_apply, maskObs_apply]
      by_cases hs : s.val < prev₁ <;> [rw [ho_k s (lt_of_lt_of_le hs hpre)]; simp [hs]]
    have htNext_eq (hpre : prev₁ ≤ n) : tNext₁ = tNext₂ := by
      dsimp only [tNext₁, tNext₂, stepEnd]; rw [hmask hpre, hprev.2 hpre]
    dsimp only; rw [hst₁, hst₂]; dsimp only
    refine ⟨fun j hj ↦ ?_, fun b hb hble ↦ ?_, fun ℓ hℓ ↦ ?_⟩
    · dsimp only [grid₁, grid₂]; rw [Function.update_apply, Function.update_apply]
      split_ifs with hjb
      · by_cases hpre : prev₁ ≤ n
        · exact (htNext_eq hpre) ▸ ⟨Iff.rfl, fun _ ↦ rfl⟩
        · have hpre₂ : ¬ prev₂ ≤ n := fun h ↦ hpre (hprev.1.mpr h)
          exact ⟨⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩,
            fun h ↦ absurd h (by omega)⟩
      · exact hg_k j (by have : j.val ≠ k + 1 := fun h ↦ hjb (Fin.ext h); omega)
    · dsimp only [grid₁, grid₂] at hble ⊢
      rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp [bk]; omega))] at hble
      rw [Function.update_apply, Function.update_apply]; split_ifs with h2
      · obtain rfl : b = bk := Fin.ext (by simpa [bk] using congrArg Fin.val h2)
        exact htNext_eq hble
      · exact hs_k b (by have : b.val + 1 ≠ k + 1 := fun h ↦ h2 (Fin.ext h); omega) hble
    · dsimp only [obs₁, obs₂, batchObs]; by_cases hpre : prev₁ ≤ n
      · rw [← hmask hpre, ← hprev.2 hpre, ← htNext_eq hpre]
        by_cases hcond : prev₁ ≤ ℓ.val ∧ ℓ.val < tNext₁
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
            ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
          have hctx : maskCtx ℓ (fun s ↦ (ω₁ s).1) = maskCtx ℓ (fun s ↦ (ω₂ s).1) :=
            funext fun s ↦ by
              rw [maskCtx_apply, maskCtx_apply]; split_ifs with hs
              · exact congrArg Prod.fst (hω s (lt_of_le_of_lt (Fin.le_def.mp hs) hℓ))
              · rfl
          rw [hctx, hω ℓ hℓ]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond,
            ite_eq_right_iff.mpr fun h ↦ absurd h hcond]; exact ho_k ℓ hℓ
      · have hpre₂ : ¬ prev₂ ≤ n := fun h ↦ hpre (hprev.1.mpr h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hpre,
          ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hpre₂]; exact ho_k ℓ hℓ

theorem runPolicy_prefix_eq {d M T : ℕ} (hMT : M ≤ T) (pol : BatchedPolicy d M T) (n : ℕ)
    (seed : PolicySeed T) {ω₁ ω₂ : SampleSpace d T}
    (hω : ∀ t : Fin T, t.val < n → ω₁ t = ω₂ t) :
    (∀ b : Fin (M + 1), ((runPolicy pol seed ω₁).1 b ≤ n ↔ (runPolicy pol seed ω₂).1 b ≤ n) ∧
      ((runPolicy pol seed ω₁).1 b ≤ n →
        (runPolicy pol seed ω₁).1 b = (runPolicy pol seed ω₂).1 b)) ∧
    (∀ b : Fin M, (runPolicy pol seed ω₁).1 b.castSucc ≤ n →
      (runPolicy pol seed ω₁).1 b.succ = (runPolicy pol seed ω₂).1 b.succ) ∧
    (∀ ℓ : Fin T, ℓ.val < n → (runPolicy pol seed ω₁).2 ℓ = (runPolicy pol seed ω₂).2 ℓ) :=
  let h := foldPolicy_prefix_inv hMT pol n seed hω M le_rfl
  ⟨fun b ↦ h.1 b (Nat.le_of_lt_succ b.isLt), fun b hb ↦ h.2.1 b b.isLt hb, h.2.2⟩

theorem runPolicy_grid_lt_iff_of_prefix {d M T : ℕ} (hMT : M ≤ T) (pol : BatchedPolicy d M T)
    {n m : ℕ} (hmn : m ≤ n) (seed : PolicySeed T) {ω₁ ω₂ : SampleSpace d T}
    (hω : ∀ t : Fin T, t.val < n → ω₁ t = ω₂ t) (b : Fin (M + 1)) :
    (runPolicy pol seed ω₁).1 b < m ↔ (runPolicy pol seed ω₂).1 b < m := by
  have h := (runPolicy_prefix_eq hMT pol n seed hω).1 b
  exact ⟨fun hlt ↦ by rwa [← h.2 (lt_of_lt_of_le hlt hmn).le],
    fun hlt ↦ by rwa [h.2 (h.1.mpr (lt_of_lt_of_le hlt hmn).le)]⟩

theorem maskObs_runPolicy_eq_of_prefix {d M T : ℕ} (hMT : M ≤ T) (pol : BatchedPolicy d M T)
    (n : ℕ) (seed : PolicySeed T) {ω₁ ω₂ : SampleSpace d T}
    (hω : ∀ t : Fin T, t.val < n → ω₁ t = ω₂ t) (k : Fin M)
    (hk : (runPolicy pol seed ω₁).1 k.castSucc ≤ n) :
    maskObs ((runPolicy pol seed ω₁).1 k.castSucc) (runPolicy pol seed ω₁).2 =
      maskObs ((runPolicy pol seed ω₂).1 k.castSucc) (runPolicy pol seed ω₂).2 := by
  have h := runPolicy_prefix_eq hMT pol n seed hω
  rw [← (h.1 k.castSucc).2 hk]; refine funext fun ℓ ↦ ?_; rw [maskObs_apply, maskObs_apply]
  by_cases hℓ : ℓ.val < (runPolicy pol seed ω₁).1 k.castSucc
  · simp [hℓ, h.2.2 ℓ (lt_of_lt_of_le hℓ hk)]
  · simp [hℓ]

end PrefixCausality

/-! ### Disjoint bad-batch partition `badBatchEvent` (`A_k`) -/

section BadBatchPartition

/-- Bad-batch event `A_k`: `grid (j + 1) < cut (j + 1)` for all
`j < k`, and `cut (k + 1) ≤ grid (k + 1)`. -/
def badBatchEvent {M : ℕ} (cut : ℕ → ℕ) (k : Fin M) (grid : Fin (M + 1) → ℕ) : Prop :=
  (∀ j : Fin M, j.val < k.val → grid j.succ < cut (j.val + 1)) ∧ cut (k.val + 1) ≤ grid k.succ

theorem badBatchEvent_def {M : ℕ} (cut : ℕ → ℕ) (k : Fin M) (grid : Fin (M + 1) → ℕ) :
    badBatchEvent cut k grid ↔ (∀ j : Fin M, j.val < k.val → grid j.succ < cut (j.val + 1)) ∧
      cut (k.val + 1) ≤ grid k.succ := by rfl

theorem measurableSet_badBatchEvent_grid {M : ℕ} (cut : ℕ → ℕ) (k : Fin M) :
    MeasurableSet {grid : Fin (M + 1) → ℕ | badBatchEvent cut k grid} := by
  rw [show {grid : Fin (M + 1) → ℕ | badBatchEvent cut k grid} = (⋂ (j : Fin M) (_ : j.val < k.val),
      {grid | grid j.succ < cut (j.val + 1)}) ∩ {grid | cut (k.val + 1) ≤ grid k.succ} by
    ext grid; simp [badBatchEvent_def]]
  exact (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt
    (measurable_pi_apply j.succ) measurable_const).inter
    (measurableSet_le measurable_const (measurable_pi_apply k.succ))

theorem measurableSet_badBatchEvent {d M T : ℕ} (pol : BatchedPolicy d M T) (cut : ℕ → ℕ)
    (k : Fin M) : MeasurableSet
      {p : PolicySeed T × SampleSpace d T | badBatchEvent cut k (runPolicy pol p.1 p.2).1} :=
  (measurableSet_badBatchEvent_grid cut k).preimage (measurable_fst.comp (measurable_runPolicy pol))

theorem pairwise_disjoint_badBatchEvent {M : ℕ} (cut : ℕ → ℕ) : Pairwise fun k₁ k₂ : Fin M ↦
    Disjoint {grid : Fin (M + 1) → ℕ | badBatchEvent cut k₁ grid}
      {grid : Fin (M + 1) → ℕ | badBatchEvent cut k₂ grid} := fun k₁ k₂ hne ↦
  Set.disjoint_left.2 fun grid h₁ h₂ ↦ by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt <;>
      [have := h₂.1 k₁ hlt; have := h₁.1 k₂ hgt] <;> [have := h₁.2; have := h₂.2] <;> omega

theorem iUnion_badBatchEvent_grid_of_le {M : ℕ} (hM : 1 ≤ M) {cut : ℕ → ℕ}
    {grid : Fin (M + 1) → ℕ} (hlast : cut M ≤ grid (Fin.last M)) :
    ∃ k : Fin M, badBatchEvent cut k grid := by
  classical
  let S := Finset.univ.filter fun k : Fin M ↦ cut (k.val + 1) ≤ grid k.succ
  let m0 : Fin M := ⟨M - 1, by omega⟩
  have hS : S.Nonempty := ⟨m0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    rwa [show m0.val + 1 = M by simp [m0]; omega,
      show m0.succ = Fin.last M from Fin.ext (by simp [m0]; omega)]⟩⟩
  refine ⟨S.min' hS, fun j hj ↦ ?_, (Finset.mem_filter.1 (Finset.min'_mem S hS)).2⟩
  by_contra hge; push Not at hge
  exact absurd hj (not_lt.mpr (Fin.le_def.1 (Finset.min'_le S j (by simp [S, hge]))))

theorem iUnion_badBatchEvent_eq_univ {d M T : ℕ} (hM : 1 ≤ M) (pol : BatchedPolicy d M T)
    {cut : ℕ → ℕ} (hcutM : cut M ≤ T) : (⋃ k : Fin M,
      {p : PolicySeed T × SampleSpace d T | badBatchEvent cut k (runPolicy pol p.1 p.2).1}) =
      Set.univ :=
  Set.eq_univ_of_forall fun p ↦ Set.mem_iUnion.2
    (iUnion_badBatchEvent_grid_of_le hM (by rw [runPolicy_grid_last hM pol p.1 p.2]; exact hcutM))

theorem sum_measureReal_badBatchEvent_eq_one {d M T : ℕ} (hM : 1 ≤ M)
    (pol : BatchedPolicy d M T) {cut : ℕ → ℕ} (hcutM : cut M ≤ T)
    (μ : Measure (PolicySeed T × SampleSpace d T)) [IsProbabilityMeasure μ] :
    ∑ k : Fin M, μ.real {p | badBatchEvent cut k (runPolicy pol p.1 p.2).1} = 1 := by
  have hdisj : Pairwise (Function.onFun Disjoint fun k : Fin M ↦
      {p : PolicySeed T × SampleSpace d T | badBatchEvent cut k (runPolicy pol p.1 p.2).1}) :=
    fun _ _ hne ↦ Set.disjoint_left.2 fun _ h₁ h₂ ↦
      Set.disjoint_left.1 (pairwise_disjoint_badBatchEvent cut hne) h₁ h₂
  simpa [iUnion_badBatchEvent_eq_univ hM pol hcutM] using (measureReal_iUnion_fintype (μ := μ)
    hdisj (fun k ↦ measurableSet_badBatchEvent pol cut k) (fun _ ↦ measure_ne_top μ _)).symm

theorem badBatchEvent_mem_batch_bounds {M : ℕ} {cut : ℕ → ℕ} {k : Fin M}
    {grid : Fin (M + 1) → ℕ} (hbad : badBatchEvent cut k grid) (hgrid0 : grid 0 = 0)
    (hcut0 : cut 0 = 0) : grid k.castSucc ≤ cut k.val ∧ cut (k.val + 1) ≤ grid k.succ ∧
      (1 ≤ k.val → grid k.castSucc < cut k.val) := by
  have hlt : 1 ≤ k.val → grid k.castSucc < cut k.val := fun hk1 ↦ by
    let p : Fin M := ⟨k.val - 1, by omega⟩; have h := hbad.1 p (by simp [p]; omega)
    rwa [show p.succ = k.castSucc from Fin.ext (by simp [p]; omega),
      show p.val + 1 = k.val by simp [p]; omega] at h
  refine ⟨?_, hbad.2, hlt⟩
  rcases Nat.eq_zero_or_pos k.val with hk0 | hk1
  · rw [show k.castSucc = 0 from Fin.ext (by simp [hk0]), hgrid0, hk0, hcut0]
  · exact (hlt hk1).le

theorem badBatchEvent_prefix_iff {d M T : ℕ} (hMT : M ≤ T) (pol : BatchedPolicy d M T)
    {cut : ℕ → ℕ} (hcut_mono : Monotone cut) (k : Fin M) (seed : PolicySeed T)
    {ω₁ ω₂ : SampleSpace d T} (hω : ∀ t : Fin T, t.val < cut k.val → ω₁ t = ω₂ t) :
    badBatchEvent cut k (runPolicy pol seed ω₁).1 ↔
      badBatchEvent cut k (runPolicy pol seed ω₂).1 := by
  have himp : ∀ {u₁ u₂ : SampleSpace d T}, (∀ t : Fin T, t.val < cut k.val → u₁ t = u₂ t) →
      badBatchEvent cut k (runPolicy pol seed u₁).1 →
      badBatchEvent cut k (runPolicy pol seed u₂).1 := fun {u₁ u₂} hu ⟨hj, hk⟩ ↦ by
    refine ⟨fun j hjlt ↦ (runPolicy_grid_lt_iff_of_prefix hMT pol
      (hcut_mono (Nat.succ_le_of_lt hjlt)) seed hu j.succ).mp (hj j hjlt), ?_⟩
    have hcast : (runPolicy pol seed u₁).1 k.castSucc ≤ cut k.val := by
      rcases Nat.eq_zero_or_pos k.val with hk0 | hk1
      · rw [show k.castSucc = 0 from Fin.ext (by simp [hk0]), runPolicy_grid_zero]; omega
      · let p : Fin M := ⟨k.val - 1, by omega⟩; have h1 := hj p (by simp [p]; omega)
        rw [show p.succ = k.castSucc from Fin.ext (by simp [p]; omega),
          show p.val + 1 = k.val by simp [p]; omega] at h1; exact h1.le
    rwa [← (runPolicy_prefix_eq hMT pol (cut k.val) seed hu).2.1 k hcast]
  exact ⟨himp hω, himp fun t ht ↦ (hω t ht).symm⟩

end BadBatchPartition

/-! ### Single-bin KL/TV bound and Step 3 Le Cam localization -/

section SingleBinTVAndStep3

/-- Prefix law of private seed and `n` full-observation i.i.d. rounds under `P`. -/
noncomputable def prefixSampleLaw {d : ℕ} (P : ContextualBandit d) (T n : ℕ) :
    Measure (PolicySeed T × (Fin n → (Fin d → ℝ) × ℝ × ℝ)) :=
  (seedMeasure T).prod (Measure.pi fun _ : Fin n ↦ roundLaw P)

theorem prefixSampleLaw_def {d : ℕ} (P : ContextualBandit d) (T n : ℕ) :
    prefixSampleLaw P T n = (seedMeasure T).prod (Measure.pi fun _ : Fin n ↦ roundLaw P) := by rfl

scoped instance isProbabilityMeasure_prefixSampleLaw {d : ℕ} (P : ContextualBandit d) (T n : ℕ) :
    IsProbabilityMeasure (prefixSampleLaw P T n) := by rw [prefixSampleLaw_def]; infer_instance

private theorem binaryKL_symm_half_le {c : ℝ} (hc0 : 0 ≤ c) (hc4 : c ≤ 1 / 4) :
    binaryKL ⟨1 / 2 - c, by linarith, by linarith⟩ ⟨1 / 2 + c, by linarith, by linarith⟩ ≤
      ENNReal.ofReal (16 * c ^ 2) := by
  let q : unitInterval := ⟨1 / 2 - c, by linarith, by linarith⟩
  let q' : unitInterval := ⟨1 / 2 + c, by linarith, by linarith⟩
  have h2 : (binaryJeffreys q q').toReal = 2 * (binaryKL q q').toReal := by
    rw [binaryJeffreys_eq_add, ← binaryKL_symm q' q, show unitInterval.symm q' = q by
      ext; simp [q, q']; ring, show unitInterval.symm q = q' by ext; simp [q, q']; ring,
      ← two_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  have hq0 : (0 : ℝ) < q := by dsimp [q]; linarith
  have hqq' : (q : ℝ) ≤ q' := by dsimp [q, q']; linarith
  have hq'1 : (q' : ℝ) < 1 := by dsimp [q']; linarith
  have h1 : (1 : ℝ) / q ≤ 4 := by rw [one_div, inv_le_comm₀ hq0 (by norm_num)]; dsimp [q]; linarith
  have h3 : (1 : ℝ) / (1 - q') ≤ 4 := by
    rw [one_div, inv_le_comm₀ (sub_pos.mpr hq'1) (by norm_num)]; dsimp [q']; linarith
  have hmul : ((q' : ℝ) - q) ^ 2 * (1 / q + 1 / (1 - q')) ≤ 32 * c ^ 2 := by
    rw [show ((q' : ℝ) - q) ^ 2 = 4 * c ^ 2 by dsimp [q, q']; ring]; nlinarith [add_le_add h1 h3]
  rw [← ENNReal.ofReal_toReal (binaryKL_ne_top_of_pos_of_lt_one q (hq0.trans_le hqq') hq'1)]
  exact ENNReal.ofReal_le_ofReal
    (by linarith [toReal_binaryJeffreys_le_sq_sub_mul_inv_add_inv hq0 hqq' hq'1])

private theorem klDiv_bernoulliMeasure_real_le_binaryKL (p q : unitInterval) :
    klDiv (bernoulliMeasure (1 : ℝ) 0 p) (bernoulliMeasure (1 : ℝ) 0 q) ≤ binaryKL p q := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hm r : (bernoulliMeasure true false r).map f = bernoulliMeasure 1 0 r :=
    (map_bernoulliMeasure true false f r).trans rfl
  rw [binaryKL_def, ← hm p, ← hm q]; exact klDiv_map_le _ _ (measurable_of_countable f)

/-- **Single-bin KL and TV bound**: flipping `σ m j` on a
single micro-cell `(m, j)` yields `probTvDist ≤ √(n * w_m^{2β + d})` on `n` prefix rounds. -/
theorem probTvDist_prefixSampleLaw_hardBandit_le {d M : ℕ} (S_lay : StripeLayout d M)
    {β L_lip : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip)
    (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) (i m : Fin M)
    (j : Fin (S_lay.numCells m)) (T n : ℕ) :
    let σMinus := Function.update σ m (Function.update (σ m) j false)
    let σPlus := Function.update σ m (Function.update (σ m) j true)
    probTvDist (prefixSampleLaw (S_lay.hardBandit hβ0 hL S σMinus i) T n)
      (prefixSampleLaw (S_lay.hardBandit hβ0 hL S σPlus i) T n) ≤
      √((n : ℝ) * S_lay.cellWidth m ^ (2 * β + d)) := by
  intro σMinus σPlus; have hw := S_lay.cellWidth_pos m
  let PMinus := S_lay.hardBandit hβ0 hL S σMinus i; let PPlus := S_lay.hardBandit hβ0 hL S σPlus i
  let p σ' x : unitInterval :=
    ⟨S_lay.hardPosReward β L_lip S σ' i x, S_lay.hardPosReward_mem_Icc hβ0 hL S σ' i x⟩
  have hσ_ne m' j' (hne : (⟨m', j'⟩ : Σ k, Fin (S_lay.numCells k)) ≠ ⟨m, j⟩) :
      σMinus m' j' = σPlus m' j' := by
    by_cases hm : m' = m
    · subst hm; simp [σMinus, σPlus, Function.update_of_ne (show j' ≠ j from fun h ↦
        hne (by subst h; rfl))]
    · simp [σMinus, σPlus, Function.update_of_ne hm]
  have hpoint (x : Fin d → ℝ) : klDiv (PMinus.rewardKernel x) (PPlus.rewardKernel x) ≤
      (S_lay.microCell m j).indicator
        (fun _ ↦ ENNReal.ofReal (S_lay.cellWidth m ^ (2 * β))) x := by
    have hrk σ' : (S_lay.hardBandit hβ0 hL S σ' i).rewardKernel x =
        (bernoulliMeasure (1 : ℝ) 0 (p σ' x)).prod
          (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩) := by
      rw [StripeLayout.hardBandit_rewardKernel, StripeLayout.hardRewardKernel_apply]
    rw [hrk σMinus, hrk σPlus, Measure.klDiv_prod_left, measure_univ, one_mul]
    refine (klDiv_bernoulliMeasure_real_le_binaryKL (p σMinus x) (p σPlus x)).trans ?_
    have hsame : (x ∉ S_lay.microCell m j ∨ ¬ (m ≤ i ∧ j ∈ S m)) → p σMinus x = p σPlus x := by
      intro hc; ext; simp only [p, StripeLayout.hardPosReward_def]; congr 1
      refine Finset.sum_congr rfl fun m' hm' ↦ Finset.sum_congr rfl fun j' hj' ↦ ?_
      by_cases hs : (⟨m', j'⟩ : Σ k, Fin (S_lay.numCells k)) = ⟨m, j⟩
      · cases hs; rcases hc with hx | ha
        · rw [S_lay.cellBump_eq_zero_of_notMem hβ0 L_lip m j hx, mul_zero, mul_zero]
        · exact (ha ⟨(Finset.mem_filter.1 hm').2, hj'⟩).elim
      · rw [hσ_ne m' j' hs]
    by_cases hx : x ∈ S_lay.microCell m j
    · rw [Set.indicator_of_mem hx]; by_cases hact : m ≤ i ∧ j ∈ S m
      · have hzero m' j' (hne : (⟨m, j⟩ : Σ k, Fin (S_lay.numCells k)) ≠ ⟨m', j'⟩) :
            S_lay.cellBump β L_lip m' j' x = 0 := S_lay.cellBump_eq_zero_of_notMem hβ0 L_lip m' j'
          (Set.disjoint_left.1 (S_lay.disjoint_microCell hne) hx)
        have hpos_eq σ' : S_lay.hardPosReward β L_lip S σ' i x =
            1 / 2 + (if σ' m j then (1 : ℝ) else -1) * S_lay.cellBump β L_lip m j x := by
          rw [StripeLayout.hardPosReward_def]; congr 1
          rw [Finset.sum_eq_single m (fun m' _ hne ↦ Finset.sum_eq_zero fun j' _ ↦ by
            rw [hzero m' j' (fun h ↦ hne (congrArg Sigma.fst h).symm), mul_zero])
            (fun h ↦ (h (Finset.mem_filter.2 ⟨Finset.mem_univ m, hact.1⟩)).elim)]
          exact Finset.sum_eq_single j (fun j' _ hne ↦ by
            rw [hzero m j' (fun h ↦ hne (by cases h; rfl)), mul_zero]) (fun h ↦ (h hact.2).elim)
        let c : ℝ := S_lay.cellBump β L_lip m j x
        have hphi := bumpPhi_mem_Icc ((S_lay.cellWidth m)⁻¹ * ‖x - S_lay.microCenter m j‖)
        have hc0 : 0 ≤ c := by
          dsimp [c]; rw [StripeLayout.cellBump_def]
          exact mul_nonneg (S_lay.stripeDelta_pos β hL m).le (Real.rpow_nonneg hphi.1 _)
        have hcdel : c ≤ S_lay.stripeDelta β L_lip m := by
          dsimp [c]; rw [StripeLayout.cellBump_def]
          exact (mul_le_mul_of_nonneg_left (Real.rpow_le_one hphi.1 hphi.2 hβ0.le)
            (S_lay.stripeDelta_pos β hL m).le).trans_eq (mul_one _)
        have hq4 := S_lay.stripeDelta_le_quarter hβ0.le L_lip m
        have hpM : p σMinus x = ⟨1 / 2 - c, by linarith, by linarith⟩ := by
          ext; dsimp [p]; rw [hpos_eq]; simp [σMinus, c]; ring
        have hpP : p σPlus x = ⟨1 / 2 + c, by linarith, by linarith⟩ := by
          ext; dsimp [p]; rw [hpos_eq]; simp [σPlus, c]
        rw [hpM, hpP]
        refine (binaryKL_symm_half_le hc0 (hcdel.trans hq4)).trans (ENNReal.ofReal_le_ofReal ?_)
        have hD : 16 * bumpConst β L_lip ^ 2 ≤ 1 := by
          have := bumpConst_pos β hL; have := bumpConst_le_quarter β L_lip; nlinarith
        calc 16 * c ^ 2 ≤ 16 * S_lay.stripeDelta β L_lip m ^ 2 := by gcongr
          _ = (16 * bumpConst β L_lip ^ 2) * (S_lay.cellWidth m ^ β) ^ 2 := by
              rw [StripeLayout.stripeDelta_def, mul_pow]; ring
          _ ≤ 1 * (S_lay.cellWidth m ^ β) ^ 2 := mul_le_mul_of_nonneg_right hD (sq_nonneg _)
          _ = S_lay.cellWidth m ^ (2 * β) := by
              rw [one_mul, ← Real.rpow_two, ← Real.rpow_mul hw.le, mul_comm β 2]
      · rw [hsame (Or.inr hact), binaryKL_self]; exact zero_le
    · rw [Set.indicator_of_notMem hx, hsame (Or.inl hx), binaryKL_self]
  have hround : klDiv (roundLaw PMinus) (roundLaw PPlus) ≤
      ENNReal.ofReal (S_lay.cellWidth m ^ (2 * β + d)) := by
    rw [roundLaw_def, roundLaw_def, StripeLayout.hardBandit_covariateLaw,
      StripeLayout.hardBandit_covariateLaw, TauCeti.klDiv_compProd_right]
    exact (lintegral_mono hpoint).trans_eq (by
      rw [lintegral_indicator (S_lay.measurableSet_microCell m j), setLIntegral_const,
        S_lay.hardCovariateLaw_microCell m j, ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_natCast (S_lay.cellWidth m) d, ← Real.rpow_add hw])
  have hkl : klDiv (prefixSampleLaw PMinus T n) (prefixSampleLaw PPlus T n) ≤
      ENNReal.ofReal ((n : ℝ) * S_lay.cellWidth m ^ (2 * β + d)) := by
    rw [prefixSampleLaw_def, prefixSampleLaw_def, Measure.klDiv_prod_right, measure_univ, one_mul,
      klDiv_pi_const, Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_left hround zero_le).trans_eq
      (by rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)])
  refine (probTvDist_le_sqrt_half_klDiv (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl)).trans
    (Real.sqrt_le_sqrt ?_)
  have := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  linarith [ENNReal.toReal_nonneg
    (a := klDiv (prefixSampleLaw PMinus T n) (prefixSampleLaw PPlus T n))]

private def joinSample {α : Type*} {n T : ℕ} (p : (Fin n → α) × (Fin (T - n) → α))
    (t : Fin T) : α := if ht : t.val < n then p.1 ⟨t.val, ht⟩ else p.2 ⟨t.val - n, by omega⟩

private theorem measurable_joinSample {α : Type*} [MeasurableSpace α] (n T : ℕ) :
    Measurable (joinSample (α := α) (n := n) (T := T)) := Measurable.of_eval fun t ↦ by
  by_cases ht : t.val < n <;> simp only [joinSample, ht, ↓reduceDIte]
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

private def splitSample {d T : ℕ} (n : ℕ) (hn : n ≤ T) (ω : SampleSpace d T) :
    (Fin n → (Fin d → ℝ) × ℝ × ℝ) × (Fin (T - n) → Fin d → ℝ) :=
  (fun t ↦ ω ⟨t.val, lt_of_lt_of_le t.isLt hn⟩, fun s ↦ (ω ⟨n + s.val, by omega⟩).1)

private theorem measurable_splitSample {d T : ℕ} (n : ℕ) (hn : n ≤ T) :
    Measurable (splitSample (d := d) (T := T) n hn) :=
  (Measurable.of_eval fun _ : Fin n ↦ measurable_pi_apply _).prodMk
    (Measurable.of_eval fun _ : Fin (T - n) ↦ measurable_fst.comp (measurable_pi_apply _))

private theorem map_fullMeasure_split {d T : ℕ} (P : ContextualBandit d) (n : ℕ) (hn : n ≤ T) :
    ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)).map
        (fun p : PolicySeed T × SampleSpace d T ↦
          ((p.1, (splitSample n hn p.2).1), (splitSample n hn p.2).2)) =
      (prefixSampleLaw P T n).prod (Measure.pi fun _ : Fin (T - n) ↦ P.covariateLaw) := by
  let p : Fin T → Prop := fun t ↦ t.val < n; let R := (Fin d → ℝ) × ℝ × ℝ
  let e₁ : {t : Fin T // p t} ≃ Fin n := ⟨fun t ↦ ⟨t.1.val, t.2⟩,
    fun i ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hn⟩, i.isLt⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₂ : {t : Fin T // ¬ p t} ≃ Fin (T - n) := ⟨fun t ↦ ⟨t.1.val - n, by omega⟩,
    fun s ↦ ⟨⟨n + s.val, by omega⟩, by simp [p]⟩,
    fun t ↦ Subtype.ext (Fin.ext (Nat.add_sub_cancel' (Nat.not_lt.mp t.2))),
    fun s ↦ Fin.ext (Nat.add_sub_cancel_left n s.val)⟩
  let e := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin T ↦ R) p).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ R) e₁).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (T - n) ↦ R) e₂))
  have hfull : (Measure.pi fun _ : Fin T ↦ roundLaw P).map e =
      (Measure.pi fun _ : Fin n ↦ roundLaw P).prod (Measure.pi fun _ : Fin (T - n) ↦ roundLaw P) :=
    (((measurePreserving_piCongrLeft (fun _ : Fin n ↦ roundLaw P) e₁).prod
      (measurePreserving_piCongrLeft (fun _ : Fin (T - n) ↦ roundLaw P) e₂)).comp
        (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin T ↦ roundLaw P) p)).map_eq
  have hm2 : Measurable (fun ω₂ : Fin (T - n) → R ↦ fun s ↦ (ω₂ s).1) :=
    Measurable.of_eval fun s ↦ measurable_fst.comp (measurable_pi_apply s)
  have hfst : (roundLaw P).map Prod.fst = P.covariateLaw := by
    rw [roundLaw_def]; exact Measure.fst_compProd P.covariateLaw P.rewardKernel
  have hseq : splitSample (d := d) (T := T) n hn = Prod.map id (fun ω₂ s ↦ (ω₂ s).1) ∘ e :=
    funext fun ω ↦ Prod.ext
      (funext fun t ↦ by
        change ω ⟨↑t, _⟩ = (Equiv.piCongrLeft (fun _ ↦ R) e₁) (fun x ↦ ω x.1) t
        rw [Equiv.piCongrLeft_apply_eq_cast]; rfl)
      (funext fun s ↦ by
        change (ω ⟨n + ↑s, _⟩).1 = ((Equiv.piCongrLeft (fun _ ↦ R) e₂) (fun x ↦ ω x.1) s).1
        rw [Equiv.piCongrLeft_apply_eq_cast]; rfl)
  have hsplit : (Measure.pi fun _ : Fin T ↦ roundLaw P).map (splitSample n hn) =
      (Measure.pi fun _ : Fin n ↦ roundLaw P).prod
        (Measure.pi fun _ : Fin (T - n) ↦ P.covariateLaw) := by
    rw [hseq, ← Measure.map_map (measurable_id.prodMap hm2) e.measurable, hfull,
      ← Measure.map_prod_map _ _ measurable_id hm2, Measure.map_id,
      Measure.pi_map_pi fun _ ↦ measurable_fst.aemeasurable]; simp_rw [hfst]
  change ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)).map
      (MeasurableEquiv.prodAssoc.symm ∘ Prod.map id (splitSample n hn)) = _
  rw [← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (measurable_id.prodMap (measurable_splitSample n hn)),
    ← Measure.map_prod_map _ _ measurable_id (measurable_splitSample n hn), Measure.map_id,
    hsplit, prefixSampleLaw_def]
  exact ((measurePreserving_prodAssoc (seedMeasure T) (Measure.pi fun _ : Fin n ↦ roundLaw P)
    (Measure.pi fun _ : Fin (T - n) ↦ P.covariateLaw)).symm MeasurableEquiv.prodAssoc).map_eq

/-- **Step 3 Le Cam localization on `A_k`**: restricts the Bayes risk lower bound on `microBall k j`
at time `t ∈ [cut k, cut (k + 1))` to the bad-batch event `badBatchEvent cut k` without
conditional-probability junk values. -/
theorem step3_leCam_microBall_lower_bound {d M T : ℕ} (hMT : M ≤ T)
    (S_lay : StripeLayout d M) {β L_lip : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip)
    (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) (i : Fin M)
    (pol : BatchedPolicy d M T) {cut : ℕ → ℕ} (hcut0 : cut 0 = 0) (hcutM : cut M = T)
    (hcut_mono : Monotone cut) (k : Fin M) (j : Fin (S_lay.numCells k)) {t : Fin T}
    (ht1 : cut k.val ≤ t.val) (ht2 : t.val < cut (k.val + 1)) :
    let PMinus := S_lay.hardBandit hβ0 hL S (Function.update σ k (Function.update (σ k) j false)) i
    let PPlus := S_lay.hardBandit hβ0 hL S (Function.update σ k (Function.update (σ k) j true)) i
    let μMinus : Measure (PolicySeed T × SampleSpace d T) :=
      (seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw PMinus)
    let μPlus : Measure (PolicySeed T × SampleSpace d T) :=
      (seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw PPlus)
    S_lay.cellWidth k ^ d *
        ((1 / 2 : ℝ) * (μPlus.real {p | badBatchEvent cut k (runPolicy pol p.1 p.2).1} +
            μMinus.real {p | badBatchEvent cut k (runPolicy pol p.1 p.2).1}) -
          √((cut k.val : ℝ) * S_lay.cellWidth k ^ (2 * β + d))) ≤
      μPlus.real {p | (p.2 t).1 ∈ S_lay.microBall k j ∧ ((runPolicy pol p.1 p.2).2 t).2.1 ≠ true ∧
          badBatchEvent cut k (runPolicy pol p.1 p.2).1} +
        μMinus.real {p | (p.2 t).1 ∈ S_lay.microBall k j ∧
          ((runPolicy pol p.1 p.2).2 t).2.1 ≠ false ∧
          badBatchEvent cut k (runPolicy pol p.1 p.2).1} := by
  intro PMinus PPlus μMinus μPlus; let n : ℕ := cut k.val
  have hnT : n ≤ T := (hcut_mono (Nat.le_of_lt k.isLt)).trans hcutM.le
  let Pfx := Fin n → (Fin d → ℝ) × ℝ × ℝ; let Sfx := Fin (T - n) → Fin d → ℝ
  let ψ : PolicySeed T × SampleSpace d T → (PolicySeed T × Pfx) × Sfx :=
    fun p ↦ ((p.1, (splitSample n hnT p.2).1), (splitSample n hnT p.2).2)
  have hψ_meas : Measurable ψ :=
    (measurable_fst.prodMk ((measurable_splitSample n hnT).fst.comp measurable_snd)).prodMk
      ((measurable_splitSample n hnT).snd.comp measurable_snd)
  let μ' := prefixSampleLaw PMinus T n; let ν' := prefixSampleLaw PPlus T n
  let ρ : Measure Sfx := Measure.pi fun _ : Fin (T - n) ↦ S_lay.hardCovariateLaw
  let A₀ : Set (PolicySeed T × Pfx) :=
    {q | badBatchEvent cut k (runPolicy pol q.1 (extendPrefix n q.2)).1}
  have hA₀_meas : MeasurableSet A₀ := (measurableSet_badBatchEvent_grid cut k).preimage
    (measurable_fst.comp ((measurable_runPolicy pol).comp
      (measurable_fst.prodMk ((measurable_extendPrefix n).comp measurable_snd))))
  let s₀ : Fin (T - n) := ⟨t.val - n, by omega⟩
  let E_X : Set Sfx := {xs | xs s₀ ∈ S_lay.microBall k j}
  have hEX_meas : MeasurableSet E_X :=
    (S_lay.measurableSet_microBall k j).preimage (measurable_pi_apply s₀)
  let splice : Pfx → Sfx → SampleSpace d T := fun ωp xs ↦ joinSample (ωp, fun s ↦ (xs s, 0, 0))
  let harm : (PolicySeed T × Pfx) × Sfx → Bool :=
    fun r ↦ ((runPolicy pol r.1.1 (splice r.1.2 r.2)).2 t).2.1
  have harm_meas : Measurable harm :=
    measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply t).comp (measurable_snd.comp
      ((measurable_runPolicy pol).comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_joinSample n T).comp ((measurable_snd.comp measurable_fst).prodMk
          ((Measurable.of_eval fun s ↦ (measurable_pi_apply s).prodMk measurable_const).comp
            measurable_snd))))))))
  let C : Bool → Sfx → Set (PolicySeed T × Pfx) := fun b xs ↦ {q | q ∈ A₀ ∧ harm (q, xs) ≠ b}
  have hC_meas (b : Bool) (xs : Sfx) : MeasurableSet (C b xs) := hA₀_meas.inter
    ((measurableSet_eq_fun (harm_meas.comp (measurable_prodMk_right (y := xs)))
      (measurable_const : Measurable fun _ ↦ b)).compl)
  have hmap (P : ContextualBandit d) (hP : P.covariateLaw = S_lay.hardCovariateLaw) :
      ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)).map ψ =
        (prefixSampleLaw P T n).prod ρ := by have := map_fullMeasure_split P n hnT; rwa [hP] at this
  have hpre_bad (p : PolicySeed T × SampleSpace d T) :
      badBatchEvent cut k (runPolicy pol p.1 p.2).1 ↔ ψ p ∈ A₀ ×ˢ Set.univ := by
    simp only [Set.mem_prod, Set.mem_univ, and_true, A₀, Set.mem_ofPred_eq, ψ]
    exact badBatchEvent_prefix_iff hMT pol hcut_mono k p.1
      fun s hs ↦ by rw [extendPrefix_apply_lt n _ hs]; rfl
  have hbad_eq (P : ContextualBandit d) (hP : P.covariateLaw = S_lay.hardCovariateLaw) :
      ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)).real
        {p | badBatchEvent cut k (runPolicy pol p.1 p.2).1} = (prefixSampleLaw P T n).real A₀ := by
    rw [show {p : PolicySeed T × SampleSpace d T | badBatchEvent cut k (runPolicy pol p.1 p.2).1} =
        ψ ⁻¹' (A₀ ×ˢ Set.univ) from Set.ext hpre_bad, measureReal_def,
      ← Measure.map_apply hψ_meas (hA₀_meas.prod MeasurableSet.univ), hmap P hP, Measure.prod_prod,
      measure_univ, mul_one, ← measureReal_def]
  have harm_agree (p : PolicySeed T × SampleSpace d T)
      (hbad : badBatchEvent cut k (runPolicy pol p.1 p.2).1) :
      harm (ψ p) = ((runPolicy pol p.1 p.2).2 t).2.1 := by
    let ω₁ := p.2; let ω₂ := splice (ψ p).1.2 (ψ p).2
    have hagree : ∀ s : Fin T, s.val < n → ω₂ s = ω₁ s := fun s hs ↦ by
      dsimp only [ω₁, ω₂, splice, joinSample, ψ, splitSample]; simp [hs]
    have hcov : (fun s ↦ (ω₂ s).1) = (fun s ↦ (ω₁ s).1) := funext fun s ↦ by
      dsimp only [ω₁, ω₂, splice, joinSample, ψ, splitSample]
      by_cases hs : s.val < n
      · simp only [hs, ↓reduceDIte, Fin.eta]
      · simp only [hs, ↓reduceDIte]
        exact congrArg (fun x : Fin T ↦ (p.2 x).1)
          (Fin.ext (Nat.add_sub_cancel' (Nat.not_lt.mp hs)))
    have hbad₂ := (badBatchEvent_prefix_iff hMT pol hcut_mono k p.1
      fun s hs ↦ (hagree s hs).symm).mp hbad
    have hb₁ := badBatchEvent_mem_batch_bounds hbad (runPolicy_grid_zero pol p.1 ω₁) hcut0
    have hb₂ := badBatchEvent_mem_batch_bounds hbad₂ (runPolicy_grid_zero pol p.1 ω₂) hcut0
    change ((runPolicy pol p.1 ω₂).2 t).2.1 = ((runPolicy pol p.1 ω₁).2 t).2.1
    rw [runPolicy_arm_eq hMT pol p.1 ω₂ k (hb₂.1.trans ht1) (lt_of_lt_of_le ht2 hb₂.2.1),
      runPolicy_arm_eq hMT pol p.1 ω₁ k (hb₁.1.trans ht1) (lt_of_lt_of_le ht2 hb₁.2.1), hcov]
    congr 1; exact maskObs_runPolicy_eq_of_prefix hMT pol n p.1 hagree k hb₂.1
  have h_decomp (P : ContextualBandit d) (hP : P.covariateLaw = S_lay.hardCovariateLaw) (b : Bool) :
      let μ := (seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)
      let f := fun xs ↦ E_X.indicator (fun xs ↦ (prefixSampleLaw P T n).real (C b xs)) xs
      μ.real {p | (p.2 t).1 ∈ S_lay.microBall k j ∧ ((runPolicy pol p.1 p.2).2 t).2.1 ≠ b ∧
          badBatchEvent cut k (runPolicy pol p.1 p.2).1} = ∫ xs, f xs ∂ρ ∧ Integrable f ρ := by
    intro μ f; let B := (Prod.snd ⁻¹' E_X) ∩ ((Prod.fst ⁻¹' A₀) ∩ {r | harm r ≠ b})
    have hB : MeasurableSet B := (hEX_meas.preimage measurable_snd).inter
      ((hA₀_meas.preimage measurable_fst).inter
        (measurableSet_eq_fun harm_meas (measurable_const : Measurable fun _ ↦ b)).compl)
    have hpre : {p : PolicySeed T × SampleSpace d T | (p.2 t).1 ∈ S_lay.microBall k j ∧
        ((runPolicy pol p.1 p.2).2 t).2.1 ≠ b ∧
        badBatchEvent cut k (runPolicy pol p.1 p.2).1} = ψ ⁻¹' B := Set.ext fun p ↦ by
      have hx : (ψ p).2 s₀ = (p.2 t).1 :=
        congrArg (fun x : Fin T ↦ (p.2 x).1) (Fin.ext (Nat.add_sub_cancel' ht1))
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, B, Set.mem_inter_iff, E_X, ← hx]
      exact ⟨fun ⟨hx', _, hbad⟩ ↦ ⟨hx', (Set.mem_prod.mp ((hpre_bad p).mp hbad)).1,
          by rwa [harm_agree p hbad]⟩,
        fun ⟨hx', hA, _⟩ ↦ let hbad := (hpre_bad p).mpr ⟨hA, trivial⟩
          ⟨hx', by rwa [← harm_agree p hbad], hbad⟩⟩
    have hint : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) ((prefixSampleLaw P T n).prod ρ) :=
      (integrable_const (1 : ℝ)).indicator hB
    have hsect (xs : Sfx) :
        ∫ q, B.indicator (fun _ ↦ (1 : ℝ)) (q, xs) ∂prefixSampleLaw P T n = f xs := by
      change ∫ q, ((fun q ↦ (q, xs)) ⁻¹' B).indicator 1 q ∂prefixSampleLaw P T n = f xs
      rw [integral_indicator_one (hB.preimage measurable_prodMk_right)]
      dsimp only [f]; by_cases hxs : xs ∈ E_X
      · rw [Set.indicator_of_mem hxs]; congr 1
        exact Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨hxs, h.1, h.2⟩⟩
      · rw [Set.indicator_of_notMem hxs, show (fun q ↦ (q, xs)) ⁻¹' B = ∅ from
          Set.ext fun _ ↦ ⟨fun h ↦ hxs h.1, False.elim⟩, measureReal_empty]
    refine ⟨?_, hint.integral_prod_right.congr (Filter.Eventually.of_forall hsect)⟩
    rw [hpre, measureReal_def, ← Measure.map_apply hψ_meas hB, hmap P hP, ← measureReal_def,
      ← integral_indicator_one hB]
    change ∫ z, B.indicator (fun _ ↦ (1 : ℝ)) z ∂(prefixSampleLaw P T n).prod ρ = _
    rw [integral_prod_symm _ hint]; exact integral_congr_ae (Filter.Eventually.of_forall hsect)
  rcases h_decomp PPlus (S_lay.hardBandit_covariateLaw hβ0 hL S _ i) true with ⟨hBPlus, hf₁⟩
  rcases h_decomp PMinus (S_lay.hardBandit_covariateLaw hβ0 hL S _ i) false with ⟨hBMinus, hf₂⟩
  have hpt (xs : Sfx) : (1 / 2 : ℝ) * (ν'.real A₀ + μ'.real A₀) - probTvDist μ' ν' ≤
      ν'.real (C true xs) + μ'.real (C false xs) := by
    have hunion : C true xs ∪ C false xs = A₀ := Set.ext fun q ↦ by
      simp only [Set.mem_union, C, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ by cases harm (q, xs) <;> simp [h]⟩
    have hdisj : Disjoint (C true xs) (C false xs) := Set.disjoint_left.2 fun q h1 h2 ↦ by
      cases h : harm (q, xs) <;> simp [C, h] at h1 h2
    have hsum (m : Measure _) [IsFiniteMeasure m] : m.real (C true xs) + m.real (C false xs) =
        m.real A₀ := by rw [← measureReal_union hdisj (hC_meas false xs), hunion]
    linarith [abs_le.1 (abs_measureReal_sub_le_probTvDist μ' ν' (hC_meas true xs)),
      abs_le.1 (abs_measureReal_sub_le_probTvDist μ' ν' (hC_meas false xs)), hsum μ', hsum ν']
  let c : ℝ := (1 / 2 : ℝ) * (ν'.real A₀ + μ'.real A₀) - probTvDist μ' ν'
  have hEX_mass : ρ.real E_X = S_lay.cellWidth k ^ d := by
    have hmp := (measurePreserving_eval (fun _ : Fin (T - n) ↦ S_lay.hardCovariateLaw)
      s₀).measure_preimage (S_lay.measurableSet_microBall k j).nullMeasurableSet
    rw [measureReal_def, show (Function.eval s₀) ⁻¹' S_lay.microBall k j = E_X from rfl] at *
    dsimp only [ρ]; rw [hmp, ← measureReal_def, S_lay.hardCovariateLaw_real_microBall k j]
  have hle_int : S_lay.cellWidth k ^ d * c ≤
      ∫ xs, E_X.indicator (fun xs ↦ ν'.real (C true xs)) xs ∂ρ +
        ∫ xs, E_X.indicator (fun xs ↦ μ'.real (C false xs)) xs ∂ρ := by
    rw [← integral_add hf₁ hf₂]
    calc S_lay.cellWidth k ^ d * c = ρ.real E_X * c := by rw [hEX_mass]
      _ = ∫ xs, E_X.indicator (fun _ ↦ c) xs ∂ρ := by
          rw [integral_indicator_const c hEX_meas, smul_eq_mul]
      _ ≤ _ := integral_mono ((integrable_const c).indicator hEX_meas) (hf₁.add hf₂) fun xs ↦ by
          dsimp only [Pi.add_apply]; by_cases hxs : xs ∈ E_X
          · simp only [Set.indicator_of_mem hxs]; exact hpt xs
          · simp [Set.indicator_of_notMem hxs]
  have htv_le := probTvDist_prefixSampleLaw_hardBandit_le S_lay hβ0 hL S σ i k j T n
  rw [hBPlus, hBMinus, hbad_eq PPlus (S_lay.hardBandit_covariateLaw hβ0 hL S _ i),
    hbad_eq PMinus (S_lay.hardBandit_covariateLaw hβ0 hL S _ i)]
  exact (mul_le_mul_of_nonneg_left (by dsimp [c]; linarith)
    (pow_nonneg (S_lay.cellWidth_pos k).le d)).trans hle_int

end SingleBinTVAndStep3

end Papers.arxiv_2511_03708
