module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Amsel, Pratyush Avi, Tyler Chen, Feyza
   Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson, "Query Efficient
   Structured Matrix Learning", arXiv:2507.19290 (v2), https://arxiv.org/abs/2507.19290.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19290.TwoSidedSimAlg

import all Papers.arxiv_2507_19290.HutchinsonSketching
import all Papers.arxiv_2507_19290.QueryModel
import all Papers.arxiv_2507_19290.TwoSidedSimAlg
import all Papers.arxiv_2507_19290.TwoSidedSimParams
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Two-Sided Simulation Execution Trace and Right-Sketch Error Bounds

Proves the deterministic execution-trace equivalence (`twoSidedCoreAlg_run_eq_idealState`) and the
right-sketch high-probability bounds (`coreBadOpt_real_lt`, `coreBadCand_real_lt`) supporting
`\label{thm:main_opt_known}` (`main.tex` L497–589).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2507_19290

/-! ### 1. Idealized State Trajectory and Execution Correspondence -/

section Trace

/-- Idealized state trajectory of `twoSidedCoreAlg` evaluated using exact sketch responses
`W = Ψᵀ A` and `Z_{t, j} = A Π^{t, j}`. -/
def idealState {n K s r ℓ q m : ℕ} (hr : 0 < r) (hq : 0 < q) (hK : 0 < K)
    (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin m) ℝ)
    (Rmat : Fin (s + 1) → Fin r → Matrix (Fin n) (Fin ℓ) ℝ)
    (u : Fin (s + 1) → Fin q → Fin K.factorial) :
    (t : ℕ) → t ≤ s + 1 → Bool × Fin K × (Fin K → Bool) :=
  coreRunRounds hr hq hK mat ε M (Ψᵀ * A) Ψ Rmat u (fun t j ↦ A * Rmat t j)

/-- Base case `t = 0` of `idealState`. -/
lemma idealState_zero {n K s r ℓ q m : ℕ} (hr : 0 < r) (hq : 0 < q) (hK : 0 < K)
    (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin m) ℝ)
    (Rmat : Fin (s + 1) → Fin r → Matrix (Fin n) (Fin ℓ) ℝ)
    (u : Fin (s + 1) → Fin q → Fin K.factorial) :
    idealState hr hq hK mat ε M A Ψ Rmat u 0 (Nat.zero_le _) =
      (false, ⟨0, hK⟩, fun _ ↦ true) := by rfl

/-- Step case `t + 1` of `idealState`. -/
lemma idealState_succ {n K s r ℓ q m : ℕ} (hr : 0 < r) (hq : 0 < q) (hK : 0 < K)
    (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin m) ℝ)
    (Rmat : Fin (s + 1) → Fin r → Matrix (Fin n) (Fin ℓ) ℝ)
    (u : Fin (s + 1) → Fin q → Fin K.factorial)
    (t : ℕ) (ht : t + 1 ≤ s + 1) :
    idealState hr hq hK mat ε M A Ψ Rmat u (t + 1) ht =
      coreNextState hr hq hK mat ε M
        (idealState hr hq hK mat ε M A Ψ Rmat u t (Nat.le_of_succ_le ht))
        (Ψᵀ * A) Ψ (Rmat ⟨t, ht⟩) (u ⟨t, ht⟩) (fun j ↦ A * Rmat ⟨t, ht⟩ j) := by rfl

/-- Branch-indexed candidate mask along any adaptive right-sketch path `jSeq : Fin t → Fin r`,
completely independent of the left sketch `Ψ`. -/
def branchMask {n K s r ℓ : ℕ} (hK : 0 < K)
    (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (Rmat : Fin (s + 1) → Fin r → Matrix (Fin n) (Fin ℓ) ℝ) :
    (t : ℕ) → t ≤ s + 1 → (Fin t → Fin r) → (Fin K → Bool)
  | 0, _, _ => fun _ ↦ true
  | t + 1, ht, jSeq =>
    let prev := branchMask hK mat ε M A Rmat t (Nat.le_of_succ_le ht) fun a ↦ jSeq a.castSucc
    fun idx ↦ prev idx && by
      classical exact decide ((open scoped Matrix.Norms.Frobenius in
        ‖A * Rmat ⟨t, ht⟩ (jSeq (Fin.last t)) - mat idx * Rmat ⟨t, ht⟩ (jSeq (Fin.last t))‖) ≤
          (1 + ε / 12) * M)

private lemma coreNextState_fst_true {n K r ℓ q m : ℕ} (hr : 0 < r) (hq : 0 < q) (hK : 0 < K)
    (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ)
    (st : Bool × Fin K × (Fin K → Bool)) (W : Matrix (Fin m) (Fin n) ℝ)
    (Ψ : Matrix (Fin n) (Fin m) ℝ) (Rmat : Fin r → Matrix (Fin n) (Fin ℓ) ℝ)
    (u : Fin q → Fin K.factorial) (Z_fn : Fin r → Matrix (Fin n) (Fin ℓ) ℝ)
    (hst : st.1 = true) :
    coreNextState hr hq hK mat ε M st W Ψ Rmat u Z_fn = st := by
  rw [coreNextState_def]; simp [hst]

private lemma coreNextState_pick_true {n K r ℓ q m : ℕ} (hr : 0 < r) (hq : 0 < q) (hK : 0 < K)
    (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ)
    (st : Bool × Fin K × (Fin K → Bool)) (W : Matrix (Fin m) (Fin n) ℝ)
    (Ψ : Matrix (Fin n) (Fin m) ℝ) (Rmat : Fin r → Matrix (Fin n) (Fin ℓ) ℝ)
    (u : Fin q → Fin K.factorial) (Z_fn : Fin r → Matrix (Fin n) (Fin ℓ) ℝ)
    (hst : st.1 = false)
    (hpk : (corePickJStar hr hq hK mat ε M st.2.2 W Ψ Rmat u).1 = true) :
    coreNextState hr hq hK mat ε M st W Ψ Rmat u Z_fn =
      (false, st.2.1, fun idx ↦ st.2.2 idx && by
        classical exact decide ((open scoped Matrix.Norms.Frobenius in
          ‖Z_fn (corePickJStar hr hq hK mat ε M st.2.2 W Ψ Rmat u).2 -
            mat idx * Rmat (corePickJStar hr hq hK mat ε M st.2.2 W Ψ Rmat u).2‖) ≤
            (1 + ε / 12) * M)) := by
  rw [coreNextState_def]; simp [hst, hpk]

private lemma coreNextState_pick_false {n K r ℓ q m : ℕ} (hr : 0 < r) (hq : 0 < q) (hK : 0 < K)
    (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ)
    (st : Bool × Fin K × (Fin K → Bool)) (W : Matrix (Fin m) (Fin n) ℝ)
    (Ψ : Matrix (Fin n) (Fin m) ℝ) (Rmat : Fin r → Matrix (Fin n) (Fin ℓ) ℝ)
    (u : Fin q → Fin K.factorial) (Z_fn : Fin r → Matrix (Fin n) (Fin ℓ) ℝ)
    (hst : st.1 = false)
    (hpk : (corePickJStar hr hq hK mat ε M st.2.2 W Ψ Rmat u).1 = false) :
    coreNextState hr hq hK mat ε M st W Ψ Rmat u Z_fn =
      (true, coreBestIdx hr hq hK mat st.2.2 W Ψ Rmat u, st.2.2) := by
  rw [coreNextState_def]; simp [hst, hpk]

/-- Any active (`done = false`) state along `idealState` realizes `branchMask` for some path. -/
lemma idealState_mask_eq_branchMask {n K s r ℓ q m : ℕ} (hr : 0 < r) (hq : 0 < q) (hK : 0 < K)
    (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin m) ℝ)
    (Rmat : Fin (s + 1) → Fin r → Matrix (Fin n) (Fin ℓ) ℝ)
    (u : Fin (s + 1) → Fin q → Fin K.factorial) :
    ∀ (t : ℕ) (ht : t ≤ s + 1),
      (idealState hr hq hK mat ε M A Ψ Rmat u t ht).1 = false →
      ∃ jSeq : Fin t → Fin r,
        (idealState hr hq hK mat ε M A Ψ Rmat u t ht).2.2 =
          branchMask hK mat ε M A Rmat t ht jSeq
  | 0, _, _ => ⟨Fin.elim0, rfl⟩
  | t + 1, ht, hdone => by
    let prev := idealState hr hq hK mat ε M A Ψ Rmat u t (Nat.le_of_succ_le ht)
    let pick := corePickJStar hr hq hK mat ε M prev.2.2 (Ψᵀ * A) Ψ (Rmat ⟨t, ht⟩) (u ⟨t, ht⟩)
    have hdone' : (coreNextState hr hq hK mat ε M prev (Ψᵀ * A) Ψ (Rmat ⟨t, ht⟩) (u ⟨t, ht⟩)
        (fun j ↦ A * Rmat ⟨t, ht⟩ j)).1 = false := hdone
    by_cases hp1 : prev.1 = true
    · rw [coreNextState_fst_true _ _ _ _ _ _ _ _ _ _ _ _ hp1] at hdone'
      exact absurd (hp1.symm.trans hdone') (by simp)
    · have hp_f : prev.1 = false := Bool.eq_false_iff.mpr hp1
      by_cases hpk : pick.1 = true
      · obtain ⟨jPrev, hjPrev⟩ :=
          idealState_mask_eq_branchMask hr hq hK mat ε M A Ψ Rmat u t (Nat.le_of_succ_le ht) hp_f
        refine ⟨@Fin.snoc t (fun _ ↦ Fin r) jPrev pick.2, ?_⟩
        change (coreNextState hr hq hK mat ε M prev (Ψᵀ * A) Ψ (Rmat ⟨t, ht⟩) (u ⟨t, ht⟩)
          (fun j ↦ A * Rmat ⟨t, ht⟩ j)).2.2 = _
        rw [coreNextState_pick_true _ _ _ _ _ _ _ _ _ _ _ _ hp_f hpk]
        simp only [branchMask, Fin.snoc_last]
        have hcast : (fun a : Fin t ↦ (@Fin.snoc t (fun _ ↦ Fin r) jPrev pick.2) a.castSucc) =
            jPrev := funext fun a ↦ by simp [Fin.snoc_castSucc]
        rw [hcast, ← hjPrev]
      · have hpk_f : pick.1 = false := Bool.eq_false_iff.mpr hpk
        rw [coreNextState_pick_false _ _ _ _ _ _ _ _ _ _ _ _ hp_f hpk_f] at hdone'
        simp at hdone'

/-- `idealState` at step `t` depends only on `u a` for `a.1 < t`. -/
lemma idealState_eq_of_lt {n K s r ℓ q m : ℕ} (hr : 0 < r) (hq : 0 < q) (hK : 0 < K)
    (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin m) ℝ)
    (Rmat : Fin (s + 1) → Fin r → Matrix (Fin n) (Fin ℓ) ℝ)
    {u₁ u₂ : Fin (s + 1) → Fin q → Fin K.factorial} :
    ∀ (t : ℕ) (ht : t ≤ s + 1),
      (∀ a : Fin (s + 1), a.1 < t → u₁ a = u₂ a) →
      idealState hr hq hK mat ε M A Ψ Rmat u₁ t ht =
        idealState hr hq hK mat ε M A Ψ Rmat u₂ t ht
  | 0, _, _ => rfl
  | t + 1, ht, hu => by
    have ih := idealState_eq_of_lt hr hq hK mat ε M A Ψ Rmat t (Nat.le_of_succ_le ht)
      fun a ha ↦ hu a (lt_trans ha (Nat.lt_succ_self t))
    have hut : u₁ ⟨t, ht⟩ = u₂ ⟨t, ht⟩ := hu ⟨t, ht⟩ (Nat.lt_succ_self t)
    exact congr_arg₂ (fun st ut ↦ coreNextState hr hq hK mat ε M st (Ψᵀ * A) Ψ
      (Rmat ⟨t, ht⟩) ut (fun j ↦ A * Rmat ⟨t, ht⟩ j)) ih hut

private lemma coreRunRounds_congr_Z {n K s r ℓ q m : ℕ} (hr : 0 < r) (hq : 0 < q) (hK : 0 < K)
    (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin m) ℝ)
    (Rmat : Fin (s + 1) → Fin r → Matrix (Fin n) (Fin ℓ) ℝ)
    (u : Fin (s + 1) → Fin q → Fin K.factorial)
    {Z₁ Z₂ : Fin (s + 1) → Fin r → Matrix (Fin n) (Fin ℓ) ℝ} :
    ∀ (t : ℕ) (ht : t ≤ s + 1),
      (∀ a : Fin (s + 1), a.1 < t → Z₁ a = Z₂ a) →
      coreRunRounds hr hq hK mat ε M W Ψ Rmat u Z₁ t ht =
        coreRunRounds hr hq hK mat ε M W Ψ Rmat u Z₂ t ht
  | 0, _, _ => rfl
  | t + 1, ht, hZ => by
    have ih := coreRunRounds_congr_Z hr hq hK mat ε M W Ψ Rmat u t (Nat.le_of_succ_le ht)
      fun a ha ↦ hZ a (lt_trans ha (Nat.lt_succ_self t))
    have hZt : Z₁ ⟨t, ht⟩ = Z₂ ⟨t, ht⟩ := hZ ⟨t, ht⟩ (Nat.lt_succ_self t)
    exact congr_arg₂ (fun st Zt ↦ coreNextState hr hq hK mat ε M st W Ψ
      (Rmat ⟨t, ht⟩) (u ⟨t, ht⟩) Zt) ih hZt

private lemma twoSidedCoreAlg_evalPrefix_left {n : ℕ}
    (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty) (ε δ M : ℝ)
    (ω : TwoSidedCoreSpace F ε δ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (k : ℕ) (hk : k ≤ twoSidedCoreLeftCols F ε δ) (j : Fin k),
      (twoSidedCoreAlg F hF ε δ M).evalPrefix ω A k
        (hk.trans ((Nat.le_add_right _ _).trans_eq (twoSidedCoreQueries_def F ε δ).symm)) j =
        Aᵀ *ᵥ fun row ↦ coreLeftSketch F ε δ ω.2 row ⟨j.1, lt_of_lt_of_le j.isLt hk⟩
  | 0, _, j => Fin.elim0 j
  | k + 1, hk, j => by
    have hk_le : k ≤ twoSidedCoreLeftCols F ε δ := Nat.le_of_succ_le hk
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [AdaptiveMatvecAlg.evalPrefix_last]
      change matvecSide ((twoSidedCoreAlg F hF ε δ M).step
        ⟨k, hk.trans ((Nat.le_add_right _ _).trans_eq (twoSidedCoreQueries_def F ε δ).symm)⟩ ω
        _).1 A *ᵥ _ = _
      have hk_lt : k < twoSidedCoreLeftCols F ε δ := hk
      rw [twoSidedCoreAlg_step_left F hF ε δ M _ hk_lt, matvecSide_true]
      rfl
    · rw [AdaptiveMatvecAlg.evalPrefix_castSucc]
      exact twoSidedCoreAlg_evalPrefix_left F hF ε δ M ω A k hk_le i

private lemma twoSidedCoreAlg_extractW_eq {n : ℕ}
    (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty) (ε δ M : ℝ)
    (ω : TwoSidedCoreSpace F ε δ) (A : Matrix (Fin n) (Fin n) ℝ)
    {k : ℕ} (hm : twoSidedCoreLeftCols F ε δ ≤ k) (hk : k ≤ twoSidedCoreQueries F ε δ) :
    extractW hm ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A k hk) =
      (coreLeftSketch F ε δ ω.2)ᵀ * A := by
  ext a b
  have heq := evalPrefix_eq_of_le (twoSidedCoreAlg F hF ε δ M) ω A hm hk a
  have hleft := twoSidedCoreAlg_evalPrefix_left F hF ε δ M ω A
    (twoSidedCoreLeftCols F ε δ) le_rfl a
  change ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A k hk ⟨a.1, lt_of_lt_of_le a.isLt hm⟩) b = _
  rw [heq, hleft]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun row _ ↦ ?_
  ring

private lemma twoSidedCore_kt_le {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ)
    {t : ℕ} (ht : t ≤ twoSidedCoreRounds F + 1) :
    twoSidedCoreLeftCols F ε δ + t * twoSidedCoreRightCols F ε δ ≤
      twoSidedCoreQueries F ε δ := by
  rw [twoSidedCoreQueries_def]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _

private lemma twoSidedCore_ktc_le {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ)
    {t c : ℕ} (ht_lt : t < twoSidedCoreRounds F + 1) (hc : c ≤ twoSidedCoreRightCols F ε δ) :
    twoSidedCoreLeftCols F ε δ + t * twoSidedCoreRightCols F ε δ + c ≤
      twoSidedCoreQueries F ε δ := by
  rw [twoSidedCoreQueries_def]
  have h1 : t * twoSidedCoreRightCols F ε δ + c ≤
      (t + 1) * twoSidedCoreRightCols F ε δ := by
    rw [add_mul, one_mul]; exact Nat.add_le_add_left hc _
  have h2 : t * twoSidedCoreRightCols F ε δ + c ≤
      (twoSidedCoreRounds F + 1) * twoSidedCoreRightCols F ε δ :=
    h1.trans (Nat.mul_le_mul_right _ ht_lt)
  omega

private lemma evalPrefix_congr_len {n m : ℕ} {Ω Out : Type*} (alg : AdaptiveMatvecAlg n m Ω Out)
    (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (hk₁ : k₁ ≤ m) (hk₂ : k₂ ≤ m) (j : Fin k₁) :
    alg.evalPrefix ω A k₁ hk₁ j = alg.evalPrefix ω A k₂ hk₂ ⟨j.1, hk ▸ j.isLt⟩ := by
  subst hk; rfl

private lemma twoSidedCoreAlg_step_right {n : ℕ}
    (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty) (ε δ M : ℝ)
    (k : Fin (twoSidedCoreQueries F ε δ)) (hk : ¬k.1 < twoSidedCoreLeftCols F ε δ)
    (ω : TwoSidedCoreSpace F ε δ) (prev : Fin k.1 → Fin n → ℝ) :
    let mat : Fin F.card → Matrix (Fin n) (Fin n) ℝ := fun idx ↦ (finsetIdx F idx).1
    let Ψ := coreLeftSketch F ε δ ω.2
    let Rsk := fun t j ↦ coreRightSketch F ε δ ω.1.1 t j
    let hℓ := twoSidedCoreRightCols_pos F ε δ
    have hkm : k.1 < twoSidedCoreLeftCols F ε δ +
        (twoSidedCoreRounds F + 1) * twoSidedCoreRightCols F ε δ := by
      simpa [twoSidedCoreQueries_def] using k.isLt
    let i : Fin (twoSidedCoreRounds F + 1) :=
      ⟨(k.1 - twoSidedCoreLeftCols F ε δ) / twoSidedCoreRightCols F ε δ,
        (Nat.div_lt_iff_lt_mul hℓ).mpr (by omega)⟩
    let col : Fin (twoSidedCoreRightCols F ε δ) :=
      ⟨(k.1 - twoSidedCoreLeftCols F ε δ) % twoSidedCoreRightCols F ε δ, Nat.mod_lt _ hℓ⟩
    let W := extractW (Nat.le_of_not_lt hk) prev
    let st := coreRunRounds (twoSidedCoreRightSketches_pos F)
      (twoSidedCoreSampleSize_pos F δ) hF.card_pos mat ε M W Ψ Rsk ω.1.2
      (fun t _ ↦ extractZ (twoSidedCoreLeftCols F ε δ) (twoSidedCoreRightCols F ε δ)
        (twoSidedCoreRounds F) prev t) i.1 i.isLt.le
    (twoSidedCoreAlg F hF ε δ M).step k ω prev =
      if st.1 then (false, 0)
      else
        let pick := corePickJStar (twoSidedCoreRightSketches_pos F)
          (twoSidedCoreSampleSize_pos F δ) hF.card_pos mat ε M st.2.2 W Ψ (Rsk i) (ω.1.2 i)
        if pick.1 then (false, fun row ↦ Rsk i pick.2 row col) else (false, 0) :=
  twoSidedCoreAlg_step_right_def F hF ε δ M k hk ω prev

private lemma twoSidedCoreAlg_prefix_inner {n : ℕ}
    (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty) (ε δ M : ℝ)
    (ω : TwoSidedCoreSpace F ε δ) (A : Matrix (Fin n) (Fin n) ℝ)
    (t : ℕ) (ht_lt : t < twoSidedCoreRounds F + 1)
    (hIH : coreRunRounds (twoSidedCoreRightSketches_pos F) (twoSidedCoreSampleSize_pos F δ)
        hF.card_pos (fun idx ↦ (finsetIdx F idx).1) ε M
        (extractW (Nat.le_add_right _ _) ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A
          (twoSidedCoreLeftCols F ε δ + t * twoSidedCoreRightCols F ε δ)
          (twoSidedCore_kt_le F ε δ ht_lt.le)))
        (coreLeftSketch F ε δ ω.2) (fun a b ↦ coreRightSketch F ε δ ω.1.1 a b) ω.1.2
        (fun a _ ↦ extractZ (twoSidedCoreLeftCols F ε δ) (twoSidedCoreRightCols F ε δ)
          (twoSidedCoreRounds F) ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A
            (twoSidedCoreLeftCols F ε δ + t * twoSidedCoreRightCols F ε δ)
            (twoSidedCore_kt_le F ε δ ht_lt.le)) a) t ht_lt.le =
      idealState (twoSidedCoreRightSketches_pos F) (twoSidedCoreSampleSize_pos F δ)
        hF.card_pos (fun idx ↦ (finsetIdx F idx).1) ε M A (coreLeftSketch F ε δ ω.2)
        (fun a b ↦ coreRightSketch F ε δ ω.1.1 a b) ω.1.2 t ht_lt.le) :
    ∀ (c : ℕ) (hc : c ≤ twoSidedCoreRightCols F ε δ),
      (∀ a : Fin (twoSidedCoreRounds F + 1), a.1 < t →
        extractZ (twoSidedCoreLeftCols F ε δ) (twoSidedCoreRightCols F ε δ) (twoSidedCoreRounds F)
            ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A
              (twoSidedCoreLeftCols F ε δ + t * twoSidedCoreRightCols F ε δ + c)
              (twoSidedCore_ktc_le F ε δ ht_lt hc)) a =
          extractZ (twoSidedCoreLeftCols F ε δ) (twoSidedCoreRightCols F ε δ) (twoSidedCoreRounds F)
            ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A
              (twoSidedCoreLeftCols F ε δ + t * twoSidedCoreRightCols F ε δ)
              (twoSidedCore_kt_le F ε δ ht_lt.le)) a) ∧
      ∀ (col : Fin (twoSidedCoreRightCols F ε δ)) (hcol : col.1 < c),
        let st := idealState (twoSidedCoreRightSketches_pos F) (twoSidedCoreSampleSize_pos F δ)
          hF.card_pos (fun idx ↦ (finsetIdx F idx).1) ε M A (coreLeftSketch F ε δ ω.2)
          (fun a b ↦ coreRightSketch F ε δ ω.1.1 a b) ω.1.2 t ht_lt.le
        let pick := corePickJStar (twoSidedCoreRightSketches_pos F)
          (twoSidedCoreSampleSize_pos F δ) hF.card_pos (fun idx ↦ (finsetIdx F idx).1) ε M st.2.2
          ((coreLeftSketch F ε δ ω.2)ᵀ * A) (coreLeftSketch F ε δ ω.2)
          (fun b ↦ coreRightSketch F ε δ ω.1.1 ⟨t, ht_lt⟩ b) (ω.1.2 ⟨t, ht_lt⟩)
        st.1 = false → pick.1 = true →
          (twoSidedCoreAlg F hF ε δ M).evalPrefix ω A
            (twoSidedCoreLeftCols F ε δ + t * twoSidedCoreRightCols F ε δ + c)
            (twoSidedCore_ktc_le F ε δ ht_lt hc)
            ⟨twoSidedCoreLeftCols F ε δ + t * twoSidedCoreRightCols F ε δ + col.1,
              Nat.add_lt_add_left hcol _⟩ =
            A *ᵥ fun row ↦ coreRightSketch F ε δ ω.1.1 ⟨t, ht_lt⟩ pick.2 row col := by
  let s := twoSidedCoreRounds F
  let ℓ := twoSidedCoreRightCols F ε δ; let m := twoSidedCoreLeftCols F ε δ
  let mat : Fin F.card → Matrix (Fin n) (Fin n) ℝ := fun idx ↦ (finsetIdx F idx).1
  let Ψ := coreLeftSketch F ε δ ω.2
  let Rsk := fun a b ↦ coreRightSketch F ε δ ω.1.1 a b
  let kt := m + t * ℓ
  have hkt : kt ≤ twoSidedCoreQueries F ε δ := twoSidedCore_kt_le F ε δ ht_lt.le
  intro c
  induction c with
  | zero =>
    intro hc
    refine ⟨fun a _ ↦ rfl, fun col hcol ↦ absurd hcol (Nat.not_lt_zero _)⟩
  | succ c ih =>
    intro hc
    have hkc : kt + (c + 1) ≤ twoSidedCoreQueries F ε δ := twoSidedCore_ktc_le F ε δ ht_lt hc
    have hc_le : c ≤ ℓ := Nat.le_of_succ_le hc
    have hkc_prev : kt + c ≤ twoSidedCoreQueries F ε δ := twoSidedCore_ktc_le F ε δ ht_lt hc_le
    obtain ⟨ihZ, ihC⟩ := ih hc_le
    refine ⟨fun a ha ↦ ?_, fun col hcol hst_f hpk_t ↦ ?_⟩
    · ext row cl
      simp only [extractZ_apply]
      have hlt1 : m + a.1 * ℓ + cl.1 < kt := by
        have ha1 : a.1 + 1 ≤ t := ha
        have hmul : a.1 * ℓ + ℓ ≤ t * ℓ := by
          rw [← add_one_mul]; exact Nat.mul_le_mul_right ℓ ha1
        have hcl := cl.isLt
        dsimp only [kt]; omega
      have hlt2 : m + a.1 * ℓ + cl.1 < kt + (c + 1) := lt_of_lt_of_le hlt1 (Nat.le_add_right _ _)
      dsimp only [m, ℓ, kt] at hlt1 hlt2
      simp only [hlt1, hlt2, ↓reduceDIte]
      have hev := evalPrefix_eq_of_le (twoSidedCoreAlg F hF ε δ M) ω A
        (Nat.le_add_right kt (c + 1)) hkc ⟨m + a.1 * ℓ + cl.1, hlt1⟩
      exact congrFun hev row
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hcol) with hlt | heq_c
      · have hcast := (twoSidedCoreAlg F hF ε δ M).evalPrefix_castSucc ω A hkc
          ⟨m + t * ℓ + col.1, Nat.add_lt_add_left hlt _⟩
        exact (congrArg ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A
          (twoSidedCoreLeftCols F ε δ + t * twoSidedCoreRightCols F ε δ + (c + 1)) hkc)
          (Fin.ext rfl)).trans (hcast.trans (ihC col hlt hst_f hpk_t))
      · let st := idealState (twoSidedCoreRightSketches_pos F) (twoSidedCoreSampleSize_pos F δ)
          hF.card_pos mat ε M A Ψ Rsk ω.1.2 t ht_lt.le
        let pick := corePickJStar (twoSidedCoreRightSketches_pos F)
          (twoSidedCoreSampleSize_pos F δ) hF.card_pos mat ε M st.2.2
          (Ψᵀ * A) Ψ (fun b ↦ Rsk ⟨t, ht_lt⟩ b) (ω.1.2 ⟨t, ht_lt⟩)
        have hlast := (twoSidedCoreAlg F hF ε δ M).evalPrefix_last ω A (k := kt + c) hkc
        refine (congrArg ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A
          (twoSidedCoreLeftCols F ε δ + t * twoSidedCoreRightCols F ε δ + (c + 1)) hkc)
          (Fin.ext (by dsimp only [m, ℓ, kt]; rw [heq_c, Fin.val_last]))).trans (hlast.trans ?_)
        have hnot_lt : ¬(kt + c < m) := by dsimp [kt]; omega
        have hℓ_pos : 0 < ℓ := twoSidedCoreRightCols_pos F ε δ
        have hsub : kt + c - m = c + ℓ * t := by
          rw [show kt + c = m + (c + ℓ * t) by dsimp only [kt]; ring, Nat.add_sub_cancel_left]
        have hdiv : (kt + c - m) / ℓ = t := by
          rw [hsub, Nat.add_mul_div_left _ _ hℓ_pos, Nat.div_eq_of_lt hc, zero_add]
        have hmod : (kt + c - m) % ℓ = col.1 := by
          rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc, heq_c]
        have hi_eq : (⟨(kt + c - m) / ℓ, (Nat.div_lt_iff_lt_mul hℓ_pos).mpr
            (by dsimp only [s, ℓ, m, kt] at hkc ⊢; rw [twoSidedCoreQueries_def] at hkc; omega)⟩ :
            Fin (s + 1)) = ⟨t, ht_lt⟩ := Fin.ext hdiv
        have hcol_eq : (⟨(kt + c - m) % ℓ, Nat.mod_lt _ hℓ_pos⟩ : Fin ℓ) = col := Fin.ext hmod
        have hW_eq : extractW (Nat.le_of_not_lt hnot_lt)
            ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A (kt + c) hkc_prev) = Ψᵀ * A :=
          twoSidedCoreAlg_extractW_eq F hF ε δ M ω A (Nat.le_of_not_lt hnot_lt) hkc_prev
        have hW_eq0 : extractW (Nat.le_add_right m (t * ℓ))
            ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A kt hkt) = Ψᵀ * A :=
          twoSidedCoreAlg_extractW_eq F hF ε δ M ω A (Nat.le_add_right _ _) hkt
        have hst_eq : coreRunRounds (twoSidedCoreRightSketches_pos F)
              (twoSidedCoreSampleSize_pos F δ) hF.card_pos mat ε M
              (extractW (Nat.le_of_not_lt hnot_lt)
                ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A (kt + c) hkc_prev))
              Ψ Rsk ω.1.2
              (fun a _ ↦ extractZ m ℓ s
                ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A (kt + c) hkc_prev) a) t ht_lt.le =
            st := by
          rw [hW_eq, coreRunRounds_congr_Z (twoSidedCoreRightSketches_pos F)
            (twoSidedCoreSampleSize_pos F δ) hF.card_pos mat ε M (Ψᵀ * A) Ψ Rsk ω.1.2
            (Z₁ := fun a _ ↦ extractZ m ℓ s
              ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A (kt + c) hkc_prev) a)
            (Z₂ := fun a _ ↦ extractZ m ℓ s
              ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A kt hkt) a) t ht_lt.le
            (fun a ha ↦ funext fun _ ↦ ihZ a ha)]
          dsimp only [m, ℓ, s, kt, mat, Ψ, Rsk, st] at hW_eq0 ⊢
          rw [← hW_eq0]
          exact hIH
        rw [twoSidedCoreAlg_step_right F hF ε δ M ⟨kt + c, hkc⟩ hnot_lt]
        have hi_lt : (kt + c - m) / ℓ < s + 1 :=
          (Nat.div_lt_iff_lt_mul hℓ_pos).mpr (by
            dsimp only [s, ℓ, m, kt] at hkc ⊢; rw [twoSidedCoreQueries_def] at hkc; omega)
        let i_cur : Fin (s + 1) := ⟨(kt + c - m) / ℓ, hi_lt⟩
        let col_cur : Fin ℓ := ⟨(kt + c - m) % ℓ, Nat.mod_lt _ hℓ_pos⟩
        let st_cur := coreRunRounds (twoSidedCoreRightSketches_pos F)
          (twoSidedCoreSampleSize_pos F δ) hF.card_pos mat ε M
          (extractW (Nat.le_of_not_lt hnot_lt)
            ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A (kt + c) hkc_prev))
          Ψ Rsk ω.1.2 (fun a _ ↦ extractZ m ℓ s
            ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A (kt + c) hkc_prev) a)
          i_cur.1 i_cur.isLt.le
        have hst_i : st_cur = st := by
          dsimp only [st_cur]
          convert hst_eq using 2
        have hst_f' : st.1 = false := hst_f
        have hpick_eq : corePickJStar (twoSidedCoreRightSketches_pos F)
            (twoSidedCoreSampleSize_pos F δ) hF.card_pos mat ε M st.2.2
            (extractW (Nat.le_of_not_lt hnot_lt)
              ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A (kt + c) hkc_prev))
            Ψ (Rsk ⟨t, ht_lt⟩) (ω.1.2 ⟨t, ht_lt⟩) = pick := by
          rw [hW_eq]
        have hpk_t' : pick.1 = true := hpk_t
        have hstep_eq : (if st_cur.1 = true then (false, 0)
            else
              let pick' := corePickJStar (twoSidedCoreRightSketches_pos F)
                (twoSidedCoreSampleSize_pos F δ) hF.card_pos mat ε M st_cur.2.2
                (extractW (Nat.le_of_not_lt hnot_lt)
                  ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A (kt + c) hkc_prev))
                Ψ (Rsk i_cur) (ω.1.2 i_cur)
              if pick'.1 = true then (false, fun row ↦ Rsk i_cur pick'.2 row col_cur)
              else (false, 0)) =
            (false, fun row ↦ Rsk ⟨t, ht_lt⟩ pick.2 row col) := by
          simp only [hst_i, hst_f', Bool.false_eq_true, ↓reduceIte]
          have hd_fin : i_cur = ⟨t, ht_lt⟩ := hi_eq
          have hcol_fin : col_cur = col := hcol_eq
          simp only [hd_fin, hpick_eq, hpk_t', ↓reduceIte, hcol_fin]
        dsimp only
        dsimp only [st_cur, i_cur, col_cur, m, ℓ, s, kt, mat, Ψ, Rsk] at hstep_eq ⊢
        rw [hstep_eq, matvecSide_false]

private lemma twoSidedCoreAlg_prefix_outer {n : ℕ}
    (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty) (ε δ M : ℝ)
    (ω : TwoSidedCoreSpace F ε δ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (t : ℕ) (ht : t ≤ twoSidedCoreRounds F + 1),
      coreRunRounds (twoSidedCoreRightSketches_pos F) (twoSidedCoreSampleSize_pos F δ)
          hF.card_pos (fun idx ↦ (finsetIdx F idx).1) ε M
          (extractW (Nat.le_add_right _ _) ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A
            (twoSidedCoreLeftCols F ε δ + t * twoSidedCoreRightCols F ε δ)
            (twoSidedCore_kt_le F ε δ ht)))
          (coreLeftSketch F ε δ ω.2) (fun a b ↦ coreRightSketch F ε δ ω.1.1 a b) ω.1.2
          (fun a _ ↦ extractZ (twoSidedCoreLeftCols F ε δ) (twoSidedCoreRightCols F ε δ)
            (twoSidedCoreRounds F) ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A
              (twoSidedCoreLeftCols F ε δ + t * twoSidedCoreRightCols F ε δ)
              (twoSidedCore_kt_le F ε δ ht)) a) t ht =
        idealState (twoSidedCoreRightSketches_pos F) (twoSidedCoreSampleSize_pos F δ)
          hF.card_pos (fun idx ↦ (finsetIdx F idx).1) ε M A (coreLeftSketch F ε δ ω.2)
          (fun a b ↦ coreRightSketch F ε δ ω.1.1 a b) ω.1.2 t ht
  | 0, _ => rfl
  | t + 1, ht => by
    let s := twoSidedCoreRounds F; let ℓ := twoSidedCoreRightCols F ε δ
    let m := twoSidedCoreLeftCols F ε δ
    let mat : Fin F.card → Matrix (Fin n) (Fin n) ℝ := fun idx ↦ (finsetIdx F idx).1
    let Ψ := coreLeftSketch F ε δ ω.2
    let Rsk := fun a b ↦ coreRightSketch F ε δ ω.1.1 a b
    have hkt1 : m + (t + 1) * ℓ ≤ twoSidedCoreQueries F ε δ := twoSidedCore_kt_le F ε δ ht
    have ht_lt : t < s + 1 := ht
    have hkt : m + t * ℓ ≤ twoSidedCoreQueries F ε δ := twoSidedCore_kt_le F ε δ ht_lt.le
    have ih := twoSidedCoreAlg_prefix_outer F hF ε δ M ω A t ht_lt.le
    have hinner := twoSidedCoreAlg_prefix_inner F hF ε δ M ω A t ht_lt ih ℓ le_rfl
    have hkt_eq : m + t * ℓ + ℓ = m + (t + 1) * ℓ := by ring
    have hW0 := twoSidedCoreAlg_extractW_eq F hF ε δ M ω A (Nat.le_add_right m (t * ℓ)) hkt
    have hW1 := twoSidedCoreAlg_extractW_eq F hF ε δ M ω A
      (Nat.le_add_right m ((t + 1) * ℓ)) hkt1
    have hZ_prev : ∀ (a : Fin (s + 1)), a.1 < t →
        extractZ m ℓ s ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A (m + (t + 1) * ℓ) hkt1) a =
          extractZ m ℓ s ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A (m + t * ℓ) hkt) a := by
      intro a ha
      have h1 : extractZ m ℓ s
          ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A (m + (t + 1) * ℓ) hkt1) a =
          extractZ m ℓ s ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A (m + t * ℓ + ℓ)
            (hkt_eq ▸ hkt1)) a := by
        ext row col
        simp only [extractZ_apply]
        have hlt_l : m + a.1 * ℓ + col.1 < m + (t + 1) * ℓ := by
          have ha1 : a.1 + 1 ≤ t := ha
          have hmul : a.1 * ℓ + ℓ ≤ t * ℓ := by
            rw [← add_one_mul]; exact Nat.mul_le_mul_right ℓ ha1
          have hcl := col.isLt
          omega
        have hlt_r : m + a.1 * ℓ + col.1 < m + t * ℓ + ℓ := by omega
        simp only [hlt_l, hlt_r, ↓reduceDIte]
        exact congrFun (evalPrefix_congr_len (twoSidedCoreAlg F hF ε δ M) ω A
          hkt_eq.symm hkt1 (hkt_eq ▸ hkt1) _) row
      exact h1.trans (hinner.1 a ha)
    have hcongr_prev : coreRunRounds (twoSidedCoreRightSketches_pos F)
        (twoSidedCoreSampleSize_pos F δ) hF.card_pos mat ε M
        (extractW (Nat.le_add_right m ((t + 1) * ℓ))
          ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A (m + (t + 1) * ℓ) hkt1))
        Ψ Rsk ω.1.2 (fun a _ ↦ extractZ m ℓ s
          ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A (m + (t + 1) * ℓ) hkt1) a)
        t ht_lt.le =
      idealState (twoSidedCoreRightSketches_pos F) (twoSidedCoreSampleSize_pos F δ)
        hF.card_pos mat ε M A Ψ Rsk ω.1.2 t ht_lt.le := by
      rw [hW1, coreRunRounds_congr_Z (twoSidedCoreRightSketches_pos F)
        (twoSidedCoreSampleSize_pos F δ) hF.card_pos mat ε M (Ψᵀ * A) Ψ Rsk ω.1.2
        (Z₁ := fun a _ ↦ extractZ m ℓ s
          ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A (m + (t + 1) * ℓ) hkt1) a)
        (Z₂ := fun a _ ↦ extractZ m ℓ s
          ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A (m + t * ℓ) hkt) a) t ht_lt.le
        (fun a ha ↦ funext fun _ ↦ hZ_prev a ha)]
      dsimp only [m, ℓ, s, mat, Ψ, Rsk] at hW0 ⊢
      rw [← hW0]
      exact ih
    rw [coreRunRounds_succ, idealState_succ]
    dsimp only [m, ℓ, s, mat, Ψ, Rsk] at hcongr_prev hW1
    rw [hcongr_prev, hW1]
    by_cases hdone : (idealState (twoSidedCoreRightSketches_pos F)
        (twoSidedCoreSampleSize_pos F δ) hF.card_pos (fun idx ↦ (finsetIdx F idx).1) ε M A
        (coreLeftSketch F ε δ ω.2) (fun a b ↦ coreRightSketch F ε δ ω.1.1 a b)
        ω.1.2 t ht_lt.le).1 = true
    · rw [coreNextState_fst_true _ _ _ _ _ _ _ _ _ _ _ _ hdone,
        coreNextState_fst_true _ _ _ _ _ _ _ _ _ _ _ _ hdone]
    · have hdone_f : (idealState (twoSidedCoreRightSketches_pos F)
          (twoSidedCoreSampleSize_pos F δ) hF.card_pos (fun idx ↦ (finsetIdx F idx).1) ε M A
          (coreLeftSketch F ε δ ω.2) (fun a b ↦ coreRightSketch F ε δ ω.1.1 a b)
          ω.1.2 t ht_lt.le).1 = false := Bool.eq_false_iff.mpr hdone
      by_cases hpick : (corePickJStar (twoSidedCoreRightSketches_pos F)
          (twoSidedCoreSampleSize_pos F δ) hF.card_pos (fun idx ↦ (finsetIdx F idx).1) ε M
          (idealState (twoSidedCoreRightSketches_pos F) (twoSidedCoreSampleSize_pos F δ)
            hF.card_pos (fun idx ↦ (finsetIdx F idx).1) ε M A (coreLeftSketch F ε δ ω.2)
            (fun a b ↦ coreRightSketch F ε δ ω.1.1 a b) ω.1.2 t ht_lt.le).2.2
          ((coreLeftSketch F ε δ ω.2)ᵀ * A) (coreLeftSketch F ε δ ω.2)
          (fun b ↦ coreRightSketch F ε δ ω.1.1 ⟨t, ht⟩ b) (ω.1.2 ⟨t, ht⟩)).1 = true
      · rw [coreNextState_pick_true _ _ _ _ _ _ _ _ _ _ _ _ hdone_f hpick,
          coreNextState_pick_true _ _ _ _ _ _ _ _ _ _ _ _ hdone_f hpick]
        let st_e := idealState (twoSidedCoreRightSketches_pos F)
          (twoSidedCoreSampleSize_pos F δ) hF.card_pos (fun idx ↦ (finsetIdx F idx).1) ε M A
          (coreLeftSketch F ε δ ω.2) (fun a b ↦ coreRightSketch F ε δ ω.1.1 a b)
          ω.1.2 t ht_lt.le
        let pick_e := corePickJStar (twoSidedCoreRightSketches_pos F)
          (twoSidedCoreSampleSize_pos F δ) hF.card_pos (fun idx ↦ (finsetIdx F idx).1)
          ε M st_e.2.2 ((coreLeftSketch F ε δ ω.2)ᵀ * A) (coreLeftSketch F ε δ ω.2)
          (fun b ↦ coreRightSketch F ε δ ω.1.1 ⟨t, ht⟩ b) (ω.1.2 ⟨t, ht⟩)
        have hZ_eq : extractZ m ℓ s
            ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A (m + (t + 1) * ℓ) hkt1) ⟨t, ht⟩ =
            A * coreRightSketch F ε δ ω.1.1 ⟨t, ht⟩ pick_e.2 := by
          ext row col
          simp only [extractZ_apply]
          have hlt_q : m + t * ℓ + col.1 < m + (t + 1) * ℓ := by
            have hcl := col.isLt; rw [add_mul, one_mul]; omega
          simp only [hlt_q, ↓reduceDIte]
          have hcol := hinner.2 col col.isLt hdone_f hpick
          have hlen := evalPrefix_congr_len (twoSidedCoreAlg F hF ε δ M) ω A hkt_eq.symm
            hkt1 (hkt_eq ▸ hkt1) ⟨m + t * ℓ + col.1, hlt_q⟩
          dsimp only [m, ℓ, s, mat, Ψ, Rsk] at hcol hlen ⊢
          calc (twoSidedCoreAlg F hF ε δ M).evalPrefix ω A
                (twoSidedCoreLeftCols F ε δ + (t + 1) * twoSidedCoreRightCols F ε δ) hkt1
                ⟨twoSidedCoreLeftCols F ε δ + t * twoSidedCoreRightCols F ε δ + col.1, hlt_q⟩ row
              = (twoSidedCoreAlg F hF ε δ M).evalPrefix ω A
                  (twoSidedCoreLeftCols F ε δ + t * twoSidedCoreRightCols F ε δ +
                    twoSidedCoreRightCols F ε δ) (hkt_eq ▸ hkt1)
                  ⟨twoSidedCoreLeftCols F ε δ + t * twoSidedCoreRightCols F ε δ + col.1,
                    by dsimp only [m, ℓ] at hlt_q; omega⟩ row :=
                  congrFun hlen row
            _ = (A *ᵥ fun r0 ↦ coreRightSketch F ε δ ω.1.1 ⟨t, ht_lt⟩ pick_e.2 r0 col) row :=
                  congrFun hcol row
            _ = (A * coreRightSketch F ε δ ω.1.1 ⟨t, ht⟩ pick_e.2) row col := by
                  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        dsimp only [m, ℓ, s, st_e, pick_e] at hZ_eq
        rw [hZ_eq]
      · have hpick_f : (corePickJStar (twoSidedCoreRightSketches_pos F)
            (twoSidedCoreSampleSize_pos F δ) hF.card_pos (fun idx ↦ (finsetIdx F idx).1) ε M
            (idealState (twoSidedCoreRightSketches_pos F) (twoSidedCoreSampleSize_pos F δ)
              hF.card_pos (fun idx ↦ (finsetIdx F idx).1) ε M A (coreLeftSketch F ε δ ω.2)
              (fun a b ↦ coreRightSketch F ε δ ω.1.1 a b) ω.1.2 t ht_lt.le).2.2
            ((coreLeftSketch F ε δ ω.2)ᵀ * A) (coreLeftSketch F ε δ ω.2)
            (fun b ↦ coreRightSketch F ε δ ω.1.1 ⟨t, ht⟩ b) (ω.1.2 ⟨t, ht⟩)).1 = false :=
          Bool.eq_false_iff.mpr hpick
        rw [coreNextState_pick_false _ _ _ _ _ _ _ _ _ _ _ _ hdone_f hpick_f,
          coreNextState_pick_false _ _ _ _ _ _ _ _ _ _ _ _ hdone_f hpick_f]

/-- Executing `twoSidedCoreAlg` matches running `idealState` for `s + 1` rounds. -/
theorem twoSidedCoreAlg_run_eq_idealState {n : ℕ}
    (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty) (ε δ M : ℝ)
    (ω : TwoSidedCoreSpace F ε δ) (A : Matrix (Fin n) (Fin n) ℝ) :
    let s := twoSidedCoreRounds F; let r := twoSidedCoreRightSketches F
    let ℓ := twoSidedCoreRightCols F ε δ
    let mat : Fin F.card → Matrix (Fin n) (Fin n) ℝ := fun idx ↦ (finsetIdx F idx).1
    let Ψ := coreLeftSketch F ε δ ω.2
    let Rsk : Fin (s + 1) → Fin r → Matrix (Fin n) (Fin ℓ) ℝ :=
      fun a b ↦ coreRightSketch F ε δ ω.1.1 a b
    let stEnd := idealState (twoSidedCoreRightSketches_pos F)
      (twoSidedCoreSampleSize_pos F δ) hF.card_pos mat ε M A Ψ Rsk ω.1.2 (s + 1) le_rfl
    (twoSidedCoreAlg F hF ε δ M).run ω A =
      if stEnd.1 then mat stEnd.2.1 else mat ⟨0, hF.card_pos⟩ := by
  intro s r ℓ mat Ψ Rsk stEnd
  rw [AdaptiveMatvecAlg.run_def, twoSidedCoreAlg_output_def, AdaptiveMatvecAlg.evalAnswers_def]
  have hQ : twoSidedCoreQueries F ε δ =
      twoSidedCoreLeftCols F ε δ + (s + 1) * twoSidedCoreRightCols F ε δ :=
    twoSidedCoreQueries_def F ε δ
  have hW : extractW ((Nat.le_add_right _ _).trans_eq hQ.symm)
      ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A (twoSidedCoreQueries F ε δ) le_rfl) =
      extractW (Nat.le_add_right _ _) ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A
        (twoSidedCoreLeftCols F ε δ + (s + 1) * twoSidedCoreRightCols F ε δ)
        (twoSidedCore_kt_le F ε δ le_rfl)) := by
    ext a b
    simp only [extractW_apply]
    exact congrFun (evalPrefix_congr_len _ ω A hQ le_rfl _ _) b
  have hZ : ∀ (t : Fin (s + 1)) (_ : Unit),
      extractZ (twoSidedCoreLeftCols F ε δ) (twoSidedCoreRightCols F ε δ) s
        ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A (twoSidedCoreQueries F ε δ) le_rfl) t =
      extractZ (twoSidedCoreLeftCols F ε δ) (twoSidedCoreRightCols F ε δ) s
        ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A
          (twoSidedCoreLeftCols F ε δ + (s + 1) * twoSidedCoreRightCols F ε δ)
          (twoSidedCore_kt_le F ε δ le_rfl)) t := by
    intro t _; ext row col
    simp only [extractZ_apply, hQ]
    split_ifs <;> [exact congrFun (evalPrefix_congr_len _ ω A hQ le_rfl _ _) row; rfl]
  have hst : coreRunRounds (twoSidedCoreRightSketches_pos F) (twoSidedCoreSampleSize_pos F δ)
        hF.card_pos mat ε M
        (extractW ((Nat.le_add_right _ _).trans_eq hQ.symm)
          ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A (twoSidedCoreQueries F ε δ) le_rfl))
        Ψ Rsk ω.1.2
        (fun t _ ↦ extractZ (twoSidedCoreLeftCols F ε δ) (twoSidedCoreRightCols F ε δ)
          s ((twoSidedCoreAlg F hF ε δ M).evalPrefix ω A (twoSidedCoreQueries F ε δ) le_rfl) t)
        (s + 1) le_rfl = stEnd := by
    rw [hW, coreRunRounds_congr_Z (twoSidedCoreRightSketches_pos F)
      (twoSidedCoreSampleSize_pos F δ) hF.card_pos mat ε M _ Ψ Rsk ω.1.2 _ _
      (fun a _ ↦ funext fun x ↦ hZ a x)]
    exact twoSidedCoreAlg_prefix_outer F hF ε δ M ω A (s + 1) le_rfl
  dsimp only
  rw [show (fun t j ↦ coreRightSketch F ε δ ω.1.1 t j) = Rsk from rfl, hst]

end Trace

/-! ### 2. Hutchinson Failure Helpers and Right-Sketch High-Probability Bounds -/

section RightEvents

/-- Failure-probability specialization of `fact_hutch_standard_pi`. -/
lemma fact_hutch_standard_pi_fail_lt {n ℓ : ℕ} {m : Type*} [Fintype m]
    (C : Matrix m (Fin n) ℝ) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hℓ : 41 * Real.log (2 / δ) / ε ^ 2 ≤ (ℓ : ℝ)) :
    (rademacherSketchMeasure n ℓ).real
      {ω | ¬((1 - ε) * (open scoped Matrix.Norms.Frobenius in ‖C‖) ≤
          (open scoped Matrix.Norms.Frobenius in
            ‖C * scaledRademacherSketch n ℓ (fun q i ↦ ω (q, i))‖) ∧
          (open scoped Matrix.Norms.Frobenius in
            ‖C * scaledRademacherSketch n ℓ (fun q i ↦ ω (q, i))‖) ≤
          (1 + ε) * (open scoped Matrix.Norms.Frobenius in ‖C‖))} < δ :=
  fact_hutch_standard_fail_lt (iIndepFun_rademacherSketchMeasure n ℓ)
    (hasLaw_rademacherSketchMeasure n ℓ) C hε0 hε1 hδ0 hδ1 hℓ

/-- Transposed left-sketch failure-probability specialization of `fact_hutch_standard_pi`. -/
lemma fact_hutch_standard_pi_transpose_fail_lt {n ℓ : ℕ} {m : Type*} [Fintype m]
    (C : Matrix (Fin n) m ℝ) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hℓ : 41 * Real.log (2 / δ) / ε ^ 2 ≤ (ℓ : ℝ)) :
    (rademacherSketchMeasure n ℓ).real
      {ω | ¬((1 - ε) * (open scoped Matrix.Norms.Frobenius in ‖C‖) ≤
          (open scoped Matrix.Norms.Frobenius in
            ‖(scaledRademacherSketch n ℓ (fun q i ↦ ω (q, i)))ᵀ * C‖) ∧
          (open scoped Matrix.Norms.Frobenius in
            ‖(scaledRademacherSketch n ℓ (fun q i ↦ ω (q, i)))ᵀ * C‖) ≤
          (1 + ε) * (open scoped Matrix.Norms.Frobenius in ‖C‖))} < δ := by
  have hlt := fact_hutch_standard_pi_fail_lt Cᵀ hε0 hε1 hδ0 hδ1 hℓ
  convert hlt using 2
  ext ω
  simp only [Set.mem_ofPred_eq]
  have h1 : (open scoped Matrix.Norms.Frobenius in ‖Cᵀ‖) =
      (open scoped Matrix.Norms.Frobenius in ‖C‖) := frobenius_norm_transpose C
  have h2 : (open scoped Matrix.Norms.Frobenius in
      ‖(scaledRademacherSketch n ℓ (fun q i ↦ ω (q, i)))ᵀ * C‖) =
      (open scoped Matrix.Norms.Frobenius in
        ‖Cᵀ * scaledRademacherSketch n ℓ (fun q i ↦ ω (q, i))‖) := by
    rw [← frobenius_norm_transpose (Cᵀ * scaledRademacherSketch n ℓ (fun q i ↦ ω (q, i))),
      Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [h1, h2]

/-- Bad event 1: some right sketch `Π^{i, j}` fails to preserve `‖A - B_opt‖_F` within
`1 + ε / 12`. -/
def CoreBadOpt {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ M : ℝ)
    (A B_opt : Matrix (Fin n) (Fin n) ℝ) : Set (TwoSidedCoreSpace F ε δ) :=
  {ω | ∃ (i : Fin (twoSidedCoreRounds F + 1)) (j : Fin (twoSidedCoreRightSketches F)),
    (1 + ε / 12) * M <
      (open scoped Matrix.Norms.Frobenius in ‖(A - B_opt) * coreRightSketch F ε δ ω.1.1 i j‖)}

/-- Bad event 2: some `(3 + ε) * M`-bad candidate `B ∈ F` goes undetected across all `r` sketches
in some round `i`. -/
def CoreBadCand {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ M : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Set (TwoSidedCoreSpace F ε δ) :=
  {ω | ∃ (i : Fin (twoSidedCoreRounds F + 1)) (B : Matrix (Fin n) (Fin n) ℝ),
    B ∈ F ∧ (3 + ε) * M < (open scoped Matrix.Norms.Frobenius in ‖A - B‖) ∧
      ∀ j : Fin (twoSidedCoreRightSketches F),
        (open scoped Matrix.Norms.Frobenius in ‖(A - B) * coreRightSketch F ε δ ω.1.1 i j‖) ≤
          (3 + 3 * ε / 4) * M}

/-- Probability bound `< δ / 4` on `CoreBadOpt`. -/
lemma coreBadOpt_real_lt {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF16 : 16 ≤ F.card) {ε δ M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A B_opt : Matrix (Fin n) (Fin n) ℝ)
    (hBopt : (open scoped Matrix.Norms.Frobenius in ‖A - B_opt‖) ≤ M) :
    (twoSidedCoreMeasure F ε δ).real (CoreBadOpt F ε δ M A B_opt) < δ / 4 := by
  let s := twoSidedCoreRounds F; let r := twoSidedCoreRightSketches F
  let ℓ := twoSidedCoreRightCols F ε δ
  obtain ⟨⟨hs_ge2, _, _, _⟩, ⟨hr_ge2, _, _⟩, ⟨hℓ_lo, _⟩, _, _⟩ :=
    core_param_bounds hF16 hε0 hε1 hδ0 hδ1
  let δ' := δ / (4 * (s + 1 : ℝ) * (r : ℝ))
  have hs1_pos : (0 : ℝ) < s + 1 := by positivity
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs_ge2
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr_ge2
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  have hε'0 : 0 < ε / 12 := by positivity
  have hε'1 : ε / 12 < 1 := by linarith
  let badR (p : Fin (s + 1) × Fin r) : Set (TwoSidedCoreSpace F ε δ) :=
    {ω | (1 + ε / 12) * M <
      (open scoped Matrix.Norms.Frobenius in ‖(A - B_opt) * coreRightSketch F ε δ ω.1.1 p.1 p.2‖)}
  have hbad_eq : CoreBadOpt F ε δ M A B_opt = ⋃ p : Fin (s + 1) × Fin r, badR p := by
    ext ω; simp [CoreBadOpt, badR, Prod.exists]; rfl
  have hmp (p : Fin (s + 1) × Fin r) :
      MeasurePreserving (fun ω : TwoSidedCoreSpace F ε δ ↦ ω.1.1 p)
        (twoSidedCoreMeasure F ε δ) (rademacherSketchMeasure n ℓ) :=
    (measurePreserving_eval (fun _ : Fin (s + 1) × Fin r ↦ rademacherSketchMeasure n ℓ) p).comp
      ((measurePreserving_fst (μ := twoSidedCoreRightMeasure F ε δ)
        (ν := twoSidedCoreSampleMeasure F δ)).comp
        (measurePreserving_fst (μ := (twoSidedCoreRightMeasure F ε δ).prod
          (twoSidedCoreSampleMeasure F δ)) (ν := rademacherSketchMeasure n _)))
  have hbad_lt (p : Fin (s + 1) × Fin r) :
      (twoSidedCoreMeasure F ε δ).real (badR p) < δ' := by
    let E : Set (Fin ℓ × Fin n → ℝ) :=
      {w | ¬((1 - ε / 12) * (open scoped Matrix.Norms.Frobenius in ‖A - B_opt‖) ≤
        (open scoped Matrix.Norms.Frobenius in
          ‖(A - B_opt) * scaledRademacherSketch n ℓ (fun q i ↦ w (q, i))‖) ∧
        (open scoped Matrix.Norms.Frobenius in
          ‖(A - B_opt) * scaledRademacherSketch n ℓ (fun q i ↦ w (q, i))‖) ≤
        (1 + ε / 12) * (open scoped Matrix.Norms.Frobenius in ‖A - B_opt‖))}
    have hE_meas : NullMeasurableSet E (rademacherSketchMeasure n ℓ) := by
      have hm : Measurable (fun w : Fin ℓ × Fin n → ℝ ↦ open scoped Matrix.Norms.Frobenius in
          ‖(A - B_opt) * scaledRademacherSketch n ℓ (fun q i ↦ w (q, i))‖) := by
        refine measurable_frobeniusNorm _ fun row col ↦ ?_
        simp only [Matrix.mul_apply, scaledRademacherSketch_apply]; fun_prop
      exact ((measurableSet_le measurable_const hm).inter
        (measurableSet_le hm measurable_const)).compl.nullMeasurableSet
    have hsub : badR p ⊆ (fun ω : TwoSidedCoreSpace F ε δ ↦ ω.1.1 p) ⁻¹' E := by
      intro ω hω ⟨_, hhi⟩
      have hle : (1 + ε / 12) * (open scoped Matrix.Norms.Frobenius in ‖A - B_opt‖) ≤
          (1 + ε / 12) * M := mul_le_mul_of_nonneg_left hBopt (by positivity)
      exact not_le_of_gt hω (hhi.trans hle)
    have hpre : (twoSidedCoreMeasure F ε δ).real ((fun ω ↦ ω.1.1 p) ⁻¹' E) =
        (rademacherSketchMeasure n ℓ).real E := by
      rw [measureReal_def, (hmp p).measure_preimage hE_meas, ← measureReal_def]
    exact (measureReal_mono hsub).trans_lt (hpre ▸
      fact_hutch_standard_pi_fail_lt (A - B_opt) hε'0 hε'1 hδ'0 hδ'1 hℓ_lo)
  rw [hbad_eq]
  have hne : (Finset.univ : Finset (Fin (s + 1) × Fin r)).Nonempty :=
    ⟨(⟨0, Nat.succ_pos s⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  calc (twoSidedCoreMeasure F ε δ).real (⋃ p, badR p)
      ≤ ∑ p : Fin (s + 1) × Fin r, (twoSidedCoreMeasure F ε δ).real (badR p) :=
        measureReal_iUnion_fintype_le badR
    _ < ∑ _p : Fin (s + 1) × Fin r, δ' := Finset.sum_lt_sum_of_nonempty hne fun p _ ↦ hbad_lt p
    _ = ((s + 1 : ℝ) * (r : ℝ)) * (δ / (4 * (s + 1 : ℝ) * (r : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul, δ']
    _ = δ / 4 := by field_simp [hs1_pos.ne', hr_pos.ne']

/-- Probability bound `< δ / 4` on `CoreBadCand`. -/
lemma coreBadCand_real_lt {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF16 : 16 ≤ F.card) {ε δ M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (twoSidedCoreMeasure F ε δ).real (CoreBadCand F ε δ M A) < δ / 4 := by
  by_cases hM_nn : 0 ≤ M
  · let s := twoSidedCoreRounds F; let r := twoSidedCoreRightSketches F
    let ℓ := twoSidedCoreRightCols F ε δ; let L := Real.log (F.card : ℝ)
    obtain ⟨_, hL_pos, _, _, _, _, _⟩ := core_L_props hF16 hδ0 hδ1
    obtain ⟨⟨hs_ge2, _, _, _⟩, ⟨hr_ge2, _, hF_le_Lr⟩, ⟨_, hℓ_hi⟩, _, _⟩ :=
      core_param_bounds hF16 hε0 hε1 hδ0 hδ1
    let δ₀ := δ / (4 * (s + 1 : ℝ) * L)
    have hL2 : 2 < L := lt_trans Real.exp_one_gt_two (core_L_props hF16 hδ0 hδ1).1
    have hs1_pos : (0 : ℝ) < s + 1 := by positivity
    have hδ₀0 : 0 < δ₀ := by positivity
    have hδ₀1 : δ₀ < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
    have hε'0 : 0 < ε / 48 := by positivity
    have hε'1 : ε / 48 < 1 := by linarith
    let badSet : Finset (Matrix (Fin n) (Fin n) ℝ) :=
      F.filter fun B ↦ (3 + ε) * M < (open scoped Matrix.Norms.Frobenius in ‖A - B‖)
    by_cases hbad_ne : badSet.Nonempty
    · let badPair (p : Fin (s + 1) × {B // B ∈ badSet}) : Set (TwoSidedCoreSpace F ε δ) :=
        {ω | ∀ j : Fin r, (open scoped Matrix.Norms.Frobenius in
          ‖(A - p.2.1) * coreRightSketch F ε δ ω.1.1 p.1 j‖) ≤ (3 + 3 * ε / 4) * M}
      have hbad_eq : CoreBadCand F ε δ M A =
          ⋃ p : Fin (s + 1) × {B // B ∈ badSet}, badPair p := by
        ext ω
        simp only [CoreBadCand, Set.mem_ofPred_eq, Set.mem_iUnion, Prod.exists, Subtype.exists,
          badSet, Finset.mem_filter, badPair]
        exact ⟨fun ⟨i, B, hBF, hgt, hall⟩ ↦ ⟨i, B, ⟨hBF, hgt⟩, hall⟩,
          fun ⟨i, B, ⟨hBF, hgt⟩, hall⟩ ↦ ⟨i, B, hBF, hgt, hall⟩⟩
      have hmpR : MeasurePreserving (fun ω : TwoSidedCoreSpace F ε δ ↦ ω.1.1)
          (twoSidedCoreMeasure F ε δ) (twoSidedCoreRightMeasure F ε δ) :=
        (measurePreserving_fst (μ := twoSidedCoreRightMeasure F ε δ)
          (ν := twoSidedCoreSampleMeasure F δ)).comp
          (measurePreserving_fst (μ := (twoSidedCoreRightMeasure F ε δ).prod
            (twoSidedCoreSampleMeasure F δ)) (ν := rademacherSketchMeasure n _))
      have hthr {B : Matrix (Fin n) (Fin n) ℝ} (hB : (3 + ε) * M <
          (open scoped Matrix.Norms.Frobenius in ‖A - B‖)) :
          (3 + 3 * ε / 4) * M < (1 - ε / 48) * (open scoped Matrix.Norms.Frobenius in ‖A - B‖) := by
        have hstep : 3 + 3 * ε / 4 ≤ (1 - ε / 48) * (3 + ε) := by
          have hlin : (1 - ε / 48) * (3 + ε) - (3 + 3 * ε / 4) = ε * (9 - ε) / 48 := by ring
          have hpos : 0 ≤ ε * (9 - ε) / 48 :=
            div_nonneg (mul_nonneg hε0.le (by linarith)) (by norm_num)
          linarith
        exact ((mul_le_mul_of_nonneg_right hstep hM_nn).trans_eq (mul_assoc _ _ _)).trans_lt
          (mul_lt_mul_of_pos_left hB (by linarith))
      have hpow_lt : δ₀ ^ r ≤ δ / (4 * (s + 1 : ℝ) * (F.card : ℝ)) := by
        have hbase : 0 ≤ δ / (4 * (s + 1 : ℝ)) := by positivity
        have hbase1 : δ / (4 * (s + 1 : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        have hpow1 : (δ / (4 * (s + 1 : ℝ))) ^ r ≤ (δ / (4 * (s + 1 : ℝ))) ^ 1 :=
          pow_le_pow_of_le_one hbase hbase1 (by omega : 1 ≤ r)
        have hLr : (L⁻¹) ^ r ≤ (F.card : ℝ)⁻¹ := by
          rw [inv_pow]
          exact (inv_le_inv₀ (pow_pos hL_pos r) (by exact_mod_cast (by omega : 0 < F.card))).mpr
            hF_le_Lr
        calc δ₀ ^ r = (δ / (4 * (s + 1 : ℝ))) ^ r * (L⁻¹) ^ r := by
              rw [← mul_pow]; congr 1; simp [δ₀, div_eq_mul_inv]; ring
          _ ≤ (δ / (4 * (s + 1 : ℝ))) * (F.card : ℝ)⁻¹ :=
              mul_le_mul (hpow1.trans_eq (pow_one _)) hLr (by positivity) hbase
          _ = δ / (4 * (s + 1 : ℝ) * (F.card : ℝ)) := by simp [div_eq_mul_inv]; ring
      have hbad_lt (p : Fin (s + 1) × {B // B ∈ badSet}) :
          (twoSidedCoreMeasure F ε δ).real (badPair p) <
            δ / (4 * (s + 1 : ℝ) * (F.card : ℝ)) := by
        let E : Set (Fin ℓ × Fin n → ℝ) :=
          {w | (open scoped Matrix.Norms.Frobenius in
            ‖(A - p.2.1) * scaledRademacherSketch n ℓ (fun q i ↦ w (q, i))‖) ≤
              (3 + 3 * ε / 4) * M}
        have hE_meas : MeasurableSet E := by
          refine measurableSet_le (measurable_frobeniusNorm _ fun row col ↦ ?_) measurable_const
          simp only [Matrix.mul_apply, scaledRademacherSketch_apply]; fun_prop
        have hE_lt : (rademacherSketchMeasure n ℓ).real E < δ₀ := by
          have hsub : E ⊆ {w : Fin ℓ × Fin n → ℝ | ¬((1 - ε / 48) *
              (open scoped Matrix.Norms.Frobenius in ‖A - p.2.1‖) ≤
              (open scoped Matrix.Norms.Frobenius in
                ‖(A - p.2.1) * scaledRademacherSketch n ℓ (fun q i ↦ w (q, i))‖) ∧
              (open scoped Matrix.Norms.Frobenius in
                ‖(A - p.2.1) * scaledRademacherSketch n ℓ (fun q i ↦ w (q, i))‖) ≤
              (1 + ε / 48) * (open scoped Matrix.Norms.Frobenius in ‖A - p.2.1‖))} := by
            intro w hw ⟨hlo, _⟩
            exact absurd ((hthr (Finset.mem_filter.mp p.2.2).2).trans_le hlo) (not_lt_of_ge hw)
          exact (measureReal_mono hsub).trans_lt
            (fact_hutch_standard_pi_fail_lt (A - p.2.1) hε'0 hε'1 hδ₀0 hδ₀1 hℓ_hi)
        let S_R : Set (TwoSidedCoreRightSpace F ε δ) :=
          Set.univ.pi fun q : Fin (s + 1) × Fin r ↦ if q.1 = p.1 then E else Set.univ
        have hS_meas : MeasurableSet S_R :=
          MeasurableSet.univ_pi fun q ↦ by split_ifs <;> [exact hE_meas; exact MeasurableSet.univ]
        have hpre : badPair p = (fun ω : TwoSidedCoreSpace F ε δ ↦ ω.1.1) ⁻¹' S_R := by
          ext ω
          simp only [badPair, Set.mem_ofPred_eq, Set.mem_preimage, S_R, Set.mem_pi,
            Set.mem_univ, forall_true_left, Prod.forall]
          constructor
          · intro hall a j; split_ifs with ha
            · subst ha; exact hall j
            · trivial
          · intro hall j; have h := hall p.1 j; simp only [↓reduceIte, E] at h
            exact h
        have hmeas_eq : (twoSidedCoreMeasure F ε δ).real (badPair p) =
            ((rademacherSketchMeasure n ℓ).real E) ^ r := by
          rw [hpre, measureReal_def, hmpR.measure_preimage hS_meas.nullMeasurableSet]
          rw [twoSidedCoreRightMeasure_def]
          dsimp only [S_R]
          rw [Measure.pi_pi, Fintype.prod_prod_type]
          change (∏ a : Fin (s + 1), ∏ _b : Fin (twoSidedCoreRightSketches F),
            (rademacherSketchMeasure n (twoSidedCoreRightCols F ε δ))
              (if a = p.1 then E else Set.univ)).toReal = _
          rw [Finset.prod_eq_single p.1]
          · simp [Finset.prod_const, ← measureReal_def]; rfl
          · intro a _ ha; simp [ha, measure_univ]
          · intro hmem; exact absurd (Finset.mem_univ p.1) hmem
        rw [hmeas_eq]
        have hlt_r : ((rademacherSketchMeasure n ℓ).real E) ^ r < δ₀ ^ r :=
          pow_lt_pow_left₀ hE_lt measureReal_nonneg (by omega : r ≠ 0)
        exact hlt_r.trans_le hpow_lt
      rw [hbad_eq]
      have hne : (Finset.univ : Finset (Fin (s + 1) × {B // B ∈ badSet})).Nonempty := by
        obtain ⟨B, hB⟩ := hbad_ne
        exact ⟨(⟨0, Nat.succ_pos s⟩, ⟨B, hB⟩), Finset.mem_univ _⟩
      have hcard_le : (badSet.card : ℝ) ≤ (F.card : ℝ) := by
        exact_mod_cast Finset.card_filter_le F _
      calc (twoSidedCoreMeasure F ε δ).real (⋃ p, badPair p)
          ≤ ∑ p : Fin (s + 1) × {B // B ∈ badSet}, (twoSidedCoreMeasure F ε δ).real (badPair p) :=
            measureReal_iUnion_fintype_le badPair
        _ < ∑ _p : Fin (s + 1) × {B // B ∈ badSet}, δ / (4 * (s + 1 : ℝ) * (F.card : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty hne fun p _ ↦ hbad_lt p
        _ = ((s + 1 : ℝ) * (badSet.card : ℝ)) * (δ / (4 * (s + 1 : ℝ) * (F.card : ℝ))) := by
            simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_coe]
        _ ≤ ((s + 1 : ℝ) * (F.card : ℝ)) * (δ / (4 * (s + 1 : ℝ) * (F.card : ℝ))) := by
            gcongr
        _ = δ / 4 := by
            have hFc : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hs1_pos.ne', hFc]
    · have hempty : CoreBadCand F ε δ M A = ∅ := by
        ext ω
        simp only [CoreBadCand, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and]
        intro _ B hBF hgt _
        exact absurd (Finset.mem_filter.mpr ⟨hBF, hgt⟩)
          (Finset.not_nonempty_iff_eq_empty.mp hbad_ne ▸ Finset.notMem_empty B)
      rw [hempty, measureReal_empty]
      linarith
  · have hM_neg : M < 0 := lt_of_not_ge hM_nn
    have hempty : CoreBadCand F ε δ M A = ∅ := by
      ext ω
      simp only [CoreBadCand, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro i B _ _ hall
      have h0 := hall ⟨0, twoSidedCoreRightSketches_pos F⟩
      have hneg : (3 + 3 * ε / 4) * M < 0 := mul_neg_of_pos_of_neg (by linarith) hM_neg
      have hnn : 0 ≤ (open scoped Matrix.Norms.Frobenius in
          ‖(A - B) * coreRightSketch F ε δ ω.1.1 i ⟨0, twoSidedCoreRightSketches_pos F⟩‖) :=
        open scoped Matrix.Norms.Frobenius in norm_nonneg _
      exact absurd h0 (not_le_of_gt (hneg.trans_le hnn))
    rw [hempty, measureReal_empty]
    linarith

end RightEvents

end Papers.arxiv_2507_19290
