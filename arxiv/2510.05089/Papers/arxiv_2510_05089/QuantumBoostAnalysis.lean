module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amira Abbas, Yanlin Chen, Tuyen Nguyen,
   Ronald de Wolf, "QuantumBoost: A lazy, yet fast, quantum algorithm for learning with weak
   hypotheses", arXiv:2510.05089v1, https://arxiv.org/abs/2510.05089v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05089.ApproxProjection
public import Papers.arxiv_2510_05089.QuantumBoost
import CslibFrontier.MachineLearning.PACLearning.VCDimension
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# QuantumBoost: Monadic Execution, Generalization Error, and Overall Runtime

This module completes the formalization of Section 3 of `arXiv:2510.05089v1` on top of
`Papers.arxiv_2510_05089.QuantumBoost` and `Papers.arxiv_2510_05089.ApproxProjection`:

- **Monadic execution of Algorithm 2 (`alg:lqb`, `main.tex:481-503`)**: `quantumBoostLoopPMF`,
  `quantumBoostPMF`, and end-to-end probabilistic empirical error `quantumBoostPMF_empirical_error`.
- **Corollary 21 (`cor:generror`, `main.tex:624-633`)**:
  - Public counterexample (`generror_literal_d_counterexample`) proving that the literal
    `d`-only sample-size formula `m = Θ((d log (d / (δ ε)) + log (1 / δ)) / ε²)` fails for every
    constant `C : ℝ`, even for arbitrary randomized boosters.
  - Sharp repaired generalization bounds (`quantumBoost_generalization_error` and
    `quantumBoostPMF_generalization_error`) using `d̄ = vcDim (majClass H T) ≤ ⌊3 T d log (3 T)⌋₊`
    and `qbSampleSize d̄ ε δ`.
- **Theorem 23 (`main.tex:654-676`)**: density maintenance `density M^t ≥ exp (-3) * (ε / 2)`,
  universal projection-scaling bound `c_t ≤ 21` (`ρ = 20`), and aggregate `Õ(W / (√ε γ⁴))`
  runtime bound (`quantumBoost_runtime`).

## Main definitions

- `quantumBoostLoopPMF`, `quantumBoostPMF`: monadic execution of Algorithm 2 using
  `quantumApproxProjPMF` at every `K`-th step.
- `qbSampleSize`: repaired sample complexity `Θ((d̄ log (1 / ε) + log (1 / δ)) / ε²)`.

## Main results

- `quantumBoostPMF_empirical_error`: end-to-end probabilistic empirical error `< ε` of Algorithm 2.
- `vc_bound_le_half_delta`, `quantumBoost_generalization_error`,
  `quantumBoostPMF_generalization_error`: **Repaired Corollary 21**.
- `generror_literal_d_counterexample`: counterexample to the literal `d`-only sample-size formula.
- `quantumBoost_runtime`: **Theorem 23 (`main.tex:654-676`)**.
-/

public section

open Finset Real MeasureTheory Cslib.MachineLearning.PACLearning
open scoped BigOperators ENNReal

namespace Papers.arxiv_2510_05089

/-! ### Monadic Execution of Algorithm 2 (`alg:lqb`) and End-to-End Empirical Error -/

section MonadicExecution

/-- One-step state of Algorithm 2 (`alg:lqb`) executed monadically over `PMF`: stores the current
discrete measure `M`, the list of hypotheses collected so far, and the current step index. -/
noncomputable def quantumBoostLoopPMF {α : Type*} {m : ℕ} (hm : 0 < m)
    (S : LabeledSample α Bool m)
    (weakLearner : (Fin m → ℝ) → PMF (α → Bool))
    (ε γ δ_p : ℝ) (K : ℕ) :
    (stepsLeft : ℕ) → (stepIdx : ℕ) → (M : Fin m → ℝ) → (hs : List (α → Bool)) →
    PMF (List (α → Bool))
  | 0, _, _, hs => PMF.pure hs
  | k + 1, t, M, hs =>
      (weakLearner (inducedDist M)).bind fun h =>
        let N := multUpdate γ M (lossVec S h)
        if K ∣ (t + 1) then
          @dite _ (IsDiscreteMeasure N) (Classical.propDecidable _)
            (fun hN =>
              (quantumApproxProjPMF hm N hN ε (qbPrecision γ) 20 δ_p).bind fun ctilde =>
                quantumBoostLoopPMF hm S weakLearner ε γ δ_p K k (t + 1)
                  (scaleClip ctilde N) (hs ++ [h]))
            (fun _ =>
              quantumBoostLoopPMF hm S weakLearner ε γ δ_p K k (t + 1) N (hs ++ [h]))
        else
          quantumBoostLoopPMF hm S weakLearner ε γ δ_p K k (t + 1) N (hs ++ [h])

/-- Full monadic execution of Algorithm 2 (`alg:lqb`) returning the majority-vote hypothesis `H`. -/
noncomputable def quantumBoostPMF {α : Type*} {m : ℕ} (hm : 0 < m)
    (S : LabeledSample α Bool m)
    (weakLearner : (Fin m → ℝ) → PMF (α → Bool))
    (ε γ δ_p : ℝ) : PMF (α → Bool) :=
  let T := qbIterations ε γ
  (quantumBoostLoopPMF hm S weakLearner ε γ δ_p (qbInterval γ) T 0 (fun _ => ε) []).map
    fun hs => fun x => majVote T fun t => (hs.getD t.val (fun _ => false)) x

private theorem implicitMeasure_congr_lt {m : ℕ} {ε γ : ℝ} {K : ℕ}
    {l₁ l₂ : ℕ → Fin m → Bool} {s₁ s₂ : ℕ → ℝ} {t : ℕ}
    (hl : ∀ j < t, l₁ j = l₂ j) (hs : ∀ j < t, s₁ j = s₂ j) :
    implicitMeasure ε γ K l₁ s₁ t = implicitMeasure ε γ K l₂ s₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [implicitMeasure_succ, implicitMeasure_succ,
      ih (fun j hj => hl j (Nat.lt_succ_of_lt hj)) (fun j hj => hs j (Nat.lt_succ_of_lt hj)),
      hl t (Nat.lt_succ_self t), hs t (Nat.lt_succ_self t)]

private theorem list_getD_append_singleton {α : Type*} (l : List α) (a d : α) (j : ℕ) :
    (l ++ [a]).getD j d = if j < l.length then l.getD j d else if j = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases hlt : j < l.length
  · simp [hlt, List.getElem?_append_left hlt]
  · simp only [hlt, ↓reduceIte]
    have hge : l.length ≤ j := not_lt.mp hlt
    rw [List.getElem?_append_right hge]
    by_cases heq : j = l.length
    · subst heq; simp
    · have hgt : [a].length ≤ j - l.length := by simp; omega
      simp [heq, List.getElem?_eq_none hgt]

private theorem quantumBoostLoopPMF_correct {α : Type*} {m : ℕ} (hm : 0 < m)
    (S : LabeledSample α Bool m) {H : ConceptClass α Bool}
    (weakLearner : (Fin m → ℝ) → PMF (α → Bool))
    {ε γ δ_w δ_p : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hδw : 0 ≤ δ_w) (hδp0 : 0 < δ_p) (hδp1 : δ_p < 1)
    (hW : ∀ D : Fin m → ℝ, IsDistribution D →
      (weakLearner D).toOuterMeasure
        {h : α → Bool | ¬ (h ∈ H ∧ (1 / 2 : ℝ) + γ ≤ innerDist D (lossReal (lossVec S h)))} ≤
        ENNReal.ofReal δ_w) :
    let K := qbInterval γ
    ∀ (k t : ℕ) (M : Fin m → ℝ) (hs : List (α → Bool)),
      (∃ (losses : ℕ → Fin m → Bool) (scales : ℕ → ℝ),
        hs.length = t ∧ (∀ j < t, hs.getD j (fun _ => false) ∈ H) ∧
        (∀ j < t, losses j = lossVec S (hs.getD j (fun _ => false))) ∧
        (∀ j < t, (1 / 2 : ℝ) + γ ≤
          innerDist (inducedDist (implicitMeasure ε γ K losses scales j)) (lossReal (losses j))) ∧
        ValidProjScales ε γ (qbPrecision γ) K t losses scales ∧
        M = implicitMeasure ε γ K losses scales t) →
      (quantumBoostLoopPMF hm S weakLearner ε γ δ_p K k t M hs).toOuterMeasure
        {hsOut : List (α → Bool) | ¬ ∃ (losses : ℕ → Fin m → Bool) (scales : ℕ → ℝ),
          hsOut.length = t + k ∧ (∀ j < t + k, hsOut.getD j (fun _ => false) ∈ H) ∧
          (∀ j < t + k, losses j = lossVec S (hsOut.getD j (fun _ => false))) ∧
          (∀ j < t + k, (1 / 2 : ℝ) + γ ≤
            innerDist (inducedDist (implicitMeasure ε γ K losses scales j))
              (lossReal (losses j))) ∧
          ValidProjScales ε γ (qbPrecision γ) K (t + k) losses scales} ≤
        ENNReal.ofReal (∑ r ∈ Finset.range k, (δ_w + if K ∣ (t + r + 1) then δ_p else 0)) := by
  intro K k
  have hKpos : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hγ_lt1 : γ < 1 := by linarith
  have hζ0 : 0 < qbPrecision γ := qbPrecision_pos hγ0
  have hζ1 : qbPrecision γ < 1 / 2 := qbPrecision_lt_half hγ1
  have hsum_nonneg : ∀ (n s : ℕ),
      0 ≤ ∑ r ∈ Finset.range n, (δ_w + if K ∣ (s + r + 1) then δ_p else 0) := fun n s =>
    Finset.sum_nonneg fun r _ => add_nonneg hδw (by split_ifs <;> linarith)
  induction k with
  | zero =>
    intro t M hs ⟨losses, scales, hlen, hh, hl, hw, hval, _⟩
    simp only [quantumBoostLoopPMF, add_zero, Finset.range_zero, Finset.sum_empty,
      ENNReal.ofReal_zero]
    rw [PMF.toOuterMeasure_pure_apply]
    have hok : hs ∉ {hsOut : List (α → Bool) | ¬ ∃ (losses : ℕ → Fin m → Bool) (scales : ℕ → ℝ),
        hsOut.length = t ∧ (∀ j < t, hsOut.getD j (fun _ => false) ∈ H) ∧
        (∀ j < t, losses j = lossVec S (hsOut.getD j (fun _ => false))) ∧
        (∀ j < t, (1 / 2 : ℝ) + γ ≤
          innerDist (inducedDist (implicitMeasure ε γ K losses scales j)) (lossReal (losses j))) ∧
        ValidProjScales ε γ (qbPrecision γ) K t losses scales} :=
      fun hnot => hnot ⟨losses, scales, hlen, hh, hl, hw, hval⟩
    simp only [hok, ↓reduceIte, le_rfl]
  | succ k ih =>
    intro t M hs ⟨losses, scales, hlen, hh, hl, hw, hval, hMeq⟩
    have hMpos : ∀ i, 0 < M i := fun i =>
      hMeq ▸ (implicitMeasure_pos_and_le_one hε0 hε1.le hγ0.le hγ_lt1 hval t le_rfl i).1
    have hMle1 : ∀ i, M i ≤ 1 := fun i =>
      hMeq ▸ (implicitMeasure_pos_and_le_one hε0 hε1.le hγ0.le hγ_lt1 hval t le_rfl i).2
    have hwM : 0 < weight M := Finset.sum_pos (fun i _ => hMpos i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hDM : IsDistribution (inducedDist M) :=
      inducedDist_isDistribution (fun i => (hMpos i).le) hwM
    have hsum_split : ∑ r ∈ Finset.range (k + 1), (δ_w + if K ∣ (t + r + 1) then δ_p else 0) =
        δ_w + ((if K ∣ (t + 1) then δ_p else 0) +
          ∑ r ∈ Finset.range k, (δ_w + if K ∣ (t + 1 + r + 1) then δ_p else 0)) := by
      rw [Finset.sum_range_succ']
      have harg : ∀ r : ℕ, t + (r + 1) + 1 = t + 1 + r + 1 := fun r => by omega
      simp_rw [harg]; ring
    rw [hsum_split, ENNReal.ofReal_add hδw (add_nonneg (by split_ifs <;> linarith)
      (hsum_nonneg k (t + 1)))]
    simp only [quantumBoostLoopPMF]
    set B : Set (List (α → Bool)) :=
      {hsOut : List (α → Bool) | ¬ ∃ (losses : ℕ → Fin m → Bool) (scales : ℕ → ℝ),
        hsOut.length = t + (k + 1) ∧ (∀ j < t + (k + 1), hsOut.getD j (fun _ => false) ∈ H) ∧
        (∀ j < t + (k + 1), losses j = lossVec S (hsOut.getD j (fun _ => false))) ∧
        (∀ j < t + (k + 1), (1 / 2 : ℝ) + γ ≤
          innerDist (inducedDist (implicitMeasure ε γ K losses scales j)) (lossReal (losses j))) ∧
        ValidProjScales ε γ (qbPrecision γ) K (t + (k + 1)) losses scales}
    have hB_eq : t + (k + 1) = (t + 1) + k := by omega
    refine pmf_bind_toOuterMeasure_le (weakLearner (inducedDist M)) _
      {h | h ∈ H ∧ (1 / 2 : ℝ) + γ ≤ innerDist (inducedDist M) (lossReal (lossVec S h))} B
      (by simpa only [Set.compl_ofPred] using hW (inducedDist M) hDM) (fun h ⟨hhH, hhedge⟩ => ?_)
    set N := multUpdate γ M (lossVec S h)
    have hNdisc : IsDiscreteMeasure N :=
      multUpdate_isDiscreteMeasure hγ0.le hγ_lt1.le (fun i => ⟨(hMpos i).le, hMle1 i⟩) _
    -- Helper to extend the trace invariant by one step with scaling constant `ctilde`.
    have hext : ∀ ctilde : ℝ,
        (K ∣ (t + 1) → 1 ≤ ctilde ∧ ε ≤ density (scaleClip ctilde N) ∧
          density (scaleClip ctilde N) ≤ (1 + qbPrecision γ) * ε) →
        ∃ (losses' : ℕ → Fin m → Bool) (scales' : ℕ → ℝ),
          (hs ++ [h]).length = t + 1 ∧
          (∀ j < t + 1, (hs ++ [h]).getD j (fun _ => false) ∈ H) ∧
          (∀ j < t + 1, losses' j = lossVec S ((hs ++ [h]).getD j (fun _ => false))) ∧
          (∀ j < t + 1, (1 / 2 : ℝ) + γ ≤
            innerDist (inducedDist (implicitMeasure ε γ K losses' scales' j))
              (lossReal (losses' j))) ∧
          ValidProjScales ε γ (qbPrecision γ) K (t + 1) losses' scales' ∧
          (if K ∣ (t + 1) then scaleClip ctilde N else N) =
            implicitMeasure ε γ K losses' scales' (t + 1) := by
      intro ctilde hct
      let losses' : ℕ → Fin m → Bool := fun j => if j = t then lossVec S h else losses j
      let scales' : ℕ → ℝ := fun j => if j = t then ctilde else scales j
      have hcongr : ∀ j ≤ t,
          implicitMeasure ε γ K losses' scales' j = implicitMeasure ε γ K losses scales j :=
        fun j hj => implicitMeasure_congr_lt
          (fun r hr => by simp [losses', (Nat.lt_of_lt_of_le hr hj).ne])
          (fun r hr => by simp [scales', (Nat.lt_of_lt_of_le hr hj).ne])
      refine ⟨losses', scales', by simp [hlen], ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        rw [list_getD_append_singleton, hlen]
        split_ifs with hlt heq
        · exact hh j hlt
        · exact hhH
        · omega
      · intro j hj
        rw [list_getD_append_singleton, hlen]
        by_cases hlt : j < t
        · simp [losses', hlt, hlt.ne, hl j hlt]
        · have heq : j = t := by omega
          simp [losses', heq]
      · intro j hj
        rw [hcongr j (Nat.le_of_lt_succ hj)]
        by_cases hlt : j < t
        · simpa only [losses', hlt.ne, ↓reduceIte] using hw j hlt
        · have heq : j = t := by omega
          subst heq; simpa [losses', ← hMeq] using hhedge
      · intro j hj hdj
        simp only [hcongr j (Nat.le_of_lt_succ hj)]
        by_cases hlt : j < t
        · simpa [losses', scales', hlt.ne] using hval j hlt hdj
        · have heq : j = t := by omega
          subst heq
          simpa [losses', scales', ← hMeq, N] using hct hdj
      · rw [implicitMeasure_succ, hcongr t le_rfl, ← hMeq]
        simp only [losses', scales', ↓reduceIte, N]
    by_cases hd : K ∣ (t + 1)
    · simp only [hd, ↓reduceIte]
      rw [dite_eq_left hNdisc, ENNReal.ofReal_add hδp0.le (hsum_nonneg k (t + 1))]
      have hdensN : density N ≤ (1 + qbPrecision γ) * ε := by
        have hM_le :=
          implicitMeasure_density_le hm hε0 hε1.le hγ0.le hγ_lt1 hζ0.le hval t le_rfl
        rw [← hMeq] at hM_le
        have hpt : ∀ i, N i ≤ M i := fun i =>
          multUpdate_le_self hγ0.le (fun j => (hMpos j).le) _ i
        exact (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hpt i)
          (Nat.cast_nonneg _)).trans hM_le
      obtain ⟨hhd0, hpt0⟩ :=
        implicitMeasure_pointwise_ge_checkpoint hm hKpos hε0 hε1.le hγ0.le hγ_lt1 hval t le_rfl
      have hptN :
          ∀ i, (1 - γ) ^ K * implicitMeasure ε γ K losses scales (t - t % K) i ≤ N i := by
        intro i
        have hpow : (1 - γ) ^ K ≤ (1 - γ) ^ (t % K + 1) :=
          pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.mod_lt t hKpos)
        have hst : (1 - γ) * M i ≤ N i :=
          one_sub_mul_le_multUpdate hγ0.le (fun j => (hMpos j).le) _ i
        calc (1 - γ) ^ K * implicitMeasure ε γ K losses scales (t - t % K) i
            ≤ (1 - γ) ^ (t % K + 1) * implicitMeasure ε γ K losses scales (t - t % K) i :=
              mul_le_mul_of_nonneg_right hpow (hhd0.1 i).1
          _ = (1 - γ) *
              ((1 - γ) ^ (t % K) * implicitMeasure ε γ K losses scales (t - t % K) i) := by
              rw [pow_succ']; ring
          _ ≤ (1 - γ) * M i := mul_le_mul_of_nonneg_left (hMeq ▸ hpt0 i) (by linarith)
          _ ≤ N i := hst
      obtain ⟨c, Mstar, _, hc21, hMstar, hproj⟩ :=
        exists_bregmanProjection_scale_le_21 hm hε0 hγ0 hγ1 hhd0 hNdisc hptN
      obtain ⟨hqa_prob, -⟩ := approx_bregman_quantum hm hε0 hζ0 hζ1 (by norm_num : (0 : ℝ) < 20)
        hδp0 hδp1 le_rfl hNdisc (by linarith) hMstar hproj
      refine pmf_bind_toOuterMeasure_le
        (quantumApproxProjPMF hm N hNdisc ε (qbPrecision γ) 20 δ_p)
        _ {ctilde : ℝ | 1 ≤ ctilde ∧ ctilde ≤ 1 + 20 ∧
          IsApproxBregmanProjection ε (qbPrecision γ * ε * (m : ℝ)) Mstar (scaleClip ctilde N) ∧
          ε ≤ density (scaleClip ctilde N) ∧
          (density N ≤ (1 + qbPrecision γ) * ε →
            density (scaleClip ctilde N) ≤ (1 + qbPrecision γ) * ε)} B ?_ ?_
      · rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal (by simpa only [Set.compl_ofPred] using hqa_prob)
      · intro ctilde ⟨hc1, _, _, hlo, hhi⟩
        have hstep := hext ctilde (fun _ => ⟨hc1, hlo, hhi hdensN⟩)
        simp only [hd, ↓reduceIte] at hstep
        simpa only [B, hB_eq] using ih (t + 1) (scaleClip ctilde N) (hs ++ [h]) hstep
    · simp only [hd, ↓reduceIte, zero_add]
      have hstep := hext 1 (fun h => absurd h hd)
      simp only [hd, ↓reduceIte] at hstep
      simpa only [B, hB_eq] using ih (t + 1) N (hs ++ [h]) hstep

/-- **End-to-end probabilistic correctness of Algorithm 2 (`quantumBoostPMF`)**:
Running `quantumBoostPMF` with a randomized `γ`-weak learner failing with probability at most
`δ_w` per round and quantum approximate Bregman projections (`approx_bregman_quantum`) failing with
probability at most `δ_p` per projection outputs a hypothesis `H_out ∈ majClass H T` with strict
empirical error `< ε` with probability at least `1 - (T * δ_w + R * δ_p)`. -/
theorem quantumBoostPMF_empirical_error {α : Type*} {m : ℕ} (hm : 0 < m)
    (S : LabeledSample α Bool m) {H : ConceptClass α Bool}
    (weakLearner : (Fin m → ℝ) → PMF (α → Bool))
    {ε γ δ_w δ_p : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hδw : 0 ≤ δ_w) (hδp0 : 0 < δ_p) (hδp1 : δ_p < 1)
    (hW : ∀ D : Fin m → ℝ, IsDistribution D →
      (weakLearner D).toOuterMeasure
        {h : α → Bool | ¬ (h ∈ H ∧ (1 / 2 : ℝ) + γ ≤ innerDist D (lossReal (lossVec S h)))} ≤
        ENNReal.ofReal δ_w) :
    let T := qbIterations ε γ
    let R := projCount T (qbInterval γ)
    ((quantumBoostPMF hm S weakLearner ε γ δ_p).toOuterMeasure
      {hOut : α → Bool |
        ¬ (hOut ∈ majClass H T ∧ (empiricalMiscount hOut S : ℝ) / m < ε)}).toReal ≤
      (T : ℝ) * δ_w + (R : ℝ) * δ_p := by
  intro T R
  have hinit : ∃ (losses : ℕ → Fin m → Bool) (scales : ℕ → ℝ),
      ([] : List (α → Bool)).length = 0 ∧
      (∀ j < 0, ([] : List (α → Bool)).getD j (fun _ => false) ∈ H) ∧
      (∀ j < 0, losses j = lossVec S (([] : List (α → Bool)).getD j (fun _ => false))) ∧
      (∀ j < 0, (1 / 2 : ℝ) + γ ≤
        innerDist (inducedDist (implicitMeasure ε γ (qbInterval γ) losses scales j))
          (lossReal (losses j))) ∧
      ValidProjScales ε γ (qbPrecision γ) (qbInterval γ) 0 losses scales ∧
      (fun _ => ε) = implicitMeasure ε γ (qbInterval γ) losses scales 0 :=
    ⟨fun _ _ => false, fun _ => 1, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩
  have hloop := quantumBoostLoopPMF_correct hm S weakLearner hε0 hε1 hγ0 hγ1 hδw hδp0 hδp1 hW
    T 0 (fun _ => ε) [] hinit
  have hsum_eq : (∑ r ∈ Finset.range T,
      (δ_w + if qbInterval γ ∣ (0 + r + 1) then δ_p else 0)) =
      (T : ℝ) * δ_w + (R : ℝ) * δ_p := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    congr 1
    simp only [zero_add, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hsum_eq] at hloop
  rw [quantumBoostPMF, PMF.toOuterMeasure_map_apply]
  have hsub : (fun hs : List (α → Bool) => fun x =>
        majVote T fun t => (hs.getD t.val (fun _ => false)) x) ⁻¹'
      {hOut : α → Bool | ¬ (hOut ∈ majClass H T ∧ (empiricalMiscount hOut S : ℝ) / m < ε)} ⊆
      {hsOut : List (α → Bool) | ¬ ∃ (losses : ℕ → Fin m → Bool) (scales : ℕ → ℝ),
        hsOut.length = 0 + T ∧ (∀ j < 0 + T, hsOut.getD j (fun _ => false) ∈ H) ∧
        (∀ j < 0 + T, losses j = lossVec S (hsOut.getD j (fun _ => false))) ∧
        (∀ j < 0 + T, (1 / 2 : ℝ) + γ ≤
          innerDist (inducedDist (implicitMeasure ε γ (qbInterval γ) losses scales j))
            (lossReal (losses j))) ∧
        ValidProjScales ε γ (qbPrecision γ) (qbInterval γ) (0 + T) losses scales} := by
    intro hsOut hbad ⟨losses, scales, _, hh, hl, hw, hval⟩
    simp only [zero_add] at hh hl hw hval
    let hfun : Fin T → α → Bool := fun t => hsOut.getD t.val (fun _ => false)
    let losses' : ℕ → Fin m → Bool :=
      fun r => if hr : r < T then lossVec S (hfun ⟨r, hr⟩) else fun _ => false
    have hcongr : ∀ j ≤ T,
        implicitMeasure ε γ (qbInterval γ) losses' scales j =
          implicitMeasure ε γ (qbInterval γ) losses scales j :=
      fun j hj => implicitMeasure_congr_lt
        (fun r hr => by
          have hrT : r < T := Nat.lt_of_lt_of_le hr hj
          simp [losses', hrT, hfun, hl r hrT])
        (fun _ _ => rfl)
    have hval' : ValidProjScales ε γ (qbPrecision γ) (qbInterval γ) T losses' scales := by
      intro t ht hd
      simpa only [hcongr t ht.le, losses', ht, ↓reduceDIte, hfun, ← hl t ht] using hval t ht hd
    have hweak' : ∀ t : Fin T, (1 / 2 : ℝ) + γ ≤
        innerDist (inducedDist (implicitMeasure ε γ (qbInterval γ) losses' scales t.val))
          (lossReal (lossVec S (hfun t))) := fun t => by
      simpa only [hcongr t.val t.isLt.le, hfun, ← hl t.val t.isLt] using hw t.val t.isLt
    have hemp := quantumBoost_empirical_error hm hε0 hε1 hγ0 hγ1.le S hfun scales hval' hweak'
    have hmem : qbOutput hfun ∈ majClass H T := ⟨hfun, fun t => hh t.val t.isLt, rfl⟩
    exact hbad ⟨hmem, hemp⟩
  have hmono := ((quantumBoostLoopPMF hm S weakLearner ε γ δ_p (qbInterval γ) T 0 (fun _ => ε)
    []).toOuterMeasure.mono hsub).trans hloop
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmono).trans
    (ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hδw)
      (mul_nonneg (Nat.cast_nonneg _) hδp0.le))).le

end MonadicExecution

/-! ### Generalization Error (Corollary 21, `cor:generror`) and Counterexample -/

section GeneralizationAndDisproof

/-- Repaired sample complexity `m` for Corollary 21 (`cor:generror`): for ensemble VC-dimension
`dbar`, accuracy `ε ∈ (0, 1)`, and confidence `δ ∈ (0, 1)`,
`m = max dbar (⌈256 * (dbar * log (256 / ε²) + log (16 / δ)) / ε²⌉₊ + 1)`
guarantees `8 * (e m / dbar)^dbar * exp (-m (ε/2)² / 32) ≤ δ / 2`. -/
noncomputable def qbSampleSize (dbar : ℕ) (ε δ : ℝ) : ℕ :=
  max dbar (⌈256 * ((dbar : ℝ) * Real.log (256 / ε ^ 2) + Real.log (16 / δ)) / ε ^ 2⌉₊ + 1)

/-- Explicit sample-size algebra: for `m ≥ qbSampleSize dbar ε δ`, Claim 13's uniform-convergence
bound at `η = ε / 2` is at most `δ / 2`. -/
theorem vc_bound_le_half_delta {dbar m : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : qbSampleSize dbar ε δ ≤ m) :
    8 * (Real.exp 1 * m / dbar) ^ dbar * Real.exp (-(m * (ε / 2) ^ 2 / 32)) ≤ δ / 2 := by
  have hm_ge_d : dbar ≤ m := (le_max_left _ _).trans hm
  have hlog256 : 0 < Real.log (256 / ε ^ 2) := by
    refine Real.log_pos ?_
    rw [one_lt_div (sq_pos_of_pos hε0)]
    nlinarith
  have hlog16 : 0 < Real.log (16 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hm_ge : 256 * ((dbar : ℝ) * Real.log (256 / ε ^ 2) + Real.log (16 / δ)) / ε ^ 2 ≤
      (m : ℝ) := by
    have h1 :
        (⌈256 * ((dbar : ℝ) * Real.log (256 / ε ^ 2) + Real.log (16 / δ)) / ε ^ 2⌉₊ : ℝ) ≤
        (m : ℝ) := by
      have : ⌈256 * ((dbar : ℝ) * Real.log (256 / ε ^ 2) + Real.log (16 / δ)) / ε ^ 2⌉₊ ≤ m := by
        have := (le_max_right dbar _).trans hm; omega
      exact_mod_cast this
    exact (Nat.le_ceil _).trans h1
  have hm_pos : (0 : ℝ) < m := by
    have : 0 < m := by
      have := (le_max_right dbar _).trans hm; omega
    exact Nat.cast_pos.mpr this
  have hmε : (dbar : ℝ) * Real.log (256 / ε ^ 2) + Real.log (16 / δ) ≤
      (m : ℝ) * ε ^ 2 / 256 := by
    have h := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hm_ge
    linarith
  rcases Nat.eq_zero_or_pos dbar with rfl | hdpos
  · simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, zero_add] at hmε ⊢
    have hexp_le : -(m * (ε / 2) ^ 2 / 32) ≤ Real.log (δ / 16) := by
      have hlog_eq : -Real.log (16 / δ) = Real.log (δ / 16) := by
        rw [← Real.log_inv, inv_div]
      linarith
    calc 8 * Real.exp (-(m * (ε / 2) ^ 2 / 32))
        ≤ 8 * Real.exp (Real.log (δ / 16)) := by gcongr
      _ = 8 * (δ / 16) := by rw [Real.exp_log (by positivity)]
      _ = δ / 2 := by ring
  · have hd0 : (0 : ℝ) < dbar := Nat.cast_pos.mpr hdpos
    set u : ℝ := Real.exp 1 * (m : ℝ) / dbar
    set c : ℝ := 256 * Real.exp 1 / ε ^ 2
    have hu0 : 0 < u := by positivity
    have hc0 : 0 < c := by positivity
    have hlog_u : Real.log u ≤ u / c + Real.log c - 1 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hu0 hc0)
      rw [Real.log_div hu0.ne' hc0.ne'] at h
      linarith
    have huc : (dbar : ℝ) * (u / c) = (m : ℝ) * ε ^ 2 / 256 := by
      simp only [u, c]; field_simp [hd0.ne', (Real.exp_pos 1).ne', hε0.ne']
    have hlogc : Real.log c - 1 = Real.log (256 / ε ^ 2) := by
      have heq : c = Real.exp 1 * (256 / ε ^ 2) := by simp only [c]; ring
      rw [heq, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]; ring
    have hdlog : (dbar : ℝ) * Real.log u ≤ (m : ℝ) * ε ^ 2 / 256 +
        (dbar : ℝ) * Real.log (256 / ε ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_u hd0.le
      rw [mul_sub, mul_add, huc] at hmul
      linarith [show (dbar : ℝ) * Real.log c - (dbar : ℝ) * 1 =
        (dbar : ℝ) * Real.log (256 / ε ^ 2) by linear_combination (dbar : ℝ) * hlogc]
    have htot : (dbar : ℝ) * Real.log u - (m : ℝ) * (ε / 2) ^ 2 / 32 ≤ Real.log (δ / 16) := by
      have hlog_eq : -Real.log (16 / δ) = Real.log (δ / 16) := by
        rw [← Real.log_inv, inv_div]
      linarith
    have hpow_eq : u ^ dbar = Real.exp ((dbar : ℝ) * Real.log u) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hu0, mul_comm]
    calc 8 * u ^ dbar * Real.exp (-(m * (ε / 2) ^ 2 / 32))
        = 8 * Real.exp ((dbar : ℝ) * Real.log u - (m : ℝ) * (ε / 2) ^ 2 / 32) := by
          rw [hpow_eq, mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ 8 * Real.exp (Real.log (δ / 16)) := by gcongr
      _ = 8 * (δ / 16) := by rw [Real.exp_log (by positivity)]
      _ = δ / 2 := by ring

/-- **Repaired Corollary 21 (`cor:generror`, `main.tex:624-633`)**:
Let `H` have finite VC-dimension `d`, `T = qbIterations (ε / 2) γ`, and
`dbar = vcDim (majClass H T) ≤ ⌊3 T d log (3 T)⌋₊`. For any distribution `D` on `α × Bool` (with
`[Countable α]` for VC uniform-convergence measurability, covering finite and bitstring domains)
and sample size `m ≥ qbSampleSize dbar ε δ`, whenever a booster (such as QuantumBoost run with
empirical-error target `ε / 2`) outputs on every sample `S` a hypothesis `H_out ∈ majClass H T`
whose empirical error is `< ε / 2` with internal failure probability at most `δ / 2`, the
generalization error satisfies `Pr_{S ~ D^m}[∃ H ∈ majClass H T, err(H) - err̂(H) > ε / 2] ≤ δ / 2`,
the conditional error probability on good samples is `≤ δ / 2`, and the joint failure probability
over `(S, internal randomness)` satisfies `Pr_{S ~ D^m, H_out ~ B(S)}[err(H_out) > ε] ≤ δ`. -/
theorem quantumBoost_generalization_error {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α]
    (D : Measure (α × Bool)) [IsProbabilityMeasure D]
    {H : ConceptClass α Bool} (hH : HasFiniteVCDim H)
    {ε δ γ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {m : ℕ} (hm : qbSampleSize (vcDim (majClass H (qbIterations (ε / 2) γ))) ε δ ≤ m) :
    let T := qbIterations (ε / 2) γ
    let dbar := vcDim (majClass H T)
    (dbar ≤ if T = 0 ∨ vcDim H = 0 then 0
        else ⌊3 * (T : ℝ) * vcDim H * Real.log (3 * T)⌋₊) ∧
      Measure.pi (fun _ : Fin m => D)
        {S : LabeledSample α Bool m | ∃ h ∈ majClass H T,
          (error D h).toReal - (empiricalMiscount h S : ℝ) / m > ε / 2} ≤
        ENNReal.ofReal (δ / 2) ∧
      (∀ (B : LabeledSample α Bool m → PMF (α → Bool)),
        (∀ S : LabeledSample α Bool m,
          ((B S).toOuterMeasure {h | ¬ (h ∈ majClass H T ∧
            (empiricalMiscount h S : ℝ) / m < ε / 2)}).toReal ≤ δ / 2) →
        ∀ S : LabeledSample α Bool m,
          S ∉ {S : LabeledSample α Bool m | ∃ h ∈ majClass H T,
            (error D h).toReal - (empiricalMiscount h S : ℝ) / m > ε / 2} →
          ((B S).toOuterMeasure {h | ε < (error D h).toReal}).toReal ≤ δ / 2) ∧
      (∀ (B : LabeledSample α Bool m → PMF (α → Bool)),
        (∀ S : LabeledSample α Bool m,
          ((B S).toOuterMeasure {h | ¬ (h ∈ majClass H T ∧
            (empiricalMiscount h S : ℝ) / m < ε / 2)}).toReal ≤ δ / 2) →
        (∫⁻ S : LabeledSample α Bool m,
          (B S).toOuterMeasure {h | ε < (error D h).toReal}
          ∂Measure.pi (fun _ : Fin m => D)) ≤ ENNReal.ofReal δ) := by
  intro T dbar
  obtain ⟨hfin_maj, hvc_maj⟩ := vcDim_majClass_le hH T
  have hshat : ∀ W : Finset α, SetShatters (majClass H T) ↑W → W.card ≤ dbar :=
    fun W hW => SetShatters.card_le_vcDim hfin_maj hW
  have hm_ge_d : dbar ≤ m := (le_max_left _ _).trans hm
  have huc := vc_generalization_empirical_bound D hshat hm_ge_d (by positivity : 0 < ε / 2)
  have hle_half := vc_bound_le_half_delta hε0 hε1 hδ0 hδ1 hm
  have hbad : Measure.pi (fun _ : Fin m => D)
      {S : LabeledSample α Bool m | ∃ h ∈ majClass H T,
        (error D h).toReal - (empiricalMiscount h S : ℝ) / m > ε / 2} ≤
      ENNReal.ofReal (δ / 2) :=
    huc.trans (ENNReal.ofReal_le_ofReal hle_half)
  have hcond : ∀ (B : LabeledSample α Bool m → PMF (α → Bool)),
      (∀ S : LabeledSample α Bool m,
        ((B S).toOuterMeasure {h | ¬ (h ∈ majClass H T ∧
          (empiricalMiscount h S : ℝ) / m < ε / 2)}).toReal ≤ δ / 2) →
      ∀ S : LabeledSample α Bool m,
        S ∉ {S : LabeledSample α Bool m | ∃ h ∈ majClass H T,
          (error D h).toReal - (empiricalMiscount h S : ℝ) / m > ε / 2} →
        ((B S).toOuterMeasure {h | ε < (error D h).toReal}).toReal ≤ δ / 2 := by
    intro B hB S hS
    have hsub : {h : α → Bool | ε < (error D h).toReal} ⊆
        {h : α → Bool | ¬ (h ∈ majClass H T ∧ (empiricalMiscount h S : ℝ) / m < ε / 2)} := by
      intro h hh ⟨hmem, hemp⟩
      simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hS
      have hdiff : (error D h).toReal - (empiricalMiscount h S : ℝ) / m ≤ ε / 2 := hS h hmem
      simp only [Set.mem_ofPred_eq] at hh
      linarith
    exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((B S).toOuterMeasure.mono hsub)).trans (hB S)
  refine ⟨hvc_maj, hbad, hcond, fun B hB => ?_⟩
  let ν : Measure (LabeledSample α Bool m) := Measure.pi (fun _ : Fin m => D)
  let E : Set (LabeledSample α Bool m) :=
    {S : LabeledSample α Bool m | ∃ h ∈ majClass H T,
      (error D h).toReal - (empiricalMiscount h S : ℝ) / m > ε / 2}
  let f : LabeledSample α Bool m → ℝ≥0∞ :=
    fun S => (B S).toOuterMeasure {h : α → Bool | ε < (error D h).toReal}
  have hE : MeasurableSet E := .of_discrete
  have hf_le_one : ∀ S, f S ≤ 1 := fun S => Cslib.Probability.PMF.toOuterMeasure_le_one _ _
  have hsplit : ∫⁻ S, f S ∂ν = (∫⁻ S in E, f S ∂ν) + ∫⁻ S in Eᶜ, f S ∂ν :=
    (lintegral_add_compl f hE).symm
  have hpart1 : (∫⁻ S in E, f S ∂ν) ≤ ENNReal.ofReal (δ / 2) := by
    calc (∫⁻ S in E, f S ∂ν)
        ≤ ∫⁻ _S in E, (1 : ℝ≥0∞) ∂ν := setLIntegral_mono' hE fun S _ => hf_le_one S
      _ = ν E := by simp
      _ ≤ ENNReal.ofReal (δ / 2) := hbad
  have hpart2 : (∫⁻ S in Eᶜ, f S ∂ν) ≤ ENNReal.ofReal (δ / 2) := by
    have hgood : ∀ S ∈ Eᶜ, f S ≤ ENNReal.ofReal (δ / 2) := fun S hS => by
      have hreal : (f S).toReal ≤ δ / 2 := hcond B hB S hS
      dsimp only [f] at hreal ⊢
      rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hreal
    calc (∫⁻ S in Eᶜ, f S ∂ν)
        ≤ ∫⁻ _S in Eᶜ, ENNReal.ofReal (δ / 2) ∂ν := setLIntegral_mono' hE.compl hgood
      _ = ENNReal.ofReal (δ / 2) * ν Eᶜ := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (δ / 2) * 1 := mul_le_mul_of_nonneg_left prob_le_one (by positivity)
      _ = ENNReal.ofReal (δ / 2) := mul_one _
  calc (∫⁻ S, f S ∂ν)
      = (∫⁻ S in E, f S ∂ν) + ∫⁻ S in Eᶜ, f S ∂ν := hsplit
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hpart1 hpart2
    _ = ENNReal.ofReal (δ / 2 + δ / 2) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ = ENNReal.ofReal δ := by congr 1; ring

/-- **End-to-end Corollary 21 (`cor:generror`, `main.tex:624-633`) for `quantumBoostPMF`**:
With sample size `m ≥ qbSampleSize (vcDim (majClass H (qbIterations (ε / 2) γ))) ε δ`,
running `quantumBoostPMF` with empirical target `ε / 2` and failure budget
`T * δ_w + R * δ_p ≤ δ / 2` achieves joint generalization failure probability at most `δ`
over `(S ~ D^m, internal randomness of QuantumBoost)`. -/
theorem quantumBoostPMF_generalization_error {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α]
    (D : Measure (α × Bool)) [IsProbabilityMeasure D]
    {H : ConceptClass α Bool} (hH : HasFiniteVCDim H)
    {ε δ γ δ_w δ_p : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδw : 0 ≤ δ_w) (hδp0 : 0 < δ_p) (hδp1 : δ_p < 1)
    {m : ℕ} (hm : qbSampleSize (vcDim (majClass H (qbIterations (ε / 2) γ))) ε δ ≤ m)
    (weakLearner : LabeledSample α Bool m → (Fin m → ℝ) → PMF (α → Bool))
    (hW : ∀ S : LabeledSample α Bool m, ∀ Dw : Fin m → ℝ, IsDistribution Dw →
      (weakLearner S Dw).toOuterMeasure
        {h : α → Bool | ¬ (h ∈ H ∧ (1 / 2 : ℝ) + γ ≤ innerDist Dw (lossReal (lossVec S h)))} ≤
        ENNReal.ofReal δ_w)
    (hfail : (qbIterations (ε / 2) γ : ℝ) * δ_w +
      (projCount (qbIterations (ε / 2) γ) (qbInterval γ) : ℝ) * δ_p ≤ δ / 2) :
    have hm_pos : 0 < m := by
      have : 0 < qbSampleSize (vcDim (majClass H (qbIterations (ε / 2) γ))) ε δ := by
        simp only [qbSampleSize]; positivity
      exact lt_of_lt_of_le this hm
    (∫⁻ S : LabeledSample α Bool m,
      (quantumBoostPMF hm_pos S (weakLearner S) (ε / 2) γ δ_p).toOuterMeasure
        {h | ε < (error D h).toReal}
      ∂Measure.pi (fun _ : Fin m => D)) ≤ ENNReal.ofReal δ := by
  intro hm_pos
  obtain ⟨-, -, -, hjoint⟩ := quantumBoost_generalization_error D hH hε0 hε1 hδ0 hδ1 hm
  refine hjoint (fun S => quantumBoostPMF hm_pos S (weakLearner S) (ε / 2) γ δ_p) (fun S => ?_)
  have hemp := quantumBoostPMF_empirical_error hm_pos S (weakLearner S) (by positivity : 0 < ε / 2)
    (by linarith) hγ0 hγ1 hδw hδp0 hδp1 (hW S)
  exact hemp.trans hfail

/-- **Counterexample to the literal `d`-only sample-size formula in Corollary 21
(`cor:generror`, `main.tex:624-633`, also Theorem 23 `main.tex:655`)**:
For EVERY universal constant `C : ℝ`, let `d = 3`, `ε = 1 / 8`, `δ = 1 / 16`, and let `m` equal
the literal formula `⌈C * (d * log (d / (δ * ε)) + log (1 / δ)) / ε²⌉₊` depending only on
`d = vcDim H` (and not on `T` / `γ`). Then there exists a finite domain `Fin N`, a hypothesis
class `H = singletonClass N` with `vcDim H = 3`, and an edge `γ = 1 / (2 N) ∈ (0, 1 / 2)`
admitting a genuine `γ`-weak learner in `H` for EVERY target `f : Fin N → Bool` and EVERY
distribution `D` on `Fin N`, such that **every** randomized booster
`B : LabeledSample (Fin N) Bool m → PMF (Fin N → Bool)` (in particular `quantumBoostPMF`) fails
with joint probability `≥ 1 / 8 > 1 / 16 = δ` on some target concept `f : Fin N → Bool`. -/
theorem generror_literal_d_counterexample (C : ℝ) :
    let d : ℕ := 3
    let ε : ℝ := 1 / 8
    let δ : ℝ := 1 / 16
    let m : ℕ := ⌈C * ((d : ℝ) * Real.log ((d : ℝ) / (δ * ε)) + Real.log (1 / δ)) / ε ^ 2⌉₊
    ∃ (N : ℕ) (γ : ℝ),
      0 < N ∧ 0 < γ ∧ γ < 1 / 2 ∧
      vcDim (singletonClass N) = d ∧
      (∀ (f : Fin N → Bool) (D : Fin N → ℝ), IsDistribution D →
        ∃ h ∈ singletonClass N,
          1 / 2 + γ ≤ ∑ x : Fin N, if h x = f x then D x else 0) ∧
      (∀ B : LabeledSample (Fin N) Bool m → PMF (Fin N → Bool),
        ∃ f : Fin N → Bool,
          δ < (∑ xs : Fin m → Fin N,
            ((B (fun i => (xs i, f (xs i)))).toOuterMeasure
              {h : Fin N → Bool | ε <
                ((Finset.univ.filter fun x : Fin N => h x ≠ f x).card : ℝ) / N}).toReal) /
            (N ^ m : ℝ)) := by
  intro d ε δ m
  let N : ℕ := max 3 (2 * m + 1)
  have hN3 : 3 ≤ N := le_max_left 3 _
  have hNpos : 0 < N := by omega
  have h2m : 2 * m ≤ N := by
    have := le_max_right 3 (2 * m + 1); omega
  let γ : ℝ := 1 / (2 * (N : ℝ))
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 / 2 := by
    simp only [γ]
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    linarith
  refine ⟨N, γ, hNpos, hγ0, hγ1, vcDim_singletonClass_eq hN3, ?_, ?_⟩
  · intro f D hD
    obtain ⟨h, hh, hge⟩ := exists_weak_hyp_singletonClass hNpos f D hD.2
    exact ⟨h, hh, by simpa only [Finset.sum_filter] using hge⟩
  · intro B
    obtain ⟨f, hf⟩ := no_free_lunch_uniform_randomized hNpos h2m B
    exact ⟨f, lt_of_lt_of_le (by norm_num [δ]) hf⟩

end GeneralizationAndDisproof

/-! ### Overall Runtime of QuantumBoost (Theorem 23, `main.tex:654-676`) -/

section RuntimeBound

/-- **Theorem 23 (`Runtime of QuantumBoost`, `main.tex:654-676`)**:
With `γ ∈ (0, 1/2)`, `ε ∈ (0, 1)`, `δ ∈ (0, 1)`, `W ≥ 1` (weak-learner runtime/sample count),
`K = qbInterval γ = ⌈1 / γ⌉₊`, `ζ = γ / 4`, `T = qbIterations (ε / 2) γ`, and `R = projCount T K`:
1. At every iteration `t < T`, `density (M^t) ≥ exp (-3) * (ε / 2)`, so Theorem 15
   (`state_preparation`) prepares each copy of `|D^t⟩` in expected `≤ 51 / √ε + 4` queries to `M^t`
   (each costing `t + 1` elementary operations via `implicitMeasure`), and at every projection step
   `K ∣ (t + 1)` the exact Bregman projection scaling factor satisfies `1 ≤ c_t ≤ 21` (`ρ = 20`);
2. The iteration count satisfies `(T : ℝ) ≤ 4 * log (2 / ε) / γ² + 1 = O(log (1 / ε) / γ²)`, and
   the projection count satisfies `(R : ℝ) ≤ T * γ`;
3. The aggregate state-preparation + weak-learner runtime across all `T` rounds is bounded by
   `W * T * (T + 1) * (51 / √ε + 5) = O(W * log² (1 / ε) / (√ε * γ⁴))`;
4. The aggregate quantum approximate Bregman projection runtime across all `R` projections (via
   Theorem 22 `approx_bregman_quantum` with `ρ = 20`, `ζ = γ / 4`, `δ_p = δ / (4 * max 1 R)`) is
   bounded by `Õ(1 / (√ε * γ⁴))`, so the combined total runtime is `Õ(W / (√ε * γ⁴))`. -/
theorem quantumBoost_runtime {m : ℕ} (hm : 0 < m) {ε δ γ W : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hW : 1 ≤ W)
    (losses : ℕ → Fin m → Bool) (scales : ℕ → ℝ)
    (hval : ValidProjScales (ε / 2) γ (qbPrecision γ) (qbInterval γ) (qbIterations (ε / 2) γ)
      losses scales) :
    let K := qbInterval γ
    let ζ := qbPrecision γ
    let T := qbIterations (ε / 2) γ
    let R := projCount T K
    let M := implicitMeasure (ε / 2) γ K losses scales
    let δp := δ / (4 * (max 1 R : ℕ) : ℝ)
    let spQueriesPerCopy : ℝ := 8 / Real.sqrt (Real.exp (-3) * (ε / 2)) + 4
    let statePrepTotal : ℝ :=
      ∑ t : Fin T, (W * (((t.val + 1 : ℕ) : ℝ) * spQueriesPerCopy) + W)
    let sProj : ℕ := binSearchSteps 20 ζ
    let projCostPerStep : ℝ :=
      ((sProj + 1 : ℕ) : ℝ) *
        ((aeRepetitions (δp / ((sProj + 1 : ℕ) : ℝ)) *
          aeGridSize (meanEstPrecision (ε / 2) (ζ / 4)) : ℕ) : ℝ)
    let projTotal : ℝ :=
      ∑ t : Fin T, if K ∣ (t.val + 1) then ((t.val + 1 : ℕ) : ℝ) * projCostPerStep else 0
    -- (1) Density maintenance & exact projection scaling bound `c_t ≤ 21` (`ρ = 20`).
    (∀ t : Fin T, Real.exp (-3) * (ε / 2) ≤ density (M t.val)) ∧
    (∀ t : Fin T, K ∣ (t.val + 1) →
      ∃ (c : ℝ) (Mstar : Fin m → ℝ),
        1 ≤ c ∧ c ≤ 21 ∧ Mstar = scaleClip c (multUpdate γ (M t.val) (losses t.val)) ∧
          IsBregmanProjection (ε / 2) (multUpdate γ (M t.val) (losses t.val)) Mstar) ∧
    -- (2) Iteration & projection count bounds.
    ((T : ℝ) ≤ 4 * Real.log (2 / ε) / γ ^ 2 + 1) ∧
    ((R : ℝ) ≤ (T : ℝ) * γ) ∧
    -- (3) State-preparation + weak-learner runtime bound `O(W * T² / √ε)`.
    (statePrepTotal ≤ W * (T : ℝ) * ((T : ℝ) + 1) * (51 / Real.sqrt ε + 5)) ∧
    -- (4) Quantum approximate projection runtime bound `Õ(R * T / (√ε * γ))`.
    (projTotal ≤ (R : ℝ) * (T : ℝ) *
      (max 0 (Real.log (320 / γ) / Real.log 2) + 3) *
      ((50 * (Real.log (1 / δp) +
        Real.log (max 0 (Real.log (320 / γ) / Real.log 2) + 3)) + 2) *
        (91 * Real.pi / (Real.sqrt ε * γ) + Real.pi + 2))) := by
  intro K ζ T R M δp spQueriesPerCopy statePrepTotal sProj projCostPerStep projTotal
  have hKpos : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
  have hTpos : 0 < T := Nat.succ_pos _
  have hε2_0 : 0 < ε / 2 := by positivity
  have hε2_1 : ε / 2 ≤ 1 := by linarith
  have hγ_lt1 : γ < 1 := by linarith
  have hdecay : Real.exp (-3) ≤ (1 - γ) ^ K := exp_neg_three_le_one_sub_pow_qbInterval hγ0 hγ1
  have hchk := implicitMeasure_pointwise_ge_checkpoint hm hKpos hε2_0 hε2_1 hγ0.le hγ_lt1 hval
  -- (1a) Density lower bound at every step `t < T`.
  have hdens_ge : ∀ t : Fin T, Real.exp (-3) * (ε / 2) ≤ density (M t.val) := fun t => by
    obtain ⟨hhd, hpt⟩ := hchk t.val t.isLt.le
    have hpow_ge : (1 - γ) ^ K ≤ (1 - γ) ^ (t.val % K) :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.mod_lt t.val hKpos).le
    have hdens_pt :
        (1 - γ) ^ (t.val % K) * density (M (t.val - t.val % K)) ≤ density (M t.val) :=
      mul_density_le_density hpt
    calc Real.exp (-3) * (ε / 2)
        ≤ (1 - γ) ^ K * (ε / 2) := mul_le_mul_of_nonneg_right hdecay hε2_0.le
      _ ≤ (1 - γ) ^ (t.val % K) * (ε / 2) := mul_le_mul_of_nonneg_right hpow_ge hε2_0.le
      _ ≤ (1 - γ) ^ (t.val % K) * density (M (t.val - t.val % K)) :=
          mul_le_mul_of_nonneg_left hhd.2 (pow_nonneg (by linarith) _)
      _ ≤ density (M t.val) := hdens_pt
  -- (1b) Universal projection scaling bound `c_t ≤ 21` at every projection step `K ∣ (t + 1)`.
  have hscale21 : ∀ t : Fin T, K ∣ (t.val + 1) →
      ∃ (c : ℝ) (Mstar : Fin m → ℝ),
        1 ≤ c ∧ c ≤ 21 ∧ Mstar = scaleClip c (multUpdate γ (M t.val) (losses t.val)) ∧
          IsBregmanProjection (ε / 2) (multUpdate γ (M t.val) (losses t.val)) Mstar := by
    intro t hd
    obtain ⟨hhd, hpt⟩ := hchk t.val t.isLt.le
    set N := multUpdate γ (M t.val) (losses t.val)
    have hMt_disc : IsDiscreteMeasure (M t.val) := fun i =>
      ⟨(implicitMeasure_pos_and_le_one hε2_0 hε2_1 hγ0.le hγ_lt1 hval t.val t.isLt.le i).1.le,
        (implicitMeasure_pos_and_le_one hε2_0 hε2_1 hγ0.le hγ_lt1 hval t.val t.isLt.le i).2⟩
    have hNdisc : IsDiscreteMeasure N :=
      multUpdate_isDiscreteMeasure hγ0.le hγ_lt1.le hMt_disc _
    have hmod_le : t.val % K + 1 ≤ K := Nat.mod_lt t.val hKpos
    have hptN : ∀ i : Fin m, (1 - γ) ^ K * M (t.val - t.val % K) i ≤ N i := fun i => by
      have hpow_ge : (1 - γ) ^ K ≤ (1 - γ) ^ (t.val % K + 1) :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hmod_le
      have hstep : (1 - γ) * M t.val i ≤ N i :=
        one_sub_mul_le_multUpdate hγ0.le (fun j => (hMt_disc j).1) _ i
      calc (1 - γ) ^ K * M (t.val - t.val % K) i
          ≤ (1 - γ) ^ (t.val % K + 1) * M (t.val - t.val % K) i :=
            mul_le_mul_of_nonneg_right hpow_ge (hhd.1 i).1
        _ = (1 - γ) * ((1 - γ) ^ (t.val % K) * M (t.val - t.val % K) i) := by
            rw [pow_succ']; ring
        _ ≤ (1 - γ) * M t.val i := mul_le_mul_of_nonneg_left (hpt i) (by linarith)
        _ ≤ N i := hstep
    exact exists_bregmanProjection_scale_le_21 hm hε2_0 hγ0 hγ1 hhd hNdisc hptN
  -- (2) Iteration and projection count bounds.
  have hT_le : (T : ℝ) ≤ 4 * Real.log (2 / ε) / γ ^ 2 + 1 := by
    simpa only [one_div_div] using qbIterations_le hε2_0 hε2_1 hγ0
  have hR_le : (R : ℝ) ≤ (T : ℝ) * γ := by
    simp only [R, projCount_eq_div hKpos]
    have hdiv_le : ((T / K : ℕ) : ℝ) ≤ (T : ℝ) / K := by
      have h := Nat.div_mul_le_self T K
      have hR : ((T / K : ℕ) : ℝ) * K ≤ (T : ℝ) := by exact_mod_cast h
      exact (le_div_iff₀ hK0).mpr hR
    have hK_ge : 1 / γ ≤ (K : ℝ) := Nat.le_ceil _
    have h1 : 1 ≤ γ * (K : ℝ) := by
      have := mul_le_mul_of_nonneg_left hK_ge hγ0.le
      rwa [mul_one_div_cancel hγ0.ne'] at this
    have hinvK : (T : ℝ) / K ≤ (T : ℝ) * γ := by
      rw [div_le_iff₀ hK0]; nlinarith
    exact hdiv_le.trans hinvK
  -- (3) State-preparation + weak-learner aggregate runtime.
  have hsp_const : spQueriesPerCopy ≤ 51 / Real.sqrt ε + 4 := by
    simp only [spQueriesPerCopy]
    have hsqrt_eq : 1 / Real.sqrt (Real.exp (-3) * (ε / 2)) =
        Real.sqrt (2 * Real.exp 3) / Real.sqrt ε := by
      have hpos1 : 0 < Real.exp (-3) * (ε / 2) := by positivity
      have hpos2 : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
      rw [div_eq_div_iff (Real.sqrt_pos.mpr hpos1).ne' hpos2.ne', one_mul,
        ← Real.sqrt_mul (by positivity)]
      congr 1
      have : 2 * Real.exp 3 * (Real.exp (-3) * (ε / 2)) = ε := by
        have h : Real.exp 3 * Real.exp (-3) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        linear_combination ε * h
      rw [this]
    have hsq42 : Real.sqrt (2 * Real.exp 3) ≤ 6.375 := by
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h2e3 : 2 * Real.exp 3 ≤ 6.375 ^ 2 := by
        rw [he3]
        have hpow : (Real.exp 1) ^ 3 ≤ (2.72 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le he.le 3
        norm_num at hpow ⊢; linarith
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, h2e3⟩
    have hmul : 8 / Real.sqrt (Real.exp (-3) * (ε / 2)) =
        8 * Real.sqrt (2 * Real.exp 3) / Real.sqrt ε := by
      rw [show 8 / Real.sqrt (Real.exp (-3) * (ε / 2)) =
        8 * (1 / Real.sqrt (Real.exp (-3) * (ε / 2))) by ring, hsqrt_eq]; ring
    rw [hmul]
    have h8 : 8 * Real.sqrt (2 * Real.exp 3) ≤ 51 := by linarith
    have hdiv := div_le_div_of_nonneg_right h8 (Real.sqrt_nonneg ε)
    linarith
  have hsp_total : statePrepTotal ≤ W * (T : ℝ) * ((T : ℝ) + 1) * (51 / Real.sqrt ε + 5) := by
    simp only [statePrepTotal]
    have hterm : ∀ t : Fin T,
        W * (((t.val + 1 : ℕ) : ℝ) * spQueriesPerCopy) + W ≤
          W * ((T : ℝ) + 1) * (51 / Real.sqrt ε + 5) := fun t => by
      have ht_le : ((t.val + 1 : ℕ) : ℝ) ≤ (T : ℝ) + 1 := by
        have : t.val + 1 ≤ T + 1 := by omega
        exact_mod_cast this
      have hsp0 : 0 ≤ spQueriesPerCopy := by simp only [spQueriesPerCopy]; positivity
      have h1 : ((t.val + 1 : ℕ) : ℝ) * spQueriesPerCopy ≤
          ((T : ℝ) + 1) * (51 / Real.sqrt ε + 4) :=
        mul_le_mul ht_le hsp_const hsp0 (by positivity)
      have h2 : W * (((t.val + 1 : ℕ) : ℝ) * spQueriesPerCopy) ≤
          W * (((T : ℝ) + 1) * (51 / Real.sqrt ε + 4)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h3 : W ≤ W * ((T : ℝ) + 1) := by nlinarith
      linarith
    calc ∑ t : Fin T, (W * (((t.val + 1 : ℕ) : ℝ) * spQueriesPerCopy) + W)
        ≤ ∑ _t : Fin T, W * ((T : ℝ) + 1) * (51 / Real.sqrt ε + 5) :=
          Finset.sum_le_sum fun t _ => hterm t
      _ = W * (T : ℝ) * ((T : ℝ) + 1) * (51 / Real.sqrt ε + 5) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- (4) Quantum approximate projection aggregate runtime.
  have hproj_total : projTotal ≤ (R : ℝ) * (T : ℝ) *
      (max 0 (Real.log (320 / γ) / Real.log 2) + 3) *
      ((50 * (Real.log (1 / δp) +
        Real.log (max 0 (Real.log (320 / γ) / Real.log 2) + 3)) + 2) *
        (91 * Real.pi / (Real.sqrt ε * γ) + Real.pi + 2)) := by
    have hmax_pos : (0 : ℝ) < (max 1 R : ℕ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le one_pos (le_max_left 1 R))
    have hmax_ge1 : (1 : ℝ) ≤ (max 1 R : ℕ) := by exact_mod_cast le_max_left 1 R
    have hδp0 : 0 < δp := by simp only [δp]; positivity
    have hδp1 : δp < 1 := by
      simp only [δp]
      rw [div_lt_one (by positivity)]; linarith
    have hζ0 : 0 < ζ := qbPrecision_pos hγ0
    have hζ1 : ζ < 1 / 2 := qbPrecision_lt_half hγ1
    have hproj_step_le : projCostPerStep ≤
        (max 0 (Real.log (320 / γ) / Real.log 2) + 3) *
          ((50 * (Real.log (1 / δp) +
            Real.log (max 0 (Real.log (320 / γ) / Real.log 2) + 3)) + 2) *
            (91 * Real.pi / (Real.sqrt ε * γ) + Real.pi + 2)) := by
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      let N1 : Fin m → ℝ := fun _ => 1
      have hN1 : IsDiscreteMeasure N1 := fun _ => ⟨zero_le_one, le_rfl⟩
      have hN1_hd : IsHighDensity (ε / 2) N1 := ⟨hN1, by rw [density_const]; exact hε2_1⟩
      obtain ⟨-, hcost⟩ := approx_bregman_quantum hm hε2_0 hζ0 hζ1 (by norm_num : (0 : ℝ) < 20)
        hδp0 hδp1 zero_le_one hN1 (by norm_num) (scaleClip_one hN1).symm
        (isBregmanProjection_self hN1_hd)
      have h4rho : 4 * (20 : ℝ) / ζ = 320 / γ := by
        rw [show ζ = qbPrecision γ from rfl, div_qbPrecision]; ring
      have h16_le :
          16 * Real.pi / (Real.sqrt (ε / 2) * ζ) ≤ 91 * Real.pi / (Real.sqrt ε * γ) := by
        have hsq2 : Real.sqrt (ε / 2) = Real.sqrt ε / Real.sqrt 2 := Real.sqrt_div hε0.le 2
        have hsqrt2_le : Real.sqrt 2 ≤ 91 / 64 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        rw [hsq2]
        have heq : 16 * Real.pi / (Real.sqrt ε / Real.sqrt 2 * ζ) =
            64 * Real.sqrt 2 * Real.pi / (Real.sqrt ε * γ) := by
          have h4ζ : 4 * ζ = γ := four_mul_qbPrecision γ
          have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
          have he : (0 : ℝ) < Real.sqrt ε := Real.sqrt_pos.mpr hε0
          rw [← h4ζ]; field_simp [h2.ne', he.ne', hζ0.ne']; ring
        rw [heq]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have h64 : 64 * Real.sqrt 2 ≤ 91 := by linarith
        exact mul_le_mul_of_nonneg_right h64 Real.pi_pos.le
      simp only [projCostPerStep, sProj]
      rw [one_mul, one_mul, h4rho] at hcost
      refine hcost.trans ?_
      have hlog_nonneg : 0 ≤ Real.log (1 / δp) := (Real.log_pos ((one_lt_div hδp0).mpr hδp1)).le
      have hlog_m : 0 ≤ Real.log (max 0 (Real.log (320 / γ) / Real.log 2) + 3) :=
        Real.log_nonneg (by linarith [le_max_left (0 : ℝ) (Real.log (320 / γ) / Real.log 2)])
      gcongr
    have hproj_sum : projTotal ≤ (R : ℝ) * (T : ℝ) * projCostPerStep := by
      simp only [projTotal]
      have hterm : ∀ t : Fin T,
          (if K ∣ (t.val + 1) then ((t.val + 1 : ℕ) : ℝ) * projCostPerStep else 0) ≤
            if K ∣ (t.val + 1) then (T : ℝ) * projCostPerStep else 0 := fun t => by
        split_ifs
        · have ht : ((t.val + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast t.isLt
          exact mul_le_mul_of_nonneg_right ht (by simp only [projCostPerStep]; positivity)
        · exact le_rfl
      calc ∑ t : Fin T, (if K ∣ (t.val + 1) then ((t.val + 1 : ℕ) : ℝ) * projCostPerStep else 0)
          ≤ ∑ t : Fin T, (if K ∣ (t.val + 1) then (T : ℝ) * projCostPerStep else 0) :=
            Finset.sum_le_sum fun t _ => hterm t
        _ = (R : ℝ) * ((T : ℝ) * projCostPerStep) := by
            rw [Fin.sum_univ_eq_sum_range (fun t =>
              if K ∣ (t + 1) then (T : ℝ) * projCostPerStep else 0),
              ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            rfl
        _ = (R : ℝ) * (T : ℝ) * projCostPerStep := by ring
    calc projTotal ≤ (R : ℝ) * (T : ℝ) * projCostPerStep := hproj_sum
      _ ≤ (R : ℝ) * (T : ℝ) *
            ((max 0 (Real.log (320 / γ) / Real.log 2) + 3) *
              ((50 * (Real.log (1 / δp) +
                Real.log (max 0 (Real.log (320 / γ) / Real.log 2) + 3)) + 2) *
                (91 * Real.pi / (Real.sqrt ε * γ) + Real.pi + 2))) :=
          mul_le_mul_of_nonneg_left hproj_step_le (by positivity)
      _ = _ := by ring
  exact ⟨hdens_ge, hscale21, hT_le, hR_le, hsp_total, hproj_total⟩

end RuntimeBound

/-! ### Non-Degenerate Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete non-degenerate joint witness on `Fin 4` (`ε = 1/4`, `γ = 1/4`, `K = 4`, `ζ = 1/16`,
`T = 2`, non-constant Boolean losses, uniform `ε`-smooth distribution `D`) showing all
hypotheses of `quantumBoost_regret_bound` are jointly satisfiable on a non-trivial instance. -/
theorem quantumBoost_regret_witness :
    ∃ (losses : ℕ → Fin 4 → Bool) (scales : ℕ → ℝ) (D : Fin 4 → ℝ),
      ValidProjScales (1 / 4) (1 / 4) (1 / 16) 4 2 losses scales ∧
      IsSmooth (1 / 4) D ∧
      (∃ i j : Fin 4, losses 0 i ≠ losses 0 j) := by
  let losses : ℕ → Fin 4 → Bool := fun _ i => decide (i.val < 2)
  let scales : ℕ → ℝ := fun _ => 1
  let D : Fin 4 → ℝ := fun _ => 1 / 4
  refine ⟨losses, scales, D, ?_, ?_, ⟨0, 2, by decide⟩⟩
  · intro t ht hd
    omega
  · refine ⟨⟨fun _ => by norm_num [D], by norm_num [D, Fin.sum_univ_four]⟩, fun i => ?_⟩
    simp only [D, Fintype.card_fin]
    norm_num

end NonVacuityWitnesses

end Papers.arxiv_2510_05089
