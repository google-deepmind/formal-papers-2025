module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned,
"Derivation of resonance-based schemes via normal forms", arXiv:2511.07838,
https://arxiv.org/abs/2511.07838. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07838.BilinearPairings
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normal-Form Expansion (`Taylor_phi` and `main_corollary`)

This module formalizes Section 5 Proposition `Taylor_phi` and Corollary `main_corollary` of
`arXiv:2511.07838` under standard Lean axioms, together with an explicit counterexample to the
printed reduced-coproduct typo in Corollary `main_corollary`.

## Main declarations

- `psiRemWord`, `psiRemLin`, `psiRemBoundWord`, `taylorPhiStepRem`, `taylorPhiStepRemBound`,
  `taylorPhiTail`, `taylor_phi`, `norm_taylorPhiStepRem_le`: Proposition `Taylor_phi` and its
  quantitative step-remainder bound.
- `main_corollary`, `main_corollary_printed_reducedDelta_counterexample`: Corollary
  `main_corollary` on the corrected reduced coproduct $\tilde{\Delta}_{\mathrm{BCK}}$ and a
  counterexample to the printed formula $\Delta_{\mathrm{BCK}} T - \mathbf{1} \otimes T$.

## Source correspondence

- Proposition `Taylor_phi` (`arXiv:2511.07838`, Section 5): `taylorPhiTail`, `taylorPhiStepRem`,
  `taylorPhiStepRemBound`, `taylor_phi`, `norm_taylorPhiStepRem_le`.
- Corollary `main_corollary` (`arXiv:2511.07838`, Section 5): `main_corollary`.

## Formalization Notes

- Section 5 (`arXiv:2511.07838`, Corollary `main_corollary`): the printed reduced coproduct
  $\Delta_{\mathrm{BCK}} T - \mathbf{1} \otimes T$ drops $\mathbf{1} \otimes T$ and keeps
  $T \otimes \mathbf{1}$, violating both the arborification sum identity and Corollary
  `main_corollary` (`main_corollary_printed_reducedDelta_counterexample`); the corrected formula is
  $\tilde{\Delta}_{\mathrm{BCK}} T = \Delta_{\mathrm{BCK}} T - T \otimes \mathbf{1}$.
- Section 5 (`arXiv:2511.07838`, Proposition `Taylor_phi` and Corollary `main_corollary`): the
  degree sums over $m$ run up to $r + p$ (in `Taylor_phi`) and $r + |T|_{\mathrm{ord}}$ (in
  `main_corollary`) rather than $r$, matching the repaired Proposition `partial_derivative`.
-/

public section

namespace Papers.arxiv_2511_07838

open scoped TensorProduct

/-! ### 1. Proposition `Taylor_phi` -/

section TaylorPhiSection

variable {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
  (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)

/-- Exact one-step remainder `psiRem` extended to arbitrary words (vanishing on `[]`). -/
noncomputable def psiRemWord (r : ℕ) (t : ℝ) : Word ι → ℂ
  | [] => 0
  | T :: w => psiRem domSplit lowSplit μ r T w t

@[simp] theorem psiRemWord_nil (r : ℕ) (t : ℝ) :
    psiRemWord domSplit lowSplit μ r t [] = 0 := by rfl

@[simp] theorem psiRemWord_cons (r : ℕ) (t : ℝ) (T : DecTree ι) (w : Word ι) :
    psiRemWord domSplit lowSplit μ r t (T :: w) = psiRem domSplit lowSplit μ r T w t := by rfl

/-- Linear lift of `psiRemWord` to `WordAlg ι`. -/
noncomputable def psiRemLin (r : ℕ) (t : ℝ) : WordAlg ι →ₗ[ℂ] ℂ :=
  liftWordLin (psiRemWord domSplit lowSplit μ r t)

@[simp] theorem psiRemLin_wordBasis (r : ℕ) (t : ℝ) (w : Word ι) :
    psiRemLin domSplit lowSplit μ r t (wordBasis w) =
      psiRemWord domSplit lowSplit μ r t w := by simp [psiRemLin]

/-- Quantitative remainder constant `psiRemBound` extended to arbitrary words. -/
noncomputable def psiRemBoundWord (r : ℕ) : Word ι → ℝ
  | [] => 0
  | T :: w => psiRemBound domSplit lowSplit μ r T w

@[simp] theorem psiRemBoundWord_nil (r : ℕ) :
    psiRemBoundWord domSplit lowSplit μ r [] = 0 := by rfl

@[simp] theorem psiRemBoundWord_cons (r : ℕ) (T : DecTree ι) (w : Word ι) :
    psiRemBoundWord domSplit lowSplit μ r (T :: w) =
      psiRemBound domSplit lowSplit μ r T w := by rfl

theorem psiRemBoundWord_nonneg (r : ℕ) (w : Word ι) :
    0 ≤ psiRemBoundWord domSplit lowSplit μ r w := by
  cases w with
  | nil => simp
  | cons T w' => exact psiRemBound_nonneg domSplit lowSplit μ r T w'

private lemma norm_psiRemWord_le (r : ℕ) (w : Word ι) (t : ℝ) :
    ‖psiRemWord domSplit lowSplit μ r t w‖ ≤
      |t| ^ (r + w.length) * psiRemBoundWord domSplit lowSplit μ r w := by
  cases w with
  | nil => simp
  | cons T w' =>
    simpa [List.length_cons, add_assoc] using norm_psiRem_le domSplit lowSplit μ r T w' t

/-- Exact order-`p` integral remainder in Proposition `Taylor_phi`:
$\int_0^t \bigl((\Pi\cdot)(s) \otimes \mathrm{psiRem}(\mathfrak{a}_p(\cdot))(s)\bigr)
\Delta_{\mathrm{BCK}} T \, ds$. -/
noncomputable def taylorPhiStepRem (r p : ℕ) (T : DecTree ι) (t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t,
    evalForestWordPair (oscLin ω μ s) (psiRemLin domSplit lowSplit μ r s)
      (LinearMap.lTensor (ForestAlg ι) (arboOrd p) (deltaBCK (treeBasis T)))

theorem taylorPhiStepRem_def (r p : ℕ) (T : DecTree ι) (t : ℝ) :
    taylorPhiStepRem ω domSplit lowSplit μ r p T t =
      ∫ s in (0 : ℝ)..t,
        evalForestWordPair (oscLin ω μ s) (psiRemLin domSplit lowSplit μ r s)
          (LinearMap.lTensor (ForestAlg ι) (arboOrd p) (deltaBCK (treeBasis T))) := by rfl

/-- Explicit constant bounding `‖taylorPhiStepRem ... r p T t‖ / |t|^(r + treeOrd T + 1)`. -/
noncomputable def taylorPhiStepRemBound (r p : ℕ) (T : DecTree ι) : ℝ :=
  (forestWordToFinsupp
    (LinearMap.lTensor (ForestAlg ι) (arboOrd p) (deltaBCK (treeBasis T)))).sum
    fun q c ↦ ‖c‖ * forestDAlpha μ q.1 * psiRemBoundWord domSplit lowSplit μ r q.2

theorem taylorPhiStepRemBound_def (r p : ℕ) (T : DecTree ι) :
    taylorPhiStepRemBound domSplit lowSplit μ r p T =
      (forestWordToFinsupp
        (LinearMap.lTensor (ForestAlg ι) (arboOrd p) (deltaBCK (treeBasis T)))).sum
        fun q c ↦ ‖c‖ * forestDAlpha μ q.1 * psiRemBoundWord domSplit lowSplit μ r q.2 := by rfl

theorem taylorPhiStepRemBound_nonneg (r p : ℕ) (T : DecTree ι) :
    0 ≤ taylorPhiStepRemBound domSplit lowSplit μ r p T :=
  Finsupp.sum_nonneg fun q _ ↦
    mul_nonneg (mul_nonneg (norm_nonneg _) (forestDAlpha_nonneg μ q.1))
      (psiRemBoundWord_nonneg domSplit lowSplit μ r q.2)

/-- Level-`ℓ` integral tail in Proposition `Taylor_phi`:
$\sum_{m=0}^{r+\ell} \int_0^t \bigl((\Pi\cdot)(s) \otimes \Psi_m(\mathfrak{a}_\ell(\cdot))(s)\bigr)
\Delta_{\mathrm{BCK}} T \, ds$. -/
noncomputable def taylorPhiTail (r ℓ : ℕ) (T : DecTree ι) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.range (r + ℓ + 1),
    ∫ s in (0 : ℝ)..t,
      evalForestWordPair (oscLin ω μ s)
        (psiIntermLin (evalTreePhase ω) domSplit lowSplit μ r m s)
        (LinearMap.lTensor (ForestAlg ι) (arboOrd ℓ) (deltaBCK (treeBasis T)))

theorem taylorPhiTail_def (r ℓ : ℕ) (T : DecTree ι) (t : ℝ) :
    taylorPhiTail ω domSplit lowSplit μ r ℓ T t =
      ∑ m ∈ Finset.range (r + ℓ + 1),
        ∫ s in (0 : ℝ)..t,
          evalForestWordPair (oscLin ω μ s)
            (psiIntermLin (evalTreePhase ω) domSplit lowSplit μ r m s)
            (LinearMap.lTensor (ForestAlg ι) (arboOrd ℓ) (deltaBCK (treeBasis T))) := by rfl

private noncomputable def derivPsiValLin (r m : ℕ) (t : ℝ) : WordAlg ι →ₗ[ℂ] ℂ :=
  liftWordLin fun w ↦ evalExpPoly t (derivExpPoly (psiExpPoly domSplit lowSplit μ r m false w))

private noncomputable def derivOscLin (t : ℝ) : ForestAlg ι →ₗ[ℂ] ℂ :=
  evalPair (oscLin ω μ t) (corollaOscDerivLin ω μ t) ∘ₗ
    LinearMap.lTensor (ForestAlg ι) projA ∘ₗ deltaBCK

private lemma psiInterm_eq_zero_of_length_le (ωLetter : DecTree ι → ℝ)
    {r m : ℕ} {w : Word ι} (hm : r + w.length ≤ m) (t : ℝ) :
    psiInterm ωLetter domSplit lowSplit μ r m w t = 0 := by
  cases w with
  | nil => simp
  | cons T w' =>
    cases w' with
    | nil =>
      rw [psiInterm_singleton]; have hne : m ≠ 0 := by simp at hm; omega
      simp [hne]
    | cons T' w'' =>
      rw [psiInterm_cons_of_ne_nil ωLetter domSplit lowSplit μ r m T (List.cons_ne_nil T' w'') t,
        psiVal_eq_zero_of_gt domSplit lowSplit μ false (by simp at hm ⊢; omega), mul_zero]

private lemma continuous_forestOsc (F : Forest ι) :
    Continuous (fun s : ℝ ↦ forestOsc ω μ F s) := by
  simpa only [forestOsc_def] using continuous_evalExpPoly (forestOscExp ω μ F)

private lemma continuous_derivOscLin (x : ForestAlg ι) :
    Continuous (fun s : ℝ ↦ derivOscLin ω μ s x) := by
  have hbase : ∀ u : ForestAlg ι ⊗[ℂ] ForestAlg ι,
      Continuous (fun s : ℝ ↦
        evalPair (oscLin ω μ s) (corollaOscDerivLin ω μ s)
          (LinearMap.lTensor (ForestAlg ι) projA u)) := fun u ↦ by
    refine TensorProduct.inductionOn u (fun a b ↦ ?_)
      (fun _ _ hu₁ hu₂ ↦ by simpa [map_add] using hu₁.fun_add hu₂)
    have ha : Continuous (fun s : ℝ ↦ oscLin ω μ s a) := by
      induction a using forestAlg_induction_linear with
      | h0 => simp [continuous_const]
      | hadd _ _ ha₁ ha₂ => simpa [map_add] using ha₁.fun_add ha₂
      | hsmul F c => simpa [map_smul] using continuous_const.fun_mul (continuous_forestOsc ω μ F)
    have hb : Continuous (fun s : ℝ ↦ corollaOscDerivLin ω μ s (projA b)) := by
      induction b using forestAlg_induction_linear with
      | h0 => simp [continuous_const]
      | hadd _ _ hb₁ hb₂ => simpa [map_add] using hb₁.fun_add hb₂
      | hsmul F c =>
        classical
        have hF : Continuous (fun s : ℝ ↦ corollaOscDerivLin ω μ s (projA (forestBasis F))) := by
          rw [projA_forestBasis]
          split_ifs with h1
          · rcases h1 with ⟨T, rfl, _⟩
            have hfun : (fun s : ℝ ↦ corollaOscDerivLin ω μ s (forestBasis {T})) =
                fun s ↦ evalExpPoly s ((-Complex.I * μ T.rootLabel.2 T.rootFreq) •
                  expBasis 0 (evalTreePhase ω T)) := by
              ext s; rw [← treeBasis_def, corollaOscDerivLin_treeBasis]; simp [mul_assoc]
            rw [hfun]; exact continuous_evalExpPoly _
          · simp [continuous_const]
        simpa [map_smul] using continuous_const.fun_mul hF
    simpa [LinearMap.lTensor_tmul, evalPair_tmul] using ha.fun_mul hb
  simpa [derivOscLin] using hbase (deltaBCK x)

private lemma neg_evalForestWordPair_derivOsc_eq_next (r m : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (s : ℝ)
    (T : DecTree ι) :
    - evalForestWordPair (derivOscLin ω μ s) (psiValLin domSplit lowSplit μ r m false s)
        (LinearMap.lTensor (ForestAlg ι) (arboOrd ℓ) (deltaBCK (treeBasis T))) =
      evalForestWordPair (oscLin ω μ s)
        (psiIntermLin (evalTreePhase ω) domSplit lowSplit μ r m s)
        (LinearMap.lTensor (ForestAlg ι) (arboOrd (ℓ + 1)) (deltaBCK (treeBasis T))) := by
  let f := oscLin ω μ s
  let g := corollaOscDerivLin ω μ s ∘ₗ projA
  let h := psiValLin domSplit lowSplit μ r m false s ∘ₗ arboOrd ℓ
  have hf1 : f 1 = 1 := by simp [f, ← forestBasis_zero]
  have hfmul : ∀ x y, f (x * y) = f x * f y := fun x y ↦ by
    induction x using forestAlg_induction_linear with
    | h0 => simp
    | hadd _ _ hx₁ hx₂ => simp [add_mul, hx₁, hx₂]
    | hsmul F₁ c₁ =>
      induction y using forestAlg_induction_linear with
      | h0 => simp
      | hadd _ _ hy₁ hy₂ => rw [mul_add, map_add, map_add, mul_add, hy₁, hy₂]
      | hsmul F₂ c₂ =>
        rw [smul_mul_smul_comm, ← forestBasis_add, map_smul, map_smul, map_smul]
        simp only [f, oscLin_forestBasis, forestOsc_add, smul_eq_mul]; ring
  have hg1 : g 1 = 0 := by simp [g]
  have hgmul : ∀ x y, g (x * y) = g x * epsZero y + epsZero x * g y := fun x y ↦ by
    simp only [g, LinearMap.comp_apply, projA_mul, map_add, map_smul, smul_eq_mul]; ring
  have hL : evalForestWordPair (derivOscLin ω μ s) (psiValLin domSplit lowSplit μ r m false s)
        (LinearMap.lTensor (ForestAlg ι) (arboOrd ℓ) (deltaBCK (treeBasis T))) =
      evalPair (evalPair f g ∘ₗ deltaBCK) h (deltaBCK (treeBasis T)) := by
    have hd : derivOscLin ω μ s = evalPair f g ∘ₗ deltaBCK := by
      apply LinearMap.ext; intro x
      simp only [derivOscLin, LinearMap.comp_apply]
      exact TensorProduct.inductionOn (deltaBCK x) (fun _ _ ↦ by simp [f, g])
        (fun _ _ ha hb ↦ by simp [ha, hb])
    rw [hd]
    exact TensorProduct.inductionOn (deltaBCK (treeBasis T)) (fun _ _ ↦ by simp [h])
      (fun _ _ ha hb ↦ by simp [ha, hb])
  have hneg_step : ∀ b : ForestAlg ι,
      - evalPair g h (graftAdj b) =
        psiIntermLin (evalTreePhase ω) domSplit lowSplit μ r m s (arboOrd (ℓ + 1) b) := by
    intro b; rw [arboOrd_succ]
    refine TensorProduct.inductionOn (graftAdj b) (fun p q ↦ ?_)
      (fun _ _ ha hb ↦ by simp only [map_add, neg_add, ha, hb])
    rw [evalPair_tmul, TensorProduct.map_tmul]
    set y := arboOrd ℓ q with hy_def
    have hy : ∀ w ∈ y.support, w ≠ [] := fun w hw hnil ↦ by
      have hlen := (arboOrd_mem_length_letters ℓ q hw).1; rw [hnil] at hlen; simp at hlen; omega
    induction p using forestAlg_induction_linear with
    | h0 => simp
    | hadd _ _ hp₁ hp₂ => simp only [map_add, add_mul, neg_add, TensorProduct.add_tmul, hp₁, hp₂]
    | hsmul F c =>
      classical
      rw [map_smul, map_smul, smul_mul_assoc, ← smul_neg, ← TensorProduct.smul_tmul', map_smul,
        map_smul]
      congr 1
      by_cases hF : ∃ A : DecTree ι, F = {A} ∧ IsLetter A
      · rcases hF with ⟨A, rfl, hA⟩
        simp only [g, h, LinearMap.comp_apply, ← treeBasis_def, projA_treeBasis, ite_eq_left hA,
          concatLin_treeBasis, corollaOscDerivLin_treeBasis]
        have hySum : y = ∑ w ∈ y.support, y w • wordBasis w := by
          conv_lhs => rw [← Finsupp.sum_single y]
          simp [Finsupp.sum, wordBasis_def, Finsupp.smul_single]
        conv_lhs => rw [← hy_def, hySum]
        conv_rhs => rw [hySum]
        simp only [map_sum, map_smul, psiValLin_wordBasis, prependWordAlg_wordBasis,
          psiIntermLin_wordBasis, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [psiInterm_cons_of_ne_nil _ _ _ _ _ _ _ (hy w hw)]; simp only [smul_eq_mul]; ring
      · simp only [g, LinearMap.comp_apply, projA_forestBasis, ite_eq_right hF, map_zero,
          zero_mul, neg_zero, TensorProduct.zero_tmul]
  rw [hL, treeBasis_def, evalPair_coassoc f g hf1 hfmul hg1 hgmul {T} h, ← treeBasis_def]
  exact TensorProduct.inductionOn (deltaBCK (treeBasis T))
    (fun a b ↦ by simp only [LinearMap.lTensor_tmul, evalPair_tmul, evalForestWordPair_tmul,
      LinearMap.comp_apply, ← mul_neg, hneg_step, f])
    (fun _ _ ha hb ↦ by simp only [map_add, neg_add, ha, hb])

private lemma norm_integral_le_abs_pow_succ_div {f : ℝ → ℂ} {C : ℝ} {n : ℕ}
    (hf : Continuous f) (hbound : ∀ s : ℝ, ‖f s‖ ≤ |s| ^ n * C) (t : ℝ) :
    ‖∫ s in (0 : ℝ)..t, f s‖ ≤ |t| ^ (n + 1) / ((n + 1 : ℕ) : ℝ) * C := by
  by_cases ht : 0 ≤ t
  · have hmono : (∫ s in (0 : ℝ)..t, ‖f s‖) ≤ ∫ s in (0 : ℝ)..t, s ^ n * C :=
      intervalIntegral.integral_mono_on ht (hf.norm.intervalIntegrable 0 t)
        (((continuous_pow n).mul continuous_const).intervalIntegrable 0 t) fun s hs ↦ by
          simpa [abs_of_nonneg hs.1] using hbound s
    refine (intervalIntegral.norm_integral_le_integral_norm ht).trans (hmono.trans_eq ?_)
    rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero n),
      sub_zero, abs_of_nonneg ht, Nat.cast_succ]
  · push Not at ht; rw [intervalIntegral.integral_symm, norm_neg]
    have hmono : (∫ s in t..(0 : ℝ), ‖f s‖) ≤ ∫ s in t..(0 : ℝ), (-s) ^ n * C :=
      intervalIntegral.integral_mono_on ht.le (hf.norm.intervalIntegrable t 0)
        (((continuous_neg.pow n).mul continuous_const).intervalIntegrable t 0) fun s hs ↦ by
          simpa [abs_of_nonpos hs.2] using hbound s
    refine (intervalIntegral.norm_integral_le_integral_norm ht.le).trans (hmono.trans_eq ?_)
    have hsub : (∫ s in t..(0 : ℝ), (-s) ^ n * C) = ∫ u in (0 : ℝ)..(-t), u ^ n * C := by
      simpa using intervalIntegral.integral_comp_neg (fun u : ℝ ↦ u ^ n * C) (a := t) (b := 0)
    rw [hsub, intervalIntegral.integral_mul_const, integral_pow,
      zero_pow (Nat.succ_ne_zero n), sub_zero, abs_of_neg ht, Nat.cast_succ]

private lemma taylorPhiTail_step
    (hdomNil : domSplit [] [] = 0)
    (hsplit : ∀ T w m ms, domSplit (T :: w) (m :: ms) + lowSplit (T :: w) (m :: ms) =
      evalTreePhase ω T + domSplit w ms)
    (r : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {T : DecTree ι} (halt : IsAlternatingTree T) (t : ℝ) :
    taylorPhiTail ω domSplit lowSplit μ r ℓ T t =
      (psiValLin domSplit lowSplit μ r 0 true t (arboOrd ℓ (treeBasis T)) -
        psiValLin domSplit lowSplit μ r 0 false t (arboOrd ℓ (treeBasis T)) +
        ∑ m ∈ Finset.range (r + ℓ + 1),
          evalForestWordPair (oscLin ω μ t) (psiValLin domSplit lowSplit μ r m false t)
            (LinearMap.lTensor (ForestAlg ι) (arboOrd ℓ) (deltaBCK (treeBasis T)))) +
      taylorPhiTail ω domSplit lowSplit μ r (ℓ + 1) T t +
      taylorPhiStepRem ω domSplit lowSplit μ r ℓ T t := by
  set u := LinearMap.lTensor (ForestAlg ι) (arboOrd ℓ) (deltaBCK (treeBasis T))
  have hcont_interm : ∀ m, Continuous fun s : ℝ ↦
      evalForestWordPair (oscLin ω μ s)
        (psiIntermLin (evalTreePhase ω) domSplit lowSplit μ r m s) u := fun m ↦
    continuous_evalForestWordPair (fun F ↦ by simpa using continuous_forestOsc ω μ F)
      (fun w ↦ by simpa [psiInterm_def] using continuous_evalExpPoly _) u
  have hcont_deriv : ∀ m, Continuous fun s : ℝ ↦
      evalForestWordPair (oscLin ω μ s) (derivPsiValLin domSplit lowSplit μ r m s) u := fun m ↦
    continuous_evalForestWordPair (fun F ↦ by simpa using continuous_forestOsc ω μ F)
      (fun w ↦ by simpa [derivPsiValLin] using continuous_evalExpPoly _) u
  have hcont_rem : Continuous fun s : ℝ ↦
      evalForestWordPair (oscLin ω μ s) (psiRemLin domSplit lowSplit μ r s) u :=
    continuous_evalForestWordPair (fun F ↦ by simpa using continuous_forestOsc ω μ F) (fun w ↦ by
      cases w with
      | nil => simp [continuous_const]
      | cons A w' =>
        simpa only [psiRemLin_wordBasis, psiRemWord_cons] using
          continuous_psiRem (evalTreePhase ω) domSplit lowSplit μ hdomNil r A w' (hsplit A w')) u
  have hstep1 : taylorPhiTail ω domSplit lowSplit μ r ℓ T t =
      (∑ m ∈ Finset.range (r + ℓ + 1),
        ∫ s in (0 : ℝ)..t,
          evalForestWordPair (oscLin ω μ s) (derivPsiValLin domSplit lowSplit μ r m s) u) +
      taylorPhiStepRem ω domSplit lowSplit μ r ℓ T t := by
    rw [taylorPhiTail_def, taylorPhiStepRem_def,
      ← integral_finset_sum_cont _ _ (fun m _ ↦ hcont_interm m),
      ← integral_finset_sum_cont _ _ (fun m _ ↦ hcont_deriv m),
      ← intervalIntegral.integral_add
        ((continuous_finset_sum_fun _ _ fun m _ ↦ hcont_deriv m).intervalIntegrable 0 t)
        (hcont_rem.intervalIntegrable 0 t)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [evalForestWordPair_eq_sum, Finsupp.sum, oscLin_forestBasis, psiIntermLin_wordBasis,
      psiRemLin_wordBasis, derivPsiValLin, liftWordLin_wordBasis]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range (r + ℓ + 1)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hlen : q.2.length = ℓ := (lTensor_arboOrd_deltaBCK_support ℓ T hq).1
    cases hq2 : q.2 with
    | nil => rw [hq2] at hlen; simp at hlen; omega
    | cons A w' =>
      rw [hq2, List.length_cons] at hlen
      have hpd := partial_derivative_eq_sub (evalTreePhase ω) domSplit lowSplit μ hdomNil r A w'
        (hsplit A w') s
      have hlast : psiInterm (evalTreePhase ω) domSplit lowSplit μ r (r + w'.length + 1)
          (A :: w') s = 0 :=
        psiInterm_eq_zero_of_length_le domSplit lowSplit μ _ (by dsimp; omega) s
      have hsum_eq : ∑ m ∈ Finset.range (r + ℓ + 1),
          psiInterm (evalTreePhase ω) domSplit lowSplit μ r m (A :: w') s =
          (∑ m ∈ Finset.range (r + ℓ + 1),
            evalExpPoly s (derivExpPoly (psiExpPoly domSplit lowSplit μ r m false (A :: w')))) +
          psiRem domSplit lowSplit μ r A w' s := by
        rw [show r + ℓ = r + w'.length + 1 by omega, Finset.sum_range_succ, hlast, add_zero]
        linear_combination hpd
      simp only [psiRemWord_cons, ← Finset.mul_sum]
      linear_combination (forestWordToFinsupp u q * forestOsc ω μ q.1 s) * hsum_eq
  have hspan : deltaBCK (treeBasis T) ∈ Submodule.span ℂ
      {v | ∃ (F : Forest ι) (y : ForestAlg ι),
        (∀ S ∈ F, S.rootLabel.1 = .t2 ∧ IsAlternatingTree S) ∧ v = forestBasis F ⊗ₜ[ℂ] y} := by
    rw [← spanLeftPred_def]; exact deltaBCK_mem_spanLeftAltH2_tree halt
  have hibp : ∀ m : ℕ,
      (∫ s in (0 : ℝ)..t,
          evalForestWordPair (oscLin ω μ s) (derivPsiValLin domSplit lowSplit μ r m s) u) =
        evalForestWordPair (oscLin ω μ t) (psiValLin domSplit lowSplit μ r m false t) u -
        evalForestWordPair (oscLin ω μ 0) (psiValLin domSplit lowSplit μ r m false 0) u -
        ∫ s in (0 : ℝ)..t,
          evalForestWordPair (derivOscLin ω μ s) (psiValLin domSplit lowSplit μ r m false s) u := by
    intro m
    refine Submodule.span_induction
      (p := fun v _ ↦
        let w := LinearMap.lTensor (ForestAlg ι) (arboOrd ℓ) v
        (∫ s in (0 : ℝ)..t,
            evalForestWordPair (oscLin ω μ s) (derivPsiValLin domSplit lowSplit μ r m s) w) =
          evalForestWordPair (oscLin ω μ t) (psiValLin domSplit lowSplit μ r m false t) w -
          evalForestWordPair (oscLin ω μ 0) (psiValLin domSplit lowSplit μ r m false 0) w -
          ∫ s in (0 : ℝ)..t,
            evalForestWordPair (derivOscLin ω μ s)
              (psiValLin domSplit lowSplit μ r m false s) w)
      ?_ (by simp) ?_ (fun c a _ ha ↦ by
        dsimp only at ha ⊢
        simp only [map_smul, smul_eq_mul, intervalIntegral.integral_const_mul, ha]; ring)
      hspan
    · rintro _ ⟨F, y, hFA, rfl⟩
      dsimp only; rw [LinearMap.lTensor_tmul]
      set z := arboOrd ℓ y
      have hderivZ : ∀ s : ℝ, HasDerivAt (fun s' ↦ psiValLin domSplit lowSplit μ r m false s' z)
          (derivPsiValLin domSplit lowSplit μ r m s z) s := fun s ↦ by
        induction z using wordAlg_induction_linear with
        | h0 => simp [hasDerivAt_const]
        | hadd _ _ hz₁ hz₂ => simpa only [map_add] using hz₁.fun_add hz₂
        | hsmul w₀ c =>
          simp only [map_smul, psiValLin_wordBasis, derivPsiValLin, liftWordLin_wordBasis,
            psiVal_def, smul_eq_mul]
          exact (hasDerivAt_evalExpPoly _ s).const_mul c
      have hcontDZ : Continuous fun s : ℝ ↦ derivPsiValLin domSplit lowSplit μ r m s z := by
        induction z using wordAlg_induction_linear with
        | h0 => simp [continuous_const]
        | hadd _ _ hz₁ hz₂ => simpa only [map_add] using hz₁.fun_add hz₂
        | hsmul w₀ c =>
          simpa only [map_smul, derivPsiValLin, liftWordLin_wordBasis, smul_eq_mul] using
            continuous_const.fun_mul (continuous_evalExpPoly _)
      have hderivF : ∀ s : ℝ, HasDerivAt (fun s' ↦ forestOsc ω μ F s')
          (derivOscLin ω μ s (forestBasis F)) s := fun s ↦ by
        simpa only [derivOscLin, LinearMap.comp_apply] using
          hasDerivAt_forestOsc_eq_deltaBCK ω μ
            ((isForestH2_iff F).mpr fun S hS ↦ (hFA S hS).1) (fun S hS ↦ (hFA S hS).2) s
      simpa only [evalForestWordPair_tmul, oscLin_forestBasis] using
        intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (fun s _ ↦ hderivF s)
          (fun s _ ↦ hderivZ s)
          ((continuous_derivOscLin ω μ (forestBasis F)).intervalIntegrable 0 t)
          (hcontDZ.intervalIntegrable 0 t)
    · intro a b _ _ ha hb
      dsimp only at ha hb ⊢
      have hd : ∀ x, Continuous fun s : ℝ ↦
          evalForestWordPair (oscLin ω μ s) (derivPsiValLin domSplit lowSplit μ r m s)
            (LinearMap.lTensor (ForestAlg ι) (arboOrd ℓ) x) := fun x ↦
        continuous_evalForestWordPair (fun F ↦ by simpa using continuous_forestOsc ω μ F)
          (fun w ↦ by simpa [derivPsiValLin] using continuous_evalExpPoly _) _
      have ho : ∀ x, Continuous fun s : ℝ ↦
          evalForestWordPair (derivOscLin ω μ s) (psiValLin domSplit lowSplit μ r m false s)
            (LinearMap.lTensor (ForestAlg ι) (arboOrd ℓ) x) := fun x ↦
        continuous_evalForestWordPair (fun F ↦ continuous_derivOscLin ω μ (forestBasis F))
          (fun w ↦ by simpa [psiVal_def] using continuous_evalExpPoly _) _
      simp only [map_add]
      rw [intervalIntegral.integral_add ((hd a).intervalIntegrable 0 t)
          ((hd b).intervalIntegrable 0 t),
        intervalIntegral.integral_add ((ho a).intervalIntegrable 0 t)
          ((ho b).intervalIntegrable 0 t), ha, hb]; ring
  have hsum_zero :
      (∑ m ∈ Finset.range (r + ℓ + 1),
        - evalForestWordPair (oscLin ω μ 0) (psiValLin domSplit lowSplit μ r m false 0) u) =
      psiValLin domSplit lowSplit μ r 0 true t (arboOrd ℓ (treeBasis T)) -
        psiValLin domSplit lowSplit μ r 0 false t (arboOrd ℓ (treeBasis T)) := by
    rw [Finset.sum_eq_single 0]
    · have hosc0 : evalForestWordPair (oscLin ω μ 0) (psiValLin domSplit lowSplit μ r 0 false 0) u =
          psiValLin domSplit lowSplit μ r 0 false 0 (arboOrd ℓ (treeBasis T)) := by
        rw [← leftEpsZero_deltaBCK_tree T]
        refine Submodule.span_induction
          (p := fun v _ ↦
            evalForestWordPair (oscLin ω μ 0) (psiValLin domSplit lowSplit μ r 0 false 0)
              (LinearMap.lTensor (ForestAlg ι) (arboOrd ℓ) v) =
            psiValLin domSplit lowSplit μ r 0 false 0 (arboOrd ℓ (leftEpsZero v)))
          ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp only [map_add, ha, hb])
          (fun _ _ _ ha ↦ by simp only [map_smul, ha]) hspan
        rintro _ ⟨F, y, hFA, rfl⟩; classical
        rw [LinearMap.lTensor_tmul, evalForestWordPair_tmul, oscLin_forestBasis, leftEpsZero_tmul,
          map_smul, map_smul, smul_eq_mul]
        congr 1
        by_cases hF0 : F = 0
        · subst hF0; simp
        · rw [epsZero_forestBasis, ite_eq_right hF0]
          obtain ⟨S, hSF⟩ := Multiset.exists_mem_of_ne_zero hF0
          rw [← Multiset.cons_erase hSF, ← Multiset.singleton_add, forestOsc_add,
            forestOsc_singleton, treeOsc_zero_of_t2 ω μ (hFA S hSF).1, zero_mul]
      have hsub : ∀ z : WordAlg ι, - psiValLin domSplit lowSplit μ r 0 false 0 z =
          psiValLin domSplit lowSplit μ r 0 true t z -
            psiValLin domSplit lowSplit μ r 0 false t z := fun z ↦ by
        induction z using wordAlg_induction_linear with
        | h0 => simp
        | hadd _ _ hz₁ hz₂ => simp only [map_add, neg_add, hz₁, hz₂]; ring
        | hsmul w c =>
          simp only [map_smul, psiValLin_wordBasis, smul_eq_mul, psiVal_zero_true_eq_sub]; ring
      rw [hosc0, hsub]
    · intro m _ hm
      rw [evalForestWordPair_eq_sum, Finsupp.sum, Finset.sum_eq_zero fun q _ ↦ by
        rw [psiValLin_wordBasis, psiVal_zero_of_ne_zero domSplit lowSplit μ r hm false q.2,
          mul_zero], neg_zero]
    · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
  have htail_next :
      (∑ m ∈ Finset.range (r + ℓ + 1),
        - ∫ s in (0 : ℝ)..t,
          evalForestWordPair (derivOscLin ω μ s) (psiValLin domSplit lowSplit μ r m false s) u) =
      taylorPhiTail ω domSplit lowSplit μ r (ℓ + 1) T t := by
    have hlast :
        (∫ s in (0 : ℝ)..t,
          evalForestWordPair (oscLin ω μ s)
            (psiIntermLin (evalTreePhase ω) domSplit lowSplit μ r (r + ℓ + 1) s)
            (LinearMap.lTensor (ForestAlg ι) (arboOrd (ℓ + 1)) (deltaBCK (treeBasis T)))) = 0 := by
      have hzero : ∀ s : ℝ,
          evalForestWordPair (oscLin ω μ s)
            (psiIntermLin (evalTreePhase ω) domSplit lowSplit μ r (r + ℓ + 1) s)
            (LinearMap.lTensor (ForestAlg ι) (arboOrd (ℓ + 1))
              (deltaBCK (treeBasis T))) = 0 := fun s ↦ by
        rw [evalForestWordPair_eq_sum, Finsupp.sum]
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hlen := (lTensor_arboOrd_deltaBCK_support (ℓ + 1) T hq).1
        rw [psiIntermLin_wordBasis,
          psiInterm_eq_zero_of_length_le domSplit lowSplit μ _ (by omega) s, mul_zero]
      simp only [hzero, intervalIntegral.integral_zero]
    rw [taylorPhiTail_def]
    conv_rhs => rw [show r + (ℓ + 1) + 1 = (r + ℓ + 1) + 1 by omega, Finset.sum_range_succ,
      hlast, add_zero]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦
      neg_evalForestWordPair_derivOsc_eq_next ω domSplit lowSplit μ r m hℓ s T
  have hrearr :
      (∑ m ∈ Finset.range (r + ℓ + 1),
        ∫ s in (0 : ℝ)..t,
          evalForestWordPair (oscLin ω μ s) (derivPsiValLin domSplit lowSplit μ r m s) u) =
      (∑ m ∈ Finset.range (r + ℓ + 1),
        evalForestWordPair (oscLin ω μ t) (psiValLin domSplit lowSplit μ r m false t) u) +
      (∑ m ∈ Finset.range (r + ℓ + 1),
        - evalForestWordPair (oscLin ω μ 0) (psiValLin domSplit lowSplit μ r m false 0) u) +
      (∑ m ∈ Finset.range (r + ℓ + 1),
        - ∫ s in (0 : ℝ)..t,
          evalForestWordPair (derivOscLin ω μ s)
            (psiValLin domSplit lowSplit μ r m false s) u) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hibp m]; ring
  rw [hstep1, hrearr, hsum_zero, htail_next]; ring

/-- **Proposition `Taylor_phi`** (`arXiv:2511.07838`, Section 5): iterative normal-form expansion
of $(\Pi T)(t)$ for any alternating $\mathfrak{t}_2$-rooted tree $T$ and any level $\ell \ge 1$. -/
theorem taylor_phi
    (hdomNil : domSplit [] [] = 0)
    (hsplit : ∀ T w m ms, domSplit (T :: w) (m :: ms) + lowSplit (T :: w) (m :: ms) =
      evalTreePhase ω T + domSplit w ms)
    (r : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {T : DecTree ι}
    (ht2 : T.rootLabel.1 = .t2) (halt : IsAlternatingTree T) (t : ℝ) :
    treeOsc ω μ T t =
      (∑ p ∈ Finset.Ico 1 ℓ,
        (psiValLin domSplit lowSplit μ r 0 true t (arboOrd p (treeBasis T)) -
          psiValLin domSplit lowSplit μ r 0 false t (arboOrd p (treeBasis T)) +
          ∑ m ∈ Finset.range (r + p + 1),
            evalForestWordPair (oscLin ω μ t) (psiValLin domSplit lowSplit μ r m false t)
              (LinearMap.lTensor (ForestAlg ι) (arboOrd p) (deltaBCK (treeBasis T))))) +
      taylorPhiTail ω domSplit lowSplit μ r ℓ T t +
      ∑ p ∈ Finset.Ico 1 ℓ, taylorPhiStepRem ω domSplit lowSplit μ r p T t := by
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, zero_add, add_zero, taylorPhiTail_def,
      lTensor_arboOrd_one_deltaBCK ht2 halt, evalForestWordPair_tmul, oscLin_forestBasis,
      psiIntermLin_wordBasis]
    rw [Finset.sum_eq_single 0]
    · have hch : ∀ c ∈ T.children, c.rootLabel.1 = .t1 := by
        rw [eq_plantT2 ht2, isAlternatingTree_plantT2] at halt; exact fun c hc ↦ (halt c hc).1
      rw [treeOsc_eq_rootCorolla_integral ω μ ht2 hch, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [psiInterm_singleton, ite_eq_left rfl,
        show (rootCorolla T).rootLabel = T.rootLabel by simp [rootCorolla_def],
        show (rootCorolla T).rootFreq = T.rootFreq by simp [rootCorolla_def]]
      ring
    · intro m _ hm; simp [psiInterm_singleton, hm]
    · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
  | succ k hk ih =>
    rw [ih, taylorPhiTail_step ω domSplit lowSplit μ hdomNil hsplit r hk halt t,
      Finset.sum_Ico_succ_top hk, Finset.sum_Ico_succ_top hk]; ring

/-- Quantitative remainder bound for Proposition `Taylor_phi`:
$\|\mathrm{taylorPhiStepRem}(r, p, T, t)\| \le |t|^{r + |T|_{\mathrm{ord}} + 1} \cdot
\mathrm{taylorPhiStepRemBound}(r, p, T)$. -/
theorem norm_taylorPhiStepRem_le
    (hdomNil : domSplit [] [] = 0)
    (hsplit : ∀ T w m ms, domSplit (T :: w) (m :: ms) + lowSplit (T :: w) (m :: ms) =
      evalTreePhase ω T + domSplit w ms)
    (r p : ℕ) (T : DecTree ι) (t : ℝ) :
    ‖taylorPhiStepRem ω domSplit lowSplit μ r p T t‖ ≤
      |t| ^ (r + treeOrd T + 1) * taylorPhiStepRemBound domSplit lowSplit μ r p T := by
  set u := LinearMap.lTensor (ForestAlg ι) (arboOrd p) (deltaBCK (treeBasis T))
  have hcont : Continuous fun s : ℝ ↦
      evalForestWordPair (oscLin ω μ s) (psiRemLin domSplit lowSplit μ r s) u :=
    continuous_evalForestWordPair (fun F ↦ by simpa using continuous_forestOsc ω μ F) (fun w ↦ by
      cases w with
      | nil => simp [continuous_const]
      | cons A w' =>
        simpa only [psiRemLin_wordBasis, psiRemWord_cons] using
          continuous_psiRem (evalTreePhase ω) domSplit lowSplit μ hdomNil r A w' (hsplit A w')) u
  have hpt : ∀ s : ℝ,
      ‖evalForestWordPair (oscLin ω μ s) (psiRemLin domSplit lowSplit μ r s) u‖ ≤
        |s| ^ (r + treeOrd T) * taylorPhiStepRemBound domSplit lowSplit μ r p T := fun s ↦ by
    refine (norm_evalForestWordPair_le _ _ u).trans ?_
    rw [taylorPhiStepRemBound_def, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    obtain ⟨hlen, _, hord⟩ := lTensor_arboOrd_deltaBCK_support p T hq
    rw [oscLin_forestBasis, psiRemLin_wordBasis]
    calc
      ‖forestWordToFinsupp u q‖ * ‖forestOsc ω μ q.1 s‖ *
          ‖psiRemWord domSplit lowSplit μ r s q.2‖
        ≤ ‖forestWordToFinsupp u q‖ * (|s| ^ forestOrd q.1 * forestDAlpha μ q.1) *
            (|s| ^ (r + q.2.length) * psiRemBoundWord domSplit lowSplit μ r q.2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (norm_forestOsc_le ω μ q.1 s) (norm_nonneg _))
            (norm_psiRemWord_le domSplit lowSplit μ r q.2 s) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (forestDAlpha_nonneg μ q.1)))
      _ = |s| ^ (r + treeOrd T) * (‖forestWordToFinsupp u q‖ * forestDAlpha μ q.1 *
            psiRemBoundWord domSplit lowSplit μ r q.2) := by
          rw [show r + treeOrd T = forestOrd q.1 + (r + q.2.length) by omega, pow_add]; ring
  rw [taylorPhiStepRem_def]
  exact (norm_integral_le_abs_pow_succ_div hcont hpt t).trans
    (mul_le_mul_of_nonneg_right
      (div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos (r + treeOrd T)))
      (taylorPhiStepRemBound_nonneg domSplit lowSplit μ r p T))

/-! ### 2. Corollary `main_corollary` and counterexample to the printed typo -/

/-- **Corollary `main_corollary`** (`arXiv:2511.07838`, Section 5): full arborification expansion
of $(\Pi T)(t)$ using the corrected reduced coproduct
$\tilde{\Delta}_{\mathrm{BCK}} T = \Delta_{\mathrm{BCK}} T - T \otimes \mathbf{1}$. -/
theorem main_corollary
    (hdomNil : domSplit [] [] = 0)
    (hsplit : ∀ T w m ms, domSplit (T :: w) (m :: ms) + lowSplit (T :: w) (m :: ms) =
      evalTreePhase ω T + domSplit w ms)
    (r : ℕ) {T : DecTree ι} (ht2 : T.rootLabel.1 = .t2) (halt : IsAlternatingTree T) (t : ℝ) :
    treeOsc ω μ T t =
      psiValLin domSplit lowSplit μ r 0 true t (arbo (treeBasis T)) -
        psiValLin domSplit lowSplit μ r 0 false t (arbo (treeBasis T)) +
      (∑ m ∈ Finset.range (r + treeOrd T + 1),
        evalForestWordPair (oscLin ω μ t) (psiValLin domSplit lowSplit μ r m false t)
          (LinearMap.lTensor (ForestAlg ι) arbo (reducedDeltaBCK (treeBasis T)))) +
      ∑ p ∈ Finset.Ico 1 (treeOrd T + 1), taylorPhiStepRem ω domSplit lowSplit μ r p T t := by
  have hord_pos : 1 ≤ treeOrd T := by
    have : treeOrd T = 1 + forestOrd T.children := by
      conv_lhs => rw [eq_plantT2 ht2, plantT2_def, treeOrd_plant]; simp
    omega
  have htp := taylor_phi ω domSplit lowSplit μ hdomNil hsplit r (ℓ := treeOrd T + 1)
    (by omega) ht2 halt t
  have htail0 : taylorPhiTail ω domSplit lowSplit μ r (treeOrd T + 1) T t = 0 := by
    rw [taylorPhiTail_def, lTensor_arboOrd_deltaBCK_eq_zero_of_gt (by omega)]; simp
  have hfirst :
      (∑ p ∈ Finset.Ico 1 (treeOrd T + 1),
        (psiValLin domSplit lowSplit μ r 0 true t (arboOrd p (treeBasis T)) -
          psiValLin domSplit lowSplit μ r 0 false t (arboOrd p (treeBasis T)))) =
      psiValLin domSplit lowSplit μ r 0 true t (arbo (treeBasis T)) -
        psiValLin domSplit lowSplit μ r 0 false t (arbo (treeBasis T)) := by
    rw [Finset.sum_eq_single (treeOrd T)]
    · rw [treeBasis_def, arbo_forestBasis, forestOrd_singleton]
    · intro p _ hne
      rw [treeBasis_def, arboOrd_eq_zero_of_ne (by simpa [forestOrd_singleton] using Ne.symm hne)]
      simp
    · intro hnot; exact (hnot (Finset.mem_Ico.mpr ⟨hord_pos, Nat.lt_succ_self _⟩)).elim
  have hsecond :
      (∑ p ∈ Finset.Ico 1 (treeOrd T + 1),
        ∑ m ∈ Finset.range (r + p + 1),
          evalForestWordPair (oscLin ω μ t) (psiValLin domSplit lowSplit μ r m false t)
            (LinearMap.lTensor (ForestAlg ι) (arboOrd p) (deltaBCK (treeBasis T)))) =
      ∑ m ∈ Finset.range (r + treeOrd T + 1),
        evalForestWordPair (oscLin ω μ t) (psiValLin domSplit lowSplit μ r m false t)
          (LinearMap.lTensor (ForestAlg ι) arbo (reducedDeltaBCK (treeBasis T))) := by
    have hext : ∀ p ∈ Finset.Ico 1 (treeOrd T + 1),
        (∑ m ∈ Finset.range (r + p + 1),
          evalForestWordPair (oscLin ω μ t) (psiValLin domSplit lowSplit μ r m false t)
            (LinearMap.lTensor (ForestAlg ι) (arboOrd p) (deltaBCK (treeBasis T)))) =
        ∑ m ∈ Finset.range (r + treeOrd T + 1),
          evalForestWordPair (oscLin ω μ t) (psiValLin domSplit lowSplit μ r m false t)
            (LinearMap.lTensor (ForestAlg ι) (arboOrd p) (deltaBCK (treeBasis T))) := by
      intro p hp
      have hple : p ≤ treeOrd T := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hp).2
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_
      have hgt : r + p < m := by rw [Finset.mem_range] at hm; omega
      rw [evalForestWordPair_eq_sum, Finsupp.sum]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hlen := (lTensor_arboOrd_deltaBCK_support p T hq).1
      rw [psiValLin_wordBasis, psiVal_eq_zero_of_gt domSplit lowSplit μ false (by omega), mul_zero]
    have hIco : Finset.Ico 1 (treeOrd T + 1) = Finset.Icc 1 (treeOrd T) := by ext x; simp
    rw [Finset.sum_congr rfl hext, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← map_sum, hIco, sum_lTensor_arboOrd_deltaBCK ht2]
  rw [htp, htail0, add_zero, Finset.sum_add_distrib, hfirst, hsecond]

end TaylorPhiSection

/-- Genuine-carrier counterexample showing that the printed reduced coproduct
$\tilde{\Delta}_{\mathrm{BCK}}^{\mathrm{printed}} T = \Delta_{\mathrm{BCK}} T -
\mathbf{1} \otimes T$
in Corollary `main_corollary` (`arXiv:2511.07838`, Section 5) violates both the arborification sum
identity and Corollary `main_corollary` on the cubic NLS corolla
$T = \mathrm{nlsCorolla}(k_1, k_2, k_3)$ at $n = 2$, $r = 0$, $t = 0$,
$(k_1, k_2, k_3) = (1, 0, 0)$. -/
theorem main_corollary_printed_reducedDelta_counterexample :
    let T : DecTree (Fin 3) := nlsCorolla (symVar 0) (symVar 1) (symVar 2)
    let P := dispBasePoly (nlsDispersion 1)
    let κ : Fin 3 → Fin 1 → ℤ := ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0]
    let ω : EdgeLabel → SymFreq (Fin 3) → ℝ := fun o k ↦ evalFreqPoly κ (edgePoly P o k)
    let domSplit := adaptiveDomEval 2 0 0 P κ
    let lowSplit := adaptiveLowEval 2 0 0 P κ
    let μ : EdgeParity → SymFreq (Fin 3) → ℂ := fun _ _ ↦ 1
    let printedReduced : ForestAlg (Fin 3) ⊗[ℂ] ForestAlg (Fin 3) :=
      deltaBCK (treeBasis T) - (1 : ForestAlg (Fin 3)) ⊗ₜ[ℂ] treeBasis T
    (∑ p ∈ Finset.Icc 1 (treeOrd T),
        LinearMap.lTensor (ForestAlg (Fin 3)) (arboOrd p) (deltaBCK (treeBasis T)) ≠
      LinearMap.lTensor (ForestAlg (Fin 3)) arbo printedReduced) ∧
    (treeOsc ω μ T 0 ≠
      psiValLin domSplit lowSplit μ 0 0 true 0 (arbo (treeBasis T)) -
        psiValLin domSplit lowSplit μ 0 0 false 0 (arbo (treeBasis T)) +
      (∑ m ∈ Finset.range (0 + treeOrd T + 1),
        evalForestWordPair (oscLin ω μ 0) (psiValLin domSplit lowSplit μ 0 m false 0)
          (LinearMap.lTensor (ForestAlg (Fin 3)) arbo printedReduced)) +
      ∑ p ∈ Finset.Ico 1 (treeOrd T + 1), taylorPhiStepRem ω domSplit lowSplit μ 0 p T 0) := by
  classical
  intro T P κ ω domSplit lowSplit μ printedReduced
  have hT_let : IsLetter T := isLetter_nlsCorolla (symVar 0) (symVar 1) (symVar 2)
  have ht2 : T.rootLabel.1 = .t2 := ((isLetter_iff T).mp hT_let).1
  have harbo_print : LinearMap.lTensor (ForestAlg (Fin 3)) arbo printedReduced =
      treeBasis T ⊗ₜ[ℂ] emptyWord := by
    rw [show printedReduced = treeBasis T ⊗ₜ[ℂ] (1 : ForestAlg (Fin 3)) by
        simp only [printedReduced, T, deltaBCK_nlsCorolla]; abel,
      LinearMap.lTensor_tmul, arbo_one]
  constructor
  · intro heq
    rw [sum_lTensor_arboOrd_deltaBCK ht2, reducedDeltaBCK_apply, harbo_print,
      show deltaBCK (treeBasis T) - treeBasis T ⊗ₜ[ℂ] (1 : ForestAlg (Fin 3)) =
        (1 : ForestAlg (Fin 3)) ⊗ₜ[ℂ] treeBasis T by simp only [T, deltaBCK_nlsCorolla]; abel,
      LinearMap.lTensor_tmul, arbo_of_isLetter hT_let] at heq
    have hv := congrArg (evalForestWordPair epsZero (liftWordLin fun w : Word (Fin 3) ↦
      if w = [T] then (1 : ℂ) else 0)) heq
    simp [emptyWord_def] at hv
  · have hdom2 : domSplit [T] [0] = 2 := by
      have hph : treePhase P T = nlsCorollaPhase 1 := by
        rw [treePhase_nlsCorolla, nlsCorollaPhase_def]
      have hnot : ¬ adaptSplitCond 2 (0 : ℤ) 0 (treePhase P) [T] [0] := by
        rw [adaptSplitCond_singleton_iff, hph, freqDeg_nlsCorollaPhase (by norm_num : 0 < 1)]
        norm_num
      dsimp only [domSplit]
      rw [adaptiveDomEval_def, adaptWordDom_cons, ite_eq_right hnot, List.tail_cons,
        adaptWordDom_nil, add_zero, hph, projDom_nlsCorollaPhase (by norm_num : 0 < 1),
        ← nlsCorollaDomPhase_def, evalFreqPoly_nlsCorollaDomPhase, nlsDomPhase_def]
      simp [freqVecPow_def]
    have hdom_ne : domSplit [T] [0] ≠ 0 := by rw [hdom2]; norm_num
    have hpsi0 : psiVal domSplit lowSplit μ 0 0 false [T] 0 = -((1 : ℂ) / 2) := by
      have htot := congrArg (evalExpPoly 0) (sum_psiExpPoly_eq_stateTotal domSplit lowSplit μ
        (r := 0) (M := 1) (w := [T]) (by simp) (List.cons_ne_nil _ _))
      rw [map_sum, Finset.sum_range_succ, Finset.sum_range_one, ← psiVal_def, ← psiVal_def,
        psiVal_zero_of_ne_zero domSplit lowSplit μ 0 one_ne_zero false [T], add_zero,
        psiState_cons, psiState_nil, Finsupp.sum_single_index (by simp),
        psiStepBasis_of_le domSplit lowSplit μ
          (by simp : 0 ≤ 0 + ([] : Word (Fin 3)).length)] at htot
      simp only [List.length_nil, add_zero, zero_add, Nat.sub_zero, Finset.range_one,
        Finset.sum_singleton, ite_eq_right hdom_ne,
        psiStepFactor_of_dom_ne_zero _ _ _ hdom_ne] at htot
      simp only [hdom2, psiStateTotalExpPoly_single, map_smul, evalExpPoly_expBasis, pow_zero,
        Nat.factorial_zero, Nat.cast_zero, Nat.cast_one, Int.toNat_zero, Nat.choose_self, div_one,
        mul_one, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, smul_eq_mul,
        Complex.ofReal_ofNat, pow_one, zero_add] at htot
      have hI : Complex.I ^ ((0 : ℤ) - 1) = -Complex.I := by
        rw [show (0 : ℤ) - 1 = -1 by omega, zpow_neg_one, Complex.inv_I]
      rw [htot, hI]
      simp only [μ, mul_one]
      have hI2 : Complex.I * -Complex.I = 1 := by simp [mul_neg, Complex.I_mul_I]
      rw [show -1 * (Complex.I * -Complex.I * (1 / (2 : ℂ))) = -(1 / 2) by rw [hI2]; ring]
    have hprint_sum :
        (∑ m ∈ Finset.range (0 + treeOrd T + 1),
          evalForestWordPair (oscLin ω μ 0) (psiValLin domSplit lowSplit μ 0 m false 0)
            (LinearMap.lTensor (ForestAlg (Fin 3)) arbo printedReduced)) = 0 := by
      rw [harbo_print]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [emptyWord_def]
    have hrem0 :
        (∑ p ∈ Finset.Ico 1 (treeOrd T + 1), taylorPhiStepRem ω domSplit lowSplit μ 0 p T 0) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by rw [taylorPhiStepRem_def, intervalIntegral.integral_same]
    rw [treeOsc_zero_of_t2 ω μ ht2, arbo_of_isLetter hT_let, psiValLin_wordBasis,
      psiValLin_wordBasis, psiVal_zero_true_at_zero, hpsi0, hprint_sum, hrem0]
    norm_num

end Papers.arxiv_2511_07838
