module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rolando Rubilar-Torrealba, Lisandro Fermin, and Soledad Torres, "Modeling Maximum drawdown Records
with Piecewise Deterministic Markov Processe in Capital Markets", arXiv:2503.23221 (v1),
https://arxiv.org/abs/2503.23221. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2503_23221.PDMPProcess

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# PDMP Markov Symmetries, First-Jump Disintegration & Non-Explosion (`arXiv:2503.23221`, §2.2)

Formalizes the Markov chain pushforward and shift symmetries, measure-theoretic Lemma 1
(`pdmpPathLaw_map_affineState`), strong Markov first-jump disintegration
(`integral_pdmpPathLaw_firstJump`), and almost-sure non-explosion `T_n → ∞`
(`pdmpJumpTime_tendsto_atTop_ae`) from Section 2.2 of Rolando Rubilar-Torrealba, Lisandro Fermin,
and Soledad Torres, *Modeling Maximum drawdown Records with Piecewise Deterministic Markov Processe
in Capital Markets* (`arXiv:2503.23221v1`).

## Main declarations

- **Markov chain pushforward and shift laws**: `markovChainLaw_map_pi_comp`,
  `markovChainLaw_map_shift`.
- **Measure-theoretic Lemma 1**: `affineStateMap`, `pdmpPathLaw_map_affineState`.
- **First-jump strong Markov disintegration & non-explosion**: `timeShiftState`,
  `dropInitFrac`, `rezeroTail`, `integral_pdmpPathLaw_firstJump`,
  `pdmpJumpTime_tendsto_atTop_ae`.

## Source correspondence

- Section 2.2 (`Definition of record process`) and Lemma 1: affine
  pushforward identity `R_t = R_0 + (1 - R_0) R_t^0` under `pdmpPathLaw`, strong Markov
  regeneration at the first jump time `T_1`, and non-explosion `T_N → ∞` almost surely.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2503_23221

section MarkovSymmetriesAndNonExplosion

private lemma compProd_map_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ]
    {f : β → γ} (hf : Measurable f) :
    (μ ⊗ₘ κ).map (Prod.map id f) = μ ⊗ₘ (κ.map f) := by
  ext s hs
  rw [Measure.map_apply (measurable_id.prodMap hf) hs,
    Measure.compProd_apply (hs.preimage (measurable_id.prodMap hf)), Measure.compProd_apply hs]
  refine lintegral_congr_ae (ae_of_all _ fun a ↦ ?_)
  dsimp only
  rw [Kernel.map_apply' _ hf a (measurable_prodMk_left hs)]
  rfl

/-- Pushforward of a homogeneous Markov chain law under a kernel-commuting state map `f : α → β`. -/
theorem markovChainLaw_map_pi_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν₀ : Measure α) [IsFiniteMeasure ν₀]
    (κ : Kernel α α) [IsMarkovKernel κ]
    (κ' : Kernel β β) [IsMarkovKernel κ']
    {f : α → β} (hf : Measurable f)
    (hcomm : ∀ x, (κ x).map f = κ' (f x)) :
    (TauCeti.Probability.markovChainLaw ν₀ κ).map (fun ω n ↦ f (ω n)) =
      TauCeti.Probability.markovChainLaw (ν₀.map f) κ' := by
  have hpi : Measurable (fun (ω : ℕ → α) (n : ℕ) ↦ f (ω n)) :=
    measurable_pi_iff.2 fun n ↦ hf.comp (measurable_pi_apply n)
  refine Measure.eq_markovChainLaw (ν₀.map f) κ' ?_ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hpi]
    have hcomp0 : ((fun (η : ℕ → β) ↦ η 0) ∘ (fun ω n ↦ f (ω n))) =
        f ∘ (fun ω : ℕ → α ↦ ω 0) := rfl
    rw [hcomp0, ← Measure.map_map hf (measurable_pi_apply 0),
      TauCeti.Probability.markovChainLaw_map_eval_zero]
  · intro n
    let fpre : (Fin (n + 1) → α) → (Fin (n + 1) → β) := fun w i ↦ f (w i)
    have hfpre : Measurable fpre := measurable_pi_iff.2 fun i ↦ hf.comp (measurable_pi_apply i)
    have hcomp_lhs :
        ((fun (η : ℕ → β) ↦ ((fun i : Fin (n + 1) ↦ η i.1), η (n + 1))) ∘
          (fun (ω : ℕ → α) (k : ℕ) ↦ f (ω k))) =
        (Prod.map fpre f) ∘ (fun ω : ℕ → α ↦ ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1))) := rfl
    have hcomp_base :
        ((fun (η : ℕ → β) (i : Fin (n + 1)) ↦ η i.1) ∘ (fun (ω : ℕ → α) (k : ℕ) ↦ f (ω k))) =
        fpre ∘ (fun (ω : ℕ → α) (i : Fin (n + 1)) ↦ ω i.1) := rfl
    have hker :
        (κ.comap (fun w : Fin (n + 1) → α ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n))).map f =
        (κ'.comap (fun u : Fin (n + 1) → β ↦ u (Fin.last n))
          (measurable_pi_apply (Fin.last n))).comap fpre hfpre := by
      ext w s hs
      rw [Kernel.map_apply' _ hf _ hs, Kernel.comap_apply, Kernel.comap_apply, Kernel.comap_apply,
        ← Measure.map_apply hf hs, hcomm (w (Fin.last n))]
    have hstep_base := TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd ν₀ κ n
    have hmapped := congrArg (Measure.map (Prod.map fpre f)) hstep_base
    rw [Measure.map_map (hfpre.prodMap hf) (by fun_prop), ← hcomp_lhs,
      ← Measure.map_map (by fun_prop) hpi] at hmapped
    have hprod_split : (Prod.map fpre f :
        (Fin (n + 1) → α) × α → (Fin (n + 1) → β) × β) = Prod.map fpre id ∘ Prod.map id f := rfl
    rw [hprod_split, ← Measure.map_map (hfpre.prodMap measurable_id) (measurable_id.prodMap hf),
      compProd_map_right _ _ hf, hker, Measure.map_prodMap_compProd_comap _ _ hfpre,
      Measure.map_map hfpre (by fun_prop), ← hcomp_base,
      ← Measure.map_map (by fun_prop) hpi] at hmapped
    exact hmapped

/-- Shifting a homogeneous Markov chain `ω ↦ (fun n ↦ ω (n + 1))` yields the Markov chain with
initial law `κ ∘ₘ ν₀`. -/
theorem markovChainLaw_map_shift {α : Type*} [MeasurableSpace α]
    (ν₀ : Measure α) [IsFiniteMeasure ν₀] (κ : Kernel α α) [IsMarkovKernel κ] :
    (TauCeti.Probability.markovChainLaw ν₀ κ).map (fun ω n ↦ ω (n + 1)) =
      TauCeti.Probability.markovChainLaw (κ ∘ₘ ν₀) κ := by
  have hshift : Measurable (fun (ω : ℕ → α) (n : ℕ) ↦ ω (n + 1)) :=
    measurable_pi_iff.2 fun n ↦ measurable_pi_apply (n + 1)
  refine Measure.eq_markovChainLaw (κ ∘ₘ ν₀) κ ?_ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hshift]
    have hcomp0 : ((fun (η : ℕ → α) ↦ η 0) ∘ (fun ω n ↦ ω (n + 1))) =
        fun ω : ℕ → α ↦ ω 1 := rfl
    rw [hcomp0, TauCeti.Probability.markovChainLaw_map_eval_succ,
      TauCeti.Probability.markovChainLaw_map_eval_zero]
  · intro n
    let dropZero : (Fin (n + 2) → α) → (Fin (n + 1) → α) := fun w i ↦ w i.succ
    have hdrop : Measurable dropZero :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.succ
    have hcomp_lhs :
        ((fun (η : ℕ → α) ↦ ((fun i : Fin (n + 1) ↦ η i.1), η (n + 1))) ∘
          (fun ω k ↦ ω (k + 1))) =
        (Prod.map dropZero id) ∘
          (fun ω : ℕ → α ↦ ((fun i : Fin (n + 2) ↦ ω i.1), ω (n + 2))) := rfl
    have hcomp_base :
        ((fun (η : ℕ → α) (i : Fin (n + 1)) ↦ η i.1) ∘ (fun ω k ↦ ω (k + 1))) =
        dropZero ∘ (fun (ω : ℕ → α) (i : Fin (n + 2)) ↦ ω i.1) := by
      funext ω i
      simp [dropZero]
    have hker :
        κ.comap (fun w : Fin (n + 2) → α ↦ w (Fin.last (n + 1)))
          (measurable_pi_apply (Fin.last (n + 1))) =
        (κ.comap (fun u : Fin (n + 1) → α ↦ u (Fin.last n))
          (measurable_pi_apply (Fin.last n))).comap dropZero hdrop := by
      ext w s hs
      simp [dropZero, Kernel.comap_apply, Fin.succ_last]
    have hstep_base := TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd ν₀ κ (n + 1)
    have hmapped := congrArg (Measure.map (Prod.map dropZero id)) hstep_base
    rw [Measure.map_map (by fun_prop) (by fun_prop), ← hcomp_lhs,
      ← Measure.map_map (by fun_prop) hshift] at hmapped
    rw [hker, Measure.map_prodMap_compProd_comap _ _ hdrop,
      Measure.map_map hdrop (by fun_prop), ← hcomp_base,
      ← Measure.map_map (by fun_prop) hshift] at hmapped
    exact hmapped

/-- Affine state map `φ_r(r₀, ν, t, ρ) = (r + (1 - r) * r₀, ν, t, ρ)` transporting the zero-initial
PDMP to initial record `r` (Lemma 1). -/
@[expose] def affineStateMap {K : Type*} (r : ℝ) (x : PDMPStepState K) : PDMPStepState K :=
  (r + (1 - r) * x.1, x.2.1, x.2.2.1, x.2.2.2)

@[simp]
theorem affineStateMap_apply {K : Type*} (r r₀ : ℝ) (ν : K) (t ρ : ℝ) :
    affineStateMap r (r₀, ν, t, ρ) = (r + (1 - r) * r₀, ν, t, ρ) := rfl

lemma measurable_affineStateMap {K : Type*} [MeasurableSpace K] (r : ℝ) :
    Measurable (fun x : PDMPStepState K ↦ affineStateMap r x) := by
  simp only [affineStateMap]
  fun_prop

/-- **Measure-theoretic Lemma 1**: pushing forward `pdmpPathLaw ... 0 ν` under
`affineStateMap r` produces `pdmpPathLaw ... r ν`. -/
theorem pdmpPathLaw_map_affineState {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (r : ℝ) (ν : K) :
    (pdmpPathLaw lam hlam Q hQ G hG 0 ν).map (fun ω n ↦ affineStateMap r (ω n)) =
      pdmpPathLaw lam hlam Q hQ G hG r ν := by
  have : IsMarkovKernel (pdmpStepKernel lam Q G) := isMarkovKernel_pdmpStepKernel hlam hQ hG
  rw [pdmpPathLaw_def, pdmpPathLaw_def]
  have hcomm : ∀ x : PDMPStepState K,
      (pdmpStepKernel lam Q G x).map (affineStateMap r) =
        pdmpStepKernel lam Q G (affineStateMap r x) := by
    rintro ⟨r₀, ν₀, t₀, ρ₀⟩
    have hnext : Measurable (pdmpNextState (r₀, ν₀, t₀, ρ₀)) :=
      measurable_pdmpNextState.comp (measurable_const.prodMk measurable_id)
    rw [pdmpStepKernel_apply hlam hQ hG (r₀, ν₀, t₀, ρ₀),
      pdmpStepKernel_apply hlam hQ hG (affineStateMap r (r₀, ν₀, t₀, ρ₀)),
      Measure.map_map (measurable_affineStateMap r) hnext]
    congr 1
    funext ⟨s, j, ρ⟩
    simp only [Function.comp_apply, pdmpNextState_apply, affineStateMap_apply, recordUpdate_def]
    refine Prod.ext ?_ rfl
    ring
  have hmap := markovChainLaw_map_pi_comp (Measure.dirac ((0 : ℝ), ν, (0 : ℝ), (0 : ℝ)))
    (pdmpStepKernel lam Q G) (pdmpStepKernel lam Q G) (measurable_affineStateMap r) hcomm
  have hdirac : (Measure.dirac ((0 : ℝ), ν, (0 : ℝ), (0 : ℝ))).map (affineStateMap r) =
      Measure.dirac (r, ν, 0, 0) := by
    rw [Measure.map_dirac' (measurable_affineStateMap r)]
    simp
  simpa [hdirac] using hmap

/-- Time-shift map `ψ_δ(r, ν, t, ρ) = (r, ν, t + δ, ρ)`. -/
@[expose] def timeShiftState {K : Type*} (δ : ℝ) (x : PDMPStepState K) : PDMPStepState K :=
  (x.1, x.2.1, x.2.2.1 + δ, x.2.2.2)

/-- Definitional unfolding of `timeShiftState`. -/
theorem timeShiftState_def {K : Type*} (δ : ℝ) (x : PDMPStepState K) :
    timeShiftState δ x = (x.1, x.2.1, x.2.2.1 + δ, x.2.2.2) := rfl

@[simp]
theorem timeShiftState_apply {K : Type*} (δ r : ℝ) (ν : K) (t ρ : ℝ) :
    timeShiftState δ (r, ν, t, ρ) = (r, ν, t + δ, ρ) := rfl

lemma measurable_timeShiftState {K : Type*} [MeasurableSpace K] (δ : ℝ) :
    Measurable (fun x : PDMPStepState K ↦ timeShiftState δ x) := by
  simp only [timeShiftState]
  fun_prop

/-- Resetting the initial step's jump fraction coordinate `ρ₀ ↦ 0` along a trajectory. -/
@[expose] def dropInitFrac {K : Type*} (η : ℕ → PDMPStepState K) : ℕ → PDMPStepState K
  | 0 => ((η 0).1, (η 0).2.1, (η 0).2.2.1, 0)
  | n + 1 => η (n + 1)

@[simp]
theorem dropInitFrac_zero {K : Type*} (η : ℕ → PDMPStepState K) :
    dropInitFrac η 0 = ((η 0).1, (η 0).2.1, (η 0).2.2.1, 0) := rfl

@[simp]
theorem dropInitFrac_succ {K : Type*} (η : ℕ → PDMPStepState K) (n : ℕ) :
    dropInitFrac η (n + 1) = η (n + 1) := rfl

lemma measurable_dropInitFrac {K : Type*} [MeasurableSpace K] :
    Measurable (fun η : ℕ → PDMPStepState K ↦ dropInitFrac η) := by
  refine measurable_pi_iff.2 fun n ↦ ?_
  cases n with
  | zero =>
    simp only [dropInitFrac_zero]
    fun_prop
  | succ m =>
    simp only [dropInitFrac_succ]
    exact measurable_pi_apply (m + 1)

private lemma pdmpStepKernel_eq_of_frac {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (r : ℝ) (ν : K) (t ρ₁ ρ₂ : ℝ) :
    pdmpStepKernel lam Q G (r, ν, t, ρ₁) = pdmpStepKernel lam Q G (r, ν, t, ρ₂) := by
  rw [pdmpStepKernel_apply hlam hQ hG, pdmpStepKernel_apply hlam hQ hG]
  rfl

private lemma markovChainLaw_rezero_eq {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (r₁ : ℝ) (j₁ : K) (t₁ ρ₁ : ℝ) :
    (@TauCeti.Probability.markovChainLaw (PDMPStepState K) _
      (Measure.dirac (r₁, j₁, t₁, ρ₁)) (pdmpStepKernel lam Q G)
      (isMarkovKernel_pdmpStepKernel hlam hQ hG)).map
        (fun η ↦ dropInitFrac (fun n ↦ timeShiftState (-t₁) (η n))) =
      pdmpPathLaw lam hlam Q hQ G hG r₁ j₁ := by
  have : IsMarkovKernel (pdmpStepKernel lam Q G) := isMarkovKernel_pdmpStepKernel hlam hQ hG
  let κ := pdmpStepKernel lam Q G
  let μ₀ := @TauCeti.Probability.markovChainLaw (PDMPStepState K) _
    (Measure.dirac (r₁, j₁, t₁, ρ₁)) κ _
  have hshift_comm : ∀ x : PDMPStepState K,
      (κ x).map (timeShiftState (-t₁)) = κ (timeShiftState (-t₁) x) := by
    rintro ⟨rx, νx, tx, ρx⟩
    have hnext : Measurable (pdmpNextState (rx, νx, tx, ρx)) :=
      measurable_pdmpNextState.comp (measurable_const.prodMk measurable_id)
    rw [pdmpStepKernel_apply hlam hQ hG (rx, νx, tx, ρx),
      pdmpStepKernel_apply hlam hQ hG (timeShiftState (-t₁) (rx, νx, tx, ρx)),
      Measure.map_map (measurable_timeShiftState (-t₁)) hnext]
    congr 1
    funext ⟨s, j, ρ⟩
    simp only [Function.comp_apply, pdmpNextState_apply, timeShiftState_apply, recordUpdate_def]
    ext <;> ring
  have hshift_meas :
      Measurable (fun (η : ℕ → PDMPStepState K) (n : ℕ) ↦ timeShiftState (-t₁) (η n)) :=
    measurable_pi_iff.2 fun n ↦ (measurable_timeShiftState (-t₁)).comp (measurable_pi_apply n)
  have h1 : μ₀.map (fun η n ↦ timeShiftState (-t₁) (η n)) =
      TauCeti.Probability.markovChainLaw (Measure.dirac (r₁, j₁, 0, ρ₁)) κ := by
    have hm := markovChainLaw_map_pi_comp (Measure.dirac (r₁, j₁, t₁, ρ₁)) κ κ
      (measurable_timeShiftState (-t₁)) hshift_comm
    have hd : (Measure.dirac (r₁, j₁, t₁, ρ₁)).map (timeShiftState (-t₁)) =
        Measure.dirac (r₁, j₁, 0, ρ₁) := by
      rw [Measure.map_dirac' (measurable_timeShiftState (-t₁))]
      simp
    simpa [μ₀, hd] using hm
  have hcomp_rezero :
      (fun η : ℕ → PDMPStepState K ↦ dropInitFrac (fun n ↦ timeShiftState (-t₁) (η n))) =
        dropInitFrac ∘ (fun η n ↦ timeShiftState (-t₁) (η n)) := rfl
  rw [hcomp_rezero, ← Measure.map_map measurable_dropInitFrac hshift_meas, h1, pdmpPathLaw_def]
  let μ₁ := TauCeti.Probability.markovChainLaw (Measure.dirac (r₁, j₁, 0, ρ₁)) κ
  have : IsProbabilityMeasure μ₁ := inferInstance
  refine Measure.eq_markovChainLaw (Measure.dirac (r₁, j₁, 0, 0)) κ ?_ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) measurable_dropInitFrac]
    let zeroLast : PDMPStepState K → PDMPStepState K := fun x ↦ (x.1, x.2.1, x.2.2.1, 0)
    have hzeroLast : Measurable zeroLast := by fun_prop
    have hcomp0 : ((fun η : ℕ → PDMPStepState K ↦ η 0) ∘ dropInitFrac) =
        zeroLast ∘ (fun η ↦ η 0) := rfl
    rw [hcomp0, ← Measure.map_map hzeroLast (measurable_pi_apply 0),
      TauCeti.Probability.markovChainLaw_map_eval_zero, Measure.map_dirac' hzeroLast]
  · intro n
    have hae0 : ∀ᵐ η ∂μ₁, η 0 = (r₁, j₁, 0, ρ₁) :=
      TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ (r₁, j₁, 0, ρ₁)
    cases n with
    | zero =>
      have hpair :
          ((fun x : ℕ → PDMPStepState K ↦ ((fun i : Fin 1 ↦ x i.1), x (0 + 1))) ∘
            dropInitFrac) =ᵐ[μ₁]
          (fun x : PDMPStepState K ↦ ((fun _ : Fin 1 ↦ (r₁, j₁, (0 : ℝ), (0 : ℝ))), x)) ∘
            (fun η ↦ η 1) := by
        refine hae0.mono fun η hη ↦ ?_
        refine Prod.ext (funext fun i ↦ ?_) rfl
        simp [Fin.fin_one_eq_zero i, hη]
      have hmarg1 : μ₁.map (fun η ↦ η 1) = κ (r₁, j₁, 0, ρ₁) := by
        rw [TauCeti.Probability.markovChainLaw_map_eval_succ,
          TauCeti.Probability.markovChainLaw_map_eval_zero,
          Measure.dirac_bind (Kernel.measurable _)]
      have hpre0 : (μ₁.map dropInitFrac).map (fun η (i : Fin 1) ↦ η i.1) =
          Measure.dirac (fun _ : Fin 1 ↦ (r₁, j₁, (0 : ℝ), (0 : ℝ))) := by
        rw [Measure.map_map (by fun_prop) measurable_dropInitFrac]
        have hfix : (fun η (i : Fin 1) ↦ dropInitFrac η i.1) =ᵐ[μ₁]
            fun _ (_ : Fin 1) ↦ (r₁, j₁, (0 : ℝ), (0 : ℝ)) := by
          refine hae0.mono fun η hη ↦ ?_
          funext i
          simp [Fin.fin_one_eq_zero i, hη]
        exact (Measure.map_congr hfix).trans (by simp [Measure.map_const])
      change Measure.map (fun x : ℕ → PDMPStepState K ↦ ((fun i : Fin 1 ↦ x i.1), x (0 + 1)))
          (Measure.map dropInitFrac μ₁) =
        (Measure.map (fun x : ℕ → PDMPStepState K ↦ fun i : Fin 1 ↦ x i.1)
          (Measure.map dropInitFrac μ₁)) ⊗ₘ _
      have hpair_fn : Measurable
          (fun x : PDMPStepState K ↦ ((fun _ : Fin 1 ↦ (r₁, j₁, (0 : ℝ), (0 : ℝ))), x)) := by
        fun_prop
      rw [Measure.map_map (by fun_prop) measurable_dropInitFrac, Measure.map_congr hpair,
        ← Measure.map_map hpair_fn (measurable_pi_apply 1), hmarg1, hpre0]
      ext s hs
      rw [Measure.map_apply (by fun_prop) hs, Measure.dirac_compProd_apply hs]
      change κ (r₁, j₁, 0, ρ₁) _ = (κ.comap _ _) _ _
      rw [Kernel.comap_apply, pdmpStepKernel_eq_of_frac lam hlam Q hQ G hG r₁ j₁ 0 ρ₁ 0]
    | succ m =>
      let dropFin : (Fin (m + 2) → PDMPStepState K) → (Fin (m + 2) → PDMPStepState K) :=
        fun w i ↦ if i.1 = 0 then ((w i).1, (w i).2.1, (w i).2.2.1, 0) else w i
      have hdropFin : Measurable dropFin :=
        measurable_pi_iff.2 fun i ↦ by
          by_cases hi : i.1 = 0 <;> simp only [dropFin, hi, ↓reduceIte] <;> fun_prop
      have hcomp_lhs :
          ((fun (η : ℕ → PDMPStepState K) ↦ ((fun i : Fin (m + 2) ↦ η i.1), η (m + 2))) ∘
            dropInitFrac) =
          (Prod.map dropFin id) ∘
            (fun η : ℕ → PDMPStepState K ↦ ((fun i : Fin (m + 2) ↦ η i.1), η (m + 2))) := by
        funext η
        refine Prod.ext (funext fun i ↦ ?_) rfl
        rcases Nat.eq_zero_or_pos i.1 with hi | hi
        · simp only [Function.comp_apply, Prod.map_apply, dropFin, hi, ↓reduceIte]
          have hi0 : i = 0 := Fin.ext hi
          subst hi0
          rfl
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
          have hk' : (dropInitFrac η) i.1 = η i.1 := by rw [hk]; rfl
          simp only [Function.comp_apply, Prod.map_apply, dropFin, hi.ne', ↓reduceIte, hk']
      have hcomp_base :
          ((fun (η : ℕ → PDMPStepState K) (i : Fin (m + 2)) ↦ η i.1) ∘ dropInitFrac) =
          dropFin ∘ (fun (η : ℕ → PDMPStepState K) (i : Fin (m + 2)) ↦ η i.1) := by
        funext η i
        rcases Nat.eq_zero_or_pos i.1 with hi | hi
        · simp only [Function.comp_apply, dropFin, hi, ↓reduceIte]
          have hi0 : i = 0 := Fin.ext hi
          subst hi0
          rfl
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
          have hk' : (dropInitFrac η) i.1 = η i.1 := by rw [hk]; rfl
          simp only [Function.comp_apply, dropFin, hi.ne', ↓reduceIte, hk']
      have hker :
          κ.comap (fun w : Fin (m + 2) → PDMPStepState K ↦ w (Fin.last (m + 1)))
            (measurable_pi_apply (Fin.last (m + 1))) =
          (κ.comap (fun u : Fin (m + 2) → PDMPStepState K ↦ u (Fin.last (m + 1)))
            (measurable_pi_apply (Fin.last (m + 1)))).comap dropFin hdropFin := by
        ext w s hs
        rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.comap_apply]
        simp [dropFin]
      have hstep_base := TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd
        (Measure.dirac (r₁, j₁, 0, ρ₁)) κ (m + 1)
      have hmapped := congrArg (Measure.map (Prod.map dropFin id)) hstep_base
      rw [Measure.map_map (by fun_prop) (by fun_prop), ← hcomp_lhs,
        ← Measure.map_map (by fun_prop) measurable_dropInitFrac] at hmapped
      rw [hker, Measure.map_prodMap_compProd_comap _ _ hdropFin,
        Measure.map_map hdropFin (by fun_prop), ← hcomp_base,
        ← Measure.map_map (by fun_prop) measurable_dropInitFrac] at hmapped
      exact hmapped

/-- Re-zeroed shifted trajectory `(R_{n+1}, J_{n+1}, T_{n+1} - T_1, \rho_{n+1})_{n \ge 0}`
with initial jump fraction reset to `0`. -/
@[expose] def rezeroTail {K : Type*} (ω : ℕ → PDMPStepState K) : ℕ → PDMPStepState K :=
  dropInitFrac (fun n ↦ timeShiftState (-pdmpJumpTime ω 1) (ω (n + 1)))

/-- Definitional unfolding of `rezeroTail`. -/
theorem rezeroTail_def {K : Type*} (ω : ℕ → PDMPStepState K) :
    rezeroTail ω = dropInitFrac (fun n ↦ timeShiftState (-pdmpJumpTime ω 1) (ω (n + 1))) := rfl

lemma measurable_rezeroTail {K : Type*} [MeasurableSpace K] :
    Measurable (fun ω : ℕ → PDMPStepState K ↦ rezeroTail ω) := by
  refine measurable_pi_iff.2 fun n ↦ ?_
  cases n <;> simp only [rezeroTail, dropInitFrac, timeShiftState, pdmpJumpTime_apply] <;> fun_prop

/-- Jump times of `rezeroTail ω` are shifted increments `T_{N+1}(ω) - T_1(ω)`. -/
theorem pdmpJumpTime_rezeroTail {K : Type*} (ω : ℕ → PDMPStepState K) (N : ℕ) :
    pdmpJumpTime (rezeroTail ω) N = pdmpJumpTime ω (N + 1) - pdmpJumpTime ω 1 := by
  cases N <;> simp [rezeroTail, dropInitFrac, timeShiftState, pdmpJumpTime_apply, sub_eq_add_neg]

/-- Jump fractions of `rezeroTail ω` at `k + 1` equal those of `ω` at `k + 2`. -/
theorem pdmpJumpFrac_rezeroTail_succ {K : Type*} (ω : ℕ → PDMPStepState K) (k : ℕ) :
    pdmpJumpFrac (rezeroTail ω) (k + 1) = pdmpJumpFrac ω (k + 2) := rfl

/-- Regime sequence of `rezeroTail ω` shifts by one step. -/
theorem pdmpRegimeSeq_rezeroTail {K : Type*} (ω : ℕ → PDMPStepState K) (m : ℕ) :
    pdmpRegimeSeq (rezeroTail ω) m = pdmpRegimeSeq ω (m + 1) := by
  cases m <;> rfl

/-- Initial record of `rezeroTail ω` equals `pdmpRecordSeq ω 1`. -/
theorem pdmpRecordSeq_rezeroTail_zero {K : Type*} (ω : ℕ → PDMPStepState K) :
    pdmpRecordSeq (rezeroTail ω) 0 = pdmpRecordSeq ω 1 := rfl

/-- **First-jump strong Markov disintegration** of `pdmpPathLaw lam hlam Q hQ G hG r \nu`. -/
theorem integral_pdmpPathLaw_firstJump {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (r : ℝ) (ν : K)
    {H : ℝ → (ℕ → PDMPStepState K) → ℝ}
    (hH_meas : Measurable (fun p : ℝ × (ℕ → PDMPStepState K) ↦ H p.1 p.2))
    (hH_bdd : ∃ C, ∀ s η, |H s η| ≤ C) :
    ∫ ω, H (pdmpJumpTime ω 1) (rezeroTail ω) ∂(pdmpPathLaw lam hlam Q hQ G hG r ν) =
      ∫ w : ℝ × K × ℝ,
        (∫ η, H w.1 η ∂(pdmpPathLaw lam hlam Q hQ G hG (recordUpdate r w.2.2) w.2.1))
        ∂(pdmpInnovationMeasure lam Q G ν) := by
  obtain ⟨C, hC⟩ := hH_bdd
  have : IsMarkovKernel (pdmpStepKernel lam Q G) := isMarkovKernel_pdmpStepKernel hlam hQ hG
  let κ := pdmpStepKernel lam Q G
  let Gfn : (ℕ → PDMPStepState K) → ℝ := fun η ↦
    H (pdmpJumpTime η 0) (dropInitFrac (fun n ↦ timeShiftState (-pdmpJumpTime η 0) (η n)))
  have hrezero_tail : Measurable
      (fun η : ℕ → PDMPStepState K ↦
        dropInitFrac (fun n ↦ timeShiftState (-pdmpJumpTime η 0) (η n))) := by
    refine measurable_pi_iff.2 fun n ↦ ?_
    cases n <;> simp only [dropInitFrac, timeShiftState, pdmpJumpTime_apply] <;> fun_prop
  have hG_meas : Measurable Gfn :=
    hH_meas.comp ((measurable_pdmpJumpTime 0).prodMk hrezero_tail)
  have hshift_meas : Measurable (fun (ω : ℕ → PDMPStepState K) (n : ℕ) ↦ ω (n + 1)) :=
    measurable_pi_iff.2 fun n ↦ measurable_pi_apply (n + 1)
  rw [pdmpPathLaw_def]
  change ∫ ω, (Gfn ∘ (fun ω n ↦ ω (n + 1))) ω
      ∂(TauCeti.Probability.markovChainLaw (Measure.dirac (r, ν, 0, 0)) κ) = _
  dsimp only [Function.comp_def]
  rw [← integral_map hshift_meas.aemeasurable hG_meas.aestronglyMeasurable,
    markovChainLaw_map_shift (Measure.dirac (r, ν, 0, 0)) κ,
    Measure.dirac_bind (Kernel.measurable _), Measure.markovChainLaw_eq_comp]
  have : IsProbabilityMeasure (κ (r, ν, 0, 0)) := IsMarkovKernel.isProbabilityMeasure _
  have hcomp_prod :
      Integrable (fun p : PDMPStepState K × (ℕ → PDMPStepState K) ↦ Gfn p.2)
        (κ (r, ν, 0, 0) ⊗ₘ κ.markovChainKernel) :=
    Integrable.of_bound (hG_meas.comp measurable_snd).aestronglyMeasurable C
      (ae_of_all _ fun p ↦ hC _ _)
  rw [← Measure.snd_compProd (κ (r, ν, 0, 0)) κ.markovChainKernel, Measure.snd,
    integral_map measurable_snd.aemeasurable hG_meas.aestronglyMeasurable,
    Measure.integral_compProd hcomp_prod]
  let innerFn : PDMPStepState K → ℝ := fun y ↦
    ∫ η, H y.2.2.1 η ∂(pdmpPathLaw lam hlam Q hQ G hG y.1 y.2.1)
  have hstep_ae : ∀ y : PDMPStepState K, ∫ η, Gfn η ∂(κ.markovChainKernel y) = innerFn y := by
    rintro ⟨r₁, j₁, t₁, ρ₁⟩
    rw [Kernel.markovChainKernel_apply]
    let μy := @TauCeti.Probability.markovChainLaw (PDMPStepState K) _
      (Measure.dirac (r₁, j₁, t₁, ρ₁)) κ _
    have hae_y : ∀ᵐ η ∂μy,
        Gfn η = H t₁ (dropInitFrac (fun n ↦ timeShiftState (-t₁) (η n))) := by
      refine (TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ (r₁, j₁, t₁, ρ₁)).mono
        fun η hη ↦ ?_
      have ht1 : pdmpJumpTime η 0 = t₁ := by rw [pdmpJumpTime_apply, hη]
      dsimp only [Gfn]
      rw [ht1]
    have hrezero_meas : Measurable
        (fun η : ℕ → PDMPStepState K ↦ dropInitFrac (fun n ↦ timeShiftState (-t₁) (η n))) := by
      refine measurable_pi_iff.2 fun n ↦ ?_
      cases n <;> simp only [dropInitFrac, timeShiftState] <;> fun_prop
    have hH_slice : Measurable (fun x : ℕ → PDMPStepState K ↦ H t₁ x) :=
      hH_meas.comp (measurable_const.prodMk measurable_id)
    rw [integral_congr_ae hae_y,
      ← integral_map hrezero_meas.aemeasurable hH_slice.aestronglyMeasurable,
      markovChainLaw_rezero_eq lam hlam Q hQ G hG r₁ j₁ t₁ ρ₁]
  simp_rw [hstep_ae]
  have hinner_meas : Measurable innerFn := by
    let Φ : (ℕ → PDMPStepState K) → (ℝ × ℝ) → ℝ := fun η q ↦
      H q.1 (fun n ↦ affineStateMap q.2 (η n))
    have hΦ_meas : Measurable (Function.uncurry Φ) := by
      refine hH_meas.comp (measurable_snd.fst.prodMk (measurable_pi_iff.2 fun n ↦ ?_))
      change Measurable (fun p : (ℕ → PDMPStepState K) × (ℝ × ℝ) ↦
        (p.2.2 + (1 - p.2.2) * (p.1 n).1, (p.1 n).2.1, (p.1 n).2.2.1, (p.1 n).2.2.2))
      fun_prop
    have hslice (j : K) : Measurable (fun q : ℝ × ℝ ↦
        ∫ η, Φ η q ∂(pdmpPathLaw lam hlam Q hQ G hG 0 j)) :=
      (hΦ_meas.stronglyMeasurable.integral_prod_left).measurable
    have hinner_eq : ∀ y : PDMPStepState K,
        innerFn y = ∫ η, Φ η (y.2.2.1, y.1) ∂(pdmpPathLaw lam hlam Q hQ G hG 0 y.2.1) := by
      intro y
      have haff_meas : Measurable (fun (η : ℕ → PDMPStepState K) (n : ℕ) ↦
          affineStateMap y.1 (η n)) :=
        measurable_pi_iff.2 fun n ↦ (measurable_affineStateMap y.1).comp (measurable_pi_apply n)
      have hH_slice : Measurable (fun η : ℕ → PDMPStepState K ↦ H y.2.2.1 η) :=
        hH_meas.comp (measurable_const.prodMk measurable_id)
      dsimp only [innerFn]
      rw [← pdmpPathLaw_map_affineState lam hlam Q hQ G hG y.1 y.2.1,
        integral_map haff_meas.aemeasurable hH_slice.aestronglyMeasurable]
    have hfun : innerFn = fun y : PDMPStepState K ↦
        ∑ j : K, if y.2.1 = j then
          ∫ η, Φ η (y.2.2.1, y.1) ∂(pdmpPathLaw lam hlam Q hQ G hG 0 j) else 0 := by
      ext y
      simp [hinner_eq y]
    rw [hfun]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    refine Measurable.ite (measurableSet_eq_fun measurable_snd.fst measurable_const)
      ?_ measurable_const
    exact (hslice j).comp (measurable_snd.snd.fst.prodMk measurable_fst)
  have hnext : Measurable (pdmpNextState (r, ν, (0 : ℝ), (0 : ℝ))) :=
    measurable_pdmpNextState.comp (measurable_const.prodMk measurable_id)
  rw [pdmpStepKernel_apply hlam hQ hG (r, ν, 0, 0),
    integral_map hnext.aemeasurable hinner_meas.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ⟨s, j, ρ⟩ ↦ ?_)
  simp [innerFn, pdmpNextState_apply]

private lemma integral_exp_neg_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫ s, Real.exp (-s) ∂(expMeasure r) = r / (r + 1) := by
  have hmgf := TauCeti.Probability.mgf_id_expMeasure hr (t := (-1 : ℝ)) (by linarith)
  simp only [ProbabilityTheory.mgf, id_eq, neg_one_mul] at hmgf
  rw [hmgf]
  ring

/-- **Non-explosion of jump times** (`\lim_{N \to \infty} T_N = \infty` almost surely): for all
strictly positive holding rates `\lambda_i > 0`, `pdmpJumpTime \omega N \to \infty` a.s. under
`pdmpPathLaw`. -/
theorem pdmpJumpTime_tendsto_atTop_ae {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (r : ℝ) (ν : K) :
    ∀ᵐ ω ∂(pdmpPathLaw lam hlam Q hQ G hG r ν),
      Filter.Tendsto (pdmpJumpTime ω) Filter.atTop Filter.atTop := by
  let lamMax : ℝ := Finset.univ.sup' Finset.univ_nonempty lam
  have hlamMax_pos : 0 < lamMax :=
    lt_of_lt_of_le (hlam (Classical.arbitrary K))
      (Finset.le_sup' lam (Finset.mem_univ (Classical.arbitrary K)))
  let γ : ℝ := lamMax / (lamMax + 1)
  have hγ_nonneg : 0 ≤ γ := by positivity
  have hγ_lt_one : γ < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hlaplace : ∀ (N : ℕ) (r₀ : ℝ) (ν₀ : K),
      ∫ ω, Real.exp (-pdmpJumpTime ω N) ∂(pdmpPathLaw lam hlam Q hQ G hG r₀ ν₀) ≤ γ ^ N := by
    intro N
    induction N with
    | zero =>
      intro r₀ ν₀
      have hae0 : ∀ᵐ ω ∂(pdmpPathLaw lam hlam Q hQ G hG r₀ ν₀),
          Real.exp (-pdmpJumpTime ω 0) = (1 : ℝ) := by
        refine (pdmpPathLaw_jumpTime_ae hlam hQ hG hG_supp r₀ ν₀).mono fun ω hω ↦ ?_
        rw [hω.1, neg_zero, Real.exp_zero]
      rw [integral_congr_ae hae0, integral_const, smul_eq_mul,
        Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul, pow_zero]
    | succ N ih =>
      intro r₀ ν₀
      let H : ℝ → (ℕ → PDMPStepState K) → ℝ := fun s η ↦
        Real.exp (-max 0 s) * Real.exp (-max 0 (pdmpJumpTime η N))
      have hH_meas : Measurable (fun p : ℝ × (ℕ → PDMPStepState K) ↦ H p.1 p.2) := by
        simp only [H]
        fun_prop
      have hH_bdd : ∀ s η, |H s η| ≤ 1 := fun s η ↦ by
        rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
        exact (mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _)))
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _)))
          (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
      have hae_eq : ∀ᵐ ω ∂(pdmpPathLaw lam hlam Q hQ G hG r₀ ν₀),
          Real.exp (-pdmpJumpTime ω (N + 1)) = H (pdmpJumpTime ω 1) (rezeroTail ω) := by
        refine (pdmpPathLaw_jumpTime_ae hlam hQ hG hG_supp r₀ ν₀).mono fun ω hω ↦ ?_
        have hpos1 : 0 ≤ pdmpJumpTime ω 1 := hω.2.2 1
        have hposN : 0 ≤ pdmpJumpTime (rezeroTail ω) N := by
          rw [pdmpJumpTime_rezeroTail]
          exact sub_nonneg.mpr (hω.2.1.monotone (Nat.le_add_left 1 N))
        dsimp only [H]
        rw [max_eq_right hpos1, max_eq_right hposN, pdmpJumpTime_rezeroTail, ← Real.exp_add]
        congr 1
        ring
      rw [integral_congr_ae hae_eq,
        integral_pdmpPathLaw_firstJump lam hlam Q hQ G hG r₀ ν₀ hH_meas ⟨1, hH_bdd⟩]
      have hinner_meas : Measurable (fun w : ℝ × K × ℝ ↦
          ∫ η, H w.1 η ∂(pdmpPathLaw lam hlam Q hQ G hG (recordUpdate r₀ w.2.2) w.2.1)) := by
        have hid : Measurable (fun w : ℝ × K × ℝ ↦ w.1) := measurable_fst
        have hint : ∀ w : ℝ × K × ℝ,
            (∫ η, H w.1 η ∂(pdmpPathLaw lam hlam Q hQ G hG (recordUpdate r₀ w.2.2) w.2.1)) =
              Real.exp (-max 0 w.1) *
                ∫ η, Real.exp (-max 0 (pdmpJumpTime η N))
                  ∂(pdmpPathLaw lam hlam Q hQ G hG (recordUpdate r₀ w.2.2) w.2.1) := by
          intro w
          simp only [H, integral_const_mul]
        simp_rw [hint]
        refine (measurable_const.max hid |>.neg).exp.mul ?_
        have hcomp_inner : (fun w : ℝ × K × ℝ ↦
            ∫ η, Real.exp (-max 0 (pdmpJumpTime η N))
              ∂(pdmpPathLaw lam hlam Q hQ G hG (recordUpdate r₀ w.2.2) w.2.1)) =
            fun w : ℝ × K × ℝ ↦ ∑ j : K, if w.2.1 = j then
              ∫ η, Real.exp (-max 0 (pdmpJumpTime η N))
                ∂(pdmpPathLaw lam hlam Q hQ G hG 0 j) else 0 := by
          ext w
          have hae_aff : ∀ η : ℕ → PDMPStepState K,
              pdmpJumpTime (fun n ↦ affineStateMap (recordUpdate r₀ w.2.2) (η n)) N =
                pdmpJumpTime η N := fun _ ↦ rfl
          have haff_meas : Measurable (fun (η : ℕ → PDMPStepState K) (n : ℕ) ↦
              affineStateMap (recordUpdate r₀ w.2.2) (η n)) :=
            measurable_pi_iff.2 fun n ↦
              (measurable_affineStateMap (recordUpdate r₀ w.2.2)).comp (measurable_pi_apply n)
          have hint_meas : AEStronglyMeasurable
              (fun η : ℕ → PDMPStepState K ↦ Real.exp (-max 0 (pdmpJumpTime η N)))
              ((pdmpPathLaw lam hlam Q hQ G hG 0 w.2.1).map
                (fun η n ↦ affineStateMap (recordUpdate r₀ w.2.2) (η n))) :=
            (Measurable.exp
              (measurable_const.max (measurable_pdmpJumpTime N)).neg).aestronglyMeasurable
          have hlaw := pdmpPathLaw_map_affineState lam hlam Q hQ G hG (recordUpdate r₀ w.2.2) w.2.1
          have hmap_int :
              (∫ η, Real.exp (-max 0 (pdmpJumpTime η N))
                ∂(pdmpPathLaw lam hlam Q hQ G hG (recordUpdate r₀ w.2.2) w.2.1)) =
              ∫ η, Real.exp (-max 0 (pdmpJumpTime η N))
                ∂(pdmpPathLaw lam hlam Q hQ G hG 0 w.2.1) := by
            rw [← hlaw, integral_map haff_meas.aemeasurable hint_meas]
            simp only [hae_aff]
          rw [hmap_int]
          simp
        rw [hcomp_inner]
        refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
        exact Measurable.ite (measurableSet_eq_fun measurable_snd.fst measurable_const)
          measurable_const measurable_const
      have hpointwise : ∀ w : ℝ × K × ℝ,
          (∫ η, H w.1 η ∂(pdmpPathLaw lam hlam Q hQ G hG (recordUpdate r₀ w.2.2) w.2.1)) ≤
            γ ^ N * Real.exp (-max 0 w.1) := by
        intro ⟨s, j, ρ⟩
        have hstep_le :
            ∫ η, H s η ∂(pdmpPathLaw lam hlam Q hQ G hG (recordUpdate r₀ ρ) j) ≤
              Real.exp (-max 0 s) * γ ^ N := by
          simp only [H, integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          refine (integral_mono_ae ?_ ?_ ?_).trans (ih (recordUpdate r₀ ρ) j)
          · exact Integrable.of_bound (by fun_prop) 1
              (ae_of_all _ fun η ↦ Real.norm_of_nonneg (Real.exp_pos _).le |>.trans_le
                (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _))))
          · exact Integrable.of_bound (by fun_prop) 1
              ((pdmpPathLaw_jumpTime_ae hlam hQ hG hG_supp (recordUpdate r₀ ρ) j).mono fun η hη ↦
                Real.norm_of_nonneg (Real.exp_pos _).le |>.trans_le
                  (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hη.2.2 N))))
          · exact ae_of_all _ fun η ↦ Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _))
        simpa only [mul_comm] using hstep_le
      have : IsProbabilityMeasure (pdmpInnovationMeasure lam Q G ν₀) :=
        isProbabilityMeasure_pdmpInnovationMeasure hlam hQ hG ν₀
      have : IsProbabilityMeasure (expMeasure (lam ν₀)) :=
        isProbabilityMeasure_expMeasure (hlam ν₀)
      have hint_lhs : Integrable (fun w : ℝ × K × ℝ ↦
          ∫ η, H w.1 η ∂(pdmpPathLaw lam hlam Q hQ G hG (recordUpdate r₀ w.2.2) w.2.1))
          (pdmpInnovationMeasure lam Q G ν₀) :=
        Integrable.of_bound hinner_meas.aestronglyMeasurable 1 (ae_of_all _ fun w ↦ by
          rw [Real.norm_eq_abs]
          refine (abs_integral_le_integral_abs).trans ?_
          exact (integral_mono_ae (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun η ↦
            by simpa using hH_bdd w.1 η)) (integrable_const 1)
            (ae_of_all _ fun η ↦ hH_bdd w.1 η)).trans_eq (by simp))
      have hint_rhs : Integrable (fun w : ℝ × K × ℝ ↦ γ ^ N * Real.exp (-max 0 w.1))
          (pdmpInnovationMeasure lam Q G ν₀) := by
        refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun w ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hγ_nonneg N) (Real.exp_pos _).le)]
        exact (mul_le_mul (pow_le_one₀ hγ_nonneg hγ_lt_one.le)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _)))
          (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
      refine (integral_mono hint_lhs hint_rhs hpointwise).trans ?_
      rw [integral_pdmpInnovationMeasure hlam hQ hG ν₀ (by fun_prop)
        ⟨1, fun w ↦ by
          rw [abs_of_nonneg (mul_nonneg (pow_nonneg hγ_nonneg N) (Real.exp_pos _).le)]
          exact (mul_le_mul (pow_le_one₀ hγ_nonneg hγ_lt_one.le)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _)))
            (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)⟩]
      have hinner_const : ∀ s : ℝ,
          (∑ j : K, Q ν₀ j * ∫ ρ, γ ^ N * Real.exp (-max 0 s) ∂(G j)) =
            γ ^ N * Real.exp (-max 0 s) := fun s ↦ by
        simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
          ← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic hQ ν₀, one_mul]
      simp_rw [hinner_const, integral_const_mul]
      have hae_max : ∀ᵐ s ∂(expMeasure (lam ν₀)),
          Real.exp (-max 0 s) = Real.exp (-s) := by
        refine (TauCeti.Probability.ae_pos_expMeasure (lam ν₀)).mono fun s (hs : 0 < s) ↦ ?_
        rw [max_eq_right hs.le]
      rw [integral_congr_ae hae_max, integral_exp_neg_expMeasure (hlam ν₀)]
      have hrate_le : lam ν₀ / (lam ν₀ + 1) ≤ γ := by
        have hle : lam ν₀ ≤ lamMax := Finset.le_sup' lam (Finset.mem_univ ν₀)
        rw [div_le_div_iff₀ (by linarith [hlam ν₀]) (by linarith)]
        nlinarith
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left hrate_le (pow_nonneg hγ_nonneg N)
  have hbc : ∀ k : ℕ, ∀ᵐ ω ∂(pdmpPathLaw lam hlam Q hQ G hG r ν),
      ∀ᶠ N in Filter.atTop, (k : ℝ) < pdmpJumpTime ω N := by
    intro k
    let E : ℕ → Set (ℕ → PDMPStepState K) := fun N ↦ {ω | pdmpJumpTime ω N ≤ k}
    have hsum : ∑' N : ℕ, pdmpPathLaw lam hlam Q hQ G hG r ν (E N) < ⊤ := by
      have hle_geom : ∀ N : ℕ,
          pdmpPathLaw lam hlam Q hQ G hG r ν (E N) ≤ ENNReal.ofReal (Real.exp k * γ ^ N) := by
        intro N
        have hmarkov : Real.exp (-k) * (pdmpPathLaw lam hlam Q hQ G hG r ν
            {ω | Real.exp (-k) ≤ Real.exp (-pdmpJumpTime ω N)}).toReal ≤
            ∫ ω, Real.exp (-pdmpJumpTime ω N) ∂(pdmpPathLaw lam hlam Q hQ G hG r ν) := by
          refine mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ (Real.exp_pos _).le) ?_ _
          exact Integrable.of_bound (by fun_prop) 1
            ((pdmpPathLaw_jumpTime_ae hlam hQ hG hG_supp r ν).mono fun ω hω ↦
              Real.norm_of_nonneg (Real.exp_pos _).le |>.trans_le
                (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hω.2.2 N))))
        have hset_eq : E N = {ω | Real.exp (-k) ≤ Real.exp (-pdmpJumpTime ω N)} := by
          ext ω
          simp [E]
        have hreal : (pdmpPathLaw lam hlam Q hQ G hG r ν (E N)).toReal ≤ Real.exp k * γ ^ N := by
          rw [hset_eq]
          have h1 := hmarkov.trans (hlaplace N r ν)
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos k).le
          rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal hreal
      refine (tsum_le_tsum hle_geom).trans_lt ?_
      have hs : Summable (fun N : ℕ ↦ Real.exp k * γ ^ N) :=
        (summable_geometric_of_lt_one hγ_nonneg hγ_lt_one).mul_left (Real.exp k)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun N ↦ mul_nonneg (Real.exp_pos k).le
        (pow_nonneg hγ_nonneg N)) hs]
      exact ENNReal.ofReal_lt_top
    have hlimsup : pdmpPathLaw lam hlam Q hQ G hG r ν (Filter.limsup E Filter.atTop) = 0 :=
      measure_limsup_atTop_eq_zero hsum.ne
    have hae_not : ∀ᵐ ω ∂(pdmpPathLaw lam hlam Q hQ G hG r ν),
        ω ∉ Filter.limsup E Filter.atTop := ae_iff.mpr (by simpa using hlimsup)
    refine hae_not.mono fun ω hω ↦ ?_
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_ofPred_eq, not_forall, not_exists, not_le, E] at hω
    obtain ⟨N₀, hN₀⟩ := hω
    exact Filter.eventually_atTop.mpr ⟨N₀, hN₀⟩
  filter_upwards [ae_all_iff.mpr hbc] with ω hω
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨k, hk⟩ := exists_nat_gt b
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hω k)
  exact ⟨N₀, fun n hn ↦ hk.le.trans (hN₀ n hn).le⟩

end MarkovSymmetriesAndNonExplosion

end Papers.arxiv_2503_23221
