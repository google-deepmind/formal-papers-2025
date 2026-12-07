module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Junca, Esteban Leiva,
   "Apprenticeship learning with prior beliefs using inverse optimization", arXiv:2505.21639
   (v2), https://arxiv.org/abs/2505.21639, DOI: https://doi.org/10.1007/s10994-026-07019-9.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Papers.arxiv_2505_21639.LagrangianGradients
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Oracle Stochastic Gradient Estimators for Regularized RLfD

This module formalizes the primal and dual generative-oracle stochastic gradient estimators
(`eq:gradCU`, `eq:mu_grad`) for the regularized apprenticeship-learning Lagrangian
$\mathcal{L}((c, u), \mu)$, their unbiasedness and second-moment bounds (repaired `lemma:cu_grad`
and `lemma:mu_grad`), a concrete counterexample to the paper's missing $|S||A|$ factor in
`lemma:cu_grad`, and the joint Markov oracle kernel `rlfdOracleKernel`. All results are proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2505.21639».CUGradSample`, `Papers.«arxiv-2505.21639».cuGradPMF`,
  `Papers.«arxiv-2505.21639».cuGradEst`, `Papers.«arxiv-2505.21639».cuVarBoundPaper`,
  `Papers.«arxiv-2505.21639».cuVarBound`, `Papers.«arxiv-2505.21639».integral_cuGradEst`,
  `Papers.«arxiv-2505.21639».integral_norm_sq_cuGradEst_le`,
  `Papers.«arxiv-2505.21639».isBoundedEstimator_cuGradEst`,
  `Papers.«arxiv-2505.21639».not_isBoundedEstimator_cuGradEst_paperBound`: primal $(c, u)$
  stochastic gradient estimator, unbiasedness, second-moment bound, repaired `lemma:cu_grad`, and
  concrete $3$-state, $2$-action counterexample to the paper's stated variance bound.
* `Papers.«arxiv-2505.21639».MuGradSample`, `Papers.«arxiv-2505.21639».muGradPMF`,
  `Papers.«arxiv-2505.21639».muGradEst`, `Papers.«arxiv-2505.21639».muMaxBound`,
  `Papers.«arxiv-2505.21639».muVarBound`, `Papers.«arxiv-2505.21639».integral_muGradEst`,
  `Papers.«arxiv-2505.21639».norm_muGradEst_le`,
  `Papers.«arxiv-2505.21639».isSimplexBoundedEstimator_muGradEst`,
  `Papers.«arxiv-2505.21639».muMaxBound_le_two_mul_muVarBound_div`,
  `Papers.«arxiv-2505.21639».isSimplexBoundedEstimator_muGradEst_div_eps`: dual $\mu$ stochastic
  gradient estimator and `lemma:mu_grad`.
* `Papers.«arxiv-2505.21639».RLfDSample`, `Papers.«arxiv-2505.21639».rlfdOraclePMF`,
  `Papers.«arxiv-2505.21639».rlfdOracleKernel`,
  `Papers.«arxiv-2505.21639».isBoundedEstimator_cuGradEst_rlfdOracleKernel`,
  `Papers.«arxiv-2505.21639».isSimplexBoundedEstimator_muGradEst_rlfdOracleKernel`,
  `Papers.«arxiv-2505.21639».measurable_uncurry_cuGradEst`,
  `Papers.«arxiv-2505.21639».measurable_uncurry_muGradEst`: joint Markov oracle kernel and
  boundedness/measurability interfaces for stochastic mirror descent.

## Source correspondence

* `main.tex` lines 389–398: bounded estimator definitions (`def:bounded_estimator`).
* `main.tex` lines 400–414, 758–799: primal $(c, u)$ estimator (`eq:gradCU`) and `lemma:cu_grad`.
* `main.tex` lines 416–428, 801–825: dual $\mu$ estimator (`eq:mu_grad`) and `lemma:mu_grad`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_21639

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

section PrimalCUGradientEstimator

variable {S A : Type*}

/-- Finite discrete sample space for the primal $(c, u)$ oracle gradient estimator (`eq:gradCU`),
bundling $(s, a) \sim \mathrm{Unif}(S \times A)$, $(s_t, a_t) \sim \mu_t$,
$s_t' \sim P(\cdot \mid s_t, a_t)$, $(s_E, a_E) \sim \mu_{\pi_E}$, and
$s_E' \sim P(\cdot \mid s_E, a_E)$. -/
@[ext]
structure CUGradSample (S A : Type*) where
  /-- Uniformly sampled state-action pair $(s, a)$. -/
  sa : S × A
  /-- State-action pair $(s_t, a_t)$ sampled from $\mu_t$. -/
  saT : S × A
  /-- Next state $s_t'$ sampled from $P(\cdot \mid s_t, a_t)$. -/
  sNextT : S
  /-- Expert state-action pair $(s_E, a_E)$ sampled from $\mu_{\pi_E}$. -/
  saE : S × A
  /-- Expert next state $s_E'$ sampled from $P(\cdot \mid s_E, a_E)$. -/
  sNextE : S

/-- Discrete measurable space on `CUGradSample S A`. -/
instance instMeasurableSpaceCUGradSample (S A : Type*) : MeasurableSpace (CUGradSample S A) := ⊤

/-- Discrete measurable-singleton instance on `CUGradSample S A`. -/
instance instDiscreteMeasurableSpaceCUGradSample (S A : Type*) :
    DiscreteMeasurableSpace (CUGradSample S A) := ⟨fun _ ↦ trivial⟩

/-- Equivalence between `CUGradSample S A` and its underlying 5-fold product. -/
def cuGradSampleEquiv (S A : Type*) :
    CUGradSample S A ≃ (S × A) × (S × A) × S × (S × A) × S where
  toFun ω := (ω.sa, ω.saT, ω.sNextT, ω.saE, ω.sNextE)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite enumeration of `CUGradSample S A` induced by `cuGradSampleEquiv`. -/
instance instFintypeCUGradSample [Fintype S] [Fintype A] : Fintype (CUGradSample S A) :=
  Fintype.ofEquiv _ (cuGradSampleEquiv S A).symm

/-- Nonemptiness of `CUGradSample S A` when `S` and `A` are nonempty. -/
instance instNonemptyCUGradSample [Nonempty S] [Nonempty A] : Nonempty (CUGradSample S A) :=
  ⟨⟨(Classical.arbitrary S, Classical.arbitrary A),
    (Classical.arbitrary S, Classical.arbitrary A), Classical.arbitrary S,
    (Classical.arbitrary S, Classical.arbitrary A), Classical.arbitrary S⟩⟩

private lemma isProbDist_uniform (X : Type*) [Fintype X] [Nonempty X] :
    IsProbDist (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) := by
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

private def cuGradWeight [Fintype S] [Fintype A] (P : S → A → S → ℝ)
    (μE μt : S × A → ℝ) (ω : CUGradSample S A) : ℝ :=
  (Fintype.card S * Fintype.card A : ℝ)⁻¹ *
    μt ω.saT * P ω.saT.1 ω.saT.2 ω.sNextT * μE ω.saE * P ω.saE.1 ω.saE.2 ω.sNextE

private lemma sum_cuGradSample [Fintype S] [Fintype A] {E : Type*} [AddCommMonoid E]
    (f : CUGradSample S A → E) :
    ∑ ω : CUGradSample S A, f ω =
      ∑ sa : S × A, ∑ saT : S × A, ∑ sNextT : S, ∑ saE : S × A, ∑ sNextE : S,
        f ⟨sa, saT, sNextT, saE, sNextE⟩ := by
  rw [← (cuGradSampleEquiv S A).symm.sum_comp]
  simp only [cuGradSampleEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]

private lemma sum_cuGradWeight_factor [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (μE μt : S × A → ℝ)
    (f1 : S × A → ℝ) (f2 : S × A → S → ℝ) (f3 : S × A → S → ℝ) :
    ∑ ω : CUGradSample S A, cuGradWeight P μE μt ω *
        (f1 ω.sa * f2 ω.saT ω.sNextT * f3 ω.saE ω.sNextE) =
      ((Fintype.card S * Fintype.card A : ℝ)⁻¹ * ∑ sa : S × A, f1 sa) *
        (∑ saT : S × A, ∑ sNextT : S, μt saT * P saT.1 saT.2 sNextT * f2 saT sNextT) *
        (∑ saE : S × A, ∑ sNextE : S, μE saE * P saE.1 saE.2 sNextE * f3 saE sNextE) := by
  rw [sum_cuGradSample]; simp only [cuGradWeight]
  have hstep :
      ∑ sa : S × A, ∑ saT : S × A, ∑ sNextT : S, ∑ saE : S × A, ∑ sNextE : S,
        (Fintype.card S * Fintype.card A : ℝ)⁻¹ * μt saT * P saT.1 saT.2 sNextT *
          μE saE * P saE.1 saE.2 sNextE * (f1 sa * f2 saT sNextT * f3 saE sNextE) =
      ∑ sa : S × A, ((Fintype.card S * Fintype.card A : ℝ)⁻¹ * f1 sa) *
        (∑ saT : S × A, ∑ sNextT : S, (μt saT * P saT.1 saT.2 sNextT * f2 saT sNextT) *
          (∑ saE : S × A, ∑ sNextE : S, μE saE * P saE.1 saE.2 sNextE * f3 saE sNextE)) := by
    refine Finset.sum_congr rfl fun sa _ ↦ ?_; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun saT _ ↦ Finset.sum_congr rfl fun sNextT _ ↦
      Finset.sum_congr rfl fun saE _ ↦ Finset.sum_congr rfl fun sNextE _ ↦ by ring
  rw [hstep]; simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; ring

private lemma sum_trans_eq_one [Fintype S] [Fintype A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {μ : S × A → ℝ} (hμ : IsProbDist μ) :
    ∑ sa : S × A, ∑ sNext : S, μ sa * P sa.1 sa.2 sNext * 1 = 1 := by
  have hP' := (isMDPTransitionKernel_iff).mp hP
  have h1 : ∀ sa : S × A, ∑ sNext : S, P sa.1 sa.2 sNext = 1 := fun sa ↦ (hP' sa.2).2 sa.1
  simp_rw [mul_one, ← Finset.mul_sum, h1, mul_one]; exact hμ.sum_eq_one

private lemma isProbDist_cuGradWeight [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {μE μt : S × A → ℝ} (hμE : IsProbDist μE) (hμt : IsProbDist μt) :
    IsProbDist (cuGradWeight P μE μt) := by
  rw [isProbDist_iff]
  have hP' := (isMDPTransitionKernel_iff).mp hP
  refine ⟨fun ω ↦ mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity))
    (hμt.nonneg _)) ((hP' ω.saT.2).1 ω.saT.1 ω.sNextT)) (hμE.nonneg _))
    ((hP' ω.saE.2).1 ω.saE.1 ω.sNextE), ?_⟩
  have h := sum_cuGradWeight_factor P μE μt (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1)
  simp only [mul_one] at h; rw [h]
  have hcard : (Fintype.card S * Fintype.card A : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have h1 : (Fintype.card S * Fintype.card A : ℝ)⁻¹ * ∑ _sa : S × A, (1 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, mul_one,
      Nat.cast_mul, inv_mul_cancel₀ hcard]
  have h2 : ∑ saT : S × A, ∑ sNextT : S, μt saT * P saT.1 saT.2 sNextT = 1 := by
    simpa [mul_one] using sum_trans_eq_one hP hμt
  have h3 : ∑ saE : S × A, ∑ sNextE : S, μE saE * P saE.1 saE.2 sNextE = 1 := by
    simpa [mul_one] using sum_trans_eq_one hP hμE
  rw [h1, h2, h3, mul_one, mul_one]

/-- Sampling distribution of the primal $(c, u)$ gradient oracle (`eq:gradCU`). Outside the valid
MDP/probability domain it falls back to the uniform PMF so `(cuGradPMF P μE μt).toMeasure` is
always a probability measure. -/
def cuGradPMF [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (P : S → A → S → ℝ) (μE μt : S × A → ℝ) : PMF (CUGradSample S A) := by
  classical
  exact if h : IsMDPTransitionKernel P ∧ IsProbDist μE ∧ IsProbDist μt then
    (isProbDist_cuGradWeight h.1 h.2.1 h.2.2).toPMF
  else (isProbDist_uniform (CUGradSample S A)).toPMF

/-- Pointwise probability mass of `cuGradPMF` under valid MDP transition and occupancy
distributions. -/
theorem toReal_cuGradPMF_apply [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {μE μt : S × A → ℝ} (hμE : IsProbDist μE) (hμt : IsProbDist μt) (ω : CUGradSample S A) :
    (cuGradPMF P μE μt ω).toReal =
      (Fintype.card S * Fintype.card A : ℝ)⁻¹ * μt ω.saT * P ω.saT.1 ω.saT.2 ω.sNextT *
        μE ω.saE * P ω.saE.1 ω.saE.2 ω.sNextE := by
  rw [cuGradPMF]; split_ifs with h
  · rw [IsProbDist.toReal_toPMF_apply, cuGradWeight]
  · exact absurd ⟨hP, hμE, hμt⟩ h

/-- Primal $(c, u)$ stochastic gradient estimator $\tilde{g}^{(c,u)}((c_t, u_t), \mu_t)$
(`eq:gradCU`). -/
def cuGradEst [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    (γ α : ℝ) (cHat ct : S × A → ℝ) (ω : CUGradSample S A) :
    EuclideanSpace ℝ ((S × A) ⊕ S) :=
  packCU
    (((Fintype.card S * Fintype.card A : ℝ) * (2 * α)) •
      (ct ω.sa • Pi.single ω.sa (1 : ℝ) - cHat ω.sa • Pi.single ω.sa (1 : ℝ)) +
      Pi.single ω.saE (1 : ℝ) - Pi.single ω.saT (1 : ℝ))
    ((1 / (1 - γ)) •
      (Pi.single ω.saT.1 (1 : ℝ) - γ • Pi.single ω.sNextT (1 : ℝ) -
        (Pi.single ω.saE.1 (1 : ℝ) - γ • Pi.single ω.sNextE (1 : ℝ))))

/-- Definitional unfolding of `cuGradEst`. -/
theorem cuGradEst_def [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    (γ α : ℝ) (cHat ct : S × A → ℝ) (ω : CUGradSample S A) :
    cuGradEst γ α cHat ct ω =
      packCU
        (((Fintype.card S * Fintype.card A : ℝ) * (2 * α)) •
          (ct ω.sa • Pi.single ω.sa (1 : ℝ) - cHat ω.sa • Pi.single ω.sa (1 : ℝ)) +
          Pi.single ω.saE (1 : ℝ) - Pi.single ω.saT (1 : ℝ))
        ((1 / (1 - γ)) •
          (Pi.single ω.saT.1 (1 : ℝ) - γ • Pi.single ω.sNextT (1 : ℝ) -
            (Pi.single ω.saE.1 (1 : ℝ) - γ • Pi.single ω.sNextE (1 : ℝ)))) := by rfl

private lemma cuGradEst_inl [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    (γ α : ℝ) (cHat ct : S × A → ℝ) (ω : CUGradSample S A) (sa : S × A) :
    cuGradEst γ α cHat ct ω (Sum.inl sa) =
      (Fintype.card S * Fintype.card A : ℝ) * (2 * α) *
        (if sa = ω.sa then ct ω.sa - cHat ω.sa else 0) +
      ((if sa = ω.saE then (1 : ℝ) else 0) - if sa = ω.saT then 1 else 0) := by
  rw [cuGradEst_def, packCU_inl]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, mul_one, mul_zero]
  split_ifs <;> ring

private lemma cuGradEst_inr [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    (γ α : ℝ) (cHat ct : S × A → ℝ) (ω : CUGradSample S A) (s : S) :
    cuGradEst γ α cHat ct ω (Sum.inr s) =
      (1 / (1 - γ)) * (((if s = ω.saT.1 then (1 : ℝ) else 0) - if s = ω.sNextT then γ else 0) -
        ((if s = ω.saE.1 then (1 : ℝ) else 0) - if s = ω.sNextE then γ else 0)) := by
  rw [cuGradEst_def, packCU_inr]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, mul_one, mul_zero]

/-- Unbiasedness of the primal $(c, u)$ stochastic gradient estimator (`lemma:cu_grad`). -/
theorem integral_cuGradEst [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {γ : ℝ} (hγ : γ ≠ 1) (α : ℝ) (cHat ct : S × A → ℝ)
    {μE μt : S × A → ℝ} (hμE : IsProbDist μE) (hμt : IsProbDist μt) :
    ∫ ω, cuGradEst γ α cHat ct ω ∂(cuGradPMF P μE μt).toMeasure =
      lagrangianGradCU P γ α cHat μE ct μt := by
  rw [PMF.integral_eq_sum]
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  have hP' := (isMDPTransitionKernel_iff).mp hP
  have hPsum : ∀ sa : S × A, ∑ s' : S, P sa.1 sa.2 s' = 1 := fun sa ↦ (hP' sa.2).2 sa.1
  have hcard : (Fintype.card S * Fintype.card A : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have h1_unif : (Fintype.card S * Fintype.card A : ℝ)⁻¹ * ∑ _sa : S × A, (1 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, mul_one,
      Nat.cast_mul, inv_mul_cancel₀ hcard]
  have hsum_eval : ∀ (i : (S × A) ⊕ S) (s : Finset (CUGradSample S A)),
      (∑ ω ∈ s, (cuGradPMF P μE μt ω).toReal • cuGradEst γ α cHat ct ω) i =
        ∑ ω ∈ s, cuGradWeight P μE μt ω * cuGradEst γ α cHat ct ω i := fun i s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, toReal_cuGradPMF_apply hP hμE hμt, cuGradWeight, ih]
  ext i
  rw [hsum_eval i Finset.univ]
  cases i with
  | inl sa₀ =>
    simp_rw [cuGradEst_inl]
    rw [lagrangianGradCU_def, packCU_inl, lagrangianGradC_apply]
    have hsplit :
        ∑ ω : CUGradSample S A, cuGradWeight P μE μt ω *
            ((Fintype.card S * Fintype.card A : ℝ) * (2 * α) *
                (if sa₀ = ω.sa then ct ω.sa - cHat ω.sa else 0) +
              ((if sa₀ = ω.saE then (1 : ℝ) else 0) - if sa₀ = ω.saT then 1 else 0)) =
          (∑ ω : CUGradSample S A, cuGradWeight P μE μt ω *
              (((Fintype.card S * Fintype.card A : ℝ) * (2 * α) *
                (if sa₀ = ω.sa then ct ω.sa - cHat ω.sa else 0)) * 1 * 1)) +
          (∑ ω : CUGradSample S A, cuGradWeight P μE μt ω *
              (1 * 1 * (if sa₀ = ω.saE then (1 : ℝ) else 0))) -
          (∑ ω : CUGradSample S A, cuGradWeight P μE μt ω *
              (1 * (if sa₀ = ω.saT then (1 : ℝ) else 0) * 1)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ω _ ↦ by ring
    rw [hsplit,
      sum_cuGradWeight_factor P μE μt
        (fun sa ↦ (Fintype.card S * Fintype.card A : ℝ) * (2 * α) *
          if sa₀ = sa then ct sa - cHat sa else 0) (fun _ _ ↦ 1) (fun _ _ ↦ 1),
      sum_cuGradWeight_factor P μE μt (fun _ ↦ 1) (fun _ _ ↦ 1)
        (fun saE _ ↦ if sa₀ = saE then (1 : ℝ) else 0),
      sum_cuGradWeight_factor P μE μt (fun _ ↦ 1)
        (fun saT _ ↦ if sa₀ = saT then (1 : ℝ) else 0) (fun _ _ ↦ 1),
      sum_trans_eq_one hP hμt, sum_trans_eq_one hP hμE, h1_unif]
    have ht1 :
        (Fintype.card S * Fintype.card A : ℝ)⁻¹ *
          ∑ sa : S × A, (Fintype.card S * Fintype.card A : ℝ) * (2 * α) *
            (if sa₀ = sa then ct sa - cHat sa else 0) =
        2 * α * (ct sa₀ - cHat sa₀) := by
      rw [← Finset.mul_sum]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      field_simp [hcard]
    have ht2 :
        ∑ saE : S × A, ∑ sNextE : S,
            μE saE * P saE.1 saE.2 sNextE * (if sa₀ = saE then (1 : ℝ) else 0) = μE sa₀ := by
      have hinner : ∀ saE : S × A,
          ∑ sNextE : S, μE saE * P saE.1 saE.2 sNextE * (if sa₀ = saE then (1 : ℝ) else 0) =
            if sa₀ = saE then μE saE else 0 := fun saE ↦ by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hPsum, mul_one]; split_ifs <;> ring
      simp_rw [hinner]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have ht3 :
        ∑ saT : S × A, ∑ sNextT : S,
            μt saT * P saT.1 saT.2 sNextT * (if sa₀ = saT then (1 : ℝ) else 0) = μt sa₀ := by
      have hinner : ∀ saT : S × A,
          ∑ sNextT : S, μt saT * P saT.1 saT.2 sNextT * (if sa₀ = saT then (1 : ℝ) else 0) =
            if sa₀ = saT then μt saT else 0 := fun saT ↦ by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hPsum, mul_one]; split_ifs <;> ring
      simp_rw [hinner]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [ht1, ht2, ht3]; ring
  | inr s₀ =>
    simp_rw [cuGradEst_inr]
    rw [lagrangianGradCU_def, packCU_inr, lagrangianGradU_apply]
    simp only [mulVec, dotProduct, mdpNormFlowMatrix_apply]
    have hflow : ∀ μ : S × A → ℝ,
        ∑ sa : S × A, ∑ sNext : S,
          μ sa * P sa.1 sa.2 sNext *
            ((1 / (1 - γ)) * ((if s₀ = sa.1 then (1 : ℝ) else 0) -
              if s₀ = sNext then γ else 0)) =
        ∑ sa : S × A, (((if s₀ = sa.1 then (1 : ℝ) else 0) - γ * P sa.1 sa.2 s₀) /
          (1 - γ)) * μ sa := fun μ ↦ by
      refine Finset.sum_congr rfl fun sa _ ↦ ?_
      have hinner :
          ∑ sNext : S, μ sa * P sa.1 sa.2 sNext *
              ((1 / (1 - γ)) * ((if s₀ = sa.1 then (1 : ℝ) else 0) -
                if s₀ = sNext then γ else 0)) =
            (μ sa / (1 - γ)) *
              ((if s₀ = sa.1 then (1 : ℝ) else 0) * (∑ sNext : S, P sa.1 sa.2 sNext) -
                ∑ sNext : S, if s₀ = sNext then P sa.1 sa.2 sNext * γ else 0) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun sNext _ ↦ by split_ifs <;> ring
      rw [hinner, hPsum, mul_one]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      field_simp [h1γ]
    have hsplit :
        ∑ ω : CUGradSample S A, cuGradWeight P μE μt ω *
            ((1 / (1 - γ)) * (((if s₀ = ω.saT.1 then (1 : ℝ) else 0) -
                if s₀ = ω.sNextT then γ else 0) -
              ((if s₀ = ω.saE.1 then (1 : ℝ) else 0) - if s₀ = ω.sNextE then γ else 0))) =
          (∑ ω : CUGradSample S A, cuGradWeight P μE μt ω *
              (1 * ((1 / (1 - γ)) * ((if s₀ = ω.saT.1 then (1 : ℝ) else 0) -
                if s₀ = ω.sNextT then γ else 0)) * 1)) -
          (∑ ω : CUGradSample S A, cuGradWeight P μE μt ω *
              (1 * 1 * ((1 / (1 - γ)) * ((if s₀ = ω.saE.1 then (1 : ℝ) else 0) -
                if s₀ = ω.sNextE then γ else 0)))) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ω _ ↦ by ring
    rw [hsplit,
      sum_cuGradWeight_factor P μE μt (fun _ ↦ 1)
        (fun saT sNextT ↦ (1 / (1 - γ)) * ((if s₀ = saT.1 then (1 : ℝ) else 0) -
          if s₀ = sNextT then γ else 0)) (fun _ _ ↦ 1),
      sum_cuGradWeight_factor P μE μt (fun _ ↦ 1) (fun _ _ ↦ 1)
        (fun saE sNextE ↦ (1 / (1 - γ)) * ((if s₀ = saE.1 then (1 : ℝ) else 0) -
          if s₀ = sNextE then γ else 0)),
      sum_trans_eq_one hP hμt, sum_trans_eq_one hP hμE, h1_unif, one_mul, mul_one,
      hflow μt, hflow μE]
    ring

/-- Second-moment bound stated in the paper's `lemma:cu_grad`, which omits a square on
$|S||A|$. -/
def cuVarBoundPaper (S A : Type*) [Fintype S] [Fintype A] (γ α : ℝ) : ℝ :=
  64 * α ^ 2 * (Fintype.card S * Fintype.card A : ℝ) + 4 * (1 + γ ^ 2) / (1 - γ) ^ 2 + 8

/-- Definitional unfolding of `cuVarBoundPaper`. -/
theorem cuVarBoundPaper_def (S A : Type*) [Fintype S] [Fintype A] (γ α : ℝ) :
    cuVarBoundPaper S A γ α =
      64 * α ^ 2 * (Fintype.card S * Fintype.card A : ℝ) +
        4 * (1 + γ ^ 2) / (1 - γ) ^ 2 + 8 := by rfl

/-- Repaired second-moment bound $v^{(c,u)}$ for the primal $(c, u)$ gradient estimator
(`lemma:cu_grad`), with the correct factor $(|S||A|)^2$. -/
def cuVarBound (S A : Type*) [Fintype S] [Fintype A] (γ α : ℝ) : ℝ :=
  64 * α ^ 2 * ((Fintype.card S * Fintype.card A : ℝ) ^ 2) +
    4 * (1 + γ ^ 2) / (1 - γ) ^ 2 + 8

/-- Definitional unfolding of `cuVarBound`. -/
theorem cuVarBound_def (S A : Type*) [Fintype S] [Fintype A] (γ α : ℝ) :
    cuVarBound S A γ α =
      64 * α ^ 2 * ((Fintype.card S * Fintype.card A : ℝ) ^ 2) +
        4 * (1 + γ ^ 2) / (1 - γ) ^ 2 + 8 := by rfl

/-- Strict positivity of the repaired primal variance bound `cuVarBound`. -/
theorem cuVarBound_pos [Fintype S] [Fintype A] (γ α : ℝ) :
    0 < cuVarBound S A γ α := by
  rw [cuVarBound_def]
  have h1 : 0 ≤ 64 * α ^ 2 * ((Fintype.card S * Fintype.card A : ℝ) ^ 2) := by positivity
  have h2 : 0 ≤ 4 * (1 + γ ^ 2) / (1 - γ) ^ 2 := by positivity
  linarith

private lemma sum_sq_single_sub_single_le {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ∑ k : ι, ((if k = i then (1 : ℝ) else 0) - if k = j then 1 else 0) ^ 2 ≤ 2 := by
  calc
    ∑ k : ι, ((if k = i then (1 : ℝ) else 0) - if k = j then 1 else 0) ^ 2
      ≤ ∑ k : ι, ((if k = i then (1 : ℝ) else 0) + if k = j then 1 else 0) :=
        Finset.sum_le_sum fun k _ ↦ by split_ifs <;> norm_num
    _ = 2 := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        norm_num

private lemma sum_sq_single_sub_smul_single_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ℝ} (hγ : 0 ≤ γ) (i j : ι) :
    ∑ k : ι, ((if k = i then (1 : ℝ) else 0) - if k = j then γ else 0) ^ 2 ≤ 1 + γ ^ 2 := by
  calc
    ∑ k : ι, ((if k = i then (1 : ℝ) else 0) - if k = j then γ else 0) ^ 2
      ≤ ∑ k : ι, ((if k = i then (1 : ℝ) else 0) + if k = j then γ ^ 2 else 0) :=
        Finset.sum_le_sum fun k _ ↦ by
          split_ifs
          · nlinarith
          · norm_num
          · ring_nf; rfl
          · norm_num
    _ = 1 + γ ^ 2 := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- General-$c, \hat{c}$ second-moment bound for the primal $(c, u)$ gradient estimator:
$\mathbb{E}[\|\tilde{g}^{(c,u)}\|_2^2] \le 8 \alpha^2 |S||A| \|c_t - \hat{c}\|_2^2 +
\frac{4(1+\gamma^2)}{(1-\gamma)^2} + 4$. -/
theorem integral_norm_sq_cuGradEst_le [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (α : ℝ) (cHat ct : S × A → ℝ)
    {μE μt : S × A → ℝ} (hμE : IsProbDist μE) (hμt : IsProbDist μt) :
    ∫ ω, ‖cuGradEst γ α cHat ct ω‖ ^ 2 ∂(cuGradPMF P μE μt).toMeasure ≤
      8 * α ^ 2 * (Fintype.card S * Fintype.card A : ℝ) * ‖WithLp.toLp 2 (ct - cHat)‖ ^ 2 +
        4 * (1 + γ ^ 2) / (1 - γ) ^ 2 + 4 := by
  rw [PMF.integral_eq_sum]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  set N : ℝ := Fintype.card S * Fintype.card A
  have hN : N ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hpw : ∀ ω : CUGradSample S A,
      ‖cuGradEst γ α cHat ct ω‖ ^ 2 ≤
        8 * α ^ 2 * N ^ 2 * (ct ω.sa - cHat ω.sa) ^ 2 + 4 +
          4 * (1 + γ ^ 2) / (1 - γ) ^ 2 := fun ω ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    simp_rw [cuGradEst_inl, cuGradEst_inr]
    have hc_block :
        ∑ sa : S × A,
            (N * (2 * α) * (if sa = ω.sa then ct ω.sa - cHat ω.sa else 0) +
              ((if sa = ω.saE then (1 : ℝ) else 0) - if sa = ω.saT then 1 else 0)) ^ 2 ≤
          8 * α ^ 2 * N ^ 2 * (ct ω.sa - cHat ω.sa) ^ 2 + 4 := by
      calc
        ∑ sa : S × A,
            (N * (2 * α) * (if sa = ω.sa then ct ω.sa - cHat ω.sa else 0) +
              ((if sa = ω.saE then (1 : ℝ) else 0) - if sa = ω.saT then 1 else 0)) ^ 2
          ≤ ∑ sa : S × A,
              (2 * (N * (2 * α) * (if sa = ω.sa then ct ω.sa - cHat ω.sa else 0)) ^ 2 +
                2 * ((if sa = ω.saE then (1 : ℝ) else 0) - if sa = ω.saT then 1 else 0) ^ 2) :=
            Finset.sum_le_sum fun sa _ ↦ by
              nlinarith [sq_nonneg
                (N * (2 * α) * (if sa = ω.sa then ct ω.sa - cHat ω.sa else 0) -
                  ((if sa = ω.saE then (1 : ℝ) else 0) - if sa = ω.saT then 1 else 0))]
        _ = 2 * (∑ sa : S × A,
              (N * (2 * α) * (if sa = ω.sa then ct ω.sa - cHat ω.sa else 0)) ^ 2) +
            2 * (∑ sa : S × A,
              ((if sa = ω.saE then (1 : ℝ) else 0) - if sa = ω.saT then 1 else 0) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * (4 * α ^ 2 * N ^ 2 * (ct ω.sa - cHat ω.sa) ^ 2) + 2 * 2 := by
            have h1 :
                ∑ sa : S × A,
                  (N * (2 * α) * (if sa = ω.sa then ct ω.sa - cHat ω.sa else 0)) ^ 2 =
                4 * α ^ 2 * N ^ 2 * (ct ω.sa - cHat ω.sa) ^ 2 := by
              have hterm : ∀ sa : S × A,
                  (N * (2 * α) * (if sa = ω.sa then ct ω.sa - cHat ω.sa else 0)) ^ 2 =
                  if sa = ω.sa then 4 * α ^ 2 * N ^ 2 * (ct ω.sa - cHat ω.sa) ^ 2 else 0 :=
                fun sa ↦ by split_ifs <;> ring
              simp_rw [hterm]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [h1]
            gcongr
            exact sum_sq_single_sub_single_le ω.saE ω.saT
        _ = 8 * α ^ 2 * N ^ 2 * (ct ω.sa - cHat ω.sa) ^ 2 + 4 := by ring
    have hu_block :
        ∑ s : S,
            ((1 / (1 - γ)) * (((if s = ω.saT.1 then (1 : ℝ) else 0) -
                if s = ω.sNextT then γ else 0) -
              ((if s = ω.saE.1 then (1 : ℝ) else 0) - if s = ω.sNextE then γ else 0))) ^ 2 ≤
          4 * (1 + γ ^ 2) / (1 - γ) ^ 2 := by
      have hfac :
          ∑ s : S,
              ((1 / (1 - γ)) * (((if s = ω.saT.1 then (1 : ℝ) else 0) -
                  if s = ω.sNextT then γ else 0) -
                ((if s = ω.saE.1 then (1 : ℝ) else 0) - if s = ω.sNextE then γ else 0))) ^ 2 =
            (∑ s : S,
              (((if s = ω.saT.1 then (1 : ℝ) else 0) - if s = ω.sNextT then γ else 0) -
                ((if s = ω.saE.1 then (1 : ℝ) else 0) - if s = ω.sNextE then γ else 0)) ^ 2) /
              (1 - γ) ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun s _ ↦ by field_simp [h1γ.ne']
      rw [hfac]
      have hsum_le :
          ∑ s : S,
              (((if s = ω.saT.1 then (1 : ℝ) else 0) - if s = ω.sNextT then γ else 0) -
                ((if s = ω.saE.1 then (1 : ℝ) else 0) - if s = ω.sNextE then γ else 0)) ^ 2 ≤
            4 * (1 + γ ^ 2) := by
        calc
          ∑ s : S,
              (((if s = ω.saT.1 then (1 : ℝ) else 0) - if s = ω.sNextT then γ else 0) -
                ((if s = ω.saE.1 then (1 : ℝ) else 0) - if s = ω.sNextE then γ else 0)) ^ 2
            ≤ ∑ s : S,
                (2 * ((if s = ω.saT.1 then (1 : ℝ) else 0) - if s = ω.sNextT then γ else 0) ^ 2 +
                  2 * ((if s = ω.saE.1 then (1 : ℝ) else 0) -
                    if s = ω.sNextE then γ else 0) ^ 2) :=
              Finset.sum_le_sum fun s _ ↦ by
                nlinarith [sq_nonneg
                  (((if s = ω.saT.1 then (1 : ℝ) else 0) - if s = ω.sNextT then γ else 0) +
                    ((if s = ω.saE.1 then (1 : ℝ) else 0) - if s = ω.sNextE then γ else 0))]
          _ = 2 * (∑ s : S,
                ((if s = ω.saT.1 then (1 : ℝ) else 0) - if s = ω.sNextT then γ else 0) ^ 2) +
              2 * (∑ s : S,
                ((if s = ω.saE.1 then (1 : ℝ) else 0) - if s = ω.sNextE then γ else 0) ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ 2 * (1 + γ ^ 2) + 2 * (1 + γ ^ 2) := by
              gcongr
              · exact sum_sq_single_sub_smul_single_le hγ₀.le ω.saT.1 ω.sNextT
              · exact sum_sq_single_sub_smul_single_le hγ₀.le ω.saE.1 ω.sNextE
          _ = 4 * (1 + γ ^ 2) := by ring
      exact div_le_div_of_nonneg_right hsum_le (sq_pos_of_pos h1γ).le
    linarith
  calc
    ∑ ω : CUGradSample S A, (cuGradPMF P μE μt ω).toReal • ‖cuGradEst γ α cHat ct ω‖ ^ 2
      ≤ ∑ ω : CUGradSample S A, cuGradWeight P μE μt ω *
          (8 * α ^ 2 * N ^ 2 * (ct ω.sa - cHat ω.sa) ^ 2 +
            (4 * (1 + γ ^ 2) / (1 - γ) ^ 2 + 4)) := by
        refine Finset.sum_le_sum fun ω _ ↦ ?_
        rw [smul_eq_mul, toReal_cuGradPMF_apply hP hμE hμt]
        exact mul_le_mul_of_nonneg_left (by linarith [hpw ω])
          ((isProbDist_cuGradWeight hP hμE hμt).nonneg ω)
    _ = (∑ ω : CUGradSample S A, cuGradWeight P μE μt ω *
          ((8 * α ^ 2 * N ^ 2 * (ct ω.sa - cHat ω.sa) ^ 2) * 1 * 1)) +
        (∑ ω : CUGradSample S A, cuGradWeight P μE μt ω) *
          (4 * (1 + γ ^ 2) / (1 - γ) ^ 2 + 4) := by
        simp_rw [mul_one, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = 8 * α ^ 2 * N * ‖WithLp.toLp 2 (ct - cHat)‖ ^ 2 +
          4 * (1 + γ ^ 2) / (1 - γ) ^ 2 + 4 := by
        rw [sum_cuGradWeight_factor P μE μt
            (fun sa ↦ 8 * α ^ 2 * N ^ 2 * (ct sa - cHat sa) ^ 2) (fun _ _ ↦ 1) (fun _ _ ↦ 1),
          sum_trans_eq_one hP hμt, sum_trans_eq_one hP hμE,
          (isProbDist_cuGradWeight hP hμE hμt).sum_eq_one, one_mul, mul_one, mul_one,
          EuclideanSpace.real_norm_sq_eq, ← Finset.mul_sum]
        have hcoeff : N⁻¹ * (8 * α ^ 2 * N ^ 2) = 8 * α ^ 2 * N := by field_simp [hN]
        simp only [Pi.sub_apply]
        rw [← mul_assoc, hcoeff]
        ring

/-- Repaired `lemma:cu_grad`: `cuGradEst` is a $(v^{(c,u)}, \|\cdot\|_2)$-bounded estimator of
`lagrangianGradCU` with
$v^{(c,u)} = 64\alpha^2 (|S||A|)^2 + \frac{4(1+\gamma^2)}{(1-\gamma)^2} + 8$. -/
theorem isBoundedEstimator_cuGradEst [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (α : ℝ)
    {cHat ct : S × A → ℝ} (hcHat : cHat ∈ Metric.closedBall 0 1)
    (hct : ct ∈ Metric.closedBall 0 1)
    {μE μt : S × A → ℝ} (hμE : IsProbDist μE) (hμt : IsProbDist μt) :
    IsBoundedEstimator (cuGradPMF P μE μt).toMeasure
      (cuGradEst γ α cHat ct) (lagrangianGradCU P γ α cHat μE ct μt)
      (cuVarBound S A γ α) := by
  rw [isBoundedEstimator_iff]
  refine ⟨inferInstance, Integrable.of_finite, Integrable.of_finite,
    integral_cuGradEst hP (ne_of_lt hγ₁) α cHat ct hμE hμt, ?_⟩
  have hbase := integral_norm_sq_cuGradEst_le hP hγ₀ hγ₁ α cHat ct hμE hμt
  have hcHat1 : ∀ sa : S × A, |cHat sa| ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hcHat
    simpa [Real.norm_eq_abs] using hcHat
  have hct1 : ∀ sa : S × A, |ct sa| ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hct
    simpa [Real.norm_eq_abs] using hct
  have hdiff_sq : ‖WithLp.toLp 2 (ct - cHat)‖ ^ 2 ≤
      4 * (Fintype.card S * Fintype.card A : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ sa : S × A, (ct sa - cHat sa) ^ 2 ≤ ∑ _sa : S × A, (4 : ℝ) :=
        Finset.sum_le_sum fun sa _ ↦ by
          have habs : |ct sa - cHat sa| ≤ 2 :=
            (abs_sub _ _).trans (by linarith [hct1 sa, hcHat1 sa])
          nlinarith [sq_abs (ct sa - cHat sa), abs_nonneg (ct sa - cHat sa)]
      _ = 4 * (Fintype.card S * Fintype.card A : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
        ring
  have hmul := mul_le_mul_of_nonneg_left hdiff_sq (show 0 ≤ 8 * α ^ 2 *
    (Fintype.card S * Fintype.card A : ℝ) by positivity)
  have hnn : 0 ≤ α ^ 2 * (Fintype.card S * Fintype.card A : ℝ) ^ 2 := by positivity
  rw [cuVarBound_def]
  linarith

/-- Concrete counterexample to the paper's stated second-moment bound `cuVarBoundPaper` in
`lemma:cu_grad`: on a $3$-state, $2$-action stochastic MDP with strictly positive initial
distribution $\nu_0$, genuine expert occupancy measure
$\mu_{\pi_E} = \mathrm{occupancyMeasure}(P, \nu_0, \gamma, \pi_E)$, $\gamma = 1/2$, $\alpha = 10$,
and $c_t, \hat{c} \in \mathbb{B}_1^6$, the second moment exceeds `cuVarBoundPaper`. -/
theorem not_isBoundedEstimator_cuGradEst_paperBound :
    ∃ (P : Fin 3 → Fin 2 → Fin 3 → ℝ) (ν₀ : Fin 3 → ℝ) (πE : Matrix (Fin 3) (Fin 2) ℝ)
      (γ α : ℝ) (cHat ct : Fin 3 × Fin 2 → ℝ),
      IsMDPTransitionKernel P ∧ IsProbDist ν₀ ∧ (∀ s, 0 < ν₀ s) ∧
      0 < γ ∧ γ < 1 ∧ 0 ≤ α ∧ IsStochasticMatrix πE ∧
      cHat ∈ Metric.closedBall 0 1 ∧ ct ∈ Metric.closedBall 0 1 ∧
      IsProbDist (occupancyMeasure P ν₀ γ πE) ∧
      ¬ IsBoundedEstimator
        (cuGradPMF P (occupancyMeasure P ν₀ γ πE) (occupancyMeasure P ν₀ γ πE)).toMeasure
        (cuGradEst γ α cHat ct)
        (lagrangianGradCU P γ α cHat (occupancyMeasure P ν₀ γ πE) ct
          (occupancyMeasure P ν₀ γ πE))
        (cuVarBoundPaper (Fin 3) (Fin 2) γ α) := by
  let P : Fin 3 → Fin 2 → Fin 3 → ℝ := fun _ _ _ ↦ 1 / 3
  let ν₀ : Fin 3 → ℝ := fun _ ↦ 1 / 3
  let πE : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  let cHat : Fin 3 × Fin 2 → ℝ := fun _ ↦ -1
  let ct : Fin 3 × Fin 2 → ℝ := fun _ ↦ 1
  set μE : Fin 3 × Fin 2 → ℝ := occupancyMeasure P ν₀ (1 / 2) πE
  have hP : IsMDPTransitionKernel P := by
    rw [isMDPTransitionKernel_iff]
    exact fun _ ↦ ⟨fun _ _ ↦ by norm_num [P], fun _ ↦ by simp [P]⟩
  have hν₀ : IsProbDist ν₀ := by
    rw [isProbDist_iff]; exact ⟨fun _ ↦ by norm_num [ν₀], by simp [ν₀]⟩
  have hπE : IsStochasticMatrix πE := ⟨fun _ _ ↦ by norm_num [πE], fun _ ↦ by simp [πE]⟩
  have hstep : (mdpPolicyTransitionMatrix P πE)ᵀ *ᵥ ν₀ = ν₀ := by
    ext s
    simp only [mulVec, dotProduct, transpose_apply, mdpPolicyTransitionMatrix_apply,
      P, πE, ν₀, of_apply, Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num
  have hpow : ∀ t : ℕ, ((mdpPolicyTransitionMatrix P πE)ᵀ ^ t) *ᵥ ν₀ = ν₀ := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', ← mulVec_mulVec, ih, hstep]
  have hμE_eq : μE = fun _ ↦ 1 / 6 := by
    ext ⟨s, a⟩; dsimp only [μE]; rw [occupancyMeasure_apply]; simp_rw [hpow]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    simp only [ν₀, πE, of_apply]; norm_num
  have hμE : IsProbDist μE := by
    rw [hμE_eq, isProbDist_iff]; exact ⟨fun _ ↦ by norm_num, by simp⟩
  have hcHat : cHat ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro _; simp [cHat]
  have hct : ct ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro _; simp [ct]
  refine ⟨P, ν₀, πE, 1 / 2, 10, cHat, ct, hP, hν₀, fun _ ↦ by norm_num [ν₀],
    by norm_num, by norm_num, by norm_num, hπE, hcHat, hct, hμE, ?_⟩
  rw [isBoundedEstimator_iff]
  rintro ⟨_, _, _, _, hbd⟩
  rw [PMF.integral_eq_sum] at hbd
  have hlb : ∀ ω : CUGradSample (Fin 3) (Fin 2),
      (57121 : ℝ) ≤ ‖cuGradEst (1 / 2) 10 cHat ct ω‖ ^ 2 := fun ω ↦ by
    have hcoord : (cuGradEst (1 / 2) 10 cHat ct ω (Sum.inl ω.sa)) ^ 2 ≤
        ‖cuGradEst (1 / 2) 10 cHat ct ω‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (Sum.inl ω.sa))
    have hval : (239 : ℝ) ≤ cuGradEst (1 / 2) 10 cHat ct ω (Sum.inl ω.sa) := by
      rw [cuGradEst_inl]; simp only [↓reduceIte, cHat, ct, Fintype.card_fin]
      split_ifs <;> norm_num
    nlinarith
  have htot : ∑ ω : CUGradSample (Fin 3) (Fin 2), (cuGradPMF P μE μE ω).toReal = 1 := by
    simp_rw [toReal_cuGradPMF_apply hP hμE hμE]
    exact (isProbDist_cuGradWeight hP hμE hμE).sum_eq_one
  have hsum_lb : (57121 : ℝ) ≤ ∑ ω : CUGradSample (Fin 3) (Fin 2),
      (cuGradPMF P μE μE ω).toReal • ‖cuGradEst (1 / 2) 10 cHat ct ω‖ ^ 2 := by
    calc
      (57121 : ℝ) = (∑ ω : CUGradSample (Fin 3) (Fin 2),
          (cuGradPMF P μE μE ω).toReal) * 57121 := by rw [htot, one_mul]
      _ = ∑ ω : CUGradSample (Fin 3) (Fin 2), (cuGradPMF P μE μE ω).toReal * 57121 :=
        Finset.sum_mul _ _ _
      _ ≤ ∑ ω : CUGradSample (Fin 3) (Fin 2),
          (cuGradPMF P μE μE ω).toReal • ‖cuGradEst (1 / 2) 10 cHat ct ω‖ ^ 2 :=
        Finset.sum_le_sum fun ω _ ↦ by
          rw [smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hlb ω) ENNReal.toReal_nonneg
  have hpaper : cuVarBoundPaper (Fin 3) (Fin 2) (1 / 2) 10 = 38428 := by
    rw [cuVarBoundPaper_def]; norm_num
  linarith

end PrimalCUGradientEstimator

section DualMuGradientEstimator

variable {S A : Type*}

/-- Finite discrete sample space for the dual $\mu$ oracle gradient estimator (`eq:mu_grad`),
bundling $(s, a) \sim \mathrm{Unif}(S \times A)$ and $s' \sim P(\cdot \mid s, a)$. -/
@[ext]
structure MuGradSample (S A : Type*) where
  /-- Uniformly sampled state-action pair $(s, a)$. -/
  sa : S × A
  /-- Next state $s'$ sampled from $P(\cdot \mid s, a)$. -/
  sNext : S

/-- Discrete measurable space on `MuGradSample S A`. -/
instance instMeasurableSpaceMuGradSample (S A : Type*) : MeasurableSpace (MuGradSample S A) := ⊤

/-- Discrete measurable-singleton instance on `MuGradSample S A`. -/
instance instDiscreteMeasurableSpaceMuGradSample (S A : Type*) :
    DiscreteMeasurableSpace (MuGradSample S A) := ⟨fun _ ↦ trivial⟩

/-- Equivalence between `MuGradSample S A` and `(S × A) × S`. -/
def muGradSampleEquiv (S A : Type*) : MuGradSample S A ≃ (S × A) × S where
  toFun ω := (ω.sa, ω.sNext)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite enumeration of `MuGradSample S A` induced by `muGradSampleEquiv`. -/
instance instFintypeMuGradSample [Fintype S] [Fintype A] : Fintype (MuGradSample S A) :=
  Fintype.ofEquiv _ (muGradSampleEquiv S A).symm

/-- Nonemptiness of `MuGradSample S A` when `S` and `A` are nonempty. -/
instance instNonemptyMuGradSample [Nonempty S] [Nonempty A] : Nonempty (MuGradSample S A) :=
  ⟨⟨(Classical.arbitrary S, Classical.arbitrary A), Classical.arbitrary S⟩⟩

private def muGradWeight [Fintype S] [Fintype A] (P : S → A → S → ℝ)
    (ω : MuGradSample S A) : ℝ :=
  (Fintype.card S * Fintype.card A : ℝ)⁻¹ * P ω.sa.1 ω.sa.2 ω.sNext

private lemma sum_muGradSample [Fintype S] [Fintype A] {E : Type*} [AddCommMonoid E]
    (f : MuGradSample S A → E) :
    ∑ ω : MuGradSample S A, f ω = ∑ sa : S × A, ∑ sNext : S, f ⟨sa, sNext⟩ := by
  rw [← (muGradSampleEquiv S A).symm.sum_comp]
  simp only [muGradSampleEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]

private lemma isProbDist_muGradWeight [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) :
    IsProbDist (muGradWeight P) := by
  rw [isProbDist_iff]
  have hP' := (isMDPTransitionKernel_iff).mp hP
  refine ⟨fun ω ↦ mul_nonneg (inv_nonneg.mpr (by positivity)) ((hP' ω.sa.2).1 ω.sa.1 ω.sNext), ?_⟩
  rw [sum_muGradSample]
  have hPsum : ∀ s a, ∑ sNext : S, P s a sNext = 1 := fun s a ↦ (hP' a).2 s
  have hcard : (Fintype.card S * Fintype.card A : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simp only [muGradWeight, ← Finset.mul_sum, hPsum, mul_one]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
    mul_inv_cancel₀ hcard]

/-- Sampling distribution of the dual $\mu$ gradient oracle (`eq:mu_grad`). Outside valid MDP
kernels it falls back to the uniform PMF so `(muGradPMF P).toMeasure` is always a probability
measure. -/
def muGradPMF [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (P : S → A → S → ℝ) : PMF (MuGradSample S A) := by
  classical
  exact if h : IsMDPTransitionKernel P then
    (isProbDist_muGradWeight h).toPMF
  else
    (isProbDist_uniform (MuGradSample S A)).toPMF

/-- Pointwise probability mass of `muGradPMF` under a valid MDP transition kernel. -/
theorem toReal_muGradPMF_apply [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (ω : MuGradSample S A) :
    (muGradPMF P ω).toReal =
      (Fintype.card S * Fintype.card A : ℝ)⁻¹ * P ω.sa.1 ω.sa.2 ω.sNext := by
  rw [muGradPMF]; split_ifs
  rw [IsProbDist.toReal_toPMF_apply, muGradWeight]

/-- Dual $\mu$ stochastic gradient estimator $\tilde{g}^\mu((c_t, u_t), \mu_t)$ (`eq:mu_grad`). -/
def muGradEst [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    (γ : ℝ) (ct : S × A → ℝ) (ut : S → ℝ) (ω : MuGradSample S A) : S × A → ℝ :=
  (Fintype.card S * Fintype.card A : ℝ) •
    (ct ω.sa • Pi.single ω.sa (1 : ℝ) -
      (1 / (1 - γ)) • (ut ω.sa.1 • Pi.single ω.sa (1 : ℝ) -
        γ • ut ω.sNext • Pi.single ω.sa (1 : ℝ)))

/-- Definitional unfolding of `muGradEst`. -/
theorem muGradEst_def [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    (γ : ℝ) (ct : S × A → ℝ) (ut : S → ℝ) (ω : MuGradSample S A) :
    muGradEst γ ct ut ω =
      (Fintype.card S * Fintype.card A : ℝ) •
        (ct ω.sa • Pi.single ω.sa (1 : ℝ) -
          (1 / (1 - γ)) • (ut ω.sa.1 • Pi.single ω.sa (1 : ℝ) -
            γ • ut ω.sNext • Pi.single ω.sa (1 : ℝ))) := by rfl

private lemma muGradEst_apply [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    (γ : ℝ) (ct : S × A → ℝ) (ut : S → ℝ) (ω : MuGradSample S A) (sa' : S × A) :
    muGradEst γ ct ut ω sa' =
      if sa' = ω.sa then
        (Fintype.card S * Fintype.card A : ℝ) *
          (ct ω.sa - (ut ω.sa.1 - γ * ut ω.sNext) / (1 - γ))
      else 0 := by
  rw [muGradEst_def]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> ring

/-- Maximum-entry bound $z^\mu = \frac{2|S||A|}{1-\gamma}$ for the dual $\mu$ gradient estimator
(`lemma:mu_grad`). -/
def muMaxBound (S A : Type*) [Fintype S] [Fintype A] (γ : ℝ) : ℝ :=
  2 * (Fintype.card S * Fintype.card A : ℝ) / (1 - γ)

/-- Definitional unfolding of `muMaxBound`. -/
theorem muMaxBound_def (S A : Type*) [Fintype S] [Fintype A] (γ : ℝ) :
    muMaxBound S A γ = 2 * (Fintype.card S * Fintype.card A : ℝ) / (1 - γ) := by rfl

/-- Local-norm second-moment bound $v^\mu = |S||A|(2 + \frac{4(1+\gamma^2)}{(1-\gamma)^2})$ for
the dual $\mu$ gradient estimator (`lemma:mu_grad`). -/
def muVarBound (S A : Type*) [Fintype S] [Fintype A] (γ : ℝ) : ℝ :=
  (Fintype.card S * Fintype.card A : ℝ) * (2 + 4 * (1 + γ ^ 2) / (1 - γ) ^ 2)

/-- Definitional unfolding of `muVarBound`. -/
theorem muVarBound_def (S A : Type*) [Fintype S] [Fintype A] (γ : ℝ) :
    muVarBound S A γ =
      (Fintype.card S * Fintype.card A : ℝ) * (2 + 4 * (1 + γ ^ 2) / (1 - γ) ^ 2) := by rfl

/-- Strict positivity of the dual local-norm variance bound `muVarBound` on nonempty state and
action spaces. -/
theorem muVarBound_pos [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] (γ : ℝ) :
    0 < muVarBound S A γ := by
  rw [muVarBound_def]
  have hN : (0 : ℝ) < Fintype.card S * Fintype.card A :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have h2 : 0 ≤ 4 * (1 + γ ^ 2) / (1 - γ) ^ 2 := by positivity
  nlinarith

/-- Unbiasedness of the dual $\mu$ gradient estimator (`lemma:mu_grad`). -/
theorem integral_muGradEst [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {γ : ℝ} (hγ : γ ≠ 1) (ct : S × A → ℝ) (ut : S → ℝ) :
    ∫ ω, muGradEst γ ct ut ω ∂(muGradPMF P).toMeasure = lagrangianGradMu P γ ct ut := by
  rw [PMF.integral_eq_sum]
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  have hP' := (isMDPTransitionKernel_iff).mp hP
  have hPsum : ∀ sa : S × A, ∑ s' : S, P sa.1 sa.2 s' = 1 := fun sa ↦ (hP' sa.2).2 sa.1
  have hcard : (Fintype.card S * Fintype.card A : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  ext sa₀
  rw [show (∑ ω : MuGradSample S A, (muGradPMF P ω).toReal • muGradEst γ ct ut ω) sa₀ =
      ∑ ω : MuGradSample S A, (muGradPMF P ω).toReal * muGradEst γ ct ut ω sa₀ by
    simp [Finset.sum_apply]]
  simp_rw [toReal_muGradPMF_apply hP, muGradEst_apply]
  rw [sum_muGradSample]
  have hite : ∀ sa : S × A,
      ∑ sNext : S,
        ((Fintype.card S * Fintype.card A : ℝ)⁻¹ * P sa.1 sa.2 sNext) *
          (if sa₀ = sa then
            (Fintype.card S * Fintype.card A : ℝ) *
              (ct sa - (ut sa.1 - γ * ut sNext) / (1 - γ))
          else 0) =
      if sa₀ = sa then
        ∑ sNext : S, P sa.1 sa.2 sNext * (ct sa - (ut sa.1 - γ * ut sNext) / (1 - γ))
      else 0 := fun sa ↦ by
    split_ifs
    · exact Finset.sum_congr rfl fun sNext _ ↦ by field_simp [hcard]
    · simp
  simp_rw [hite]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, lagrangianGradMu_apply, mulVec,
    dotProduct, transpose_apply, mdpNormFlowMatrix_apply]
  have hrhs :
      ∑ s' : S, (((if s' = sa₀.1 then (1 : ℝ) else 0) - γ * P sa₀.1 sa₀.2 s') / (1 - γ)) *
          ut s' =
        (ut sa₀.1 - γ * ∑ s' : S, P sa₀.1 sa₀.2 s' * ut s') / (1 - γ) := by
    have h1 : ∑ s' : S, (if s' = sa₀.1 then (1 : ℝ) else 0) * ut s' / (1 - γ) =
        ut sa₀.1 / (1 - γ) := by
      have hterm : ∀ s' : S, (if s' = sa₀.1 then (1 : ℝ) else 0) * ut s' / (1 - γ) =
          if s' = sa₀.1 then ut s' / (1 - γ) else 0 := fun s' ↦ by split_ifs <;> ring
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h2 : ∑ s' : S, (γ * P sa₀.1 sa₀.2 s' * ut s') / (1 - γ) =
        (γ * ∑ s' : S, P sa₀.1 sa₀.2 s' * ut s') / (1 - γ) := by
      rw [← Finset.sum_div, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun s' _ ↦ by ring
    rw [sub_div, ← h1, ← h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s' _ ↦ by ring
  rw [hrhs]
  have hlhs :
      (1 - γ) * ∑ sNext : S, P sa₀.1 sa₀.2 sNext *
          (ct sa₀ - (ut sa₀.1 - γ * ut sNext) / (1 - γ)) =
        (1 - γ) * (ct sa₀ - (ut sa₀.1 - γ * ∑ s' : S, P sa₀.1 sa₀.2 s' * ut s') / (1 - γ)) := by
    calc
      (1 - γ) * ∑ sNext : S, P sa₀.1 sa₀.2 sNext *
          (ct sa₀ - (ut sa₀.1 - γ * ut sNext) / (1 - γ))
        = ∑ sNext : S, P sa₀.1 sa₀.2 sNext *
            ((1 - γ) * ct sa₀ - (ut sa₀.1 - γ * ut sNext)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun sNext _ ↦ ?_
          field_simp [h1γ]
      _ = ((1 - γ) * ct sa₀ - ut sa₀.1) * (∑ sNext : S, P sa₀.1 sa₀.2 sNext) +
            γ * ∑ sNext : S, P sa₀.1 sa₀.2 sNext * ut sNext := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun sNext _ ↦ by ring
      _ = (1 - γ) *
            (ct sa₀ - (ut sa₀.1 - γ * ∑ s' : S, P sa₀.1 sa₀.2 s' * ut s') / (1 - γ)) := by
          rw [hPsum, mul_one]
          field_simp [h1γ]
          ring
  exact mul_left_cancel₀ h1γ hlhs

/-- Pointwise $\ell_\infty$ bound on the dual $\mu$ gradient estimator (`lemma:mu_grad`). -/
theorem norm_muGradEst_le [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {ct : S × A → ℝ} (hct : ct ∈ Metric.closedBall 0 1)
    {ut : S → ℝ} (hut : ut ∈ Metric.closedBall 0 1) (ω : MuGradSample S A) :
    ‖muGradEst γ ct ut ω‖ ≤ muMaxBound S A γ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hN : 0 ≤ (Fintype.card S * Fintype.card A : ℝ) := by positivity
  have hbd_nn : 0 ≤ muMaxBound S A γ := by rw [muMaxBound_def]; positivity
  rw [pi_norm_le_iff_of_nonneg hbd_nn]
  intro sa'
  rw [Real.norm_eq_abs, muGradEst_apply]
  split_ifs
  · have hct1 : |ct ω.sa| ≤ 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hct
      simpa [Real.norm_eq_abs] using hct ω.sa
    have hut1 : ∀ s : S, |ut s| ≤ 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hut
      simpa [Real.norm_eq_abs] using hut
    rw [abs_mul, abs_of_nonneg hN, muMaxBound_def]
    have hinner : |ct ω.sa - (ut ω.sa.1 - γ * ut ω.sNext) / (1 - γ)| ≤ 2 / (1 - γ) := by
      calc
        |ct ω.sa - (ut ω.sa.1 - γ * ut ω.sNext) / (1 - γ)|
          ≤ |ct ω.sa| + |(ut ω.sa.1 - γ * ut ω.sNext) / (1 - γ)| := abs_sub _ _
        _ = |ct ω.sa| + |ut ω.sa.1 - γ * ut ω.sNext| / (1 - γ) := by
          rw [abs_div, abs_of_pos h1γ]
        _ ≤ 1 + (|ut ω.sa.1| + |γ * ut ω.sNext|) / (1 - γ) := by gcongr; exact abs_sub _ _
        _ ≤ 1 + (1 + γ) / (1 - γ) := by
          gcongr
          · exact hut1 ω.sa.1
          · rw [abs_mul, abs_of_pos hγ₀]; nlinarith [hut1 ω.sNext]
        _ = 2 / (1 - γ) := by field_simp [h1γ.ne']; ring
    calc
      (Fintype.card S * Fintype.card A : ℝ) *
          |ct ω.sa - (ut ω.sa.1 - γ * ut ω.sNext) / (1 - γ)|
        ≤ (Fintype.card S * Fintype.card A : ℝ) * (2 / (1 - γ)) :=
          mul_le_mul_of_nonneg_left hinner hN
      _ = 2 * (Fintype.card S * Fintype.card A : ℝ) / (1 - γ) := by ring
  · simpa using hbd_nn

/-- `lemma:mu_grad`: `muGradEst` is a $(z^\mu, v^\mu, \|\cdot\|_\Delta)$-bounded estimator of
`lagrangianGradMu`. -/
theorem isSimplexBoundedEstimator_muGradEst [DecidableEq S] [DecidableEq A] [Fintype S]
    [Fintype A] [Nonempty S] [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {ct : S × A → ℝ} (hct : ct ∈ Metric.closedBall 0 1)
    {ut : S → ℝ} (hut : ut ∈ Metric.closedBall 0 1) :
    IsSimplexBoundedEstimator (muGradPMF P).toMeasure (muGradEst γ ct ut)
      (lagrangianGradMu P γ ct ut) (muMaxBound S A γ) (muVarBound S A γ) := by
  rw [isSimplexBoundedEstimator_iff]
  refine ⟨inferInstance, Integrable.of_finite,
    integral_muGradEst hP (ne_of_lt hγ₁) ct ut,
    Filter.Eventually.of_forall (norm_muGradEst_le hγ₀ hγ₁ hct hut), fun w hw ↦ ?_⟩
  refine ⟨Integrable.of_finite, ?_⟩
  rw [PMF.integral_eq_sum]
  set N : ℝ := Fintype.card S * Fintype.card A
  have hN : N ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hP' := (isMDPTransitionKernel_iff).mp hP
  have hPsum : ∀ sa : S × A, ∑ s' : S, P sa.1 sa.2 s' = 1 := fun sa ↦ (hP' sa.2).2 sa.1
  have hct1 : ∀ sa : S × A, (ct sa) ^ 2 ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hct
    intro sa
    have h := hct sa; rw [Real.norm_eq_abs] at h
    nlinarith [sq_abs (ct sa), abs_nonneg (ct sa)]
  have hut1 : ∀ s : S, (ut s) ^ 2 ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hut
    intro s
    have h := hut s; rw [Real.norm_eq_abs] at h
    nlinarith [sq_abs (ut s), abs_nonneg (ut s)]
  have hloc : ∀ ω : MuGradSample S A,
      simplexLocalNormSq w (muGradEst γ ct ut ω) ≤
        N ^ 2 * w ω.sa * (2 + 4 * (1 + γ ^ 2) / (1 - γ) ^ 2) := fun ω ↦ by
    rw [simplexLocalNormSq_apply]
    have hsum :
        ∑ sa' : S × A, w sa' * (muGradEst γ ct ut ω sa') ^ 2 =
          w ω.sa * (N * (ct ω.sa - (ut ω.sa.1 - γ * ut ω.sNext) / (1 - γ))) ^ 2 := by
      have hterm : ∀ sa' : S × A,
          w sa' * (muGradEst γ ct ut ω sa') ^ 2 =
            if sa' = ω.sa then
              w sa' * (N * (ct ω.sa - (ut ω.sa.1 - γ * ut ω.sNext) / (1 - γ))) ^ 2
            else 0 := fun sa' ↦ by rw [muGradEst_apply]; split_ifs <;> ring
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    have hsq :
        (ct ω.sa - (ut ω.sa.1 - γ * ut ω.sNext) / (1 - γ)) ^ 2 ≤
          2 + 4 * (1 + γ ^ 2) / (1 - γ) ^ 2 := by
      have h1 :
          (ct ω.sa - (ut ω.sa.1 - γ * ut ω.sNext) / (1 - γ)) ^ 2 ≤
            2 * (ct ω.sa) ^ 2 + 2 * ((ut ω.sa.1 - γ * ut ω.sNext) / (1 - γ)) ^ 2 := by
        nlinarith [sq_nonneg (ct ω.sa + (ut ω.sa.1 - γ * ut ω.sNext) / (1 - γ))]
      have h2 :
          2 * ((ut ω.sa.1 - γ * ut ω.sNext) / (1 - γ)) ^ 2 ≤
            4 * ((ut ω.sa.1) ^ 2 + γ ^ 2 * (ut ω.sNext) ^ 2) / (1 - γ) ^ 2 := by
        rw [div_pow, mul_div_assoc']
        exact div_le_div_of_nonneg_right
          (by nlinarith [sq_nonneg (ut ω.sa.1 + γ * ut ω.sNext)]) (sq_nonneg _)
      have h3 : 4 * ((ut ω.sa.1) ^ 2 + γ ^ 2 * (ut ω.sNext) ^ 2) / (1 - γ) ^ 2 ≤
          4 * (1 + γ ^ 2) / (1 - γ) ^ 2 := by
        have h3' : (ut ω.sa.1) ^ 2 + γ ^ 2 * (ut ω.sNext) ^ 2 ≤ 1 + γ ^ 2 := by
          nlinarith [hut1 ω.sa.1, hut1 ω.sNext, sq_nonneg γ]
        gcongr
      linarith [hct1 ω.sa]
    have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg (sq_nonneg N) (hw.nonneg ω.sa))
    linarith [show w ω.sa * (N * (ct ω.sa - (ut ω.sa.1 - γ * ut ω.sNext) / (1 - γ))) ^ 2 =
      N ^ 2 * w ω.sa * (ct ω.sa - (ut ω.sa.1 - γ * ut ω.sNext) / (1 - γ)) ^ 2 by ring]
  calc
    ∑ ω : MuGradSample S A,
        (muGradPMF P ω).toReal • simplexLocalNormSq w (muGradEst γ ct ut ω)
      ≤ ∑ ω : MuGradSample S A,
        (muGradPMF P ω).toReal * (N ^ 2 * w ω.sa * (2 + 4 * (1 + γ ^ 2) / (1 - γ) ^ 2)) :=
        Finset.sum_le_sum fun ω _ ↦ by
          rw [smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hloc ω) ENNReal.toReal_nonneg
    _ = muVarBound S A γ := by
        simp_rw [toReal_muGradPMF_apply hP]
        rw [sum_muGradSample, muVarBound_def]
        have hfac :
            ∑ sa : S × A, ∑ sNext : S,
              (N⁻¹ * P sa.1 sa.2 sNext) *
                (N ^ 2 * w sa * (2 + 4 * (1 + γ ^ 2) / (1 - γ) ^ 2)) =
              N * (2 + 4 * (1 + γ ^ 2) / (1 - γ) ^ 2) *
                ∑ sa : S × A, w sa * ∑ sNext : S, P sa.1 sa.2 sNext := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun sa _ ↦ Finset.sum_congr rfl fun sNext _ ↦ ?_
          field_simp [hN]
        rw [hfac]
        simp_rw [hPsum, mul_one, hw.sum_eq_one, mul_one]
        rfl

/-- Comparison $z^\mu \le 2 v^\mu / \epsilon$ for $\gamma, \epsilon \in (0, 1)$, verifying the
maximum-entry threshold required by stochastic mirror-descent convergence. -/
theorem muMaxBound_le_two_mul_muVarBound_div [Fintype S] [Fintype A]
    {γ ε : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    muMaxBound S A γ ≤ 2 * muVarBound S A γ / ε := by
  rw [muMaxBound_def, muVarBound_def]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h1 : 1 / (1 - γ) ≤ 2 + 4 * (1 + γ ^ 2) / (1 - γ) ^ 2 := by
    have hle : 1 / (1 - γ) ≤ 1 / (1 - γ) ^ 2 := by
      rw [div_le_div_iff₀ h1γ (sq_pos_of_pos h1γ)]; nlinarith
    have h4 : 1 / (1 - γ) ^ 2 ≤ 4 * (1 + γ ^ 2) / (1 - γ) ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg γ]) (sq_nonneg _)
    linarith
  have h2 : 2 * (Fintype.card S * Fintype.card A : ℝ) / (1 - γ) ≤
      2 * ((Fintype.card S * Fintype.card A : ℝ) * (2 + 4 * (1 + γ ^ 2) / (1 - γ) ^ 2)) := by
    have hmul := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ 2 * (Fintype.card S * Fintype.card A : ℝ) by positivity)
    linarith [show 2 * (Fintype.card S * Fintype.card A : ℝ) * (1 / (1 - γ)) =
      2 * (Fintype.card S * Fintype.card A : ℝ) / (1 - γ) by ring]
  have hpos : 0 ≤ 2 * ((Fintype.card S * Fintype.card A : ℝ) *
      (2 + 4 * (1 + γ ^ 2) / (1 - γ) ^ 2)) := by positivity
  have hdiv :
      2 * ((Fintype.card S * Fintype.card A : ℝ) * (2 + 4 * (1 + γ ^ 2) / (1 - γ) ^ 2)) ≤
        2 * ((Fintype.card S * Fintype.card A : ℝ) *
          (2 + 4 * (1 + γ ^ 2) / (1 - γ) ^ 2)) / ε := by
    rw [le_div_iff₀ hε₀]; nlinarith
  exact h2.trans hdiv

/-- Dual estimator boundedness under the $2 v^\mu / \epsilon$ maximum-entry threshold. -/
theorem isSimplexBoundedEstimator_muGradEst_div_eps [DecidableEq S] [DecidableEq A] [Fintype S]
    [Fintype A] [Nonempty S] [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {γ ε : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {ct : S × A → ℝ} (hct : ct ∈ Metric.closedBall 0 1)
    {ut : S → ℝ} (hut : ut ∈ Metric.closedBall 0 1) :
    IsSimplexBoundedEstimator (muGradPMF P).toMeasure (muGradEst γ ct ut)
      (lagrangianGradMu P γ ct ut) (2 * muVarBound S A γ / ε) (muVarBound S A γ) := by
  have h := isSimplexBoundedEstimator_muGradEst hP hγ₀ hγ₁ hct hut
  rw [isSimplexBoundedEstimator_iff] at h ⊢
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
  filter_upwards [h.2.2.2.1] with ω hω
  exact hω.trans (muMaxBound_le_two_mul_muVarBound_div hγ₀ hγ₁ hε₀ hε₁)

end DualMuGradientEstimator

section JointOracleKernel

variable {S A : Type*}

/-- Joint finite discrete sample space for one iteration of the RLfD oracle, combining an
independent primal sample `cu : CUGradSample S A` and dual sample `mu : MuGradSample S A`. -/
@[ext]
structure RLfDSample (S A : Type*) where
  /-- Primal $(c, u)$ gradient oracle sample. -/
  cu : CUGradSample S A
  /-- Dual $\mu$ gradient oracle sample. -/
  mu : MuGradSample S A

/-- Discrete measurable space on `RLfDSample S A`. -/
instance instMeasurableSpaceRLfDSample (S A : Type*) : MeasurableSpace (RLfDSample S A) := ⊤

/-- Discrete measurable-singleton instance on `RLfDSample S A`. -/
instance instDiscreteMeasurableSpaceRLfDSample (S A : Type*) :
    DiscreteMeasurableSpace (RLfDSample S A) := ⟨fun _ ↦ trivial⟩

/-- Equivalence between `RLfDSample S A` and `CUGradSample S A × MuGradSample S A`. -/
def rlfdSampleEquiv (S A : Type*) :
    RLfDSample S A ≃ CUGradSample S A × MuGradSample S A where
  toFun ω := (ω.cu, ω.mu)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite enumeration of `RLfDSample S A` induced by `rlfdSampleEquiv`. -/
instance instFintypeRLfDSample [Fintype S] [Fintype A] : Fintype (RLfDSample S A) :=
  Fintype.ofEquiv _ (rlfdSampleEquiv S A).symm

/-- Nonemptiness of `RLfDSample S A` when `S` and `A` are nonempty. -/
instance instNonemptyRLfDSample [Nonempty S] [Nonempty A] : Nonempty (RLfDSample S A) :=
  ⟨⟨Classical.arbitrary _, Classical.arbitrary _⟩⟩

private lemma sum_rlfdSample [Fintype S] [Fintype A] {E : Type*} [AddCommMonoid E]
    (f : RLfDSample S A → E) :
    ∑ ω : RLfDSample S A, f ω =
      ∑ ωcu : CUGradSample S A, ∑ ωmu : MuGradSample S A, f ⟨ωcu, ωmu⟩ := by
  rw [← (rlfdSampleEquiv S A).symm.sum_comp]
  simp only [rlfdSampleEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]

private lemma sum_pmf_eq_one {X : Type*} [Fintype X] (p : PMF X) : ∑ x : X, p x = 1 := by
  simpa [tsum_fintype] using p.tsum_coe

private lemma sum_toReal_pmf_eq_one {X : Type*} [Fintype X] (p : PMF X) :
    ∑ x : X, (p x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x), sum_pmf_eq_one, ENNReal.toReal_one]

private lemma sum_prod_pmf_eq_one [Fintype S] [Fintype A]
    (p : PMF (CUGradSample S A)) (q : PMF (MuGradSample S A)) :
    ∑ ω : RLfDSample S A, p ω.cu * q ω.mu = 1 := by
  rw [sum_rlfdSample]
  simp_rw [← Finset.mul_sum, sum_pmf_eq_one, mul_one, sum_pmf_eq_one]

/-- Product PMF on `RLfDSample S A` sampling `ω.cu ~ cuGradPMF P μE (WithLp.ofLp z.snd)` and
`ω.mu ~ muGradPMF P` independently. -/
def rlfdOraclePMF [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (P : S → A → S → ℝ) (μE : S × A → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A))) :
    PMF (RLfDSample S A) :=
  PMF.ofFintype
    (fun ω ↦ cuGradPMF P μE (WithLp.ofLp z.snd) ω.cu * muGradPMF P ω.mu)
    (sum_prod_pmf_eq_one _ _)

/-- Pointwise evaluation of `rlfdOraclePMF`. -/
@[simp]
theorem rlfdOraclePMF_apply [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (P : S → A → S → ℝ) (μE : S × A → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)))
    (ω : RLfDSample S A) :
    rlfdOraclePMF P μE z ω =
      cuGradPMF P μE (WithLp.ofLp z.snd) ω.cu * muGradPMF P ω.mu := by
  simp only [rlfdOraclePMF, PMF.ofFintype_apply]

private lemma integral_rlfdOraclePMF_cu [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : S → A → S → ℝ) (μE : S × A → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)))
    (f : CUGradSample S A → E) :
    ∫ ω, f ω.cu ∂(rlfdOraclePMF P μE z).toMeasure =
      ∫ ωcu, f ωcu ∂(cuGradPMF P μE (WithLp.ofLp z.snd)).toMeasure := by
  rw [PMF.integral_eq_sum, PMF.integral_eq_sum, sum_rlfdSample]
  refine Finset.sum_congr rfl fun ωcu _ ↦ ?_
  simp_rw [rlfdOraclePMF_apply, ENNReal.toReal_mul, ← Finset.sum_smul, ← Finset.mul_sum,
    sum_toReal_pmf_eq_one, mul_one]

private lemma integral_rlfdOraclePMF_mu [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : S → A → S → ℝ) (μE : S × A → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)))
    (g : MuGradSample S A → E) :
    ∫ ω, g ω.mu ∂(rlfdOraclePMF P μE z).toMeasure =
      ∫ ωmu, g ωmu ∂(muGradPMF P).toMeasure := by
  rw [PMF.integral_eq_sum, PMF.integral_eq_sum, sum_rlfdSample, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ωmu _ ↦ ?_
  simp_rw [rlfdOraclePMF_apply, ENNReal.toReal_mul, ← Finset.sum_smul, ← Finset.sum_mul,
    sum_toReal_pmf_eq_one, one_mul]

private lemma continuous_fst_apply (i : (S × A) ⊕ S) :
    Continuous (fun z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) ↦
      z.fst i) :=
  (PiLp.continuous_apply 2 (fun _ : (S × A) ⊕ S ↦ ℝ) i).comp
    (WithLp.continuous_fst (p := 2) (α := EuclideanSpace ℝ ((S × A) ⊕ S))
      (β := EuclideanSpace ℝ (S × A)))

private lemma continuous_snd_apply (sa : S × A) :
    Continuous (fun z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) ↦
      z.snd sa) :=
  (PiLp.continuous_apply 2 (fun _ : S × A ↦ ℝ) sa).comp
    (WithLp.continuous_snd (p := 2) (α := EuclideanSpace ℝ ((S × A) ⊕ S))
      (β := EuclideanSpace ℝ (S × A)))

private lemma measurable_rlfdOraclePMF_toMeasure [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (P : S → A → S → ℝ) (μE : S × A → ℝ) :
    Measurable (fun z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) ↦
      (rlfdOraclePMF P μE z).toMeasure) := by
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  have heq :
      (fun z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) ↦
        (rlfdOraclePMF P μE z).toMeasure s) =
      fun z ↦ ∑ ω : RLfDSample S A, s.indicator (rlfdOraclePMF P μE z) ω :=
    funext fun z ↦ PMF.toMeasure_apply_fintype _ s
  rw [heq]
  have hmeas_sum : ∀ t : Finset (RLfDSample S A),
      Measurable (fun z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) ↦
        ∑ ω ∈ t, s.indicator (rlfdOraclePMF P μE z) ω) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      refine Measurable.add ?_ ih
      by_cases has : a ∈ s
      · simp_rw [Set.indicator_of_mem has, rlfdOraclePMF_apply]
        refine Measurable.mul ?_ measurable_const
        by_cases hPμE : IsMDPTransitionKernel P ∧ IsProbDist μE
        · have hset : MeasurableSet
              {z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) |
                IsProbDist (WithLp.ofLp z.snd)} := by
            have hrew :
                {z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) |
                  IsProbDist (WithLp.ofLp z.snd)} =
                (⋂ sa : S × A, {z | 0 ≤ z.snd sa}) ∩ {z | ∑ sa : S × A, z.snd sa = 1} := by
              ext z; simp only [Set.mem_ofPred, isProbDist_iff, Set.mem_inter_iff, Set.mem_iInter]
            rw [hrew]
            exact IsClosed.measurableSet <| IsClosed.inter
              (isClosed_iInter fun sa ↦ isClosed_le continuous_const (continuous_snd_apply sa))
              (isClosed_eq (continuous_finsetSum _ fun sa _ ↦ continuous_snd_apply sa)
                continuous_const)
          have hbranch :
              (fun z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) ↦
                cuGradPMF P μE (WithLp.ofLp z.snd) a.cu) =
              fun z ↦ if IsProbDist (WithLp.ofLp z.snd) then
                ENNReal.ofReal (cuGradWeight P μE (WithLp.ofLp z.snd) a.cu)
              else (isProbDist_uniform (CUGradSample S A)).toPMF a.cu := by
            ext z
            by_cases hz : IsProbDist (WithLp.ofLp z.snd)
            · have h : IsMDPTransitionKernel P ∧ IsProbDist μE ∧
                  IsProbDist (WithLp.ofLp z.snd) := ⟨hPμE.1, hPμE.2, hz⟩
              rw [cuGradPMF]; split_ifs; rw [IsProbDist.toPMF_apply]
            · have h : ¬ (IsMDPTransitionKernel P ∧ IsProbDist μE ∧
                  IsProbDist (WithLp.ofLp z.snd)) := fun h' ↦ hz h'.2.2
              rw [cuGradPMF]; split_ifs; rfl
          rw [hbranch]
          refine Measurable.ite hset (ENNReal.measurable_ofReal.comp (Continuous.measurable ?_))
            measurable_const
          simp only [cuGradWeight]
          exact (((continuous_const.mul (continuous_snd_apply a.cu.saT)).mul
            continuous_const).mul continuous_const).mul continuous_const
        · have hconst :
              (fun z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) ↦
                cuGradPMF P μE (WithLp.ofLp z.snd) a.cu) =
              fun _ ↦ (isProbDist_uniform (CUGradSample S A)).toPMF a.cu := by
            ext z
            have h : ¬ (IsMDPTransitionKernel P ∧ IsProbDist μE ∧
                IsProbDist (WithLp.ofLp z.snd)) := fun h' ↦ hPμE ⟨h'.1, h'.2.1⟩
            rw [cuGradPMF]; split_ifs; rfl
          rw [hconst]; exact measurable_const
      · simp_rw [Set.indicator_of_notMem has]; exact measurable_const
  exact hmeas_sum Finset.univ

/-- Joint Markov oracle kernel `rlfdOracleKernel P μE` mapping a min-max iterate
$z = ((c, u), \mu)$ to the product sampling distribution of the primal $(c, u)$ and dual $\mu$
gradient estimators. -/
def rlfdOracleKernel [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (P : S → A → S → ℝ) (μE : S × A → ℝ) :
    ProbabilityTheory.Kernel
      (WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)))
      (RLfDSample S A) :=
  ⟨fun z ↦ (rlfdOraclePMF P μE z).toMeasure, measurable_rlfdOraclePMF_toMeasure P μE⟩

/-- Pointwise evaluation of `rlfdOracleKernel`. -/
@[simp]
theorem rlfdOracleKernel_apply [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (P : S → A → S → ℝ) (μE : S × A → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A))) :
    rlfdOracleKernel P μE z = (rlfdOraclePMF P μE z).toMeasure := by rfl

/-- `rlfdOracleKernel` is a Markov kernel. -/
instance instIsMarkovKernelRlfdOracleKernel [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (P : S → A → S → ℝ) (μE : S × A → ℝ) :
    IsMarkovKernel (rlfdOracleKernel P μE) :=
  ⟨fun z ↦ by rw [rlfdOracleKernel_apply]; infer_instance⟩

/-- Primal estimator boundedness under `rlfdOracleKernel`, aligned with `minmaxSaddleOp`. -/
theorem isBoundedEstimator_cuGradEst_rlfdOracleKernel [DecidableEq S] [DecidableEq A]
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (α : ℝ)
    {cHat : S × A → ℝ} (hcHat : cHat ∈ Metric.closedBall 0 1)
    {μE : S × A → ℝ} (hμE : IsProbDist μE)
    {z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A))}
    (hzX : z.fst ∈ linfBox ((S × A) ⊕ S) 1) (hzY : z.snd ∈ euclidSimplex (S × A)) :
    IsBoundedEstimator (rlfdOracleKernel P μE z)
      (fun ω ↦ cuGradEst γ α cHat (unpackC z.fst) ω.cu)
      (minmaxSaddleOp (rlfdEuclidObj P γ α cHat μE) z).fst
      (cuVarBound S A γ α) := by
  have hct : unpackC z.fst ∈ Metric.closedBall 0 1 :=
    (mem_rlfdPrimalSet_iff.mp ((unpack_mem_rlfdPrimalSet_iff z.fst).mpr hzX)).1
  have hμt : IsProbDist (WithLp.ofLp z.snd) := mem_euclidSimplex_iff.mp hzY
  have hbase := isBoundedEstimator_cuGradEst hP hγ₀ hγ₁ α hcHat hct hμE hμt
  rw [isBoundedEstimator_iff] at hbase ⊢
  rw [rlfdOracleKernel_apply, minmaxSaddleOp_rlfdEuclidObj_fst]
  refine ⟨inferInstance, Integrable.of_finite, Integrable.of_finite, ?_, ?_⟩
  · rw [integral_rlfdOraclePMF_cu P μE z (cuGradEst γ α cHat (unpackC z.fst))]
    exact hbase.2.2.2.1
  · rw [integral_rlfdOraclePMF_cu P μE z
      (fun ωcu ↦ ‖cuGradEst γ α cHat (unpackC z.fst) ωcu‖ ^ 2)]
    exact hbase.2.2.2.2

/-- Dual estimator boundedness under `rlfdOracleKernel`, aligned with `minmaxSaddleOp` and the
$2 v^\mu / \epsilon$ maximum-entry threshold. -/
theorem isSimplexBoundedEstimator_muGradEst_rlfdOracleKernel [DecidableEq S] [DecidableEq A]
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {γ ε : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (α : ℝ) (cHat μE : S × A → ℝ)
    {z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A))}
    (hzX : z.fst ∈ linfBox ((S × A) ⊕ S) 1) :
    IsSimplexBoundedEstimator (rlfdOracleKernel P μE z)
      (fun ω ↦ muGradEst γ (unpackC z.fst) (unpackU z.fst) ω.mu)
      (WithLp.ofLp (minmaxSaddleOp (rlfdEuclidObj P γ α cHat μE) z).snd)
      (2 * muVarBound S A γ / ε) (muVarBound S A γ) := by
  have hcu := mem_rlfdPrimalSet_iff.mp ((unpack_mem_rlfdPrimalSet_iff z.fst).mpr hzX)
  have hbase := isSimplexBoundedEstimator_muGradEst_div_eps hP hγ₀ hγ₁ hε₀ hε₁ hcu.1 hcu.2
  rw [isSimplexBoundedEstimator_iff] at hbase ⊢
  rw [rlfdOracleKernel_apply, ofLp_minmaxSaddleOp_rlfdEuclidObj_snd]
  refine ⟨inferInstance, Integrable.of_finite, ?_, ?_, fun w hw ↦ ⟨Integrable.of_finite, ?_⟩⟩
  · rw [integral_rlfdOraclePMF_mu P μE z (muGradEst γ (unpackC z.fst) (unpackU z.fst))]
    exact hbase.2.2.1
  · exact Filter.Eventually.of_forall fun ω ↦
      (norm_muGradEst_le hγ₀ hγ₁ hcu.1 hcu.2 ω.mu).trans
        (muMaxBound_le_two_mul_muVarBound_div hγ₀ hγ₁ hε₀ hε₁)
  · rw [integral_rlfdOraclePMF_mu P μE z
      (fun ωmu ↦ simplexLocalNormSq w (muGradEst γ (unpackC z.fst) (unpackU z.fst) ωmu))]
    exact (hbase.2.2.2.2 w hw).2

private lemma measurable_uncurry_of_finite_right {Z Ω E : Type*}
    [MeasurableSpace Z] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [Finite Ω]
    [MeasurableSpace E] {F : Z → Ω → E} (hF : ∀ ω : Ω, Measurable fun z ↦ F z ω) :
    Measurable (Function.uncurry F) := by
  intro s hs
  have hpre : Function.uncurry F ⁻¹' s = ⋃ ω : Ω, ((fun z ↦ F z ω) ⁻¹' s) ×ˢ ({ω} : Set Ω) := by
    ext ⟨z, ω⟩
    simp only [Set.mem_preimage, Function.uncurry_apply_pair, Set.mem_iUnion,
      Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨ω, h, rfl⟩, fun ⟨ω', h', hω⟩ ↦ hω ▸ h'⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun ω ↦ (hF ω hs).prod MeasurableSet.of_discrete

/-- Joint measurability of the uncurried primal $(c, u)$ gradient estimator on
`Z × RLfDSample`. -/
theorem measurable_uncurry_cuGradEst [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    (γ α : ℝ) (cHat : S × A → ℝ) :
    Measurable (Function.uncurry fun
      (z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)))
      (ω : RLfDSample S A) ↦ cuGradEst γ α cHat (unpackC z.fst) ω.cu) := by
  refine measurable_uncurry_of_finite_right fun ω ↦ Continuous.measurable ?_
  have hcomp :
      (fun z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) ↦
        cuGradEst γ α cHat (unpackC z.fst) ω.cu) =
      WithLp.toLp 2 ∘ fun z i ↦ cuGradEst γ α cHat (unpackC z.fst) ω.cu i := by
    ext z i; rfl
  rw [hcomp]
  refine (PiLp.continuous_toLp 2 (fun _ : (S × A) ⊕ S ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  cases i with
  | inl sa =>
    simp_rw [cuGradEst_inl, unpackC_apply]
    have hmid : Continuous
        (fun z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) ↦
          if sa = ω.cu.sa then z.fst (Sum.inl ω.cu.sa) - cHat ω.cu.sa else 0) := by
      by_cases hsa : sa = ω.cu.sa
      · simp only [hsa, ↓reduceIte]
        exact (continuous_fst_apply (Sum.inl ω.cu.sa)).sub continuous_const
      · simp only [hsa, ↓reduceIte]; exact continuous_const
    exact (continuous_const.mul hmid).add continuous_const
  | inr s => simp_rw [cuGradEst_inr]; exact continuous_const

/-- Joint measurability of the uncurried dual $\mu$ gradient estimator on `Z × RLfDSample`. -/
theorem measurable_uncurry_muGradEst [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    (γ : ℝ) :
    Measurable (Function.uncurry fun
      (z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)))
      (ω : RLfDSample S A) ↦ muGradEst γ (unpackC z.fst) (unpackU z.fst) ω.mu) := by
  refine measurable_uncurry_of_finite_right fun ω ↦
    Continuous.measurable (continuous_pi fun sa ↦ ?_)
  simp only [muGradEst_apply, unpackC_apply, unpackU_apply]
  by_cases hsa : sa = ω.mu.sa
  · simp only [hsa, ↓reduceIte]
    have hc : Continuous
        (fun z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) ↦
          (z.fst (Sum.inl ω.mu.sa) : ℝ)) := continuous_fst_apply (Sum.inl ω.mu.sa)
    have hu1 : Continuous
        (fun z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) ↦
          (z.fst (Sum.inr ω.mu.sa.1) : ℝ)) := continuous_fst_apply (Sum.inr ω.mu.sa.1)
    have hu2 : Continuous
        (fun z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) ↦
          (z.fst (Sum.inr ω.mu.sNext) : ℝ)) := continuous_fst_apply (Sum.inr ω.mu.sNext)
    exact continuous_const.mul (hc.sub ((hu1.sub (continuous_const.mul hu2)).div_const (1 - γ)))
  · simp only [hsa, ↓reduceIte]; exact continuous_const

end JointOracleKernel

end Papers.arxiv_2505_21639

end
