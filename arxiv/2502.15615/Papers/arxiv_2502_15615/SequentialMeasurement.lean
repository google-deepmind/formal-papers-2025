module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alisson Tezzin, Bárbara Amaral, Jonte R.
   Hance, "Sufficiency of the counterfactual account of Lüders' rule to rule out ontological
   models of quantum mechanics", arXiv:2502.15615 (v3), https://arxiv.org/abs/2502.15615v3, DOI:
   https://doi.org/10.1103/65zd-1lys. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15615.LudersRule

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.Trace.Free

/-!
# Sequential Quantum Measurements and Induced Probability Measures

Formalization of the sequential measurement definitions and probability-measure constructions from
Section 4 (`sec:compatibility`) of Tezzin, Amaral, and Hance (*Phys. Rev. A* 112, 052208,
`arXiv:2502.15615v3`).

## Main declarations

- `Papers.arxiv_2502_15615.seqCondProb`, `Papers.arxiv_2502_15615.seqProbVal`,
  `Papers.arxiv_2502_15615.seqPairProb`, `Papers.arxiv_2502_15615.seqPairMeasure`,
  `Papers.arxiv_2502_15615.seqProb`: two-observable sequential conditional probability, Born
  trace expectation formula `seqProbVal_eq_expectation`, induced bivariate probability measure on
  $\sigma(\hat{A}) \times \sigma(\hat{B})$, and product-event factorization
  `seqProb_eq_mul_seqCondProb`.
- `Papers.arxiv_2502_15615.seqLudersOp`, `Papers.arxiv_2502_15615.seqProbFin`,
  `Papers.arxiv_2502_15615.seqLudersUpdate`, `Papers.arxiv_2502_15615.seqCondProbFin`,
  `Papers.arxiv_2502_15615.seqProbFinMeasure`: finite-sequence unnormalized and normalized
  sequential Lüders operations, sequential probabilities, conditional product factorization
  `seqProbFin_eq_prod`, and the induced probability measure on
  $\prod_{i=0}^{m-1} \sigma(\hat{A}_i)$.

## Source correspondence

- `main.tex` (`arXiv:2502.15615v3`, Section 4 `sec:compatibility`):
  - Eq. (24) (`ll. 245–248`): `seqCondProb`.
  - Eqs. (25)–(26) (`eq:sequentialDistribution`, `eq:sequentialDistributionQuantum`,
    `ll. 255–259`): `seqProbVal`, `seqProbVal_eq_expectation`.
  - Eqs. (27)–(28) (`eq:sequentialMeasure`, `ll. 263–269`): `seqPairProb`, `seqPairMeasure`.
  - Eq. (29) (`eq:sequentialtMeasure`, `ll. 272–274`): `seqProb`, `seqProb_eq_mul_seqCondProb`.
  - Eqs. (30)–(31) (`eq:finiteSequentialMeasure`, `ll. 277–285`): `seqLudersOp`,
    `seqLudersUpdate`, `seqCondProbFin`, `seqProbFin`, `seqProbFin_eq_prod`, `seqProbFinMeasure`.

## Formalization Notes

None for the sequential measurement constructions in Section 4.
-/

@[expose] public section

namespace Papers.arxiv_2502_15615

open scoped InnerProductSpace ComplexOrder

section SequentialPair

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]

/-- Sequential conditional probability
$P_{\hat{\rho}}[\hat{B} \in \Gamma' \mid \hat{A} \in \Delta] \equiv
P_{T_{[\hat{A} \in \Delta]}(\hat{\rho})}[\hat{B} \in \Gamma']$, totalized to `0` when
$P_{\hat{\rho}}[\hat{A} \in \Delta] = 0$. -/
noncomputable def seqCondProb (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A))
    (B : Observable H) (Γ' : Set (Spectrum B)) : ℝ :=
  if h : 0 < prob ρ A Δ then prob (ludersUpdate ρ A Δ h) B Γ' else 0

lemma seqCondProb_def (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A))
    (B : Observable H) (Γ' : Set (Spectrum B)) :
    seqCondProb ρ A Δ B Γ' =
      if h : 0 < prob ρ A Δ then prob (ludersUpdate ρ A Δ h) B Γ' else 0 :=
  rfl

lemma seqCondProb_of_pos (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A))
    (B : Observable H) (Γ' : Set (Spectrum B)) (h : 0 < prob ρ A Δ) :
    seqCondProb ρ A Δ B Γ' = prob (ludersUpdate ρ A Δ h) B Γ' := by
  simp only [seqCondProb, h, ↓reduceDIte]

lemma seqCondProb_of_eq_zero (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A))
    (B : Observable H) (Γ' : Set (Spectrum B)) (hz : prob ρ A Δ = 0) :
    seqCondProb ρ A Δ B Γ' = 0 := by
  have hnot : ¬ 0 < prob ρ A Δ := by linarith
  simp only [seqCondProb, hnot, ↓reduceDIte]

lemma seqCondProb_nonneg (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A))
    (B : Observable H) (Γ' : Set (Spectrum B)) :
    0 ≤ seqCondProb ρ A Δ B Γ' := by
  by_cases h : 0 < prob ρ A Δ
  · simp [seqCondProb_of_pos, h, prob_nonneg]
  · simp [seqCondProb_def, h]

lemma seqCondProb_le_one (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A))
    (B : Observable H) (Γ' : Set (Spectrum B)) :
    seqCondProb ρ A Δ B Γ' ≤ 1 := by
  by_cases h : 0 < prob ρ A Δ
  · simp [seqCondProb_of_pos, h, prob_le_one]
  · simp [seqCondProb_def, h]

lemma prob_mul_seqCondProb (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A))
    (B : Observable H) (Γ' : Set (Spectrum B)) :
    (prob ρ A Δ : ℂ) * (seqCondProb ρ A Δ B Γ' : ℂ) =
      LinearMap.trace ℂ H
        ((ludersOp A Δ ρ.1 : H →ₗ[ℂ] H) * (spectralProj B Γ' : H →ₗ[ℂ] H)) := by
  by_cases h : 0 < prob ρ A Δ
  · rw [seqCondProb_of_pos ρ A Δ B Γ' h, coe_prob (ludersUpdate ρ A Δ h) B Γ',
      expectationC_def, coe_ludersUpdate, ContinuousLinearMap.toLinearMap_smul, smul_mul_assoc,
      map_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ h.ne', Complex.ofReal_one, one_mul]
  · have hz : prob ρ A Δ = 0 := le_antisymm (not_lt.mp h) (prob_nonneg ρ A Δ)
    rw [hz, Complex.ofReal_zero, zero_mul, ludersOp_eq_zero_of_prob_eq_zero ρ A Δ hz,
      ContinuousLinearMap.toLinearMap_zero, zero_mul, map_zero]

/-- Single-outcome sequential probability
$P_{\hat{\rho}}[\hat{A} = \alpha, \hat{B} = \beta] \doteq
P_{\hat{\rho}}[\hat{A} = \alpha] P_{\hat{\rho}}[\hat{B} = \beta \mid \hat{A} = \alpha]$. -/
noncomputable def seqProbVal (ρ : QuantumState H) (A : Observable H) (α : Spectrum A)
    (B : Observable H) (β : Spectrum B) : ℝ :=
  probVal ρ A α * seqCondProb ρ A {α} B {β}

lemma seqProbVal_def (ρ : QuantumState H) (A : Observable H) (α : Spectrum A)
    (B : Observable H) (β : Spectrum B) :
    seqProbVal ρ A α B β = probVal ρ A α * seqCondProb ρ A {α} B {β} :=
  rfl

lemma seqProbVal_nonneg (ρ : QuantumState H) (A : Observable H) (α : Spectrum A)
    (B : Observable H) (β : Spectrum B) :
    0 ≤ seqProbVal ρ A α B β :=
  mul_nonneg (probVal_nonneg ρ A α) (seqCondProb_nonneg ρ A {α} B {β})

lemma seqProbVal_le_one (ρ : QuantumState H) (A : Observable H) (α : Spectrum A)
    (B : Observable H) (β : Spectrum B) :
    seqProbVal ρ A α B β ≤ 1 := by
  rw [seqProbVal_def]
  exact le_trans
    (mul_le_of_le_one_right (probVal_nonneg _ _ _) (seqCondProb_le_one _ _ _ _ _))
    (probVal_le_one _ _ _)

/-- Sequential distribution formula:
$P_{\hat{\rho}}[\hat{A}=\alpha, \hat{B}=\beta] =
\langle \hat{\Pi}(\hat{A}=\alpha)\hat{\Pi}(\hat{B}=\beta)\hat{\Pi}(\hat{A}=\alpha)
\rangle_{\hat{\rho}}$. -/
theorem seqProbVal_eq_expectation (ρ : QuantumState H) (A : Observable H) (α : Spectrum A)
    (B : Observable H) (β : Spectrum B) :
    (seqProbVal ρ A α B β : ℂ) =
      expectationC ρ (spectralProjVal A α * spectralProjVal B β * spectralProjVal A α) := by
  rw [seqProbVal_def, Complex.ofReal_mul, ← prob_singleton ρ A α, prob_mul_seqCondProb,
    ludersOp_singleton, ludersOpVal_def, spectralProj_singleton, expectationC_def]
  calc
    LinearMap.trace ℂ H
        (((spectralProjVal A α * ρ.1 * spectralProjVal A α : H →L[ℂ] H) : H →ₗ[ℂ] H) *
          (spectralProjVal B β : H →ₗ[ℂ] H))
        = LinearMap.trace ℂ H
            ((spectralProjVal A α : H →ₗ[ℂ] H) *
              (((ρ.1 : H →ₗ[ℂ] H) * (spectralProjVal A α : H →ₗ[ℂ] H)) *
                (spectralProjVal B β : H →ₗ[ℂ] H))) := by
          simp [ContinuousLinearMap.toLinearMap_mul, mul_assoc]
    _ = LinearMap.trace ℂ H
          ((((ρ.1 : H →ₗ[ℂ] H) * (spectralProjVal A α : H →ₗ[ℂ] H)) *
            (spectralProjVal B β : H →ₗ[ℂ] H)) *
            (spectralProjVal A α : H →ₗ[ℂ] H)) := LinearMap.trace_mul_comm ℂ _ _
    _ = LinearMap.trace ℂ H
          ((ρ.1 : H →ₗ[ℂ] H) *
            ((spectralProjVal A α * spectralProjVal B β * spectralProjVal A α : H →L[ℂ] H) :
              H →ₗ[ℂ] H)) := by
          simp [ContinuousLinearMap.toLinearMap_mul, mul_assoc]

lemma seqProbVal_eq_re_expectation (ρ : QuantumState H) (A : Observable H) (α : Spectrum A)
    (B : Observable H) (β : Spectrum B) :
    seqProbVal ρ A α B β =
      (expectationC ρ (spectralProjVal A α * spectralProjVal B β * spectralProjVal A α)).re := by
  have hc := congrArg Complex.re (seqProbVal_eq_expectation ρ A α B β)
  simpa using hc

/-- General bivariate sequential probability on $\Gamma \subseteq \sigma(\hat{A}) \times
\sigma(\hat{B})$:
$P_{\hat{\rho}}[(\hat{A}, \hat{B}) \in \Gamma] \doteq \sum_{(\alpha, \beta) \in \Gamma}
P_{\hat{\rho}}[\hat{A} = \alpha, \hat{B} = \beta]$. -/
noncomputable def seqPairProb (ρ : QuantumState H) (A : Observable H) (B : Observable H)
    (Γ : Set (Spectrum A × Spectrum B)) : ℝ :=
  ∑ p : Spectrum A × Spectrum B, Γ.indicator (fun p ↦ seqProbVal ρ A p.1 B p.2) p

lemma seqPairProb_def (ρ : QuantumState H) (A : Observable H) (B : Observable H)
    (Γ : Set (Spectrum A × Spectrum B)) :
    seqPairProb ρ A B Γ =
      ∑ p : Spectrum A × Spectrum B, Γ.indicator (fun p ↦ seqProbVal ρ A p.1 B p.2) p :=
  rfl

lemma seqPairProb_nonneg (ρ : QuantumState H) (A : Observable H) (B : Observable H)
    (Γ : Set (Spectrum A × Spectrum B)) :
    0 ≤ seqPairProb ρ A B Γ := by
  classical
  refine Finset.sum_nonneg fun p _ ↦ ?_
  by_cases hp : p ∈ Γ
  · simp [hp, seqProbVal_nonneg]
  · simp [hp]

lemma seqPairProb_univ (ρ : QuantumState H) (A : Observable H) (B : Observable H) :
    seqPairProb ρ A B Set.univ = 1 := by
  classical
  rw [← Complex.ofReal_inj, seqPairProb_def]
  simp only [Set.indicator_univ, Complex.ofReal_sum, seqProbVal_eq_expectation]
  rw [← expectationC_sum, Fintype.sum_prod_type]
  have hsum : ∑ α : Spectrum A, ∑ β : Spectrum B,
      spectralProjVal A α * spectralProjVal B β * spectralProjVal A α = 1 := by
    calc
      ∑ α : Spectrum A, ∑ β : Spectrum B,
          spectralProjVal A α * spectralProjVal B β * spectralProjVal A α
          = ∑ α : Spectrum A,
              (spectralProjVal A α * ∑ β : Spectrum B, spectralProjVal B β) *
                spectralProjVal A α := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = ∑ α : Spectrum A, spectralProjVal A α * 1 * spectralProjVal A α := by
          simp [spectralProj_sum_univ]
      _ = ∑ α : Spectrum A, spectralProjVal A α := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [mul_one, (spectralProjVal_isIdempotentElem A α).eq]
      _ = 1 := spectralProj_sum_univ A
  rw [hsum, expectationC_one, Complex.ofReal_one]

/-- Bivariate sequential measurement probability measure on
$\sigma(\hat{A}) \times \sigma(\hat{B})$. -/
noncomputable def seqPairMeasure (ρ : QuantumState H) (A : Observable H) (B : Observable H) :
    MeasureTheory.Measure (Spectrum A × Spectrum B) :=
  MeasureTheory.Measure.sum fun p : Spectrum A × Spectrum B ↦
    ENNReal.ofReal (seqProbVal ρ A p.1 B p.2) • MeasureTheory.Measure.dirac p

@[simp]
lemma seqPairMeasure_apply (ρ : QuantumState H) (A : Observable H) (B : Observable H)
    (Γ : Set (Spectrum A × Spectrum B)) :
    seqPairMeasure ρ A B Γ = ENNReal.ofReal (seqPairProb ρ A B Γ) := by
  classical
  rw [seqPairMeasure, MeasureTheory.Measure.sum_apply _ (MeasurableSet.of_discrete (s := Γ))]
  simp only [smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply]
  rw [tsum_fintype, seqPairProb_def,
    ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ by
      by_cases hp : p ∈ Γ
      · simp [hp, seqProbVal_nonneg]
      · simp [hp])]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p ∈ Γ <;> simp [hp]

lemma seqPairMeasure_real_apply (ρ : QuantumState H) (A : Observable H) (B : Observable H)
    (Γ : Set (Spectrum A × Spectrum B)) :
    (seqPairMeasure ρ A B).real Γ = seqPairProb ρ A B Γ := by
  rw [MeasureTheory.measureReal_def, seqPairMeasure_apply,
    ENNReal.toReal_ofReal (seqPairProb_nonneg ρ A B Γ)]

instance instIsProbabilityMeasureSeqPairMeasure (ρ : QuantumState H) (A : Observable H)
    (B : Observable H) : MeasureTheory.IsProbabilityMeasure (seqPairMeasure ρ A B) where
  measure_univ := by simp [seqPairProb_univ]

/-- Sequential set probability $P_{\hat{\rho}}[\hat{A} \in \Delta, \hat{B} \in \Gamma'] \equiv
P_{\hat{\rho}}[(\hat{A}, \hat{B}) \in \Delta \times \Gamma']$. -/
noncomputable def seqProb (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A))
    (B : Observable H) (Γ' : Set (Spectrum B)) : ℝ :=
  seqPairProb ρ A B (Δ ×ˢ Γ')

lemma seqProb_def (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A))
    (B : Observable H) (Γ' : Set (Spectrum B)) :
    seqProb ρ A Δ B Γ' = seqPairProb ρ A B (Δ ×ˢ Γ') :=
  rfl

@[simp]
lemma seqProb_singleton (ρ : QuantumState H) (A : Observable H) (α : Spectrum A)
    (B : Observable H) (β : Spectrum B) :
    seqProb ρ A {α} B {β} = seqProbVal ρ A α B β := by
  classical
  rw [seqProb_def, seqPairProb_def, Set.singleton_prod_singleton]
  simp [Set.indicator_apply]

lemma seqProb_eq_sum (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A))
    (B : Observable H) (Γ' : Set (Spectrum B)) :
    seqProb ρ A Δ B Γ' = ∑ α : Spectrum A, Δ.indicator (fun α ↦
      ∑ β : Spectrum B, Γ'.indicator (fun β ↦ seqProbVal ρ A α B β) β) α := by
  classical
  rw [seqProb_def, seqPairProb_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hα : α ∈ Δ
  · rw [Set.indicator_of_mem hα]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    by_cases hβ : β ∈ Γ'
    · rw [Set.indicator_of_mem (Set.mk_mem_prod hα hβ), Set.indicator_of_mem hβ]
    · rw [Set.indicator_of_notMem (fun h : (α, β) ∈ Δ ×ˢ Γ' ↦ hβ h.2),
        Set.indicator_of_notMem hβ]
  · rw [Set.indicator_of_notMem hα]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    exact Set.indicator_of_notMem (fun h : (α, β) ∈ Δ ×ˢ Γ' ↦ hα h.1) _

/-- Sequential factorization:
$P_{\hat{\rho}}[\hat{A} \in \Delta, \hat{B} \in \Gamma'] =
P_{\hat{\rho}}[\hat{A} \in \Delta] P_{\hat{\rho}}[\hat{B} \in \Gamma' \mid \hat{A} \in \Delta]$. -/
theorem seqProb_eq_mul_seqCondProb (ρ : QuantumState H) (A : Observable H)
    (Δ : Set (Spectrum A)) (B : Observable H) (Γ' : Set (Spectrum B)) :
    seqProb ρ A Δ B Γ' = prob ρ A Δ * seqCondProb ρ A Δ B Γ' := by
  classical
  rw [← Complex.ofReal_inj, Complex.ofReal_mul, prob_mul_seqCondProb, seqProb_eq_sum,
    ludersOp_def, ContinuousLinearMap.toLinearMap_sum, Finset.sum_mul, map_sum]
  simp only [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hα : α ∈ Δ
  · rw [Set.indicator_of_mem hα, Set.indicator_of_mem hα, Complex.ofReal_sum,
      spectralProj_def, ContinuousLinearMap.toLinearMap_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    by_cases hβ : β ∈ Γ'
    · rw [Set.indicator_of_mem hβ, Set.indicator_of_mem hβ, seqProbVal_eq_expectation,
        expectationC_def, ludersOpVal_def]
      calc
        LinearMap.trace ℂ H
            ((ρ.1 : H →ₗ[ℂ] H) *
              ((spectralProjVal A α * spectralProjVal B β * spectralProjVal A α : H →L[ℂ] H) :
                H →ₗ[ℂ] H))
            = LinearMap.trace ℂ H
                (((ρ.1 : H →ₗ[ℂ] H) * (spectralProjVal A α : H →ₗ[ℂ] H)) *
                  ((spectralProjVal B β : H →ₗ[ℂ] H) *
                    (spectralProjVal A α : H →ₗ[ℂ] H))) := by
              simp [ContinuousLinearMap.toLinearMap_mul, mul_assoc]
        _ = LinearMap.trace ℂ H
              ((((ρ.1 : H →ₗ[ℂ] H) * (spectralProjVal A α : H →ₗ[ℂ] H)) *
                (spectralProjVal B β : H →ₗ[ℂ] H)) *
                (spectralProjVal A α : H →ₗ[ℂ] H)) := by
              simp [mul_assoc]
        _ = LinearMap.trace ℂ H
              ((spectralProjVal A α : H →ₗ[ℂ] H) *
                (((ρ.1 : H →ₗ[ℂ] H) * (spectralProjVal A α : H →ₗ[ℂ] H)) *
                  (spectralProjVal B β : H →ₗ[ℂ] H))) :=
              (LinearMap.trace_mul_comm ℂ _ _).symm
        _ = LinearMap.trace ℂ H
              (((spectralProjVal A α * ρ.1 * spectralProjVal A α : H →L[ℂ] H) : H →ₗ[ℂ] H) *
                (spectralProjVal B β : H →ₗ[ℂ] H)) := by
              simp [ContinuousLinearMap.toLinearMap_mul, mul_assoc]
    · rw [Set.indicator_of_notMem hβ, Complex.ofReal_zero, Set.indicator_of_notMem hβ,
        ContinuousLinearMap.toLinearMap_zero, mul_zero, map_zero]
  · rw [Set.indicator_of_notMem hα, Complex.ofReal_zero, Set.indicator_of_notMem hα,
      ContinuousLinearMap.toLinearMap_zero, zero_mul, map_zero]

lemma seqProb_nonneg (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A))
    (B : Observable H) (Γ' : Set (Spectrum B)) :
    0 ≤ seqProb ρ A Δ B Γ' :=
  seqPairProb_nonneg ρ A B (Δ ×ˢ Γ')

lemma seqProb_le_one (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A))
    (B : Observable H) (Γ' : Set (Spectrum B)) :
    seqProb ρ A Δ B Γ' ≤ 1 := by
  rw [seqProb_eq_mul_seqCondProb]
  exact le_trans (mul_le_of_le_one_right (prob_nonneg _ _ _) (seqCondProb_le_one _ _ _ _ _))
    (prob_le_one _ _ _)

end SequentialPair

section MultiSequential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]

/-- Unnormalized sequential Lüders operator chain for a finite sequence of observables
$\hat{A}_0, \dots, \hat{A}_{m-1}$ and spectral subsets $\Delta_i \subseteq \sigma(\hat{A}_i)$. -/
noncomputable def seqLudersOp : ∀ {m : ℕ} (A : Fin m → Observable H)
    (_Δ : ∀ i : Fin m, Set (Spectrum (A i))), (H →L[ℂ] H) → (H →L[ℂ] H)
  | 0, _, _, T => T
  | m + 1, A, Δ, T =>
      ludersOp (A (Fin.last m)) (Δ (Fin.last m))
        (seqLudersOp (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) T)

@[simp]
lemma seqLudersOp_zero_len (A : Fin 0 → Observable H) (Δ : ∀ i, Set (Spectrum (A i)))
    (T : H →L[ℂ] H) :
    seqLudersOp A Δ T = T :=
  rfl

lemma seqLudersOp_succ_last {m : ℕ} (A : Fin (m + 1) → Observable H)
    (Δ : ∀ i, Set (Spectrum (A i))) (T : H →L[ℂ] H) :
    seqLudersOp A Δ T =
      ludersOp (A (Fin.last m)) (Δ (Fin.last m))
        (seqLudersOp (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) T) :=
  rfl

lemma seqLudersOp_smul {m : ℕ} (A : Fin m → Observable H)
    (Δ : ∀ i, Set (Spectrum (A i))) (c : ℂ) (T : H →L[ℂ] H) :
    seqLudersOp A Δ (c • T) = c • seqLudersOp A Δ T := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [seqLudersOp_succ_last, ih, ludersOp_smul, ← seqLudersOp_succ_last]

@[simp]
lemma seqLudersOp_zero {m : ℕ} (A : Fin m → Observable H)
    (Δ : ∀ i, Set (Spectrum (A i))) :
    seqLudersOp A Δ 0 = 0 := by
  simpa using seqLudersOp_smul A Δ 0 1

lemma seqLudersOp_isPositive : ∀ {m : ℕ} (A : Fin m → Observable H)
    (_Δ : ∀ i, Set (Spectrum (A i))) {T : H →L[ℂ] H}, T.IsPositive →
    (seqLudersOp A _Δ T).IsPositive
  | 0, _, _, _, hT => hT
  | _ + 1, A, Δ, _T, hT =>
    ludersOp_isPositive _ _
      (seqLudersOp_isPositive (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) hT)

lemma seqLudersOp_succ_head {m : ℕ} (A : Fin (m + 1) → Observable H)
    (Δ : ∀ i, Set (Spectrum (A i))) (T : H →L[ℂ] H) :
    seqLudersOp A Δ T =
      seqLudersOp (fun i ↦ A i.succ) (fun i ↦ Δ i.succ) (ludersOp (A 0) (Δ 0) T) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [seqLudersOp_succ_last]
    have hprev := ih (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc)
    change ludersOp (A (Fin.last (m + 1))) (Δ (Fin.last (m + 1)))
        (seqLudersOp (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) T) =
      ludersOp (A (Fin.last m).succ) (Δ (Fin.last m).succ)
        (seqLudersOp (fun i ↦ A i.castSucc.succ) (fun i ↦ Δ i.castSucc.succ)
          (ludersOp (A 0) (Δ 0) T))
    rw [hprev]
    rfl

lemma seqLudersOp_sum_singletons {m : ℕ} (A : Fin m → Observable H)
    (Δ : ∀ i : Fin m, Set (Spectrum (A i))) (T : H →L[ℂ] H) :
    seqLudersOp A Δ T = ∑ x : (∀ i : Fin m, Spectrum (A i)),
      (Set.univ.pi Δ).indicator (fun x ↦ seqLudersOp A (fun i ↦ {x i}) T) x := by
  classical
  induction m with
  | zero =>
    simp only [seqLudersOp_zero_len]
    have huniv : (Set.univ.pi Δ : Set (∀ i : Fin 0, Spectrum (A i))) = Set.univ := by
      ext x; simp
    rw [huniv, Set.indicator_univ, Finset.sum_const, Finset.card_univ, Fintype.card_unique,
      one_smul]
  | succ m ih =>
    let e := Fin.snocEquiv (fun i : Fin (m + 1) ↦ Spectrum (A i))
    have he_last (α : Spectrum (A (Fin.last m)))
        (y : ∀ i : Fin m, Spectrum (A i.castSucc)) : e (α, y) (Fin.last m) = α := by
      change Fin.snoc (α := fun i : Fin (m + 1) ↦ Spectrum (A i)) y α (Fin.last m) = α
      rw [Fin.snoc_last]
    have he_cast (α : Spectrum (A (Fin.last m)))
        (y : ∀ i : Fin m, Spectrum (A i.castSucc)) (i : Fin m) :
        e (α, y) i.castSucc = y i := by
      change Fin.snoc (α := fun i : Fin (m + 1) ↦ Spectrum (A i)) y α i.castSucc = y i
      rw [Fin.snoc_castSucc]
    have ih' := ih (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc)
    rw [seqLudersOp_succ_last, ih', ludersOp_def]
    have hlud : ∀ α : Spectrum (A (Fin.last m)),
        (Δ (Fin.last m)).indicator
          (fun α ↦ ludersOpVal (A (Fin.last m)) α
            (∑ y : (∀ i : Fin m, Spectrum (A i.castSucc)),
              (Set.univ.pi (fun i : Fin m ↦ Δ i.castSucc)).indicator
                (fun y ↦ seqLudersOp (fun i ↦ A i.castSucc)
                  (fun i : Fin m ↦ ({y i} : Set (Spectrum (A i.castSucc)))) T) y)) α =
        ∑ y : (∀ i : Fin m, Spectrum (A i.castSucc)),
          (Set.univ.pi Δ).indicator (fun x ↦ seqLudersOp A (fun i ↦ {x i}) T) (e (α, y)) := by
      intro α
      by_cases hα : α ∈ Δ (Fin.last m)
      · rw [Set.indicator_of_mem hα, ludersOpVal_sum]
        refine Finset.sum_congr rfl fun (y : ∀ i : Fin m, Spectrum (A i.castSucc)) _ ↦ ?_
        have hlast : e (α, y) (Fin.last m) = α := he_last α y
        have hinit : (fun i : Fin m ↦ ({e (α, y) i.castSucc} : Set (Spectrum (A i.castSucc)))) =
            fun i : Fin m ↦ ({y i} : Set (Spectrum (A i.castSucc))) := by
          funext i
          rw [he_cast α y i]
        by_cases hy : y ∈ Set.univ.pi (fun i : Fin m ↦ Δ i.castSucc)
        · have he_mem : e (α, y) ∈ Set.univ.pi Δ := by
            intro i _
            refine Fin.lastCases ?_ ?_ i
            · rw [hlast]; exact hα
            · intro j
              rw [he_cast α y j]
              exact hy j (Set.mem_univ j)
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem he_mem, seqLudersOp_succ_last,
            ludersOp_singleton, hlast]
          congr 1
          rw [hinit]
        · have he_not : e (α, y) ∉ Set.univ.pi Δ := by
            intro hmem
            apply hy
            intro j _
            rw [← he_cast α y j]
            exact hmem j.castSucc (Set.mem_univ _)
          rw [Set.indicator_of_notMem hy, ludersOpVal_zero, Set.indicator_of_notMem he_not]
      · rw [Set.indicator_of_notMem hα]
        symm
        refine Finset.sum_eq_zero fun (y : ∀ i : Fin m, Spectrum (A i.castSucc)) _ ↦ ?_
        have he_not : e (α, y) ∉ Set.univ.pi Δ := by
          intro hmem
          apply hα
          rw [← he_last α y]
          exact hmem (Fin.last m) (Set.mem_univ _)
        exact Set.indicator_of_notMem he_not _
    have hsum :
        (∑ α : Spectrum (A (Fin.last m)),
          (Δ (Fin.last m)).indicator
            (fun α ↦ ludersOpVal (A (Fin.last m)) α
              (∑ y : (∀ i : Fin m, Spectrum (A i.castSucc)),
                (Set.univ.pi (fun i : Fin m ↦ Δ i.castSucc)).indicator
                  (fun y ↦ seqLudersOp (fun i ↦ A i.castSucc)
                    (fun i : Fin m ↦ ({y i} : Set (Spectrum (A i.castSucc)))) T) y)) α) =
        ∑ α : Spectrum (A (Fin.last m)), ∑ y : (∀ i : Fin m, Spectrum (A i.castSucc)),
          (Set.univ.pi Δ).indicator (fun x ↦ seqLudersOp A (fun i ↦ {x i}) T) (e (α, y)) :=
      Finset.sum_congr rfl fun α _ ↦ hlud α
    rw [hsum, ← Finset.sum_product']
    exact Equiv.sum_comp e
      (fun x ↦ (Set.univ.pi Δ).indicator (fun x ↦ seqLudersOp A (fun i ↦ {x i}) T) x)

/-- Sequential measurement probability
$P_{\hat{\rho}}[\hat{A}_0 \in \Delta_0, \dots, \hat{A}_{m-1} \in \Delta_{m-1}]$,
defined inductively from the first measurement onward. -/
noncomputable def seqProbFin (ρ : QuantumState H) : ∀ {m : ℕ} (A : Fin m → Observable H)
    (_Δ : ∀ i : Fin m, Set (Spectrum (A i))), ℝ
  | 0, _, _ => 1
  | _ + 1, A, Δ =>
      if h : 0 < prob ρ (A 0) (Δ 0) then
        prob ρ (A 0) (Δ 0) *
          seqProbFin (ludersUpdate ρ (A 0) (Δ 0) h) (fun i ↦ A i.succ) (fun i ↦ Δ i.succ)
      else 0

@[simp]
lemma seqProbFin_zero (ρ : QuantumState H) (A : Fin 0 → Observable H)
    (Δ : ∀ i, Set (Spectrum (A i))) :
    seqProbFin ρ A Δ = 1 :=
  rfl

lemma seqProbFin_succ_of_pos (ρ : QuantumState H) {m : ℕ} (A : Fin (m + 1) → Observable H)
    (Δ : ∀ i, Set (Spectrum (A i))) (h : 0 < prob ρ (A 0) (Δ 0)) :
    seqProbFin ρ A Δ =
      prob ρ (A 0) (Δ 0) *
        seqProbFin (ludersUpdate ρ (A 0) (Δ 0) h) (fun i ↦ A i.succ) (fun i ↦ Δ i.succ) := by
  simp only [seqProbFin, h, ↓reduceDIte]

lemma seqProbFin_succ_of_eq_zero (ρ : QuantumState H) {m : ℕ} (A : Fin (m + 1) → Observable H)
    (Δ : ∀ i, Set (Spectrum (A i))) (hz : prob ρ (A 0) (Δ 0) = 0) :
    seqProbFin ρ A Δ = 0 := by
  have hnot : ¬ 0 < prob ρ (A 0) (Δ 0) := by linarith
  simp only [seqProbFin, hnot, ↓reduceDIte]

lemma seqProbFin_nonneg {m : ℕ} (ρ : QuantumState H) (A : Fin m → Observable H)
    (Δ : ∀ i, Set (Spectrum (A i))) :
    0 ≤ seqProbFin ρ A Δ := by
  induction m generalizing ρ with
  | zero => simp
  | succ m ih =>
    by_cases h : 0 < prob ρ (A 0) (Δ 0)
    · rw [seqProbFin_succ_of_pos ρ A Δ h]
      exact mul_nonneg h.le (ih _ _ _)
    · rw [seqProbFin_succ_of_eq_zero ρ A Δ (le_antisymm (not_lt.mp h) (prob_nonneg _ _ _))]

lemma seqProbFin_le_one {m : ℕ} (ρ : QuantumState H) (A : Fin m → Observable H)
    (Δ : ∀ i, Set (Spectrum (A i))) :
    seqProbFin ρ A Δ ≤ 1 := by
  induction m generalizing ρ with
  | zero => simp
  | succ m ih =>
    by_cases h : 0 < prob ρ (A 0) (Δ 0)
    · rw [seqProbFin_succ_of_pos ρ A Δ h]
      exact le_trans (mul_le_of_le_one_right h.le (ih _ _ _)) (prob_le_one _ _ _)
    · rw [seqProbFin_succ_of_eq_zero ρ A Δ (le_antisymm (not_lt.mp h) (prob_nonneg _ _ _))]
      exact zero_le_one

/-- Trace representation of `seqProbFin` in terms of `seqLudersOp`. -/
lemma coe_seqProbFin_eq_trace {m : ℕ} (ρ : QuantumState H) (A : Fin m → Observable H)
    (Δ : ∀ i, Set (Spectrum (A i))) :
    (seqProbFin ρ A Δ : ℂ) = LinearMap.trace ℂ H (seqLudersOp A Δ ρ.1 : H →ₗ[ℂ] H) := by
  induction m generalizing ρ with
  | zero => simp
  | succ m ih =>
    rw [seqLudersOp_succ_head]
    by_cases h : 0 < prob ρ (A 0) (Δ 0)
    · rw [seqProbFin_succ_of_pos ρ A Δ h, Complex.ofReal_mul, ih]
      have hlud : ludersOp (A 0) (Δ 0) ρ.1 =
          (prob ρ (A 0) (Δ 0) : ℂ) • (ludersUpdate ρ (A 0) (Δ 0) h).1 := by
        rw [coe_ludersUpdate, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          mul_inv_cancel₀ h.ne', Complex.ofReal_one, one_smul]
      rw [hlud, seqLudersOp_smul, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
    · have hz : prob ρ (A 0) (Δ 0) = 0 := le_antisymm (not_lt.mp h) (prob_nonneg _ _ _)
      rw [seqProbFin_succ_of_eq_zero ρ A Δ hz, Complex.ofReal_zero,
        ludersOp_eq_zero_of_prob_eq_zero ρ (A 0) (Δ 0) hz, seqLudersOp_zero,
        ContinuousLinearMap.toLinearMap_zero, map_zero]

lemma seqProbFin_one (ρ : QuantumState H) (A : Fin 1 → Observable H)
    (Δ : ∀ i, Set (Spectrum (A i))) :
    seqProbFin ρ A Δ = prob ρ (A 0) (Δ 0) := by
  by_cases h : 0 < prob ρ (A 0) (Δ 0)
  · rw [seqProbFin_succ_of_pos ρ A Δ h, seqProbFin_zero, mul_one]
  · have hz : prob ρ (A 0) (Δ 0) = 0 := le_antisymm (not_lt.mp h) (prob_nonneg _ _ _)
    rw [seqProbFin_succ_of_eq_zero ρ A Δ hz, hz]

/-- Helper packaging two observables into a `Fin 2`-indexed family. -/
def twoObs (A B : Observable H) : Fin 2 → Observable H
  | ⟨0, _⟩ => A
  | ⟨1, _⟩ => B

/-- Helper packaging two spectral subsets into a dependent `Fin 2` family over `twoObs A B`. -/
def twoSets {A B : Observable H} (Δ : Set (Spectrum A)) (Γ' : Set (Spectrum B)) :
    ∀ i : Fin 2, Set (Spectrum (twoObs A B i))
  | ⟨0, _⟩ => Δ
  | ⟨1, _⟩ => Γ'

lemma seqProbFin_two (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A))
    (B : Observable H) (Γ' : Set (Spectrum B)) :
    seqProbFin ρ (twoObs A B) (twoSets Δ Γ') = seqProb ρ A Δ B Γ' := by
  rw [seqProb_eq_mul_seqCondProb]
  by_cases h : 0 < prob ρ A Δ
  · rw [seqProbFin_succ_of_pos ρ (twoObs A B) (twoSets Δ Γ') h,
      seqCondProb_of_pos ρ A Δ B Γ' h, seqProbFin_one]
    rfl
  · have hz : prob ρ A Δ = 0 := le_antisymm (not_lt.mp h) (prob_nonneg _ _ _)
    rw [seqProbFin_succ_of_eq_zero ρ (twoObs A B) (twoSets Δ Γ') hz, hz, zero_mul]

/-- Iterated sequential Lüders state update
$T_{[\hat{A}_{m-1} \in \Delta_{m-1}]} \circ \dots \circ T_{[\hat{A}_0 \in \Delta_0]}(\hat{\rho})$,
defined when $P_{\hat{\rho}}[\hat{A}_0 \in \Delta_0, \dots, \hat{A}_{m-1} \in \Delta_{m-1}] > 0$. -/
noncomputable def seqLudersUpdate {m : ℕ} (ρ : QuantumState H) (A : Fin m → Observable H)
    (Δ : ∀ i, Set (Spectrum (A i))) (hpos : 0 < seqProbFin ρ A Δ) : QuantumState H :=
  ⟨((seqProbFin ρ A Δ)⁻¹ : ℂ) • seqLudersOp A Δ ρ.1, by
    rw [QuantumInformation.isDensityOperator_iff]
    refine ⟨?_, ?_⟩
    · have hinv : (0 : ℂ) ≤ ((seqProbFin ρ A Δ)⁻¹ : ℝ) :=
        Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr hpos.le, rfl⟩
      rw [ContinuousLinearMap.toLinearMap_smul, ← Complex.ofReal_inv]
      exact ((ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
        (seqLudersOp_isPositive A Δ ρ.clm_isPositive)).smul_of_nonneg hinv
    · rw [ContinuousLinearMap.toLinearMap_smul, map_smul, ← coe_seqProbFin_eq_trace, smul_eq_mul]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')⟩

@[simp]
lemma coe_seqLudersUpdate {m : ℕ} (ρ : QuantumState H) (A : Fin m → Observable H)
    (Δ : ∀ i, Set (Spectrum (A i))) (hpos : 0 < seqProbFin ρ A Δ) :
    (seqLudersUpdate ρ A Δ hpos).1 = ((seqProbFin ρ A Δ)⁻¹ : ℂ) • seqLudersOp A Δ ρ.1 :=
  rfl

@[simp]
lemma seqLudersUpdate_zero (ρ : QuantumState H) (A : Fin 0 → Observable H)
    (Δ : ∀ i, Set (Spectrum (A i))) (hpos : 0 < seqProbFin ρ A Δ) :
    seqLudersUpdate ρ A Δ hpos = ρ := by
  ext x
  simp [coe_seqLudersUpdate]

lemma seqLudersUpdate_succ_head {m : ℕ} (ρ : QuantumState H) (A : Fin (m + 1) → Observable H)
    (Δ : ∀ i, Set (Spectrum (A i))) (hpos : 0 < seqProbFin ρ A Δ) :
    have h0 : 0 < prob ρ (A 0) (Δ 0) := by
      by_contra hnot
      have hz : prob ρ (A 0) (Δ 0) = 0 := le_antisymm (not_lt.mp hnot) (prob_nonneg _ _ _)
      rw [seqProbFin_succ_of_eq_zero ρ A Δ hz] at hpos
      exact lt_irrefl 0 hpos
    have htail : 0 < seqProbFin (ludersUpdate ρ (A 0) (Δ 0) h0)
        (fun i ↦ A i.succ) (fun i ↦ Δ i.succ) := by
      by_contra hnot
      have hle : seqProbFin (ludersUpdate ρ (A 0) (Δ 0) h0)
          (fun i ↦ A i.succ) (fun i ↦ Δ i.succ) ≤ 0 := not_lt.mp hnot
      have hz : seqProbFin (ludersUpdate ρ (A 0) (Δ 0) h0)
          (fun i ↦ A i.succ) (fun i ↦ Δ i.succ) = 0 :=
        le_antisymm hle (seqProbFin_nonneg _ _ _)
      rw [seqProbFin_succ_of_pos ρ A Δ h0, hz, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    seqLudersUpdate ρ A Δ hpos =
      seqLudersUpdate (ludersUpdate ρ (A 0) (Δ 0) h0) (fun i ↦ A i.succ) (fun i ↦ Δ i.succ)
        htail := by
  intro h0 htail
  apply QuantumState.ext
  rw [coe_seqLudersUpdate, coe_seqLudersUpdate, seqLudersOp_succ_head, coe_ludersUpdate]
  have hlud : ludersOp (A 0) (Δ 0) ρ.1 =
      (prob ρ (A 0) (Δ 0) : ℂ) • ((prob ρ (A 0) (Δ 0))⁻¹ : ℂ) • ludersOp (A 0) (Δ 0) ρ.1 := by
    rw [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ h0.ne',
      Complex.ofReal_one, one_smul]
  conv_lhs => rw [hlud]
  rw [seqLudersOp_smul, smul_smul, seqProbFin_succ_of_pos ρ A Δ h0]
  push_cast
  have hne1 : (prob ρ (A 0) (Δ 0) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hne2 : (seqProbFin (ludersUpdate ρ (A 0) (Δ 0) h0)
      (fun i ↦ A i.succ) (fun i ↦ Δ i.succ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htail.ne'
  congr 1
  field_simp [hne1, hne2]

/-- Peeling off the last observable in `seqProbFin`:
$P_{\hat{\rho}}[\hat{A}_0 \in \Delta_0, \dots, \hat{A}_m \in \Delta_m] =
P_{\hat{\rho}}[\hat{A}_0 \in \Delta_0, \dots, \hat{A}_{m-1} \in \Delta_{m-1}] \cdot
P_{T_{\text{prefix}}(\hat{\rho})}[\hat{A}_m \in \Delta_m]$. -/
theorem seqProbFin_succ_last {m : ℕ} (ρ : QuantumState H) (A : Fin (m + 1) → Observable H)
    (Δ : ∀ i, Set (Spectrum (A i))) :
    seqProbFin ρ A Δ =
      if h : 0 < seqProbFin ρ (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) then
        seqProbFin ρ (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) *
          prob (seqLudersUpdate ρ (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) h)
            (A (Fin.last m)) (Δ (Fin.last m))
      else 0 := by
  rw [← Complex.ofReal_inj, coe_seqProbFin_eq_trace, seqLudersOp_succ_last]
  by_cases h : 0 < seqProbFin ρ (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc)
  · simp only [h, ↓reduceDIte, Complex.ofReal_mul]
    have hprefix : seqLudersOp (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) ρ.1 =
        (seqProbFin ρ (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) : ℂ) •
          (seqLudersUpdate ρ (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) h).1 := by
      rw [coe_seqLudersUpdate, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        mul_inv_cancel₀ h.ne', Complex.ofReal_one, one_smul]
    rw [hprefix, ludersOp_smul, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
      trace_ludersOp]
  · simp only [h, ↓reduceDIte, Complex.ofReal_zero]
    have hz : seqProbFin ρ (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) = 0 :=
      le_antisymm (not_lt.mp h) (seqProbFin_nonneg _ _ _)
    have htr : LinearMap.trace ℂ H
        (seqLudersOp (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) ρ.1 : H →ₗ[ℂ] H) = 0 := by
      rw [← coe_seqProbFin_eq_trace, hz, Complex.ofReal_zero]
    have hzero : seqLudersOp (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) ρ.1 = 0 :=
      eq_zero_of_isPositive_of_trace_eq_zero (seqLudersOp_isPositive _ _ ρ.clm_isPositive) htr
    rw [hzero, ludersOp_zero, ContinuousLinearMap.toLinearMap_zero, map_zero]

lemma seqProbFin_succ_last_pos {m : ℕ} (ρ : QuantumState H) (A : Fin (m + 1) → Observable H)
    (Δ : ∀ i, Set (Spectrum (A i))) (hpos : 0 < seqProbFin ρ A Δ) :
    ∃ (hpre : 0 < seqProbFin ρ (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc)),
      0 < prob (seqLudersUpdate ρ (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) hpre)
          (A (Fin.last m)) (Δ (Fin.last m)) ∧
        seqProbFin ρ A Δ =
          seqProbFin ρ (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) *
            prob (seqLudersUpdate ρ (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) hpre)
              (A (Fin.last m)) (Δ (Fin.last m)) := by
  have hrec := seqProbFin_succ_last ρ A Δ
  by_cases hpre : 0 < seqProbFin ρ (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc)
  · simp only [hpre, ↓reduceDIte] at hrec
    have hlast : 0 < prob (seqLudersUpdate ρ (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) hpre)
        (A (Fin.last m)) (Δ (Fin.last m)) := by
      by_contra hnot
      have hz : prob (seqLudersUpdate ρ (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) hpre)
          (A (Fin.last m)) (Δ (Fin.last m)) = 0 :=
        le_antisymm (not_lt.mp hnot) (prob_nonneg _ _ _)
      rw [hz, mul_zero] at hrec
      linarith
    exact ⟨hpre, hlast, hrec⟩
  · simp only [hpre, ↓reduceDIte] at hrec
    linarith

lemma seqLudersUpdate_succ_last {m : ℕ} (ρ : QuantumState H) (A : Fin (m + 1) → Observable H)
    (Δ : ∀ i, Set (Spectrum (A i))) (hpos : 0 < seqProbFin ρ A Δ) :
    have hpre : 0 < seqProbFin ρ (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) :=
      (seqProbFin_succ_last_pos ρ A Δ hpos).choose
    have hlast : 0 < prob (seqLudersUpdate ρ (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) hpre)
        (A (Fin.last m)) (Δ (Fin.last m)) :=
      (seqProbFin_succ_last_pos ρ A Δ hpos).choose_spec.1
    seqLudersUpdate ρ A Δ hpos =
      ludersUpdate (seqLudersUpdate ρ (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) hpre)
        (A (Fin.last m)) (Δ (Fin.last m)) hlast := by
  intro hpre hlast
  have hrec : seqProbFin ρ A Δ =
      seqProbFin ρ (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) *
        prob (seqLudersUpdate ρ (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) hpre)
          (A (Fin.last m)) (Δ (Fin.last m)) :=
    (seqProbFin_succ_last_pos ρ A Δ hpos).choose_spec.2
  apply QuantumState.ext
  rw [coe_seqLudersUpdate, coe_ludersUpdate, coe_seqLudersUpdate, seqLudersOp_succ_last,
    ludersOp_smul, smul_smul, hrec]
  push_cast
  congr 1
  have hne1 : (seqProbFin ρ (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpre.ne'
  have hne2 : (prob (seqLudersUpdate ρ (fun i ↦ A i.castSucc) (fun i ↦ Δ i.castSucc) hpre)
      (A (Fin.last m)) (Δ (Fin.last m)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlast.ne'
  field_simp [hne1, hne2]

/-- Sequential conditional probability given a finite prefix of measurements:
$P_{\hat{\rho}}[\hat{B} \in \Gamma' \mid \hat{A}_0 \in \Delta_0, \dots,
\hat{A}_{m-1} \in \Delta_{m-1}]$, defined via `seqLudersUpdate` and totalized to `0` when the
conditioning sequence has zero probability. -/
noncomputable def seqCondProbFin (ρ : QuantumState H) {m : ℕ} (A : Fin m → Observable H)
    (Δ : ∀ i : Fin m, Set (Spectrum (A i))) (B : Observable H) (Γ' : Set (Spectrum B)) : ℝ :=
  if h : 0 < seqProbFin ρ A Δ then prob (seqLudersUpdate ρ A Δ h) B Γ' else 0

lemma seqCondProbFin_def (ρ : QuantumState H) {m : ℕ} (A : Fin m → Observable H)
    (Δ : ∀ i : Fin m, Set (Spectrum (A i))) (B : Observable H) (Γ' : Set (Spectrum B)) :
    seqCondProbFin ρ A Δ B Γ' =
      if h : 0 < seqProbFin ρ A Δ then prob (seqLudersUpdate ρ A Δ h) B Γ' else 0 :=
  rfl

lemma seqCondProbFin_of_pos (ρ : QuantumState H) {m : ℕ} (A : Fin m → Observable H)
    (Δ : ∀ i : Fin m, Set (Spectrum (A i))) (B : Observable H) (Γ' : Set (Spectrum B))
    (h : 0 < seqProbFin ρ A Δ) :
    seqCondProbFin ρ A Δ B Γ' = prob (seqLudersUpdate ρ A Δ h) B Γ' := by
  simp only [seqCondProbFin, h, ↓reduceDIte]

lemma seqCondProbFin_of_eq_zero (ρ : QuantumState H) {m : ℕ} (A : Fin m → Observable H)
    (Δ : ∀ i : Fin m, Set (Spectrum (A i))) (B : Observable H) (Γ' : Set (Spectrum B))
    (hz : seqProbFin ρ A Δ = 0) :
    seqCondProbFin ρ A Δ B Γ' = 0 := by
  have hnot : ¬ 0 < seqProbFin ρ A Δ := by linarith
  simp only [seqCondProbFin, hnot, ↓reduceDIte]

/-- Product formula for finite sequential measurements:
$P_{\hat{\rho}}[\hat{A}_0 \in \Delta_0, \dots, \hat{A}_{m-1} \in \Delta_{m-1}] =
\prod_{i=0}^{m-1} P_{\hat{\rho}}[\hat{A}_i \in \Delta_i \mid
\hat{A}_0 \in \Delta_0, \dots, \hat{A}_{i-1} \in \Delta_{i-1}]$. -/
theorem seqProbFin_eq_prod : ∀ {m : ℕ} (ρ : QuantumState H) (A : Fin m → Observable H)
    (Δ : ∀ i : Fin m, Set (Spectrum (A i))),
    seqProbFin ρ A Δ = ∏ i : Fin m,
      seqCondProbFin ρ (fun j : Fin i.val ↦ A (Fin.castLE (Nat.le_of_lt i.isLt) j))
        (fun j ↦ Δ (Fin.castLE (Nat.le_of_lt i.isLt) j)) (A i) (Δ i)
  | 0, _, _, _ => by simp
  | m + 1, ρ, A, Δ => by
    rw [Fin.prod_univ_castSucc]
    let A' : Fin m → Observable H := fun i ↦ A i.castSucc
    let Δ' : ∀ i : Fin m, Set (Spectrum (A' i)) := fun i ↦ Δ i.castSucc
    have ih := seqProbFin_eq_prod ρ A' Δ'
    have hprod_eq :
        ∏ k : Fin m,
          seqCondProbFin ρ
            (fun j : Fin k.castSucc.val ↦ A (Fin.castLE (Nat.le_of_lt k.castSucc.isLt) j))
            (fun j ↦ Δ (Fin.castLE (Nat.le_of_lt k.castSucc.isLt) j))
            (A k.castSucc) (Δ k.castSucc) =
          seqProbFin ρ A' Δ' := by
      rw [ih]
      refine Finset.prod_congr rfl fun k _ ↦ rfl
    have hlast_term :
        seqCondProbFin ρ
          (fun j : Fin (Fin.last m).val ↦ A (Fin.castLE (Nat.le_of_lt (Fin.last m).isLt) j))
          (fun j ↦ Δ (Fin.castLE (Nat.le_of_lt (Fin.last m).isLt) j))
          (A (Fin.last m)) (Δ (Fin.last m)) =
          seqCondProbFin ρ A' Δ' (A (Fin.last m)) (Δ (Fin.last m)) := rfl
    rw [hprod_eq, hlast_term, seqProbFin_succ_last, seqCondProbFin_def]
    by_cases h : 0 < seqProbFin ρ A' Δ'
    · simp only [A', Δ', h, ↓reduceDIte]
    · simp only [A', Δ', h, ↓reduceDIte, mul_zero]

theorem seqProbFin_eq_sum_singletons {m : ℕ} (ρ : QuantumState H) (A : Fin m → Observable H)
    (Δ : ∀ i : Fin m, Set (Spectrum (A i))) :
    seqProbFin ρ A Δ = ∑ x : (∀ i : Fin m, Spectrum (A i)),
      (Set.univ.pi Δ).indicator (fun x ↦ seqProbFin ρ A (fun i ↦ {x i})) x := by
  classical
  rw [← Complex.ofReal_inj, coe_seqProbFin_eq_trace, seqLudersOp_sum_singletons,
    ContinuousLinearMap.toLinearMap_sum, map_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ Set.univ.pi Δ
  · simp only [Set.indicator_of_mem hx, coe_seqProbFin_eq_trace]
  · simp only [Set.indicator_of_notMem hx, ContinuousLinearMap.toLinearMap_zero, map_zero,
      Complex.ofReal_zero]

private lemma seqProbFin_univ_aux : ∀ {m : ℕ} (ρ : QuantumState H) (A : Fin m → Observable H),
    seqProbFin ρ A (fun _ ↦ Set.univ) = 1
  | 0, _, _ => rfl
  | _ + 1, ρ, A => by
    have h1 : prob ρ (A 0) Set.univ = 1 := prob_univ ρ (A 0)
    have hpos : 0 < prob ρ (A 0) Set.univ := by rw [h1]; exact zero_lt_one
    rw [seqProbFin_succ_of_pos ρ A (fun _ ↦ Set.univ) hpos, h1, one_mul]
    exact seqProbFin_univ_aux (ludersUpdate ρ (A 0) Set.univ hpos) (fun i ↦ A i.succ)

@[simp]
lemma seqProbFin_univ {m : ℕ} (ρ : QuantumState H) (A : Fin m → Observable H) :
    seqProbFin ρ A (fun _ ↦ Set.univ) = 1 :=
  seqProbFin_univ_aux ρ A

/-- Probability measure $P_{\hat{\rho}}[\hat{A}_0, \dots, \hat{A}_{m-1} \in \cdot]$ on the product
spectrum $\prod_{i=0}^{m-1} \sigma(\hat{A}_i)$ induced by a finite sequence of observables. -/
noncomputable def seqProbFinMeasure {m : ℕ} (ρ : QuantumState H) (A : Fin m → Observable H) :
    MeasureTheory.Measure (∀ i : Fin m, Spectrum (A i)) :=
  MeasureTheory.Measure.sum fun x : (∀ i : Fin m, Spectrum (A i)) ↦
    ENNReal.ofReal (seqProbFin ρ A (fun i ↦ {x i})) • MeasureTheory.Measure.dirac x

@[simp]
lemma seqProbFinMeasure_apply {m : ℕ} (ρ : QuantumState H) (A : Fin m → Observable H)
    (S : Set (∀ i : Fin m, Spectrum (A i))) :
    seqProbFinMeasure ρ A S = ENNReal.ofReal
      (∑ x : (∀ i : Fin m, Spectrum (A i)),
        S.indicator (fun x ↦ seqProbFin ρ A (fun i ↦ {x i})) x) := by
  classical
  have hmeas : MeasurableSet S := MeasurableSet.of_discrete (s := S)
  rw [seqProbFinMeasure, MeasureTheory.Measure.sum_apply _ hmeas]
  simp only [smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply]
  rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ by
    by_cases hx : x ∈ S
    · simp [hx, seqProbFin_nonneg]
    · simp [hx])]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ S <;> simp [hx]

theorem seqProbFinMeasure_apply_pi {m : ℕ} (ρ : QuantumState H) (A : Fin m → Observable H)
    (Δ : ∀ i : Fin m, Set (Spectrum (A i))) :
    seqProbFinMeasure ρ A (Set.univ.pi Δ) = ENNReal.ofReal (seqProbFin ρ A Δ) := by
  rw [seqProbFinMeasure_apply, seqProbFin_eq_sum_singletons]

lemma seqProbFinMeasure_real_pi {m : ℕ} (ρ : QuantumState H) (A : Fin m → Observable H)
    (Δ : ∀ i : Fin m, Set (Spectrum (A i))) :
    (seqProbFinMeasure ρ A).real (Set.univ.pi Δ) = seqProbFin ρ A Δ := by
  rw [MeasureTheory.measureReal_def, seqProbFinMeasure_apply_pi,
    ENNReal.toReal_ofReal (seqProbFin_nonneg ρ A Δ)]

instance instIsProbabilityMeasureSeqProbFinMeasure {m : ℕ} (ρ : QuantumState H)
    (A : Fin m → Observable H) :
    MeasureTheory.IsProbabilityMeasure (seqProbFinMeasure ρ A) where
  measure_univ := by
    have huniv : (Set.univ : Set (∀ i : Fin m, Spectrum (A i))) =
        Set.univ.pi (fun _ ↦ Set.univ) := by
      ext x; simp
    rw [huniv, seqProbFinMeasure_apply_pi, seqProbFin_univ, ENNReal.ofReal_one]

end MultiSequential

end Papers.arxiv_2502_15615
