module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Generalization Guarantees for Representation Learning via Data-Dependent
   Gaussian Mixture Priors", arXiv:2502.15540 (v2), https://arxiv.org/abs/2502.15540. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15540.GeneralizationBounds
public import Papers.arxiv_2502_15540.NonSymmetricPriors
public import Mathlib.Probability.Distributions.Gaussian.Real
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.KullbackLeibler.MixtureCovering
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Partially Symmetric Priors, Generalization Bound, and Continuous-Feature Witnesses

Label-preserving permutation symmetrization, $(\varepsilon, \delta)$-partially symmetric priors,
repaired $h_D$ generalization bounds, and continuous-feature witnesses/counterexamples ($X = U =
\mathbb{R}$) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_15540.labelPreservingPerms`, `symmetrizePrior`,
  `isSymmetricPrior_symmetrizePrior`: label-preserving permutations and uniform symmetrization.
* `Papers.arxiv_2502_15540.priorLatentLaw`, `IsPartiallySymmetricPrior`,
  `restrict_le_smul_symmetrizePrior`: prior-latent law and partial-symmetry domination.
* `Papers.arxiv_2502_15540.partially_symmetric_exp_bound_sharp_ennreal`,
  `partially_symmetric_exp_bound_ennreal`, `partially_symmetric_exp_bound_sharp`,
  `partially_symmetric_exp_bound`, `partially_symmetric_exp_bound_ge_ten`: Proposition 2 bounds.
* `Papers.arxiv_2502_15540.exists_differentiallyPrivatePrior_witness`,
  `exists_partiallySymmetric_not_symmetric_witness`, `counterexample_unscaled_dp_prior_tail_bound`,
  `counterexample_unscaled_partially_symmetric_exp_bound`: witnesses and $n = 10$ counterexamples.

## Source correspondence & errata

* `arXiv:2502.15540v2`, Appendices D.2 and G.4.
* Propositions 1 and 2 omit the $2 / \ln 2$ bit-to-nat conversion factor; refuted at $n = 10$.
-/

public section

namespace Papers.arxiv_2502_15540

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal
private abbrev PArg (X : Type*) (C n : ℕ) (We : Type*) :=
  (Fin n → X × Fin C) × (Fin n → X × Fin C) × We
private abbrev BArg (X : Type*) (C n : ℕ) (We Wd : Type*) :=
  (Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
private theorem log_two_lt_three_fourths : Real.log 2 < 3 / 4 := by
  rw [Real.log_lt_iff_lt_exp zero_lt_two]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, div_one, zero_add] at h
  linarith [show (2 : ℝ) < 1 + (3 / 4) ^ 1 / 1 + (3 / 4) ^ 2 / ↑(2 * 1) by norm_num]
private theorem isProbabilityMeasure_add_nnreal {α : Type*} [MeasurableSpace α] {a b : ℝ≥0}
    (hab : a + b = 1) (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IsProbabilityMeasure (a • μ₁ + b • μ₂) := ⟨by
  simp only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.coe_add, hab, ENNReal.coe_one]⟩
private theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert i s hi ih => simp [Finset.sum_insert hi, add_apply, ih]
private theorem measurable_comp_finite {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Finite β] [MeasurableSingletonClass β] [MeasurableSpace γ] (h : β → γ) {g : α → β}
    (hg : Measurable g) : Measurable (fun x ↦ h (g x)) :=
  fun s _ ↦ hg (Set.toFinite (h ⁻¹' s)).measurableSet

/-! ### 1. Label-Preserving Permutations and Symmetrized Priors -/

section LabelPreservingSymmetrization

/-- Finite set of permutations $\pi \in \mathrm{Perm}(2n)$ preserving
$(\mathbf{y}, \mathbf{y}')$. -/
noncomputable def labelPreservingPerms {n C : ℕ} (y y' : Fin n → Fin C) :
    Finset (Equiv.Perm (Fin (2 * n))) := by
  classical exact Finset.univ.filter fun π ↦ PreservesLabels y y' π

/-- Unfolding formula for `labelPreservingPerms`. -/
theorem labelPreservingPerms_def {n C : ℕ} (y y' : Fin n → Fin C) :
    labelPreservingPerms y y' = @Finset.filter _ (fun π ↦ PreservesLabels y y' π)
      (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `labelPreservingPerms`. -/
@[simp, grind =]
theorem mem_labelPreservingPerms {n C : ℕ} {y y' : Fin n → Fin C} {π : Equiv.Perm (Fin (2 * n))} :
    π ∈ labelPreservingPerms y y' ↔ PreservesLabels y y' π := by
  classical simp [labelPreservingPerms]

/-- The identity permutation belongs to `labelPreservingPerms y y'`. -/
theorem one_mem_labelPreservingPerms {n C : ℕ} (y y' : Fin n → Fin C) :
    (1 : Equiv.Perm (Fin (2 * n))) ∈ labelPreservingPerms y y' :=
  mem_labelPreservingPerms.mpr (preservesLabels_one y y')

/-- `labelPreservingPerms y y'` is nonempty. -/
theorem labelPreservingPerms_nonempty {n C : ℕ} (y y' : Fin n → Fin C) :
    (labelPreservingPerms y y').Nonempty := ⟨1, one_mem_labelPreservingPerms y y'⟩

/-- `labelPreservingPerms y y'` has positive cardinality. -/
theorem card_labelPreservingPerms_pos {n C : ℕ} (y y' : Fin n → Fin C) :
    0 < (labelPreservingPerms y y').card := (labelPreservingPerms_nonempty y y').card_pos

/-- Closure of `labelPreservingPerms y y'` under multiplication. -/
theorem mul_mem_labelPreservingPerms {n C : ℕ} {y y' : Fin n → Fin C}
    {π₁ π₂ : Equiv.Perm (Fin (2 * n))} (h₁ : π₁ ∈ labelPreservingPerms y y')
    (h₂ : π₂ ∈ labelPreservingPerms y y') : π₁ * π₂ ∈ labelPreservingPerms y y' :=
  mem_labelPreservingPerms.mpr
    ((mem_labelPreservingPerms.mp h₁).mul (mem_labelPreservingPerms.mp h₂))

/-- Closure of `labelPreservingPerms y y'` under inversion. -/
theorem inv_mem_labelPreservingPerms {n C : ℕ} {y y' : Fin n → Fin C}
    {π : Equiv.Perm (Fin (2 * n))} (hπ : π ∈ labelPreservingPerms y y') :
    π⁻¹ ∈ labelPreservingPerms y y' :=
  mem_labelPreservingPerms.mpr (mem_labelPreservingPerms.mp hπ).symm

variable {X U We : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace We] {C n : ℕ}

private noncomputable def symmetrizePriorFun (Q : Kernel (PArg X C n We) (Fin (2 * n) → U))
    (p : PArg X C n We) : Measure (Fin (2 * n) → U) :=
  ((labelPreservingPerms (datasetLabels p.1) (datasetLabels p.2.1)).card : ℝ≥0∞)⁻¹ •
    ∑ π ∈ labelPreservingPerms (datasetLabels p.1) (datasetLabels p.2.1), (Q p).map (permVec π)
private theorem measurable_symmetrizePriorFun (Q : Kernel (PArg X C n We) (Fin (2 * n) → U)) :
    Measurable (symmetrizePriorFun Q) := by
  have hl : Measurable fun p : PArg X C n We ↦ (datasetLabels p.1, datasetLabels p.2.1) :=
    (measurable_datasetLabels.comp measurable_fst).prodMk
      (measurable_datasetLabels.comp (measurable_fst.comp measurable_snd))
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have heq : ∀ p, symmetrizePriorFun Q p A =
      ((labelPreservingPerms (datasetLabels p.1) (datasetLabels p.2.1)).card : ℝ≥0∞)⁻¹ *
        ∑ π : Equiv.Perm (Fin (2 * n)), ({q : PArg X C n We | PreservesLabels
          (datasetLabels q.1) (datasetLabels q.2.1) π}).indicator
          (fun q ↦ Q q (permVec π ⁻¹' A)) p := fun p ↦ by
    rw [symmetrizePriorFun, smul_apply, smul_eq_mul, measure_finset_sum_apply]; congr 1
    rw [← Finset.sum_subset (Finset.subset_univ _) fun π _ hπ ↦
      Set.indicator_of_notMem (mt mem_labelPreservingPerms.mpr hπ) _]
    exact Finset.sum_congr rfl fun π hπ ↦ by rw [Measure.map_apply (measurable_permVec π) hA,
      Set.indicator_of_mem (mem_labelPreservingPerms.mp hπ)]
  simp_rw [heq]
  exact (measurable_comp_finite (fun yy' : (Fin n → Fin C) × (Fin n → Fin C) ↦
      ((labelPreservingPerms yy'.1 yy'.2).card : ℝ≥0∞)⁻¹) hl).mul
    (Finset.measurable_fun_sum Finset.univ fun π _ ↦ (Kernel.measurable_coe Q
      ((measurable_permVec π) hA)).indicator (hl (Set.toFinite {yy' :
        (Fin n → Fin C) × (Fin n → Fin C) | PreservesLabels yy'.1 yy'.2 π}).measurableSet))

/-- Uniform label-preserving permutation symmetrization $\tilde{\mathbf{Q}}$ of $\mathbf{Q}$. -/
noncomputable def symmetrizePrior
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U)) :
    Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U) :=
  ⟨symmetrizePriorFun Q, measurable_symmetrizePriorFun Q⟩

/-- Pointwise evaluation formula for `symmetrizePrior`. -/
@[simp, grind =]
theorem symmetrizePrior_apply
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    (p : (Fin n → X × Fin C) × (Fin n → X × Fin C) × We) :
    symmetrizePrior Q p =
      ((labelPreservingPerms (datasetLabels p.1) (datasetLabels p.2.1)).card : ℝ≥0∞)⁻¹ •
        ∑ π ∈ labelPreservingPerms (datasetLabels p.1) (datasetLabels p.2.1),
          (Q p).map (permVec π) := by rfl

/-- Symmetrizing a Markov prior kernel produces a Markov kernel. -/
instance instIsMarkovKernelSymmetrizePrior
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsMarkovKernel Q] : IsMarkovKernel (symmetrizePrior Q) := ⟨fun p ↦ ⟨by
  have hu : ∀ π : Equiv.Perm (Fin (2 * n)), ((Q p).map (permVec π)) Set.univ = 1 := fun π ↦ by
    rw [Measure.map_apply (measurable_permVec π) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  rw [symmetrizePrior_apply, smul_apply, smul_eq_mul, measure_finset_sum_apply,
    Finset.sum_congr rfl fun π _ ↦ hu π, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (card_labelPreservingPerms_pos _ _).ne')
    (ENNReal.natCast_ne_top _)⟩⟩

/-- The symmetrized prior `symmetrizePrior Q` satisfies `IsSymmetricPrior`. -/
theorem isSymmetricPrior_symmetrizePrior
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U)) :
    IsSymmetricPrior (symmetrizePrior Q) := by
  rw [isSymmetricPrior_iff]; intro s s' we σ hσ; simp only [symmetrizePrior_apply]
  have hσ_mem := mem_labelPreservingPerms.mpr hσ; ext A hA
  rw [Measure.map_apply (measurable_permVec σ) hA, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_finset_sum_apply, measure_finset_sum_apply]; congr 1
  have hcong : ∀ π ∈ labelPreservingPerms (datasetLabels s) (datasetLabels s'),
      ((Q (s, s', we)).map (permVec π)) (permVec σ ⁻¹' A) =
        ((Q (s, s', we)).map (permVec (π * σ))) A := fun π _ ↦ by
    rw [← Measure.map_apply (measurable_permVec σ) hA, Measure.map_map (measurable_permVec σ)
      (measurable_permVec π), show permVec σ ∘ permVec π = permVec (π * σ) from funext fun v ↦
      (permVec_mul π σ v).symm]
  have hmem : ∀ π, π ∈ labelPreservingPerms (datasetLabels s) (datasetLabels s') ↔
      Equiv.mulRight σ π ∈ labelPreservingPerms (datasetLabels s) (datasetLabels s') := fun π ↦
    ⟨fun hπ ↦ mul_mem_labelPreservingPerms hπ hσ_mem, fun hπσ ↦ by
      simpa [Equiv.coe_mulRight, mul_assoc] using
        mul_mem_labelPreservingPerms hπσ (inv_mem_labelPreservingPerms hσ_mem)⟩
  rw [Finset.sum_congr rfl hcong]
  exact Finset.sum_equiv (Equiv.mulRight σ) hmem (fun _ _ ↦ rfl)

end LabelPreservingSymmetrization

/-! ### 2. Partial Symmetry and Repaired In-Expectation Bound -/

section PartialSymmetry

variable {X U We Wd : Type*} [MeasurableSpace X] [MeasurableSpace U]
  [MeasurableSpace We] [MeasurableSpace Wd] {C n : ℕ}

/-- Marginal prior-latent joint law $P_{S'} P_{S, W_e} \mathbf{Q}$. -/
noncomputable def priorLatentLaw (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U)) :
    Measure (((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) × (Fin (2 * n) → U)) :=
  (sampleLaw μ n ⊗ₘ (Kernel.const (Fin n → X × Fin C) (sampleLaw μ n) ×ₖ Kernel.fst alg)) ⊗ₘ Q

/-- Unfolding formula for `priorLatentLaw`. -/
theorem priorLatentLaw_def (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U)) :
    priorLatentLaw μ n alg Q = (sampleLaw μ n ⊗ₘ
      (Kernel.const (Fin n → X × Fin C) (sampleLaw μ n) ×ₖ Kernel.fst alg)) ⊗ₘ Q := by rfl

/-- `priorLatentLaw` is a probability measure for probability $\mu$ and Markov `alg` and `Q`. -/
instance instIsProbabilityMeasurePriorLatentLaw (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel Q] :
    IsProbabilityMeasure (priorLatentLaw μ n alg Q) := by rw [priorLatentLaw_def]; infer_instance

/-- Marginalizing `fullLawP2` over $W_d$ and $(\hat{\mathbf{Y}}, \hat{\mathbf{Y}}')$ recovers
`priorLatentLaw`. -/
theorem map_fullLawP2_to_priorLatentLaw (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd)) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel dec] [IsMarkovKernel Q] :
    (fullLawP2 μ n alg dec Q).map (fun q ↦ ((q.1.1, q.1.2.1, q.1.2.2.1), q.2.1)) =
      priorLatentLaw μ n alg Q := by
  let Φ (q : BArg X C n We Wd × ((Fin (2 * n) → U) × (Fin (2 * n) → Fin C))) :=
    ((q.1.1, q.1.2.1, q.1.2.2.1), q.2.1)
  have hΦ : Measurable Φ := by unfold Φ; fun_prop
  ext E hE; rw [Measure.map_apply hΦ hE, fullLawP2_def, priorLatentLaw_def,
    Measure.compProd_apply (hΦ hE), Measure.compProd_apply hE]
  let f : PArg X C n We → ℝ≥0∞ := fun r ↦ Q r (Prod.mk r ⁻¹' E)
  have hf : Measurable f := Kernel.measurable_kernel_prodMk_left hE
  simp_rw [show ∀ p : BArg X C n We Wd, priorJoint2nKernel n dec Q p (Prod.mk p ⁻¹' (Φ ⁻¹' E)) =
      f (p.1, p.2.1, p.2.2.1) from fun p ↦ by
    rw [priorJoint2nKernel_apply, show Prod.mk p ⁻¹' (Φ ⁻¹' E) = (Prod.mk (p.1, p.2.1, p.2.2.1) ⁻¹'
      E) ×ˢ Set.univ by ext; simp [Φ], Measure.compProd_apply_prod (measurable_prodMk_left hE)
      MeasurableSet.univ]; simp [f]]
  rw [baseSS'WLaw_def, Measure.lintegral_compProd (f := fun p : BArg X C n We Wd ↦
      f (p.1, p.2.1, p.2.2.1)) (hf.comp (by fun_prop)), Measure.lintegral_compProd (f := f) hf]
  refine lintegral_congr fun s ↦ ?_
  simp only [Kernel.prod_apply, Kernel.const_apply, Kernel.fst_apply]
  rw [MeasureTheory.lintegral_prod (f := fun b : (Fin n → X × Fin C) × (We × Wd) ↦
      f (s, b.1, b.2.1)) (hf.comp (by fun_prop)).aemeasurable,
    MeasureTheory.lintegral_prod (f := fun b : (Fin n → X × Fin C) × We ↦ f (s, b))
      (hf.comp (by fun_prop)).aemeasurable]
  exact lintegral_congr fun s' ↦
    (lintegral_map (f := fun we ↦ f (s, s', we)) (hf.comp (by fun_prop)) measurable_fst).symm

/-- A conditional prior $\mathbf{Q}$ is $(\varepsilon, \delta)$-partially symmetric for `alg`
under $\mu$ if there exists a measurable event $E$ of `priorLatentLaw`-measure $\ge 1 - \delta$
where $\mathbf{Q}|_E \le e^\varepsilon \cdot \mathbf{Q} \circ \pi^{-1}$ for every
label-preserving $\pi$. -/
def IsPartiallySymmetricPrior (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    (ε δ : ℝ) : Prop :=
  ∃ E : Set (((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) × (Fin (2 * n) → U)),
    MeasurableSet E ∧ 1 - δ ≤ (priorLatentLaw μ n alg Q).real E ∧
    ∀ s s' we (π : Equiv.Perm (Fin (2 * n))), PreservesLabels (datasetLabels s) (datasetLabels s') π
      → (Q (s, s', we)).restrict {u | ((s, s', we), u) ∈ E} ≤
          ENNReal.ofReal (Real.exp ε) • (Q (s, s', we)).map (permVec π)

/-- Unfolding formula for `IsPartiallySymmetricPrior`. -/
theorem isPartiallySymmetricPrior_def (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U)) (ε δ : ℝ) :
    IsPartiallySymmetricPrior μ n alg Q ε δ =
      (∃ E : Set (((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) × (Fin (2 * n) → U)),
        MeasurableSet E ∧ 1 - δ ≤ (priorLatentLaw μ n alg Q).real E ∧
        ∀ s s' we (π : Equiv.Perm (Fin (2 * n))),
          PreservesLabels (datasetLabels s) (datasetLabels s') π →
            (Q (s, s', we)).restrict {u | ((s, s', we), u) ∈ E} ≤
              ENNReal.ofReal (Real.exp ε) • (Q (s, s', we)).map (permVec π)) := by rfl

/-- Characterization of `IsPartiallySymmetricPrior`. -/
@[simp, grind =]
theorem isPartiallySymmetricPrior_iff (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U)) (ε δ : ℝ) :
    IsPartiallySymmetricPrior μ n alg Q ε δ ↔
      ∃ E : Set (((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) × (Fin (2 * n) → U)),
        MeasurableSet E ∧ 1 - δ ≤ (priorLatentLaw μ n alg Q).real E ∧
        ∀ s s' we (π : Equiv.Perm (Fin (2 * n))),
          PreservesLabels (datasetLabels s) (datasetLabels s') π →
            (Q (s, s', we)).restrict {u | ((s, s', we), u) ∈ E} ≤
              ENNReal.ofReal (Real.exp ε) • (Q (s, s', we)).map (permVec π) := by rfl

/-- Every symmetric conditional prior is $(0, 0)$-partially symmetric. -/
theorem IsSymmetricPrior.isPartiallySymmetricPrior (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    {Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U)}
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel Q]
    (hQ : IsSymmetricPrior Q) : IsPartiallySymmetricPrior μ n alg Q 0 0 :=
  ⟨Set.univ, MeasurableSet.univ, by simp, fun s s' we π hπ ↦ by
    simp [(isSymmetricPrior_iff Q).mp hQ s s' we π hπ]⟩

/-- On the good event $E$, $\mathbf{Q}|_E \le e^\varepsilon \tilde{\mathbf{Q}}$. -/
theorem restrict_le_smul_symmetrizePrior
    {Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U)}
    {E : Set (((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) × (Fin (2 * n) → U))}
    {ε : ℝ} (s s' : Fin n → X × Fin C) (we : We)
    (hE : ∀ π : Equiv.Perm (Fin (2 * n)),
      PreservesLabels (datasetLabels s) (datasetLabels s') π →
        (Q (s, s', we)).restrict {u | ((s, s', we), u) ∈ E} ≤
          ENNReal.ofReal (Real.exp ε) • (Q (s, s', we)).map (permVec π)) :
    (Q (s, s', we)).restrict {u | ((s, s', we), u) ∈ E} ≤
      ENNReal.ofReal (Real.exp ε) • symmetrizePrior Q (s, s', we) := by
  set perms := labelPreservingPerms (datasetLabels s) (datasetLabels s')
  set μ₀ := (Q (s, s', we)).restrict {u | ((s, s', we), u) ∈ E}
  have hne0 : (perms.card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_labelPreservingPerms_pos _ _).ne'
  intro A; have hsum : (perms.card : ℝ≥0∞) * μ₀ A ≤ ENNReal.ofReal (Real.exp ε) *
      ∑ π ∈ perms, ((Q (s, s', we)).map (permVec π)) A := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum]
    exact Finset.sum_le_sum fun π hπ ↦ hE π (mem_labelPreservingPerms.mp hπ) A
  have hmul : (perms.card : ℝ≥0∞)⁻¹ * ((perms.card : ℝ≥0∞) * μ₀ A) ≤ (perms.card : ℝ≥0∞)⁻¹ *
      (ENNReal.ofReal (Real.exp ε) * ∑ π ∈ perms, ((Q (s, s', we)).map (permVec π)) A) := by gcongr
  rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _), one_mul] at hmul
  exact hmul.trans_eq (by
    rw [symmetrizePrior_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      measure_finset_sum_apply]; ring)

private theorem one_lt_delta_pow_add_mul_exp (hn : 3 ≤ n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd)) (Q : Kernel (PArg X C n We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel Q] {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hQ : IsPartiallySymmetricPrior μ n alg Q ε δ) :
    1 < δ * (2 : ℝ) ^ n + (n : ℝ) * Real.exp ε := by
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · have : (n : ℝ) ≤ δ * (2 : ℝ) ^ n := hn_le.trans (le_mul_of_one_le_left (by positivity) hδ1)
    linarith [mul_pos (by positivity : (0 : ℝ) < n) (Real.exp_pos ε)]
  · obtain ⟨E, hE_meas, hE_prob, hE_sym⟩ := hQ
    have hE_le : priorLatentLaw μ n alg Q E ≤ ENNReal.ofReal (Real.exp ε) := by
      rw [priorLatentLaw_def, Measure.compProd_apply hE_meas]
      exact (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (Real.exp ε)) fun p ↦ by
        have h := hE_sym p.1 p.2.1 p.2.2 1 (preservesLabels_one _ _) Set.univ
        simp only [Measure.restrict_apply_univ, smul_apply, smul_eq_mul,
          Measure.map_apply (measurable_permVec 1) MeasurableSet.univ, Set.preimage_univ,
          measure_univ, mul_one] at h
        exact h).trans_eq (by simp)
    have hle_exp : 1 - δ ≤ Real.exp ε := hE_prob.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
      hE_le).trans_eq (ENNReal.toReal_ofReal (Real.exp_pos ε).le))
    nlinarith [hn_le, hδ]
private theorem fullLawP2_restrict_le_symmetrizePrior (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd)) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel (PArg X C n We) (Fin (2 * n) → U)) [IsProbabilityMeasure μ] [IsMarkovKernel alg]
    [IsMarkovKernel dec] [IsMarkovKernel Q] {E : Set (PArg X C n We × (Fin (2 * n) → U))}
    (hE : MeasurableSet E) {ε : ℝ} (hEsym : ∀ s s' we (π : Equiv.Perm (Fin (2 * n))),
      PreservesLabels (datasetLabels s) (datasetLabels s') π → (Q (s, s', we)).restrict
        {u | ((s, s', we), u) ∈ E} ≤ ENNReal.ofReal (Real.exp ε) • (Q (s, s', we)).map
        (permVec π)) :
    (fullLawP2 μ n alg dec Q).restrict ((fun q ↦ ((q.1.1, q.1.2.1, q.1.2.2.1), q.2.1)) ⁻¹' E) ≤
      ENNReal.ofReal (Real.exp ε) • fullLawP2 μ n alg dec (symmetrizePrior Q) :=
  Measure.le_iff.mpr fun A hA ↦ by
    let Φ (q : BArg X C n We Wd × ((Fin (2 * n) → U) × (Fin (2 * n) → Fin C))) :=
      ((q.1.1, q.1.2.1, q.1.2.2.1), q.2.1)
    have hΦ : Measurable Φ := by unfold Φ; fun_prop
    rw [Measure.restrict_apply hA, fullLawP2_def, fullLawP2_def, smul_apply, smul_eq_mul,
      Measure.compProd_apply (hA.inter (hE.preimage hΦ)), Measure.compProd_apply hA,
      ← lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hA)]
    refine lintegral_mono fun p ↦ ?_
    set B := Prod.mk p ⁻¹' A; set Eu := {u2n : Fin (2 * n) → U | ((p.1, p.2.1, p.2.2.1), u2n) ∈ E}
    have hEu : MeasurableSet Eu := hE.preimage (measurable_const.prodMk measurable_id)
    let κDec := (decVecKernel (2 * n) dec).comap (fun u2n ↦ (u2n, p.2.2.2)) (by fun_prop)
    rw [priorJoint2nKernel_apply, priorJoint2nKernel_apply, show Prod.mk p ⁻¹' (A ∩ Φ ⁻¹' E) = B ∩
      (Eu ×ˢ Set.univ) by ext; simp [B, Eu, Φ], Measure.compProd_apply
      ((measurable_prodMk_left hA).inter (hEu.prod MeasurableSet.univ)),
      Measure.compProd_apply (measurable_prodMk_left hA), show (fun u2n ↦ κDec u2n (Prod.mk u2n ⁻¹'
      (B ∩ (Eu ×ˢ Set.univ)))) = Eu.indicator fun u2n ↦ κDec u2n (Prod.mk u2n ⁻¹' B) from
      funext fun u ↦ by by_cases hu : u ∈ Eu <;> simp [hu], lintegral_indicator hEu]
    exact (lintegral_mono' (restrict_le_smul_symmetrizePrior p.1 p.2.1 p.2.2.1
      (hEsym p.1 p.2.1 p.2.2.1)) le_rfl).trans_eq (lintegral_smul_measure _ _)
private theorem map_fullLawP2_to_predLawP2 (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd)) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel (PArg X C n We) (Fin (2 * n) → U)) [IsProbabilityMeasure μ] [IsMarkovKernel alg]
    [IsMarkovKernel dec] [IsMarkovKernel Q] :
    (fullLawP2 μ n alg dec Q).map (fun q ↦ (q.1, q.2.2)) = predLawP2 μ n alg dec Q := by
  let ψ (q : BArg X C n We Wd × ((Fin (2 * n) → U) × (Fin (2 * n) → Fin C))) := (q.1, q.2.2)
  have hψ : Measurable ψ := by unfold ψ; fun_prop
  ext E hE; rw [Measure.map_apply hψ hE, fullLawP2_def, predLawP2_def,
    Measure.compProd_apply (hψ hE), Measure.compProd_apply hE]; refine lintegral_congr fun p ↦ ?_
  rw [show Prod.mk p ⁻¹' (ψ ⁻¹' E) = Prod.snd ⁻¹' (Prod.mk p ⁻¹' E) by ext; simp [ψ],
    ← Measure.map_apply measurable_snd (measurable_prodMk_left hE), priorJoint2nKernel_apply,
    priorPred2nKernel_apply, ← Measure.snd, Measure.snd_compProd]; rfl
private noncomputable def partF1 {X We Wd : Type*} {C n : ℕ}
    (q : BArg X C n We Wd × (Fin (2 * n) → Fin C)) : ℝ :=
  hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
    (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2))
private noncomputable def partF2 {X We Wd : Type*} {C n : ℕ}
    (q : BArg X C n We Wd × (Fin (2 * n) → Fin C)) : ℝ :=
  hLabelShift (datasetLabels q.1.1) (datasetLabels q.1.2.1) (firstHalf2n q.2) (secondHalf2n q.2)
    ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels q.1.1) (datasetLabels q.1.2.1))
private theorem partF2_mem_Icc {X We Wd : Type*} {C n : ℕ}
    (q : BArg X C n We Wd × (Fin (2 * n) → Fin C)) : partF2 q ∈ Set.Icc (0 : ℝ) 2 := by
  rw [partF2, hLabelShift_def]
  have hε := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (empLabelL1Dist_nonneg (datasetLabels q.1.1)
    (datasetLabels q.1.2.1))
  exact ⟨hC_nonneg _ _ hε, hC_le_two (empZeroOneLoss_mem_Icc _ _) (empZeroOneLoss_mem_Icc _ _) hε⟩
private theorem predLawP2_mgf_le_partially_symmetric (hn : 3 ≤ n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd)) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel (PArg X C n We) (Fin (2 * n) → U)) [IsProbabilityMeasure μ] [IsMarkovKernel alg]
    [IsMarkovKernel dec] [IsMarkovKernel Q] {ε δ : ℝ}
    (hQ : IsPartiallySymmetricPrior μ n alg Q ε δ) :
    ∫ q, Real.exp (((n : ℝ) * Real.log 2 / 2) * (partF1 q - partF2 q))
        ∂(predLawP2 μ n alg dec Q) ≤ δ * (2 : ℝ) ^ n + (n : ℝ) * Real.exp ε := by
  obtain ⟨E, hE_meas, hE_prob, hE_sym⟩ := hQ
  let G (q : BArg X C n We Wd × (Fin (2 * n) → Fin C)) :=
    Real.exp (((n : ℝ) * Real.log 2 / 2) * (partF1 q - partF2 q))
  let ψ (q : BArg X C n We Wd × ((Fin (2 * n) → U) × (Fin (2 * n) → Fin C))) := (q.1, q.2.2)
  let Φ (q : BArg X C n We Wd × ((Fin (2 * n) → U) × (Fin (2 * n) → Fin C))) :=
    ((q.1.1, q.1.2.1, q.1.2.2.1), q.2.1)
  have hψ : Measurable ψ := by unfold ψ; fun_prop
  have hΦ : Measurable Φ := by unfold Φ; fun_prop
  have hmG : Measurable G := measurable_priorMgfIntegrand.comp
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comp measurable_fst |>.prodMk
      measurable_snd)
  have hG_bound : ∀ q, G q ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ n) := fun q ↦ ⟨(Real.exp_pos _).le, by
    have hexp := mul_le_mul_of_nonneg_left ((sub_le_self (partF1 q) (partF2_mem_Icc q).1).trans
      (hD_le_two (empZeroOneLoss_mem_Icc _ _) (empZeroOneLoss_mem_Icc _ _)))
      (div_nonneg (mul_nonneg (Nat.cast_nonneg n) log_two_pos.le) zero_le_two)
    rw [show ((n : ℝ) * Real.log 2 / 2) * 2 = (n : ℝ) * Real.log 2 by ring] at hexp
    exact (Real.exp_le_exp.mpr hexp).trans_eq (by rw [Real.exp_nat_mul, Real.exp_log zero_lt_two])⟩
  let P₂full := fullLawP2 μ n alg dec Q; let P₃full := fullLawP2 μ n alg dec (symmetrizePrior Q)
  have hGfull_int : Integrable (fun q ↦ G (ψ q)) P₂full := Integrable.of_mem_Icc 0 ((2 : ℝ) ^ n)
    (hmG.comp hψ).aemeasurable (Filter.Eventually.of_forall fun q ↦ hG_bound (ψ q))
  let Efull := Φ ⁻¹' E; have hEfull : MeasurableSet Efull := hE_meas.preimage hΦ
  have hcompl_int : ∫ q in Efullᶜ, G (ψ q) ∂P₂full ≤ δ * (2 : ℝ) ^ n := by
    have hcompl_le : P₂full.real Efullᶜ ≤ δ := by
      rw [probReal_compl_eq_one_sub hEfull, show P₂full.real Efull = (priorLatentLaw μ n alg Q).real
        E from by dsimp [P₂full, Efull]; rw [← map_fullLawP2_to_priorLatentLaw μ n alg dec Q,
          map_measureReal_apply hΦ hE_meas]]; linarith
    exact ((setIntegral_mono_on hGfull_int.integrableOn (integrableOn_const (hs := measure_ne_top
      _ _)) hEfull.compl fun q _ ↦ (hG_bound (ψ q)).2).trans_eq (by rw [setIntegral_const,
        smul_eq_mul])).trans (mul_le_mul_of_nonneg_right hcompl_le (by positivity))
  have hgood_int : ∫ q in Efull, G (ψ q) ∂P₂full ≤ (n : ℝ) * Real.exp ε := by
    have hfin : ∫⁻ q, ENNReal.ofReal (G (ψ q)) ∂P₃full ≠ ⊤ :=
      ((lintegral_mono fun q ↦ ENNReal.ofReal_le_ofReal (hG_bound (ψ q)).2).trans_eq
        (by rw [lintegral_const, measure_univ, mul_one]) |>.trans_lt
        ENNReal.ofReal_lt_top).ne
    have hreal_le : ∫ q in Efull, G (ψ q) ∂P₂full ≤ Real.exp ε * ∫ q, G (ψ q) ∂P₃full := by
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun q ↦
          (hG_bound (ψ q)).1) (hmG.comp hψ).aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun q ↦
          (hG_bound (ψ q)).1) (hmG.comp hψ).aestronglyMeasurable,
        ← ENNReal.toReal_ofReal (Real.exp_pos ε).le, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
        ((lintegral_mono' (fullLawP2_restrict_le_symmetrizePrior μ n alg dec Q hE_meas hE_sym)
          le_rfl).trans_eq (lintegral_smul_measure _ _))
    rw [show ∫ q, G (ψ q) ∂P₃full = ∫ q, G q ∂(predLawP2 μ n alg dec (symmetrizePrior Q)) from by
      rw [← map_fullLawP2_to_predLawP2 μ n alg dec (symmetrizePrior Q)]
      exact (integral_map hψ.aemeasurable hmG.aestronglyMeasurable).symm] at hreal_le
    exact hreal_le.trans ((mul_le_mul_of_nonneg_left (predLawP2_mgf_le_n hn μ alg dec
      (symmetrizePrior Q) (isSymmetricPrior_symmetrizePrior Q)) (Real.exp_pos ε).le).trans_eq
      (mul_comm _ _))
  rw [show ∫ q, G q ∂(predLawP2 μ n alg dec Q) = ∫ q, G (ψ q) ∂P₂full from by
    rw [← map_fullLawP2_to_predLawP2 μ n alg dec Q]
    exact integral_map hψ.aemeasurable hmG.aestronglyMeasurable, ← integral_add_compl hEfull
    hGfull_int]; exact (add_le_add hgood_int hcompl_int).trans_eq (add_comm _ _)
private theorem integrable_predLaw_partF
    (P : Measure (BArg X C n We Wd × (Fin (2 * n) → Fin C))) [IsProbabilityMeasure P] :
    Integrable (partF1 (X := X) (We := We) (Wd := Wd) (C := C) (n := n)) P ∧
      Integrable (partF2 (X := X) (We := We) (Wd := Wd) (C := C) (n := n)) P :=
  have hlab : Measurable fun q : BArg X C n We Wd × (Fin (2 * n) → Fin C) ↦
      (datasetLabels q.1.1, datasetLabels q.1.2.1, q.2) := by fun_prop
  ⟨Integrable.of_mem_Icc 0 2 ((Measurable.of_discrete (f := fun r : (Fin n → Fin C) ×
      (Fin n → Fin C) × (Fin (2 * n) → Fin C) ↦ hD (empZeroOneLoss r.2.1 (secondHalf2n r.2.2))
        (empZeroOneLoss r.1 (firstHalf2n r.2.2)))).comp hlab).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ hD_mem_Icc (empZeroOneLoss_mem_Icc _ _)
        (empZeroOneLoss_mem_Icc _ _)), Integrable.of_mem_Icc 0 2 ((Measurable.of_discrete
      (f := fun r : (Fin n → Fin C) × (Fin n → Fin C) × (Fin (2 * n) → Fin C) ↦ hLabelShift r.1
        r.2.1 (firstHalf2n r.2.2) (secondHalf2n r.2.2) ((1 / 2 : ℝ) * empLabelL1Dist r.1
          r.2.1))).comp hlab).aemeasurable (Filter.Eventually.of_forall partF2_mem_Icc)⟩

/-- Sharp finite-MDL in-expectation $h_D$ generalization bound for $(\varepsilon, \delta)$-partially
symmetric priors ($n \ge 3$) with $\delta 2^n + n e^\varepsilon$. -/
theorem partially_symmetric_exp_bound_sharp (hn : 3 ≤ n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc]
    [IsMarkovKernel dec] [IsMarkovKernel Q] {ε δ : ℝ}
    (hQ : IsPartiallySymmetricPrior μ n alg Q ε δ) (hMDL : mdlENNReal μ n alg enc Q ≠ ⊤) :
    ∫ q, hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
          (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2))
        ∂(predLawP1 μ n alg enc dec) ≤
      (2 / Real.log 2) *
        ((mdl μ n alg enc Q + Real.log (δ * 2 ^ n + (n : ℝ) * Real.exp ε)) / n) +
        empLabelDiffResidual μ n alg enc dec := by
  set P₁ := predLawP1 μ n alg enc dec; set P₂ := predLawP2 μ n alg dec Q
  set c : ℝ := (n : ℝ) * Real.log 2 / 2; have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < c := div_pos (mul_pos hn_pos log_two_pos) zero_lt_two
  let f1 := partF1 (X := X) (We := We) (Wd := Wd) (C := C) (n := n)
  let f2 := partF2 (X := X) (We := We) (Wd := Wd) (C := C) (n := n)
  let g q := c * (f1 q - f2 q)
  obtain ⟨hf1, hf2⟩ := integrable_predLaw_partF (X := X) (We := We) (Wd := Wd) P₁
  have hexp : Integrable (fun q ↦ Real.exp (g q)) P₂ := integrable_predLawP2_exp_hD μ alg dec Q
  have hdv_real : ∫ q, g q ∂P₁ - Real.log (∫ q, Real.exp (g q) ∂P₂) ≤ mdl μ n alg enc Q := by
    rw [mdl_def]; exact (ENNReal.ofReal_le_iff_le_toReal hMDL).mp
      ((TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv ((hf1.sub hf2).const_mul c)
        hexp).trans (klDiv_predLawP1_predLawP2_le μ n alg enc dec Q))
  have hexp_pos : 0 < ∫ q, Real.exp (g q) ∂P₂ := (Real.exp_pos (-2 * c)).trans_le
    ((by simp : Real.exp (-2 * c) = ∫ _, Real.exp (-2 * c) ∂P₂).trans_le (integral_mono
      (integrable_const _) hexp fun q ↦ Real.exp_le_exp.mpr <| by
        have h0 := hD_nonneg (empZeroOneLoss_mem_Icc (datasetLabels q.1.2.1) (secondHalf2n q.2))
          (empZeroOneLoss_mem_Icc (datasetLabels q.1.1) (firstHalf2n q.2))
        have h2 := (partF2_mem_Icc q).2; dsimp [g, f1, f2, partF1]; nlinarith))
  have hlog_le := Real.log_le_log hexp_pos (predLawP2_mgf_le_partially_symmetric hn μ alg dec Q hQ)
  have hint_g : ∫ q, g q ∂P₁ = c * (∫ q, f1 q ∂P₁ - empLabelDiffResidual μ n alg enc dec) := by
    dsimp [g]
    rw [integral_const_mul, integral_sub hf1 hf2]
    dsimp only [f2, partF2]
    rw [empLabelDiffResidual_def]
  have hdiv := (le_div_iff₀' hc_pos).mpr (show c * (∫ q, f1 q ∂P₁ - empLabelDiffResidual μ n alg
    enc dec) ≤ mdl μ n alg enc Q + Real.log (δ * 2 ^ n + (n : ℝ) * Real.exp ε) by linarith)
  dsimp only [f1, partF1] at hdiv
  rw [show (mdl μ n alg enc Q + Real.log (δ * 2 ^ n + (n : ℝ) * Real.exp ε)) / c =
    (2 / Real.log 2) * ((mdl μ n alg enc Q + Real.log (δ * 2 ^ n + (n : ℝ) * Real.exp ε)) / n)
    from by dsimp [c]; have := hn_pos.ne'; have := log_two_pos.ne'; field_simp] at hdiv
  exact sub_le_iff_le_add.mp hdiv

/-- Sharp unconditional extended-nonnegative in-expectation $h_D$ generalization bound for
$(\varepsilon, \delta)$-partially symmetric priors ($n \ge 3$). -/
theorem partially_symmetric_exp_bound_sharp_ennreal (hn : 3 ≤ n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc]
    [IsMarkovKernel dec] [IsMarkovKernel Q] {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hQ : IsPartiallySymmetricPrior μ n alg Q ε δ) :
    ENNReal.ofReal
        (∫ q, hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
            (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2))
          ∂(predLawP1 μ n alg enc dec)) ≤
      ENNReal.ofReal (2 / Real.log 2) *
        ((mdlENNReal μ n alg enc Q +
          ENNReal.ofReal (Real.log (δ * 2 ^ n + (n : ℝ) * Real.exp ε))) / n) +
        ENNReal.ofReal (empLabelDiffResidual μ n alg enc dec) := by
  by_cases hMDL : mdlENNReal μ n alg enc Q = ⊤
  · rw [hMDL, top_add, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (div_pos zero_lt_two log_two_pos)).ne', top_add]
    exact le_top
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hc_nn : 0 ≤ 2 / Real.log 2 := by positivity
    have hlog_nn := (Real.log_pos (one_lt_delta_pow_add_mul_exp hn μ alg Q hδ hQ)).le
    have hmdl_nn := mdl_nonneg μ n alg enc Q
    refine (ENNReal.ofReal_le_ofReal
      (partially_symmetric_exp_bound_sharp hn μ alg enc dec Q hQ hMDL)).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg hc_nn (div_nonneg (add_nonneg hmdl_nn hlog_nn) hn_pos.le))
        (empLabelDiffResidual_nonneg μ n alg enc dec), ENNReal.ofReal_mul hc_nn,
      ENNReal.ofReal_div_of_pos hn_pos, ENNReal.ofReal_add hmdl_nn hlog_nn, mdl_def,
      ENNReal.ofReal_toReal hMDL, ENNReal.ofReal_natCast]

private theorem log_sharp_le_log_exp (hn : 3 ≤ n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd)) (Q : Kernel (PArg X C n We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel Q] {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hQ : IsPartiallySymmetricPrior μ n alg Q ε δ) :
    Real.log (δ * (2 : ℝ) ^ n + (n : ℝ) * Real.exp ε) ≤
      Real.log (δ * Real.exp (2 * n) + (n : ℝ) * Real.exp ε) := by
  have h2e : (2 : ℝ) ≤ Real.exp 2 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0),
      Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2)]
  exact Real.log_le_log (zero_lt_one.trans (one_lt_delta_pow_add_mul_exp hn μ alg Q hδ hQ))
    (add_le_add (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ zero_le_two h2e n).trans_eq
      (by rw [← Real.exp_nat_mul]; ring_nf)) hδ) le_rfl)

/-- Extended-nonnegative in-expectation $h_D$ generalization bound for
$(\varepsilon, \delta)$-partially symmetric priors ($n \ge 3$) with $\delta e^{2n} + n
e^\varepsilon$. -/
theorem partially_symmetric_exp_bound_ennreal (hn : 3 ≤ n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc]
    [IsMarkovKernel dec] [IsMarkovKernel Q] {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hQ : IsPartiallySymmetricPrior μ n alg Q ε δ) :
    ENNReal.ofReal
        (∫ q, hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
            (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2))
          ∂(predLawP1 μ n alg enc dec)) ≤
      ENNReal.ofReal (2 / Real.log 2) *
        ((mdlENNReal μ n alg enc Q +
          ENNReal.ofReal (Real.log (δ * Real.exp (2 * n) + (n : ℝ) * Real.exp ε))) / n) +
        ENNReal.ofReal (empLabelDiffResidual μ n alg enc dec) :=
  (partially_symmetric_exp_bound_sharp_ennreal hn μ alg enc dec Q hδ hQ).trans (by
    have hlog := log_sharp_le_log_exp hn μ alg Q hδ hQ; gcongr)

/-- Finite-MDL real-valued in-expectation $h_D$ generalization bound for
$(\varepsilon, \delta)$-partially symmetric priors ($n \ge 3$) with $\delta e^{2n} + n
e^\varepsilon$. -/
theorem partially_symmetric_exp_bound (hn : 3 ≤ n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc]
    [IsMarkovKernel dec] [IsMarkovKernel Q] {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hQ : IsPartiallySymmetricPrior μ n alg Q ε δ) (hMDL : mdlENNReal μ n alg enc Q ≠ ⊤) :
    ∫ q, hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
          (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2))
        ∂(predLawP1 μ n alg enc dec) ≤
      (2 / Real.log 2) *
        ((mdl μ n alg enc Q + Real.log (δ * Real.exp (2 * n) + (n : ℝ) * Real.exp ε)) / n) +
        empLabelDiffResidual μ n alg enc dec :=
  (partially_symmetric_exp_bound_sharp hn μ alg enc dec Q hQ hMDL).trans (by
    have hc : 0 ≤ 2 / Real.log 2 := div_nonneg zero_le_two log_two_pos.le
    have hlog := log_sharp_le_log_exp hn μ alg Q hδ hQ; gcongr)

/-- Specialization of `partially_symmetric_exp_bound` to sample sizes $n \ge 10$. -/
theorem partially_symmetric_exp_bound_ge_ten (hn : 10 ≤ n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc]
    [IsMarkovKernel dec] [IsMarkovKernel Q] {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hQ : IsPartiallySymmetricPrior μ n alg Q ε δ) (hMDL : mdlENNReal μ n alg enc Q ≠ ⊤) :
    ∫ q, hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
          (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2))
        ∂(predLawP1 μ n alg enc dec) ≤
      (2 / Real.log 2) *
        ((mdl μ n alg enc Q + Real.log (δ * Real.exp (2 * n) + (n : ℝ) * Real.exp ε)) / n) +
        empLabelDiffResidual μ n alg enc dec :=
  partially_symmetric_exp_bound (by omega) μ alg enc dec Q hδ hQ hMDL

end PartialSymmetry

/-! ### 3. Continuous-Feature Witnesses and Compiling Counterexamples -/

section WitnessesAndCounterexamples

private theorem mix_le_smul_mix {α : Type*} [MeasurableSpace α] (μ₁ μ₂ : Measure α)
    (a₁ a₂ c b₁ b₂ : ℝ≥0) (h₁ : (a₁ : ℝ) ≤ c * b₁) (h₂ : (a₂ : ℝ) ≤ c * b₂) :
    a₁ • μ₁ + a₂ • μ₂ ≤ (c : ℝ≥0∞) • (b₁ • μ₁ + b₂ • μ₂) := fun A ↦ by
  have hm : ∀ {x y z : ℝ≥0}, (x : ℝ) ≤ y * z → (x : ℝ≥0∞) ≤ (y : ℝ≥0∞) * z := fun h ↦ by
    rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul]; exact h
  have hm₁ := hm h₁; have hm₂ := hm h₂
  simp only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul, mul_add, ← mul_assoc]; gcongr
private theorem countablyGenerated_finPi_real :
    ∀ m : ℕ, MeasurableSpace.CountablyGenerated (Fin m → ℝ)
  | 0 => inferInstance
  | m + 1 => by
      have := countablyGenerated_finPi_real m
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
      have h := MeasurableSpace.CountablyGenerated.comap (α := Fin (m + 1) → ℝ) e
      rwa [e.measurableEmbedding.comap_eq] at h
private theorem measure_prod_le_mul_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ ν₁ : Measure α} {μ₂ ν₂ : Measure β} [SFinite μ₂] [SFinite ν₂] {a b : ℝ≥0∞}
    (h₁ : μ₁ ≤ a • ν₁) (h₂ : μ₂ ≤ b • ν₂) : μ₁.prod μ₂ ≤ (a * b) • (ν₁.prod ν₂) :=
  Measure.le_iff.mpr fun A hA ↦ by
    rw [Measure.prod_apply hA, smul_apply, smul_eq_mul, Measure.prod_apply hA]
    have hl : ∫⁻ x, b * ν₂ (Prod.mk x ⁻¹' A) ∂μ₁ ≤
        b * (a * ∫⁻ x, ν₂ (Prod.mk x ⁻¹' A) ∂ν₁) := by
      rw [lintegral_const_mul _ (measurable_measure_prodMk_left hA)]; gcongr
      exact (lintegral_mono' h₁ le_rfl).trans_eq (lintegral_smul_measure _ _)
    exact ((lintegral_mono fun x ↦ (h₂ _).trans_eq (by simp [smul_apply, smul_eq_mul])).trans
      hl).trans_eq (by ring)
private theorem measure_pi_succ_eq_map {α : Type*} [MeasurableSpace α] {m : ℕ}
    (μ : Fin (m + 1) → Measure α) [∀ i, SigmaFinite (μ i)] :
    Measure.pi μ = ((μ 0).prod (Measure.pi fun i ↦ μ i.succ)).map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0).symm := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0
  have h := MeasureTheory.measurePreserving_piFinSuccAbove μ 0
  simp only [Fin.succAbove_zero] at h
  rw [← h.map_eq, Measure.map_map e.symm.measurable e.measurable,
    show (e.symm ∘ e) = id from funext e.left_inv, Measure.map_id]
private theorem measure_pi_le_prod_smul {α : Type*} [MeasurableSpace α] :
    ∀ {m : ℕ} (μ ν : Fin m → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
      [∀ i, IsProbabilityMeasure (ν i)] (c : Fin m → ℝ≥0∞),
      (∀ i, μ i ≤ c i • ν i) → Measure.pi μ ≤ (∏ i, c i) • Measure.pi ν
  | 0, μ, ν, _, _, _, _ => by
      simp [(Measure.pi_of_empty μ Fin.elim0).trans (Measure.pi_of_empty ν Fin.elim0).symm]
  | m + 1, μ, ν, _, _, c, hc => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0
      have hprod := measure_prod_le_mul_smul (hc 0) (measure_pi_le_prod_smul
        (fun i : Fin m ↦ μ i.succ) (fun i : Fin m ↦ ν i.succ) _ fun i ↦ hc i.succ)
      rw [measure_pi_succ_eq_map μ, measure_pi_succ_eq_map ν, Fin.prod_univ_succ]
      exact Measure.le_iff.mpr fun A hA ↦ by
        rw [Measure.map_apply e.symm.measurable hA, smul_apply, smul_eq_mul,
          Measure.map_apply e.symm.measurable hA]
        exact (hprod _).trans_eq (by simp [smul_apply, smul_eq_mul])
private theorem isPartiallySymmetricPrior_const_pi_ite {X We Wd U : Type*} [MeasurableSpace X]
    [MeasurableSpace We] [MeasurableSpace Wd] [MeasurableSpace U] {C n : ℕ} [NeZero (2 * n)]
    (μ : Measure (X × Fin C)) (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] (ν₀ ν₁ : Measure U) [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure ν₁] {a b : ℝ≥0∞} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (h01 : ν₀ ≤ a • ν₁)
    (h10 : ν₁ ≤ b • ν₀) {ε : ℝ} (hab : a * b ≤ ENNReal.ofReal (Real.exp ε)) :
    IsPartiallySymmetricPrior μ n alg (Kernel.const _ (Measure.pi fun j : Fin (2 * n) ↦
      if j = 0 then ν₀ else ν₁)) ε 0 := by
  classical
  refine ⟨Set.univ, MeasurableSet.univ, by rw [sub_zero, probReal_univ], fun s s' we π _ ↦ ?_⟩
  simp only [Set.mem_univ, Set.ofPred_true, Measure.restrict_univ, Kernel.const_apply,
    map_permVec_pi]
  let c : Fin (2 * n) → ℝ≥0∞ := fun j ↦
    if j = 0 then (if π 0 = 0 then 1 else a) else (if π j = 0 then b else 1)
  have hc : ∀ j, (if j = 0 then ν₀ else ν₁) ≤ c j • (if π j = 0 then ν₀ else ν₁) := fun j ↦ by
    rcases eq_or_ne j 0 with rfl | hj
    · by_cases hp : π 0 = 0 <;> simp [c, hp, h01]
    · by_cases hp : π j = 0 <;> simp [c, hj, hp, h10]
  have hprod : ∏ j : Fin (2 * n), c j ≤ ENNReal.ofReal (Real.exp ε) := by
    refine le_trans ?_ hab
    by_cases hp0 : π 0 = 0
    · rw [Finset.prod_eq_one fun j _ ↦ by
        rcases eq_or_ne j 0 with rfl | hj
        · simp [c, hp0]
        · have hne : π j ≠ 0 := fun h ↦ hj (π.injective (h.trans hp0.symm))
          simp [c, hj, hne]]
      simpa using mul_le_mul' ha1 hb1
    · let j₁ := π.symm 0
      have hj₁0 : j₁ ≠ 0 := fun h ↦ hp0 (by simpa [j₁] using congrArg π h.symm)
      have hpj₁ : π j₁ = 0 := by simp [j₁]
      rw [← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ (0 : Fin (2 * n))),
        ← Finset.mul_prod_erase (Finset.univ.erase 0) c
          (Finset.mem_erase.mpr ⟨hj₁0, Finset.mem_univ _⟩), Finset.prod_eq_one fun j hj ↦ by
          obtain ⟨hj1, hj0⟩ := Finset.mem_erase.mp hj
          have hne : π j ≠ 0 := fun h ↦ hj1 (π.injective (h.trans hpj₁.symm))
          simp [c, (Finset.mem_erase.mp hj0).1, hne], mul_one]
      simp [c, hp0, hj₁0, hpj₁]
  exact (measure_pi_le_prod_smul _ _ c hc).trans fun A ↦ by
    simp only [smul_apply, smul_eq_mul]; gcongr
private theorem not_isSymmetricPrior_const_pi_ite {X We U : Type*} [MeasurableSpace X]
    [MeasurableSpace We] [MeasurableSpace U] (n : ℕ) [NeZero (2 * n)] (hn : 1 ≤ n)
    (x₀ : X) (we₀ : We) (ν₀ ν₁ : Measure U) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hne : ν₀ ≠ ν₁) : ¬ IsSymmetricPrior (Kernel.const ((Fin n → X × Fin 2) × (Fin n → X × Fin 2)
      × We) (Measure.pi fun j : Fin (2 * n) ↦ if j = 0 then ν₀ else ν₁)) := by
  intro hsym; let s₀ : Fin n → X × Fin 2 := fun _ ↦ (x₀, 0)
  let j₁ : Fin (2 * n) := ⟨1, by omega⟩; have hj₁0 : j₁ ≠ 0 := by simp [Fin.ext_iff, j₁]
  have heq := congrArg (fun m : Measure (Fin (2 * n) → U) ↦ m.map (Function.eval 0))
    ((isSymmetricPrior_iff _).mp hsym s₀ s₀ we₀ (Equiv.swap 0 j₁)
      ((preservesLabels_iff _ _ _).mpr fun j ↦ by simp [s₀, concat2n_def]))
  rw [Kernel.const_apply, Measure.map_map (measurable_pi_apply 0) (measurable_permVec _),
    show Function.eval (0 : Fin (2 * n)) ∘ permVec (Equiv.swap 0 j₁) = Function.eval j₁ from
      funext fun u ↦ by simp [permVec_apply], (MeasureTheory.measurePreserving_eval _ j₁).map_eq,
    (MeasureTheory.measurePreserving_eval _ 0).map_eq] at heq
  simp only [↓reduceIte, hj₁0] at heq; exact hne heq.symm
private theorem mdlENNReal_le_of_pointwise {X U We Wd : Type*} [MeasurableSpace X]
    [MeasurableSpace U] [MeasurableSpace We] [MeasurableSpace Wd] {C n : ℕ}
    (μ : Measure (X × Fin C)) (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (Q : Kernel (PArg X C n We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] {M : ℝ≥0∞} (hkl : ∀ p : BArg X C n We Wd,
      klDiv (latent2nKernel n enc (datasetFeatures p.1, datasetFeatures p.2.1, p.2.2.1))
        (Q (p.1, p.2.1, p.2.2.1)) ≤ M) : mdlENNReal μ n alg enc Q ≤ M := by
  rw [mdlENNReal_def]; exact (lintegral_mono hkl).trans_eq (by simp)
private theorem ae_seedPrior_klDiv_mem {n : ℕ} {W : Type*} [MeasurableSpace W]
    (μ : Measure (ℝ × Fin 2)) [IsProbabilityMeasure μ] (μV : Measure ℝ) [IsProbabilityMeasure μV]
    (g : (Fin n → ℝ × Fin 2) × ℝ → W × ℝ)
    (hg : Measurable g) (enc : Kernel (ℝ × W) ℝ) [IsMarkovKernel enc]
    (T : Kernel ((Fin n → ℝ × Fin 2) × (W × ℝ)) (StronglySymmetricPriorSpace 2 n ℝ))
    [IsMarkovKernel T] {S : Set ℝ≥0∞} (hS : MeasurableSet S)
    (hzero : ∀ p : (Fin n → ℝ × Fin 2) × (Fin n → ℝ × Fin 2) × ℝ,
      MeasurableSet {q : StronglySymmetricPriorSpace 2 n ℝ |
        klDiv (latent2nKernel n enc (datasetFeatures p.1, datasetFeatures p.2.1,
          (g (p.1, p.2.2)).1)) (q.toKernel (datasetLabels p.1, datasetLabels p.2.1)) ∉ S} →
      (T (eV g p.2.2 p.1)) {q : StronglySymmetricPriorSpace 2 n ℝ |
        klDiv (latent2nKernel n enc (datasetFeatures p.1, datasetFeatures p.2.1,
          (g (p.1, p.2.2)).1)) (q.toKernel (datasetLabels p.1, datasetLabels p.2.1)) ∉ S} = 0) :
    ∀ᵐ r ∂(seedPriorJointLaw μ μV g hg T), klDiv (latent2nKernel n enc (datasetFeatures r.1.1,
      datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1)) (r.2.toKernel (datasetLabels r.1.1,
      datasetLabels r.1.2.1)) ∈ S := by
  have := countablyGenerated_finPi_real (2 * n)
  let κ₁ := (latent2nKernel n enc).comap (fun r : ((Fin n → ℝ × Fin 2) ×
    (Fin n → ℝ × Fin 2) × ℝ) × StronglySymmetricPriorSpace 2 n ℝ ↦
    (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1)) (by fun_prop)
  let κ₂ := (evalStronglySymmetricPriorKernel 2 n ℝ).comap (fun r : ((Fin n → ℝ × Fin 2) ×
    (Fin n → ℝ × Fin 2) × ℝ) × StronglySymmetricPriorSpace 2 n ℝ ↦
    (r.2, (datasetLabels r.1.1, datasetLabels r.1.2.1))) (by fun_prop)
  have hmKL : Measurable fun r : ((Fin n → ℝ × Fin 2) × (Fin n → ℝ × Fin 2) × ℝ) ×
        StronglySymmetricPriorSpace 2 n ℝ ↦
      klDiv (latent2nKernel n enc (datasetFeatures r.1.1, datasetFeatures r.1.2.1,
        (g (r.1.1, r.1.2.2)).1)) (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1)) := by
    simpa [κ₁, κ₂, Kernel.comap_apply, evalStronglySymmetricPriorKernel_apply] using
      ProbabilityTheory.Kernel.measurable_klDiv κ₁ κ₂
  have hBad : MeasurableSet {r : ((Fin n → ℝ × Fin 2) × (Fin n → ℝ × Fin 2) × ℝ) ×
        StronglySymmetricPriorSpace 2 n ℝ |
      klDiv (latent2nKernel n enc (datasetFeatures r.1.1, datasetFeatures r.1.2.1,
        (g (r.1.1, r.1.2.2)).1)) (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1)) ∉ S} :=
    hS.compl.preimage hmKL
  rw [ae_iff, seedPriorJointLaw_def, Measure.compProd_apply hBad]
  exact lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun p ↦ by
    simpa [Kernel.comap_apply] using hzero p (measurable_prodMk_left hBad))
private noncomputable def witnessDataLaw : Measure (ℝ × Fin 2) :=
  (gaussianReal 0 1).prod ((2⁻¹ : ℝ≥0) • Measure.dirac 0 + (2⁻¹ : ℝ≥0) • Measure.dirac 1)
private instance instIsProbabilityMeasureWitnessDataLaw : IsProbabilityMeasure witnessDataLaw :=
  @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _ _
    (isProbabilityMeasure_add_nnreal (by ext; norm_num) _ _)
private noncomputable def sinGaussianEnc : Kernel (ℝ × ℝ) ℝ :=
  (Kernel.const (ℝ × ℝ) (gaussianReal 0 1) ×ₖ Kernel.deterministic
    (fun p : ℝ × ℝ ↦ Real.sin (p.1 + p.2)) (by fun_prop)).map (fun q : ℝ × ℝ ↦ q.1 + q.2)
private instance instIsMarkovKernelSinGaussianEnc : IsMarkovKernel sinGaussianEnc :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)
private theorem sinGaussianEnc_apply (p : ℝ × ℝ) :
    sinGaussianEnc p = gaussianReal (Real.sin (p.1 + p.2)) 1 := by
  dsimp [sinGaussianEnc]; rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.const_apply, Kernel.deterministic_apply, Measure.prod_dirac,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def] using
    gaussianReal_map_add_const (μ := 0) (v := 1) (Real.sin (p.1 + p.2))
private noncomputable def signDec : Kernel (ℝ × ℝ) (Fin 2) := Kernel.deterministic
  (fun p : ℝ × ℝ ↦ if p.1 + p.2 ∈ Set.Ici (0 : ℝ) then (0 : Fin 2) else 1) (Measurable.ite
    (measurableSet_Ici.preimage (measurable_fst.add measurable_snd))
    measurable_const measurable_const)
private instance instIsMarkovKernelSignDec : IsMarkovKernel signDec :=
  ⟨fun _ ↦ by rw [signDec, Kernel.deterministic_apply]; infer_instance⟩
private noncomputable def featSign (n : ℕ) (s : Fin n → ℝ × Fin 2) : Fin n → Bool :=
  fun i ↦ if (s i).1 ∈ Set.Ici (0 : ℝ) then true else false
private theorem measurable_featSign (n : ℕ) : Measurable (featSign n) := measurable_pi_iff.mpr
  fun i ↦ Measurable.ite (measurableSet_Ici.preimage (measurable_fst.comp (measurable_pi_apply i)))
    measurable_const measurable_const

/-- Non-vacuity witness on genuine continuous features $X = \mathbb{R}$, $U = \mathbb{R}$,
$C = 2$ ($n \ge 10$) for a nontrivial $\ln 2$-differentially private randomized-response prior
mechanism `T` depending strictly on `S`, with a.e. finite KL and the DP tail bound. -/
theorem exists_differentiallyPrivatePrior_witness {n : ℕ} (hn : 10 ≤ n) :
    ∃ (μ : Measure (ℝ × Fin 2)) (μV : Measure ℝ)
      (g : (Fin n → ℝ × Fin 2) × ℝ → ℝ × ℝ) (hg : Measurable g)
      (enc : Kernel (ℝ × ℝ) ℝ) (dec : Kernel (ℝ × ℝ) (Fin 2))
      (T : Kernel ((Fin n → ℝ × Fin 2) × (ℝ × ℝ)) (StronglySymmetricPriorSpace 2 n ℝ)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure μV ∧ IsMarkovKernel enc ∧
      IsMarkovKernel dec ∧ IsMarkovKernel T ∧
      IsDifferentiallyPrivatePrior g T (Real.log 2) ∧
      (∃ s₁ s₂ w, T (s₁, w) ≠ T (s₂, w)) ∧
      (∀ᵐ r ∂(seedPriorJointLaw μ μV g hg T),
        klDiv (latent2nKernel n enc
            (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1))
          (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1)) ≠ ⊤) ∧
      (∀ δ : ℝ, 0 < δ → 1 - δ ≤ (seedPriorJointLaw μ μV g hg T).real
        {r | hD (empRisk enc dec r.1.2.1 (g (r.1.1, r.1.2.2)))
              (empRisk enc dec r.1.1 (g (r.1.1, r.1.2.2))) ≤
            (2 / Real.log 2) *
              (((klDiv (latent2nKernel n enc
                  (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1))
                  (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1))).toReal +
                Real.log (2 * (n : ℝ) / δ)) / n) +
            (∫ yHat2n, hLabelShift (datasetLabels r.1.1) (datasetLabels r.1.2.1)
                (firstHalf2n yHat2n) (secondHalf2n yHat2n)
                ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels r.1.1) (datasetLabels r.1.2.1))
              ∂(postPred2nKernel n enc dec (r.1.1, r.1.2.1, g (r.1.1, r.1.2.2)))) +
            (2 / Real.log 2) *
              ((1 / 2 : ℝ) * (Real.log 2) ^ 2 +
                Real.log 2 * Real.sqrt (Real.log (4 / δ) / (2 * n)))}) := by
  have : NeZero n := ⟨by omega⟩; let μV : Measure ℝ := gaussianReal 0 1
  let g : (Fin n → ℝ × Fin 2) × ℝ → ℝ × ℝ := fun p ↦ (p.2 + Real.sin (p.1 0).1, p.2)
  have hg : Measurable g := (measurable_snd.add (Real.measurable_sin.comp (measurable_fst.comp
    ((measurable_pi_apply 0).comp measurable_fst)))).prodMk measurable_snd
  let qTrue := StronglySymmetricPriorSpace.ofPerLabel (U := ℝ) n (fun _ : Fin 2 ↦ gaussianReal 1 1)
  let qFalse := StronglySymmetricPriorSpace.ofPerLabel (U := ℝ) n
    (fun _ : Fin 2 ↦ gaussianReal (-1) 1)
  let chooseQ : Bool → StronglySymmetricPriorSpace 2 n ℝ := fun b ↦ if b then qTrue else qFalse
  have hchooseQ : Measurable chooseQ := Measurable.of_discrete
  let T : Kernel ((Fin n → ℝ × Fin 2) × (ℝ × ℝ)) (StronglySymmetricPriorSpace 2 n ℝ) :=
    ((boolRandomizedResponseKernel n (Real.log 2)).map chooseQ).comap
      (fun p ↦ featSign n p.1) ((measurable_featSign n).comp measurable_fst)
  have : IsMarkovKernel ((boolRandomizedResponseKernel n (Real.log 2)).map chooseQ) :=
    Kernel.IsMarkovKernel.map _ hchooseQ
  have : IsMarkovKernel T := by dsimp [T]; infer_instance
  have hDP : IsDifferentiallyPrivatePrior g T (Real.log 2) := (isDifferentiallyPrivatePrior_iff).mpr
    fun v ↦ (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mpr fun s s' hAdj ↦ by
      have hbase : InformationTheory.IsDifferentiallyPrivate (fun t : Fin n → ℝ × Fin 2 ↦
          boolRandomizedResponseKernel n (Real.log 2) (featSign n t)) (Real.log 2) 0 :=
        (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mpr fun t t' ht ↦ by
          obtain ⟨j, hj⟩ := (adjacentDatasets_iff t t').mp ht
          exact (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mp
            (isDifferentiallyPrivate_boolRandomizedResponseKernel n log_two_pos.le) _ _
            ((adjacentDatasets_iff _ _).mpr ⟨j, fun i hi ↦ by simp [featSign, hj i hi]⟩)
      simpa [T, eV_apply, Kernel.map_apply _ hchooseQ] using
        (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mp (hbase.map hchooseQ) s s' hAdj
  have hne_T : ∃ s₁ s₂ w, T (s₁, w) ≠ T (s₂, w) := by
    obtain ⟨A₀, hA₀, hmA₀⟩ : ∃ A₀ : Set ℝ, MeasurableSet A₀ ∧
        gaussianReal 1 1 A₀ ≠ gaussianReal (-1) 1 A₀ := by
      by_contra hnot; push Not at hnot
      have hi := congrArg (fun m : Measure ℝ ↦ ∫ x, x ∂m) (Measure.ext fun A _ ↦ hnot A ‹_›)
      simp [integral_id_gaussianReal] at hi; norm_num at hi
    let fEval : StronglySymmetricPriorSpace 2 n ℝ → ℝ≥0∞ := fun q ↦
      evalStronglySymmetricPriorKernel 2 n ℝ (q, (fun _ ↦ 0, fun _ ↦ 0))
        (Set.univ.pi (Function.update (fun _ ↦ Set.univ) 0 A₀))
    have hm_fEval : Measurable fEval := (Kernel.measurable_coe _ (MeasurableSet.univ_pi fun j ↦ by
      by_cases hj : j = 0 <;> simp [hj, hA₀])).comp (measurable_id.prodMk measurable_const)
    have hEval : ∀ m : ℝ, fEval (StronglySymmetricPriorSpace.ofPerLabel n
        (fun _ : Fin 2 ↦ gaussianReal m 1)) = gaussianReal m 1 A₀ := fun m ↦ by
      simp only [fEval, evalStronglySymmetricPriorKernel_apply,
        StronglySymmetricPriorSpace.toKernel_ofPerLabel, perLabelPriorKernel_apply, Measure.pi_pi]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (2 * n))),
        Finset.prod_eq_one fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1], mul_one]; simp
    have hpreE₀ : chooseQ ⁻¹' (fEval ⁻¹' {fEval qTrue}) = {true} := by
      ext b; cases b <;> simp [chooseQ, qTrue, qFalse, hEval 1, hEval (-1), hmA₀.symm]
    refine ⟨fun _ ↦ (1, 0), fun _ ↦ (-1, 0), (0, 0), fun heq ↦ ?_⟩
    have hreal := congrArg (fun m : Measure (StronglySymmetricPriorSpace 2 n ℝ) ↦
      m.real (fEval ⁻¹' {fEval qTrue})) heq
    have hM := isDiscreteMarkovKernel_bernoulliRandomizedResponse (n := n) true (Real.log 2)
    have hfs1 : featSign n (fun _ ↦ (1, 0)) = fun _ ↦ true := funext fun _ ↦ by simp [featSign]
    have hfs2 : featSign n (fun _ ↦ (-1, 0)) = fun _ ↦ false := funext fun _ ↦ by simp [featSign]
    simp only [T, Kernel.comap_apply, Kernel.map_apply _ hchooseQ, hfs1, hfs2, measureReal_def,
      Measure.map_apply hchooseQ ((MeasurableSet.singleton _).preimage hm_fEval), hpreE₀] at hreal
    change (boolRandomizedResponseKernel n (Real.log 2) (fun _ ↦ true)).real {true} =
      (boolRandomizedResponseKernel n (Real.log 2) (fun _ ↦ false)).real {true} at hreal
    rw [boolRandomizedResponseKernel_apply, hM.measureReal_toMeasure_singleton,
      bernoulliRandomizedResponse_const_true true (Real.log 2), boolRandomizedResponseKernel_apply,
      hM.measureReal_toMeasure_singleton, bernoulliRandomizedResponse_of_not_iff (Real.log 2)
      (by simp), Real.exp_log zero_lt_two] at hreal; norm_num at hreal
  have hKL : ∀ᵐ r ∂(seedPriorJointLaw witnessDataLaw μV g hg T), klDiv (latent2nKernel n
      sinGaussianEnc (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1))
      (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1)) ≠ ⊤ := ae_seedPrior_klDiv_mem
    witnessDataLaw μV g hg sinGaussianEnc T (MeasurableSet.singleton ⊤).compl fun p hB ↦ by
      have hEmpty : chooseQ ⁻¹' {q : StronglySymmetricPriorSpace 2 n ℝ |
          klDiv (latent2nKernel n sinGaussianEnc (datasetFeatures p.1, datasetFeatures p.2.1,
            (g (p.1, p.2.2)).1)) (q.toKernel (datasetLabels p.1, datasetLabels p.2.1)) ∉
              ({⊤} : Set ℝ≥0∞)ᶜ} = ∅ := by
        ext b; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff,
          Set.mem_singleton_iff, not_not, Set.mem_empty_iff_false, iff_false]
        cases b <;> simp only [chooseQ, Bool.false_eq_true, ↓reduceIte, qTrue, qFalse,
          latent2nKernel_apply, sinGaussianEnc_apply,
          StronglySymmetricPriorSpace.toKernel_ofPerLabel, perLabelPriorKernel_apply]
        · exact klDiv_pi_gaussianReal_ne_top _ _ (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)
        · exact klDiv_pi_gaussianReal_ne_top _ _ (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)
      simp only [T, eV_apply, Kernel.comap_apply, Kernel.map_apply _ hchooseQ]
      rw [Measure.map_apply hchooseQ hB, hEmpty, measure_empty]
  exact ⟨witnessDataLaw, μV, g, hg, sinGaussianEnc, signDec, T, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hDP, hne_T, hKL, fun δ hδ ↦
      dp_prior_tail_bound_ge_ten hn witnessDataLaw μV g hg sinGaussianEnc signDec T
        log_two_pos.le hDP hδ hKL⟩

/-- Non-vacuity and separation witness on genuine continuous features $X = \mathbb{R}$,
$U = \mathbb{R}$, $C = 2$ ($n \ge 10$): a $(\ln 2, 0)$-partially symmetric conditional prior
`Q` with finite $\mathrm{MDL}$ that is not symmetric (`¬ IsSymmetricPrior Q`). -/
theorem exists_partiallySymmetric_not_symmetric_witness {n : ℕ} (hn : 10 ≤ n) :
    ∃ (μ : Measure (ℝ × Fin 2)) (alg : Kernel (Fin n → ℝ × Fin 2) (ℝ × ℝ))
      (enc : Kernel (ℝ × ℝ) ℝ) (dec : Kernel (ℝ × ℝ) (Fin 2))
      (Q : Kernel ((Fin n → ℝ × Fin 2) × (Fin n → ℝ × Fin 2) × ℝ) (Fin (2 * n) → ℝ)),
      IsProbabilityMeasure μ ∧ IsMarkovKernel alg ∧ IsMarkovKernel enc ∧
      IsMarkovKernel dec ∧ IsMarkovKernel Q ∧
      IsPartiallySymmetricPrior μ n alg Q (Real.log 2) 0 ∧ ¬ IsSymmetricPrior Q ∧
      mdlENNReal μ n alg enc Q ≠ ⊤ := by
  have : NeZero (2 * n) := ⟨by omega⟩
  let alg : Kernel (Fin n → ℝ × Fin 2) (ℝ × ℝ) :=
    Kernel.deterministic (fun s ↦ ((s ⟨0, by omega⟩).1, 0)) (by fun_prop)
  let ν₀ : Measure ℝ := (2 / 3 : ℝ≥0) • gaussianReal (-1) 1 + (1 / 3 : ℝ≥0) • gaussianReal 1 1
  have : IsProbabilityMeasure ν₀ := isProbabilityMeasure_add_nnreal (by ext; norm_num) _ _
  let ν₁ : Measure ℝ := InformationTheory.symmetricGaussianMixture
  let Q : Kernel ((Fin n → ℝ × Fin 2) × (Fin n → ℝ × Fin 2) × ℝ) (Fin (2 * n) → ℝ) :=
    Kernel.const _ (Measure.pi fun j : Fin (2 * n) ↦ if j = 0 then ν₀ else ν₁)
  have ha1 : (1 : ℝ≥0∞) ≤ ((4 / 3 : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.one_le_coe_iff.mpr (by rw [← NNReal.coe_le_coe]; norm_num)
  have hb1 : (1 : ℝ≥0∞) ≤ ((3 / 2 : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.one_le_coe_iff.mpr (by rw [← NNReal.coe_le_coe]; norm_num)
  have h01 : ν₀ ≤ ((4 / 3 : ℝ≥0) : ℝ≥0∞) • ν₁ := by
    dsimp only [ν₀, ν₁]
    rw [InformationTheory.symmetricGaussianMixture_def]
    exact mix_le_smul_mix _ _ (2 / 3) (1 / 3) (4 / 3) 2⁻¹ 2⁻¹ (by norm_num) (by norm_num)
  have h10 : ν₁ ≤ ((3 / 2 : ℝ≥0) : ℝ≥0∞) • ν₀ := by
    dsimp only [ν₀, ν₁]
    rw [InformationTheory.symmetricGaussianMixture_def]
    exact mix_le_smul_mix _ _ 2⁻¹ 2⁻¹ (3 / 2) (2 / 3) (1 / 3) (by norm_num) (by norm_num)
  have hab : ((4 / 3 : ℝ≥0) : ℝ≥0∞) * (3 / 2 : ℝ≥0) ≤ ENNReal.ofReal (Real.exp (Real.log 2)) := by
    rw [← ENNReal.coe_mul, show (4 / 3 : ℝ≥0) * (3 / 2) = 2 by ext; norm_num,
      Real.exp_log zero_lt_two]; norm_num
  have hPS := isPartiallySymmetricPrior_const_pi_ite witnessDataLaw alg ν₀ ν₁ ha1 hb1 h01 h10 hab
  have hne_ν : ν₀ ≠ ν₁ := fun heq ↦ by
    have hi := congrArg (fun m : Measure ℝ ↦ ∫ x, x ∂m) heq
    rw [InformationTheory.integral_id_symmetricGaussianMixture] at hi
    change ∫ x, id x ∂ν₀ = 0 at hi
    rw [integral_add_measure ((memLp_id_gaussianReal (μ := (-1 : ℝ)) (v := 1) 2).integrable
        one_le_two).smul_measure_nnreal ((memLp_id_gaussianReal (μ := (1 : ℝ)) (v := 1)
        2).integrable one_le_two).smul_measure_nnreal, integral_smul_nnreal_measure,
      integral_smul_nnreal_measure] at hi
    simp only [id_eq, integral_id_gaussianReal] at hi; norm_num [NNReal.smul_def] at hi
  have hNotSym : ¬ IsSymmetricPrior Q :=
    not_isSymmetricPrior_const_pi_ite n (by omega) (0 : ℝ) (0 : ℝ) ν₀ ν₁ hne_ν
  have hMDL : mdlENNReal witnessDataLaw n alg sinGaussianEnc Q ≠ ⊤ := by
    refine ((mdlENNReal_le_of_pointwise witnessDataLaw alg sinGaussianEnc Q (M := (2 * n : ℝ≥0∞) *
      (ENNReal.ofReal (Real.log 3) + ENNReal.ofReal 2)) fun p ↦ ?_).trans_lt (ENNReal.mul_lt_top
      (by finiteness) (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩))).ne
    rw [Kernel.const_apply, latent2nKernel_apply, InformationTheory.klDiv_pi_eq_sum]
    refine (Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal (Real.log 3) + ENNReal.ofReal 2)
      fun j _ ↦ ?_).trans_eq (by simp [mul_add]); rw [sinGaussianEnc_apply]
    set mj := Real.sin (concat2n (datasetFeatures p.1) (datasetFeatures p.2.1) j + p.2.2.1)
    have hm2 : klDiv (gaussianReal mj 1) (gaussianReal 1 1) ≤ ENNReal.ofReal 2 := by
      rw [InformationTheory.klDiv_gaussianReal_same_var mj 1 one_ne_zero]
      have := abs_le.mp (Real.abs_sin_le_one (concat2n (datasetFeatures p.1) (datasetFeatures
        p.2.1) j + p.2.2.1)); exact ENNReal.ofReal_le_ofReal (by simp [NNReal.coe_one]; nlinarith)
    by_cases hj : j = 0
    · have hsm : ((3⁻¹ : ℝ≥0) : ℝ≥0∞) • gaussianReal 1 1 ≤ ν₀ := fun A ↦ by
        simp only [ν₀, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul, one_div]
        exact le_add_self
      have hdom := InformationTheory.klDiv_le_of_smul_le_right (Q := gaussianReal mj 1)
        (P := gaussianReal 1 1) (R := ν₀) (by norm_num : (0 : ℝ≥0) < 3⁻¹) hsm
      rw [NNReal.coe_inv, NNReal.coe_ofNat, Real.log_inv, neg_neg] at hdom
      simpa [hj] using hdom.trans (add_le_add le_rfl hm2)
    · have hsm : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • gaussianReal 1 1 ≤ ν₁ := fun A ↦ by
        simp only [ν₁, InformationTheory.symmetricGaussianMixture_def, add_apply, smul_apply]
        exact le_add_self
      have hdom := InformationTheory.klDiv_le_of_smul_le_right (Q := gaussianReal mj 1)
        (P := gaussianReal 1 1) (R := ν₁) (by norm_num : (0 : ℝ≥0) < 2⁻¹) hsm
      rw [NNReal.coe_inv, NNReal.coe_ofNat, Real.log_inv, neg_neg] at hdom
      simpa [hj] using hdom.trans (add_le_add (ENNReal.ofReal_le_ofReal (Real.log_le_log
        zero_lt_two (by norm_num))) hm2)
  exact ⟨witnessDataLaw, alg, sinGaussianEnc, signDec, Q, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hPS, hNotSym, hMDL⟩

private noncomputable def cePplus : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
private noncomputable def cePminus : Measure ℝ := volume.restrict (Set.Icc (2 : ℝ) 3)
private instance instIsProbabilityMeasureCePplus : IsProbabilityMeasure cePplus :=
  ⟨by rw [cePplus, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
private instance instIsProbabilityMeasureCePminus : IsProbabilityMeasure cePminus :=
  ⟨by rw [cePminus, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
private noncomputable def ceQ0 : Measure ℝ := (2⁻¹ : ℝ≥0) • cePplus + (2⁻¹ : ℝ≥0) • cePminus
private instance instIsProbabilityMeasureCeQ0 : IsProbabilityMeasure ceQ0 :=
  isProbabilityMeasure_add_nnreal (by ext; norm_num) cePplus cePminus
private noncomputable def ceBoolKernel : Kernel Bool ℝ :=
  ⟨fun b ↦ if b then cePplus else cePminus, Measurable.of_discrete⟩
private instance instIsMarkovKernelCeBoolKernel : IsMarkovKernel ceBoolKernel :=
  ⟨fun b ↦ by cases b; exacts [instIsProbabilityMeasureCePminus, instIsProbabilityMeasureCePplus]⟩
private theorem klDiv_ceBoolKernel_le (b : Bool) :
    klDiv (ceBoolKernel b) ceQ0 ≤ ENNReal.ofReal (Real.log 2) := by
  let m : Measure Bool := (2⁻¹ : ℝ≥0) • Measure.dirac true + (2⁻¹ : ℝ≥0) • Measure.dirac false
  have : IsProbabilityMeasure m := isProbabilityMeasure_add_nnreal (by ext; norm_num) _ _
  have hm : m.bind ceBoolKernel = ceQ0 := by
    ext A hA; rw [Measure.bind_apply hA (Kernel.measurable ceBoolKernel).aemeasurable]
    simp [m, ceQ0, lintegral_smul_measure, ceBoolKernel, ENNReal.smul_def]
  rw [← Measure.dirac_bind (Kernel.measurable ceBoolKernel) b, ← hm]
  have hdp := InformationTheory.klDiv_comp_le_klDiv_add_lintegral (μ := Measure.dirac b) (ν := m)
    (κ := ceBoolKernel) (η := ceBoolKernel)
  simp only [klDiv_self, lintegral_zero, add_zero] at hdp; refine hdp.trans_eq ?_
  cases b
  · dsimp [m]; rw [add_comm]
    exact InformationTheory.klDiv_dirac_midpoint_of_ne Bool.false_ne_true
  · exact InformationTheory.klDiv_dirac_midpoint_of_ne Bool.false_ne_true.symm
private def ceHitSet : Set (ℝ × (Fin 10 → ℝ)) := ⋃ i : Fin 10, {p | p.1 = p.2 i}
private noncomputable def ceHitFun (p : ℝ × (Fin 10 → ℝ)) : Bool :=
  @ite _ (p ∈ ceHitSet) (Classical.propDecidable _) true false
private theorem measurable_ceHitFun : Measurable ceHitFun := Measurable.ite (MeasurableSet.iUnion
  fun i ↦ measurableSet_eq_fun measurable_fst ((measurable_pi_apply i).comp measurable_snd))
  measurable_const measurable_const
private noncomputable def ceDataLaw : Measure (ℝ × Fin 2) :=
  (gaussianReal 0 1).prod (Measure.dirac 0)
private instance instIsProbabilityMeasureCeDataLaw : IsProbabilityMeasure ceDataLaw := by
  unfold ceDataLaw; infer_instance
private noncomputable def ceEnc : Kernel (ℝ × (Fin 10 → ℝ)) ℝ :=
  ceBoolKernel.comap ceHitFun measurable_ceHitFun
private instance instIsMarkovKernelCeEnc : IsMarkovKernel ceEnc := by unfold ceEnc; infer_instance
private noncomputable def ceDec : Kernel (ℝ × ℝ) (Fin 2) := Kernel.deterministic
  (fun p : ℝ × ℝ ↦ @ite _ (p.1 ∈ Set.Icc (0 : ℝ) 1) (Classical.propDecidable _) 0 1)
  (Measurable.ite (measurableSet_Icc.preimage measurable_fst) measurable_const measurable_const)
private instance instIsMarkovKernelCeDec : IsMarkovKernel ceDec := by unfold ceDec; infer_instance
private theorem ce_hD_one_zero : hD 1 0 = 2 := by
  rw [hD_def, binEntropy2_one, binEntropy2_zero, add_zero, binEntropy2_half]; ring
private abbrev CeSeed :=
  ((Fin 10 → ℝ × Fin 2) × (Fin 10 → ℝ × Fin 2) × ℝ) × StronglySymmetricPriorSpace 2 10 ℝ
private abbrev CeBase := (Fin 10 → ℝ × Fin 2) × (Fin 10 → ℝ × Fin 2) × ((Fin 10 → ℝ) × ℝ)
private theorem ce_ae_disjoint_zero_labels :
    ∀ᵐ ss' ∂((sampleLaw ceDataLaw 10).prod (sampleLaw ceDataLaw 10)),
      (∀ wd : ℝ, empRisk ceEnc ceDec ss'.1 (datasetFeatures ss'.1, wd) = 0 ∧
        empRisk ceEnc ceDec ss'.2 (datasetFeatures ss'.1, wd) = 1) ∧
      datasetLabels ss'.1 = (fun _ ↦ 0) ∧ datasetLabels ss'.2 = (fun _ ↦ 0) := by
  classical
  have hloss_hit : ∀ (x : ℝ) (we : Fin 10 → ℝ) (wd : ℝ), (∃ k : Fin 10, x = we k) →
      sampleLoss ceEnc ceDec (x, 0) (we, wd) = 0 := fun x we wd ⟨k, hk⟩ ↦ by
    have henc : ceEnc (x, we) = cePplus := by
      simp [ceEnc, ceHitFun, show (x, we) ∈ ceHitSet from Set.mem_iUnion.mpr ⟨k, hk⟩, ceBoolKernel]
    rw [sampleLoss_eq_iterated_integral, henc, cePplus]
    exact (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ((ae_restrict_mem measurableSet_Icc).mono
      fun u hu ↦ by dsimp; rw [ceDec, Kernel.deterministic_apply, integral_dirac]; simp [hu])).trans
      (by simp)
  have hloss_miss : ∀ (x : ℝ) (we : Fin 10 → ℝ) (wd : ℝ), (∀ k : Fin 10, x ≠ we k) →
      sampleLoss ceEnc ceDec (x, 0) (we, wd) = 1 := fun x we wd hmiss ↦ by
    have hp : (x, we) ∉ ceHitSet := fun h ↦ let ⟨k, hk⟩ := Set.mem_iUnion.mp h; hmiss k hk
    have henc : ceEnc (x, we) = cePminus := by simp [ceEnc, ceHitFun, hp, ceBoolKernel]
    rw [sampleLoss_eq_iterated_integral, henc, cePminus]
    exact (integral_congr_ae (g := fun _ ↦ (1 : ℝ)) ((ae_restrict_mem measurableSet_Icc).mono
      fun u hu ↦ by dsimp; rw [ceDec, Kernel.deterministic_apply, integral_dirac]; simp [show
        u ∉ Set.Icc (0 : ℝ) 1 from fun h ↦ by linarith [hu.1, h.2]])).trans (by
      rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num)
  have hlabel_ae : ∀ᵐ s ∂(sampleLaw ceDataLaw 10), ∀ i : Fin 10, (s i).2 = 0 := by
    rw [ae_all_iff]; intro i; rw [ae_iff, sampleLaw_def]
    change (Measure.pi (fun _ : Fin 10 ↦ ceDataLaw))
      (Function.eval i ⁻¹' ((Prod.snd : ℝ × Fin 2 → Fin 2) ⁻¹' ({0}ᶜ : Set (Fin 2)))) = 0
    rw [← Measure.map_apply (measurable_pi_apply i)
        ((MeasurableSet.singleton (0 : Fin 2)).compl.preimage measurable_snd),
      (MeasureTheory.measurePreserving_eval _ i).map_eq, ceDataLaw,
      show Prod.snd ⁻¹' ({0}ᶜ : Set (Fin 2)) = Set.univ ×ˢ ({0}ᶜ : Set (Fin 2)) by ext; simp,
      Measure.prod_prod]; simp
  have hdisj_ae : ∀ s : Fin 10 → ℝ × Fin 2,
      ∀ᵐ s' ∂(sampleLaw ceDataLaw 10), ∀ i j : Fin 10, (s' i).1 ≠ (s j).1 := fun s ↦ by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; rw [ae_iff, sampleLaw_def]
    simp only [not_ne_iff]
    change (Measure.pi (fun _ : Fin 10 ↦ ceDataLaw))
      (Function.eval i ⁻¹' ((Prod.fst : ℝ × Fin 2 → ℝ) ⁻¹' {(s j).1})) = 0
    rw [← Measure.map_apply (measurable_pi_apply i)
        ((MeasurableSet.singleton (s j).1).preimage measurable_fst),
      (MeasureTheory.measurePreserving_eval _ i).map_eq, ceDataLaw,
      show Prod.fst ⁻¹' {(s j).1} = ({(s j).1} : Set ℝ) ×ˢ Set.univ by ext; simp,
      Measure.prod_prod, gaussianReal_apply 0 one_ne_zero {(s j).1}]
    simp [Measure.restrict_eq_zero.mpr (by simp : volume ({(s j).1} : Set ℝ) = 0)]
  have hm_G : MeasurableSet {ss' : (Fin 10 → ℝ × Fin 2) × (Fin 10 → ℝ × Fin 2) |
      (∀ i, (ss'.1 i).2 = 0) ∧ (∀ i, (ss'.2 i).2 = 0) ∧ (∀ i j, (ss'.2 i).1 ≠ (ss'.1 j).1)} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.iInter fun i ↦ measurableSet_eq_fun (f := fun p ↦ (p.1 i).2) (by fun_prop)
      (measurable_const (a := (0 : Fin 2)))).inter ((MeasurableSet.iInter fun i ↦
      measurableSet_eq_fun (f := fun p ↦ (p.2 i).2) (by fun_prop) (measurable_const (a :=
        (0 : Fin 2)))).inter (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      (measurableSet_eq_fun (f := fun p : (Fin 10 → ℝ × Fin 2) × (Fin 10 → ℝ × Fin 2) ↦ (p.2 i).1)
        (g := fun p ↦ (p.1 j).1) (by fun_prop) (by fun_prop)).compl))
  have hae : ∀ᵐ ss' ∂((sampleLaw ceDataLaw 10).prod (sampleLaw ceDataLaw 10)),
      (∀ i, (ss'.1 i).2 = 0) ∧ (∀ i, (ss'.2 i).2 = 0) ∧ (∀ i j, (ss'.2 i).1 ≠ (ss'.1 j).1) := by
    rw [Measure.ae_prod_iff_ae_ae hm_G]; filter_upwards [hlabel_ae] with s hs
    filter_upwards [hlabel_ae, hdisj_ae s] with s' hs' hd; exact ⟨hs, hs', hd⟩
  filter_upwards [hae] with ss' ⟨hs0, hs'0, hdisj⟩
  refine ⟨fun wd ↦ ⟨?_, ?_⟩, funext fun i ↦ (datasetLabels_apply ss'.1 i).trans (hs0 i),
    funext fun i ↦ (datasetLabels_apply ss'.2 i).trans (hs'0 i)⟩
  · have hsum : ∀ i : Fin 10, sampleLoss ceEnc ceDec (ss'.1 i) (datasetFeatures ss'.1, wd) = 0 :=
      fun i ↦ by
        rw [show ss'.1 i = ((ss'.1 i).1, 0) from Prod.ext rfl (hs0 i)]
        exact hloss_hit _ _ _ ⟨i, (datasetFeatures_apply ss'.1 i).symm⟩
    rw [empRisk_def]; simp [hsum]
  · have hsum2 : ∀ i : Fin 10, sampleLoss ceEnc ceDec (ss'.2 i) (datasetFeatures ss'.1, wd) = 1 :=
      fun i ↦ by
        rw [show ss'.2 i = ((ss'.2 i).1, 0) from Prod.ext rfl (hs'0 i)]
        exact hloss_miss _ _ _ fun k ↦ by rw [datasetFeatures_apply]; exact hdisj i k
    rw [empRisk_def]; simp [hsum2]

/-- Genuine continuous-feature counterexample at $n = 10$, $\delta = 1 / 2$, $\varepsilon_p = 0$
($X = \mathbb{R}$, $U = \mathbb{R}$, $C = 2$) refuting the unscaled Proposition 1 differentially
private prior tail bound lacking $2 / \ln 2$. -/
theorem counterexample_unscaled_dp_prior_tail_bound :
    ∃ (μ : Measure (ℝ × Fin 2)) (μV : Measure ℝ)
      (g : (Fin 10 → ℝ × Fin 2) × ℝ → (Fin 10 → ℝ) × ℝ) (hg : Measurable g)
      (enc : Kernel (ℝ × (Fin 10 → ℝ)) ℝ) (dec : Kernel (ℝ × ℝ) (Fin 2))
      (T : Kernel ((Fin 10 → ℝ × Fin 2) × ((Fin 10 → ℝ) × ℝ)) (StronglySymmetricPriorSpace 2 10 ℝ)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure μV ∧ IsMarkovKernel enc ∧
      IsMarkovKernel dec ∧ IsMarkovKernel T ∧ IsDifferentiallyPrivatePrior g T 0 ∧
      (∀ᵐ r ∂(seedPriorJointLaw μ μV g hg T),
        klDiv (latent2nKernel 10 enc
            (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1))
          (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1)) ≠ ⊤) ∧
      ¬ (1 - (1 / 2 : ℝ) ≤ (seedPriorJointLaw μ μV g hg T).real
        {r | hD (empRisk enc dec r.1.2.1 (g (r.1.1, r.1.2.2)))
              (empRisk enc dec r.1.1 (g (r.1.1, r.1.2.2))) ≤
            ((klDiv (latent2nKernel 10 enc
                (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1))
                (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1))).toReal +
              Real.log (2 * (10 : ℝ) / (1 / 2))) / 10 +
            (∫ yHat2n, hLabelShift (datasetLabels r.1.1) (datasetLabels r.1.2.1)
                (firstHalf2n yHat2n) (secondHalf2n yHat2n)
                ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels r.1.1) (datasetLabels r.1.2.1))
              ∂(postPred2nKernel 10 enc dec (r.1.1, r.1.2.1, g (r.1.1, r.1.2.2))))}) := by
  let μV : Measure ℝ := gaussianReal 0 1
  let g : (Fin 10 → ℝ × Fin 2) × ℝ → (Fin 10 → ℝ) × ℝ := fun p ↦ (datasetFeatures p.1, p.2)
  have hg : Measurable g := (measurable_datasetFeatures.comp measurable_fst).prodMk measurable_snd
  let q₀ := StronglySymmetricPriorSpace.ofPerLabel (U := ℝ) 10 (fun _ : Fin 2 ↦ ceQ0)
  let T : Kernel ((Fin 10 → ℝ × Fin 2) × ((Fin 10 → ℝ) × ℝ)) (StronglySymmetricPriorSpace 2 10 ℝ) :=
    Kernel.const _ (Measure.dirac q₀)
  have hDP : IsDifferentiallyPrivatePrior g T 0 := (isDifferentiallyPrivatePrior_iff).mpr fun _ ↦
    (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mpr fun _ _ _ ↦ by simp [T]
  have hkl_ae : ∀ᵐ r ∂(seedPriorJointLaw ceDataLaw μV g hg T), klDiv (latent2nKernel 10 ceEnc
      (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1)) (r.2.toKernel
      (datasetLabels r.1.1, datasetLabels r.1.2.1)) ≤ ENNReal.ofReal (20 * Real.log 2) :=
    ae_seedPrior_klDiv_mem ceDataLaw μV g hg ceEnc T measurableSet_Iic fun p hB ↦ by
      have hle : klDiv (latent2nKernel 10 ceEnc (datasetFeatures p.1, datasetFeatures p.2.1,
          (g (p.1, p.2.2)).1)) (q₀.toKernel (datasetLabels p.1, datasetLabels p.2.1)) ≤
          ENNReal.ofReal (20 * Real.log 2) := by
        rw [latent2nKernel_apply, StronglySymmetricPriorSpace.toKernel_ofPerLabel,
          perLabelPriorKernel_apply, InformationTheory.klDiv_pi_eq_sum]
        exact (Finset.sum_le_sum fun _ _ ↦ klDiv_ceBoolKernel_le _).trans_eq
          (by simp [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 20)])
      dsimp only [T]; rw [Kernel.const_apply, Measure.dirac_apply' _ hB]
      exact Set.indicator_of_notMem (not_not.mpr hle) _
  let π₁₂ : CeSeed → (Fin 10 → ℝ × Fin 2) × (Fin 10 → ℝ × Fin 2) := fun r ↦ (r.1.1, r.1.2.1)
  have hm_proj : (seedPriorJointLaw ceDataLaw μV g hg T).map π₁₂ =
      (sampleLaw ceDataLaw 10).prod (sampleLaw ceDataLaw 10) := by
    symm; refine Measure.prod_eq fun A B hA hB ↦ ?_
    rw [Measure.map_apply (by unfold π₁₂; fun_prop) (hA.prod hB), seedPriorJointLaw_def,
      show π₁₂ ⁻¹' (A ×ˢ B) = (A ×ˢ (B ×ˢ Set.univ)) ×ˢ Set.univ by ext; simp [π₁₂],
      Measure.compProd_apply_prod (hA.prod (hB.prod MeasurableSet.univ)) MeasurableSet.univ]
    simp [Measure.prod_prod]
  have hae_r := (MeasurePreserving.quasiMeasurePreserving ⟨by unfold π₁₂; fun_prop, hm_proj⟩).ae
    ce_ae_disjoint_zero_labels
  let ev := {r : CeSeed | hD (empRisk ceEnc ceDec r.1.2.1 (g (r.1.1, r.1.2.2)))
      (empRisk ceEnc ceDec r.1.1 (g (r.1.1, r.1.2.2))) ≤ ((klDiv (latent2nKernel 10 ceEnc
        (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1))
        (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1))).toReal +
        Real.log (2 * (10 : ℝ) / (1 / 2))) / 10 + (∫ yHat2n, hLabelShift (datasetLabels r.1.1)
        (datasetLabels r.1.2.1) (firstHalf2n yHat2n) (secondHalf2n yHat2n) ((1 / 2 : ℝ) *
        empLabelL1Dist (datasetLabels r.1.1) (datasetLabels r.1.2.1)) ∂(postPred2nKernel 10 ceEnc
        ceDec (r.1.1, r.1.2.1, g (r.1.1, r.1.2.2))))}
  have hlog40 : Real.log (2 * (10 : ℝ) / (1 / 2)) < 6 * Real.log 2 := (Real.log_lt_log (by norm_num)
    (by norm_num : 2 * (10 : ℝ) / (1 / 2) < (2 : ℝ) ^ 6)).trans_eq (by rw [Real.log_pow]; norm_num)
  have hnull : (seedPriorJointLaw ceDataLaw μV g hg T) ev = 0 := by
    have hae_not : ∀ᵐ r ∂(seedPriorJointLaw ceDataLaw μV g hg T), r ∉ ev := by
      filter_upwards [hae_r, hkl_ae] with r ⟨hr, hl1, hl2⟩ hkl hmem
      have hhD : hD (empRisk ceEnc ceDec r.1.2.1 (g (r.1.1, r.1.2.2)))
          (empRisk ceEnc ceDec r.1.1 (g (r.1.1, r.1.2.2))) = 2 := by
        have hrisk := hr r.1.2.2; simp only [g] at hrisk ⊢; rw [hrisk.2, hrisk.1, ce_hD_one_zero]
      have hshift : ∫ yHat2n, hLabelShift (datasetLabels r.1.1) (datasetLabels r.1.2.1)
          (firstHalf2n yHat2n) (secondHalf2n yHat2n) ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels
          r.1.1) (datasetLabels r.1.2.1)) ∂(postPred2nKernel 10 ceEnc ceDec (r.1.1, r.1.2.1,
          g (r.1.1, r.1.2.2))) = 0 := by rw [hl1, hl2]; simp [hLabelShift_def]
      have hkl_real : (klDiv (latent2nKernel 10 ceEnc (datasetFeatures r.1.1,
          datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1)) (r.2.toKernel (datasetLabels r.1.1,
          datasetLabels r.1.2.1))).toReal ≤ 20 * Real.log 2 :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl).trans_eq
          (ENNReal.toReal_ofReal (mul_nonneg (by norm_num) log_two_pos.le))
      have hmem' : _ ≤ _ := hmem; have := log_two_lt_three_fourths; linarith
    rw [ae_iff] at hae_not; simpa [not_not] using hae_not
  exact ⟨ceDataLaw, μV, g, hg, ceEnc, ceDec, T, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hDP, hkl_ae.mono fun _ h ↦ (h.trans_lt ENNReal.ofReal_lt_top).ne,
    by rw [Measure.real, hnull, ENNReal.toReal_zero]; norm_num⟩

/-- Genuine continuous-feature counterexample at $n = 10$, $\varepsilon = (\ln 2) / 2$, $\delta = 0$
($X = \mathbb{R}$, $U = \mathbb{R}$, $C = 2$) refuting the unscaled Proposition 2 in-expectation
$h_D$ generalization bound lacking $2 / \ln 2$. -/
theorem counterexample_unscaled_partially_symmetric_exp_bound :
    ∃ (μ : Measure (ℝ × Fin 2)) (alg : Kernel (Fin 10 → ℝ × Fin 2) ((Fin 10 → ℝ) × ℝ))
      (enc : Kernel (ℝ × (Fin 10 → ℝ)) ℝ) (dec : Kernel (ℝ × ℝ) (Fin 2))
      (Q : Kernel ((Fin 10 → ℝ × Fin 2) × (Fin 10 → ℝ × Fin 2) × (Fin 10 → ℝ)) (Fin 20 → ℝ)),
      IsProbabilityMeasure μ ∧ IsMarkovKernel alg ∧ IsMarkovKernel enc ∧
      IsMarkovKernel dec ∧ IsMarkovKernel Q ∧
      IsPartiallySymmetricPrior μ 10 alg Q (Real.log 2 / 2) 0 ∧ ¬ IsSymmetricPrior Q ∧
      mdlENNReal μ 10 alg enc Q ≠ ⊤ ∧
      ¬ (∫ q, hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
            (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2))
          ∂(predLawP1 μ 10 alg enc dec) ≤
        (mdl μ 10 alg enc Q + Real.log (10 * Real.exp (Real.log 2 / 2))) / 10 +
          empLabelDiffResidual μ 10 alg enc dec) := by
  let alg : Kernel (Fin 10 → ℝ × Fin 2) ((Fin 10 → ℝ) × ℝ) :=
    Kernel.deterministic (fun s ↦ (datasetFeatures s, 0)) (by fun_prop)
  let ν₀ : Measure ℝ := (4 / 7 : ℝ≥0) • cePplus + (3 / 7 : ℝ≥0) • cePminus
  have : IsProbabilityMeasure ν₀ := isProbabilityMeasure_add_nnreal (by ext; norm_num) _ _
  let Q : Kernel ((Fin 10 → ℝ × Fin 2) × (Fin 10 → ℝ × Fin 2) × (Fin 10 → ℝ)) (Fin 20 → ℝ) :=
    Kernel.const _ (Measure.pi fun j : Fin 20 ↦ if j = 0 then ν₀ else ceQ0)
  have ha1 : (1 : ℝ≥0∞) ≤ ((8 / 7 : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.one_le_coe_iff.mpr (by rw [← NNReal.coe_le_coe]; norm_num)
  have hb1 : (1 : ℝ≥0∞) ≤ ((7 / 6 : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.one_le_coe_iff.mpr (by rw [← NNReal.coe_le_coe]; norm_num)
  have hexp : ((4 / 3 : ℝ≥0) : ℝ) ≤ Real.exp (Real.log 2 / 2) := by
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (Real.log 2 / 2) = Real.log 2 by
        norm_num; ring, Real.exp_log zero_lt_two]
    push_cast; norm_num
  have hab : ((8 / 7 : ℝ≥0) : ℝ≥0∞) * (7 / 6 : ℝ≥0) ≤
      ENNReal.ofReal (Real.exp (Real.log 2 / 2)) := by
    rw [← ENNReal.coe_mul, show (8 / 7 : ℝ≥0) * (7 / 6) = 4 / 3 by ext; norm_num,
      ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hexp
  have hPS := isPartiallySymmetricPrior_const_pi_ite ceDataLaw alg ν₀ ceQ0 ha1 hb1
    (mix_le_smul_mix _ _ (4 / 7) (3 / 7) (8 / 7) 2⁻¹ 2⁻¹ (by norm_num) (by norm_num))
    (mix_le_smul_mix _ _ 2⁻¹ 2⁻¹ (7 / 6) (4 / 7) (3 / 7) (by norm_num) (by norm_num)) hab
  have hcp : cePplus (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [cePplus, Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
    norm_num
  have hcm : cePminus (Set.Icc (0 : ℝ) 1) = 0 := by
    have hdisj : Set.Icc (0 : ℝ) 1 ∩ Set.Icc (2 : ℝ) 3 = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ by linarith [hx.1.2, hx.2.1]
    rw [cePminus, Measure.restrict_apply measurableSet_Icc, hdisj, measure_empty]
  have hne_ν : ν₀ ≠ ceQ0 := fun heq ↦ by
    have hI := congrArg (fun m : Measure ℝ ↦ m (Set.Icc (0 : ℝ) 1)) heq
    simp only [ceQ0, ν₀, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul, hcp, hcm, mul_one,
      mul_zero, add_zero] at hI
    have := congrArg ENNReal.toReal hI; norm_num at this
  have hNotSym : ¬ IsSymmetricPrior Q :=
    not_isSymmetricPrior_const_pi_ite 10 (by norm_num) (0 : ℝ) (fun _ ↦ 0) ν₀ ceQ0 hne_ν
  have hmdl_le : mdlENNReal ceDataLaw 10 alg ceEnc Q ≤ ENNReal.ofReal (21 * Real.log 2) := by
    refine mdlENNReal_le_of_pointwise ceDataLaw alg ceEnc Q fun p ↦ ?_
    rw [Kernel.const_apply, latent2nKernel_apply, InformationTheory.klDiv_pi_eq_sum,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 20))]
    have hsm : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • ceQ0 ≤ ν₀ := fun A ↦ by
      have hm : ceQ0 A ≤ (2 : ℝ≥0∞) * ν₀ A := by
        simpa [ceQ0, ν₀, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_ofNat,
          mul_add] using mix_le_smul_mix cePplus cePminus 2⁻¹ 2⁻¹ 2 (4 / 7) (3 / 7)
          (by norm_num) (by norm_num) A
      have hm' : (2⁻¹ : ℝ≥0∞) * ceQ0 A ≤ (2⁻¹ : ℝ≥0∞) * ((2 : ℝ≥0∞) * ν₀ A) := by gcongr
      simpa [smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num :
        (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top] using hm'
    have h0 : klDiv (ceEnc (concat2n (datasetFeatures p.1) (datasetFeatures p.2.1) 0, p.2.2.1)) ν₀
        ≤ ENNReal.ofReal (2 * Real.log 2) := by
      have hdom := InformationTheory.klDiv_le_of_smul_le_right (Q := ceEnc (concat2n
        (datasetFeatures p.1) (datasetFeatures p.2.1) 0, p.2.2.1)) (P := ceQ0) (R := ν₀)
        (by norm_num : (0 : ℝ≥0) < 2⁻¹) hsm
      rw [NNReal.coe_inv, NNReal.coe_ofNat, Real.log_inv, neg_neg] at hdom
      exact hdom.trans ((add_le_add le_rfl (klDiv_ceBoolKernel_le _)).trans_eq
        (by rw [← ENNReal.ofReal_add log_two_pos.le log_two_pos.le]; ring_nf))
    have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin 20),
        klDiv (ceEnc (concat2n (datasetFeatures p.1) (datasetFeatures p.2.1) j, p.2.2.1))
          (if j = 0 then ν₀ else ceQ0) ≤ 19 * ENNReal.ofReal (Real.log 2) := by
      refine (Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal (Real.log 2)) fun j hj ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; norm_num)
      simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]
      exact klDiv_ceBoolKernel_le _
    rw [show (19 : ℝ≥0∞) = ENNReal.ofReal (19 : ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)] at hrest
    simp only [↓reduceIte]
    refine (add_le_add h0 hrest).trans_eq ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) log_two_pos.le)
      (mul_nonneg (by norm_num) log_two_pos.le)]
    congr 1; ring
  have hmdl_fin : mdlENNReal ceDataLaw 10 alg ceEnc Q ≠ ⊤ :=
    (hmdl_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hmdl_real : mdl ceDataLaw 10 alg ceEnc Q ≤ 21 * Real.log 2 := by
    rw [mdl_def]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmdl_le).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (by norm_num) log_two_pos.le))
  have hm_base_ss' : (baseSS'WLaw ceDataLaw 10 alg).map (fun p ↦ (p.1, p.2.1)) =
      (sampleLaw ceDataLaw 10).prod (sampleLaw ceDataLaw 10) := by
    symm; refine Measure.prod_eq fun A B hA hB ↦ ?_
    rw [Measure.map_apply (by fun_prop) (hA.prod hB), baseSS'WLaw_def, show (fun p : CeBase ↦
      (p.1, p.2.1)) ⁻¹' (A ×ˢ B) = A ×ˢ (B ×ˢ Set.univ) by ext; simp,
      Measure.compProd_apply_prod hA (hB.prod MeasurableSet.univ)]
    simp [Kernel.prod_apply, Kernel.const_apply, Measure.prod_prod, mul_comm]
  have hae : ∀ᵐ p ∂(baseSS'WLaw ceDataLaw 10 alg), empRisk ceEnc ceDec p.1 p.2.2 = 0 ∧
      empRisk ceEnc ceDec p.2.1 p.2.2 = 1 ∧ datasetLabels p.1 = (fun _ ↦ 0) ∧
      datasetLabels p.2.1 = (fun _ ↦ 0) := by
    have hae_w : ∀ᵐ (p : CeBase) ∂(baseSS'WLaw ceDataLaw 10 alg),
        p.2.2 = (datasetFeatures p.1, 0) := by
      rw [baseSS'WLaw_def, Measure.ae_compProd_iff (measurableSet_eq_fun (f := fun p : CeBase ↦
        p.2.2) (g := fun p ↦ (datasetFeatures p.1, 0)) (by fun_prop) (by fun_prop))]
      exact Filter.Eventually.of_forall fun s ↦ by
        dsimp only [alg]; rw [Kernel.prod_apply, Kernel.const_apply, Kernel.deterministic_apply]
        exact Measure.quasiMeasurePreserving_snd.ae (by simp : ∀ᵐ w ∂Measure.dirac
          (datasetFeatures s, (0 : ℝ)), w = (datasetFeatures s, 0))
    filter_upwards [(MeasurePreserving.quasiMeasurePreserving ⟨by fun_prop, hm_base_ss'⟩).ae
      ce_ae_disjoint_zero_labels, hae_w] with p ⟨hr, hl1, hl2⟩ hw
    rw [hw]; exact ⟨(hr 0).1, (hr 0).2, hl1, hl2⟩
  have hres0 : empLabelDiffResidual ceDataLaw 10 alg ceEnc ceDec = 0 := by
    rw [← integral_baseSS'WLaw_condLabelShift]
    exact (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (hae.mono fun p hp ↦ by
      dsimp only; rw [condLabelShift_def, hp.2.2.1, hp.2.2.2]; simp [hLabelShift_def])).trans
      (by simp)
  have hpop1 : ∫ sw, popRisk ceDataLaw ceEnc ceDec sw.2 ∂(sampleLaw ceDataLaw 10 ⊗ₘ alg) = 1 := by
    rw [← integral_predLawP1_secondHalf2n (by omega), integral_predLawP1_secondHalf2n_eq_base]
    exact (integral_congr_ae (hae.mono fun p hp ↦ hp.2.1)).trans (by simp)
  have hemp0 : ∫ sw, empRisk ceEnc ceDec sw.1 sw.2 ∂(sampleLaw ceDataLaw 10 ⊗ₘ alg) = 0 := by
    rw [← integral_predLawP1_firstHalf2n, integral_predLawP1_firstHalf2n_eq_base]
    exact (integral_congr_ae (hae.mono fun p hp ↦ hp.1)).trans (by simp)
  have hlhs_ge : 2 ≤ ∫ q, hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
      (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2))
      ∂(predLawP1 ceDataLaw 10 alg ceEnc ceDec) := by
    have hj := hD_expected_risks_le_integral_predLawP1 (by omega) ceDataLaw alg ceEnc ceDec
    rw [hpop1, hemp0, ce_hD_one_zero] at hj; linarith
  have hlog_exp : Real.log (10 * Real.exp (Real.log 2 / 2)) < 4 * Real.log 2 := by
    have hpow : (10 * Real.exp (Real.log 2 / 2)) ^ 2 < ((2 : ℝ) ^ 4) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      simp [show (2 : ℝ) * (Real.log 2 / 2) = Real.log 2 by ring, Real.exp_log zero_lt_two]
      norm_num
    exact (Real.log_lt_log (by positivity) (lt_of_pow_lt_pow_left₀ 2 (by positivity) hpow)).trans_eq
      (by rw [Real.log_pow]; norm_num)
  exact ⟨ceDataLaw, alg, ceEnc, ceDec, Q, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hPS, hNotSym, hmdl_fin,
    by have := log_two_lt_three_fourths; linarith⟩

end WitnessesAndCounterexamples

end Papers.arxiv_2502_15540
