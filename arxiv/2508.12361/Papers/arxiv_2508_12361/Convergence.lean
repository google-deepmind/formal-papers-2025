module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Su, Jianming Huang, Yang Yusen, Zhongxi
   Fang, Hiroyuki Kasai, "Navigating the Exploration-Exploitation Tradeoff in Inference-Time
   Scaling of Diffusion Models", arXiv:2508.12361 (v1), https://arxiv.org/abs/2508.12361v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.SequentialMonteCarlo.ParticleFilter
public import Papers.arxiv_2508_12361.SequentialSearch

/-!
# Convergence of Funnel-SMC with Adaptive Temperature (F-SMC-A)

Asymptotic convergence of Funnel Sequential Monte Carlo with Adaptive Temperature (F-SMC-A) on a
finite-dimensional real inner product space `E` under standard Lean axioms:
- Reward-tilted Boltzmann--Gibbs target distribution `rewardTiltedTarget` (Eq. (8)).
- Path-prefix Feynman--Kac lifting (`reversePathInitLaw`, `reversePathTransitionKernel`,
  `reversePathUncondLaw`) of the time-reversed DDPM chain and terminal marginal identity
  `feynmanKacFlow_reversePath_map_last_eq_rewardTiltedTarget` (Eq. (9)--(10)).
- Path-prefix liftings `diffPathPotential`, `maxPathPotential`, `tweedieDiffPathPotential`, and
  `tweedieMaxPathPotential` of the Difference (Diff) and Maximum (Max) potentials with
  Feynman--Kac regularity and product identities.
- Asymptotic $L^2$, in-probability, and in-expectation convergence of F-SMC-A along any
  reverse-time funnel schedule $N_0^{(k)} \le \cdots \le N_T^{(k)}$ with $N_0^{(k)} \to \infty$
  (`fsmc_convergence_l2`, `fsmc_convergence_inProbability`, `fsmc_convergence_inExpectation`),
  specialized to both noisy-state and Tweedie-evaluated F-SMC-A(D) and F-SMC-A(M), plus
  non-vacuous end-to-end witnesses (`exists_fsmc_endToEnd_convergence_witness`,
  `exists_fsmc_tweedie_endToEnd_convergence_witness`).

## Source correspondence

- `arxiv1.0.tex` (`arXiv:2508.12361v1`):
  - Section 4.1, Eq. (8): `rewardTiltedTarget`,
    `isProbabilityMeasure_rewardTiltedTarget`, `rewardTiltedTarget_eq_withDensity`.
  - Section 4.2, Table 1, Algorithm 1: `tweedieDiffPathPotential`, `tweedieMaxPathPotential`,
    `isRegularFeynmanKac_tweedieDiffPathPotential`, `isRegularFeynmanKac_tweedieMaxPathPotential`,
    `fsmc_tweedieDiff_convergence_l2`, `fsmc_tweedieDiff_convergence_inProbability`,
    `fsmc_tweedieDiff_convergence_inExpectation`, `fsmc_tweedieMax_convergence_l2`,
    `fsmc_tweedieMax_convergence_inProbability`, `fsmc_tweedieMax_convergence_inExpectation`,
    `exists_fsmc_tweedie_endToEnd_convergence_witness`.
  - Section 4.3, Eq. (9)--(13):
    `reversePathInitLaw`, `reversePathTransitionKernel`, `reversePathUncondLaw`,
    `feynmanKacFlow_reversePath_map_last_eq_rewardTiltedTarget`, `diffPathPotential`,
    `maxPathPotential`, `fsmc_convergence_l2`, `fsmc_convergence_inProbability`,
    `fsmc_convergence_inExpectation`.
  - Appendix 5: `tendsto_funnelSchedule_of_tendsto_zero`,
    `isRegularFeynmanKac_diffPathPotential`, `isRegularFeynmanKac_maxPathPotential`,
    `fsmc_diff_convergence_inProbability`, `fsmc_diff_convergence_inExpectation`,
    `fsmc_max_convergence_inProbability`, `fsmc_max_convergence_inExpectation`,
    `exists_fsmc_endToEnd_convergence_witness`.

## Formalization Notes

- Section 5 (`arxiv1.0.tex:507`) and Appendix 2 (`arxiv1.0.tex:627`) use systematic resampling in
  experiments, whereas Theorem 1 (`arxiv1.0.tex:406-417`) leaves the resampling policy unspecified.
  Because unshuffled systematic resampling (`smcSelectionKernel .systematic`) fails uniform
  $L^2$-consistency across variable population sizes
  (`not_exists_uniform_consistent_smcSelectionKernel_systematic`), the unconditional convergence
  theorems (`fsmc_convergence_*`, `fsmc_diff_convergence_*`, `fsmc_max_convergence_*`,
  `fsmc_tweedieDiff_convergence_*`, `fsmc_tweedieMax_convergence_*`) restrict `scheme` to
  `.multinomial ∨ .stratified`.
- Both the literal noisy-state potentials from the proof of Theorem 1 (`diffPathPotential`,
  `maxPathPotential`) and the Tweedie-evaluated potentials from Table 1 / Section 4.2 / Algorithm 1
  (`tweedieDiffPathPotential`, `tweedieMaxPathPotential`) are formalized and proved to converge to
  `rewardTiltedTarget`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_12361

open MeasureTheory ProbabilityTheory PaperLib PaperLib.ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

section RewardTiltedTarget

private lemma measureEval_pos_of_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) {f : Ω → ℝ}
    (hf : MeasureTheory.IsBoundedMeasurable f) (hf_pos : ∀ x, 0 < f x) :
    0 < measureEval μ f := by
  rw [measureEval_apply]
  refine (integral_pos_iff_support_of_nonneg (fun x ↦ (hf_pos x).le) hf.integrable_finite).mpr ?_
  rw [show Function.support f = Set.univ from Set.eq_univ_of_forall fun x ↦ (hf_pos x).ne']
  exact pos_iff_ne_zero.mpr hμ

private lemma isBoundedMeasurable_exp_reward {E c : Type*} [MeasurableSpace E]
    {r : E → c → ℝ} (lam : ℝ) (prompt : c)
    (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt)) :
    MeasureTheory.IsBoundedMeasurable (fun x ↦ Real.exp (lam * r x prompt)) := by
  rcases hr with ⟨hrm, M, hM⟩
  refine ⟨Real.measurable_exp.comp (hrm.const_mul lam), Real.exp (|lam| * max M 0), fun x ↦ ?_⟩
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hM x).trans (le_max_left M 0)) (abs_nonneg lam)

private lemma measureEval_exp_reward_pos {E c : Type*} [MeasurableSpace E]
    (pPre : Measure E) [IsProbabilityMeasure pPre] {r : E → c → ℝ} (lam : ℝ) (prompt : c)
    (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt)) :
    0 < measureEval pPre (fun x ↦ Real.exp (lam * r x prompt)) :=
  measureEval_pos_of_pos (by simp) (isBoundedMeasurable_exp_reward lam prompt hr)
    (fun _ ↦ Real.exp_pos _)

/-- Reward-tilted target distribution $p_{\mathrm{tar}}(\mathrm{d}x) \propto
\exp(\lambda r(x, \mathbf{c}))\,p_{\mathrm{pre}}(\mathrm{d}x)$ via Boltzmann--Gibbs tilting. -/
@[expose]
def rewardTiltedTarget {E c : Type*} [MeasurableSpace E] (pPre : Measure E) (r : E → c → ℝ)
    (lam : ℝ) (prompt : c) : Measure E :=
  ProbabilityTheory.boltzmannGibbs (fun x ↦ Real.exp (lam * r x prompt)) pPre
/-- Defining formula for `rewardTiltedTarget`. -/
theorem rewardTiltedTarget_def {E c : Type*} [MeasurableSpace E] (pPre : Measure E)
    (r : E → c → ℝ) (lam : ℝ) (prompt : c) :
    rewardTiltedTarget pPre r lam prompt =
      ProbabilityTheory.boltzmannGibbs (fun x ↦ Real.exp (lam * r x prompt)) pPre := rfl

/-- `rewardTiltedTarget` is a probability measure whenever `pPre` is a probability measure and
`x ↦ r x prompt` is bounded measurable. -/
theorem isProbabilityMeasure_rewardTiltedTarget {E c : Type*} [MeasurableSpace E]
    (pPre : Measure E) [IsProbabilityMeasure pPre] (r : E → c → ℝ) (lam : ℝ) (prompt : c)
    (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt)) :
    IsProbabilityMeasure (rewardTiltedTarget pPre r lam prompt) := by
  rw [rewardTiltedTarget_def]
  exact isProbabilityMeasure_boltzmannGibbs (fun _ ↦ (Real.exp_pos _).le)
    (isBoundedMeasurable_exp_reward lam prompt hr).integrable_finite
    (measureEval_exp_reward_pos pPre lam prompt hr)

/-- Radon--Nikodym density representation of `rewardTiltedTarget` with respect to `pPre`. -/
theorem rewardTiltedTarget_eq_withDensity {E c : Type*} [MeasurableSpace E]
    (pPre : Measure E) [IsProbabilityMeasure pPre] (r : E → c → ℝ) (lam : ℝ) (prompt : c)
    (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt)) :
    rewardTiltedTarget pPre r lam prompt =
      (ENNReal.ofReal (measureEval pPre (fun x ↦ Real.exp (lam * r x prompt))))⁻¹ •
        pPre.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (lam * r x prompt))) := by
  rw [rewardTiltedTarget_def, boltzmannGibbs_of_pos (measureEval_exp_reward_pos pPre lam prompt hr)]

end RewardTiltedTarget

section ReversePathFeynmanKac

private lemma measurable_finSnoc {α : Type*} [MeasurableSpace α] {t : ℕ} :
    Measurable fun p : (Fin (t + 1) → α) × α ↦ (Fin.snoc p.1 p.2 : Fin (t + 2) → α) := by
  refine measurable_pi_iff.mpr fun j ↦ Fin.lastCases ?_ ?_ j
  · simp only [Fin.snoc_last]; exact measurable_snd
  · intro i; simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp measurable_fst

private lemma dirac_prod_eq_map_prodMk' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (x : α) (μ : Measure β) [IsProbabilityMeasure μ] :
    (Measure.dirac x).prod μ = μ.map (Prod.mk x) := by
  ext s hs
  rw [Measure.prod_apply hs, lintegral_dirac' _ (measurable_measure_prodMk_left hs),
    Measure.map_apply measurable_prodMk_left hs]

private def prefixProd {E : Type*} (G : ∀ t, (Fin (t + 1) → E) → ℝ) (t : ℕ)
    (xs : Fin (t + 1) → E) : ℝ :=
  ∏ u : Fin t, G u.val (fun j : Fin (u.val + 1) ↦ xs ⟨j.val, by omega⟩)

private lemma prefixProd_zero {E : Type*} (G : ∀ t, (Fin (t + 1) → E) → ℝ) (xs : Fin 1 → E) :
    prefixProd G 0 xs = 1 := by simp [prefixProd]

private lemma prefixProd_succ_snoc {E : Type*} (G : ∀ t, (Fin (t + 1) → E) → ℝ) (t : ℕ)
    (xs : Fin (t + 1) → E) (y : E) :
    prefixProd G (t + 1) (Fin.snoc xs y) = prefixProd G t xs * G t xs := by
  dsimp only [prefixProd]; rw [Fin.prod_univ_castSucc]; congr 1
  · refine Finset.prod_congr rfl fun u _ ↦ ?_
    congr 1; ext j
    have hfin : (⟨j.val, by omega⟩ : Fin (t + 2)) =
        (⟨j.val, by omega⟩ : Fin (t + 1)).castSucc := rfl
    rw [hfin, Fin.snoc_castSucc]
  · congr 1; ext j
    have hfin : (⟨j.val, by omega⟩ : Fin (t + 2)) = j.castSucc := rfl
    rw [hfin, Fin.snoc_castSucc]

private lemma prefixProd_T_mul_last {E : Type*} (G : ∀ t, (Fin (t + 1) → E) → ℝ) (T : ℕ)
    (xs : Fin (T + 1) → E) :
    prefixProd G T xs * G T xs =
      ∏ t : Fin (T + 1), G t.val (fun j : Fin (t.val + 1) ↦ xs ⟨j.val, by omega⟩) := by
  dsimp only [prefixProd]; rw [Fin.prod_univ_castSucc]; rfl

private lemma measurable_prefixProd {E : Type*} [MeasurableSpace E]
    {G : ∀ t, (Fin (t + 1) → E) → ℝ} (hG : ∀ t, Measurable (G t)) (t : ℕ) :
    Measurable (prefixProd G t) :=
  Finset.measurable_prod _ fun u _ ↦ (hG u.val).comp
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)

private lemma prefixProd_pos {E : Type*} {G : ∀ t, (Fin (t + 1) → E) → ℝ}
    (hG_pos : ∀ t xs, 0 < G t xs) (t : ℕ) (xs : Fin (t + 1) → E) :
    0 < prefixProd G t xs :=
  Finset.prod_pos fun u _ ↦ hG_pos u.val _

private lemma boltzmannGibbs_smul_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {G : Ω → ℝ} {ν : Measure Ω} {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hct : c ≠ ⊤) :
    ProbabilityTheory.boltzmannGibbs G (c • ν) = ProbabilityTheory.boltzmannGibbs G ν := by
  have heval : measureEval (c • ν) G = c.toReal * measureEval ν G := measureEval_smul c ν G
  have hcr : 0 < c.toReal := ENNReal.toReal_pos hc₀ hct
  by_cases hpos : 0 < measureEval ν G
  · have hpos' : 0 < measureEval (c • ν) G := by rw [heval]; exact mul_pos hcr hpos
    rw [boltzmannGibbs_of_pos hpos', boltzmannGibbs_of_pos hpos, heval, withDensity_smul_measure,
      ENNReal.ofReal_mul hcr.le, ENNReal.ofReal_toReal hct,
      ENNReal.mul_inv (Or.inl hc₀) (Or.inl hct), smul_smul]
    congr 1; rw [mul_comm c⁻¹ _, mul_assoc, ENNReal.inv_mul_cancel hc₀ hct, mul_one]
  · have hle : measureEval ν G ≤ 0 := not_lt.mp hpos
    rw [boltzmannGibbs_of_nonpos (by rw [heval]; exact mul_nonpos_of_nonneg_of_nonpos hcr.le hle),
      boltzmannGibbs_of_nonpos hle]

private lemma feynmanKacFlow_eq_inv_smul_unnorm {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)]
    {η₀ : Measure (Ω 0)} {M : ∀ t, Kernel (Ω t) (Ω (t + 1))} {G : ∀ t, Ω t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (t : ℕ) :
    ∃ Z : ℝ≥0∞, Z ≠ 0 ∧ Z ≠ ⊤ ∧
      ProbabilityTheory.feynmanKacFlow η₀ M G t =
        Z⁻¹ • ProbabilityTheory.feynmanKacUnnormFlow η₀ M G t := by
  have := hreg.1
  induction t with
  | zero =>
      refine ⟨1, one_ne_zero, ENNReal.one_ne_top,
        by simp [feynmanKacFlow_zero, feynmanKacUnnormFlow_zero]⟩
  | succ t ih =>
      rcases ih with ⟨Z, hZ₀, hZt, hfl⟩
      have := hreg.2.1 t; have := isFiniteMeasure_feynmanKacUnnormFlow hreg t
      have hne0 : feynmanKacUnnormFlow η₀ M G t Set.univ ≠ 0 := by
        intro h0; have hp := feynmanKacUnnormFlow_univ_pos hreg t; simp [Measure.real, h0] at hp
      have huniv_pos : 0 < measureEval (feynmanKacUnnormFlow η₀ M G t) (G t) :=
        measureEval_pos_of_pos hne0 (hreg.2.2.1 t) (hreg.2.2.2 t)
      refine ⟨ENNReal.ofReal (measureEval (feynmanKacUnnormFlow η₀ M G t) (G t)),
        (ENNReal.ofReal_pos.mpr huniv_pos).ne', ENNReal.ofReal_ne_top, ?_⟩
      rw [feynmanKacFlow_succ, feynmanKacStep_def, hfl,
        boltzmannGibbs_smul_of_pos (ENNReal.inv_ne_zero.mpr hZt) (ENNReal.inv_ne_top.mpr hZ₀),
        boltzmannGibbs_of_pos huniv_pos, feynmanKacUnnormFlow_succ]
      ext s hs
      simp only [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_smul_measure,
        smul_apply, smul_eq_mul]

private lemma boltzmannGibbs_map_comp {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {w : X → ℝ} (hw : MeasureTheory.IsBoundedMeasurable w) (hw_pos : ∀ x, 0 < w x)
    {P : Measure Ω} [IsProbabilityMeasure P] {π : Ω → X} (hπ : Measurable π) :
    (ProbabilityTheory.boltzmannGibbs (w ∘ π) P).map π =
      ProbabilityTheory.boltzmannGibbs w (P.map π) := by
  have : IsProbabilityMeasure (P.map π) :=
    ⟨by rw [Measure.map_apply hπ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hwπ : MeasureTheory.IsBoundedMeasurable (w ∘ π) :=
    ⟨hw.1.comp hπ, hw.2.imp fun M hM ω ↦ hM (π ω)⟩
  have heval_eq : measureEval (P.map π) w = measureEval P (w ∘ π) := by
    rw [measureEval_apply, measureEval_apply,
      integral_map hπ.aemeasurable hw.1.aestronglyMeasurable]; rfl
  rw [boltzmannGibbs_of_pos (measureEval_pos_of_pos (by simp) hwπ (fun ω ↦ hw_pos (π ω))),
    boltzmannGibbs_of_pos (measureEval_pos_of_pos (by simp) hw hw_pos), heval_eq]
  ext A hA
  rw [Measure.map_apply hπ hA, smul_apply, withDensity_apply _ (hπ hA),
    smul_apply, withDensity_apply _ hA, setLIntegral_map hA hw.1.ennreal_ofReal hπ]; rfl

/-- Initial path-prefix distribution on `Fin 1 → E` lifting `pT` via `x ↦ (fun _ ↦ x)`. -/
@[expose]
def reversePathInitLaw {E : Type*} [MeasurableSpace E] (pT : Measure E) : Measure (Fin 1 → E) :=
  pT.map (fun x _ ↦ x)
/-- Defining formula for `reversePathInitLaw`. -/
theorem reversePathInitLaw_def {E : Type*} [MeasurableSpace E] (pT : Measure E) :
    reversePathInitLaw pT = pT.map (fun x _ ↦ x) := rfl

/-- `reversePathInitLaw pT` is a probability measure whenever `pT` is a probability measure. -/
instance isProbabilityMeasure_reversePathInitLaw {E : Type*} [MeasurableSpace E]
    (pT : Measure E) [IsProbabilityMeasure pT] :
    IsProbabilityMeasure (reversePathInitLaw pT) := by
  rw [reversePathInitLaw_def]
  have hm : Measurable (fun (x : E) (_ : Fin 1) ↦ x) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

section PathKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Path-prefix Markov transition kernel extending `xs : Fin (t + 1) → E` by sampling
$x_{T-(t+1)} \sim p_\theta(\cdot \mid x_{T-t})$ and appending it via `Fin.snoc`. -/
@[expose]
def reversePathTransitionKernel (s : E → ℕ → E) (σ : ℕ → ℝ) (T t : ℕ) :
    Kernel (Fin (t + 1) → E) (Fin (t + 2) → E) :=
  (Kernel.id ×ₖ ((ddpmReverseKernel s σ (T - t)).comap
      (fun xs : Fin (t + 1) → E ↦ xs (Fin.last t)) (measurable_pi_apply _))).map
    (fun p : (Fin (t + 1) → E) × E ↦ Fin.snoc p.1 p.2)
omit [BorelSpace E] in
/-- Defining formula for `reversePathTransitionKernel`. -/
theorem reversePathTransitionKernel_def (s : E → ℕ → E) (σ : ℕ → ℝ) (T t : ℕ) :
    reversePathTransitionKernel (E := E) s σ T t =
      (Kernel.id ×ₖ ((ddpmReverseKernel s σ (T - t)).comap
          (fun xs : Fin (t + 1) → E ↦ xs (Fin.last t)) (measurable_pi_apply _))).map
        (fun p : (Fin (t + 1) → E) × E ↦ Fin.snoc p.1 p.2) := rfl

/-- Every `reversePathTransitionKernel` is a Markov kernel. -/
instance isMarkovKernel_reversePathTransitionKernel (s : E → ℕ → E) (σ : ℕ → ℝ) (T t : ℕ) :
    IsMarkovKernel (reversePathTransitionKernel (E := E) s σ T t) := by
  rw [reversePathTransitionKernel_def]; exact Kernel.IsMarkovKernel.map _ measurable_finSnoc

/-- Pointwise evaluation of `reversePathTransitionKernel` on a path prefix `xs`. -/
@[simp]
theorem reversePathTransitionKernel_apply (s : E → ℕ → E) (σ : ℕ → ℝ) (T t : ℕ)
    (xs : Fin (t + 1) → E) :
    reversePathTransitionKernel s σ T t xs =
      (ddpmReverseKernel s σ (T - t) (xs (Fin.last t))).map (Fin.snoc xs) := by
  rw [reversePathTransitionKernel_def, Kernel.map_apply _ measurable_finSnoc, Kernel.prod_apply,
    Kernel.id_apply, Kernel.comap_apply, dirac_prod_eq_map_prodMk',
    Measure.map_map measurable_finSnoc measurable_prodMk_left]; rfl

private lemma isRegularFeynmanKac_reversePath (pT : Measure E) [IsProbabilityMeasure pT]
    (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ) {G : ∀ t, (Fin (t + 1) → E) → ℝ}
    (hG_bm : ∀ t, MeasureTheory.IsBoundedMeasurable (G t)) (hG_pos : ∀ t xs, 0 < G t xs) :
    IsRegularFeynmanKac (reversePathInitLaw pT) (reversePathTransitionKernel (E := E) s σ T) G :=
  have := isProbabilityMeasure_reversePathInitLaw pT
  ⟨inferInstance, fun _ ↦ inferInstance, hG_bm, hG_pos⟩

/-- Unconditional path-prefix law of the reverse DDPM Markov chain on `Fin (t + 1) → E`. -/
@[expose]
def reversePathUncondLaw (pT : Measure E) (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ) :
    ∀ t, Measure (Fin (t + 1) → E)
  | 0 => reversePathInitLaw pT
  | t + 1 => reversePathTransitionKernel s σ T t ∘ₘ reversePathUncondLaw pT s σ T t
omit [BorelSpace E] in
/-- At forward step `0`, `reversePathUncondLaw` equals `reversePathInitLaw pT`. -/
@[simp]
theorem reversePathUncondLaw_zero (pT : Measure E) (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ) :
    reversePathUncondLaw pT s σ T 0 = reversePathInitLaw pT := rfl
omit [BorelSpace E] in
/-- Step recursion for `reversePathUncondLaw`. -/
@[simp]
theorem reversePathUncondLaw_succ (pT : Measure E) (s : E → ℕ → E) (σ : ℕ → ℝ) (T t : ℕ) :
    reversePathUncondLaw pT s σ T (t + 1) =
      reversePathTransitionKernel s σ T t ∘ₘ reversePathUncondLaw pT s σ T t := rfl

/-- `reversePathUncondLaw` is a probability measure at every step whenever `pT` is. -/
instance isProbabilityMeasure_reversePathUncondLaw (pT : Measure E) [IsProbabilityMeasure pT]
    (s : E → ℕ → E) (σ : ℕ → ℝ) (T t : ℕ) :
    IsProbabilityMeasure (reversePathUncondLaw pT s σ T t) := by
  have := isProbabilityMeasure_reversePathInitLaw pT
  induction t with
  | zero => rw [reversePathUncondLaw_zero]; infer_instance
  | succ t _ => rw [reversePathUncondLaw_succ]; infer_instance

private lemma reversePathUncondLaw_map_last_eq (pT : Measure E) (s : E → ℕ → E) (σ : ℕ → ℝ)
    {T t : ℕ} (ht : t ≤ T) :
    (reversePathUncondLaw pT s σ T t).map (fun xs ↦ xs (Fin.last t)) =
      (ddpmReverseTrajLaw pT s σ T).map (fun x ↦ x ⟨t, Set.mem_Iic.2 ht⟩) := by
  induction t with
  | zero =>
      have hm : Measurable (fun (x : E) (_ : Fin 1) ↦ x) :=
        measurable_pi_iff.mpr fun _ ↦ measurable_id
      rw [reversePathUncondLaw_zero, reversePathInitLaw_def, ddpmReverseTrajLaw_map_zero,
        Measure.map_map (measurable_pi_apply (Fin.last 0)) hm]
      exact Measure.map_id
  | succ t ih =>
      rw [ddpmReverseTrajLaw_map_eval_succ pT s σ ht, ← ih (Nat.le_of_succ_le ht),
        reversePathUncondLaw_succ]
      ext A hA
      rw [Measure.map_apply (measurable_pi_apply _) hA,
        Measure.bind_apply ((measurable_pi_apply _) hA) (Kernel.aemeasurable _),
        Measure.bind_apply hA (Kernel.aemeasurable _),
        lintegral_map (Kernel.measurable_coe _ hA) (measurable_pi_apply _)]
      refine lintegral_congr fun xs ↦ ?_
      have hsnoc : Measurable (Fin.snoc (α := fun _ ↦ E) xs) :=
        measurable_finSnoc.comp (measurable_const.prodMk measurable_id)
      rw [reversePathTransitionKernel_apply, Measure.map_apply hsnoc ((measurable_pi_apply _) hA)]
      congr 1; ext y; simp

/-- Pushing `reversePathUncondLaw pT s σ T T` forward to `Fin.last T` recovers
`ddpmMarginalLikelihood pT s σ T`. -/
theorem reversePathUncondLaw_map_last_eq_ddpmMarginalLikelihood (pT : Measure E)
    (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ) :
    (reversePathUncondLaw pT s σ T T).map (fun xs ↦ xs (Fin.last T)) =
      ddpmMarginalLikelihood pT s σ T :=
  reversePathUncondLaw_map_last_eq pT s σ le_rfl

private lemma feynmanKacUnnormFlow_reversePath_eq (pT : Measure E)
    (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ) (G : ∀ t, (Fin (t + 1) → E) → ℝ)
    (hG_meas : ∀ t, Measurable (G t)) (hG_pos : ∀ t xs, 0 < G t xs) (t : ℕ) :
    ProbabilityTheory.feynmanKacUnnormFlow (reversePathInitLaw pT)
        (reversePathTransitionKernel s σ T) G t =
      (reversePathUncondLaw pT s σ T t).withDensity fun xs ↦
        ENNReal.ofReal (prefixProd G t xs) := by
  induction t with
  | zero => simp [feynmanKacUnnormFlow_zero, reversePathUncondLaw_zero, prefixProd_zero]
  | succ t ih =>
      have hw0 : Measurable fun xs ↦ ENNReal.ofReal (prefixProd G t xs) :=
        (measurable_prefixProd hG_meas t).ennreal_ofReal
      rw [feynmanKacUnnormFlow_succ, ih, ← withDensity_mul _ hw0 (hG_meas t).ennreal_ofReal,
        show ((fun xs ↦ ENNReal.ofReal (prefixProd G t xs)) * fun x ↦ ENNReal.ofReal (G t x)) =
          fun xs ↦ ENNReal.ofReal (prefixProd G t xs * G t xs) from
          funext fun xs ↦ (ENNReal.ofReal_mul (prefixProd_pos hG_pos t xs).le).symm]
      let K := reversePathTransitionKernel (E := E) s σ T t
      have hw_meas : Measurable fun xs ↦ ENNReal.ofReal (prefixProd G t xs * G t xs) :=
        ((measurable_prefixProd hG_meas t).mul (hG_meas t)).ennreal_ofReal
      have hw1_meas : Measurable fun ys ↦ ENNReal.ofReal (prefixProd G (t + 1) ys) :=
        (measurable_prefixProd hG_meas (t + 1)).ennreal_ofReal
      ext A hA
      rw [Measure.bind_apply hA (Kernel.aemeasurable _),
        lintegral_withDensity_eq_lintegral_mul _ hw_meas (K.measurable_coe hA),
        reversePathUncondLaw_succ, withDensity_apply _ hA,
        ← lintegral_indicator hA (fun ys ↦ ENNReal.ofReal (prefixProd G (t + 1) ys)),
        Measure.lintegral_bind (Kernel.aemeasurable _) (hw1_meas.indicator hA).aemeasurable]
      refine lintegral_congr fun xs ↦ ?_
      have hsnoc : Measurable (Fin.snoc (α := fun _ ↦ E) xs) :=
        measurable_finSnoc.comp (measurable_const.prodMk measurable_id)
      have hK_eval : K xs A = ∫⁻ y, (Fin.snoc xs ⁻¹' A).indicator 1 y
          ∂(ddpmReverseKernel s σ (T - t) (xs (Fin.last t))) := by
        dsimp only [K]; rw [reversePathTransitionKernel_apply, Measure.map_apply hsnoc hA,
          ← lintegral_indicator_one (hsnoc hA)]
      have hK_rhs :
          ∫⁻ ys, A.indicator (fun ys ↦ ENNReal.ofReal (prefixProd G (t + 1) ys)) ys ∂(K xs) =
            ∫⁻ y, ENNReal.ofReal (prefixProd G (t + 1) (Fin.snoc xs y)) *
              (Fin.snoc xs ⁻¹' A).indicator 1 y
              ∂(ddpmReverseKernel s σ (T - t) (xs (Fin.last t))) := by
        dsimp only [K]
        rw [reversePathTransitionKernel_apply, lintegral_map (hw1_meas.indicator hA) hsnoc]
        refine lintegral_congr fun y ↦ ?_; by_cases hy : Fin.snoc xs y ∈ A <;> simp [hy]
      rw [Pi.mul_apply, hK_eval, hK_rhs]; simp_rw [prefixProd_succ_snoc]
      exact (lintegral_const_mul _ (Measurable.indicator measurable_const (hsnoc hA))).symm

/-- Terminal marginal identity for the path-prefix Feynman--Kac flow: under the potential product
condition $\prod_{t=T}^0 G_t(\vec{x}_{T:t}, \mathbf{c}) = \exp(\lambda r(\vec{x}_0, \mathbf{c}))$,
pushing the Boltzmann--Gibbs-updated Feynman--Kac flow at step `T` forward to `xs (Fin.last T)`
recovers `rewardTiltedTarget (ddpmMarginalLikelihood pT s σ T) r lam prompt`. -/
theorem feynmanKacFlow_reversePath_map_last_eq_rewardTiltedTarget (pT : Measure E)
    [IsProbabilityMeasure pT] (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ)
    (G : ∀ t, (Fin (t + 1) → E) → ℝ) (hG_bm : ∀ t, MeasureTheory.IsBoundedMeasurable (G t))
    (hG_pos : ∀ t xs, 0 < G t xs) {c : Type*} (r : E → c → ℝ) (lam : ℝ) (prompt : c)
    (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt))
    (hG_prod : ∀ xs : Fin (T + 1) → E,
      ∏ t : Fin (T + 1), G t.val (fun j : Fin (t.val + 1) ↦ xs ⟨j.val, by omega⟩) =
        Real.exp (lam * r (xs (Fin.last T)) prompt)) :
    (ProbabilityTheory.boltzmannGibbs (G T)
        (ProbabilityTheory.feynmanKacFlow (reversePathInitLaw pT)
          (reversePathTransitionKernel s σ T) G T)).map (fun xs ↦ xs (Fin.last T)) =
      rewardTiltedTarget (ddpmMarginalLikelihood pT s σ T) r lam prompt := by
  rcases feynmanKacFlow_eq_inv_smul_unnorm
      (isRegularFeynmanKac_reversePath pT s σ T hG_bm hG_pos) T with ⟨Z, hZ₀, hZt, hfl⟩
  rw [hfl, boltzmannGibbs_smul_of_pos (ENNReal.inv_ne_zero.mpr hZt) (ENNReal.inv_ne_top.mpr hZ₀),
    feynmanKacUnnormFlow_reversePath_eq pT s σ T G (fun t ↦ (hG_bm t).1) hG_pos T]
  let P := reversePathUncondLaw pT s σ T T; let W := prefixProd G T
  have hW_meas : Measurable W := measurable_prefixProd (fun t ↦ (hG_bm t).1) T
  have hW_pos : ∀ xs, 0 < W xs := prefixProd_pos hG_pos T
  have hfn_eq : (fun xs ↦ W xs * G T xs) =
      (fun x ↦ Real.exp (lam * r x prompt)) ∘ (fun xs : Fin (T + 1) → E ↦ xs (Fin.last T)) :=
    funext fun xs ↦ (prefixProd_T_mul_last G T xs).trans (hG_prod xs)
  have hbg_eq :
      ProbabilityTheory.boltzmannGibbs (G T) (P.withDensity fun xs ↦ ENNReal.ofReal (W xs)) =
        ProbabilityTheory.boltzmannGibbs (fun xs ↦ W xs * G T xs) P := by
    have hWG_bm : MeasureTheory.IsBoundedMeasurable (fun xs ↦ W xs * G T xs) := by
      rw [hfn_eq]; have hbm := isBoundedMeasurable_exp_reward lam prompt hr
      exact ⟨hbm.1.comp (measurable_pi_apply _), hbm.2.imp fun M hM xs ↦ hM (xs (Fin.last T))⟩
    have heval_WG : 0 < measureEval P (fun xs ↦ W xs * G T xs) :=
      measureEval_pos_of_pos (by simp) hWG_bm (fun xs ↦ mul_pos (hW_pos xs) (hG_pos T xs))
    have heval_GT : measureEval (P.withDensity fun xs ↦ ENNReal.ofReal (W xs)) (G T) =
        measureEval P (fun xs ↦ W xs * G T xs) := by
      rw [measureEval_apply, measureEval_apply,
        integral_withDensity_eq_integral_toReal_smul hW_meas.ennreal_ofReal
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun xs ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (hW_pos xs).le, smul_eq_mul])
    rw [boltzmannGibbs_of_pos (heval_GT.symm ▸ heval_WG), boltzmannGibbs_of_pos heval_WG, heval_GT,
      ← withDensity_mul _ hW_meas.ennreal_ofReal (hG_bm T).1.ennreal_ofReal]
    congr 2; ext xs; exact (ENNReal.ofReal_mul (hW_pos xs).le).symm
  rw [hbg_eq, hfn_eq, boltzmannGibbs_map_comp (isBoundedMeasurable_exp_reward lam prompt hr)
    (fun _ ↦ Real.exp_pos _) (measurable_pi_apply _),
    reversePathUncondLaw_map_last_eq_ddpmMarginalLikelihood, rewardTiltedTarget_def]

end PathKernel

end ReversePathFeynmanKac

section DiffAndMaxPathPotentials

private def padPathPrefix {E : Type*} (T t : ℕ) (xs : Fin (t + 1) → E) : Fin (T + 1) → E :=
  fun j ↦ if hj : j.val ≤ t then xs ⟨j.val, Nat.lt_succ_of_le hj⟩ else xs (Fin.last t)

private lemma measurable_padPathPrefix {E : Type*} [MeasurableSpace E] (T t : ℕ) :
    Measurable (padPathPrefix (E := E) T t) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  dsimp only [padPathPrefix]; split_ifs with hj
  · exact measurable_pi_apply (⟨j.val, Nat.lt_succ_of_le hj⟩ : Fin (t + 1))
  · exact measurable_pi_apply (Fin.last t)

private lemma exists_nonneg_reward_bound {E c : Type*} [MeasurableSpace E] {r : E → c → ℝ}
    {prompt : c} (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt)) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ y, |r y prompt| ≤ M₀ :=
  ⟨max hr.2.choose 0, le_max_right _ 0, fun y ↦ (hr.2.choose_spec y).trans (le_max_left _ 0)⟩

private lemma isBoundedMeasurable_paddedPotential {E : Type*} [MeasurableSpace E] (T : ℕ)
    (step : Fin (T + 1) → (Fin (T + 1) → E) → ℝ) (hmeas : ∀ s, Measurable (step s))
    {B : ℝ} (hB1 : 1 ≤ B) (hbound : ∀ s y, |step s y| ≤ B) (t : ℕ) :
    MeasureTheory.IsBoundedMeasurable (fun xs : Fin (t + 1) → E ↦
      if ht : t < T + 1 then step ⟨t, ht⟩ (padPathPrefix T t xs) else 1) := by
  refine ⟨?_, B, fun xs ↦ ?_⟩
  · by_cases ht : t < T + 1
    · rw [show (fun xs : Fin (t + 1) → E ↦
          if h : t < T + 1 then step ⟨t, h⟩ (padPathPrefix T t xs) else 1) =
          step ⟨t, ht⟩ ∘ padPathPrefix T t from funext fun xs ↦ dite_eq_left ht]
      exact (hmeas ⟨t, ht⟩).comp (measurable_padPathPrefix T t)
    · rw [show (fun _ : Fin (t + 1) → E ↦
          if h : t < T + 1 then step ⟨t, h⟩ (padPathPrefix T t _) else 1) =
          fun _ ↦ 1 from funext fun xs ↦ dite_eq_right ht]
      exact measurable_const
  · split_ifs with ht
    · exact hbound ⟨t, ht⟩ _
    · simpa using hB1

private lemma measurable_finset_sup' {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun x ↦ s.sup' hs (fun i ↦ f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · simpa using hf a (Finset.mem_singleton_self a)
      · rw [show (fun x ↦ (insert a s).sup' (Finset.insert_nonempty a s) (fun i ↦ f i x)) =
            fun x ↦ max (f a x) (s.sup' hs' (fun i ↦ f i x)) from
          funext fun x ↦ Finset.sup'_insert hs' _]
        exact (hf a (Finset.mem_insert_self a s)).max
          (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_diffPotentialStep {E c : Type*} [MeasurableSpace E] {r : E → c → ℝ}
    (lam : ℝ) (T : ℕ) (s : Fin (T + 1)) (prompt : c) (hr : Measurable (fun x ↦ r x prompt)) :
    Measurable fun x : Fin (T + 1) → E ↦ diffPotentialStep r lam T s x prompt := by
  refine Fin.cases measurable_const (fun k ↦ ?_) s
  simp only [diffPotentialStep_succ]
  exact Real.measurable_exp.comp (((hr.comp (measurable_pi_apply k.succ)).const_mul _).sub
    ((hr.comp (measurable_pi_apply k.castSucc)).const_mul _))

private def timeMaxRawStep {E : Type*} (R : ℕ → E → ℝ) (lam : ℝ) (T : ℕ) (s : Fin (T + 1))
    (x : Fin (T + 1) → E) : ℝ :=
  if h0 : s = 0 then 1
  else Real.exp (lam * (Finset.Icc 1 s.val).sup'
    (Finset.nonempty_Icc.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne h0)))
    (fun j ↦ if hj : j < T + 1 then R (T - j) (x ⟨j, hj⟩) else 0))

private lemma measurable_timeMaxRawStep {E : Type*} [MeasurableSpace E] {R : ℕ → E → ℝ}
    (lam : ℝ) (T : ℕ) (s : Fin (T + 1)) (hR : ∀ t ≤ T, Measurable (R t)) :
    Measurable fun x : Fin (T + 1) → E ↦ timeMaxRawStep R lam T s x := by
  dsimp only [timeMaxRawStep]; by_cases h0 : s = 0
  · subst h0; simp
  · simp only [dite_eq_right h0]
    refine Real.measurable_exp.comp ((measurable_finset_sup' _ _ _ fun j _ ↦ ?_).const_mul lam)
    by_cases hj : j < T + 1
    · simp only [dite_eq_left hj]
      exact (hR _ (Nat.sub_le T j)).comp (measurable_pi_apply (⟨j, hj⟩ : Fin (T + 1)))
    · simp only [dite_eq_right hj]; exact measurable_const

private lemma measurable_maxPotentialStep {E c : Type*} [MeasurableSpace E] {r : E → c → ℝ}
    (lam : ℝ) (T : ℕ) (s : Fin (T + 1)) (prompt : c) (hr : Measurable (fun x ↦ r x prompt)) :
    Measurable fun x : Fin (T + 1) → E ↦ maxPotentialStep r lam T s x prompt := by
  let R : ℕ → E → ℝ := fun _ y ↦ r y prompt
  have hR : ∀ t ≤ T, Measurable (R t) := fun _ _ ↦ hr
  by_cases h0 : s = 0
  · subst h0; simp [maxPotentialStep_zero]
  · by_cases hlast : s = Fin.last T
    · subst hlast
      have hT : 0 < T := Nat.pos_of_ne_zero fun hT0 ↦ h0 (Fin.ext (by simp [hT0]))
      rw [show (fun x : Fin (T + 1) → E ↦ maxPotentialStep r lam T (Fin.last T) x prompt) =
          fun x ↦ Real.exp (lam * r (x (Fin.last T)) prompt) /
            ∏ u ∈ Finset.univ.erase (Fin.last T), timeMaxRawStep R lam T u x from
          funext fun x ↦ by
            rw [maxPotentialStep_last r lam hT x prompt]; congr 1
            refine Finset.prod_congr rfl fun u hu ↦ ?_
            dsimp only [timeMaxRawStep]; by_cases hu0 : u = 0
            · subst hu0; simp
            · rw [dite_eq_right hu0, maxPotentialStep_of_pos_of_ne_last r lam T
                (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hu0)) (Finset.ne_of_mem_erase hu)]]
      exact (Real.measurable_exp.comp
        ((hr.comp (measurable_pi_apply (Fin.last T))).const_mul lam)).div
        (Finset.measurable_prod _ fun u _ ↦ measurable_timeMaxRawStep lam T u hR)
    · rw [show (fun x : Fin (T + 1) → E ↦ maxPotentialStep r lam T s x prompt) =
          fun x ↦ timeMaxRawStep R lam T s x from funext fun x ↦ by
            dsimp only [timeMaxRawStep]
            rw [maxPotentialStep_of_pos_of_ne_last r lam T
              (Nat.pos_of_ne_zero (Fin.val_ne_of_ne h0)) hlast, dite_eq_right h0]]
      exact measurable_timeMaxRawStep lam T s hR

/-- Path-prefix lifting of the Difference (Diff) potential to prefixes `xs : Fin (t + 1) → E`,
padding prefixes of length `t + 1 ≤ T + 1` with their terminal state and defaulting to `1` for
`t > T`. -/
@[expose]
def diffPathPotential {E c : Type*} (r : E → c → ℝ) (lam : ℝ) (T : ℕ) (prompt : c)
    (t : ℕ) (xs : Fin (t + 1) → E) : ℝ :=
  if ht : t < T + 1 then diffPotentialStep r lam T ⟨t, ht⟩
    (fun j : Fin (T + 1) ↦
      if hj : j.val ≤ t then xs ⟨j.val, Nat.lt_succ_of_le hj⟩ else xs (Fin.last t)) prompt
  else 1
/-- Defining formula for `diffPathPotential`. -/
theorem diffPathPotential_def {E c : Type*} (r : E → c → ℝ) (lam : ℝ) (T : ℕ) (prompt : c)
    (t : ℕ) (xs : Fin (t + 1) → E) :
    diffPathPotential r lam T prompt t xs =
      if ht : t < T + 1 then diffPotentialStep r lam T ⟨t, ht⟩
        (fun j : Fin (T + 1) ↦
          if hj : j.val ≤ t then xs ⟨j.val, Nat.lt_succ_of_le hj⟩ else xs (Fin.last t)) prompt
      else 1 := rfl

/-- Strict positivity of `diffPathPotential` at every prefix length `t`. -/
theorem diffPathPotential_pos {E c : Type*} (r : E → c → ℝ) (lam : ℝ) (T : ℕ) (prompt : c)
    (t : ℕ) (xs : Fin (t + 1) → E) : 0 < diffPathPotential r lam T prompt t xs := by
  dsimp only [diffPathPotential]; split_ifs with ht
  · exact diffPotentialStep_pos r lam T ⟨t, ht⟩ _ prompt
  · exact zero_lt_one

/-- Bounded measurability of `diffPathPotential` at every prefix length `t`. -/
theorem isBoundedMeasurable_diffPathPotential {E c : Type*} [MeasurableSpace E] {r : E → c → ℝ}
    (lam : ℝ) (T : ℕ) (prompt : c) (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt))
    (t : ℕ) : MeasureTheory.IsBoundedMeasurable (diffPathPotential r lam T prompt t) := by
  rcases exists_nonneg_reward_bound hr with ⟨M₀, hM₀0, hM₀⟩
  exact isBoundedMeasurable_paddedPotential T (fun s y ↦ diffPotentialStep r lam T s y prompt)
    (fun s ↦ measurable_diffPotentialStep lam T s prompt hr.1) (Real.one_le_exp (by positivity))
    (fun s y ↦ (abs_of_pos (diffPotentialStep_pos r lam T s y prompt)).symm ▸
      diffPotentialStep_le_exp hM₀0 hM₀ lam T s y) t

/-- Feynman--Kac regularity of the path-prefix reverse diffusion model with `diffPathPotential`. -/
theorem isRegularFeynmanKac_diffPathPotential {E c : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (pT : Measure E) [IsProbabilityMeasure pT] (s : E → ℕ → E) (σ : ℕ → ℝ) {r : E → c → ℝ}
    (lam : ℝ) (T : ℕ) (prompt : c) (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt)) :
    IsRegularFeynmanKac (reversePathInitLaw pT) (reversePathTransitionKernel s σ T)
      (diffPathPotential r lam T prompt) :=
  isRegularFeynmanKac_reversePath pT s σ T
    (isBoundedMeasurable_diffPathPotential lam T prompt hr) (diffPathPotential_pos r lam T prompt)

/-- Product identity for `diffPathPotential`: for `0 < T`,
$\prod_{t=0}^T G^{\mathrm{Diff}}_t(\vec{x}_{T:T-t}, \mathbf{c}) =
\exp(\lambda r(\vec{x}_0, \mathbf{c}))$. -/
theorem prod_diffPathPotential_eq_exp {E c : Type*} (r : E → c → ℝ) (lam : ℝ) {T : ℕ}
    (hT : 0 < T) (prompt : c) (xs : Fin (T + 1) → E) :
    ∏ t : Fin (T + 1), diffPathPotential r lam T prompt t.val
        (fun j : Fin (t.val + 1) ↦ xs ⟨j.val, by omega⟩) =
      Real.exp (lam * r (xs (Fin.last T)) prompt) := by
  have hfactor : ∀ t : Fin (T + 1),
      diffPathPotential r lam T prompt t.val (fun j : Fin (t.val + 1) ↦ xs ⟨j.val, by omega⟩) =
        diffPotentialStep r lam T t xs prompt := fun t ↦ by
    dsimp only [diffPathPotential]; rw [dite_eq_left t.isLt]
    refine Fin.cases rfl (fun k ↦ ?_) t
    have hk : (⟨(k.succ : Fin (T + 1)).val, k.succ.isLt⟩ : Fin (T + 1)) = k.succ := Fin.ext rfl
    rw [hk, diffPotentialStep_succ, diffPotentialStep_succ]
    simp only [dite_true, Nat.le_refl, Fin.val_succ, Fin.val_castSucc, Nat.le_succ]; congr 2
  simp_rw [hfactor]; exact prod_diffPotentialStep_eq_exp r lam hT xs prompt

/-- Path-prefix lifting of the Maximum (Max) potential to prefixes `xs : Fin (t + 1) → E`,
padding prefixes of length `t + 1 ≤ T + 1` with their terminal state and defaulting to `1` for
`t > T`. -/
@[expose]
def maxPathPotential {E c : Type*} (r : E → c → ℝ) (lam : ℝ) (T : ℕ) (prompt : c)
    (t : ℕ) (xs : Fin (t + 1) → E) : ℝ :=
  if ht : t < T + 1 then maxPotentialStep r lam T ⟨t, ht⟩
    (fun j : Fin (T + 1) ↦
      if hj : j.val ≤ t then xs ⟨j.val, Nat.lt_succ_of_le hj⟩ else xs (Fin.last t)) prompt
  else 1
/-- Defining formula for `maxPathPotential`. -/
theorem maxPathPotential_def {E c : Type*} (r : E → c → ℝ) (lam : ℝ) (T : ℕ) (prompt : c)
    (t : ℕ) (xs : Fin (t + 1) → E) :
    maxPathPotential r lam T prompt t xs =
      if ht : t < T + 1 then maxPotentialStep r lam T ⟨t, ht⟩
        (fun j : Fin (T + 1) ↦
          if hj : j.val ≤ t then xs ⟨j.val, Nat.lt_succ_of_le hj⟩ else xs (Fin.last t)) prompt
      else 1 := rfl

/-- Strict positivity of `maxPathPotential` at every prefix length `t`. -/
theorem maxPathPotential_pos {E c : Type*} (r : E → c → ℝ) (lam : ℝ) (T : ℕ) (prompt : c)
    (t : ℕ) (xs : Fin (t + 1) → E) : 0 < maxPathPotential r lam T prompt t xs := by
  dsimp only [maxPathPotential]; split_ifs with ht
  · exact maxPotentialStep_pos r lam T ⟨t, ht⟩ _ prompt
  · exact zero_lt_one

/-- Bounded measurability of `maxPathPotential` at every prefix length `t`. -/
theorem isBoundedMeasurable_maxPathPotential {E c : Type*} [MeasurableSpace E] {r : E → c → ℝ}
    (lam : ℝ) (T : ℕ) (prompt : c) (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt))
    (t : ℕ) : MeasureTheory.IsBoundedMeasurable (maxPathPotential r lam T prompt t) := by
  rcases exists_nonneg_reward_bound hr with ⟨M₀, hM₀0, hM₀⟩
  exact isBoundedMeasurable_paddedPotential T (fun s y ↦ maxPotentialStep r lam T s y prompt)
    (fun s ↦ measurable_maxPotentialStep lam T s prompt hr.1) (Real.one_le_exp (by positivity))
    (fun s y ↦ (abs_of_pos (maxPotentialStep_pos r lam T s y prompt)).symm ▸
      maxPotentialStep_le_exp hM₀0 hM₀ lam T s y) t

/-- Feynman--Kac regularity of the path-prefix reverse diffusion model with `maxPathPotential`. -/
theorem isRegularFeynmanKac_maxPathPotential {E c : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (pT : Measure E) [IsProbabilityMeasure pT] (s : E → ℕ → E) (σ : ℕ → ℝ) {r : E → c → ℝ}
    (lam : ℝ) (T : ℕ) (prompt : c) (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt)) :
    IsRegularFeynmanKac (reversePathInitLaw pT) (reversePathTransitionKernel s σ T)
      (maxPathPotential r lam T prompt) :=
  isRegularFeynmanKac_reversePath pT s σ T
    (isBoundedMeasurable_maxPathPotential lam T prompt hr) (maxPathPotential_pos r lam T prompt)

/-- Product identity for `maxPathPotential`: for `0 < T`,
$\prod_{t=0}^T G^{\mathrm{Max}}_t(\vec{x}_{T:T-t}, \mathbf{c}) =
\exp(\lambda r(\vec{x}_0, \mathbf{c}))$. -/
theorem prod_maxPathPotential_eq_exp {E c : Type*} (r : E → c → ℝ) (lam : ℝ) {T : ℕ}
    (hT : 0 < T) (prompt : c) (xs : Fin (T + 1) → E) :
    ∏ t : Fin (T + 1), maxPathPotential r lam T prompt t.val
        (fun j : Fin (t.val + 1) ↦ xs ⟨j.val, by omega⟩) =
      Real.exp (lam * r (xs (Fin.last T)) prompt) := by
  have hfactor : ∀ t : Fin (T + 1),
      maxPathPotential r lam T prompt t.val (fun j : Fin (t.val + 1) ↦ xs ⟨j.val, by omega⟩) =
        maxPotentialStep r lam T t xs prompt := fun t ↦ by
    dsimp only [maxPathPotential]; rw [dite_eq_left t.isLt]
    by_cases h0 : t = 0
    · subst h0; simp [maxPotentialStep_zero]
    · by_cases hlast : t = Fin.last T
      · subst hlast
        rw [show (fun j : Fin (T + 1) ↦
            if hj : j.val ≤ (Fin.last T).val then
              (fun j' : Fin ((Fin.last T).val + 1) ↦ xs ⟨j'.val, by omega⟩)
                ⟨j.val, Nat.lt_succ_of_le hj⟩
            else (fun j' : Fin ((Fin.last T).val + 1) ↦ xs ⟨j'.val, by omega⟩)
              (Fin.last (Fin.last T).val)) = xs from funext fun j ↦ by
          simp [Nat.lt_succ_iff.mp j.isLt]]
      · have hs0 : 0 < t.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne h0)
        rw [maxPotentialStep_of_pos_of_ne_last r lam T hs0 hlast,
          maxPotentialStep_of_pos_of_ne_last r lam T hs0 hlast]; congr 2
        refine Finset.sup'_congr (α := ℝ) _ rfl fun j hj ↦ ?_
        by_cases hjlt : j < T + 1
        · simp [hjlt, (Finset.mem_Icc.mp hj).2]
        · simp [hjlt]
  simp_rw [hfactor]; exact prod_maxPotentialStep_eq_exp r lam hT xs prompt

end DiffAndMaxPathPotentials

section TweedieDiffAndMaxPathPotentials

private lemma measurable_fsmcTweedieReward {E c : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {r : E → c → ℝ} (score : E → ℕ → E) (β : ℕ → ℝ) (t : ℕ) (prompt : c)
    (hr : Measurable (fun x ↦ r x prompt)) (hscore : Measurable (fun x ↦ score x t)) :
    Measurable (fun x ↦ fsmcTweedieReward r score β t x prompt) :=
  hr.comp <| (measurable_id.add (hscore.const_smul (1 - alphaBar β t))).const_smul _

private lemma measurable_tweedieDiffPotentialStep {E c : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {r : E → c → ℝ} (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ) (T : ℕ) (s : Fin (T + 1))
    (prompt : c) (hr : Measurable (fun x ↦ r x prompt))
    (hscore : ∀ t ≤ T, Measurable (fun x ↦ score x t)) :
    Measurable fun x : Fin (T + 1) → E ↦ tweedieDiffPotentialStep r score β lam T s x prompt := by
  refine Fin.cases measurable_const (fun k ↦ ?_) s
  simp only [tweedieDiffPotentialStep_succ]
  have hr1 := measurable_fsmcTweedieReward score β (T - (k.val + 1)) prompt hr
    (hscore _ (Nat.sub_le T (k.val + 1)))
  have hr0 := measurable_fsmcTweedieReward score β (T - k.val) prompt hr
    (hscore _ (Nat.sub_le T k.val))
  exact Real.measurable_exp.comp (((hr1.comp (measurable_pi_apply k.succ)).const_mul _).sub
    ((hr0.comp (measurable_pi_apply k.castSucc)).const_mul _))

private lemma measurable_tweedieMaxPotentialStep {E c : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {r : E → c → ℝ} (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ) (T : ℕ) (s : Fin (T + 1))
    (prompt : c) (hr : Measurable (fun x ↦ r x prompt))
    (hscore : ∀ t ≤ T, Measurable (fun x ↦ score x t)) :
    Measurable fun x : Fin (T + 1) → E ↦ tweedieMaxPotentialStep r score β lam T s x prompt := by
  let R : ℕ → E → ℝ := fun t y ↦ fsmcTweedieReward r score β t y prompt
  have hR : ∀ t ≤ T, Measurable (R t) := fun t ht ↦
    measurable_fsmcTweedieReward score β t prompt hr (hscore t ht)
  by_cases h0 : s = 0
  · subst h0; simp [tweedieMaxPotentialStep_zero]
  · by_cases hlast : s = Fin.last T
    · subst hlast
      have hT : 0 < T := Nat.pos_of_ne_zero fun hT0 ↦ h0 (Fin.ext (by simp [hT0]))
      rw [show (fun x : Fin (T + 1) → E ↦
            tweedieMaxPotentialStep r score β lam T (Fin.last T) x prompt) =
          fun x ↦ Real.exp (lam * r (x (Fin.last T)) prompt) /
            ∏ u ∈ Finset.univ.erase (Fin.last T), timeMaxRawStep R lam T u x from
          funext fun x ↦ by
            rw [tweedieMaxPotentialStep_last r score β lam hT x prompt]; congr 1
            refine Finset.prod_congr rfl fun u hu ↦ ?_
            dsimp only [timeMaxRawStep]; by_cases hu0 : u = 0
            · subst hu0; simp
            · rw [dite_eq_right hu0, tweedieMaxPotentialStep_of_pos_of_ne_last r score β lam T
                (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hu0)) (Finset.ne_of_mem_erase hu)]]
      exact (Real.measurable_exp.comp
        ((hr.comp (measurable_pi_apply (Fin.last T))).const_mul lam)).div
        (Finset.measurable_prod _ fun u _ ↦ measurable_timeMaxRawStep lam T u hR)
    · rw [show (fun x : Fin (T + 1) → E ↦ tweedieMaxPotentialStep r score β lam T s x prompt) =
          fun x ↦ timeMaxRawStep R lam T s x from funext fun x ↦ by
            dsimp only [timeMaxRawStep]
            rw [tweedieMaxPotentialStep_of_pos_of_ne_last r score β lam T
              (Nat.pos_of_ne_zero (Fin.val_ne_of_ne h0)) hlast, dite_eq_right h0]]
      exact measurable_timeMaxRawStep lam T s hR

/-- Path-prefix lifting of the Tweedie-evaluated Difference (Diff) potential to prefixes
`xs : Fin (t + 1) → E`, matching Table 1 and Algorithm 1 (`alg:fsmc`). -/
@[expose]
def tweedieDiffPathPotential {E c : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : E → c → ℝ) (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ) (T : ℕ) (prompt : c)
    (t : ℕ) (xs : Fin (t + 1) → E) : ℝ :=
  if ht : t < T + 1 then tweedieDiffPotentialStep r score β lam T ⟨t, ht⟩
    (fun j : Fin (T + 1) ↦
      if hj : j.val ≤ t then xs ⟨j.val, Nat.lt_succ_of_le hj⟩ else xs (Fin.last t)) prompt
  else 1

/-- Defining formula for `tweedieDiffPathPotential`. -/
theorem tweedieDiffPathPotential_def {E c : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : E → c → ℝ) (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ) (T : ℕ) (prompt : c)
    (t : ℕ) (xs : Fin (t + 1) → E) :
    tweedieDiffPathPotential r score β lam T prompt t xs =
      if ht : t < T + 1 then tweedieDiffPotentialStep r score β lam T ⟨t, ht⟩
        (fun j : Fin (T + 1) ↦
          if hj : j.val ≤ t then xs ⟨j.val, Nat.lt_succ_of_le hj⟩ else xs (Fin.last t)) prompt
      else 1 := rfl

/-- Strict positivity of `tweedieDiffPathPotential` at every prefix length `t`. -/
theorem tweedieDiffPathPotential_pos {E c : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : E → c → ℝ) (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ) (T : ℕ) (prompt : c)
    (t : ℕ) (xs : Fin (t + 1) → E) : 0 < tweedieDiffPathPotential r score β lam T prompt t xs := by
  dsimp only [tweedieDiffPathPotential]; split_ifs with ht
  · exact tweedieDiffPotentialStep_pos r score β lam T ⟨t, ht⟩ _ prompt
  · exact zero_lt_one

/-- Bounded measurability of `tweedieDiffPathPotential` at every prefix length `t`. -/
theorem isBoundedMeasurable_tweedieDiffPathPotential {E c : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {r : E → c → ℝ} (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ) (T : ℕ) (prompt : c)
    (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt))
    (hscore : ∀ t ≤ T, Measurable (fun x ↦ score x t)) (t : ℕ) :
    MeasureTheory.IsBoundedMeasurable (tweedieDiffPathPotential r score β lam T prompt t) := by
  rcases exists_nonneg_reward_bound hr with ⟨M₀, hM₀0, hM₀⟩
  exact isBoundedMeasurable_paddedPotential T
    (fun s y ↦ tweedieDiffPotentialStep r score β lam T s y prompt)
    (fun s ↦ measurable_tweedieDiffPotentialStep score β lam T s prompt hr.1 hscore)
    (Real.one_le_exp (by positivity))
    (fun s y ↦ (abs_of_pos (tweedieDiffPotentialStep_pos r score β lam T s y prompt)).symm ▸
      tweedieDiffPotentialStep_le_exp score β hM₀0 hM₀ lam T s y) t

/-- Feynman--Kac regularity of the path-prefix reverse diffusion model with
`tweedieDiffPathPotential`. -/
theorem isRegularFeynmanKac_tweedieDiffPathPotential {E c : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (pT : Measure E) [IsProbabilityMeasure pT] (s : E → ℕ → E) (σ : ℕ → ℝ)
    {r : E → c → ℝ} (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ) (T : ℕ) (prompt : c)
    (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt))
    (hscore : ∀ t ≤ T, Measurable (fun x ↦ score x t)) :
    IsRegularFeynmanKac (reversePathInitLaw pT) (reversePathTransitionKernel s σ T)
      (tweedieDiffPathPotential r score β lam T prompt) :=
  isRegularFeynmanKac_reversePath pT s σ T
    (isBoundedMeasurable_tweedieDiffPathPotential score β lam T prompt hr hscore)
    (tweedieDiffPathPotential_pos r score β lam T prompt)

/-- Product identity for `tweedieDiffPathPotential`: for `0 < T`,
$\prod_{t=0}^T G^{\mathrm{Diff}}_t(\vec{x}_{T:T-t}, \mathbf{c}) =
\exp(\lambda r(\vec{x}_0, \mathbf{c}))$. -/
theorem prod_tweedieDiffPathPotential_eq_exp {E c : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (r : E → c → ℝ) (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ)
    {T : ℕ} (hT : 0 < T) (prompt : c) (xs : Fin (T + 1) → E) :
    ∏ t : Fin (T + 1), tweedieDiffPathPotential r score β lam T prompt t.val
        (fun j : Fin (t.val + 1) ↦ xs ⟨j.val, by omega⟩) =
      Real.exp (lam * r (xs (Fin.last T)) prompt) := by
  have hfactor : ∀ t : Fin (T + 1),
      tweedieDiffPathPotential r score β lam T prompt t.val
          (fun j : Fin (t.val + 1) ↦ xs ⟨j.val, by omega⟩) =
        tweedieDiffPotentialStep r score β lam T t xs prompt := fun t ↦ by
    dsimp only [tweedieDiffPathPotential]; rw [dite_eq_left t.isLt]
    refine Fin.cases rfl (fun k ↦ ?_) t
    rw [show (⟨(k.succ : Fin (T + 1)).val, k.succ.isLt⟩ : Fin (T + 1)) = k.succ from rfl]
    simp only [tweedieDiffPotentialStep_succ, dite_true, Nat.le_refl, Fin.val_succ,
      Fin.val_castSucc, Nat.le_succ]; congr 2
  simp_rw [hfactor]; exact prod_tweedieDiffPotentialStep_eq_exp r score β lam hT xs prompt

/-- Path-prefix lifting of the Tweedie-evaluated Maximum (Max) potential to prefixes
`xs : Fin (t + 1) → E`, matching Table 1 and Algorithm 1 (`alg:fsmc`). -/
@[expose]
def tweedieMaxPathPotential {E c : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : E → c → ℝ) (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ) (T : ℕ) (prompt : c)
    (t : ℕ) (xs : Fin (t + 1) → E) : ℝ :=
  if ht : t < T + 1 then tweedieMaxPotentialStep r score β lam T ⟨t, ht⟩
    (fun j : Fin (T + 1) ↦
      if hj : j.val ≤ t then xs ⟨j.val, Nat.lt_succ_of_le hj⟩ else xs (Fin.last t)) prompt
  else 1

/-- Defining formula for `tweedieMaxPathPotential`. -/
theorem tweedieMaxPathPotential_def {E c : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : E → c → ℝ) (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ) (T : ℕ) (prompt : c)
    (t : ℕ) (xs : Fin (t + 1) → E) :
    tweedieMaxPathPotential r score β lam T prompt t xs =
      if ht : t < T + 1 then tweedieMaxPotentialStep r score β lam T ⟨t, ht⟩
        (fun j : Fin (T + 1) ↦
          if hj : j.val ≤ t then xs ⟨j.val, Nat.lt_succ_of_le hj⟩ else xs (Fin.last t)) prompt
      else 1 := rfl

/-- Strict positivity of `tweedieMaxPathPotential` at every prefix length `t`. -/
theorem tweedieMaxPathPotential_pos {E c : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : E → c → ℝ) (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ) (T : ℕ) (prompt : c)
    (t : ℕ) (xs : Fin (t + 1) → E) : 0 < tweedieMaxPathPotential r score β lam T prompt t xs := by
  dsimp only [tweedieMaxPathPotential]; split_ifs with ht
  · exact tweedieMaxPotentialStep_pos r score β lam T ⟨t, ht⟩ _ prompt
  · exact zero_lt_one

/-- Bounded measurability of `tweedieMaxPathPotential` at every prefix length `t`. -/
theorem isBoundedMeasurable_tweedieMaxPathPotential {E c : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {r : E → c → ℝ} (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ) (T : ℕ) (prompt : c)
    (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt))
    (hscore : ∀ t ≤ T, Measurable (fun x ↦ score x t)) (t : ℕ) :
    MeasureTheory.IsBoundedMeasurable (tweedieMaxPathPotential r score β lam T prompt t) := by
  rcases exists_nonneg_reward_bound hr with ⟨M₀, hM₀0, hM₀⟩
  exact isBoundedMeasurable_paddedPotential T
    (fun s y ↦ tweedieMaxPotentialStep r score β lam T s y prompt)
    (fun s ↦ measurable_tweedieMaxPotentialStep score β lam T s prompt hr.1 hscore)
    (Real.one_le_exp (by positivity))
    (fun s y ↦ (abs_of_pos (tweedieMaxPotentialStep_pos r score β lam T s y prompt)).symm ▸
      tweedieMaxPotentialStep_le_exp score β hM₀0 hM₀ lam T s y) t

/-- Feynman--Kac regularity of the path-prefix reverse diffusion model with
`tweedieMaxPathPotential`. -/
theorem isRegularFeynmanKac_tweedieMaxPathPotential {E c : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (pT : Measure E) [IsProbabilityMeasure pT] (s : E → ℕ → E) (σ : ℕ → ℝ)
    {r : E → c → ℝ} (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ) (T : ℕ) (prompt : c)
    (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt))
    (hscore : ∀ t ≤ T, Measurable (fun x ↦ score x t)) :
    IsRegularFeynmanKac (reversePathInitLaw pT) (reversePathTransitionKernel s σ T)
      (tweedieMaxPathPotential r score β lam T prompt) :=
  isRegularFeynmanKac_reversePath pT s σ T
    (isBoundedMeasurable_tweedieMaxPathPotential score β lam T prompt hr hscore)
    (tweedieMaxPathPotential_pos r score β lam T prompt)

/-- Product identity for `tweedieMaxPathPotential`: for `0 < T`,
$\prod_{t=0}^T G^{\mathrm{Max}}_t(\vec{x}_{T:T-t}, \mathbf{c}) =
\exp(\lambda r(\vec{x}_0, \mathbf{c}))$. -/
theorem prod_tweedieMaxPathPotential_eq_exp {E c : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (r : E → c → ℝ) (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ)
    {T : ℕ} (hT : 0 < T) (prompt : c) (xs : Fin (T + 1) → E) :
    ∏ t : Fin (T + 1), tweedieMaxPathPotential r score β lam T prompt t.val
        (fun j : Fin (t.val + 1) ↦ xs ⟨j.val, by omega⟩) =
      Real.exp (lam * r (xs (Fin.last T)) prompt) := by
  have hfactor : ∀ t : Fin (T + 1),
      tweedieMaxPathPotential r score β lam T prompt t.val
          (fun j : Fin (t.val + 1) ↦ xs ⟨j.val, by omega⟩) =
        tweedieMaxPotentialStep r score β lam T t xs prompt := fun t ↦ by
    dsimp only [tweedieMaxPathPotential]; rw [dite_eq_left t.isLt]
    by_cases h0 : t = 0
    · subst h0; simp [tweedieMaxPotentialStep_zero]
    · by_cases hlast : t = Fin.last T
      · subst hlast
        rw [show (fun j : Fin (T + 1) ↦
            if hj : j.val ≤ (Fin.last T).val then
              (fun j' : Fin ((Fin.last T).val + 1) ↦ xs ⟨j'.val, by omega⟩)
                ⟨j.val, Nat.lt_succ_of_le hj⟩
            else (fun j' : Fin ((Fin.last T).val + 1) ↦ xs ⟨j'.val, by omega⟩)
              (Fin.last (Fin.last T).val)) = xs from funext fun j ↦ by
          simp [Nat.lt_succ_iff.mp j.isLt]]
      · have hs0 : 0 < t.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne h0)
        rw [tweedieMaxPotentialStep_of_pos_of_ne_last r score β lam T hs0 hlast,
          tweedieMaxPotentialStep_of_pos_of_ne_last r score β lam T hs0 hlast]; congr 2
        refine Finset.sup'_congr (α := ℝ) _ rfl fun j hj ↦ ?_
        by_cases hjlt : j < T + 1 <;> simp [hjlt, (Finset.mem_Icc.mp hj).2]
  simp_rw [hfactor]; exact prod_tweedieMaxPotentialStep_eq_exp r score β lam hT xs prompt

end TweedieDiffAndMaxPathPotentials

section FsmcConvergence

/-- Funnel monotonicity $N_0^{(k)} \le N_1^{(k)} \le \cdots \le N_T^{(k)}$ together with
$N_0^{(k)} \to \infty$ implies $N_t^{(k)} \to \infty$ at every timestep $t \le T$. -/
theorem tendsto_funnelSchedule_of_tendsto_zero {N_rev : ℕ → ℕ → ℕ} {T : ℕ}
    (hN_funnel : ∀ k, IsFunnelSchedule (N_rev k) T)
    (hN_tendsto0 : Tendsto (fun k ↦ N_rev k 0) atTop atTop) {t : ℕ} (ht : t ≤ T) :
    Tendsto (fun k ↦ N_rev k t) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ (hN_funnel k).monotone_le (Nat.zero_le t) ht) hN_tendsto0

private lemma tendsto_fwdSchedule_of_funnel {N_rev : ℕ → ℕ → ℕ} {T : ℕ}
    (hN_funnel : ∀ k, IsFunnelSchedule (N_rev k) T)
    (hN_tendsto0 : Tendsto (fun k ↦ N_rev k 0) atTop atTop) {s : ℕ} (_hs : s ≤ T) :
    Tendsto (fun k ↦ N_rev k (T - s) - 1) atTop atTop := by
  have hrev := tendsto_funnelSchedule_of_tendsto_zero hN_funnel hN_tendsto0 (Nat.sub_le T s)
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  rcases tendsto_atTop_atTop.mp hrev (B + 1) with ⟨K, hK⟩
  exact ⟨K, fun k hk ↦ by have := hK k hk; omega⟩

private lemma isConsistentResamplingKernel_fsmcResamplingKernel {scheme : SmcResamplingScheme}
    (hscheme : scheme = .multinomial ∨ scheme = .stratified) (n m : ℕ) :
    ProbabilityTheory.IsConsistentResamplingKernel (smcSelectionKernel scheme n m) 1 := by
  rcases hscheme with rfl | rfl
  · exact isConsistentResamplingKernel_smcSelectionKernel_multinomial n m
  · exact isConsistentResamplingKernel_smcSelectionKernel_stratified n m

section EmpiricalReadout

variable {E : Type*} [MeasurableSpace E]

/-- Terminal importance-weighted empirical distribution on `E` obtained by pushing the updated
empirical measure of terminal particle paths `xs i` forward to coordinate `Fin.last T`. -/
@[expose]
def fsmcTerminalEmpirical (T : ℕ) (G_T : (Fin (T + 1) → E) → ℝ) {n : ℕ}
    (xs : Fin (n + 1) → (Fin (T + 1) → E)) : Measure E :=
  (ProbabilityTheory.smcUpdatedEmpirical G_T xs).map (fun path ↦ path (Fin.last T))
/-- Defining formula for `fsmcTerminalEmpirical`. -/
theorem fsmcTerminalEmpirical_def (T : ℕ) (G_T : (Fin (T + 1) → E) → ℝ) {n : ℕ}
    (xs : Fin (n + 1) → (Fin (T + 1) → E)) :
    fsmcTerminalEmpirical T G_T xs =
      (ProbabilityTheory.smcUpdatedEmpirical G_T xs).map (fun path ↦ path (Fin.last T)) := rfl

/-- `fsmcTerminalEmpirical` is a probability measure whenever `G_T` is bounded measurable and
strictly positive everywhere. -/
theorem isProbabilityMeasure_fsmcTerminalEmpirical (T : ℕ) {G_T : (Fin (T + 1) → E) → ℝ}
    (hG_bm : MeasureTheory.IsBoundedMeasurable G_T) (hG_pos : ∀ path, 0 < G_T path) {n : ℕ}
    (xs : Fin (n + 1) → (Fin (T + 1) → E)) :
    IsProbabilityMeasure (fsmcTerminalEmpirical T G_T xs) := by
  have hpred_pos : 0 < measureEval (ProbabilityTheory.smcPredictiveEmpirical xs) G_T := by
    rw [measureEval_smcPredictiveEmpirical xs hG_bm.1]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))
      (Finset.sum_pos (fun j _ ↦ hG_pos (xs j)) Finset.univ_nonempty)
  have hprob_upd : IsProbabilityMeasure (ProbabilityTheory.smcUpdatedEmpirical G_T xs) := by
    rw [smcUpdatedEmpirical_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpred_pos))]
    exact isProbabilityMeasure_boltzmannGibbs (fun z ↦ (hG_pos z).le)
      hG_bm.integrable_finite hpred_pos
  have hm_last : Measurable (fun path : Fin (T + 1) → E ↦ path (Fin.last T)) :=
    measurable_pi_apply (Fin.last T)
  rw [fsmcTerminalEmpirical_def]
  exact ⟨by rw [Measure.map_apply hm_last MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma measureEval_fsmcTerminalEmpirical_eq (T : ℕ) {G_T : (Fin (T + 1) → E) → ℝ}
    (hG_bm : MeasureTheory.IsBoundedMeasurable G_T) (hG_pos : ∀ path, 0 < G_T path) {n : ℕ}
    (xs : Fin (n + 1) → (Fin (T + 1) → E)) {φ : E → ℝ} (hφ : Measurable φ) :
    measureEval (fsmcTerminalEmpirical T G_T xs) φ =
      measureEval (ProbabilityTheory.smcUpdatedEmpirical G_T xs)
        (fun path ↦ φ (path (Fin.last T))) := by
  have := isProbabilityMeasure_fsmcTerminalEmpirical T hG_bm hG_pos xs
  rw [fsmcTerminalEmpirical_def, measureEval_apply, measureEval_apply,
    integral_map (measurable_pi_apply (Fin.last T)).aemeasurable hφ.aestronglyMeasurable]

private lemma isBoundedMeasurable_eval_last (T : ℕ) {φ : E → ℝ}
    (hφ : MeasureTheory.IsBoundedMeasurable φ) :
    MeasureTheory.IsBoundedMeasurable (fun path : Fin (T + 1) → E ↦ φ (path (Fin.last T))) :=
  ⟨hφ.1.comp (measurable_pi_apply (Fin.last T)), hφ.2.imp fun _M hM path ↦ hM (path (Fin.last T))⟩

end EmpiricalReadout

section ConvergenceTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Marginal law at forward simulation step `step` of the F-SMC-A particle trajectory cloud
`Fin (N_rev (T - step) - 1 + 1) → (Fin (step + 1) → E)` along a reverse-time schedule `N_rev`. -/
@[expose]
def fsmcPathMarginalLaw (pT : Measure E) (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ)
    (G : ∀ t, (Fin (t + 1) → E) → ℝ) (scheme : SmcResamplingScheme) (N_rev : ℕ → ℕ)
    (step : ℕ) : Measure (Fin (N_rev (T - step) - 1 + 1) → (Fin (step + 1) → E)) :=
  ProbabilityTheory.smcMarginalLaw
    (reversePathInitLaw pT) (reversePathTransitionKernel s σ T) G (fun u ↦ N_rev (T - u) - 1)
    (fun u ↦ smcSelectionKernel scheme (N_rev (T - u) - 1) (N_rev (T - (u + 1)) - 1)) step
omit [BorelSpace E] in
/-- Defining formula for `fsmcPathMarginalLaw`. -/
theorem fsmcPathMarginalLaw_def (pT : Measure E) (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ)
    (G : ∀ t, (Fin (t + 1) → E) → ℝ) (scheme : SmcResamplingScheme) (N_rev : ℕ → ℕ)
    (step : ℕ) : fsmcPathMarginalLaw pT s σ T G scheme N_rev step =
      ProbabilityTheory.smcMarginalLaw
        (reversePathInitLaw pT) (reversePathTransitionKernel s σ T) G (fun u ↦ N_rev (T - u) - 1)
        (fun u ↦ smcSelectionKernel scheme (N_rev (T - u) - 1) (N_rev (T - (u + 1)) - 1))
        step := rfl

private lemma measureEval_rewardTiltedTarget_eq_boltzmannGibbs_flow (pT : Measure E)
    [IsProbabilityMeasure pT] (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ)
    (G : ∀ t, (Fin (t + 1) → E) → ℝ) (hG_bm : ∀ t, MeasureTheory.IsBoundedMeasurable (G t))
    (hG_pos : ∀ t xs, 0 < G t xs) {c : Type*} (r : E → c → ℝ) (lam : ℝ) (prompt : c)
    (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt))
    (hG_prod : ∀ xs : Fin (T + 1) → E,
      ∏ t : Fin (T + 1), G t.val (fun j : Fin (t.val + 1) ↦ xs ⟨j.val, by omega⟩) =
        Real.exp (lam * r (xs (Fin.last T)) prompt))
    {φ : E → ℝ} (hφ : MeasureTheory.IsBoundedMeasurable φ) :
    measureEval (rewardTiltedTarget (ddpmMarginalLikelihood pT s σ T) r lam prompt) φ =
      measureEval (ProbabilityTheory.boltzmannGibbs (G T)
        (ProbabilityTheory.feynmanKacFlow (reversePathInitLaw pT)
          (reversePathTransitionKernel s σ T) G T)) (fun path ↦ φ (path (Fin.last T))) := by
  rw [← feynmanKacFlow_reversePath_map_last_eq_rewardTiltedTarget pT s σ T G hG_bm hG_pos r lam
    prompt hr hG_prod, measureEval_apply, measureEval_apply,
    integral_map (measurable_pi_apply (Fin.last T)).aemeasurable hφ.1.aestronglyMeasurable]

/-- $L^2$ convergence of F-SMC-A along any reverse-time funnel schedule $N_0^{(k)} \le \cdots \le
N_T^{(k)}$ with $N_0^{(k)} \to \infty$ under the potential product condition. -/
theorem fsmc_convergence_l2 (pT : Measure E) [IsProbabilityMeasure pT] (s : E → ℕ → E)
    (σ : ℕ → ℝ) (T : ℕ) (G : ∀ t, (Fin (t + 1) → E) → ℝ)
    (hG_bm : ∀ t, MeasureTheory.IsBoundedMeasurable (G t)) (hG_pos : ∀ t xs, 0 < G t xs)
    {c : Type*} (r : E → c → ℝ) (lam : ℝ) (prompt : c)
    (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt))
    (hG_prod : ∀ xs : Fin (T + 1) → E,
      ∏ t : Fin (T + 1), G t.val (fun j : Fin (t.val + 1) ↦ xs ⟨j.val, by omega⟩) =
        Real.exp (lam * r (xs (Fin.last T)) prompt))
    (scheme : SmcResamplingScheme) (hscheme : scheme = .multinomial ∨ scheme = .stratified)
    (N_rev : ℕ → ℕ → ℕ) (hN_funnel : ∀ k, IsFunnelSchedule (N_rev k) T)
    (hN_tendsto0 : Tendsto (fun k ↦ N_rev k 0) atTop atTop) {φ : E → ℝ}
    (hφ : MeasureTheory.IsBoundedMeasurable φ) :
    Tendsto (fun k ↦ Real.sqrt (∫ xs, (measureEval (fsmcTerminalEmpirical T (G T) xs) φ -
          measureEval (rewardTiltedTarget (ddpmMarginalLikelihood pT s σ T) r lam prompt) φ) ^ 2
      ∂(fsmcPathMarginalLaw pT s σ T G scheme (N_rev k) T))) atTop (nhds 0) := by
  simp_rw [fsmcPathMarginalLaw_def, measureEval_fsmcTerminalEmpirical_eq T (hG_bm T) (hG_pos T) _
      hφ.1, measureEval_rewardTiltedTarget_eq_boltzmannGibbs_flow pT s σ T G hG_bm hG_pos r lam
      prompt hr hG_prod hφ]
  exact tendsto_l2_measureEval_smcUpdatedEmpirical (E := fun u ↦ Fin (u + 1) → E)
    (isRegularFeynmanKac_reversePath pT s σ T hG_bm hG_pos) (fun k u ↦ N_rev k (T - u) - 1)
    (fun k u ↦ smcSelectionKernel scheme (N_rev k (T - u) - 1) (N_rev k (T - (u + 1)) - 1))
    (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ isConsistentResamplingKernel_fsmcResamplingKernel hscheme
      _ _) T (fun _ hu ↦ tendsto_fwdSchedule_of_funnel hN_funnel hN_tendsto0 hu)
    (fun _ _ _ ↦ le_rfl) (isBoundedMeasurable_eval_last T hφ)

/-- Convergence in probability of F-SMC-A along any reverse-time funnel schedule
$N_0^{(k)} \le \cdots \le N_T^{(k)}$ with $N_0^{(k)} \to \infty$. -/
theorem fsmc_convergence_inProbability (pT : Measure E) [IsProbabilityMeasure pT] (s : E → ℕ → E)
    (σ : ℕ → ℝ) (T : ℕ) (G : ∀ t, (Fin (t + 1) → E) → ℝ)
    (hG_bm : ∀ t, MeasureTheory.IsBoundedMeasurable (G t)) (hG_pos : ∀ t xs, 0 < G t xs)
    {c : Type*} (r : E → c → ℝ) (lam : ℝ) (prompt : c)
    (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt))
    (hG_prod : ∀ xs : Fin (T + 1) → E,
      ∏ t : Fin (T + 1), G t.val (fun j : Fin (t.val + 1) ↦ xs ⟨j.val, by omega⟩) =
        Real.exp (lam * r (xs (Fin.last T)) prompt))
    (scheme : SmcResamplingScheme) (hscheme : scheme = .multinomial ∨ scheme = .stratified)
    (N_rev : ℕ → ℕ → ℕ) (hN_funnel : ∀ k, IsFunnelSchedule (N_rev k) T)
    (hN_tendsto0 : Tendsto (fun k ↦ N_rev k 0) atTop atTop) {φ : E → ℝ}
    (hφ : MeasureTheory.IsBoundedMeasurable φ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (fsmcPathMarginalLaw pT s σ T G scheme (N_rev k) T).real
        {xs | ε ≤ |measureEval (fsmcTerminalEmpirical T (G T) xs) φ -
          measureEval (rewardTiltedTarget (ddpmMarginalLikelihood pT s σ T) r lam prompt) φ|})
      atTop (nhds 0) := by
  have h1 := tendsto_inProbability_measureEval_smcUpdatedEmpirical (E := fun u ↦ Fin (u + 1) → E)
    (isRegularFeynmanKac_reversePath pT s σ T hG_bm hG_pos) (fun k u ↦ N_rev k (T - u) - 1)
    (fun k u ↦ smcSelectionKernel scheme (N_rev k (T - u) - 1) (N_rev k (T - (u + 1)) - 1))
    (fun _ _ ↦ 1) (fun _ ↦ 1)
    (fun _ _ ↦ isConsistentResamplingKernel_fsmcResamplingKernel hscheme _ _) T
    (fun _ hu ↦ tendsto_fwdSchedule_of_funnel hN_funnel hN_tendsto0 hu)
    (fun _ _ _ ↦ le_rfl) (isBoundedMeasurable_eval_last T hφ) hε
  simpa only [← fsmcPathMarginalLaw_def, ← measureEval_fsmcTerminalEmpirical_eq T (hG_bm T)
    (hG_pos T) _ hφ.1, ← measureEval_rewardTiltedTarget_eq_boltzmannGibbs_flow pT s σ T G hG_bm
    hG_pos r lam prompt hr hG_prod hφ] using h1

/-- Convergence in expectation of F-SMC-A along any reverse-time funnel schedule
$N_0^{(k)} \le \cdots \le N_T^{(k)}$ with $N_0^{(k)} \to \infty$. -/
theorem fsmc_convergence_inExpectation (pT : Measure E) [IsProbabilityMeasure pT] (s : E → ℕ → E)
    (σ : ℕ → ℝ) (T : ℕ) (G : ∀ t, (Fin (t + 1) → E) → ℝ)
    (hG_bm : ∀ t, MeasureTheory.IsBoundedMeasurable (G t)) (hG_pos : ∀ t xs, 0 < G t xs)
    {c : Type*} (r : E → c → ℝ) (lam : ℝ) (prompt : c)
    (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt))
    (hG_prod : ∀ xs : Fin (T + 1) → E,
      ∏ t : Fin (T + 1), G t.val (fun j : Fin (t.val + 1) ↦ xs ⟨j.val, by omega⟩) =
        Real.exp (lam * r (xs (Fin.last T)) prompt))
    (scheme : SmcResamplingScheme) (hscheme : scheme = .multinomial ∨ scheme = .stratified)
    (N_rev : ℕ → ℕ → ℕ) (hN_funnel : ∀ k, IsFunnelSchedule (N_rev k) T)
    (hN_tendsto0 : Tendsto (fun k ↦ N_rev k 0) atTop atTop) {φ : E → ℝ}
    (hφ : MeasureTheory.IsBoundedMeasurable φ) :
    Tendsto (fun k ↦ ∫ xs, measureEval (fsmcTerminalEmpirical T (G T) xs) φ
        ∂(fsmcPathMarginalLaw pT s σ T G scheme (N_rev k) T)) atTop (nhds
        (measureEval (rewardTiltedTarget (ddpmMarginalLikelihood pT s σ T) r lam prompt) φ)) := by
  have h1 := tendsto_mean_smcUpdatedEmpirical (E := fun u ↦ Fin (u + 1) → E)
    (isRegularFeynmanKac_reversePath pT s σ T hG_bm hG_pos) (fun k u ↦ N_rev k (T - u) - 1)
    (fun k u ↦ smcSelectionKernel scheme (N_rev k (T - u) - 1) (N_rev k (T - (u + 1)) - 1))
    (fun _ _ ↦ 1) (fun _ ↦ 1)
    (fun _ _ ↦ isConsistentResamplingKernel_fsmcResamplingKernel hscheme _ _) T
    (fun _ hu ↦ tendsto_fwdSchedule_of_funnel hN_funnel hN_tendsto0 hu)
    (fun _ _ _ ↦ le_rfl) (isBoundedMeasurable_eval_last T hφ)
  simpa only [← fsmcPathMarginalLaw_def, ← measureEval_fsmcTerminalEmpirical_eq T (hG_bm T)
    (hG_pos T) _ hφ.1, ← measureEval_rewardTiltedTarget_eq_boltzmannGibbs_flow pT s σ T G hG_bm
    hG_pos r lam prompt hr hG_prod hφ] using h1

/-- Convergence in probability of F-SMC-A(D) for `0 < T` and bounded measurable reward `r`. -/
theorem fsmc_diff_convergence_inProbability (pT : Measure E) [IsProbabilityMeasure pT]
    (s : E → ℕ → E) (σ : ℕ → ℝ) {T : ℕ} (hT : 0 < T) {c : Type*} (r : E → c → ℝ) (lam : ℝ)
    (prompt : c) (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt))
    (scheme : SmcResamplingScheme) (hscheme : scheme = .multinomial ∨ scheme = .stratified)
    (N_rev : ℕ → ℕ → ℕ) (hN_funnel : ∀ k, IsFunnelSchedule (N_rev k) T)
    (hN_tendsto0 : Tendsto (fun k ↦ N_rev k 0) atTop atTop) {φ : E → ℝ}
    (hφ : MeasureTheory.IsBoundedMeasurable φ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (fsmcPathMarginalLaw pT s σ T (diffPathPotential r lam T prompt) scheme
        (N_rev k) T).real {xs | ε ≤ |measureEval
          (fsmcTerminalEmpirical T (diffPathPotential r lam T prompt T) xs) φ -
        measureEval (rewardTiltedTarget (ddpmMarginalLikelihood pT s σ T) r lam prompt) φ|})
      atTop (nhds 0) :=
  fsmc_convergence_inProbability pT s σ T (diffPathPotential r lam T prompt)
    (isBoundedMeasurable_diffPathPotential lam T prompt hr) (diffPathPotential_pos r lam T prompt)
    r lam prompt hr (prod_diffPathPotential_eq_exp r lam hT prompt) scheme hscheme N_rev
    hN_funnel hN_tendsto0 hφ hε

/-- Convergence in expectation of F-SMC-A(D) for `0 < T` and bounded measurable reward `r`. -/
theorem fsmc_diff_convergence_inExpectation (pT : Measure E) [IsProbabilityMeasure pT]
    (s : E → ℕ → E) (σ : ℕ → ℝ) {T : ℕ} (hT : 0 < T) {c : Type*} (r : E → c → ℝ) (lam : ℝ)
    (prompt : c) (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt))
    (scheme : SmcResamplingScheme) (hscheme : scheme = .multinomial ∨ scheme = .stratified)
    (N_rev : ℕ → ℕ → ℕ) (hN_funnel : ∀ k, IsFunnelSchedule (N_rev k) T)
    (hN_tendsto0 : Tendsto (fun k ↦ N_rev k 0) atTop atTop) {φ : E → ℝ}
    (hφ : MeasureTheory.IsBoundedMeasurable φ) :
    Tendsto (fun k ↦ ∫ xs,
        measureEval (fsmcTerminalEmpirical T (diffPathPotential r lam T prompt T) xs) φ
      ∂(fsmcPathMarginalLaw pT s σ T (diffPathPotential r lam T prompt) scheme (N_rev k) T))
      atTop
      (nhds (measureEval (rewardTiltedTarget (ddpmMarginalLikelihood pT s σ T) r lam prompt) φ)) :=
  fsmc_convergence_inExpectation pT s σ T (diffPathPotential r lam T prompt)
    (isBoundedMeasurable_diffPathPotential lam T prompt hr) (diffPathPotential_pos r lam T prompt)
    r lam prompt hr (prod_diffPathPotential_eq_exp r lam hT prompt) scheme hscheme N_rev
    hN_funnel hN_tendsto0 hφ

/-- Convergence in probability of F-SMC-A(M) for `0 < T` and bounded measurable reward `r`. -/
theorem fsmc_max_convergence_inProbability (pT : Measure E) [IsProbabilityMeasure pT]
    (s : E → ℕ → E) (σ : ℕ → ℝ) {T : ℕ} (hT : 0 < T) {c : Type*} (r : E → c → ℝ) (lam : ℝ)
    (prompt : c) (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt))
    (scheme : SmcResamplingScheme) (hscheme : scheme = .multinomial ∨ scheme = .stratified)
    (N_rev : ℕ → ℕ → ℕ) (hN_funnel : ∀ k, IsFunnelSchedule (N_rev k) T)
    (hN_tendsto0 : Tendsto (fun k ↦ N_rev k 0) atTop atTop) {φ : E → ℝ}
    (hφ : MeasureTheory.IsBoundedMeasurable φ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (fsmcPathMarginalLaw pT s σ T (maxPathPotential r lam T prompt) scheme
        (N_rev k) T).real {xs | ε ≤ |measureEval
          (fsmcTerminalEmpirical T (maxPathPotential r lam T prompt T) xs) φ -
        measureEval (rewardTiltedTarget (ddpmMarginalLikelihood pT s σ T) r lam prompt) φ|})
      atTop (nhds 0) :=
  fsmc_convergence_inProbability pT s σ T (maxPathPotential r lam T prompt)
    (isBoundedMeasurable_maxPathPotential lam T prompt hr) (maxPathPotential_pos r lam T prompt)
    r lam prompt hr (prod_maxPathPotential_eq_exp r lam hT prompt) scheme hscheme N_rev
    hN_funnel hN_tendsto0 hφ hε

/-- Convergence in expectation of F-SMC-A(M) for `0 < T` and bounded measurable reward `r`. -/
theorem fsmc_max_convergence_inExpectation (pT : Measure E) [IsProbabilityMeasure pT]
    (s : E → ℕ → E) (σ : ℕ → ℝ) {T : ℕ} (hT : 0 < T) {c : Type*} (r : E → c → ℝ) (lam : ℝ)
    (prompt : c) (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt))
    (scheme : SmcResamplingScheme) (hscheme : scheme = .multinomial ∨ scheme = .stratified)
    (N_rev : ℕ → ℕ → ℕ) (hN_funnel : ∀ k, IsFunnelSchedule (N_rev k) T)
    (hN_tendsto0 : Tendsto (fun k ↦ N_rev k 0) atTop atTop) {φ : E → ℝ}
    (hφ : MeasureTheory.IsBoundedMeasurable φ) :
    Tendsto (fun k ↦ ∫ xs,
        measureEval (fsmcTerminalEmpirical T (maxPathPotential r lam T prompt T) xs) φ
      ∂(fsmcPathMarginalLaw pT s σ T (maxPathPotential r lam T prompt) scheme (N_rev k) T))
      atTop
      (nhds (measureEval (rewardTiltedTarget (ddpmMarginalLikelihood pT s σ T) r lam prompt) φ)) :=
  fsmc_convergence_inExpectation pT s σ T (maxPathPotential r lam T prompt)
    (isBoundedMeasurable_maxPathPotential lam T prompt hr) (maxPathPotential_pos r lam T prompt)
    r lam prompt hr (prod_maxPathPotential_eq_exp r lam hT prompt) scheme hscheme N_rev
    hN_funnel hN_tendsto0 hφ

/-- $L^2$ convergence of Tweedie-evaluated F-SMC-A(D) for `0 < T` and bounded measurable `r`. -/
theorem fsmc_tweedieDiff_convergence_l2 (pT : Measure E) [IsProbabilityMeasure pT]
    (s : E → ℕ → E) (σ : ℕ → ℝ) {T : ℕ} (hT : 0 < T) {c : Type*} (r : E → c → ℝ)
    (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ) (prompt : c)
    (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt))
    (hscore : ∀ t ≤ T, Measurable (fun x ↦ score x t))
    (scheme : SmcResamplingScheme) (hscheme : scheme = .multinomial ∨ scheme = .stratified)
    (N_rev : ℕ → ℕ → ℕ) (hN_funnel : ∀ k, IsFunnelSchedule (N_rev k) T)
    (hN_tendsto0 : Tendsto (fun k ↦ N_rev k 0) atTop atTop) {φ : E → ℝ}
    (hφ : MeasureTheory.IsBoundedMeasurable φ) :
    Tendsto (fun k ↦ Real.sqrt (∫ xs, (measureEval
          (fsmcTerminalEmpirical T (tweedieDiffPathPotential r score β lam T prompt T) xs) φ -
        measureEval (rewardTiltedTarget (ddpmMarginalLikelihood pT s σ T) r lam prompt) φ) ^ 2
      ∂(fsmcPathMarginalLaw pT s σ T
          (tweedieDiffPathPotential r score β lam T prompt) scheme (N_rev k) T)))
      atTop (nhds 0) :=
  fsmc_convergence_l2 pT s σ T (tweedieDiffPathPotential r score β lam T prompt)
    (isBoundedMeasurable_tweedieDiffPathPotential score β lam T prompt hr hscore)
    (tweedieDiffPathPotential_pos r score β lam T prompt)
    r lam prompt hr (prod_tweedieDiffPathPotential_eq_exp r score β lam hT prompt)
    scheme hscheme N_rev hN_funnel hN_tendsto0 hφ

/-- Convergence in probability of Tweedie-evaluated F-SMC-A(D) for `0 < T` and bounded measurable
reward `r`. -/
theorem fsmc_tweedieDiff_convergence_inProbability (pT : Measure E) [IsProbabilityMeasure pT]
    (s : E → ℕ → E) (σ : ℕ → ℝ) {T : ℕ} (hT : 0 < T) {c : Type*} (r : E → c → ℝ)
    (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ) (prompt : c)
    (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt))
    (hscore : ∀ t ≤ T, Measurable (fun x ↦ score x t))
    (scheme : SmcResamplingScheme) (hscheme : scheme = .multinomial ∨ scheme = .stratified)
    (N_rev : ℕ → ℕ → ℕ) (hN_funnel : ∀ k, IsFunnelSchedule (N_rev k) T)
    (hN_tendsto0 : Tendsto (fun k ↦ N_rev k 0) atTop atTop) {φ : E → ℝ}
    (hφ : MeasureTheory.IsBoundedMeasurable φ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (fsmcPathMarginalLaw pT s σ T
          (tweedieDiffPathPotential r score β lam T prompt) scheme (N_rev k) T).real
        {xs | ε ≤ |measureEval
            (fsmcTerminalEmpirical T (tweedieDiffPathPotential r score β lam T prompt T) xs) φ -
          measureEval (rewardTiltedTarget (ddpmMarginalLikelihood pT s σ T) r lam prompt) φ|})
      atTop (nhds 0) :=
  fsmc_convergence_inProbability pT s σ T (tweedieDiffPathPotential r score β lam T prompt)
    (isBoundedMeasurable_tweedieDiffPathPotential score β lam T prompt hr hscore)
    (tweedieDiffPathPotential_pos r score β lam T prompt)
    r lam prompt hr (prod_tweedieDiffPathPotential_eq_exp r score β lam hT prompt)
    scheme hscheme N_rev hN_funnel hN_tendsto0 hφ hε

/-- Convergence in expectation of Tweedie-evaluated F-SMC-A(D) for `0 < T` and bounded measurable
reward `r`. -/
theorem fsmc_tweedieDiff_convergence_inExpectation (pT : Measure E) [IsProbabilityMeasure pT]
    (s : E → ℕ → E) (σ : ℕ → ℝ) {T : ℕ} (hT : 0 < T) {c : Type*} (r : E → c → ℝ)
    (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ) (prompt : c)
    (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt))
    (hscore : ∀ t ≤ T, Measurable (fun x ↦ score x t))
    (scheme : SmcResamplingScheme) (hscheme : scheme = .multinomial ∨ scheme = .stratified)
    (N_rev : ℕ → ℕ → ℕ) (hN_funnel : ∀ k, IsFunnelSchedule (N_rev k) T)
    (hN_tendsto0 : Tendsto (fun k ↦ N_rev k 0) atTop atTop) {φ : E → ℝ}
    (hφ : MeasureTheory.IsBoundedMeasurable φ) :
    Tendsto (fun k ↦ ∫ xs,
        measureEval
          (fsmcTerminalEmpirical T (tweedieDiffPathPotential r score β lam T prompt T) xs) φ
      ∂(fsmcPathMarginalLaw pT s σ T
          (tweedieDiffPathPotential r score β lam T prompt) scheme (N_rev k) T))
      atTop
      (nhds (measureEval (rewardTiltedTarget (ddpmMarginalLikelihood pT s σ T) r lam prompt) φ)) :=
  fsmc_convergence_inExpectation pT s σ T (tweedieDiffPathPotential r score β lam T prompt)
    (isBoundedMeasurable_tweedieDiffPathPotential score β lam T prompt hr hscore)
    (tweedieDiffPathPotential_pos r score β lam T prompt)
    r lam prompt hr (prod_tweedieDiffPathPotential_eq_exp r score β lam hT prompt)
    scheme hscheme N_rev hN_funnel hN_tendsto0 hφ

/-- $L^2$ convergence of Tweedie-evaluated F-SMC-A(M) for `0 < T` and bounded measurable `r`. -/
theorem fsmc_tweedieMax_convergence_l2 (pT : Measure E) [IsProbabilityMeasure pT]
    (s : E → ℕ → E) (σ : ℕ → ℝ) {T : ℕ} (hT : 0 < T) {c : Type*} (r : E → c → ℝ)
    (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ) (prompt : c)
    (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt))
    (hscore : ∀ t ≤ T, Measurable (fun x ↦ score x t))
    (scheme : SmcResamplingScheme) (hscheme : scheme = .multinomial ∨ scheme = .stratified)
    (N_rev : ℕ → ℕ → ℕ) (hN_funnel : ∀ k, IsFunnelSchedule (N_rev k) T)
    (hN_tendsto0 : Tendsto (fun k ↦ N_rev k 0) atTop atTop) {φ : E → ℝ}
    (hφ : MeasureTheory.IsBoundedMeasurable φ) :
    Tendsto (fun k ↦ Real.sqrt (∫ xs, (measureEval
          (fsmcTerminalEmpirical T (tweedieMaxPathPotential r score β lam T prompt T) xs) φ -
        measureEval (rewardTiltedTarget (ddpmMarginalLikelihood pT s σ T) r lam prompt) φ) ^ 2
      ∂(fsmcPathMarginalLaw pT s σ T
          (tweedieMaxPathPotential r score β lam T prompt) scheme (N_rev k) T)))
      atTop (nhds 0) :=
  fsmc_convergence_l2 pT s σ T (tweedieMaxPathPotential r score β lam T prompt)
    (isBoundedMeasurable_tweedieMaxPathPotential score β lam T prompt hr hscore)
    (tweedieMaxPathPotential_pos r score β lam T prompt)
    r lam prompt hr (prod_tweedieMaxPathPotential_eq_exp r score β lam hT prompt)
    scheme hscheme N_rev hN_funnel hN_tendsto0 hφ

/-- Convergence in probability of Tweedie-evaluated F-SMC-A(M) for `0 < T` and bounded measurable
reward `r`. -/
theorem fsmc_tweedieMax_convergence_inProbability (pT : Measure E) [IsProbabilityMeasure pT]
    (s : E → ℕ → E) (σ : ℕ → ℝ) {T : ℕ} (hT : 0 < T) {c : Type*} (r : E → c → ℝ)
    (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ) (prompt : c)
    (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt))
    (hscore : ∀ t ≤ T, Measurable (fun x ↦ score x t))
    (scheme : SmcResamplingScheme) (hscheme : scheme = .multinomial ∨ scheme = .stratified)
    (N_rev : ℕ → ℕ → ℕ) (hN_funnel : ∀ k, IsFunnelSchedule (N_rev k) T)
    (hN_tendsto0 : Tendsto (fun k ↦ N_rev k 0) atTop atTop) {φ : E → ℝ}
    (hφ : MeasureTheory.IsBoundedMeasurable φ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (fsmcPathMarginalLaw pT s σ T
          (tweedieMaxPathPotential r score β lam T prompt) scheme (N_rev k) T).real
        {xs | ε ≤ |measureEval
            (fsmcTerminalEmpirical T (tweedieMaxPathPotential r score β lam T prompt T) xs) φ -
          measureEval (rewardTiltedTarget (ddpmMarginalLikelihood pT s σ T) r lam prompt) φ|})
      atTop (nhds 0) :=
  fsmc_convergence_inProbability pT s σ T (tweedieMaxPathPotential r score β lam T prompt)
    (isBoundedMeasurable_tweedieMaxPathPotential score β lam T prompt hr hscore)
    (tweedieMaxPathPotential_pos r score β lam T prompt)
    r lam prompt hr (prod_tweedieMaxPathPotential_eq_exp r score β lam hT prompt)
    scheme hscheme N_rev hN_funnel hN_tendsto0 hφ hε

/-- Convergence in expectation of Tweedie-evaluated F-SMC-A(M) for `0 < T` and bounded measurable
reward `r`. -/
theorem fsmc_tweedieMax_convergence_inExpectation (pT : Measure E) [IsProbabilityMeasure pT]
    (s : E → ℕ → E) (σ : ℕ → ℝ) {T : ℕ} (hT : 0 < T) {c : Type*} (r : E → c → ℝ)
    (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ) (prompt : c)
    (hr : MeasureTheory.IsBoundedMeasurable (fun x ↦ r x prompt))
    (hscore : ∀ t ≤ T, Measurable (fun x ↦ score x t))
    (scheme : SmcResamplingScheme) (hscheme : scheme = .multinomial ∨ scheme = .stratified)
    (N_rev : ℕ → ℕ → ℕ) (hN_funnel : ∀ k, IsFunnelSchedule (N_rev k) T)
    (hN_tendsto0 : Tendsto (fun k ↦ N_rev k 0) atTop atTop) {φ : E → ℝ}
    (hφ : MeasureTheory.IsBoundedMeasurable φ) :
    Tendsto (fun k ↦ ∫ xs,
        measureEval
          (fsmcTerminalEmpirical T (tweedieMaxPathPotential r score β lam T prompt T) xs) φ
      ∂(fsmcPathMarginalLaw pT s σ T
          (tweedieMaxPathPotential r score β lam T prompt) scheme (N_rev k) T))
      atTop
      (nhds (measureEval (rewardTiltedTarget (ddpmMarginalLikelihood pT s σ T) r lam prompt) φ)) :=
  fsmc_convergence_inExpectation pT s σ T (tweedieMaxPathPotential r score β lam T prompt)
    (isBoundedMeasurable_tweedieMaxPathPotential score β lam T prompt hr hscore)
    (tweedieMaxPathPotential_pos r score β lam T prompt)
    r lam prompt hr (prod_tweedieMaxPathPotential_eq_exp r score β lam hT prompt)
    scheme hscheme N_rev hN_funnel hN_tendsto0 hφ

end ConvergenceTheorems

private lemma isBoundedMeasurable_witnessReward :
    MeasureTheory.IsBoundedMeasurable (fun x : ℝ ↦ ((1 + x ^ 2)⁻¹ : ℝ)) :=
  ⟨by fun_prop, 1, fun x ↦ by
    rw [abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])⟩

private lemma witnessFunnel_pos (k t : ℕ) :
    1 ≤ (k + 1) * paperBenchmarkFunnelSchedule t :=
  Nat.mul_pos (Nat.succ_pos k) (by
    change 1 ≤ if t ≤ 5 then 4 else if t ≤ 10 then 4 else if t ≤ 15 then 6
      else if t ≤ 20 then 10 else 12
    split_ifs <;> decide)

private lemma witnessFunnel_isFunnel (k : ℕ) :
    IsFunnelSchedule (fun t ↦ (k + 1) * paperBenchmarkFunnelSchedule t) 30 := fun t ht ↦
  Nat.mul_le_mul_left (k + 1) (isFunnelSchedule_paperBenchmarkFunnelSchedule t ht)

private lemma witnessFunnel_tendsto0 :
    Tendsto (fun k ↦ (k + 1) * paperBenchmarkFunnelSchedule 0) atTop atTop := by
  have hp0 : paperBenchmarkFunnelSchedule 0 = 4 := by decide
  rw [show (fun k ↦ (k + 1) * paperBenchmarkFunnelSchedule 0) = fun k ↦ (k + 1) * 4 from
    funext fun k ↦ by rw [hp0]]
  exact tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun k hk ↦ by omega⟩

/-- Non-vacuous joint witness on `ℝ` with `pT = stdGaussian ℝ`, score `s x _ = -x`, noise
scale `σ _ = 1`, smooth bounded reward `r x b = if b then (1 + x ^ 2)⁻¹ else -(1 + x ^ 2)⁻¹`
at prompt `true : Bool`, horizon `T = 30`, and scaled benchmark funnel schedule
`N_rev k t = (k + 1) * paperBenchmarkFunnelSchedule t`. -/
theorem exists_fsmc_endToEnd_convergence_witness :
    ∃ (pT : Measure ℝ) (s : ℝ → ℕ → ℝ) (σ : ℕ → ℝ) (r : ℝ → Bool → ℝ) (N_rev : ℕ → ℕ → ℕ),
      IsProbabilityMeasure pT ∧ MeasureTheory.IsBoundedMeasurable (fun x ↦ r x true) ∧
      (∀ k t, 1 ≤ N_rev k t) ∧ (∀ k, IsFunnelSchedule (N_rev k) 30) ∧
      Tendsto (fun k ↦ N_rev k 0) atTop atTop ∧
      IsRegularFeynmanKac (reversePathInitLaw pT) (reversePathTransitionKernel s σ 30)
        (diffPathPotential r 1 30 true) ∧
      IsRegularFeynmanKac (reversePathInitLaw pT) (reversePathTransitionKernel s σ 30)
        (maxPathPotential r 1 30 true) ∧
      (∀ (φ : ℝ → ℝ), MeasureTheory.IsBoundedMeasurable φ →
        Tendsto (fun k ↦ ∫ xs,
            measureEval (fsmcTerminalEmpirical 30 (diffPathPotential r 1 30 true 30) xs) φ
          ∂(fsmcPathMarginalLaw pT s σ 30 (diffPathPotential r 1 30 true)
              .stratified (N_rev k) 30))
          atTop (nhds
            (measureEval (rewardTiltedTarget (ddpmMarginalLikelihood pT s σ 30) r 1 true) φ)) ∧
        Tendsto (fun k ↦ ∫ xs,
            measureEval (fsmcTerminalEmpirical 30 (maxPathPotential r 1 30 true 30) xs) φ
          ∂(fsmcPathMarginalLaw pT s σ 30 (maxPathPotential r 1 30 true)
              .stratified (N_rev k) 30))
          atTop (nhds
            (measureEval (rewardTiltedTarget (ddpmMarginalLikelihood pT s σ 30) r 1 true) φ))) :=
  ⟨ProbabilityTheory.stdGaussian ℝ, fun x _ ↦ -x, fun _ ↦ 1,
    fun x b ↦ if b then (1 + x ^ 2)⁻¹ else -(1 + x ^ 2)⁻¹,
    fun k t ↦ (k + 1) * paperBenchmarkFunnelSchedule t, inferInstance,
    isBoundedMeasurable_witnessReward, witnessFunnel_pos, witnessFunnel_isFunnel,
    witnessFunnel_tendsto0,
    isRegularFeynmanKac_diffPathPotential _ _ _ 1 30 true isBoundedMeasurable_witnessReward,
    isRegularFeynmanKac_maxPathPotential _ _ _ 1 30 true isBoundedMeasurable_witnessReward,
    fun _ hφ ↦ ⟨fsmc_diff_convergence_inExpectation _ _ _ (by norm_num) _ 1 true
        isBoundedMeasurable_witnessReward .stratified (Or.inr rfl) _ witnessFunnel_isFunnel
        witnessFunnel_tendsto0 hφ,
      fsmc_max_convergence_inExpectation _ _ _ (by norm_num) _ 1 true
        isBoundedMeasurable_witnessReward .stratified (Or.inr rfl) _ witnessFunnel_isFunnel
        witnessFunnel_tendsto0 hφ⟩⟩

/-- Non-vacuous joint witness on `ℝ` for the Tweedie-evaluated Diff and Max potentials
(`tweedieDiffPathPotential`, `tweedieMaxPathPotential`) with `pT = stdGaussian ℝ`, score
`s x _ = -x`, noise schedules `σ _ = 1`, `β _ = 1 / 10`, smooth bounded reward
`r x b = if b then (1 + x ^ 2)⁻¹ else -(1 + x ^ 2)⁻¹` at prompt `true : Bool`,
horizon `T = 30`, and scaled benchmark funnel schedule
`N_rev k t = (k + 1) * paperBenchmarkFunnelSchedule t`. -/
theorem exists_fsmc_tweedie_endToEnd_convergence_witness :
    ∃ (pT : Measure ℝ) (s : ℝ → ℕ → ℝ) (σ β : ℕ → ℝ) (r : ℝ → Bool → ℝ)
      (N_rev : ℕ → ℕ → ℕ),
      IsProbabilityMeasure pT ∧ MeasureTheory.IsBoundedMeasurable (fun x ↦ r x true) ∧
      (∀ t ≤ 30, Measurable (fun x ↦ s x t)) ∧
      (∀ k t, 1 ≤ N_rev k t) ∧ (∀ k, IsFunnelSchedule (N_rev k) 30) ∧
      Tendsto (fun k ↦ N_rev k 0) atTop atTop ∧
      IsRegularFeynmanKac (reversePathInitLaw pT) (reversePathTransitionKernel s σ 30)
        (tweedieDiffPathPotential r s β 1 30 true) ∧
      IsRegularFeynmanKac (reversePathInitLaw pT) (reversePathTransitionKernel s σ 30)
        (tweedieMaxPathPotential r s β 1 30 true) ∧
      (∀ (φ : ℝ → ℝ), MeasureTheory.IsBoundedMeasurable φ →
        Tendsto (fun k ↦ ∫ xs, measureEval
            (fsmcTerminalEmpirical 30 (tweedieDiffPathPotential r s β 1 30 true 30) xs) φ
          ∂(fsmcPathMarginalLaw pT s σ 30
              (tweedieDiffPathPotential r s β 1 30 true) .stratified (N_rev k) 30))
          atTop (nhds
            (measureEval (rewardTiltedTarget (ddpmMarginalLikelihood pT s σ 30) r 1 true) φ)) ∧
        Tendsto (fun k ↦ ∫ xs, measureEval
            (fsmcTerminalEmpirical 30 (tweedieMaxPathPotential r s β 1 30 true 30) xs) φ
          ∂(fsmcPathMarginalLaw pT s σ 30
              (tweedieMaxPathPotential r s β 1 30 true) .stratified (N_rev k) 30))
          atTop (nhds
            (measureEval (rewardTiltedTarget (ddpmMarginalLikelihood pT s σ 30) r 1 true) φ))) :=
  ⟨ProbabilityTheory.stdGaussian ℝ, fun x _ ↦ -x, fun _ ↦ 1, fun _ ↦ 1 / 10,
    fun x b ↦ if b then (1 + x ^ 2)⁻¹ else -(1 + x ^ 2)⁻¹,
    fun k t ↦ (k + 1) * paperBenchmarkFunnelSchedule t,
    inferInstance, isBoundedMeasurable_witnessReward, fun _ _ ↦ measurable_neg,
    witnessFunnel_pos, witnessFunnel_isFunnel, witnessFunnel_tendsto0,
    isRegularFeynmanKac_tweedieDiffPathPotential _ _ _ _ _ 1 30 true
      isBoundedMeasurable_witnessReward (fun _ _ ↦ measurable_neg),
    isRegularFeynmanKac_tweedieMaxPathPotential _ _ _ _ _ 1 30 true
      isBoundedMeasurable_witnessReward (fun _ _ ↦ measurable_neg),
    fun _ hφ ↦ ⟨fsmc_tweedieDiff_convergence_inExpectation _ _ _ (by norm_num) _ _ _ 1 true
        isBoundedMeasurable_witnessReward (fun _ _ ↦ measurable_neg) .stratified (Or.inr rfl) _
        witnessFunnel_isFunnel witnessFunnel_tendsto0 hφ,
      fsmc_tweedieMax_convergence_inExpectation _ _ _ (by norm_num) _ _ _ 1 true
        isBoundedMeasurable_witnessReward (fun _ _ ↦ measurable_neg) .stratified (Or.inr rfl) _
        witnessFunnel_isFunnel witnessFunnel_tendsto0 hφ⟩⟩

end FsmcConvergence

end Papers.arxiv_2508_12361
