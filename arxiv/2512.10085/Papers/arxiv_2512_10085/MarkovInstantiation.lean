module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miguel Abadi, "Large Deviation inequalities for sums of positive correlated variables with
clustering", arXiv:2512.10085, https://arxiv.org/abs/2512.10085. Original paper copyright (c) 2025
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2512_10085.MainTheorems
import Papers.arxiv_2512_10085.Examples
public import Mathlib.Dynamics.Ergodic.Ergodic
public import TauCeti.Probability.Kernel.Matrix.Invariance
public import TauCeti.Probability.MarkovChain.Stationary

/-!
# Finite-State Markov Chain Ergodicity, Instantiation, and Errata Witnesses

This module connects the general large deviation theorems (`teoQ` and `teoR`) in
`Papers.arxiv_2512_10085.MainTheorems` to concrete finite-state Markov chains on path spaces
`ℕ → Fin N` constructed via `TauCeti.Probability.markovChainLaw`.

## Main declarations

- **Finite-state Markov chain ergodicity**:
  - `Papers.arxiv_2512_10085.toNNRealRowStochastic`, `Papers.arxiv_2512_10085.toPMF`,
    `Papers.arxiv_2512_10085.invariant_toKernel_of_vecMul`.
  - `Papers.arxiv_2512_10085.markovChainLaw_ergodic_of_pow_pos`: any stationary finite-state
    Markov chain whose transition matrix has a strictly positive power $M^k > 0$ is ergodic with
    respect to the left shift `leftShift`.
  - `Papers.arxiv_2512_10085.markovChainLaw_cylinder_inter_shift_le`: single-step Markov
    decoupling for cylinders ending in a state `b` whose transition row is dominated by `ψ * π`.
- **Intended-domain instantiation (Section 3.2, Example (b))**:
  - `Papers.arxiv_2512_10085.exampleBMarkovMeasure`: stationary path law of the symmetric random
    walk on the complete graph with $\ell + 2$ vertices and a self-loop at `Fin.last (ℓ + 1)`.
  - `Papers.arxiv_2512_10085.exampleBMarkovMeasure_ergodic`,
    `Papers.arxiv_2512_10085.exampleB_isPsiProcess`,
    `Papers.arxiv_2512_10085.exampleB_hasFiniteCluster`,
    `Papers.arxiv_2512_10085.exampleB_integrable_exp`,
    `Papers.arxiv_2512_10085.exampleB_teoQ_teoR`.

## Source correspondence

- Section 3.2, Example (b) (`2021-06-25.tex`, lines 550–559): `exampleBMarkovMeasure`,
  `exampleBMarkovMeasure_ergodic`, `exampleB_isPsiProcess`, `exampleB_hasFiniteCluster`,
  `exampleB_integrable_exp`, `exampleB_teoQ_teoR`.
-/

public section

namespace Papers.arxiv_2512_10085

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators ENNReal NNReal Matrix ProbabilityTheory Function

/-! ### Finite-state stochastic matrices, Markov kernels, and ergodicity -/

/-- Convert a real matrix with nonnegative entries and row sums equal to `1` into a
`Matrix.rowStochastic ℝ≥0 α` element. -/
@[expose, nolint defsWithUnderscore]
noncomputable def toNNRealRowStochastic {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (hnonneg : ∀ a b, 0 ≤ M a b) (hrow : ∀ a, ∑ b, M a b = 1) :
    Matrix.rowStochastic ℝ≥0 α :=
  ⟨Matrix.of fun a b ↦ ⟨M a b, hnonneg a b⟩,
    Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ NNReal.coe_nonneg _, fun a ↦ by
      ext
      push_cast
      exact hrow a⟩⟩

@[simp]
lemma toNNRealRowStochastic_val_apply {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (hnonneg : ∀ a b, 0 ≤ M a b) (hrow : ∀ a, ∑ b, M a b = 1) (a b : α) :
    ((toNNRealRowStochastic M hnonneg hrow).val a b : ℝ) = M a b := rfl

/-- Convert a nonnegative real vector summing to `1` on a finite type into a `PMF α`. -/
@[nolint defsWithUnderscore]
noncomputable def toPMF {α : Type*} [Fintype α] (π : α → ℝ)
    (hnonneg : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (π a))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hnonneg a), hsum, ENNReal.ofReal_one])

@[simp]
lemma toPMF_apply_coe {α : Type*} [Fintype α] (π : α → ℝ)
    (hnonneg : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1) (a : α) :
    ((toPMF π hnonneg hsum) a).toReal = π a := by
  simp [toPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hnonneg a)]

/-- Stationarity of `toPMF π` under `Matrix.rowStochastic.toKernel (toNNRealRowStochastic M)`
follows from the real row-vector equation `π ᵥ* M = π`. -/
theorem invariant_toKernel_of_vecMul {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (M : Matrix α α ℝ) (hnonneg : ∀ a b, 0 ≤ M a b) (hrow : ∀ a, ∑ b, M a b = 1)
    (π : α → ℝ) (hπ_nonneg : ∀ a, 0 ≤ π a) (hπ_sum : ∑ a, π a = 1)
    (hinv : π ᵥ* M = π) :
    (Matrix.rowStochastic.toKernel (toNNRealRowStochastic M hnonneg hrow)).Invariant
      (toPMF π hπ_nonneg hπ_sum).toMeasure := by
  rw [Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  ext b
  have hb := congrFun hinv b
  simp only [Matrix.vecMul, dotProduct] at hb ⊢
  simp only [toPMF, PMF.ofFintype_apply, toNNRealRowStochastic]
  push_cast
  simp only [ENNReal.toReal_ofReal (hπ_nonneg _)]
  exact hb

private lemma shift_iterate_preimage_eq {α : Type*} {s : Set (ℕ → α)}
    (hs_shift : leftShift ⁻¹' s = s) (m : ℕ) :
    (TauCeti.Probability.shift α)^[m] ⁻¹' s = s := by
  have hshift_eq : TauCeti.Probability.shift α = leftShift := rfl
  rw [hshift_eq]
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hs_shift]

/-- **Ergodicity of irreducible aperiodic finite-state Markov chains**: if `M` is a row-stochastic
matrix on a nonempty finite state space `α` with invariant probability distribution `π` and some
matrix power `M^k` has strictly positive entries everywhere, then the stationary path law
`markovChainLaw π.toMeasure (Matrix.rowStochastic.toKernel M)` is ergodic for `leftShift`. -/
theorem markovChainLaw_ergodic_of_pow_pos {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (M : Matrix.rowStochastic ℝ≥0 α) (π : PMF α)
    (hinv : (Matrix.rowStochastic.toKernel M).Invariant π.toMeasure)
    {k : ℕ} (hpos : ∀ a b : α, 0 < (M.val ^ k) a b) :
    Ergodic leftShift (TauCeti.Probability.markovChainLaw π.toMeasure
      (Matrix.rowStochastic.toKernel M)) := by
  set κ := Matrix.rowStochastic.toKernel M
  set P := TauCeti.Probability.markovChainLaw π.toMeasure κ
  have hshift_eq : TauCeti.Probability.shift α = leftShift := rfl
  have hmp : MeasurePreserving leftShift P P := by
    rw [← hshift_eq]
    exact hinv.measurePreserving_shift_markovChainLaw
  refine Ergodic.of_preimage_eq hmp fun s hs hs_shift ↦ ?_
  have hs_iter : ∀ m : ℕ, (TauCeti.Probability.shift α)^[m] ⁻¹' s = s :=
    shift_iterate_preimage_eq hs_shift
  set ψe : α → ℝ≥0∞ := fun x ↦ κ.markovChainKernel x s
  set ψ : α → ℝ := fun x ↦ (ψe x).toReal
  have hstep : ∀ x : α, ψ x = ∑ y : α, ψ y * ((M.val ^ k) x y : ℝ) := by
    intro x
    have heq : ψe x = ∑ y : α, ψe y * (((M.val ^ k) x y : ℝ≥0) : ℝ≥0∞) := by
      calc
        ψe x = (TauCeti.Probability.markovChainLaw (Measure.dirac x) κ)
            ((TauCeti.Probability.shift α)^[k] ⁻¹' s) := by
          dsimp [ψe]
          rw [hs_iter k, Kernel.markovChainKernel_apply]
        _ = ((TauCeti.Probability.markovChainLaw (Measure.dirac x) κ).map
            (TauCeti.Probability.shift α)^[k]) s :=
          (Measure.map_apply (TauCeti.Probability.measurable_shift_iterate k) hs).symm
        _ = TauCeti.Probability.markovChainLaw ((κ ^ k) ∘ₘ Measure.dirac x) κ s := by
          rw [Measure.markovChainLaw_map_shift_iterate]
        _ = ∫⁻ y, ψe y ∂((κ ^ k) ∘ₘ Measure.dirac x) := by
          rw [Measure.markovChainLaw_eq_comp,
            Measure.bind_apply hs κ.markovChainKernel.aemeasurable]
        _ = ∑ y : α, ψe y * ((κ ^ k) ∘ₘ Measure.dirac x) {y} := lintegral_fintype _
        _ = ∑ y : α, ψe y * (((M.val ^ k) x y : ℝ≥0) : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Measure.dirac_bind (Kernel.measurable _), ← Matrix.rowStochastic.toKernel_pow,
            Matrix.rowStochastic.toKernel_apply_singleton]
          rfl
    have hfin : ∀ y ∈ (Finset.univ : Finset α),
        ψe y * (((M.val ^ k) x y : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := fun y _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.coe_ne_top
    have hreal := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_sum hfin] at hreal
    simpa [ψ, ENNReal.toReal_mul, ENNReal.coe_toReal] using hreal
  obtain ⟨x₀, _, hx₀_max⟩ := Finset.exists_max_image Finset.univ ψ Finset.univ_nonempty
  have hrow_k : ∑ y : α, ((M.val ^ k) x₀ y : ℝ) = 1 := by
    have h1 := Matrix.sum_row_of_mem_rowStochastic (M ^ k).property x₀
    exact_mod_cast h1
  have hconst_r : ∀ y : α, ψ y = ψ x₀ := by
    intro y
    have hsum0 : ∑ z : α, ((M.val ^ k) x₀ z : ℝ) * (ψ x₀ - ψ z) = 0 := by
      have hsplit : ∑ z : α, ((M.val ^ k) x₀ z : ℝ) * (ψ x₀ - ψ z) =
          (∑ z : α, ((M.val ^ k) x₀ z : ℝ)) * ψ x₀ -
            ∑ z : α, ψ z * ((M.val ^ k) x₀ z : ℝ) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        ring
      rw [hsplit, hrow_k, one_mul, ← hstep x₀, sub_self]
    have hnonneg : ∀ z ∈ (Finset.univ : Finset α),
        0 ≤ ((M.val ^ k) x₀ z : ℝ) * (ψ x₀ - ψ z) := fun z _ ↦
      mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.mpr (hx₀_max z (Finset.mem_univ z)))
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 y (Finset.mem_univ y)
    have hpos_r : (0 : ℝ) < ((M.val ^ k) x₀ y : ℝ) := NNReal.coe_pos.mpr (hpos x₀ y)
    have hdiff : ψ x₀ - ψ y = 0 := (mul_eq_zero.mp hz).resolve_left hpos_r.ne'
    linarith
  set c : ℝ≥0∞ := ψe x₀
  have hconst_e : ∀ y : α, ψe y = c := fun y ↦
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (hconst_r y)
  have hPs : P s = c := by
    dsimp [P]
    rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hs κ.markovChainKernel.aemeasurable]
    have hcongr : ∫⁻ y, κ.markovChainKernel y s ∂π.toMeasure = ∫⁻ _, c ∂π.toMeasure :=
      lintegral_congr fun y ↦ hconst_e y
    rw [hcongr, lintegral_const, measure_univ, mul_one]
  have hrestrict : P.restrict s = c • P := by
    refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun n ↦ ?_
    rcases n with _ | m
    · refine Measure.ext fun B _ ↦ ?_
      rcases Set.eq_empty_or_nonempty B with rfl | ⟨u, hu⟩
      · simp
      · have hB : B = Set.univ := by
          ext v
          simp only [Set.mem_univ, iff_true]
          exact Subsingleton.elim u v ▸ hu
        rw [hB, Measure.map_apply (TauCeti.Probability.measurable_prefixProj 0) MeasurableSet.univ,
          Measure.map_apply (TauCeti.Probability.measurable_prefixProj 0) MeasurableSet.univ]
        simp [hPs, mul_comm]
    · refine Measure.ext fun A hA ↦ ?_
      set H : Set (ℕ → α) := TauCeti.Probability.prefixProj α (m + 1) ⁻¹' A
      have hH_def : H = (fun (w : ℕ → α) (i : Fin (m + 1)) ↦ w i.1) ⁻¹' A := rfl
      have hH_meas : MeasurableSet H :=
        hA.preimage (TauCeti.Probability.measurable_prefixProj (m + 1))
      rw [Measure.map_apply (TauCeti.Probability.measurable_prefixProj (m + 1)) hA,
        Measure.map_apply (TauCeti.Probability.measurable_prefixProj (m + 1)) hA,
        Measure.restrict_apply hH_meas, smul_apply, smul_eq_mul]
      have hinter : H ∩ s = H ∩ (TauCeti.Probability.shift α)^[m] ⁻¹' s := by
        rw [hs_iter m]
      calc
        P (H ∩ s) = (P.restrict H) ((TauCeti.Probability.shift α)^[m] ⁻¹' s) := by
          rw [hinter, Measure.restrict_apply' hH_meas, Set.inter_comm]
        _ = ((P.restrict H).map (TauCeti.Probability.shift α)^[m]) s :=
          (Measure.map_apply (TauCeti.Probability.measurable_shift_iterate m) hs).symm
        _ = TauCeti.Probability.markovChainLaw
            ((P.restrict H).map fun w ↦ w m) κ s := by
          rw [hH_def]
          exact DFunLike.congr_fun
            (Measure.markovChainLaw_restrict_map_shift_iterate (ν := π.toMeasure) (κ := κ) m hA) s
        _ = ∫⁻ y, ψe y ∂((P.restrict H).map fun w ↦ w m) := by
          rw [Measure.markovChainLaw_eq_comp,
            Measure.bind_apply hs κ.markovChainKernel.aemeasurable]
        _ = ∫⁻ _, c ∂((P.restrict H).map fun w ↦ w m) :=
          lintegral_congr fun y ↦ hconst_e y
        _ = c * P H := by
          rw [lintegral_const, Measure.map_apply (measurable_pi_apply m) MeasurableSet.univ,
            Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hsq : P s = P s * P s := by
    have h1 := congrArg (fun μ : Measure (ℕ → α) ↦ μ s) hrestrict
    simpa [Measure.restrict_apply hs, hPs] using h1
  have hne_top : P s ≠ ⊤ := measure_ne_top P s
  have hreal_sq : (P s).toReal = (P s).toReal * (P s).toReal := by
    have := congrArg ENNReal.toReal hsq
    simpa [ENNReal.toReal_mul] using this
  have hcases : (P s).toReal = 0 ∨ (P s).toReal = 1 := by
    have hfac : (P s).toReal * ((P s).toReal - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hcases with h0 | h1
  · have hP0 : P s = 0 := ((ENNReal.toReal_eq_zero_iff (P s)).mp h0).resolve_right hne_top
    exact eventuallyEmptyOrUniv_iff.2 (Or.inr (ae_iff.mpr (by simpa using hP0)))
  · have hP1 : P s = 1 := (ENNReal.toReal_eq_one_iff (P s)).mp h1
    exact eventuallyEmptyOrUniv_iff.2 (Or.inl ((mem_ae_iff_prob_eq_one hs).2 hP1))

/-! ### Helper lemmas for finite-state cylinder probabilities and `q = 1` clusters -/

private lemma cylinder_measure_eq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α)
    (κ : Kernel α α) [IsMarkovKernel κ] (n : ℕ) (w : Fin (n + 1) → α) :
    TauCeti.Probability.markovChainLaw ν κ
      {x : ℕ → α | ∀ i : Fin (n + 1), x i.1 = w i} =
      ν {w 0} * ∏ i : Fin n, κ (w i.castSucc) {w i.succ} := by
  have hpre : {x : ℕ → α | ∀ i : Fin (n + 1), x i.1 = w i} =
      TauCeti.Probability.prefixProj α (n + 1) ⁻¹' {w} := by
    ext x
    simp [TauCeti.Probability.prefixProj_apply, funext_iff]
  rw [hpre, ← Measure.map_apply (TauCeti.Probability.measurable_prefixProj (n + 1))
    (measurableSet_singleton w)]
  exact TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton ν κ n w

private lemma cylinder_measureReal_eq {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (M : Matrix α α ℝ) (hnonneg : ∀ a b, 0 ≤ M a b) (hrow : ∀ a, ∑ b, M a b = 1)
    (π : α → ℝ) (hπ_nonneg : ∀ a, 0 ≤ π a) (hπ_sum : ∑ a, π a = 1)
    (n : ℕ) (w : Fin (n + 1) → α) :
    (TauCeti.Probability.markovChainLaw (toPMF π hπ_nonneg hπ_sum).toMeasure
      (Matrix.rowStochastic.toKernel (toNNRealRowStochastic M hnonneg hrow))).real
        {x : ℕ → α | ∀ i : Fin (n + 1), x i.1 = w i} =
      π (w 0) * ∏ i : Fin n, M (w i.castSucc) (w i.succ) := by
  rw [Measure.real, cylinder_measure_eq, ENNReal.toReal_mul, ENNReal.toReal_prod]
  congr 1
  · simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal]

private lemma measureReal_eq_of_diff_null {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {S₁ S₂ N : Set Ω}
    (hsub : S₁ ⊆ S₂) (hdiff : S₂ \ S₁ ⊆ N) (hN : P N = 0) :
    P.real S₁ = P.real S₂ := by
  have hN' : P (S₂ \ S₁) = 0 := measure_mono_null hdiff hN
  have h1 : P S₁ ≤ P S₂ := measure_mono hsub
  have h2 : P S₂ ≤ P S₁ := by
    calc
      P S₂ = P (S₁ ∪ (S₂ \ S₁)) := by rw [Set.union_sdiff_cancel hsub]
      _ ≤ P S₁ + P (S₂ \ S₁) := measure_union_le S₁ (S₂ \ S₁)
      _ = P S₁ := by rw [hN', add_zero]
  simp [Measure.real, le_antisymm h1 h2]

private lemma indEvent_eq_one_iff_mem {α : Type*} (A : Set (ℕ → α)) (j : ℕ) (w : ℕ → α) :
    indEvent A j w = 1 ↔ leftShift^[j] w ∈ A :=
  indEvent_eq_one_iff

private lemma indEvent_eq_zero_iff_notMem {α : Type*} (A : Set (ℕ → α)) (j : ℕ) (w : ℕ → α) :
    indEvent A j w = 0 ↔ leftShift^[j] w ∉ A :=
  indEvent_eq_zero_iff

private lemma clusterEnd_q_one_eq_iff {α : Type*} (star : α)
    {w : ℕ → α} (hw0 : w 0 = star) (a : ℕ) :
    (HasFiniteCluster {x | x 0 = star} 1 w ∧ clusterEnd {x | x 0 = star} 1 w = a) ↔
      ((∀ i ≤ a, w i = star) ∧ w (a + 1) ≠ star) := by
  set A : Set (ℕ → α) := {x | x 0 = star}
  have hind1 : ∀ j, indEvent A j w = 1 ↔ w j = star := fun j ↦ by simp [A]
  have hind0 : ∀ j, indEvent A j w = 0 ↔ w j ≠ star := fun j ↦ by simp [A]
  constructor
  · rintro ⟨hfin, ha⟩
    have hspec := clusterEnd_spec hfin
    rw [ha] at hspec
    have ha1_ne : w (a + 1) ≠ star :=
      (hind0 (a + 1)).mp (hspec.2.1 (a + 1) (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩))
    refine ⟨fun i hi ↦ ?_, ha1_ne⟩
    induction i with
    | zero => exact hw0
    | succ k ih =>
      by_cases hstar : w (k + 1) = star
      · exact hstar
      · exfalso
        exact hspec.2.2 k (by omega) ⟨(hind1 k).mpr (ih (by omega)),
          fun j hj ↦ by
            have hj_eq : j = k + 1 := by simp only [Finset.mem_Icc] at hj; omega
            subst hj_eq; exact (hind0 (k + 1)).mpr hstar⟩
  · rintro ⟨hall, ha1_ne⟩
    have hfin : HasFiniteCluster A 1 w :=
      ⟨a, (hind1 a).mpr (hall a le_rfl), fun j hj ↦ by
        have hj_eq : j = a + 1 := by simp only [Finset.mem_Icc] at hj; omega
        subst hj_eq; exact (hind0 (a + 1)).mpr ha1_ne⟩
    refine ⟨hfin, ?_⟩
    have hspec := clusterEnd_spec hfin
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hc1 : w (clusterEnd A 1 w + 1) ≠ star :=
        (hind0 _).mp (hspec.2.1 _ (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩))
      exact hc1 (hall _ (by omega))
    · exact hspec.2.2 a hgt ⟨(hind1 a).mpr (hall a le_rfl), fun j hj ↦ by
        have hj_eq : j = a + 1 := by simp only [Finset.mem_Icc] at hj; omega
        subst hj_eq; exact (hind0 (a + 1)).mpr ha1_ne⟩

private lemma residualClusterSize_q_one_of_clusterEnd {α : Type*} (star : α)
    {w : ℕ → α} (hw0 : w 0 = star) {a : ℕ}
    (hfin : HasFiniteCluster {x | x 0 = star} 1 w)
    (ha : clusterEnd {x | x 0 = star} 1 w = a) :
    residualClusterSize {x | x 0 = star} 1 w = a := by
  have hall := ((clusterEnd_q_one_eq_iff star hw0 a).mp ⟨hfin, ha⟩).1
  rw [residualClusterSize_def, ha, countRange_def]
  have hsum : ∑ j ∈ Finset.Icc 1 a, indEvent {x : ℕ → α | x 0 = star} j w =
      ∑ _j ∈ Finset.Icc 1 a, (1 : ℕ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    simp [hall j hj.2]
  rw [hsum, Finset.sum_const, Nat.card_Icc]
  simp

private lemma null_not_hasFiniteCluster_of_diag_lt_one {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (M : Matrix α α ℝ) (hnonneg : ∀ a b, 0 ≤ M a b) (hrow : ∀ a, ∑ b, M a b = 1)
    (π : α → ℝ) (hπ_nonneg : ∀ a, 0 ≤ π a) (hπ_sum : ∑ a, π a = 1)
    (star : α) (hdiag : M star star < 1) :
    (TauCeti.Probability.markovChainLaw (toPMF π hπ_nonneg hπ_sum).toMeasure
      (Matrix.rowStochastic.toKernel (toNNRealRowStochastic M hnonneg hrow)))
        ({w | w 0 = star} ∩ {w | ¬ HasFiniteCluster {x | x 0 = star} 1 w}) = 0 := by
  set P := TauCeti.Probability.markovChainLaw (toPMF π hπ_nonneg hπ_sum).toMeasure
    (Matrix.rowStochastic.toKernel (toNNRealRowStochastic M hnonneg hrow))
  set A : Set (ℕ → α) := {x | x 0 = star}
  have hsub : ∀ k : ℕ, A ∩ {w | ¬ HasFiniteCluster A 1 w} ⊆
      {w : ℕ → α | ∀ i : Fin (k + 1), w i.1 = star} := by
    intro k w ⟨hw0, hnot⟩ i
    have hall : ∀ m : ℕ, w m = star := by
      intro m
      induction m with
      | zero => exact hw0
      | succ m ih =>
        by_contra hne
        exact hnot ⟨m, by simp [A, ih], fun j hj ↦ by
          have hj_eq : j = m + 1 := by simp only [Finset.mem_Icc] at hj; omega
          subst hj_eq; simp [A, hne]⟩
    exact hall i.1
  have hle : ∀ k : ℕ, P.real (A ∩ {w | ¬ HasFiniteCluster A 1 w}) ≤
      π star * (M star star) ^ k := by
    intro k
    calc
      P.real (A ∩ {w | ¬ HasFiniteCluster A 1 w})
          ≤ P.real {w : ℕ → α | ∀ i : Fin (k + 1), w i.1 = star} :=
        measureReal_mono (hsub k) (measure_ne_top P _)
      _ = π star * ∏ _i : Fin k, M star star :=
        cylinder_measureReal_eq M hnonneg hrow π hπ_nonneg hπ_sum k (fun _ ↦ star)
      _ = π star * (M star star) ^ k := by simp
  have htend : Tendsto (fun k : ℕ ↦ π star * (M star star) ^ k) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (hnonneg star star) hdiag)
  have hreal0 : P.real (A ∩ {w | ¬ HasFiniteCluster A 1 w}) = 0 :=
    le_antisymm (ge_of_tendsto' htend hle) measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp hreal0

/-! ### Intended-domain instantiation: Example (b) (Section 3.2) -/

/-- Base uniform distribution $q_j = 1 / (\ell + 2)$ for Example (b). -/
@[nolint defsWithUnderscore]
noncomputable def exampleBBaseDist (ℓ : ℕ) : Fin (ℓ + 2) → ℝ :=
  fun _ ↦ 1 / (ℓ + 2 : ℝ)

/-- Self-transition probability $\rho = (\ell + 1) / (\ell + 2)$ at `Fin.last (ℓ + 1)` in
Example (b). -/
@[nolint defsWithUnderscore]
noncomputable def exampleBRho (ℓ : ℕ) : ℝ :=
  (ℓ + 1 : ℝ) / (ℓ + 2 : ℝ)

private lemma exampleB_matrix_nonneg (ℓ : ℕ) (i j : Fin (ℓ + 2)) :
    0 ≤ perturbedMarkovMatrix (exampleBBaseDist ℓ) (exampleBRho ℓ) i j := by
  refine perturbedMarkovMatrix_nonneg (fun _ ↦ by dsimp [exampleBBaseDist]; positivity)
    ?_ ?_ ?_ i j
  · dsimp [exampleBBaseDist]
    exact (div_lt_one (by positivity : (0 : ℝ) < ℓ + 2)).mpr (by linarith)
  · dsimp [exampleBRho]; positivity
  · dsimp [exampleBRho]
    exact (div_lt_one (by positivity : (0 : ℝ) < ℓ + 2)).mpr (by linarith)

private lemma exampleB_matrix_row_sum (ℓ : ℕ) (i : Fin (ℓ + 2)) :
    ∑ j : Fin (ℓ + 2), perturbedMarkovMatrix (exampleBBaseDist ℓ) (exampleBRho ℓ) i j = 1 := by
  refine perturbedMarkovMatrix_row_sum ?_ ?_ i
  · dsimp [exampleBBaseDist]
    simp only [one_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  · dsimp [exampleBBaseDist]
    exact (div_lt_one (by positivity : (0 : ℝ) < ℓ + 2)).mpr (by linarith)

private lemma exampleB_stationary_nonneg (ℓ : ℕ) (i : Fin (ℓ + 2)) :
    0 ≤ perturbedMarkovStationary (exampleBBaseDist ℓ) (exampleBRho ℓ) i := by
  refine perturbedMarkovStationary_nonneg (fun _ ↦ by dsimp [exampleBBaseDist]; positivity)
    ?_ ?_ ?_ i
  · dsimp [exampleBBaseDist]; positivity
  · dsimp [exampleBBaseDist]
    exact (div_lt_one (by positivity : (0 : ℝ) < ℓ + 2)).mpr (by linarith)
  · dsimp [exampleBRho]
    exact (div_lt_one (by positivity : (0 : ℝ) < ℓ + 2)).mpr (by linarith)

private lemma exampleB_stationary_sum_one (ℓ : ℕ) :
    ∑ i : Fin (ℓ + 2), perturbedMarkovStationary (exampleBBaseDist ℓ) (exampleBRho ℓ) i = 1 := by
  refine perturbedMarkovStationary_sum_one ?_ ?_ ?_ ?_
  · dsimp [exampleBBaseDist]
    simp only [one_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  · dsimp [exampleBBaseDist]; positivity
  · dsimp [exampleBBaseDist]
    exact (div_lt_one (by positivity : (0 : ℝ) < ℓ + 2)).mpr (by linarith)
  · dsimp [exampleBRho]
    exact (div_lt_one (by positivity : (0 : ℝ) < ℓ + 2)).mpr (by linarith)

private lemma exampleB_stationary_invariant (ℓ : ℕ) :
    perturbedMarkovStationary (exampleBBaseDist ℓ) (exampleBRho ℓ) ᵥ*
      perturbedMarkovMatrix (exampleBBaseDist ℓ) (exampleBRho ℓ) =
      perturbedMarkovStationary (exampleBBaseDist ℓ) (exampleBRho ℓ) := by
  refine perturbedMarkovStationary_invariant ?_ ?_ ?_ ?_
  · dsimp [exampleBBaseDist]
    simp only [one_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  · dsimp [exampleBBaseDist]; positivity
  · dsimp [exampleBBaseDist]
    exact (div_lt_one (by positivity : (0 : ℝ) < ℓ + 2)).mpr (by linarith)
  · dsimp [exampleBRho]
    exact (div_lt_one (by positivity : (0 : ℝ) < ℓ + 2)).mpr (by linarith)

/-- Row-stochastic transition matrix of the symmetric random walk with loop (Example (b)) on
`Fin (ℓ + 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def exampleBStochastic (ℓ : ℕ) : Matrix.rowStochastic ℝ≥0 (Fin (ℓ + 2)) :=
  toNNRealRowStochastic (perturbedMarkovMatrix (exampleBBaseDist ℓ) (exampleBRho ℓ))
    (exampleB_matrix_nonneg ℓ) (exampleB_matrix_row_sum ℓ)

/-- Stationary `PMF` of Example (b) on `Fin (ℓ + 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def exampleBPMF (ℓ : ℕ) : PMF (Fin (ℓ + 2)) :=
  toPMF (perturbedMarkovStationary (exampleBBaseDist ℓ) (exampleBRho ℓ))
    (exampleB_stationary_nonneg ℓ) (exampleB_stationary_sum_one ℓ)

/-- Stationary path law on `ℕ → Fin (ℓ + 2)` of the symmetric random walk with self-loop at
`Fin.last (ℓ + 1)` (Section 3.2, Example (b)). -/
@[nolint defsWithUnderscore]
noncomputable def exampleBMarkovMeasure (ℓ : ℕ) : Measure (ℕ → Fin (ℓ + 2)) :=
  TauCeti.Probability.markovChainLaw (exampleBPMF ℓ).toMeasure
    (Matrix.rowStochastic.toKernel (exampleBStochastic ℓ))

instance exampleBMarkovMeasure_isProbabilityMeasure (ℓ : ℕ) :
    IsProbabilityMeasure (exampleBMarkovMeasure ℓ) := by
  unfold exampleBMarkovMeasure
  infer_instance

/-- Target event $A = \{w \mid w_0 = \text{last}\}$ for Example (b). -/
@[nolint defsWithUnderscore]
def exampleBTarget (ℓ : ℕ) : Set (ℕ → Fin (ℓ + 2)) :=
  {w | w 0 = Fin.last (ℓ + 1)}

lemma measurableSet_exampleBTarget (ℓ : ℕ) : MeasurableSet (exampleBTarget ℓ) :=
  (measurable_pi_apply 0) (measurableSet_singleton _)

lemma exampleBMarkovMeasure_target_real (ℓ : ℕ) :
    (exampleBMarkovMeasure ℓ).real (exampleBTarget ℓ) = 1 / 2 := by
  have hpre : exampleBTarget ℓ = (fun w : ℕ → Fin (ℓ + 2) ↦ w 0) ⁻¹' {Fin.last (ℓ + 1)} := rfl
  rw [Measure.real, hpre, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
    exampleBMarkovMeasure, TauCeti.Probability.markovChainLaw_map_eval_zero,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), exampleBPMF, toPMF_apply_coe]
  exact (completeGraphWalk_params ℓ 1).1

/-- Ergodicity of the stationary path law `exampleBMarkovMeasure ℓ` under `leftShift`. -/
theorem exampleBMarkovMeasure_ergodic (ℓ : ℕ) :
    Ergodic leftShift (exampleBMarkovMeasure ℓ) := by
  refine markovChainLaw_ergodic_of_pow_pos (exampleBStochastic ℓ) (exampleBPMF ℓ)
    (invariant_toKernel_of_vecMul _ _ _ _ _ _ (exampleB_stationary_invariant ℓ))
    (k := 1) fun i j ↦ ?_
  rw [pow_one]
  change (0 : ℝ) < perturbedMarkovMatrix (exampleBBaseDist ℓ) (exampleBRho ℓ) i j
  by_cases hi : i = Fin.last (ℓ + 1)
  · subst hi
    by_cases hj : j = Fin.last (ℓ + 1)
    · subst hj
      rw [perturbedMarkovMatrix_apply_last_last]
      dsimp [exampleBRho]; positivity
    · rw [perturbedMarkovMatrix_apply_last_ne _ _ hj]
      dsimp [exampleBBaseDist, exampleBRho]
      have h2 : (0 : ℝ) < ℓ + 2 := by positivity
      have h1 : 0 < 1 - (ℓ + 1 : ℝ) / (ℓ + 2 : ℝ) :=
        sub_pos.mpr ((div_lt_one h2).mpr (by linarith))
      have h3 : 0 < 1 - 1 / (ℓ + 2 : ℝ) :=
        sub_pos.mpr ((div_lt_one h2).mpr (by linarith))
      positivity
  · rw [perturbedMarkovMatrix_apply_ne_last _ _ hi]
    dsimp [exampleBBaseDist]; positivity

private lemma exampleB_null_not_hasFiniteCluster (ℓ : ℕ) :
    (exampleBMarkovMeasure ℓ)
      (exampleBTarget ℓ ∩ {w | ¬ HasFiniteCluster (exampleBTarget ℓ) 1 w}) = 0 := by
  refine null_not_hasFiniteCluster_of_diag_lt_one
    (perturbedMarkovMatrix (exampleBBaseDist ℓ) (exampleBRho ℓ))
    (exampleB_matrix_nonneg ℓ) (exampleB_matrix_row_sum ℓ)
    (perturbedMarkovStationary (exampleBBaseDist ℓ) (exampleBRho ℓ))
    (exampleB_stationary_nonneg ℓ) (exampleB_stationary_sum_one ℓ)
    (Fin.last (ℓ + 1)) ?_
  rw [perturbedMarkovMatrix_apply_last_last]
  dsimp [exampleBRho]
  exact (div_lt_one (by positivity : (0 : ℝ) < ℓ + 2)).mpr (by linarith)

/-- Almost-sure finiteness of the first cluster under `P[|A]` in Example (b). -/
theorem exampleB_hasFiniteCluster (ℓ : ℕ) :
    ∀ᵐ w ∂((exampleBMarkovMeasure ℓ)[|exampleBTarget ℓ]),
      HasFiniteCluster (exampleBTarget ℓ) 1 w := by
  rw [ae_iff, ProbabilityTheory.cond_apply (measurableSet_exampleBTarget ℓ),
    exampleB_null_not_hasFiniteCluster ℓ, mul_zero]

private lemma exampleB_fin_cluster_event_real (ℓ a : ℕ) :
    (exampleBMarkovMeasure ℓ).real
        (exampleBTarget ℓ ∩
          {w | HasFiniteCluster (exampleBTarget ℓ) 1 w ∧ clusterEnd (exampleBTarget ℓ) 1 w = a}) =
      (1 / 2) * (exampleBRho ℓ) ^ a * (1 - exampleBRho ℓ) := by
  set P := exampleBMarkovMeasure ℓ
  set A := exampleBTarget ℓ
  set star := Fin.last (ℓ + 1)
  set M := perturbedMarkovMatrix (exampleBBaseDist ℓ) (exampleBRho ℓ)
  set π := perturbedMarkovStationary (exampleBBaseDist ℓ) (exampleBRho ℓ)
  set cylB : Fin (ℓ + 2) → Set (ℕ → Fin (ℓ + 2)) := fun b ↦
    {w | ∀ i : Fin (a + 2), w i.1 = if (i : ℕ) ≤ a then star else b}
  have hevent_eq : A ∩ {w | HasFiniteCluster A 1 w ∧ clusterEnd A 1 w = a} =
      ⋃ b ∈ Finset.univ.erase star, cylB b := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_erase,
      Finset.mem_univ, and_true, cylB]
    constructor
    · rintro ⟨hw0, hfin, ha_eq⟩
      obtain ⟨hall, ha1_ne⟩ := (clusterEnd_q_one_eq_iff star hw0 a).mp ⟨hfin, ha_eq⟩
      refine ⟨w (a + 1), ha1_ne, fun i ↦ ?_⟩
      split_ifs with hle
      · exact hall i.1 hle
      · have hi_eq : (i : ℕ) = a + 1 := by omega
        rw [hi_eq]
    · rintro ⟨b, hb_ne, hcyl⟩
      have hw0 : w 0 = star := by
        simpa using hcyl ⟨0, by omega⟩
      have hall : ∀ i ≤ a, w i = star := fun i hi ↦ by
        have h := hcyl ⟨i, by omega⟩
        simpa [hi] using h
      have ha1 : w (a + 1) = b := by
        have h := hcyl ⟨a + 1, by omega⟩
        simpa [show ¬ (a + 1 ≤ a) by omega] using h
      exact ⟨hw0, (clusterEnd_q_one_eq_iff star hw0 a).mpr ⟨hall, ha1 ▸ hb_ne⟩⟩
  have hmeas_cyl : ∀ b : Fin (ℓ + 2), MeasurableSet (cylB b) := fun b ↦ by
    have heq : cylB b = ⋂ i : Fin (a + 2),
        (fun w : ℕ → Fin (ℓ + 2) ↦ w i.1) ⁻¹' {if (i : ℕ) ≤ a then star else b} := by
      ext w; simp [cylB]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i.1) (measurableSet_singleton _)
  have hdisj : (Finset.univ.erase star : Set (Fin (ℓ + 2))).PairwiseDisjoint cylB := by
    intro b₁ _ b₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro w hw1 hw2
    have h1 := hw1 ⟨a + 1, by omega⟩
    have h2 := hw2 ⟨a + 1, by omega⟩
    simp only [show ¬ (a + 1 ≤ a) by omega, ↓reduceIte] at h1 h2
    exact hne (h1.symm.trans h2)
  have hreal_union : P.real (⋃ b ∈ Finset.univ.erase star, cylB b) =
      ∑ b ∈ Finset.univ.erase star, P.real (cylB b) := by
    rw [Measure.real, measure_biUnion_finset hdisj (fun b _ ↦ hmeas_cyl b),
      ENNReal.toReal_sum (fun b _ ↦ measure_ne_top P _)]
    rfl
  rw [hevent_eq, hreal_union]
  have hterm : ∀ b ∈ Finset.univ.erase star,
      P.real (cylB b) = (1 / 2) * (exampleBRho ℓ) ^ a * M star b := by
    intro b hb
    have hcyl_eq : P.real (cylB b) =
        π star * ∏ i : Fin (a + 1),
          M (if (i.castSucc : ℕ) ≤ a then star else b)
            (if (i.succ : ℕ) ≤ a then star else b) :=
      cylinder_measureReal_eq M (exampleB_matrix_nonneg ℓ) (exampleB_matrix_row_sum ℓ)
        π (exampleB_stationary_nonneg ℓ) (exampleB_stationary_sum_one ℓ) (a + 1)
        (fun i ↦ if (i : ℕ) ≤ a then star else b)
    rw [hcyl_eq, Fin.prod_univ_castSucc]
    have hpref : ∏ i : Fin a,
        M (if (i.castSucc.castSucc : ℕ) ≤ a then star else b)
          (if (i.castSucc.succ : ℕ) ≤ a then star else b) =
        (exampleBRho ℓ) ^ a := by
      have hcongr : ∀ i ∈ (Finset.univ : Finset (Fin a)),
          M (if (i.castSucc.castSucc : ℕ) ≤ a then star else b)
            (if (i.castSucc.succ : ℕ) ≤ a then star else b) = exampleBRho ℓ := fun i _ ↦ by
        have h1 : (i.castSucc.castSucc : ℕ) ≤ a := by simp
        have h2 : (i.castSucc.succ : ℕ) ≤ a := by simp
        simp only [h1, h2, ↓reduceIte]
        exact perturbedMarkovMatrix_apply_last_last _ _
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hlast_step :
        M (if ((Fin.last a).castSucc : ℕ) ≤ a then star else b)
          (if ((Fin.last a).succ : ℕ) ≤ a then star else b) = M star b := by
      have h1 : ((Fin.last a).castSucc : ℕ) ≤ a := by simp
      have h2 : ¬ (((Fin.last a).succ : ℕ) ≤ a) := by simp
      simp only [h1, h2, ↓reduceIte]
    have hπ_star : π star = 1 / 2 := (completeGraphWalk_params ℓ 1).1
    rw [hpref, hlast_step, hπ_star, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hrow_ne : ∑ b ∈ Finset.univ.erase star, M star b = 1 - exampleBRho ℓ := by
    have hsum := exampleB_matrix_row_sum ℓ star
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ star),
      perturbedMarkovMatrix_apply_last_last] at hsum
    linarith
  rw [hrow_ne]

/-- Exponential integrability of the residual cluster size under `P[|A]` in Example (b)
whenever `ρ * exp lam0 < 1`. -/
theorem exampleB_integrable_exp (ℓ : ℕ) {lam0 : ℝ}
    (hρ_exp : exampleBRho ℓ * Real.exp lam0 < 1) :
    Integrable
      (fun w ↦ Real.exp (lam0 * (residualClusterSize (exampleBTarget ℓ) 1 w : ℝ)))
      ((exampleBMarkovMeasure ℓ)[|exampleBTarget ℓ]) := by
  set P := exampleBMarkovMeasure ℓ
  set A := exampleBTarget ℓ
  set μ := P[|A]
  set f : (ℕ → Fin (ℓ + 2)) → ℝ :=
    fun w ↦ Real.exp (lam0 * (residualClusterSize A 1 w : ℝ))
  have hA : MeasurableSet A := measurableSet_exampleBTarget ℓ
  have hA_ne : P A ≠ 0 := by
    intro h0
    have hr := exampleBMarkovMeasure_target_real ℓ
    rw [Measure.real, h0, ENNReal.toReal_zero] at hr
    linarith
  have : IsProbabilityMeasure μ := cond_isProbabilityMeasure hA_ne
  have hf_meas : Measurable f :=
    (measurable_const.mul ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_residualClusterSize hA 1))).exp
  by_cases hlam : 0 ≤ lam0
  · set s : ℕ → Set (ℕ → Fin (ℓ + 2)) := fun a ↦ {w | clusterEnd A 1 w = a}
    have hs_meas : ∀ a : ℕ, MeasurableSet (s a) := fun a ↦
      measurableSet_eq_fun (measurable_clusterEnd hA 1) measurable_const
    have huniv : (⋃ a : ℕ, s a) = Set.univ := by
      ext w; simp [s]
    have hbound : ∀ a : ℕ, ∀ w ∈ s a, ‖f w‖ ≤ Real.exp (lam0 * (a : ℝ)) := by
      intro a w hw
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      refine Real.exp_le_exp.mpr ?_
      have hres_le : residualClusterSize A 1 w ≤ a := by
        rw [residualClusterSize_def, hw]
        exact (countRange_le A 1 a w).trans (by simp)
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hres_le) hlam
    have hμ_piece : ∀ a : ℕ, μ.real (s a) = (1 - exampleBRho ℓ) * (exampleBRho ℓ) ^ a := by
      intro a
      rw [Measure.real, ProbabilityTheory.cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv]
      have hPA : (P A).toReal = 1 / 2 := exampleBMarkovMeasure_target_real ℓ
      have hraw : (P (A ∩ s a)).toReal = (1 / 2) * (exampleBRho ℓ) ^ a * (1 - exampleBRho ℓ) := by
        have heq := measureReal_eq_of_diff_null P
          (S₁ := A ∩ {w | HasFiniteCluster A 1 w ∧ clusterEnd A 1 w = a})
          (S₂ := A ∩ s a)
          (N := A ∩ {w | ¬ HasFiniteCluster A 1 w})
          (fun w ⟨hwA, _, hca⟩ ↦ ⟨hwA, hca⟩)
          (fun w ⟨⟨hwA, hca⟩, hnot⟩ ↦ ⟨hwA, fun hfin ↦ hnot ⟨hwA, hfin, hca⟩⟩)
          (exampleB_null_not_hasFiniteCluster ℓ)
        rw [← Measure.real, ← heq]
        exact exampleB_fin_cluster_event_real ℓ a
      rw [hPA, hraw]
      ring
    have hρ_nonneg : 0 ≤ exampleBRho ℓ := by dsimp [exampleBRho]; positivity
    have hρ_lt1 : exampleBRho ℓ < 1 := by
      dsimp [exampleBRho]
      exact (div_lt_one (by positivity : (0 : ℝ) < ℓ + 2)).mpr (by linarith)
    have hsum : Summable (fun a : ℕ ↦ Real.exp (lam0 * (a : ℝ)) * μ.real (s a)) := by
      have hterm_eq : ∀ a : ℕ, Real.exp (lam0 * (a : ℝ)) * μ.real (s a) =
          (1 - exampleBRho ℓ) * (exampleBRho ℓ * Real.exp lam0) ^ a := by
        intro a
        rw [hμ_piece a, mul_pow, ← Real.exp_nat_mul, mul_comm (a : ℝ) lam0]
        ring
      simp_rw [hterm_eq]
      exact (summable_geometric_of_lt_one (by positivity) hρ_exp).mul_left _
    refine ⟨hf_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_norm f).mpr ?_⟩
    have hdisj : Pairwise (Disjoint on s) := by
      intro a b hab
      rw [Function.onFun, Set.disjoint_left]
      intro w ha hb
      exact hab (ha.symm.trans hb)
    have hnonneg_g : ∀ a : ℕ, 0 ≤ Real.exp (lam0 * (a : ℝ)) * μ.real (s a) := fun a ↦
      mul_nonneg (Real.exp_nonneg _) measureReal_nonneg
    calc
      ∫⁻ w, ENNReal.ofReal ‖f w‖ ∂μ
          = ∫⁻ w in ⋃ a : ℕ, s a, ENNReal.ofReal ‖f w‖ ∂μ := by rw [huniv, Measure.restrict_univ]
      _ = ∑' a : ℕ, ∫⁻ w in s a, ENNReal.ofReal ‖f w‖ ∂μ :=
          lintegral_iUnion hs_meas hdisj _
      _ ≤ ∑' a : ℕ, ENNReal.ofReal (Real.exp (lam0 * (a : ℝ)) * μ.real (s a)) := by
          refine tsum_le_tsum fun a ↦ ?_
          calc
            ∫⁻ w in s a, ENNReal.ofReal ‖f w‖ ∂μ
                ≤ ∫⁻ _ in s a, ENNReal.ofReal (Real.exp (lam0 * (a : ℝ))) ∂μ :=
                  setLIntegral_mono measurable_const fun w hw ↦
                    ENNReal.ofReal_le_ofReal (hbound a w hw)
            _ = ENNReal.ofReal (Real.exp (lam0 * (a : ℝ))) * μ (s a) := setLIntegral_const _ _
            _ = ENNReal.ofReal (Real.exp (lam0 * (a : ℝ)) * μ.real (s a)) := by
                  rw [Measure.real, ENNReal.ofReal_mul (Real.exp_nonneg _),
                    ENNReal.ofReal_toReal (measure_ne_top μ (s a))]
      _ = ENNReal.ofReal (∑' a : ℕ, Real.exp (lam0 * (a : ℝ)) * μ.real (s a)) :=
          (ENNReal.ofReal_tsum_of_nonneg hnonneg_g hsum).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  · push Not at hlam
    refine (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hlam.le (Nat.cast_nonneg _))

/-- Single-step Markov decoupling for a cylinder `C` on coordinates `0..m` whose paths all visit
state `b` at time `m`: if row `b` of `M` is bounded entrywise by `ψ * π`, then for any measurable
event `G` on `ℕ → α`,
`P.real (C ∩ (leftShift^[m + 1]) ⁻¹' G) ≤ ψ * P.real C * P.real ((leftShift^[m + 1]) ⁻¹' G)`. -/
theorem markovChainLaw_cylinder_inter_shift_le {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (M : Matrix.rowStochastic ℝ≥0 α) (π : PMF α)
    (hinv : (Matrix.rowStochastic.toKernel M).Invariant π.toMeasure)
    (m : ℕ) {B : Set (Fin (m + 1) → α)} (hB : MeasurableSet B)
    (b : α) (hb : ∀ w : ℕ → α, (fun i : Fin (m + 1) ↦ w i.1) ∈ B → w m = b)
    {ψ : ℝ} (hψ_nonneg : 0 ≤ ψ) (hrow_le : ∀ j : α, (M.val b j : ℝ) ≤ ψ * (π j).toReal)
    {G : Set (ℕ → α)} (hG : MeasurableSet G) :
    let P := TauCeti.Probability.markovChainLaw π.toMeasure
      (Matrix.rowStochastic.toKernel M)
    let C : Set (ℕ → α) := (fun w (i : Fin (m + 1)) ↦ w i.1) ⁻¹' B
    P.real (C ∩ (leftShift^[m + 1]) ⁻¹' G) ≤
      ψ * P.real C * P.real ((leftShift^[m + 1]) ⁻¹' G) := by
  intro P C
  set κ := Matrix.rowStochastic.toKernel M
  have hshift_eq : TauCeti.Probability.shift α = leftShift := rfl
  have hC_meas : MeasurableSet C := hB.preimage (TauCeti.Probability.measurable_prefixProj (m + 1))
  have hmp : MeasurePreserving leftShift P P := by
    rw [← hshift_eq]
    exact hinv.measurePreserving_shift_markovChainLaw
  have hiter_eq : (leftShift^[m + 1]) ⁻¹' G =
      (TauCeti.Probability.shift α)^[m] ⁻¹' (TauCeti.Probability.shift α ⁻¹' G) := by
    rw [hshift_eq, Function.iterate_succ', Set.preimage_comp]
  have hG_shift_meas : MeasurableSet (TauCeti.Probability.shift α ⁻¹' G) :=
    hG.preimage TauCeti.Probability.measurable_shift
  have hmap_eval : (P.restrict C).map (fun w : ℕ → α ↦ w m) = (P C) • Measure.dirac b := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply (measurable_pi_apply m) hS,
      Measure.restrict_apply (hS.preimage (measurable_pi_apply m)),
      smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
    by_cases hbS : b ∈ S
    · have hinter : (fun w : ℕ → α ↦ w m) ⁻¹' S ∩ C = C := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_preimage, and_iff_right_iff_imp]
        intro hwC
        rw [hb w hwC]
        exact hbS
      rw [hinter, Set.indicator_of_mem hbS, Pi.one_apply, mul_one]
    · have hinter : (fun w : ℕ → α ↦ w m) ⁻¹' S ∩ C = ∅ := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
        intro hwS hwC
        exact hbS (hb w hwC ▸ hwS)
      rw [hinter, measure_empty, Set.indicator_of_notMem hbS, mul_zero]
  have hstep1 : P (C ∩ (leftShift^[m + 1]) ⁻¹' G) =
      P C * (TauCeti.Probability.markovChainLaw (κ b) κ) G := by
    calc
      P (C ∩ (leftShift^[m + 1]) ⁻¹' G)
          = (P.restrict C) ((TauCeti.Probability.shift α)^[m] ⁻¹'
              (TauCeti.Probability.shift α ⁻¹' G)) := by
            rw [hiter_eq, Measure.restrict_apply' hC_meas, Set.inter_comm]
      _ = ((P.restrict C).map (TauCeti.Probability.shift α)^[m])
            (TauCeti.Probability.shift α ⁻¹' G) :=
            (Measure.map_apply (TauCeti.Probability.measurable_shift_iterate m) hG_shift_meas).symm
      _ = (TauCeti.Probability.markovChainLaw ((P.restrict C).map fun w ↦ w m) κ)
            (TauCeti.Probability.shift α ⁻¹' G) := by
            rw [Measure.markovChainLaw_restrict_map_shift_iterate
              (ν := π.toMeasure) (κ := κ) m hB]
      _ = (TauCeti.Probability.markovChainLaw ((P C) • Measure.dirac b) κ)
            (TauCeti.Probability.shift α ⁻¹' G) := by rw [hmap_eval]
      _ = P C * (TauCeti.Probability.markovChainLaw (Measure.dirac b) κ)
            (TauCeti.Probability.shift α ⁻¹' G) := by
            rw [Measure.markovChainLaw_eq_comp, Measure.markovChainLaw_eq_comp,
              Measure.bind_apply hG_shift_meas κ.markovChainKernel.aemeasurable,
              Measure.bind_apply hG_shift_meas κ.markovChainKernel.aemeasurable,
              lintegral_smul_measure, smul_eq_mul]
      _ = P C * ((TauCeti.Probability.markovChainLaw (Measure.dirac b) κ).map
            (TauCeti.Probability.shift α)) G := by
            rw [Measure.map_apply TauCeti.Probability.measurable_shift hG]
      _ = P C * (TauCeti.Probability.markovChainLaw (κ b) κ) G := by
            have h1 := Measure.markovChainLaw_map_shift_iterate (Measure.dirac b) κ 1
            rw [Function.iterate_one, pow_one,
              Measure.dirac_bind (Kernel.measurable κ)] at h1
            rw [h1]
  have hdom : κ b ≤ ENNReal.ofReal ψ • π.toMeasure := by
    classical
    intro S
    have h1 : κ b S = ∑ j ∈ Finset.univ.filter (· ∈ S), κ b {j} := by
      rw [← measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun j _ ↦ measurableSet_singleton j)]
      congr 1; ext j; simp
    have h2 : π.toMeasure S = ∑ j ∈ Finset.univ.filter (· ∈ S), π.toMeasure {j} := by
      rw [← measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun j _ ↦ measurableSet_singleton j)]
      congr 1; ext j; simp
    rw [smul_apply, smul_eq_mul, h1, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Matrix.rowStochastic.toKernel_apply_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j)]
    have hj : ENNReal.ofReal (M.val b j : ℝ) ≤ ENNReal.ofReal (ψ * (π j).toReal) :=
      ENNReal.ofReal_le_ofReal (hrow_le j)
    simpa [ENNReal.ofReal_mul hψ_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top π j)] using hj
  have hstep2 : (TauCeti.Probability.markovChainLaw (κ b) κ) G ≤
      ENNReal.ofReal ψ * P ((leftShift^[m + 1]) ⁻¹' G) := by
    calc
      (TauCeti.Probability.markovChainLaw (κ b) κ) G
          = ∫⁻ y, κ.markovChainKernel y G ∂(κ b) := by
            rw [Measure.markovChainLaw_eq_comp,
              Measure.bind_apply hG κ.markovChainKernel.aemeasurable]
      _ ≤ ∫⁻ y, κ.markovChainKernel y G ∂(ENNReal.ofReal ψ • π.toMeasure) :=
            lintegral_mono' hdom le_rfl
      _ = ENNReal.ofReal ψ * (TauCeti.Probability.markovChainLaw π.toMeasure κ) G := by
            rw [lintegral_smul_measure, smul_eq_mul, Measure.markovChainLaw_eq_comp,
              Measure.bind_apply hG κ.markovChainKernel.aemeasurable]
      _ = ENNReal.ofReal ψ * P ((leftShift^[m + 1]) ⁻¹' G) := by
            rw [(hmp.iterate (m + 1)).measure_preimage hG.nullMeasurableSet]
  have hbound_e : P (C ∩ (leftShift^[m + 1]) ⁻¹' G) ≤
      ENNReal.ofReal ψ * P C * P ((leftShift^[m + 1]) ⁻¹' G) := by
    calc
      P (C ∩ (leftShift^[m + 1]) ⁻¹' G)
          = P C * (TauCeti.Probability.markovChainLaw (κ b) κ) G := hstep1
      _ ≤ P C * (ENNReal.ofReal ψ * P ((leftShift^[m + 1]) ⁻¹' G)) :=
            mul_le_mul_of_nonneg_left hstep2 (zero_le (a := P C))
      _ = ENNReal.ofReal ψ * P C * P ((leftShift^[m + 1]) ⁻¹' G) := by ring
  have hfin : ENNReal.ofReal ψ * P C * P ((leftShift^[m + 1]) ⁻¹' G) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (measure_ne_top _ _)
  have hreal := ENNReal.toReal_mono hfin hbound_e
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hψ_nonneg] at hreal
  exact hreal

/-- Verification of the $\Psi(1)$-process condition for Example (b) (`exampleBMarkovMeasure ℓ`)
with $\Psi(1) = 2 (\ell + 1) / (\ell + 2)$. -/
theorem exampleB_isPsiProcess (ℓ : ℕ) :
    IsPsiProcess (exampleBMarkovMeasure ℓ) (exampleBTarget ℓ) 1
      (2 * (ℓ + 1 : ℝ) / (ℓ + 2 : ℝ)) := by
  set P := exampleBMarkovMeasure ℓ
  set A := exampleBTarget ℓ
  set star := Fin.last (ℓ + 1)
  set ψ : ℝ := 2 * (ℓ + 1 : ℝ) / (ℓ + 2 : ℝ)
  have hψ_pos : 0 < ψ := by dsimp [ψ]; positivity
  have hψ_ge1 : 1 ≤ ψ := by
    dsimp [ψ]
    rw [one_le_div (by positivity : (0 : ℝ) < ℓ + 2)]
    linarith
  refine ⟨hψ_pos, fun n a r s ↦ ?_⟩
  by_cases hra : r = a
  · subst hra
    set E : Set (ℕ → Fin (ℓ + 2)) :=
      A ∩ {w | clusterEnd A 1 w = r} ∩ {w | countRange A 1 r w = r}
    set E_fin : Set (ℕ → Fin (ℓ + 2)) :=
      A ∩ {w | HasFiniteCluster A 1 w ∧ clusterEnd A 1 w = r}
    have hE_eq : P.real E = P.real E_fin := by
      symm
      refine measureReal_eq_of_diff_null P ?_ ?_ (exampleB_null_not_hasFiniteCluster ℓ)
      · rintro w ⟨hwA, hfin, hce⟩
        have hres := residualClusterSize_q_one_of_clusterEnd star hwA hfin hce
        rw [residualClusterSize_def] at hres
        change countRange A 1 (clusterEnd A 1 w) w = r at hres
        rw [hce] at hres
        exact ⟨⟨hwA, hce⟩, hres⟩
      · rintro w ⟨⟨⟨hwA, hce⟩, _⟩, hnot⟩
        exact ⟨hwA, fun hfin ↦ hnot ⟨hwA, hfin, hce⟩⟩
    by_cases hn : n ≤ r + 2
    · set F : Set (ℕ → Fin (ℓ + 2)) := {w | countRange A (r + 2) (n - 1) w = s}
      have hcr0 : ∀ w : ℕ → Fin (ℓ + 2), countRange A (r + 2) (n - 1) w = 0 := fun w ↦
        countRange_eq_zero_of_gt A (by omega) w
      by_cases hs0 : s = 0
      · subst hs0
        have hF_univ : F = Set.univ := by ext w; simp [F, hcr0 w]
        have hP_univ : P.real Set.univ = 1 := by simp [Measure.real]
        rw [hF_univ, Set.inter_univ, hP_univ, mul_one]
        exact le_mul_of_one_le_left measureReal_nonneg hψ_ge1
      · have hF_empty : F = ∅ := by ext w; simp [F, hcr0 w, Ne.symm hs0]
        rw [hF_empty, Set.inter_empty, measureReal_empty]
        positivity
    · push Not at hn
      set F : Set (ℕ → Fin (ℓ + 2)) := {w | countRange A (r + 2) (n - 1) w = s}
      set G : Set (ℕ → Fin (ℓ + 2)) := {u | countRange A 0 (n - 1 - (r + 2)) u = s}
      have hF_eq : F = (leftShift^[r + 2]) ⁻¹' G := by
        ext w
        simp only [F, G, Set.mem_ofPred_eq, Set.mem_preimage]
        rw [countRange_leftShift_iterate A (r + 2) 0 (n - 1 - (r + 2)) w]
        have heq1 : 0 + (r + 2) = r + 2 := Nat.zero_add _
        have heq2 : n - 1 - (r + 2) + (r + 2) = n - 1 := by omega
        rw [heq1, heq2]
      have hG_meas : MeasurableSet G :=
        measurableSet_eq_fun
          (measurable_countRange (measurableSet_exampleBTarget ℓ) 0 (n - 1 - (r + 2)))
          measurable_const
      set cylB : Fin (ℓ + 2) → Set (ℕ → Fin (ℓ + 2)) := fun b ↦
        {w | ∀ i : Fin (r + 2), w i.1 = if (i : ℕ) ≤ r then star else b}
      have hevent_eq : E_fin = ⋃ b ∈ Finset.univ.erase star, cylB b := by
        ext w
        simp only [E_fin, A, exampleBTarget, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, cylB]
        constructor
        · rintro ⟨hw0, hfin, ha_eq⟩
          obtain ⟨hall, ha1_ne⟩ := (clusterEnd_q_one_eq_iff star hw0 r).mp ⟨hfin, ha_eq⟩
          refine ⟨w (r + 1), ha1_ne, fun i ↦ ?_⟩
          split_ifs with hle
          · exact hall i.1 hle
          · have hi_eq : (i : ℕ) = r + 1 := by omega
            rw [hi_eq]
        · rintro ⟨b, hb_ne, hcyl⟩
          have hw0 : w 0 = star := by simpa using hcyl ⟨0, by omega⟩
          have hall : ∀ i ≤ r, w i = star := fun i hi ↦ by
            simpa [hi] using hcyl ⟨i, by omega⟩
          have ha1 : w (r + 1) = b := by
            simpa [show ¬ (r + 1 ≤ r) by omega] using hcyl ⟨r + 1, by omega⟩
          exact ⟨hw0, (clusterEnd_q_one_eq_iff star hw0 r).mpr ⟨hall, ha1 ▸ hb_ne⟩⟩
      have hmeas_cyl : ∀ b : Fin (ℓ + 2), MeasurableSet (cylB b) := fun b ↦ by
        have heq : cylB b = ⋂ i : Fin (r + 2),
            (fun w : ℕ → Fin (ℓ + 2) ↦ w i.1) ⁻¹' {if (i : ℕ) ≤ r then star else b} := by
          ext w; simp [cylB]
        rw [heq]
        exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i.1) (measurableSet_singleton _)
      have hdisj : (Finset.univ.erase star : Set (Fin (ℓ + 2))).PairwiseDisjoint cylB := by
        intro b₁ _ b₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro w hw1 hw2
        have h1 := hw1 ⟨r + 1, by omega⟩
        have h2 := hw2 ⟨r + 1, by omega⟩
        simp only [show ¬ (r + 1 ≤ r) by omega, ↓reduceIte] at h1 h2
        exact hne (h1.symm.trans h2)
      have hLHS_eq : P.real (E ∩ F) = P.real (E_fin ∩ F) := by
        symm
        refine measureReal_eq_of_diff_null P ?_ ?_ (exampleB_null_not_hasFiniteCluster ℓ)
        · rintro w ⟨⟨hwA, hfin, hce⟩, hF⟩
          have hres := residualClusterSize_q_one_of_clusterEnd star hwA hfin hce
          rw [residualClusterSize_def] at hres
          change countRange A 1 (clusterEnd A 1 w) w = r at hres
          rw [hce] at hres
          exact ⟨⟨⟨hwA, hce⟩, hres⟩, hF⟩
        · intro w hw
          rcases hw with ⟨⟨⟨⟨hwA, hce⟩, _⟩, hF⟩, hnot⟩
          exact ⟨hwA, fun hfin ↦ hnot ⟨⟨hwA, hfin, hce⟩, hF⟩⟩
      have hLHS_sum : P.real (E_fin ∩ F) =
          ∑ b ∈ Finset.univ.erase star, P.real (cylB b ∩ F) := by
        have hunion : E_fin ∩ F = ⋃ b ∈ Finset.univ.erase star, (cylB b ∩ F) := by
          rw [hevent_eq, Set.iUnion₂_inter]
        have hdisjF : (Finset.univ.erase star : Set (Fin (ℓ + 2))).PairwiseDisjoint
            (fun b ↦ cylB b ∩ F) := fun b₁ hb₁ b₂ hb₂ hne ↦
          (hdisj hb₁ hb₂ hne).mono Set.inter_subset_left Set.inter_subset_left
        have hF_meas : MeasurableSet F := by
          rw [hF_eq]
          exact hG_meas.preimage (TauCeti.Probability.measurable_shift_iterate (r + 2))
        rw [hunion, Measure.real,
          measure_biUnion_finset hdisjF (fun b _ ↦ (hmeas_cyl b).inter hF_meas),
          ENNReal.toReal_sum (fun b _ ↦ measure_ne_top P _)]
        rfl
      have hE_fin_sum : P.real E_fin = ∑ b ∈ Finset.univ.erase star, P.real (cylB b) := by
        rw [hevent_eq, Measure.real,
          measure_biUnion_finset hdisj (fun b _ ↦ hmeas_cyl b),
          ENNReal.toReal_sum (fun b _ ↦ measure_ne_top P _)]
        rfl
      have hinv := invariant_toKernel_of_vecMul
        (perturbedMarkovMatrix (exampleBBaseDist ℓ) (exampleBRho ℓ))
        (exampleB_matrix_nonneg ℓ) (exampleB_matrix_row_sum ℓ)
        (perturbedMarkovStationary (exampleBBaseDist ℓ) (exampleBRho ℓ))
        (exampleB_stationary_nonneg ℓ) (exampleB_stationary_sum_one ℓ)
        (exampleB_stationary_invariant ℓ)
      have hterm_le : ∀ b ∈ Finset.univ.erase star,
          P.real (cylB b ∩ F) ≤ ψ * P.real (cylB b) * P.real F := by
        intro b hb
        have hb_ne : b ≠ star := (Finset.mem_erase.mp hb).1
        set B_set : Set (Fin (r + 2) → Fin (ℓ + 2)) :=
          {v | ∀ i : Fin (r + 2), v i = if (i : ℕ) ≤ r then star else b}
        have hB_meas : MeasurableSet B_set := MeasurableSet.of_discrete
        have hcyl_pre : cylB b = (fun w (i : Fin (r + 2)) ↦ w i.1) ⁻¹' B_set := rfl
        have hb_end : ∀ w : ℕ → Fin (ℓ + 2),
            (fun i : Fin (r + 2) ↦ w i.1) ∈ B_set → w (r + 1) = b := by
          intro w hw
          have h := hw ⟨r + 1, by omega⟩
          simpa [show ¬ (r + 1 ≤ r) by omega] using h
        have hrow_le : ∀ j : Fin (ℓ + 2),
            ((exampleBStochastic ℓ).val b j : ℝ) ≤ ψ * ((exampleBPMF ℓ) j).toReal := by
          intro j
          rw [exampleBStochastic, toNNRealRowStochastic_val_apply,
            perturbedMarkovMatrix_apply_ne_last _ _ hb_ne, exampleBPMF, toPMF_apply_coe]
          dsimp [exampleBBaseDist, ψ]
          by_cases hj : j = star
          · subst hj
            rw [perturbedMarkovStationary_last]
            dsimp [exampleBBaseDist, exampleBRho]
            have hℓ : (0 : ℝ) < ℓ + 2 := by positivity
            have hstat_half : (1 / (ℓ + 2 : ℝ)) /
                (1 - (ℓ + 1 : ℝ) / (ℓ + 2 : ℝ) + 1 / (ℓ + 2 : ℝ)) = 1 / 2 := by
              field_simp [hℓ.ne']; ring
            rw [hstat_half, div_le_iff₀ hℓ]
            nlinarith
          · rw [perturbedMarkovStationary_ne_last _ _ hj]
            dsimp [exampleBBaseDist, exampleBRho]
            have hℓ : (0 : ℝ) < ℓ + 2 := by positivity
            have hℓ1 : (0 : ℝ) < ℓ + 1 := by positivity
            have hℓ2m1 : (ℓ : ℝ) + 2 - 1 ≠ 0 := by linarith
            have hstat_ne : (1 / (ℓ + 2 : ℝ)) * (1 - (ℓ + 1 : ℝ) / (ℓ + 2 : ℝ)) /
                ((1 - 1 / (ℓ + 2 : ℝ)) *
                  (1 - (ℓ + 1 : ℝ) / (ℓ + 2 : ℝ) + 1 / (ℓ + 2 : ℝ))) =
                1 / (2 * (ℓ + 1 : ℝ)) := by
              field_simp [hℓ.ne', hℓ1.ne', hℓ2m1]; ring
            rw [hstat_ne]
            have hprod : 2 * (ℓ + 1 : ℝ) / (ℓ + 2 : ℝ) * (1 / (2 * (ℓ + 1 : ℝ))) =
                1 / (ℓ + 2 : ℝ) := by
              field_simp [hℓ.ne', hℓ1.ne']
            linarith
        have hdec := markovChainLaw_cylinder_inter_shift_le (exampleBStochastic ℓ) (exampleBPMF ℓ)
          hinv (r + 1) hB_meas b hb_end hψ_pos.le hrow_le hG_meas
        dsimp only at hdec
        rw [← hcyl_pre, ← hF_eq] at hdec
        exact hdec
      rw [hLHS_eq, hLHS_sum, hE_eq, hE_fin_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_le_sum hterm_le
  · have hE0 : P.real (A ∩ {w | clusterEnd A 1 w = a} ∩ {w | countRange A 1 a w = r}) = 0 := by
      have hsub : A ∩ {w | clusterEnd A 1 w = a} ∩ {w | countRange A 1 a w = r} ⊆
          A ∩ {w | ¬ HasFiniteCluster A 1 w} := by
        intro w ⟨⟨hwA, hce⟩, hcr⟩
        refine ⟨hwA, fun hfin ↦ hra ?_⟩
        have hres := residualClusterSize_q_one_of_clusterEnd star hwA hfin hce
        rw [residualClusterSize_def] at hres
        change countRange A 1 (clusterEnd A 1 w) w = a at hres
        rw [hce] at hres
        exact hcr.symm.trans hres
      have hnull : P (A ∩ {w | clusterEnd A 1 w = a} ∩ {w | countRange A 1 a w = r}) = 0 :=
        measure_mono_null hsub (exampleB_null_not_hasFiniteCluster ℓ)
      rw [Measure.real, hnull, ENNReal.toReal_zero]
    rw [hE0, mul_zero, zero_mul]
    exact (measureReal_mono Set.inter_subset_left (measure_ne_top P _)).trans_eq hE0

private lemma exampleB_meanResidualCluster (ℓ : ℕ) :
    meanResidualCluster (exampleBMarkovMeasure ℓ) (exampleBTarget ℓ) 1 =
      exampleBRho ℓ / (1 - exampleBRho ℓ) := by
  set P := exampleBMarkovMeasure ℓ
  set A := exampleBTarget ℓ
  set μ := P[|A]
  set star := Fin.last (ℓ + 1)
  have hA : MeasurableSet A := measurableSet_exampleBTarget ℓ
  have hA_ne : P A ≠ 0 := by
    intro h0
    have hr := exampleBMarkovMeasure_target_real ℓ
    rw [Measure.real, h0, ENNReal.toReal_zero] at hr
    linarith
  have : IsProbabilityMeasure μ := cond_isProbabilityMeasure hA_ne
  have hρ_pos : 0 < exampleBRho ℓ := by dsimp [exampleBRho]; positivity
  have hρ_lt1 : exampleBRho ℓ < 1 := by
    dsimp [exampleBRho]
    exact (div_lt_one (by positivity : (0 : ℝ) < ℓ + 2)).mpr (by linarith)
  have hlog_pos : 0 < -Real.log (exampleBRho ℓ) :=
    neg_pos.mpr (Real.log_neg hρ_pos hρ_lt1)
  have hhalf_lt : (-Real.log (exampleBRho ℓ)) / 2 < -Real.log (exampleBRho ℓ) := by linarith
  have hρ_exp : exampleBRho ℓ * Real.exp ((-Real.log (exampleBRho ℓ)) / 2) < 1 := by
    have hexp_lt : Real.exp ((-Real.log (exampleBRho ℓ)) / 2) < (exampleBRho ℓ)⁻¹ := by
      calc
        Real.exp ((-Real.log (exampleBRho ℓ)) / 2)
            < Real.exp (-Real.log (exampleBRho ℓ)) := Real.exp_lt_exp.mpr hhalf_lt
        _ = (Real.exp (Real.log (exampleBRho ℓ)))⁻¹ := Real.exp_neg _
        _ = (exampleBRho ℓ)⁻¹ := by rw [Real.exp_log hρ_pos]
    calc
      exampleBRho ℓ * Real.exp ((-Real.log (exampleBRho ℓ)) / 2)
          < exampleBRho ℓ * (exampleBRho ℓ)⁻¹ :=
            mul_lt_mul_of_pos_left hexp_lt hρ_pos
      _ = 1 := mul_inv_cancel₀ hρ_pos.ne'
  have hint_exp := exampleB_integrable_exp ℓ hρ_exp
  have hf_meas : Measurable (fun w ↦ (residualClusterSize A 1 w : ℝ)) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_residualClusterSize hA 1)
  have hint_lin : Integrable (fun w ↦ (residualClusterSize A 1 w : ℝ)) μ := by
    set c : ℝ := (-Real.log (exampleBRho ℓ)) / 2
    have hc_pos : 0 < c := by dsimp [c]; linarith
    refine (hint_exp.const_mul c⁻¹).mono' hf_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hle : c * (residualClusterSize A 1 w : ℝ) ≤
        Real.exp (c * (residualClusterSize A 1 w : ℝ)) := by
      linarith [Real.add_one_le_exp (c * (residualClusterSize A 1 w : ℝ))]
    calc
      (residualClusterSize A 1 w : ℝ)
          = c⁻¹ * (c * (residualClusterSize A 1 w : ℝ)) := by
            field_simp [hc_pos.ne']
      _ ≤ c⁻¹ * Real.exp (c * (residualClusterSize A 1 w : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc_pos.le)
  set s : ℕ → Set (ℕ → Fin (ℓ + 2)) := fun a ↦ {w | clusterEnd A 1 w = a}
  have hs_meas : ∀ a : ℕ, MeasurableSet (s a) := fun a ↦
    measurableSet_eq_fun (measurable_clusterEnd hA 1) measurable_const
  have huniv : (⋃ a : ℕ, s a) = Set.univ := by ext w; simp [s]
  have hdisj : Pairwise (Disjoint on s) := by
    intro a b hab
    rw [Function.onFun, Set.disjoint_left]
    intro w ha hb
    exact hab (ha.symm.trans hb)
  have hμ_piece : ∀ a : ℕ, μ.real (s a) = (1 - exampleBRho ℓ) * (exampleBRho ℓ) ^ a := by
    intro a
    rw [Measure.real, ProbabilityTheory.cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv]
    have hPA : (P A).toReal = 1 / 2 := exampleBMarkovMeasure_target_real ℓ
    have hraw : (P (A ∩ s a)).toReal = (1 / 2) * (exampleBRho ℓ) ^ a * (1 - exampleBRho ℓ) := by
      have heq := measureReal_eq_of_diff_null P
        (S₁ := A ∩ {w | HasFiniteCluster A 1 w ∧ clusterEnd A 1 w = a})
        (S₂ := A ∩ s a)
        (N := A ∩ {w | ¬ HasFiniteCluster A 1 w})
        (fun w ⟨hwA, _, hca⟩ ↦ ⟨hwA, hca⟩)
        (fun w ⟨⟨hwA, hca⟩, hnot⟩ ↦ ⟨hwA, fun hfin ↦ hnot ⟨hwA, hfin, hca⟩⟩)
        (exampleB_null_not_hasFiniteCluster ℓ)
      rw [← Measure.real, ← heq]
      exact exampleB_fin_cluster_event_real ℓ a
    rw [hPA, hraw]
    ring
  have hbad_null : μ {w | ¬ (w ∈ A ∧ HasFiniteCluster A 1 w)} = 0 := by
    rw [ProbabilityTheory.cond_apply hA]
    have hsub : A ∩ {w | ¬ (w ∈ A ∧ HasFiniteCluster A 1 w)} ⊆
        A ∩ {w | ¬ HasFiniteCluster A 1 w} := by
      intro w ⟨hwA, hnot⟩
      exact ⟨hwA, fun hfin ↦ hnot ⟨hwA, hfin⟩⟩
    rw [measure_mono_null hsub (exampleB_null_not_hasFiniteCluster ℓ), mul_zero]
  have hpiece_int : ∀ a : ℕ,
      ∫ w in s a, (residualClusterSize A 1 w : ℝ) ∂μ =
        (1 - exampleBRho ℓ) * (exampleBRho ℓ) ^ a * (a : ℝ) := by
    intro a
    have hae : (fun w ↦ (residualClusterSize A 1 w : ℝ)) =ᶠ[ae (μ.restrict (s a))]
        fun _ ↦ (a : ℝ) := by
      rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' (hs_meas a)]
      refine measure_mono_null ?_ hbad_null
      intro w ⟨hneq, hce⟩ ⟨hwA, hfin⟩
      apply hneq
      exact congrArg Nat.cast (residualClusterSize_q_one_of_clusterEnd star hwA hfin hce)
    rw [integral_congr_ae hae, integral_const, Measure.real,
      Measure.restrict_apply' (hs_meas a), Set.univ_inter, smul_eq_mul]
    have hμa : (μ (s a)).toReal = (1 - exampleBRho ℓ) * (exampleBRho ℓ) ^ a := hμ_piece a
    rw [hμa]
  rw [meanResidualCluster_def, ← Measure.restrict_univ (μ := P[|A]), ← huniv,
    integral_iUnion hs_meas hdisj hint_lin.integrableOn]
  simp_rw [hpiece_int]
  exact geom_residual_mean hρ_pos.le hρ_lt1

/-- **End-to-end intended-domain instantiation of `teoQ` and `teoR`**: on the stationary ergodic
Markov chain `exampleBMarkovMeasure ℓ` of Example (b) (`q = 1`, `p = 1 / 2`,
`Ψ(1) = 2 (ℓ + 1) / (ℓ + 2)`, `p* = (ℓ + 1) / (ℓ + 2)`), for every deviation `ε` satisfying
`p* - p < ε` and `ε ≤ 2 * p*`, both the quartic bound `teoQ` (`teoQ_q_one`) and the explicit
cubic/sub-Gaussian/sub-exponential chain `teoR` hold unconditionally. -/
theorem exampleB_teoQ_teoR (ℓ : ℕ) {eps : ℝ}
    (heps_gt : (ℓ + 1 : ℝ) / (ℓ + 2 : ℝ) - 1 / 2 < eps)
    (heps_le : eps ≤ 2 * ((ℓ + 1 : ℝ) / (ℓ + 2 : ℝ))) (n : ℕ) :
    let P := exampleBMarkovMeasure ℓ
    let A := exampleBTarget ℓ
    let ψ : ℝ := 2 * (ℓ + 1 : ℝ) / (ℓ + 2 : ℝ)
    let p : ℝ := P.real A
    let pStar : ℝ := ψ * p
    let epsEff : ℝ := eps - (pStar - p)
    let mu1 : ℝ := meanResidualCluster P A 1
    let lam0 : ℝ := lambdaZero epsEff pStar mu1
    let theta0 : ℝ := thetaParam lam0
    let kappa0 : ℝ := kappaZero P A 1 lam0
    let kappa1 : ℝ := kappaOne P A 1 lam0
    let lq : ℝ := lambdaQ epsEff pStar theta0 mu1 kappa0
    let lr : ℝ := lambdaR epsEff pStar theta0 kappa1
    let rad : ℝ :=
      Real.sqrt ((pStar * (theta0 + kappa1)) ^ 2 + 3 * theta0 * kappa1 * pStar * epsEff)
    Ergodic leftShift P ∧
      P.real {w | (p + eps) * (n : ℝ) ≤ (countPrefix A n w : ℝ)} ≤
        Real.exp (quarticQ epsEff pStar theta0 mu1 kappa0 lq * (n : ℝ)) ∧
      quarticQ epsEff pStar theta0 mu1 kappa0 lq ≤ cubicR epsEff pStar theta0 kappa1 lr ∧
      cubicR epsEff pStar theta0 kappa1 lr ≤
        -(epsEff ^ 2 / (2 * (rad + pStar * (theta0 + kappa1)))) ∧
      -(epsEff ^ 2 / (2 * (rad + pStar * (theta0 + kappa1)))) ≤
        -(epsEff ^ 2 / (4 * rad)) ∧
      -(epsEff ^ 2 / (4 * rad)) ≤
        -(epsEff ^ 2 / (4 * pStar * (theta0 + kappa1) *
          Real.sqrt (1 + 3 * epsEff / (4 * pStar)))) := by
  intro P A ψ p pStar epsEff mu1 lam0 theta0 kappa0 kappa1 lq lr rad
  have hstat : MeasurePreserving leftShift P P :=
    (exampleBMarkovMeasure_ergodic ℓ).toMeasurePreserving
  have hA : MeasurableSet A := measurableSet_exampleBTarget ℓ
  have hp : p = 1 / 2 := exampleBMarkovMeasure_target_real ℓ
  have hApos : 0 < P.real A := by change 0 < p; rw [hp]; norm_num
  have hpsi := exampleB_isPsiProcess ℓ
  have hfin := exampleB_hasFiniteCluster ℓ
  have hpStar_eq : pStar = (ℓ + 1 : ℝ) / (ℓ + 2 : ℝ) := by
    dsimp [pStar, ψ]
    rw [hp]
    ring
  have hepsEff_pos : 0 < epsEff := by
    dsimp [epsEff]
    rw [hpStar_eq, hp]
    linarith
  have hpStar_pos : 0 < pStar := by rw [hpStar_eq]; positivity
  have hepsEff_le : epsEff ≤ 2 * pStar := by
    dsimp [epsEff]
    have hdiff : 0 ≤ pStar - p := by
      rw [hpStar_eq, hp]
      have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
      rw [sub_nonneg, div_le_div_iff₀ zero_lt_two (by positivity)]
      linarith
    have heps_le' : eps ≤ 2 * pStar := by rw [hpStar_eq]; exact heps_le
    linarith
  have hρ_pos : 0 < exampleBRho ℓ := by dsimp [exampleBRho]; positivity
  have hρ_lt1 : exampleBRho ℓ < 1 := by
    dsimp [exampleBRho]
    exact (div_lt_one (by positivity : (0 : ℝ) < ℓ + 2)).mpr (by linarith)
  have happ := perturbedMarkov_applicability hρ_pos hρ_lt1 hpStar_pos hepsEff_pos hepsEff_le
  have hmu1_eq : mu1 = exampleBRho ℓ / (1 - exampleBRho ℓ) :=
    exampleB_meanResidualCluster ℓ
  have hlam0_eq : lam0 = (epsEff / pStar) * ((1 - exampleBRho ℓ) / (1 + exampleBRho ℓ)) := by
    dsimp [lam0]
    rw [lambdaZero_def, hmu1_eq]
    have h1 : 1 - exampleBRho ℓ ≠ 0 := by linarith
    have h2 : 1 + exampleBRho ℓ ≠ 0 := by linarith
    have hpS : pStar ≠ 0 := hpStar_pos.ne'
    field_simp [h1, h2, hpS]
    ring
  have hlam0_lt : lam0 < -Real.log (exampleBRho ℓ) := by
    rw [hlam0_eq]
    exact happ.1
  have hρ_exp_lam0 : exampleBRho ℓ * Real.exp lam0 < 1 := by
    have hexp_lt : Real.exp lam0 < (exampleBRho ℓ)⁻¹ := by
      calc
        Real.exp lam0 < Real.exp (-Real.log (exampleBRho ℓ)) := Real.exp_lt_exp.mpr hlam0_lt
        _ = (Real.exp (Real.log (exampleBRho ℓ)))⁻¹ := Real.exp_neg _
        _ = (exampleBRho ℓ)⁻¹ := by rw [Real.exp_log hρ_pos]
    calc
      exampleBRho ℓ * Real.exp lam0 < exampleBRho ℓ * (exampleBRho ℓ)⁻¹ :=
        mul_lt_mul_of_pos_left hexp_lt hρ_pos
      _ = 1 := mul_inv_cancel₀ hρ_pos.ne'
  have hint0 := exampleB_integrable_exp ℓ hρ_exp_lam0
  refine ⟨exampleBMarkovMeasure_ergodic ℓ, ?_, ?_⟩
  · exact teoQ_q_one hstat hA hApos hpsi hfin hepsEff_pos hint0 n
  · exact teoR hA hApos 1 hpsi.1 hepsEff_pos hint0

end Papers.arxiv_2512_10085
