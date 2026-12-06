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
import TauCeti.Probability.Kernel.Matrix.Invariance
import TauCeti.Probability.MarkovChain.Stationary
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Path-Space Markov-Chain Counterexamples for Statement Errata

Machine-checked path-space counterexamples documenting two statement discrepancies in Miguel Abadi,
*Large Deviation inequalities for sums of positive correlated variables with clustering*
(`arXiv:2512.10085v1`, `2021-06-25.tex`):

1. **Random stopping time in the denominator of $\Psi(q)$ (`README.md#formalization-notes`, item
   1)**:
   `Papers.arxiv_2512_10085.literal_psi_def_counterexample` constructs the stationary 2-state
   symmetric i.i.d. Bernoulli($1/2$) Markov chain on `ℕ → Fin 2` with target event
   $A = \{w \mid w_0 = 1\}$ (`p = 1/2`, `q = 1`), showing that the fixed-endpoint condition
   `IsPsiProcess P A 1 1` holds with $\Psi(1) = 1$, whereas the literal printed formula
   `IsPsiProcessLiteral P A 1 1` fails at $n = 3, r = 0, s = 1$.
2. **Necessity of the linear drift shift $\tilde{\epsilon} = \epsilon - (p^* - p)$ when
   $\Psi(q) > 1$ (`README.md#formalization-notes`, item 2)**:
   `Papers.arxiv_2512_10085.teoQ_teoR_unshifted_eps_counterexample` constructs a stationary
   ergodic 3-state doubly-stochastic Markov chain on `ℕ → Fin 3` with $\Psi(1) = 2997/1000 > 1$
   and $p^* = 999/1000$, showing that omitting the shift $p^* - p$ produces exponential bounds
   $\exp(Q(\epsilon, \lambda_Q) n)$ and $\exp(R(\epsilon, \lambda_R) n)$ strictly smaller than
   the true tail probability $\mathbb{P}(N_n \ge (p + \epsilon) n)$ at $\epsilon = 1/6, n = 1000$.

## Source correspondence

- Section 2.2 (`2021-06-25.tex`, line 290): `literal_psi_def_counterexample`.
- Section 3.1, Theorem 1 (`2021-06-25.tex`, line 355), Theorem 2 (`line 393`), and Section 4.2
  (`line 966`): `teoQ_teoR_unshifted_eps_counterexample`.
-/

public section

namespace Papers.arxiv_2512_10085

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators ENNReal NNReal Matrix ProbabilityTheory

/-! ### Private finite-state Markov chain and `q = 1` cluster helpers -/

section Helpers

private noncomputable def toStochMat {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (hnonneg : ∀ a b, 0 ≤ M a b) (hrow : ∀ a, ∑ b, M a b = 1) :
    Matrix.rowStochastic ℝ≥0 α :=
  ⟨Matrix.of fun a b ↦ ⟨M a b, hnonneg a b⟩,
    Matrix.mem_rowStochastic_iff_sum.mpr
      ⟨fun a b ↦ (⟨M a b, hnonneg a b⟩ : ℝ≥0).2, fun a ↦ by ext; push_cast; exact hrow a⟩⟩

private noncomputable def toStatePMF {α : Type*} [Fintype α] (π : α → ℝ)
    (hnonneg : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (π a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hnonneg a), hsum, ENNReal.ofReal_one])

@[simp]
private lemma toStatePMF_apply_coe {α : Type*} [Fintype α] (π : α → ℝ)
    (hnonneg : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1) (a : α) :
    ((toStatePMF π hnonneg hsum) a).toReal = π a := by
  simp [toStatePMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hnonneg a)]

private theorem invariant_toKernel_of_vecMul_aux {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (M : Matrix α α ℝ) (hnonneg : ∀ a b, 0 ≤ M a b) (hrow : ∀ a, ∑ b, M a b = 1)
    (π : α → ℝ) (hπ_nonneg : ∀ a, 0 ≤ π a) (hπ_sum : ∑ a, π a = 1)
    (hinv : π ᵥ* M = π) :
    (Matrix.rowStochastic.toKernel (toStochMat M hnonneg hrow)).Invariant
      (toStatePMF π hπ_nonneg hπ_sum).toMeasure := by
  rw [Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  ext b; have hb := congrFun hinv b
  simp only [Matrix.vecMul, dotProduct] at hb ⊢
  push_cast
  simp only [toStatePMF, PMF.ofFintype_apply, toStochMat, ENNReal.toReal_ofReal (hπ_nonneg _)]
  exact hb

private lemma shift_iterate_preimage_eq_aux {α : Type*} {s : Set (ℕ → α)}
    (hs_shift : leftShift ⁻¹' s = s) (m : ℕ) :
    (TauCeti.Probability.shift α)^[m] ⁻¹' s = s := by
  change leftShift^[m] ⁻¹' s = s
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hs_shift]

private theorem ergodic_of_pow_pos_aux {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (M : Matrix.rowStochastic ℝ≥0 α) (π : PMF α)
    (hinv : (Matrix.rowStochastic.toKernel M).Invariant π.toMeasure)
    {k : ℕ} (hpos : ∀ a b : α, 0 < (M.val ^ k) a b) :
    Ergodic leftShift (TauCeti.Probability.markovChainLaw π.toMeasure
      (Matrix.rowStochastic.toKernel M)) := by
  set κ := Matrix.rowStochastic.toKernel M
  set P := TauCeti.Probability.markovChainLaw π.toMeasure κ
  refine Ergodic.of_preimage_eq hinv.measurePreserving_shift_markovChainLaw fun s hs hs_shift ↦ ?_
  have hs_iter : ∀ m : ℕ, (TauCeti.Probability.shift α)^[m] ⁻¹' s = s :=
    shift_iterate_preimage_eq_aux hs_shift
  set ψe : α → ℝ≥0∞ := fun x ↦ κ.markovChainKernel x s
  set ψ : α → ℝ := fun x ↦ (ψe x).toReal
  have hstep : ∀ x : α, ψ x = ∑ y : α, ψ y * ((M.val ^ k) x y : ℝ) := by
    intro x
    have heq : ψe x = ∑ y : α, ψe y * (((M.val ^ k) x y : ℝ≥0) : ℝ≥0∞) := by
      dsimp [ψe]
      calc κ.markovChainKernel x s
            = (TauCeti.Probability.markovChainLaw (Measure.dirac x) κ)
                ((TauCeti.Probability.shift α)^[k] ⁻¹' s) := by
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
        _ = ∑ y : α, ψe y * (((M.val ^ k) x y : ℝ≥0) : ℝ≥0∞) :=
              Finset.sum_congr rfl fun y _ ↦ by
                rw [Measure.dirac_bind (Kernel.measurable _), ← Matrix.rowStochastic.toKernel_pow,
                  Matrix.rowStochastic.toKernel_apply_singleton]; rfl
    have hreal := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_sum fun y _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.coe_ne_top]
      at hreal
    simpa [ψ, ψe, ENNReal.toReal_mul, ENNReal.coe_toReal] using hreal
  obtain ⟨x₀, _, hx₀_max⟩ := Finset.exists_max_image Finset.univ ψ Finset.univ_nonempty
  have hrow_k : ∑ y : α, ((M.val ^ k) x₀ y : ℝ) = 1 := by
    exact_mod_cast Matrix.sum_row_of_mem_rowStochastic (M ^ k).property x₀
  have hconst_r : ∀ y : α, ψ y = ψ x₀ := by
    intro y
    have hsum0 : ∑ z : α, ((M.val ^ k) x₀ z : ℝ) * (ψ x₀ - ψ z) = 0 := by
      have hsplit : ∑ z : α, ((M.val ^ k) x₀ z : ℝ) * (ψ x₀ - ψ z) =
          (∑ z : α, ((M.val ^ k) x₀ z : ℝ)) * ψ x₀ - ∑ z : α, ψ z * ((M.val ^ k) x₀ z : ℝ) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun z _ ↦ by ring
      rw [hsplit, hrow_k, one_mul, ← hstep x₀, sub_self]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
        mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.mpr (hx₀_max z (Finset.mem_univ z)))).mp
      hsum0 y (Finset.mem_univ y)
    linarith [(mul_eq_zero.mp hz).resolve_left (NNReal.coe_pos.mpr (hpos x₀ y)).ne']
  set c : ℝ≥0∞ := ψe x₀
  have hconst_e : ∀ y : α, ψe y = c := fun y ↦
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (hconst_r y)
  have hPs : P s = c := by
    dsimp [P]; rw [Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hs κ.markovChainKernel.aemeasurable, lintegral_congr hconst_e,
      lintegral_const, measure_univ, mul_one]
  have hrestrict : P.restrict s = c • P := by
    refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun n ↦ ?_
    rcases n with _ | m
    · refine Measure.ext fun B _ ↦ ?_
      rcases Set.eq_empty_or_nonempty B with rfl | ⟨u, hu⟩
      · simp
      · have hB : B = Set.univ := Set.eq_univ_of_forall fun v ↦ Subsingleton.elim u v ▸ hu
        rw [hB, Measure.map_apply (TauCeti.Probability.measurable_prefixProj 0) MeasurableSet.univ,
          Measure.map_apply (TauCeti.Probability.measurable_prefixProj 0) MeasurableSet.univ]
        simp [hPs, mul_comm]
    · refine Measure.ext fun A hA ↦ ?_
      set H : Set (ℕ → α) := TauCeti.Probability.prefixProj α (m + 1) ⁻¹' A
      have hH_meas : MeasurableSet H :=
        hA.preimage (TauCeti.Probability.measurable_prefixProj (m + 1))
      rw [Measure.map_apply (TauCeti.Probability.measurable_prefixProj (m + 1)) hA,
        Measure.map_apply (TauCeti.Probability.measurable_prefixProj (m + 1)) hA,
        Measure.restrict_apply hH_meas, smul_apply, smul_eq_mul]
      calc P (H ∩ s)
            = (P.restrict H) ((TauCeti.Probability.shift α)^[m] ⁻¹' s) := by
              rw [hs_iter m, Measure.restrict_apply' hH_meas, Set.inter_comm]
        _ = ((P.restrict H).map (TauCeti.Probability.shift α)^[m]) s :=
              (Measure.map_apply (TauCeti.Probability.measurable_shift_iterate m) hs).symm
        _ = TauCeti.Probability.markovChainLaw ((P.restrict H).map fun w ↦ w m) κ s :=
              congrFun (congrArg DFunLike.coe
                (Measure.markovChainLaw_restrict_map_shift_iterate π.toMeasure κ m hA)) s
        _ = ∫⁻ y, ψe y ∂((P.restrict H).map fun w ↦ w m) := by
              rw [Measure.markovChainLaw_eq_comp,
                Measure.bind_apply hs κ.markovChainKernel.aemeasurable]
        _ = c * P H := by
              rw [lintegral_congr hconst_e, lintegral_const,
                Measure.map_apply (measurable_pi_apply m) MeasurableSet.univ,
                Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hsq : P s = P s * P s := by
    simpa [Measure.restrict_apply hs, hPs] using congrArg (fun μ : Measure (ℕ → α) ↦ μ s) hrestrict
  have hne_top : P s ≠ ⊤ := measure_ne_top P s
  have hreal_sq : (P s).toReal = (P s).toReal * (P s).toReal := by
    have := congrArg ENNReal.toReal hsq; simpa [ENNReal.toReal_mul] using this
  rcases mul_eq_zero.mp (by linarith : (P s).toReal * ((P s).toReal - 1) = 0) with h0 | h1
  · rw [ENNReal.toReal_eq_zero_iff] at h0
    exact eventuallyEmptyOrUniv_iff.2
      (Or.inr (ae_iff.mpr (by simpa using h0.resolve_right hne_top)))
  · have hP1 : P s = 1 := (ENNReal.toReal_eq_toReal_iff' hne_top ENNReal.one_ne_top).mp
      (by rw [ENNReal.toReal_one]; exact sub_eq_zero.mp h1)
    exact eventuallyEmptyOrUniv_iff.2 (Or.inl ((mem_ae_iff_prob_eq_one hs).2 hP1))

private lemma cylinder_measure_eq_aux {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α)
    (κ : Kernel α α) [IsMarkovKernel κ] (n : ℕ) (w : Fin (n + 1) → α) :
    TauCeti.Probability.markovChainLaw ν κ
      {x : ℕ → α | ∀ i : Fin (n + 1), x i.1 = w i} =
      ν {w 0} * ∏ i : Fin n, κ (w i.castSucc) {w i.succ} := by
  have hpre : {x : ℕ → α | ∀ i : Fin (n + 1), x i.1 = w i} =
      TauCeti.Probability.prefixProj α (n + 1) ⁻¹' {w} := by
    ext x; simp [TauCeti.Probability.prefixProj_apply, funext_iff]
  rw [hpre, ← Measure.map_apply (TauCeti.Probability.measurable_prefixProj (n + 1))
    (measurableSet_singleton w)]
  exact TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton ν κ n w

private lemma cylinder_measureReal_eq_aux {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (M : Matrix α α ℝ) (hnonneg : ∀ a b, 0 ≤ M a b) (hrow : ∀ a, ∑ b, M a b = 1)
    (π : α → ℝ) (hπ_nonneg : ∀ a, 0 ≤ π a) (hπ_sum : ∑ a, π a = 1)
    (n : ℕ) (w : Fin (n + 1) → α) :
    (TauCeti.Probability.markovChainLaw (toStatePMF π hπ_nonneg hπ_sum).toMeasure
      (Matrix.rowStochastic.toKernel (toStochMat M hnonneg hrow))).real
        {x : ℕ → α | ∀ i : Fin (n + 1), x i.1 = w i} =
      π (w 0) * ∏ i : Fin n, M (w i.castSucc) (w i.succ) := by
  rw [Measure.real, cylinder_measure_eq_aux, ENNReal.toReal_mul, ENNReal.toReal_prod]
  congr 1
  · simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), toStatePMF,
      PMF.ofFintype_apply, hπ_nonneg (w 0)]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal, toStochMat]
    rfl

private lemma measureReal_eq_of_diff_null_aux {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {S₁ S₂ N : Set Ω}
    (hsub : S₁ ⊆ S₂) (hdiff : S₂ \ S₁ ⊆ N) (hN : P N = 0) :
    P.real S₁ = P.real S₂ := by
  have h1 : P S₁ ≤ P S₂ := measure_mono hsub
  have h2 : P S₂ ≤ P S₁ := by
    calc P S₂ = P (S₁ ∪ (S₂ \ S₁)) := by rw [Set.union_sdiff_cancel hsub]
      _ ≤ P S₁ + P (S₂ \ S₁) := measure_union_le S₁ (S₂ \ S₁)
      _ = P S₁ := by rw [measure_mono_null hdiff hN, add_zero]
  simp [Measure.real, le_antisymm h1 h2]

private lemma clusterEnd_q_one_eq_iff_aux {α : Type*} (star : α)
    {w : ℕ → α} (hw0 : w 0 = star) (a : ℕ) :
    (HasFiniteCluster {x | x 0 = star} 1 w ∧ clusterEnd {x | x 0 = star} 1 w = a) ↔
      ((∀ i ≤ a, w i = star) ∧ w (a + 1) ≠ star) := by
  set A : Set (ℕ → α) := {x | x 0 = star}
  have hind1 : ∀ j, indEvent A j w = 1 ↔ w j = star := fun j ↦ by
    rw [indEvent_eq_one_iff]; simp [A, leftShift_iterate]
  have hind0 : ∀ j, indEvent A j w = 0 ↔ w j ≠ star := fun j ↦ by
    rw [indEvent_eq_zero_iff]; simp [A, leftShift_iterate]
  have hsing : ∀ (m : ℕ) {j}, j ∈ Finset.Icc (m + 1) (m + 1) → j = m + 1 := fun m j hj ↦ by
    simp only [Finset.mem_Icc] at hj; omega
  constructor
  · rintro ⟨hfin, ha⟩
    have hspec := clusterEnd_spec hfin; rw [ha] at hspec
    refine ⟨fun i hi ↦ ?_,
      (hind0 (a + 1)).mp (hspec.2.1 (a + 1) (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩))⟩
    induction i with
    | zero => exact hw0
    | succ k ih =>
      by_cases hstar : w (k + 1) = star
      · exact hstar
      · exfalso; exact hspec.2.2 k (by omega) ⟨(hind1 k).mpr (ih (by omega)), fun j hj ↦ by
          rw [hsing k hj]; exact (hind0 (k + 1)).mpr hstar⟩
  · rintro ⟨hall, ha1_ne⟩
    have hfin : HasFiniteCluster A 1 w := ⟨a, (hind1 a).mpr (hall a le_rfl), fun j hj ↦ by
      rw [hsing a hj]; exact (hind0 (a + 1)).mpr ha1_ne⟩
    refine ⟨hfin, ?_⟩
    have hspec := clusterEnd_spec hfin; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hind0 _).mp (hspec.2.1 _ (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)) (hall _ (by omega))
    · exact hspec.2.2 a hgt ⟨(hind1 a).mpr (hall a le_rfl), fun j hj ↦ by
        rw [hsing a hj]; exact (hind0 (a + 1)).mpr ha1_ne⟩

private lemma residualClusterSize_q_one_of_clusterEnd_aux {α : Type*} (star : α)
    {w : ℕ → α} (hw0 : w 0 = star) {a : ℕ}
    (hfin : HasFiniteCluster {x | x 0 = star} 1 w)
    (ha : clusterEnd {x | x 0 = star} 1 w = a) :
    residualClusterSize {x | x 0 = star} 1 w = a := by
  have hall := ((clusterEnd_q_one_eq_iff_aux star hw0 a).mp ⟨hfin, ha⟩).1
  rw [residualClusterSize_def, ha, countRange_def]
  have hsum : ∑ j ∈ Finset.Icc 1 a, indEvent {x : ℕ → α | x 0 = star} j w =
      ∑ _j ∈ Finset.Icc 1 a, (1 : ℕ) := Finset.sum_congr rfl fun j hj ↦ by
    simp only [Finset.mem_Icc] at hj; rw [indEvent_eq_one_iff]
    simpa [leftShift_iterate] using hall j hj.2
  rw [hsum, Finset.sum_const, Nat.card_Icc]; simp

private lemma null_not_hasFiniteCluster_aux {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (M : Matrix α α ℝ) (hnonneg : ∀ a b, 0 ≤ M a b) (hrow : ∀ a, ∑ b, M a b = 1)
    (π : α → ℝ) (hπ_nonneg : ∀ a, 0 ≤ π a) (hπ_sum : ∑ a, π a = 1)
    (star : α) (hdiag : M star star < 1) :
    (TauCeti.Probability.markovChainLaw (toStatePMF π hπ_nonneg hπ_sum).toMeasure
      (Matrix.rowStochastic.toKernel (toStochMat M hnonneg hrow)))
        ({w | w 0 = star} ∩ {w | ¬ HasFiniteCluster {x | x 0 = star} 1 w}) = 0 := by
  set P := TauCeti.Probability.markovChainLaw (toStatePMF π hπ_nonneg hπ_sum).toMeasure
    (Matrix.rowStochastic.toKernel (toStochMat M hnonneg hrow))
  set A : Set (ℕ → α) := {x | x 0 = star}
  have hsub : ∀ k : ℕ, A ∩ {w | ¬ HasFiniteCluster A 1 w} ⊆
      {w : ℕ → α | ∀ i : Fin (k + 1), w i.1 = star} := by
    intro k w ⟨hw0, hnot⟩ i
    have hall : ∀ m : ℕ, w m = star := fun m ↦ by
      induction m with
      | zero => exact hw0
      | succ m ih =>
        by_contra hne
        exact hnot ⟨m, by rw [indEvent_eq_one_iff]; simpa [A, leftShift_iterate] using ih,
          fun j hj ↦ by
            have hj_eq : j = m + 1 := by simp only [Finset.mem_Icc] at hj; omega
            subst hj_eq; rw [indEvent_eq_zero_iff]; simpa [A, leftShift_iterate] using hne⟩
    exact hall i.1
  have hle : ∀ k : ℕ, P.real (A ∩ {w | ¬ HasFiniteCluster A 1 w}) ≤
      π star * (M star star) ^ k := fun k ↦ by
    calc P.real (A ∩ {w | ¬ HasFiniteCluster A 1 w})
          ≤ P.real {w : ℕ → α | ∀ i : Fin (k + 1), w i.1 = star} :=
        measureReal_mono (hsub k) (measure_ne_top P _)
      _ = π star * ∏ _i : Fin k, M star star :=
        cylinder_measureReal_eq_aux M hnonneg hrow π hπ_nonneg hπ_sum k (fun _ ↦ star)
      _ = π star * (M star star) ^ k := by simp
  have htend : Tendsto (fun k : ℕ ↦ π star * (M star star) ^ k) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (hnonneg star star) hdiag)
  have hreal0 : P.real (A ∩ {w | ¬ HasFiniteCluster A 1 w}) = 0 :=
    le_antisymm (ge_of_tendsto' htend hle) measureReal_nonneg
  rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal0
  exact hreal0.resolve_right (measure_ne_top P _)

private theorem cylinder_inter_shift_le_aux {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (M : Matrix.rowStochastic ℝ≥0 α) (π : PMF α)
    (hinv : (Matrix.rowStochastic.toKernel M).Invariant π.toMeasure)
    (m : ℕ) (B : Set (Fin (m + 1) → α)) (hB : MeasurableSet B)
    (b : α) (hb : ∀ w : ℕ → α, (fun i : Fin (m + 1) ↦ w i.1) ∈ B → w m = b)
    {ψ : ℝ} (hψ_nonneg : 0 ≤ ψ) (hrow_le : ∀ j : α, (M.val b j : ℝ) ≤ ψ * (π j).toReal)
    {G : Set (ℕ → α)} (hG : MeasurableSet G) :
    (TauCeti.Probability.markovChainLaw π.toMeasure (Matrix.rowStochastic.toKernel M)).real
      (((fun w (i : Fin (m + 1)) ↦ w i.1) ⁻¹' B) ∩ (leftShift^[m + 1]) ⁻¹' G) ≤
      ψ * (TauCeti.Probability.markovChainLaw π.toMeasure (Matrix.rowStochastic.toKernel M)).real
          ((fun w (i : Fin (m + 1)) ↦ w i.1) ⁻¹' B) *
        (TauCeti.Probability.markovChainLaw π.toMeasure (Matrix.rowStochastic.toKernel M)).real
          ((leftShift^[m + 1]) ⁻¹' G) := by
  set κ := Matrix.rowStochastic.toKernel M
  set P := TauCeti.Probability.markovChainLaw π.toMeasure κ
  set C : Set (ℕ → α) := (fun w (i : Fin (m + 1)) ↦ w i.1) ⁻¹' B
  have hC_meas : MeasurableSet C := hB.preimage (TauCeti.Probability.measurable_prefixProj (m + 1))
  have hmp : MeasurePreserving leftShift P P := hinv.measurePreserving_shift_markovChainLaw
  have hiter_eq : (leftShift^[m + 1]) ⁻¹' G =
      (TauCeti.Probability.shift α)^[m] ⁻¹' (TauCeti.Probability.shift α ⁻¹' G) := by
    change (leftShift^[m + 1]) ⁻¹' G = leftShift^[m] ⁻¹' (leftShift ⁻¹' G)
    rw [Function.iterate_succ', Set.preimage_comp]
  have hG_shift_meas : MeasurableSet (TauCeti.Probability.shift α ⁻¹' G) :=
    hG.preimage TauCeti.Probability.measurable_shift
  have hmap_eval : (P.restrict C).map (fun w : ℕ → α ↦ w m) = (P C) • Measure.dirac b := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply (measurable_pi_apply m) hS,
      Measure.restrict_apply ((measurable_pi_apply m) hS),
      smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
    by_cases hbS : b ∈ S
    · have hinter : (fun w : ℕ → α ↦ w m) ⁻¹' S ∩ C = C := by
        ext w; simp only [Set.mem_inter_iff, Set.mem_preimage, and_iff_right_iff_imp]
        intro hwC; rw [hb w hwC]; exact hbS
      rw [hinter, Set.indicator_of_mem hbS, Pi.one_apply, mul_one]
    · have hinter : (fun w : ℕ → α ↦ w m) ⁻¹' S ∩ C = ∅ := by
        ext w; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hwS hwC; exact hbS (hb w hwC ▸ hwS)
      rw [hinter, measure_empty, Set.indicator_of_notMem hbS, mul_zero]
  have hstep1 : P (C ∩ (leftShift^[m + 1]) ⁻¹' G) =
      P C * (TauCeti.Probability.markovChainLaw (κ b) κ) G := by
    calc P (C ∩ (leftShift^[m + 1]) ⁻¹' G)
          = (P.restrict C) ((TauCeti.Probability.shift α)^[m] ⁻¹'
              (TauCeti.Probability.shift α ⁻¹' G)) := by
            rw [hiter_eq, Measure.restrict_apply' hC_meas, Set.inter_comm]
      _ = ((P.restrict C).map (TauCeti.Probability.shift α)^[m])
            (TauCeti.Probability.shift α ⁻¹' G) :=
            (Measure.map_apply (TauCeti.Probability.measurable_shift_iterate m) hG_shift_meas).symm
      _ = (TauCeti.Probability.markovChainLaw ((P.restrict C).map fun w ↦ w m) κ)
            (TauCeti.Probability.shift α ⁻¹' G) :=
            congrFun (congrArg DFunLike.coe
              (Measure.markovChainLaw_restrict_map_shift_iterate π.toMeasure κ m hB))
              (TauCeti.Probability.shift α ⁻¹' G)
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
            rw [Function.iterate_one, pow_one, Measure.dirac_bind (Kernel.measurable κ)] at h1
            rw [h1]
  have hdom : κ b ≤ ENNReal.ofReal ψ • π.toMeasure := by
    classical
    refine Measure.le_intro fun S _ _ ↦ ?_
    have hsum_meas : ∀ μ : Measure α, μ S = ∑ j ∈ Finset.univ.filter (· ∈ S), μ {j} := fun μ ↦ by
      rw [← measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun j _ ↦ measurableSet_singleton j)]; congr 1; ext j; simp
    rw [smul_apply, smul_eq_mul, hsum_meas, hsum_meas, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Matrix.rowStochastic.toKernel_apply_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j),
      ← ENNReal.ofReal_toReal (PMF.apply_ne_top π j)]
    simpa [ENNReal.ofReal_mul hψ_nonneg] using ENNReal.ofReal_le_ofReal (hrow_le j)
  have hstep2 : (TauCeti.Probability.markovChainLaw (κ b) κ) G ≤
      ENNReal.ofReal ψ * P ((leftShift^[m + 1]) ⁻¹' G) := by
    calc (TauCeti.Probability.markovChainLaw (κ b) κ) G
          = ∫⁻ y, κ.markovChainKernel y G ∂(κ b) := by
            rw [Measure.markovChainLaw_eq_comp,
              Measure.bind_apply hG κ.markovChainKernel.aemeasurable]
      _ ≤ ∫⁻ y, κ.markovChainKernel y G ∂(ENNReal.ofReal ψ • π.toMeasure) :=
            lintegral_mono' hdom le_rfl
      _ = ENNReal.ofReal ψ * (TauCeti.Probability.markovChainLaw π.toMeasure κ) G := by
            rw [lintegral_smul_measure, Measure.markovChainLaw_eq_comp,
              Measure.bind_apply hG κ.markovChainKernel.aemeasurable]; rfl
      _ = ENNReal.ofReal ψ * P ((leftShift^[m + 1]) ⁻¹' G) := by
            rw [(hmp.iterate (m + 1)).measure_preimage hG.nullMeasurableSet]
  have hbound_e : P (C ∩ (leftShift^[m + 1]) ⁻¹' G) ≤
      ENNReal.ofReal ψ * P C * P ((leftShift^[m + 1]) ⁻¹' G) := by
    calc P (C ∩ (leftShift^[m + 1]) ⁻¹' G)
          = P C * (TauCeti.Probability.markovChainLaw (κ b) κ) G := hstep1
      _ ≤ P C * (ENNReal.ofReal ψ * P ((leftShift^[m + 1]) ⁻¹' G)) := mul_le_mul_right hstep2 _
      _ = ENNReal.ofReal ψ * P C * P ((leftShift^[m + 1]) ⁻¹' G) := by ring
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (measure_ne_top _ _)) hbound_e
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hψ_nonneg] at hreal

private theorem isPsiProcess_q_one_of_row_le {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (M : Matrix α α ℝ) (hnonneg : ∀ a b, 0 ≤ M a b) (hrow : ∀ a, ∑ b, M a b = 1)
    (π : α → ℝ) (hπ_nonneg : ∀ a, 0 ≤ π a) (hπ_sum : ∑ a, π a = 1)
    (hinv : π ᵥ* M = π) (star : α) (hdiag : M star star < 1)
    {ψ : ℝ} (hψ_ge1 : 1 ≤ ψ) (hrow_le : ∀ b : α, b ≠ star → ∀ j : α, M b j ≤ ψ * π j) :
    IsPsiProcess
      (TauCeti.Probability.markovChainLaw (toStatePMF π hπ_nonneg hπ_sum).toMeasure
        (Matrix.rowStochastic.toKernel (toStochMat M hnonneg hrow)))
      {w | w 0 = star} 1 ψ := by
  set Mstoch := toStochMat M hnonneg hrow; set πpmf := toStatePMF π hπ_nonneg hπ_sum
  set P := TauCeti.Probability.markovChainLaw πpmf.toMeasure (Matrix.rowStochastic.toKernel Mstoch)
  set A : Set (ℕ → α) := {w | w 0 = star}
  have hA_meas : MeasurableSet A := (measurable_pi_apply 0) (measurableSet_singleton _)
  have hnull : P (A ∩ {w | ¬ HasFiniteCluster A 1 w}) = 0 :=
    null_not_hasFiniteCluster_aux M hnonneg hrow π hπ_nonneg hπ_sum star hdiag
  refine ⟨by linarith, fun n a r s ↦ ?_⟩
  by_cases hra : r = a
  · subst hra
    set E : Set (ℕ → α) := A ∩ {w | clusterEnd A 1 w = r} ∩ {w | countRange A 1 r w = r}
    set E_fin : Set (ℕ → α) := A ∩ {w | HasFiniteCluster A 1 w ∧ clusterEnd A 1 w = r}
    have hE_eq : P.real E = P.real E_fin := by
      symm; refine measureReal_eq_of_diff_null_aux P ?_ ?_ hnull
      · intro w hw
        refine ⟨⟨hw.1, hw.2.2⟩, ?_⟩
        have hres := residualClusterSize_q_one_of_clusterEnd_aux star hw.1 hw.2.1 hw.2.2
        rw [residualClusterSize_def, hw.2.2] at hres; exact hres
      · intro w hw; exact ⟨hw.1.1.1, fun hfin ↦ hw.2 ⟨hw.1.1.1, hfin, hw.1.1.2⟩⟩
    by_cases hn : n ≤ r + 2
    · set F : Set (ℕ → α) := {w | countRange A (r + 2) (n - 1) w = s}
      have hcr0 : ∀ w : ℕ → α, countRange A (r + 2) (n - 1) w = 0 :=
        countRange_eq_zero_of_gt A (by omega)
      by_cases hs0 : s = 0
      · subst hs0
        have hF_univ : F = Set.univ := by ext w; simp [F, hcr0 w]
        rw [hF_univ, Set.inter_univ, probReal_univ, mul_one]
        exact le_mul_of_one_le_left measureReal_nonneg hψ_ge1
      · have hF_empty : F = ∅ := by ext w; simp [F, hcr0 w, Ne.symm hs0]
        rw [hF_empty, Set.inter_empty, measureReal_empty]; positivity
    · push Not at hn
      set F : Set (ℕ → α) := {w | countRange A (r + 2) (n - 1) w = s}
      set G : Set (ℕ → α) := {u | countRange A 0 (n - 1 - (r + 2)) u = s}
      have hF_eq : F = (leftShift^[r + 2]) ⁻¹' G := by
        ext w; simp only [F, G, Set.mem_ofPred_eq, Set.mem_preimage]
        rw [countRange_leftShift_iterate A (r + 2) 0 (n - 1 - (r + 2)) w,
          show 0 + (r + 2) = r + 2 by omega, show n - 1 - (r + 2) + (r + 2) = n - 1 by omega]
      have hG_meas : MeasurableSet G :=
        measurableSet_eq_fun (measurable_countRange hA_meas 0 (n - 1 - (r + 2))) measurable_const
      set cylB : α → Set (ℕ → α) := fun b ↦
        {w | ∀ i : Fin (r + 2), w i.1 = if (i : ℕ) ≤ r then star else b}
      have hevent_eq : E_fin = ⋃ b ∈ Finset.univ.erase star, cylB b := by
        ext w; simp only [E_fin, A, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, cylB]
        constructor
        · rintro ⟨hw0, hfin, ha_eq⟩
          obtain ⟨hall, ha1_ne⟩ := (clusterEnd_q_one_eq_iff_aux star hw0 r).mp ⟨hfin, ha_eq⟩
          refine ⟨w (r + 1), ha1_ne, fun i ↦ ?_⟩
          split_ifs with hle
          · exact hall i.1 hle
          · have hi_eq : (i : ℕ) = r + 1 := by omega
            rw [hi_eq]
        · rintro ⟨b, hb_ne, hcyl⟩
          have hw0 : w 0 = star := by simpa using hcyl ⟨0, by omega⟩
          have hall : ∀ i ≤ r, w i = star := fun i hi ↦ by simpa [hi] using hcyl ⟨i, by omega⟩
          have ha1 : w (r + 1) = b := by
            simpa [show ¬ (r + 1 ≤ r) by omega] using hcyl ⟨r + 1, by omega⟩
          exact ⟨hw0, (clusterEnd_q_one_eq_iff_aux star hw0 r).mpr ⟨hall, ha1 ▸ hb_ne⟩⟩
      have hmeas_cyl : ∀ b : α, MeasurableSet (cylB b) := fun b ↦ by
        have heq : cylB b = ⋂ i : Fin (r + 2),
            (fun w : ℕ → α ↦ w i.1) ⁻¹' {if (i : ℕ) ≤ r then star else b} := by ext w; simp [cylB]
        rw [heq]
        exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i.1) (measurableSet_singleton _)
      have hdisj : (Finset.univ.erase star : Set α).PairwiseDisjoint cylB := by
        intro b₁ _ b₂ _ hne; change Disjoint (cylB b₁) (cylB b₂); rw [Set.disjoint_left]
        intro w hw1 hw2
        have h1 := hw1 ⟨r + 1, by omega⟩; have h2 := hw2 ⟨r + 1, by omega⟩
        simp only [show ¬ (r + 1 ≤ r) by omega, ↓reduceIte] at h1 h2; exact hne (h1.symm.trans h2)
      have hLHS_eq : P.real (E ∩ F) = P.real (E_fin ∩ F) := by
        symm; refine measureReal_eq_of_diff_null_aux P ?_ ?_ hnull
        · intro w hw
          refine ⟨⟨⟨hw.1.1, hw.1.2.2⟩, ?_⟩, hw.2⟩
          have hres := residualClusterSize_q_one_of_clusterEnd_aux star hw.1.1 hw.1.2.1 hw.1.2.2
          rw [residualClusterSize_def, hw.1.2.2] at hres; exact hres
        · intro w hw; exact ⟨hw.1.1.1.1, fun hfin ↦ hw.2 ⟨⟨hw.1.1.1.1, hfin, hw.1.1.1.2⟩, hw.1.2⟩⟩
      have hLHS_sum : P.real (E_fin ∩ F) = ∑ b ∈ Finset.univ.erase star, P.real (cylB b ∩ F) := by
        have hF_meas : MeasurableSet F := by
          rw [hF_eq]; exact hG_meas.preimage (TauCeti.Probability.measurable_shift_iterate (r + 2))
        rw [hevent_eq, Set.iUnion₂_inter, Measure.real,
          measure_biUnion_finset (fun b₁ hb₁ b₂ hb₂ hne ↦
            (hdisj hb₁ hb₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
            (fun b _ ↦ (hmeas_cyl b).inter hF_meas),
          ENNReal.toReal_sum (s := Finset.univ.erase star) (fun b _ ↦ measure_ne_top P _)]; rfl
      have hE_fin_sum : P.real E_fin = ∑ b ∈ Finset.univ.erase star, P.real (cylB b) := by
        rw [hevent_eq, Measure.real, measure_biUnion_finset hdisj (fun b _ ↦ hmeas_cyl b),
          ENNReal.toReal_sum (s := Finset.univ.erase star) (fun b _ ↦ measure_ne_top P _)]; rfl
      have hinvK := invariant_toKernel_of_vecMul_aux M hnonneg hrow π hπ_nonneg hπ_sum hinv
      have hterm_le : ∀ b ∈ Finset.univ.erase star,
          P.real (cylB b ∩ F) ≤ ψ * P.real (cylB b) * P.real F := by
        intro b hb; have hb_ne : b ≠ star := (Finset.mem_erase.mp hb).1
        have hdec := cylinder_inter_shift_le_aux Mstoch πpmf hinvK (r + 1)
          {v | ∀ i : Fin (r + 2), v i = if (i : ℕ) ≤ r then star else b}
          MeasurableSet.of_discrete b
          (fun w hw ↦ by simpa [show ¬ (r + 1 ≤ r) by omega] using hw ⟨r + 1, by omega⟩)
          (by linarith : 0 ≤ ψ) (fun j ↦ by rw [toStatePMF_apply_coe]; exact hrow_le b hb_ne j)
          hG_meas
        change P.real (cylB b ∩ ((leftShift^[r + 2]) ⁻¹' G)) ≤ _ at hdec
        rw [← hF_eq] at hdec; exact hdec
      rw [hLHS_eq, hLHS_sum, hE_eq, hE_fin_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_le_sum hterm_le
  · have hE0 : P.real (A ∩ {w | clusterEnd A 1 w = a} ∩ {w | countRange A 1 a w = r}) = 0 := by
      have hsub : A ∩ {w | clusterEnd A 1 w = a} ∩ {w | countRange A 1 a w = r} ⊆
          A ∩ {w | ¬ HasFiniteCluster A 1 w} := by
        intro w hw; obtain ⟨⟨hwA, hce⟩, hcr⟩ := hw
        refine ⟨hwA, fun hfin ↦ hra ?_⟩
        have hres := residualClusterSize_q_one_of_clusterEnd_aux star hwA hfin hce
        rw [residualClusterSize_def, hce] at hres; exact hcr.symm.trans hres
      simp [Measure.real, measure_mono_null hsub hnull]
    calc P.real (A ∩ {w | clusterEnd A 1 w = a} ∩ {w | countRange A 1 a w = r} ∩
          {w | countRange A (a + 1 + 1) (n - 1) w = s})
        ≤ P.real (A ∩ {w | clusterEnd A 1 w = a} ∩ {w | countRange A 1 a w = r}) :=
          measureReal_mono Set.inter_subset_left (measure_ne_top P _)
      _ = ψ * P.real (A ∩ {w | clusterEnd A 1 w = a} ∩ {w | countRange A 1 a w = r}) *
            P.real {w | countRange A (a + 1 + 1) (n - 1) w = s} := by simp [hE0]

end Helpers

/-! ### Counterexample 1: Random stopping time in the denominator of `Ψ(q)` -/

section CounterexampleOne

private noncomputable def bernoulliHalfMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
private noncomputable def bernoulliHalfVec : Fin 2 → ℝ := fun _ ↦ 1 / 2
private lemma bernoulliHalfMat_nonneg (a b : Fin 2) : 0 ≤ bernoulliHalfMat a b := by
  dsimp [bernoulliHalfMat]; norm_num
private lemma bernoulliHalfMat_row_sum (a : Fin 2) : ∑ b : Fin 2, bernoulliHalfMat a b = 1 := by
  simp [bernoulliHalfMat]
private lemma bernoulliHalfVec_nonneg (a : Fin 2) : 0 ≤ bernoulliHalfVec a := by
  dsimp [bernoulliHalfVec]; norm_num
private lemma bernoulliHalfVec_sum : ∑ a : Fin 2, bernoulliHalfVec a = 1 := by
  simp [bernoulliHalfVec]
private lemma bernoulliHalfVec_inv : bernoulliHalfVec ᵥ* bernoulliHalfMat = bernoulliHalfVec := by
  ext b; simp [Matrix.vecMul, dotProduct, bernoulliHalfVec, bernoulliHalfMat]

private noncomputable def bernoulliHalfMeasure : Measure (ℕ → Fin 2) :=
  TauCeti.Probability.markovChainLaw
    (toStatePMF bernoulliHalfVec bernoulliHalfVec_nonneg bernoulliHalfVec_sum).toMeasure
    (Matrix.rowStochastic.toKernel
      (toStochMat bernoulliHalfMat bernoulliHalfMat_nonneg bernoulliHalfMat_row_sum))

/-- **Counterexample to the literal printed $\Psi(q)$ inequality (`README.md#formalization-notes`,
item 1)**:
on the stationary 2-state symmetric i.i.d. Bernoulli($1/2$) Markov chain `P` on `ℕ → Fin 2` with
target event $A = \{w \mid w_0 = 1\}$ (`p = 1 / 2`, `q = 1`), the fixed-endpoint correlation
condition `IsPsiProcess P A 1 1` holds with $\Psi(1) = 1$, whereas the literal printed formula
`IsPsiProcessLiteral P A 1 1` (with random stopping time $\tau$ in the unconditional denominator)
fails at $n = 3, r = 0, s = 1$. -/
theorem literal_psi_def_counterexample :
    ∃ (P : Measure (ℕ → Fin 2)) (A : Set (ℕ → Fin 2)),
      IsProbabilityMeasure P ∧ Ergodic leftShift P ∧ MeasurableSet A ∧
        P.real A = 1 / 2 ∧ IsPsiProcess P A 1 1 ∧ ¬ IsPsiProcessLiteral P A 1 1 := by
  set P := bernoulliHalfMeasure
  let A : Set (ℕ → Fin 2) := {w | w 0 = 1}
  have hP_prob : IsProbabilityMeasure P := by dsimp [P, bernoulliHalfMeasure]; infer_instance
  have hP_erg : Ergodic leftShift P := by
    refine ergodic_of_pow_pos_aux
      (toStochMat bernoulliHalfMat bernoulliHalfMat_nonneg bernoulliHalfMat_row_sum)
      (toStatePMF bernoulliHalfVec bernoulliHalfVec_nonneg bernoulliHalfVec_sum)
      (invariant_toKernel_of_vecMul_aux _ _ _ _ _ _ bernoulliHalfVec_inv) (k := 1) fun a b ↦ ?_
    rw [pow_one]; change 0 < bernoulliHalfMat a b; dsimp [bernoulliHalfMat]; norm_num
  have hA_meas : MeasurableSet A := (measurable_pi_apply 0) (measurableSet_singleton _)
  have hPA : P.real A = 1 / 2 := by
    have hpre : A = (fun w : ℕ → Fin 2 ↦ w 0) ⁻¹' {1} := rfl
    dsimp [P]
    rw [Measure.real, hpre, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
      bernoulliHalfMeasure, TauCeti.Probability.markovChainLaw_map_eval_zero,
      PMF.toMeasure_apply_singleton _ (1 : Fin 2) (measurableSet_singleton _)]
    exact toStatePMF_apply_coe bernoulliHalfVec bernoulliHalfVec_nonneg bernoulliHalfVec_sum 1
  have hpsi : IsPsiProcess P A 1 1 := by
    refine isPsiProcess_q_one_of_row_le bernoulliHalfMat bernoulliHalfMat_nonneg
      bernoulliHalfMat_row_sum bernoulliHalfVec bernoulliHalfVec_nonneg bernoulliHalfVec_sum
      bernoulliHalfVec_inv 1 (by dsimp [bernoulliHalfMat]; norm_num) le_rfl fun b _ j ↦ ?_
    dsimp [bernoulliHalfMat, bernoulliHalfVec]; norm_num
  have hnot_lit : ¬ IsPsiProcessLiteral P A 1 1 := by
    intro hlit
    have hineq := hlit.2 3 0 1; simp only [Nat.reduceSub] at hineq
    set C101 : Set (ℕ → Fin 2) := {w | ∀ i : Fin 3, w i.1 = ![1, 0, 1] i}
    set C10 : Set (ℕ → Fin 2) := {w | ∀ i : Fin 2, w i.1 = ![1, 0] i}
    have hcyl_p : ∀ (k : ℕ) (v : Fin (k + 1) → Fin 2),
        P.real {w | ∀ i : Fin (k + 1), w i.1 = v i} = (1 / 2 : ℝ) ^ (k + 1) := fun k v ↦ by
      rw [show P = bernoulliHalfMeasure from rfl, bernoulliHalfMeasure,
        cylinder_measureReal_eq_aux bernoulliHalfMat bernoulliHalfMat_nonneg
          bernoulliHalfMat_row_sum bernoulliHalfVec bernoulliHalfVec_nonneg
          bernoulliHalfVec_sum k v]
      simp [bernoulliHalfVec, bernoulliHalfMat, pow_succ']
    have hC101_real : P.real C101 = 1 / 8 := by rw [hcyl_p 2 ![1, 0, 1]]; norm_num
    have hC10_real : P.real C10 = 1 / 4 := by rw [hcyl_p 1 ![1, 0]]; norm_num
    have hC101_sub : C101 ⊆ A ∩ {w | residualClusterSize A 1 w = 0} ∩
        {w | countRange A (clusterEnd A 1 w + 2) 2 w = 1} := by
      intro w hw; have hw1 : w 1 = 0 := hw 1
      have hce0 : HasFiniteCluster A 1 w ∧ clusterEnd A 1 w = 0 :=
        (clusterEnd_q_one_eq_iff_aux (1 : Fin 2) (hw 0) 0).mpr
          ⟨fun i hi ↦ by rw [Nat.le_zero.mp hi]; exact hw 0, by simp [hw1]⟩
      refine ⟨⟨hw 0, residualClusterSize_q_one_of_clusterEnd_aux (1 : Fin 2) (hw 0) hce0.1 hce0.2⟩,
        ?_⟩
      simp only [Set.mem_ofPred_eq, hce0.2, zero_add, countRange_def, Finset.Icc_self,
        Finset.sum_singleton, indEvent_eq_one_iff]; exact hw 2
    have hLHS_ge : 1 / 8 ≤ P.real (A ∩ {w | residualClusterSize A 1 w = 0} ∩
        {w | countRange A (clusterEnd A 1 w + 2) 2 w = 1}) := by
      rw [← hC101_real]; exact measureReal_mono hC101_sub (measure_ne_top P _)
    have hnullA : P (A ∩ {w | ¬ HasFiniteCluster A 1 w}) = 0 :=
      null_not_hasFiniteCluster_aux bernoulliHalfMat bernoulliHalfMat_nonneg
        bernoulliHalfMat_row_sum bernoulliHalfVec bernoulliHalfVec_nonneg
        bernoulliHalfVec_sum 1 (by dsimp [bernoulliHalfMat]; norm_num)
    have hnullA_real : P.real (A ∩ {w | ¬ HasFiniteCluster A 1 w}) = 0 := by
      rw [Measure.real, hnullA, ENNReal.toReal_zero]
    have hmid_le : P.real (A ∩ {w | residualClusterSize A 1 w = 0}) ≤ 1 / 4 := by
      have hsub : A ∩ {w | residualClusterSize A 1 w = 0} ⊆
          C10 ∪ (A ∩ {w | ¬ HasFiniteCluster A 1 w}) := by
        rintro w ⟨hwA, hres0⟩; by_cases hfin : HasFiniteCluster A 1 w
        · left
          have hce0 : clusterEnd A 1 w = 0 :=
            (residualClusterSize_q_one_of_clusterEnd_aux (1 : Fin 2) hwA hfin rfl).symm.trans hres0
          obtain ⟨_, hw1_ne⟩ := (clusterEnd_q_one_eq_iff_aux (1 : Fin 2) hwA 0).mp ⟨hfin, hce0⟩
          intro i; fin_cases i
          · exact hwA
          · rcases Fin.exists_fin_two.mp ⟨w 1, rfl⟩ with h0 | h1
            · exact h0
            · exact False.elim (hw1_ne h1)
        · right; exact ⟨hwA, hfin⟩
      calc P.real (A ∩ {w | residualClusterSize A 1 w = 0})
            ≤ P.real (C10 ∪ (A ∩ {w | ¬ HasFiniteCluster A 1 w})) :=
          measureReal_mono hsub (measure_ne_top P _)
        _ ≤ P.real C10 + P.real (A ∩ {w | ¬ HasFiniteCluster A 1 w}) := measureReal_union_le _ _
        _ = 1 / 4 := by linarith
    have hnull_shift : P ((leftShift^[2]) ⁻¹' (A ∩ {w | ¬ HasFiniteCluster A 1 w})) = 0 := by
      have hmeas_N : MeasurableSet (A ∩ {w | ¬ HasFiniteCluster A 1 w}) :=
        hA_meas.inter (measurableSet_hasFiniteCluster hA_meas 1).compl
      rw [((hP_erg.toMeasurePreserving.iterate 2).measure_preimage hmeas_N.nullMeasurableSet),
        hnullA]
    have hnull_shift_real :
        P.real ((leftShift^[2]) ⁻¹' (A ∩ {w | ¬ HasFiniteCluster A 1 w})) = 0 := by
      rw [Measure.real, hnull_shift, ENNReal.toReal_zero]
    have htail_le : P.real {w | countRange A (clusterEnd A 1 w + 2) 2 w = 1} ≤ 1 / 8 := by
      have hsub : {w : ℕ → Fin 2 | countRange A (clusterEnd A 1 w + 2) 2 w = 1} ⊆
          C101 ∪ (leftShift^[2]) ⁻¹' (A ∩ {w | ¬ HasFiniteCluster A 1 w}) := by
        intro w hcr; simp only [Set.mem_ofPred_eq] at hcr; by_cases hfin : HasFiniteCluster A 1 w
        · left
          have hce0 : clusterEnd A 1 w = 0 := by
            by_contra hne
            have h0 := countRange_eq_zero_of_gt A (by omega : 2 < clusterEnd A 1 w + 2) w
            rw [h0] at hcr; omega
          have hw2 : w 2 = 1 := by
            have hcr' : countRange A 2 2 w = 1 := by simpa [hce0] using hcr
            simpa [countRange_def, indEvent_eq_one_iff, leftShift_iterate, A] using hcr'
          have hspec := clusterEnd_spec hfin; rw [hce0] at hspec
          have hw0 : w 0 = 1 := (indEvent_eq_one_iff).mp hspec.1
          have hw1_ne : w 1 ≠ 1 :=
            (indEvent_eq_zero_iff).mp (hspec.2.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩))
          intro i; fin_cases i
          · exact hw0
          · rcases Fin.exists_fin_two.mp ⟨w 1, rfl⟩ with h0 | h1
            · exact h0
            · exact False.elim (hw1_ne h1)
          · exact hw2
        · right
          have hce0 : clusterEnd A 1 w = 0 := clusterEnd_of_not_hasFiniteCluster hfin
          have hw2 : w 2 = 1 := by
            have hcr' : countRange A 2 2 w = 1 := by simpa [hce0] using hcr
            simpa [countRange_def, indEvent_eq_one_iff, leftShift_iterate, A] using hcr'
          have hall2 : ∀ k : ℕ, w (k + 2) = 1 := fun k ↦ by
            induction k with
            | zero => exact hw2
            | succ k ih =>
              rcases Fin.exists_fin_two.mp ⟨w (k + 3), rfl⟩ with h0 | h1
              · exfalso
                refine hfin ⟨k + 2,
                  by rw [indEvent_eq_one_iff]; simpa [A, leftShift_iterate] using ih,
                  fun j hj ↦ ?_⟩
                have hj_eq : j = k + 3 := by simp only [Finset.mem_Icc] at hj; omega
                subst hj_eq; rw [indEvent_eq_zero_iff]; simp [A, leftShift_iterate, h0]
              · exact h1
          refine ⟨?_, ?_⟩
          · simp only [Set.mem_ofPred_eq, leftShift_iterate, zero_add, A]; exact hall2 0
          · rintro ⟨j₀, _, hj0_zero⟩
            have h1 := hj0_zero (j₀ + 1) (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
            rw [indEvent_eq_zero_iff] at h1; apply h1
            change leftShift^[j₀ + 1] (leftShift^[2] w) 0 = 1
            rw [leftShift_iterate, zero_add, leftShift_iterate]; exact hall2 (j₀ + 1)
      calc P.real {w | countRange A (clusterEnd A 1 w + 2) 2 w = 1}
            ≤ P.real (C101 ∪ (leftShift^[2]) ⁻¹' (A ∩ {w | ¬ HasFiniteCluster A 1 w})) :=
          measureReal_mono hsub (measure_ne_top P _)
        _ ≤ P.real C101 + P.real ((leftShift^[2]) ⁻¹' (A ∩ {w | ¬ HasFiniteCluster A 1 w})) :=
          measureReal_union_le _ _
        _ = 1 / 8 := by linarith
    have hrhs_le : 1 * P.real (A ∩ {w | residualClusterSize A 1 w = 0}) *
        P.real {w | countRange A (clusterEnd A 1 w + 2) 2 w = 1} ≤ 1 / 32 := by
      have h1 : 0 ≤ P.real (A ∩ {w | residualClusterSize A 1 w = 0}) := measureReal_nonneg
      have h2 : 0 ≤ P.real {w | countRange A (clusterEnd A 1 w + 2) 2 w = 1} := measureReal_nonneg
      nlinarith
    linarith
  exact ⟨P, A, hP_prob, hP_erg, hA_meas, hPA, hpsi, hnot_lit⟩

end CounterexampleOne

/-! ### Counterexample 2: Necessity of the drift shift `p* - p` when `Ψ(q) > 1` -/

section CounterexampleTwo

private noncomputable def unshiftedExMat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 999 / 1000, 1 / 1000; 999 / 1000, 0, 1 / 1000; 1 / 1000, 1 / 1000, 998 / 1000]
private noncomputable def unshiftedExVec : Fin 3 → ℝ := fun _ ↦ 1 / 3
private lemma unshiftedExMat_nonneg (a b : Fin 3) : 0 ≤ unshiftedExMat a b := by
  fin_cases a <;> fin_cases b <;> simp [unshiftedExMat] <;> norm_num
private lemma unshiftedExMat_row_sum (a : Fin 3) : ∑ b : Fin 3, unshiftedExMat a b = 1 := by
  fin_cases a <;> simp [Fin.sum_univ_three, unshiftedExMat] <;> norm_num
private lemma unshiftedExVec_nonneg (a : Fin 3) : 0 ≤ unshiftedExVec a := by
  dsimp [unshiftedExVec]; norm_num
private lemma unshiftedExVec_sum : ∑ a : Fin 3, unshiftedExVec a = 1 := by simp [unshiftedExVec]
private lemma unshiftedExVec_inv : unshiftedExVec ᵥ* unshiftedExMat = unshiftedExVec := by
  ext b; fin_cases b <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, unshiftedExVec, unshiftedExMat] <;>
    norm_num

private noncomputable def unshiftedExMeasure : Measure (ℕ → Fin 3) :=
  TauCeti.Probability.markovChainLaw
    (toStatePMF unshiftedExVec unshiftedExVec_nonneg unshiftedExVec_sum).toMeasure
    (Matrix.rowStochastic.toKernel
      (toStochMat unshiftedExMat unshiftedExMat_nonneg unshiftedExMat_row_sum))

private def altStateZeroOne (i : ℕ) : Fin 3 := if Even i then 0 else 1

private lemma altStateZeroOne_step (i : ℕ) :
    unshiftedExMat (altStateZeroOne i) (altStateZeroOne (i + 1)) = 999 / 1000 := by
  by_cases hev : Even i
  · have hodd : ¬ Even (i + 1) := by simp [hev, Nat.even_add_one]
    simp [altStateZeroOne, hev, hodd, unshiftedExMat]
  · have hev1 : Even (i + 1) := by simp [hev, Nat.even_add_one]
    simp [altStateZeroOne, hev, hev1, unshiftedExMat]

private lemma thetaParam_le_three_halves {x : ℝ} (hx_pos : 0 < x) (hx_le : x ≤ 1) :
    thetaParam x ≤ 3 / 2 := by
  have hquad := exp_sub_one_le_quad zero_lt_one hx_pos.le hx_le
  have hth1 : thetaParam 1 ≤ 3 / 2 := by
    rw [thetaParam_def]; have hexp1 := Real.exp_one_lt_three; norm_num at hexp1 ⊢; linarith
  rw [thetaParam_def, div_le_iff₀ (sq_pos_of_pos hx_pos)]; nlinarith

private lemma nine_inv_lt_unshifted_prob :
    (1 / 9 : ℝ) < (1 / 3 : ℝ) * (999 / 1000 : ℝ) ^ 999 := by
  have h1 : (1000 / 999 : ℝ) ≤ Real.exp (1 / 999) := by
    have h := Real.add_one_le_exp (1 / 999 : ℝ); linarith
  have hpow : (1000 / 999 : ℝ) ^ 999 ≤ Real.exp 1 := by
    calc (1000 / 999 : ℝ) ^ 999 ≤ (Real.exp (1 / 999)) ^ 999 :=
        pow_le_pow_left₀ (by norm_num) h1 999
      _ = Real.exp ((999 : ℕ) * (1 / 999 : ℝ)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp 1 := by congr 1; norm_num
  have hlt3 : (1000 / 999 : ℝ) ^ 999 < 3 := lt_of_le_of_lt hpow Real.exp_one_lt_three
  have hinv : (1 / 3 : ℝ) < ((1000 / 999 : ℝ) ^ 999)⁻¹ := by
    rw [one_div]; exact inv_strictAnti₀ (by positivity) hlt3
  have hrew : ((1000 / 999 : ℝ) ^ 999)⁻¹ = (999 / 1000 : ℝ) ^ 999 :=
    (inv_pow (1000 / 999 : ℝ) 999).symm.trans
      (congrArg (· ^ 999) (by norm_num : (1000 / 999 : ℝ)⁻¹ = 999 / 1000))
  exact lt_of_eq_of_lt (by norm_num)
    (mul_lt_mul_of_pos_left (hrew ▸ hinv) (by norm_num : (0 : ℝ) < 1 / 3))

private lemma exp_neg_three_lt_nine_inv : Real.exp (-3) < 1 / 9 := by
  have h3_gt : (9 : ℝ) < Real.exp 3 := by
    have hpow : (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow ⊢; linarith
  rw [Real.exp_neg]; exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)

/-- **Counterexample to omitting the linear drift shift $p^* - p$ when $\Psi(q) > 1$
(`README.md#formalization-notes`,
item 2)**: on the stationary ergodic 3-state doubly-stochastic Markov chain `P` on `ℕ → Fin 3` with
uniform stationary distribution $\pi = (1/3, 1/3, 1/3)$, transition rows
$(0, 999/1000, 1/1000)$, $(999/1000, 0, 1/1000)$, and $(1/1000, 1/1000, 998/1000)$, target event
$A = \{w \mid w_0 = 0\}$ ($p = 1/3$, $q = 1$, $\Psi(1) = 2997/1000$, $p^* = 999/1000$), deviation
$\epsilon = 1/6$, and horizon $n = 1000$, one has $\mu_1 = \kappa_0 = \kappa_1 = 0$, while both
unshifted exponential bounds $\exp(Q(\epsilon, \lambda_Q) \cdot 1000)$ and
$\exp(R(\epsilon, \lambda_R) \cdot 1000)$ are strictly smaller than the true tail probability
$\mathbb{P}(N_{1000} \ge (p + \epsilon) \cdot 1000)$. -/
theorem teoQ_teoR_unshifted_eps_counterexample :
    ∃ (P : Measure (ℕ → Fin 3)) (A : Set (ℕ → Fin 3)),
      let p : ℝ := P.real A
      let ψ : ℝ := 2997 / 1000
      let pStar : ℝ := ψ * p
      let eps : ℝ := 1 / 6
      let mu1 : ℝ := meanResidualCluster P A 1
      let lam0 : ℝ := lambdaZero eps pStar mu1
      let theta0 : ℝ := thetaParam lam0
      let kappa0 : ℝ := kappaZero P A 1 lam0
      let kappa1 : ℝ := kappaOne P A 1 lam0
      let lq : ℝ := lambdaQ eps pStar theta0 mu1 kappa0
      let lr : ℝ := lambdaR eps pStar theta0 kappa1
      IsProbabilityMeasure P ∧ Ergodic leftShift P ∧ MeasurableSet A ∧
        p = 1 / 3 ∧ IsPsiProcess P A 1 ψ ∧ (∀ᵐ w ∂(P[|A]), HasFiniteCluster A 1 w) ∧
        mu1 = 0 ∧ kappa0 = 0 ∧ kappa1 = 0 ∧
        Real.exp (quarticQ eps pStar theta0 mu1 kappa0 lq * (1000 : ℝ)) <
          P.real {w | (p + eps) * (1000 : ℝ) ≤ (countPrefix A 1000 w : ℝ)} ∧
        Real.exp (cubicR eps pStar theta0 kappa1 lr * (1000 : ℝ)) <
          P.real {w | (p + eps) * (1000 : ℝ) ≤ (countPrefix A 1000 w : ℝ)} := by
  set P := unshiftedExMeasure
  let A : Set (ℕ → Fin 3) := {w | w 0 = 0}
  have hP_prob : IsProbabilityMeasure P := by dsimp [P, unshiftedExMeasure]; infer_instance
  have hP_erg : Ergodic leftShift P := by
    refine ergodic_of_pow_pos_aux
      (toStochMat unshiftedExMat unshiftedExMat_nonneg unshiftedExMat_row_sum)
      (toStatePMF unshiftedExVec unshiftedExVec_nonneg unshiftedExVec_sum)
      (invariant_toKernel_of_vecMul_aux _ _ _ _ _ _ unshiftedExVec_inv) (k := 2) fun a b ↦ ?_
    change 0 < (((toStochMat unshiftedExMat unshiftedExMat_nonneg
      unshiftedExMat_row_sum).val ^ 2) a b : ℝ)
    have hentry : (((toStochMat unshiftedExMat unshiftedExMat_nonneg
        unshiftedExMat_row_sum).val ^ 2) a b : ℝ) = (unshiftedExMat ^ 2) a b := by
      dsimp [toStochMat]; simp [sq, Matrix.mul_apply]; rfl
    rw [hentry]; fin_cases a <;> fin_cases b <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_three, unshiftedExMat] <;> norm_num
  have hA_meas : MeasurableSet A := (measurable_pi_apply 0) (measurableSet_singleton _)
  have hPA : P.real A = 1 / 3 := by
    have hpre : A = (fun w : ℕ → Fin 3 ↦ w 0) ⁻¹' {0} := rfl
    dsimp [P]
    rw [Measure.real, hpre, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
      unshiftedExMeasure, TauCeti.Probability.markovChainLaw_map_eval_zero,
      PMF.toMeasure_apply_singleton _ (0 : Fin 3) (measurableSet_singleton _)]
    exact toStatePMF_apply_coe unshiftedExVec unshiftedExVec_nonneg unshiftedExVec_sum 0
  have hPA_ne : P A ≠ 0 := fun h0 ↦ by
    rw [Measure.real, h0, ENNReal.toReal_zero] at hPA; linarith
  have _ : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hPA_ne
  have hpsi : IsPsiProcess P A 1 (2997 / 1000) := by
    refine isPsiProcess_q_one_of_row_le unshiftedExMat unshiftedExMat_nonneg
      unshiftedExMat_row_sum unshiftedExVec unshiftedExVec_nonneg unshiftedExVec_sum
      unshiftedExVec_inv 0 (by simp [unshiftedExMat]) (by norm_num) fun b _ j ↦ ?_
    fin_cases b <;> fin_cases j <;> simp [unshiftedExMat, unshiftedExVec] <;> norm_num
  have hnullA : P (A ∩ {w | ¬ HasFiniteCluster A 1 w}) = 0 :=
    null_not_hasFiniteCluster_aux unshiftedExMat unshiftedExMat_nonneg
      unshiftedExMat_row_sum unshiftedExVec unshiftedExVec_nonneg
      unshiftedExVec_sum 0 (by simp [unshiftedExMat])
  have hfin : ∀ᵐ w ∂(P[|A]), HasFiniteCluster A 1 w := by
    rw [ae_iff, ProbabilityTheory.cond_apply hA_meas, hnullA, mul_zero]
  have h00_null : P {w : ℕ → Fin 3 | ∀ i : Fin 2, w i.1 = (![0, 0] : Fin 2 → Fin 3) i} = 0 := by
    have hreal0 :
        P.real {w : ℕ → Fin 3 | ∀ i : Fin 2, w i.1 = (![0, 0] : Fin 2 → Fin 3) i} = 0 := by
      rw [show P = unshiftedExMeasure from rfl, unshiftedExMeasure,
        cylinder_measureReal_eq_aux unshiftedExMat unshiftedExMat_nonneg
          unshiftedExMat_row_sum unshiftedExVec unshiftedExVec_nonneg
          unshiftedExVec_sum 1 (![0, 0])]
      simp [unshiftedExVec, unshiftedExMat]
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal0
    exact hreal0.resolve_right (measure_ne_top P _)
  have hae_res0 : (fun w ↦ (residualClusterSize A 1 w : ℝ)) =ᶠ[ae (P[|A])] fun _ ↦ (0 : ℝ) := by
    rw [Filter.EventuallyEq, ae_iff, ProbabilityTheory.cond_apply hA_meas]
    have hsub : A ∩ {w | (residualClusterSize A 1 w : ℝ) ≠ 0} ⊆
        {w : ℕ → Fin 3 | ∀ i : Fin 2, w i.1 = (![0, 0] : Fin 2 → Fin 3) i} := by
      rintro w ⟨hw0, hne⟩
      have hw1 : w 1 = 0 := by
        by_contra hw1_ne
        have hce0 := (clusterEnd_q_one_eq_iff_aux (0 : Fin 3) hw0 0).mpr
          ⟨fun i hi ↦ by rw [Nat.le_zero.mp hi]; exact hw0, hw1_ne⟩
        have hres0 := residualClusterSize_q_one_of_clusterEnd_aux (0 : Fin 3) hw0 hce0.1 hce0.2
        dsimp [A] at hne; exact hne (by simp [hres0])
      intro i; fin_cases i
      · exact hw0
      · exact hw1
    rw [measure_mono_null hsub h00_null, mul_zero]
  have hmu1 : meanResidualCluster P A 1 = 0 := by
    rw [meanResidualCluster_def, integral_congr_ae hae_res0, integral_const, probReal_univ,
      smul_eq_mul, mul_zero]
  set p : ℝ := P.real A; set ψ : ℝ := 2997 / 1000; set pStar : ℝ := ψ * p
  set eps : ℝ := 1 / 6; set mu1 : ℝ := meanResidualCluster P A 1
  set lam0 : ℝ := lambdaZero eps pStar mu1; set theta0 : ℝ := thetaParam lam0
  set kappa0 : ℝ := kappaZero P A 1 lam0; set kappa1 : ℝ := kappaOne P A 1 lam0
  set lq : ℝ := lambdaQ eps pStar theta0 mu1 kappa0; set lr : ℝ := lambdaR eps pStar theta0 kappa1
  have hmgf1 : residualMGF P A 1 lam0 = 1 := by
    rw [residualMGF_def]
    have hae1 : (fun w ↦ Real.exp (lam0 * (residualClusterSize A 1 w : ℝ))) =ᶠ[ae (P[|A])]
        fun _ ↦ (1 : ℝ) := by filter_upwards [hae_res0] with w hw; simp [hw]
    rw [integral_congr_ae hae1, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hkappa0 : kappa0 = 0 := by
    dsimp [kappa0]; rw [kappaZero_def, hmgf1]
    change (1 - 1 - lam0 * mu1) / lam0 ^ 2 = 0; rw [hmu1]; ring
  have hkappa1 : kappa1 = 0 := by dsimp [kappa1]; rw [kappaOne_def, hmgf1]; ring
  have hpStar_eq : pStar = 999 / 1000 := by dsimp [pStar, ψ]; rw [hPA]; norm_num
  have hlam0_eq : lam0 = 500 / 2997 := by
    dsimp [lam0, eps]; rw [lambdaZero_def, hpStar_eq, hmu1]; norm_num
  have htheta0_gt : 1 / 2 < theta0 := one_half_lt_thetaParam (by rw [hlam0_eq]; norm_num)
  have htheta0_le : theta0 ≤ 3 / 2 := by
    dsimp [theta0]; rw [hlam0_eq]; exact thetaParam_le_three_halves (by norm_num) (by norm_num)
  have hpStar_pos : 0 < pStar := by rw [hpStar_eq]; norm_num
  have heps_pos : 0 < eps := by dsimp [eps]; norm_num
  have hq_min : quarticQ eps pStar theta0 mu1 kappa0 lq ≤
      quarticQ eps pStar theta0 mu1 kappa0 (1 / 12) :=
    quarticQ_min_on_nonneg heps_pos hpStar_pos htheta0_gt (by rw [hmu1]) (by rw [hkappa0])
      (by norm_num)
  have hr_min : cubicR eps pStar theta0 kappa1 lr ≤
      cubicR eps pStar theta0 kappa1 (1 / 12) :=
    cubicR_min_on_nonneg heps_pos hpStar_pos (by linarith) (by rw [hkappa1]) (by norm_num)
  have htest_le : quarticQ eps pStar theta0 mu1 kappa0 (1 / 12) ≤ -1 / 288 := by
    rw [quarticQ_def, hpStar_eq, hmu1, hkappa0]; dsimp [eps]; nlinarith
  have htest_r_le : cubicR eps pStar theta0 kappa1 (1 / 12) ≤ -1 / 288 := by
    rw [cubicR_def, hpStar_eq, hkappa1]; dsimp [eps]; nlinarith
  have hexp_q_lt : Real.exp (quarticQ eps pStar theta0 mu1 kappa0 lq * (1000 : ℝ)) < 1 / 9 :=
    (Real.exp_le_exp.mpr (by linarith)).trans_lt exp_neg_three_lt_nine_inv
  have hexp_r_lt : Real.exp (cubicR eps pStar theta0 kappa1 lr * (1000 : ℝ)) < 1 / 9 :=
    (Real.exp_le_exp.mpr (by linarith)).trans_lt exp_neg_three_lt_nine_inv
  set C_alt : Set (ℕ → Fin 3) := {w | ∀ i : Fin 1000, w i.1 = altStateZeroOne i.1}
  have hC_alt_real : P.real C_alt = (1 / 3 : ℝ) * (999 / 1000 : ℝ) ^ 999 := by
    rw [show P = unshiftedExMeasure from rfl, unshiftedExMeasure,
      cylinder_measureReal_eq_aux unshiftedExMat unshiftedExMat_nonneg
        unshiftedExMat_row_sum unshiftedExVec unshiftedExVec_nonneg
        unshiftedExVec_sum 999 (fun i ↦ altStateZeroOne i.1)]
    have h0 : unshiftedExVec (altStateZeroOne (0 : Fin 1000).1) = 1 / 3 := by simp [unshiftedExVec]
    have hprod : ∏ i : Fin 999,
        unshiftedExMat (altStateZeroOne i.castSucc.1) (altStateZeroOne i.succ.1) =
        (999 / 1000 : ℝ) ^ 999 := by
      rw [Finset.prod_congr rfl (fun i _ ↦ altStateZeroOne_step i.1),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h0, hprod]
  have hC_alt_sub : C_alt ⊆ {w | (p + eps) * (1000 : ℝ) ≤ (countPrefix A 1000 w : ℝ)} := by
    intro w hw; simp only [Set.mem_ofPred_eq]
    set f : ℕ → ℕ := fun j ↦ indEvent A j w
    have hinj : Set.InjOn (fun k : ℕ ↦ 2 * k) ↑(Finset.range 500) :=
      fun a _ b _ (h : 2 * a = 2 * b) ↦ by omega
    have h500 : 500 ≤ countPrefix A 1000 w := by
      rw [countPrefix_def]; change 500 ≤ ∑ j ∈ Finset.range 1000, f j
      calc 500 = ∑ _k ∈ Finset.range 500, (1 : ℕ) := by simp
        _ = ∑ k ∈ Finset.range 500, f (2 * k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          simp only [Finset.mem_range] at hk
          dsimp [f]; symm; rw [indEvent_eq_one_iff]
          simp only [Set.mem_ofPred_eq, leftShift_iterate, zero_add, A]
          have heq := hw ⟨2 * k, Nat.mul_lt_mul_of_pos_left hk (by decide)⟩
          simpa [altStateZeroOne, Even.mul_right] using heq
        _ = ∑ j ∈ (Finset.range 500).image (fun k : ℕ ↦ 2 * k), f j := (Finset.sum_image hinj).symm
        _ ≤ ∑ j ∈ Finset.range 1000, f j := by
          refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
          rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
          simp only [Finset.mem_range] at hk ⊢
          exact Nat.mul_lt_mul_of_pos_left hk (by decide)
    have h500_real : (500 : ℝ) ≤ (countPrefix A 1000 w : ℝ) := by exact_mod_cast h500
    have hthresh : (p + eps) * (1000 : ℝ) = 500 := by dsimp [eps]; rw [hPA]; norm_num
    linarith
  have htail_gt :
      (1 / 9 : ℝ) < P.real {w | (p + eps) * (1000 : ℝ) ≤ (countPrefix A 1000 w : ℝ)} := by
    calc (1 / 9 : ℝ) < (1 / 3 : ℝ) * (999 / 1000 : ℝ) ^ 999 := nine_inv_lt_unshifted_prob
      _ = P.real C_alt := hC_alt_real.symm
      _ ≤ P.real {w | (p + eps) * (1000 : ℝ) ≤ (countPrefix A 1000 w : ℝ)} :=
        measureReal_mono hC_alt_sub (measure_ne_top P _)
  exact ⟨P, A, hP_prob, hP_erg, hA_meas, hPA, hpsi, hfin, hmu1, hkappa0, hkappa1,
    hexp_q_lt.trans htail_gt, hexp_r_lt.trans htail_gt⟩

end CounterexampleTwo

end Papers.arxiv_2512_10085
