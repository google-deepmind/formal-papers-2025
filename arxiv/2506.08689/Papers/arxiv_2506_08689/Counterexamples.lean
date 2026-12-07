module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Figueiredo, Steven Adams, Peyman
   Mohajerin Esfahani, Luca Laurenti, "Efficient Uncertainty Propagation with Guarantees in
   Wasserstein Distance", arXiv:2506.08689 (v2), https://arxiv.org/abs/2506.08689. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08689.DynamicalSystems

/-!
# Counterexamples for Source Discrepancies

This module constructs explicit counterexample witnesses on canonical probability and $L_\rho$
spaces (`Measure`, `PiLp`, `WithLp`) for each mathematical discrepancy identified in *Efficient
Uncertainty Propagation with Guarantees in Wasserstein Distance* (`arXiv:2506.08689v2`). All
results are proved under standard Lean axioms while verifying every standing assumption of the
corresponding statements:

1. **Product-measure hyperrectangle index typo**:
   `productMeasure_hyperrectangle_index_counterexample` shows that indexing $r_k^{(m)}$ by $m$
   instead of $j$ inside $\prod_{j \neq m} \mathbb{P}_j(r_k^{(m)})$ yields $0 \neq 1/4 =
   \theta_d^2$ on $[0, 1] \times [2, 3]$.
2. **Unpowered Lipschitz slope**: `lipschitz_unpowered_alpha_counterexample` shows that for
   $\rho = 2$ and $f(x) = 2x$ ($\mathcal{L}_f = 2$), $(\alpha_k, \beta_k) = (\mathcal{L}_f, 0)$
   violates both global and local $\rho$-norm linearization at $x = 1$, whereas
   $(\mathcal{L}_f^\rho, 0)$ holds.
3. **Missing $1/\rho$ outer exponent in pushforward coupling bounds**:
   `zeroAmbiguity_missing_rpow_counterexample` shows that for $\rho = 2$, $\mathbb{P} = \delta_0$,
   $\bm{\mathcal{C}} = \{1/2\}$, and $f = \mathrm{id}$, $\mathbb{W}_2(f\#\mathbb{P},
   f\#\Delta_{\bm{\mathcal{R}}, \bm{\mathcal{C}}}\#\mathbb{P}) = 1/2$, while both $\gamma^*$ and
   every $\gamma \in S_{\theta_d}(\Delta_{\bm{\mathcal{R}}, \bm{\mathcal{C}}}\#\mathbb{P})$ have
   squared transport cost at most $1/4 < 1/2$.
4. **Swapped product coordinates in the 2D conservatism witness**:
   `worstCaseCoupling_swapped_marginal_counterexample` shows on $(\mathbb{R}^2, \lVert \cdot
   \rVert_\rho)$ that $\delta_{((0, \theta_d), (\theta_d, \theta_d))} \notin
   S_{\theta_d}(\delta_{(0, \theta_d)})$ for $\theta_d > 0$ because its second marginal is
   $\delta_{(\theta_d, \theta_d)} \neq \delta_{(0, \theta_d)}$, whereas
   $\delta_{((\theta_d, \theta_d), (0, \theta_d))} \in S_{\theta_d}(\delta_{(0, \theta_d)})$.
5. **Strict pushforward inequality on Voronoi partitions**:
   `voronoi_pushforward_equality_counterexample` shows that even for a strict Voronoi partition
   with zero bisector mass and $1$-Lipschitz $f(x) = |x|$, $\mathbb{W}_2(f\#\mathbb{P},
   f\#\Delta_{\bm{\mathcal{R}}, \bm{\mathcal{C}}}\#\mathbb{P})^2 = 0 < 1 = \int |f(x) - f(y)|^2
   \, d\gamma^*(x, y)$.
6. **Coordinatewise bound propagation in dimension $q \ge 2$**:
   `bound_propagation_max_counterexample` shows that for $q = 2$ and $\rho = 2$ on
   `PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)`, both the constant-bound maximum formula and
   the linear-operator-norm maximum formula strictly underestimate the $L_2$ norm ($1 < 2$).
7. **Oscillating error sequence under contractive dynamics**:
   `contractiveDynamics_limit_oscillation_counterexample` shows that under all hypotheses of the
   dynamical error theorem ($L_f = 1/2 < 1$, $\epsilon = 1 > 0$, $\theta_{d, t} \le 1$),
   alternating time-varying locations produce $d_{2m+1} = 1/2$ and $d_{2m+2} = 0$, so
   $\lim_{t \to \infty} \mathbb{W}_2(\mathbb{P}_{x_t}, \hat{\mathbb{P}}_{x_t})$ does not exist in
   $\mathbb{R}$.
8. **Nominal versus unknown true quantization under initial/noise ambiguity**:
   `ambiguousInitialNoise_trueQuantization_counterexample` and
   `ambiguousInitialNoise_trueQuantization_posRadii_counterexample` show that quantizing the
   unknown true joint law $\mathbb{P}_{x_0} \times \mathbb{P}_\omega$ rather than the nominal
   joint law $\tilde{\mathbb{P}} \times \tilde{\mathbb{T}}$ yields pushforward Wasserstein
   distance $9$, strictly exceeding the nominal ambiguity bound ($1$ for $\theta_\omega = 0$, and
   $2$ for $\theta_0 = \theta_\omega = 1 > 0$).

## Main declarations

- `Papers.«arxiv-2506.08689».productMeasure_hyperrectangle_index_counterexample`
- `Papers.«arxiv-2506.08689».lipschitz_unpowered_alpha_counterexample`
- `Papers.«arxiv-2506.08689».zeroAmbiguity_missing_rpow_counterexample`
- `Papers.«arxiv-2506.08689».worstCaseCoupling_swapped_marginal_counterexample`
- `Papers.«arxiv-2506.08689».voronoi_pushforward_equality_counterexample`
- `Papers.«arxiv-2506.08689».bound_propagation_max_counterexample`
- `Papers.«arxiv-2506.08689».contractiveDynamics_limit_oscillation_counterexample`
- `Papers.«arxiv-2506.08689».ambiguousInitialNoise_trueQuantization_counterexample`
- `Papers.«arxiv-2506.08689».ambiguousInitialNoise_trueQuantization_posRadii_counterexample`

## Source correspondence

- `preliminaries.tex:96`: Remark 1 (`\label{remark:theta-d-how-to-compute}`) —
  `productMeasure_hyperrectangle_index_counterexample`.
- `method_error_bounds.tex:27` (Remark 3, Footnote 4, `\label{rem:linearSyst}`) and
  `appendix_proofs.tex:140` (Appendix A.5,
  `\label{proof:prop:convergence-algorithm-error-approx}`) —
  `lipschitz_unpowered_alpha_counterexample`.
- `method_error_bounds.tex:76, 80, 85` (Subsection 5.2 eqs. (16)–(17),
  `\label{remark:ImprovedBoundTheta0}`, `\label{eq:bound-analysis-thm4}`,
  `\label{eq:bound-analysis-thm6}`) — `zeroAmbiguity_missing_rpow_counterexample`.
- `method_error_bounds.tex:90` (Subsection 5.2, Footnote 5) —
  `worstCaseCoupling_swapped_marginal_counterexample`.
- `appendix_proofs.tex:122` (Appendix A.3 eq. (34), `\label{proof:th:bound-zero-ball}`,
  `\label{eq:36}`) — `voronoi_pushforward_equality_counterexample`.
- `method_discretization.tex:25, 30` (Subsection 6.1 eqs. (20)–(21),
  `\label{eq:heuristics-for-alpha}`, `\label{eq:heuristics-for-beta}`) —
  `bound_propagation_max_counterexample`.
- `dynamical_systems.tex:52-53` (Theorem 7.1(ii),
  `\label{thm:how-to-propagate-stochastic-systems}`) —
  `contractiveDynamics_limit_oscillation_counterexample`.
- `dynamical_systems.tex:78` (Remark 6) —
  `ambiguousInitialNoise_trueQuantization_counterexample`,
  `ambiguousInitialNoise_trueQuantization_posRadii_counterexample`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_08689

/-! ### Internal Evaluation Helpers -/

private lemma isMeasurablePartitionOf_univ_singleton {E : Type*} [MeasurableSpace E] :
    IsMeasurablePartitionOf (Set.univ : Set E) (fun _ : Fin 1 ↦ Set.univ) :=
  ⟨⟨fun _ _ _ ↦ trivial, by ext x; simp, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩,
    fun _ ↦ MeasurableSet.univ⟩

private lemma wassersteinDist_dirac_dirac {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {ρ : ℝ} (hρ : 1 ≤ ρ) (a b : E) :
    wassersteinDist ρ (Measure.dirac a) (Measure.dirac b) = ‖a - b‖ := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  let R : Fin 1 → Set E := fun _ ↦ Set.univ
  let c : Fin 1 → E := fun _ ↦ b
  have hμ : IsFiniteMomentProb ρ Set.univ (Measure.dirac a) :=
    ⟨Measure.dirac.isProbabilityMeasure, by simp, TauCeti.hasFiniteMoment_dirac _ _⟩
  have hR : IsMeasurablePartitionOf Set.univ R := isMeasurablePartitionOf_univ_singleton
  have hq : quantizedDist (Measure.dirac a) R c = Measure.dirac b := by
    rw [quantizedDist_eq_sum_dirac hR c hμ.compl_eq_zero]
    simp [R, c]
  have hvor : ∀ i : Fin 1, ∀ x ∈ R i, ∀ j : Fin 1, ‖x - c i‖ ≤ ‖x - c j‖ := fun i _ _ j ↦ by
    rw [Subsingleton.elim i j]
  have heq := wassersteinDist_quantizedDist_eq_of_voronoi hρ hμ hR hvor
  rw [hq, quantizationError_def] at heq
  simpa only [R, c, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    setIntegral_univ, integral_dirac, ← Real.rpow_mul (norm_nonneg (a - b)),
    mul_one_div_cancel hρ_pos.ne', Real.rpow_one] using heq

private lemma jointMeasure_dirac_dirac {E W : Type*} [MeasurableSpace E] [MeasurableSpace W]
    (ρ : ℝ) (a : E) (b : W) :
    jointMeasure ρ (Measure.dirac a) (Measure.dirac b) =
      Measure.dirac (WithLp.toLp (ENNReal.ofReal ρ) (a, b)) := by
  rw [jointMeasure_def, Measure.dirac_prod_dirac,
    Measure.map_dirac' (MeasurableEquiv.toLp (ENNReal.ofReal ρ) (E × W)).measurable]
  rfl

private lemma withLp_two_real_prod_norm {a b : ℝ} :
    ‖WithLp.toLp (ENNReal.ofReal 2) (a, b)‖ = √(a ^ 2 + b ^ 2) := by
  have hp : 0 < (ENNReal.ofReal (2 : ℝ)).toReal := by norm_num
  rw [WithLp.prod_norm_eq_add hp, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_eq_rpow]
  change (‖a‖ ^ (2 : ℝ) + ‖b‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = (a ^ 2 + b ^ 2) ^ (1 / (2 : ℝ))
  simp [Real.norm_eq_abs, sq_abs]

private lemma piLp_two_fin2_norm_rpow (v : PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) :
    ‖v‖ ^ (2 : ℝ) = (v 0) ^ 2 + (v 1) ^ 2 := by
  have hp : 0 < (ENNReal.ofReal (2 : ℝ)).toReal := by norm_num
  rw [PiLp.norm_eq_sum hp, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) 2),
    one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma setIntegral_dirac_mem {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) {a : α} {s : Set α} (hs : MeasurableSet s) (ha : a ∈ s) :
    ∫ x in s, f x ∂Measure.dirac a = f a := by
  classical
  rw [setIntegral_dirac' hf.stronglyMeasurable a hs, ite_eq_left_iff.mpr fun h ↦ (h ha).elim]

private lemma setIntegral_dirac_notMem {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) {a : α} {s : Set α} (hs : MeasurableSet s) (ha : a ∉ s) :
    ∫ x in s, f x ∂Measure.dirac a = 0 := by
  classical
  rw [setIntegral_dirac' hf.stronglyMeasurable a hs, ite_eq_right_iff.mpr fun h ↦ (ha h).elim]

private lemma restrict_dirac_mem {α : Type*} [MeasurableSpace α] {a : α} {s : Set α}
    (hs : MeasurableSet s) (ha : a ∈ s) :
    (Measure.dirac a).restrict s = Measure.dirac a := by
  ext t ht
  rw [Measure.restrict_apply ht, Measure.dirac_apply' a (ht.inter hs), Measure.dirac_apply' a ht]
  by_cases hat : a ∈ t <;> simp [hat, ha]

private lemma restrict_dirac_notMem {α : Type*} [MeasurableSpace α] {a : α} {s : Set α}
    (hs : MeasurableSet s) (ha : a ∉ s) :
    (Measure.dirac a).restrict s = 0 := by
  ext t ht
  rw [Measure.restrict_apply ht, Measure.dirac_apply' a (ht.inter hs)]
  simp [ha]

/-! ### 1. Product-Measure Hyperrectangle Index Typo (Remark 1, `preliminaries.tex:96`) -/

/-- Counterexample showing that for a two-dimensional product probability measure on disjoint
coordinate intervals `[0, 1] × [2, 3]`, the squared $L_2$ quantization error equals `1 / 4`,
whereas indexing the univariate interval inside the product over `j ≠ m` by `m` instead of `j`
yields `0`. -/
theorem productMeasure_hyperrectangle_index_counterexample :
    let _ : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by simp⟩
    let μs : Fin 2 → Measure ℝ := ![Measure.dirac (1 / 2), Measure.dirac (5 / 2)]
    let a : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![0, 2]
    let b : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, 3]
    let c : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![0, 5 / 2]
    let μ : Measure (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) :=
      (Measure.pi μs).map (WithLp.equiv (ENNReal.ofReal 2) (Fin 2 → ℝ)).symm
    let R : Fin 1 → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) := fun k ↦
      WithLp.equiv (ENNReal.ofReal 2) (Fin 2 → ℝ) ⁻¹'
        Set.univ.pi (fun m ↦ Set.Icc (a k m) (b k m))
    let c' : Fin 1 → PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ) := fun k ↦
      WithLp.toLp (ENNReal.ofReal 2) (c k)
    (∀ m : Fin 2, IsProbabilityMeasure (μs m) ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal 2) (μs m)) ∧
    quantizationError 2 μ R c' ^ 2 = 1 / 4 ∧
    (∑ k : Fin 1, ∑ m : Fin 2,
      (∫ t in Set.Icc (a k m) (b k m), |t - c k m| ^ (2 : ℝ) ∂μs m) *
        ∏ j ∈ Finset.univ.erase m, (μs j (Set.Icc (a k m) (b k m))).toReal) = 0 ∧
    (∑ k : Fin 1, ∑ m : Fin 2,
      (∫ t in Set.Icc (a k m) (b k m), |t - c k m| ^ (2 : ℝ) ∂μs m) *
        ∏ j ∈ Finset.univ.erase m, (μs j (Set.Icc (a k m) (b k m))).toReal) ≠
      quantizationError 2 μ R c' ^ 2 := by
  intro _ μs a b c μ R c'
  have hprob : ∀ m : Fin 2, IsProbabilityMeasure (μs m) :=
    Fin.forall_fin_two.2 ⟨by dsimp [μs]; infer_instance, by dsimp [μs]; infer_instance⟩
  have hmom : ∀ m : Fin 2, TauCeti.HasFiniteMoment (ENNReal.ofReal 2) (μs m) :=
    Fin.forall_fin_two.2 ⟨TauCeti.hasFiniteMoment_dirac _ _, TauCeti.hasFiniteMoment_dirac _ _⟩
  have hprod := quantizationError_piLp_prod_eq (by norm_num : (1 : ℝ) ≤ 2) μs hmom a b c
  dsimp only at hprod
  have hmem0 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem1 : (5 / 2 : ℝ) ∈ Set.Icc (2 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have hnot01 : (5 / 2 : ℝ) ∉ Set.Icc (0 : ℝ) 1 := by simp [Set.mem_Icc]; norm_num
  have hnot10 : (1 / 2 : ℝ) ∉ Set.Icc (2 : ℝ) 3 := by simp [Set.mem_Icc]; norm_num
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have htrue : quantizationError 2 μ R c' ^ 2 = 1 / 4 := by
    rw [← Real.rpow_two, hprod]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Fin.sum_univ_two, herase0, herase1, Finset.prod_singleton, μs, a, b, c,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [setIntegral_dirac_mem (by fun_prop) measurableSet_Icc hmem0,
      setIntegral_dirac_mem (by fun_prop) measurableSet_Icc hmem1,
      Measure.dirac_apply' _ measurableSet_Icc, indicator_of_mem hmem1,
      Measure.dirac_apply' _ measurableSet_Icc, indicator_of_mem hmem0]
    norm_num
  have htypo : (∑ k : Fin 1, ∑ m : Fin 2,
      (∫ t in Set.Icc (a k m) (b k m), |t - c k m| ^ (2 : ℝ) ∂μs m) *
        ∏ j ∈ Finset.univ.erase m, (μs j (Set.Icc (a k m) (b k m))).toReal) = 0 := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Fin.sum_univ_two, herase0, herase1, Finset.prod_singleton, μs, a, b, c,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Measure.dirac_apply' _ measurableSet_Icc, indicator_of_notMem hnot01,
      Measure.dirac_apply' _ measurableSet_Icc, indicator_of_notMem hnot10]
    simp
  exact ⟨fun m ↦ ⟨hprob m, hmom m⟩, htrue, htypo, by rw [htypo, htrue]; norm_num⟩

/-! ### 2. Unpowered Lipschitz Slope (Remark 3, Footnote 4 & Appendix A.5) -/

/-- Counterexample showing that for `ρ = 2` and the `2`-Lipschitz linear map `f x = 2 * x` on `ℝ`,
choosing unpowered slope `α = 2` with `β = 0` violates both global and local `2`-norm
linearization at `x = 1`, whereas powered slope `α = 2 ^ 2` satisfies both. -/
theorem lipschitz_unpowered_alpha_counterexample :
    let f : ℝ → ℝ := fun x ↦ 2 * x
    let R : Fin 1 → Set ℝ := fun _ ↦ Set.univ
    let c : Fin 1 → ℝ := fun _ ↦ 0
    (∀ x y : ℝ, ‖f x - f y‖ ≤ 2 * ‖x - y‖) ∧
    ¬ HasGlobalNormLinearization 2 Set.univ f c (fun _ ↦ 2) (fun _ ↦ 0) ∧
    ¬ HasLocalNormLinearization 2 R f c (fun _ ↦ 2) (fun _ ↦ 0) ∧
    HasGlobalNormLinearization 2 Set.univ f c (fun _ ↦ (2 : ℝ) ^ (2 : ℝ)) (fun _ ↦ 0) ∧
    HasLocalNormLinearization 2 R f c (fun _ ↦ (2 : ℝ) ^ (2 : ℝ)) (fun _ ↦ 0) := by
  intro f R c
  have hlip : ∀ x y : ℝ, ‖f x - f y‖ ≤ 2 * ‖x - y‖ := fun x y ↦ by
    have hsub : f x - f y = 2 * (x - y) := by dsimp [f]; ring
    rw [hsub, norm_mul, Real.norm_of_nonneg (by positivity)]
  have hnot_glob : ¬ HasGlobalNormLinearization 2 Set.univ f c (fun _ ↦ 2) (fun _ ↦ 0) := by
    intro h
    have h1 := h.2.2 0 1 trivial
    simp only [f, c, mul_zero, sub_zero, Real.norm_eq_abs, Real.rpow_two] at h1
    norm_num at h1
  have hnot_loc : ¬ HasLocalNormLinearization 2 R f c (fun _ ↦ 2) (fun _ ↦ 0) := by
    intro h
    have h1 := h.2.2 0 1 trivial
    simp only [f, c, mul_zero, sub_zero, Real.norm_eq_abs, Real.rpow_two] at h1
    norm_num at h1
  have hglob : HasGlobalNormLinearization 2 Set.univ f c
      (fun _ ↦ (2 : ℝ) ^ (2 : ℝ)) (fun _ ↦ 0) := by
    refine ⟨fun _ ↦ by positivity, fun _ ↦ le_rfl, fun _ x _ ↦ ?_⟩
    simp only [f, c, mul_zero, sub_zero, add_zero, Real.norm_eq_abs, Real.rpow_two, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
    exact le_rfl
  have hloc : HasLocalNormLinearization 2 R f c
      (fun _ ↦ (2 : ℝ) ^ (2 : ℝ)) (fun _ ↦ 0) :=
    ⟨hglob.1, hglob.2.1, fun k x _ ↦ hglob.2.2 k x trivial⟩
  exact ⟨hlip, hnot_glob, hnot_loc, hglob, hloc⟩

/-! ### 3. Missing `1 / ρ` Power in Coupling Bounds (Subsection 5.2, Eqs. (16)–(17)) -/

/-- Counterexample showing that for `ρ = 2`, `μ = δ_0`, single-cell center `c = 1 / 2`, and
`f = id`, the pushforward `2`-Wasserstein distance equals `1 / 2`, whereas both the quantization
coupling integral and every coupling integral in `worstCaseCouplingSet` without the outer
`1 / 2` power are at most `1 / 4 < 1 / 2`. -/
theorem zeroAmbiguity_missing_rpow_counterexample :
    let μ : Measure ℝ := Measure.dirac (0 : ℝ)
    let R : Fin 1 → Set ℝ := fun _ ↦ Set.univ
    let c : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let f : ℝ → ℝ := id
    IsFiniteMomentProb 2 Set.univ μ ∧
    IsMeasurablePartitionOf Set.univ R ∧
    wassersteinDist 2 (μ.map f) ((quantizedDist μ R c).map f) = 1 / 2 ∧
    ∫ z : ℝ × ℝ, ‖f z.1 - f z.2‖ ^ (2 : ℝ) ∂(quantizeCoupling μ R c) = 1 / 4 ∧
    ∫ z : ℝ × ℝ, ‖f z.1 - f z.2‖ ^ (2 : ℝ) ∂(quantizeCoupling μ R c) <
      wassersteinDist 2 (μ.map f) ((quantizedDist μ R c).map f) ∧
    (∀ γ ∈ worstCaseCouplingSet 2 Set.univ (quantizedDist μ R c) (quantizationError 2 μ R c),
      (∫⁻ z : ℝ × ℝ, edist (f z.1) (f z.2) ^ (2 : ℝ) ∂γ).toReal ≤ 1 / 4 ∧
      (∫⁻ z : ℝ × ℝ, edist (f z.1) (f z.2) ^ (2 : ℝ) ∂γ).toReal <
        wassersteinDist 2 (μ.map f) ((quantizedDist μ R c).map f)) := by
  intro μ R c f
  have hμ : IsFiniteMomentProb 2 Set.univ μ :=
    ⟨Measure.dirac.isProbabilityMeasure, by simp, TauCeti.hasFiniteMoment_dirac _ _⟩
  have hR : IsMeasurablePartitionOf Set.univ R := isMeasurablePartitionOf_univ_singleton
  have hq : quantizedDist μ R c = Measure.dirac (1 / 2 : ℝ) := by
    rw [quantizedDist_eq_sum_dirac hR c hμ.compl_eq_zero]
    simp [R, c, μ]
  have hW : wassersteinDist 2 (μ.map f) ((quantizedDist μ R c).map f) = 1 / 2 := by
    simp only [f, Measure.map_id, hq, μ]
    rw [wassersteinDist_dirac_dirac (by norm_num : (1 : ℝ) ≤ 2), Real.norm_eq_abs]
    norm_num
  have hstar : quantizeCoupling μ R c = Measure.dirac ((0 : ℝ), (1 / 2 : ℝ)) := by
    rw [quantizeCoupling_def, MeasureTheory.quantizationCoupling_def]
    simp [R, c, μ]
  have hint : ∫ z : ℝ × ℝ, ‖f z.1 - f z.2‖ ^ (2 : ℝ) ∂(quantizeCoupling μ R c) = 1 / 4 := by
    rw [hstar, integral_dirac]
    simp only [f, id_eq, Real.norm_eq_abs, Real.rpow_two]
    norm_num
  have herr : quantizationError 2 μ R c = 1 / 2 := by
    have hvor : ∀ i : Fin 1, ∀ x ∈ R i, ∀ j : Fin 1, ‖x - c i‖ ≤ ‖x - c j‖ := fun i _ _ j ↦ by
      rw [Subsingleton.elim i j]
    rw [← wassersteinDist_quantizedDist_eq_of_voronoi (by norm_num : (1 : ℝ) ≤ 2) hμ hR hvor, hq]
    simpa [f, hq] using hW
  refine ⟨hμ, hR, hW, hint, by rw [hint, hW]; norm_num, fun γ hγ ↦ ?_⟩
  have hle_enn : ∫⁻ z : ℝ × ℝ, edist (f z.1) (f z.2) ^ (2 : ℝ) ∂γ ≤ ENNReal.ofReal (1 / 4) := by
    have hcost := hγ.2.2.2
    have hpow : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by norm_num
    rw [herr, hpow] at hcost
    exact hcost
  have hle_real : (∫⁻ z : ℝ × ℝ, edist (f z.1) (f z.2) ^ (2 : ℝ) ∂γ).toReal ≤ 1 / 4 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
  exact ⟨hle_real, by linarith [hW]⟩

/-! ### 4. Swapped Product Marginal in 2D Conservatism Witness (Subsection 5.2, Footnote 5) -/

/-- Counterexample showing that on `PiLp (ENNReal.ofReal ρ) (fun _ : Fin 2 ↦ ℝ)` with `1 ≤ ρ` and
`0 < θ_d`, the measure `δ_((0, θ_d), (θ_d, θ_d))` has second marginal `δ_(θ_d, θ_d) ≠ δ_(0, θ_d)`
and therefore does not belong to `worstCaseCouplingSet ρ Set.univ (quantizedDist μ R c) θ_d`,
whereas the swapped measure `δ_((θ_d, θ_d), (0, θ_d))` does belong to that coupling set. -/
theorem worstCaseCoupling_swapped_marginal_counterexample {ρ θ_d : ℝ} (hρ : 1 ≤ ρ)
    [Fact (1 ≤ ENNReal.ofReal ρ)] (hθ : 0 < θ_d) :
    let E := PiLp (ENNReal.ofReal ρ) (fun _ : Fin 2 ↦ ℝ)
    let p0 : E := WithLp.toLp (ENNReal.ofReal ρ) ![0, 0]
    let c0 : E := WithLp.toLp (ENNReal.ofReal ρ) ![0, θ_d]
    let p1 : E := WithLp.toLp (ENNReal.ofReal ρ) ![θ_d, θ_d]
    let μ : Measure E := Measure.dirac p0
    let R : Fin 1 → Set E := fun _ ↦ Set.univ
    let c : Fin 1 → E := fun _ ↦ c0
    IsFiniteMomentProb ρ Set.univ μ ∧
    IsMeasurablePartitionOf Set.univ R ∧
    quantizedDist μ R c = Measure.dirac c0 ∧
    (Measure.dirac (c0, p1)).snd = Measure.dirac p1 ∧
    (Measure.dirac (c0, p1)).snd ≠ quantizedDist μ R c ∧
    Measure.dirac (c0, p1) ∉ worstCaseCouplingSet ρ Set.univ (quantizedDist μ R c) θ_d ∧
    Measure.dirac (p1, c0) ∈ worstCaseCouplingSet ρ Set.univ (quantizedDist μ R c) θ_d := by
  intro E p0 c0 p1 μ R c
  have hμ : IsFiniteMomentProb ρ Set.univ μ :=
    ⟨Measure.dirac.isProbabilityMeasure, by simp, TauCeti.hasFiniteMoment_dirac _ _⟩
  have hR : IsMeasurablePartitionOf Set.univ R := isMeasurablePartitionOf_univ_singleton
  have hq : quantizedDist μ R c = Measure.dirac c0 := by
    rw [quantizedDist_eq_sum_dirac hR c hμ.compl_eq_zero]
    simp [R, c]
  have hsnd : (Measure.dirac (c0, p1)).snd = Measure.dirac p1 := by
    change (Measure.dirac (c0, p1)).map Prod.snd = Measure.dirac p1
    rw [Measure.map_dirac' measurable_snd]
  have hsnd_ne : (Measure.dirac (c0, p1)).snd ≠ quantizedDist μ R c := by
    rw [hsnd, hq]
    intro heq
    have hc0_ne_p1 : p1 ≠ c0 := fun h ↦ by
      have h0 := congrArg (fun v : E ↦ v 0) h
      simp only [p1, c0, Matrix.cons_val_zero] at h0
      linarith
    have h0 : (Measure.dirac p1) {c0} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton c0)]
      simp [hc0_ne_p1.symm]
    have h1 : (Measure.dirac c0) {c0} = 1 := by simp
    rw [heq, h1] at h0
    exact one_ne_zero h0
  have hnot_mem :
      Measure.dirac (c0, p1) ∉ worstCaseCouplingSet ρ Set.univ (quantizedDist μ R c) θ_d :=
    fun hmem ↦ hsnd_ne hmem.2.2.1
  have hmem_swapped :
      Measure.dirac (p1, c0) ∈ worstCaseCouplingSet ρ Set.univ (quantizedDist μ R c) θ_d :=
    (conservatism_gap_2d_witness hρ hθ).2.1
  exact ⟨hμ, hR, hq, hsnd, hsnd_ne, hnot_mem, hmem_swapped⟩

/-! ### 5. Strict Pushforward Inequality on Voronoi Partitions (Appendix A.3, Eq. (34)) -/

/-- Counterexample showing that even when `R` is a strict Voronoi partition of `ℝ` with injective
centers `c = ![-1, 2]` and zero measure on the bisector `{1 / 2}`, the `1`-Lipschitz map
`f x = |x|` satisfies `μ.map f = (quantizedDist μ R c).map f` so that the squared pushforward
`2`-Wasserstein distance is `0`, while the pushforward transport cost under `quantizeCoupling`
equals `1 > 0`. -/
theorem voronoi_pushforward_equality_counterexample :
    let μ : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-2 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
    let c : Fin 2 → ℝ := ![-1, 2]
    let R : Fin 2 → Set ℝ := ![{x | x ≤ 1 / 2}, {x | 1 / 2 < x}]
    let f : ℝ → ℝ := fun x ↦ |x|
    IsFiniteMomentProb 2 Set.univ μ ∧
    IsMeasurablePartitionOf Set.univ R ∧
    Function.Injective c ∧
    μ {x | dist x (c 0) = dist x (c 1)} = 0 ∧
    (∀ i : Fin 2, ∀ x ∈ R i, ∀ j : Fin 2, ‖x - c i‖ ≤ ‖x - c j‖) ∧
    wassersteinDist 2 (μ.map f) ((quantizedDist μ R c).map f) ^ (2 : ℝ) = 0 ∧
    ∫ z : ℝ × ℝ, ‖f z.1 - f z.2‖ ^ (2 : ℝ) ∂(quantizeCoupling μ R c) = 1 ∧
    wassersteinDist 2 (μ.map f) ((quantizedDist μ R c).map f) ^ (2 : ℝ) <
      ∫ z : ℝ × ℝ, ‖f z.1 - f z.2‖ ^ (2 : ℝ) ∂(quantizeCoupling μ R c) := by
  intro μ c R f
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp [μ, ENNReal.inv_two_add_inv_two]
  have hμ_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) μ := by
    let S : Finset ℝ := {-2, 1}
    refine TauCeti.hasFiniteMoment_of_ae_mem_finset (s := S) (0 : ℝ) ?_
    have hSc : MeasurableSet {x : ℝ | x ∉ S} := S.measurableSet.compl
    rw [ae_iff]
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hSc]
    have hm2 : (-2 : ℝ) ∉ {x : ℝ | x ∉ S} := by simp [S]
    have h1 : (1 : ℝ) ∉ {x : ℝ | x ∉ S} := by simp [S]
    rw [indicator_of_notMem hm2, indicator_of_notMem h1]
    simp
  have hμ : IsFiniteMomentProb 2 Set.univ μ := ⟨hμ_prob, by simp, hμ_mom⟩
  have hR0_meas : MeasurableSet (R 0) := measurableSet_Iic
  have hR1_meas : MeasurableSet (R 1) := measurableSet_Ioi
  have hR : IsMeasurablePartitionOf Set.univ R := by
    refine ⟨⟨fun _ _ _ ↦ trivial, ?_, ?_⟩, Fin.forall_fin_two.2 ⟨hR0_meas, hR1_meas⟩⟩
    · ext x
      simp only [mem_iUnion, mem_univ, iff_true, Fin.exists_fin_two, R, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_ofPred_eq]
      exact le_or_gt x (1 / 2)
    · refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h ↦ (h rfl).elim, fun _ ↦ ?_⟩,
        Fin.forall_fin_two.2 ⟨fun _ ↦ ?_, fun h ↦ (h rfl).elim⟩⟩
      · exact Set.disjoint_left.2 fun x (hx0 : x ≤ 1 / 2) (hx1 : 1 / 2 < x) ↦
          not_lt_of_ge hx0 hx1
      · exact Set.disjoint_left.2 fun x (hx1 : 1 / 2 < x) (hx0 : x ≤ 1 / 2) ↦
          not_lt_of_ge hx0 hx1
  have hc_inj : Function.Injective c := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ ↦ rfl, fun h ↦ ?_⟩,
      Fin.forall_fin_two.2 ⟨fun h ↦ ?_, fun _ ↦ rfl⟩⟩ <;>
      (simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one] at h; norm_num at h)
  have hbis : μ {x | dist x (c 0) = dist x (c 1)} = 0 := by
    have hB : MeasurableSet {x : ℝ | dist x (c 0) = dist x (c 1)} :=
      measurableSet_eq_fun (measurable_id.dist measurable_const)
        (measurable_id.dist measurable_const)
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hB]
    have hm2 : (-2 : ℝ) ∉ {x : ℝ | dist x (c 0) = dist x (c 1)} := by
      simp only [Set.mem_ofPred_eq, c, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
      norm_num
    have h1 : (1 : ℝ) ∉ {x : ℝ | dist x (c 0) = dist x (c 1)} := by
      simp only [Set.mem_ofPred_eq, c, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
      norm_num
    rw [indicator_of_notMem hm2, indicator_of_notMem h1]
    simp
  have hvor : ∀ i : Fin 2, ∀ x ∈ R i, ∀ j : Fin 2, ‖x - c i‖ ≤ ‖x - c j‖ := by
    refine Fin.forall_fin_two.2 ⟨fun x (hx : x ≤ 1 / 2) ↦ Fin.forall_fin_two.2 ⟨le_rfl, ?_⟩,
      fun x (hx : 1 / 2 < x) ↦ Fin.forall_fin_two.2 ⟨?_, le_rfl⟩⟩
    · simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, sub_neg_eq_add, Real.norm_eq_abs]
      rw [abs_of_neg (by linarith : x - 2 < 0)]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · simp only [c, Matrix.cons_val_one, Matrix.cons_val_zero, sub_neg_eq_add, Real.norm_eq_abs]
      rw [abs_of_pos (by linarith : 0 < x + 1)]
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have hm2_R0 : (-2 : ℝ) ∈ R 0 := by simp [R]; norm_num
  have h1_not_R0 : (1 : ℝ) ∉ R 0 := by simp [R]; norm_num
  have hm2_not_R1 : (-2 : ℝ) ∉ R 1 := by simp [R]; norm_num
  have h1_R1 : (1 : ℝ) ∈ R 1 := by simp [R]; norm_num
  have hμR0 : μ (R 0) = (1 / 2 : ℝ≥0∞) := by
    simp [μ, Measure.dirac_apply' _ hR0_meas, indicator_of_mem hm2_R0,
      indicator_of_notMem h1_not_R0]
  have hμR1 : μ (R 1) = (1 / 2 : ℝ≥0∞) := by
    simp [μ, Measure.dirac_apply' _ hR1_meas, indicator_of_notMem hm2_not_R1,
      indicator_of_mem h1_R1]
  have hq : quantizedDist μ R c =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ) := by
    rw [quantizedDist_eq_sum_dirac hR c hμ.compl_eq_zero, Fin.sum_univ_two, hμR0, hμR1]
    simp [c]
  have hf_meas : Measurable f := continuous_abs.measurable
  have hmap_eq : μ.map f = (quantizedDist μ R c).map f := by
    dsimp only [μ]
    rw [hq, Measure.map_add _ _ hf_meas, Measure.map_add _ _ hf_meas,
      Measure.map_smul _ hf_meas.aemeasurable, Measure.map_smul _ hf_meas.aemeasurable,
      Measure.map_smul _ hf_meas.aemeasurable, Measure.map_smul _ hf_meas.aemeasurable,
      Measure.map_dirac' hf_meas, Measure.map_dirac' hf_meas,
      Measure.map_dirac' hf_meas, Measure.map_dirac' hf_meas]
    have hf_m2 : f (-2) = 2 := by dsimp [f]; norm_num
    have hf_1 : f 1 = 1 := by dsimp [f]; norm_num
    have hf_m1 : f (-1) = 1 := by dsimp [f]; norm_num
    have hf_2 : f 2 = 2 := by dsimp [f]; norm_num
    rw [hf_m2, hf_1, hf_m1, hf_2, add_comm]
  have hW0 : wassersteinDist 2 (μ.map f) ((quantizedDist μ R c).map f) ^ (2 : ℝ) = 0 := by
    rw [hmap_eq, wassersteinDist_def,
      TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist, ENNReal.toReal_zero,
      Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
  have hres0 : μ.restrict (R 0) = (1 / 2 : ℝ≥0∞) • Measure.dirac (-2 : ℝ) := by
    dsimp only [μ]
    rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      restrict_dirac_mem hR0_meas hm2_R0, restrict_dirac_notMem hR0_meas h1_not_R0,
      smul_zero, add_zero]
  have hres1 : μ.restrict (R 1) = (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) := by
    dsimp only [μ]
    rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      restrict_dirac_notMem hR1_meas hm2_not_R1, restrict_dirac_mem hR1_meas h1_R1,
      smul_zero, zero_add]
  have hstar : quantizeCoupling μ R c =
      (1 / 2 : ℝ≥0∞) • Measure.dirac ((-2 : ℝ), (-1 : ℝ)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), (2 : ℝ)) := by
    have hphi0 : Measurable fun x : ℝ ↦ (x, c 0) := measurable_id.prodMk measurable_const
    have hphi1 : Measurable fun x : ℝ ↦ (x, c 1) := measurable_id.prodMk measurable_const
    rw [quantizeCoupling_def, MeasureTheory.quantizationCoupling_def, Fin.sum_univ_two,
      hres0, hres1, Measure.map_smul _ hphi0.aemeasurable, Measure.map_smul _ hphi1.aemeasurable,
      Measure.map_dirac' hphi0, Measure.map_dirac' hphi1]
    simp [c]
  have hint : ∫ z : ℝ × ℝ, ‖f z.1 - f z.2‖ ^ (2 : ℝ) ∂(quantizeCoupling μ R c) = 1 := by
    have hint1 : Integrable (fun z : ℝ × ℝ ↦ ‖f z.1 - f z.2‖ ^ (2 : ℝ))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac ((-2 : ℝ), (-1 : ℝ))) :=
      (integrable_dirac (a := ((-2 : ℝ), (-1 : ℝ))) (by simp [eNorm_lt_top])).smul_measure
        (by norm_num)
    have hint2 : Integrable (fun z : ℝ × ℝ ↦ ‖f z.1 - f z.2‖ ^ (2 : ℝ))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), (2 : ℝ))) :=
      (integrable_dirac (a := ((1 : ℝ), (2 : ℝ))) (by simp [eNorm_lt_top])).smul_measure
        (by norm_num)
    rw [hstar, integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [f, Real.norm_eq_abs, Real.rpow_two, smul_eq_mul, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  exact ⟨hμ, hR, hc_inj, hbis, hvor, hW0, hint, by rw [hW0, hint]; norm_num⟩

/-! ### 6. Coordinatewise Bound-Propagation Max Formulas (Subsection 6.1, Eqs. (20)–(21)) -/

/-- Counterexample in `PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)` (`q = 2`, `ρ = 2`) showing
that coordinatewise sandwiching `bLo ≼ y ≼ bHi` allows `‖y‖ ^ 2 = 2 > 1 = max (‖bLo‖ ^ 2)
(‖bHi‖ ^ 2)`, and analogously coordinatewise linear sandwiching `A_lo m (u - 0) ≼ f u - f 0 ≼
A_hi m (u - 0)` across a measurable partition `S` with unit operator norms allows
`‖f u₀ - f 0‖ ^ 2 / ‖u₀ - 0‖ ^ 2 = 2 > 1`. -/
theorem bound_propagation_max_counterexample :
    let _ : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by simp⟩
    let F := PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)
    let bLo : F := WithLp.toLp (ENNReal.ofReal 2) ![-1, 0]
    let bHi : F := WithLp.toLp (ENNReal.ofReal 2) ![0, 1]
    let y : F := WithLp.toLp (ENNReal.ofReal 2) ![-1, 1]
    let π₀ : F →L[ℝ] ℝ := PiLp.proj (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ) 0
    let S : Fin 2 → Set F := ![{u | 0 ≤ u 0}, {u | u 0 < 0}]
    let A_lo : Fin 2 → (F →L[ℝ] F) := ![π₀.smulRight bLo, (-π₀).smulRight bLo]
    let A_hi : Fin 2 → (F →L[ℝ] F) := ![π₀.smulRight bHi, (-π₀).smulRight bHi]
    let f : F → F := fun u ↦ WithLp.toLp (ENNReal.ofReal 2) ![-|u 0|, |u 0|]
    let u₀ : F := WithLp.toLp (ENNReal.ofReal 2) ![1, 0]
    (∀ i : Fin 2, bLo i ≤ y i ∧ y i ≤ bHi i) ∧
    max (‖bLo‖ ^ (2 : ℝ)) (‖bHi‖ ^ (2 : ℝ)) = 1 ∧
    ‖y‖ ^ (2 : ℝ) = 2 ∧
    max (‖bLo‖ ^ (2 : ℝ)) (‖bHi‖ ^ (2 : ℝ)) < ‖y‖ ^ (2 : ℝ) ∧
    IsMeasurablePartitionOf Set.univ S ∧
    (∀ m : Fin 2, ∀ u ∈ S m, ∀ i : Fin 2,
      (A_lo m (u - 0)) i ≤ (f u - f 0) i ∧ (f u - f 0) i ≤ (A_hi m (u - 0)) i) ∧
    (∀ m : Fin 2, max (‖A_lo m‖ ^ (2 : ℝ)) (‖A_hi m‖ ^ (2 : ℝ)) ≤ 1) ∧
    ‖u₀ - 0‖ ^ (2 : ℝ) = 1 ∧
    ‖f u₀ - f 0‖ ^ (2 : ℝ) / ‖u₀ - 0‖ ^ (2 : ℝ) = 2 := by
  intro _ F bLo bHi y π₀ S A_lo A_hi f u₀
  have hsand_vec : ∀ i : Fin 2, bLo i ≤ y i ∧ y i ≤ bHi i := by
    intro i; fin_cases i <;> dsimp only [bLo, bHi, y] <;> simp
  have hbLo_norm : ‖bLo‖ ^ (2 : ℝ) = 1 := by
    rw [piLp_two_fin2_norm_rpow]; simp [bLo]
  have hbHi_norm : ‖bHi‖ ^ (2 : ℝ) = 1 := by
    rw [piLp_two_fin2_norm_rpow]; simp [bHi]
  have hmax_vec : max (‖bLo‖ ^ (2 : ℝ)) (‖bHi‖ ^ (2 : ℝ)) = 1 := by
    rw [hbLo_norm, hbHi_norm, max_self]
  have hy_norm : ‖y‖ ^ (2 : ℝ) = 2 := by
    rw [piLp_two_fin2_norm_rpow]; simp [y]; norm_num
  have hS : IsMeasurablePartitionOf Set.univ S := by
    refine ⟨⟨fun _ _ _ ↦ trivial, ?_, ?_⟩, Fin.forall_fin_two.2
      ⟨measurableSet_Ici.preimage π₀.continuous.measurable,
       measurableSet_Iio.preimage π₀.continuous.measurable⟩⟩
    · ext u
      simp only [mem_iUnion, mem_univ, iff_true, Fin.exists_fin_two, S, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_ofPred_eq]
      exact le_or_gt 0 (u 0)
    · refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h ↦ (h rfl).elim, fun _ ↦ ?_⟩,
        Fin.forall_fin_two.2 ⟨fun _ ↦ ?_, fun h ↦ (h rfl).elim⟩⟩
      · exact Set.disjoint_left.2 fun u (hu0 : 0 ≤ u 0) (hu1 : u 0 < 0) ↦
          not_lt_of_ge hu0 hu1
      · exact Set.disjoint_left.2 fun u (hu1 : u 0 < 0) (hu0 : 0 ≤ u 0) ↦
          not_lt_of_ge hu0 hu1
  have hf0 : f 0 = 0 :=
    PiLp.ext (Fin.forall_fin_two.2 ⟨by simp [f], by simp [f]⟩)
  have hsand_lin : ∀ m : Fin 2, ∀ u ∈ S m, ∀ i : Fin 2,
      (A_lo m (u - 0)) i ≤ (f u - f 0) i ∧ (f u - f 0) i ≤ (A_hi m (u - 0)) i := by
    simp only [sub_zero, hf0]
    refine Fin.forall_fin_two.2 ⟨fun u (hu : 0 ≤ u 0) ↦ Fin.forall_fin_two.2 ⟨?_, ?_⟩,
      fun u (hu : u 0 < 0) ↦ Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · simp only [A_lo, A_hi, π₀, f, Matrix.cons_val_zero,
        ContinuousLinearMap.smulRight_apply, abs_of_nonneg hu]
      rw [PiLp.smul_apply, PiLp.smul_apply, PiLp.proj_apply]
      simp [bLo, bHi, hu]
    · simp only [A_lo, A_hi, π₀, f, Matrix.cons_val_zero, Matrix.cons_val_one,
        ContinuousLinearMap.smulRight_apply, abs_of_nonneg hu]
      rw [PiLp.smul_apply, PiLp.smul_apply, PiLp.proj_apply]
      simp [bLo, bHi, hu]
    · simp only [A_lo, A_hi, π₀, f, Matrix.cons_val_one, Matrix.cons_val_zero,
        ContinuousLinearMap.smulRight_apply, neg_apply, abs_of_neg hu, neg_neg]
      rw [PiLp.smul_apply, PiLp.smul_apply, PiLp.proj_apply]
      simp [bLo, bHi, hu.le]
    · simp only [A_lo, A_hi, π₀, f, Matrix.cons_val_one, Matrix.cons_val_zero,
        ContinuousLinearMap.smulRight_apply, neg_apply, abs_of_neg hu]
      rw [PiLp.smul_apply, PiLp.smul_apply, PiLp.proj_apply]
      simp [bLo, bHi, hu.le]
  have hπ₀_le : ∀ u : F, |π₀ u| ≤ ‖u‖ := fun u ↦ by
    have hsq : (u 0) ^ 2 ≤ ‖u‖ ^ (2 : ℝ) := by
      rw [piLp_two_fin2_norm_rpow]
      linarith [sq_nonneg (u 1)]
    have h1 : (|u 0| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ (‖u‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      rw [Real.rpow_two, sq_abs]
      exact Real.rpow_le_rpow (sq_nonneg _) hsq (by positivity)
    rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel (by norm_num), Real.rpow_one,
      ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (by norm_num), Real.rpow_one] at h1
  have hbLo1 : ‖bLo‖ = 1 := by
    rw [← Real.rpow_one ‖bLo‖, ← mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
      Real.rpow_mul (norm_nonneg bLo), hbLo_norm]
    norm_num
  have hbHi1 : ‖bHi‖ = 1 := by
    rw [← Real.rpow_one ‖bHi‖, ← mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
      Real.rpow_mul (norm_nonneg bHi), hbHi_norm]
    norm_num
  have hop_le : ∀ m : Fin 2, max (‖A_lo m‖ ^ (2 : ℝ)) (‖A_hi m‖ ^ (2 : ℝ)) ≤ 1 := by
    have hnorm_π₀ : ‖π₀‖ ≤ 1 := π₀.opNorm_le_bound zero_le_one fun u ↦ by
      simpa [Real.norm_eq_abs] using hπ₀_le u
    have hlo : ∀ φ : F →L[ℝ] ℝ, ‖φ‖ ≤ 1 → ∀ v : F, ‖v‖ = 1 → ‖φ.smulRight v‖ ^ (2 : ℝ) ≤ 1 := by
      intro φ hφ v hv
      have hop : ‖φ.smulRight v‖ ≤ 1 := (φ.smulRight v).opNorm_le_bound zero_le_one fun u ↦ by
        simp only [ContinuousLinearMap.smulRight_apply, norm_smul, hv, mul_one, one_mul]
        exact (φ.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) hφ)
      exact (Real.rpow_le_rpow (norm_nonneg _) hop (by positivity)).trans_eq (by norm_num)
    have hneg : ‖-π₀‖ ≤ 1 := by rwa [norm_neg]
    exact Fin.forall_fin_two.2
      ⟨max_le (hlo π₀ hnorm_π₀ bLo hbLo1) (hlo π₀ hnorm_π₀ bHi hbHi1),
       max_le (hlo (-π₀) hneg bLo hbLo1) (hlo (-π₀) hneg bHi hbHi1)⟩
  have hu₀_norm : ‖u₀ - 0‖ ^ (2 : ℝ) = 1 := by
    rw [sub_zero, piLp_two_fin2_norm_rpow]; simp [u₀]
  have hfu₀_eq : f u₀ - f 0 = y := by
    rw [hf0, sub_zero]
    exact PiLp.ext (Fin.forall_fin_two.2 ⟨by simp [f, u₀, y], by simp [f, u₀, y]⟩)
  have hratio : ‖f u₀ - f 0‖ ^ (2 : ℝ) / ‖u₀ - 0‖ ^ (2 : ℝ) = 2 := by
    rw [hfu₀_eq, hy_norm, hu₀_norm, div_one]
  exact ⟨hsand_vec, hmax_vec, hy_norm, by rw [hmax_vec, hy_norm]; norm_num, hS, hsand_lin, hop_le,
    hu₀_norm, hratio⟩

/-! ### 7. Limit Oscillation Under Contractive Dynamics (Theorem 7.1(ii)) -/

/-- Counterexample showing that under all hypotheses of the contractive stochastic dynamical error
theorem (`ρ = 2`, `L_f = 1 / 2 < 1`, `ε = 1 > 0`, and quantization error bounded by `1` at every
step), alternating time-varying single-cell centers produce `d (2 * m + 1) = 1 / 2` and
`d (2 * m + 2) = 0`, so the Wasserstein error sequence does not converge in `ℝ`. -/
theorem contractiveDynamics_limit_oscillation_counterexample :
    let _ : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by simp⟩
    let Z := WithLp (ENNReal.ofReal 2) (ℝ × ℝ)
    let μ₀ : Measure ℝ := Measure.dirac (0 : ℝ)
    let μW : Measure ℝ := Measure.dirac (0 : ℝ)
    let f : Z → ℝ := fun z ↦ (1 / 2 : ℝ) * z.fst
    let N : ℕ → ℕ := fun _ ↦ 1
    let R : ∀ t, Fin (N t) → Set Z := fun _ _ ↦ Set.univ
    let c : ∀ t, Fin (N t) → Z := fun t _ ↦
      if Even t then WithLp.toLp (ENNReal.ofReal 2) (1, 0)
      else WithLp.toLp (ENNReal.ofReal 2) (0, 0)
    let d : ℕ → ℝ := fun t ↦
      wassersteinDist 2 (actualStateDist 2 μ₀ μW f t) (approxStateDist 2 μ₀ μW f N R c t)
    IsFiniteMomentProb 2 Set.univ μ₀ ∧
    IsFiniteMomentProb 2 Set.univ μW ∧
    Measurable f ∧
    (1 / 2 : ℝ) < 1 ∧
    (∀ z₁ z₂ : Z, ‖f z₁ - f z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖) ∧
    (∀ t : ℕ, IsMeasurablePartitionOf (jointStateNoiseSet 2 Set.univ Set.univ) (R t)) ∧
    (∀ t : ℕ, quantizationError 2 (approxJointDist 2 μ₀ μW f N R c t) (R t) (c t) ≤ 1) ∧
    (∀ m : ℕ, d (2 * m + 1) = 1 / 2 ∧ d (2 * m + 2) = 0) ∧
    ¬ ∃ l : ℝ, Tendsto d atTop (𝓝 l) := by
  intro _ Z μ₀ μW f N R c d
  have hμ₀ : IsFiniteMomentProb 2 Set.univ μ₀ :=
    ⟨Measure.dirac.isProbabilityMeasure, by simp, TauCeti.hasFiniteMoment_dirac _ _⟩
  have hμW : IsFiniteMomentProb 2 Set.univ μW :=
    ⟨Measure.dirac.isProbabilityMeasure, by simp, TauCeti.hasFiniteMoment_dirac _ _⟩
  have hf_meas : Measurable f :=
    measurable_const.mul (measurable_fst.comp (WithLp.measurable_ofLp _ _))
  have hf_lip : ∀ z₁ z₂ : Z, ‖f z₁ - f z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    intro z₁ z₂
    have hdiff : z₁ - z₂ =
        WithLp.toLp (ENNReal.ofReal 2) (z₁.fst - z₂.fst, z₁.snd - z₂.snd) := rfl
    have hfst_le : |z₁.fst - z₂.fst| ≤ ‖z₁ - z₂‖ := by
      rw [hdiff, withLp_two_real_prod_norm, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (z₁.snd - z₂.snd)])
    have hf_eq : ‖f z₁ - f z₂‖ = (1 / 2 : ℝ) * |z₁.fst - z₂.fst| := by
      have hsub : f z₁ - f z₂ = (1 / 2 : ℝ) * (z₁.fst - z₂.fst) := by dsimp [f]; ring
      rw [hsub, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [hf_eq]
    exact mul_le_mul_of_nonneg_left hfst_le (by positivity)
  have hjoint_univ : jointStateNoiseSet 2 (Set.univ : Set ℝ) (Set.univ : Set ℝ) = Set.univ := by
    ext z; simp
  have hR_part :
      ∀ t : ℕ, IsMeasurablePartitionOf (jointStateNoiseSet 2 Set.univ Set.univ) (R t) := by
    intro t
    rw [hjoint_univ]
    exact isMeasurablePartitionOf_univ_singleton
  have hact : ∀ t : ℕ, actualStateDist 2 μ₀ μW f t = Measure.dirac (0 : ℝ) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [actualStateDist_succ, ih, jointMeasure_dirac_dirac, Measure.map_dirac' hf_meas]
      simp [f]
  have happrox : ∀ t : ℕ, approxStateDist 2 μ₀ μW f N R c t =
      if Even t then Measure.dirac (0 : ℝ) else Measure.dirac (1 / 2 : ℝ) := by
    intro t
    induction t with
    | zero => simp [μ₀]
    | succ t ih =>
      rw [approxStateDist_succ]
      let x_t : ℝ := if Even t then 0 else 1 / 2
      have hih_eq : approxStateDist 2 μ₀ μW f N R c t = Measure.dirac x_t := by
        dsimp only [x_t]
        rw [ih]
        split_ifs <;> rfl
      have hjoint_t : jointMeasure 2 (approxStateDist 2 μ₀ μW f N R c t) μW =
          Measure.dirac (WithLp.toLp (ENNReal.ofReal 2) (x_t, (0 : ℝ))) := by
        rw [hih_eq, jointMeasure_dirac_dirac]
      have hRt : IsMeasurablePartitionOf Set.univ (R t) := isMeasurablePartitionOf_univ_singleton
      have hq_t : quantizedDist (jointMeasure 2 (approxStateDist 2 μ₀ μW f N R c t) μW)
          (R t) (c t) = Measure.dirac (c t 0) := by
        rw [hjoint_t, quantizedDist_eq_sum_dirac hRt (c t) (by simp)]
        simp [R, N]
      rw [hq_t, Measure.map_dirac' hf_meas]
      by_cases hev : Even t
      · have hnot_succ : ¬ Even (t + 1) := by simpa [Nat.even_add_one] using hev
        simp [c, hev, hnot_succ, f]
      · have hev_succ : Even (t + 1) := by simpa [Nat.even_add_one] using hev
        simp [c, hev, hev_succ, f]
  have hquant :
      ∀ t : ℕ, quantizationError 2 (approxJointDist 2 μ₀ μW f N R c t) (R t) (c t) ≤ 1 := by
    intro t
    rw [approxJointDist_def, happrox t]
    by_cases hev : Even t
    · simp only [hev, ↓reduceIte]
      rw [jointMeasure_dirac_dirac, quantizationError_def]
      simp only [N, R, c, hev, ↓reduceIte, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_singleton, setIntegral_univ, integral_dirac]
      have hdiff : WithLp.toLp (ENNReal.ofReal 2) ((0 : ℝ), (0 : ℝ)) -
          WithLp.toLp (ENNReal.ofReal 2) ((1 : ℝ), (0 : ℝ)) =
          WithLp.toLp (ENNReal.ofReal 2) ((-1 : ℝ), (0 : ℝ)) := by
        apply (WithLp.equiv _ _).injective
        ext <;> simp
      rw [hdiff, withLp_two_real_prod_norm]
      norm_num
    · simp only [hev, ↓reduceIte]
      rw [jointMeasure_dirac_dirac, quantizationError_def]
      simp only [N, R, c, hev, ↓reduceIte, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_singleton, setIntegral_univ, integral_dirac]
      have hdiff : WithLp.toLp (ENNReal.ofReal 2) ((1 / 2 : ℝ), (0 : ℝ)) -
          WithLp.toLp (ENNReal.ofReal 2) ((0 : ℝ), (0 : ℝ)) =
          WithLp.toLp (ENNReal.ofReal 2) ((1 / 2 : ℝ), (0 : ℝ)) := by
        apply (WithLp.equiv _ _).injective
        ext <;> simp
      rw [hdiff, withLp_two_real_prod_norm]
      norm_num
  have hd_vals : ∀ m : ℕ, d (2 * m + 1) = 1 / 2 ∧ d (2 * m + 2) = 0 := by
    intro m
    have hodd : ¬ Even (2 * m + 1) := by simp
    have hev : Even (2 * m + 2) := ⟨m + 1, by ring⟩
    constructor
    · dsimp only [d]
      rw [hact (2 * m + 1), happrox (2 * m + 1),
        ite_eq_right_iff.mpr fun h ↦ (hodd h).elim,
        wassersteinDist_dirac_dirac (by norm_num : (1 : ℝ) ≤ 2), Real.norm_eq_abs]
      norm_num
    · dsimp only [d]
      rw [hact (2 * m + 2), happrox (2 * m + 2),
        ite_eq_left_iff.mpr fun h ↦ (h hev).elim,
        wassersteinDist_dirac_dirac (by norm_num : (1 : ℝ) ≤ 2)]
      simp
  have hno_lim : ¬ ∃ l : ℝ, Tendsto d atTop (𝓝 l) := by
    rintro ⟨l, hl⟩
    have hsub1 : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
      tendsto_atTop_mono (fun m ↦ show m ≤ 2 * m + 1 by omega) tendsto_id
    have hsub2 : Tendsto (fun m : ℕ ↦ 2 * m + 2) atTop atTop :=
      tendsto_atTop_mono (fun m ↦ show m ≤ 2 * m + 2 by omega) tendsto_id
    have hl1 : Tendsto (fun m : ℕ ↦ d (2 * m + 1)) atTop (𝓝 l) := hl.comp hsub1
    have hl2 : Tendsto (fun m : ℕ ↦ d (2 * m + 2)) atTop (𝓝 l) := hl.comp hsub2
    have hc1 : Tendsto (fun m : ℕ ↦ d (2 * m + 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
      simpa only [(hd_vals _).1] using (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    have hc2 : Tendsto (fun m : ℕ ↦ d (2 * m + 2)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [(hd_vals _).2] using (tendsto_const_nhds (x := (0 : ℝ)))
    have heq1 : l = 1 / 2 := tendsto_nhds_unique hl1 hc1
    have heq2 : l = 0 := tendsto_nhds_unique hl2 hc2
    linarith
  exact ⟨hμ₀, hμW, hf_meas, by norm_num, hf_lip, hR_part, hquant, hd_vals, hno_lim⟩

/-! ### 8. Nominal vs. Unknown True Quantization Under Ambiguity (Remark 6) -/

/-- Counterexample showing that for nominal distributions `ν₀ = δ_0`, `νW = δ_0` with radii
`θ₀ = 1`, `θW = 0` and true distributions `μ₀ = δ_1 ∈ ambiguityBall 2 Set.univ ν₀ 1`,
`μW = δ_0 ∈ ambiguityBall 2 Set.univ νW 0`, the nominal ambiguity-ball bound equals `1` and bounds
`wassersteinDist 2 ((jointMeasure 2 μ₀ μW).map f) ((quantizedDist (jointMeasure 2 ν₀ νW) R c).map
f) = 1`, whereas quantizing the unknown true joint measure gives `9 > 1`. -/
theorem ambiguousInitialNoise_trueQuantization_counterexample :
    let _ : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by simp⟩
    let Z := WithLp (ENNReal.ofReal 2) (ℝ × ℝ)
    let ν₀ : Measure ℝ := Measure.dirac (0 : ℝ)
    let νW : Measure ℝ := Measure.dirac (0 : ℝ)
    let μ₀ : Measure ℝ := Measure.dirac (1 : ℝ)
    let μW : Measure ℝ := Measure.dirac (0 : ℝ)
    let f : Z → ℝ := fun z ↦ z.fst
    let R : Fin 2 → Set Z := ![{z | z.fst ≤ 1 / 2}, {z | 1 / 2 < z.fst}]
    let c : Fin 2 → Z :=
      ![WithLp.toLp (ENNReal.ofReal 2) (0, 0), WithLp.toLp (ENNReal.ofReal 2) (10, 0)]
    IsFiniteMomentProb 2 Set.univ ν₀ ∧
    IsFiniteMomentProb 2 Set.univ νW ∧
    μ₀ ∈ ambiguityBall 2 Set.univ ν₀ 1 ∧
    μW ∈ ambiguityBall 2 Set.univ νW 0 ∧
    IsMeasurablePartitionOf (jointStateNoiseSet 2 Set.univ Set.univ) R ∧
    HasGlobalNormLinearization 2 (jointStateNoiseSet 2 Set.univ Set.univ) f c
      (fun _ ↦ 1) (fun _ ↦ 0) ∧
    quantizationError 2 (jointMeasure 2 ν₀ νW) R c = 0 ∧
    (1 * (1 + 0 + quantizationError 2 (jointMeasure 2 ν₀ νW) R c) ^ (2 : ℝ) + 0) ^
      (1 / (2 : ℝ)) = 1 ∧
    wassersteinDist 2 ((jointMeasure 2 μ₀ μW).map f)
      ((quantizedDist (jointMeasure 2 ν₀ νW) R c).map f) = 1 ∧
    wassersteinDist 2 ((jointMeasure 2 μ₀ μW).map f)
      ((quantizedDist (jointMeasure 2 μ₀ μW) R c).map f) = 9 := by
  intro _ Z ν₀ νW μ₀ μW f R c
  have hν₀ : IsFiniteMomentProb 2 Set.univ ν₀ :=
    ⟨Measure.dirac.isProbabilityMeasure, by simp, TauCeti.hasFiniteMoment_dirac _ _⟩
  have hνW : IsFiniteMomentProb 2 Set.univ νW :=
    ⟨Measure.dirac.isProbabilityMeasure, by simp, TauCeti.hasFiniteMoment_dirac _ _⟩
  have hμ₀_prob : IsFiniteMomentProb 2 Set.univ μ₀ :=
    ⟨Measure.dirac.isProbabilityMeasure, by simp, TauCeti.hasFiniteMoment_dirac _ _⟩
  have hμ₀_mem : μ₀ ∈ ambiguityBall 2 Set.univ ν₀ 1 := by
    let _ : IsProbabilityMeasure ν₀ := hν₀.isProbabilityMeasure
    rw [mem_ambiguityBall_iff_real hν₀.hasFiniteMoment zero_le_one]
    refine ⟨hμ₀_prob, ?_⟩
    rw [wassersteinDist_dirac_dirac (by norm_num : (1 : ℝ) ≤ 2), Real.norm_eq_abs]
    norm_num
  have hμW_mem : μW ∈ ambiguityBall 2 Set.univ νW 0 := by
    let _ : IsProbabilityMeasure νW := hνW.isProbabilityMeasure
    exact self_mem_ambiguityBall 2 Set.univ νW 0 hνW.compl_eq_zero
  have hjoint_univ : jointStateNoiseSet 2 (Set.univ : Set ℝ) (Set.univ : Set ℝ) = Set.univ := by
    ext z; simp
  have hf_meas : Measurable f := measurable_fst.comp (WithLp.measurable_ofLp _ _)
  have hR0_meas : MeasurableSet (R 0) := measurableSet_Iic.preimage hf_meas
  have hR1_meas : MeasurableSet (R 1) := measurableSet_Ioi.preimage hf_meas
  have hR_univ : IsMeasurablePartitionOf Set.univ R := by
    refine ⟨⟨fun _ _ _ ↦ trivial, ?_, ?_⟩, Fin.forall_fin_two.2 ⟨hR0_meas, hR1_meas⟩⟩
    · ext z
      simp only [mem_iUnion, mem_univ, iff_true, Fin.exists_fin_two, R, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_ofPred_eq]
      exact le_or_gt z.fst (1 / 2)
    · refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h ↦ (h rfl).elim, fun _ ↦ ?_⟩,
        Fin.forall_fin_two.2 ⟨fun _ ↦ ?_, fun h ↦ (h rfl).elim⟩⟩
      · exact Set.disjoint_left.2 fun z (hz0 : z.fst ≤ 1 / 2) (hz1 : 1 / 2 < z.fst) ↦
          not_lt_of_ge hz0 hz1
      · exact Set.disjoint_left.2 fun z (hz1 : 1 / 2 < z.fst) (hz0 : z.fst ≤ 1 / 2) ↦
          not_lt_of_ge hz0 hz1
  have hR : IsMeasurablePartitionOf (jointStateNoiseSet 2 Set.univ Set.univ) R := by
    rwa [hjoint_univ]
  have hlin : HasGlobalNormLinearization 2 (jointStateNoiseSet 2 Set.univ Set.univ) f c
      (fun _ ↦ 1) (fun _ ↦ 0) := by
    refine ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl, fun k z _ ↦ ?_⟩
    simp only [one_mul, add_zero]
    have hdiff : z - c k =
        WithLp.toLp (ENNReal.ofReal 2) (z.fst - (c k).fst, z.snd - (c k).snd) := rfl
    have hfst_le : ‖f z - f (c k)‖ ≤ ‖z - c k‖ := by
      dsimp only [f]
      rw [Real.norm_eq_abs, hdiff, withLp_two_real_prod_norm, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (z.snd - (c k).snd)])
    exact Real.rpow_le_rpow (norm_nonneg _) hfst_le (by positivity)
  let z0 : Z := WithLp.toLp (ENNReal.ofReal 2) (0, 0)
  let z1 : Z := WithLp.toLp (ENNReal.ofReal 2) (1, 0)
  let z10 : Z := WithLp.toLp (ENNReal.ofReal 2) (10, 0)
  have hν_joint : jointMeasure 2 ν₀ νW = Measure.dirac z0 := jointMeasure_dirac_dirac 2 0 0
  have hμ_joint : jointMeasure 2 μ₀ μW = Measure.dirac z1 := jointMeasure_dirac_dirac 2 1 0
  have hz0_R0 : z0 ∈ R 0 := by simp [R, z0]
  have hz0_not_R1 : z0 ∉ R 1 := by simp [R, z0]
  have hz1_not_R0 : z1 ∉ R 0 := by simp [R, z1]; norm_num
  have hz1_R1 : z1 ∈ R 1 := by simp [R, z1]; norm_num
  have hq_err_nom : quantizationError 2 (jointMeasure 2 ν₀ νW) R c = 0 := by
    rw [hν_joint, quantizationError_def, Fin.sum_univ_two,
      setIntegral_dirac_mem (by fun_prop) hR0_meas hz0_R0,
      setIntegral_dirac_notMem (by fun_prop) hR1_meas hz0_not_R1]
    simp [c, z0]
  have hbound_nom :
      (1 * (1 + 0 + quantizationError 2 (jointMeasure 2 ν₀ νW) R c) ^ (2 : ℝ) + 0) ^
        (1 / (2 : ℝ)) = 1 := by
    rw [hq_err_nom]; norm_num
  have hq_nom : quantizedDist (jointMeasure 2 ν₀ νW) R c = Measure.dirac z0 := by
    rw [hν_joint, quantizedDist_eq_sum_dirac hR_univ c (by simp), Fin.sum_univ_two,
      Measure.dirac_apply' _ hR0_meas, indicator_of_mem hz0_R0,
      Measure.dirac_apply' _ hR1_meas, indicator_of_notMem hz0_not_R1]
    simp [c, z0]
  have hq_true : quantizedDist (jointMeasure 2 μ₀ μW) R c = Measure.dirac z10 := by
    rw [hμ_joint, quantizedDist_eq_sum_dirac hR_univ c (by simp), Fin.sum_univ_two,
      Measure.dirac_apply' _ hR0_meas, indicator_of_notMem hz1_not_R0,
      Measure.dirac_apply' _ hR1_meas, indicator_of_mem hz1_R1]
    simp [c, z10]
  have hW_nom : wassersteinDist 2 ((jointMeasure 2 μ₀ μW).map f)
      ((quantizedDist (jointMeasure 2 ν₀ νW) R c).map f) = 1 := by
    rw [hq_nom, hμ_joint, Measure.map_dirac' hf_meas, Measure.map_dirac' hf_meas,
      wassersteinDist_dirac_dirac (by norm_num : (1 : ℝ) ≤ 2)]
    simp [f, z1, z0]
  have hW_true : wassersteinDist 2 ((jointMeasure 2 μ₀ μW).map f)
      ((quantizedDist (jointMeasure 2 μ₀ μW) R c).map f) = 9 := by
    rw [hq_true, hμ_joint, Measure.map_dirac' hf_meas, Measure.map_dirac' hf_meas,
      wassersteinDist_dirac_dirac (by norm_num : (1 : ℝ) ≤ 2)]
    change ‖(1 : ℝ) - 10‖ = 9
    rw [Real.norm_eq_abs]
    norm_num
  exact ⟨hν₀, hνW, hμ₀_mem, hμW_mem, hR, hlin, hq_err_nom, hbound_nom, hW_nom, hW_true⟩

/-- Strict-positive-radii variant (`θ₀ = 1 > 0` and `θW = 1 > 0`) showing that the nominal
ambiguity-ball bound equals `2` and upper-bounds the nominal quantized pushforward distance `1`,
whereas quantizing the unknown true joint measure yields pushforward distance `9 > 2`. -/
theorem ambiguousInitialNoise_trueQuantization_posRadii_counterexample :
    let _ : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by simp⟩
    let Z := WithLp (ENNReal.ofReal 2) (ℝ × ℝ)
    let ν₀ : Measure ℝ := Measure.dirac (0 : ℝ)
    let νW : Measure ℝ := Measure.dirac (0 : ℝ)
    let μ₀ : Measure ℝ := Measure.dirac (1 : ℝ)
    let μW : Measure ℝ := Measure.dirac (0 : ℝ)
    let f : Z → ℝ := fun z ↦ z.fst
    let R : Fin 2 → Set Z := ![{z | z.fst ≤ 1 / 2}, {z | 1 / 2 < z.fst}]
    let c : Fin 2 → Z :=
      ![WithLp.toLp (ENNReal.ofReal 2) (0, 0), WithLp.toLp (ENNReal.ofReal 2) (10, 0)]
    IsFiniteMomentProb 2 Set.univ ν₀ ∧
    IsFiniteMomentProb 2 Set.univ νW ∧
    μ₀ ∈ ambiguityBall 2 Set.univ ν₀ 1 ∧
    μW ∈ ambiguityBall 2 Set.univ νW 1 ∧
    IsMeasurablePartitionOf (jointStateNoiseSet 2 Set.univ Set.univ) R ∧
    HasGlobalNormLinearization 2 (jointStateNoiseSet 2 Set.univ Set.univ) f c
      (fun _ ↦ 1) (fun _ ↦ 0) ∧
    (1 * (1 + 1 + quantizationError 2 (jointMeasure 2 ν₀ νW) R c) ^ (2 : ℝ) + 0) ^
      (1 / (2 : ℝ)) = 2 ∧
    wassersteinDist 2 ((jointMeasure 2 μ₀ μW).map f)
      ((quantizedDist (jointMeasure 2 ν₀ νW) R c).map f) = 1 ∧
    wassersteinDist 2 ((jointMeasure 2 μ₀ μW).map f)
      ((quantizedDist (jointMeasure 2 μ₀ μW) R c).map f) = 9 := by
  intro _ Z ν₀ νW μ₀ μW f R c
  rcases ambiguousInitialNoise_trueQuantization_counterexample with
    ⟨hν₀, hνW, hμ₀_mem, _, hR, hlin, hq_err, _, hW_nom, hW_true⟩
  have hμW_mem : μW ∈ ambiguityBall 2 Set.univ νW 1 := by
    let _ : IsProbabilityMeasure νW := hνW.isProbabilityMeasure
    exact self_mem_ambiguityBall 2 Set.univ νW 1 hνW.compl_eq_zero
  have hbound :
      (1 * (1 + 1 + quantizationError 2 (jointMeasure 2 ν₀ νW) R c) ^ (2 : ℝ) + 0) ^
        (1 / (2 : ℝ)) = 2 := by
    rw [hq_err]; norm_num
  exact ⟨hν₀, hνW, hμ₀_mem, hμW_mem, hR, hlin, hbound, hW_nom, hW_true⟩

end Papers.arxiv_2506_08689
