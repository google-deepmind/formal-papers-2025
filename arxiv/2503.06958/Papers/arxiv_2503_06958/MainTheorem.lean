module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chihiro Oguri, Mao Shinoda, "On the
   stability of the penalty function for the $\mathbb{Z}^2$-hard square shift", arXiv:2503.06958
   (v3), https://arxiv.org/abs/2503.06958v3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06958.Surgery
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Stability of the Penalty Function for Single-Site Fillable $\mathbb{Z}^2$ SFTs (Theorem 1)

This module completes the proof of Theorem 1 of Chihiro Oguri and Mao
Shinoda, *On the stability of the penalty function for a nearest-neighbor $\mathbb{Z}^2$ subshift
of finite type with the single-site fillability* (`arXiv:2503.06958v3`):

* Integral representation of the penalty function $\int f \, d\mu = -\mu(I^c)$ and the countable
  shift-preimage characterization $X_F^c = \bigcup_{\boldsymbol{u} \in \mathbb{Z}^2}
  (\sigma^{\boldsymbol{u}})^{-1}(I^c)$, showing that any shift-invariant probability measure $\mu$
  with $\mu(I^c) = 0$ satisfies $\mu(X_F) = 1$ and $\mathrm{supp}(\mu) \subseteq X_F$.
* **Case 1 ($\mu(I^c) \ge 1/2$, Section 3, p. 5, lines 370–382)**: For $\|f - g\|_{\mathrm{Lip}} <
  \varepsilon < 1/4$ and any measure $\nu$ supported on $X_F$, $\int g \, d\mu \le
  \varepsilon - 1/2 < -\varepsilon \le \int g \, d\nu$, so $\mu$ is not $g$-maximizing
  (`integral_lt_of_half_le_measure_compl_goodSet`).
* **Case 2 and Empirical Measure Weak\* Limit (Section 3, pp. 5–12, lines 385–781)**: Empirical
  probability measures $\nu_N(\tilde{\underline{x}}) = \frac{1}{|\Lambda_N|}
  \sum_{\boldsymbol{u} \in \Lambda_N} \delta_{\sigma^{\boldsymbol{u}}\tilde{\underline{x}}}$ on
  Følner boxes $\Lambda_N$, 1D telescoping shift-invariance bounds along $\boldsymbol{e}_1$ and
  $\boldsymbol{e}_2$, weak\* cluster points $\nu \in \mathcal{M}_\sigma(\mathcal{A}^{\mathbb{Z}^2})$
  supported on $X_F$, and the quantitative improvement inequality
  $\int g \, d\mu + \frac{1}{2}\mu(I^c) \le \int g \, d\nu$
  (`exists_invariantMeasure_supported_on_ofForbidden_integral_ge`).
* **Theorem 1 (`\label{stability}`, Section 1, p. 3, lines 187–191)**: Both the explicit
  $\varepsilon = 1/64$ stability theorem
  (`maximizingMeasures_support_subset_of_lipNorm_sub_lt_one_div_64`) and the existential stability
  theorem (`exists_eps_maximizingMeasures_support_subset_of_isSingleSiteFillableFor`,
  `exists_eps_maximizingMeasures_support_subset_of_isSingleSiteFillable`), together with concrete
  instantiations on the $\mathbb{Z}^2$ hard square shift
  (`exists_eps_maximizingMeasures_support_subset_hardSquareShift`) and the $k$-checkerboard shift
  for $k \ge 5$ (`exists_eps_maximizingMeasures_support_subset_checkerboardShift`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_06958

open Filter Function MeasureTheory MeasureTheory.Measure Set SymbolicDynamics
  SymbolicDynamics.FullShift Topology
open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### 1. Penalty Integral, Support on $X_F$, and Case 1 ($\mu(I^c) \ge 1/2$) -/

section PenaltyIntegralAndCase1

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
  [MeasurableSpace A] [BorelSpace A] {F : Finset (Pattern A (ℤ × ℤ))}

omit [TopologicalSpace A] [DiscreteTopology A] [Finite A] [MeasurableSpace A] [BorelSpace A] in
/-- The penalty function is the negative indicator of $I^c = (\mathrm{goodSet}\ F)^c$. -/
theorem penaltyFn_eq_neg_indicator_compl_goodSet (F : Finset (Pattern A (ℤ × ℤ))) :
    penaltyFn F = fun x => -(goodSet F)ᶜ.indicator (fun _ => (1 : ℝ)) x := by
  ext x
  by_cases hx : x ∈ (goodSet F)ᶜ
  · rw [Set.indicator_of_mem hx, mem_compl_goodSet_iff.mp hx]
  · rw [Set.indicator_of_notMem hx, neg_zero]
    exact mem_goodSet_iff.mp (Set.notMem_compl_iff.mp hx)

omit [Finite A] [MeasurableSpace A] [BorelSpace A] in
theorem isClosed_goodSet (hF : IsNearestNeighborForbiddenSet F) : IsClosed (goodSet F) := by
  rw [goodSet_def]; exact isClosed_singleton.preimage (continuous_penaltyFn hF)

omit [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A] [BorelSpace A] in
private lemma measure_eq_zero_of_measureReal_eq_zero
    {μ : ProbabilityMeasure (ℤ × ℤ → A)} {s : Set (ℤ × ℤ → A)}
    (h : (μ : Measure (ℤ × ℤ → A)).real s = 0) :
    (μ : Measure (ℤ × ℤ → A)) s = 0 := by
  rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h
  exact h.resolve_right (measure_ne_top (μ : Measure (ℤ × ℤ → A)) s)

/-- For any probability measure $\mu$ on $\mathcal{A}^{\mathbb{Z}^2}$,
$\int f \, d\mu = -\mu(I^c)$. -/
theorem integral_penaltyFn_eq_neg_measure_compl_goodSet
    (hF : IsNearestNeighborForbiddenSet F) (μ : ProbabilityMeasure (ℤ × ℤ → A)) :
    ∫ x, penaltyFn F x ∂(μ : Measure (ℤ × ℤ → A)) =
      -((μ : Measure (ℤ × ℤ → A)).real (goodSet F)ᶜ) := by
  rw [penaltyFn_eq_neg_indicator_compl_goodSet, integral_neg,
    integral_indicator_const (1 : ℝ) (isClosed_goodSet hF).measurableSet.compl,
    smul_eq_mul, mul_one]

omit [Finite A] [MeasurableSpace A] [BorelSpace A] in
/-- The complement of $X_F$ is the countable union of shift preimages of
$I^c = (\mathrm{goodSet}\ F)^c$. -/
theorem compl_ofForbidden_eq_iUnion_preimage_compl_goodSet (F : Finset (Pattern A (ℤ × ℤ))) :
    ((Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ))) : Set (ℤ × ℤ → A)))ᶜ =
      ⋃ u : ℤ × ℤ, shift u ⁻¹' (goodSet F)ᶜ := by
  ext x
  simp only [Set.mem_compl_iff, SetLike.mem_coe,
    mem_ofForbidden_iff_forall_penaltyFn_shift_eq_zero, not_forall,
    Set.mem_iUnion, Set.mem_preimage, mem_goodSet_iff]

/-- If a shift-invariant probability measure $\mu$ assigns measure zero to $I^c$, then it assigns
measure zero to $X_F^c$, full measure $1$ to $X_F$, and its topological support is contained in
$X_F$. -/
theorem measure_compl_ofForbidden_eq_zero_of_measure_compl_goodSet_eq_zero
    (hF : IsNearestNeighborForbiddenSet F) {μ : ProbabilityMeasure (ℤ × ℤ → A)}
    (hμ : μ ∈ shiftInvariantMeasures A)
    (hnull : (μ : Measure (ℤ × ℤ → A)) (goodSet F)ᶜ = 0) :
    (μ : Measure (ℤ × ℤ → A))
      ((Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ))) : Set (ℤ × ℤ → A)))ᶜ = 0 := by
  have hmeas : MeasurableSet (goodSet F)ᶜ := (isClosed_goodSet hF).measurableSet.compl
  rw [compl_ofForbidden_eq_iUnion_preimage_compl_goodSet, measure_iUnion_null_iff]
  intro u
  rw [(mem_shiftInvariantMeasures_iff.mp hμ u).measure_preimage hmeas.nullMeasurableSet, hnull]

theorem measure_ofForbidden_eq_one_of_measure_compl_goodSet_eq_zero
    (hF : IsNearestNeighborForbiddenSet F) {μ : ProbabilityMeasure (ℤ × ℤ → A)}
    (hμ : μ ∈ shiftInvariantMeasures A)
    (hnull : (μ : Measure (ℤ × ℤ → A)) (goodSet F)ᶜ = 0) :
    (μ : Measure (ℤ × ℤ → A))
      (Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ))) : Set (ℤ × ℤ → A)) = 1 := by
  have hclosed : IsClosed
      (Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ))) : Set (ℤ × ℤ → A)) :=
    (Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ)))).isClosed
  have hcompl := measure_compl_ofForbidden_eq_zero_of_measure_compl_goodSet_eq_zero hF hμ hnull
  have hsum := measure_add_measure_compl (μ := (μ : Measure (ℤ × ℤ → A))) hclosed.measurableSet
  rw [hcompl, add_zero, measure_univ] at hsum
  exact hsum

theorem support_subset_ofForbidden_of_measure_compl_goodSet_eq_zero
    (hF : IsNearestNeighborForbiddenSet F) {μ : ProbabilityMeasure (ℤ × ℤ → A)}
    (hμ : μ ∈ shiftInvariantMeasures A)
    (hnull : (μ : Measure (ℤ × ℤ → A)) (goodSet F)ᶜ = 0) :
    (μ : Measure (ℤ × ℤ → A)).support ⊆
      (Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ))) : Set (ℤ × ℤ → A)) := by
  refine support_subset_of_isClosed
    (Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ)))).isClosed ?_
  rw [mem_ae_iff]
  exact measure_compl_ofForbidden_eq_zero_of_measure_compl_goodSet_eq_zero hF hμ hnull

omit [BorelSpace A] in
/-- Conversely, if $\mathrm{supp}(\nu) \subseteq X_F$, then $\nu(I^c) = 0$. -/
theorem measure_compl_goodSet_eq_zero_of_support_subset_ofForbidden
    {ν : ProbabilityMeasure (ℤ × ℤ → A)}
    (hsupp : (ν : Measure (ℤ × ℤ → A)).support ⊆
      (Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ))) : Set (ℤ × ℤ → A))) :
    (ν : Measure (ℤ × ℤ → A)) (goodSet F)ᶜ = 0 := by
  have hsub : (goodSet F)ᶜ ⊆ (ν : Measure (ℤ × ℤ → A)).supportᶜ := by
    intro x hx hmem
    have h0 := mem_ofForbidden_iff_forall_penaltyFn_shift_eq_zero.mp (hsupp hmem) (0 : ℤ × ℤ)
    rw [shift_zero] at h0
    exact hx (mem_goodSet_iff.mpr h0)
  exact measure_mono_null hsub measure_compl_support

/-- For $\|f - g\|_{\mathrm{Lip}} < \varepsilon$ and any probability measure $\mu$,
$\int g \, d\mu \le \varepsilon - \mu(I^c)$ (Section 3, p. 5, lines 373–377). -/
theorem integral_le_sub_measure_compl_goodSet (hF : IsNearestNeighborForbiddenSet F)
    {g : (ℤ × ℤ → A) → ℝ} {ε : ℝ} (hg : IsLipschitz g)
    (hfg : lipNorm (penaltyFn F - g) < ε) (μ : ProbabilityMeasure (ℤ × ℤ → A)) :
    ∫ x, g x ∂(μ : Measure (ℤ × ℤ → A)) ≤
      ε - (μ : Measure (ℤ × ℤ → A)).real (goodSet F)ᶜ := by
  have hf := isLipschitz_penaltyFn hF
  have hint_g : Integrable g (μ : Measure (ℤ × ℤ → A)) :=
    hg.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hint_f : Integrable (penaltyFn F) (μ : Measure (ℤ × ℤ → A)) :=
    (continuous_penaltyFn hF).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace (penaltyFn F))
  have hle : ∫ x, g x ∂(μ : Measure (ℤ × ℤ → A)) ≤
      ∫ x, (penaltyFn F x + ε) ∂(μ : Measure (ℤ × ℤ → A)) := by
    refine integral_mono hint_g (hint_f.add (integrable_const ε)) fun x => ?_
    have hlt := (abs_lt.mp (abs_sub_lt_of_lipNorm_sub_lt hf hg hfg x)).1
    linarith
  rw [integral_add hint_f (integrable_const ε),
    integral_penaltyFn_eq_neg_measure_compl_goodSet hF μ, integral_const] at hle
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hle ⊢
  linarith

/-- For $\|f - g\|_{\mathrm{Lip}} < \varepsilon$ and any probability measure $\nu$ with
$\nu(I^c) = 0$ (in particular any $\nu$ supported on $X_F$), $\int g \, d\nu \ge -\varepsilon$
(Section 3, p. 5, line 380). -/
theorem neg_eps_le_integral_of_measure_compl_goodSet_eq_zero
    (hF : IsNearestNeighborForbiddenSet F) {g : (ℤ × ℤ → A) → ℝ} {ε : ℝ}
    (hg : IsLipschitz g) (hfg : lipNorm (penaltyFn F - g) < ε)
    {ν : ProbabilityMeasure (ℤ × ℤ → A)}
    (hν : (ν : Measure (ℤ × ℤ → A)) (goodSet F)ᶜ = 0) :
    -ε ≤ ∫ x, g x ∂(ν : Measure (ℤ × ℤ → A)) := by
  have hf := isLipschitz_penaltyFn hF
  have hint_g : Integrable g (ν : Measure (ℤ × ℤ → A)) :=
    hg.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hint_f : Integrable (penaltyFn F) (ν : Measure (ℤ × ℤ → A)) :=
    (continuous_penaltyFn hF).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace (penaltyFn F))
  have hle : ∫ x, (penaltyFn F x - ε) ∂(ν : Measure (ℤ × ℤ → A)) ≤
      ∫ x, g x ∂(ν : Measure (ℤ × ℤ → A)) := by
    refine integral_mono (hint_f.sub (integrable_const ε)) hint_g fun x => ?_
    have hlt := (abs_lt.mp (abs_sub_lt_of_lipNorm_sub_lt hf hg hfg x)).2
    linarith
  rw [integral_sub hint_f (integrable_const ε),
    integral_penaltyFn_eq_neg_measure_compl_goodSet hF ν, integral_const] at hle
  simp only [Measure.real, hν, ENNReal.toReal_zero, measure_univ, ENNReal.toReal_one,
    smul_eq_mul, one_mul] at hle
  linarith

/-- **Case 1 ($\mu(I^c) \ge 1/2$, Section 3, p. 5, lines 370–382)**:
If $\|f - g\|_{\mathrm{Lip}} < \varepsilon < 1/4$, $\mu(I^c) \ge 1/2$, and $\nu$ is any
probability measure with $\nu(I^c) = 0$ (e.g. supported on $X_F$), then
$\int g \, d\mu \le \varepsilon - 1/2 < -\varepsilon \le \int g \, d\nu$. -/
theorem integral_lt_of_half_le_measure_compl_goodSet (hF : IsNearestNeighborForbiddenSet F)
    {g : (ℤ × ℤ → A) → ℝ} {ε : ℝ} (hg : IsLipschitz g) (hε : ε < 1 / 4)
    (hfg : lipNorm (penaltyFn F - g) < ε) {μ ν : ProbabilityMeasure (ℤ × ℤ → A)}
    (hμ_half : (1 / 2 : ℝ) ≤ (μ : Measure (ℤ × ℤ → A)).real (goodSet F)ᶜ)
    (hν_null : (ν : Measure (ℤ × ℤ → A)) (goodSet F)ᶜ = 0) :
    ∫ x, g x ∂(μ : Measure (ℤ × ℤ → A)) < ∫ x, g x ∂(ν : Measure (ℤ × ℤ → A)) := by
  have h1 := integral_le_sub_measure_compl_goodSet hF hg hfg μ
  have h2 := neg_eps_le_integral_of_measure_compl_goodSet_eq_zero hF hg hfg hν_null
  linarith

end PenaltyIntegralAndCase1

/-! ### 2. Empirical Probability Measures on $\Lambda_N$ and Følner Shift-Invariance -/

section EmpiricalMeasures

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
  [MeasurableSpace A] [BorelSpace A] {F : Finset (Pattern A (ℤ × ℤ))}

omit [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
  [MeasurableSpace A] [BorelSpace A] in
private lemma shift_comp_shift (u w : ℤ × ℤ) (x : ℤ × ℤ → A) :
    shift u (shift w x) = shift (w + u) x := by
  ext v; simp [add_assoc]

/-- The empirical probability measure
$\nu_N(\underline{y}) = \frac{1}{|\Lambda_N|}\sum_{\boldsymbol{u} \in \Lambda_N}
\delta_{\sigma^{\boldsymbol{u}}\underline{y}}$ on the Følner box $\Lambda_N = [-N, N]^2$
(Section 3, p. 11, line 774). -/
def boxEmpiricalMeasure (N : ℕ) (y : ℤ × ℤ → A) : ProbabilityMeasure (ℤ × ℤ → A) :=
  have : Nonempty ↥(box N) := ⟨⟨origin, origin_mem_box N⟩⟩
  TauCeti.Probability.empiricalMeasureOfFintype (fun u : ↥(box N) => shift (u : ℤ × ℤ) y)

omit [Inhabited A] in
/-- The integral of a continuous function $h$ against $\nu_N(\underline{y})$ equals the normalized
Birkhoff sum $\frac{1}{(2N+1)^2} S_{\Lambda_N} h(\underline{y})$. -/
theorem integral_boxEmpiricalMeasure {h : (ℤ × ℤ → A) → ℝ} (hh : Continuous h)
    (N : ℕ) (y : ℤ × ℤ → A) :
    ∫ z, h z ∂(boxEmpiricalMeasure N y : Measure (ℤ × ℤ → A)) =
      ((2 * (N : ℝ) + 1) ^ 2)⁻¹ * birkhoffSum (box N) h y := by
  have : Nonempty ↥(box N) := ⟨⟨origin, origin_mem_box N⟩⟩
  change ∫ z, h z ∂(TauCeti.Probability.empiricalMeasureOfFintype
    (fun u : ↥(box N) => shift (u : ℤ × ℤ) y) : Measure (ℤ × ℤ → A)) = _
  rw [TauCeti.Probability.integral_empiricalMeasureOfFintype hh.stronglyMeasurable,
    Fintype.card_coe, card_box, smul_eq_mul, birkhoffSum_apply, ← Finset.sum_attach (box N)]
  push_cast; rfl

/-- For the surgery limit $\tilde{\underline{x}} \in X_F$, the empirical measure
$\nu_N(\tilde{\underline{x}})$ integrates the penalty function $f$ to $0$. -/
theorem integral_penaltyFn_boxEmpiricalMeasure_surgeryLimit
    (hSSF : IsSingleSiteFillableFor F) (x : ℤ × ℤ → A) (N : ℕ) :
    ∫ z, penaltyFn F z ∂(boxEmpiricalMeasure N (surgeryLimit hSSF x) : Measure (ℤ × ℤ → A)) =
      0 := by
  rw [integral_boxEmpiricalMeasure (continuous_penaltyFn hSSF.isNearestNeighborForbiddenSet),
    birkhoffSum_apply, Finset.sum_eq_zero fun u _ =>
      penaltyFn_shift_surgeryLimit_eq_zero hSSF x u, mul_zero]

/-- 1D telescoping sum on `[-N, N]`:
$\sum_{k=-N}^N (\varphi(k + 1) - \varphi(k)) = \varphi(N + 1) - \varphi(-N)$. -/
private lemma sum_Icc_add_one_sub (φ : ℤ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (φ (k + 1) - φ k) =
      φ ((N : ℤ) + 1) - φ (-(N : ℤ)) := by
  let emb : ℕ ↪ ℤ :=
    ⟨fun j => -(N : ℤ) + (j : ℤ), fun _ _ h => Int.ofNat.inj (add_left_cancel h)⟩
  have hmap : (Finset.range (2 * N + 1)).map emb = Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_range, Finset.mem_Icc]
    change (∃ a < 2 * N + 1, -(N : ℤ) + (a : ℤ) = k) ↔ -(N : ℤ) ≤ k ∧ k ≤ (N : ℤ)
    refine ⟨by rintro ⟨j, hj, rfl⟩; omega, fun hk => ⟨(k + (N : ℤ)).toNat, by omega, by omega⟩⟩
  rw [← hmap, Finset.sum_map]
  have hcongr : ∀ j ∈ Finset.range (2 * N + 1),
      φ (emb j + 1) - φ (emb j) =
        φ (-(N : ℤ) + ((j + 1 : ℕ) : ℤ)) - φ (-(N : ℤ) + (j : ℤ)) := fun j _ => by
    change φ (-(N : ℤ) + (j : ℤ) + 1) - φ (-(N : ℤ) + (j : ℤ)) = _
    push_cast; rw [add_assoc]
  rw [Finset.sum_congr rfl hcongr,
    Finset.sum_range_sub (fun j : ℕ => φ (-(N : ℤ) + (j : ℤ))) (2 * N + 1)]
  have htop : -(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 := by push_cast; ring
  have hbot : -(N : ℤ) + ((0 : ℕ) : ℤ) = -(N : ℤ) := by simp
  rw [htop, hbot]

private lemma card_Icc_neg_to_pos (N : ℕ) :
    (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
  rw [Int.card_Icc]; omega

omit [Inhabited A] in
/-- Følner telescoping bound along $\boldsymbol{e}_1 = (1, 0)$ for $\nu_N(\underline{y})$. -/
private lemma abs_integral_shift_e1_sub_boxEmpiricalMeasure_le
    (h : (ℤ × ℤ → A) →ᵇ ℝ) (N : ℕ) (y : ℤ × ℤ → A) :
    |∫ z, h (shift e₁ z) ∂(boxEmpiricalMeasure N y : Measure (ℤ × ℤ → A)) -
      ∫ z, h z ∂(boxEmpiricalMeasure N y : Measure (ℤ × ℤ → A))| ≤
      2 * ‖h‖ / (2 * (N : ℝ) + 1) := by
  have hh1 : Continuous (fun z => h (shift e₁ z)) := h.continuous.comp (continuous_shift e₁)
  rw [integral_boxEmpiricalMeasure hh1, integral_boxEmpiricalMeasure h.continuous,
    ← mul_sub, birkhoffSum_apply, birkhoffSum_apply, ← Finset.sum_sub_distrib,
    box_def, Finset.sum_product_right]
  have hinner : ∀ u₂ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      |∑ u₁ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (h (shift e₁ (shift (u₁, u₂) y)) - h (shift (u₁, u₂) y))| ≤ 2 * ‖h‖ := by
    intro u₂ _
    have hshift : ∀ u₁ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        h (shift e₁ (shift (u₁, u₂) y)) - h (shift (u₁, u₂) y) =
          h (shift (u₁ + 1, u₂) y) - h (shift (u₁, u₂) y) := fun u₁ _ => by
      rw [shift_comp_shift]
      change h (shift (u₁ + 1, u₂ + 0) y) - h (shift (u₁, u₂) y) = _
      rw [add_zero]
    rw [Finset.sum_congr rfl hshift, sum_Icc_add_one_sub (fun u₁ => h (shift (u₁, u₂) y)) N]
    have hb1 := h.norm_coe_le_norm (shift ((N : ℤ) + 1, u₂) y)
    have hb2 := h.norm_coe_le_norm (shift (-(N : ℤ), u₂) y)
    rw [Real.norm_eq_abs] at hb1 hb2
    exact (abs_sub _ _).trans (by linarith)
  have hsum_le : |∑ u₂ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ∑ u₁ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (h (shift e₁ (shift (u₁, u₂) y)) - h (shift (u₁, u₂) y))| ≤
      (2 * (N : ℝ) + 1) * (2 * ‖h‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hinner).trans ?_)
    rw [Finset.sum_const, card_Icc_neg_to_pos, nsmul_eq_mul]; push_cast; rfl
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 * (N : ℝ) + 1) ^ 2)⁻¹)]
  calc ((2 * (N : ℝ) + 1) ^ 2)⁻¹ *
        |∑ x ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (h (shift e₁ (shift (a, x) y)) - h (shift (a, x) y))|
      ≤ ((2 * (N : ℝ) + 1) ^ 2)⁻¹ * ((2 * (N : ℝ) + 1) * (2 * ‖h‖)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 2 * ‖h‖ / (2 * (N : ℝ) + 1) := by
        have hpos : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        field_simp

omit [Inhabited A] in
/-- Følner telescoping bound along $\boldsymbol{e}_2 = (0, 1)$ for $\nu_N(\underline{y})$. -/
private lemma abs_integral_shift_e2_sub_boxEmpiricalMeasure_le
    (h : (ℤ × ℤ → A) →ᵇ ℝ) (N : ℕ) (y : ℤ × ℤ → A) :
    |∫ z, h (shift e₂ z) ∂(boxEmpiricalMeasure N y : Measure (ℤ × ℤ → A)) -
      ∫ z, h z ∂(boxEmpiricalMeasure N y : Measure (ℤ × ℤ → A))| ≤
      2 * ‖h‖ / (2 * (N : ℝ) + 1) := by
  have hh2 : Continuous (fun z => h (shift e₂ z)) := h.continuous.comp (continuous_shift e₂)
  rw [integral_boxEmpiricalMeasure hh2, integral_boxEmpiricalMeasure h.continuous,
    ← mul_sub, birkhoffSum_apply, birkhoffSum_apply, ← Finset.sum_sub_distrib,
    box_def, Finset.sum_product]
  have hinner : ∀ u₁ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      |∑ u₂ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (h (shift e₂ (shift (u₁, u₂) y)) - h (shift (u₁, u₂) y))| ≤ 2 * ‖h‖ := by
    intro u₁ _
    have hshift : ∀ u₂ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        h (shift e₂ (shift (u₁, u₂) y)) - h (shift (u₁, u₂) y) =
          h (shift (u₁, u₂ + 1) y) - h (shift (u₁, u₂) y) := fun u₂ _ => by
      rw [shift_comp_shift]
      change h (shift (u₁ + 0, u₂ + 1) y) - h (shift (u₁, u₂) y) = _
      rw [add_zero]
    rw [Finset.sum_congr rfl hshift, sum_Icc_add_one_sub (fun u₂ => h (shift (u₁, u₂) y)) N]
    have hb1 := h.norm_coe_le_norm (shift (u₁, (N : ℤ) + 1) y)
    have hb2 := h.norm_coe_le_norm (shift (u₁, -(N : ℤ)) y)
    rw [Real.norm_eq_abs] at hb1 hb2
    exact (abs_sub _ _).trans (by linarith)
  have hsum_le : |∑ u₁ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ∑ u₂ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (h (shift e₂ (shift (u₁, u₂) y)) - h (shift (u₁, u₂) y))| ≤
      (2 * (N : ℝ) + 1) * (2 * ‖h‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hinner).trans ?_)
    rw [Finset.sum_const, card_Icc_neg_to_pos, nsmul_eq_mul]; push_cast; rfl
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 * (N : ℝ) + 1) ^ 2)⁻¹)]
  calc ((2 * (N : ℝ) + 1) ^ 2)⁻¹ *
        |∑ x ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (h (shift e₂ (shift (x, a) y)) - h (shift (x, a) y))|
      ≤ ((2 * (N : ℝ) + 1) ^ 2)⁻¹ * ((2 * (N : ℝ) + 1) * (2 * ‖h‖)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 2 * ‖h‖ / (2 * (N : ℝ) + 1) := by
        have hpos : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        field_simp

omit [Inhabited A] in
/-- Any probability measure invariant under $\sigma^{\boldsymbol{e}_1}$ and
$\sigma^{\boldsymbol{e}_2}$ is invariant under the full $\mathbb{Z}^2$-shift action. -/
theorem mem_shiftInvariantMeasures_of_e1_e2 {ν : ProbabilityMeasure (ℤ × ℤ → A)}
    (he₁ : ν ∈ Dynamics.invariantProbMeasures (shift e₁))
    (he₂ : ν ∈ Dynamics.invariantProbMeasures (shift e₂)) :
    ν ∈ shiftInvariantMeasures A := by
  rw [mem_shiftInvariantMeasures_iff]
  have hzero : ν ∈ Dynamics.invariantProbMeasures (shift (0 : ℤ × ℤ)) := by
    rw [Dynamics.mem_invariantProbMeasures_iff]
    have hid : (shift (0 : ℤ × ℤ) : (ℤ × ℤ → A) → (ℤ × ℤ → A)) = id :=
      funext fun x => shift_zero x
    rw [hid]
    exact MeasurePreserving.id (ν : Measure (ℤ × ℤ → A))
  have hadd : ∀ {u w : ℤ × ℤ},
      ν ∈ Dynamics.invariantProbMeasures (shift u) →
      ν ∈ Dynamics.invariantProbMeasures (shift w) →
      ν ∈ Dynamics.invariantProbMeasures (shift (u + w)) := by
    intro u w hu hw
    rw [Dynamics.mem_invariantProbMeasures_iff] at hu hw ⊢
    have hcomp : (shift (u + w) : (ℤ × ℤ → A) → (ℤ × ℤ → A)) = shift w ∘ shift u := by
      ext x z; exact congrFun (shift_comp_shift w u x).symm z
    rw [hcomp]
    exact hw.comp hu
  have hneg : ∀ {u : ℤ × ℤ},
      ν ∈ Dynamics.invariantProbMeasures (shift u) →
      ν ∈ Dynamics.invariantProbMeasures (shift (-u)) := by
    intro u hu
    rw [Dynamics.mem_invariantProbMeasures_iff_forall_integral_eq (continuous_shift u)] at hu
    rw [Dynamics.mem_invariantProbMeasures_iff_forall_integral_eq (continuous_shift (-u))]
    intro h
    let h' : (ℤ × ℤ → A) →ᵇ ℝ := h.compContinuous ⟨shift (-u), continuous_shift (-u)⟩
    have h1 := hu h'
    have hcancel : ∀ z : ℤ × ℤ → A, h' (shift u z) = h z := fun z => by
      change h (shift (-u) (shift u z)) = h z
      rw [shift_comp_shift, add_neg_cancel, shift_zero]
    simp_rw [hcancel] at h1
    exact h1.symm
  have hnsmul : ∀ (n : ℕ) {u : ℤ × ℤ},
      ν ∈ Dynamics.invariantProbMeasures (shift u) →
      ν ∈ Dynamics.invariantProbMeasures (shift ((n : ℤ) • u)) := by
    intro n u hu
    induction n with
    | zero => simpa using hzero
    | succ k ih =>
      have hcast : ((k + 1 : ℕ) : ℤ) • u = (k : ℤ) • u + u := by
        push_cast; rw [add_smul, one_smul]
      rw [hcast]; exact hadd ih hu
  have hzsmul : ∀ (c : ℤ) {u : ℤ × ℤ},
      ν ∈ Dynamics.invariantProbMeasures (shift u) →
      ν ∈ Dynamics.invariantProbMeasures (shift (c • u)) := by
    intro c u hu
    rcases Int.eq_nat_or_neg c with ⟨n, rfl | rfl⟩
    · exact hnsmul n hu
    · rw [neg_smul]; exact hneg (hnsmul n hu)
  rintro ⟨v₁, v₂⟩
  have hdecomp : (v₁, v₂) = v₁ • e₁ + v₂ • e₂ := by ext <;> simp [e₁_def, e₂_def]
  rw [hdecomp]
  exact hadd (hzsmul v₁ he₁) (hzsmul v₂ he₂)

private lemma tendsto_const_div_two_mul_add_one (C : ℝ) :
    Tendsto (fun N : ℕ => C / (2 * (N : ℝ) + 1)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|C| / δ)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ) + 1),
    div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ) + 1)]
  have h1 : |C| < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ).mp hN₀
  have h2 : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have h3 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

omit [Inhabited A] in
/-- Any weak\* limit of empirical measures $\nu_{\varphi(k)}(\underline{y}_k)$ along a strictly
increasing sequence of box radii $\varphi(k) \to \infty$ is $\mathbb{Z}^2$-shift invariant. -/
theorem mem_shiftInvariantMeasures_of_tendsto_boxEmpiricalMeasure
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {y : ℕ → (ℤ × ℤ → A)}
    {ν : ProbabilityMeasure (ℤ × ℤ → A)}
    (htend : Tendsto (fun k => boxEmpiricalMeasure (φ k) (y k)) atTop (𝓝 ν)) :
    ν ∈ shiftInvariantMeasures A := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at htend
  have hinv_gen : ∀ {v : ℤ × ℤ},
      (∀ (h : (ℤ × ℤ → A) →ᵇ ℝ) (N : ℕ) (z : ℤ × ℤ → A),
        |∫ w, h (shift v w) ∂(boxEmpiricalMeasure N z : Measure (ℤ × ℤ → A)) -
          ∫ w, h w ∂(boxEmpiricalMeasure N z : Measure (ℤ × ℤ → A))| ≤
          2 * ‖h‖ / (2 * (N : ℝ) + 1)) →
      ν ∈ Dynamics.invariantProbMeasures (shift v) := by
    intro v hbound
    rw [Dynamics.mem_invariantProbMeasures_iff_forall_integral_eq (continuous_shift v)]
    intro h
    let hv : (ℤ × ℤ → A) →ᵇ ℝ := h.compContinuous ⟨shift v, continuous_shift v⟩
    have hdiff_lim := (htend hv).sub (htend h)
    have hzero_lim : Tendsto
        (fun k => ∫ w, hv w ∂(boxEmpiricalMeasure (φ k) (y k) : Measure (ℤ × ℤ → A)) -
          ∫ w, h w ∂(boxEmpiricalMeasure (φ k) (y k) : Measure (ℤ × ℤ → A)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (Eventually.of_forall fun k => ?_)
        ((tendsto_const_div_two_mul_add_one (2 * ‖h‖)).comp hφ.tendsto_atTop)
      rw [Real.norm_eq_abs]; exact hbound h (φ k) (y k)
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim hzero_lim)
  exact mem_shiftInvariantMeasures_of_e1_e2
    (hinv_gen abs_integral_shift_e1_sub_boxEmpiricalMeasure_le)
    (hinv_gen abs_integral_shift_e2_sub_boxEmpiricalMeasure_le)

end EmpiricalMeasures

/-! ### 3. Quantitative Ergodic Improvement via Surgery and Proof of Theorem 1 -/

section MainProof

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
  [MeasurableSpace A] [BorelSpace A] {F : Finset (Pattern A (ℤ × ℤ))}

private lemma tendsto_surgeryErrorTerm_zero (ε : ℝ) (hε : 0 ≤ ε) :
    Tendsto (fun N : ℕ =>
      (112 * ε * ((N : ℝ) + 1) + 2 * (8 * (N : ℝ) + 1)) / (2 * (N : ℝ) + 1) ^ 2)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun N => by positivity) (fun N => ?_)
    (tendsto_const_div_two_mul_add_one (112 * ε + 9))
  have hpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ (sq_pos_of_pos hpos) hpos]
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hεN : (0 : ℝ) ≤ ε * (N : ℝ) := mul_nonneg hε hN
  have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg (N : ℝ)
  have hεN2 : (0 : ℝ) ≤ ε * (N : ℝ) ^ 2 := mul_nonneg hε hN2
  linarith

private lemma continuous_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit [Inhabited A] in
private lemma integral_finset_sum_continuous {ι : Type*} (s : Finset ι)
    (f : ι → (ℤ × ℤ → A) → ℝ) (hf : ∀ i ∈ s, Continuous (f i))
    (μ : Measure (ℤ × ℤ → A)) [IsFiniteMeasure μ] :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hint_a : Integrable (f a) μ :=
      (hf a (Finset.mem_insert_self a t)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcont_t : Continuous (fun x => ∑ i ∈ t, f i x) :=
      continuous_sum t f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hint_t : Integrable (fun x => ∑ i ∈ t, f i x) μ :=
      hcont_t.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hint_a hint_t, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

omit [DiscreteTopology A] [Finite A] [Inhabited A] [MeasurableSpace A] [BorelSpace A] in
theorem continuous_birkhoffSum (T : Finset (ℤ × ℤ)) {h : (ℤ × ℤ → A) → ℝ} (hh : Continuous h) :
    Continuous (birkhoffSum T h) := by
  have heq : birkhoffSum T h = fun x => ∑ u ∈ T, h (shift u x) := funext (birkhoffSum_apply T h)
  rw [heq]
  exact continuous_sum T (fun u x => h (shift u x)) fun u _ => hh.comp (continuous_shift u)

omit [Inhabited A] in
/-- For any shift-invariant probability measure $\mu$ and any continuous observable
$h : \mathcal{A}^{\mathbb{Z}^2} \to \mathbb{R}$,
$\int S_{\Lambda_N} h \, d\mu = (2N+1)^2 \int h \, d\mu$. -/
theorem integral_birkhoffSum_eq {μ : ProbabilityMeasure (ℤ × ℤ → A)}
    (hμ : μ ∈ shiftInvariantMeasures A) {h : (ℤ × ℤ → A) → ℝ} (hh : Continuous h) (N : ℕ) :
    ∫ x, birkhoffSum (box N) h x ∂(μ : Measure (ℤ × ℤ → A)) =
      (2 * (N : ℝ) + 1) ^ 2 * ∫ x, h x ∂(μ : Measure (ℤ × ℤ → A)) := by
  simp_rw [birkhoffSum_apply]
  rw [integral_finset_sum_continuous (box N) (fun u x => h (shift u x))
    (fun u _ => hh.comp (continuous_shift u))]
  let h_bcf : (ℤ × ℤ → A) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨h, hh⟩
  have hcongr : ∀ u ∈ box N,
      ∫ x, h (shift u x) ∂(μ : Measure (ℤ × ℤ → A)) =
        ∫ x, h x ∂(μ : Measure (ℤ × ℤ → A)) := fun u _ =>
    (Dynamics.mem_invariantProbMeasures_iff_forall_integral_eq
      (continuous_shift u)).mp (mem_shiftInvariantMeasures_iff.mp hμ u) h_bcf
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_box, nsmul_eq_mul]
  push_cast; rfl

omit [Inhabited A] in
/-- Any $g$-maximizing measure $\mu \in \mathcal{M}_{\mathrm{max}}(g)$ has ergodic average at least
that of every $\nu \in \mathcal{M}_\sigma(\mathcal{A}^{\mathbb{Z}^2})$. -/
theorem le_of_mem_maximizingMeasures {φ : (ℤ × ℤ → A) → ℝ} (hφ : Continuous φ)
    {μ ν : ProbabilityMeasure (ℤ × ℤ → A)}
    (hμ : μ ∈ maximizingMeasures φ) (hν : ν ∈ shiftInvariantMeasures A) :
    ∫ x, φ x ∂(ν : Measure (ℤ × ℤ → A)) ≤ ∫ x, φ x ∂(μ : Measure (ℤ × ℤ → A)) := by
  rw [(mem_maximizingMeasures_iff.mp hμ).2, maxErgodicAvg_def]
  refine le_csSup ?_ ⟨ν, hν, rfl⟩
  obtain ⟨M, hM⟩ := (isCompact_range hφ.abs).bddAbove
  refine ⟨M, ?_⟩
  rintro _ ⟨η, -, rfl⟩
  have hint : Integrable φ (η : Measure (ℤ × ℤ → A)) :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  have hle : ∫ x, φ x ∂(η : Measure (ℤ × ℤ → A)) ≤
      ∫ _ : ℤ × ℤ → A, M ∂(η : Measure (ℤ × ℤ → A)) :=
    integral_mono hint (integrable_const M) fun x => (le_abs_self _).trans (hM ⟨x, rfl⟩)
  rw [integral_const] at hle
  simpa [Measure.real] using hle

/-- Extraction of a shift-invariant weak\* cluster point $\nu$ supported on $X_F$ from the
empirical measures $\nu_N(\widetilde{\underline{y}_N})$ of a sequence of surgery limit
configurations (Section 3, p. 11–12, lines 773–780). -/
theorem exists_shiftInvariantMeasure_clusterPoint_surgeryLimit
    (hSSF : IsSingleSiteFillableFor F) {g : (ℤ × ℤ → A) → ℝ} (hg : Continuous g)
    (y : ℕ → (ℤ × ℤ → A)) :
    ∃ (ν : ProbabilityMeasure (ℤ × ℤ → A)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ν ∈ shiftInvariantMeasures A ∧
      (ν : Measure (ℤ × ℤ → A)).support ⊆
        (Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ))) : Set (ℤ × ℤ → A)) ∧
      (ν : Measure (ℤ × ℤ → A)) (goodSet F)ᶜ = 0 ∧
      Tendsto (fun k => ((2 * (φ k : ℝ) + 1) ^ 2)⁻¹ *
        birkhoffSum (box (φ k)) g (surgeryLimit hSSF (y (φ k))))
        atTop (𝓝 (∫ z, g z ∂(ν : Measure (ℤ × ℤ → A)))) := by
  have hF := hSSF.isNearestNeighborForbiddenSet
  have hseq : IsSeqCompact (Set.univ : Set (ProbabilityMeasure (ℤ × ℤ → A))) :=
    Dynamics.isSeqCompact_of_isCompact_probabilityMeasure Dynamics.isCompact_probabilityMeasure_univ
  obtain ⟨ν, -, φ, hφ, htend⟩ :=
    hseq (fun N => Set.mem_univ (boxEmpiricalMeasure N (surgeryLimit hSSF (y N))))
  have hν_inv : ν ∈ shiftInvariantMeasures A :=
    mem_shiftInvariantMeasures_of_tendsto_boxEmpiricalMeasure hφ htend
  have htend_bcf := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend)
  let f_bcf : (ℤ × ℤ → A) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨penaltyFn F, continuous_penaltyFn hF⟩
  let g_bcf : (ℤ × ℤ → A) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩
  have hf_lim : ∫ z, penaltyFn F z ∂(ν : Measure (ℤ × ℤ → A)) = 0 := by
    have ht : Tendsto
        (fun k => ∫ z, penaltyFn F z ∂(boxEmpiricalMeasure (φ k) (surgeryLimit hSSF (y (φ k))) :
          Measure (ℤ × ℤ → A)))
        atTop (𝓝 (∫ z, penaltyFn F z ∂(ν : Measure (ℤ × ℤ → A)))) := htend_bcf f_bcf
    simp_rw [integral_penaltyFn_boxEmpiricalMeasure_surgeryLimit hSSF] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hν_null : (ν : Measure (ℤ × ℤ → A)) (goodSet F)ᶜ = 0 := by
    have hreal : (ν : Measure (ℤ × ℤ → A)).real (goodSet F)ᶜ = 0 := by
      have heq := integral_penaltyFn_eq_neg_measure_compl_goodSet hF ν
      linarith
    exact measure_eq_zero_of_measureReal_eq_zero hreal
  have hg_lim : Tendsto
      (fun k => ∫ z, g z ∂(boxEmpiricalMeasure (φ k) (surgeryLimit hSSF (y (φ k))) :
        Measure (ℤ × ℤ → A)))
      atTop (𝓝 (∫ z, g z ∂(ν : Measure (ℤ × ℤ → A)))) := htend_bcf g_bcf
  simp_rw [integral_boxEmpiricalMeasure hg] at hg_lim
  exact ⟨ν, φ, hφ, hν_inv,
    support_subset_ofForbidden_of_measure_compl_goodSet_eq_zero hF hν_inv hν_null,
    hν_null, hg_lim⟩

/-- **Pointwise Følner / Empirical Measure Limit (Section 3, p. 11–12, lines 770–781)**:
If $\underline{x} \in \mathcal{A}^{\mathbb{Z}^2}$ is a configuration whose Følner averages of $g$
and $\mathbf{1}_{I^c}$ converge to $\int g \, d\mu$ and $\mu(I^c)$, then any weak\* cluster point
$\nu$ of the empirical measures $\nu_N(\tilde{\underline{x}})$ of the surgery limit
$\tilde{\underline{x}} \in X_F$ is a shift-invariant probability measure supported on $X_F$
satisfying $\int g \, d\mu + \frac{1}{2}\mu(I^c) \le \int g \, d\nu$. -/
theorem exists_invariantMeasure_of_tendsto_folnerAvg (hSSF : IsSingleSiteFillableFor F)
    {g : (ℤ × ℤ → A) → ℝ} {ε : ℝ} (hg : IsLipschitz g) (hε : ε ≤ 1 / 64)
    (hfg : lipNorm (penaltyFn F - g) < ε) (μ : ProbabilityMeasure (ℤ × ℤ → A))
    (x : ℤ × ℤ → A)
    (hx_g : Tendsto (fun N : ℕ => ((2 * (N : ℝ) + 1) ^ 2)⁻¹ * birkhoffSum (box N) g x)
      atTop (𝓝 (∫ z, g z ∂(μ : Measure (ℤ × ℤ → A)))))
    (hx_bad : Tendsto (fun N : ℕ =>
      ((2 * (N : ℝ) + 1) ^ 2)⁻¹ * ((badWordSet F (box N) x).card : ℝ))
      atTop (𝓝 ((μ : Measure (ℤ × ℤ → A)).real (goodSet F)ᶜ))) :
    ∃ ν ∈ shiftInvariantMeasures A,
      (ν : Measure (ℤ × ℤ → A)).support ⊆
        (Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ))) : Set (ℤ × ℤ → A)) ∧
      (ν : Measure (ℤ × ℤ → A)) (goodSet F)ᶜ = 0 ∧
      ∫ z, g z ∂(μ : Measure (ℤ × ℤ → A)) +
        (1 / 2 : ℝ) * (μ : Measure (ℤ × ℤ → A)).real (goodSet F)ᶜ ≤
        ∫ z, g z ∂(ν : Measure (ℤ × ℤ → A)) := by
  have hf := isLipschitz_penaltyFn hSSF.isNearestNeighborForbiddenSet
  have hε_pos : 0 < ε := (le_trans (abs_nonneg _) (abs_le_lipNorm (hf.sub hg) x)).trans_lt hfg
  obtain ⟨ν, φ, hφ, hν_inv, hν_supp, hν_null, hg_lim⟩ :=
    exists_shiftInvariantMeasure_clusterPoint_surgeryLimit hSSF hg.continuous (fun _ => x)
  refine ⟨ν, hν_inv, hν_supp, hν_null, ?_⟩
  have hlhs_lim : Tendsto (fun k : ℕ =>
      ((2 * (φ k : ℝ) + 1) ^ 2)⁻¹ * birkhoffSum (box (φ k)) g x +
        (1 / 2 : ℝ) * (((2 * (φ k : ℝ) + 1) ^ 2)⁻¹ *
          ((badWordSet F (box (φ k)) x).card : ℝ)) -
        (112 * ε * ((φ k : ℝ) + 1) + 2 * (8 * (φ k : ℝ) + 1)) / (2 * (φ k : ℝ) + 1) ^ 2)
      atTop (𝓝 (∫ z, g z ∂(μ : Measure (ℤ × ℤ → A)) +
        (1 / 2 : ℝ) * (μ : Measure (ℤ × ℤ → A)).real (goodSet F)ᶜ - 0)) :=
    ((hx_g.comp hφ.tendsto_atTop).add
      ((hx_bad.comp hφ.tendsto_atTop).const_mul (1 / 2 : ℝ))).sub
      ((tendsto_surgeryErrorTerm_zero ε hε_pos.le).comp hφ.tendsto_atTop)
  rw [sub_zero] at hlhs_lim
  refine le_of_tendsto_of_tendsto hlhs_lim hg_lim (Eventually.of_forall fun k => ?_)
  dsimp only
  have hfol := folnerAvg_sub_surgeryLimit_le hSSF hg hε hfg x (φ k)
  linarith

/-- **Unconditional Quantitative Ergodic Improvement (Section 3, p. 11–12, lines 766–781)**:
For any $\mu \in \mathcal{M}_\sigma(\mathcal{A}^{\mathbb{Z}^2})$ and any Lipschitz $g$ with
$\|f - g\|_{\mathrm{Lip}} < \varepsilon \le 1/64$, there exists a shift-invariant probability
measure $\nu \in \mathcal{M}_\sigma(\mathcal{A}^{\mathbb{Z}^2})$ supported on $X_F$ such that
$\int g \, d\mu + \frac{1}{2}\mu(I^c) \le \int g \, d\nu$. -/
theorem exists_invariantMeasure_supported_on_ofForbidden_integral_ge
    (hSSF : IsSingleSiteFillableFor F) {g : (ℤ × ℤ → A) → ℝ} {ε : ℝ}
    (hg : IsLipschitz g) (hε : ε ≤ 1 / 64) (hfg : lipNorm (penaltyFn F - g) < ε)
    {μ : ProbabilityMeasure (ℤ × ℤ → A)} (hμ : μ ∈ shiftInvariantMeasures A) :
    ∃ ν ∈ shiftInvariantMeasures A,
      (ν : Measure (ℤ × ℤ → A)).support ⊆
        (Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ))) : Set (ℤ × ℤ → A)) ∧
      (ν : Measure (ℤ × ℤ → A)) (goodSet F)ᶜ = 0 ∧
      ∫ z, g z ∂(μ : Measure (ℤ × ℤ → A)) +
        (1 / 2 : ℝ) * (μ : Measure (ℤ × ℤ → A)).real (goodSet F)ᶜ ≤
        ∫ z, g z ∂(ν : Measure (ℤ × ℤ → A)) := by
  have hF := hSSF.isNearestNeighborForbiddenSet
  have hf := isLipschitz_penaltyFn hF
  have hε_pos : 0 < ε :=
    (le_trans (abs_nonneg _) (abs_le_lipNorm (hf.sub hg) (fun _ => default))).trans_lt hfg
  let Φ : ℕ → (ℤ × ℤ → A) → ℝ := fun N x =>
    ((2 * (N : ℝ) + 1) ^ 2)⁻¹ *
      (birkhoffSum (box N) g x - (1 / 2 : ℝ) * birkhoffSum (box N) (penaltyFn F) x)
  have hΦ_cont : ∀ N : ℕ, Continuous (Φ N) := fun N =>
    continuous_const.mul ((continuous_birkhoffSum (box N) hg.continuous).sub
      (continuous_const.mul (continuous_birkhoffSum (box N) (continuous_penaltyFn hF))))
  have hΦ_int : ∀ N : ℕ,
      ∫ x, Φ N x ∂(μ : Measure (ℤ × ℤ → A)) =
        ∫ x, g x ∂(μ : Measure (ℤ × ℤ → A)) +
          (1 / 2 : ℝ) * (μ : Measure (ℤ × ℤ → A)).real (goodSet F)ᶜ := by
    intro N
    have hint_bg : Integrable (birkhoffSum (box N) g) (μ : Measure (ℤ × ℤ → A)) :=
      (continuous_birkhoffSum (box N) hg.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_bf : Integrable (birkhoffSum (box N) (penaltyFn F)) (μ : Measure (ℤ × ℤ → A)) :=
      (continuous_birkhoffSum (box N) (continuous_penaltyFn hF)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change ∫ x, ((2 * (N : ℝ) + 1) ^ 2)⁻¹ *
      (birkhoffSum (box N) g x - (1 / 2 : ℝ) * birkhoffSum (box N) (penaltyFn F) x)
      ∂(μ : Measure (ℤ × ℤ → A)) = _
    rw [integral_const_mul, integral_sub hint_bg (hint_bf.const_mul (1 / 2 : ℝ)),
      integral_const_mul, integral_birkhoffSum_eq hμ hg.continuous N,
      integral_birkhoffSum_eq hμ (continuous_penaltyFn hF) N,
      integral_penaltyFn_eq_neg_measure_compl_goodSet hF μ]
    have hpos : (2 * (N : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have hex_x : ∀ N : ℕ, ∃ x : ℤ × ℤ → A,
      ∫ z, g z ∂(μ : Measure (ℤ × ℤ → A)) +
        (1 / 2 : ℝ) * (μ : Measure (ℤ × ℤ → A)).real (goodSet F)ᶜ ≤ Φ N x := by
    intro N
    obtain ⟨xN, -, hxN⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty (hΦ_cont N).continuousOn
    refine ⟨xN, ?_⟩
    rw [← hΦ_int N]
    have hint_Φ : Integrable (Φ N) (μ : Measure (ℤ × ℤ → A)) :=
      (hΦ_cont N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hle : ∫ x, Φ N x ∂(μ : Measure (ℤ × ℤ → A)) ≤
        ∫ _ : ℤ × ℤ → A, Φ N xN ∂(μ : Measure (ℤ × ℤ → A)) :=
      integral_mono hint_Φ (integrable_const (Φ N xN)) fun x => hxN (Set.mem_univ x)
    rw [integral_const] at hle
    simpa [Measure.real] using hle
  choose xN hxN using hex_x
  obtain ⟨ν, φ, hφ, hν_inv, hν_supp, hν_null, hg_lim⟩ :=
    exists_shiftInvariantMeasure_clusterPoint_surgeryLimit hSSF hg.continuous xN
  refine ⟨ν, hν_inv, hν_supp, hν_null, ?_⟩
  have hlhs_lim : Tendsto (fun k : ℕ =>
      (∫ z, g z ∂(μ : Measure (ℤ × ℤ → A)) +
        (1 / 2 : ℝ) * (μ : Measure (ℤ × ℤ → A)).real (goodSet F)ᶜ) -
        (112 * ε * ((φ k : ℝ) + 1) + 2 * (8 * (φ k : ℝ) + 1)) / (2 * (φ k : ℝ) + 1) ^ 2)
      atTop (𝓝 ((∫ z, g z ∂(μ : Measure (ℤ × ℤ → A)) +
        (1 / 2 : ℝ) * (μ : Measure (ℤ × ℤ → A)).real (goodSet F)ᶜ) - 0)) :=
    tendsto_const_nhds.sub ((tendsto_surgeryErrorTerm_zero ε hε_pos.le).comp hφ.tendsto_atTop)
  rw [sub_zero] at hlhs_lim
  refine le_of_tendsto_of_tendsto hlhs_lim hg_lim (Eventually.of_forall fun k => ?_)
  dsimp only
  have hfol := folnerAvg_sub_surgeryLimit_le hSSF hg hε hfg (xN (φ k)) (φ k)
  have hbad := hxN (φ k)
  dsimp only [Φ] at hbad
  rw [birkhoffSum_penaltyFn_eq_neg_card_badWordSet] at hbad
  linarith

/-- **Explicit $\varepsilon = 1/64$ Stability of the Penalty Function**:
For any single-site fillable nearest-neighbor forbidden set $F$, any Lipschitz observable $g$
satisfying $\|f - g\|_{\mathrm{Lip}} < 1/64$, and any $g$-maximizing measure $\mu$, the topological
support of $\mu$ is contained in $X_F$ (and $\mu(X_F) = 1$). -/
theorem maximizingMeasures_support_subset_of_lipNorm_sub_lt_one_div_64
    (hSSF : IsSingleSiteFillableFor F) {g : (ℤ × ℤ → A) → ℝ} (hg : IsLipschitz g)
    (hfg : lipNorm (penaltyFn F - g) < 1 / 64)
    {μ : ProbabilityMeasure (ℤ × ℤ → A)} (hμ : μ ∈ maximizingMeasures g) :
    (μ : Measure (ℤ × ℤ → A)).support ⊆
      (Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ))) : Set (ℤ × ℤ → A)) := by
  have hμ_inv : μ ∈ shiftInvariantMeasures A := (mem_maximizingMeasures_iff.mp hμ).1
  obtain ⟨ν, hν_inv, -, -, hge⟩ :=
    exists_invariantMeasure_supported_on_ofForbidden_integral_ge hSSF hg le_rfl hfg hμ_inv
  have hmax : ∫ z, g z ∂(ν : Measure (ℤ × ℤ → A)) ≤ ∫ z, g z ∂(μ : Measure (ℤ × ℤ → A)) :=
    le_of_mem_maximizingMeasures hg.continuous hμ hν_inv
  have hnonneg : (0 : ℝ) ≤ (μ : Measure (ℤ × ℤ → A)).real (goodSet F)ᶜ := measureReal_nonneg
  have hreal_zero : (μ : Measure (ℤ × ℤ → A)).real (goodSet F)ᶜ = 0 := by linarith
  have hnull : (μ : Measure (ℤ × ℤ → A)) (goodSet F)ᶜ = 0 :=
    measure_eq_zero_of_measureReal_eq_zero hreal_zero
  exact support_subset_ofForbidden_of_measure_compl_goodSet_eq_zero
    hSSF.isNearestNeighborForbiddenSet hμ_inv hnull

theorem measure_ofForbidden_eq_one_of_mem_maximizingMeasures
    (hSSF : IsSingleSiteFillableFor F) {g : (ℤ × ℤ → A) → ℝ} (hg : IsLipschitz g)
    (hfg : lipNorm (penaltyFn F - g) < 1 / 64)
    {μ : ProbabilityMeasure (ℤ × ℤ → A)} (hμ : μ ∈ maximizingMeasures g) :
    (μ : Measure (ℤ × ℤ → A))
      (Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ))) : Set (ℤ × ℤ → A)) = 1 := by
  have hsupp := maximizingMeasures_support_subset_of_lipNorm_sub_lt_one_div_64 hSSF hg hfg hμ
  exact measure_ofForbidden_eq_one_of_measure_compl_goodSet_eq_zero
    hSSF.isNearestNeighborForbiddenSet (mem_maximizingMeasures_iff.mp hμ).1
    (measure_compl_goodSet_eq_zero_of_support_subset_ofForbidden hsupp)

/-- **Theorem 1 (`\label{stability}`, Section 1, p. 3, lines 187–191)** for a single-site fillable
nearest-neighbor forbidden set $F$: There exists $\varepsilon > 0$ (namely $\varepsilon = 1/64$)
such that for any Lipschitz function $g \in \mathrm{Lip}(\mathcal{A}^{\mathbb{Z}^2})$ satisfying
$\|f - g\|_{\mathrm{Lip}} < \varepsilon$, every $g$-maximizing measure is supported on $X_F$. -/
theorem exists_eps_maximizingMeasures_support_subset_of_isSingleSiteFillableFor
    (hSSF : IsSingleSiteFillableFor F) :
    ∃ ε > 0, ∀ g : (ℤ × ℤ → A) → ℝ, IsLipschitz g →
      lipNorm (penaltyFn F - g) < ε →
      ∀ μ ∈ maximizingMeasures g,
        (μ : Measure (ℤ × ℤ → A)).support ⊆
          (Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ))) : Set (ℤ × ℤ → A)) :=
  ⟨1 / 64, by norm_num, fun _ hg hfg _ hμ =>
    maximizingMeasures_support_subset_of_lipNorm_sub_lt_one_div_64 hSSF hg hfg hμ⟩

/-- **Theorem 1 (`\label{stability}`, Section 1, p. 3, lines 187–191)** stated directly on a
subshift carrier $X$ satisfying `IsSingleSiteFillable X`: there exist a nearest-neighbor forbidden
set $F$ presenting $X = X_F$ and $\varepsilon > 0$ such that for every Lipschitz function $g$ with
$\|\mathrm{penaltyFn}\ F - g\|_{\mathrm{Lip}} < \varepsilon$, every $g$-maximizing measure has
topological support contained in $X$. -/
theorem exists_eps_maximizingMeasures_support_subset_of_isSingleSiteFillable
    {X : Subshift A (ℤ × ℤ)} (hX : IsSingleSiteFillable X) :
    ∃ (F : Finset (Pattern A (ℤ × ℤ))) (ε : ℝ),
      X = Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ))) ∧
      IsSingleSiteFillableFor F ∧
      0 < ε ∧
      ∀ g : (ℤ × ℤ → A) → ℝ, IsLipschitz g →
        lipNorm (penaltyFn F - g) < ε →
        ∀ μ ∈ maximizingMeasures g,
          (μ : Measure (ℤ × ℤ → A)).support ⊆ (X : Set (ℤ × ℤ → A)) := by
  rcases isSingleSiteFillable_iff.mp hX with ⟨F, hSSF, rfl⟩
  exact ⟨F, 1 / 64, rfl, hSSF, by norm_num, fun _ hg hfg _ hμ =>
    maximizingMeasures_support_subset_of_lipNorm_sub_lt_one_div_64 hSSF hg hfg hμ⟩

end MainProof

/-! ### 4. Instantiations on the Hard Square Shift and $k$-Checkerboard Shift -/

section ConcreteExamples

/-- **Theorem 1 instantiated on the $\mathbb{Z}^2$ Hard Square Shift (Example 2.2)**:
For any Lipschitz observable $g : \{0, 1\}^{\mathbb{Z}^2} \to \mathbb{R}$ with
$\|\mathrm{penaltyFn}\ (\mathrm{hardSquareForbidden}) - g\|_{\mathrm{Lip}} < 1/64$, every
$g$-maximizing measure is supported on `hardSquareShift`. -/
theorem exists_eps_maximizingMeasures_support_subset_hardSquareShift :
    ∃ ε > 0, ∀ g : (ℤ × ℤ → Bool) → ℝ, IsLipschitz g →
      lipNorm (penaltyFn hardSquareForbidden - g) < ε →
      ∀ μ ∈ maximizingMeasures g,
        (μ : Measure (ℤ × ℤ → Bool)).support ⊆ (hardSquareShift : Set (ℤ × ℤ → Bool)) := by
  rw [hardSquareShift_def]
  exact exists_eps_maximizingMeasures_support_subset_of_isSingleSiteFillableFor
    isSingleSiteFillableFor_hardSquareForbidden

/-- **Theorem 1 instantiated on the $k$-Checkerboard Shift for $k \ge 5$ (Example 2.3)**:
Even though the $k$-checkerboard shift has no safe/trivial symbol
(`not_isSafeSymbol_checkerboardForbidden`), it satisfies single-site fillability for $k \ge 5$, so
for any Lipschitz observable $g$ with
$\|\mathrm{penaltyFn}\ (\mathrm{checkerboardForbidden}\ k) - g\|_{\mathrm{Lip}} < 1/64$, every
$g$-maximizing measure is supported on `checkerboardShift k`. -/
theorem exists_eps_maximizingMeasures_support_subset_checkerboardShift
    (k : ℕ) [NeZero k] (hk : 5 ≤ k) :
    ∃ ε > 0, ∀ g : (ℤ × ℤ → Fin k) → ℝ, IsLipschitz g →
      lipNorm (penaltyFn (checkerboardForbidden k) - g) < ε →
      ∀ μ ∈ maximizingMeasures g,
        (μ : Measure (ℤ × ℤ → Fin k)).support ⊆ (checkerboardShift k : Set (ℤ × ℤ → Fin k)) := by
  rw [checkerboardShift_def]
  exact exists_eps_maximizingMeasures_support_subset_of_isSingleSiteFillableFor
    (isSingleSiteFillableFor_checkerboardForbidden hk)

end ConcreteExamples

end Papers.arxiv_2503_06958
