module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Lager, Gilles Mordant, Amit Moscovich,
   "Quantifying the noise sensitivity of the Wasserstein metric for images", arXiv:2510.01015
   (v3), https://arxiv.org/abs/2510.01015. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01015.UnbalancedKRProp
public import Papers.arxiv_2510_01015.NoiseModel

/-!
# Unbalanced Kantorovich–Rubinstein Noise Bounds (Theorem B.2)

Formalizes measurability, integrability, Theorem B.2, the pointwise lower bound
`Papers.arxiv_2510_01015.krUnbalancedDist_ge_min_inv_n_mul_posPart_rpow`, and the non-vacuity
witness `Papers.arxiv_2510_01015.unbalancedKR_torusGrid_four_witness` for Appendix B of
Lager, Mordant, and Moscovich (`arXiv:2510.01015v3`, `ICML_camera_ready_for_arxiv.tex`) under
standard Lean axioms.

## Main declarations

- **Measurability & integrability**:
  `Papers.arxiv_2510_01015.measurable_krUnbalancedDist_gridMeasure`,
  `measurable_signedKrUnbalancedDist_noise`, `integrable_signedKrUnbalancedDist_noise_rpow`,
  `integrable_signedKrUnbalancedDist_noise`.
- **Theorem B.2**: `thm_kr_between_measure_and_noisy_counterpart_rpow`,
  `thm_kr_between_measure_and_noisy_counterpart_p1`,
  `thm_kr_between_measure_and_noisy_counterpart_p2_sq`,
  `thm_kr_between_measure_and_noisy_counterpart_p2`.
- **Lower bound & witness**: `krUnbalancedDist_ge_min_inv_n_mul_posPart_rpow`,
  `unbalancedKR_torusGrid_four_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_01015

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. Measurability and integrability on `TorusGrid` -/

section Regularity

private lemma finset_sum_measure_apply' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private lemma lintegral_finset_sum_measure'' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, lintegral_add_measure, ih]

private lemma measure_eq_sum_dirac' {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (γ : Measure α) :
    (∑ x : α, γ {x} • Measure.dirac x) = γ := by
  classical
  ext s hs
  have hpart : (⋃ x ∈ Finset.univ.filter (· ∈ s), ({x} : Set α)) = s := by ext y; simp
  have hsum : ∑ x ∈ Finset.univ.filter (· ∈ s), γ {x} = γ s := by
    rw [← measure_biUnion_finset (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.2 hxy)
      (fun _ _ ↦ measurableSet_singleton _), hpart]
  rw [finset_sum_measure_apply', ← hsum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ s <;> simp [smul_apply, Measure.dirac_apply' _ hs, hx]

private lemma isSubCoupling_sum_dirac_iff {n : ℕ} {w : TorusGrid n × TorusGrid n → ℝ}
    {a b : TorusGrid n → ℝ} (hw : ∀ z, 0 ≤ w z) (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y) :
    IsSubCoupling (∑ z : TorusGrid n × TorusGrid n, ENNReal.ofReal (w z) • Measure.dirac z)
        (gridMeasure a) (gridMeasure b) ↔
      (∀ x, ∑ y, w (x, y) ≤ a x) ∧ (∀ y, ∑ x, w (x, y) ≤ b y) := by
  let π := ∑ z : TorusGrid n × TorusGrid n, ENNReal.ofReal (w z) • Measure.dirac z
  have hfst (x : TorusGrid n) : π.fst {x} = ENNReal.ofReal (∑ y, w (x, y)) := by
    rw [Measure.fst_apply (measurableSet_singleton x), finset_sum_measure_apply',
      Fintype.sum_prod_type, Finset.sum_eq_single x,
      ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hw (x, y)]
    · exact Finset.sum_congr rfl fun y _ ↦ by
        simp [smul_apply, Measure.dirac_apply' _ (measurable_fst (measurableSet_singleton x))]
    · intro x' _ hx'; exact Finset.sum_eq_zero fun y _ ↦ by
        simp [smul_apply, Measure.dirac_apply' _ (measurable_fst (measurableSet_singleton x)), hx']
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  have hsnd (y : TorusGrid n) : π.snd {y} = ENNReal.ofReal (∑ x, w (x, y)) := by
    rw [Measure.snd_apply (measurableSet_singleton y), finset_sum_measure_apply',
      Fintype.sum_prod_type_right, Finset.sum_eq_single y,
      ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hw (x, y)]
    · exact Finset.sum_congr rfl fun x _ ↦ by
        simp [smul_apply, Measure.dirac_apply' _ (measurable_snd (measurableSet_singleton y))]
    · intro y' _ hy'; exact Finset.sum_eq_zero fun x _ ↦ by
        simp [smul_apply, Measure.dirac_apply' _ (measurable_snd (measurableSet_singleton y)), hy']
    · intro hy; exact (hy (Finset.mem_univ y)).elim
  have hga (x : TorusGrid n) : gridMeasure a {x} = ENNReal.ofReal (a x) := by
    classical simp [gridMeasure_apply, Set.indicator_apply]
  have hgb (y : TorusGrid n) : gridMeasure b {y} = ENNReal.ofReal (b y) := by
    classical simp [gridMeasure_apply, Set.indicator_apply]
  rw [isSubCoupling_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · have h := h1 {x}; rw [hfst x, hga x] at h
      exact (ENNReal.ofReal_le_ofReal_iff (ha x)).1 h
    · have h := h2 {y}; rw [hsnd y, hgb y] at h
      exact (ENNReal.ofReal_le_ofReal_iff (hb y)).1 h
  · rintro ⟨hr, hc⟩
    refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
    · rw [← measure_eq_sum_dirac' π.fst, ← measure_eq_sum_dirac' (gridMeasure a),
        finset_sum_measure_apply', finset_sum_measure_apply']
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hfst x, hga x]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hr x)) bot_le
    · rw [← measure_eq_sum_dirac' π.snd, ← measure_eq_sum_dirac' (gridMeasure b),
        finset_sum_measure_apply', finset_sum_measure_apply']
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hsnd y, hgb y]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hc y)) bot_le

/-- Measurability of `v ↦ krUnbalancedDist p C (gridMeasure (a v)) (gridMeasure (b v))` (`0 ≤ C`)
when the nonnegative pixel weights `a v x`, `b v y` depend continuously on `v`. -/
theorem measurable_krUnbalancedDist_gridMeasure {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {n : ℕ} {p C : ℝ} (hC : 0 ≤ C)
    {a b : E → TorusGrid n → ℝ}
    (ha_cont : ∀ x, Continuous (fun v ↦ a v x)) (hb_cont : ∀ y, Continuous (fun v ↦ b v y))
    (ha_nonneg : ∀ v x, 0 ≤ a v x) (hb_nonneg : ∀ v y, 0 ≤ b v y) :
    Measurable fun v : E ↦ krUnbalancedDist p C (gridMeasure (a v)) (gridMeasure (b v)) := by
  let A : (TorusGrid n × TorusGrid n → ℚ) → Set E := fun q ↦
    {v | (∀ z, (0 : ℝ) ≤ (q z : ℝ)) ∧
      (∀ x, ∑ y, (q (x, y) : ℝ) ≤ a v x) ∧ (∀ y, ∑ x, (q (x, y) : ℝ) ≤ b v y)}
  have hA_meas (q : TorusGrid n × TorusGrid n → ℚ) : MeasurableSet (A q) := by
    have hA_eq : A q = (⋂ z, {v : E | (0 : ℝ) ≤ (q z : ℝ)}) ∩
        ((⋂ x, {v : E | ∑ y, (q (x, y) : ℝ) ≤ a v x}) ∩
          (⋂ y, {v : E | ∑ x, (q (x, y) : ℝ) ≤ b v y})) := by
      ext v; simp [A]
    rw [hA_eq]
    exact IsClosed.measurableSet <| (isClosed_iInter fun _ ↦ isClosed_const).inter <|
      (isClosed_iInter fun x ↦ isClosed_le continuous_const (ha_cont x)).inter
        (isClosed_iInter fun y ↦ isClosed_le continuous_const (hb_cont y))
  let F : (TorusGrid n × TorusGrid n → ℚ) → E → ℝ≥0∞ := fun q v ↦
    if v ∈ A q then
      (∑ z : TorusGrid n × TorusGrid n, ENNReal.ofReal (q z : ℝ) * edist z.1 z.2 ^ p) +
        ENNReal.ofReal (C ^ p / 2) *
          ((ENNReal.ofReal (∑ x, a v x) - ENNReal.ofReal (∑ z, (q z : ℝ))) +
            (ENNReal.ofReal (∑ y, b v y) - ENNReal.ofReal (∑ z, (q z : ℝ))))
    else ⊤
  have hF_meas (q : TorusGrid n × TorusGrid n → ℚ) : Measurable (F q) := by
    refine Measurable.ite (hA_meas q) ?_ measurable_const
    have ha_sum : Continuous fun v ↦ ENNReal.ofReal (∑ x, a v x) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have hb_sum : Continuous fun v ↦ ENNReal.ofReal (∑ y, b v y) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    exact measurable_const.add (measurable_const.mul
      ((ha_sum.measurable.sub measurable_const).add (hb_sum.measurable.sub measurable_const)))
  have hcost_eq (v : E) :
      krUnbalancedCost p C (gridMeasure (a v)) (gridMeasure (b v)) = ⨅ q, F q v := by
    refine le_antisymm (le_iInf fun q ↦ ?_) ?_
    · dsimp only [F]; split_ifs with hv
      · rcases hv with ⟨hq0, hqr, hqc⟩
        let πq := ∑ z : TorusGrid n × TorusGrid n, ENNReal.ofReal (q z : ℝ) • Measure.dirac z
        have hsub : IsSubCoupling πq (gridMeasure (a v)) (gridMeasure (b v)) :=
          (isSubCoupling_sum_dirac_iff hq0 (ha_nonneg v) (hb_nonneg v)).2 ⟨hqr, hqc⟩
        have hint : ∫⁻ z, edist z.1 z.2 ^ p ∂πq =
            ∑ z, ENNReal.ofReal (q z : ℝ) * edist z.1 z.2 ^ p := by
          rw [lintegral_finset_sum_measure'']; refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [lintegral_smul_measure, smul_eq_mul,
            lintegral_dirac' _ (measurable_edist.pow_const p)]
        have hπu : πq Set.univ = ENNReal.ofReal (∑ z, (q z : ℝ)) := by
          rw [finset_sum_measure_apply', ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hq0 z]
          simp [smul_apply]
        have hle := krUnbalancedCost_le p C hsub
        rw [hint, hπu, gridMeasure_univ_of_nonneg (ha_nonneg v),
          gridMeasure_univ_of_nonneg (hb_nonneg v)] at hle
        exact hle
      · exact le_top
    · rw [krUnbalancedCost_def]
      refine le_iInf₂ fun π hπ ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have _ : IsFiniteMeasure π :=
        ⟨(ne_top_of_le_ne_top (measure_ne_top (gridMeasure (a v)) _)
          (isSubCoupling_univ_le_left hπ)).lt_top⟩
      let w : TorusGrid n × TorusGrid n → ℝ := fun z ↦ (π {z}).toReal
      have hw_nn (z) : 0 ≤ w z := ENNReal.toReal_nonneg
      have hπ_eq : π = ∑ z, ENNReal.ofReal (w z) • Measure.dirac z := by
        simpa [w, ENNReal.ofReal_toReal (measure_ne_top π _)] using (measure_eq_sum_dirac' π).symm
      obtain ⟨hrow_le, hcol_le⟩ :=
        (isSubCoupling_sum_dirac_iff hw_nn (ha_nonneg v) (hb_nonneg v)).1 (hπ_eq ▸ hπ)
      let M : ℝ := (C ^ p + 1) * ((Fintype.card (TorusGrid n × TorusGrid n) : ℝ) + 1)
      have hM_pos : 0 < M := mul_pos (by linarith [Real.rpow_nonneg hC p]) (by positivity)
      let δ : ℝ := (ε : ℝ) / M
      have hδ_pos : 0 < δ := div_pos (NNReal.coe_pos.2 hε) hM_pos
      have hex (z : TorusGrid n × TorusGrid n) :
          ∃ r : ℚ, 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ w z ∧ w z - (r : ℝ) ≤ δ := by
        rcases eq_or_lt_of_le (hw_nn z) with h0 | hpos
        · exact ⟨0, by simp, by simp [← h0], by simp [← h0, hδ_pos.le]⟩
        · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt hpos (sub_lt_self (w z) hδ_pos))
          exact ⟨r, (le_max_left _ _).trans hr1.le, hr2.le,
            by linarith [(le_max_right _ _).trans hr1.le]⟩
      choose q hq0 hq_le hq_gap using hex
      have hv_mem : v ∈ A q := ⟨hq0,
        fun x ↦ (Finset.sum_le_sum fun y _ ↦ hq_le (x, y)).trans (hrow_le x),
        fun y ↦ (Finset.sum_le_sum fun x _ ↦ hq_le (x, y)).trans (hcol_le y)⟩
      refine (iInf_le (fun q ↦ F q v) q).trans ?_
      dsimp only [F]; simp only [hv_mem, ↓reduceIte]
      have htr : ∑ z, ENNReal.ofReal (q z : ℝ) * edist z.1 z.2 ^ p ≤
        ∫⁻ z, edist z.1 z.2 ^ p ∂π := by
        rw [hπ_eq, lintegral_finset_sum_measure'']; refine Finset.sum_le_sum fun z _ ↦ ?_
        rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ (measurable_edist.pow_const p)]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hq_le z)) bot_le
      have hpen :
          ENNReal.ofReal (C ^ p / 2) *
              ((ENNReal.ofReal (∑ x, a v x) - ENNReal.ofReal (∑ z, (q z : ℝ))) +
                (ENNReal.ofReal (∑ y, b v y) - ENNReal.ofReal (∑ z, (q z : ℝ)))) ≤
            ENNReal.ofReal (C ^ p / 2) *
              ((gridMeasure (a v) Set.univ - π Set.univ) +
                (gridMeasure (b v) Set.univ - π Set.univ)) + (ε : ℝ≥0∞) := by
        have hπu : π Set.univ = ENNReal.ofReal (∑ z, w z) := by
          rw [hπ_eq, finset_sum_measure_apply', ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hw_nn z]
          simp [smul_apply]
        have hwa : ∑ z, w z ≤ ∑ x, a v x := by
          rw [Fintype.sum_prod_type]; exact Finset.sum_le_sum fun x _ ↦ hrow_le x
        have hwb : ∑ z, w z ≤ ∑ y, b v y := by
          rw [Fintype.sum_prod_type_right]; exact Finset.sum_le_sum fun y _ ↦ hcol_le y
        have hqa : ∑ z, (q z : ℝ) ≤ ∑ x, a v x :=
          (Finset.sum_le_sum fun z _ ↦ hq_le z).trans hwa
        have hqb : ∑ z, (q z : ℝ) ≤ ∑ y, b v y :=
          (Finset.sum_le_sum fun z _ ↦ hq_le z).trans hwb
        have hCp_nn : 0 ≤ C ^ p / 2 := div_nonneg (Real.rpow_nonneg hC p) (by norm_num)
        rw [gridMeasure_univ_of_nonneg (ha_nonneg v), gridMeasure_univ_of_nonneg (hb_nonneg v), hπu,
          ← ENNReal.ofReal_sub _ (Finset.sum_nonneg fun z _ ↦ hq0 z),
          ← ENNReal.ofReal_sub _ (Finset.sum_nonneg fun z _ ↦ hq0 z),
          ← ENNReal.ofReal_sub _ (Finset.sum_nonneg fun z _ ↦ hw_nn z),
          ← ENNReal.ofReal_sub _ (Finset.sum_nonneg fun z _ ↦ hw_nn z),
          ← ENNReal.ofReal_add (sub_nonneg.2 hqa) (sub_nonneg.2 hqb),
          ← ENNReal.ofReal_add (sub_nonneg.2 hwa) (sub_nonneg.2 hwb),
          ← ENNReal.ofReal_mul hCp_nn, ← ENNReal.ofReal_mul hCp_nn,
          show (ε : ℝ≥0∞) = ENNReal.ofReal (ε : ℝ) from ENNReal.ofReal_coe_nnreal.symm,
          ← ENNReal.ofReal_add (mul_nonneg hCp_nn
            (add_nonneg (sub_nonneg.2 hwa) (sub_nonneg.2 hwb))) (NNReal.coe_nonneg ε)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hgap : (∑ z, w z) - ∑ z, (q z : ℝ) ≤
            (Fintype.card (TorusGrid n × TorusGrid n) : ℝ) * δ := by
          rw [← Finset.sum_sub_distrib]
          exact (Finset.sum_le_sum fun z _ ↦ hq_gap z).trans_eq (by simp)
        have hM_bound :
            C ^ p * ((Fintype.card (TorusGrid n × TorusGrid n) : ℝ) * δ) ≤ (ε : ℝ) := by
          have h1 : C ^ p * (Fintype.card (TorusGrid n × TorusGrid n) : ℝ) ≤ M := by
            dsimp only [M]; nlinarith [Real.rpow_nonneg hC p]
          calc _ = (C ^ p * (Fintype.card (TorusGrid n × TorusGrid n) : ℝ)) * δ := by ring
            _ ≤ M * δ := mul_le_mul_of_nonneg_right h1 hδ_pos.le
            _ = (ε : ℝ) := mul_div_cancel₀ _ hM_pos.ne'
        nlinarith [Real.rpow_nonneg hC p]
      exact (add_le_add htr hpen).trans_eq (add_assoc _ _ _).symm
  have heq : (fun v : E ↦ krUnbalancedDist p C (gridMeasure (a v)) (gridMeasure (b v))) =
      fun v ↦ (⨅ q, F q v).toReal ^ (1 / p) := funext fun v ↦ by
    rw [krUnbalancedDist_def, krUnbalancedEDist_def, ← ENNReal.toReal_rpow, hcost_eq v]
  rw [heq]; exact (Measurable.iInf hF_meas).ennreal_toReal.pow_const (1 / p)

/-- Measurability of `v ↦ signedKrUnbalancedDist p C (μ + v) μ` (`0 ≤ C`) on
`EuclideanSpace ℝ (TorusGrid n)`. -/
theorem measurable_signedKrUnbalancedDist_noise {n : ℕ} {p C : ℝ} (hC : 0 ≤ C)
    (μ : TorusGrid n → ℝ) :
    Measurable fun v : EuclideanSpace ℝ (TorusGrid n) ↦
      signedKrUnbalancedDist p C
        (discreteSignedMeasure (fun x ↦ μ x + v x)) (discreteSignedMeasure μ) := by
  have hm := measurable_krUnbalancedDist_gridMeasure (E := EuclideanSpace ℝ (TorusGrid n)) (p :=
    p) hC
    (a := fun v x ↦ max (μ x + v x) 0 + max (-μ x) 0)
    (b := fun v y ↦ max (μ y) 0 + max (-(μ y + v y)) 0)
    (fun x ↦ ((continuous_const.add (PiLp.continuous_apply 2 (fun _ ↦ ℝ) x)).max
      continuous_const).add continuous_const)
    (fun y ↦ continuous_const.add
      ((continuous_const.add (PiLp.continuous_apply 2 (fun _ ↦ ℝ) y)).neg.max continuous_const))
    (fun _ _ ↦ add_nonneg (le_max_right _ _) (le_max_right _ _))
    (fun _ _ ↦ add_nonneg (le_max_right _ _) (le_max_right _ _))
  have heq : (fun v : EuclideanSpace ℝ (TorusGrid n) ↦
      krUnbalancedDist p C
        (gridMeasure fun x ↦ max (μ x + v x) 0 + max (-μ x) 0)
        (gridMeasure fun y ↦ max (μ y) 0 + max (-(μ y + v y)) 0)) =
      fun v : EuclideanSpace ℝ (TorusGrid n) ↦
        signedKrUnbalancedDist p C
          (discreteSignedMeasure (fun x ↦ μ x + v x)) (discreteSignedMeasure μ) :=
    funext fun v ↦ by
      rw [signedKrUnbalancedDist_discreteSignedMeasure, splitPosPartMeasure_def,
        splitNegPartMeasure_def, gridMeasure_add_posParts, gridMeasure_add_posParts]; rfl
  rwa [heq] at hm

/-- Integrability of `signedKrUnbalancedDist p C (μ + ε) μ ^ p` (`0 < p`, `0 ≤ C`) under zero-sum
Gaussian pixel noise. -/
theorem integrable_signedKrUnbalancedDist_noise_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {p C σ : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (μ : TorusGrid n → ℝ) {ε : Ω → EuclideanSpace ℝ (TorusGrid n)}
    (hε : HasLaw ε (zeroSumGaussian (TorusGrid n) σ) P) :
    Integrable (fun ω ↦ signedKrUnbalancedDist p C
      (discreteSignedMeasure (fun x ↦ μ x + ε ω x)) (discreteSignedMeasure μ) ^ p) P := by
  have _ : IsProbabilityMeasure P := hε.isProbabilityMeasure
  have hmeas : AEStronglyMeasurable (fun ω ↦ signedKrUnbalancedDist p C
      (discreteSignedMeasure (fun x ↦ μ x + ε ω x)) (discreteSignedMeasure μ) ^ p) P :=
    (((measurable_signedKrUnbalancedDist_noise (p := p) hC μ).pow_const p).comp_aemeasurable
      hε.aemeasurable).aestronglyMeasurable
  refine (((integrable_const (2 * ∑ x : TorusGrid n, |μ x|)).add
      (integrable_sum_abs_hasLaw hε)).const_mul (C ^ p / 2)).mono'
    hmeas (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (signedKrUnbalancedDist_nonneg _ _ _ _) _),
    signedKrUnbalancedDist_discreteSignedMeasure, krUnbalancedDist_rpow_eq hp C]
  have hle := krUnbalancedCost_le_zero_coupling p C
    (splitPosPartMeasure (fun x ↦ μ x + ε ω x) μ) (splitNegPartMeasure (fun x ↦ μ x + ε ω x) μ)
  rw [splitPosPartMeasure_univ_add_splitNegPartMeasure_univ,
    ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hC p) (by norm_num))] at hle
  have hnn : 0 ≤ C ^ p / 2 * ∑ x : TorusGrid n, (|μ x + ε ω x| + |μ x|) :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg hC p) (by norm_num))
      (Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
  calc _ ≤ C ^ p / 2 * ∑ x : TorusGrid n, (|μ x + ε ω x| + |μ x|) := by
        simpa [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ ≤ C ^ p / 2 * (2 * ∑ x : TorusGrid n, |μ x| + ∑ x : TorusGrid n, |ε ω x|) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Real.rpow_nonneg hC p) (by norm_num))
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun x _ ↦ by linarith [abs_add_le (μ x) (ε ω x)]

/-- Integrability of `signedKrUnbalancedDist p C (μ + ε) μ` (`1 ≤ p`, `0 ≤ C`) under zero-sum
Gaussian pixel noise. -/
theorem integrable_signedKrUnbalancedDist_noise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {p C σ : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    (μ : TorusGrid n → ℝ) {ε : Ω → EuclideanSpace ℝ (TorusGrid n)}
    (hε : HasLaw ε (zeroSumGaussian (TorusGrid n) σ) P) :
    Integrable (fun ω ↦ signedKrUnbalancedDist p C
      (discreteSignedMeasure (fun x ↦ μ x + ε ω x)) (discreteSignedMeasure μ)) P := by
  have _ : IsProbabilityMeasure P := hε.isProbabilityMeasure
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hmeas : AEStronglyMeasurable (fun ω ↦ signedKrUnbalancedDist p C
      (discreteSignedMeasure (fun x ↦ μ x + ε ω x)) (discreteSignedMeasure μ)) P :=
    ((measurable_signedKrUnbalancedDist_noise (p := p) hC μ).comp_aemeasurable
      hε.aemeasurable).aestronglyMeasurable
  refine ((integrable_const (1 : ℝ)).add
      (integrable_signedKrUnbalancedDist_noise_rpow hp_pos hC μ hε)).mono'
    hmeas (ae_of_all _ fun ω ↦ ?_)
  set x := signedKrUnbalancedDist p C
    (discreteSignedMeasure (fun x ↦ μ x + ε ω x)) (discreteSignedMeasure μ)
  have hx : 0 ≤ x := signedKrUnbalancedDist_nonneg _ _ _ _
  rw [Real.norm_of_nonneg hx]
  change x ≤ 1 + x ^ p
  rcases le_total x 1 with h1 | h1
  · linarith [Real.rpow_nonneg hx p]
  · linarith [show x ≤ x ^ p by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 hp]

end Regularity

/-! ### 2. Theorem B.2: Expected unbalanced KR distance under zero-sum Gaussian noise -/

section Theorem72

/-- General `p ≥ 1` moment bound underlying Theorem B.2
(`ICML_camera_ready_for_arxiv.tex:1449-1500`). -/
theorem thm_kr_between_measure_and_noisy_counterpart_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : ℕ} (hη : 1 ≤ η) {p C σ : ℝ} (hp : 1 ≤ p) (hC : 0 < C) (hσ : 0 ≤ σ)
    (μ : TorusGrid (2 ^ η) → ℝ)
    {ε : Ω → EuclideanSpace ℝ (TorusGrid (2 ^ η))}
    (hε : HasLaw ε (zeroSumGaussian (TorusGrid (2 ^ η)) σ) P) :
    let D := Metric.diam (Set.univ : Set (TorusGrid (2 ^ η)))
    let lStar := krCutoffLevel η D C
    ∫ ω, signedKrUnbalancedDist p C
        (discreteSignedMeasure (fun x ↦ μ x + ε ω x)) (discreteSignedMeasure μ) ^ p ∂P ≤
      D ^ p * (2 : ℝ) ^ (3 * p - 1) * (√(2 / Real.pi) * σ) * ((2 ^ η : ℕ) : ℝ) *
        ∑ k ∈ Finset.Icc lStar η, (2 : ℝ) ^ ((1 - p) * (k : ℝ)) := by
  intro D lStar
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hn : 2 ≤ 2 ^ η := (pow_one 2).symm.trans_le (Nat.pow_le_pow_right zero_lt_two hη)
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  have hint_cell (k : ℕ) (q : Fin (2 ^ k) × Fin (2 ^ k)) :
      Integrable (fun ω ↦ |∑ x ∈ torusDyadicCellFinset (2 ^ η) k q, ε ω x|) P :=
    (integrable_finsetSum _ fun x _ ↦
      have _ := hε.isProbabilityMeasure
      ((hε.eval_zeroSumGaussian x).memLp
        (ProbabilityTheory.memLp_id_gaussianReal' 1 (by simp))).integrable le_rfl).abs
  have hint_sum (k : ℕ) : Integrable (fun ω ↦ ∑ q : Fin (2 ^ k) × Fin (2 ^ k),
      |∑ x ∈ torusDyadicCellFinset (2 ^ η) k q, ε ω x|) P :=
    integrable_finsetSum Finset.univ fun q _ ↦ hint_cell k q
  have hint_rhs : Integrable (fun ω ↦ D ^ p * (2 : ℝ) ^ (3 * p - 1) *
      ∑ k ∈ Finset.Icc lStar η, (2 : ℝ) ^ (-(p * (k : ℝ))) *
        ∑ q : Fin (2 ^ k) × Fin (2 ^ k),
          |∑ x ∈ torusDyadicCellFinset (2 ^ η) k q, ε ω x|) P :=
    (integrable_finsetSum _ fun k _ ↦ (hint_sum k).const_mul _).const_mul _
  have hae : ∀ᵐ ω ∂P,
      signedKrUnbalancedDist p C
          (discreteSignedMeasure (fun x ↦ μ x + ε ω x)) (discreteSignedMeasure μ) ^ p ≤
        D ^ p * (2 : ℝ) ^ (3 * p - 1) *
          ∑ k ∈ Finset.Icc lStar η, (2 : ℝ) ^ (-(p * (k : ℝ))) *
            ∑ q : Fin (2 ^ k) × Fin (2 ^ k),
              |∑ x ∈ torusDyadicCellFinset (2 ^ η) k q, ε ω x| := by
    filter_upwards [prop_noise_model_properties_sum_zero hn hε] with ω hω
    rw [signedKrUnbalancedDist_discreteSignedMeasure]
    have hpr := prop_kr_rpow hη hp hC
      (splitPosPartMeasure (fun x ↦ μ x + ε ω x) μ)
      (splitNegPartMeasure (fun x ↦ μ x + ε ω x) μ)
    have huniv :
        (splitPosPartMeasure (fun x ↦ μ x + ε ω x) μ Set.univ).toReal -
          (splitNegPartMeasure (fun x ↦ μ x + ε ω x) μ Set.univ).toReal = 0 := by
      rw [splitPosPartMeasure_toReal_sub_splitNegPartMeasure_toReal]
      simpa [Pi.sub_apply] using hω
    have hcell (k : ℕ) (q : Fin (2 ^ k) × Fin (2 ^ k)) :
        (splitPosPartMeasure (fun x ↦ μ x + ε ω x) μ (torusDyadicCell (2 ^ η) k q)).toReal -
          (splitNegPartMeasure (fun x ↦ μ x + ε ω x) μ (torusDyadicCell (2 ^ η) k q)).toReal =
          ∑ x ∈ torusDyadicCellFinset (2 ^ η) k q, ε ω x := by
      classical
      rw [splitPosPartMeasure_toReal_sub_splitNegPartMeasure_toReal, ← coe_torusDyadicCellFinset]
      have hsub (x : TorusGrid (2 ^ η)) : ((fun y ↦ μ y + ε ω y) - μ) x = ε ω x := by
        simp [Pi.sub_apply]
      simp only [Set.indicator_apply, Finset.mem_coe, hsub, ← Finset.sum_filter]
      congr 1; ext x; simp
    simp only [huniv, abs_zero, mul_zero, zero_add] at hpr
    exact hpr.trans_eq (by
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; exact Finset.sum_congr rfl fun q _ ↦ congrArg abs (hcell k q))
  calc _ ≤ ∫ ω, D ^ p * (2 : ℝ) ^ (3 * p - 1) *
          ∑ k ∈ Finset.Icc lStar η, (2 : ℝ) ^ (-(p * (k : ℝ))) *
            ∑ q : Fin (2 ^ k) × Fin (2 ^ k),
              |∑ x ∈ torusDyadicCellFinset (2 ^ η) k q, ε ω x| ∂P :=
        integral_mono_ae (integrable_signedKrUnbalancedDist_noise_rpow hp_pos hC.le μ hε)
          hint_rhs hae
    _ = D ^ p * (2 : ℝ) ^ (3 * p - 1) *
          ∑ k ∈ Finset.Icc lStar η, (2 : ℝ) ^ (-(p * (k : ℝ))) *
            ∑ q : Fin (2 ^ k) × Fin (2 ^ k),
              ∫ ω, |∑ x ∈ torusDyadicCellFinset (2 ^ η) k q, ε ω x| ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ (hint_sum k).const_mul _]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, integral_finsetSum _ fun q _ ↦ hint_cell k q]
    _ ≤ D ^ p * (2 : ℝ) ^ (3 * p - 1) *
          ∑ k ∈ Finset.Icc lStar η, (2 : ℝ) ^ (-(p * (k : ℝ))) *
            (√(2 / Real.pi) * σ * (((2 ^ k : ℕ) : ℝ) * ((2 ^ η : ℕ) : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
        have hmin : min ((2 ^ k : ℕ) : ℝ) ((2 ^ η : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) :=
          min_eq_left (by exact_mod_cast Nat.pow_le_pow_right zero_lt_two (Finset.mem_Icc.1 hk).2)
        calc _ ≤ √(2 / Real.pi) * σ * ∑ q : Fin (2 ^ k) × Fin (2 ^ k),
                √((torusDyadicCellFinset (2 ^ η) k q).card : ℝ) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum fun q _ ↦
                hε.integral_abs_sum_finset_le (card_torusGrid_gt_one hn) hσ _
          _ ≤ √(2 / Real.pi) * σ *
                (min ((2 ^ k : ℕ) : ℝ) ((2 ^ η : ℕ) : ℝ) * ((2 ^ η : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_sqrt_card_torusDyadicCellFinset_le (2 ^ η) k)
                (mul_nonneg (Real.sqrt_nonneg _) hσ)
          _ = _ := by rw [hmin]
    _ = _ := by
        rw [mul_assoc (D ^ p * (2 : ℝ) ^ (3 * p - 1)), mul_assoc (D ^ p * (2 : ℝ) ^ (3 * p - 1))]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpow : (2 : ℝ) ^ (-(p * (k : ℝ))) * ((2 ^ k : ℕ) : ℝ) =
            (2 : ℝ) ^ ((1 - p) * (k : ℝ)) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) k,
            ← Real.rpow_add zero_lt_two]; congr 1; ring
        calc _ = (√(2 / Real.pi) * σ * ((2 ^ η : ℕ) : ℝ)) *
                ((2 : ℝ) ^ (-(p * (k : ℝ))) * ((2 ^ k : ℕ) : ℝ)) := by ring
          _ = _ := by rw [hpow]

/-- Theorem B.2 (`ICML_camera_ready_for_arxiv.tex:1449-1456`, `p = 1` case,
matching line 1456 literally). -/
theorem thm_kr_between_measure_and_noisy_counterpart_p1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : ℕ} (hη : 1 ≤ η) {C σ : ℝ} (hC : 0 < C) (hσ : 0 ≤ σ)
    (μ : TorusGrid (2 ^ η) → ℝ)
    {ε : Ω → EuclideanSpace ℝ (TorusGrid (2 ^ η))}
    (hε : HasLaw ε (zeroSumGaussian (TorusGrid (2 ^ η)) σ) P) :
    let D := Metric.diam (Set.univ : Set (TorusGrid (2 ^ η)))
    let lStar := krCutoffLevel η D C
    ∫ ω, signedKrUnbalancedDist 1 C
        (discreteSignedMeasure (fun x ↦ μ x + ε ω x)) (discreteSignedMeasure μ) ∂P ≤
      D ^ (1 : ℝ) * (2 : ℝ) ^ (3 * (1 : ℝ) - 1) * (√2 * σ / √Real.pi) *
        ((2 ^ η : ℕ) : ℝ) * ((η : ℝ) - (lStar : ℝ) + 1) := by
  intro D lStar
  have h := thm_kr_between_measure_and_noisy_counterpart_rpow hη (p := 1) le_rfl hC hσ μ hε
  dsimp only at h
  have hlStar_le : lStar ≤ η := krCutoffLevel_le hη D C
  have hsum : ∑ k ∈ Finset.Icc lStar η, (2 : ℝ) ^ ((1 - (1 : ℝ)) * (k : ℝ)) =
      (η : ℝ) - (lStar : ℝ) + 1 := by
    simp only [sub_self, zero_mul, Real.rpow_zero, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      mul_one]
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
  have hconst : √(2 / Real.pi) * σ = √2 * σ / √Real.pi := by rw [Real.sqrt_div zero_le_two]; ring
  have hlhs : (fun ω ↦ signedKrUnbalancedDist 1 C
      (discreteSignedMeasure (fun x ↦ μ x + ε ω x)) (discreteSignedMeasure μ) ^ (1 : ℝ)) =
      fun ω ↦ signedKrUnbalancedDist 1 C
        (discreteSignedMeasure (fun x ↦ μ x + ε ω x)) (discreteSignedMeasure μ) := by
    funext ω; exact Real.rpow_one _
  rw [hlhs, hsum, hconst] at h
  exact h

private lemma two_mul_two_rpow (x : ℝ) : 2 * (2 : ℝ) ^ x = (2 : ℝ) ^ (1 + x) := by
  rw [Real.rpow_add zero_lt_two, Real.rpow_one]

private lemma sum_two_neg_Icc {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, (2 : ℝ) ^ (-(k : ℝ)) =
      (2 : ℝ) ^ (1 - (a : ℝ)) - (2 : ℝ) ^ (-(b : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction m with
  | zero =>
    simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
    have h1 : (2 : ℝ) ^ (1 - (a : ℝ)) = 2 * (2 : ℝ) ^ (-(a : ℝ)) := by
      rw [two_mul_two_rpow, sub_eq_add_neg]
    linarith
  | succ m ih =>
    have hsplit : Finset.Icc a (a + (m + 1)) = insert (a + (m + 1)) (Finset.Icc a (a + m)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : (2 : ℝ) ^ (-((a + m : ℕ) : ℝ)) = 2 * (2 : ℝ) ^ (-((a + (m + 1) : ℕ) : ℝ)) := by
      rw [two_mul_two_rpow]; congr 1; push_cast; ring
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, h2]; ring

/-- Theorem B.2 (`ICML_camera_ready_for_arxiv.tex:1449-1457`, repaired `p = 2`
second-moment bound matching the RHS of line 1457 literally). -/
theorem thm_kr_between_measure_and_noisy_counterpart_p2_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : ℕ} (hη : 1 ≤ η) {C σ : ℝ} (hC : 0 < C) (hσ : 0 ≤ σ)
    (μ : TorusGrid (2 ^ η) → ℝ)
    {ε : Ω → EuclideanSpace ℝ (TorusGrid (2 ^ η))}
    (hε : HasLaw ε (zeroSumGaussian (TorusGrid (2 ^ η)) σ) P) :
    let D := Metric.diam (Set.univ : Set (TorusGrid (2 ^ η)))
    let lStar := krCutoffLevel η D C
    ∫ ω, signedKrUnbalancedDist 2 C
        (discreteSignedMeasure (fun x ↦ μ x + ε ω x)) (discreteSignedMeasure μ) ^ (2 : ℝ) ∂P ≤
      D ^ (2 : ℝ) * (2 : ℝ) ^ (3 * (2 : ℝ) - 1) * (σ / √(2 * Real.pi)) *
        ((2 ^ η : ℕ) : ℝ) * ((2 : ℝ) ^ (2 - (lStar : ℝ)) - (2 : ℝ) ^ (1 - (η : ℝ))) := by
  intro D lStar
  have h := thm_kr_between_measure_and_noisy_counterpart_rpow hη (p := 2) (by norm_num) hC hσ μ hε
  have hsum : ∑ k ∈ Finset.Icc lStar η, (2 : ℝ) ^ ((1 - (2 : ℝ)) * (k : ℝ)) =
      (2 : ℝ) ^ (1 - (lStar : ℝ)) - (2 : ℝ) ^ (-(η : ℝ)) := by
    simpa [show ∀ k : ℕ, (1 - (2 : ℝ)) * (k : ℝ) = -(k : ℝ) from fun _ ↦ by ring] using
      sum_two_neg_Icc (krCutoffLevel_le hη D C)
  have hsqrt : √(2 / Real.pi) = 2 / √(2 * Real.pi) := by
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
    have h2 : √2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
    have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    field_simp; nlinarith [Real.sq_sqrt zero_le_two]
  refine h.trans_eq ?_; rw [hsum, hsqrt]
  calc _ = D ^ (2 : ℝ) * (2 : ℝ) ^ (3 * (2 : ℝ) - 1) * (σ / √(2 * Real.pi)) *
          ((2 ^ η : ℕ) : ℝ) * (2 * (2 : ℝ) ^ (1 - (lStar : ℝ)) - 2 * (2 : ℝ) ^ (-(η : ℝ))) := by
        ring
    _ = _ := by
        rw [two_mul_two_rpow, two_mul_two_rpow,
          show (1 : ℝ) + (1 - (lStar : ℝ)) = 2 - (lStar : ℝ) by ring,
          show (1 : ℝ) + -(η : ℝ) = 1 - (η : ℝ) by ring]

/-- Theorem B.2 (`ICML_camera_ready_for_arxiv.tex:1449-1457`, `p = 2`
first-moment corollary via Cauchy–Schwarz). -/
theorem thm_kr_between_measure_and_noisy_counterpart_p2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : ℕ} (hη : 1 ≤ η) {C σ : ℝ} (hC : 0 < C) (hσ : 0 ≤ σ)
    (μ : TorusGrid (2 ^ η) → ℝ)
    {ε : Ω → EuclideanSpace ℝ (TorusGrid (2 ^ η))}
    (hε : HasLaw ε (zeroSumGaussian (TorusGrid (2 ^ η)) σ) P) :
    let D := Metric.diam (Set.univ : Set (TorusGrid (2 ^ η)))
    let lStar := krCutoffLevel η D C
    ∫ ω, signedKrUnbalancedDist 2 C
        (discreteSignedMeasure (fun x ↦ μ x + ε ω x)) (discreteSignedMeasure μ) ∂P ≤
      (D ^ (2 : ℝ) * (2 : ℝ) ^ (3 * (2 : ℝ) - 1) * (σ / √(2 * Real.pi)) *
        ((2 ^ η : ℕ) : ℝ) * ((2 : ℝ) ^ (2 - (lStar : ℝ)) - (2 : ℝ) ^ (1 - (η : ℝ)))) ^
          (1 / 2 : ℝ) := by
  intro D lStar
  have _ : IsProbabilityMeasure P := hε.isProbabilityMeasure
  let f : Ω → ℝ := fun ω ↦ signedKrUnbalancedDist 2 C
    (discreteSignedMeasure (fun x ↦ μ x + ε ω x)) (discreteSignedMeasure μ)
  have hf_int : Integrable f P := integrable_signedKrUnbalancedDist_noise (by norm_num) hC.le μ hε
  have hf2_int : Integrable (fun ω ↦ f ω ^ (2 : ℝ)) P :=
    integrable_signedKrUnbalancedDist_noise_rpow (by norm_num) hC.le μ hε
  set c := ∫ ω, f ω ∂P
  have hc_nn : 0 ≤ c := integral_nonneg fun ω ↦ signedKrUnbalancedDist_nonneg _ _ _ _
  have hsq_le : c ^ (2 : ℝ) ≤ ∫ ω, f ω ^ (2 : ℝ) ∂P := by
    have hexp (ω : Ω) : (f ω - c) ^ 2 = (f ω ^ (2 : ℝ) - (2 * c) * f ω) + c ^ 2 := by
      rw [Real.rpow_two]; ring
    have h1 : Integrable (fun ω ↦ f ω ^ (2 : ℝ) - (2 * c) * f ω) P :=
      hf2_int.sub (hf_int.const_mul (2 * c))
    have hnonneg : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    simp_rw [hexp] at hnonneg
    rw [integral_add h1 (integrable_const (c ^ 2)),
      integral_sub hf2_int (hf_int.const_mul (2 * c)), integral_const_mul, integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hnonneg
    rw [Real.rpow_two]; linarith
  have hcs : c ≤ (∫ ω, f ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hc_nn 2) hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_mul hc_nn, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h
  exact hcs.trans (Real.rpow_le_rpow
    (integral_nonneg fun ω ↦ Real.rpow_nonneg (signedKrUnbalancedDist_nonneg _ _ _ _) _)
    (thm_kr_between_measure_and_noisy_counterpart_p2_sq hη hC hσ μ hε) (by norm_num))

end Theorem72

/-! ### 3. Lower bound helper and non-vacuity witness -/

section LowerBoundAndWitness

/-- Pointwise lower bound on the signed unbalanced KR distance for any zero-sum perturbation `e`
on `TorusGrid n`: `min (1 / n) C * (∑ x, max (e x) 0) ^ (1 / p) ≤ KR_{p,C}^\pm(μ + e, μ)`. -/
theorem krUnbalancedDist_ge_min_inv_n_mul_posPart_rpow {n : ℕ} {p C : ℝ}
    (hp : 0 < p) (hC : 0 ≤ C) (μ e : TorusGrid n → ℝ) (he : ∑ x : TorusGrid n, e x = 0) :
    min (1 / (n : ℝ)) C * (∑ x : TorusGrid n, max (e x) 0) ^ (1 / p) ≤
      signedKrUnbalancedDist p C
        (discreteSignedMeasure (fun x ↦ μ x + e x)) (discreteSignedMeasure μ) := by
  rw [signedKrUnbalancedDist_discreteSignedMeasure]
  let S := splitPosPartMeasure (fun x ↦ μ x + e x) μ
  let T := splitNegPartMeasure (fun x ↦ μ x + e x) μ
  let c : ℝ := min (1 / (n : ℝ)) C
  have hc_nn : 0 ≤ c := le_min (by positivity) hC
  have hST_univ : S Set.univ = T Set.univ := by
    rw [splitPosPartMeasure_univ_eq_splitNegPartMeasure_univ_iff, Finset.sum_add_distrib, he,
      add_zero]
  have hcost_ge :
      ENNReal.ofReal (c ^ p * ∑ x : TorusGrid n, max (e x) 0) ≤ krUnbalancedCost p C S T := by
    rw [krUnbalancedCost_def]
    refine le_iInf₂ fun π hπ ↦ ?_
    have _ : IsFiniteMeasure π :=
      ⟨(ne_top_of_le_ne_top (measure_ne_top S Set.univ) (isSubCoupling_univ_le_left hπ)).lt_top⟩
    let U : Set (TorusGrid n × TorusGrid n) := {z | z.1 ≠ z.2}
    have hU : MeasurableSet U := U.toFinite.measurableSet
    have htrans : ENNReal.ofReal (c ^ p) * π U ≤ ∫⁻ z, edist z.1 z.2 ^ p ∂π := by
      calc _ = ∫⁻ _z in U, ENNReal.ofReal (c ^ p) ∂π := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ z in U, edist z.1 z.2 ^ p ∂π := setLIntegral_mono' hU fun z hz ↦ by
            calc ENNReal.ofReal (c ^ p)
                ≤ ENNReal.ofReal ((1 / (n : ℝ)) ^ p) :=
                  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hc_nn (min_le_left _ _) hp.le)
              _ = ENNReal.ofReal (1 / (n : ℝ)) ^ p :=
                  (ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le).symm
              _ ≤ edist z.1 z.2 ^ p := by
                  rw [edist_dist]; exact ENNReal.rpow_le_rpow
                    (ENNReal.ofReal_le_ofReal (torusGrid_one_div_le_dist_of_ne hz)) hp.le
        _ ≤ _ := setLIntegral_le_lintegral U _
    have hpen : ENNReal.ofReal (c ^ p) * (S Set.univ - π Set.univ) ≤
        ENNReal.ofReal (C ^ p / 2) * ((S Set.univ - π Set.univ) + (T Set.univ - π Set.univ)) := by
      rw [← hST_univ, ← two_mul, ← mul_assoc,
        show ENNReal.ofReal (C ^ p / 2) * 2 = ENNReal.ofReal (C ^ p) by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hC p) (by norm_num))]
          congr 1; ring]
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hc_nn (min_le_right _ _) hp.le)) bot_le
    have hmass_lb :
        ENNReal.ofReal (∑ x : TorusGrid n, max (e x) 0) ≤ π U + (S Set.univ - π Set.univ) := by
      have hfin : π U + (S Set.univ - π Set.univ) ≠ ⊤ :=
        ENNReal.add_ne_top.2
          ⟨measure_ne_top π U, ne_top_of_le_ne_top (measure_ne_top S _) tsub_le_self⟩
      rw [← ENNReal.ofReal_toReal hfin]; refine ENNReal.ofReal_le_ofReal ?_
      rw [ENNReal.toReal_add (measure_ne_top π U)
          (ne_top_of_le_ne_top (measure_ne_top S _) tsub_le_self),
        ENNReal.toReal_sub_of_le (isSubCoupling_univ_le_left hπ) (measure_ne_top S _)]
      have hpart_π : π Set.univ = π U + π Uᶜ := by
        rw [← measure_union disjoint_compl_right hU.compl, Set.union_compl_self]
      have hπUc : π Uᶜ = ∑ x : TorusGrid n, π {(x, x)} := by
        have hUc : Uᶜ = ⋃ x ∈ (Finset.univ : Finset (TorusGrid n)), ({(x, x)} : Set _) := by
          ext ⟨x, y⟩; simp [U, eq_comm]
        rw [hUc, measure_biUnion_finset
          (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.2 (by simp [hxy]))
          (fun _ _ ↦ measurableSet_singleton _)]
      have hSuniv : S Set.univ = ∑ x : TorusGrid n, S {x} := by
        have hpart : (⋃ x ∈ (Finset.univ : Finset (TorusGrid n)), ({x} : Set (TorusGrid n))) =
            Set.univ := by ext x; simp
        rw [← hpart, measure_biUnion_finset (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.2 hxy)
          (fun _ _ ↦ measurableSet_singleton _)]
      have hreal_eq :
          (π U).toReal + ((S Set.univ).toReal - (π Set.univ).toReal) =
            ∑ x : TorusGrid n, ((S {x}).toReal - (π {(x, x)}).toReal) := by
        rw [hpart_π, ENNReal.toReal_add (measure_ne_top π U) (measure_ne_top π Uᶜ), hπUc, hSuniv,
          ENNReal.toReal_sum fun _ _ ↦ measure_ne_top S _,
          ENNReal.toReal_sum fun _ _ ↦ measure_ne_top π _, Finset.sum_sub_distrib]; ring
      rw [hreal_eq]
      refine Finset.sum_le_sum fun x _ ↦ max_le ?_ ?_
      · have hπT : π {(x, x)} ≤ T {x} :=
          (measure_mono (by simp : {(x, x)} ⊆ Prod.snd ⁻¹' {x})).trans <|
            (Measure.snd_apply (measurableSet_singleton x)).symm.trans_le (hπ.snd_le {x})
        have hST_x : (S {x}).toReal - (T {x}).toReal = e x := by
          classical rw [splitPosPartMeasure_toReal_sub_splitNegPartMeasure_toReal]
          simp [Set.indicator_apply, Pi.sub_apply]
        linarith [ENNReal.toReal_mono (measure_ne_top T _) hπT]
      · have hπS : π {(x, x)} ≤ S {x} :=
          (measure_mono (by simp : {(x, x)} ⊆ Prod.fst ⁻¹' {x})).trans <|
            (Measure.fst_apply (measurableSet_singleton x)).symm.trans_le (hπ.fst_le {x})
        linarith [ENNReal.toReal_mono (measure_ne_top S _) hπS]
    calc _ = ENNReal.ofReal (c ^ p) * ENNReal.ofReal (∑ x : TorusGrid n, max (e x) 0) :=
          ENNReal.ofReal_mul (Real.rpow_nonneg hc_nn p)
      _ ≤ ENNReal.ofReal (c ^ p) * (π U + (S Set.univ - π Set.univ)) := by gcongr
      _ = ENNReal.ofReal (c ^ p) * π U + ENNReal.ofReal (c ^ p) * (S Set.univ - π Set.univ) :=
          mul_add _ _ _
      _ ≤ _ := add_le_add htrans hpen
  have hsum_nn : 0 ≤ ∑ x : TorusGrid n, max (e x) 0 :=
    Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hrpow : (c * (∑ x : TorusGrid n, max (e x) 0) ^ (1 / p)) ^ p ≤
      krUnbalancedDist p C S T ^ p := by
    rw [Real.mul_rpow hc_nn (Real.rpow_nonneg hsum_nn _), ← Real.rpow_mul hsum_nn,
      one_div_mul_cancel hp.ne', Real.rpow_one, krUnbalancedDist_rpow_eq hp C S T]
    simpa [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hc_nn p) hsum_nn)] using
      ENNReal.toReal_mono (krUnbalancedCost_ne_top p C S T) hcost_ge
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg hc_nn (Real.rpow_nonneg hsum_nn _)) p)
    hrpow (by positivity : (0 : ℝ) ≤ 1 / p)
  rwa [← Real.rpow_mul (mul_nonneg hc_nn (Real.rpow_nonneg hsum_nn _)),
    ← Real.rpow_mul (krUnbalancedDist_nonneg p C S T),
    mul_one_div_cancel hp.ne', Real.rpow_one, Real.rpow_one] at h1

/-- Non-vacuity witness on `TorusGrid 4` (`η = 2`, `C = 1`, `σ = 1`) with uniform probability
image `μ = 1 / 16`: instantiates Proposition B.1 (`prop_kr_one`, on genuinely unequal-mass
measures) and Theorem B.2 (`thm_kr_between_measure_and_noisy_counterpart_p1` and
`thm_kr_between_measure_and_noisy_counterpart_p2`). -/
theorem unbalancedKR_torusGrid_four_witness :
    let P := zeroSumGaussian (TorusGrid 4) 1
    let μ : TorusGrid 4 → ℝ := fun _ ↦ 1 / 16
    let ν : TorusGrid 4 → ℝ := fun _ ↦ 1 / 8
    let D := Metric.diam (Set.univ : Set (TorusGrid 4))
    let lStar := krCutoffLevel 2 D 1
    (∀ x : TorusGrid 4, 0 ≤ μ x) ∧
    (∑ x : TorusGrid 4, μ x = 1) ∧
    (gridMeasure μ Set.univ ≠ gridMeasure ν Set.univ) ∧
    krUnbalancedDist 1 1 (gridMeasure μ) (gridMeasure ν) ≤
      1 / 2 * |((gridMeasure μ) Set.univ).toReal - ((gridMeasure ν) Set.univ).toReal| +
        D * 4 * ∑ k ∈ Finset.Icc lStar 2, (2 : ℝ) ^ (-(k : ℝ)) *
          ∑ q : Fin (2 ^ k) × Fin (2 ^ k),
            |((gridMeasure μ) (torusDyadicCell 4 k q)).toReal -
              ((gridMeasure ν) (torusDyadicCell 4 k q)).toReal| ∧
    ∫ ω, signedKrUnbalancedDist 1 1
        (discreteSignedMeasure (fun x ↦ μ x + ω x)) (discreteSignedMeasure μ) ∂P ≤
      D ^ (1 : ℝ) * (2 : ℝ) ^ (3 * (1 : ℝ) - 1) * (√2 * 1 / √Real.pi) *
        ((2 ^ 2 : ℕ) : ℝ) * ((2 : ℝ) - (lStar : ℝ) + 1) ∧
    ∫ ω, signedKrUnbalancedDist 2 1
        (discreteSignedMeasure (fun x ↦ μ x + ω x)) (discreteSignedMeasure μ) ∂P ≤
      (D ^ (2 : ℝ) * (2 : ℝ) ^ (3 * (2 : ℝ) - 1) * (1 / √(2 * Real.pi)) *
        ((2 ^ 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 - (lStar : ℝ)) - (2 : ℝ) ^ (1 - (2 : ℝ)))) ^
          (1 / 2 : ℝ) := by
  intro P μ ν D lStar
  have hid : HasLaw id (zeroSumGaussian (TorusGrid 4) 1) P :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hμ_nn : ∀ x : TorusGrid 4, 0 ≤ μ x := fun _ ↦ by norm_num
  have hν_nn : ∀ x : TorusGrid 4, 0 ≤ ν x := fun _ ↦ by norm_num
  have hμ_sum : ∑ x : TorusGrid 4, μ x = 1 := by
    simp only [μ, Finset.sum_const, Finset.card_univ, fintype_card_torusGrid,
      nsmul_eq_mul]; norm_num
  have hν_sum : ∑ x : TorusGrid 4, ν x = 2 := by
    simp only [ν, Finset.sum_const, Finset.card_univ, fintype_card_torusGrid,
      nsmul_eq_mul]; norm_num
  have hne : gridMeasure μ Set.univ ≠ gridMeasure ν Set.univ := by
    rw [gridMeasure_univ_of_nonneg hμ_nn, gridMeasure_univ_of_nonneg hν_nn, hμ_sum, hν_sum]
    intro heq
    have h12 : (1 : ℝ) = 2 := (ENNReal.ofReal_eq_ofReal_iff zero_le_one (by norm_num)).1 heq
    norm_num at h12
  exact ⟨hμ_nn, hμ_sum, hne,
    prop_kr_one (η := 2) (by decide) zero_lt_one (gridMeasure μ) (gridMeasure ν),
    thm_kr_between_measure_and_noisy_counterpart_p1 (η := 2) (by decide) zero_lt_one zero_le_one
      μ hid,
    thm_kr_between_measure_and_noisy_counterpart_p2 (η := 2) (by decide) zero_lt_one zero_le_one
      μ hid⟩

end LowerBoundAndWitness

end Papers.arxiv_2510_01015
