module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew J. Penn, Neil Scheidwasser, Mark P.
   Khurana, Christl A. Donnelly, David A. Duchêne, Samir Bhatt, "Generalised Bayesian
   distance-based phylogenetics for the genomics era", arXiv:2502.04067 (v1),
   https://arxiv.org/abs/2502.04067. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04067.BMEApproximation
public import Papers.arxiv_2502_04067.FelsensteinComparison

/-!
# Formal Disproofs for Main-Text BME Linearization Discrepancies

Formal verification of two local algebraic discrepancies in Section 2.3.6 of
`arXiv:2502.04067v1` (`main.tex:296` and `main.tex:339`):

1. **`eq_bmeapprox1_mainText_disproof`**: `main.tex:296` (`eq:bmeapprox1`) writes
   `(θ d_{ij} / 2 - κ)` instead of `(θ d_{ij} / 2 - κ / 2)` in the half-pairwise linear BME
   approximation. Omitting `/ 2` on `κ` leaves a non-vanishing `O(1)` relative offset, so the
   literal `main.tex:296` formula does not have `O(1 / log(K / θ))` percentage error as
   `K / θ → 0⁺`.
2. **`b_mainText_eq_339_stray_dist_factor`**: `main.tex:339` writes
   `b = (d_{ij} θ) ∫_0^∞ θ S(s) e^{-θ s} ds`, whereas the constant linear slope `b` in
   `main.tex:305` is `θ ∫_0^∞ θ S(s) e^{-θ s} ds = E[S(T)] / E[T]` and the right-hand side of
   `main.tex:339` is the linear term `b d_{ij}`.
-/

public section

namespace Papers.arxiv_2502_04067

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Interval

section MainTextBMEDiscrepancies

variable {α : Type*} [Fintype α]

/-- **Disproof of the literal `main.tex:296` (`eq:bmeapprox1`) coefficient `(θ d_{ij}/2 - κ)`**:
omitting the factor of `1/2` on `κ` leaves a non-vanishing relative offset `(κ / 2) * I_θ`, so
for every positive-rate reversible substitution CTMC and every `0 < κ`, `2 * κ ≤ k₂`, the literal
`main.tex:296` right-hand side does not achieve `O(1 / log(K_x / θ_x))` percentage error as
`K_x / θ_x → 0⁺`. -/
theorem eq_bmeapprox1_mainText_disproof [Nontrivial α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {ι : Type*} {l : Filter ι} [l.NeBot] {c θ : ι → ℝ}
    (hc : ∀ x, 0 < c x) (hθ : ∀ x, 0 < θ x)
    (hKθ : Tendsto (fun x ↦ (M.scale (c x) (hc x).le).substitutionRate / θ x) l (𝓝[>] 0))
    {κ k₂ : ℝ} (hκ : 0 < κ) (hk : 2 * κ ≤ k₂) :
    ¬ ((fun x ↦
        let Mx := M.scale (c x) (hc x).le
        let fLit :=
          (1 / 2 : ℝ) * branchingPairEntropicDist Mx.branchEntropy
              (TauCeti.Probability.nnrealExpMeasure (θ x)) (κ / θ x).toNNReal +
            (k₂ / 2 - κ) *
              ∫ s in Set.Ioi (0 : ℝ), θ x * Mx.branchEntropy s * Real.exp (-θ x * s)
        (fLit - (1 / 2 : ℝ) * branchingPairEntropicDist Mx.branchEntropy
            (TauCeti.Probability.nnrealExpMeasure (θ x)) (k₂ / θ x).toNNReal) / fLit) =O[l]
      (fun x ↦ 1 / Real.log ((M.scale (c x) (hc x).le).substitutionRate / θ x))) := by
  intro hLit
  let Mx : ι → ReversibleSubstitutionCTMC α := fun x ↦ M.scale (c x) (hc x).le
  let I : ι → ℝ := fun x ↦
    ∫ s in Set.Ioi (0 : ℝ), θ x * (Mx x).branchEntropy s * Real.exp (-θ x * s)
  let A : ι → ℝ := fun x ↦ (1 / 2 : ℝ) * bmePairLinearApprox (Mx x) (θ x) κ k₂
  let E : ι → ℝ := fun x ↦
    (1 / 2 : ℝ) * branchingPairEntropicDist (Mx x).branchEntropy
      (TauCeti.Probability.nnrealExpMeasure (θ x)) (k₂ / θ x).toNNReal
  let fLit : ι → ℝ := fun x ↦
    (1 / 2 : ℝ) * branchingPairEntropicDist (Mx x).branchEntropy
        (TauCeti.Probability.nnrealExpMeasure (θ x)) (κ / θ x).toNNReal +
      (k₂ / 2 - κ) * I x
  have hI_eq : ∀ x, I x = (1 / θ x) * ∫ s in Set.Ioi (0 : ℝ),
      (Mx x).branchEntropy s * θ x ^ 2 * Real.exp (-θ x * s) := fun x ↦ by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by field_simp [(hθ x).ne']
  have hI_pos : ∀ x, 0 < I x := fun x ↦ hI_eq x ▸ mul_pos (one_div_pos.mpr (hθ x))
    (setIntegral_Ioi_branchEntropy_mul_exp_pos (hM.scale (hc x)) (hθ x))
  have hA_eq : ∀ x, A x = fLit x + (κ / 2) * I x := fun x ↦ by
    simp only [A, fLit, bmePairLinearApprox_apply, hI_eq x]
    field_simp [(hθ x).ne']; ring
  have hfLit_pos : ∀ x, 0 < fLit x := fun x ↦ by
    have hhalf : (κ / θ x).toNNReal / 2 = ((κ / 2) / θ x).toNNReal := by
      ext
      simp only [NNReal.coe_div, NNReal.coe_ofNat,
        Real.coe_toNNReal _ (div_nonneg hκ.le (hθ x).le),
        Real.coe_toNNReal _ (div_nonneg (half_pos hκ).le (hθ x).le)]
      ring
    have hp := branchingSubtreeEntropicDist_exp_pos (hM.scale (hc x)) (hθ x)
      (div_pos (half_pos hκ) (hθ x))
    have hpair : 0 < branchingPairEntropicDist (Mx x).branchEntropy
        (TauCeti.Probability.nnrealExpMeasure (θ x)) (κ / θ x).toNNReal := by
      rw [branchingPairEntropicDist_apply, hhalf]; positivity
    exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hpair)
      (mul_nonneg (by linarith) (hI_pos x).le)
  have hA_pos : ∀ x, 0 < A x := fun x ↦ by
    nlinarith [hA_eq x, hfLit_pos x, hI_pos x, half_pos hκ]
  have hinvlog : Tendsto (fun x ↦ 1 / Real.log ((Mx x).substitutionRate / θ x)) l (𝓝 0) :=
    tendsto_const_nhds.div_atBot (Real.tendsto_log_nhdsGT_zero.comp hKθ)
  have hEA : Tendsto (fun x ↦ E x / A x) l (𝓝 1) := by
    have h1 := (bmePairApprox_half_percentage_error hM hc hθ hKθ hκ
      (by linarith : κ < k₂)).trans_tendsto hinvlog
    simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).congr'
      (Eventually.of_forall fun x ↦ by
        change 1 - (A x - E x) / A x = E x / A x
        field_simp [(hA_pos x).ne']; ring)
  have hEf : Tendsto (fun x ↦ E x / fLit x) l (𝓝 1) := by
    have h1 : Tendsto (fun x ↦ (fLit x - E x) / fLit x) l (𝓝 0) := hLit.trans_tendsto hinvlog
    simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).congr'
      (Eventually.of_forall fun x ↦ by field_simp [(hfLit_pos x).ne']; ring)
  have hAf : Tendsto (fun x ↦ A x / fLit x) l (𝓝 1) := by
    simpa only [div_one] using (hEf.div hEA one_ne_zero).congr' (by
      filter_upwards [hEA.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with x hx
      have hEne : E x ≠ 0 := fun hE0 ↦ by rw [hE0, zero_div] at hx; linarith
      change (E x / fLit x) / (E x / A x) = A x / fLit x
      field_simp [(hA_pos x).ne', hEne, (hfLit_pos x).ne'])
  have harg : Tendsto (fun x ↦ c x * (κ / 2) / θ x) l (𝓝[>] 0) := by
    have h0 : Tendsto (fun x ↦ ((Mx x).substitutionRate / θ x) *
        ((κ / 2) / M.substitutionRate)) l (𝓝 (0 * ((κ / 2) / M.substitutionRate))) :=
      (hKθ.mono_right nhdsWithin_le_nhds).mul_const _
    rw [zero_mul] at h0
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (h0.congr fun x ↦ by
        simp only [Mx, M.scale_substitutionRate]
        field_simp [hM.substitutionRate_pos.ne', (hθ x).ne'])
      (Eventually.of_forall fun x ↦ div_pos (mul_pos (hc x) (half_pos hκ)) (hθ x))
  obtain ⟨C₀, hC₀⟩ := (branchEntropy_scale_small_time hM (fun x ↦ (hc x).le) harg).bound
  have hden := tendsto_setIntegral_Ioi_theta_mul_branchEntropy_div_rate_div_theta_mul_log
    hM hc hθ hKθ
  let C : ℝ := 2 * κ + 4 + k₂ / 2
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  have hlower : ∀ᶠ x in l, 1 + κ / (2 * C) ≤ A x / fLit x := by
    have hlog_small : ∀ᶠ x in l,
        |Real.log (κ / 2)| + max C₀ 0 ≤ -Real.log ((Mx x).substitutionRate / θ x) :=
      (Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hKθ)).eventually
        (eventually_ge_atTop _)
    filter_upwards [hC₀, hden.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hKθ.eventually (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)),
      hKθ.eventually self_mem_nhdsWithin, hlog_small] with x hxC hden_x hx_half hx_pos hlog_x
    have hτ_pos : 0 < (κ / 2) / θ x := div_pos (half_pos hκ) (hθ x)
    have hu_pos : 0 < (Mx x).substitutionRate / θ x := hx_pos
    have hlu_pos : 0 < -Real.log ((Mx x).substitutionRate / θ x) :=
      neg_pos.mpr (Real.log_neg hu_pos (by linarith [hx_half.2]))
    have hI_lower : (1 / 2 : ℝ) * (((Mx x).substitutionRate / θ x) *
        (-Real.log ((Mx x).substitutionRate / θ x))) ≤ I x := by
      have hprod_pos : 0 < ((Mx x).substitutionRate / θ x) *
          (-Real.log ((Mx x).substitutionRate / θ x)) := mul_pos hu_pos hlu_pos
      exact ((lt_div_iff₀ hprod_pos).mp hden_x).le
    have hT1_le : Real.exp (-θ x * ((κ / 2) / θ x)) * (Mx x).branchEntropy ((κ / 2) / θ x) ≤
        2 * κ * I x := by
      have harg_eq : (Mx x).substitutionRate * ((κ / 2) / θ x) =
          (κ / 2) * ((Mx x).substitutionRate / θ x) := by ring
      have harg_pos : 0 < (Mx x).substitutionRate * ((κ / 2) / θ x) :=
        mul_pos (hM.scale (hc x)).substitutionRate_pos hτ_pos
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos harg_pos] at hxC
      have hS_le : (Mx x).branchEntropy ((κ / 2) / θ x) ≤
          -((Mx x).substitutionRate * ((κ / 2) / θ x) *
            Real.log ((Mx x).substitutionRate * ((κ / 2) / θ x))) +
            C₀ * ((Mx x).substitutionRate * ((κ / 2) / θ x)) := by
        linarith [(abs_le.mp hxC).2]
      have hS_bound : (Mx x).branchEntropy ((κ / 2) / θ x) ≤
          κ * (((Mx x).substitutionRate / θ x) * (-Real.log ((Mx x).substitutionRate / θ x))) := by
        rw [harg_eq, Real.log_mul (half_pos hκ).ne' hu_pos.ne'] at hS_le
        have habs_log : -Real.log (κ / 2) ≤ |Real.log (κ / 2)| := neg_le_abs _
        have hC0_le : C₀ ≤ max C₀ 0 := le_max_left _ _
        have hcoeff : -Real.log (κ / 2) - Real.log ((Mx x).substitutionRate / θ x) + C₀ ≤
            2 * (-Real.log ((Mx x).substitutionRate / θ x)) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hcoeff (mul_pos (half_pos hκ) hu_pos).le
        linarith
      have hexp_le : Real.exp (-θ x * ((κ / 2) / θ x)) ≤ 1 := by
        rw [neg_mul, mul_div_cancel₀ _ (hθ x).ne', ← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith)
      calc Real.exp (-θ x * ((κ / 2) / θ x)) * (Mx x).branchEntropy ((κ / 2) / θ x)
          ≤ 1 * (Mx x).branchEntropy ((κ / 2) / θ x) :=
            mul_le_mul_of_nonneg_right hexp_le ((Mx x).branchEntropy_nonneg hτ_pos.le)
        _ ≤ 2 * κ * I x := by nlinarith [hS_bound, hI_lower, hκ]
    have hint_I : IntegrableOn
        (fun s ↦ θ x * (Mx x).branchEntropy s * Real.exp (-θ x * s)) (Set.Ioi 0) :=
      ((integrableOn_Ioi_branchEntropy_mul_exp (Mx x) (hθ x)).const_mul (1 / θ x)).congr
        ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun s _ ↦ by field_simp [(hθ x).ne']))
    have hsub_le : ∀ t : ℝ, 0 ≤ t →
        (∫ s in (0 : ℝ)..t, (Mx x).branchEntropy s * θ x * Real.exp (-θ x * s)) ≤ I x := by
      intro t ht
      rw [intervalIntegral.integral_of_le ht]
      calc ∫ s in Set.Ioc (0 : ℝ) t, (Mx x).branchEntropy s * θ x * Real.exp (-θ x * s)
          = ∫ s in Set.Ioc (0 : ℝ) t, θ x * (Mx x).branchEntropy s * Real.exp (-θ x * s) :=
            setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
        _ ≤ I x := setIntegral_mono_set hint_I ((ae_restrict_iff' measurableSet_Ioi).mpr
            (.of_forall fun s hs ↦ mul_nonneg (mul_nonneg (hθ x).le
              ((Mx x).branchEntropy_nonneg hs.out.le)) (Real.exp_pos _).le))
            (Eventually.of_forall fun _ hs ↦ hs.1)
    have hT3_le : (∫ t in (0 : ℝ)..(κ / 2) / θ x,
        θ x * ∫ s in (0 : ℝ)..t, (Mx x).branchEntropy s * θ x * Real.exp (-θ x * s)) ≤
        (κ / 2) * I x := by
      have hci : Continuous fun t : ℝ ↦
          θ x * ∫ s in (0 : ℝ)..t, (Mx x).branchEntropy s * θ x * Real.exp (-θ x * s) :=
        continuous_const.mul (intervalIntegral.continuous_primitive (fun a b ↦
          (((continuous_branchEntropy (Mx x)).mul continuous_const).mul
            ((continuous_const.mul continuous_id).rexp)).intervalIntegrable a b) 0)
      calc _ ≤ ∫ _ in (0 : ℝ)..(κ / 2) / θ x, θ x * I x :=
            intervalIntegral.integral_mono_on hτ_pos.le (hci.intervalIntegrable _ _)
              intervalIntegrable_const fun t ht ↦
                mul_le_mul_of_nonneg_left (hsub_le t ht.1) (hθ x).le
        _ = (κ / 2) * I x := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [(hθ x).ne']
    have hA_le : A x ≤ C * I x := by
      have hA_sub : A x = branchingSubtreeEntropicDist (Mx x).branchEntropy
            (TauCeti.Probability.nnrealExpMeasure (θ x)) ((κ / 2) / θ x).toNNReal +
          ((k₂ - κ) / 2) * I x := by
        simp only [A, bmePairLinearApprox_eq_two_mul_subtree _ (hθ x) hκ.le,
          bmeSubtreeLinearApprox_apply, hI_eq x]
        field_simp [(hθ x).ne']
      rw [hA_sub, branchingSubtreeEntropicDist_exp_of_continuous (continuous_branchEntropy (Mx x))
        (hθ x) hτ_pos.le]
      dsimp only [C]
      nlinarith [hT1_le, hsub_le ((κ / 2) / θ x) hτ_pos.le, hT3_le, hI_pos x]
    have hdiv_ge : κ / (2 * C) ≤ ((κ / 2) * I x) / fLit x := by
      have hf_le : fLit x ≤ C * I x := by nlinarith [hA_eq x, hA_le, hI_pos x, hκ]
      rw [div_le_div_iff₀ (mul_pos zero_lt_two hC_pos) (hfLit_pos x)]
      nlinarith [hf_le, hκ]
    rw [hA_eq x, add_div, div_self (hfLit_pos x).ne']
    linarith
  have hle : 1 + κ / (2 * C) ≤ 1 := ge_of_tendsto hAf hlower
  linarith [div_pos hκ (mul_pos zero_lt_two hC_pos)]

/-- **Concrete 4-state Jukes–Cantor witness for `eq_bmeapprox1_mainText_disproof`**: at `κ = 1`,
`k₂ = 3` as `θ → ∞`, the literal `main.tex:296` right-hand side fails to have
`O(1 / log(K / θ))` percentage error. -/
theorem eq_bmeapprox1_mainText_disproof_jukesCantor :
    let M := jukesCantorModel (Fin 4) (1 : ℝ) zero_le_one
    ¬ ((fun θ : {θ : ℝ // 0 < θ} ↦
        let fLit :=
          (1 / 2 : ℝ) * branchingPairEntropicDist M.branchEntropy
              (TauCeti.Probability.nnrealExpMeasure θ.1) (1 / θ.1).toNNReal +
            ((3 : ℝ) / 2 - 1) *
              ∫ s in Set.Ioi (0 : ℝ), θ.1 * M.branchEntropy s * Real.exp (-θ.1 * s)
        (fLit - (1 / 2 : ℝ) * branchingPairEntropicDist M.branchEntropy
            (TauCeti.Probability.nnrealExpMeasure θ.1) (3 / θ.1).toNNReal) / fLit)
        =O[Filter.comap Subtype.val atTop]
      (fun θ : {θ : ℝ // 0 < θ} ↦ 1 / Real.log (M.substitutionRate / θ.1))) := by
  intro M
  have hM : M.HasPositiveRates := jukesCantorModel_hasPositiveRates (Fin 4) zero_lt_one
  have hscale : M.scale 1 zero_le_one = M := by ext <;> simp
  have hKθ : Tendsto (fun θ : {θ : ℝ // 0 < θ} ↦
      (M.scale 1 zero_le_one).substitutionRate / θ.1)
      (Filter.comap Subtype.val atTop) (𝓝[>] 0) := by
    rw [hscale]
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((tendsto_const_nhds (x := M.substitutionRate)).div_atTop tendsto_id).comp
        Filter.tendsto_comap)
      (Eventually.of_forall fun θ ↦ div_pos hM.substitutionRate_pos θ.2)
  have hne : (Filter.comap (Subtype.val : {θ : ℝ // 0 < θ} → ℝ) atTop).NeBot := by
    rw [Filter.comap_neBot_iff]
    intro s hs
    obtain ⟨a, ha⟩ := Filter.mem_atTop_sets.mp hs
    exact ⟨⟨max a 1, by positivity⟩, ha _ (le_max_left _ _)⟩
  simpa only [hscale] using
    eq_bmeapprox1_mainText_disproof hM (l := Filter.comap Subtype.val atTop)
      (c := fun _ ↦ 1) (θ := fun θ ↦ θ.1) (fun _ ↦ zero_lt_one) (fun θ ↦ θ.2) hKθ
      (κ := 1) (k₂ := 3) zero_lt_one (by norm_num)

/-- **Stray `d_{ij}` discrepancy in `main.tex:339`**: the linear slope `b` of `main.tex:305`
satisfies `b * d = (d * θ) * ∫_{(0, ∞)} θ S(s) e^{-θ s} ds` (the linear term `b d_{ij}`), so
whenever `d ≠ 1` and `M` has positive rates on a nontrivial alphabet, the literal equality
`b = (d * θ) * ∫_{(0, ∞)} θ S(s) e^{-θ s} ds` printed at `main.tex:339` does not hold. -/
theorem b_mainText_eq_339_stray_dist_factor [Nontrivial α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {θ d : ℝ} (hθ : 0 < θ) (hd : d ≠ 1) :
    let b := (∫ s, M.branchEntropy s ∂ProbabilityTheory.expMeasure θ) /
      (∫ s, s ∂ProbabilityTheory.expMeasure θ)
    let rhs := (d * θ) * ∫ s in Set.Ioi (0 : ℝ), θ * M.branchEntropy s * Real.exp (-θ * s)
    b * d = rhs ∧ b ≠ rhs := by
  intro b rhs
  have hb : b = ∫ s in Set.Ioi (0 : ℝ), M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s) :=
    integral_branchEntropy_div_integral_id_expMeasure M hθ
  have hI : ∫ s in Set.Ioi (0 : ℝ), M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s) =
      θ * ∫ s in Set.Ioi (0 : ℝ), θ * M.branchEntropy s * Real.exp (-θ * s) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
  have hbd : b * d = rhs := by
    dsimp only [rhs]; rw [hb, hI]; ring
  refine ⟨hbd, ?_⟩
  have hb_pos : 0 < b := hb ▸ setIntegral_Ioi_branchEntropy_mul_exp_pos hM hθ
  intro hEq
  exact hd (mul_left_cancel₀ hb_pos.ne' (by linarith))

end MainTextBMEDiscrepancies

end Papers.arxiv_2502_04067
