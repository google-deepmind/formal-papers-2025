module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Weihs, Jingmin Sun, Zecheng Zhang,
   Hayden Schaeffer, "A Deep Learning Framework for Multi-Operator Learning: Architectures and
   Approximation Theory", arXiv:2510.25379 (v1), https://arxiv.org/abs/2510.25379. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25379.ContinuousUAP
public import Papers.arxiv_2510_25379.MeasurableUAP

import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Joint UAP and Orthonormal-Reformulation Non-Vacuity Witness for `arXiv:2510.25379v1`

Constructs an explicit non-singleton 2D compact function space `K ⊆ C([-1,1]^2, ℝ)`, two-point
probability measure `μK`, non-constant continuous bilinear operator `G`, and strictly linearly
independent `MONet` jointly satisfying all hypotheses and conclusions of Lemma 2.5,
Theorems 2.3–2.4, Theorem 3.4, Corollary 4.1, Lemma 4.2, and Theorem 3.5.
-/

public section

namespace Papers.arxiv_2510_25379

open MeasureTheory NeuralNetwork PaperLib Set
open scoped ENNReal Topology

private lemma lebesgueOn_cube2_rect_pos {a₀ b₀ : ℝ} (ha : -1 ≤ a₀) (hab : a₀ < b₀) (hb : b₀ ≤ 1) :
    0 < lebesgueOn (hypercube 2 1) {x : hypercube 2 1 | a₀ ≤ x.1 0 ∧ x.1 0 ≤ b₀} := by
  let S : Set (hypercube 2 1) := {x | a₀ ≤ x.1 0 ∧ x.1 0 ≤ b₀}
  let B : Set (Fin 2 → ℝ) :=
    Set.pi Set.univ fun i : Fin 2 ↦ if i = 0 then Set.Icc a₀ b₀ else Set.Icc (-1) 1
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have hS_meas : MeasurableSet S :=
    ((isClosed_le continuous_const ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp
      continuous_subtype_val)).inter
      (isClosed_le ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_subtype_val)
        continuous_const)).measurableSet
  have hS_img : Subtype.val '' S = e ⁻¹' B := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩ i _; fin_cases i
      · exact ⟨hx.1, hx.2⟩
      · exact mem_hypercube_iff.mp x.2 1
    · intro hy
      have hy0 : y 0 ∈ Set.Icc a₀ b₀ := hy 0 (Set.mem_univ 0)
      have hy1 : y 1 ∈ Set.Icc (-1) 1 := hy 1 (Set.mem_univ 1)
      have hy_cube : y ∈ hypercube 2 1 := mem_hypercube_iff.mpr fun i ↦ by
        fin_cases i
        · exact Set.Icc_subset_Icc ha hb hy0
        · exact hy1
      exact ⟨⟨y, hy_cube⟩, hy0, rfl⟩
  have hB_meas : MeasurableSet B :=
    MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc
  have hpres : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  rw [lebesgueOn_def, Measure.comap_apply Subtype.val Subtype.val_injective
    (fun s hs ↦ (isCompact_hypercube 2 1).isClosed.measurableSet.subtype_image hs)
    volume hS_meas,
    hS_img, hpres.measure_preimage hB_meas.nullMeasurableSet]
  dsimp only [B]; rw [volume_pi_pi, Fin.prod_univ_two]
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    Real.volume_Icc, Real.volume_Icc, show (1 : ℝ) - -1 = 2 by ring]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    (ENNReal.ofReal_pos.mpr two_pos).ne'

/-- Joint non-vacuity witness for Lemma 2.5, Theorems 2.3–2.4, Theorem 3.4, Corollary 4.1,
Lemma 4.2 (both linear-independent and reduced-rank forms), and Theorem 3.5 (`MONet`,
`ScalarClippedMONet`, and `ShallowMNO`) on a shared 2D compact function space `K`, two-point
probability measure `μK`, non-constant continuous bilinear operator `G`, and strictly linearly
independent `MONet`. -/
theorem nonvacuity_continuous_measurable_uap_and_lemma42 :
    let σ : ℝ → ℝ := Real.relu
    let Ω₂ : Set (EuclideanSpace ℝ (Fin 2)) := hypercube 2 1
    let aff : EuclideanSpace ℝ (Fin 2) → C(Ω₂, ℝ) := fun t ↦
      ⟨fun x ↦ (1 / 2 : ℝ) * (t 0 + t 1 * x.1 0), (continuous_const.add (continuous_const.mul
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_subtype_val))).const_mul _⟩
    let K : Set C(Ω₂, ℝ) := aff '' Ω₂
    let w₀ : C(Ω₂, ℝ) := aff (WithLp.toLp 2 ![1, 0])
    let w₁ : C(Ω₂, ℝ) := aff (WithLp.toLp 2 ![-1, 0])
    let hw₀ : w₀ ∈ K := ⟨WithLp.toLp 2 ![1, 0],
      mem_hypercube_iff.mpr fun i ↦ by fin_cases i <;> norm_num, rfl⟩
    let hw₁ : w₁ ∈ K := ⟨WithLp.toLp 2 ![-1, 0],
      mem_hypercube_iff.mpr fun i ↦ by fin_cases i <;> norm_num, rfl⟩
    let μK : Measure K :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac ⟨w₀, hw₀⟩ + (1 / 2 : ℝ≥0∞) • Measure.dirac ⟨w₁, hw₁⟩
    let G : C(K, C(K, C(Ω₂, ℝ))) := ContinuousMap.curry (ContinuousMap.curry
      ⟨fun q : (K × K) × Ω₂ ↦ q.1.1.1 q.2 * q.1.2.1 q.2 + (q.2.1 0 - q.2.1 1), by
        have : CompactSpace Ω₂ := isCompact_iff_compactSpace.mp (isCompact_hypercube 2 1)
        exact (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).eval
          continuous_snd).mul ((continuous_subtype_val.comp
            (continuous_snd.comp continuous_fst)).eval continuous_snd)).add
          (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp
            (continuous_subtype_val.comp continuous_snd)).sub
            ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp
              (continuous_subtype_val.comp continuous_snd)))⟩)
    let G_vect : C(Ω₂, C(K, C(Ω₂, ℝ))) := ContinuousMap.curry (ContinuousMap.curry
      ⟨fun q : (Ω₂ × K) × Ω₂ ↦ (aff q.1.1.1) q.2 * q.1.2.1 q.2 + (q.2.1 0 - q.2.1 1), by
        have : CompactSpace Ω₂ := isCompact_iff_compactSpace.mp (isCompact_hypercube 2 1)
        exact (((continuous_const.mul ((((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).add
          (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp
            (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
            ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp
              (continuous_subtype_val.comp continuous_snd))))))).mul
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).eval
            continuous_snd)).add
          (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp
            (continuous_subtype_val.comp continuous_snd)).sub
            ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp
              (continuous_subtype_val.comp continuous_snd)))⟩)
    let x₀ : Ω₂ := ⟨0, mem_hypercube_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
    let net : MONet Ω₂ Ω₂ 2 :=
      { M := 1, N := 2, P := 1, m := 1, p := 1, c := fun _ _ _ ↦ 1, ζ := 0
        ξ := fun k _ _ ↦ if k = 0 then 1 else -1, φ := fun _ _ _ _ ↦ 1, ρ := 0, θ := 0
        ω := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0]]
        sensorU := fun _ ↦ x₀, sensorW := fun _ ↦ x₀ }
    Real.IsTauberWiener σ ∧ IsContOrBoundedActivation σ ∧
    IsCompact Ω₂ ∧ IsCompact K ∧ IsProbabilityMeasure μK ∧ w₀ ≠ w₁ ∧
    G ⟨w₀, hw₀⟩ ⟨w₀, hw₀⟩ x₀ ≠ G ⟨w₁, hw₁⟩ ⟨w₀, hw₀⟩ x₀ ∧
    IsMeasurableL2OperatorFamily μK μK (lebesgueOn Ω₂) G ∧
    LinearIndependent ℝ (net.trunkLp (IsContOrBoundedActivation.of_continuous Real.continuous_relu)
      (isCompact_hypercube 2 1)) ∧
    (∃ (_ : IsFiniteMeasure μK), LinearIndependent ℝ (net.flatBranchLp
      (IsContOrBoundedActivation.of_continuous Real.continuous_relu)
      ((isCompact_hypercube 2 1).image (ContinuousMap.continuous_of_continuous_uncurry _
        ((continuous_const.mul (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_fst).add
          (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp continuous_fst).mul
            ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp
              (continuous_subtype_val.comp continuous_snd)))))))) μK)) ∧
    (∃ netC : ChenChenNet Ω₂ 2, 0 < netC.nWidth ∧ 0 < netC.pTrunk ∧
      BddAbove (Set.range fun ux : K × Ω₂ ↦
        |G ⟨w₀, hw₀⟩ ux.1 ux.2 - netC.eval σ ux.1.1 ux.2.1|) ∧
      sSup (Set.range fun ux : K × Ω₂ ↦
        |G ⟨w₀, hw₀⟩ ux.1 ux.2 - netC.eval σ ux.1.1 ux.2.1|) < 1 / 4) ∧
    (∃ netM : MONet Ω₂ Ω₂ 2, 0 < netM.M ∧ 0 < netM.N ∧ 0 < netM.P ∧
      BddAbove (Set.range fun q : K × K × Ω₂ ↦
        |G q.1 q.2.1 q.2.2 - netM.eval σ q.1.1 q.2.1.1 q.2.2.1|) ∧
      sSup (Set.range fun q : K × K × Ω₂ ↦
        |G q.1 q.2.1 q.2.2 - netM.eval σ q.1.1 q.2.1.1 q.2.2.1|) < 1 / 4) ∧
    (∃ netS : ShallowMNO Ω₂ Ω₂ 2, 0 < netS.P ∧ (∀ p, 0 < netS.H p) ∧
      (∀ p, netS.γNet p = NeuralNetwork.ANN.idRelu₁) ∧
      BddAbove (Set.range fun q : K × K × Ω₂ ↦
        |G q.1 q.2.1 q.2.2 - netS.eval σ q.1.1 q.2.1.1 q.2.2.1|) ∧
      sSup (Set.range fun q : K × K × Ω₂ ↦
        |G q.1 q.2.1 q.2.2 - netS.eval σ q.1.1 q.2.1.1 q.2.2.1|) < 1 / 4) ∧
    (∃ netV : MONetVect Ω₂ 2 2, 0 < netV.M ∧ 0 < netV.N ∧ 0 < netV.P ∧
      BddAbove (Set.range fun q : Ω₂ × K × Ω₂ ↦
        |G_vect q.1 q.2.1 q.2.2 - netV.eval σ q.1.1 q.2.1.1 q.2.2.1|) ∧
      sSup (Set.range fun q : Ω₂ × K × Ω₂ ↦
        |G_vect q.1 q.2.1 q.2.2 - netV.eval σ q.1.1 q.2.1.1 q.2.2.1|) < 1 / 4) ∧
    (∃ netSC : ScalarClippedMONet Ω₂ Ω₂ 2, 0 < netSC.base.M ∧ 0 < netSC.base.N ∧
      0 < netSC.base.P ∧
      MemLp (fun p : K × K × Ω₂ ↦ G p.1 p.2.1 p.2.2 - netSC.eval σ p.1.1 p.2.1.1 p.2.2.1)
        2 (μK.prod (μK.prod (lebesgueOn Ω₂))) ∧
      (eLpNorm (fun p : K × K × Ω₂ ↦ G p.1 p.2.1 p.2.2 - netSC.eval σ p.1.1 p.2.1.1 p.2.2.1)
        2 (μK.prod (μK.prod (lebesgueOn Ω₂)))).toReal < 1 / 4) := by
  intro σ Ω₂ aff K w₀ w₁ hw₀ hw₁ μK G G_vect x₀ net
  have hσ_tw : Real.IsTauberWiener σ := Real.isTauberWiener_relu
  have hσ_act : IsContOrBoundedActivation σ := .of_continuous Real.continuous_relu
  have hΩ₂ : IsCompact Ω₂ := isCompact_hypercube 2 1
  have haff_cont : Continuous aff := ContinuousMap.continuous_of_continuous_uncurry _
    ((continuous_const.mul (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_fst).add
      (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp continuous_fst).mul
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp
          (continuous_subtype_val.comp continuous_snd))))))
  have hK : IsCompact K := hΩ₂.image haff_cont
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : CompactSpace Ω₂ := isCompact_iff_compactSpace.mp hΩ₂
  have hμK : IsProbabilityMeasure μK := ⟨by simp only [μK, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]; exact ENNReal.add_halves 1⟩
  have hw01 : w₀ ≠ w₁ := fun h ↦ by
    have hv := congrArg (fun f : C(Ω₂, ℝ) ↦ f x₀) h
    simp [w₀, w₁, aff, x₀] at hv; norm_num at hv
  have hG_nontriv : G ⟨w₀, hw₀⟩ ⟨w₀, hw₀⟩ x₀ ≠ G ⟨w₁, hw₁⟩ ⟨w₀, hw₀⟩ x₀ := by
    simp [G, w₀, w₁, aff, x₀]; norm_num
  have hG_l2 : IsMeasurableL2OperatorFamily μK μK (lebesgueOn Ω₂) G := by
    rw [isMeasurableL2OperatorFamily_iff]
    refine ⟨inferInstance, inferInstance, inferInstance, G.continuous.measurable, ?_⟩
    have : IsFiniteMeasure (lebesgueOn Ω₂) := isFiniteMeasure_lebesgueOn hΩ₂
    let f : K × K × Ω₂ → ℝ := fun p ↦ G p.1 p.2.1 p.2.2
    have hf_cont : Continuous f := ((G.continuous.comp continuous_fst).eval
      (continuous_fst.comp continuous_snd)).eval (continuous_snd.comp continuous_snd)
    obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image (continuous_abs.comp hf_cont).continuousOn
    exact MemLp.of_bound hf_cont.measurable.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p ↦ by
        simpa [Real.norm_eq_abs, f] using hB ⟨p, Set.mem_univ p, rfl⟩)
  have hτ_li : LinearIndependent ℝ (net.trunkLp hσ_act hΩ₂) := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have hae : (fun x : Ω₂ ↦ a 0 * net.trunkEval σ 0 x.1 + a 1 * net.trunkEval σ 1 x.1) =ᵐ[
        lebesgueOn Ω₂] 0 := by
      have hsum : (∑ k : Fin 2, a k • net.trunkLp hσ_act hΩ₂ k) = 0 := ha
      have hcoe := Lp.coeFn_fun_finsetSum Finset.univ
        (fun k : Fin 2 ↦ a k • net.trunkLp hσ_act hΩ₂ k)
      have hsm : ∀ k : Fin 2, ⇑(a k • net.trunkLp hσ_act hΩ₂ k) =ᵐ[lebesgueOn Ω₂]
          fun x : Ω₂ ↦ a k * net.trunkEval σ k x.1 := fun k ↦ by
        filter_upwards [Lp.coeFn_smul (a k) (net.trunkLp hσ_act hΩ₂ k),
          net.coeFn_trunkLp hσ_act hΩ₂ k] with x hx1 hx2
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
      filter_upwards [hcoe, hsm 0, hsm 1,
        Lp.coeFn_zero (E := ℝ) (p := 2) (μ := lebesgueOn Ω₂)] with x hx h0 h1 hz
      have hpt : (∑ k : Fin 2, a k • net.trunkLp hσ_act hΩ₂ k) x =
          (0 : Lp ℝ 2 (lebesgueOn Ω₂)) x := by rw [hsum]
      rw [hx, hz, Pi.zero_apply, Fin.sum_univ_two] at hpt; simpa [h0, h1] using hpt
    have hpt_pos : ∀ {S : Set Ω₂}, MeasurableSet S → 0 < lebesgueOn Ω₂ S →
        ∃ x ∈ S, a 0 * net.trunkEval σ 0 x.1 + a 1 * net.trunkEval σ 1 x.1 = 0 := fun hSm hSp ↦ by
      by_contra hnone; push Not at hnone
      exact not_lt_of_ge (le_trans (measure_mono fun x hx ↦ hnone x hx) (ae_iff.mp hae).le) hSp
    have h0_val : a 0 = 0 := by
      let S₀ : Set Ω₂ := {x : Ω₂ | (1 / 4 : ℝ) ≤ x.1 0 ∧ x.1 0 ≤ 3 / 4}
      have hS₀_pos := lebesgueOn_cube2_rect_pos (by norm_num)
        (by norm_num : (1 / 4 : ℝ) < 3 / 4) (by norm_num)
      have hS₀_meas : MeasurableSet S₀ :=
        ((isClosed_le continuous_const ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp
          continuous_subtype_val)).inter
          (isClosed_le ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_subtype_val)
            continuous_const)).measurableSet
      obtain ⟨x, hx, hfx⟩ := hpt_pos hS₀_meas hS₀_pos
      have hx0 : 0 < x.1 0 := by linarith [hx.1]
      have htr0 : net.trunkEval σ 0 x.1 = x.1 0 := by
        simp [net, σ, MONet.trunkEval_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two, Real.relu_def, hx0.le]
      have htr1 : net.trunkEval σ 1 x.1 = 0 := by
        simp [net, σ, MONet.trunkEval_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two, Real.relu_def]; linarith
      rw [htr0, htr1, mul_zero, add_zero, mul_eq_zero] at hfx
      exact hfx.resolve_right hx0.ne'
    have h1_val : a 1 = 0 := by
      let S₁ : Set Ω₂ := {x : Ω₂ | (-3 / 4 : ℝ) ≤ x.1 0 ∧ x.1 0 ≤ -1 / 4}
      have hS₁_pos := lebesgueOn_cube2_rect_pos (by norm_num)
        (by norm_num : (-3 / 4 : ℝ) < -1 / 4) (by norm_num)
      have hS₁_meas : MeasurableSet S₁ :=
        ((isClosed_le continuous_const ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp
          continuous_subtype_val)).inter
          (isClosed_le ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_subtype_val)
            continuous_const)).measurableSet
      obtain ⟨x, hx, hfx⟩ := hpt_pos hS₁_meas hS₁_pos
      have hx0 : x.1 0 < 0 := by linarith [hx.2]
      have htr0 : net.trunkEval σ 0 x.1 = 0 := by
        simp [net, σ, MONet.trunkEval_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two, Real.relu_def]; linarith
      have htr1 : net.trunkEval σ 1 x.1 = -(x.1 0) := by
        simp [net, σ, MONet.trunkEval_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two, Real.relu_def]; linarith
      rw [h0_val, zero_mul, zero_add, htr1, mul_eq_zero] at hfx
      exact hfx.resolve_right (by linarith)
    intro k; fin_cases k <;> assumption
  have hb_li : LinearIndependent ℝ (net.flatBranchLp hσ_act hK μK) := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have hae : (fun u : K ↦ a 0 * net.branchEval σ 0 0 u.1 + a 1 * net.branchEval σ 1 0 u.1)
        =ᵐ[μK] 0 := by
      have hsum : (∑ ℓ : Fin (net.N * net.M), a ℓ • net.flatBranchLp hσ_act hK μK ℓ) = 0 := ha
      have hcoe := Lp.coeFn_fun_finsetSum Finset.univ
        (fun ℓ : Fin (2 * 1) ↦ a ℓ • net.flatBranchLp hσ_act hK μK ℓ)
      have hsm : ∀ ℓ : Fin 2, ⇑(a ℓ • net.flatBranchLp hσ_act hK μK ℓ) =ᵐ[μK]
          fun u : K ↦ a ℓ * net.branchEval σ ℓ 0 u.1 := fun ℓ ↦ by
        filter_upwards [Lp.coeFn_smul (a ℓ) (net.flatBranchLp hσ_act hK μK ℓ),
          net.coeFn_flatBranchLp hσ_act hK μK ℓ] with u hu1 hu2
        rw [hu1, Pi.smul_apply, smul_eq_mul, hu2]
        have hfl : ∀ j : Fin (net.N * net.M), finProdFinEquiv.symm j =
            (⟨j.1, by simp only [net]; omega⟩, 0) := fun j ↦ by
          rw [finProdFinEquiv.symm_apply_eq]; ext; simp [finProdFinEquiv, net]
        rw [hfl]
      filter_upwards [hcoe, hsm 0, hsm 1,
        Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μK)] with u hu h0 h1 hz
      have hpt : (∑ ℓ : Fin (2 * 1), a ℓ • net.flatBranchLp hσ_act hK μK ℓ) u =
          (0 : Lp ℝ 2 μK) u := by rw [hsum]
      rw [hu, hz, Pi.zero_apply, Fin.sum_univ_two] at hpt; simpa [h0, h1] using hpt
    have hpt_at : ∀ z : K, 0 < μK {z} →
        a 0 * net.branchEval σ 0 0 z.1 + a 1 * net.branchEval σ 1 0 z.1 = 0 := fun z hz ↦ by
      by_contra hne
      have hle : μK {z} ≤ μK {u : K |
          a 0 * net.branchEval σ 0 0 u.1 + a 1 * net.branchEval σ 1 0 u.1 ≠ 0} :=
        measure_mono fun u hu ↦ by simp only [Set.mem_singleton_iff] at hu; subst hu; exact hne
      exact not_lt_of_ge (le_trans hle (ae_iff.mp hae).le) hz
    have hμ0 : 0 < μK {⟨w₀, hw₀⟩} :=
      lt_of_lt_of_le (by simp)
        (le_add_right le_rfl)
    have hμ1 : 0 < μK {⟨w₁, hw₁⟩} :=
      lt_of_lt_of_le (by simp)
        (le_add_left le_rfl)
    have h0_val : a 0 = 0 := by
      have h := hpt_at ⟨w₀, hw₀⟩ hμ0
      have hb0 : net.branchEval σ 0 0 w₀ = 1 / 2 := by
        simp [net, σ, MONet.branchEval_apply, w₀, aff, x₀, Real.relu_def]
      have hb1 : net.branchEval σ 1 0 w₀ = 0 := by
        simp [net, σ, MONet.branchEval_apply, w₀, aff, x₀, Real.relu_def]
      rw [hb0, hb1, mul_zero, add_zero, mul_eq_zero] at h
      exact h.resolve_right (by norm_num)
    have h1_val : a 1 = 0 := by
      have h := hpt_at ⟨w₁, hw₁⟩ hμ1
      have hb0 : net.branchEval σ 0 0 w₁ = 0 := by
        simp [net, σ, MONet.branchEval_apply, w₁, aff, x₀, Real.relu_def]
      have hb1 : net.branchEval σ 1 0 w₁ = 1 / 2 := by
        simp [net, σ, MONet.branchEval_apply, w₁, aff, x₀, Real.relu_def]
      rw [h0_val, zero_mul, zero_add, hb1, mul_eq_zero] at h
      exact h.resolve_right (by norm_num)
    intro ℓ; fin_cases ℓ <;> assumption
  obtain ⟨netC, hCw, hCt, _, hCbdd, hCs⟩ := exists_chenChenNet_approx hσ_tw hK hΩ₂
    (G ⟨w₀, hw₀⟩).continuous (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨netM, hMM, hMN, hMP, _, hMbdd, hMs⟩ := exists_monet_uniform_approx hσ_tw hΩ₂ hK hΩ₂ hK hΩ₂
    G.continuous (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨netS, hSP, hSH, hSγ, _, hSbdd, hSs⟩ := exists_shallowMNO_uniform_approx hσ_tw hΩ₂ hK hΩ₂
    hK hΩ₂ G.continuous (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨netV, hVM, hVN, hVP, _, hVbdd, hVs⟩ :=
    exists_monetVect_uniform_approx hσ_tw hΩ₂ hΩ₂ hK hΩ₂
    G_vect.continuous (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨netSC, hSCM, hSCN, hSCP, hSCmem, _, hSCr⟩ :=
    exists_scalarClippedMONet_l2_approx hσ_tw hσ_act hΩ₂ hK hΩ₂ hK hΩ₂ hG_l2
      (by norm_num : (0 : ℝ) < 1 / 4)
  exact ⟨hσ_tw, hσ_act, hΩ₂, hK, hμK, hw01, hG_nontriv, hG_l2, hτ_li, ⟨inferInstance, hb_li⟩,
    ⟨netC, hCw, hCt, hCbdd, hCs⟩, ⟨netM, hMM, hMN, hMP, hMbdd, hMs⟩,
    ⟨netS, hSP, hSH, hSγ, hSbdd, hSs⟩, ⟨netV, hVM, hVN, hVP, hVbdd, hVs⟩,
    ⟨netSC, hSCM, hSCN, hSCP, hSCmem, hSCr⟩⟩

end Papers.arxiv_2510_25379
