module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. E. Egwe, "Invariant Differential
   Operators on the Heisenberg Group", arXiv:2512.11806, https://arxiv.org/abs/2512.11806.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11806.Plancherel
public import Papers.arxiv_2512_11806.SolvabilitySchwartz

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.MeasureTheory.Function.Lp.Multiplication
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Repaired Rothschild Local Solvability Theorem and Non-Vacuity Witnesses

This module establishes the repaired local solvability theorem of Rothschild (1979) cited in
`Invariant_DOP_Hn.tex` §3 (`arXiv:2512.11806`, `L192–293`): whereas Egwe's literal
bounded-left-inverse condition for `\pi_\lambda(P)` is refuted by `egwe_literal_theorem_false`,
requiring a bounded right inverse for `\pi_\lambda(P)` (equivalently, a bounded left inverse for
`\pi_\lambda(P^*)`) yields local solvability `IsLocallySolvableAt P g₀` at every
`g₀ : CRHeisenberg n`.

## Main declarations

- `rothschild_locallySolvable`, `rothschild_locallySolvable_of_formalAdjoint`:
  repaired Rothschild (1979) local solvability theorem via bounded right inverses of `π_λ(P)`
  (equivalently bounded left inverses of `π_λ(P^*)`).
- `hasSchrodingerBoundedRightInverse_pdoT`, `isLocallySolvableAt_pdoT`:
  non-vacuity witness 1 (`pdoT n` for every `n : ℕ`).
- `hasSchrodingerBoundedRightInverse_subLaplacian_zero`, `isLocallySolvableAt_subLaplacian_zero`:
  non-vacuity witness 2 (`subLaplacian n 0` for every `n ≥ 1`).

## Source correspondence

- `Invariant_DOP_Hn.tex` §3 (`arXiv:2512.11806`, L192–L293).
-/

noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Real Topology ComplexConjugate SchwartzMap Distributions ContDiff

public section

namespace Papers.arxiv_2512_11806

/-! ### 1. Continuity, Measurability, and Trace-Integrability Estimates -/

section RothschildEstimates

private def schrodingerPhase' (n : ℕ) (lam : ℝ) (g : CRHeisenberg n) (u : EuclidRn n) : ℂ :=
  Complex.exp (Complex.I * ((lam * g.vert -
    2 * Real.sign lam * Real.sqrt |lam| * inner ℝ u (horizIm g) -
    2 * lam * inner ℝ (horizRe g) (horizIm g) : ℝ) : ℂ))

private lemma norm_schrodingerPhase' (n : ℕ) (lam : ℝ) (g : CRHeisenberg n) (u : EuclidRn n) :
    ‖schrodingerPhase' n lam g u‖ = 1 := by
  rw [schrodingerPhase', mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_schrodingerPhase' (n : ℕ) (lam : ℝ) (g : CRHeisenberg n) :
    Continuous (schrodingerPhase' n lam g) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    ((continuous_const.sub (continuous_const.mul (continuous_id.inner continuous_const))).sub
      continuous_const)))

private lemma memLp_schrodingerPhase' (n : ℕ) (lam : ℝ) (g : CRHeisenberg n) :
    MemLp (schrodingerPhase' n lam g) ∞ (volume : Measure (EuclidRn n)) :=
  memLp_top_of_bound (continuous_schrodingerPhase' n lam g).aestronglyMeasurable 1
    (ae_of_all _ fun u ↦ (norm_schrodingerPhase' n lam g u).le)

private def schrodingerPhaseLp' (n : ℕ) (lam : ℝ) (g : CRHeisenberg n) :
    Lp ℂ ∞ (volume : Measure (EuclidRn n)) :=
  (memLp_schrodingerPhase' n lam g).toLp (schrodingerPhase' n lam g)

private lemma continuousOn_schrodingerRep_ne_zero {n : ℕ} (p : CRHeisenberg n)
    (v : SchrodingerHilbert n) :
    ContinuousOn (fun lam : ℝ ↦ schrodingerRep n lam p v) {0}ᶜ := by
  intro lam₀ hlam₀
  have hlam₀_ne : lam₀ ≠ 0 := hlam₀
  let shift (lam : ℝ) : SchrodingerHilbert n :=
    MeasureTheory.Measure.translateLp (volume : Measure (EuclidRn n)) 2
      ((2 * Real.sqrt |lam|) • horizRe p) v
  let mult (lam : ℝ) : SchrodingerHilbert n →L[ℂ] SchrodingerHilbert n :=
    Lp.multiplicationOperator (E := ℂ) (schrodingerPhaseLp' n lam p)
  have hrep_eq : ∀ lam : ℝ, schrodingerRep n lam p v = mult lam (shift lam) := fun lam ↦ by
    apply Lp.ext
    filter_upwards [coeFn_schrodingerRep n lam p v,
      Lp.multiplicationOperator_ae (schrodingerPhaseLp' n lam p) (shift lam),
      (memLp_schrodingerPhase' n lam p).coeFn_toLp,
      MeasureTheory.Measure.coeFn_translateLp ((2 * Real.sqrt |lam|) • horizRe p) v]
      with u h1 h2 h3 h4
    rw [h1]
    change _ = ((Lp.multiplicationOperator (E := ℂ) (schrodingerPhaseLp' n lam p)) (shift lam) :
      EuclidRn n → ℂ) u
    rw [h2, smul_eq_mul]
    change schrodingerRepFun n lam p v u =
      ((memLp_schrodingerPhase' n lam p).toLp _ : EuclidRn n → ℂ) u * (shift lam : _ → ℂ) u
    rw [h3, h4, Function.comp_apply, schrodingerRepFun_def]
    rfl
  have hshift_cont : Continuous shift :=
    (MeasureTheory.Measure.continuous_translateLp (mu := (volume : Measure (EuclidRn n)))
      (p := 2) (F := ℂ) (by simp) v).comp
      ((continuous_const.mul (continuous_abs.sqrt)).smul continuous_const)
  have hshift_tend : Tendsto (fun lam : ℝ ↦ ‖shift lam - shift lam₀‖)
      (𝓝[{0}ᶜ] lam₀) (𝓝 0) := by
    have ht := (hshift_cont.tendsto lam₀).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    simpa using (ht.sub_const (shift lam₀)).norm
  have hmult_norm : ∀ lam : ℝ, ∀ w : SchrodingerHilbert n, ‖mult lam w‖ = ‖w‖ := fun lam w ↦ by
    refine Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one ?_ w
    filter_upwards [(memLp_schrodingerPhase' n lam p).coeFn_toLp] with u hu
    change ‖((memLp_schrodingerPhase' n lam p).toLp _ : EuclidRn n → ℂ) u‖ = 1
    rw [hu, norm_schrodingerPhase']
  have hmult_sq : Tendsto (fun lam : ℝ ↦ ‖mult lam (shift lam₀) - mult lam₀ (shift lam₀)‖ ^ 2)
      (𝓝[{0}ᶜ] lam₀) (𝓝 0) := by
    have heq : ∀ lam : ℝ,
        ‖mult lam (shift lam₀) - mult lam₀ (shift lam₀)‖ ^ 2 =
          ∫ u : EuclidRn n,
            ‖(schrodingerPhase' n lam p u - schrodingerPhase' n lam₀ p u) *
              (shift lam₀ : EuclidRn n → ℂ) u‖ ^ 2 := fun lam ↦ by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← RCLike.reCLM_apply,
        ← RCLike.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (mult lam (shift lam₀)) (mult lam₀ (shift lam₀)),
        Lp.multiplicationOperator_ae (schrodingerPhaseLp' n lam p) (shift lam₀),
        Lp.multiplicationOperator_ae (schrodingerPhaseLp' n lam₀ p) (shift lam₀),
        (memLp_schrodingerPhase' n lam p).coeFn_toLp,
        (memLp_schrodingerPhase' n lam₀ p).coeFn_toLp] with u hs h1 h2 h3 h4
      have hsub : ((mult lam (shift lam₀) - mult lam₀ (shift lam₀) : SchrodingerHilbert n) :
          EuclidRn n → ℂ) u =
          (schrodingerPhase' n lam p u - schrodingerPhase' n lam₀ p u) *
            (shift lam₀ : EuclidRn n → ℂ) u := by
        rw [hs, Pi.sub_apply]
        change (mult lam (shift lam₀) : _ → ℂ) u - (mult lam₀ (shift lam₀) : _ → ℂ) u = _
        dsimp only [mult] at h1 h2 ⊢
        rw [h1, h2, smul_eq_mul, smul_eq_mul]
        change ((memLp_schrodingerPhase' n lam p).toLp _ : _ → ℂ) u * _ -
          ((memLp_schrodingerPhase' n lam₀ p).toLp _ : _ → ℂ) u * _ = _
        rw [h3, h4]
        ring
      rw [RCLike.reCLM_apply, ← norm_sq_eq_re_inner (𝕜 := ℂ), hsub]
    simp_rw [heq]
    have hdom_int : Integrable
        (fun u : EuclidRn n ↦ 4 * ‖(shift lam₀ : EuclidRn n → ℂ) u‖ ^ 2) volume :=
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (shift lam₀))).mp
        (Lp.memLp (shift lam₀))).const_mul 4
    have h0 : (∫ u : EuclidRn n,
        ‖(schrodingerPhase' n lam₀ p u - schrodingerPhase' n lam₀ p u) *
          (shift lam₀ : EuclidRn n → ℂ) u‖ ^ 2) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ 4 * ‖(shift lam₀ : EuclidRn n → ℂ) u‖ ^ 2)
      (Eventually.of_forall fun lam ↦
        ((((continuous_schrodingerPhase' n lam p).sub
          (continuous_schrodingerPhase' n lam₀ p)).norm.pow 2).aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable (shift lam₀)).norm.pow 2)).congr (ae_of_all _ fun u ↦ by
            simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, norm_mul, mul_pow]))
      (Eventually.of_forall fun lam ↦ ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        have hph : ‖schrodingerPhase' n lam p u - schrodingerPhase' n lam₀ p u‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by
            rw [norm_schrodingerPhase', norm_schrodingerPhase']; norm_num)
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hph 2)
          (sq_nonneg _)).trans_eq (by norm_num))
      hdom_int (ae_of_all _ fun u ↦ ?_)
    have hsgn_nhds : ∀ᶠ lam : ℝ in 𝓝[{0}ᶜ] lam₀, Real.sign lam = Real.sign lam₀ := by
      rcases lt_or_gt_of_ne hlam₀_ne with hneg | hpos
      · filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hneg)] with lam hlam
        rw [Real.sign_of_neg hlam, Real.sign_of_neg hneg]
      · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hpos)] with lam hlam
        rw [Real.sign_of_pos hlam, Real.sign_of_pos hpos]
    have hcont_exp : Tendsto (fun lam : ℝ ↦ schrodingerPhase' n lam p u)
        (𝓝[{0}ᶜ] lam₀) (𝓝 (schrodingerPhase' n lam₀ p u)) := by
      let g : ℝ → ℂ := fun lam ↦ Complex.exp (Complex.I * ((lam * p.vert -
        2 * Real.sign lam₀ * Real.sqrt |lam| * inner ℝ u (horizIm p) -
        2 * lam * inner ℝ (horizRe p) (horizIm p) : ℝ) : ℂ))
      have hg_cont : Continuous g := by fun_prop
      have hev : (fun lam : ℝ ↦ schrodingerPhase' n lam p u) =ᶠ[𝓝[{0}ᶜ] lam₀] g :=
        hsgn_nhds.mono fun lam hlam ↦ by simp only [schrodingerPhase', g, hlam]
      exact (hg_cont.tendsto lam₀).mono_left nhdsWithin_le_nhds |>.congr' hev.symm
    have hsub0 : Tendsto (fun lam : ℝ ↦
        (schrodingerPhase' n lam p u - schrodingerPhase' n lam₀ p u) *
          (shift lam₀ : EuclidRn n → ℂ) u) (𝓝[{0}ᶜ] lam₀) (𝓝 0) := by
      simpa [sub_self] using
        (hcont_exp.sub_const (schrodingerPhase' n lam₀ p u)).mul_const
          ((shift lam₀ : EuclidRn n → ℂ) u)
    simpa using (hsub0.norm.pow 2)
  have hmult_tend : Tendsto (fun lam : ℝ ↦ ‖mult lam (shift lam₀) - mult lam₀ (shift lam₀)‖)
      (𝓝[{0}ᶜ] lam₀) (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hmult_sq).congr
        fun lam ↦ Real.sqrt_sq (norm_nonneg _)
  have hle : ∀ lam : ℝ, ‖schrodingerRep n lam p v - schrodingerRep n lam₀ p v‖ ≤
      ‖shift lam - shift lam₀‖ + ‖mult lam (shift lam₀) - mult lam₀ (shift lam₀)‖ := fun lam ↦ by
    rw [hrep_eq lam, hrep_eq lam₀]
    have hsplit : mult lam (shift lam) - mult lam₀ (shift lam₀) =
        mult lam (shift lam - shift lam₀) + (mult lam (shift lam₀) - mult lam₀ (shift lam₀)) := by
      rw [map_sub]; abel
    rw [hsplit]
    exact (norm_add_le _ _).trans_eq (by rw [hmult_norm])
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle
    (by simpa only [add_zero] using hshift_tend.add hmult_tend)

private lemma continuousOn_integratedSchrodinger_apply {n : ℕ} {h : CRHeisenberg n → ℂ}
    (hh : IsSmoothHn n h) (hsupp : HasCompactSupport h) (v : SchrodingerHilbert n) :
    ContinuousOn (fun lam : ℝ ↦ integratedSchrodinger n lam h v) {0}ᶜ := by
  intro lam₀ _
  change Tendsto (fun lam : ℝ ↦ integratedSchrodinger n lam h v)
    (𝓝[{0}ᶜ] lam₀) (𝓝 (integratedSchrodinger n lam₀ h v))
  have hh_int : Integrable h (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
    integrable_of_isSmoothHn_hasCompactSupport hh hsupp
  simp_rw [integratedSchrodinger_apply _ hh_int v]
  have hbound : Integrable (fun p : CRHeisenberg n ↦ ‖h p‖ * ‖v‖)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
    (hh.continuous.norm.integrable_of_hasCompactSupport hsupp.norm).mul_const ‖v‖
  have : SecondCountableTopology (CRHeisenberg n) :=
    HomogeneousGroup.secondCountableTopology (CRHeisenberg n)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p : CRHeisenberg n ↦ ‖h p‖ * ‖v‖)
    (Eventually.of_forall fun lam ↦
      (hh.continuous.smul ((isStronglyContinuousUnitary_schrodingerRep n lam).continuous_apply v)
        ).aestronglyMeasurable)
    (Eventually.of_forall fun lam ↦ ae_of_all _ fun p ↦ by
      rw [norm_smul, (isStronglyContinuousUnitary_schrodingerRep n lam).norm_apply])
    hbound (ae_of_all _ fun p ↦ ?_)
  exact tendsto_const_nhds.smul
    ((continuousOn_schrodingerRep_ne_zero p v lam₀ (by assumption)).tendsto)

private lemma continuousOn_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (t : Set ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma aestronglyMeasurable_trace_comp {n d : ℕ} {h₁ h₂ : CRHeisenberg n → ℂ}
    (hh₁ : IsSmoothHn n h₁) (hsupp₁ : HasCompactSupport h₁)
    (hh₂ : IsSmoothHn n h₂) (hsupp₂ : HasCompactSupport h₂)
    (R₁ Rneg : SchrodingerHilbert n →L[ℂ] SchrodingerHilbert n) :
    let R_lam (lam : ℝ) : SchrodingerHilbert n →L[ℂ] SchrodingerHilbert n :=
      (((Real.sqrt |lam| ^ d : ℝ)⁻¹ : ℝ) : ℂ) • (if 0 < lam then R₁ else Rneg)
    AEStronglyMeasurable (fun lam : ℝ ↦ ((|lam| ^ n : ℝ) : ℂ) *
      ((integratedSchrodinger n lam h₁).comp
        ((R_lam lam).comp (integratedSchrodinger n lam h₂))).operatorTrace) volume := by
  intro R_lam
  let b := hermitePiBasis n
  let S : ℕ → Finset (Fin n → ℕ) := fun k ↦ Fintype.piFinset fun _ : Fin n ↦ Finset.range k
  let partialSum (k : ℕ) (lam : ℝ) : ℂ := ((|lam| ^ n : ℝ) : ℂ) * ∑ a ∈ S k,
    ⟪integratedSchrodinger n lam (starFlipHn h₁) (b a),
      R_lam lam (integratedSchrodinger n lam h₂ (b a))⟫_ℂ
  have hS_meas : ∀ k : ℕ, AEStronglyMeasurable (partialSum k) volume := fun k ↦ by
    have hcont_pos : ContinuousOn (partialSum k) (Ioi 0) := by
      refine (by fun_prop : Continuous fun lam : ℝ ↦ ((|lam| ^ n : ℝ) : ℂ)).continuousOn.mul ?_
      refine continuousOn_finset_sum_aux (S k) _ (Ioi 0) fun a _ ↦ ?_
      have hc1 : ContinuousOn (fun lam : ℝ ↦
          integratedSchrodinger n lam (starFlipHn h₁) (b a)) (Ioi 0) :=
        (continuousOn_integratedSchrodinger_apply (isSmoothHn_starFlipHn hh₁)
          (hasCompactSupport_starFlipHn hsupp₁) (b a)).mono fun _ h ↦ h.ne'
      have hc2 : ContinuousOn (fun lam : ℝ ↦ integratedSchrodinger n lam h₂ (b a)) (Ioi 0) :=
        (continuousOn_integratedSchrodinger_apply hh₂ hsupp₂ (b a)).mono fun _ h ↦ h.ne'
      have hc_coeff : ContinuousOn (fun lam : ℝ ↦
          (((Real.sqrt |lam| ^ d : ℝ)⁻¹ : ℝ) : ℂ)) (Ioi 0) := by
        refine Complex.continuous_ofReal.comp_continuousOn ?_
        refine ContinuousOn.inv₀ ((continuous_abs.sqrt.pow d).continuousOn) fun lam hl ↦ ?_
        exact pow_ne_zero d (Real.sqrt_pos.mpr (abs_pos.mpr hl.ne')).ne'
      have hR_eq : Set.EqOn
          (fun lam : ℝ ↦ R_lam lam (integratedSchrodinger n lam h₂ (b a)))
          (fun lam : ℝ ↦ (((Real.sqrt |lam| ^ d : ℝ)⁻¹ : ℝ) : ℂ) •
            R₁ (integratedSchrodinger n lam h₂ (b a))) (Ioi 0) := fun lam hl ↦ by
        dsimp only [R_lam]; simp [Set.mem_Ioi.mp hl]
      exact hc1.inner ((hc_coeff.smul (R₁.continuous.comp_continuousOn hc2)).congr hR_eq)
    have hcont_neg : ContinuousOn (partialSum k) (Iio 0) := by
      refine (by fun_prop : Continuous fun lam : ℝ ↦ ((|lam| ^ n : ℝ) : ℂ)).continuousOn.mul ?_
      refine continuousOn_finset_sum_aux (S k) _ (Iio 0) fun a _ ↦ ?_
      have hc1 : ContinuousOn (fun lam : ℝ ↦
          integratedSchrodinger n lam (starFlipHn h₁) (b a)) (Iio 0) :=
        (continuousOn_integratedSchrodinger_apply (isSmoothHn_starFlipHn hh₁)
          (hasCompactSupport_starFlipHn hsupp₁) (b a)).mono fun _ h ↦ h.ne
      have hc2 : ContinuousOn (fun lam : ℝ ↦ integratedSchrodinger n lam h₂ (b a)) (Iio 0) :=
        (continuousOn_integratedSchrodinger_apply hh₂ hsupp₂ (b a)).mono fun _ h ↦ h.ne
      have hc_coeff : ContinuousOn (fun lam : ℝ ↦
          (((Real.sqrt |lam| ^ d : ℝ)⁻¹ : ℝ) : ℂ)) (Iio 0) := by
        refine Complex.continuous_ofReal.comp_continuousOn ?_
        refine ContinuousOn.inv₀ ((continuous_abs.sqrt.pow d).continuousOn) fun lam hl ↦ ?_
        exact pow_ne_zero d (Real.sqrt_pos.mpr (abs_pos.mpr hl.ne)).ne'
      have hR_eq : Set.EqOn
          (fun lam : ℝ ↦ R_lam lam (integratedSchrodinger n lam h₂ (b a)))
          (fun lam : ℝ ↦ (((Real.sqrt |lam| ^ d : ℝ)⁻¹ : ℝ) : ℂ) •
            Rneg (integratedSchrodinger n lam h₂ (b a))) (Iio 0) := fun lam hl ↦ by
        simp [R_lam, hl.not_gt]
      exact hc1.inner ((hc_coeff.smul (Rneg.continuous.comp_continuousOn hc2)).congr hR_eq)
    have hcont_ne0 : ContinuousOn (partialSum k) ({0}ᶜ : Set ℝ) := by
      rw [show ({0}ᶜ : Set ℝ) = Ioi 0 ∪ Iio 0 by
        ext x; simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Ioi, mem_Iio,
          ne_iff_lt_or_gt, or_comm]]
      exact hcont_pos.union_of_isOpen hcont_neg isOpen_Ioi isOpen_Iio
    have hrest := hcont_ne0.aestronglyMeasurable isOpen_ne.measurableSet (μ := volume)
    rwa [Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.mpr (measure_singleton 0))] at hrest
  refine aestronglyMeasurable_of_tendsto_ae atTop hS_meas ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with lam hlam
  have hh₁_int : Integrable h₁ (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
    integrable_of_isSmoothHn_hasCompactSupport hh₁ hsupp₁
  let T := (integratedSchrodinger n lam h₁).comp
    ((R_lam lam).comp (integratedSchrodinger n lam h₂))
  have hT_tc : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (SchrodingerHilbert n) (SchrodingerHilbert n)).finiteSubmodule :=
    (isHilbertSchmidt_integratedSchrodinger hlam hh₁ hsupp₁).comp_mem_traceClass
      ((isHilbertSchmidt_integratedSchrodinger hlam hh₂ hsupp₂).comp_left (R_lam lam))
  have htsum_eq : (∑' a : Fin n → ℕ,
      ⟪integratedSchrodinger n lam (starFlipHn h₁) (b a),
        R_lam lam (integratedSchrodinger n lam h₂ (b a))⟫_ℂ) = T.operatorTrace := by
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hT_tc b]
    refine tsum_congr fun a ↦ ?_
    dsimp only [T, ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left (integratedSchrodinger n lam h₁),
      adjoint_integratedSchrodinger lam hh₁_int]
  have hsumm : Summable fun a : Fin n → ℕ ↦
      ⟪integratedSchrodinger n lam (starFlipHn h₁) (b a),
        R_lam lam (integratedSchrodinger n lam h₂ (b a))⟫_ℂ := by
    have hs := (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hT_tc b).of_norm
    refine hs.congr fun a ↦ ?_
    dsimp only [T, ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left (integratedSchrodinger n lam h₁),
      adjoint_integratedSchrodinger lam hh₁_int]
  have hS_top : Tendsto S atTop atTop := Filter.tendsto_atTop_atTop.mpr fun s ↦ by
    refine ⟨1 + s.sup (fun a ↦ Finset.univ.sup a), fun m hm a ha ↦ ?_⟩
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_range]
    have h1 : a j ≤ Finset.univ.sup a := Finset.le_sup (Finset.mem_univ j)
    have h2 : Finset.univ.sup a ≤ s.sup (fun x ↦ Finset.univ.sup x) := Finset.le_sup ha
    omega
  rw [← htsum_eq]
  exact tendsto_const_nhds.mul (hsumm.hasSum.comp hS_top)

private lemma bound_lam_pow_zero_hilbertSchmidtNorm_sq_ofSupportedIn {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))}
    {K : Compacts (EuclideanSpace ℝ (Fin (2 * n + 1)))}
    (K_sub_Ω : (K : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (2 * n + 1))))) :
    ∃ CK : ℝ, 0 ≤ CK ∧ ∀ (η : 𝓓_{K}(EuclideanSpace ℝ (Fin (2 * n + 1)), ℂ))
      {lam : ℝ}, lam ≠ 0 →
      let ψ : 𝓓(Ω, ℂ) := TestFunction.ofSupportedIn K_sub_Ω η
      let ψHn : CRHeisenberg n → ℂ := fun p ↦ ψ (CRHeisenberg.euclidCoords n p)
      |lam| ^ n * (integratedSchrodinger n lam ψHn).hilbertSchmidtNorm ^ 2 ≤
        (CK * ‖TestFunction.toBoundedContinuousFunctionCLM ℂ ψ‖) ^ 2 := by
  let KH : Set (CRHeisenberg n) := (CRHeisenberg.euclidCoords n) ⁻¹' (K : Set _)
  have hKH : IsCompact KH := by
    have hset : KH = (CRHeisenberg.euclidCoords n).symm '' (K : Set _) := by
      ext p
      refine ⟨fun hp ↦ ⟨CRHeisenberg.euclidCoords n p, hp,
        (CRHeisenberg.euclidCoords n).symm_apply_apply p⟩, ?_⟩
      rintro ⟨w, hw, rfl⟩
      change CRHeisenberg.euclidCoords n ((CRHeisenberg.euclidCoords n).symm w) ∈ (K : Set _)
      rwa [(CRHeisenberg.euclidCoords n).apply_symm_apply w]
    rw [hset]
    exact K.isCompact.image (CRHeisenberg.euclidCoords n).symm.continuous
  let Kt : Set ℝ := (fun p : CRHeisenberg n ↦ p.vert) '' KH
  let Kxy : Set (EuclidRn n × EuclidRn n) :=
    ((fun p : CRHeisenberg n ↦ horizRe p) '' KH) ×ˢ
      ((fun p : CRHeisenberg n ↦ horizIm p) '' KH)
  have hKt : IsCompact Kt := hKH.image CRHeisenberg.continuous_vert
  have hcont_re : Continuous (horizRe (n := n)) := by
    rw [show (horizRe (n := n)) = fun p ↦ (hnSplitEquiv n p).1 from
      funext fun p ↦ (congrArg Prod.fst (hnSplitEquiv_apply p)).symm]
    exact continuous_fst.comp (hnSplitEquiv n).continuous
  have hcont_im : Continuous (horizIm (n := n)) := by
    rw [show (horizIm (n := n)) = fun p ↦ (hnSplitEquiv n p).2.1 from
      funext fun p ↦ (congrArg (Prod.fst ∘ Prod.snd) (hnSplitEquiv_apply p)).symm]
    exact (continuous_fst.comp continuous_snd).comp (hnSplitEquiv n).continuous
  have hKxy : IsCompact Kxy := (hKH.image hcont_re).prod (hKH.image hcont_im)
  let CK : ℝ := Real.sqrt ((2 : ℝ)⁻¹ ^ n * Real.pi ^ n * volume.real Kxy) * volume.real Kt
  refine ⟨CK, by positivity, fun η lam hlam ↦ ?_⟩
  let ψ : 𝓓(Ω, ℂ) := TestFunction.ofSupportedIn K_sub_Ω η
  let ψHn : CRHeisenberg n → ℂ := fun p ↦ ψ (CRHeisenberg.euclidCoords n p)
  have hψ_sm : IsSmoothHn n ψHn := isSmoothHn_comp_euclidCoords ψ
  have hψ_supp : HasCompactSupport ψHn := by
    refine HasCompactSupport.intro hKH fun p hp ↦ ?_
    change ψ (CRHeisenberg.euclidCoords n p) = 0
    rw [TestFunction.coe_ofSupportedIn]
    exact η.zero_on_compl' hp
  have htsupp_KH : tsupport ψHn ⊆ KH := closure_minimal (support_subset_iff'.mpr fun p hp ↦ by
    change ψ (CRHeisenberg.euclidCoords n p) = 0
    rw [TestFunction.coe_ofSupportedIn]
    exact η.zero_on_compl' hp) hKH.isClosed
  let M : ℝ := ‖TestFunction.toBoundedContinuousFunctionCLM ℂ ψ‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hψ_le : ∀ p : CRHeisenberg n, ‖ψHn p‖ ≤ M := fun p ↦
    (TestFunction.toBoundedContinuousFunctionCLM ℂ ψ).norm_coe_le_norm
      (CRHeisenberg.euclidCoords n p)
  have hslice_le : ∀ x y : EuclidRn n,
      ‖tFourierSlice n lam ψHn x y‖ ≤ M * volume.real Kt := fun x y ↦ by
    rw [tFourierSlice_def]
    have hset : (∫ t : ℝ, ψHn ((hnSplitEquiv n).symm (x, y, t)) *
          Complex.exp (Complex.I * ((lam * t : ℝ) : ℂ))) =
        ∫ t in Kt, ψHn ((hnSplitEquiv n).symm (x, y, t)) *
          Complex.exp (Complex.I * ((lam * t : ℝ) : ℂ)) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
      have h0 : ψHn ((hnSplitEquiv n).symm (x, y, t)) = 0 := by
        by_contra hne
        exact ht ⟨_, htsupp_KH (subset_tsupport ψHn hne), vert_hnSplit_symm x y t⟩
      rw [h0, zero_mul]
    rw [hset]
    refine norm_setIntegral_le_of_norm_le_const hKt.measure_lt_top fun t _ ↦ ?_
    rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hψ_le _
  have hset_xy : (∫ xy : EuclidRn n × EuclidRn n, ‖tFourierSlice n lam ψHn xy.1 xy.2‖ ^ 2) =
      ∫ xy in Kxy, ‖tFourierSlice n lam ψHn xy.1 xy.2‖ ^ 2 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun xy hxy ↦ ?_).symm
    have h0 : tFourierSlice n lam ψHn xy.1 xy.2 = 0 := by
      have ht0 : ∀ t : ℝ, ψHn ((hnSplitEquiv n).symm (xy.1, xy.2, t)) = 0 := fun t ↦ by
        by_contra hne
        exact hxy ⟨⟨_, htsupp_KH (subset_tsupport ψHn hne), horizRe_hnSplit_symm xy.1 xy.2 t⟩,
          ⟨_, htsupp_KH (subset_tsupport ψHn hne), horizIm_hnSplit_symm xy.1 xy.2 t⟩⟩
      simp only [tFourierSlice_def, ht0, zero_mul, integral_zero]
    simp [h0]
  have hint_sq : IntegrableOn (fun xy : EuclidRn n × EuclidRn n ↦
      ‖tFourierSlice n lam ψHn xy.1 xy.2‖ ^ 2) Kxy volume :=
    ((contDiff_tFourierSlice lam hψ_sm hψ_supp).continuous.norm.pow 2).continuousOn
      |>.integrableOn_compact hKxy
  change |lam| ^ n * (integratedSchrodinger n lam ψHn).hilbertSchmidtNorm ^ 2 ≤ (CK * M) ^ 2
  rw [hilbertSchmidtNorm_sq_integratedSchrodinger hlam hψ_sm hψ_supp, hset_xy]
  have hle_int : ∫ xy in Kxy, ‖tFourierSlice n lam ψHn xy.1 xy.2‖ ^ 2 ≤
      (M * volume.real Kt) ^ 2 * volume.real Kxy := by
    refine (setIntegral_mono_on hint_sq (integrableOn_const hKxy.measure_lt_top.ne)
      hKxy.measurableSet fun xy _ ↦ sq_le_sq' (by
        linarith [norm_nonneg (tFourierSlice n lam ψHn xy.1 xy.2), hslice_le xy.1 xy.2])
      (hslice_le xy.1 xy.2)).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  calc (2 : ℝ)⁻¹ ^ n * Real.pi ^ n *
        ∫ xy in Kxy, ‖tFourierSlice n lam ψHn xy.1 xy.2‖ ^ 2
      ≤ (2 : ℝ)⁻¹ ^ n * Real.pi ^ n * ((M * volume.real Kt) ^ 2 * volume.real Kxy) := by gcongr
    _ = (CK * M) ^ 2 := by
        have hsq : Real.sqrt ((2 : ℝ)⁻¹ ^ n * Real.pi ^ n * volume.real Kxy) ^ 2 =
            (2 : ℝ)⁻¹ ^ n * Real.pi ^ n * volume.real Kxy := Real.sq_sqrt (by positivity)
        dsimp only [CK]
        simp only [mul_pow, hsq]
        ring

private lemma integrable_abs_inv_sq_piecewise :
    Integrable (fun lam : ℝ ↦ if |lam| ≤ 1 then (1 : ℝ) else (|lam| ^ 2)⁻¹) volume := by
  let w : ℝ → ℝ := fun lam ↦ if |lam| ≤ 1 then (1 : ℝ) else (|lam| ^ 2)⁻¹
  have hw_Icc : IntegrableOn w (Set.Icc (-1 : ℝ) 1) volume :=
    ((continuousOn_const (c := (1 : ℝ))).integrableOn_compact isCompact_Icc).congr_fun
      (fun x hx ↦ by simp [w, abs_le.mpr hx]) measurableSet_Icc
  have hw_Ioi : IntegrableOn w (Set.Ioi (1 : ℝ)) volume := by
    have h1 := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
    refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    rw [Set.mem_Ioi] at hx
    have hgt : ¬ |x| ≤ 1 := not_le.mpr (lt_abs.mpr (Or.inl hx))
    dsimp only [w]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt, abs_of_pos (zero_lt_one.trans hx),
      Real.rpow_neg (by linarith), Real.rpow_two]
  have hw_Iio : IntegrableOn w (Set.Iio (-1 : ℝ)) volume := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have heq : (fun x : ℝ ↦ w (-x)) = w := funext fun x ↦ by simp [w, abs_neg]
    have hcomp := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
      (f := w) (s := Set.Ioi 1)).mpr hw_Ioi
    change IntegrableOn (fun x : ℝ ↦ w (-x)) _ _ at hcomp
    rw [heq] at hcomp
    have hpre : Neg.neg ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1 : ℝ) := by
      ext x; simp
    rwa [hpre] at hcomp
  have huniv : Set.Iio (-1 : ℝ) ∪ (Set.Icc (-1 : ℝ) 1 ∪ Set.Ioi (1 : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_or_ge x (-1) with h1 | h1
    · exact Or.inl h1
    · rcases le_or_gt x 1 with h2 | h2
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr h2)
  rw [← integrableOn_univ, ← huniv]
  exact hw_Iio.union (hw_Icc.union hw_Ioi)

end RothschildEstimates

/-! ### 2. Repaired Rothschild Local Solvability Theorem (`L192–293`) -/

section RothschildSolvability

/-- **Repaired Rothschild Local Solvability Theorem** (`Invariant_DOP_Hn.tex`, §3, `L192–293`):
if a left-invariant differential operator `P : LeftInvariantPDO n` is Carnot-homogeneous of
degree `d` and `π_λ(P)` admits a bounded right inverse on `SchrodingerHilbert n` for every
`λ ≠ 0` (equivalently `π_λ(P^*)` admits a bounded left inverse), then `P` is locally solvable
at every point `g₀ : CRHeisenberg n`. -/
theorem rothschild_locallySolvable {n : ℕ} {P : LeftInvariantPDO n} {d : ℕ}
    (hP : IsHomogeneous P d) (hR : HasSchrodingerBoundedRightInverse n P)
    (g₀ : CRHeisenberg n) : IsLocallySolvableAt P g₀ := by
  rw [hasSchrodingerBoundedRightInverse_def] at hR
  obtain ⟨R₁, hR₁⟩ := hR 1 one_ne_zero
  obtain ⟨Rneg, hRneg⟩ := hR (-1) (by norm_num)
  let R_lam (lam : ℝ) : SchrodingerHilbert n →L[ℂ] SchrodingerHilbert n :=
    (((Real.sqrt |lam| ^ d : ℝ)⁻¹ : ℝ) : ℂ) • (if 0 < lam then R₁ else Rneg)
  let CR : ℝ := max ‖R₁‖ ‖Rneg‖
  have hCR_nn : 0 ≤ CR := le_trans (norm_nonneg _) (le_max_left _ _)
  have hR_norm : ∀ lam : ℝ, ‖R_lam lam‖ ≤ (Real.sqrt |lam| ^ d)⁻¹ * CR := fun lam ↦ by
    dsimp only [R_lam]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    gcongr
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hR_inv : ∀ lam : ℝ, lam ≠ 0 → ∀ (v : SchrodingerHilbert n) (ψ : 𝓢(EuclidRn n, ℂ)),
      ⟪(schrodingerSchwartzOp n lam (formalAdjointPDO P) ψ).toLp 2, R_lam lam v⟫_ℂ =
        ⟪ψ.toLp 2, v⟫_ℂ := by
    intro lam hlam v ψ
    have hscale := schrodingerSchwartzOp_formalAdjoint_of_isHomogeneous n hlam hP
    have hto : ((Real.sqrt |lam| : ℂ) ^ d •
          schrodingerSchwartzOp n (Real.sign lam) (formalAdjointPDO P) ψ).toLp 2
            (volume : Measure (EuclidRn n)) =
        (Real.sqrt |lam| : ℂ) ^ d •
          (schrodingerSchwartzOp n (Real.sign lam) (formalAdjointPDO P) ψ).toLp 2 volume := by
      simpa only [SchwartzMap.toLpCLM_apply] using
        map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclidRn n)))
          ((Real.sqrt |lam| : ℂ) ^ d)
          (schrodingerSchwartzOp n (Real.sign lam) (formalAdjointPDO P) ψ)
    have hconj : starRingEnd ℂ ((Real.sqrt |lam| : ℂ) ^ d) =
        ((Real.sqrt |lam| ^ d : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Complex.conj_ofReal]
    have hsq_ne : Real.sqrt |lam| ^ d ≠ 0 :=
      pow_ne_zero d (Real.sqrt_pos.mpr (abs_pos.mpr hlam)).ne'
    have hprod : ((Real.sqrt |lam| ^ d : ℝ) : ℂ) * (((Real.sqrt |lam| ^ d : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hsq_ne, Complex.ofReal_one]
    rw [hscale, smul_apply, hto, inner_smul_left, hconj]
    dsimp only [R_lam]
    rw [smul_apply, inner_smul_right, ← mul_assoc, hprod, one_mul]
    rcases lt_or_gt_of_ne hlam with hneg | hpos
    · have h1 : ¬ 0 < lam := not_lt.mpr hneg.le
      rw [Real.sign_of_neg hneg]
      simp only [h1, ↓reduceIte]
      exact hRneg v ψ
    · rw [Real.sign_of_pos hpos]
      simp only [hpos, ↓reduceIte]
      exact hR₁ v ψ
  rw [isLocallySolvableAt_def]
  intro f hf hf_supp
  obtain ⟨U, g_cut, f_cut, hg₀U, hg_cut_sm, hg_cut_supp, hf_cut_sm, hf_cut_supp,
    hf_cut_eq, heq_f_cut⟩ := exists_cutoff_vertDeriv_eqOn d hf g₀
  let Ω := toCoordOpens U
  have hfl_sm : IsSmoothHn n (flipHn f_cut) := isSmoothHn_flipHn hf_cut_sm
  have hfl_supp : HasCompactSupport (flipHn f_cut) := hasCompactSupport_flipHn hf_cut_supp
  have hgl_sm : IsSmoothHn n (flipHn g_cut) := isSmoothHn_flipHn hg_cut_sm
  have hgl_supp : HasCompactSupport (flipHn g_cut) := hasCompactSupport_flipHn hg_cut_supp
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_bound_lam_pow_hilbertSchmidtNorm_sq 0 hgl_sm hgl_supp
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_bound_lam_pow_hilbertSchmidtNorm_sq (d + 2) hgl_sm hgl_supp
  let CG : ℝ := max (Real.sqrt C₀) (Real.sqrt C₁)
  have hCG_nn : 0 ≤ CG := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  let ψHn_of (ψ : 𝓓(Ω, ℂ)) : CRHeisenberg n → ℂ := fun p ↦ ψ (CRHeisenberg.euclidCoords n p)
  have hψHn_supp (ψ : 𝓓(Ω, ℂ)) : HasCompactSupport (ψHn_of ψ) := by
    refine HasCompactSupport.intro
      (ψ.hasCompactSupport.isCompact.image (CRHeisenberg.euclidCoords n).symm.continuous)
      fun p hp ↦ ?_
    have hnot : CRHeisenberg.euclidCoords n p ∉ tsupport (ψ : _ → ℂ) := fun hmem ↦
      hp ⟨CRHeisenberg.euclidCoords n p, hmem, (CRHeisenberg.euclidCoords n).symm_apply_apply p⟩
    exact image_eq_zero_of_notMem_tsupport (f := (ψ : _ → ℂ)) hnot
  let integrand (ψ : 𝓓(Ω, ℂ)) (lam : ℝ) : ℂ :=
    ((|lam| ^ n : ℝ) : ℂ) *
      ((integratedSchrodinger n lam (ψHn_of ψ)).comp
        ((R_lam lam).comp (integratedSchrodinger n lam (flipHn f_cut)))).operatorTrace
  have hfl_T : flipHn f_cut = ((-pdoT n) ^ d).apply (flipHn g_cut) := by
    rw [hf_cut_eq]; exact flipHn_apply_pdoT_pow d hg_cut_sm
  have hf_cut_HS_eq : ∀ lam : ℝ,
      (integratedSchrodinger n lam (flipHn f_cut)).hilbertSchmidtNorm =
        |lam| ^ d * (integratedSchrodinger n lam (flipHn g_cut)).hilbertSchmidtNorm := fun lam ↦ by
    rw [hfl_T, integratedSchrodinger_pdoT_pow lam d hgl_sm hgl_supp]
    obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (SchrodingerHilbert n)
    have hE : (((Complex.I * (lam : ℂ)) ^ d) •
          integratedSchrodinger n lam (flipHn g_cut)).hilbertSchmidtEnergy b =
        ‖(Complex.I * (lam : ℂ)) ^ d‖ₑ ^ 2 *
          (integratedSchrodinger n lam (flipHn g_cut)).hilbertSchmidtEnergy b := by
      rw [ContinuousLinearMap.hilbertSchmidtEnergy_def,
        ContinuousLinearMap.hilbertSchmidtEnergy_def, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun i ↦ by rw [smul_apply, eNorm_smul, mul_pow]
    rw [ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt _ b,
      ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt _ b, hE, ENNReal.toReal_mul,
      ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), norm_pow, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hintegrand_le : ∀ (ψ : 𝓓(Ω, ℂ)) {Cψ : ℝ} (_hCψ : 0 ≤ Cψ)
      (hψ_bd : ∀ {lam : ℝ}, lam ≠ 0 →
        |lam| ^ n * (integratedSchrodinger n lam (ψHn_of ψ)).hilbertSchmidtNorm ^ 2 ≤ Cψ ^ 2),
      ∀ lam : ℝ, lam ≠ 0 →
        ‖integrand ψ lam‖ ≤
          (Cψ * CG * CR) * (if |lam| ≤ 1 then (1 : ℝ) else (|lam| ^ 2)⁻¹) := by
    intro ψ Cψ hCψ hψ_bd lam hlam
    dsimp only [integrand]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (abs_nonneg lam) n)]
    let A := integratedSchrodinger n lam (ψHn_of ψ)
    let B := (R_lam lam).comp (integratedSchrodinger n lam (flipHn f_cut))
    have hA_hs : A.IsHilbertSchmidt :=
      isHilbertSchmidt_integratedSchrodinger hlam (isSmoothHn_comp_euclidCoords ψ) (hψHn_supp ψ)
    have hF_hs : (integratedSchrodinger n lam (flipHn f_cut)).IsHilbertSchmidt :=
      isHilbertSchmidt_integratedSchrodinger hlam hfl_sm hfl_supp
    have hB_hs : B.IsHilbertSchmidt := hF_hs.comp_left (R_lam lam)
    have hAB_tc := hA_hs.comp_mem_traceClass hB_hs
    have htr_le : ‖(A.comp B).operatorTrace‖ ≤ A.hilbertSchmidtNorm * B.hilbertSchmidtNorm := by
      calc ‖(A.comp B).operatorTrace‖
          ≤ (A.comp B).nuclearENorm.toReal :=
            ContinuousLinearMap.norm_operatorTrace_le_nuclearENorm hAB_tc
        _ ≤ (ENNReal.ofReal (A.hilbertSchmidtNorm * B.hilbertSchmidtNorm)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hA_hs.nuclearENorm_comp_le_ofReal hB_hs)
        _ = A.hilbertSchmidtNorm * B.hilbertSchmidtNorm :=
            ENNReal.toReal_ofReal (mul_nonneg A.hilbertSchmidtNorm_nonneg
              B.hilbertSchmidtNorm_nonneg)
    obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (SchrodingerHilbert n)
    have hB_le : B.hilbertSchmidtNorm ≤
        ‖R_lam lam‖ * (integratedSchrodinger n lam (flipHn f_cut)).hilbertSchmidtNorm := by
      have h1 := ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le (R_lam lam)
        (integratedSchrodinger n lam (flipHn f_cut))
        (ContinuousLinearMap.id ℂ (SchrodingerHilbert n)) b
        ((ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b).mp hF_hs)
      have hB_eq : B = (R_lam lam).comp ((integratedSchrodinger n lam (flipHn f_cut)).comp
          (ContinuousLinearMap.id ℂ (SchrodingerHilbert n))) := by
        ext v; simp [B]
      rw [← hB_eq] at h1
      have hid_le : ‖ContinuousLinearMap.id ℂ (SchrodingerHilbert n)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
      calc B.hilbertSchmidtNorm
          ≤ ‖R_lam lam‖ * (integratedSchrodinger n lam (flipHn f_cut)).hilbertSchmidtNorm *
              ‖ContinuousLinearMap.id ℂ (SchrodingerHilbert n)‖ := h1
        _ ≤ ‖R_lam lam‖ * (integratedSchrodinger n lam (flipHn f_cut)).hilbertSchmidtNorm * 1 :=
            mul_le_mul_of_nonneg_left hid_le (mul_nonneg (norm_nonneg _)
              (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
        _ = ‖R_lam lam‖ * (integratedSchrodinger n lam (flipHn f_cut)).hilbertSchmidtNorm :=
            mul_one _
    have hA_sq := hψ_bd hlam
    have hlam_pos : 0 < |lam| := abs_pos.mpr hlam
    have hsq_lam : Real.sqrt |lam| ^ (2 * d) = |lam| ^ d := by
      rw [pow_mul, Real.sq_sqrt (abs_nonneg lam)]
    by_cases h1 : |lam| ≤ 1
    · simp only [h1, ↓reduceIte, mul_one]
      have hG_sq := hC₀ hlam
      simp only [mul_zero, add_zero] at hG_sq
      have hAG_sq : (|lam| ^ n * A.hilbertSchmidtNorm *
          (integratedSchrodinger n lam (flipHn g_cut)).hilbertSchmidtNorm) ^ 2 ≤
          (Cψ * Real.sqrt C₀) ^ 2 := by
        calc (|lam| ^ n * A.hilbertSchmidtNorm *
              (integratedSchrodinger n lam (flipHn g_cut)).hilbertSchmidtNorm) ^ 2
            = (|lam| ^ n * A.hilbertSchmidtNorm ^ 2) *
                (|lam| ^ n * (integratedSchrodinger n lam (flipHn g_cut)).hilbertSchmidtNorm ^ 2) :=
              by ring
          _ ≤ Cψ ^ 2 * C₀ := mul_le_mul hA_sq hG_sq (by positivity) (by positivity)
          _ = (Cψ * Real.sqrt C₀) ^ 2 := by rw [mul_pow, Real.sq_sqrt hC₀_nn]
      have hAG : |lam| ^ n * A.hilbertSchmidtNorm *
          (integratedSchrodinger n lam (flipHn g_cut)).hilbertSchmidtNorm ≤ Cψ * CG :=
        (le_of_sq_le_sq hAG_sq (by positivity)).trans (mul_le_mul_of_nonneg_left
          (le_max_left _ _) hCψ)
      have hd_le : |lam| ^ d * (Real.sqrt |lam| ^ d)⁻¹ ≤ 1 := by
        have hs_le : Real.sqrt |lam| ≤ 1 := Real.sqrt_le_one.mpr h1
        have hsr_pos : 0 < Real.sqrt |lam| ^ d := pow_pos (Real.sqrt_pos.mpr hlam_pos) d
        calc |lam| ^ d * (Real.sqrt |lam| ^ d)⁻¹
            = (Real.sqrt |lam| ^ d * Real.sqrt |lam| ^ d) * (Real.sqrt |lam| ^ d)⁻¹ := by
              rw [← hsq_lam, two_mul, pow_add]
          _ = Real.sqrt |lam| ^ d := by field_simp [hsr_pos.ne']
          _ ≤ 1 := pow_le_one₀ (by positivity) hs_le
      calc |lam| ^ n * ‖(A.comp B).operatorTrace‖
          ≤ |lam| ^ n * (A.hilbertSchmidtNorm *
              (‖R_lam lam‖ * (integratedSchrodinger n lam (flipHn f_cut)).hilbertSchmidtNorm)) :=
            mul_le_mul_of_nonneg_left
              (htr_le.trans (mul_le_mul_of_nonneg_left hB_le A.hilbertSchmidtNorm_nonneg))
              (by positivity)
        _ ≤ |lam| ^ n * (A.hilbertSchmidtNorm * (((Real.sqrt |lam| ^ d)⁻¹ * CR) *
              (|lam| ^ d * (integratedSchrodinger n lam (flipHn g_cut)).hilbertSchmidtNorm))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul (hR_norm lam) (hf_cut_HS_eq lam).le
                (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) (by positivity))
              A.hilbertSchmidtNorm_nonneg) (by positivity)
        _ = (|lam| ^ n * A.hilbertSchmidtNorm *
              (integratedSchrodinger n lam (flipHn g_cut)).hilbertSchmidtNorm) *
              (|lam| ^ d * (Real.sqrt |lam| ^ d)⁻¹) * CR := by ring
        _ ≤ (Cψ * CG) * 1 * CR :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hAG hd_le (by positivity) (mul_nonneg hCψ hCG_nn)) hCR_nn
        _ = Cψ * CG * CR := by ring
    · simp only [h1, ↓reduceIte]
      have hgt : 1 < |lam| := lt_of_not_ge h1
      have hG_sq := hC₁ hlam
      have hAG_sq : (|lam| ^ (n + d + 2) * A.hilbertSchmidtNorm *
          (integratedSchrodinger n lam (flipHn g_cut)).hilbertSchmidtNorm) ^ 2 ≤
          (Cψ * Real.sqrt C₁) ^ 2 := by
        have hexp : |lam| ^ (2 * (n + d + 2)) = |lam| ^ n * |lam| ^ (n + 2 * (d + 2)) := by
          rw [← pow_add]; congr 1; omega
        calc (|lam| ^ (n + d + 2) * A.hilbertSchmidtNorm *
              (integratedSchrodinger n lam (flipHn g_cut)).hilbertSchmidtNorm) ^ 2
            = (|lam| ^ n * A.hilbertSchmidtNorm ^ 2) *
                (|lam| ^ (n + 2 * (d + 2)) *
                  (integratedSchrodinger n lam (flipHn g_cut)).hilbertSchmidtNorm ^ 2) := by
              rw [mul_pow, mul_pow, ← pow_mul, mul_comm (n + d + 2) 2, hexp]; ring
          _ ≤ Cψ ^ 2 * C₁ := mul_le_mul hA_sq hG_sq (by positivity) (by positivity)
          _ = (Cψ * Real.sqrt C₁) ^ 2 := by rw [mul_pow, Real.sq_sqrt hC₁_nn]
      have hAG : |lam| ^ (n + d + 2) * A.hilbertSchmidtNorm *
          (integratedSchrodinger n lam (flipHn g_cut)).hilbertSchmidtNorm ≤ Cψ * CG :=
        (le_of_sq_le_sq hAG_sq (by positivity)).trans (mul_le_mul_of_nonneg_left
          (le_max_right _ _) hCψ)
      have hsr_le : (Real.sqrt |lam| ^ d)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_sqrt.mpr hgt.le))
      have hpow_eq : |lam| ^ n * |lam| ^ d = |lam| ^ (n + d + 2) * (|lam| ^ 2)⁻¹ := by
        rw [pow_add, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hlam_pos.ne'), mul_one]
      calc |lam| ^ n * ‖(A.comp B).operatorTrace‖
          ≤ |lam| ^ n * (A.hilbertSchmidtNorm *
              (‖R_lam lam‖ * (integratedSchrodinger n lam (flipHn f_cut)).hilbertSchmidtNorm)) :=
            mul_le_mul_of_nonneg_left
              (htr_le.trans (mul_le_mul_of_nonneg_left hB_le A.hilbertSchmidtNorm_nonneg))
              (by positivity)
        _ ≤ |lam| ^ n * (A.hilbertSchmidtNorm * (((Real.sqrt |lam| ^ d)⁻¹ * CR) *
              (|lam| ^ d * (integratedSchrodinger n lam (flipHn g_cut)).hilbertSchmidtNorm))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul (hR_norm lam) (hf_cut_HS_eq lam).le
                (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) (by positivity))
              A.hilbertSchmidtNorm_nonneg) (by positivity)
        _ = (|lam| ^ n * |lam| ^ d) * A.hilbertSchmidtNorm *
              (integratedSchrodinger n lam (flipHn g_cut)).hilbertSchmidtNorm *
              (Real.sqrt |lam| ^ d)⁻¹ * CR := by ring
        _ = (|lam| ^ (n + d + 2) * A.hilbertSchmidtNorm *
              (integratedSchrodinger n lam (flipHn g_cut)).hilbertSchmidtNorm) *
              (Real.sqrt |lam| ^ d)⁻¹ * CR * (|lam| ^ 2)⁻¹ := by
            rw [hpow_eq]; ring
        _ ≤ (Cψ * CG) * 1 * CR * (|lam| ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul hAG hsr_le (by positivity) (mul_nonneg hCψ hCG_nn)) hCR_nn)
              (by positivity)
        _ = (Cψ * CG * CR) * (|lam| ^ 2)⁻¹ := by ring
  have hint_integrand : ∀ ψ : 𝓓(Ω, ℂ), Integrable (integrand ψ) volume := fun ψ ↦ by
    obtain ⟨Cψ, hCψ_nn, hCψ⟩ := exists_bound_lam_pow_hilbertSchmidtNorm_sq 0
      (isSmoothHn_comp_euclidCoords ψ) (hψHn_supp ψ)
    have hdom : Integrable (fun lam : ℝ ↦ (Real.sqrt Cψ * CG * CR) *
        (if |lam| ≤ 1 then (1 : ℝ) else (|lam| ^ 2)⁻¹)) volume :=
      integrable_abs_inv_sq_piecewise.const_mul _
    refine hdom.mono'
      (aestronglyMeasurable_trace_comp (isSmoothHn_comp_euclidCoords ψ) (hψHn_supp ψ)
        hfl_sm hfl_supp R₁ Rneg) ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with lam hlam
    exact hintegrand_le ψ (Real.sqrt_nonneg _) (fun {l} hl ↦ by
      rw [Real.sq_sqrt hCψ_nn]
      simpa only [mul_zero, add_zero] using hCψ hl) lam hlam
  let uFun (ψ : 𝓓(Ω, ℂ)) : ℂ :=
    ((plancherelConst n : ℝ) : ℂ) * ∫ lam : ℝ, integrand ψ lam
  have hu_add : ∀ φ ψ : 𝓓(Ω, ℂ), uFun (φ + ψ) = uFun φ + uFun ψ := fun φ ψ ↦ by
    have hpt : ∀ lam : ℝ, lam ≠ 0 → integrand (φ + ψ) lam = integrand φ lam + integrand ψ lam :=
      fun lam hlam ↦ by
      have hψφ_sm : ψHn_of (φ + ψ) = fun p ↦ ψHn_of φ p + ψHn_of ψ p := rfl
      have h1 : integratedSchrodinger n lam (ψHn_of (φ + ψ)) =
          integratedSchrodinger n lam (ψHn_of φ) + integratedSchrodinger n lam (ψHn_of ψ) := by
        rw [hψφ_sm]
        exact integratedSchrodinger_add lam
          (integrable_of_isSmoothHn_hasCompactSupport (isSmoothHn_comp_euclidCoords φ)
            (hψHn_supp φ))
          (integrable_of_isSmoothHn_hasCompactSupport (isSmoothHn_comp_euclidCoords ψ)
            (hψHn_supp ψ))
      let B := (R_lam lam).comp (integratedSchrodinger n lam (flipHn f_cut))
      have hB_hs : B.IsHilbertSchmidt :=
        (isHilbertSchmidt_integratedSchrodinger hlam hfl_sm hfl_supp).comp_left (R_lam lam)
      have hA1 : (integratedSchrodinger n lam (ψHn_of φ)).IsHilbertSchmidt :=
        isHilbertSchmidt_integratedSchrodinger hlam (isSmoothHn_comp_euclidCoords φ)
          (hψHn_supp φ)
      have hA2 : (integratedSchrodinger n lam (ψHn_of ψ)).IsHilbertSchmidt :=
        isHilbertSchmidt_integratedSchrodinger hlam (isSmoothHn_comp_euclidCoords ψ)
          (hψHn_supp ψ)
      dsimp only [integrand]
      rw [h1, ContinuousLinearMap.add_comp, ContinuousLinearMap.operatorTrace_add_of_mem_traceClass
        (hA1.comp_mem_traceClass hB_hs) (hA2.comp_mem_traceClass hB_hs), mul_add]
    have hae : integrand (φ + ψ) =ᵐ[volume] fun lam ↦ integrand φ lam + integrand ψ lam := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with lam hlam
      exact hpt lam hlam
    dsimp only [uFun]
    rw [integral_congr_ae hae, integral_add (hint_integrand φ) (hint_integrand ψ), mul_add]
  have hu_smul : ∀ (c : ℂ) (ψ : 𝓓(Ω, ℂ)), uFun (c • ψ) = c • uFun ψ := fun c ψ ↦ by
    have hpt : ∀ lam : ℝ, integrand (c • ψ) lam = c * integrand ψ lam := fun lam ↦ by
      have hc_sm : ψHn_of (c • ψ) = fun p ↦ c * ψHn_of ψ p := rfl
      have h1 : integratedSchrodinger n lam (ψHn_of (c • ψ)) =
          c • integratedSchrodinger n lam (ψHn_of ψ) := by
        rw [hc_sm]
        exact integratedSchrodinger_smul lam c
          (integrable_of_isSmoothHn_hasCompactSupport (isSmoothHn_comp_euclidCoords ψ)
            (hψHn_supp ψ))
      dsimp only [integrand]
      rw [h1, ContinuousLinearMap.smul_comp, ContinuousLinearMap.operatorTrace_smul]
      ring
    dsimp only [uFun]
    simp_rw [hpt]
    rw [integral_const_mul, smul_eq_mul]; ring
  let uCCLM : 𝓓(Ω, ℂ) →L[ℂ] ℂ :=
    TestFunction.mkCLM ℂ uFun hu_add hu_smul fun K K_sub_Ω ↦ by
      obtain ⟨CK, hCK_nn, hCK⟩ := bound_lam_pow_zero_hilbertSchmidtNorm_sq_ofSupportedIn K_sub_Ω
      let Lhom : 𝓓_{K}(EuclideanSpace ℝ (Fin (2 * n + 1)), ℂ) →+ ℂ :=
        { toFun := uFun ∘ TestFunction.ofSupportedIn K_sub_Ω
          map_zero' := by
            change uFun (TestFunction.ofSupportedIn K_sub_Ω 0) = 0
            rw [show TestFunction.ofSupportedIn K_sub_Ω (0 : 𝓓_{K}(_, ℂ)) = 0 from rfl,
              ← zero_smul ℂ (0 : 𝓓(Ω, ℂ)), hu_smul, zero_smul]
          map_add' := fun a b ↦ by
            change uFun (TestFunction.ofSupportedIn K_sub_Ω (a + b)) =
              uFun (TestFunction.ofSupportedIn K_sub_Ω a) +
                uFun (TestFunction.ofSupportedIn K_sub_Ω b)
            rw [show TestFunction.ofSupportedIn K_sub_Ω (a + b) =
              TestFunction.ofSupportedIn K_sub_Ω a + TestFunction.ofSupportedIn K_sub_Ω b from rfl]
            exact hu_add _ _ }
      refine continuous_of_continuousAt_zero Lhom ?_
      rw [ContinuousAt, map_zero]
      let W : ℝ := ∫ lam : ℝ, if |lam| ≤ 1 then (1 : ℝ) else (|lam| ^ 2)⁻¹
      have hW_nn : 0 ≤ W := integral_nonneg fun _ ↦ by split_ifs <;> positivity
      let Mconst : ℝ := plancherelConst n * (CK * CG * CR * W)
      have hM_nn : 0 ≤ Mconst := mul_nonneg (plancherelConst_pos n).le (by positivity)
      let T : 𝓓_{K}(EuclideanSpace ℝ (Fin (2 * n + 1)), ℂ) → BoundedContinuousFunction _ ℂ :=
        (TestFunction.toBoundedContinuousFunctionCLM ℂ) ∘ TestFunction.ofSupportedInCLM ℂ K_sub_Ω
      have hT_cont : Continuous T :=
        (TestFunction.toBoundedContinuousFunctionCLM ℂ).continuous.comp
          (TestFunction.ofSupportedInCLM ℂ K_sub_Ω).continuous
      have hT_zero : Tendsto (fun η ↦ Mconst * ‖T η‖) (𝓝 0) (𝓝 0) := by
        have h0 : T 0 = 0 := by
          change (TestFunction.toBoundedContinuousFunctionCLM ℂ)
            (TestFunction.ofSupportedInCLM ℂ K_sub_Ω 0) = 0
          rw [map_zero, map_zero]
        simpa [h0] using (tendsto_const_nhds (x := Mconst)).mul ((hT_cont.tendsto 0).norm)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun η ↦ ?_) hT_zero)
      let ψ := TestFunction.ofSupportedIn K_sub_Ω η
      have hTη : T η = TestFunction.toBoundedContinuousFunctionCLM ℂ ψ := rfl
      have hψ_bd : ∀ {lam : ℝ}, lam ≠ 0 →
          |lam| ^ n * (integratedSchrodinger n lam (ψHn_of ψ)).hilbertSchmidtNorm ^ 2 ≤
            (CK * ‖T η‖) ^ 2 := fun {lam} hlam ↦ by
        rw [hTη]; exact hCK η hlam
      have hdom_η : Integrable (fun lam : ℝ ↦ ((CK * ‖T η‖) * CG * CR) *
          (if |lam| ≤ 1 then (1 : ℝ) else (|lam| ^ 2)⁻¹)) volume :=
        integrable_abs_inv_sq_piecewise.const_mul _
      have hint_le : ‖∫ lam : ℝ, integrand ψ lam‖ ≤
          ∫ lam : ℝ, ((CK * ‖T η‖) * CG * CR) *
            (if |lam| ≤ 1 then (1 : ℝ) else (|lam| ^ 2)⁻¹) := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
          (hint_integrand ψ).norm hdom_η ?_)
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with lam hlam
        exact hintegrand_le ψ (mul_nonneg hCK_nn (norm_nonneg _)) hψ_bd lam hlam
      change ‖uFun ψ‖ ≤ Mconst * ‖T η‖
      dsimp only [uFun]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (plancherelConst_pos n).le]
      refine (mul_le_mul_of_nonneg_left hint_le (plancherelConst_pos n).le).trans_eq ?_
      rw [integral_const_mul]
      dsimp only [Mconst, W]
      ring
  let u : 𝓓'(Ω, ℂ) := (uCCLM.restrictScalars ℝ).comp (TestFunction.postcompCLM Complex.ofRealCLM)
  have hu_pairing : ∀ ψ : 𝓓(Ω, ℂ), u.complexPairing ψ = uCCLM ψ := fun ψ ↦ by
    rw [Distribution.complexPairing_apply]
    have hc1 : u (TestFunction.postcompCLM Complex.reCLM ψ) =
        uCCLM (TestFunction.postcompCLM Complex.ofRealCLM
          (TestFunction.postcompCLM Complex.reCLM ψ)) := rfl
    have hc2 : u (TestFunction.postcompCLM Complex.imCLM ψ) =
        uCCLM (TestFunction.postcompCLM Complex.ofRealCLM
          (TestFunction.postcompCLM Complex.imCLM ψ)) := rfl
    have hsum : (TestFunction.postcompCLM Complex.ofRealCLM)
          ((TestFunction.postcompCLM Complex.reCLM) ψ) +
        Complex.I • (TestFunction.postcompCLM Complex.ofRealCLM)
          ((TestFunction.postcompCLM Complex.imCLM) ψ) = ψ := by
      ext w
      apply Complex.ext <;> simp
    rw [hc1, hc2]
    calc uCCLM ((TestFunction.postcompCLM Complex.ofRealCLM)
          ((TestFunction.postcompCLM Complex.reCLM) ψ)) +
        Complex.I * uCCLM ((TestFunction.postcompCLM Complex.ofRealCLM)
          ((TestFunction.postcompCLM Complex.imCLM) ψ))
        = uCCLM ((TestFunction.postcompCLM Complex.ofRealCLM)
            ((TestFunction.postcompCLM Complex.reCLM) ψ) +
          Complex.I • (TestFunction.postcompCLM Complex.ofRealCLM)
            ((TestFunction.postcompCLM Complex.imCLM) ψ)) := by
          rw [uCCLM.map_add, uCCLM.map_smul, smul_eq_mul]
      _ = uCCLM ψ := congrArg uCCLM hsum
  refine ⟨U, u, hg₀U, ?_⟩
  ext φ
  let φℂ : 𝓓(Ω, ℂ) := φ.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
  rw [← Distribution.complexPairing_postcompCLM_ofRealCLM (distribEval Ω P u) φ,
    ← Distribution.complexPairing_postcompCLM_ofRealCLM (ofHnFun Ω f) φ,
    complexPairing_distribEval Ω P u φℂ, hu_pairing]
  let e_tr : PDOExpr n := Quotient.out (transposePDO P)
  let ψ := testPDOExpr Ω e_tr φℂ
  have hψHn : ψHn_of ψ = (transposePDO P).apply (ψHn_of φℂ) := by
    ext p
    dsimp only [ψHn_of, ψ]
    rw [← (CRHeisenberg.euclidCoords n).symm_apply_apply p,
      (CRHeisenberg.euclidCoords n).apply_symm_apply, testPDOExpr_apply_eq_eval,
      show transposePDO P = toPDO e_tr from (Quotient.out_eq (transposePDO P)).symm,
      LeftInvariantPDO.apply_toPDO e_tr (isSmoothHn_comp_euclidCoords φℂ)]
  have hint_eq : ∀ lam : ℝ, lam ≠ 0 →
      integrand ψ lam = ((|lam| ^ n : ℝ) : ℂ) *
        (integratedSchrodinger n lam
          (HomogeneousGroup.haarConv (ψHn_of φℂ) (flipHn f_cut))).operatorTrace := by
    intro lam hlam
    dsimp only [integrand]
    congr 2
    rw [hψHn, ← ContinuousLinearMap.comp_assoc,
      integratedSchrodinger_transposePDO_comp_rightInverse lam P (R_lam lam) (hR_inv lam hlam)
        (isSmoothHn_comp_euclidCoords φℂ) (hψHn_supp φℂ),
      integratedSchrodinger_haarConv lam
        (integrable_of_isSmoothHn_hasCompactSupport (isSmoothHn_comp_euclidCoords φℂ)
          (hψHn_supp φℂ))
        (integrable_of_isSmoothHn_hasCompactSupport hfl_sm hfl_supp)]
  have hae : integrand ψ =ᵐ[volume] fun lam : ℝ ↦ ((|lam| ^ n : ℝ) : ℂ) *
      (integratedSchrodinger n lam
        (HomogeneousGroup.haarConv (ψHn_of φℂ) (flipHn f_cut))).operatorTrace := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with lam hlam
    exact hint_eq lam hlam
  have hconv_sm : IsSmoothHn n (HomogeneousGroup.haarConv (ψHn_of φℂ) (flipHn f_cut)) :=
    isSmoothHn_haarConv (isSmoothHn_comp_euclidCoords φℂ) (hψHn_supp φℂ) hfl_sm
  have hconv_supp : HasCompactSupport (HomogeneousGroup.haarConv (ψHn_of φℂ) (flipHn f_cut)) :=
    hasCompactSupport_haarConv (hψHn_supp φℂ) hfl_supp
  change uFun ψ = (ofHnFun Ω f).complexPairing φℂ
  rw [show uFun ψ = ((plancherelConst n : ℝ) : ℂ) * ∫ lam : ℝ, integrand ψ lam from rfl,
    integral_congr_ae hae, ← heisenberg_inversion_at_one hconv_sm hconv_supp,
    HomogeneousGroup.haarConv_def]
  have hconv_1 : (∫ y : CRHeisenberg n, ψHn_of φℂ y • flipHn f_cut (y⁻¹ * 1)
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
      ∫ y : CRHeisenberg n, ψHn_of φℂ y * f y
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [mul_one, flipHn_apply, inv_inv, smul_eq_mul]
    by_cases hyU : y ∈ U
    · rw [heq_f_cut hyU]
    · have hnotin : CRHeisenberg.euclidCoords n y ∉ (Ω : Set _) := by
        simpa [Ω, mem_toCoordOpens_iff] using hyU
      have h0 : φℂ (CRHeisenberg.euclidCoords n y) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hnotin (φℂ.tsupport_subset hmem)
      dsimp only [ψHn_of]
      rw [h0, zero_mul, zero_mul]
  rw [hconv_1, complexPairing_ofHnFun Ω
    ((ContDiff.continuous hf).locallyIntegrable.locallyIntegrableOn (Ω : Set _))]
  let e_m : EuclideanSpace ℝ (Fin (2 * n + 1)) ≃ᵐ CRHeisenberg n :=
    (CRHeisenberg.euclidCoords n).symm.toMeasurableEquiv
  have hmp : MeasurePreserving e_m
      (volume : Measure (EuclideanSpace ℝ (Fin (2 * n + 1))))
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
    ⟨(CRHeisenberg.euclidCoords n).symm.continuous.measurable,
      CRHeisenberg.map_euclidCoords_symm_volume n⟩
  rw [← hmp.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  change φℂ ((CRHeisenberg.euclidCoords n) ((CRHeisenberg.euclidCoords n).symm w)) *
      f ((CRHeisenberg.euclidCoords n).symm w) = φℂ w * coordPull f w
  rw [(CRHeisenberg.euclidCoords n).apply_symm_apply w, coordPull_apply]

/-- Formal-adjoint version of the repaired Rothschild local solvability theorem (`L192–293`). -/
theorem rothschild_locallySolvable_of_formalAdjoint {n : ℕ} {P : LeftInvariantPDO n} {d : ℕ}
    (hP : IsHomogeneous P d) (hL : HasSchrodingerBoundedLeftInverse n (formalAdjointPDO P))
    (g₀ : CRHeisenberg n) : IsLocallySolvableAt P g₀ :=
  rothschild_locallySolvable hP
    ((hasSchrodingerBoundedRightInverse_iff_leftInverse_formalAdjoint n P).mpr hL) g₀

end RothschildSolvability

/-! ### 3. Non-Vacuity Witnesses (`pdoT` and `subLaplacian n 0`) -/

section NonVacuityWitnesses

/-- Non-vacuity witness 1: `pdoT n` satisfies `HasSchrodingerBoundedRightInverse` for all `n`. -/
theorem hasSchrodingerBoundedRightInverse_pdoT (n : ℕ) :
    HasSchrodingerBoundedRightInverse n (pdoT n) := by
  rw [hasSchrodingerBoundedRightInverse_def]
  intro lam hlam
  refine ⟨(Complex.I * (lam : ℂ))⁻¹ • ContinuousLinearMap.id ℂ (SchrodingerHilbert n),
    fun v ψ ↦ ?_⟩
  have hneg : ((-(Complex.I * (lam : ℂ))) • ψ).toLp 2 (volume : Measure (EuclidRn n)) =
      -(Complex.I * (lam : ℂ)) • ψ.toLp 2 volume := by
    simpa only [SchwartzMap.toLpCLM_apply] using
      map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclidRn n)))
        (-(Complex.I * (lam : ℂ))) ψ
  have hconj : starRingEnd ℂ (-(Complex.I * (lam : ℂ))) = Complex.I * (lam : ℂ) := by
    simp [Complex.conj_ofReal]
  have hne : Complex.I * (lam : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hlam)
  rw [formalAdjointPDO_pdoT, map_neg, neg_apply, schrodingerSchwartzOp_pdoT, smul_apply,
    ContinuousLinearMap.id_apply, ← neg_smul, hneg, inner_smul_left, hconj,
    smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
    ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Every `pdoT n` is locally solvable at every `g₀ : CRHeisenberg n`. -/
theorem isLocallySolvableAt_pdoT (n : ℕ) (g₀ : CRHeisenberg n) :
    IsLocallySolvableAt (pdoT n) g₀ :=
  rothschild_locallySolvable (isHomogeneous_pdoT n)
    (hasSchrodingerBoundedRightInverse_pdoT n) g₀

private lemma formalAdjointPDO_heisenbergLaplacian (n : ℕ) :
    formalAdjointPDO (heisenbergLaplacian n) = heisenbergLaplacian n := by
  rw [heisenbergLaplacian_def]
  have hsum : ∀ s : Finset (Fin n),
      formalAdjointPDO (∑ j ∈ s, (pdoX j ^ 2 + pdoY j ^ 2)) =
        ∑ j ∈ s, (pdoX j ^ 2 + pdoY j ^ 2) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, formalAdjointPDO_add, ih, formalAdjointPDO_add, sq, sq,
        formalAdjointPDO_mul, formalAdjointPDO_mul, formalAdjointPDO_pdoX, formalAdjointPDO_pdoY,
        neg_mul_neg, neg_mul_neg]
  exact hsum Finset.univ

/-- Non-vacuity witness 2: `subLaplacian n 0` (`n ≥ 1`) satisfies
`HasSchrodingerBoundedRightInverse`. -/
theorem hasSchrodingerBoundedRightInverse_subLaplacian_zero (n : ℕ) [NeZero n] :
    HasSchrodingerBoundedRightInverse n (subLaplacian n 0) := by
  rw [hasSchrodingerBoundedRightInverse_def]
  intro lam hlam
  let eig (a : Fin n → ℕ) : ℝ := |lam| * ((2 * (∑ j : Fin n, a j) + n : ℕ) : ℝ)
  have heig_ge : ∀ a : Fin n → ℕ, |lam| ≤ eig a := fun a ↦ by
    have hn : (1 : ℝ) ≤ ((2 * (∑ j : Fin n, a j) + n : ℕ) : ℝ) := by
      exact_mod_cast (by have := NeZero.pos n; omega : 1 ≤ 2 * (∑ j : Fin n, a j) + n)
    simpa [eig] using mul_le_mul_of_nonneg_left hn (abs_nonneg lam)
  have heig_pos : ∀ a : Fin n → ℕ, 0 < eig a := fun a ↦
    lt_of_lt_of_le (abs_pos.mpr hlam) (heig_ge a)
  let dSeq : (Fin n → ℕ) → ℂ := fun a ↦ ((eig a)⁻¹ : ℂ)
  have hd_mem : Memℓp dSeq ∞ := memℓp_infty ⟨|lam|⁻¹, by
    rintro _ ⟨a, rfl⟩
    dsimp only [dSeq]
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (heig_pos a).le]
    exact inv_anti₀ (abs_pos.mpr hlam) (heig_ge a)⟩
  let b := hermitePiBasis n
  let dInf : lp (fun _ : Fin n → ℕ ↦ ℂ) ∞ := ⟨dSeq, hd_mem⟩
  let R : SchrodingerHilbert n →L[ℂ] SchrodingerHilbert n :=
    b.repr.toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
      ((lp.diagonalCLM (p := 2) dInf).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨R, fun v ψ ↦ ?_⟩
  have hfa : formalAdjointPDO (subLaplacian n 0) =
      (1 / 4 : ℂ) • (-heisenbergLaplacian n) := by
    rw [subLaplacian_eq 0, mul_zero, zero_smul, add_zero, formalAdjointPDO_smul,
      formalAdjointPDO_heisenbergLaplacian n]
    simp only [map_neg, map_div₀, map_one, map_ofNat]
    module
  have hs_mem : Real.sign lam ∈ ({1, -1} : Set ℝ) := by
    rcases lt_or_gt_of_ne hlam with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
  have heig_op : ∀ a : Fin n → ℕ,
      schrodingerSchwartzOp n lam (formalAdjointPDO (subLaplacian n 0))
        (hermitePiSchwartz n a) = (eig a : ℂ) • hermitePiSchwartz n a := fun a ↦ by
    rw [schrodingerSchwartzOp_formalAdjoint_of_isHomogeneous n hlam
      (isHomogeneous_subLaplacian_zero n), hfa, map_smul, smul_apply, smul_apply,
      schrodingerSchwartzOp_neg_heisenbergLaplacian_hermite n hs_mem a, smul_smul, smul_smul]
    congr 1
    have hsq : ((Real.sqrt |lam| : ℝ) : ℂ) ^ 2 = ((|lam| : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg lam)]
    rw [hsq]
    dsimp only [eig]
    push_cast
    ring
  let G₁ : 𝓢(EuclidRn n, ℂ) →L[ℂ] ℂ :=
    (innerSL ℂ (R v)).comp ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclidRn n))).comp
      (schrodingerSchwartzOp n lam (formalAdjointPDO (subLaplacian n 0))))
  let G₂ : 𝓢(EuclidRn n, ℂ) →L[ℂ] ℂ :=
    (innerSL ℂ v).comp (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclidRn n)))
  have hG_eq : ∀ a : Fin n → ℕ,
      G₁ (hermitePiSchwartz n a) = G₂ (hermitePiSchwartz n a) := fun a ↦ by
    dsimp only [G₁, G₂, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [SchwartzMap.toLpCLM_apply, SchwartzMap.toLpCLM_apply, heig_op a]
    have hto : ((eig a : ℂ) • hermitePiSchwartz n a).toLp 2 (volume : Measure (EuclidRn n)) =
        (eig a : ℂ) • (hermitePiSchwartz n a).toLp 2 volume := by
      simpa only [SchwartzMap.toLpCLM_apply] using
        map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclidRn n)))
          (eig a : ℂ) (hermitePiSchwartz n a)
    rw [hto, ← hermitePiBasis_eq_toLp n a, inner_smul_right]
    have hR_inner : ⟪R v, b a⟫_ℂ = ((eig a)⁻¹ : ℂ) * ⟪v, b a⟫_ℂ := by
      rw [← inner_conj_symm (R v) (b a), ← inner_conj_symm v (b a)]
      have hrepr : b.repr (R v) a = ((eig a)⁻¹ : ℂ) * b.repr v a := by
        change b.repr (b.repr.symm (lp.diagonalCLM (p := 2) dInf (b.repr v))) a = _
        rw [b.repr.apply_symm_apply, lp.diagonalCLM_apply]
      rw [← b.repr_apply_apply (R v) a, ← b.repr_apply_apply v a, hrepr, map_mul,
        ← Complex.ofReal_inv, Complex.conj_ofReal]
    rw [hR_inner, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (heig_pos a).ne', Complex.ofReal_one, one_mul]
  have hexp := SchwartzMap.hasSum_hermite_expansion ψ
  have h1 := G₁.hasSum hexp
  have h2 := G₂.hasSum hexp
  have hG12 : G₁ ψ = G₂ ψ := h1.unique (h2.congr_fun fun a ↦ by
    simp only [map_smul, ← hermitePiSchwartz_def n a, hG_eq a])
  dsimp only [G₁, G₂, ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hG12
  simp only [SchwartzMap.toLpCLM_apply] at hG12
  rw [← inner_conj_symm ((schrodingerSchwartzOp n lam
      (formalAdjointPDO (subLaplacian n 0)) ψ).toLp 2 volume) (R v),
    ← inner_conj_symm (ψ.toLp 2 volume) v, hG12]

/-- The sublaplacian `subLaplacian n 0` (`n ≥ 1`) is locally solvable at every
`g₀ : CRHeisenberg n`. -/
theorem isLocallySolvableAt_subLaplacian_zero (n : ℕ) [NeZero n] (g₀ : CRHeisenberg n) :
    IsLocallySolvableAt (subLaplacian n 0) g₀ :=
  rothschild_locallySolvable (isHomogeneous_subLaplacian_zero n)
    (hasSchrodingerBoundedRightInverse_subLaplacian_zero n) g₀

end NonVacuityWitnesses

end Papers.arxiv_2512_11806

end
