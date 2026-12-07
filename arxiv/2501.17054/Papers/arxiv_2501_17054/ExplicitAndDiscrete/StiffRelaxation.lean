module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Cao, Kimball Johnston, Thomas Laurent,
   Justin Le, Sébastien Motsch, "Generative diffusion models from a PDE perspective",
   arXiv:2501.17054, https://arxiv.org/abs/2501.17054. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
public import Papers.arxiv_2501_17054.ExplicitAndDiscrete.ConditionalOrigin

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Multi-Brownian Itô Integral Laws and Stiff-Relaxation SDE

Formalization in Lean 4 under standard Lean axioms of:

1. Multi-Brownian Gaussian law identification for deterministic Itô integrals
   (`hasLaw_itoIntegral_vec`, `hasLaw_itoIntegral_iso_vec`) and smooth deterministic
   integrating-factor multiplication (`isMultiLocalItoProcess_det_mul`).
2. The smooth $C^1$ positive continuation `smoothClampRem` of $r \mapsto T_* - r$ up to any
   horizon $T_1 < T_*$.
3. The constant-$\overline{\mathbf{x}}_0$ stiff-relaxation SDE
   $\mathrm{d}X_s = \frac{\overline{\mathbf{x}}_0 - X_s}{T_* - s}\,\mathrm{d}s +
   \sqrt{2}\,\mathrm{d}B_s$ (`stiffRelaxationProcess`,
   `isMultiLocalItoProcess_stiffRelaxationCoord`, `hasLaw_stiffRelaxationNoise`) and the
   counterexample (`stiffRelaxation_paper_formula_ne_of_ne`) for the linear interpolation weight in
   `reverse_diff.tex` line 751.

## Main declarations

* `Papers.arxiv_2501_17054.stiffRelaxationNoise`,
  `Papers.arxiv_2501_17054.stiffRelaxationProcess`,
  `Papers.arxiv_2501_17054.stiffRelaxationProcess_eq_of_le`,
  `Papers.arxiv_2501_17054.isMultiLocalItoProcess_stiffRelaxationCoord`,
  `Papers.arxiv_2501_17054.hasLaw_stiffRelaxationNoise`,
  `Papers.arxiv_2501_17054.stiffRelaxation_paper_formula_ne_of_ne`.

## Source correspondence

`reverse_diff.tex`:
* Section 4.1 (Remark 4, lines 749--754): `stiffRelaxationNoise`, `stiffRelaxationProcess`,
  `isMultiLocalItoProcess_stiffRelaxationCoord`, `hasLaw_stiffRelaxationNoise`.

## Formalization Notes

* In `arXiv:2501.17054` (`reverse_diff.tex`, line 751), the explicit solution to the
  constant-$\overline{\mathbf{x}}_0$ stiff-relaxation SDE writes the interpolation coefficient as
  $t / T_*$ with $t = T_* - s$, which evaluates to $\overline{\mathbf{x}}_0$ at $s = 0$ and
  $\cev{X}_0$ at $s = T_*$; the integrating-factor calculation gives $s / T_* = 1 - t / T_*$
  (`stiffRelaxationProcess`, `stiffRelaxation_paper_formula_ne_of_ne`).
* Because `IsMultiLocalItoProcess` models processes defined globally on $[0, \infty)$ while the
  drift $(T_* - s)^{-1}$ blows up at $s = T_*$, `stiffRelaxationProcess` smoothly clamps $T_* - s$
  past an arbitrary horizon $T_1 < T_*$ via `smoothClampRem`, agreeing identically with the
  exact SDE solution on $0 \le s \le T_1$ (`stiffRelaxationProcess_eq_of_le`).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2501_17054

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)


/-! ### 2. Multi-Brownian Gaussian Law Helper and Stiff-Relaxation SDE -/

section MultiGaussianAndStiffRelaxation

/-- Integrating-factor multiplication of an `IsMultiLocalItoProcess` by a deterministic $C^1$
scalar function. -/
lemma isMultiLocalItoProcess_det_mul {κ : Type*} [Fintype κ]
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b) (φ φ' : ℝ → ℝ)
    (hφ : ∀ r : ℝ, HasDerivAt φ (φ' r) r) (hφ'_cont : Continuous φ') :
    IsMultiLocalItoProcess (fun t ω ↦ φ (t : ℝ) * X t ω) (fun ω ↦ φ 0 * X₀ ω)
      (fun t ω ↦ φ' (t : ℝ) * X t ω + φ (t : ℝ) * a t ω)
      (fun k t ω ↦ φ (t : ℝ) * b k t ω) := by
  let ℱ := multiWienerFiltration κ
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun r ↦ (hφ r).continuousAt
  let Φ : ℝ≥0 → MultiWienerSpace κ → ℝ := fun t _ ↦ φ (t : ℝ)
  have hΦ_pred : IsStronglyPredictable ℱ Φ :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hφ_cont.comp NNReal.continuous_coe)
  have hΦ'_pred : IsStronglyPredictable ℱ (fun t _ ↦ φ' (t : ℝ)) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hφ'_cont.comp NNReal.continuous_coe)
  have hΦ : IsMultiLocalItoProcess (κ := κ) Φ (fun _ ↦ φ 0)
      (fun t _ ↦ φ' (t : ℝ)) (fun _ _ _ ↦ 0) :=
    .of_isBoundedMultiItoProcess (isBoundedMultiItoProcess_deterministic φ φ' hφ hφ'_cont)
  have hsq : ∀ {Y Y₀ c d}, IsMultiLocalItoProcess Y Y₀ c d →
      IsMultiLocalItoProcess (fun t ω ↦ (Y t ω) ^ 2) (fun ω ↦ (Y₀ ω) ^ 2)
        (fun t ω ↦ 2 * Y t ω * c t ω + ∑ k : κ, (d k t ω) ^ 2)
        (fun k t ω ↦ 2 * Y t ω * d k t ω) := by
    intro Y Y₀ c d hY
    have hcomp := hY.comp_contDiff (show ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) by
      simpa only [id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2)
    have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
      ext x; simp [pow_one, mul_comm]
    have hd2 : deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by
      rw [hd1]; ext x; simp
    have hsum_pred : IsStronglyPredictable ℱ (fun t ω ↦ ∑ k : κ, (d k t ω) ^ 2) := by
      change StronglyMeasurable[ℱ.predictable] _
      rw [show Function.uncurry (fun t ω ↦ ∑ k : κ, (d k t ω) ^ 2) =
          ∑ k : κ, Function.uncurry (fun t ω ↦ (d k t ω) ^ 2) by ext ⟨t, ω⟩; simp]
      exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
        (hY.locallyBrownianIntegrable_diff k).isStronglyPredictable.pow 2
    refine hcomp.congr_ae hcomp.isStronglyPredictable_X
      (((hY.isStronglyPredictable_X.const_mul 2).mul hY.isStronglyPredictable_drift).add hsum_pred)
      (fun k ↦ (hY.isStronglyPredictable_X.const_mul 2).mul
        (hY.locallyBrownianIntegrable_diff k).isStronglyPredictable)
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ rfl)
      (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by rw [hd2, hd1]; ring)
      (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by rw [hd1])
  have hpol := (((hsq (hΦ.add hX)).sub (hsq hΦ)).sub (hsq hX)).smul (1 / 2)
  refine hpol.congr_ae (hΦ_pred.mul hX.isStronglyPredictable_X)
    ((hΦ'_pred.mul hX.isStronglyPredictable_X).add (hΦ_pred.mul hX.isStronglyPredictable_drift))
    (fun k ↦ hΦ_pred.mul (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable)
    (.of_forall fun _ _ ↦ by dsimp [Φ]; ring)
    (.of_forall fun _ ↦ by dsimp only [Pi.sub_apply, Pi.add_apply]; ring)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      simp only [Pi.sub_apply, Pi.add_apply, zero_add, zero_pow two_ne_zero,
        Finset.sum_const_zero, Φ]
      ring)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by dsimp [Φ]; ring)

/-- Multi-Brownian Itô process representation of a deterministic Itô integral against
coordinate `k`. -/
lemma isMultiLocalItoProcess_itoIntegral_det {κ : Type*} [Fintype κ]
    (k : κ) {g : ℝ≥0 → ℝ} (hg_cont : Continuous g) :
    IsMultiLocalItoProcess
      (fun t ω ↦ (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral (fun r _ ↦ g r) t ω)
      (fun _ ↦ 0) (fun _ _ ↦ 0) (fun j t _ ↦ by classical exact if j = k then g t else 0) := by
  classical
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let hW := isFilteredPreBrownianReal_multiWienerCoord (κ := κ)
  have hc (j : κ) : ∀ᵐ ω ∂P, Continuous fun t ↦ multiWienerCoord j t ω :=
    .of_forall (continuous_multiWienerCoord j)
  have hg_pred : IsStronglyPredictable ℱ (fun t (_ : MultiWienerSpace κ) ↦ g t) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hg_cont)
  have hg_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, ∀ (_ : MultiWienerSpace κ), |g t| ≤ M := by
    intro T
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      hg_cont.continuousOn
    exact ⟨M, fun t ht _ ↦ by simpa only [Real.norm_eq_abs] using hM t ⟨zero_le, ht⟩⟩
  have hg_bi : BrownianIntegrable ℱ P (fun t _ ↦ g t) :=
    brownianIntegrable_of_local_bound hg_pred hg_bdd
  have hdiff_loc (j : κ) : LocallyBrownianIntegrable ℱ P (fun t _ ↦ if j = k then g t else 0) := by
    by_cases hjk : j = k
    · simpa [hjk] using hg_bi.locallyBrownianIntegrable
    · simpa [hjk] using (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  refine ⟨(hW k).isStronglyPredictable_itoIntegral (hc k) hg_bi,
    (hW k).ae_continuous_itoIntegral (hc k) hg_bi,
    stronglyMeasurable_const, .of_forall fun _ _ ↦ integrableOn_zero, hdiff_loc, ?_⟩
  filter_upwards [(hW k).localItoIntegral_eq_itoIntegral_indist (hc k) hg_bi,
    ae_all_iff.mpr fun j : κ ↦ (hW j).localItoIntegral_zero_indist (hc j)] with ω hk hj t
  simp only [zero_add, integral_zero, add_zero, multiWienerLocalItoIntegral_apply]
  rw [Finset.sum_eq_single k (fun j _ hne ↦ by
    rw [show (fun (t : ℝ≥0) (_ : MultiWienerSpace κ) ↦ if j = k then g t else 0) = 0 from
      funext₂ fun _ _ ↦ ite_eq_right hne]
    exact hj j t) (fun hk_mem ↦ absurd (Finset.mem_univ k) hk_mem)]
  rw [show (fun (t : ℝ≥0) (_ : MultiWienerSpace κ) ↦ if k = k then g t else 0) = fun t _ ↦ g t from
    funext₂ fun _ _ ↦ ite_eq_left rfl]
  exact (hk t).symm

private lemma integral_Ioc_nnvolume_eq_intervalIntegral_real {a b : ℝ≥0} (hab : a ≤ b)
    (F : ℝ → ℝ) :
    ∫ r in Ioc a b, F (r : ℝ) ∂nnvolume = ∫ u in (a : ℝ)..(b : ℝ), F u := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (a : ℝ) (b : ℝ) = Ioc a b := by ext r; simp
  have hsub : Ioc (a : ℝ) (b : ℝ) ⊆ Ici (0 : ℝ) := fun x hx ↦ le_trans a.coe_nonneg hx.1.le
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab), ← hpre, ← he.setIntegral_map,
    TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr hsub]

/-- Multivariate Gaussian law of a vector of independent deterministic Brownian Itô integrals. -/
lemma hasLaw_itoIntegral_vec {d : ℕ} (g : Fin d → ℝ → ℝ)
    (hg : ∀ k : Fin d, Continuous (g k)) (t : ℝ≥0) :
    HasLaw (fun ω : MultiWienerSpace (Fin d) ↦
      WithLp.toLp 2 fun k : Fin d ↦
        (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral
          (fun r _ ↦ g k (r : ℝ)) t ω)
      (multivariateGaussian 0 (Matrix.diagonal fun k : Fin d ↦
        ∫ r in (0 : ℝ)..(t : ℝ), (g k r) ^ 2))
      (multiWienerMeasure (Fin d)) := by
  classical
  let P := multiWienerMeasure (Fin d)
  let hW := isFilteredPreBrownianReal_multiWienerCoord (κ := Fin d)
  have hc (k : Fin d) : ∀ᵐ ω ∂P, Continuous fun s ↦ multiWienerCoord k s ω :=
    .of_forall (continuous_multiWienerCoord k)
  have hg_bi (k : Fin d) : BrownianIntegrable (multiWienerFiltration (Fin d)) P
      (fun r _ ↦ g k (r : ℝ)) :=
    brownianIntegrable_of_local_bound
      (StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ (hg k).comp NNReal.continuous_coe))
      fun T ↦ by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
          ((hg k).continuousOn (s := Set.Icc 0 (T : ℝ)))
        exact ⟨M, fun s hs _ ↦ by
          simpa only [Real.norm_eq_abs] using hM (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩⟩
  let V : MultiWienerSpace (Fin d) → Euc(d) := fun ω ↦
    WithLp.toLp 2 fun k : Fin d ↦ (hW k).itoIntegral (fun r _ ↦ g k (r : ℝ)) t ω
  have hV_meas : Measurable V :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp <| .of_eval fun k ↦
      (((hW k).isStronglyPredictable_itoIntegral (hc k) (hg_bi k)).stronglyAdapted t).mono
        ((multiWienerFiltration (Fin d)).le t) |>.measurable
  have hpsd : (Matrix.diagonal fun k : Fin d ↦
      ∫ r in (0 : ℝ)..(t : ℝ), (g k r) ^ 2).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro k
    exact intervalIntegral.integral_nonneg t.coe_nonneg fun r _ ↦ sq_nonneg (g k r)
  refine ⟨hV_meas.aemeasurable, ?_⟩
  apply Measure.ext_of_charFun (E := Euc(d))
  ext ξ
  rw [charFun_apply, integral_map hV_meas.aemeasurable (by fun_prop),
    charFun_multivariateGaussian hpsd]
  have hinner_quad :
      (ξ ⬝ᵥ (Matrix.diagonal fun k : Fin d ↦ ∫ r in (0 : ℝ)..(t : ℝ), (g k r) ^ 2) *ᵥ ξ) =
        ∑ k : Fin d, (ξ k) ^ 2 * ∫ r in (0 : ℝ)..(t : ℝ), (g k r) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  let I : ℝ≥0 → MultiWienerSpace (Fin d) → ℝ := fun s ω ↦
    ∑ k : Fin d, ξ k * (hW k).itoIntegral (fun r _ ↦ g k (r : ℝ)) s ω
  have hI_proc : IsMultiLocalItoProcess I (fun _ ↦ 0) (fun _ _ ↦ 0)
      (fun j s _ ↦ ξ j * g j (s : ℝ)) := by
    have hex : ∀ s : Finset (Fin d), IsMultiLocalItoProcess
        (fun u ω ↦ ∑ k ∈ s, ξ k * (hW k).itoIntegral (fun r _ ↦ g k (r : ℝ)) u ω)
        (fun _ ↦ 0) (fun _ _ ↦ 0)
        (fun j u _ ↦ if j ∈ s then ξ j * g j (u : ℝ) else 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simpa using (IsMultiLocalItoProcess.const (κ := Fin d) stronglyMeasurable_const :
          IsMultiLocalItoProcess (fun _ _ ↦ (0 : ℝ)) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ _ ↦ 0))
      | insert k s' hks ih =>
        have hk_p :=
          (isMultiLocalItoProcess_itoIntegral_det k ((hg k).comp NNReal.continuous_coe)).smul (ξ k)
        have hsum := hk_p.add ih
        have hsum_pred : IsStronglyPredictable (multiWienerFiltration (Fin d))
            (fun u ω ↦ ∑ j ∈ insert k s',
              ξ j * (hW j).itoIntegral (fun r _ ↦ g j (r : ℝ)) u ω) := by
          change StronglyMeasurable[(multiWienerFiltration (Fin d)).predictable] _
          rw [show Function.uncurry (fun u ω ↦
              ∑ j ∈ insert k s', ξ j * (hW j).itoIntegral (fun r _ ↦ g j (r : ℝ)) u ω) =
              ∑ j ∈ insert k s', Function.uncurry (fun u ω ↦
                ξ j * (hW j).itoIntegral (fun r _ ↦ g j (r : ℝ)) u ω) by ext ⟨u, ω⟩; simp]
          exact Finset.stronglyMeasurable_sum (insert k s') fun j _ ↦
            ((hW j).isStronglyPredictable_itoIntegral (hc j) (hg_bi j)).const_mul (ξ j)
        refine hsum.congr_ae hsum_pred stronglyMeasurable_const
          (fun j ↦ StronglyAdapted.isStronglyPredictable_of_continuous
            (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ by
              by_cases hj : j ∈ insert k s' <;> simp only [hj, ↓reduceIte]
              · exact continuous_const.mul ((hg j).comp NNReal.continuous_coe)
              · exact continuous_const))
          (.of_forall fun u ω ↦ by simp [Finset.sum_insert hks])
          (.of_forall fun _ ↦ by simp)
          (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)
          (fun j _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
            by_cases hjk : j = k
            · subst hjk; simp [hks]
            · by_cases hjs : j ∈ s' <;> simp [hjk, hjs])
    simpa [I] using hex Finset.univ
  let v : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * ∑ k : Fin d, (ξ k) ^ 2 * ∫ r in (0 : ℝ)..u, (g k r) ^ 2
  let v' : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * ∑ k : Fin d, (ξ k * g k u) ^ 2
  have hv_cont : ∀ k : Fin d, Continuous (fun r : ℝ ↦ (g k r) ^ 2) := fun k ↦ (hg k).pow 2
  have hv_deriv : ∀ u : ℝ, HasDerivAt v (v' u) u := fun u ↦ by
    have hsum : HasDerivAt
        (fun y ↦ ∑ k : Fin d, (ξ k) ^ 2 * ∫ r in (0 : ℝ)..y, (g k r) ^ 2)
        (∑ k : Fin d, (ξ k) ^ 2 * (g k u) ^ 2) u :=
      HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
        ((intervalIntegral.integral_hasDerivAt_right ((hv_cont k).intervalIntegrable 0 u)
          ((hv_cont k).stronglyMeasurableAtFilter volume (𝓝 u)) (hv_cont k).continuousAt).const_mul
          ((ξ k) ^ 2))
    refine (hsum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    dsimp only [v']; congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hv'_cont : Continuous v' := by fun_prop
  have hE_deriv : ∀ u : ℝ, HasDerivAt (fun r ↦ Real.exp (v r)) (v' u * Real.exp (v u)) u :=
    fun u ↦ (hv_deriv u).exp.congr_deriv (mul_comm _ _)
  have hE'_cont : Continuous (fun r ↦ v' r * Real.exp (v r)) :=
    hv'_cont.mul (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun u ↦
      (hv_deriv u).continuousAt))
  have hcos_proc := isMultiLocalItoProcess_det_mul
    (hI_proc.comp_contDiff Real.contDiff_cos) (fun r ↦ Real.exp (v r))
    (fun r ↦ v' r * Real.exp (v r)) hE_deriv hE'_cont
  have hsin_proc := isMultiLocalItoProcess_det_mul
    (hI_proc.comp_contDiff Real.contDiff_sin) (fun r ↦ Real.exp (v r))
    (fun r ↦ v' r * Real.exp (v r)) hE_deriv hE'_cont
  have hv0 : v 0 = 0 := by simp [v]
  have hdrift_cos_zero : ∀ s : ℝ≥0, ∀ ω,
      (v' (s : ℝ) * Real.exp (v (s : ℝ))) * Real.cos (I s ω) +
        Real.exp (v (s : ℝ)) *
          (deriv Real.cos (I s ω) * 0 + (1 / 2 : ℝ) * deriv (deriv Real.cos) (I s ω) *
            ∑ j : Fin d, (ξ j * g j (s : ℝ)) ^ 2) = 0 := fun s ω ↦ by
    have hd1 : deriv Real.cos = -Real.sin := by ext y; exact Real.hasDerivAt_cos y |>.deriv
    have hd2 : deriv (deriv Real.cos) = -Real.cos := by
      rw [hd1]; ext y; exact (Real.hasDerivAt_sin y).neg.deriv
    rw [hd2, hd1]
    dsimp only [v', Pi.neg_apply]
    ring
  have hdrift_sin_zero : ∀ s : ℝ≥0, ∀ ω,
      (v' (s : ℝ) * Real.exp (v (s : ℝ))) * Real.sin (I s ω) +
        Real.exp (v (s : ℝ)) *
          (deriv Real.sin (I s ω) * 0 + (1 / 2 : ℝ) * deriv (deriv Real.sin) (I s ω) *
            ∑ j : Fin d, (ξ j * g j (s : ℝ)) ^ 2) = 0 := fun s ω ↦ by
    have hd1 : deriv Real.sin = Real.cos := by ext y; exact Real.hasDerivAt_sin y |>.deriv
    have hd2 : deriv (deriv Real.sin) = -Real.sin := by
      rw [hd1]; ext y; exact (Real.hasDerivAt_cos y).deriv
    rw [hd2, hd1]
    dsimp only [v', Pi.neg_apply]
    ring
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun u ↦
      (hv_deriv u).continuousAt)).continuousOn (s := Set.Icc 0 (t : ℝ)))
  have hE_cos := hcos_proc.expectation_eq_of_bdd t (M := M)
    (.of_forall fun ω s hs ↦ by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hm := hM (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩
      change |Real.exp (v (s : ℝ))| ≤ M at hm
      rw [abs_of_pos (Real.exp_pos _)] at hm
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le).trans
        (by simpa using hm))
    (by
      have heq : (fun ω ↦ ∫ s in Ioc 0 t,
          |(v' (s : ℝ) * Real.exp (v (s : ℝ))) * Real.cos (I s ω) +
            Real.exp (v (s : ℝ)) * (deriv Real.cos (I s ω) * 0 +
              (1 / 2 : ℝ) * deriv (deriv Real.cos) (I s ω) *
                ∑ j : Fin d, (ξ j * g j (s : ℝ)) ^ 2)| ∂nnvolume) = fun _ ↦ 0 := by
        ext ω; simp_rw [hdrift_cos_zero, abs_zero, integral_zero]
      rw [heq]; exact integrable_zero _ _ _)
  have hE_sin := hsin_proc.expectation_eq_of_bdd t (M := M)
    (.of_forall fun ω s hs ↦ by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hm := hM (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩
      change |Real.exp (v (s : ℝ))| ≤ M at hm
      rw [abs_of_pos (Real.exp_pos _)] at hm
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le).trans
        (by simpa using hm))
    (by
      have heq : (fun ω ↦ ∫ s in Ioc 0 t,
          |(v' (s : ℝ) * Real.exp (v (s : ℝ))) * Real.sin (I s ω) +
            Real.exp (v (s : ℝ)) * (deriv Real.sin (I s ω) * 0 +
              (1 / 2 : ℝ) * deriv (deriv Real.sin) (I s ω) *
                ∑ j : Fin d, (ξ j * g j (s : ℝ)) ^ 2)| ∂nnvolume) = fun _ ↦ 0 := by
        ext ω; simp_rw [hdrift_sin_zero, abs_zero, integral_zero]
      rw [heq]; exact integrable_zero _ _ _)
  simp_rw [hdrift_cos_zero, integral_zero, add_zero, hv0, Real.exp_zero, Real.cos_zero,
    one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one,
    integral_const_mul] at hE_cos
  simp_rw [hdrift_sin_zero, integral_zero, add_zero, hv0, Real.exp_zero, Real.sin_zero,
    mul_zero, integral_zero, integral_const_mul] at hE_sin
  have hcos_int : ∫ ω, Real.cos (I t ω) ∂P = Real.exp (-v (t : ℝ)) := by
    rw [Real.exp_neg]
    exact eq_inv_of_mul_eq_one_right hE_cos
  have hsin_int : ∫ ω, Real.sin (I t ω) ∂P = 0 :=
    (mul_eq_zero.mp hE_sin).resolve_left (Real.exp_pos _).ne'
  have hI_inner (ω : MultiWienerSpace (Fin d)) : ⟪V ω, ξ⟫ = I t ω := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [V, RCLike.inner_apply, conj_trivial]
  simp_rw [hI_inner]
  have hI_meas : Measurable (I t) :=
    ((hI_proc.isStronglyPredictable_X.stronglyAdapted t).mono
      ((multiWienerFiltration (Fin d)).le t)).measurable
  have hint_c : Integrable (fun ω ↦ (Real.cos (I t ω) : ℂ)) P :=
    Integrable.of_bound
      ((Complex.continuous_ofReal.measurable.comp (Real.continuous_cos.measurable.comp hI_meas))
        |>.aestronglyMeasurable)
      1 (.of_forall fun ω ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hint_s : Integrable (fun ω ↦ (Real.sin (I t ω) : ℂ) * Complex.I) P :=
    Integrable.of_bound
      (((Complex.continuous_ofReal.measurable.comp
          (Real.continuous_sin.measurable.comp hI_meas)).mul_const Complex.I).aestronglyMeasurable)
      1 (.of_forall fun ω ↦ by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_sin_le_one _)
  have hexp_eq : (fun ω : MultiWienerSpace (Fin d) ↦ Complex.exp ((I t ω : ℂ) * Complex.I)) =
      fun ω ↦ (Real.cos (I t ω) : ℂ) + (Real.sin (I t ω) : ℂ) * Complex.I := by
    ext ω; rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp_eq, integral_add hint_c hint_s, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal]
  change (↑(∫ ω, Real.cos (I t ω) ∂P) : ℂ) +
      (↑(∫ ω, Real.sin (I t ω) ∂P) : ℂ) * Complex.I = _
  rw [hcos_int, hsin_int, hinner_quad, Complex.ofReal_exp]
  simp only [zero_mul, inner_zero_right, Complex.ofReal_zero, zero_sub, add_zero]
  congr 1
  dsimp only [v]
  push_cast
  ring

/-- Isotropic Gaussian law of a vector of independent deterministic Brownian Itô integrals with
common integrand `g`. -/
lemma hasLaw_itoIntegral_iso_vec {d : ℕ} (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ≥0) :
    HasLaw (fun ω : MultiWienerSpace (Fin d) ↦
      WithLp.toLp 2 fun k : Fin d ↦
        (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral (fun r _ ↦ g (r : ℝ)) t ω)
      (multivariateGaussian 0 ((∫ r in (0 : ℝ)..(t : ℝ), (g r) ^ 2) •
        (1 : Matrix (Fin d) (Fin d) ℝ)))
      (multiWienerMeasure (Fin d)) := by
  have h := hasLaw_itoIntegral_vec (fun (_ : Fin d) ↦ g) (fun _ ↦ hg) t
  rwa [show (Matrix.diagonal fun _ : Fin d ↦ ∫ r in (0 : ℝ)..(t : ℝ), (g r) ^ 2) =
      (∫ r in (0 : ℝ)..(t : ℝ), (g r) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]] at h


/-- Smooth $C^1$ positive continuation of `r ↦ T_star - r` beyond `T₁ < T_star`, agreeing with
`T_star - r` for all `r ≤ T₁` and bounded below by `(T_star - T₁) / 2 > 0` everywhere. -/
def smoothClampRem (T_star T₁ r : ℝ) : ℝ :=
  (T_star - T₁) / 2 + ∫ u in r..T_star, min 1 (max ((T_star - u) / (T_star - T₁)) 0)

/-- Derivative of `smoothClampRem`. -/
def smoothClampRemDeriv (T_star T₁ r : ℝ) : ℝ :=
  -min 1 (max ((T_star - r) / (T_star - T₁)) 0)

/-- Derivative identity for `smoothClampRem`. -/
lemma hasDerivAt_smoothClampRem (T_star T₁ r : ℝ) :
    HasDerivAt (smoothClampRem T_star T₁) (smoothClampRemDeriv T_star T₁ r) r := by
  let ψ : ℝ → ℝ := fun u ↦ min 1 (max ((T_star - u) / (T_star - T₁)) 0)
  have hψ : Continuous ψ := by fun_prop
  have hd : HasDerivAt (fun x ↦ ∫ u in x..T_star, ψ u) (-ψ r) r :=
    intervalIntegral.integral_hasDerivAt_left (hψ.intervalIntegrable r T_star)
      (hψ.stronglyMeasurableAtFilter volume (𝓝 r)) hψ.continuousAt
  exact (hd.const_add ((T_star - T₁) / 2)).congr_deriv rfl

/-- Continuity of `smoothClampRemDeriv`. -/
lemma continuous_smoothClampRemDeriv (T_star T₁ : ℝ) :
    Continuous (smoothClampRemDeriv T_star T₁) := by
  unfold smoothClampRemDeriv; fun_prop

/-- Uniform positive lower bound on `smoothClampRem`. -/
lemma smoothClampRem_ge {T_star T₁ : ℝ} (hT : T₁ < T_star) (r : ℝ) :
    (T_star - T₁) / 2 ≤ smoothClampRem T_star T₁ r := by
  unfold smoothClampRem
  have hδ : 0 < T_star - T₁ := sub_pos.mpr hT
  let ψ : ℝ → ℝ := fun u ↦ min 1 (max ((T_star - u) / (T_star - T₁)) 0)
  rcases le_total r T_star with hr | hr
  · have hnn : 0 ≤ ∫ u in r..T_star, ψ u :=
      intervalIntegral.integral_nonneg hr fun u _ ↦ le_min zero_le_one (le_max_right _ _)
    linarith
  · have hzero : EqOn ψ (fun _ ↦ 0) (Set.uIcc T_star r) := fun u hu ↦ by
      rw [Set.uIcc_of_le hr] at hu
      have h1 : (T_star - u) / (T_star - T₁) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu.1) hδ.le
      simp [ψ, max_eq_right h1]
    have hi : ∫ u in r..T_star, ψ u = 0 := by
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_congr hzero,
        intervalIntegral.integral_zero, neg_zero]
    linarith

/-- Exact identity `smoothClampRem T_star T₁ r = T_star - r` for `r ≤ T₁`. -/
lemma smoothClampRem_eq_sub {T_star T₁ r : ℝ} (hT : T₁ < T_star) (hr : r ≤ T₁) :
    smoothClampRem T_star T₁ r = T_star - r := by
  unfold smoothClampRem
  have hδ : 0 < T_star - T₁ := sub_pos.mpr hT
  let ψ : ℝ → ℝ := fun u ↦ min 1 (max ((T_star - u) / (T_star - T₁)) 0)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((by fun_prop : Continuous ψ).intervalIntegrable r T₁)
    ((by fun_prop : Continuous ψ).intervalIntegrable T₁ T_star)
  have hi1 : ∫ u in r..T₁, ψ u = T₁ - r := by
    have hcon : EqOn ψ (fun _ ↦ 1) (Set.uIcc r T₁) := fun u hu ↦ by
      rw [Set.uIcc_of_le hr] at hu
      have h1 : 1 ≤ (T_star - u) / (T_star - T₁) := by
        rw [one_le_div hδ]; linarith [hu.2]
      have h0 : 0 ≤ (T_star - u) / (T_star - T₁) := le_trans zero_le_one h1
      simp [ψ, max_eq_left h0, min_eq_left h1]
    rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hi2 : ∫ u in T₁..T_star, ψ u = (T_star - T₁) / 2 := by
    have hcon : EqOn ψ (fun u ↦ (T_star - u) / (T_star - T₁)) (Set.uIcc T₁ T_star) := fun u hu ↦ by
      rw [Set.uIcc_of_le hT.le] at hu
      have h0 : 0 ≤ (T_star - u) / (T_star - T₁) := div_nonneg (sub_nonneg.mpr hu.2) hδ.le
      have h1 : (T_star - u) / (T_star - T₁) ≤ 1 := by
        rw [div_le_one hδ]; linarith [hu.1]
      simp [ψ, max_eq_left h0, min_eq_right h1]
    rw [intervalIntegral.integral_congr hcon]
    let F : ℝ → ℝ := fun u ↦ -((T_star - u) ^ 2) / (2 * (T_star - T₁))
    have hF : ∀ u ∈ Set.uIcc T₁ T_star, HasDerivAt F ((T_star - u) / (T_star - T₁)) u :=
      fun u _ ↦ by
        have h1 : HasDerivAt (fun x ↦ T_star - x) (-1) u := by
          simpa using (hasDerivAt_const u T_star).fun_sub (hasDerivAt_id u)
        have h2 := ((h1.pow 2).neg).div_const (2 * (T_star - T₁))
        refine h2.congr_deriv ?_
        field_simp [hδ.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun u ↦ (T_star - u) / (T_star - T₁)).intervalIntegrable _ _)]
    dsimp only [F]; field_simp [hδ.ne']; ring
  rw [← hsplit, hi1, hi2]
  ring

/-- Exact derivative `smoothClampRemDeriv T_star T₁ r = -1` for `r ≤ T₁`. -/
lemma smoothClampRemDeriv_eq_neg_one {T_star T₁ r : ℝ} (hT : T₁ < T_star) (hr : r ≤ T₁) :
    smoothClampRemDeriv T_star T₁ r = -1 := by
  unfold smoothClampRemDeriv
  have hδ : 0 < T_star - T₁ := sub_pos.mpr hT
  have h1 : 1 ≤ (T_star - r) / (T_star - T₁) := by rw [one_le_div hδ]; linarith
  have h0 : 0 ≤ (T_star - r) / (T_star - T₁) := le_trans zero_le_one h1
  simp [max_eq_left h0, min_eq_left h1]

/-- Noise process $Z_s = \sqrt{2}(T_* - s)\int_0^s (T_* - r)^{-1}\,\mathrm{d}B_r$ (smoothly
clamped beyond $T_1 < T_*$) for the stiff-relaxation SDE (line 751 of `reverse_diff.tex`). -/
def stiffRelaxationNoise {d : ℕ} (T_star : ℝ) (T₁ : ℝ≥0) (s : ℝ≥0)
    (ω : MultiWienerSpace (Fin d)) : Euc(d) :=
  WithLp.toLp 2 fun k : Fin d ↦
    Real.sqrt 2 * smoothClampRem T_star (T₁ : ℝ) (s : ℝ) *
      (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral
        (fun r _ ↦ (smoothClampRem T_star (T₁ : ℝ) (r : ℝ))⁻¹) s ω

/-- Exact solution process of the constant-$\overline{\mathbf{x}}_0$ stiff-relaxation SDE
$\mathrm{d}X_s = \frac{\overline{\mathbf{x}}_0 - X_s}{T_* - s}\,\mathrm{d}s +
\sqrt{2}\,\mathrm{d}B_s$, namely
$$X_s = y_0 + \frac{s}{T_*}\,(\overline{\mathbf{x}}_0 - y_0) + Z_s$$
for $0 \le s \le T_1 < T_*$. -/
def stiffRelaxationProcess {d : ℕ} (T_star : ℝ) (T₁ : ℝ≥0) (y₀ xbar₀ : Euc(d)) (s : ℝ≥0)
    (ω : MultiWienerSpace (Fin d)) : Euc(d) :=
  y₀ + ((T_star - smoothClampRem T_star (T₁ : ℝ) (s : ℝ)) / T_star) • (xbar₀ - y₀) +
    stiffRelaxationNoise T_star T₁ s ω

/-- Coordinate projection of `stiffRelaxationProcess`. -/
def stiffRelaxationCoord {d : ℕ} (T_star : ℝ) (T₁ : ℝ≥0) (y₀ xbar₀ : Euc(d)) (k : Fin d)
    (s : ℝ≥0) (ω : MultiWienerSpace (Fin d)) : ℝ :=
  stiffRelaxationProcess T_star T₁ y₀ xbar₀ s ω k

/-- Explicit formula of `stiffRelaxationProcess` for $0 \le s \le T_1 < T_*$:
$X_s = y_0 + \frac{s}{T_*}(\overline{\mathbf{x}}_0 - y_0) + Z_s$. -/
theorem stiffRelaxationProcess_eq_of_le {d : ℕ} {T_star : ℝ} {T₁ s : ℝ≥0}
    (hT : (T₁ : ℝ) < T_star) (hs : s ≤ T₁) (y₀ xbar₀ : Euc(d)) (ω : MultiWienerSpace (Fin d)) :
    stiffRelaxationProcess T_star T₁ y₀ xbar₀ s ω =
      y₀ + ((s : ℝ) / T_star) • (xbar₀ - y₀) + stiffRelaxationNoise T_star T₁ s ω := by
  have hθ := smoothClampRem_eq_sub hT (NNReal.coe_le_coe.mpr hs)
  rw [stiffRelaxationProcess, hθ]
  ring_nf

/-- Each coordinate of `stiffRelaxationProcess` is a multi-Brownian Itô process whose drift and
diffusion on $0 \le s \le T_1 < T_*$ equal $(T_* - s)^{-1}(\overline{\mathbf{x}}_0 - X_s)_k$
and $\sqrt{2}\,\delta_{jk}$. -/
theorem isMultiLocalItoProcess_stiffRelaxationCoord {d : ℕ} {T_star : ℝ} (hT_pos : 0 < T_star)
    {T₁ : ℝ≥0} (hT : (T₁ : ℝ) < T_star) (y₀ xbar₀ : Euc(d)) (k : Fin d) :
    ∃ (a : ℝ≥0 → MultiWienerSpace (Fin d) → ℝ)
      (b : Fin d → ℝ≥0 → MultiWienerSpace (Fin d) → ℝ),
      IsMultiLocalItoProcess (stiffRelaxationCoord T_star T₁ y₀ xbar₀ k)
        (fun _ ↦ y₀ k) a b ∧
      (∀ s ≤ T₁, ∀ ω,
        a s ω = (T_star - (s : ℝ))⁻¹ *
          (xbar₀ k - stiffRelaxationCoord T_star T₁ y₀ xbar₀ k s ω)) ∧
      (∀ j : Fin d, ∀ s : ℝ≥0, ∀ ω, b j s ω = if j = k then Real.sqrt 2 else 0) := by
  classical
  let θ : ℝ → ℝ := smoothClampRem T_star (T₁ : ℝ)
  let θ' : ℝ → ℝ := smoothClampRemDeriv T_star (T₁ : ℝ)
  have hθ_pos : ∀ r, 0 < θ r := fun r ↦ lt_of_lt_of_le (half_pos (sub_pos.mpr hT))
    (smoothClampRem_ge hT r)
  have hθ_cont : Continuous θ := continuous_iff_continuousAt.mpr fun r ↦
    (hasDerivAt_smoothClampRem T_star (T₁ : ℝ) r).continuousAt
  have hθ'_cont : Continuous θ' := continuous_smoothClampRemDeriv T_star (T₁ : ℝ)
  have hg_cont : Continuous fun r : ℝ≥0 ↦ (θ (r : ℝ))⁻¹ :=
    (hθ_cont.comp NNReal.continuous_coe).inv₀ fun r ↦ (hθ_pos (r : ℝ)).ne'
  have hI_int := isMultiLocalItoProcess_itoIntegral_det k (κ := Fin d) hg_cont
  have hZ_proc := isMultiLocalItoProcess_det_mul hI_int (fun r ↦ Real.sqrt 2 * θ r)
    (fun r ↦ Real.sqrt 2 * θ' r)
    (fun r ↦ (hasDerivAt_smoothClampRem T_star (T₁ : ℝ) r).const_mul (Real.sqrt 2))
    (continuous_const.mul hθ'_cont)
  let ψ : ℝ → ℝ := fun r ↦ y₀ k + ((T_star - θ r) / T_star) * (xbar₀ k - y₀ k)
  let ψ' : ℝ → ℝ := fun r ↦ (-θ' r / T_star) * (xbar₀ k - y₀ k)
  have hψ_deriv : ∀ r, HasDerivAt ψ (ψ' r) r := fun r ↦ by
    have h1 : HasDerivAt (fun x ↦ (T_star - θ x) / T_star) (-θ' r / T_star) r :=
      (((hasDerivAt_const r T_star).fun_sub (hasDerivAt_smoothClampRem T_star (T₁ : ℝ) r)).div_const
        T_star).congr_deriv (by ring)
    exact ((h1.mul_const (xbar₀ k - y₀ k)).const_add (y₀ k)).congr_deriv (by ring)
  have hψ'_cont : Continuous ψ' := ((hθ'_cont.neg).div_const T_star).mul continuous_const
  have hdet_proc : IsMultiLocalItoProcess (κ := Fin d) (fun s _ ↦ ψ (s : ℝ)) (fun _ ↦ ψ 0)
      (fun s _ ↦ ψ' (s : ℝ)) (fun _ _ _ ↦ 0) :=
    .of_isBoundedMultiItoProcess (isBoundedMultiItoProcess_deterministic ψ ψ' hψ_deriv hψ'_cont)
  have hsum := hdet_proc.add hZ_proc
  have hψ0 : ψ 0 = y₀ k := by
    simp [ψ, θ, smoothClampRem_eq_sub hT T₁.coe_nonneg]
  let X : ℝ≥0 → MultiWienerSpace (Fin d) → ℝ := stiffRelaxationCoord T_star T₁ y₀ xbar₀ k
  let a : ℝ≥0 → MultiWienerSpace (Fin d) → ℝ := fun s ω ↦
    ψ' (s : ℝ) + (θ' (s : ℝ) / θ (s : ℝ)) * (X s ω - ψ (s : ℝ))
  let b : Fin d → ℝ≥0 → MultiWienerSpace (Fin d) → ℝ := fun j _ _ ↦
    if j = k then Real.sqrt 2 else 0
  have hX_eq : X = fun (s : ℝ≥0) ω ↦ ψ (s : ℝ) + Real.sqrt 2 * θ (s : ℝ) *
      (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral
        (fun r _ ↦ (θ (r : ℝ))⁻¹) s ω := by
    ext s ω
    simp [X, stiffRelaxationCoord, stiffRelaxationProcess, stiffRelaxationNoise, ψ, θ,
      mul_assoc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hX_pred : IsStronglyPredictable (multiWienerFiltration (Fin d)) X := by
    rw [hX_eq]; exact hsum.isStronglyPredictable_X
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun r ↦ (hψ_deriv r).continuousAt
  have ha_pred : IsStronglyPredictable (multiWienerFiltration (Fin d)) a :=
    (StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ hψ'_cont.comp NNReal.continuous_coe)).add <|
      (StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ (hθ'_cont.div hθ_cont (fun r ↦ (hθ_pos r).ne')).comp
          NNReal.continuous_coe)).mul <|
        hX_pred.sub (StronglyAdapted.isStronglyPredictable_of_continuous
          (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hψ_cont.comp NNReal.continuous_coe))
  have hb_pred : ∀ j : Fin d, IsStronglyPredictable (multiWienerFiltration (Fin d)) (b j) :=
    fun j ↦ stronglyMeasurable_const
  refine ⟨a, b, hsum.congr_ae hX_pred ha_pred hb_pred ?_ ?_ ?_ ?_, ?_, fun j s ω ↦ rfl⟩
  · filter_upwards with ω s
    change ψ (s : ℝ) + Real.sqrt 2 * θ (s : ℝ) * _ = X s ω
    rw [hX_eq]
  · filter_upwards with ω
    simp only [Pi.add_apply, mul_zero, add_zero, hψ0]
  · intro t
    filter_upwards with ω
    refine .of_forall fun s ↦ ?_
    simp only [Pi.add_apply, mul_zero, a]
    have hθ_ne : θ (s : ℝ) ≠ 0 := (hθ_pos _).ne'
    have hX_s : X s ω - ψ (s : ℝ) = Real.sqrt 2 * θ (s : ℝ) *
        (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral
          (fun r _ ↦ (θ (r : ℝ))⁻¹) s ω := by
      rw [hX_eq]; ring
    rw [hX_s]
    field_simp [hθ_ne]
    ring
  · intro j t
    filter_upwards with ω
    refine .of_forall fun s ↦ ?_
    simp only [zero_add, b]
    by_cases hjk : j = k
    · simp only [hjk, ↓reduceIte]
      have hθ_ne : θ (s : ℝ) ≠ 0 := (hθ_pos _).ne'
      field_simp [hθ_ne]
    · simp [hjk]
  · intro s hs ω
    have hs_le : (s : ℝ) ≤ (T₁ : ℝ) := NNReal.coe_le_coe.mpr hs
    have hθs : θ (s : ℝ) = T_star - (s : ℝ) := smoothClampRem_eq_sub hT hs_le
    have hθ's : θ' (s : ℝ) = -1 := smoothClampRemDeriv_eq_neg_one hT hs_le
    have hsub : T_star - (s : ℝ) ≠ 0 := by linarith
    dsimp only [a, ψ, ψ']
    rw [hθs, hθ's]
    field_simp [hT_pos.ne', hsub]
    ring

/-- Exact Gaussian law of `stiffRelaxationNoise T_star T₁ s` for $0 \le s \le T_1 < T_*$:
$$Z_s \sim \mathcal{N}\!\left(0,\;\frac{2(T_* - s)s}{T_*}\,\mathrm{Id}\right).$$ -/
theorem hasLaw_stiffRelaxationNoise {d : ℕ} {T_star : ℝ} (hT_pos : 0 < T_star)
    {T₁ s : ℝ≥0} (hT : (T₁ : ℝ) < T_star) (hs : s ≤ T₁) :
    HasLaw (stiffRelaxationNoise (d := d) T_star T₁ s)
      (multivariateGaussian 0
        ((2 * (T_star - (s : ℝ)) * (s : ℝ) / T_star) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (multiWienerMeasure (Fin d)) := by
  let θ : ℝ → ℝ := smoothClampRem T_star (T₁ : ℝ)
  have hθ_pos : ∀ r, 0 < θ r := fun r ↦ lt_of_lt_of_le (half_pos (sub_pos.mpr hT))
    (smoothClampRem_ge hT r)
  have hθ_cont : Continuous θ := continuous_iff_continuousAt.mpr fun r ↦
    (hasDerivAt_smoothClampRem T_star (T₁ : ℝ) r).continuousAt
  have hI_law := hasLaw_itoIntegral_iso_vec (d := d) (fun r ↦ (θ r)⁻¹) (hθ_cont.inv₀
    (fun r ↦ (hθ_pos r).ne')) s
  have hint_eq : ∫ r in (0 : ℝ)..(s : ℝ), ((θ r)⁻¹) ^ 2 =
      (s : ℝ) / (T_star * (T_star - (s : ℝ))) := by
    have hcon : EqOn (fun r ↦ ((θ r)⁻¹) ^ 2) (fun r ↦ (T_star - r)⁻¹ ^ 2) (Set.uIcc 0 (s : ℝ)) :=
      fun r hr ↦ by
        dsimp only
        rw [Set.uIcc_of_le s.coe_nonneg] at hr
        rw [show θ r = T_star - r from
          smoothClampRem_eq_sub hT (hr.2.trans (NNReal.coe_le_coe.mpr hs))]
    rw [intervalIntegral.integral_congr hcon]
    let F : ℝ → ℝ := fun r ↦ (T_star - r)⁻¹
    have hF : ∀ r ∈ Set.uIcc 0 (s : ℝ), HasDerivAt F ((T_star - r)⁻¹ ^ 2) r := fun r hr ↦ by
      rw [Set.uIcc_of_le s.coe_nonneg] at hr
      have hsub : T_star - r ≠ 0 := by linarith [hr.2, NNReal.coe_le_coe.mpr hs]
      have h1 : HasDerivAt (fun x ↦ T_star - x) (-1) r := by
        simpa using (hasDerivAt_const r T_star).fun_sub (hasDerivAt_id r)
      exact (h1.inv hsub).congr_deriv (by rw [neg_neg, one_div, inv_pow])
    have hcont : ContinuousOn (fun r ↦ (T_star - r)⁻¹ ^ 2) (Set.uIcc 0 (s : ℝ)) := by
      rw [Set.uIcc_of_le s.coe_nonneg]
      exact ContinuousOn.pow (ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn
        fun r hr ↦ by
          change T_star - r ≠ 0
          linarith [hr.2, NNReal.coe_le_coe.mpr hs]) 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
    dsimp only [F]
    have hs_pos : 0 < T_star - (s : ℝ) := by linarith [NNReal.coe_le_coe.mpr hs]
    field_simp [hT_pos.ne', hs_pos.ne']; ring
  have hθs : θ (s : ℝ) = T_star - (s : ℝ) :=
    smoothClampRem_eq_sub hT (NNReal.coe_le_coe.mpr hs)
  let c : ℝ := Real.sqrt 2 * (T_star - (s : ℝ))
  have hstiff_eq : stiffRelaxationNoise (d := d) T_star T₁ s = fun ω ↦ 0 + c •
      (WithLp.toLp 2 fun k : Fin d ↦
        (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral
          (fun r _ ↦ (θ (r : ℝ))⁻¹) s ω) := by
    ext ω k
    simp only [stiffRelaxationNoise, c, θ, PiLp.smul_apply, zero_add, smul_eq_mul, hθs]
  have hS_psd : ((∫ r in (0 : ℝ)..(s : ℝ), ((θ r)⁻¹) ^ 2) •
      (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
    rw [hint_eq]
    have hs_nn : 0 ≤ (s : ℝ) / (T_star * (T_star - (s : ℝ))) :=
      div_nonneg s.coe_nonneg (mul_nonneg hT_pos.le (by linarith [NNReal.coe_le_coe.mpr hs]))
    exact Matrix.PosSemidef.one.smul hs_nn
  have hmap := map_add_smul_multivariateGaussian (0 : Euc(d)) hS_psd (0 : Euc(d)) c
  have hcomp : HasLaw (stiffRelaxationNoise (d := d) T_star T₁ s)
      ((multivariateGaussian (0 : Euc(d))
        ((∫ r in (0 : ℝ)..(s : ℝ), ((θ r)⁻¹) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).map
        (fun z ↦ 0 + c • z))
      (multiWienerMeasure (Fin d)) := by
    rw [hstiff_eq]
    exact (hasLaw_map (measurable_const.add (measurable_const_smul c)).aemeasurable).fun_comp hI_law
  rw [hmap, zero_add, smul_zero, smul_smul, hint_eq] at hcomp
  have hcov_eq : c ^ 2 * ((s : ℝ) / (T_star * (T_star - (s : ℝ)))) =
      2 * (T_star - (s : ℝ)) * (s : ℝ) / T_star := by
    dsimp only [c]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hs_pos : 0 < T_star - (s : ℝ) := by linarith [NNReal.coe_le_coe.mpr hs]
    field_simp [hT_pos.ne', hs_pos.ne']
  rwa [hcov_eq] at hcomp

/-- **Line 751 formula counterexample (`reverse_diff.tex` line 751)**: the formula
$y_0 + \frac{T_* - s}{T_*}(\overline{\mathbf{x}}_0 - y_0) + Z_s$ appearing in
`reverse_diff.tex` line 751 does not satisfy $X_0 = y_0$ when $y_0 \ne \overline{\mathbf{x}}_0$,
and its expectation disagrees with that of `stiffRelaxationProcess` at every time $s \in [0, T_1]$
with $s \ne T_* / 2$. -/
theorem stiffRelaxation_paper_formula_ne_of_ne {d : ℕ} {T_star : ℝ} (hT_pos : 0 < T_star)
    {T₁ : ℝ≥0} (hT : (T₁ : ℝ) < T_star) {y₀ xbar₀ : Euc(d)} (hne : y₀ ≠ xbar₀) :
    (∀ᵐ ω : MultiWienerSpace (Fin d) ∂multiWienerMeasure (Fin d),
      y₀ + ((T_star - 0) / T_star) • (xbar₀ - y₀) +
        stiffRelaxationNoise T_star T₁ 0 ω = xbar₀ ∧ xbar₀ ≠ y₀) ∧
    (∀ s ≤ T₁, (s : ℝ) ≠ T_star / 2 →
      (∫ ω : MultiWienerSpace (Fin d),
          (y₀ + ((T_star - (s : ℝ)) / T_star) • (xbar₀ - y₀) +
            stiffRelaxationNoise T_star T₁ s ω) ∂multiWienerMeasure (Fin d)) ≠
        ∫ ω : MultiWienerSpace (Fin d),
          stiffRelaxationProcess T_star T₁ y₀ xbar₀ s ω ∂multiWienerMeasure (Fin d)) := by
  refine ⟨?_, fun s hs hs_ne ↦ ?_⟩
  · have hlaw0 := hasLaw_stiffRelaxationNoise (d := d) hT_pos hT (zero_le : (0 : ℝ≥0) ≤ T₁)
    have h0 : multivariateGaussian (0 : Euc(d))
        ((2 * (T_star - ((0 : ℝ≥0) : ℝ)) * ((0 : ℝ≥0) : ℝ) / T_star) •
          (1 : Matrix (Fin d) (Fin d) ℝ)) = Measure.dirac 0 := by
      simp [multivariateGaussian_zero_right]
    rw [h0] at hlaw0
    have hdirac : stiffRelaxationNoise (d := d) T_star T₁ 0 =ᵐ[multiWienerMeasure (Fin d)] 0 :=
      hlaw0.ae_eq_of_dirac
    filter_upwards [hdirac] with ω hZ0
    have hZ0' : stiffRelaxationNoise (d := d) T_star T₁ 0 ω = 0 := hZ0
    rw [sub_zero, div_self hT_pos.ne', one_smul, hZ0', add_zero]
    exact ⟨by abel, hne.symm⟩
  · have hlaw := hasLaw_stiffRelaxationNoise (d := d) hT_pos hT hs
    have hZ_int : Integrable (stiffRelaxationNoise (d := d) T_star T₁ s)
        (multiWienerMeasure (Fin d)) :=
      hlaw.integrable IsGaussian.integrable_id
    have hZ_mean :
        ∫ ω, stiffRelaxationNoise (d := d) T_star T₁ s ω ∂multiWienerMeasure (Fin d) = 0 := by
      rw [integral_of_hasLaw_multivariateGaussian hlaw]
    have hint1 : ∫ ω, (y₀ + ((T_star - (s : ℝ)) / T_star) • (xbar₀ - y₀) +
        stiffRelaxationNoise T_star T₁ s ω) ∂multiWienerMeasure (Fin d) =
        y₀ + ((T_star - (s : ℝ)) / T_star) • (xbar₀ - y₀) := by
      rw [integral_add (integrable_const _) hZ_int, integral_const, probReal_univ, one_smul,
        hZ_mean, add_zero]
    have hint2 : ∫ ω, stiffRelaxationProcess T_star T₁ y₀ xbar₀ s ω ∂multiWienerMeasure (Fin d) =
        y₀ + ((s : ℝ) / T_star) • (xbar₀ - y₀) := by
      simp_rw [stiffRelaxationProcess_eq_of_le hT hs y₀ xbar₀]
      rw [integral_add (integrable_const _) hZ_int, integral_const, probReal_univ, one_smul,
        hZ_mean, add_zero]
    rw [hint1, hint2]
    intro heq
    have heq' : ((T_star - (s : ℝ)) / T_star - (s : ℝ) / T_star) • (xbar₀ - y₀) = 0 := by
      rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel heq)
    rcases smul_eq_zero.mp heq' with hcoef | hvec
    · apply hs_ne
      field_simp [hT_pos.ne'] at hcoef
      linarith
    · exact hne (sub_eq_zero.mp hvec).symm

end MultiGaussianAndStiffRelaxation

end Papers.arxiv_2501_17054

end
