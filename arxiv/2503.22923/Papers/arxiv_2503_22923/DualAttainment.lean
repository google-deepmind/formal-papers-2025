module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Yang, Yi Zhou, Zhaosong Lu, "Nested
   Stochastic Algorithm for Generalized Sinkhorn distance-Regularized Distributionally Robust
   Optimization", arXiv:2503.22923v2, https://arxiv.org/abs/2503.22923v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.WithDensity
public import Papers.arxiv_2503_22923.DualityWeak

import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.MeasureTheory.OptimalTransport.Disintegration

/-!
# Smooth Dual Selection and Primal Attainment for Generalized Sinkhorn DRO

Measurable dual minimizer selection `dualMinimizer`, optimal conditional density
`dualOptimalDensity`, optimal Markov kernel `dualOptimalKernel`, and strong duality with primal
attainment (`arXiv:2503.22923v2`, Theorem `\ref{thm: dual formulation}`, Eq. `\eqref{dual2}`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_22923.dualMinimizer`: measurable pointwise dual minimizer `η*(ζ)`
  constructed by countable rational infimum/supremum selection.
* `Papers.arxiv_2503_22923.measurable_dualMinimizer`: measurability of `dualMinimizer` in `ζ`.
* `Papers.arxiv_2503_22923.dualOptimalDensity`,
  `Papers.arxiv_2503_22923.dualOptimalKernel`: optimal density weight and Markov kernel `κ*`.
* `Papers.arxiv_2503_22923.isMinOn_dualMinimizer`: global optimality and normalization of
  `dualMinimizer`.
* `Papers.arxiv_2503_22923.isMarkovKernel_dualOptimalKernel`: `IsMarkovKernel` instance for
  `dualOptimalKernel`.
* `Papers.arxiv_2503_22923.sinkhorn_primal_attained_of_smooth`,
  `Papers.arxiv_2503_22923.sinkhorn_primal_attained_of_memLp_two`: primal attainment at
  `Q* = dualOptimalKernel ∘ₘ P` under smoothness and `L²` integrability.

## Source correspondence

From `main.tex` (`arXiv:2503.22923v2`):

* Theorem `\ref{thm: dual formulation}`, Eq. `\eqref{dual2}` (smooth primal attainment):
  `isMinOn_dualMinimizer`, `isMarkovKernel_dualOptimalKernel`,
  `sinkhorn_primal_attained_of_smooth`, `sinkhorn_primal_attained_of_memLp_two`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped ENNReal Topology

namespace Papers.arxiv_2503_22923

section SmoothAttainment

private lemma compProd_const_withDensity_eq {Ω : Type*} [MeasurableSpace Ω] (P ν : Measure Ω)
    [SFinite P] [SFinite ν] {r : Ω → Ω → ℝ} (hm : Measurable (Function.uncurry r))
    (hmk : IsSFiniteKernel ((Kernel.const Ω ν).withDensity fun ζ ξ ↦ ENNReal.ofReal (r ζ ξ))) :
    let κ := (Kernel.const Ω ν).withDensity (fun ζ ξ ↦ ENNReal.ofReal (r ζ ξ))
    P ⊗ₘ κ = (P.prod ν).withDensity (fun p : Ω × Ω ↦ ENNReal.ofReal (r p.1 p.2)) := by
  intro κ
  have hρ : Measurable (Function.uncurry fun ζ ξ ↦ ENNReal.ofReal (r ζ ξ)) :=
    ENNReal.measurable_ofReal.comp hm
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.compProd_apply hS, withDensity_apply _ hS, ← lintegral_indicator hS]
  refine (lintegral_congr fun ζ ↦ ?_).trans
    (lintegral_prod _ (hρ.indicator hS).aemeasurable).symm
  rw [Kernel.withDensity_apply _ hρ ζ, Kernel.const_apply,
    withDensity_apply _ (measurable_prodMk_left hS),
    ← lintegral_indicator (measurable_prodMk_left hS)]
  rfl

/-- Explicit measurable dual minimizer `η*(ζ)` built via countable rational `iInf`/`iSup`. -/
def dualMinimizer {E Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (lam beta : ℝ)
    (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ) (fStarDeriv : ℝ → ℝ) (ζ : Ω) (x : E) : ℝ :=
  let g : ℝ → ℝ := fun η ↦ ∫ ξ, fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) ∂ν
  let u : EReal := ⨅ q : ℚ, if g q < 1 then ((q : ℝ) : EReal) else ⊤
  let v : EReal := ⨆ q : ℚ, if 1 < g q then ((q : ℝ) : EReal) else ⊥
  if u ≠ ⊤ then u.toReal else if v ≠ ⊥ then v.toReal else 0

/-- Definitional unfolding of `dualMinimizer`. -/
theorem dualMinimizer_def {E Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (lam beta : ℝ)
    (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ) (fStarDeriv : ℝ → ℝ) (ζ : Ω) (x : E) :
    dualMinimizer ν lam beta ell c fStarDeriv ζ x =
      let g : ℝ → ℝ := fun η ↦ ∫ ξ, fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) ∂ν
      let u : EReal := ⨅ q : ℚ, if g q < 1 then ((q : ℝ) : EReal) else ⊤
      let v : EReal := ⨆ q : ℚ, if 1 < g q then ((q : ℝ) : EReal) else ⊥
      if u ≠ ⊤ then u.toReal else if v ≠ ⊥ then v.toReal else 0 := by rfl

/-- Measurability of `dualMinimizer` in `ζ`. -/
theorem measurable_dualMinimizer {E Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]
    (lam beta : ℝ) {ell : E → Ω → ℝ} {c : Ω → Ω → ℝ} {fStarDeriv : ℝ → ℝ} {x : E}
    (hm_ell : Measurable (ell x)) (hm_c : Measurable (Function.uncurry c))
    (hm_f : Measurable fStarDeriv) :
    Measurable (fun ζ ↦ dualMinimizer ν lam beta ell c fStarDeriv ζ x) := by
  let g (ζ : Ω) (η : ℝ) := ∫ ξ, fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) ∂ν
  have hg (η : ℝ) : Measurable (fun ζ ↦ g ζ η) := by
    have hm_p : Measurable (fun p : Ω × Ω ↦
        fStarDeriv ((ell x p.2 - lam * c p.1 p.2 - η) / (lam * beta))) :=
      hm_f.comp ((((hm_ell.comp measurable_snd).sub (measurable_const.mul hm_c)).sub
        measurable_const).div_const (lam * beta))
    exact hm_p.stronglyMeasurable.integral_prod_right'.measurable
  have hu : Measurable (fun ζ ↦ ⨅ q : ℚ, if g ζ q < 1 then ((q : ℝ) : EReal) else ⊤) :=
    Measurable.isGLB (fun q : ℚ ↦ Measurable.ite (measurableSet_lt (hg q) measurable_const)
      measurable_const measurable_const) fun _ ↦ isGLB_iInf
  have hv : Measurable (fun ζ ↦ ⨆ q : ℚ, if 1 < g ζ q then ((q : ℝ) : EReal) else ⊥) :=
    Measurable.isLUB (fun q : ℚ ↦ Measurable.ite (measurableSet_lt measurable_const (hg q))
      measurable_const measurable_const) fun _ ↦ isLUB_iSup
  exact Measurable.ite (hu (MeasurableSet.singleton ⊤)).compl hu.ereal_toReal
    (Measurable.ite (hv (MeasurableSet.singleton ⊥)).compl hv.ereal_toReal measurable_const)

/-- Optimal density weight `r*(ζ, ξ) = (f*)'((ℓ(x; ξ) - λ c(ζ, ξ) - η*(ζ))/(λ β))`. -/
def dualOptimalDensity {E Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (lam beta : ℝ)
    (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ) (fStarDeriv : ℝ → ℝ) (x : E) (ζ ξ : Ω) : ℝ :=
  fStarDeriv ((ell x ξ - lam * c ζ ξ - dualMinimizer ν lam beta ell c fStarDeriv ζ x) /
    (lam * beta))

/-- Definitional unfolding of `dualOptimalDensity`. -/
theorem dualOptimalDensity_def {E Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (lam beta : ℝ)
    (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ) (fStarDeriv : ℝ → ℝ) (x : E) (ζ ξ : Ω) :
    dualOptimalDensity ν lam beta ell c fStarDeriv x ζ ξ = fStarDeriv ((ell x ξ - lam * c ζ ξ -
      dualMinimizer ν lam beta ell c fStarDeriv ζ x) / (lam * beta)) := by rfl

/-- Optimal Markov kernel `κ*(ζ) = ν.withDensity (fun ξ ↦ ENNReal.ofReal (r*(ζ, ξ)))`. -/
def dualOptimalKernel {E Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν] (lam beta : ℝ)
    (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ) (fStarDeriv : ℝ → ℝ) (x : E) : Kernel Ω Ω :=
  (Kernel.const Ω ν).withDensity
    fun ζ ξ ↦ ENNReal.ofReal (dualOptimalDensity ν lam beta ell c fStarDeriv x ζ ξ)

/-- Definitional unfolding of `dualOptimalKernel`. -/
theorem dualOptimalKernel_def {E Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν]
    (lam beta : ℝ) (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ) (fStarDeriv : ℝ → ℝ) (x : E) :
    dualOptimalKernel ν lam beta ell c fStarDeriv x = (Kernel.const Ω ν).withDensity
      fun ζ ξ ↦ ENNReal.ofReal (dualOptimalDensity ν lam beta ell c fStarDeriv x ζ ξ) := by rfl

variable {E Ω : Type*} [MeasurableSpace Ω] {P ν : Measure Ω} {lam beta M : ℝ}
  {ell : E → Ω → ℝ} {c : Ω → Ω → ℝ} {f fStar fStarDeriv : ℝ → ℝ}

private lemma dualInnerObj_hasDerivAt (hlam : 0 < lam) (hbeta : 0 < beta)
    (hsm : HasSmoothMonotoneConj M fStar fStarDeriv) (ζ : Ω) (x : E) (η : ℝ)
    (hfS : ∀ η', Integrable (fun ξ ↦ lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η') /
      (lam * beta))) ν)
    (hfD : ∀ η', Integrable (fun ξ ↦ fStarDeriv ((ell x ξ -
      lam * c ζ ξ - η') / (lam * beta))) ν) :
    HasDerivAt (fun η' ↦ dualInnerObj ν lam beta ell c fStar ζ x η')
      (1 - ∫ ξ, fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) ∂ν) η := by
  have hcf := hasSmoothMonotoneConj_iff.1 hsm
  have hlb := mul_pos hlam hbeta
  let F η' ξ := lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η') / (lam * beta))
  let F' η' ξ := -fStarDeriv ((ell x ξ - lam * c ζ ξ - η') / (lam * beta))
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (η - 1) (η + 1)) (F := F)
    (F' := F') (bound := fun ξ ↦ fStarDeriv ((ell x ξ - lam * c ζ ξ - (η - 1)) / (lam * beta)))
    (Ioo_mem_nhds (by linarith) (by linarith)) (Eventually.of_forall fun η' ↦ (hfS η').1)
    (hfS η) (hfD η).neg.1 (Eventually.of_forall fun ξ η' hη' ↦ by
      simp only [F', Real.norm_eq_abs, abs_neg, abs_of_nonneg (hcf.2.2.2.2 _)]
      exact monotone_fStarDeriv hsm (div_le_div_of_nonneg_right (by linarith [hη'.1]) hlb.le))
    (hfD (η - 1)) (Eventually.of_forall fun ξ η' _ ↦ (((hcf.2.2.1 _).comp η' (by
      simpa [sub_eq_add_neg, div_eq_inv_mul] using (((hasDerivAt_id η').const_sub
        (ell x ξ - lam * c ζ ξ)).div_const (lam * beta)))).const_mul (lam * beta)).congr_deriv
      (by dsimp only [F']; field_simp))).2
  refine ((hd.add (hasDerivAt_id η)).congr_of_eventuallyEq (Eventually.of_forall fun η' ↦ by
    dsimp only [Pi.add_apply, id_eq, F]
    rw [dualInnerObj_def])).congr_deriv ?_
  rw [show (∫ ξ, F' η ξ ∂ν) = -(∫ ξ, fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))
    ∂ν) from integral_neg _]
  ring

private lemma rational_antitone_root {g : ℝ → ℝ} (hg : Antitone g) (hc : Continuous g)
    {ηStar : ℝ} (hη : g ηStar = 1) :
    let u : EReal := ⨅ q : ℚ, if g q < 1 then ((q : ℝ) : EReal) else ⊤
    let v : EReal := ⨆ q : ℚ, if 1 < g q then ((q : ℝ) : EReal) else ⊥
    g (if u ≠ ⊤ then u.toReal else if v ≠ ⊥ then v.toReal else 0) = 1 := by
  intro u v
  have hcl {S : Set ℝ} (hS : IsClosed S) (hq : ∀ q : ℚ, g q ∈ S) η : g η ∈ S :=
    ((hS.preimage hc).closure_subset_iff (s := Set.range ((↑) : ℚ → ℝ))).mpr
      (by rintro _ ⟨q, rfl⟩; exact hq q)
      (by rw [(Rat.denseRange_cast (𝕜 := ℝ)).closure_range]; trivial)
  have hu_all (hu : u = ⊤) : ∀ η, 1 ≤ g η := hcl isClosed_Ici fun q ↦ by
    by_contra hlt
    apply EReal.coe_ne_top (q : ℝ)
    rw [← top_le_iff, ← hu]
    exact (iInf_le _ q).trans_eq (ite_eq_left (not_le.mp hlt))
  split_ifs with hu hv
  · have hu_bot : u ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot ηStar) (le_iInf fun q : ℚ ↦ by
      split_ifs with hq
      · exact EReal.coe_le_coe_iff.mpr (le_of_not_gt fun h ↦ by linarith [hg h.le])
      · exact le_top)
    have hu_coe : (u.toReal : EReal) = u := EReal.coe_toReal hu hu_bot
    refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) (le_of_not_gt fun hlt ↦ ?_)
    · obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp ((isOpen_Ioi.preimage hc).mem_nhds hgt)
      have hlt_u : u < ((u.toReal + δ : ℝ) : EReal) := by
        nth_rw 1 [← hu_coe]
        exact EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hδ)
      rw [iInf_lt_iff] at hlt_u
      obtain ⟨q, hq⟩ := hlt_u
      split_ifs at hq with hq1
      · have hqu : u.toReal ≤ (q : ℝ) := by
          rw [← EReal.coe_le_coe_iff, hu_coe]
          exact (iInf_le _ q).trans_eq (ite_eq_left hq1)
        have h1 : 1 < g q := hb (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hqu)]
          linarith [EReal.coe_lt_coe_iff.mp hq])
        linarith
      · exact absurd hq (not_lt_of_ge le_top)
    · obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp ((isOpen_Iio.preimage hc).mem_nhds hlt)
      obtain ⟨q, _, hq2⟩ := exists_rat_btwn (sub_lt_self u.toReal hδ)
      have hle : u ≤ ((q : ℝ) : EReal) := (iInf_le _ q).trans_eq (ite_eq_left (hb (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hq2)]
        linarith)))
      rw [← hu_coe, EReal.coe_le_coe_iff] at hle
      linarith
  · have hv_top : v ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top ηStar) (iSup_le fun q : ℚ ↦ by
      split_ifs with hq
      · exact EReal.coe_le_coe_iff.mpr (le_of_not_gt fun h ↦ by linarith [hg h.le])
      · exact bot_le)
    have hv_coe : (v.toReal : EReal) = v := EReal.coe_toReal hv_top hv
    refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) (hu_all (not_ne_iff.mp hu) _)
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp ((isOpen_Ioi.preimage hc).mem_nhds hgt)
    obtain ⟨q, hq1, _⟩ := exists_rat_btwn (lt_add_of_pos_right v.toReal hδ)
    have hle : ((q : ℝ) : EReal) ≤ v := (le_iSup _ q).trans' (ite_eq_left (hb (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]
      linarith))).symm.le
    rw [← hv_coe, EReal.coe_le_coe_iff] at hle
    linarith
  · exact le_antisymm (hcl isClosed_Iic (fun q ↦ by
      by_contra hlt
      apply EReal.coe_ne_bot (q : ℝ)
      rw [← le_bot_iff, ← not_ne_iff.mp hv]
      exact (le_iSup _ q).trans' (ite_eq_left (not_le.mp hlt)).symm.le) 0)
      (hu_all (not_ne_iff.mp hu) 0)

/-- Global optimality of `dualMinimizer` for `dualInnerObj` whenever a minimizer exists. -/
theorem isMinOn_dualMinimizer [IsProbabilityMeasure ν] (hlam : 0 < lam) (hbeta : 0 < beta)
    (hsm : HasSmoothMonotoneConj M fStar fStarDeriv) {ζ : Ω} {x : E}
    (hfStar : ∀ η, Integrable (fun ξ ↦
      lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν)
    (hfDeriv : ∀ η, Integrable (fun ξ ↦
      fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν)
    (hex : ∃ ηStar, IsMinOn (dualInnerObj ν lam beta ell c fStar ζ x) univ ηStar) :
    IsMinOn (dualInnerObj ν lam beta ell c fStar ζ x) univ
        (dualMinimizer ν lam beta ell c fStarDeriv ζ x) ∧
      ∫ ξ, fStarDeriv ((ell x ξ - lam * c ζ ξ -
        dualMinimizer ν lam beta ell c fStarDeriv ζ x) / (lam * beta)) ∂ν = 1 := by
  have hcf := hasSmoothMonotoneConj_iff.1 hsm
  have hlb := mul_pos hlam hbeta
  let g η := ∫ ξ, fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) ∂ν
  have hg_anti : Antitone g := fun _ _ hη ↦ integral_mono (hfDeriv _) (hfDeriv _)
    fun ξ ↦ monotone_fStarDeriv hsm (div_le_div_of_nonneg_right (by linarith) hlb.le)
  have hg_cont : Continuous g := (LipschitzWith.of_dist_le_mul
    (K := ⟨M / (lam * beta), div_nonneg hcf.1.le hlb.le⟩) fun η η₀ ↦ by
      rw [Real.dist_eq, ← integral_sub (hfDeriv η) (hfDeriv η₀)]
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ((integral_mono
        ((hfDeriv η).sub (hfDeriv η₀)).norm (integrable_const (M / (lam * beta) * |η - η₀|))
        fun ξ ↦ ?_).trans_eq (by simp [probReal_univ]; rfl))
      have hM := hcf.2.2.2.1 ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))
        ((ell x ξ - lam * c ζ ξ - η₀) / (lam * beta))
      rw [show (ell x ξ - lam * c ζ ξ - η) / (lam * beta) - (ell x ξ - lam * c ζ ξ - η₀) /
        (lam * beta) = -(η - η₀) / (lam * beta) by ring, abs_div, abs_neg, abs_of_pos hlb,
        mul_div_assoc', ← div_mul_eq_mul_div] at hM
      exact (Real.norm_eq_abs _).trans_le hM).continuous
  obtain ⟨ηStar, hηStar⟩ := hex
  have hd η : HasDerivAt (dualInnerObj ν lam beta ell c fStar ζ x) (1 - g η) η :=
    dualInnerObj_hasDerivAt hlam hbeta hsm ζ x η hfStar hfDeriv
  have hg_star : g ηStar = 1 := by
    have h0 := (hηStar.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero (hd ηStar)
    linarith
  have hg_sel : g (dualMinimizer ν lam beta ell c fStarDeriv ζ x) = 1 := by
    rw [dualMinimizer_def]
    exact rational_antitone_root hg_anti hg_cont hg_star
  exact ⟨isMinOn_univ_of_deriv (hd _).continuousAt
    (fun η _ ↦ (hd η).differentiableAt.differentiableWithinAt)
    (fun η _ ↦ (hd η).differentiableAt.differentiableWithinAt)
    (fun η hη ↦ by rw [(hd η).deriv]; linarith [hg_anti hη.le])
    (fun η hη ↦ by rw [(hd η).deriv]; linarith [hg_anti hη.le]), hg_sel⟩

private lemma measurable_fStarDeriv_of_smooth (hsm : HasSmoothMonotoneConj M fStar fStarDeriv) :
    Measurable fStarDeriv := (LipschitzWith.of_dist_le_mul
  (K := ⟨M, (hasSmoothMonotoneConj_iff.1 hsm).1.le⟩) fun u v ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    exact (hasSmoothMonotoneConj_iff.1 hsm).2.2.2.1 u v).continuous.measurable

private lemma measurable_dualOptimalDensity (ν : Measure Ω) [SFinite ν] (lam beta : ℝ) {x : E}
    (hm_ell : Measurable (ell x)) (hm_c : Measurable (Function.uncurry c))
    (hm_f : Measurable fStarDeriv) :
    Measurable (Function.uncurry (dualOptimalDensity ν lam beta ell c fStarDeriv x)) :=
  hm_f.comp (((((hm_ell.comp measurable_snd).sub (measurable_const.mul hm_c)).sub
    ((measurable_dualMinimizer lam beta hm_ell hm_c hm_f).comp measurable_fst)).div_const _))

/-- Under smoothness and inner attainment, `dualOptimalKernel` is a Markov kernel. -/
theorem isMarkovKernel_dualOptimalKernel [IsProbabilityMeasure ν] (hlam : 0 < lam)
    (hbeta : 0 < beta) {x : E} (hsm : HasSmoothMonotoneConj M fStar fStarDeriv)
    (hm_ell : Measurable (ell x)) (hm_c : Measurable (Function.uncurry c))
    (hfStar : ∀ ζ η, Integrable (fun ξ ↦
      lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν)
    (hfDeriv : ∀ ζ η, Integrable (fun ξ ↦
      fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν)
    (hex : ∀ ζ, ∃ ηStar, IsMinOn (dualInnerObj ν lam beta ell c fStar ζ x) univ ηStar) :
    IsMarkovKernel (dualOptimalKernel ν lam beta ell c fStarDeriv x) := ⟨fun ζ ↦ by
  have hρ_m : Measurable (Function.uncurry fun ζ ξ ↦
      ENNReal.ofReal (dualOptimalDensity ν lam beta ell c fStarDeriv x ζ ξ)) :=
    ENNReal.measurable_ofReal.comp (measurable_dualOptimalDensity ν lam beta hm_ell hm_c
      (measurable_fStarDeriv_of_smooth hsm))
  rw [dualOptimalKernel_def, Kernel.withDensity_apply _ hρ_m ζ, Kernel.const_apply]
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  dsimp only [dualOptimalDensity]
  rw [← ofReal_integral_eq_lintegral_ofReal (hfDeriv ζ _) (ae_of_all _ fun _ ↦
    (hasSmoothMonotoneConj_iff.1 hsm).2.2.2.2 _),
    (isMinOn_dualMinimizer hlam hbeta hsm (hfStar ζ) (hfDeriv ζ) (hex ζ)).2, ENNReal.ofReal_one]⟩

private lemma fenchelMoreau_eq_of_smooth (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) (hconj : ∀ v, fenchelConjNonneg f v = (fStar v : EReal))
    (hsm : HasSmoothMonotoneConj M fStar fStarDeriv) (v : ℝ) :
    v * fStarDeriv v - f (fStarDeriv v) = fStar v := by
  have hcf := hasSmoothMonotoneConj_iff.1 hsm
  have hcvx : Convex ℝ {p : ℝ × ℝ | nonnegExt f p.1 ≤ p.2} := fun ⟨x₁, _⟩ h₁ ⟨x₂, _⟩ h₂ a b ha hb
      hab ↦ by
    have hx₁ : 0 ≤ x₁ := by_contra fun h ↦ by simp [nonnegExt_of_neg f (not_le.mp h)] at h₁
    have hx₂ : 0 ≤ x₂ := by_contra fun h ↦ by simp [nonnegExt_of_neg f (not_le.mp h)] at h₂
    simp only [Set.mem_ofPred_eq, nonnegExt_of_nonneg f hx₁, nonnegExt_of_nonneg f hx₂,
      EReal.coe_le_coe_iff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      nonnegExt_of_nonneg f (add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hx₂))] at h₁ h₂ ⊢
    exact (hf.2 hx₁ hx₂ ha hb hab).trans (by dsimp [smul_eq_mul]; nlinarith)
  have hlsc : LowerSemicontinuous (nonnegExt f) := lowerSemicontinuous_iff_isClosed_preimage.mpr
    fun y ↦ by induction y using EReal.rec with
    | bot => convert isClosed_empty; ext t; rcases le_or_gt 0 t with ht | ht <;> simp [ht]
    | top => convert isClosed_univ; ext t; simp
    | coe a =>
      rw [show nonnegExt f ⁻¹' Set.Iic (a : EReal) = Set.Ici 0 ∩ f ⁻¹' Set.Iic a from by
        ext t; rcases le_or_gt 0 t with ht | ht <;> simp [ht]]
      exact (continuousOn_Ici_of_convexOn hf hf0).preimage_isClosed_of_isClosed isClosed_Ici
        isClosed_Iic
  have hfm := congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hcvx hlsc
    fun t ↦ by rcases le_or_gt 0 t with ht | ht <;> simp [ht]) (fStarDeriv v)
  rw [show fenchelConjugate (innerₗ ℝ) (nonnegExt f) = fun w ↦ (fStar w : EReal) from
    funext fun w ↦ by rw [← fenchelConjNonneg_def, hconj w],
    nonnegExt_of_nonneg f (hcf.2.2.2.2 v), fenchelConjugate_apply] at hfm
  have hge : f (fStarDeriv v) ≤ fStarDeriv v * v - fStar v := by
    rw [← EReal.coe_le_coe_iff, ← hfm]
    refine iSup_le fun w ↦ ?_
    rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hfd : HasFDerivAt fStar (innerSL ℝ (fStarDeriv v)) v := by
      convert (hcf.2.2.1 v).hasFDerivAt using 1
      ext
      simp [mul_comm]
    have hle := hcf.2.1.add_inner_le_of_hasFDerivAt hfd w
    simp only [RCLike.inner_apply, conj_trivial] at hle
    linarith
  exact le_antisymm (fenchelYoung_of_conj hconj (hcf.2.2.2.2 v)) (by linarith)

/-- Smooth primal attainment: `Q* = dualOptimalKernel ∘ₘ P` attains `sinkhornPrimalValue` and
`dualOuterObj`. -/
theorem sinkhorn_primal_attained_of_smooth [StandardBorelSpace Ω] [Nonempty Ω]
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (hlam : 0 < lam) (hbeta : 0 < beta)
    {x : E} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hconj : ∀ v, fenchelConjNonneg f v = (fStar v : EReal))
    (hsm : HasSmoothMonotoneConj M fStar fStarDeriv) (hm_ell : Measurable (ell x))
    (hm_c : Measurable (Function.uncurry c)) (hfStar : ∀ ζ η, Integrable (fun ξ ↦
      lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν)
    (hfDeriv : ∀ ζ η, Integrable (fun ξ ↦ fStarDeriv ((ell x ξ - lam * c ζ ξ - η) /
      (lam * beta))) ν)
    (hex : ∀ ζ, ∃ ηStar, IsMinOn (dualInnerObj ν lam beta ell c fStar ζ x) univ ηStar)
    (hdualInt : Integrable (fun ζ ↦ dualPsi ν lam beta ell c fStar ζ x) P)
    (hell_γ : Integrable (fun p : Ω × Ω ↦ ell x p.2) (P ⊗ₘ dualOptimalKernel ν lam beta ell c
      fStarDeriv x))
    (hc_γ : Integrable (Function.uncurry c) (P ⊗ₘ dualOptimalKernel ν lam beta
      ell c fStarDeriv x)) :
    let κ := dualOptimalKernel ν lam beta ell c fStarDeriv x
    let Q := κ ∘ₘ P
    IsProbabilityMeasure Q ∧ Q ≪ ν ∧ Integrable (fun ξ ↦ ell x ξ) Q ∧
      generalizedSinkhornDist P Q ν beta c f < ⊤ ∧ sinkhornPrimalObj P ν lam beta ell c f x Q =
        (dualOuterObj P ν lam beta ell c fStar x : EReal) ∧
      sinkhornPrimalValue P ν lam beta ell c f x =
        (dualOuterObj P ν lam beta ell c fStar x : EReal) := by
  intro κ Q
  have hcf := hasSmoothMonotoneConj_iff.1 hsm
  have hlb := mul_pos hlam hbeta
  let r := dualOptimalDensity ν lam beta ell c fStarDeriv x
  let ηs ζ := dualMinimizer ν lam beta ell c fStarDeriv ζ x
  have hm_r := measurable_dualOptimalDensity ν lam beta hm_ell hm_c
    (measurable_fStarDeriv_of_smooth hsm)
  have hρ_m : Measurable (Function.uncurry fun ζ ξ ↦ ENNReal.ofReal (r ζ ξ)) :=
    ENNReal.measurable_ofReal.comp hm_r
  have hκ_mk : IsMarkovKernel κ :=
    isMarkovKernel_dualOptimalKernel hlam hbeta hsm hm_ell hm_c hfStar hfDeriv hex
  have hκ_apply ζ : κ ζ = ν.withDensity (fun ξ ↦ ENNReal.ofReal (r ζ ξ)) := by
    dsimp only [κ]
    rw [dualOptimalKernel_def, Kernel.withDensity_apply _ hρ_m ζ, Kernel.const_apply]
  have hQ_ac : Q ≪ ν := fun s hs ↦ nonpos_iff_eq_zero.mp
    ((measure_mono (subset_toMeasurable ν s)).trans_eq (by
      rw [Measure.bind_apply (measurableSet_toMeasurable ν s) (Kernel.aemeasurable κ)]
      simp [fun ζ ↦ (hκ_apply ζ ▸ withDensity_absolutelyContinuous _ _)
        (measure_toMeasurable s ▸ hs)]))
  have hell_Q : Integrable (fun ξ ↦ ell x ξ) Q :=
    (Measure.integrable_compProd_snd_iff hm_ell.aestronglyMeasurable).mp hell_γ
  have hh_γ : Integrable (fun p : Ω × Ω ↦ ell x p.2 - lam * c p.1 p.2) (P ⊗ₘ κ) :=
    hell_γ.sub ((hc_γ : Integrable (fun p : Ω × Ω ↦ c p.1 p.2) (P ⊗ₘ κ)).const_mul lam)
  have hκ_div_eq : ∀ᵐ ζ ∂P, fDiv f (κ ζ) ν < ⊤ ∧ (∫ ξ, (ell x ξ - lam * c ζ ξ) ∂(κ ζ)) -
      lam * beta * (fDiv f (κ ζ) ν).toReal = dualPsi ν lam beta ell c fStar ζ x := by
    filter_upwards [hh_γ.ae_of_compProd] with ζ hζ_h
    have hrζ_m : Measurable (r ζ) := hm_r.comp measurable_prodMk_left
    have hiff := withDensity_ofReal_integrable_iff (ν := ν) (g := fun ξ ↦ ell x ξ - lam * c ζ ξ)
      hrζ_m (fun _ ↦ hcf.2.2.2.2 _)
    have hrh_int := hiff.1.mp (hκ_apply ζ ▸ hζ_h)
    obtain ⟨hmin_ζ, hr_int⟩ := isMinOn_dualMinimizer hlam hbeta hsm (hfStar ζ) (hfDeriv ζ) (hex ζ)
    have hfm ξ : r ζ ξ * (ell x ξ - lam * c ζ ξ) - lam * beta * f (r ζ ξ) =
        lam * beta * fStar ((ell x ξ - lam * c ζ ξ - ηs ζ) / (lam * beta)) + ηs ζ * r ζ ξ := by
      have hmul := congrArg (lam * beta * ·) (fenchelMoreau_eq_of_smooth hf hf0 hconj hsm
        ((ell x ξ - lam * c ζ ξ - ηs ζ) / (lam * beta)))
      rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hlb.ne'] at hmul
      dsimp [r, dualOptimalDensity]
      linarith
    have hfr_int : Integrable (fun ξ ↦ f (r ζ ξ)) ν :=
      (((hrh_int.sub ((hfDeriv ζ (ηs ζ)).const_mul (ηs ζ))).sub (hfStar ζ (ηs ζ))).const_mul
        (lam * beta)⁻¹).congr (ae_of_all _ fun ξ ↦ by
          have := hfm ξ
          dsimp only [Pi.sub_apply, r, dualOptimalDensity, ηs] at this ⊢
          rw [← inv_mul_cancel_left₀ hlb.ne' (f _)]
          congr 1
          linarith)
    obtain ⟨_, _, hfDiv_lt, hfDiv_val⟩ := withDensity_ofReal_fDiv hf hf1 hf0 hrζ_m
      (fun _ ↦ hcf.2.2.2.2 _) (hfDeriv ζ (ηs ζ)) hr_int hfr_int
    rw [← hκ_apply ζ] at hfDiv_lt hfDiv_val
    refine ⟨hfDiv_lt, ?_⟩
    rw [hκ_apply ζ, hiff.2, ← hκ_apply ζ, hfDiv_val, ← integral_const_mul, ← integral_sub hrh_int
      (hfr_int.const_mul (lam * beta)), integral_congr_ae (ae_of_all _ hfm)]
    dsimp only [r, dualOptimalDensity]
    rw [integral_add (hfStar ζ (ηs ζ)) ((hfDeriv ζ (ηs ζ)).const_mul (ηs ζ)),
      integral_const_mul (ηs ζ)]
    dsimp only [ηs] at hr_int ⊢
    rw [hr_int, mul_one, ← dualInnerObj_def, ← dualPsi_eq_of_isMinOn hmin_ζ]
  have hint_M : Integrable (fun ζ ↦ ∫ ξ, ell x ξ - lam * c ζ ξ ∂(κ ζ)) P := hh_γ.integral_compProd
  let d ζ := ((∫ ξ, ell x ξ - lam * c ζ ξ ∂(κ ζ)) - dualPsi ν lam beta ell c fStar ζ x) /
    (lam * beta)
  have hd_ae : ∀ᵐ ζ ∂P, fDiv f (κ ζ) ν = ENNReal.ofReal (d ζ) ∧ 0 ≤ d ζ :=
    hκ_div_eq.mono fun ζ ⟨h1, _⟩ ↦ by
      have hto : (fDiv f (κ ζ) ν).toReal = d ζ := by
        dsimp [d]
        rw [eq_div_iff hlb.ne']
        linarith
      exact ⟨by rw [← hto, ENNReal.ofReal_toReal h1.ne], hto ▸ ENNReal.toReal_nonneg⟩
  obtain ⟨hfDiv_lt, hfDiv_toReal⟩ := fDiv_compProd_of_ae_ofReal κ
    (hf.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0))
    ((hint_M.sub hdualInt).div_const (lam * beta))
    (hd_ae.mono fun _ h ↦ h.2) (hd_ae.mono fun _ h ↦ h.1)
  have hlb_eq : dualOuterObj P ν lam beta ell c fStar x ≤ (∫ ξ, ell x ξ ∂Q) -
      lam * (∫ p, c p.1 p.2 ∂(P ⊗ₘ κ)) - lam * beta * (fDiv f (P ⊗ₘ κ) (P.prod ν)).toReal := by
    rw [hfDiv_toReal, integral_div]
    simp only [Pi.sub_apply]
    rw [integral_sub hint_M hdualInt, integral_compProd_ell_sub_cost κ lam hell_Q hc_γ,
      ← dualOuterObj_def, mul_div_cancel₀ _ hlb.ne']
    linarith
  obtain ⟨hdist_lt, hobj_ge⟩ := sinkhornPrimalObj_ge_of_compProd hlam κ hc_γ hfDiv_lt hlb_eq
  have hQ_prob := (isCoupling_compProd P κ).isProbabilityMeasure_right
  have hval_ge : sinkhornPrimalObj P ν lam beta ell c f x Q ≤
      sinkhornPrimalValue P ν lam beta ell c f x := by
    rw [sinkhornPrimalValue_def]
    exact le_sSup ⟨Q, hQ_prob, hQ_ac, hell_Q, hdist_lt, rfl⟩
  have hval_le := sinkhornPrimalValue_le_dualOuterObj hlam hbeta hf hf1 hf0 hconj hfStar hdualInt
  exact ⟨hQ_prob, hQ_ac, hell_Q, hdist_lt, le_antisymm (hval_ge.trans hval_le) hobj_ge,
    le_antisymm hval_le (hobj_ge.trans hval_ge)⟩

/-- Smooth primal attainment under `L²` integrability of `ell`, `c`, and `dualMinimizer`. -/
theorem sinkhorn_primal_attained_of_memLp_two [StandardBorelSpace Ω] [Nonempty Ω]
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (hlam : 0 < lam) (hbeta : 0 < beta)
    {x : E} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hconj : ∀ v, fenchelConjNonneg f v = (fStar v : EReal))
    (hsm : HasSmoothMonotoneConj M fStar fStarDeriv) (hm_ell : Measurable (ell x))
    (hm_c : Measurable (Function.uncurry c)) (hfStar : ∀ ζ η, Integrable (fun ξ ↦
      lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν)
    (hfDeriv : ∀ ζ η, Integrable (fun ξ ↦ fStarDeriv ((ell x ξ - lam * c ζ ξ - η) /
      (lam * beta))) ν)
    (hex : ∀ ζ, ∃ ηStar, IsMinOn (dualInnerObj ν lam beta ell c fStar ζ x) univ ηStar)
    (hdualInt : Integrable (fun ζ ↦ dualPsi ν lam beta ell c fStar ζ x) P)
    (hell_L2 : MemLp (ell x) 2 ν) (hc_L2 : MemLp (Function.uncurry c) 2 (P.prod ν))
    (hη_L2 : MemLp (fun ζ ↦ dualMinimizer ν lam beta ell c fStarDeriv ζ x) 2 P) :
    let κ := dualOptimalKernel ν lam beta ell c fStarDeriv x
    let Q := κ ∘ₘ P
    IsProbabilityMeasure Q ∧ Q ≪ ν ∧ Integrable (fun ξ ↦ ell x ξ) Q ∧
      generalizedSinkhornDist P Q ν beta c f < ⊤ ∧ sinkhornPrimalObj P ν lam beta ell c f x Q =
        (dualOuterObj P ν lam beta ell c fStar x : EReal) ∧
      sinkhornPrimalValue P ν lam beta ell c f x =
        (dualOuterObj P ν lam beta ell c fStar x : EReal) := by
  intro κ Q
  have hcf := hasSmoothMonotoneConj_iff.1 hsm
  have hlb := mul_pos hlam hbeta
  have hm_r := measurable_dualOptimalDensity ν lam beta hm_ell hm_c
    (measurable_fStarDeriv_of_smooth hsm)
  have hκ_mk : IsMarkovKernel κ :=
    isMarkovKernel_dualOptimalKernel hlam hbeta hsm hm_ell hm_c hfStar hfDeriv hex
  have hγ_eq : P ⊗ₘ κ = (P.prod ν).withDensity (fun p : Ω × Ω ↦
      ENNReal.ofReal (dualOptimalDensity ν lam beta ell c fStarDeriv x p.1 p.2)) := by
    have hκ_sf : IsSFiniteKernel ((Kernel.const Ω ν).withDensity fun ζ ξ ↦
        ENNReal.ofReal (dualOptimalDensity ν lam beta ell c fStarDeriv x ζ ξ)) := by
      rw [← dualOptimalKernel_def]
      infer_instance
    simpa [κ, dualOptimalKernel_def] using compProd_const_withDensity_eq P ν hm_r hκ_sf
  have hell_prod : MemLp (fun p : Ω × Ω ↦ ell x p.2) 2 (P.prod ν) := hell_L2.comp_snd P
  have hr_L2 : MemLp (fun p : Ω × Ω ↦
      dualOptimalDensity ν lam beta ell c fStarDeriv x p.1 p.2) 2 (P.prod ν) :=
    ((memLp_const (fStarDeriv 0)).add ((((hell_prod.sub (hc_L2.const_mul lam)).sub
      (hη_L2.comp_fst ν)).abs).const_mul (M / (lam * beta)))).mono' hm_r.aestronglyMeasurable
      (ae_of_all _ fun ⟨ζ, ξ⟩ ↦ by
        dsimp only [dualOptimalDensity, Pi.add_apply, Pi.sub_apply, Pi.abs_apply,
          Function.uncurry]
        rw [Real.norm_of_nonneg (hcf.2.2.2.2 _)]
        have hM := (abs_sub_abs_le_abs_sub _ (fStarDeriv 0)).trans (hcf.2.2.2.1 ((ell x ξ -
          lam * c ζ ξ - dualMinimizer ν lam beta ell c fStarDeriv ζ x) / (lam * beta)) 0)
        rw [sub_zero, abs_div, abs_of_pos hlb, abs_of_nonneg (hcf.2.2.2.2 0),
          abs_of_nonneg (hcf.2.2.2.2 _), mul_div_assoc', ← div_mul_eq_mul_div] at hM
        linarith)
  exact sinkhorn_primal_attained_of_smooth hlam hbeta hf hf1 hf0 hconj hsm hm_ell hm_c hfStar
    hfDeriv hex hdualInt
    (hγ_eq ▸ (withDensity_ofReal_integrable_iff (ν := P.prod ν) (g := fun p : Ω × Ω ↦ ell x p.2)
      hm_r (fun _ ↦ hcf.2.2.2.2 _)).1.mpr (hr_L2.integrable_mul hell_prod))
    (hγ_eq ▸ (withDensity_ofReal_integrable_iff (ν := P.prod ν) (g := Function.uncurry c)
      hm_r (fun _ ↦ hcf.2.2.2.2 _)).1.mpr (hr_L2.integrable_mul hc_L2))

end SmoothAttainment

end Papers.arxiv_2503_22923
