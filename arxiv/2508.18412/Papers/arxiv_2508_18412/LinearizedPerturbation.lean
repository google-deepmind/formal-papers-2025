module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingcheng Lu, Li Wang, Jeff Calder,
   "Controlling instability in the Vlasov-Poisson system through moment-based optimization",
   arXiv:2508.18412, https://arxiv.org/abs/2508.18412v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_18412.LinearizedVP
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Linearized Vlasov–Poisson and Truncated Kinetic Density Perturbation Formulas

This module derives the exact Fourier–Laplace density perturbation formulas for the linearized
Vlasov–Poisson system (`eq:vp linearized perturb`) and the linearized truncated kinetic system
(`eq:truncated kinetic linearized perturb`) from `isLinearizedVPSol` and
`isLinearizedTruncatedKineticSol` (`main_v1.tex`, lines 203, 640–663, 840 of `arXiv:2508.18412v1`),
both on the whole real line and on periodic spatial intervals $[a, b]$, proven under standard Lean
axioms. Joint non-vacuity witnesses live in
`Papers.arxiv_2508_18412.LinearizedPerturbationWitnesses`.

## Main declarations

- `Papers.arxiv_2508_18412.vp_linearized_perturb_of_pde`: derives `eq:vp linearized perturb`
  directly from `isLinearizedVPSol` on $\mathbb{R}$.
- `Papers.arxiv_2508_18412.truncated_kinetic_linearized_perturb_of_pde`: derives
  `eq:truncated kinetic linearized perturb` directly from `isLinearizedTruncatedKineticSol` on
  $\mathbb{R}$.
- `Papers.arxiv_2508_18412.vp_linearized_perturb_of_pde_periodic`: periodic counterpart of
  `vp_linearized_perturb_of_pde` on $(a, b]$.
- `Papers.arxiv_2508_18412.truncated_kinetic_linearized_perturb_of_pde_periodic`: periodic
  counterpart of `truncated_kinetic_linearized_perturb_of_pde` on $(a, b]$.

## Source correspondence

- Linearized Vlasov–Poisson density perturbation (`eq:vp linearized perturb`,
  `main_v1.tex:641–643`): `vp_linearized_perturb_of_pde`, `vp_linearized_perturb_of_pde_periodic`.
- Linearized truncated kinetic density perturbation (`eq:truncated kinetic linearized perturb`,
  `main_v1.tex:654–659`): `truncated_kinetic_linearized_perturb_of_pde`,
  `truncated_kinetic_linearized_perturb_of_pde_periodic`.
-/

public section

namespace Papers.arxiv_2508_18412

open MeasureTheory Filter Topology Real Complex

private lemma integrable_truncatedEquilibrium (N : ℕ) (mbar : ℕ → ℝ) :
    Integrable (truncatedEquilibrium N mbar) volume := by
  have hrew : truncatedEquilibrium N mbar =
      fun v ↦ ∑ n ∈ Finset.range N, mbar n * hermiteBasisFn n v :=
    funext (truncatedEquilibrium_def N mbar)
  rw [hrew]
  exact MeasureTheory.integrable_finsetSum (Finset.range N) fun n _ ↦
    (integrable_hermiteBasisFn n).const_mul _

private lemma differentiable_truncatedEquilibrium (N : ℕ) (mbar : ℕ → ℝ) :
    Differentiable ℝ (truncatedEquilibrium N mbar) := by
  intro v
  have hrew : truncatedEquilibrium N mbar =
      fun u ↦ ∑ n ∈ Finset.range N, mbar n * hermiteBasisFn n u :=
    funext (truncatedEquilibrium_def N mbar)
  rw [hrew]
  exact DifferentiableAt.fun_sum fun n _ ↦
    (differentiable_hermiteBasisFn n v).const_mul (mbar n)

private lemma integrable_deriv_truncatedEquilibrium (N : ℕ) (mbar : ℕ → ℝ) :
    Integrable (deriv (truncatedEquilibrium N mbar)) volume := by
  have hrew : deriv (truncatedEquilibrium N mbar) =
      fun v ↦ ∑ n ∈ Finset.range N,
        mbar n * (-Real.sqrt ((n : ℝ) + 1) * hermiteBasisFn (n + 1) v) := by
    ext v
    have hsum : truncatedEquilibrium N mbar =
        fun u ↦ ∑ n ∈ Finset.range N, mbar n * hermiteBasisFn n u :=
      funext (truncatedEquilibrium_def N mbar)
    rw [hsum]
    have hd : HasDerivAt (fun u ↦ ∑ n ∈ Finset.range N, mbar n * hermiteBasisFn n u)
        (∑ n ∈ Finset.range N,
          mbar n * (-Real.sqrt ((n : ℝ) + 1) * hermiteBasisFn (n + 1) v)) v :=
      HasDerivAt.fun_sum fun n _ ↦ (hasDerivAt_hermiteBasisFn n v).const_mul (mbar n)
    exact hd.deriv
  rw [hrew]
  exact MeasureTheory.integrable_finsetSum (Finset.range N) fun n _ ↦
    ((integrable_hermiteBasisFn (n + 1)).const_mul _).const_mul _

private lemma integrableOn_ofReal_mul_fourier_exp (s : Set ℝ) {f : ℝ → ℝ}
    (hf : IntegrableOn f s) (ξ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (f x : ℂ) * Complex.exp (-Complex.I * ξ * x)) s := by
  refine (Complex.ofRealCLM.integrable_comp hf).norm.mono' ?_
    (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact (Complex.ofRealCLM.integrable_comp hf).aestronglyMeasurable.mul
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * ξ * x)).aestronglyMeasurable
  · have harg : ‖Complex.exp (-Complex.I * ↑ξ * ↑x)‖ = 1 := by rw [Complex.norm_exp]; simp
    rw [norm_mul, harg, mul_one]
    exact le_rfl

private lemma hasDerivAt_spaceFourierOn {s : Set ℝ} (hs_meas : MeasurableSet s)
    {F : ℝ → ℝ → ℝ} (ξ t : ℝ)
    (hF_x_int : ∀ r : ℝ, IntegrableOn (fun x ↦ F x r) s)
    (hF_t_diff : ∀ x ∈ s, Differentiable ℝ (fun r ↦ F x r))
    (hFt_x_int : IntegrableOn (fun x ↦ deriv (fun r ↦ F x r) t) s)
    (hdom : ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound s ∧
      ∀ x ∈ s, ∀ r ∈ Metric.ball t ε, |deriv (fun r' ↦ F x r') r| ≤ bound x) :
    HasDerivAt (fun r ↦ spaceFourierOn s (fun x ↦ (F x r : ℂ)) ξ)
      (spaceFourierOn s (fun x ↦ ((deriv (fun r' ↦ F x r') t : ℝ) : ℂ)) ξ) t := by
  obtain ⟨ε, hε, bound, hbound_int, hbound⟩ := hdom
  let μs : Measure ℝ := volume.restrict s
  let G : ℝ → ℝ → ℂ := fun r x ↦ (F x r : ℂ) * Complex.exp (-Complex.I * ξ * x)
  let G' : ℝ → ℝ → ℂ := fun r x ↦ ((deriv (fun r' ↦ F x r') r : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ξ * x)
  have hG_meas : ∀ᶠ r in nhds t, AEStronglyMeasurable (G r) μs := by
    refine Filter.Eventually.of_forall fun r ↦ ?_
    exact (Complex.ofRealCLM.integrable_comp (hF_x_int r)).aestronglyMeasurable.mul
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * ξ * x)).aestronglyMeasurable
  have hG_int : Integrable (G t) μs := by
    refine (hF_x_int t).norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact (Complex.ofRealCLM.integrable_comp (hF_x_int t)).aestronglyMeasurable.mul
        (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * ξ * x)).aestronglyMeasurable
    · have harg : ‖Complex.exp (-Complex.I * ↑ξ * ↑x)‖ = 1 := by rw [Complex.norm_exp]; simp
      dsimp only [G]
      rw [norm_mul, harg, mul_one, Complex.norm_real]
  have hG'_meas : AEStronglyMeasurable (G' t) μs :=
    (Complex.ofRealCLM.integrable_comp hFt_x_int).aestronglyMeasurable.mul
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * ξ * x)).aestronglyMeasurable
  have h_le : ∀ᵐ x ∂μs, ∀ r ∈ Metric.ball t ε, ‖G' r x‖ ≤ bound x := by
    refine (ae_restrict_mem hs_meas).mono fun x hx r hr ↦ ?_
    have harg : ‖Complex.exp (-Complex.I * ↑ξ * ↑x)‖ = 1 := by rw [Complex.norm_exp]; simp
    dsimp only [G']
    rw [norm_mul, harg, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hbound x hx r hr
  have h_deriv : ∀ᵐ x ∂μs, ∀ r ∈ Metric.ball t ε,
      HasDerivAt (fun r' ↦ G r' x) (G' r x) r := by
    refine (ae_restrict_mem hs_meas).mono fun x hx r _ ↦ ?_
    have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hF_t_diff x hx r).hasDerivAt
    exact hc.mul_const (Complex.exp (-Complex.I * ξ * x))
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hε)
    hG_meas hG_int hG'_meas h_le hbound_int h_deriv).2
  simpa only [G, G', spaceFourierOn_def] using hmain

private lemma spaceFourierOn_macroDensity_swap {s : Set ℝ} {F : ℝ → ℝ → ℝ}
    (hF_prod : Integrable (Function.uncurry F) ((volume.restrict s).prod volume)) (ξ : ℝ) :
    spaceFourierOn s (fun x ↦ ((macroDensity (fun v ↦ F x v) : ℝ) : ℂ)) ξ =
      ∫ v : ℝ, spaceFourierOn s (fun x ↦ (F x v : ℂ)) ξ := by
  let μs : Measure ℝ := volume.restrict s
  have hprod_C : Integrable (Function.uncurry fun x v : ℝ ↦
      (F x v : ℂ) * Complex.exp (-Complex.I * ξ * x)) (μs.prod volume) := by
    refine (Complex.ofRealCLM.integrable_comp hF_prod).norm.mono' ?_ ?_
    · exact (Complex.ofRealCLM.integrable_comp hF_prod).aestronglyMeasurable.mul
        ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (-Complex.I * ξ * p.1)).aestronglyMeasurable)
    · refine Filter.Eventually.of_forall fun p ↦ ?_
      have harg : ‖Complex.exp (-Complex.I * ↑ξ * ↑p.1)‖ = 1 := by rw [Complex.norm_exp]; simp
      dsimp only [Function.uncurry]
      rw [norm_mul, harg, mul_one]
      exact le_rfl
  rw [spaceFourierOn_def]
  have hLHS :
      (∫ x in s,
        ((macroDensity (fun v ↦ F x v) : ℝ) : ℂ) * Complex.exp (-Complex.I * ξ * x)) =
      ∫ x in s, ∫ v : ℝ, (F x v : ℂ) * Complex.exp (-Complex.I * ξ * x) := by
    refine integral_congr_ae ?_
    filter_upwards [hF_prod.prod_right_ae] with x hx
    rw [integral_mul_const, macroDensity_def]
    have hcomp : (∫ v : ℝ, (F x v : ℂ)) = ((∫ v : ℝ, F x v : ℝ) : ℂ) := by
      simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hx
    rw [hcomp]
  rw [hLHS, integral_integral_swap hprod_C]
  dsimp only [μs]
  simp_rw [spaceFourierOn_def]

private noncomputable def shearHomeo (c : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.1 - c * p.2, p.2)
  invFun p := (p.1 + c * p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma measurePreserving_shearHomeo (c : ℝ) :
    MeasurePreserving (shearHomeo c) (volume.prod volume) (volume.prod volume) := by
  refine ⟨(shearHomeo c).continuous.measurable, ?_⟩
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (shearHomeo c).continuous.measurable hs, ← lintegral_indicator_one hs]
  have hf_meas :
      Measurable (fun p : ℝ × ℝ ↦ s.indicator (fun _ ↦ (1 : ENNReal)) (shearHomeo c p)) :=
    (measurable_one.indicator hs).comp (shearHomeo c).continuous.measurable
  have hswap1 :
      ∫⁻ p : ℝ × ℝ, s.indicator (fun _ ↦ (1 : ENNReal)) (shearHomeo c p)
        ∂(volume.prod volume) =
      ∫⁻ y : ℝ, ∫⁻ x : ℝ, s.indicator (fun _ ↦ (1 : ENNReal)) (x - c * y, y) := by
    rw [lintegral_prod _ hf_meas.aemeasurable, lintegral_lintegral_swap hf_meas.aemeasurable]
    rfl
  have hshift :
      (∫⁻ y : ℝ, ∫⁻ x : ℝ, s.indicator (fun _ ↦ (1 : ENNReal)) (x - c * y, y)) =
      ∫⁻ y : ℝ, ∫⁻ u : ℝ, s.indicator (fun _ ↦ (1 : ENNReal)) (u, y) := by
    congr 1 with y
    exact lintegral_sub_right_eq_self (fun u ↦ s.indicator (fun _ ↦ (1 : ENNReal)) (u, y))
      (c * y)
  have hswap2 :
      (∫⁻ y : ℝ, ∫⁻ u : ℝ, s.indicator (fun _ ↦ (1 : ENNReal)) (u, y)) =
      ∫⁻ p : ℝ × ℝ, s.indicator 1 p ∂(volume.prod volume) := by
    rw [lintegral_lintegral_swap]
    · exact (lintegral_prod _ (measurable_one.indicator hs).aemeasurable).symm
    · exact ((measurable_one.indicator hs).comp measurable_swap).aemeasurable
  have hcomp_eq :
      (volume.prod volume) (⇑(shearHomeo c) ⁻¹' s) =
      ∫⁻ p : ℝ × ℝ, s.indicator (fun _ ↦ (1 : ENNReal)) (shearHomeo c p)
        ∂(volume.prod volume) := by
    rw [← lintegral_indicator_one ((shearHomeo c).continuous.measurable hs)]
    rfl
  rw [hcomp_eq, hswap1, hshift, hswap2, lintegral_indicator_one hs]

private lemma spaceFourierOn_freeStreamDensity_periodic {a b : ℝ} {δf₀ : ℝ → ℝ → ℝ}
    (hδf₀_per : ∀ v x : ℝ, δf₀ (x + (b - a)) v = δf₀ x v)
    (hδf₀_prod : Integrable (Function.uncurry fun x v ↦ δf₀ x v)
      ((volume.restrict (Set.Ioc a b)).prod volume))
    (ξ : ℝ) (hper_exp : Complex.exp (-Complex.I * ξ * a) = Complex.exp (-Complex.I * ξ * b))
    (t : ℝ) :
    spaceFourierOn (Set.Ioc a b) (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) ξ =
      (∫ v : ℝ, Complex.exp (-Complex.I * ξ * v * t) *
        spaceFourierOn (Set.Ioc a b) (fun x ↦ ((δf₀ x v : ℝ) : ℂ)) ξ) ∧
    Integrable (fun v : ℝ ↦ Complex.exp (-Complex.I * ξ * v * t) *
      spaceFourierOn (Set.Ioc a b) (fun x ↦ ((δf₀ x v : ℝ) : ℂ)) ξ) volume := by
  by_cases hab_lt : a < b
  · have hab : a ≤ b := hab_lt.le
    let L : ℝ := b - a
    have hL_pos : 0 < L := sub_pos.mpr hab_lt
    let S₀ : Set (ℝ × ℝ) := Set.Ioc a b ×ˢ Set.univ
    have hS₀_meas : MeasurableSet S₀ := measurableSet_Ioc.prod MeasurableSet.univ
    have hprod_eq :
        (volume.restrict (Set.Ioc a b)).prod volume = (volume.prod volume).restrict S₀ := by
      rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict, Measure.restrict_univ]
    let g : ℝ × ℝ → ℝ := hδf₀_prod.aestronglyMeasurable.mk (Function.uncurry δf₀)
    have hg_sm : StronglyMeasurable g := hδf₀_prod.aestronglyMeasurable.stronglyMeasurable_mk
    have hg_ae : ∀ᵐ p ∂((volume.prod volume).restrict S₀), Function.uncurry δf₀ p = g p := by
      rw [← hprod_eq]
      exact hδf₀_prod.aestronglyMeasurable.ae_eq_mk
    let idx : ℝ → ℤ := fun x ↦ ⌈(x - a) / L⌉ - 1
    let g_per : ℝ × ℝ → ℝ := fun p ↦ g (p.1 - (idx p.1 : ℝ) * L, p.2)
    have hidx_meas : Measurable idx :=
      (Int.measurable_ceil.comp
        ((continuous_id.sub continuous_const).div_const L).measurable).sub_const 1
    have hg_per_sm : StronglyMeasurable g_per :=
      hg_sm.comp_measurable
        ((measurable_fst.sub
          ((measurable_from_top.comp (hidx_meas.comp measurable_fst)).mul_const L)).prodMk
          measurable_snd)
    have hδf₀_ae_univ : Function.uncurry δf₀ =ᵐ[volume.prod volume] g_per := by
      rw [Filter.EventuallyEq, ae_iff]
      let E : Set (ℝ × ℝ) := {p | Function.uncurry δf₀ p ≠ g_per p}
      let S : ℤ → Set (ℝ × ℝ) :=
        fun k ↦ Set.Ioc (a + (k : ℝ) * L) (b + (k : ℝ) * L) ×ˢ Set.univ
      have hE_sub : E ⊆ ⋃ k : ℤ, S k ∩ E := by
        intro p hp
        refine Set.mem_iUnion.mpr ⟨idx p.1, ?_, hp⟩
        refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
        · have hlt : ((idx p.1 : ℤ) : ℝ) < (p.1 - a) / L := by
            have h1 := Int.ceil_lt_add_one ((p.1 - a) / L)
            dsimp only [idx]; push_cast; linarith
          linarith [(lt_div_iff₀ hL_pos).mp hlt]
        · have hle : (p.1 - a) / L ≤ ((idx p.1 : ℤ) : ℝ) + 1 := by
            have h1 := Int.le_ceil ((p.1 - a) / L)
            dsimp only [idx]; push_cast; linarith
          have hmul := (div_le_iff₀ hL_pos).mp hle
          dsimp only [L] at hmul ⊢
          linarith
      let N₀ : Set (ℝ × ℝ) := S₀ ∩ {q | Function.uncurry δf₀ q ≠ g q}
      have hN₀_zero : (volume.prod volume) N₀ = 0 := by
        dsimp only [N₀]
        rw [Set.inter_comm S₀, ← Measure.restrict_apply' hS₀_meas]
        exact ae_iff.mp hg_ae
      have hN₀_null : NullMeasurableSet N₀ (volume.prod volume) :=
        NullMeasurableSet.of_null hN₀_zero
      have hSk_zero : ∀ k : ℤ, (volume.prod volume) (S k ∩ E) = 0 := by
        intro k
        let T_k : ℝ × ℝ → ℝ × ℝ := Prod.map (fun x : ℝ ↦ x - (k : ℝ) * L) id
        have hTk_mp : MeasurePreserving T_k (volume.prod volume) (volume.prod volume) := by
          have heq : T_k = Prod.map (fun x : ℝ ↦ x + (-((k : ℝ) * L))) id := by
            ext p <;> simp [T_k, sub_eq_add_neg]
          rw [heq]
          exact (measurePreserving_add_right volume (-((k : ℝ) * L))).prod
            (MeasurePreserving.id volume)
        have hsub_Tk : S k ∩ E ⊆ T_k ⁻¹' N₀ := by
          rintro ⟨x, v⟩ ⟨⟨⟨hx1, hx2⟩, _⟩, hne⟩
          dsimp only at hx1 hx2
          have hmem_S₀ : T_k (x, v) ∈ S₀ := by
            dsimp only [T_k, Prod.map, S₀]
            refine ⟨⟨by linarith, by linarith⟩, Set.mem_univ _⟩
          have hceil : ⌈(x - a) / L⌉ = k + 1 := by
            rw [Int.ceil_eq_iff]
            refine ⟨?_, ?_⟩
            · push_cast
              rw [lt_div_iff₀ hL_pos]
              linarith
            · push_cast
              rw [div_le_iff₀ hL_pos]
              dsimp only [L]
              linarith
          have hidx_eq : idx x = k := by dsimp only [idx]; rw [hceil]; ring
          have hg_eq : g_per (x, v) = g (T_k (x, v)) := by
            dsimp only [g_per, T_k, Prod.map]
            rw [hidx_eq]
            rfl
          have hf_eq : Function.uncurry δf₀ (x, v) = Function.uncurry δf₀ (T_k (x, v)) := by
            dsimp only [Function.uncurry, T_k, Prod.map]
            have hper_v : Function.Periodic (fun y ↦ δf₀ y v) L := hδf₀_per v
            exact (hper_v.sub_int_mul_eq k).symm
          refine ⟨hmem_S₀, ?_⟩
          intro heq
          apply hne
          rw [hf_eq, hg_eq, heq]
        have hle := measure_mono (μ := volume.prod volume) hsub_Tk
        rw [hTk_mp.measure_preimage hN₀_null, hN₀_zero] at hle
        exact bot_unique hle
      have hE_le : (volume.prod volume) E ≤ ∑' k : ℤ, (volume.prod volume) (S k ∩ E) :=
        (measure_mono hE_sub).trans (measure_iUnion_le fun k : ℤ ↦ S k ∩ E)
      simp_rw [hSk_zero, tsum_zero] at hE_le
      exact bot_unique hE_le
    have hδf₀_asm_univ : AEStronglyMeasurable (Function.uncurry δf₀) (volume.prod volume) :=
      hg_per_sm.aestronglyMeasurable.congr hδf₀_ae_univ.symm
    have hfree_asm : AEStronglyMeasurable (Function.uncurry fun x v ↦ δf₀ (x - v * t) v)
        ((volume.restrict (Set.Ioc a b)).prod volume) := by
      have hcomp := hδf₀_asm_univ.comp_quasiMeasurePreserving
        (measurePreserving_shearHomeo t).quasiMeasurePreserving
      have hcongr : AEStronglyMeasurable (Function.uncurry fun x v ↦ δf₀ (x - v * t) v)
          (volume.prod volume) := by
        refine hcomp.congr (Filter.Eventually.of_forall fun p ↦ ?_)
        change δf₀ (p.1 - t * p.2) p.2 = δf₀ (p.1 - p.2 * t) p.2
        rw [mul_comm]
      rw [hprod_eq]
      exact hcongr.restrict
    have hprod_split := (integrable_prod_iff' hδf₀_prod.aestronglyMeasurable).mp hδf₀_prod
    have hfree_prod : Integrable (Function.uncurry fun x v ↦ δf₀ (x - v * t) v)
        ((volume.restrict (Set.Ioc a b)).prod volume) := by
      refine (integrable_prod_iff' hfree_asm).mpr ⟨?_, ?_⟩
      · filter_upwards [hprod_split.1] with v hv
        have hper_v : Function.Periodic (fun y ↦ δf₀ y v) L := hδf₀_per v
        have hii : IntervalIntegrable (fun x ↦ δf₀ x v) volume a (a + L) := by
          have hrew : a + L = b := by dsimp only [L]; ring
          rw [hrew]
          exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hv
        have hii_all := hper_v.intervalIntegrable hL_pos.ne' hii
        have hii_shift : IntervalIntegrable (fun x ↦ δf₀ (x - v * t) v) volume a b := by
          simpa using (hii_all (a - v * t) (b - v * t)).comp_sub_right (v * t)
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hii_shift
      · refine hprod_split.2.congr (Filter.Eventually.of_forall fun v ↦ ?_)
        have hper_norm : Function.Periodic (fun y ↦ ‖δf₀ y v‖) L := fun y ↦ by
          dsimp only; rw [hδf₀_per v y]
        dsimp only [Function.uncurry]
        rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab,
          intervalIntegral.integral_comp_sub_right (fun y ↦ ‖δf₀ y v‖) (v * t)]
        have hrew1 : (a - v * t) + L = b - v * t := by dsimp only [L]; ring
        have hrew2 : a + L = b := by dsimp only [L]; ring
        rw [← hrew1, hper_norm.intervalIntegral_add_eq (a - v * t) a, hrew2]
    have hprod_C : Integrable (Function.uncurry fun x v : ℝ ↦
        (δf₀ (x - v * t) v : ℂ) * Complex.exp (-Complex.I * ξ * x))
        ((volume.restrict (Set.Ioc a b)).prod volume) := by
      refine (Complex.ofRealCLM.integrable_comp hfree_prod).norm.mono' ?_ ?_
      · exact (Complex.ofRealCLM.integrable_comp hfree_prod).aestronglyMeasurable.mul
          ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
            Complex.exp (-Complex.I * ξ * p.1)).aestronglyMeasurable)
      · refine Filter.Eventually.of_forall fun p ↦ ?_
        have harg : ‖Complex.exp (-Complex.I * ↑ξ * ↑p.1)‖ = 1 := by rw [Complex.norm_exp]; simp
        dsimp only [Function.uncurry]
        rw [norm_mul, harg, mul_one]
        exact le_rfl
    have hleft_int : ∀ᵐ x ∂(volume.restrict (Set.Ioc a b)),
        Integrable (fun v ↦ δf₀ (x - v * t) v) volume :=
      hfree_prod.prod_right_ae
    have hswap := integral_integral_swap hprod_C
    have hLHS :
        (∫ x in Set.Ioc a b,
          ∫ v : ℝ, (δf₀ (x - v * t) v : ℂ) * Complex.exp (-Complex.I * ξ * x)) =
        spaceFourierOn (Set.Ioc a b) (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) ξ := by
      rw [spaceFourierOn_def]
      refine integral_congr_ae ?_
      filter_upwards [hleft_int] with x hx
      rw [integral_mul_const, freeStreamDensity_def]
      simp_rw [freeStreamDist_def]
      have hcomp : (∫ v : ℝ, (δf₀ (x - v * t) v : ℂ)) =
          ((∫ v : ℝ, δf₀ (x - v * t) v : ℝ) : ℂ) := by
        simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hx
      rw [hcomp]
    have hRHS_eq : ∀ v : ℝ,
        (∫ x in Set.Ioc a b, (δf₀ (x - v * t) v : ℂ) * Complex.exp (-Complex.I * ξ * x)) =
        Complex.exp (-Complex.I * ξ * v * t) *
          spaceFourierOn (Set.Ioc a b) (fun x ↦ ((δf₀ x v : ℝ) : ℂ)) ξ := by
      intro v
      let gv : ℝ → ℂ := fun y ↦ (δf₀ y v : ℂ) * Complex.exp (-Complex.I * ξ * y)
      have hgv_per : Function.Periodic gv L := by
        intro y
        dsimp only [gv, L]
        rw [hδf₀_per v y]
        congr 1
        have hexp_eq : Complex.exp (-Complex.I * ξ * ↑(y + (b - a))) *
            Complex.exp (-Complex.I * ξ * ↑a) =
            Complex.exp (-Complex.I * ξ * ↑y) * Complex.exp (-Complex.I * ξ * ↑a) := by
          rw [← Complex.exp_add,
            show -Complex.I * ↑ξ * ↑(y + (b - a)) + -Complex.I * ↑ξ * ↑a =
              -Complex.I * ↑ξ * ↑y + -Complex.I * ↑ξ * ↑b by push_cast; ring,
            Complex.exp_add, hper_exp]
        exact mul_right_cancel₀ (Complex.exp_ne_zero _) hexp_eq
      have hrew : (fun x : ℝ ↦ (δf₀ (x - v * t) v : ℂ) * Complex.exp (-Complex.I * ξ * x)) =
          fun x : ℝ ↦ Complex.exp (-Complex.I * ξ * v * t) * gv (x - v * t) := by
        ext x
        dsimp only [gv]
        have hexp : Complex.exp (-Complex.I * ξ * v * t) *
            Complex.exp (-Complex.I * ξ * ((x - v * t : ℝ) : ℂ)) =
            Complex.exp (-Complex.I * ξ * x) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc
          (δf₀ (x - v * t) v : ℂ) * Complex.exp (-Complex.I * ξ * x)
              = (δf₀ (x - v * t) v : ℂ) * (Complex.exp (-Complex.I * ξ * v * t) *
                  Complex.exp (-Complex.I * ξ * ((x - v * t : ℝ) : ℂ))) := by rw [hexp]
          _ = Complex.exp (-Complex.I * ξ * v * t) *
                ((δf₀ (x - v * t) v : ℂ) *
                  Complex.exp (-Complex.I * ξ * ((x - v * t : ℝ) : ℂ))) := by ring
      rw [hrew, integral_const_mul, ← intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_comp_sub_right gv (v * t)]
      have hrew1 : (a - v * t) + L = b - v * t := by dsimp only [L]; ring
      have hrew2 : a + L = b := by dsimp only [L]; ring
      rw [← hrew1, hgv_per.intervalIntegral_add_eq (a - v * t) a, hrew2,
        intervalIntegral.integral_of_le hab, spaceFourierOn_def]
    refine ⟨?_, ?_⟩
    · rw [← hLHS, hswap]
      congr 1 with v
      exact hRHS_eq v
    · have hright := hprod_C.integral_prod_right
      refine hright.congr (Filter.Eventually.of_forall fun v ↦ ?_)
      simp only [Function.uncurry]
      exact hRHS_eq v
  · have hba : b ≤ a := not_lt.mp hab_lt
    have hempty : Set.Ioc a b = ∅ := Set.Ioc_eq_empty (not_lt.mpr hba)
    have hsf0 : ∀ f : ℝ → ℂ, spaceFourierOn (Set.Ioc a b) f ξ = 0 := fun f ↦ by
      simp [spaceFourierOn_def, hempty]
    rw [hsf0]
    simp_rw [hsf0, mul_zero]
    exact ⟨by simp, integrable_zero ℝ ℂ volume⟩

private lemma hasDerivAt_spaceFourierOn_pde {s : Set ℝ} {f E H m : ℝ → ℝ → ℝ}
    {v t ξ μ' c : ℝ}
    (hhd : HasDerivAt (fun r ↦ spaceFourierOn s (fun x ↦ (f x r : ℂ)) ξ)
      (spaceFourierOn s (fun x ↦ ((deriv (fun r ↦ f x r) t : ℝ) : ℂ)) ξ) t)
    (hpde : ∀ x : ℝ, deriv (fun r ↦ f x r) t =
      -v * deriv (fun y ↦ f y t) x - (E x t + H x t) * μ' + c * deriv (fun y ↦ m y t) x)
    (hfx_int : IntegrableOn (fun x ↦ deriv (fun y ↦ f y t) x) s)
    (hE_int : IntegrableOn (fun x ↦ E x t) s)
    (hH_int : IntegrableOn (fun x ↦ H x t) s)
    (hm'_int : IntegrableOn (fun x ↦ deriv (fun y ↦ m y t) x) s)
    (hf_four : spaceFourierOn s (fun x ↦ ((deriv (fun y ↦ f y t) x : ℝ) : ℂ)) ξ =
      Complex.I * ξ * spaceFourierOn s (fun x ↦ (f x t : ℂ)) ξ)
    (hm_four : spaceFourierOn s (fun x ↦ ((deriv (fun y ↦ m y t) x : ℝ) : ℂ)) ξ =
      Complex.I * ξ * spaceFourierOn s (fun x ↦ (m x t : ℂ)) ξ) :
    HasDerivAt (fun r ↦ spaceFourierOn s (fun x ↦ (f x r : ℂ)) ξ)
      (-Complex.I * ξ * v * spaceFourierOn s (fun x ↦ (f x t : ℂ)) ξ -
        (spaceFourierOn s (fun x ↦ (E x t : ℂ)) ξ +
          spaceFourierOn s (fun x ↦ (H x t : ℂ)) ξ) * (μ' : ℂ) +
        Complex.I * ξ * (c : ℂ) * spaceFourierOn s (fun x ↦ (m x t : ℂ)) ξ) t := by
  refine hhd.congr_deriv ?_
  have hpdeC : (fun x : ℝ ↦ ((deriv (fun r ↦ f x r) t : ℝ) : ℂ)) =
      fun x : ℝ ↦
        (-v : ℂ) * ((deriv (fun y ↦ f y t) x : ℝ) : ℂ) -
          (μ' : ℂ) * ((E x t : ℂ) + (H x t : ℂ)) +
          (c : ℂ) * ((deriv (fun y ↦ m y t) x : ℝ) : ℂ) := by
    ext x
    have hC : ((deriv (fun r ↦ f x r) t : ℝ) : ℂ) =
        -v * ((deriv (fun y ↦ f y t) x : ℝ) : ℂ) -
          ((E x t : ℂ) + (H x t : ℂ)) * (μ' : ℂ) +
          (c : ℂ) * ((deriv (fun y ↦ m y t) x : ℝ) : ℂ) := by
      exact_mod_cast hpde x
    rw [hC]; ring
  have h1 : IntegrableOn (fun x ↦ (-v : ℂ) * ((deriv (fun y ↦ f y t) x : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ξ * x)) s :=
    ((integrableOn_ofReal_mul_fourier_exp s hfx_int ξ).const_mul (-v : ℂ)).congr
      (Filter.Eventually.of_forall fun x ↦ by ring)
  have h2 : IntegrableOn (fun x ↦ (μ' : ℂ) * ((E x t : ℂ) + (H x t : ℂ)) *
      Complex.exp (-Complex.I * ξ * x)) s :=
    ((integrableOn_ofReal_mul_fourier_exp s (hE_int.add hH_int) ξ).const_mul (μ' : ℂ)).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only [Pi.add_apply]; push_cast; ring)
  have h3 : IntegrableOn (fun x ↦ (c : ℂ) * ((deriv (fun y ↦ m y t) x : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ξ * x)) s :=
    ((integrableOn_ofReal_mul_fourier_exp s hm'_int ξ).const_mul (c : ℂ)).congr
      (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [hpdeC, spaceFourierOn_def]
  have hrew : (fun x : ℝ ↦ ((-v : ℂ) * ((deriv (fun y ↦ f y t) x : ℝ) : ℂ) -
        (μ' : ℂ) * ((E x t : ℂ) + (H x t : ℂ)) +
        (c : ℂ) * ((deriv (fun y ↦ m y t) x : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ξ * x)) =
      fun x : ℝ ↦ (-v : ℂ) * ((deriv (fun y ↦ f y t) x : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ξ * x) -
        (μ' : ℂ) * ((E x t : ℂ) + (H x t : ℂ)) *
          Complex.exp (-Complex.I * ξ * x) +
        (c : ℂ) * ((deriv (fun y ↦ m y t) x : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ξ * x) := by
    ext x; ring
  have h12 : IntegrableOn (fun x : ℝ ↦
      (-v : ℂ) * ((deriv (fun y ↦ f y t) x : ℝ) : ℂ) * Complex.exp (-Complex.I * ξ * x) -
        (μ' : ℂ) * ((E x t : ℂ) + (H x t : ℂ)) * Complex.exp (-Complex.I * ξ * x)) s :=
    h1.sub h2
  rw [hrew, integral_add h12 h3, integral_sub h1 h2]
  have hA : (∫ x in s, (-v : ℂ) * ((deriv (fun y ↦ f y t) x : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ξ * x)) =
      (-v : ℂ) * (Complex.I * ξ * spaceFourierOn s (fun x ↦ (f x t : ℂ)) ξ) := by
    have hpull : (fun x : ℝ ↦ (-v : ℂ) * ((deriv (fun y ↦ f y t) x : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ξ * x)) =
        fun x : ℝ ↦ (-v : ℂ) * (((deriv (fun y ↦ f y t) x : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ξ * x)) := by ext x; ring
    rw [hpull, integral_const_mul, ← spaceFourierOn_def, hf_four]
  have hB : (∫ x in s, (μ' : ℂ) * ((E x t : ℂ) + (H x t : ℂ)) *
        Complex.exp (-Complex.I * ξ * x)) =
      (μ' : ℂ) * (spaceFourierOn s (fun x ↦ (E x t : ℂ)) ξ +
        spaceFourierOn s (fun x ↦ (H x t : ℂ)) ξ) := by
    have hE_C := integrableOn_ofReal_mul_fourier_exp s hE_int ξ
    have hH_C := integrableOn_ofReal_mul_fourier_exp s hH_int ξ
    have hpull : (fun x : ℝ ↦ (μ' : ℂ) * ((E x t : ℂ) + (H x t : ℂ)) *
          Complex.exp (-Complex.I * ξ * x)) =
        fun x : ℝ ↦ (μ' : ℂ) *
          ((E x t : ℂ) * Complex.exp (-Complex.I * ξ * x) +
            (H x t : ℂ) * Complex.exp (-Complex.I * ξ * x)) := by ext x; ring
    rw [hpull, integral_const_mul, integral_add hE_C hH_C, ← spaceFourierOn_def,
      ← spaceFourierOn_def]
  have hC : (∫ x in s, (c : ℂ) * ((deriv (fun y ↦ m y t) x : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ξ * x)) =
      (c : ℂ) * (Complex.I * ξ * spaceFourierOn s (fun x ↦ (m x t : ℂ)) ξ) := by
    have hpull : (fun x : ℝ ↦ (c : ℂ) * ((deriv (fun y ↦ m y t) x : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ξ * x)) =
        fun x : ℝ ↦ (c : ℂ) * (((deriv (fun y ↦ m y t) x : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ξ * x)) := by ext x; ring
    rw [hpull, integral_const_mul, ← spaceFourierOn_def, hm_four]
  rw [hA, hB, hC]
  ring

private lemma spaceFourierOn_poisson_periodic {a b : ℝ} (hab : a ≤ b)
    {E : ℝ → ℝ → ℝ} {δf : ℝ → ℝ → ℝ → ℝ} {ξ : ℝ}
    (hper_exp : Complex.exp (-Complex.I * ξ * a) = Complex.exp (-Complex.I * ξ * b))
    (hE_per : ∀ t ∈ Set.Ici (0 : ℝ), E a t = E b t)
    (hE_diff : ∀ t ∈ Set.Ici (0 : ℝ),
      ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ (fun y ↦ E y t) x)
    (hpoisson_pt : ∀ x t : ℝ, deriv (fun y ↦ E y t) x = macroDensity (fun v ↦ δf x v t))
    (hρ_int : ∀ t ∈ Set.Ici (0 : ℝ),
      IntegrableOn (fun x ↦ ∫ v : ℝ, δf x v t) (Set.Ioc a b)) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      Complex.I * ξ * spaceFourierOn (Set.Ioc a b) (fun x ↦ (E x t : ℂ)) ξ =
        spaceFourierOn (Set.Ioc a b)
          (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) ξ := by
  intro t ht
  have hE'_int : IntervalIntegrable (deriv (fun y ↦ E y t)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    change IntegrableOn (fun x ↦ deriv (fun y ↦ E y t) x) (Set.Ioc a b)
    have heq : (fun x ↦ deriv (fun y ↦ E y t) x) = fun x ↦ macroDensity (fun v ↦ δf x v t) :=
      funext fun x ↦ hpoisson_pt x t
    rw [heq]
    simp_rw [macroDensity_def]
    exact hρ_int t ht
  rw [← spaceFourierOn_ofReal_deriv_periodic hab (hE_diff t ht) hE'_int (hE_per t ht) ξ hper_exp]
  rw [spaceFourierOn_def, spaceFourierOn_def]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
  rw [hpoisson_pt x t]

private lemma spaceFourierOn_poisson_univ {E : ℝ → ℝ → ℝ} {δf : ℝ → ℝ → ℝ → ℝ} {ξ : ℝ}
    (hE_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ E x t) volume)
    (hE_diff : ∀ t ∈ Set.Ici (0 : ℝ), Differentiable ℝ (fun x ↦ E x t))
    (hpoisson_pt : ∀ x t : ℝ, deriv (fun y ↦ E y t) x = macroDensity (fun v ↦ δf x v t))
    (hρ_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ ∫ v : ℝ, δf x v t) volume) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      Complex.I * ξ * spaceFourierOn Set.univ (fun x ↦ (E x t : ℂ)) ξ =
        spaceFourierOn Set.univ
          (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) ξ := by
  intro t ht
  have hE'_int : Integrable (fun x ↦ deriv (fun y ↦ E y t) x) volume := by
    have heq : (fun x ↦ deriv (fun y ↦ E y t) x) = fun x ↦ macroDensity (fun v ↦ δf x v t) :=
      funext fun x ↦ hpoisson_pt x t
    rw [heq]
    simp_rw [macroDensity_def]
    exact hρ_int t ht
  rw [spaceFourierOn_univ, spaceFourierOn_univ,
    ← spaceFourier_ofReal_deriv (hE_int t ht) (hE_diff t ht) hE'_int ξ]
  congr 1 with x
  exact congrArg Complex.ofReal (hpoisson_pt x t)

private lemma linearized_perturb_on {s : Set ℝ} (hs_meas : MeasurableSet s)
    {δf : ℝ → ℝ → ℝ → ℝ} {δf₀ : ℝ → ℝ → ℝ} {eqProfile : ℝ → ℝ}
    {E H m : ℝ → ℝ → ℝ} {c : ℝ → ℝ} {srcV srcT : ℝ → ℂ}
    {ξ : ℝ} {z : ℂ} (hz : 0 < z.re)
    (heq_int : Integrable eqProfile volume) (heq_diff : Differentiable ℝ eqProfile)
    (heq'_int : Integrable (deriv eqProfile) volume)
    (hsrcV_int : Integrable srcV volume)
    (hinit : ∀ x v : ℝ, δf x v 0 = δf₀ x v)
    (hpde : ∀ x v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), deriv (fun r ↦ δf x v r) t =
      -v * deriv (fun y ↦ δf y v t) x - (E x t + H x t) * deriv eqProfile v +
        c v * deriv (fun y ↦ m y t) x)
    (hsrc_eq : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
      Complex.I * ξ * (c v : ℂ) * spaceFourierOn s (fun x ↦ (m x t : ℂ)) ξ = srcT t * srcV v)
    (hδf_prod : ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (Function.uncurry fun x v ↦ δf x v t) ((volume.restrict s).prod volume))
    (hδf_x_int : ∀ v r : ℝ, IntegrableOn (fun x ↦ δf x v r) s)
    (hδfx_x_int : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
      IntegrableOn (fun x ↦ deriv (fun y ↦ δf y v t) x) s)
    (hδft_x_int : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
      IntegrableOn (fun x ↦ deriv (fun r ↦ δf x v r) t) s)
    (hδf_t_diff : ∀ x ∈ s, ∀ v : ℝ, Differentiable ℝ (fun r ↦ δf x v r))
    (hδft_dom : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), ∃ ε > 0, ∃ bound : ℝ → ℝ,
      IntegrableOn bound s ∧
      ∀ x ∈ s, ∀ r ∈ Metric.ball t ε, |deriv (fun r' ↦ δf x v r') r| ≤ bound x)
    (hδf_four : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
      spaceFourierOn s (fun x ↦ ((deriv (fun y ↦ δf y v t) x : ℝ) : ℂ)) ξ =
        Complex.I * ξ * spaceFourierOn s (fun x ↦ (δf x v t : ℂ)) ξ)
    (hm'_int : ∀ t ∈ Set.Ici (0 : ℝ), IntegrableOn (fun x ↦ deriv (fun y ↦ m y t) x) s)
    (hm_four : ∀ t ∈ Set.Ici (0 : ℝ),
      spaceFourierOn s (fun x ↦ ((deriv (fun y ↦ m y t) x : ℝ) : ℂ)) ξ =
        Complex.I * ξ * spaceFourierOn s (fun x ↦ (m x t : ℂ)) ξ)
    (hE_int : ∀ t ∈ Set.Ici (0 : ℝ), IntegrableOn (fun x ↦ E x t) s)
    (hH_int : ∀ t ∈ Set.Ici (0 : ℝ), IntegrableOn (fun x ↦ H x t) s)
    (hpoisson : ∀ t ∈ Set.Ici (0 : ℝ),
      Complex.I * ξ * spaceFourierOn s (fun x ↦ (E x t : ℂ)) ξ =
        spaceFourierOn s (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) ξ)
    (hfree : ∀ t : ℝ,
      spaceFourierOn s (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) ξ =
        (∫ v : ℝ, Complex.exp (-Complex.I * ξ * v * t) *
          spaceFourierOn s (fun x ↦ ((δf₀ x v : ℝ) : ℂ)) ξ) ∧
      Integrable (fun v : ℝ ↦ Complex.exp (-Complex.I * ξ * v * t) *
        spaceFourierOn s (fun x ↦ ((δf₀ x v : ℝ) : ℂ)) ξ) volume)
    (hEH_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable
      (fun τ ↦ spaceFourierOn s (fun x ↦ (E x τ : ℂ)) ξ +
        spaceFourierOn s (fun x ↦ (H x τ : ℂ)) ξ) volume 0 T)
    (hsrcT_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable srcT volume 0 T)
    (hδρ_lap : IntegrableOn
      (fun t ↦ spaceFourierOn s (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) ξ *
        Complex.exp (-z * t)) (Set.Ioi 0))
    (hH_lap : IntegrableOn
      (fun t ↦ spaceFourierOn s (fun x ↦ (H x t : ℂ)) ξ * Complex.exp (-z * t)) (Set.Ioi 0))
    (hsrcT_lap : IntegrableOn (fun t ↦ srcT t * Complex.exp (-z * t)) (Set.Ioi 0))
    (hsrcV_lap : IntegrableOn (fun t ↦ spaceFourier srcV (ξ * t) * Complex.exp (-z * t))
      (Set.Ioi 0))
    (hden : 1 + timeLaplace (fun t ↦ hatUKernel eqProfile ξ t) z ≠ 0) :
    timeLaplace
        (fun t ↦ spaceFourierOn s (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) ξ) z =
      timeLaplace
          (fun t ↦ spaceFourierOn s (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) ξ) z -
        (Complex.I * ξ * timeLaplace (fun t ↦ spaceFourierOn s (fun x ↦ (H x t : ℂ)) ξ) z +
          timeLaplace
            (fun t ↦ spaceFourierOn s (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) ξ) z) /
          (1 + timeLaplace (fun t ↦ hatUKernel eqProfile ξ t) z) *
          timeLaplace (fun t ↦ hatUKernel eqProfile ξ t) z +
        (timeLaplace srcT z / (1 + timeLaplace (fun t ↦ hatUKernel eqProfile ξ t) z)) *
          timeLaplace (fun t ↦ spaceFourier srcV (ξ * t)) z := by
  have hderiv : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun r ↦ spaceFourierOn s (fun x ↦ (δf x v r : ℂ)) ξ)
        (-Complex.I * ξ * v * spaceFourierOn s (fun x ↦ (δf x v t : ℂ)) ξ -
          (spaceFourierOn s (fun x ↦ (E x t : ℂ)) ξ +
            spaceFourierOn s (fun x ↦ (H x t : ℂ)) ξ) *
            ((deriv eqProfile v : ℝ) : ℂ) + srcT t * srcV v) t := by
    intro v t ht
    have hhd := hasDerivAt_spaceFourierOn hs_meas ξ t (hδf_x_int v)
      (fun x hx ↦ hδf_t_diff x hx v) (hδft_x_int v t ht) (hδft_dom v t ht)
    refine (hasDerivAt_spaceFourierOn_pde hhd (fun x ↦ hpde x v t ht) (hδfx_x_int v t ht)
      (hE_int t ht) (hH_int t ht) (hm'_int t ht) (hδf_four v t ht)
      (hm_four t ht)).congr_deriv ?_
    rw [hsrc_eq v t ht]
  have hsolve := laplace_duhamel_solve hz heq_int heq_diff heq'_int hsrcV_int
    (fun v ↦ by simp [hinit _ v]) hderiv hpoisson
    (fun t ht ↦ spaceFourierOn_macroDensity_swap (hδf_prod t ht) ξ)
    (fun t _ ↦ (hfree t).1) (fun t _ ↦ (hfree t).2)
    hEH_int hsrcT_int hδρ_lap hH_lap hsrcT_lap hsrcV_lap hden
  simpa [timeLaplace_def] using hsolve

/-- Fourier–Laplace density perturbation formula for the linearized Vlasov–Poisson system
(`eq:vp linearized perturb`, `main_v1.tex:642`), derived directly from `isLinearizedVPSol`. -/
theorem vp_linearized_perturb_of_pde
    {δf : ℝ → ℝ → ℝ → ℝ} {δf₀ : ℝ → ℝ → ℝ} {μ : ℝ → ℝ} {E H : ℝ → ℝ → ℝ}
    {ξ : ℝ} {s : ℂ} (hs : 0 < s.re)
    (hsol : isLinearizedVPSol δf μ E H)
    (hinit : ∀ x v : ℝ, δf x v 0 = δf₀ x v)
    (hμ_int : Integrable μ volume) (hμ'_int : Integrable (deriv μ) volume)
    (hδf_prod : ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (Function.uncurry fun x v ↦ δf x v t) (volume.prod volume))
    (hδf_x_int : ∀ v r : ℝ, Integrable (fun x ↦ δf x v r) volume)
    (hδfx_x_int : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (fun x ↦ deriv (fun y ↦ δf y v t) x) volume)
    (hδft_x_int : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (fun x ↦ deriv (fun s ↦ δf x v s) t) volume)
    (hδft_dom : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), ∃ ε > 0, ∃ bound : ℝ → ℝ,
      Integrable bound volume ∧
      ∀ x : ℝ, ∀ r ∈ Metric.ball t ε, |deriv (fun s ↦ δf x v s) r| ≤ bound x)
    (hE_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ E x t) volume)
    (hH_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ H x t) volume)
    (hEH_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable
      (fun τ ↦ spaceFourier (fun x ↦ (E x τ : ℂ)) ξ +
        spaceFourier (fun x ↦ (H x τ : ℂ)) ξ) volume 0 T)
    (hδρ_lap : IntegrableOn
      (fun t ↦ spaceFourier (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) ξ *
        Complex.exp (-s * t)) (Set.Ioi 0))
    (hH_lap : IntegrableOn
      (fun t ↦ spaceFourier (fun x ↦ (H x t : ℂ)) ξ * Complex.exp (-s * t)) (Set.Ioi 0))
    (hden : 1 + timeLaplace (fun t ↦ hatUKernel μ ξ t) s ≠ 0) :
    timeLaplace
        (fun t ↦ spaceFourier (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) ξ) s =
      timeLaplace
          (fun t ↦ spaceFourier (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) ξ) s -
        (Complex.I * ξ * timeLaplace (fun t ↦ spaceFourier (fun x ↦ (H x t : ℂ)) ξ) s +
          timeLaplace
            (fun t ↦ spaceFourier (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) ξ) s) /
          (1 + timeLaplace (fun t ↦ hatUKernel μ ξ t) s) *
          timeLaplace (fun t ↦ hatUKernel μ ξ t) s := by
  obtain ⟨hδf_t_diff, hδf_x_diff, hμ_diff, hE_diff, _, hpde, hpoisson_pt⟩ :=
    (isLinearizedVPSol_iff _ _ _ _).mp hsol
  have hδf₀_prod : Integrable (Function.uncurry fun x v ↦ δf₀ x v) (volume.prod volume) :=
    (hδf_prod 0 (Set.mem_Ici.mpr le_rfl)).congr (Filter.Eventually.of_forall fun p ↦ hinit p.1 p.2)
  simp_rw [← spaceFourierOn_univ] at hEH_int hδρ_lap hH_lap ⊢
  have hres := linearized_perturb_on MeasurableSet.univ (m := fun _ _ ↦ 0) (c := fun _ ↦ 0)
    (srcV := 0) (srcT := 0) hs hμ_int hμ_diff hμ'_int
    (MeasureTheory.integrable_zero ℝ ℂ volume) hinit
    (fun x v t _ ↦ by have heq := hpde x v t; linarith)
    (fun _ _ _ ↦ by simp)
    (fun t ht ↦ by simpa using hδf_prod t ht)
    (fun v r ↦ (hδf_x_int v r).integrableOn)
    (fun v t ht ↦ (hδfx_x_int v t ht).integrableOn)
    (fun v t ht ↦ (hδft_x_int v t ht).integrableOn)
    (fun x _ v r ↦ hδf_t_diff x v r)
    (fun v t ht ↦ by
      obtain ⟨ε, hε, b, hb, hle⟩ := hδft_dom v t ht
      exact ⟨ε, hε, b, hb.integrableOn, fun x _ r hr ↦ hle x r hr⟩)
    (fun v t ht ↦ by
      rw [spaceFourierOn_univ, spaceFourierOn_univ]
      exact spaceFourier_ofReal_deriv (hδf_x_int v t) (fun x ↦ hδf_x_diff x v t)
        (hδfx_x_int v t ht) ξ)
    (fun t _ ↦ by simp) (fun t _ ↦ by simp [spaceFourierOn_def])
    (fun t ht ↦ (hE_int t ht).integrableOn) (fun t ht ↦ (hH_int t ht).integrableOn)
    (spaceFourierOn_poisson_univ hE_int (fun t _ x ↦ hE_diff x t) hpoisson_pt
      (fun t ht ↦ (hδf_prod t ht).integral_prod_left))
    (fun t ↦ by simpa only [spaceFourierOn_univ] using spaceFourier_freeStreamDensity hδf₀_prod ξ t)
    hEH_int (fun _ _ ↦ IntervalIntegrable.zero) hδρ_lap hH_lap
    (by simp : IntegrableOn (fun t ↦ (0 : ℝ → ℂ) t * Complex.exp (-s * t)) (Set.Ioi 0))
    (by simp [spaceFourier_def] :
      IntegrableOn (fun t ↦ spaceFourier 0 (ξ * t) * Complex.exp (-s * t)) (Set.Ioi 0))
    hden
  simpa [timeLaplace_def] using hres

/-- Fourier–Laplace density perturbation formula for the linearized truncated kinetic system
(`eq:truncated kinetic linearized perturb`, `main_v1.tex:656–658`), derived directly from
`isLinearizedTruncatedKineticSol`. -/
theorem truncated_kinetic_linearized_perturb_of_pde
    {N : ℕ} {δfN : ℝ → ℝ → ℝ → ℝ} {δf₀ : ℝ → ℝ → ℝ} {mbar : ℕ → ℝ}
    {mN EN H : ℝ → ℝ → ℝ} {ξ : ℝ} {s : ℂ} (hs : 0 < s.re)
    (hsol : isLinearizedTruncatedKineticSol N δfN mbar mN EN H)
    (hinit : ∀ x v : ℝ, δfN x v 0 = δf₀ x v)
    (hδf_prod : ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (Function.uncurry fun x v ↦ δfN x v t) (volume.prod volume))
    (hδf_x_int : ∀ v r : ℝ, Integrable (fun x ↦ δfN x v r) volume)
    (hδfx_x_int : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (fun x ↦ deriv (fun y ↦ δfN y v t) x) volume)
    (hδft_x_int : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (fun x ↦ deriv (fun s ↦ δfN x v s) t) volume)
    (hδft_dom : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), ∃ ε > 0, ∃ bound : ℝ → ℝ,
      Integrable bound volume ∧
      ∀ x : ℝ, ∀ r ∈ Metric.ball t ε, |deriv (fun s ↦ δfN x v s) r| ≤ bound x)
    (hmN_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ mN x t) volume)
    (hmN'_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ deriv (fun y ↦ mN y t) x) volume)
    (hEN_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ EN x t) volume)
    (hH_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ H x t) volume)
    (hEH_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable
      (fun τ ↦ spaceFourier (fun x ↦ (EN x τ : ℂ)) ξ +
        spaceFourier (fun x ↦ (H x τ : ℂ)) ξ) volume 0 T)
    (hmN_t_int : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun τ ↦ spaceFourier (fun x ↦ (mN x τ : ℂ)) ξ) volume 0 T)
    (hδρ_lap : IntegrableOn
      (fun t ↦ spaceFourier (fun x ↦ ((macroDensity (fun v ↦ δfN x v t) : ℝ) : ℂ)) ξ *
        Complex.exp (-s * t)) (Set.Ioi 0))
    (hH_lap : IntegrableOn
      (fun t ↦ spaceFourier (fun x ↦ (H x t : ℂ)) ξ * Complex.exp (-s * t)) (Set.Ioi 0))
    (hmN_lap : IntegrableOn
      (fun t ↦ spaceFourier (fun x ↦ (mN x t : ℂ)) ξ * Complex.exp (-s * t)) (Set.Ioi 0))
    (hden : 1 + timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s ≠ 0) :
    timeLaplace
        (fun t ↦ spaceFourier (fun x ↦ ((macroDensity (fun v ↦ δfN x v t) : ℝ) : ℂ)) ξ) s =
      timeLaplace
          (fun t ↦ spaceFourier (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) ξ) s -
        (Complex.I * ξ * timeLaplace (fun t ↦ spaceFourier (fun x ↦ (H x t : ℂ)) ξ) s +
          timeLaplace
            (fun t ↦ spaceFourier (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) ξ) s) /
          (1 + timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s) *
          timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s +
        (Complex.I * ξ * Real.sqrt ((N : ℝ) + 1) *
          timeLaplace (fun t ↦ spaceFourier (fun x ↦ (mN x t : ℂ)) ξ) s /
          (1 + timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s)) *
          timeLaplace
            (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn (N + 1) v : ℂ)) (ξ * t)) s := by
  obtain ⟨hδf_t_diff, hδf_x_diff, hmN_diff, hEN_diff, _, hpde, hpoisson_pt⟩ :=
    (isLinearizedTruncatedKineticSol_iff _ _ _ _ _ _).mp hsol
  have hδf₀_prod : Integrable (Function.uncurry fun x v ↦ δf₀ x v) (volume.prod volume) :=
    (hδf_prod 0 (Set.mem_Ici.mpr le_rfl)).congr (Filter.Eventually.of_forall fun p ↦ hinit p.1 p.2)
  let srcT : ℝ → ℂ := fun t ↦ Complex.I * ξ * Real.sqrt ((N : ℝ) + 1) *
    spaceFourierOn Set.univ (fun x ↦ (mN x t : ℂ)) ξ
  have hsrcT_lap : IntegrableOn (fun t ↦ srcT t * Complex.exp (-s * t)) (Set.Ioi 0) := by
    have hrew : (fun t ↦ srcT t * Complex.exp (-s * t)) =
        fun t ↦ (Complex.I * ξ * Real.sqrt ((N : ℝ) + 1)) *
          (spaceFourier (fun x ↦ (mN x t : ℂ)) ξ * Complex.exp (-s * t)) := by
      ext t; dsimp only [srcT]; rw [spaceFourierOn_univ]; ring
    rw [hrew]; exact hmN_lap.const_mul _
  have hres := linearized_perturb_on MeasurableSet.univ (m := mN)
    (c := fun v ↦ Real.sqrt ((N : ℝ) + 1) * hermiteBasisFn (N + 1) v)
    (srcV := fun v ↦ (hermiteBasisFn (N + 1) v : ℂ)) (srcT := srcT)
    hs (integrable_truncatedEquilibrium N mbar) (differentiable_truncatedEquilibrium N mbar)
    (integrable_deriv_truncatedEquilibrium N mbar) (integrable_hermiteBasisFn_complex (N + 1)) hinit
    (fun x v t _ ↦ by have heq := hpde x v t; linarith)
    (fun v t _ ↦ by dsimp only [srcT]; push_cast; ring)
    (fun t ht ↦ by simpa using hδf_prod t ht)
    (fun v r ↦ (hδf_x_int v r).integrableOn)
    (fun v t ht ↦ (hδfx_x_int v t ht).integrableOn)
    (fun v t ht ↦ (hδft_x_int v t ht).integrableOn)
    (fun x _ v r ↦ hδf_t_diff x v r)
    (fun v t ht ↦ by
      obtain ⟨ε, hε, b, hb, hle⟩ := hδft_dom v t ht
      exact ⟨ε, hε, b, hb.integrableOn, fun x _ r hr ↦ hle x r hr⟩)
    (fun v t ht ↦ by
      rw [spaceFourierOn_univ, spaceFourierOn_univ]
      exact spaceFourier_ofReal_deriv (hδf_x_int v t) (fun x ↦ hδf_x_diff x v t)
        (hδfx_x_int v t ht) ξ)
    (fun t ht ↦ (hmN'_int t ht).integrableOn)
    (fun t ht ↦ by
      rw [spaceFourierOn_univ, spaceFourierOn_univ]
      exact spaceFourier_ofReal_deriv (hmN_int t ht) (fun x ↦ hmN_diff x t) (hmN'_int t ht) ξ)
    (fun t ht ↦ (hEN_int t ht).integrableOn) (fun t ht ↦ (hH_int t ht).integrableOn)
    (spaceFourierOn_poisson_univ hEN_int (fun t _ x ↦ hEN_diff x t) hpoisson_pt
      (fun t ht ↦ (hδf_prod t ht).integral_prod_left))
    (fun t ↦ by simpa only [spaceFourierOn_univ] using spaceFourier_freeStreamDensity hδf₀_prod ξ t)
    (fun T hT ↦ by simpa only [spaceFourierOn_univ] using hEH_int T hT)
    (fun T hT ↦ by simpa only [srcT, spaceFourierOn_univ] using (hmN_t_int T hT).const_mul _)
    (by simpa only [spaceFourierOn_univ] using hδρ_lap)
    (by simpa only [spaceFourierOn_univ] using hH_lap)
    hsrcT_lap (integrableOn_spaceFourier_hermiteBasisFn_mul_cexp (N + 1) ξ hs) hden
  have hL_srcT : timeLaplace srcT s =
      Complex.I * ξ * Real.sqrt ((N : ℝ) + 1) *
        timeLaplace (fun t ↦ spaceFourier (fun x ↦ (mN x t : ℂ)) ξ) s := by
    rw [timeLaplace_def, timeLaplace_def, ← integral_const_mul]
    congr 1 with t; dsimp only [srcT]; rw [spaceFourierOn_univ]; ring
  rw [hL_srcT] at hres
  simpa only [spaceFourierOn_univ, div_mul_eq_mul_div] using hres

/-- Periodic Fourier–Laplace density perturbation formula for the linearized Vlasov–Poisson system
on $(a, b]$ (`eq:vp linearized perturb`, `main_v1.tex:203, 642, 840`), derived directly from
`isLinearizedVPSol` and `spaceFourierOn_ofReal_deriv_periodic`. -/
theorem vp_linearized_perturb_of_pde_periodic {a b : ℝ} (hab : a ≤ b)
    {δf : ℝ → ℝ → ℝ → ℝ} {δf₀ : ℝ → ℝ → ℝ} {μ : ℝ → ℝ} {E H : ℝ → ℝ → ℝ}
    {ξ : ℝ} (hper_exp : Complex.exp (-Complex.I * ξ * a) = Complex.exp (-Complex.I * ξ * b))
    {s : ℂ} (hs : 0 < s.re)
    (hsol : isLinearizedVPSol δf μ E H)
    (hinit : ∀ x v : ℝ, δf x v 0 = δf₀ x v)
    (hμ_int : Integrable μ volume) (hμ'_int : Integrable (deriv μ) volume)
    (hδf_per : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), ∀ x : ℝ, δf (x + (b - a)) v t = δf x v t)
    (hδf_prod : ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (Function.uncurry fun x v ↦ δf x v t)
        ((volume.restrict (Set.Ioc a b)).prod volume))
    (hδf_x_int : ∀ v r : ℝ, IntegrableOn (fun x ↦ δf x v r) (Set.Ioc a b))
    (hδfx_x_int : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
      IntervalIntegrable (deriv (fun y ↦ δf y v t)) volume a b)
    (hδft_x_int : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
      IntegrableOn (fun x ↦ deriv (fun s ↦ δf x v s) t) (Set.Ioc a b))
    (hδft_dom : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), ∃ ε > 0, ∃ bound : ℝ → ℝ,
      IntegrableOn bound (Set.Ioc a b) ∧
      ∀ x ∈ Set.Ioc a b, ∀ r ∈ Metric.ball t ε, |deriv (fun s ↦ δf x v s) r| ≤ bound x)
    (hE_per : ∀ t ∈ Set.Ici (0 : ℝ), E a t = E b t)
    (hE_int : ∀ t ∈ Set.Ici (0 : ℝ), IntegrableOn (fun x ↦ E x t) (Set.Ioc a b))
    (hH_int : ∀ t ∈ Set.Ici (0 : ℝ), IntegrableOn (fun x ↦ H x t) (Set.Ioc a b))
    (hEH_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable
      (fun τ ↦ spaceFourierOn (Set.Ioc a b) (fun x ↦ (E x τ : ℂ)) ξ +
        spaceFourierOn (Set.Ioc a b) (fun x ↦ (H x τ : ℂ)) ξ) volume 0 T)
    (hδρ_lap : IntegrableOn
      (fun t ↦ spaceFourierOn (Set.Ioc a b)
        (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) ξ *
        Complex.exp (-s * t)) (Set.Ioi 0))
    (hH_lap : IntegrableOn
      (fun t ↦ spaceFourierOn (Set.Ioc a b) (fun x ↦ (H x t : ℂ)) ξ *
        Complex.exp (-s * t)) (Set.Ioi 0))
    (hden : 1 + timeLaplace (fun t ↦ hatUKernel μ ξ t) s ≠ 0) :
    timeLaplace
        (fun t ↦ spaceFourierOn (Set.Ioc a b)
          (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) ξ) s =
      timeLaplace
          (fun t ↦ spaceFourierOn (Set.Ioc a b)
            (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) ξ) s -
        (Complex.I * ξ *
            timeLaplace (fun t ↦ spaceFourierOn (Set.Ioc a b) (fun x ↦ (H x t : ℂ)) ξ) s +
          timeLaplace
            (fun t ↦ spaceFourierOn (Set.Ioc a b)
              (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) ξ) s) /
          (1 + timeLaplace (fun t ↦ hatUKernel μ ξ t) s) *
          timeLaplace (fun t ↦ hatUKernel μ ξ t) s := by
  obtain ⟨hδf_t_diff, hδf_x_diff, hμ_diff, hE_diff, _, hpde, hpoisson_pt⟩ :=
    (isLinearizedVPSol_iff _ _ _ _).mp hsol
  have hδf₀_per : ∀ v x : ℝ, δf₀ (x + (b - a)) v = δf₀ x v := fun v x ↦ by
    rw [← hinit (x + (b - a)) v, ← hinit x v]
    exact hδf_per v 0 (Set.mem_Ici.mpr le_rfl) x
  have hδf₀_prod : Integrable (Function.uncurry fun x v ↦ δf₀ x v)
      ((volume.restrict (Set.Ioc a b)).prod volume) :=
    (hδf_prod 0 (Set.mem_Ici.mpr le_rfl)).congr (Filter.Eventually.of_forall fun p ↦ hinit p.1 p.2)
  have hres := linearized_perturb_on measurableSet_Ioc (m := fun _ _ ↦ 0) (c := fun _ ↦ 0)
    (srcV := 0) (srcT := 0) hs hμ_int hμ_diff hμ'_int
    (MeasureTheory.integrable_zero ℝ ℂ volume) hinit
    (fun x v t _ ↦ by have heq := hpde x v t; linarith)
    (fun _ _ _ ↦ by simp)
    hδf_prod hδf_x_int
    (fun v t ht ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hδfx_x_int v t ht))
    hδft_x_int (fun x _ v r ↦ hδf_t_diff x v r) hδft_dom
    (fun v t ht ↦ spaceFourierOn_ofReal_deriv_periodic hab (fun x _ ↦ hδf_x_diff x v t)
      (hδfx_x_int v t ht) (by simpa [add_sub_cancel] using (hδf_per v t ht a).symm) ξ hper_exp)
    (fun t _ ↦ by simp) (fun t _ ↦ by simp [spaceFourierOn_def])
    hE_int hH_int
    (spaceFourierOn_poisson_periodic hab hper_exp hE_per (fun t _ x _ ↦ hE_diff x t) hpoisson_pt
      (fun t ht ↦ (hδf_prod t ht).integral_prod_left))
    (spaceFourierOn_freeStreamDensity_periodic hδf₀_per hδf₀_prod ξ hper_exp)
    hEH_int (fun _ _ ↦ IntervalIntegrable.zero) hδρ_lap hH_lap
    (by simp : IntegrableOn (fun t ↦ (0 : ℝ → ℂ) t * Complex.exp (-s * t)) (Set.Ioi 0))
    (by simp [spaceFourier_def] :
      IntegrableOn (fun t ↦ spaceFourier 0 (ξ * t) * Complex.exp (-s * t)) (Set.Ioi 0))
    hden
  simpa [timeLaplace_def] using hres

/-- Periodic Fourier–Laplace density perturbation formula for the linearized truncated kinetic
system on $(a, b]$ (`eq:truncated kinetic linearized perturb`, `main_v1.tex:203, 656–658, 840`),
derived from `isLinearizedTruncatedKineticSol` and `spaceFourierOn_ofReal_deriv_periodic`. -/
theorem truncated_kinetic_linearized_perturb_of_pde_periodic {a b : ℝ} (hab : a ≤ b)
    {N : ℕ} {δfN : ℝ → ℝ → ℝ → ℝ} {δf₀ : ℝ → ℝ → ℝ} {mbar : ℕ → ℝ}
    {mN EN H : ℝ → ℝ → ℝ}
    {ξ : ℝ} (hper_exp : Complex.exp (-Complex.I * ξ * a) = Complex.exp (-Complex.I * ξ * b))
    {s : ℂ} (hs : 0 < s.re)
    (hsol : isLinearizedTruncatedKineticSol N δfN mbar mN EN H)
    (hinit : ∀ x v : ℝ, δfN x v 0 = δf₀ x v)
    (hδf_per : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), ∀ x : ℝ, δfN (x + (b - a)) v t = δfN x v t)
    (hδf_prod : ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (Function.uncurry fun x v ↦ δfN x v t)
        ((volume.restrict (Set.Ioc a b)).prod volume))
    (hδf_x_int : ∀ v r : ℝ, IntegrableOn (fun x ↦ δfN x v r) (Set.Ioc a b))
    (hδfx_x_int : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
      IntervalIntegrable (deriv (fun y ↦ δfN y v t)) volume a b)
    (hδft_x_int : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
      IntegrableOn (fun x ↦ deriv (fun s ↦ δfN x v s) t) (Set.Ioc a b))
    (hδft_dom : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), ∃ ε > 0, ∃ bound : ℝ → ℝ,
      IntegrableOn bound (Set.Ioc a b) ∧
      ∀ x ∈ Set.Ioc a b, ∀ r ∈ Metric.ball t ε, |deriv (fun s ↦ δfN x v s) r| ≤ bound x)
    (hmN_per : ∀ t ∈ Set.Ici (0 : ℝ), mN a t = mN b t)
    (hmN'_int : ∀ t ∈ Set.Ici (0 : ℝ),
      IntervalIntegrable (deriv (fun y ↦ mN y t)) volume a b)
    (hEN_per : ∀ t ∈ Set.Ici (0 : ℝ), EN a t = EN b t)
    (hEN_int : ∀ t ∈ Set.Ici (0 : ℝ), IntegrableOn (fun x ↦ EN x t) (Set.Ioc a b))
    (hH_int : ∀ t ∈ Set.Ici (0 : ℝ), IntegrableOn (fun x ↦ H x t) (Set.Ioc a b))
    (hEH_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable
      (fun τ ↦ spaceFourierOn (Set.Ioc a b) (fun x ↦ (EN x τ : ℂ)) ξ +
        spaceFourierOn (Set.Ioc a b) (fun x ↦ (H x τ : ℂ)) ξ) volume 0 T)
    (hmN_t_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable
      (fun τ ↦ spaceFourierOn (Set.Ioc a b) (fun x ↦ (mN x τ : ℂ)) ξ) volume 0 T)
    (hδρ_lap : IntegrableOn
      (fun t ↦ spaceFourierOn (Set.Ioc a b)
        (fun x ↦ ((macroDensity (fun v ↦ δfN x v t) : ℝ) : ℂ)) ξ *
        Complex.exp (-s * t)) (Set.Ioi 0))
    (hH_lap : IntegrableOn
      (fun t ↦ spaceFourierOn (Set.Ioc a b) (fun x ↦ (H x t : ℂ)) ξ *
        Complex.exp (-s * t)) (Set.Ioi 0))
    (hmN_lap : IntegrableOn
      (fun t ↦ spaceFourierOn (Set.Ioc a b) (fun x ↦ (mN x t : ℂ)) ξ *
        Complex.exp (-s * t)) (Set.Ioi 0))
    (hden : 1 + timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s ≠ 0) :
    timeLaplace
        (fun t ↦ spaceFourierOn (Set.Ioc a b)
          (fun x ↦ ((macroDensity (fun v ↦ δfN x v t) : ℝ) : ℂ)) ξ) s =
      timeLaplace
          (fun t ↦ spaceFourierOn (Set.Ioc a b)
            (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) ξ) s -
        (Complex.I * ξ *
            timeLaplace (fun t ↦ spaceFourierOn (Set.Ioc a b) (fun x ↦ (H x t : ℂ)) ξ) s +
          timeLaplace
            (fun t ↦ spaceFourierOn (Set.Ioc a b)
              (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) ξ) s) /
          (1 + timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s) *
          timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s +
        (Complex.I * ξ * Real.sqrt ((N : ℝ) + 1) *
          timeLaplace (fun t ↦ spaceFourierOn (Set.Ioc a b) (fun x ↦ (mN x t : ℂ)) ξ) s /
          (1 + timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s)) *
          timeLaplace
            (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn (N + 1) v : ℂ)) (ξ * t)) s := by
  obtain ⟨hδf_t_diff, hδf_x_diff, hmN_diff, hEN_diff, _, hpde, hpoisson_pt⟩ :=
    (isLinearizedTruncatedKineticSol_iff _ _ _ _ _ _).mp hsol
  have hδf₀_per : ∀ v x : ℝ, δf₀ (x + (b - a)) v = δf₀ x v := fun v x ↦ by
    rw [← hinit (x + (b - a)) v, ← hinit x v]
    exact hδf_per v 0 (Set.mem_Ici.mpr le_rfl) x
  have hδf₀_prod : Integrable (Function.uncurry fun x v ↦ δf₀ x v)
      ((volume.restrict (Set.Ioc a b)).prod volume) :=
    (hδf_prod 0 (Set.mem_Ici.mpr le_rfl)).congr (Filter.Eventually.of_forall fun p ↦ hinit p.1 p.2)
  let srcT : ℝ → ℂ := fun t ↦ Complex.I * ξ * Real.sqrt ((N : ℝ) + 1) *
    spaceFourierOn (Set.Ioc a b) (fun x ↦ (mN x t : ℂ)) ξ
  have hsrcT_lap : IntegrableOn (fun t ↦ srcT t * Complex.exp (-s * t)) (Set.Ioi 0) := by
    have hrew : (fun t ↦ srcT t * Complex.exp (-s * t)) =
        fun t ↦ (Complex.I * ξ * Real.sqrt ((N : ℝ) + 1)) *
          (spaceFourierOn (Set.Ioc a b) (fun x ↦ (mN x t : ℂ)) ξ * Complex.exp (-s * t)) := by
      ext t; dsimp only [srcT]; ring
    rw [hrew]; exact hmN_lap.const_mul _
  have hres := linearized_perturb_on measurableSet_Ioc (m := mN)
    (c := fun v ↦ Real.sqrt ((N : ℝ) + 1) * hermiteBasisFn (N + 1) v)
    (srcV := fun v ↦ (hermiteBasisFn (N + 1) v : ℂ)) (srcT := srcT)
    hs (integrable_truncatedEquilibrium N mbar) (differentiable_truncatedEquilibrium N mbar)
    (integrable_deriv_truncatedEquilibrium N mbar) (integrable_hermiteBasisFn_complex (N + 1)) hinit
    (fun x v t _ ↦ by have heq := hpde x v t; linarith)
    (fun v t _ ↦ by dsimp only [srcT]; push_cast; ring)
    hδf_prod hδf_x_int
    (fun v t ht ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hδfx_x_int v t ht))
    hδft_x_int (fun x _ v r ↦ hδf_t_diff x v r) hδft_dom
    (fun v t ht ↦ spaceFourierOn_ofReal_deriv_periodic hab (fun x _ ↦ hδf_x_diff x v t)
      (hδfx_x_int v t ht) (by simpa [add_sub_cancel] using (hδf_per v t ht a).symm) ξ hper_exp)
    (fun t ht ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hmN'_int t ht))
    (fun t ht ↦ spaceFourierOn_ofReal_deriv_periodic hab (fun x _ ↦ hmN_diff x t)
      (hmN'_int t ht) (hmN_per t ht) ξ hper_exp)
    hEN_int hH_int
    (spaceFourierOn_poisson_periodic hab hper_exp hEN_per (fun t _ x _ ↦ hEN_diff x t) hpoisson_pt
      (fun t ht ↦ (hδf_prod t ht).integral_prod_left))
    (spaceFourierOn_freeStreamDensity_periodic hδf₀_per hδf₀_prod ξ hper_exp)
    hEH_int (fun T hT ↦ (hmN_t_int T hT).const_mul _) hδρ_lap hH_lap hsrcT_lap
    (integrableOn_spaceFourier_hermiteBasisFn_mul_cexp (N + 1) ξ hs) hden
  have hL_srcT : timeLaplace srcT s =
      Complex.I * ξ * Real.sqrt ((N : ℝ) + 1) *
        timeLaplace (fun t ↦ spaceFourierOn (Set.Ioc a b) (fun x ↦ (mN x t : ℂ)) ξ) s := by
    rw [timeLaplace_def, timeLaplace_def, ← integral_const_mul]
    congr 1 with t; dsimp only [srcT]; ring
  rw [hL_srcT] at hres
  simpa only [div_mul_eq_mul_div] using hres

end Papers.arxiv_2508_18412
