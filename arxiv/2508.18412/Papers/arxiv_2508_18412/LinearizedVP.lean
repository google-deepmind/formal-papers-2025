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
public import Papers.arxiv_2508_18412.FourierLaplace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Linearized Vlasov–Poisson and Truncated Kinetic Equations in Fourier–Laplace Coordinates

This module formalizes the linearized Vlasov–Poisson and truncated kinetic PDEs, the free-stream
density and response kernel $\widehat{U}(\xi, t) = t\,\widehat{\mu}(t\xi)$, and the unified
Fourier–Laplace Duhamel–Volterra solver from Section 3.2 (`main_v1.tex`, lines 619–663) of
`arXiv:2508.18412v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_18412.isLinearizedVPSol`,
  `Papers.arxiv_2508_18412.truncatedEquilibrium`,
  `Papers.arxiv_2508_18412.isLinearizedTruncatedKineticSol`: classical solution predicates for
  `eq:linearized vp` and `eq:linearized truncated kinetic eqn`.
- `Papers.arxiv_2508_18412.freeStreamDist`, `Papers.arxiv_2508_18412.freeStreamDensity`:
  free-stream distribution $\delta f_F(x, v, t) = \delta f_0(x - vt, v)$ and density
  $\delta\rho_F$ (`drhoF`).
- `Papers.arxiv_2508_18412.hatUKernel`,
  `Papers.arxiv_2508_18412.hatUKernel_truncatedEquilibrium_eq`: linearized response kernel
  $\widehat{U}(\xi, t) = t\,\widehat{\mu}(t\xi)$ (`hatU`) and its Hermite expansion
  $\widehat{U}_{N-1}$.
- `Papers.arxiv_2508_18412.laplace_duhamel_solve`,
  `Papers.arxiv_2508_18412.hasDerivAt_spaceFourier`,
  `Papers.arxiv_2508_18412.spaceFourier_freeStreamDensity`,
  `Papers.arxiv_2508_18412.spaceFourier_macroDensity_swap`: Fourier–Laplace Volterra/Duhamel
  solution identity and spatial-Fourier exchange lemmas.

## Source correspondence

- Linearized Vlasov–Poisson and truncated kinetic equations (`eq:linearized vp`,
  `eq:linearized truncated kinetic eqn`, `main_v1.tex:624–630`): `isLinearizedVPSol`,
  `truncatedEquilibrium`, `isLinearizedTruncatedKineticSol`.
- Free-stream perturbation density and response kernel (`hatU`, `drhoF`,
  `main_v1.tex:645–663`): `freeStreamDist`, `freeStreamDensity`, `hatUKernel`,
  `hatUKernel_truncatedEquilibrium_eq`.
- Duhamel–Volterra Fourier–Laplace reduction (`main_v1.tex:640–659`):
  `laplace_duhamel_solve`, `hasDerivAt_spaceFourier`, `spaceFourier_freeStreamDensity`,
  `spaceFourier_macroDensity_swap`.
-/

public section

namespace Papers.arxiv_2508_18412

open MeasureTheory Filter Topology Real Complex

/-! ### 1. Linearized Equations, Free-Stream Density, and Response Kernels -/

/-- Classical solution predicate for the linearized 1D Vlasov–Poisson system (`eq:linearized vp`,
`main_v1.tex:624–626, 633`):
$\partial_t \delta f + v\partial_x \delta f + (E + H)\partial_v \mu = 0$ and
$\partial_x E = \delta\rho := \int_{\mathbb{R}} \delta f\,dv$. -/
def isLinearizedVPSol (δf : ℝ → ℝ → ℝ → ℝ) (μ : ℝ → ℝ) (E H : ℝ → ℝ → ℝ) : Prop :=
  (∀ x v t : ℝ, DifferentiableAt ℝ (fun s ↦ δf x v s) t) ∧
  (∀ x v t : ℝ, DifferentiableAt ℝ (fun y ↦ δf y v t) x) ∧
  Differentiable ℝ μ ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ E y t) x) ∧
  (∀ x t : ℝ, Integrable (fun v ↦ δf x v t) volume) ∧
  (∀ x v t : ℝ,
    deriv (fun s ↦ δf x v s) t + v * deriv (fun y ↦ δf y v t) x +
      (E x t + H x t) * deriv μ v = 0) ∧
  (∀ x t : ℝ, deriv (fun y ↦ E y t) x = macroDensity (fun v ↦ δf x v t))

theorem isLinearizedVPSol_def (δf : ℝ → ℝ → ℝ → ℝ) (μ : ℝ → ℝ) (E H : ℝ → ℝ → ℝ) :
    isLinearizedVPSol δf μ E H =
      ((∀ x v t : ℝ, DifferentiableAt ℝ (fun s ↦ δf x v s) t) ∧
      (∀ x v t : ℝ, DifferentiableAt ℝ (fun y ↦ δf y v t) x) ∧
      Differentiable ℝ μ ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ E y t) x) ∧
      (∀ x t : ℝ, Integrable (fun v ↦ δf x v t) volume) ∧
      (∀ x v t : ℝ,
        deriv (fun s ↦ δf x v s) t + v * deriv (fun y ↦ δf y v t) x +
          (E x t + H x t) * deriv μ v = 0) ∧
      (∀ x t : ℝ, deriv (fun y ↦ E y t) x = macroDensity (fun v ↦ δf x v t))) := by
  unfold isLinearizedVPSol; rfl

@[simp]
theorem isLinearizedVPSol_iff (δf : ℝ → ℝ → ℝ → ℝ) (μ : ℝ → ℝ) (E H : ℝ → ℝ → ℝ) :
    isLinearizedVPSol δf μ E H ↔
      ((∀ x v t : ℝ, DifferentiableAt ℝ (fun s ↦ δf x v s) t) ∧
      (∀ x v t : ℝ, DifferentiableAt ℝ (fun y ↦ δf y v t) x) ∧
      Differentiable ℝ μ ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ E y t) x) ∧
      (∀ x t : ℝ, Integrable (fun v ↦ δf x v t) volume) ∧
      (∀ x v t : ℝ,
        deriv (fun s ↦ δf x v s) t + v * deriv (fun y ↦ δf y v t) x +
          (E x t + H x t) * deriv μ v = 0) ∧
      (∀ x t : ℝ, deriv (fun y ↦ E y t) x = macroDensity (fun v ↦ δf x v t))) := by
  rw [isLinearizedVPSol_def]

/-- Truncated Hermite equilibrium $\mu_{N-1}(v) = \sum_{n=0}^{N-1} \bar{m}_n \mathcal{H}_n(v)$
(`eq:linearized truncated kinetic eqn`, `main_v1.tex:629`). -/
noncomputable def truncatedEquilibrium (N : ℕ) (mbar : ℕ → ℝ) (v : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, mbar n * hermiteBasisFn n v

theorem truncatedEquilibrium_def (N : ℕ) (mbar : ℕ → ℝ) (v : ℝ) :
    truncatedEquilibrium N mbar v = ∑ n ∈ Finset.range N, mbar n * hermiteBasisFn n v := by
  unfold truncatedEquilibrium; rfl

/-- Classical solution predicate for the linearized truncated kinetic equation
(`eq:linearized truncated kinetic eqn`, `main_v1.tex:628–630`):
$\partial_t \delta f_N + v\partial_x \delta f_N + (E_N + H)\partial_v \mu_{N-1}
= \sqrt{N+1}\,\partial_x m_N^N\,\mathcal{H}_{N+1}(v)$ and
$\partial_x E_N = \delta\rho_N := \int_{\mathbb{R}} \delta f_N\,dv$. -/
def isLinearizedTruncatedKineticSol (N : ℕ) (δfN : ℝ → ℝ → ℝ → ℝ) (mbar : ℕ → ℝ)
    (mN : ℝ → ℝ → ℝ) (EN H : ℝ → ℝ → ℝ) : Prop :=
  (∀ x v t : ℝ, DifferentiableAt ℝ (fun s ↦ δfN x v s) t) ∧
  (∀ x v t : ℝ, DifferentiableAt ℝ (fun y ↦ δfN y v t) x) ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ mN y t) x) ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ EN y t) x) ∧
  (∀ x t : ℝ, Integrable (fun v ↦ δfN x v t) volume) ∧
  (∀ x v t : ℝ,
    deriv (fun s ↦ δfN x v s) t + v * deriv (fun y ↦ δfN y v t) x +
      (EN x t + H x t) * deriv (truncatedEquilibrium N mbar) v =
      Real.sqrt ((N : ℝ) + 1) * deriv (fun y ↦ mN y t) x * hermiteBasisFn (N + 1) v) ∧
  (∀ x t : ℝ, deriv (fun y ↦ EN y t) x = macroDensity (fun v ↦ δfN x v t))

theorem isLinearizedTruncatedKineticSol_def (N : ℕ) (δfN : ℝ → ℝ → ℝ → ℝ) (mbar : ℕ → ℝ)
    (mN : ℝ → ℝ → ℝ) (EN H : ℝ → ℝ → ℝ) :
    isLinearizedTruncatedKineticSol N δfN mbar mN EN H =
      ((∀ x v t : ℝ, DifferentiableAt ℝ (fun s ↦ δfN x v s) t) ∧
      (∀ x v t : ℝ, DifferentiableAt ℝ (fun y ↦ δfN y v t) x) ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ mN y t) x) ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ EN y t) x) ∧
      (∀ x t : ℝ, Integrable (fun v ↦ δfN x v t) volume) ∧
      (∀ x v t : ℝ,
        deriv (fun s ↦ δfN x v s) t + v * deriv (fun y ↦ δfN y v t) x +
          (EN x t + H x t) * deriv (truncatedEquilibrium N mbar) v =
          Real.sqrt ((N : ℝ) + 1) * deriv (fun y ↦ mN y t) x * hermiteBasisFn (N + 1) v) ∧
      (∀ x t : ℝ, deriv (fun y ↦ EN y t) x = macroDensity (fun v ↦ δfN x v t))) := by
  unfold isLinearizedTruncatedKineticSol; rfl

@[simp]
theorem isLinearizedTruncatedKineticSol_iff (N : ℕ) (δfN : ℝ → ℝ → ℝ → ℝ) (mbar : ℕ → ℝ)
    (mN : ℝ → ℝ → ℝ) (EN H : ℝ → ℝ → ℝ) :
    isLinearizedTruncatedKineticSol N δfN mbar mN EN H ↔
      ((∀ x v t : ℝ, DifferentiableAt ℝ (fun s ↦ δfN x v s) t) ∧
      (∀ x v t : ℝ, DifferentiableAt ℝ (fun y ↦ δfN y v t) x) ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ mN y t) x) ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ EN y t) x) ∧
      (∀ x t : ℝ, Integrable (fun v ↦ δfN x v t) volume) ∧
      (∀ x v t : ℝ,
        deriv (fun s ↦ δfN x v s) t + v * deriv (fun y ↦ δfN y v t) x +
          (EN x t + H x t) * deriv (truncatedEquilibrium N mbar) v =
          Real.sqrt ((N : ℝ) + 1) * deriv (fun y ↦ mN y t) x * hermiteBasisFn (N + 1) v) ∧
      (∀ x t : ℝ, deriv (fun y ↦ EN y t) x = macroDensity (fun v ↦ δfN x v t))) := by
  rw [isLinearizedTruncatedKineticSol_def]

/-- Free-stream particle distribution $\delta f_F(x, v, t) = \delta f_0(x - vt, v)$
(`main_v1.tex:652`). -/
def freeStreamDist (δf₀ : ℝ → ℝ → ℝ) (x v t : ℝ) : ℝ :=
  δf₀ (x - v * t) v

theorem freeStreamDist_def (δf₀ : ℝ → ℝ → ℝ) (x v t : ℝ) :
    freeStreamDist δf₀ x v t = δf₀ (x - v * t) v := by
  unfold freeStreamDist; rfl

/-- Free-stream perturbation density
$\delta\rho_F(x, t) = \int_{\mathbb{R}} \delta f_F(x, v, t)\,dv$
(`drhoF`, `main_v1.tex:649–651`). -/
noncomputable def freeStreamDensity (δf₀ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ v : ℝ, freeStreamDist δf₀ x v t

theorem freeStreamDensity_def (δf₀ : ℝ → ℝ → ℝ) (x t : ℝ) :
    freeStreamDensity δf₀ x t = ∫ v : ℝ, freeStreamDist δf₀ x v t := by
  unfold freeStreamDensity; rfl

/-- Linearized response kernel $\widehat{U}(\xi, t) = t\,\widehat{\mu}(t\xi)$
(`hatU`, `main_v1.tex:646, 662`). -/
noncomputable def hatUKernel (μ : ℝ → ℝ) (ξ t : ℝ) : ℂ :=
  (t : ℂ) * spaceFourier (fun v ↦ (μ v : ℂ)) (t * ξ)

theorem hatUKernel_def (μ : ℝ → ℝ) (ξ t : ℝ) :
    hatUKernel μ ξ t = (t : ℂ) * spaceFourier (fun v ↦ (μ v : ℂ)) (t * ξ) := by
  unfold hatUKernel; rfl

/-- Hermite expansion of the truncated response kernel $\widehat{U}_{N-1}(\xi, t)$
(`main_v1.tex:662`). -/
theorem hatUKernel_truncatedEquilibrium_eq (N : ℕ) (mbar : ℕ → ℝ) (ξ t : ℝ) :
    hatUKernel (truncatedEquilibrium N mbar) ξ t =
      (t : ℂ) * ∑ n ∈ Finset.range N,
        (mbar n : ℂ) * spaceFourier (fun v ↦ (hermiteBasisFn n v : ℂ)) (t * ξ) := by
  rw [hatUKernel_def, spaceFourier_def]
  have hint_term : ∀ n ∈ Finset.range N,
      Integrable (fun v : ℝ ↦
        (mbar n : ℂ) * (hermiteBasisFn n v : ℂ) * Complex.exp (-Complex.I * ↑(t * ξ) * ↑v))
        volume := by
    intro n _
    refine ((integrable_hermiteBasisFn_complex n).const_mul (mbar n : ℂ)).norm.mono' ?_ ?_
    · exact ((integrable_hermiteBasisFn_complex n).aestronglyMeasurable.const_mul _).mul
        (by fun_prop : Continuous fun v : ℝ ↦
          Complex.exp (-Complex.I * ↑(t * ξ) * ↑v)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun v ↦ ?_
      have harg : ‖Complex.exp (-Complex.I * ↑(t * ξ) * ↑v)‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [norm_mul, harg, mul_one]
  have hsum_rew :
      (fun v : ℝ ↦ ((truncatedEquilibrium N mbar v : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ↑(t * ξ) * ↑v)) =
      fun v : ℝ ↦ ∑ n ∈ Finset.range N,
        (mbar n : ℂ) * (hermiteBasisFn n v : ℂ) * Complex.exp (-Complex.I * ↑(t * ξ) * ↑v) := by
    ext v
    rw [truncatedEquilibrium_def]
    push_cast
    rw [Finset.sum_mul]
  rw [hsum_rew, MeasureTheory.integral_finsetSum (Finset.range N) hint_term]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [spaceFourier_def, ← integral_const_mul]
  congr 1 with v
  ring

/-! ### 2. Shear Measure Preservation and Fourier–Laplace Duhamel Solver -/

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

private lemma integrableOn_hatUKernel_mul_cexp {μ : ℝ → ℝ} (hμ : Integrable μ volume)
    (ξ : ℝ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t ↦ hatUKernel μ ξ t * Complex.exp (-s * t)) (Set.Ioi 0) := by
  let μC : ℝ → ℂ := fun v ↦ (μ v : ℂ)
  have hμC : Integrable μC volume := Complex.ofRealCLM.integrable_comp hμ
  have hsf_cont : Continuous (fun ω : ℝ ↦ spaceFourier μC ω) := by
    have hrew : (fun ω : ℝ ↦ spaceFourier μC ω) =
        fun ω : ℝ ↦ VectorFourier.fourierIntegral Real.fourierChar volume
          (innerₗ ℝ) μC (ω / (2 * Real.pi)) := by
      ext ω
      rw [spaceFourier_eq_realFourierIntegral, Real.fourier_eq]
      rfl
    rw [hrew]
    refine (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hμC).comp (continuous_id.div_const _)
  have hU_cont : Continuous (fun t : ℝ ↦ hatUKernel μ ξ t) := by
    have hrew : (fun t : ℝ ↦ hatUKernel μ ξ t) =
        fun t : ℝ ↦ (t : ℂ) * spaceFourier μC (t * ξ) := by
      ext t; exact hatUKernel_def μ ξ t
    rw [hrew]
    exact Complex.continuous_ofReal.mul (hsf_cont.comp (continuous_id.mul continuous_const))
  let M : ℝ := ∫ v : ℝ, |μ v|
  let r : ℝ := s.re / 2
  have hr : 0 < r := half_pos hs
  have hdom_int : IntegrableOn (fun t : ℝ ↦ (M / r) * Real.exp (-r * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).const_mul _
  refine hdom_int.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  · exact (hU_cont.mul (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * t)))
      |>.aestronglyMeasurable.restrict
  · have ht0 : 0 < t := ht
    have hsf_le : ‖spaceFourier μC (t * ξ)‖ ≤ M := by
      rw [spaceFourier_def]
      refine norm_integral_le_of_norm_le hμ.abs (Filter.Eventually.of_forall fun v ↦ ?_)
      have harg : ‖Complex.exp (-Complex.I * ↑(t * ξ) * ↑v)‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [norm_mul, harg, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have ht_le : t * Real.exp (-s.re * t) ≤ (1 / r) * Real.exp (-r * t) := by
      have hexp_ge : r * t + 1 ≤ Real.exp (r * t) := Real.add_one_le_exp (r * t)
      have hmul : t ≤ (1 / r) * Real.exp (r * t) := by
        have h1 : r * t ≤ Real.exp (r * t) := by linarith
        calc
          t = (r * t) / r := by field_simp [hr.ne']
          _ ≤ Real.exp (r * t) / r := div_le_div_of_nonneg_right h1 hr.le
          _ = (1 / r) * Real.exp (r * t) := by ring
      calc
        t * Real.exp (-s.re * t)
            ≤ ((1 / r) * Real.exp (r * t)) * Real.exp (-s.re * t) :=
              mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
        _ = (1 / r) * Real.exp (-r * t) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [r]; ring
    rw [norm_mul, hatUKernel_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le,
      Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
    calc
      t * ‖spaceFourier μC (t * ξ)‖ * Real.exp (-s.re * t)
          ≤ t * M * Real.exp (-s.re * t) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left hsf_le ht0.le
      _ = M * (t * Real.exp (-s.re * t)) := by ring
      _ ≤ M * ((1 / r) * Real.exp (-r * t)) :=
            mul_le_mul_of_nonneg_left ht_le (integral_nonneg fun _ ↦ abs_nonneg _)
      _ = (M / r) * Real.exp (-r * t) := by ring

private lemma intervalIntegral_v_swap {ξ t : ℝ} (ht : 0 ≤ t) {g h : ℝ → ℂ}
    (hg : IntervalIntegrable g volume 0 t) (hh : Integrable h volume) :
    Integrable (fun v ↦ ∫ τ in (0 : ℝ)..t, g τ * h v * Complex.exp (-Complex.I * ξ * v * (t - τ)))
      volume ∧
    (∫ v : ℝ, ∫ τ in (0 : ℝ)..t, g τ * h v * Complex.exp (-Complex.I * ξ * v * (t - τ))) =
      ∫ τ in (0 : ℝ)..t, g τ * spaceFourier h (ξ * (t - τ)) := by
  let F : ℝ → ℝ → ℂ := fun τ v ↦ g τ * h v * Complex.exp (-Complex.I * ξ * v * (t - τ))
  have hF_meas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.uIoc 0 t)).prod volume) := by
    have hg_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.1)
        ((volume.restrict (Set.uIoc 0 t)).prod volume) := by
      rw [Set.uIoc_of_le ht]
      exact hg.1.aestronglyMeasurable.comp_fst
    have hh_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ h p.2)
        ((volume.restrict (Set.uIoc 0 t)).prod volume) :=
      hh.aestronglyMeasurable.comp_snd
    have hexp_meas : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * ξ * p.2 * (t - p.1)))
        ((volume.restrict (Set.uIoc 0 t)).prod volume) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (-Complex.I * ξ * p.2 * (t - p.1))).aestronglyMeasurable
    exact (hg_meas.mul hh_meas).mul hexp_meas
  have hprod_bound : Integrable (fun p : ℝ × ℝ ↦ ‖g p.1‖ * ‖h p.2‖)
      ((volume.restrict (Set.uIoc 0 t)).prod volume) := by
    rw [Set.uIoc_of_le ht]
    exact hg.1.norm.mul_prod hh.norm
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc 0 t)).prod volume) := by
    refine hprod_bound.mono' hF_meas (Filter.Eventually.of_forall fun p ↦ ?_)
    have harg : ‖Complex.exp (-Complex.I * ↑ξ * ↑p.2 * (↑t - ↑p.1))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    dsimp only [Function.uncurry, F]
    rw [norm_mul, norm_mul, harg, mul_one]
  refine ⟨?_, ?_⟩
  · have hright := hF_int.integral_prod_right
    refine hright.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only [Function.uncurry, F]
    rw [intervalIntegral.integral_of_le ht, Set.uIoc_of_le ht]
  · rw [← intervalIntegral_integral_swap hF_int]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp only [F]
    have hrew : (fun v : ℝ ↦ g τ * h v * Complex.exp (-Complex.I * ↑ξ * ↑v * (↑t - ↑τ))) =
        fun v : ℝ ↦ g τ * (h v * Complex.exp (-Complex.I * ↑(ξ * (t - τ)) * ↑v)) := by
      ext v
      have hexp : Complex.exp (-Complex.I * ↑ξ * ↑v * (↑t - ↑τ)) =
          Complex.exp (-Complex.I * ↑(ξ * (t - τ)) * ↑v) := by
        congr 1; push_cast; ring
      rw [hexp, mul_assoc]
    rw [hrew, integral_const_mul, spaceFourier_def]

/-- Unified Duhamel–Volterra Fourier–Laplace solution identity (`main_v1.tex:640–659`): solves
$\partial_t \hat{f}(v, t) = -i\xi v \hat{f}(v, t) - (\hat{E}(t) + \hat{H}(t))\mu'(v)
+ \mathrm{src}_T(t)\,\mathrm{src}_V(v)$ coupled with Poisson law $i\xi\hat{E}(t) = \hat{\rho}(t)$
in Laplace coordinates. -/
theorem laplace_duhamel_solve
    {ξ : ℝ} {s : ℂ} (hs : 0 < s.re)
    {eqProfile : ℝ → ℝ}
    (heq_int : Integrable eqProfile volume)
    (heq_diff : Differentiable ℝ eqProfile)
    (heq'_int : Integrable (deriv eqProfile) volume)
    {fHat : ℝ → ℝ → ℂ} {f0Hat srcV : ℝ → ℂ}
    {EHat HHat rhoHat rhoFHat srcT : ℝ → ℂ}
    (hsrcV_int : Integrable srcV volume)
    (hinit : ∀ v : ℝ, fHat v 0 = f0Hat v)
    (hderiv : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fHat v)
        (-Complex.I * ξ * v * fHat v t -
          (EHat t + HHat t) * ((deriv eqProfile v : ℝ) : ℂ) + srcT t * srcV v) t)
    (hpoisson : ∀ t ∈ Set.Ici (0 : ℝ), Complex.I * ξ * EHat t = rhoHat t)
    (hrho : ∀ t ∈ Set.Ici (0 : ℝ), rhoHat t = ∫ v : ℝ, fHat v t)
    (hrhoF : ∀ t ∈ Set.Ici (0 : ℝ),
      rhoFHat t = ∫ v : ℝ, Complex.exp (-Complex.I * ξ * v * t) * f0Hat v)
    (hf0_int : ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (fun v : ℝ ↦ Complex.exp (-Complex.I * ξ * v * t) * f0Hat v) volume)
    (hEH_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable (fun τ ↦ EHat τ + HHat τ) volume 0 T)
    (hsrcT_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable srcT volume 0 T)
    (hrho_lap : IntegrableOn (fun t ↦ rhoHat t * Complex.exp (-s * t)) (Set.Ioi 0))
    (hH_lap : IntegrableOn (fun t ↦ HHat t * Complex.exp (-s * t)) (Set.Ioi 0))
    (hsrcT_lap : IntegrableOn (fun t ↦ srcT t * Complex.exp (-s * t)) (Set.Ioi 0))
    (hsrcV_lap : IntegrableOn (fun t ↦ spaceFourier srcV (ξ * t) * Complex.exp (-s * t))
      (Set.Ioi 0))
    (hden : 1 + timeLaplace (fun t ↦ hatUKernel eqProfile ξ t) s ≠ 0) :
    timeLaplace rhoHat s =
      timeLaplace rhoFHat s -
        (Complex.I * ξ * timeLaplace HHat s + timeLaplace rhoFHat s) /
          (1 + timeLaplace (fun t ↦ hatUKernel eqProfile ξ t) s) *
          timeLaplace (fun t ↦ hatUKernel eqProfile ξ t) s +
        (timeLaplace srcT s / (1 + timeLaplace (fun t ↦ hatUKernel eqProfile ξ t) s)) *
          timeLaplace (fun t ↦ spaceFourier srcV (ξ * t)) s := by
  have hduhamel : ∀ t ∈ Set.Ici (0 : ℝ), ∀ v : ℝ,
      fHat v t =
        Complex.exp (-Complex.I * ξ * v * t) * f0Hat v -
        (∫ τ in (0 : ℝ)..t, (EHat τ + HHat τ) * ((deriv eqProfile v : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ξ * v * (t - τ))) +
        (∫ τ in (0 : ℝ)..t, srcT τ * srcV v * Complex.exp (-Complex.I * ξ * v * (t - τ))) := by
    intro t ht v
    let z : ℝ → ℂ := fun τ ↦ Complex.exp (Complex.I * ξ * v * τ) * fHat v τ
    let z' : ℝ → ℂ := fun τ ↦ Complex.exp (Complex.I * ξ * v * τ) *
      (-(EHat τ + HHat τ) * ((deriv eqProfile v : ℝ) : ℂ) + srcT τ * srcV v)
    have hz_cont : ContinuousOn z (Set.Icc 0 t) := by
      intro τ hτ
      have hexp_cont : Continuous (fun r : ℝ ↦ Complex.exp (Complex.I * ξ * v * r)) := by fun_prop
      exact (hexp_cont.continuousAt.mul (hderiv v τ hτ.1).continuousAt).continuousWithinAt
    have hz_deriv : ∀ τ ∈ Set.Ioo (0 : ℝ) t, HasDerivAt z (z' τ) τ := by
      intro τ hτ
      have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp (Complex.I * ξ * v * r))
          (Complex.I * ξ * v * Complex.exp (Complex.I * ξ * v * τ)) τ := by
        have hlin : HasDerivAt (fun r : ℝ ↦ Complex.I * ξ * v * (r : ℂ))
            (Complex.I * ξ * v) τ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul (Complex.I * ξ * v)
        refine hlin.cexp.congr_deriv ?_; ring
      refine (hexp.mul (hderiv v τ hτ.1.le)).congr_deriv ?_
      dsimp only [z']; ring
    have hz_int : IntervalIntegrable z' volume 0 t := by
      have h1 : IntervalIntegrable
          (fun τ ↦ -(EHat τ + HHat τ) * ((deriv eqProfile v : ℝ) : ℂ) + srcT τ * srcV v)
          volume 0 t :=
        ((hEH_int t ht).neg.mul_const _).add ((hsrcT_int t ht).mul_const _)
      exact h1.continuousOn_mul (g := fun τ ↦ Complex.exp (Complex.I * ξ * v * τ)) (by fun_prop)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hz_cont hz_deriv hz_int
    have hmul := congrArg (fun w : ℂ ↦ Complex.exp (-Complex.I * ξ * v * t) * w) hftc
    dsimp only [z] at hmul
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hinit v] at hmul
    have hL : Complex.exp (-Complex.I * ξ * v * t) *
        (Complex.exp (Complex.I * ξ * v * t) * fHat v t - f0Hat v) =
        fHat v t - Complex.exp (-Complex.I * ξ * v * t) * f0Hat v := by
      rw [mul_sub, ← mul_assoc, ← Complex.exp_add]
      have h0 : -Complex.I * ξ * v * t + Complex.I * ξ * v * t = 0 := by ring
      rw [h0, Complex.exp_zero, one_mul]
    rw [← intervalIntegral.integral_const_mul] at hmul
    have hpull :
        (∫ τ in (0 : ℝ)..t, Complex.exp (-Complex.I * ξ * v * t) * z' τ) =
        -(∫ τ in (0 : ℝ)..t, (EHat τ + HHat τ) * ((deriv eqProfile v : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ξ * v * (t - τ))) +
          (∫ τ in (0 : ℝ)..t, srcT τ * srcV v * Complex.exp (-Complex.I * ξ * v * (t - τ))) := by
      have h1_int : IntervalIntegrable
          (fun τ ↦ (EHat τ + HHat τ) * ((deriv eqProfile v : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ξ * v * (t - τ))) volume 0 t :=
        ((hEH_int t ht).mul_const _).mul_continuousOn (by fun_prop)
      have h2_int : IntervalIntegrable
          (fun τ ↦ srcT τ * srcV v * Complex.exp (-Complex.I * ξ * v * (t - τ))) volume 0 t :=
        ((hsrcT_int t ht).mul_const _).mul_continuousOn (by fun_prop)
      have hcongr :
          (fun τ : ℝ ↦ Complex.exp (-Complex.I * ξ * v * t) * z' τ) =
          fun τ : ℝ ↦
            -((EHat τ + HHat τ) * ((deriv eqProfile v : ℝ) : ℂ) *
                Complex.exp (-Complex.I * ξ * v * (t - τ))) +
              srcT τ * srcV v * Complex.exp (-Complex.I * ξ * v * (t - τ)) := by
        ext τ
        dsimp only [z']
        have hexp : Complex.exp (-Complex.I * ξ * v * t) *
            Complex.exp (Complex.I * ξ * v * τ) =
            Complex.exp (-Complex.I * ξ * v * (t - τ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        calc
          Complex.exp (-Complex.I * ξ * v * t) *
              (Complex.exp (Complex.I * ξ * v * τ) *
                (-(EHat τ + HHat τ) * ((deriv eqProfile v : ℝ) : ℂ) + srcT τ * srcV v))
              = (Complex.exp (-Complex.I * ξ * v * t) * Complex.exp (Complex.I * ξ * v * τ)) *
                  (-(EHat τ + HHat τ) * ((deriv eqProfile v : ℝ) : ℂ) + srcT τ * srcV v) := by
                ring
          _ = Complex.exp (-Complex.I * ξ * v * (t - τ)) *
                (-(EHat τ + HHat τ) * ((deriv eqProfile v : ℝ) : ℂ) + srcT τ * srcV v) := by
                rw [hexp]
          _ = -((EHat τ + HHat τ) * ((deriv eqProfile v : ℝ) : ℂ) *
                  Complex.exp (-Complex.I * ξ * v * (t - τ))) +
                srcT τ * srcV v * Complex.exp (-Complex.I * ξ * v * (t - τ)) := by ring
      have h1_neg : IntervalIntegrable
          (fun τ ↦ -((EHat τ + HHat τ) * ((deriv eqProfile v : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ξ * v * (t - τ)))) volume 0 t :=
        h1_int.neg
      rw [hcongr, intervalIntegral.integral_add h1_neg h2_int, intervalIntegral.integral_neg]
    rw [hL, hpull] at hmul
    exact (eq_add_of_sub_eq hmul.symm).trans (by ring)
  have hvolt : ∀ t ∈ Set.Ici (0 : ℝ),
      rhoHat t =
        rhoFHat t -
          (∫ τ in (0 : ℝ)..t,
            (rhoHat τ + Complex.I * ξ * HHat τ) * hatUKernel eqProfile ξ (t - τ)) +
          (∫ τ in (0 : ℝ)..t, srcT τ * spaceFourier srcV (ξ * (t - τ))) := by
    intro t ht
    have heq'_C : Integrable (fun v ↦ ((deriv eqProfile v : ℝ) : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp heq'_int
    have hsw1 := intervalIntegral_v_swap (ξ := ξ) ht (hEH_int t ht) heq'_C
    have hsw2 := intervalIntegral_v_swap (ξ := ξ) ht (hsrcT_int t ht) hsrcV_int
    rw [hrho t ht]
    have hcongr : (fun v : ℝ ↦ fHat v t) = fun v : ℝ ↦
        Complex.exp (-Complex.I * ξ * v * t) * f0Hat v -
        (∫ τ in (0 : ℝ)..t, (EHat τ + HHat τ) * ((deriv eqProfile v : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ξ * v * (t - τ))) +
        (∫ τ in (0 : ℝ)..t, srcT τ * srcV v * Complex.exp (-Complex.I * ξ * v * (t - τ))) :=
      funext (hduhamel t ht)
    have hsub_v_int : Integrable
        (fun v : ℝ ↦ Complex.exp (-Complex.I * ξ * v * t) * f0Hat v -
          ∫ τ in (0 : ℝ)..t, (EHat τ + HHat τ) * ((deriv eqProfile v : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ξ * v * (t - τ))) volume :=
      (hf0_int t ht).sub hsw1.1
    rw [hcongr, integral_add hsub_v_int hsw2.1,
      integral_sub (hf0_int t ht) hsw1.1, ← hrhoF t ht, hsw1.2, hsw2.2]
    have hibp :
        (∫ τ in (0 : ℝ)..t, (EHat τ + HHat τ) *
          spaceFourier (fun v ↦ ((deriv eqProfile v : ℝ) : ℂ)) (ξ * (t - τ))) =
        ∫ τ in (0 : ℝ)..t,
          (rhoHat τ + Complex.I * ξ * HHat τ) * hatUKernel eqProfile ξ (t - τ) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le ht] at hτ
      rw [spaceFourier_ofReal_deriv heq_int heq_diff heq'_int, hatUKernel_def,
        mul_comm (t - τ) ξ, ← hpoisson τ hτ.1]
      push_cast
      ring
    rw [hibp]
  have hU_lap : IntegrableOn (fun t ↦ hatUKernel eqProfile ξ t * Complex.exp (-s * t))
      (Set.Ioi 0) :=
    integrableOn_hatUKernel_mul_cexp heq_int ξ hs
  have ha_lap : IntegrableOn
      (fun τ ↦ (rhoHat τ + Complex.I * ξ * HHat τ) * Complex.exp (-s * τ)) (Set.Ioi 0) := by
    have hrew : (fun τ ↦ (rhoHat τ + Complex.I * ξ * HHat τ) * Complex.exp (-s * τ)) =
        fun τ ↦ rhoHat τ * Complex.exp (-s * τ) +
          (Complex.I * ξ) * (HHat τ * Complex.exp (-s * τ)) := by
      ext τ; ring
    rw [hrew]
    exact hrho_lap.add (hH_lap.const_mul _)
  have hconv1_lap := integrableOn_causalConv_mul_cexp ha_lap hU_lap
  have hconv2_lap := integrableOn_causalConv_mul_cexp hsrcT_lap hsrcV_lap
  have hrhoF_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      rhoFHat t * Complex.exp (-s * t) =
        rhoHat t * Complex.exp (-s * t) +
          (∫ τ in (0 : ℝ)..t, (rhoHat τ + Complex.I * ξ * HHat τ) *
            hatUKernel eqProfile ξ (t - τ)) * Complex.exp (-s * t) -
          (∫ τ in (0 : ℝ)..t, srcT τ * spaceFourier srcV (ξ * (t - τ))) *
            Complex.exp (-s * t) := by
    intro t ht
    rw [hvolt t (le_of_lt ht)]
    ring
  have hrhoF_lap : IntegrableOn (fun t ↦ rhoFHat t * Complex.exp (-s * t)) (Set.Ioi 0) := by
    refine ((hrho_lap.add hconv1_lap).sub hconv2_lap).congr_fun ?_ measurableSet_Ioi
    intro t ht; exact (hrhoF_eq t ht).symm
  have hlap_eq : timeLaplace rhoHat s =
      timeLaplace rhoFHat s -
        timeLaplace (fun t ↦ ∫ τ in (0 : ℝ)..t,
          (rhoHat τ + Complex.I * ξ * HHat τ) * hatUKernel eqProfile ξ (t - τ)) s +
        timeLaplace (fun t ↦ ∫ τ in (0 : ℝ)..t, srcT τ * spaceFourier srcV (ξ * (t - τ))) s := by
    rw [timeLaplace_def, timeLaplace_def, timeLaplace_def, timeLaplace_def]
    have hsub_int : IntegrableOn
        (fun t ↦ rhoFHat t * Complex.exp (-s * t) -
          (∫ τ in (0 : ℝ)..t,
            (rhoHat τ + Complex.I * ξ * HHat τ) * hatUKernel eqProfile ξ (t - τ)) *
            Complex.exp (-s * t)) (Set.Ioi 0) :=
      hrhoF_lap.sub hconv1_lap
    rw [← integral_sub hrhoF_lap hconv1_lap, ← integral_add hsub_int hconv2_lap]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [hvolt t (le_of_lt ht)]
    ring
  rw [timeLaplace_causalConv ha_lap hU_lap, timeLaplace_causalConv hsrcT_lap hsrcV_lap] at hlap_eq
  have ha_split : timeLaplace (fun τ ↦ rhoHat τ + Complex.I * ξ * HHat τ) s =
      timeLaplace rhoHat s + Complex.I * ξ * timeLaplace HHat s := by
    rw [timeLaplace_def, timeLaplace_def, timeLaplace_def]
    have hrew : (fun τ ↦ (rhoHat τ + Complex.I * ξ * HHat τ) * Complex.exp (-s * τ)) =
        fun τ ↦ rhoHat τ * Complex.exp (-s * τ) +
          (Complex.I * ξ) * (HHat τ * Complex.exp (-s * τ)) := by
      ext τ; ring
    rw [hrew, integral_add hrho_lap (hH_lap.const_mul _), integral_const_mul]
  rw [ha_split] at hlap_eq
  have hsolve : (1 + timeLaplace (fun t ↦ hatUKernel eqProfile ξ t) s) * timeLaplace rhoHat s =
      (1 + timeLaplace (fun t ↦ hatUKernel eqProfile ξ t) s) * timeLaplace rhoFHat s -
        (Complex.I * ξ * timeLaplace HHat s + timeLaplace rhoFHat s) *
          timeLaplace (fun t ↦ hatUKernel eqProfile ξ t) s +
        timeLaplace srcT s * timeLaplace (fun t ↦ spaceFourier srcV (ξ * t)) s := by
    linear_combination hlap_eq
  field_simp [hden]
  linear_combination hsolve

/-- Differentiation under the spatial Fourier integral with respect to time $t$. -/
theorem hasDerivAt_spaceFourier {F : ℝ → ℝ → ℝ} (ξ t : ℝ)
    (hF_x_int : ∀ r : ℝ, Integrable (fun x ↦ F x r) volume)
    (hF_t_diff : ∀ x : ℝ, Differentiable ℝ (fun r ↦ F x r))
    (hFt_x_int : Integrable (fun x ↦ deriv (fun r ↦ F x r) t) volume)
    (hdom : ∃ ε > 0, ∃ bound : ℝ → ℝ, Integrable bound volume ∧
      ∀ x : ℝ, ∀ r ∈ Metric.ball t ε, |deriv (fun s ↦ F x s) r| ≤ bound x) :
    HasDerivAt (fun r ↦ spaceFourier (fun x ↦ (F x r : ℂ)) ξ)
      (spaceFourier (fun x ↦ ((deriv (fun s ↦ F x s) t : ℝ) : ℂ)) ξ) t := by
  obtain ⟨ε, hε, bound, hbound_int, hbound⟩ := hdom
  let G : ℝ → ℝ → ℂ := fun r x ↦ (F x r : ℂ) * Complex.exp (-Complex.I * ξ * x)
  let G' : ℝ → ℝ → ℂ := fun r x ↦ ((deriv (fun s ↦ F x s) r : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ξ * x)
  have hG_meas : ∀ᶠ r in nhds t, AEStronglyMeasurable (G r) volume := by
    refine Filter.Eventually.of_forall fun r ↦ ?_
    exact (Complex.ofRealCLM.integrable_comp (hF_x_int r)).aestronglyMeasurable.mul
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * ξ * x)).aestronglyMeasurable
  have hG_int : Integrable (G t) volume := by
    refine (hF_x_int t).norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact (Complex.ofRealCLM.integrable_comp (hF_x_int t)).aestronglyMeasurable.mul
        (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * ξ * x)).aestronglyMeasurable
    · have harg : ‖Complex.exp (-Complex.I * ↑ξ * ↑x)‖ = 1 := by rw [Complex.norm_exp]; simp
      dsimp only [G]
      rw [norm_mul, harg, mul_one, Complex.norm_real]
  have hG'_meas : AEStronglyMeasurable (G' t) volume :=
    (Complex.ofRealCLM.integrable_comp hFt_x_int).aestronglyMeasurable.mul
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * ξ * x)).aestronglyMeasurable
  have h_le : ∀ᵐ x ∂volume, ∀ r ∈ Metric.ball t ε, ‖G' r x‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x r hr ↦ ?_
    have harg : ‖Complex.exp (-Complex.I * ↑ξ * ↑x)‖ = 1 := by rw [Complex.norm_exp]; simp
    dsimp only [G']
    rw [norm_mul, harg, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hbound x r hr
  have h_deriv : ∀ᵐ x ∂volume, ∀ r ∈ Metric.ball t ε,
      HasDerivAt (fun s ↦ G s x) (G' r x) r := by
    refine Filter.Eventually.of_forall fun x r _ ↦ ?_
    have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hF_t_diff x r).hasDerivAt
    exact hc.mul_const (Complex.exp (-Complex.I * ξ * x))
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hε)
    hG_meas hG_int hG'_meas h_le hbound_int h_deriv).2
  simpa only [G, G', spaceFourier_def] using hmain

/-- Spatial Fourier representation of the free-stream perturbation density
$\widehat{\delta\rho_F}(\xi, t) = \int_{\mathbb{R}} e^{-i\xi v t} \widehat{\delta f_0}(\xi, v)\,dv$.
-/
theorem spaceFourier_freeStreamDensity {δf₀ : ℝ → ℝ → ℝ}
    (hδf₀_prod : Integrable (Function.uncurry fun x v ↦ δf₀ x v) (volume.prod volume))
    (ξ t : ℝ) :
    spaceFourier (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) ξ =
      (∫ v : ℝ, Complex.exp (-Complex.I * ξ * v * t) *
        spaceFourier (fun x ↦ ((δf₀ x v : ℝ) : ℂ)) ξ) ∧
    Integrable (fun v : ℝ ↦ Complex.exp (-Complex.I * ξ * v * t) *
      spaceFourier (fun x ↦ ((δf₀ x v : ℝ) : ℂ)) ξ) volume := by
  have hfree_prod : Integrable (Function.uncurry fun x v ↦ δf₀ (x - v * t) v)
      (volume.prod volume) := by
    have hcomp := ((measurePreserving_shearHomeo t).integrable_comp_emb
      (shearHomeo t).measurableEmbedding).2 hδf₀_prod
    exact hcomp.congr (Filter.Eventually.of_forall fun p ↦ by
      change δf₀ (p.1 - t * p.2) p.2 = δf₀ (p.1 - p.2 * t) p.2
      rw [mul_comm])
  have hprod_C : Integrable (Function.uncurry fun x v : ℝ ↦
      (δf₀ (x - v * t) v : ℂ) * Complex.exp (-Complex.I * ξ * x)) (volume.prod volume) := by
    refine (Complex.ofRealCLM.integrable_comp hfree_prod).norm.mono' ?_ ?_
    · exact (Complex.ofRealCLM.integrable_comp hfree_prod).aestronglyMeasurable.mul
        ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (-Complex.I * ξ * p.1)).aestronglyMeasurable)
    · refine Filter.Eventually.of_forall fun p ↦ ?_
      have harg : ‖Complex.exp (-Complex.I * ↑ξ * ↑p.1)‖ = 1 := by rw [Complex.norm_exp]; simp
      dsimp only [Function.uncurry]
      rw [norm_mul, harg, mul_one]
      exact le_rfl
  have hleft_int : ∀ᵐ x ∂volume, Integrable (fun v ↦ δf₀ (x - v * t) v) volume :=
    hfree_prod.prod_right_ae
  have hswap := integral_integral_swap hprod_C
  have hLHS :
      (∫ x : ℝ, ∫ v : ℝ, (δf₀ (x - v * t) v : ℂ) * Complex.exp (-Complex.I * ξ * x)) =
      spaceFourier (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) ξ := by
    rw [spaceFourier_def]
    refine integral_congr_ae ?_
    filter_upwards [hleft_int] with x hx
    rw [integral_mul_const, freeStreamDensity_def]
    simp_rw [freeStreamDist_def]
    have hcomp : (∫ v : ℝ, (δf₀ (x - v * t) v : ℂ)) =
        ((∫ v : ℝ, δf₀ (x - v * t) v : ℝ) : ℂ) := by
      simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hx
    rw [hcomp]
  have hRHS_eq : ∀ v : ℝ,
      (∫ x : ℝ, (δf₀ (x - v * t) v : ℂ) * Complex.exp (-Complex.I * ξ * x)) =
      Complex.exp (-Complex.I * ξ * v * t) * spaceFourier (fun x ↦ ((δf₀ x v : ℝ) : ℂ)) ξ := by
    intro v
    have hrew : (fun x : ℝ ↦ (δf₀ (x - v * t) v : ℂ) * Complex.exp (-Complex.I * ξ * x)) =
        fun x : ℝ ↦ Complex.exp (-Complex.I * ξ * v * t) *
          ((δf₀ (x - v * t) v : ℂ) *
            Complex.exp (-Complex.I * ξ * ((x - v * t : ℝ) : ℂ))) := by
      ext x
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
    rw [hrew, integral_const_mul,
      integral_sub_right_eq_self (fun y : ℝ ↦ (δf₀ y v : ℂ) * Complex.exp (-Complex.I * ξ * y))
        (v * t),
      spaceFourier_def]
  refine ⟨?_, ?_⟩
  · rw [← hLHS, hswap]
    congr 1 with v
    exact hRHS_eq v
  · have hright := hprod_C.integral_prod_right
    refine hright.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [Function.uncurry]
    exact hRHS_eq v

/-- Fubini exchange between spatial Fourier transform and velocity integration `macroDensity`. -/
theorem spaceFourier_macroDensity_swap {F : ℝ → ℝ → ℝ}
    (hF_prod : Integrable (Function.uncurry F) (volume.prod volume)) (ξ : ℝ) :
    spaceFourier (fun x ↦ ((macroDensity (fun v ↦ F x v) : ℝ) : ℂ)) ξ =
      ∫ v : ℝ, spaceFourier (fun x ↦ (F x v : ℂ)) ξ := by
  have hprod_C : Integrable (Function.uncurry fun x v : ℝ ↦
      (F x v : ℂ) * Complex.exp (-Complex.I * ξ * x)) (volume.prod volume) := by
    refine (Complex.ofRealCLM.integrable_comp hF_prod).norm.mono' ?_ ?_
    · exact (Complex.ofRealCLM.integrable_comp hF_prod).aestronglyMeasurable.mul
        ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (-Complex.I * ξ * p.1)).aestronglyMeasurable)
    · refine Filter.Eventually.of_forall fun p ↦ ?_
      have harg : ‖Complex.exp (-Complex.I * ↑ξ * ↑p.1)‖ = 1 := by rw [Complex.norm_exp]; simp
      dsimp only [Function.uncurry]
      rw [norm_mul, harg, mul_one]
      exact le_rfl
  rw [spaceFourier_def]
  have hLHS :
      (∫ x : ℝ, ((macroDensity (fun v ↦ F x v) : ℝ) : ℂ) * Complex.exp (-Complex.I * ξ * x)) =
      ∫ x : ℝ, ∫ v : ℝ, (F x v : ℂ) * Complex.exp (-Complex.I * ξ * x) := by
    refine integral_congr_ae ?_
    filter_upwards [hF_prod.prod_right_ae] with x hx
    rw [integral_mul_const, macroDensity_def]
    have hcomp : (∫ v : ℝ, (F x v : ℂ)) = ((∫ v : ℝ, F x v : ℝ) : ℂ) := by
      simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hx
    rw [hcomp]
  rw [hLHS, integral_integral_swap hprod_C]
  simp_rw [spaceFourier_def]

end Papers.arxiv_2508_18412
