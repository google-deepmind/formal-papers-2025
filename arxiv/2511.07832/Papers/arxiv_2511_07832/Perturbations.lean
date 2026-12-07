module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phanindra Tallapragada, "Flow primitives
   and infinitesimal generators of Perron-Frobenius and Koopman operators", arXiv:2511.07832
   (v2), https://arxiv.org/abs/2511.07832. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_2511_07832.FlowExamples
public import Papers.arxiv_2511_07832.Operators
public import TauCeti.Analysis.ODE.Gronwall

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Dynamics.Flow.Variational

/-!
# Linear Scaling and Parameter Perturbations of Perron-Frobenius and Koopman Operators

This module formalizes Section 3.3 (`\label{sec:params}`) and the parameter-perturbation
analysis of Section 4.2 (`\label{sec:examples2}`) of Phanindra Tallapragada, *"Flow primitives
and infinitesimal generators of Perron-Frobenius and Koopman operators"* (`arXiv:2511.07832v2`),
under standard Lean axioms:

1. **Linear scaling of vector fields**: homogeneity of the Perron-Frobenius and Koopman
   infinitesimal generators under $\dot{x} = \epsilon f(x)$, operator-exponential time scaling
   $e^{t (\epsilon A)} = e^{(\epsilon t) A}$, flow time-rescaling
   $\Phi^{\epsilon f}_t = \Phi^f_{\epsilon t}$, and the resulting Perron-Frobenius and Koopman
   operator scaling identities $\mathcal{P}_2^t = \mathcal{P}_1^{\epsilon t}$ and
   $\mathcal{C}_2^t = \mathcal{C}_1^{\epsilon t}$.
2. **Parameter sensitivity field and second-order Taylor remainder**: definition of the
   first-order parameter sensitivity vector field
   $h(x) = D_p f(x; p_0) q = \sum_j q_j \partial_{p_j} f(x; p_0)$, explicit $O(\epsilon^2)$ Taylor
   remainder bound along $p = p_0 + \epsilon q$, and asymptotic `IsBigO` formulation as
   $\epsilon \to 0$.
3. **Divergence-free preservation**: exact mixed-derivative identity
   $\nabla_x \cdot (D_p f(x; p_0) q) = D_p(\nabla_x \cdot f(x; \cdot))(p_0)(q)$ for jointly $C^2$
   parametric vector fields, proving that divergence-freeness of $x \mapsto f(x; p)$ is inherited
   by both $D_p f(x; p_0) q$ and the linearized vector field $f(x; p_0) + \epsilon D_p f(x; p_0) q$.
4. **Grönwall flow and operator perturbation bounds**: integral Grönwall stability estimate for
   `TauCeti.flowOfLipschitz`, yielding $O(\epsilon^2 |t| e^{L |t|})$ flow, Koopman, and
   divergence-free Perron-Frobenius error bounds between the perturbed flow and its parameter
   linearization.
5. **Section 4.2 benchmarks**: exact identification of `paramSensitivityField` with
   `pendulumPertField` and `duffingPertField`, together with concrete Grönwall flow, Koopman, and
   Perron-Frobenius error bounds for the perturbed simple pendulum.

## Main declarations

- **Linear scaling**: `pfGenerator_const_smul_field`, `koopmanGenerator_const_smul_field`,
  `isDivFree_const_smul_field`, `exp_smul_const_smul`, `lipschitzWith_const_smul_field`,
  `flowOfLipschitz_smul`, `pfDensity_flowOfLipschitz_smul`, `koopmanDensity_flowOfLipschitz_smul`.
- **Parameter sensitivity & Taylor error**: `paramSensitivityField`, `paramSensitivityField_def`,
  `paramSensitivityField_apply`, `paramSensitivityField_eq_sum`,
  `paramSensitivityField_eq_sum_coordDeriv`, `norm_param_taylor_sub_le`,
  `isBigO_param_taylor_zero`.
- **Divergence-free preservation**: `contDiff_paramSensitivityField`,
  `vecDiv_paramSensitivityField`, `isDivFree_paramSensitivityField_of_eventually`,
  `isDivFree_paramSensitivityField`, `isDivFree_linearizedField`.
- **Grönwall flow & operator perturbation bounds**: `norm_flowOfLipschitz_sub_le_gronwall`,
  `norm_flowOfLipschitz_sub_le_gronwall_right`, `norm_flow_param_sub_linearized_le_of_bound`,
  `norm_flow_param_sub_linearized_le`, `abs_koopmanDensity_param_sub_linearized_le`,
  `abs_pfDensity_param_sub_linearized_le_of_isDivFree`, `abs_pfDensity_param_sub_linearized_le`.
- **Section 4.2 benchmarks**: `isDivFree_pendulumField`, `isDivFree_pendulumPertField`,
  `pendulum_paramSensitivityField_eq`, `pendulum_linearized_eq`,
  `norm_pendulumFlow_sub_linearized_le`, `abs_koopmanDensity_pendulum_sub_linearized_le`,
  `abs_pfDensity_pendulum_sub_linearized_le`, `isDivFree_duffingField`,
  `isDivFree_duffingPertField`, `duffing_paramSensitivityField_eq_one`,
  `duffing_paramSensitivityField_eq`, `duffingField_linearized_exact`.

## Source correspondence

Corresponds to `PFK_tallapragada_srep.tex` (`arXiv:2511.07832v2`):
- Section 3.3 (`\label{sec:params}`): Eq. `\eqref{eq:scale}` (line 412), generator scaling
  (line 414), Eq. on line 417 ($\mathcal{P}_2^t = \mathcal{P}_1^{\epsilon t}$) and line 419
  ($\mathcal{C}_2^t = \mathcal{C}_1^{\epsilon t}$), parameter expansion (lines 422–429), and
  divergence-free preservation (line 430).
- Section 4.2 (`\label{sec:examples2}`): perturbed simple pendulum Eqs. `\eqref{eq:pendulum}` and
  `\eqref{eq:pen_approx}` (lines 564–594) and Duffing oscillator Eq. `\eqref{eq:duffing}`
  (lines 611–629).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal InnerProductSpace Asymptotics Nat

noncomputable section

namespace Papers.arxiv_2511_07832

/-! ### 1. Linear Scaling of Vector Fields, Generators, and Flows -/

section LinearScaling

variable {n : ℕ}

/-- Scalar homogeneity of the Perron-Frobenius generator in the vector field:
$\mathcal{A}_{\epsilon f} \rho = \epsilon \mathcal{A}_f \rho$. -/
theorem pfGenerator_const_smul_field (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfGenerator (ε • f) ρ x = ε * pfGenerator f ρ x :=
  pfGenerator_smul_field ε f ρ x

/-- Scalar homogeneity of the Koopman generator in the vector field:
$\mathcal{C}_{\epsilon f} \theta = \epsilon \mathcal{C}_f \theta$. -/
theorem koopmanGenerator_const_smul_field (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGenerator (ε • f) θ x = ε * koopmanGenerator f θ x :=
  koopmanGenerator_smul_field ε f θ x

/-- Constant real scalar multiples preserve `IsDivFree`. -/
theorem isDivFree_const_smul_field (ε : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : IsDivFree f) :
    IsDivFree (ε • f) :=
  isDivFree_smul ε hf

/-- Operator exponential time-rescaling for a scalar-scaled bounded linear generator:
$\exp(t (\epsilon A)) = \exp((\epsilon t) A)$. -/
theorem exp_smul_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (ε t : ℝ) :
    NormedSpace.exp (t • (ε • A)) = NormedSpace.exp ((ε * t) • A) := by
  rw [smul_smul, mul_comm]

/-- A globally `K`-Lipschitz vector field scaled by `ε` is globally `‖ε‖₊ * K`-Lipschitz. -/
theorem lipschitzWith_const_smul_field {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ≥0} {f : E → E} (hf_lip : LipschitzWith K f) (ε : ℝ) :
    LipschitzWith (‖ε‖₊ * K) (ε • f) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [Pi.smul_apply, dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul, coe_nnNorm]
  calc ‖ε‖ * ‖f x - f y‖ ≤ ‖ε‖ * (K * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hf_lip.dist_le_mul x y)
          (norm_nonneg ε)
    _ = ‖ε‖ * K * ‖x - y‖ := by ring

/-- Flow time-rescaling for a linearly scaled vector field $\dot{x} = \epsilon f(x)$:
$\Phi^{\epsilon f}_t(x) = \Phi^f_{\epsilon t}(x)$. -/
theorem flowOfLipschitz_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K : ℝ≥0} {f : E → E} (hf_lip : LipschitzWith K f) (ε : ℝ)
    (hεf_lip : LipschitzWith (‖ε‖₊ * K) (ε • f)) (t : ℝ) (x : E) :
    TauCeti.flowOfLipschitz (ε • f) hεf_lip t x =
      TauCeti.flowOfLipschitz f hf_lip (ε * t) x := by
  let γ : ℝ → E := fun s ↦ TauCeti.flowOfLipschitz f hf_lip (ε * s) x
  have hγ : ∀ s : ℝ, HasDerivAt γ ((ε • f) (γ s)) s := fun s ↦ by
    have hs : HasDerivAt (fun r : ℝ ↦ ε * r) ε s := by
      simpa using (hasDerivAt_id s).const_mul ε
    have hflow := (TauCeti.hasDerivAt_flowOfLipschitz hf_lip x (ε * s)).scomp s hs
    simpa [γ, Function.comp_def] using hflow
  have h0 : γ 0 = x := by simp [γ]
  have heq := TauCeti.eq_flowOfLipschitz hεf_lip hγ t
  rw [h0] at heq
  exact heq.symm

/-- Perron-Frobenius operator time-scaling under linear scaling of the vector field:
$\mathcal{P}^{\epsilon f}_t \rho = \mathcal{P}^f_{\epsilon t} \rho$. -/
theorem pfDensity_flowOfLipschitz_smul {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_lip : LipschitzWith K f) (ε : ℝ)
    (hεf_lip : LipschitzWith (‖ε‖₊ * K) (ε • f))
    (t : ℝ) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pfDensity (TauCeti.flowOfLipschitz (ε • f) hεf_lip) t ρ x =
      pfDensity (TauCeti.flowOfLipschitz f hf_lip) (ε * t) ρ x := by
  have hmap : (TauCeti.flowOfLipschitz (ε • f) hεf_lip (-t) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      TauCeti.flowOfLipschitz f hf_lip (-(ε * t)) := by
    funext y
    rw [flowOfLipschitz_smul hf_lip ε hεf_lip (-t) y, mul_neg]
  rw [pfDensity_def, pfDensity_def, hmap]

/-- Koopman operator time-scaling under linear scaling of the vector field:
$\mathcal{C}^{\epsilon f}_t \theta = \mathcal{C}^f_{\epsilon t} \theta$. -/
theorem koopmanDensity_flowOfLipschitz_smul {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_lip : LipschitzWith K f) (ε : ℝ)
    (hεf_lip : LipschitzWith (‖ε‖₊ * K) (ε • f))
    (t : ℝ) (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    koopmanDensity (TauCeti.flowOfLipschitz (ε • f) hεf_lip) t θ x =
      koopmanDensity (TauCeti.flowOfLipschitz f hf_lip) (ε * t) θ x := by
  rw [koopmanDensity_apply, koopmanDensity_apply, flowOfLipschitz_smul hf_lip ε hεf_lip t x]

end LinearScaling

/-! ### 2. Parameter Sensitivity Field and Second-Order Taylor Remainder -/

section ParameterLinearization

variable {n m : ℕ}

/-- First-order parameter sensitivity vector field
$h(x) = D_p f(x; p_0) q = \sum_{j=1}^m q_j \frac{\partial f}{\partial p_j}(x; p_0)$
for a parameter-dependent vector field `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
EuclideanSpace ℝ (Fin n)` at nominal parameter `p₀` in direction `q`. -/
def paramSensitivityField
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (p₀ q : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (f x) p₀ q

/-- Definitional unfolding of `paramSensitivityField`. -/
lemma paramSensitivityField_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (p₀ q : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    paramSensitivityField f p₀ q x = fderiv ℝ (f x) p₀ q := rfl

/-- Pointwise evaluation of `paramSensitivityField`. -/
@[simp, grind =]
lemma paramSensitivityField_apply
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (p₀ q : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    paramSensitivityField f p₀ q x = fderiv ℝ (f x) p₀ q := rfl

/-- Coordinate partial-derivative expansion of `paramSensitivityField`:
$D_p f(x; p_0) q = \sum_j q_j \partial_{p_j} f(x; p_0)$. -/
theorem paramSensitivityField_eq_sum
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (p₀ q : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    paramSensitivityField f p₀ q x =
      ∑ j : Fin m, q j • fderiv ℝ (fun p ↦ f x p) p₀ (EuclideanSpace.single j 1) :=
  fderiv_apply_eq_sum_coordDeriv (f x) p₀ q

/-- Coordinate partial-derivative expansion of `paramSensitivityField` written with `coordDeriv`.
-/
theorem paramSensitivityField_eq_sum_coordDeriv
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (p₀ q : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    paramSensitivityField f p₀ q x = ∑ j : Fin m, q j • coordDeriv j (f x) p₀ :=
  paramSensitivityField_eq_sum f p₀ q x

/-- `paramSensitivityField` vanishes in the zero parameter-perturbation direction. -/
theorem paramSensitivityField_zero_dir
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (p₀ : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    paramSensitivityField f p₀ 0 x = 0 := by
  simp

/-- Additivity of `paramSensitivityField` in the parameter-perturbation direction `q`. -/
theorem paramSensitivityField_add_dir
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (p₀ q₁ q₂ : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    paramSensitivityField f p₀ (q₁ + q₂) x =
      paramSensitivityField f p₀ q₁ x + paramSensitivityField f p₀ q₂ x := by
  simp

/-- Scalar homogeneity of `paramSensitivityField` in the parameter-perturbation direction `q`. -/
theorem paramSensitivityField_smul_dir
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (p₀ q : EuclideanSpace ℝ (Fin m)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    paramSensitivityField f p₀ (c • q) x = c • paramSensitivityField f p₀ q x := by
  simp

/-- Explicit $O(\epsilon^2)$ Taylor remainder bound for the linear parameter approximation
$f(x; p_0 + \epsilon q) \approx f(x; p_0) + \epsilon D_p f(x; p_0) q$. -/
theorem norm_param_taylor_sub_le
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (p₀ q : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) {ε M : ℝ}
    (hf : ContDiff ℝ 2 (f x))
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ (f x)) (p₀ + (s * ε) • q)‖ ≤ M) :
    ‖f x (p₀ + ε • q) - (f x p₀ + ε • paramSensitivityField f p₀ q x)‖ ≤
      (M / 2) * (ε * ‖q‖) ^ 2 := by
  set v : EuclideanSpace ℝ (Fin n) :=
    f x (p₀ + ε • q) - (f x p₀ + ε • paramSensitivityField f p₀ q x)
  have hM0 : 0 ≤ M :=
    (norm_nonneg _).trans (hM 0 (Set.left_mem_Icc.mpr zero_le_one))
  rcases eq_or_ne v 0 with hv | hv
  · rw [hv, norm_zero]
    positivity
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ w
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
  have hℓ_norm : ‖ℓ‖ ≤ 1 := by
    rw [← hw_norm]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun y ↦ by
      simpa [ℓ] using abs_real_inner_le_norm w y
  have hℓ_v : ℓ v = ‖v‖ := by
    simp only [ℓ, innerSL_apply_apply, w, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hv_pos.ne']
  let γ : ℝ → EuclideanSpace ℝ (Fin m) := fun u ↦ p₀ + u • q
  have hγ_cd : ContDiff ℝ ⊤ γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ_deriv : ∀ u : ℝ, HasDerivAt γ q u := fun u ↦ by
    simpa [γ] using ((hasDerivAt_id u).smul_const q).const_add p₀
  let ψ : ℝ → ℝ := fun u ↦ ℓ (f x (γ u))
  have hψ_cd : ContDiff ℝ 2 ψ := ℓ.contDiff.comp (hf.comp (hγ_cd.of_le le_top))
  have hψ1 : ∀ u : ℝ, HasDerivAt ψ (ℓ (fderiv ℝ (f x) (γ u) q)) u := fun u ↦
    ℓ.hasFDerivAt.comp_hasDerivAt u
      (((hf.differentiable two_ne_zero (γ u)).hasFDerivAt).comp_hasDerivAt u (hγ_deriv u))
  have hderiv1 : deriv ψ = fun u ↦ ℓ (fderiv ℝ (f x) (γ u) q) :=
    funext fun u ↦ (hψ1 u).deriv
  have hg2 : Differentiable ℝ (fderiv ℝ (f x)) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hψ2 : ∀ u : ℝ,
      HasDerivAt (fun r ↦ ℓ (fderiv ℝ (f x) (γ r) q))
        (ℓ (fderiv ℝ (fderiv ℝ (f x)) (γ u) q q)) u := fun u ↦ by
    have hfd_u : HasDerivAt (fun r ↦ fderiv ℝ (f x) (γ r))
        (fderiv ℝ (fderiv ℝ (f x)) (γ u) q) u :=
      (hg2 (γ u)).hasFDerivAt.comp_hasDerivAt u (hγ_deriv u)
    have hfd_apply : HasDerivAt (fun r ↦ fderiv ℝ (f x) (γ r) q)
        (fderiv ℝ (fderiv ℝ (f x)) (γ u) q q) u := by
      simpa using hfd_u.clm_apply (hasDerivAt_const u q)
    exact ℓ.hasFDerivAt.comp_hasDerivAt u hfd_apply
  have hiter2 : ∀ u : ℝ, iteratedDeriv 2 ψ u = ℓ (fderiv ℝ (fderiv ℝ (f x)) (γ u) q q) := by
    intro u
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1]
    exact (hψ2 u).deriv
  have hbound : ∀ u ∈ uIoo (0 : ℝ) ε, |iteratedDeriv 2 ψ u| ≤ M * ‖q‖ ^ 2 := by
    intro u hu
    rcases lt_trichotomy 0 ε with hε | rfl | hε
    · rw [uIoo_of_lt hε] at hu
      have hs : u / ε ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hu.1.le hε.le, (div_le_one hε).mpr hu.2.le⟩
      have hu_eq : γ u = p₀ + ((u / ε) * ε) • q := by
        simp [γ, div_mul_cancel₀ u hε.ne']
      rw [hiter2 u, hu_eq]
      calc |ℓ (fderiv ℝ (fderiv ℝ (f x)) (p₀ + ((u / ε) * ε) • q) q q)|
          ≤ ‖ℓ‖ * ‖fderiv ℝ (fderiv ℝ (f x)) (p₀ + ((u / ε) * ε) • q) q q‖ := by
            simpa [Real.norm_eq_abs] using
              ℓ.le_opNorm (fderiv ℝ (fderiv ℝ (f x)) (p₀ + ((u / ε) * ε) • q) q q)
        _ ≤ 1 * (‖fderiv ℝ (fderiv ℝ (f x)) (p₀ + ((u / ε) * ε) • q)‖ * ‖q‖ * ‖q‖) := by
            refine mul_le_mul hℓ_norm ?_ (norm_nonneg _) zero_le_one
            exact ((fderiv ℝ (fderiv ℝ (f x)) (p₀ + ((u / ε) * ε) • q) q).le_opNorm q).trans
              (mul_le_mul_of_nonneg_right
                ((fderiv ℝ (fderiv ℝ (f x)) (p₀ + ((u / ε) * ε) • q)).le_opNorm q)
                (norm_nonneg q))
        _ ≤ 1 * (M * ‖q‖ * ‖q‖) := by
            gcongr
            exact hM (u / ε) hs
        _ = M * ‖q‖ ^ 2 := by ring
    · simp at hu
    · rw [uIoo_of_gt hε] at hu
      have hs0 : 0 ≤ u / ε := by
        have h1 : 0 ≤ -u := by linarith [hu.2]
        have h2 : 0 ≤ -ε := by linarith
        rw [← neg_div_neg_eq]
        exact div_nonneg h1 h2
      have hs : u / ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0, (div_le_one_of_neg hε).mpr hu.1.le⟩
      have hu_eq : γ u = p₀ + ((u / ε) * ε) • q := by
        simp [γ, div_mul_cancel₀ u hε.ne]
      rw [hiter2 u, hu_eq]
      calc |ℓ (fderiv ℝ (fderiv ℝ (f x)) (p₀ + ((u / ε) * ε) • q) q q)|
          ≤ ‖ℓ‖ * ‖fderiv ℝ (fderiv ℝ (f x)) (p₀ + ((u / ε) * ε) • q) q q‖ := by
            simpa [Real.norm_eq_abs] using
              ℓ.le_opNorm (fderiv ℝ (fderiv ℝ (f x)) (p₀ + ((u / ε) * ε) • q) q q)
        _ ≤ 1 * (‖fderiv ℝ (fderiv ℝ (f x)) (p₀ + ((u / ε) * ε) • q)‖ * ‖q‖ * ‖q‖) := by
            refine mul_le_mul hℓ_norm ?_ (norm_nonneg _) zero_le_one
            exact ((fderiv ℝ (fderiv ℝ (f x)) (p₀ + ((u / ε) * ε) • q) q).le_opNorm q).trans
              (mul_le_mul_of_nonneg_right
                ((fderiv ℝ (fderiv ℝ (f x)) (p₀ + ((u / ε) * ε) • q)).le_opNorm q)
                (norm_nonneg q))
        _ ≤ 1 * (M * ‖q‖ * ‖q‖) := by
            gcongr
            exact hM (u / ε) hs
        _ = M * ‖q‖ ^ 2 := by ring
  have htaylor := TauCeti.abs_sub_taylorWithinEval_le (n := 1)
    (fun u _ ↦ (hψ_cd.of_le (by norm_num)).contDiffAt) hbound
  have hpoly : taylorWithinEval ψ 1 univ 0 ε =
      ℓ (f x p₀ + ε • paramSensitivityField f p₀ q x) := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
      iteratedDeriv_one, Nat.factorial_zero, Nat.cast_zero, zero_add, Nat.cast_one,
      pow_one, smul_eq_mul, hderiv1]
    simp [ψ, γ, map_add, map_smul, mul_comm]
  have hψ_eps : ψ ε = ℓ (f x (p₀ + ε • q)) := rfl
  rw [hψ_eps, hpoly, ← map_sub, hℓ_v, abs_of_pos hv_pos] at htaylor
  calc ‖v‖ ≤ M * ‖q‖ ^ 2 * |ε - 0| ^ (1 + 1) / (1 + 1)! := htaylor
    _ = (M / 2) * (ε * ‖q‖) ^ 2 := by
        simp only [sub_zero, Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat, sq_abs]
        ring

/-- Asymptotic $O(\epsilon^2)$ Taylor expansion of a $C^2$ parameter-dependent vector field around
$\epsilon = 0$:
$f(x; p_0 + \epsilon q) - (f(x; p_0) + \epsilon D_p f(x; p_0) q) = O(\epsilon^2)$. -/
theorem isBigO_param_taylor_zero
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (p₀ q : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (hf : ContDiff ℝ 2 (f x)) :
    (fun ε : ℝ ↦ f x (p₀ + ε • q) - (f x p₀ + ε • paramSensitivityField f p₀ q x))
      =O[𝓝 0] fun ε : ℝ ↦ ε ^ 2 := by
  have hd2_cont : Continuous (fderiv ℝ (fderiv ℝ (f x))) :=
    ((hf.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuous
  have hnorm_cont :
      Continuous (fun u : ℝ ↦ ‖fderiv ℝ (fderiv ℝ (f x)) (p₀ + u • q)‖) :=
    continuous_norm.comp
      (hd2_cont.comp (continuous_const.add (continuous_id.smul continuous_const)))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) 1).exists_bound_of_continuousOn
    hnorm_cont.continuousOn
  have hM0 : 0 ≤ M := by
    have h0 := hM 0 (Metric.mem_closedBall_self zero_le_one)
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h0
    exact (norm_nonneg _).trans h0
  refine Asymptotics.IsBigO.of_bound ((M / 2) * ‖q‖ ^ 2) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with ε hε
  have hε_le : |ε| ≤ 1 := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hε
  have hM_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ (f x)) (p₀ + (s * ε) • q)‖ ≤ M := by
    intro s hs
    have hsε : s * ε ∈ Metric.closedBall (0 : ℝ) 1 := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hs.1]
      calc s * |ε| ≤ 1 * 1 := mul_le_mul hs.2 hε_le (abs_nonneg ε) zero_le_one
        _ = 1 := one_mul 1
    have h := hM (s * ε) hsε
    rwa [Real.norm_of_nonneg (norm_nonneg _)] at h
  have hbound := norm_param_taylor_sub_le f p₀ q x hf hM_seg
  have hC0 : 0 ≤ (M / 2) * ‖q‖ ^ 2 := by positivity
  calc ‖f x (p₀ + ε • q) - (f x p₀ + ε • paramSensitivityField f p₀ q x)‖
      ≤ (M / 2) * (ε * ‖q‖) ^ 2 := hbound
    _ = ((M / 2) * ‖q‖ ^ 2) * ‖ε ^ 2‖ := by
        rw [Real.norm_of_nonneg (sq_nonneg ε)]
        ring

end ParameterLinearization

/-! ### 3. Divergence-Free Preservation Under Parameter Differentiation -/

section DivergencePreservation

variable {n m : ℕ}

/-- If `f` is jointly `ContDiff ℝ 2`, then `paramSensitivityField f p₀ q` is `ContDiff ℝ 1` in the
state variable. -/
theorem contDiff_paramSensitivityField
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (p₀ q : EuclideanSpace ℝ (Fin m)) :
    ContDiff ℝ 1 (paramSensitivityField f p₀ q) := by
  have hfd : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (f y) p₀) :=
    ContDiff.fderiv (𝕜 := ℝ) (f := f) (g := fun _ ↦ p₀) hf contDiff_const le_rfl
  exact hfd.clm_apply contDiff_const

/-- Exact mixed-derivative formula for the spatial divergence of `paramSensitivityField`:
$\nabla_x \cdot (D_p f(x; p_0) q) = D_p (\nabla_x \cdot f(x; \cdot))(p_0)(q)$. -/
theorem vecDiv_paramSensitivityField
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (p₀ q : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    vecDiv (paramSensitivityField f p₀ q) x =
      fderiv ℝ (fun p ↦ vecDiv (fun y ↦ f y p) x) p₀ q := by
  let F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ f z.2 z.1
  have hF : ContDiff ℝ 2 F := hf.comp (contDiff_snd.prodMk contDiff_fst)
  have hF_min : ContDiffAt ℝ (minSmoothness ℝ 2) F (p₀, x) := by
    simpa using hF.contDiffAt
  have hsens_diff : DifferentiableAt ℝ (paramSensitivityField f p₀ q) x :=
    (contDiff_paramSensitivityField hf p₀ q).differentiable one_ne_zero x
  have hslice_cd : ∀ p, ContDiff ℝ 2 (fun y ↦ f y p) := fun p ↦
    hf.comp (contDiff_id.prodMk contDiff_const)
  have hfd_param_cd : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin m) ↦ fderiv ℝ (fun y ↦ F (p, y)) x) :=
    ContDiff.fderiv (𝕜 := ℝ) (f := fun p y ↦ F (p, y)) (g := fun _ ↦ x) hF contDiff_const le_rfl
  have hcoord : ∀ i : Fin n,
      coordDeriv i (fun y ↦ paramSensitivityField f p₀ q y i) x =
        fderiv ℝ (fun p ↦ coordDeriv i (fun y ↦ f y p i) x) p₀ q := by
    intro i
    let eᵢ := EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)
    let πᵢ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i
    let gᵢ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
      fun p ↦ fderiv ℝ (fun y ↦ f y p) x eᵢ
    have hgᵢ_diff : DifferentiableAt ℝ gᵢ p₀ :=
      ((hfd_param_cd.clm_apply contDiff_const).differentiable one_ne_zero p₀)
    have hcomp_π : HasFDerivAt (fun p ↦ gᵢ p i) (πᵢ.comp (fderiv ℝ gᵢ p₀)) p₀ :=
      πᵢ.hasFDerivAt.comp p₀ hgᵢ_diff.hasFDerivAt
    have hcomm := TauCeti.fderiv_fderiv_slice_apply_comm (𝕜 := ℝ) hF_min q eᵢ
    have hgi_eq : (fun p ↦ coordDeriv i (fun y ↦ f y p i) x) = fun p ↦ gᵢ p i := funext fun p ↦
      coordDeriv_component ((hslice_cd p).differentiable two_ne_zero x) i i
    rw [coordDeriv_component hsens_diff i i, hgi_eq, hcomp_π.fderiv,
      ContinuousLinearMap.comp_apply]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hcomm.symm
  have hdiff_coord : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      DifferentiableAt ℝ (fun p ↦ coordDeriv i (fun y ↦ f y p i) x) p₀ := by
    intro i _
    let eᵢ := EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)
    let πᵢ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i
    have hgi_eq : (fun p ↦ coordDeriv i (fun y ↦ f y p i) x) =
        fun p ↦ πᵢ (fderiv ℝ (fun y ↦ f y p) x eᵢ) := funext fun p ↦
      coordDeriv_component ((hslice_cd p).differentiable two_ne_zero x) i i
    rw [hgi_eq]
    exact πᵢ.differentiableAt.comp p₀
      ((hfd_param_cd.clm_apply contDiff_const).differentiable one_ne_zero p₀)
  have hsum_fn : (fun p ↦ vecDiv (fun y ↦ f y p) x) =
      ∑ i : Fin n, fun p ↦ coordDeriv i (fun y ↦ f y p i) x := by
    funext p
    simp [vecDiv_def]
  rw [vecDiv_def, hsum_fn, fderiv_sum hdiff_coord, sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hcoord i

/-- If `f` is jointly `ContDiff ℝ 2` and `x ↦ f x p` is divergence-free for `p` in a neighborhood
of `p₀`, then `paramSensitivityField f p₀ q` is divergence-free. -/
theorem isDivFree_paramSensitivityField_of_eventually
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) {p₀ : EuclideanSpace ℝ (Fin m)}
    (hdiv : ∀ᶠ p in 𝓝 p₀, IsDivFree (fun x ↦ f x p))
    (q : EuclideanSpace ℝ (Fin m)) :
    IsDivFree (paramSensitivityField f p₀ q) := by
  refine ⟨(contDiff_paramSensitivityField hf p₀ q).differentiable one_ne_zero, fun x ↦ ?_⟩
  rw [vecDiv_paramSensitivityField hf p₀ q x]
  have hev : (fun p ↦ vecDiv (fun y ↦ f y p) x) =ᶠ[𝓝 p₀] 0 :=
    hdiv.mono fun p hp ↦ hp.2 x
  rw [hev.fderiv_eq]
  simp

/-- If `f` is jointly `ContDiff ℝ 2` and `x ↦ f x p` is divergence-free for every `p`, then
`paramSensitivityField f p₀ q` is divergence-free. -/
theorem isDivFree_paramSensitivityField
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hdiv : ∀ p, IsDivFree (fun x ↦ f x p))
    (p₀ q : EuclideanSpace ℝ (Fin m)) :
    IsDivFree (paramSensitivityField f p₀ q) :=
  isDivFree_paramSensitivityField_of_eventually hf (Filter.Eventually.of_forall hdiv) q

/-- If `f` is jointly `ContDiff ℝ 2` and `x ↦ f x p` is divergence-free for every `p`, then the
linearized vector field $x \mapsto f(x; p_0) + \epsilon D_p f(x; p_0) q$ is divergence-free. -/
theorem isDivFree_linearizedField
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hdiv : ∀ p, IsDivFree (fun x ↦ f x p))
    (p₀ q : EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    IsDivFree (fun x ↦ f x p₀ + ε • paramSensitivityField f p₀ q x) :=
  isDivFree_add (hdiv p₀) (isDivFree_smul ε (isDivFree_paramSensitivityField hf hdiv p₀ q))

end DivergencePreservation

/-! ### 4. Grönwall Flow and Operator Perturbation Bounds -/

section GronwallPerturbation

private lemma norm_flowOfLipschitz_sub_le_gronwall_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {L K₂ : ℝ≥0} {v₁ v₂ : E → E}
    (hv₁ : LipschitzWith L v₁) (hv₂ : LipschitzWith K₂ v₂) {δ : ℝ}
    (hδ : ∀ y, ‖v₁ y - v₂ y‖ ≤ δ) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    ‖TauCeti.flowOfLipschitz v₁ hv₁ t x - TauCeti.flowOfLipschitz v₂ hv₂ t x‖ ≤
      δ * t * Real.exp (L * t) := by
  let φ₁ : ℝ → E := fun s ↦ TauCeti.flowOfLipschitz v₁ hv₁ s x
  let φ₂ : ℝ → E := fun s ↦ TauCeti.flowOfLipschitz v₂ hv₂ s x
  let d : ℝ → ℝ := fun s ↦ ‖φ₁ s - φ₂ s‖
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ x)
  have hφ₁_cont : Continuous φ₁ :=
    (TauCeti.flowOfLipschitz v₁ hv₁).continuous continuous_id continuous_const
  have hφ₂_cont : Continuous φ₂ :=
    (TauCeti.flowOfLipschitz v₂ hv₂).continuous continuous_id continuous_const
  have hd_cont : Continuous d := continuous_norm.comp (hφ₁_cont.sub hφ₂_cont)
  have hint_diff : Continuous (fun s ↦ ‖v₁ (φ₁ s) - v₂ (φ₂ s)‖) :=
    continuous_norm.comp ((hv₁.continuous.comp hφ₁_cont).sub (hv₂.continuous.comp hφ₂_cont))
  have hint_rhs : Continuous (fun s ↦ δ + (L : ℝ) * d s) :=
    continuous_const.add (continuous_const.mul hd_cont)
  have hgronwall : ∀ r ∈ Set.Icc (0 : ℝ) t, d r ≤ δ * t + (L : ℝ) * ∫ s in (0 : ℝ)..r, d s := by
    intro r hr
    have heq₁ : φ₁ r = x + ∫ s in (0 : ℝ)..r, v₁ (φ₁ s) :=
      TauCeti.flowOfLipschitz_eq_add_integral hv₁ x r
    have heq₂ : φ₂ r = x + ∫ s in (0 : ℝ)..r, v₂ (φ₂ s) :=
      TauCeti.flowOfLipschitz_eq_add_integral hv₂ x r
    have hsub : φ₁ r - φ₂ r = ∫ s in (0 : ℝ)..r, (v₁ (φ₁ s) - v₂ (φ₂ s)) := by
      rw [heq₁, heq₂, add_sub_add_left_eq_sub,
        intervalIntegral.integral_sub (f := fun s ↦ v₁ (φ₁ s)) (g := fun s ↦ v₂ (φ₂ s))
          ((hv₁.continuous.comp hφ₁_cont).intervalIntegrable 0 r)
          ((hv₂.continuous.comp hφ₂_cont).intervalIntegrable 0 r)]
    have hnorm : d r ≤ ∫ s in (0 : ℝ)..r, ‖v₁ (φ₁ s) - v₂ (φ₂ s)‖ := by
      change ‖φ₁ r - φ₂ r‖ ≤ _
      rw [hsub]
      exact intervalIntegral.norm_integral_le_integral_norm hr.1
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) r, ‖v₁ (φ₁ s) - v₂ (φ₂ s)‖ ≤ δ + (L : ℝ) * d s := by
      intro s _
      calc ‖v₁ (φ₁ s) - v₂ (φ₂ s)‖
          ≤ ‖v₁ (φ₁ s) - v₁ (φ₂ s)‖ + ‖v₁ (φ₂ s) - v₂ (φ₂ s)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (L : ℝ) * ‖φ₁ s - φ₂ s‖ + δ := by
            gcongr
            · simpa [dist_eq_norm] using hv₁.dist_le_mul (φ₁ s) (φ₂ s)
            · exact hδ (φ₂ s)
        _ = δ + (L : ℝ) * d s := by ring
    have hint_le : ∫ s in (0 : ℝ)..r, ‖v₁ (φ₁ s) - v₂ (φ₂ s)‖ ≤
        ∫ s in (0 : ℝ)..r, (δ + (L : ℝ) * d s) :=
      intervalIntegral.integral_mono_on hr.1 (hint_diff.intervalIntegrable 0 r)
        (hint_rhs.intervalIntegrable 0 r) hpt
    have hint_eval : ∫ s in (0 : ℝ)..r, (δ + (L : ℝ) * d s) =
        r * δ + (L : ℝ) * ∫ s in (0 : ℝ)..r, d s := by
      rw [intervalIntegral.integral_add (f := fun _ ↦ δ) (g := fun s ↦ (L : ℝ) * d s)
            intervalIntegrable_const ((continuous_const.mul hd_cont).intervalIntegrable 0 r),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        sub_zero, smul_eq_mul]
    have hrt : r * δ ≤ δ * t := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hr.2 hδ0
    linarith [hnorm.trans hint_le, hint_eval]
  have hres := TauCeti.le_mul_exp_of_le_add_mul_integral hd_cont.continuousOn L.2 hgronwall t
    ⟨ht, le_rfl⟩
  simpa [d, φ₁, φ₂] using hres

private lemma flowOfLipschitz_neg_field {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K : ℝ≥0} {v : E → E} (hv : LipschitzWith K v)
    (hv_neg : LipschitzWith K (-v)) (t : ℝ) (x : E) :
    TauCeti.flowOfLipschitz (-v) hv_neg t x = TauCeti.flowOfLipschitz v hv (-t) x := by
  let γ : ℝ → E := fun s ↦ TauCeti.flowOfLipschitz v hv (-s) x
  have hγ : ∀ s : ℝ, HasDerivAt γ ((-v) (γ s)) s := fun s ↦ by
    have h := (TauCeti.hasDerivAt_flowOfLipschitz hv x (-s)).scomp s (hasDerivAt_neg s)
    simpa [γ, Function.comp_def] using h
  have h0 : γ 0 = x := by simp [γ]
  have heq := TauCeti.eq_flowOfLipschitz hv_neg hγ t
  rw [h0] at heq
  exact heq.symm

/-- **Grönwall flow stability bound**: for two globally Lipschitz vector fields `v₁, v₂` on a real
Banach space `E` with `LipschitzWith L v₁` and `∀ y, ‖v₁ y - v₂ y‖ ≤ δ`, their flows satisfy
`‖Φ₁(t, x) - Φ₂(t, x)‖ ≤ δ * |t| * exp(L * |t|)` for all `t ∈ ℝ` and `x ∈ E`. -/
theorem norm_flowOfLipschitz_sub_le_gronwall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {L K₂ : ℝ≥0} {v₁ v₂ : E → E}
    (hv₁ : LipschitzWith L v₁) (hv₂ : LipschitzWith K₂ v₂) {δ : ℝ}
    (hδ : ∀ y, ‖v₁ y - v₂ y‖ ≤ δ) (t : ℝ) (x : E) :
    ‖TauCeti.flowOfLipschitz v₁ hv₁ t x - TauCeti.flowOfLipschitz v₂ hv₂ t x‖ ≤
      δ * |t| * Real.exp (L * |t|) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact norm_flowOfLipschitz_sub_le_gronwall_nonneg hv₁ hv₂ hδ ht x
  · have ht' : 0 ≤ -t := neg_nonneg.mpr ht
    have hv₁' : LipschitzWith L (-v₁) := hv₁.neg
    have hv₂' : LipschitzWith K₂ (-v₂) := hv₂.neg
    have hδ' : ∀ y, ‖(-v₁) y - (-v₂) y‖ ≤ δ := fun y ↦ by
      rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
      exact hδ y
    have h1 := flowOfLipschitz_neg_field hv₁ hv₁' (-t) x
    have h2 := flowOfLipschitz_neg_field hv₂ hv₂' (-t) x
    rw [neg_neg] at h1 h2
    rw [abs_of_nonpos ht, ← h1, ← h2]
    exact norm_flowOfLipschitz_sub_le_gronwall_nonneg hv₁' hv₂' hδ' ht' x

/-- Symmetric Grönwall flow stability bound using the Lipschitz constant `L` of the second vector
field `v₂`. -/
theorem norm_flowOfLipschitz_sub_le_gronwall_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K₁ L : ℝ≥0} {v₁ v₂ : E → E}
    (hv₁ : LipschitzWith K₁ v₁) (hv₂ : LipschitzWith L v₂) {δ : ℝ}
    (hδ : ∀ y, ‖v₁ y - v₂ y‖ ≤ δ) (t : ℝ) (x : E) :
    ‖TauCeti.flowOfLipschitz v₁ hv₁ t x - TauCeti.flowOfLipschitz v₂ hv₂ t x‖ ≤
      δ * |t| * Real.exp (L * |t|) := by
  rw [norm_sub_rev]
  exact norm_flowOfLipschitz_sub_le_gronwall hv₂ hv₁ (fun y ↦ by rw [norm_sub_rev]; exact hδ y) t x

/-- Parameterized flow comparison bound from a uniform $C \epsilon^2$ vector-field residual bound.
-/
theorem norm_flow_param_sub_linearized_le_of_bound {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {p₀ q : EuclideanSpace ℝ (Fin m)} {ε C : ℝ} {L K_lin : ℝ≥0}
    (hC : ∀ y, ‖f y (p₀ + ε • q) - (f y p₀ + ε • paramSensitivityField f p₀ q y)‖ ≤ C * ε ^ 2)
    (hv_pert : LipschitzWith L (fun y ↦ f y (p₀ + ε • q)))
    (hv_lin : LipschitzWith K_lin (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖TauCeti.flowOfLipschitz (fun y ↦ f y (p₀ + ε • q)) hv_pert t x -
      TauCeti.flowOfLipschitz
        (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y) hv_lin t x‖ ≤
      C * ε ^ 2 * |t| * Real.exp (L * |t|) :=
  norm_flowOfLipschitz_sub_le_gronwall hv_pert hv_lin hC t x

/-- Parameterized flow comparison bound between the perturbed flow of $f(x; p_0 + \epsilon q)$ and
the linearized flow of $f(x; p_0) + \epsilon D_p f(x; p_0) q$ under a uniform second-derivative
parameter bound `M`. -/
theorem norm_flow_param_sub_linearized_le {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {p₀ q : EuclideanSpace ℝ (Fin m)} {ε M : ℝ} {L K_lin : ℝ≥0}
    (hf_cont : ∀ y, ContDiff ℝ 2 (f y))
    (hM : ∀ y, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ (f y)) (p₀ + (s * ε) • q)‖ ≤ M)
    (hv_pert : LipschitzWith L (fun y ↦ f y (p₀ + ε • q)))
    (hv_lin : LipschitzWith K_lin (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖TauCeti.flowOfLipschitz (fun y ↦ f y (p₀ + ε • q)) hv_pert t x -
      TauCeti.flowOfLipschitz
        (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y) hv_lin t x‖ ≤
      ((M / 2) * ‖q‖ ^ 2) * ε ^ 2 * |t| * Real.exp (L * |t|) := by
  refine norm_flow_param_sub_linearized_le_of_bound (fun y ↦ ?_) hv_pert hv_lin t x
  calc ‖f y (p₀ + ε • q) - (f y p₀ + ε • paramSensitivityField f p₀ q y)‖
      ≤ (M / 2) * (ε * ‖q‖) ^ 2 := norm_param_taylor_sub_le f p₀ q y (hf_cont y) (hM y)
    _ = ((M / 2) * ‖q‖ ^ 2) * ε ^ 2 := by ring

/-- Koopman operator comparison bound from a uniform $C \epsilon^2$ vector-field residual bound
for a `Kθ`-Lipschitz observable `θ`. -/
theorem abs_koopmanDensity_param_sub_linearized_le_of_bound {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {p₀ q : EuclideanSpace ℝ (Fin m)} {ε C : ℝ} {L K_lin Kθ : ℝ≥0}
    (hC : ∀ y, ‖f y (p₀ + ε • q) - (f y p₀ + ε • paramSensitivityField f p₀ q y)‖ ≤ C * ε ^ 2)
    (hv_pert : LipschitzWith L (fun y ↦ f y (p₀ + ε • q)))
    (hv_lin : LipschitzWith K_lin (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y))
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : LipschitzWith Kθ θ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |koopmanDensity (TauCeti.flowOfLipschitz (fun y ↦ f y (p₀ + ε • q)) hv_pert) t θ x -
      koopmanDensity (TauCeti.flowOfLipschitz
        (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y) hv_lin) t θ x| ≤
      Kθ * C * ε ^ 2 * |t| * Real.exp (L * |t|) := by
  rw [koopmanDensity_apply, koopmanDensity_apply, ← Real.dist_eq]
  calc dist (θ (TauCeti.flowOfLipschitz (fun y ↦ f y (p₀ + ε • q)) hv_pert t x))
        (θ (TauCeti.flowOfLipschitz
          (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y) hv_lin t x))
      ≤ Kθ * dist (TauCeti.flowOfLipschitz (fun y ↦ f y (p₀ + ε • q)) hv_pert t x)
        (TauCeti.flowOfLipschitz
          (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y) hv_lin t x) :=
        hθ.dist_le_mul _ _
    _ = Kθ * ‖TauCeti.flowOfLipschitz (fun y ↦ f y (p₀ + ε • q)) hv_pert t x -
        TauCeti.flowOfLipschitz
          (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y) hv_lin t x‖ := by
        rw [dist_eq_norm]
    _ ≤ Kθ * (C * ε ^ 2 * |t| * Real.exp (L * |t|)) :=
        mul_le_mul_of_nonneg_left
          (norm_flow_param_sub_linearized_le_of_bound hC hv_pert hv_lin t x) Kθ.2
    _ = Kθ * C * ε ^ 2 * |t| * Real.exp (L * |t|) := by ring

/-- Koopman operator comparison bound between the perturbed flow of $f(x; p_0 + \epsilon q)$ and
the linearized flow of $f(x; p_0) + \epsilon D_p f(x; p_0) q$ for a `Kθ`-Lipschitz observable `θ`.
-/
theorem abs_koopmanDensity_param_sub_linearized_le {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {p₀ q : EuclideanSpace ℝ (Fin m)} {ε M : ℝ} {L K_lin Kθ : ℝ≥0}
    (hf_cont : ∀ y, ContDiff ℝ 2 (f y))
    (hM : ∀ y, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ (f y)) (p₀ + (s * ε) • q)‖ ≤ M)
    (hv_pert : LipschitzWith L (fun y ↦ f y (p₀ + ε • q)))
    (hv_lin : LipschitzWith K_lin (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y))
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : LipschitzWith Kθ θ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |koopmanDensity (TauCeti.flowOfLipschitz (fun y ↦ f y (p₀ + ε • q)) hv_pert) t θ x -
      koopmanDensity (TauCeti.flowOfLipschitz
        (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y) hv_lin) t θ x| ≤
      Kθ * ((M / 2) * ‖q‖ ^ 2) * ε ^ 2 * |t| * Real.exp (L * |t|) := by
  refine abs_koopmanDensity_param_sub_linearized_le_of_bound (fun y ↦ ?_) hv_pert hv_lin hθ t x
  calc ‖f y (p₀ + ε • q) - (f y p₀ + ε • paramSensitivityField f p₀ q y)‖
      ≤ (M / 2) * (ε * ‖q‖) ^ 2 := norm_param_taylor_sub_le f p₀ q y (hf_cont y) (hM y)
    _ = ((M / 2) * ‖q‖ ^ 2) * ε ^ 2 := by ring

/-- Divergence-free Perron-Frobenius operator comparison bound from a uniform $C \epsilon^2$
vector-field residual bound for a `Kρ`-Lipschitz density `ρ`. -/
theorem abs_pfDensity_param_sub_linearized_le_of_bound {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {p₀ q : EuclideanSpace ℝ (Fin m)} {ε C : ℝ} {L K_lin Kρ : ℝ≥0}
    (hC : ∀ y, ‖f y (p₀ + ε • q) - (f y p₀ + ε • paramSensitivityField f p₀ q y)‖ ≤ C * ε ^ 2)
    (hv_pert_s : ContDiff ℝ 1 (fun y ↦ f y (p₀ + ε • q)))
    (hv_lin_s : ContDiff ℝ 1 (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y))
    (hdiv_pert : IsDivFree (fun y ↦ f y (p₀ + ε • q)))
    (hdiv_lin : IsDivFree (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y))
    (hv_pert : LipschitzWith L (fun y ↦ f y (p₀ + ε • q)))
    (hv_lin : LipschitzWith K_lin (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : LipschitzWith Kρ ρ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |pfDensity (TauCeti.flowOfLipschitz (fun y ↦ f y (p₀ + ε • q)) hv_pert) t ρ x -
      pfDensity (TauCeti.flowOfLipschitz
        (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y) hv_lin) t ρ x| ≤
      Kρ * C * ε ^ 2 * |t| * Real.exp (L * |t|) := by
  rw [pfDensity_eq_self_of_isDivFree hv_pert hv_pert_s hdiv_pert t ρ x,
    pfDensity_eq_self_of_isDivFree hv_lin hv_lin_s hdiv_lin t ρ x, ← Real.dist_eq]
  calc dist (ρ (TauCeti.flowOfLipschitz (fun y ↦ f y (p₀ + ε • q)) hv_pert (-t) x))
        (ρ (TauCeti.flowOfLipschitz
          (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y) hv_lin (-t) x))
      ≤ Kρ * dist (TauCeti.flowOfLipschitz (fun y ↦ f y (p₀ + ε • q)) hv_pert (-t) x)
        (TauCeti.flowOfLipschitz
          (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y) hv_lin (-t) x) :=
        hρ.dist_le_mul _ _
    _ = Kρ * ‖TauCeti.flowOfLipschitz (fun y ↦ f y (p₀ + ε • q)) hv_pert (-t) x -
        TauCeti.flowOfLipschitz
          (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y) hv_lin (-t) x‖ := by
        rw [dist_eq_norm]
    _ ≤ Kρ * (C * ε ^ 2 * |-t| * Real.exp (L * |-t|)) :=
        mul_le_mul_of_nonneg_left
          (norm_flow_param_sub_linearized_le_of_bound hC hv_pert hv_lin (-t) x) Kρ.2
    _ = Kρ * C * ε ^ 2 * |t| * Real.exp (L * |t|) := by
        rw [abs_neg]
        ring

/-- Divergence-free Perron-Frobenius operator comparison bound between the perturbed flow of
$f(x; p_0 + \epsilon q)$ and the linearized flow of $f(x; p_0) + \epsilon D_p f(x; p_0) q$ for a
`Kρ`-Lipschitz density `ρ`. -/
theorem abs_pfDensity_param_sub_linearized_le_of_isDivFree {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {p₀ q : EuclideanSpace ℝ (Fin m)} {ε M : ℝ} {L K_lin Kρ : ℝ≥0}
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hM : ∀ y, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ (f y)) (p₀ + (s * ε) • q)‖ ≤ M)
    (hdiv_pert : IsDivFree (fun y ↦ f y (p₀ + ε • q)))
    (hdiv_nom : IsDivFree (fun y ↦ f y p₀))
    (hdiv_sens : IsDivFree (paramSensitivityField f p₀ q))
    (hv_pert : LipschitzWith L (fun y ↦ f y (p₀ + ε • q)))
    (hv_lin : LipschitzWith K_lin (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : LipschitzWith Kρ ρ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |pfDensity (TauCeti.flowOfLipschitz (fun y ↦ f y (p₀ + ε • q)) hv_pert) t ρ x -
      pfDensity (TauCeti.flowOfLipschitz
        (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y) hv_lin) t ρ x| ≤
      Kρ * ((M / 2) * ‖q‖ ^ 2) * ε ^ 2 * |t| * Real.exp (L * |t|) := by
  have hv_pert_s : ContDiff ℝ 1 (fun y ↦ f y (p₀ + ε • q)) :=
    (hf.comp (contDiff_id.prodMk contDiff_const)).of_le one_le_two
  have hv_nom_s : ContDiff ℝ 1 (fun y ↦ f y p₀) :=
    (hf.comp (contDiff_id.prodMk contDiff_const)).of_le one_le_two
  have hv_lin_s : ContDiff ℝ 1 (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y) :=
    hv_nom_s.add ((contDiff_const (c := ε)).smul (contDiff_paramSensitivityField hf p₀ q))
  have hdiv_lin : IsDivFree (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y) :=
    isDivFree_add hdiv_nom (isDivFree_smul ε hdiv_sens)
  refine abs_pfDensity_param_sub_linearized_le_of_bound (fun y ↦ ?_) hv_pert_s hv_lin_s
    hdiv_pert hdiv_lin hv_pert hv_lin hρ t x
  have hfy : ContDiff ℝ 2 (f y) := hf.comp (contDiff_const.prodMk contDiff_id)
  calc ‖f y (p₀ + ε • q) - (f y p₀ + ε • paramSensitivityField f p₀ q y)‖
      ≤ (M / 2) * (ε * ‖q‖) ^ 2 := norm_param_taylor_sub_le f p₀ q y hfy (hM y)
    _ = ((M / 2) * ‖q‖ ^ 2) * ε ^ 2 := by ring

/-- Divergence-free Perron-Frobenius operator comparison bound when `x ↦ f x p` is divergence-free
for every parameter `p`. -/
theorem abs_pfDensity_param_sub_linearized_le {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {p₀ q : EuclideanSpace ℝ (Fin m)} {ε M : ℝ} {L K_lin Kρ : ℝ≥0}
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hM : ∀ y, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ (f y)) (p₀ + (s * ε) • q)‖ ≤ M)
    (hdiv : ∀ p, IsDivFree (fun y ↦ f y p))
    (hv_pert : LipschitzWith L (fun y ↦ f y (p₀ + ε • q)))
    (hv_lin : LipschitzWith K_lin (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : LipschitzWith Kρ ρ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |pfDensity (TauCeti.flowOfLipschitz (fun y ↦ f y (p₀ + ε • q)) hv_pert) t ρ x -
      pfDensity (TauCeti.flowOfLipschitz
        (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y) hv_lin) t ρ x| ≤
      Kρ * ((M / 2) * ‖q‖ ^ 2) * ε ^ 2 * |t| * Real.exp (L * |t|) :=
  abs_pfDensity_param_sub_linearized_le_of_isDivFree hf hM (hdiv (p₀ + ε • q)) (hdiv p₀)
    (isDivFree_paramSensitivityField hf hdiv p₀ q) hv_pert hv_lin hρ t x

end GronwallPerturbation

/-! ### 5. Section 4.2 Benchmarks: Perturbed Pendulum and Duffing Oscillator -/

section Benchmarks

/-- The simple pendulum vector field is divergence-free (`IsDivFree`). -/
theorem isDivFree_pendulumField (p : ℝ) : IsDivFree (pendulumField p) :=
  ⟨(contDiff_pendulumField p).differentiable (by simp), fun x ↦ div_pendulumField_eq_zero p x⟩

/-- The pendulum parameter-perturbation vector field is divergence-free (`IsDivFree`). -/
theorem isDivFree_pendulumPertField (p₀ ε : ℝ) : IsDivFree (pendulumPertField p₀ ε) :=
  ⟨(contDiff_pendulumPertField p₀ ε).differentiable (by simp),
    fun x ↦ div_pendulumPertField_eq_zero p₀ ε x⟩

/-- Identification of the abstract parameter sensitivity field for `pendulumField` with
`pendulumPertField p₀ 1`. -/
theorem pendulum_paramSensitivityField_eq (p₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    paramSensitivityField (fun x (p : EuclideanSpace ℝ (Fin 1)) ↦ pendulumField (p 0) x)
      (WithLp.toLp 2 ![p₀]) (WithLp.toLp 2 ![1]) x = pendulumPertField p₀ 1 x := by
  let π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hπ : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0) π₀ (WithLp.toLp 2 ![p₀]) :=
    PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (WithLp.toLp 2 ![p₀]) 0
  have hd : HasDerivAt (fun r : ℝ ↦ pendulumField r x) (pendulumPertField p₀ 1 x)
      ((WithLp.toLp 2 ![p₀] : EuclideanSpace ℝ (Fin 1)) 0) := by
    simpa using hasDerivAt_pendulumField_param p₀ x
  have hcomp := hd.hasFDerivAt.comp (WithLp.toLp 2 ![p₀]) hπ
  rw [paramSensitivityField_apply]
  change (fderiv ℝ ((fun r : ℝ ↦ pendulumField r x) ∘
    fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0) (WithLp.toLp 2 ![p₀])) (WithLp.toLp 2 ![1]) = _
  rw [hcomp.fderiv]
  simp [π₀]

/-- The linearized pendulum vector field `pendulumField p₀ + pendulumPertField p₀ ε` coincides
with `x ↦ pendulumField p₀ x + ε • paramSensitivityField ... x`. -/
theorem pendulum_linearized_eq (p₀ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumField p₀ x +
      ε • paramSensitivityField (fun x (p : EuclideanSpace ℝ (Fin 1)) ↦ pendulumField (p 0) x)
        (WithLp.toLp 2 ![p₀]) (WithLp.toLp 2 ![1]) x =
      (pendulumField p₀ + pendulumPertField p₀ ε) x := by
  rw [pendulum_paramSensitivityField_eq p₀ x, Pi.add_apply, pendulumPertField_smul p₀ ε]
  rfl

/-- Concrete Grönwall flow perturbation bound for the simple pendulum: the perturbed flow
`pendulumFlow (p₀ + ε)` and the linearized flow of `pendulumField p₀ + pendulumPertField p₀ ε`
differ by at most `ε ^ 2 * |t| * exp(max 1 ((p₀ + ε) ^ 2) * |t|)`. -/
theorem norm_pendulumFlow_sub_linearized_le (p₀ ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖pendulumFlow (p₀ + ε) t x -
      TauCeti.flowOfLipschitz (pendulumField p₀ + pendulumPertField p₀ ε)
        ((lipschitzWith_pendulumField p₀).add (lipschitzWith_pendulumPertField p₀ ε)) t x‖ ≤
      ε ^ 2 * |t| * Real.exp (max 1 ((p₀ + ε) ^ 2) * |t|) := by
  have h := norm_flowOfLipschitz_sub_le_gronwall (lipschitzWith_pendulumField (p₀ + ε))
    ((lipschitzWith_pendulumField p₀).add (lipschitzWith_pendulumPertField p₀ ε))
    (norm_pendulumField_sub_pert_le p₀ ε) t x
  have hmax : ((max 1 ((p₀ + ε) ^ 2)).toNNReal : ℝ) = max 1 ((p₀ + ε) ^ 2) :=
    Real.coe_toNNReal _ (le_trans zero_le_one (le_max_left 1 _))
  rw [hmax] at h
  exact h

/-- Concrete Koopman operator perturbation bound for the simple pendulum on any `Kθ`-Lipschitz
observable `θ`. -/
theorem abs_koopmanDensity_pendulum_sub_linearized_le {Kθ : ℝ≥0}
    {θ : EuclideanSpace ℝ (Fin 2) → ℝ} (hθ : LipschitzWith Kθ θ)
    (p₀ ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    |koopmanDensity (pendulumFlow (p₀ + ε)) t θ x -
      koopmanDensity (TauCeti.flowOfLipschitz (pendulumField p₀ + pendulumPertField p₀ ε)
        ((lipschitzWith_pendulumField p₀).add (lipschitzWith_pendulumPertField p₀ ε))) t θ x| ≤
      Kθ * ε ^ 2 * |t| * Real.exp (max 1 ((p₀ + ε) ^ 2) * |t|) := by
  rw [koopmanDensity_apply, koopmanDensity_apply, ← Real.dist_eq]
  calc dist (θ (pendulumFlow (p₀ + ε) t x))
        (θ (TauCeti.flowOfLipschitz (pendulumField p₀ + pendulumPertField p₀ ε)
          ((lipschitzWith_pendulumField p₀).add (lipschitzWith_pendulumPertField p₀ ε)) t x))
      ≤ Kθ * dist (pendulumFlow (p₀ + ε) t x)
        (TauCeti.flowOfLipschitz (pendulumField p₀ + pendulumPertField p₀ ε)
          ((lipschitzWith_pendulumField p₀).add (lipschitzWith_pendulumPertField p₀ ε)) t x) :=
        hθ.dist_le_mul _ _
    _ = Kθ * ‖pendulumFlow (p₀ + ε) t x -
        TauCeti.flowOfLipschitz (pendulumField p₀ + pendulumPertField p₀ ε)
          ((lipschitzWith_pendulumField p₀).add (lipschitzWith_pendulumPertField p₀ ε)) t x‖ := by
        rw [dist_eq_norm]
    _ ≤ Kθ * (ε ^ 2 * |t| * Real.exp (max 1 ((p₀ + ε) ^ 2) * |t|)) :=
        mul_le_mul_of_nonneg_left (norm_pendulumFlow_sub_linearized_le p₀ ε t x) Kθ.2
    _ = Kθ * ε ^ 2 * |t| * Real.exp (max 1 ((p₀ + ε) ^ 2) * |t|) := by ring

/-- Concrete Perron-Frobenius operator perturbation bound for the simple pendulum on any
`Kρ`-Lipschitz density `ρ`. -/
theorem abs_pfDensity_pendulum_sub_linearized_le {Kρ : ℝ≥0}
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : LipschitzWith Kρ ρ)
    (p₀ ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    |pfDensity (pendulumFlow (p₀ + ε)) t ρ x -
      pfDensity (TauCeti.flowOfLipschitz (pendulumField p₀ + pendulumPertField p₀ ε)
        ((lipschitzWith_pendulumField p₀).add (lipschitzWith_pendulumPertField p₀ ε))) t ρ x| ≤
      Kρ * ε ^ 2 * |t| * Real.exp (max 1 ((p₀ + ε) ^ 2) * |t|) := by
  let hv_lin := (lipschitzWith_pendulumField p₀).add (lipschitzWith_pendulumPertField p₀ ε)
  have hlin_s : ContDiff ℝ 1 (pendulumField p₀ + pendulumPertField p₀ ε) :=
    ((contDiff_pendulumField p₀).add (contDiff_pendulumPertField p₀ ε)).of_le le_top
  have hlin_div : IsDivFree (pendulumField p₀ + pendulumPertField p₀ ε) :=
    isDivFree_add (isDivFree_pendulumField p₀) (isDivFree_pendulumPertField p₀ ε)
  have h1 : pfDensity (pendulumFlow (p₀ + ε)) t ρ x = ρ (pendulumFlow (p₀ + ε) (-t) x) :=
    pfDensity_eq_self_of_isDivFree (lipschitzWith_pendulumField (p₀ + ε))
      ((contDiff_pendulumField (p₀ + ε)).of_le le_top)
      (isDivFree_pendulumField (p₀ + ε)) t ρ x
  have h2 : pfDensity (TauCeti.flowOfLipschitz (pendulumField p₀ + pendulumPertField p₀ ε)
      hv_lin) t ρ x =
      ρ (TauCeti.flowOfLipschitz (pendulumField p₀ + pendulumPertField p₀ ε) hv_lin (-t) x) :=
    pfDensity_eq_self_of_isDivFree hv_lin hlin_s hlin_div t ρ x
  rw [h1, h2, ← Real.dist_eq]
  calc dist (ρ (pendulumFlow (p₀ + ε) (-t) x))
        (ρ (TauCeti.flowOfLipschitz (pendulumField p₀ + pendulumPertField p₀ ε) hv_lin (-t) x))
      ≤ Kρ * dist (pendulumFlow (p₀ + ε) (-t) x)
        (TauCeti.flowOfLipschitz (pendulumField p₀ + pendulumPertField p₀ ε) hv_lin (-t) x) :=
        hρ.dist_le_mul _ _
    _ = Kρ * ‖pendulumFlow (p₀ + ε) (-t) x -
        TauCeti.flowOfLipschitz (pendulumField p₀ + pendulumPertField p₀ ε) hv_lin (-t) x‖ := by
        rw [dist_eq_norm]
    _ ≤ Kρ * (ε ^ 2 * |-t| * Real.exp (max 1 ((p₀ + ε) ^ 2) * |-t|)) :=
        mul_le_mul_of_nonneg_left (norm_pendulumFlow_sub_linearized_le p₀ ε (-t) x) Kρ.2
    _ = Kρ * ε ^ 2 * |t| * Real.exp (max 1 ((p₀ + ε) ^ 2) * |t|) := by
        rw [abs_neg]
        ring

/-- The Duffing oscillator vector field is divergence-free (`IsDivFree`). -/
theorem isDivFree_duffingField (p : ℝ) : IsDivFree (duffingField p) :=
  ⟨(contDiff_duffingField p).differentiable (by simp), fun x ↦ div_duffingField_eq_zero p x⟩

/-- The Duffing perturbation vector field is divergence-free (`IsDivFree`). -/
theorem isDivFree_duffingPertField (ε : ℝ) : IsDivFree (duffingPertField ε) :=
  ⟨(contDiff_duffingPertField ε).differentiable (by simp),
    fun x ↦ div_duffingPertField_eq_zero ε x⟩

/-- Identification of the unit parameter sensitivity field for `duffingField` with
`duffingPertField 1`. -/
theorem duffing_paramSensitivityField_eq_one (p₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    paramSensitivityField (fun x (p : EuclideanSpace ℝ (Fin 1)) ↦ duffingField (p 0) x)
      (WithLp.toLp 2 ![p₀]) (WithLp.toLp 2 ![1]) x = duffingPertField 1 x := by
  let π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hπ : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0) π₀ (WithLp.toLp 2 ![p₀]) :=
    PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (WithLp.toLp 2 ![p₀]) 0
  have hd : HasDerivAt (fun r : ℝ ↦ duffingField r x) (duffingPertField 1 x)
      ((WithLp.toLp 2 ![p₀] : EuclideanSpace ℝ (Fin 1)) 0) := by
    have hp₀_eq : ((WithLp.toLp 2 ![p₀] : EuclideanSpace ℝ (Fin 1)) 0) = p₀ := by simp
    rw [hp₀_eq]
    have h0 : HasDerivAt (fun _ : ℝ ↦ x 1) 0 p₀ := hasDerivAt_const p₀ (x 1)
    have h1 : HasDerivAt (fun r : ℝ ↦ x 0 + r * (x 0) ^ 3) (1 * (x 0) ^ 3) p₀ :=
      ((hasDerivAt_id p₀).mul_const ((x 0) ^ 3)).const_add (x 0)
    have hpi : HasDerivAt (fun r ↦ ![x 1, x 0 + r * (x 0) ^ 3]) ![0, 1 * (x 0) ^ 3] p₀ := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · exact h0
      · exact h1
    have hcomp := ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt).comp_hasDerivAt p₀ hpi
    refine hcomp.congr_deriv ?_
    ext i
    fin_cases i <;> simp
  have hcomp := hd.hasFDerivAt.comp (WithLp.toLp 2 ![p₀]) hπ
  rw [paramSensitivityField_apply]
  change (fderiv ℝ ((fun r : ℝ ↦ duffingField r x) ∘
    fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0) (WithLp.toLp 2 ![p₀])) (WithLp.toLp 2 ![1]) = _
  rw [hcomp.fderiv]
  simp [π₀]

/-- Identification of the `ε`-scaled parameter sensitivity field for `duffingField` with
`duffingPertField ε`. -/
theorem duffing_paramSensitivityField_eq (p₀ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ε • paramSensitivityField (fun x (p : EuclideanSpace ℝ (Fin 1)) ↦ duffingField (p 0) x)
      (WithLp.toLp 2 ![p₀]) (WithLp.toLp 2 ![1]) x = duffingPertField ε x := by
  rw [duffing_paramSensitivityField_eq_one p₀ x]
  ext i
  fin_cases i <;> simp

/-- Exact linear parameter decomposition of the Duffing oscillator vector field:
$f(x; p_0 + \epsilon) = f(x; p_0) + \epsilon D_p f(x; p_0) \cdot 1$. -/
theorem duffingField_linearized_exact (p₀ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    duffingField (p₀ + ε) x =
      duffingField p₀ x +
        ε • paramSensitivityField (fun x (p : EuclideanSpace ℝ (Fin 1)) ↦ duffingField (p 0) x)
          (WithLp.toLp 2 ![p₀]) (WithLp.toLp 2 ![1]) x := by
  rw [duffing_paramSensitivityField_eq p₀ ε x, duffingField_add p₀ ε, Pi.add_apply]

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: for nominal parameter `p₀ = 1` and
perturbation `ε = 1 / 10`, the perturbed pendulum field, nominal pendulum field, and parameter
sensitivity field are all divergence-free, the sensitivity field is nonzero at `(π / 2, 0)`, and
the perturbed flow tracks the linearized flow within the Grönwall bound. -/
theorem pendulum_perturbation_witness :
    ∃ (p₀ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      ε ≠ 0 ∧
      IsDivFree (pendulumField (p₀ + ε)) ∧
      IsDivFree (pendulumField p₀) ∧
      IsDivFree (pendulumPertField p₀ ε) ∧
      paramSensitivityField (fun x (p : EuclideanSpace ℝ (Fin 1)) ↦ pendulumField (p 0) x)
        (WithLp.toLp 2 ![p₀]) (WithLp.toLp 2 ![1]) x₀ ≠ 0 ∧
      ∀ t : ℝ, ‖pendulumFlow (p₀ + ε) t x₀ -
        TauCeti.flowOfLipschitz (pendulumField p₀ + pendulumPertField p₀ ε)
          ((lipschitzWith_pendulumField p₀).add (lipschitzWith_pendulumPertField p₀ ε)) t x₀‖ ≤
        ε ^ 2 * |t| * Real.exp (max 1 ((p₀ + ε) ^ 2) * |t|) := by
  refine ⟨1, 1 / 10, WithLp.toLp 2 ![Real.pi / 2, 0], by norm_num,
    isDivFree_pendulumField _, isDivFree_pendulumField 1, isDivFree_pendulumPertField 1 _,
    ?_, fun t ↦ norm_pendulumFlow_sub_linearized_le 1 (1 / 10) t _⟩
  rw [pendulum_paramSensitivityField_eq]
  intro hzero
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hzero
  simp [Real.sin_pi_div_two] at h1

end Benchmarks

end Papers.arxiv_2511_07832
