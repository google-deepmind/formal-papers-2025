module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Yildiz, D. Kayki, E. Gudekli,
   "Continuity Norm Framework for the Evolution of Nonsingular Matrices", arXiv:2507.20742,
   https://arxiv.org/abs/2507.20742v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: L. Yıldız, D. Kaykı, and E. Güdekli,
"Continuity Norm Framework for the Evolution of Nonsingular Matrices", arXiv:2507.20742 (v1),
https://arxiv.org/abs/2507.20742v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, theorems, and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20742.Defs
public import Papers.arxiv_2507_20742.Hamiltonians
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Continuity Norm Framework: Quantum Time-Evolution Operators and Level Crossings

This module formalizes the quantum mechanical time-evolution framework and two-level applications
from Section 4 (Subsections 4.1–4.4) and Section 5 (Subsections 5.2–5.3) of `arXiv:2507.20742v1`
(*Continuity Norm Framework for the Evolution of Nonsingular Matrices*,
L. Yıldız, D. Kaykı, and E. Güdekli):

1. **Quantum time-evolution operator and Schrödinger dynamics
   (`Papers.arxiv_2507_20742.quantumGen`,
   `Papers.arxiv_2507_20742.quantumEvolutionOp`,
   `Papers.arxiv_2507_20742.hasDerivAt_quantumEvolutionOp`,
   `Papers.arxiv_2507_20742.schrodinger_operator_deriv_eq`,
   `Papers.arxiv_2507_20742.quantumEvolutionOp_mem_unitaryGroup`,
   `Papers.arxiv_2507_20742.quantumStateVec`,
   `Papers.arxiv_2507_20742.hasDerivAt_quantumStateVec`,
   `Papers.arxiv_2507_20742.schrodinger_state_deriv_eq`,
   `Papers.arxiv_2507_20742.norm_quantumStateVec_eq`,
   Section 4.1, Eq. (15), and Section 4.2, Eqs. (16)–(19))**:
   solves $i\hbar \frac{d}{dt} U(t) = \hat{H}(t) U(t)$ with $U(t_0) = I$ via skew-Hermitian Dyson
   propagators $A(t) = -\frac{i}{\hbar}\hat{H}(t)$, proves unitarity $U(t) \in \mathrm{U}(n)$
   whenever $\hat{H}(t)$ is Hermitian, and establishes the state-vector Schrödinger equation
   $i\hbar\frac{d}{dt}|\psi(t)\rangle = \hat{H}(t)|\psi(t)\rangle$ and norm preservation
   $\|\psi(t)\| = \|\psi(t_0)\|$ for $\psi(t) = U(t)\psi(t_0)$.
2. **Quantum determinant ODE, exact complex exponential phase, and unimodularity
   (`Papers.arxiv_2507_20742.hasDerivAt_det_quantumEvolutionOp`,
   `Papers.arxiv_2507_20742.det_quantumEvolutionOp_eq_exp`,
   `Papers.arxiv_2507_20742.norm_det_quantumEvolutionOp_eq_one`,
   `Papers.arxiv_2507_20742.re_det_quantumEvolutionOp_eq_cos`,
   `Papers.arxiv_2507_20742.abs_re_det_quantumEvolutionOp_le_one`,
   Section 4.2, Eqs. (20)–(21), and Section 5.2, Eq. (26))**:
   derives $\frac{d}{dt}\det[U(t)] = -\frac{i}{\hbar}\det[U(t)]\mathrm{Tr}[\hat{H}(t)]$,
   proves $\det[U(t)] = \exp(-\frac{i}{\hbar}\int_{t_0}^t \mathrm{Tr}[\hat{H}(\tau)]\,d\tau)$,
   establishes $|\det[U(t)]| = 1$ for Hermitian Hamiltonians, and proves
   $-1 \le \mathrm{Re}[\det U(t)] \le 1$.
3. **Driven two-level systems and quantum level crossings
   (`Papers.arxiv_2507_20742.det_quantumEvolutionOp_drivenTwoLevelHam`,
   `Papers.arxiv_2507_20742.det_levelCrossingHam_eq_zero_iff`,
   `Papers.arxiv_2507_20742.not_isUnit_levelCrossingHam_of_crossing`,
   `Papers.arxiv_2507_20742.det_quantumEvolutionOp_levelCrossingHam`,
   `Papers.arxiv_2507_20742.quantumEvolutionOp_levelCrossingHam_unitary_at_crossing`,
   `Papers.arxiv_2507_20742.abs_det_le_continuityFunctional`,
   `Papers.arxiv_2507_20742.continuityFunctional_eq_abs_det_of_deriv_zero`,
   Section 4.3, Eqs. (22)–(24), and Section 5.3, Figs. 1–3)**:
   proves $\det[U(t)] = 1$ identically for traceless driven two-level Hamiltonians
   $\hat{H}(t) = \Delta(t)\sigma_x + \epsilon(t)\sigma_z$, derives
   $\det[U(t)] = \exp(-\frac{i}{\hbar}\int_{t_0}^t (E_1(\tau) + E_2(\tau))\,d\tau)$ for
   level-crossing Hamiltonians $\hat{H}(t) = \begin{bmatrix} E_1(t) & \Delta \\ \Delta & E_2(t)
   \end{bmatrix}$, shows that $U(t)$ remains unitary and nonsingular even at exact degeneracy times
   where $E_1(t) E_2(t) = \Delta^2$ renders $\hat{H}(t)$ singular, and proves stationary-point
   touching $C[M(t)] = |\det M(t)|$ when $\frac{d}{dt}\det M(t) = 0$.

## Main declarations

* `Papers.arxiv_2507_20742.quantumGen`, `Papers.arxiv_2507_20742.quantumEvolutionOp`
* `Papers.arxiv_2507_20742.hasDerivAt_quantumEvolutionOp`,
  `Papers.arxiv_2507_20742.schrodinger_operator_deriv_eq`
* `Papers.arxiv_2507_20742.quantumEvolutionOp_mem_unitaryGroup`,
  `Papers.arxiv_2507_20742.quantumEvolutionOp_isUnit`
* `Papers.arxiv_2507_20742.quantumStateVec`,
  `Papers.arxiv_2507_20742.hasDerivAt_quantumStateVec`,
  `Papers.arxiv_2507_20742.schrodinger_state_deriv_eq`,
  `Papers.arxiv_2507_20742.norm_quantumStateVec_eq`
* `Papers.arxiv_2507_20742.hasDerivAt_det_quantumEvolutionOp`,
  `Papers.arxiv_2507_20742.det_quantumEvolutionOp_eq_exp`,
  `Papers.arxiv_2507_20742.norm_det_quantumEvolutionOp_eq_one`,
  `Papers.arxiv_2507_20742.re_det_quantumEvolutionOp_eq_cos`,
  `Papers.arxiv_2507_20742.abs_re_det_quantumEvolutionOp_le_one`
* `Papers.arxiv_2507_20742.det_quantumEvolutionOp_drivenTwoLevelHam`,
  `Papers.arxiv_2507_20742.det_levelCrossingHam_eq_zero_iff`,
  `Papers.arxiv_2507_20742.not_isUnit_levelCrossingHam_of_crossing`,
  `Papers.arxiv_2507_20742.det_quantumEvolutionOp_levelCrossingHam`,
  `Papers.arxiv_2507_20742.quantumEvolutionOp_levelCrossingHam_unitary_at_crossing`
-/

@[expose] public section

open Filter Set intervalIntegral
open scoped Matrix Topology

namespace Papers.arxiv_2507_20742

section QuantumGenerator

/-- Skew-Hermitian Schrödinger generator `-(i / ħ) • H(t)` associated with a time-dependent
Hamiltonian `H : ℝ → Matrix n n ℂ` and reduced Planck constant `ħ : ℝ`. -/
noncomputable def quantumGen {n : Type*} (H : ℝ → Matrix n n ℂ) (ħ t : ℝ) : Matrix n n ℂ :=
  (-(Complex.I / (ħ : ℂ))) • H t

/-- Defining formula for `Papers.arxiv_2507_20742.quantumGen`. -/
theorem quantumGen_def {n : Type*} (H : ℝ → Matrix n n ℂ) (ħ t : ℝ) :
    quantumGen H ħ t = (-(Complex.I / (ħ : ℂ))) • H t := rfl

/-- Pointwise evaluation of `Papers.arxiv_2507_20742.quantumGen`. -/
@[simp, grind =]
theorem quantumGen_apply {n : Type*} (H : ℝ → Matrix n n ℂ) (ħ t : ℝ) :
    quantumGen H ħ t = (-(Complex.I / (ħ : ℂ))) • H t := rfl

/-- When `H` is Hermitian at `t` (`(H t).IsHermitian`) and `ħ : ℝ`, `quantumGen H ħ t` is
skew-Hermitian: `(quantumGen H ħ t)ᴴ = - quantumGen H ħ t`. -/
theorem conjTranspose_quantumGen_of_isHermitian {n : Type*} {H : ℝ → Matrix n n ℂ} {t : ℝ}
    (hH : (H t).IsHermitian) (ħ : ℝ) :
    (quantumGen H ħ t)ᴴ = -quantumGen H ħ t := by
  rw [quantumGen_apply, Matrix.conjTranspose_smul, hH.eq, ← neg_smul]
  congr 1
  simp only [star_neg, star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  ring

private lemma continuousOn_quantumGen {n : Type*} {H : ℝ → Matrix n n ℂ} {t₀ t_f : ℝ}
    (hH : ContinuousOn H (Icc t₀ t_f)) (ħ : ℝ) :
    ContinuousOn (quantumGen H ħ) (Icc t₀ t_f) :=
  (continuousOn_const (c := -(Complex.I / (ħ : ℂ)))).smul hH

end QuantumGenerator

section QuantumGeneratorHelpers

variable {n : Type*} [Fintype n]

private lemma ofReal_re_trace_of_isHermitian {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ((H.trace.re : ℝ) : ℂ) = H.trace := by
  have hconj : starRingEnd ℂ H.trace = H.trace := by
    rw [← RCLike.star_def, ← Matrix.trace_conjTranspose, hH.eq]
  exact Complex.conj_eq_iff_re.mp hconj

end QuantumGeneratorHelpers

section QuantumEvolution

open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Time-evolution operator `U(t)` solving `i ħ (dU/dt) = H(t) U(t)` on `[t₀, t_f]` with
initial condition `U(t₀) = 1`. -/
noncomputable def quantumEvolutionOp (H : ℝ → Matrix n n ℂ) (t₀ t_f : ℝ) (h_tf : t₀ ≤ t_f)
    (ħ t : ℝ) : Matrix n n ℂ :=
  TauCeti.linearPropagator (TauCeti.extendIcc t₀ t_f h_tf (quantumGen H ħ)) t t₀

/-- Defining formula for `Papers.arxiv_2507_20742.quantumEvolutionOp`. -/
theorem quantumEvolutionOp_def (H : ℝ → Matrix n n ℂ) (t₀ t_f : ℝ) (h_tf : t₀ ≤ t_f)
    (ħ t : ℝ) :
    quantumEvolutionOp H t₀ t_f h_tf ħ t =
      TauCeti.linearPropagator (TauCeti.extendIcc t₀ t_f h_tf (quantumGen H ħ)) t t₀ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2507_20742.quantumEvolutionOp`. -/
@[simp, grind =]
theorem quantumEvolutionOp_apply (H : ℝ → Matrix n n ℂ) (t₀ t_f : ℝ) (h_tf : t₀ ≤ t_f)
    (ħ t : ℝ) :
    quantumEvolutionOp H t₀ t_f h_tf ħ t =
      TauCeti.linearPropagator (TauCeti.extendIcc t₀ t_f h_tf (quantumGen H ħ)) t t₀ := rfl

/-- At the initial time `t₀`, `quantumEvolutionOp H t₀ t_f h_tf ħ t₀ = 1` whenever `H` is
continuous on `[t₀, t_f]`. -/
theorem quantumEvolutionOp_at_left {H : ℝ → Matrix n n ℂ} {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hH : ContinuousOn H (Icc t₀ t_f)) (ħ : ℝ) :
    quantumEvolutionOp H t₀ t_f h_tf ħ t₀ = 1 :=
  TauCeti.linearPropagator_self
    (TauCeti.continuous_extendIcc_of_continuousOn h_tf (continuousOn_quantumGen hH ħ)) t₀

/-- At every `t ∈ [t₀, t_f]`, `quantumEvolutionOp H t₀ t_f h_tf ħ` satisfies
`HasDerivAt U ((-(Complex.I / ħ)) • H t * U t) t` whenever `H` is continuous on `[t₀, t_f]`. -/
theorem hasDerivAt_quantumEvolutionOp {H : ℝ → Matrix n n ℂ} {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hH : ContinuousOn H (Icc t₀ t_f)) (ħ : ℝ) {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    HasDerivAt (quantumEvolutionOp H t₀ t_f h_tf ħ)
      ((-(Complex.I / (ħ : ℂ))) • H t * quantumEvolutionOp H t₀ t_f h_tf ħ t) t := by
  have h1 : Tendsto (fun x' ↦ ‖x' - t‖⁻¹ *
      ‖quantumEvolutionOp H t₀ t_f h_tf ħ x' - quantumEvolutionOp H t₀ t_f h_tf ħ t -
        (x' - t) • ((-(Complex.I / (ħ : ℂ))) • H t * quantumEvolutionOp H t₀ t_f h_tf ħ t)‖)
      (𝓝 t) (𝓝 0) :=
    hasDerivAt_iff_tendsto.mp (TauCeti.hasDerivAt_linearPropagator_extendIcc_left h_tf
      (continuousOn_quantumGen hH ħ) ht t₀)
  exact hasDerivAt_iff_tendsto.mpr h1

/-- Operator Schrödinger equation `i ħ (dU/dt) = H(t) U(t)` at every `t ∈ [t₀, t_f]` when
`H` is continuous on `[t₀, t_f]` and `ħ ≠ 0`. -/
theorem schrodinger_operator_deriv_eq {H : ℝ → Matrix n n ℂ} {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hH : ContinuousOn H (Icc t₀ t_f)) {ħ : ℝ} (hħ : ħ ≠ 0) {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    (Complex.I * (ħ : ℂ)) • deriv (quantumEvolutionOp H t₀ t_f h_tf ħ) t =
      H t * quantumEvolutionOp H t₀ t_f h_tf ħ t := by
  have hderiv : deriv (quantumEvolutionOp H t₀ t_f h_tf ħ) t =
      (-(Complex.I / (ħ : ℂ))) • H t * quantumEvolutionOp H t₀ t_f h_tf ħ t :=
    (hasDerivAt_quantumEvolutionOp h_tf hH ħ ht).deriv
  rw [hderiv, Matrix.smul_mul, smul_smul]
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hcoeff : (Complex.I * (ħ : ℂ)) * (-(Complex.I / (ħ : ℂ))) = 1 := by
    calc
      (Complex.I * (ħ : ℂ)) * (-(Complex.I / (ħ : ℂ)))
          = -(Complex.I * Complex.I) * ((ħ : ℂ) / (ħ : ℂ)) := by ring
      _ = -(-1) * 1 := by rw [Complex.I_mul_I, div_self hħc]
      _ = 1 := by ring
  rw [hcoeff, one_smul]

/-- **Unitarity of the quantum time-evolution operator**: whenever `H` is continuous and Hermitian
on `[t₀, t_f]`, `quantumEvolutionOp H t₀ t_f h_tf ħ t ∈ Matrix.unitaryGroup n ℂ` for every
`t : ℝ`. -/
theorem quantumEvolutionOp_mem_unitaryGroup {H : ℝ → Matrix n n ℂ} {t₀ t_f : ℝ}
    (h_tf : t₀ ≤ t_f) (hH : ContinuousOn H (Icc t₀ t_f))
    (hHerm : ∀ s ∈ Icc t₀ t_f, (H s).IsHermitian) (ħ t : ℝ) :
    quantumEvolutionOp H t₀ t_f h_tf ħ t ∈ Matrix.unitaryGroup n ℂ :=
  Matrix.linearPropagator_extendIcc_mem_unitaryGroup h_tf (continuousOn_quantumGen hH ħ)
    (fun s hs ↦ conjTranspose_quantumGen_of_isHermitian (hHerm s hs) ħ) t t₀

/-- Every value of `quantumEvolutionOp H t₀ t_f h_tf ħ t` is a unit in `Matrix n n ℂ` when `H`
is continuous on `[t₀, t_f]`. -/
theorem quantumEvolutionOp_isUnit {H : ℝ → Matrix n n ℂ} {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hH : ContinuousOn H (Icc t₀ t_f)) (ħ t : ℝ) :
    IsUnit (quantumEvolutionOp H t₀ t_f h_tf ħ t) :=
  TauCeti.isUnit_linearPropagator
    (TauCeti.continuous_extendIcc_of_continuousOn h_tf (continuousOn_quantumGen hH ħ)) t t₀

/-- Evolving quantum state vector `|ψ(t)⟩ = U(t) |ψ₀⟩` in `EuclideanSpace ℂ n`. -/
noncomputable def quantumStateVec (H : ℝ → Matrix n n ℂ) (t₀ t_f : ℝ) (h_tf : t₀ ≤ t_f)
    (ħ : ℝ) (ψ₀ : EuclideanSpace ℂ n) (t : ℝ) : EuclideanSpace ℂ n :=
  Matrix.toEuclideanLin (quantumEvolutionOp H t₀ t_f h_tf ħ t) ψ₀

/-- Defining formula for `Papers.arxiv_2507_20742.quantumStateVec`. -/
theorem quantumStateVec_def (H : ℝ → Matrix n n ℂ) (t₀ t_f : ℝ) (h_tf : t₀ ≤ t_f)
    (ħ : ℝ) (ψ₀ : EuclideanSpace ℂ n) (t : ℝ) :
    quantumStateVec H t₀ t_f h_tf ħ ψ₀ t =
      Matrix.toEuclideanLin (quantumEvolutionOp H t₀ t_f h_tf ħ t) ψ₀ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2507_20742.quantumStateVec`. -/
@[simp, grind =]
theorem quantumStateVec_apply (H : ℝ → Matrix n n ℂ) (t₀ t_f : ℝ) (h_tf : t₀ ≤ t_f)
    (ħ : ℝ) (ψ₀ : EuclideanSpace ℂ n) (t : ℝ) :
    quantumStateVec H t₀ t_f h_tf ħ ψ₀ t =
      Matrix.toEuclideanLin (quantumEvolutionOp H t₀ t_f h_tf ħ t) ψ₀ := rfl

/-- At `t₀`, `quantumStateVec H t₀ t_f h_tf ħ ψ₀ t₀ = ψ₀` whenever `H` is continuous on
`[t₀, t_f]`. -/
theorem quantumStateVec_at_left {H : ℝ → Matrix n n ℂ} {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hH : ContinuousOn H (Icc t₀ t_f)) (ħ : ℝ) (ψ₀ : EuclideanSpace ℂ n) :
    quantumStateVec H t₀ t_f h_tf ħ ψ₀ t₀ = ψ₀ := by
  rw [quantumStateVec_apply, quantumEvolutionOp_at_left h_tf hH ħ]
  change (Matrix.toLpLin 2 2 (1 : Matrix n n ℂ)) ψ₀ = ψ₀
  rw [Matrix.toLpLin_one, LinearMap.id_apply]

/-- **Unitary norm preservation for quantum states**: whenever `H` is continuous and Hermitian on
`[t₀, t_f]`, the Hilbert space norm `‖quantumStateVec H t₀ t_f h_tf ħ ψ₀ t‖` equals `‖ψ₀‖` for
all `t : ℝ`. -/
theorem norm_quantumStateVec_eq {H : ℝ → Matrix n n ℂ} {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hH : ContinuousOn H (Icc t₀ t_f)) (hHerm : ∀ s ∈ Icc t₀ t_f, (H s).IsHermitian)
    (ħ : ℝ) (ψ₀ : EuclideanSpace ℂ n) (t : ℝ) :
    ‖quantumStateVec H t₀ t_f h_tf ħ ψ₀ t‖ = ‖ψ₀‖ := by
  set U := quantumEvolutionOp H t₀ t_f h_tf ħ t
  have hU : U ∈ Matrix.unitaryGroup n ℂ :=
    quantumEvolutionOp_mem_unitaryGroup h_tf hH hHerm ħ t
  have hUstar : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hU_apply : quantumStateVec H t₀ t_f h_tf ħ ψ₀ t = WithLp.toLp 2 (U.mulVec ψ₀.ofLp) := by
    rw [quantumStateVec_apply]
    exact Matrix.toLpLin_apply 2 2 U ψ₀
  have hU_ofLp : (WithLp.toLp 2 (U.mulVec ψ₀.ofLp)).ofLp = U.mulVec ψ₀.ofLp := rfl
  have hsq : ‖quantumStateVec H t₀ t_f h_tf ħ ψ₀ t‖ ^ 2 = ‖ψ₀‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      hU_apply, hU_ofLp, Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hUstar, Matrix.one_mulVec, dotProduct_comm]
  nlinarith [norm_nonneg (quantumStateVec H t₀ t_f h_tf ħ ψ₀ t), norm_nonneg ψ₀]

/-- Time derivative of the evolving quantum state vector `|ψ(t)⟩ = U(t) |ψ₀⟩` at every
`t ∈ [t₀, t_f]`: `HasDerivAt ψ (-(i / ħ) • H(t) ψ(t)) t`. -/
theorem hasDerivAt_quantumStateVec {H : ℝ → Matrix n n ℂ} {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hH : ContinuousOn H (Icc t₀ t_f)) (ħ : ℝ) (ψ₀ : EuclideanSpace ℂ n) {t : ℝ}
    (ht : t ∈ Icc t₀ t_f) :
    HasDerivAt (quantumStateVec H t₀ t_f h_tf ħ ψ₀)
      ((-(Complex.I / (ħ : ℂ))) •
        Matrix.toEuclideanLin (H t) (quantumStateVec H t₀ t_f h_tf ħ ψ₀ t)) t := by
  let evLM : Matrix n n ℂ →ₗ[ℝ] EuclideanSpace ℂ n :=
    { toFun := fun U ↦ Matrix.toEuclideanLin U ψ₀
      map_add' := fun U V ↦ by simp
      map_smul' := fun r U ↦ by
        simp only [RingHom.id_apply, ← Complex.coe_smul, map_smul, LinearMap.smul_apply] }
  let ev : Matrix n n ℂ →L[ℝ] EuclideanSpace ℂ n :=
    { toLinearMap := evLM
      cont := LinearMap.continuous_of_finiteDimensional evLM }
  have hU := hasDerivAt_quantumEvolutionOp h_tf hH ħ ht
  refine (ev.hasFDerivAt.comp_hasDerivAt t hU).congr_deriv ?_
  change Matrix.toEuclideanLin ((-(Complex.I / (ħ : ℂ))) • H t *
    quantumEvolutionOp H t₀ t_f h_tf ħ t) ψ₀ = _
  rw [quantumStateVec_apply]
  change (Matrix.toLpLin 2 2 ((-(Complex.I / (ħ : ℂ))) • H t *
    quantumEvolutionOp H t₀ t_f h_tf ħ t)) ψ₀ = _
  rw [Matrix.smul_mul, map_smul, LinearMap.smul_apply, Matrix.toLpLin_mul 2 2 2,
    LinearMap.comp_apply]

/-- State-vector Schrödinger equation `i ħ (d/dt)|ψ(t)⟩ = H(t) |ψ(t)⟩` at every
`t ∈ [t₀, t_f]` when `H` is continuous on `[t₀, t_f]` and `ħ ≠ 0`. -/
theorem schrodinger_state_deriv_eq {H : ℝ → Matrix n n ℂ} {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hH : ContinuousOn H (Icc t₀ t_f)) {ħ : ℝ} (hħ : ħ ≠ 0) (ψ₀ : EuclideanSpace ℂ n)
    {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    (Complex.I * (ħ : ℂ)) • deriv (quantumStateVec H t₀ t_f h_tf ħ ψ₀) t =
      Matrix.toEuclideanLin (H t) (quantumStateVec H t₀ t_f h_tf ħ ψ₀ t) := by
  have hderiv : deriv (quantumStateVec H t₀ t_f h_tf ħ ψ₀) t =
      (-(Complex.I / (ħ : ℂ))) •
        Matrix.toEuclideanLin (H t) (quantumStateVec H t₀ t_f h_tf ħ ψ₀ t) :=
    (hasDerivAt_quantumStateVec h_tf hH ħ ψ₀ ht).deriv
  rw [hderiv, smul_smul]
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hcoeff : (Complex.I * (ħ : ℂ)) * (-(Complex.I / (ħ : ℂ))) = 1 := by
    calc
      (Complex.I * (ħ : ℂ)) * (-(Complex.I / (ħ : ℂ)))
          = -(Complex.I * Complex.I) * ((ħ : ℂ) / (ħ : ℂ)) := by ring
      _ = -(-1) * 1 := by rw [Complex.I_mul_I, div_self hħc]
      _ = 1 := by ring
  rw [hcoeff, one_smul]

/-- **Quantum determinant differential equation**: at every `t ∈ [t₀, t_f]`,
`HasDerivAt (fun s ↦ (quantumEvolutionOp H t₀ t_f h_tf ħ s).det)
  ((-(Complex.I / ħ)) * (quantumEvolutionOp H t₀ t_f h_tf ħ t).det * (H t).trace) t`. -/
theorem hasDerivAt_det_quantumEvolutionOp {H : ℝ → Matrix n n ℂ} {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hH : ContinuousOn H (Icc t₀ t_f)) (ħ : ℝ) {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    HasDerivAt (fun s ↦ (quantumEvolutionOp H t₀ t_f h_tf ħ s).det)
      ((-(Complex.I / (ħ : ℂ))) * (quantumEvolutionOp H t₀ t_f h_tf ħ t).det * (H t).trace)
      t := by
  let U := quantumEvolutionOp H t₀ t_f h_tf ħ
  have hU := hasDerivAt_quantumEvolutionOp h_tf hH ħ ht
  have hcomp := ((Matrix.differentiable_det (U t)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
    t hU
  refine hcomp.congr_deriv ?_
  change fderiv ℂ Matrix.det (U t) (((-(Complex.I / (ħ : ℂ))) • H t) * U t) = _
  have hunit : IsUnit (U t).det :=
    (Matrix.isUnit_iff_isUnit_det (U t)).mp (quantumEvolutionOp_isUnit h_tf hH ħ t)
  rw [Matrix.fderiv_det_apply hunit, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, ← Matrix.mul_assoc ((U t)⁻¹) (H t) (U t),
    Matrix.trace_mul_comm ((U t)⁻¹ * H t) (U t), ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv (U t) hunit, Matrix.one_mul]
  ring

/-- **Exact complex exponential formula for `det U(t)`**: for `H : ℝ → Matrix n n ℂ` continuous
on `[t₀, t_f]` and every `t ∈ [t₀, t_f]`,
`(quantumEvolutionOp H t₀ t_f h_tf ħ t).det =
  Complex.exp (-(Complex.I / ħ) * ∫ τ in t₀..t, (H τ).trace)`. -/
theorem det_quantumEvolutionOp_eq_exp {H : ℝ → Matrix n n ℂ} {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hH : ContinuousOn H (Icc t₀ t_f)) (ħ : ℝ) {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    (quantumEvolutionOp H t₀ t_f h_tf ħ t).det =
      Complex.exp (-(Complex.I / (ħ : ℂ)) * ∫ τ in t₀..t, (H τ).trace) := by
  let g : ℝ → ℂ := fun τ ↦ -(Complex.I / (ħ : ℂ)) * (H τ).trace
  have hg : ContinuousOn g (Icc t₀ t_f) :=
    continuousOn_const.mul (continuous_id.matrix_trace.comp_continuousOn hH)
  let gext := TauCeti.extendIcc t₀ t_f h_tf g
  have hgext : Continuous gext := TauCeti.continuous_extendIcc_of_continuousOn h_tf hg
  let G : ℝ → ℂ := fun s ↦ ∫ τ in t₀..s, gext τ
  have hG : ∀ s : ℝ, HasDerivAt G (gext s) s :=
    fun s ↦ (hgext.integral_hasStrictDerivAt t₀ s).hasDerivAt
  let D : ℝ → ℂ := fun s ↦ (quantumEvolutionOp H t₀ t_f h_tf ħ s).det
  let Q : ℝ → ℂ := fun s ↦ Complex.exp (-G s) * D s
  have hQ : ∀ s ∈ Icc t₀ t_f, HasDerivWithinAt Q 0 (Icc t₀ t_f) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun r ↦ Complex.exp (-G r))
        (Complex.exp (-G s) * (-g s)) (Icc t₀ t_f) s := by
      have h1 := (hG s).neg.cexp.hasDerivWithinAt (s := Icc t₀ t_f)
      dsimp only [gext] at h1
      rwa [TauCeti.extendIcc_of_mem h_tf g hs] at h1
    have hD : HasDerivWithinAt D (g s * D s) (Icc t₀ t_f) s := by
      refine (hasDerivAt_det_quantumEvolutionOp h_tf hH ħ hs).hasDerivWithinAt.congr_deriv ?_
      simp only [g, D]
      ring
    refine (hexp.mul hD).congr_deriv ?_
    ring
  have hconst : Q t = Q t₀ := by
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hQ
      (fun _ _ ↦ norm_zero.le) (convex_Icc t₀ t_f) (left_mem_Icc.mpr h_tf) ht
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  have hQt0 : Q t₀ = 1 := by
    simp only [Q, G, D, intervalIntegral.integral_same, neg_zero, Complex.exp_zero, one_mul,
      quantumEvolutionOp_at_left h_tf hH ħ, Matrix.det_one]
  rw [hQt0] at hconst
  have hGt : G t = -(Complex.I / (ħ : ℂ)) * ∫ τ in t₀..t, (H τ).trace := by
    have hsub : uIcc t₀ t ⊆ Icc t₀ t_f := Set.uIcc_subset_Icc (left_mem_Icc.mpr h_tf) ht
    calc
      G t = ∫ τ in t₀..t, g τ :=
            intervalIntegral.integral_congr fun τ hτ ↦ TauCeti.extendIcc_of_mem h_tf g (hsub hτ)
      _ = -(Complex.I / (ħ : ℂ)) * ∫ τ in t₀..t, (H τ).trace :=
            intervalIntegral.integral_const_mul _ _
  calc
    D t = Complex.exp (G t) * Q t := by
          simp only [Q, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    _ = Complex.exp (G t) * 1 := by rw [hconst]
    _ = Complex.exp (-(Complex.I / (ħ : ℂ)) * ∫ τ in t₀..t, (H τ).trace) := by
          rw [mul_one, hGt]

/-- **Unimodularity of `det U(t)` for Hermitian Hamiltonians**: whenever `H` is continuous and
Hermitian on `[t₀, t_f]`, `‖(quantumEvolutionOp H t₀ t_f h_tf ħ t).det‖ = 1` for every
`t ∈ [t₀, t_f]`. -/
theorem norm_det_quantumEvolutionOp_eq_one {H : ℝ → Matrix n n ℂ} {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hH : ContinuousOn H (Icc t₀ t_f)) (hHerm : ∀ s ∈ Icc t₀ t_f, (H s).IsHermitian)
    (ħ : ℝ) {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    ‖(quantumEvolutionOp H t₀ t_f h_tf ħ t).det‖ = 1 := by
  rw [det_quantumEvolutionOp_eq_exp h_tf hH ħ ht]
  have hsub : uIcc t₀ t ⊆ Icc t₀ t_f := Set.uIcc_subset_Icc (left_mem_Icc.mpr h_tf) ht
  have hint_eq : (∫ τ in t₀..t, (H τ).trace) =
      (((∫ τ in t₀..t, (H τ).trace.re) : ℝ) : ℂ) := by
    have h1 : (∫ τ in t₀..t, (H τ).trace) = ∫ τ in t₀..t, (((H τ).trace.re : ℝ) : ℂ) :=
      intervalIntegral.integral_congr fun τ hτ ↦
        (ofReal_re_trace_of_isHermitian (hHerm τ (hsub hτ))).symm
    rw [h1, intervalIntegral.integral_ofReal]
  rw [hint_eq]
  have hexp_arg : -(Complex.I / (ħ : ℂ)) * (((∫ τ in t₀..t, (H τ).trace.re) : ℝ) : ℂ) =
      (((-(1 / ħ) * ∫ τ in t₀..t, (H τ).trace.re : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp_arg]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Exact cosine phase formula for `Re[det U(t)]` when `H` is continuous and Hermitian on
`[t₀, t_f]`:
`(quantumEvolutionOp H t₀ t_f h_tf ħ t).det.re =
  Real.cos ((1 / ħ) * ∫ τ in t₀..t, (H τ).trace.re)`. -/
theorem re_det_quantumEvolutionOp_eq_cos {H : ℝ → Matrix n n ℂ} {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hH : ContinuousOn H (Icc t₀ t_f)) (hHerm : ∀ s ∈ Icc t₀ t_f, (H s).IsHermitian)
    (ħ : ℝ) {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    (quantumEvolutionOp H t₀ t_f h_tf ħ t).det.re =
      Real.cos ((1 / ħ) * ∫ τ in t₀..t, (H τ).trace.re) := by
  rw [det_quantumEvolutionOp_eq_exp h_tf hH ħ ht]
  have hsub : uIcc t₀ t ⊆ Icc t₀ t_f := Set.uIcc_subset_Icc (left_mem_Icc.mpr h_tf) ht
  have hint_eq : (∫ τ in t₀..t, (H τ).trace) =
      (((∫ τ in t₀..t, (H τ).trace.re) : ℝ) : ℂ) := by
    have h1 : (∫ τ in t₀..t, (H τ).trace) = ∫ τ in t₀..t, (((H τ).trace.re : ℝ) : ℂ) :=
      intervalIntegral.integral_congr fun τ hτ ↦
        (ofReal_re_trace_of_isHermitian (hHerm τ (hsub hτ))).symm
    rw [h1, intervalIntegral.integral_ofReal]
  rw [hint_eq]
  have hexp_arg : -(Complex.I / (ħ : ℂ)) * (((∫ τ in t₀..t, (H τ).trace.re) : ℝ) : ℂ) =
      (((-(1 / ħ) * ∫ τ in t₀..t, (H τ).trace.re : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  have hneg_arg : -(1 / ħ) * ∫ τ in t₀..t, (H τ).trace.re =
      -((1 / ħ) * ∫ τ in t₀..t, (H τ).trace.re) := by ring
  rw [hexp_arg, Complex.exp_ofReal_mul_I_re, hneg_arg, Real.cos_neg]

/-- Unit-interval oscillation bound `-1 ≤ Re[det U(t)] ∧ Re[det U(t)] ≤ 1` for Hermitian
Hamiltonians on `[t₀, t_f]`. -/
theorem abs_re_det_quantumEvolutionOp_le_one {H : ℝ → Matrix n n ℂ} {t₀ t_f : ℝ}
    (h_tf : t₀ ≤ t_f) (hH : ContinuousOn H (Icc t₀ t_f))
    (hHerm : ∀ s ∈ Icc t₀ t_f, (H s).IsHermitian) (ħ : ℝ) {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    -1 ≤ (quantumEvolutionOp H t₀ t_f h_tf ħ t).det.re ∧
      (quantumEvolutionOp H t₀ t_f h_tf ħ t).det.re ≤ 1 := by
  rw [re_det_quantumEvolutionOp_eq_cos h_tf hH hHerm ħ ht]
  exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

end QuantumEvolution

section TwoLevelQuantumApplications

open scoped Matrix.Norms.Operator

private lemma continuousOn_drivenTwoLevelHam {Δ ε : ℝ → ℝ} {t₀ t_f : ℝ}
    (hΔ : ContinuousOn Δ (Icc t₀ t_f)) (hε : ContinuousOn ε (Icc t₀ t_f)) :
    ContinuousOn (fun s ↦ drivenTwoLevelHam (Δ s) (ε s)) (Icc t₀ t_f) := by
  have h1 : ContinuousOn (fun s ↦ ((Δ s : ℂ) • pauliX)) (Icc t₀ t_f) :=
    (Complex.continuous_ofReal.comp_continuousOn hΔ).smul continuousOn_const
  have h2 : ContinuousOn (fun s ↦ ((ε s : ℂ) • pauliZ)) (Icc t₀ t_f) :=
    (Complex.continuous_ofReal.comp_continuousOn hε).smul continuousOn_const
  exact h1.add h2

/-- **Unit determinant conservation for traceless driven two-level systems**: for
`H(t) = Δ(t) σ_x + ε(t) σ_z` with `Δ, ε` continuous on `[t₀, t_f]`, `(U t).det = 1` identically
on `[t₀, t_f]`. -/
theorem det_quantumEvolutionOp_drivenTwoLevelHam {Δ ε : ℝ → ℝ} {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hΔ : ContinuousOn Δ (Icc t₀ t_f)) (hε : ContinuousOn ε (Icc t₀ t_f))
    (ħ : ℝ) {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    (quantumEvolutionOp (fun s ↦ drivenTwoLevelHam (Δ s) (ε s)) t₀ t_f h_tf ħ t).det = 1 := by
  rw [det_quantumEvolutionOp_eq_exp h_tf (continuousOn_drivenTwoLevelHam hΔ hε) ħ ht]
  simp only [trace_drivenTwoLevelHam, intervalIntegral.integral_zero, mul_zero, Complex.exp_zero]

/-- Characterization of level-crossing singularities for
`levelCrossingHam E₁ E₂ Δ t = [[E₁(t), Δ], [Δ, E₂(t)]]`:
`(levelCrossingHam E₁ E₂ Δ t).det = 0` if and only if `E₁ t * E₂ t = Δ ^ 2`. -/
theorem det_levelCrossingHam_eq_zero_iff (E₁ E₂ : ℝ → ℝ) (Δ t : ℝ) :
    (levelCrossingHam E₁ E₂ Δ t).det = 0 ↔ E₁ t * E₂ t = Δ ^ 2 := by
  rw [det_levelCrossingHam, sub_eq_zero]
  norm_cast

/-- At any level-crossing time `E₁ t * E₂ t = Δ ^ 2`, the instantaneous Hamiltonian
`levelCrossingHam E₁ E₂ Δ t` is singular (not a unit in `Matrix (Fin 2) (Fin 2) ℂ`). -/
theorem not_isUnit_levelCrossingHam_of_crossing {E₁ E₂ : ℝ → ℝ} {Δ t : ℝ}
    (hcross : E₁ t * E₂ t = Δ ^ 2) :
    ¬ IsUnit (levelCrossingHam E₁ E₂ Δ t) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  exact (det_levelCrossingHam_eq_zero_iff E₁ E₂ Δ t).mpr hcross

private lemma continuousOn_levelCrossingHam {E₁ E₂ : ℝ → ℝ} (Δ : ℝ) {t₀ t_f : ℝ}
    (hE₁ : ContinuousOn E₁ (Icc t₀ t_f)) (hE₂ : ContinuousOn E₂ (Icc t₀ t_f)) :
    ContinuousOn (levelCrossingHam E₁ E₂ Δ) (Icc t₀ t_f) := by
  let L : (Fin 2 → Fin 2 → ℂ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℂ).toLinearMap.restrictScalars ℝ
      cont := continuous_id.matrixOf }
  have hpi : ContinuousOn (fun t (i j : Fin 2) ↦ levelCrossingHam E₁ E₂ Δ t i j) (Icc t₀ t_f) := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [levelCrossingHam_apply, Fin.isValue, ite_true]
    · exact Complex.continuous_ofReal.comp_continuousOn hE₁
    · exact continuousOn_const
    · exact continuousOn_const
    · exact Complex.continuous_ofReal.comp_continuousOn hE₂
  exact L.continuous.comp_continuousOn hpi

/-- **Exact determinant of the evolution operator for the two-level level-crossing Hamiltonian**:
for continuous `E₁, E₂` on `[t₀, t_f]` and `t ∈ [t₀, t_f]`,
`(quantumEvolutionOp (levelCrossingHam E₁ E₂ Δ) t₀ t_f h_tf ħ t).det =
  Complex.exp (-(Complex.I / ħ) * ((∫ τ in t₀..t, (E₁ τ + E₂ τ) : ℝ) : ℂ))`. -/
theorem det_quantumEvolutionOp_levelCrossingHam {E₁ E₂ : ℝ → ℝ} (Δ : ℝ) {t₀ t_f : ℝ}
    (h_tf : t₀ ≤ t_f) (hE₁ : ContinuousOn E₁ (Icc t₀ t_f))
    (hE₂ : ContinuousOn E₂ (Icc t₀ t_f)) (ħ : ℝ) {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    (quantumEvolutionOp (levelCrossingHam E₁ E₂ Δ) t₀ t_f h_tf ħ t).det =
      Complex.exp (-(Complex.I / (ħ : ℂ)) * ((∫ τ in t₀..t, (E₁ τ + E₂ τ) : ℝ) : ℂ)) := by
  rw [det_quantumEvolutionOp_eq_exp h_tf (continuousOn_levelCrossingHam Δ hE₁ hE₂) ħ ht]
  congr 2
  have htr : (fun τ ↦ (levelCrossingHam E₁ E₂ Δ τ).trace) =
      fun τ ↦ (((E₁ τ + E₂ τ : ℝ) : ℂ)) := by
    ext τ
    simp only [trace_levelCrossingHam, Complex.ofReal_add]
  rw [htr, intervalIntegral.integral_ofReal]

/-- **Smooth unitary evolution across Hamiltonian level-crossing singularities**: even at a
crossing time `t ∈ [t₀, t_f]` where `E₁ t * E₂ t = Δ ^ 2` (so `levelCrossingHam E₁ E₂ Δ t` is
singular with zero determinant), the quantum evolution operator
`U(t) = quantumEvolutionOp (levelCrossingHam E₁ E₂ Δ) t₀ t_f h_tf ħ t` remains in
`Matrix.unitaryGroup 2 ℂ`, has unimodular determinant `‖(U t).det‖ = 1`, and satisfies
`-1 ≤ (U t).det.re ≤ 1`. -/
theorem quantumEvolutionOp_levelCrossingHam_unitary_at_crossing {E₁ E₂ : ℝ → ℝ} (Δ : ℝ)
    {t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f) (hE₁ : ContinuousOn E₁ (Icc t₀ t_f))
    (hE₂ : ContinuousOn E₂ (Icc t₀ t_f)) (ħ : ℝ) {t : ℝ} (ht : t ∈ Icc t₀ t_f)
    (hcross : E₁ t * E₂ t = Δ ^ 2) :
    (levelCrossingHam E₁ E₂ Δ t).det = 0 ∧
    ¬ IsUnit (levelCrossingHam E₁ E₂ Δ t) ∧
    quantumEvolutionOp (levelCrossingHam E₁ E₂ Δ) t₀ t_f h_tf ħ t ∈
      Matrix.unitaryGroup (Fin 2) ℂ ∧
    ‖(quantumEvolutionOp (levelCrossingHam E₁ E₂ Δ) t₀ t_f h_tf ħ t).det‖ = 1 ∧
    -1 ≤ (quantumEvolutionOp (levelCrossingHam E₁ E₂ Δ) t₀ t_f h_tf ħ t).det.re ∧
    (quantumEvolutionOp (levelCrossingHam E₁ E₂ Δ) t₀ t_f h_tf ħ t).det.re ≤ 1 := by
  have hcont := continuousOn_levelCrossingHam Δ hE₁ hE₂
  have hherm : ∀ s ∈ Icc t₀ t_f, (levelCrossingHam E₁ E₂ Δ s).IsHermitian :=
    fun s _ ↦ isHermitian_levelCrossingHam E₁ E₂ Δ s
  refine ⟨(det_levelCrossingHam_eq_zero_iff E₁ E₂ Δ t).mpr hcross,
    not_isUnit_levelCrossingHam_of_crossing hcross,
    quantumEvolutionOp_mem_unitaryGroup h_tf hcont hherm ħ t,
    norm_det_quantumEvolutionOp_eq_one h_tf hcont hherm ħ ht,
    (abs_re_det_quantumEvolutionOp_le_one h_tf hcont hherm ħ ht).1,
    (abs_re_det_quantumEvolutionOp_le_one h_tf hcont hherm ħ ht).2⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- At any critical time `t` where `deriv (fun s ↦ (M s).det) t = 0`, the continuity functional
equals `|(M t).det|`, while everywhere else `|(M t).det| ≤ continuityFunctional M α t` for
`0 ≤ α`. -/
theorem abs_det_le_continuityFunctional {M : ℝ → Matrix n n ℝ} {α : ℝ} (hα : 0 ≤ α) (t : ℝ) :
    |(M t).det| ≤ continuityFunctional M α t := by
  rw [continuityFunctional_real_eq]
  have hnonneg : 0 ≤ α * (deriv (fun s ↦ (M s).det) t) ^ 2 := by positivity
  linarith

/-- At any stationary point `deriv (fun s ↦ (M s).det) t = 0`, the continuity functional touches
`|(M t).det|`. -/
theorem continuityFunctional_eq_abs_det_of_deriv_zero {M : ℝ → Matrix n n ℝ} {t : ℝ}
    (hd : deriv (fun s ↦ (M s).det) t = 0) (α : ℝ) :
    continuityFunctional M α t = |(M t).det| := by
  rw [continuityFunctional_real_eq, hd]
  ring

end TwoLevelQuantumApplications

end Papers.arxiv_2507_20742

end
