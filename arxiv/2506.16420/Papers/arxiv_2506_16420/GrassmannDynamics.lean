module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grazioli, Yukuan Hu, Eric Cancès,
   "Critical point search and linear response theory for computing electronic excitation
   energies of molecular systems. Part I: General framework, application to Hartree-Fock and
   DFT", arXiv:2506.16420 (v2), https://arxiv.org/abs/2506.16420, DOI:
   https://doi.org/10.1063/5.0302841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2506_16420.GrassmannKahler
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Hamiltonian Dynamics, Critical Points & Linear Response on Grassmannians (Section 3.2)

Formalization under standard Lean axioms of Section 3.2 ("Hamiltonian dynamics on Grassmann
manifolds") of Grazioli, Hu, and Cancès (`arXiv:2506.16420v2`, lines 497–549).

## Main declarations

* `grassmannGrad`, `grassmannJ_grassmannGrad`, `grassmann_invariant_along_flow`,
  `grassmann_energy_conserved_along_flow`, `grassmann_critical_iff_commutator_zero`.
* `grassmannGradExt`, `grassmannHessian`, `grassmannHessian_eq`, `secondDeriv_comp_grassmannExp`,
  `iteratedDeriv_two_comp_grassmannExp`, `grassmann_linearized_dynamics_eq`.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 3.2
  (`\label{subsec:dyn_grass}`, lines 497–549).

## Formalization Notes

None.
-/
@[expose] public section
namespace Papers.arxiv_2506_16420
open Complex Matrix
open scoped Matrix.Norms.Frobenius
private noncomputable def traceCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ where
  toFun := Matrix.trace
  map_add' := Matrix.trace_add
  map_smul' c A := by
    rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.trace_smul]; rfl
  cont := by unfold Matrix.trace Matrix.diag; fun_prop

private noncomputable def conjTransposeCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun := Matrix.conjTranspose
  map_add' := Matrix.conjTranspose_add
  map_smul' c A := by
    rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.conjTranspose_smul,
      RCLike.star_def, show starRingEnd ℂ (algebraMap ℝ ℂ c) = algebraMap ℝ ℂ c from
        Complex.ext rfl (by simp)]; rfl
  cont := by unfold Matrix.conjTranspose Matrix.transpose Matrix.map; fun_prop

private theorem isConst_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ t : ℝ, HasDerivAt f 0 t) :
    ∀ t : ℝ, f t = f 0 := fun t ↦ by
  have hmono := monotone_of_hasDerivAt_nonneg hf fun _ ↦ le_rfl
  have hanti := antitone_of_hasDerivAt_nonpos hf fun _ ↦ le_rfl
  rcases le_total 0 t with ht | ht
  exacts [le_antisymm (hanti ht) (hmono ht), le_antisymm (hmono ht) (hanti ht)]

section HamiltonianDynamics

open grassmannTangentSpace

/-- Riemannian gradient $\mathrm{grad}_{\mathcal{M}}\mathcal{E}(\gamma) = P_\gamma(H_\gamma) =
[\gamma, [\gamma, H_\gamma]]$ (Eq. `eq:proj_grad_grassmann`). -/
def grassmannGrad {r n : ℕ} (γ : GrassmannProjector r n) (H_γ : Matrix (Fin n) (Fin n) ℂ)
    (hH : H_γ.IsHermitian) : grassmannTangentSpace γ :=
  ⟨grassmannProj γ H_γ, by exact grassmannProj_mem γ hH⟩

@[simp] theorem coe_grassmannGrad {r n : ℕ} (γ : GrassmannProjector r n)
    (H_γ : Matrix (Fin n) (Fin n) ℂ) (hH : H_γ.IsHermitian) :
    (grassmannGrad γ H_γ hH : Matrix (Fin n) (Fin n) ℂ) = grassmannProj γ H_γ := rfl
theorem grassmannGrad_eq_commutator {r n : ℕ} (γ : GrassmannProjector r n)
    (H_γ : Matrix (Fin n) (Fin n) ℂ) (hH : H_γ.IsHermitian) :
    (grassmannGrad γ H_γ hH : Matrix (Fin n) (Fin n) ℂ) = commutator γ.1 (commutator γ.1 H_γ) :=
  grassmannProj_eq_commutator γ H_γ
theorem grassmannMetric_grassmannGrad {r n : ℕ} (γ : GrassmannProjector r n)
    (E : Matrix (Fin n) (Fin n) ℂ → ℝ) (H_γ : Matrix (Fin n) (Fin n) ℂ) (hH : H_γ.IsHermitian)
    (hgrad : ∀ M : Matrix (Fin n) (Fin n) ℂ, M.IsHermitian →
      (H_γ * M).trace.re = fderiv ℝ E γ.1 M) (Q : grassmannTangentSpace γ) :
    grassmannMetric γ (grassmannGrad γ H_γ hH) Q = fderiv ℝ E γ.1 Q.1 := by
  rw [grassmannMetric_eq_trace, coe_grassmannGrad]
  have horth := grassmannProj_orthogonal γ H_γ Q
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, sub_eq_zero] at horth
  rw [← horth]; exact hgrad Q.1 (isHermitian Q)
theorem grassmannJ_grassmannGrad {r n : ℕ} (γ : GrassmannProjector r n)
    (H_γ : Matrix (Fin n) (Fin n) ℂ) (hH : H_γ.IsHermitian) :
    (grassmannJ γ (grassmannGrad γ H_γ hH) : Matrix (Fin n) (Fin n) ℂ) =
      (-Complex.I) • commutator H_γ γ.1 := by
  rw [coe_grassmannJ, coe_grassmannGrad, grassmannProj_eq_commutator,
    commutator_skew (commutator γ.1 (commutator γ.1 H_γ)) γ.1, triple_commutator_eq,
    commutator_skew γ.1 H_γ, neg_neg]

private theorem eq_zero_of_hasDerivAt_commutator {n : ℕ}
    (H Y : ℝ → Matrix (Fin n) (Fin n) ℂ) (hH : ∀ t : ℝ, (H t).IsHermitian)
    (hderiv : ∀ t : ℝ, HasDerivAt Y ((-Complex.I) • commutator (H t) (Y t)) t) (h0 : Y 0 = 0) :
    ∀ t : ℝ, Y t = 0 := by
  let N : ℝ → ℝ := fun t ↦ ((Y t)ᴴ * Y t).trace.re
  have hN_deriv : ∀ t : ℝ, HasDerivAt N 0 t := fun t ↦ by
    have hYstar : HasDerivAt (fun s ↦ (Y s)ᴴ) (((-Complex.I) • commutator (H t) (Y t))ᴴ) t :=
      (conjTransposeCLM n).hasFDerivAt.comp_hasDerivAt t (hderiv t)
    have htr : HasDerivAt (fun s ↦ ((Y s)ᴴ * Y s).trace)
        ((((-Complex.I) • commutator (H t) (Y t))ᴴ * Y t +
          (Y t)ᴴ * ((-Complex.I) • commutator (H t) (Y t))).trace) t :=
      (traceCLM n).hasFDerivAt.comp_hasDerivAt t (hYstar.mul (hderiv t))
    have hzero : (((-Complex.I) • commutator (H t) (Y t))ᴴ * Y t +
        (Y t)ᴴ * ((-Complex.I) • commutator (H t) (Y t))).trace = 0 := by
      rw [Matrix.conjTranspose_smul, conjTranspose_commutator, hH t]
      simp only [RCLike.star_def, star_neg, Complex.conj_I, neg_neg]
      have hcomm_tr :
          (commutator (Y t)ᴴ (H t) * Y t - (Y t)ᴴ * commutator (H t) (Y t)).trace = 0 := by
        rw [show commutator (Y t)ᴴ (H t) * Y t - (Y t)ᴴ * commutator (H t) (Y t) =
            commutator ((Y t)ᴴ * Y t) (H t) by
          simp only [commutator_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel,
          trace_commutator]
      calc ((Complex.I • commutator (Y t)ᴴ (H t)) * Y t +
            (Y t)ᴴ * ((-Complex.I) • commutator (H t) (Y t))).trace
          = Complex.I * (commutator (Y t)ᴴ (H t) * Y t -
              (Y t)ᴴ * commutator (H t) (Y t)).trace := by
              rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
                Matrix.trace_smul, Matrix.trace_sub]; simp only [smul_eq_mul]; ring
        _ = 0 := by rw [hcomm_tr, mul_zero]
    rw [hzero] at htr; exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t htr
  intro t; have hNt : N t = 0 := by rw [isConst_of_hasDerivAt_zero hN_deriv t]; simp [N, h0]
  have hconj_tr : star ((Y t)ᴴ * Y t).trace = ((Y t)ᴴ * Y t).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have htr0 : ((Y t)ᴴ * Y t).trace = 0 := Complex.ext hNt (Complex.conj_eq_iff_im.1 hconj_tr)
  rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul] at htr0
  exact inner_self_eq_zero.1 htr0

/-- **Grassmann invariance along the von Neumann flow** (Eq. `eq:dynamics_on_Grassmann`). -/
theorem grassmann_invariant_along_flow {r n : ℕ}
    (γ : ℝ → Matrix (Fin n) (Fin n) ℂ) (H : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hderiv : ∀ t : ℝ, HasDerivAt γ ((-Complex.I) • commutator (H (γ t)) (γ t)) t)
    (hH : ∀ t : ℝ, (H (γ t)).IsHermitian) (γ₀ : GrassmannProjector r n) (h0 : γ 0 = γ₀.1) :
    ∀ t : ℝ, (γ t).IsHermitian ∧ γ t * γ t = γ t ∧ (γ t).trace = (r : ℂ) := by
  have hherm : ∀ t : ℝ, (γ t).IsHermitian := by
    let Y : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ (γ t)ᴴ - γ t
    have hY_deriv : ∀ t : ℝ, HasDerivAt Y ((-Complex.I) • commutator (H (γ t)) (Y t)) t :=
      fun t ↦ by
        have h1 : HasDerivAt (fun s ↦ (γ s)ᴴ) (((-Complex.I) • commutator (H (γ t)) (γ t))ᴴ) t :=
          (conjTransposeCLM n).hasFDerivAt.comp_hasDerivAt t (hderiv t)
        refine (h1.sub (hderiv t)).congr_deriv ?_
        rw [Matrix.conjTranspose_smul, conjTranspose_commutator, hH t]
        simp only [RCLike.star_def, star_neg, Complex.conj_I, neg_neg, Y, commutator_def,
          Matrix.mul_sub, Matrix.sub_mul, smul_sub, neg_smul]; abel
    intro t; exact sub_eq_zero.1
      (eq_zero_of_hasDerivAt_commutator (fun s ↦ H (γ s)) Y hH hY_deriv (by simp [Y, h0]) t)
  have hidem : ∀ t : ℝ, γ t * γ t = γ t := by
    let Z : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ γ t * γ t - γ t
    have hZ_deriv : ∀ t : ℝ, HasDerivAt Z ((-Complex.I) • commutator (H (γ t)) (Z t)) t :=
      fun t ↦ by
        refine (((hderiv t).mul (hderiv t)).sub (hderiv t)).congr_deriv ?_
        calc ((-Complex.I) • commutator (H (γ t)) (γ t)) * γ t +
              γ t * ((-Complex.I) • commutator (H (γ t)) (γ t)) -
              (-Complex.I) • commutator (H (γ t)) (γ t)
            = (-Complex.I) • (commutator (H (γ t)) (γ t) * γ t +
                γ t * commutator (H (γ t)) (γ t) - commutator (H (γ t)) (γ t)) := by
                rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, ← smul_sub]
          _ = (-Complex.I) • commutator (H (γ t)) (Z t) := by
              congr 1; simp only [Z, commutator_def, Matrix.sub_mul, Matrix.mul_sub,
                Matrix.mul_assoc]
              abel
    intro t; exact sub_eq_zero.1
      (eq_zero_of_hasDerivAt_commutator (fun s ↦ H (γ s)) Z hH hZ_deriv (by simp [Z, h0]) t)
  have htr : ∀ t : ℝ, (γ t).trace = (r : ℂ) := by
    have htr_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ (γ s).trace) 0 t := fun t ↦ by
      have hd : HasDerivAt (fun s ↦ (γ s).trace)
          ((-Complex.I) • commutator (H (γ t)) (γ t)).trace t :=
        (traceCLM n).hasFDerivAt.comp_hasDerivAt t (hderiv t)
      have hzero : ((-Complex.I) • commutator (H (γ t)) (γ t)).trace = 0 := by
        rw [Matrix.trace_smul, trace_commutator, smul_zero]
      rwa [hzero] at hd
    intro t; rw [Complex.ext
      (isConst_of_hasDerivAt_zero (fun s ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
        (htr_deriv s)) t)
      (isConst_of_hasDerivAt_zero (fun s ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
        (htr_deriv s)) t), h0, γ₀.trace]
  intro t; exact ⟨hherm t, hidem t, htr t⟩

/-- Conservation of energy $\frac{d}{dt} E(\gamma(t)) = 0$ along the von Neumann flow. -/
theorem grassmann_energy_conserved_along_flow {r n : ℕ}
    (γ : ℝ → Matrix (Fin n) (Fin n) ℂ) (E : Matrix (Fin n) (Fin n) ℂ → ℝ)
    (H : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hderiv : ∀ t : ℝ, HasDerivAt γ ((-Complex.I) • commutator (H (γ t)) (γ t)) t)
    (hH : ∀ t : ℝ, (H (γ t)).IsHermitian) (hEdiff : ∀ t : ℝ, DifferentiableAt ℝ E (γ t))
    (hgrad : ∀ t : ℝ, ∀ M : Matrix (Fin n) (Fin n) ℂ, M.IsHermitian →
      (H (γ t) * M).trace.re = fderiv ℝ E (γ t) M)
    (γ₀ : GrassmannProjector r n) (h0 : γ 0 = γ₀.1) :
    ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ E (γ s)) 0 t ∧ E (γ t) = E (γ 0) := by
  have hinv := grassmann_invariant_along_flow γ H hderiv hH γ₀ h0
  have hEderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ E (γ s)) 0 t := fun t ↦ by
    have hchain : HasDerivAt (fun s : ℝ ↦ E (γ s))
        (fderiv ℝ E (γ t) ((-Complex.I) • commutator (H (γ t)) (γ t))) t :=
      (hEdiff t).hasFDerivAt.comp_hasDerivAt t (hderiv t)
    have hvel_herm : ((-Complex.I) • commutator (H (γ t)) (γ t)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, conjTranspose_commutator, hH t,
        (hinv t).1, commutator_skew (H (γ t)) (γ t), smul_neg, neg_smul]
      simp only [RCLike.star_def, star_neg, Complex.conj_I, neg_neg]
    have hzero : fderiv ℝ E (γ t) ((-Complex.I) • commutator (H (γ t)) (γ t)) = 0 := by
      rw [← hgrad t _ hvel_herm]
      have htr : (H (γ t) * ((-Complex.I) • commutator (H (γ t)) (γ t))).trace = 0 := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          show (H (γ t) * commutator (H (γ t)) (γ t)).trace = 0 by
            rw [commutator_def, Matrix.mul_sub, Matrix.trace_sub,
              Matrix.trace_mul_comm (H (γ t)) (γ t * H (γ t)),
              Matrix.mul_assoc (γ t) (H (γ t)) (H (γ t)),
              Matrix.trace_mul_comm (γ t) (H (γ t) * H (γ t)),
              ← Matrix.mul_assoc (H (γ t)) (H (γ t)) (γ t), sub_self], mul_zero]
      rw [htr, Complex.zero_re]
    rwa [hzero] at hchain
  intro t; exact ⟨hEderiv t, isConst_of_hasDerivAt_zero hEderiv t⟩

/-- Stationary-point characterization $P_\gamma(H_\gamma) = 0 \iff [H_\gamma, \gamma] = 0$
(Eq. `eq:critical_point_Grassmann`). -/
theorem grassmann_critical_iff_commutator_zero {r n : ℕ} (γ : GrassmannProjector r n)
    (H_γ : Matrix (Fin n) (Fin n) ℂ) : grassmannProj γ H_γ = 0 ↔ commutator H_γ γ.1 = 0 := by
  rw [grassmannProj_eq_commutator]; constructor
  · intro h; have htrip := triple_commutator_eq γ H_γ
    rw [h, commutator_zero] at htrip; rw [commutator_skew, ← htrip, neg_zero]
  · intro h; rw [show commutator γ.1 H_γ = 0 by rw [commutator_skew, h, neg_zero], commutator_zero]

/-- Ambient gradient extension $\mathcal{G}(M) := [M, [M, H(M)]]$ (line 531). -/
def grassmannGradExt {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := commutator M (commutator M (H M))

theorem commutator_commutator_mem {r n : ℕ} (γ : GrassmannProjector r n)
    {H_γ : Matrix (Fin n) (Fin n) ℂ} (hH : H_γ.IsHermitian) (Q : grassmannTangentSpace γ) :
    commutator γ.1 (commutator Q.1 H_γ) ∈ grassmannTangentSpace γ := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_commutator, conjTranspose_commutator,
      γ.conjTranspose_eq, hH, conjTranspose_eq Q]
    simp only [commutator_def, Matrix.mul_sub, Matrix.sub_mul]; abel
  · simp only [commutator_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc γ.1 γ.1 (Q.1 * H_γ), ← Matrix.mul_assoc γ.1 γ.1 (H_γ * Q.1),
      γ.mul_self]; abel

/-- Riemannian Hessian $\mathrm{Hess}_{\mathcal{M}}\mathcal{E}(\gamma_\star)(Q) =
[\gamma_\star, [Q, H_{\gamma_\star}]] + P_{\gamma_\star}(DH(\gamma_\star)(Q))$
(Eq. `eq:Hessian_Grassmann`). -/
def grassmannHessian {r n : ℕ} (γ : GrassmannProjector r n) (H_γ : Matrix (Fin n) (Fin n) ℂ)
    (hH : H_γ.IsHermitian) (dH : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hdH : ∀ Q : grassmannTangentSpace γ, (dH Q.1).IsHermitian)
    (Q : grassmannTangentSpace γ) : grassmannTangentSpace γ :=
  ⟨commutator γ.1 (commutator Q.1 H_γ) + grassmannProj γ (dH Q.1),
    by exact Submodule.add_mem _ (commutator_commutator_mem γ hH Q) (grassmannProj_mem γ (hdH Q))⟩

@[simp] theorem coe_grassmannHessian {r n : ℕ} (γ : GrassmannProjector r n)
    (H_γ : Matrix (Fin n) (Fin n) ℂ) (hH : H_γ.IsHermitian)
    (dH : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hdH : ∀ Q : grassmannTangentSpace γ, (dH Q.1).IsHermitian) (Q : grassmannTangentSpace γ) :
    (grassmannHessian γ H_γ hH dH hdH Q : Matrix (Fin n) (Fin n) ℂ) =
      commutator γ.1 (commutator Q.1 H_γ) + grassmannProj γ (dH Q.1) := rfl

theorem hasDerivAt_grassmannGradExt {r n : ℕ} (γ : GrassmannProjector r n)
    (H : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) (Q : grassmannTangentSpace γ)
    (dH_Q : Matrix (Fin n) (Fin n) ℂ) (hdH : HasDerivAt (fun t : ℝ ↦ H (γ.1 + t • Q.1)) dH_Q 0) :
    HasDerivAt (fun t : ℝ ↦ grassmannGradExt H (γ.1 + t • Q.1))
      (commutator Q.1 (commutator γ.1 (H γ.1)) +
        commutator γ.1 (commutator Q.1 (H γ.1)) + grassmannProj γ dH_Q) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ γ.1 + t • Q.1) Q.1 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const Q.1).const_add γ.1).congr_deriv (one_smul ℝ Q.1)
  have hcomm_deriv {A B : ℝ → Matrix (Fin n) (Fin n) ℂ} {A' B' : Matrix (Fin n) (Fin n) ℂ}
      (hA : HasDerivAt A A' 0) (hB : HasDerivAt B B' 0) :
      HasDerivAt (fun t : ℝ ↦ commutator (A t) (B t))
        (commutator A' (B 0) + commutator (A 0) B') 0 := by
    refine ((hA.mul hB).sub (hB.mul hA)).congr_deriv ?_; simp only [commutator_def]; abel
  refine (hcomm_deriv hline (hcomm_deriv hline hdH)).congr_deriv ?_
  simp only [zero_smul, add_zero, commutator_add_right, grassmannProj_eq_commutator]; abel

/-- Riemannian Hessian formula $P_{\gamma_\star}(D\mathcal{G}(\gamma_\star)(Q)) =
[\gamma_\star, [Q, H_{\gamma_\star}]] + P_{\gamma_\star}(DH(\gamma_\star)(Q))$
(Eq. `eq:Hessian_Grassmann`). -/
theorem grassmannHessian_eq {r n : ℕ} (γs : GrassmannProjector r n)
    (H : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hcrit : commutator (H γs.1) γs.1 = 0) (hHdiff : DifferentiableAt ℝ H γs.1)
    (Q : grassmannTangentSpace γs) :
    grassmannProj γs (fderiv ℝ (grassmannGradExt H) γs.1 Q.1) =
      commutator γs.1 (commutator Q.1 (H γs.1)) + grassmannProj γs (fderiv ℝ H γs.1 Q.1) := by
  have hline : HasDerivAt (fun t : ℝ ↦ γs.1 + t • Q.1) Q.1 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const Q.1).const_add γs.1).congr_deriv (one_smul ℝ Q.1)
  have hHdiff0 : HasFDerivAt H (fderiv ℝ H γs.1) (γs.1 + (0 : ℝ) • Q.1) := by
    simpa only [zero_smul, add_zero] using hHdiff.hasFDerivAt
  have hdH := hHdiff0.comp_hasDerivAt 0 hline
  have hG := hasDerivAt_grassmannGradExt γs H Q (fderiv ℝ H γs.1 Q.1) hdH
  have hGdiff : DifferentiableAt ℝ (grassmannGradExt H) γs.1 := by
    have hid : DifferentiableAt ℝ (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M) γs.1 :=
      differentiableAt_id
    have hc1 := (hid.mul hHdiff).sub (hHdiff.mul hid)
    exact (hid.mul hc1).sub (hc1.mul hid)
  have hGdiff0 : HasFDerivAt (grassmannGradExt H) (fderiv ℝ (grassmannGradExt H) γs.1)
      (γs.1 + (0 : ℝ) • Q.1) := by simpa only [zero_smul, add_zero] using hGdiff.hasFDerivAt
  have hG2 : HasDerivAt ((grassmannGradExt H) ∘ fun t : ℝ ↦ γs.1 + t • Q.1)
      (fderiv ℝ (grassmannGradExt H) γs.1 Q.1) 0 := hGdiff0.comp_hasDerivAt 0 hline
  change HasDerivAt (fun t : ℝ ↦ grassmannGradExt H (γs.1 + t • Q.1)) _ 0 at hG2
  have hcrit' : commutator γs.1 (H γs.1) = 0 := by rw [commutator_skew, hcrit, neg_zero]
  rw [hG2.unique hG, hcrit', commutator_zero, zero_add,
    show ∀ A B : Matrix (Fin n) (Fin n) ℂ,
      grassmannProj γs (A + B) = grassmannProj γs A + grassmannProj γs B from fun A B ↦ by
        simp only [grassmannProj_eq_commutator, commutator_add_right],
    grassmannProj_eq_commutator γs (commutator γs.1 _), triple_commutator_eq,
    grassmannProj_idempotent]

theorem isHermitian_fderiv_of_isHermitian {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) (hH : ∀ M, (H M).IsHermitian)
    (M Q : Matrix (Fin n) (Fin n) ℂ) (hHdiff : DifferentiableAt ℝ H M) :
    (fderiv ℝ H M Q).IsHermitian := by
  have hline : HasDerivAt (fun t : ℝ ↦ M + t • Q) Q 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const Q).const_add M).congr_deriv (one_smul ℝ Q)
  have hHdiff0 : HasFDerivAt H (fderiv ℝ H M) (M + (0 : ℝ) • Q) := by
    simpa only [zero_smul, add_zero] using hHdiff.hasFDerivAt
  have hd1 := hHdiff0.comp_hasDerivAt 0 hline
  have hd2 : HasDerivAt (fun t : ℝ ↦ (H (M + t • Q))ᴴ) ((fderiv ℝ H M Q)ᴴ) 0 :=
    (conjTransposeCLM n).hasFDerivAt.comp_hasDerivAt 0 hd1
  rw [show (fun t : ℝ ↦ (H (M + t • Q))ᴴ) = fun t : ℝ ↦ H (M + t • Q) from
    funext fun t ↦ hH (M + t • Q)] at hd2
  exact hd2.unique hd1

private def basisMat {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b ↦ if a = i ∧ b = j then 1 else 0

private theorem matrix_eq_sum_basisMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A = ∑ i : Fin n, ∑ j : Fin n,
      ((A i j).re • basisMat i j + (A i j).im • (Complex.I • basisMat i j)) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, basisMat, Matrix.of_apply,
    Complex.real_smul, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp [Complex.re_add_im]
  · intro j _ hj; simp [hj.symm]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · intro i _ hi; simp [hi.symm]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

private theorem hasDerivAt_of_entrywise {n : ℕ} {f : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {f' : Matrix (Fin n) (Fin n) ℂ} {x : ℝ}
    (hcomp : ∀ i j : Fin n, HasDerivAt (fun t ↦ f t i j) (f' i j) x) : HasDerivAt f f' x := by
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin n))) fun i _ ↦
    HasDerivAt.sum (u := (Finset.univ : Finset (Fin n))) fun j _ ↦
      ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hcomp i j)).smul_const (basisMat i j)).add
        ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hcomp i j)).smul_const
          (Complex.I • basisMat i j))
  exact hsum.congr_of_eventuallyEq (.of_forall fun t ↦ by
    simp only [Finset.sum_apply, Pi.add_apply]; exact matrix_eq_sum_basisMat (f t))
    |>.congr_deriv (matrix_eq_sum_basisMat f').symm

private theorem hasDerivAt_of_frobenius {n : ℕ}
    {f : ℝ → Matrix (Fin n) (Fin n) ℂ} {f' : Matrix (Fin n) (Fin n) ℂ} {x : ℝ}
    (hf : @HasDerivAt ℝ _ (Matrix (Fin n) (Fin n) ℂ) Matrix.frobeniusNormedRing.toAddCommGroup
      (NormedAlgebra.toNormedSpace (Matrix (Fin n) (Fin n) ℂ)).toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ f f' x) : HasDerivAt f f' x := by
  refine hasDerivAt_of_entrywise fun i j ↦ ?_
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.frobeniusNormedRing
  let φ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm A i j
  exact φ.hasFDerivAt.comp_hasDerivAt x hf

private theorem hasDerivAt_to_frobenius {n : ℕ} {f : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {f' : Matrix (Fin n) (Fin n) ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    @HasDerivAt ℝ _ (Matrix (Fin n) (Fin n) ℂ) Matrix.frobeniusNormedRing.toAddCommGroup
      (NormedAlgebra.toNormedSpace (Matrix (Fin n) (Fin n) ℂ)).toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ f f' x := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.frobeniusNormedRing
  let _ : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℂ) :=
    NormedAlgebra.toNormedSpace (Matrix (Fin n) (Fin n) ℂ)
  have hcomp : ∀ i j : Fin n, HasDerivAt (fun t ↦ f t i j) (f' i j) x := fun i j ↦ by
    have hcont : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A i j) := by fun_prop
    rw [hasDerivAt_iff_tendsto_slope]
    exact (hcont.tendsto f').comp (hasDerivAt_iff_tendsto_slope.1 hf)
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin n))) fun i _ ↦
    HasDerivAt.sum (u := (Finset.univ : Finset (Fin n))) fun j _ ↦
      ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hcomp i j)).smul_const (basisMat i j)).add
        ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hcomp i j)).smul_const
          (Complex.I • basisMat i j))
  exact hsum.congr_of_eventuallyEq (.of_forall fun t ↦ by
    simp only [Finset.sum_apply, Pi.add_apply]; exact matrix_eq_sum_basisMat (f t))
    |>.congr_deriv (matrix_eq_sum_basisMat f').symm

private theorem hasDerivAt_matrix_mul {n : ℕ}
    {f g : ℝ → Matrix (Fin n) (Fin n) ℂ} {f' g' : Matrix (Fin n) (Fin n) ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ f t * g t) (f' * g x + f x * g') x :=
  hasDerivAt_of_frobenius ((hasDerivAt_to_frobenius hf).mul (hasDerivAt_to_frobenius hg))

/-- Second-order directional derivative along the Grassmann exponential curve at a critical point
$\gamma_\star$:
$$\left.\frac{d^2}{dt^2}\right|_{t=0} E\big(\mathrm{Exp}_{\gamma_\star}(t Q)\big) =
g_{\gamma_\star}\big(Q, \mathrm{Hess}_{\mathcal{M}}\mathcal{E}(\gamma_\star)(Q)\big).$$ -/
theorem secondDeriv_comp_grassmannExp {r n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℂ → ℝ) (H : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hE : ContDiff ℝ 2 E) (hH : ∀ M : Matrix (Fin n) (Fin n) ℂ, (H M).IsHermitian)
    (hgrad : ∀ M N : Matrix (Fin n) (Fin n) ℂ, N.IsHermitian →
      (H M * N).trace.re = fderiv ℝ E M N)
    (γs : GrassmannProjector r n) (hcrit : commutator (H γs.1) γs.1 = 0)
    (hHdiff : DifferentiableAt ℝ H γs.1) (Q : grassmannTangentSpace γs) :
    HasDerivAt (deriv (fun t : ℝ ↦ E (grassmannExp γs (t • Q)).1))
      (grassmannMetric γs Q (grassmannHessian γs (H γs.1) (hH γs.1) (fderiv ℝ H γs.1)
        (fun Q' ↦ isHermitian_fderiv_of_isHermitian H hH γs.1 Q'.1 hHdiff) Q)) 0 := by
  set X := commutator γs.1 Q.1
  let c : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ (grassmannExp γs (t • Q)).1
  let c' : ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun t ↦ NormedSpace.exp (t • X) * (-Q.1) * NormedSpace.exp (t • (-X))
  have hc_eq : c = fun t ↦ NormedSpace.exp (t • X) * γs.1 * NormedSpace.exp (t • (-X)) := by
    ext1 t; change (grassmannExp γs (t • Q)).1 = _
    rw [coe_grassmannExp, Submodule.coe_smul, RCLike.real_smul_eq_coe_smul (K := ℂ),
      commutator_smul_right, ← RCLike.real_smul_eq_coe_smul (K := ℂ) t X, smul_neg]
  have hc_deriv : ∀ t : ℝ, HasDerivAt c (c' t) t := fun t ↦ by
    rw [hc_eq]
    refine (((hasDerivAt_exp_smul_const X t).mul_const γs.1).mul
      (hasDerivAt_exp_smul_const (-X) t)).congr_deriv ?_
    have hcomm : NormedSpace.exp (t • (-X)) * X = X * NormedSpace.exp (t • (-X)) :=
      (by simp only [Commute, SemiconjBy, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg,
        Matrix.neg_mul] : Commute X (t • (-X))).exp_right.symm.eq
    calc NormedSpace.exp (t • X) * X * γs.1 * NormedSpace.exp (t • (-X)) +
          NormedSpace.exp (t • X) * γs.1 * (NormedSpace.exp (t • (-X)) * (-X))
        = NormedSpace.exp (t • X) * commutator X γs.1 * NormedSpace.exp (t • (-X)) := by
            rw [Matrix.mul_neg, hcomm, Matrix.mul_neg, ← sub_eq_add_neg]
            simp only [commutator_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = c' t := by rw [commutator_commutator_self γs Q]
  have hc'_herm : ∀ t : ℝ, (c' t).IsHermitian := fun t ↦ by
    have hexp_star : (NormedSpace.exp (t • X))ᴴ = NormedSpace.exp (t • (-X)) := by
      rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial,
        commutator_skewHermitian γs Q, smul_neg]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hexp_star,
      show (NormedSpace.exp (t • (-X)))ᴴ = NormedSpace.exp (t • X) from by
        rw [← hexp_star, Matrix.conjTranspose_conjTranspose],
      Matrix.conjTranspose_neg, conjTranspose_eq Q, ← Matrix.mul_assoc]
  have hE_diff1 : Differentiable ℝ E := hE.differentiable (by norm_num)
  have hfirst : (deriv (fun t : ℝ ↦ E (c t))) = fun t ↦ (H (c t) * c' t).trace.re := by
    ext1 t; have hchain := (hE_diff1 (c t)).hasFDerivAt.comp_hasDerivAt t (hc_deriv t)
    change deriv (E ∘ c) t = _; rw [hchain.deriv]; exact (hgrad (c t) (c' t) (hc'_herm t)).symm
  rw [hfirst]
  have hc0 : c 0 = γs.1 := by simp [c]
  have hc'0 : c' 0 = -Q.1 := by simp [c']
  have hc'_deriv : @HasDerivAt ℝ _ (Matrix (Fin n) (Fin n) ℂ)
      Matrix.frobeniusNormedRing.toAddCommGroup
      (NormedAlgebra.toNormedSpace (Matrix (Fin n) (Fin n) ℂ)).toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ c' (commutator Q.1 X) 0 := by
    refine (TauCeti.hasDerivAt_exp_mul_const_mul_exp_neg X (-Q.1)).congr_deriv ?_
    simp only [commutator_def, Matrix.neg_mul, Matrix.mul_neg]; abel
  have hc0_deriv : HasDerivAt c (-Q.1) 0 := by simpa [hc'0] using hc_deriv 0
  have hHdiff0 : HasFDerivAt H (fderiv ℝ H γs.1) (c 0) := by
    simpa [hc0] using hHdiff.hasFDerivAt
  have hHc_deriv : HasDerivAt (fun t : ℝ ↦ H (c t)) (fderiv ℝ H γs.1 (-Q.1)) 0 :=
    hHdiff0.comp_hasDerivAt 0 hc0_deriv
  have hprod : HasDerivAt (fun t : ℝ ↦ H (c t) * c' t)
      (fderiv ℝ H γs.1 (-Q.1) * (-Q.1) + H γs.1 * commutator Q.1 X) 0 := by
    simpa only [hc0, hc'0] using
      hasDerivAt_matrix_mul hHc_deriv (hasDerivAt_of_frobenius hc'_deriv)
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    ((traceCLM n).hasFDerivAt.comp_hasDerivAt 0 hprod)).congr_deriv ?_
  change (fderiv ℝ H γs.1 (-Q.1) * (-Q.1) + H γs.1 * commutator Q.1 X).trace.re =
    grassmannMetric γs Q (grassmannHessian γs (H γs.1) (hH γs.1) (fderiv ℝ H γs.1)
      (fun Q' ↦ isHermitian_fderiv_of_isHermitian H hH γs.1 Q'.1 hHdiff) Q)
  rw [grassmannMetric_eq_trace, coe_grassmannHessian, Matrix.mul_add, Matrix.trace_add,
    Complex.add_re, Matrix.trace_add, Complex.add_re]
  have hterm1 : (fderiv ℝ H γs.1 (-Q.1) * (-Q.1)).trace.re =
      (Q.1 * grassmannProj γs (fderiv ℝ H γs.1 Q.1)).trace.re := by
    rw [map_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have horth := grassmannProj_orthogonal γs (fderiv ℝ H γs.1 Q.1) Q
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, sub_eq_zero] at horth
    rw [horth, Matrix.trace_mul_comm]
  have hterm2 : (H γs.1 * commutator Q.1 X).trace.re =
      (Q.1 * commutator γs.1 (commutator Q.1 (H γs.1))).trace.re := by
    congr 1; have hHγ : H γs.1 * γs.1 = γs.1 * H γs.1 := sub_eq_zero.1 hcrit
    simp only [X, commutator_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub,
      Matrix.mul_assoc]
    rw [show (H γs.1 * (Q.1 * (γs.1 * Q.1))).trace = (Q.1 * (γs.1 * (Q.1 * H γs.1))).trace by
        rw [Matrix.trace_mul_comm (H γs.1) (Q.1 * (γs.1 * Q.1)), Matrix.mul_assoc,
          Matrix.mul_assoc],
      show (H γs.1 * (Q.1 * (Q.1 * γs.1))).trace = (Q.1 * (Q.1 * (H γs.1 * γs.1))).trace by
        rw [Matrix.trace_mul_comm (H γs.1) (Q.1 * (Q.1 * γs.1)), Matrix.mul_assoc,
          Matrix.mul_assoc, ← hHγ],
      show (H γs.1 * (γs.1 * (Q.1 * Q.1))).trace = (Q.1 * (γs.1 * (H γs.1 * Q.1))).trace by
        rw [← Matrix.mul_assoc (H γs.1) γs.1 (Q.1 * Q.1), hHγ,
          Matrix.mul_assoc γs.1 (H γs.1) (Q.1 * Q.1), ← Matrix.mul_assoc (H γs.1) Q.1 Q.1,
          Matrix.trace_mul_comm γs.1 ((H γs.1 * Q.1) * Q.1),
          Matrix.mul_assoc (H γs.1 * Q.1) Q.1 γs.1,
          Matrix.trace_mul_comm (H γs.1 * Q.1) (Q.1 * γs.1),
          Matrix.mul_assoc Q.1 γs.1 (H γs.1 * Q.1)],
      show (Q.1 * (H γs.1 * (Q.1 * γs.1))).trace = (Q.1 * (γs.1 * (Q.1 * H γs.1))).trace by
        rw [← Matrix.mul_assoc Q.1 (H γs.1) (Q.1 * γs.1),
          Matrix.trace_mul_comm (Q.1 * H γs.1) (Q.1 * γs.1),
          Matrix.mul_assoc Q.1 γs.1 (Q.1 * H γs.1)]]; ring
  rw [hterm1, hterm2, add_comm]

theorem iteratedDeriv_two_comp_grassmannExp {r n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℂ → ℝ) (H : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hE : ContDiff ℝ 2 E) (hH : ∀ M : Matrix (Fin n) (Fin n) ℂ, (H M).IsHermitian)
    (hgrad : ∀ M N : Matrix (Fin n) (Fin n) ℂ, N.IsHermitian →
      (H M * N).trace.re = fderiv ℝ E M N)
    (γs : GrassmannProjector r n) (hcrit : commutator (H γs.1) γs.1 = 0)
    (hHdiff : DifferentiableAt ℝ H γs.1) (Q : grassmannTangentSpace γs) :
    iteratedDeriv 2 (fun t : ℝ ↦ E (grassmannExp γs (t • Q)).1) 0 =
      grassmannMetric γs Q (grassmannHessian γs (H γs.1) (hH γs.1) (fderiv ℝ H γs.1)
        (fun Q' ↦ isHermitian_fderiv_of_isHermitian H hH γs.1 Q'.1 hHdiff) Q) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (secondDeriv_comp_grassmannExp E H hE hH hgrad γs hcrit hHdiff Q).deriv

/-- Linearized dynamics equation on Grassmann manifolds (Eq. `eq:linearized_dynamics_GM`):
$$J_{\gamma_\star}\big(\mathrm{Hess}_{\mathcal{M}}\mathcal{E}(\gamma_\star)(Q)\big) =
-i [H_{\gamma_\star}, Q] - i [DH(\gamma_\star)(Q), \gamma_\star].$$ -/
theorem grassmann_linearized_dynamics_eq {r n : ℕ} (γs : GrassmannProjector r n)
    (H_γ : Matrix (Fin n) (Fin n) ℂ) (hH : H_γ.IsHermitian) (hcrit : commutator H_γ γs.1 = 0)
    (dH : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hdH : ∀ Q : grassmannTangentSpace γs, (dH Q.1).IsHermitian) (Q : grassmannTangentSpace γs) :
    (grassmannJ γs (grassmannHessian γs H_γ hH dH hdH Q) : Matrix (Fin n) (Fin n) ℂ) =
      (-Complex.I) • commutator H_γ Q.1 - Complex.I • commutator (dH Q.1) γs.1 := by
  have hHγ : H_γ * γs.1 = γs.1 * H_γ := sub_eq_zero.1 hcrit
  have h1 : commutator (commutator γs.1 (commutator Q.1 H_γ)) γs.1 = commutator H_γ Q.1 := by
    simp only [commutator_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [show γs.1 * (Q.1 * (H_γ * γs.1)) = 0 by
        rw [hHγ, ← Matrix.mul_assoc Q.1 γs.1 H_γ, ← Matrix.mul_assoc γs.1 (Q.1 * γs.1) H_γ,
          ← Matrix.mul_assoc γs.1 Q.1 γs.1, proj_mul_proj Q, Matrix.zero_mul],
      show γs.1 * (H_γ * (Q.1 * γs.1)) = 0 by
        rw [← Matrix.mul_assoc γs.1 H_γ (Q.1 * γs.1), ← hHγ,
          Matrix.mul_assoc H_γ γs.1 (Q.1 * γs.1), ← Matrix.mul_assoc γs.1 Q.1 γs.1,
          proj_mul_proj Q, Matrix.mul_zero],
      show Q.1 * (H_γ * (γs.1 * γs.1)) = Q.1 * γs.1 * H_γ by
        rw [γs.mul_self, hHγ, Matrix.mul_assoc],
      show H_γ * (Q.1 * (γs.1 * γs.1)) = H_γ * Q.1 * γs.1 by rw [γs.mul_self, Matrix.mul_assoc],
      show γs.1 * (γs.1 * (Q.1 * H_γ)) = γs.1 * Q.1 * H_γ by
        rw [← Matrix.mul_assoc γs.1 γs.1 (Q.1 * H_γ), γs.mul_self, Matrix.mul_assoc],
      show γs.1 * (γs.1 * (H_γ * Q.1)) = H_γ * γs.1 * Q.1 by
        rw [← Matrix.mul_assoc γs.1 γs.1 (H_γ * Q.1), γs.mul_self,
          ← Matrix.mul_assoc γs.1 H_γ Q.1, ← hHγ],
      show (0 - 0 - (Q.1 * γs.1 * H_γ - H_γ * Q.1 * γs.1)) -
          (γs.1 * Q.1 * H_γ - H_γ * γs.1 * Q.1 - (0 - 0)) =
          H_γ * (γs.1 * Q.1 + Q.1 * γs.1) - (γs.1 * Q.1 + Q.1 * γs.1) * H_γ by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel,
      proj_mul_add_mul_proj Q]
  simp only [coe_grassmannJ, coe_grassmannHessian, commutator_add_left, h1,
    show commutator (grassmannProj γs (dH Q.1)) γs.1 = commutator (dH Q.1) γs.1 by
      rw [grassmannProj_eq_commutator, commutator_skew _ γs.1, triple_commutator_eq,
        commutator_skew, neg_neg], smul_add, neg_smul]; abel

end HamiltonianDynamics
end Papers.arxiv_2506_16420
