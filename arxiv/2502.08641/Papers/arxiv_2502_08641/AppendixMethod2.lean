module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, "Constructing optimal Wannier
   functions via potential theory: isolated single band for matrix models", arXiv:2502.08641
   (v3), https://arxiv.org/abs/2502.08641v3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08641.GaugeChern
public import Papers.arxiv_2502_08641.OptimalWannier

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Appendix Method 2: Direct Computation of Optimal Gauge (Section 10.1)

This module formalizes the alternative optimal-gauge construction from Appendix Section 10.1
(`sec:method2`, `main.tex:2966-3235`, `fig:path`) of Hanwen Zhang, *"Constructing optimal Wannier
functions via potential theory: isolated single band for matrix models"* (`arXiv:2502.08641v3`),
under standard Lean axioms:

* **Stage 1 (`method2BerryCurvature_eq_localFrame_and_pseudoInverse`,
  `berryCurvatureXY_analyticOnNhd`, `berryCurvatureXY_periodic`)**: connects `berryCurvatureXY M`
  to the local-frame commutator formula (`eq:bcvcom`) and the Hermitian-pseudoinverse formula for
  arbitrary local gauge choices (`rmk:bc`), and establishes real-analyticity and
  $\Lambda^*$-periodicity of `berryCurvatureXY M`.
* **Stage 2 (`method2Potential`, `method2DivFreeConn`, `method2Potential_solvable_iff`,
  `method2Potential_spec`, `method2DivFreeConn_spec`, `method2RawAssignmentAt`,
  `method2RawAssignment`)**: solves the periodic Poisson equation $\Delta F = -\Omega_{xy}$ iff
  `firstChernNumberReal M = 0` (`eq:divless3`), defines the divergence-free Berry connection
  $\mathbf{A} = \nabla_\perp F$ (`eq:bcint`), and constructs the unique global real-analytic
  solution $\tilde{\mathbf{u}}$ on $\mathbb{R}^2$ to `HasBerryTransport M (method2DivFreeConn M)`
  (`eq:pfafstage2`).
* **Stage 3 (`hasBerryTransport_boundary_overlap_deriv_eq_zero`,
  `hasBerryTransport_shift_phase_const`, `method2Phase1`, `method2Phase2`, `method2HarmonicVec`,
  `method2UnshiftedOptimalAssignment`, `method2OptimalAssignment`,
  `method2OptimalAssignment_spec`)**:
  proves rectangle holonomy invariance along the boundary paths in `fig:path` via both global
  shift rigidity (`eqOn_smul_of_hasBerryTransport`) and direct boundary differentiation
  `deriv (fun κ₂ ↦ star (u (L.kEquiv ![-1/2, κ₂])) ⬝ᵥ u (L.kEquiv ![1/2, κ₂])) κ₂ = 0`, defines
  the harmonic shift `method2HarmonicVec` and periodic optimal Bloch frame
  `method2OptimalAssignment`, and proves global Wannier variance optimality and uniqueness.
* **Stage 4 (`method2Potential_trs`, `method2DivFreeConn_trs`,
  `method2_exists_real_unit_eigenvector`, `method2OptimalAssignment_trs`)**: under time-reversal
  symmetry `HasTRS M.H`, proves oddness of `method2Potential`, evenness of
  `method2DivFreeConn` (`eq:bcff`), existence of a real unit eigenvector at the base corner
  (`eq:initfreal`), and realty of Fourier coefficients `uCoeff` and `wannierFunction`.
-/

public section

noncomputable section

open Complex Filter Fourier Matrix MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Elementwise Real RealInnerProductSpace

namespace Papers.arxiv_2502_08641

/-! ### 0. Shared Calculus, Complex Phase, and Lattice-Shift Helpers -/

section Helpers

private lemma kEquiv_add_b₁ (L : Lattice2D) (a b : ℝ) :
    L.kEquiv ![a, b] + L.b₁ = L.kEquiv ![a + 1, b] := by
  simp only [Lattice2D.kEquiv_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, add_smul, one_smul]
  abel

private lemma kEquiv_add_b₂ (L : Lattice2D) (a b : ℝ) :
    L.kEquiv ![a, b] + L.b₂ = L.kEquiv ![a, b + 1] := by
  simp only [Lattice2D.kEquiv_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, add_smul, one_smul]
  abel

private lemma neg_kEquiv (L : Lattice2D) (a b : ℝ) :
    -L.kEquiv ![a, b] = L.kEquiv ![-a, -b] := by
  rw [← map_neg]; congr 1; ext i; fin_cases i <;> rfl

private lemma isReciprocalPeriodic_shift_int {α : Type*}
    {f : EuclideanSpace ℝ (Fin 2) → α} {b : EuclideanSpace ℝ (Fin 2)}
    (hb : ∀ k, f (k + b) = f k) (n : ℤ) (k : EuclideanSpace ℝ (Fin 2)) :
    f (k + (n : ℝ) • b) = f k := by
  have hnat : ∀ (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)), f (x + (m : ℝ) • b) = f x := fun m ↦ by
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      have heq : x + ((m + 1 : ℕ) : ℝ) • b = (x + (m : ℝ) • b) + b := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rw [heq, hb, ih]
  cases n with
  | ofNat m => simpa using hnat m k
  | negSucc m =>
    have hk : k + ((Int.negSucc m : ℤ) : ℝ) • b + ((m + 1 : ℕ) : ℝ) • b = k := by
      rw [Int.cast_negSucc, add_assoc, ← add_smul]
      simp
    exact (hnat (m + 1) (k + ((Int.negSucc m : ℤ) : ℝ) • b)).symm.trans (by rw [hk])

private lemma isReciprocalPeriodic_of_add_b₁_b₂ (L : Lattice2D) {α : Type*}
    {f : EuclideanSpace ℝ (Fin 2) → α} (hb₁ : ∀ k, f (k + L.b₁) = f k)
    (hb₂ : ∀ k, f (k + L.b₂) = f k) : L.IsReciprocalPeriodic f := fun k m ↦ by
  rw [L.recVec_def, ← add_assoc, isReciprocalPeriodic_shift_int hb₂ (m 1),
    isReciprocalPeriodic_shift_int hb₁ (m 0)]

private lemma exp_I_mul_im_log_eq_of_star_mul_eq_one {c : ℂ} (hc : star c * c = 1) :
    Complex.exp (Complex.I * ((Complex.log c).im : ℂ)) = c := by
  have hc_ne : c ≠ 0 := fun h0 ↦ by simp [h0] at hc
  have hnorm_sq : ‖c‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simpa [Complex.mul_re, sq] using congrArg Complex.re hc
  have hnorm : ‖c‖ = 1 := by nlinarith [norm_nonneg c]
  have hexp_re : Real.exp (Complex.log c).re = 1 := by
    calc Real.exp (Complex.log c).re = ‖Complex.exp (Complex.log c)‖ := (Complex.norm_exp _).symm
      _ = ‖c‖ := by rw [Complex.exp_log hc_ne]
      _ = 1 := hnorm
  have hre0 : (Complex.log c).re = 0 := (Real.exp_eq_one_iff _).mp hexp_re
  have hlog : Complex.log c = Complex.I * ((Complex.log c).im : ℂ) := by
    apply Complex.ext <;> simp [hre0]
  rw [← hlog, Complex.exp_log hc_ne]

private lemma neg_I_mul_log_re (z : ℂ) :
    (-Complex.I * Complex.log z).re = (Complex.log z).im := by
  simp

private lemma complex_star_dotProduct_self_eq_one_iff_norm {n : Type*} [Fintype n]
    {u v : n → ℂ} (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) {c : ℂ} (hvu : v = c • u) :
    star c * c = 1 := by
  have h1 : star (c • u) ⬝ᵥ (c • u) = (star c * c) * (star u ⬝ᵥ u) := by
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hvu, h1, hu, mul_one] at hv
  exact hv

private lemma fourierCoeff_comp_neg (L : Lattice2D) {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Continuous f) (m : Fin 2 → ℤ) :
    L.fourierCoeff (fun k ↦ f (-k)) m = L.fourierCoeff f (-m) := by
  have hc1 : Continuous fun k ↦ Complex.exp (-Complex.I * ⟪L.vec m, k⟫) * f (-k) :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul
      (hf.comp continuous_neg)
  have hc2 : Continuous fun k ↦ Complex.exp (-Complex.I * ⟪L.vec (-m), k⟫) * f k :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul hf
  rw [Lattice2D.fourierCoeff_def, Lattice2D.fourierCoeff_def,
    integral_recCell_eq L hc1.continuousOn, integral_recCell_eq L hc2.continuousOn]
  congr 2
  have hcomp : ∀ (g : EuclideanSpace ℝ (Fin 2) → ℂ),
      (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
        g (L.kEquiv ![κ₁, κ₂])) =
      ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
        g (L.kEquiv ![-κ₁, -κ₂]) := fun g ↦ by
    have hba : (-(1 / 2 : ℝ)) = (-1 / 2 : ℝ) := by norm_num
    have hab : (-(-1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
    have hneg1 := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      fun κ₁ ↦ ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), g (L.kEquiv ![κ₁, κ₂])
    rw [hba, hab] at hneg1
    rw [← hneg1]
    refine intervalIntegral.integral_congr fun κ₁ _ ↦ ?_
    have hneg2 := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      fun κ₂ ↦ g (L.kEquiv ![-κ₁, κ₂])
    rw [hba, hab] at hneg2
    exact hneg2.symm
  rw [hcomp fun k ↦ Complex.exp (-Complex.I * ⟪L.vec m, k⟫) * f (-k)]
  refine intervalIntegral.integral_congr fun κ₁ _ ↦ intervalIntegral.integral_congr fun κ₂ _ ↦ ?_
  rw [← neg_kEquiv, neg_neg, L.vec_neg, inner_neg_left, inner_neg_right]

private def starVecCLM {n : Type*} : (n → ℂ) →L[ℝ] (n → ℂ) where
  toLinearMap :=
    { toFun := star
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun r x ↦ by ext i; simp [Complex.real_smul] }
  cont := continuous_pi fun i ↦ Complex.continuous_conj.comp (continuous_apply i)

private lemma fderiv_star_neg_comp {n : Type*} [Finite n]
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} {k v : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u (-k)) :
    fderiv ℝ (fun x ↦ star (u (-x))) k v = -star (fderiv ℝ u (-k) v) := by
  let _ : Fintype n := Fintype.ofFinite n
  have hneg : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) k :=
    (hasFDerivAt_id k).neg
  have hcomp : HasFDerivAt (fun x ↦ star (u (-x)))
      ((starVecCLM (n := n)).comp ((fderiv ℝ u (-k)).comp
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))))) k :=
    (starVecCLM (n := n)).hasFDerivAt.comp k (hu.hasFDerivAt.comp k hneg)
  rw [hcomp.fderiv]
  simp [starVecCLM]

end Helpers

/-! ### 1. Stage 1: Berry Curvature via Local Frames and Pseudoinverses
(`eq:eigstage1`, `eq:bcvcom`) -/

section Stage1

variable {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)

/-- Stage 1 (`eq:eigstage1`, `eq:bcvcom`, `rmk:bc`): at every `k` and for any normalized
eigenvector `u` of `M.H k` with eigenvalue `M.E k`, the projector derivatives equal the
Hermitian-pseudoinverse expressions, `berryCurvatureXY M k` satisfies both the local-frame
commutator formula and the pseudoinverse formula, and changing `u` by an arbitrary phase factor
`e^{iθ}` leaves the commutator inner products invariant. -/
theorem method2BerryCurvature_eq_localFrame_and_pseudoInverse [DecidableEq n]
    (k : EuclideanSpace ℝ (Fin 2)) {u : n → ℂ} (hu_norm : star u ⬝ᵥ u = 1)
    (hu_eig : M.H k *ᵥ u = (M.E k : ℂ) • u) :
    kDerivX M.projector k *ᵥ u =
        -((M.H k - (M.E k : ℂ) • 1).hermitianPseudoInverse * kDerivX M.H k) *ᵥ u ∧
      kDerivY M.projector k *ᵥ u =
        -((M.H k - (M.E k : ℂ) • 1).hermitianPseudoInverse * kDerivY M.H k) *ᵥ u ∧
      berryCurvatureXY M k =
        (Complex.I *
          (star (kDerivX M.projector k *ᵥ u) ⬝ᵥ (kDerivY M.projector k *ᵥ u) -
            star (kDerivY M.projector k *ᵥ u) ⬝ᵥ (kDerivX M.projector k *ᵥ u))).re ∧
      berryCurvatureXY M k =
        (Complex.I *
          (star ((M.H k - (M.E k : ℂ) • 1).hermitianPseudoInverse *ᵥ (kDerivX M.H k *ᵥ u)) ⬝ᵥ
              ((M.H k - (M.E k : ℂ) • 1).hermitianPseudoInverse *ᵥ (kDerivY M.H k *ᵥ u)) -
            star ((M.H k - (M.E k : ℂ) • 1).hermitianPseudoInverse *ᵥ (kDerivY M.H k *ᵥ u)) ⬝ᵥ
              ((M.H k - (M.E k : ℂ) • 1).hermitianPseudoInverse *ᵥ
                (kDerivX M.H k *ᵥ u)))).re ∧
      ∀ θ : ℝ,
        star (kDerivX M.projector k *ᵥ (Complex.exp (Complex.I * (θ : ℂ)) • u)) ⬝ᵥ
            (kDerivY M.projector k *ᵥ (Complex.exp (Complex.I * (θ : ℂ)) • u)) =
          star (kDerivX M.projector k *ᵥ u) ⬝ᵥ (kDerivY M.projector k *ᵥ u) := by
  refine ⟨kDerivX_projector_mulVec_eq_neg_pseudoInverse M k hu_eig,
    kDerivY_projector_mulVec_eq_neg_pseudoInverse M k hu_eig,
    berryCurvatureXY_eq_localFrame M k hu_norm hu_eig,
    berryCurvatureXY_eq_pseudoInverse M k hu_norm hu_eig, fun θ ↦ ?_⟩
  have hcc :
      star (Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; simp
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, hcc, one_mul]

/-- The Berry curvature `berryCurvatureXY M` is globally real-analytic on `ℝ²` (`main.tex:3007`).
-/
theorem berryCurvatureXY_analyticOnNhd : AnalyticOnNhd ℝ (berryCurvatureXY M) Set.univ := by
  have hP := M.projector_analyticOnNhd
  have hX : AnalyticOnNhd ℝ (kDerivX M.projector) Set.univ := analyticOnNhd_kDerivX hP
  have hY : AnalyticOnNhd ℝ (kDerivY M.projector) Set.univ := analyticOnNhd_kDerivY hP
  have hmat_entry : ∀ {F : EuclideanSpace ℝ (Fin 2) → Matrix n n ℂ},
      AnalyticOnNhd ℝ F Set.univ → ∀ i j : n, AnalyticOnNhd ℝ (fun k ↦ F k i j) Set.univ :=
    fun {F} hF i j k hk ↦ by
      let pij : Matrix n n ℂ →L[ℝ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      exact (pij.analyticAt _).comp (hF k hk)
  intro k hk
  have htr : AnalyticAt ℝ (fun x ↦ ∑ i : n, ∑ j : n, M.projector x i j *
      (∑ l : n, kDerivX M.projector x j l * kDerivY M.projector x l i -
        ∑ l : n, kDerivY M.projector x j l * kDerivX M.projector x l i)) k :=
    Finset.analyticAt_fun_sum Finset.univ fun i _ ↦
      Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
        (hmat_entry hP i j k hk).mul
          ((Finset.analyticAt_fun_sum Finset.univ fun l _ ↦
              (hmat_entry hX j l k hk).mul (hmat_entry hY l i k hk)).sub
            (Finset.analyticAt_fun_sum Finset.univ fun l _ ↦
              (hmat_entry hY j l k hk).mul (hmat_entry hX l i k hk)))
  have hre := (Complex.reCLM.analyticAt _).comp
    ((show AnalyticAt ℝ (fun _ ↦ Complex.I) k from analyticAt_const).mul htr)
  exact hre.congr (Eventually.of_forall fun x ↦ by
    simp [berryCurvatureXY_def, Matrix.trace, Matrix.diag, Matrix.mul_apply])

/-- The Berry curvature `berryCurvatureXY M` is $\Lambda^*$-periodic (`main.tex:3007`). -/
theorem berryCurvatureXY_periodic : L.IsReciprocalPeriodic (berryCurvatureXY M) := fun k m ↦ by
  simp only [berryCurvatureXY_def, M.projector_periodic k m, M.projector_periodic.kDerivX k m,
    M.projector_periodic.kDerivY k m]

end Stage1

/-! ### 2. Stage 2: Poisson Potential, Divergence-Free Connection, and Berry Transport
(`eq:divless3`–`eq:pfafstage2`) -/

section Stage2

variable {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)

/-- Periodic Poisson potential `F` solving `laplacian2D F = -berryCurvatureXY M` (`eq:divless3`,
`eq:poisol2`, `main.tex:3010`). -/
def method2Potential : EuclideanSpace ℝ (Fin 2) → ℝ :=
  torusPoissonPotential L (-berryCurvatureXY M)

theorem method2Potential_def (k : EuclideanSpace ℝ (Fin 2)) :
    method2Potential M k = torusPoissonPotential L (-berryCurvatureXY M) k := by
  rw [method2Potential]

/-- Fourier series formula for `method2Potential M` (`main.tex:3010`):
$F(\mathbf{k}) = \sum_{\mathbf{R} \neq \mathbf{0}} \frac{(\Omega_{xy})_{\mathbf{R}}}
{\|\mathbf{R}\|^2} e^{\mathrm{i}\mathbf{R}\cdot\mathbf{k}}$. -/
theorem method2Potential_eq_fourierSeries (k : EuclideanSpace ℝ (Fin 2)) :
    method2Potential M k =
      (∑' m : Fin 2 → ℤ,
        if m = 0 then (0 : ℂ)
        else (L.fourierCoeff (fun x ↦ (berryCurvatureXY M x : ℂ)) m / ((‖L.vec m‖ : ℂ) ^ 2)) *
          Complex.exp (Complex.I * ⟪L.vec m, k⟫)).re := by
  rw [method2Potential_def, torusPoissonPotential_def]
  congr 1; congr 1; ext m
  split_ifs with hm
  · rfl
  · have hfc : L.fourierCoeff (fun x ↦ ((-berryCurvatureXY M) x : ℂ)) m =
        -L.fourierCoeff (fun x ↦ (berryCurvatureXY M x : ℂ)) m := by
      rw [Lattice2D.fourierCoeff_def, Lattice2D.fourierCoeff_def]
      simp only [Pi.neg_apply, Complex.ofReal_neg, mul_neg,
        MeasureTheory.integral_neg, mul_neg]
    rw [hfc]; ring

/-- Divergence-free Berry connection `A = ∇⊥ F = (∂_{k_y} F, -∂_{k_x} F)` (`eq:bcint`). -/
def method2DivFreeConn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  perpGrad2D (method2Potential M)

theorem method2DivFreeConn_def (k : EuclideanSpace ℝ (Fin 2)) :
    method2DivFreeConn M k = perpGrad2D (method2Potential M) k := by
  rw [method2DivFreeConn]

@[simp]
theorem method2DivFreeConn_apply_zero (k : EuclideanSpace ℝ (Fin 2)) :
    method2DivFreeConn M k 0 = kDerivY (method2Potential M) k := by
  rw [method2DivFreeConn_def, perpGrad2D_apply_zero]

@[simp]
theorem method2DivFreeConn_apply_one (k : EuclideanSpace ℝ (Fin 2)) :
    method2DivFreeConn M k 1 = -kDerivX (method2Potential M) k := by
  rw [method2DivFreeConn_def, perpGrad2D_apply_one]

private lemma method2Curvature_coeff_decay :
    ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ m : Fin 2 → ℤ,
      ‖if m = 0 then (0 : ℂ)
        else L.fourierCoeff (fun x ↦ (berryCurvatureXY M x : ℂ)) m / ((‖L.vec m‖ : ℂ) ^ 2)‖ ≤
        C * Real.exp (-α * ‖L.vec m‖) := by
  have hgℂ_an : AnalyticOnNhd ℝ (fun x ↦ (berryCurvatureXY M x : ℂ)) Set.univ := fun k hk ↦
    (Complex.ofRealCLM.analyticAt _).comp (berryCurvatureXY_analyticOnNhd M k hk)
  obtain ⟨C, hC, α, hα, hg_dec⟩ := exists_exp_decay_fourierCoeff_of_analytic_periodic L hgℂ_an
    (berryCurvatureXY_periodic M).ofReal
  obtain ⟨c₀, hc₀, hlb⟩ := L.exists_pos_le_norm_vec
  refine ⟨C / c₀ ^ 2, div_pos hC (sq_pos_of_pos hc₀), α, hα, fun m ↦ ?_⟩
  by_cases hm : m = 0
  · simp only [hm, ↓reduceIte, norm_zero]; positivity
  · simp only [hm, ↓reduceIte, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    exact (div_le_div₀ (by positivity) (hg_dec m) (sq_pos_of_pos hc₀)
      (pow_le_pow_left₀ hc₀.le (hlb m hm) 2)).trans_eq (by ring)

private lemma method2Potential_analyticOnNhd :
    AnalyticOnNhd ℝ (method2Potential M) Set.univ := by
  let c : (Fin 2 → ℤ) → ℂ := fun m ↦
    if m = 0 then 0
    else L.fourierCoeff (fun x ↦ (berryCurvatureXY M x : ℂ)) m / ((‖L.vec m‖ : ℂ) ^ 2)
  have hc_dec := method2Curvature_coeff_decay M
  have hpot_re : (fun y ↦ (fourierSeriesSum L c y).re) = method2Potential M := funext fun y ↦ by
    simp [fourierSeriesSum_def, c, method2Potential_eq_fourierSeries]
  rw [← hpot_re]
  exact fun x hx ↦
    (Complex.reCLM.analyticAt _).comp (analyticOnNhd_tsum_fourierSeries L hc_dec x hx)

/-- Explicit Fourier series formulas (`eq:bcint`, `main.tex:3018-3020`) for
`method2DivFreeConn M`. -/
theorem method2DivFreeConn_eq_fourierSeries (k : EuclideanSpace ℝ (Fin 2)) :
    method2DivFreeConn M k 0 =
        (∑' m : Fin 2 → ℤ,
          if m = 0 then (0 : ℂ)
          else Complex.I * (L.vec m 1 : ℂ) *
            (L.fourierCoeff (fun x ↦ (berryCurvatureXY M x : ℂ)) m / ((‖L.vec m‖ : ℂ) ^ 2)) *
            Complex.exp (Complex.I * ⟪L.vec m, k⟫)).re ∧
      method2DivFreeConn M k 1 =
        -(∑' m : Fin 2 → ℤ,
          if m = 0 then (0 : ℂ)
          else Complex.I * (L.vec m 0 : ℂ) *
            (L.fourierCoeff (fun x ↦ (berryCurvatureXY M x : ℂ)) m / ((‖L.vec m‖ : ℂ) ^ 2)) *
            Complex.exp (Complex.I * ⟪L.vec m, k⟫)).re := by
  let c : (Fin 2 → ℤ) → ℂ := fun m ↦
    if m = 0 then 0
    else L.fourierCoeff (fun x ↦ (berryCurvatureXY M x : ℂ)) m / ((‖L.vec m‖ : ℂ) ^ 2)
  have hc_dec := method2Curvature_coeff_decay M
  have hc_sym : ∀ m, c (-m) = star (c m) := fun m ↦ by
    by_cases hm : m = 0
    · simp [c, hm]
    · have hnm : -m ≠ 0 := neg_ne_zero.mpr hm
      simp only [c, hm, hnm, ↓reduceIte, L.vec_neg, norm_neg,
        fourierCoeff_ofReal_neg L (berryCurvatureXY M) m, star_div₀, RCLike.star_def, map_pow,
        Complex.conj_ofReal]
  have hpot_fn : (fun x ↦ (method2Potential M x : ℂ)) = fourierSeriesSum L c := funext fun x ↦ by
    apply Complex.ext
    · simp [method2Potential_eq_fourierSeries, fourierSeriesSum_def, c]
    · simp [fourierSeriesSum_im_eq_zero_of_neg_eq_star L hc_sym x]
  have hpot_diff : Differentiable ℝ (method2Potential M) := fun x ↦
    ((method2Potential_analyticOnNhd M) x (Set.mem_univ _)).differentiableAt
  have hofReal_fd : ∀ v, (fderiv ℝ (method2Potential M) k v : ℂ) =
      fderiv ℝ (fourierSeriesSum L c) k v := fun v ↦ by
    rw [← hpot_fn]
    exact (congrArg (fun T ↦ T v)
      (Complex.ofRealCLM.hasFDerivAt.comp k (hpot_diff k).hasFDerivAt).fderiv).symm
  constructor
  · have hdy := congrArg Complex.re (hofReal_fd (EuclideanSpace.single 1 1))
    rw [Complex.ofReal_re, ← kDerivY_def, ← kDerivY_def,
      kDerivY_fourierSeriesSum L hc_dec k] at hdy
    rw [method2DivFreeConn_apply_zero, hdy]
    congr 1; congr 1; ext m; dsimp only [c]; split_ifs <;> simp
  · have hdx := congrArg Complex.re (hofReal_fd (EuclideanSpace.single 0 1))
    rw [Complex.ofReal_re, ← kDerivX_def, ← kDerivX_def,
      kDerivX_fourierSeriesSum L hc_dec k] at hdx
    rw [method2DivFreeConn_apply_one, hdx]
    congr 2; congr 1; ext m; dsimp only [c]; split_ifs <;> simp

/-- Solvability of the Stage 2 periodic Poisson equation $\Delta F = -\Omega_{xy}$ (`eq:divless3`)
is equivalent to vanishing of the first Chern integral `firstChernNumberReal M = 0`. -/
theorem method2Potential_solvable_iff :
    (∃ F : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ 2 F ∧ L.IsReciprocalPeriodic F ∧
      ∀ k, laplacian2D F k = -berryCurvatureXY M k) ↔
      firstChernNumberReal M = 0 := by
  have hsol := torusPoisson_solvable_iff_integral_eq_zero L
    (berryCurvatureXY_analyticOnNhd M).neg (berryCurvatureXY_periodic M).neg
  have hint_neg : (∫ k in L.recCell, (-berryCurvatureXY M) k) =
      -∫ k in L.recCell, berryCurvatureXY M k := by
    simp only [Pi.neg_apply, MeasureTheory.integral_neg]
  have hc1 : firstChernNumberReal M = 0 ↔ ∫ k in L.recCell, berryCurvatureXY M k = 0 := by
    rw [firstChernNumberReal_def]
    have hpi : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
    exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hpi, fun h ↦ by simp [h]⟩
  simp only [Pi.neg_apply] at hsol hint_neg
  rw [hsol, hint_neg, neg_eq_zero, hc1]

/-- Stage 2 properties of `method2Potential M` when `firstChernNumberReal M = 0`:
real-analyticity, $\Lambda^*$-periodicity, zero mean, Poisson equation
$\Delta F = -\Omega_{xy}$, and uniqueness up to additive constants (`eq:divless3`,
`main.tex:3007`). -/
theorem method2Potential_spec (hc1 : firstChernNumberReal M = 0) :
    AnalyticOnNhd ℝ (method2Potential M) Set.univ ∧
      L.IsReciprocalPeriodic (method2Potential M) ∧
      (∫ k in L.recCell, method2Potential M k = 0) ∧
      (∀ k, laplacian2D (method2Potential M) k = -berryCurvatureXY M k) ∧
      (∀ F : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 2 F → L.IsReciprocalPeriodic F →
        (∀ k, laplacian2D F k = -berryCurvatureXY M k) →
        ∃ c : ℝ, ∀ k, F k = method2Potential M k + c) := by
  have hint : ∫ k in L.recCell, (-berryCurvatureXY M) k = 0 := by
    have h0 : ∫ k in L.recCell, berryCurvatureXY M k = 0 := by
      rw [firstChernNumberReal_def] at hc1
      exact (mul_eq_zero.mp hc1).resolve_left (by positivity)
    simp [MeasureTheory.integral_neg, h0]
  simpa [method2Potential] using
    torusPoissonPotential_spec L (berryCurvatureXY_analyticOnNhd M).neg
      (berryCurvatureXY_periodic M).neg hint

/-- Stage 2 properties of the divergence-free connection `method2DivFreeConn M` when
`firstChernNumberReal M = 0`: real-analyticity, $\Lambda^*$-periodicity, divergence-free
condition `div2D A = 0`, and curl compatibility `curl2D A = berryCurvatureXY M` (`eq:bcint`). -/
theorem method2DivFreeConn_spec (hc1 : firstChernNumberReal M = 0) :
    AnalyticOnNhd ℝ (method2DivFreeConn M) Set.univ ∧
      L.IsReciprocalPeriodic (method2DivFreeConn M) ∧
      (∀ k, div2D (method2DivFreeConn M) k = 0) ∧
      (∀ k, curl2D (method2DivFreeConn M) k = berryCurvatureXY M k) := by
  obtain ⟨hF_an, hF_per, _, hF_lap, _⟩ := method2Potential_spec M hc1
  have hF_cd : ContDiff ℝ 2 (method2Potential M) := hF_an.contDiff (n := 2)
  have hF_df : Differentiable ℝ (fderiv ℝ (method2Potential M)) :=
    ((contDiff_succ_iff_fderiv.1 hF_cd).2.2).differentiable one_ne_zero
  have hA_an : AnalyticOnNhd ℝ (method2DivFreeConn M) Set.univ := fun k hk ↦ by
    have heq : method2DivFreeConn M = fun x ↦
        kDerivY (method2Potential M) x •
          (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) +
        (-kDerivX (method2Potential M) x) •
          (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) := by
      ext x i; fin_cases i <;> simp [method2DivFreeConn_def]
    rw [heq]
    exact (((analyticOnNhd_kDerivY hF_an k hk).smul analyticAt_const).add
      (((analyticOnNhd_kDerivX hF_an k hk).neg).smul analyticAt_const))
  refine ⟨hA_an, by simpa [method2DivFreeConn] using hF_per.perpGrad2D, fun k ↦ ?_, fun k ↦ ?_⟩
  · simpa [method2DivFreeConn] using div2D_perpGrad2D_eq_zero hF_cd k
  · have hc0 : (fun x ↦ method2DivFreeConn M x 0) = kDerivY (method2Potential M) :=
      funext fun x ↦ method2DivFreeConn_apply_zero M x
    have hc1' : (fun x ↦ method2DivFreeConn M x 1) = fun x ↦ -kDerivX (method2Potential M) x :=
      funext fun x ↦ method2DivFreeConn_apply_one M x
    have hx_neg : kDerivX (fun x ↦ -kDerivX (method2Potential M) x) k =
        -kDerivX (kDerivX (method2Potential M)) k := by
      have hfd : DifferentiableAt ℝ (kDerivX (method2Potential M)) k := by
        change DifferentiableAt ℝ (fun x ↦ fderiv ℝ (method2Potential M) x
          (EuclideanSpace.single 0 1)) k
        exact (hF_df k).clm_apply (differentiableAt_const _)
      have hneg : fderiv ℝ (fun x ↦ -kDerivX (method2Potential M) x) k =
          -fderiv ℝ (kDerivX (method2Potential M)) k := hfd.hasFDerivAt.neg.fderiv
      rw [kDerivX_def, hneg, neg_apply, ← kDerivX_def]
    rw [curl2D_def, hc0, hc1', hx_neg]
    have hlap := hF_lap k
    rw [laplacian2D_def] at hlap
    linarith

/-- Canonical base corner `k⁰ = L.kEquiv ![-1/2, -1/2]` of the fundamental Brillouin zone
(`eq:initf`, `eq:initfreal`). -/
def method2BasePoint (L : Lattice2D) : EuclideanSpace ℝ (Fin 2) :=
  L.kEquiv ![-1 / 2, -1 / 2]

theorem method2BasePoint_def (L : Lattice2D) :
    method2BasePoint L = L.kEquiv ![-1 / 2, -1 / 2] := by
  rw [method2BasePoint]

private lemma method2_raw_exists (k₀ : EuclideanSpace ℝ (Fin 2)) {u₀ : n → ℂ}
    (hc1 : firstChernNumberReal M = 0) (hu₀ : M.H k₀ *ᵥ u₀ = (M.E k₀ : ℂ) • u₀) :
    ∃ u : EuclideanSpace ℝ (Fin 2) → n → ℂ,
      AnalyticOnNhd ℝ u Set.univ ∧ u k₀ = u₀ ∧
      HasBerryTransport M (method2DivFreeConn M) u Set.univ ∧
      (∀ k, M.H k *ᵥ u k = (M.E k : ℂ) • u k ∧ star (u k) ⬝ᵥ u k = star u₀ ⬝ᵥ u₀) ∧
      ∀ w : EuclideanSpace ℝ (Fin 2) → n → ℂ,
        (∀ k, DifferentiableAt ℝ w k) →
        HasBerryTransport M (method2DivFreeConn M) w Set.univ → w k₀ = u₀ →
        ∀ k, w k = u k := by
  obtain ⟨hA_an, _, _, hA_curl⟩ := method2DivFreeConn_spec M hc1
  obtain ⟨u, hu_an, huk₀, hu_bt, hu_pres, hu_uniq⟩ :=
    hasBerryTransport_exists_unique_analytic M isOpen_univ
      (convex_univ.isSimplyConnected Set.univ_nonempty) (Set.mem_univ k₀) hA_an
      (fun k _ ↦ hA_curl k) hu₀
  exact ⟨u, hu_an, huk₀, hu_bt, fun k ↦ hu_pres k (Set.mem_univ k),
    fun w hw_diff hw_bt hwk₀ k ↦
      hu_uniq w (fun x _ ↦ hw_diff x) hw_bt hwk₀ (Set.mem_univ k)⟩

/-- Stage 2 global analytic solution to the Pfaffian Berry transport system
`HasBerryTransport M (method2DivFreeConn M)` with initial condition `u k₀ = u₀` at an arbitrary
basepoint `k₀` (`eq:pfafstage2`, `main.tex:3025-3033`). -/
def method2RawAssignmentAt (k₀ : EuclideanSpace ℝ (Fin 2)) (u₀ : n → ℂ) :
    EuclideanSpace ℝ (Fin 2) → n → ℂ := by
  classical
  exact if h : firstChernNumberReal M = 0 ∧ M.H k₀ *ᵥ u₀ = (M.E k₀ : ℂ) • u₀ then
    (method2_raw_exists M k₀ h.1 h.2).choose
  else 0

theorem method2RawAssignmentAt_spec (k₀ : EuclideanSpace ℝ (Fin 2)) {u₀ : n → ℂ}
    (hc1 : firstChernNumberReal M = 0) (hu₀ : M.H k₀ *ᵥ u₀ = (M.E k₀ : ℂ) • u₀) :
    let u := method2RawAssignmentAt M k₀ u₀
    AnalyticOnNhd ℝ u Set.univ ∧ u k₀ = u₀ ∧
      HasBerryTransport M (method2DivFreeConn M) u Set.univ ∧
      (∀ k, M.H k *ᵥ u k = (M.E k : ℂ) • u k ∧ star (u k) ⬝ᵥ u k = star u₀ ⬝ᵥ u₀) ∧
      ∀ w : EuclideanSpace ℝ (Fin 2) → n → ℂ,
        (∀ k, DifferentiableAt ℝ w k) →
        HasBerryTransport M (method2DivFreeConn M) w Set.univ → w k₀ = u₀ →
        ∀ k, w k = u k := by
  classical
  dsimp only
  rw [method2RawAssignmentAt]
  split_ifs with h
  · exact (method2_raw_exists M k₀ hc1 hu₀).choose_spec
  · exact absurd ⟨hc1, hu₀⟩ h

/-- Canonical Stage 2 global analytic solution `method2RawAssignment M u₀` anchored at
`method2BasePoint L = L.kEquiv ![-1/2, -1/2]` (`eq:pfafstage2`, `eq:initstage3`). -/
def method2RawAssignment (u₀ : n → ℂ) : EuclideanSpace ℝ (Fin 2) → n → ℂ :=
  method2RawAssignmentAt M (method2BasePoint L) u₀

theorem method2RawAssignment_def (u₀ : n → ℂ) :
    method2RawAssignment M u₀ = method2RawAssignmentAt M (method2BasePoint L) u₀ := by
  rw [method2RawAssignment]

theorem method2RawAssignment_spec {u₀ : n → ℂ} (hc1 : firstChernNumberReal M = 0)
    (hu₀ : M.H (method2BasePoint L) *ᵥ u₀ = (M.E (method2BasePoint L) : ℂ) • u₀) :
    let u := method2RawAssignment M u₀
    AnalyticOnNhd ℝ u Set.univ ∧ u (method2BasePoint L) = u₀ ∧
      HasBerryTransport M (method2DivFreeConn M) u Set.univ ∧
      HasBerryTransportKappa M (fun k ↦ ⟪L.b₁, method2DivFreeConn M k⟫)
        (fun k ↦ ⟪L.b₂, method2DivFreeConn M k⟫) u Set.univ ∧
      (∀ k, M.H k *ᵥ u k = (M.E k : ℂ) • u k ∧ star (u k) ⬝ᵥ u k = star u₀ ⬝ᵥ u₀) ∧
      ∀ w : EuclideanSpace ℝ (Fin 2) → n → ℂ,
        (∀ k, DifferentiableAt ℝ w k) →
        HasBerryTransport M (method2DivFreeConn M) w Set.univ →
        w (method2BasePoint L) = u₀ → ∀ k, w k = u k := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := method2RawAssignmentAt_spec M (method2BasePoint L) hc1 hu₀
  exact ⟨h1, h2, h3, (hasBerryTransport_iff_kappa M (method2DivFreeConn M)
    (method2RawAssignment M u₀) Set.univ).mp h3, h4, h5⟩

end Stage2

/-! ### 3. Stage 3: Holonomy Invariance, Harmonic Shifts, and Optimal Assignment
(`fig:path`, `eq:h1diff`–`eq:conf`) -/

section Stage3

variable {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)

/-- Global shift rigidity (`eqOn_smul_of_hasBerryTransport`) for any differentiable solution `u`
to `HasBerryTransport M A u Set.univ` with a $\Lambda^*$-periodic connection `A`: shifting by
`L.b₁` or `L.b₂` multiplies `u` by a global unit scalar constant `c₁` or `c₂` independent of `k`.
-/
theorem hasBerryTransport_shift_phase_const
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hA_cont : Continuous A)
    (hA_per : L.IsReciprocalPeriodic A) {u : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    (hu_diff : ∀ k, DifferentiableAt ℝ u k) (hu_bt : HasBerryTransport M A u Set.univ)
    (hu_eig : ∀ k, M.H k *ᵥ u k = (M.E k : ℂ) • u k)
    (hu_norm : ∀ k, star (u k) ⬝ᵥ u k = 1) :
    ∃ c₁ c₂ : ℂ, star c₁ * c₁ = 1 ∧ star c₂ * c₂ = 1 ∧
      (∀ k, u (k + L.b₁) = c₁ • u k) ∧ (∀ k, u (k + L.b₂) = c₂ • u k) := by
  have shift_bt : ∀ b : EuclideanSpace ℝ (Fin 2),
      (∀ k, A (k + b) = A k) →
      (∀ k, kDerivX M.projector (k + b) = kDerivX M.projector k) →
      (∀ k, kDerivY M.projector (k + b) = kDerivY M.projector k) →
      HasBerryTransport M A (fun k ↦ u (k + b)) Set.univ := by
    intro b hAb hbX hbY
    rw [hasBerryTransport_iff]
    intro k hk
    have hfd : fderiv ℝ (fun x ↦ u (x + b)) k = fderiv ℝ u (k + b) :=
      fderiv_comp_add_right b (x := k)
    obtain ⟨hd, hx, hy⟩ := (hasBerryTransport_iff M A u Set.univ).mp hu_bt (k + b) (Set.mem_univ _)
    refine ⟨hd.comp k ((differentiableAt_id : DifferentiableAt ℝ id k).add
      (differentiableAt_const b)), ?_, ?_⟩
    · rw [kDerivX_def, hfd, ← kDerivX_def, hx, hbX, hAb]
    · rw [kDerivY_def, hfd, ← kDerivY_def, hy, hbY, hAb]
  have shift_const : ∀ b : EuclideanSpace ℝ (Fin 2),
      (∀ k, A (k + b) = A k) → (∀ k, M.H (k + b) = M.H k) → (∀ k, M.E (k + b) = M.E k) →
      (∀ k, kDerivX M.projector (k + b) = kDerivX M.projector k) →
      (∀ k, kDerivY M.projector (k + b) = kDerivY M.projector k) →
      ∃ c : ℂ, star c * c = 1 ∧ ∀ k, u (k + b) = c • u k := by
    intro b hAb hHb hEb hbX hbY
    have hbt_b := shift_bt b hAb hbX hbY
    have hdiff_b : ∀ k, DifferentiableAt ℝ (fun x ↦ u (x + b)) k := fun k ↦
      (hu_diff (k + b)).comp k ((differentiableAt_id : DifferentiableAt ℝ id k).add
        (differentiableAt_const b))
    have heig_b : M.H 0 *ᵥ u (0 + b) = (M.E 0 : ℂ) • u (0 + b) := by
      rw [← hHb 0, ← hEb 0]; exact hu_eig (0 + b)
    have hne0 : u 0 ≠ 0 := fun h0 ↦ by
      have : (1 : ℂ) = 0 := by simpa [h0] using (hu_norm 0).symm
      norm_num at this
    obtain ⟨c, hc⟩ := (M.E_simple 0).2 (u 0) (u (0 + b)) (hu_eig 0) heig_b hne0
    have heq := eqOn_smul_of_hasBerryTransport M isOpen_univ convex_univ.isPreconnected
      (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2))) hA_cont.continuousOn (fun k _ ↦ hdiff_b k)
      (fun k _ ↦ hu_diff k) hbt_b hu_bt c hc
    exact ⟨c, complex_star_dotProduct_self_eq_one_iff_norm (hu_norm 0) (hu_norm (0 + b)) hc,
      fun k ↦ heq (Set.mem_univ k)⟩
  obtain ⟨c₁, hc₁_norm, hc₁⟩ := shift_const L.b₁ hA_per.add_b₁ M.H_periodic.add_b₁
    M.E_periodic.add_b₁ M.projector_periodic.kDerivX.add_b₁ M.projector_periodic.kDerivY.add_b₁
  obtain ⟨c₂, hc₂_norm, hc₂⟩ := shift_const L.b₂ hA_per.add_b₂ M.H_periodic.add_b₂
    M.E_periodic.add_b₂ M.projector_periodic.kDerivX.add_b₂ M.projector_periodic.kDerivY.add_b₂
  exact ⟨c₁, c₂, hc₁_norm, hc₂_norm, hc₁, hc₂⟩

/-- Direct boundary differentiation (`fig:path`, `square3`, `square2`): for any differentiable
solution `u` to `HasBerryTransport M A u Set.univ` with $\Lambda^*$-periodic `A`, the overlap
functions $\mathbf{u}^*(\mathbf{k}(-1/2, \kappa_2)) \mathbf{u}(\mathbf{k}(1/2, \kappa_2))$
and $\mathbf{u}^*(\mathbf{k}(\kappa_1, -1/2)) \mathbf{u}(\mathbf{k}(\kappa_1, 1/2))$ have zero
derivative everywhere and are hence constant along the opposite edges (`\kappa_2`-independence of
`h₁` and `\kappa_1`-independence of `h₂`). -/
theorem hasBerryTransport_boundary_overlap_deriv_eq_zero
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hA_per : L.IsReciprocalPeriodic A)
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_diff : ∀ k, DifferentiableAt ℝ u k)
    (hu_bt : HasBerryTransport M A u Set.univ) (hu_eig : ∀ k, M.H k *ᵥ u k = (M.E k : ℂ) • u k)
    (hu_norm : ∀ k, star (u k) ⬝ᵥ u k = 1) :
    (∀ κ₂ : ℝ,
      HasDerivAt (fun s ↦ star (u (L.kEquiv ![-1 / 2, s])) ⬝ᵥ u (L.kEquiv ![1 / 2, s])) 0 κ₂) ∧
    (∀ κ₂ : ℝ,
      deriv (fun s ↦ star (u (L.kEquiv ![-1 / 2, s])) ⬝ᵥ u (L.kEquiv ![1 / 2, s])) κ₂ = 0) ∧
    (∀ κ₁ : ℝ,
      HasDerivAt (fun s ↦ star (u (L.kEquiv ![s, -1 / 2])) ⬝ᵥ u (L.kEquiv ![s, 1 / 2])) 0 κ₁) ∧
    (∀ κ₁ : ℝ,
      deriv (fun s ↦ star (u (L.kEquiv ![s, -1 / 2])) ⬝ᵥ u (L.kEquiv ![s, 1 / 2])) κ₁ = 0) ∧
    (∀ κ₂ : ℝ, star (u (L.kEquiv ![-1 / 2, κ₂])) ⬝ᵥ u (L.kEquiv ![1 / 2, κ₂]) =
      star (u (L.kEquiv ![-1 / 2, -1 / 2])) ⬝ᵥ u (L.kEquiv ![1 / 2, -1 / 2])) ∧
    (∀ κ₁ : ℝ, star (u (L.kEquiv ![κ₁, -1 / 2])) ⬝ᵥ u (L.kEquiv ![κ₁, 1 / 2]) =
      star (u (L.kEquiv ![-1 / 2, -1 / 2])) ⬝ᵥ u (L.kEquiv ![-1 / 2, 1 / 2])) := by
  have hbt_k := (hasBerryTransportKappa_iff M (fun k ↦ ⟪L.b₁, A k⟫) (fun k ↦ ⟪L.b₂, A k⟫) u
    Set.univ).mp ((hasBerryTransport_iff_kappa M A u Set.univ).mp hu_bt)
  have hdot_hd : ∀ {f g : ℝ → n → ℂ} {f' g' : n → ℂ} {t : ℝ},
      HasDerivAt f f' t → HasDerivAt g g' t →
      HasDerivAt (fun s ↦ star (f s) ⬝ᵥ g s) (star f' ⬝ᵥ g t + star (f t) ⬝ᵥ g') t := by
    intro f g f' g' t hf hg
    have hproj : ∀ {h : ℝ → n → ℂ} {h' : n → ℂ}, HasDerivAt h h' t →
        ∀ i, HasDerivAt (fun s ↦ h s i) (h' i) t := fun hh i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).hasFDerivAt.comp_hasDerivAt
        t hh
    have hterm : ∀ i ∈ (Finset.univ : Finset n),
        HasDerivAt (fun s ↦ star (f s i) * g s i)
          (star (f' i) * g t i + star (f t i) * g' i) t := fun i _ ↦
      (hproj hf.star i).mul (hproj hg i)
    simpa [dotProduct, Finset.sum_add_distrib] using HasDerivAt.fun_sum hterm
  have h1 : ∀ κ₂ : ℝ, HasDerivAt
      (fun s ↦ star (u (L.kEquiv ![-1 / 2, s])) ⬝ᵥ u (L.kEquiv ![1 / 2, s])) 0 κ₂ := by
    intro κ₂
    let kL := L.kEquiv ![-1 / 2, κ₂]
    let kR := L.kEquiv ![1 / 2, κ₂]
    have hkR_eq : kR = kL + L.b₁ := by
      dsimp only [kL, kR]; rw [kEquiv_add_b₁]; norm_num
    have hdL := hasDerivAt_comp_kEquiv_snd L (hu_diff kL)
    have hdR := hasDerivAt_comp_kEquiv_snd L (hu_diff kR)
    have hbtL := (hbt_k kL (Set.mem_univ _)).2.2
    have hbtR := (hbt_k kR (Set.mem_univ _)).2.2
    have hP_per : kappaDeriv2 L M.projector kR = kappaDeriv2 L M.projector kL := by
      rw [hkR_eq]; exact (M.projector_periodic.fderiv_apply L.b₂).add_b₁ kL
    have hA_per' : A kR = A kL := by rw [hkR_eq]; exact hA_per.add_b₁ kL
    have heigR : M.H kL *ᵥ u kR = (M.E kL : ℂ) • u kR := by
      rw [← M.H_periodic.add_b₁ kL, ← M.E_periodic.add_b₁ kL, ← hkR_eq]; exact hu_eig kR
    have hneL : u kL ≠ 0 := fun h0 ↦ by
      have : (1 : ℂ) = 0 := by simpa [h0] using (hu_norm kL).symm
      norm_num at this
    obtain ⟨α, hα⟩ := (M.E_simple kL).2 (u kL) (u kR) (hu_eig kL) heigR hneL
    have hprojL : M.projector kL *ᵥ u kL = u kL :=
      (M.mulVec_eq_smul_iff_projector_mulVec_eq kL (u kL)).mp (hu_eig kL)
    have hD0 : star (u kL) ⬝ᵥ (kappaDeriv2 L M.projector kL *ᵥ u kL) = 0 :=
      dotProduct_star_kappaDeriv2_projector_eq_zero M kL hprojL
    have hD0' : star (kappaDeriv2 L M.projector kL *ᵥ u kL) ⬝ᵥ u kL = 0 := by
      have hs := congrArg star hD0
      simpa [dotProduct, mul_comm] using hs
    have hdot := hdot_hd hdL hdR
    rw [hbtL, hbtR, hP_per, hA_per'] at hdot
    refine hdot.congr_deriv ?_
    dsimp only [kL, kR] at *
    rw [hα]
    simp only [star_sub, sub_dotProduct, dotProduct_sub, Matrix.mulVec_smul, star_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hD0, hD0',
      star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  have h2 : ∀ κ₁ : ℝ, HasDerivAt
      (fun s ↦ star (u (L.kEquiv ![s, -1 / 2])) ⬝ᵥ u (L.kEquiv ![s, 1 / 2])) 0 κ₁ := by
    intro κ₁
    let kB := L.kEquiv ![κ₁, -1 / 2]
    let kT := L.kEquiv ![κ₁, 1 / 2]
    have hkT_eq : kT = kB + L.b₂ := by
      dsimp only [kB, kT]; rw [kEquiv_add_b₂]; norm_num
    have hdB := hasDerivAt_comp_kEquiv_fst L (hu_diff kB)
    have hdT := hasDerivAt_comp_kEquiv_fst L (hu_diff kT)
    have hbtB := (hbt_k kB (Set.mem_univ _)).2.1
    have hbtT := (hbt_k kT (Set.mem_univ _)).2.1
    have hP_per : kappaDeriv1 L M.projector kT = kappaDeriv1 L M.projector kB := by
      rw [hkT_eq]; exact (M.projector_periodic.fderiv_apply L.b₁).add_b₂ kB
    have hA_per' : A kT = A kB := by rw [hkT_eq]; exact hA_per.add_b₂ kB
    have heigT : M.H kB *ᵥ u kT = (M.E kB : ℂ) • u kT := by
      rw [← M.H_periodic.add_b₂ kB, ← M.E_periodic.add_b₂ kB, ← hkT_eq]; exact hu_eig kT
    have hneB : u kB ≠ 0 := fun h0 ↦ by
      have : (1 : ℂ) = 0 := by simpa [h0] using (hu_norm kB).symm
      norm_num at this
    obtain ⟨α, hα⟩ := (M.E_simple kB).2 (u kB) (u kT) (hu_eig kB) heigT hneB
    have hprojB : M.projector kB *ᵥ u kB = u kB :=
      (M.mulVec_eq_smul_iff_projector_mulVec_eq kB (u kB)).mp (hu_eig kB)
    have hD0 : star (u kB) ⬝ᵥ (kappaDeriv1 L M.projector kB *ᵥ u kB) = 0 :=
      dotProduct_star_kappaDeriv1_projector_eq_zero M kB hprojB
    have hD0' : star (kappaDeriv1 L M.projector kB *ᵥ u kB) ⬝ᵥ u kB = 0 := by
      have hs := congrArg star hD0
      simpa [dotProduct, mul_comm] using hs
    have hdot := hdot_hd hdB hdT
    rw [hbtB, hbtT, hP_per, hA_per'] at hdot
    refine hdot.congr_deriv ?_
    dsimp only [kB, kT] at *
    rw [hα]
    simp only [star_sub, sub_dotProduct, dotProduct_sub, Matrix.mulVec_smul, star_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hD0, hD0',
      star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hd1 : ∀ κ₂, deriv
      (fun s ↦ star (u (L.kEquiv ![-1 / 2, s])) ⬝ᵥ u (L.kEquiv ![1 / 2, s])) κ₂ = 0 :=
    fun κ₂ ↦ (h1 κ₂).deriv
  have hd2 : ∀ κ₁, deriv
      (fun s ↦ star (u (L.kEquiv ![s, -1 / 2])) ⬝ᵥ u (L.kEquiv ![s, 1 / 2])) κ₁ = 0 :=
    fun κ₁ ↦ (h2 κ₁).deriv
  refine ⟨h1, hd1, h2, hd2, fun κ₂ ↦ ?_, fun κ₁ ↦ ?_⟩
  · exact is_const_of_deriv_eq_zero (fun s ↦ (h1 s).differentiableAt) hd1 κ₂ (-1 / 2)
  · exact is_const_of_deriv_eq_zero (fun s ↦ (h2 s).differentiableAt) hd2 κ₁ (-1 / 2)

/-- First Stage 3 harmonic phase `h₁` along the `b₁` direction (`eq:h1stage3`):
$h_1 = \mathrm{Im}\,\log(\tilde{\mathbf{u}}^*(\mathbf{k}(-1/2, -1/2))
\tilde{\mathbf{u}}(\mathbf{k}(1/2, -1/2)))$. -/
def method2Phase1 (u₀ : n → ℂ) : ℝ :=
  (Complex.log
    (star (method2RawAssignment M u₀ (L.kEquiv ![-1 / 2, -1 / 2])) ⬝ᵥ
      method2RawAssignment M u₀ (L.kEquiv ![1 / 2, -1 / 2]))).im

theorem method2Phase1_def (u₀ : n → ℂ) :
    method2Phase1 M u₀ =
      (Complex.log
        (star (method2RawAssignment M u₀ (L.kEquiv ![-1 / 2, -1 / 2])) ⬝ᵥ
          method2RawAssignment M u₀ (L.kEquiv ![1 / 2, -1 / 2]))).im := by
  rw [method2Phase1]

theorem method2Phase1_eq_neg_I_log_re (u₀ : n → ℂ) :
    method2Phase1 M u₀ =
      (-Complex.I * Complex.log
        (star (method2RawAssignment M u₀ (L.kEquiv ![-1 / 2, -1 / 2])) ⬝ᵥ
          method2RawAssignment M u₀ (L.kEquiv ![1 / 2, -1 / 2]))).re := by
  rw [method2Phase1_def, neg_I_mul_log_re]

/-- Second Stage 3 harmonic phase `h₂` along the `b₂` direction (`eq:h2stage3`):
$h_2 = \mathrm{Im}\,\log(\tilde{\mathbf{u}}^*(\mathbf{k}(-1/2, -1/2))
\tilde{\mathbf{u}}(\mathbf{k}(-1/2, 1/2)))$. -/
def method2Phase2 (u₀ : n → ℂ) : ℝ :=
  (Complex.log
    (star (method2RawAssignment M u₀ (L.kEquiv ![-1 / 2, -1 / 2])) ⬝ᵥ
      method2RawAssignment M u₀ (L.kEquiv ![-1 / 2, 1 / 2]))).im

theorem method2Phase2_def (u₀ : n → ℂ) :
    method2Phase2 M u₀ =
      (Complex.log
        (star (method2RawAssignment M u₀ (L.kEquiv ![-1 / 2, -1 / 2])) ⬝ᵥ
          method2RawAssignment M u₀ (L.kEquiv ![-1 / 2, 1 / 2]))).im := by
  rw [method2Phase2]

theorem method2Phase2_eq_neg_I_log_re (u₀ : n → ℂ) :
    method2Phase2 M u₀ =
      (-Complex.I * Complex.log
        (star (method2RawAssignment M u₀ (L.kEquiv ![-1 / 2, -1 / 2])) ⬝ᵥ
          method2RawAssignment M u₀ (L.kEquiv ![-1 / 2, 1 / 2]))).re := by
  rw [method2Phase2_def, neg_I_mul_log_re]

/-- Holonomy characterization of `method2Phase1 M u₀` and `method2Phase2 M u₀` (`eq:h1diff`–
`eq:h2stage3`): global shift laws `u (k + L.b₁) = exp (i h₁) • u k` and
`u (k + L.b₂) = exp (i h₂) • u k`, boundary monodromy relations (correcting the reversed sign in
`eq:h1diff`/`eq:h2diff`), and independence of `κ₂` for `h₁` and `κ₁` for `h₂`. -/
theorem method2RawAssignment_holonomy_spec {u₀ : n → ℂ} (hc1 : firstChernNumberReal M = 0)
    (hu₀_eig : M.H (method2BasePoint L) *ᵥ u₀ = (M.E (method2BasePoint L) : ℂ) • u₀)
    (hu₀_norm : star u₀ ⬝ᵥ u₀ = 1) :
    let u := method2RawAssignment M u₀
    let h₁ := method2Phase1 M u₀
    let h₂ := method2Phase2 M u₀
    (∀ k, u (k + L.b₁) = Complex.exp (Complex.I * (h₁ : ℂ)) • u k) ∧
      (∀ k, u (k + L.b₂) = Complex.exp (Complex.I * (h₂ : ℂ)) • u k) ∧
      (∀ κ₂, u (L.kEquiv ![1 / 2, κ₂]) =
        Complex.exp (Complex.I * (h₁ : ℂ)) • u (L.kEquiv ![-1 / 2, κ₂])) ∧
      (∀ κ₁, u (L.kEquiv ![κ₁, 1 / 2]) =
        Complex.exp (Complex.I * (h₂ : ℂ)) • u (L.kEquiv ![κ₁, -1 / 2])) ∧
      (∀ κ₂, (Complex.log
        (star (u (L.kEquiv ![-1 / 2, κ₂])) ⬝ᵥ u (L.kEquiv ![1 / 2, κ₂]))).im = h₁) ∧
      (∀ κ₁, (Complex.log
        (star (u (L.kEquiv ![κ₁, -1 / 2])) ⬝ᵥ u (L.kEquiv ![κ₁, 1 / 2]))).im = h₂) := by
  intro u h₁ h₂
  obtain ⟨hA_an, hA_per, _, _⟩ := method2DivFreeConn_spec M hc1
  obtain ⟨hu_an, _, hu_bt, _, hu_pres, _⟩ := method2RawAssignment_spec M hc1 hu₀_eig
  have hu_diff : ∀ k, DifferentiableAt ℝ u k := fun k ↦
    (hu_an k (Set.mem_univ _)).differentiableAt
  have hu_eig : ∀ k, M.H k *ᵥ u k = (M.E k : ℂ) • u k := fun k ↦ (hu_pres k).1
  have hu_norm : ∀ k, star (u k) ⬝ᵥ u k = 1 := fun k ↦ (hu_pres k).2.trans hu₀_norm
  obtain ⟨c₁, c₂, hc₁_norm, hc₂_norm, hc₁, hc₂⟩ := hasBerryTransport_shift_phase_const M
    hA_an.continuous hA_per hu_diff hu_bt hu_eig hu_norm
  have hc₁_eq : star (u (L.kEquiv ![-1 / 2, -1 / 2])) ⬝ᵥ u (L.kEquiv ![1 / 2, -1 / 2]) = c₁ := by
    have hpt : L.kEquiv ![1 / 2, -1 / 2] = L.kEquiv ![-1 / 2, -1 / 2] + L.b₁ := by
      rw [kEquiv_add_b₁]; norm_num
    rw [hpt, hc₁, dotProduct_smul, hu_norm, smul_eq_mul, mul_one]
  have hc₂_eq : star (u (L.kEquiv ![-1 / 2, -1 / 2])) ⬝ᵥ u (L.kEquiv ![-1 / 2, 1 / 2]) = c₂ := by
    have hpt : L.kEquiv ![-1 / 2, 1 / 2] = L.kEquiv ![-1 / 2, -1 / 2] + L.b₂ := by
      rw [kEquiv_add_b₂]; norm_num
    rw [hpt, hc₂, dotProduct_smul, hu_norm, smul_eq_mul, mul_one]
  have hexp1 : Complex.exp (Complex.I * (h₁ : ℂ)) = c₁ := by
    dsimp only [h₁]; rw [method2Phase1_def, hc₁_eq]
    exact exp_I_mul_im_log_eq_of_star_mul_eq_one hc₁_norm
  have hexp2 : Complex.exp (Complex.I * (h₂ : ℂ)) = c₂ := by
    dsimp only [h₂]; rw [method2Phase2_def, hc₂_eq]
    exact exp_I_mul_im_log_eq_of_star_mul_eq_one hc₂_norm
  have hs1 : ∀ k, u (k + L.b₁) = Complex.exp (Complex.I * (h₁ : ℂ)) • u k := fun k ↦ by
    rw [hexp1]; exact hc₁ k
  have hs2 : ∀ k, u (k + L.b₂) = Complex.exp (Complex.I * (h₂ : ℂ)) • u k := fun k ↦ by
    rw [hexp2]; exact hc₂ k
  obtain ⟨_, _, _, _, hov1, hov2⟩ := hasBerryTransport_boundary_overlap_deriv_eq_zero M hA_per
    hu_diff hu_bt hu_eig hu_norm
  refine ⟨hs1, hs2, fun κ₂ ↦ ?_, fun κ₁ ↦ ?_, fun κ₂ ↦ ?_, fun κ₁ ↦ ?_⟩
  · have hpt : L.kEquiv ![1 / 2, κ₂] = L.kEquiv ![-1 / 2, κ₂] + L.b₁ := by
      rw [kEquiv_add_b₁]; norm_num
    rw [hpt, hs1]
  · have hpt : L.kEquiv ![κ₁, 1 / 2] = L.kEquiv ![κ₁, -1 / 2] + L.b₂ := by
      rw [kEquiv_add_b₂]; norm_num
    rw [hpt, hs2]
  · rw [hov1 κ₂]; rfl
  · rw [hov2 κ₁]; rfl

/-- Stage 3 constant harmonic component `h = (h₁ / (2π)) a₁ + (h₂ / (2π)) a₂` (dual to
`b₁, b₂`, correcting `main.tex:3042` so that `⟪L.b₁, h⟫ = h₁`, `⟪L.b₂, h⟫ = h₂` in `eq:tbck`). -/
def method2HarmonicVec (u₀ : n → ℂ) : EuclideanSpace ℝ (Fin 2) :=
  (method2Phase1 M u₀ / (2 * Real.pi)) • L.a₁ + (method2Phase2 M u₀ / (2 * Real.pi)) • L.a₂

theorem method2HarmonicVec_def (u₀ : n → ℂ) :
    method2HarmonicVec M u₀ =
      (method2Phase1 M u₀ / (2 * Real.pi)) • L.a₁ +
        (method2Phase2 M u₀ / (2 * Real.pi)) • L.a₂ := by rw [method2HarmonicVec]

@[simp]
theorem inner_b₁_method2HarmonicVec (u₀ : n → ℂ) :
    ⟪L.b₁, method2HarmonicVec M u₀⟫ = method2Phase1 M u₀ := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [method2HarmonicVec_def, inner_add_right, inner_smul_right, inner_smul_right,
    L.inner_b₁_a₁, L.inner_b₁_a₂, mul_zero, add_zero]
  field_simp

@[simp]
theorem inner_b₂_method2HarmonicVec (u₀ : n → ℂ) :
    ⟪L.b₂, method2HarmonicVec M u₀⟫ = method2Phase2 M u₀ := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [method2HarmonicVec_def, inner_add_right, inner_smul_right, inner_smul_right,
    L.inner_b₂_a₁, L.inner_b₂_a₂, mul_zero, zero_add]
  field_simp

private lemma harmonicPhase_eq_inner (u₀ : n → ℂ) (k : EuclideanSpace ℝ (Fin 2)) :
    method2Phase1 M u₀ * L.kEquiv.symm k 0 + method2Phase2 M u₀ * L.kEquiv.symm k 1 =
      ⟪method2HarmonicVec M u₀, k⟫ := by
  rw [method2HarmonicVec_def, L.kEquiv_symm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    inner_add_left, inner_smul_left, conj_trivial]
  ring

private lemma grad2D_harmonicPhase (u₀ : n → ℂ) (c₀ : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    grad2D (fun x ↦ method2Phase1 M u₀ * L.kEquiv.symm x 0 +
      method2Phase2 M u₀ * L.kEquiv.symm x 1 + c₀) k = method2HarmonicVec M u₀ := by
  have heq : (fun x ↦ method2Phase1 M u₀ * L.kEquiv.symm x 0 +
      method2Phase2 M u₀ * L.kEquiv.symm x 1 + c₀) =
      fun x ↦ (innerSL ℝ (method2HarmonicVec M u₀)) x + c₀ := funext fun x ↦ by
    rw [harmonicPhase_eq_inner, innerSL_apply_apply]
  have hf : fderiv ℝ (fun x ↦ (innerSL ℝ (method2HarmonicVec M u₀)) x + c₀) k =
      innerSL ℝ (method2HarmonicVec M u₀) :=
    (((innerSL ℝ (method2HarmonicVec M u₀)).hasFDerivAt).add_const c₀).fderiv
  rw [heq]
  ext i
  fin_cases i
  · change kDerivX _ k = _; rw [kDerivX_def, hf]; simp [PiLp.inner_apply]
  · change kDerivY _ k = _; rw [kDerivY_def, hf]; simp [PiLp.inner_apply]

/-- Unshifted Stage 3 gauge-transformed assignment (`eq:gth1`):
$\dbtilde{\mathbf{u}}_{\mathrm{raw}}(\mathbf{k}) = e^{-\mathrm{i}(h_1 \kappa_1 + h_2 \kappa_2)}
\tilde{\mathbf{u}}(\mathbf{k})$. -/
def method2UnshiftedOptimalAssignment (u₀ : n → ℂ) : EuclideanSpace ℝ (Fin 2) → n → ℂ :=
  gaugeTransform
    (fun k ↦ method2Phase1 M u₀ * L.kEquiv.symm k 0 + method2Phase2 M u₀ * L.kEquiv.symm k 1)
    (method2RawAssignment M u₀)

theorem method2UnshiftedOptimalAssignment_def (u₀ : n → ℂ) :
    method2UnshiftedOptimalAssignment M u₀ =
      gaugeTransform
        (fun k ↦ method2Phase1 M u₀ * L.kEquiv.symm k 0 + method2Phase2 M u₀ * L.kEquiv.symm k 1)
        (method2RawAssignment M u₀) := by rw [method2UnshiftedOptimalAssignment]

/-- Stage 3 optimal periodic Bloch frame (`eq:gth1` normalized by the corner initial condition
`eq:initf`, `main.tex:3148-3152`):
$\dbtilde{\mathbf{u}}(\mathbf{k}) = e^{-\mathrm{i}(h_1 (\kappa_1 + 1/2) + h_2 (\kappa_2 + 1/2))}
\tilde{\mathbf{u}}(\mathbf{k})$, satisfying $\dbtilde{\mathbf{u}}(\mathbf{k}(-1/2,-1/2)) =
\mathbf{u}_0$. -/
def method2OptimalAssignment (u₀ : n → ℂ) : EuclideanSpace ℝ (Fin 2) → n → ℂ :=
  gaugeTransform
    (fun k ↦ method2Phase1 M u₀ * (L.kEquiv.symm k 0 + 1 / 2) +
      method2Phase2 M u₀ * (L.kEquiv.symm k 1 + 1 / 2))
    (method2RawAssignment M u₀)

theorem method2OptimalAssignment_def (u₀ : n → ℂ) :
    method2OptimalAssignment M u₀ =
      gaugeTransform
        (fun k ↦ method2Phase1 M u₀ * (L.kEquiv.symm k 0 + 1 / 2) +
          method2Phase2 M u₀ * (L.kEquiv.symm k 1 + 1 / 2))
        (method2RawAssignment M u₀) := by rw [method2OptimalAssignment]

theorem method2OptimalAssignment_eq_smul_unshifted (u₀ : n → ℂ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    method2OptimalAssignment M u₀ k =
      Complex.exp (-Complex.I * (((method2Phase1 M u₀ + method2Phase2 M u₀) / 2 : ℝ) : ℂ)) •
        method2UnshiftedOptimalAssignment M u₀ k := by
  rw [method2OptimalAssignment_def, method2UnshiftedOptimalAssignment_def,
    gaugeTransform_def, gaugeTransform_def, smul_smul, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem method2OptimalAssignment_basePoint {u₀ : n → ℂ} (hc1 : firstChernNumberReal M = 0)
    (hu₀ : M.H (method2BasePoint L) *ᵥ u₀ = (M.E (method2BasePoint L) : ℂ) • u₀) :
    method2OptimalAssignment M u₀ (method2BasePoint L) = u₀ := by
  obtain ⟨_, hu_base, _, _, _, _⟩ := method2RawAssignment_spec M hc1 hu₀
  rw [method2OptimalAssignment_def, gaugeTransform_def, method2BasePoint_def,
    L.kEquiv.symm_apply_apply]
  have h0 : ((-1 / 2 : ℝ) + 1 / 2) = 0 := by ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, mul_zero, add_zero,
    Complex.ofReal_zero, Complex.exp_zero, one_smul]
  simpa [method2BasePoint_def] using hu_base

private lemma gaugeTransform_harmonic_props {u₀ : n → ℂ} (hc1 : firstChernNumberReal M = 0)
    (hu₀_eig : M.H (method2BasePoint L) *ᵥ u₀ = (M.E (method2BasePoint L) : ℂ) • u₀)
    (hu₀_norm : star u₀ ⬝ᵥ u₀ = 1) (c₀ : ℝ) :
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦
      method2Phase1 M u₀ * L.kEquiv.symm k 0 + method2Phase2 M u₀ * L.kEquiv.symm k 1 + c₀
    let v := gaugeTransform φ (method2RawAssignment M u₀)
    let A_opt : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun k ↦
      method2DivFreeConn M k + method2HarmonicVec M u₀
    IsPeriodicAnalyticBlochFrame M v ∧
      (∀ (m : ℕ) (κ₁ κ₂ : ℝ),
        iteratedFDeriv ℝ m v (L.kEquiv ![-1 / 2, κ₂]) =
          iteratedFDeriv ℝ m v (L.kEquiv ![1 / 2, κ₂]) ∧
        iteratedFDeriv ℝ m v (L.kEquiv ![κ₁, -1 / 2]) =
          iteratedFDeriv ℝ m v (L.kEquiv ![κ₁, 1 / 2])) ∧
      HasBerryTransport M A_opt v Set.univ ∧
      (∀ k, berryConnection v k = A_opt k) ∧
      (∀ k, div2D (berryConnection v) k = 0) ∧
      wannierCenter L v = method2HarmonicVec M u₀ ∧
      (∀ w : EuclideanSpace ℝ (Fin 2) → n → ℂ, IsPeriodicAnalyticBlochFrame M w →
        wannierVariance L v ≤ wannierVariance L w ∧
          (wannierVariance L v = wannierVariance L w ↔
            ∀ k, div2D (berryConnection w) k = 0)) ∧
      (∀ w : EuclideanSpace ℝ (Fin 2) → n → ℂ, IsPeriodicAnalyticBlochFrame M w →
        (∀ k, div2D (berryConnection w) k = 0) →
        (∃ R₀ : Fin 2 → ℤ, ∀ k, berryConnection w k - berryConnection v k = L.vec R₀) ∧
        (∃ (R₀ : Fin 2 → ℤ) (θ₀ : ℝ), ∀ k,
          w k = Complex.exp (Complex.I * ((⟪L.vec R₀, k⟫ + θ₀ : ℝ) : ℂ)) • v k)) := by
  intro φ v A_opt
  let u := method2RawAssignment M u₀
  let h₁ := method2Phase1 M u₀
  let h₂ := method2Phase2 M u₀
  let h := method2HarmonicVec M u₀
  obtain ⟨hF_an, hF_per, _, _, _⟩ := method2Potential_spec M hc1
  obtain ⟨hA_an, _, hA_div0, _⟩ := method2DivFreeConn_spec M hc1
  obtain ⟨hu_an, _, hu_bt, _, hu_pres, _⟩ := method2RawAssignment_spec M hc1 hu₀_eig
  obtain ⟨hs1, hs2, _, _, _, _⟩ := method2RawAssignment_holonomy_spec M hc1 hu₀_eig hu₀_norm
  have hφ_eq : φ = fun x ↦ (innerSL ℝ h) x + c₀ := funext fun x ↦ by
    dsimp only [φ, h]; rw [harmonicPhase_eq_inner, innerSL_apply_apply]
  have hφ_an : AnalyticOnNhd ℝ φ Set.univ := fun k _ ↦ by
    rw [hφ_eq]; exact ((innerSL ℝ h).analyticAt k).add analyticAt_const
  have hv_an : AnalyticOnNhd ℝ v Set.univ := fun k hk ↦ by
    have harg : AnalyticAt ℝ (fun x ↦ -Complex.I * (φ x : ℂ)) k :=
      analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp (hφ_an k hk))
    have hexp : AnalyticAt ℝ (fun x ↦ Complex.exp (-Complex.I * (φ x : ℂ))) k :=
      ((AnalyticAt.cexp (analyticAt_id (𝕜 := ℂ))).restrictScalars (𝕜 := ℝ)).comp harg
    rw [show v = fun x ↦ Complex.exp (-Complex.I * (φ x : ℂ)) • u x from
      funext fun x ↦ gaugeTransform_def φ u x]
    exact hexp.smul (hu_an k hk)
  have hv_frame : IsBlochFrame M v Set.univ := by
    rw [isBlochFrame_iff]; intro k _
    obtain ⟨heig, hnorm⟩ := hu_pres k
    have hcc : star (Complex.exp (-Complex.I * (φ k : ℂ))) *
        Complex.exp (-Complex.I * (φ k : ℂ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; simp
    refine ⟨by rw [show v k = gaugeTransform φ u k from rfl, gaugeTransform_def,
        Matrix.mulVec_smul, heig, smul_comm], ?_⟩
    calc star (gaugeTransform φ u k) ⬝ᵥ gaugeTransform φ u k
        = (star (Complex.exp (-Complex.I * (φ k : ℂ))) *
            Complex.exp (-Complex.I * (φ k : ℂ))) * (star (u k) ⬝ᵥ u k) := by
          simp only [gaugeTransform_def, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
            star_mul', Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 1 := by rw [hcc, hnorm, hu₀_norm, mul_one]
  have hφ_b₁ : ∀ k, φ (k + L.b₁) = φ k + h₁ := fun k ↦ by
    have hb1 : ⟪h, L.b₁⟫ = h₁ := (real_inner_comm _ _).trans (inner_b₁_method2HarmonicVec M u₀)
    rw [hφ_eq]; simp only [innerSL_apply_apply, inner_add_right, hb1]; ring
  have hφ_b₂ : ∀ k, φ (k + L.b₂) = φ k + h₂ := fun k ↦ by
    have hb2 : ⟪h, L.b₂⟫ = h₂ := (real_inner_comm _ _).trans (inner_b₂_method2HarmonicVec M u₀)
    rw [hφ_eq]; simp only [innerSL_apply_apply, inner_add_right, hb2]; ring
  have hv_per : L.IsReciprocalPeriodic v := isReciprocalPeriodic_of_add_b₁_b₂ L
    (fun k ↦ by
      change gaugeTransform φ u (k + L.b₁) = gaugeTransform φ u k
      rw [gaugeTransform_def, gaugeTransform_def, hφ_b₁]
      dsimp only [u]; rw [hs1, smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring)
    (fun k ↦ by
      change gaugeTransform φ u (k + L.b₂) = gaugeTransform φ u k
      rw [gaugeTransform_def, gaugeTransform_def, hφ_b₂]
      dsimp only [u]; rw [hs2, smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring)
  have hv_pab : IsPeriodicAnalyticBlochFrame M v :=
    (isPeriodicAnalyticBlochFrame_iff M v).mpr ⟨hv_an, hv_per, hv_frame⟩
  have hbdry : ∀ (m : ℕ) (κ₁ κ₂ : ℝ),
      iteratedFDeriv ℝ m v (L.kEquiv ![-1 / 2, κ₂]) =
        iteratedFDeriv ℝ m v (L.kEquiv ![1 / 2, κ₂]) ∧
      iteratedFDeriv ℝ m v (L.kEquiv ![κ₁, -1 / 2]) =
        iteratedFDeriv ℝ m v (L.kEquiv ![κ₁, 1 / 2]) := fun m κ₁ κ₂ ↦ by
    have hshift : ∀ p : Fin 2 → ℤ, ∀ k,
        iteratedFDeriv ℝ m v (k + L.recVec p) = iteratedFDeriv ℝ m v k := fun p k ↦ by
      have hfn : (fun z ↦ v (z + L.recVec p)) = v := funext fun z ↦ hv_per z p
      rw [← iteratedFDeriv_comp_add_right m (L.recVec p) k, hfn]
    have hp₁ : L.kEquiv ![1 / 2, κ₂] = L.kEquiv ![-1 / 2, κ₂] + L.recVec ![1, 0] := by
      rw [← L.kEquiv_int_eq_recVec, ← map_add]; congr 1; ext i; fin_cases i <;> norm_num
    have hp₂ : L.kEquiv ![κ₁, 1 / 2] = L.kEquiv ![κ₁, -1 / 2] + L.recVec ![0, 1] := by
      rw [← L.kEquiv_int_eq_recVec, ← map_add]; congr 1; ext i; fin_cases i <;> norm_num
    exact ⟨by rw [hp₁, hshift], by rw [hp₂, hshift]⟩
  have hgrad_φ : ∀ k, grad2D φ k = h := fun k ↦ grad2D_harmonicPhase M u₀ c₀ k
  have hbt_v : HasBerryTransport M A_opt v Set.univ := by
    have hgt := hasBerryTransport_gaugeTransform M
      (fun k hk ↦ (hφ_an k hk).differentiableAt) (fun k hk ↦ (hu_an k hk).differentiableAt) hu_bt
    have hconn : berryConnGaugeTransform (method2DivFreeConn M) φ = A_opt := funext fun k ↦ by
      rw [berryConnGaugeTransform_def, hgrad_φ k]
    rwa [hconn] at hgt
  have hbc_v : ∀ k, berryConnection v k = A_opt k := fun k ↦ by
    have hv_f := (isBlochFrame_iff M v Set.univ).mp hv_frame k (Set.mem_univ k)
    exact berryConnection_eq_of_hasBerryTransport M hbt_v (Set.mem_univ k) hv_f.1 hv_f.2
  have hdiv_v : ∀ k, div2D (berryConnection v) k = 0 := fun k ↦ by
    have hc0 : (fun x ↦ berryConnection v x 0) = fun x ↦ method2DivFreeConn M x 0 + h 0 :=
      funext fun x ↦ by simp [hbc_v x, A_opt, h]
    have hc1' : (fun x ↦ berryConnection v x 1) = fun x ↦ method2DivFreeConn M x 1 + h 1 :=
      funext fun x ↦ by simp [hbc_v x, A_opt, h]
    have hA0 : DifferentiableAt ℝ (fun x ↦ method2DivFreeConn M x 0) k :=
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.comp k
        (hA_an k (Set.mem_univ _)).differentiableAt
    have hA1 : DifferentiableAt ℝ (fun x ↦ method2DivFreeConn M x 1) k :=
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.comp k
        (hA_an k (Set.mem_univ _)).differentiableAt
    have hx : kDerivX (fun x ↦ method2DivFreeConn M x 0 + h 0) k =
        kDerivX (fun x ↦ method2DivFreeConn M x 0) k := by
      rw [kDerivX_def, kDerivX_def, (hA0.hasFDerivAt.add_const (h 0)).fderiv]
    have hy : kDerivY (fun x ↦ method2DivFreeConn M x 1 + h 1) k =
        kDerivY (fun x ↦ method2DivFreeConn M x 1) k := by
      rw [kDerivY_def, kDerivY_def, (hA1.hasFDerivAt.add_const (h 1)).fderiv]
    rw [div2D_def, hc0, hc1', hx, hy, ← div2D_def, hA_div0 k]
  have hgrad0 : ∀ k, grad2D (0 : EuclideanSpace ℝ (Fin 2) → ℝ) k = 0 := fun k ↦ by
    ext i; fin_cases i <;> simp [kDerivX_def, kDerivY_def]
  have hmom := wannierMoments_of_helmholtz_decomp M (contDiff_const : ContDiff ℝ 2 (0 : _))
    (Lattice2D.IsReciprocalPeriodic.const L (0 : ℝ)) (hF_an.contDiff (n := 2)) hF_per h
    (fun k ↦ by rw [hgrad0 k, neg_zero, zero_add]; rfl) hv_an hv_per hv_frame hbt_v
  have hopt := optimalWannierGauge_spec M hv_pab
  have hvar_eq : wannierVariance L (optimalWannierGauge L v) = wannierVariance L v :=
    (hopt.2.2.2.2.2 v hv_pab).2.mpr hdiv_v
  refine ⟨hv_pab, hbdry, hbt_v, hbc_v, hdiv_v, hmom.1, fun w hw ↦ ?_, fun w hw hdiv_w ↦ ?_⟩
  · have hw_opt := hopt.2.2.2.2.2 w hw; rw [hvar_eq] at hw_opt; exact hw_opt
  · exact divFree_berryConnection_unique_up_to_lattice M hw hv_pab hdiv_w hdiv_v

/-- Stage 3 specification for `method2OptimalAssignment M u₀` (`eq:coni`–`eq:conf`, `eq:tbck`,
`eq:pfafstage311`–`eq:initf`, `thm:opt`): produces a global real-analytic $\Lambda^*$-periodic
Bloch frame with `u_opt (method2BasePoint L) = u₀`, matching all boundary derivatives, solving the
shifted Pfaffian transport system with divergence-free Berry connection `method2DivFreeConn M +
method2HarmonicVec M u₀`, achieving Wannier center `method2HarmonicVec M u₀`, global minimum
Wannier variance, and uniqueness up to lattice vector and constant phase. -/
theorem method2OptimalAssignment_spec {u₀ : n → ℂ} (hc1 : firstChernNumberReal M = 0)
    (hu₀_eig : M.H (method2BasePoint L) *ᵥ u₀ = (M.E (method2BasePoint L) : ℂ) • u₀)
    (hu₀_norm : star u₀ ⬝ᵥ u₀ = 1) :
    let u_opt := method2OptimalAssignment M u₀
    let h := method2HarmonicVec M u₀
    u_opt (method2BasePoint L) = u₀ ∧
      IsPeriodicAnalyticBlochFrame M u_opt ∧
      (∀ (m : ℕ) (κ₁ κ₂ : ℝ),
        iteratedFDeriv ℝ m u_opt (L.kEquiv ![-1 / 2, κ₂]) =
          iteratedFDeriv ℝ m u_opt (L.kEquiv ![1 / 2, κ₂]) ∧
        iteratedFDeriv ℝ m u_opt (L.kEquiv ![κ₁, -1 / 2]) =
          iteratedFDeriv ℝ m u_opt (L.kEquiv ![κ₁, 1 / 2])) ∧
      HasBerryTransport M (fun k ↦ method2DivFreeConn M k + h) u_opt Set.univ ∧
      HasBerryTransportKappa M (fun k ↦ ⟪L.b₁, method2DivFreeConn M k⟫ + method2Phase1 M u₀)
        (fun k ↦ ⟪L.b₂, method2DivFreeConn M k⟫ + method2Phase2 M u₀) u_opt Set.univ ∧
      (∀ k, berryConnection u_opt k = method2DivFreeConn M k + h) ∧
      (∀ k, berryConnection1 L u_opt k = ⟪L.b₁, method2DivFreeConn M k⟫ + method2Phase1 M u₀ ∧
        berryConnection2 L u_opt k = ⟪L.b₂, method2DivFreeConn M k⟫ + method2Phase2 M u₀) ∧
      (∀ k, div2D (berryConnection u_opt) k = 0) ∧
      wannierCenter L u_opt = h ∧
      (∀ v : EuclideanSpace ℝ (Fin 2) → n → ℂ, IsPeriodicAnalyticBlochFrame M v →
        wannierVariance L u_opt ≤ wannierVariance L v ∧
          (wannierVariance L u_opt = wannierVariance L v ↔
            ∀ k, div2D (berryConnection v) k = 0)) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2) → n → ℂ, IsPeriodicAnalyticBlochFrame M v →
        (∀ k, div2D (berryConnection v) k = 0) →
        (∃ R₀ : Fin 2 → ℤ, ∀ k, berryConnection v k - berryConnection u_opt k = L.vec R₀) ∧
        (∃ (R₀ : Fin 2 → ℤ) (θ₀ : ℝ), ∀ k,
          v k = Complex.exp (Complex.I * ((⟪L.vec R₀, k⟫ + θ₀ : ℝ) : ℂ)) • u_opt k)) := by
  have hgp := gaugeTransform_harmonic_props M hc1 hu₀_eig hu₀_norm
    ((method2Phase1 M u₀ + method2Phase2 M u₀) / 2)
  have heq : method2OptimalAssignment M u₀ =
      gaugeTransform
        (fun k ↦ method2Phase1 M u₀ * L.kEquiv.symm k 0 +
          method2Phase2 M u₀ * L.kEquiv.symm k 1 +
          (method2Phase1 M u₀ + method2Phase2 M u₀) / 2)
        (method2RawAssignment M u₀) := by
    rw [method2OptimalAssignment_def]
    congr 1; ext k; ring
  obtain ⟨hpab, hbdry, hbt, hbc, hdiv, hcen, hopt, huniq⟩ := hgp
  rw [← heq] at hpab hbdry hbt hbc hdiv hcen hopt huniq
  have hbtk : HasBerryTransportKappa M
      (fun k ↦ ⟪L.b₁, method2DivFreeConn M k⟫ + method2Phase1 M u₀)
      (fun k ↦ ⟪L.b₂, method2DivFreeConn M k⟫ + method2Phase2 M u₀)
      (method2OptimalAssignment M u₀) Set.univ := by
    have hk := (hasBerryTransport_iff_kappa M
      (fun k ↦ method2DivFreeConn M k + method2HarmonicVec M u₀)
      (method2OptimalAssignment M u₀) Set.univ).mp hbt
    simpa only [inner_add_right, inner_b₁_method2HarmonicVec,
      inner_b₂_method2HarmonicVec] using hk
  refine ⟨method2OptimalAssignment_basePoint M hc1 hu₀_eig, hpab, hbdry, hbt, hbtk, hbc,
    fun k ↦ ?_, hdiv, hcen, hopt, huniq⟩
  rw [berryConnection1_eq_inner_b₁, berryConnection2_eq_inner_b₂, hbc k, inner_add_right,
    inner_add_right, inner_b₁_method2HarmonicVec, inner_b₂_method2HarmonicVec]
  exact ⟨rfl, rfl⟩

/-- Stage 3 specification for the unshifted `eq:gth1` assignment
`method2UnshiftedOptimalAssignment M u₀`. -/
theorem method2UnshiftedOptimalAssignment_spec {u₀ : n → ℂ} (hc1 : firstChernNumberReal M = 0)
    (hu₀_eig : M.H (method2BasePoint L) *ᵥ u₀ = (M.E (method2BasePoint L) : ℂ) • u₀)
    (hu₀_norm : star u₀ ⬝ᵥ u₀ = 1) :
    let u_opt := method2UnshiftedOptimalAssignment M u₀
    let h := method2HarmonicVec M u₀
    IsPeriodicAnalyticBlochFrame M u_opt ∧
      (∀ k, berryConnection u_opt k = method2DivFreeConn M k + h) ∧
      (∀ k, div2D (berryConnection u_opt) k = 0) ∧
      wannierCenter L u_opt = h ∧
      (∀ v : EuclideanSpace ℝ (Fin 2) → n → ℂ, IsPeriodicAnalyticBlochFrame M v →
        wannierVariance L u_opt ≤ wannierVariance L v ∧
          (wannierVariance L u_opt = wannierVariance L v ↔
            ∀ k, div2D (berryConnection v) k = 0)) := by
  have hgp := gaugeTransform_harmonic_props M hc1 hu₀_eig hu₀_norm 0
  have heq : method2UnshiftedOptimalAssignment M u₀ =
      gaugeTransform
        (fun k ↦ method2Phase1 M u₀ * L.kEquiv.symm k 0 +
          method2Phase2 M u₀ * L.kEquiv.symm k 1 + 0)
        (method2RawAssignment M u₀) := by
    rw [method2UnshiftedOptimalAssignment_def]
    congr 1; ext k; ring
  obtain ⟨hpab, _, _, hbc, hdiv, hcen, hopt, _⟩ := hgp
  rw [← heq] at hpab hbc hdiv hcen hopt
  exact ⟨hpab, hbc, hdiv, hcen, hopt⟩

end Stage3

/-! ### 4. Stage 4: Time-Reversal Symmetry and Realty of Wannier Functions
(`eq:initfreal`–`eq:bcfff`) -/

section Stage4

variable {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)

/-- Under time-reversal symmetry `HasTRS M.H`, the Stage 2 Poisson potential is odd:
`method2Potential M (-k) = -method2Potential M k` (`main.tex:3185`). -/
theorem method2Potential_trs (htrs : HasTRS M.H) (k : EuclideanSpace ℝ (Fin 2)) :
    method2Potential M (-k) = -method2Potential M k := by
  have hgℂ_cont : Continuous (fun x ↦ (berryCurvatureXY M x : ℂ)) :=
    Complex.continuous_ofReal.comp (berryCurvatureXY_analyticOnNhd M).continuous
  have hc_odd : ∀ m : Fin 2 → ℤ,
      L.fourierCoeff (fun x ↦ (berryCurvatureXY M x : ℂ)) (-m) =
        -L.fourierCoeff (fun x ↦ (berryCurvatureXY M x : ℂ)) m := fun m ↦ by
    rw [← fourierCoeff_comp_neg L hgℂ_cont m]
    have hpt : (fun x ↦ (berryCurvatureXY M (-x) : ℂ)) =
        fun x ↦ -(berryCurvatureXY M x : ℂ) := funext fun x ↦ by
      rw [berryCurvatureXY_trs M htrs x, Complex.ofReal_neg]
    rw [hpt, Lattice2D.fourierCoeff_def, Lattice2D.fourierCoeff_def]
    simp only [mul_neg, MeasureTheory.integral_neg]
  rw [method2Potential_eq_fourierSeries, method2Potential_eq_fourierSeries, ← Complex.neg_re,
    ← tsum_neg]
  congr 1
  calc (∑' m : Fin 2 → ℤ,
        if m = 0 then (0 : ℂ)
        else (L.fourierCoeff (fun x ↦ (berryCurvatureXY M x : ℂ)) m / ((‖L.vec m‖ : ℂ) ^ 2)) *
          Complex.exp (Complex.I * ⟪L.vec m, -k⟫))
      = ∑' m : Fin 2 → ℤ,
          if -m = 0 then (0 : ℂ)
          else (L.fourierCoeff (fun x ↦ (berryCurvatureXY M x : ℂ)) (-m) /
            ((‖L.vec (-m)‖ : ℂ) ^ 2)) * Complex.exp (Complex.I * ⟪L.vec (-m), -k⟫) :=
        ((Equiv.neg (Fin 2 → ℤ)).tsum_eq _).symm
    _ = ∑' m : Fin 2 → ℤ,
          -(if m = 0 then (0 : ℂ)
            else (L.fourierCoeff (fun x ↦ (berryCurvatureXY M x : ℂ)) m / ((‖L.vec m‖ : ℂ) ^ 2)) *
              Complex.exp (Complex.I * ⟪L.vec m, k⟫)) := by
        refine tsum_congr fun m ↦ ?_
        by_cases hm : m = 0
        · simp [hm]
        · have hnm : -m ≠ 0 := neg_ne_zero.mpr hm
          simp only [hm, hnm, ↓reduceIte, L.vec_neg, norm_neg, inner_neg_left, inner_neg_right,
            hc_odd m, Complex.ofReal_neg]
          ring

/-- Under time-reversal symmetry `HasTRS M.H`, the Stage 2 divergence-free Berry connection is
even: `method2DivFreeConn M (-k) = method2DivFreeConn M k` (`eq:bcff`). -/
theorem method2DivFreeConn_trs (htrs : HasTRS M.H) (k : EuclideanSpace ℝ (Fin 2)) :
    method2DivFreeConn M (-k) = method2DivFreeConn M k := by
  have hpot_diff : ∀ x, DifferentiableAt ℝ (method2Potential M) x := fun x ↦
    ((method2Potential_analyticOnNhd M) x (Set.mem_univ _)).differentiableAt
  have hfd_even : ∀ v : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (method2Potential M) (-k) v = fderiv ℝ (method2Potential M) k v := fun v ↦ by
    have hL : HasFDerivAt (fun x ↦ method2Potential M (-x))
        ((fderiv ℝ (method2Potential M) (-k)).comp
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) k :=
      (hpot_diff (-k)).hasFDerivAt.comp k (hasFDerivAt_id k).neg
    have hR : HasFDerivAt (fun x ↦ -method2Potential M x)
        (-fderiv ℝ (method2Potential M) k) k := (hpot_diff k).hasFDerivAt.neg
    have heq_fn : (fun x ↦ method2Potential M (-x)) = fun x ↦ -method2Potential M x :=
      funext (method2Potential_trs M htrs)
    rw [heq_fn] at hL
    have heq := congrArg (fun T ↦ T v) (hL.unique hR)
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
      map_neg] at heq
    exact neg_inj.mp heq
  ext i
  fin_cases i <;> dsimp
  · rw [method2DivFreeConn_apply_zero, method2DivFreeConn_apply_zero, kDerivY_def, kDerivY_def,
      hfd_even]
  · rw [method2DivFreeConn_apply_one, method2DivFreeConn_apply_one, kDerivX_def, kDerivX_def,
      hfd_even]

/-- Existence of a real normalized eigenvector `u₀` (`star u₀ = u₀`) at `method2BasePoint L` under
time-reversal symmetry `HasTRS M.H` (`eq:initfreal`, `eq:trseig`, `main.tex:3171-3183`). -/
theorem method2_exists_real_unit_eigenvector (htrs : HasTRS M.H) :
    ∃ u₀ : n → ℂ, star u₀ = u₀ ∧
      M.H (method2BasePoint L) *ᵥ u₀ = (M.E (method2BasePoint L) : ℂ) • u₀ ∧
      star u₀ ⬝ᵥ u₀ = 1 := by
  let k0 := method2BasePoint L
  obtain ⟨v₀, hv₀_ne, hv₀_eig⟩ := (M.E_simple k0).1
  have hv₀_re_pos : 0 < (star v₀ ⬝ᵥ v₀).re := by
    have hsum : (star v₀ ⬝ᵥ v₀).re = ∑ i : n, ‖v₀ i‖ ^ 2 := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]; simp
    rw [hsum]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv₀_ne
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  have hv₀_im0 : (star v₀ ⬝ᵥ v₀).im = 0 := by
    simp only [dotProduct, Complex.im_sum, Complex.mul_im]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp; ring
  have hnorm_re : (star v₀ ⬝ᵥ v₀ : ℂ) = ((star v₀ ⬝ᵥ v₀).re : ℂ) := Complex.ext rfl hv₀_im0
  let s : ℝ := Real.sqrt (star v₀ ⬝ᵥ v₀).re
  let v : n → ℂ := (s⁻¹ : ℂ) • v₀
  have hv_eig : M.H k0 *ᵥ v = (M.E k0 : ℂ) • v := by
    dsimp only [v]; rw [Matrix.mulVec_smul, hv₀_eig, smul_comm]
  have hv_norm : star v ⬝ᵥ v = 1 := by
    have hcc : star (s⁻¹ : ℂ) * (s⁻¹ : ℂ) = ((s ^ 2)⁻¹ : ℂ) := by simp [sq]
    calc star ((s⁻¹ : ℂ) • v₀) ⬝ᵥ ((s⁻¹ : ℂ) • v₀)
        = (star (s⁻¹ : ℂ) * (s⁻¹ : ℂ)) * (star v₀ ⬝ᵥ v₀) := by
          simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ((s ^ 2)⁻¹ : ℂ) * ((star v₀ ⬝ᵥ v₀).re : ℂ) := by rw [hcc, ← hnorm_re]
      _ = 1 := by
          have hsq : s ^ 2 = (star v₀ ⬝ᵥ v₀).re := Real.sq_sqrt hv₀_re_pos.le
          norm_cast; rw [hsq, inv_mul_cancel₀ hv₀_re_pos.ne']
  have hk_neg : -k0 = k0 + L.recVec ![1, 1] := by
    dsimp only [k0]; rw [method2BasePoint_def, neg_kEquiv, ← L.kEquiv_int_eq_recVec, ← map_add]
    congr 1; ext i; fin_cases i <;> norm_num
  have hH_real : matConj (M.H k0) = M.H k0 := by
    rw [(hasTRS_iff M.H).mp htrs k0, hk_neg, M.H_periodic k0 ![1, 1]]
  have hv_star_eig : M.H k0 *ᵥ star v = (M.E k0 : ℂ) • star v := by
    calc M.H k0 *ᵥ star v = matConj (M.H k0) *ᵥ star v := by rw [hH_real]
      _ = star (M.H k0 *ᵥ v) := matConj_mulVec_star _ _
      _ = (M.E k0 : ℂ) • star v := by rw [hv_eig]; ext i; simp
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have : (1 : ℂ) = 0 := by simpa [h0] using hv_norm.symm
    norm_num at this
  obtain ⟨c, hc⟩ := (M.E_simple k0).2 v (star v) hv_eig hv_star_eig hv_ne
  have hv_star_norm : star (star v) ⬝ᵥ star v = 1 := by
    simpa [dotProduct, mul_comm] using congrArg star hv_norm
  have hcc : star c * c = 1 :=
    complex_star_dotProduct_self_eq_one_iff_norm hv_norm hv_star_norm hc
  have hcnorm : ‖c‖ = 1 := by
    have hsq : ‖c‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simpa [Complex.mul_re, sq] using congrArg Complex.re hcc
    nlinarith [norm_nonneg c]
  have hc_exp : c = Complex.exp (Complex.I * (c.arg : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I c
    rw [hcnorm, Complex.ofReal_one, one_mul, mul_comm] at h; exact h.symm
  let φ₀ : ℝ := c.arg / 2
  let u₀ : n → ℂ := Complex.exp (Complex.I * (φ₀ : ℂ)) • v
  have hstar_u₀ : star u₀ = u₀ := by
    have harg : (-Complex.I * (φ₀ : ℂ)) + (Complex.I * (c.arg : ℂ)) = Complex.I * (φ₀ : ℂ) := by
      dsimp only [φ₀]; push_cast; ring
    dsimp only [u₀]
    rw [star_smul, hc, hc_exp, smul_smul, Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add, harg]
  have hu₀_norm : star u₀ ⬝ᵥ u₀ = 1 := by
    have hecc : star (Complex.exp (Complex.I * (φ₀ : ℂ))) *
        Complex.exp (Complex.I * (φ₀ : ℂ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; simp
    calc star u₀ ⬝ᵥ u₀ = (star (Complex.exp (Complex.I * (φ₀ : ℂ))) *
          Complex.exp (Complex.I * (φ₀ : ℂ))) * (star v ⬝ᵥ v) := by
          simp only [u₀, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 1 := by rw [hecc, hv_norm, mul_one]
  exact ⟨u₀, hstar_u₀, by dsimp only [u₀]; rw [Matrix.mulVec_smul, hv_eig, smul_comm], hu₀_norm⟩

/-- Stage 4 (`main.tex:3160-3214`, `eq:initfreal`–`eq:bcfff`): under time-reversal symmetry
`HasTRS M.H` and a real normalized basepoint eigenvector `star u₀ = u₀` at `method2BasePoint L`,
`u_opt = method2OptimalAssignment M u₀` satisfies `star (u_opt k) = u_opt (-k)` everywhere,
all its Fourier coefficients `uCoeff L u_opt i m` are real, and the resulting tight-binding
Wannier functions `wannierFunction L u_opt φ R r` are real-valued. -/
theorem method2OptimalAssignment_trs (htrs : HasTRS M.H)
    {u₀ : n → ℂ} (hu₀_eig : M.H (method2BasePoint L) *ᵥ u₀ = (M.E (method2BasePoint L) : ℂ) • u₀)
    (hu₀_norm : star u₀ ⬝ᵥ u₀ = 1) (hu₀_real : star u₀ = u₀) :
    let u_opt := method2OptimalAssignment M u₀
    (∀ k, star (u_opt k) = u_opt (-k)) ∧
      (∀ i m, (uCoeff L u_opt i m).im = 0) ∧
      (∀ (φ : n → EuclideanSpace ℝ (Fin 2) → ℝ) (R : Fin 2 → ℤ)
        (r : EuclideanSpace ℝ (Fin 2)), (wannierFunction L u_opt φ R r).im = 0) := by
  intro u_opt
  have hc1 : firstChernNumberReal M = 0 := (firstChernNumber_trs_eq_zero M htrs).1
  let A_opt : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ method2DivFreeConn M k + method2HarmonicVec M u₀
  obtain ⟨hu_base, hu_pab, _, hbt_opt, _, _, _, _, _, _, _⟩ :=
    method2OptimalAssignment_spec M hc1 hu₀_eig hu₀_norm
  obtain ⟨hu_an, hu_per, _⟩ := (isPeriodicAnalyticBlochFrame_iff M u_opt).mp hu_pab
  obtain ⟨hA_an, _, _, _⟩ := method2DivFreeConn_spec M hc1
  have hA_opt_cont : Continuous A_opt := hA_an.continuous.add continuous_const
  have hA_opt_even : ∀ k, A_opt (-k) = A_opt k := fun k ↦ by
    dsimp only [A_opt]; rw [method2DivFreeConn_trs M htrs k]
  let w : EuclideanSpace ℝ (Fin 2) → n → ℂ := fun k ↦ star (u_opt (-k))
  have hw_diff : ∀ k, DifferentiableAt ℝ w k := fun k ↦
    (starVecCLM (n := n)).differentiableAt.comp k
      ((hu_an (-k) (Set.mem_univ _)).differentiableAt.comp k
        (differentiableAt_id : DifferentiableAt ℝ id k).neg)
  have hmat_conj_neg : ∀ A : Matrix n n ℂ, matConj (-A) = -matConj A := fun A ↦ by ext i j; simp
  have hmat_conj_kX :
      ∀ k, matConj (kDerivX M.projector (-k)) = -kDerivX M.projector k := fun k ↦ by
    have h := congrArg (fun A ↦ -matConj A) (kDerivX_projector_trs M htrs k)
    simpa [hmat_conj_neg, matConj_matConj] using h.symm
  have hmat_conj_kY :
      ∀ k, matConj (kDerivY M.projector (-k)) = -kDerivY M.projector k := fun k ↦ by
    have h := congrArg (fun A ↦ -matConj A) (kDerivY_projector_trs M htrs k)
    simpa [hmat_conj_neg, matConj_matConj] using h.symm
  have hw_bt : HasBerryTransport M A_opt w Set.univ := by
    rw [hasBerryTransport_iff]
    intro k hk
    obtain ⟨_, hx, hy⟩ := (hasBerryTransport_iff M A_opt u_opt Set.univ).mp hbt_opt (-k)
      (Set.mem_univ _)
    have hfdX : kDerivX w k = -star (kDerivX u_opt (-k)) := by
      rw [kDerivX_def, kDerivX_def]
      exact fderiv_star_neg_comp ((hu_an (-k) (Set.mem_univ _)).differentiableAt)
    have hfdY : kDerivY w k = -star (kDerivY u_opt (-k)) := by
      rw [kDerivY_def, kDerivY_def]
      exact fderiv_star_neg_comp ((hu_an (-k) (Set.mem_univ _)).differentiableAt)
    refine ⟨hw_diff k, ?_, ?_⟩
    · rw [hfdX, hx, star_sub, ← matConj_mulVec_star, hmat_conj_kX k, Matrix.neg_mulVec,
        hA_opt_even k]
      ext i; simp [w]; ring
    · rw [hfdY, hy, star_sub, ← matConj_mulVec_star, hmat_conj_kY k, Matrix.neg_mulVec,
        hA_opt_even k]
      ext i; simp [w]; ring
  have hw_base : w (method2BasePoint L) = u_opt (method2BasePoint L) := by
    have hk_neg : -method2BasePoint L = method2BasePoint L + L.recVec ![1, 1] := by
      rw [method2BasePoint_def, neg_kEquiv, ← L.kEquiv_int_eq_recVec, ← map_add]
      congr 1; ext i; fin_cases i <;> norm_num
    dsimp only [w]
    rw [hk_neg, hu_per (method2BasePoint L) ![1, 1]]
    dsimp only [u_opt]
    rw [hu_base, hu₀_real]
  have hsym_w : ∀ k, w k = u_opt k := fun k ↦ by
    have heq := eqOn_smul_of_hasBerryTransport M isOpen_univ convex_univ.isPreconnected
      (Set.mem_univ (method2BasePoint L)) hA_opt_cont.continuousOn (fun x _ ↦ hw_diff x)
      (fun x _ ↦ (hu_an x (Set.mem_univ _)).differentiableAt) hw_bt hbt_opt 1
      (by simpa using hw_base)
    simpa using heq (Set.mem_univ k)
  have htrs_u : ∀ k, star (u_opt k) = u_opt (-k) := fun k ↦ by
    have hs := congrArg star (hsym_w k)
    simpa [w] using hs.symm
  have huc_im : ∀ i m, (uCoeff L u_opt i m).im = 0 := fun i m ↦ by
    rw [uCoeff_def, ← Complex.conj_eq_iff_im]
    change star (L.fourierCoeff (fun k ↦ u_opt k i) m) = L.fourierCoeff (fun k ↦ u_opt k i) m
    have hui_cont : Continuous fun k ↦ u_opt k i := (continuous_apply i).comp hu_an.continuous
    have hcoef_star :
        star ((L.cellArea / (2 * Real.pi) ^ 2 : ℝ) : ℂ) =
          ((L.cellArea / (2 * Real.pi) ^ 2 : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [Lattice2D.fourierCoeff_def, star_mul', show (L.cellArea : ℂ) / (2 * (Real.pi : ℂ)) ^ 2 =
        ((L.cellArea / (2 * Real.pi) ^ 2 : ℝ) : ℂ) by push_cast; rfl, hcoef_star,
      Complex.star_def, ← integral_conj]
    have hpt : (fun k ↦ (starRingEnd ℂ) (Complex.exp (-Complex.I * ⟪L.vec m, k⟫) * u_opt k i)) =
        fun k ↦ Complex.exp (-Complex.I * ⟪L.vec (-m), k⟫) * u_opt (-k) i := funext fun k ↦ by
      have hst : (starRingEnd ℂ) (u_opt k i) = u_opt (-k) i := by
        rw [← Complex.star_def]; exact congrFun (htrs_u k) i
      rw [map_mul, hst, ← Complex.exp_conj]
      congr 2
      rw [L.vec_neg, inner_neg_left, Complex.ofReal_neg, map_mul, Complex.conj_ofReal,
        map_neg, Complex.conj_I]
      ring
    have hcomp_neg : (∫ k in L.recCell,
        Complex.exp (-Complex.I * ⟪L.vec (-m), k⟫) * u_opt (-k) i) =
        ∫ k in L.recCell, Complex.exp (-Complex.I * ⟪L.vec m, k⟫) * u_opt k i := by
      have h1 := fourierCoeff_comp_neg L hui_cont (-m)
      rw [Lattice2D.fourierCoeff_def, Lattice2D.fourierCoeff_def, neg_neg] at h1
      have hnz : ((L.cellArea / (2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 := by
        have harea := L.cellArea_pos
        exact_mod_cast (div_pos harea (by positivity)).ne'
      exact mul_left_cancel₀ hnz (by simpa [Complex.ofReal_div, Complex.ofReal_pow] using h1)
    rw [integral_congr_ae (.of_forall fun k ↦ congrFun hpt k), hcomp_neg]
  refine ⟨htrs_u, huc_im, fun φ R r ↦ ?_⟩
  rw [wannierFunction_def, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let term : (Fin 2 → ℤ) → ℂ := fun m ↦ uCoeff L u_opt i m * (φ i (r - L.vec R + L.vec m) : ℂ)
  change (∑' m : Fin 2 → ℤ, term m).im = 0
  by_cases hs : Summable term
  · have hterm_im : ∀ m, (term m).im = 0 := fun m ↦ by simp [term, huc_im i m]
    have him := Complex.imCLM.map_tsum hs
    change (∑' m : Fin 2 → ℤ, term m).im = ∑' m : Fin 2 → ℤ, (term m).im at him
    rw [him]; simp [hterm_im]
  · rw [tsum_eq_zero_of_not_summable hs, Complex.zero_im]

end Stage4

end Papers.arxiv_2502_08641
