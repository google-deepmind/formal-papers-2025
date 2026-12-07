module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max H. Cohen, Eugene Lavretsky, Aaron D.
   Ames, "Compatibility of Multiple Control Barrier Functions for Constrained Nonlinear
   Systems", arXiv:2509.04220 (v1), https://arxiv.org/abs/2509.04220. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04220.Stability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Planar Drone and Reduced-Order Double-Integrator Examples (Section 5)

Formalizes Section 5 (`main.tex:529–622`) of Cohen, Lavretsky, and Ames
(`arXiv:2509.04220v1`):

1. **Planar Drone (Section 5.1, Eq. (44), `main.tex:531-573`)**:
   - `planarDroneSys`, `planarDroneOutput`: 6-state, 2-input planar drone dynamics with output
     $y(x) = (z, \theta)$.
   - `planarDroneDecouplingMatrix_eq`, `planarDrone_hasVectorRelativeDegreeOn`: verifies vector
     relative degree $r = (2, 2)$ on $E = \mathbb{R}^2 \times (-\pi/2, \pi/2) \times \mathbb{R}^3$
     with decoupling matrix $B(x) = \mathrm{diag}(\cos\theta, 1)$.
   - `planarDrone_hasHurwitzRealRoots`, `planarDrone_safeSet_isForwardInvariantOn`,
     `planarDrone_closedForm_soln`, and `planarDrone_locallyLipschitzOn`: instantiates Theorems 2
     and 3 and Lemma 3 with $\alpha = (1, 2)$, $\nu = (-1, -1)$, and $G(x) = B(x)^\top B(x)$.
   - `planarDrone_joint_nonvacuity`: verifies that all joint hypotheses of Theorems 2 and 3 and
     Lemma 3 hold simultaneously on a concrete nonempty safe state.
2. **Reduced-Order Double-Integrator Model (Section 5.2, Eq. (45), `main.tex:575-604`)**:
   - `doubleIntegratorSys`, `doubleIntegratorOutput`,
     `doubleIntegrator_hasVectorRelativeDegreeOn_univ`, `doubleIntegrator_closedForm_soln`,
     `doubleIntegrator_safeSet_isForwardInvariant`, `doubleIntegrator_output_box_invariant`:
     4-state, 2-input double-integrator RoM with $y(z) = (x, z)$, $r = (2, 2)$, and $B(z) = I_2$
     on $\mathbb{R}^4$.
   - `flatnessThrustCmd_isLeastSquaresMin`, `flatness_exact_acceleration_recovery`: left
     pseudo-inverse thrust command $F = [-\sin\theta, \cos\theta]^\dagger k_{\mathbf{z}}$ and
     desired pitch recovery $\theta_{\mathrm{d}} = \mathrm{atan2}(-k_{\mathbf{z},1},
     k_{\mathbf{z},2})$.
-/

public section

open Dynamics Matrix ODE Polynomial Set
open scoped Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2509_04220

section LieCoordHelpers

private lemma lieDeriv_euclidCoord {n : ℕ}
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    lieDeriv V (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp k) x = (V x).ofLp k := by
  have hproj : (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp k) = ⇑(EuclideanSpace.proj k) := rfl
  rw [lieDeriv_def, hproj, ContinuousLinearMap.fderiv]
  rfl

end LieCoordHelpers

/-! ### 1. Planar Drone Example (Section 5.1, Eq. (44)) -/

section PlanarDrone

/-- Planar drone dynamics (Eq. (44), `main.tex:531-542`) with state
$\mathbf{x} = (x, z, \theta, \dot{x}, \dot{z}, \dot{\theta}) \in \mathbb{R}^6$, input
$\mathbf{u} = (F, M) \in \mathbb{R}^2$, and gravitational acceleration $g \in \mathbb{R}$. -/
noncomputable def planarDroneSys (g : ℝ) : ControlAffineSystem 6 2 where
  f x := WithLp.toLp 2 ![x.ofLp 3, x.ofLp 4, x.ofLp 5, 0, -g, 0]
  g x := !![0, 0; 0, 0; 0, 0; -Real.sin (x.ofLp 2), 0; Real.cos (x.ofLp 2), 0; 0, 1]

theorem planarDroneSys_def (g : ℝ) :
    planarDroneSys g =
      { f := fun x ↦ WithLp.toLp 2 ![x.ofLp 3, x.ofLp 4, x.ofLp 5, 0, -g, 0]
        g := fun x ↦
          !![0, 0; 0, 0; 0, 0; -Real.sin (x.ofLp 2), 0; Real.cos (x.ofLp 2), 0; 0, 1] } := by
  rfl

/-- Planar drone output $y(\mathbf{x}) = (z, \theta) \in \mathbb{R}^2$ (`main.tex:543`). -/
noncomputable def planarDroneOutput (x : EuclideanSpace ℝ (Fin 6)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 1, x.ofLp 2]

theorem planarDroneOutput_def (x : EuclideanSpace ℝ (Fin 6)) :
    planarDroneOutput x = WithLp.toLp 2 ![x.ofLp 1, x.ofLp 2] := by rfl

/-- Relative-degree domain $E = \mathbb{R}^2 \times (-\pi/2, \pi/2) \times \mathbb{R}^3$
(`main.tex:552`). -/
def planarDroneDomain : Set (EuclideanSpace ℝ (Fin 6)) :=
  {x | x.ofLp 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)}

theorem planarDroneDomain_def :
    planarDroneDomain =
      {x : EuclideanSpace ℝ (Fin 6) | x.ofLp 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)} := by rfl

theorem isOpen_planarDroneDomain : IsOpen planarDroneDomain :=
  isOpen_Ioo.preimage (EuclideanSpace.proj (2 : Fin 6)).continuous

/-- Vector relative degree $r = (2, 2)$ of the planar drone output (`main.tex:552`). -/
@[expose] def planarDroneRelDeg : Fin 2 → ℕ := ![2, 2]

/-- Explicit decoupling matrix $B(\mathbf{x}) = \begin{bmatrix} \cos\theta & 0 \\ 0 & 1
\end{bmatrix}$ (`main.tex:546-550`). -/
noncomputable def planarDroneDecouplingMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, 0; 0, 1]

theorem planarDroneDecouplingMatrix_def (θ : ℝ) :
    planarDroneDecouplingMatrix θ = !![Real.cos θ, 0; 0, 1] := by rfl

/-- Smoothness of the planar drone drift vector field. -/
theorem planarDrone_f_contDiff (k : ℕ) (g : ℝ) :
    ContDiff ℝ k (planarDroneSys g).f := by
  let Llin : EuclideanSpace ℝ (Fin 6) →ₗ[ℝ] EuclideanSpace ℝ (Fin 6) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x.ofLp 3, x.ofLp 4, x.ofLp 5, 0, 0, 0]
      map_add' := fun a b ↦ by
        ext j
        fin_cases j <;> simp
      map_smul' := fun c a ↦ by
        ext j
        fin_cases j <;> simp }
  let L : EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 6) :=
    { toLinearMap := Llin
      cont := AddMonoidHomClass.continuous_of_bound Llin 1 fun x ↦ by
        rw [one_mul]
        refine le_of_sq_le_sq ?_ (norm_nonneg x)
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp [Llin, Fin.sum_univ_six]
        nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 2)] }
  have heq : (planarDroneSys g).f = fun x ↦ L x + WithLp.toLp 2 ![0, 0, 0, 0, -g, 0] := by
    ext x j
    fin_cases j <;> simp [planarDroneSys, L, Llin]
  rw [heq]
  exact (L.contDiff.add contDiff_const).of_le le_top

/-- Exact formula $B(\mathbf{x}) = \mathrm{diag}(\cos\theta, 1)$ for the planar drone
decoupling matrix (`main.tex:546-550`). -/
theorem planarDroneDecouplingMatrix_eq (g : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    decouplingMatrix (planarDroneSys g) planarDroneOutput planarDroneRelDeg x =
      planarDroneDecouplingMatrix (x.ofLp 2) := by
  ext i j
  have hL1_0 : ∀ z : EuclideanSpace ℝ (Fin 6),
      iteratedLieDeriv (planarDroneSys g).f 1 (fun w ↦ (planarDroneOutput w).ofLp 0) z =
        z.ofLp 4 := fun z ↦ by
    simp only [iteratedLieDeriv_one, planarDroneOutput, Matrix.cons_val_zero]
    rw [lieDeriv_euclidCoord]
    rfl
  have hL1_1 : ∀ z : EuclideanSpace ℝ (Fin 6),
      iteratedLieDeriv (planarDroneSys g).f 1 (fun w ↦ (planarDroneOutput w).ofLp 1) z =
        z.ofLp 5 := fun z ↦ by
    simp only [iteratedLieDeriv_one, planarDroneOutput, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [lieDeriv_euclidCoord]
    rfl
  fin_cases i <;> fin_cases j
  · change lieDeriv ((planarDroneSys g).controlCol 0)
        (iteratedLieDeriv (planarDroneSys g).f 1 (fun w ↦ (planarDroneOutput w).ofLp 0)) x =
      Real.cos (x.ofLp 2)
    rw [funext hL1_0, lieDeriv_euclidCoord]
    simp [ControlAffineSystem.controlCol_apply, planarDroneSys]
  · change lieDeriv ((planarDroneSys g).controlCol 1)
        (iteratedLieDeriv (planarDroneSys g).f 1 (fun w ↦ (planarDroneOutput w).ofLp 0)) x = 0
    rw [funext hL1_0, lieDeriv_euclidCoord]
    simp [ControlAffineSystem.controlCol_apply, planarDroneSys]
  · change lieDeriv ((planarDroneSys g).controlCol 0)
        (iteratedLieDeriv (planarDroneSys g).f 1 (fun w ↦ (planarDroneOutput w).ofLp 1)) x = 0
    rw [funext hL1_1, lieDeriv_euclidCoord]
    simp [ControlAffineSystem.controlCol_apply, planarDroneSys]
  · change lieDeriv ((planarDroneSys g).controlCol 1)
        (iteratedLieDeriv (planarDroneSys g).f 1 (fun w ↦ (planarDroneOutput w).ofLp 1)) x = 1
    rw [funext hL1_1, lieDeriv_euclidCoord]
    simp [ControlAffineSystem.controlCol_apply, planarDroneSys]

/-- For $\theta \in (-\pi/2, \pi/2)$, $\cos\theta > 0$ so $\det B(\mathbf{x}) = \cos\theta$ is a
unit. -/
theorem planarDroneDecouplingMatrix_det_isUnit {θ : ℝ}
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    IsUnit (planarDroneDecouplingMatrix θ).det := by
  have hdet : (planarDroneDecouplingMatrix θ).det = Real.cos θ := by
    simp [planarDroneDecouplingMatrix, Matrix.det_fin_two]
  rw [hdet]
  exact (Real.cos_pos_of_mem_Ioo hθ).ne'.isUnit

/-- The planar drone output $y(\mathbf{x}) = (z, \theta)$ has vector relative degree $r = (2, 2)$
on $E = \mathbb{R}^2 \times (-\pi/2, \pi/2) \times \mathbb{R}^3$ (`main.tex:552`). -/
theorem planarDrone_hasVectorRelativeDegreeOn (g : ℝ) :
    HasVectorRelativeDegreeOn (planarDroneSys g) planarDroneOutput
      planarDroneRelDeg planarDroneDomain := by
  refine ⟨fun i ↦ by fin_cases i <;> decide, ?_, ?_⟩
  · intro i l j hj x _
    have hj0 : j = 0 := by
      fin_cases i <;> simp [planarDroneRelDeg] at hj <;> omega
    subst hj0
    fin_cases i <;> fin_cases l
    · change lieDeriv ((planarDroneSys g).controlCol 0)
          (fun z : EuclideanSpace ℝ (Fin 6) ↦ z.ofLp 1) x = 0
      rw [lieDeriv_euclidCoord]
      simp [ControlAffineSystem.controlCol_apply, planarDroneSys]
    · change lieDeriv ((planarDroneSys g).controlCol 1)
          (fun z : EuclideanSpace ℝ (Fin 6) ↦ z.ofLp 1) x = 0
      rw [lieDeriv_euclidCoord]
      simp [ControlAffineSystem.controlCol_apply, planarDroneSys]
    · change lieDeriv ((planarDroneSys g).controlCol 0)
          (fun z : EuclideanSpace ℝ (Fin 6) ↦ z.ofLp 2) x = 0
      rw [lieDeriv_euclidCoord]
      simp [ControlAffineSystem.controlCol_apply, planarDroneSys]
    · change lieDeriv ((planarDroneSys g).controlCol 1)
          (fun z : EuclideanSpace ℝ (Fin 6) ↦ z.ofLp 2) x = 0
      rw [lieDeriv_euclidCoord]
      simp [ControlAffineSystem.controlCol_apply, planarDroneSys]
  · intro x hx
    rw [Matrix.isUnit_iff_isUnit_det]
    change IsUnit (decouplingMatrix (planarDroneSys g) planarDroneOutput planarDroneRelDeg x).det
    rw [planarDroneDecouplingMatrix_eq]
    exact planarDroneDecouplingMatrix_det_isUnit hx

/-- Planar drone ECBF gain parameters $\alpha_1 = \alpha_2 = (1, 2)$ (`main.tex:556`). -/
@[expose] def planarDroneAlpha : ∀ i : Fin 2, Fin (planarDroneRelDeg i) → ℝ
  | 0, ⟨0, _⟩ => 1
  | 0, ⟨1, _⟩ => 2
  | 1, ⟨0, _⟩ => 1
  | 1, ⟨1, _⟩ => 2

/-- Planar drone ECBF Hurwitz roots $\nu_1 = \nu_2 = (-1, -1)$ (`main.tex:556`). -/
@[expose] def planarDroneNu : ∀ i : Fin 2, Fin (planarDroneRelDeg i) → ℝ := fun _ _ ↦ -1

/-- Polynomial factorization $s^2 + 2s + 1 = (s + 1)^2$ with $\nu_1 = \nu_2 = -1$
(`main.tex:556`). -/
theorem planarDrone_ecbfGainPoly_eq (i : Fin 2) :
    ecbfGainPoly (planarDroneRelDeg i) (planarDroneAlpha i) =
      ∏ k : Fin (planarDroneRelDeg i), (Polynomial.X - Polynomial.C (planarDroneNu i k)) := by
  fin_cases i
  · change Polynomial.X ^ 2 +
        ∑ k : Fin 2, Polynomial.C (planarDroneAlpha 0 k) * Polynomial.X ^ k.1 =
      ∏ k : Fin 2, (Polynomial.X - Polynomial.C (planarDroneNu 0 k))
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one,
      planarDroneAlpha, planarDroneNu, Polynomial.C_neg, Polynomial.C_ofNat, map_one]
    ring
  · change Polynomial.X ^ 2 +
        ∑ k : Fin 2, Polynomial.C (planarDroneAlpha 1 k) * Polynomial.X ^ k.1 =
      ∏ k : Fin 2, (Polynomial.X - Polynomial.C (planarDroneNu 1 k))
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one,
      planarDroneAlpha, planarDroneNu, Polynomial.C_neg, Polynomial.C_ofNat, map_one]
    ring

/-- With $\alpha = (1, 2)$, the ECBF gain polynomial $s^2 + 2s + 1 = (s + 1)^2$ has negative real
roots $\nu_1 = \nu_2 = -1$ (`main.tex:556`). -/
theorem planarDrone_hasHurwitzRealRoots (i : Fin 2) :
    HasHurwitzRealRoots (planarDroneRelDeg i) (planarDroneAlpha i) :=
  ⟨planarDroneNu i, fun k ↦ by simp [planarDroneNu], planarDrone_ecbfGainPoly_eq i⟩

/-- When $-\pi/2 < \theta_{\min}$ and $\theta_{\max} < \pi/2$, the planar drone multi-ECBF safe
set lies strictly inside the relative-degree domain $E = \mathbb{R}^2 \times (-\pi/2, \pi/2)
\times \mathbb{R}^3$ (`main.tex:552-555`). -/
theorem planarDrone_safeSet_subset_planarDroneDomain (g zMin zMax θMin θMax : ℝ)
    (hθ_lo : -(Real.pi / 2) < θMin) (hθ_hi : θMax < Real.pi / 2) :
    multiECBFSafeSet (planarDroneSys g) planarDroneOutput planarDroneRelDeg
        planarDroneNu ![zMin, θMin] ![zMax, θMax] ⊆
      planarDroneDomain := by
  intro x hx
  have hbox := multiECBFSafeSet_subset_outputBoxSet (fun i : Fin 2 ↦ by fin_cases i <;> decide)
    planarDroneNu ![zMin, θMin] ![zMax, θMax] hx
  have hθ1 : θMin ≤ x.ofLp 2 := by
    have h1 := (mem_outputBoxSet_iff.mp hbox 1).1
    simpa [planarDroneOutput] using h1
  have hθ2 : x.ofLp 2 ≤ θMax := by
    have h2 := (mem_outputBoxSet_iff.mp hbox 1).2
    simpa [planarDroneOutput] using h2
  exact ⟨lt_of_lt_of_le hθ_lo hθ1, lt_of_le_of_lt hθ2 hθ_hi⟩

/-- **Planar Drone Closed-Loop Safety (`main.tex:556-560`, Theorem 2)**:
For any positive-definite weight $G$ and nominal controller $k_{\mathrm{d}}$, the multi-ECBF QP
controller renders the planar drone safe set forward invariant on $E$. -/
theorem planarDrone_safeSet_isForwardInvariantOn (g zMin zMax θMin θMax : ℝ)
    (hz : zMin < zMax) (hθ : θMin < θMax)
    (G : EuclideanSpace ℝ (Fin 6) → Matrix (Fin 2) (Fin 2) ℝ)
    (hG_pd : ∀ x ∈ planarDroneDomain, (G x).PosDef)
    (kd : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 2)) :
    IsForwardInvariantOn
      ((planarDroneSys g).closedLoopField
        (multiECBFQPController (planarDroneSys g) planarDroneOutput planarDroneRelDeg
          (fun i ↦ by fin_cases i <;> decide) planarDroneDomain
          (planarDrone_hasVectorRelativeDegreeOn g) planarDroneAlpha
          (fun i ↦ by fin_cases i <;> norm_num [planarDroneAlpha])
          ![zMin, θMin] ![zMax, θMax] (fun i ↦ by fin_cases i <;> simp [hz, hθ])
          G hG_pd kd))
      planarDroneDomain
      (multiECBFSafeSet (planarDroneSys g) planarDroneOutput planarDroneRelDeg
        planarDroneNu ![zMin, θMin] ![zMax, θMax]) :=
  multiECBF_safeSet_isForwardInvariantOn (planarDroneSys g) planarDroneOutput planarDroneRelDeg
    (fun i ↦ by fin_cases i <;> decide) isOpen_planarDroneDomain
    (planarDrone_hasVectorRelativeDegreeOn g) planarDroneAlpha planarDroneNu
    planarDrone_ecbfGainPoly_eq
    (fun i ↦ by fin_cases i <;> norm_num [planarDroneAlpha])
    ![zMin, θMin] ![zMax, θMax] (fun i ↦ by fin_cases i <;> simp [hz, hθ])
    hG_pd kd
    (fun i ↦ (planarDrone_f_contDiff (planarDroneRelDeg i) g).contDiffOn)
    (fun i ↦ by
      let p1 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 6)
      let p2 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 6)
      fin_cases i
      · exact (p1.contDiff.of_le le_top).contDiffOn
      · exact (p2.contDiff.of_le le_top).contDiffOn)

/-- **Planar Drone Closed-Form Filter (`main.tex:556-558`, Theorem 3)**:
With $G(\mathbf{x}) = B(\mathbf{x})^\top B(\mathbf{x})$, the optimal multi-ECBF QP controller
for the planar drone coincides at every $\mathbf{x} \in E$ with the closed-form solution
`multiECBFClosedFormController`. -/
theorem planarDrone_closedForm_soln (g zMin zMax θMin θMax : ℝ)
    (hz : zMin < zMax) (hθ : θMin < θMax)
    (kd : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ planarDroneDomain) :
    multiECBFQPController (planarDroneSys g) planarDroneOutput planarDroneRelDeg
        (fun i ↦ by fin_cases i <;> decide) planarDroneDomain
        (planarDrone_hasVectorRelativeDegreeOn g) planarDroneAlpha
        (fun i ↦ by fin_cases i <;> norm_num [planarDroneAlpha])
        ![zMin, θMin] ![zMax, θMax] (fun i ↦ by fin_cases i <;> simp [hz, hθ])
        (gramDecouplingMatrix (planarDroneSys g) planarDroneOutput planarDroneRelDeg)
        (fun _ hz' ↦ gramDecouplingMatrix_posDef (planarDroneSys g) planarDroneOutput
          planarDroneRelDeg
          (det_decouplingMatrix_isUnit (planarDrone_hasVectorRelativeDegreeOn g) hz'))
        kd x =
      multiECBFClosedFormController (planarDroneSys g) planarDroneOutput planarDroneRelDeg
        (fun i ↦ by fin_cases i <;> decide) planarDroneAlpha
        ![zMin, θMin] ![zMax, θMax] kd x :=
  multiECBFQPController_eq_closedForm (planarDroneSys g) planarDroneOutput planarDroneRelDeg
    (fun i ↦ by fin_cases i <;> decide) (planarDrone_hasVectorRelativeDegreeOn g)
    planarDroneAlpha (fun i ↦ by fin_cases i <;> norm_num [planarDroneAlpha])
    ![zMin, θMin] ![zMax, θMax] (fun i ↦ by fin_cases i <;> simp [hz, hθ]) kd hx

private lemma locallyLipschitzOn_of_contDiff_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {s : Set E} (hf : ContDiff ℝ 1 f) :
    LocallyLipschitzOn s f := by
  intro x₀ _
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hnorm_cont : ContinuousAt (fun x ↦ ‖fderiv ℝ f x‖₊) x₀ :=
    ((hf.continuous_fderiv one_ne_zero).continuousAt).nnNorm
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hnorm_cont 1 zero_lt_one
  refine ⟨‖fderiv ℝ f x₀‖₊ + 1, Metric.ball x₀ r,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hr_pos), ?_⟩
  refine (convex_ball x₀ r).lipschitzOnWith_of_nnNorm_fderivWithin_le
    hf_diff.differentiableOn fun x hx ↦ ?_
  rw [(hf_diff x).fderivWithin (Metric.isOpen_ball.uniqueDiffOn x hx)]
  have hd := hr_ball hx
  rw [NNReal.dist_eq] at hd
  have hsub : (‖fderiv ℝ f x‖₊ : ℝ) - (‖fderiv ℝ f x₀‖₊ : ℝ) < 1 := lt_of_abs_lt hd
  exact_mod_cast (show (‖fderiv ℝ f x‖₊ : ℝ) ≤ (‖fderiv ℝ f x₀‖₊ : ℝ) + 1 by linarith)

/-- **Planar Drone Local Lipschitz Continuity (`main.tex:556`, Lemma 3)**:
With $G(\mathbf{x}) = B(\mathbf{x})^\top B(\mathbf{x})$ and any locally Lipschitz nominal
controller $k_{\mathrm{d}}$ on $E$, the planar drone multi-ECBF QP controller is locally
Lipschitz continuous on $E = \mathbb{R}^2 \times (-\pi/2, \pi/2) \times \mathbb{R}^3$. -/
theorem planarDrone_locallyLipschitzOn (g zMin zMax θMin θMax : ℝ)
    (hz : zMin < zMax) (hθ : θMin < θMax)
    (kd : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 2))
    (hkd : LocallyLipschitzOn planarDroneDomain kd) :
    LocallyLipschitzOn planarDroneDomain
      (multiECBFQPController (planarDroneSys g) planarDroneOutput planarDroneRelDeg
        (fun i ↦ by fin_cases i <;> decide) planarDroneDomain
        (planarDrone_hasVectorRelativeDegreeOn g) planarDroneAlpha
        (fun i ↦ by fin_cases i <;> norm_num [planarDroneAlpha])
        ![zMin, θMin] ![zMax, θMax] (fun i ↦ by fin_cases i <;> simp [hz, hθ])
        (gramDecouplingMatrix (planarDroneSys g) planarDroneOutput planarDroneRelDeg)
        (fun _ hz' ↦ gramDecouplingMatrix_posDef (planarDroneSys g) planarDroneOutput
          planarDroneRelDeg
          (det_decouplingMatrix_isUnit (planarDrone_hasVectorRelativeDegreeOn g) hz'))
        kd) := by
  let toE : (Fin 6 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 6) :=
    (WithLp.linearEquiv 2 ℝ (Fin 6 → ℝ)).symm.toContinuousLinearMap
  let p2coord : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 6)
  have hp2_cd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 6) ↦ x.ofLp 2) :=
    p2coord.contDiff.of_le le_top
  have hcos_cd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 6) ↦ Real.cos (x.ofLp 2)) :=
    (Real.contDiff_cos (n := 1)).comp hp2_cd
  have hsin_cd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 6) ↦ Real.sin (x.ofLp 2)) :=
    (Real.contDiff_sin (n := 1)).comp hp2_cd
  have hg_cd : ∀ l : Fin 2, ContDiff ℝ 1 ((planarDroneSys g).controlCol l) := by
    intro l
    have hpi : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 6) ↦
        fun j : Fin 6 ↦ ((planarDroneSys g).controlCol l x).ofLp j) := by
      refine contDiff_pi.mpr fun j ↦ ?_
      fin_cases l <;> fin_cases j
      · simpa [ControlAffineSystem.controlCol_apply, planarDroneSys] using
          (contDiff_const : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 6) ↦ (0 : ℝ)))
      · simpa [ControlAffineSystem.controlCol_apply, planarDroneSys] using
          (contDiff_const : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 6) ↦ (0 : ℝ)))
      · simpa [ControlAffineSystem.controlCol_apply, planarDroneSys] using
          (contDiff_const : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 6) ↦ (0 : ℝ)))
      · simpa [ControlAffineSystem.controlCol_apply, planarDroneSys] using hsin_cd.neg
      · simpa [ControlAffineSystem.controlCol_apply, planarDroneSys] using hcos_cd
      · simpa [ControlAffineSystem.controlCol_apply, planarDroneSys] using
          (contDiff_const : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 6) ↦ (0 : ℝ)))
      · simpa [ControlAffineSystem.controlCol_apply, planarDroneSys] using
          (contDiff_const : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 6) ↦ (0 : ℝ)))
      · simpa [ControlAffineSystem.controlCol_apply, planarDroneSys] using
          (contDiff_const : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 6) ↦ (0 : ℝ)))
      · simpa [ControlAffineSystem.controlCol_apply, planarDroneSys] using
          (contDiff_const : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 6) ↦ (0 : ℝ)))
      · simpa [ControlAffineSystem.controlCol_apply, planarDroneSys] using
          (contDiff_const : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 6) ↦ (0 : ℝ)))
      · simpa [ControlAffineSystem.controlCol_apply, planarDroneSys] using
          (contDiff_const : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 6) ↦ (0 : ℝ)))
      · simpa [ControlAffineSystem.controlCol_apply, planarDroneSys] using
          (contDiff_const : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 6) ↦ (1 : ℝ)))
    exact (toE.contDiff.of_le le_top).comp hpi
  let toMat : (Fin 2 → Fin 2 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hG_cd : ContDiff ℝ 1
      (gramDecouplingMatrix (planarDroneSys g) planarDroneOutput planarDroneRelDeg) := by
    have hG_eq : gramDecouplingMatrix (planarDroneSys g) planarDroneOutput planarDroneRelDeg =
        fun x : EuclideanSpace ℝ (Fin 6) ↦
          toMat fun i j : Fin 2 ↦
            ((planarDroneDecouplingMatrix (x.ofLp 2))ᵀ *
              planarDroneDecouplingMatrix (x.ofLp 2)) i j := by
      ext x i j
      rw [gramDecouplingMatrix_def, planarDroneDecouplingMatrix_eq]
      rfl
    rw [hG_eq]
    refine (toMat.contDiff.of_le le_top).comp
      (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_)
    fin_cases i <;> fin_cases j
    · simpa [planarDroneDecouplingMatrix, Matrix.mul_apply, Fin.sum_univ_two, sq] using
        hcos_cd.mul hcos_cd
    · simpa [planarDroneDecouplingMatrix, Matrix.mul_apply, Fin.sum_univ_two] using
        (contDiff_const : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 6) ↦ (0 : ℝ)))
    · simpa [planarDroneDecouplingMatrix, Matrix.mul_apply, Fin.sum_univ_two] using
        (contDiff_const : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 6) ↦ (0 : ℝ)))
    · simpa [planarDroneDecouplingMatrix, Matrix.mul_apply, Fin.sum_univ_two] using
        (contDiff_const : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 6) ↦ (1 : ℝ)))
  exact locallyLipschitzOn_multiECBFQPController (planarDroneSys g) planarDroneOutput
    planarDroneRelDeg (fun i ↦ by fin_cases i <;> decide) isOpen_planarDroneDomain
    (planarDrone_hasVectorRelativeDegreeOn g) planarDroneAlpha
    (fun i ↦ by fin_cases i <;> norm_num [planarDroneAlpha])
    ![zMin, θMin] ![zMax, θMax] (fun i ↦ by fin_cases i <;> simp [hz, hθ])
    (fun _ hz' ↦ gramDecouplingMatrix_posDef (planarDroneSys g) planarDroneOutput
      planarDroneRelDeg
      (det_decouplingMatrix_isUnit (planarDrone_hasVectorRelativeDegreeOn g) hz'))
    (locallyLipschitzOn_of_contDiff_one hG_cd) hkd
    (fun i ↦ (planarDrone_f_contDiff (planarDroneRelDeg i) g).contDiffOn)
    (fun l ↦ (hg_cd l).contDiffOn)
    (fun i ↦ by
      let p1 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 6)
      let p2 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 6)
      fin_cases i
      · exact (p1.contDiff.of_le le_top).contDiffOn
      · exact (p2.contDiff.of_le le_top).contDiffOn)

/-- **Joint Non-Vacuity Witness for Theorems 2 and 3 and Lemma 3**:
Constructs an explicit equilibrium hover state $\mathbf{x}_0 = 0 \in \mathbb{R}^6$ and concrete
bounds $z \in [-1, 1]$, $\theta \in [-\pi/4, \pi/4]$, proving that the safe set $\mathcal{S}$ is
nonempty ($\mathbf{x}_0 \in \mathcal{S}$), $\mathbf{x}_0 \in E$, all hypotheses of Theorems 2
and 3 and Lemma 3 hold simultaneously, the QP and closed-form controllers agree at $\mathbf{x}_0$,
and the QP controller is locally Lipschitz on $E$. -/
theorem planarDrone_joint_nonvacuity :
    let g : ℝ := 9.81
    let x₀ : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![0, 0, 0, 0, 0, 0]
    let yMin : Fin 2 → ℝ := ![-1, -(Real.pi / 4)]
    let yMax : Fin 2 → ℝ := ![1, Real.pi / 4]
    let kd : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![g, 0]
    x₀ ∈ multiECBFSafeSet (planarDroneSys g) planarDroneOutput planarDroneRelDeg
        planarDroneNu yMin yMax ∧
      x₀ ∈ planarDroneDomain ∧
      (gramDecouplingMatrix (planarDroneSys g) planarDroneOutput planarDroneRelDeg x₀).PosDef ∧
      multiECBFQPController (planarDroneSys g) planarDroneOutput planarDroneRelDeg
          (fun i ↦ by fin_cases i <;> decide) planarDroneDomain
          (planarDrone_hasVectorRelativeDegreeOn g) planarDroneAlpha
          (fun i ↦ by fin_cases i <;> norm_num [planarDroneAlpha])
          yMin yMax (fun i ↦ by fin_cases i <;> norm_num [yMin, yMax]; positivity)
          (gramDecouplingMatrix (planarDroneSys g) planarDroneOutput planarDroneRelDeg)
          (fun _ hz' ↦ gramDecouplingMatrix_posDef (planarDroneSys g) planarDroneOutput
            planarDroneRelDeg
            (det_decouplingMatrix_isUnit (planarDrone_hasVectorRelativeDegreeOn g) hz'))
          kd x₀ =
        multiECBFClosedFormController (planarDroneSys g) planarDroneOutput planarDroneRelDeg
          (fun i ↦ by fin_cases i <;> decide) planarDroneAlpha yMin yMax kd x₀ ∧
      LocallyLipschitzOn planarDroneDomain
        (multiECBFQPController (planarDroneSys g) planarDroneOutput planarDroneRelDeg
          (fun i ↦ by fin_cases i <;> decide) planarDroneDomain
          (planarDrone_hasVectorRelativeDegreeOn g) planarDroneAlpha
          (fun i ↦ by fin_cases i <;> norm_num [planarDroneAlpha])
          yMin yMax (fun i ↦ by fin_cases i <;> norm_num [yMin, yMax]; positivity)
          (gramDecouplingMatrix (planarDroneSys g) planarDroneOutput planarDroneRelDeg)
          (fun _ hz' ↦ gramDecouplingMatrix_posDef (planarDroneSys g) planarDroneOutput
            planarDroneRelDeg
            (det_decouplingMatrix_isUnit (planarDrone_hasVectorRelativeDegreeOn g) hz'))
          kd) := by
  intro g x₀ yMin yMax kd
  have hx₀_dom : x₀ ∈ planarDroneDomain :=
    ⟨by simp [x₀]; linarith [Real.pi_pos], by simp [x₀]; linarith [Real.pi_pos]⟩
  have hL1_0 : ∀ z : EuclideanSpace ℝ (Fin 6),
      iteratedLieDeriv (planarDroneSys g).f 1 (fun w ↦ (planarDroneOutput w).ofLp 0) z =
        z.ofLp 4 := fun z ↦ by
    simp only [iteratedLieDeriv_one, planarDroneOutput, Matrix.cons_val_zero]
    rw [lieDeriv_euclidCoord]
    rfl
  have hL1_1 : ∀ z : EuclideanSpace ℝ (Fin 6),
      iteratedLieDeriv (planarDroneSys g).f 1 (fun w ↦ (planarDroneOutput w).ofLp 1) z =
        z.ofLp 5 := fun z ↦ by
    simp only [iteratedLieDeriv_one, planarDroneOutput, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [lieDeriv_euclidCoord]
    rfl
  have hpsi1_low : ∀ i : Fin 2,
      ecbfPsi (planarDroneSys g).f (planarDroneRelDeg i) (planarDroneNu i)
        (lowerOutputBarrier planarDroneOutput yMin i) 1 x₀ =
      iteratedLieDeriv (planarDroneSys g).f 1 (fun w ↦ (planarDroneOutput w).ofLp i) x₀ +
        ((planarDroneOutput x₀).ofLp i - yMin i) := by
    intro i
    rw [ecbfPsi_succ_of_lt _ _ _ _ (by fin_cases i <;> decide)]
    have hld : lieDeriv (planarDroneSys g).f (lowerOutputBarrier planarDroneOutput yMin i) x₀ =
        iteratedLieDeriv (planarDroneSys g).f 1 (fun w ↦ (planarDroneOutput w).ofLp i) x₀ := by
      rw [lowerOutputBarrier_eq]
      exact congrFun (iteratedLieDeriv_sub_const (planarDroneSys g).f
        (fun w ↦ (planarDroneOutput w).ofLp i) (yMin i) 1 Nat.zero_lt_one) x₀
    simp only [ecbfPsi_zero, planarDroneNu, hld, lowerOutputBarrier_apply]
    ring
  have hpsi1_up : ∀ i : Fin 2,
      ecbfPsi (planarDroneSys g).f (planarDroneRelDeg i) (planarDroneNu i)
        (upperOutputBarrier planarDroneOutput yMax i) 1 x₀ =
      -iteratedLieDeriv (planarDroneSys g).f 1 (fun w ↦ (planarDroneOutput w).ofLp i) x₀ +
        (yMax i - (planarDroneOutput x₀).ofLp i) := by
    intro i
    rw [ecbfPsi_succ_of_lt _ _ _ _ (by fin_cases i <;> decide)]
    have hld : lieDeriv (planarDroneSys g).f (upperOutputBarrier planarDroneOutput yMax i) x₀ =
        -iteratedLieDeriv (planarDroneSys g).f 1 (fun w ↦ (planarDroneOutput w).ofLp i) x₀ := by
      rw [upperOutputBarrier_eq]
      exact congrFun (iteratedLieDeriv_const_sub (planarDroneSys g).f
        (fun w ↦ (planarDroneOutput w).ofLp i) (yMax i) 1 Nat.zero_lt_one) x₀
    simp only [ecbfPsi_zero, planarDroneNu, hld, upperOutputBarrier_apply]
    ring
  have hx₀_safe : x₀ ∈ multiECBFSafeSet (planarDroneSys g) planarDroneOutput planarDroneRelDeg
      planarDroneNu yMin yMax := by
    rw [mem_multiECBFSafeSet_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [mem_ecbfSafeSet_iff]
      intro k
      fin_cases i <;> fin_cases k
      · simp [ecbfPsi_zero, lowerOutputBarrier_apply, planarDroneOutput, x₀, yMin]
      · change 0 ≤ ecbfPsi (planarDroneSys g).f (planarDroneRelDeg 0) (planarDroneNu 0)
          (lowerOutputBarrier planarDroneOutput yMin 0) 1 x₀
        rw [hpsi1_low 0, hL1_0]
        simp [planarDroneOutput, x₀, yMin]
      · simp [ecbfPsi_zero, lowerOutputBarrier_apply, planarDroneOutput, x₀, yMin]
        linarith [Real.pi_pos]
      · change 0 ≤ ecbfPsi (planarDroneSys g).f (planarDroneRelDeg 1) (planarDroneNu 1)
          (lowerOutputBarrier planarDroneOutput yMin 1) 1 x₀
        rw [hpsi1_low 1, hL1_1]
        simp [planarDroneOutput, x₀, yMin]
        linarith [Real.pi_pos]
    · rw [mem_ecbfSafeSet_iff]
      intro k
      fin_cases i <;> fin_cases k
      · simp [ecbfPsi_zero, upperOutputBarrier_apply, planarDroneOutput, x₀, yMax]
      · change 0 ≤ ecbfPsi (planarDroneSys g).f (planarDroneRelDeg 0) (planarDroneNu 0)
          (upperOutputBarrier planarDroneOutput yMax 0) 1 x₀
        rw [hpsi1_up 0, hL1_0]
        simp [planarDroneOutput, x₀, yMax]
      · simp [ecbfPsi_zero, upperOutputBarrier_apply, planarDroneOutput, x₀, yMax]
        linarith [Real.pi_pos]
      · change 0 ≤ ecbfPsi (planarDroneSys g).f (planarDroneRelDeg 1) (planarDroneNu 1)
          (upperOutputBarrier planarDroneOutput yMax 1) 1 x₀
        rw [hpsi1_up 1, hL1_1]
        simp [planarDroneOutput, x₀, yMax]
        linarith [Real.pi_pos]
  have hG_pd := gramDecouplingMatrix_posDef (planarDroneSys g) planarDroneOutput
    planarDroneRelDeg
    (det_decouplingMatrix_isUnit (planarDrone_hasVectorRelativeDegreeOn g) hx₀_dom)
  refine ⟨hx₀_safe, hx₀_dom, hG_pd, ?_, ?_⟩
  · exact planarDrone_closedForm_soln g (-1) 1 (-(Real.pi / 4)) (Real.pi / 4)
      (by norm_num) (by linarith [Real.pi_pos]) kd hx₀_dom
  · exact planarDrone_locallyLipschitzOn g (-1) 1 (-(Real.pi / 4)) (Real.pi / 4)
      (by norm_num) (by linarith [Real.pi_pos]) kd
      (locallyLipschitzOn_of_contDiff_one contDiff_const)

end PlanarDrone

/-! ### 2. Reduced-Order Double-Integrator Model (Section 5.2, Eq. (45)) -/

section DoubleIntegratorRoM

/-- Two-dimensional double-integrator reduced-order model (Eq. (45), `main.tex:579-588`) with
state $\mathbf{z} = (x, z, \dot{x}, \dot{z}) \in \mathbb{R}^4$ and acceleration input
$\mathbf{v} \in \mathbb{R}^2$. -/
noncomputable def doubleIntegratorSys (g : ℝ) : ControlAffineSystem 4 2 where
  f z := WithLp.toLp 2 ![z.ofLp 2, z.ofLp 3, 0, -g]
  g _ := !![0, 0; 0, 0; 1, 0; 0, 1]

theorem doubleIntegratorSys_def (g : ℝ) :
    doubleIntegratorSys g =
      { f := fun z ↦ WithLp.toLp 2 ![z.ofLp 2, z.ofLp 3, 0, -g]
        g := fun _ ↦ !![0, 0; 0, 0; 1, 0; 0, 1] } := by rfl

/-- Position output $y(\mathbf{z}) = (x, z) \in \mathbb{R}^2$ of the double integrator
(`main.tex:589`). -/
noncomputable def doubleIntegratorOutput (z : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1]

theorem doubleIntegratorOutput_def (z : EuclideanSpace ℝ (Fin 4)) :
    doubleIntegratorOutput z = WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1] := by rfl

/-- Vector relative degree $r = (2, 2)$ of the double-integrator position output
(`main.tex:589`). -/
@[expose] def doubleIntegratorRelDeg : Fin 2 → ℕ := ![2, 2]

/-- The decoupling matrix of the double integrator equals $I_2$ everywhere on $\mathbb{R}^4$. -/
theorem doubleIntegrator_decouplingMatrix_eq_one (g : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    decouplingMatrix (doubleIntegratorSys g) doubleIntegratorOutput doubleIntegratorRelDeg z =
      1 := by
  ext i j
  have hL1_0 : ∀ w : EuclideanSpace ℝ (Fin 4),
      iteratedLieDeriv (doubleIntegratorSys g).f 1 (fun u ↦ (doubleIntegratorOutput u).ofLp 0) w =
        w.ofLp 2 := fun w ↦ by
    simp only [iteratedLieDeriv_one, doubleIntegratorOutput, Matrix.cons_val_zero]
    rw [lieDeriv_euclidCoord]
    rfl
  have hL1_1 : ∀ w : EuclideanSpace ℝ (Fin 4),
      iteratedLieDeriv (doubleIntegratorSys g).f 1 (fun u ↦ (doubleIntegratorOutput u).ofLp 1) w =
        w.ofLp 3 := fun w ↦ by
    simp only [iteratedLieDeriv_one, doubleIntegratorOutput, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [lieDeriv_euclidCoord]
    rfl
  fin_cases i <;> fin_cases j
  · change lieDeriv ((doubleIntegratorSys g).controlCol 0)
        (iteratedLieDeriv (doubleIntegratorSys g).f 1
          (fun u ↦ (doubleIntegratorOutput u).ofLp 0)) z = 1
    rw [funext hL1_0, lieDeriv_euclidCoord]
    simp [ControlAffineSystem.controlCol_apply, doubleIntegratorSys]
  · change lieDeriv ((doubleIntegratorSys g).controlCol 1)
        (iteratedLieDeriv (doubleIntegratorSys g).f 1
          (fun u ↦ (doubleIntegratorOutput u).ofLp 0)) z = 0
    rw [funext hL1_0, lieDeriv_euclidCoord]
    simp [ControlAffineSystem.controlCol_apply, doubleIntegratorSys]
  · change lieDeriv ((doubleIntegratorSys g).controlCol 0)
        (iteratedLieDeriv (doubleIntegratorSys g).f 1
          (fun u ↦ (doubleIntegratorOutput u).ofLp 1)) z = 0
    rw [funext hL1_1, lieDeriv_euclidCoord]
    simp [ControlAffineSystem.controlCol_apply, doubleIntegratorSys]
  · change lieDeriv ((doubleIntegratorSys g).controlCol 1)
        (iteratedLieDeriv (doubleIntegratorSys g).f 1
          (fun u ↦ (doubleIntegratorOutput u).ofLp 1)) z = 1
    rw [funext hL1_1, lieDeriv_euclidCoord]
    simp [ControlAffineSystem.controlCol_apply, doubleIntegratorSys]

/-- The double-integrator output $y(\mathbf{z}) = (x, z)$ has global vector relative degree
$r = (2, 2)$ on $\mathbb{R}^4$ (`main.tex:589`). -/
theorem doubleIntegrator_hasVectorRelativeDegreeOn_univ (g : ℝ) :
    HasVectorRelativeDegreeOn (doubleIntegratorSys g) doubleIntegratorOutput
      doubleIntegratorRelDeg univ := by
  refine ⟨fun i ↦ by fin_cases i <;> decide, ?_, ?_⟩
  · intro i l j hj z _
    have hj0 : j = 0 := by
      fin_cases i <;> simp [doubleIntegratorRelDeg] at hj <;> omega
    subst hj0
    fin_cases i <;> fin_cases l
    · change lieDeriv ((doubleIntegratorSys g).controlCol 0)
          (fun w : EuclideanSpace ℝ (Fin 4) ↦ w.ofLp 0) z = 0
      rw [lieDeriv_euclidCoord]
      simp [ControlAffineSystem.controlCol_apply, doubleIntegratorSys]
    · change lieDeriv ((doubleIntegratorSys g).controlCol 1)
          (fun w : EuclideanSpace ℝ (Fin 4) ↦ w.ofLp 0) z = 0
      rw [lieDeriv_euclidCoord]
      simp [ControlAffineSystem.controlCol_apply, doubleIntegratorSys]
    · change lieDeriv ((doubleIntegratorSys g).controlCol 0)
          (fun w : EuclideanSpace ℝ (Fin 4) ↦ w.ofLp 1) z = 0
      rw [lieDeriv_euclidCoord]
      simp [ControlAffineSystem.controlCol_apply, doubleIntegratorSys]
    · change lieDeriv ((doubleIntegratorSys g).controlCol 1)
          (fun w : EuclideanSpace ℝ (Fin 4) ↦ w.ofLp 1) z = 0
      rw [lieDeriv_euclidCoord]
      simp [ControlAffineSystem.controlCol_apply, doubleIntegratorSys]
  · intro z _
    rw [Matrix.isUnit_iff_isUnit_det]
    change IsUnit
      (decouplingMatrix (doubleIntegratorSys g) doubleIntegratorOutput doubleIntegratorRelDeg z).det
    rw [doubleIntegrator_decouplingMatrix_eq_one, Matrix.det_one]
    exact isUnit_one

/-- Smoothness of the double-integrator drift vector field. -/
theorem doubleIntegrator_f_contDiff (k : ℕ) (g : ℝ) :
    ContDiff ℝ k (doubleIntegratorSys g).f := by
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ WithLp.toLp 2 ![z.ofLp 2, z.ofLp 3, 0, 0]
        map_add' := fun a b ↦ by
          ext j
          fin_cases j <;> simp
        map_smul' := fun c a ↦ by
          ext j
          fin_cases j <;> simp }
  have heq : (doubleIntegratorSys g).f = fun z ↦ L z + WithLp.toLp 2 ![0, 0, 0, -g] := by
    ext z j
    fin_cases j <;> simp [doubleIntegratorSys, L]
  rw [heq]
  exact (L.contDiff.add contDiff_const).of_le le_top

/-- **Double-Integrator RoM Closed-Form Safety Filter (`main.tex:593`)**:
With $G(\mathbf{z}) = B(\mathbf{z})^\top B(\mathbf{z}) = I_2$, the RoM multi-ECBF QP controller
coincides globally on $\mathbb{R}^4$ with `multiECBFClosedFormController`. -/
theorem doubleIntegrator_closedForm_soln (g xMin xMax zMin zMax : ℝ)
    (hx : xMin < xMax) (hz : zMin < zMax)
    (kd : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 4)) :
    multiECBFQPController (doubleIntegratorSys g) doubleIntegratorOutput doubleIntegratorRelDeg
        (fun i ↦ by fin_cases i <;> decide) univ
        (doubleIntegrator_hasVectorRelativeDegreeOn_univ g) planarDroneAlpha
        (fun i ↦ by fin_cases i <;> norm_num [planarDroneAlpha])
        ![xMin, zMin] ![xMax, zMax] (fun i ↦ by fin_cases i <;> simp [hx, hz])
        (gramDecouplingMatrix (doubleIntegratorSys g) doubleIntegratorOutput
          doubleIntegratorRelDeg)
        (fun _ hw ↦ gramDecouplingMatrix_posDef (doubleIntegratorSys g) doubleIntegratorOutput
          doubleIntegratorRelDeg
          (det_decouplingMatrix_isUnit (doubleIntegrator_hasVectorRelativeDegreeOn_univ g) hw))
        kd z =
      multiECBFClosedFormController (doubleIntegratorSys g) doubleIntegratorOutput
        doubleIntegratorRelDeg (fun i ↦ by fin_cases i <;> decide) planarDroneAlpha
        ![xMin, zMin] ![xMax, zMax] kd z :=
  multiECBFQPController_eq_closedForm (doubleIntegratorSys g) doubleIntegratorOutput
    doubleIntegratorRelDeg (fun i ↦ by fin_cases i <;> decide)
    (doubleIntegrator_hasVectorRelativeDegreeOn_univ g)
    planarDroneAlpha (fun i ↦ by fin_cases i <;> norm_num [planarDroneAlpha])
    ![xMin, zMin] ![xMax, zMax] (fun i ↦ by fin_cases i <;> simp [hx, hz]) kd (mem_univ z)

/-- **Double-Integrator RoM Closed-Loop Safety (`main.tex:590-592`, Theorem 2)**:
For any positive-definite weight $G$ and nominal controller $k_{\mathrm{d}}$, the multi-ECBF QP
controller renders the double-integrator safe set forward invariant on $\mathbb{R}^4$. -/
theorem doubleIntegrator_safeSet_isForwardInvariant (g xMin xMax zMin zMax : ℝ)
    (hx : xMin < xMax) (hz : zMin < zMax)
    (G : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 2) (Fin 2) ℝ)
    (hG_pd : ∀ z : EuclideanSpace ℝ (Fin 4), (G z).PosDef)
    (kd : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2)) :
    IsForwardInvariant
      ((doubleIntegratorSys g).closedLoopField
        (multiECBFQPController (doubleIntegratorSys g) doubleIntegratorOutput
          doubleIntegratorRelDeg (fun i ↦ by fin_cases i <;> decide) univ
          (doubleIntegrator_hasVectorRelativeDegreeOn_univ g) planarDroneAlpha
          (fun i ↦ by fin_cases i <;> norm_num [planarDroneAlpha])
          ![xMin, zMin] ![xMax, zMax] (fun i ↦ by fin_cases i <;> simp [hx, hz])
          G (fun z _ ↦ hG_pd z) kd))
      (multiECBFSafeSet (doubleIntegratorSys g) doubleIntegratorOutput doubleIntegratorRelDeg
        planarDroneNu ![xMin, zMin] ![xMax, zMax]) :=
  multiECBF_safeSet_isForwardInvariantOn (doubleIntegratorSys g) doubleIntegratorOutput
    doubleIntegratorRelDeg (fun i ↦ by fin_cases i <;> decide) isOpen_univ
    (doubleIntegrator_hasVectorRelativeDegreeOn_univ g) planarDroneAlpha planarDroneNu
    planarDrone_ecbfGainPoly_eq
    (fun i ↦ by fin_cases i <;> norm_num [planarDroneAlpha])
    ![xMin, zMin] ![xMax, zMax] (fun i ↦ by fin_cases i <;> simp [hx, hz])
    (fun z _ ↦ hG_pd z) kd
    (fun i ↦ (doubleIntegrator_f_contDiff (doubleIntegratorRelDeg i) g).contDiffOn)
    (fun i ↦ by
      let p0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 4)
      let p1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 4)
      fin_cases i
      · exact (p0.contDiff.of_le le_top).contDiffOn
      · exact (p1.contDiff.of_le le_top).contDiffOn)

/-- **Double-Integrator RoM Output Box Invariance (`main.tex:590-592`)**:
Along every global forward closed-loop trajectory of the double integrator starting in
$\mathcal{S}$, the position output $y(\mathbf{z}(t)) = (x(t), z(t))$ satisfies
$x_{\min} \le x(t) \le x_{\max}$ and $z_{\min} \le z(t) \le z_{\max}$ for all $t \ge 0$. -/
theorem doubleIntegrator_output_box_invariant (g xMin xMax zMin zMax : ℝ)
    (hx : xMin < xMax) (hz : zMin < zMax)
    (G : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 2) (Fin 2) ℝ)
    (hG_pd : ∀ w : EuclideanSpace ℝ (Fin 4), (G w).PosDef)
    (kd : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2))
    {z₀ : EuclideanSpace ℝ (Fin 4)}
    (hz₀ : z₀ ∈ multiECBFSafeSet (doubleIntegratorSys g) doubleIntegratorOutput
      doubleIntegratorRelDeg planarDroneNu ![xMin, zMin] ![xMax, zMax])
    {z : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hz_sol : IsGlobalForwardODESol
      ((doubleIntegratorSys g).closedLoopField
        (multiECBFQPController (doubleIntegratorSys g) doubleIntegratorOutput
          doubleIntegratorRelDeg (fun i ↦ by fin_cases i <;> decide) univ
          (doubleIntegrator_hasVectorRelativeDegreeOn_univ g) planarDroneAlpha
          (fun i ↦ by fin_cases i <;> norm_num [planarDroneAlpha])
          ![xMin, zMin] ![xMax, zMax] (fun i ↦ by fin_cases i <;> simp [hx, hz])
          G (fun w _ ↦ hG_pd w) kd))
      univ z₀ z)
    {t : ℝ} (ht : 0 ≤ t) :
    (xMin ≤ (doubleIntegratorOutput (z t)).ofLp 0 ∧
      (doubleIntegratorOutput (z t)).ofLp 0 ≤ xMax) ∧
    (zMin ≤ (doubleIntegratorOutput (z t)).ofLp 1 ∧
      (doubleIntegratorOutput (z t)).ofLp 1 ≤ zMax) := by
  have hbox := multiECBF_output_box_invariant (doubleIntegratorSys g) doubleIntegratorOutput
    doubleIntegratorRelDeg (fun i ↦ by fin_cases i <;> decide) isOpen_univ
    (doubleIntegrator_hasVectorRelativeDegreeOn_univ g) planarDroneAlpha planarDroneNu
    planarDrone_ecbfGainPoly_eq (fun i ↦ by fin_cases i <;> norm_num [planarDroneAlpha])
    ![xMin, zMin] ![xMax, zMax] (fun i ↦ by fin_cases i <;> simp [hx, hz])
    (fun w _ ↦ hG_pd w) kd
    (fun i ↦ (doubleIntegrator_f_contDiff (doubleIntegratorRelDeg i) g).contDiffOn)
    (fun i ↦ by
      let p0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 4)
      let p1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 4)
      fin_cases i
      · exact (p0.contDiff.of_le le_top).contDiffOn
      · exact (p1.contDiff.of_le le_top).contDiffOn)
    hz₀ hz_sol ht
  exact ⟨by simpa using hbox 0, by simpa using hbox 1⟩

/-- Unit thrust direction vector $[-\sin\theta, \cos\theta]^\top \in \mathbb{R}^2$
(`main.tex:596-598`). -/
@[expose] noncomputable def droneThrustUnit (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

theorem droneThrustUnit_def (θ : ℝ) :
    droneThrustUnit θ = WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] := rfl

/-- $[-\sin\theta, \cos\theta]^\top$ has unit Euclidean norm for all $\theta \in \mathbb{R}$. -/
theorem droneThrustUnit_norm_eq_one (θ : ℝ) : ‖droneThrustUnit θ‖ = 1 := by
  have hsq : ‖droneThrustUnit θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [droneThrustUnit, Fin.sum_univ_two, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (droneThrustUnit θ)]

/-- Left pseudo-inverse thrust command $F = [-\sin\theta, \cos\theta]^\dagger k_{\mathbf{z}} =
-\sin\theta\, k_{\mathbf{z},1} + \cos\theta\, k_{\mathbf{z},2}$ (`main.tex:596-599`). -/
@[expose] noncomputable def flatnessThrustCmd (θ : ℝ) (kz : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -Real.sin θ * kz.ofLp 0 + Real.cos θ * kz.ofLp 1

theorem flatnessThrustCmd_eq_inner (θ : ℝ) (kz : EuclideanSpace ℝ (Fin 2)) :
    flatnessThrustCmd θ kz = ⟪droneThrustUnit θ, kz⟫ := by
  simp [flatnessThrustCmd, droneThrustUnit, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- **Left pseudo-inverse optimality (`main.tex:596-599`)**:
$F = [-\sin\theta, \cos\theta]^\dagger k_{\mathbf{z}}$ is the unique least-squares minimizer of
$\|F [-\sin\theta, \cos\theta]^\top - k_{\mathbf{z}}\|^2$ over $F \in \mathbb{R}$. -/
theorem flatnessThrustCmd_isLeastSquaresMin (θ : ℝ) (kz : EuclideanSpace ℝ (Fin 2)) (F : ℝ) :
    ‖flatnessThrustCmd θ kz • droneThrustUnit θ - kz‖ ^ 2 ≤
      ‖F • droneThrustUnit θ - kz‖ ^ 2 := by
  have hu : ‖droneThrustUnit θ‖ ^ 2 = 1 := by
    rw [droneThrustUnit_norm_eq_one, one_pow]
  have hF0 : ⟪droneThrustUnit θ, kz⟫ = flatnessThrustCmd θ kz :=
    (flatnessThrustCmd_eq_inner θ kz).symm
  have hexp : ∀ c : ℝ, ‖c • droneThrustUnit θ - kz‖ ^ 2 =
      (c - flatnessThrustCmd θ kz) ^ 2 + (‖kz‖ ^ 2 - flatnessThrustCmd θ kz ^ 2) := by
    intro c
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu, mul_one,
      real_inner_smul_left, hF0]
    ring
  rw [hexp (flatnessThrustCmd θ kz), hexp F]
  nlinarith [sq_nonneg (F - flatnessThrustCmd θ kz)]

/-- Differential-flatness desired pitch angle $\theta_{\mathrm{d}} = \mathrm{atan2}(
-k_{\mathbf{z},1}, k_{\mathbf{z},2}) = \arg(k_{\mathbf{z},2} - i k_{\mathbf{z},1})$ aligning
$[-\sin\theta_{\mathrm{d}}, \cos\theta_{\mathrm{d}}]^\top$ with $k_{\mathbf{z}} \ne 0$
(`main.tex:600`). -/
@[expose] noncomputable def flatnessDesiredAngle (kz : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg ((kz.ofLp 1 : ℂ) + ((-kz.ofLp 0 : ℝ) : ℂ) * Complex.I)

/-- **Differential-Flatness Acceleration Recovery (`main.tex:594-602`)**:
For any nonzero RoM acceleration command $k_{\mathbf{z}} \ne 0$, setting $\theta_{\mathrm{d}} =
\mathrm{atan2}(-k_{\mathbf{z},1}, k_{\mathbf{z},2})$ and $F = [-\sin\theta_{\mathrm{d}},
\cos\theta_{\mathrm{d}}]^\dagger k_{\mathbf{z}}$ yields $F = \|k_{\mathbf{z}}\|$ and exact
thrust alignment $F [-\sin\theta_{\mathrm{d}}, \cos\theta_{\mathrm{d}}]^\top = k_{\mathbf{z}}$. -/
theorem flatness_exact_acceleration_recovery {kz : EuclideanSpace ℝ (Fin 2)} (hkz : kz ≠ 0) :
    let θd := flatnessDesiredAngle kz
    let F := flatnessThrustCmd θd kz
    F = ‖kz‖ ∧ F • droneThrustUnit θd = kz := by
  intro θd F
  let w : ℂ := (kz.ofLp 1 : ℂ) + ((-kz.ofLp 0 : ℝ) : ℂ) * Complex.I
  have hw_re : w.re = kz.ofLp 1 := by simp [w]
  have hw_im : w.im = -kz.ofLp 0 := by simp [w]
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hkz
    ext i
    fin_cases i
    · change kz.ofLp 0 = 0
      have : w.im = 0 := by simp [hw0]
      linarith [hw_im]
    · change kz.ofLp 1 = 0
      have : w.re = 0 := by simp [hw0]
      linarith [hw_re]
  have hnorm_sq : ‖kz‖ ^ 2 = kz.ofLp 0 ^ 2 + kz.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  have hw_norm_sq : ‖w‖ ^ 2 = ‖kz‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hw_re, hw_im, hnorm_sq]
    ring
  have hw_norm : ‖w‖ = ‖kz‖ := by
    nlinarith [norm_nonneg w, norm_nonneg kz]
  have hnorm_pos : 0 < ‖kz‖ := norm_pos_iff.mpr hkz
  have hsin : Real.sin θd = -kz.ofLp 0 / ‖kz‖ := by
    change Real.sin (Complex.arg w) = _
    rw [Complex.sin_arg, hw_im, hw_norm]
  have hcos : Real.cos θd = kz.ofLp 1 / ‖kz‖ := by
    change Real.cos (Complex.arg w) = _
    rw [Complex.cos_arg hw_ne, hw_re, hw_norm]
  have hF_eq : F = ‖kz‖ := by
    dsimp [F, flatnessThrustCmd]
    rw [hsin, hcos]
    calc -(-kz.ofLp 0 / ‖kz‖) * kz.ofLp 0 + kz.ofLp 1 / ‖kz‖ * kz.ofLp 1
        = (kz.ofLp 0 ^ 2 + kz.ofLp 1 ^ 2) / ‖kz‖ := by ring
      _ = ‖kz‖ ^ 2 / ‖kz‖ := by rw [← hnorm_sq]
      _ = ‖kz‖ := by field_simp [hnorm_pos.ne']
  refine ⟨hF_eq, ?_⟩
  ext i
  rw [hF_eq]
  fin_cases i
  · change ‖kz‖ * (-Real.sin θd) = kz.ofLp 0
    rw [hsin]
    field_simp [hnorm_pos.ne']
  · change ‖kz‖ * Real.cos θd = kz.ofLp 1
    rw [hcos]
    field_simp [hnorm_pos.ne']

end DoubleIntegratorRoM

/-! ### 3. Additional Non-Vacuity Witness for Proposition 1 -/

section AdditionalWitnesses

/-- Scalar integrator $\dot{x} = u$ (`n = m = 1`) for ISS tracking witness. -/
@[expose] noncomputable def scalarTrackingSys : ControlAffineSystem 1 1 where
  f _ := 0
  g _ := !![1]

theorem scalarTrackingSys_f_apply (x : EuclideanSpace ℝ (Fin 1)) :
    scalarTrackingSys.f x = 0 := rfl

theorem scalarTrackingSys_g_apply (x : EuclideanSpace ℝ (Fin 1)) :
    scalarTrackingSys.g x = !![1] := rfl

/-- **Joint Non-Vacuity Witness for Proposition 1 (`iss_tracking_bound_of_compact_safeSet`)**:
On the scalar integrator $\dot{x} = u$ with output $y(x) = x$, safe box $\mathcal{S} = [1, 2]$,
desired trajectory $y_{\mathrm{d}}(t) \equiv 0$, quadratic Lyapunov function $V(x, t) = \|x\|^2$,
and nominal controller $k_{\mathrm{d}}(x, t) = -2x$, starting at $x_0 = 1 \in \mathcal{S}$
yields the equilibrium trajectory $x(t) \equiv 1$ with active nonzero safety-filter intervention
$k_{\mathrm{cbf}}(x(t), t) = 2$ and satisfies the exact Proposition 1 ISS bound. -/
theorem scalarTracking_iss_nonvacuity :
    let y : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let r : Fin 1 → ℕ := fun _ ↦ 1
    let hr : ∀ i : Fin 1, 0 < r i := fun _ ↦ Nat.zero_lt_one
    let α : ∀ i : Fin 1, Fin (r i) → ℝ := fun _ _ ↦ 1
    let ν : ∀ i : Fin 1, Fin (r i) → ℝ := fun _ _ ↦ -1
    let yMin : Fin 1 → ℝ := ![1]
    let yMax : Fin 1 → ℝ := ![2]
    let kd : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun z _ ↦ (-2 : ℝ) • z
    let yd : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let V : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ := fun p ↦ ‖p.1‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    x₀ ∈ multiECBFSafeSet scalarTrackingSys y r ν yMin yMax ∧
      IsCompact (multiECBFSafeSet scalarTrackingSys y r ν yMin yMax) ∧
      (∀ s : ℝ,
        multiECBFFilterTermTV scalarTrackingSys y r hr α yMin yMax kd x₀ s =
          WithLp.toLp 2 ![2]) ∧
      ∀ t : ℝ, 0 ≤ t →
        ‖trackingError y yd x₀ t‖ ≤
          trackingClassKL 1 1 (V (x₀, 0)) t +
            trackingGainBound 1 1 (1 / 4)
              (trajectoryFilterSupNorm
                (fun s ↦
                  multiECBFFilterTermTV scalarTrackingSys y r hr α yMin yMax kd x₀ s) t) := by
  intro y r hr α ν yMin yMax kd yd V x₀
  have hB_eq : ∀ z : EuclideanSpace ℝ (Fin 1),
      decouplingMatrix scalarTrackingSys y r z = !![1] := by
    intro z
    ext i j
    fin_cases i; fin_cases j
    change lieDeriv (scalarTrackingSys.controlCol 0)
      (iteratedLieDeriv scalarTrackingSys.f 0 (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0)) z = 1
    simp only [iteratedLieDeriv_zero]
    rw [lieDeriv_euclidCoord]
    simp [ControlAffineSystem.controlCol_apply, scalarTrackingSys]
  have hrel : HasVectorRelativeDegreeOn scalarTrackingSys y r univ := by
    rw [hasVectorRelativeDegreeOn_iff]
    refine ⟨hr, fun i j hj _ _ _ ↦ ?_, fun z _ ↦ ?_⟩
    · fin_cases i; simp [r] at hj
    · rw [hB_eq, Matrix.det_fin_one]
      simp
  have hpoly : ∀ i : Fin 1,
      ecbfGainPoly (r i) (α i) = ∏ j : Fin (r i), (Polynomial.X - Polynomial.C (ν i j)) := by
    intro i; fin_cases i
    change Polynomial.X ^ 1 + ∑ j : Fin 1, Polynomial.C (α 0 j) * Polynomial.X ^ j.1 =
      ∏ j : Fin 1, (Polynomial.X - Polynomial.C (ν 0 j))
    simp [α, ν, sub_eq_add_neg, add_comm]
  have hsafe_eq : multiECBFSafeSet scalarTrackingSys y r ν yMin yMax =
      {z : EuclideanSpace ℝ (Fin 1) | z.ofLp 0 ∈ Icc (1 : ℝ) 2} := by
    ext z
    rw [mem_multiECBFSafeSet_iff]
    dsimp only [r]
    simp [mem_ecbfSafeSet_iff, ecbfPsi_zero, lowerOutputBarrier_apply,
      upperOutputBarrier_apply, y, yMin, yMax]
  have hx₀_safe : x₀ ∈ multiECBFSafeSet scalarTrackingSys y r ν yMin yMax := by
    rw [hsafe_eq]
    simp [x₀]
  have hS_comp : IsCompact (multiECBFSafeSet scalarTrackingSys y r ν yMin yMax) := by
    rw [hsafe_eq]
    have hmap : {z : EuclideanSpace ℝ (Fin 1) | z.ofLp 0 ∈ Icc (1 : ℝ) 2} =
        (fun a : ℝ ↦ WithLp.toLp 2 ![a]) '' Icc (1 : ℝ) 2 := by
      ext z
      simp only [Set.mem_ofPred_eq, mem_image]
      constructor
      · intro hz
        refine ⟨z.ofLp 0, hz, ?_⟩
        ext i; fin_cases i; simp
      · rintro ⟨a, ha, rfl⟩
        simpa using ha
    rw [hmap]
    have hcont_emb : Continuous (fun a : ℝ ↦ WithLp.toLp 2 ![a]) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by fin_cases i; exact continuous_id)
    exact isCompact_Icc.image hcont_emb
  have hfilter : ∀ s : ℝ,
      multiECBFFilterTermTV scalarTrackingSys y r hr α yMin yMax kd x₀ s =
        WithLp.toLp 2 ![2] := by
    intro s
    ext i; fin_cases i
    simp only [multiECBFFilterTermTV_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, multiECBFDualLower_def, multiECBFDualUpper_def,
      multiECBFSlackLower_def, multiECBFSlackUpper_def, multiECBFDriftCoeff_def,
      gramDecouplingMatrix_def, decouplingRow_apply, hB_eq, r, α, yMin, yMax, y, kd, x₀,
      id_eq, Matrix.cons_val_zero, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp, sub_self,
      mul_zero, Nat.sub_self, iteratedLieDeriv_zero]
    have hL : iteratedLieDeriv scalarTrackingSys.f 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
        (WithLp.toLp 2 ![1]) = 0 := by
      rw [iteratedLieDeriv_one, lieDeriv_euclidCoord]
      rfl
    have hL0 : lieDeriv (scalarTrackingSys.controlCol 0)
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) (WithLp.toLp 2 ![1]) = 1 := by
      rw [lieDeriv_euclidCoord]
      simp [ControlAffineSystem.controlCol_apply, scalarTrackingSys]
    have hinv : (!![(1 : ℝ)]ᵀ * !![(1 : ℝ)])⁻¹ = !![(1 : ℝ)] := by
      have h1 : (!![(1 : ℝ)]ᵀ * !![(1 : ℝ)]) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply]
      rw [h1, inv_one]
      ext a b; fin_cases a; fin_cases b; simp
    rw [hL, hL0, hinv]
    simp only [Nat.add_one_sub_one, Finset.univ_eq_empty, Fin.isValue, iteratedLieDeriv_succ,
      one_mul, Finset.sum_empty, add_zero, mul_one, zero_add, neg_neg, Nat.ofNat_nonneg,
      sup_of_le_right, neg_zero, zero_sub, neg_sub, sub_neg_eq_add, neg_add_rev,
      Fin.zero_eta, Matrix.cons_mulVec, Matrix.cons_dotProduct, dotProduct_of_isEmpty,
      Matrix.empty_mulVec, Matrix.cons_val_fin_one]
    simp only [Matrix.vecHead, decouplingRow_apply, Nat.sub_self, iteratedLieDeriv_zero,
      id_eq, hL0]
    norm_num
  have hx_sol : IsTimeVaryingClosedLoopSol scalarTrackingSys y r hr
      α yMin yMax kd univ x₀ (fun _ ↦ x₀) := by
    refine ⟨rfl, fun _ _ ↦ mem_univ _, fun s _ ↦ ?_⟩
    have hu_zero : multiECBFClosedFormControllerTV scalarTrackingSys y r
        hr α yMin yMax kd x₀ s = 0 := by
      rw [multiECBFClosedFormControllerTV_eq_add, hfilter s]
      ext i; fin_cases i
      simp [kd, x₀]
    have hv_zero : scalarTrackingSys.vectorField x₀
        (multiECBFClosedFormControllerTV scalarTrackingSys y r
          hr α yMin yMax kd x₀ s) = 0 := by
      rw [hu_zero]
      ext i; fin_cases i
      simp [ControlAffineSystem.vectorField_def, scalarTrackingSys]
    rw [hv_zero]
    exact hasDerivWithinAt_const s (Ici (0 : ℝ)) x₀
  let dV : EuclideanSpace ℝ (Fin 1) × ℝ → (EuclideanSpace ℝ (Fin 1) × ℝ) →L[ℝ] ℝ :=
    fun p ↦ ((2 : ℝ) • innerSL ℝ p.1).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℝ)
  have hV_fderiv : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 1))), ∀ s : ℝ, 0 ≤ s →
      HasFDerivAt V (dV (z, s)) (z, s) := by
    intro z _ s _
    have hnorm : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ z) z := by
      rw [hasFDerivAt_iff_tendsto]
      have hdiff_id : ∀ w : EuclideanSpace ℝ (Fin 1),
          ‖w‖ ^ 2 - ‖z‖ ^ 2 - ((2 : ℝ) • innerSL ℝ z) (w - z) = ‖w - z‖ ^ 2 := by
        intro w
        have h1 : ‖w‖ ^ 2 = ‖(w - z) + z‖ ^ 2 := by rw [sub_add_cancel]
        rw [h1, norm_add_sq_real]
        simp [two_mul, real_inner_comm]
      have hbound : ∀ w : EuclideanSpace ℝ (Fin 1),
          ‖w - z‖⁻¹ * ‖‖w‖ ^ 2 - ‖z‖ ^ 2 - ((2 : ℝ) • innerSL ℝ z) (w - z)‖ ≤ ‖w - z‖ := by
        intro w
        rw [hdiff_id, Real.norm_of_nonneg (sq_nonneg _), sq]
        by_cases hwz : ‖w - z‖ = 0
        · simp [hwz]
        · rw [← mul_assoc, inv_mul_cancel₀ hwz, one_mul]
      refine squeeze_zero_norm ?_ (tendsto_iff_norm_sub_tendsto_zero.mp Filter.tendsto_id)
      intro w
      simpa [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] using hbound w
    exact hnorm.comp (z, s) (hasFDerivAt_fst (𝕜 := ℝ))
  have hV_diff : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 1))), ∀ s : ℝ, 0 ≤ s →
      DifferentiableAt ℝ V (z, s) :=
    fun z hz s hs ↦ (hV_fderiv z hz s hs).differentiableAt
  have hfderiv_eq : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 1))), ∀ s : ℝ, 0 ≤ s →
      fderiv ℝ V (z, s) = dV (z, s) :=
    fun z hz s hs ↦ (hV_fderiv z hz s hs).fderiv
  have hV_diss : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 1))), ∀ s : ℝ, 0 ≤ s →
      fderiv ℝ V (z, s) (scalarTrackingSys.vectorField z (kd z s), 1) ≤
        -1 * V (z, s) - (1 / 4) * ‖lyapunovControlGrad scalarTrackingSys V z s‖ ^ 2 := by
    intro z hz s hs
    have hfd := hfderiv_eq z hz s hs
    have hgrad_norm : ‖lyapunovControlGrad scalarTrackingSys V z s‖ ≤ 2 * |z.ofLp 0| := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hval : lyapunovControlGrad scalarTrackingSys V z s v =
          2 * (z.ofLp 0 * v.ofLp 0) := by
        rw [lyapunovControlGrad_apply, hfd]
        simp [dV, PiLp.inner_apply, scalarTrackingSys, dotProduct, mul_comm]
      have hv_abs : |v.ofLp 0| ≤ ‖v‖ := by
        rw [EuclideanSpace.norm_eq]
        simp [Real.sqrt_sq_eq_abs]
      rw [hval, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * (|z.ofLp 0| * |v.ofLp 0|)
          ≤ 2 * (|z.ofLp 0| * ‖v‖) := by gcongr
        _ = 2 * |z.ofLp 0| * ‖v‖ := by ring
    have hnorm_sq : ‖z‖ ^ 2 = z.ofLp 0 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    have hgrad_sq : ‖lyapunovControlGrad scalarTrackingSys V z s‖ ^ 2 ≤ 4 * z.ofLp 0 ^ 2 := by
      calc ‖lyapunovControlGrad scalarTrackingSys V z s‖ ^ 2
          ≤ (2 * |z.ofLp 0|) ^ 2 :=
            sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)])
        _ = 4 * z.ofLp 0 ^ 2 := by rw [mul_pow, sq_abs]; ring
    have hlhs : fderiv ℝ V (z, s) (scalarTrackingSys.vectorField z (kd z s), 1) =
        -4 * z.ofLp 0 ^ 2 := by
      rw [hfd]
      simp [dV, PiLp.inner_apply, ControlAffineSystem.vectorField_def,
        scalarTrackingSys, kd, dotProduct]
      ring
    rw [hlhs]
    dsimp only [V]
    rw [hnorm_sq]
    have hnonneg : 0 ≤ z.ofLp 0 ^ 2 := sq_nonneg _
    nlinarith
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hkd_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ kd p.1 p.2)
      (univ ×ˢ Ici (0 : ℝ)) :=
    ((-2 : ℝ) • ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).continuous.continuousOn
  have hg_const : ∀ l : Fin 1, ContDiffOn ℝ 1 (scalarTrackingSys.controlCol l) univ := by
    intro l
    have heq : scalarTrackingSys.controlCol l =
        fun _ : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![1] := by
      ext z i
      fin_cases l; fin_cases i
      simp [ControlAffineSystem.controlCol_apply, scalarTrackingSys]
    rw [heq]
    exact contDiffOn_const
  refine ⟨hx₀_safe, hS_comp, hfilter, fun t ht ↦ ?_⟩
  exact iss_tracking_bound_of_compact_safeSet scalarTrackingSys y r hr
    isOpen_univ hrel α ν hpoly (fun _ ↦ zero_lt_one) yMin yMax
    (fun i ↦ by fin_cases i; norm_num [yMin, yMax]) kd yd
    (fun _ ↦ contDiffOn_const)
    hg_const
    (fun i ↦ by fin_cases i; exact (proj0.contDiff.of_le le_top).contDiffOn)
    hkd_cont hS_comp (subset_univ _) hV_diff zero_lt_one zero_lt_one (by norm_num)
    (fun z _ s _ ↦ by simp [trackingError_def, y, yd, V]) hV_diss hx₀_safe hx_sol ht

private lemma isCompact_euclid_box {n : ℕ} (a b : Fin n → ℝ) :
    IsCompact {z : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, z.ofLp i ∈ Icc (a i) (b i)} := by
  rw [show {z : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, z.ofLp i ∈ Icc (a i) (b i)} =
      (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ''
        Set.pi univ (fun i ↦ Icc (a i) (b i)) from Set.ext fun z ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun hz ↦ ⟨z.ofLp, hz, rfl⟩, fun ⟨f, hf, hfz⟩ i ↦ hfz ▸ hf i⟩]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

private lemma hasFDerivAt_euclid_fst_norm_sq {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ ‖p.1‖ ^ 2)
      (((2 : ℝ) • innerSL ℝ z).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) (z, s) := by
  have hnorm : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ z) z := by
    rw [hasFDerivAt_iff_tendsto]
    refine squeeze_zero_norm (fun w ↦ ?_) (tendsto_iff_norm_sub_tendsto_zero.mp Filter.tendsto_id)
    have hd : ‖w‖ ^ 2 - ‖z‖ ^ 2 - ((2 : ℝ) • innerSL ℝ z) (w - z) = ‖w - z‖ ^ 2 := by
      rw [show ‖w‖ ^ 2 = ‖(w - z) + z‖ ^ 2 by rw [sub_add_cancel], norm_add_sq_real]
      simp [two_mul, real_inner_comm]
    rw [hd]; simp only [norm_mul, norm_inv, norm_norm, sq]
    by_cases hwz : ‖w - z‖ = 0
    · simp [hwz]
    · rw [← mul_assoc, inv_mul_cancel₀ hwz, one_mul]; exact le_rfl
  exact hnorm.comp (z, s) (hasFDerivAt_fst (𝕜 := ℝ))

/-- **MIMO Joint Non-Vacuity Witness for Proposition 1 (`iss_tracking_bound_of_compact_safeSet`
and `iss_tracking_bound_global_sup_of_compact_safeSet_of_bdd_kd`)**:
On $\dot{x} = u$ ($n = m = 2$), $y(x) = x$, $\mathcal{S} = [1, 2]^2$, $y_{\mathrm{d}} \equiv 0$,
$V(x, t) = \|x\|^2$, $k_{\mathrm{d}}(x, t) = -2x$ ($\|k_{\mathrm{d}}\| \le 4\sqrt{2} \le 6$),
$x_0 = (1, 1) \in \mathcal{S}$ gives $x(t) \equiv (1, 1)$, $k_{\mathrm{cbf}} = (2, 2)$,
and both ISS bounds. -/
theorem mimoTracking_iss_nonvacuity :
    let sys : ControlAffineSystem 2 2 := { f := fun _ ↦ 0, g := fun _ ↦ 1 }
    let y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let r : Fin 2 → ℕ := fun _ ↦ 1; let hr : ∀ i : Fin 2, 0 < r i := fun _ ↦ Nat.zero_lt_one
    let α : ∀ i : Fin 2, Fin (r i) → ℝ := fun _ _ ↦ 1
    let ν : ∀ i : Fin 2, Fin (r i) → ℝ := fun _ _ ↦ -1
    let yMin : Fin 2 → ℝ := ![1, 1]; let yMax : Fin 2 → ℝ := ![2, 2]
    let kd : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun z _ ↦ (-2 : ℝ) • z
    let yd : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let V : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ ‖p.1‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    HasVectorRelativeDegreeOn sys y r univ ∧
      (∀ i : Fin 2, ecbfGainPoly (r i) (α i) =
        ∏ j : Fin (r i), (Polynomial.X - Polynomial.C (ν i j))) ∧
      ((∀ i : Fin 2, ∀ j : Fin (r i), ν i j < 0) ∧
        (∀ i : Fin 2, 0 < α i ⟨0, hr i⟩) ∧ (∀ i : Fin 2, yMin i < yMax i)) ∧
      IsCompact (multiECBFSafeSet sys y r ν yMin yMax) ∧
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ kd p.1 p.2) (univ ×ˢ Ici (0 : ℝ)) ∧
      (∀ z ∈ multiECBFSafeSet sys y r ν yMin yMax, ∀ s : ℝ, 0 ≤ s → ‖kd z s‖ ≤ 6) ∧
      ((∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))), ∀ s : ℝ, 0 ≤ s →
          DifferentiableAt ℝ V (z, s)) ∧
        (∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))), ∀ s : ℝ, 0 ≤ s →
          1 * ‖trackingError y yd z s‖ ^ 2 ≤ V (z, s)) ∧
        (∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))), ∀ s : ℝ, 0 ≤ s →
          fderiv ℝ V (z, s) (sys.vectorField z (kd z s), 1) ≤
            -1 * V (z, s) - (1 / 4) * ‖lyapunovControlGrad sys V z s‖ ^ 2)) ∧
      x₀ ∈ multiECBFSafeSet sys y r ν yMin yMax ∧
      IsTimeVaryingClosedLoopSol sys y r hr α yMin yMax kd univ x₀ (fun _ ↦ x₀) ∧
      (∀ s : ℝ, multiECBFFilterTermTV sys y r hr α yMin yMax kd x₀ s = WithLp.toLp 2 ![2, 2]) ∧
      BddAbove (Set.range fun s : Ici (0 : ℝ) ↦
        ‖multiECBFFilterTermTV sys y r hr α yMin yMax kd x₀ s.1‖) ∧
      (∀ t : ℝ, 0 ≤ t → ‖trackingError y yd x₀ t‖ ≤ trackingClassKL 1 1 (V (x₀, 0)) t +
        trackingGainBound 1 1 (1 / 4) (trajectoryFilterSupNorm
          (fun s ↦ multiECBFFilterTermTV sys y r hr α yMin yMax kd x₀ s) t)) ∧
      (∀ t : ℝ, 0 ≤ t → ‖trackingError y yd x₀ t‖ ≤ trackingClassKL 1 1 (V (x₀, 0)) t +
        trackingGainBound 1 1 (1 / 4) (globalFilterSupNorm
          (fun s ↦ multiECBFFilterTermTV sys y r hr α yMin yMax kd x₀ s))) := by
  intro sys y r hr α ν yMin yMax kd yd V x₀
  have hB_eq : ∀ z : EuclideanSpace ℝ (Fin 2), decouplingMatrix sys y r z = 1 := fun z ↦ by
    ext i j; simp only [decouplingMatrix_apply, r, Nat.sub_self, iteratedLieDeriv_zero, y, id_eq]
    rw [lieDeriv_euclidCoord]; simp [ControlAffineSystem.controlCol_apply, sys]
  have hrel : HasVectorRelativeDegreeOn sys y r univ := by
    rw [hasVectorRelativeDegreeOn_iff]
    exact ⟨hr, fun i j hj _ _ _ ↦ by simp [r] at hj, fun z _ ↦ by rw [hB_eq, Matrix.det_one]; simp⟩
  have hpoly : ∀ i : Fin 2, ecbfGainPoly (r i) (α i) =
      ∏ j : Fin (r i), (Polynomial.X - Polynomial.C (ν i j)) := fun i ↦ by
    change Polynomial.X ^ 1 + ∑ j : Fin 1, Polynomial.C (α i j) * Polynomial.X ^ j.1 =
      ∏ j : Fin 1, (Polynomial.X - Polynomial.C (ν i j))
    simp [α, ν, sub_eq_add_neg, add_comm]
  have hparam : (∀ i : Fin 2, ∀ j : Fin (r i), ν i j < 0) ∧
      (∀ i : Fin 2, 0 < α i ⟨0, hr i⟩) ∧ (∀ i : Fin 2, yMin i < yMax i) :=
    ⟨fun _ _ ↦ by norm_num [ν], fun _ ↦ zero_lt_one,
      fun i ↦ by fin_cases i <;> norm_num [yMin, yMax]⟩
  have hsafe_eq : multiECBFSafeSet sys y r ν yMin yMax =
      {z : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, z.ofLp i ∈ Icc (1 : ℝ) 2} := by
    ext z; rw [mem_multiECBFSafeSet_iff, Fin.forall_fin_two, Fin.forall_fin_two]
    simp only [r, mem_ecbfSafeSet_iff, Fin.forall_fin_one, Fin.val_zero, ecbfPsi_zero,
      lowerOutputBarrier_apply, upperOutputBarrier_apply, y, id_eq, yMin, yMax,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_ofPred_eq,
      Fin.forall_fin_two, Set.mem_Icc, sub_nonneg]
    tauto
  have hS_comp : IsCompact (multiECBFSafeSet sys y r ν yMin yMax) :=
    hsafe_eq ▸ isCompact_euclid_box (fun _ ↦ 1) (fun _ ↦ 2)
  have hkd_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ kd p.1 p.2)
      (univ ×ˢ Ici (0 : ℝ)) :=
    ((-2 : ℝ) • ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).continuous.continuousOn
  have hMkd : ∀ z ∈ multiECBFSafeSet sys y r ν yMin yMax, ∀ s : ℝ, 0 ≤ s → ‖kd z s‖ ≤ 6 := by
    intro z hz s _; rw [hsafe_eq] at hz; refine le_of_sq_le_sq ?_ (by norm_num)
    have h0 := hz 0; have h1 := hz 1
    rw [show ‖kd z s‖ ^ 2 = 4 * (z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2) by
      rw [show kd z s = (-2 : ℝ) • z from rfl, norm_smul, Real.norm_eq_abs, mul_pow,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num]
    nlinarith [h0.1, h0.2, h1.1, h1.2]
  have hV_diff : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))), ∀ s : ℝ, 0 ≤ s →
      DifferentiableAt ℝ V (z, s) := fun z _ s _ ↦
    (hasFDerivAt_euclid_fst_norm_sq z s).differentiableAt
  have hV_lower : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))), ∀ s : ℝ, 0 ≤ s →
      1 * ‖trackingError y yd z s‖ ^ 2 ≤ V (z, s) :=
    fun _ _ _ _ ↦ by simp [trackingError_def, y, yd, V]
  have hV_diss : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))), ∀ s : ℝ, 0 ≤ s →
      fderiv ℝ V (z, s) (sys.vectorField z (kd z s), 1) ≤
        -1 * V (z, s) - (1 / 4) * ‖lyapunovControlGrad sys V z s‖ ^ 2 := fun z _ s _ ↦ by
    have hfd := (hasFDerivAt_euclid_fst_norm_sq z s).fderiv
    have hgrad : ‖lyapunovControlGrad sys V z s‖ = 2 * ‖z‖ := by
      rw [norm_lyapunovControlGrad_eq, show WithLp.toLp 2 (fun l : Fin 2 ↦
          fderiv ℝ V (z, s) (sys.controlCol l z, 0)) = (2 : ℝ) • z from by
        ext l; rw [hfd]
        fin_cases l <;> simp [PiLp.inner_apply, ControlAffineSystem.controlCol_apply, sys]]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hvf : sys.vectorField z (kd z s) = (-2 : ℝ) • z := by
      ext i; simp [ControlAffineSystem.vectorField_def, sys, kd]
    rw [show fderiv ℝ V (z, s) (sys.vectorField z (kd z s), 1) = -4 * ‖z‖ ^ 2 by
      rw [hfd, hvf]; simp [real_inner_smul_right]; ring, hgrad]
    dsimp only [V]; nlinarith [sq_nonneg ‖z‖]
  have hx₀_safe : x₀ ∈ multiECBFSafeSet sys y r ν yMin yMax := by
    rw [hsafe_eq]; intro i; fin_cases i <;> simp [x₀]
  have hfilter : ∀ s : ℝ,
      multiECBFFilterTermTV sys y r hr α yMin yMax kd x₀ s = WithLp.toLp 2 ![2, 2] := fun s ↦ by
    have hdrift : ∀ i : Fin 2, multiECBFDriftCoeff sys y r α x₀ i = 0 := fun i ↦ by
      rw [multiECBFDriftCoeff_def,
        Finset.sum_eq_zero (fun j _ ↦ False.elim (by simpa [r] using j.2)), add_zero]
      dsimp only [r, y, id_eq]; rw [iteratedLieDeriv_one, lieDeriv_euclidCoord]; simp [sys]
    have hinner : ∀ i : Fin 2, ⟪decouplingRow sys y r x₀ i, kd x₀ s⟫ = -2 := fun i ↦ by
      rw [inner_decouplingRow, hB_eq, Matrix.one_mulVec]; fin_cases i <;> simp [kd, x₀]
    have hdual : ∀ i : Fin 2, multiECBFDualLower sys y r hr α yMin (fun z ↦ kd z s) x₀ i -
        multiECBFDualUpper sys y r hr α yMax (fun z ↦ kd z s) x₀ i = 2 := fun i ↦ by
      rw [multiECBFDualLower_def, multiECBFDualUpper_def, multiECBFSlackLower_def,
        multiECBFSlackUpper_def, hdrift i, hinner i]
      fin_cases i <;> simp [y, yMin, yMax, α, x₀] <;> norm_num
    rw [multiECBFFilterTermTV_def]; ext l
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      gramDecouplingMatrix_def, hB_eq, Matrix.transpose_one, Matrix.one_mul, inv_one,
      Matrix.one_mulVec, decouplingRow_apply, ← decouplingMatrix_apply, hdual]
    fin_cases l <;> norm_num [Fin.sum_univ_two, Matrix.one_apply]
  have hx_sol : IsTimeVaryingClosedLoopSol sys y r hr α yMin yMax kd univ x₀ (fun _ ↦ x₀) :=
    ⟨rfl, fun _ _ ↦ mem_univ _, fun s _ ↦ by
      have hu0 : multiECBFClosedFormControllerTV sys y r hr α yMin yMax kd x₀ s = 0 := by
        rw [multiECBFClosedFormControllerTV_eq_add, hfilter s]; ext i; fin_cases i <;> simp [kd, x₀]
      rw [show sys.vectorField x₀ (multiECBFClosedFormControllerTV sys y r hr α yMin yMax kd x₀ s)
          = 0 by rw [hu0]; ext i; simp [ControlAffineSystem.vectorField_def, sys]]
      exact hasDerivWithinAt_const s (Ici (0 : ℝ)) x₀⟩
  have hg_cd : ∀ l : Fin 2, ContDiffOn ℝ 1 (sys.controlCol l) univ := fun l ↦
    (show sys.controlCol l = fun _ ↦ WithLp.toLp 2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) · l) by
      ext z i; simp [ControlAffineSystem.controlCol_apply, sys]) ▸ contDiffOn_const
  have hy_cd : ∀ i : Fin 2, ContDiffOn ℝ (r i + 1) (fun z ↦ (y z).ofLp i) univ := fun i ↦
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.of_le le_top).contDiffOn
  have hglob : ∀ t : ℝ, 0 ≤ t →
      BddAbove (Set.range fun s : Ici (0 : ℝ) ↦
        ‖multiECBFFilterTermTV sys y r hr α yMin yMax kd x₀ s.1‖) ∧
      ‖trackingError y yd x₀ t‖ ≤ trackingClassKL 1 1 (V (x₀, 0)) t + trackingGainBound 1 1 (1 / 4)
        (globalFilterSupNorm (fun s ↦ multiECBFFilterTermTV sys y r hr α yMin yMax kd x₀ s)) :=
    fun _ ht ↦ iss_tracking_bound_global_sup_of_compact_safeSet_of_bdd_kd sys y r hr
      isOpen_univ hrel α ν hpoly hparam.2.1 yMin yMax hparam.2.2 kd yd
      (fun _ ↦ contDiffOn_const) hg_cd hy_cd hS_comp (subset_univ _) hMkd hV_diff zero_lt_one
      zero_lt_one (by norm_num) hV_lower hV_diss hx₀_safe hx_sol ht
  refine ⟨hrel, hpoly, hparam, hS_comp, hkd_cont, hMkd, ⟨hV_diff, hV_lower, hV_diss⟩,
    hx₀_safe, hx_sol, hfilter, (hglob 0 le_rfl).1, fun t ht ↦ ?_, fun t ht ↦ (hglob t ht).2⟩
  exact iss_tracking_bound_of_compact_safeSet sys y r hr isOpen_univ hrel α ν hpoly
    hparam.2.1 yMin yMax hparam.2.2 kd yd (fun _ ↦ contDiffOn_const) hg_cd hy_cd hkd_cont hS_comp
    (subset_univ _) hV_diff zero_lt_one zero_lt_one (by norm_num) hV_lower hV_diss hx₀_safe
    hx_sol ht

private lemma mem_ecbfSafeSet_rel2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {r₀ : ℕ} (hr : r₀ = 2) {ν : Fin r₀ → ℝ} {h : E → ℝ} {x : E} :
    x ∈ ecbfSafeSet f r₀ ν h ↔ 0 ≤ h x ∧ 0 ≤ lieDeriv f h x - ν ⟨0, by omega⟩ * h x := by
  subst hr; rw [mem_ecbfSafeSet_iff, Fin.forall_fin_two]; simp only [Fin.val_zero, Fin.val_one,
    ecbfPsi_succ_of_lt _ _ _ _ (by decide : 0 < 2), ecbfPsi_zero]

private lemma mem_doubleIntegrator_safeSet_iff (g xMin xMax zMin zMax : ℝ)
    (w : EuclideanSpace ℝ (Fin 4)) :
    w ∈ multiECBFSafeSet (doubleIntegratorSys g) doubleIntegratorOutput doubleIntegratorRelDeg
        planarDroneNu ![xMin, zMin] ![xMax, zMax] ↔
      xMin ≤ w.ofLp 0 ∧ w.ofLp 0 ≤ xMax ∧ zMin ≤ w.ofLp 1 ∧ w.ofLp 1 ≤ zMax ∧
      0 ≤ w.ofLp 2 + (w.ofLp 0 - xMin) ∧ 0 ≤ -w.ofLp 2 + (xMax - w.ofLp 0) ∧
      0 ≤ w.ofLp 3 + (w.ofLp 1 - zMin) ∧ 0 ≤ -w.ofLp 3 + (zMax - w.ofLp 1) := by
  have hL1_0 : lieDeriv (doubleIntegratorSys g).f
      (fun z ↦ (doubleIntegratorOutput z).ofLp 0) w = w.ofLp 2 := by
    simp only [doubleIntegratorOutput, Matrix.cons_val_zero]; rw [lieDeriv_euclidCoord]; rfl
  have hL1_1 : lieDeriv (doubleIntegratorSys g).f
      (fun z ↦ (doubleIntegratorOutput z).ofLp 1) w = w.ofLp 3 := by
    simp only [doubleIntegratorOutput, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [lieDeriv_euclidCoord]; rfl
  have hld_low : ∀ i : Fin 2, lieDeriv (doubleIntegratorSys g).f
      (lowerOutputBarrier doubleIntegratorOutput ![xMin, zMin] i) w =
      lieDeriv (doubleIntegratorSys g).f (fun z ↦ (doubleIntegratorOutput z).ofLp i) w := fun i ↦ by
    rw [lowerOutputBarrier_eq]; simpa only [iteratedLieDeriv_one] using congrFun
      (iteratedLieDeriv_sub_const (doubleIntegratorSys g).f
        (fun z ↦ (doubleIntegratorOutput z).ofLp i) (![xMin, zMin] i) 1 Nat.zero_lt_one) w
  have hld_up : ∀ i : Fin 2, lieDeriv (doubleIntegratorSys g).f
      (upperOutputBarrier doubleIntegratorOutput ![xMax, zMax] i) w =
      -lieDeriv (doubleIntegratorSys g).f (fun z ↦ (doubleIntegratorOutput z).ofLp i) w :=
        fun i ↦ by
    rw [upperOutputBarrier_eq]; simpa only [iteratedLieDeriv_one, Pi.neg_apply] using congrFun
      (iteratedLieDeriv_const_sub (doubleIntegratorSys g).f
        (fun z ↦ (doubleIntegratorOutput z).ofLp i) (![xMax, zMax] i) 1 Nat.zero_lt_one) w
  change w ∈ multiECBFSafeSet (doubleIntegratorSys g) doubleIntegratorOutput planarDroneRelDeg
    planarDroneNu ![xMin, zMin] ![xMax, zMax] ↔ _
  rw [mem_multiECBFSafeSet_iff, Fin.forall_fin_two, Fin.forall_fin_two,
    mem_ecbfSafeSet_rel2 (rfl : planarDroneRelDeg 0 = 2),
    mem_ecbfSafeSet_rel2 (rfl : planarDroneRelDeg 1 = 2),
    mem_ecbfSafeSet_rel2 (rfl : planarDroneRelDeg 0 = 2),
    mem_ecbfSafeSet_rel2 (rfl : planarDroneRelDeg 1 = 2),
    hld_low 0, hld_low 1, hld_up 0, hld_up 1, hL1_0, hL1_1]
  simp only [planarDroneNu, lowerOutputBarrier_apply, upperOutputBarrier_apply,
    doubleIntegratorOutput, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨_, _, _, _, _, _, _, _⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- **Compactness of the Double-Integrator RoM Safe Set**:
For $x_{\min} < x_{\max}$ and $z_{\min} < z_{\max}$, the double-integrator safe set $\mathcal{S}$
with $\nu = (-1, -1)$ is closed in $\mathbb{R}^4$ and inside $[x_{\min}, x_{\max}] \times
[z_{\min}, z_{\max}] \times [\pm(x_{\max} - x_{\min})] \times [\pm(z_{\max} - z_{\min})]$. -/
theorem doubleIntegrator_safeSet_isCompact (g xMin xMax zMin zMax : ℝ)
    (_hx : xMin < xMax) (_hz : zMin < zMax) :
    IsCompact (multiECBFSafeSet (doubleIntegratorSys g) doubleIntegratorOutput
      doubleIntegratorRelDeg planarDroneNu ![xMin, zMin] ![xMax, zMax]) := by
  let S := multiECBFSafeSet (doubleIntegratorSys g) doubleIntegratorOutput
    doubleIntegratorRelDeg planarDroneNu ![xMin, zMin] ![xMax, zMax]
  let a : Fin 4 → ℝ := ![xMin, zMin, -(xMax - xMin), -(zMax - zMin)]
  let b : Fin 4 → ℝ := ![xMax, zMax, xMax - xMin, zMax - zMin]
  have hS_sub : S ⊆ {w : EuclideanSpace ℝ (Fin 4) | ∀ j, w.ofLp j ∈ Icc (a j) (b j)} := by
    intro w hw; rw [mem_doubleIntegrator_safeSet_iff] at hw
    rcases hw with ⟨hx0, hx1, hz0, hz1, hv0, hv1, hv2, hv3⟩
    intro j; fin_cases j <;> dsimp [a, b]
    exacts [⟨hx0, hx1⟩, ⟨hz0, hz1⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩]
  have hp : ∀ j : Fin 4, Continuous (fun w : EuclideanSpace ℝ (Fin 4) ↦ w.ofLp j) :=
    fun j ↦ (EuclideanSpace.proj j).continuous
  have hS_closed : IsClosed S := by
    rw [show S = {w | xMin ≤ w.ofLp 0} ∩ ({w | w.ofLp 0 ≤ xMax} ∩ ({w | zMin ≤ w.ofLp 1} ∩
        ({w | w.ofLp 1 ≤ zMax} ∩ ({w | 0 ≤ w.ofLp 2 + (w.ofLp 0 - xMin)} ∩
        ({w | 0 ≤ -w.ofLp 2 + (xMax - w.ofLp 0)} ∩ ({w | 0 ≤ w.ofLp 3 + (w.ofLp 1 - zMin)} ∩
        {w | 0 ≤ -w.ofLp 3 + (zMax - w.ofLp 1)})))))) from
      Set.ext fun w ↦ mem_doubleIntegrator_safeSet_iff g xMin xMax zMin zMax w]
    have cl := fun {f h : EuclideanSpace ℝ (Fin 4) → ℝ} (hf : Continuous f) (hh : Continuous h) ↦
      isClosed_le hf hh
    exact (cl continuous_const (hp 0)).inter <| (cl (hp 0) continuous_const).inter <|
      (cl continuous_const (hp 1)).inter <| (cl (hp 1) continuous_const).inter <|
      (cl continuous_const ((hp 2).add ((hp 0).sub continuous_const))).inter <|
      (cl continuous_const ((hp 2).neg.add (continuous_const.sub (hp 0)))).inter <|
      (cl continuous_const ((hp 3).add ((hp 1).sub continuous_const))).inter
      (cl continuous_const ((hp 3).neg.add (continuous_const.sub (hp 1))))
  exact IsCompact.of_isClosed_subset (isCompact_euclid_box a b) hS_closed hS_sub

/-- **Double-Integrator Compact Global Safe Trajectory Witness**:
At $g = 9.81$, $x, z \in [-1, 1]$, $\mathbf{z}_0 = 0 \in \mathcal{S}$, and $k_{\mathrm{d}} \equiv
(0, g)$, `multiECBF_existsUnique_globalSafeTraj_of_isCompact` yields a global safe trajectory in
$\mathcal{S} \subseteq \mathcal{C}$ for all $t \ge 0$. -/
theorem doubleIntegrator_compact_globalSafeTraj_witness :
    let g : ℝ := 9.81; let xMin : ℝ := -1; let xMax : ℝ := 1
    let zMin : ℝ := -1; let zMax : ℝ := 1; let z₀ : EuclideanSpace ℝ (Fin 4) := 0
    let kd : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, g]
    ∃ z : ℝ → EuclideanSpace ℝ (Fin 4),
      IsGlobalForwardODESol
        ((doubleIntegratorSys g).closedLoopField
          (multiECBFQPController (doubleIntegratorSys g) doubleIntegratorOutput
            doubleIntegratorRelDeg (fun i ↦ by fin_cases i <;> decide) univ
            (doubleIntegrator_hasVectorRelativeDegreeOn_univ g) planarDroneAlpha
            (fun i ↦ by fin_cases i <;> norm_num [planarDroneAlpha])
            ![xMin, zMin] ![xMax, zMax] (fun i ↦ by fin_cases i <;> norm_num)
            (gramDecouplingMatrix (doubleIntegratorSys g) doubleIntegratorOutput
              doubleIntegratorRelDeg)
            (fun _ hw ↦ gramDecouplingMatrix_posDef (doubleIntegratorSys g)
              doubleIntegratorOutput doubleIntegratorRelDeg
              (det_decouplingMatrix_isUnit (doubleIntegrator_hasVectorRelativeDegreeOn_univ g) hw))
            kd))
        univ z₀ z ∧
        (∀ t ∈ Ici (0 : ℝ), z t ∈ multiECBFSafeSet (doubleIntegratorSys g)
          doubleIntegratorOutput doubleIntegratorRelDeg planarDroneNu ![xMin, zMin] ![xMax, zMax]) ∧
        (∀ t ∈ Ici (0 : ℝ),
          z t ∈ outputBoxSet doubleIntegratorOutput ![xMin, zMin] ![xMax, zMax]) := by
  intro g xMin xMax zMin zMax z₀ kd
  have hz₀_safe : z₀ ∈ multiECBFSafeSet (doubleIntegratorSys g) doubleIntegratorOutput
      doubleIntegratorRelDeg planarDroneNu ![xMin, zMin] ![xMax, zMax] := by
    rw [mem_doubleIntegrator_safeSet_iff]; simp only [z₀, PiLp.zero_apply, xMin, xMax, zMin, zMax]
    norm_num
  obtain ⟨z, hz_sol, hz_S, hz_box, _⟩ := multiECBF_existsUnique_globalSafeTraj_of_isCompact
    (doubleIntegratorSys g) doubleIntegratorOutput doubleIntegratorRelDeg
    (fun i ↦ by fin_cases i <;> decide) isOpen_univ
    (doubleIntegrator_hasVectorRelativeDegreeOn_univ g) planarDroneAlpha planarDroneNu
    planarDrone_ecbfGainPoly_eq (fun i ↦ by fin_cases i <;> norm_num [planarDroneAlpha])
    ![xMin, zMin] ![xMax, zMax] (fun i ↦ by fin_cases i <;> norm_num)
    (fun _ hw ↦ gramDecouplingMatrix_posDef (doubleIntegratorSys g) doubleIntegratorOutput
      doubleIntegratorRelDeg
      (det_decouplingMatrix_isUnit (doubleIntegrator_hasVectorRelativeDegreeOn_univ g) hw))
    ((show gramDecouplingMatrix (doubleIntegratorSys g) doubleIntegratorOutput
        doubleIntegratorRelDeg = fun _ ↦ 1 by
      ext z i j; rw [gramDecouplingMatrix_def, doubleIntegrator_decouplingMatrix_eq_one,
        Matrix.transpose_one, Matrix.one_mul]) ▸ locallyLipschitzOn_of_contDiff_one contDiff_const)
    (locallyLipschitzOn_of_contDiff_one contDiff_const) (doubleIntegrator_f_contDiff 1 g).contDiffOn
    (fun i ↦ (doubleIntegrator_f_contDiff (doubleIntegratorRelDeg i) g).contDiffOn)
    (fun l ↦ (show (doubleIntegratorSys g).controlCol l =
        fun _ ↦ WithLp.toLp 2 ((!![0, 0; 0, 0; 1, 0; 0, 1] : Matrix (Fin 4) (Fin 2) ℝ) · l) by
      ext z i; simp [ControlAffineSystem.controlCol_apply, doubleIntegratorSys]) ▸ contDiffOn_const)
    (fun i ↦ by fin_cases i <;> exact ((EuclideanSpace.proj _ :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.of_le le_top).contDiffOn)
    (doubleIntegrator_safeSet_isCompact g xMin xMax zMin zMax (by norm_num) (by norm_num))
    (subset_univ _) hz₀_safe
  exact ⟨z, hz_sol, hz_S, hz_box⟩

end AdditionalWitnesses

end Papers.arxiv_2509_04220
