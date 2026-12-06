module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian D. Rodríguez-Camargo, Andrés F.
   Urquijo-Rodríguez, Eduardo Mojica-Nava, "Distributed Saddle-Point Dynamics in Multilayer
   Networks", arXiv:2501.11808, https://arxiv.org/abs/2501.11808. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LyapunovComparison
public import Papers.arxiv_2501_11808.SaddlePointLagrangian
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Global Well-Posedness and Asymptotic Convergence of Saddle-Point Dynamics

This module establishes global existence and uniqueness of continuous-time trajectories for the
distributed primal-dual saddle-point dynamics on multilayer networks under Assumption 1 (Lipschitz
gradients), constructs the quadratic Lyapunov function, computes its exact time derivative along
trajectories, and proves Theorem 1 (global asymptotic convergence to the unique saddle tensor-point
selected by the conserved dual average) via LaSalle's invariance principle.

## Main declarations

* `Papers.arxiv_2501_11808.saddlePointVectorField`,
  `Papers.arxiv_2501_11808.lipschitzWith_saddlePointVectorField`,
  `Papers.arxiv_2501_11808.existsUnique_saddlePointTrajectory`.
* `Papers.arxiv_2501_11808.lyapunovFunction`,
  `Papers.arxiv_2501_11808.hasDerivAt_lyapunovFunction`.
* `Papers.arxiv_2501_11808.theorem2_convergence`.

## Source correspondence

* Source preprint: `arXiv:2501.11808` (`mainMultiplex.tex`).
* Equations `(28)`–`(29)`: coupled primal-dual vector field `saddlePointVectorField`, global
  Lipschitz continuity under Assumption 1 (`lipschitzWith_saddlePointVectorField`), and global
  existence/uniqueness (`existsUnique_saddlePointTrajectory`).
* Theorem 1 (`mainMultiplex.tex:449-459`) and Appendix B (`mainMultiplex.tex:645-703`):
  quadratic Lyapunov function `lyapunovFunction`, nonpositive dissipation identity
  `hasDerivAt_lyapunovFunction`, and LaSalle convergence to
  $(x^\star U, \bar{\Lambda} + \mathrm{average}(\Lambda_0) U)$ (`theorem2_convergence`), making
  explicit the standing network connectedness/undirectedness assumptions, primal minimizer
  existence, and the strict convexity used in Appendix B.
-/

public section

open Filter Set Topology
open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2501_11808

/-! ### 1. Coupled Primal-Dual Vector Field and Global Well-Posedness -/

section WellPosedness

variable {L : Type*} {V : L → Type*} [Fintype L] [DecidableEq L]
variable [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]

private theorem primalRhs_eq (net : MultilayerNetwork L V)
    (f : NodeLayer V → ℝ → ℝ) (Y Λ : Tensor2 V) :
    primalRhs net f Y Λ =
      -liftedGrad f Y - multilayerLaplacian net *ᵥ Y - multilayerLaplacian net *ᵥ Λ := rfl

private theorem dualRhs_eq (net : MultilayerNetwork L V) (Y : Tensor2 V) :
    dualRhs net Y = multilayerLaplacian net *ᵥ Y := rfl

/-- Coupled continuous-time primal-dual saddle-point vector field
$(Y, \Lambda) \mapsto (-\nabla_Y \tilde{f}(Y) - \mathcal{L} Y - \mathcal{L} \Lambda,
\mathcal{L} Y)$ on $\mathbb{R}^{V} \times \mathbb{R}^{V}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def saddlePointVectorField (net : MultilayerNetwork L V)
    (f : NodeLayer V → ℝ → ℝ) (p : Tensor2 V × Tensor2 V) : Tensor2 V × Tensor2 V :=
  (primalRhs net f p.1 p.2, dualRhs net p.1)

/-- Definitional expansion of `saddlePointVectorField`. -/
theorem saddlePointVectorField_def (net : MultilayerNetwork L V) (f : NodeLayer V → ℝ → ℝ)
    (p : Tensor2 V × Tensor2 V) :
    saddlePointVectorField net f p = (primalRhs net f p.1 p.2, dualRhs net p.1) := rfl

/-- First component of `saddlePointVectorField`. -/
@[simp, grind =]
theorem saddlePointVectorField_fst (net : MultilayerNetwork L V) (f : NodeLayer V → ℝ → ℝ)
    (p : Tensor2 V × Tensor2 V) :
    (saddlePointVectorField net f p).1 = primalRhs net f p.1 p.2 := rfl

/-- Second component of `saddlePointVectorField`. -/
@[simp, grind =]
theorem saddlePointVectorField_snd (net : MultilayerNetwork L V) (f : NodeLayer V → ℝ → ℝ)
    (p : Tensor2 V × Tensor2 V) :
    (saddlePointVectorField net f p).2 = dualRhs net p.1 := rfl

omit [DecidableEq L] [∀ h, DecidableEq (V h)] in
/-- Under Assumption 1 (`HasLipschitzGrad f L_lip`), the coordinatewise gradient `liftedGrad f`
is globally `L_lip`-Lipschitz on `Tensor2 V`. -/
private theorem lipschitzWith_liftedGrad {f : NodeLayer V → ℝ → ℝ} {L_lip : ℝ≥0}
    (hlip : HasLipschitzGrad f L_lip) :
    LipschitzWith L_lip (liftedGrad f) := by
  refine LipschitzWith.of_dist_le_mul fun X Y ↦ ?_
  rw [dist_pi_le_iff (mul_nonneg L_lip.coe_nonneg dist_nonneg)]
  intro a
  calc dist (liftedGrad f X a) (liftedGrad f Y a)
      = dist (deriv (f a) (X a)) (deriv (f a) (Y a)) := rfl
    _ ≤ L_lip * dist (X a) (Y a) := (hlip.2.2 a).dist_le_mul (X a) (Y a)
    _ ≤ L_lip * dist X Y :=
        mul_le_mul_of_nonneg_left (dist_le_pi_dist X Y a) L_lip.coe_nonneg

/-- Linear multiplication by `multilayerLaplacian net` is globally Lipschitz on `Tensor2 V`. -/
private theorem exists_lipschitzWith_mulVec (net : MultilayerNetwork L V) :
    ∃ C : ℝ≥0, LipschitzWith C (fun X : Tensor2 V ↦ multilayerLaplacian net *ᵥ X) := by
  let T : Tensor2 V →L[ℝ] Tensor2 V :=
    (Matrix.mulVecLin (multilayerLaplacian net)).toContinuousLinearMap
  exact ⟨‖T‖₊, T.lipschitzWith⟩

/-- Global Lipschitz continuity of `saddlePointVectorField net f` on
$\mathbb{R}^{V} \times \mathbb{R}^{V}$ under Assumption 1 (`HasLipschitzGrad f L_lip`). -/
theorem lipschitzWith_saddlePointVectorField (net : MultilayerNetwork L V)
    {f : NodeLayer V → ℝ → ℝ} {L_lip : ℝ≥0} (hlip : HasLipschitzGrad f L_lip) :
    ∃ K : ℝ≥0, LipschitzWith K (saddlePointVectorField net f) := by
  have hgrad := lipschitzWith_liftedGrad hlip
  obtain ⟨C, hlap⟩ := exists_lipschitzWith_mulVec net
  let K : ℝ≥0 := max (L_lip + C + C) C
  refine ⟨K, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  have hfst : dist p.1 q.1 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hsnd : dist p.2 q.2 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
  have h1 : dist (primalRhs net f p.1 p.2) (primalRhs net f q.1 q.2) ≤
      (K : ℝ) * dist p q := by
    have hsub : primalRhs net f p.1 p.2 - primalRhs net f q.1 q.2 =
        -(liftedGrad f p.1 - liftedGrad f q.1) -
          (multilayerLaplacian net *ᵥ p.1 - multilayerLaplacian net *ᵥ q.1) -
          (multilayerLaplacian net *ᵥ p.2 - multilayerLaplacian net *ᵥ q.2) := by
      rw [primalRhs_eq, primalRhs_eq]
      abel
    have hK1 : ((L_lip + C + C : ℝ≥0) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (le_max_left (L_lip + C + C) C : L_lip + C + C ≤ K)
    rw [dist_eq_norm, hsub]
    calc ‖-(liftedGrad f p.1 - liftedGrad f q.1) -
          (multilayerLaplacian net *ᵥ p.1 - multilayerLaplacian net *ᵥ q.1) -
          (multilayerLaplacian net *ᵥ p.2 - multilayerLaplacian net *ᵥ q.2)‖
        ≤ ‖-(liftedGrad f p.1 - liftedGrad f q.1) -
            (multilayerLaplacian net *ᵥ p.1 - multilayerLaplacian net *ᵥ q.1)‖ +
            ‖multilayerLaplacian net *ᵥ p.2 - multilayerLaplacian net *ᵥ q.2‖ := norm_sub_le _ _
      _ ≤ ‖-(liftedGrad f p.1 - liftedGrad f q.1)‖ +
            ‖multilayerLaplacian net *ᵥ p.1 - multilayerLaplacian net *ᵥ q.1‖ +
            ‖multilayerLaplacian net *ᵥ p.2 - multilayerLaplacian net *ᵥ q.2‖ := by
          gcongr; exact norm_sub_le _ _
      _ = dist (liftedGrad f p.1) (liftedGrad f q.1) +
            dist (multilayerLaplacian net *ᵥ p.1) (multilayerLaplacian net *ᵥ q.1) +
            dist (multilayerLaplacian net *ᵥ p.2) (multilayerLaplacian net *ᵥ q.2) := by
          simp only [norm_neg, dist_eq_norm]
      _ ≤ (L_lip : ℝ) * dist p.1 q.1 + (C : ℝ) * dist p.1 q.1 + (C : ℝ) * dist p.2 q.2 := by
          gcongr
          · exact hgrad.dist_le_mul p.1 q.1
          · exact hlap.dist_le_mul p.1 q.1
          · exact hlap.dist_le_mul p.2 q.2
      _ ≤ (L_lip : ℝ) * dist p q + (C : ℝ) * dist p q + (C : ℝ) * dist p q := by
          gcongr
      _ = ((L_lip + C + C : ℝ≥0) : ℝ) * dist p q := by push_cast; ring
      _ ≤ (K : ℝ) * dist p q := mul_le_mul_of_nonneg_right hK1 dist_nonneg
  have h2 : dist (dualRhs net p.1) (dualRhs net q.1) ≤ (K : ℝ) * dist p q := by
    have hK2 : (C : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (le_max_right (L_lip + C + C) C : C ≤ K)
    calc dist (dualRhs net p.1) (dualRhs net q.1)
        ≤ (C : ℝ) * dist p.1 q.1 := hlap.dist_le_mul p.1 q.1
      _ ≤ (C : ℝ) * dist p q := mul_le_mul_of_nonneg_left hfst C.coe_nonneg
      _ ≤ (K : ℝ) * dist p q := mul_le_mul_of_nonneg_right hK2 dist_nonneg
  rw [Prod.dist_eq]
  exact max_le h1 h2

/-- Equivalence between `IsSaddlePointTrajectory` and being an integral curve of
`saddlePointVectorField`. -/
private theorem isSaddlePointTrajectory_iff_hasDerivAt_vectorField
    (net : MultilayerNetwork L V) (f : NodeLayer V → ℝ → ℝ)
    (p : ℝ → Tensor2 V × Tensor2 V) :
    IsSaddlePointTrajectory net f (fun t ↦ (p t).1) (fun t ↦ (p t).2) ↔
      ∀ t : ℝ, HasDerivAt p (saddlePointVectorField net f (p t)) t := by
  refine ⟨fun h t ↦ (h t).1.prodMk (h t).2, fun h t ↦ ⟨(h t).fst, (h t).snd⟩⟩

/-- Global existence and uniqueness of continuous-time trajectories for the multilayer
saddle-point dynamics from any initial condition $(Y_0, \Lambda_0) \in \mathbb{R}^V \times
\mathbb{R}^V$ under Assumption 1. -/
theorem existsUnique_saddlePointTrajectory (net : MultilayerNetwork L V)
    {f : NodeLayer V → ℝ → ℝ} {L_lip : ℝ≥0} (hlip : HasLipschitzGrad f L_lip)
    (Y₀ Λ₀ : Tensor2 V) :
    ∃! p : ℝ → Tensor2 V × Tensor2 V,
      p 0 = (Y₀, Λ₀) ∧ IsSaddlePointTrajectory net f (fun t ↦ (p t).1) (fun t ↦ (p t).2) := by
  obtain ⟨K, hv⟩ := lipschitzWith_saddlePointVectorField net hlip
  let φ := TauCeti.flowOfLipschitz (saddlePointVectorField net f) hv
  refine ⟨fun t ↦ φ t (Y₀, Λ₀), ⟨φ.map_zero' (Y₀, Λ₀), ?_⟩, ?_⟩
  · rw [isSaddlePointTrajectory_iff_hasDerivAt_vectorField]
    exact TauCeti.hasDerivAt_flowOfLipschitz hv (Y₀, Λ₀)
  · rintro q ⟨hq0, hq⟩
    rw [isSaddlePointTrajectory_iff_hasDerivAt_vectorField] at hq
    ext1 t
    calc q t = φ t (q 0) := TauCeti.eq_flowOfLipschitz hv hq t
      _ = φ t (Y₀, Λ₀) := by rw [hq0]

end WellPosedness

/-! ### 2. Quadratic Lyapunov Function and Energy Dissipation -/

section Lyapunov

variable {L : Type*} {V : L → Type*} [Fintype L] [DecidableEq L]
variable [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]

omit [DecidableEq L] [∀ h, DecidableEq (V h)] in
/-- Quadratic candidate Lyapunov function
$V(Y, \Lambda) = \frac{1}{2} \|Y - Y^\star\|_F^2 + \frac{1}{2} \|\Lambda - \Lambda^\star\|_F^2$
around a reference saddle point $(Y^\star, \Lambda^\star)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lyapunovFunction (Ystar Λstar Y Λ : Tensor2 V) : ℝ :=
  (1 / 2 : ℝ) * dot2 (Y - Ystar) (Y - Ystar) + (1 / 2 : ℝ) * dot2 (Λ - Λstar) (Λ - Λstar)

omit [DecidableEq L] [∀ h, DecidableEq (V h)] in
/-- Definitional expansion of `lyapunovFunction`. -/
theorem lyapunovFunction_def (Ystar Λstar Y Λ : Tensor2 V) :
    lyapunovFunction Ystar Λstar Y Λ =
      (1 / 2 : ℝ) * dot2 (Y - Ystar) (Y - Ystar) +
        (1 / 2 : ℝ) * dot2 (Λ - Λstar) (Λ - Λstar) := rfl

omit [DecidableEq L] [∀ h, DecidableEq (V h)] in
/-- Nonnegativity of `lyapunovFunction`. -/
theorem lyapunovFunction_nonneg (Ystar Λstar Y Λ : Tensor2 V) :
    0 ≤ lyapunovFunction Ystar Λstar Y Λ := by
  exact add_nonneg
    (mul_nonneg (by norm_num) (dot2_self_nonneg (Y - Ystar)))
    (mul_nonneg (by norm_num) (dot2_self_nonneg (Λ - Λstar)))

omit [DecidableEq L] [∀ h, DecidableEq (V h)] in
/-- `lyapunovFunction` vanishes iff $(Y, \Lambda) = (Y^\star, \Lambda^\star)$. -/
theorem lyapunovFunction_eq_zero_iff (Ystar Λstar Y Λ : Tensor2 V) :
    lyapunovFunction Ystar Λstar Y Λ = 0 ↔ Y = Ystar ∧ Λ = Λstar := by
  have h1 : 0 ≤ (1 / 2 : ℝ) * dot2 (Y - Ystar) (Y - Ystar) :=
    mul_nonneg (by norm_num) (dot2_self_nonneg _)
  have h2 : 0 ≤ (1 / 2 : ℝ) * dot2 (Λ - Λstar) (Λ - Λstar) :=
    mul_nonneg (by norm_num) (dot2_self_nonneg _)
  rw [lyapunovFunction_def, add_eq_zero_iff_of_nonneg h1 h2, mul_eq_zero, mul_eq_zero,
    or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0), or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    dot2_self_eq_zero_iff, dot2_self_eq_zero_iff, sub_eq_zero, sub_eq_zero]

omit [DecidableEq L] [∀ h, DecidableEq (V h)] in
/-- Derivative of `s ↦ (1 / 2) * dot2 (Z s - Zstar) (Z s - Zstar)`. -/
private theorem hasDerivAt_half_dot2_sub {Z : ℝ → Tensor2 V} {Z' Zstar : Tensor2 V} {t : ℝ}
    (hZ : HasDerivAt Z Z' t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * dot2 (Z s - Zstar) (Z s - Zstar))
      (dot2 (Z t - Zstar) Z') t := by
  have hterm : ∀ a ∈ (Finset.univ : Finset (NodeLayer V)),
      HasDerivAt (fun s ↦ (Z s a - Zstar a) * (Z s a - Zstar a))
        (Z' a * (Z t a - Zstar a) + (Z t a - Zstar a) * Z' a) t := by
    intro a _
    have ha : HasDerivAt (fun s ↦ Z s a - Zstar a) (Z' a) t :=
      (hasDerivAt_pi.mp hZ a).sub_const (Zstar a)
    exact ha.mul ha
  have hsum := (HasDerivAt.fun_sum hterm).const_mul (1 / 2 : ℝ)
  have hfun : (fun s ↦ (1 / 2 : ℝ) * dot2 (Z s - Zstar) (Z s - Zstar)) =
      fun s ↦ (1 / 2 : ℝ) * ∑ a : NodeLayer V, (Z s a - Zstar a) * (Z s a - Zstar a) := by
    ext s
    simp [dot2_def]
  rw [hfun]
  refine hsum.congr_deriv ?_
  simp only [dot2_def, Pi.sub_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- First-order saddle-point stationarity conditions without assuming network connectedness. -/
private theorem kkt_of_isSaddlePoint {net : MultilayerNetwork L V}
    (hundir : net.IsUndirected) {f : NodeLayer V → ℝ → ℝ}
    {Ystar Λstar : Tensor2 V} (hsad : IsSaddlePoint net f Ystar Λstar)
    (hdiff : ∀ a, Differentiable ℝ (f a)) :
    multilayerLaplacian net *ᵥ Ystar = 0 ∧
      multilayerLaplacian net *ᵥ Λstar + liftedGrad f Ystar = 0 := by
  have hLY : multilayerLaplacian net *ᵥ Ystar = 0 :=
    multilayerLaplacian_mulVec_eq_zero_of_isSaddlePoint hsad
  refine ⟨hLY, ?_⟩
  have hmin := (isSaddlePoint_iff net f Ystar Λstar).mp hsad |>.2
  ext a
  simp only [Pi.add_apply, Pi.zero_apply]
  let g : ℝ → ℝ := fun s ↦ augmentedLagrangian net f (Ystar + s • Pi.single a 1) Λstar
  have hg_min : IsMinOn g Set.univ 0 := fun s _ ↦ by
    simpa [g] using hmin (Ystar + s • Pi.single a 1)
  have hd1 : HasDerivAt (fun s : ℝ ↦ liftedObjective f (Ystar + s • Pi.single a 1))
      (deriv (f a) (Ystar a)) 0 := by
    simp only [liftedObjective_def]
    have hterm : ∀ b ∈ (Finset.univ : Finset (NodeLayer V)),
        HasDerivAt (fun s : ℝ ↦ f b ((Ystar + s • Pi.single a 1 : Tensor2 V) b))
          (if b = a then deriv (f a) (Ystar a) else 0) 0 := by
      intro b _
      by_cases hba : b = a
      · subst hba
        have hinner : HasDerivAt (fun s : ℝ ↦ Ystar b + s) 1 (0 : ℝ) :=
          (hasDerivAt_id (0 : ℝ)).const_add (Ystar b)
        have hf0 : HasDerivAt (f b) (deriv (f b) (Ystar b)) (Ystar b + (0 : ℝ)) := by
          simpa using (hdiff b (Ystar b)).hasDerivAt
        have hcomp : HasDerivAt (fun s : ℝ ↦ f b (Ystar b + s)) (deriv (f b) (Ystar b) * 1) 0 :=
          HasDerivAt.comp (0 : ℝ) hf0 hinner
        simpa using hcomp
      · have hconst : (fun s : ℝ ↦ f b ((Ystar + s • Pi.single a 1 : Tensor2 V) b)) =
            fun _ ↦ f b (Ystar b) := by
          ext s; simp [hba]
        rw [hconst, ite_eq_right_iff.mpr fun h ↦ absurd h hba]
        exact hasDerivAt_const (0 : ℝ) (f b (Ystar b))
    simpa using HasDerivAt.fun_sum hterm
  have hd2 : HasDerivAt (fun s : ℝ ↦
      dot2 Λstar (multilayerLaplacian net *ᵥ (Ystar + s • Pi.single a 1)))
      (dot2 Λstar (multilayerLaplacian net *ᵥ Pi.single a 1)) 0 := by
    have hlin : (fun s : ℝ ↦
        dot2 Λstar (multilayerLaplacian net *ᵥ (Ystar + s • Pi.single a 1))) =
        fun s : ℝ ↦ dot2 Λstar (multilayerLaplacian net *ᵥ Ystar) +
          s * dot2 Λstar (multilayerLaplacian net *ᵥ Pi.single a 1) := by
      ext s
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, dot2_add_right, dot2_smul_right]
    rw [hlin]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      (dot2 Λstar (multilayerLaplacian net *ᵥ Pi.single a 1))).const_add
      (dot2 Λstar (multilayerLaplacian net *ᵥ Ystar))
  have hd3 : HasDerivAt (fun s : ℝ ↦
      (1 / 2 : ℝ) * dot2 (Ystar + s • Pi.single a 1)
        (multilayerLaplacian net *ᵥ (Ystar + s • Pi.single a 1))) 0 0 := by
    have hquad : (fun s : ℝ ↦
        (1 / 2 : ℝ) * dot2 (Ystar + s • Pi.single a 1)
          (multilayerLaplacian net *ᵥ (Ystar + s • Pi.single a 1))) =
        fun s : ℝ ↦ (1 / 2 : ℝ) *
          (s ^ 2 * dot2 (Pi.single a 1) (multilayerLaplacian net *ᵥ Pi.single a 1)) := by
      ext s
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, dot2_add_left, dot2_add_right,
        dot2_add_right, dot2_smul_left, dot2_smul_right, dot2_smul_left, dot2_smul_right,
        dot2_multilayerLaplacian_mulVec hundir.1 Ystar (Pi.single a 1), hLY]
      simp only [dot2_def, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero]
      ring
    rw [hquad]
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const
      (dot2 (Pi.single a 1) (multilayerLaplacian net *ᵥ Pi.single a 1))).const_mul (1 / 2 : ℝ)
  have htot : HasDerivAt g
      (deriv (f a) (Ystar a) + dot2 Λstar (multilayerLaplacian net *ᵥ Pi.single a 1) + 0) 0 :=
    (hd1.add hd2).add hd3
  have hg0 : deriv g 0 = 0 := (hg_min.isLocalMin Filter.univ_mem).deriv_eq_zero
  have hdot_single : dot2 Λstar (multilayerLaplacian net *ᵥ Pi.single a 1) =
      (multilayerLaplacian net *ᵥ Λstar) a := by
    rw [dot2_multilayerLaplacian_mulVec hundir.1]
    simp [dot2_def, Pi.single_apply]
  have htot_deriv := htot.deriv
  rw [htot_deriv, hdot_single, add_zero] at hg0
  rw [liftedGrad_apply]
  linarith

/-- Time derivative of `lyapunovFunction Ystar Λstar (Y t) (Λ t)` along any saddle-point
trajectory on an undirected multilayer network:
$\dot{V}(Y, \Lambda) = -\langle Y - Y^\star, \nabla_Y \tilde{f}(Y) - \nabla_Y \tilde{f}(Y^\star)
\rangle - \langle Y - Y^\star, \mathcal{L}(Y - Y^\star) \rangle \le 0$. -/
theorem hasDerivAt_lyapunovFunction {net : MultilayerNetwork L V} (hundir : net.IsUndirected)
    {f : NodeLayer V → ℝ → ℝ} {Ystar Λstar : Tensor2 V}
    (hsad : IsSaddlePoint net f Ystar Λstar)
    (hdiff : ∀ a, Differentiable ℝ (f a)) (_hconv : ∀ a, ConvexOn ℝ Set.univ (f a))
    {Y Λ : ℝ → Tensor2 V} (htraj : IsSaddlePointTrajectory net f Y Λ) (t : ℝ) :
    HasDerivAt (fun s ↦ lyapunovFunction Ystar Λstar (Y s) (Λ s))
      (-(dot2 (Y t - Ystar) (liftedGrad f (Y t) - liftedGrad f Ystar) +
        dot2 (Y t - Ystar) (multilayerLaplacian net *ᵥ (Y t - Ystar)))) t := by
  obtain ⟨hLY, hkkt⟩ := kkt_of_isSaddlePoint hundir hsad hdiff
  have hdY := hasDerivAt_half_dot2_sub (Zstar := Ystar) (htraj t).1
  have hdΛ := hasDerivAt_half_dot2_sub (Zstar := Λstar) (htraj t).2
  refine (hdY.add hdΛ).congr_deriv ?_
  have hprimal_eq : primalRhs net f (Y t) (Λ t) =
      -(liftedGrad f (Y t) - liftedGrad f Ystar) -
        multilayerLaplacian net *ᵥ (Y t - Ystar) -
        multilayerLaplacian net *ᵥ (Λ t - Λstar) := by
    ext a
    have hkkt_a := congrFun hkkt a
    have hLY_a := congrFun hLY a
    rw [primalRhs_eq]
    simp only [Matrix.mulVec_sub, Pi.sub_apply, Pi.neg_apply, Pi.add_apply,
      Pi.zero_apply] at hkkt_a hLY_a ⊢
    linarith
  have hdual_eq : dualRhs net (Y t) = multilayerLaplacian net *ᵥ (Y t - Ystar) := by
    rw [dualRhs_eq, Matrix.mulVec_sub, hLY, sub_zero]
  have hdot_primal : dot2 (Y t - Ystar) (primalRhs net f (Y t) (Λ t)) =
      -dot2 (Y t - Ystar) (liftedGrad f (Y t) - liftedGrad f Ystar) -
        dot2 (Y t - Ystar) (multilayerLaplacian net *ᵥ (Y t - Ystar)) -
        dot2 (Y t - Ystar) (multilayerLaplacian net *ᵥ (Λ t - Λstar)) := by
    rw [hprimal_eq]
    simp only [dot2_def, Pi.sub_apply, Pi.neg_apply, mul_sub, mul_neg,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hdot_dual : dot2 (Λ t - Λstar) (dualRhs net (Y t)) =
      dot2 (Y t - Ystar) (multilayerLaplacian net *ᵥ (Λ t - Λstar)) := by
    rw [hdual_eq, dot2_multilayerLaplacian_mulVec hundir.1, dot2_comm]
  rw [hdot_primal, hdot_dual]
  ring

end Lyapunov

/-! ### 3. Global Asymptotic Convergence (Theorem 1) -/

section Convergence

variable {L : Type*} {V : L → Type*}

/-- Continuity of a finite sum indexed by `NodeLayer V`. -/
private theorem continuous_sum_nodeLayer [Fintype L] [∀ h, Fintype (V h)]
    {α : Type*} [TopologicalSpace α]
    (g : NodeLayer V → α → ℝ) (hg : ∀ a, Continuous (g a)) :
    Continuous (fun x ↦ ∑ a : NodeLayer V, g a x) := by
  classical
  induction (Finset.univ : Finset (NodeLayer V)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a).add ih

/-- **Theorem 1** (`mainMultiplex.tex:449-459`, Appendix B): on a connected
undirected multilayer network with strictly convex differentiable local cost functions having
Lipschitz-continuous gradients and a primal global minimizer $x^\star$, every trajectory
$(Y(t), \Lambda(t))$ of the multilayer saddle-tensor-point dynamics converges as $t \to +\infty$
to the unique saddle tensor-point $(x^\star U, \bar{\Lambda} + \mathrm{average}(\Lambda(0)) U)$,
where $\bar{\Lambda} \perp U$ is the unique zero-mean solution of
$\mathcal{L} \bar{\Lambda} + \nabla_Y \tilde{f}(x^\star U) = 0$. -/
theorem theorem2_convergence
    [Fintype L] [DecidableEq L] [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    {net : MultilayerNetwork L V} (hundir : net.IsUndirected) (hconn : net.IsConnected)
    {f : NodeLayer V → ℝ → ℝ} {L_lip : ℝ≥0}
    (hlip : HasLipschitzGrad f L_lip) (hstrict : ∀ a, StrictConvexOn ℝ Set.univ (f a))
    {xstar : ℝ} (hopt : IsMinOn (primalObjective f) Set.univ xstar)
    {Y Λ : ℝ → Tensor2 V} (htraj : IsSaddlePointTrajectory net f Y Λ) :
    ∃ Λbar : Tensor2 V,
      dot2 Λbar (allOnes2 V) = 0 ∧
      multilayerLaplacian net *ᵥ Λbar + liftedGrad f (xstar • allOnes2 V) = 0 ∧
      IsSaddlePoint net f (xstar • allOnes2 V) (Λbar + dualAverage (Λ 0) • allOnes2 V) ∧
      Filter.Tendsto Y Filter.atTop (𝓝 (xstar • allOnes2 V)) ∧
      Filter.Tendsto Λ Filter.atTop (𝓝 (Λbar + dualAverage (Λ 0) • allOnes2 V)) := by
  have hdiff : ∀ a, Differentiable ℝ (f a) := hlip.1
  have hconv : ∀ a, ConvexOn ℝ Set.univ (f a) := hlip.2.1
  obtain ⟨Λbar, ⟨hΛbar_orth, hΛbar_kkt⟩, hΛbar_uniq⟩ :=
    lemma1_existsUnique_orthogonal_dual hundir hconn hdiff hconv hopt
  let Ystar : Tensor2 V := xstar • allOnes2 V
  let μ₀ : ℝ := dualAverage (Λ 0)
  let Λstar : Tensor2 V := Λbar + μ₀ • allOnes2 V
  have hsad_bar : IsSaddlePoint net f Ystar Λbar :=
    (lemma1_saddle_point_iff hundir hconn hdiff hconv Ystar Λbar).mpr
      ⟨⟨xstar, rfl, hopt⟩, hΛbar_kkt⟩
  have hsad : IsSaddlePoint net f Ystar Λstar :=
    lemma1_dual_shift hundir hsad_bar μ₀
  refine ⟨Λbar, hΛbar_orth, hΛbar_kkt, hsad, ?_⟩
  -- Restrict dual multipliers to the orthogonal complement `K = {M | dot2 M U = 0}`
  let meanLin : Tensor2 V →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ dot2 X (allOnes2 V)
      map_add' := fun X Z ↦ dot2_add_left X Z (allOnes2 V)
      map_smul' := fun c X ↦ by simp [dot2_smul_left] }
  let K : Submodule ℝ (Tensor2 V) := LinearMap.ker meanLin
  have hmemK_iff : ∀ M : Tensor2 V, M ∈ K ↔ dot2 M (allOnes2 V) = 0 := fun _ ↦ Iff.rfl
  obtain ⟨a₀⟩ := hconn.1
  have hcard_pos : (0 : ℝ) < (Fintype.card (NodeLayer V) : ℝ) :=
    Nat.cast_pos.mpr (@Fintype.card_pos _ _ ⟨a₀⟩)
  have hU_dot : dot2 (allOnes2 V) (allOnes2 V) = (Fintype.card (NodeLayer V) : ℝ) := by
    simp [dot2_def]
  have hΛ_mem : ∀ t : ℝ, Λ t - μ₀ • allOnes2 V ∈ K := by
    intro t
    rw [hmemK_iff]
    have havg := dualAverage_const hundir.1 htraj t
    have hdot_t : dot2 (Λ t) (allOnes2 V) =
        dualAverage (Λ t) * (Fintype.card (NodeLayer V) : ℝ) := by
      have havg_def : dualAverage (Λ t) =
          (∑ a : NodeLayer V, Λ t a) / (Fintype.card (NodeLayer V) : ℝ) := rfl
      rw [havg_def]
      simp only [dot2_def, allOnes2_apply, mul_one]
      rw [div_mul_cancel₀ _ hcard_pos.ne']
    have hsub_dot : dot2 (Λ t - μ₀ • allOnes2 V) (allOnes2 V) =
        dot2 (Λ t) (allOnes2 V) - dot2 (μ₀ • allOnes2 V) (allOnes2 V) := by
      simp [dot2_def, Finset.sum_sub_distrib]
    rw [hsub_dot, dot2_smul_left, hdot_t, havg, hU_dot]
    dsimp [μ₀]
    ring
  have hdualRhs_mem : ∀ X : Tensor2 V, dualRhs net X ∈ K := by
    intro X
    rw [hmemK_iff, dot2_comm]
    exact dot2_allOnes_multilayerLaplacian_mulVec hundir.1 X
  let E₀ := Tensor2 V × K
  let F₀ : E₀ → E₀ := fun p ↦
    (primalRhs net f p.1 (p.2.1 + μ₀ • allOnes2 V), ⟨dualRhs net p.1, hdualRhs_mem p.1⟩)
  let x₀ : ℝ → E₀ := fun t ↦ (Y t, ⟨Λ t - μ₀ • allOnes2 V, hΛ_mem t⟩)
  let eqPt : E₀ := (Ystar, ⟨Λbar, hΛbar_orth⟩)
  let V₀ : E₀ → ℝ := fun p ↦ lyapunovFunction Ystar Λstar p.1 (p.2.1 + μ₀ • allOnes2 V)
  let W₀ : E₀ → ℝ := fun p ↦
    dot2 (p.1 - Ystar) (liftedGrad f p.1 - liftedGrad f Ystar) +
      dot2 (p.1 - Ystar) (multilayerLaplacian net *ᵥ (p.1 - Ystar))
  have hF₀_cont : Continuous F₀ := by
    obtain ⟨_, hv⟩ := lipschitzWith_saddlePointVectorField net hlip
    have hfst : Continuous (fun p : E₀ ↦ primalRhs net f p.1 (p.2.1 + μ₀ • allOnes2 V)) := by
      have hmap : Continuous (fun p : E₀ ↦ (p.1, p.2.1 + μ₀ • allOnes2 V)) :=
        continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).add continuous_const)
      exact continuous_fst.comp (hv.continuous.comp hmap)
    have hsnd : Continuous (fun p : E₀ ↦ (⟨dualRhs net p.1, hdualRhs_mem p.1⟩ : K)) := by
      refine Continuous.subtype_mk ?_ _
      have hmap : Continuous (fun p : E₀ ↦ (p.1, (0 : Tensor2 V))) :=
        continuous_fst.prodMk continuous_const
      exact continuous_snd.comp (hv.continuous.comp hmap)
    exact hfst.prodMk hsnd
  have hx₀_deriv : ∀ t ≥ 0, HasDerivAt x₀ (F₀ (x₀ t)) t := by
    intro t _
    have h1 :
        HasDerivAt Y (primalRhs net f (Y t) ((Λ t - μ₀ • allOnes2 V) + μ₀ • allOnes2 V)) t := by
      simpa only [sub_add_cancel] using (htraj t).1
    have hsub : HasDerivAt (fun s ↦ Λ s - μ₀ • allOnes2 V) (dualRhs net (Y t)) t :=
      (htraj t).2.sub_const (μ₀ • allOnes2 V)
    have h2 : HasDerivAt (fun s ↦ (⟨Λ s - μ₀ • allOnes2 V, hΛ_mem s⟩ : K))
        ⟨dualRhs net (Y t), hdualRhs_mem (Y t)⟩ t :=
      hasDerivAt_iff_tendsto_slope.mpr
        (tendsto_subtype_rng.mpr (hasDerivAt_iff_tendsto_slope.mp hsub))
    exact h1.prodMk h2
  have hV₀_cont : Continuous V₀ := by
    have h1 : Continuous (fun p : E₀ ↦ (1 / 2 : ℝ) * dot2 (p.1 - Ystar) (p.1 - Ystar)) :=
      continuous_const.mul (continuous_sum_nodeLayer _ fun a ↦
        ((continuous_apply a).comp (continuous_fst.sub continuous_const)).mul
          ((continuous_apply a).comp (continuous_fst.sub continuous_const)))
    have h2 : Continuous (fun p : E₀ ↦
        (1 / 2 : ℝ) * dot2 (p.2.1 + μ₀ • allOnes2 V - Λstar) (p.2.1 + μ₀ • allOnes2 V - Λstar)) :=
      continuous_const.mul (continuous_sum_nodeLayer _ fun a ↦
        ((continuous_apply a).comp
          (((continuous_subtype_val.comp continuous_snd).add continuous_const).sub
            continuous_const)).mul
          ((continuous_apply a).comp
            (((continuous_subtype_val.comp continuous_snd).add continuous_const).sub
              continuous_const)))
    exact h1.add h2
  have hV₀_bdd : Bornology.IsBounded {p : E₀ | V₀ p ≤ V₀ (x₀ 0)} := by
    let C : ℝ := max (V₀ (x₀ 0)) 0
    let R : ℝ := Real.sqrt (2 * C)
    rw [Metric.isBounded_iff_subset_closedBall eqPt]
    refine ⟨R, fun p hp ↦ ?_⟩
    simp only [mem_ofPred_eq] at hp
    have hpC : V₀ p ≤ C := hp.trans (le_max_left _ _)
    have hp_eq : V₀ p =
        (1 / 2 : ℝ) * dot2 (p.1 - Ystar) (p.1 - Ystar) +
          (1 / 2 : ℝ) * dot2 (p.2.1 - Λbar) (p.2.1 - Λbar) := by
      dsimp [V₀, lyapunovFunction, Λstar]
      rw [add_sub_add_right_eq_sub]
    have h1_nonneg : 0 ≤ (1 / 2 : ℝ) * dot2 (p.1 - Ystar) (p.1 - Ystar) :=
      mul_nonneg (by norm_num) (dot2_self_nonneg _)
    have h2_nonneg : 0 ≤ (1 / 2 : ℝ) * dot2 (p.2.1 - Λbar) (p.2.1 - Λbar) :=
      mul_nonneg (by norm_num) (dot2_self_nonneg _)
    have hd1 : dist p.1 Ystar ≤ R := by
      rw [dist_pi_le_iff (Real.sqrt_nonneg _)]
      intro a
      rw [Real.dist_eq]
      have hterm : (p.1 a - Ystar a) ^ 2 ≤ dot2 (p.1 - Ystar) (p.1 - Ystar) := by
        simpa [dot2_def, sq] using Finset.single_le_sum
          (fun b _ ↦ mul_self_nonneg (p.1 b - Ystar b)) (Finset.mem_univ a)
      have hsq : |p.1 a - Ystar a| ^ 2 ≤ 2 * C := by
        rw [sq_abs]; linarith
      exact (Real.sqrt_sq (abs_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have hd2 : dist p.2 (⟨Λbar, hΛbar_orth⟩ : K) ≤ R := by
      change dist p.2.1 Λbar ≤ R
      rw [dist_pi_le_iff (Real.sqrt_nonneg _)]
      intro a
      rw [Real.dist_eq]
      have hterm : (p.2.1 a - Λbar a) ^ 2 ≤ dot2 (p.2.1 - Λbar) (p.2.1 - Λbar) := by
        simpa [dot2_def, sq] using Finset.single_le_sum
          (fun b _ ↦ mul_self_nonneg (p.2.1 b - Λbar b)) (Finset.mem_univ a)
      have hsq : |p.2.1 a - Λbar a| ^ 2 ≤ 2 * C := by
        rw [sq_abs]; linarith
      exact (Real.sqrt_sq (abs_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    rw [Metric.mem_closedBall, Prod.dist_eq]
    exact max_le hd1 hd2
  have hW₀_cont : Continuous W₀ := by
    have hgrad_cont : Continuous (liftedGrad f) :=
      (lipschitzWith_liftedGrad hlip).continuous
    obtain ⟨_, hlap_lip⟩ := exists_lipschitzWith_mulVec net
    have h1 : Continuous (fun p : E₀ ↦
        dot2 (p.1 - Ystar) (liftedGrad f p.1 - liftedGrad f Ystar)) :=
      continuous_sum_nodeLayer _ fun a ↦
        ((continuous_apply a).comp (continuous_fst.sub continuous_const)).mul
          ((continuous_apply a).comp ((hgrad_cont.comp continuous_fst).sub continuous_const))
    have h2 : Continuous (fun p : E₀ ↦
        dot2 (p.1 - Ystar) (multilayerLaplacian net *ᵥ (p.1 - Ystar))) :=
      continuous_sum_nodeLayer _ fun a ↦
        ((continuous_apply a).comp (continuous_fst.sub continuous_const)).mul
          ((continuous_apply a).comp
            (hlap_lip.continuous.comp (continuous_fst.sub continuous_const)))
    exact h1.add h2
  have hW₀_nonneg : ∀ p : E₀, 0 ≤ W₀ p := by
    intro p
    refine add_nonneg ?_ (quadForm_multilayerLaplacian_nonneg hundir (p.1 - Ystar))
    refine Finset.sum_nonneg fun a _ ↦ ?_
    exact convex_deriv_sub_mul_nonneg (hconv a) (hdiff a (p.1 a)) (hdiff a (Ystar a))
  have hV₀_deriv : ∀ t ≥ 0, HasDerivWithinAt (V₀ ∘ x₀) (-W₀ (x₀ t)) (Ici t) t := by
    intro t _
    have hfun : (V₀ ∘ x₀) = fun s ↦ lyapunovFunction Ystar Λstar (Y s) (Λ s) := by
      ext s
      simp [V₀, x₀]
    rw [hfun]
    exact (hasDerivAt_lyapunovFunction hundir hsad hdiff hconv htraj t).hasDerivWithinAt
  have hinv : ∀ z : ℝ → E₀, (∀ t ≥ 0, HasDerivAt z (F₀ (z t)) t) →
      (∀ t ≥ 0, z t ∈ {p : E₀ | V₀ p ≤ V₀ (x₀ 0) ∧ W₀ p = 0}) →
      ∀ t ≥ 0, z t = eqPt := by
    intro z hz_deriv hz_mem
    have hz1 : ∀ t ≥ 0, (z t).1 = Ystar := by
      intro t ht
      have hW0 : W₀ (z t) = 0 := (hz_mem t ht).2
      have h1_nn : 0 ≤ dot2 ((z t).1 - Ystar) (liftedGrad f (z t).1 - liftedGrad f Ystar) :=
        Finset.sum_nonneg fun a _ ↦
          convex_deriv_sub_mul_nonneg (hconv a) (hdiff a ((z t).1 a)) (hdiff a (Ystar a))
      have h2_nn : 0 ≤ dot2 ((z t).1 - Ystar) (multilayerLaplacian net *ᵥ ((z t).1 - Ystar)) :=
        quadForm_multilayerLaplacian_nonneg hundir ((z t).1 - Ystar)
      have hdot_zero :
          dot2 ((z t).1 - Ystar) (liftedGrad f (z t).1 - liftedGrad f Ystar) = 0 :=
        (add_eq_zero_iff_of_nonneg h1_nn h2_nn).mp hW0 |>.1
      simp only [dot2_def, Pi.sub_apply, liftedGrad_apply] at hdot_zero
      rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        convex_deriv_sub_mul_nonneg (hconv a) (hdiff a _) (hdiff a _)] at hdot_zero
      ext a
      by_contra hne
      have hpos := strictConvex_deriv_sub_mul_pos (hstrict a)
        (hdiff a ((z t).1 a)) (hdiff a (Ystar a)) hne
      have heq := hdot_zero a (Finset.mem_univ a)
      linarith
    intro t ht
    have hF1_zero : (F₀ (z t)).1 = 0 := by
      have hfst : HasDerivAt (fun s ↦ (z s).1) (F₀ (z t)).1 t := (hz_deriv t ht).fst
      have hd1 : HasDerivWithinAt (fun s ↦ (z s).1) (F₀ (z t)).1 (Ici t) t :=
        hfst.hasDerivWithinAt
      have hd2 : HasDerivWithinAt (fun _ : ℝ ↦ Ystar) 0 (Ici t) t :=
        hasDerivWithinAt_const t (Ici t) Ystar
      have hd1' : HasDerivWithinAt (fun _ : ℝ ↦ Ystar) (F₀ (z t)).1 (Ici t) t :=
        hd1.congr (fun s hs ↦ (hz1 s (ht.trans hs)).symm) (hz1 t ht).symm
      have hs1 : Tendsto (slope (fun _ : ℝ ↦ Ystar) t) (𝓝[>] t) (𝓝 (F₀ (z t)).1) :=
        (hasDerivWithinAt_iff_tendsto_slope.mp hd1').mono_left
          (nhdsWithin_mono t fun _ hs ↦ ⟨le_of_lt hs, ne_of_gt hs⟩)
      have hs2 : Tendsto (slope (fun _ : ℝ ↦ Ystar) t) (𝓝[>] t) (𝓝 0) :=
        (hasDerivWithinAt_iff_tendsto_slope.mp hd2).mono_left
          (nhdsWithin_mono t fun _ hs ↦ ⟨le_of_lt hs, ne_of_gt hs⟩)
      exact tendsto_nhds_unique hs1 hs2
    have hkkt_z : multilayerLaplacian net *ᵥ (z t).2.1 + liftedGrad f (xstar • allOnes2 V) = 0 := by
      have hLYstar : multilayerLaplacian net *ᵥ Ystar = 0 :=
        (multilayerLaplacian_mulVec_eq_zero_iff hundir hconn Ystar).mpr ⟨xstar, rfl⟩
      have hLμ : multilayerLaplacian net *ᵥ (μ₀ • allOnes2 V) = 0 := by
        rw [Matrix.mulVec_smul, multilayerLaplacian_mulVec_allOnes hundir.1, smul_zero]
      have hF1_eq : (F₀ (z t)).1 =
          -liftedGrad f (z t).1 - multilayerLaplacian net *ᵥ (z t).1 -
            multilayerLaplacian net *ᵥ ((z t).2.1 + μ₀ • allOnes2 V) := rfl
      rw [hF1_eq, hz1 t ht, hLYstar, Matrix.mulVec_add, hLμ, add_zero, sub_zero] at hF1_zero
      ext a
      have ha := congrFun hF1_zero a
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.zero_apply] at ha ⊢
      linarith
    have hz2_eq : (z t).2.1 = Λbar := hΛbar_uniq (z t).2.1 ⟨(z t).2.2, hkkt_z⟩
    ext1
    · exact hz1 t ht
    · exact Subtype.ext hz2_eq
  have hlim := ODE.tendsto_of_lasalle_of_isBounded
    hF₀_cont hx₀_deriv hV₀_cont hV₀_bdd hW₀_cont hW₀_nonneg hV₀_deriv
    (fun _ _ ↦ le_rfl) hinv
  refine ⟨continuous_fst.continuousAt.tendsto.comp hlim, ?_⟩
  have hlim_snd : Tendsto (fun t ↦ (x₀ t).2.1) atTop (𝓝 Λbar) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hlim
  simpa only [x₀, μ₀, sub_add_cancel] using hlim_snd.add_const (μ₀ • allOnes2 V)

end Convergence

end Papers.arxiv_2501_11808
