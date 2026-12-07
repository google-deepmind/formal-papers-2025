module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Christian Rohde, "A
   hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant",
   arXiv:2502.17205, https://arxiv.org/abs/2502.17205, DOI: https://doi.org/10.1137/25m1736992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduced Hyperbolic System and Strict Hyperbolicity

This module formalizes Section 3 (`eq: 2.9`–`GL`) of Rahul Barthwal and Christian Rohde,
*A hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant*
(`arXiv:2502.17205v2`, DOI `10.1137/25m1736992`).

Under the large-scale anti-surfactant regime ($\mu = 0$,
$(\mathrm{Ca}_i)^{-1} = 0$, $(\mathrm{P}_{b_i})^{-1} = 0$, $\mathrm{Ma}_1 = \mathrm{Ma}_2 = 1$),
introducing the concentration gradients $b = \partial_x c_1$ and $q = \partial_x c_2$ yields
the $4 \times 4$ conservative system $\mathbf{U}_t + \mathbf{F}(\mathbf{U})_x = 0$ on
$\mathbf{U} = (f, b, g, q)^\top \in \mathbb{R}^4$ with flux
$$\mathbf{F}(f, b, g, q) =
  \left(\frac{1}{2}f^2 b,\; \frac{1}{2}f b^2,\; \frac{1}{2}g^2 q + f b g,\;
  \frac{1}{2}g q^2 + f b q\right)^\top$$
on the admissible state space
$$\mathcal{U} = \{(f, b, g, q)^\top \in \mathbb{R}^4 : f, b, g, q > 0,\; f b < g q\}.$$

## Main declarations

* `State`, `mkState`: four-component conservative state vector $\mathbf{U} = (f, b, g, q)^\top$.
* `InStateSpace`: open state space $\mathcal{U}$ (`inStateSpace_iff`), shown nonempty, open, and
  non-convex (`nonempty_inStateSpace`, `isOpen_inStateSpace`, `not_convex_inStateSpace`).
* `fluxVec`, `singleLayerFlux`: conservative flux $\mathbf{F}(\mathbf{U})$ and its single-layer
  reductions ($f = b = 0$ in `fluxVec_singleLayer`, Remark 3.1(ii); $g = q = 0$ in
  `fluxVec_singleLayer_lower`) recovering the $2 \times 2$ Temple-class system.
* `fluxJacobian`, `hasFDerivAt_fluxVec`: exact $4 \times 4$ flux Jacobian
  $\mathbf{DF}(\mathbf{U})$ and proof that it is the Fréchet derivative of $\mathbf{F}$ on
  $\mathbb{R}^4$.
* `eigenval1`–`eigenval4`, `eigenval_strictMono`: real eigenvalues
  $\lambda_1 < \lambda_2 < \lambda_3 < \lambda_4$ on $\mathcal{U}$.
* `rightEigenvector1`–`rightEigenvector4`, `fluxJacobian_mulVec_rightEigenvector`: right
  eigenvectors $\mathbf{r}_1, \mathbf{r}_2, \mathbf{r}_3, \mathbf{r}_4$ and eigenpair identities.
* `rightEigenvectorMatrix_det`, `linearIndependent_rightEigenvectors`: nonvanishing determinant
  $g(f b - 3 g q)/(b q^2) \ne 0$ and linear independence of
  $\{\mathbf{r}_1, \mathbf{r}_2, \mathbf{r}_3, \mathbf{r}_4\}$ on $\mathcal{U}$, establishing
  strict hyperbolicity.
* `gradEigenval1_dot_r1`, `gradEigenval2_dot_r2`, `gradEigenval3_dot_r3`, `gradEigenval4_dot_r4`:
  linear degeneracy of the 1st and 3rd characteristic fields and genuine nonlinearity of the
  2nd and 4th characteristic fields on $\mathcal{U}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

open Matrix
open scoped Topology

/-- Four-component conservative state vector $\mathbf{U} = (f, b, g, q)^\top \in \mathbb{R}^4$,
where $f, g$ are the lower and upper dimensionless film thicknesses and $b = \partial_x c_1$,
$q = \partial_x c_2$ are the bulk anti-surfactant concentration gradients. -/
abbrev State := Fin 4 → ℝ

/-- Constructor for $\mathbf{U} = (f, b, g, q)^\top \in \mathbb{R}^4$. -/
def mkState (f b g q : ℝ) : State := ![f, b, g, q]

lemma mkState_def (f b g q : ℝ) : mkState f b g q = ![f, b, g, q] := by
  unfold mkState
  rfl

@[simp] lemma mkState_zero (f b g q : ℝ) : mkState f b g q 0 = f := by simp [mkState]
@[simp] lemma mkState_one (f b g q : ℝ) : mkState f b g q 1 = b := by simp [mkState]
@[simp] lemma mkState_two (f b g q : ℝ) : mkState f b g q 2 = g := by simp [mkState]
@[simp] lemma mkState_three (f b g q : ℝ) : mkState f b g q 3 = q := by simp [mkState]

lemma state_eq_mkState (U : State) : U = mkState (U 0) (U 1) (U 2) (U 3) := by
  ext i
  fin_cases i <;> simp

/-- Continuous linear functional $v \mapsto \langle g, v \rangle$ on `State` induced by a
gradient vector $g \in \mathbb{R}^4$. -/
def dotCLM (g : State) : State →L[ℝ] ℝ :=
  ∑ i : Fin 4, g i • ContinuousLinearMap.proj i

@[simp] lemma dotCLM_apply (g v : State) : dotCLM g v = dotProduct g v := by
  simp [dotCLM, dotProduct, Fin.sum_univ_four]

/-- Admissible state space $\mathcal{U} = \{(f, b, g, q)^\top \in \mathbb{R}^4 :
f, b, g, q > 0,\; f b < g q\}$ ensuring strict hyperbolicity. -/
def InStateSpace (U : State) : Prop :=
  0 < U 0 ∧ 0 < U 1 ∧ 0 < U 2 ∧ 0 < U 3 ∧ U 0 * U 1 < U 2 * U 3

lemma inStateSpace_iff (U : State) :
    InStateSpace U ↔ 0 < U 0 ∧ 0 < U 1 ∧ 0 < U 2 ∧ 0 < U 3 ∧ U 0 * U 1 < U 2 * U 3 := by
  unfold InStateSpace
  rfl

lemma inStateSpace_mkState_iff (f b g q : ℝ) :
    InStateSpace (mkState f b g q) ↔ 0 < f ∧ 0 < b ∧ 0 < g ∧ 0 < q ∧ f * b < g * q := by
  simp [inStateSpace_iff]

/-- Concrete interior witness $(1, 1, 2, 2)^\top \in \mathcal{U}$. -/
lemma witness_inStateSpace : InStateSpace (mkState 1 1 2 2) := by
  rw [inStateSpace_mkState_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The state space $\mathcal{U}$ is nonempty. -/
theorem nonempty_inStateSpace : ∃ U : State, InStateSpace U :=
  ⟨mkState 1 1 2 2, witness_inStateSpace⟩

/-- The state space $\mathcal{U}$ is open in $\mathbb{R}^4$. -/
theorem isOpen_inStateSpace : IsOpen {U : State | InStateSpace U} := by
  have h0 : IsOpen {U : State | (0 : ℝ) < U 0} := isOpen_lt continuous_const (continuous_apply 0)
  have h1 : IsOpen {U : State | (0 : ℝ) < U 1} := isOpen_lt continuous_const (continuous_apply 1)
  have h2 : IsOpen {U : State | (0 : ℝ) < U 2} := isOpen_lt continuous_const (continuous_apply 2)
  have h3 : IsOpen {U : State | (0 : ℝ) < U 3} := isOpen_lt continuous_const (continuous_apply 3)
  have h4 : IsOpen {U : State | U 0 * U 1 < U 2 * U 3} :=
    isOpen_lt ((continuous_apply 0).mul (continuous_apply 1))
      ((continuous_apply 2).mul (continuous_apply 3))
  have heq : {U : State | InStateSpace U} =
      {U : State | (0 : ℝ) < U 0} ∩ ({U : State | (0 : ℝ) < U 1} ∩
        ({U : State | (0 : ℝ) < U 2} ∩ ({U : State | (0 : ℝ) < U 3} ∩
          {U : State | U 0 * U 1 < U 2 * U 3}))) := by
    ext U
    simp [inStateSpace_iff]
  rw [heq]
  exact h0.inter (h1.inter (h2.inter (h3.inter h4)))

/-- The state space $\mathcal{U}$ is not convex as a subset of $\mathbb{R}^4$, since
$f b < g q$ is a non-convex hyperbolic constraint. -/
theorem not_convex_inStateSpace : ¬ Convex ℝ {U : State | InStateSpace U} := by
  intro hconv
  have hA : InStateSpace (mkState 1 10 4 3) := by
    rw [inStateSpace_mkState_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hB : InStateSpace (mkState 10 1 3 4) := by
    rw [inStateSpace_mkState_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hmid := hconv hA hB (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [Set.mem_ofPred_eq, inStateSpace_iff] at hmid
  rcases hmid with ⟨_, _, _, _, hlt⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mkState_zero, mkState_one, mkState_two,
    mkState_three] at hlt
  norm_num at hlt

/-- Conservative flux vector $\mathbf{F}(\mathbf{U}) = \left(\frac{1}{2}f^2 b,\;
\frac{1}{2}f b^2,\; \frac{1}{2}g^2 q + f b g,\; \frac{1}{2}g q^2 + f b q\right)^\top$. -/
def fluxVec (U : State) : State :=
  mkState
    ((1 / 2 : ℝ) * (U 0) ^ 2 * U 1)
    ((1 / 2 : ℝ) * U 0 * (U 1) ^ 2)
    ((1 / 2 : ℝ) * (U 2) ^ 2 * U 3 + U 0 * U 1 * U 2)
    ((1 / 2 : ℝ) * U 2 * (U 3) ^ 2 + U 0 * U 1 * U 3)

lemma fluxVec_def (U : State) :
    fluxVec U = mkState
      ((1 / 2 : ℝ) * (U 0) ^ 2 * U 1)
      ((1 / 2 : ℝ) * U 0 * (U 1) ^ 2)
      ((1 / 2 : ℝ) * (U 2) ^ 2 * U 3 + U 0 * U 1 * U 2)
      ((1 / 2 : ℝ) * U 2 * (U 3) ^ 2 + U 0 * U 1 * U 3) := by
  unfold fluxVec
  rfl

@[simp] lemma fluxVec_zero (U : State) : fluxVec U 0 = (1 / 2 : ℝ) * (U 0) ^ 2 * U 1 := by
  simp [fluxVec]
@[simp] lemma fluxVec_one (U : State) : fluxVec U 1 = (1 / 2 : ℝ) * U 0 * (U 1) ^ 2 := by
  simp [fluxVec]
@[simp] lemma fluxVec_two (U : State) :
    fluxVec U 2 = (1 / 2 : ℝ) * (U 2) ^ 2 * U 3 + U 0 * U 1 * U 2 := by
  simp [fluxVec]
@[simp] lemma fluxVec_three (U : State) :
    fluxVec U 3 = (1 / 2 : ℝ) * U 2 * (U 3) ^ 2 + U 0 * U 1 * U 3 := by
  simp [fluxVec]

/-- Single-layer Temple-class flux $\mathbf{F}_{1\mathrm{L}}(h, b) =
\left(\frac{1}{2}h^2 b,\; \frac{1}{2}h b^2\right)^\top$ of Conn et al. -/
def singleLayerFlux (h b : ℝ) : Fin 2 → ℝ :=
  ![(1 / 2 : ℝ) * h ^ 2 * b, (1 / 2 : ℝ) * h * b ^ 2]

lemma singleLayerFlux_def (h b : ℝ) :
    singleLayerFlux h b = ![(1 / 2 : ℝ) * h ^ 2 * b, (1 / 2 : ℝ) * h * b ^ 2] := by
  unfold singleLayerFlux; rfl

/-- **Remark 3.1(ii) (`main.tex:932`)**: setting $f = b = 0$ collapses the two-layer flux
$\mathbf{F}(0, 0, g, q)$ to zero in the lower layer and the single-layer Temple-class flux
$\mathbf{F}_{1\mathrm{L}}(g, q)$ in the upper layer. -/
theorem fluxVec_singleLayer (g q : ℝ) :
    fluxVec (mkState 0 0 g q) =
      mkState 0 0 (singleLayerFlux g q 0) (singleLayerFlux g q 1) := by
  ext i
  fin_cases i <;> simp [fluxVec, singleLayerFlux, mkState]

/-- Complementary reduction: setting $g = q = 0$ collapses $\mathbf{F}(f, b, 0, 0)$ to the
single-layer Temple-class flux $\mathbf{F}_{1\mathrm{L}}(f, b)$ in the lower layer and zero in
the upper layer. -/
theorem fluxVec_singleLayer_lower (f b : ℝ) :
    fluxVec (mkState f b 0 0) =
      mkState (singleLayerFlux f b 0) (singleLayerFlux f b 1) 0 0 := by
  ext i
  fin_cases i <;> simp [fluxVec, singleLayerFlux, mkState]

/-- Concentration-potential evolution system residual (`eq: 2.9`) for smooth profiles
$f, c_1, g, c_2 : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, written in terms of spatial
derivatives $f_x, c_{1,x}, c_{1,xx}, g_x, c_{2,x}, c_{2,xx}$ and time derivatives
$f_t, c_{1,t}, g_t, c_{2,t}$. -/
def SatisfiesPotentialSystem
    (f ft fx c1t c1x c1xx g gt gx c2t c2x c2xx : ℝ) : Prop :=
  ft + (1 / 2 : ℝ) * (2 * f * fx * c1x + f ^ 2 * c1xx) = 0 ∧
    c1t + (1 / 2 : ℝ) * f * c1x ^ 2 = 0 ∧
    gt + ((1 / 2 : ℝ) * (2 * g * gx * c2x + g ^ 2 * c2xx) +
      (fx * g * c1x + f * gx * c1x + f * g * c1xx)) = 0 ∧
    c2t + ((1 / 2 : ℝ) * g * c2x ^ 2 + f * c1x * c2x) = 0

/-- Flux Jacobian matrix $\mathbf{DF}(\mathbf{U}) \in \mathbb{R}^{4 \times 4}$. -/
def fluxJacobian (U : State) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![U 0 * U 1, (1 / 2 : ℝ) * (U 0) ^ 2, 0, 0],
    ![(1 / 2 : ℝ) * (U 1) ^ 2, U 0 * U 1, 0, 0],
    ![U 2 * U 1, U 0 * U 2, U 0 * U 1 + U 2 * U 3, (1 / 2 : ℝ) * (U 2) ^ 2],
    ![U 1 * U 3, U 0 * U 3, (1 / 2 : ℝ) * (U 3) ^ 2, U 0 * U 1 + U 3 * U 2]]

lemma fluxJacobian_apply (U : State) (i j : Fin 4) :
    fluxJacobian U i j =
      (![![U 0 * U 1, (1 / 2 : ℝ) * (U 0) ^ 2, 0, 0],
         ![(1 / 2 : ℝ) * (U 1) ^ 2, U 0 * U 1, 0, 0],
         ![U 2 * U 1, U 0 * U 2, U 0 * U 1 + U 2 * U 3, (1 / 2 : ℝ) * (U 2) ^ 2],
         ![U 1 * U 3, U 0 * U 3, (1 / 2 : ℝ) * (U 3) ^ 2, U 0 * U 1 + U 3 * U 2]] :
        Matrix (Fin 4) (Fin 4) ℝ) i j := by
  unfold fluxJacobian
  rfl

private lemma hasFDerivAt_coord (i : Fin 4) (U : State) :
    HasFDerivAt (fun V : State ↦ V i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i) U :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt

/-- The matrix `fluxJacobian U` represents the exact Fréchet derivative of `fluxVec` at `U`. -/
theorem hasFDerivAt_fluxVec (U : State) :
    HasFDerivAt fluxVec (LinearMap.toContinuousLinearMap (Matrix.toLin' (fluxJacobian U))) U := by
  have hc0 := hasFDerivAt_coord 0 U
  have hc1 := hasFDerivAt_coord 1 U
  have hc2 := hasFDerivAt_coord 2 U
  have hc3 := hasFDerivAt_coord 3 U
  have hpi : HasFDerivAt (fun V : State ↦ fun i : Fin 4 ↦ fluxVec V i)
      (ContinuousLinearMap.pi fun i : Fin 4 ↦
        dotCLM (fun j : Fin 4 ↦ fluxJacobian U i j)) U := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · dsimp only
      have h0 := (((hc0.mul hc0).const_mul (1 / 2 : ℝ)).mul hc1).congr_of_eventuallyEq
        (f₁ := fun V : State ↦ fluxVec V 0)
        (Filter.Eventually.of_forall fun V ↦ by simp [sq])
      refine h0.congr_fderiv ?_
      ext v
      simp [fluxJacobian, dotProduct, Fin.sum_univ_four]
      ring
    · dsimp only
      have h1 := ((hc0.const_mul (1 / 2 : ℝ)).mul (hc1.mul hc1)).congr_of_eventuallyEq
        (f₁ := fun V : State ↦ fluxVec V 1)
        (Filter.Eventually.of_forall fun V ↦ by simp [sq])
      refine h1.congr_fderiv ?_
      ext v
      simp [fluxJacobian, dotProduct, Fin.sum_univ_four]
      ring
    · dsimp only
      have h2 := ((((hc2.mul hc2).const_mul (1 / 2 : ℝ)).mul hc3).add
        ((hc0.mul hc1).mul hc2)).congr_of_eventuallyEq
        (f₁ := fun V : State ↦ fluxVec V 2)
        (Filter.Eventually.of_forall fun V ↦ by simp [sq])
      refine h2.congr_fderiv ?_
      ext v
      simp [fluxJacobian, dotProduct, Fin.sum_univ_four]
      ring
    · dsimp only
      have h3 := (((hc2.const_mul (1 / 2 : ℝ)).mul (hc3.mul hc3)).add
        ((hc0.mul hc1).mul hc3)).congr_of_eventuallyEq
        (f₁ := fun V : State ↦ fluxVec V 3)
        (Filter.Eventually.of_forall fun V ↦ by simp [sq])
      refine h3.congr_fderiv ?_
      ext v
      simp [fluxJacobian, dotProduct, Fin.sum_univ_four]
      ring
  refine hpi.congr_fderiv ?_
  ext v i
  simp [Matrix.mulVec, dotProduct]

/-- Differentiating the second and fourth equations of the concentration-potential system
(`eq: 2.9`) with respect to $x$ and setting $b = \partial_x c_1$, $q = \partial_x c_2$ converts any
smooth solution $(f, c_1, g, c_2)$ of `eq: 2.9` into a classical solution of the conservative
$4 \times 4$ system $\mathbf{U}_t + \mathbf{F}(\mathbf{U})_x = 0$ (`eq: Main_system`). -/
theorem potentialSystem_to_conservative_rhs
    (f c1 g c2 : ℝ → ℝ → ℝ) (x t ft fx bt bx gt gx qt qx : ℝ) :
    let b : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ c1 z s) y
    let q : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ c2 z s) y
    let U : ℝ → ℝ → State := fun y s ↦ mkState (f y s) (b y s) (g y s) (q y s)
    HasDerivAt (fun s ↦ f x s) ft t →
    HasDerivAt (fun y ↦ f y t) fx x →
    HasDerivAt (fun s ↦ b x s) bt t →
    HasDerivAt (fun y ↦ b y t) bx x →
    HasDerivAt (fun y ↦ deriv (fun s ↦ c1 y s) t) bt x →
    HasDerivAt (fun s ↦ g x s) gt t →
    HasDerivAt (fun y ↦ g y t) gx x →
    HasDerivAt (fun s ↦ q x s) qt t →
    HasDerivAt (fun y ↦ q y t) qx x →
    HasDerivAt (fun y ↦ deriv (fun s ↦ c2 y s) t) qt x →
    SatisfiesPotentialSystem (f x t) ft fx (deriv (fun s ↦ c1 x s) t) (b x t) bx
      (g x t) gt gx (deriv (fun s ↦ c2 x s) t) (q x t) qx →
    (∀ᶠ y in 𝓝 x, deriv (fun s ↦ c1 y s) t + (1 / 2 : ℝ) * f y t * b y t ^ 2 = 0) →
    (∀ᶠ y in 𝓝 x, deriv (fun s ↦ c2 y s) t +
      ((1 / 2 : ℝ) * g y t * q y t ^ 2 + f y t * b y t * q y t) = 0) →
    deriv (fun s ↦ U x s) t + deriv (fun y ↦ fluxVec (U y t)) x = 0 := by
  intro b q U hft hfx hbt hbx hc1tx hgt hgx hqt hqx hc2tx hpot heq2 heq4
  have hpi_der : ∀ {w : ℝ → State} {dw : State} {r : ℝ},
      (∀ i : Fin 4, HasDerivAt (fun z ↦ w z i) (dw i) r) → HasDerivAt w dw r := by
    intro w dw r hw
    refine hasDerivAt_iff_hasFDerivAt.mpr
      ((hasFDerivAt_pi.mpr fun i ↦ hasDerivAt_iff_hasFDerivAt.mp (hw i)).congr_fderiv ?_)
    ext z
    simp
  let dtV : State := mkState ft bt gt qt
  let dxV : State := mkState fx bx gx qx
  have hUt : HasDerivAt (fun s ↦ U x s) dtV t := hpi_der fun i ↦ by
    fin_cases i
    · simpa [U, dtV] using hft
    · simpa [U, dtV] using hbt
    · simpa [U, dtV] using hgt
    · simpa [U, dtV] using hqt
  have hUx : HasDerivAt (fun y ↦ U y t) dxV x := hpi_der fun i ↦ by
    fin_cases i
    · simpa [U, dxV] using hfx
    · simpa [U, dxV] using hbx
    · simpa [U, dxV] using hgx
    · simpa [U, dxV] using hqx
  have hFx : HasDerivAt (fun y ↦ fluxVec (U y t))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (fluxJacobian (U x t))) dxV) x := by
    simpa only [Function.comp_def] using (hasFDerivAt_fluxVec (U x t)).comp_hasDerivAt x hUx
  have h2eq : bt + ((1 / 2 : ℝ) * (b x t) ^ 2 * fx + f x t * b x t * bx) = 0 := by
    have hm : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * f y t * b y t ^ 2)
        ((1 / 2 : ℝ) * (b x t) ^ 2 * fx + f x t * b x t * bx) x :=
      ((hfx.const_mul (1 / 2 : ℝ)).mul (hbx.pow 2)).congr_deriv (by
        dsimp only [Pi.pow_apply, Pi.mul_apply]
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        ring)
    have h0 := ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq2).unique (hc1tx.add hm)
    linarith
  have h4eq : qt + (b x t * q x t * fx + f x t * q x t * bx +
      (1 / 2 : ℝ) * (q x t) ^ 2 * gx + (f x t * b x t + q x t * g x t) * qx) = 0 := by
    have hm : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * g y t * q y t ^ 2 + f y t * b y t * q y t)
        (b x t * q x t * fx + f x t * q x t * bx +
          (1 / 2 : ℝ) * (q x t) ^ 2 * gx + (f x t * b x t + q x t * g x t) * qx) x :=
      (((hgx.const_mul (1 / 2 : ℝ)).mul (hqx.pow 2)).add ((hfx.mul hbx).mul hqx)).congr_deriv (by
        dsimp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply]
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        ring)
    have h0 := ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq4).unique (hc2tx.add hm)
    linarith
  rw [hUt.deriv, hFx.deriv]
  ext i
  fin_cases i <;>
    simp [dtV, dxV, U, fluxJacobian_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · linarith [hpot.1]
  · linarith [h2eq]
  · linarith [hpot.2.2.1]
  · linarith [h4eq]

/-- First characteristic speed $\lambda_1(\mathbf{U}) = \frac{1}{2} f b$. -/
def eigenval1 (U : State) : ℝ := (1 / 2 : ℝ) * U 0 * U 1

/-- Second characteristic speed $\lambda_2(\mathbf{U}) = \frac{3}{2} f b$. -/
def eigenval2 (U : State) : ℝ := (3 / 2 : ℝ) * U 0 * U 1

/-- Third characteristic speed $\lambda_3(\mathbf{U}) = f b + \frac{1}{2} g q$. -/
def eigenval3 (U : State) : ℝ := U 0 * U 1 + (1 / 2 : ℝ) * U 2 * U 3

/-- Fourth characteristic speed $\lambda_4(\mathbf{U}) = f b + \frac{3}{2} g q$. -/
def eigenval4 (U : State) : ℝ := U 0 * U 1 + (3 / 2 : ℝ) * U 2 * U 3

@[simp] lemma eigenval1_apply (U : State) : eigenval1 U = (1 / 2 : ℝ) * U 0 * U 1 := by
  unfold eigenval1; rfl
@[simp] lemma eigenval2_apply (U : State) : eigenval2 U = (3 / 2 : ℝ) * U 0 * U 1 := by
  unfold eigenval2; rfl
@[simp] lemma eigenval3_apply (U : State) :
    eigenval3 U = U 0 * U 1 + (1 / 2 : ℝ) * U 2 * U 3 := by
  unfold eigenval3; rfl
@[simp] lemma eigenval4_apply (U : State) :
    eigenval4 U = U 0 * U 1 + (3 / 2 : ℝ) * U 2 * U 3 := by
  unfold eigenval4; rfl

/-- Strict ordering $\lambda_1(\mathbf{U}) < \lambda_2(\mathbf{U}) < \lambda_3(\mathbf{U}) <
\lambda_4(\mathbf{U})$ on the admissible state space $\mathcal{U}$ (`eigenvalues`). -/
theorem eigenval_strictMono {U : State} (hU : InStateSpace U) :
    eigenval1 U < eigenval2 U ∧
      eigenval2 U < eigenval3 U ∧
      eigenval3 U < eigenval4 U := by
  rcases hU with ⟨hf, hb, hg, hq, hfg⟩
  have hfb : 0 < U 0 * U 1 := mul_pos hf hb
  have hgq : 0 < U 2 * U 3 := mul_pos hg hq
  simp only [eigenval1_apply, eigenval2_apply, eigenval3_apply, eigenval4_apply]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- First right eigenvector $\mathbf{r}_1(\mathbf{U}) = (-f/b, 1, 0, 0)^\top$. -/
def rightEigenvector1 (U : State) : State :=
  mkState (-(U 0 / U 1)) 1 0 0

/-- Second right eigenvector $\mathbf{r}_2(\mathbf{U}) =
\left(\frac{fb - 3gq}{4qb}, \frac{fb - 3gq}{4qf}, \frac{g}{q}, 1\right)^\top$. -/
def rightEigenvector2 (U : State) : State :=
  mkState
    ((U 0 * U 1 - 3 * U 2 * U 3) / (4 * U 3 * U 1))
    ((U 0 * U 1 - 3 * U 2 * U 3) / (4 * U 3 * U 0))
    (U 2 / U 3)
    1

/-- Third right eigenvector $\mathbf{r}_3(\mathbf{U}) = (0, 0, -g/q, 1)^\top$. -/
def rightEigenvector3 (U : State) : State :=
  mkState 0 0 (-(U 2 / U 3)) 1

/-- Fourth right eigenvector $\mathbf{r}_4(\mathbf{U}) = (0, 0, g/q, 1)^\top$. -/
def rightEigenvector4 (U : State) : State :=
  mkState 0 0 (U 2 / U 3) 1

@[simp] lemma rightEigenvector1_apply (U : State) :
    rightEigenvector1 U = mkState (-(U 0 / U 1)) 1 0 0 := by
  unfold rightEigenvector1; rfl
@[simp] lemma rightEigenvector2_apply (U : State) :
    rightEigenvector2 U = mkState
      ((U 0 * U 1 - 3 * U 2 * U 3) / (4 * U 3 * U 1))
      ((U 0 * U 1 - 3 * U 2 * U 3) / (4 * U 3 * U 0))
      (U 2 / U 3) 1 := by
  unfold rightEigenvector2; rfl
@[simp] lemma rightEigenvector3_apply (U : State) :
    rightEigenvector3 U = mkState 0 0 (-(U 2 / U 3)) 1 := by
  unfold rightEigenvector3; rfl
@[simp] lemma rightEigenvector4_apply (U : State) :
    rightEigenvector4 U = mkState 0 0 (U 2 / U 3) 1 := by
  unfold rightEigenvector4; rfl

/-- Each $\mathbf{r}_k(\mathbf{U})$ is a right eigenvector of $\mathbf{DF}(\mathbf{U})$ with
eigenvalue $\lambda_k(\mathbf{U})$ on $\mathcal{U}$. -/
theorem fluxJacobian_mulVec_rightEigenvector {U : State} (hU : InStateSpace U) :
    fluxJacobian U *ᵥ rightEigenvector1 U = eigenval1 U • rightEigenvector1 U ∧
      fluxJacobian U *ᵥ rightEigenvector2 U = eigenval2 U • rightEigenvector2 U ∧
      fluxJacobian U *ᵥ rightEigenvector3 U = eigenval3 U • rightEigenvector3 U ∧
      fluxJacobian U *ᵥ rightEigenvector4 U = eigenval4 U • rightEigenvector4 U := by
  rcases hU with ⟨hf, hb, hg, hq, _⟩
  have hf0 : U 0 ≠ 0 := hf.ne'
  have hb0 : U 1 ≠ 0 := hb.ne'
  have hq0 : U 3 ≠ 0 := hq.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      simp [fluxJacobian, rightEigenvector1, mkState, Matrix.mulVec] <;>
      field_simp <;> ring
  · ext i
    fin_cases i <;>
      simp [fluxJacobian, rightEigenvector2, mkState, Matrix.mulVec] <;>
      field_simp <;> ring
  · ext i
    fin_cases i <;>
      simp [fluxJacobian, rightEigenvector3, mkState, Matrix.mulVec] <;>
      field_simp <;> ring
  · ext i
    fin_cases i <;>
      simp [fluxJacobian, rightEigenvector4, mkState, Matrix.mulVec] <;>
      field_simp <;> ring

/-- Matrix whose columns are the four right eigenvectors
$\mathbf{r}_1(\mathbf{U}), \mathbf{r}_2(\mathbf{U}), \mathbf{r}_3(\mathbf{U}),
\mathbf{r}_4(\mathbf{U})$. -/
def rightEigenvectorMatrix (U : State) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match j with
    | 0 => rightEigenvector1 U i
    | 1 => rightEigenvector2 U i
    | 2 => rightEigenvector3 U i
    | 3 => rightEigenvector4 U i

/-- Exact determinant $\det[\mathbf{r}_1, \mathbf{r}_2, \mathbf{r}_3, \mathbf{r}_4] =
\frac{g(f b - 3 g q)}{b q^2} \ne 0$ on $\mathcal{U}$. -/
theorem rightEigenvectorMatrix_det {U : State} (hU : InStateSpace U) :
    (rightEigenvectorMatrix U).det = U 2 * (U 0 * U 1 - 3 * U 2 * U 3) / (U 1 * U 3 ^ 2) := by
  rcases hU with ⟨hf, hb, hg, hq, _⟩
  have hf0 : U 0 ≠ 0 := hf.ne'
  have hb0 : U 1 ≠ 0 := hb.ne'
  have hq0 : U 3 ≠ 0 := hq.ne'
  simp [rightEigenvectorMatrix, rightEigenvector1, rightEigenvector2, rightEigenvector3,
    rightEigenvector4, mkState, Matrix.det_succ_row_zero, Fin.sum_univ_four,
    Fin.sum_univ_three, Fin.sum_univ_two, Fin.succAbove]
  field_simp
  ring

/-- The right eigenvectors $\{\mathbf{r}_1, \mathbf{r}_2, \mathbf{r}_3, \mathbf{r}_4\}$ are
linearly independent on $\mathcal{U}$, establishing strict hyperbolicity of the reduced
system (`eq: Main_system`). -/
theorem linearIndependent_rightEigenvectors {U : State} (hU : InStateSpace U) :
    LinearIndependent ℝ
      (![rightEigenvector1 U, rightEigenvector2 U, rightEigenvector3 U,
        rightEigenvector4 U] : Fin 4 → State) := by
  have hdet : (rightEigenvectorMatrix U).det ≠ 0 := by
    rw [rightEigenvectorMatrix_det hU]
    rcases hU with ⟨hf, hb, hg, hq, hfg⟩
    have hfb : 0 < U 0 * U 1 := mul_pos hf hb
    have hgq : 0 < U 2 * U 3 := mul_pos hg hq
    exact div_ne_zero (mul_ne_zero hg.ne' (by linarith)) (by positivity)
  have hli := Matrix.linearIndependent_cols_of_det_ne_zero hdet
  convert hli using 1
  ext j i
  fin_cases j <;> rfl

/-- Gradient $\nabla_{\mathbf{U}} \lambda_1(\mathbf{U}) = (b/2, f/2, 0, 0)^\top$. -/
def gradEigenval1 (U : State) : State := mkState ((1 / 2 : ℝ) * U 1) ((1 / 2 : ℝ) * U 0) 0 0

/-- Gradient $\nabla_{\mathbf{U}} \lambda_2(\mathbf{U}) = (3b/2, 3f/2, 0, 0)^\top$. -/
def gradEigenval2 (U : State) : State := mkState ((3 / 2 : ℝ) * U 1) ((3 / 2 : ℝ) * U 0) 0 0

/-- Gradient $\nabla_{\mathbf{U}} \lambda_3(\mathbf{U}) = (b, f, q/2, g/2)^\top$. -/
def gradEigenval3 (U : State) : State :=
  mkState (U 1) (U 0) ((1 / 2 : ℝ) * U 3) ((1 / 2 : ℝ) * U 2)

/-- Gradient $\nabla_{\mathbf{U}} \lambda_4(\mathbf{U}) = (b, f, 3q/2, 3g/2)^\top$. -/
def gradEigenval4 (U : State) : State :=
  mkState (U 1) (U 0) ((3 / 2 : ℝ) * U 3) ((3 / 2 : ℝ) * U 2)

theorem hasFDerivAt_eigenval1 (U : State) :
    HasFDerivAt eigenval1 (dotCLM (gradEigenval1 U)) U := by
  have hc0 := hasFDerivAt_coord 0 U
  have hc1 := hasFDerivAt_coord 1 U
  refine ((hc0.const_mul (1 / 2 : ℝ)).mul hc1).congr_fderiv ?_
  ext v
  simp [gradEigenval1, mkState, dotProduct, Fin.sum_univ_four]
  ring

theorem hasFDerivAt_eigenval2 (U : State) :
    HasFDerivAt eigenval2 (dotCLM (gradEigenval2 U)) U := by
  have hc0 := hasFDerivAt_coord 0 U
  have hc1 := hasFDerivAt_coord 1 U
  refine ((hc0.const_mul (3 / 2 : ℝ)).mul hc1).congr_fderiv ?_
  ext v
  simp [gradEigenval2, mkState, dotProduct, Fin.sum_univ_four]
  ring

theorem hasFDerivAt_eigenval3 (U : State) :
    HasFDerivAt eigenval3 (dotCLM (gradEigenval3 U)) U := by
  have hc0 := hasFDerivAt_coord 0 U
  have hc1 := hasFDerivAt_coord 1 U
  have hc2 := hasFDerivAt_coord 2 U
  have hc3 := hasFDerivAt_coord 3 U
  refine ((hc0.mul hc1).add ((hc2.const_mul (1 / 2 : ℝ)).mul hc3)).congr_fderiv ?_
  ext v
  simp [gradEigenval3, mkState, dotProduct, Fin.sum_univ_four]
  ring

theorem hasFDerivAt_eigenval4 (U : State) :
    HasFDerivAt eigenval4 (dotCLM (gradEigenval4 U)) U := by
  have hc0 := hasFDerivAt_coord 0 U
  have hc1 := hasFDerivAt_coord 1 U
  have hc2 := hasFDerivAt_coord 2 U
  have hc3 := hasFDerivAt_coord 3 U
  refine ((hc0.mul hc1).add ((hc2.const_mul (3 / 2 : ℝ)).mul hc3)).congr_fderiv ?_
  ext v
  simp [gradEigenval4, mkState, dotProduct, Fin.sum_univ_four]
  ring

/-- The 1st characteristic field is linearly degenerate: $\nabla_{\mathbf{U}}\lambda_1 \cdot
\mathbf{r}_1 = 0$ on $\mathcal{U}$. -/
theorem gradEigenval1_dot_r1 {U : State} (hU : InStateSpace U) :
    dotProduct (gradEigenval1 U) (rightEigenvector1 U) = 0 := by
  have hb0 : U 1 ≠ 0 := hU.2.1.ne'
  simp [gradEigenval1, rightEigenvector1, mkState, dotProduct, Fin.sum_univ_four]
  field_simp
  ring

/-- The 3rd characteristic field is linearly degenerate: $\nabla_{\mathbf{U}}\lambda_3 \cdot
\mathbf{r}_3 = 0$ on $\mathcal{U}$. -/
theorem gradEigenval3_dot_r3 {U : State} (hU : InStateSpace U) :
    dotProduct (gradEigenval3 U) (rightEigenvector3 U) = 0 := by
  have hq0 : U 3 ≠ 0 := hU.2.2.2.1.ne'
  simp [gradEigenval3, rightEigenvector3, mkState, dotProduct, Fin.sum_univ_four]
  field_simp
  ring

/-- Exact directional derivative $\nabla_{\mathbf{U}}\lambda_2 \cdot \mathbf{r}_2 =
\frac{3(f b - 3 g q)}{4 q}$ and strict negativity (hence genuine nonlinearity of the 2nd
characteristic field) on $\mathcal{U}$. -/
theorem gradEigenval2_dot_r2 {U : State} (hU : InStateSpace U) :
    dotProduct (gradEigenval2 U) (rightEigenvector2 U) =
      3 * (U 0 * U 1 - 3 * U 2 * U 3) / (4 * U 3) ∧
    dotProduct (gradEigenval2 U) (rightEigenvector2 U) < 0 := by
  rcases hU with ⟨hf, hb, hg, hq, hfg⟩
  have hf0 : U 0 ≠ 0 := hf.ne'
  have hb0 : U 1 ≠ 0 := hb.ne'
  have hq0 : U 3 ≠ 0 := hq.ne'
  have heq : dotProduct (gradEigenval2 U) (rightEigenvector2 U) =
      3 * (U 0 * U 1 - 3 * U 2 * U 3) / (4 * U 3) := by
    simp [gradEigenval2, rightEigenvector2, mkState, dotProduct, Fin.sum_univ_four]
    field_simp
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hgq : 0 < U 2 * U 3 := mul_pos hg hq
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Exact directional derivative $\nabla_{\mathbf{U}}\lambda_4 \cdot \mathbf{r}_4 = 3 g$ and
strict positivity (hence genuine nonlinearity of the 4th characteristic field) on $\mathcal{U}$. -/
theorem gradEigenval4_dot_r4 {U : State} (hU : InStateSpace U) :
    dotProduct (gradEigenval4 U) (rightEigenvector4 U) = 3 * U 2 ∧
    0 < dotProduct (gradEigenval4 U) (rightEigenvector4 U) := by
  rcases hU with ⟨_, _, hg, hq, _⟩
  have hq0 : U 3 ≠ 0 := hq.ne'
  have heq : dotProduct (gradEigenval4 U) (rightEigenvector4 U) = 3 * U 2 := by
    simp [gradEigenval4, rightEigenvector4, mkState, dotProduct, Fin.sum_univ_four]
    field_simp
    ring
  exact ⟨heq, by rw [heq]; linarith⟩

end Papers.arxiv_2502_17205
