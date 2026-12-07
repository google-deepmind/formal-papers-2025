module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Hu, Shamsulhaq Basir, Inanc Senocak,
   "Conditionally adaptive augmented Lagrangian method for physics-informed learning of forward
   and inverse problems", arXiv:2508.15695 (v2), https://arxiv.org/abs/2508.15695v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15695.Formulation
public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.NumericalAnalysis.NeuralNetwork.FourierFeature
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# PECANN Point-Wise vs. Aggregated Formulations, SA-PINN Comparison, and Fourier Features

Formalization of the point-wise and constraint-aggregated forward/inverse PECANN formulations,
their exact feasibility equivalence and objective scaling, the SA-PINN penalty comparison, the
single Fourier feature embedding, `TauCeti.Neuromanifold.MLPSpec` smoothness, and discrete error
metrics from `arXiv:2508.15695v2` (Sections 3.1–3.2 and Section 4 intro).

## Main declarations

- **Point-wise vs. aggregated forward PECANN**: `pecannPointwiseObjective`,
  `pecannPointwiseConstraints`, `pecannForwardObjective`, `pecannForwardConstraints`,
  `pecannPointwiseObjective_eq_card_mul_forward`, `isFeasible_pecannPointwise_iff_aggregated`.
- **Inverse PECANN & SA-PINN comparison**: `pecannInverseObjective`, `pecannInverseConstraints`,
  `isFeasible_pecannInverse_iff`, `quadraticDistance_penalty_degree`, `saPinnPolyMask`,
  `saPinnObjective`, `saPinnObjective_eq_heteroAugLagrangian_zero_lam`.
- **Fourier features & error metrics**: `fourierFeatureMap`, `fourierFeatureMap_castAdd`,
  `fourierFeatureMap_natAdd`, `fourierFeatureMap_norm_sq`, `contDiff_fourierFeatureMap`,
  `fourierMlpRealize`, `contDiff_mlpSpec_realize`, `contDiff_fourierMlpRealize`,
  `pecannRelativeL2Error`, `pecannMaxAbsError`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2508.15695v2`):
- Section 3.1.1 Eq. (13) (`main.tex:416-423`) & Section 3.1.2 Eq. (14)
  (`main.tex:435-441`): `pecannPointwiseObjective`, `pecannPointwiseConstraints`,
  `pecannForwardObjective`, `pecannForwardConstraints`,
  `pecannPointwiseObjective_eq_card_mul_forward`, `isFeasible_pecannPointwise_iff_aggregated`.
- Section 3.1.3 Eq. (15) (`main.tex:455-462`): `pecannInverseObjective`,
  `pecannInverseConstraints`, `isFeasible_pecannInverse_iff`.
- Section 3.1.4 Eqs. (17), (19) (`main.tex:472-489`):
  `quadraticDistance_penalty_degree`, `saPinnPolyMask`, `saPinnObjective`,
  `saPinnObjective_eq_heteroAugLagrangian_zero_lam`.
- Section 3.2 (`main.tex:521-534`) & Section 4 Eq. (24) (`main.tex:574-579`):
  `fourierFeatureMap`, `fourierFeatureMap_castAdd`, `fourierFeatureMap_natAdd`,
  `fourierFeatureMap_norm_sq`, `contDiff_fourierFeatureMap`, `fourierMlpRealize`,
  `contDiff_mlpSpec_realize`, `contDiff_fourierMlpRealize`, `pecannRelativeL2Error`,
  `pecannMaxAbsError`.

## Formalization notes

None in the sections formalized in this module.
-/

public section

namespace Papers.arxiv_2508_15695

open Matrix Set
open scoped BigOperators Real

section PECANNAndFourierFeatures

/-- Point-wise PECANN objective: unaveraged sum of squared PDE
residuals $\sum_{i=1}^{N_F} \|\mathcal{F}(\mathbf{x}^{(i)}, t^{(i)}; \boldsymbol{\nu},
\theta)\|_2^2$ over interior collocation points. -/
noncomputable def pecannPointwiseObjective {X Y W ι_p : Type*} [SeminormedAddCommGroup W]
    [Fintype ι_p] (D : (X → Y) → X → W) (f : X → W) (pts_p : ι_p → X) (u : X → Y) : ℝ :=
  ∑ i : ι_p, ‖NeuralNetwork.physicsResidual D f u (pts_p i)‖ ^ 2

/-- Definitional unfolding of `pecannPointwiseObjective`. -/
theorem pecannPointwiseObjective_def {X Y W ι_p : Type*} [SeminormedAddCommGroup W]
    [Fintype ι_p] (D : (X → Y) → X → W) (f : X → W) (pts_p : ι_p → X) (u : X → Y) :
    pecannPointwiseObjective D f pts_p u =
      ∑ i : ι_p, ‖NeuralNetwork.physicsResidual D f u (pts_p i)‖ ^ 2 := by rfl

/-- Point-wise PECANN boundary and initial constraints with
quadratic distance $\phi(\cdot) = \|\cdot\|^2$, indexed by `ι_b ⊕ ι_i`: `Sum.inl j` enforces
$\|\mathcal{B}(u)(\mathbf{x}_b^{(j)}) - g(\mathbf{x}_b^{(j)})\|^2 = 0$ and `Sum.inr k` enforces
$\|\mathcal{I}(u)(\mathbf{x}_i^{(k)}) - h(\mathbf{x}_i^{(k)})\|^2 = 0$. -/
noncomputable def pecannPointwiseConstraints {X Y B B₀ ι_b ι_i : Type*}
    [SeminormedAddCommGroup B] [SeminormedAddCommGroup B₀]
    (B_op : (X → Y) → X → B) (g : X → B) (pts_b : ι_b → X)
    (I_op : (X → Y) → X → B₀) (h : X → B₀) (pts_i : ι_i → X)
    (u : X → Y) (idx : ι_b ⊕ ι_i) : ℝ :=
  match idx with
  | Sum.inl j => ‖B_op u (pts_b j) - g (pts_b j)‖ ^ 2
  | Sum.inr k => ‖I_op u (pts_i k) - h (pts_i k)‖ ^ 2

/-- Definitional evaluation of `pecannPointwiseConstraints` at a boundary point `Sum.inl j`. -/
@[simp, grind =]
theorem pecannPointwiseConstraints_inl {X Y B B₀ ι_b ι_i : Type*}
    [SeminormedAddCommGroup B] [SeminormedAddCommGroup B₀]
    (B_op : (X → Y) → X → B) (g : X → B) (pts_b : ι_b → X) (I_op : (X → Y) → X → B₀)
    (h : X → B₀) (pts_i : ι_i → X) (u : X → Y) (j : ι_b) :
    pecannPointwiseConstraints B_op g pts_b I_op h pts_i u (Sum.inl j) =
      ‖B_op u (pts_b j) - g (pts_b j)‖ ^ 2 := by rfl

/-- Definitional evaluation of `pecannPointwiseConstraints` at an initial point `Sum.inr k`. -/
@[simp, grind =]
theorem pecannPointwiseConstraints_inr {X Y B B₀ ι_b ι_i : Type*}
    [SeminormedAddCommGroup B] [SeminormedAddCommGroup B₀]
    (B_op : (X → Y) → X → B) (g : X → B) (pts_b : ι_b → X) (I_op : (X → Y) → X → B₀)
    (h : X → B₀) (pts_i : ι_i → X) (u : X → Y) (k : ι_i) :
    pecannPointwiseConstraints B_op g pts_b I_op h pts_i u (Sum.inr k) =
      ‖I_op u (pts_i k) - h (pts_i k)‖ ^ 2 := by rfl

section AggregatedAndInversePECANN

variable {X Y W B : Type*} [SeminormedAddCommGroup W] [SeminormedAddCommGroup B]
variable {ι_p ι_b ι_d : Type*} [Fintype ι_p] [Fintype ι_b] [Fintype ι_d]

/-- Forward PECANN objective: averaged squared PDE residual loss
`NeuralNetwork.physicsLoss` over interior collocation points. -/
noncomputable def pecannForwardObjective (D : (X → Y) → X → W) (f : X → W)
    (pts_p : ι_p → X) (u : X → Y) : ℝ :=
  NeuralNetwork.physicsLoss D f pts_p u

/-- Definitional unfolding of `pecannForwardObjective`. -/
theorem pecannForwardObjective_def (D : (X → Y) → X → W) (f : X → W)
    (pts_p : ι_p → X) (u : X → Y) :
    pecannForwardObjective D f pts_p u = NeuralNetwork.physicsLoss D f pts_p u := by rfl

/-- Forward PECANN aggregated constraints indexed by `Fin 2`:
constraint `0` is the averaged boundary loss and constraint `1` is the averaged initial-condition
loss, both represented using `NeuralNetwork.boundaryLoss`. -/
noncomputable def pecannForwardConstraints {B₀ : Type*} [SeminormedAddCommGroup B₀]
    {ι_i : Type*} [Fintype ι_i]
    (B_op : (X → Y) → X → B) (g : X → B) (pts_b : ι_b → X)
    (I_op : (X → Y) → X → B₀) (h : X → B₀) (pts_i : ι_i → X)
    (u : X → Y) (idx : Fin 2) : ℝ :=
  match idx with
  | 0 => NeuralNetwork.boundaryLoss B_op g pts_b u
  | 1 => NeuralNetwork.boundaryLoss I_op h pts_i u

/-- Definitional unfolding of `pecannForwardConstraints` at index `0` (boundary constraint). -/
@[simp, grind =]
theorem pecannForwardConstraints_zero {B₀ : Type*} [SeminormedAddCommGroup B₀] {ι_i : Type*}
    [Fintype ι_i] (B_op : (X → Y) → X → B) (g : X → B) (pts_b : ι_b → X)
    (I_op : (X → Y) → X → B₀) (h : X → B₀) (pts_i : ι_i → X) (u : X → Y) :
    pecannForwardConstraints B_op g pts_b I_op h pts_i u 0 =
      NeuralNetwork.boundaryLoss B_op g pts_b u := by rfl

/-- Definitional unfolding of `pecannForwardConstraints` at index `1` (initial constraint). -/
@[simp, grind =]
theorem pecannForwardConstraints_one {B₀ : Type*} [SeminormedAddCommGroup B₀] {ι_i : Type*}
    [Fintype ι_i] (B_op : (X → Y) → X → B) (g : X → B) (pts_b : ι_b → X)
    (I_op : (X → Y) → X → B₀) (h : X → B₀) (pts_i : ι_i → X) (u : X → Y) :
    pecannForwardConstraints B_op g pts_b I_op h pts_i u 1 =
      NeuralNetwork.boundaryLoss I_op h pts_i u := by rfl

/-- Inverse PECANN objective: averaged squared observational data
loss `NeuralNetwork.dataLoss` on noisy measurements `(obs_x, obs_u)`. -/
noncomputable def pecannInverseObjective [SeminormedAddCommGroup Y]
    (obs_x : ι_d → X) (obs_u : ι_d → Y) (u : X → Y) : ℝ :=
  NeuralNetwork.dataLoss obs_x obs_u u

/-- Definitional unfolding of `pecannInverseObjective`. -/
theorem pecannInverseObjective_def [SeminormedAddCommGroup Y]
    (obs_x : ι_d → X) (obs_u : ι_d → Y) (u : X → Y) :
    pecannInverseObjective obs_x obs_u u = NeuralNetwork.dataLoss obs_x obs_u u := by rfl

/-- Inverse PECANN aggregated constraints indexed by `Fin 3`:
PDE physics residual loss (`0`), boundary loss (`1`), and initial-condition loss (`2`). -/
noncomputable def pecannInverseConstraints {B₀ : Type*} [SeminormedAddCommGroup B₀]
    {ι_i : Type*} [Fintype ι_i]
    (D : (X → Y) → X → W) (f : X → W) (pts_p : ι_p → X)
    (B_op : (X → Y) → X → B) (g : X → B) (pts_b : ι_b → X)
    (I_op : (X → Y) → X → B₀) (h : X → B₀) (pts_i : ι_i → X)
    (u : X → Y) (idx : Fin 3) : ℝ :=
  match idx with
  | 0 => NeuralNetwork.physicsLoss D f pts_p u
  | 1 => NeuralNetwork.boundaryLoss B_op g pts_b u
  | 2 => NeuralNetwork.boundaryLoss I_op h pts_i u

/-- Definitional evaluation of `pecannInverseConstraints` at index `0` (PDE residual). -/
@[simp, grind =]
theorem pecannInverseConstraints_zero {B₀ : Type*} [SeminormedAddCommGroup B₀] {ι_i : Type*}
    [Fintype ι_i] (D : (X → Y) → X → W) (f : X → W) (pts_p : ι_p → X)
    (B_op : (X → Y) → X → B) (g : X → B) (pts_b : ι_b → X)
    (I_op : (X → Y) → X → B₀) (h : X → B₀) (pts_i : ι_i → X) (u : X → Y) :
    pecannInverseConstraints D f pts_p B_op g pts_b I_op h pts_i u 0 =
      NeuralNetwork.physicsLoss D f pts_p u := by rfl

/-- Definitional evaluation of `pecannInverseConstraints` at index `1` (boundary condition). -/
@[simp, grind =]
theorem pecannInverseConstraints_one {B₀ : Type*} [SeminormedAddCommGroup B₀] {ι_i : Type*}
    [Fintype ι_i] (D : (X → Y) → X → W) (f : X → W) (pts_p : ι_p → X)
    (B_op : (X → Y) → X → B) (g : X → B) (pts_b : ι_b → X)
    (I_op : (X → Y) → X → B₀) (h : X → B₀) (pts_i : ι_i → X) (u : X → Y) :
    pecannInverseConstraints D f pts_p B_op g pts_b I_op h pts_i u 1 =
      NeuralNetwork.boundaryLoss B_op g pts_b u := by rfl

/-- Definitional evaluation of `pecannInverseConstraints` at index `2` (initial condition). -/
@[simp, grind =]
theorem pecannInverseConstraints_two {B₀ : Type*} [SeminormedAddCommGroup B₀] {ι_i : Type*}
    [Fintype ι_i] (D : (X → Y) → X → W) (f : X → W) (pts_p : ι_p → X)
    (B_op : (X → Y) → X → B) (g : X → B) (pts_b : ι_b → X)
    (I_op : (X → Y) → X → B₀) (h : X → B₀) (pts_i : ι_i → X) (u : X → Y) :
    pecannInverseConstraints D f pts_p B_op g pts_b I_op h pts_i u 2 =
      NeuralNetwork.boundaryLoss I_op h pts_i u := by rfl

end AggregatedAndInversePECANN

/-- Exact scaling relation between the point-wise objective and
the aggregated objective:
$\mathcal{J}_{\mathrm{pw}}(u) = N_F \mathcal{J}_{\mathrm{avg}}(u)$ on nonempty interior grids. -/
theorem pecannPointwiseObjective_eq_card_mul_forward {X Y W ι_p : Type*}
    [SeminormedAddCommGroup W] [Fintype ι_p] [Nonempty ι_p]
    (D : (X → Y) → X → W) (f : X → W) (pts_p : ι_p → X) (u : X → Y) :
    pecannPointwiseObjective D f pts_p u =
      (Fintype.card ι_p : ℝ) * pecannForwardObjective D f pts_p u := by
  have hcard : (Fintype.card ι_p : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [pecannPointwiseObjective_def, pecannForwardObjective_def, NeuralNetwork.physicsLoss_def]
  field_simp [hcard]

/-- **Exact feasibility equivalence** between the original point-wise PECANN formulation and the
revised constraint-aggregation PECANN formulation: on nonempty finite boundary and initial
collocation grids with
normed trace spaces, `u` is feasible for `pecannPointwiseConstraints` if and only if `u` is
feasible for `pecannForwardConstraints`. -/
theorem isFeasible_pecannPointwise_iff_aggregated {X Y W B B₀ ι_p ι_b ι_i : Type*}
    [SeminormedAddCommGroup W] [NormedAddCommGroup B] [NormedAddCommGroup B₀]
    [Fintype ι_p] [Fintype ι_b] [Fintype ι_i] [Nonempty ι_b] [Nonempty ι_i]
    (D : (X → Y) → X → W) (f : X → W) (pts_p : ι_p → X)
    (B_op : (X → Y) → X → B) (g : X → B) (pts_b : ι_b → X)
    (I_op : (X → Y) → X → B₀) (h : X → B₀) (pts_i : ι_i → X) (u : X → Y) :
    (eqConstrainedProgram (pecannPointwiseObjective D f pts_p)
        (fun idx u ↦ pecannPointwiseConstraints B_op g pts_b I_op h pts_i u idx)).IsFeasible u ↔
      (eqConstrainedProgram (pecannForwardObjective D f pts_p)
        (fun idx u ↦ pecannForwardConstraints B_op g pts_b I_op h pts_i u idx)).IsFeasible u := by
  rw [isFeasible_eqConstrainedProgram_iff, isFeasible_eqConstrainedProgram_iff, Sum.forall,
    Fin.forall_fin_two, pecannForwardConstraints_zero, pecannForwardConstraints_one,
    NeuralNetwork.boundaryLoss_eq_zero_iff, NeuralNetwork.boundaryLoss_eq_zero_iff]
  simp only [pecannPointwiseConstraints_inl, pecannPointwiseConstraints_inr,
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- **Exact feasibility characterization for the inverse PECANN formulation**: on nonempty
finite interior, boundary, and initial collocation
grids with normed residual and trace spaces, `u` is feasible for `pecannInverseConstraints` if and
only if the PDE residual, boundary condition, and initial condition vanish at every collocation
point. -/
theorem isFeasible_pecannInverse_iff {X Y W B B₀ ι_p ι_b ι_i ι_d : Type*}
    [SeminormedAddCommGroup Y] [NormedAddCommGroup W] [NormedAddCommGroup B]
    [NormedAddCommGroup B₀] [Fintype ι_p] [Fintype ι_b] [Fintype ι_i] [Fintype ι_d]
    [Nonempty ι_p] [Nonempty ι_b] [Nonempty ι_i]
    (obs_x : ι_d → X) (obs_u : ι_d → Y)
    (D : (X → Y) → X → W) (f : X → W) (pts_p : ι_p → X)
    (B_op : (X → Y) → X → B) (g : X → B) (pts_b : ι_b → X)
    (I_op : (X → Y) → X → B₀) (h : X → B₀) (pts_i : ι_i → X) (u : X → Y) :
    (eqConstrainedProgram (pecannInverseObjective obs_x obs_u)
        (fun idx u ↦ pecannInverseConstraints D f pts_p B_op g pts_b I_op h pts_i u idx)).IsFeasible
        u ↔
      (∀ i, D u (pts_p i) = f (pts_p i)) ∧
        (∀ j, B_op u (pts_b j) = g (pts_b j)) ∧
        (∀ k, I_op u (pts_i k) = h (pts_i k)) := by
  rw [isFeasible_eqConstrainedProgram_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    pecannInverseConstraints_zero, pecannInverseConstraints_one, pecannInverseConstraints_two,
    NeuralNetwork.physicsLoss_eq_zero_iff, NeuralNetwork.boundaryLoss_eq_zero_iff]

/-- Penalty exponent scaling: under quadratic distance
$\phi(\cdot) = \|\cdot\|^2$, `heteroAugLagrangian` at zero multipliers penalizes the residual as
$\frac{1}{2}\mu_B \|r(\theta)\|^4$, whereas absolute distance $\phi(\cdot) = \|\cdot\|$ penalizes
$\frac{1}{2}\mu_B \|r(\theta)\|^2$. -/
theorem quadraticDistance_penalty_degree {E' B' : Type*} [SeminormedAddCommGroup B']
    (J : E' → ℝ) (r : E' → B') (θ : E') (μB : ℝ) :
    heteroAugLagrangian J (fun (_ : Fin 1) θ' ↦ ‖r θ'‖ ^ 2) θ 0 (fun _ ↦ μB) =
        J θ + (1 / 2 : ℝ) * μB * ‖r θ‖ ^ 4 ∧
      heteroAugLagrangian J (fun (_ : Fin 1) θ' ↦ ‖r θ'‖) θ 0 (fun _ ↦ μB) =
        J θ + (1 / 2 : ℝ) * μB * ‖r θ‖ ^ 2 := by
  constructor <;> simp [heteroAugLagrangian_def] <;> ring

/-- Polynomial mask function $m_j(\omega) = c \, \omega_j^q$ used in SA-PINN. -/
def saPinnPolyMask {ι : Type*} (c : ℝ) (q : ℕ) (ω : ι → ℝ) (i : ι) : ℝ :=
  c * ω i ^ q

/-- Definitional unfolding of `saPinnPolyMask`. -/
theorem saPinnPolyMask_def {ι : Type*} (c : ℝ) (q : ℕ) (ω : ι → ℝ) (i : ι) :
    saPinnPolyMask c q ω i = c * ω i ^ q := by rfl

/-- SA-PINN minimax objective:
$J(\theta) + \sum_i m_i(\omega) C_i(\theta)^2$, lacking the linear Lagrange-multiplier term
present in `heteroAugLagrangian`. -/
def saPinnObjective {E' ι : Type*} [Fintype ι] (J : E' → ℝ) (C : ι → E' → ℝ)
    (m : (ι → ℝ) → ι → ℝ) (θ : E') (ω : ι → ℝ) : ℝ :=
  J θ + ∑ i : ι, m ω i * C i θ ^ 2

/-- Definitional unfolding of `saPinnObjective`. -/
theorem saPinnObjective_def {E' ι : Type*} [Fintype ι] (J : E' → ℝ) (C : ι → E' → ℝ)
    (m : (ι → ℝ) → ι → ℝ) (θ : E') (ω : ι → ℝ) :
    saPinnObjective J C m θ ω = J θ + ∑ i : ι, m ω i * C i θ ^ 2 := by rfl

/-- Exact bridge between SA-PINN and `heteroAugLagrangian`: `saPinnObjective` coincides with
`heteroAugLagrangian` at zero Lagrange multipliers `lam = 0` and penalty vector `2 • m ω`. -/
theorem saPinnObjective_eq_heteroAugLagrangian_zero_lam {E' ι : Type*} [Fintype ι]
    (J : E' → ℝ) (C : ι → E' → ℝ) (m : (ι → ℝ) → ι → ℝ) (θ : E') (ω : ι → ℝ) :
    saPinnObjective J C m θ ω =
      heteroAugLagrangian J C θ 0 (fun i ↦ 2 * m ω i) := by
  simp only [saPinnObjective_def, heteroAugLagrangian_def, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Single Fourier feature mapping $\gamma(\mathbf{x}) = (\cos(2 \pi B \mathbf{x}),
\sin(2 \pi B \mathbf{x}))$ (Section 3.2) for feature matrix `Bmat : Matrix (Fin m) (Fin d) ℝ`,
defined via the canonical `NeuralNetwork.fourierFeatureMap` carrier. -/
noncomputable def fourierFeatureMap {m d : ℕ} (Bmat : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) : Fin (2 * m) → ℝ :=
  NeuralNetwork.fourierFeatureMap ((2 * Real.pi) • Bmat) x

/-- Definitional unfolding of `fourierFeatureMap`. -/
theorem fourierFeatureMap_def {m d : ℕ} (Bmat : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) :
    fourierFeatureMap Bmat x =
      NeuralNetwork.fourierFeatureMap ((2 * Real.pi) • Bmat) x := by rfl

/-- Cosine block coordinate evaluation of `fourierFeatureMap`. -/
theorem fourierFeatureMap_castAdd {m d : ℕ} (Bmat : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) (i : Fin m) :
    fourierFeatureMap Bmat x ((Fin.castAdd m i).cast (Nat.two_mul m).symm) =
      Real.cos (2 * Real.pi * (Bmat *ᵥ x) i) := by
  rw [fourierFeatureMap_def, NeuralNetwork.fourierFeatureMap_castAdd, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul]

/-- Sine block coordinate evaluation of `fourierFeatureMap`. -/
theorem fourierFeatureMap_natAdd {m d : ℕ} (Bmat : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) (i : Fin m) :
    fourierFeatureMap Bmat x ((i.addNat m).cast (Nat.two_mul m).symm) =
      Real.sin (2 * Real.pi * (Bmat *ᵥ x) i) := by
  rw [fourierFeatureMap_def, NeuralNetwork.fourierFeatureMap_natAdd, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul]

/-- Every Fourier feature vector $\gamma(\mathbf{x})$ lies on the sphere of radius $\sqrt{m}$:
$\sum_{k} \gamma(\mathbf{x})_k^2 = m$, recalled from `NeuralNetwork.sum_sq_fourierFeatureMap`. -/
theorem fourierFeatureMap_norm_sq {m d : ℕ} (Bmat : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) :
    ∑ k : Fin (2 * m), fourierFeatureMap Bmat x k ^ 2 = (m : ℝ) :=
  NeuralNetwork.sum_sq_fourierFeatureMap ((2 * Real.pi) • Bmat) x

/-- Smoothness (`ContDiff ℝ k`) of the single Fourier feature embedding `fourierFeatureMap Bmat`
for every regularity order `k`, recalled from `NeuralNetwork.contDiff_fourierFeatureMap`. -/
theorem contDiff_fourierFeatureMap {m d : ℕ} (Bmat : Matrix (Fin m) (Fin d) ℝ)
    {k : WithTop ℕ∞} : ContDiff ℝ k (fourierFeatureMap Bmat) :=
  NeuralNetwork.contDiff_fourierFeatureMap ((2 * Real.pi) • Bmat)

/-- Composition of `fourierFeatureMap` with a `TauCeti.Neuromanifold.MLPSpec` network of input
width `2 * m`. -/
noncomputable def fourierMlpRealize {m d L : ℕ} (Bmat : Matrix (Fin m) (Fin d) ℝ)
    (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (hwidth : A.width 0 = 2 * m)
    (θ : A.Parameters) (x : Fin d → ℝ) : Fin (A.width (Fin.last L)) → ℝ :=
  A.realize θ fun k ↦ fourierFeatureMap Bmat x (k.cast hwidth)

/-- Definitional unfolding of `fourierMlpRealize`. -/
theorem fourierMlpRealize_def {m d L : ℕ} (Bmat : Matrix (Fin m) (Fin d) ℝ)
    (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (hwidth : A.width 0 = 2 * m)
    (θ : A.Parameters) (x : Fin d → ℝ) :
    fourierMlpRealize Bmat A hwidth θ x =
      A.realize θ fun k ↦ fourierFeatureMap Bmat x (k.cast hwidth) := by rfl

private theorem contDiff_mlpSpec_evalPrefix {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : A.Parameters) {k : WithTop ℕ∞} (hact : ∀ i : Fin (L - 1), ContDiff ℝ k (A.activation i))
    (r : Fin (L + 1)) : ContDiff ℝ k (fun x ↦ A.evalPrefix θ x r) := by
  induction r using Fin.induction with
  | zero =>
    rw [show (fun x : Fin (A.width 0) → ℝ ↦ A.evalPrefix θ x 0) = id from
      funext fun x ↦ A.evalPrefix_zero θ x]
    exact contDiff_id
  | succ i ih =>
    simp_rw [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ]
    refine contDiff_pi.mpr fun j ↦ ?_
    have hlayer : ContDiff ℝ k (A.layerActivation i) := by
      by_cases hi : i.val + 1 < L
      · rw [A.layerActivation_of_lt i hi]; exact hact ⟨i.val, by omega⟩
      · rw [A.layerActivation_of_val_add_one_eq i (by omega)]; exact contDiff_id
    have haff : ContDiff ℝ k (fun x ↦ ((θ i).1 *ᵥ A.evalPrefix θ x i.castSucc) j +
        (θ i).2 j) := by
      rw [show (fun x ↦ ((θ i).1 *ᵥ A.evalPrefix θ x i.castSucc) j + (θ i).2 j) =
          fun x ↦ (∑ l : Fin (A.width i.castSucc), (θ i).1 j l * A.evalPrefix θ x i.castSucc l) +
            (θ i).2 j from funext fun x ↦ by simp [Matrix.mulVec, dotProduct]]
      exact (ContDiff.sum fun l _ ↦
        contDiff_const.mul ((contDiff_apply ℝ (fun _ ↦ ℝ) l).comp ih)).add contDiff_const
    exact hlayer.comp haff

/-- Smoothness (`ContDiff ℝ k`) of a `TauCeti.Neuromanifold.MLPSpec` realization whenever all
hidden activations are `ContDiff ℝ k` (e.g. `Real.tanh`). -/
theorem contDiff_mlpSpec_realize {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : A.Parameters) {k : WithTop ℕ∞}
    (hact : ∀ i : Fin (L - 1), ContDiff ℝ k (A.activation i)) :
    ContDiff ℝ k (A.realize θ) := by
  rw [show A.realize θ = fun x ↦ A.evalPrefix θ x (Fin.last L) from funext (A.realize_def θ)]
  exact contDiff_mlpSpec_evalPrefix A θ hact (Fin.last L)

/-- Smoothness (`ContDiff ℝ k`) of the Fourier-featured network `fourierMlpRealize` for every
`Real.tanh`-activated `TauCeti.Neuromanifold.MLPSpec` architecture. -/
theorem contDiff_fourierMlpRealize {m d L : ℕ} (Bmat : Matrix (Fin m) (Fin d) ℝ)
    (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (hwidth : A.width 0 = 2 * m)
    (hact : ∀ i : Fin (L - 1), A.activation i = Real.tanh)
    (θ : A.Parameters) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fourierMlpRealize Bmat A hwidth θ) :=
  (contDiff_mlpSpec_realize A θ fun i ↦ (hact i) ▸ NeuralNetwork.contDiff_tanh).comp
    (contDiff_pi.mpr fun _ ↦
      (contDiff_apply ℝ (fun _ : Fin (2 * m) ↦ ℝ) _).comp (contDiff_fourierFeatureMap Bmat))

/-- Relative discrete $\ell^2$ error metric $\mathcal{E}_r(\hat{u}, u)$. -/
noncomputable def pecannRelativeL2Error {ι : Type*} [Fintype ι] (uHat u : ι → ℝ) : ℝ :=
  NumericalAnalysis.relativeL2Error u uHat

/-- Definitional unfolding of `pecannRelativeL2Error`. -/
theorem pecannRelativeL2Error_def {ι : Type*} [Fintype ι] (uHat u : ι → ℝ) :
    pecannRelativeL2Error uHat u = NumericalAnalysis.relativeL2Error u uHat := by rfl

/-- Maximum discrete $\ell^\infty$ error metric $\mathcal{E}_\infty(\hat{u}, u)$. -/
noncomputable def pecannMaxAbsError {ι : Type*} [Fintype ι] [Nonempty ι] (uHat u : ι → ℝ) : ℝ :=
  NeuralNetwork.maxAbsError uHat u

/-- Definitional unfolding of `pecannMaxAbsError`. -/
theorem pecannMaxAbsError_def {ι : Type*} [Fintype ι] [Nonempty ι] (uHat u : ι → ℝ) :
    pecannMaxAbsError uHat u = NeuralNetwork.maxAbsError uHat u := by rfl

end PECANNAndFourierFeatures

end Papers.arxiv_2508_15695
