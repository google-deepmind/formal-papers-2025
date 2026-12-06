module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minseok Kim, Yeongjong Kim, Yeoneung Kim,
   "Physics-Informed Neural Networks for Optimal Vaccination Plan in SIR Epidemic Models",
   arXiv:2502.19890 (v1), https://arxiv.org/abs/2502.19890, DOI:
   https://doi.org/10.3934/mbe.2025059. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Viscosity.Semijet
public import Papers.arxiv_2502_19890.EradicationTime

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Hamilton–Jacobi–Bellman Viscosity Characterization of Minimum Eradication Time

This module formalizes Section 2.1 (Theorem 1, `\eqref{eq:hj}`) and the nonlinear and linear
Hamilton–Jacobi–Bellman (HJB) differential operators $\mathcal{D}$ and $\mathcal{D}^0$ from
Sections 2.1–3.1 of Kim, Kim, and Kim, *Physics-Informed Neural Networks for Optimal Vaccination
Plan in SIR Epidemic Models* (`arXiv:2502.19890v1`).

## Main declarations

* `Papers.arxiv_2502_19890.sirClosedDomain`, `sirOpenDomain`, `sirDirichletBoundary`:
  closed state domain $[0, \infty) \times [\mu, \infty)$, open interior
  $\Omega = (0, \infty) \times (\mu, \infty)$, and exit boundary
  $(\{0\} \times [\mu, \infty)) \cup ([0, \gamma / \beta] \times \{\mu\})$.
* `Papers.arxiv_2502_19890.hjbHamiltonian`, `linearHamiltonian`, `hjbOperator`,
  `linearTransportOperator`: nonlinear HJB Hamiltonian and operator $\mathcal{D}$ (`\eqref{eq:hj}`,
  `main.tex:309`) and linear immediate-vaccination transport operator $\mathcal{D}^0$
  (`\eqref{eq:u0}`, `main.tex:250`).
* `Papers.arxiv_2502_19890.IsHJBViscositySubsol`, `IsHJBViscositySupersol`, `IsHJBViscositySol`:
  first-order Crandall–Lions viscosity solution predicates built on
  `TauCeti.PDE.TouchesFromAboveOn` and `TauCeti.PDE.TouchesFromBelowOn`, together with classical
  $C^1$ equivalence `isHJBViscositySol_iff_classical`.
* `Papers.arxiv_2502_19890.continuousOn_eradicationTimeVec_immediate`,
  `continuousOn_minEradicationTimeVec`: continuity of $u^{r_0}$ and $u$ on
  $[0, \infty) \times [\mu, \infty)$ (including the characteristic tangency point
  $(\gamma / \beta, \mu)$).
* `Papers.arxiv_2502_19890.isHJBViscositySol_minEradicationTimeVec`: existence half of
  **Theorem 1** (`main.tex:185-198`), establishing that $u$ is a Crandall–Lions viscosity
  solution of $\mathcal{D}[u] = 1$ on $(0, \infty) \times (\mu, \infty)$.

## Source correspondence

* `main.tex` (`arXiv:2502.19890v1`):
  - Section 2.1, Theorem 1 (`main.tex:185-198`, `\eqref{eq:hj}`):
    `minEradicationTimeVec_isUniqueViscositySol`.
  - Section 2.2 (`main.tex:250`, `\eqref{eq:u0}`): `linearTransportOperator`.
  - Section 3.1 (`main.tex:309`): `hjbOperator`.
-/

namespace Papers.arxiv_2502_19890

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient

public section

/-! ### 1. State Domains, HJB Hamiltonian, and Differential Operators -/

/-- Closed epidemic domain $[0, \infty) \times [\mu, \infty) \subseteq \mathbb{R}^2$. -/
def sirClosedDomain (μ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | 0 ≤ z 0 ∧ μ ≤ z 1}

/-- Open epidemic interior $\Omega = (0, \infty) \times (\mu, \infty) \subseteq \mathbb{R}^2$. -/
def sirOpenDomain (μ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | 0 < z 0 ∧ μ < z 1}

/-- Exit Dirichlet boundary $(\{0\} \times [\mu, \infty)) \cup ([0, \gamma / \beta] \times \{\mu\})$
for the minimum eradication time problem (`main.tex:191-197`). -/
def sirDirichletBoundary (β γ μ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | (z 0 = 0 ∧ μ ≤ z 1) ∨ (0 ≤ z 0 ∧ z 0 ≤ γ / β ∧ z 1 = μ)}

/-- Definitional expansion of `sirClosedDomain`. -/
lemma sirClosedDomain_def (μ : ℝ) :
    sirClosedDomain μ = {z | 0 ≤ z 0 ∧ μ ≤ z 1} := by rfl

/-- Definitional expansion of `sirOpenDomain`. -/
lemma sirOpenDomain_def (μ : ℝ) :
    sirOpenDomain μ = {z | 0 < z 0 ∧ μ < z 1} := by rfl

/-- Definitional expansion of `sirDirichletBoundary`. -/
lemma sirDirichletBoundary_def (β γ μ : ℝ) :
    sirDirichletBoundary β γ μ =
      {z | (z 0 = 0 ∧ μ ≤ z 1) ∨ (0 ≤ z 0 ∧ z 0 ≤ γ / β ∧ z 1 = μ)} := by rfl

@[simp]
lemma mem_sirClosedDomain_iff {μ : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ sirClosedDomain μ ↔ 0 ≤ z 0 ∧ μ ≤ z 1 := by rfl

@[simp]
lemma mem_sirOpenDomain_iff {μ : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ sirOpenDomain μ ↔ 0 < z 0 ∧ μ < z 1 := by rfl

@[simp]
lemma mem_sirDirichletBoundary_iff {β γ μ : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ sirDirichletBoundary β γ μ ↔
      (z 0 = 0 ∧ μ ≤ z 1) ∨ (0 ≤ z 0 ∧ z 0 ≤ γ / β ∧ z 1 = μ) := by rfl

private lemma continuous_coord (i : Fin 2) :
    Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z i := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) = ⇑(coordCLM i) :=
    funext fun z ↦ (coordCLM_apply i z).symm
  rw [heq]
  exact (coordCLM i).continuous

/-- Openness of `sirOpenDomain μ`. -/
theorem isOpen_sirOpenDomain (μ : ℝ) : IsOpen (sirOpenDomain μ) :=
  (isOpen_lt continuous_const (continuous_coord 0)).inter
    (isOpen_lt continuous_const (continuous_coord 1))

/-- Closedness of `sirClosedDomain μ`. -/
theorem isClosed_sirClosedDomain (μ : ℝ) : IsClosed (sirClosedDomain μ) :=
  (isClosed_le continuous_const (continuous_coord 0)).inter
    (isClosed_le continuous_const (continuous_coord 1))

/-- Inclusion `sirOpenDomain μ ⊆ sirClosedDomain μ`. -/
lemma sirOpenDomain_subset_sirClosedDomain (μ : ℝ) :
    sirOpenDomain μ ⊆ sirClosedDomain μ := fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩

/-- Inclusion `sirDirichletBoundary β γ μ ⊆ sirClosedDomain μ`. -/
lemma sirDirichletBoundary_subset_sirClosedDomain (β γ μ : ℝ) :
    sirDirichletBoundary β γ μ ⊆ sirClosedDomain μ := by
  rintro z (⟨h0, h1⟩ | ⟨h0, _, h1⟩)
  · exact ⟨h0.ge, h1⟩
  · exact ⟨h0, h1.ge⟩

/-- Autonomous SIR velocity vector $(-\beta z_0 z_1 - c z_0,\, (\beta z_0 - \gamma) z_1)$ under
constant vaccination rate $c \in \mathbb{R}$. -/
noncomputable def sirConstVel (β γ c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  stateVec (-β * z 0 * z 1 - c * z 0) (β * z 0 * z 1 - γ * z 1)

/-- Definitional expansion of `sirConstVel`. -/
lemma sirConstVel_def (β γ c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    sirConstVel β γ c z = stateVec (-β * z 0 * z 1 - c * z 0) (β * z 0 * z 1 - γ * z 1) := by rfl

@[simp]
lemma sirConstVel_zero_coord (β γ c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    sirConstVel β γ c z 0 = -β * z 0 * z 1 - c * z 0 := by simp [sirConstVel]

@[simp]
lemma sirConstVel_one_coord (β γ c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    sirConstVel β γ c z 1 = β * z 0 * z 1 - γ * z 1 := by simp [sirConstVel]

/-- Nonlinear HJB Hamiltonian (`\eqref{eq:hj}`, `main.tex:188, 309`)
$$H(z, p) = \beta z_0 z_1 p_0 + z_0 \max(p_0, 0) + (\gamma - \beta z_0) z_1 p_1.$$ -/
noncomputable def hjbHamiltonian (β γ : ℝ) (z p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  β * z 0 * z 1 * p 0 + z 0 * max (p 0) 0 + (γ - β * z 0) * z 1 * p 1

/-- Definitional expansion of `hjbHamiltonian`. -/
lemma hjbHamiltonian_def (β γ : ℝ) (z p : EuclideanSpace ℝ (Fin 2)) :
    hjbHamiltonian β γ z p =
      β * z 0 * z 1 * p 0 + z 0 * max (p 0) 0 + (γ - β * z 0) * z 1 * p 1 := by rfl

/-- Linear immediate-vaccination Hamiltonian (`\eqref{eq:u0}`, `main.tex:250`)
$$H^0(z, p) = (\beta z_1 + 1) z_0 p_0 + (\gamma - \beta z_0) z_1 p_1.$$ -/
noncomputable def linearHamiltonian (β γ : ℝ) (z p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (β * z 1 + 1) * z 0 * p 0 + (γ - β * z 0) * z 1 * p 1

/-- Definitional expansion of `linearHamiltonian`. -/
lemma linearHamiltonian_def (β γ : ℝ) (z p : EuclideanSpace ℝ (Fin 2)) :
    linearHamiltonian β γ z p =
      (β * z 1 + 1) * z 0 * p 0 + (γ - β * z 0) * z 1 * p 1 := by rfl

/-- Nonlinear HJB operator $\mathcal{D}[v](z) = H(z, \nabla v(z))$ (`main.tex:309`). -/
noncomputable def hjbOperator (β γ : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  hjbHamiltonian β γ z (∇ v z)

/-- Definitional expansion of `hjbOperator`. -/
lemma hjbOperator_def (β γ : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    hjbOperator β γ v z = hjbHamiltonian β γ z (∇ v z) := by rfl

/-- Linear transport operator $\mathcal{D}^0[v](z) = H^0(z, \nabla v(z))$ (`\eqref{eq:u0}`,
`main.tex:250`). -/
noncomputable def linearTransportOperator (β γ : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  linearHamiltonian β γ z (∇ v z)

/-- Definitional expansion of `linearTransportOperator`. -/
lemma linearTransportOperator_def (β γ : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    linearTransportOperator β γ v z = linearHamiltonian β γ z (∇ v z) := by rfl

/-- Vector-argument wrapper for `eradicationTime` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def eradicationTimeVec (β γ μ : ℝ) (r : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  eradicationTime β γ μ r (z 0) (z 1)

/-- Definitional expansion of `eradicationTimeVec`. -/
lemma eradicationTimeVec_def (β γ μ : ℝ) (r : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    eradicationTimeVec β γ μ r z = eradicationTime β γ μ r (z 0) (z 1) := by rfl

@[simp]
lemma eradicationTimeVec_stateVec (β γ μ : ℝ) (r : ℝ → ℝ) (x y : ℝ) :
    eradicationTimeVec β γ μ r (stateVec x y) = eradicationTime β γ μ r x y := by
  simp [eradicationTimeVec]

/-- Vector-argument wrapper for `minEradicationTime` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def minEradicationTimeVec (β γ μ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  minEradicationTime β γ μ (z 0) (z 1)

/-- Definitional expansion of `minEradicationTimeVec`. -/
lemma minEradicationTimeVec_def (β γ μ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    minEradicationTimeVec β γ μ z = minEradicationTime β γ μ (z 0) (z 1) := by rfl

@[simp]
lemma minEradicationTimeVec_stateVec (β γ μ : ℝ) (x y : ℝ) :
    minEradicationTimeVec β γ μ (stateVec x y) = minEradicationTime β γ μ x y := by
  simp [minEradicationTimeVec]

/-- Continuity of `(z, p) ↦ hjbHamiltonian β γ z p`. -/
theorem continuous_hjbHamiltonian (β γ : ℝ) :
    Continuous fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      hjbHamiltonian β γ q.1 q.2 := by
  have hz0 : Continuous fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ q.1 0 :=
    (continuous_coord 0).comp continuous_fst
  have hz1 : Continuous fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ q.1 1 :=
    (continuous_coord 1).comp continuous_fst
  have hp0 : Continuous fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ q.2 0 :=
    (continuous_coord 0).comp continuous_snd
  have hp1 : Continuous fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ q.2 1 :=
    (continuous_coord 1).comp continuous_snd
  exact (((continuous_const.mul hz0).mul hz1).mul hp0).add
    (hz0.mul (hp0.max continuous_const)) |>.add
    (((continuous_const.sub (continuous_const.mul hz0)).mul hz1).mul hp1)

/-- Positive $1$-homogeneity of `hjbHamiltonian` in the covector $p$. -/
theorem hjbHamiltonian_smul_nonneg (β γ : ℝ) (z p : EuclideanSpace ℝ (Fin 2))
    {θ : ℝ} (hθ : 0 ≤ θ) :
    hjbHamiltonian β γ z (θ • p) = θ * hjbHamiltonian β γ z p := by
  have hmax : max (θ * p 0) 0 = θ * max (p 0) 0 := by
    simpa [mul_zero] using (mul_max_of_nonneg (p 0) 0 hθ).symm
  simp only [hjbHamiltonian, PiLp.smul_apply, smul_eq_mul, hmax]
  ring

/-- Subadditivity (convexity) of `p ↦ hjbHamiltonian β γ z p` when $z_0 \ge 0$. -/
theorem hjbHamiltonian_add_le (β γ : ℝ) {z : EuclideanSpace ℝ (Fin 2)} (hz0 : 0 ≤ z 0)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    hjbHamiltonian β γ z (p + q) ≤ hjbHamiltonian β γ z p + hjbHamiltonian β γ z q := by
  have hmax : max (p 0 + q 0) 0 ≤ max (p 0) 0 + max (q 0) 0 := by
    refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
    exact add_le_add (le_max_left _ _) (le_max_left _ _)
  have hmul := mul_le_mul_of_nonneg_left hmax hz0
  simp only [hjbHamiltonian, PiLp.add_apply]
  linarith

lemma euclid2_eta (z : EuclideanSpace ℝ (Fin 2)) : z = stateVec (z 0) (z 1) := by
  ext i; fin_cases i <;> simp

private lemma inner_euclid2 (z w : EuclideanSpace ℝ (Fin 2)) :
    ⟪z, w⟫_ℝ = z 0 * w 0 + z 1 * w 1 := by
  conv_lhs => rw [euclid2_eta z, euclid2_eta w]
  exact inner_stateVec (z 0) (z 1) (w 0) (w 1)

private lemma norm_sq_euclid2 (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclid2]; ring

private lemma abs_coord_le_norm (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |z i| ≤ ‖z‖ := by
  have hsq : z i ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_sq_euclid2]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg z))

private lemma norm_le_abs_add_abs (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ≤ |z 0| + |z 1| := by
  have hnn : 0 ≤ |z 0| + |z 1| := by positivity
  have hsq : ‖z‖ ^ 2 ≤ (|z 0| + |z 1|) ^ 2 := by
    rw [norm_sq_euclid2]
    have h0 : z 0 ^ 2 = |z 0| ^ 2 := (sq_abs _).symm
    have h1 : z 1 ^ 2 = |z 1| ^ 2 := (sq_abs _).symm
    nlinarith [abs_nonneg (z 0), abs_nonneg (z 1)]
  nlinarith [norm_nonneg z]

/-- Control-supremum representation of `hjbHamiltonian`: for $z_0 \ge 0$,
$$H(z, p) = \max\big(\langle -b(z, 0), p\rangle,\, \langle -b(z, 1), p\rangle\big).$$ -/
theorem hjbHamiltonian_eq_max (β γ : ℝ) {z : EuclideanSpace ℝ (Fin 2)} (hz0 : 0 ≤ z 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    hjbHamiltonian β γ z p =
      max ⟪-sirConstVel β γ 0 z, p⟫_ℝ ⟪-sirConstVel β γ 1 z, p⟫_ℝ := by
  rw [inner_euclid2, inner_euclid2]
  simp only [PiLp.neg_apply, sirConstVel_zero_coord, sirConstVel_one_coord, zero_mul, sub_zero,
    one_mul, hjbHamiltonian]
  rcases le_or_gt (p 0) 0 with hp0 | hp0
  · rw [max_eq_right hp0, max_eq_left]
    · ring
    · nlinarith
  · rw [max_eq_left hp0.le, max_eq_right]
    · ring
    · nlinarith

/-- For every control rate $c \in [0, 1]$ and $z_0 \ge 0$,
$\langle -b(z, c), p\rangle \le H(z, p)$. -/
theorem inner_neg_sirConstVel_le_hjbHamiltonian (β γ : ℝ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    {z : EuclideanSpace ℝ (Fin 2)} (hz0 : 0 ≤ z 0) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪-sirConstVel β γ c z, p⟫_ℝ ≤ hjbHamiltonian β γ z p := by
  rw [inner_euclid2]
  simp only [PiLp.neg_apply, sirConstVel_zero_coord, sirConstVel_one_coord, hjbHamiltonian]
  have hcp : c * z 0 * p 0 ≤ z 0 * max (p 0) 0 := by
    rcases le_or_gt (p 0) 0 with hp0 | hp0
    · rw [max_eq_right hp0, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc.1 hz0) hp0
    · rw [max_eq_left hp0.le]
      simpa only [mul_assoc] using mul_le_of_le_one_left (mul_nonneg hz0 hp0.le) hc.2
  linarith

/-! ### 2. First-Order Crandall–Lions Viscosity Solutions and Classical Equivalence -/

/-- First-order Crandall–Lions viscosity subsolution of $H(z, \nabla v) = 1$ on
$\Omega = (0, \infty) \times (\mu, \infty)$, defined via smooth ($C^1$) upper touching test
functions (`TauCeti.PDE.TouchesFromAboveOn`). -/
def IsHJBViscositySubsol (β γ μ : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ z ∈ sirOpenDomain μ, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
    ContDiffAt ℝ 1 φ z →
      TauCeti.PDE.TouchesFromAboveOn (sirOpenDomain μ) v φ z →
      hjbHamiltonian β γ z (∇ φ z) ≤ 1

/-- First-order Crandall–Lions viscosity supersolution of $H(z, \nabla v) = 1$ on
$\Omega = (0, \infty) \times (\mu, \infty)$, defined via smooth ($C^1$) lower touching test
functions (`TauCeti.PDE.TouchesFromBelowOn`). -/
def IsHJBViscositySupersol (β γ μ : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ z ∈ sirOpenDomain μ, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
    ContDiffAt ℝ 1 φ z →
      TauCeti.PDE.TouchesFromBelowOn (sirOpenDomain μ) v φ z →
      1 ≤ hjbHamiltonian β γ z (∇ φ z)

/-- First-order Crandall–Lions viscosity solution of $H(z, \nabla v) = 1$ on
$\Omega = (0, \infty) \times (\mu, \infty)$. -/
def IsHJBViscositySol (β γ μ : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  IsHJBViscositySubsol β γ μ v ∧ IsHJBViscositySupersol β γ μ v

/-- Definitional expansion of `IsHJBViscositySubsol`. -/
lemma isHJBViscositySubsol_def (β γ μ : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsHJBViscositySubsol β γ μ v =
      (∀ z ∈ sirOpenDomain μ, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiffAt ℝ 1 φ z →
          TauCeti.PDE.TouchesFromAboveOn (sirOpenDomain μ) v φ z →
          hjbHamiltonian β γ z (∇ φ z) ≤ 1) := by rfl

/-- Definitional expansion of `IsHJBViscositySupersol`. -/
lemma isHJBViscositySupersol_def (β γ μ : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsHJBViscositySupersol β γ μ v =
      (∀ z ∈ sirOpenDomain μ, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiffAt ℝ 1 φ z →
          TauCeti.PDE.TouchesFromBelowOn (sirOpenDomain μ) v φ z →
          1 ≤ hjbHamiltonian β γ z (∇ φ z)) := by rfl

/-- Definitional expansion of `IsHJBViscositySol`. -/
lemma isHJBViscositySol_def (β γ μ : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsHJBViscositySol β γ μ v =
      (IsHJBViscositySubsol β γ μ v ∧ IsHJBViscositySupersol β γ μ v) := by rfl

private lemma gradient_eq_of_touchesFromAboveOn {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) {v φ : EuclideanSpace ℝ (Fin 2) → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hv : DifferentiableAt ℝ v z) (hφ : DifferentiableAt ℝ φ z)
    (ht : TauCeti.PDE.TouchesFromAboveOn Ω v φ z) :
    ∇ φ z = ∇ v z := by
  rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht
  have hnhds : 𝓝[Ω] z = 𝓝 z := nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds ht.1)
  have hmax : IsLocalMax (v - φ) z := by
    rw [IsLocalMax, IsMaxFilter, ← hnhds]
    filter_upwards [ht.2.2] with y hy
    simp only [Pi.sub_apply]
    linarith [ht.2.1]
  have h0 := hmax.hasFDerivAt_eq_zero (hv.hasFDerivAt.sub hφ.hasFDerivAt)
  have hfeq : fderiv ℝ φ z = fderiv ℝ v z := (sub_eq_zero.mp h0).symm
  simp only [gradient, hfeq]

private lemma gradient_eq_of_touchesFromBelowOn {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) {v φ : EuclideanSpace ℝ (Fin 2) → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hv : DifferentiableAt ℝ v z) (hφ : DifferentiableAt ℝ φ z)
    (ht : TauCeti.PDE.TouchesFromBelowOn Ω v φ z) :
    ∇ φ z = ∇ v z := by
  rw [TauCeti.PDE.touchesFromBelowOn_iff_neg] at ht
  have hneg := gradient_eq_of_touchesFromAboveOn hΩ hv.neg hφ.neg ht
  simpa only [TauCeti.gradient_neg, neg_inj] using hneg

/-- Classical $C^1$ consistency: a $C^1$ function on $\Omega = (0, \infty) \times (\mu, \infty)$ is
a viscosity solution of $\mathcal{D}[v] = 1$ if and only if it satisfies $\mathcal{D}[v](z) = 1$
pointwise everywhere on $\Omega$. -/
theorem isHJBViscositySol_iff_classical {β γ μ : ℝ} {v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hv : ContDiffOn ℝ 1 v (sirOpenDomain μ)) :
    IsHJBViscositySol β γ μ v ↔ ∀ z ∈ sirOpenDomain μ, hjbOperator β γ v z = 1 := by
  have hΩ := isOpen_sirOpenDomain μ
  constructor
  · rintro ⟨hsub, hsup⟩ z hz
    have hvz : ContDiffAt ℝ 1 v z := (hv z hz).contDiffAt (hΩ.mem_nhds hz)
    have hta : TauCeti.PDE.TouchesFromAboveOn (sirOpenDomain μ) v v z :=
      TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hz, rfl, .of_forall fun _ ↦ le_rfl⟩
    have htb : TauCeti.PDE.TouchesFromBelowOn (sirOpenDomain μ) v v z :=
      TauCeti.PDE.touchesFromBelowOn_iff.mpr ⟨hz, rfl, .of_forall fun _ ↦ le_rfl⟩
    exact le_antisymm (hsub z hz v hvz hta) (hsup z hz v hvz htb)
  · intro hcl
    refine ⟨fun z hz φ hφ hta ↦ ?_, fun z hz φ hφ htb ↦ ?_⟩
    · have hvz := ((hv z hz).contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero
      rw [gradient_eq_of_touchesFromAboveOn hΩ hvz (hφ.differentiableAt one_ne_zero) hta]
      exact (hcl z hz).le
    · have hvz := ((hv z hz).contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero
      rw [gradient_eq_of_touchesFromBelowOn hΩ hvz (hφ.differentiableAt one_ne_zero) htb]
      exact (hcl z hz).ge

/-! ### 3. Uniform Grönwall Stability and Continuity of $u^{r_0}$ and $u$ -/

/-- Uniform $L^1$-Grönwall stability of controlled SIR trajectories with respect to initial states
on $[0, M]^2$, with Lipschitz rate independent of the measurable control $r \in \mathcal{U}$. -/
theorem norm_controlledSIRTraj_sub_le {β γ M : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hM : 0 ≤ M)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls)
    {x₁ y₁ x₂ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) (hx₁M : x₁ ≤ M) (hy₁M : y₁ ≤ M)
    (hx₂ : 0 ≤ x₂) (hy₂ : 0 ≤ y₂) (hx₂M : x₂ ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖controlledSIRTraj β γ r x₁ y₁ t - controlledSIRTraj β γ r x₂ y₂ t‖ ≤
      ‖stateVec x₁ y₁ - stateVec x₂ y₂‖ * Real.exp ((6 * β * M + γ + 1) * t) := by
  set L : ℝ := 6 * β * M + γ + 1
  have hL_nn : 0 ≤ L := by positivity
  let g : ℝ → ℝ := fun s ↦ ‖controlledSIRTraj β γ r x₁ y₁ s - controlledSIRTraj β γ r x₂ y₂ s‖
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    ((continuous_controlledSIRTraj β γ r x₁ y₁).sub
      (continuous_controlledSIRTraj β γ r x₂ y₂)).norm.continuousOn
  have hg_nn : ∀ s ∈ Icc 0 t, 0 ≤ g s := fun s _ ↦ norm_nonneg _
  have hsol₁ := (isControlledSIRSol_def _ _ _ _ _ _ ▸
    isControlledSIRSol_controlledSIRTraj hβ hγ hr hx₁ hy₁).2
  have hsol₂ := (isControlledSIRSol_def _ _ _ _ _ _ ▸
    isControlledSIRSol_controlledSIRTraj hβ hγ hr hx₂ hy₂).2
  have hstep : ∀ u ∈ Icc 0 t,
      g u ≤ ‖stateVec x₁ y₁ - stateVec x₂ y₂‖ + ∫ s in (0 : ℝ)..u, L * g s := by
    intro u hu
    have hdiff : controlledSIRTraj β γ r x₁ y₁ u - controlledSIRTraj β γ r x₂ y₂ u =
        (stateVec x₁ y₁ - stateVec x₂ y₂) +
          ∫ s in (0 : ℝ)..u,
            (sirField β γ r s (controlledSIRTraj β γ r x₁ y₁ s) -
              sirField β γ r s (controlledSIRTraj β γ r x₂ y₂ s)) := by
      rw [hsol₁ u hu.1, hsol₂ u hu.1, add_sub_add_comm, ← intervalIntegral.integral_sub
        (f := fun s ↦ sirField β γ r s (controlledSIRTraj β γ r x₁ y₁ s))
        (g := fun s ↦ sirField β γ r s (controlledSIRTraj β γ r x₂ y₂ s))
        (intervalIntegrable_sirField_of_continuousOn (β := β) (γ := γ) hr le_rfl hu.1
          (continuous_controlledSIRTraj β γ r x₁ y₁).continuousOn)
        (intervalIntegrable_sirField_of_continuousOn (β := β) (γ := γ) hr le_rfl hu.1
          (continuous_controlledSIRTraj β γ r x₂ y₂).continuousOn)]
    have hpt : ∀ s ∈ Ioc 0 u,
        ‖sirField β γ r s (controlledSIRTraj β γ r x₁ y₁ s) -
            sirField β γ r s (controlledSIRTraj β γ r x₂ y₂ s)‖ ≤ L * g s := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1.le
      set s₁ := controlledSIRS β γ r x₁ y₁ s
      set i₁ := controlledSIRI β γ r x₁ y₁ s
      set s₂ := controlledSIRS β γ r x₂ y₂ s
      set i₂ := controlledSIRI β γ r x₂ y₂ s
      have hs₁_0 : 0 ≤ s₁ := controlledSIRS_nonneg (β := β) (γ := γ) hr hx₁ (y := y₁) hs0
      have hi₁_0 : 0 ≤ i₁ := controlledSIRI_nonneg (β := β) (γ := γ) hr (x := x₁) hy₁ hs0
      have hs₂_0 : 0 ≤ s₂ := controlledSIRS_nonneg (β := β) (γ := γ) hr hx₂ (y := y₂) hs0
      have hs₂_M : s₂ ≤ M := (controlledSIRS_le_init (γ := γ) hβ hr x₂ y₂ hs0).trans hx₂M
      have hi₁_2M : i₁ ≤ 2 * M :=
        (controlledSIRI_le_init_sum hγ hr hx₁ hs0).trans (by linarith)
      have hrs := (mem_admissibleControls_iff.mp hr).2 s hs0
      have hds : |s₁ - s₂| ≤ g s := by
        simpa only [g, s₁, s₂, PiLp.sub_apply, ← controlledSIRS_def] using
          abs_coord_le_norm (controlledSIRTraj β γ r x₁ y₁ s - controlledSIRTraj β γ r x₂ y₂ s) 0
      have hdi : |i₁ - i₂| ≤ g s := by
        simpa only [g, i₁, i₂, PiLp.sub_apply, ← controlledSIRI_def] using
          abs_coord_le_norm (controlledSIRTraj β γ r x₁ y₁ s - controlledSIRTraj β γ r x₂ y₂ s) 1
      have hc0 : |(-β * s₁ * i₁ - r s * s₁) - (-β * s₂ * i₂ - r s * s₂)| ≤
          (2 * β * M + 1) * |s₁ - s₂| + β * M * |i₁ - i₂| := by
        have hid : (-β * s₁ * i₁ - r s * s₁) - (-β * s₂ * i₂ - r s * s₂) =
            -(β * i₁ + r s) * (s₁ - s₂) - (β * s₂) * (i₁ - i₂) := by ring
        rw [hid]
        calc |-(β * i₁ + r s) * (s₁ - s₂) - (β * s₂) * (i₁ - i₂)|
            ≤ |-(β * i₁ + r s) * (s₁ - s₂)| + |(β * s₂) * (i₁ - i₂)| := abs_sub _ _
          _ = (β * i₁ + r s) * |s₁ - s₂| + (β * s₂) * |i₁ - i₂| := by
              rw [abs_mul, abs_mul, abs_neg,
                abs_of_nonneg (by linarith [mul_nonneg hβ.le hi₁_0, hrs.1]),
                abs_of_nonneg (mul_nonneg hβ.le hs₂_0)]
          _ ≤ (2 * β * M + 1) * |s₁ - s₂| + β * M * |i₁ - i₂| := by
              have h1 : β * i₁ + r s ≤ 2 * β * M + 1 := by
                linarith [mul_le_mul_of_nonneg_left hi₁_2M hβ.le, hrs.2]
              have h2 : β * s₂ ≤ β * M := mul_le_mul_of_nonneg_left hs₂_M hβ.le
              exact add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
      have hc1 : |(β * s₁ * i₁ - γ * i₁) - (β * s₂ * i₂ - γ * i₂)| ≤
          2 * β * M * |s₁ - s₂| + (β * M + γ) * |i₁ - i₂| := by
        have hid : (β * s₁ * i₁ - γ * i₁) - (β * s₂ * i₂ - γ * i₂) =
            (β * i₁) * (s₁ - s₂) + (β * s₂ - γ) * (i₁ - i₂) := by ring
        rw [hid]
        calc |(β * i₁) * (s₁ - s₂) + (β * s₂ - γ) * (i₁ - i₂)|
            ≤ |(β * i₁) * (s₁ - s₂)| + |(β * s₂ - γ) * (i₁ - i₂)| := abs_add_le _ _
          _ = (β * i₁) * |s₁ - s₂| + |β * s₂ - γ| * |i₁ - i₂| := by
              rw [abs_mul, abs_of_nonneg (mul_nonneg hβ.le hi₁_0), abs_mul]
          _ ≤ 2 * β * M * |s₁ - s₂| + (β * M + γ) * |i₁ - i₂| := by
              have h1 : β * i₁ ≤ 2 * β * M := by
                linarith [mul_le_mul_of_nonneg_left hi₁_2M hβ.le]
              have h2 : |β * s₂ - γ| ≤ β * M + γ :=
                abs_le.mpr ⟨by linarith [mul_nonneg hβ.le hs₂_0, mul_nonneg hβ.le hM],
                  by linarith [mul_le_mul_of_nonneg_left hs₂_M hβ.le]⟩
              exact add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
      calc ‖sirField β γ r s (controlledSIRTraj β γ r x₁ y₁ s) -
              sirField β γ r s (controlledSIRTraj β γ r x₂ y₂ s)‖
          ≤ |(sirField β γ r s (controlledSIRTraj β γ r x₁ y₁ s) -
                sirField β γ r s (controlledSIRTraj β γ r x₂ y₂ s)) 0| +
              |(sirField β γ r s (controlledSIRTraj β γ r x₁ y₁ s) -
                sirField β γ r s (controlledSIRTraj β γ r x₂ y₂ s)) 1| :=
            norm_le_abs_add_abs _
        _ ≤ ((2 * β * M + 1) * |s₁ - s₂| + β * M * |i₁ - i₂|) +
              (2 * β * M * |s₁ - s₂| + (β * M + γ) * |i₁ - i₂|) := by
            simp only [PiLp.sub_apply, sirField_zero, sirField_one, ← controlledSIRS_def,
              ← controlledSIRI_def]
            exact add_le_add hc0 hc1
        _ ≤ L * g s := by
            have hm1 := mul_le_mul_of_nonneg_left hds (by positivity : 0 ≤ 4 * β * M + 1)
            have hm2 := mul_le_mul_of_nonneg_left hdi (by positivity : 0 ≤ 2 * β * M + γ)
            have hm3 : 0 ≤ β * M * g s := mul_nonneg (by positivity) (norm_nonneg _)
            dsimp only [L]
            linarith
    calc g u
        ≤ ‖stateVec x₁ y₁ - stateVec x₂ y₂‖ +
            ‖∫ s in (0 : ℝ)..u,
              (sirField β γ r s (controlledSIRTraj β γ r x₁ y₁ s) -
                sirField β γ r s (controlledSIRTraj β γ r x₂ y₂ s))‖ := by
          dsimp only [g]; rw [hdiff]; exact norm_add_le _ _
      _ ≤ ‖stateVec x₁ y₁ - stateVec x₂ y₂‖ + ∫ s in (0 : ℝ)..u, L * g s := by
          gcongr
          exact intervalIntegral.norm_integral_le_of_norm_le hu.1 (.of_forall hpt)
            ((hg_cont.mono (Icc_subset_Icc_right hu.2)).const_mul L |>.intervalIntegrable_of_Icc
              hu.1)
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 (k := fun _ ↦ L) hg_cont
    (integrableOn_const (C := L) (hs := measure_Icc_lt_top.ne))
    (.of_forall fun _ ↦ hL_nn) hstep t ⟨ht, le_rfl⟩
  simpa only [g, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t L] using hgron

/-- At the eradication time $T = u^r(x, y)$ from any $(x, y) \in [0, \infty) \times [\mu, \infty)$,
both $I^r(T) \le \mu$ and $S^r(T) \le \gamma / \beta$ hold (including when $T = 0$). -/
private lemma state_bounds_at_eradicationTime {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 ≤ x) (hy : μ ≤ y) :
    controlledSIRS β γ r x y (eradicationTime β γ μ r x y) ≤ γ / β ∧
      controlledSIRI β γ r x y (eradicationTime β γ μ r x y) ≤ μ := by
  have hy0 : 0 ≤ y := hμ.le.trans hy
  set T := eradicationTime β γ μ r x y
  have hT_nn : 0 ≤ T := eradicationTime_nonneg hβ hγ hμ hr hx hy0
  have hI_T : controlledSIRI β γ r x y T ≤ μ :=
    controlledSIRI_le_of_eradicationTime_le hβ hγ hμ hr hx hy0 le_rfl
  refine ⟨?_, hI_T⟩
  rcases eq_or_lt_of_le hT_nn with h0 | hT
  · rw [← h0, controlledSIRS_zero]
    by_contra hx_gt
    push Not at hx_gt
    have hS0 : γ / β < controlledSIRS β γ r x y 0 := by simpa using hx_gt
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      ((continuous_controlledSIRS β γ r x y).continuousAt.eventually (Ioi_mem_nhds hS0))
    set v := δ / 2
    have hv_pos : 0 < v := half_pos hδ
    have hint_pos : 0 < ∫ u in (0 : ℝ)..v, (β * controlledSIRS β γ r x y u - γ) := by
      refine intervalIntegral.integral_pos hv_pos
        (((continuous_const.mul (continuous_controlledSIRS β γ r x y)).sub
          continuous_const).continuousOn)
        (fun u hu ↦ ?_) ⟨0, ⟨le_rfl, hv_pos.le⟩, ?_⟩
      · have hdist : dist u 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
          exact lt_of_le_of_lt hu.2 (half_lt_self hδ)
        have hm := mul_lt_mul_of_pos_left (hball hdist) hβ
        rw [mul_div_cancel₀ γ hβ.ne'] at hm
        linarith
      · rw [controlledSIRS_zero]
        have hm := mul_lt_mul_of_pos_left hx_gt hβ
        rw [mul_div_cancel₀ γ hβ.ne'] at hm
        linarith
    have hv_gt : y < controlledSIRI β γ r x y v := by
      rw [controlledSIRI_eq_mul_exp hβ hγ hr hx hy0 hv_pos.le]
      nlinarith [Real.one_lt_exp_iff.mpr hint_pos, hμ.trans_le hy]
    have hv_le := controlledSIRI_le_of_eradicationTime_le hβ hγ hμ hr hx hy0
      (h0.symm.trans_le hv_pos.le)
    linarith
  · exact (controlledSIRI_gt_and_eq_at_eradicationTime hβ hγ hμ hr hx hy hT).2.2

/-- Recovery time bound under immediate full vaccination $r_0 \equiv 1$ starting near the
sub-threshold region $[0, \gamma / \beta] \times [0, \mu]$: for every $\varepsilon > 0$ there
exists $\eta > 0$ such that whenever $0 \le x' \le \gamma / \beta + \eta$ and
$0 \le y' \le \mu + \eta$, we have $u^{r_0}(x', y') \le 2 \varepsilon / 3$. -/
private lemma exists_eta_eradicationTime_immediate_le {β γ μ ε : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hε : 0 < ε) :
    ∃ η > 0, ∀ x' y' : ℝ, 0 ≤ x' → x' ≤ γ / β + η → 0 ≤ y' → y' ≤ μ + η →
      eradicationTime β γ μ immediateControl x' y' ≤ 2 * ε / 3 := by
  set ta : ℝ := ε / 3
  have hta : 0 < ta := by positivity
  have hexp_lt1 : Real.exp (-ta / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set κ : ℝ := γ * (1 - Real.exp (-ta / 2))
  have hκ : 0 < κ := mul_pos hγ (sub_pos.mpr hexp_lt1)
  set η₁ : ℝ := (γ / β) * (Real.exp (ta / 2) - 1)
  have hη₁ : 0 < η₁ := mul_pos (div_pos hγ hβ)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))
  set η₂ : ℝ := κ / (2 * β)
  have hη₂ : 0 < η₂ := div_pos hκ (by positivity)
  set η₃ : ℝ := μ * (Real.exp (κ * ta / 2) - 1)
  have hη₃ : 0 < η₃ := mul_pos hμ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  set η : ℝ := min η₁ (min η₂ η₃)
  have hη : 0 < η := lt_min hη₁ (lt_min hη₂ hη₃)
  refine ⟨η, hη, fun x' y' hx'0 hx' hy'0 hy' ↦ ?_⟩
  have hη_le₁ : η ≤ η₁ := min_le_left _ _
  have hη_le₂ : η ≤ η₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le₃ : η ≤ η₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hr₀ := immediateControl_mem_admissibleControls
  have hmem : 2 * ε / 3 ∈ eradicationSet β γ μ immediateControl x' y' := by
    rw [eradicationSet_def]
    refine ⟨by positivity, fun s hs ↦ ?_⟩
    have hs_ge_ta : ta ≤ s := by dsimp only [ta]; linarith
    -- Step 1: bound `S^{r₀}(ta)` using `S^{r₀}(ta) ≤ x' * exp(-ta)`!
    have hSta : controlledSIRS β γ immediateControl x' y' ta ≤
        (γ / β) * Real.exp (-ta / 2) := by
      rw [controlledSIRS_eq_mul_exp hβ hγ hr₀ hx'0 hy'0 hta.le]
      have hint_ge : ta ≤ ∫ u in (0 : ℝ)..ta,
          (β * controlledSIRI β γ immediateControl x' y' u + immediateControl u) := by
        calc ta = ∫ _ in (0 : ℝ)..ta, (1 : ℝ) := by simp
          _ ≤ ∫ u in (0 : ℝ)..ta,
              (β * controlledSIRI β γ immediateControl x' y' u + immediateControl u) := by
            refine intervalIntegral.integral_mono_on hta.le intervalIntegrable_const
              (((continuous_const.mul (continuous_controlledSIRI _ _ _ _ _)).intervalIntegrable
                0 ta).add (intervalIntegrable_admissibleControl hr₀ le_rfl hta.le))
              fun u hu ↦ ?_
            have hIu := controlledSIRI_nonneg (β := β) (γ := γ) hr₀ (x := x') hy'0 hu.1
            have hru : immediateControl u = 1 := bangBangControl_of_le hu.1
            rw [hru]; nlinarith
      calc x' * Real.exp (-(∫ u in (0 : ℝ)..ta,
              (β * controlledSIRI β γ immediateControl x' y' u + immediateControl u)))
          ≤ (γ / β + η₁) * Real.exp (-ta) := by
            refine mul_le_mul (hx'.trans (by linarith))
              (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (by positivity)
        _ = (γ / β) * (Real.exp (ta / 2) * Real.exp (-ta)) := by dsimp only [η₁]; ring
        _ = (γ / β) * Real.exp (-ta / 2) := by
            rw [← Real.exp_add]; congr 2; ring
    -- Step 2: bound `I^{r₀}(ta) ≤ (μ + η₃) * exp((κ / 2) * ta)`!
    have hIta : controlledSIRI β γ immediateControl x' y' ta ≤
        (μ + η₃) * Real.exp ((κ / 2) * ta) := by
      rw [controlledSIRI_eq_mul_exp hβ hγ hr₀ hx'0 hy'0 hta.le]
      have hint_le : ∫ u in (0 : ℝ)..ta,
          (β * controlledSIRS β γ immediateControl x' y' u - γ) ≤ (κ / 2) * ta := by
        calc ∫ u in (0 : ℝ)..ta, (β * controlledSIRS β γ immediateControl x' y' u - γ)
            ≤ ∫ _ in (0 : ℝ)..ta, (κ / 2) := by
              refine intervalIntegral.integral_mono_on hta.le
                (((continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).sub
                  continuous_const).intervalIntegrable 0 ta)
                intervalIntegrable_const fun u hu ↦ ?_
              have hSu := (controlledSIRS_le_init (γ := γ) hβ hr₀ x' y' hu.1).trans hx'
              have h1 : β * controlledSIRS β γ immediateControl x' y' u ≤ γ + β * η := by
                have hm := mul_le_mul_of_nonneg_left hSu hβ.le
                rw [mul_add, mul_div_cancel₀ γ hβ.ne'] at hm
                exact hm
              have h2 : β * η ≤ κ / 2 := by
                have hm := mul_le_mul_of_nonneg_left hη_le₂ hβ.le
                dsimp only [η₂] at hm
                have hsimp : β * (κ / (2 * β)) = κ / 2 := by field_simp
                linarith
              linarith
          _ = (κ / 2) * ta := by simp [smul_eq_mul]; ring
      exact mul_le_mul (hy'.trans (by linarith)) (Real.exp_le_exp.mpr hint_le)
        (Real.exp_nonneg _) (by positivity)
    -- Step 3: from `ta` to `s ≥ 2 * ta`, `β S^{r₀} - γ ≤ -κ`, so `I^{r₀}(s) ≤ μ`!
    have hshift := congrArg (coordCLM 1)
      (controlledSIRTraj_add hβ hγ hr₀ hx'0 hy'0 hta.le (sub_nonneg.mpr hs_ge_ta))
    simp only [coordCLM_apply, ← controlledSIRI_def, add_sub_cancel] at hshift
    rw [hshift, controlledSIRI_eq_mul_exp hβ hγ (shift_mem_admissibleControls hr₀ hta.le)
      (controlledSIRS_nonneg (β := β) (γ := γ) hr₀ hx'0 (y := y') hta.le)
      (controlledSIRI_nonneg (β := β) (γ := γ) hr₀ (x := x') hy'0 hta.le)
      (sub_nonneg.mpr hs_ge_ta)]
    have hint_decay : ∫ u in (0 : ℝ)..(s - ta),
        (β * controlledSIRS β γ (fun v ↦ immediateControl (v + ta))
          (controlledSIRS β γ immediateControl x' y' ta)
          (controlledSIRI β γ immediateControl x' y' ta) u - γ) ≤ -κ * ta := by
      calc ∫ u in (0 : ℝ)..(s - ta),
            (β * controlledSIRS β γ (fun v ↦ immediateControl (v + ta))
              (controlledSIRS β γ immediateControl x' y' ta)
              (controlledSIRI β γ immediateControl x' y' ta) u - γ)
          ≤ ∫ _ in (0 : ℝ)..(s - ta), (-κ) := by
            refine intervalIntegral.integral_mono_on (sub_nonneg.mpr hs_ge_ta)
              (((continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).sub
                continuous_const).intervalIntegrable _ _)
              intervalIntegrable_const fun u hu ↦ ?_
            have hSu := (controlledSIRS_le_init (γ := γ) hβ
              (shift_mem_admissibleControls hr₀ hta.le)
              (controlledSIRS β γ immediateControl x' y' ta)
              (controlledSIRI β γ immediateControl x' y' ta) hu.1).trans hSta
            have hm := mul_le_mul_of_nonneg_left hSu hβ.le
            have hsimp : β * (γ / β * Real.exp (-ta / 2)) = γ * Real.exp (-ta / 2) := by
              field_simp
            dsimp only [κ]; linarith
        _ = -κ * (s - ta) := by simp [smul_eq_mul]; ring
        _ ≤ -κ * ta := by
            have hta_le : ta ≤ s - ta := by dsimp only [ta] at *; linarith
            nlinarith
    calc controlledSIRI β γ immediateControl x' y' ta * Real.exp _
        ≤ ((μ + η₃) * Real.exp ((κ / 2) * ta)) * Real.exp (-κ * ta) := by
          refine mul_le_mul hIta (Real.exp_le_exp.mpr hint_decay) (Real.exp_nonneg _)
            (by positivity)
      _ = μ * Real.exp (κ * ta / 2) * (Real.exp ((κ / 2) * ta) * Real.exp (-κ * ta)) := by
          dsimp only [η₃]; ring
      _ = μ := by
          rw [← Real.exp_add, mul_assoc μ, ← Real.exp_add]
          have h0 : κ * ta / 2 + ((κ / 2) * ta + -κ * ta) = 0 := by ring
          rw [h0, Real.exp_zero, mul_one]
  exact (isLeast_eradicationTime hβ hγ hμ hr₀ hx'0 hy'0).2 hmem

/-- Continuity of the immediate-vaccination eradication time $u^{r_0}$ on the entire closed domain
$[0, \infty) \times [\mu, \infty)$ (including the characteristic tangency point
$(\gamma / \beta, \mu)$). -/
theorem continuousOn_eradicationTimeVec_immediate {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    ContinuousOn (eradicationTimeVec β γ μ immediateControl) (sirClosedDomain μ) := by
  rw [Metric.continuousOn_iff]
  intro z₀ hz₀ ε hε
  set M : ℝ := z₀ 0 + z₀ 1 + 2
  have hM : 0 ≤ M := by linarith [hz₀.1, hz₀.2, hμ]
  set T_max : ℝ := 2 * M / (γ * μ)
  have hT_max : 0 ≤ T_max := by positivity
  obtain ⟨η, hη, hrec⟩ := exists_eta_eradicationTime_immediate_le hβ hγ hμ hε
  set C : ℝ := Real.exp ((6 * β * M + γ + 1) * T_max)
  have hC : 0 < C := Real.exp_pos _
  set δ : ℝ := min 1 (η / C)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hη hC)
  refine ⟨δ, hδ, fun z hz hdist ↦ ?_⟩
  have hz₀_M0 : z₀ 0 ≤ M := by dsimp only [M]; linarith [hz₀.2, hμ]
  have hz₀_M1 : z₀ 1 ≤ M := by dsimp only [M]; linarith [hz₀.1]
  have hz_M0 : z 0 ≤ M := by
    have hd := (abs_coord_le_norm (z - z₀) 0).trans hdist.le
    simp only [PiLp.sub_apply] at hd
    linarith [(abs_le.mp hd).2, min_le_left 1 (η / C), hz₀.2, hμ]
  have hz_M1 : z 1 ≤ M := by
    have hd := (abs_coord_le_norm (z - z₀) 1).trans hdist.le
    simp only [PiLp.sub_apply] at hd
    linarith [(abs_le.mp hd).2, min_le_left 1 (η / C), hz₀.1]
  have hr₀ := immediateControl_mem_admissibleControls
  -- Symmetric one-sided bound for any `w₁, w₂ ∈ sirClosedDomain μ` in `[0, M]^2` at distance `< δ`:
  have hone : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 2),
      w₁ ∈ sirClosedDomain μ → w₂ ∈ sirClosedDomain μ →
      w₁ 0 ≤ M → w₁ 1 ≤ M → w₂ 0 ≤ M → w₂ 1 ≤ M → ‖w₁ - w₂‖ < δ →
      eradicationTimeVec β γ μ immediateControl w₂ ≤
        eradicationTimeVec β γ μ immediateControl w₁ + 2 * ε / 3 := by
    intro w₁ w₂ hw₁ hw₂ hw₁0 hw₁1 hw₂0 _ hnw
    set T₁ := eradicationTime β γ μ immediateControl (w₁ 0) (w₁ 1)
    have hT₁_nn : 0 ≤ T₁ := eradicationTime_nonneg hβ hγ hμ hr₀ hw₁.1 (hμ.le.trans hw₁.2)
    have hT₁_le : T₁ ≤ T_max :=
      (eradicationTime_le_div hβ hγ hμ hr₀ hw₁.1 hw₁.2).trans
        (div_le_div_of_nonneg_right (by linarith) (mul_pos hγ hμ).le)
    obtain ⟨hS₁, hI₁⟩ := state_bounds_at_eradicationTime hβ hγ hμ hr₀ hw₁.1 hw₁.2
    have hgron := norm_controlledSIRTraj_sub_le hβ hγ hM hr₀
      hw₁.1 (hμ.le.trans hw₁.2) hw₁0 hw₁1 hw₂.1 (hμ.le.trans hw₂.2) hw₂0 hT₁_nn
    have hst_eq : stateVec (w₁ 0) (w₁ 1) - stateVec (w₂ 0) (w₂ 1) = w₁ - w₂ := by
      rw [← euclid2_eta w₁, ← euclid2_eta w₂]
    rw [hst_eq] at hgron
    have hexp_le : Real.exp ((6 * β * M + γ + 1) * T₁) ≤ C :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT₁_le (by positivity))
    have hdiff_le : ‖controlledSIRTraj β γ immediateControl (w₁ 0) (w₁ 1) T₁ -
        controlledSIRTraj β γ immediateControl (w₂ 0) (w₂ 1) T₁‖ ≤ η := by
      calc ‖controlledSIRTraj β γ immediateControl (w₁ 0) (w₁ 1) T₁ -
              controlledSIRTraj β γ immediateControl (w₂ 0) (w₂ 1) T₁‖
          ≤ ‖w₁ - w₂‖ * C := hgron.trans (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _))
        _ ≤ (η / C) * C := mul_le_mul_of_nonneg_right
            (hnw.le.trans (min_le_right 1 (η / C))) hC.le
        _ = η := div_mul_cancel₀ η hC.ne'
    set x₂' := controlledSIRS β γ immediateControl (w₂ 0) (w₂ 1) T₁
    set y₂' := controlledSIRI β γ immediateControl (w₂ 0) (w₂ 1) T₁
    have hx₂'_0 : 0 ≤ x₂' :=
      controlledSIRS_nonneg (β := β) (γ := γ) hr₀ hw₂.1 (y := w₂ 1) hT₁_nn
    have hy₂'_0 : 0 ≤ y₂' :=
      controlledSIRI_nonneg (β := β) (γ := γ) hr₀ (x := w₂ 0) (hμ.le.trans hw₂.2) hT₁_nn
    have hx₂'_le : x₂' ≤ γ / β + η := by
      have hc := (abs_coord_le_norm _ 0).trans hdiff_le
      simp only [PiLp.sub_apply, ← controlledSIRS_def] at hc
      linarith [(abs_le.mp hc).1, hS₁]
    have hy₂'_le : y₂' ≤ μ + η := by
      have hc := (abs_coord_le_norm _ 1).trans hdiff_le
      simp only [PiLp.sub_apply, ← controlledSIRI_def] at hc
      linarith [(abs_le.mp hc).1, hI₁]
    have hrem := hrec x₂' y₂' hx₂'_0 hx₂'_le hy₂'_0 hy₂'_le
    -- Therefore `T₁ + u^{r₀}(x₂', y₂') ∈ eradicationSet` for `w₂`:
    set τ₂ := eradicationTime β γ μ immediateControl x₂' y₂'
    have hτ₂_nn : 0 ≤ τ₂ := eradicationTime_nonneg hβ hγ hμ hr₀ hx₂'_0 hy₂'_0
    have hmem₂ : T₁ + τ₂ ∈ eradicationSet β γ μ immediateControl (w₂ 0) (w₂ 1) := by
      rw [eradicationSet_def]
      refine ⟨by linarith, fun s hs ↦ ?_⟩
      have hst : 0 ≤ s - T₁ := by linarith
      have hsh := congrArg (coordCLM 1)
        (controlledSIRTraj_add hβ hγ hr₀ hw₂.1 (hμ.le.trans hw₂.2) hT₁_nn hst)
      simp only [coordCLM_apply, ← controlledSIRI_def, add_sub_cancel] at hsh
      rw [hsh, controlledSIRI_congr_control β γ (shift_mem_admissibleControls hr₀ hT₁_nn) hr₀
        x₂' y₂' hst (fun u hu ↦ by
          simp [bangBangControl_of_le hu.1,
            bangBangControl_of_le (by linarith [hu.1] : 0 ≤ u + T₁)]) ⟨hst, le_rfl⟩]
      exact controlledSIRI_le_of_eradicationTime_le hβ hγ hμ hr₀ hx₂'_0 hy₂'_0 (by linarith)
    have hle₂ := (isLeast_eradicationTime hβ hγ hμ hr₀ hw₂.1 (hμ.le.trans hw₂.2)).2 hmem₂
    simp only [eradicationTimeVec]
    linarith
  rw [Real.dist_eq, abs_lt]
  have hdist' : ‖z₀ - z‖ < δ := by rwa [norm_sub_rev, ← dist_eq_norm]
  have hdist'' : ‖z - z₀‖ < δ := by rwa [← dist_eq_norm]
  exact ⟨by linarith [hone z z₀ hz hz₀ hz_M0 hz_M1 hz₀_M0 hz₀_M1 hdist''],
    by linarith [hone z₀ z hz₀ hz hz₀_M0 hz₀_M1 hz_M0 hz_M1 hdist']⟩

/-- Continuity of the minimum eradication time value function $u$ on the entire closed domain
$[0, \infty) \times [\mu, \infty)$ (including the characteristic tangency point
$(\gamma / \beta, \mu)$). -/
theorem continuousOn_minEradicationTimeVec {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    ContinuousOn (minEradicationTimeVec β γ μ) (sirClosedDomain μ) := by
  rw [Metric.continuousOn_iff]
  intro z₀ hz₀ ε hε
  set M : ℝ := z₀ 0 + z₀ 1 + 2
  have hM : 0 ≤ M := by linarith [hz₀.1, hz₀.2, hμ]
  set T_max : ℝ := 2 * M / (γ * μ)
  have hT_max : 0 ≤ T_max := by positivity
  obtain ⟨η, hη, hrec⟩ := exists_eta_eradicationTime_immediate_le hβ hγ hμ (half_pos hε)
  set C : ℝ := Real.exp ((6 * β * M + γ + 1) * T_max)
  have hC : 0 < C := Real.exp_pos _
  set δ : ℝ := min 1 (η / C)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hη hC)
  refine ⟨δ, hδ, fun z hz hdist ↦ ?_⟩
  have hz₀_M0 : z₀ 0 ≤ M := by dsimp only [M]; linarith [hz₀.2, hμ]
  have hz₀_M1 : z₀ 1 ≤ M := by dsimp only [M]; linarith [hz₀.1]
  have hz_M0 : z 0 ≤ M := by
    have hd := (abs_coord_le_norm (z - z₀) 0).trans hdist.le
    simp only [PiLp.sub_apply] at hd
    linarith [(abs_le.mp hd).2, min_le_left 1 (η / C), hz₀.2, hμ]
  have hz_M1 : z 1 ≤ M := by
    have hd := (abs_coord_le_norm (z - z₀) 1).trans hdist.le
    simp only [PiLp.sub_apply] at hd
    linarith [(abs_le.mp hd).2, min_le_left 1 (η / C), hz₀.1]
  have hr₀ := immediateControl_mem_admissibleControls
  have hone : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 2),
      w₁ ∈ sirClosedDomain μ → w₂ ∈ sirClosedDomain μ →
      w₁ 0 ≤ M → w₁ 1 ≤ M → w₂ 0 ≤ M → w₂ 1 ≤ M → ‖w₁ - w₂‖ < δ →
      minEradicationTimeVec β γ μ w₂ < minEradicationTimeVec β γ μ w₁ + ε := by
    intro w₁ w₂ hw₁ hw₂ hw₁0 hw₁1 hw₂0 _ hnw
    have hlt_inf : sInf ((fun r ↦ eradicationTime β γ μ r (w₁ 0) (w₁ 1)) '' admissibleControls) <
        minEradicationTime β γ μ (w₁ 0) (w₁ 1) + ε / 2 := by
      rw [← minEradicationTime_def]
      exact lt_add_of_pos_right _ (by positivity)
    obtain ⟨_, ⟨r₁, hr₁, rfl⟩, hr₁_lt⟩ :=
      (csInf_lt_iff
        ⟨(0 : ℝ), by rintro _ ⟨r', hr', rfl⟩
                     exact eradicationTime_nonneg hβ hγ hμ hr' hw₁.1 (hμ.le.trans hw₁.2)⟩
        ⟨_, mem_image_of_mem _ zeroControl_mem_admissibleControls⟩).mp hlt_inf
    set T₁ := eradicationTime β γ μ r₁ (w₁ 0) (w₁ 1)
    have hT₁_nn : 0 ≤ T₁ := eradicationTime_nonneg hβ hγ hμ hr₁ hw₁.1 (hμ.le.trans hw₁.2)
    have hT₁_le : T₁ ≤ T_max :=
      (eradicationTime_le_div hβ hγ hμ hr₁ hw₁.1 hw₁.2).trans
        (div_le_div_of_nonneg_right (by linarith) (mul_pos hγ hμ).le)
    obtain ⟨hS₁, hI₁⟩ := state_bounds_at_eradicationTime hβ hγ hμ hr₁ hw₁.1 hw₁.2
    have hgron := norm_controlledSIRTraj_sub_le hβ hγ hM hr₁
      hw₁.1 (hμ.le.trans hw₁.2) hw₁0 hw₁1 hw₂.1 (hμ.le.trans hw₂.2) hw₂0 hT₁_nn
    have hst_eq : stateVec (w₁ 0) (w₁ 1) - stateVec (w₂ 0) (w₂ 1) = w₁ - w₂ := by
      rw [← euclid2_eta w₁, ← euclid2_eta w₂]
    rw [hst_eq] at hgron
    have hexp_le : Real.exp ((6 * β * M + γ + 1) * T₁) ≤ C :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT₁_le (by positivity))
    have hdiff_le : ‖controlledSIRTraj β γ r₁ (w₁ 0) (w₁ 1) T₁ -
        controlledSIRTraj β γ r₁ (w₂ 0) (w₂ 1) T₁‖ ≤ η := by
      calc ‖controlledSIRTraj β γ r₁ (w₁ 0) (w₁ 1) T₁ -
              controlledSIRTraj β γ r₁ (w₂ 0) (w₂ 1) T₁‖
          ≤ ‖w₁ - w₂‖ * C := hgron.trans (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _))
        _ ≤ (η / C) * C := mul_le_mul_of_nonneg_right
            (hnw.le.trans (min_le_right 1 (η / C))) hC.le
        _ = η := div_mul_cancel₀ η hC.ne'
    let r_sp := spliceControlAt T₁ r₁ immediateControl
    have hr_sp : r_sp ∈ admissibleControls := spliceControlAt_mem_admissibleControls T₁ hr₁ hr₀
    have hS_sp : controlledSIRS β γ r_sp (w₂ 0) (w₂ 1) T₁ =
        controlledSIRS β γ r₁ (w₂ 0) (w₂ 1) T₁ :=
      controlledSIRS_congr_control β γ hr_sp hr₁ (w₂ 0) (w₂ 1) hT₁_nn
        (fun s hs ↦ spliceControlAt_of_lt r₁ immediateControl hs.2) ⟨hT₁_nn, le_rfl⟩
    have hI_sp : controlledSIRI β γ r_sp (w₂ 0) (w₂ 1) T₁ =
        controlledSIRI β γ r₁ (w₂ 0) (w₂ 1) T₁ :=
      controlledSIRI_congr_control β γ hr_sp hr₁ (w₂ 0) (w₂ 1) hT₁_nn
        (fun s hs ↦ spliceControlAt_of_lt r₁ immediateControl hs.2) ⟨hT₁_nn, le_rfl⟩
    set x₂' := controlledSIRS β γ r₁ (w₂ 0) (w₂ 1) T₁
    set y₂' := controlledSIRI β γ r₁ (w₂ 0) (w₂ 1) T₁
    have hx₂'_0 : 0 ≤ x₂' :=
      controlledSIRS_nonneg (β := β) (γ := γ) hr₁ hw₂.1 (y := w₂ 1) hT₁_nn
    have hy₂'_0 : 0 ≤ y₂' :=
      controlledSIRI_nonneg (β := β) (γ := γ) hr₁ (x := w₂ 0) (hμ.le.trans hw₂.2) hT₁_nn
    have hx₂'_le : x₂' ≤ γ / β + η := by
      have hc := (abs_coord_le_norm _ 0).trans hdiff_le
      simp only [PiLp.sub_apply, ← controlledSIRS_def] at hc
      linarith [(abs_le.mp hc).1, hS₁]
    have hy₂'_le : y₂' ≤ μ + η := by
      have hc := (abs_coord_le_norm _ 1).trans hdiff_le
      simp only [PiLp.sub_apply, ← controlledSIRI_def] at hc
      linarith [(abs_le.mp hc).1, hI₁]
    have hrem := hrec x₂' y₂' hx₂'_0 hx₂'_le hy₂'_0 hy₂'_le
    set τ₂ := eradicationTime β γ μ immediateControl x₂' y₂'
    have hτ₂_nn : 0 ≤ τ₂ := eradicationTime_nonneg hβ hγ hμ hr₀ hx₂'_0 hy₂'_0
    have hmem_sp : T₁ + τ₂ ∈ eradicationSet β γ μ r_sp (w₂ 0) (w₂ 1) := by
      rw [eradicationSet_def]
      refine ⟨by linarith, fun s hs ↦ ?_⟩
      have hst : 0 ≤ s - T₁ := by linarith
      have hsh := congrArg (coordCLM 1)
        (controlledSIRTraj_add hβ hγ hr_sp hw₂.1 (hμ.le.trans hw₂.2) hT₁_nn hst)
      simp only [coordCLM_apply, ← controlledSIRI_def, add_sub_cancel, hS_sp, hI_sp] at hsh
      rw [hsh, controlledSIRI_congr_control β γ (shift_mem_admissibleControls hr_sp hT₁_nn) hr₀
        x₂' y₂' hst (fun u hu ↦ by
          have hle_T₁ : T₁ ≤ u + T₁ := by linarith [hu.1]
          simp [r_sp, spliceControlAt_of_le r₁ immediateControl hle_T₁,
            add_sub_cancel_right]) ⟨hst, le_rfl⟩]
      exact controlledSIRI_le_of_eradicationTime_le hβ hγ hμ hr₀ hx₂'_0 hy₂'_0 (by linarith)
    have hle_sp := (isLeast_eradicationTime hβ hγ hμ hr_sp hw₂.1 (hμ.le.trans hw₂.2)).2 hmem_sp
    have hmin_le := minEradicationTime_le_eradicationTime hβ hγ hμ hr_sp hw₂.1 (hμ.le.trans hw₂.2)
    simp only [minEradicationTimeVec]
    linarith
  rw [Real.dist_eq, abs_lt]
  have hdist' : ‖z₀ - z‖ < δ := by rwa [norm_sub_rev, ← dist_eq_norm]
  have hdist'' : ‖z - z₀‖ < δ := by rwa [← dist_eq_norm]
  exact ⟨by linarith [hone z z₀ hz hz₀ hz_M0 hz_M1 hz₀_M0 hz₀_M1 hdist''],
    by linarith [hone z₀ z hz₀ hz hz₀_M0 hz₀_M1 hz_M0 hz_M1 hdist']⟩

/-! ### 4. Viscosity Subsolution and Supersolution Properties of `minEradicationTimeVec` -/

lemma lower_bound_minEradicationTime_of_gt {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hμ : 0 < μ) {x y : ℝ} (hx : 0 ≤ x) (hy : μ < y) :
    Real.log (y / μ) / (2 * γ) ≤ minEradicationTime β γ μ x y := by
  set t₀ := Real.log (y / μ) / (2 * γ)
  have ht₀_pos : 0 < t₀ := div_pos (Real.log_pos ((one_lt_div hμ).mpr hy)) (by positivity)
  rw [minEradicationTime_def]
  refine le_csInf ⟨_, mem_image_of_mem _ zeroControl_mem_admissibleControls⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  by_contra hlt
  push Not at hlt
  have hI_le := controlledSIRI_le_of_eradicationTime_le hβ hγ hμ hr hx (hμ.le.trans hy.le) hlt.le
  rw [controlledSIRI_eq_mul_exp hβ hγ hr hx (hμ.le.trans hy.le) ht₀_pos.le] at hI_le
  have hint_ge : -γ * t₀ ≤ ∫ s in (0 : ℝ)..t₀, (β * controlledSIRS β γ r x y s - γ) := by
    calc -γ * t₀ = ∫ _ in (0 : ℝ)..t₀, (-γ) := by simp [smul_eq_mul, mul_comm]
      _ ≤ ∫ s in (0 : ℝ)..t₀, (β * controlledSIRS β γ r x y s - γ) :=
        intervalIntegral.integral_mono_on ht₀_pos.le intervalIntegrable_const
          (((continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).sub
            continuous_const).intervalIntegrable 0 t₀)
          fun s hs ↦ by
            have hSs := controlledSIRS_nonneg (β := β) (γ := γ) hr hx (y := y) hs.1
            nlinarith
  have hexp_ge : y * Real.exp (-γ * t₀) ≤
      y * Real.exp (∫ s in (0 : ℝ)..t₀, (β * controlledSIRS β γ r x y s - γ)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_ge) (hμ.le.trans hy.le)
  have hgt_μ : μ < y * Real.exp (-γ * t₀) := by
    have hlog : Real.log (μ / y) < -γ * t₀ := by
      dsimp only [t₀]
      rw [Real.log_div hμ.ne' (hμ.trans hy).ne', Real.log_div (hμ.trans hy).ne' hμ.ne']
      have hpos : 0 < Real.log y - Real.log μ :=
        sub_pos.mpr (Real.log_lt_log hμ hy)
      have h1 : -γ * ((Real.log y - Real.log μ) / (2 * γ)) = -(Real.log y - Real.log μ) / 2 := by
        field_simp
      rw [h1]; linarith
    have hexp_lt := Real.exp_lt_exp.mpr hlog
    rw [Real.exp_log (div_pos hμ (hμ.trans hy))] at hexp_lt
    have hm := mul_lt_mul_of_pos_left hexp_lt (hμ.trans hy)
    rwa [mul_div_cancel₀ μ (hμ.trans hy).ne'] at hm
  linarith

private lemma hasDerivWithinAt_controlledSIRTraj_const_zero {β γ c : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hc : c ∈ Icc (0 : ℝ) 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasDerivWithinAt (controlledSIRTraj β γ (fun _ ↦ c) x y)
      (sirConstVel β γ c (stateVec x y)) (Ici 0) 0 := by
  have hrc : (fun _ : ℝ ↦ c) ∈ admissibleControls :=
    mem_admissibleControls_iff.mpr ⟨measurable_const, fun _ _ ↦ hc⟩
  have hsol := (isControlledSIRSol_def _ _ _ _ _ _ ▸
    isControlledSIRSol_controlledSIRTraj hβ hγ hrc hx hy).2
  let f : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ sirField β γ (fun _ ↦ c) s (controlledSIRTraj β γ (fun _ ↦ c) x y s)
  have hf_cont : Continuous f := by
    have hc0 : Continuous fun s ↦
        -β * controlledSIRS β γ (fun _ ↦ c) x y s * controlledSIRI β γ (fun _ ↦ c) x y s -
          c * controlledSIRS β γ (fun _ ↦ c) x y s :=
      (((continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).mul
        (continuous_controlledSIRI _ _ _ _ _)).sub
        (continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)))
    have hc1 : Continuous fun s ↦
        β * controlledSIRS β γ (fun _ ↦ c) x y s * controlledSIRI β γ (fun _ ↦ c) x y s -
          γ * controlledSIRI β γ (fun _ ↦ c) x y s :=
      (((continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).mul
        (continuous_controlledSIRI _ _ _ _ _)).sub
        (continuous_const.mul (continuous_controlledSIRI _ _ _ _ _)))
    have hfeq : f = (fun p : ℝ × ℝ ↦ stateVec p.1 p.2) ∘ fun s ↦
        (-β * controlledSIRS β γ (fun _ ↦ c) x y s * controlledSIRI β γ (fun _ ↦ c) x y s -
            c * controlledSIRS β γ (fun _ ↦ c) x y s,
          β * controlledSIRS β γ (fun _ ↦ c) x y s * controlledSIRI β γ (fun _ ↦ c) x y s -
            γ * controlledSIRI β γ (fun _ ↦ c) x y s) := by
      ext s i; simp [f, sirField_def, ← controlledSIRS_def, ← controlledSIRI_def]
    rw [hfeq]
    exact continuous_stateVec.comp (hc0.prodMk hc1)
  have hf0 : f 0 = sirConstVel β γ c (stateVec x y) := by
    ext i; fin_cases i <;> simp [f, sirField_def, sirConstVel]
  have hint_deriv : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, f s) (f 0) 0 :=
    intervalIntegral.integral_hasStrictDerivAt_right
      (hf_cont.intervalIntegrable 0 0) (hf_cont.stronglyMeasurableAtFilter volume (𝓝 0))
      hf_cont.continuousAt |>.hasDerivAt
  have hadd : HasDerivWithinAt (fun t ↦ stateVec x y + ∫ s in (0 : ℝ)..t, f s)
      (sirConstVel β γ c (stateVec x y)) (Ici 0) 0 := by
    simpa only [hf0, zero_add] using (hint_deriv.const_add (stateVec x y)).hasDerivWithinAt
  exact hadd.congr (fun t ht ↦ hsol t ht) (by simp)

/-- `minEradicationTimeVec` is a Crandall–Lions viscosity subsolution of $\mathcal{D}[u] = 1$ on
$\Omega = (0, \infty) \times (\mu, \infty)$. -/
theorem isHJBViscositySubsol_minEradicationTimeVec {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    IsHJBViscositySubsol β γ μ (minEradicationTimeVec β γ μ) := by
  intro z₀ hz₀ φ hφ hta
  rw [TauCeti.PDE.touchesFromAboveOn_iff] at hta
  have hnhds : 𝓝[sirOpenDomain μ] z₀ = 𝓝 z₀ :=
    nhdsWithin_eq_nhds.mpr ((isOpen_sirOpenDomain μ).mem_nhds hz₀)
  rw [hnhds] at hta
  -- Suffices to show `⟪-sirConstVel β γ c z₀, ∇ φ z₀⟫_ℝ ≤ 1` for `c = 0` and `c = 1`:
  rw [hjbHamiltonian_eq_max β γ hz₀.1.le]
  have hconst_le : ∀ c ∈ Icc (0 : ℝ) 1, ⟪-sirConstVel β γ c z₀, ∇ φ z₀⟫_ℝ ≤ 1 := by
    intro c hc
    have hrc : (fun _ : ℝ ↦ c) ∈ admissibleControls :=
      mem_admissibleControls_iff.mpr ⟨measurable_const, fun _ _ ↦ hc⟩
    let γ_c : ℝ → EuclideanSpace ℝ (Fin 2) := controlledSIRTraj β γ (fun _ ↦ c) (z₀ 0) (z₀ 1)
    have hγ0 : γ_c 0 = z₀ := by rw [euclid2_eta z₀]; simp [γ_c]
    have hγ_deriv : HasDerivWithinAt γ_c (sirConstVel β γ c z₀) (Ici 0) 0 := by
      simpa only [← euclid2_eta z₀] using
        hasDerivWithinAt_controlledSIRTraj_const_zero hβ hγ hc hz₀.1.le (hμ.le.trans hz₀.2.le)
    have hcomp_deriv : HasDerivWithinAt (φ ∘ γ_c) ⟪∇ φ z₀, sirConstVel β γ c z₀⟫_ℝ (Ici 0) 0 := by
      have hf0 := (hφ.differentiableAt one_ne_zero).hasFDerivAt
      rw [← toDual_gradient] at hf0
      have hf : HasFDerivAt φ (toDual ℝ (EuclideanSpace ℝ (Fin 2)) (∇ φ z₀)) (γ_c 0) :=
        hγ0.symm ▸ hf0
      simpa only [toDual_apply_apply] using hf.comp_hasDerivWithinAt 0 hγ_deriv
    have hslope_lim : Tendsto (slope (φ ∘ γ_c) 0) (𝓝[>] (0 : ℝ))
        (𝓝 ⟪∇ φ z₀, sirConstVel β γ c z₀⟫_ℝ) := by
      have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by
        ext t; simp [lt_iff_le_and_ne, eq_comm]
      simpa only [hset] using hasDerivWithinAt_iff_tendsto_slope.mp hcomp_deriv
    set t_min := Real.log (z₀ 1 / μ) / (2 * γ)
    have ht_min_pos : 0 < t_min :=
      div_pos (Real.log_pos ((one_lt_div hμ).mpr hz₀.2)) (by positivity)
    have ht_min_le : t_min ≤ minEradicationTime β γ μ (z₀ 0) (z₀ 1) :=
      lower_bound_minEradicationTime_of_gt hβ hγ hμ hz₀.1.le hz₀.2
    have hev_touch : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        minEradicationTimeVec β γ μ (γ_c t) ≤ φ (γ_c t) := by
      have hcont0 : Tendsto γ_c (𝓝 (0 : ℝ)) (𝓝 z₀) :=
        hγ0 ▸ (continuous_controlledSIRTraj β γ (fun _ ↦ c) (z₀ 0) (z₀ 1)).tendsto 0
      exact (hcont0.mono_left nhdsWithin_le_nhds).eventually hta.2.2
    have hslope_ge : ∀ᶠ t in 𝓝[>] (0 : ℝ), -1 ≤ slope (φ ∘ γ_c) 0 t := by
      filter_upwards [hev_touch, Ioo_mem_nhdsGT ht_min_pos] with t htouch ht_mem
      have ht0 : 0 < t := ht_mem.1
      have ht_le_u : t ≤ minEradicationTime β γ μ (z₀ 0) (z₀ 1) := ht_mem.2.le.trans ht_min_le
      have hdpp := minEradicationTime_dpp hβ hγ hμ hz₀.1.le (hμ.le.trans hz₀.2.le) ht0.le ht_le_u
      have hu_le : minEradicationTime β γ μ (z₀ 0) (z₀ 1) ≤
          t + minEradicationTimeVec β γ μ (γ_c t) := by
        rw [hdpp, minEradicationTimeVec_def]
        simp only [γ_c, ← controlledSIRS_def, ← controlledSIRI_def]
        refine csInf_le ⟨(0 : ℝ), ?_⟩ ⟨fun _ ↦ c, hrc, rfl⟩
        rintro _ ⟨r', hr', rfl⟩
        have hnn := minEradicationTime_nonneg hβ hγ hμ
          (controlledSIRS_nonneg (β := β) (γ := γ) hr' hz₀.1.le (y := z₀ 1) ht0.le)
          (controlledSIRI_nonneg (β := β) (γ := γ) hr' (x := z₀ 0) (hμ.le.trans hz₀.2.le) ht0.le)
        linarith
      have hφ_ineq : φ z₀ ≤ t + φ (γ_c t) := by
        calc φ z₀ = minEradicationTimeVec β γ μ z₀ := hta.2.1.symm
          _ ≤ t + minEradicationTimeVec β γ μ (γ_c t) := hu_le
          _ ≤ t + φ (γ_c t) := by linarith
      rw [slope_def_field, Function.comp_apply, Function.comp_apply, hγ0, sub_zero,
        le_div_iff₀ ht0]
      linarith
    have hge := ge_of_tendsto hslope_lim hslope_ge
    rw [inner_neg_left, real_inner_comm]
    linarith
  exact max_le (hconst_le 0 ⟨le_rfl, zero_le_one⟩) (hconst_le 1 ⟨zero_le_one, le_rfl⟩)

/-- `minEradicationTimeVec` is a Crandall–Lions viscosity supersolution of $\mathcal{D}[u] = 1$ on
$\Omega = (0, \infty) \times (\mu, \infty)$. -/
theorem isHJBViscositySupersol_minEradicationTimeVec {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    IsHJBViscositySupersol β γ μ (minEradicationTimeVec β γ μ) := by
  intro z₀ hz₀ φ hφ htb
  rw [TauCeti.PDE.touchesFromBelowOn_iff] at htb
  have hnhds : 𝓝[sirOpenDomain μ] z₀ = 𝓝 z₀ :=
    nhdsWithin_eq_nhds.mpr ((isOpen_sirOpenDomain μ).mem_nhds hz₀)
  rw [hnhds] at htb
  by_contra hlt1
  push Not at hlt1
  set η : ℝ := (1 - hjbHamiltonian β γ z₀ (∇ φ z₀)) / 3
  have hη : 0 < η := by dsimp only [η]; linarith
  -- Continuity of `z ↦ hjbHamiltonian β γ z (∇ φ z)` at `z₀` and `C¹` of `φ` near `z₀`:
  have hgrad_cont : ContinuousAt (∇ φ) z₀ :=
    (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.continuousAt.comp
      (hφ.continuousAt_fderiv one_ne_zero)
  have hH_cont : ContinuousAt (fun z ↦ hjbHamiltonian β γ z (∇ φ z)) z₀ :=
    (continuous_hjbHamiltonian β γ).continuousAt.comp (continuousAt_id.prodMk hgrad_cont)
  have hH_lt : hjbHamiltonian β γ z₀ (∇ φ z₀) < 1 - 2 * η := by dsimp only [η]; linarith
  have hev_open : ∀ᶠ z in 𝓝 z₀, z ∈ sirOpenDomain μ :=
    Filter.eventually_of_mem ((isOpen_sirOpenDomain μ).mem_nhds hz₀) fun _ hz ↦ hz
  have hev_all := (hev_open.and htb.2.2).and
    ((hφ.eventually (by simp)).and (hH_cont.eventually (Iio_mem_nhds hH_lt)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev_all
  -- Uniform speed bound of `sirField` for trajectories starting at `z₀`:
  set M₀ : ℝ := z₀ 0 + z₀ 1 + 1
  set V_max : ℝ := (β * M₀ * M₀ + M₀) + (β * M₀ * M₀ + γ * M₀) + 1
  have hV_max_pos : 0 < V_max := by
    have h0 := hz₀.1; have h1 := hμ.trans hz₀.2
    dsimp only [V_max, M₀]; positivity
  set t_min := Real.log (z₀ 1 / μ) / (2 * γ)
  have ht_min_pos : 0 < t_min :=
    div_pos (Real.log_pos ((one_lt_div hμ).mpr hz₀.2)) (by positivity)
  set t : ℝ := min t_min (δ / (2 * V_max))
  have ht_pos : 0 < t := lt_min ht_min_pos (div_pos hδ (by positivity))
  have ht_le_u : t ≤ minEradicationTime β γ μ (z₀ 0) (z₀ 1) :=
    (min_le_left _ _).trans (lower_bound_minEradicationTime_of_gt hβ hγ hμ hz₀.1.le hz₀.2)
  -- For EVERY `r ∈ admissibleControls`, `t + u(z^r(t)) ≥ u(z₀) + 2 * η * t`:
  have hlower_all : ∀ r ∈ admissibleControls,
      minEradicationTimeVec β γ μ z₀ + 2 * η * t ≤
        t + minEradicationTime β γ μ
          (controlledSIRS β γ r (z₀ 0) (z₀ 1) t) (controlledSIRI β γ r (z₀ 0) (z₀ 1) t) := by
    intro r hr
    let γ_r : ℝ → EuclideanSpace ℝ (Fin 2) := controlledSIRTraj β γ r (z₀ 0) (z₀ 1)
    have hγ0 : γ_r 0 = z₀ := by rw [euclid2_eta z₀]; simp [γ_r]
    have hsol := (isControlledSIRSol_def _ _ _ _ _ _ ▸
      isControlledSIRSol_controlledSIRTraj hβ hγ hr hz₀.1.le (hμ.le.trans hz₀.2.le)).2
    have hvel_le : ∀ s ≥ 0, ‖sirField β γ r s (γ_r s)‖ ≤ V_max := by
      intro s hs
      have hs0 := controlledSIRS_nonneg (β := β) (γ := γ) hr hz₀.1.le (y := z₀ 1) hs
      have hsM : controlledSIRS β γ r (z₀ 0) (z₀ 1) s ≤ M₀ :=
        (controlledSIRS_le_init (γ := γ) hβ hr (z₀ 0) (z₀ 1) hs).trans
          (by dsimp only [M₀]; linarith [hμ.trans hz₀.2])
      have hi0 := controlledSIRI_nonneg (β := β) (γ := γ) hr (x := z₀ 0)
        (hμ.le.trans hz₀.2.le) hs
      have hiM : controlledSIRI β γ r (z₀ 0) (z₀ 1) s ≤ M₀ :=
        (controlledSIRI_le_init_sum hγ hr hz₀.1.le hs).trans (by dsimp only [M₀]; linarith)
      have hrs := (mem_admissibleControls_iff.mp hr).2 s hs
      have hM₀_nn : 0 ≤ M₀ := by dsimp only [M₀]; linarith [hz₀.1, hμ.trans hz₀.2]
      have hprod_si : controlledSIRS β γ r (z₀ 0) (z₀ 1) s *
          controlledSIRI β γ r (z₀ 0) (z₀ 1) s ≤ M₀ * M₀ :=
        mul_le_mul hsM hiM hi0 hM₀_nn
      have hb_si : β * controlledSIRS β γ r (z₀ 0) (z₀ 1) s *
          controlledSIRI β γ r (z₀ 0) (z₀ 1) s ≤ β * M₀ * M₀ := by
        calc β * controlledSIRS β γ r (z₀ 0) (z₀ 1) s * controlledSIRI β γ r (z₀ 0) (z₀ 1) s
            = β * (controlledSIRS β γ r (z₀ 0) (z₀ 1) s *
                controlledSIRI β γ r (z₀ 0) (z₀ 1) s) := mul_assoc _ _ _
          _ ≤ β * (M₀ * M₀) := mul_le_mul_of_nonneg_left hprod_si hβ.le
          _ = β * M₀ * M₀ := (mul_assoc _ _ _).symm
      calc ‖sirField β γ r s (γ_r s)‖
          ≤ |sirField β γ r s (γ_r s) 0| + |sirField β γ r s (γ_r s) 1| := norm_le_abs_add_abs _
        _ ≤ (β * M₀ * M₀ + M₀) + (β * M₀ * M₀ + γ * M₀) := by
            simp only [sirField_zero, sirField_one, γ_r, ← controlledSIRS_def, ← controlledSIRI_def]
            refine add_le_add (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩)
            · have hrs_s : r s * controlledSIRS β γ r (z₀ 0) (z₀ 1) s ≤ M₀ :=
                (mul_le_of_le_one_left hs0 hrs.2).trans hsM
              linarith
            · linarith [mul_nonneg hβ.le (mul_nonneg hs0 hi0), mul_nonneg hrs.1 hs0]
            · linarith [mul_nonneg hβ.le (mul_nonneg hs0 hi0), mul_le_mul_of_nonneg_left hiM hγ.le]
            · linarith [mul_nonneg hγ.le hi0, mul_nonneg hγ.le hM₀_nn, hb_si]
        _ ≤ V_max := by dsimp only [V_max]; linarith
    have hin_ball : ∀ s ∈ Icc 0 t, dist (γ_r s) z₀ < δ := by
      intro s hs
      rw [dist_eq_norm]
      have heq : γ_r s - z₀ = ∫ u in (0 : ℝ)..s, sirField β γ r u (γ_r u) := by
        dsimp only [γ_r]
        rw [hsol s hs.1, ← euclid2_eta z₀, add_sub_cancel_left]
      rw [heq]
      calc ‖∫ u in (0 : ℝ)..s, sirField β γ r u (γ_r u)‖
          ≤ V_max * |s - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
              rw [uIoc_of_le hs.1] at hu
              exact hvel_le u hu.1.le
        _ = V_max * s := by rw [sub_zero, abs_of_nonneg hs.1]
        _ ≤ V_max * (δ / (2 * V_max)) :=
            mul_le_mul_of_nonneg_left (hs.2.trans (min_le_right _ _)) hV_max_pos.le
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ
    have hγ_ac_ae :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := γ_r) (g := fun u ↦ sirField β γ r u (γ_r u)) ht_pos.le
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht_pos.le).mp
          (intervalIntegrable_sirField_of_continuousOn (β := β) (γ := γ) hr le_rfl ht_pos.le
            (continuous_controlledSIRTraj β γ r (z₀ 0) (z₀ 1)).continuousOn))).mpr
        fun u hu ↦ by rw [hγ0]; dsimp only [γ_r]; rw [hsol u hu.1, ← euclid2_eta z₀]
    have hφγ_ac : AbsolutelyContinuousOnInterval (φ ∘ γ_r) 0 t :=
      hγ_ac_ae.1.comp_of_contDiffAt fun z ⟨s, hs, hzs⟩ ↦ by
        rw [uIcc_of_le ht_pos.le] at hs
        exact hzs ▸ (hball (hin_ball s hs)).2.1
    let g_der : ℝ → ℝ := fun s ↦ ⟪∇ φ (γ_r s), sirField β γ r s (γ_r s)⟫_ℝ
    have hg_ae_uIoc : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt (φ ∘ γ_r) (g_der s) s := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hγ_ac_ae.2] with s hs_der hs_mem
      rw [uIoc_of_le ht_pos.le] at hs_mem
      have hs_icc : s ∈ Icc 0 t := ⟨hs_mem.1.le, hs_mem.2⟩
      have hcd := (hball (hin_ball s hs_icc)).2.1
      have hf := (hcd.differentiableAt one_ne_zero).hasFDerivAt
      rw [← toDual_gradient] at hf
      simpa only [g_der, toDual_apply_apply] using hf.comp_hasDerivAt s (hs_der hs_icc)
    have hg_ii : IntervalIntegrable g_der volume 0 t :=
      hφγ_ac.intervalIntegrable_of_ae_hasDerivAt hg_ae_uIoc
    have hftc : ∫ s in (0 : ℝ)..t, g_der s = φ (γ_r t) - φ z₀ := by
      simpa only [Function.comp_apply, hγ0] using
        hφγ_ac.integral_eq_sub_of_ae_hasDerivAt hg_ae_uIoc
    have hint_ge : (-(1 - 2 * η)) * t ≤ ∫ s in (0 : ℝ)..t, g_der s := by
      calc (-(1 - 2 * η)) * t = ∫ _ in (0 : ℝ)..t, (-(1 - 2 * η)) := by
            simp [smul_eq_mul]; ring
        _ ≤ ∫ s in (0 : ℝ)..t, g_der s := by
          refine intervalIntegral.integral_mono_on ht_pos.le intervalIntegrable_const hg_ii
            fun s hs ↦ ?_
          have hb := hball (hin_ball s hs)
          have hvel_eq : sirField β γ r s (γ_r s) = sirConstVel β γ (r s) (γ_r s) := by
            rw [sirField_def, sirConstVel_def]
          have hH_le : ⟪-sirConstVel β γ (r s) (γ_r s), ∇ φ (γ_r s)⟫_ℝ ≤
              hjbHamiltonian β γ (γ_r s) (∇ φ (γ_r s)) :=
            inner_neg_sirConstVel_le_hjbHamiltonian β γ
              ((mem_admissibleControls_iff.mp hr).2 s hs.1) hb.1.1.1.le (∇ φ (γ_r s))
          have hlt_s : hjbHamiltonian β γ (γ_r s) (∇ φ (γ_r s)) < 1 - 2 * η := hb.2.2
          dsimp only [g_der]
          rw [hvel_eq, real_inner_comm]
          rw [inner_neg_left] at hH_le
          linarith
    have htouch_t : φ (γ_r t) ≤ minEradicationTimeVec β γ μ (γ_r t) :=
      (hball (hin_ball t ⟨ht_pos.le, le_rfl⟩)).1.2
    have huz0 : minEradicationTimeVec β γ μ z₀ = φ z₀ := htb.2.1
    simp only [minEradicationTimeVec, γ_r, ← controlledSIRS_def, ← controlledSIRI_def] at htouch_t
    linarith
  have hdpp := minEradicationTime_dpp hβ hγ hμ hz₀.1.le (hμ.le.trans hz₀.2.le) ht_pos.le ht_le_u
  have hge_inf : minEradicationTimeVec β γ μ z₀ + 2 * η * t ≤
      minEradicationTime β γ μ (z₀ 0) (z₀ 1) := by
    rw [hdpp]
    refine le_csInf ⟨_, mem_image_of_mem _ zeroControl_mem_admissibleControls⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    exact hlower_all r hr
  simp only [minEradicationTimeVec] at hge_inf
  nlinarith

/-- `minEradicationTimeVec` is a Crandall–Lions viscosity solution of $\mathcal{D}[u] = 1$ on
$\Omega = (0, \infty) \times (\mu, \infty)$. -/
theorem isHJBViscositySol_minEradicationTimeVec {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    IsHJBViscositySol β γ μ (minEradicationTimeVec β γ μ) :=
  ⟨isHJBViscositySubsol_minEradicationTimeVec hβ hγ hμ,
    isHJBViscositySupersol_minEradicationTimeVec hβ hγ hμ⟩


end

end Papers.arxiv_2502_19890
