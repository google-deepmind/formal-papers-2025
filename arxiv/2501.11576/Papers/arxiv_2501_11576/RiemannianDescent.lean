module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Renfeng Peng, Bin Gao, Xin
   Wang, "Riemannian Optimization for Holevo Capacity", arXiv:2501.11576 (v1),
   https://arxiv.org/abs/2501.11576. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11576.HolevoGradients
public import Papers.arxiv_2501_11576.DepolarizingAndCQ

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Riemannian Gradient Descent with Armijo Line Search and Iteration Complexity

Formalization of the Riemannian gradient descent (RGD) algorithm (Algorithm `alg: RGD`),
depolarizing channel regularization, Armijo backtracking stepsize existence, monotone cost
decrease, capacity lower-bound guarantees, and $\mathcal{O}(1/\epsilon^2)$ iteration complexity
from Section III of `arXiv:2501.11576v1`:

1. **First-order criticality (`IsCriticalPoint`)**:
   vanishing of the Riemannian gradient $\mathrm{grad}\,f_{\Phi}(m) = 0$ on
   $\mathcal{M}_N = \Delta_+^{N-1} \times (\mathrm{S}^{d_A-1})^N$, equivalent to
   $\|\mathrm{grad}\,f_{\Phi}(m)\|_m^2 = 0$ (`isCriticalPoint_iff_holevoNormSq_eq_zero`) and
   vanishing of both the simplex and sphere gradient components
   (`isCriticalPoint_iff_components`).
2. **Depolarizing channel regularization (`regChannel`)**:
   regularized channel $\Phi_\delta = \mathcal{D}_\delta^{(d_B)} \circ \Phi = (1 - \delta)\Phi +
   \delta \mathcal{D}$ for $\delta \in [0, 1]$, ensuring strict positive definiteness of all
   output density matrices for $\delta \in (0, 1]$ (`regChannel_posDef`), recovering $\Phi$ at
   $\delta = 0$ (`regChannel_zero`), and bounding $\chi(\Phi_\delta)$ by King's depolarizing
   capacity formula (`holevoChi_regChannel_le_depolarizing`).
3. **Armijo backtracking line search & RGD iteration (`SatisfiesArmijo`, `rgdStep`, `rgdIter`)**:
   existence of a strictly positive Armijo stepsize $s > 0$ at any non-critical point where pure
   output states are positive definite (`exists_armijo_stepsize`), automatic applicability at
   every non-critical point of any regularized channel $\Phi_\delta$ with $\delta \in (0, 1]$
   (`exists_armijo_stepsize_regChannel`), monotone non-increase of $f_{\Phi}(m^{(t)})$ along RGD
   iterates (`holevoCost_rgdIter_antitone`), and lower-bound guarantees
   $0 \le -f_{\Phi}(m^{(t)}) \le \chi(\Phi) \le C(\Phi)$
   (`neg_holevoCost_rgdIter_le_holevoChi`, `neg_holevoCost_rgdIter_le_classicalCapacity`).
4. **$\mathcal{O}(1/\epsilon^2)$ iteration complexity (`rgd_iteration_complexity_bound`)**:
   telescoping descent bound $\alpha \sum_{t=0}^{T-1} \|\mathrm{grad}\,f_{\Phi}(m^{(t)})\|_m^2
   \le f_{\Phi}(m^{(0)}) + \chi(\Phi)$ (`rgd_sum_holevoNormSq_le`), upper bound
   $T < (f_{\Phi}(m^{(0)}) + \chi(\Phi)) / (\alpha \epsilon^2)$ while squared gradient norms
   exceed $\epsilon^2$ (`rgd_iteration_complexity_bound`), and attainment of an
   $\epsilon$-stationary point within $\lfloor (f_{\Phi}(m^{(0)}) + \chi(\Phi)) /
   (\alpha \epsilon^2) \rfloor + 1$ iterations (`rgd_exists_eps_stationary_within_steps`).

## Main declarations

- `IsCriticalPoint`, `isCriticalPoint_def`, `isCriticalPoint_iff`,
  `isCriticalPoint_iff_holevoNormSq_eq_zero`,
  `holevoNormSq_holevoCostRGrad_pos_of_not_isCriticalPoint`, `isCriticalPoint_iff_components`.
- `regChannel`, `regChannel_apply`, `regChannel_apply_density`, `regChannel_posDef`,
  `regChannel_zero`, `regChannel_one_apply_density`, `holevoChi_regChannel_le_depolarizing`.
- `SatisfiesArmijo`, `exists_armijo_stepsize`, `exists_armijo_stepsize_regChannel`,
  `hasDerivAt_holevoCost_retract_regChannel`, `holevoCostRGrad_kronecker_snd_apply_regChannel`,
  `rgdStep`, `rgdStep_def`, `rgdStep_eq_self_of_isCriticalPoint`, `rgdIter`, `rgdIter_zero`,
  `rgdIter_succ`, `holevoCost_rgdStep_le`, `holevoCost_rgdIter_antitone`,
  `neg_holevoCost_rgdIter_monotone`, `neg_holevoCost_rgdIter_nonneg`,
  `neg_holevoCost_rgdIter_le_holevoChi`, `neg_holevoCost_rgdIter_le_classicalCapacity`.
- `retraction_descent_of_armijo`, `rgd_sum_holevoNormSq_le`,
  `rgd_iteration_complexity_bound_le`, `rgd_iteration_complexity_bound`,
  `rgd_exists_eps_stationary_within_steps`, `satisfiesArmijo_of_pullbackSmooth`,
  `exists_armijoBacktrack_stepsize_ge`, `rgd_exists_eps_stationary_of_armijo_lb`,
  `nonvacuous_armijo_regChannel`, `nonvacuous_rgd_iteration_complexity`,
  `nonvacuous_rgd_iteration_complexity_noncrit`, `nonvacuous_armijoBacktrack_stepsize_ge`.

## Source correspondence

- `arxiv_v1.tex` (`arXiv:2501.11576v1`), Section III,
  lines 245–263:
  - First-order criticality $\mathrm{grad}\,f_{\mathcal{N}}(m^*) = 0$ (line 246):
    `IsCriticalPoint`, `isCriticalPoint_iff_holevoNormSq_eq_zero`.
  - Algorithm `alg: RGD` with Armijo backtracking line search (lines 245–260):
    `SatisfiesArmijo`, `exists_armijo_stepsize`, `rgdStep`, `rgdIter`,
    `holevoCost_rgdIter_antitone`, `neg_holevoCost_rgdIter_le_holevoChi`,
    `neg_holevoCost_rgdIter_le_classicalCapacity`.
  - Depolarizing regularization $\mathcal{N}' = (1 - \delta)\mathcal{N} + \delta\mathcal{D}$ for
    $\delta \in (0, 1)$ (line 262): `regChannel`, `regChannel_posDef`,
    `exists_armijo_stepsize_regChannel`, `hasDerivAt_holevoCost_retract_regChannel`,
    `holevoCostRGrad_kronecker_snd_apply_regChannel`.
  - $\mathcal{O}(1/\epsilon^2)$ stationarity complexity bound (Boumal et al., line 246):
    `rgd_sum_holevoNormSq_le`, `rgd_iteration_complexity_bound`,
    `rgd_exists_eps_stationary_within_steps`, `satisfiesArmijo_of_pullbackSmooth`,
    `exists_armijoBacktrack_stepsize_ge`, `rgd_exists_eps_stationary_of_armijo_lb`.

-/

public section

namespace Papers.arxiv_2501_11576

noncomputable section

open Filter Matrix QuantumInformation Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. First-order criticality on the Holevo product manifold -/

section FirstOrderCriticality

/-- First-order criticality predicate on `HolevoManifold n N`: a point `m` is a critical point
of the Holevo cost function $f_{\Phi}$ when its Riemannian gradient $\mathrm{grad}\,f_{\Phi}(m)$
vanishes. -/
def IsCriticalPoint {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (m : HolevoManifold n N) : Prop :=
  holevoCostRGrad Φ m = 0

/-- Definitional unfolding of `IsCriticalPoint`. -/
theorem isCriticalPoint_def {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (m : HolevoManifold n N) :
    IsCriticalPoint Φ m ↔ holevoCostRGrad Φ m = 0 := Iff.rfl

/-- Simplification of `IsCriticalPoint Φ m` to `holevoCostRGrad Φ m = 0`. -/
@[simp] theorem isCriticalPoint_iff {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (m : HolevoManifold n N) :
    IsCriticalPoint Φ m ↔ holevoCostRGrad Φ m = 0 := Iff.rfl

/-- A point `m` is a critical point of `holevoCost Φ` iff the squared Riemannian norm
`holevoNormSq (holevoCostRGrad Φ m)` vanishes. -/
theorem isCriticalPoint_iff_holevoNormSq_eq_zero {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {N : ℕ} (Φ : QuantumChannel n k) (m : HolevoManifold n N) :
    IsCriticalPoint Φ m ↔ holevoNormSq (holevoCostRGrad Φ m) = 0 :=
  (holevoNormSq_eq_zero_iff (holevoCostRGrad Φ m)).symm

/-- At any non-critical point `m`, the squared Riemannian norm of `holevoCostRGrad Φ m` is
strictly positive. -/
theorem holevoNormSq_holevoCostRGrad_pos_of_not_isCriticalPoint {n k : Type*} [Fintype n]
    [Fintype k] [DecidableEq k] {N : ℕ} (Φ : QuantumChannel n k) (m : HolevoManifold n N)
    (hcrit : ¬ IsCriticalPoint Φ m) :
    0 < holevoNormSq (holevoCostRGrad Φ m) :=
  lt_of_le_of_ne (holevoNormSq_nonneg _)
    (Ne.symm (mt (isCriticalPoint_iff_holevoNormSq_eq_zero Φ m).mpr hcrit))

/-- Componentwise characterization of first-order criticality on the product manifold
$\Delta_+^{N-1} \times (\mathrm{S}^{d_A-1})^N$. -/
theorem isCriticalPoint_iff_components {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (m : HolevoManifold n N) :
    IsCriticalPoint Φ m ↔
      (holevoCostRGrad Φ m).1 = 0 ∧ ∀ i, (holevoCostRGrad Φ m).2 i = 0 :=
  ⟨fun h ↦ ⟨congrArg Prod.fst h, fun i ↦ congrFun (congrArg Prod.snd h) i⟩,
   fun ⟨h1, h2⟩ ↦ HolevoTangent.ext h1 h2⟩

end FirstOrderCriticality

/-! ### 2. Depolarizing channel regularization (`regChannel`) -/

section DepolarizingRegularization

/-- Depolarizing channel regularization
$\Phi_\delta = \mathcal{D}_\delta^{(d_B)} \circ \Phi = (1 - \delta)\Phi + \delta \mathcal{D}$
used to ensure strict positivity of output states and smoothness of $f_{\Phi_\delta}$ during
Riemannian gradient descent. -/
def regChannel {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] [Nonempty k]
    (Φ : QuantumChannel n k) (delta : ℝ) (hdelta0 : 0 ≤ delta) (hdelta1 : delta ≤ 1) :
    QuantumChannel n k :=
  (depolarizingChannel k delta hdelta0 hdelta1).comp Φ

/-- Pointwise evaluation of `regChannel`. -/
@[simp, grind =] theorem regChannel_apply {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    [Nonempty k] (Φ : QuantumChannel n k) (delta : ℝ) (hdelta0 : 0 ≤ delta) (hdelta1 : delta ≤ 1)
    (X : CStarMatrix n n ℂ) :
    regChannel Φ delta hdelta0 hdelta1 X =
      depolarizingChannel k delta hdelta0 hdelta1 (Φ X) := by rfl

/-- Action of `regChannel` on a density matrix $\rho$:
$\Phi_\delta(\rho) = (1 - \delta)\Phi(\rho) + (\delta / d_B) \mathbb{I}_{d_B}$. -/
theorem regChannel_apply_density {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    [Nonempty k] (Φ : QuantumChannel n k) (delta : ℝ) (hdelta0 : 0 ≤ delta) (hdelta1 : delta ≤ 1)
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    regChannel Φ delta hdelta0 hdelta1 ρ =
      ((1 - delta : ℝ) : ℂ) • Φ ρ +
        ((delta / (Fintype.card k : ℝ) : ℝ) : ℂ) • (1 : CStarMatrix k k ℂ) :=
  depolarizingChannel_apply_density k delta hdelta0 hdelta1 (Φ.map_isDensityMatrix hρ)

/-- For $\delta \in (0, 1]$, `regChannel Φ delta` maps every density matrix $\rho$ to a
strictly positive definite output matrix. -/
theorem regChannel_posDef {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] [Nonempty k]
    (Φ : QuantumChannel n k) {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1)
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    (CStarMatrix.ofMatrix.symm (regChannel Φ delta hdelta0.le hdelta1 ρ)).PosDef :=
  depolarizingChannel_posDef k hdelta0 hdelta1 (Φ.map_isDensityMatrix hρ)

/-- At $\delta = 0$, depolarizing regularization reduces to the original channel $\Phi$. -/
@[simp] theorem regChannel_zero {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    [Nonempty k] (Φ : QuantumChannel n k) (hdelta0 : 0 ≤ (0 : ℝ)) (hdelta1 : (0 : ℝ) ≤ 1) :
    regChannel Φ 0 hdelta0 hdelta1 = Φ := by
  ext X
  simp [regChannel_apply, depolarizingChannel_apply]

/-- At $\delta = 1$, depolarizing regularization maps every input density matrix $\rho$ to the
maximally mixed output state $\mathbb{I}_{d_B} / d_B$. -/
theorem regChannel_one_apply_density {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    [Nonempty k] (Φ : QuantumChannel n k) (hdelta0 : 0 ≤ (1 : ℝ)) (hdelta1 : (1 : ℝ) ≤ 1)
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    regChannel Φ 1 hdelta0 hdelta1 ρ =
      (Fintype.card k : ℝ)⁻¹ • (1 : CStarMatrix k k ℂ) := by
  rw [regChannel_apply_density Φ 1 hdelta0 hdelta1 hρ]
  ext i j
  simp [CStarMatrix.add_apply, CStarMatrix.smul_apply, Complex.real_smul, one_div]

/-- The Holevo capacity of the regularized channel $\Phi_\delta = \mathcal{D}_\delta^{(d_B)}
\circ \Phi$ is bounded above by King's depolarizing channel capacity
`depolarizingCapFormula (Fintype.card k) delta`. -/
theorem holevoChi_regChannel_le_depolarizing {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] [Nonempty k] (Φ : QuantumChannel n k) (delta : ℝ)
    (hdelta0 : 0 ≤ delta) (hdelta1 : delta ≤ 1) :
    holevoChi (regChannel Φ delta hdelta0 hdelta1) ≤
      depolarizingCapFormula (Fintype.card k) delta := by
  rw [← holevoChi_depolarizingChannel k delta hdelta0 hdelta1, holevoChi_def]
  rcases isEmpty_or_nonempty n with hn | hne
  · have hemp : { x : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (ρ : Fin m → CStarMatrix n n ℂ),
        (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
        (∀ i, CStarMatrix.IsDensityMatrix (ρ i)) ∧
        x = holevoChiEnsemble (regChannel Φ delta hdelta0 hdelta1) p ρ } = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro m p ρ _ hp1 hρ _
      rcases m with _ | m
      · simp at hp1
      · exact isEmptyElim (CStarMatrix.IsDensityMatrix.nonempty (hρ 0)).some
    rw [hemp, Real.sSup_empty]
    exact holevoChi_nonneg _
  · classical
    obtain ⟨x₀⟩ := hne
    refine csSup_le ?_ ?_
    · exact ⟨_, 1, fun _ ↦ 1, fun _ ↦ (PureStateSphere.basis n x₀).toDensityMatrix,
        fun _ ↦ zero_le_one, by simp,
        fun _ ↦ (PureStateSphere.basis n x₀).isDensityMatrix_toDensityMatrix, rfl⟩
    · rintro _ ⟨m, p, ρ, hp0, hp1, hρ, rfl⟩
      rw [show holevoChiEnsemble (regChannel Φ delta hdelta0 hdelta1) p ρ =
          holevoChiEnsemble (depolarizingChannel k delta hdelta0 hdelta1) p (fun i ↦ Φ (ρ i)) by
        simp only [holevoChiEnsemble_def, regChannel_apply]]
      exact holevoChiEnsemble_le_holevoChi (depolarizingChannel k delta hdelta0 hdelta1)
        hp0 hp1 (fun i ↦ Φ.map_isDensityMatrix (hρ i))

end DepolarizingRegularization

/-! ### 3. Armijo backtracking line search and RGD iteration (`alg: RGD`) -/

section ArmijoAndRGDIteration

/-- Armijo sufficient-decrease condition at `m : HolevoManifold n N` with sufficient-decrease
parameter `c1 : ℝ` and stepsize `s : ℝ` along the negative Riemannian gradient direction
$-\mathrm{grad}\,f_{\Phi}(m)$:
$$f_{\Phi}(\mathrm{R}_m(-s\,\mathrm{grad}\,f_{\Phi}(m))) \le
f_{\Phi}(m) - c_1 s \|\mathrm{grad}\,f_{\Phi}(m)\|_m^2.$$ -/
def SatisfiesArmijo {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (m : HolevoManifold n N) (c1 s : ℝ) : Prop :=
  holevoCost Φ (holevoRetract m ((-s) • holevoCostRGrad Φ m)) ≤
    holevoCost Φ m - c1 * s * holevoNormSq (holevoCostRGrad Φ m)

/-- **Existence of an Armijo stepsize**: at any non-critical point `m` where each pure output
state $\Phi(|\psi_i\rangle\langle\psi_i|)$ is strictly positive definite, for every
$c_1 \in (0, 1)$ there exists a strictly positive stepsize $s > 0$ satisfying the Armijo
sufficient-decrease condition. -/
theorem exists_armijo_stepsize {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (m : HolevoManifold n N)
    (hpos : ∀ i, (CStarMatrix.ofMatrix.symm (Φ (m.2 i).toDensityMatrix)).PosDef)
    (hcrit : ¬ IsCriticalPoint Φ m)
    {c1 : ℝ} (hc1_0 : 0 < c1) (hc1_1 : c1 < 1) :
    ∃ s > 0, SatisfiesArmijo Φ m c1 s := by
  let g : HolevoTangent m := holevoCostRGrad Φ m
  let φ : ℝ → ℝ := fun t ↦ holevoCost Φ (holevoRetract m (t • (-g)))
  have hφ0 : φ 0 = holevoCost Φ m := by
    simp [φ]
  have hφ_neg (t : ℝ) : φ t = holevoCost Φ (holevoRetract m ((-t) • g)) := by
    simp [φ, smul_neg, neg_smul]
  have hinner : holevoInner (-g) g = -holevoNormSq g := by
    rw [holevoInner_comm, holevoInner_neg_right, ← holevoNormSq_def]
  have hderiv : HasDerivAt φ (-holevoNormSq g) 0 := by
    have hd := hasDerivAt_holevoCost_retract Φ m hpos (-g)
    change HasDerivAt φ (holevoInner (-g) g) 0 at hd
    rwa [hinner] at hd
  have hη : 0 < holevoNormSq g :=
    holevoNormSq_holevoCostRGrad_pos_of_not_isCriticalPoint Φ m hcrit
  have hlt : -holevoNormSq g < -c1 * holevoNormSq g := by
    nlinarith
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ t - φ 0)) (𝓝[≠] 0) (𝓝 (-holevoNormSq g)) := by
    simpa [smul_eq_mul] using (hasDerivAt_iff_tendsto_slope_zero).mp hderiv
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, t⁻¹ * (φ t - φ 0) < -c1 * holevoNormSq g :=
    hslope.eventually (Iio_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  have hc1_pos1 : 0 < c1 + 1 := by linarith
  let s : ℝ := (c1 / (c1 + 1)) * δ
  have hs0 : 0 < s := mul_pos (div_pos hc1_0 hc1_pos1) hδ
  have hs_lt : s < δ :=
    mul_lt_of_lt_one_left hδ ((div_lt_one hc1_pos1).mpr (by linarith))
  refine ⟨s, hs0, ?_⟩
  have hs_ne : s ≠ 0 := hs0.ne'
  have hs_mem : s ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0]
    exact hs_lt
  have h_ineq : s⁻¹ * (φ s - φ 0) < -c1 * holevoNormSq g :=
    hball hs_mem hs_ne
  have hmul : φ s - φ 0 ≤ s * (-c1 * holevoNormSq g) := by
    calc φ s - φ 0
        = s * (s⁻¹ * (φ s - φ 0)) := by
          rw [mul_inv_cancel_left₀ hs_ne]
      _ ≤ s * (-c1 * holevoNormSq g) :=
          mul_le_mul_of_nonneg_left h_ineq.le hs0.le
  rw [hφ_neg s, hφ0] at hmul
  unfold SatisfiesArmijo
  dsimp only [g] at hmul
  linarith

/-- For any regularization parameter $\delta \in (0, 1]$, every point `m : HolevoManifold n N`
automatically satisfies strict positive definiteness for `regChannel Φ delta`, so every
non-critical point of `regChannel Φ delta` admits a strictly positive Armijo stepsize. -/
theorem exists_armijo_stepsize_regChannel {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    [Nonempty k] {N : ℕ} (Φ : QuantumChannel n k) {delta : ℝ} (hdelta0 : 0 < delta)
    (hdelta1 : delta ≤ 1) (m : HolevoManifold n N)
    (hcrit : ¬ IsCriticalPoint (regChannel Φ delta hdelta0.le hdelta1) m)
    {c1 : ℝ} (hc1_0 : 0 < c1) (hc1_1 : c1 < 1) :
    ∃ s > 0, SatisfiesArmijo (regChannel Φ delta hdelta0.le hdelta1) m c1 s :=
  exists_armijo_stepsize (regChannel Φ delta hdelta0.le hdelta1) m
    (fun i ↦ regChannel_posDef Φ hdelta0 hdelta1 (m.2 i).isDensityMatrix_toDensityMatrix)
    hcrit hc1_0 hc1_1

/-- For any regularization parameter $\delta \in (0, 1]$, `hasDerivAt_holevoCost_retract` holds
unconditionally at every point `m : HolevoManifold n N` of `regChannel Φ delta` without an extra
positive-definiteness assumption (`arxiv_v1.tex`, line 262). -/
theorem hasDerivAt_holevoCost_retract_regChannel {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] [Nonempty k] {N : ℕ} (Φ : QuantumChannel n k) {delta : ℝ}
    (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1) (m : HolevoManifold n N)
    (ξ : HolevoTangent m) :
    HasDerivAt
      (fun t : ℝ ↦ holevoCost (regChannel Φ delta hdelta0.le hdelta1) (holevoRetract m (t • ξ)))
      (holevoInner ξ (holevoCostRGrad (regChannel Φ delta hdelta0.le hdelta1) m)) 0 :=
  hasDerivAt_holevoCost_retract (regChannel Φ delta hdelta0.le hdelta1) m
    (fun i ↦ regChannel_posDef Φ hdelta0 hdelta1 (m.2 i).isDensityMatrix_toDensityMatrix) ξ

/-- For regularization parameters $\delta_1, \delta_2 \in (0, 1]$, the tensor-product sphere
gradient decomposition of Proposition 3 (`prop:2copy_qq_de`) holds unconditionally for
`regChannel Φ₁ delta₁` and `regChannel Φ₂ delta₂` without extra positive-definiteness
hypotheses. -/
theorem holevoCostRGrad_kronecker_snd_apply_regChannel {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [DecidableEq k₁] [Nonempty k₁]
    [Fintype n₂] [Fintype k₂] [DecidableEq k₂] [Nonempty k₂] {N₁ N₂ : ℕ}
    (Φ₁ : QuantumChannel n₁ k₁) (Φ₂ : QuantumChannel n₂ k₂)
    {delta₁ delta₂ : ℝ} (hd₁0 : 0 < delta₁) (hd₁1 : delta₁ ≤ 1)
    (hd₂0 : 0 < delta₂) (hd₂1 : delta₂ ≤ 1)
    (m₁ : HolevoManifold n₁ N₁) (m₂ : HolevoManifold n₂ N₂)
    (i : Fin N₁) (j : Fin N₂) :
    ((holevoCostRGrad
        ((regChannel Φ₁ delta₁ hd₁0.le hd₁1).kronecker (regChannel Φ₂ delta₂ hd₂0.le hd₂1))
        (kronHolevoManifold m₁ m₂)).2 (finProdFinEquiv (i, j))).1 =
      m₂.1.1 j • kronVec ((holevoCostRGrad (regChannel Φ₁ delta₁ hd₁0.le hd₁1) m₁).2 i).1
          (m₂.2 j).1 +
        m₁.1.1 i • kronVec (m₁.2 i).1
          ((holevoCostRGrad (regChannel Φ₂ delta₂ hd₂0.le hd₂1) m₂).2 j).1 :=
  holevoCostRGrad_kronecker_snd_apply
    (regChannel Φ₁ delta₁ hd₁0.le hd₁1) (regChannel Φ₂ delta₂ hd₂0.le hd₂1) m₁ m₂
    (fun r ↦ regChannel_posDef Φ₁ hd₁0 hd₁1 (m₁.2 r).isDensityMatrix_toDensityMatrix)
    (fun s ↦ regChannel_posDef Φ₂ hd₂0 hd₂1 (m₂.2 s).isDensityMatrix_toDensityMatrix) i j

/-- One step of Riemannian gradient descent (Algorithm `alg: RGD`, line 256) with stepsize `s`:
$m^{(t+1)} = \mathrm{R}_{m^{(t)}}(-s\,\mathrm{grad}\,f_{\Phi}(m^{(t)}))$. -/
def rgdStep {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (m : HolevoManifold n N) (s : ℝ) : HolevoManifold n N :=
  holevoRetract m ((-s) • holevoCostRGrad Φ m)

/-- Definitional unfolding of `rgdStep`. -/
theorem rgdStep_def {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (m : HolevoManifold n N) (s : ℝ) :
    rgdStep Φ m s = holevoRetract m ((-s) • holevoCostRGrad Φ m) := by rfl

/-- At a critical point `m`, a Riemannian gradient descent step with any stepsize `s` leaves `m`
unchanged. -/
theorem rgdStep_eq_self_of_isCriticalPoint {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) {m : HolevoManifold n N}
    (hcrit : IsCriticalPoint Φ m) (s : ℝ) :
    rgdStep Φ m s = m := by
  simp [rgdStep_def, (isCriticalPoint_iff Φ m).mp hcrit]

/-- Riemannian gradient descent iterate sequence $m^{(t)}$ starting from $m^{(0)} = m_0$ with
stepsize schedule `steps : ℕ → ℝ` (Algorithm `alg: RGD`):
$m^{(t+1)} = \mathrm{R}_{m^{(t)}}(-s^{(t)}\,\mathrm{grad}\,f_{\Phi}(m^{(t)}))$. -/
def rgdIter {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (steps : ℕ → ℝ) (m₀ : HolevoManifold n N) :
    ℕ → HolevoManifold n N
  | 0 => m₀
  | t + 1 => rgdStep Φ (rgdIter Φ steps m₀ t) (steps t)

/-- Base case of `rgdIter` at `t = 0`. -/
@[simp, grind =] theorem rgdIter_zero {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (steps : ℕ → ℝ) (m₀ : HolevoManifold n N) :
    rgdIter Φ steps m₀ 0 = m₀ := by rfl

/-- Recursive step of `rgdIter` at `t + 1`. -/
@[simp, grind =] theorem rgdIter_succ {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (steps : ℕ → ℝ) (m₀ : HolevoManifold n N) (t : ℕ) :
    rgdIter Φ steps m₀ (t + 1) = rgdStep Φ (rgdIter Φ steps m₀ t) (steps t) := by rfl

/-- A single RGD step with an Armijo stepsize `s ≥ 0` and parameter `c1 ≥ 0` does not increase
the Holevo cost $f_{\Phi}$. -/
theorem holevoCost_rgdStep_le {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) {m : HolevoManifold n N} {c1 s : ℝ}
    (harm : SatisfiesArmijo Φ m c1 s) (hc1 : 0 ≤ c1) (hs : 0 ≤ s) :
    holevoCost Φ (rgdStep Φ m s) ≤ holevoCost Φ m := by
  have hnonneg : 0 ≤ c1 * s * holevoNormSq (holevoCostRGrad Φ m) :=
    mul_nonneg (mul_nonneg hc1 hs) (holevoNormSq_nonneg _)
  have hstep :
      holevoCost Φ (rgdStep Φ m s) ≤
        holevoCost Φ m - c1 * s * holevoNormSq (holevoCostRGrad Φ m) := harm
  linarith

/-- Under nonnegative Armijo stepsizes, the Holevo cost sequence
$t \mapsto f_{\Phi}(m^{(t)})$ along RGD iterates is monotonically non-increasing. -/
theorem holevoCost_rgdIter_antitone {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) {steps : ℕ → ℝ} {m₀ : HolevoManifold n N} {c1 : ℝ}
    (hc1 : 0 ≤ c1) (hsteps : ∀ t, 0 ≤ steps t)
    (harm : ∀ t, SatisfiesArmijo Φ (rgdIter Φ steps m₀ t) c1 (steps t)) :
    Antitone (fun t : ℕ ↦ holevoCost Φ (rgdIter Φ steps m₀ t)) := by
  refine antitone_nat_of_succ_le (α := ℝ) fun t ↦ ?_
  rw [rgdIter_succ]
  exact holevoCost_rgdStep_le Φ (harm t) hc1 (hsteps t)

/-- Under nonnegative Armijo stepsizes, the achieved Holevo information
$t \mapsto -f_{\Phi}(m^{(t)})$ along RGD iterates is monotonically non-decreasing. -/
theorem neg_holevoCost_rgdIter_monotone {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) {steps : ℕ → ℝ} {m₀ : HolevoManifold n N} {c1 : ℝ}
    (hc1 : 0 ≤ c1) (hsteps : ∀ t, 0 ≤ steps t)
    (harm : ∀ t, SatisfiesArmijo Φ (rgdIter Φ steps m₀ t) c1 (steps t)) :
    Monotone (fun t : ℕ ↦ -holevoCost Φ (rgdIter Φ steps m₀ t)) :=
  (holevoCost_rgdIter_antitone Φ hc1 hsteps harm).neg

/-- Every RGD iterate $m^{(t)}$ produces a nonnegative Holevo information value
$0 \le -f_{\Phi}(m^{(t)})$. -/
theorem neg_holevoCost_rgdIter_nonneg {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (steps : ℕ → ℝ) (m₀ : HolevoManifold n N) (t : ℕ) :
    0 ≤ -holevoCost Φ (rgdIter Φ steps m₀ t) :=
  neg_holevoCost_nonneg Φ (rgdIter Φ steps m₀ t)

/-- Every RGD iterate $m^{(t)}$ provides a valid lower bound $-f_{\Phi}(m^{(t)}) \le \chi(\Phi)$
on the Holevo capacity of $\Phi$ (Section III, line 246). -/
theorem neg_holevoCost_rgdIter_le_holevoChi {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (steps : ℕ → ℝ) (m₀ : HolevoManifold n N) (t : ℕ) :
    -holevoCost Φ (rgdIter Φ steps m₀ t) ≤ holevoChi Φ :=
  neg_holevoCost_le_holevoChi Φ (rgdIter Φ steps m₀ t)

/-- Every RGD iterate $m^{(t)}$ provides a valid lower bound $-f_{\Phi}(m^{(t)}) \le C(\Phi)$
on the regularized classical capacity of $\Phi$. -/
theorem neg_holevoCost_rgdIter_le_classicalCapacity {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] [Nonempty n] {N : ℕ} (Φ : QuantumChannel n k)
    (steps : ℕ → ℝ) (m₀ : HolevoManifold n N) (t : ℕ) :
    -holevoCost Φ (rgdIter Φ steps m₀ t) ≤ classicalCapacity Φ :=
  (neg_holevoCost_rgdIter_le_holevoChi Φ steps m₀ t).trans (holevoChi_le_classicalCapacity Φ)

end ArmijoAndRGDIteration

/-! ### 4. $\mathcal{O}(1/\epsilon^2)$ iteration complexity bound (Boumal et al., line 246) -/

section IterationComplexity

/-- Armijo stepsizes bounded below by $s_{\min}$ yield the uniform retraction-descent inequality
with parameter $\alpha = c_1 s_{\min}$. -/
theorem retraction_descent_of_armijo {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (steps : ℕ → ℝ) (m₀ : HolevoManifold n N)
    {T : ℕ} {c1 s_min : ℝ} (hc1 : 0 ≤ c1)
    (hs_min : ∀ t < T, s_min ≤ steps t)
    (harm : ∀ t < T, SatisfiesArmijo Φ (rgdIter Φ steps m₀ t) c1 (steps t)) :
    ∀ t < T,
      holevoCost Φ (rgdIter Φ steps m₀ (t + 1)) ≤
        holevoCost Φ (rgdIter Φ steps m₀ t) -
          (c1 * s_min) * holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) := by
  intro t ht
  have h1 :
      holevoCost Φ (rgdIter Φ steps m₀ (t + 1)) ≤
        holevoCost Φ (rgdIter Φ steps m₀ t) -
          c1 * steps t * holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) :=
    harm t ht
  have h2 :
      (c1 * s_min) * holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) ≤
        c1 * steps t * holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) := by
    rw [mul_assoc c1 s_min, mul_assoc c1 (steps t)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hs_min t ht)
        (holevoNormSq_nonneg (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)))) hc1
  linarith

/-- **Telescoping gradient-norm bound**: under the retraction-descent inequality with parameter
$\alpha \in \mathbb{R}$, the cumulative squared Riemannian gradient norm over $T$ iterations
satisfies
$$\alpha \sum_{t=0}^{T-1} \|\mathrm{grad}\,f_{\Phi}(m^{(t)})\|_m^2 \le
f_{\Phi}(m^{(0)}) + \chi(\Phi).$$ -/
theorem rgd_sum_holevoNormSq_le {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (steps : ℕ → ℝ) (m₀ : HolevoManifold n N)
    {T : ℕ} {alpha : ℝ}
    (hdesc : ∀ t < T,
      holevoCost Φ (rgdIter Φ steps m₀ (t + 1)) ≤
        holevoCost Φ (rgdIter Φ steps m₀ t) -
          alpha * holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t))) :
    alpha * ∑ t ∈ Finset.range T, holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) ≤
      holevoCost Φ m₀ + holevoChi Φ := by
  have hterm :
      ∀ t ∈ Finset.range T,
        alpha * holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) ≤
          holevoCost Φ (rgdIter Φ steps m₀ t) -
            holevoCost Φ (rgdIter Φ steps m₀ (t + 1)) := by
    intro t ht
    have hlt := hdesc t (Finset.mem_range.mp ht)
    linarith
  have hsum :
      alpha * ∑ t ∈ Finset.range T, holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) ≤
        ∑ t ∈ Finset.range T,
          (holevoCost Φ (rgdIter Φ steps m₀ t) -
            holevoCost Φ (rgdIter Φ steps m₀ (t + 1))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have htele :
      ∑ t ∈ Finset.range T,
        (holevoCost Φ (rgdIter Φ steps m₀ t) -
          holevoCost Φ (rgdIter Φ steps m₀ (t + 1))) =
        holevoCost Φ m₀ - holevoCost Φ (rgdIter Φ steps m₀ T) := by
    simpa [rgdIter_zero] using
      (Finset.sum_range_sub' (fun t : ℕ ↦ holevoCost Φ (rgdIter Φ steps m₀ t)) T)
  have hchi : -holevoCost Φ (rgdIter Φ steps m₀ T) ≤ holevoChi Φ :=
    neg_holevoCost_rgdIter_le_holevoChi Φ steps m₀ T
  linarith

/-- Non-strict iteration count bound $T \le (f_{\Phi}(m^{(0)}) + \chi(\Phi)) /
(\alpha \epsilon^2)$ valid for every $T \in \mathbb{N}$ (including $T = 0$). -/
theorem rgd_iteration_complexity_bound_le {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (steps : ℕ → ℝ) (m₀ : HolevoManifold n N)
    {T : ℕ} {alpha eps : ℝ} (halpha : 0 < alpha) (heps0 : 0 < eps)
    (hdesc : ∀ t < T,
      holevoCost Φ (rgdIter Φ steps m₀ (t + 1)) ≤
        holevoCost Φ (rgdIter Φ steps m₀ t) -
          alpha * holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)))
    (heps : ∀ t ∈ Finset.range T,
      eps ^ 2 < holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t))) :
    (T : ℝ) ≤ (holevoCost Φ m₀ + holevoChi Φ) / (alpha * eps ^ 2) := by
  have hdenom : 0 < alpha * eps ^ 2 := mul_pos halpha (sq_pos_of_pos heps0)
  have hsum_ge :
      (T : ℝ) * eps ^ 2 ≤
        ∑ t ∈ Finset.range T, holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) := by
    have hconst : ∑ _ ∈ (Finset.range T : Finset ℕ), eps ^ 2 = (T : ℝ) * eps ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [← hconst]
    exact Finset.sum_le_sum fun t ht ↦ (heps t ht).le
  have hmul :
      (T : ℝ) * (alpha * eps ^ 2) ≤
        alpha *
          ∑ t ∈ Finset.range T, holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) := by
    calc (T : ℝ) * (alpha * eps ^ 2)
        = alpha * ((T : ℝ) * eps ^ 2) := by ring
      _ ≤ alpha * ∑ t ∈ Finset.range T,
            holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) :=
          mul_le_mul_of_nonneg_left hsum_ge halpha.le
  have htot := rgd_sum_holevoNormSq_le Φ steps m₀ hdesc
  rw [le_div_iff₀ hdenom]
  linarith

/-- **Strict $\mathcal{O}(1/\epsilon^2)$ iteration complexity bound (Boumal et al., line 246)**:
if $T > 0$ iterations satisfy the retraction-descent inequality with $\alpha > 0$ and every
iterate $t < T$ has $\|\mathrm{grad}\,f_{\Phi}(m^{(t)})\|_m^2 > \epsilon^2$ ($\epsilon > 0$),
then
$$T < \frac{f_{\Phi}(m^{(0)}) + \chi(\Phi)}{\alpha \epsilon^2}.$$ -/
theorem rgd_iteration_complexity_bound {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (steps : ℕ → ℝ) (m₀ : HolevoManifold n N)
    {T : ℕ} (hT : 0 < T) {alpha eps : ℝ} (halpha : 0 < alpha) (heps0 : 0 < eps)
    (hdesc : ∀ t < T,
      holevoCost Φ (rgdIter Φ steps m₀ (t + 1)) ≤
        holevoCost Φ (rgdIter Φ steps m₀ t) -
          alpha * holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)))
    (heps : ∀ t ∈ Finset.range T,
      eps ^ 2 < holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t))) :
    (T : ℝ) < (holevoCost Φ m₀ + holevoChi Φ) / (alpha * eps ^ 2) := by
  have hdenom : 0 < alpha * eps ^ 2 := mul_pos halpha (sq_pos_of_pos heps0)
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr hT.ne'
  have hsum_gt :
      (T : ℝ) * eps ^ 2 <
        ∑ t ∈ Finset.range T, holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) := by
    have hconst : ∑ _ ∈ (Finset.range T : Finset ℕ), eps ^ 2 = (T : ℝ) * eps ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [← hconst]
    exact Finset.sum_lt_sum_of_nonempty hne heps
  have hmul :
      (T : ℝ) * (alpha * eps ^ 2) <
        alpha *
          ∑ t ∈ Finset.range T, holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) := by
    calc (T : ℝ) * (alpha * eps ^ 2)
        = alpha * ((T : ℝ) * eps ^ 2) := by ring
      _ < alpha * ∑ t ∈ Finset.range T,
            holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) :=
          mul_lt_mul_of_pos_left hsum_gt halpha
  have htot := rgd_sum_holevoNormSq_le Φ steps m₀ hdesc
  rw [lt_div_iff₀ hdenom]
  linarith

/-- **$\epsilon$-stationarity within $\mathcal{O}(1/\epsilon^2)$ iterations**: within
$T = \lfloor (f_{\Phi}(m^{(0)}) + \chi(\Phi)) / (\alpha \epsilon^2) \rfloor + 1$ steps of
Riemannian gradient descent with sufficient retraction decrease parameter $\alpha > 0$, some
iterate $m^{(t)}$ ($t < T$) satisfies $\|\mathrm{grad}\,f_{\Phi}(m^{(t)})\|_m^2 \le \epsilon^2$.
-/
theorem rgd_exists_eps_stationary_within_steps {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {N : ℕ} (Φ : QuantumChannel n k) (steps : ℕ → ℝ) (m₀ : HolevoManifold n N)
    {alpha eps : ℝ} (halpha : 0 < alpha) (heps0 : 0 < eps)
    (hdesc : ∀ t < Nat.floor ((holevoCost Φ m₀ + holevoChi Φ) / (alpha * eps ^ 2)) + 1,
      holevoCost Φ (rgdIter Φ steps m₀ (t + 1)) ≤
        holevoCost Φ (rgdIter Φ steps m₀ t) -
          alpha * holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t))) :
    ∃ t < Nat.floor ((holevoCost Φ m₀ + holevoChi Φ) / (alpha * eps ^ 2)) + 1,
      holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) ≤ eps ^ 2 := by
  set T : ℕ := Nat.floor ((holevoCost Φ m₀ + holevoChi Φ) / (alpha * eps ^ 2)) + 1
  by_contra h
  push Not at h
  have hbound := rgd_iteration_complexity_bound Φ steps m₀ (Nat.succ_pos _) halpha heps0 hdesc
    (fun t ht ↦ h t (Finset.mem_range.mp ht))
  have hlt : (holevoCost Φ m₀ + holevoChi Φ) / (alpha * eps ^ 2) < (T : ℝ) := by
    dsimp only [T]
    push_cast
    exact Nat.lt_floor_add_one _
  linarith

/-- Under a pullback $L$-smoothness quadratic upper bound along the retraction ray
$t \mapsto \mathrm{R}_m(-t\,\mathrm{grad}\,f_{\Phi}(m))$ for $t \in [0, s_0]$, every stepsize
$s \in [0, \min(s_0, 2(1 - c_1) / L)]$ satisfies the Armijo sufficient-decrease condition with
parameter $c_1 \le 1$ (Boumal et al., `arxiv_v1.tex`, line 246). -/
theorem satisfiesArmijo_of_pullbackSmooth {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (m : HolevoManifold n N)
    {L s₀ c₁ s : ℝ} (hL : 0 < L) (_hc₁ : c₁ ≤ 1)
    (hs0 : 0 ≤ s) (hs_le : s ≤ s₀) (hs_step : s ≤ 2 * (1 - c₁) / L)
    (hsmooth : ∀ t : ℝ, 0 ≤ t → t ≤ s₀ →
      holevoCost Φ (holevoRetract m ((-t) • holevoCostRGrad Φ m)) ≤
        holevoCost Φ m - t * holevoNormSq (holevoCostRGrad Φ m) +
          (L / 2) * t ^ 2 * holevoNormSq (holevoCostRGrad Φ m)) :
    SatisfiesArmijo Φ m c₁ s := by
  have h1 := hsmooth s hs0 hs_le
  have hLs : L * s ≤ 2 * (1 - c₁) := by
    rwa [mul_comm, ← le_div_iff₀ hL]
  have hcoeff : -s + (L / 2) * s ^ 2 ≤ -(c₁ * s) := by
    have hs2 : (L / 2) * s ^ 2 ≤ (1 - c₁) * s := by
      calc (L / 2) * s ^ 2 = ((L * s) / 2) * s := by ring
        _ ≤ ((2 * (1 - c₁)) / 2) * s :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hLs (by norm_num)) hs0
        _ = (1 - c₁) * s := by ring
    linarith
  have hgnorm : 0 ≤ holevoNormSq (holevoCostRGrad Φ m) := holevoNormSq_nonneg _
  have hmul : (-s + (L / 2) * s ^ 2) * holevoNormSq (holevoCostRGrad Φ m) ≤
      -(c₁ * s) * holevoNormSq (holevoCostRGrad Φ m) :=
    mul_le_mul_of_nonneg_right hcoeff hgnorm
  unfold SatisfiesArmijo
  linarith

/-- **Armijo backtracking stepsize lower bound (Boumal et al., line 246)**: under a pullback
$L$-smoothness quadratic upper bound on $[0, s_0]$ ($s_0 > 0, L > 0$), backtracking from $s_0$ with
contraction $\beta \in (0, 1)$ and Armijo parameter $c_1 \in (0, 1)$ produces a stepsize
$s = s_0 \beta^k$ satisfying `SatisfiesArmijo Φ m c₁ s` and the uniform lower bound
$\min(s_0, 2\beta(1 - c_1) / L) \le s$. -/
theorem exists_armijoBacktrack_stepsize_ge {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (m : HolevoManifold n N)
    {L s₀ beta c₁ : ℝ} (hL : 0 < L) (hs₀ : 0 < s₀) (hbeta0 : 0 < beta) (hbeta1 : beta < 1)
    (_hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1)
    (hsmooth : ∀ t : ℝ, 0 ≤ t → t ≤ s₀ →
      holevoCost Φ (holevoRetract m ((-t) • holevoCostRGrad Φ m)) ≤
        holevoCost Φ m - t * holevoNormSq (holevoCostRGrad Φ m) +
          (L / 2) * t ^ 2 * holevoNormSq (holevoCostRGrad Φ m)) :
    ∃ k : ℕ,
      min s₀ (beta * (2 * (1 - c₁) / L)) ≤ s₀ * beta ^ k ∧
      s₀ * beta ^ k ≤ s₀ ∧
      SatisfiesArmijo Φ m c₁ (s₀ * beta ^ k) := by
  set a : ℝ := 2 * (1 - c₁) / L
  have ha_pos : 0 < a := div_pos (by linarith) hL
  by_cases hcase : s₀ ≤ a
  · refine ⟨0, ?_, ?_, ?_⟩
    · simp
    · simp
    · simpa using satisfiesArmijo_of_pullbackSmooth Φ m hL hc₁1.le hs₀.le le_rfl hcase hsmooth
  · push Not at hcase
    classical
    have hex : ∃ k : ℕ, s₀ * beta ^ k ≤ a := by
      have hdiv : 0 < a / s₀ := div_pos ha_pos hs₀
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hdiv hbeta1
      refine ⟨k, ?_⟩
      calc s₀ * beta ^ k ≤ s₀ * (a / s₀) := mul_le_mul_of_nonneg_left hk.le hs₀.le
        _ = a := mul_div_cancel₀ a hs₀.ne'
    let k : ℕ := Nat.find hex
    have hk_le : s₀ * beta ^ k ≤ a := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra hk0
      have h0 : k = 0 := Nat.eq_zero_of_not_pos hk0
      rw [h0, pow_zero, mul_one] at hk_le
      linarith
    have hk_prev : a < s₀ * beta ^ (k - 1) := by
      have hlt : k - 1 < k := Nat.sub_lt hk_pos Nat.one_pos
      exact lt_of_not_ge (Nat.find_min hex hlt)
    have hpow : beta ^ k = beta * beta ^ (k - 1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk_pos]
    have hlow : beta * a ≤ s₀ * beta ^ k := by
      calc beta * a ≤ beta * (s₀ * beta ^ (k - 1)) := mul_le_mul_of_nonneg_left hk_prev.le hbeta0.le
        _ = s₀ * (beta * beta ^ (k - 1)) := by ring
        _ = s₀ * beta ^ k := by rw [← hpow]
    have hs_nonneg : 0 ≤ s₀ * beta ^ k := mul_nonneg hs₀.le (pow_nonneg hbeta0.le k)
    have hs_le_s0 : s₀ * beta ^ k ≤ s₀ := by
      calc s₀ * beta ^ k ≤ s₀ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hbeta0.le hbeta1.le) hs₀.le
        _ = s₀ := mul_one s₀
    refine ⟨k, le_trans (min_le_right _ _) hlow, hs_le_s0, ?_⟩
    exact satisfiesArmijo_of_pullbackSmooth Φ m hL hc₁1.le hs_nonneg hs_le_s0 hk_le hsmooth

/-- **$\epsilon$-stationarity from uniformly lower-bounded Armijo stepsizes**: whenever Armijo
stepsizes with $c_1 > 0$ stay uniformly bounded below by $s_{\min} > 0$, some iterate
$t < \lfloor (f_{\Phi}(m^{(0)}) + \chi(\Phi)) / (c_1 s_{\min} \epsilon^2) \rfloor + 1$ satisfies
$\|\mathrm{grad}\,f_{\Phi}(m^{(t)})\|_m^2 \le \epsilon^2$. -/
theorem rgd_exists_eps_stationary_of_armijo_lb {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {N : ℕ} (Φ : QuantumChannel n k) (steps : ℕ → ℝ) (m₀ : HolevoManifold n N)
    {c₁ s_min eps : ℝ} (hc₁ : 0 < c₁) (hs_min : 0 < s_min) (heps0 : 0 < eps)
    (hs_lb : ∀ t < Nat.floor ((holevoCost Φ m₀ + holevoChi Φ) / (c₁ * s_min * eps ^ 2)) + 1,
      s_min ≤ steps t)
    (harm : ∀ t < Nat.floor ((holevoCost Φ m₀ + holevoChi Φ) / (c₁ * s_min * eps ^ 2)) + 1,
      SatisfiesArmijo Φ (rgdIter Φ steps m₀ t) c₁ (steps t)) :
    ∃ t < Nat.floor ((holevoCost Φ m₀ + holevoChi Φ) / (c₁ * s_min * eps ^ 2)) + 1,
      holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) ≤ eps ^ 2 :=
  rgd_exists_eps_stationary_within_steps Φ steps m₀ (mul_pos hc₁ hs_min) heps0
    (retraction_descent_of_armijo Φ steps m₀ hc₁.le hs_lb harm)

end IterationComplexity

/-! ### 5. Non-vacuity witnesses -/

section NonVacuityWitnesses

private lemma cfc_log_diagonal_ofReal_witness {n : Type*} [Fintype n] [DecidableEq n]
    (μ : n → ℝ) :
    cfc Real.log (Matrix.diagonal (fun i ↦ (μ i : ℂ))) =
      Matrix.diagonal (fun i ↦ (Real.log (μ i) : ℂ)) := by
  let D : Matrix n n ℂ := Matrix.diagonal (fun i ↦ (μ i : ℂ))
  have hD : D.IsHermitian := by
    ext i j; by_cases hij : i = j <;> simp [D, hij, Ne.symm]
  have heig (j : n) :
      D.toEuclideanLin (EuclideanSpace.single j 1) = (μ j : ℂ) • EuclideanSpace.single j 1 := by
    ext i; by_cases hij : i = j <;> simp [D, toLpLin_apply, Matrix.mulVec_single, hij]
  ext i j
  have h1 := congrArg (fun v : EuclideanSpace ℂ n ↦ v i)
    (hD.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.log (heig j))
  by_cases hij : i = j
  · subst hij; simpa [toLpLin_apply, Matrix.mulVec_single] using h1
  · simpa [toLpLin_apply, Matrix.mulVec_single, hij] using h1

private lemma relEntropy2Real_diagonal_ofReal_witness {n : Type*} [Fintype n] [DecidableEq n]
    (a b : n → ℝ) :
    relEntropy2Real
        (CStarMatrix.ofMatrix (Matrix.diagonal (fun i ↦ (a i : ℂ))))
        (CStarMatrix.ofMatrix (Matrix.diagonal (fun i ↦ (b i : ℂ)))) =
      (∑ i : n, a i * (Real.log (a i) - Real.log (b i))) / Real.log 2 := by
  rw [relEntropy2Real_def]
  change RCLike.re
      ((Matrix.diagonal (fun i ↦ (a i : ℂ)) *
        (cfc Real.log (Matrix.diagonal (fun i ↦ (a i : ℂ))) -
          cfc Real.log (Matrix.diagonal (fun i ↦ (b i : ℂ))))).trace) / Real.log 2 = _
  rw [cfc_log_diagonal_ofReal_witness, cfc_log_diagonal_ofReal_witness]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul :
      (a i : ℂ) * ((Real.log (a i) : ℂ) - (Real.log (b i) : ℂ)) =
        ((a i * (Real.log (a i) - Real.log (b i)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hmul]
  exact Complex.ofReal_re _

private lemma regIdHalf_basis0_eq :
    regChannel (QuantumChannel.id (Fin 2)) (1 / 2) (by norm_num) (by norm_num)
        (PureStateSphere.basis (Fin 2) 0).toDensityMatrix =
      CStarMatrix.ofMatrix (Matrix.diagonal fun i : Fin 2 ↦ ((![3 / 4, 1 / 4] i : ℝ) : ℂ)) := by
  rw [regChannel_apply_density _ _ _ _
    (PureStateSphere.basis (Fin 2) 0).isDensityMatrix_toDensityMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [QuantumChannel.id_apply, PureStateSphere.toDensityMatrix_def,
      CStarMatrix.pureState_apply] <;> norm_num

private lemma regIdHalf_basis1_eq :
    regChannel (QuantumChannel.id (Fin 2)) (1 / 2) (by norm_num) (by norm_num)
        (PureStateSphere.basis (Fin 2) 1).toDensityMatrix =
      CStarMatrix.ofMatrix (Matrix.diagonal fun i : Fin 2 ↦ ((![1 / 4, 3 / 4] i : ℝ) : ℂ)) := by
  rw [regChannel_apply_density _ _ _ _
    (PureStateSphere.basis (Fin 2) 1).isDensityMatrix_toDensityMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [QuantumChannel.id_apply, PureStateSphere.toDensityMatrix_def,
      CStarMatrix.pureState_apply] <;> norm_num

/-- **Non-vacuity witness for `exists_armijo_stepsize_regChannel`**: on the regularized qubit
identity channel `regChannel (QuantumChannel.id (Fin 2)) (1 / 2)` at the non-critical ensemble
$p = (1/4, 3/4)$ on computational basis states $|0\rangle, |1\rangle$, there exists a strictly
positive Armijo stepsize `s > 0` satisfying `SatisfiesArmijo`. -/
theorem nonvacuous_armijo_regChannel :
    let Φ := regChannel (QuantumChannel.id (Fin 2)) (1 / 2) (by norm_num) (by norm_num)
    let p : OpenSimplex 2 := ⟨![1 / 4, 3 / 4], fun i ↦ by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_two]; norm_num⟩
    let m : HolevoManifold (Fin 2) 2 := ⟨p, fun i ↦ PureStateSphere.basis (Fin 2) i⟩
    ¬ IsCriticalPoint Φ m ∧ ∃ s > 0, SatisfiesArmijo Φ m (1 / 2) s := by
  intro Φ p m
  have havg :
      (∑ i : Fin 2, m.1.1 i • Φ (m.2 i).toDensityMatrix) =
        CStarMatrix.ofMatrix
          (Matrix.diagonal fun i : Fin 2 ↦ ((![3 / 8, 5 / 8] i : ℝ) : ℂ)) := by
    rw [Fin.sum_univ_two]
    change (1 / 4 : ℝ) • Φ (PureStateSphere.basis (Fin 2) 0).toDensityMatrix +
        (3 / 4 : ℝ) • Φ (PureStateSphere.basis (Fin 2) 1).toDensityMatrix = _
    rw [regIdHalf_basis0_eq, regIdHalf_basis1_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hd0 :
      relEntropy2Real (Φ (m.2 0).toDensityMatrix) (∑ i, m.1.1 i • Φ (m.2 i).toDensityMatrix) =
        ((3 / 4 : ℝ) * (Real.log (3 / 4) - Real.log (3 / 8)) +
          (1 / 4 : ℝ) * (Real.log (1 / 4) - Real.log (5 / 8))) / Real.log 2 := by
    change relEntropy2Real (Φ (PureStateSphere.basis (Fin 2) 0).toDensityMatrix)
      (∑ i, m.1.1 i • Φ (m.2 i).toDensityMatrix) = _
    rw [regIdHalf_basis0_eq, havg, relEntropy2Real_diagonal_ofReal_witness, Fin.sum_univ_two]
    rfl
  have hd1 :
      relEntropy2Real (Φ (m.2 1).toDensityMatrix) (∑ i, m.1.1 i • Φ (m.2 i).toDensityMatrix) =
        ((1 / 4 : ℝ) * (Real.log (1 / 4) - Real.log (3 / 8)) +
          (3 / 4 : ℝ) * (Real.log (3 / 4) - Real.log (5 / 8))) / Real.log 2 := by
    change relEntropy2Real (Φ (PureStateSphere.basis (Fin 2) 1).toDensityMatrix)
      (∑ i, m.1.1 i • Φ (m.2 i).toDensityMatrix) = _
    rw [regIdHalf_basis1_eq, havg, relEntropy2Real_diagonal_ofReal_witness, Fin.sum_univ_two]
    rfl
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiff_ne :
      relEntropy2Real (Φ (m.2 1).toDensityMatrix) (∑ i, m.1.1 i • Φ (m.2 i).toDensityMatrix) -
        relEntropy2Real (Φ (m.2 0).toDensityMatrix)
          (∑ i, m.1.1 i • Φ (m.2 i).toDensityMatrix) ≠ 0 := by
    rw [hd0, hd1]
    have hlog38 : Real.log (3 / 8) = Real.log 3 - 3 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      ring
    have hlog58 : Real.log (5 / 8) = Real.log 5 - 3 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      ring
    have hlog34 : Real.log (3 / 4) = Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    have hlog14 : Real.log (1 / 4) = -(2 * Real.log 2) := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow]
      ring
    rw [hlog38, hlog58, hlog34, hlog14]
    have hnum :
        (((1 / 4 : ℝ) * (-(2 * Real.log 2) - (Real.log 3 - 3 * Real.log 2)) +
            (3 / 4 : ℝ) * (Real.log 3 - 2 * Real.log 2 - (Real.log 5 - 3 * Real.log 2))) -
          ((3 / 4 : ℝ) * (Real.log 3 - 2 * Real.log 2 - (Real.log 3 - 3 * Real.log 2)) +
            (1 / 4 : ℝ) * (-(2 * Real.log 2) - (Real.log 5 - 3 * Real.log 2)))) =
          (1 / 2 : ℝ) * (Real.log 3 - Real.log 5) := by ring
    rw [← sub_div, hnum]
    have h35 : Real.log 3 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
    exact div_ne_zero (by linarith) hlog_pos.ne'
  have hncrit : ¬ IsCriticalPoint Φ m := by
    intro hcrit
    have h0 : (holevoCostRGrad Φ m).1.1 0 = 0 := by
      rw [(isCriticalPoint_iff_components Φ m).mp hcrit |>.1]
      rfl
    have happ := holevoCostRGrad_fst_apply Φ m 0
    rw [Fin.sum_univ_two] at happ
    have heq : (holevoCostRGrad Φ m).1.1 0 =
        (relEntropy2Real (Φ (m.2 1).toDensityMatrix) (∑ i, m.1.1 i • Φ (m.2 i).toDensityMatrix) -
          relEntropy2Real (Φ (m.2 0).toDensityMatrix) (∑ i, m.1.1 i • Φ (m.2 i).toDensityMatrix)) /
          2 := by
      rw [happ]; norm_num; ring
    rw [h0] at heq
    apply hdiff_ne
    linarith
  exact ⟨hncrit, exists_armijo_stepsize_regChannel (QuantumChannel.id (Fin 2))
    (by norm_num) (by norm_num) m hncrit (by norm_num) (by norm_num)⟩

private lemma regIdHalf_uniform_isCriticalPoint :
    let Φ := regChannel (QuantumChannel.id (Fin 2)) (1 / 2) (by norm_num) (by norm_num)
    let m₀ : HolevoManifold (Fin 2) 2 :=
      ⟨OpenSimplex.uniform 2, fun i ↦ PureStateSphere.basis (Fin 2) i⟩
    IsCriticalPoint Φ m₀ := by
  intro Φ m₀
  have hp0 : m₀.1.1 0 = 1 / 2 := by simp [m₀]
  have hp1 : m₀.1.1 1 = 1 / 2 := by simp [m₀]
  have havg :
      (∑ i : Fin 2, m₀.1.1 i • Φ (m₀.2 i).toDensityMatrix) =
        CStarMatrix.ofMatrix
          (Matrix.diagonal fun _ : Fin 2 ↦ ((1 / 2 : ℝ) : ℂ)) := by
    rw [Fin.sum_univ_two, hp0, hp1]
    change (1 / 2 : ℝ) • Φ (PureStateSphere.basis (Fin 2) 0).toDensityMatrix +
        (1 / 2 : ℝ) • Φ (PureStateSphere.basis (Fin 2) 1).toDensityMatrix = _
    rw [regIdHalf_basis0_eq, regIdHalf_basis1_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hd_eq :
      relEntropy2Real (Φ (m₀.2 0).toDensityMatrix) (∑ i, m₀.1.1 i • Φ (m₀.2 i).toDensityMatrix) =
        relEntropy2Real (Φ (m₀.2 1).toDensityMatrix)
          (∑ i, m₀.1.1 i • Φ (m₀.2 i).toDensityMatrix) := by
    change relEntropy2Real (Φ (PureStateSphere.basis (Fin 2) 0).toDensityMatrix)
        (∑ i, m₀.1.1 i • Φ (m₀.2 i).toDensityMatrix) =
      relEntropy2Real (Φ (PureStateSphere.basis (Fin 2) 1).toDensityMatrix)
        (∑ i, m₀.1.1 i • Φ (m₀.2 i).toDensityMatrix)
    rw [regIdHalf_basis0_eq, regIdHalf_basis1_eq, havg,
      relEntropy2Real_diagonal_ofReal_witness, relEntropy2Real_diagonal_ofReal_witness,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hfst : (holevoCostRGrad Φ m₀).1 = 0 := by
    ext j
    rw [holevoCostRGrad_fst_apply Φ m₀ j,
      Fin.sum_univ_two (fun r : Fin 2 ↦ relEntropy2Real (Φ (m₀.2 r).toDensityMatrix)
        (∑ i, m₀.1.1 i • Φ (m₀.2 i).toDensityMatrix))]
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · rw [hd_eq]; simp
    · rw [← hd_eq]; simp
  have hsnd : ∀ i : Fin 2, (holevoCostRGrad Φ m₀).2 i = 0 := by
    intro i
    ext a
    rw [holevoCostRGrad_snd_apply Φ m₀ i]
    let d_i : Fin 2 → ℝ := if i = 0 then ![3 / 4, 1 / 4] else ![1 / 4, 3 / 4]
    have hσi :
        CStarMatrix.ofMatrix.symm (Φ (m₀.2 i).toDensityMatrix) =
          Matrix.diagonal (fun k : Fin 2 ↦ (d_i k : ℂ)) := by
      fin_cases i
      · change CStarMatrix.ofMatrix.symm
          (Φ (PureStateSphere.basis (Fin 2) 0).toDensityMatrix) = _
        rw [regIdHalf_basis0_eq]; simp [d_i]
      · change CStarMatrix.ofMatrix.symm
          (Φ (PureStateSphere.basis (Fin 2) 1).toDensityMatrix) = _
        rw [regIdHalf_basis1_eq]; simp [d_i]
    have hσi_eq :
        Φ (m₀.2 i).toDensityMatrix =
          CStarMatrix.ofMatrix (Matrix.diagonal (fun k : Fin 2 ↦ (d_i k : ℂ))) := by
      rw [← hσi]; rfl
    have havg_symm :
        CStarMatrix.ofMatrix.symm (∑ r, m₀.1.1 r • Φ (m₀.2 r).toDensityMatrix) =
          Matrix.diagonal (fun _ : Fin 2 ↦ ((1 / 2 : ℝ) : ℂ)) := by
      rw [havg]; rfl
    have hlog_diag (x y : Fin 2) (hxy : x ≠ y) :
        log2Diff (CStarMatrix.ofMatrix.symm (∑ r, m₀.1.1 r • Φ (m₀.2 r).toDensityMatrix))
          (CStarMatrix.ofMatrix.symm (Φ (m₀.2 i).toDensityMatrix)) x y = 0 := by
      rw [havg_symm, hσi, log2Diff_def,
        cfc_log_diagonal_ofReal_witness, cfc_log_diagonal_ofReal_witness]
      simp [hxy]
    have hdual_apply (a₀ : Fin 2) (X : Matrix (Fin 2) (Fin 2) ℂ) :
        (applyHeisenbergDual Φ X (m₀.2 i).1).ofLp a₀ =
          CStarMatrix.trace (Φ (CStarMatrix.stdBasis i a₀) * CStarMatrix.ofMatrix X) := by
      have hstd :
          CStarMatrix.ofMatrix.symm (Φ.toCP.dual (CStarMatrix.ofMatrix X)) a₀ i =
            CStarMatrix.trace
              (CStarMatrix.stdBasis i a₀ * Φ.toCP.dual (CStarMatrix.ofMatrix X)) := by
        fin_cases i <;> fin_cases a₀ <;>
          simp [CStarMatrix.trace_def, CStarMatrix.ofMatrix_symm_mul, Matrix.trace,
            Matrix.mul_apply, CStarMatrix.stdBasis_apply, Fin.sum_univ_two]
      have hdual := CompletelyPositiveMap.trace_mul_dual Φ.toCP
        (CStarMatrix.stdBasis i a₀) (CStarMatrix.ofMatrix X)
      have hvec :
          (applyHeisenbergDual Φ X (m₀.2 i).1).ofLp a₀ =
            CStarMatrix.ofMatrix.symm (Φ.toCP.dual (CStarMatrix.ofMatrix X)) a₀ i := by
        rw [applyHeisenbergDual_def, show (m₀.2 i).1 = (PureStateSphere.basis (Fin 2) i).1 by rfl,
          PureStateSphere.basis_val, applyMatrix_apply, Fin.sum_univ_two]
        fin_cases i <;> simp
      rw [hvec, hstd, hdual]
      rfl
    have hre :
        (applyHeisenbergDual Φ
          (log2Diff (CStarMatrix.ofMatrix.symm (∑ r, m₀.1.1 r • Φ (m₀.2 r).toDensityMatrix))
            (CStarMatrix.ofMatrix.symm (Φ (m₀.2 i).toDensityMatrix)))
          (m₀.2 i).1).ofLp i =
          (-relEntropy2Real (Φ (m₀.2 i).toDensityMatrix)
            (∑ r, m₀.1.1 r • Φ (m₀.2 r).toDensityMatrix) : ℂ) := by
      have hbasis_dens : CStarMatrix.stdBasis i i = (m₀.2 i).toDensityMatrix := by
        ext p q
        fin_cases i <;> fin_cases p <;> fin_cases q <;>
          simp [m₀, PureStateSphere.toDensityMatrix_def, CStarMatrix.pureState_apply,
            CStarMatrix.stdBasis_apply]
      rw [hdual_apply, hbasis_dens, hσi_eq, havg, log2Diff_def]
      simp only [Equiv.symm_apply_apply, cfc_log_diagonal_ofReal_witness,
        relEntropy2Real_diagonal_ofReal_witness]
      rw [CStarMatrix.trace_def]
      have hmul_symm :
          CStarMatrix.ofMatrix.symm
            (CStarMatrix.ofMatrix (Matrix.diagonal fun k ↦ (d_i k : ℂ)) *
              CStarMatrix.ofMatrix (((Real.log 2)⁻¹ : ℝ) •
                (Matrix.diagonal (fun _ : Fin 2 ↦ (Real.log (1 / 2) : ℂ)) -
                  Matrix.diagonal (fun k ↦ (Real.log (d_i k) : ℂ))))) =
            Matrix.diagonal (fun k ↦ (d_i k : ℂ)) *
              (((Real.log 2)⁻¹ : ℝ) •
                (Matrix.diagonal (fun _ : Fin 2 ↦ (Real.log (1 / 2) : ℂ)) -
                  Matrix.diagonal (fun k ↦ (Real.log (d_i k) : ℂ)))) := rfl
      rw [hmul_symm]
      simp [Matrix.trace, Fin.sum_univ_two, div_eq_mul_inv]
      ring
    have hbasis_eq : (m₀.2 i).1 = EuclideanSpace.single i 1 := by
      change (PureStateSphere.basis (Fin 2) i).1 = _
      exact PureStateSphere.basis_val (Fin 2) i
    by_cases ha : a = i
    · subst ha
      simp only [PiLp.smul_apply, PiLp.add_apply, RCLike.real_smul_eq_coe_mul, smul_eq_mul,
        PiLp.zero_apply, SphereTangent.zero_apply]
      rw [hre, hbasis_eq]
      fin_cases a <;> simp
    · have hoff :
          (applyHeisenbergDual Φ
            (log2Diff (CStarMatrix.ofMatrix.symm (∑ r, m₀.1.1 r • Φ (m₀.2 r).toDensityMatrix))
              (CStarMatrix.ofMatrix.symm (Φ (m₀.2 i).toDensityMatrix)))
            (m₀.2 i).1).ofLp a = 0 := by
        rw [hdual_apply]
        have htr : CStarMatrix.trace (CStarMatrix.stdBasis i a) = 0 := by
          fin_cases i <;> fin_cases a <;>
            simp_all [CStarMatrix.trace_def, Matrix.trace, CStarMatrix.stdBasis_apply]
        have hΦstd :
            Φ (CStarMatrix.stdBasis i a) = ((1 / 2 : ℝ) : ℂ) • CStarMatrix.stdBasis i a := by
          simp only [Φ, regChannel_apply, depolarizingChannel_apply, QuantumChannel.id_apply,
            htr, zero_smul, smul_zero, add_zero]
          norm_num
        rw [hΦstd]
        have hxa := hlog_diag a i ha
        simp only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
          CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases a <;> simp_all
      simp only [PiLp.smul_apply, PiLp.add_apply, RCLike.real_smul_eq_coe_mul, smul_eq_mul,
        PiLp.zero_apply, SphereTangent.zero_apply]
      rw [hoff, hbasis_eq]
      fin_cases i <;> fin_cases a <;> simp_all
  exact (isCriticalPoint_iff_components Φ m₀).mpr ⟨hfst, hsnd⟩

/-- **Non-vacuity witness for `rgd_exists_eps_stationary_within_steps`**: on
`regChannel (QuantumChannel.id (Fin 2)) (1 / 2)` starting from the critical point
`m₀ = ⟨OpenSimplex.uniform 2, PureStateSphere.basis (Fin 2)⟩`, all hypotheses of
`rgd_exists_eps_stationary_within_steps` (with $\alpha = 1 > 0$, $\epsilon = 1 > 0$) are
simultaneously inhabited. -/
theorem nonvacuous_rgd_iteration_complexity :
    let Φ := regChannel (QuantumChannel.id (Fin 2)) (1 / 2) (by norm_num) (by norm_num)
    let m₀ : HolevoManifold (Fin 2) 2 :=
      ⟨OpenSimplex.uniform 2, fun i ↦ PureStateSphere.basis (Fin 2) i⟩
    IsCriticalPoint Φ m₀ ∧
      (∀ t < Nat.floor ((holevoCost Φ m₀ + holevoChi Φ) / ((1 : ℝ) * (1 : ℝ) ^ 2)) + 1,
        holevoCost Φ (rgdIter Φ (fun _ ↦ 1) m₀ (t + 1)) ≤
          holevoCost Φ (rgdIter Φ (fun _ ↦ 1) m₀ t) -
            (1 : ℝ) * holevoNormSq (holevoCostRGrad Φ (rgdIter Φ (fun _ ↦ 1) m₀ t))) ∧
      ∃ t < Nat.floor ((holevoCost Φ m₀ + holevoChi Φ) / ((1 : ℝ) * (1 : ℝ) ^ 2)) + 1,
        holevoNormSq (holevoCostRGrad Φ (rgdIter Φ (fun _ ↦ 1) m₀ t)) ≤ (1 : ℝ) ^ 2 := by
  intro Φ m₀
  have hcrit : IsCriticalPoint Φ m₀ := regIdHalf_uniform_isCriticalPoint
  have hiter (t : ℕ) : rgdIter Φ (fun _ ↦ 1) m₀ t = m₀ := by
    induction t with
    | zero => rfl
    | succ t ih => rw [rgdIter_succ, ih, rgdStep_eq_self_of_isCriticalPoint Φ hcrit]
  have hdesc :
      ∀ t < Nat.floor ((holevoCost Φ m₀ + holevoChi Φ) / ((1 : ℝ) * (1 : ℝ) ^ 2)) + 1,
        holevoCost Φ (rgdIter Φ (fun _ ↦ 1) m₀ (t + 1)) ≤
          holevoCost Φ (rgdIter Φ (fun _ ↦ 1) m₀ t) -
            (1 : ℝ) * holevoNormSq (holevoCostRGrad Φ (rgdIter Φ (fun _ ↦ 1) m₀ t)) := by
    intro t _
    rw [hiter (t + 1), hiter t, (isCriticalPoint_iff_holevoNormSq_eq_zero Φ m₀).mp hcrit]
    norm_num
  exact ⟨hcrit, hdesc, rgd_exists_eps_stationary_within_steps Φ (fun _ ↦ 1) m₀
    one_pos one_pos hdesc⟩

/-- **Non-vacuity witness for `rgd_iteration_complexity_bound` (`T = 1` non-critical step)**: on
`regChannel (QuantumChannel.id (Fin 2)) (1 / 2)` starting from the non-critical ensemble
$p = (1/4, 3/4)$ on computational basis states $|0\rangle, |1\rangle$, there exist a stepsize
schedule `steps`, uniform descent parameter `alpha > 0`, and tolerance `eps > 0` satisfying all
hypotheses of `rgd_iteration_complexity_bound` at `T = 1`. -/
theorem nonvacuous_rgd_iteration_complexity_noncrit :
    let Φ := regChannel (QuantumChannel.id (Fin 2)) (1 / 2) (by norm_num) (by norm_num)
    let p : OpenSimplex 2 := ⟨![1 / 4, 3 / 4], fun i ↦ by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_two]; norm_num⟩
    let m : HolevoManifold (Fin 2) 2 := ⟨p, fun i ↦ PureStateSphere.basis (Fin 2) i⟩
    ∃ (steps : ℕ → ℝ) (alpha eps : ℝ), 0 < alpha ∧ 0 < eps ∧
      (∀ t < 1,
        holevoCost Φ (rgdIter Φ steps m (t + 1)) ≤
          holevoCost Φ (rgdIter Φ steps m t) -
            alpha * holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m t))) ∧
      (∀ t ∈ Finset.range 1,
        eps ^ 2 < holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m t))) ∧
      (1 : ℝ) < (holevoCost Φ m + holevoChi Φ) / (alpha * eps ^ 2) := by
  intro Φ p m
  obtain ⟨hncrit, s, hs0, harm⟩ := nonvacuous_armijo_regChannel
  have hgnorm : 0 < holevoNormSq (holevoCostRGrad Φ m) :=
    holevoNormSq_holevoCostRGrad_pos_of_not_isCriticalPoint Φ m hncrit
  let eps : ℝ := Real.sqrt (holevoNormSq (holevoCostRGrad Φ m) / 2)
  have heps0 : 0 < eps := Real.sqrt_pos.mpr (by linarith)
  have heps_sq : eps ^ 2 < holevoNormSq (holevoCostRGrad Φ m) := by
    rw [Real.sq_sqrt (by linarith)]
    linarith
  let alpha : ℝ := (1 / 2 : ℝ) * s
  have halpha : 0 < alpha := mul_pos (by norm_num) hs0
  have hdesc : ∀ t < 1,
      holevoCost Φ (rgdIter Φ (fun _ ↦ s) m (t + 1)) ≤
        holevoCost Φ (rgdIter Φ (fun _ ↦ s) m t) -
          alpha * holevoNormSq (holevoCostRGrad Φ (rgdIter Φ (fun _ ↦ s) m t)) := by
    intro t ht
    obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    rw [rgdIter_succ, rgdIter_zero, rgdStep_def]
    exact harm
  have heps : ∀ t ∈ Finset.range 1,
      eps ^ 2 < holevoNormSq (holevoCostRGrad Φ (rgdIter Φ (fun _ ↦ s) m t)) := by
    intro t ht
    rw [Finset.mem_range, Nat.lt_one_iff] at ht
    subst ht
    exact heps_sq
  exact ⟨fun _ ↦ s, alpha, eps, halpha, heps0, hdesc, heps,
    by simpa using rgd_iteration_complexity_bound Φ (fun _ ↦ s) m one_pos halpha heps0 hdesc heps⟩

/-- **Non-vacuity witness for `exists_armijoBacktrack_stepsize_ge` and
`rgd_exists_eps_stationary_of_armijo_lb`**: on `regChannel (QuantumChannel.id (Fin 2)) (1 / 2)`
at `m₀ = ⟨OpenSimplex.uniform 2, PureStateSphere.basis (Fin 2)⟩` with parameters `L = 1`,
`s₀ = 1`, `beta = 1 / 2`, `c₁ = 1 / 2`, `s_min = 1 / 2`, and `eps = 1`, all pullback-smoothness
and Armijo backtracking hypotheses are simultaneously inhabited. -/
theorem nonvacuous_armijoBacktrack_stepsize_ge :
    let Φ := regChannel (QuantumChannel.id (Fin 2)) (1 / 2) (by norm_num) (by norm_num)
    let m₀ : HolevoManifold (Fin 2) 2 :=
      ⟨OpenSimplex.uniform 2, fun i ↦ PureStateSphere.basis (Fin 2) i⟩
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      holevoCost Φ (holevoRetract m₀ ((-t) • holevoCostRGrad Φ m₀)) ≤
        holevoCost Φ m₀ - t * holevoNormSq (holevoCostRGrad Φ m₀) +
          ((1 : ℝ) / 2) * t ^ 2 * holevoNormSq (holevoCostRGrad Φ m₀)) ∧
    (∃ k : ℕ, min (1 : ℝ) ((1 / 2) * (2 * (1 - 1 / 2) / 1)) ≤ 1 * (1 / 2) ^ k ∧
      (1 : ℝ) * (1 / 2) ^ k ≤ 1 ∧ SatisfiesArmijo Φ m₀ (1 / 2) (1 * (1 / 2) ^ k)) ∧
    (∀ t < Nat.floor ((holevoCost Φ m₀ + holevoChi Φ) / ((1 / 2 : ℝ) * (1 / 2) * 1 ^ 2)) + 1,
      SatisfiesArmijo Φ (rgdIter Φ (fun _ ↦ 1 / 2) m₀ t) (1 / 2) (1 / 2)) ∧
    ∃ t < Nat.floor ((holevoCost Φ m₀ + holevoChi Φ) / ((1 / 2 : ℝ) * (1 / 2) * 1 ^ 2)) + 1,
      holevoNormSq (holevoCostRGrad Φ (rgdIter Φ (fun _ ↦ 1 / 2) m₀ t)) ≤ (1 : ℝ) ^ 2 := by
  intro Φ m₀
  have hcrit : IsCriticalPoint Φ m₀ := regIdHalf_uniform_isCriticalPoint
  have hgrad0 : holevoCostRGrad Φ m₀ = 0 := (isCriticalPoint_iff Φ m₀).mp hcrit
  have hgnorm0 : holevoNormSq (holevoCostRGrad Φ m₀) = 0 :=
    (isCriticalPoint_iff_holevoNormSq_eq_zero Φ m₀).mp hcrit
  have hsmooth : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      holevoCost Φ (holevoRetract m₀ ((-t) • holevoCostRGrad Φ m₀)) ≤
        holevoCost Φ m₀ - t * holevoNormSq (holevoCostRGrad Φ m₀) +
          ((1 : ℝ) / 2) * t ^ 2 * holevoNormSq (holevoCostRGrad Φ m₀) := by
    intro t _ _
    rw [hgnorm0, hgrad0]
    simp
  have hback := exists_armijoBacktrack_stepsize_ge Φ m₀
    (L := 1) (s₀ := 1) (beta := 1 / 2) (c₁ := 1 / 2)
    one_pos one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsmooth
  have hiter (t : ℕ) : rgdIter Φ (fun _ ↦ 1 / 2) m₀ t = m₀ := by
    induction t with
    | zero => rfl
    | succ t ih => rw [rgdIter_succ, ih, rgdStep_eq_self_of_isCriticalPoint Φ hcrit]
  have harm :
      ∀ t < Nat.floor ((holevoCost Φ m₀ + holevoChi Φ) / ((1 / 2 : ℝ) * (1 / 2) * 1 ^ 2)) + 1,
        SatisfiesArmijo Φ (rgdIter Φ (fun _ ↦ 1 / 2) m₀ t) (1 / 2) (1 / 2) := by
    intro t _
    rw [hiter t]
    unfold SatisfiesArmijo
    rw [hgnorm0, hgrad0]
    simp
  have hslb :
      ∀ t < Nat.floor ((holevoCost Φ m₀ + holevoChi Φ) / ((1 / 2 : ℝ) * (1 / 2) * 1 ^ 2)) + 1,
        (1 / 2 : ℝ) ≤ (fun _ : ℕ ↦ (1 / 2 : ℝ)) t := fun _ _ ↦ le_rfl
  exact ⟨hsmooth, hback, harm, rgd_exists_eps_stationary_of_armijo_lb Φ (fun _ ↦ 1 / 2) m₀
    (c₁ := 1 / 2) (s_min := 1 / 2) (eps := 1) (by norm_num) (by norm_num) one_pos hslb harm⟩

end NonVacuityWitnesses

end

end Papers.arxiv_2501_11576
