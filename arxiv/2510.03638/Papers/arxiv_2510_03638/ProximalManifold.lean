module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Liu, Lisang Ding, Stanley Osher,
   Wotao Yin, "Expressive Power of Implicit Models: Rich Equilibria and Test-Time Scaling",
   arXiv:2510.03638 (v4), https://arxiv.org/abs/2510.03638. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03638.Sufficiency
public import PaperLib.Geometry.Euclidean.TubularProjection
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Segment

/-!
# Manifold Proximal Residual and Splitting Implicit Operators

This module formalizes the geometric tubular neighborhood primitives, manifold proximal-residual
regularity (Appendix C.1, Theorem C.1 `thm:prox-residual` and `eq:proximal-residual-lip`),
tangent-space bi-Lipschitz inheritance (`eq:proof-A-local-bound`), and the PGD / HQS deep
equilibrium splitting operators (`eq:pgd-deq`, `eq:hqs-deq`) from Section 3.1 and Appendix C of
Jialin Liu, Lisang Ding, Stanley Osher, and Wotao Yin, *"Expressive Power of Implicit Models:
Rich Equilibria and Test-Time Scaling"* (`arXiv:2510.03638v4`):

* `openReachTube` and `closedReachTube`: tubular neighborhoods $\{y \mid \exists p \in M,\,
  d(y, p) < r\}$ and $\{y \mid \exists p \in M,\, d(y, p) \le r\}$ respecting the classical
  empty-set convention $\mathrm{dist}(y, \emptyset) = +\infty$ (whereas `Metric.infDist y ∅ = 0`),
  together with equivalences to `Metric.infDist` level sets on nonempty/compact sets, openness,
  and compactness.
* `norm_map_mem_submanifoldTangentSubspace_bounds`: inheritance of `(μ, L)`-bi-Lipschitz bounds
  from a $C^r$ ($r \ge 1$) embedded submanifold `M` to every tangent space $T_p M$
  (`eq:proof-A-local-bound`).
* `proxManifoldObj`, `proxManifold`, and `proxResidual`: the manifold proximal functional
  $y \mapsto \frac{\sigma}{2}\,\mathrm{dist}(y, M)^2 + \frac{1}{2}\|y - z\|^2$, its closed-form
  minimizer $(1 + \sigma)^{-1}(z + \sigma \pi_M(z))$, and the residual
  $\mathrm{prox}_{(\sigma/2)\mathrm{dist}(\cdot, M)^2}(z) - z =
  \frac{\sigma}{1 + \sigma}(\pi_M(z) - z)$, together with Theorem C.1 (`thm:prox-residual`)
  establishing unique global minimization on `openReachTube M τ` and local
  $\frac{\sigma}{1 + \sigma}$-Lipschitz continuity on quarter-reach tubes
  (`eq:proximal-residual-lip`).
* `pgdImplicitOp`, `hqsQuadObj`, `hqsLinearStep`, and `hqsImplicitOp`: the proximal gradient
  descent (`eq:pgd-deq`) and half-quadratic splitting (`eq:hqs-deq`) implicit operators, including
  coercivity, invertibility, normal-equation characterization, and unique global minimization of
  the quadratic data-consistency subproblem.

## Source correspondence

* Section 3.1 (`eq:pgd-deq`, `eq:hqs-deq`): `pgdImplicitOp`, `hqsLinearStep`, `hqsImplicitOp`.
* Appendix C (`eq:proof-A-local-bound`, `sec:app-pnp`):
  `norm_map_mem_submanifoldTangentSubspace_bounds`, `hqsLinearStep_isUniqueMin`.
* Appendix C.1 (`sec:app-prox`, Theorem C.1 `thm:prox-residual`, `eq:proximal-residual-lip`):
  `openReachTube`, `closedReachTube`, `proxManifoldObj`, `proxManifold`, `proxResidual`,
  `proxManifold_isUniqueMin_of_mem_openReachTube`,
  `norm_proxResidual_sub_le_of_mem_closedReachTube`,
  `norm_proxResidual_sub_le_of_mem_openReachTube`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Function Metric Set
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2510_03638

/-! ### 1. Tubular Neighborhoods Guarded Against `M = ∅` -/

section ReachTubes

/-- Open `r`-tubular neighborhood `{y | ∃ p ∈ M, dist y p < r}` of a subset `M`, matching the
classical convention $\mathrm{dist}(y, \emptyset) = +\infty$ (`openReachTube ∅ r = ∅`). -/
def openReachTube {V : Type*} [PseudoMetricSpace V] (M : Set V) (r : ℝ) : Set V :=
  {y : V | ∃ p ∈ M, dist y p < r}

/-- Closed `r`-tubular neighborhood `{y | ∃ p ∈ M, dist y p ≤ r}` of a subset `M`, matching the
classical convention $\mathrm{dist}(y, \emptyset) = +\infty$ (`closedReachTube ∅ r = ∅`). -/
def closedReachTube {V : Type*} [PseudoMetricSpace V] (M : Set V) (r : ℝ) : Set V :=
  {y : V | ∃ p ∈ M, dist y p ≤ r}

@[simp]
theorem mem_openReachTube_iff {V : Type*} [PseudoMetricSpace V] {M : Set V} {r : ℝ} {y : V} :
    y ∈ openReachTube M r ↔ ∃ p ∈ M, dist y p < r :=
  Iff.rfl

@[simp]
theorem mem_closedReachTube_iff {V : Type*} [PseudoMetricSpace V] {M : Set V} {r : ℝ} {y : V} :
    y ∈ closedReachTube M r ↔ ∃ p ∈ M, dist y p ≤ r :=
  Iff.rfl

@[simp]
theorem openReachTube_empty {V : Type*} [PseudoMetricSpace V] (r : ℝ) :
    openReachTube (∅ : Set V) r = ∅ := by
  ext y
  simp [openReachTube]

@[simp]
theorem closedReachTube_empty {V : Type*} [PseudoMetricSpace V] (r : ℝ) :
    closedReachTube (∅ : Set V) r = ∅ := by
  ext y
  simp [closedReachTube]

theorem nonempty_of_mem_openReachTube {V : Type*} [PseudoMetricSpace V] {M : Set V} {r : ℝ}
    {y : V} (hy : y ∈ openReachTube M r) : M.Nonempty := by
  obtain ⟨p, hp, _⟩ := hy
  exact ⟨p, hp⟩

theorem nonempty_of_mem_closedReachTube {V : Type*} [PseudoMetricSpace V] {M : Set V} {r : ℝ}
    {y : V} (hy : y ∈ closedReachTube M r) : M.Nonempty := by
  obtain ⟨p, hp, _⟩ := hy
  exact ⟨p, hp⟩

theorem openReachTube_subset_closedReachTube {V : Type*} [PseudoMetricSpace V] (M : Set V)
    (r : ℝ) : openReachTube M r ⊆ closedReachTube M r :=
  fun _ ⟨p, hp, hd⟩ ↦ ⟨p, hp, hd.le⟩

theorem openReachTube_mono {V : Type*} [PseudoMetricSpace V] {M : Set V} {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) : openReachTube M r₁ ⊆ openReachTube M r₂ :=
  fun _ ⟨p, hp, hd⟩ ↦ ⟨p, hp, hd.trans_le hr⟩

theorem closedReachTube_mono {V : Type*} [PseudoMetricSpace V] {M : Set V} {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) : closedReachTube M r₁ ⊆ closedReachTube M r₂ :=
  fun _ ⟨p, hp, hd⟩ ↦ ⟨p, hp, hd.trans hr⟩

theorem openReachTube_subset_closedReachTube_of_le {V : Type*} [PseudoMetricSpace V] {M : Set V}
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) : openReachTube M r₁ ⊆ closedReachTube M r₂ :=
  (openReachTube_subset_closedReachTube M r₁).trans (closedReachTube_mono hr)

theorem closedReachTube_subset_openReachTube_of_lt {V : Type*} [PseudoMetricSpace V] {M : Set V}
    {r₁ r₂ : ℝ} (hr : r₁ < r₂) : closedReachTube M r₁ ⊆ openReachTube M r₂ :=
  fun _ ⟨p, hp, hd⟩ ↦ ⟨p, hp, hd.trans_lt hr⟩

/-- On any nonempty set `M`, `openReachTube M r` coincides with `{y | Metric.infDist y M < r}`. -/
theorem openReachTube_eq_infDist_lt {V : Type*} [PseudoMetricSpace V] {M : Set V}
    (hNe : M.Nonempty) (r : ℝ) :
    openReachTube M r = {y : V | Metric.infDist y M < r} := by
  ext y
  simp [openReachTube, Metric.infDist_lt_iff hNe]

/-- On any nonempty compact set `M`, `closedReachTube M r` coincides with
`{y | Metric.infDist y M ≤ r}`. -/
theorem closedReachTube_eq_infDist_le {V : Type*} [PseudoMetricSpace V] {M : Set V}
    (hComp : IsCompact M) (hNe : M.Nonempty) (r : ℝ) :
    closedReachTube M r = {y : V | Metric.infDist y M ≤ r} := by
  ext y
  simp only [mem_closedReachTube_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, hdist⟩
    exact (Metric.infDist_le_dist_of_mem hp).trans hdist
  · intro hle
    obtain ⟨p, hp, heq⟩ := hComp.exists_infDist_eq_dist hNe y
    exact ⟨p, hp, heq ▸ hle⟩

theorem isOpen_openReachTube {V : Type*} [PseudoMetricSpace V] (M : Set V) (r : ℝ) :
    IsOpen (openReachTube M r) := by
  have heq : openReachTube M r = ⋃ p ∈ M, Metric.ball p r := by
    ext y
    simp [openReachTube]
  rw [heq]
  exact isOpen_biUnion fun p _ ↦ Metric.isOpen_ball

theorem mem_openReachTube_of_mem {V : Type*} [PseudoMetricSpace V] {M : Set V} {p : V} {r : ℝ}
    (hp : p ∈ M) (hr : 0 < r) : p ∈ openReachTube M r :=
  ⟨p, hp, by simpa using hr⟩

theorem mem_closedReachTube_of_mem {V : Type*} [PseudoMetricSpace V] {M : Set V} {p : V} {r : ℝ}
    (hp : p ∈ M) (hr : 0 ≤ r) : p ∈ closedReachTube M r :=
  ⟨p, hp, by simpa using hr⟩

theorem ball_subset_openReachTube {V : Type*} [PseudoMetricSpace V] {M : Set V} {p : V} {r : ℝ}
    (hp : p ∈ M) : Metric.ball p r ⊆ openReachTube M r :=
  fun _ hy ↦ ⟨p, hp, hy⟩

theorem closedBall_subset_closedReachTube {V : Type*} [PseudoMetricSpace V] {M : Set V} {p : V}
    {r : ℝ} (hp : p ∈ M) : Metric.closedBall p r ⊆ closedReachTube M r :=
  fun _ hy ↦ ⟨p, hp, hy⟩

theorem ball_subset_closedReachTube {V : Type*} [PseudoMetricSpace V] {M : Set V} {p : V} {r : ℝ}
    (hp : p ∈ M) : Metric.ball p r ⊆ closedReachTube M r :=
  Metric.ball_subset_closedBall.trans (closedBall_subset_closedReachTube hp)

/-- In any proper metric space (in particular `EuclideanSpace ℝ (Fin n)`), `closedReachTube M r`
is compact whenever `M` is compact. -/
theorem isCompact_closedReachTube {V : Type*} [MetricSpace V] [ProperSpace V] {M : Set V}
    (hComp : IsCompact M) (r : ℝ) :
    IsCompact (closedReachTube M r) := by
  rcases M.eq_empty_or_nonempty with rfl | hNe
  · simp
  · rw [closedReachTube_eq_infDist_le hComp hNe r]
    have hClosed : IsClosed {y : V | Metric.infDist y M ≤ r} :=
      isClosed_le (Metric.continuous_infDist_pt (s := M)) continuous_const
    have ⟨p₀, hp₀⟩ := hNe
    obtain ⟨R, hM_sub⟩ := hComp.isBounded.subset_closedBall p₀
    refine Metric.isCompact_of_isClosed_isBounded hClosed ?_
    refine (Metric.isBounded_closedBall (x := p₀) (r := r + R)).subset fun y hy ↦ ?_
    obtain ⟨p, hp, hdist⟩ := (closedReachTube_eq_infDist_le hComp hNe r).symm ▸ hy
    have hpR : dist p p₀ ≤ R := hM_sub hp
    rw [Metric.mem_closedBall]
    exact (dist_triangle y p p₀).trans (add_le_add hdist hpR)

end ReachTubes

/-! ### 2. Tangent-Space Bi-Lipschitz Inheritance (`eq:proof-A-local-bound`) -/

section TangentBiLipschitz

/-- Tangent-space bi-Lipschitz inheritance: if a continuous linear operator `A : V →L[ℝ] W` is
`(μ, L)`-bi-Lipschitz on a $C^r$ ($r \ge 1$) embedded submanifold `M ⊆ V`, then `A` satisfies the
same two-sided norm bounds on `Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M p` for all `p ∈ M`.
-/
theorem norm_map_mem_submanifoldTangentSubspace_bounds
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    {M : Set V} {r : ℕ∞ω} {k : ℕ} (hr : 1 ≤ r)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) r k M)
    {A : V →L[ℝ] W} {μ L : ℝ}
    (hLip : ∀ y₁ ∈ M, ∀ y₂ ∈ M, μ * ‖y₁ - y₂‖ ≤ ‖A y₁ - A y₂‖ ∧ ‖A y₁ - A y₂‖ ≤ L * ‖y₁ - y₂‖)
    {p : V} (hp : p ∈ M) {h : V}
    (hh : h ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M p) :
    μ * ‖h‖ ≤ ‖A h‖ ∧ ‖A h‖ ≤ L * ‖h‖ := by
  have hbilat := Metric.isBilateralTangentSubspace_submanifoldTangentSubspace hr hM hp
  have hh_cone : h ∈ tangentConeAt ℝ≥0 M p := by
    rw [Metric.isBilateralTangentSubspace_iff.mp hbilat]
    exact hh
  rcases exists_fun_of_mem_tangentConeAt hh_cone with ⟨α, l, hl, c, d, _, hds, hcd⟩
  have hc_real : Tendsto (fun m ↦ (c m : ℝ) • d m) l (𝓝 h) := by
    simpa only [NNReal.smul_def] using hcd
  have hnorm_lim : Tendsto (fun m ↦ ‖(c m : ℝ) • d m‖) l (𝓝 ‖h‖) := hc_real.norm
  have hAnorm_lim : Tendsto (fun m ↦ ‖A ((c m : ℝ) • d m)‖) l (𝓝 ‖A h‖) :=
    ((A.continuous.tendsto h).comp hc_real).norm
  have hlow_ev : (fun m ↦ μ * ‖(c m : ℝ) • d m‖) ≤ᶠ[l] fun m ↦ ‖A ((c m : ℝ) • d m)‖ := by
    filter_upwards [hds] with m hm
    have hb := (hLip (p + d m) hm p hp).1
    rw [add_sub_cancel_left, map_add, add_sub_cancel_left] at hb
    have hcm : ‖(c m : ℝ)‖ = (c m : ℝ) := Real.norm_of_nonneg (c m).2
    rw [map_smul, norm_smul, norm_smul, hcm,
      show μ * ((c m : ℝ) * ‖d m‖) = (c m : ℝ) * (μ * ‖d m‖) by ring]
    exact mul_le_mul_of_nonneg_left hb (c m).2
  have hupp_ev : (fun m ↦ ‖A ((c m : ℝ) • d m)‖) ≤ᶠ[l] fun m ↦ L * ‖(c m : ℝ) • d m‖ := by
    filter_upwards [hds] with m hm
    have hb := (hLip (p + d m) hm p hp).2
    rw [add_sub_cancel_left, map_add, add_sub_cancel_left] at hb
    have hcm : ‖(c m : ℝ)‖ = (c m : ℝ) := Real.norm_of_nonneg (c m).2
    rw [map_smul, norm_smul, norm_smul, hcm,
      show L * ((c m : ℝ) * ‖d m‖) = (c m : ℝ) * (L * ‖d m‖) by ring]
    exact mul_le_mul_of_nonneg_left hb (c m).2
  exact ⟨le_of_tendsto_of_tendsto (hnorm_lim.const_mul μ) hAnorm_lim hlow_ev,
    le_of_tendsto_of_tendsto hAnorm_lim (hnorm_lim.const_mul L) hupp_ev⟩

end TangentBiLipschitz

/-! ### 3. Manifold Proximal Operator and Residual (Theorem C.1, `thm:prox-residual`) -/

section ProximalManifold

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Proximal objective `(σ / 2) * dist(y, M)^2 + (1 / 2) * ‖y - z‖^2` associated with the squared
distance to `M`. -/
noncomputable def proxManifoldObj (M : Set V) (σ : ℝ) (y z : V) : ℝ :=
  (σ / 2) * Metric.infDist y M ^ 2 + (1 / 2) * ‖y - z‖ ^ 2

/-- Closed-form manifold proximal map `(1 + σ)⁻¹ • (z + σ • π_M(z))` on the reach tube. -/
noncomputable def proxManifold (M : Set V) (σ : ℝ) (z : V) : V :=
  (1 + σ)⁻¹ • (z + σ • Metric.nearestPointProj M z)

/-- Manifold proximal residual `proxManifold M σ z - z`. -/
noncomputable def proxResidual (M : Set V) (σ : ℝ) (z : V) : V :=
  proxManifold M σ z - z

/-- Explicit projection-residual formula `proxResidual M σ z = (σ / (1 + σ)) • (π_M(z) - z)` for
`1 + σ ≠ 0`. -/
theorem proxResidual_eq_smul_sub {M : Set V} {σ : ℝ} (hσ : 1 + σ ≠ 0) (z : V) :
    proxResidual M σ z = (σ / (1 + σ)) • (Metric.nearestPointProj M z - z) := by
  apply (smul_right_inj hσ).mp
  dsimp [proxResidual, proxManifold]
  rw [smul_sub, smul_smul, mul_inv_cancel₀ hσ, one_smul, add_smul, one_smul,
    smul_smul, mul_div_cancel₀ _ hσ, smul_sub]
  abel

/-- Pointwise quadratic completion of the square for `(σ / 2) * ‖y - q‖^2 + (1 / 2) * ‖y - z‖^2`
around `w = (1 + σ)⁻¹ • (z + σ • q)`. -/
private lemma weighted_dist_sq_completion {σ : ℝ} (hσ : 1 + σ ≠ 0) (y q z : V) :
    (σ / 2) * ‖y - q‖ ^ 2 + (1 / 2) * ‖y - z‖ ^ 2 =
      ((1 + σ) / 2) * ‖y - (1 + σ)⁻¹ • (z + σ • q)‖ ^ 2 +
        (σ / (2 * (1 + σ))) * ‖z - q‖ ^ 2 := by
  set w : V := (1 + σ)⁻¹ • (z + σ • q)
  set u : V := y - w
  have hwq : w - q = (1 + σ)⁻¹ • (z - q) := by
    apply (smul_right_inj hσ).mp
    dsimp [w]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hσ, one_smul, add_smul, one_smul,
      smul_smul, mul_inv_cancel₀ hσ, one_smul]
    abel
  have hwz : w - z = (-(σ / (1 + σ))) • (z - q) := by
    apply (smul_right_inj hσ).mp
    dsimp [w]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hσ, one_smul, add_smul, one_smul,
      smul_smul, mul_neg, mul_div_cancel₀ _ hσ, neg_smul, smul_sub]
    abel
  have hyq : y - q = u + (w - q) := by dsimp [u]; abel
  have hyz : y - z = u + (w - z) := by dsimp [u]; abel
  rw [hyq, hyz, norm_add_sq_real, norm_add_sq_real, hwq, hwz,
    inner_smul_right, inner_smul_right,
    norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  field_simp [hσ]
  ring

/-- Exact distance `dist(proxManifold M σ z, M) = (1 + σ)⁻¹ * dist(z, M)` on `unpSet M`. -/
theorem infDist_proxManifold_of_mem_unpSet {M : Set V} {σ : ℝ} (hσ : 0 < σ)
    {z : V} (hz : z ∈ Metric.unpSet M) :
    Metric.infDist (proxManifold M σ z) M = (1 + σ)⁻¹ * Metric.infDist z M := by
  set p₀ := Metric.nearestPointProj M z
  set yStar := proxManifold M σ z
  have h1σ_pos : 0 < 1 + σ := by linarith
  have hp₀_M : p₀ ∈ M := Metric.nearestPointProj_mem_of_mem_unpSet hz
  have hzp₀ : ‖z - p₀‖ = Metric.infDist z M := by
    rw [← dist_eq_norm]
    exact Metric.dist_nearestPointProj_of_mem_unpSet hz
  have hyStar_p₀ : yStar - p₀ = (1 + σ)⁻¹ • (z - p₀) := by
    apply (smul_right_inj h1σ_pos.ne').mp
    dsimp [yStar, proxManifold, p₀]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ h1σ_pos.ne', one_smul, add_smul, one_smul,
      smul_smul, mul_inv_cancel₀ h1σ_pos.ne', one_smul]
    abel
  have hyStar_z : dist z yStar = (σ / (1 + σ)) * Metric.infDist z M := by
    rw [dist_comm, dist_eq_norm]
    change ‖proxResidual M σ z‖ = _
    rw [proxResidual_eq_smul_sub h1σ_pos.ne' z, norm_smul,
      Real.norm_of_nonneg (div_nonneg hσ.le h1σ_pos.le), norm_sub_rev, hzp₀]
  have hle : Metric.infDist yStar M ≤ (1 + σ)⁻¹ * Metric.infDist z M := by
    calc
      Metric.infDist yStar M ≤ dist yStar p₀ := Metric.infDist_le_dist_of_mem hp₀_M
      _ = ‖yStar - p₀‖ := dist_eq_norm yStar p₀
      _ = (1 + σ)⁻¹ * Metric.infDist z M := by
        rw [hyStar_p₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1σ_pos.le), hzp₀]
  have hge : (1 + σ)⁻¹ * Metric.infDist z M ≤ Metric.infDist yStar M := by
    have htri := Metric.infDist_le_infDist_add_dist (x := z) (y := yStar) (s := M)
    rw [hyStar_z] at htri
    have halg : Metric.infDist z M - (σ / (1 + σ)) * Metric.infDist z M =
        (1 + σ)⁻¹ * Metric.infDist z M := by
      field_simp [h1σ_pos.ne']
      ring
    linarith [htri, halg]
  exact le_antisymm hle hge

/-- Exact optimal value of `proxManifoldObj` at `proxManifold M σ z` on `unpSet M`. -/
theorem proxManifoldObj_proxManifold_eq {M : Set V} {σ : ℝ} (hσ : 0 < σ)
    {z : V} (hz : z ∈ Metric.unpSet M) :
    proxManifoldObj M σ (proxManifold M σ z) z =
      (σ / (2 * (1 + σ))) * Metric.infDist z M ^ 2 := by
  have h1σ_pos : 0 < 1 + σ := by linarith
  have hzp₀ : ‖Metric.nearestPointProj M z - z‖ = Metric.infDist z M := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact Metric.dist_nearestPointProj_of_mem_unpSet hz
  dsimp [proxManifoldObj]
  rw [infDist_proxManifold_of_mem_unpSet hσ hz]
  change (σ / 2) * ((1 + σ)⁻¹ * Metric.infDist z M) ^ 2 +
      (1 / 2) * ‖proxResidual M σ z‖ ^ 2 = _
  rw [proxResidual_eq_smul_sub h1σ_pos.ne' z, norm_smul,
    Real.norm_of_nonneg (div_nonneg hσ.le h1σ_pos.le), hzp₀]
  field_simp [h1σ_pos.ne']

/-- Uniqueness of the manifold proximal minimizer: for any compact `M ⊆ V` with reach `τ > 0`
(`ENNReal.ofReal τ ≤ Metric.federerReachEdist M`), `σ > 0`, and `z ∈ openReachTube M τ`,
`proxManifold M σ z = (1 + σ)⁻¹ • (z + σ • π_M(z))` is the strict unique global minimizer of
`y ↦ proxManifoldObj M σ y z` over `V`. -/
theorem proxManifold_isUniqueMin_of_mem_openReachTube [ProperSpace V]
    {M : Set V} {τ σ : ℝ} (hComp : IsCompact M)
    (hReach : ENNReal.ofReal τ ≤ Metric.federerReachEdist M) (hσ : 0 < σ)
    {z : V} (hz : z ∈ openReachTube M τ) :
    (∀ y : V, proxManifoldObj M σ (proxManifold M σ z) z ≤ proxManifoldObj M σ y z) ∧
      ∀ y : V, y ≠ proxManifold M σ z →
        proxManifoldObj M σ (proxManifold M σ z) z < proxManifoldObj M σ y z := by
  have hNe : M.Nonempty := nonempty_of_mem_openReachTube hz
  have hClosed : IsClosed M := hComp.isClosed
  have hz_lt : Metric.infDist z M < τ := by
    rwa [openReachTube_eq_infDist_lt hNe τ] at hz
  have hz_unp : z ∈ Metric.unpSet M :=
    Metric.infDist_lt_subset_unpSet_of_le_federerReachEdist hNe hClosed hReach hz_lt
  have h1σ_pos : 0 < 1 + σ := by linarith
  have hval := proxManifoldObj_proxManifold_eq hσ hz_unp
  have hbound : ∀ y : V,
      proxManifoldObj M σ (proxManifold M σ z) z ≤ proxManifoldObj M σ y z ∧
        (proxManifoldObj M σ y z ≤ proxManifoldObj M σ (proxManifold M σ z) z →
          y = proxManifold M σ z) := fun y ↦ by
    obtain ⟨q, hqM, hq_dist⟩ := hComp.exists_infDist_eq_dist hNe y
    have hy_eq : proxManifoldObj M σ y z =
        ((1 + σ) / 2) * ‖y - (1 + σ)⁻¹ • (z + σ • q)‖ ^ 2 +
          (σ / (2 * (1 + σ))) * ‖z - q‖ ^ 2 := by
      dsimp [proxManifoldObj]
      rw [hq_dist, dist_eq_norm]
      exact weighted_dist_sq_completion h1σ_pos.ne' y q z
    have hzq_ge : Metric.infDist z M ≤ ‖z - q‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hqM
    have hzq_sq : Metric.infDist z M ^ 2 ≤ ‖z - q‖ ^ 2 :=
      pow_le_pow_left₀ Metric.infDist_nonneg hzq_ge 2
    have hc1_pos : 0 < (1 + σ) / 2 := by positivity
    have hc2_pos : 0 < σ / (2 * (1 + σ)) := by positivity
    have hle : proxManifoldObj M σ (proxManifold M σ z) z ≤ proxManifoldObj M σ y z := by
      rw [hval, hy_eq]
      nlinarith [sq_nonneg ‖y - (1 + σ)⁻¹ • (z + σ • q)‖,
        mul_le_mul_of_nonneg_left hzq_sq hc2_pos.le]
    refine ⟨hle, fun hrev ↦ ?_⟩
    rw [hval, hy_eq] at hrev
    have hterm1 : ‖y - (1 + σ)⁻¹ • (z + σ • q)‖ ^ 2 ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hzq_sq hc2_pos.le]
    have hterm2 : ‖z - q‖ ^ 2 ≤ Metric.infDist z M ^ 2 := by
      nlinarith [sq_nonneg ‖y - (1 + σ)⁻¹ • (z + σ • q)‖]
    have hzq_le : ‖z - q‖ ≤ Metric.infDist z M := by
      nlinarith [norm_nonneg (z - q), Metric.infDist_nonneg (x := z) (s := M)]
    have hq_proj : q ∈ Metric.metricProjSet M z :=
      Metric.mem_metricProjSet_iff.mpr ⟨hqM, fun q' hq' ↦ by
        rw [dist_eq_norm]
        exact hzq_le.trans (Metric.infDist_le_dist_of_mem hq')⟩
    have hq_eq : q = Metric.nearestPointProj M z :=
      Metric.eq_nearestPointProj_of_mem_unpSet hz_unp hq_proj
    have hy_sub : y - (1 + σ)⁻¹ • (z + σ • q) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hterm1 (sq_nonneg _)))
    rw [hq_eq] at hy_sub
    exact sub_eq_zero.mp hy_sub
  refine ⟨fun y ↦ (hbound y).1, fun y hne ↦ lt_of_le_of_ne (hbound y).1 fun heq ↦ hne ?_⟩
  exact (hbound y).2 heq.symm.le

section FiniteDimensionalResidual

variable [FiniteDimensional ℝ V]

/-- `proxResidual M σ` is $C^1$ on `openReachTube M τ` for any compact $C^2$ embedded submanifold
`M ⊆ V` of reach `τ > 0` and `σ > 0`. -/
theorem contDiffOn_proxResidual
    {M : Set V} {k : ℕ} {τ σ : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hComp : IsCompact M) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ Metric.federerReachEdist M) (hσ : 0 < σ) :
    ContDiffOn ℝ 1 (proxResidual M σ) (openReachTube M τ) := by
  rcases M.eq_empty_or_nonempty with rfl | hNe
  · simp [contDiffOn_empty]
  · have h1σ : 1 + σ ≠ 0 := by linarith
    have hfun : proxResidual M σ =
        fun z : V ↦ (σ / (1 + σ)) • (Metric.nearestPointProj M z - z) :=
      funext (proxResidual_eq_smul_sub h1σ)
    rw [hfun, openReachTube_eq_infDist_lt hNe τ]
    exact ((Metric.contDiffOn_nearestPointProj_of_isEmbeddedSubmanifold hM hComp.isClosed hNe
      hτ hReach).sub contDiffOn_id).const_smul (σ / (1 + σ))

/-- Exact Fréchet derivative `fderiv ℝ (proxResidual M σ) z = (σ / (1 + σ)) • (Dπ_M(z) - id)` on
`openReachTube M τ`. -/
theorem hasFDerivAt_proxResidual
    {M : Set V} {k : ℕ} {τ σ : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hComp : IsCompact M) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ Metric.federerReachEdist M) (hσ : 0 < σ)
    {z : V} (hz : z ∈ openReachTube M τ) :
    HasFDerivAt (proxResidual M σ)
      ((σ / (1 + σ)) • (fderiv ℝ (Metric.nearestPointProj M) z - ContinuousLinearMap.id ℝ V))
      z := by
  have hNe : M.Nonempty := nonempty_of_mem_openReachTube hz
  have hz_lt : Metric.infDist z M < τ := by rwa [openReachTube_eq_infDist_lt hNe τ] at hz
  have h1σ : 1 + σ ≠ 0 := by linarith
  have hfun : proxResidual M σ =
      fun w : V ↦ (σ / (1 + σ)) • (Metric.nearestPointProj M w - w) :=
    funext (proxResidual_eq_smul_sub h1σ)
  rw [hfun]
  have hp_diff := Metric.differentiableAt_nearestPointProj_of_isEmbeddedSubmanifold hM
    hComp.isClosed hNe hτ hReach hz_lt
  exact (hp_diff.hasFDerivAt.sub (hasFDerivAt_id z)).const_smul (σ / (1 + σ))

/-- Operator-norm bound `‖fderiv ℝ (proxResidual M σ) z‖ ≤ σ / (1 + σ)` on the half-reach tube
`closedReachTube M (τ / 2)`. -/
theorem opNorm_fderiv_proxResidual_le
    {M : Set V} {k : ℕ} {τ σ : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hComp : IsCompact M) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ Metric.federerReachEdist M) (hσ : 0 < σ)
    {z : V} (hz : z ∈ closedReachTube M (τ / 2)) :
    ‖fderiv ℝ (proxResidual M σ) z‖ ≤ σ / (1 + σ) := by
  have hNe : M.Nonempty := nonempty_of_mem_closedReachTube hz
  have hz_le : Metric.infDist z M ≤ τ / 2 := by
    rwa [closedReachTube_eq_infDist_le hComp hNe (τ / 2)] at hz
  have hz_open : z ∈ openReachTube M τ :=
    closedReachTube_subset_openReachTube_of_lt (half_lt_self hτ) hz
  rw [(hasFDerivAt_proxResidual hM hComp hτ hReach hσ hz_open).fderiv, norm_smul,
    Real.norm_of_nonneg (div_nonneg hσ.le (by linarith))]
  have hsub_le := Metric.opNorm_fderiv_nearestPointProj_sub_id_le_one hM hComp.isClosed hNe hτ
    hReach hz_le
  nlinarith [div_nonneg hσ.le (show 0 ≤ 1 + σ by linarith)]

/-- Local Lipschitz contractivity of the proximal residual on closed reach tubes: for a compact
$C^2$ embedded submanifold `M ⊆ V` with reach `τ > 0`, `σ > 0`, `r ≤ τ / 4`,
`z' ∈ closedReachTube M r`, and `‖z - z'‖ ≤ τ / 4`,
`‖proxResidual M σ z - proxResidual M σ z'‖ ≤ (σ / (1 + σ)) * ‖z - z'‖`. -/
theorem norm_proxResidual_sub_le_of_mem_closedReachTube
    {M : Set V} {k : ℕ} {τ σ r : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hComp : IsCompact M) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ Metric.federerReachEdist M) (hσ : 0 < σ)
    (hr : r ≤ τ / 4)
    {z z' : V} (hz' : z' ∈ closedReachTube M r)
    (hzz' : ‖z - z'‖ ≤ τ / 4) :
    ‖proxResidual M σ z - proxResidual M σ z'‖ ≤ (σ / (1 + σ)) * ‖z - z'‖ := by
  obtain ⟨p, hpM, hzp⟩ := hz'
  have hseg_tube : ∀ w ∈ segment ℝ z' z, w ∈ closedReachTube M (τ / 2) := by
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    have hwz' : a • z' + b • z - z' = b • (z - z') := by
      have ha' : a = 1 - b := by linarith
      rw [ha', sub_smul, one_smul, smul_sub]
      abel
    have hb_le : b ≤ 1 := by linarith
    have hdist_wz' : dist (a • z' + b • z) z' ≤ τ / 4 := by
      rw [dist_eq_norm, hwz', norm_smul, Real.norm_of_nonneg hb]
      calc
        b * ‖z - z'‖ ≤ 1 * (τ / 4) :=
          mul_le_mul hb_le hzz' (norm_nonneg _) zero_le_one
        _ = τ / 4 := one_mul _
    refine ⟨p, hpM, ?_⟩
    calc
      dist (a • z' + b • z) p ≤ dist (a • z' + b • z) z' + dist z' p := dist_triangle _ _ _
      _ ≤ τ / 4 + r := add_le_add hdist_wz' hzp
      _ ≤ τ / 2 := by linarith
  have hdiff_seg : ∀ w ∈ segment ℝ z' z, DifferentiableAt ℝ (proxResidual M σ) w := fun w hw ↦
    (hasFDerivAt_proxResidual hM hComp hτ hReach hσ
      (closedReachTube_subset_openReachTube_of_lt (half_lt_self hτ) (hseg_tube w hw)))
      |>.differentiableAt
  have hbound_seg : ∀ w ∈ segment ℝ z' z, ‖fderiv ℝ (proxResidual M σ) w‖ ≤ σ / (1 + σ) :=
    fun w hw ↦ opNorm_fderiv_proxResidual_le hM hComp hτ hReach hσ (hseg_tube w hw)
  exact (convex_segment z' z).norm_image_sub_le_of_norm_fderiv_le hdiff_seg hbound_seg
    (left_mem_segment ℝ z' z) (right_mem_segment ℝ z' z)

/-- Open-tube contractivity of `proxResidual M σ`: if `z' ∈ openReachTube M r` with `r ≤ τ / 4`
and `‖z - z'‖ ≤ τ / 4`, then
`‖proxResidual M σ z - proxResidual M σ z'‖ ≤ (σ / (1 + σ)) * ‖z - z'‖`. -/
theorem norm_proxResidual_sub_le_of_mem_openReachTube
    {M : Set V} {k : ℕ} {τ σ r : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hComp : IsCompact M) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ Metric.federerReachEdist M) (hσ : 0 < σ)
    (hr : r ≤ τ / 4)
    {z z' : V} (hz' : z' ∈ openReachTube M r)
    (hzz' : ‖z - z'‖ ≤ τ / 4) :
    ‖proxResidual M σ z - proxResidual M σ z'‖ ≤ (σ / (1 + σ)) * ‖z - z'‖ :=
  norm_proxResidual_sub_le_of_mem_closedReachTube hM hComp hτ hReach hσ hr
    (openReachTube_subset_closedReachTube M r hz') hzz'

/-- On every local ball slice `closedReachTube M r ∩ Metric.closedBall z₀ (τ / 8)` (`r ≤ τ / 4`),
`proxResidual M σ` is `(σ / (1 + σ))`-Lipschitz (`LipschitzOnWith`). -/
theorem lipschitzOnWith_proxResidual_inter_closedBall
    {M : Set V} {k : ℕ} {τ σ r : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hComp : IsCompact M) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ Metric.federerReachEdist M) (hσ : 0 < σ)
    (hr : r ≤ τ / 4) (z₀ : V) :
    LipschitzOnWith (Real.toNNReal (σ / (1 + σ))) (proxResidual M σ)
      (closedReachTube M r ∩ Metric.closedBall z₀ (τ / 8)) := by
  have hpos : 0 ≤ σ / (1 + σ) := div_nonneg hσ.le (by linarith)
  rw [lipschitzOnWith_iff_norm_sub_le, Real.coe_toNNReal _ hpos]
  intro z ⟨_, hz_ball⟩ z' ⟨hz'_tube, hz'_ball⟩
  have hzz' : ‖z - z'‖ ≤ τ / 4 := by
    rw [← dist_eq_norm]
    have h1 : dist z z₀ ≤ τ / 8 := Metric.mem_closedBall.mp hz_ball
    have h2 : dist z' z₀ ≤ τ / 8 := Metric.mem_closedBall.mp hz'_ball
    linarith [dist_triangle_right z z' z₀]
  exact norm_proxResidual_sub_le_of_mem_closedReachTube hM hComp hτ hReach hσ hr hz'_tube hzz'

end FiniteDimensionalResidual

end ProximalManifold

/-! ### 4. PGD and HQS Deep Equilibrium Splitting Operators (`eq:pgd-deq`, `eq:hqs-deq`) -/

section SplittingOperators

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Proximal gradient descent (PGD) implicit operator `G_PGD(y, x) = H(y - γ A^*(A y - x))`. -/
noncomputable def pgdImplicitOp [CompleteSpace V] [CompleteSpace W]
    (A : V →L[ℝ] W) (γ : ℝ) (H : V → V) (y : V) (x : W) : V :=
  H (y - γ • A.adjoint (A y - x))

@[simp]
theorem pgdImplicitOp_apply [CompleteSpace V] [CompleteSpace W]
    (A : V →L[ℝ] W) (γ : ℝ) (H : V → V) (y : V) (x : W) :
    pgdImplicitOp A γ H y x = H (y - γ • A.adjoint (A y - x)) :=
  rfl

/-- Quadratic data-consistency objective `(1 / 2) * ‖A y - x‖^2 + (β / 2) * ‖y - z‖^2` minimized
by the linear step of Half-Quadratic Splitting. -/
noncomputable def hqsQuadObj (A : V →L[ℝ] W) (β : ℝ) (x : W) (z y : V) : ℝ :=
  (1 / 2) * ‖A y - x‖ ^ 2 + (β / 2) * ‖y - z‖ ^ 2

/-- Normal-equation operator `A^* A + β I` of the Half-Quadratic Splitting quadratic subproblem.
-/
noncomputable def hqsLinearMap [CompleteSpace V] [CompleteSpace W]
    (A : V →L[ℝ] W) (β : ℝ) : V →L[ℝ] V :=
  A.adjoint.comp A + β • ContinuousLinearMap.id ℝ V

theorem inner_hqsLinearMap_self [CompleteSpace V] [CompleteSpace W]
    (A : V →L[ℝ] W) (β : ℝ) (u : V) :
    ⟪u, hqsLinearMap A β u⟫ = ‖A u‖ ^ 2 + β * ‖u‖ ^ 2 := by
  dsimp [hqsLinearMap]
  rw [add_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem le_inner_hqsLinearMap_self [CompleteSpace V] [CompleteSpace W]
    (A : V →L[ℝ] W) (β : ℝ) (u : V) :
    β * ‖u‖ ^ 2 ≤ ⟪u, hqsLinearMap A β u⟫ := by
  rw [inner_hqsLinearMap_self]
  linarith [sq_nonneg ‖A u‖]

theorem hqsLinearMap_injective [CompleteSpace V] [CompleteSpace W]
    (A : V →L[ℝ] W) {β : ℝ} (hβ : 0 < β) :
    Injective (hqsLinearMap A β) := by
  intro u₁ u₂ hu
  rw [← sub_eq_zero]
  set u := u₁ - u₂
  have hu0 : hqsLinearMap A β u = 0 := by
    dsimp [u]
    rw [map_sub, hu, sub_self]
  have hle := le_inner_hqsLinearMap_self A β u
  rw [hu0, inner_zero_right] at hle
  have hsq : ‖u‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hβ
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- For `β > 0` on a finite-dimensional real inner product space `V`, `A^* A + β I` is a
continuous linear equivalence `V ≃L[ℝ] V`. -/
noncomputable def hqsLinearEquiv [FiniteDimensional ℝ V] [CompleteSpace W]
    (A : V →L[ℝ] W) {β : ℝ} (hβ : 0 < β) : V ≃L[ℝ] V :=
  (LinearEquiv.ofInjectiveEndo (hqsLinearMap A β).toLinearMap
    (hqsLinearMap_injective A hβ)).toContinuousLinearEquiv

@[simp]
theorem hqsLinearEquiv_apply [FiniteDimensional ℝ V] [CompleteSpace W]
    (A : V →L[ℝ] W) {β : ℝ} (hβ : 0 < β) (u : V) :
    hqsLinearEquiv A hβ u = hqsLinearMap A β u :=
  rfl

/-- Closed-form Half-Quadratic Splitting linear step `(A^* A + β I)⁻¹ (A^* x + β z)`. -/
noncomputable def hqsLinearStep [FiniteDimensional ℝ V] [CompleteSpace W]
    (A : V →L[ℝ] W) {β : ℝ} (hβ : 0 < β) (x : W) (z : V) : V :=
  (hqsLinearEquiv A hβ).symm (A.adjoint x + β • z)

/-- Normal-equation identity `(A^* A + β I) (hqsLinearStep A hβ x z) = A^* x + β z`. -/
@[simp]
theorem hqsLinearMap_hqsLinearStep [FiniteDimensional ℝ V] [CompleteSpace W]
    (A : V →L[ℝ] W) {β : ℝ} (hβ : 0 < β) (x : W) (z : V) :
    hqsLinearMap A β (hqsLinearStep A hβ x z) = A.adjoint x + β • z :=
  (hqsLinearEquiv A hβ).apply_symm_apply (A.adjoint x + β • z)

/-- Equivalence between the normal equation `(A^* A + β I) y = A^* x + β z` and
`y = hqsLinearStep A hβ x z`. -/
theorem hqsLinearMap_eq_iff_eq_hqsLinearStep [FiniteDimensional ℝ V] [CompleteSpace W]
    (A : V →L[ℝ] W) {β : ℝ} (hβ : 0 < β) (x : W) (z y : V) :
    hqsLinearMap A β y = A.adjoint x + β • z ↔ y = hqsLinearStep A hβ x z := by
  constructor
  · intro hy
    apply (hqsLinearEquiv A hβ).injective
    rw [hqsLinearEquiv_apply, hy]
    exact (hqsLinearMap_hqsLinearStep A hβ x z).symm
  · rintro rfl
    exact hqsLinearMap_hqsLinearStep A hβ x z

/-- Exact quadratic expansion of `hqsQuadObj A β x z` around `hqsLinearStep A hβ x z`. -/
theorem hqsQuadObj_sub_hqsLinearStep [FiniteDimensional ℝ V] [CompleteSpace W]
    (A : V →L[ℝ] W) {β : ℝ} (hβ : 0 < β) (x : W) (z y : V) :
    hqsQuadObj A β x z y - hqsQuadObj A β x z (hqsLinearStep A hβ x z) =
      (1 / 2) * ‖A (y - hqsLinearStep A hβ x z)‖ ^ 2 +
        (β / 2) * ‖y - hqsLinearStep A hβ x z‖ ^ 2 := by
  set yStar := hqsLinearStep A hβ x z
  set u := y - yStar
  have hnorm_eq : A.adjoint (A yStar - x) + β • (yStar - z) = 0 := by
    have hnormal := hqsLinearMap_hqsLinearStep A hβ x z
    dsimp [hqsLinearMap] at hnormal
    rw [add_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply] at hnormal
    rw [map_sub, smul_sub]
    calc
      A.adjoint (A yStar) - A.adjoint x + (β • yStar - β • z)
          = (A.adjoint (A yStar) + β • yStar) - (A.adjoint x + β • z) := by abel
      _ = 0 := sub_eq_zero.mpr hnormal
  have hAy : A y - x = A u + (A yStar - x) := by
    dsimp [u]
    rw [map_sub]
    abel
  have hyz : y - z = u + (yStar - z) := by dsimp [u]; abel
  have hcross : ⟪A u, A yStar - x⟫ + β * ⟪u, yStar - z⟫ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← inner_smul_right, ← inner_add_right,
      hnorm_eq, inner_zero_right]
  dsimp [hqsQuadObj]
  rw [hAy, hyz, norm_add_sq_real, norm_add_sq_real]
  linarith [hcross]

/-- For `β > 0`, `hqsLinearStep A hβ x z` is the **unique** global minimizer of
`y ↦ hqsQuadObj A β x z y`, characterized equivalently by `(A^* A + β I) y = A^* x + β z`. -/
theorem hqsLinearStep_isUniqueMin [FiniteDimensional ℝ V] [CompleteSpace W]
    (A : V →L[ℝ] W) {β : ℝ} (hβ : 0 < β) (x : W) (z : V) :
    (∀ y : V, hqsQuadObj A β x z (hqsLinearStep A hβ x z) ≤ hqsQuadObj A β x z y) ∧
      (∀ y : V, y ≠ hqsLinearStep A hβ x z →
        hqsQuadObj A β x z (hqsLinearStep A hβ x z) < hqsQuadObj A β x z y) ∧
      ∀ y : V,
        (∀ w : V, hqsQuadObj A β x z y ≤ hqsQuadObj A β x z w) ↔
          hqsLinearMap A β y = A.adjoint x + β • z := by
  have hle : ∀ y : V, hqsQuadObj A β x z (hqsLinearStep A hβ x z) ≤ hqsQuadObj A β x z y := by
    intro y
    have hexp := hqsQuadObj_sub_hqsLinearStep A hβ x z y
    nlinarith [sq_nonneg ‖A (y - hqsLinearStep A hβ x z)‖,
      sq_nonneg ‖y - hqsLinearStep A hβ x z‖]
  have hlt : ∀ y : V, y ≠ hqsLinearStep A hβ x z →
      hqsQuadObj A β x z (hqsLinearStep A hβ x z) < hqsQuadObj A β x z y := by
    intro y hne
    have hexp := hqsQuadObj_sub_hqsLinearStep A hβ x z y
    have hpos : 0 < ‖y - hqsLinearStep A hβ x z‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    nlinarith [sq_nonneg ‖A (y - hqsLinearStep A hβ x z)‖, mul_pos hβ hpos]
  refine ⟨hle, hlt, fun y ↦ ?_⟩
  rw [hqsLinearMap_eq_iff_eq_hqsLinearStep A hβ x z y]
  constructor
  · intro hmin
    by_contra hne
    exact (hlt y hne).not_ge (hmin (hqsLinearStep A hβ x z))
  · rintro rfl
    exact hle

/-- Half-Quadratic Splitting (HQS) implicit operator
`G_HQS(z, x) = H((A^* A + β I)⁻¹ (A^* x + β z))`. -/
noncomputable def hqsImplicitOp [FiniteDimensional ℝ V] [CompleteSpace W]
    (A : V →L[ℝ] W) {β : ℝ} (hβ : 0 < β) (H : V → V) (z : V) (x : W) : V :=
  H (hqsLinearStep A hβ x z)

@[simp]
theorem hqsImplicitOp_apply [FiniteDimensional ℝ V] [CompleteSpace W]
    (A : V →L[ℝ] W) {β : ℝ} (hβ : 0 < β) (H : V → V) (z : V) (x : W) :
    hqsImplicitOp A hβ H z x = H (hqsLinearStep A hβ x z) :=
  rfl

end SplittingOperators

end Papers.arxiv_2510_03638
