module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Sayantan Choudhury, Nicolas
   Loizou, "Multiplayer Federated Learning: Reaching Equilibrium with Less Communication",
   arXiv:2501.08263 (v1), https://arxiv.org/abs/2501.08263. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Definitions, Equilibrium, Assumptions, and Parameters for MpFL

This module formalizes the Multiplayer Federated Learning (MpFL) $n$-player game setup on the
canonical `L²` product space `PiLp 2 E`, the equilibrium predicate bridged to
`GameTheory.IsNashEquilibrium`, the standing deterministic assumptions `(CVX)`, `(SM)`, `(QSM)`,
and `(SCO)`, and derived parameters (`Lmax`, `kappa`, `qParam`, `zeta`) from Yoon–Choudhury–Loizou
(`arXiv:2501.08263v2`).

## Main declarations

- `Papers.arxiv_2501_08263.updatePlayer`: unilateral player-coordinate replacement on
  `PiLp 2 E`.
- `Papers.arxiv_2501_08263.MpFLGame`, `Papers.arxiv_2501_08263.jointGrad`: $n$-player
  objectives, playerwise gradients, and joint gradient operator $\mathbb{F}$.
- `Papers.arxiv_2501_08263.IsEquilibrium`,
  `Papers.arxiv_2501_08263.isEquilibrium_iff_isNashEquilibrium`,
  `Papers.arxiv_2501_08263.IsUniqueEquilibrium`: MpFL equilibrium and Nash equilibrium bridge.
- `Papers.arxiv_2501_08263.HasCVX`, `Papers.arxiv_2501_08263.HasSM`,
  `Papers.arxiv_2501_08263.HasQSM`, `Papers.arxiv_2501_08263.HasSCO`: game and operator
  assumptions `(CVX)`, `(SM)`, `(QSM)`, `(SCO)`.
- `Papers.arxiv_2501_08263.Lmax`, `Papers.arxiv_2501_08263.kappa`,
  `Papers.arxiv_2501_08263.qParam`, `Papers.arxiv_2501_08263.zeta`: algorithm and rate
  parameters.
-/

public section

open scoped InnerProductSpace
open PaperLib.Optimization.FirstOrder

namespace Papers.arxiv_2501_08263

section JointProductSpace

variable {ι : Type*} {E : ι → Type*}

/-- Unilateral player replacement `(y; x⁻¹)` on the `L²` joint strategy space `PiLp 2 E`,
replacing coordinate `i` of `x` with `y` and keeping all other players' coordinates fixed. -/
@[expose] def updatePlayer [DecidableEq ι] (x : PiLp 2 E) (i : ι) (y : E i) : PiLp 2 E :=
  WithLp.toLp 2 (Function.update x.ofLp i y)

/-- Definitional formula for `updatePlayer`. -/
theorem updatePlayer_def [DecidableEq ι] (x : PiLp 2 E) (i : ι) (y : E i) :
    updatePlayer x i y = WithLp.toLp 2 (Function.update x.ofLp i y) :=
  rfl

/-- Coordinate evaluation of `updatePlayer`. -/
@[simp]
theorem updatePlayer_apply [DecidableEq ι] (x : PiLp 2 E) (i j : ι) (y : E i) :
    (updatePlayer x i y).ofLp j = Function.update x.ofLp i y j :=
  rfl

/-- Updating player `i` to `y` returns `y` at coordinate `i`. -/
theorem updatePlayer_self [DecidableEq ι] (x : PiLp 2 E) (i : ι) (y : E i) :
    (updatePlayer x i y).ofLp i = y := by
  simp

/-- Updating player `i` leaves coordinates `j ≠ i` unchanged. -/
theorem updatePlayer_of_ne [DecidableEq ι] (x : PiLp 2 E) {i j : ι} (h : j ≠ i) (y : E i) :
    (updatePlayer x i y).ofLp j = x.ofLp j := by
  simp [Function.update_of_ne h]

/-- Updating player `i` to its existing coordinate `x.ofLp i` leaves `x` unchanged. -/
@[simp]
theorem updatePlayer_eq_self [DecidableEq ι] (x : PiLp 2 E) (i : ι) :
    updatePlayer x i (x.ofLp i) = x := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Nested unilateral updates on the same player `i` overwrite the earlier value. -/
@[simp]
theorem updatePlayer_idem [DecidableEq ι] (x : PiLp 2 E) (i : ι) (y z : E i) :
    updatePlayer (updatePlayer x i y) i z = updatePlayer x i z := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Continuity of `y ↦ updatePlayer x i y` on a normed fiber product. -/
theorem continuous_updatePlayer [DecidableEq ι] [∀ j, TopologicalSpace (E j)]
    (x : PiLp 2 E) (i : ι) : Continuous (updatePlayer x i) := by
  refine (PiLp.continuous_toLp 2 E).comp (continuous_pi fun j ↦ ?_)
  by_cases h : j = i
  · subst h
    simp only [Function.update_self]
    exact continuous_id
  · simp only [Function.update_of_ne h]
    exact continuous_const

/-- Continuity of the two-argument playerwise update `(x, y) ↦ updatePlayer x i y`. -/
theorem continuous_updatePlayer_prod [DecidableEq ι] [∀ j, TopologicalSpace (E j)] (i : ι) :
    Continuous (fun p : PiLp 2 E × E i ↦ updatePlayer p.1 i p.2) := by
  refine (PiLp.continuous_toLp 2 E).comp (continuous_pi fun j ↦ ?_)
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    exact continuous_snd
  · simp only [Function.update_of_ne hj]
    exact (PiLp.continuous_apply 2 E j).comp continuous_fst

private lemma piLp_norm_sq_eq_sum [Fintype ι] [∀ i, SeminormedAddCommGroup (E i)] (x : PiLp 2 E) :
    ‖x‖ ^ 2 = ∑ i : ι, ‖x.ofLp i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 E x

private lemma piLp_inner_eq_sum [Fintype ι] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] (x y : PiLp 2 E) :
    ⟪x, y⟫_ℝ = ∑ i : ι, ⟪x.ofLp i, y.ofLp i⟫_ℝ := by
  simpa [RCLike.inner_apply, mul_comm] using PiLp.inner_apply (𝕜 := ℝ) x y

/-- Distance norm between `updatePlayer x i y` and `x` equals the coordinate distance
`‖y - x.ofLp i‖`. -/
@[simp]
theorem norm_updatePlayer_sub_self [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] (x : PiLp 2 E) (i : ι) (y : E i) :
    ‖updatePlayer x i y - x‖ = ‖y - x.ofLp i‖ := by
  have hsq : ‖updatePlayer x i y - x‖ ^ 2 = ‖y - x.ofLp i‖ ^ 2 := by
    rw [piLp_norm_sq_eq_sum]
    have hsum : ∑ j : ι, ‖(updatePlayer x i y - x).ofLp j‖ ^ 2 =
        ∑ j : ι, if j = i then ‖y - x.ofLp i‖ ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hsum, Finset.sum_ite_eq']
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end JointProductSpace

section MpFLSetup

variable {ι : Type*} {E : ι → Type*}

/-- An $n$-player Multiplayer Federated Learning (MpFL) game over finite player index type `ι`
with per-player Hilbert action spaces `E i`, consisting of player cost objectives `f i` and
partial gradients `grad i` with respect to player `i`'s own coordinate (`1_arxiv.tex:222-260`). -/
structure MpFLGame (ι : Type*) (E : ι → Type*) where
  /-- Player `i`'s cost function `f_i(x^1, ..., x^n)` minimized in `x^i`. -/
  f : ι → PiLp 2 E → ℝ
  /-- Partial gradient `∇_{x^i} f_i(x^i; x^{-i})` with respect to player `i`'s action. -/
  grad : (i : ι) → PiLp 2 E → E i

/-- Joint gradient operator `𝔽(x) = (∇_{x^1} f_1(x), ..., ∇_{x^n} f_n(x))` on `PiLp 2 E`
(`1_arxiv.tex:387`). -/
@[expose] def jointGrad (G : MpFLGame ι E) (x : PiLp 2 E) : PiLp 2 E :=
  WithLp.toLp 2 fun i ↦ G.grad i x

/-- Definitional formula for `jointGrad`. -/
theorem jointGrad_def (G : MpFLGame ι E) (x : PiLp 2 E) :
    jointGrad G x = WithLp.toLp 2 fun i ↦ G.grad i x :=
  rfl

/-- Coordinate evaluation of `jointGrad`. -/
@[simp]
theorem jointGrad_apply (G : MpFLGame ι E) (x : PiLp 2 E) (i : ι) :
    (jointGrad G x).ofLp i = G.grad i x :=
  rfl

/-- Equilibrium condition `\eqref{eqn:equilibrium}` (`1_arxiv.tex:227-232`): `xStar` is an
equilibrium for player costs `f` if no player `i` can strictly decrease `f i` by a unilateral
deviation `y : E i`. -/
@[expose] def IsEquilibrium [DecidableEq ι] (f : ι → PiLp 2 E → ℝ) (xStar : PiLp 2 E) : Prop :=
  ∀ (i : ι) (y : E i), f i xStar ≤ f i (updatePlayer xStar i y)

/-- Definitional formula for `IsEquilibrium`. -/
theorem isEquilibrium_def [DecidableEq ι] (f : ι → PiLp 2 E → ℝ) (xStar : PiLp 2 E) :
    IsEquilibrium f xStar = (∀ (i : ι) (y : E i), f i xStar ≤ f i (updatePlayer xStar i y)) :=
  rfl

/-- Equivalence characterization of `IsEquilibrium`. -/
@[simp]
theorem isEquilibrium_iff [DecidableEq ι] {f : ι → PiLp 2 E → ℝ} {xStar : PiLp 2 E} :
    IsEquilibrium f xStar ↔ ∀ (i : ι) (y : E i), f i xStar ≤ f i (updatePlayer xStar i y) :=
  Iff.rfl

/-- Bridge between cost-minimization `IsEquilibrium` and `GameTheory.IsNashEquilibrium` for the
negated utility profile `u i z := -f i (WithLp.toLp 2 z)`. -/
theorem isEquilibrium_iff_isNashEquilibrium [DecidableEq ι] {f : ι → PiLp 2 E → ℝ}
    {xStar : PiLp 2 E} :
    IsEquilibrium f xStar ↔
      GameTheory.IsNashEquilibrium (fun i (z : ∀ j, E j) ↦ -f i (WithLp.toLp 2 z))
        xStar.ofLp := by
  simp only [isEquilibrium_iff, GameTheory.isNashEquilibrium_iff, neg_le_neg_iff,
    WithLp.toLp_ofLp, updatePlayer_def]

/-- Unique equilibrium predicate: `xStar` is an equilibrium and every equilibrium coincides with
`xStar`. -/
@[expose] def IsUniqueEquilibrium [DecidableEq ι] (f : ι → PiLp 2 E → ℝ)
    (xStar : PiLp 2 E) : Prop :=
  IsEquilibrium f xStar ∧ ∀ x : PiLp 2 E, IsEquilibrium f x → x = xStar

/-- Definitional formula for `IsUniqueEquilibrium`. -/
theorem isUniqueEquilibrium_def [DecidableEq ι] (f : ι → PiLp 2 E → ℝ) (xStar : PiLp 2 E) :
    IsUniqueEquilibrium f xStar =
      (IsEquilibrium f xStar ∧ ∀ x : PiLp 2 E, IsEquilibrium f x → x = xStar) :=
  rfl

/-- Characterization of `IsUniqueEquilibrium`. -/
@[simp]
theorem isUniqueEquilibrium_iff [DecidableEq ι] {f : ι → PiLp 2 E → ℝ} {xStar : PiLp 2 E} :
    IsUniqueEquilibrium f xStar ↔
      IsEquilibrium f xStar ∧ ∀ x : PiLp 2 E, IsEquilibrium f x → x = xStar :=
  Iff.rfl

section ConvexSmooth

variable [DecidableEq ι] [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Assumption **(CVX)** (`assumption:convexity`, `1_arxiv.tex:262-269`): for each player `i`
and fixed other-player strategies `x`, the local slice `y ↦ G.f i (updatePlayer x i y)` is
convex on `Set.univ` and differentiable everywhere with gradient `G.grad i (updatePlayer x i y)`. -/
@[expose] def HasCVX [∀ i, CompleteSpace (E i)] (G : MpFLGame ι E) : Prop :=
  ∀ (i : ι) (x : PiLp 2 E),
    ConvexOn ℝ Set.univ (fun y ↦ G.f i (updatePlayer x i y)) ∧
      ∀ y : E i, HasGradientAt (fun z ↦ G.f i (updatePlayer x i z))
        (G.grad i (updatePlayer x i y)) y

/-- Definitional formula for `HasCVX`. -/
theorem hasCVX_def [∀ i, CompleteSpace (E i)] (G : MpFLGame ι E) :
    HasCVX G =
      (∀ (i : ι) (x : PiLp 2 E),
        ConvexOn ℝ Set.univ (fun y ↦ G.f i (updatePlayer x i y)) ∧
          ∀ y : E i, HasGradientAt (fun z ↦ G.f i (updatePlayer x i z))
            (G.grad i (updatePlayer x i y)) y) :=
  rfl

/-- Characterization of `HasCVX`. -/
@[simp]
theorem hasCVX_iff [∀ i, CompleteSpace (E i)] {G : MpFLGame ι E} :
    HasCVX G ↔
      ∀ (i : ι) (x : PiLp 2 E),
        ConvexOn ℝ Set.univ (fun y ↦ G.f i (updatePlayer x i y)) ∧
          ∀ y : E i, HasGradientAt (fun z ↦ G.f i (updatePlayer x i z))
            (G.grad i (updatePlayer x i y)) y :=
  Iff.rfl

/-- First-order tangent inequality derived from `(CVX)` (`1_arxiv.tex:267`). -/
theorem HasCVX.tangent_le [∀ i, CompleteSpace (E i)] {G : MpFLGame ι E} (hcvx : HasCVX G)
    (i : ι) (x : PiLp 2 E) (y z : E i) :
    G.f i (updatePlayer x i y) + ⟪G.grad i (updatePlayer x i y), z - y⟫_ℝ ≤
      G.f i (updatePlayer x i z) := by
  rcases hcvx i x with ⟨hconv, hgrad⟩
  exact (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun u _ ↦ hgrad u)).mp hconv y (Set.mem_univ y) z (Set.mem_univ z)

/-- Monotonicity of partial gradients derived from `(CVX)`. -/
theorem HasCVX.inner_sub_nonneg [∀ i, CompleteSpace (E i)] {G : MpFLGame ι E} (hcvx : HasCVX G)
    (i : ι) (x : PiLp 2 E) (y z : E i) :
    0 ≤ ⟪G.grad i (updatePlayer x i z) - G.grad i (updatePlayer x i y), z - y⟫_ℝ := by
  rcases hcvx i x with ⟨hconv, hgrad⟩
  exact (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    (fun u _ ↦ hgrad u)).mp hconv y (Set.mem_univ y) z (Set.mem_univ z)

/-- Assumption **(SM)** (`assumption:smoothness`, `1_arxiv.tex:272-279`): for each player `i`,
`0 ≤ L i`, and for any `x`, the local slice `y ↦ G.f i (updatePlayer x i y)` has `(L i)`-Lipschitz
gradient `y ↦ G.grad i (updatePlayer x i y)`. -/
@[expose] def HasSM (G : MpFLGame ι E) (L : ι → ℝ) : Prop :=
  ∀ i : ι, 0 ≤ L i ∧
    ∀ x : PiLp 2 E, TauCeti.HasLipschitzGrad (L i)
      (fun y ↦ G.f i (updatePlayer x i y)) (fun y ↦ G.grad i (updatePlayer x i y))

/-- Definitional formula for `HasSM`. -/
theorem hasSM_def (G : MpFLGame ι E) (L : ι → ℝ) :
    HasSM G L =
      (∀ i : ι, 0 ≤ L i ∧
        ∀ x : PiLp 2 E, TauCeti.HasLipschitzGrad (L i)
          (fun y ↦ G.f i (updatePlayer x i y)) (fun y ↦ G.grad i (updatePlayer x i y))) :=
  rfl

/-- Characterization of `HasSM`. -/
@[simp]
theorem hasSM_iff {G : MpFLGame ι E} {L : ι → ℝ} :
    HasSM G L ↔
      ∀ i : ι, 0 ≤ L i ∧
        ∀ x : PiLp 2 E, TauCeti.HasLipschitzGrad (L i)
          (fun y ↦ G.f i (updatePlayer x i y)) (fun y ↦ G.grad i (updatePlayer x i y)) :=
  Iff.rfl

/-- Nonnegativity of `L i` under `(SM)`. -/
theorem HasSM.nonneg {G : MpFLGame ι E} {L : ι → ℝ} (hsm : HasSM G L) (i : ι) : 0 ≤ L i :=
  (hsm i).1

/-- Lipschitz gradient inequality along slice `i` under `(SM)` (`1_arxiv.tex:277`). -/
theorem HasSM.lipschitz {G : MpFLGame ι E} {L : ι → ℝ} (hsm : HasSM G L) (i : ι)
    (x : PiLp 2 E) (y z : E i) :
    ‖G.grad i (updatePlayer x i y) - G.grad i (updatePlayer x i z)‖ ≤ L i * ‖y - z‖ :=
  ((hsm i).2 x).lipschitz y z

/-- Differentiability (`HasGradientAt`) along slice `i` under `(SM)`. -/
theorem HasSM.hasGradientAt [∀ i, CompleteSpace (E i)] {G : MpFLGame ι E} {L : ι → ℝ}
    (hsm : HasSM G L) (i : ι) (x : PiLp 2 E) (y : E i) :
    HasGradientAt (fun z ↦ G.f i (updatePlayer x i z)) (G.grad i (updatePlayer x i y)) y :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr (((hsm i).2 x).hasFDerivAt y)

/-- Baillon–Haddad cocoercivity along slice `i` under `(CVX)` and `(SM)` (`1_arxiv.tex:932-935`):
`‖∇ f_i(y; x⁻¹) - ∇ f_i(z; x⁻¹)‖² ≤ L_i * ⟪∇ f_i(y; x⁻¹) - ∇ f_i(z; x⁻¹), y - z⟫`. -/
theorem baillon_haddad_slice [∀ i, CompleteSpace (E i)] {G : MpFLGame ι E} {L : ι → ℝ}
    (hcvx : HasCVX G) (hsm : HasSM G L) (i : ι) (x : PiLp 2 E) (y z : E i) :
    ‖G.grad i (updatePlayer x i y) - G.grad i (updatePlayer x i z)‖ ^ 2 ≤
      L i * ⟪G.grad i (updatePlayer x i y) - G.grad i (updatePlayer x i z), y - z⟫_ℝ := by
  let Lnn : NNReal := ⟨L i, hsm.nonneg i⟩
  have hLnn : (Lnn : ℝ) = L i := NNReal.coe_mk _ _
  have hlip : LipschitzWith Lnn (fun u : E i ↦ G.grad i (updatePlayer x i u)) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      simp_rw [dist_eq_norm, hLnn]
      exact hsm.lipschitz i x u v
  have hbh := baillon_haddad_of_hasGradientAt (hcvx i x).1 (hcvx i x).2 hlip z y
  rwa [hLnn] at hbh

/-- `IsCocoercive` slice form when `0 < L i` under `(CVX)` and `(SM)`. -/
theorem isCocoercive_slice [∀ i, CompleteSpace (E i)] {G : MpFLGame ι E} {L : ι → ℝ}
    (hcvx : HasCVX G) (hsm : HasSM G L) (i : ι) (hLi : 0 < L i) (x : PiLp 2 E) :
    IsCocoercive (1 / L i) (fun u : E i ↦ G.grad i (updatePlayer x i u)) := by
  rw [isCocoercive_iff]
  intro y z
  rw [one_div, inv_mul_le_iff₀ hLi]
  exact baillon_haddad_slice hcvx hsm i x y z

end ConvexSmooth

section JointAssumptions

variable [Fintype ι] [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Assumption **(QSM)** (`assumption:quasi-strong-monotonicity`, `1_arxiv.tex:390-393`):
`xStar` is the unique equilibrium of `G.f`, `jointGrad G xStar = 0`, and `0 < μ` satisfies
`μ * ‖x - xStar‖² ≤ ⟪jointGrad G x, x - xStar⟫` for all `x`. -/
@[expose] def HasQSM [DecidableEq ι] (G : MpFLGame ι E) (xStar : PiLp 2 E) (μ : ℝ) : Prop :=
  IsUniqueEquilibrium G.f xStar ∧ jointGrad G xStar = 0 ∧ 0 < μ ∧
    ∀ x : PiLp 2 E, μ * ‖x - xStar‖ ^ 2 ≤ ⟪jointGrad G x, x - xStar⟫_ℝ

/-- Definitional formula for `HasQSM`. -/
theorem hasQSM_def [DecidableEq ι] (G : MpFLGame ι E) (xStar : PiLp 2 E) (μ : ℝ) :
    HasQSM G xStar μ =
      (IsUniqueEquilibrium G.f xStar ∧ jointGrad G xStar = 0 ∧ 0 < μ ∧
        ∀ x : PiLp 2 E, μ * ‖x - xStar‖ ^ 2 ≤ ⟪jointGrad G x, x - xStar⟫_ℝ) :=
  rfl

/-- Characterization of `HasQSM`. -/
@[simp]
theorem hasQSM_iff [DecidableEq ι] {G : MpFLGame ι E} {xStar : PiLp 2 E} {μ : ℝ} :
    HasQSM G xStar μ ↔
      IsUniqueEquilibrium G.f xStar ∧ jointGrad G xStar = 0 ∧ 0 < μ ∧
        ∀ x : PiLp 2 E, μ * ‖x - xStar‖ ^ 2 ≤ ⟪jointGrad G x, x - xStar⟫_ℝ :=
  Iff.rfl

/-- Strict positivity of `μ` under `(QSM)`. -/
theorem HasQSM.pos [DecidableEq ι] {G : MpFLGame ι E} {xStar : PiLp 2 E} {μ : ℝ}
    (hqsm : HasQSM G xStar μ) : 0 < μ :=
  hqsm.2.2.1

/-- Joint gradient vanishing at `xStar` under `(QSM)`. -/
theorem HasQSM.grad_eq_zero [DecidableEq ι] {G : MpFLGame ι E} {xStar : PiLp 2 E} {μ : ℝ}
    (hqsm : HasQSM G xStar μ) : jointGrad G xStar = 0 :=
  hqsm.2.1

/-- Coordinate gradient vanishing at `xStar` under `(QSM)`. -/
theorem HasQSM.grad_apply_eq_zero [DecidableEq ι] {G : MpFLGame ι E} {xStar : PiLp 2 E} {μ : ℝ}
    (hqsm : HasQSM G xStar μ) (i : ι) : G.grad i xStar = 0 := by
  have h := congr_arg (fun v : PiLp 2 E ↦ v.ofLp i) hqsm.grad_eq_zero
  simpa using h

/-- Quasi-strong monotonicity inequality `μ * ‖x - xStar‖² ≤ ⟪jointGrad G x, x - xStar⟫`. -/
theorem HasQSM.inner_ge [DecidableEq ι] {G : MpFLGame ι E} {xStar : PiLp 2 E} {μ : ℝ}
    (hqsm : HasQSM G xStar μ) (x : PiLp 2 E) :
    μ * ‖x - xStar‖ ^ 2 ≤ ⟪jointGrad G x, x - xStar⟫_ℝ :=
  hqsm.2.2.2 x

/-- Assumption **(SCO)** (`assumption:star-cocoercivity`, `1_arxiv.tex:404-407`): `0 < ℓ` and
`(1 / ℓ) * ‖jointGrad G x‖² ≤ ⟪jointGrad G x, x - xStar⟫` for all `x`. -/
@[expose] def HasSCO (G : MpFLGame ι E) (xStar : PiLp 2 E) (ℓ : ℝ) : Prop :=
  0 < ℓ ∧ ∀ x : PiLp 2 E, (1 / ℓ) * ‖jointGrad G x‖ ^ 2 ≤ ⟪jointGrad G x, x - xStar⟫_ℝ

/-- Definitional formula for `HasSCO`. -/
theorem hasSCO_def (G : MpFLGame ι E) (xStar : PiLp 2 E) (ℓ : ℝ) :
    HasSCO G xStar ℓ =
      (0 < ℓ ∧ ∀ x : PiLp 2 E, (1 / ℓ) * ‖jointGrad G x‖ ^ 2 ≤ ⟪jointGrad G x, x - xStar⟫_ℝ) :=
  rfl

/-- Characterization of `HasSCO`. -/
@[simp]
theorem hasSCO_iff {G : MpFLGame ι E} {xStar : PiLp 2 E} {ℓ : ℝ} :
    HasSCO G xStar ℓ ↔
      0 < ℓ ∧ ∀ x : PiLp 2 E, (1 / ℓ) * ‖jointGrad G x‖ ^ 2 ≤ ⟪jointGrad G x, x - xStar⟫_ℝ :=
  Iff.rfl

/-- Strict positivity of `ℓ` under `(SCO)`. -/
theorem HasSCO.pos {G : MpFLGame ι E} {xStar : PiLp 2 E} {ℓ : ℝ} (hsco : HasSCO G xStar ℓ) :
    0 < ℓ :=
  hsco.1

/-- Star-cocoercivity inequality `‖jointGrad G x‖² ≤ ℓ * ⟪jointGrad G x, x - xStar⟫`. -/
theorem HasSCO.norm_sq_le {G : MpFLGame ι E} {xStar : PiLp 2 E} {ℓ : ℝ}
    (hsco : HasSCO G xStar ℓ) (x : PiLp 2 E) :
    ‖jointGrad G x‖ ^ 2 ≤ ℓ * ⟪jointGrad G x, x - xStar⟫_ℝ := by
  have h := mul_le_mul_of_nonneg_left (hsco.2 x) hsco.pos.le
  simpa [one_div, ← mul_assoc, hsco.pos.ne'] using h

/-- Lower norm bound `μ * ‖x - xStar‖ ≤ ‖jointGrad G x‖` from `(QSM)` (`1_arxiv.tex:411`). -/
theorem norm_jointGrad_ge_of_hasQSM [DecidableEq ι] {G : MpFLGame ι E} {xStar : PiLp 2 E} {μ : ℝ}
    (hqsm : HasQSM G xStar μ) (x : PiLp 2 E) :
    μ * ‖x - xStar‖ ≤ ‖jointGrad G x‖ := by
  by_cases hx : x = xStar
  · subst hx
    simp [hqsm.grad_eq_zero]
  · have hpos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    have hcs : μ * ‖x - xStar‖ ^ 2 ≤ ‖jointGrad G x‖ * ‖x - xStar‖ :=
      (hqsm.inner_ge x).trans (real_inner_le_norm (jointGrad G x) (x - xStar))
    exact le_of_mul_le_mul_right (by nlinarith) hpos

/-- Upper norm bound `‖jointGrad G x‖ ≤ ℓ * ‖x - xStar‖` from `(SCO)` (`1_arxiv.tex:411`). -/
theorem norm_jointGrad_le_of_hasSCO {G : MpFLGame ι E} {xStar : PiLp 2 E} {ℓ : ℝ}
    (hsco : HasSCO G xStar ℓ) (x : PiLp 2 E) :
    ‖jointGrad G x‖ ≤ ℓ * ‖x - xStar‖ := by
  by_cases hFx : jointGrad G x = 0
  · rw [hFx, norm_zero]
    exact mul_nonneg hsco.pos.le (norm_nonneg _)
  · have hpos : 0 < ‖jointGrad G x‖ := norm_pos_iff.mpr hFx
    have hcs : ‖jointGrad G x‖ ^ 2 ≤ ℓ * (‖jointGrad G x‖ * ‖x - xStar‖) :=
      (hsco.norm_sq_le x).trans (mul_le_mul_of_nonneg_left
        (real_inner_le_norm (jointGrad G x) (x - xStar)) hsco.pos.le)
    exact le_of_mul_le_mul_right (by nlinarith) hpos

/-- Coordinate gradient norm bound `‖G.grad i x‖ ≤ ℓ * ‖x - xStar‖` under `(SCO)`. -/
theorem norm_grad_le_of_hasSCO {G : MpFLGame ι E} {xStar : PiLp 2 E} {ℓ : ℝ}
    (hsco : HasSCO G xStar ℓ) (i : ι) (x : PiLp 2 E) :
    ‖G.grad i x‖ ≤ ℓ * ‖x - xStar‖ := by
  have h1 : ‖G.grad i x‖ ≤ ‖jointGrad G x‖ := by
    have hsq : ‖G.grad i x‖ ^ 2 ≤ ‖jointGrad G x‖ ^ 2 := by
      rw [piLp_norm_sq_eq_sum]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(jointGrad G x).ofLp j‖)
        (Finset.mem_univ i)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  exact h1.trans (norm_jointGrad_le_of_hasSCO hsco x)

/-- Ordering `μ ≤ ℓ` on a nontrivial joint space under `(QSM)` and `(SCO)` (`1_arxiv.tex:412`). -/
theorem mu_le_ell_of_hasQSM_hasSCO [DecidableEq ι] [Nontrivial (PiLp 2 E)] {G : MpFLGame ι E}
    {xStar : PiLp 2 E} {μ ℓ : ℝ} (hqsm : HasQSM G xStar μ) (hsco : HasSCO G xStar ℓ) :
    μ ≤ ℓ := by
  obtain ⟨x, hx⟩ := exists_ne xStar
  have hpos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hle : μ * ‖x - xStar‖ ≤ ℓ * ‖x - xStar‖ :=
    (norm_jointGrad_ge_of_hasQSM hqsm x).trans (norm_jointGrad_le_of_hasSCO hsco x)
  exact le_of_mul_le_mul_right hle hpos

end JointAssumptions

end MpFLSetup

section Parameters

variable {ι : Type*}

/-- Maximum local smoothness constant `L_max = max {L_1, ..., L_n}` clamped below at `0`
(`1_arxiv.tex:426`). -/
@[expose] def Lmax [Fintype ι] (L : ι → ℝ) : ℝ :=
  Finset.univ.fold max 0 L

/-- Definitional formula for `Lmax`. -/
theorem lmax_def [Fintype ι] (L : ι → ℝ) :
    Lmax L = Finset.univ.fold max 0 L :=
  rfl

/-- `Lmax L` is always nonnegative. -/
theorem lmax_nonneg [Fintype ι] (L : ι → ℝ) : 0 ≤ Lmax L := by
  classical
  change 0 ≤ Finset.univ.fold max 0 L
  refine Finset.induction_on (Finset.univ : Finset ι) (by simp) fun a s _ ih ↦ ?_
  rw [Finset.fold_insert_idem]
  exact le_max_of_le_right ih

/-- Every coordinate smoothness parameter `L i` is bounded above by `Lmax L`. -/
theorem le_lmax [Fintype ι] (L : ι → ℝ) (i : ι) : L i ≤ Lmax L := by
  classical
  change L i ≤ Finset.univ.fold max 0 L
  have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
  generalize (Finset.univ : Finset ι) = s at hi ⊢
  induction s using Finset.induction_on with
  | empty => simp at hi
  | insert a t ha ih =>
    rw [Finset.fold_insert_idem]
    rcases Finset.mem_insert.mp hi with rfl | ht
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih ht)

/-- `Lmax L ≤ b` for `0 ≤ b` iff `∀ i, L i ≤ b`. -/
theorem lmax_le_iff [Fintype ι] {L : ι → ℝ} {b : ℝ} (hb : 0 ≤ b) :
    Lmax L ≤ b ↔ ∀ i : ι, L i ≤ b := by
  classical
  refine ⟨fun h i ↦ (le_lmax L i).trans h, fun h ↦ ?_⟩
  change Finset.univ.fold max 0 L ≤ b
  refine Finset.induction_on (Finset.univ : Finset ι) (by simpa using hb) fun a s _ ih ↦ ?_
  rw [Finset.fold_insert_idem]
  exact max_le (h a) ih

/-- Condition number `κ = ℓ / μ` (`1_arxiv.tex:413`). -/
@[expose] noncomputable def kappa (μ ℓ : ℝ) : ℝ := ℓ / μ

/-- Definitional formula for `kappa`. -/
theorem kappa_def (μ ℓ : ℝ) : kappa μ ℓ = ℓ / μ := rfl

/-- When `0 < μ ≤ ℓ`, `1 ≤ kappa μ ℓ` (`1_arxiv.tex:413`). -/
theorem one_le_kappa {μ ℓ : ℝ} (hμ : 0 < μ) (hμℓ : μ ≤ ℓ) : 1 ≤ kappa μ ℓ := by
  rw [kappa_def, one_le_div hμ]
  exact hμℓ

/-- Relative smoothness ratio `q = L_max / √(ℓ μ)` (`1_arxiv.tex:455`). -/
@[expose] noncomputable def qParam (L_max μ ℓ : ℝ) : ℝ := L_max / Real.sqrt (ℓ * μ)

/-- Definitional formula for `qParam`. -/
theorem qParam_def (L_max μ ℓ : ℝ) : qParam L_max μ ℓ = L_max / Real.sqrt (ℓ * μ) := rfl

/-- Nonnegativity of `qParam` when `0 ≤ L_max`. -/
theorem qParam_nonneg {L_max μ ℓ : ℝ} (hL : 0 ≤ L_max) : 0 ≤ qParam L_max μ ℓ :=
  div_nonneg hL (Real.sqrt_nonneg _)

/-- Contraction slack parameter `ζ = 2 - γ ℓ τ - 2(τ - 1) γ L_max √(κ / 3)`
(`1_arxiv.tex:431, 460`). -/
@[expose] noncomputable def zeta (τ : ℕ) (γ L_max μ ℓ : ℝ) : ℝ :=
  2 - γ * ℓ * (τ : ℝ) - 2 * ((τ : ℝ) - 1) * γ * L_max * Real.sqrt (kappa μ ℓ / 3)

/-- Definitional formula for `zeta`. -/
theorem zeta_def (τ : ℕ) (γ L_max μ ℓ : ℝ) :
    zeta τ γ L_max μ ℓ =
      2 - γ * ℓ * (τ : ℝ) - 2 * ((τ : ℝ) - 1) * γ * L_max * Real.sqrt (kappa μ ℓ / 3) :=
  rfl

/-- For `1 ≤ τ` and `0 < γ ≤ 1 / (ℓ τ + 2(τ - 1) L_max √κ)`, we have `1 ≤ zeta τ γ L_max μ ℓ`
(`1_arxiv.tex:431, 460`). -/
theorem one_le_zeta {τ : ℕ} (hτ : 1 ≤ τ) {γ L_max μ ℓ : ℝ} (hγ : 0 < γ)
    (hL : 0 ≤ L_max) (hμ : 0 < μ) (hℓ : 0 < ℓ)
    (hstep : γ * (ℓ * (τ : ℝ) + 2 * ((τ : ℝ) - 1) * L_max * Real.sqrt (kappa μ ℓ)) ≤ 1) :
    1 ≤ zeta τ γ L_max μ ℓ := by
  have hτ1 : (0 : ℝ) ≤ (τ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
    linarith
  have hsqrt_le : Real.sqrt (kappa μ ℓ / 3) ≤ Real.sqrt (kappa μ ℓ) :=
    Real.sqrt_le_sqrt (div_le_self (div_nonneg hℓ.le hμ.le) (by norm_num))
  have hmono :
      2 * ((τ : ℝ) - 1) * γ * L_max * Real.sqrt (kappa μ ℓ / 3) ≤
        2 * ((τ : ℝ) - 1) * γ * L_max * Real.sqrt (kappa μ ℓ) := by
    gcongr
  rw [zeta_def]
  linarith

/-- Positivity `0 < zeta` under the step-size bound of Theorems 1 and 2. -/
theorem zeta_pos {τ : ℕ} (hτ : 1 ≤ τ) {γ L_max μ ℓ : ℝ} (hγ : 0 < γ)
    (hL : 0 ≤ L_max) (hμ : 0 < μ) (hℓ : 0 < ℓ)
    (hstep : γ * (ℓ * (τ : ℝ) + 2 * ((τ : ℝ) - 1) * L_max * Real.sqrt (kappa μ ℓ)) ≤ 1) :
    0 < zeta τ γ L_max μ ℓ :=
  lt_of_lt_of_le zero_lt_one (one_le_zeta hτ hγ hL hμ hℓ hstep)

/-- Contraction bound `γ * (τ : ℝ) * μ * zeta τ γ L_max μ ℓ ≤ 1` under `0 < μ ≤ ℓ`
(`1_arxiv.tex:1255`). -/
theorem mul_zeta_le_one {τ : ℕ} (hτ : 1 ≤ τ) {γ L_max μ ℓ : ℝ} (hγ : 0 < γ)
    (hL : 0 ≤ L_max) (hμ : 0 < μ) (hμℓ : μ ≤ ℓ)
    (hstep : γ * (ℓ * (τ : ℝ) + 2 * ((τ : ℝ) - 1) * L_max * Real.sqrt (kappa μ ℓ)) ≤ 1) :
    γ * (τ : ℝ) * μ * zeta τ γ L_max μ ℓ ≤ 1 := by
  have hτ1 : (0 : ℝ) ≤ (τ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
    linarith
  have hτ0 : (0 : ℝ) ≤ (τ : ℝ) := by positivity
  have hzeta_le : zeta τ γ L_max μ ℓ ≤ 2 - γ * ℓ * (τ : ℝ) := by
    rw [zeta_def]
    have hnn : 0 ≤ 2 * ((τ : ℝ) - 1) * γ * L_max * Real.sqrt (kappa μ ℓ / 3) := by positivity
    linarith
  have hzeta_nn : 0 ≤ zeta τ γ L_max μ ℓ :=
    (zeta_pos hτ hγ hL hμ (lt_of_lt_of_le hμ hμℓ) hstep).le
  have h1 : γ * (τ : ℝ) * μ * zeta τ γ L_max μ ℓ ≤
      γ * (τ : ℝ) * ℓ * (2 - γ * ℓ * (τ : ℝ)) := by
    calc
      γ * (τ : ℝ) * μ * zeta τ γ L_max μ ℓ
          ≤ γ * (τ : ℝ) * μ * (2 - γ * ℓ * (τ : ℝ)) :=
            mul_le_mul_of_nonneg_left hzeta_le (by positivity)
      _ ≤ γ * (τ : ℝ) * ℓ * (2 - γ * ℓ * (τ : ℝ)) := by
            have h2pos : 0 ≤ 2 - γ * ℓ * (τ : ℝ) := hzeta_nn.trans hzeta_le
            have hmu_le : γ * (τ : ℝ) * μ ≤ γ * (τ : ℝ) * ℓ :=
              mul_le_mul_of_nonneg_left hμℓ (by positivity)
            exact mul_le_mul_of_nonneg_right hmu_le h2pos
  have hquad : γ * (τ : ℝ) * ℓ * (2 - γ * ℓ * (τ : ℝ)) ≤ 1 := by
    have hsq : 0 ≤ (1 - γ * ℓ * (τ : ℝ)) ^ 2 := sq_nonneg _
    nlinarith
  exact h1.trans hquad

end Parameters

end Papers.arxiv_2501_08263

end
