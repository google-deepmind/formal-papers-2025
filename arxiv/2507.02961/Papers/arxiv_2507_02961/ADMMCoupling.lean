module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuesong Zhou, Taehooie Kim, Mostafa Ameli,
   Henan Zhu, Yudai Honma, Ram M. Pendyala, "Flow-Through Tensors: A Unified Computational Graph
   Architecture for Multi-Layer Transportation Network Optimization", arXiv:2507.02961v2,
   https://arxiv.org/abs/2507.02961v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02961.FTTNetwork
public import PaperLib.Optimization.ADMM.Convergence
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# ADMM Modular Integration and Passenger–Vehicle Capacity Coupling

This module formalizes Section 4 ("ADMM Framework for Modular Integration in Transportation
Systems") of Xuesong Zhou, Taehooie Kim, Mostafa Ameli, Henan Zhu, Yudai Honma, and Ram M.
Pendyala, *"Flow-Through Tensors: A Unified Computational Graph Architecture for Multi-Layer
Transportation Network Optimization"* (`arXiv:2507.02961`), under standard Lean axioms.

## Main declarations

* `TwoBlockADMM`, `BlockVar`, `blockSharedMap`, `blockSharedMap_apply`,
  `twoBlock_augLagrangian_eq`, `twoBlock_dualUpdate_eq`, `twoBlockADMM_ergodic_rate`:
  two-block coupled optimization over partitioned variables `(x_S, x_NS)` and `(z_S, z_NS)`
  with shared-variable linear coupling `C x_S + D z_S = b`, augmented Lagrangian and dual ascent
  correspondence with `PaperLib`'s `ADMM`, and `O(1/N)` ergodic convergence via
  `ADMM.exact_admm_ergodic_rate`.
* `IsTemporalSyncCoupled`, `temporalSyncCouplingOp`, `isTemporalSyncCoupled_iff_admm_feasible`,
  `temporalSync_twoBlock_feasible_iff`, `IsSpatialResourceCoupled`,
  `isSpatialResourceCoupled_iff_exists_nonneg_slack`, `spatialResourceOp`,
  `isSpatialResourceCoupled_of_admm_feasible`, `isSpatialResourceCoupled_iff_admm_feasible`:
  Section 4.2 temporal synchronization coupling `f₁ t = k t * f₂ t` and spatial resource
  allocation coupling `∑ m, α m * F m ℓ ≤ C ℓ` with ADMM linear-operator and nonnegative-slack
  reformulations.
* `IsPVCapacityCoupled`, `pvPassengerObj`, `pvVehicleObj`, `pvPassengerObj_ftt_eq`,
  `isPVCapacityCoupled_iff_exists_nonneg_slack`, `pvVehicleSlackOp`,
  `isPVCapacityCoupled_of_admm_feasible`: Section 4.3 passenger–vehicle coupling
  `F_L^P ≤ ω ⊙ F_L^V` represented via nonnegative link slack `s ≥ 0` so that
  `F_L^P - ω ⊙ F_L^V + s = 0` becomes a convex indicator-constrained ADMM block.
* `pvExample_isAdmmSaddlePoint`, `temporalSync_example_witness`, `spatialResource_example_witness`,
  `pvExampleProblem`, `pvExampleProblem_isAdmmSaddlePoint`, `pvExampleProblem_ergodic_rate`,
  `pvExampleProblem_nontrivial_xMin_step`: concrete Section 2.5 / 4.2 / 4.3 witnesses including
  a full `TwoBlockADMM` instance with BPR passenger congestion, explicit saddle point,
  non-stationary first `x`-update, and `O(1/N)` ergodic convergence guarantee.

## Source correspondence

* Section 4.2 (`main.tex` lines 931–952, 973–977, bent-variable two-block ADMM formulation,
  augmented Lagrangian, dual ascent, and convex ergodic convergence): `TwoBlockADMM`, `BlockVar`,
  `blockSharedMap`, `twoBlock_augLagrangian_eq`, `twoBlock_dualUpdate_eq`,
  `twoBlockADMM_ergodic_rate`.
* Section 4.2 (`main.tex` lines 959–960, temporal synchronization and spatial resource allocation
  coupling): `IsTemporalSyncCoupled`, `isTemporalSyncCoupled_def`, `isTemporalSyncCoupled_iff`,
  `temporalSyncCouplingOp`, `isTemporalSyncCoupled_iff_admm_feasible`,
  `temporalSync_twoBlock_feasible_iff`, `temporalSync_example_witness`,
  `IsSpatialResourceCoupled`, `isSpatialResourceCoupled_def`, `isSpatialResourceCoupled_iff`,
  `isSpatialResourceCoupled_iff_exists_nonneg_slack`, `spatialResourceOp`,
  `isSpatialResourceCoupled_of_admm_feasible`, `isSpatialResourceCoupled_iff_admm_feasible`,
  `spatialResource_example_witness`.
* Section 4.3 (`main.tex` lines 1015–1025, passenger–vehicle capacity coupling
  `F_L^P ≤ ω ⊙ F_L^V`, passenger objective `f_OD^P ⬝ᵥ t_OD^P`, vehicle objective `f_L^V ⬝ᵥ c_L^V`,
  and worked 3-link ADMM realization): `IsPVCapacityCoupled`, `isPVCapacityCoupled_def`,
  `isPVCapacityCoupled_iff`, `pvPassengerObj`, `pvVehicleObj`, `pvPassengerObj_ftt_eq`,
  `isPVCapacityCoupled_iff_exists_nonneg_slack`, `pvVehicleSlackOp`,
  `isPVCapacityCoupled_of_admm_feasible`, `pvExample_isAdmmSaddlePoint`, `pvExampleProblem`,
  `pvExampleProblem_isAdmmSaddlePoint`, `pvExampleProblem_ergodic_rate`,
  `pvExampleProblem_nontrivial_xMin_step`.
-/

@[expose] public section

namespace Papers.arxiv_2507_02961

open Finset Matrix

/-! ### 1. Two-Block Bent-Variable ADMM Formulation (Section 4.2) -/

section TwoBlockADMM

/-- Partitioned two-block ADMM problem `(x = (x_S, x_NS), z = (z_S, z_NS))` with objectives
`J₁ : H_xS × H_xNS → ℝ`, `J₂ : H_zS × H_zNS → EReal` (allowing constraints on `z` via extended
reals / indicators), and shared-variable coupling `C x_S + D z_S = b`. -/
@[ext]
structure TwoBlockADMM (H_xS H_xNS H_zS H_zNS H_c : Type*)
    [NormedAddCommGroup H_xS] [InnerProductSpace ℝ H_xS]
    [NormedAddCommGroup H_xNS] [InnerProductSpace ℝ H_xNS]
    [NormedAddCommGroup H_zS] [InnerProductSpace ℝ H_zS]
    [NormedAddCommGroup H_zNS] [InnerProductSpace ℝ H_zNS]
    [NormedAddCommGroup H_c] [InnerProductSpace ℝ H_c] where
  /-- Real-valued objective function for the first block `x = (x_S, x_NS)`. -/
  J₁ : H_xS × H_xNS → ℝ
  /-- Extended-real objective (allowing indicator constraints) for the second block
  `z = (z_S, z_NS)`. -/
  J₂ : H_zS × H_zNS → EReal
  /-- Continuous linear coupling operator acting on the first block's shared variable `x_S`. -/
  C : H_xS →L[ℝ] H_c
  /-- Continuous linear coupling operator acting on the second block's shared variable `z_S`. -/
  D : H_zS →L[ℝ] H_c
  /-- Right-hand side coupling target vector `b` in `C x_S + D z_S = b`. -/
  b : H_c
  /-- Augmented Lagrangian penalty parameter `ρ`. -/
  ρ : ℝ

/-- Hilbert product space `WithLp 2 (A × B)` carrying `InnerProductSpace ℝ` for partitioned
`(shared, non-shared)` decision variables. -/
abbrev BlockVar (S NS : Type*) := WithLp 2 (S × NS)

/-- Continuous linear map extracting the shared component `x_S` and applying `L : S →L[ℝ] H_c`
on `BlockVar S NS`. -/
noncomputable def blockSharedMap {S NS H_c : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup NS] [InnerProductSpace ℝ NS]
    [NormedAddCommGroup H_c] [InnerProductSpace ℝ H_c]
    (L : S →L[ℝ] H_c) : BlockVar S NS →L[ℝ] H_c :=
  L.comp (WithLp.fstL 2 ℝ S NS)

theorem blockSharedMap_apply {S NS H_c : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup NS] [InnerProductSpace ℝ NS]
    [NormedAddCommGroup H_c] [InnerProductSpace ℝ H_c]
    (L : S →L[ℝ] H_c) (x : BlockVar S NS) :
    blockSharedMap L x = L (WithLp.ofLp x).1 := rfl

/-- Exact correspondence between a `TwoBlockADMM` system and `ADMM` on the Hilbert spaces
`H₁ = BlockVar H_xS H_xNS`, `H₂ = BlockVar H_zS H_zNS`, `H₃ = H_c`:
the augmented Lagrangian `ADMM.admmAugLagrangian` expands into
`J₁(x) + J₂(z) + ⟨λ, C x_S + D z_S - b⟩ + (ρ / 2) ‖C x_S + D z_S - b‖²` (`main.tex` lines
973–977), depending only on the bent shared variables `(x_S, z_S)` inside the coupling terms. -/
theorem twoBlock_augLagrangian_eq {H_xS H_xNS H_zS H_zNS H_c : Type*}
    [NormedAddCommGroup H_xS] [InnerProductSpace ℝ H_xS]
    [NormedAddCommGroup H_xNS] [InnerProductSpace ℝ H_xNS]
    [NormedAddCommGroup H_zS] [InnerProductSpace ℝ H_zS]
    [NormedAddCommGroup H_zNS] [InnerProductSpace ℝ H_zNS]
    [NormedAddCommGroup H_c] [InnerProductSpace ℝ H_c]
    (P : TwoBlockADMM H_xS H_xNS H_zS H_zNS H_c)
    (x : BlockVar H_xS H_xNS) (z : BlockVar H_zS H_zNS) (lam : H_c) :
    ADMM.admmAugLagrangian (fun u : BlockVar H_xS H_xNS ↦ ((P.J₁ (WithLp.ofLp u) : ℝ) : EReal))
        (fun v : BlockVar H_zS H_zNS ↦ P.J₂ (WithLp.ofLp v))
        (blockSharedMap P.C) (blockSharedMap P.D) P.b P.ρ x z lam =
      ((P.J₁ (WithLp.ofLp x) : ℝ) : EReal) + P.J₂ (WithLp.ofLp z) +
        ((inner ℝ lam (P.C (WithLp.ofLp x).1 + P.D (WithLp.ofLp z).1 - P.b) +
          (P.ρ / 2) *
            ‖P.C (WithLp.ofLp x).1 + P.D (WithLp.ofLp z).1 - P.b‖ ^ 2 : ℝ) : EReal) := by
  rw [ADMM.admmAugLagrangian_eq, blockSharedMap_apply, blockSharedMap_apply]

/-- Dual ascent update for the two-block ADMM problem:
`λ^{k+1} = λ^k + ρ (C x_S^{k+1} + D z_S^{k+1} - b)`. -/
theorem twoBlock_dualUpdate_eq {H_xS H_xNS H_zS H_zNS H_c : Type*}
    [NormedAddCommGroup H_xS] [InnerProductSpace ℝ H_xS]
    [NormedAddCommGroup H_xNS] [InnerProductSpace ℝ H_xNS]
    [NormedAddCommGroup H_zS] [InnerProductSpace ℝ H_zS]
    [NormedAddCommGroup H_zNS] [InnerProductSpace ℝ H_zNS]
    [NormedAddCommGroup H_c] [InnerProductSpace ℝ H_c]
    (P : TwoBlockADMM H_xS H_xNS H_zS H_zNS H_c)
    (x : BlockVar H_xS H_xNS) (z : BlockVar H_zS H_zNS) (lam : H_c) :
    ADMM.admmDualUpdate (blockSharedMap P.C) (blockSharedMap P.D) P.b P.ρ x z lam =
      lam + P.ρ • (P.C (WithLp.ofLp x).1 + P.D (WithLp.ofLp z).1 - P.b) := by
  rw [ADMM.admmDualUpdate_def, blockSharedMap_apply, blockSharedMap_apply]

/-- **Ergodic `O(1/N)` Convergence Theorem for Two-Block Bent-Variable ADMM**:
whenever `0 < P.ρ`, `P.J₁` is convex, `P.J₂` is proper convex, `(xStar, zStar, lamStar)` is a
saddle point, and `(x, z, lam)` is an exact ADMM trajectory (`main.tex` lines 973–977), the
ergodic averages `(ergodicAvg x N, ergodicAvg z N)` satisfy `O(1/N)` bounds on Lagrangian gap,
shared-variable coupling residual `‖C x_S + D z_S - b‖`, and objective gap. -/
theorem twoBlockADMM_ergodic_rate {H_xS H_xNS H_zS H_zNS H_c : Type*}
    [NormedAddCommGroup H_xS] [InnerProductSpace ℝ H_xS]
    [NormedAddCommGroup H_xNS] [InnerProductSpace ℝ H_xNS]
    [NormedAddCommGroup H_zS] [InnerProductSpace ℝ H_zS]
    [NormedAddCommGroup H_zNS] [InnerProductSpace ℝ H_zNS]
    [NormedAddCommGroup H_c] [InnerProductSpace ℝ H_c]
    (P : TwoBlockADMM H_xS H_xNS H_zS H_zNS H_c) (hρ : 0 < P.ρ)
    (hJ₁ : ConvexOn ℝ Set.univ (fun u : BlockVar H_xS H_xNS ↦ P.J₁ (WithLp.ofLp u)))
    (hJ₂_conv : Convex ℝ {p : BlockVar H_zS H_zNS × ℝ | P.J₂ (WithLp.ofLp p.1) ≤ (p.2 : EReal)})
    (hJ₂_bot : ∀ w : BlockVar H_zS H_zNS, P.J₂ (WithLp.ofLp w) ≠ ⊥)
    (hJ₂_dom : ∃ z₀ : BlockVar H_zS H_zNS, P.J₂ (WithLp.ofLp z₀) ≠ ⊤)
    {x : ℕ → BlockVar H_xS H_xNS} {z : ℕ → BlockVar H_zS H_zNS} {lam : ℕ → H_c}
    (htraj : ADMM.IsInexactAdmmTraj (fun u ↦ P.J₁ (WithLp.ofLp u))
      (fun v ↦ P.J₂ (WithLp.ofLp v)) (blockSharedMap P.C) (blockSharedMap P.D) P.b P.ρ
      x z z (fun _ ↦ 0) lam)
    {xStar : BlockVar H_xS H_xNS} {zStar : BlockVar H_zS H_zNS} {lamStar : H_c}
    (hsad : ADMM.IsAdmmSaddlePoint (fun u ↦ ((P.J₁ (WithLp.ofLp u) : ℝ) : EReal))
      (fun v ↦ P.J₂ (WithLp.ofLp v)) (blockSharedMap P.C) (blockSharedMap P.D) P.b
      xStar zStar lamStar)
    {N : ℕ} (hN : 0 < N) :
    let D₀ : ℝ :=
      (1 / (2 * P.ρ)) * ‖lam 0 - lamStar‖ ^ 2 +
        (P.ρ / 2) * ‖P.D (WithLp.ofLp (z 0)).1 - P.D (WithLp.ofLp zStar).1‖ ^ 2
    let D₀Plus : ℝ :=
      (1 / (2 * P.ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 +
        (P.ρ / 2) * ‖P.D (WithLp.ofLp (z 0)).1 - P.D (WithLp.ofLp zStar).1‖ ^ 2
    let xBar := ADMM.ergodicAvg x N
    let zBar := ADMM.ergodicAvg z N
    let res := P.C (WithLp.ofLp xBar).1 + P.D (WithLp.ofLp zBar).1 - P.b
    let gap := P.J₁ (WithLp.ofLp xBar) + (P.J₂ (WithLp.ofLp zBar)).toReal +
      inner ℝ lamStar res - (P.J₁ (WithLp.ofLp xStar) + (P.J₂ (WithLp.ofLp zStar)).toReal)
    P.J₂ (WithLp.ofLp zBar) ≠ ⊤ ∧
      (0 ≤ gap ∧ gap ≤ D₀ / (N : ℝ)) ∧
      ‖res‖ ≤ D₀Plus / (N : ℝ) ∧
      |P.J₁ (WithLp.ofLp xBar) + (P.J₂ (WithLp.ofLp zBar)).toReal -
          P.J₁ (WithLp.ofLp xStar) - (P.J₂ (WithLp.ofLp zStar)).toReal| ≤
        (D₀ + ‖lamStar‖ * D₀Plus) / (N : ℝ) := by
  have hrate := ADMM.exact_admm_ergodic_rate hρ hJ₁ hJ₂_conv hJ₂_bot hJ₂_dom htraj
    (fun _ ↦ rfl) hsad hN
  simpa [blockSharedMap_apply, map_sub] using hrate

end TwoBlockADMM

/-! ### 2. Multimodal Coupling Constraints (Section 4.2, `main.tex` lines 959–960) -/

section MultimodalCoupling

/-- Temporal synchronization coupling constraint `f₁ t = k t * f₂ t` across time indices `t : T`,
aligning passenger and vehicle frequency/departure patterns (`main.tex` line 959). -/
def IsTemporalSyncCoupled {T : Type*} (k f₁ f₂ : T → ℝ) : Prop :=
  ∀ t : T, f₁ t = k t * f₂ t

/-- Definitional unfolding of `IsTemporalSyncCoupled`. -/
theorem isTemporalSyncCoupled_def {T : Type*} (k f₁ f₂ : T → ℝ) :
    IsTemporalSyncCoupled k f₁ f₂ = (∀ t : T, f₁ t = k t * f₂ t) := rfl

/-- Logical characterization of `IsTemporalSyncCoupled`. -/
@[simp, grind =]
theorem isTemporalSyncCoupled_iff {T : Type*} {k f₁ f₂ : T → ℝ} :
    IsTemporalSyncCoupled k f₁ f₂ ↔ ∀ t : T, f₁ t = k t * f₂ t := Iff.rfl

/-- Linear coupling operator `f₂ ↦ -(k ⊙ f₂)` on `EuclideanSpace ℝ T` representing temporal
synchronization `f₁ = k ⊙ f₂` in standard ADMM linear constraint form `id f₁ + D f₂ = 0`. -/
noncomputable def temporalSyncCouplingOp {T : Type*} (k : T → ℝ) :
    EuclideanSpace ℝ T →L[ℝ] EuclideanSpace ℝ T where
  toFun f := WithLp.toLp 2 fun t ↦ -(k t * f t)
  map_add' u v := by
    ext t
    simp only [PiLp.add_apply]
    ring
  map_smul' c u := by
    ext t
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  cont := by
    refine Continuous.comp (PiLp.continuous_toLp 2 (fun _ : T ↦ ℝ)) (continuous_pi fun t ↦ ?_)
    exact (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : T ↦ ℝ) t)).neg

/-- Coordinate evaluation of `temporalSyncCouplingOp`. -/
@[simp, grind =]
theorem temporalSyncCouplingOp_apply {T : Type*} (k : T → ℝ)
    (f : EuclideanSpace ℝ T) (t : T) :
    temporalSyncCouplingOp k f t = -(k t * f t) := rfl

/-- Equivalence between `IsTemporalSyncCoupled k f₁ f₂` and ADMM primal coupling feasibility
`ContinuousLinearMap.id ℝ (EuclideanSpace ℝ T) f₁ + temporalSyncCouplingOp k f₂ = 0`. -/
theorem isTemporalSyncCoupled_iff_admm_feasible {T : Type*}
    (k : T → ℝ) (f₁ f₂ : EuclideanSpace ℝ T) :
    IsTemporalSyncCoupled k f₁.ofLp f₂.ofLp ↔
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ T) f₁ + temporalSyncCouplingOp k f₂ = 0 := by
  constructor
  · intro h
    ext t
    simp only [ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.zero_apply,
      temporalSyncCouplingOp_apply]
    linarith [h t]
  · intro h t
    have ht := congr_arg (fun v : EuclideanSpace ℝ T ↦ v t) h
    simp only [ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.zero_apply,
      temporalSyncCouplingOp_apply] at ht
    linarith

/-- A `TwoBlockADMM` formulation with `C = id`, `D = temporalSyncCouplingOp k`, and `b = 0`
satisfies its shared-variable coupling `C x_S + D z_S = b` iff `IsTemporalSyncCoupled k x_S z_S`.
-/
theorem temporalSync_twoBlock_feasible_iff {T H_xNS H_zNS : Type*} [Fintype T]
    [NormedAddCommGroup H_xNS] [InnerProductSpace ℝ H_xNS]
    [NormedAddCommGroup H_zNS] [InnerProductSpace ℝ H_zNS]
    (J₁ : EuclideanSpace ℝ T × H_xNS → ℝ) (J₂ : EuclideanSpace ℝ T × H_zNS → EReal)
    (k : T → ℝ) (ρ : ℝ) (x_S z_S : EuclideanSpace ℝ T) :
    let P : TwoBlockADMM (EuclideanSpace ℝ T) H_xNS (EuclideanSpace ℝ T) H_zNS
        (EuclideanSpace ℝ T) :=
      { J₁ := J₁
        J₂ := J₂
        C := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ T)
        D := temporalSyncCouplingOp k
        b := 0
        ρ := ρ }
    P.C x_S + P.D z_S = P.b ↔ IsTemporalSyncCoupled k x_S.ofLp z_S.ofLp := by
  simpa using (isTemporalSyncCoupled_iff_admm_feasible k x_S z_S).symm

/-- Spatial resource allocation coupling `∑ m, α m * F m ℓ ≤ C ℓ` across shared links `ℓ : L`,
where mode `m : M` consumes capacity at rate `α m` (`main.tex` line 960). -/
def IsSpatialResourceCoupled {M L : Type*} [Fintype M] (α : M → ℝ) (F : M → L → ℝ)
    (C : L → ℝ) : Prop :=
  ∀ ℓ : L, ∑ m : M, α m * F m ℓ ≤ C ℓ

/-- Definitional unfolding of `IsSpatialResourceCoupled`. -/
theorem isSpatialResourceCoupled_def {M L : Type*} [Fintype M] (α : M → ℝ) (F : M → L → ℝ)
    (C : L → ℝ) :
    IsSpatialResourceCoupled α F C = (∀ ℓ : L, ∑ m : M, α m * F m ℓ ≤ C ℓ) := rfl

/-- Logical characterization of `IsSpatialResourceCoupled`. -/
@[simp, grind =]
theorem isSpatialResourceCoupled_iff {M L : Type*} [Fintype M] {α : M → ℝ} {F : M → L → ℝ}
    {C : L → ℝ} :
    IsSpatialResourceCoupled α F C ↔ ∀ ℓ : L, ∑ m : M, α m * F m ℓ ≤ C ℓ := Iff.rfl

/-- Nonnegative slack reformulation of spatial resource allocation coupling:
`∑ m, α m * F m ℓ ≤ C ℓ` holds iff there exists `s ≥ 0` with `∑ m, α m * F m ℓ + s ℓ = C ℓ`. -/
theorem isSpatialResourceCoupled_iff_exists_nonneg_slack {M L : Type*} [Fintype M]
    (α : M → ℝ) (F : M → L → ℝ) (C : L → ℝ) :
    IsSpatialResourceCoupled α F C ↔
      ∃ s : L → ℝ, (∀ ℓ, 0 ≤ s ℓ) ∧ (∀ ℓ, ∑ m : M, α m * F m ℓ + s ℓ = C ℓ) := by
  constructor
  · intro h
    refine ⟨fun ℓ ↦ C ℓ - ∑ m : M, α m * F m ℓ, fun ℓ ↦ sub_nonneg.mpr (h ℓ), fun ℓ ↦ by ring⟩
  · rintro ⟨s, hs, heq⟩ ℓ
    linarith [hs ℓ, heq ℓ]

/-- Linear multimodal spatial-resource operator `F ↦ (ℓ ↦ ∑ m, α m * F m ℓ)` mapping modal link
flows in `PiLp 2 (fun _ : M ↦ EuclideanSpace ℝ L)` to consumed capacity in `EuclideanSpace ℝ L`.
-/
noncomputable def spatialResourceOp {M L : Type*} [Fintype M] (α : M → ℝ) :
    PiLp 2 (fun _ : M ↦ EuclideanSpace ℝ L) →L[ℝ] EuclideanSpace ℝ L where
  toFun F := WithLp.toLp 2 fun ℓ ↦ ∑ m : M, α m * F m ℓ
  map_add' u v := by
    ext ℓ
    simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext ℓ
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  cont := by
    refine Continuous.comp (PiLp.continuous_toLp 2 (fun _ : L ↦ ℝ)) (continuous_pi fun ℓ ↦ ?_)
    have hterm : ∀ m : M,
        Continuous (fun F : PiLp 2 (fun _ : M ↦ EuclideanSpace ℝ L) ↦ α m * F m ℓ) := fun m ↦
      continuous_const.mul
        ((PiLp.continuous_apply 2 (fun _ : L ↦ ℝ) ℓ).comp
          (PiLp.continuous_apply 2 (fun _ : M ↦ EuclideanSpace ℝ L) m))
    fun_prop

/-- Coordinate evaluation of `spatialResourceOp`. -/
@[simp, grind =]
theorem spatialResourceOp_apply {M L : Type*} [Fintype M] (α : M → ℝ)
    (F : PiLp 2 (fun _ : M ↦ EuclideanSpace ℝ L)) (ℓ : L) :
    spatialResourceOp α F ℓ = ∑ m : M, α m * F m ℓ := rfl

/-- Primal feasibility of modal flows `F` and nonnegative slack `s ≥ 0` in the ADMM equality
`spatialResourceOp α F + id s = C` implies `IsSpatialResourceCoupled α (fun m ℓ ↦ F m ℓ) C`. -/
theorem isSpatialResourceCoupled_of_admm_feasible {M L : Type*} [Fintype M]
    (α : M → ℝ) (C : L → ℝ) (F : PiLp 2 (fun _ : M ↦ EuclideanSpace ℝ L))
    (s : EuclideanSpace ℝ L) (hs : ∀ ℓ, 0 ≤ s ℓ)
    (hfeas : spatialResourceOp α F + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ L) s =
      WithLp.toLp 2 C) :
    IsSpatialResourceCoupled α (fun m ℓ ↦ F m ℓ) C := by
  intro ℓ
  have hℓ := congr_arg (fun v : EuclideanSpace ℝ L ↦ v ℓ) hfeas
  simp only [PiLp.add_apply, spatialResourceOp_apply, ContinuousLinearMap.id_apply] at hℓ
  linarith [hs ℓ]

/-- Exact ADMM slack equivalence for spatial resource coupling: `IsSpatialResourceCoupled` holds
iff there exists nonnegative slack `s : EuclideanSpace ℝ L` satisfying the linear ADMM equality
`spatialResourceOp α F + id s = WithLp.toLp 2 C`. -/
theorem isSpatialResourceCoupled_iff_admm_feasible {M L : Type*} [Fintype M]
    (α : M → ℝ) (C : L → ℝ) (F : PiLp 2 (fun _ : M ↦ EuclideanSpace ℝ L)) :
    IsSpatialResourceCoupled α (fun m ℓ ↦ F m ℓ) C ↔
      ∃ s : EuclideanSpace ℝ L, (∀ ℓ, 0 ≤ s ℓ) ∧
        spatialResourceOp α F + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ L) s =
          WithLp.toLp 2 C := by
  constructor
  · intro h
    refine ⟨WithLp.toLp 2 fun ℓ ↦ C ℓ - ∑ m : M, α m * F m ℓ,
      fun ℓ ↦ sub_nonneg.mpr (h ℓ), ?_⟩
    ext ℓ
    simp only [PiLp.add_apply, spatialResourceOp_apply, ContinuousLinearMap.id_apply]
    ring
  · rintro ⟨s, hs, hfeas⟩
    exact isSpatialResourceCoupled_of_admm_feasible α C F s hs hfeas

end MultimodalCoupling

/-! ### 3. Passenger–Vehicle Capacity Coupling (Section 4.3, `main.tex` lines 1015–1025) -/

section PassengerVehicleCoupling

/-- Passenger–vehicle coupling constraint `F_L^P ℓ ≤ ω ℓ * F_L^V ℓ` across links `ℓ : L`. -/
def IsPVCapacityCoupled {L : Type*} (ω fLP fLV : L → ℝ) : Prop :=
  ∀ ℓ : L, fLP ℓ ≤ ω ℓ * fLV ℓ

theorem isPVCapacityCoupled_def {L : Type*} (ω fLP fLV : L → ℝ) :
    IsPVCapacityCoupled ω fLP fLV = (∀ ℓ : L, fLP ℓ ≤ ω ℓ * fLV ℓ) := rfl

@[simp, grind =]
theorem isPVCapacityCoupled_iff {L : Type*} {ω fLP fLV : L → ℝ} :
    IsPVCapacityCoupled ω fLP fLV ↔ ∀ ℓ : L, fLP ℓ ≤ ω ℓ * fLV ℓ := Iff.rfl

/-- Passenger block objective `J₁ = f_OD^P ⬝ᵥ t_OD^P` (`main.tex` line 1023). -/
def pvPassengerObj {ι : Type*} [Fintype ι] (fODP tODP : ι → ℝ) : ℝ :=
  fODP ⬝ᵥ tODP

/-- Vehicle block objective `J₂ = f_L^V ⬝ᵥ c_L^V` (`main.tex` line 1024). -/
def pvVehicleObj {L : Type*} [Fintype L] (fLV cLV : L → ℝ) : ℝ :=
  fLV ⬝ᵥ cLV

/-- Bilinear FTT equivalence for the passenger block:
`f_OD^P ⬝ᵥ fttForwardBackward A B φ f_OD^P = f_L^P ⬝ᵥ φ(f_L^P)`. -/
theorem pvPassengerObj_ftt_eq {ι P L : Type*} [Fintype ι] [Fintype P] [Fintype L]
    (A : Matrix P L ℝ) (B : Matrix ι P ℝ) (φ : (L → ℝ) → (L → ℝ)) (fODP : ι → ℝ) :
    pvPassengerObj fODP (fttForwardBackward A B φ fODP) =
      fttLinkFlow A (fttPathFlow B fODP) ⬝ᵥ φ (fttLinkFlow A (fttPathFlow B fODP)) :=
  dotProduct_fttForwardBackward A B φ fODP

/-- Slack reformulation of passenger–vehicle capacity coupling:
`fLP ℓ ≤ ω ℓ * fLV ℓ` holds if and only if there exists a nonnegative slack vector `s ≥ 0`
satisfying the linear equality constraint `fLP ℓ - ω ℓ * fLV ℓ + s ℓ = 0`. -/
theorem isPVCapacityCoupled_iff_exists_nonneg_slack {L : Type*} (ω fLP fLV : L → ℝ) :
    IsPVCapacityCoupled ω fLP fLV ↔
      ∃ s : L → ℝ, (∀ ℓ, 0 ≤ s ℓ) ∧ (∀ ℓ, fLP ℓ - ω ℓ * fLV ℓ + s ℓ = 0) := by
  constructor
  · intro h
    refine ⟨fun ℓ ↦ ω ℓ * fLV ℓ - fLP ℓ, fun ℓ ↦ sub_nonneg.mpr (h ℓ), fun ℓ ↦ by ring⟩
  · rintro ⟨s, hs, heq⟩ ℓ
    linarith [hs ℓ, heq ℓ]

/-- Linear coupling operator `(fLV, s) ↦ (-ω ⊙ fLV + s)` on `EuclideanSpace ℝ L` mapping the
passenger–vehicle slack system into the standard ADMM constraint `A_pv x + B_pv z = 0`. -/
noncomputable def pvVehicleSlackOp {L : Type*} (ω : L → ℝ) :
    WithLp 2 ((EuclideanSpace ℝ L) × (EuclideanSpace ℝ L)) →L[ℝ] EuclideanSpace ℝ L :=
  { toFun := fun z ↦
      WithLp.toLp 2 fun ℓ ↦ (WithLp.ofLp z).2 ℓ - ω ℓ * (WithLp.ofLp z).1 ℓ
    map_add' := fun u v ↦ by
      ext ℓ
      simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, PiLp.add_apply]
      ring
    map_smul' := fun c u ↦ by
      ext ℓ
      simp only [WithLp.ofLp_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
        Prod.smul_snd, Prod.smul_fst]
      ring
    cont := by
      refine Continuous.comp (PiLp.continuous_toLp 2 (fun _ : L ↦ ℝ)) (continuous_pi fun ℓ ↦ ?_)
      have h1 : Continuous (fun z : WithLp 2 ((EuclideanSpace ℝ L) × (EuclideanSpace ℝ L)) ↦
          (WithLp.ofLp z).2 ℓ) :=
        (PiLp.continuous_apply 2 (fun _ : L ↦ ℝ) ℓ).comp (WithLp.continuous_snd 2 _ _)
      have h2 : Continuous (fun z : WithLp 2 ((EuclideanSpace ℝ L) × (EuclideanSpace ℝ L)) ↦
          (WithLp.ofLp z).1 ℓ) :=
        (PiLp.continuous_apply 2 (fun _ : L ↦ ℝ) ℓ).comp (WithLp.continuous_fst 2 _ _)
      exact h1.sub (continuous_const.mul h2) }

@[simp, grind =]
theorem pvVehicleSlackOp_apply {L : Type*} (ω : L → ℝ)
    (z : WithLp 2 ((EuclideanSpace ℝ L) × (EuclideanSpace ℝ L))) (ℓ : L) :
    pvVehicleSlackOp ω z ℓ = (WithLp.ofLp z).2 ℓ - ω ℓ * (WithLp.ofLp z).1 ℓ := rfl

/-- Primal feasibility of `(fLP, (fLV, s))` in the ADMM operator pair `(id, pvVehicleSlackOp ω)`
with RHS `c = 0` and slack nonnegativity `s ≥ 0` implies `IsPVCapacityCoupled ω fLP fLV`. -/
theorem isPVCapacityCoupled_of_admm_feasible {L : Type*} (ω : L → ℝ)
    (x : EuclideanSpace ℝ L) (z : WithLp 2 ((EuclideanSpace ℝ L) × (EuclideanSpace ℝ L)))
    (hs : ∀ ℓ, 0 ≤ (WithLp.ofLp z).2 ℓ)
    (hfeas : ContinuousLinearMap.id ℝ (EuclideanSpace ℝ L) x + pvVehicleSlackOp ω z = 0) :
    IsPVCapacityCoupled ω x.ofLp (WithLp.ofLp z).1.ofLp := by
  intro ℓ
  have hℓ := congr_arg (fun v : EuclideanSpace ℝ L ↦ v ℓ) hfeas
  simp only [ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.zero_apply,
    pvVehicleSlackOp_apply] at hℓ
  linarith [hs ℓ]

end PassengerVehicleCoupling

/-! ### 4. Concrete Worked-Network Coupling and ADMM Witnesses -/

section PVWitness

/-- Concrete Section 4.3 Passenger–Vehicle saddle-point witness on the 3-link Section 2.5
worked network (`exampleFL = ![5000, 7600, 1400]`) with link occupancies `ω = ![50, 50, 50]`,
passenger link demand lower bound `exampleFL ≤ x` and unit link cost, vehicle cost
`c_V = ![50, 50, 50]` on `fLV ≥ 0` with nonnegative slack `s ≥ 0`, and optimal primal–dual
saddle point `(![5000, 7600, 1400], (![100, 152, 28], 0), ![1, 1, 1])` in
`ADMM.IsAdmmSaddlePoint`. -/
theorem pvExample_isAdmmSaddlePoint :
    let ω : Fin 3 → ℝ := ![50, 50, 50]
    let xStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![5000, 7600, 1400]
    let fLVStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![100, 152, 28]
    let zStar : WithLp 2 ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) :=
      WithLp.toLp 2 (fLVStar, 0)
    let lamStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    let f : EuclideanSpace ℝ (Fin 3) → EReal := fun x ↦
      if ∀ ℓ, ![5000, 7600, 1400] ℓ ≤ x ℓ then ((∑ ℓ : Fin 3, x ℓ : ℝ) : EReal) else ⊤
    let g : WithLp 2 ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → EReal :=
      fun z ↦
        if (∀ ℓ, 0 ≤ (WithLp.ofLp z).1 ℓ) ∧ (∀ ℓ, 0 ≤ (WithLp.ofLp z).2 ℓ) then
          ((∑ ℓ : Fin 3, ω ℓ * (WithLp.ofLp z).1 ℓ : ℝ) : EReal)
        else ⊤
    ADMM.IsAdmmSaddlePoint f g (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
      (pvVehicleSlackOp ω) 0 xStar zStar lamStar ∧
      IsPVCapacityCoupled ω (fttLinkFlow exampleA exampleFP) fLVStar.ofLp := by
  dsimp only
  set ω : Fin 3 → ℝ := ![50, 50, 50]
  set xStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![5000, 7600, 1400]
  set fLVStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![100, 152, 28]
  set zStar : WithLp 2 ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) :=
    WithLp.toLp 2 (fLVStar, 0)
  set lamStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  have hfeas : ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) xStar +
      pvVehicleSlackOp ω zStar = 0 := by
    ext ℓ
    fin_cases ℓ <;> simp [xStar, fLVStar, zStar, ω] <;> norm_num
  have hcoupled : IsPVCapacityCoupled ω (fttLinkFlow exampleA exampleFP) fLVStar.ofLp := by
    rw [example_fttLinkFlow]
    exact isPVCapacityCoupled_of_admm_feasible ω xStar zStar (fun _ ↦ le_rfl) hfeas
  refine ⟨⟨fun lam ↦ ?_, fun x z ↦ ?_⟩, hcoupled⟩
  · rw [ADMM.admmLagrangian_of_feasible _ _ hfeas, ADMM.admmLagrangian_of_feasible _ _ hfeas]
  · rw [ADMM.admmLagrangian_of_feasible _ _ hfeas]
    by_cases hx : ∀ ℓ, ![5000, 7600, 1400] ℓ ≤ x ℓ
    · by_cases hz : (∀ ℓ, 0 ≤ (WithLp.ofLp z).1 ℓ) ∧ (∀ ℓ, 0 ≤ (WithLp.ofLp z).2 ℓ)
      · have hxstar_cond : ∀ ℓ : Fin 3, ![5000, 7600, 1400] ℓ ≤ xStar ℓ := fun _ ↦ le_rfl
        have hzstar_cond :
            (∀ ℓ, 0 ≤ (WithLp.ofLp zStar).1 ℓ) ∧ (∀ ℓ, 0 ≤ (WithLp.ofLp zStar).2 ℓ) :=
          ⟨fun ℓ ↦ by fin_cases ℓ <;> simp [zStar, fLVStar], fun _ ↦ le_rfl⟩
        rw [ADMM.admmLagrangian_def]
        have hf1 : (if ∀ ℓ, ![5000, 7600, 1400] ℓ ≤ xStar ℓ then
            ((∑ ℓ : Fin 3, xStar ℓ : ℝ) : EReal) else ⊤) =
            ((∑ ℓ : Fin 3, xStar ℓ : ℝ) : EReal) :=
          ite_eq_left hxstar_cond
        have hg1 : (if (∀ ℓ, 0 ≤ (WithLp.ofLp zStar).1 ℓ) ∧
            (∀ ℓ, 0 ≤ (WithLp.ofLp zStar).2 ℓ) then
            ((∑ ℓ : Fin 3, ω ℓ * (WithLp.ofLp zStar).1 ℓ : ℝ) : EReal) else ⊤) =
            ((∑ ℓ : Fin 3, ω ℓ * (WithLp.ofLp zStar).1 ℓ : ℝ) : EReal) :=
          ite_eq_left hzstar_cond
        have hf2 : (if ∀ ℓ, ![5000, 7600, 1400] ℓ ≤ x ℓ then
            ((∑ ℓ : Fin 3, x ℓ : ℝ) : EReal) else ⊤) =
            ((∑ ℓ : Fin 3, x ℓ : ℝ) : EReal) :=
          ite_eq_left hx
        have hg2 : (if (∀ ℓ, 0 ≤ (WithLp.ofLp z).1 ℓ) ∧ (∀ ℓ, 0 ≤ (WithLp.ofLp z).2 ℓ) then
            ((∑ ℓ : Fin 3, ω ℓ * (WithLp.ofLp z).1 ℓ : ℝ) : EReal) else ⊤) =
            ((∑ ℓ : Fin 3, ω ℓ * (WithLp.ofLp z).1 ℓ : ℝ) : EReal) :=
          ite_eq_left hz
        rw [hf1, hg1, hf2, hg2, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff]
        dsimp only [sub_zero, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          ContinuousLinearMap.id_apply, PiLp.add_apply, pvVehicleSlackOp_apply, lamStar,
          xStar, fLVStar, zStar, ω]
        simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two]
        have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
        have hs0 := hz.2 0; have hs1 := hz.2 1; have hs2 := hz.2 2
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two] at hx0 hx1 hx2
        norm_num at *
        linarith
      · rw [ADMM.admmLagrangian_def]
        have hf2 : (if ∀ ℓ, ![5000, 7600, 1400] ℓ ≤ x ℓ then
            ((∑ ℓ : Fin 3, x ℓ : ℝ) : EReal) else ⊤) =
            ((∑ ℓ : Fin 3, x ℓ : ℝ) : EReal) :=
          ite_eq_left hx
        have hg2 : (if (∀ ℓ, 0 ≤ (WithLp.ofLp z).1 ℓ) ∧ (∀ ℓ, 0 ≤ (WithLp.ofLp z).2 ℓ) then
            ((∑ ℓ : Fin 3, ω ℓ * (WithLp.ofLp z).1 ℓ : ℝ) : EReal) else ⊤) = ⊤ :=
          ite_eq_right hz
        rw [hf2, hg2, EReal.coe_add_top, EReal.top_add_coe]
        exact le_top
    · rw [ADMM.admmLagrangian_def]
      have hf2 : (if ∀ ℓ, ![5000, 7600, 1400] ℓ ≤ x ℓ then
          ((∑ ℓ : Fin 3, x ℓ : ℝ) : EReal) else ⊤) = ⊤ :=
        ite_eq_right hx
      rw [hf2]
      by_cases hz : (∀ ℓ, 0 ≤ (WithLp.ofLp z).1 ℓ) ∧ (∀ ℓ, 0 ≤ (WithLp.ofLp z).2 ℓ)
      · have hg2 : (if (∀ ℓ, 0 ≤ (WithLp.ofLp z).1 ℓ) ∧ (∀ ℓ, 0 ≤ (WithLp.ofLp z).2 ℓ) then
            ((∑ ℓ : Fin 3, ω ℓ * (WithLp.ofLp z).1 ℓ : ℝ) : EReal) else ⊤) =
            ((∑ ℓ : Fin 3, ω ℓ * (WithLp.ofLp z).1 ℓ : ℝ) : EReal) :=
          ite_eq_left hz
        rw [hg2, EReal.top_add_coe, EReal.top_add_coe]
        exact le_top
      · have hg2 : (if (∀ ℓ, 0 ≤ (WithLp.ofLp z).1 ℓ) ∧ (∀ ℓ, 0 ≤ (WithLp.ofLp z).2 ℓ) then
            ((∑ ℓ : Fin 3, ω ℓ * (WithLp.ofLp z).1 ℓ : ℝ) : EReal) else ⊤) = ⊤ :=
          ite_eq_right hz
        rw [hg2, EReal.top_add_top, EReal.top_add_coe]
        exact le_top

/-- Concrete Section 4.2 temporal synchronization coupling witness (`main.tex` line 959) over two
planning periods (`Fin 2`) with frequency multiplier `k = ![4, 4]`, passenger frequencies
`f₁ = ![60, 40]`, and vehicle frequencies `f₂ = ![15, 10]`. -/
theorem temporalSync_example_witness :
    let k : Fin 2 → ℝ := ![4, 4]
    let f₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![60, 40]
    let f₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![15, 10]
    IsTemporalSyncCoupled k f₁.ofLp f₂.ofLp ∧
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) f₁ + temporalSyncCouplingOp k f₂ =
        0 := by
  dsimp only
  set k : Fin 2 → ℝ := ![4, 4]
  set f₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![60, 40]
  set f₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![15, 10]
  have hsync : IsTemporalSyncCoupled k f₁.ofLp f₂.ofLp := fun t ↦ by
    fin_cases t <;> simp [k, f₁, f₂] <;> norm_num
  exact ⟨hsync, (isTemporalSyncCoupled_iff_admm_feasible k f₁ f₂).mp hsync⟩

/-- Concrete Section 4.2 spatial resource allocation coupling witness (`main.tex` line 960) on the
3-link Section 2.5 network combining passenger link flow `exampleFL = ![5000, 7600, 1400]`
(weight `α 0 = 1`) and vehicle link flow `![100, 152, 28]` (weight `α 1 = 10`) against shared
link capacities `C = ![6000, 9200, 2000]` with nonnegative ADMM slack `s = ![0, 80, 320]`. -/
theorem spatialResource_example_witness :
    let α : Fin 2 → ℝ := ![1, 10]
    let F : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) :=
      WithLp.toLp 2 ![WithLp.toLp 2 exampleFL, WithLp.toLp 2 ![100, 152, 28]]
    let C : Fin 3 → ℝ := ![6000, 9200, 2000]
    let s : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 80, 320]
    IsSpatialResourceCoupled α (fun m ℓ ↦ F m ℓ) C ∧
      (∀ ℓ, 0 ≤ s ℓ) ∧
      spatialResourceOp α F + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) s =
        WithLp.toLp 2 C := by
  dsimp only
  set α : Fin 2 → ℝ := ![1, 10]
  set F : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) :=
    WithLp.toLp 2 ![WithLp.toLp 2 exampleFL, WithLp.toLp 2 ![100, 152, 28]]
  set C : Fin 3 → ℝ := ![6000, 9200, 2000]
  set s : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 80, 320]
  have hs : ∀ ℓ : Fin 3, 0 ≤ s ℓ := fun ℓ ↦ by fin_cases ℓ <;> norm_num [s]
  have hfeas : spatialResourceOp α F + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) s =
      WithLp.toLp 2 C := by
    ext ℓ
    rw [PiLp.add_apply, spatialResourceOp_apply, ContinuousLinearMap.id_apply, Fin.sum_univ_two]
    dsimp only [F]
    rw [exampleFL_def]
    fin_cases ℓ <;> simp [α, C, s] <;> norm_num
  exact ⟨isSpatialResourceCoupled_of_admm_feasible α C F s hs hfeas, hs, hfeas⟩

/-- Concrete Section 2.5 / 4.3 passenger–vehicle coupling problem instantiated directly on
`TwoBlockADMM`:
* Block 1 `(x_S, x_NS)` optimizes passenger BPR link congestion minus marginal benefit plus
  path-to-link consistency `(1 / 2) * ‖Aᵀ x_NS - x_S‖²` over `(Fin 3, Fin 5)`.
* Block 2 `(z_S, z_NS) = ((f_L^V, s), f_P^V)` optimizes vehicle link cost `c_V = ![50, 50, 50]`
  subject to `f_L^V ≥ 0`, slack `s ≥ 0`, vehicle path flows `f_P^V ≥ 0`, and `Aᵀ f_P^V = f_L^V`.
* Shared-variable coupling `x_S + (s - 50 • f_L^V) = 0` (`C = id`,
  `D = pvVehicleSlackOp ![50, 50, 50]`, `b = 0`, `ρ = 1`). -/
noncomputable def pvExampleProblem :
    TwoBlockADMM (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 5))
      (WithLp 2 ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))
      (EuclideanSpace ℝ (Fin 5)) (EuclideanSpace ℝ (Fin 3)) where
  J₁ x :=
    (∑ ℓ : Fin 3,
      (x.1.ofLp ℓ *
          bprTravelTime (![10, 12, 8] ℓ) (1 / 2) 1 (![2500, 3800, 1400] ℓ) (x.1.ofLp ℓ) -
        ![31, 37, 17] ℓ * x.1.ofLp ℓ)) +
      (1 / 2) * ‖WithLp.toLp 2 (fttLinkFlow exampleA x.2.ofLp) - x.1‖ ^ 2
  J₂ z :=
    if (∀ ℓ, 0 ≤ (WithLp.ofLp z.1).1 ℓ) ∧ (∀ ℓ, 0 ≤ (WithLp.ofLp z.1).2 ℓ) ∧
        (∀ p, 0 ≤ z.2 p) ∧ fttLinkFlow exampleA z.2.ofLp = (WithLp.ofLp z.1).1.ofLp then
      ((pvVehicleObj (WithLp.ofLp z.1).1.ofLp ![50, 50, 50] : ℝ) : EReal)
    else ⊤
  C := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))
  D := pvVehicleSlackOp ![50, 50, 50]
  b := 0
  ρ := 1

private lemma pvExampleProblem_J1_eq (xS : EuclideanSpace ℝ (Fin 3))
    (xNS : EuclideanSpace ℝ (Fin 5)) :
    pvExampleProblem.J₁ (xS, xNS) =
      ((1 / 500 : ℝ) * (xS 0) ^ 2 - 21 * xS 0) +
        ((3 / 1900 : ℝ) * (xS 1) ^ 2 - 25 * xS 1) +
        ((1 / 350 : ℝ) * (xS 2) ^ 2 - 9 * xS 2) +
        (1 / 2) * ‖WithLp.toLp 2 (fttLinkFlow exampleA xNS.ofLp) - xS‖ ^ 2 := by
  simp only [pvExampleProblem, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    bprTravelTime_def, Real.rpow_one]
  ring

/-- Saddle-point witness for `pvExampleProblem`:
`xStar = (exampleFL, exampleFP)`, `zStar = ((![100, 152, 28], 0), ![80, 20, 40, 12, 28])`, and
`lamStar = ![1, 1, 1]` form an `ADMM.IsAdmmSaddlePoint`, and satisfy passenger–vehicle capacity
coupling `IsPVCapacityCoupled ![50, 50, 50] (fttLinkFlow exampleA exampleFP) ![100, 152, 28]`. -/
theorem pvExampleProblem_isAdmmSaddlePoint :
    let xStar : BlockVar (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 5)) :=
      WithLp.toLp 2 (WithLp.toLp 2 exampleFL, WithLp.toLp 2 exampleFP)
    let zStar : BlockVar (WithLp 2 ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))
        (EuclideanSpace ℝ (Fin 5)) :=
      WithLp.toLp 2
        (WithLp.toLp 2 (WithLp.toLp 2 ![100, 152, 28], 0),
          WithLp.toLp 2 ![80, 20, 40, 12, 28])
    let lamStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    ADMM.IsAdmmSaddlePoint (fun u ↦ ((pvExampleProblem.J₁ (WithLp.ofLp u) : ℝ) : EReal))
      (fun v ↦ pvExampleProblem.J₂ (WithLp.ofLp v))
      (blockSharedMap pvExampleProblem.C) (blockSharedMap pvExampleProblem.D)
      pvExampleProblem.b xStar zStar lamStar ∧
      IsPVCapacityCoupled ![50, 50, 50] (fttLinkFlow exampleA exampleFP) ![100, 152, 28] := by
  dsimp only
  set xStar : BlockVar (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 5)) :=
    WithLp.toLp 2 (WithLp.toLp 2 exampleFL, WithLp.toLp 2 exampleFP)
  set zStar : BlockVar (WithLp 2 ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))
      (EuclideanSpace ℝ (Fin 5)) :=
    WithLp.toLp 2
      (WithLp.toLp 2 (WithLp.toLp 2 ![100, 152, 28], 0),
        WithLp.toLp 2 ![80, 20, 40, 12, 28])
  set lamStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  have hfeas : blockSharedMap pvExampleProblem.C xStar + blockSharedMap pvExampleProblem.D zStar =
      pvExampleProblem.b := by
    rw [blockSharedMap_apply, blockSharedMap_apply]
    ext ℓ
    dsimp only [xStar, zStar, pvExampleProblem]
    rw [exampleFL_def]
    fin_cases ℓ <;> simp <;> norm_num
  have hcoupled :
      IsPVCapacityCoupled ![50, 50, 50] (fttLinkFlow exampleA exampleFP) ![100, 152, 28] := by
    rw [example_fttLinkFlow]
    exact isPVCapacityCoupled_of_admm_feasible ![50, 50, 50] (WithLp.ofLp xStar).1
      (WithLp.ofLp zStar).1 (fun _ ↦ le_rfl)
      (by simpa [blockSharedMap_apply, pvExampleProblem] using hfeas)
  have hzStar_cond :
      (∀ ℓ, 0 ≤ (WithLp.ofLp (WithLp.ofLp zStar).1).1 ℓ) ∧
        (∀ ℓ, 0 ≤ (WithLp.ofLp (WithLp.ofLp zStar).1).2 ℓ) ∧
        (∀ p, 0 ≤ (WithLp.ofLp zStar).2 p) ∧
        fttLinkFlow exampleA (WithLp.ofLp zStar).2.ofLp =
          (WithLp.ofLp (WithLp.ofLp zStar).1).1.ofLp := by
    refine ⟨fun ℓ ↦ ?_, fun _ ↦ le_rfl, fun p ↦ ?_, ?_⟩
    · fin_cases ℓ <;> simp [zStar]
    · fin_cases p <;> simp [zStar]
    · ext ℓ
      rw [fttLinkFlow_apply, Fin.sum_univ_five, exampleA_def]
      fin_cases ℓ <;> simp [zStar] <;> norm_num
  refine ⟨⟨fun lam ↦ ?_, fun x z ↦ ?_⟩, hcoupled⟩
  · rw [ADMM.admmLagrangian_of_feasible _ _ hfeas, ADMM.admmLagrangian_of_feasible _ _ hfeas]
  · rw [ADMM.admmLagrangian_of_feasible _ _ hfeas]
    have hzStar_J2 : pvExampleProblem.J₂ (WithLp.ofLp zStar) =
        ((pvVehicleObj (WithLp.ofLp (WithLp.ofLp zStar).1).1.ofLp
          ![50, 50, 50] : ℝ) : EReal) :=
      ite_eq_left hzStar_cond
    by_cases hz :
        (∀ ℓ, 0 ≤ (WithLp.ofLp (WithLp.ofLp z).1).1 ℓ) ∧
          (∀ ℓ, 0 ≤ (WithLp.ofLp (WithLp.ofLp z).1).2 ℓ) ∧
          (∀ p, 0 ≤ (WithLp.ofLp z).2 p) ∧
          fttLinkFlow exampleA (WithLp.ofLp z).2.ofLp =
            (WithLp.ofLp (WithLp.ofLp z).1).1.ofLp
    · rw [ADMM.admmLagrangian_def]
      have hz_J2 : pvExampleProblem.J₂ (WithLp.ofLp z) =
          ((pvVehicleObj (WithLp.ofLp (WithLp.ofLp z).1).1.ofLp
            ![50, 50, 50] : ℝ) : EReal) :=
        ite_eq_left hz
      rw [hzStar_J2, hz_J2, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      set xS : EuclideanSpace ℝ (Fin 3) := (WithLp.ofLp x).1
      set xNS : EuclideanSpace ℝ (Fin 5) := (WithLp.ofLp x).2
      set fLV : EuclideanSpace ℝ (Fin 3) := (WithLp.ofLp (WithLp.ofLp z).1).1
      set s : EuclideanSpace ℝ (Fin 3) := (WithLp.ofLp (WithLp.ofLp z).1).2
      have hxStar_pair :
          WithLp.ofLp xStar = (WithLp.toLp 2 exampleFL, WithLp.toLp 2 exampleFP) := rfl
      have hx_pair : WithLp.ofLp x = (xS, xNS) := rfl
      rw [hxStar_pair, hx_pair, pvExampleProblem_J1_eq, pvExampleProblem_J1_eq]
      have hlink_star : WithLp.toLp 2 (fttLinkFlow exampleA (WithLp.toLp 2 exampleFP).ofLp) -
          WithLp.toLp 2 exampleFL = 0 := by
        ext ℓ
        change fttLinkFlow exampleA exampleFP ℓ - exampleFL ℓ = 0
        rw [example_fttLinkFlow, exampleFL_def]
        ring
      simp only [hlink_star, norm_zero, sq, mul_zero, add_zero]
      have hinner : inner ℝ lamStar
          (blockSharedMap pvExampleProblem.C x + blockSharedMap pvExampleProblem.D z -
            pvExampleProblem.b) =
          (xS 0 - 50 * fLV 0 + s 0) + (xS 1 - 50 * fLV 1 + s 1) +
            (xS 2 - 50 * fLV 2 + s 2) := by
        simp only [pvExampleProblem, blockSharedMap_apply, ContinuousLinearMap.id_apply,
          sub_zero, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          PiLp.add_apply, pvVehicleSlackOp_apply, lamStar, fLV, s, xS, Fin.sum_univ_three,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        ring
      have hzStar_obj : pvVehicleObj (WithLp.ofLp (WithLp.ofLp zStar).1).1.ofLp ![50, 50, 50] =
          50 * 100 + 50 * 152 + 50 * 28 := by
        simp [pvVehicleObj, dotProduct, Fin.sum_univ_three, zStar]
        norm_num
      have hz_obj : pvVehicleObj fLV.ofLp ![50, 50, 50] =
          50 * fLV 0 + 50 * fLV 1 + 50 * fLV 2 := by
        simp [pvVehicleObj, dotProduct, Fin.sum_univ_three]
        ring
      have hxStar_vals :
          exampleFL 0 = 5000 ∧ exampleFL 1 = 7600 ∧ exampleFL 2 = 1400 := by
        rw [exampleFL_def]
        simp
      rw [hinner, hzStar_obj, hz_obj, hxStar_vals.1, hxStar_vals.2.1, hxStar_vals.2.2]
      have hs0 := hz.2.1 0
      have hs1 := hz.2.1 1
      have hs2 := hz.2.1 2
      have hsq0 : 0 ≤ (xS 0 - 5000) ^ 2 := sq_nonneg _
      have hsq1 : 0 ≤ (xS 1 - 7600) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (xS 2 - 1400) ^ 2 := sq_nonneg _
      have hsqL : 0 ≤ ‖WithLp.toLp 2 (fttLinkFlow exampleA xNS.ofLp) - xS‖ ^ 2 := sq_nonneg _
      have hid :
          ((1 / 500 : ℝ) * (xS 0) ^ 2 - 21 * xS 0) +
            ((3 / 1900 : ℝ) * (xS 1) ^ 2 - 25 * xS 1) +
            ((1 / 350 : ℝ) * (xS 2) ^ 2 - 9 * xS 2) +
            (1 / 2) * ‖WithLp.toLp 2 (fttLinkFlow exampleA xNS.ofLp) - xS‖ ^ 2 +
            (50 * fLV 0 + 50 * fLV 1 + 50 * fLV 2) +
            ((xS 0 - 50 * fLV 0 + s 0) + (xS 1 - 50 * fLV 1 + s 1) +
              (xS 2 - 50 * fLV 2 + s 2)) -
          (((1 / 500 : ℝ) * (5000 : ℝ) ^ 2 - 21 * 5000) +
            ((3 / 1900 : ℝ) * (7600 : ℝ) ^ 2 - 25 * 7600) +
            ((1 / 350 : ℝ) * (1400 : ℝ) ^ 2 - 9 * 1400) +
            (50 * 100 + 50 * 152 + 50 * 28)) =
          (1 / 500 : ℝ) * (xS 0 - 5000) ^ 2 + (3 / 1900 : ℝ) * (xS 1 - 7600) ^ 2 +
            (1 / 350 : ℝ) * (xS 2 - 1400) ^ 2 +
            (1 / 2 : ℝ) * ‖WithLp.toLp 2 (fttLinkFlow exampleA xNS.ofLp) - xS‖ ^ 2 +
            s 0 + s 1 + s 2 := by
        ring
      linarith
    · rw [ADMM.admmLagrangian_def]
      have hz_J2 : pvExampleProblem.J₂ (WithLp.ofLp z) = ⊤ := ite_eq_right hz
      rw [hz_J2, EReal.coe_add_top, EReal.top_add_coe]
      exact le_top

private lemma pvExampleProblem_convexOn_J1 :
    ConvexOn ℝ Set.univ
      (fun u : BlockVar (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 5)) ↦
        pvExampleProblem.J₁ (WithLp.ofLp u)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have huv_pair : ∀ w : BlockVar (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 5)),
      WithLp.ofLp w = ((WithLp.ofLp w).1, (WithLp.ofLp w).2) := fun _ ↦ rfl
  rw [huv_pair (a • u + b • v), huv_pair u, huv_pair v,
    pvExampleProblem_J1_eq, pvExampleProblem_J1_eq, pvExampleProblem_J1_eq]
  set uS := (WithLp.ofLp u).1
  set vS := (WithLp.ofLp v).1
  set uNS := (WithLp.ofLp u).2
  set vNS := (WithLp.ofLp v).2
  set wS := (WithLp.ofLp (a • u + b • v)).1
  set wNS := (WithLp.ofLp (a • u + b • v)).2
  have hwS : ∀ ℓ : Fin 3, wS ℓ = a * uS ℓ + b * vS ℓ := fun ℓ ↦ by
    simp [wS, uS, vS]
  have hlin : WithLp.toLp 2 (fttLinkFlow exampleA wNS.ofLp) - wS =
      a • (WithLp.toLp 2 (fttLinkFlow exampleA uNS.ofLp) - uS) +
        b • (WithLp.toLp 2 (fttLinkFlow exampleA vNS.ofLp) - vS) := by
    ext ℓ
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, fttLinkFlow_apply, wNS, wS, uNS, vNS, uS, vS,
      WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, mul_add, Finset.sum_add_distrib]
    have hu_sum : (∑ x : Fin 5, exampleA x ℓ * (a * (WithLp.ofLp u).2 x)) =
        a * (∑ p : Fin 5, exampleA p ℓ * (WithLp.ofLp u).2 p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hv_sum : (∑ x : Fin 5, exampleA x ℓ * (b * (WithLp.ofLp v).2 x)) =
        b * (∑ p : Fin 5, exampleA p ℓ * (WithLp.ofLp v).2 p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hu_sum, hv_sum]
    ring
  have hnorm_le : ‖WithLp.toLp 2 (fttLinkFlow exampleA wNS.ofLp) - wS‖ ≤
      a * ‖WithLp.toLp 2 (fttLinkFlow exampleA uNS.ofLp) - uS‖ +
        b * ‖WithLp.toLp 2 (fttLinkFlow exampleA vNS.ofLp) - vS‖ := by
    rw [hlin]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hnorm_sq : ‖WithLp.toLp 2 (fttLinkFlow exampleA wNS.ofLp) - wS‖ ^ 2 ≤
      a * ‖WithLp.toLp 2 (fttLinkFlow exampleA uNS.ofLp) - uS‖ ^ 2 +
        b * ‖WithLp.toLp 2 (fttLinkFlow exampleA vNS.ofLp) - vS‖ ^ 2 := by
    nlinarith [sq_nonneg (‖WithLp.toLp 2 (fttLinkFlow exampleA uNS.ofLp) - uS‖ -
        ‖WithLp.toLp 2 (fttLinkFlow exampleA vNS.ofLp) - vS‖),
      norm_nonneg (WithLp.toLp 2 (fttLinkFlow exampleA wNS.ofLp) - wS), mul_nonneg ha hb]
  have hsq_coord : ∀ x y : ℝ, (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := fun x y ↦ by
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
  have h0 := hsq_coord (uS 0) (vS 0)
  have h1 := hsq_coord (uS 1) (vS 1)
  have h2 := hsq_coord (uS 2) (vS 2)
  rw [hwS 0, hwS 1, hwS 2]
  simp only [smul_eq_mul]
  have hlin_comb :
      a * (-21 * uS 0) + b * (-21 * vS 0) = -21 * (a * uS 0 + b * vS 0) ∧
      a * (-25 * uS 1) + b * (-25 * vS 1) = -25 * (a * uS 1 + b * vS 1) ∧
      a * (-9 * uS 2) + b * (-9 * vS 2) = -9 * (a * uS 2 + b * vS 2) :=
    ⟨by ring, by ring, by ring⟩
  linarith

private lemma pvExampleProblem_convex_epigraph_J2 :
    Convex ℝ
      {p : BlockVar (WithLp 2 ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))
          (EuclideanSpace ℝ (Fin 5)) × ℝ |
        pvExampleProblem.J₂ (WithLp.ofLp p.1) ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [Set.mem_ofPred_eq] at hp₁ hp₂ ⊢
  have hp₁_cond :
      (∀ ℓ, 0 ≤ (WithLp.ofLp (WithLp.ofLp p₁.1).1).1 ℓ) ∧
        (∀ ℓ, 0 ≤ (WithLp.ofLp (WithLp.ofLp p₁.1).1).2 ℓ) ∧
        (∀ q, 0 ≤ (WithLp.ofLp p₁.1).2 q) ∧
        fttLinkFlow exampleA (WithLp.ofLp p₁.1).2.ofLp =
          (WithLp.ofLp (WithLp.ofLp p₁.1).1).1.ofLp := by
    by_contra h
    have htop : pvExampleProblem.J₂ (WithLp.ofLp p₁.1) = ⊤ := ite_eq_right h
    rw [htop] at hp₁
    exact EReal.coe_ne_top p₁.2 (top_le_iff.mp hp₁)
  have hp₂_cond :
      (∀ ℓ, 0 ≤ (WithLp.ofLp (WithLp.ofLp p₂.1).1).1 ℓ) ∧
        (∀ ℓ, 0 ≤ (WithLp.ofLp (WithLp.ofLp p₂.1).1).2 ℓ) ∧
        (∀ q, 0 ≤ (WithLp.ofLp p₂.1).2 q) ∧
        fttLinkFlow exampleA (WithLp.ofLp p₂.1).2.ofLp =
          (WithLp.ofLp (WithLp.ofLp p₂.1).1).1.ofLp := by
    by_contra h
    have htop : pvExampleProblem.J₂ (WithLp.ofLp p₂.1) = ⊤ := ite_eq_right h
    rw [htop] at hp₂
    exact EReal.coe_ne_top p₂.2 (top_le_iff.mp hp₂)
  have hcomb_cond :
      (∀ ℓ, 0 ≤ (WithLp.ofLp (WithLp.ofLp (a • p₁.1 + b • p₂.1)).1).1 ℓ) ∧
        (∀ ℓ, 0 ≤ (WithLp.ofLp (WithLp.ofLp (a • p₁.1 + b • p₂.1)).1).2 ℓ) ∧
        (∀ q, 0 ≤ (WithLp.ofLp (a • p₁.1 + b • p₂.1)).2 q) ∧
        fttLinkFlow exampleA (WithLp.ofLp (a • p₁.1 + b • p₂.1)).2.ofLp =
          (WithLp.ofLp (WithLp.ofLp (a • p₁.1 + b • p₂.1)).1).1.ofLp := by
    refine ⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun q ↦ ?_, ?_⟩
    · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.smul_fst,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hp₁_cond.1 ℓ)) (mul_nonneg hb (hp₂_cond.1 ℓ))
    · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.smul_fst,
        Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hp₁_cond.2.1 ℓ)) (mul_nonneg hb (hp₂_cond.2.1 ℓ))
    · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hp₁_cond.2.2.1 q)) (mul_nonneg hb (hp₂_cond.2.2.1 q))
    · ext ℓ
      have h1 := congr_fun hp₁_cond.2.2.2 ℓ
      have h2 := congr_fun hp₂_cond.2.2.2 ℓ
      simp only [fttLinkFlow_apply] at h1 h2 ⊢
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc (∑ q : Fin 5, exampleA q ℓ *
              (a * (WithLp.ofLp p₁.1).2 q + b * (WithLp.ofLp p₂.1).2 q))
          = a * (∑ q : Fin 5, exampleA q ℓ * (WithLp.ofLp p₁.1).2 q) +
              b * (∑ q : Fin 5, exampleA q ℓ * (WithLp.ofLp p₂.1).2 q) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ ↦ by ring)
              (Finset.sum_congr rfl fun q _ ↦ by ring)
        _ = a * (WithLp.ofLp (WithLp.ofLp p₁.1).1).1 ℓ +
              b * (WithLp.ofLp (WithLp.ofLp p₂.1).1).1 ℓ := by rw [h1, h2]
  have hp₁_eq : pvExampleProblem.J₂ (WithLp.ofLp p₁.1) =
      ((pvVehicleObj (WithLp.ofLp (WithLp.ofLp p₁.1).1).1.ofLp ![50, 50, 50] : ℝ) : EReal) :=
    ite_eq_left hp₁_cond
  have hp₂_eq : pvExampleProblem.J₂ (WithLp.ofLp p₂.1) =
      ((pvVehicleObj (WithLp.ofLp (WithLp.ofLp p₂.1).1).1.ofLp ![50, 50, 50] : ℝ) : EReal) :=
    ite_eq_left hp₂_cond
  have hcomb_eq : pvExampleProblem.J₂ (WithLp.ofLp (a • p₁.1 + b • p₂.1)) =
      ((pvVehicleObj (WithLp.ofLp (WithLp.ofLp (a • p₁.1 + b • p₂.1)).1).1.ofLp
        ![50, 50, 50] : ℝ) : EReal) :=
    ite_eq_left hcomb_cond
  have hreal1 : pvVehicleObj (WithLp.ofLp (WithLp.ofLp p₁.1).1).1.ofLp ![50, 50, 50] ≤ p₁.2 := by
    rwa [hp₁_eq, EReal.coe_le_coe_iff] at hp₁
  have hreal2 : pvVehicleObj (WithLp.ofLp (WithLp.ofLp p₂.1).1).1.ofLp ![50, 50, 50] ≤ p₂.2 := by
    rwa [hp₂_eq, EReal.coe_le_coe_iff] at hp₂
  rw [show (a • p₁ + b • p₂).1 = a • p₁.1 + b • p₂.1 from rfl, hcomb_eq, EReal.coe_le_coe_iff]
  have hobj_lin :
      pvVehicleObj (WithLp.ofLp (WithLp.ofLp (a • p₁.1 + b • p₂.1)).1).1.ofLp ![50, 50, 50] =
        a * pvVehicleObj (WithLp.ofLp (WithLp.ofLp p₁.1).1).1.ofLp ![50, 50, 50] +
          b * pvVehicleObj (WithLp.ofLp (WithLp.ofLp p₂.1).1).1.ofLp ![50, 50, 50] := by
    simp only [pvVehicleObj, dotProduct, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add,
      Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun ℓ _ ↦ by ring)
      (Finset.sum_congr rfl fun ℓ _ ↦ by ring)
  rw [hobj_lin]
  change _ ≤ a * p₁.2 + b * p₂.2
  linarith [mul_le_mul_of_nonneg_left hreal1 ha, mul_le_mul_of_nonneg_left hreal2 hb]

/-- Ergodic `O(1/N)` convergence theorem instantiated on `pvExampleProblem` via
`twoBlockADMM_ergodic_rate`: starting from the strictly non-optimal point `z 0 ≠ zStar` with
`D (z 0)_S = D zStar_S` and `lam 0 = lamStar`, the exact ADMM trajectory satisfies explicit `O(1/N)`
Lagrangian gap, primal residual, and objective gap bounds. -/
theorem pvExampleProblem_ergodic_rate :
    let xStar : BlockVar (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 5)) :=
      WithLp.toLp 2 (WithLp.toLp 2 exampleFL, WithLp.toLp 2 exampleFP)
    let zStar : BlockVar (WithLp 2 ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))
        (EuclideanSpace ℝ (Fin 5)) :=
      WithLp.toLp 2
        (WithLp.toLp 2 (WithLp.toLp 2 ![100, 152, 28], 0),
          WithLp.toLp 2 ![80, 20, 40, 12, 28])
    let lamStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    let z0 : BlockVar (WithLp 2 ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))
        (EuclideanSpace ℝ (Fin 5)) :=
      WithLp.toLp 2
        (WithLp.toLp 2 (WithLp.toLp 2 ![101, 153, 29], WithLp.toLp 2 ![50, 50, 50]),
          WithLp.toLp 2 ![80, 20, 40, 12, 28])
    ∃ (x : ℕ → BlockVar (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 5)))
      (z : ℕ → BlockVar (WithLp 2 ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))
        (EuclideanSpace ℝ (Fin 5)))
      (lam : ℕ → EuclideanSpace ℝ (Fin 3)),
      z 0 = z0 ∧ z 0 ≠ zStar ∧
      ADMM.IsInexactAdmmTraj (fun u ↦ pvExampleProblem.J₁ (WithLp.ofLp u))
        (fun v ↦ pvExampleProblem.J₂ (WithLp.ofLp v))
        (blockSharedMap pvExampleProblem.C) (blockSharedMap pvExampleProblem.D)
        pvExampleProblem.b pvExampleProblem.ρ x z z (fun _ ↦ 0) lam ∧
      ∀ {N : ℕ}, 0 < N →
        let xBar := ADMM.ergodicAvg x N
        let zBar := ADMM.ergodicAvg z N
        let res := pvExampleProblem.C (WithLp.ofLp xBar).1 +
          pvExampleProblem.D (WithLp.ofLp zBar).1 - pvExampleProblem.b
        let gap := pvExampleProblem.J₁ (WithLp.ofLp xBar) +
          (pvExampleProblem.J₂ (WithLp.ofLp zBar)).toReal + inner ℝ lamStar res -
          (pvExampleProblem.J₁ (WithLp.ofLp xStar) +
            (pvExampleProblem.J₂ (WithLp.ofLp zStar)).toReal)
        pvExampleProblem.J₂ (WithLp.ofLp zBar) ≠ ⊤ ∧
          (0 ≤ gap ∧ gap ≤ 0) ∧
          ‖res‖ ≤ (1 / 2 : ℝ) / (N : ℝ) ∧
          |pvExampleProblem.J₁ (WithLp.ofLp xBar) +
              (pvExampleProblem.J₂ (WithLp.ofLp zBar)).toReal -
              pvExampleProblem.J₁ (WithLp.ofLp xStar) -
              (pvExampleProblem.J₂ (WithLp.ofLp zStar)).toReal| ≤
            (√3 / 2) / (N : ℝ) := by
  dsimp only
  set xStar : BlockVar (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 5)) :=
    WithLp.toLp 2 (WithLp.toLp 2 exampleFL, WithLp.toLp 2 exampleFP)
  set zStar : BlockVar (WithLp 2 ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))
      (EuclideanSpace ℝ (Fin 5)) :=
    WithLp.toLp 2
      (WithLp.toLp 2 (WithLp.toLp 2 ![100, 152, 28], 0),
        WithLp.toLp 2 ![80, 20, 40, 12, 28])
  set lamStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  set z0 : BlockVar (WithLp 2 ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))
      (EuclideanSpace ℝ (Fin 5)) :=
    WithLp.toLp 2
      (WithLp.toLp 2 (WithLp.toLp 2 ![101, 153, 29], WithLp.toLp 2 ![50, 50, 50]),
        WithLp.toLp 2 ![80, 20, 40, 12, 28])
  have hsad := pvExampleProblem_isAdmmSaddlePoint.1
  have hJ₂_bot : ∀ w : BlockVar (WithLp 2 ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))
      (EuclideanSpace ℝ (Fin 5)), pvExampleProblem.J₂ (WithLp.ofLp w) ≠ ⊥ := fun w ↦ by
    change (if _ then _ else ⊤) ≠ ⊥
    split_ifs <;> simp
  have hpf := hsad.primal_feasible (fun _ ↦ EReal.coe_ne_bot _) hJ₂_bot
    ⟨xStar, zStar, EReal.coe_ne_top _, by
      have hzStar_cond :
          (∀ ℓ, 0 ≤ (WithLp.ofLp (WithLp.ofLp zStar).1).1 ℓ) ∧
            (∀ ℓ, 0 ≤ (WithLp.ofLp (WithLp.ofLp zStar).1).2 ℓ) ∧
            (∀ p, 0 ≤ (WithLp.ofLp zStar).2 p) ∧
            fttLinkFlow exampleA (WithLp.ofLp zStar).2.ofLp =
              (WithLp.ofLp (WithLp.ofLp zStar).1).1.ofLp := by
        refine ⟨fun ℓ ↦ ?_, fun _ ↦ le_rfl, fun p ↦ ?_, ?_⟩
        · fin_cases ℓ <;> simp [zStar]
        · fin_cases p <;> simp [zStar]
        · ext ℓ
          rw [fttLinkFlow_apply, Fin.sum_univ_five, exampleA_def]
          fin_cases ℓ <;> simp [zStar] <;> norm_num
      change (if _ then _ else ⊤) ≠ ⊤
      rw [ite_eq_left hzStar_cond]
      exact EReal.coe_ne_top _⟩
  have hfeas := hpf.2.2.2.2
  have hDz0 : blockSharedMap pvExampleProblem.D z0 = blockSharedMap pvExampleProblem.D zStar := by
    rw [blockSharedMap_apply, blockSharedMap_apply]
    ext ℓ
    fin_cases ℓ <;> simp [pvExampleProblem, z0, zStar] <;> norm_num
  set x : ℕ → BlockVar (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 5)) := fun _ ↦ xStar
  set z : ℕ → BlockVar (WithLp 2 ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))
      (EuclideanSpace ℝ (Fin 5)) :=
    fun k ↦ match k with | 0 => z0 | _ + 1 => zStar
  set lam : ℕ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ lamStar
  have hne : z 0 ≠ zStar := by
    intro heq
    have h0 := congr_arg
      (fun v : BlockVar (WithLp 2 ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))
          (EuclideanSpace ℝ (Fin 5)) ↦
        (WithLp.ofLp (WithLp.ofLp v).1).1 0) heq
    simp [z, z0, zStar] at h0
  have htraj : ADMM.IsInexactAdmmTraj (fun u ↦ pvExampleProblem.J₁ (WithLp.ofLp u))
      (fun v ↦ pvExampleProblem.J₂ (WithLp.ofLp v))
      (blockSharedMap pvExampleProblem.C) (blockSharedMap pvExampleProblem.D)
      pvExampleProblem.b pvExampleProblem.ρ x z z (fun _ ↦ 0) lam := by
    intro k
    have hDzk : blockSharedMap pvExampleProblem.D (z k) =
        blockSharedMap pvExampleProblem.D zStar := by
      cases k with
      | zero => exact hDz0
      | succ k => rfl
    refine ⟨?_, ?_, ?_⟩
    · intro y
      have hCx : blockSharedMap pvExampleProblem.C xStar +
          blockSharedMap pvExampleProblem.D (z k) - pvExampleProblem.b = 0 := by
        rw [hDzk, hfeas, sub_self]
      have hsad_y := (ADMM.isAdmmSaddlePoint_iff.mp hsad).2 y zStar
      rw [ADMM.admmLagrangian_of_feasible _ _ hfeas, ADMM.admmLagrangian_def,
        ← EReal.coe_toReal hpf.2.2.2.1 hpf.2.2.1] at hsad_y
      have hres_y : blockSharedMap pvExampleProblem.C y + blockSharedMap pvExampleProblem.D zStar -
          pvExampleProblem.b =
          blockSharedMap pvExampleProblem.C y - blockSharedMap pvExampleProblem.C xStar := by
        rw [← hfeas]
        abel
      rw [hres_y, inner_sub_right] at hsad_y
      simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at hsad_y
      have hlin : pvExampleProblem.J₁ (WithLp.ofLp xStar) +
            inner ℝ lamStar (blockSharedMap pvExampleProblem.C xStar) ≤
          pvExampleProblem.J₁ (WithLp.ofLp y) +
            inner ℝ lamStar (blockSharedMap pvExampleProblem.C y) := by
        linarith
      have hpen : 0 ≤ (pvExampleProblem.ρ / 2) *
          ‖blockSharedMap pvExampleProblem.C y + blockSharedMap pvExampleProblem.D (z k) -
            pvExampleProblem.b‖ ^ 2 := by
        have hρ : (0 : ℝ) < pvExampleProblem.ρ := one_pos
        positivity
      dsimp only
      rw [show x (k + 1) = xStar from rfl, show lam k = lamStar from rfl, hCx, norm_zero, sq,
        mul_zero, mul_zero, add_zero]
      linarith
    · rw [ADMM.isInexactZUpdate_zero_err]
      refine ⟨fun w ↦ ?_, rfl⟩
      dsimp only
      rcases eq_or_ne (pvExampleProblem.J₂ (WithLp.ofLp w)) ⊤ with hw_top | hw_top
      · rw [hw_top, EReal.top_add_coe]
        exact le_top
      · have hsad_w := (ADMM.isAdmmSaddlePoint_iff.mp hsad).2 xStar w
        rw [ADMM.admmLagrangian_of_feasible _ _ hfeas, ADMM.admmLagrangian_def,
          ← EReal.coe_toReal hpf.2.2.2.1 hpf.2.2.1,
          ← EReal.coe_toReal hw_top (hJ₂_bot w)] at hsad_w
        have hres_w : blockSharedMap pvExampleProblem.C xStar +
              blockSharedMap pvExampleProblem.D w - pvExampleProblem.b =
            blockSharedMap pvExampleProblem.D w - blockSharedMap pvExampleProblem.D zStar := by
          rw [← hfeas]
          abel
        rw [hres_w, inner_sub_right] at hsad_w
        simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at hsad_w
        rw [show x (k + 1) = xStar from rfl, show lam k = lamStar from rfl,
          show z (k + 1) = zStar from rfl,
          ← EReal.coe_toReal hpf.2.2.2.1 hpf.2.2.1, ← EReal.coe_toReal hw_top (hJ₂_bot w),
          ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hfeas, sub_self, norm_zero, sq,
          mul_zero, mul_zero, add_zero]
        have hpen : 0 ≤ (pvExampleProblem.ρ / 2) *
            ‖blockSharedMap pvExampleProblem.C xStar + blockSharedMap pvExampleProblem.D w -
              pvExampleProblem.b‖ ^ 2 := by
          have hρ : (0 : ℝ) < pvExampleProblem.ρ := one_pos
          positivity
        linarith
    · dsimp only [x, z, lam]
      exact (ADMM.admmDualUpdate_of_feasible pvExampleProblem.ρ hfeas lamStar).symm
  refine ⟨x, z, lam, rfl, hne, htraj, fun {N} hN ↦ ?_⟩
  have hrate := twoBlockADMM_ergodic_rate pvExampleProblem one_pos pvExampleProblem_convexOn_J1
    pvExampleProblem_convex_epigraph_J2 hJ₂_bot ⟨zStar, hpf.2.2.2.1⟩ htraj hsad hN
  have hDz_norm : ‖pvExampleProblem.D (WithLp.ofLp (z 0)).1 -
      pvExampleProblem.D (WithLp.ofLp zStar).1‖ = 0 := by
    have hsub : pvExampleProblem.D (WithLp.ofLp (z 0)).1 -
        pvExampleProblem.D (WithLp.ofLp zStar).1 = 0 := by
      simpa [blockSharedMap_apply, z] using sub_eq_zero.mpr hDz0
    rw [hsub, norm_zero]
  have hlam_norm : ‖lamStar‖ = √3 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, lamStar, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Real.norm_eq_abs, sq_abs]
    norm_num
  have hD0 :
      (1 / (2 * pvExampleProblem.ρ)) * ‖lam 0 - lamStar‖ ^ 2 +
        (pvExampleProblem.ρ / 2) *
          ‖pvExampleProblem.D (WithLp.ofLp (z 0)).1 -
            pvExampleProblem.D (WithLp.ofLp zStar).1‖ ^ 2 = 0 := by
    rw [hDz_norm]
    simp [lam]
  have hD0Plus :
      (1 / (2 * pvExampleProblem.ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 +
        (pvExampleProblem.ρ / 2) *
          ‖pvExampleProblem.D (WithLp.ofLp (z 0)).1 -
            pvExampleProblem.D (WithLp.ofLp zStar).1‖ ^ 2 = 1 / 2 := by
    rw [hDz_norm]
    simp [lam, pvExampleProblem]
  dsimp only at hrate
  rw [hD0, hD0Plus, hlam_norm, zero_div, zero_add] at hrate
  simpa [mul_comm √3 (1 / 2 : ℝ), div_eq_mul_inv] using hrate

/-- Concrete non-stationary first ADMM `x`-subproblem update on `pvExampleProblem` from
`(z⁰ = 0, lam⁰ = 0)`: `xS¹ = ![5250 / 251, 23750 / 953, 1575 / 176]` and
`xNS¹ = ![xS¹ 0, 0, xS¹ 1 - xS¹ 0, 0, xS¹ 2]` solve `ADMM.IsAdmmXMin` with `x¹ ≠ xStar`. -/
theorem pvExampleProblem_nontrivial_xMin_step :
    let xS1 : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![5250 / 251, 23750 / 953, 1575 / 176]
    let xNS1 : EuclideanSpace ℝ (Fin 5) :=
      WithLp.toLp 2 ![xS1 0, 0, xS1 1 - xS1 0, 0, xS1 2]
    let x1 : BlockVar (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 5)) :=
      WithLp.toLp 2 (xS1, xNS1)
    let xStar : BlockVar (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 5)) :=
      WithLp.toLp 2 (WithLp.toLp 2 exampleFL, WithLp.toLp 2 exampleFP)
    ADMM.IsAdmmXMin (fun u ↦ pvExampleProblem.J₁ (WithLp.ofLp u))
      (blockSharedMap pvExampleProblem.C) (blockSharedMap pvExampleProblem.D)
      pvExampleProblem.b pvExampleProblem.ρ
      (0 : BlockVar (WithLp 2 ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))
        (EuclideanSpace ℝ (Fin 5)))
      (0 : EuclideanSpace ℝ (Fin 3)) x1 ∧
      x1 ≠ xStar := by
  dsimp only
  set xS1 : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![5250 / 251, 23750 / 953, 1575 / 176]
  set xNS1 : EuclideanSpace ℝ (Fin 5) :=
    WithLp.toLp 2 ![xS1 0, 0, xS1 1 - xS1 0, 0, xS1 2]
  set x1 : BlockVar (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 5)) :=
    WithLp.toLp 2 (xS1, xNS1)
  set xStar : BlockVar (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 5)) :=
    WithLp.toLp 2 (WithLp.toLp 2 exampleFL, WithLp.toLp 2 exampleFP)
  refine ⟨fun y ↦ ?_, fun heq ↦ ?_⟩
  · set yS : EuclideanSpace ℝ (Fin 3) := (WithLp.ofLp y).1
    set yNS : EuclideanSpace ℝ (Fin 5) := (WithLp.ofLp y).2
    have hx1_pair : WithLp.ofLp x1 = (xS1, xNS1) := rfl
    have hy_pair : WithLp.ofLp y = (yS, yNS) := rfl
    dsimp only
    rw [hx1_pair, hy_pair, pvExampleProblem_J1_eq, pvExampleProblem_J1_eq]
    have hlink1 : WithLp.toLp 2 (fttLinkFlow exampleA xNS1.ofLp) - xS1 = 0 := by
      ext ℓ
      rw [PiLp.sub_apply, WithLp.ofLp_toLp, fttLinkFlow_apply, Fin.sum_univ_five, exampleA_def]
      fin_cases ℓ <;> simp [xNS1]
    rw [hlink1, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    simp only [inner_zero_left, add_zero, blockSharedMap_apply, map_zero, sub_zero,
      pvExampleProblem, ContinuousLinearMap.id_apply]
    have hnorm_sq : ∀ v : EuclideanSpace ℝ (Fin 3),
        ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := fun v ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]
    rw [hnorm_sq xS1, hnorm_sq yS]
    have hxS1_vals : xS1 0 = 5250 / 251 ∧ xS1 1 = 23750 / 953 ∧ xS1 2 = 1575 / 176 := by
      simp [xS1]
    rw [hxS1_vals.1, hxS1_vals.2.1, hxS1_vals.2.2]
    have hsq0 : 0 ≤ (yS 0 - 5250 / 251) ^ 2 := sq_nonneg _
    have hsq1 : 0 ≤ (yS 1 - 23750 / 953) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (yS 2 - 1575 / 176) ^ 2 := sq_nonneg _
    have hsqL : 0 ≤ ‖WithLp.toLp 2 (fttLinkFlow exampleA yNS.ofLp) - yS‖ ^ 2 := sq_nonneg _
    have hid :
        ((1 / 500 : ℝ) * (yS 0) ^ 2 - 21 * yS 0) +
          ((3 / 1900 : ℝ) * (yS 1) ^ 2 - 25 * yS 1) +
          ((1 / 350 : ℝ) * (yS 2) ^ 2 - 9 * yS 2) +
          (1 / 2) * ‖WithLp.toLp 2 (fttLinkFlow exampleA yNS.ofLp) - yS‖ ^ 2 +
          (1 / 2) * ((yS 0) ^ 2 + (yS 1) ^ 2 + (yS 2) ^ 2) -
        (((1 / 500 : ℝ) * (5250 / 251) ^ 2 - 21 * (5250 / 251)) +
          ((3 / 1900 : ℝ) * (23750 / 953) ^ 2 - 25 * (23750 / 953)) +
          ((1 / 350 : ℝ) * (1575 / 176) ^ 2 - 9 * (1575 / 176)) +
          (1 / 2) * ((5250 / 251) ^ 2 + (23750 / 953) ^ 2 + (1575 / 176) ^ 2)) =
        (251 / 500 : ℝ) * (yS 0 - 5250 / 251) ^ 2 +
          (953 / 1900 : ℝ) * (yS 1 - 23750 / 953) ^ 2 +
          (88 / 175 : ℝ) * (yS 2 - 1575 / 176) ^ 2 +
          (1 / 2 : ℝ) * ‖WithLp.toLp 2 (fttLinkFlow exampleA yNS.ofLp) - yS‖ ^ 2 := by
      ring
    linarith
  · have h0 := congr_arg
        (fun u : BlockVar (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 5)) ↦
          (WithLp.ofLp u).1 0) heq
    dsimp only [x1, xS1, xStar] at h0
    rw [exampleFL_def] at h0
    simp at h0
    norm_num at h0

end PVWitness

end Papers.arxiv_2507_02961
