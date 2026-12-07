module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhun Gou, Nan-Jing Huang, Jian-Hao Kang,
   Jen-Chih Yao, "Nash Equilibria of Noncooperative/Mixed Differential Games with Density
   Constraints in Infinite Dimensions", arXiv:2508.07623 (v2), https://arxiv.org/abs/2508.07623.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2508_07623.Spaces

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Backward Operator Equations, Game Operators, and Equilibrium Formulations

This module develops market payoff maps, weighted aggregate payoffs, backward operator-valued
differential equations, adjoint payoff representations, noncooperative and mixed block operators,
and equilibrium and variational inequality formulations for noncooperative and mixed differential
games with density constraints in infinite dimensions, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_07623.marketPayoff`, `Papers.arxiv_2508_07623.payoffVector`,
  `Papers.arxiv_2508_07623.updateMarketStrategy`, `Papers.arxiv_2508_07623.playerPayoffMap`,
  `Papers.arxiv_2508_07623.owap`:
  market value functions, unilateral strategy updates, player payoff maps, and weighted aggregate
  payoffs.
- `Papers.arxiv_2508_07623.IsBackwardStrongSolution`,
  `Papers.arxiv_2508_07623.backwardDriftCurve`,
  `Papers.arxiv_2508_07623.existsUnique_backwardStrongSolution`,
  `Papers.arxiv_2508_07623.backwardOperator`,
  `Papers.arxiv_2508_07623.marketPayoff_eq_backwardRepresentation`:
  backward operator-valued differential equation strong solutions, equivalence with the operator
  Bochner integral equation, unique existence, and adjoint value representation.
- `Papers.arxiv_2508_07623.gamePayoffConst`, `Papers.arxiv_2508_07623.nneBlockEntry`,
  `Papers.arxiv_2508_07623.nneGameOperator`,
  `Papers.arxiv_2508_07623.payoffVector_eq_nneGameOperator_add`,
  `Papers.arxiv_2508_07623.mneDiagCurve`, `Papers.arxiv_2508_07623.mneBlockEntry`,
  `Papers.arxiv_2508_07623.mneGameOperator`,
  `Papers.arxiv_2508_07623.inner_playerPayoffMap_sub_eq`:
  constant payoff vector `Q`, block operators `P` and `P^{\mathrm{MNE}}` for noncooperative and
  mixed differential games, affine payoff representation, and exact second-order payoff expansion.
- `Papers.arxiv_2508_07623.IsNNE`, `Papers.arxiv_2508_07623.IsStrongNNE`,
  `Papers.arxiv_2508_07623.IsMNE`, `Papers.arxiv_2508_07623.IsFullPotentialGame`,
  `Papers.arxiv_2508_07623.IsComponentwiseNNEVI`, `Papers.arxiv_2508_07623.IsNNEVI`,
  `Papers.arxiv_2508_07623.IsMNEVI`, `Papers.arxiv_2508_07623.IsCoerciveOperator`,
  `Papers.arxiv_2508_07623.IsNegativeDefiniteOperator`:
  equilibrium concepts, infinite-dimensional full potential games, uniqueness of full potentials
  up to constants on `U^n`, variational inequality characterizations, and operator definiteness.

## Source correspondence

Anchored to `Gou-2025_Cournot_game.tex` (`arXiv:2508.07623v2`):

- Eq. (4), Eq. (5), and Remark 2.1:
  `marketPayoff`, `payoffVector`, `updateMarketStrategy`, `playerPayoffMap`, `owap`.
- Problem 2.1, Problem 2.2, Definition 2.1:
  `IsNNE`, `IsStrongNNE`, `IsMNE`, `IsFullPotentialGame`,
  `sub_eq_sub_of_hasFDerivAt_admissibleMarketSet`.
- Problem 3.1, Definition 3.1, Theorem 3.2,
  Theorem 3.3 (Eq. (11)), Eq. (12), Problem 3.2,
  Assumption 3.1:
  `IsComponentwiseNNEVI`, `IsBackwardStrongSolution`, `isBackwardStrongSolution_iff_iccIntegral`,
  `existsUnique_backwardStrongSolution`, `backwardOperator`,
  `marketPayoff_eq_backwardRepresentation`, `gamePayoffConst`, `nneBlockEntry`, `nneGameOperator`,
  `payoffVector_eq_nneGameOperator_add`, `IsNNEVI`, `IsCoerciveOperator`,
  `opNorm_pos_of_isCoerciveOperator`.
- Section 4 operator `\mathfrak{P}_i(t)` and Problem 4.1:
  `mneDiagCurve`, `mneBlockEntry`, `mneGameOperator`, `inner_playerPayoffMap_eq`,
  `inner_playerPayoffMap_sub_eq`, `IsMNEVI`, `IsNegativeDefiniteOperator`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2508_07623

/-! ### Value Function, Payoff Vector, Player Payoff Map, and OWAP -/

/-- Value function (payoff profile) `\widehat{V}_i ∈ H` in market `i` under strategy profile `u`:
`\alpha_i + ∫_s^T (E_i(t) X_i(t) + F_i(t) u_i) dt + G_i X_i(T)`. -/
@[expose]
noncomputable def marketPayoff {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) (i : Fin n) : SpatialL2 a b :=
  let X := stateTrajectory G hsT u i
  let integrand : C(Icc s T, SpatialL2 a b) :=
    ⟨fun t ↦ G.runningStatePayoff i t (X t) + G.runningControlPayoff i t (u i),
      (isBoundedBilinearMap_apply.continuous.comp
        ((G.runningStatePayoff i).continuous.prodMk X.continuous)).add
        ((ContinuousLinearMap.apply ℝ (SpatialL2 a b) (u i)).continuous.comp
          (G.runningControlPayoff i).continuous)⟩
  G.basePayoff i + iccIntegral hsT integrand s T + G.terminalPayoff i (X ⟨T, right_mem_Icc.mpr hsT⟩)

/-- Definitional unfolding of `marketPayoff`. -/
theorem marketPayoff_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) (i : Fin n) :
    marketPayoff G hsT u i =
      G.basePayoff i +
        iccIntegral hsT
          ⟨fun t ↦ G.runningStatePayoff i t (stateTrajectory G hsT u i t) +
            G.runningControlPayoff i t (u i),
            (isBoundedBilinearMap_apply.continuous.comp
              ((G.runningStatePayoff i).continuous.prodMk
                (stateTrajectory G hsT u i).continuous)).add
              ((ContinuousLinearMap.apply ℝ (SpatialL2 a b) (u i)).continuous.comp
                (G.runningControlPayoff i).continuous)⟩ s T +
        G.terminalPayoff i (stateTrajectory G hsT u i ⟨T, right_mem_Icc.mpr hsT⟩) :=
  rfl

/-- Bundled market payoff vector `\widehat{V} = (\widehat{V}_1, ..., \widehat{V}_n) ∈ H^n`. -/
@[expose]
noncomputable def payoffVector {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) : MarketL2 a b n :=
  WithLp.toLp 2 (fun i ↦ marketPayoff G hsT u i)

/-- Definitional unfolding of `payoffVector`. -/
theorem payoffVector_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) :
    payoffVector G hsT u = WithLp.toLp 2 (fun i ↦ marketPayoff G hsT u i) :=
  rfl

@[simp, grind =]
theorem payoffVector_apply {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) (i : Fin n) :
    payoffVector G hsT u i = marketPayoff G hsT u i :=
  rfl

/-- Unilateral deviation strategy profile updating coordinate `i` of `u : MarketL2 a b n` to
`v_i : SpatialL2 a b`. -/
@[expose]
noncomputable def updateMarketStrategy {a b : ℝ} {n : ℕ} (u : MarketL2 a b n) (i : Fin n)
    (v_i : SpatialL2 a b) : MarketL2 a b n :=
  WithLp.toLp 2 (Function.update u.ofLp i v_i)

/-- Definitional unfolding of `updateMarketStrategy`. -/
theorem updateMarketStrategy_def {a b : ℝ} {n : ℕ} (u : MarketL2 a b n) (i : Fin n)
    (v_i : SpatialL2 a b) :
    updateMarketStrategy u i v_i = WithLp.toLp 2 (Function.update u.ofLp i v_i) :=
  rfl

@[simp, grind =]
theorem updateMarketStrategy_same {a b : ℝ} {n : ℕ} (u : MarketL2 a b n) (i : Fin n)
    (v_i : SpatialL2 a b) :
    updateMarketStrategy u i v_i i = v_i := by
  change Function.update u.ofLp i v_i i = v_i
  exact Function.update_self i v_i u.ofLp

@[simp, grind =]
theorem updateMarketStrategy_ne {a b : ℝ} {n : ℕ} (u : MarketL2 a b n) {i j : Fin n}
    (v_i : SpatialL2 a b) (hji : j ≠ i) :
    updateMarketStrategy u i v_i j = u j := by
  change Function.update u.ofLp i v_i j = u.ofLp j
  exact Function.update_of_ne hji v_i u.ofLp

@[simp, grind =]
theorem updateMarketStrategy_self {a b : ℝ} {n : ℕ} (u : MarketL2 a b n) (i : Fin n) :
    updateMarketStrategy u i (u i) = u := by
  ext j
  rcases eq_or_ne j i with rfl | hne
  · simp
  · simp [hne]

/-- If `u ∈ admissibleMarketSet a b n` and `v_i ∈ admissibleDensitySet a b`, then the unilaterally
updated profile `updateMarketStrategy u i v_i` belongs to `admissibleMarketSet a b n`. -/
theorem updateMarketStrategy_mem_admissibleMarketSet {a b : ℝ} {n : ℕ} {u : MarketL2 a b n}
    (hu : u ∈ admissibleMarketSet a b n) (i : Fin n) {v_i : SpatialL2 a b}
    (hv : v_i ∈ admissibleDensitySet a b) :
    updateMarketStrategy u i v_i ∈ admissibleMarketSet a b n := by
  rw [mem_admissibleMarketSet_iff] at hu ⊢
  intro j
  rcases eq_or_ne j i with rfl | hne
  · simpa using hv
  · simpa [hne] using hu j

/-- Player `i`'s payoff map `J_i(v_i)` holding rival market strategies `u_j` (`j ≠ i`) fixed. -/
@[expose]
noncomputable def playerPayoffMap {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) (i : Fin n) (v_i : SpatialL2 a b) : SpatialL2 a b :=
  marketPayoff G hsT (updateMarketStrategy u i v_i) i

/-- Definitional unfolding of `playerPayoffMap`. -/
theorem playerPayoffMap_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) (i : Fin n) (v_i : SpatialL2 a b) :
    playerPayoffMap G hsT u i v_i = marketPayoff G hsT (updateMarketStrategy u i v_i) i :=
  rfl

@[simp, grind =]
theorem playerPayoffMap_self {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) (i : Fin n) :
    playerPayoffMap G hsT u i (u i) = marketPayoff G hsT u i := by
  simp [playerPayoffMap_def G hsT u i (u i)]

/-- Weighted aggregate payoff `\langle u, V \rangle_{H^n}` across all markets (called OWAP at an
equilibrium pair). -/
@[expose]
noncomputable def owap {a b : ℝ} {n : ℕ} (u V : MarketL2 a b n) : ℝ :=
  ⟪u, V⟫

/-- Definitional unfolding of `owap`. -/
theorem owap_def {a b : ℝ} {n : ℕ} (u V : MarketL2 a b n) : owap u V = ⟪u, V⟫ :=
  rfl

@[simp, grind =]
theorem owap_apply {a b : ℝ} {n : ℕ} (u V : MarketL2 a b n) :
    owap u V = ∑ i : Fin n, ⟪u i, V i⟫ :=
  PiLp.inner_apply u V

/-! ### Backward Operator Equation and Adjoint Value Representation -/

/-- Strong-solution predicate for the backward operator-valued differential equation in market `i`:
`Y_i(t) η = G_i η + ∫_t^T (E_i(τ) η + Y_i(τ) (A_i(τ) η)) dτ` for every `η ∈ H` and `t ∈ [s, T]`. -/
@[expose]
def IsBackwardStrongSolution {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (i : Fin n) (Y : C(Icc s T, SpatialL2 a b →L[ℝ] SpatialL2 a b)) : Prop :=
  ∀ (η : SpatialL2 a b) (t : Icc s T),
    Y t η = G.terminalPayoff i η +
      iccIntegral hsT
        ⟨fun τ ↦ G.runningStatePayoff i τ η + Y τ (G.stateOp i τ η),
          ((ContinuousLinearMap.apply ℝ (SpatialL2 a b) η).continuous.comp
            (G.runningStatePayoff i).continuous).add
            (isBoundedBilinearMap_apply.continuous.comp
              (Y.continuous.prodMk
                ((ContinuousLinearMap.apply ℝ (SpatialL2 a b) η).continuous.comp
                  (G.stateOp i).continuous)))⟩
        t T

/-- Definitional unfolding of `IsBackwardStrongSolution`. -/
theorem isBackwardStrongSolution_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (i : Fin n) (Y : C(Icc s T, SpatialL2 a b →L[ℝ] SpatialL2 a b)) :
    IsBackwardStrongSolution G hsT i Y =
      (∀ (η : SpatialL2 a b) (t : Icc s T),
        Y t η = G.terminalPayoff i η +
          iccIntegral hsT
            ⟨fun τ ↦ G.runningStatePayoff i τ η + Y τ (G.stateOp i τ η),
              ((ContinuousLinearMap.apply ℝ (SpatialL2 a b) η).continuous.comp
                (G.runningStatePayoff i).continuous).add
                (isBoundedBilinearMap_apply.continuous.comp
                  (Y.continuous.prodMk
                    ((ContinuousLinearMap.apply ℝ (SpatialL2 a b) η).continuous.comp
                      (G.stateOp i).continuous)))⟩
            t T) :=
  rfl

/-- Continuous operator-valued integrand `τ ↦ E_i(τ) + Y(τ) ∘L A_i(τ)` on `Icc s T`. -/
@[expose]
noncomputable def backwardDriftCurve {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (i : Fin n) (Y : C(Icc s T, SpatialL2 a b →L[ℝ] SpatialL2 a b)) :
    C(Icc s T, SpatialL2 a b →L[ℝ] SpatialL2 a b) :=
  ⟨fun τ ↦ G.runningStatePayoff i τ + (Y τ).comp (G.stateOp i τ),
    (G.runningStatePayoff i).continuous.add
      ((isBoundedBilinearMap_comp (E := SpatialL2 a b) (F := SpatialL2 a b)
        (G := SpatialL2 a b)).continuous.comp
        (Y.continuous.prodMk (G.stateOp i).continuous))⟩

@[simp, grind =]
theorem backwardDriftCurve_apply {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (i : Fin n) (Y : C(Icc s T, SpatialL2 a b →L[ℝ] SpatialL2 a b)) (τ : Icc s T) :
    backwardDriftCurve G i Y τ = G.runningStatePayoff i τ + (Y τ).comp (G.stateOp i τ) :=
  rfl

/-- Equivalence between the pointwise strong solution predicate `IsBackwardStrongSolution` and the
operator-norm Bochner integral identity `Y(t) = G_i + ∫_t^T (E_i(τ) + Y(τ) A_i(τ)) dτ`. -/
theorem isBackwardStrongSolution_iff_iccIntegral {a b s T : ℝ} {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (i : Fin n)
    (Y : C(Icc s T, SpatialL2 a b →L[ℝ] SpatialL2 a b)) :
    IsBackwardStrongSolution G hsT i Y ↔
      ∀ t : Icc s T, Y t = G.terminalPayoff i + iccIntegral hsT (backwardDriftCurve G i Y) t T := by
  refine ⟨fun hY t ↦ ?_, fun hY η t ↦ ?_⟩
  · refine ContinuousLinearMap.ext fun η ↦ ?_
    rw [hY η t, add_apply, iccIntegral_clm_apply]
    rfl
  · have ht := congrArg (fun L : SpatialL2 a b →L[ℝ] SpatialL2 a b ↦ L η) (hY t)
    rw [add_apply, iccIntegral_clm_apply] at ht
    exact ht

/-- Terminal condition `Y_i(T) = G_i` for any strong solution `Y` of the backward equation. -/
theorem IsBackwardStrongSolution.terminal {a b s T : ℝ} {n : ℕ} {G : DifferentialGame a b s T n}
    {hsT : s ≤ T} {i : Fin n} {Y : C(Icc s T, SpatialL2 a b →L[ℝ] SpatialL2 a b)}
    (hY : IsBackwardStrongSolution G hsT i Y) :
    Y ⟨T, right_mem_Icc.mpr hsT⟩ = G.terminalPayoff i := by
  have ht := (isBackwardStrongSolution_iff_iccIntegral G hsT i Y).mp hY ⟨T, right_mem_Icc.mpr hsT⟩
  simpa using ht

/-- Operator-norm derivative of `Y` within `[s, T]` for any backward strong solution `Y`:
`dY_i(t)/dt = -(E_i(t) + Y_i(t) A_i(t))`. -/
theorem IsBackwardStrongSolution.hasDerivWithinAt {a b s T : ℝ} {n : ℕ}
    {G : DifferentialGame a b s T n} {hsT : s ≤ T} {i : Fin n}
    {Y : C(Icc s T, SpatialL2 a b →L[ℝ] SpatialL2 a b)}
    (hY : IsBackwardStrongSolution G hsT i Y) (t : Icc s T) :
    HasDerivWithinAt (iccExtend hsT Y) (-(backwardDriftCurve G i Y t)) (Icc s T) t := by
  have hY' := (isBackwardStrongSolution_iff_iccIntegral G hsT i Y).mp hY
  have hd : HasDerivWithinAt
      (fun τ ↦ G.terminalPayoff i + iccIntegral hsT (backwardDriftCurve G i Y) τ T)
      (-(backwardDriftCurve G i Y t)) (Icc s T) t :=
    (hasDerivWithinAt_iccIntegral_left hsT (backwardDriftCurve G i Y) t).const_add
      (G.terminalPayoff i)
  refine hd.congr (fun τ hτ ↦ ?_) ?_
  · rw [iccExtend_of_mem hsT Y hτ, hY' ⟨τ, hτ⟩]
  · rw [iccExtend_coe hsT Y t, hY' t]

/-- Time-reversal involutive map `t ↦ s + T - t` on `Icc s T`. -/
private noncomputable def iccReflect {s T : ℝ} (t : Icc s T) : Icc s T :=
  ⟨s + T - t, ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩

private lemma continuous_iccReflect {s T : ℝ} : Continuous (@iccReflect s T) :=
  Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _

private lemma iccReflect_involutive {s T : ℝ} (t : Icc s T) :
    iccReflect (iccReflect t) = t := by
  ext
  change s + T - (s + T - (t : ℝ)) = t
  ring

private lemma iccIntegral_reflect {s T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hsT : s ≤ T) (g : C(Icc s T, E)) (t : Icc s T) :
    iccIntegral hsT (g.comp ⟨iccReflect, continuous_iccReflect⟩) s (s + T - t) =
      iccIntegral hsT g t T := by
  rw [iccIntegral_def, iccIntegral_def]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun u ↦ iccExtend hsT g u) (s + T) (a := s) (b := s + T - t)
  have hb : s + T - (s + T - (t : ℝ)) = t := by ring
  have ha : s + T - s = T := by ring
  rw [hb, ha] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hst : s ≤ s + T - (t : ℝ) := by linarith [t.2.2]
  rw [uIcc_of_le hst] at hτ
  have hτ_mem : τ ∈ Icc s T := ⟨hτ.1, by linarith [t.2.1, hτ.2]⟩
  have hrefl_mem : s + T - τ ∈ Icc s T := ⟨by linarith [hτ_mem.2], by linarith [hτ_mem.1]⟩
  rw [iccExtend_of_mem hsT _ hτ_mem, iccExtend_of_mem hsT g hrefl_mem]
  rfl

/-- Existence and uniqueness of the strong solution `Y_i ∈ C([s, T], L(H))` to the backward
operator-valued differential equation in market `i` for any `s ≤ T`. -/
theorem existsUnique_backwardStrongSolution {a b s T : ℝ} {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (i : Fin n) :
    ∃! Y : C(Icc s T, SpatialL2 a b →L[ℝ] SpatialL2 a b), IsBackwardStrongSolution G hsT i Y := by
  simp_rw [isBackwardStrongSolution_iff_iccIntegral]
  let B := SpatialL2 a b →L[ℝ] SpatialL2 a b
  let R : C(Icc s T, Icc s T) := ⟨iccReflect, continuous_iccReflect⟩
  let K : C(Icc s T, B →L[ℝ] B) :=
    ⟨fun τ ↦ ContinuousLinearMap.compL ℝ (SpatialL2 a b) (SpatialL2 a b) (SpatialL2 a b) |>.flip
      (G.stateOp i (R τ)),
      ((ContinuousLinearMap.compL ℝ (SpatialL2 a b) (SpatialL2 a b)
        (SpatialL2 a b)).flip).continuous.comp ((G.stateOp i).continuous.comp R.continuous)⟩
  let g : C(Icc s T, B) := (G.runningStatePayoff i).comp R
  obtain ⟨Z, hZ, hZ_uniq⟩ := existsUnique_forward_volterra hsT (G.terminalPayoff i) K g
  let Y : C(Icc s T, B) := Z.comp R
  have hY_sol : ∀ t : Icc s T, Y t = G.terminalPayoff i +
      iccIntegral hsT (backwardDriftCurve G i Y) t T := by
    intro t
    have hZt := hZ (iccReflect t)
    change Z (iccReflect t) = _
    rw [hZt]
    congr 1
    have hrefl := (iccIntegral_reflect hsT (backwardDriftCurve G i Y) t).symm
    rw [hrefl]
    congr 1
    refine ContinuousMap.ext fun τ ↦ ?_
    change K τ (Z τ) + g τ =
      G.runningStatePayoff i (R τ) + (Z (R (R τ))).comp (G.stateOp i (R τ))
    rw [show R (R τ) = τ from iccReflect_involutive τ]
    simp only [K, g, ContinuousMap.coe_mk, ContinuousMap.comp_apply, ContinuousLinearMap.flip_apply]
    exact add_comm _ _
  refine ⟨Y, hY_sol, fun W hW ↦ ?_⟩
  let W_rev : C(Icc s T, B) := W.comp R
  have hW_rev : ∀ t : Icc s T,
      W_rev t = G.terminalPayoff i + iccIntegral hsT
        ⟨fun τ ↦ K τ (W_rev τ) + g τ,
          (isBoundedBilinearMap_apply.continuous.comp
            (K.continuous.prodMk W_rev.continuous)).add g.continuous⟩ s t := by
    intro t
    have hWt := hW (iccReflect t)
    change W (iccReflect t) = _
    rw [hWt]
    congr 1
    have h1 : (t : ℝ) = s + T - (iccReflect t : ℝ) := by
      change (t : ℝ) = s + T - (s + T - (t : ℝ))
      ring
    rw [h1, ← iccIntegral_reflect hsT (backwardDriftCurve G i W) (iccReflect t)]
    congr 1
    refine ContinuousMap.ext fun τ ↦ ?_
    change G.runningStatePayoff i (R τ) + (W (R τ)).comp (G.stateOp i (R τ)) =
      K τ (W (R τ)) + g τ
    simp only [K, g, ContinuousMap.coe_mk, ContinuousMap.comp_apply, ContinuousLinearMap.flip_apply]
    exact add_comm _ _
  have hWZ := hZ_uniq W_rev hW_rev
  refine ContinuousMap.ext fun t ↦ ?_
  have ht := congrArg (fun U : C(Icc s T, B) ↦ U (R t)) hWZ
  simpa [W_rev, Y, R, iccReflect_involutive t] using ht

/-- Canonical backward operator curve `Y_i ∈ C([s, T], L(H))` solving the backward operator-valued
differential equation in market `i`. -/
@[expose]
noncomputable def backwardOperator {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (i : Fin n) : C(Icc s T, SpatialL2 a b →L[ℝ] SpatialL2 a b) :=
  (existsUnique_backwardStrongSolution G hsT i).choose

/-- `backwardOperator G hsT i` satisfies `IsBackwardStrongSolution G hsT i`. -/
theorem backwardOperator_spec {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (i : Fin n) :
    IsBackwardStrongSolution G hsT i (backwardOperator G hsT i) :=
  (existsUnique_backwardStrongSolution G hsT i).choose_spec.1

/-- Operator-norm integral equation satisfied by `backwardOperator G hsT i` at every
`t ∈ [s, T]`. -/
theorem backwardOperator_eq {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (i : Fin n) (t : Icc s T) :
    backwardOperator G hsT i t =
      G.terminalPayoff i +
        iccIntegral hsT (backwardDriftCurve G i (backwardOperator G hsT i)) t T :=
  (isBackwardStrongSolution_iff_iccIntegral G hsT i (backwardOperator G hsT i)).mp
    (backwardOperator_spec G hsT i) t

/-- Pointwise strong-solution equation for `backwardOperator G hsT i`. -/
theorem backwardOperator_apply_eq {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (i : Fin n) (η : SpatialL2 a b) (t : Icc s T) :
    backwardOperator G hsT i t η =
      G.terminalPayoff i η +
        iccIntegral hsT
          ⟨fun τ ↦ G.runningStatePayoff i τ η + backwardOperator G hsT i τ (G.stateOp i τ η),
            ((ContinuousLinearMap.apply ℝ (SpatialL2 a b) η).continuous.comp
              (G.runningStatePayoff i).continuous).add
              (isBoundedBilinearMap_apply.continuous.comp
                ((backwardOperator G hsT i).continuous.prodMk
                  ((ContinuousLinearMap.apply ℝ (SpatialL2 a b) η).continuous.comp
                    (G.stateOp i).continuous)))⟩
          t T :=
  backwardOperator_spec G hsT i η t

/-- Uniqueness of `backwardOperator`: any strong solution `Y` equals `backwardOperator G hsT i`. -/
theorem eq_backwardOperator_of_isBackwardStrongSolution {a b s T : ℝ} {n : ℕ}
    {G : DifferentialGame a b s T n} {hsT : s ≤ T} {i : Fin n}
    {Y : C(Icc s T, SpatialL2 a b →L[ℝ] SpatialL2 a b)}
    (hY : IsBackwardStrongSolution G hsT i Y) :
    Y = backwardOperator G hsT i :=
  (existsUnique_backwardStrongSolution G hsT i).choose_spec.2 Y hY

@[simp, grind =]
theorem backwardOperator_terminal {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (i : Fin n) :
    backwardOperator G hsT i ⟨T, right_mem_Icc.mpr hsT⟩ = G.terminalPayoff i :=
  (backwardOperator_spec G hsT i).terminal

/-- Derivative of `backwardOperator G hsT i` within `[s, T]` at `t ∈ [s, T]`. -/
theorem hasDerivWithinAt_backwardOperator {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (i : Fin n) (t : Icc s T) :
    HasDerivWithinAt (iccExtend hsT (backwardOperator G hsT i))
      (-(backwardDriftCurve G i (backwardOperator G hsT i) t)) (Icc s T) t :=
  (backwardOperator_spec G hsT i).hasDerivWithinAt t

/-- Continuity of the summed control curve `t ↦ ∑_j B_{ij}(t) u_j` on `Icc s T`. -/
theorem continuous_sum_controlOp {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (u : MarketL2 a b n) (i : Fin n) :
    Continuous (fun t : Icc s T ↦ ∑ j : Fin n, G.controlOp i j t (u j)) :=
  continuous_finsetSum Finset.univ fun j _ ↦
    (ContinuousLinearMap.apply ℝ (SpatialL2 a b) (u j)).continuous.comp
      (G.controlOp i j).continuous

/-- Adjoint representation of the value function `\widehat{V}_i` in terms of the backward operator
solution `Y_i`:
`\widehat{V}_i = \alpha_i + Y_i(s) \xi_i + ∫_s^T Y_i(t) f_i(t) dt +`
`∫_s^T Y_i(t) ∑_j B_{ij}(t) u_j dt + ∫_s^T F_i(t) u_i dt`. -/
theorem marketPayoff_eq_backwardRepresentation {a b s T : ℝ} {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (u : MarketL2 a b n) (i : Fin n) :
    marketPayoff G hsT u i =
      G.basePayoff i +
        backwardOperator G hsT i ⟨s, left_mem_Icc.mpr hsT⟩ (G.initDemand i) +
        iccIntegral hsT
          ⟨fun t ↦ backwardOperator G hsT i t (G.drift i t),
            isBoundedBilinearMap_apply.continuous.comp
              ((backwardOperator G hsT i).continuous.prodMk (G.drift i).continuous)⟩ s T +
        iccIntegral hsT
          ⟨fun t ↦ backwardOperator G hsT i t (∑ j : Fin n, G.controlOp i j t (u j)),
            isBoundedBilinearMap_apply.continuous.comp
              ((backwardOperator G hsT i).continuous.prodMk (continuous_sum_controlOp G u i))⟩ s T +
        iccIntegral hsT
          ⟨fun t ↦ G.runningControlPayoff i t (u i),
            (ContinuousLinearMap.apply ℝ (SpatialL2 a b) (u i)).continuous.comp
              (G.runningControlPayoff i).continuous⟩ s T := by
  let Y := backwardOperator G hsT i
  let X := stateTrajectory G hsT u i
  rcases eq_or_lt_of_le hsT with rfl | hlt
  · have hs_eq : (⟨s, left_mem_Icc.mpr hsT⟩ : Icc s s) = ⟨s, right_mem_Icc.mpr hsT⟩ := rfl
    simp only [marketPayoff_def, iccIntegral_same, add_zero]
    change G.basePayoff i + G.terminalPayoff i (X ⟨s, right_mem_Icc.mpr hsT⟩) =
      G.basePayoff i + Y ⟨s, left_mem_Icc.mpr hsT⟩ (G.initDemand i)
    rw [hs_eq, backwardOperator_terminal, ← hs_eq, stateTrajectory_init]
  · let prodFun : ℝ → SpatialL2 a b := fun τ ↦ iccExtend hsT Y τ (iccExtend hsT X τ)
    let rhsCurve : C(Icc s T, SpatialL2 a b) :=
      ⟨fun t ↦ -G.runningStatePayoff i t (X t) +
          Y t (∑ j : Fin n, G.controlOp i j t (u j) + G.drift i t), by
        refine ((isBoundedBilinearMap_apply.continuous.comp
          ((G.runningStatePayoff i).continuous.prodMk X.continuous)).neg).add ?_
        exact isBoundedBilinearMap_apply.continuous.comp
          (Y.continuous.prodMk ((continuous_sum_controlOp G u i).add (G.drift i).continuous))⟩
    have hprod_cont : ContinuousOn prodFun (Icc s T) :=
      (isBoundedBilinearMap_apply.continuous.comp
        ((continuous_iccExtend hsT Y).prodMk (continuous_iccExtend hsT X))).continuousOn
    have hprod_deriv : ∀ τ ∈ Ioo s T, HasDerivAt prodFun (iccExtend hsT rhsCurve τ) τ := by
      intro τ hτ
      have hmem : τ ∈ Icc s T := ⟨hτ.1.le, hτ.2.le⟩
      have hnhds : Icc s T ∈ 𝓝 τ := Icc_mem_nhds hτ.1 hτ.2
      have hdY : HasDerivAt (iccExtend hsT Y) (-(backwardDriftCurve G i Y ⟨τ, hmem⟩)) τ :=
        (hasDerivWithinAt_backwardOperator G hsT i ⟨τ, hmem⟩).hasDerivAt hnhds
      have hdX : HasDerivAt (iccExtend hsT X) (stateDriftCurve G u i X ⟨τ, hmem⟩) τ :=
        (hasDerivWithinAt_stateTrajectory G hsT u i ⟨τ, hmem⟩).hasDerivAt hnhds
      have hd_clm := hdY.clm_apply hdX
      have hderiv_eq :
          (-(backwardDriftCurve G i Y ⟨τ, hmem⟩)) (iccExtend hsT X τ) +
              iccExtend hsT Y τ (stateDriftCurve G u i X ⟨τ, hmem⟩) =
            iccExtend hsT rhsCurve τ := by
        rw [iccExtend_of_mem hsT X hmem, iccExtend_of_mem hsT Y hmem,
          iccExtend_of_mem hsT rhsCurve hmem]
        change (-(backwardDriftCurve G i Y ⟨τ, hmem⟩)) (X ⟨τ, hmem⟩) +
            Y ⟨τ, hmem⟩ (stateDriftCurve G u i X ⟨τ, hmem⟩) =
          -G.runningStatePayoff i ⟨τ, hmem⟩ (X ⟨τ, hmem⟩) +
            Y ⟨τ, hmem⟩ (∑ j : Fin n, G.controlOp i j ⟨τ, hmem⟩ (u j) + G.drift i ⟨τ, hmem⟩)
        simp only [backwardDriftCurve_apply, stateDriftCurve_apply, neg_apply,
          add_apply, ContinuousLinearMap.comp_apply, map_add, neg_add_rev]
        abel
      rwa [hderiv_eq] at hd_clm
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsT hprod_cont hprod_deriv
      (intervalIntegrable_iccExtend hsT rhsCurve s T)
    have hprod_T : prodFun T = G.terminalPayoff i (X ⟨T, right_mem_Icc.mpr hsT⟩) := by
      simp [prodFun, Y, iccExtend_of_mem hsT _ (right_mem_Icc.mpr hsT)]
    have hprod_s : prodFun s = Y ⟨s, left_mem_Icc.mpr hsT⟩ (G.initDemand i) := by
      simp [prodFun, X, iccExtend_of_mem hsT _ (left_mem_Icc.mpr hsT)]
    have hint_eq : iccIntegral hsT rhsCurve s T =
        G.terminalPayoff i (X ⟨T, right_mem_Icc.mpr hsT⟩) -
          Y ⟨s, left_mem_Icc.mpr hsT⟩ (G.initDemand i) := by
      rw [iccIntegral_def, hftc, hprod_T, hprod_s]
    let eCurve : C(Icc s T, SpatialL2 a b) :=
      ⟨fun t ↦ G.runningStatePayoff i t (X t),
        isBoundedBilinearMap_apply.continuous.comp
          ((G.runningStatePayoff i).continuous.prodMk X.continuous)⟩
    let fCurve : C(Icc s T, SpatialL2 a b) :=
      ⟨fun t ↦ Y t (G.drift i t),
        isBoundedBilinearMap_apply.continuous.comp (Y.continuous.prodMk (G.drift i).continuous)⟩
    let bCurve : C(Icc s T, SpatialL2 a b) :=
      ⟨fun t ↦ Y t (∑ j : Fin n, G.controlOp i j t (u j)),
        isBoundedBilinearMap_apply.continuous.comp
          (Y.continuous.prodMk (continuous_sum_controlOp G u i))⟩
    let ctrlCurve : C(Icc s T, SpatialL2 a b) :=
      ⟨fun t ↦ G.runningControlPayoff i t (u i),
        (ContinuousLinearMap.apply ℝ (SpatialL2 a b) (u i)).continuous.comp
          (G.runningControlPayoff i).continuous⟩
    have hrhs_split : rhsCurve = -eCurve + (bCurve + fCurve) := by
      refine ContinuousMap.ext fun t ↦ ?_
      simp only [rhsCurve, eCurve, bCurve, fCurve, ContinuousMap.add_apply,
        ContinuousMap.neg_apply, ContinuousMap.coe_mk, map_add]
    rw [hrhs_split, iccIntegral_add, iccIntegral_neg, iccIntegral_add] at hint_eq
    have hmp : marketPayoff G hsT u i =
        G.basePayoff i + (iccIntegral hsT eCurve s T + iccIntegral hsT ctrlCurve s T) +
          G.terminalPayoff i (X ⟨T, right_mem_Icc.mpr hsT⟩) := by
      rw [marketPayoff_def, ← iccIntegral_add]
      rfl
    rw [hmp]
    change G.basePayoff i + (iccIntegral hsT eCurve s T + iccIntegral hsT ctrlCurve s T) +
        G.terminalPayoff i (X ⟨T, right_mem_Icc.mpr hsT⟩) =
      G.basePayoff i + Y ⟨s, left_mem_Icc.mpr hsT⟩ (G.initDemand i) +
        iccIntegral hsT fCurve s T + iccIntegral hsT bCurve s T + iccIntegral hsT ctrlCurve s T
    have hterm : G.terminalPayoff i (X ⟨T, right_mem_Icc.mpr hsT⟩) =
        (-iccIntegral hsT eCurve s T +
          (iccIntegral hsT bCurve s T + iccIntegral hsT fCurve s T)) +
          Y ⟨s, left_mem_Icc.mpr hsT⟩ (G.initDemand i) :=
      (eq_sub_iff_add_eq.mp hint_eq).symm
    rw [hterm]
    abel

/-! ### Block Operators `P`, `P^{\mathrm{MNE}}`, and Constant Vector `Q` -/

/-- Constant payoff vector `Q = (\overline{Y}_1, ..., \overline{Y}_n) ∈ H^n` with coordinates
`\overline{Y}_i = \alpha_i + Y_i(s) \xi_i + ∫_s^T Y_i(t) f_i(t) dt`. -/
@[expose]
noncomputable def gamePayoffConst {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) : MarketL2 a b n :=
  WithLp.toLp 2 fun i ↦
    G.basePayoff i +
      backwardOperator G hsT i ⟨s, left_mem_Icc.mpr hsT⟩ (G.initDemand i) +
      iccIntegral hsT
        ⟨fun t ↦ backwardOperator G hsT i t (G.drift i t),
          isBoundedBilinearMap_apply.continuous.comp
            ((backwardOperator G hsT i).continuous.prodMk (G.drift i).continuous)⟩ s T

/-- Definitional unfolding of `gamePayoffConst`. -/
theorem gamePayoffConst_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) :
    gamePayoffConst G hsT =
      WithLp.toLp 2 fun i ↦
        G.basePayoff i +
          backwardOperator G hsT i ⟨s, left_mem_Icc.mpr hsT⟩ (G.initDemand i) +
          iccIntegral hsT
            ⟨fun t ↦ backwardOperator G hsT i t (G.drift i t),
              isBoundedBilinearMap_apply.continuous.comp
                ((backwardOperator G hsT i).continuous.prodMk (G.drift i).continuous)⟩ s T :=
  rfl

@[simp, grind =]
theorem gamePayoffConst_apply {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (i : Fin n) :
    gamePayoffConst G hsT i =
      G.basePayoff i +
        backwardOperator G hsT i ⟨s, left_mem_Icc.mpr hsT⟩ (G.initDemand i) +
        iccIntegral hsT
          ⟨fun t ↦ backwardOperator G hsT i t (G.drift i t),
            isBoundedBilinearMap_apply.continuous.comp
              ((backwardOperator G hsT i).continuous.prodMk (G.drift i).continuous)⟩ s T :=
  rfl

/-- Time-integrated `(i, j)` block operator of the noncooperative game operator `P`:
`∫_s^T (Y_i(t) B_{ij}(t) + δ_{ij} F_i(t)) dt ∈ L(H)`. -/
@[expose]
noncomputable def nneBlockEntry {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (i j : Fin n) : SpatialL2 a b →L[ℝ] SpatialL2 a b :=
  iccIntegral hsT
    ⟨fun t ↦ (backwardOperator G hsT i t).comp (G.controlOp i j t),
      (isBoundedBilinearMap_comp (E := SpatialL2 a b) (F := SpatialL2 a b)
        (G := SpatialL2 a b)).continuous.comp
        ((backwardOperator G hsT i).continuous.prodMk (G.controlOp i j).continuous)⟩ s T +
    if j = i then iccIntegral hsT (G.runningControlPayoff i) s T else 0

/-- Bounded linear operator `P ∈ L(H^n)` governing the noncooperative differential game payoff
`\widehat{V} = P u + Q`. -/
@[expose]
noncomputable def nneGameOperator {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) : MarketL2 a b n →L[ℝ] MarketL2 a b n :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ SpatialL2 a b)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i ↦
      ∑ j : Fin n,
        (nneBlockEntry G hsT i j).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ SpatialL2 a b) j))

/-- Definitional unfolding of `nneGameOperator`. -/
theorem nneGameOperator_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) :
    nneGameOperator G hsT =
      ((PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin n ↦ SpatialL2 a b)).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.pi fun i ↦
          ∑ j : Fin n,
            (nneBlockEntry G hsT i j).comp
              (PiLp.proj 2 (fun _ : Fin n ↦ SpatialL2 a b) j)) :=
  rfl

/-- Block-sum evaluation of `nneGameOperator G hsT u` at market coordinate `i`. -/
theorem nneGameOperator_apply_eq_sum {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) (i : Fin n) :
    nneGameOperator G hsT u i = ∑ j : Fin n, nneBlockEntry G hsT i j (u j) := by
  simp [nneGameOperator_def G hsT]

/-- Coordinatewise formula for `nneGameOperator G hsT u`:
`(P u)_i = ∑_j ∫_s^T Y_i(t) (B_{ij}(t) u_j) dt + ∫_s^T F_i(t) u_i dt`. -/
@[simp, grind =]
theorem nneGameOperator_apply_coord {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) (i : Fin n) :
    nneGameOperator G hsT u i =
      (∑ j : Fin n, iccIntegral hsT
        ⟨fun t ↦ backwardOperator G hsT i t (G.controlOp i j t (u j)),
          isBoundedBilinearMap_apply.continuous.comp
            ((backwardOperator G hsT i).continuous.prodMk
              ((ContinuousLinearMap.apply ℝ (SpatialL2 a b) (u j)).continuous.comp
                (G.controlOp i j).continuous))⟩ s T) +
        iccIntegral hsT
          ⟨fun t ↦ G.runningControlPayoff i t (u i),
            (ContinuousLinearMap.apply ℝ (SpatialL2 a b) (u i)).continuous.comp
              (G.runningControlPayoff i).continuous⟩ s T := by
  rw [nneGameOperator_apply_eq_sum G hsT u i]
  simp only [nneBlockEntry, add_apply, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iccIntegral_clm_apply]
    rfl
  · rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, iccIntegral_clm_apply]
    · intro j _ hji
      simp [hji]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))

/-- Coordinatewise affine decomposition `\widehat{V}_i = (P u)_i + Q_i`. -/
theorem marketPayoff_eq_nneGameOperator_add {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) (i : Fin n) :
    marketPayoff G hsT u i = nneGameOperator G hsT u i + gamePayoffConst G hsT i := by
  rw [marketPayoff_eq_backwardRepresentation G hsT u i, nneGameOperator_apply_coord,
    gamePayoffConst_apply]
  have hsum :
      iccIntegral hsT
        ⟨fun t ↦ backwardOperator G hsT i t (∑ j : Fin n, G.controlOp i j t (u j)),
          isBoundedBilinearMap_apply.continuous.comp
            ((backwardOperator G hsT i).continuous.prodMk (continuous_sum_controlOp G u i))⟩ s T =
      ∑ j : Fin n, iccIntegral hsT
        ⟨fun t ↦ backwardOperator G hsT i t (G.controlOp i j t (u j)),
          isBoundedBilinearMap_apply.continuous.comp
            ((backwardOperator G hsT i).continuous.prodMk
              ((ContinuousLinearMap.apply ℝ (SpatialL2 a b) (u j)).continuous.comp
                (G.controlOp i j).continuous))⟩ s T := by
    rw [← iccIntegral_sum]
    congr 1
    refine ContinuousMap.ext fun t ↦ ?_
    simp only [ContinuousMap.coe_mk, ContinuousMap.sum_apply, map_sum]
    rfl
  rw [hsum]
  abel

/-- Vector affine payoff representation `\widehat{V} = P u + Q` in `MarketL2 a b n`. -/
theorem payoffVector_eq_nneGameOperator_add {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) :
    payoffVector G hsT u = nneGameOperator G hsT u + gamePayoffConst G hsT := by
  refine PiLp.ext fun i ↦ ?_
  rw [payoffVector_apply, PiLp.add_apply]
  exact marketPayoff_eq_nneGameOperator_add G hsT u i

/-- Symmetrized diagonal integrand curve
`\mathfrak{P}_i(t) = Y_i(t) B_{ii}(t) + (Y_i(t) B_{ii}(t))^* + F_i(t) + F_i(t)^*` on `Icc s T`
for the mixed differential game operator. -/
@[expose]
noncomputable def mneDiagCurve {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (i : Fin n) : C(Icc s T, SpatialL2 a b →L[ℝ] SpatialL2 a b) :=
  let yb : C(Icc s T, SpatialL2 a b →L[ℝ] SpatialL2 a b) :=
    ⟨fun t ↦ (backwardOperator G hsT i t).comp (G.controlOp i i t),
      (isBoundedBilinearMap_comp (E := SpatialL2 a b) (F := SpatialL2 a b)
        (G := SpatialL2 a b)).continuous.comp
        ((backwardOperator G hsT i).continuous.prodMk (G.controlOp i i).continuous)⟩
  let adjCont : Continuous
      (ContinuousLinearMap.adjoint :
        (SpatialL2 a b →L[ℝ] SpatialL2 a b) → (SpatialL2 a b →L[ℝ] SpatialL2 a b)) :=
    ContinuousLinearMap.adjoint.continuous
  ⟨fun t ↦ yb t + (yb t).adjoint + G.runningControlPayoff i t +
      (G.runningControlPayoff i t).adjoint,
    ((yb.continuous.add (adjCont.comp yb.continuous)).add (G.runningControlPayoff i).continuous).add
      (adjCont.comp (G.runningControlPayoff i).continuous)⟩

@[simp, grind =]
theorem mneDiagCurve_apply {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (i : Fin n) (t : Icc s T) :
    mneDiagCurve G hsT i t =
      (backwardOperator G hsT i t).comp (G.controlOp i i t) +
        ((backwardOperator G hsT i t).comp (G.controlOp i i t)).adjoint +
        G.runningControlPayoff i t + (G.runningControlPayoff i t).adjoint :=
  rfl

/-- Time-integrated `(i, j)` block operator of the mixed differential game operator
`P^{\mathrm{MNE}}`. -/
@[expose]
noncomputable def mneBlockEntry {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (i j : Fin n) : SpatialL2 a b →L[ℝ] SpatialL2 a b :=
  if j = i then
    iccIntegral hsT (mneDiagCurve G hsT i) s T
  else
    iccIntegral hsT
      ⟨fun t ↦ (backwardOperator G hsT i t).comp (G.controlOp i j t),
        (isBoundedBilinearMap_comp (E := SpatialL2 a b) (F := SpatialL2 a b)
          (G := SpatialL2 a b)).continuous.comp
          ((backwardOperator G hsT i).continuous.prodMk (G.controlOp i j).continuous)⟩ s T

/-- Bounded linear operator `P^{\mathrm{MNE}} ∈ L(H^n)` governing the first-order optimality
variational inequality of the mixed differential game. -/
@[expose]
noncomputable def mneGameOperator {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) : MarketL2 a b n →L[ℝ] MarketL2 a b n :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ SpatialL2 a b)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i ↦
      ∑ j : Fin n,
        (mneBlockEntry G hsT i j).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ SpatialL2 a b) j))

/-- Definitional unfolding of `mneGameOperator`. -/
theorem mneGameOperator_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) :
    mneGameOperator G hsT =
      ((PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin n ↦ SpatialL2 a b)).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.pi fun i ↦
          ∑ j : Fin n,
            (mneBlockEntry G hsT i j).comp
              (PiLp.proj 2 (fun _ : Fin n ↦ SpatialL2 a b) j)) :=
  rfl

/-- Block-sum evaluation of `mneGameOperator G hsT u` at market coordinate `i`. -/
theorem mneGameOperator_apply_eq_sum {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) (i : Fin n) :
    mneGameOperator G hsT u i = ∑ j : Fin n, mneBlockEntry G hsT i j (u j) := by
  simp [mneGameOperator_def G hsT]

/-- Coordinatewise formula for `mneGameOperator G hsT u`:
`(P^{\mathrm{MNE}} u)_i = ∫_s^T \mathfrak{P}_i(t) u_i dt +`
`∑_{j ≠ i} ∫_s^T Y_i(t) (B_{ij}(t) u_j) dt`. -/
@[simp, grind =]
theorem mneGameOperator_apply_coord {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) (i : Fin n) :
    mneGameOperator G hsT u i =
      iccIntegral hsT
        ⟨fun t ↦ mneDiagCurve G hsT i t (u i),
          (ContinuousLinearMap.apply ℝ (SpatialL2 a b) (u i)).continuous.comp
            (mneDiagCurve G hsT i).continuous⟩ s T +
      ∑ j ∈ Finset.univ.erase i, iccIntegral hsT
        ⟨fun t ↦ backwardOperator G hsT i t (G.controlOp i j t (u j)),
          isBoundedBilinearMap_apply.continuous.comp
            ((backwardOperator G hsT i).continuous.prodMk
              ((ContinuousLinearMap.apply ℝ (SpatialL2 a b) (u j)).continuous.comp
                (G.controlOp i j).continuous))⟩ s T := by
  rw [mneGameOperator_apply_eq_sum G hsT u i, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp only [mneBlockEntry, ↓reduceIte, iccIntegral_clm_apply]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [mneBlockEntry, hne, ↓reduceIte, iccIntegral_clm_apply]
    rfl

private lemma adjoint_iccIntegral_comm {a b s T : ℝ} (hsT : s ≤ T)
    (M : C(Icc s T, SpatialL2 a b →L[ℝ] SpatialL2 a b)) (t₁ t₂ : ℝ) :
    (iccIntegral hsT M t₁ t₂).adjoint =
      iccIntegral hsT
        ⟨fun t ↦ (M t).adjoint, ContinuousLinearMap.adjoint.continuous.comp M.continuous⟩
        t₁ t₂ := by
  let adjCLM : (SpatialL2 a b →L[ℝ] SpatialL2 a b) →L[ℝ]
      (SpatialL2 a b →L[ℝ] SpatialL2 a b) :=
    { toLinearMap :=
        { toFun := ContinuousLinearMap.adjoint
          map_add' := map_add ContinuousLinearMap.adjoint
          map_smul' := fun r L ↦ by simp }
      cont := ContinuousLinearMap.adjoint.continuous }
  exact clm_iccIntegral_comm hsT adjCLM M t₁ t₂

/-- Relation between `mneGameOperator` and `nneGameOperator`: the `i`-th coordinate of
`P^{\mathrm{MNE}} u` equals `(P u)_i + (nneBlockEntry G hsT i i)^* u_i`. -/
theorem mneGameOperator_apply_eq_nneGameOperator_add {a b s T : ℝ} {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (u : MarketL2 a b n) (i : Fin n) :
    mneGameOperator G hsT u i =
      nneGameOperator G hsT u i + (nneBlockEntry G hsT i i).adjoint (u i) := by
  have hdiag : mneBlockEntry G hsT i i =
      nneBlockEntry G hsT i i + (nneBlockEntry G hsT i i).adjoint := by
    let yb : C(Icc s T, SpatialL2 a b →L[ℝ] SpatialL2 a b) :=
      ⟨fun t ↦ (backwardOperator G hsT i t).comp (G.controlOp i i t),
        (isBoundedBilinearMap_comp (E := SpatialL2 a b) (F := SpatialL2 a b)
          (G := SpatialL2 a b)).continuous.comp
          ((backwardOperator G hsT i).continuous.prodMk (G.controlOp i i).continuous)⟩
    have hn : nneBlockEntry G hsT i i =
        iccIntegral hsT yb s T + iccIntegral hsT (G.runningControlPayoff i) s T := by
      simp [nneBlockEntry, yb]
    rw [hn, map_add, adjoint_iccIntegral_comm hsT yb s T,
      adjoint_iccIntegral_comm hsT (G.runningControlPayoff i) s T]
    simp only [mneBlockEntry, ↓reduceIte, ← iccIntegral_add]
    congr 1
    refine ContinuousMap.ext fun t ↦ ?_
    simp only [mneDiagCurve_apply, ContinuousMap.add_apply, ContinuousMap.coe_mk, yb]
    abel
  rw [mneGameOperator_apply_eq_sum, nneGameOperator_apply_eq_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j ↦ nneBlockEntry G hsT i j (u j)) (Finset.mem_univ i),
    hdiag, add_apply]
  have hoff : ∑ j ∈ Finset.univ.erase i, mneBlockEntry G hsT i j (u j) =
      ∑ j ∈ Finset.univ.erase i, nneBlockEntry G hsT i j (u j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simp [mneBlockEntry, nneBlockEntry, hne]
  rw [hoff]
  abel

/-- Explicit affine decomposition of `playerPayoffMap G hsT u i v_i` with respect to `v_i`:
`J_i(v_i) = Q_i + ∑_{j ≠ i} nneBlockEntry G hsT i j (u_j) + nneBlockEntry G hsT i i v_i`. -/
theorem playerPayoffMap_eq_block {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) (i : Fin n) (v_i : SpatialL2 a b) :
    playerPayoffMap G hsT u i v_i =
      gamePayoffConst G hsT i +
        (∑ j ∈ Finset.univ.erase i, nneBlockEntry G hsT i j (u j)) +
        nneBlockEntry G hsT i i v_i := by
  rw [playerPayoffMap_def, marketPayoff_eq_nneGameOperator_add, nneGameOperator_apply_eq_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), updateMarketStrategy_same]
  have hoff : ∑ j ∈ Finset.univ.erase i,
      nneBlockEntry G hsT i j (updateMarketStrategy u i v_i j) =
      ∑ j ∈ Finset.univ.erase i, nneBlockEntry G hsT i j (u j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [updateMarketStrategy_ne _ _ (Finset.ne_of_mem_erase hj)]
  rw [hoff]
  abel

/-- Quadratic representation of market `i`'s weighted aggregate payoff `⟪v_i, J_i(v_i)⟫_H` when
rival strategies `u_j` (`j ≠ i`) are held fixed. -/
theorem inner_playerPayoffMap_eq {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) (i : Fin n) (v_i : SpatialL2 a b) :
    ⟪v_i, playerPayoffMap G hsT u i v_i⟫ =
      ⟪v_i, gamePayoffConst G hsT i +
        ∑ j ∈ Finset.univ.erase i, nneBlockEntry G hsT i j (u j)⟫ +
        ⟪v_i, nneBlockEntry G hsT i i v_i⟫ := by
  rw [playerPayoffMap_eq_block G hsT u i v_i, inner_add_right]

private lemma inner_quad_sub_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (L : H →L[ℝ] H) (c u v : H) :
    ⟪v, c⟫ + ⟪v, L v⟫ - (⟪u, c⟫ + ⟪u, L u⟫) =
      ⟪c + L u + L.adjoint u, v - u⟫ +
        (2 : ℝ)⁻¹ * ⟪L (v - u) + L.adjoint (v - u), v - u⟫ := by
  have hadj₁ : ⟪L.adjoint u, v - u⟫ = ⟪u, L (v - u)⟫ :=
    ContinuousLinearMap.adjoint_inner_left L (v - u) u
  have hadj₂ : ⟪L.adjoint (v - u), v - u⟫ = ⟪v - u, L (v - u)⟫ :=
    ContinuousLinearMap.adjoint_inner_left L (v - u) (v - u)
  have hv : v = u + (v - u) := (add_sub_cancel u v).symm
  conv_lhs => rw [hv]
  simp only [map_add, inner_add_left, inner_add_right, hadj₁, hadj₂]
  rw [real_inner_comm c (v - u), real_inner_comm (L u) (v - u),
    real_inner_comm (L (v - u)) (v - u)]
  ring

/-- Exact second-order Taylor expansion of market `i`'s weighted aggregate payoff around `u_i` in
terms of `mneGameOperator` and `gamePayoffConst`:
`⟪v_i, J_i(v_i)⟫ - ⟪u_i, \widehat{V}_i⟫ = ⟪(P^{\mathrm{MNE}} u + Q)_i, v_i - u_i⟫ +`
`2⁻¹ * ⟪P^{\mathrm{MNE}} (e_i (v_i - u_i)) i, v_i - u_i⟫`. -/
theorem inner_playerPayoffMap_sub_eq {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) (i : Fin n) (v_i : SpatialL2 a b) :
    ⟪v_i, playerPayoffMap G hsT u i v_i⟫ - ⟪u i, marketPayoff G hsT u i⟫ =
      ⟪mneGameOperator G hsT u i + gamePayoffConst G hsT i, v_i - u i⟫ +
        (2 : ℝ)⁻¹ *
          ⟪mneGameOperator G hsT (WithLp.toLp 2 (Pi.single i (v_i - u i))) i, v_i - u i⟫ := by
  let c := gamePayoffConst G hsT i + ∑ j ∈ Finset.univ.erase i, nneBlockEntry G hsT i j (u j)
  let L := nneBlockEntry G hsT i i
  let h := v_i - u i
  have hu_payoff : ⟪u i, marketPayoff G hsT u i⟫ = ⟪u i, c⟫ + ⟪u i, L (u i)⟫ := by
    rw [← playerPayoffMap_self G hsT u i, inner_playerPayoffMap_eq]
  have hmne_u : mneGameOperator G hsT u i + gamePayoffConst G hsT i =
      c + L (u i) + L.adjoint (u i) := by
    rw [mneGameOperator_apply_eq_nneGameOperator_add, nneGameOperator_apply_eq_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    dsimp only [c, L]
    abel
  have hmne_h : mneGameOperator G hsT (WithLp.toLp 2 (Pi.single i h)) i =
      L h + L.adjoint h := by
    rw [mneGameOperator_apply_eq_nneGameOperator_add, nneGameOperator_apply_eq_sum]
    have hsingle_i : (WithLp.toLp 2 (Pi.single i h) : MarketL2 a b n) i = h := by simp
    rw [Finset.sum_eq_single i]
    · rw [hsingle_i]
    · intro j _ hji
      have hj0 : (WithLp.toLp 2 (Pi.single i h) : MarketL2 a b n) j = 0 := by simp [hji]
      rw [hj0, map_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  rw [inner_playerPayoffMap_eq, hu_payoff, hmne_u, hmne_h]
  exact inner_quad_sub_eq L c (u i) v_i

/-! ### Section 5: Equilibrium, Full Potential Game, and Definiteness Predicates -/

/-- Noncooperative Nash equilibrium (NNE) of the infinite-dimensional noncooperative differential
game: `u ∈ U^n` and for every market `i`, almost everywhere where `u_i(x) > 0`, the pointwise
payoff `\widehat{V}_i(x)` is at least the market weighted aggregate payoff
`⟪\widehat{V}_i, u_i⟫_H`. -/
@[expose]
def IsNNE {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) : Prop :=
  u ∈ admissibleMarketSet a b n ∧
    ∀ i : Fin n, ∀ᵐ x ∂spatialMeasure a b,
      0 < u i x → ⟪marketPayoff G hsT u i, u i⟫ ≤ marketPayoff G hsT u i x

/-- Definitional unfolding of `IsNNE`. -/
theorem isNNE_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) :
    IsNNE G hsT u =
      (u ∈ admissibleMarketSet a b n ∧
        ∀ i : Fin n, ∀ᵐ x ∂spatialMeasure a b,
          0 < u i x → ⟪marketPayoff G hsT u i, u i⟫ ≤ marketPayoff G hsT u i x) :=
  rfl

@[grind =]
theorem isNNE_iff {a b s T : ℝ} {n : ℕ} {G : DifferentialGame a b s T n} {hsT : s ≤ T}
    {u : MarketL2 a b n} :
    IsNNE G hsT u ↔
      u ∈ admissibleMarketSet a b n ∧
        ∀ i : Fin n, ∀ᵐ x ∂spatialMeasure a b,
          0 < u i x → ⟪marketPayoff G hsT u i, u i⟫ ≤ marketPayoff G hsT u i x :=
  Iff.rfl

/-- Strengthened global almost-everywhere NNE condition requiring
`⟪\widehat{V}_i, u_i⟫_H ≤ \widehat{V}_i(x)` for a.e. `x ∈ [a, b]` across the entire production
interval (including points where `u_i(x) = 0`), corresponding to the population-game Wardrop
equilibrium condition equivalent to the variational inequality on `U^n`. -/
@[expose]
def IsStrongNNE {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) : Prop :=
  u ∈ admissibleMarketSet a b n ∧
    ∀ i : Fin n, ∀ᵐ x ∂spatialMeasure a b,
      ⟪marketPayoff G hsT u i, u i⟫ ≤ marketPayoff G hsT u i x

/-- Definitional unfolding of `IsStrongNNE`. -/
theorem isStrongNNE_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) :
    IsStrongNNE G hsT u =
      (u ∈ admissibleMarketSet a b n ∧
        ∀ i : Fin n, ∀ᵐ x ∂spatialMeasure a b,
          ⟪marketPayoff G hsT u i, u i⟫ ≤ marketPayoff G hsT u i x) :=
  rfl

@[grind =]
theorem isStrongNNE_iff {a b s T : ℝ} {n : ℕ} {G : DifferentialGame a b s T n} {hsT : s ≤ T}
    {u : MarketL2 a b n} :
    IsStrongNNE G hsT u ↔
      u ∈ admissibleMarketSet a b n ∧
        ∀ i : Fin n, ∀ᵐ x ∂spatialMeasure a b,
          ⟪marketPayoff G hsT u i, u i⟫ ≤ marketPayoff G hsT u i x :=
  Iff.rfl

/-- Every strengthened global a.e. NNE satisfies `IsNNE`. -/
theorem IsStrongNNE.isNNE {a b s T : ℝ} {n : ℕ} {G : DifferentialGame a b s T n} {hsT : s ≤ T}
    {u : MarketL2 a b n} (h : IsStrongNNE G hsT u) : IsNNE G hsT u :=
  ⟨h.1, fun i ↦ (h.2 i).mono fun _ hx _ ↦ hx⟩

/-- Mixed Nash equilibrium (MNE) of the infinite-dimensional mixed noncooperative/cooperative
differential game: `u ∈ U^n` and each market `i` maximizes its cooperative weighted aggregate
payoff `⟪v_i, J_i(v_i)⟫_H` over `v_i ∈ U`. -/
@[expose]
def IsMNE {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) : Prop :=
  u ∈ admissibleMarketSet a b n ∧
    ∀ i : Fin n, ∀ v_i ∈ admissibleDensitySet a b,
      ⟪v_i, playerPayoffMap G hsT u i v_i⟫ ≤ ⟪u i, marketPayoff G hsT u i⟫

/-- Definitional unfolding of `IsMNE`. -/
theorem isMNE_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) :
    IsMNE G hsT u =
      (u ∈ admissibleMarketSet a b n ∧
        ∀ i : Fin n, ∀ v_i ∈ admissibleDensitySet a b,
          ⟪v_i, playerPayoffMap G hsT u i v_i⟫ ≤ ⟪u i, marketPayoff G hsT u i⟫) :=
  rfl

@[grind =]
theorem isMNE_iff {a b s T : ℝ} {n : ℕ} {G : DifferentialGame a b s T n} {hsT : s ≤ T}
    {u : MarketL2 a b n} :
    IsMNE G hsT u ↔
      u ∈ admissibleMarketSet a b n ∧
        ∀ i : Fin n, ∀ v_i ∈ admissibleDensitySet a b,
          ⟪v_i, playerPayoffMap G hsT u i v_i⟫ ≤ ⟪u i, marketPayoff G hsT u i⟫ :=
  Iff.rfl

/-- Infinite-dimensional full potential game predicate: a payoff operator `V : H^n → H^n` admits a
functional `K : H^n → ℝ` whose Frechet derivative at every `u ∈ U^n` is `h ↦ ⟪V u, h⟫_{H^n}`. -/
@[expose]
def IsFullPotentialGame (a b : ℝ) {n : ℕ} (V : MarketL2 a b n → MarketL2 a b n) : Prop :=
  ∃ K : MarketL2 a b n → ℝ,
    ∀ u ∈ admissibleMarketSet a b n, HasFDerivAt K (innerSL ℝ (V u)) u

/-- Definitional unfolding of `IsFullPotentialGame`. -/
theorem isFullPotentialGame_def (a b : ℝ) {n : ℕ} (V : MarketL2 a b n → MarketL2 a b n) :
    IsFullPotentialGame a b V =
      (∃ K : MarketL2 a b n → ℝ,
        ∀ u ∈ admissibleMarketSet a b n, HasFDerivAt K (innerSL ℝ (V u)) u) :=
  rfl

@[simp, grind =]
theorem isFullPotentialGame_iff {a b : ℝ} {n : ℕ} {V : MarketL2 a b n → MarketL2 a b n} :
    IsFullPotentialGame a b V ↔
      ∃ K : MarketL2 a b n → ℝ,
        ∀ u ∈ admissibleMarketSet a b n, HasFDerivAt K (innerSL ℝ (V u)) u :=
  Iff.rfl

/-- Uniqueness of the full potential function on `admissibleMarketSet a b n` up to an additive
constant: any two functionals `K₁, K₂` with matching Frechet derivatives at every point of the
convex set `admissibleMarketSet a b n` have constant difference on `admissibleMarketSet a b n`. -/
theorem sub_eq_sub_of_hasFDerivAt_admissibleMarketSet {a b : ℝ} {n : ℕ}
    {K₁ K₂ : MarketL2 a b n → ℝ} {L : MarketL2 a b n → MarketL2 a b n →L[ℝ] ℝ}
    (hK₁ : ∀ u ∈ admissibleMarketSet a b n, HasFDerivAt K₁ (L u) u)
    (hK₂ : ∀ u ∈ admissibleMarketSet a b n, HasFDerivAt K₂ (L u) u)
    {u₁ u₂ : MarketL2 a b n} (hu₁ : u₁ ∈ admissibleMarketSet a b n)
    (hu₂ : u₂ ∈ admissibleMarketSet a b n) :
    K₁ u₁ - K₂ u₁ = K₁ u₂ - K₂ u₂ := by
  let φ : ℝ → MarketL2 a b n := fun t ↦ (1 - t) • u₁ + t • u₂
  let g : ℝ → ℝ := fun t ↦ K₁ (φ t) - K₂ (φ t)
  have hφ_mem : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ admissibleMarketSet a b n := fun t ht ↦
    convex_admissibleMarketSet a b n hu₁ hu₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (u₂ - u₁) t := by
    intro t
    have hd₁ := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).smul_const u₁
    have hd₂ := (hasDerivAt_id t).smul_const u₂
    have hd := hd₁.fun_add hd₂
    have hvec : ((0 - 1 : ℝ) • u₁ + (1 : ℝ) • u₂) = u₂ - u₁ := by
      simp [sub_eq_add_neg, add_comm]
    rwa [hvec] at hd
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g 0 (Icc 0 1) t := by
    intro t ht
    have hd₁ := (hK₁ (φ t) (hφ_mem t ht)).comp_hasDerivAt t (hφ_deriv t)
    have hd₂ := (hK₂ (φ t) (hφ_mem t ht)).comp_hasDerivAt t (hφ_deriv t)
    have hsub := hd₁.fun_sub hd₂
    rw [sub_self] at hsub
    exact hsub.hasDerivWithinAt
  have hdiff : DifferentiableOn ℝ g (Icc 0 1) :=
    fun t ht ↦ (hg_deriv t ht).differentiableWithinAt
  have hfderiv0 : ∀ t ∈ Icc (0 : ℝ) 1, fderivWithin ℝ g (Icc 0 1) t = 0 := by
    intro t ht
    have hf := (hg_deriv t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    ext
    simp [hf]
  have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hdiff hfderiv0
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [g, φ] using hconst

/-- Componentwise variational inequality formulation of the noncooperative differential game:
`u ∈ U^n` and `0 ≤ ⟪\widehat{V}_i, Z_i - u_i⟫_H` for every `i` and every `Z_i ∈ U`. -/
@[expose]
def IsComponentwiseNNEVI {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) : Prop :=
  u ∈ admissibleMarketSet a b n ∧
    ∀ i : Fin n, ∀ Z_i ∈ admissibleDensitySet a b, 0 ≤ ⟪marketPayoff G hsT u i, Z_i - u i⟫

/-- Definitional unfolding of `IsComponentwiseNNEVI`. -/
theorem isComponentwiseNNEVI_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) :
    IsComponentwiseNNEVI G hsT u =
      (u ∈ admissibleMarketSet a b n ∧
        ∀ i : Fin n, ∀ Z_i ∈ admissibleDensitySet a b, 0 ≤ ⟪marketPayoff G hsT u i, Z_i - u i⟫) :=
  rfl

@[grind =]
theorem isComponentwiseNNEVI_iff {a b s T : ℝ} {n : ℕ} {G : DifferentialGame a b s T n}
    {hsT : s ≤ T} {u : MarketL2 a b n} :
    IsComponentwiseNNEVI G hsT u ↔
      u ∈ admissibleMarketSet a b n ∧
        ∀ i : Fin n, ∀ Z_i ∈ admissibleDensitySet a b, 0 ≤ ⟪marketPayoff G hsT u i, Z_i - u i⟫ :=
  Iff.rfl

/-- Product-space variational inequality formulation for the noncooperative differential game:
`u ∈ U^n` and `0 ≤ ⟪P u + Q, Z - u⟫_{H^n}` for all `Z ∈ U^n`. -/
@[expose]
def IsNNEVI {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) : Prop :=
  u ∈ admissibleMarketSet a b n ∧
    ∀ Z ∈ admissibleMarketSet a b n,
      0 ≤ ⟪nneGameOperator G hsT u + gamePayoffConst G hsT, Z - u⟫

/-- Definitional unfolding of `IsNNEVI`. -/
theorem isNNEVI_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) :
    IsNNEVI G hsT u =
      (u ∈ admissibleMarketSet a b n ∧
        ∀ Z ∈ admissibleMarketSet a b n,
           0 ≤ ⟪nneGameOperator G hsT u + gamePayoffConst G hsT, Z - u⟫) :=
  rfl

@[grind =]
theorem isNNEVI_iff {a b s T : ℝ} {n : ℕ} {G : DifferentialGame a b s T n} {hsT : s ≤ T}
    {u : MarketL2 a b n} :
    IsNNEVI G hsT u ↔
      u ∈ admissibleMarketSet a b n ∧
        ∀ Z ∈ admissibleMarketSet a b n,
          0 ≤ ⟪nneGameOperator G hsT u + gamePayoffConst G hsT, Z - u⟫ :=
  Iff.rfl

/-- Equivalence between `IsNNEVI G hsT u` and `GameTheory.IsVariationalInequalitySol` on
`admissibleMarketSet a b n` for `z ↦ nneGameOperator G hsT z + gamePayoffConst G hsT`. -/
theorem isNNEVI_iff_isVariationalInequalitySol {a b s T : ℝ} {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (u : MarketL2 a b n) :
    IsNNEVI G hsT u ↔
      GameTheory.IsVariationalInequalitySol (admissibleMarketSet a b n)
        (fun z ↦ nneGameOperator G hsT z + gamePayoffConst G hsT) u := by
  rw [isNNEVI_iff (G := G), GameTheory.isVariationalInequalitySol_iff]

/-- Product-space variational inequality formulation for the mixed differential game:
`u ∈ U^n` and `⟪P^{\mathrm{MNE}} u + Q, Z - u⟫_{H^n} ≤ 0` for all `Z ∈ U^n`. -/
@[expose]
def IsMNEVI {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) : Prop :=
  u ∈ admissibleMarketSet a b n ∧
    ∀ Z ∈ admissibleMarketSet a b n,
      ⟪mneGameOperator G hsT u + gamePayoffConst G hsT, Z - u⟫ ≤ 0

/-- Definitional unfolding of `IsMNEVI`. -/
theorem isMNEVI_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) :
    IsMNEVI G hsT u =
      (u ∈ admissibleMarketSet a b n ∧
        ∀ Z ∈ admissibleMarketSet a b n,
          ⟪mneGameOperator G hsT u + gamePayoffConst G hsT, Z - u⟫ ≤ 0) :=
  rfl

@[grind =]
theorem isMNEVI_iff {a b s T : ℝ} {n : ℕ} {G : DifferentialGame a b s T n} {hsT : s ≤ T}
    {u : MarketL2 a b n} :
    IsMNEVI G hsT u ↔
      u ∈ admissibleMarketSet a b n ∧
        ∀ Z ∈ admissibleMarketSet a b n,
          ⟪mneGameOperator G hsT u + gamePayoffConst G hsT, Z - u⟫ ≤ 0 :=
  Iff.rfl

/-- Equivalence between `IsMNEVI G hsT u` and `GameTheory.IsVariationalInequalitySol` on
`admissibleMarketSet a b n` for the negated operator
`z ↦ -(mneGameOperator G hsT z + gamePayoffConst G hsT)`. -/
theorem isMNEVI_iff_isVariationalInequalitySol {a b s T : ℝ} {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (u : MarketL2 a b n) :
    IsMNEVI G hsT u ↔
      GameTheory.IsVariationalInequalitySol (admissibleMarketSet a b n)
        (fun z ↦ -(mneGameOperator G hsT z + gamePayoffConst G hsT)) u := by
  rw [isMNEVI_iff, GameTheory.isVariationalInequalitySol_iff]
  refine and_congr_right' (forall_congr' fun Z ↦ imp_congr_right fun _ ↦ ?_)
  rw [inner_neg_left]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Positive definiteness (coercivity) of a bounded linear operator `P ∈ L(H^n)` with modulus
`ε_P`: `ε_P * ‖Z‖ ^ 2 ≤ ⟪P Z, Z⟫_{H^n}` for all `Z ∈ H^n`. -/
@[expose]
def IsCoerciveOperator {a b : ℝ} {n : ℕ} (ε_P : ℝ)
    (P : MarketL2 a b n →L[ℝ] MarketL2 a b n) : Prop :=
  ∀ Z : MarketL2 a b n, ε_P * ‖Z‖ ^ 2 ≤ ⟪P Z, Z⟫

/-- Definitional unfolding of `IsCoerciveOperator`. -/
theorem isCoerciveOperator_def {a b : ℝ} {n : ℕ} (ε_P : ℝ)
    (P : MarketL2 a b n →L[ℝ] MarketL2 a b n) :
    IsCoerciveOperator ε_P P = (∀ Z : MarketL2 a b n, ε_P * ‖Z‖ ^ 2 ≤ ⟪P Z, Z⟫) :=
  rfl

@[simp, grind =]
theorem isCoerciveOperator_iff {a b : ℝ} {n : ℕ} {ε_P : ℝ}
    {P : MarketL2 a b n →L[ℝ] MarketL2 a b n} :
    IsCoerciveOperator ε_P P ↔ ∀ Z : MarketL2 a b n, ε_P * ‖Z‖ ^ 2 ≤ ⟪P Z, Z⟫ :=
  Iff.rfl

/-- Negative definiteness of a bounded linear operator `P ∈ L(H^n)` with modulus `ε_P`:
`⟪P Z, Z⟫_{H^n} ≤ -ε_P * ‖Z‖ ^ 2` for all `Z ∈ H^n`. -/
@[expose]
def IsNegativeDefiniteOperator {a b : ℝ} {n : ℕ} (ε_P : ℝ)
    (P : MarketL2 a b n →L[ℝ] MarketL2 a b n) : Prop :=
  ∀ Z : MarketL2 a b n, ⟪P Z, Z⟫ ≤ -ε_P * ‖Z‖ ^ 2

/-- Definitional unfolding of `IsNegativeDefiniteOperator`. -/
theorem isNegativeDefiniteOperator_def {a b : ℝ} {n : ℕ} (ε_P : ℝ)
    (P : MarketL2 a b n →L[ℝ] MarketL2 a b n) :
    IsNegativeDefiniteOperator ε_P P = (∀ Z : MarketL2 a b n, ⟪P Z, Z⟫ ≤ -ε_P * ‖Z‖ ^ 2) :=
  rfl

@[simp, grind =]
theorem isNegativeDefiniteOperator_iff {a b : ℝ} {n : ℕ} {ε_P : ℝ}
    {P : MarketL2 a b n →L[ℝ] MarketL2 a b n} :
    IsNegativeDefiniteOperator ε_P P ↔ ∀ Z : MarketL2 a b n, ⟪P Z, Z⟫ ≤ -ε_P * ‖Z‖ ^ 2 :=
  Iff.rfl

/-- Duality between `IsNegativeDefiniteOperator` and `IsCoerciveOperator`: `P` is negative definite
with modulus `ε_P` if and only if `-P` is coercive with modulus `ε_P`. -/
theorem isNegativeDefiniteOperator_iff_isCoerciveOperator_neg {a b : ℝ} {n : ℕ} (ε_P : ℝ)
    (P : MarketL2 a b n →L[ℝ] MarketL2 a b n) :
    IsNegativeDefiniteOperator ε_P P ↔ IsCoerciveOperator ε_P (-P) := by
  simp only [isNegativeDefiniteOperator_iff, isCoerciveOperator_iff, neg_apply, inner_neg_left]
  exact forall_congr' fun Z ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Any `ε_P`-coercive linear operator `P` induces `ε_P`-strong monotonicity of every affine shift
`z ↦ P z + Q` on any subset `K ⊆ MarketL2 a b n`. -/
theorem IsCoerciveOperator.isStronglyMonotoneOperatorOn_add {a b : ℝ} {n : ℕ} {ε_P : ℝ}
    {P : MarketL2 a b n →L[ℝ] MarketL2 a b n} (hP : IsCoerciveOperator ε_P P)
    (Q : MarketL2 a b n) (K : Set (MarketL2 a b n)) :
    GameTheory.IsStronglyMonotoneOperatorOn K ε_P (fun z ↦ P z + Q) := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro x _ y _
  have hsub : (P x + Q) - (P y + Q) = P (x - y) := by
    rw [add_sub_add_right_eq_sub, ← map_sub]
  rw [hsub]
  exact hP (x - y)

/-- Lower bound `ε_P ≤ ‖P‖` on a nontrivial market space `MarketL2 a b n` (`a < b`, `n ≠ 0`) for any
`ε_P`-coercive operator `P`. -/
theorem le_opNorm_of_isCoerciveOperator {a b : ℝ} (hab : a < b) {n : ℕ} [NeZero n] {ε_P : ℝ}
    {P : MarketL2 a b n →L[ℝ] MarketL2 a b n} (hP : IsCoerciveOperator ε_P P) :
    ε_P ≤ ‖P‖ := by
  have hnt := nontrivial_marketL2 hab (n := n)
  obtain ⟨Z, hZ⟩ := exists_ne (0 : MarketL2 a b n)
  have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
  have hZ_sq : 0 < ‖Z‖ ^ 2 := sq_pos_of_pos hZ_pos
  have hle : ε_P * ‖Z‖ ^ 2 ≤ ‖P‖ * ‖Z‖ ^ 2 := by
    calc ε_P * ‖Z‖ ^ 2 ≤ ⟪P Z, Z⟫ := hP Z
      _ ≤ ‖P Z‖ * ‖Z‖ := real_inner_le_norm (P Z) Z
      _ ≤ (‖P‖ * ‖Z‖) * ‖Z‖ := mul_le_mul_of_nonneg_right (P.le_opNorm Z) hZ_pos.le
      _ = ‖P‖ * ‖Z‖ ^ 2 := by ring
  exact le_of_mul_le_mul_right hle hZ_sq

/-- Positivity of the operator norm `0 < ‖P‖` for any `ε_P`-coercive operator (`0 < ε_P`) on a
nontrivial market space (`a < b`, `n ≠ 0`). -/
theorem opNorm_pos_of_isCoerciveOperator {a b : ℝ} (hab : a < b) {n : ℕ} [NeZero n] {ε_P : ℝ}
    (hε : 0 < ε_P) {P : MarketL2 a b n →L[ℝ] MarketL2 a b n} (hP : IsCoerciveOperator ε_P P) :
    0 < ‖P‖ :=
  lt_of_lt_of_le hε (le_opNorm_of_isCoerciveOperator hab hP)

end Papers.arxiv_2508_07623
