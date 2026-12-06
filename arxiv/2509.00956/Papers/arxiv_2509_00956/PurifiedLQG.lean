module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Cescon, Andrea Martin, Giancarlo
   Ferrari-Trecate, "On the Global Optimality of Linear Policies for Sinkhorn Distributionally
   Robust Linear Quadratic Control", arXiv:2509.00956 (v1), https://arxiv.org/abs/2509.00956.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Purified Output Reparametrization and Stacked LQG Formulation

This module formalizes the discrete-time linear time-varying (LTV) state-space dynamics, the
purified-observation causal policy bijection, the stacked trajectory matrix identities, and the
causal feedback inversion for finite-horizon Sinkhorn distributionally robust LQG control,
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2509.00956».LtvPlant`: finite-horizon discrete-time LTV state-space matrices
  `(A, B, C)`.
- `Papers.«arxiv-2509.00956».olState`, `Papers.«arxiv-2509.00956».olOutput`,
  `Papers.«arxiv-2509.00956».noiseFreeState`, `Papers.«arxiv-2509.00956».noiseFreeOutput`,
  `Papers.«arxiv-2509.00956».pureNoiseState`, `Papers.«arxiv-2509.00956».purifiedOutput`,
  `Papers.«arxiv-2509.00956».olState_eq_noiseFreeState_add_pureNoiseState`,
  `Papers.«arxiv-2509.00956».olOutput_sub_noiseFreeOutput_eq_purified`: open-loop, noise-free,
  and purified-output trajectories with linear superposition.
- `Papers.«arxiv-2509.00956».CausalPolicyFn`, `Papers.«arxiv-2509.00956».IsCausalPolicy`,
  `Papers.«arxiv-2509.00956».clState`, `Papers.«arxiv-2509.00956».clOutput`,
  `Papers.«arxiv-2509.00956».clInput`, `Papers.«arxiv-2509.00956».clState_measurable`,
  `Papers.«arxiv-2509.00956».clOutput_measurable`, `Papers.«arxiv-2509.00956».clInput_measurable`,
  `Papers.«arxiv-2509.00956».clState_measurable_prod`,
  `Papers.«arxiv-2509.00956».clOutput_measurable_prod`,
  `Papers.«arxiv-2509.00956».clInput_measurable_prod`,
  `Papers.«arxiv-2509.00956».toPurifiedPolicy`, `Papers.«arxiv-2509.00956».ofPurifiedPolicy`,
  `Papers.«arxiv-2509.00956».toPurifiedPolicy_ofPurifiedPolicy`,
  `Papers.«arxiv-2509.00956».ofPurifiedPolicy_toPurifiedPolicy`: closed-loop trajectories,
  measurability, and the two-sided causal policy bijection between measurement-feedback and
  purified-output-feedback policies.
- `Papers.«arxiv-2509.00956».stateTransition`, `Papers.«arxiv-2509.00956».stackedG`,
  `Papers.«arxiv-2509.00956».stackedH`, `Papers.«arxiv-2509.00956».stackedC`,
  `Papers.«arxiv-2509.00956».stackedD`, `Papers.«arxiv-2509.00956».stackedQ`,
  `Papers.«arxiv-2509.00956».stackedR`, `Papers.«arxiv-2509.00956».stackBlock`,
  `Papers.«arxiv-2509.00956».stackState`, `Papers.«arxiv-2509.00956».stackInput`,
  `Papers.«arxiv-2509.00956».stackOutput`, `Papers.«arxiv-2509.00956».stackNoiseW`,
  `Papers.«arxiv-2509.00956».stackNoiseV`, `Papers.«arxiv-2509.00956».stackState_olState_eq`,
  `Papers.«arxiv-2509.00956».stackOutput_olOutput_eq`,
  `Papers.«arxiv-2509.00956».stackOutput_purified_eq`,
  `Papers.«arxiv-2509.00956».trajCost_eq_stacked`,
  `Papers.«arxiv-2509.00956».posSemidef_stackedQ`, `Papers.«arxiv-2509.00956».posDef_stackedR`:
  stacked system operators, linear isometry stacking maps, quadratic cost identity, and
  definiteness preservation.
- `Papers.«arxiv-2509.00956».causalLinSubmodule`, `Papers.«arxiv-2509.00956».strictUpperSubmodule`,
  `Papers.«arxiv-2509.00956».trace_mul_transpose_eq_zero_of_mem_causalLin_of_mem_strictUpper`,
  `Papers.«arxiv-2509.00956».strictUpperSubmodule_eq_orthogonal`,
  `Papers.«arxiv-2509.00956».toOutputLinGain`,
  `Papers.«arxiv-2509.00956».toOutputLinGain_mem_causalLinSubmodule`,
  `Papers.«arxiv-2509.00956».feedback_inversion_mulVec`,
  `Papers.«arxiv-2509.00956».feedback_inversion_euclidean`,
  `Papers.«arxiv-2509.00956».feedback_inversion_trajectory`: causal feedback matrix subspace,
  trace-orthogonal complement, and invertible transformation between purified-output and
  measurement linear feedback gains.

## Source correspondence

- `main.tex`:
  - Section 3 (Eq. (4)): `LtvPlant`, `olState`, `olOutput`, `CausalPolicyFn`,
    `IsCausalPolicy`, `clState`, `clOutput`, `clInput`.
  - Section 4.1 (Eq. (6)): `noiseFreeState`,
    `noiseFreeOutput`, `pureNoiseState`, `purifiedOutput`, `toPurifiedPolicy`,
    `ofPurifiedPolicy`, and causal bijection theorems.
  - Appendix: `stateTransition`, `stackedG`, `stackedH`, `stackedC`,
    `stackedD`, `stackedQ`, `stackedR`, `trajCost_eq_stacked`, `causalLinSubmodule`,
    `strictUpperSubmodule`, `strictUpperSubmodule_eq_orthogonal`, and feedback inversion.
-/

public section

namespace Papers.arxiv_2509_00956

noncomputable section

open Matrix Finset
open scoped RealInnerProductSpace

section StateSpacePlant

variable {T d m p : ℕ}

/-- Finite-horizon discrete-time linear time-varying (LTV) state-space plant with state
transition matrices `A`, control input matrices `B`, and output matrices `C`. -/
@[ext]
structure LtvPlant (T d m p : ℕ) where
  /-- State transition matrices `A_t` for `t < T`. -/
  A : Fin T → Matrix (Fin d) (Fin d) ℝ
  /-- Control input matrices `B_t` for `t < T`. -/
  B : Fin T → Matrix (Fin d) (Fin m) ℝ
  /-- Measurement output matrices `C_t` for `t < T`. -/
  C : Fin T → Matrix (Fin p) (Fin d) ℝ

/-- Open-loop state trajectory `x_0, ..., x_T` of `plant` driven by control `u`, initial
state `x₀`, and process noise `w`. -/
@[expose] def olState (plant : LtvPlant T d m p) (u : Fin T → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin T → EuclideanSpace ℝ (Fin d)) :
    Fin (T + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.induction x₀ fun t xt ↦
    (plant.A t).toEuclideanLin xt + (plant.B t).toEuclideanLin (u t) + w t

@[simp] theorem olState_zero (plant : LtvPlant T d m p) (u : Fin T → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin T → EuclideanSpace ℝ (Fin d)) :
    olState plant u x₀ w 0 = x₀ := rfl

@[simp] theorem olState_succ (plant : LtvPlant T d m p) (u : Fin T → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    olState plant u x₀ w t.succ =
      (plant.A t).toEuclideanLin (olState plant u x₀ w t.castSucc) +
        (plant.B t).toEuclideanLin (u t) + w t := by
  dsimp only [olState]
  exact Fin.induction_succ (motive := fun _ ↦ EuclideanSpace ℝ (Fin d)) x₀
    (fun s xs ↦ (plant.A s).toEuclideanLin xs + (plant.B s).toEuclideanLin (u s) + w s) t

/-- Open-loop output trajectory `y_0, ..., y_{T-1}` of `plant` driven by `u`, `x₀`, `w`, and
measurement noise `v`. -/
@[expose] def olOutput (plant : LtvPlant T d m p) (u : Fin T → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin T → EuclideanSpace ℝ (Fin d))
    (v : Fin T → EuclideanSpace ℝ (Fin p)) (t : Fin T) : EuclideanSpace ℝ (Fin p) :=
  (plant.C t).toEuclideanLin (olState plant u x₀ w t.castSucc) + v t

@[simp] theorem olOutput_apply (plant : LtvPlant T d m p) (u : Fin T → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin T → EuclideanSpace ℝ (Fin d))
    (v : Fin T → EuclideanSpace ℝ (Fin p)) (t : Fin T) :
    olOutput plant u x₀ w v t =
      (plant.C t).toEuclideanLin (olState plant u x₀ w t.castSucc) + v t := rfl

/-- Noise-free state trajectory `\hat{x}_0, ..., \hat{x}_T` initialized at `0` under `u`. -/
@[expose] def noiseFreeState (plant : LtvPlant T d m p) (u : Fin T → EuclideanSpace ℝ (Fin m)) :
    Fin (T + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.induction 0 fun t xhat ↦ (plant.A t).toEuclideanLin xhat + (plant.B t).toEuclideanLin (u t)

@[simp] theorem noiseFreeState_zero (plant : LtvPlant T d m p)
    (u : Fin T → EuclideanSpace ℝ (Fin m)) : noiseFreeState plant u 0 = 0 := rfl

@[simp] theorem noiseFreeState_succ (plant : LtvPlant T d m p)
    (u : Fin T → EuclideanSpace ℝ (Fin m)) (t : Fin T) :
    noiseFreeState plant u t.succ =
      (plant.A t).toEuclideanLin (noiseFreeState plant u t.castSucc) +
        (plant.B t).toEuclideanLin (u t) := by
  dsimp only [noiseFreeState]
  exact Fin.induction_succ (motive := fun _ ↦ EuclideanSpace ℝ (Fin d)) 0
    (fun s xs ↦ (plant.A s).toEuclideanLin xs + (plant.B s).toEuclideanLin (u s)) t

/-- Noise-free output trajectory `\hat{y}_t = C_t \hat{x}_t` under control sequence `u`. -/
@[expose] def noiseFreeOutput (plant : LtvPlant T d m p) (u : Fin T → EuclideanSpace ℝ (Fin m))
    (t : Fin T) : EuclideanSpace ℝ (Fin p) :=
  (plant.C t).toEuclideanLin (noiseFreeState plant u t.castSucc)

@[simp] theorem noiseFreeOutput_apply (plant : LtvPlant T d m p)
    (u : Fin T → EuclideanSpace ℝ (Fin m)) (t : Fin T) :
    noiseFreeOutput plant u t =
      (plant.C t).toEuclideanLin (noiseFreeState plant u t.castSucc) := rfl

/-- Pure-noise (zero-input) state trajectory `x_t^{\mathrm{noise}}` initialized at `x₀` and driven
by process noise `w`. -/
@[expose] def pureNoiseState (plant : LtvPlant T d m p) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin T → EuclideanSpace ℝ (Fin d)) : Fin (T + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.induction x₀ fun t xnoise ↦ (plant.A t).toEuclideanLin xnoise + w t

@[simp] theorem pureNoiseState_zero (plant : LtvPlant T d m p) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin T → EuclideanSpace ℝ (Fin d)) : pureNoiseState plant x₀ w 0 = x₀ := rfl

@[simp] theorem pureNoiseState_succ (plant : LtvPlant T d m p) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    pureNoiseState plant x₀ w t.succ =
      (plant.A t).toEuclideanLin (pureNoiseState plant x₀ w t.castSucc) + w t := by
  dsimp only [pureNoiseState]
  exact Fin.induction_succ (motive := fun _ ↦ EuclideanSpace ℝ (Fin d)) x₀
    (fun s xs ↦ (plant.A s).toEuclideanLin xs + w s) t

/-- Purified output trajectory `\eta_t = C_t x_t^{\mathrm{noise}} + v_t`, independent of control
inputs. -/
@[expose] def purifiedOutput (plant : LtvPlant T d m p) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin p))
    (t : Fin T) : EuclideanSpace ℝ (Fin p) :=
  (plant.C t).toEuclideanLin (pureNoiseState plant x₀ w t.castSucc) + v t

@[simp] theorem purifiedOutput_apply (plant : LtvPlant T d m p) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin p))
    (t : Fin T) :
    purifiedOutput plant x₀ w v t =
      (plant.C t).toEuclideanLin (pureNoiseState plant x₀ w t.castSucc) + v t := rfl

/-- Linear superposition for the state trajectory: `x_t = \hat{x}_t + x_t^{\mathrm{noise}}`. -/
theorem olState_eq_noiseFreeState_add_pureNoiseState (plant : LtvPlant T d m p)
    (u : Fin T → EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin (T + 1)) :
    olState plant u x₀ w t = noiseFreeState plant u t + pureNoiseState plant x₀ w t := by
  induction t using Fin.induction with
  | zero => simp only [olState_zero, noiseFreeState_zero, pureNoiseState_zero, zero_add]
  | succ t ih =>
    simp only [olState_succ plant, noiseFreeState_succ plant, pureNoiseState_succ plant,
      ih, map_add]
    abel

/-- Linear superposition for the output trajectory: `y_t - \hat{y}_t = \eta_t`. -/
theorem olOutput_sub_noiseFreeOutput_eq_purified (plant : LtvPlant T d m p)
    (u : Fin T → EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin p))
    (t : Fin T) :
    olOutput plant u x₀ w v t - noiseFreeOutput plant u t =
      purifiedOutput plant x₀ w v t := by
  simp only [olOutput_apply plant, noiseFreeOutput_apply plant, purifiedOutput_apply plant,
    olState_eq_noiseFreeState_add_pureNoiseState plant, map_add]
  abel

end StateSpacePlant

section CausalPolicies

variable {T d m p : ℕ}

/-- A causal feedback policy maps each prefix of observations `(y_0, ..., y_t)` to a control input
`u_t`. -/
@[nolint defsWithUnderscore] abbrev CausalPolicyFn (T p m : ℕ) :=
  ∀ t : Fin T, (Fin (t.1 + 1) → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin m)

/-- A causal feedback policy is admissible when each stage map `\pi_t` is Borel measurable. -/
@[expose] def IsCausalPolicy (π : CausalPolicyFn T p m) : Prop := ∀ t : Fin T, Measurable (π t)

theorem isCausalPolicy_iff (π : CausalPolicyFn T p m) :
    IsCausalPolicy π ↔ ∀ t : Fin T, Measurable (π t) := Iff.rfl

/-- Auxiliary natural-number-indexed closed-loop state recursion. -/
def clStateNat (plant : LtvPlant T d m p) (π : CausalPolicyFn T p m)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin T → EuclideanSpace ℝ (Fin d))
    (v : Fin T → EuclideanSpace ℝ (Fin p)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | n + 1 =>
    if hn : n < T then
      let tn : Fin T := ⟨n, hn⟩
      let yHist : Fin (n + 1) → EuclideanSpace ℝ (Fin p) := fun s ↦
        have hs : s.1 < T := lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hn
        (plant.C ⟨s.1, hs⟩).toEuclideanLin (clStateNat plant π x₀ w v s.1) + v ⟨s.1, hs⟩
      (plant.A tn).toEuclideanLin (clStateNat plant π x₀ w v n) +
        (plant.B tn).toEuclideanLin (π tn yHist) + w tn
    else 0
termination_by n => n
decreasing_by
  · exact s.isLt
  · exact Nat.lt_succ_self n

/-- Closed-loop state trajectory `x_0, ..., x_T` under causal policy `π` and `(x₀, w, v)`. -/
@[expose] def clState (plant : LtvPlant T d m p) (π : CausalPolicyFn T p m)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin T → EuclideanSpace ℝ (Fin d))
    (v : Fin T → EuclideanSpace ℝ (Fin p)) (t : Fin (T + 1)) : EuclideanSpace ℝ (Fin d) :=
  clStateNat plant π x₀ w v t.1

/-- Closed-loop output trajectory `y_0, ..., y_{T-1}` under causal policy `π` and `(x₀, w, v)`. -/
@[expose] def clOutput (plant : LtvPlant T d m p) (π : CausalPolicyFn T p m)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin T → EuclideanSpace ℝ (Fin d))
    (v : Fin T → EuclideanSpace ℝ (Fin p)) (t : Fin T) : EuclideanSpace ℝ (Fin p) :=
  (plant.C t).toEuclideanLin (clState plant π x₀ w v t.castSucc) + v t

/-- Closed-loop control input sequence `u_0, ..., u_{T-1}` generated by causal policy `π` on
`(x₀, w, v)`. -/
@[expose] def clInput (plant : LtvPlant T d m p) (π : CausalPolicyFn T p m)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin T → EuclideanSpace ℝ (Fin d))
    (v : Fin T → EuclideanSpace ℝ (Fin p)) (t : Fin T) : EuclideanSpace ℝ (Fin m) :=
  π t fun s ↦ clOutput plant π x₀ w v ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt⟩

@[simp] theorem clState_zero (plant : LtvPlant T d m p) (π : CausalPolicyFn T p m)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin T → EuclideanSpace ℝ (Fin d))
    (v : Fin T → EuclideanSpace ℝ (Fin p)) : clState plant π x₀ w v 0 = x₀ := by
  change clStateNat plant π x₀ w v 0 = x₀
  rw [clStateNat]

@[simp] theorem clOutput_apply (plant : LtvPlant T d m p) (π : CausalPolicyFn T p m)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin T → EuclideanSpace ℝ (Fin d))
    (v : Fin T → EuclideanSpace ℝ (Fin p)) (t : Fin T) :
    clOutput plant π x₀ w v t =
      (plant.C t).toEuclideanLin (clState plant π x₀ w v t.castSucc) + v t := rfl

theorem clInput_apply (plant : LtvPlant T d m p) (π : CausalPolicyFn T p m)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin T → EuclideanSpace ℝ (Fin d))
    (v : Fin T → EuclideanSpace ℝ (Fin p)) (t : Fin T) :
    clInput plant π x₀ w v t =
      π t fun s ↦
        clOutput plant π x₀ w v ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt⟩ := rfl

@[simp] theorem clState_succ (plant : LtvPlant T d m p) (π : CausalPolicyFn T p m)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin T → EuclideanSpace ℝ (Fin d))
    (v : Fin T → EuclideanSpace ℝ (Fin p)) (t : Fin T) :
    clState plant π x₀ w v t.succ =
      (plant.A t).toEuclideanLin (clState plant π x₀ w v t.castSucc) +
        (plant.B t).toEuclideanLin (clInput plant π x₀ w v t) + w t := by
  change clStateNat plant π x₀ w v (t.1 + 1) = _
  rw [clStateNat]
  split_ifs with hn
  · rfl
  · exact absurd t.isLt hn

/-- Closed-loop states equal open-loop states driven by `clInput`. -/
theorem clState_eq_olState (plant : LtvPlant T d m p) (π : CausalPolicyFn T p m)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin T → EuclideanSpace ℝ (Fin d))
    (v : Fin T → EuclideanSpace ℝ (Fin p)) :
    clState plant π x₀ w v = olState plant (clInput plant π x₀ w v) x₀ w := by
  funext t
  induction t using Fin.induction with
  | zero => simp only [clState_zero plant, olState_zero]
  | succ t ih => simp only [clState_succ plant, olState_succ plant, ih]

/-- Closed-loop outputs equal open-loop outputs driven by `clInput`. -/
theorem clOutput_eq_olOutput (plant : LtvPlant T d m p) (π : CausalPolicyFn T p m)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin T → EuclideanSpace ℝ (Fin d))
    (v : Fin T → EuclideanSpace ℝ (Fin p)) :
    clOutput plant π x₀ w v = olOutput plant (clInput plant π x₀ w v) x₀ w v := by
  funext t; simp only [clOutput_apply, olOutput_apply, clState_eq_olState plant]

/-- Subtracting the noise-free output from the closed-loop output recovers the purified output. -/
theorem clOutput_sub_noiseFreeOutput_eq_purified (plant : LtvPlant T d m p)
    (π : CausalPolicyFn T p m) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin p)) (t : Fin T) :
    clOutput plant π x₀ w v t - noiseFreeOutput plant (clInput plant π x₀ w v) t =
      purifiedOutput plant x₀ w v t := by
  rw [clOutput_eq_olOutput plant, olOutput_sub_noiseFreeOutput_eq_purified plant]

private lemma measurable_toEuclideanLin {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    Measurable M.toEuclideanLin :=
  M.toEuclideanLin.continuous_of_finiteDimensional.measurable

private lemma measurable_eval {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {f : Ω → ι → E} (hf : Measurable f) (i : ι) : Measurable (fun ω ↦ f ω i) :=
  (measurable_pi_apply i).comp hf

private lemma clStateNat_measurable {Ω : Type*} [MeasurableSpace Ω]
    (plant : LtvPlant T d m p) (π : CausalPolicyFn T p m) (hπ : IsCausalPolicy π)
    {x₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀ : Measurable x₀)
    {w : Ω → Fin T → EuclideanSpace ℝ (Fin d)} (hw : Measurable w)
    {v : Ω → Fin T → EuclideanSpace ℝ (Fin p)} (hv : Measurable v) :
    ∀ n : ℕ, Measurable (fun ω ↦ clStateNat plant π (x₀ ω) (w ω) (v ω) n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have h0 : (fun ω ↦ clStateNat plant π (x₀ ω) (w ω) (v ω) 0) = x₀ :=
        funext fun ω ↦ by rw [clStateNat]
      rw [h0]; exact hx₀
    | succ k =>
      have hsuc : (fun ω ↦ clStateNat plant π (x₀ ω) (w ω) (v ω) (k + 1)) =
          fun ω ↦ if hk : k < T then
            (plant.A ⟨k, hk⟩).toEuclideanLin (clStateNat plant π (x₀ ω) (w ω) (v ω) k) +
              (plant.B ⟨k, hk⟩).toEuclideanLin (π ⟨k, hk⟩ fun s : Fin (k + 1) ↦
                have hs : s.1 < T := lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hk
                (plant.C ⟨s.1, hs⟩).toEuclideanLin
                  (clStateNat plant π (x₀ ω) (w ω) (v ω) s.1) + v ω ⟨s.1, hs⟩) +
              w ω ⟨k, hk⟩
          else 0 := funext fun ω ↦ by rw [clStateNat]
      rw [hsuc]
      split_ifs with hk
      · have hyHist : Measurable (fun ω (s : Fin (k + 1)) ↦
            have hs : s.1 < T := lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hk
            (plant.C ⟨s.1, hs⟩).toEuclideanLin (clStateNat plant π (x₀ ω) (w ω) (v ω) s.1) +
              v ω ⟨s.1, hs⟩) := by
          refine measurable_pi_iff.mpr fun s ↦ ?_
          have hs : s.1 < T := lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hk
          exact ((measurable_toEuclideanLin _).comp (ih s.1 s.isLt)).add
            (measurable_eval hv ⟨s.1, hs⟩)
        exact (((measurable_toEuclideanLin _).comp (ih k (Nat.lt_succ_self k))).add
          ((measurable_toEuclideanLin _).comp ((hπ ⟨k, hk⟩).comp hyHist))).add
          (measurable_eval hw ⟨k, hk⟩)
      · exact measurable_const

/-- Measurability of the closed-loop state trajectory under a causal measurable policy. -/
theorem clState_measurable {Ω : Type*} [MeasurableSpace Ω]
    (plant : LtvPlant T d m p) (π : CausalPolicyFn T p m) (hπ : IsCausalPolicy π)
    {x₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀ : Measurable x₀)
    {w : Ω → Fin T → EuclideanSpace ℝ (Fin d)} (hw : Measurable w)
    {v : Ω → Fin T → EuclideanSpace ℝ (Fin p)} (hv : Measurable v) :
    Measurable (fun ω ↦ clState plant π (x₀ ω) (w ω) (v ω)) :=
  measurable_pi_iff.mpr fun t ↦ clStateNat_measurable plant π hπ hx₀ hw hv t.1

/-- Measurability of the closed-loop output trajectory under a causal measurable policy. -/
theorem clOutput_measurable {Ω : Type*} [MeasurableSpace Ω]
    (plant : LtvPlant T d m p) (π : CausalPolicyFn T p m) (hπ : IsCausalPolicy π)
    {x₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀ : Measurable x₀)
    {w : Ω → Fin T → EuclideanSpace ℝ (Fin d)} (hw : Measurable w)
    {v : Ω → Fin T → EuclideanSpace ℝ (Fin p)} (hv : Measurable v) :
    Measurable (fun ω ↦ clOutput plant π (x₀ ω) (w ω) (v ω)) := by
  refine measurable_pi_iff.mpr fun t ↦ ?_
  simp only [clOutput_apply]
  exact ((measurable_toEuclideanLin (plant.C t)).comp
    (measurable_eval (clState_measurable plant π hπ hx₀ hw hv) t.castSucc)).add
    (measurable_eval hv t)

/-- Measurability of the closed-loop control input sequence under a causal measurable policy. -/
theorem clInput_measurable {Ω : Type*} [MeasurableSpace Ω]
    (plant : LtvPlant T d m p) (π : CausalPolicyFn T p m) (hπ : IsCausalPolicy π)
    {x₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀ : Measurable x₀)
    {w : Ω → Fin T → EuclideanSpace ℝ (Fin d)} (hw : Measurable w)
    {v : Ω → Fin T → EuclideanSpace ℝ (Fin p)} (hv : Measurable v) :
    Measurable (fun ω ↦ clInput plant π (x₀ ω) (w ω) (v ω)) := by
  refine measurable_pi_iff.mpr fun t ↦ ?_
  simp only [clInput_apply]
  have hy := clOutput_measurable plant π hπ hx₀ hw hv
  exact (hπ t).comp (measurable_pi_iff.mpr fun s ↦
    measurable_eval hy ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt⟩)

/-- Product-space Borel measurability of closed-loop states in `(x₀, w, v)`. -/
theorem clState_measurable_prod (plant : LtvPlant T d m p)
    (π : CausalPolicyFn T p m) (hπ : IsCausalPolicy π) :
    Measurable (fun δ : EuclideanSpace ℝ (Fin d) ×
      (Fin T → EuclideanSpace ℝ (Fin d)) × (Fin T → EuclideanSpace ℝ (Fin p)) ↦
      clState plant π δ.1 δ.2.1 δ.2.2) :=
  clState_measurable plant π hπ measurable_fst
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)

/-- Product-space Borel measurability of closed-loop outputs in `(x₀, w, v)`. -/
theorem clOutput_measurable_prod (plant : LtvPlant T d m p)
    (π : CausalPolicyFn T p m) (hπ : IsCausalPolicy π) :
    Measurable (fun δ : EuclideanSpace ℝ (Fin d) ×
      (Fin T → EuclideanSpace ℝ (Fin d)) × (Fin T → EuclideanSpace ℝ (Fin p)) ↦
      clOutput plant π δ.1 δ.2.1 δ.2.2) :=
  clOutput_measurable plant π hπ measurable_fst
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)

/-- Product-space Borel measurability of closed-loop inputs in `(x₀, w, v)`. -/
theorem clInput_measurable_prod (plant : LtvPlant T d m p)
    (π : CausalPolicyFn T p m) (hπ : IsCausalPolicy π) :
    Measurable (fun δ : EuclideanSpace ℝ (Fin d) ×
      (Fin T → EuclideanSpace ℝ (Fin d)) × (Fin T → EuclideanSpace ℝ (Fin p)) ↦
      clInput plant π δ.1 δ.2.1 δ.2.2) :=
  clInput_measurable plant π hπ measurable_fst
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)

/-- Zero-padded extension of a length-`(t + 1)` prefix to a horizon-`T` trajectory. -/
def extendPrefix {E : Type*} [Zero E] (t : Fin T) (hist : Fin (t.1 + 1) → E) : Fin T → E :=
  fun s ↦ if hs : s.1 < t.1 + 1 then hist ⟨s.1, hs⟩ else 0

private lemma extendPrefix_apply_le {E : Type*} [Zero E] (t : Fin T)
    (hist : Fin (t.1 + 1) → E) (s : Fin (t.1 + 1)) :
    extendPrefix t hist ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt⟩ = hist s := by
  simp [extendPrefix, s.isLt]

private lemma measurable_extendPrefix {E : Type*} [MeasurableSpace E] [Zero E] (t : Fin T) :
    Measurable (extendPrefix (E := E) t) := by
  refine measurable_pi_iff.mpr fun s ↦ ?_
  by_cases hs : s.1 < t.1 + 1
  · have h : (fun hist : Fin (t.1 + 1) → E ↦ extendPrefix t hist s) =
        fun hist ↦ hist (⟨s.1, hs⟩ : Fin (t.1 + 1)) := by
      funext hist; dsimp only [extendPrefix]; split_ifs; rfl
    rw [h]; exact measurable_pi_apply (⟨s.1, hs⟩ : Fin (t.1 + 1))
  · have h : (fun hist : Fin (t.1 + 1) → E ↦ extendPrefix t hist s) = fun _ ↦ 0 := by
      funext hist; dsimp only [extendPrefix]; split_ifs; rfl
    rw [h]; exact measurable_const

/-- Forward causal policy map sending a measurement-feedback policy `\pi \in \mathcal{U}_y` to
an equivalent purified-output feedback policy `\tilde{\pi} \in \mathcal{U}_\eta`. -/
def toPurifiedPolicy (plant : LtvPlant T d m p) (π : CausalPolicyFn T p m) :
    CausalPolicyFn T p m :=
  fun t ηHist ↦ clInput plant π 0 0 (extendPrefix t ηHist) t

/-- Auxiliary noise-free state recursion induced by a purified-output policy and output
trajectory. -/
def noiseFreeStateOfPurifiedNat (plant : LtvPlant T d m p) (π' : CausalPolicyFn T p m)
    (y : Fin T → EuclideanSpace ℝ (Fin p)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | n + 1 =>
    if hn : n < T then
      let tn : Fin T := ⟨n, hn⟩
      let ηHist : Fin (n + 1) → EuclideanSpace ℝ (Fin p) := fun s ↦
        have hs : s.1 < T := lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hn
        y ⟨s.1, hs⟩ -
          (plant.C ⟨s.1, hs⟩).toEuclideanLin (noiseFreeStateOfPurifiedNat plant π' y s.1)
      (plant.A tn).toEuclideanLin (noiseFreeStateOfPurifiedNat plant π' y n) +
        (plant.B tn).toEuclideanLin (π' tn ηHist)
    else 0
termination_by n => n
decreasing_by
  · exact s.isLt
  · exact Nat.lt_succ_self n

/-- Reconstructed purified output `y_t - C_t \hat{x}_t` from an output trajectory `y`. -/
def purifiedOfOutput (plant : LtvPlant T d m p) (π' : CausalPolicyFn T p m)
    (y : Fin T → EuclideanSpace ℝ (Fin p)) (t : Fin T) : EuclideanSpace ℝ (Fin p) :=
  y t - (plant.C t).toEuclideanLin (noiseFreeStateOfPurifiedNat plant π' y t.1)

/-- Control input generated by purified-output policy `π'` on output trajectory `y`. -/
def inputOfPurified (plant : LtvPlant T d m p) (π' : CausalPolicyFn T p m)
    (y : Fin T → EuclideanSpace ℝ (Fin p)) (t : Fin T) : EuclideanSpace ℝ (Fin m) :=
  π' t fun s ↦
    purifiedOfOutput plant π' y ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt⟩

/-- Inverse causal policy map sending a purified-output feedback policy
`\tilde{\pi} \in \mathcal{U}_\eta` to an equivalent measurement-feedback policy
`\pi \in \mathcal{U}_y`. -/
def ofPurifiedPolicy (plant : LtvPlant T d m p) (π' : CausalPolicyFn T p m) :
    CausalPolicyFn T p m :=
  fun t yHist ↦ inputOfPurified plant π' (extendPrefix t yHist) t

/-- `toPurifiedPolicy` preserves Borel measurability at every stage. -/
theorem isCausalPolicy_toPurifiedPolicy (plant : LtvPlant T d m p)
    {π : CausalPolicyFn T p m} (hπ : IsCausalPolicy π) :
    IsCausalPolicy (toPurifiedPolicy plant π) := by
  intro t
  have hcl := clInput_measurable plant π hπ
    (x₀ := fun _ : Fin T → EuclideanSpace ℝ (Fin p) ↦ (0 : EuclideanSpace ℝ (Fin d)))
    measurable_const
    (w := fun _ : Fin T → EuclideanSpace ℝ (Fin p) ↦ (0 : Fin T → EuclideanSpace ℝ (Fin d)))
    measurable_const (v := id) measurable_id
  exact (measurable_eval hcl t).comp (measurable_extendPrefix t)

private lemma noiseFreeStateOfPurifiedNat_measurable (plant : LtvPlant T d m p)
    {π' : CausalPolicyFn T p m} (hπ' : IsCausalPolicy π') :
    ∀ n : ℕ, Measurable (fun y : Fin T → EuclideanSpace ℝ (Fin p) ↦
      noiseFreeStateOfPurifiedNat plant π' y n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have h0 : (fun y : Fin T → EuclideanSpace ℝ (Fin p) ↦
          noiseFreeStateOfPurifiedNat plant π' y 0) = fun _ ↦ 0 :=
        funext fun y ↦ by rw [noiseFreeStateOfPurifiedNat]
      rw [h0]; exact measurable_const
    | succ k =>
      have hsuc : (fun y : Fin T → EuclideanSpace ℝ (Fin p) ↦
          noiseFreeStateOfPurifiedNat plant π' y (k + 1)) =
          fun y ↦ if hk : k < T then
            (plant.A ⟨k, hk⟩).toEuclideanLin (noiseFreeStateOfPurifiedNat plant π' y k) +
              (plant.B ⟨k, hk⟩).toEuclideanLin (π' ⟨k, hk⟩ fun s : Fin (k + 1) ↦
                have hs : s.1 < T := lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hk
                y ⟨s.1, hs⟩ - (plant.C ⟨s.1, hs⟩).toEuclideanLin
                  (noiseFreeStateOfPurifiedNat plant π' y s.1))
          else 0 := funext fun y ↦ by rw [noiseFreeStateOfPurifiedNat]
      rw [hsuc]
      split_ifs with hk
      · have hη : Measurable (fun (y : Fin T → EuclideanSpace ℝ (Fin p)) (s : Fin (k + 1)) ↦
            have hs : s.1 < T := lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hk
            y ⟨s.1, hs⟩ - (plant.C ⟨s.1, hs⟩).toEuclideanLin
              (noiseFreeStateOfPurifiedNat plant π' y s.1)) := by
          refine measurable_pi_iff.mpr fun s ↦ ?_
          have hs : s.1 < T := lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hk
          exact (measurable_pi_apply ⟨s.1, hs⟩).sub
            ((measurable_toEuclideanLin _).comp (ih s.1 s.isLt))
        exact ((measurable_toEuclideanLin _).comp (ih k (Nat.lt_succ_self k))).add
          ((measurable_toEuclideanLin _).comp ((hπ' ⟨k, hk⟩).comp hη))
      · exact measurable_const

/-- `ofPurifiedPolicy` preserves Borel measurability at every stage. -/
theorem isCausalPolicy_ofPurifiedPolicy (plant : LtvPlant T d m p)
    {π' : CausalPolicyFn T p m} (hπ' : IsCausalPolicy π') :
    IsCausalPolicy (ofPurifiedPolicy plant π') := by
  intro t
  have hpur : ∀ s : Fin T, Measurable (fun y : Fin T → EuclideanSpace ℝ (Fin p) ↦
      purifiedOfOutput plant π' y s) := fun s ↦
    (measurable_pi_apply s).sub ((measurable_toEuclideanLin (plant.C s)).comp
      (noiseFreeStateOfPurifiedNat_measurable plant hπ' s.1))
  have hinp : Measurable (fun y : Fin T → EuclideanSpace ℝ (Fin p) ↦
      inputOfPurified plant π' y t) :=
    (hπ' t).comp (measurable_pi_iff.mpr fun s ↦
      hpur ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt⟩)
  exact hinp.comp (measurable_extendPrefix t)

private lemma clStateNat_congr_prefix (plant : LtvPlant T d m p) (π : CausalPolicyFn T p m)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin T → EuclideanSpace ℝ (Fin d))
    (v₁ v₂ : Fin T → EuclideanSpace ℝ (Fin p)) :
    ∀ n : ℕ, (∀ s : Fin T, s.1 < n → v₁ s = v₂ s) →
      clStateNat plant π x₀ w v₁ n = clStateNat plant π x₀ w v₂ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hv; cases n with
    | zero => rw [clStateNat, clStateNat]
    | succ k =>
      rw [clStateNat, clStateNat]; split_ifs with hk
      · dsimp only
        rw [ih k (Nat.lt_succ_self k) fun s hs ↦ hv s (Nat.lt_succ_of_lt hs)]
        congr 4; funext s
        rw [ih s.1 s.isLt fun r hr ↦ hv r (hr.trans s.isLt),
          hv ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hk⟩ s.isLt]
      · rfl

private lemma clInput_congr_prefix (plant : LtvPlant T d m p) (π : CausalPolicyFn T p m)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin T → EuclideanSpace ℝ (Fin d))
    (v₁ v₂ : Fin T → EuclideanSpace ℝ (Fin p)) (t : Fin T)
    (hv : ∀ s : Fin T, s.1 ≤ t.1 → v₁ s = v₂ s) :
    clInput plant π x₀ w v₁ t = clInput plant π x₀ w v₂ t := by
  simp only [clInput_apply, clOutput_apply, clState, Fin.val_castSucc]
  congr 1; funext s
  have hs : s.1 < T := lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt
  rw [clStateNat_congr_prefix plant π x₀ w v₁ v₂ s.1 fun r hr ↦
      hv r (Nat.le_of_lt_succ (hr.trans s.isLt)), hv ⟨s.1, hs⟩ (Nat.lt_succ_iff.mp s.isLt)]

private lemma noiseFreeStateOfPurifiedNat_congr_prefix (plant : LtvPlant T d m p)
    (π' : CausalPolicyFn T p m) (y₁ y₂ : Fin T → EuclideanSpace ℝ (Fin p)) :
    ∀ n : ℕ, (∀ s : Fin T, s.1 < n → y₁ s = y₂ s) →
      noiseFreeStateOfPurifiedNat plant π' y₁ n = noiseFreeStateOfPurifiedNat plant π' y₂ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hy; cases n with
    | zero => rw [noiseFreeStateOfPurifiedNat, noiseFreeStateOfPurifiedNat]
    | succ k =>
      rw [noiseFreeStateOfPurifiedNat, noiseFreeStateOfPurifiedNat]; split_ifs with hk
      · dsimp only
        have h1 := ih k (Nat.lt_succ_self k) fun s hs ↦ hy s (Nat.lt_succ_of_lt hs)
        have h2 : (fun s : Fin (k + 1) ↦
            y₁ ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hk⟩ -
              (plant.C ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hk⟩).toEuclideanLin
                (noiseFreeStateOfPurifiedNat plant π' y₁ s.1)) =
          (fun s : Fin (k + 1) ↦
            y₂ ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hk⟩ -
              (plant.C ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hk⟩).toEuclideanLin
                (noiseFreeStateOfPurifiedNat plant π' y₂ s.1)) := by
          funext s
          rw [ih s.1 s.isLt fun r hr ↦ hy r (hr.trans s.isLt),
            hy ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hk⟩ s.isLt]
        rw [h1, h2]
      · rfl

private lemma inputOfPurified_congr_prefix (plant : LtvPlant T d m p)
    (π' : CausalPolicyFn T p m) (y₁ y₂ : Fin T → EuclideanSpace ℝ (Fin p)) (t : Fin T)
    (hy : ∀ s : Fin T, s.1 ≤ t.1 → y₁ s = y₂ s) :
    inputOfPurified plant π' y₁ t = inputOfPurified plant π' y₂ t := by
  simp only [inputOfPurified, purifiedOfOutput]
  congr 1; funext s
  have hs : s.1 < T := lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt
  rw [noiseFreeStateOfPurifiedNat_congr_prefix plant π' y₁ y₂ s.1 fun r hr ↦
      hy r (Nat.le_of_lt_succ (hr.trans s.isLt)), hy ⟨s.1, hs⟩ (Nat.lt_succ_iff.mp s.isLt)]

private lemma toPurifiedPolicy_eval_traj (plant : LtvPlant T d m p) (π : CausalPolicyFn T p m)
    (η : Fin T → EuclideanSpace ℝ (Fin p)) (t : Fin T) :
    toPurifiedPolicy plant π t
        (fun s ↦ η ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt⟩) =
      clInput plant π 0 0 η t :=
  clInput_congr_prefix plant π 0 0 _ η t fun s hs ↦
    extendPrefix_apply_le t _ ⟨s.1, Nat.lt_succ_of_le hs⟩

private lemma ofPurifiedPolicy_eval_traj (plant : LtvPlant T d m p) (π' : CausalPolicyFn T p m)
    (y : Fin T → EuclideanSpace ℝ (Fin p)) (t : Fin T) :
    ofPurifiedPolicy plant π' t
        (fun s ↦ y ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt⟩) =
      inputOfPurified plant π' y t :=
  inputOfPurified_congr_prefix plant π' _ y t fun s hs ↦
    extendPrefix_apply_le t _ ⟨s.1, Nat.lt_succ_of_le hs⟩

private lemma clStateNat_eq_add_pureNoise (plant : LtvPlant T d m p) (π : CausalPolicyFn T p m)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin T → EuclideanSpace ℝ (Fin d))
    (v : Fin T → EuclideanSpace ℝ (Fin p)) :
    ∀ k : ℕ, (hk : k ≤ T) →
      clStateNat plant π x₀ w v k =
        clStateNat plant π 0 0 (purifiedOutput plant x₀ w v) k +
          pureNoiseState plant x₀ w ⟨k, Nat.lt_succ_of_le hk⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; cases k with
    | zero => rw [clStateNat, clStateNat]; exact (zero_add _).symm
    | succ k =>
      have hkT : k < T := hk
      rw [clStateNat, clStateNat]; split_ifs; dsimp only
      have hy : (fun s : Fin (k + 1) ↦
          (plant.C ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hkT⟩).toEuclideanLin
            (clStateNat plant π x₀ w v s.1) +
            v ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hkT⟩) =
        (fun s : Fin (k + 1) ↦
          (plant.C ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hkT⟩).toEuclideanLin
            (clStateNat plant π 0 0 (purifiedOutput plant x₀ w v) s.1) +
            purifiedOutput plant x₀ w v ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hkT⟩) := by
        funext s; have hs : s.1 < T := lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hkT
        rw [ih s.1 s.isLt (Nat.le_of_lt hs), map_add, purifiedOutput_apply]
        have hcast : (⟨s.1, Nat.lt_succ_of_le (Nat.le_of_lt hs)⟩ : Fin (T + 1)) =
            (⟨s.1, hs⟩ : Fin T).castSucc := rfl
        rw [hcast]; abel
      rw [hy, ih k (Nat.lt_succ_self k) (Nat.le_of_lt hkT), map_add]
      have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (T + 1)) = (⟨k, hkT⟩ : Fin T).succ := rfl
      have hcastk : (⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hkT)⟩ : Fin (T + 1)) =
          (⟨k, hkT⟩ : Fin T).castSucc := rfl
      rw [hsucc, pureNoiseState_succ, hcastk]; simp only [Pi.zero_apply, add_zero]; abel

/-- Evaluating the transformed purified-output policy `toPurifiedPolicy plant π` along the
purified output trajectory reproduces the closed-loop control inputs of `π`. -/
theorem clInput_eq_purifiedInput (plant : LtvPlant T d m p) (π : CausalPolicyFn T p m)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin T → EuclideanSpace ℝ (Fin d))
    (v : Fin T → EuclideanSpace ℝ (Fin p)) (t : Fin T) :
    (toPurifiedPolicy plant π) t
        (fun s ↦ purifiedOutput plant x₀ w v
          ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt⟩) =
      clInput plant π x₀ w v t := by
  rw [toPurifiedPolicy_eval_traj]
  simp only [clInput_apply, clOutput_apply, clState, Fin.val_castSucc]
  congr 1; funext s
  have hs : s.1 < T := lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt
  rw [clStateNat_eq_add_pureNoise plant π x₀ w v s.1 (Nat.le_of_lt hs), map_add,
    purifiedOutput_apply]
  have hcast : (⟨s.1, Nat.lt_succ_of_le (Nat.le_of_lt hs)⟩ : Fin (T + 1)) =
      (⟨s.1, hs⟩ : Fin T).castSucc := rfl
  rw [hcast]; abel

private lemma clStateNat_ofPurified_eq (plant : LtvPlant T d m p) (π' : CausalPolicyFn T p m)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin T → EuclideanSpace ℝ (Fin d))
    (v : Fin T → EuclideanSpace ℝ (Fin p)) :
    ∀ k : ℕ, (hk : k ≤ T) →
      clStateNat plant (ofPurifiedPolicy plant π') x₀ w v k =
        noiseFreeStateOfPurifiedNat plant π'
            (clOutput plant (ofPurifiedPolicy plant π') x₀ w v) k +
          pureNoiseState plant x₀ w ⟨k, Nat.lt_succ_of_le hk⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; cases k with
    | zero => rw [clStateNat, noiseFreeStateOfPurifiedNat]; exact (zero_add _).symm
    | succ k =>
      have hkT : k < T := hk
      set y := clOutput plant (ofPurifiedPolicy plant π') x₀ w v
      rw [clStateNat, noiseFreeStateOfPurifiedNat]; split_ifs; dsimp only
      have hyArg : (fun s : Fin (k + 1) ↦
          (plant.C ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hkT⟩).toEuclideanLin
            (clStateNat plant (ofPurifiedPolicy plant π') x₀ w v s.1) +
            v ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hkT⟩) =
        (fun s : Fin (k + 1) ↦ y ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hkT⟩) := rfl
      have hu : ofPurifiedPolicy plant π' ⟨k, hkT⟩ (fun s : Fin (k + 1) ↦
          y ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hkT⟩) =
        π' ⟨k, hkT⟩ (fun s : Fin (k + 1) ↦
          y ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hkT⟩ -
            (plant.C ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hkT⟩).toEuclideanLin
              (noiseFreeStateOfPurifiedNat plant π' y s.1)) :=
        ofPurifiedPolicy_eval_traj plant π' y ⟨k, hkT⟩
      rw [hyArg, hu, ih k (Nat.lt_succ_self k) (Nat.le_of_lt hkT), map_add]
      have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (T + 1)) = (⟨k, hkT⟩ : Fin T).succ := rfl
      have hcastk : (⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hkT)⟩ : Fin (T + 1)) =
          (⟨k, hkT⟩ : Fin T).castSucc := rfl
      rw [hsucc, pureNoiseState_succ, hcastk]; abel

/-- Closed-loop control inputs under `ofPurifiedPolicy plant π'` agree with evaluating `π'` on the
purified output trajectory. -/
theorem clInput_ofPurifiedPolicy_eq (plant : LtvPlant T d m p) (π' : CausalPolicyFn T p m)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin T → EuclideanSpace ℝ (Fin d))
    (v : Fin T → EuclideanSpace ℝ (Fin p)) (t : Fin T) :
    clInput plant (ofPurifiedPolicy plant π') x₀ w v t =
      π' t (fun s ↦ purifiedOutput plant x₀ w v
        ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt⟩) := by
  rw [clInput_apply, ofPurifiedPolicy_eval_traj]; simp only [inputOfPurified]
  congr 1; funext s
  have hs : s.1 < T := lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt
  have hst := clStateNat_ofPurified_eq plant π' x₀ w v s.1 (Nat.le_of_lt hs)
  simp only [purifiedOfOutput, clOutput_apply, clState, Fin.val_castSucc]
  rw [hst, map_add, purifiedOutput_apply]
  have hcast : (⟨s.1, Nat.lt_succ_of_le (Nat.le_of_lt hs)⟩ : Fin (T + 1)) =
      (⟨s.1, hs⟩ : Fin T).castSucc := rfl
  rw [hcast]; abel

private lemma purifiedOutput_zero_zero (plant : LtvPlant T d m p)
    (η : Fin T → EuclideanSpace ℝ (Fin p)) (t : Fin T) : purifiedOutput plant 0 0 η t = η t := by
  have hpure : ∀ s : Fin (T + 1), pureNoiseState plant 0 0 s = 0 := fun s ↦ by
    induction s using Fin.induction with | zero => simp | succ s ih => simp [ih]
  simp [purifiedOutput_apply, hpure]

/-- `toPurifiedPolicy` is a left inverse to `ofPurifiedPolicy`. -/
@[simp] theorem toPurifiedPolicy_ofPurifiedPolicy (plant : LtvPlant T d m p)
    (π' : CausalPolicyFn T p m) : toPurifiedPolicy plant (ofPurifiedPolicy plant π') = π' := by
  funext t ηHist; rw [toPurifiedPolicy, clInput_ofPurifiedPolicy_eq plant]
  congr 1; funext s; rw [purifiedOutput_zero_zero plant, extendPrefix_apply_le]

private lemma noiseFreeStateOfPurifiedNat_toPurified (plant : LtvPlant T d m p)
    (π : CausalPolicyFn T p m) (y : Fin T → EuclideanSpace ℝ (Fin p)) :
    ∀ k : ℕ, (hk : k ≤ T) →
      noiseFreeStateOfPurifiedNat plant (toPurifiedPolicy plant π) y k =
        clStateNat plant π 0 0 (purifiedOfOutput plant (toPurifiedPolicy plant π) y) k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; cases k with
    | zero => rw [noiseFreeStateOfPurifiedNat, clStateNat]
    | succ k =>
      have hkT : k < T := hk
      set π' := toPurifiedPolicy plant π
      set η := purifiedOfOutput plant π' y
      rw [noiseFreeStateOfPurifiedNat, clStateNat]; split_ifs; dsimp only
      have hη : (fun s : Fin (k + 1) ↦
          y ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hkT⟩ -
            (plant.C ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hkT⟩).toEuclideanLin
              (noiseFreeStateOfPurifiedNat plant π' y s.1)) =
        (fun s : Fin (k + 1) ↦ η ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hkT⟩) := rfl
      have hy : (fun s : Fin (k + 1) ↦
          (plant.C ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hkT⟩).toEuclideanLin
            (clStateNat plant π 0 0 η s.1) +
            η ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hkT⟩) =
        (fun s : Fin (k + 1) ↦ y ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hkT⟩) := by
        funext s; have hs : s.1 < T := lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hkT
        rw [← ih s.1 s.isLt (Nat.le_of_lt hs)]; simp only [η, purifiedOfOutput]; abel
      have hu : π' ⟨k, hkT⟩ (fun s : Fin (k + 1) ↦
          η ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hkT⟩) =
        π ⟨k, hkT⟩ (fun s : Fin (k + 1) ↦
          y ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) hkT⟩) := by
        dsimp only [π']; rw [toPurifiedPolicy_eval_traj, clInput_apply]; congr 1
      rw [ih k (Nat.lt_succ_self k) (Nat.le_of_lt hkT), hη, hy, hu]
      simp only [Pi.zero_apply, add_zero]

/-- `ofPurifiedPolicy` is a left inverse to `toPurifiedPolicy`. -/
@[simp] theorem ofPurifiedPolicy_toPurifiedPolicy (plant : LtvPlant T d m p)
    (π : CausalPolicyFn T p m) : ofPurifiedPolicy plant (toPurifiedPolicy plant π) = π := by
  funext t yHist; set y := extendPrefix t yHist
  set π' := toPurifiedPolicy plant π; set η := purifiedOfOutput plant π' y
  change inputOfPurified plant π' y t = π t yHist
  rw [inputOfPurified]; dsimp only [π']; rw [toPurifiedPolicy_eval_traj, clInput_apply]
  congr 1; funext s; have hs : s.1 < T := lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt
  rw [clOutput_apply, clState, Fin.val_castSucc,
    ← noiseFreeStateOfPurifiedNat_toPurified plant π y s.1 (Nat.le_of_lt hs)]
  simp only [purifiedOfOutput]; dsimp only [y]; rw [extendPrefix_apply_le t yHist s]; abel

end CausalPolicies

section StackedSystem

variable {T d m p : ℕ}

/-- State transition matrix `A_s^t = \prod_{k=s}^{t-1} A_k` for `s \le t`, and `1` for `t \le s`. -/
def stateTransition (A : Fin T → Matrix (Fin d) (Fin d) ℝ) (s : ℕ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 1
  | t + 1 =>
    if s ≤ t then (if ht : t < T then A ⟨t, ht⟩ else 1) * stateTransition A s t else 1

@[simp] theorem stateTransition_self (A : Fin T → Matrix (Fin d) (Fin d) ℝ) (s : ℕ) :
    stateTransition A s s = 1 := by
  cases s with | zero => rfl | succ k => simp [stateTransition]

theorem stateTransition_succ_right (A : Fin T → Matrix (Fin d) (Fin d) ℝ) {s : ℕ} (t : Fin T)
    (hst : s ≤ t.1) : stateTransition A s (t.1 + 1) = A t * stateTransition A s t.1 := by
  simp [stateTransition, hst, t.isLt]

/-- Stacked process-noise-to-state matrix `G` of size `(T + 1) d \times (T + 1) d`. -/
@[expose] def stackedG (plant : LtvPlant T d m p) :
    Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ :=
  Matrix.of fun (t, i) (s, j) ↦
    if s.1 ≤ t.1 then stateTransition plant.A s.1 t.1 i j else 0

@[simp] theorem stackedG_apply (plant : LtvPlant T d m p) (t s : Fin (T + 1)) (i j : Fin d) :
    stackedG plant (t, i) (s, j) =
      if s.1 ≤ t.1 then stateTransition plant.A s.1 t.1 i j else 0 := rfl

/-- Stacked input-to-state matrix `H` of size `(T + 1) d \times T m`. -/
@[expose] def stackedH (plant : LtvPlant T d m p) :
    Matrix (Fin (T + 1) × Fin d) (Fin T × Fin m) ℝ :=
  Matrix.of fun (t, i) (s, j) ↦
    if s.1 < t.1 then (stateTransition plant.A (s.1 + 1) t.1 * plant.B s) i j else 0

@[simp] theorem stackedH_apply (plant : LtvPlant T d m p) (t : Fin (T + 1)) (s : Fin T)
    (i : Fin d) (j : Fin m) :
    stackedH plant (t, i) (s, j) =
      if s.1 < t.1 then (stateTransition plant.A (s.1 + 1) t.1 * plant.B s) i j else 0 := rfl

/-- Stacked state-to-output matrix `C` of size `T p \times (T + 1) d`. -/
@[expose] def stackedC (plant : LtvPlant T d m p) :
    Matrix (Fin T × Fin p) (Fin (T + 1) × Fin d) ℝ :=
  Matrix.of fun (t, i) (s, j) ↦ if s = t.castSucc then plant.C t i j else 0

@[simp] theorem stackedC_apply (plant : LtvPlant T d m p) (t : Fin T) (s : Fin (T + 1))
    (i : Fin p) (j : Fin d) :
    stackedC plant (t, i) (s, j) = if s = t.castSucc then plant.C t i j else 0 := rfl

/-- Stacked exogenous-noise-to-purified-output matrix `D = C G` of size `T p \times (T + 1) d`. -/
@[expose] def stackedD (plant : LtvPlant T d m p) :
    Matrix (Fin T × Fin p) (Fin (T + 1) × Fin d) ℝ :=
  stackedC plant * stackedG plant

theorem stackedD_def (plant : LtvPlant T d m p) :
    stackedD plant = stackedC plant * stackedG plant := rfl

/-- Stacked block-diagonal state cost matrix `Q = \mathrm{blkdiag}(Q_0, ..., Q_T)`. -/
@[expose] def stackedQ (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ :=
  Matrix.of fun (t, i) (s, j) ↦ if t = s then Q t i j else 0

@[simp] theorem stackedQ_apply (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ)
    (t s : Fin (T + 1)) (i j : Fin d) :
    stackedQ Q (t, i) (s, j) = if t = s then Q t i j else 0 := rfl

/-- Stacked block-diagonal input cost matrix `R = \mathrm{blkdiag}(R_0, ..., R_{T-1})`. -/
@[expose] def stackedR (R : Fin T → Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ :=
  Matrix.of fun (t, i) (s, j) ↦ if t = s then R t i j else 0

@[simp] theorem stackedR_apply (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (t s : Fin T) (i j : Fin m) :
    stackedR R (t, i) (s, j) = if t = s then R t i j else 0 := rfl

/-- Linear equivalence stacking a sequence of `K` vectors in `\mathbb{R}^n` into
`\mathbb{R}^{K \times n}`. -/
@[expose, nolint defsWithUnderscore] def stackBlock (K n : ℕ) :
    (Fin K → EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin K × Fin n) where
  toFun x := WithLp.toLp 2 fun (t, i) ↦ x t i
  invFun z t := WithLp.toLp 2 fun i ↦ z (t, i)
  left_inv x := by ext t i; rfl
  right_inv z := by ext ⟨t, i⟩; rfl
  map_add' x y := by ext ⟨t, i⟩; rfl
  map_smul' c x := by ext ⟨t, i⟩; rfl

@[simp] theorem stackBlock_apply {K n : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin n))
    (t : Fin K) (i : Fin n) : stackBlock K n x (t, i) = x t i := rfl

@[simp] theorem stackBlock_symm_apply {K n : ℕ} (z : EuclideanSpace ℝ (Fin K × Fin n))
    (t : Fin K) (i : Fin n) : (stackBlock K n).symm z t i = z (t, i) := rfl

/-- Linear isometry equivalence stacking `PiLp 2` block vectors into `EuclideanSpace`. -/
@[nolint defsWithUnderscore] def stackLpIso (K n : ℕ) :
    PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin K × Fin n) where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Fin K → EuclideanSpace ℝ (Fin n))).trans
    (stackBlock K n)
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      PiLp.norm_sq_eq_of_L2]
    simp only [LinearEquiv.trans_apply, WithLp.linearEquiv_apply, stackBlock_apply,
      Fintype.sum_prod_type, EuclideanSpace.real_norm_sq_eq]
    rfl

theorem inner_stackBlock {K n : ℕ} (x y : Fin K → EuclideanSpace ℝ (Fin n)) :
    ⟪stackBlock K n x, stackBlock K n y⟫ = ∑ t : Fin K, ⟪x t, y t⟫ := by
  simp [PiLp.inner_apply, Fintype.sum_prod_type]

theorem norm_sq_stackBlock {K n : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin n)) :
    ‖stackBlock K n x‖ ^ 2 = ∑ t : Fin K, ‖x t‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]

/-- Stacking map for state trajectories `x_0, ..., x_T`. -/
abbrev stackState {T d : ℕ} :
    (Fin (T + 1) → EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (T + 1) × Fin d) :=
  stackBlock (T + 1) d

/-- Stacking map for control input sequences `u_0, ..., u_{T-1}`. -/
abbrev stackInput {T m : ℕ} :
    (Fin T → EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin T × Fin m) :=
  stackBlock T m

/-- Stacking map for output trajectories `y_0, ..., y_{T-1}` and purified outputs `\eta`. -/
abbrev stackOutput {T p : ℕ} :
    (Fin T → EuclideanSpace ℝ (Fin p)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin T × Fin p) :=
  stackBlock T p

/-- Stacking map for exogenous state disturbances `w = (x_0, w_0, ..., w_{T-1})`. -/
@[expose] def stackNoiseW {T d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin T → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (T + 1) × Fin d) :=
  stackState (Fin.cases x₀ w)

@[simp] theorem stackNoiseW_zero {T d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin d) : stackNoiseW x₀ w (0, i) = x₀ i := rfl

@[simp] theorem stackNoiseW_succ {T d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) (i : Fin d) :
    stackNoiseW x₀ w (t.succ, i) = w t i := rfl

theorem inner_stackNoiseW {T d : ℕ} (x₀ x₀' : EuclideanSpace ℝ (Fin d))
    (w w' : Fin T → EuclideanSpace ℝ (Fin d)) :
    ⟪stackNoiseW x₀ w, stackNoiseW x₀' w'⟫ = ⟪x₀, x₀'⟫ + ∑ t : Fin T, ⟪w t, w' t⟫ := by
  rw [stackNoiseW, stackNoiseW, inner_stackBlock, Fin.sum_univ_succ]; simp

/-- Stacking map for measurement noise sequences `v_0, ..., v_{T-1}`. -/
abbrev stackNoiseV {T p : ℕ} :
    (Fin T → EuclideanSpace ℝ (Fin p)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin T × Fin p) :=
  stackBlock T p

private lemma ofLp_sum {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∑ x ∈ s, f x) i = ∑ x ∈ s, f x i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

private lemma olState_eq_sum (plant : LtvPlant T d m p)
    (u : Fin T → EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin (T + 1)) :
    olState plant u x₀ w t =
      (stateTransition plant.A 0 t.1).toEuclideanLin x₀ +
        ∑ s : Fin T, if s.1 < t.1 then
          (stateTransition plant.A (s.1 + 1) t.1).toEuclideanLin
            ((plant.B s).toEuclideanLin (u s) + w s) else 0 := by
  induction t using Fin.induction with
  | zero => simp
  | succ t ih =>
    rw [olState_succ, ih, map_add, map_sum, Fin.val_castSucc, Fin.val_succ]
    have hA0 : (plant.A t).toEuclideanLin ((stateTransition plant.A 0 t.1).toEuclideanLin x₀) =
        (stateTransition plant.A 0 (t.1 + 1)).toEuclideanLin x₀ := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        stateTransition_succ_right plant.A t (Nat.zero_le _)]
    have hAs : ∀ s : Fin T,
        (plant.A t).toEuclideanLin (if s.1 < t.1 then
          (stateTransition plant.A (s.1 + 1) t.1).toEuclideanLin
            ((plant.B s).toEuclideanLin (u s) + w s) else 0) =
        if s.1 < t.1 then (stateTransition plant.A (s.1 + 1) (t.1 + 1)).toEuclideanLin
            ((plant.B s).toEuclideanLin (u s) + w s) else 0 := fun s ↦ by
      split_ifs with hst
      · rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
          stateTransition_succ_right plant.A t hst]
      · exact map_zero _
    have hsub : ∀ s : Fin T,
        (if s.1 < t.1 + 1 then (stateTransition plant.A (s.1 + 1) (t.1 + 1)).toEuclideanLin
            ((plant.B s).toEuclideanLin (u s) + w s) else 0) =
        (if s.1 < t.1 then (stateTransition plant.A (s.1 + 1) (t.1 + 1)).toEuclideanLin
            ((plant.B s).toEuclideanLin (u s) + w s) else 0) +
        if s = t then (stateTransition plant.A (s.1 + 1) (t.1 + 1)).toEuclideanLin
            ((plant.B s).toEuclideanLin (u s) + w s) else 0 := fun s ↦ by
      rcases lt_trichotomy s.1 t.1 with hlt | heq | hgt
      · have hne : s ≠ t := fun h ↦ absurd (congrArg Fin.val h) hlt.ne
        simp [hlt, Nat.lt_succ_of_lt hlt, hne]
      · obtain rfl : s = t := Fin.ext heq; simp
      · have hne : s ≠ t := fun h ↦ absurd (congrArg Fin.val h) (ne_of_gt hgt)
        simp [show ¬ (s.1 < t.1 + 1) by omega, show ¬ (s.1 < t.1) by omega, hne]
    simp_rw [hAs]
    have hsplit : (∑ s : Fin T, if s.1 < t.1 + 1 then
          (stateTransition plant.A (s.1 + 1) (t.1 + 1)).toEuclideanLin
            ((plant.B s).toEuclideanLin (u s) + w s) else 0) =
        (∑ s : Fin T, if s.1 < t.1 then
          (stateTransition plant.A (s.1 + 1) (t.1 + 1)).toEuclideanLin
            ((plant.B s).toEuclideanLin (u s) + w s) else 0) +
        ((plant.B t).toEuclideanLin (u t) + w t) := by
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        stateTransition_self, Matrix.toLpLin_one, LinearMap.id_apply]
    rw [hA0, hsplit]; abel

/-- Stacked state equation `x = H u + G w` for the open-loop trajectory. -/
theorem stackState_olState_eq (plant : LtvPlant T d m p)
    (u : Fin T → EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin T → EuclideanSpace ℝ (Fin d)) :
    stackState (olState plant u x₀ w) =
      (stackedH plant).toEuclideanLin (stackInput u) +
        (stackedG plant).toEuclideanLin (stackNoiseW x₀ w) := by
  ext ⟨t, i⟩
  rw [stackBlock_apply, olState_eq_sum, PiLp.add_apply, ofLp_sum]
  have hL : (∑ s : Fin T, (if s.1 < t.1 then
      (stateTransition plant.A (s.1 + 1) t.1).toEuclideanLin
        ((plant.B s).toEuclideanLin (u s) + w s) else 0) i) =
      (∑ s : Fin T, if s.1 < t.1 then
        ((stateTransition plant.A (s.1 + 1) t.1 * plant.B s).toEuclideanLin (u s)) i else 0) +
      (∑ s : Fin T, if s.1 < t.1 then
        ((stateTransition plant.A (s.1 + 1) t.1).toEuclideanLin (w s)) i else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs
    · rw [map_add, PiLp.add_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    · simp
  rw [hL]
  simp only [PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, stackedH_apply, stackedG_apply]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, zero_le, ite_true, stackNoiseW_zero, Fin.val_succ,
    Nat.succ_le_iff, stackNoiseW_succ, stackBlock_apply]
  have hH : (∑ s : Fin T, ∑ j : Fin m, (if s.1 < t.1 then
      (stateTransition plant.A (s.1 + 1) t.1 * plant.B s) i j else 0) * (u s).ofLp j) =
      ∑ s : Fin T, if s.1 < t.1 then
        ∑ j : Fin m, (stateTransition plant.A (s.1 + 1) t.1 * plant.B s) i j * (u s).ofLp j
      else 0 := Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp
  have hG : (∑ s : Fin T, ∑ j : Fin d, (if s.1 < t.1 then
      stateTransition plant.A (s.1 + 1) t.1 i j else 0) * (w s).ofLp j) =
      ∑ s : Fin T, if s.1 < t.1 then
        ∑ j : Fin d, stateTransition plant.A (s.1 + 1) t.1 i j * (w s).ofLp j else 0 :=
    Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp
  rw [hH, hG]; ring

/-- Stacked output equation `y = C x + v` for the open-loop trajectory. -/
theorem stackOutput_olOutput_eq (plant : LtvPlant T d m p)
    (u : Fin T → EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin p)) :
    stackOutput (olOutput plant u x₀ w v) =
      (stackedC plant).toEuclideanLin (stackState (olState plant u x₀ w)) + stackNoiseV v := by
  ext ⟨t, i⟩
  simp only [stackBlock_apply, olOutput_apply, PiLp.add_apply, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, stackedC_apply]
  have hite : ∀ s : Fin (T + 1),
      (∑ j : Fin d, (if s = t.castSucc then plant.C t i j else 0) *
        (olState plant u x₀ w s).ofLp j) =
      if s = t.castSucc then ∑ j : Fin d, plant.C t i j *
        (olState plant u x₀ w s).ofLp j else 0 := fun s ↦ by split_ifs <;> simp
  simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Stacked purified output equation `\eta = D w + v` with `D = C G`. -/
theorem stackOutput_purified_eq (plant : LtvPlant T d m p)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin T → EuclideanSpace ℝ (Fin d))
    (v : Fin T → EuclideanSpace ℝ (Fin p)) :
    stackOutput (purifiedOutput plant x₀ w v) =
      (stackedD plant).toEuclideanLin (stackNoiseW x₀ w) + stackNoiseV v := by
  have hpure : pureNoiseState plant x₀ w = olState plant 0 x₀ w := by
    funext t
    induction t using Fin.induction with | zero => simp | succ t ih => simp [ih]
  have hout : purifiedOutput plant x₀ w v = olOutput plant 0 x₀ w v := by
    funext t; simp [hpure]
  rw [hout, stackOutput_olOutput_eq, stackState_olState_eq, map_zero, map_zero, zero_add,
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← stackedD_def]

/-- Stacked relationship `y = C H u + \eta` between open-loop and purified outputs. -/
theorem stackOutput_olOutput_eq_purified (plant : LtvPlant T d m p)
    (u : Fin T → EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin p)) :
    stackOutput (olOutput plant u x₀ w v) =
      (stackedC plant * stackedH plant).toEuclideanLin (stackInput u) +
        stackOutput (purifiedOutput plant x₀ w v) := by
  rw [stackOutput_olOutput_eq plant, stackState_olState_eq plant, map_add,
    stackOutput_purified_eq plant, stackedD_def plant,
    Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  simp only [LinearMap.comp_apply]; abel

private lemma dotProduct_blockDiag {K n : ℕ}
    (M : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin K × Fin n) (Fin K × Fin n) ℝ)
    (hD : ∀ t s i j, D (t, i) (s, j) = if t = s then M t i j else 0)
    (x : Fin K × Fin n → ℝ) :
    star x ⬝ᵥ (D *ᵥ x) =
      ∑ t : Fin K, star (fun i ↦ x (t, i)) ⬝ᵥ (M t *ᵥ fun i ↦ x (t, i)) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, star_trivial]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hite : ∀ s : Fin K, (∑ j : Fin n, D (t, i) (s, j) * x (s, j)) =
      if t = s then ∑ j : Fin n, M t i j * x (s, j) else 0 := fun s ↦ by
    simp_rw [hD]; split_ifs <;> simp
  simp_rw [hite, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma inner_blockDiag {K n : ℕ}
    (M : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin K × Fin n) (Fin K × Fin n) ℝ)
    (hD : ∀ t s i j, D (t, i) (s, j) = if t = s then M t i j else 0)
    (x : Fin K → EuclideanSpace ℝ (Fin n)) :
    ⟪stackBlock K n x, D.toEuclideanLin (stackBlock K n x)⟫ =
      ∑ t : Fin K, ⟪x t, (M t).toEuclideanLin (x t)⟫ := by
  have hdp := dotProduct_blockDiag M D hD (WithLp.ofLp (stackBlock K n x))
  simpa [PiLp.inner_apply, Fintype.sum_prod_type, Matrix.toLpLin_apply, dotProduct, mul_comm]
    using hdp

/-- Exact equality between the stagewise finite-horizon LQR quadratic cost and the stacked
quadratic form `u^\top R u + x^\top Q x`. -/
theorem trajCost_eq_stacked (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ)
    (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (x : Fin (T + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin T → EuclideanSpace ℝ (Fin m)) :
    ∑ t : Fin T,
      (⟪x t.castSucc, (Q t.castSucc).toEuclideanLin (x t.castSucc)⟫ +
        ⟪u t, (R t).toEuclideanLin (u t)⟫) +
      ⟪x (Fin.last T), (Q (Fin.last T)).toEuclideanLin (x (Fin.last T))⟫ =
      ⟪stackInput u, (stackedR R).toEuclideanLin (stackInput u)⟫ +
        ⟪stackState x, (stackedQ Q).toEuclideanLin (stackState x)⟫ := by
  rw [inner_blockDiag R (stackedR R) (fun _ _ _ _ ↦ rfl) u,
    inner_blockDiag Q (stackedQ Q) (fun _ _ _ _ ↦ rfl) x,
    Fin.sum_univ_castSucc, Finset.sum_add_distrib]
  ring

/-- The stacked state weight matrix `stackedQ Q` is positive semidefinite whenever every stage
matrix `Q t` is positive semidefinite. -/
theorem posSemidef_stackedQ {Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ}
    (hQ : ∀ t : Fin (T + 1), (Q t).PosSemidef) : (stackedQ Q).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext ⟨t, i⟩ ⟨s, j⟩
    simp only [Matrix.conjTranspose_apply, stackedQ_apply, star_trivial]
    by_cases hts : t = s
    · subst hts; simp only [ite_true]; simpa using (hQ t).isHermitian.apply i j
    · have hst : s ≠ t := fun h ↦ hts h.symm
      simp [hts, hst]
  · rw [dotProduct_blockDiag Q (stackedQ Q) (fun _ _ _ _ ↦ rfl)]
    exact Finset.sum_nonneg fun t _ ↦ (hQ t).dotProduct_mulVec_nonneg (fun i ↦ x (t, i))

/-- The stacked input weight matrix `stackedR R` is positive definite whenever every stage
matrix `R t` is positive definite. -/
theorem posDef_stackedR {R : Fin T → Matrix (Fin m) (Fin m) ℝ}
    (hR : ∀ t : Fin T, (R t).PosDef) : (stackedR R).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext ⟨t, i⟩ ⟨s, j⟩
    simp only [Matrix.conjTranspose_apply, stackedR_apply, star_trivial]
    by_cases hts : t = s
    · subst hts; simp only [ite_true]; simpa using (hR t).isHermitian.apply i j
    · have hst : s ≠ t := fun h ↦ hts h.symm
      simp [hts, hst]
  · rw [dotProduct_blockDiag R (stackedR R) (fun _ _ _ _ ↦ rfl)]
    obtain ⟨⟨t, i⟩, hti⟩ : ∃ q : Fin T × Fin m, x q ≠ 0 := by
      by_contra! h; exact hx (funext h)
    have ht : (fun j ↦ x (t, j)) ≠ 0 := fun h ↦ hti (congrFun h i)
    refine Finset.sum_pos' (fun s _ ↦ ?_) ⟨t, Finset.mem_univ t, (hR t).dotProduct_mulVec_pos ht⟩
    exact (hR s).posSemidef.dotProduct_mulVec_nonneg (fun j ↦ x (s, j))

end StackedSystem

section CausalSubspaceAndInversion

variable {T d m p : ℕ}

/-- Submodule `\mathcal{U}^{\mathrm{lin}}` of causal (lower block-triangular) feedback matrices
`U` of size `T m \times T p`, where `U_{(t,i),(s,j)} = 0` for `t < s`. -/
@[nolint defsWithUnderscore] def causalLinSubmodule (T m p : ℕ) :
    Submodule ℝ (Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ) where
  carrier := {U | ∀ t s : Fin T, t < s → ∀ i j, U (t, i) (s, j) = 0}
  add_mem' hU hV t s hts i j := by rw [Matrix.add_apply, hU t s hts i j, hV t s hts i j, add_zero]
  zero_mem' _ _ _ _ _ := rfl
  smul_mem' c U hU t s hts i j := by rw [Matrix.smul_apply, hU t s hts i j, smul_zero]

@[simp] theorem mem_causalLinSubmodule {T m p : ℕ}
    {U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ} :
    U ∈ causalLinSubmodule T m p ↔ ∀ t s : Fin T, t < s → ∀ i j, U (t, i) (s, j) = 0 := Iff.rfl

/-- Submodule `\mathcal{M}` of strictly upper block-triangular multiplier matrices `\Gamma`
of size `T m \times T p`, where `\Gamma_{(t,i),(s,j)} = 0` for `s \le t`. -/
@[nolint defsWithUnderscore] def strictUpperSubmodule (T m p : ℕ) :
    Submodule ℝ (Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ) where
  carrier := {Γ | ∀ t s : Fin T, s ≤ t → ∀ i j, Γ (t, i) (s, j) = 0}
  add_mem' hΓ hΔ t s hst i j := by rw [Matrix.add_apply, hΓ t s hst i j, hΔ t s hst i j, add_zero]
  zero_mem' _ _ _ _ _ := rfl
  smul_mem' c Γ hΓ t s hst i j := by rw [Matrix.smul_apply, hΓ t s hst i j, smul_zero]

@[simp] theorem mem_strictUpperSubmodule {T m p : ℕ}
    {Γ : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ} :
    Γ ∈ strictUpperSubmodule T m p ↔ ∀ t s : Fin T, s ≤ t → ∀ i j, Γ (t, i) (s, j) = 0 := Iff.rfl

/-- Trace orthogonality `\mathrm{tr}(U \Gamma^\top) = 0` for any causal feedback matrix
`U \in \mathcal{U}^{\mathrm{lin}}` and strictly upper block-triangular matrix
`\Gamma \in \mathcal{M}`. -/
theorem trace_mul_transpose_eq_zero_of_mem_causalLin_of_mem_strictUpper
    {U Γ : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ}
    (hU : U ∈ causalLinSubmodule T m p) (hΓ : Γ ∈ strictUpperSubmodule T m p) :
    (U * Γᵀ).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun i _ ↦
    Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rcases lt_or_ge t s with hts | hst
  · rw [hU t s hts i j, zero_mul]
  · rw [hΓ t s hst i j, mul_zero]

/-- Characterization of `\mathcal{M}` as the trace-orthogonal complement of
`\mathcal{U}^{\mathrm{lin}}`. -/
theorem strictUpperSubmodule_eq_orthogonal (Γ : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ) :
    Γ ∈ strictUpperSubmodule T m p ↔ ∀ U ∈ causalLinSubmodule T m p, (U * Γᵀ).trace = 0 := by
  refine ⟨fun hΓ U hU ↦
    trace_mul_transpose_eq_zero_of_mem_causalLin_of_mem_strictUpper hU hΓ, fun hOrtho ↦ ?_⟩
  rw [mem_strictUpperSubmodule]; intro t s hst i j
  let U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ := Matrix.single (t, i) (s, j) 1
  have hU : U ∈ causalLinSubmodule T m p := by
    intro t' s' hts' i' j'
    apply Matrix.single_apply_of_ne
    rintro ⟨h1, h2⟩
    obtain rfl : t = t' := congrArg Prod.fst h1
    obtain rfl : s = s' := congrArg Prod.fst h2
    exact absurd hts' (not_lt.mpr hst)
  simpa [U, Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and] using hOrtho U hU

private lemma mul_mem_causalLinSubmodule {k : ℕ}
    {A : Matrix (Fin T × Fin m) (Fin T × Fin k) ℝ}
    {B : Matrix (Fin T × Fin k) (Fin T × Fin p) ℝ}
    (hA : A ∈ causalLinSubmodule T m k) (hB : B ∈ causalLinSubmodule T k p) :
    A * B ∈ causalLinSubmodule T m p := by
  intro t s hts i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  rcases lt_or_ge t r with htr | hrt
  · rw [hA t r htr i l, zero_mul]
  · rw [hB r s (lt_of_le_of_lt hrt hts) l j, mul_zero]

/-- Strictly lower block-triangular matrices on `Fin T × Fin n`, vanishing whenever `t \le s`. -/
@[nolint defsWithUnderscore] def IsStrictLowerBlockTriangular (T n : ℕ)
    (N : Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ) : Prop :=
  ∀ t s : Fin T, t ≤ s → ∀ i j, N (t, i) (s, j) = 0

private lemma isStrictLowerBlockTriangular_stackedC_mul_stackedH (plant : LtvPlant T d m p) :
    ∀ t s : Fin T, t ≤ s → ∀ i j, (stackedC plant * stackedH plant) (t, i) (s, j) = 0 := by
  intro t s hts i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, stackedC_apply, stackedH_apply]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
  split_ifs with hk hkt
  · subst hk; exact absurd hkt (not_lt.mpr hts)
  · simp
  · simp
  · simp

private lemma isStrictLowerBlockTriangular_mul_causalLin
    {U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ}
    {M : Matrix (Fin T × Fin p) (Fin T × Fin m) ℝ}
    (hU : U ∈ causalLinSubmodule T m p)
    (hM : ∀ t s : Fin T, t ≤ s → ∀ i j, M (t, i) (s, j) = 0) :
    IsStrictLowerBlockTriangular T m (U * M) := by
  intro t s hts i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  rcases lt_or_ge t r with htr | hrt
  · rw [hU t r htr i k, zero_mul]
  · rw [hM r s (hrt.trans hts) k j, mul_zero]

private lemma one_add_blockTriangular {N : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ}
    (hN : IsStrictLowerBlockTriangular T m N) :
    (1 + N).BlockTriangular (fun q : Fin T × Fin m ↦ OrderDual.toDual q.1) := by
  rintro ⟨t, i⟩ ⟨s, j⟩ hts
  have hlt : t < s := OrderDual.toDual_lt_toDual.mp hts
  rw [Matrix.add_apply, Matrix.one_apply_ne (fun h ↦ absurd (congrArg Prod.fst h) hlt.ne),
    hN t s (le_of_lt hlt) i j, zero_add]

/-- Any unit-lower block-triangular matrix `1 + N` is invertible (`IsUnit`). -/
theorem isUnit_one_add_of_isStrictLowerBlockTriangular
    {N : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ}
    (hN : IsStrictLowerBlockTriangular T m N) : IsUnit (1 + N) := by
  let b : Fin T × Fin m → (Fin T)ᵒᵈ := fun q ↦ OrderDual.toDual q.1
  have hBT : (1 + N).BlockTriangular b := one_add_blockTriangular hN
  have hdet : (1 + N).det = 1 := by
    rw [hBT.det_fintype]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    let t : Fin T := OrderDual.ofDual k
    let e : Fin m ≃ {q : Fin T × Fin m // b q = k} :=
      { toFun := fun i ↦ ⟨(t, i), rfl⟩, invFun := fun q ↦ q.1.2, left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨t', i'⟩, ht'⟩ ↦ by
          have ht'' : t' = t := OrderDual.toDual.injective ht'; subst ht''; rfl }
    have hsub : ((1 + N).toSquareBlock b k).submatrix e e = (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext i j; rw [Matrix.submatrix_apply, Matrix.toSquareBlock_def]
      change (1 : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ) (t, i) (t, j) + N (t, i) (t, j) =
        (1 : Matrix (Fin m) (Fin m) ℝ) i j
      rw [hN t t (le_refl t) i j, add_zero]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (t, i) ≠ (t, j) := fun h ↦ hij (congrArg Prod.snd h)
        simp [Matrix.one_apply_ne hne, hij]
    rw [← Matrix.det_submatrix_equiv_self e, hsub, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det (1 + N)).mpr (by rw [hdet]; exact isUnit_one)

/-- For any strictly lower block-triangular matrix `N`, `(1 + N)⁻¹` is lower block-triangular
(causal). -/
theorem inv_one_add_mem_causalLinSubmodule {N : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ}
    (hN : IsStrictLowerBlockTriangular T m N) : (1 + N)⁻¹ ∈ causalLinSubmodule T m m := by
  have : Invertible (1 + N) := (isUnit_one_add_of_isStrictLowerBlockTriangular hN).invertible
  have hInvBT := Matrix.blockTriangular_inv_of_blockTriangular (one_add_blockTriangular hN)
  intro t s hts i j; exact hInvBT (OrderDual.toDual_lt_toDual.mpr hts)

/-- For any causal linear gain `U`, `1 + U C H` is invertible. -/
theorem isUnit_one_add_mul_stackedC_mul_stackedH (plant : LtvPlant T d m p)
    {U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ} (hU : U ∈ causalLinSubmodule T m p) :
    IsUnit (1 + U * stackedC plant * stackedH plant) := by
  rw [Matrix.mul_assoc]
  exact isUnit_one_add_of_isStrictLowerBlockTriangular
    (isStrictLowerBlockTriangular_mul_causalLin hU
      (isStrictLowerBlockTriangular_stackedC_mul_stackedH plant))

/-- For any causal linear gain `U`, `(1 + U C H)⁻¹` is causal (lower block-triangular). -/
theorem inv_one_add_mul_stackedC_mul_stackedH_mem_causalLinSubmodule
    (plant : LtvPlant T d m p) {U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ}
    (hU : U ∈ causalLinSubmodule T m p) :
    (1 + U * stackedC plant * stackedH plant)⁻¹ ∈ causalLinSubmodule T m m := by
  rw [Matrix.mul_assoc]
  exact inv_one_add_mem_causalLinSubmodule
    (isStrictLowerBlockTriangular_mul_causalLin hU
      (isStrictLowerBlockTriangular_stackedC_mul_stackedH plant))

/-- Measurement-feedback gain `(I + U C H)⁻¹ U` corresponding to a purified-output feedback
gain `U`. -/
@[expose] def toOutputLinGain (plant : LtvPlant T d m p)
    (U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ) : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ :=
  (1 + U * stackedC plant * stackedH plant)⁻¹ * U

theorem toOutputLinGain_def (plant : LtvPlant T d m p)
    (U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ) :
    toOutputLinGain plant U = (1 + U * stackedC plant * stackedH plant)⁻¹ * U := rfl

/-- If `U` is a causal purified-output gain, then `toOutputLinGain plant U = (I + U C H)⁻¹ U`
is a causal measurement-feedback gain. -/
theorem toOutputLinGain_mem_causalLinSubmodule (plant : LtvPlant T d m p)
    {U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ} (hU : U ∈ causalLinSubmodule T m p) :
    toOutputLinGain plant U ∈ causalLinSubmodule T m p :=
  mul_mem_causalLinSubmodule
    (inv_one_add_mul_stackedC_mul_stackedH_mem_causalLinSubmodule plant hU) hU

/-- Feedback inversion equivalence on stacked coordinate vectors: when `y = C H u + \eta`,
`u = U \eta + q` holds if and only if `u = (I + U C H)⁻¹ U y + (I + U C H)⁻¹ q`. -/
theorem feedback_inversion_mulVec (plant : LtvPlant T d m p)
    {U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ} (hU : U ∈ causalLinSubmodule T m p)
    (u q : Fin T × Fin m → ℝ) (y η : Fin T × Fin p → ℝ)
    (hy : y = (stackedC plant * stackedH plant) *ᵥ u + η) :
    u = U *ᵥ η + q ↔
      u = (toOutputLinGain plant U) *ᵥ y + (1 + U * stackedC plant * stackedH plant)⁻¹ *ᵥ q := by
  let M : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ := 1 + U * stackedC plant * stackedH plant
  have hDet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_one_add_mul_stackedC_mul_stackedH plant hU)
  have hL : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hDet
  have hR : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hDet
  have hη : η = y - (stackedC plant * stackedH plant) *ᵥ u := by rw [hy]; abel
  have hMu : M *ᵥ u = u + (U * stackedC plant * stackedH plant) *ᵥ u := by
    simp only [M, Matrix.add_mulVec, Matrix.one_mulVec]
  have hstep : u = U *ᵥ η + q ↔ M *ᵥ u = U *ᵥ y + q := by
    rw [hη, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc U (stackedC plant) (stackedH plant), hMu]
    constructor <;> intro h
    · calc u + (U * stackedC plant * stackedH plant) *ᵥ u
          = (U *ᵥ y - (U * stackedC plant * stackedH plant) *ᵥ u + q) +
              (U * stackedC plant * stackedH plant) *ᵥ u := by nth_rw 1 [h]
        _ = U *ᵥ y + q := by abel
    · calc u = (u + (U * stackedC plant * stackedH plant) *ᵥ u) -
              (U * stackedC plant * stackedH plant) *ᵥ u := by abel
        _ = U *ᵥ y + q - (U * stackedC plant * stackedH plant) *ᵥ u := by rw [h]
        _ = U *ᵥ y - (U * stackedC plant * stackedH plant) *ᵥ u + q := by abel
  rw [hstep, toOutputLinGain_def]
  change M *ᵥ u = U *ᵥ y + q ↔ u = (M⁻¹ * U) *ᵥ y + M⁻¹ *ᵥ q
  have h1 : M *ᵥ ((M⁻¹ * U) *ᵥ y) = U *ᵥ y := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hR, Matrix.one_mul]
  have h2 : M *ᵥ (M⁻¹ *ᵥ q) = q := by rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  constructor <;> intro h
  · rw [← Matrix.one_mulVec u, ← hL, ← Matrix.mulVec_mulVec, h,
      Matrix.mulVec_add, Matrix.mulVec_mulVec]
  · rw [h, Matrix.mulVec_add, h1, h2]

/-- Feedback inversion equivalence on `EuclideanSpace` stacked vectors: when `y = C H u + \eta`,
`u = U \eta + q` holds if and only if `u = (I + U C H)⁻¹ U y + (I + U C H)⁻¹ q`. -/
theorem feedback_inversion_euclidean (plant : LtvPlant T d m p)
    {U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ} (hU : U ∈ causalLinSubmodule T m p)
    (u q : EuclideanSpace ℝ (Fin T × Fin m)) (y η : EuclideanSpace ℝ (Fin T × Fin p))
    (hy : y = (stackedC plant * stackedH plant).toEuclideanLin u + η) :
    u = U.toEuclideanLin η + q ↔
      u = (toOutputLinGain plant U).toEuclideanLin y +
        (1 + U * stackedC plant * stackedH plant)⁻¹.toEuclideanLin q := by
  have hy' : WithLp.ofLp y =
      (stackedC plant * stackedH plant) *ᵥ WithLp.ofLp u + WithLp.ofLp η := by
    simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hy
  have heq := feedback_inversion_mulVec plant hU
    (WithLp.ofLp u) (WithLp.ofLp q) (WithLp.ofLp y) (WithLp.ofLp η) hy'
  constructor <;> intro h
  · ext q'
    exact congrFun (heq.mp (by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp h)) q'
  · ext q'
    exact congrFun (heq.mpr (by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp h)) q'

/-- Trajectory-level feedback inversion equivalence: for any open-loop control `u` and exogenous
disturbance `(x₀, w, v)`, `u = U \eta + q` holds if and only if
`u = (I + U C H)⁻¹ U y + (I + U C H)⁻¹ q`. -/
theorem feedback_inversion_trajectory (plant : LtvPlant T d m p)
    {U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ} (hU : U ∈ causalLinSubmodule T m p)
    (u : Fin T → EuclideanSpace ℝ (Fin m)) (q : EuclideanSpace ℝ (Fin T × Fin m))
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin T → EuclideanSpace ℝ (Fin d))
    (v : Fin T → EuclideanSpace ℝ (Fin p)) :
    stackInput u = U.toEuclideanLin (stackOutput (purifiedOutput plant x₀ w v)) + q ↔
      stackInput u =
        (toOutputLinGain plant U).toEuclideanLin (stackOutput (olOutput plant u x₀ w v)) +
        (1 + U * stackedC plant * stackedH plant)⁻¹.toEuclideanLin q :=
  feedback_inversion_euclidean plant hU (stackInput u) q
    (stackOutput (olOutput plant u x₀ w v)) (stackOutput (purifiedOutput plant x₀ w v))
    (stackOutput_olOutput_eq_purified plant u x₀ w v)

/-- Causal affine policy `u_t = r_t + \sum_{s \le t} K_{t,s} y_s` induced by a block matrix `K`
and offset vector `r`. -/
def linearCausalPolicy (K : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ)
    (r : EuclideanSpace ℝ (Fin T × Fin m)) : CausalPolicyFn T p m :=
  fun t yHist ↦ WithLp.toLp 2 fun i : Fin m ↦
    r (t, i) + ∑ s : Fin (t.1 + 1), ∑ j : Fin p,
      K (t, i) (⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt⟩, j) * yHist s j

/-- Every affine feedback policy `linearCausalPolicy K r` is Borel measurable at every stage. -/
theorem isCausalPolicy_linearCausalPolicy (K : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ)
    (r : EuclideanSpace ℝ (Fin T × Fin m)) : IsCausalPolicy (linearCausalPolicy K r) := by
  intro t; refine WithLp.measurable_toLp 2 (Fin m → ℝ) |>.comp ?_
  refine measurable_pi_iff.mpr fun i ↦ Measurable.const_add ?_ (r (t, i))
  refine Finset.measurable_sum Finset.univ fun s _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact ((EuclideanSpace.proj j).continuous.measurable.comp (measurable_pi_apply s)).const_mul _

/-- When `K \in \mathcal{U}^{\mathrm{lin}}` is causal (lower block-triangular), the stacked
closed-loop input under `linearCausalPolicy K r` satisfies `u = K y + r`. -/
theorem clInput_linearCausalPolicy_eq (plant : LtvPlant T d m p)
    {K : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ} (hK : K ∈ causalLinSubmodule T m p)
    (r : EuclideanSpace ℝ (Fin T × Fin m)) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin p)) :
    stackInput (clInput plant (linearCausalPolicy K r) x₀ w v) =
      K.toEuclideanLin (stackOutput (clOutput plant (linearCausalPolicy K r) x₀ w v)) + r := by
  ext ⟨t, i⟩
  generalize hy : clOutput plant (linearCausalPolicy K r) x₀ w v = y
  simp only [stackBlock_apply, clInput_apply, linearCausalPolicy, hy, PiLp.add_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [add_comm (r (t, i))]; congr 1
  have hsplit : (∑ s : Fin T, ∑ j : Fin p, K (t, i) (s, j) * y s j) =
      ∑ s : Fin T, if s.1 < t.1 + 1 then ∑ j : Fin p, K (t, i) (s, j) * y s j else 0 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with hst
    · rfl
    · have hts : t < s := Fin.lt_def.mpr (by omega)
      refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [hK t s hts i j, zero_mul]
  rw [hsplit, ← Finset.sum_filter]
  refine Finset.sum_bij
    (fun (s : Fin (t.1 + 1)) _ ↦ (⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt⟩ : Fin T))
    (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩)
    (fun s₁ _ s₂ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun s hs ↦ ⟨⟨s.1, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

end CausalSubspaceAndInversion
end
attribute [nolint defsWithUnderscore] LtvPlant.A LtvPlant.B LtvPlant.C olState olOutput
  noiseFreeState noiseFreeOutput pureNoiseState purifiedOutput IsCausalPolicy clStateNat
  clState clOutput clInput extendPrefix toPurifiedPolicy noiseFreeStateOfPurifiedNat
  purifiedOfOutput inputOfPurified ofPurifiedPolicy stateTransition stackedG stackedH stackedC
  stackedD stackedQ stackedR stackState stackInput stackOutput stackNoiseW stackNoiseV
  toOutputLinGain linearCausalPolicy
end Papers.arxiv_2509_00956
