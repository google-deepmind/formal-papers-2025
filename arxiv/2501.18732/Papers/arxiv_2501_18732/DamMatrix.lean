module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Dongwei Zhao, Stefanos Delikaraoglou, Vladimir Dvorkin, Alberto J. Lamadrid L., and Audun
   Botterud, "Optimizing Bidding Curves for Renewable Energy in Two-Settlement Electricity
   Markets", arXiv:2501.18732 (v2), https://arxiv.org/abs/2501.18732, DOI:
   10.1109/PMAPS70385.2026.11762301. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import Papers.arxiv_2501_18732.MarketClearing

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unrestricted-Variable LP Representation of Day-Ahead Market Clearing (`arXiv:2501.18732v2`)

Formalizes the finite-dimensional unrestricted-variable linear programming (LP) matrix
representation of the lower-level day-ahead market (DAM) clearing problem (`\label{prob:DA}`,
`\eqref{eq:dabalance}`--`\eqref{eq:darp_b}`) from Zhao, Delikaraoglou, Dvorkin, Lamadrid L., and
Botterud (`arXiv:2501.18732v2`, Sections 2.2 and 5.1):

1. **Discrete-time boundary and shift operators**: `prevInit`, `nextSeries`, and discrete
   summation-by-parts (`sum_mul_prevSeries_zero`), together with nodal incidence summation
   identities (`sum_mul_filter_eq`, `sum_lineWeight_mul_angle`).
2. **Primal decision and constraint index types**: `DamVarId` and `DamConId` equipped with
   canonical `Fintype` instances and explicit sum decompositions (`sum_damVarId`, `sum_damConId`).
3. **Unrestricted-variable LP representation**: linear operator `damLinOp`, matrix `damMatrix`,
   right-hand side `damRhs`, and cost vector `damCost`, proving exact primal feasibility and
   optimality equivalences (`isDayAheadFeasible_iff_unrestrictedIneqPrimalFeasible` and
   `isDayAheadOptimal_iff_unrestrictedIneqPrimalOptimal`).

## Main declarations

- `Papers.arxiv_2501_18732.prevInit`, `Papers.arxiv_2501_18732.nextSeries`,
  `Papers.arxiv_2501_18732.sum_mul_prevSeries_zero`.
- `Papers.arxiv_2501_18732.DamVarId`, `Papers.arxiv_2501_18732.DamConId`,
  `Papers.arxiv_2501_18732.damToVec`, `Papers.arxiv_2501_18732.damOfVec`.
- `Papers.arxiv_2501_18732.damBalHom`, `Papers.arxiv_2501_18732.damConFun`,
  `Papers.arxiv_2501_18732.damLinOp`, `Papers.arxiv_2501_18732.damMatrix`,
  `Papers.arxiv_2501_18732.damRhs`, `Papers.arxiv_2501_18732.damCost`.
- `Papers.arxiv_2501_18732.damCost_dotProduct_damToVec`,
  `Papers.arxiv_2501_18732.isDayAheadFeasible_iff_unrestrictedIneqPrimalFeasible`,
  `Papers.arxiv_2501_18732.isDayAheadOptimal_iff_unrestrictedIneqPrimalOptimal`.

## Source correspondence

- `Main_text.tex` (`arXiv:2501.18732v2`):
  - Section 2.2 (`\label{prob:DA}`, `\eqref{eq:dabalance}`--`\eqref{eq:darp_b}`) and Section 5.1
    (`\label{section:givenprice}`, `\subsection{Solution Method}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_18732

open Matrix Optimization

variable {Bus Gen Vre Line Scenario : Type*} {T S : ℕ}

/-! ### 1. Discrete-Time Boundary/Shift Helpers and Summation Identities -/

section TimeShiftHelpers

/-- Initial-period indicator contribution `x₀` at `t = 0` and `0` for `t > 0`. -/
def prevInit {T : ℕ} (x₀ : ℝ) (t : Fin T) : ℝ :=
  if t.val = 0 then x₀ else 0

/-- Definitional equality for `prevInit`. -/
lemma prevInit_def {T : ℕ} (x₀ : ℝ) (t : Fin T) :
    prevInit x₀ t = if t.val = 0 then x₀ else 0 := rfl

@[simp, grind =]
lemma prevInit_zero {T : ℕ} [NeZero T] (x₀ : ℝ) :
    prevInit x₀ (0 : Fin T) = x₀ := by
  simp [prevInit_def]

@[simp, grind =]
lemma prevInit_finTwo_one (x₀ : ℝ) :
    prevInit x₀ (1 : Fin 2) = 0 := by
  simp [prevInit_def]

/-- Decomposition `x_{t-1} = prevInit x₀ t + prevSeries 0 x t` separating the `t = 0` initial
condition from the homogeneous time-lag operator `prevSeries 0`. -/
lemma prevSeries_eq_prevInit_add_prevSeries_zero {T : ℕ} (x₀ : ℝ) (x : Fin T → ℝ) (t : Fin T) :
    prevSeries x₀ x t = prevInit x₀ t + prevSeries 0 x t := by
  by_cases h : t.val = 0 <;> simp [prevSeries_def, prevInit_def, h]

/-- Additivity of `prevSeries 0`. -/
lemma prevSeries_zero_add {T : ℕ} (x y : Fin T → ℝ) (t : Fin T) :
    prevSeries 0 (fun tau ↦ x tau + y tau) t = prevSeries 0 x t + prevSeries 0 y t := by
  by_cases h : t.val = 0 <;> simp [prevSeries_def, h]

/-- Homogeneity of `prevSeries 0`. -/
lemma prevSeries_zero_smul {T : ℕ} (c : ℝ) (x : Fin T → ℝ) (t : Fin T) :
    prevSeries 0 (fun tau ↦ c * x tau) t = c * prevSeries 0 x t := by
  by_cases h : t.val = 0 <;> simp [prevSeries_def, h]

/-- Forward-shift adjoint operator `f_{t+1}` for `t + 1 < T` and `0` at the terminal period
`t = T - 1`. -/
def nextSeries {T : ℕ} (f : Fin T → ℝ) (t : Fin T) : ℝ :=
  if h : t.val + 1 < T then f ⟨t.val + 1, h⟩ else 0

/-- Definitional equality for `nextSeries`. -/
lemma nextSeries_def {T : ℕ} (f : Fin T → ℝ) (t : Fin T) :
    nextSeries f t = if h : t.val + 1 < T then f ⟨t.val + 1, h⟩ else 0 := rfl

@[simp, grind =]
lemma nextSeries_finTwo_zero (f : Fin 2 → ℝ) :
    nextSeries f 0 = f 1 := by
  simp [nextSeries_def]

@[simp, grind =]
lemma nextSeries_finTwo_one (f : Fin 2 → ℝ) :
    nextSeries f 1 = 0 := by
  simp [nextSeries_def]

/-- Discrete summation-by-parts (adjoint identity):
`\sum_{t} f_t \cdot \mathrm{prevSeries}(0, g, t) = \sum_{t} \mathrm{nextSeries}(f, t) \cdot g_t`. -/
theorem sum_mul_prevSeries_zero {T : ℕ} (f g : Fin T → ℝ) :
    ∑ t : Fin T, f t * prevSeries 0 g t = ∑ t : Fin T, nextSeries f t * g t := by
  cases T with
  | zero => simp
  | succ T' =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : f 0 * prevSeries 0 g 0 = 0 := by simp [prevSeries_def]
    have hLast : nextSeries f (Fin.last T') * g (Fin.last T') = 0 := by
      simp [nextSeries_def]
    rw [h0, zero_add, hLast, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.val + 1 < T' + 1 := Nat.succ_lt_succ k.isLt
    simp only [prevSeries_def, nextSeries_def, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceDIte, Nat.add_sub_cancel, Fin.val_castSucc, hk]
    rfl

/-- Fiberwise summation identity for node-indexed weights over finite fibers. -/
theorem sum_mul_filter_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (a : β → ℝ) (g : α → ℝ) :
    (∑ n : β, a n * ∑ x ∈ Finset.univ.filter (fun x : α ↦ f x = n), g x) =
      ∑ x : α, a (f x) * g x := by
  have hEach : ∀ n : β,
      (a n * ∑ x ∈ Finset.univ.filter (fun x : α ↦ f x = n), g x) =
        ∑ x ∈ Finset.univ.filter (fun x : α ↦ f x = n), a (f x) * g x := by
    intro n
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Finset.mem_filter.mp hx).2]
  simp_rw [hEach]
  rw [Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ ↦ Finset.mem_univ _)]

/-- Graph incidence transpose identity relating edge-difference pairings to nodal net injections. -/
theorem sum_lineWeight_mul_angle {Bus Line : Type*} [Fintype Bus] [DecidableEq Bus]
    [Fintype Line] (sendBus recvBus : Line → Bus) (w : Line → ℝ) (θ : Bus → ℝ) :
    (∑ e : Line, w e * (θ (sendBus e) - θ (recvBus e))) =
      ∑ n : Bus,
        ((∑ e ∈ Finset.univ.filter (fun e : Line ↦ sendBus e = n), w e) -
          (∑ e ∈ Finset.univ.filter (fun e : Line ↦ recvBus e = n), w e)) * θ n := by
  have hDiff :
      (∑ e : Line, w e * (θ (sendBus e) - θ (recvBus e))) =
        (∑ e : Line, θ (sendBus e) * w e) - ∑ e : Line, θ (recvBus e) * w e := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_comm]
  have hSend :
      (∑ e : Line, θ (sendBus e) * w e) =
        ∑ n : Bus, (∑ e ∈ Finset.univ.filter (fun e : Line ↦ sendBus e = n), w e) * θ n := by
    rw [← sum_mul_filter_eq sendBus θ w]
    refine Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
  have hRecv :
      (∑ e : Line, θ (recvBus e) * w e) =
        ∑ n : Bus, (∑ e ∈ Finset.univ.filter (fun e : Line ↦ recvBus e = n), w e) * θ n := by
    rw [← sum_mul_filter_eq recvBus θ w]
    refine Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
  rw [hDiff, hSend, hRecv, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

end TimeShiftHelpers

/-! ### 2. Unrestricted-Variable Matrix Representation of Day-Ahead Market Clearing -/

section DamMatrixRep

/-- Finite index type for day-ahead primal decision variables `\Phi^{DA}`. -/
inductive DamVarId (Bus Gen Vre : Type*) (T S : ℕ)
  /-- Day-ahead conventional power `p_{i,t}^C`. -/
  | genPower (i : Gen) (t : Fin T)
  /-- Day-ahead VRE segment power `p_{k,t,s}^W`. -/
  | vrePower (k : Vre) (t : Fin T) (s : Fin S)
  /-- Day-ahead commitment `u_{i,t}^{DA}`. -/
  | commit (i : Gen) (t : Fin T)
  /-- Day-ahead start-up cost `c_{i,t}^{DA}`. -/
  | startCost (i : Gen) (t : Fin T)
  /-- Day-ahead bus voltage angle `\delta_{n,t}^{DA}`. -/
  | angle (n : Bus) (t : Fin T)
  deriving DecidableEq

/-- Sum-type normal form for `DamVarId` used to equip `DamVarId` with `Fintype`. -/
abbrev DamVarSum (Bus Gen Vre : Type*) (T S : ℕ) : Type _ :=
  (Gen × Fin T) ⊕ (Vre × Fin T × Fin S) ⊕ (Gen × Fin T) ⊕ (Gen × Fin T) ⊕ (Bus × Fin T)

/-- Equivalence between `DamVarId` and its finite sum-type normal form `DamVarSum`. -/
def damVarEquiv (Bus Gen Vre : Type*) (T S : ℕ) :
    DamVarId Bus Gen Vre T S ≃ DamVarSum Bus Gen Vre T S where
  toFun
    | .genPower i t => .inl (i, t)
    | .vrePower k t s => .inr (.inl (k, t, s))
    | .commit i t => .inr (.inr (.inl (i, t)))
    | .startCost i t => .inr (.inr (.inr (.inl (i, t))))
    | .angle n t => .inr (.inr (.inr (.inr (n, t))))
  invFun
    | .inl (i, t) => .genPower i t
    | .inr (.inl (k, t, s)) => .vrePower k t s
    | .inr (.inr (.inl (i, t))) => .commit i t
    | .inr (.inr (.inr (.inl (i, t)))) => .startCost i t
    | .inr (.inr (.inr (.inr (n, t)))) => .angle n t
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨i, t⟩ | ⟨k, t, s⟩ | ⟨i, t⟩ | ⟨i, t⟩ | ⟨n, t⟩ <;> rfl

noncomputable instance instFintypeDamVarId
    [Fintype Bus] [Fintype Gen] [Fintype Vre] :
    Fintype (DamVarId Bus Gen Vre T S) :=
  Fintype.ofEquiv (DamVarSum Bus Gen Vre T S) (damVarEquiv Bus Gen Vre T S).symm

/-- Decomposition of sums over `DamVarId` into the five variable blocks. -/
theorem sum_damVarId [Fintype Bus] [Fintype Gen] [Fintype Vre]
    (f : DamVarId Bus Gen Vre T S → ℝ) :
    (∑ x : DamVarId Bus Gen Vre T S, f x) =
      (∑ i : Gen, ∑ t : Fin T, f (.genPower i t)) +
      (∑ k : Vre, ∑ t : Fin T, ∑ s : Fin S, f (.vrePower k t s)) +
      (∑ i : Gen, ∑ t : Fin T, f (.commit i t)) +
      (∑ i : Gen, ∑ t : Fin T, f (.startCost i t)) +
      (∑ n : Bus, ∑ t : Fin T, f (.angle n t)) := by
  rw [Fintype.sum_equiv (damVarEquiv Bus Gen Vre T S) f
    (fun y ↦ f ((damVarEquiv Bus Gen Vre T S).symm y)) (fun x ↦ by simp)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp only [damVarEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
  ring

/-- Finite index type for the 14 inequality constraint blocks of `\mathcal{X}^{DA}(W)`. -/
inductive DamConId (Bus Gen Vre Line : Type*) (T S : ℕ)
  /-- Nodal power balance upper inequality (`≥ L_{n,t}`). -/
  | balPos (n : Bus) (t : Fin T)
  /-- Nodal power balance lower inequality (`≤ L_{n,t}`). -/
  | balNeg (n : Bus) (t : Fin T)
  /-- Transmission line lower flow bound (`≥ -\overline{F}_e`). -/
  | lineLo (e : Line) (t : Fin T)
  /-- Transmission line upper flow bound (`≤ \overline{F}_e`). -/
  | lineHi (e : Line) (t : Fin T)
  /-- VRE segment dispatch lower bound (`≥ 0`). -/
  | vreLo (k : Vre) (t : Fin T) (s : Fin S)
  /-- VRE segment dispatch upper bound (`≤ W_{k,t,s}`). -/
  | vreHi (k : Vre) (t : Fin T) (s : Fin S)
  /-- Conventional unit minimum generation bound (`≥ u_{i,t} \underline{P}_i`). -/
  | genLo (i : Gen) (t : Fin T)
  /-- Conventional unit maximum generation bound (`≤ u_{i,t} \overline{P}_i`). -/
  | genHi (i : Gen) (t : Fin T)
  /-- Commitment lower bound (`≥ 0`). -/
  | comLo (i : Gen) (t : Fin T)
  /-- Commitment upper bound (`≤ 1`). -/
  | comHi (i : Gen) (t : Fin T)
  /-- Start-up cost epigraph inequality. -/
  | start1 (i : Gen) (t : Fin T)
  /-- Start-up cost nonnegativity inequality (`≥ 0`). -/
  | start2 (i : Gen) (t : Fin T)
  /-- Downward ramping limit inequality. -/
  | rampDn (i : Gen) (t : Fin T)
  /-- Upward ramping limit inequality. -/
  | rampUp (i : Gen) (t : Fin T)
  deriving DecidableEq

/-- Sum-type normal form for `DamConId` used to equip `DamConId` with `Fintype`. -/
abbrev DamConSum (Bus Gen Vre Line : Type*) (T S : ℕ) : Type _ :=
  ((Bus × Fin T) ⊕ (Bus × Fin T) ⊕ (Line × Fin T) ⊕ (Line × Fin T)) ⊕
    ((Vre × Fin T × Fin S) ⊕ (Vre × Fin T × Fin S) ⊕ (Gen × Fin T) ⊕ (Gen × Fin T)) ⊕
    ((Gen × Fin T) ⊕ (Gen × Fin T) ⊕ (Gen × Fin T)) ⊕
    ((Gen × Fin T) ⊕ (Gen × Fin T) ⊕ (Gen × Fin T))

/-- Equivalence between `DamConId` and its finite sum-type normal form `DamConSum`. -/
def damConEquiv (Bus Gen Vre Line : Type*) (T S : ℕ) :
    DamConId Bus Gen Vre Line T S ≃ DamConSum Bus Gen Vre Line T S where
  toFun
    | .balPos n t => .inl (.inl (n, t))
    | .balNeg n t => .inl (.inr (.inl (n, t)))
    | .lineLo e t => .inl (.inr (.inr (.inl (e, t))))
    | .lineHi e t => .inl (.inr (.inr (.inr (e, t))))
    | .vreLo k t s => .inr (.inl (.inl (k, t, s)))
    | .vreHi k t s => .inr (.inl (.inr (.inl (k, t, s))))
    | .genLo i t => .inr (.inl (.inr (.inr (.inl (i, t)))))
    | .genHi i t => .inr (.inl (.inr (.inr (.inr (i, t)))))
    | .comLo i t => .inr (.inr (.inl (.inl (i, t))))
    | .comHi i t => .inr (.inr (.inl (.inr (.inl (i, t)))))
    | .start1 i t => .inr (.inr (.inl (.inr (.inr (i, t)))))
    | .start2 i t => .inr (.inr (.inr (.inl (i, t))))
    | .rampDn i t => .inr (.inr (.inr (.inr (.inl (i, t)))))
    | .rampUp i t => .inr (.inr (.inr (.inr (.inr (i, t)))))
  invFun
    | .inl (.inl (n, t)) => .balPos n t
    | .inl (.inr (.inl (n, t))) => .balNeg n t
    | .inl (.inr (.inr (.inl (e, t)))) => .lineLo e t
    | .inl (.inr (.inr (.inr (e, t)))) => .lineHi e t
    | .inr (.inl (.inl (k, t, s))) => .vreLo k t s
    | .inr (.inl (.inr (.inl (k, t, s)))) => .vreHi k t s
    | .inr (.inl (.inr (.inr (.inl (i, t))))) => .genLo i t
    | .inr (.inl (.inr (.inr (.inr (i, t))))) => .genHi i t
    | .inr (.inr (.inl (.inl (i, t)))) => .comLo i t
    | .inr (.inr (.inl (.inr (.inl (i, t))))) => .comHi i t
    | .inr (.inr (.inl (.inr (.inr (i, t))))) => .start1 i t
    | .inr (.inr (.inr (.inl (i, t)))) => .start2 i t
    | .inr (.inr (.inr (.inr (.inl (i, t))))) => .rampDn i t
    | .inr (.inr (.inr (.inr (.inr (i, t))))) => .rampUp i t
  left_inv c := by cases c <;> rfl
  right_inv x := by
    rcases x with (⟨n, t⟩ | ⟨n, t⟩ | ⟨e, t⟩ | ⟨e, t⟩) |
      (⟨k, t, s⟩ | ⟨k, t, s⟩ | ⟨i, t⟩ | ⟨i, t⟩) |
      (⟨i, t⟩ | ⟨i, t⟩ | ⟨i, t⟩) | (⟨i, t⟩ | ⟨i, t⟩ | ⟨i, t⟩) <;> rfl

noncomputable instance instFintypeDamConId
    [Fintype Bus] [Fintype Gen] [Fintype Vre] [Fintype Line] :
    Fintype (DamConId Bus Gen Vre Line T S) :=
  Fintype.ofEquiv (DamConSum Bus Gen Vre Line T S) (damConEquiv Bus Gen Vre Line T S).symm

/-- Decomposition of sums over `DamConId` into the 14 constraint blocks. -/
theorem sum_damConId [Fintype Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]
    (g : DamConId Bus Gen Vre Line T S → ℝ) :
    (∑ c : DamConId Bus Gen Vre Line T S, g c) =
      (∑ n : Bus, ∑ t : Fin T, g (.balPos n t)) +
      (∑ n : Bus, ∑ t : Fin T, g (.balNeg n t)) +
      (∑ e : Line, ∑ t : Fin T, g (.lineLo e t)) +
      (∑ e : Line, ∑ t : Fin T, g (.lineHi e t)) +
      (∑ k : Vre, ∑ t : Fin T, ∑ s : Fin S, g (.vreLo k t s)) +
      (∑ k : Vre, ∑ t : Fin T, ∑ s : Fin S, g (.vreHi k t s)) +
      (∑ i : Gen, ∑ t : Fin T, g (.genLo i t)) +
      (∑ i : Gen, ∑ t : Fin T, g (.genHi i t)) +
      (∑ i : Gen, ∑ t : Fin T, g (.comLo i t)) +
      (∑ i : Gen, ∑ t : Fin T, g (.comHi i t)) +
      (∑ i : Gen, ∑ t : Fin T, g (.start1 i t)) +
      (∑ i : Gen, ∑ t : Fin T, g (.start2 i t)) +
      (∑ i : Gen, ∑ t : Fin T, g (.rampDn i t)) +
      (∑ i : Gen, ∑ t : Fin T, g (.rampUp i t)) := by
  rw [Fintype.sum_equiv (damConEquiv Bus Gen Vre Line T S) g
    (fun y ↦ g ((damConEquiv Bus Gen Vre Line T S).symm y)) (fun c ↦ by simp)]
  simp only [Fintype.sum_sum_type, damConEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
  ring

/-- Pack a `DayAheadDispatch` structure into a coordinate vector `DamVarId → ℝ`. -/
def damToVec (da : DayAheadDispatch Bus Gen Vre T S) : DamVarId Bus Gen Vre T S → ℝ
  | .genPower i t => da.genPower i t
  | .vrePower k t s => da.vrePower k t s
  | .commit i t => da.commit i t
  | .startCost i t => da.startCost i t
  | .angle n t => da.angle n t

/-- Unpack a coordinate vector `DamVarId → ℝ` into a `DayAheadDispatch` structure. -/
def damOfVec (v : DamVarId Bus Gen Vre T S → ℝ) : DayAheadDispatch Bus Gen Vre T S where
  genPower := fun i t ↦ v (.genPower i t)
  vrePower := fun k t s ↦ v (.vrePower k t s)
  commit := fun i t ↦ v (.commit i t)
  startCost := fun i t ↦ v (.startCost i t)
  angle := fun n t ↦ v (.angle n t)

@[simp]
lemma damToVec_damOfVec (v : DamVarId Bus Gen Vre T S → ℝ) :
    damToVec (damOfVec v) = v := by
  ext x
  cases x <;> rfl

@[simp]
lemma damOfVec_damToVec (da : DayAheadDispatch Bus Gen Vre T S) :
    damOfVec (damToVec da) = da := by
  ext <;> rfl

section Operators

variable [DecidableEq Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]

/-- Homogeneous nodal power balance linear form for day-ahead dispatch vectors. -/
noncomputable def damBalHom (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (v : DamVarId Bus Gen Vre T S → ℝ) (n : Bus) (t : Fin T) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i : Gen ↦ (M.gen i).bus = n), v (.genPower i t)) +
    (∑ k ∈ Finset.univ.filter (fun k : Vre ↦ (M.vre k).bus = n),
      ∑ s : Fin S, v (.vrePower k t s)) -
    dcNetFlow M (fun b tau ↦ v (.angle b tau)) n t

/-- Definitional equality for `damBalHom`. -/
lemma damBalHom_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (v : DamVarId Bus Gen Vre T S → ℝ) (n : Bus) (t : Fin T) :
    damBalHom M v n t =
      (∑ i ∈ Finset.univ.filter (fun i : Gen ↦ (M.gen i).bus = n), v (.genPower i t)) +
        (∑ k ∈ Finset.univ.filter (fun k : Vre ↦ (M.vre k).bus = n),
          ∑ s : Fin S, v (.vrePower k t s)) -
        dcNetFlow M (fun b tau ↦ v (.angle b tau)) n t := rfl

private lemma damBalHom_add (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (u v : DamVarId Bus Gen Vre T S → ℝ) (n : Bus) (t : Fin T) :
    damBalHom M (u + v) n t = damBalHom M u n t + damBalHom M v n t := by
  simp only [damBalHom_def, Pi.add_apply, dcNetFlow_apply, Finset.sum_add_distrib]
  have hFlow :
      (∑ e ∈ Finset.univ.filter (fun e : Line ↦ M.sendBus e = n),
        ((u (.angle (M.sendBus e) t) + v (.angle (M.sendBus e) t)) -
          (u (.angle (M.recvBus e) t) + v (.angle (M.recvBus e) t))) / M.reactance e) =
      (∑ e ∈ Finset.univ.filter (fun e : Line ↦ M.sendBus e = n),
        (u (.angle (M.sendBus e) t) - u (.angle (M.recvBus e) t)) / M.reactance e) +
      (∑ e ∈ Finset.univ.filter (fun e : Line ↦ M.sendBus e = n),
        (v (.angle (M.sendBus e) t) - v (.angle (M.recvBus e) t)) / M.reactance e) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  rw [hFlow]
  ring

private lemma damBalHom_smul (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (c : ℝ) (v : DamVarId Bus Gen Vre T S → ℝ) (n : Bus) (t : Fin T) :
    damBalHom M (c • v) n t = c * damBalHom M v n t := by
  simp only [damBalHom_def, Pi.smul_apply, smul_eq_mul, dcNetFlow_apply, ← Finset.mul_sum]
  have hFlow :
      (∑ e ∈ Finset.univ.filter (fun e : Line ↦ M.sendBus e = n),
        (c * v (.angle (M.sendBus e) t) - c * v (.angle (M.recvBus e) t)) / M.reactance e) =
      c * ∑ e ∈ Finset.univ.filter (fun e : Line ↦ M.sendBus e = n),
        (v (.angle (M.sendBus e) t) - v (.angle (M.recvBus e) t)) / M.reactance e := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  rw [hFlow]
  ring

/-- Constraint evaluation map `v ↦ A v` for the day-ahead market clearing LP. -/
noncomputable def damConFun (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (v : DamVarId Bus Gen Vre T S → ℝ) : DamConId Bus Gen Vre Line T S → ℝ
  | .balPos n t => damBalHom M v n t
  | .balNeg n t => - damBalHom M v n t
  | .lineLo e t => (v (.angle (M.sendBus e) t) - v (.angle (M.recvBus e) t)) / M.reactance e
  | .lineHi e t => - ((v (.angle (M.sendBus e) t) - v (.angle (M.recvBus e) t)) / M.reactance e)
  | .vreLo k t s => v (.vrePower k t s)
  | .vreHi k t s => - v (.vrePower k t s)
  | .genLo i t => v (.genPower i t) - v (.commit i t) * (M.gen i).minPower
  | .genHi i t => - v (.genPower i t) + v (.commit i t) * (M.gen i).maxPower
  | .comLo i t => v (.commit i t)
  | .comHi i t => - v (.commit i t)
  | .start1 i t =>
      v (.startCost i t) -
        (M.gen i).startUpCost * (v (.commit i t) - prevSeries 0 (fun tau ↦ v (.commit i tau)) t)
  | .start2 i t => v (.startCost i t)
  | .rampDn i t =>
      v (.genPower i t) - prevSeries 0 (fun tau ↦ v (.genPower i tau)) t +
        prevSeries 0 (fun tau ↦ v (.commit i tau)) t * (M.gen i).rampDown
  | .rampUp i t =>
      - v (.genPower i t) + prevSeries 0 (fun tau ↦ v (.genPower i tau)) t +
        v (.commit i t) * (M.gen i).rampUp

@[simp] lemma damConFun_balPos (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (v : DamVarId Bus Gen Vre T S → ℝ) (n : Bus) (t : Fin T) :
    damConFun M v (.balPos n t) = damBalHom M v n t := rfl

@[simp] lemma damConFun_balNeg (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (v : DamVarId Bus Gen Vre T S → ℝ) (n : Bus) (t : Fin T) :
    damConFun M v (.balNeg n t) = - damBalHom M v n t := rfl

@[simp] lemma damConFun_lineLo (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (v : DamVarId Bus Gen Vre T S → ℝ) (e : Line) (t : Fin T) :
    damConFun M v (.lineLo e t) =
      (v (.angle (M.sendBus e) t) - v (.angle (M.recvBus e) t)) / M.reactance e := rfl

@[simp] lemma damConFun_lineHi (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (v : DamVarId Bus Gen Vre T S → ℝ) (e : Line) (t : Fin T) :
    damConFun M v (.lineHi e t) =
      - ((v (.angle (M.sendBus e) t) - v (.angle (M.recvBus e) t)) / M.reactance e) := rfl

@[simp] lemma damConFun_vreLo (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (v : DamVarId Bus Gen Vre T S → ℝ) (k : Vre) (t : Fin T) (s : Fin S) :
    damConFun M v (.vreLo k t s) = v (.vrePower k t s) := rfl

@[simp] lemma damConFun_vreHi (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (v : DamVarId Bus Gen Vre T S → ℝ) (k : Vre) (t : Fin T) (s : Fin S) :
    damConFun M v (.vreHi k t s) = - v (.vrePower k t s) := rfl

@[simp] lemma damConFun_genLo (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (v : DamVarId Bus Gen Vre T S → ℝ) (i : Gen) (t : Fin T) :
    damConFun M v (.genLo i t) = v (.genPower i t) - v (.commit i t) * (M.gen i).minPower := rfl

@[simp] lemma damConFun_genHi (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (v : DamVarId Bus Gen Vre T S → ℝ) (i : Gen) (t : Fin T) :
    damConFun M v (.genHi i t) =
      - v (.genPower i t) + v (.commit i t) * (M.gen i).maxPower := rfl

@[simp] lemma damConFun_comLo (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (v : DamVarId Bus Gen Vre T S → ℝ) (i : Gen) (t : Fin T) :
    damConFun M v (.comLo i t) = v (.commit i t) := rfl

@[simp] lemma damConFun_comHi (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (v : DamVarId Bus Gen Vre T S → ℝ) (i : Gen) (t : Fin T) :
    damConFun M v (.comHi i t) = - v (.commit i t) := rfl

@[simp] lemma damConFun_start1 (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (v : DamVarId Bus Gen Vre T S → ℝ) (i : Gen) (t : Fin T) :
    damConFun M v (.start1 i t) =
      v (.startCost i t) -
        (M.gen i).startUpCost * (v (.commit i t) - prevSeries 0 (fun tau ↦ v (.commit i tau)) t) :=
  rfl

@[simp] lemma damConFun_start2 (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (v : DamVarId Bus Gen Vre T S → ℝ) (i : Gen) (t : Fin T) :
    damConFun M v (.start2 i t) = v (.startCost i t) := rfl

@[simp] lemma damConFun_rampDn (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (v : DamVarId Bus Gen Vre T S → ℝ) (i : Gen) (t : Fin T) :
    damConFun M v (.rampDn i t) =
      v (.genPower i t) - prevSeries 0 (fun tau ↦ v (.genPower i tau)) t +
        prevSeries 0 (fun tau ↦ v (.commit i tau)) t * (M.gen i).rampDown := rfl

@[simp] lemma damConFun_rampUp (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (v : DamVarId Bus Gen Vre T S → ℝ) (i : Gen) (t : Fin T) :
    damConFun M v (.rampUp i t) =
      - v (.genPower i t) + prevSeries 0 (fun tau ↦ v (.genPower i tau)) t +
        v (.commit i t) * (M.gen i).rampUp := rfl

/-- Linear constraint operator `v ↦ A v` for the day-ahead market clearing LP. -/
noncomputable def damLinOp (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) :
    (DamVarId Bus Gen Vre T S → ℝ) →ₗ[ℝ] (DamConId Bus Gen Vre Line T S → ℝ) where
  toFun := damConFun M
  map_add' u v := by
    ext c
    cases c <;>
      simp only [damConFun, Pi.add_apply, damBalHom_add, prevSeries_zero_add] <;>
      ring
  map_smul' r v := by
    ext c
    cases c <;>
      simp only [damConFun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        damBalHom_smul, prevSeries_zero_smul] <;>
      ring

@[simp]
lemma damLinOp_apply (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (v : DamVarId Bus Gen Vre T S → ℝ) (c : DamConId Bus Gen Vre Line T S) :
    damLinOp M v c = damConFun M v c := rfl

end Operators

/-- Explicit matrix representation `A` of the day-ahead market clearing constraints. -/
noncomputable def damMatrix [Fintype Bus] [DecidableEq Bus]
    [Fintype Gen] [Fintype Vre] [Fintype Line]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) :
    Matrix (DamConId Bus Gen Vre Line T S) (DamVarId Bus Gen Vre T S) ℝ := by
  classical
  exact LinearMap.toMatrix (Pi.basisFun ℝ _) (Pi.basisFun ℝ _) (damLinOp M)

/-- Action of `damMatrix M` on coordinate vectors coincides with `damLinOp M`. -/
lemma damMatrix_mulVec [Fintype Bus] [DecidableEq Bus]
    [Fintype Gen] [Fintype Vre] [Fintype Line]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (v : DamVarId Bus Gen Vre T S → ℝ) :
    damMatrix M *ᵥ v = damLinOp M v := by
  classical
  ext c
  have h := congrFun
    (LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℝ _) (Pi.basisFun ℝ _) (damLinOp M) v) c
  rw [Matrix.mulVec_apply] at h
  simp only [Pi.basisFun_repr] at h
  rw [← Matrix.mulVec_apply] at h
  exact h

/-- Right-hand side vector `b(W)` of the day-ahead market clearing LP. -/
def damRhs (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → Fin S → ℝ) : DamConId Bus Gen Vre Line T S → ℝ
  | .balPos n t => M.daLoad n t
  | .balNeg n t => - M.daLoad n t
  | .lineLo e _ => - M.lineCap e
  | .lineHi e _ => - M.lineCap e
  | .vreLo _ _ _ => 0
  | .vreHi k t s => - qty k t s
  | .genLo _ _ => 0
  | .genHi _ _ => 0
  | .comLo _ _ => 0
  | .comHi _ _ => - 1
  | .start1 i t => - (M.gen i).startUpCost * prevInit (M.gen i).initCommit t
  | .start2 _ _ => 0
  | .rampDn i t =>
      prevInit (M.gen i).initPower t - prevInit (M.gen i).initCommit t * (M.gen i).rampDown
  | .rampUp i t => - prevInit (M.gen i).initPower t

@[simp] lemma damRhs_balPos (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → Fin S → ℝ) (n : Bus) (t : Fin T) :
    damRhs M qty (.balPos n t) = M.daLoad n t := rfl

@[simp] lemma damRhs_balNeg (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → Fin S → ℝ) (n : Bus) (t : Fin T) :
    damRhs M qty (.balNeg n t) = - M.daLoad n t := rfl

@[simp] lemma damRhs_lineLo (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → Fin S → ℝ) (e : Line) (t : Fin T) :
    damRhs M qty (.lineLo e t) = - M.lineCap e := rfl

@[simp] lemma damRhs_lineHi (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → Fin S → ℝ) (e : Line) (t : Fin T) :
    damRhs M qty (.lineHi e t) = - M.lineCap e := rfl

@[simp] lemma damRhs_vreLo (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → Fin S → ℝ) (k : Vre) (t : Fin T) (s : Fin S) :
    damRhs M qty (.vreLo k t s) = 0 := rfl

@[simp] lemma damRhs_vreHi (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → Fin S → ℝ) (k : Vre) (t : Fin T) (s : Fin S) :
    damRhs M qty (.vreHi k t s) = - qty k t s := rfl

@[simp] lemma damRhs_genLo (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → Fin S → ℝ) (i : Gen) (t : Fin T) :
    damRhs M qty (.genLo i t) = 0 := rfl

@[simp] lemma damRhs_genHi (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → Fin S → ℝ) (i : Gen) (t : Fin T) :
    damRhs M qty (.genHi i t) = 0 := rfl

@[simp] lemma damRhs_comLo (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → Fin S → ℝ) (i : Gen) (t : Fin T) :
    damRhs M qty (.comLo i t) = 0 := rfl

@[simp] lemma damRhs_comHi (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → Fin S → ℝ) (i : Gen) (t : Fin T) :
    damRhs M qty (.comHi i t) = - 1 := rfl

@[simp] lemma damRhs_start1 (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → Fin S → ℝ) (i : Gen) (t : Fin T) :
    damRhs M qty (.start1 i t) = - (M.gen i).startUpCost * prevInit (M.gen i).initCommit t := rfl

@[simp] lemma damRhs_start2 (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → Fin S → ℝ) (i : Gen) (t : Fin T) :
    damRhs M qty (.start2 i t) = 0 := rfl

@[simp] lemma damRhs_rampDn (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → Fin S → ℝ) (i : Gen) (t : Fin T) :
    damRhs M qty (.rampDn i t) =
      prevInit (M.gen i).initPower t - prevInit (M.gen i).initCommit t * (M.gen i).rampDown := rfl

@[simp] lemma damRhs_rampUp (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → Fin S → ℝ) (i : Gen) (t : Fin T) :
    damRhs M qty (.rampUp i t) = - prevInit (M.gen i).initPower t := rfl

/-- Objective cost vector `c(C^W)` of the day-ahead market clearing LP. -/
def damCost (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price : Vre → Fin T → Fin S → ℝ) : DamVarId Bus Gen Vre T S → ℝ
  | .genPower i _ => (M.gen i).varCost
  | .vrePower k t s => price k t s
  | .commit i _ => (M.gen i).noLoadCost
  | .startCost _ _ => 1
  | .angle _ _ => 0

/-- Exact identification between `daBidCost M price da` and `damCost M price ⬝ᵥ damToVec da`. -/
theorem damCost_dotProduct_damToVec [Fintype Bus] [Fintype Gen] [Fintype Vre]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S) :
    damCost M price ⬝ᵥ damToVec da = daBidCost M price da := by
  rw [dotProduct, sum_damVarId]
  simp only [damCost, damToVec, zero_mul, Finset.sum_const_zero, add_zero]
  have hGen :
      (∑ i : Gen, ∑ t : Fin T, (M.gen i).varCost * da.genPower i t) +
        (∑ i : Gen, ∑ t : Fin T, (M.gen i).noLoadCost * da.commit i t) +
        ∑ i : Gen, ∑ t : Fin T, 1 * da.startCost i t =
      ∑ t : Fin T, ∑ i : Gen,
        ((M.gen i).varCost * da.genPower i t +
          da.commit i t * (M.gen i).noLoadCost + da.startCost i t) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    nth_rw 2 [Finset.sum_comm]
    nth_rw 3 [Finset.sum_comm]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hVre :
      (∑ k : Vre, ∑ t : Fin T, ∑ s : Fin S, price k t s * da.vrePower k t s) =
      ∑ t : Fin T, ∑ k : Vre, ∑ s : Fin S, price k t s * da.vrePower k t s :=
    Finset.sum_comm
  rw [daBidCost_def]
  linarith [hGen, hVre]

section PrimalEquiv

variable [Fintype Bus] [DecidableEq Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]

/-- Exact equivalence between physical DAM feasibility `IsDayAheadFeasible M qty da` and
unrestricted-variable matrix inequality feasibility
`LinearProgramming.IsUnrestrictedIneqPrimalFeasible (damMatrix M) (damRhs M qty) (damToVec da)`. -/
theorem isDayAheadFeasible_iff_unrestrictedIneqPrimalFeasible
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S) :
    IsDayAheadFeasible M qty da ↔
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (damMatrix M) (damRhs M qty) (damToVec da) := by
  rw [isDayAheadFeasible_iff, LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
  simp_rw [damMatrix_mulVec, damLinOp_apply]
  constructor
  · rintro ⟨hBal, hLine, hVre, hGen, hCom, hSu1, hSu2, hRampDn, hRampUp⟩ c
    cases c with
    | balPos n t => simp only [damConFun, damRhs, damBalHom, damToVec]; linarith [hBal n t]
    | balNeg n t => simp only [damConFun, damRhs, damBalHom, damToVec]; linarith [hBal n t]
    | lineLo e t => simp only [damConFun, damRhs, damToVec]; exact (hLine e t).1
    | lineHi e t => simp only [damConFun, damRhs, damToVec]; exact neg_le_neg (hLine e t).2
    | vreLo k t s => simp only [damConFun, damRhs, damToVec]; exact (hVre k t s).1
    | vreHi k t s => simp only [damConFun, damRhs, damToVec]; exact neg_le_neg (hVre k t s).2
    | genLo i t => simp only [damConFun, damRhs, damToVec]; linarith [(hGen i t).1]
    | genHi i t => simp only [damConFun, damRhs, damToVec]; linarith [(hGen i t).2]
    | comLo i t => simp only [damConFun, damRhs, damToVec]; exact (hCom i t).1
    | comHi i t => simp only [damConFun, damRhs, damToVec]; exact neg_le_neg (hCom i t).2
    | start1 i t =>
        have h := hSu1 i t
        rw [prevSeries_eq_prevInit_add_prevSeries_zero] at h
        simp only [damConFun, damRhs, damToVec]; linarith
    | start2 i t => simp only [damConFun, damRhs, damToVec]; exact hSu2 i t
    | rampDn i t =>
        have h := hRampDn i t
        rw [prevSeries_eq_prevInit_add_prevSeries_zero (M.gen i).initCommit,
          prevSeries_eq_prevInit_add_prevSeries_zero (M.gen i).initPower] at h
        simp only [damConFun, damRhs, damToVec]; linarith
    | rampUp i t =>
        have h := hRampUp i t
        rw [prevSeries_eq_prevInit_add_prevSeries_zero (M.gen i).initPower] at h
        simp only [damConFun, damRhs, damToVec]; linarith
  · intro h
    simp only [damConFun, damRhs, damBalHom, damToVec] at h
    refine ⟨fun n t ↦ ?_, fun e t ↦ ?_, fun k t s ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_, fun i t ↦ h (.start2 i t), fun i t ↦ ?_, fun i t ↦ ?_⟩
    · linarith [h (.balPos n t), h (.balNeg n t)]
    · exact ⟨h (.lineLo e t), by linarith [h (.lineHi e t)]⟩
    · exact ⟨h (.vreLo k t s), by linarith [h (.vreHi k t s)]⟩
    · exact ⟨by linarith [h (.genLo i t)], by linarith [h (.genHi i t)]⟩
    · exact ⟨h (.comLo i t), by linarith [h (.comHi i t)]⟩
    · rw [prevSeries_eq_prevInit_add_prevSeries_zero]; linarith [h (.start1 i t)]
    · rw [prevSeries_eq_prevInit_add_prevSeries_zero (M.gen i).initCommit,
        prevSeries_eq_prevInit_add_prevSeries_zero (M.gen i).initPower]
      linarith [h (.rampDn i t)]
    · rw [prevSeries_eq_prevInit_add_prevSeries_zero (M.gen i).initPower]
      linarith [h (.rampUp i t)]

/-- Exact equivalence between DAM optimality `IsDayAheadOptimal M price qty da` and
unrestricted-variable LP optimality (`IsUnrestrictedIneqPrimalOptimal`). -/
theorem isDayAheadOptimal_iff_unrestrictedIneqPrimalOptimal
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S) :
    IsDayAheadOptimal M price qty da ↔
      LinearProgramming.IsUnrestrictedIneqPrimalOptimal
        (damMatrix M) (damRhs M qty) (damCost M price) (damToVec da) := by
  rw [isDayAheadOptimal_iff, LinearProgramming.isUnrestrictedIneqPrimalOptimal_iff,
    isDayAheadFeasible_iff_unrestrictedIneqPrimalFeasible]
  refine and_congr .rfl ⟨fun h v hv ↦ ?_, fun h da' hda' ↦ ?_⟩
  · have hda' : IsDayAheadFeasible M qty (damOfVec v) := by
      rw [isDayAheadFeasible_iff_unrestrictedIneqPrimalFeasible, damToVec_damOfVec]
      exact hv
    have hCost := h (damOfVec v) hda'
    rwa [← damCost_dotProduct_damToVec M price da,
      ← damCost_dotProduct_damToVec M price (damOfVec v), damToVec_damOfVec] at hCost
  · have hv : LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (damMatrix M) (damRhs M qty) (damToVec da') :=
      (isDayAheadFeasible_iff_unrestrictedIneqPrimalFeasible M qty da').mp hda'
    have hCost := h (damToVec da') hv
    rwa [damCost_dotProduct_damToVec, damCost_dotProduct_damToVec] at hCost

end PrimalEquiv

end DamMatrixRep

end Papers.arxiv_2501_18732
