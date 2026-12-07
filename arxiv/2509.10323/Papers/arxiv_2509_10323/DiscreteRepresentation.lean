module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hélène Hivert and Tino Laidin,
   "Numerical analysis of the large deviation regime of a kinetic equation with a nonlocal
   Hamilton-Jacobi limit", arXiv:2509.10323 (v1), https://arxiv.org/abs/2509.10323.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.PDE.KineticHopfLax
public import Papers.arxiv_2509_10323.Schemes
import Papers.arxiv_2509_10323.DiscreteStability
import Papers.arxiv_2509_10323.KineticPaths

/-!
# Discrete Velocity-Jump Paths, Discrete Action, and Semi-Discrete Representation Formula

This module formalizes time-discrete and time-velocity discrete piecewise linear curves under both
conventions of Section 4.2, the discrete kinetic action and its discrepancy estimate with respect
to the continuous kinetic action, and the one-step and multi-step semi-discrete Hopf–Lax
representation formulas of Section 4.3 (`arXiv:2509.10323v1`, lines 1131–1259) under standard Lean
axioms.

## Main declarations

- **Time-discrete paths**: `IsTimeGridPath`, `jumpTime_sub_ge_dt`, `numJumps_le_of_isTimeGridPath`,
  `DiscVelocityPath`, `DiscVelocityPath.pos`, `DiscVelocityPath.endPos`,
  `DiscVelocityPath.velProfile`, `toDiscVelocityPath`, `DiscVelocityPath.toKineticVelocityPath`.
- **Time-velocity discrete paths**: `DiscVelocityPath.IsVelGridPath`,
  `IsTimeVelGridPath`, `DiscVelocityPath.ofGridSeq`.
- **Discrete action & discrepancy**: `discJumpCost`, `discAction`,
  `discAction_toDiscVelocityPath`, `kineticAction_sub_discAction_eq`, `discAction_le_kineticAction`,
  `abs_kineticAction_sub_discAction_le`, `erratum_discrepancyDt_literal`.
- **Semi-discrete representation formula**: `limitSemiTVPhi_succ_eq_ciInf`, `semiDiscHopfLax`,
  `semiDiscHopfLax_eq_sInf_velGridPath`, `exists_min_semiDiscHopfLax`,
  `limitSemiTVPhi_eq_semiDiscHopfLax`.

## Source correspondence

- `article_APNLHJ.tex`:
  - Section 4.2:
    `IsTimeGridPath`, `DiscVelocityPath`, `DiscVelocityPath.IsVelGridPath`,
    `IsTimeVelGridPath`, `discJumpCost`, `discAction`,
    `discAction_toDiscVelocityPath`, `abs_kineticAction_sub_discAction_le`.
  - Section 4.3:
    `limitSemiTVPhi_succ_eq_ciInf`, `semiDiscHopfLax`, `limitSemiTVPhi_eq_semiDiscHopfLax`.

## Formalization Notes

- In Equation (4.7) (Lemma 4.13), the source writes
  $\sum_{k=0}^{N_*-2} (s^{k+1}-s^k-\Delta t)\mathbf{1}_{w^{k+1}\neq 0} +
  \max\{T - s^{N_*} - \Delta t, 0\}\mathbf{1}_{w^{N_*}\neq 0}$. Since each velocity jump at
  $s^{k+1} = m_{k+1}\Delta t$ occurs across the discrete step from $m_{k+1}-1$ to $m_{k+1}$, it
  consumes one free-transport step of velocity $w^k$ (not $w^{k+1}$), and no jump occurs after
  $s^{N_*}$; the exact identity is proved in `discAction_toDiscVelocityPath`, and the literal
  printed formula is refuted in `erratum_discrepancyDt_literal`.
-/

namespace Papers.arxiv_2509_10323

open NumericalAnalysis PDE

public section
noncomputable section

section TimeDiscretePaths

/-- Time-grid predicate on a continuous piecewise linear path: all jump times lie in `ℕ * dt`. -/
def IsTimeGridPath (dt : ℝ) {T : ℝ} (γ : KineticVelocityPath ℝ T) : Prop :=
  ∀ k : Fin (γ.numJumps + 1), ∃ m : ℕ, γ.jumpTime k = (m : ℝ) * dt

lemma isTimeGridPath_def (dt T : ℝ) :
    IsTimeGridPath dt (T := T) =
      fun γ ↦ ∀ k : Fin (γ.numJumps + 1), ∃ m : ℕ, γ.jumpTime k = (m : ℝ) * dt := by rfl

@[simp, grind =] lemma isTimeGridPath_iff {dt T : ℝ} (γ : KineticVelocityPath ℝ T) :
    IsTimeGridPath dt γ ↔ ∀ k : Fin (γ.numJumps + 1), ∃ m : ℕ, γ.jumpTime k = (m : ℝ) * dt := by
  rfl

private def gridJumpIdx {dt T : ℝ} (γ : KineticVelocityPath ℝ T) (hgrid : IsTimeGridPath dt γ)
    (k : Fin (γ.numJumps + 1)) : ℕ :=
  Classical.choose (hgrid k)

private lemma gridJumpIdx_mul_dt {dt T : ℝ} (γ : KineticVelocityPath ℝ T)
    (hgrid : IsTimeGridPath dt γ) (k : Fin (γ.numJumps + 1)) :
    (gridJumpIdx γ hgrid k : ℝ) * dt = γ.jumpTime k :=
  (Classical.choose_spec (hgrid k)).symm

private lemma gridJumpIdx_zero {dt T : ℝ} (hdt : 0 < dt) (γ : KineticVelocityPath ℝ T)
    (hgrid : IsTimeGridPath dt γ) : gridJumpIdx γ hgrid 0 = 0 := by
  have h := gridJumpIdx_mul_dt γ hgrid 0
  rw [γ.jumpTime_zero, mul_eq_zero] at h
  exact h.elim Nat.cast_eq_zero.mp (fun h0 ↦ absurd h0 hdt.ne')

private lemma strictMono_gridJumpIdx {dt T : ℝ} (hdt : 0 < dt) (γ : KineticVelocityPath ℝ T)
    (hgrid : IsTimeGridPath dt γ) : StrictMono (gridJumpIdx γ hgrid) := fun i j hij ↦ by
  have hlt : (gridJumpIdx γ hgrid i : ℝ) * dt < (gridJumpIdx γ hgrid j : ℝ) * dt := by
    rw [gridJumpIdx_mul_dt, gridJumpIdx_mul_dt]; exact γ.strictMono_jumpTime hij
  exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right hlt hdt.le)

private lemma gridJumpIdx_last_le {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (γ : KineticVelocityPath ℝ ((N_t : ℝ) * dt)) (hgrid : IsTimeGridPath dt γ) :
    gridJumpIdx γ hgrid (Fin.last γ.numJumps) ≤ N_t := by
  have hle : (gridJumpIdx γ hgrid (Fin.last γ.numJumps) : ℝ) * dt ≤ (N_t : ℝ) * dt := by
    rw [gridJumpIdx_mul_dt]; exact γ.jumpTime_last_le
  exact Nat.cast_le.mp (le_of_mul_le_mul_right hle hdt)

private lemma gridJumpIdx_le {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (γ : KineticVelocityPath ℝ ((N_t : ℝ) * dt)) (hgrid : IsTimeGridPath dt γ)
    (j : Fin (γ.numJumps + 1)) : gridJumpIdx γ hgrid j ≤ N_t :=
  ((strictMono_gridJumpIdx hdt γ hgrid).monotone (Fin.le_last j)).trans
    (gridJumpIdx_last_le hdt γ hgrid)

/-- Consecutive jump times of a time-grid path are separated by at least `dt`. -/
theorem jumpTime_sub_ge_dt {dt T : ℝ} (hdt : 0 < dt) {γ : KineticVelocityPath ℝ T}
    (hgrid : IsTimeGridPath dt γ) (k : Fin γ.numJumps) :
    dt ≤ γ.jumpTime k.succ - γ.jumpTime k.castSucc := by
  have hlt : gridJumpIdx γ hgrid k.castSucc < gridJumpIdx γ hgrid k.succ :=
    strictMono_gridJumpIdx hdt γ hgrid Fin.castSucc_lt_succ
  have hle : (gridJumpIdx γ hgrid k.castSucc : ℝ) + 1 ≤ (gridJumpIdx γ hgrid k.succ : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  rw [← gridJumpIdx_mul_dt γ hgrid k.succ, ← gridJumpIdx_mul_dt γ hgrid k.castSucc]; nlinarith

/-- A time-grid path on `[0, N_t * dt]` (`0 < dt`) has at most `N_t` velocity jumps. -/
theorem numJumps_le_of_isTimeGridPath {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    {γ : KineticVelocityPath ℝ ((N_t : ℝ) * dt)} (hgrid : IsTimeGridPath dt γ) :
    γ.numJumps ≤ N_t := by
  have hid : ∀ k : Fin (γ.numJumps + 1), k.val ≤ gridJumpIdx γ hgrid k := fun ⟨k, hk⟩ ↦ by
    induction k with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hlt : gridJumpIdx γ hgrid ⟨m, by omega⟩ < gridJumpIdx γ hgrid ⟨m + 1, hk⟩ :=
        strictMono_gridJumpIdx hdt γ hgrid (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hlt)
  exact (hid (Fin.last γ.numJumps)).trans (gridJumpIdx_last_le hdt γ hgrid)

/-- Step-velocity representation of a time-discrete curve: initial position `startPos : ℝ`
together with step velocities `vel : Fin (N_t + 1) → ℝ` on `⟦0, N_t⟧`. -/
@[ext]
structure DiscVelocityPath (N_t : ℕ) where
  /-- Initial spatial position $y = \gamma(0)$. -/
  startPos : ℝ
  /-- Step velocity sequence $(w^0, \dots, w^{N_t}) \in \mathbb{R}^{\llbracket 0, N_t \rrbracket}$.
  -/
  vel : Fin (N_t + 1) → ℝ

/-- Initial velocity $w^0$ of a discrete velocity path. -/
def DiscVelocityPath.initVel {N_t : ℕ} (γ : DiscVelocityPath N_t) : ℝ := γ.vel 0

lemma DiscVelocityPath.initVel_def (N_t : ℕ) :
    DiscVelocityPath.initVel (N_t := N_t) = fun γ ↦ γ.vel 0 := by rfl

@[simp, grind =] lemma DiscVelocityPath.initVel_apply {N_t : ℕ} (γ : DiscVelocityPath N_t) :
    γ.initVel = γ.vel 0 := by rfl

/-- Terminal velocity $w^{N_t}$ of a discrete velocity path. -/
def DiscVelocityPath.endVel {N_t : ℕ} (γ : DiscVelocityPath N_t) : ℝ := γ.vel (Fin.last N_t)

lemma DiscVelocityPath.endVel_def (N_t : ℕ) :
    DiscVelocityPath.endVel (N_t := N_t) = fun γ ↦ γ.vel (Fin.last N_t) := by rfl

@[simp, grind =] lemma DiscVelocityPath.endVel_apply {N_t : ℕ} (γ : DiscVelocityPath N_t) :
    γ.endVel = γ.vel (Fin.last N_t) := by rfl

/-- Position $\gamma(t^n) = y + \Delta t \sum_{k=0}^{n-1} w^k$ at time node $t^n = n\,\Delta t$. -/
def DiscVelocityPath.pos {N_t : ℕ} (dt : ℝ) (γ : DiscVelocityPath N_t)
    (n : Fin (N_t + 1)) : ℝ :=
  γ.startPos + dt * ∑ k : Fin n.val, γ.vel ⟨k.val, Nat.lt_trans k.isLt n.isLt⟩

lemma DiscVelocityPath.pos_def (N_t : ℕ) :
    DiscVelocityPath.pos (N_t := N_t) = fun dt γ n ↦
      γ.startPos + dt * ∑ k : Fin n.val, γ.vel ⟨k.val, Nat.lt_trans k.isLt n.isLt⟩ := by rfl

@[simp, grind =] lemma DiscVelocityPath.pos_apply {N_t : ℕ} (dt : ℝ) (γ : DiscVelocityPath N_t)
    (n : Fin (N_t + 1)) :
    γ.pos dt n =
      γ.startPos + dt * ∑ k : Fin n.val, γ.vel ⟨k.val, Nat.lt_trans k.isLt n.isLt⟩ := by rfl

lemma DiscVelocityPath.pos_zero {N_t : ℕ} (dt : ℝ) (γ : DiscVelocityPath N_t) :
    γ.pos dt 0 = γ.startPos := by
  rw [DiscVelocityPath.pos_apply, Finset.sum_eq_zero (fun k _ ↦ absurd k.isLt (by simp)),
    mul_zero, add_zero]

lemma DiscVelocityPath.pos_succ {N_t : ℕ} (dt : ℝ) (γ : DiscVelocityPath N_t) (n : Fin N_t) :
    γ.pos dt n.succ = γ.pos dt n.castSucc + dt * γ.vel n.castSucc := by
  rw [DiscVelocityPath.pos_apply, DiscVelocityPath.pos_apply]
  let e : Fin (n.val + 1) ≃ Fin n.succ.val := finCongr rfl
  have hsum : ∑ k : Fin n.succ.val, γ.vel ⟨k.val, Nat.lt_trans k.isLt n.succ.isLt⟩ =
      (∑ k : Fin n.castSucc.val, γ.vel ⟨k.val, Nat.lt_trans k.isLt n.castSucc.isLt⟩) +
        γ.vel n.castSucc := by rw [← e.sum_comp, Fin.sum_univ_castSucc]; rfl
  rw [hsum]; ring

/-- Terminal spatial position $\gamma(t^{N_t}) = y + \Delta t \sum_{k=0}^{N_t - 1} w^k$. -/
def DiscVelocityPath.endPos {N_t : ℕ} (dt : ℝ) (γ : DiscVelocityPath N_t) : ℝ :=
  γ.pos dt (Fin.last N_t)

lemma DiscVelocityPath.endPos_def (N_t : ℕ) :
    DiscVelocityPath.endPos (N_t := N_t) = fun dt γ ↦ γ.pos dt (Fin.last N_t) := by rfl

@[simp, grind =] lemma DiscVelocityPath.endPos_apply {N_t : ℕ} (dt : ℝ)
    (γ : DiscVelocityPath N_t) :
    γ.endPos dt = γ.startPos + dt * ∑ k : Fin N_t, γ.vel k.castSucc := by rfl

lemma DiscVelocityPath.endPos_eq_pos_last {N_t : ℕ} (dt : ℝ) (γ : DiscVelocityPath N_t) :
    γ.endPos dt = γ.pos dt (Fin.last N_t) := by rfl

/-- Step velocity profile $w^0 \mathbf{1}_{(0, \Delta t)} +
\sum_{k=1}^{N_t - 1} w^k \mathbf{1}_{[k\Delta t, (k+1)\Delta t)} +
w^{N_t} \mathbf{1}_{\{N_t \Delta t\}}$ on $(0, T]$. -/
def DiscVelocityPath.velProfile {N_t : ℕ} (dt : ℝ) (γ : DiscVelocityPath N_t) (τ : ℝ) : ℝ :=
  (∑ k : Fin N_t,
    Set.indicator
      (if (k : ℕ) = 0 then Set.Ioo 0 dt
        else Set.Ico ((k : ℝ) * dt) ((((k : ℕ) + 1 : ℕ) : ℝ) * dt))
      (fun _ ↦ γ.vel k.castSucc) τ) +
    Set.indicator {(N_t : ℝ) * dt} (fun _ ↦ γ.endVel) τ

lemma DiscVelocityPath.velProfile_def (N_t : ℕ) :
    DiscVelocityPath.velProfile (N_t := N_t) = fun dt γ τ ↦
      (∑ k : Fin N_t,
        Set.indicator
          (if (k : ℕ) = 0 then Set.Ioo 0 dt
            else Set.Ico ((k : ℝ) * dt) ((((k : ℕ) + 1 : ℕ) : ℝ) * dt))
          (fun _ ↦ γ.vel k.castSucc) τ) +
        Set.indicator {(N_t : ℝ) * dt} (fun _ ↦ γ.endVel) τ := by rfl

@[simp, grind =] lemma DiscVelocityPath.velProfile_apply {N_t : ℕ} (dt : ℝ)
    (γ : DiscVelocityPath N_t) (τ : ℝ) :
    γ.velProfile dt τ =
      (∑ k : Fin N_t,
        Set.indicator
          (if (k : ℕ) = 0 then Set.Ioo 0 dt
            else Set.Ico ((k : ℝ) * dt) ((((k : ℕ) + 1 : ℕ) : ℝ) * dt))
          (fun _ ↦ γ.vel k.castSucc) τ) +
        Set.indicator {(N_t : ℝ) * dt} (fun _ ↦ γ.endVel) τ := by rfl

/-- Constant-velocity discrete path with starting position `y` and constant velocity `v`. -/
def DiscVelocityPath.const (N_t : ℕ) (y v : ℝ) : DiscVelocityPath N_t := ⟨y, fun _ ↦ v⟩

lemma DiscVelocityPath.const_def (N_t : ℕ) :
    DiscVelocityPath.const N_t = fun y v ↦ ⟨y, fun _ ↦ v⟩ := by rfl

@[simp, grind =] lemma DiscVelocityPath.const_startPos (N_t : ℕ) (y v : ℝ) :
    (DiscVelocityPath.const N_t y v).startPos = y := by rfl

@[simp, grind =] lemma DiscVelocityPath.const_vel (N_t : ℕ) (y v : ℝ) (k : Fin (N_t + 1)) :
    (DiscVelocityPath.const N_t y v).vel k = v := by rfl

lemma DiscVelocityPath.const_initVel (N_t : ℕ) (y v : ℝ) :
    (DiscVelocityPath.const N_t y v).initVel = v := by rfl

lemma DiscVelocityPath.const_endVel (N_t : ℕ) (y v : ℝ) :
    (DiscVelocityPath.const N_t y v).endVel = v := by rfl

lemma DiscVelocityPath.const_endPos (dt : ℝ) (N_t : ℕ) (y v : ℝ) :
    (DiscVelocityPath.const N_t y v).endPos dt = y + (N_t : ℝ) * dt * v := by
  simp only [DiscVelocityPath.endPos_apply, DiscVelocityPath.const_startPos,
    DiscVelocityPath.const_vel, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private def gridSegIdx {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (γ : KineticVelocityPath ℝ ((N_t : ℝ) * dt)) (hgrid : IsTimeGridPath dt γ)
    (n : Fin (N_t + 1)) : Fin (γ.numJumps + 1) :=
  let S := Finset.univ.filter fun j : Fin (γ.numJumps + 1) ↦ gridJumpIdx γ hgrid j ≤ n.val
  S.max' ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [gridJumpIdx_zero hdt γ hgrid]⟩⟩

private lemma gridJumpIdx_gridSegIdx_le {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (γ : KineticVelocityPath ℝ ((N_t : ℝ) * dt)) (hgrid : IsTimeGridPath dt γ)
    (n : Fin (N_t + 1)) : gridJumpIdx γ hgrid (gridSegIdx hdt γ hgrid n) ≤ n.val := by
  let S := Finset.univ.filter fun j : Fin (γ.numJumps + 1) ↦ gridJumpIdx γ hgrid j ≤ n.val
  have h0 : (0 : Fin (γ.numJumps + 1)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [gridJumpIdx_zero hdt γ hgrid]⟩
  exact (Finset.mem_filter.mp (S.max'_mem ⟨0, h0⟩)).2

private lemma le_gridSegIdx_of_gridJumpIdx_le {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (γ : KineticVelocityPath ℝ ((N_t : ℝ) * dt)) (hgrid : IsTimeGridPath dt γ)
    {n : Fin (N_t + 1)} {j : Fin (γ.numJumps + 1)} (hj : gridJumpIdx γ hgrid j ≤ n.val) :
    j ≤ gridSegIdx hdt γ hgrid n :=
  Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

private lemma gridSegIdx_eq_castSucc_iff {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (γ : KineticVelocityPath ℝ ((N_t : ℝ) * dt)) (hgrid : IsTimeGridPath dt γ)
    (n : Fin (N_t + 1)) (i : Fin γ.numJumps) :
    gridSegIdx hdt γ hgrid n = i.castSucc ↔
      gridJumpIdx γ hgrid i.castSucc ≤ n.val ∧ n.val < gridJumpIdx γ hgrid i.succ := by
  refine ⟨fun heq ↦ ⟨heq ▸ gridJumpIdx_gridSegIdx_le hdt γ hgrid n, not_le.mp fun hle ↦ ?_⟩, ?_⟩
  · have hge := le_gridSegIdx_of_gridJumpIdx_le hdt γ hgrid hle
    rw [heq] at hge; exact not_lt_of_ge hge Fin.castSucc_lt_succ
  · rintro ⟨hlo, hhi⟩
    refine le_antisymm ?_ (le_gridSegIdx_of_gridJumpIdx_le hdt γ hgrid hlo)
    by_contra hlt
    have hsucc : i.succ ≤ gridSegIdx hdt γ hgrid n := Nat.succ_le_of_lt (not_le.mp hlt)
    have hm := (strictMono_gridJumpIdx hdt γ hgrid).monotone hsucc
    exact absurd (hm.trans (gridJumpIdx_gridSegIdx_le hdt γ hgrid n)) (not_le_of_gt hhi)

private lemma gridSegIdx_eq_last_iff {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (γ : KineticVelocityPath ℝ ((N_t : ℝ) * dt)) (hgrid : IsTimeGridPath dt γ)
    (n : Fin (N_t + 1)) :
    gridSegIdx hdt γ hgrid n = Fin.last γ.numJumps ↔
      gridJumpIdx γ hgrid (Fin.last γ.numJumps) ≤ n.val :=
  ⟨fun heq ↦ heq ▸ gridJumpIdx_gridSegIdx_le hdt γ hgrid n,
    fun hlo ↦ le_antisymm (Fin.le_last _) (le_gridSegIdx_of_gridJumpIdx_le hdt γ hgrid hlo)⟩

private lemma gridSegIdx_at_jump {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (γ : KineticVelocityPath ℝ ((N_t : ℝ) * dt)) (hgrid : IsTimeGridPath dt γ)
    {n : Fin (N_t + 1)} {j : Fin (γ.numJumps + 1)} (hn : n.val = gridJumpIdx γ hgrid j) :
    gridSegIdx hdt γ hgrid n = j := by
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · exact (gridSegIdx_eq_castSucc_iff hdt γ hgrid n i).mpr
      ⟨hn.symm.le, hn ▸ strictMono_gridJumpIdx hdt γ hgrid Fin.castSucc_lt_succ⟩
  · exact (gridSegIdx_eq_last_iff hdt γ hgrid n).mpr hn.symm.le

/-- Convert a time-grid path `γ : KineticVelocityPath ℝ (N_t * dt)` into its step-velocity
representation `DiscVelocityPath N_t`. -/
def toDiscVelocityPath {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (γ : KineticVelocityPath ℝ ((N_t : ℝ) * dt)) (hgrid : IsTimeGridPath dt γ) :
    DiscVelocityPath N_t where
  startPos := γ.startPos
  vel n := γ.vel (gridSegIdx hdt γ hgrid n)

@[simp, grind =] lemma toDiscVelocityPath_startPos {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (γ : KineticVelocityPath ℝ ((N_t : ℝ) * dt)) (hgrid : IsTimeGridPath dt γ) :
    (toDiscVelocityPath hdt γ hgrid).startPos = γ.startPos := by rfl

lemma toDiscVelocityPath_vel_of_mem_seg {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (γ : KineticVelocityPath ℝ ((N_t : ℝ) * dt)) (hgrid : IsTimeGridPath dt γ)
    {n : Fin (N_t + 1)} {i : Fin γ.numJumps}
    (hlo : γ.jumpTime i.castSucc ≤ (n.val : ℝ) * dt)
    (hhi : (n.val : ℝ) * dt < γ.jumpTime i.succ) :
    (toDiscVelocityPath hdt γ hgrid).vel n = γ.vel i.castSucc := by
  rw [← gridJumpIdx_mul_dt γ hgrid i.castSucc] at hlo
  rw [← gridJumpIdx_mul_dt γ hgrid i.succ] at hhi
  change γ.vel (gridSegIdx hdt γ hgrid n) = γ.vel i.castSucc
  rw [(gridSegIdx_eq_castSucc_iff hdt γ hgrid n i).mpr
    ⟨Nat.cast_le.mp (le_of_mul_le_mul_right hlo hdt),
      Nat.cast_lt.mp (lt_of_mul_lt_mul_right hhi hdt.le)⟩]

lemma toDiscVelocityPath_vel_of_last_le {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (γ : KineticVelocityPath ℝ ((N_t : ℝ) * dt)) (hgrid : IsTimeGridPath dt γ)
    {n : Fin (N_t + 1)} (hlo : γ.jumpTime (Fin.last γ.numJumps) ≤ (n.val : ℝ) * dt) :
    (toDiscVelocityPath hdt γ hgrid).vel n = γ.endVel := by
  rw [← gridJumpIdx_mul_dt γ hgrid (Fin.last γ.numJumps)] at hlo
  change γ.vel (gridSegIdx hdt γ hgrid n) = γ.endVel
  rw [(gridSegIdx_eq_last_iff hdt γ hgrid n).mpr
    (Nat.cast_le.mp (le_of_mul_le_mul_right hlo hdt)), γ.endVel_apply]

lemma toDiscVelocityPath_initVel {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (γ : KineticVelocityPath ℝ ((N_t : ℝ) * dt)) (hgrid : IsTimeGridPath dt γ) :
    (toDiscVelocityPath hdt γ hgrid).initVel = γ.initVel := by
  rw [DiscVelocityPath.initVel_apply, γ.initVel_apply]
  change γ.vel (gridSegIdx hdt γ hgrid 0) = γ.vel 0
  rw [gridSegIdx_at_jump hdt γ hgrid (j := 0) (by simp [gridJumpIdx_zero hdt γ hgrid])]

lemma toDiscVelocityPath_endVel {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (γ : KineticVelocityPath ℝ ((N_t : ℝ) * dt)) (hgrid : IsTimeGridPath dt γ) :
    (toDiscVelocityPath hdt γ hgrid).endVel = γ.endVel := by
  rw [DiscVelocityPath.endVel_apply]
  exact toDiscVelocityPath_vel_of_last_le hdt γ hgrid γ.jumpTime_last_le

private lemma sum_fin_eq_sum_Ico {N : ℕ} (f : Fin N → ℝ) (G : ℕ → ℝ)
    (hG : ∀ k : Fin N, f k = G k.val) :
    ∑ k : Fin N, f k = ∑ r ∈ Finset.Ico 0 N, G r := by
  rw [Finset.sum_congr rfl fun k _ ↦ hG k]
  have hmap : (Finset.univ : Finset (Fin N)).map ⟨Fin.val, Fin.val_injective⟩ =
      Finset.Ico 0 N := by
    ext r
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_Ico, zero_le]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.isLt, fun hr ↦ ⟨⟨r, hr⟩, rfl⟩⟩
  rw [← hmap, Finset.sum_map]; rfl

private lemma sum_Ico_partition : ∀ {m : ℕ} (a : Fin (m + 1) → ℕ) {N : ℕ}
    (_ha0 : a 0 = 0) (_hmono : Monotone a) (_hlast : a (Fin.last m) ≤ N) (G : ℕ → ℝ),
    ∑ r ∈ Finset.Ico 0 N, G r =
      (∑ i : Fin m, ∑ r ∈ Finset.Ico (a i.castSucc) (a i.succ), G r) +
        ∑ r ∈ Finset.Ico (a (Fin.last m)) N, G r
  | 0, a, _, ha0, _, _, _ => by simp [ha0]
  | m + 1, a, _, ha0, hmono, hlast, G => by
    rw [← Finset.sum_Ico_consecutive G (Nat.zero_le (a (Fin.last (m + 1)))) hlast]
    have ih := sum_Ico_partition (fun i : Fin (m + 1) ↦ a i.castSucc) ha0
      (fun i j hij ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hij)) (hmono (Fin.le_last _)) G
    rw [ih, Fin.sum_univ_castSucc, Fin.succ_last]; simp only [Fin.castSucc_succ]

theorem toDiscVelocityPath_endPos {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (γ : KineticVelocityPath ℝ ((N_t : ℝ) * dt)) (hgrid : IsTimeGridPath dt γ) :
    (toDiscVelocityPath hdt γ hgrid).endPos dt = γ.endPos := by
  let δ := toDiscVelocityPath hdt γ hgrid
  let m := gridJumpIdx γ hgrid
  let G : ℕ → ℝ := fun r ↦ if hr : r < N_t then δ.vel (⟨r, hr⟩ : Fin N_t).castSucc else 0
  rw [DiscVelocityPath.endPos_apply, kineticEndPos_real_apply,
    toDiscVelocityPath_startPos hdt γ hgrid]
  congr 1
  have hG : ∀ k : Fin N_t, δ.vel k.castSucc = G k.val := fun k ↦ by
    dsimp only [G]; split_ifs with hr
    · rfl
    · exact absurd k.isLt hr
  rw [sum_fin_eq_sum_Ico _ G hG,
    sum_Ico_partition m (gridJumpIdx_zero hdt γ hgrid)
      (strictMono_gridJumpIdx hdt γ hgrid).monotone (gridJumpIdx_last_le hdt γ hgrid) G,
    Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hhi_le : m i.succ ≤ N_t := gridJumpIdx_le hdt γ hgrid i.succ
    have hconst : ∀ r ∈ Finset.Ico (m i.castSucc) (m i.succ), G r = γ.vel i.castSucc := by
      intro r hr; rw [Finset.mem_Ico] at hr
      have hrN : r < N_t := lt_of_lt_of_le hr.2 hhi_le
      simp only [G, hrN, ↓reduceDIte]
      change γ.vel (gridSegIdx hdt γ hgrid ⟨r, Nat.lt_succ_of_lt hrN⟩) = γ.vel i.castSucc
      rw [(gridSegIdx_eq_castSucc_iff hdt γ hgrid _ i).mpr ⟨hr.1, hr.2⟩]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub (strictMono_gridJumpIdx hdt γ hgrid Fin.castSucc_lt_succ).le,
      γ.segDur_castSucc, ← gridJumpIdx_mul_dt γ hgrid i.succ,
      ← gridJumpIdx_mul_dt γ hgrid i.castSucc]
    ring
  · have hconst : ∀ r ∈ Finset.Ico (m (Fin.last γ.numJumps)) N_t, G r = γ.endVel := by
      intro r hr; rw [Finset.mem_Ico] at hr; simp only [G, hr.2, ↓reduceDIte]
      change γ.vel (gridSegIdx hdt γ hgrid ⟨r, Nat.lt_succ_of_lt hr.2⟩) = γ.endVel
      rw [(gridSegIdx_eq_last_iff hdt γ hgrid _).mpr hr.1, γ.endVel_apply]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub (gridJumpIdx_last_le hdt γ hgrid), γ.segDur_last,
      ← gridJumpIdx_mul_dt γ hgrid (Fin.last γ.numJumps), γ.endVel_apply]
    ring

private def discJumpFinset {N_t : ℕ} (δ : DiscVelocityPath N_t) : Finset (Fin (N_t + 1)) :=
  Finset.univ.filter fun n : Fin (N_t + 1) ↦
    if h : 0 < n.val then δ.vel ⟨n.val - 1, by omega⟩ ≠ δ.vel n else True

private lemma zero_mem_discJumpFinset {N_t : ℕ} (δ : DiscVelocityPath N_t) :
    (0 : Fin (N_t + 1)) ∈ discJumpFinset δ := by simp [discJumpFinset]

private lemma succ_mem_discJumpFinset_iff {N_t : ℕ} (δ : DiscVelocityPath N_t) (k : Fin N_t) :
    k.succ ∈ discJumpFinset δ ↔ δ.vel k.castSucc ≠ δ.vel k.succ := by
  simp [discJumpFinset]; rfl

private lemma vel_eq_of_notMem_discJumpFinset {N_t : ℕ} (δ : DiscVelocityPath N_t)
    {a b : Fin (N_t + 1)} (hab : a ≤ b)
    (hno : ∀ c : Fin (N_t + 1), a < c → c ≤ b → c ∉ discJumpFinset δ) :
    δ.vel b = δ.vel a := by
  obtain ⟨b_val, hb_lt⟩ := b
  induction b_val with
  | zero => rw [show a = ⟨0, hb_lt⟩ from Fin.ext (Nat.eq_zero_of_le_zero hab)]
  | succ r ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · let k : Fin N_t := ⟨r, Nat.lt_of_succ_lt_succ hb_lt⟩
      have heq_step : δ.vel k.castSucc = δ.vel k.succ :=
        not_ne_iff.mp ((succ_mem_discJumpFinset_iff δ k).not.mp (hno k.succ hlt le_rfl))
      rw [show (⟨r + 1, hb_lt⟩ : Fin (N_t + 1)) = k.succ from rfl, ← heq_step]
      exact ih (Nat.lt_succ_of_lt k.isLt) (Nat.le_of_lt_succ hlt) fun c hac hck ↦
        hno c hac (hck.trans (Fin.le_def.mpr (Nat.le_succ r)))

private lemma card_discJumpFinset_eq_succ {N_t : ℕ} (δ : DiscVelocityPath N_t) :
    (discJumpFinset δ).card = ((discJumpFinset δ).card - 1) + 1 := by
  have hpos : 0 < (discJumpFinset δ).card := Finset.card_pos.mpr ⟨0, zero_mem_discJumpFinset δ⟩
  omega

/-- Convert a discrete velocity path `δ : DiscVelocityPath N_t` into a time-grid path
`KineticVelocityPath ℝ (N_t * dt)` by compressing adjacent equal velocities into strictly
increasing jump indices. -/
def DiscVelocityPath.toKineticVelocityPath {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (δ : DiscVelocityPath N_t) : KineticVelocityPath ℝ ((N_t : ℝ) * dt) :=
  let m := (discJumpFinset δ).card - 1
  let emb := (discJumpFinset δ).orderEmbOfFin (card_discJumpFinset_eq_succ δ)
  have hemb0 : emb 0 = 0 := by
    obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin (discJumpFinset δ)
      (card_discJumpFinset_eq_succ δ)).symm.subset (zero_mem_discJumpFinset δ)
    exact le_antisymm ((emb.monotone (Fin.zero_le i)).trans_eq hi) (Fin.zero_le _)
  { startPos := δ.startPos
    numJumps := m
    jumpTime := fun i ↦ ((emb i).val : ℝ) * dt
    vel := fun i ↦ δ.vel (emb i)
    jumpTime_zero := by simp [hemb0]
    strictMono_jumpTime := fun _ _ hij ↦
      mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (emb.strictMono hij)) hdt
    jumpTime_last_le := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (emb (Fin.last m)).isLt)) hdt.le
    vel_ne := fun i ↦ by
      have hlt : emb i.castSucc < emb i.succ := emb.strictMono Fin.castSucc_lt_succ
      have hpos : 0 < (emb i.succ).val := lt_of_le_of_lt (Nat.zero_le _) hlt
      let k : Fin N_t := ⟨(emb i.succ).val - 1, by omega⟩
      have hk_succ : k.succ = emb i.succ := Fin.ext (by simp [k]; omega)
      have hak : emb i.castSucc ≤ k.castSucc := Fin.le_def.mpr (by simp [k]; omega)
      have hconst : δ.vel k.castSucc = δ.vel (emb i.castSucc) := by
        refine vel_eq_of_notMem_discJumpFinset δ hak fun c hac hck hc_mem ↦ ?_
        obtain ⟨j, rfl⟩ := (Finset.range_orderEmbOfFin (discJumpFinset δ)
          (card_discJumpFinset_eq_succ δ)).symm.subset hc_mem
        have hj1 : i.castSucc < j := emb.lt_iff_lt.mp hac
        have hj2 : j < i.succ :=
          emb.lt_iff_lt.mp (lt_of_le_of_lt hck (hk_succ ▸ Fin.castSucc_lt_succ))
        rw [Fin.lt_def] at hj1 hj2; simp only [Fin.val_castSucc, Fin.val_succ] at hj1 hj2; omega
      have hmem : k.succ ∈ discJumpFinset δ :=
        hk_succ.symm ▸ Finset.orderEmbOfFin_mem (discJumpFinset δ)
          (card_discJumpFinset_eq_succ δ) i.succ
      rw [← hk_succ, ← hconst]
      exact (succ_mem_discJumpFinset_iff δ k).mp hmem }

theorem DiscVelocityPath.isTimeGridPath_toKineticVelocityPath {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (δ : DiscVelocityPath N_t) : IsTimeGridPath dt (δ.toKineticVelocityPath hdt) :=
  fun _ ↦ ⟨_, rfl⟩

@[simp, grind =] lemma DiscVelocityPath.toKineticVelocityPath_startPos {N_t : ℕ} {dt : ℝ}
    (hdt : 0 < dt) (δ : DiscVelocityPath N_t) :
    (δ.toKineticVelocityPath hdt).startPos = δ.startPos := by rfl

/-- Converting a `DiscVelocityPath` to `KineticVelocityPath` and back is the identity. -/
@[simp] theorem DiscVelocityPath.toDiscVelocityPath_toKineticVelocityPath {N_t : ℕ} {dt : ℝ}
    (hdt : 0 < dt) (δ : DiscVelocityPath N_t) :
    toDiscVelocityPath hdt (δ.toKineticVelocityPath hdt)
      (δ.isTimeGridPath_toKineticVelocityPath hdt) = δ := by
  let γ := δ.toKineticVelocityPath hdt
  let hgrid := δ.isTimeGridPath_toKineticVelocityPath hdt
  let emb := (discJumpFinset δ).orderEmbOfFin (card_discJumpFinset_eq_succ δ)
  have hm_eq : ∀ j : Fin (γ.numJumps + 1), gridJumpIdx γ hgrid j = (emb j).val := fun j ↦
    Nat.cast_inj.mp (mul_right_cancel₀ hdt.ne' (gridJumpIdx_mul_dt γ hgrid j))
  ext n
  · rfl
  · change δ.vel (emb (gridSegIdx hdt γ hgrid n)) = δ.vel n
    let i := gridSegIdx hdt γ hgrid n
    have hle : emb i ≤ n := by rw [Fin.le_def, ← hm_eq i]; exact gridJumpIdx_gridSegIdx_le _ _ _ _
    refine (vel_eq_of_notMem_discJumpFinset δ hle fun c hic hcn hc_mem ↦ ?_).symm
    obtain ⟨j, rfl⟩ := (Finset.range_orderEmbOfFin (discJumpFinset δ)
      (card_discJumpFinset_eq_succ δ)).symm.subset hc_mem
    exact not_lt_of_ge
      (emb.monotone (le_gridSegIdx_of_gridJumpIdx_le hdt γ hgrid ((hm_eq j).trans_le hcn))) hic

lemma DiscVelocityPath.toKineticVelocityPath_initVel {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (δ : DiscVelocityPath N_t) : (δ.toKineticVelocityPath hdt).initVel = δ.initVel := by
  have h := congrArg DiscVelocityPath.initVel (δ.toDiscVelocityPath_toKineticVelocityPath hdt)
  rwa [toDiscVelocityPath_initVel] at h

lemma DiscVelocityPath.toKineticVelocityPath_endVel {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (δ : DiscVelocityPath N_t) : (δ.toKineticVelocityPath hdt).endVel = δ.endVel := by
  have h := congrArg DiscVelocityPath.endVel (δ.toDiscVelocityPath_toKineticVelocityPath hdt)
  rwa [toDiscVelocityPath_endVel] at h

theorem DiscVelocityPath.toKineticVelocityPath_endPos {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (δ : DiscVelocityPath N_t) : (δ.toKineticVelocityPath hdt).endPos = δ.endPos dt := by
  have h := congrArg (DiscVelocityPath.endPos dt) (δ.toDiscVelocityPath_toKineticVelocityPath hdt)
  rwa [toDiscVelocityPath_endPos] at h

/-- Converting a time-grid `KineticVelocityPath` to `DiscVelocityPath` and back recovers `γ`. -/
@[simp] theorem toKineticVelocityPath_toDiscVelocityPath {N_t : ℕ} {dt : ℝ}
    (hdt : 0 < dt) (γ : KineticVelocityPath ℝ ((N_t : ℝ) * dt)) (hgrid : IsTimeGridPath dt γ) :
    (toDiscVelocityPath hdt γ hgrid).toKineticVelocityPath hdt = γ := by
  let δ := toDiscVelocityPath hdt γ hgrid
  let f : Fin (γ.numJumps + 1) → Fin (N_t + 1) :=
    fun j ↦ ⟨gridJumpIdx γ hgrid j, Nat.lt_succ_of_le (gridJumpIdx_le hdt γ hgrid j)⟩
  have hf_strict : StrictMono f := fun _ _ hij ↦
    Fin.mk_lt_mk.mpr (strictMono_gridJumpIdx hdt γ hgrid hij)
  have hset : discJumpFinset δ = Finset.univ.map ⟨f, hf_strict.injective⟩ := by
    ext n
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
    rcases Fin.eq_zero_or_eq_succ n with rfl | ⟨k, rfl⟩
    · exact ⟨fun _ ↦ ⟨0, Fin.ext (gridJumpIdx_zero hdt γ hgrid)⟩,
        fun _ ↦ zero_mem_discJumpFinset δ⟩
    · rw [succ_mem_discJumpFinset_iff]
      refine ⟨fun hne ↦ ?_, ?_⟩
      · have hseg_ne : gridSegIdx hdt γ hgrid k.castSucc ≠ gridSegIdx hdt γ hgrid k.succ :=
          fun heq ↦ hne (congrArg γ.vel heq)
        let j := gridSegIdx hdt γ hgrid k.succ
        refine ⟨j, Fin.ext ?_⟩
        rcases eq_or_lt_of_le (gridJumpIdx_gridSegIdx_le hdt γ hgrid k.succ) with heq | hlt
        · exact heq
        · have h1 := le_gridSegIdx_of_gridJumpIdx_le hdt γ hgrid (n := k.castSucc)
            (Nat.le_of_lt_succ hlt)
          have h2 : gridSegIdx hdt γ hgrid k.castSucc ≤ j :=
            le_gridSegIdx_of_gridJumpIdx_le hdt γ hgrid
              ((gridJumpIdx_gridSegIdx_le hdt γ hgrid k.castSucc).trans (Nat.le_succ _))
          exact absurd (le_antisymm h2 h1) hseg_ne
      · rintro ⟨j, hj⟩
        have hj_ne0 : j ≠ 0 := fun h0 ↦ by
          subst h0; have := congrArg Fin.val hj; simp [f, gridJumpIdx_zero hdt γ hgrid] at this
        obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hj_ne0
        have hk_succ : k.val + 1 = gridJumpIdx γ hgrid i.succ := (congrArg Fin.val hj).symm
        have hlt_i : gridJumpIdx γ hgrid i.castSucc < gridJumpIdx γ hgrid i.succ :=
          strictMono_gridJumpIdx hdt γ hgrid Fin.castSucc_lt_succ
        have hseg_cast : gridSegIdx hdt γ hgrid k.castSucc = i.castSucc :=
          (gridSegIdx_eq_castSucc_iff hdt γ hgrid k.castSucc i).mpr
            (by simp only [Fin.val_castSucc]; omega)
        change γ.vel (gridSegIdx hdt γ hgrid k.castSucc) ≠ γ.vel (gridSegIdx hdt γ hgrid k.succ)
        rw [hseg_cast, gridSegIdx_at_jump hdt γ hgrid hk_succ]
        exact γ.vel_ne i
  have hcard : (discJumpFinset δ).card = γ.numJumps + 1 := by
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hN : (δ.toKineticVelocityPath hdt).numJumps = γ.numJumps := by
    change (discJumpFinset δ).card - 1 = γ.numJumps; omega
  have hf_mem : ∀ x, f x ∈ discJumpFinset δ := fun x ↦ by
    rw [hset]; exact Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩
  have hf_eq := Finset.orderEmbOfFin_unique hcard hf_mem hf_strict
  have hcast_emb : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
      (h₁ : (discJumpFinset δ).card = k₁) (h₂ : (discJumpFinset δ).card = k₂) (x : Fin k₁),
      (discJumpFinset δ).orderEmbOfFin h₁ x =
        (discJumpFinset δ).orderEmbOfFin h₂ (Fin.cast hk x) := by rintro _ _ rfl _ _ _; rfl
  refine KineticVelocityPath.ext rfl hN (fun i ↦ ?_) (fun i ↦ ?_)
  · let i' : Fin (γ.numJumps + 1) := Fin.cast (congrArg (· + 1) hN) i
    have hemb_eq : (discJumpFinset δ).orderEmbOfFin (card_discJumpFinset_eq_succ δ) i = f i' :=
      (hcast_emb _ _ (congrArg (· + 1) hN) _ hcard i).trans (congrFun hf_eq.symm i')
    change (((discJumpFinset δ).orderEmbOfFin (card_discJumpFinset_eq_succ δ) i).val : ℝ) * dt =
      γ.jumpTime i'
    rw [hemb_eq]; exact gridJumpIdx_mul_dt γ hgrid i'
  · let i' : Fin (γ.numJumps + 1) := Fin.cast (congrArg (· + 1) hN) i
    have hemb_eq : (discJumpFinset δ).orderEmbOfFin (card_discJumpFinset_eq_succ δ) i = f i' :=
      (hcast_emb _ _ (congrArg (· + 1) hN) _ hcard i).trans (congrFun hf_eq.symm i')
    change δ.vel ((discJumpFinset δ).orderEmbOfFin (card_discJumpFinset_eq_succ δ) i) = γ.vel i'
    rw [hemb_eq]
    change γ.vel (gridSegIdx hdt γ hgrid (f i')) = γ.vel i'
    rw [gridSegIdx_at_jump hdt γ hgrid rfl]

end TimeDiscretePaths

section TimeVelocityDiscretePaths

/-- Velocity-grid predicate on `DiscVelocityPath N_t`: every velocity `w^k` lies in `dv * ℤ`. -/
def DiscVelocityPath.IsVelGridPath (dv : ℝ) {N_t : ℕ} (γ : DiscVelocityPath N_t) : Prop :=
  ∀ k : Fin (N_t + 1), ∃ j : ℤ, γ.vel k = velNode dv j

lemma DiscVelocityPath.isVelGridPath_def (dv : ℝ) (N_t : ℕ) :
    DiscVelocityPath.IsVelGridPath dv (N_t := N_t) =
      fun γ ↦ ∀ k : Fin (N_t + 1), ∃ j : ℤ, γ.vel k = velNode dv j := by rfl

@[simp, grind =] lemma DiscVelocityPath.isVelGridPath_iff {dv : ℝ} {N_t : ℕ}
    (γ : DiscVelocityPath N_t) :
    γ.IsVelGridPath dv ↔ ∀ k : Fin (N_t + 1), ∃ j : ℤ, γ.vel k = velNode dv j := by rfl

/-- Time-velocity discrete path predicate on `KineticVelocityPath ℝ T`: jump times lie in
`ℕ * dt` and velocities lie in `dv * ℤ`. -/
def IsTimeVelGridPath (dt dv : ℝ) {T : ℝ} (γ : KineticVelocityPath ℝ T) : Prop :=
  IsTimeGridPath dt γ ∧ ∀ k : Fin (γ.numJumps + 1), ∃ j : ℤ, γ.vel k = velNode dv j

lemma isTimeVelGridPath_def (dt dv T : ℝ) :
    IsTimeVelGridPath dt dv (T := T) =
      fun γ ↦ IsTimeGridPath dt γ ∧
        ∀ k : Fin (γ.numJumps + 1), ∃ j : ℤ, γ.vel k = velNode dv j := by rfl

@[simp, grind =] lemma isTimeVelGridPath_iff {dt dv T : ℝ} (γ : KineticVelocityPath ℝ T) :
    IsTimeVelGridPath dt dv γ ↔
      IsTimeGridPath dt γ ∧ ∀ k : Fin (γ.numJumps + 1), ∃ j : ℤ, γ.vel k = velNode dv j := by rfl

theorem IsTimeVelGridPath.isTimeGridPath {dt dv T : ℝ} {γ : KineticVelocityPath ℝ T}
    (h : IsTimeVelGridPath dt dv γ) : IsTimeGridPath dt γ :=
  (isTimeVelGridPath_iff γ).mp h |>.1

/-- Construct a discrete velocity path from an initial position `y` and integer velocity indices
`j : Fin (N_t + 1) → ℤ` (`w^k = v_{j(k)}`). -/
def DiscVelocityPath.ofGridSeq (dv : ℝ) {N_t : ℕ} (y : ℝ)
    (j : Fin (N_t + 1) → ℤ) : DiscVelocityPath N_t :=
  ⟨y, fun k ↦ velNode dv (j k)⟩

lemma DiscVelocityPath.ofGridSeq_def (dv : ℝ) (N_t : ℕ) :
    DiscVelocityPath.ofGridSeq dv (N_t := N_t) =
      fun y j ↦ ⟨y, fun k ↦ velNode dv (j k)⟩ := by rfl

@[simp, grind =] lemma DiscVelocityPath.ofGridSeq_startPos (dv : ℝ) {N_t : ℕ} (y : ℝ)
    (j : Fin (N_t + 1) → ℤ) : (DiscVelocityPath.ofGridSeq dv y j).startPos = y := by rfl

@[simp, grind =] lemma DiscVelocityPath.ofGridSeq_vel (dv : ℝ) {N_t : ℕ} (y : ℝ)
    (j : Fin (N_t + 1) → ℤ) (k : Fin (N_t + 1)) :
    (DiscVelocityPath.ofGridSeq dv y j).vel k = velNode dv (j k) := by rfl

lemma DiscVelocityPath.ofGridSeq_initVel (dv : ℝ) {N_t : ℕ} (y : ℝ)
    (j : Fin (N_t + 1) → ℤ) :
    (DiscVelocityPath.ofGridSeq dv y j).initVel = velNode dv (j 0) := by rfl

lemma DiscVelocityPath.ofGridSeq_endVel (dv : ℝ) {N_t : ℕ} (y : ℝ)
    (j : Fin (N_t + 1) → ℤ) :
    (DiscVelocityPath.ofGridSeq dv y j).endVel = velNode dv (j (Fin.last N_t)) := by rfl

theorem DiscVelocityPath.isVelGridPath_ofGridSeq (dv : ℝ) {N_t : ℕ} (y : ℝ)
    (j : Fin (N_t + 1) → ℤ) :
    (DiscVelocityPath.ofGridSeq dv y j).IsVelGridPath dv := fun k ↦ ⟨j k, by simp⟩

theorem DiscVelocityPath.exists_eq_ofGridSeq_of_isVelGridPath {dv : ℝ} {N_t : ℕ}
    {γ : DiscVelocityPath N_t} (h : γ.IsVelGridPath dv) :
    ∃ j : Fin (N_t + 1) → ℤ, γ = DiscVelocityPath.ofGridSeq dv γ.startPos j := by
  rw [DiscVelocityPath.isVelGridPath_iff] at h
  refine ⟨fun k ↦ Classical.choose (h k), ?_⟩
  ext k
  · simp
  · rw [DiscVelocityPath.ofGridSeq_vel, ← Classical.choose_spec (h k)]

theorem isVelGridPath_toDiscVelocityPath {N_t : ℕ} {dt dv : ℝ} (hdt : 0 < dt)
    {γ : KineticVelocityPath ℝ ((N_t : ℝ) * dt)} (h : IsTimeVelGridPath dt dv γ) :
    (toDiscVelocityPath hdt γ h.isTimeGridPath).IsVelGridPath dv := by
  have h' := (isTimeVelGridPath_iff γ).mp h
  exact (DiscVelocityPath.isVelGridPath_iff _).mpr fun n ↦
    h'.2 (gridSegIdx hdt γ h.isTimeGridPath n)

theorem DiscVelocityPath.isTimeVelGridPath_toKineticVelocityPath {N_t : ℕ} {dt dv : ℝ}
    (hdt : 0 < dt) {δ : DiscVelocityPath N_t} (h : δ.IsVelGridPath dv) :
    IsTimeVelGridPath dt dv (δ.toKineticVelocityPath hdt) := by
  rw [DiscVelocityPath.isVelGridPath_iff] at h
  exact (isTimeVelGridPath_iff (δ.toKineticVelocityPath hdt)).mpr
    ⟨δ.isTimeGridPath_toKineticVelocityPath hdt, fun _ ↦ h _⟩

end TimeVelocityDiscretePaths

section DiscreteAction

/-- Cost $A_w^v$ of transitioning from velocity $w$ to velocity $v$ on a single time step of length
$\Delta t$. -/
def discJumpCost (dt w v : ℝ) : ℝ :=
  if v = w then (if v ≠ 0 then dt else 0) else v ^ 2 / 2

lemma discJumpCost_def :
    discJumpCost =
      fun dt w v ↦ if v = w then (if v ≠ 0 then dt else 0) else v ^ 2 / 2 := by rfl

@[simp, grind =] lemma discJumpCost_apply (dt w v : ℝ) :
    discJumpCost dt w v = if v = w then (if v ≠ 0 then dt else 0) else v ^ 2 / 2 := by rfl

lemma discJumpCost_self (dt v : ℝ) : discJumpCost dt v v = if v ≠ 0 then dt else 0 := by simp

lemma discJumpCost_self_of_ne_zero (dt : ℝ) {v : ℝ} (hv : v ≠ 0) :
    discJumpCost dt v v = dt := by rw [discJumpCost_self]; split_ifs; rfl

lemma discJumpCost_of_ne (dt : ℝ) {w v : ℝ} (h : v ≠ w) :
    discJumpCost dt w v = v ^ 2 / 2 := by simp [h]

lemma discJumpCost_zero_right (dt w : ℝ) : discJumpCost dt w 0 = 0 := by simp

theorem discJumpCost_nonneg {dt : ℝ} (hdt : 0 ≤ dt) (w v : ℝ) : 0 ≤ discJumpCost dt w v := by
  rw [discJumpCost_apply]; split_ifs <;> positivity

/-- Discrete action $\widetilde{A}_0^T[\gamma] = \sum_{k=0}^{N_t - 1} A_{w^k}^{w^{k+1}}$ of a
discrete velocity path. -/
def discAction (dt : ℝ) {N_t : ℕ} (γ : DiscVelocityPath N_t) : ℝ :=
  ∑ k : Fin N_t, discJumpCost dt (γ.vel k.castSucc) (γ.vel k.succ)

lemma discAction_def (dt : ℝ) (N_t : ℕ) :
    discAction dt (N_t := N_t) =
      fun γ ↦ ∑ k : Fin N_t, discJumpCost dt (γ.vel k.castSucc) (γ.vel k.succ) := by rfl

@[simp, grind =] lemma discAction_apply (dt : ℝ) {N_t : ℕ} (γ : DiscVelocityPath N_t) :
    discAction dt γ = ∑ k : Fin N_t, discJumpCost dt (γ.vel k.castSucc) (γ.vel k.succ) := by rfl

lemma discAction_zero (dt : ℝ) (γ : DiscVelocityPath 0) : discAction dt γ = 0 := by simp

theorem discAction_nonneg {dt : ℝ} (hdt : 0 ≤ dt) {N_t : ℕ} (γ : DiscVelocityPath N_t) :
    0 ≤ discAction dt γ := by
  rw [discAction_apply]; exact Finset.sum_nonneg fun _ _ ↦ discJumpCost_nonneg hdt _ _

theorem discAction_const (dt : ℝ) (N_t : ℕ) (y v : ℝ) :
    discAction dt (DiscVelocityPath.const N_t y v) = if v ≠ 0 then (N_t : ℝ) * dt else 0 := by
  simp only [discAction_apply, DiscVelocityPath.const_vel, discJumpCost_apply, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  split_ifs <;> ring

/-- Exact jump-time decomposition of the discrete action $\widetilde{A}[\gamma]$ of a time-grid
path. -/
theorem discAction_toDiscVelocityPath {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (γ : KineticVelocityPath ℝ ((N_t : ℝ) * dt)) (hgrid : IsTimeGridPath dt γ) :
    discAction dt (toDiscVelocityPath hdt γ hgrid) =
      (∑ k : Fin γ.numJumps, (γ.vel k.succ) ^ 2 / 2) +
        (∑ k : Fin γ.numJumps,
          (γ.jumpTime k.succ - γ.jumpTime k.castSucc - dt) *
            (if γ.vel k.castSucc ≠ 0 then 1 else 0)) +
        ((N_t : ℝ) * dt - γ.jumpTime (Fin.last γ.numJumps)) *
          (if γ.endVel ≠ 0 then 1 else 0) := by
  let δ := toDiscVelocityPath hdt γ hgrid
  let G : ℕ → ℝ := fun r ↦
    if hr : r < N_t then
      discJumpCost dt (δ.vel (⟨r, hr⟩ : Fin N_t).castSucc) (δ.vel (⟨r, hr⟩ : Fin N_t).succ)
    else 0
  have hG : ∀ k : Fin N_t, discJumpCost dt (δ.vel k.castSucc) (δ.vel k.succ) = G k.val :=
    fun k ↦ by
      dsimp only [G]; split_ifs with hr
      · rfl
      · exact absurd k.isLt hr
  rw [discAction_apply, sum_fin_eq_sum_Ico _ G hG,
    sum_Ico_partition (gridJumpIdx γ hgrid) (gridJumpIdx_zero hdt γ hgrid)
      (strictMono_gridJumpIdx hdt γ hgrid).monotone (gridJumpIdx_last_le hdt γ hgrid) G]
  have hseg : ∀ i : Fin γ.numJumps,
      ∑ r ∈ Finset.Ico (gridJumpIdx γ hgrid i.castSucc) (gridJumpIdx γ hgrid i.succ), G r =
        (γ.vel i.succ) ^ 2 / 2 +
          (γ.jumpTime i.succ - γ.jumpTime i.castSucc - dt) *
            (if γ.vel i.castSucc ≠ 0 then 1 else 0) := fun i ↦ by
    have hlt_m : gridJumpIdx γ hgrid i.castSucc < gridJumpIdx γ hgrid i.succ :=
      strictMono_gridJumpIdx hdt γ hgrid Fin.castSucc_lt_succ
    have hhi_le : gridJumpIdx γ hgrid i.succ ≤ N_t := gridJumpIdx_le hdt γ hgrid i.succ
    have hm_succ : gridJumpIdx γ hgrid i.succ - 1 + 1 = gridJumpIdx γ hgrid i.succ :=
      Nat.sub_add_cancel (Nat.one_le_of_lt hlt_m)
    have hlo_le : gridJumpIdx γ hgrid i.castSucc ≤ gridJumpIdx γ hgrid i.succ - 1 := by omega
    rw [← hm_succ, Finset.sum_Ico_succ_top hlo_le]
    have hfree : ∀ r ∈ Finset.Ico (gridJumpIdx γ hgrid i.castSucc)
        (gridJumpIdx γ hgrid i.succ - 1), G r = if γ.vel i.castSucc ≠ 0 then dt else 0 := by
      intro r hr; rw [Finset.mem_Ico] at hr
      have hrN : r < N_t := by omega
      simp only [G, hrN, ↓reduceDIte]
      have hc1 := (gridSegIdx_eq_castSucc_iff hdt γ hgrid ⟨r, Nat.lt_succ_of_lt hrN⟩ i).mpr
        ⟨hr.1, by simp only; omega⟩
      have hc2 := (gridSegIdx_eq_castSucc_iff hdt γ hgrid ⟨r + 1, Nat.succ_lt_succ hrN⟩ i).mpr
        ⟨by simp only; omega, by simp only; omega⟩
      change discJumpCost dt (γ.vel (gridSegIdx hdt γ hgrid ⟨r, _⟩))
        (γ.vel (gridSegIdx hdt γ hgrid ⟨r + 1, _⟩)) = _
      rw [hc1, hc2, discJumpCost_self]
    have hjmp : G (gridJumpIdx γ hgrid i.succ - 1) = (γ.vel i.succ) ^ 2 / 2 := by
      have hrN : gridJumpIdx γ hgrid i.succ - 1 < N_t := by omega
      simp only [G, hrN, ↓reduceDIte]
      have hc1 := (gridSegIdx_eq_castSucc_iff hdt γ hgrid
        ⟨gridJumpIdx γ hgrid i.succ - 1, Nat.lt_succ_of_lt hrN⟩ i).mpr
        ⟨hlo_le, by simp only; omega⟩
      have hc2 : gridSegIdx hdt γ hgrid
          ⟨gridJumpIdx γ hgrid i.succ - 1 + 1, Nat.succ_lt_succ hrN⟩ = i.succ :=
        gridSegIdx_at_jump hdt γ hgrid hm_succ
      change discJumpCost dt (γ.vel (gridSegIdx hdt γ hgrid ⟨_, _⟩))
        (γ.vel (gridSegIdx hdt γ hgrid ⟨_, _⟩)) = _
      rw [hc1, hc2, discJumpCost_of_ne dt (γ.vel_ne i).symm]
    rw [Finset.sum_congr rfl hfree, hjmp, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcast : ((gridJumpIdx γ hgrid i.succ - 1 - gridJumpIdx γ hgrid i.castSucc : ℕ) : ℝ) *
        dt = γ.jumpTime i.succ - γ.jumpTime i.castSucc - dt := by
      have hnat : (gridJumpIdx γ hgrid i.succ - 1 - gridJumpIdx γ hgrid i.castSucc : ℕ) + 1 +
          gridJumpIdx γ hgrid i.castSucc = gridJumpIdx γ hgrid i.succ := by omega
      have hreal :
          ((gridJumpIdx γ hgrid i.succ - 1 - gridJumpIdx γ hgrid i.castSucc : ℕ) : ℝ) + 1 +
            (gridJumpIdx γ hgrid i.castSucc : ℝ) = (gridJumpIdx γ hgrid i.succ : ℝ) := by
        exact_mod_cast hnat
      rw [← gridJumpIdx_mul_dt γ hgrid i.succ, ← gridJumpIdx_mul_dt γ hgrid i.castSucc]; nlinarith
    by_cases hv : γ.vel i.castSucc = 0 <;>
      simp only [hv, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;> linarith
  have hlast : ∑ r ∈ Finset.Ico (gridJumpIdx γ hgrid (Fin.last γ.numJumps)) N_t, G r =
      ((N_t : ℝ) * dt - γ.jumpTime (Fin.last γ.numJumps)) *
        (if γ.endVel ≠ 0 then 1 else 0) := by
    have hconst : ∀ r ∈ Finset.Ico (gridJumpIdx γ hgrid (Fin.last γ.numJumps)) N_t,
        G r = if γ.endVel ≠ 0 then dt else 0 := by
      intro r hr; rw [Finset.mem_Ico] at hr; simp only [G, hr.2, ↓reduceDIte]
      have hc1 := (gridSegIdx_eq_last_iff hdt γ hgrid ⟨r, Nat.lt_succ_of_lt hr.2⟩).mpr hr.1
      have hc2 := (gridSegIdx_eq_last_iff hdt γ hgrid ⟨r + 1, Nat.succ_lt_succ hr.2⟩).mpr
        (hr.1.trans (Nat.le_succ _))
      change discJumpCost dt (γ.vel (gridSegIdx hdt γ hgrid ⟨r, _⟩))
        (γ.vel (gridSegIdx hdt γ hgrid ⟨r + 1, _⟩)) = _
      rw [hc1, hc2, ← γ.endVel_apply, discJumpCost_self]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub (gridJumpIdx_last_le hdt γ hgrid),
      ← gridJumpIdx_mul_dt γ hgrid (Fin.last γ.numJumps)]
    by_cases hv : γ.endVel = 0 <;>
      simp only [hv, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;> ring
  rw [Finset.sum_congr rfl fun i _ ↦ hseg i, Finset.sum_add_distrib, hlast]

/-- Exact formula for the action discrepancy $\overline{A}[\gamma] - \widetilde{A}[\gamma]$ on a
time-grid path. -/
theorem kineticAction_sub_discAction_eq {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (γ : KineticVelocityPath ℝ ((N_t : ℝ) * dt)) (hgrid : IsTimeGridPath dt γ) :
    kineticAction γ - discAction dt (toDiscVelocityPath hdt γ hgrid) =
      ∑ k : Fin γ.numJumps, dt * (if γ.vel k.castSucc ≠ 0 then 1 else 0) := by
  rw [kineticAction_real_apply, discAction_toDiscVelocityPath hdt γ hgrid,
    Fin.sum_univ_castSucc, ← γ.endVel_apply, γ.segDur_last]
  have hcast : ∑ k : Fin γ.numJumps,
        (if γ.vel k.castSucc ≠ 0 then (1 : ℝ) else 0) * γ.segDur k.castSucc =
      ∑ k : Fin γ.numJumps,
        (γ.jumpTime k.succ - γ.jumpTime k.castSucc) *
          (if γ.vel k.castSucc ≠ 0 then 1 else 0) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [γ.segDur_castSucc, mul_comm]
  rw [hcast, mul_comm ((N_t : ℝ) * dt - γ.jumpTime (Fin.last γ.numJumps))]
  have hsq : 1 / 2 * ∑ k : Fin γ.numJumps, (γ.vel k.succ) ^ 2 =
      ∑ k : Fin γ.numJumps, (γ.vel k.succ) ^ 2 / 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsub : (∑ k : Fin γ.numJumps,
        (γ.jumpTime k.succ - γ.jumpTime k.castSucc) * (if γ.vel k.castSucc ≠ 0 then 1 else 0)) -
      (∑ k : Fin γ.numJumps,
        (γ.jumpTime k.succ - γ.jumpTime k.castSucc - dt) *
          (if γ.vel k.castSucc ≠ 0 then 1 else 0)) =
      ∑ k : Fin γ.numJumps, dt * (if γ.vel k.castSucc ≠ 0 then 1 else 0) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- The discrete action never exceeds the continuous action on a time-grid path. -/
theorem discAction_le_kineticAction {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (γ : KineticVelocityPath ℝ ((N_t : ℝ) * dt)) (hgrid : IsTimeGridPath dt γ) :
    discAction dt (toDiscVelocityPath hdt γ hgrid) ≤ kineticAction γ := by
  have hnn : 0 ≤ kineticAction γ - discAction dt (toDiscVelocityPath hdt γ hgrid) := by
    rw [kineticAction_sub_discAction_eq hdt γ hgrid]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg hdt.le (by split_ifs <;> norm_num)
  linarith

/-- Discrepancy bound $|\overline{A}[\gamma] - \widetilde{A}[\gamma]| \le N_* \Delta t$ between the
continuous and discrete kinetic actions on a time-grid path. -/
theorem abs_kineticAction_sub_discAction_le {N_t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (γ : KineticVelocityPath ℝ ((N_t : ℝ) * dt)) (hgrid : IsTimeGridPath dt γ) :
    |kineticAction γ - discAction dt (toDiscVelocityPath hdt γ hgrid)| ≤
      (γ.numJumps : ℝ) * dt := by
  rw [abs_of_nonneg (sub_nonneg.mpr (discAction_le_kineticAction hdt γ hgrid)),
    kineticAction_sub_discAction_eq hdt γ hgrid]
  calc
    ∑ k : Fin γ.numJumps, dt * (if γ.vel k.castSucc ≠ 0 then (1 : ℝ) else 0)
        ≤ ∑ _k : Fin γ.numJumps, dt := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> linarith
    _ = (γ.numJumps : ℝ) * dt := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Counterexample refuting the literal printed jump-time formula on a two-jump time-grid path
(`N_t = 4`, `dt = 1`, `N_* = 2`, `s = ![0, 2, 3]`, `w = ![2, 0, 2]`): `discAction = 4`, whereas
the shifted-index expression evaluates to `2`. -/
theorem erratum_discrepancyDt_literal :
    ∃ (γ : KineticVelocityPath ℝ ((4 : ℕ) * (1 : ℝ))) (hgrid : IsTimeGridPath 1 γ),
      γ.numJumps = 2 ∧
        discAction 1 (toDiscVelocityPath one_pos γ hgrid) = 4 ∧
        (∑ k : Fin γ.numJumps, (γ.vel k.succ) ^ 2 / 2) +
            (∑ k : Fin (γ.numJumps - 1),
              (γ.jumpTime ⟨k.val + 1, by omega⟩ - γ.jumpTime ⟨k.val, by omega⟩ - 1) *
                (if γ.vel ⟨k.val + 1, by omega⟩ ≠ 0 then 1 else 0)) +
            max (((4 : ℕ) : ℝ) * 1 - γ.jumpTime (Fin.last γ.numJumps) - 1) 0 *
              (if γ.endVel ≠ 0 then 1 else 0) = 2 ∧
        discAction 1 (toDiscVelocityPath one_pos γ hgrid) ≠
          (∑ k : Fin γ.numJumps, (γ.vel k.succ) ^ 2 / 2) +
            (∑ k : Fin (γ.numJumps - 1),
              (γ.jumpTime ⟨k.val + 1, by omega⟩ - γ.jumpTime ⟨k.val, by omega⟩ - 1) *
                (if γ.vel ⟨k.val + 1, by omega⟩ ≠ 0 then 1 else 0)) +
            max (((4 : ℕ) : ℝ) * 1 - γ.jumpTime (Fin.last γ.numJumps) - 1) 0 *
              (if γ.endVel ≠ 0 then 1 else 0) := by
  let γ : KineticVelocityPath ℝ ((4 : ℕ) * (1 : ℝ)) :=
    { startPos := 0, numJumps := 2, jumpTime := ![0, 2, 3], vel := ![2, 0, 2]
      jumpTime_zero := rfl
      strictMono_jumpTime := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; norm_num
      jumpTime_last_le := by norm_num [Fin.last]
      vel_ne := fun k ↦ by fin_cases k <;> norm_num }
  have hgrid : IsTimeGridPath 1 γ := (isTimeGridPath_iff γ).mpr fun k ↦ by
    fin_cases k
    · exact ⟨0, by simp [γ]⟩
    · exact ⟨2, by simp [γ]⟩
    · exact ⟨3, by simp [γ]⟩
  have hact : discAction 1 (toDiscVelocityPath one_pos γ hgrid) = 4 := by
    rw [discAction_toDiscVelocityPath one_pos γ hgrid]; simp [γ, Fin.sum_univ_two, Fin.last]
    norm_num
  have hlit : (∑ k : Fin γ.numJumps, (γ.vel k.succ) ^ 2 / 2) +
      (∑ k : Fin (γ.numJumps - 1),
        (γ.jumpTime ⟨k.val + 1, by omega⟩ - γ.jumpTime ⟨k.val, by omega⟩ - 1) *
          (if γ.vel ⟨k.val + 1, by omega⟩ ≠ 0 then 1 else 0)) +
      max (((4 : ℕ) : ℝ) * 1 - γ.jumpTime (Fin.last γ.numJumps) - 1) 0 *
        (if γ.endVel ≠ 0 then 1 else 0) = 2 := by
    simp [γ, Fin.sum_univ_two, Fin.last]; norm_num
  exact ⟨γ, hgrid, rfl, hact, hlit, by rw [hact, hlit]; norm_num⟩

end DiscreteAction

section SemiDiscreteRepresentation

/-- Quadratic lower bound (`BddBelow`) for the one-step discrete representation objective. -/
theorem bddBelow_limitSemiTVPhi_step {dt dv M : ℝ} {L : NNReal} {φ_in : ℝ → ℝ → ℝ}
    (hdt : 0 ≤ dt) (hφ : IsKineticInitData φ_in M L) (n : ℕ) (j : ℤ) (x : ℝ) :
    BddBelow (Set.range fun k : ℤ ↦
      limitSemiTVPhi dt dv φ_in n k (x - dt * velNode dv k) +
        discJumpCost dt (velNode dv k) (velNode dv j)) := by
  have hreg := (limitSemiTV_isKineticInitData (dt := dt) (dv := dv) hdt hφ n).1
  refine bddBelow_of_quadratic_lower_bound (dv := dv) (C := -M) fun k ↦ ?_
  linarith [(abs_le.mp (hreg k (x - dt * velNode dv k))).1,
    discJumpCost_nonneg hdt (velNode dv k) (velNode dv j)]

/-- Minimizer attainment for the one-step discrete representation objective. -/
theorem exists_ciInf_eq_limitSemiTVPhi_step {dt dv M : ℝ} {L : NNReal} {φ_in : ℝ → ℝ → ℝ}
    (hdt : 0 ≤ dt) (hdv : 0 < dv) (hφ : IsKineticInitData φ_in M L) (n : ℕ) (j : ℤ) (x : ℝ) :
    ∃ k₀ : ℤ,
      (⨅ k : ℤ, (limitSemiTVPhi dt dv φ_in n k (x - dt * velNode dv k) +
          discJumpCost dt (velNode dv k) (velNode dv j))) =
        limitSemiTVPhi dt dv φ_in n k₀ (x - dt * velNode dv k₀) +
          discJumpCost dt (velNode dv k₀) (velNode dv j) := by
  have hreg := (limitSemiTV_isKineticInitData (dt := dt) (dv := dv) hdt hφ n).1
  refine exists_ciInf_eq_of_quadratic_lower_bound (C := -M) hdv.ne' fun k ↦ ?_
  linarith [(abs_le.mp (hreg k (x - dt * velNode dv k))).1,
    discJumpCost_nonneg hdt (velNode dv k) (velNode dv j)]

/-- One-step discrete representation formula: under `0 < dt`, `0 < dv`, `dt ≤ dv ^ 2 / 2`, and
`IsKineticInitData φ_in M L`, `limitSemiTVPhi` satisfies the dynamic programming step with
`discJumpCost`. -/
theorem limitSemiTVPhi_succ_eq_ciInf {dt dv M : ℝ} {L : NNReal} {φ_in : ℝ → ℝ → ℝ}
    (hdt : 0 < dt) (hdv : 0 < dv) (hstab : dt ≤ dv ^ 2 / 2) (hφ : IsKineticInitData φ_in M L)
    (n : ℕ) (j : ℤ) (x : ℝ) :
    limitSemiTVPhi dt dv φ_in (n + 1) j x =
      ⨅ k : ℤ, (limitSemiTVPhi dt dv φ_in n k (x - dt * velNode dv k) +
        discJumpCost dt (velNode dv k) (velNode dv j)) := by
  let f : ℤ → ℝ := fun k ↦ limitSemiTVPhi dt dv φ_in n k (x - dt * velNode dv k)
  let g : ℤ → ℝ := fun k ↦ f k + discJumpCost dt (velNode dv k) (velNode dv j)
  have hreg := (limitSemiTV_isKineticInitData (dt := dt) (dv := dv) hdt.le hφ n).1
  have hf_quad : ∀ k : ℤ, -M + (velNode dv k) ^ 2 / 2 ≤ f k := fun k ↦ by
    linarith [(abs_le.mp (hreg k (x - dt * velNode dv k))).1]
  have hbdd_f : BddBelow (Set.range f) := bddBelow_of_quadratic_lower_bound hf_quad
  have hbdd_g : BddBelow (Set.range g) := bddBelow_limitSemiTVPhi_step (dv := dv) hdt.le hφ n j x
  have hv_inj : ∀ k : ℤ, velNode dv j = velNode dv k ↔ j = k := fun k ↦ by
    simp only [velNode_apply, uniformGridNode_apply, mul_eq_mul_right_iff, hdv.ne', or_false,
      Int.cast_inj]
  simp only [limitSemiTVPhi_succ, limitSemiTVStepPhi_apply, semiTVCapM_apply,
    limitSemiTVMu_succ, limitSemiTVStepMu_apply, semiTVMin_apply]
  change min (f j + dt) ((velNode dv j) ^ 2 / 2 + ⨅ k : ℤ, f k) = ⨅ k : ℤ, g k
  by_cases hj : j = 0
  · subst hj
    have hg_eq : g = f := funext fun k ↦ by
      dsimp only [g]; rw [velNode_zero, discJumpCost_zero_right, add_zero]
    rw [hg_eq, velNode_zero, show (0 : ℝ) ^ 2 / 2 + ⨅ k : ℤ, f k = ⨅ k : ℤ, f k by ring]
    exact min_eq_right ((ciInf_le hbdd_f 0).trans (le_add_of_nonneg_right hdt.le))
  · have hvj_ne : velNode dv j ≠ 0 := by
      simp only [velNode_apply, uniformGridNode_apply, mul_ne_zero_iff]
      exact ⟨Int.cast_ne_zero.mpr hj, hdv.ne'⟩
    have hgj : g j = f j + dt := by dsimp only [g]; rw [discJumpCost_self_of_ne_zero dt hvj_ne]
    have hv_sq : dt ≤ (velNode dv j) ^ 2 / 2 := by
      have hr : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
      have hj_sq : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith [sq_abs (j : ℝ)]
      rw [show (velNode dv j) ^ 2 / 2 = (j : ℝ) ^ 2 * (dv ^ 2 / 2) by
        simp only [velNode_apply, uniformGridNode_apply]; ring]
      exact hstab.trans (le_mul_of_one_le_left (by positivity) hj_sq)
    refine le_antisymm (le_ciInf fun k ↦ ?_) (le_min ((ciInf_le hbdd_g j).trans_eq hgj) ?_)
    · by_cases hkj : k = j
      · subst hkj; rw [hgj]; exact min_le_left _ _
      · have hgk : g k = f k + (velNode dv j) ^ 2 / 2 := by
          dsimp only [g]; rw [discJumpCost_of_ne dt ((hv_inj k).not.mpr (Ne.symm hkj))]
        rw [hgk]; exact (min_le_right _ _).trans (by linarith [ciInf_le hbdd_f k])
    · obtain ⟨k₁, hk₁⟩ := exists_ciInf_eq_of_quadratic_lower_bound hdv.ne' hf_quad
      rw [hk₁]
      by_cases hk₁j : k₁ = j
      · subst hk₁j; exact ((ciInf_le hbdd_g k₁).trans_eq hgj).trans (by linarith)
      · have hgk₁ : g k₁ = f k₁ + (velNode dv j) ^ 2 / 2 := by
          dsimp only [g]; rw [discJumpCost_of_ne dt ((hv_inj k₁).not.mpr (Ne.symm hk₁j))]
        exact ((ciInf_le hbdd_g k₁).trans_eq hgk₁).trans_eq (by ring)

/-- Semi-discrete Hopf–Lax representation formula minimizing the initial datum plus `discAction`
over time-velocity grid paths ending at `(x, v_j)`. -/
def semiDiscHopfLax (dt dv : ℝ) (φ_in : ℝ → ℝ → ℝ) (N_t : ℕ) (j : ℤ) (x : ℝ) : ℝ :=
  sInf { c : ℝ | ∃ (y : ℝ) (k : Fin (N_t + 1) → ℤ),
    (DiscVelocityPath.ofGridSeq dv y k).endPos dt = x ∧
      k (Fin.last N_t) = j ∧
      c = φ_in y (velNode dv (k 0)) + discAction dt (DiscVelocityPath.ofGridSeq dv y k) }

lemma semiDiscHopfLax_def :
    semiDiscHopfLax = fun dt dv φ_in N_t j x ↦
      sInf { c : ℝ | ∃ (y : ℝ) (k : Fin (N_t + 1) → ℤ),
        (DiscVelocityPath.ofGridSeq dv y k).endPos dt = x ∧
          k (Fin.last N_t) = j ∧
          c = φ_in y (velNode dv (k 0)) +
            discAction dt (DiscVelocityPath.ofGridSeq dv y k) } := by rfl

@[simp, grind =] lemma semiDiscHopfLax_apply (dt dv : ℝ) (φ_in : ℝ → ℝ → ℝ)
    (N_t : ℕ) (j : ℤ) (x : ℝ) :
    semiDiscHopfLax dt dv φ_in N_t j x =
      sInf { c : ℝ | ∃ (y : ℝ) (k : Fin (N_t + 1) → ℤ),
        (DiscVelocityPath.ofGridSeq dv y k).endPos dt = x ∧
          k (Fin.last N_t) = j ∧
          c = φ_in y (velNode dv (k 0)) +
            discAction dt (DiscVelocityPath.ofGridSeq dv y k) } := by rfl

/-- Equivalence of `semiDiscHopfLax` with minimizing over `DiscVelocityPath N_t` paths satisfying
`IsVelGridPath dv`, `endPos dt = x`, and `endVel = velNode dv j`. -/
theorem semiDiscHopfLax_eq_sInf_velGridPath (dt dv : ℝ) (φ_in : ℝ → ℝ → ℝ)
    (N_t : ℕ) (j : ℤ) (x : ℝ) :
    semiDiscHopfLax dt dv φ_in N_t j x =
      sInf { c : ℝ | ∃ γ : DiscVelocityPath N_t,
        γ.IsVelGridPath dv ∧ γ.endPos dt = x ∧ γ.endVel = velNode dv j ∧
          c = φ_in γ.startPos γ.initVel + discAction dt γ } := by
  rw [semiDiscHopfLax_apply]; congr 1; ext c; constructor
  · rintro ⟨y, k, hx, hj, rfl⟩
    exact ⟨DiscVelocityPath.ofGridSeq dv y k, DiscVelocityPath.isVelGridPath_ofGridSeq dv y k,
      hx, by simp [hj], by simp⟩
  · rintro ⟨γ, hvel, hx, hv, rfl⟩
    rw [DiscVelocityPath.isVelGridPath_iff] at hvel
    let k : Fin (N_t + 1) → ℤ :=
      fun m ↦ if m = Fin.last N_t then j else Classical.choose (hvel m)
    have hγ : DiscVelocityPath.ofGridSeq dv γ.startPos k = γ := by
      ext m; · simp
      · simp only [DiscVelocityPath.ofGridSeq_vel, k]; split_ifs with hm
        · rw [hm, ← γ.endVel_apply, hv]
        · exact (Classical.choose_spec (hvel m)).symm
    have hk0 : velNode dv (k 0) = γ.initVel := by
      simpa using congrArg DiscVelocityPath.initVel hγ
    refine ⟨γ.startPos, k, hγ.symm ▸ hx, by simp [k], ?_⟩
    rw [hγ, hk0]

/-- Equivalence of `semiDiscHopfLax` with minimizing over time-velocity grid paths
`γ : KineticVelocityPath ℝ (N_t * dt)` satisfying `IsTimeVelGridPath dt dv`. -/
theorem semiDiscHopfLax_eq_sInf_timeVelGridPath {dt : ℝ} (hdt : 0 < dt) (dv : ℝ)
    (φ_in : ℝ → ℝ → ℝ) (N_t : ℕ) (j : ℤ) (x : ℝ) :
    semiDiscHopfLax dt dv φ_in N_t j x =
      sInf { c : ℝ | ∃ (γ : KineticVelocityPath ℝ ((N_t : ℝ) * dt))
          (h : IsTimeVelGridPath dt dv γ),
        γ.endPos = x ∧ γ.endVel = velNode dv j ∧
          c = φ_in γ.startPos γ.initVel +
            discAction dt (toDiscVelocityPath hdt γ h.isTimeGridPath) } := by
  rw [semiDiscHopfLax_eq_sInf_velGridPath]; congr 1; ext c; constructor
  · rintro ⟨δ, hvel, hx, hv, rfl⟩
    refine ⟨δ.toKineticVelocityPath hdt, δ.isTimeVelGridPath_toKineticVelocityPath hdt hvel,
      (δ.toKineticVelocityPath_endPos hdt).trans hx,
      (δ.toKineticVelocityPath_endVel hdt).trans hv, ?_⟩
    rw [δ.toDiscVelocityPath_toKineticVelocityPath hdt, δ.toKineticVelocityPath_startPos hdt,
      δ.toKineticVelocityPath_initVel hdt]
  · rintro ⟨γ, htv, hx, hv, rfl⟩
    refine ⟨toDiscVelocityPath hdt γ htv.isTimeGridPath,
      isVelGridPath_toDiscVelocityPath hdt htv,
      (toDiscVelocityPath_endPos hdt γ htv.isTimeGridPath).trans hx,
      (toDiscVelocityPath_endVel hdt γ htv.isTimeGridPath).trans hv, ?_⟩
    rw [toDiscVelocityPath_startPos hdt γ htv.isTimeGridPath,
      toDiscVelocityPath_initVel hdt γ htv.isTimeGridPath]

lemma semiDiscHopfLax_nonempty (dt dv : ℝ) (φ_in : ℝ → ℝ → ℝ) (N_t : ℕ) (j : ℤ) (x : ℝ) :
    { c : ℝ | ∃ (y : ℝ) (k : Fin (N_t + 1) → ℤ),
      (DiscVelocityPath.ofGridSeq dv y k).endPos dt = x ∧
        k (Fin.last N_t) = j ∧
        c = φ_in y (velNode dv (k 0)) +
          discAction dt (DiscVelocityPath.ofGridSeq dv y k) }.Nonempty :=
  let k : Fin (N_t + 1) → ℤ := fun _ ↦ j
  ⟨_, x - dt * ∑ m : Fin N_t, velNode dv (k m.castSucc), k, by simp, rfl, rfl⟩

private lemma vel_sq_le_init_add_discAction {dt : ℝ} (hdt : 0 ≤ dt) {N_t : ℕ}
    (γ : DiscVelocityPath N_t) (m : Fin (N_t + 1)) :
    (γ.vel m) ^ 2 / 2 ≤ γ.initVel ^ 2 / 2 + discAction dt γ := by
  have htel : ∀ q : ℕ, (hq : q ≤ N_t) →
      (γ.vel ⟨q, Nat.lt_succ_of_le hq⟩) ^ 2 / 2 - γ.initVel ^ 2 / 2 ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin N_t ↦ i.val < q),
          discJumpCost dt (γ.vel i.castSucc) (γ.vel i.succ) := fun q hq ↦ by
    induction q with
    | zero =>
      rw [show (⟨0, Nat.lt_succ_of_le hq⟩ : Fin (N_t + 1)) = 0 from rfl, ← γ.initVel_apply,
        sub_self, Finset.sum_eq_zero fun i hi ↦ absurd (Finset.mem_filter.mp hi).2 (by omega)]
    | succ u ihu =>
      let pu : Fin N_t := ⟨u, hq⟩
      have hflt : Finset.univ.filter (fun i : Fin N_t ↦ i.val < u + 1) =
          insert pu (Finset.univ.filter (fun i : Fin N_t ↦ i.val < u)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, pu]; omega
      have hnot : pu ∉ Finset.univ.filter (fun i : Fin N_t ↦ i.val < u) := by simp [pu]
      have hu_step : (γ.vel pu.succ) ^ 2 / 2 - (γ.vel pu.castSucc) ^ 2 / 2 ≤
          discJumpCost dt (γ.vel pu.castSucc) (γ.vel pu.succ) := by
        rw [discJumpCost_apply]; split_ifs with heq
        · rw [heq]; linarith
        · rw [heq]; linarith
        · linarith [sq_nonneg (γ.vel pu.castSucc)]
      rw [hflt, Finset.sum_insert hnot]
      have prev : (γ.vel pu.castSucc) ^ 2 / 2 - γ.initVel ^ 2 / 2 ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin N_t ↦ i.val < u),
            discJumpCost dt (γ.vel i.castSucc) (γ.vel i.succ) := ihu (Nat.le_of_lt hq)
      change (γ.vel pu.succ) ^ 2 / 2 - γ.initVel ^ 2 / 2 ≤ _; linarith
  have hm := htel m.val (Nat.le_of_lt_succ m.isLt)
  have hsub : ∑ i ∈ Finset.univ.filter (fun i : Fin N_t ↦ i.val < m.val),
        discJumpCost dt (γ.vel i.castSucc) (γ.vel i.succ) ≤ discAction dt γ := by
    rw [discAction_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ discJumpCost_nonneg hdt _ _
  linarith

/-- Lower bound (`BddBelow`) for the cost set of `semiDiscHopfLax`. -/
theorem semiDiscHopfLax_bddBelow {dt dv M : ℝ} (hdt : 0 ≤ dt) {φ_in : ℝ → ℝ → ℝ}
    (hφ : ∀ z w : ℝ, |φ_in z w - w ^ 2 / 2| ≤ M) (N_t : ℕ) (j : ℤ) (x : ℝ) :
    BddBelow { c : ℝ | ∃ (y : ℝ) (k : Fin (N_t + 1) → ℤ),
      (DiscVelocityPath.ofGridSeq dv y k).endPos dt = x ∧
        k (Fin.last N_t) = j ∧
        c = φ_in y (velNode dv (k 0)) + discAction dt (DiscVelocityPath.ofGridSeq dv y k) } := by
  refine ⟨-M + (velNode dv j) ^ 2 / 2, ?_⟩
  rintro _ ⟨y, k, _, hj, rfl⟩
  have h0 := (abs_le.mp (hφ y (velNode dv (k 0)))).1
  have hend := vel_sq_le_init_add_discAction hdt (DiscVelocityPath.ofGridSeq dv y k) (Fin.last N_t)
  simp only [DiscVelocityPath.ofGridSeq_vel, DiscVelocityPath.initVel_apply, hj] at hend
  linarith

/-- Attainment of the minimum in `semiDiscHopfLax` by a time-velocity grid path. -/
theorem exists_min_semiDiscHopfLax {dt dv M : ℝ} (hdt : 0 ≤ dt) (hdv : 0 < dv)
    {φ_in : ℝ → ℝ → ℝ} (hφ : ∀ z w : ℝ, |φ_in z w - w ^ 2 / 2| ≤ M)
    (N_t : ℕ) (j : ℤ) (x : ℝ) :
    ∃ (y : ℝ) (k : Fin (N_t + 1) → ℤ),
      (DiscVelocityPath.ofGridSeq dv y k).endPos dt = x ∧
        k (Fin.last N_t) = j ∧
        semiDiscHopfLax dt dv φ_in N_t j x =
          φ_in y (velNode dv (k 0)) + discAction dt (DiscVelocityPath.ofGridSeq dv y k) := by
  classical
  let yOf (k : Fin (N_t + 1) → ℤ) : ℝ := x - dt * ∑ m : Fin N_t, velNode dv (k m.castSucc)
  let cost (k : Fin (N_t + 1) → ℤ) : ℝ :=
    φ_in (yOf k) (velNode dv (k 0)) + discAction dt (DiscVelocityPath.ofGridSeq dv (yOf k) k)
  let k₀ : Fin (N_t + 1) → ℤ := fun _ ↦ j
  have hdv2 : 0 < dv ^ 2 := sq_pos_of_ne_zero hdv.ne'
  obtain ⟨N, hN⟩ := exists_nat_gt (max (|(j : ℝ)|) ((2 * (cost k₀ + M)) / dv ^ 2))
  let J : ℤ := N
  have hjJ : j ∈ Finset.Icc (-J) J := by
    have habs : |(j : ℝ)| < (J : ℝ) := lt_of_le_of_lt (le_max_left _ _) (by simpa [J] using hN)
    rw [abs_lt] at habs
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast habs.1.le, by exact_mod_cast habs.2.le⟩
  let box : Finset (Fin (N_t + 1) → ℤ) :=
    Fintype.piFinset fun m : Fin (N_t + 1) ↦
      if m = Fin.last N_t then ({j} : Finset ℤ) else Finset.Icc (-J) J
  have hk₀_mem : k₀ ∈ box := Fintype.mem_piFinset.mpr fun m ↦ by split_ifs <;> simp [k₀, hjJ]
  obtain ⟨k_min, hk_mem, hk_le⟩ := box.exists_min_image cost ⟨k₀, hk₀_mem⟩
  have hk_last : k_min (Fin.last N_t) = j := by
    simpa using (Fintype.mem_piFinset.mp hk_mem) (Fin.last N_t)
  have hy_end : ∀ k : Fin (N_t + 1) → ℤ,
      (DiscVelocityPath.ofGridSeq dv (yOf k) k).endPos dt = x := fun _ ↦ by simp [yOf]
  refine ⟨yOf k_min, k_min, hy_end k_min, hk_last, le_antisymm ?_ ?_⟩
  · rw [semiDiscHopfLax_apply]
    exact csInf_le (semiDiscHopfLax_bddBelow hdt hφ N_t j x)
      ⟨yOf k_min, k_min, hy_end k_min, hk_last, rfl⟩
  · rw [semiDiscHopfLax_apply]
    refine le_csInf (semiDiscHopfLax_nonempty dt dv φ_in N_t j x) ?_
    rintro _ ⟨y, k, hy, hj, rfl⟩
    have hy_eq : y = yOf k := by
      simp only [DiscVelocityPath.endPos_apply, DiscVelocityPath.ofGridSeq_startPos,
        DiscVelocityPath.ofGridSeq_vel] at hy
      dsimp only [yOf]; linarith
    rw [hy_eq]; change cost k_min ≤ cost k
    by_cases hk_box : k ∈ box
    · exact hk_le k hk_box
    · have hex : ∃ m : Fin (N_t + 1), (J : ℝ) < |(k m : ℝ)| := by
        rw [Fintype.mem_piFinset, not_forall] at hk_box
        obtain ⟨m, hm⟩ := hk_box
        by_cases hml : m = Fin.last N_t
        · simp [hml, hj] at hm
        · simp only [hml, ↓reduceIte, Finset.mem_Icc, not_and_or, not_le] at hm
          refine ⟨m, hm.elim (fun h ↦ ?_) (fun h ↦ ?_)⟩
          · exact lt_of_lt_of_le (by exact_mod_cast (by omega : J < -k m)) (neg_le_abs _)
          · exact lt_of_lt_of_le (by exact_mod_cast h) (le_abs_self _)
      obtain ⟨m, hm_gt⟩ := hex
      have hJ_nonneg : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg N
      have hJ_sq : (J : ℝ) ≤ (J : ℝ) ^ 2 := by
        rcases eq_or_lt_of_le hJ_nonneg with h0 | hpos
        · rw [← h0]; norm_num
        · have h0z : (0 : ℤ) < J := Int.cast_pos.mp hpos
          have h1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h0z
          nlinarith
      have hsq : (2 * (cost k₀ + M)) / dv ^ 2 < (k m : ℝ) ^ 2 := by
        have hlt1 : (2 * (cost k₀ + M)) / dv ^ 2 < (J : ℝ) :=
          lt_of_le_of_lt (le_max_right _ _) (by simpa [J] using hN)
        have hsq_lt : (J : ℝ) ^ 2 < |(k m : ℝ)| ^ 2 := by nlinarith [abs_nonneg (k m : ℝ)]
        rw [sq_abs] at hsq_lt; linarith
      have hmul : 2 * (cost k₀ + M) < (velNode dv (k m)) ^ 2 := by
        rw [show (velNode dv (k m)) ^ 2 = (k m : ℝ) ^ 2 * dv ^ 2 by
          simp only [velNode_apply, uniformGridNode_apply]; ring]
        exact (div_lt_iff₀ hdv2).mp hsq
      have hcost_lo : -M + (velNode dv (k m)) ^ 2 / 2 ≤ cost k := by
        have h0 := (abs_le.mp (hφ (yOf k) (velNode dv (k 0)))).1
        have hvm := vel_sq_le_init_add_discAction hdt (DiscVelocityPath.ofGridSeq dv (yOf k) k) m
        simp only [DiscVelocityPath.ofGridSeq_vel, DiscVelocityPath.initVel_apply] at hvm
        dsimp only [cost]; linarith
      exact (hk_le k₀ hk₀_mem).trans (by linarith)

theorem semiDiscHopfLax_zero (dt dv : ℝ) (φ_in : ℝ → ℝ → ℝ) (j : ℤ) (x : ℝ) :
    semiDiscHopfLax dt dv φ_in 0 j x = φ_in x (velNode dv j) := by
  have heq : { c : ℝ | ∃ (y : ℝ) (k : Fin 1 → ℤ),
      (DiscVelocityPath.ofGridSeq dv y k).endPos dt = x ∧
        k (Fin.last 0) = j ∧
        c = φ_in y (velNode dv (k 0)) + discAction dt (DiscVelocityPath.ofGridSeq dv y k) } =
      {φ_in x (velNode dv j)} := by
    ext c; simp only [Set.mem_ofPred, Set.mem_singleton_iff]; constructor
    · rintro ⟨y, k, hy, hj, rfl⟩
      have hy' : y = x := by simpa using hy
      have hk0 : k 0 = j := hj
      simp [hy', hk0]
    · rintro rfl; exact ⟨x, fun _ ↦ j, by simp, rfl, by simp⟩
  rw [semiDiscHopfLax_apply, heq, csInf_singleton]

/-- Semi-discrete Hopf–Lax representation theorem: under `0 < dt`, `0 < dv`, `dt ≤ dv ^ 2 / 2`,
and `IsKineticInitData φ_in M L`, the scheme `limitSemiTVPhi` equals `semiDiscHopfLax` for all
`N_t : ℕ`, `j : ℤ`, and `x : ℝ`. -/
theorem limitSemiTVPhi_eq_semiDiscHopfLax {dt dv M : ℝ} {L : NNReal} {φ_in : ℝ → ℝ → ℝ}
    (hdt : 0 < dt) (hdv : 0 < dv) (hstab : dt ≤ dv ^ 2 / 2) (hφ : IsKineticInitData φ_in M L)
    (N_t : ℕ) (j : ℤ) (x : ℝ) :
    limitSemiTVPhi dt dv φ_in N_t j x = semiDiscHopfLax dt dv φ_in N_t j x := by
  induction N_t generalizing j x with
  | zero => rw [limitSemiTVPhi_zero, semiTVInitPhi_apply, semiDiscHopfLax_zero]
  | succ n ih =>
    rw [limitSemiTVPhi_succ_eq_ciInf hdt hdv hstab hφ n j x]
    refine le_antisymm ?_ ?_
    · refine le_csInf (semiDiscHopfLax_nonempty dt dv φ_in (n + 1) j x) ?_
      rintro _ ⟨y, k, hx, hj, rfl⟩
      let k_init : Fin (n + 1) → ℤ := fun m ↦ k m.castSucc
      let j_prev : ℤ := k (Fin.last n).castSucc
      have hx_init : (DiscVelocityPath.ofGridSeq dv y k_init).endPos dt =
          x - dt * velNode dv j_prev := by
        simp only [DiscVelocityPath.endPos_apply, DiscVelocityPath.ofGridSeq_startPos,
          DiscVelocityPath.ofGridSeq_vel] at hx ⊢
        rw [Fin.sum_univ_castSucc] at hx
        change y + dt * ∑ m : Fin n, velNode dv (k m.castSucc.castSucc) = _; linarith
      have hact_split : discAction dt (DiscVelocityPath.ofGridSeq dv y k) =
          discAction dt (DiscVelocityPath.ofGridSeq dv y k_init) +
            discJumpCost dt (velNode dv j_prev) (velNode dv j) := by
        simp only [discAction_apply, DiscVelocityPath.ofGridSeq_vel]
        rw [Fin.sum_univ_castSucc, Fin.succ_last, hj]; rfl
      have hle_step := ciInf_le (bddBelow_limitSemiTVPhi_step (dv := dv) hdt.le hφ n j x) j_prev
      have hφ_bdd := ((isKineticInitData_iff ..).mp hφ).2.1
      have hle_init : semiDiscHopfLax dt dv φ_in n j_prev (x - dt * velNode dv j_prev) ≤
          φ_in y (velNode dv (k_init 0)) +
            discAction dt (DiscVelocityPath.ofGridSeq dv y k_init) :=
        csInf_le (semiDiscHopfLax_bddBelow hdt.le hφ_bdd n j_prev _)
          ⟨y, k_init, hx_init, rfl, rfl⟩
      rw [ih j_prev (x - dt * velNode dv j_prev)] at hle_step
      have hk0 : k_init 0 = k 0 := rfl
      rw [hk0] at hle_init
      linarith
    · have hφ_bdd := ((isKineticInitData_iff ..).mp hφ).2.1
      obtain ⟨j_prev, hj_prev⟩ := exists_ciInf_eq_limitSemiTVPhi_step hdt.le hdv hφ n j x
      rw [hj_prev, ih j_prev (x - dt * velNode dv j_prev)]
      obtain ⟨y, k_init, hx_init, hk_last, hmin⟩ :=
        exists_min_semiDiscHopfLax hdt.le hdv hφ_bdd n j_prev (x - dt * velNode dv j_prev)
      rw [hmin]
      let k : Fin (n + 2) → ℤ := Fin.snoc k_init j
      have hx_full : (DiscVelocityPath.ofGridSeq dv y k).endPos dt = x := by
        simp only [DiscVelocityPath.endPos_apply, DiscVelocityPath.ofGridSeq_startPos,
          DiscVelocityPath.ofGridSeq_vel] at hx_init ⊢
        rw [Fin.sum_univ_castSucc]
        have hsum_eq : (∑ m : Fin n, velNode dv (k m.castSucc.castSucc)) =
            ∑ m : Fin n, velNode dv (k_init m.castSucc) :=
          Finset.sum_congr rfl fun m _ ↦ by simp [k, Fin.snoc_castSucc]
        have hlast_eq : velNode dv (k (Fin.last n).castSucc) = velNode dv j_prev := by
          simp [k, Fin.snoc_castSucc, hk_last]
        rw [hsum_eq, hlast_eq]; linarith
      have hact_full : discAction dt (DiscVelocityPath.ofGridSeq dv y k) =
          discAction dt (DiscVelocityPath.ofGridSeq dv y k_init) +
            discJumpCost dt (velNode dv j_prev) (velNode dv j) := by
        simp only [discAction_apply, DiscVelocityPath.ofGridSeq_vel]
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hkm0 : k m.castSucc.castSucc = k_init m.castSucc := by simp [k]
          have hkm1 : k m.castSucc.succ = k_init m.succ := by
            simp only [k, ← Fin.castSucc_succ, Fin.snoc_castSucc]
          rw [hkm0, hkm1]
        · rw [Fin.succ_last]; simp [k, Fin.snoc_castSucc, Fin.snoc_last, hk_last]
      have hk0 : k 0 = k_init 0 := by simp [k]
      have hk_end : k (Fin.last (n + 1)) = j := by simp [k]
      refine (csInf_le (semiDiscHopfLax_bddBelow hdt.le hφ_bdd (n + 1) j x)
        ⟨y, k, hx_full, hk_end, rfl⟩).trans_eq ?_
      rw [hk0, hact_full]; ring

end SemiDiscreteRepresentation

end
end

end Papers.arxiv_2509_10323
