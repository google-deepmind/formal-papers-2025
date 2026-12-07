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
public import Papers.arxiv_2509_10323.DiscreteRepresentation
import Papers.arxiv_2509_10323.KineticPaths

/-!
# Viscosity Bridge, Time-Discrete Action Reduction, and Semi-Discrete Convergence

This module bridges the 1D continuous kinetic Hopf–Lax formula to the multidimensional viscosity
solution framework, establishes coercivity and boundedness from below for the time-discrete kinetic
Hopf–Lax problem together with the step-surfing and non-attainment erratum counterexample on
literal two-jump reduction, and proves the quantitative $O(\Delta t + \Delta v)$ convergence rate
of the semi-discrete limit scheme towards the Cauchy viscosity solution (`arXiv:2509.10323v1`,
Sections 4.2, 5.1, and 5.2).

## Main declarations

- **1D viscosity solution bridge**: `liftFin1Init`, `liftFin1Sol`, `IsKineticHJCauchySolution1D`,
  `kineticHopfLax_eq_fin1`, `isKineticHJCauchySolution1D_kineticHopfLax`,
  `eq_kineticHopfLax_of_isKineticHJCauchySolution1D`.
- **Time-discrete Hopf–Lax & step-surfing counterexample**: `timeDiscHopfLax`,
  `timeDiscHopfLax_bddBelow`, `erratum_actionReducDisc_stepSurfing`.
- **Semi-discrete convergence rate**: `continuous_uncurry_of_isKineticInitData_and_vel_lipschitz`,
  `kineticHopfLax_le_semiDiscHopfLax_add_two_dt`, `semiDiscHopfLax_le_kineticHopfLax_add`,
  `semiDiscConvConst`, `semiDiscConvConst_pos`, `abs_kineticHopfLax_sub_limitSemiTVPhi_le`,
  `abs_viscositySol_sub_limitSemiTVPhi_le`.

## Source correspondence

- `article_APNLHJ.tex`:
  - Section 4.2:
    `IsKineticHJCauchySolution1D`, `kineticHopfLax_eq_fin1`,
    `isKineticHJCauchySolution1D_kineticHopfLax`,
    `eq_kineticHopfLax_of_isKineticHJCauchySolution1D`.
  - Section 5.1:
    `timeDiscHopfLax`, `timeDiscHopfLax_bddBelow`, `erratum_actionReducDisc_stepSurfing`.
  - Section 5.2:
    `kineticHopfLax_le_semiDiscHopfLax_add_two_dt`, `semiDiscHopfLax_le_kineticHopfLax_add`,
    `abs_kineticHopfLax_sub_limitSemiTVPhi_le`, `abs_viscositySol_sub_limitSemiTVPhi_le`.

## Formalization Notes

- In Lemma 5.2, the paper claims that over real
  velocities $\mathbb{R}^{\llbracket 0, N_t \rrbracket}$ a minimizer exists, reduces to at most
  two jumps, and satisfies $|w^0|, |w^1| \le |v_j|$. Over ungridded real velocities with
  $0 < |w| < \sqrt{2 \Delta t}$, alternating jumps with $0$ ("step-surfing") strictly beat all
  paths with at most two jumps, and the upward jump of $A_w^v$ at $w = v$ breaks lower
  semicontinuity and minimizer attainment; both phenomena are proved in
  `erratum_actionReducDisc_stepSurfing`, while `kineticHopfLax_le_semiDiscHopfLax_add_two_dt` proves
  the exact $-2 \Delta t$ Step 1 lower bound directly on the velocity grid under
  $\Delta t \le \Delta v^2 / 2$.
-/

namespace Papers.arxiv_2509_10323

open NumericalAnalysis PDE

public section
noncomputable section

/-! ### Section 1: 1D Viscosity Solution Bridge and Kinetic Hopf–Lax Identification -/

/-- Lift a 1D initial datum `φ_in : ℝ → ℝ → ℝ` to `EuclideanSpace ℝ (Fin 1)`. -/
def liftFin1Init (φ_in : ℝ → ℝ → ℝ) :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun x v ↦ φ_in (PDE.realEquivFin1.symm x) (PDE.realEquivFin1.symm v)

lemma liftFin1Init_def (φ_in : ℝ → ℝ → ℝ) :
    liftFin1Init φ_in =
      fun x v ↦ φ_in (PDE.realEquivFin1.symm x) (PDE.realEquivFin1.symm v) := by
  rfl

@[simp, grind =] lemma liftFin1Init_apply (φ_in : ℝ → ℝ → ℝ)
    (x v : EuclideanSpace ℝ (Fin 1)) :
    liftFin1Init φ_in x v = φ_in (PDE.realEquivFin1.symm x) (PDE.realEquivFin1.symm v) := by
  rfl

/-- Lift a 1D space-time-velocity function `u : ℝ → ℝ → ℝ → ℝ` to `EuclideanSpace ℝ (Fin 1)`. -/
def liftFin1Sol (u : ℝ → ℝ → ℝ → ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun t x v ↦ u t (PDE.realEquivFin1.symm x) (PDE.realEquivFin1.symm v)

lemma liftFin1Sol_def (u : ℝ → ℝ → ℝ → ℝ) :
    liftFin1Sol u =
      fun t x v ↦ u t (PDE.realEquivFin1.symm x) (PDE.realEquivFin1.symm v) := by
  rfl

@[simp, grind =] lemma liftFin1Sol_apply (u : ℝ → ℝ → ℝ → ℝ) (t : ℝ)
    (x v : EuclideanSpace ℝ (Fin 1)) :
    liftFin1Sol u t x v = u t (PDE.realEquivFin1.symm x) (PDE.realEquivFin1.symm v) := by
  rfl

/-- Cauchy viscosity solution predicate for the 1D constrained nonlocal kinetic Hamilton–Jacobi
system with initial datum `φ_in : ℝ → ℝ → ℝ`. -/
def IsKineticHJCauchySolution1D (φ_in : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ) : Prop :=
  PDE.IsKineticHJCauchySolution (liftFin1Init φ_in) (liftFin1Sol u)

lemma isKineticHJCauchySolution1D_def (φ_in : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ) :
    IsKineticHJCauchySolution1D φ_in u =
      PDE.IsKineticHJCauchySolution (liftFin1Init φ_in) (liftFin1Sol u) := by
  rfl

@[simp, grind =] lemma isKineticHJCauchySolution1D_iff (φ_in : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ) :
    IsKineticHJCauchySolution1D φ_in u ↔
      PDE.IsKineticHJCauchySolution (liftFin1Init φ_in) (liftFin1Sol u) :=
  Iff.rfl

/-- Exact agreement between `PDE.kineticHopfLax` on `ℝ` and on `EuclideanSpace ℝ (Fin 1)` via
`PDE.realEquivFin1`. -/
theorem kineticHopfLax_eq_fin1 (φ_in : ℝ → ℝ → ℝ) (T x v : ℝ) :
    PDE.kineticHopfLax φ_in T x v =
      PDE.kineticHopfLax (liftFin1Init φ_in) T (PDE.realEquivFin1 x) (PDE.realEquivFin1 v) := by
  have heq_comp : (fun y w : ℝ ↦ liftFin1Init φ_in (PDE.realEquivFin1 y) (PDE.realEquivFin1 w)) =
      φ_in := by
    ext y w; simp [liftFin1Init_apply]
  rw [← PDE.kineticHopfLax_comp_linearIsometryEquiv PDE.realEquivFin1 (liftFin1Init φ_in) T x v,
    heq_comp]

private lemma continuous_uncurry_liftFin1Init {φ_in : ℝ → ℝ → ℝ}
    (hcont : Continuous (Function.uncurry φ_in)) :
    Continuous (Function.uncurry (liftFin1Init φ_in)) := by
  have heq : Function.uncurry (liftFin1Init φ_in) =
      fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        Function.uncurry φ_in (PDE.realEquivFin1.symm p.1, PDE.realEquivFin1.symm p.2) := by
    ext p; rfl
  rw [heq]
  exact hcont.comp ((PDE.realEquivFin1.symm.continuous.comp continuous_fst).prodMk
    (PDE.realEquivFin1.symm.continuous.comp continuous_snd))

private lemma bdd_liftFin1Init {φ_in : ℝ → ℝ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ x v : ℝ, |φ_in x v - v ^ 2 / 2| ≤ M) :
    ∃ M : ℝ, ∀ x v : EuclideanSpace ℝ (Fin 1), |liftFin1Init φ_in x v - ‖v‖ ^ 2 / 2| ≤ M := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨M, fun x v ↦ ?_⟩
  have hnorm : ‖v‖ ^ 2 = (PDE.realEquivFin1.symm v) ^ 2 := by
    rw [← PDE.realEquivFin1.symm.norm_map v, Real.norm_eq_abs, sq_abs]
  rw [liftFin1Init_apply, hnorm]
  exact hM _ _

/-- **1D Kinetic Hopf–Lax Viscosity Theorem**: for continuous initial data `φ_in : ℝ → ℝ → ℝ`
with `φ_in(x, v) - v ^ 2 / 2` uniformly bounded, `PDE.kineticHopfLax φ_in` is a Cauchy viscosity
solution (`IsKineticHJCauchySolution1D φ_in`). -/
theorem isKineticHJCauchySolution1D_kineticHopfLax {φ_in : ℝ → ℝ → ℝ}
    (hcont : Continuous (Function.uncurry φ_in))
    (hbdd : ∃ M : ℝ, ∀ x v : ℝ, |φ_in x v - v ^ 2 / 2| ≤ M) :
    IsKineticHJCauchySolution1D φ_in (PDE.kineticHopfLax φ_in) := by
  rw [isKineticHJCauchySolution1D_iff]
  have heq : liftFin1Sol (PDE.kineticHopfLax φ_in) = PDE.kineticHopfLax (liftFin1Init φ_in) := by
    ext t x v
    rw [liftFin1Sol_apply, kineticHopfLax_eq_fin1,
      PDE.realEquivFin1.apply_symm_apply, PDE.realEquivFin1.apply_symm_apply]
  rw [heq]
  exact PDE.bouin_calvez_grenier_nadin_hopfLax_viscosity
    (continuous_uncurry_liftFin1Init hcont) (bdd_liftFin1Init hbdd)

/-- **1D Cauchy Viscosity Uniqueness & Identification**: every 1D Cauchy viscosity solution `u`
for continuous quadratically-bounded initial data `φ_in` coincides for `t > 0` with
`PDE.kineticHopfLax φ_in`. -/
theorem eq_kineticHopfLax_of_isKineticHJCauchySolution1D {φ_in : ℝ → ℝ → ℝ}
    (hcont : Continuous (Function.uncurry φ_in))
    (hbdd : ∃ M : ℝ, ∀ x v : ℝ, |φ_in x v - v ^ 2 / 2| ≤ M)
    {u : ℝ → ℝ → ℝ → ℝ} (hu : IsKineticHJCauchySolution1D φ_in u)
    {t : ℝ} (ht : 0 < t) (x v : ℝ) :
    u t x v = PDE.kineticHopfLax φ_in t x v := by
  rw [isKineticHJCauchySolution1D_iff] at hu
  have heq := PDE.eq_kineticHopfLax_of_isKineticHJCauchySolution
    (continuous_uncurry_liftFin1Init hcont) (bdd_liftFin1Init hbdd) hu ht
    (PDE.realEquivFin1 x) (PDE.realEquivFin1 v)
  rw [liftFin1Sol_apply, PDE.realEquivFin1.symm_apply_apply,
    PDE.realEquivFin1.symm_apply_apply] at heq
  rw [heq, ← kineticHopfLax_eq_fin1 φ_in t x v]

/-! ### Section 2: Time-Discrete Action Minimization, Coercivity, and Step-Surfing Erratum -/

/-- Real-velocity time-discrete minimization problem on `ℝ × ℝ^{⟦0, N_t⟧}` at horizon
`N_t * dt`, spatial position `x`, and target velocity `v`. -/
def timeDiscHopfLax (dt : ℝ) (φ_in : ℝ → ℝ → ℝ) (N_t : ℕ) (v x : ℝ) : ℝ :=
  sInf { c : ℝ | ∃ γ : DiscVelocityPath N_t,
    γ.endPos dt = x ∧ γ.endVel = v ∧ c = φ_in γ.startPos γ.initVel + discAction dt γ }

lemma timeDiscHopfLax_def :
    timeDiscHopfLax = fun dt φ_in N_t v x ↦
      sInf { c : ℝ | ∃ γ : DiscVelocityPath N_t,
        γ.endPos dt = x ∧ γ.endVel = v ∧ c = φ_in γ.startPos γ.initVel + discAction dt γ } := by
  rfl

@[simp, grind =] lemma timeDiscHopfLax_apply (dt : ℝ) (φ_in : ℝ → ℝ → ℝ) (N_t : ℕ) (v x : ℝ) :
    timeDiscHopfLax dt φ_in N_t v x =
      sInf { c : ℝ | ∃ γ : DiscVelocityPath N_t,
        γ.endPos dt = x ∧ γ.endVel = v ∧ c = φ_in γ.startPos γ.initVel + discAction dt γ } := by
  rfl

lemma timeDiscHopfLax_nonempty (dt : ℝ) (φ_in : ℝ → ℝ → ℝ) (N_t : ℕ) (v x : ℝ) :
    { c : ℝ | ∃ γ : DiscVelocityPath N_t,
      γ.endPos dt = x ∧ γ.endVel = v ∧
        c = φ_in γ.startPos γ.initVel + discAction dt γ }.Nonempty :=
  ⟨_, DiscVelocityPath.const N_t (x - (N_t : ℝ) * dt * v) v,
    by rw [DiscVelocityPath.const_endPos]; ring, DiscVelocityPath.const_endVel _ _ _, rfl⟩

private lemma vel_sq_le_init_add_discAction_real {dt : ℝ} (hdt : 0 ≤ dt) {N_t : ℕ}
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
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
          pu]
        omega
      have hnot : pu ∉ Finset.univ.filter (fun i : Fin N_t ↦ i.val < u) := by simp [pu]
      have hu_step : (γ.vel pu.succ) ^ 2 / 2 - (γ.vel pu.castSucc) ^ 2 / 2 ≤
          discJumpCost dt (γ.vel pu.castSucc) (γ.vel pu.succ) := by
        rw [discJumpCost_apply]
        split_ifs with heq
        · rw [heq]; linarith
        · rw [heq]; linarith
        · linarith [sq_nonneg (γ.vel pu.castSucc)]
      rw [hflt, Finset.sum_insert hnot]
      have prev : (γ.vel pu.castSucc) ^ 2 / 2 - γ.initVel ^ 2 / 2 ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin N_t ↦ i.val < u),
            discJumpCost dt (γ.vel i.castSucc) (γ.vel i.succ) := ihu (Nat.le_of_lt hq)
      change (γ.vel pu.succ) ^ 2 / 2 - γ.initVel ^ 2 / 2 ≤ _
      linarith
  have hm := htel m.val (Nat.le_of_lt_succ m.isLt)
  have hsub : ∑ i ∈ Finset.univ.filter (fun i : Fin N_t ↦ i.val < m.val),
        discJumpCost dt (γ.vel i.castSucc) (γ.vel i.succ) ≤ discAction dt γ := by
    rw [discAction_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ discJumpCost_nonneg hdt _ _
  linarith

/-- Lower bound (`BddBelow`) for the cost set of `timeDiscHopfLax`. -/
theorem timeDiscHopfLax_bddBelow {dt M : ℝ} (hdt : 0 ≤ dt) {φ_in : ℝ → ℝ → ℝ}
    (hφ : ∀ z w : ℝ, |φ_in z w - w ^ 2 / 2| ≤ M) (N_t : ℕ) (v x : ℝ) :
    BddBelow { c : ℝ | ∃ γ : DiscVelocityPath N_t,
      γ.endPos dt = x ∧ γ.endVel = v ∧ c = φ_in γ.startPos γ.initVel + discAction dt γ } := by
  refine ⟨-M + v ^ 2 / 2, ?_⟩
  rintro _ ⟨γ, _, hv, rfl⟩
  have h0 := (abs_le.mp (hφ γ.startPos γ.initVel)).1
  have hend := vel_sq_le_init_add_discAction_real hdt γ (Fin.last N_t)
  rw [← γ.endVel_apply, hv] at hend
  linarith

private lemma quad_tent_one_ge {y w : ℝ} (h : y + w = 1) :
    1 / 2 ≤ w ^ 2 / 2 + 2 * min 1 |y| := by
  have hw : w = 1 - y := by linarith
  rw [hw]
  rcases le_or_gt 1 |y| with hbig | hsmall
  · rw [min_eq_left hbig]; linarith [sq_nonneg (1 - y)]
  · rw [min_eq_right hsmall.le]
    rcases le_or_gt 0 y with hnn | hneg
    · rw [abs_of_nonneg hnn]; nlinarith [sq_nonneg y]
    · have hgt : 1 < 1 - y := by linarith
      nlinarith [abs_nonneg y]

private lemma quad_tent_two_ge {y w0 w1 : ℝ} (h : y + w0 + w1 = 1) :
    1 / 4 ≤ w0 ^ 2 / 2 + w1 ^ 2 / 2 + 2 * min 1 |y| := by
  have hcs : (w0 + w1) ^ 2 / 4 ≤ w0 ^ 2 / 2 + w1 ^ 2 / 2 := by
    nlinarith [sq_nonneg (w0 - w1)]
  have hsum : w0 + w1 = 1 - y := by linarith
  rw [hsum] at hcs
  rcases le_or_gt 1 |y| with hbig | hsmall
  · rw [min_eq_left hbig]; linarith [sq_nonneg (1 - y)]
  · rw [min_eq_right hsmall.le]
    rcases le_or_gt 0 y with hnn | hneg
    · rw [abs_of_nonneg hnn]; nlinarith [sq_nonneg y]
    · have hgt : 1 < 1 - y := by linarith
      nlinarith [abs_nonneg y]

/-- **Step-Surfing and Non-Attainment Counterexample for Unconstrained Time-Discrete Action**:
Over real velocities `ℝ^{⟦0, N_t⟧}` without a velocity grid (`dt = 1`), two distinct phenomena
refute literal two-jump reduction and attainment:
1. **Step-surfing (`N_t = 6`, `x = 1`, `v = 0`, `φ_in(y, w) = w^2 / 2 + 2 * min 1 |y|`)**:
   the 6-jump alternating path `![0, 1/3, 0, 1/3, 0, 1/3, 0]` achieves cost `1 / 6`, strictly
   below the `≥ 1 / 4` cost of every path with at most two jumps and the `≥ 2` cost of every path
   satisfying `|w^k| ≤ |v| = 0`.
2. **Infimum non-attainment (`N_t = 1`, `x = 1 / 2`, `v = 1 / 2`,
   `φ_in(y, w) = w^2 / 2 + 2 * min 1 |y|`)**: `timeDiscHopfLax 1 φ_in 1 (1 / 2) (1 / 2) = 1 / 4`
   (approached as `w^0 → 1 / 2` with `w^0 ≠ 1 / 2`), whereas every path `γ : DiscVelocityPath 1`
   with `γ.endPos 1 = 1 / 2` and `γ.endVel = 1 / 2` has strictly larger cost `> 1 / 4` (paying
   `dt = 1 > (1 / 2)^2 / 2 = 1 / 8` if `w^0 = 1 / 2`, and `2 * min 1 |1 / 2 - w^0| > 0` on top of
   `1 / 4` if `w^0 ≠ 1 / 2`). -/
theorem erratum_actionReducDisc_stepSurfing :
    let φ_in : ℝ → ℝ → ℝ := fun y w ↦ w ^ 2 / 2 + 2 * min 1 |y|
    IsKineticInitData φ_in 2 2 ∧
      (∀ x : ℝ, LipschitzWith 0 (fun w ↦ φ_in x w - w ^ 2 / 2)) ∧
      Continuous (Function.uncurry φ_in) ∧
      timeDiscHopfLax 1 φ_in 6 0 1 ≤ 1 / 6 ∧
      (∀ δ : DiscVelocityPath 6,
        δ.endPos 1 = 1 → δ.endVel = 0 →
        (δ.toKineticVelocityPath one_pos).numJumps ≤ 2 →
          1 / 4 ≤ φ_in δ.startPos δ.initVel + discAction 1 δ) ∧
      (∀ δ : DiscVelocityPath 6,
        δ.endPos 1 = 1 → δ.endVel = 0 →
        (∀ k : Fin 7, |δ.vel k| ≤ |0|) →
          2 ≤ φ_in δ.startPos δ.initVel + discAction 1 δ) ∧
      timeDiscHopfLax 1 φ_in 1 (1 / 2) (1 / 2) = 1 / 4 ∧
      (∀ γ : DiscVelocityPath 1,
        γ.endPos 1 = 1 / 2 → γ.endVel = 1 / 2 →
          1 / 4 < φ_in γ.startPos γ.initVel + discAction 1 γ) := by
  intro φ_in
  have hkin : IsKineticInitData φ_in 2 2 := by
    rw [isKineticInitData_iff]
    refine ⟨by norm_num, fun y w ↦ ?_, fun w ↦ ?_⟩
    · rw [show φ_in y w - w ^ 2 / 2 = 2 * min 1 |y| by dsimp [φ_in]; ring,
        abs_of_nonneg (mul_nonneg zero_le_two (le_min zero_le_one (abs_nonneg y)))]
      linarith [min_le_left (1 : ℝ) |y|]
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x₁ x₂
      simp only [φ_in, Real.dist_eq, add_sub_cancel_left]
      have h1 := (abs_min_sub_min_le_max 1 |x₁| 1 |x₂|).trans (by
        simpa [sub_self, abs_zero] using abs_abs_sub_abs_le_abs_sub x₁ x₂)
      rw [← mul_sub, abs_mul, abs_of_pos zero_lt_two]
      push_cast; linarith
  have hkin_bdd := ((isKineticInitData_iff φ_in 2 2).mp hkin).2.1
  have hvlip : ∀ x : ℝ, LipschitzWith 0 (fun w ↦ φ_in x w - w ^ 2 / 2) := fun x ↦ by
    rw [show (fun w : ℝ ↦ φ_in x w - w ^ 2 / 2) = fun _ ↦ 2 * min 1 |x| by
      ext w; dsimp [φ_in]; ring]
    exact LipschitzWith.const _
  have hcont : Continuous (Function.uncurry φ_in) := by
    rw [show Function.uncurry φ_in = fun p : ℝ × ℝ ↦ p.2 ^ 2 / 2 + 2 * min 1 |p.1| from rfl]
    fun_prop
  let γ_surf : DiscVelocityPath 6 := ⟨0, ![0, 1 / 3, 0, 1 / 3, 0, 1 / 3, 0]⟩
  have hsurf_endPos : γ_surf.endPos 1 = 1 := by
    simp [DiscVelocityPath.endPos_apply, γ_surf, Fin.sum_univ_six]; norm_num
  have hsurf_endVel : γ_surf.endVel = 0 := by
    simp [DiscVelocityPath.endVel_apply, γ_surf, Fin.last]
  have hsurf_cost : φ_in γ_surf.startPos γ_surf.initVel + discAction 1 γ_surf = 1 / 6 := by
    simp [DiscVelocityPath.initVel_apply, discAction_apply, discJumpCost_apply, γ_surf, φ_in,
      Fin.sum_univ_six]
    norm_num
  have hle_16 : timeDiscHopfLax 1 φ_in 6 0 1 ≤ 1 / 6 :=
    (csInf_le (timeDiscHopfLax_bddBelow zero_le_one hkin_bdd 6 0 1)
      ⟨γ_surf, hsurf_endPos, hsurf_endVel, rfl⟩).trans_eq hsurf_cost
  have hnonatt_strict : ∀ γ : DiscVelocityPath 1,
      γ.endPos 1 = 1 / 2 → γ.endVel = 1 / 2 →
        1 / 4 < φ_in γ.startPos γ.initVel + discAction 1 γ := by
    intro γ hend hvel
    let w0 := γ.vel 0
    have hy : γ.startPos = 1 / 2 - w0 := by
      rw [DiscVelocityPath.endPos_apply, Fin.sum_univ_one] at hend
      change γ.startPos + 1 * w0 = 1 / 2 at hend; linarith
    have hi : γ.initVel = w0 := by rw [DiscVelocityPath.initVel_apply]
    have hact : discAction 1 γ = discJumpCost 1 w0 (1 / 2) := by
      rw [discAction_apply, Fin.sum_univ_one]
      have hs : (0 : Fin 1).succ = Fin.last 1 := rfl
      rw [hs, ← γ.endVel_apply, hvel]; rfl
    rw [hy, hi, hact, discJumpCost_apply]
    dsimp only [φ_in]
    by_cases hw0 : (1 / 2 : ℝ) = w0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw0 h, ← hw0]; norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw0]
      rcases le_or_gt 1 |1 / 2 - w0| with hbig | hsmall
      · rw [min_eq_left hbig]; nlinarith [sq_nonneg w0]
      · rw [min_eq_right hsmall.le]
        by_cases hlt : w0 < 1 / 2
        · rw [abs_of_pos (by linarith)]; nlinarith [sq_nonneg w0]
        · have hgt : 1 / 2 < w0 := lt_of_le_of_ne (not_lt.mp hlt) hw0
          have hw0_sq : (1 / 2 : ℝ) ^ 2 < w0 ^ 2 := by nlinarith
          linarith [abs_nonneg (1 / 2 - w0)]
  have hnonatt_val : timeDiscHopfLax 1 φ_in 1 (1 / 2) (1 / 2) = 1 / 4 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_csInf (timeDiscHopfLax_nonempty 1 φ_in 1 (1 / 2) (1 / 2))
        fun _ ⟨γ, hx, hv, hc⟩ ↦ hc ▸ (hnonatt_strict γ hx hv).le)
    let η := min (1 / 2) (ε / 4)
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hη_le1 : η ≤ 1 / 2 := min_le_left _ _
    have hη_le2 : η ≤ ε / 4 := min_le_right _ _
    let γ_ε : DiscVelocityPath 1 := ⟨η, ![1 / 2 - η, 1 / 2]⟩
    have hx_ε : γ_ε.endPos 1 = 1 / 2 := by simp [DiscVelocityPath.endPos_apply, γ_ε]
    have hv_ε : γ_ε.endVel = 1 / 2 := by simp [DiscVelocityPath.endVel_apply, γ_ε, Fin.last]
    have hle_ε := csInf_le (timeDiscHopfLax_bddBelow zero_le_one hkin_bdd 1 (1 / 2) (1 / 2))
      ⟨γ_ε, hx_ε, hv_ε, rfl⟩
    rw [← timeDiscHopfLax_apply] at hle_ε
    have hact_ε : discAction 1 γ_ε = 1 / 8 := by
      rw [discAction_apply, Fin.sum_univ_one]
      change discJumpCost 1 (1 / 2 - η) (1 / 2) = 1 / 8
      rw [discJumpCost_of_ne 1 (by linarith)]; norm_num
    have hinit_ε : φ_in γ_ε.startPos γ_ε.initVel ≤ 1 / 8 + ε := by
      rw [DiscVelocityPath.initVel_apply]
      dsimp only [φ_in, γ_ε, Matrix.cons_val_zero]
      rw [abs_of_pos hη_pos, min_eq_right (by linarith)]
      nlinarith
    linarith
  refine ⟨hkin, hvlip, hcont, hle_16, ?_, ?_, hnonatt_val, hnonatt_strict⟩
  · intro δ hend hvel hN
    let γc := δ.toKineticVelocityPath one_pos
    have hgrid := δ.isTimeGridPath_toKineticVelocityPath one_pos
    have hgrid_fn := (isTimeGridPath_iff γc).mp hgrid
    have hδ_eq : toDiscVelocityPath one_pos γc hgrid = δ :=
      δ.toDiscVelocityPath_toKineticVelocityPath one_pos
    have hc_end : γc.endPos = 1 := (δ.toKineticVelocityPath_endPos one_pos).trans hend
    have hc_vel : γc.endVel = 0 := (δ.toKineticVelocityPath_endVel one_pos).trans hvel
    have hc_start : γc.startPos = δ.startPos := δ.toKineticVelocityPath_startPos one_pos
    have hc_init : γc.initVel = δ.initVel := δ.toKineticVelocityPath_initVel one_pos
    have hact_eq : discAction 1 δ =
        (∑ k : Fin γc.numJumps, (γc.vel k.succ) ^ 2 / 2) +
          ∑ k : Fin γc.numJumps,
            (γc.jumpTime k.succ - γc.jumpTime k.castSucc - 1) *
              (if γc.vel k.castSucc ≠ 0 then 1 else 0) := by
      rw [← hδ_eq, discAction_toDiscVelocityPath one_pos γc hgrid, hc_vel]; simp
    have hdur_ge : ∀ k : Fin γc.numJumps,
        1 ≤ γc.jumpTime k.succ - γc.jumpTime k.castSucc :=
      fun k ↦ jumpTime_sub_ge_dt one_pos hgrid k
    have hN' : γc.numJumps ≤ 2 := hN
    have hcases : γc.numJumps = 0 ∨ γc.numJumps = 1 ∨ γc.numJumps = 2 := by omega
    rcases hcases with hnum | hnum | hnum
    · have h0_last : (0 : Fin (γc.numJumps + 1)) = Fin.last γc.numJumps := Fin.ext (by omega)
      have hv0 : γc.vel 0 = 0 := by rw [h0_last, ← γc.endVel_apply, hc_vel]
      have hend0 : γc.endPos = γc.startPos := by
        let e : Fin 1 ≃ Fin (γc.numJumps + 1) := finCongr (by omega)
        rw [kineticEndPos_real_apply, ← e.sum_comp, Fin.sum_univ_one]
        have he0 : e 0 = 0 := Fin.ext rfl
        rw [he0, hv0, zero_mul, add_zero]
      have hy1 : δ.startPos = 1 := by linarith [hc_end, hend0, hc_start]
      have hi0 : δ.initVel = 0 := by rw [← hc_init, KineticVelocityPath.initVel_apply, hv0]
      have hcost0 : φ_in δ.startPos δ.initVel = 2 := by rw [hy1, hi0]; norm_num [φ_in]
      linarith [discAction_nonneg zero_le_one δ]
    · let e1 : Fin 1 ≃ Fin γc.numJumps := finCongr hnum.symm
      let e2 : Fin 2 ≃ Fin (γc.numJumps + 1) := finCongr (by omega)
      let w0 := γc.vel (e2 0)
      let d0 := γc.segDur (e2 0)
      have hw1 : γc.vel (e2 1) = 0 := by
        have he21 : e2 1 = Fin.last γc.numJumps := Fin.ext (by simp [e2, hnum])
        rw [he21, ← γc.endVel_apply, hc_vel]
      have hd0_eq : d0 = γc.jumpTime (e1 0).succ - γc.jumpTime (e1 0).castSucc := by
        have he : e2 0 = (e1 0).castSucc := Fin.ext rfl
        dsimp only [d0]; rw [he, γc.segDur_castSucc]
      have hd0_ge : 1 ≤ d0 := hd0_eq ▸ hdur_ge (e1 0)
      have hdisp : δ.startPos + w0 * d0 = 1 := by
        have h := hc_end
        rw [kineticEndPos_real_apply, ← e2.sum_comp, Fin.sum_univ_two, hw1, zero_mul,
          add_zero, hc_start] at h
        exact h
      have hw0_ne : w0 ≠ 0 := by
        have hne := γc.vel_ne (e1 0)
        have hc0 : (e1 0).castSucc = e2 0 := Fin.ext rfl
        have hc1 : (e1 0).succ = e2 1 := Fin.ext (by simp [e1, e2])
        rw [hc0, hc1, hw1] at hne; exact hne
      have hact_ge : d0 - 1 ≤ discAction 1 δ := by
        rw [hact_eq, ← e1.sum_comp, ← e1.sum_comp, Fin.sum_univ_one, Fin.sum_univ_one]
        have hc0 : (e1 0).castSucc = e2 0 := Fin.ext rfl
        rw [← hd0_eq, hc0, ite_eq_left_iff.mpr fun h ↦ absurd hw0_ne h]
        linarith [sq_nonneg (γc.vel (e1 0).succ)]
      have hi_eq : δ.initVel = w0 := by
        rw [← hc_init, KineticVelocityPath.initVel_apply]; rfl
      rw [hi_eq]; dsimp only [φ_in]
      rcases le_or_gt 2 d0 with hd2 | hd2
      · have hmin_nn : 0 ≤ 2 * min 1 |δ.startPos| :=
          mul_nonneg zero_le_two (le_min zero_le_one (abs_nonneg _))
        linarith [sq_nonneg w0]
      · obtain ⟨m, hm⟩ := hgrid_fn (e1 0).succ
        have hd0_m : d0 = (m : ℝ) := by
          rw [hd0_eq, hm, mul_one]
          have hz : (e1 0).castSucc = 0 := Fin.ext rfl
          rw [hz, γc.jumpTime_zero, sub_zero]
        have hm1 : m = 1 := by
          have hlo_n : 1 ≤ m := by exact_mod_cast (hd0_m ▸ hd0_ge : (1 : ℝ) ≤ m)
          have hhi_n : m < 2 := by exact_mod_cast (hd0_m ▸ hd2 : (m : ℝ) < 2)
          omega
        have hd0_one : d0 = 1 := by rw [hd0_m, hm1, Nat.cast_one]
        have hy_w0 : δ.startPos + w0 = 1 := by rw [hd0_one, mul_one] at hdisp; exact hdisp
        linarith [quad_tent_one_ge hy_w0, discAction_nonneg zero_le_one δ]
    · let e2 : Fin 2 ≃ Fin γc.numJumps := finCongr hnum.symm
      let e3 : Fin 3 ≃ Fin (γc.numJumps + 1) := finCongr (by omega)
      let w0 := γc.vel (e3 0)
      let w1 := γc.vel (e3 1)
      let d0 := γc.segDur (e3 0)
      let d1 := γc.segDur (e3 1)
      have hw2 : γc.vel (e3 2) = 0 := by
        have he32 : e3 2 = Fin.last γc.numJumps := Fin.ext (by simp [e3, hnum])
        rw [he32, ← γc.endVel_apply, hc_vel]
      have hd0_eq : d0 = γc.jumpTime (e2 0).succ - γc.jumpTime (e2 0).castSucc := by
        have he : e3 0 = (e2 0).castSucc := Fin.ext rfl
        dsimp only [d0]; rw [he, γc.segDur_castSucc]
      have hd1_eq : d1 = γc.jumpTime (e2 1).succ - γc.jumpTime (e2 1).castSucc := by
        have he : e3 1 = (e2 1).castSucc := Fin.ext (by simp [e2, e3])
        dsimp only [d1]; rw [he, γc.segDur_castSucc]
      have hd0_ge : 1 ≤ d0 := hd0_eq ▸ hdur_ge (e2 0)
      have hd1_ge : 1 ≤ d1 := hd1_eq ▸ hdur_ge (e2 1)
      have hdisp : δ.startPos + (w0 * d0 + w1 * d1) = 1 := by
        have h := hc_end
        rw [kineticEndPos_real_apply, ← e3.sum_comp, Fin.sum_univ_three, hw2, zero_mul,
          add_zero, hc_start] at h
        linarith
      have hw1_ne : w1 ≠ 0 := by
        have hne := γc.vel_ne (e2 1)
        have hc1 : (e2 1).castSucc = e3 1 := Fin.ext (by simp [e2, e3])
        have hc2 : (e2 1).succ = e3 2 := Fin.ext (by simp [e2, e3])
        rw [hc1, hc2, hw2] at hne; exact hne
      have hact_ge :
          w1 ^ 2 / 2 + (d0 - 1) * (if w0 ≠ 0 then 1 else 0) + (d1 - 1) ≤ discAction 1 δ := by
        rw [hact_eq, ← e2.sum_comp, ← e2.sum_comp, Fin.sum_univ_two, Fin.sum_univ_two]
        have hs0 : (e2 0).succ = e3 1 := Fin.ext (by simp [e2, e3])
        have hs1 : (e2 1).succ = e3 2 := Fin.ext (by simp [e2, e3])
        have hc0 : (e2 0).castSucc = e3 0 := Fin.ext rfl
        have hc1 : (e2 1).castSucc = e3 1 := Fin.ext (by simp [e2, e3])
        rw [← hd0_eq, ← hd1_eq, hs0, hs1, hw2, hc0, hc1,
          ite_eq_left_iff.mpr fun h ↦ absurd hw1_ne h]
        change w1 ^ 2 / 2 + (d0 - 1) * (if w0 ≠ 0 then 1 else 0) + (d1 - 1) ≤
          w1 ^ 2 / 2 + 0 ^ 2 / 2 + (((d0 - 1) * if w0 ≠ 0 then 1 else 0) + (d1 - 1) * 1)
        linarith
      have hi_eq : δ.initVel = w0 := by
        rw [← hc_init, KineticVelocityPath.initVel_apply]; rfl
      rw [hi_eq]; dsimp only [φ_in]
      have hmin_nn : 0 ≤ 2 * min 1 |δ.startPos| :=
        mul_nonneg zero_le_two (le_min zero_le_one (abs_nonneg _))
      have hr0_nn : 0 ≤ (d0 - 1) * (if w0 ≠ 0 then (1 : ℝ) else 0) :=
        mul_nonneg (by linarith) (by split_ifs <;> norm_num)
      rcases le_or_gt 2 d1 with hd1_big | hd1_small
      · linarith [sq_nonneg w0, sq_nonneg w1]
      · obtain ⟨m1, hm1⟩ := hgrid_fn (e2 0).succ
        obtain ⟨m2, hm2⟩ := hgrid_fn (e2 1).succ
        have hc1_eq : (e2 1).castSucc = (e2 0).succ := Fin.ext (by simp [e2])
        have hd1_int : d1 = ((m2 : ℝ) - (m1 : ℝ)) := by
          rw [hd1_eq, hc1_eq, hm1, hm2]; ring
        have hd1_one : d1 = 1 := by
          have hlo_z : (1 : ℤ) ≤ (m2 : ℤ) - (m1 : ℤ) := by
            exact_mod_cast (hd1_int ▸ hd1_ge : (1 : ℝ) ≤ (m2 : ℝ) - (m1 : ℝ))
          have hhi_z : (m2 : ℤ) - (m1 : ℤ) < 2 := by
            exact_mod_cast (hd1_int ▸ hd1_small : (m2 : ℝ) - (m1 : ℝ) < 2)
          have heq_r : (m2 : ℝ) - (m1 : ℝ) = 1 := by exact_mod_cast (by omega : (m2 : ℤ) - m1 = 1)
          rw [hd1_int, heq_r]
        by_cases hw0_z : w0 = 0
        · have hy_w1 : δ.startPos + w1 = 1 := by
            rw [hw0_z, zero_mul, zero_add, hd1_one, mul_one] at hdisp; exact hdisp
          linarith [quad_tent_one_ge hy_w1, sq_nonneg w0]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw0_z h] at hact_ge
          rcases le_or_gt 2 d0 with hd0_big | hd0_small
          · linarith [sq_nonneg w0, sq_nonneg w1]
          · have hd0_int : d0 = (m1 : ℝ) := by
              have hz : (e2 0).castSucc = 0 := Fin.ext rfl
              rw [hd0_eq, hm1, hz, γc.jumpTime_zero]; ring
            have hm1_eq : m1 = 1 := by
              have hlo_n : 1 ≤ m1 := by exact_mod_cast (hd0_int ▸ hd0_ge : (1 : ℝ) ≤ m1)
              have hhi_n : m1 < 2 := by exact_mod_cast (hd0_int ▸ hd0_small : (m1 : ℝ) < 2)
              omega
            have hd0_one : d0 = 1 := by rw [hd0_int, hm1_eq, Nat.cast_one]
            have hsum_y : δ.startPos + w0 + w1 = 1 := by
              rw [hd0_one, hd1_one, mul_one, mul_one] at hdisp; linarith
            linarith [quad_tent_two_ge hsum_y]
  · intro δ hend _ hvel0
    have hall0 : ∀ k : Fin 7, δ.vel k = 0 := fun k ↦ abs_nonpos_iff.mp (by simpa using hvel0 k)
    have hy1 : δ.startPos = 1 := by simpa [DiscVelocityPath.endPos_apply, hall0] using hend
    have hi0 : δ.initVel = 0 := by rw [DiscVelocityPath.initVel_apply, hall0 0]
    have hcost : φ_in δ.startPos δ.initVel = 2 := by rw [hy1, hi0]; norm_num [φ_in]
    linarith [discAction_nonneg zero_le_one δ]

/-! ### Section 3: Quantitative $O(\Delta t + \Delta v)$ Semi-Discrete Convergence -/

private lemma abs_phi_in_sub_le {φ_in : ℝ → ℝ → ℝ} {M : ℝ} {L L_v : NNReal}
    (hφ : IsKineticInitData φ_in M L)
    (hvlip : ∀ x : ℝ, LipschitzWith L_v (fun v ↦ φ_in x v - v ^ 2 / 2))
    (x₁ x₂ v₁ v₂ : ℝ) :
    |φ_in x₁ v₁ - φ_in x₂ v₂| ≤
      (L : ℝ) * |x₁ - x₂| + ((L_v : ℝ) + (|v₁| + |v₂|) / 2) * |v₁ - v₂| := by
  let ψ : ℝ → ℝ → ℝ := fun x v ↦ φ_in x v - v ^ 2 / 2
  have hx_lip := (((isKineticInitData_iff φ_in M L).mp hφ).2.2 v₁).dist_le_mul x₁ x₂
  have hv_lip := (hvlip x₂).dist_le_mul v₁ v₂
  simp only [Real.dist_eq] at hx_lip hv_lip
  change |ψ x₁ v₁ - ψ x₂ v₁| ≤ (L : ℝ) * |x₁ - x₂| at hx_lip
  change |ψ x₂ v₁ - ψ x₂ v₂| ≤ (L_v : ℝ) * |v₁ - v₂| at hv_lip
  have hsq : |v₁ ^ 2 / 2 - v₂ ^ 2 / 2| ≤ ((|v₁| + |v₂|) / 2) * |v₁ - v₂| := by
    rw [show v₁ ^ 2 / 2 - v₂ ^ 2 / 2 = ((v₁ + v₂) / 2) * (v₁ - v₂) by ring, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    exact div_le_div_of_nonneg_right (abs_add_le v₁ v₂) zero_le_two
  have hdecomp : φ_in x₁ v₁ - φ_in x₂ v₂ =
      (ψ x₁ v₁ - ψ x₂ v₁) + (ψ x₂ v₁ - ψ x₂ v₂) + (v₁ ^ 2 / 2 - v₂ ^ 2 / 2) := by
    dsimp only [ψ]; ring
  rw [hdecomp]
  have htri1 := abs_add_le (ψ x₁ v₁ - ψ x₂ v₁ + (ψ x₂ v₁ - ψ x₂ v₂)) (v₁ ^ 2 / 2 - v₂ ^ 2 / 2)
  have htri2 := abs_add_le (ψ x₁ v₁ - ψ x₂ v₁) (ψ x₂ v₁ - ψ x₂ v₂)
  linarith

/-- Spatial and velocity Lipschitz regularity of the perturbation `φ_in(x, v) - v^2 / 2` implies
joint continuity of `Function.uncurry φ_in`. -/
theorem continuous_uncurry_of_isKineticInitData_and_vel_lipschitz {φ_in : ℝ → ℝ → ℝ} {M : ℝ}
    {L L_v : NNReal} (hφ : IsKineticInitData φ_in M L)
    (hvlip : ∀ x : ℝ, LipschitzWith L_v (fun v ↦ φ_in x v - v ^ 2 / 2)) :
    Continuous (Function.uncurry φ_in) := by
  let ψ : ℝ × ℝ → ℝ := fun p ↦ φ_in p.1 p.2 - p.2 ^ 2 / 2
  have hψ_lip : LipschitzWith (L + L_v) ψ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro p q
    have hx := (((isKineticInitData_iff φ_in M L).mp hφ).2.2 p.2).dist_le_mul p.1 q.1
    have hv := (hvlip q.1).dist_le_mul p.2 q.2
    simp only [Real.dist_eq] at hx hv ⊢
    have htri := abs_add_le (φ_in p.1 p.2 - p.2 ^ 2 / 2 - (φ_in q.1 p.2 - p.2 ^ 2 / 2))
      (φ_in q.1 p.2 - p.2 ^ 2 / 2 - (φ_in q.1 q.2 - q.2 ^ 2 / 2))
    rw [show ψ p - ψ q =
        (φ_in p.1 p.2 - p.2 ^ 2 / 2 - (φ_in q.1 p.2 - p.2 ^ 2 / 2)) +
          (φ_in q.1 p.2 - p.2 ^ 2 / 2 - (φ_in q.1 q.2 - q.2 ^ 2 / 2)) by dsimp [ψ]; ring]
    have hd1 : |p.1 - q.1| ≤ dist p q := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have hd2 : |p.2 - q.2| ≤ dist p q := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
    push_cast
    nlinarith [NNReal.coe_nonneg L, NNReal.coe_nonneg L_v]
  have hfun : Function.uncurry φ_in = fun p : ℝ × ℝ ↦ ψ p + p.2 ^ 2 / 2 := by
    ext ⟨x, v⟩; simp [ψ]
  rw [hfun]
  exact hψ_lip.continuous.add ((continuous_snd.pow 2).div_const 2)

/-- **Semi-Discrete Lower Error Bound**: under `0 < dt`, `0 < dv`, `dt ≤ dv ^ 2 / 2`,
and continuous quadratically-bounded initial data `φ_in`, the continuous kinetic Hopf–Lax value
at `(n * dt, x, v_j)` is bounded above by `semiDiscHopfLax dt dv φ_in n j x + 2 * dt`. -/
theorem kineticHopfLax_le_semiDiscHopfLax_add_two_dt {dt dv M : ℝ} (hdt : 0 < dt) (hdv : 0 < dv)
    (hstab : dt ≤ dv ^ 2 / 2) {φ_in : ℝ → ℝ → ℝ}
    (hcont : Continuous (Function.uncurry φ_in))
    (hφ : ∀ z w : ℝ, |φ_in z w - w ^ 2 / 2| ≤ M) (n : ℕ) (j : ℤ) (x : ℝ) :
    PDE.kineticHopfLax φ_in ((n : ℝ) * dt) x (velNode dv j) ≤
      semiDiscHopfLax dt dv φ_in n j x + 2 * dt := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [Nat.cast_zero, zero_mul, PDE.kineticHopfLax_zero, semiDiscHopfLax_zero]; linarith
  · have htn_pos : 0 < (n : ℝ) * dt := mul_pos (Nat.cast_pos.mpr hn_pos) hdt
    rw [← sub_le_iff_le_add, semiDiscHopfLax_apply]
    refine le_csInf (semiDiscHopfLax_nonempty dt dv φ_in n j x) ?_
    rintro _ ⟨y, k, hx, hj, rfl⟩
    rw [sub_le_iff_le_add]
    let δ := DiscVelocityPath.ofGridSeq dv y k
    let γ := δ.toKineticVelocityPath hdt
    have hgrid : IsTimeGridPath dt γ := δ.isTimeGridPath_toKineticVelocityPath hdt
    have htv : IsTimeVelGridPath dt dv γ :=
      δ.isTimeVelGridPath_toKineticVelocityPath hdt
        (DiscVelocityPath.isVelGridPath_ofGridSeq dv y k)
    have hδ_eq : toDiscVelocityPath hdt γ hgrid = δ :=
      δ.toDiscVelocityPath_toKineticVelocityPath hdt
    have hc_start : γ.startPos = y := by
      rw [δ.toKineticVelocityPath_startPos hdt, DiscVelocityPath.ofGridSeq_startPos]
    have hc_init : γ.initVel = velNode dv (k 0) := by
      rw [δ.toKineticVelocityPath_initVel hdt, DiscVelocityPath.ofGridSeq_initVel]
    have hc_endVel : γ.endVel = velNode dv j := by
      rw [δ.toKineticVelocityPath_endVel hdt, DiscVelocityPath.ofGridSeq_endVel, hj]
    have hc_endPos : γ.endPos = x := (δ.toKineticVelocityPath_endPos hdt).trans hx
    rcases Nat.eq_zero_or_pos γ.numJumps with hN | hN
    · have hdiff := abs_kineticAction_sub_discAction_le hdt γ hgrid
      rw [hN, Nat.cast_zero, zero_mul, hδ_eq] at hdiff
      have hact_le : PDE.kineticAction γ ≤ discAction dt δ := by linarith [(abs_le.mp hdiff).2]
      have hle := kineticHopfLax1D_le_of_path hφ hc_endPos hc_endVel
      rw [hc_start, hc_init] at hle
      linarith
    · classical
      obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      let midJump : Fin K → Fin γ.numJumps := fun i ↦ ⟨i.val + 1, by omega⟩
      let midSeg : Fin K → Fin (γ.numJumps + 1) := fun i ↦ ⟨i.val + 1, by omega⟩
      have hsum_all : ∀ g : Fin (γ.numJumps + 1) → ℝ,
          ∑ r : Fin (γ.numJumps + 1), g r =
            g 0 + (∑ i : Fin K, g (midSeg i)) + g (Fin.last γ.numJumps) := fun g ↦ by
        let e : Fin (K + 2) ≃ Fin (γ.numJumps + 1) := finCongr (by omega)
        rw [← e.sum_comp, Fin.sum_univ_succ, Fin.sum_univ_castSucc,
          show e 0 = 0 from rfl,
          show e (Fin.last K).succ = Fin.last γ.numJumps from Fin.ext (by simp [e])]
        have hmid_eq : ∑ i : Fin K, g (e i.castSucc.succ) = ∑ i : Fin K, g (midSeg i) :=
          Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [hmid_eq, add_assoc]
      let I := Finset.univ.filter fun i : Fin K ↦ γ.vel (midSeg i) ≠ 0
      let s0 := if γ.vel 0 ≠ 0 then γ.segDur 0 else 0
      let s1 := ∑ i ∈ I, γ.segDur (midSeg i)
      let d1 := ∑ i ∈ I, γ.vel (midSeg i) * γ.segDur (midSeg i)
      let w1 := d1 / s1
      let s2 := if velNode dv j ≠ 0 then γ.segDur (Fin.last γ.numJumps) else 0
      have hs0_nn : 0 ≤ s0 := by
        dsimp only [s0]; split_ifs
        · exact γ.segDur_nonneg 0
        · exact le_rfl
      have hs1_nn : 0 ≤ s1 := Finset.sum_nonneg fun i _ ↦ γ.segDur_nonneg (midSeg i)
      have hs2_nn : 0 ≤ s2 := by
        dsimp only [s2]; split_ifs
        · exact γ.segDur_nonneg _
        · exact le_rfl
      have hs_sum : s0 + s1 + s2 ≤ (n : ℝ) * dt := by
        have htr : s0 + s1 + s2 =
            ∑ r : Fin (γ.numJumps + 1),
              (if γ.vel r ≠ 0 then (1 : ℝ) else 0) * γ.segDur r := by
          rw [hsum_all]
          have hlast_vel : γ.vel (Fin.last γ.numJumps) = velNode dv j := by
            rw [← γ.endVel_apply, hc_endVel]
          simp only [s0, s1, s2, I, Finset.sum_filter, ite_mul, one_mul, zero_mul, hlast_vel]
        refine htr.le.trans ((Finset.sum_le_sum fun r _ ↦ ?_).trans_eq γ.sum_segDur)
        split_ifs <;> linarith [γ.segDur_nonneg r]
      have hdisp_mid : s1 * w1 = d1 := by
        by_cases hs1_z : s1 = 0
        · rw [hs1_z, zero_mul]
          symm
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hdi0 : γ.segDur (midSeg i) = 0 :=
            le_antisymm (hs1_z ▸ Finset.single_le_sum (fun r _ ↦ γ.segDur_nonneg (midSeg r)) hi)
              (γ.segDur_nonneg _)
          rw [hdi0, mul_zero]
        · exact mul_div_cancel₀ d1 hs1_z
      have hy_eq : x - (s0 * velNode dv (k 0) + s1 * w1 + s2 * velNode dv j) = y := by
        have hI : ∑ i : Fin K, γ.vel (midSeg i) * γ.segDur (midSeg i) = d1 := by
          simp only [d1, I, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : γ.vel (midSeg i) = 0 <;> simp [hi]
        have hmul : ∀ u d : ℝ, (if u ≠ 0 then d else 0) * u = u * d := fun u d ↦ by
          by_cases h : u = 0 <;> simp [h, mul_comm]
        have hv0_eq : γ.vel 0 = velNode dv (k 0) := by rw [← γ.initVel_apply, hc_init]
        have hlast_vel : γ.vel (Fin.last γ.numJumps) = velNode dv j := by
          rw [← γ.endVel_apply, hc_endVel]
        rw [← hc_endPos, kineticEndPos_real_apply, hsum_all, hI, hc_start, hv0_eq, hlast_vel,
          hdisp_mid]
        dsimp only [s0, s2]
        rw [hv0_eq, hmul, hmul]
        ring
      have hact_decomp : discAction dt δ =
          (γ.segDur 0 - dt) * (if γ.vel 0 ≠ 0 then 1 else 0) +
            (∑ i : Fin K, ((γ.vel (midSeg i)) ^ 2 / 2 +
              (γ.segDur (midSeg i) - dt) * (if γ.vel (midSeg i) ≠ 0 then 1 else 0))) +
            ((velNode dv j) ^ 2 / 2 + s2) := by
        rw [← hδ_eq, discAction_toDiscVelocityPath hdt γ hgrid, hc_endVel]
        let ej : Fin (K + 1) ≃ Fin γ.numJumps := finCongr hK.symm
        have hsq_split : (∑ m : Fin γ.numJumps, (γ.vel m.succ) ^ 2 / 2) =
            (∑ i : Fin K, (γ.vel (midSeg i)) ^ 2 / 2) + (velNode dv j) ^ 2 / 2 := by
          rw [← ej.sum_comp, Fin.sum_univ_castSucc]
          have hlast_eq : γ.vel (ej (Fin.last K)).succ = velNode dv j := by
            have hl : (ej (Fin.last K)).succ = Fin.last γ.numJumps :=
              Fin.ext (by simp [ej, hK])
            rw [hl, ← γ.endVel_apply, hc_endVel]
          rw [hlast_eq]; congr 1
        have hrun_split : (∑ m : Fin γ.numJumps,
              (γ.jumpTime m.succ - γ.jumpTime m.castSucc - dt) *
                (if γ.vel m.castSucc ≠ 0 then 1 else 0)) =
            (γ.segDur 0 - dt) * (if γ.vel 0 ≠ 0 then 1 else 0) +
              ∑ i : Fin K, (γ.segDur (midSeg i) - dt) *
                (if γ.vel (midSeg i) ≠ 0 then 1 else 0) := by
          rw [← ej.sum_comp, Fin.sum_univ_succ]
          have h0_eq : (ej 0).castSucc = 0 := Fin.ext rfl
          rw [← γ.segDur_castSucc (ej 0), h0_eq]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi_eq : (ej i.succ).castSucc = midSeg i := Fin.ext rfl
          rw [← γ.segDur_castSucc (ej i.succ), hi_eq]
        have hs2_eq : ((n : ℝ) * dt - γ.jumpTime (Fin.last γ.numJumps)) *
            (if velNode dv j ≠ 0 then 1 else 0) = s2 := by
          rw [← γ.segDur_last]; dsimp only [s2]; split_ifs <;> ring
        rw [hsq_split, hrun_split, hs2_eq, Finset.sum_add_distrib]
        ring
      have hseg0_ge : s0 - dt ≤ (γ.segDur 0 - dt) * (if γ.vel 0 ≠ 0 then 1 else 0) := by
        dsimp only [s0]; split_ifs <;> linarith
      have hmid_vel_ge : ∀ i ∈ I, dt ≤ (γ.vel (midSeg i)) ^ 2 / 2 := by
        intro i hi
        have hne : γ.vel (midSeg i) ≠ 0 := (Finset.mem_filter.mp hi).2
        obtain ⟨m, hm⟩ := ((isTimeVelGridPath_iff γ).mp htv).2 (midSeg i)
        rw [hm] at hne ⊢
        have hm_ne : m ≠ 0 := fun h0 ↦ hne (by rw [h0, velNode_zero])
        have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
          have hr : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
          nlinarith [sq_abs (m : ℝ)]
        rw [show (velNode dv m) ^ 2 / 2 = (m : ℝ) ^ 2 * (dv ^ 2 / 2) by
          simp only [velNode_apply, uniformGridNode_apply]; ring]
        exact hstab.trans (le_mul_of_one_le_left (by positivity) hm_sq)
      have hmid_dur_pos : ∀ i : Fin K, 0 < γ.segDur (midSeg i) := fun i ↦ by
        have hcs : midSeg i = (midJump i).castSucc := Fin.ext rfl
        rw [hcs, γ.segDur_castSucc]
        exact lt_of_lt_of_le hdt (jumpTime_sub_ge_dt hdt hgrid (midJump i))
      have hmid_ge : w1 ^ 2 / 2 + s1 - dt ≤
          ∑ i : Fin K, ((γ.vel (midSeg i)) ^ 2 / 2 +
            (γ.segDur (midSeg i) - dt) * (if γ.vel (midSeg i) ≠ 0 then 1 else 0)) := by
        have hflt_eq : (∑ i : Fin K, ((γ.vel (midSeg i)) ^ 2 / 2 +
              (γ.segDur (midSeg i) - dt) * (if γ.vel (midSeg i) ≠ 0 then 1 else 0))) =
            ∑ i ∈ I, ((γ.vel (midSeg i)) ^ 2 / 2 + γ.segDur (midSeg i) - dt) := by
          simp only [I, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : γ.vel (midSeg i) = 0
          · simp [hi]
          · simp [hi]; ring
        rw [hflt_eq]
        rcases I.eq_empty_or_nonempty with hI_emp | hI_ne
        · have hs1_z : s1 = 0 := by simp [s1, hI_emp]
          have hw1_z : w1 = 0 := by simp [w1, hs1_z]
          rw [hI_emp, Finset.sum_empty, hs1_z, hw1_z]; linarith
        · obtain ⟨i_max, hi_max_mem, hi_max_ge⟩ :=
            I.exists_max_image (fun i ↦ |γ.vel (midSeg i)|) hI_ne
          have hs1_pos : 0 < s1 := Finset.sum_pos (fun i _ ↦ hmid_dur_pos i) hI_ne
          have hw1_abs : |w1| ≤ |γ.vel (midSeg i_max)| := by
            dsimp only [w1]
            rw [abs_div, abs_of_pos hs1_pos, div_le_iff₀ hs1_pos]
            calc
              |d1| ≤ ∑ i ∈ I, |γ.vel (midSeg i) * γ.segDur (midSeg i)| :=
                Finset.abs_sum_le_sum_abs _ _
              _ = ∑ i ∈ I, |γ.vel (midSeg i)| * γ.segDur (midSeg i) :=
                Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_pos (hmid_dur_pos i)]
              _ ≤ ∑ i ∈ I, |γ.vel (midSeg i_max)| * γ.segDur (midSeg i) :=
                Finset.sum_le_sum fun i hi ↦
                  mul_le_mul_of_nonneg_right (hi_max_ge i hi) (hmid_dur_pos i).le
              _ = |γ.vel (midSeg i_max)| * s1 := by rw [← Finset.mul_sum]
          have hw1_sq : w1 ^ 2 / 2 ≤ (γ.vel (midSeg i_max)) ^ 2 / 2 := by
            have hsq : |w1| ^ 2 ≤ |γ.vel (midSeg i_max)| ^ 2 := by nlinarith [abs_nonneg w1]
            rw [sq_abs, sq_abs] at hsq; linarith
          have herase_ge : ∑ i ∈ I.erase i_max, γ.segDur (midSeg i) ≤
              ∑ i ∈ I.erase i_max,
                ((γ.vel (midSeg i)) ^ 2 / 2 + γ.segDur (midSeg i) - dt) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            linarith [hmid_vel_ge i (Finset.mem_of_mem_erase hi)]
          have hs1_split := Finset.add_sum_erase I (fun i ↦ γ.segDur (midSeg i)) hi_max_mem
          have hsum_split := Finset.add_sum_erase I
            (fun i ↦ (γ.vel (midSeg i)) ^ 2 / 2 + γ.segDur (midSeg i) - dt) hi_max_mem
          linarith
      have hcost_le :
          reducedThreeStageCost φ_in x (velNode dv j) s0 s1 s2 (velNode dv (k 0)) w1 ≤
            φ_in y (velNode dv (k 0)) + discAction dt δ + 2 * dt := by
        rw [reducedThreeStageCost_apply, hy_eq, hact_decomp]; linarith
      have hhl_le : PDE.kineticHopfLax φ_in ((n : ℝ) * dt) x (velNode dv j) ≤
          reducedThreeStageCost φ_in x (velNode dv j) s0 s1 s2 (velNode dv (k 0)) w1 := by
        rw [← sInf_reducedContActionSet_eq_kineticHopfLax hcont hφ htn_pos.le x (velNode dv j)]
        exact csInf_le (reducedContActionSet_bddBelow hφ htn_pos.le x (velNode dv j))
          ((mem_reducedContActionSet_iff _ _ _ _ _).mpr
            (Or.inr ⟨htn_pos, s0, s1, s2, velNode dv (k 0), w1,
              hs0_nn, hs1_nn, hs2_nn, hs_sum, rfl⟩))
      exact hhl_le.trans hcost_le

private def truncVelIdx (dv w : ℝ) : ℤ :=
  if 0 ≤ w then ⌊w / dv⌋ else -⌊(-w) / dv⌋

private lemma truncVelIdx_spec {dv : ℝ} (hdv : 0 < dv) (w : ℝ) :
    |velNode dv (truncVelIdx dv w) - w| ≤ dv ∧ |velNode dv (truncVelIdx dv w)| ≤ |w| := by
  dsimp only [truncVelIdx]
  split_ifs with hw
  · have hf_nn : 0 ≤ ⌊w / dv⌋ := Int.floor_nonneg.mpr (div_nonneg hw hdv.le)
    have hf_nn_r : (0 : ℝ) ≤ (⌊w / dv⌋ : ℝ) := by exact_mod_cast hf_nn
    have hlo : (⌊w / dv⌋ : ℝ) * dv ≤ w :=
      (mul_le_mul_of_nonneg_right (Int.floor_le (w / dv)) hdv.le).trans_eq
        (div_mul_cancel₀ w hdv.ne')
    have hhi : w < ((⌊w / dv⌋ : ℝ) + 1) * dv := by
      have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (w / dv)) hdv
      rwa [div_mul_cancel₀ w hdv.ne'] at this
    simp only [velNode_apply, uniformGridNode_apply]
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    rw [abs_of_nonneg (mul_nonneg hf_nn_r hdv.le), abs_of_nonneg hw]
    exact hlo
  · push Not at hw
    have hf_nn : 0 ≤ ⌊(-w) / dv⌋ := Int.floor_nonneg.mpr (div_nonneg (neg_pos.mpr hw).le hdv.le)
    have hf_nn_r : (0 : ℝ) ≤ (⌊(-w) / dv⌋ : ℝ) := by exact_mod_cast hf_nn
    have hlo : (⌊(-w) / dv⌋ : ℝ) * dv ≤ -w :=
      (mul_le_mul_of_nonneg_right (Int.floor_le ((-w) / dv)) hdv.le).trans_eq
        (div_mul_cancel₀ (-w) hdv.ne')
    have hhi : -w < ((⌊(-w) / dv⌋ : ℝ) + 1) * dv := by
      have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((-w) / dv)) hdv
      rwa [div_mul_cancel₀ (-w) hdv.ne'] at this
    simp only [velNode_apply, uniformGridNode_apply, Int.cast_neg, neg_mul]
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    rw [abs_neg, abs_of_nonneg (mul_nonneg hf_nn_r hdv.le), abs_of_neg hw]
    exact hlo

private lemma sum_fin_eq_sum_Ico_nat {n : ℕ} (f : Fin n → ℝ) (G : ℕ → ℝ)
    (h : ∀ r : Fin n, f r = G r.val) :
    ∑ r : Fin n, f r = ∑ r ∈ Finset.Ico 0 n, G r :=
  Finset.sum_bij (fun (r : Fin n) _ ↦ r.val)
    (fun r _ ↦ Finset.mem_Ico.mpr ⟨Nat.zero_le _, r.isLt⟩)
    (fun _ _ _ _ heq ↦ Fin.ext heq)
    (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩, Finset.mem_univ _, rfl⟩)
    (fun r _ ↦ h r)

private lemma discJumpCost_le_dt_add_sq {dt : ℝ} (hdt : 0 ≤ dt) (u v : ℝ) :
    discJumpCost dt u v ≤ dt + v ^ 2 / 2 := by
  rw [discJumpCost_apply]; split_ifs <;> linarith [sq_nonneg v]

private lemma discretize_three_durations {dt s0 s1 s2 : ℝ} (hdt : 0 < dt)
    (hs0 : 0 ≤ s0) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) {n : ℕ} (hn_pos : 1 ≤ n)
    (hsum : s0 + s1 + s2 ≤ (n : ℝ) * dt) :
    ∃ k0 k1 k2 : ℕ,
      1 ≤ k0 ∧ k0 + k1 + k2 ≤ n ∧
      ((k0 - 1 : ℕ) : ℝ) * dt ≤ s0 ∧ (k1 : ℝ) * dt ≤ s1 ∧ (k2 : ℝ) * dt ≤ s2 ∧
      |(k0 : ℝ) * dt - s0| ≤ dt ∧ |(k1 : ℝ) * dt - s1| ≤ 2 * dt ∧
      |(k2 : ℝ) * dt - s2| ≤ 2 * dt := by
  let m0 : ℕ := ⌊s0 / dt⌋₊
  let m1 : ℕ := ⌊s1 / dt⌋₊
  let m2 : ℕ := ⌊s2 / dt⌋₊
  have hm0_le : (m0 : ℝ) * dt ≤ s0 :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hs0 hdt.le)) hdt.le).trans_eq
      (div_mul_cancel₀ s0 hdt.ne')
  have hm0_gt : s0 < ((m0 : ℝ) + 1) * dt := by
    have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (s0 / dt)) hdt
    rwa [div_mul_cancel₀ s0 hdt.ne'] at this
  have hm1_le : (m1 : ℝ) * dt ≤ s1 :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hs1 hdt.le)) hdt.le).trans_eq
      (div_mul_cancel₀ s1 hdt.ne')
  have hm1_gt : s1 < ((m1 : ℝ) + 1) * dt := by
    have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (s1 / dt)) hdt
    rwa [div_mul_cancel₀ s1 hdt.ne'] at this
  have hm2_le : (m2 : ℝ) * dt ≤ s2 :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hs2 hdt.le)) hdt.le).trans_eq
      (div_mul_cancel₀ s2 hdt.ne')
  have hm2_gt : s2 < ((m2 : ℝ) + 1) * dt := by
    have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (s2 / dt)) hdt
    rwa [div_mul_cancel₀ s2 hdt.ne'] at this
  have hm_sum_le : m0 + m1 + m2 ≤ n := by
    have hr : (((m0 + m1 + m2 : ℕ) : ℝ) * dt) ≤ (n : ℝ) * dt := by push_cast; linarith
    exact Nat.cast_le.mp (le_of_mul_le_mul_right hr hdt)
  let k0 : ℕ := max 1 m0
  let k1 : ℕ := min (n - k0) m1
  let k2 : ℕ := min (n - k0 - k1) m2
  have hk0_b : m0 ≤ k0 ∧ k0 ≤ m0 + 1 := by omega
  have hk1_b : k1 ≤ m1 ∧ m1 ≤ k1 + 1 := by omega
  have hk2_b : k2 ≤ m2 ∧ m2 ≤ k2 + 1 := by omega
  refine ⟨k0, k1, k2, le_max_left 1 m0, by omega,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : k0 - 1 ≤ m0)) hdt.le).trans hm0_le,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk1_b.1) hdt.le).trans hm1_le,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk2_b.1) hdt.le).trans hm2_le, ?_, ?_, ?_⟩
  · have hlo : (m0 : ℝ) * dt ≤ (k0 : ℝ) * dt :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk0_b.1) hdt.le
    have hhi : (k0 : ℝ) * dt ≤ ((m0 : ℝ) + 1) * dt :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk0_b.2) hdt.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hc : (m1 : ℝ) ≤ (k1 : ℝ) + 1 := by exact_mod_cast hk1_b.2
    have hhi : s1 ≤ ((k1 : ℝ) + 2) * dt := by nlinarith
    have hlo : (k1 : ℝ) * dt ≤ s1 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk1_b.1) hdt.le).trans hm1_le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hc : (m2 : ℝ) ≤ (k2 : ℝ) + 1 := by exact_mod_cast hk2_b.2
    have hhi : s2 ≤ ((k2 : ℝ) + 2) * dt := by nlinarith
    have hlo : (k2 : ℝ) * dt ≤ s2 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk2_b.1) hdt.le).trans hm2_le
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private def blockIdxOf (n k0 k1 k2 : ℕ) (j0 j1 j : ℤ) (m : ℕ) : ℤ :=
  if m < k0 then j0
  else if m < k0 + k1 then j1
  else if m < n - k2 then 0
  else j

private def blockVelSeq (n k0 k1 k2 : ℕ) (j0 j1 j : ℤ) : Fin (n + 1) → ℤ :=
  fun r ↦ blockIdxOf n k0 k1 k2 j0 j1 j r.val

private lemma blockVelSeq_spec {dt dv y : ℝ} (hdt : 0 ≤ dt) {n k0 k1 k2 : ℕ}
    (hk0_pos : 1 ≤ k0) (hk_sum : k0 + k1 + k2 ≤ n) (j0 j1 j : ℤ) :
    let k := blockVelSeq n k0 k1 k2 j0 j1 j
    k 0 = j0 ∧
      k (Fin.last n) = j ∧
      (∑ r : Fin n, velNode dv (k r.castSucc)) =
        (k0 : ℝ) * velNode dv j0 + (k1 : ℝ) * velNode dv j1 + (k2 : ℝ) * velNode dv j ∧
      discAction dt (DiscVelocityPath.ofGridSeq dv y k) ≤
        (velNode dv j1) ^ 2 / 2 + (velNode dv j) ^ 2 / 2 +
          (((k0 - 1 : ℕ) : ℝ) + (k1 : ℝ) + (k2 : ℝ) + 1) * dt := by
  intro k
  let idx := blockIdxOf n k0 k1 k2 j0 j1 j
  have hk0_val : k 0 = j0 := by
    change idx 0 = j0
    dsimp only [idx, blockIdxOf]
    rw [ite_eq_left_iff.mpr (by omega)]
  have hklast_val : k (Fin.last n) = j := by
    change idx n = j
    dsimp only [idx, blockIdxOf]
    split_ifs <;> omega
  have hsum_vel : (∑ r : Fin n, velNode dv (k r.castSucc)) =
      (k0 : ℝ) * velNode dv j0 + (k1 : ℝ) * velNode dv j1 + (k2 : ℝ) * velNode dv j := by
    rw [sum_fin_eq_sum_Ico_nat (fun r ↦ velNode dv (k r.castSucc))
        (fun m ↦ velNode dv (idx m)) (fun _ ↦ rfl),
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le k0) (by omega : k0 ≤ n),
      ← Finset.sum_Ico_consecutive _ (by omega : k0 ≤ k0 + k1) (by omega : k0 + k1 ≤ n),
      ← Finset.sum_Ico_consecutive _ (by omega : k0 + k1 ≤ n - k2) (by omega : n - k2 ≤ n)]
    have hs0 : ∑ m ∈ Finset.Ico 0 k0, velNode dv (idx m) = (k0 : ℝ) * velNode dv j0 := by
      rw [Finset.sum_congr rfl fun m hm ↦ by
        have hmem := Finset.mem_Ico.mp hm
        have hi : idx m = j0 := by dsimp [idx, blockIdxOf]; split_ifs <;> omega
        rw [hi]]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hs1 : ∑ m ∈ Finset.Ico k0 (k0 + k1), velNode dv (idx m) =
        (k1 : ℝ) * velNode dv j1 := by
      rw [Finset.sum_congr rfl fun m hm ↦ by
        have hmem := Finset.mem_Ico.mp hm
        have hi : idx m = j1 := by dsimp [idx, blockIdxOf]; split_ifs <;> omega
        rw [hi]]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hsz : ∑ m ∈ Finset.Ico (k0 + k1) (n - k2), velNode dv (idx m) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmem := Finset.mem_Ico.mp hm
      have hi : idx m = 0 := by dsimp [idx, blockIdxOf]; split_ifs <;> omega
      rw [hi, velNode_zero]
    have hs2 : ∑ m ∈ Finset.Ico (n - k2) n, velNode dv (idx m) =
        (k2 : ℝ) * velNode dv j := by
      rw [Finset.sum_congr rfl fun m hm ↦ by
        have hmem := Finset.mem_Ico.mp hm
        have hi : idx m = j := by dsimp [idx, blockIdxOf]; split_ifs <;> omega
        rw [hi]]
      have hsub : n - (n - k2) = k2 := by omega
      simp [Finset.sum_const, hsub, nsmul_eq_mul]
    rw [hs0, hs1, hsz, hs2]; ring
  refine ⟨hk0_val, hklast_val, hsum_vel, ?_⟩
  let C : ℕ → ℝ := fun m ↦ discJumpCost dt (velNode dv (idx m)) (velNode dv (idx (m + 1)))
  rw [discAction_apply, sum_fin_eq_sum_Ico_nat
      (fun r ↦ discJumpCost dt ((DiscVelocityPath.ofGridSeq dv y k).vel r.castSucc)
        ((DiscVelocityPath.ofGridSeq dv y k).vel r.succ)) C (fun r ↦ by
        simp only [DiscVelocityPath.ofGridSeq_vel, C, k, blockVelSeq, idx, Fin.val_castSucc,
          Fin.val_succ]),
    ← Finset.sum_Ico_consecutive C (Nat.zero_le (k0 - 1)) (by omega : k0 - 1 ≤ n),
    ← Finset.sum_Ico_consecutive C (by omega : k0 - 1 ≤ k0 + k1 - 1)
      (by omega : k0 + k1 - 1 ≤ n),
    ← Finset.sum_Ico_consecutive C (by omega : k0 + k1 - 1 ≤ n - k2 - 1)
      (by omega : n - k2 - 1 ≤ n)]
  have hc0 : ∑ m ∈ Finset.Ico 0 (k0 - 1), C m ≤ ((k0 - 1 : ℕ) : ℝ) * dt := by
    refine (Finset.sum_le_card_nsmul _ _ dt fun m hm ↦ ?_).trans_eq (by simp [nsmul_eq_mul])
    have hmem := Finset.mem_Ico.mp hm
    have hm0' : idx m = j0 := by dsimp [idx, blockIdxOf]; split_ifs <;> omega
    have hm1' : idx (m + 1) = j0 := by dsimp [idx, blockIdxOf]; split_ifs <;> omega
    dsimp only [C]; rw [hm0', hm1', discJumpCost_self]; split_ifs <;> linarith
  have hc1 : ∑ m ∈ Finset.Ico (k0 - 1) (k0 + k1 - 1), C m ≤
      (velNode dv j1) ^ 2 / 2 + (k1 : ℝ) * dt := by
    rcases Nat.eq_zero_or_pos k1 with hk1_z | hk1_pos
    · have hemp : Finset.Ico (k0 - 1) (k0 + k1 - 1) = ∅ := by simp [hk1_z]
      rw [hemp, Finset.sum_empty, hk1_z, Nat.cast_zero, zero_mul, add_zero]
      positivity
    · rw [← Finset.sum_Ico_consecutive C (by omega : k0 - 1 ≤ k0)
        (by omega : k0 ≤ k0 + k1 - 1)]
      have hfirst : ∑ m ∈ Finset.Ico (k0 - 1) k0, C m ≤ dt + (velNode dv j1) ^ 2 / 2 := by
        have hcard : (Finset.Ico (k0 - 1) k0).card = 1 := by simp; omega
        refine (Finset.sum_le_card_nsmul _ _ (dt + (velNode dv j1) ^ 2 / 2) fun m hm ↦ ?_).trans_eq
          (by rw [hcard, one_smul])
        have hmem := Finset.mem_Ico.mp hm
        have hm1' : idx (m + 1) = j1 := by dsimp [idx, blockIdxOf]; split_ifs <;> omega
        dsimp only [C]; rw [hm1']
        exact discJumpCost_le_dt_add_sq hdt _ _
      have hrest : ∑ m ∈ Finset.Ico k0 (k0 + k1 - 1), C m ≤ ((k1 - 1 : ℕ) : ℝ) * dt := by
        have hcard : (Finset.Ico k0 (k0 + k1 - 1)).card = k1 - 1 := by simp; omega
        refine (Finset.sum_le_card_nsmul _ _ dt fun m hm ↦ ?_).trans_eq
          (by rw [hcard, nsmul_eq_mul])
        have hmem := Finset.mem_Ico.mp hm
        have hm0' : idx m = j1 := by dsimp [idx, blockIdxOf]; split_ifs <;> omega
        have hm1' : idx (m + 1) = j1 := by dsimp [idx, blockIdxOf]; split_ifs <;> omega
        dsimp only [C]; rw [hm0', hm1', discJumpCost_self]; split_ifs <;> linarith
      have hk1_cast : (1 : ℝ) + ((k1 - 1 : ℕ) : ℝ) = (k1 : ℝ) := by
        exact_mod_cast (by omega : 1 + (k1 - 1) = k1)
      have hsum_dt : dt + ((k1 - 1 : ℕ) : ℝ) * dt = (k1 : ℝ) * dt := by rw [← hk1_cast]; ring
      linarith
  have hcz : ∑ m ∈ Finset.Ico (k0 + k1 - 1) (n - k2 - 1), C m = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmem := Finset.mem_Ico.mp hm
    have hm1' : idx (m + 1) = 0 := by dsimp [idx, blockIdxOf]; split_ifs <;> omega
    dsimp only [C]; rw [hm1', velNode_zero, discJumpCost_zero_right]
  have hc2 : ∑ m ∈ Finset.Ico (n - k2 - 1) n, C m ≤
      (velNode dv j) ^ 2 / 2 + ((k2 : ℝ) + 1) * dt := by
    rw [← Finset.sum_Ico_consecutive C (by omega : n - k2 - 1 ≤ n - k2)
      (by omega : n - k2 ≤ n)]
    have hfirst : ∑ m ∈ Finset.Ico (n - k2 - 1) (n - k2), C m ≤ dt + (velNode dv j) ^ 2 / 2 := by
      have hcard : (Finset.Ico (n - k2 - 1) (n - k2)).card = 1 := by simp; omega
      refine (Finset.sum_le_card_nsmul _ _ (dt + (velNode dv j) ^ 2 / 2) fun m hm ↦ ?_).trans_eq
        (by rw [hcard, one_smul])
      have hmem := Finset.mem_Ico.mp hm
      have hm1' : idx (m + 1) = j := by dsimp [idx, blockIdxOf]; split_ifs <;> omega
      dsimp only [C]; rw [hm1']
      exact discJumpCost_le_dt_add_sq hdt _ _
    have hrest : ∑ m ∈ Finset.Ico (n - k2) n, C m ≤ (k2 : ℝ) * dt := by
      have hcard : (Finset.Ico (n - k2) n).card = k2 := by simp; omega
      refine (Finset.sum_le_card_nsmul _ _ dt fun m hm ↦ ?_).trans_eq
        (by rw [hcard, nsmul_eq_mul])
      have hmem := Finset.mem_Ico.mp hm
      have hm0' : idx m = j := by dsimp [idx, blockIdxOf]; split_ifs <;> omega
      have hm1' : idx (m + 1) = j := by dsimp [idx, blockIdxOf]; split_ifs <;> omega
      dsimp only [C]; rw [hm0', hm1', discJumpCost_self]; split_ifs <;> linarith
    linarith
  linarith

private lemma abs_neg_sum5_le (a b c d e : ℝ) :
    |-a - b - c - d - e| ≤ |a| + |b| + |c| + |d| + |e| := by
  rw [show -a - b - c - d - e = (-a + -b) + (-c + -d) + -e by ring]
  have t1 := abs_add_le ((-a + -b) + (-c + -d)) (-e)
  have t2 := abs_add_le (-a + -b) (-c + -d)
  have t3 := abs_add_le (-a) (-b)
  have t4 := abs_add_le (-c) (-d)
  simp only [abs_neg] at t1 t2 t3 t4; linarith

/-- **Semi-Discrete Upper Error Bound**: under `0 < dt`, `0 < dv`, `IsKineticInitData φ_in M L`,
and velocity Lipschitz regularity `L_v` of `φ_in(x, ·) - (·)^2 / 2`, for every `n ≥ 1` with
`n * dt ≤ T`, `semiDiscHopfLax dt dv φ_in n j x` exceeds
`PDE.kineticHopfLax φ_in (n * dt) x (velNode dv j)` by at most an explicit `O(dt + dv)` bound. -/
theorem semiDiscHopfLax_le_kineticHopfLax_add {dt dv M : ℝ} {L L_v : NNReal}
    (hdt : 0 < dt) (hdv : 0 < dv) {φ_in : ℝ → ℝ → ℝ}
    (hφ : IsKineticInitData φ_in M L)
    (hvlip : ∀ x : ℝ, LipschitzWith L_v (fun v ↦ φ_in x v - v ^ 2 / 2))
    (T : ℝ) {n : ℕ} (hn_pos : 1 ≤ n) (hn_le : (n : ℝ) * dt ≤ T) (j : ℤ) (x : ℝ) :
    let R := Real.sqrt (4 * M + (velNode dv j) ^ 2 + 2)
    semiDiscHopfLax dt dv φ_in n j x ≤
      PDE.kineticHopfLax φ_in ((n : ℝ) * dt) x (velNode dv j) +
        (5 * (L : ℝ) * R + 1) * dt + ((L : ℝ) * T + (L_v : ℝ) + R) * dv := by
  intro R
  have ⟨hM_pos, hφ_bdd, _⟩ := (isKineticInitData_iff φ_in M L).mp hφ
  have hcont := continuous_uncurry_of_isKineticInitData_and_vel_lipschitz hφ hvlip
  let tn := (n : ℝ) * dt
  let vj := velNode dv j
  have htn_pos : 0 < tn := mul_pos (Nat.cast_pos.mpr hn_pos) hdt
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have herr_nn : 0 ≤ (5 * (L : ℝ) * R + 1) * dt + ((L : ℝ) * T + (L_v : ℝ) + R) * dv := by
    have hT_nn : 0 ≤ T := htn_pos.le.trans hn_le
    positivity
  rcases exists_bounded_min_reducedContAction hcont hφ_bdd htn_pos.le x vj with
      ⟨hfree_eq, _⟩ | ⟨_, s0, s1, s2, w0, w1, hs0, hs1, hs2, hsum, hw0_le, hw1_le, h3_eq⟩
  · let k : Fin (n + 1) → ℤ := fun _ ↦ j
    let y0 := x - tn * vj
    have hpath_eq : DiscVelocityPath.ofGridSeq dv y0 k = DiscVelocityPath.const n y0 vj := by
      ext m <;> simp [k, vj]
    have hend : (DiscVelocityPath.ofGridSeq dv y0 k).endPos dt = x := by
      rw [hpath_eq, DiscVelocityPath.const_endPos]; dsimp [y0, tn]; ring
    have hact : discAction dt (DiscVelocityPath.ofGridSeq dv y0 k) =
        if vj ≠ 0 then tn else 0 := by
      rw [hpath_eq, discAction_const]
    have hle := csInf_le (semiDiscHopfLax_bddBelow hdt.le hφ_bdd n j x)
      ⟨y0, k, hend, rfl, rfl⟩
    rw [← semiDiscHopfLax_apply, hact] at hle
    rw [hfree_eq, reducedFreeTransportCost_apply]
    dsimp only [y0, vj, tn, k] at hle ⊢
    linarith
  · have hvj_le : |vj| ≤ R := by
      have hM : 0 ≤ M := hM_pos.le
      exact (Real.sqrt_sq_eq_abs vj).symm ▸ Real.sqrt_le_sqrt (by linarith)
    let j0 := truncVelIdx dv w0
    let j1 := truncVelIdx dv w1
    obtain ⟨hj0_err, hj0_abs⟩ := truncVelIdx_spec hdv w0
    obtain ⟨hj1_err, hj1_abs⟩ := truncVelIdx_spec hdv w1
    obtain ⟨k0, k1, k2, hk0_pos, hk_sum_le, hk0_sub_le, hk1_dt_le, hk2_dt_le,
      hk0_err, hk1_err, hk2_err⟩ :=
      discretize_three_durations hdt hs0 hs1 hs2 hn_pos hsum
    let k := blockVelSeq n k0 k1 k2 j0 j1 j
    let y_tilde := x - dt * ∑ r : Fin n, velNode dv (k r.castSucc)
    have hend : (DiscVelocityPath.ofGridSeq dv y_tilde k).endPos dt = x := by simp [y_tilde]
    obtain ⟨hk0_val, hklast_val, hsum_vel, hact_raw⟩ :=
      blockVelSeq_spec (dv := dv) (y := y_tilde) hdt.le hk0_pos hk_sum_le j0 j1 j
    have hj1_sq_le : (velNode dv j1) ^ 2 / 2 ≤ w1 ^ 2 / 2 := by
      have hsq : |velNode dv j1| ^ 2 ≤ |w1| ^ 2 := by nlinarith [abs_nonneg (velNode dv j1)]
      rw [sq_abs, sq_abs] at hsq; linarith
    have hact_le : discAction dt (DiscVelocityPath.ofGridSeq dv y_tilde k) ≤
        w1 ^ 2 / 2 + vj ^ 2 / 2 + s0 + s1 + s2 + dt := by
      have hdt_sum : (((k0 - 1 : ℕ) : ℝ) + (k1 : ℝ) + (k2 : ℝ) + 1) * dt =
          ((k0 - 1 : ℕ) : ℝ) * dt + (k1 : ℝ) * dt + (k2 : ℝ) * dt + dt := by ring
      rw [hdt_sum] at hact_raw; dsimp only [vj]; linarith
    let y_bar := x - (s0 * w0 + s1 * w1 + s2 * vj)
    have hy_diff : |y_tilde - y_bar| ≤ 5 * R * dt + T * dv := by
      have heq_y : y_tilde - y_bar =
          -(((k0 : ℝ) * dt - s0) * velNode dv j0) - s0 * (velNode dv j0 - w0) -
            ((k1 : ℝ) * dt - s1) * velNode dv j1 - s1 * (velNode dv j1 - w1) -
            ((k2 : ℝ) * dt - s2) * vj := by
        dsimp only [y_tilde, y_bar, vj]; rw [hsum_vel]; ring
      have hb0 : |((k0 : ℝ) * dt - s0) * velNode dv j0| ≤ R * dt := by
        rw [abs_mul, mul_comm R dt]
        exact mul_le_mul hk0_err (hj0_abs.trans hw0_le) (abs_nonneg _) hdt.le
      have hb0v : |s0 * (velNode dv j0 - w0)| ≤ s0 * dv := by
        rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul_of_nonneg_left hj0_err hs0
      have hb1 : |((k1 : ℝ) * dt - s1) * velNode dv j1| ≤ 2 * R * dt := by
        rw [abs_mul, show 2 * R * dt = (2 * dt) * R by ring]
        exact mul_le_mul hk1_err (hj1_abs.trans hw1_le) (abs_nonneg _) (by positivity)
      have hb1v : |s1 * (velNode dv j1 - w1)| ≤ s1 * dv := by
        rw [abs_mul, abs_of_nonneg hs1]; exact mul_le_mul_of_nonneg_left hj1_err hs1
      have hb2 : |((k2 : ℝ) * dt - s2) * vj| ≤ 2 * R * dt := by
        rw [abs_mul, show 2 * R * dt = (2 * dt) * R by ring]
        exact mul_le_mul hk2_err hvj_le (abs_nonneg _) (by positivity)
      have htri_y := heq_y ▸ abs_neg_sum5_le (((k0 : ℝ) * dt - s0) * velNode dv j0)
        (s0 * (velNode dv j0 - w0)) (((k1 : ℝ) * dt - s1) * velNode dv j1)
        (s1 * (velNode dv j1 - w1)) (((k2 : ℝ) * dt - s2) * vj)
      have hs01_T : (s0 + s1) * dv ≤ T * dv :=
        mul_le_mul_of_nonneg_right (by linarith) hdv.le
      linarith
    have hphi_diff : |φ_in y_tilde (velNode dv j0) - φ_in y_bar w0| ≤
        (L : ℝ) * (5 * R * dt + T * dv) + ((L_v : ℝ) + R) * dv := by
      have h1 := abs_phi_in_sub_le hφ hvlip y_tilde y_bar (velNode dv j0) w0
      have h2 : (L : ℝ) * |y_tilde - y_bar| ≤ (L : ℝ) * (5 * R * dt + T * dv) :=
        mul_le_mul_of_nonneg_left hy_diff (NNReal.coe_nonneg L)
      have h3 : ((L_v : ℝ) + (|velNode dv j0| + |w0|) / 2) * |velNode dv j0 - w0| ≤
          ((L_v : ℝ) + R) * dv := by
        refine mul_le_mul ?_ hj0_err (abs_nonneg _)
          (add_nonneg (NNReal.coe_nonneg L_v) hR_nn)
        linarith [hj0_abs.trans hw0_le, hw0_le]
      linarith
    have hsemi_le := csInf_le (semiDiscHopfLax_bddBelow hdt.le hφ_bdd n j x)
      ⟨y_tilde, k, hend, hklast_val, rfl⟩
    change k 0 = j0 at hk0_val
    rw [← semiDiscHopfLax_apply, hk0_val] at hsemi_le
    rw [h3_eq, reducedThreeStageCost_apply]
    have hphi_le := (abs_le.mp hphi_diff).2
    dsimp only [y_bar] at hphi_le
    linarith

/-- Explicit positive convergence constant $C(M, L, L_v, T, V)$ for the $O(\Delta t + \Delta v)$
error bound between the Cauchy viscosity solution and the semi-discrete limit scheme on velocity
ranges $|v_j| \le V$. -/
def semiDiscConvConst (M : ℝ) (L L_v : NNReal) (T V : ℝ) : ℝ :=
  let R := Real.sqrt (4 * max M 0 + V ^ 2 + 2)
  max (2 * max M 0) (max (5 * (L : ℝ) * R + 2) ((L : ℝ) * max T 0 + (L_v : ℝ) + R))

lemma semiDiscConvConst_def :
    semiDiscConvConst = fun (M : ℝ) (L L_v : NNReal) (T V : ℝ) ↦
      let R := Real.sqrt (4 * max M 0 + V ^ 2 + 2)
      max (2 * max M 0)
        (max (5 * (L : ℝ) * R + 2) ((L : ℝ) * max T 0 + (L_v : ℝ) + R)) := by
  rfl

@[simp, grind =] lemma semiDiscConvConst_apply (M : ℝ) (L L_v : NNReal) (T V : ℝ) :
    semiDiscConvConst M L L_v T V =
      let R := Real.sqrt (4 * max M 0 + V ^ 2 + 2)
      max (2 * max M 0)
        (max (5 * (L : ℝ) * R + 2) ((L : ℝ) * max T 0 + (L_v : ℝ) + R)) := by
  rfl

/-- Strict positivity of `semiDiscConvConst`. -/
theorem semiDiscConvConst_pos (M : ℝ) (L L_v : NNReal) (T V : ℝ) :
    0 < semiDiscConvConst M L L_v T V := by
  rw [semiDiscConvConst_apply]
  dsimp only
  have hnn : 0 ≤ 5 * (L : ℝ) * Real.sqrt (4 * max M 0 + V ^ 2 + 2) := by positivity
  exact lt_of_lt_of_le (by linarith : (0 : ℝ) < 5 * (L : ℝ) *
      Real.sqrt (4 * max M 0 + V ^ 2 + 2) + 2)
    ((le_max_left _ _).trans (le_max_right _ _))

/-- **Quantitative Semi-Discrete Hopf–Lax Error Estimate**: under `0 < dt`, `0 < dv`,
`dt ≤ dv ^ 2 / 2`, `IsKineticInitData φ_in M L`, and `L_v`-Lipschitz velocity regularity of
`φ_in(x, ·) - (·)^2 / 2`, for every `n : ℕ` with `n * dt ≤ T`, velocity bound `|v_j| ≤ V`, and
`x : ℝ`:
`|PDE.kineticHopfLax φ_in (timeNode dt n) x (velNode dv j) - limitSemiTVPhi dt dv φ_in n j x| ≤
  semiDiscConvConst M L L_v T V * (dt + dv)`. -/
theorem abs_kineticHopfLax_sub_limitSemiTVPhi_le {dt dv M T V : ℝ} {L L_v : NNReal}
    {φ_in : ℝ → ℝ → ℝ} (hdt : 0 < dt) (hdv : 0 < dv) (hstab : dt ≤ dv ^ 2 / 2)
    (hφ : IsKineticInitData φ_in M L)
    (hvlip : ∀ x : ℝ, LipschitzWith L_v (fun v ↦ φ_in x v - v ^ 2 / 2))
    {n : ℕ} (hn_le : (n : ℝ) * dt ≤ T) (j : ℤ) (hV : |velNode dv j| ≤ V) (x : ℝ) :
    |PDE.kineticHopfLax φ_in (timeNode dt n) x (velNode dv j) -
        limitSemiTVPhi dt dv φ_in n j x| ≤
      semiDiscConvConst M L L_v T V * (dt + dv) := by
  have ⟨hM_pos, hφ_bdd, _⟩ := (isKineticInitData_iff φ_in M L).mp hφ
  have hC_pos := semiDiscConvConst_pos M L L_v T V
  rw [timeNode_apply, uniformTimeNode_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [Nat.cast_zero, zero_mul, PDE.kineticHopfLax_zero, limitSemiTVPhi_zero,
      semiTVInitPhi_apply, sub_self, abs_zero]
    positivity
  · have htn_nn : 0 ≤ (n : ℝ) * dt := mul_nonneg (Nat.cast_nonneg n) hdt.le
    have hT_nn : 0 ≤ T := htn_nn.trans hn_le
    have hM_nn : 0 ≤ M := hM_pos.le
    have hvj_sq_le : (velNode dv j) ^ 2 ≤ V ^ 2 := by
      rw [← sq_abs (velNode dv j)]
      nlinarith [abs_nonneg (velNode dv j)]
    let R_V := Real.sqrt (4 * M + V ^ 2 + 2)
    let R := Real.sqrt (4 * M + (velNode dv j) ^ 2 + 2)
    have hR_le : R ≤ R_V := Real.sqrt_le_sqrt (by linarith)
    have hC_ge1 : 5 * (L : ℝ) * R_V + 2 ≤ semiDiscConvConst M L L_v T V := by
      rw [semiDiscConvConst_apply, max_eq_left hM_nn]
      exact (le_max_left _ _).trans (le_max_right _ _)
    have hC_ge2 : (L : ℝ) * T + (L_v : ℝ) + R_V ≤ semiDiscConvConst M L L_v T V := by
      rw [semiDiscConvConst_apply, max_eq_left hM_nn, max_eq_left hT_nn]
      exact (le_max_right _ _).trans (le_max_right _ _)
    have hcont := continuous_uncurry_of_isKineticInitData_and_vel_lipschitz hφ hvlip
    rw [limitSemiTVPhi_eq_semiDiscHopfLax hdt hdv hstab hφ n j x]
    have hstep1 := kineticHopfLax_le_semiDiscHopfLax_add_two_dt hdt hdv hstab hcont hφ_bdd n j x
    have hstep2 := semiDiscHopfLax_le_kineticHopfLax_add hdt hdv hφ hvlip T hn_pos hn_le j x
    dsimp only at hstep2
    have hLR : (L : ℝ) * R ≤ (L : ℝ) * R_V :=
      mul_le_mul_of_nonneg_left hR_le (NNReal.coe_nonneg L)
    have h2_le_C : 2 ≤ semiDiscConvConst M L L_v T V := by
      have : 0 ≤ 5 * (L : ℝ) * R_V := by positivity
      linarith
    rw [abs_le]
    constructor
    · have hdt_coef : (5 * (L : ℝ) * R + 1) * dt ≤ semiDiscConvConst M L L_v T V * dt :=
        mul_le_mul_of_nonneg_right (by linarith) hdt.le
      have hdv_coef : ((L : ℝ) * T + (L_v : ℝ) + R) * dv ≤ semiDiscConvConst M L L_v T V * dv :=
        mul_le_mul_of_nonneg_right (by linarith) hdv.le
      linarith
    · have h1_coef : 2 * dt ≤ semiDiscConvConst M L L_v T V * (dt + dv) := by
        have : 2 * dt ≤ semiDiscConvConst M L L_v T V * dt :=
          mul_le_mul_of_nonneg_right h2_le_C hdt.le
        linarith [mul_nonneg hC_pos.le hdv.le]
      linarith

/-- **Semi-Discrete Convergence Theorem**: for any 1D Cauchy viscosity
solution `φ` (`IsKineticHJCauchySolution1D φ_in φ`) with `IsKineticInitData φ_in M L` and
`L_v`-Lipschitz velocity perturbation `φ_in(x, ·) - (·)^2 / 2`, under `0 < dt`, `0 < dv`, and
`dt ≤ dv ^ 2 / 2`, for every `1 ≤ n` with `n * dt ≤ T`, velocity bound `|v_j| ≤ V`, and `x : ℝ`,
`|φ (timeNode dt n) x (velNode dv j) - limitSemiTVPhi dt dv φ_in n j x| ≤
  semiDiscConvConst M L L_v T V * (dt + dv)`. -/
theorem abs_viscositySol_sub_limitSemiTVPhi_le {dt dv M T V : ℝ} {L L_v : NNReal}
    {φ_in : ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ → ℝ}
    (hdt : 0 < dt) (hdv : 0 < dv) (hstab : dt ≤ dv ^ 2 / 2)
    (hφ : IsKineticInitData φ_in M L)
    (hvlip : ∀ x : ℝ, LipschitzWith L_v (fun v ↦ φ_in x v - v ^ 2 / 2))
    (hvisc : IsKineticHJCauchySolution1D φ_in φ)
    {n : ℕ} (hn_pos : 1 ≤ n) (hn_le : (n : ℝ) * dt ≤ T) (j : ℤ)
    (hV : |velNode dv j| ≤ V) (x : ℝ) :
    |φ (timeNode dt n) x (velNode dv j) - limitSemiTVPhi dt dv φ_in n j x| ≤
      semiDiscConvConst M L L_v T V * (dt + dv) := by
  have hcont := continuous_uncurry_of_isKineticInitData_and_vel_lipschitz hφ hvlip
  have hφ_bdd := ((isKineticInitData_iff φ_in M L).mp hφ).2.1
  have htn_pos : 0 < timeNode dt n := by
    rw [timeNode_apply, uniformTimeNode_apply]
    exact mul_pos (Nat.cast_pos.mpr hn_pos) hdt
  rw [eq_kineticHopfLax_of_isKineticHJCauchySolution1D hcont ⟨M, hφ_bdd⟩ hvisc htn_pos
    x (velNode dv j)]
  exact abs_kineticHopfLax_sub_limitSemiTVPhi_le hdt hdv hstab hφ hvlip hn_le j hV x

end
end

end Papers.arxiv_2509_10323

