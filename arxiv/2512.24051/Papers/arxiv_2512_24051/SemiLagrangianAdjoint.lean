module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Basti, Fabio Camilli, "$$L^p$$
   error estimates for numerical approximation of convex Hamilton–Jacobi equations",
   arXiv:2512.24051, https://arxiv.org/abs/2512.24051, DOI:
   https://doi.org/10.1007/s00211-026-01569-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24051.SemiLagrangianControl
public import Papers.arxiv_2512_24051.TransportDuality

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Adjoint Structure and $L^1$ / $L^p$ Error Estimates for the Semi-Lagrangian Scheme

Section 3.1 (lines 722–835) semi-Lagrangian nonlinear operator `slNonlinearOp`, piecewise
time-linear interpolant `slTimeInterp` (`\eqref{tim_inter_semilagr}`), forward conservative
transport-adjoint residual duality (`\eqref{HJ_pert}`–`\eqref{stima_1_semi}`), $L^1$ error rate
`O(\Delta t)` (Theorem 3.5, `\label{thm:stima_L1_semilag}`), and $L^p$ interpolation rate
`O(\Delta t^{1/2 + 1/(2p)})` (Corollary 3.6, `\label{cor:stima_Lp_semilag}`) for Alessio Basti
and Fabio Camilli, *"$L^p$ error estimates for numerical approximation of convex Hamilton–Jacobi
equations"* (`arXiv:2512.24051v2`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Semi-Lagrangian nonlinear operator and Bellman residual**: `slNonlinearOp`,
  `slNonlinearOp_def`, `slNonlinearOp_eq_sup_univ_of_superlinear`, `slNonlinearOp_eq_div_add_pot`,
  and `slValue_sub_div_add_slNonlinearOp_eq_zero`.
- **Piecewise time-linear interpolant (`\eqref{tim_inter_semilagr}`)**: `slTimeInterp`,
  `slTimeInterp_def`, `slTimeInterp_nat_mul`, `slTimeInterp_terminal`, `slTimeInterp_mem_Icc`,
  `isLatticePeriodic_slTimeInterp`, `lipschitzWith_slTimeInterp_space`,
  `isPeriodicSemiConcaveDiff_slTimeInterp`, `abs_slTimeInterp_sub_time_le`,
  `hasDerivAt_slTimeInterp_time`, and `deriv_slTimeInterp_time`.
- **Forward conservative transport-adjoint duality (`\eqref{stima_1_semi}`)**:
  `isPeriodicSemiConcaveDiff_of_isBackwardSeparableHJSolution`,
  `ae_neg_deriv_add_hamiltonian_eq_pot_of_isBackwardSeparableHJSolution`, and
  `slTimeInterp_forwardTransportDuality_l1_le`.
- **Theorem 3.5 and Corollary 3.6**: `thm_stima_L1_semilag`, `thm_stima_L1_semilag_eLpNorm`, and
  `cor_stima_Lp_semilag`.

## Source correspondence

- `error_et_adjoint_6.tex` (`arXiv:2512.24051v2`), lines 722–835:
  - Theorem 3.5 (`\label{thm:stima_L1_semilag}`, lines 723–728): `thm_stima_L1_semilag` and
    `thm_stima_L1_semilag_eLpNorm`.
  - Nonlinear operator `F[u_{n+1}^{\Delta t}]`, time-linear interpolant
    `\eqref{tim_inter_semilagr}`, and forward adjoint duality
    `\eqref{HJ_pert}`–`\eqref{stima_1_semi}` (lines 732–770): `slNonlinearOp`,
    `slValue_sub_div_add_slNonlinearOp_eq_zero`, `slTimeInterp`, `deriv_slTimeInterp_time`, and
    `slTimeInterp_forwardTransportDuality_l1_le`.
  - Corollary 3.6 (`\label{cor:stima_Lp_semilag}`, lines 829–835): `cor_stima_Lp_semilag`.

## Formalization notes

Theorem 3.5 (`thm_stima_L1_semilag`) and Corollary 3.6 (`cor_stima_Lp_semilag`) hold as stated
under `(H1)`–`(H2)`, `(V1)`, and `(G1)` alone. Note that in the paper's proof of Theorem 3.5
(lines 784–825), equations `\eqref{stima_1c_semilag}`–`\eqref{stima_2_semilag}` invoke
Lemma 3.1(iii) and Lemma 3.3(iii)–(iv) (which require semiconcavity of `V` and strict convexity
of `H₀`; see `Papers/arxiv-2512.24051/Errata.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_24051

open Filter Finset MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Semi-Lagrangian Nonlinear Operator and Bellman Residual Identity -/

section NonlinearOperator

variable {d : ℕ}

/-- Semi-Lagrangian nonlinear Bellman operator `F[v](x)` from Section 3.1 (line 738):
`F[v](x) = sup_{α ∈ lagrangianDom H₀} (-(v(x - dt • α) - v x) / dt - lagrangianOf H₀ α)`. -/
def slNonlinearOp (H₀ : EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {r : ℝ | ∃ α ∈ lagrangianDom H₀,
    r = -(v (x - dt • α) - v x) / dt - lagrangianOf H₀ α}

lemma slNonlinearOp_def (H₀ : EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    slNonlinearOp H₀ dt v x =
      sSup {r : ℝ | ∃ α ∈ lagrangianDom H₀,
        r = -(v (x - dt • α) - v x) / dt - lagrangianOf H₀ α} := by
  rw [slNonlinearOp]

/-- When `lagrangianDom H₀ = Set.univ` (superlinear `H₀`), `slNonlinearOp` coincides with the
unconstrained supremum over all `α : EuclideanSpace ℝ (Fin d)`. -/
theorem slNonlinearOp_eq_sup_univ_of_superlinear {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hdom : lagrangianDom H₀ = Set.univ) (dt : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    slNonlinearOp H₀ dt v x =
      sSup {r : ℝ | ∃ α : EuclideanSpace ℝ (Fin d),
        r = -(v (x - dt • α) - v x) / dt - lagrangianOf H₀ α} := by
  simp only [slNonlinearOp_def, hdom, mem_univ, true_and]

/-- Exact algebraic relation between `slNonlinearOp H₀ dt v` and `slStep H₀ V dt v` for any
continuous bounded-below `v` and `0 < dt`. -/
theorem slNonlinearOp_eq_div_add_pot {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀_conv : ConvexOn ℝ Set.univ H₀) (V v : EuclideanSpace ℝ (Fin d) → ℝ)
    (hv_cont : Continuous v) (hv_bdd : BddBelow (Set.range v))
    {dt : ℝ} (hdt : 0 < dt) (x : EuclideanSpace ℝ (Fin d)) :
    slNonlinearOp H₀ dt v x = (v x - slStep H₀ V dt v x) / dt + V x := by
  obtain ⟨α₀, hα₀, hstep_eq⟩ := exists_slStep_min_of_continuous hH₀_conv V v hv_cont hv_bdd hdt x
  obtain ⟨mv, hmv⟩ := hv_bdd
  have hbdd_step : BddBelow {r : ℝ | ∃ α ∈ lagrangianDom H₀,
      r = v (x - dt • α) + dt * (lagrangianOf H₀ α + V x)} :=
    ⟨mv + dt * (-H₀ 0 + V x), fun _ ⟨α, hα, hr⟩ ↦ hr ▸ by
      linarith [hmv ⟨x - dt • α, rfl⟩,
        mul_le_mul_of_nonneg_left (neg_apply_zero_le_lagrangianOf hα) hdt.le]⟩
  have hle_all : ∀ α ∈ lagrangianDom H₀,
      -(v (x - dt • α) - v x) / dt - lagrangianOf H₀ α ≤
        (v x - slStep H₀ V dt v x) / dt + V x := fun α hα ↦ by
    have h1 := csInf_le hbdd_step ⟨α, hα, rfl⟩
    rw [← slStep_def] at h1
    have h2 : -(v (x - dt • α) - v x) - dt * lagrangianOf H₀ α ≤
        (v x - slStep H₀ V dt v x) + dt * V x := by linarith
    have h3 := (div_le_div_iff_of_pos_right hdt).mpr h2
    have hl : (-(v (x - dt • α) - v x) - dt * lagrangianOf H₀ α) / dt =
        -(v (x - dt • α) - v x) / dt - lagrangianOf H₀ α := by field_simp [hdt.ne']
    have hr : ((v x - slStep H₀ V dt v x) + dt * V x) / dt =
        (v x - slStep H₀ V dt v x) / dt + V x := by field_simp [hdt.ne']
    rwa [hl, hr] at h3
  have heq_α₀ : -(v (x - dt • α₀) - v x) / dt - lagrangianOf H₀ α₀ =
      (v x - slStep H₀ V dt v x) / dt + V x := by
    rw [hstep_eq]
    field_simp [hdt.ne']
    ring
  rw [slNonlinearOp_def]
  exact le_antisymm
    (csSup_le ⟨_, ⟨α₀, hα₀, rfl⟩⟩ fun _ ⟨α, hα, hr⟩ ↦ hr ▸ hle_all α hα)
    (heq_α₀ ▸ le_csSup ⟨_, fun _ ⟨α, hα, hr⟩ ↦ hr ▸ hle_all α hα⟩ ⟨α₀, hα₀, rfl⟩)

/-- Exact discrete PDE form of the semi-Lagrangian scheme (line 734 of
`error_et_adjoint_6.tex`):
`(u_n^{\Delta t}(x) - u_{n+1}^{\Delta t}(x)) / \Delta t + F[u_{n+1}^{\Delta t}](x) - V(x) = 0`. -/
theorem slValue_sub_div_add_slNonlinearOp_eq_zero
    {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {dt : ℝ} (hdt : 0 < dt)
    {N n : ℕ} (hn : n < N) (x : EuclideanSpace ℝ (Fin d)) :
    (slValue H₀ V g dt N n x - slValue H₀ V g dt N (n + 1) x) / dt +
      slNonlinearOp H₀ dt (slValue H₀ V g dt N (n + 1)) x - V x = 0 := by
  let v := slValue H₀ V g dt N (n + 1)
  have hv_cont : Continuous v := (lipschitzWith_slValue hH₀ hV hg hdt.le rfl hn).continuous
  obtain ⟨Mv, -, hMv⟩ :=
    (isLatticePeriodic_slValue hV.isLatticePeriodic hg.isLatticePeriodic dt N (n + 1)).exists_abs_le
      hv_cont
  have hv_bdd : BddBelow (Set.range v) := ⟨-Mv, by rintro _ ⟨y, rfl⟩; exact (abs_le.mp (hMv y)).1⟩
  have hstep : slValue H₀ V g dt N n x = slStep H₀ V dt v x := by
    rw [slValue_eq_slScheme hH₀ hV hg hdt hn.le x, slScheme_eq_slStep H₀ V g dt hn x]
    congr 1
    ext y
    exact (slValue_eq_slScheme hH₀ hV hg hdt hn y).symm
  rw [slNonlinearOp_eq_div_add_pot hH₀.convexOn V v hv_cont hv_bdd hdt x, hstep]
  dsimp only [v]
  ring

end NonlinearOperator

/-! ### Piecewise Time-Linear Interpolant of the Semi-Lagrangian Scheme -/

section TimeInterpolation

variable {d : ℕ}

/-- Piecewise time-linear interpolant `u^{\Delta t}(x, t)` (`\eqref{tim_inter_semilagr}`,
lines 741–744) of the semi-Lagrangian scheme `slValue H₀ V g dt N`. -/
def slTimeInterp (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) (N : ℕ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let n : ℕ := Int.toNat ⌊t / dt⌋
  let θ : ℝ := t / dt - (n : ℝ)
  (1 - θ) * slValue H₀ V g dt N n x + θ * slValue H₀ V g dt N (n + 1) x

lemma slTimeInterp_def (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) (N : ℕ) :
    slTimeInterp H₀ V g dt N = fun t x ↦
      (1 - (t / dt - (Int.toNat ⌊t / dt⌋ : ℝ))) *
          slValue H₀ V g dt N (Int.toNat ⌊t / dt⌋) x +
        (t / dt - (Int.toNat ⌊t / dt⌋ : ℝ)) *
          slValue H₀ V g dt N (Int.toNat ⌊t / dt⌋ + 1) x := by
  funext t x; rw [slTimeInterp]

lemma slTimeInterp_nat_mul (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ)
    {dt : ℝ} (hdt : 0 < dt) (N n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    slTimeInterp H₀ V g dt N ((n : ℝ) * dt) x = slValue H₀ V g dt N n x := by
  rw [slTimeInterp_def]
  dsimp only
  rw [mul_div_cancel_right₀ _ hdt.ne', Int.floor_natCast, Int.toNat_natCast, sub_self, sub_zero,
    one_mul, zero_mul, add_zero]

lemma slTimeInterp_terminal (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ)
    {T dt : ℝ} {N : ℕ} (hdt : 0 < dt) (hNT : (N : ℝ) * dt = T)
    (x : EuclideanSpace ℝ (Fin d)) :
    slTimeInterp H₀ V g dt N T x = g x := by
  rw [← hNT, slTimeInterp_nat_mul H₀ V g hdt N N x, slValue_terminal]

lemma slTimeInterp_mem_Icc (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ)
    {dt : ℝ} (hdt : 0 < dt) (N n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt))
    (x : EuclideanSpace ℝ (Fin d)) :
    slTimeInterp H₀ V g dt N t x =
      (1 - (t - (n : ℝ) * dt) / dt) * slValue H₀ V g dt N n x +
        ((t - (n : ℝ) * dt) / dt) * slValue H₀ V g dt N (n + 1) x := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [slTimeInterp_nat_mul H₀ V g hdt N (n + 1) x]
    have hθ : (((n + 1 : ℕ) : ℝ) * dt - (n : ℝ) * dt) / dt = 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      field_simp [hdt.ne']; ring
    rw [hθ, sub_self, zero_mul, one_mul, zero_add]
  · have hfloor : ⌊t / dt⌋ = (n : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨(le_div_iff₀ hdt).mpr ht.1,
        (div_lt_iff₀ hdt).mpr (by simpa [Nat.cast_add, Nat.cast_one] using hlt)⟩
    have htoNat : Int.toNat ⌊t / dt⌋ = n := by rw [hfloor, Int.toNat_natCast]
    have hθ : t / dt - (n : ℝ) = (t - (n : ℝ) * dt) / dt := by field_simp [hdt.ne']
    rw [slTimeInterp_def]
    dsimp only
    rw [htoNat, hθ]

private lemma slTimeInterp_weight_mem_Icc {dt t : ℝ} (hdt : 0 < dt) (ht : 0 ≤ t) :
    t / dt - (Int.toNat ⌊t / dt⌋ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hfl_nn : (0 : ℤ) ≤ ⌊t / dt⌋ := Int.floor_nonneg.mpr (div_nonneg ht hdt.le)
  have hcast : (Int.toNat ⌊t / dt⌋ : ℝ) = (⌊t / dt⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfl_nn
  rw [hcast]
  exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le⟩

theorem isLatticePeriodic_slTimeInterp {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_per : Dynamics.IsLatticePeriodic V) (hg_per : Dynamics.IsLatticePeriodic g)
    (dt : ℝ) (N : ℕ) (t : ℝ) :
    Dynamics.IsLatticePeriodic (slTimeInterp H₀ V g dt N t) := by
  intro x k
  rw [slTimeInterp_def]
  dsimp only
  rw [isLatticePeriodic_slValue hV_per hg_per dt N (Int.toNat ⌊t / dt⌋) x k,
    isLatticePeriodic_slValue hV_per hg_per dt N (Int.toNat ⌊t / dt⌋ + 1) x k]

private lemma lipschitzWith_slValue_any {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T dt : ℝ} {N : ℕ}
    (hdt : 0 ≤ dt) (hNT : (N : ℝ) * dt = T) (n : ℕ) :
    LipschitzWith (Real.toNNReal (T * (Kv : ℝ) + (Kg : ℝ))) (slValue H₀ V g dt N n) := by
  have hT_nn : 0 ≤ T := hNT ▸ mul_nonneg (Nat.cast_nonneg N) hdt
  by_cases hn : n ≤ N
  · exact lipschitzWith_slValue hH₀ hV hg hdt hNT hn
  · have hle : N ≤ n := Nat.le_of_not_ge hn
    have heq : slValue H₀ V g dt N n = g := funext (slValue_of_le H₀ V g dt hle)
    rw [heq]
    refine hg.lipschitzWith.weaken ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    linarith [mul_nonneg hT_nn Kv.coe_nonneg]

theorem lipschitzWith_slTimeInterp_space {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T dt : ℝ} {N : ℕ}
    (hdt : 0 < dt) (hNT : (N : ℝ) * dt = T) {t : ℝ} (ht : 0 ≤ t) :
    LipschitzWith (Real.toNNReal (T * (Kv : ℝ) + (Kg : ℝ)))
      (slTimeInterp H₀ V g dt N t) := by
  have hT_nn : 0 ≤ T := hNT ▸ mul_nonneg (Nat.cast_nonneg N) hdt.le
  set Ksp : ℝ≥0 := Real.toNNReal (T * (Kv : ℝ) + (Kg : ℝ))
  have hθ := slTimeInterp_weight_mem_Icc hdt ht
  set n : ℕ := Int.toNat ⌊t / dt⌋
  set θ : ℝ := t / dt - (n : ℝ)
  have h0 : LipschitzWith Ksp (slValue H₀ V g dt N n) :=
    lipschitzWith_slValue_any hH₀ hV hg hdt.le hNT n
  have h1 : LipschitzWith Ksp (slValue H₀ V g dt N (n + 1)) :=
    lipschitzWith_slValue_any hH₀ hV hg hdt.le hNT (n + 1)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [slTimeInterp_def]
  dsimp only
  rw [Real.dist_eq]
  have hrew : ((1 - θ) * slValue H₀ V g dt N n x + θ * slValue H₀ V g dt N (n + 1) x) -
      ((1 - θ) * slValue H₀ V g dt N n y + θ * slValue H₀ V g dt N (n + 1) y) =
      (1 - θ) * (slValue H₀ V g dt N n x - slValue H₀ V g dt N n y) +
        θ * (slValue H₀ V g dt N (n + 1) x - slValue H₀ V g dt N (n + 1) y) := by ring
  change |(1 - θ) * slValue H₀ V g dt N n x + θ * slValue H₀ V g dt N (n + 1) x -
      ((1 - θ) * slValue H₀ V g dt N n y + θ * slValue H₀ V g dt N (n + 1) y)| ≤
    (Ksp : ℝ) * dist x y
  rw [hrew]
  calc
    |(1 - θ) * (slValue H₀ V g dt N n x - slValue H₀ V g dt N n y) +
        θ * (slValue H₀ V g dt N (n + 1) x - slValue H₀ V g dt N (n + 1) y)|
      ≤ |(1 - θ) * (slValue H₀ V g dt N n x - slValue H₀ V g dt N n y)| +
          |θ * (slValue H₀ V g dt N (n + 1) x - slValue H₀ V g dt N (n + 1) y)| := abs_add_le _ _
    _ = (1 - θ) * |slValue H₀ V g dt N n x - slValue H₀ V g dt N n y| +
          θ * |slValue H₀ V g dt N (n + 1) x - slValue H₀ V g dt N (n + 1) y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ.2), abs_of_nonneg hθ.1]
    _ ≤ (1 - θ) * ((Ksp : ℝ) * dist x y) + θ * ((Ksp : ℝ) * dist x y) := by
        gcongr
        · exact sub_nonneg.mpr hθ.2
        · simpa only [Real.dist_eq] using h0.dist_le_mul x y
        · exact hθ.1
        · simpa only [Real.dist_eq] using h1.dist_le_mul x y
    _ = (Ksp : ℝ) * dist x y := by ring

private lemma isPeriodicSemiConcaveDiff_slValue_any {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {Cv : ℝ} (hH₀ : IsPaperHamiltonian H₀)
    (hV : IsSemiconcavePotential Kv Cv V) (hg : IsPaperInitialDatum Kg Cg g)
    {T dt : ℝ} {N : ℕ} (hdt : 0 ≤ dt) (hNT : (N : ℝ) * dt = T) (n : ℕ) :
    Dynamics.IsPeriodicSemiConcaveDiff (2 * (Cg : ℝ) + T * max Cv 0)
      (slValue H₀ V g dt N n) := by
  have hT_nn : 0 ≤ T := hNT ▸ mul_nonneg (Nat.cast_nonneg N) hdt
  by_cases hn : n ≤ N
  · exact isPeriodicSemiConcaveDiff_slValue hH₀ hV hg hdt hNT hn
  · have hle : N ≤ n := Nat.le_of_not_ge hn
    have heq : slValue H₀ V g dt N n = g := funext (slValue_of_le H₀ V g dt hle)
    rw [heq]
    exact hg.isPeriodicSemiConcaveDiff.mono
      (le_add_of_nonneg_right (mul_nonneg hT_nn (le_max_right Cv 0)))

theorem isPeriodicSemiConcaveDiff_slTimeInterp {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {Cv : ℝ} (hH₀ : IsPaperHamiltonian H₀)
    (hV : IsSemiconcavePotential Kv Cv V) (hg : IsPaperInitialDatum Kg Cg g)
    {T dt : ℝ} {N : ℕ} (hdt : 0 < dt) (hNT : (N : ℝ) * dt = T) {t : ℝ} (ht : 0 ≤ t) :
    Dynamics.IsPeriodicSemiConcaveDiff (2 * (Cg : ℝ) + T * max Cv 0)
      (slTimeInterp H₀ V g dt N t) := by
  have hθ := slTimeInterp_weight_mem_Icc hdt ht
  have heq : slTimeInterp H₀ V g dt N t = fun x ↦
      (1 - (t / dt - (Int.toNat ⌊t / dt⌋ : ℝ))) *
          slValue H₀ V g dt N (Int.toNat ⌊t / dt⌋) x +
        (t / dt - (Int.toNat ⌊t / dt⌋ : ℝ)) *
          slValue H₀ V g dt N (Int.toNat ⌊t / dt⌋ + 1) x := by
    rw [slTimeInterp_def]
  rw [heq]
  exact isPeriodicSemiConcaveDiff_convex_comb hθ
    (isPeriodicSemiConcaveDiff_slValue_any hH₀ hV hg hdt.le hNT _)
    (isPeriodicSemiConcaveDiff_slValue_any hH₀ hV hg hdt.le hNT _)

private lemma abs_slValue_succ_sub_any_le {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {T : ℝ} (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) (hT : 0 ≤ T) :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ {dt : ℝ} {N : ℕ}, 0 < dt → (N : ℝ) * dt = T →
      ∀ n : ℕ, ∀ x : EuclideanSpace ℝ (Fin d),
        |slValue H₀ V g dt N (n + 1) x - slValue H₀ V g dt N n x| ≤ Ct * dt := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := abs_slValue_sub_le hH₀ hV hg hT
  refine ⟨C₁, hC₁_nn, fun {dt N} hdt hNT n x ↦ ?_⟩
  by_cases hn : n + 1 ≤ N
  · have h := hC₁ hdt hNT (n + 1) hn n (Nat.le_of_succ_le hn) x x
    simpa [sub_self, norm_zero, zero_add, Nat.cast_add, Nat.cast_one, mul_comm dt] using h
  · have hle : N ≤ n := by omega
    rw [slValue_of_le H₀ V g dt (Nat.le_succ_of_le hle) x, slValue_of_le H₀ V g dt hle x,
      sub_self, abs_zero]
    exact mul_nonneg hC₁_nn hdt.le

private lemma abs_slTimeInterp_sub_of_mem_Icc {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {dt Ct : ℝ} {N : ℕ} (hdt : 0 < dt)
    (hstep : ∀ m : ℕ, ∀ y, |slValue H₀ V g dt N (m + 1) y - slValue H₀ V g dt N m y| ≤ Ct * dt)
    (n : ℕ) {s t : ℝ}
    (hs : s ∈ Set.Icc ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt))
    (ht : t ∈ Set.Icc ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt))
    (x : EuclideanSpace ℝ (Fin d)) :
    |slTimeInterp H₀ V g dt N t x - slTimeInterp H₀ V g dt N s x| ≤ Ct * |t - s| := by
  rw [slTimeInterp_mem_Icc H₀ V g hdt N n ht x, slTimeInterp_mem_Icc H₀ V g hdt N n hs x]
  have hrew : ((1 - (t - (n : ℝ) * dt) / dt) * slValue H₀ V g dt N n x +
        ((t - (n : ℝ) * dt) / dt) * slValue H₀ V g dt N (n + 1) x) -
      ((1 - (s - (n : ℝ) * dt) / dt) * slValue H₀ V g dt N n x +
        ((s - (n : ℝ) * dt) / dt) * slValue H₀ V g dt N (n + 1) x) =
      ((t - s) / dt) * (slValue H₀ V g dt N (n + 1) x - slValue H₀ V g dt N n x) := by
    field_simp [hdt.ne']; ring
  rw [hrew, abs_mul, abs_div, abs_of_pos hdt]
  calc
    (|t - s| / dt) * |slValue H₀ V g dt N (n + 1) x - slValue H₀ V g dt N n x|
      ≤ (|t - s| / dt) * (Ct * dt) :=
        mul_le_mul_of_nonneg_left (hstep n x) (by positivity)
    _ = Ct * |t - s| := by field_simp [hdt.ne']

private lemma abs_slTimeInterp_sub_step_ind {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {dt Ct : ℝ} {N : ℕ} (hdt : 0 < dt)
    (hstep : ∀ m : ℕ, ∀ y, |slValue H₀ V g dt N (m + 1) y - slValue H₀ V g dt N m y| ≤ Ct * dt)
    (n k : ℕ) {s t : ℝ} (hst : s ≤ t)
    (hs : s ∈ Set.Icc ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt))
    (ht : t ∈ Set.Icc (((n + k : ℕ) : ℝ) * dt) (((n + k + 1 : ℕ) : ℝ) * dt))
    (x : EuclideanSpace ℝ (Fin d)) :
    |slTimeInterp H₀ V g dt N t x - slTimeInterp H₀ V g dt N s x| ≤ Ct * (t - s) := by
  induction k generalizing t with
  | zero =>
    rw [Nat.add_zero] at ht
    simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using
      abs_slTimeInterp_sub_of_mem_Icc hdt hstep n hs ht x
  | succ k ih =>
    let r : ℝ := ((n + k + 1 : ℕ) : ℝ) * dt
    have hsr : s ≤ r := hs.2.trans (mul_le_mul_of_nonneg_right (by norm_cast; omega) hdt.le)
    have hr_prev : r ∈ Set.Icc (((n + k : ℕ) : ℝ) * dt) (((n + k + 1 : ℕ) : ℝ) * dt) :=
      ⟨mul_le_mul_of_nonneg_right (by norm_cast; omega) hdt.le, le_rfl⟩
    have hr_next : r ∈ Set.Icc (((n + (k + 1) : ℕ) : ℝ) * dt)
        (((n + (k + 1) + 1 : ℕ) : ℝ) * dt) :=
      ⟨le_of_eq (by dsimp only [r]; push_cast; ring),
        mul_le_mul_of_nonneg_right (by norm_cast; omega) hdt.le⟩
    have hrt : r ≤ t := le_trans (le_of_eq (by dsimp only [r]; push_cast; ring)) ht.1
    have h1 := ih hsr hr_prev
    have h2 := abs_slTimeInterp_sub_of_mem_Icc hdt hstep (n + (k + 1)) hr_next ht x
    rw [abs_of_nonneg (sub_nonneg.mpr hrt)] at h2
    have htri := abs_sub_le (slTimeInterp H₀ V g dt N t x) (slTimeInterp H₀ V g dt N r x)
      (slTimeInterp H₀ V g dt N s x)
    linarith

theorem abs_slTimeInterp_sub_time_le {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {T : ℝ} (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) (hT : 0 ≤ T) :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ {dt : ℝ} {N : ℕ}, 0 < dt → (N : ℝ) * dt = T →
      ∀ {t s : ℝ}, 0 ≤ t → 0 ≤ s → ∀ x : EuclideanSpace ℝ (Fin d),
        |slTimeInterp H₀ V g dt N t x - slTimeInterp H₀ V g dt N s x| ≤ Ct * |t - s| := by
  obtain ⟨Ct, hCt_nn, hstep0⟩ := abs_slValue_succ_sub_any_le hH₀ hV hg hT
  refine ⟨Ct, hCt_nn, fun {dt N} hdt hNT {t s} ht hs x ↦ ?_⟩
  have hstep := hstep0 hdt hNT
  have hmem (r : ℝ) (hr : 0 ≤ r) :
      r ∈ Set.Icc ((Int.toNat ⌊r / dt⌋ : ℝ) * dt)
        (((Int.toNat ⌊r / dt⌋ + 1 : ℕ) : ℝ) * dt) := by
    have hθ := slTimeInterp_weight_mem_Icc hdt hr
    refine ⟨(le_div_iff₀ hdt).mp (sub_nonneg.mp hθ.1), ?_⟩
    have hlt : r / dt ≤ (Int.toNat ⌊r / dt⌋ : ℝ) + 1 := sub_le_iff_le_add'.mp hθ.2
    rw [Nat.cast_add, Nat.cast_one]
    exact (div_le_iff₀ hdt).mp hlt
  have hord {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
      |slTimeInterp H₀ V g dt N b x - slTimeInterp H₀ V g dt N a x| ≤ Ct * (b - a) := by
    set n : ℕ := Int.toNat ⌊a / dt⌋
    set m : ℕ := Int.toNat ⌊b / dt⌋
    have hnm : n ≤ m := Int.toNat_le_toNat
      (Int.floor_mono (div_le_div_of_nonneg_right hab hdt.le))
    have hm_eq : m = n + (m - n) := (Nat.add_sub_cancel' hnm).symm
    have hmb : b ∈ Set.Icc ((m : ℝ) * dt) (((m + 1 : ℕ) : ℝ) * dt) := hmem b hb
    rw [hm_eq] at hmb
    exact abs_slTimeInterp_sub_step_ind hdt hstep n (m - n) hab (hmem a ha) hmb x
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hord hs ht hst
  · rw [abs_sub_comm (slTimeInterp H₀ V g dt N t x), abs_sub_comm t s,
      abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hord ht hs hts

theorem hasDerivAt_slTimeInterp_time {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {dt : ℝ} (hdt : 0 < dt) {N n : ℕ} (hn : n < N)
    {t : ℝ} (ht : t ∈ Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt))
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ slTimeInterp H₀ V g dt N s x)
      (slNonlinearOp H₀ dt (slValue H₀ V g dt N (n + 1)) x - V x) t := by
  let u0 := slValue H₀ V g dt N n x
  let u1 := slValue H₀ V g dt N (n + 1) x
  let L : ℝ → ℝ := fun s ↦ (1 - (s - (n : ℝ) * dt) / dt) * u0 + ((s - (n : ℝ) * dt) / dt) * u1
  have hθ : HasDerivAt (fun s : ℝ ↦ (s - (n : ℝ) * dt) / dt) (1 / dt) t := by
    simpa only [one_div] using ((hasDerivAt_id' t).sub_const ((n : ℝ) * dt)).div_const dt
  have hL : HasDerivAt L ((u1 - u0) / dt) t := by
    refine (((hasDerivAt_const t (1 : ℝ)).sub hθ).mul_const u0 |>.add
      (hθ.mul_const u1)).congr_deriv ?_
    ring
  have hpde := slValue_sub_div_add_slNonlinearOp_eq_zero hH₀ hV hg hdt hn x
  have hval : (u1 - u0) / dt = slNonlinearOp H₀ dt (slValue H₀ V g dt N (n + 1)) x - V x := by
    dsimp only [u0, u1]
    have hneg : (slValue H₀ V g dt N (n + 1) x - slValue H₀ V g dt N n x) / dt =
        -((slValue H₀ V g dt N n x - slValue H₀ V g dt N (n + 1) x) / dt) := by ring
    rw [hneg]; linarith
  have hev : (fun s ↦ slTimeInterp H₀ V g dt N s x) =ᶠ[𝓝 t] L := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact slTimeInterp_mem_Icc H₀ V g hdt N n (Ioo_subset_Icc_self hs) x
  rw [← hval]
  exact hL.congr_of_eventuallyEq hev

theorem deriv_slTimeInterp_time {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {dt : ℝ} (hdt : 0 < dt) {N n : ℕ} (hn : n < N)
    {t : ℝ} (ht : t ∈ Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt))
    (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ slTimeInterp H₀ V g dt N s x) t =
      slNonlinearOp H₀ dt (slValue H₀ V g dt N (n + 1)) x - V x :=
  (hasDerivAt_slTimeInterp_time hH₀ hV hg hdt hn ht x).deriv

end TimeInterpolation

/-! ### Forward Conservative Transport-Adjoint Duality for the Semi-Lagrangian Scheme -/

section AdjointDuality

variable {d : ℕ}

local instance instIsAddHaarMeasureVolumeSLSpaceTime :
    (volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- Under `IsSemiconcavePotential Kv Cv V`, every periodic viscosity solution `u` of `\eqref{HJb}`
satisfies `Dynamics.IsPeriodicSemiConcaveDiff (2 * Cg + T * max Cv 0)` on `[0, T]`. -/
theorem isPeriodicSemiConcaveDiff_of_isBackwardSeparableHJSolution
    {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0} {Cv T : ℝ}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsSemiconcavePotential Kv Cv V)
    (hg : IsPaperInitialDatum Kg Cg g) (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsBackwardSeparableHJSolution H₀ V g T u)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Dynamics.IsPeriodicSemiConcaveDiff (2 * (Cg : ℝ) + T * max Cv 0) (u t) := by
  have heq : u t = bolzaValue H₀ V g T t :=
    funext (hu.eq_bolzaValue hH₀ hV.toIsPaperPotential hg hT ht)
  rw [heq]
  exact isPeriodicSemiConcaveDiff_bolzaValue hH₀ hV hg ht

private lemma abs_projIcc_sub_le_sl {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (s r : ℝ) :
    |(Set.projIcc t₀ t₁ ht s : ℝ) - (Set.projIcc t₀ t₁ ht r : ℝ)| ≤ |s - r| := by
  have hs_val : (Set.projIcc t₀ t₁ ht s : ℝ) = max t₀ (min t₁ s) := by rw [Set.projIcc]
  have hr_val : (Set.projIcc t₀ t₁ ht r : ℝ) = max t₀ (min t₁ r) := by rw [Set.projIcc]
  rw [hs_val, hr_val]
  exact (abs_max_sub_max_le_max t₀ (min t₁ s) t₀ (min t₁ r)).trans <|
    max_le (by simp) ((abs_min_sub_min_le_max t₁ s t₁ r).trans (max_le (by simp) le_rfl))

/-- Almost-everywhere satisfaction of `-∂_t u + H₀(∇ u) = V(x)` on
`Dynamics.fundamentalCube d ×ˢ Set.Ioo 0 T` for any periodic viscosity solution `u` of
`\eqref{HJb}`. -/
theorem ae_neg_deriv_add_hamiltonian_eq_pot_of_isBackwardSeparableHJSolution
    {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0} {T : ℝ}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsBackwardSeparableHJSolution H₀ V g T u) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin d) × ℝ
        ∂volume.restrict (Dynamics.fundamentalCube d ×ˢ Set.Ioo 0 T),
      -deriv (fun s ↦ u s p.1) p.2 + H₀ (gradient (u p.2) p.1) = V p.1 := by
  obtain ⟨Ct, hCt_nn, htime⟩ := abs_bolzaValue_sub_time_le hH₀ hV hg hT.le
  set Kx : ℝ := T * (Kv : ℝ) + (Kg : ℝ)
  have hKx_nn : 0 ≤ Kx := by positivity
  have hu_eq : ∀ t ∈ Set.Icc 0 T, ∀ x, u t x = bolzaValue H₀ V g T t x :=
    fun t ht x ↦ hu.eq_bolzaValue hH₀ hV hg hT ht x
  let w : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ u (Set.projIcc 0 T hT.le p.2 : ℝ) p.1
  have hw_lip : LipschitzWith (Real.toNNReal (Kx + Ct)) w := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ (add_nonneg hKx_nn hCt_nn)]
    let tp : ℝ := (Set.projIcc 0 T hT.le p.2 : ℝ)
    let tq : ℝ := (Set.projIcc 0 T hT.le q.2 : ℝ)
    have htp : tp ∈ Set.Icc 0 T := (Set.projIcc 0 T hT.le p.2).2
    have htq : tq ∈ Set.Icc 0 T := (Set.projIcc 0 T hT.le q.2).2
    have h1 : |u tp p.1 - u tp q.1| ≤ Kx * ‖p.1 - q.1‖ := by
      rw [hu_eq tp htp p.1, hu_eq tp htp q.1, ← Real.dist_eq, ← dist_eq_norm,
        ← Real.coe_toNNReal Kx hKx_nn]
      exact (lipschitzWith_bolzaValue hH₀ hV hg htp).dist_le_mul p.1 q.1
    have h2 : |u tp q.1 - u tq q.1| ≤ Ct * |tp - tq| := by
      rw [hu_eq tp htp q.1, hu_eq tq htq q.1]
      exact htime htp htq q.1
    have hpx : ‖p.1 - q.1‖ ≤ dist p q := by rw [← dist_eq_norm]; exact le_max_left _ _
    have hpt : |tp - tq| ≤ dist p q :=
      (abs_projIcc_sub_le_sl hT.le p.2 q.2).trans (by simp [Real.dist_eq, Prod.dist_eq])
    calc
      |w p - w q| ≤ |u tp p.1 - u tp q.1| + |u tp q.1 - u tq q.1| := abs_sub_le _ _ _
      _ ≤ Kx * ‖p.1 - q.1‖ + Ct * |tp - tq| := add_le_add h1 h2
      _ ≤ Kx * dist p q + Ct * dist p q :=
          add_le_add (mul_le_mul_of_nonneg_left hpx hKx_nn)
            (mul_le_mul_of_nonneg_left hpt hCt_nn)
      _ = (Kx + Ct) * dist p q := by ring
  have hrad := ae_restrict_of_ae (s := Dynamics.fundamentalCube d ×ˢ Set.Ioo 0 T)
    (hw_lip.ae_differentiableAt (μ := volume))
  have hmem := ae_restrict_mem (μ := (volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ)))
    (Dynamics.measurableSet_fundamentalCube.prod (measurableSet_Ioo (a := (0 : ℝ)) (b := T)))
  filter_upwards [hrad, hmem] with p hdp hp_mem
  have hdiff_u : DifferentiableAt ℝ (Function.uncurry u) (p.2, p.1) := by
    let swap : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × ℝ := fun q ↦ (q.2, q.1)
    have hev : w ∘ swap =ᶠ[𝓝 (p.2, p.1)] Function.uncurry u := by
      filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp_mem.2, trivial⟩] with q hq
      dsimp only [Function.comp_apply, swap, w]
      rw [Set.projIcc_of_mem hT.le (Ioo_subset_Icc_self hq.1)]
      rfl
    have hswap : DifferentiableAt ℝ swap (p.2, p.1) :=
      differentiableAt_snd.prodMk differentiableAt_fst
    exact (DifferentiableAt.comp (p.2, p.1) hdp hswap).congr_of_eventuallyEq hev.symm
  have hpde := hu.neg_deriv_add_eq_zero hH₀.continuous hV.continuous hp_mem.2 p.1 hdiff_u
  linarith

/-- **Forward Conservative Adjoint Duality Estimate (`\eqref{HJ_pert}`–`\eqref{stima_1_semi}`,
lines 746–770)**: bounds `‖u_n^{\Delta t} - u(\cdot, n \Delta t)‖_{L^1(\mathbb{T}^d)}` by the
amplified $L^1((n \Delta t, T) \times \mathbb{T}^d)$ backward Hamilton–Jacobi residual of
`slTimeInterp`. -/
theorem slTimeInterp_forwardTransportDuality_l1_le
    {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0} {Cv T dt : ℝ} {N n : ℕ}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsSemiconcavePotential Kv Cv V)
    (hg : IsPaperInitialDatum Kg Cg g) (hT : 0 < T) (hdt : 0 < dt)
    (hNT : (N : ℝ) * dt = T) (hn : n ≤ N)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsBackwardSeparableHJSolution H₀ V g T u) :
    ∫ x in Dynamics.fundamentalCube d, |slValue H₀ V g dt N n x - u ((n : ℝ) * dt) x| ≤
      Real.exp (transportDivConst H₀ (2 * (Cg : ℝ) + T * max Cv 0)
          (T * (Kv : ℝ) + (Kg : ℝ)) * (T - (n : ℝ) * dt)) *
        ∫ t in ((n : ℝ) * dt)..T, ∫ x in Dynamics.fundamentalCube d,
          |(-deriv (fun s ↦ slTimeInterp H₀ V g dt N s x) t +
              H₀ (gradient (slTimeInterp H₀ V g dt N t) x)) -
            (-deriv (fun s ↦ u s x) t + H₀ (gradient (u t) x))| := by
  have hVp := hV.toIsPaperPotential
  set τ : ℝ := (n : ℝ) * dt
  have hτ_nn : 0 ≤ τ := mul_nonneg (Nat.cast_nonneg n) hdt.le
  have hτ_le_T : τ ≤ T := by
    rw [← hNT]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt.le
  set Kx : ℝ := T * (Kv : ℝ) + (Kg : ℝ)
  have hKx_nn : 0 ≤ Kx := by positivity
  obtain ⟨Ct₁, hCt₁_nn, htm₁⟩ := abs_slTimeInterp_sub_time_le hH₀ hVp hg hT.le
  obtain ⟨Ct₂, hCt₂_nn, htm₂⟩ := abs_bolzaValue_sub_time_le hH₀ hVp hg hT.le
  set Kt : ℝ := max Ct₁ Ct₂
  have hKt_nn : 0 ≤ Kt := le_max_of_le_left hCt₁_nn
  let u₁ := slTimeInterp H₀ V g dt N
  have hu₁_lip : ∀ t ∈ Set.Icc τ T, ∀ s ∈ Set.Icc τ T, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u₁ t x - u₁ s y| ≤ Kx * ‖x - y‖ + Kt * |t - s| := fun t ht s hs x y ↦ by
    have hsp := (lipschitzWith_slTimeInterp_space hH₀ hVp hg hdt hNT
      (hτ_nn.trans ht.1)).dist_le_mul x y
    rw [Real.coe_toNNReal Kx hKx_nn, Real.dist_eq, dist_eq_norm] at hsp
    have htm := htm₁ hdt hNT (hτ_nn.trans ht.1) (hτ_nn.trans hs.1) y
    have htri := abs_sub_le (u₁ t x) (u₁ t y) (u₁ s y)
    have hKt₁ : Ct₁ * |t - s| ≤ Kt * |t - s| :=
      mul_le_mul_of_nonneg_right (le_max_left Ct₁ Ct₂) (abs_nonneg _)
    linarith
  have hu₂_lip : ∀ t ∈ Set.Icc τ T, ∀ s ∈ Set.Icc τ T, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u t x - u s y| ≤ Kx * ‖x - y‖ + Kt * |t - s| := fun t ht s hs x y ↦ by
    have ht_mem : t ∈ Set.Icc 0 T := ⟨hτ_nn.trans ht.1, ht.2⟩
    have hs_mem : s ∈ Set.Icc 0 T := ⟨hτ_nn.trans hs.1, hs.2⟩
    rw [hu.eq_bolzaValue hH₀ hVp hg hT ht_mem x, hu.eq_bolzaValue hH₀ hVp hg hT hs_mem y]
    have hsp := (lipschitzWith_bolzaValue hH₀ hVp hg ht_mem).dist_le_mul x y
    rw [Real.coe_toNNReal Kx hKx_nn, Real.dist_eq, dist_eq_norm] at hsp
    have htm := htm₂ ht_mem hs_mem y
    have htri := abs_sub_le (bolzaValue H₀ V g T t x) (bolzaValue H₀ V g T t y)
      (bolzaValue H₀ V g T s y)
    have hKt₂ : Ct₂ * |t - s| ≤ Kt * |t - s| :=
      mul_le_mul_of_nonneg_right (le_max_right Ct₁ Ct₂) (abs_nonneg _)
    linarith
  have hdual := lipschitz_forwardTransportDuality_l1_le (t₀ := τ) (t₁ := T) hτ_le_T
    hH₀.contDiff hH₀.convexOn (u₁ := u₁) (u₂ := u) hKx_nn hKt_nn hu₁_lip hu₂_lip
    (fun t ht ↦ isPeriodicSemiConcaveDiff_slTimeInterp hH₀ hV hg hdt hNT (hτ_nn.trans ht.1))
    (fun t ht ↦ isPeriodicSemiConcaveDiff_of_isBackwardSeparableHJSolution hH₀ hV hg hT hu
      ⟨hτ_nn.trans ht.1, ht.2⟩)
  have hlhs : (∫ x in Dynamics.fundamentalCube d, |u₁ τ x - u τ x|) =
      ∫ x in Dynamics.fundamentalCube d, |slValue H₀ V g dt N n x - u ((n : ℝ) * dt) x| :=
    setIntegral_congr_fun Dynamics.measurableSet_fundamentalCube fun x _ ↦ by
      dsimp only [u₁, τ]; rw [slTimeInterp_nat_mul H₀ V g hdt N n x]
  have hterm : (∫ x in Dynamics.fundamentalCube d, |u₁ T x - u T x|) = 0 := by
    have hz : (fun x ↦ |u₁ T x - u T x|) = fun _ ↦ (0 : ℝ) := funext fun x ↦ by
      dsimp only [u₁]
      rw [slTimeInterp_terminal H₀ V g hdt hNT x, (isBackwardSeparableHJSolution_iff.mp hu).2.2.1 x,
        sub_self, abs_zero]
    rw [hz, integral_zero]
  rw [hlhs, hterm, zero_add] at hdual
  exact hdual

end AdjointDuality

/-! ### Theorem 3.5 ($L^1$ Error Estimate) and Corollary 3.6 ($L^p$ Error Estimate) -/

section MainSLEstimates

variable {d : ℕ}

private lemma continuous_slValue_sub_visc {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {T dt : ℝ} {N n : ℕ}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) (hdt : 0 < dt) (hNT : (N : ℝ) * dt = T)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsBackwardSeparableHJSolution H₀ V g T u)
    (hn : n ≤ N) :
    Continuous (fun x ↦ slValue H₀ V g dt N n x - u ((n : ℝ) * dt) x) := by
  have hn_mem : (n : ℝ) * dt ∈ Set.Icc 0 T :=
    ⟨by positivity, by rw [← hNT]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt.le⟩
  exact (lipschitzWith_slValue hH₀ hV hg hdt.le hNT hn).continuous.sub
    ((isBackwardSeparableHJSolution_iff.mp hu).1.comp_continuous
      (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hn_mem, trivial⟩)

/-- **Theorem 3.5 (`\label{thm:stima_L1_semilag}`, lines 723–728): $L^1$ Convergence Rate
`O(Δt)` for the Semi-Lagrangian Scheme**.
Under `(H1)`–`(H2)`, `(V1)`, `(G1)`, there exists `C > 0` depending only on `T, H₀, V, g` such
that `∫_{𝕋^d} |u_n^{Δt}(x) - u(x, n Δt)| dx ≤ C Δt` uniformly for all `n ≤ N`. -/
theorem thm_stima_L1_semilag {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    {T : ℝ} (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {dt : ℝ} {N : ℕ}, 0 < dt → (N : ℝ) * dt = T →
      ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsBackwardSeparableHJSolution H₀ V g T u →
        ∀ n : ℕ, n ≤ N →
          ∫ x in Dynamics.fundamentalCube d,
            |slValue H₀ V g dt N n x - u ((n : ℝ) * dt) x| ≤ C * dt := by
  obtain ⟨C, hC_pos, hC⟩ := abs_slValue_sub_bolzaValue_le hH₀ hV hg hT.le
  refine ⟨C, hC_pos, fun {dt N} hdt hNT u hu n hn ↦ ?_⟩
  have hn_mem : (n : ℝ) * dt ∈ Set.Icc 0 T :=
    ⟨by positivity, by rw [← hNT]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt.le⟩
  have hcont := continuous_slValue_sub_visc hH₀ hV hg hdt hNT hu hn
  have hint : IntegrableOn (fun x ↦ |slValue H₀ V g dt N n x - u ((n : ℝ) * dt) x|)
      (Dynamics.fundamentalCube d) volume := by
    rw [IntegrableOn, Dynamics.fundamentalCube_def, ← MeasureTheory.unitCubeIco_def,
      volume_restrict_unitCubeIco_eq]
    exact hcont.abs.continuousOn.integrableOn_compact (isCompact_unitCube d)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      |slValue H₀ V g dt N n x - u ((n : ℝ) * dt) x| ≤ C * dt := fun x ↦ by
    rw [hu.eq_bolzaValue hH₀ hV hg hT hn_mem x]
    exact hC hdt hNT n hn x
  calc
    ∫ x in Dynamics.fundamentalCube d, |slValue H₀ V g dt N n x - u ((n : ℝ) * dt) x|
      ≤ ∫ _x in Dynamics.fundamentalCube d, (C * dt) :=
        integral_mono hint (integrableOn_const (hs := by
          rw [Dynamics.volume_fundamentalCube]; exact ENNReal.one_ne_top)) hpt
    _ = C * dt := by
        rw [setIntegral_const, Measure.real_def, Dynamics.volume_fundamentalCube,
          ENNReal.toReal_one, smul_eq_mul, one_mul]

/-- `eLpNorm ... 1` version of Theorem 3.5 on `fundamentalCube d`:
`‖u_n^{\Delta t} - u(\cdot, n \Delta t)‖_{L^1(\mathbb{T}^d)} \le C \Delta t`. -/
theorem thm_stima_L1_semilag_eLpNorm {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {T : ℝ} (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {dt : ℝ} {N : ℕ}, 0 < dt → (N : ℝ) * dt = T →
      ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsBackwardSeparableHJSolution H₀ V g T u →
        ∀ n : ℕ, n ≤ N →
          eLpNorm (fun x ↦ slValue H₀ V g dt N n x - u ((n : ℝ) * dt) x) 1
              (volume.restrict (Dynamics.fundamentalCube d)) ≤
            ENNReal.ofReal (C * dt) := by
  obtain ⟨C, hC_pos, hC⟩ := thm_stima_L1_semilag hH₀ hV hg hT
  refine ⟨C, hC_pos, fun {dt N} hdt hNT u hu n hn ↦ ?_⟩
  have hcont := continuous_slValue_sub_visc hH₀ hV hg hdt hNT hu hn
  have hint : IntegrableOn (fun x ↦ |slValue H₀ V g dt N n x - u ((n : ℝ) * dt) x|)
      (Dynamics.fundamentalCube d) volume := by
    rw [IntegrableOn, Dynamics.fundamentalCube_def, ← MeasureTheory.unitCubeIco_def,
      volume_restrict_unitCubeIco_eq]
    exact hcont.abs.continuousOn.integrableOn_compact (isCompact_unitCube d)
  rw [eLpNorm_one_eq_lintegral_eNorm hcont.aestronglyMeasurable]
  have hlin : (∫⁻ x in Dynamics.fundamentalCube d,
        ‖slValue H₀ V g dt N n x - u ((n : ℝ) * dt) x‖ₑ) =
      ENNReal.ofReal (∫ x in Dynamics.fundamentalCube d,
        |slValue H₀ V g dt N n x - u ((n : ℝ) * dt) x|) := by
    have heq : (fun x ↦ ‖slValue H₀ V g dt N n x - u ((n : ℝ) * dt) x‖ₑ) =
        fun x ↦ ENNReal.ofReal |slValue H₀ V g dt N n x - u ((n : ℝ) * dt) x| := by
      ext x; exact Real.eNorm_eq_ofReal_abs _
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  rw [hlin]
  exact ENNReal.ofReal_le_ofReal (hC hdt hNT u hu n hn)

/-- **Corollary 3.6 (`\label{cor:stima_Lp_semilag}`, lines 829–835): $L^p$ Convergence Rate
`O(Δt^{1/2 + 1/(2p)})` for `1 ≤ p ≤ ∞`**.
Interpolating Theorem 3.5 ($L^1$ rate `O(Δt)`) with Theorem 3.2 ($L^\infty$ rate `O(Δt^{1/2})`)
yields `‖u_n^{\Delta t} - u(\cdot, n \Delta t)‖_{L^p(\mathbb{T}^d)} \le C \Delta t^{1/2 + 1/(2p)}`
for all `p ∈ [1, ∞]`. -/
theorem cor_stima_Lp_semilag {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    {T : ℝ} (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ≥0∞, 1 ≤ p →
      ∀ {dt : ℝ} {N : ℕ}, 0 < dt → (N : ℝ) * dt = T →
        ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsBackwardSeparableHJSolution H₀ V g T u →
          ∀ n : ℕ, n ≤ N →
            eLpNorm (fun x ↦ slValue H₀ V g dt N n x - u ((n : ℝ) * dt) x) p
                (volume.restrict (Dynamics.fundamentalCube d)) ≤
              ENNReal.ofReal (C * dt ^ (1 / 2 + 1 / (2 * p.toReal))) := by
  obtain ⟨C1, hC1_pos, hC1⟩ := thm_stima_L1_semilag hH₀ hV hg hT
  obtain ⟨C2, hC2_pos, hC2⟩ := thm_stima_Linfty_semilag hH₀ hV hg hT
  let C : ℝ := max C1 C2
  have hC_pos : 0 < C := lt_max_of_lt_left hC1_pos
  refine ⟨C, hC_pos, fun p hp {dt N} hdt hNT u hu n hn ↦ ?_⟩
  have hcont := continuous_slValue_sub_visc hH₀ hV hg hdt hNT hu hn
  have hl1 : ∫ x in Dynamics.fundamentalCube d,
      |slValue H₀ V g dt N n x - u ((n : ℝ) * dt) x| ≤ C * dt :=
    (hC1 hdt hNT u hu n hn).trans (mul_le_mul_of_nonneg_right (le_max_left C1 C2) hdt.le)
  have hlinf : ∀ x, |slValue H₀ V g dt N n x - u ((n : ℝ) * dt) x| ≤ C * dt ^ (1 / 2 : ℝ) :=
    fun x ↦ by
      rw [← Real.sqrt_eq_rpow]
      exact (hC2 hdt hNT u hu n hn x).trans
        (mul_le_mul_of_nonneg_right (le_max_right C1 C2) (Real.sqrt_nonneg _))
  have hinterp := eLpNorm_fundamentalCube_le_of_l1_linf hp hcont.aestronglyMeasurable
    (mul_nonneg hC_pos.le hdt.le)
    (mul_nonneg hC_pos.le (Real.rpow_nonneg hdt.le _)) hl1 hlinf
  refine hinterp.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  set r : ℝ := p.toReal⁻¹
  rw [Real.mul_rpow hC_pos.le hdt.le,
    Real.mul_rpow hC_pos.le (Real.rpow_nonneg hdt.le _),
    ← Real.rpow_mul hdt.le]
  calc
    C ^ r * dt ^ r * (C ^ (1 - r) * dt ^ ((1 / 2 : ℝ) * (1 - r)))
      = (C ^ r * C ^ (1 - r)) * (dt ^ r * dt ^ ((1 / 2 : ℝ) * (1 - r))) := by ring
    _ = C ^ (r + (1 - r)) * dt ^ (r + (1 / 2 : ℝ) * (1 - r)) := by
        rw [← Real.rpow_add hC_pos, ← Real.rpow_add hdt]
    _ = C * dt ^ (1 / 2 + 1 / (2 * p.toReal)) := by
        rw [show r + (1 - r) = 1 by ring, Real.rpow_one]
        congr 2
        dsimp only [r]
        rw [div_eq_mul_inv (1 : ℝ) (2 * p.toReal), mul_inv, one_mul]
        ring

end MainSLEstimates

end Papers.arxiv_2512_24051
