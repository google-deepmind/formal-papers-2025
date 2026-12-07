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
import Papers.arxiv_2509_10323.AsymptoticPreserving
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fully Discrete Spatial Error Propagation, Benchmark Initial Data, and Action Kernel

This module formalizes the spatial convergence of the fully discrete limit scheme towards the
semi-discrete limit scheme, the exact-step transport relation, the velocity-regularity
counterexample, the benchmark initial data analysis on bounded boxes versus unbounded phase space,
a global smooth oscillatory joint witness, exact discrete equilibrium preservation, and the
closed-form fundamental action kernel from `arXiv:2509.10323v1` under standard Lean axioms.

## Main declarations

- **Spatial error propagation & convergence**: `abs_limitSemiTVPhi_sub_transportInterp_le`,
  `abs_limitSemiTV_sub_limitFull_le_one_mul_dx`, `abs_limitSemiTV_sub_limitFull_le_mul_dx`,
  `limitSemiTV_sub_limitFull_le_convViscDx`, `tendsto_limitFull_limitSemiTV_dx`.
- **Commensurate step relation `dt * dv = dx`**: `transportInterp_of_dt_mul_dv_eq_dx`,
  `dx_le_dv_cube_div_two_of_stab`, `limitFull_eq_shifted_limitSemiTV_of_dt_mul_dv_eq_dx`,
  `erratum_limitFull_ne_limitSemiTV_of_dt_mul_dv_eq_dx`.
- **Velocity regularity & benchmark initial data**: `erratum_convVisc_literal_vel_lipschitz`,
  `erratum_benchmarkInitData_unbounded`, `benchmarkInitData_bounded_and_lipschitz_on_box`,
  `periodicCosInitData`, `periodicCosInitData_joint_witness`,
  `equilibrium_max_deviation_eq_zero`.
- **Fundamental-solution action kernel**: `fundamentalActionKernel`,
  `fundamentalActionKernel_nonneg`, `fundamentalActionKernel_boundary_eq`,
  `tendsto_fundamentalActionKernel_atTop`,
  `sInf_originToPoint_kineticAction_eq_fundamentalActionKernel`,
  `sInf_originGaussian_kineticAction_eq_fundamentalActionKernel`.

## Source correspondence

- `article_APNLHJ.tex`:
  - Section 2.2 (Theorem 2.2, line 455): `erratum_convVisc_literal_vel_lipschitz`,
    `periodicCosInitData_joint_witness`.
  - Section 5.3 (Lemma 5.4, line 1594):
    `abs_limitSemiTVPhi_sub_transportInterp_le`, `abs_limitSemiTV_sub_limitFull_le_mul_dx`,
    `limitSemiTV_sub_limitFull_le_convViscDx`, `transportInterp_of_dt_mul_dv_eq_dx`,
    `dx_le_dv_cube_div_two_of_stab`, `limitFull_eq_shifted_limitSemiTV_of_dt_mul_dv_eq_dx`.
  - Section 6 (Equation (6.1), lines 1674–1692, lines 1800–1809):
    `erratum_benchmarkInitData_unbounded`, `benchmarkInitData_bounded_and_lipschitz_on_box`,
    `periodicCosInitData`, `equilibrium_max_deviation_eq_zero`, `fundamentalActionKernel`,
    `sInf_originToPoint_kineticAction_eq_fundamentalActionKernel`,
    `sInf_originGaussian_kineticAction_eq_fundamentalActionKernel`,
    `tendsto_fundamentalActionKernel_atTop`.

## Formalization Notes

- In Theorem 2.2 (`arXiv:2509.10323v1`, line 455), the statement asks for global
  $L$-Lipschitz regularity in velocity of $\varphi_{\mathrm{in}}$ itself together with
  `|\varphi_{\mathrm{in}}(x, v) - v^2 / 2| \le M`; `erratum_convVisc_literal_vel_lipschitz` proves
  that these two conditions are mutually inconsistent, matching the repaired hypothesis that
  $v \mapsto \varphi_{\mathrm{in}}(x, v) - v^2 / 2$ is $L$-Lipschitz stated in Sections 5 and 6.
- On line 1594 and line 1738 (`arXiv:2509.10323v1`), the remark states that spatial transport is
  exact when $\Delta t\,\Delta v = \Delta x$; under the printed weights in
  Equation (2.13), `transportInterp` evaluates at `i - j - 1` rather than `i - j`,
  producing a deterministic `-n * dx` drift (`limitFull_eq_shifted_limitSemiTV_of_dt_mul_dv_eq_dx`
  and `erratum_limitFull_ne_limitSemiTV_of_dt_mul_dv_eq_dx`).
- On lines 1674–1676 (Equation (6.1), `arXiv:2509.10323v1`), `benchmarkInitData` grows
  like $\frac{5}{2}v^2$ relative to $v^2 / 2$ as $|v| \to \infty$
  (`erratum_benchmarkInitData_unbounded`), so boundedness and Lipschitz regularity hold on the
  truncated computational box `[-x_\star, x_\star] \times [-v_\star, v_\star]`
  (`benchmarkInitData_bounded_and_lipschitz_on_box`), while `periodicCosInitData` provides a
  global oscillatory initial datum satisfying all hypotheses on $\mathbb{R}^2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_10323

open NumericalAnalysis PDE

section SpatialConvergence

private lemma abs_ciInf_sub_ciInf_le {ι : Type*} [Nonempty ι] {f g : ι → ℝ} {E : ℝ}
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g))
    (h : ∀ j : ι, |f j - g j| ≤ E) :
    |(⨅ j, f j) - (⨅ j, g j)| ≤ E := by
  have hfg : (⨅ j, f j) - E ≤ ⨅ j, g j :=
    le_ciInf fun j ↦ by linarith [ciInf_le hf j, (abs_le.mp (h j)).2]
  have hgf : (⨅ j, g j) - E ≤ ⨅ j, f j :=
    le_ciInf fun j ↦ by linarith [ciInf_le hg j, (abs_le.mp (h j)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_min_sub_min_le_max (a₁ b₁ a₂ b₂ : ℝ) :
    |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  let E := max |a₁ - a₂| |b₁ - b₂|
  have ha : |a₁ - a₂| ≤ E := le_max_left _ _
  have hb : |b₁ - b₂| ≤ E := le_max_right _ _
  have h1 : min a₁ b₁ ≤ min a₂ b₂ + E := by
    rw [← min_add_add_right]
    exact le_min (by linarith [min_le_left a₁ b₁, (abs_le.mp ha).2])
      (by linarith [min_le_right a₁ b₁, (abs_le.mp hb).2])
  have h2 : min a₂ b₂ ≤ min a₁ b₁ + E := by
    rw [← min_add_add_right]
    exact le_min (by linarith [min_le_left a₂ b₂, (abs_le.mp ha).1])
      (by linarith [min_le_right a₂ b₂, (abs_le.mp hb).1])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_transportInterp_sub_le {dt dx dv E : ℝ} {u w : ℤ → ℤ → ℝ}
    (h : ∀ i j : ℤ, |u i j - w i j| ≤ E) (i j : ℤ) :
    |transportInterp dt dx dv u i j - transportInterp dt dx dv w i j| ≤ E := by
  let α := interpWeight dt dx dv j
  let k := footIndex dt dx dv i j
  have h0 := interpWeight_nonneg dt dx dv j
  have h1 := one_sub_interpWeight_nonneg dt dx dv j
  simp only [transportInterp_apply]
  rw [show α * u k j + (1 - α) * u (k - 1) j - (α * w k j + (1 - α) * w (k - 1) j) =
      α * (u k j - w k j) + (1 - α) * (u (k - 1) j - w (k - 1) j) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1]
  linarith [mul_le_mul_of_nonneg_left (h k j) h0, mul_le_mul_of_nonneg_left (h (k - 1) j) h1]

private lemma abs_sub_transportInterp_of_quad_lip {dx : ℝ} (hdx : 0 < dx) (dt dv : ℝ)
    {L : NNReal} {φ : ℤ → ℝ → ℝ}
    (hlip : ∀ j : ℤ, LipschitzWith L (fun x ↦ φ j x - (velNode dv j) ^ 2 / 2)) (i j : ℤ) :
    |φ j (posNode dx i - dt * velNode dv j) -
        transportInterp dt dx dv (fun i' j' ↦ φ j' (posNode dx i')) i j| ≤ (L : ℝ) * dx := by
  let h : ℝ → ℝ := fun x ↦ φ j x - (velNode dv j) ^ 2 / 2
  have heq : φ j (posNode dx i - dt * velNode dv j) -
      transportInterp dt dx dv (fun i' j' ↦ φ j' (posNode dx i')) i j =
      h (posNode dx i - dt * velNode dv j) -
        transportInterp dt dx dv (fun i' _ ↦ h (posNode dx i')) i j := by
    simp only [transportInterp_apply, h]; ring
  rw [heq]
  exact abs_sub_transportInterp_le hdx dt dv (hlip j) i j

/-- Single-step linear interpolation error bound for the semi-discrete limit trajectory. -/
theorem abs_limitSemiTVPhi_sub_transportInterp_le {dt dx dv M : ℝ} {L : NNReal}
    {φ_in : ℝ → ℝ → ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (hφ : IsKineticInitData φ_in M L)
    (n : ℕ) (i j : ℤ) :
    |limitSemiTVPhi dt dv φ_in n j (posNode dx i - dt * velNode dv j) -
        transportInterp dt dx dv
          (fun i' j' ↦ limitSemiTVPhi dt dv φ_in n j' (posNode dx i')) i j| ≤
      2 * (L : ℝ) * dx := by
  have h1 := abs_sub_transportInterp_of_quad_lip hdx dt dv
    (limitSemiTV_isKineticInitData hdt hφ n).2.2 i j
  have hnn : 0 ≤ (L : ℝ) * dx := mul_nonneg L.coe_nonneg hdx.le
  linarith

/-- Sharp inductive spatial error bound with factor `L * n * dx` between the semi-discrete and
fully discrete limit schemes. -/
theorem abs_limitSemiTV_sub_limitFull_le_one_mul_dx {dt dx dv M : ℝ} {L : NNReal}
    {φ_in : ℝ → ℝ → ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (hφ : IsKineticInitData φ_in M L) :
    (∀ (n : ℕ) (i j : ℤ),
      |limitSemiTVPhi dt dv φ_in n j (posNode dx i) - limitFullPhi dt dx dv φ_in n i j| ≤
        (L : ℝ) * (n : ℝ) * dx) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ i : ℤ,
      |limitSemiTVMu dt dv φ_in n (posNode dx i) - limitFullMu dt dx dv φ_in n i| ≤
        (L : ℝ) * (n : ℝ) * dx) ∧
    (∀ i : ℤ,
      |limitSemiTVMu dt dv φ_in 0 (posNode dx i) - limitFullMu dt dx dv φ_in 0 i| ≤
        (L : ℝ) * dx) := by
  have hmu_step : ∀ (n : ℕ),
      (∀ i j : ℤ,
        |limitSemiTVPhi dt dv φ_in n j (posNode dx i) - limitFullPhi dt dx dv φ_in n i j| ≤
          (L : ℝ) * (n : ℝ) * dx) →
      ∀ i : ℤ,
        |limitSemiTVMu dt dv φ_in (n + 1) (posNode dx i) -
            limitFullMu dt dx dv φ_in (n + 1) i| ≤
          (L : ℝ) * ((n + 1 : ℕ) : ℝ) * dx := by
    intro n hphi i
    have hsemi := limitSemiTV_isKineticInitData (dt := dt) (dv := dv) hdt hφ n
    have hfull := limitFull_bounds (dt := dt) (dx := dx) (dv := dv) hdt hφ n
    have hb_semi : BddBelow (Set.range fun j : ℤ ↦
        limitSemiTVPhi dt dv φ_in n j (posNode dx i - dt * velNode dv j)) := by
      refine ⟨-M, ?_⟩; rintro _ ⟨j, rfl⟩
      have hb := (abs_le.mp (hsemi.1 j (posNode dx i - dt * velNode dv j))).1
      dsimp only; linarith [sq_nonneg (velNode dv j)]
    have hb_full : BddBelow (Set.range fun j : ℤ ↦
        transportInterp dt dx dv (limitFullPhi dt dx dv φ_in n) i j) := by
      refine ⟨-M, ?_⟩; rintro _ ⟨j, rfl⟩
      have h1 := (abs_le.mp (hfull.1 (footIndex dt dx dv i j) j)).1
      have h2 := (abs_le.mp (hfull.1 (footIndex dt dx dv i j - 1) j)).1
      have hm := min_le_transportInterp dt dx dv (limitFullPhi dt dx dv φ_in n) i j
      linarith [le_min (by linarith [sq_nonneg (velNode dv j)] :
          -M ≤ limitFullPhi dt dx dv φ_in n (footIndex dt dx dv i j) j)
        (by linarith [sq_nonneg (velNode dv j)] :
          -M ≤ limitFullPhi dt dx dv φ_in n (footIndex dt dx dv i j - 1) j)]
    simp only [limitSemiTVMu_succ, limitSemiTVStepMu_apply, semiTVMin_apply,
      limitFullMu_succ, limitFullStepMu_apply, fullMin_apply]
    refine abs_ciInf_sub_ciInf_le hb_semi hb_full fun j ↦ ?_
    have hint := abs_sub_transportInterp_of_quad_lip hdx dt dv hsemi.2.2 i j
    have hprop := abs_transportInterp_sub_le (dt := dt) (dx := dx) (dv := dv)
      (u := fun i' j' ↦ limitSemiTVPhi dt dv φ_in n j' (posNode dx i'))
      (w := limitFullPhi dt dx dv φ_in n) hphi i j
    exact (abs_sub_le _ _ _).trans ((add_le_add hint hprop).trans_eq (by push_cast; ring))
  have hphi_all : ∀ (n : ℕ) (i j : ℤ),
      |limitSemiTVPhi dt dv φ_in n j (posNode dx i) - limitFullPhi dt dx dv φ_in n i j| ≤
        (L : ℝ) * (n : ℝ) * dx := by
    intro n
    induction n with
    | zero =>
      intro i j
      simp [limitSemiTVPhi_zero, semiTVInitPhi_apply, limitFullPhi_zero, fullInitPhi_apply]
    | succ m ih =>
      intro i j
      have hsemi_m := limitSemiTV_isKineticInitData (dt := dt) (dv := dv) hdt hφ m
      have hint := abs_sub_transportInterp_of_quad_lip hdx dt dv hsemi_m.2.2 i j
      have hprop := abs_transportInterp_sub_le (dt := dt) (dx := dx) (dv := dv)
        (u := fun i' j' ↦ limitSemiTVPhi dt dv φ_in m j' (posNode dx i'))
        (w := limitFullPhi dt dx dv φ_in m) ih i j
      have hA : |(limitSemiTVPhi dt dv φ_in m j (posNode dx i - dt * velNode dv j) + dt) -
          (transportInterp dt dx dv (limitFullPhi dt dx dv φ_in m) i j + dt)| ≤
          (L : ℝ) * ((m + 1 : ℕ) : ℝ) * dx := by
        rw [add_sub_add_right_eq_sub]
        exact (abs_sub_le _ _ _).trans ((add_le_add hint hprop).trans_eq (by push_cast; ring))
      have hB : |((velNode dv j) ^ 2 / 2 + limitSemiTVMu dt dv φ_in (m + 1) (posNode dx i)) -
          ((velNode dv j) ^ 2 / 2 + limitFullMu dt dx dv φ_in (m + 1) i)| ≤
          (L : ℝ) * ((m + 1 : ℕ) : ℝ) * dx := by
        rw [add_sub_add_left_eq_sub]
        exact hmu_step m ih i
      simp only [limitSemiTVPhi_succ, limitSemiTVStepPhi_apply, semiTVCapM_apply,
        limitFullPhi_succ, limitFullStepPhi_apply, fullCapM_apply]
      exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le hA hB)
  refine ⟨hphi_all, fun n hn i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simpa only [Nat.succ_eq_add_one] using hmu_step m (hphi_all m) i
  · have hmu1 := hmu_step 0 (hphi_all 0) i
    simpa [limitSemiTVMu_succ, limitSemiTVStepMu_apply, semiTVMin_apply, limitSemiTVPhi_zero,
      semiTVInitPhi_apply, limitSemiTVMu_zero, semiTVInitMu_apply, limitFullMu_succ,
      limitFullStepMu_apply, limitFullPhi_zero, limitFullMu_zero, fullInitMu_apply] using hmu1

/-- Inductive spatial error bound `≤ 2 * L * n * dx` between the semi-discrete and fully discrete
limit schemes. -/
theorem abs_limitSemiTV_sub_limitFull_le_mul_dx {dt dx dv M : ℝ} {L : NNReal}
    {φ_in : ℝ → ℝ → ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (hφ : IsKineticInitData φ_in M L) :
    (∀ (n : ℕ) (i j : ℤ),
      |limitSemiTVPhi dt dv φ_in n j (posNode dx i) - limitFullPhi dt dx dv φ_in n i j| ≤
        2 * (L : ℝ) * (n : ℝ) * dx) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ i : ℤ,
      |limitSemiTVMu dt dv φ_in n (posNode dx i) - limitFullMu dt dx dv φ_in n i| ≤
        2 * (L : ℝ) * (n : ℝ) * dx) := by
  have h := abs_limitSemiTV_sub_limitFull_le_one_mul_dx (dv := dv) hdt hdx hφ
  refine ⟨fun n i j ↦ (h.1 n i j).trans ?_, fun n hn i ↦ (h.2.1 n hn i).trans ?_⟩ <;>
    { have hnn : 0 ≤ (L : ℝ) * (n : ℝ) * dx :=
        mul_nonneg (mul_nonneg L.coe_nonneg (Nat.cast_nonneg n)) hdx.le
      linarith }

/-- Spatial convergence error bound `≤ 2 * L * (N_t * dt) * (dx / dt)` on `1 ≤ n ≤ N_t`
between the semi-discrete and fully discrete limit schemes. -/
theorem limitSemiTV_sub_limitFull_le_convViscDx {dt dx dv M : ℝ} {L : NNReal}
    {φ_in : ℝ → ℝ → ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (hφ : IsKineticInitData φ_in M L)
    (N_t : ℕ) {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ N_t) (i j : ℤ) :
    |limitSemiTVMu dt dv φ_in n (posNode dx i) - limitFullMu dt dx dv φ_in n i| ≤
        2 * (L : ℝ) * timeNode dt N_t * (dx / dt) ∧
      |limitSemiTVPhi dt dv φ_in n j (posNode dx i) - limitFullPhi dt dx dv φ_in n i j| ≤
        2 * (L : ℝ) * timeNode dt N_t * (dx / dt) := by
  have h := abs_limitSemiTV_sub_limitFull_le_mul_dx (dv := dv) hdt.le hdx hφ
  have hn_le : (n : ℝ) ≤ (N_t : ℝ) := Nat.cast_le.mpr hn2
  have hrhs : 2 * (L : ℝ) * (n : ℝ) * dx ≤ 2 * (L : ℝ) * timeNode dt N_t * (dx / dt) := by
    rw [timeNode_apply, uniformTimeNode_apply]
    have hrewrite : 2 * (L : ℝ) * ((N_t : ℝ) * dt) * (dx / dt) =
        2 * (L : ℝ) * (N_t : ℝ) * dx := by field_simp [hdt.ne']
    rw [hrewrite]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn_le (mul_nonneg zero_le_two L.coe_nonneg)) hdx.le
  exact ⟨(h.2 n hn1 i).trans hrhs, (h.1 n i j).trans hrhs⟩

/-- Uniform convergence over all spatial and velocity grid indices `(i, j) ∈ ℤ²` of the fully
discrete limit scheme towards the semi-discrete limit scheme as `dx → 0⁺` (`n ≥ 1`). -/
theorem tendsto_limitFull_limitSemiTV_dx {dt dv M : ℝ} {L : NNReal} {φ_in : ℝ → ℝ → ℝ}
    (hdt : 0 < dt) (hφ : IsKineticInitData φ_in M L) {n : ℕ} (hn : 1 ≤ n) :
    TendstoUniformly
        (fun (dx : ℝ) (i : ℤ) ↦
          limitFullMu dt dx dv φ_in n i - limitSemiTVMu dt dv φ_in n (posNode dx i))
        0 (nhdsWithin 0 (Set.Ioi 0)) ∧
      TendstoUniformly
        (fun (dx : ℝ) (p : ℤ × ℤ) ↦
          limitFullPhi dt dx dv φ_in n p.1 p.2 -
            limitSemiTVPhi dt dv φ_in n p.2 (posNode dx p.1))
        0 (nhdsWithin 0 (Set.Ioi 0)) := by
  let C : ℝ := 2 * (L : ℝ) * (n : ℝ) + 1
  have hC : 0 < C := by positivity
  refine ⟨Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_,
    Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (div_pos hε hC)] with dx hdx i
    have hb := (abs_limitSemiTV_sub_limitFull_le_mul_dx (dv := dv) hdt.le hdx.1 hφ).2 n hn i
    rw [Real.dist_eq, Pi.zero_apply, zero_sub, abs_neg, abs_sub_comm]
    exact hb.trans_lt (by
      have h1 : 2 * (L : ℝ) * (n : ℝ) * dx < C * dx := by dsimp only [C]; nlinarith [hdx.1]
      exact h1.trans ((lt_div_iff₀' hC).mp hdx.2))
  · filter_upwards [Ioo_mem_nhdsGT (div_pos hε hC)] with dx hdx p
    have hb := (abs_limitSemiTV_sub_limitFull_le_mul_dx (dv := dv) hdt.le hdx.1 hφ).1 n p.1 p.2
    rw [Real.dist_eq, Pi.zero_apply, zero_sub, abs_neg, abs_sub_comm]
    exact hb.trans_lt (by
      have h1 : 2 * (L : ℝ) * (n : ℝ) * dx < C * dx := by dsimp only [C]; nlinarith [hdx.1]
      exact h1.trans ((lt_div_iff₀' hC).mp hdx.2))

end SpatialConvergence

section CommensurateTransport

private lemma posNode_sub_eq_of_dt_mul_dv_eq_dx {dt dx dv : ℝ} (hcomm : dt * dv = dx)
    (i j : ℤ) :
    posNode dx (i - j) = posNode dx i - dt * velNode dv j := by
  simp only [posNode_apply, uniformGridNode_apply, velNode_apply, Int.cast_sub]
  rw [← hcomm]; ring

/-- Under `0 < dx` and `dt * dv = dx`, the interpolation weight vanishes (`interpWeight = 0`),
the characteristic foot lands on grid index `i - j`, and `transportInterp` evaluates at the single
node `(i - j - 1, j)`. -/
theorem transportInterp_of_dt_mul_dv_eq_dx {dt dx dv : ℝ} (hdx : 0 < dx)
    (hcomm : dt * dv = dx) (φ : ℤ → ℤ → ℝ) (i j : ℤ) :
    shiftIndex dt dx dv j = j ∧
      footIndex dt dx dv i j = i - j ∧
      interpWeight dt dx dv j = 0 ∧
      posNode dx (i - j) = posNode dx i - dt * velNode dv j ∧
      transportInterp dt dx dv φ i j = φ (i - j - 1) j := by
  have hratio : velNode dv j * (dt / dx) = (j : ℝ) := by
    simp only [velNode_apply, uniformGridNode_apply]
    rw [show (j : ℝ) * dv * (dt / dx) = (j : ℝ) * ((dt * dv) / dx) by ring, hcomm,
      div_self hdx.ne', mul_one]
  have hshift : shiftIndex dt dx dv j = j := by
    rw [shiftIndex_apply, hratio, Int.floor_intCast]
  have hfoot : footIndex dt dx dv i j = i - j := by
    rw [footIndex_apply, hshift]
  have hw : interpWeight dt dx dv j = 0 := by
    rw [interpWeight_apply, hratio, hshift, sub_self]
  refine ⟨hshift, hfoot, hw, posNode_sub_eq_of_dt_mul_dv_eq_dx hcomm i j, ?_⟩
  rw [transportInterp_apply, hw, hfoot]
  ring

/-- Combining the jump-stability relation `dt ≤ dv ^ 2 / 2` with `dt * dv = dx` (`0 ≤ dv`) yields
the cubic mesh constraint `dx ≤ dv ^ 3 / 2`. -/
theorem dx_le_dv_cube_div_two_of_stab {dt dx dv : ℝ} (hdv : 0 ≤ dv)
    (hstab : dt ≤ dv ^ 2 / 2) (hcomm : dt * dv = dx) :
    dx ≤ dv ^ 3 / 2 := by
  have hmul := mul_le_mul_of_nonneg_right hstab hdv
  linarith [show dv ^ 2 / 2 * dv = dv ^ 3 / 2 by ring]

/-- Exact closed-form relation when `0 < dx` and `dt * dv = dx`: because `transportInterp` puts
weight `1 - α_j = 1` on `i_j - 1` when `α_j = 0`, `limitFullPhi` and `limitFullMu` coincide
identically with `limitSemiTVPhi` and `limitSemiTVMu` shifted by `-n` grid cells. -/
theorem limitFull_eq_shifted_limitSemiTV_of_dt_mul_dv_eq_dx {dt dx dv : ℝ} (hdx : 0 < dx)
    (hcomm : dt * dv = dx) (φ_in : ℝ → ℝ → ℝ) :
    (∀ (n : ℕ) (i j : ℤ),
      limitFullPhi dt dx dv φ_in n i j =
        limitSemiTVPhi dt dv φ_in n j (posNode dx (i - (n : ℤ)))) ∧
    (∀ (n : ℕ) (i : ℤ),
      limitFullMu dt dx dv φ_in (n + 1) i =
        limitSemiTVMu dt dv φ_in (n + 1) (posNode dx (i - ((n + 1 : ℕ) : ℤ)))) ∧
    (∀ i : ℤ,
      limitFullMu dt dx dv φ_in 0 i =
        limitSemiTVMu dt dv φ_in 0 (posNode dx (i - 1))) := by
  have hstep : ∀ n : ℕ,
      (∀ i j : ℤ,
        limitFullPhi dt dx dv φ_in n i j =
          limitSemiTVPhi dt dv φ_in n j (posNode dx (i - (n : ℤ)))) ∧
      (∀ i : ℤ,
        limitFullMu dt dx dv φ_in (n + 1) i =
          limitSemiTVMu dt dv φ_in (n + 1) (posNode dx (i - ((n + 1 : ℕ) : ℤ)))) := by
    intro n
    induction n with
    | zero =>
      have hphi0 : ∀ i j : ℤ,
          limitFullPhi dt dx dv φ_in 0 i j =
            limitSemiTVPhi dt dv φ_in 0 j (posNode dx (i - ((0 : ℕ) : ℤ))) := by
        intro i j
        simp [limitFullPhi_zero, fullInitPhi_apply, limitSemiTVPhi_zero, semiTVInitPhi_apply]
      refine ⟨hphi0, fun i ↦ ?_⟩
      simp only [limitFullMu_succ, limitFullStepMu_apply, fullMin_apply,
        limitSemiTVMu_succ, limitSemiTVStepMu_apply, semiTVMin_apply, zero_add, Nat.cast_one]
      congr 1; ext j
      rw [(transportInterp_of_dt_mul_dv_eq_dx hdx hcomm _ i j).2.2.2.2, hphi0]
      simp only [Nat.cast_zero, sub_zero]
      rw [show i - j - 1 = (i - 1) - j by ring,
        posNode_sub_eq_of_dt_mul_dv_eq_dx hcomm (i - 1) j]
    | succ m ih =>
      have hphi_succ : ∀ i j : ℤ,
          limitFullPhi dt dx dv φ_in (m + 1) i j =
            limitSemiTVPhi dt dv φ_in (m + 1) j (posNode dx (i - ((m + 1 : ℕ) : ℤ))) := by
        intro i j
        simp only [limitFullPhi_succ, limitFullStepPhi_apply, fullCapM_apply,
          limitSemiTVPhi_succ, limitSemiTVStepPhi_apply, semiTVCapM_apply]
        rw [(transportInterp_of_dt_mul_dv_eq_dx hdx hcomm _ i j).2.2.2.2, ih.1, ih.2]
        have hpos_eq : posNode dx (i - j - 1 - (m : ℤ)) =
            posNode dx (i - ((m + 1 : ℕ) : ℤ)) - dt * velNode dv j := by
          rw [show i - j - 1 - (m : ℤ) = (i - ((m + 1 : ℕ) : ℤ)) - j by push_cast; ring,
            posNode_sub_eq_of_dt_mul_dv_eq_dx hcomm (i - ((m + 1 : ℕ) : ℤ)) j]
        rw [hpos_eq]
      refine ⟨hphi_succ, fun i ↦ ?_⟩
      simp only [limitFullMu_succ, limitFullStepMu_apply, fullMin_apply,
        limitSemiTVMu_succ, limitSemiTVStepMu_apply, semiTVMin_apply]
      congr 1; ext j
      rw [(transportInterp_of_dt_mul_dv_eq_dx hdx hcomm _ i j).2.2.2.2, hphi_succ]
      have hpos_eq : posNode dx (i - j - 1 - ((m + 1 : ℕ) : ℤ)) =
          posNode dx (i - ((m + 1 + 1 : ℕ) : ℤ)) - dt * velNode dv j := by
        rw [show i - j - 1 - ((m + 1 : ℕ) : ℤ) = (i - ((m + 1 + 1 : ℕ) : ℤ)) - j by
            push_cast; ring,
          posNode_sub_eq_of_dt_mul_dv_eq_dx hcomm (i - ((m + 1 + 1 : ℕ) : ℤ)) j]
      rw [hpos_eq]
  refine ⟨fun n i j ↦ (hstep n).1 i j, fun n i ↦ (hstep n).2 i, fun i ↦ ?_⟩
  have hm := (hstep 0).2 i
  simpa [limitFullMu_succ, limitFullStepMu_apply, limitFullPhi_zero, limitFullMu_zero,
    fullInitMu_apply, limitSemiTVMu_succ, limitSemiTVStepMu_apply, semiTVMin_apply,
    limitSemiTVPhi_zero, semiTVInitPhi_apply, limitSemiTVMu_zero, semiTVInitMu_apply] using hm

/-- Counterexample showing that under the printed swapped weights in `transportInterp`, even when
`dt * dv = dx` (`dt = 1 / 2`, `dx = 1`, `dv = 2`) and `dt ≤ dv ^ 2 / 2`, `limitFullPhi` does not
equal unshifted `limitSemiTVPhi` at `posNode dx i` on smooth initial data. -/
theorem erratum_limitFull_ne_limitSemiTV_of_dt_mul_dv_eq_dx :
    let φ_in : ℝ → ℝ → ℝ := fun x v ↦ v ^ 2 / 2 + Real.cos (Real.pi * x)
    let L_pi : NNReal := ⟨Real.pi, Real.pi_nonneg⟩
    IsKineticInitData φ_in 1 L_pi ∧
      (∀ x : ℝ, LipschitzWith 0 (fun v ↦ φ_in x v - v ^ 2 / 2)) ∧
      (1 / 2 : ℝ) * 2 = 1 ∧
      (1 / 2 : ℝ) ≤ (2 : ℝ) ^ 2 / 2 ∧
      limitSemiTVPhi (1 / 2) 2 φ_in 1 0 (posNode 1 0) = 1 ∧
      limitFullPhi (1 / 2) 1 2 φ_in 1 0 0 = -1 ∧
      limitFullPhi (1 / 2) 1 2 φ_in 1 0 0 ≠
        limitSemiTVPhi (1 / 2) 2 φ_in 1 0 (posNode 1 0) := by
  let φ_in : ℝ → ℝ → ℝ := fun x v ↦ v ^ 2 / 2 + Real.cos (Real.pi * x)
  let L_pi : NNReal := ⟨Real.pi, Real.pi_nonneg⟩
  have hkin : IsKineticInitData φ_in 1 L_pi := by
    rw [isKineticInitData_iff]
    refine ⟨zero_lt_one, fun x v ↦ ?_, fun v ↦ ?_⟩
    · simpa [φ_in] using Real.abs_cos_le_one (Real.pi * x)
    · rw [lipschitzWith_iff_dist_le_mul]; intro x₁ x₂
      simp only [φ_in, add_sub_cancel_left, Real.dist_eq, L_pi]
      calc
        |Real.cos (Real.pi * x₁) - Real.cos (Real.pi * x₂)|
            ≤ |Real.pi * x₁ - Real.pi * x₂| := Real.abs_cos_sub_cos_le _ _
        _ = Real.pi * |x₁ - x₂| := by
            rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
  have hvlip : ∀ x : ℝ, LipschitzWith 0 (fun v ↦ φ_in x v - v ^ 2 / 2) := by
    intro x; rw [lipschitzWith_iff_dist_le_mul]; intro v₁ v₂; simp [φ_in]
  have h_lb_pt : ∀ x v : ℝ, -1 ≤ φ_in x v :=
    fun x v ↦ by
      have hbdd := ((isKineticInitData_iff φ_in 1 L_pi).mp hkin).2.1 x v
      linarith [(abs_le.mp hbdd).1, sq_nonneg v]
  have h_lb : ∃ C : ℝ, ∀ x v : ℝ, C ≤ φ_in x v := ⟨-1, h_lb_pt⟩
  have hmu_semi0 : limitSemiTVMu (1 / 2) 2 φ_in 1 0 = 1 := by
    simp only [limitSemiTVMu_succ, limitSemiTVStepMu_apply, semiTVMin_apply,
      limitSemiTVPhi_zero, semiTVInitPhi_apply]
    have hbdd : BddBelow (Set.range fun j : ℤ ↦ φ_in (0 - 1 / 2 * velNode 2 j) (velNode 2 j)) :=
      ⟨-1, by rintro _ ⟨j, rfl⟩; exact h_lb_pt _ _⟩
    refine le_antisymm ?_ (le_ciInf fun j ↦ ?_)
    · refine (ciInf_le hbdd 0).trans ?_
      simp [φ_in]
    · by_cases hj : j = 0
      · subst hj; simp [φ_in]
      · have hj1 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by
          have ha : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
          nlinarith [sq_abs (j : ℝ)]
        have hv : (velNode 2 j) ^ 2 / 2 = 2 * (j : ℝ) ^ 2 := by
          simp only [velNode_apply, uniformGridNode_apply]; ring
        have hc := Real.neg_one_le_cos (Real.pi * (0 - 1 / 2 * velNode 2 j))
        dsimp only [φ_in]
        linarith
  have hphi_semi : limitSemiTVPhi (1 / 2) 2 φ_in 1 0 (posNode 1 0) = 1 := by
    have hp0 : posNode 1 0 = 0 := by simp [posNode_apply]
    rw [hp0, limitSemiTVPhi_zero_eq_mu (by norm_num) h_lb 0 0, hmu_semi0]
  have hmu_semi_m1 : limitSemiTVMu (1 / 2) 2 φ_in 1 (-1) = -1 := by
    simp only [limitSemiTVMu_succ, limitSemiTVStepMu_apply, semiTVMin_apply,
      limitSemiTVPhi_zero, semiTVInitPhi_apply]
    have hbdd :
        BddBelow (Set.range fun j : ℤ ↦ φ_in (-1 - 1 / 2 * velNode 2 j) (velNode 2 j)) :=
      ⟨-1, by rintro _ ⟨j, rfl⟩; exact h_lb_pt _ _⟩
    refine le_antisymm ?_ (le_ciInf fun j ↦ ?_)
    · refine (ciInf_le hbdd 0).trans ?_
      simp [φ_in]
    · have hc := Real.neg_one_le_cos (Real.pi * (-1 - 1 / 2 * velNode 2 j))
      dsimp only [φ_in]
      linarith [sq_nonneg (velNode 2 j)]
  have hphi_full : limitFullPhi (1 / 2) 1 2 φ_in 1 0 0 = -1 := by
    rw [(limitFull_eq_shifted_limitSemiTV_of_dt_mul_dv_eq_dx zero_lt_one (by norm_num) φ_in).1
      1 0 0]
    have hp_m1 : posNode 1 (0 - (1 : ℕ)) = -1 := by
      simp [posNode_apply, uniformGridNode_apply]
    rw [hp_m1, limitSemiTVPhi_zero_eq_mu (by norm_num) h_lb 0 (-1), hmu_semi_m1]
  exact ⟨hkin, hvlip, by norm_num, by norm_num, hphi_semi, hphi_full,
    by rw [hphi_full, hphi_semi]; norm_num⟩

end CommensurateTransport

section VelocityRegularityAndBenchmark

/-- Inconsistency of the literal unshifted velocity-Lipschitz condition: no function `φ_in` can
simultaneously satisfy `|φ_in x v - v ^ 2 / 2| ≤ M` and be `L`-Lipschitz in `v` at any `x`. -/
theorem erratum_convVisc_literal_vel_lipschitz :
    ¬ ∃ (φ_in : ℝ → ℝ → ℝ) (M : ℝ) (L : NNReal),
      (∀ x v : ℝ, |φ_in x v - v ^ 2 / 2| ≤ M) ∧ ∃ x : ℝ, LipschitzWith L (φ_in x) := by
  rintro ⟨φ_in, M, L, hM, x, hLip⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x 0)
  let v : ℝ := 2 * (L : ℝ) + 2 * M + 2
  have hv_pos : 0 < v := by positivity
  have hd : |φ_in x v - φ_in x 0| ≤ (L : ℝ) * v := by
    have h1 := (lipschitzWith_iff_dist_le_mul.mp hLip) v 0
    simpa [Real.dist_eq, abs_of_pos hv_pos] using h1
  have hlo_v : v ^ 2 / 2 - M ≤ φ_in x v := by linarith [(abs_le.mp (hM x v)).1]
  have hhi_0 : φ_in x 0 ≤ M := by simpa using (abs_le.mp (hM x 0)).2
  have hdiff : v ^ 2 / 2 - 2 * M ≤ (L : ℝ) * v := by linarith [(le_abs_self _).trans hd]
  have hquad : 4 * M < v * (v - 2 * (L : ℝ)) := by
    have hv1 : 2 * M + 2 ≤ v := by dsimp only [v]; linarith [L.coe_nonneg]
    have hv2 : v - 2 * (L : ℝ) = 2 * M + 2 := by dsimp only [v]; ring
    rw [hv2]; nlinarith
  nlinarith

/-- On unbounded phase space `ℝ × ℝ`, `benchmarkInitData x_star v_star x v - v ^ 2 / 2` is neither
globally bounded nor globally velocity-Lipschitz, so `IsKineticInitData` cannot hold. -/
theorem erratum_benchmarkInitData_unbounded (x_star v_star : ℝ) :
    (¬ ∃ M : ℝ, ∀ x v : ℝ, |benchmarkInitData x_star v_star x v - v ^ 2 / 2| ≤ M) ∧
      (¬ ∃ (M : ℝ) (L : NNReal), IsKineticInitData (benchmarkInitData x_star v_star) M L) ∧
      (¬ ∃ L : NNReal,
        ∀ x : ℝ, LipschitzWith L (fun v ↦ benchmarkInitData x_star v_star x v - v ^ 2 / 2)) := by
  have hgrow : ∀ x v : ℝ, 36 ≤ v →
      2 * v ^ 2 + 31 ≤ benchmarkInitData x_star v_star x v - v ^ 2 / 2 := by
    intro x v hv
    have hq1 : 2 * v ^ 2 + 32 ≤ 3 * (v - 3) ^ 2 + 5 - v ^ 2 / 2 := by nlinarith
    have hq2 : 2 * v ^ 2 + 32 ≤ 5 * (v + 7) ^ 2 + 2 - v ^ 2 / 2 := by nlinarith
    have hmin : 2 * v ^ 2 + 32 + v ^ 2 / 2 ≤
        min (3 * (v - 3) ^ 2 + 5) (5 * (v + 7) ^ 2 + 2) :=
      le_min (by linarith) (by linarith)
    have hcos := Real.neg_one_le_cos (4 * Real.pi * x * v / (x_star * v_star))
    rw [benchmarkInitData_apply]
    linarith
  have hnoM : ¬ ∃ M : ℝ, ∀ x v : ℝ, |benchmarkInitData x_star v_star x v - v ^ 2 / 2| ≤ M := by
    rintro ⟨M, hM⟩
    let v : ℝ := max 36 (|M| + 1)
    have hv36 : 36 ≤ v := le_max_left _ _
    have hvM : M < 2 * v ^ 2 + 31 := by
      have h1 : |M| + 1 ≤ v := le_max_right _ _
      have h2 : M ≤ |M| := le_abs_self M
      nlinarith [abs_nonneg M]
    linarith [hgrow 0 v hv36, (abs_le.mp (hM 0 v)).2]
  refine ⟨hnoM, fun ⟨M, L, h⟩ ↦ hnoM ⟨M, ((isKineticInitData_iff _ M L).mp h).2.1⟩, ?_⟩
  rintro ⟨L, hLip⟩
  let v : ℝ := max 36 ((L : ℝ) + 200)
  have hv36 : 36 ≤ v := le_max_left _ _
  have hvL : (L : ℝ) + 200 ≤ v := le_max_right _ _
  have hv_pos : 0 < v := by linarith
  have hd := (lipschitzWith_iff_dist_le_mul.mp (hLip 0)) v 0
  simp only [Real.dist_eq, sub_zero, abs_of_pos hv_pos] at hd
  have h0 : benchmarkInitData x_star v_star 0 0 - 0 ^ 2 / 2 ≤ 33 := by
    rw [benchmarkInitData_apply]
    have hmin : min (3 * ((0 : ℝ) - 3) ^ 2 + 5) (5 * ((0 : ℝ) + 7) ^ 2 + 2) = 32 := by norm_num
    have hcos := Real.cos_le_one (4 * Real.pi * 0 * 0 / (x_star * v_star))
    rw [hmin]
    linarith
  have hlo := hgrow 0 v hv36
  have hle : 2 * v ^ 2 + 31 - 33 ≤ (L : ℝ) * v := by linarith [(le_abs_self _).trans hd]
  nlinarith [L.coe_nonneg]

/-- On the truncated computational domain `[-x_star, x_star] × [-v_star, v_star]` (`0 < x_star`,
`0 < v_star`), `benchmarkInitData` and its quadratic perturbation `benchmarkInitData - v ^ 2 / 2`
are uniformly bounded and Lipschitz on the box as well as in each variable separately. -/
theorem benchmarkInitData_bounded_and_lipschitz_on_box {x_star v_star : ℝ}
    (hx : 0 < x_star) (hv : 0 < v_star) :
    let B : Set (ℝ × ℝ) := Set.Icc (-x_star) x_star ×ˢ Set.Icc (-v_star) v_star
    let M_box : ℝ := 3 * (v_star + 3) ^ 2 + v_star ^ 2 / 2 + 6
    let L_x : NNReal := ⟨18 * Real.pi / (5 * x_star), by positivity⟩
    let L_v : NNReal := ⟨11 * v_star + 70 + 18 * Real.pi / (5 * v_star), by positivity⟩
    (∀ x ∈ Set.Icc (-x_star) x_star, ∀ v ∈ Set.Icc (-v_star) v_star,
      |benchmarkInitData x_star v_star x v - v ^ 2 / 2| ≤ M_box) ∧
    (∀ v ∈ Set.Icc (-v_star) v_star,
      LipschitzWith L_x (fun x ↦ benchmarkInitData x_star v_star x v - v ^ 2 / 2)) ∧
    (∀ x ∈ Set.Icc (-x_star) x_star,
      LipschitzOnWith L_v
        (fun v ↦ benchmarkInitData x_star v_star x v - v ^ 2 / 2)
        (Set.Icc (-v_star) v_star)) ∧
    LipschitzOnWith (L_x + L_v)
      (fun p : ℝ × ℝ ↦ benchmarkInitData x_star v_star p.1 p.2 - p.2 ^ 2 / 2) B := by
  intro B M_box L_x L_v
  have hcos_x : ∀ (x₁ x₂ v : ℝ), v ∈ Set.Icc (-v_star) v_star →
      |(9 / 10 : ℝ) * Real.cos (4 * Real.pi * x₁ * v / (x_star * v_star)) -
          (9 / 10 : ℝ) * Real.cos (4 * Real.pi * x₂ * v / (x_star * v_star))| ≤
        (L_x : ℝ) * |x₁ - x₂| := by
    intro x₁ x₂ v hv_mem
    have hv_abs : |v| ≤ v_star := abs_le.mpr hv_mem
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
    have hc := Real.abs_cos_sub_cos_le
      (4 * Real.pi * x₁ * v / (x_star * v_star)) (4 * Real.pi * x₂ * v / (x_star * v_star))
    have harg : |4 * Real.pi * x₁ * v / (x_star * v_star) -
        4 * Real.pi * x₂ * v / (x_star * v_star)| ≤
        (4 * Real.pi / x_star) * |x₁ - x₂| := by
      rw [show 4 * Real.pi * x₁ * v / (x_star * v_star) -
          4 * Real.pi * x₂ * v / (x_star * v_star) =
          (4 * Real.pi / (x_star * v_star)) * v * (x₁ - x₂) by ring,
        abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi / (x_star * v_star))]
      calc
        4 * Real.pi / (x_star * v_star) * |v| * |x₁ - x₂|
            ≤ 4 * Real.pi / (x_star * v_star) * v_star * |x₁ - x₂| := by gcongr
        _ = (4 * Real.pi / x_star) * |x₁ - x₂| := by field_simp [hv.ne', hx.ne']
    calc
      (9 / 10 : ℝ) * |Real.cos (4 * Real.pi * x₁ * v / (x_star * v_star)) -
          Real.cos (4 * Real.pi * x₂ * v / (x_star * v_star))|
          ≤ (9 / 10 : ℝ) * ((4 * Real.pi / x_star) * |x₁ - x₂|) :=
            mul_le_mul_of_nonneg_left (hc.trans harg) (by norm_num)
      _ = (18 * Real.pi / (5 * x_star)) * |x₁ - x₂| := by ring
      _ = (L_x : ℝ) * |x₁ - x₂| := rfl
  have hv_step : ∀ x ∈ Set.Icc (-x_star) x_star, ∀ v₁ ∈ Set.Icc (-v_star) v_star,
      ∀ v₂ ∈ Set.Icc (-v_star) v_star,
      |(benchmarkInitData x_star v_star x v₁ - v₁ ^ 2 / 2) -
          (benchmarkInitData x_star v_star x v₂ - v₂ ^ 2 / 2)| ≤
        (L_v : ℝ) * |v₁ - v₂| := by
    intro x hx_mem v₁ hv₁ v₂ hv₂
    have hx_abs : |x| ≤ x_star := abs_le.mpr hx_mem
    have hv₁_abs : |v₁| ≤ v_star := abs_le.mpr hv₁
    have hv₂_abs : |v₂| ≤ v_star := abs_le.mpr hv₂
    have hq1 : |(3 * (v₁ - 3) ^ 2 + 5) - (3 * (v₂ - 3) ^ 2 + 5)| ≤
        (10 * v_star + 70) * |v₁ - v₂| := by
      rw [show (3 * (v₁ - 3) ^ 2 + 5) - (3 * (v₂ - 3) ^ 2 + 5) =
          (3 * (v₁ + v₂ - 6)) * (v₁ - v₂) by ring, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_le]
      exact ⟨by linarith [hv₁.1, hv₂.1], by linarith [hv₁.2, hv₂.2]⟩
    have hq2 : |(5 * (v₁ + 7) ^ 2 + 2) - (5 * (v₂ + 7) ^ 2 + 2)| ≤
        (10 * v_star + 70) * |v₁ - v₂| := by
      rw [show (5 * (v₁ + 7) ^ 2 + 2) - (5 * (v₂ + 7) ^ 2 + 2) =
          (5 * (v₁ + v₂ + 14)) * (v₁ - v₂) by ring, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_le]
      exact ⟨by linarith [hv₁.1, hv₂.1], by linarith [hv₁.2, hv₂.2]⟩
    have hmin_v := (abs_min_sub_min_le_max _ _ _ _).trans (max_le hq1 hq2)
    have hsq_v : |v₁ ^ 2 / 2 - v₂ ^ 2 / 2| ≤ v_star * |v₁ - v₂| := by
      rw [show v₁ ^ 2 / 2 - v₂ ^ 2 / 2 = ((v₁ + v₂) / 2) * (v₁ - v₂) by ring, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_le]
      exact ⟨by linarith [hv₁.1, hv₂.1], by linarith [hv₁.2, hv₂.2]⟩
    have hcos_v : |(9 / 10 : ℝ) * Real.cos (4 * Real.pi * x * v₁ / (x_star * v_star)) -
        (9 / 10 : ℝ) * Real.cos (4 * Real.pi * x * v₂ / (x_star * v_star))| ≤
        (18 * Real.pi / (5 * v_star)) * |v₁ - v₂| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
      have hc := Real.abs_cos_sub_cos_le
        (4 * Real.pi * x * v₁ / (x_star * v_star)) (4 * Real.pi * x * v₂ / (x_star * v_star))
      have harg : |4 * Real.pi * x * v₁ / (x_star * v_star) -
          4 * Real.pi * x * v₂ / (x_star * v_star)| ≤
          (4 * Real.pi / v_star) * |v₁ - v₂| := by
        rw [show 4 * Real.pi * x * v₁ / (x_star * v_star) -
            4 * Real.pi * x * v₂ / (x_star * v_star) =
            (4 * Real.pi / (x_star * v_star)) * x * (v₁ - v₂) by ring,
          abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi / (x_star * v_star))]
        calc
          4 * Real.pi / (x_star * v_star) * |x| * |v₁ - v₂|
              ≤ 4 * Real.pi / (x_star * v_star) * x_star * |v₁ - v₂| := by gcongr
          _ = (4 * Real.pi / v_star) * |v₁ - v₂| := by field_simp [hx.ne', hv.ne']
      calc
        (9 / 10 : ℝ) * |Real.cos (4 * Real.pi * x * v₁ / (x_star * v_star)) -
            Real.cos (4 * Real.pi * x * v₂ / (x_star * v_star))|
            ≤ (9 / 10 : ℝ) * ((4 * Real.pi / v_star) * |v₁ - v₂|) :=
              mul_le_mul_of_nonneg_left (hc.trans harg) (by norm_num)
        _ = (18 * Real.pi / (5 * v_star)) * |v₁ - v₂| := by ring
    simp only [benchmarkInitData_apply]
    let m₁ := min (3 * (v₁ - 3) ^ 2 + 5) (5 * (v₁ + 7) ^ 2 + 2)
    let m₂ := min (3 * (v₂ - 3) ^ 2 + 5) (5 * (v₂ + 7) ^ 2 + 2)
    let c₁ := (9 / 10 : ℝ) * Real.cos (4 * Real.pi * x * v₁ / (x_star * v_star))
    let c₂ := (9 / 10 : ℝ) * Real.cos (4 * Real.pi * x * v₂ / (x_star * v_star))
    rw [show (m₁ + c₁ - v₁ ^ 2 / 2) - (m₂ + c₂ - v₂ ^ 2 / 2) =
        (m₁ - m₂) + (c₁ - c₂) - (v₁ ^ 2 / 2 - v₂ ^ 2 / 2) by ring]
    have htri : |(m₁ - m₂) + (c₁ - c₂) - (v₁ ^ 2 / 2 - v₂ ^ 2 / 2)| ≤
        |m₁ - m₂| + |c₁ - c₂| + |v₁ ^ 2 / 2 - v₂ ^ 2 / 2| := by
      linarith [abs_sub ((m₁ - m₂) + (c₁ - c₂)) (v₁ ^ 2 / 2 - v₂ ^ 2 / 2),
        abs_add_le (m₁ - m₂) (c₁ - c₂)]
    refine htri.trans ?_
    change |m₁ - m₂| + |c₁ - c₂| + |v₁ ^ 2 / 2 - v₂ ^ 2 / 2| ≤
      (11 * v_star + 70 + 18 * Real.pi / (5 * v_star)) * |v₁ - v₂|
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _ v hv_mem
    rw [benchmarkInitData_apply]
    have hmin_nn : 0 ≤ min (3 * (v - 3) ^ 2 + 5) (5 * (v + 7) ^ 2 + 2) :=
      le_min (by positivity) (by positivity)
    have hmin_hi : min (3 * (v - 3) ^ 2 + 5) (5 * (v + 7) ^ 2 + 2) ≤ 3 * (v_star + 3) ^ 2 + 5 :=
      (min_le_left _ _).trans (by nlinarith [hv_mem.1, hv_mem.2])
    have hv_sq : v ^ 2 ≤ v_star ^ 2 := by nlinarith [hv_mem.1, hv_mem.2]
    have hc_lo := Real.neg_one_le_cos (4 * Real.pi * x * v / (x_star * v_star))
    have hc_hi := Real.cos_le_one (4 * Real.pi * x * v / (x_star * v_star))
    rw [abs_le]
    exact ⟨by dsimp only [M_box]; linarith [sq_nonneg (v_star + 3), sq_nonneg v],
      by dsimp only [M_box]; linarith [sq_nonneg v]⟩
  · intro v hv_mem
    rw [lipschitzWith_iff_dist_le_mul]; intro x₁ x₂
    simp only [Real.dist_eq, benchmarkInitData_apply]
    simpa only [sub_sub_sub_cancel_right, add_sub_add_left_eq_sub] using hcos_x x₁ x₂ v hv_mem
  · intro x hx_mem
    rw [lipschitzOnWith_iff_dist_le_mul]; intro v₁ hv₁ v₂ hv₂
    simpa only [Real.dist_eq] using hv_step x hx_mem v₁ hv₁ v₂ hv₂
  · rw [lipschitzOnWith_iff_dist_le_mul]
    rintro ⟨x₁, v₁⟩ ⟨hx₁, hv₁⟩ ⟨x₂, v₂⟩ ⟨hx₂, hv₂⟩
    have hx_part : |(benchmarkInitData x_star v_star x₁ v₁ - v₁ ^ 2 / 2) -
        (benchmarkInitData x_star v_star x₂ v₁ - v₁ ^ 2 / 2)| ≤
        (L_x : ℝ) * dist (x₁, v₁) (x₂, v₂) := by
      have h1 : |(benchmarkInitData x_star v_star x₁ v₁ - v₁ ^ 2 / 2) -
          (benchmarkInitData x_star v_star x₂ v₁ - v₁ ^ 2 / 2)| ≤
          (L_x : ℝ) * |x₁ - x₂| := by
        simp only [benchmarkInitData_apply]
        simpa only [sub_sub_sub_cancel_right, add_sub_add_left_eq_sub] using hcos_x x₁ x₂ v₁ hv₁
      exact h1.trans (mul_le_mul_of_nonneg_left (by simp [Prod.dist_eq, Real.dist_eq])
        L_x.coe_nonneg)
    have hv_part : |(benchmarkInitData x_star v_star x₂ v₁ - v₁ ^ 2 / 2) -
        (benchmarkInitData x_star v_star x₂ v₂ - v₂ ^ 2 / 2)| ≤
        (L_v : ℝ) * dist (x₁, v₁) (x₂, v₂) :=
      (hv_step x₂ hx₂ v₁ hv₁ v₂ hv₂).trans (mul_le_mul_of_nonneg_left
        (by simp [Prod.dist_eq, Real.dist_eq]) L_v.coe_nonneg)
    rw [Real.dist_eq, NNReal.coe_add, add_mul]
    exact (abs_sub_le _ (benchmarkInitData x_star v_star x₂ v₁ - v₁ ^ 2 / 2) _).trans
      (add_le_add hx_part hv_part)

/-- Smooth global oscillatory initial datum
`v ^ 2 / 2 + (9 / 10) * cos(4 * π * x / x_star) * cos(4 * π * v / v_star)`. -/
def periodicCosInitData (x_star v_star x v : ℝ) : ℝ :=
  v ^ 2 / 2 +
    (9 / 10 : ℝ) * Real.cos (4 * Real.pi * x / x_star) * Real.cos (4 * Real.pi * v / v_star)

lemma periodicCosInitData_def :
    periodicCosInitData = fun x_star v_star x v ↦
      v ^ 2 / 2 +
        (9 / 10 : ℝ) * Real.cos (4 * Real.pi * x / x_star) *
          Real.cos (4 * Real.pi * v / v_star) := by
  rfl

@[simp, grind =] lemma periodicCosInitData_apply (x_star v_star x v : ℝ) :
    periodicCosInitData x_star v_star x v =
      v ^ 2 / 2 +
        (9 / 10 : ℝ) * Real.cos (4 * Real.pi * x / x_star) *
          Real.cos (4 * Real.pi * v / v_star) := by
  rfl

/-- Non-equilibrium global joint witness: for `0 < x_star`, `0 < v_star`, and `0 < dv`,
`periodicCosInitData x_star v_star` satisfies `IsKineticInitData`, `SatisfiesInitBounds` (via
`semiTVInitMu`), `SatisfiesDiscInitBounds` (via `fullInitMu`), and global `L`-Lipschitz regularity
in velocity of `v ↦ φ_in x v - v ^ 2 / 2`, while varying non-trivially in both `x` and `v`. -/
theorem periodicCosInitData_joint_witness {x_star v_star dv : ℝ}
    (hx : 0 < x_star) (hv : 0 < v_star) (hdv : 0 < dv) (dt dx : ℝ) :
    let φ_in := periodicCosInitData x_star v_star
    let L : NNReal :=
      ⟨max (18 * Real.pi / (5 * x_star)) (18 * Real.pi / (5 * v_star)), by positivity⟩
    let M_disc : ℝ := 1 + max |Real.log dv| |Real.log (Real.sqrt (2 * Real.pi) + dv)|
    IsKineticInitData φ_in 1 L ∧
      SatisfiesInitBounds φ_in (semiTVInitMu dt dv φ_in) dv M_disc L ∧
      SatisfiesDiscInitBounds φ_in (fullInitMu dt dx dv φ_in) dv M_disc L ∧
      (∀ x : ℝ, LipschitzWith L (fun v ↦ φ_in x v - v ^ 2 / 2)) ∧
      φ_in 0 0 ≠ φ_in (x_star / 4) 0 ∧
      φ_in 0 0 - 0 ^ 2 / 2 ≠ φ_in 0 (v_star / 4) - (v_star / 4) ^ 2 / 2 := by
  intro φ_in L M_disc
  have hkin : IsKineticInitData φ_in 1 L := by
    rw [isKineticInitData_iff]
    refine ⟨zero_lt_one, fun x v ↦ ?_, fun v ↦ ?_⟩
    · simp only [φ_in, periodicCosInitData_apply, add_sub_cancel_left, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
      have h1 := Real.abs_cos_le_one (4 * Real.pi * x / x_star)
      have h2 := Real.abs_cos_le_one (4 * Real.pi * v / v_star)
      nlinarith [abs_nonneg (Real.cos (4 * Real.pi * x / x_star))]
    · rw [lipschitzWith_iff_dist_le_mul]; intro x₁ x₂
      simp only [φ_in, periodicCosInitData_apply, add_sub_cancel_left, Real.dist_eq]
      rw [show (9 / 10 : ℝ) * Real.cos (4 * Real.pi * x₁ / x_star) *
            Real.cos (4 * Real.pi * v / v_star) -
          (9 / 10 : ℝ) * Real.cos (4 * Real.pi * x₂ / x_star) *
            Real.cos (4 * Real.pi * v / v_star) =
          (9 / 10 : ℝ) * Real.cos (4 * Real.pi * v / v_star) *
            (Real.cos (4 * Real.pi * x₁ / x_star) - Real.cos (4 * Real.pi * x₂ / x_star)) by ring,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
      have hcv := Real.abs_cos_le_one (4 * Real.pi * v / v_star)
      have hcx : |Real.cos (4 * Real.pi * x₁ / x_star) - Real.cos (4 * Real.pi * x₂ / x_star)| ≤
          (4 * Real.pi / x_star) * |x₁ - x₂| :=
        (Real.abs_cos_sub_cos_le _ _).trans_eq (by
          rw [show 4 * Real.pi * x₁ / x_star - 4 * Real.pi * x₂ / x_star =
              (4 * Real.pi / x_star) * (x₁ - x₂) by ring,
            abs_mul, abs_of_pos (by positivity)])
      have hL : 18 * Real.pi / (5 * x_star) ≤ (L : ℝ) := le_max_left _ _
      calc
        (9 / 10 : ℝ) * |Real.cos (4 * Real.pi * v / v_star)| *
            |Real.cos (4 * Real.pi * x₁ / x_star) - Real.cos (4 * Real.pi * x₂ / x_star)|
            ≤ (9 / 10 : ℝ) * 1 * ((4 * Real.pi / x_star) * |x₁ - x₂|) := by gcongr
        _ = (18 * Real.pi / (5 * x_star)) * |x₁ - x₂| := by ring
        _ ≤ (L : ℝ) * |x₁ - x₂| := mul_le_mul_of_nonneg_right hL (abs_nonneg _)
  have hvlip : ∀ x : ℝ, LipschitzWith L (fun v ↦ φ_in x v - v ^ 2 / 2) := by
    intro x; rw [lipschitzWith_iff_dist_le_mul]; intro v₁ v₂
    simp only [φ_in, periodicCosInitData_apply, add_sub_cancel_left, Real.dist_eq]
    rw [← mul_sub, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
    have hcx := Real.abs_cos_le_one (4 * Real.pi * x / x_star)
    have hcv : |Real.cos (4 * Real.pi * v₁ / v_star) - Real.cos (4 * Real.pi * v₂ / v_star)| ≤
        (4 * Real.pi / v_star) * |v₁ - v₂| :=
      (Real.abs_cos_sub_cos_le _ _).trans_eq (by
        rw [show 4 * Real.pi * v₁ / v_star - 4 * Real.pi * v₂ / v_star =
            (4 * Real.pi / v_star) * (v₁ - v₂) by ring,
          abs_mul, abs_of_pos (by positivity)])
    have hL : 18 * Real.pi / (5 * v_star) ≤ (L : ℝ) := le_max_right _ _
    calc
      (9 / 10 : ℝ) * |Real.cos (4 * Real.pi * x / x_star)| *
          |Real.cos (4 * Real.pi * v₁ / v_star) - Real.cos (4 * Real.pi * v₂ / v_star)|
          ≤ (9 / 10 : ℝ) * 1 * ((4 * Real.pi / v_star) * |v₁ - v₂|) := by gcongr
      _ = (18 * Real.pi / (5 * v_star)) * |v₁ - v₂| := by ring
      _ ≤ (L : ℝ) * |v₁ - v₂| := mul_le_mul_of_nonneg_right hL (abs_nonneg _)
  have hx_ne : φ_in 0 0 ≠ φ_in (x_star / 4) 0 := by
    simp only [φ_in, periodicCosInitData_apply]
    rw [show 4 * Real.pi * (x_star / 4) / x_star = Real.pi by field_simp [hx.ne']]
    simp only [mul_zero, zero_div, Real.cos_zero, mul_one, ne_eq, zero_pow, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_add, Real.cos_pi, mul_neg]
    norm_num
  have hv_ne : φ_in 0 0 - 0 ^ 2 / 2 ≠ φ_in 0 (v_star / 4) - (v_star / 4) ^ 2 / 2 := by
    simp only [φ_in, periodicCosInitData_apply, add_sub_cancel_left]
    rw [show 4 * Real.pi * (v_star / 4) / v_star = Real.pi by field_simp [hv.ne']]
    simp only [mul_zero, zero_div, Real.cos_zero, mul_one, Real.cos_pi, mul_neg, ne_eq]
    norm_num
  exact ⟨hkin, satisfiesInitBounds_semiTVInitMu hkin hdv dt,
    satisfiesDiscInitBounds_fullInitMu hkin hdv dt dx, hvlip, hx_ne, hv_ne⟩

/-- Exact preservation of quadratic equilibrium over `n ∈ [1, N_t]`: both the fully discrete AP
scheme and the fully discrete limit scheme have zero maximum deviation from `v_j ^ 2 / 2`. -/
theorem equilibrium_max_deviation_eq_zero {ε dt dx dv : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt)
    (hdv : 0 < dv) {N_t : ℕ} (hNt : 1 ≤ N_t) (i j : ℤ) :
    let S : Finset ℕ := Finset.Icc 1 N_t
    have hS : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hNt⟩⟩
    S.sup' hS (fun n ↦ |fullAPPhi ε dt dx dv (fun _ v ↦ v ^ 2 / 2) n i j -
        (velNode dv j) ^ 2 / 2|) = 0 ∧
      S.sup' hS (fun n ↦ |limitFullPhi dt dx dv (fun _ v ↦ v ^ 2 / 2) n i j -
        (velNode dv j) ^ 2 / 2|) = 0 := by
  intro S hS
  have hz1 : ∀ n : ℕ,
      |fullAPPhi ε dt dx dv (fun _ v ↦ v ^ 2 / 2) n i j - (velNode dv j) ^ 2 / 2| = 0 :=
    fun n ↦ by rw [(fullAP_eq_equilibrium hε hdt hdv n).1 i j, sub_self, abs_zero]
  have hz2 : ∀ n : ℕ,
      |limitFullPhi dt dx dv (fun _ v ↦ v ^ 2 / 2) n i j - (velNode dv j) ^ 2 / 2| = 0 :=
    fun n ↦ by rw [limitFull_eq_equilibrium hdt (fun _ _ ↦ rfl) n i j, sub_self, abs_zero]
  have hm1 : 1 ∈ S := Finset.mem_Icc.mpr ⟨le_rfl, hNt⟩
  exact ⟨le_antisymm (Finset.sup'_le hS _ fun n _ ↦ (hz1 n).le)
      ((hz1 1).symm.trans_le (Finset.le_sup' (fun n ↦
        |fullAPPhi ε dt dx dv (fun _ v ↦ v ^ 2 / 2) n i j - (velNode dv j) ^ 2 / 2|) hm1)),
    le_antisymm (Finset.sup'_le hS _ fun n _ ↦ (hz2 n).le)
      ((hz2 1).symm.trans_le (Finset.le_sup' (fun n ↦
        |limitFullPhi dt dx dv (fun _ v ↦ v ^ 2 / 2) n i j - (velNode dv j) ^ 2 / 2|) hm1))⟩

end VelocityRegularityAndBenchmark

section FundamentalActionKernel

/-- Closed-form kinetic action kernel between the origin and `(t, x)`:
`(3 / 2) * |x| ^ (2 / 3)` when `|x| ≤ t ^ (3 / 2)`, and `x ^ 2 / (2 * t ^ 2) + t` otherwise. -/
def fundamentalActionKernel (t x : ℝ) : ℝ :=
  if |x| ≤ t ^ ((3 : ℝ) / 2) then (3 / 2 : ℝ) * |x| ^ ((2 : ℝ) / 3)
  else x ^ 2 / (2 * t ^ 2) + t

lemma fundamentalActionKernel_def :
    fundamentalActionKernel = fun t x ↦
      if |x| ≤ t ^ ((3 : ℝ) / 2) then (3 / 2 : ℝ) * |x| ^ ((2 : ℝ) / 3)
      else x ^ 2 / (2 * t ^ 2) + t := by
  rfl

@[simp, grind =] lemma fundamentalActionKernel_apply (t x : ℝ) :
    fundamentalActionKernel t x =
      if |x| ≤ t ^ ((3 : ℝ) / 2) then (3 / 2 : ℝ) * |x| ^ ((2 : ℝ) / 3)
      else x ^ 2 / (2 * t ^ 2) + t := by
  rfl

/-- Non-negativity of `fundamentalActionKernel t x` for `0 ≤ t`. -/
theorem fundamentalActionKernel_nonneg {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    0 ≤ fundamentalActionKernel t x := by
  rw [fundamentalActionKernel_apply]
  split_ifs
  · exact mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg x) _)
  · positivity

/-- Continuity of the two regimes along the transition curve `|x| = t ^ (3 / 2)` for `0 < t`. -/
theorem fundamentalActionKernel_boundary_eq {t x : ℝ} (ht : 0 < t)
    (hx : |x| = t ^ ((3 : ℝ) / 2)) :
    (3 / 2 : ℝ) * |x| ^ ((2 : ℝ) / 3) = x ^ 2 / (2 * t ^ 2) + t := by
  have h1 : |x| ^ ((2 : ℝ) / 3) = t := by
    rw [hx, ← Real.rpow_mul ht.le]
    norm_num
  have h2 : x ^ 2 = t ^ 3 := by
    calc
      x ^ 2 = |x| ^ (2 : ℕ) := (sq_abs x).symm
      _ = (t ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) := by rw [hx]
      _ = t ^ (((3 : ℝ) / 2) * (2 : ℕ)) := (Real.rpow_mul_natCast ht.le _ 2).symm
      _ = t ^ (3 : ℕ) := by norm_num
  rw [h1, h2]
  field_simp [ht.ne']
  ring

/-- Long-time convergence of `fundamentalActionKernel t x` to the stationary cusp profile
`(3 / 2) * |x| ^ (2 / 3)` as `t → +∞`. -/
theorem tendsto_fundamentalActionKernel_atTop (x : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ fundamentalActionKernel t x)
      Filter.atTop (nhds ((3 / 2 : ℝ) * |x| ^ ((2 : ℝ) / 3))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (|x| ^ ((2 : ℝ) / 3))] with t ht
  have ht_nn : 0 ≤ t := (Real.rpow_nonneg (abs_nonneg x) _).trans ht
  have hx_le : |x| ≤ t ^ ((3 : ℝ) / 2) := by
    calc
      |x| = (|x| ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_mul (abs_nonneg x)]; norm_num
      _ ≤ t ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg x) _) ht (by norm_num)
  rw [fundamentalActionKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx_le h]

private lemma initVel_sq_add_kineticAction_eq {T : ℝ} (γ : KineticVelocityPath ℝ T) :
    γ.initVel ^ 2 / 2 + kineticAction γ =
      1 / 2 * (∑ k : Fin (γ.numJumps + 1), (γ.vel k) ^ 2) +
        ∑ k : Fin (γ.numJumps + 1), (if γ.vel k ≠ 0 then (1 : ℝ) else 0) * γ.segDur k := by
  rw [kineticAction_real_apply, KineticVelocityPath.initVel_apply,
    Fin.sum_univ_succ (fun k : Fin (γ.numJumps + 1) ↦ (γ.vel k) ^ 2)]
  ring

private lemma kernel_le_quad_div_add {t x s : ℝ} (ht : 0 < t) (hs0 : 0 < s) (hst : s ≤ t) :
    fundamentalActionKernel t x ≤ x ^ 2 / (2 * s ^ 2) + s := by
  rw [fundamentalActionKernel_apply]
  split_ifs with hx
  · let a : ℝ := |x| ^ ((1 : ℝ) / 3)
    have ha_nn : 0 ≤ a := Real.rpow_nonneg (abs_nonneg x) _
    have ha2 : a ^ (2 : ℕ) = |x| ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_mul_natCast (abs_nonneg x)]; norm_num
    have ha3 : a ^ (3 : ℕ) = |x| := by
      rw [← Real.rpow_mul_natCast (abs_nonneg x)]; norm_num
    have ha6 : a ^ 6 = x ^ 2 := by
      calc
        a ^ 6 = (a ^ 3) ^ 2 := by ring
        _ = |x| ^ 2 := by rw [ha3]
        _ = x ^ 2 := sq_abs x
    rw [← ha2, ← ha6]
    have hpos : 0 ≤ (s - a ^ 2) ^ 2 * (2 * s + a ^ 2) / (2 * s ^ 2) := by positivity
    have hdiff' : a ^ 6 / (2 * s ^ 2) + s - (3 / 2 : ℝ) * a ^ 2 =
        (s - a ^ 2) ^ 2 * (2 * s + a ^ 2) / (2 * s ^ 2) := by
      field_simp [hs0.ne']; ring
    linarith
  · have htx : t ^ ((3 : ℝ) / 2) ≤ |x| := (not_le.mp hx).le
    have ht3 : t ^ 3 ≤ x ^ 2 := by
      have hsq : (t ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) ≤ |x| ^ (2 : ℕ) :=
        pow_le_pow_left₀ (Real.rpow_nonneg ht.le _) htx 2
      have hpow : (t ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = t ^ (3 : ℕ) := by
        rw [← Real.rpow_mul_natCast ht.le]; norm_num
      rwa [hpow, sq_abs] at hsq
    have hdiff : (x ^ 2 / (2 * s ^ 2) + s) - (x ^ 2 / (2 * t ^ 2) + t) =
        (t - s) * (x ^ 2 * (t + s) - 2 * s ^ 2 * t ^ 2) / (2 * s ^ 2 * t ^ 2) := by
      field_simp [hs0.ne', ht.ne']; ring
    have hss : s ^ 2 + s ^ 2 ≤ t ^ 2 + t * s := by nlinarith
    have hnum : 2 * s ^ 2 * t ^ 2 ≤ x ^ 2 * (t + s) := by
      calc
        2 * s ^ 2 * t ^ 2 = t ^ 2 * (s ^ 2 + s ^ 2) := by ring
        _ ≤ t ^ 2 * (t ^ 2 + t * s) := mul_le_mul_of_nonneg_left hss (sq_nonneg t)
        _ = t ^ 3 * (t + s) := by ring
        _ ≤ x ^ 2 * (t + s) := mul_le_mul_of_nonneg_right ht3 (by positivity)
    have hnn : 0 ≤ (t - s) * (x ^ 2 * (t + s) - 2 * s ^ 2 * t ^ 2) / (2 * s ^ 2 * t ^ 2) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hnum)) (by positivity)
    linarith

private lemma fundamentalActionKernel_le_initVel_sq_add_kineticAction {t x : ℝ} (ht : 0 < t)
    (γ : KineticVelocityPath ℝ t) (hs0 : γ.startPos = 0) (hend : γ.endPos = x) :
    fundamentalActionKernel t x ≤ γ.initVel ^ 2 / 2 + kineticAction γ := by
  by_cases hx0 : x = 0
  · subst hx0
    have hk0 : fundamentalActionKernel t 0 = 0 := by
      rw [fundamentalActionKernel_apply, abs_zero,
        ite_eq_left_iff.mpr fun h ↦ absurd (Real.rpow_nonneg ht.le _) h,
        Real.zero_rpow (by norm_num), mul_zero]
    rw [hk0]
    exact add_nonneg (by positivity) (kineticAction_nonneg γ)
  · classical
    let S := Finset.univ.filter fun k : Fin (γ.numJumps + 1) ↦ γ.vel k ≠ 0
    let s := ∑ k ∈ S, γ.segDur k
    have hx_sum : x = ∑ k ∈ S, γ.vel k * γ.segDur k := by
      have h1 := hend.symm
      rw [kineticEndPos_real_apply, hs0, zero_add] at h1
      rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ γ.vel k ≠ 0)]
      have hz : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ γ.vel k ≠ 0), γ.vel k * γ.segDur k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hv0 : γ.vel k = 0 := not_not.mp (Finset.mem_filter.mp hk).2
          rw [hv0, zero_mul]
      rw [hz, add_zero]
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hx_sum
      exact hx0 hx_sum
    obtain ⟨k₀, hk₀S, hk₀_max⟩ := S.exists_max_image (fun k ↦ |γ.vel k|) hS_ne
    have hx_le : |x| ≤ |γ.vel k₀| * s := by
      calc
        |x| = |∑ k ∈ S, γ.vel k * γ.segDur k| := by rw [hx_sum]
        _ ≤ ∑ k ∈ S, |γ.vel k * γ.segDur k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ S, |γ.vel k| * γ.segDur k :=
            Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (γ.segDur_nonneg k)]
        _ ≤ ∑ k ∈ S, |γ.vel k₀| * γ.segDur k :=
            Finset.sum_le_sum fun k hk ↦
              mul_le_mul_of_nonneg_right (hk₀_max k hk) (γ.segDur_nonneg k)
        _ = |γ.vel k₀| * s := by rw [← Finset.mul_sum]
    have hs_nn : 0 ≤ s := Finset.sum_nonneg fun k _ ↦ γ.segDur_nonneg k
    have hs_pos : 0 < s := by
      rcases eq_or_lt_of_le hs_nn with hs_eq | hs_pos
      · exfalso
        have habs_pos : 0 < |x| := abs_pos.mpr hx0
        linarith [show |γ.vel k₀| * s = 0 by rw [← hs_eq, mul_zero]]
      · exact hs_pos
    have hs_le_t : s ≤ t :=
      (Finset.sum_le_univ_sum_of_nonneg γ.segDur_nonneg).trans_eq γ.sum_segDur
    have hv_sq : x ^ 2 / s ^ 2 ≤ (γ.vel k₀) ^ 2 := by
      have hdiv : |x| / s ≤ |γ.vel k₀| := (div_le_iff₀ hs_pos).mpr hx_le
      have hsq := pow_le_pow_left₀ (div_nonneg (abs_nonneg x) hs_pos.le) hdiv 2
      simpa only [div_pow, sq_abs] using hsq
    have hsum_sq : (γ.vel k₀) ^ 2 ≤ ∑ k : Fin (γ.numJumps + 1), (γ.vel k) ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (γ.vel k)) (Finset.mem_univ k₀)
    have hrun_eq :
        ∑ k : Fin (γ.numJumps + 1), (if γ.vel k ≠ 0 then (1 : ℝ) else 0) * γ.segDur k = s := by
      simp only [s, S, ite_mul, one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero,
        add_zero]
    refine (kernel_le_quad_div_add ht hs_pos hs_le_t).trans ?_
    rw [initVel_sq_add_kineticAction_eq, hrun_eq, show x ^ 2 / (2 * s ^ 2) = 1 / 2 * (x ^ 2 / s ^ 2)
      by ring]
    linarith

private lemma exists_originToPoint_path_action_eq {t x d : ℝ} (hx0 : x ≠ 0) (hd0 : 0 < d)
    (hdt : d < t) :
    ∃ γ : KineticVelocityPath ℝ t,
      γ.startPos = 0 ∧ γ.initVel = 0 ∧ γ.endPos = x ∧ γ.endVel = 0 ∧
        kineticAction γ = x ^ 2 / (2 * d ^ 2) + d := by
  let δ : ℝ := (t - d) / 2
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hw0 : x / d ≠ 0 := div_ne_zero hx0 hd0.ne'
  let γ : KineticVelocityPath ℝ t :=
    { startPos := 0
      numJumps := 2
      jumpTime := ![0, δ, δ + d]
      vel := ![0, x / d, 0]
      jumpTime_zero := rfl
      strictMono_jumpTime := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all; linarith
      jumpTime_last_le := by
        change δ + d ≤ t; dsimp only [δ]; linarith
      vel_ne := fun k ↦ by
        fin_cases k
        · exact hw0.symm
        · exact hw0 }
  have hs0 : γ.segDur 0 = δ := by
    simpa [γ] using γ.segDur_castSucc 0
  have hs1 : γ.segDur 1 = d := by
    have h1 := γ.segDur_castSucc 1
    simp only [γ, Fin.castSucc_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h1
    change γ.segDur 1 = d; linarith
  refine ⟨γ, rfl, by rw [KineticVelocityPath.initVel_apply]; rfl, ?_,
    by rw [KineticVelocityPath.endVel_apply]; rfl, ?_⟩
  · rw [kineticEndPos_real_apply, Fin.sum_univ_three, hs0, hs1]
    simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, zero_mul, zero_add, add_zero]
    exact div_mul_cancel₀ x hd0.ne'
  · rw [kineticAction_real_apply, Fin.sum_univ_two, Fin.sum_univ_three, hs1]
    have h0 : γ.vel 0 = 0 := rfl
    have h1 : γ.vel 1 = x / d := rfl
    have h2 : γ.vel 2 = 0 := rfl
    change 1 / 2 * ((γ.vel 1) ^ 2 + (γ.vel 2) ^ 2) +
      ((if γ.vel 0 ≠ 0 then (1 : ℝ) else 0) * γ.segDur 0 +
       (if γ.vel 1 ≠ 0 then (1 : ℝ) else 0) * d +
       (if γ.vel 2 ≠ 0 then (1 : ℝ) else 0) * γ.segDur 2) = x ^ 2 / (2 * d ^ 2) + d
    rw [h0, h1, h2, ite_eq_left_iff.mpr (fun h ↦ absurd hw0 h)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, one_mul, add_zero, zero_add,
      zero_pow two_ne_zero]
    field_simp [hd0.ne']

/-- Variational characterization of the fundamental-solution action kernel: for every `t > 0` and
`x : ℝ`, the infimum of `kineticAction γ` over continuous velocity-jump paths starting at `(0, 0)`
and ending at `(x, 0)` equals `fundamentalActionKernel t x`. -/
theorem sInf_originToPoint_kineticAction_eq_fundamentalActionKernel
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    sInf { c : ℝ | ∃ γ : KineticVelocityPath ℝ t,
      γ.startPos = 0 ∧ γ.initVel = 0 ∧ γ.endPos = x ∧ γ.endVel = 0 ∧ c = kineticAction γ } =
      fundamentalActionKernel t x := by
  let S := { c : ℝ | ∃ γ : KineticVelocityPath ℝ t,
    γ.startPos = 0 ∧ γ.initVel = 0 ∧ γ.endPos = x ∧ γ.endVel = 0 ∧ c = kineticAction γ }
  have hlower : ∀ c ∈ S, fundamentalActionKernel t x ≤ c := by
    rintro _ ⟨γ, hs0, hiv, hend, _, rfl⟩
    have h := fundamentalActionKernel_le_initVel_sq_add_kineticAction ht γ hs0 hend
    rw [hiv] at h
    linarith
  have hbdd : BddBelow S := ⟨fundamentalActionKernel t x, hlower⟩
  have hupper : ∀ ε : ℝ, 0 < ε → ∃ c ∈ S, c ≤ fundamentalActionKernel t x + ε := by
    intro ε hε
    by_cases hx0 : x = 0
    · subst hx0
      let γ := KineticVelocityPath.const ht.le (0 : ℝ) 0
      refine ⟨0, ⟨γ, KineticVelocityPath.const_startPos ht.le 0 0,
        KineticVelocityPath.const_initVel ht.le 0 0,
        by rw [KineticVelocityPath.const_endPos, smul_zero, add_zero],
        KineticVelocityPath.const_endVel ht.le 0 0,
        by rw [kineticAction_const]; simp⟩, ?_⟩
      linarith [fundamentalActionKernel_nonneg ht.le 0]
    · by_cases hxlt : |x| < t ^ ((3 : ℝ) / 2)
      · let d : ℝ := |x| ^ ((2 : ℝ) / 3)
        have hd0 : 0 < d := Real.rpow_pos_of_pos (abs_pos.mpr hx0) _
        have hdt : d < t := by
          calc
            d = |x| ^ ((2 : ℝ) / 3) := rfl
            _ < (t ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) :=
                Real.rpow_lt_rpow (abs_nonneg x) hxlt (by norm_num)
            _ = t := by rw [← Real.rpow_mul ht.le]; norm_num
        obtain ⟨γ, hs, hi, he, hv, hact⟩ := exists_originToPoint_path_action_eq hx0 hd0 hdt
        have hd_val : x ^ 2 / (2 * d ^ 2) + d = fundamentalActionKernel t x := by
          let a : ℝ := |x| ^ ((1 : ℝ) / 3)
          have ha2 : a ^ (2 : ℕ) = d := by
            dsimp only [a, d]; rw [← Real.rpow_mul_natCast (abs_nonneg x)]; norm_num
          have ha3 : a ^ (3 : ℕ) = |x| := by
            dsimp only [a]; rw [← Real.rpow_mul_natCast (abs_nonneg x)]; norm_num
          have ha6 : x ^ 2 = a ^ 6 := by
            rw [← sq_abs, ← ha3]; ring
          rw [fundamentalActionKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd hxlt.le h]
          change x ^ 2 / (2 * d ^ 2) + d = (3 / 2 : ℝ) * d
          have ha0 : a ≠ 0 := by
            intro h0; rw [h0] at ha2; norm_num at ha2; linarith
          rw [ha6, ← ha2]
          field_simp [ha0]; ring
        exact ⟨kineticAction γ, ⟨γ, hs, hi, he, hv, rfl⟩, by linarith⟩
      · have hkern : fundamentalActionKernel t x = x ^ 2 / (2 * t ^ 2) + t := by
          rcases eq_or_lt_of_le (not_lt.mp hxlt) with heq | hgt
          · rw [fundamentalActionKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd heq.symm.le h]
            exact fundamentalActionKernel_boundary_eq ht heq.symm
          · rw [fundamentalActionKernel_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge]
        let δ : ℝ := min (t / 2) (ε * t ^ 3 / (4 * x ^ 2 + 1))
        have hδ_pos : 0 < δ := lt_min (half_pos ht) (by positivity)
        have hδ_half : δ ≤ t / 2 := min_le_left _ _
        have hδ_eps : δ ≤ ε * t ^ 3 / (4 * x ^ 2 + 1) := min_le_right _ _
        let d : ℝ := t - δ
        have hd_lo : t / 2 ≤ d := by dsimp only [d]; linarith
        have hd0 : 0 < d := lt_of_lt_of_le (half_pos ht) hd_lo
        have hdt : d < t := by dsimp only [d]; linarith
        obtain ⟨γ, hs, hi, he, hv, hact⟩ := exists_originToPoint_path_action_eq hx0 hd0 hdt
        have hd_sq : t ^ 2 / 4 ≤ d ^ 2 := by nlinarith
        have hgap : (x ^ 2 / (2 * d ^ 2) + d) - (x ^ 2 / (2 * t ^ 2) + t) ≤ ε := by
          have h1 : (x ^ 2 / (2 * d ^ 2) + d) - (x ^ 2 / (2 * t ^ 2) + t) ≤
              x ^ 2 * (t + d) * δ / (2 * d ^ 2 * t ^ 2) := by
            have hident : (x ^ 2 / (2 * d ^ 2) + d) - (x ^ 2 / (2 * t ^ 2) + t) =
                x ^ 2 * (t ^ 2 - d ^ 2) / (2 * d ^ 2 * t ^ 2) - (t - d) := by
              field_simp [hd0.ne', ht.ne']; ring
            have ht2d2 : t ^ 2 - d ^ 2 = (t + d) * δ := by dsimp only [d]; ring
            have htd : t - d = δ := by dsimp only [d]; ring
            rw [ht2d2, htd, ← mul_assoc] at hident
            linarith
          have h2 : x ^ 2 * (t + d) * δ / (2 * d ^ 2 * t ^ 2) ≤ 4 * x ^ 2 * δ / t ^ 3 := by
            have hnum : x ^ 2 * (t + d) * δ ≤ x ^ 2 * (2 * t) * δ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg x)) hδ_pos.le
            have hden : 2 * (t ^ 2 / 4) * t ^ 2 ≤ 2 * d ^ 2 * t ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
            calc
              x ^ 2 * (t + d) * δ / (2 * d ^ 2 * t ^ 2)
                  ≤ x ^ 2 * (2 * t) * δ / (2 * (t ^ 2 / 4) * t ^ 2) :=
                    div_le_div₀ (by positivity) hnum (by positivity) hden
              _ = 4 * x ^ 2 * δ / t ^ 3 := by field_simp [ht.ne']
          have h3 : 4 * x ^ 2 * δ / t ^ 3 ≤ ε := by
            calc
              4 * x ^ 2 * δ / t ^ 3 ≤ (4 * x ^ 2 + 1) * δ / t ^ 3 := by gcongr; linarith
              _ ≤ (4 * x ^ 2 + 1) * (ε * t ^ 3 / (4 * x ^ 2 + 1)) / t ^ 3 := by gcongr
              _ = ε := by field_simp [ht.ne', (by positivity : (4 * x ^ 2 + 1) ≠ 0)]
          exact h1.trans (h2.trans h3)
        exact ⟨kineticAction γ, ⟨γ, hs, hi, he, hv, rfl⟩, by linarith⟩
  obtain ⟨c₁, hc₁S, _⟩ := hupper 1 zero_lt_one
  refine le_antisymm ?_ (le_csInf ⟨c₁, hc₁S⟩ hlower)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨c, hcS, hcle⟩ := hupper (ε / 2) (half_pos hε)
  exact (csInf_le hbdd hcS).trans_lt (by linarith)

/-- Variational characterization with Gaussian initial velocity penalty `γ.initVel ^ 2 / 2`:
for every `t > 0` and `x : ℝ`, minimizing `γ.initVel ^ 2 / 2 + kineticAction γ` over paths
starting at `0` with arbitrary initial velocity and ending at `(x, 0)` also yields
`fundamentalActionKernel t x`. -/
theorem sInf_originGaussian_kineticAction_eq_fundamentalActionKernel
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    sInf { c : ℝ | ∃ γ : KineticVelocityPath ℝ t,
      γ.startPos = 0 ∧ γ.endPos = x ∧ γ.endVel = 0 ∧ c = γ.initVel ^ 2 / 2 + kineticAction γ } =
      fundamentalActionKernel t x := by
  let S₀ := { c : ℝ | ∃ γ : KineticVelocityPath ℝ t,
    γ.startPos = 0 ∧ γ.initVel = 0 ∧ γ.endPos = x ∧ γ.endVel = 0 ∧ c = kineticAction γ }
  let S_g := { c : ℝ | ∃ γ : KineticVelocityPath ℝ t,
    γ.startPos = 0 ∧ γ.endPos = x ∧ γ.endVel = 0 ∧ c = γ.initVel ^ 2 / 2 + kineticAction γ }
  have hsub : S₀ ⊆ S_g := by
    rintro c ⟨γ, hs, hi, he, hv, rfl⟩
    exact ⟨γ, hs, he, hv, by rw [hi]; ring⟩
  have hlower : ∀ c ∈ S_g, fundamentalActionKernel t x ≤ c := by
    rintro _ ⟨γ, hs, he, _, rfl⟩
    exact fundamentalActionKernel_le_initVel_sq_add_kineticAction ht γ hs he
  have hS₀_ne : S₀.Nonempty := by
    by_cases hx0 : x = 0
    · subst hx0
      let γ := KineticVelocityPath.const ht.le (0 : ℝ) 0
      exact ⟨0, γ, KineticVelocityPath.const_startPos ht.le 0 0,
        KineticVelocityPath.const_initVel ht.le 0 0,
        by rw [KineticVelocityPath.const_endPos, smul_zero, add_zero],
        KineticVelocityPath.const_endVel ht.le 0 0,
        by rw [kineticAction_const]; simp⟩
    · obtain ⟨γ, hs, hi, he, hv, _⟩ :=
        exists_originToPoint_path_action_eq hx0 (half_pos ht) (half_lt_self ht)
      exact ⟨kineticAction γ, γ, hs, hi, he, hv, rfl⟩
  refine le_antisymm ?_ (le_csInf (hS₀_ne.mono hsub) hlower)
  calc
    sInf S_g ≤ sInf S₀ := csInf_le_csInf ⟨fundamentalActionKernel t x, hlower⟩ hS₀_ne hsub
    _ = fundamentalActionKernel t x :=
        sInf_originToPoint_kineticAction_eq_fundamentalActionKernel ht x

end FundamentalActionKernel

end Papers.arxiv_2509_10323
