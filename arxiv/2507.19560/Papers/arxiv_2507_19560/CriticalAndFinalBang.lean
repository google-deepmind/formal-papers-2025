module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ríos-Monje, C. A. Plata, D.
   Guéry-Odelin, A. Prados, "Time-optimal synchronisation to self-sustained oscillations under
   bounded control", arXiv:2507.19560, https://arxiv.org/abs/2507.19560, DOI:
   https://doi.org/10.1103/ydzs-l1zd. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19560.PontryaginModel

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Critical Trajectories and Final Bang Signs for Driven Liénard Oscillators

Formalizes Main Results 3 and 4 and their Appendix proofs from `arXiv:2507.19560v2`:

1. **Critical trajectories and `x₁`-axis switching equivalence (Main Result 3)**:
   `Papers.arxiv_2507_19560.IsCriticalTrajectory` characterizes PMP extremals terminating at
   the horizontal extreme points `(±x_lc^max, 0)` of the limit cycle. Along any critical
   trajectory, `p₂(tf) = 0`, `p₀ = 0`, and `p₁(tf) ≠ 0`, so every switching time `ts ∈ [0, tf]`
   (`p₂(ts) = 0`) lies on the `x₁`-axis (`x₂(ts) = 0`), and conversely every `x₁`-axis crossing
   where `V'(x₁(ts)) ≠ F(ts)` is a switching point with non-vanishing derivative
   `ṗ₂(ts) = -p₁(ts)`.
2. **Sign of the final bang (Main Result 4, Eqs. (17)–(21))**:
   First-order expansion of `χ_lc(x(t))` near `tf` determines `sgn(Ff) = -sgn(x₂f)` outside the
   limit cycle and `sgn(Ff) = sgn(x₂f)` inside when `x₂f ≠ 0`; second-order expansion at the
   horizontal extreme points `(±x_lc^max, 0)` determines the final bang from `sgn(x₂(tf⁻))` and
   yields `BL+` (`Ff = +K` at `(-x_lc^max, 0)`) and `BR-` (`Ff = -K` at `(+x_lc^max, 0)`) in the
   small-bound regime `K < V'(x_lc^max)`.

## Main declarations

* `Papers.arxiv_2507_19560.IsCriticalTrajectory`: PMP extremal terminating at `(±x_lc^max, 0)`.
* `Papers.arxiv_2507_19560.IsCriticalTrajectory.terminal_p2_and_p0_eq_zero`: `p₂(tf) = 0`,
  `p₀ = 0`, and `p₁(tf) ≠ 0`.
* `Papers.arxiv_2507_19560.IsCriticalTrajectory.snd_eq_zero_of_p2_eq_zero` and
  `Papers.arxiv_2507_19560.IsCriticalTrajectory.p2_eq_zero_of_snd_eq_zero`: Main Result 3.
* `Papers.arxiv_2507_19560.terminal_bang_sign_of_exterior_of_snd_ne_zero` and
  `Papers.arxiv_2507_19560.terminal_bang_sign_of_interior_of_snd_ne_zero`: Main Result 4 for
  non-extreme terminal states (`x₂f ≠ 0`).
* `Papers.arxiv_2507_19560.second_order_terminal_chi_sign`,
  `Papers.arxiv_2507_19560.terminal_bang_sign_of_exterior_at_extreme`,
  `Papers.arxiv_2507_19560.terminal_bang_sign_of_interior_at_extreme`, and
  `Papers.arxiv_2507_19560.small_bound_extreme_terminal_bang`: Main Result 4 at the extreme
  points `(±x_lc^max, 0)`.

## Source correspondence

* `main.tex` (`arXiv:2507.19560v2`):
  Main Result 3 (`main.tex:195`), Main Result 4 (`main.tex:196-198`), and Appendix Eqs.
  `(17)–(21)` (`main.tex:345-380`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2507_19560

/-! ### 1. Critical Trajectories and `x₁`-Axis Switching Equivalence (Main Result 3) -/

/-- A PMP extremal trajectory is *critical* (Main Result 3, `Eq. (11b)` of `arXiv:2507.19560v2`)
if it terminates at one of the horizontal extreme points `(±x_lc^max, 0)` of the limit cycle. -/
@[nolint defsWithUnderscore]
def IsCriticalTrajectory (μ : ℝ) (h V : ℝ → ℝ) [ODE.IsLienard μ h V]
    (lc : LimitCycleDefiningFunction μ h V) (K tf : ℝ)
    (x p : ℝ → EuclideanSpace ℝ (Fin 2)) (F : ℝ → ℝ) (p₀ : ℝ) : Prop :=
  IsPMPExtremal μ h V lc K tf x p F p₀ ∧
    (x tf = ODE.vec2 lc.xMax 0 ∨ x tf = ODE.vec2 (-lc.xMax) 0)

@[simp] theorem isCriticalTrajectory_iff {μ : ℝ} {h V : ℝ → ℝ} [ODE.IsLienard μ h V]
    {lc : LimitCycleDefiningFunction μ h V} {K tf : ℝ}
    {x p : ℝ → EuclideanSpace ℝ (Fin 2)} {F : ℝ → ℝ} {p₀ : ℝ} :
    IsCriticalTrajectory μ h V lc K tf x p F p₀ ↔
      IsPMPExtremal μ h V lc K tf x p F p₀ ∧
        (x tf = ODE.vec2 lc.xMax 0 ∨ x tf = ODE.vec2 (-lc.xMax) 0) := Iff.rfl

theorem isCriticalTrajectory_def (μ : ℝ) (h V : ℝ → ℝ) [ODE.IsLienard μ h V]
    (lc : LimitCycleDefiningFunction μ h V) (K tf : ℝ)
    (x p : ℝ → EuclideanSpace ℝ (Fin 2)) (F : ℝ → ℝ) (p₀ : ℝ) :
    IsCriticalTrajectory μ h V lc K tf x p F p₀ =
      (IsPMPExtremal μ h V lc K tf x p F p₀ ∧
        (x tf = ODE.vec2 lc.xMax 0 ∨ x tf = ODE.vec2 (-lc.xMax) 0)) :=
  propext (isCriticalTrajectory_iff (lc := lc))

namespace IsCriticalTrajectory

variable {μ : ℝ} {h V : ℝ → ℝ} [ODE.IsLienard μ h V]
  {lc : LimitCycleDefiningFunction μ h V} {K tf : ℝ}
  {x p : ℝ → EuclideanSpace ℝ (Fin 2)} {F : ℝ → ℝ} {p₀ : ℝ}

/-- At the terminal time of a critical trajectory, `p₂(tf) = 0`, `p₀ = 0`, and `p₁(tf) ≠ 0`
(`Eq. (11b)` of `arXiv:2507.19560v2`). -/
theorem terminal_p2_and_p0_eq_zero (hcrit : IsCriticalTrajectory μ h V lc K tf x p F p₀) :
    p tf 1 = 0 ∧ p₀ = 0 ∧ p tf 0 ≠ 0 := by
  obtain ⟨hext, hext_pt⟩ := hcrit
  have hx_coord : x tf 1 = 0 ∧ x tf 0 ≠ 0 := by
    rcases hext_pt with hr | hl
    · rw [hr]; simp [lc.xMax_pos.ne']
    · rw [hl]; simp [lc.xMax_pos.ne']
  have hdV_ne : deriv V (x tf 0) ≠ 0 :=
    (ODE.deriv_V_eq_zero_iff μ h V).not.mpr hx_coord.2
  have htrans := hext.transversality
  rw [ODE.inner_vec2] at htrans
  simp only [ODE.lienardField_zero_coord, ODE.lienardField_one_coord, hx_coord.1] at htrans
  have hp2 : p tf 1 = 0 := by
    have hmul : p tf 1 * (-deriv V (x tf 0)) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (neg_ne_zero.mpr hdV_ne)
  have htf_mem : tf ∈ Icc 0 tf := ⟨hext.tf_pos.le, le_rfl⟩
  have hham := hext.hamiltonian_zero tf htf_mem
  rw [pontryaginHamiltonian_apply, hx_coord.1, hp2] at hham
  have hp0 : p₀ = 0 := by linarith
  have hp_ne : p tf ≠ 0 := (hext.nontrivial tf htf_mem).resolve_right (not_not.mpr hp0)
  have hp1_ne : p tf 0 ≠ 0 := fun hp1 ↦
    hp_ne (ODE.vec2_ext_iff.mpr ⟨by simpa using hp1, by simpa using hp2⟩)
  exact ⟨hp2, hp0, hp1_ne⟩

/-- **Main Result 3 (forward, `arXiv:2507.19560v2`)**: along a critical trajectory, every
switching time `ts ∈ [0, tf]` where `p₂(ts) = 0` lies on the `x₁`-axis (`x₂(ts) = 0`). -/
theorem snd_eq_zero_of_p2_eq_zero (hcrit : IsCriticalTrajectory μ h V lc K tf x p F p₀)
    {ts : ℝ} (hts : ts ∈ Icc 0 tf) (hp2 : p ts 1 = 0) :
    x ts 1 = 0 := by
  have hp0 : p₀ = 0 := hcrit.terminal_p2_and_p0_eq_zero.2.1
  have hp_ne : p ts ≠ 0 := (hcrit.1.nontrivial ts hts).resolve_right (not_not.mpr hp0)
  have hp1_ne : p ts 0 ≠ 0 := fun hp1 ↦
    hp_ne (ODE.vec2_ext_iff.mpr ⟨by simpa using hp1, by simpa using hp2⟩)
  have hham := hcrit.1.hamiltonian_zero ts hts
  rw [pontryaginHamiltonian_apply, hp2, hp0] at hham
  have hmul : p ts 0 * x ts 1 = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left hp1_ne

/-- **Main Result 3 (converse, `arXiv:2507.19560v2`)**: along a critical trajectory, every
crossing `ts ∈ [0, tf]` of the `x₁`-axis (`x₂(ts) = 0`) with `V'(x₁(ts)) ≠ F(ts)` is a switching
point (`p₂(ts) = 0`). -/
theorem p2_eq_zero_of_snd_eq_zero (hcrit : IsCriticalTrajectory μ h V lc K tf x p F p₀)
    {ts : ℝ} (hts : ts ∈ Icc 0 tf) (hx2 : x ts 1 = 0) (hne : deriv V (x ts 0) ≠ F ts) :
    p ts 1 = 0 := by
  have hp0 : p₀ = 0 := hcrit.terminal_p2_and_p0_eq_zero.2.1
  have hham := hcrit.1.hamiltonian_zero ts hts
  rw [pontryaginHamiltonian_apply, hx2, hp0] at hham
  have hmul : p ts 1 * (-deriv V (x ts 0) + F ts) = 0 := by linarith
  refine (mul_eq_zero.mp hmul).resolve_right ?_
  intro hzero
  apply hne
  linarith

/-- **Main Result 3 (`arXiv:2507.19560v2`)**: along a critical trajectory, at any time
`ts ∈ [0, tf]` with `V'(x₁(ts)) ≠ F(ts)`, switching (`p₂(ts) = 0`) is equivalent to lying on the
`x₁`-axis (`x₂(ts) = 0`). -/
theorem p2_eq_zero_iff_snd_eq_zero (hcrit : IsCriticalTrajectory μ h V lc K tf x p F p₀)
    {ts : ℝ} (hts : ts ∈ Icc 0 tf) (hne : deriv V (x ts 0) ≠ F ts) :
    p ts 1 = 0 ↔ x ts 1 = 0 :=
  ⟨hcrit.snd_eq_zero_of_p2_eq_zero hts, fun hx2 ↦ hcrit.p2_eq_zero_of_snd_eq_zero hts hx2 hne⟩

/-- Corollary of Main Result 3: along a critical trajectory, any `x₁`-axis crossing
`ts ∈ [0, tf]` (`x₂(ts) = 0`) in the region `K < |V'(x₁(ts))|` is automatically a switching point
(`p₂(ts) = 0`). -/
theorem p2_eq_zero_of_snd_eq_zero_of_lt_abs_deriv_V
    (hcrit : IsCriticalTrajectory μ h V lc K tf x p F p₀)
    {ts : ℝ} (hts : ts ∈ Icc 0 tf) (hx2 : x ts 1 = 0) (hK : K < |deriv V (x ts 0)|) :
    p ts 1 = 0 := by
  have hne : deriv V (x ts 0) ≠ F ts := by
    intro heq
    have hbd := hcrit.1.control_bound ts hts
    rw [← heq] at hbd
    linarith
  exact hcrit.p2_eq_zero_of_snd_eq_zero hts hx2 hne

/-- At any interior switching time `ts ∈ (0, tf)` (`p₂(ts) = 0`) along a critical trajectory, `p₂`
is differentiable at `ts` with nonzero derivative `ṗ₂(ts) = -p₁(ts) ≠ 0`, so `p₂` strictly changes
sign across `ts`. -/
theorem strict_sign_change_at_interior_switch
    (hcrit : IsCriticalTrajectory μ h V lc K tf x p F p₀)
    {ts : ℝ} (hts : ts ∈ Ioo 0 tf) (hp2 : p ts 1 = 0) :
    HasDerivAt (fun t ↦ p t 1) (-p ts 0) ts ∧ p ts 0 ≠ 0 := by
  have hts_cc : ts ∈ Icc 0 tf := Ioo_subset_Icc_self hts
  have hp_deriv : HasDerivAt p (costateField μ h V (x ts) (p ts)) ts :=
    (hcrit.1.costate_deriv ts hts_cc).hasDerivAt (Icc_mem_nhds hts.1 hts.2)
  have hp2_deriv : HasDerivAt (fun t ↦ p t 1) (costateField μ h V (x ts) (p ts) 1) ts :=
    ODE.proj1CLM.hasFDerivAt.comp_hasDerivAt ts hp_deriv
  rw [costateField_one_coord, hp2, mul_zero, add_zero] at hp2_deriv
  have hp0 : p₀ = 0 := hcrit.terminal_p2_and_p0_eq_zero.2.1
  have hp_ne : p ts ≠ 0 := (hcrit.1.nontrivial ts hts_cc).resolve_right (not_not.mpr hp0)
  have hp1_ne : p ts 0 ≠ 0 := fun hp1 ↦
    hp_ne (ODE.vec2_ext_iff.mpr ⟨by simpa using hp1, by simpa using hp2⟩)
  exact ⟨hp2_deriv, hp1_ne⟩

end IsCriticalTrajectory

/-! ### 2. Sign of the Final Bang (`Eqs. (17)–(21)`, Main Result 4) -/

section FinalBang

variable {μ : ℝ} {h V : ℝ → ℝ} [ODE.IsLienard μ h V]
  {lc : LimitCycleDefiningFunction μ h V} {tf Ff δ : ℝ}
  {x : ℝ → EuclideanSpace ℝ (Fin 2)}

private lemma nhdsLT_le_nhdsWithin_Icc_diff {tf δ : ℝ} (hδ : 0 < δ) :
    𝓝[<] tf ≤ 𝓝[Icc (tf - δ) tf \ {tf}] tf :=
  le_inf inf_le_left <| le_principal_iff.mpr <|
    Filter.mem_of_superset (Ioo_mem_nhdsLT (by linarith : tf - δ < tf)) fun _ ht ↦
      ⟨⟨ht.1.le, ht.2.le⟩, ht.2.ne⟩

/-- **Main Result 4 (`arXiv:2507.19560v2`, Eq. (19), exterior case)**: if a trajectory under
constant terminal control `Ff ≠ 0` approaches `x(tf) ∈ {χ_lc = 0}` with `x₂(tf) ≠ 0` from the
exterior (`χ_lc > 0` on `(tf - δ, tf)`), then `x₂(tf) * Ff < 0`, so `Ff > 0` when `x₂(tf) < 0`
and `Ff < 0` when `x₂(tf) > 0`. -/
theorem terminal_bang_sign_of_exterior_of_snd_ne_zero (hδ : 0 < δ) (hFf : Ff ≠ 0)
    (hx_deriv : ∀ t ∈ Icc (tf - δ) tf,
      HasDerivWithinAt x (ODE.drivenLienardField μ h V (x t, Ff)) (Icc (tf - δ) tf) t)
    (hmem : lc.memCycle (x tf)) (hx2 : x tf 1 ≠ 0)
    (hext : ∀ t ∈ Ioo (tf - δ) tf, lc.isExterior (x t)) :
    x tf 1 * Ff < 0 ∧ (x tf 1 < 0 → 0 < Ff) ∧ (0 < x tf 1 → Ff < 0) := by
  have htf_mem : tf ∈ Icc (tf - δ) tf := ⟨by linarith, le_rfl⟩
  obtain ⟨cf, hcf_pos, hderiv_g⟩ :=
    lc.hasDerivWithinAt_χ_comp_at_terminal (hx_deriv tf htf_mem) hmem
  have htend : Tendsto (fun t ↦ (t - tf)⁻¹ • (lc.χ (x t) - lc.χ (x tf)))
      (𝓝[Icc (tf - δ) tf \ {tf}] tf) (𝓝 (cf * x tf 1 * Ff)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hderiv_g
  have hle : cf * x tf 1 * Ff ≤ 0 := by
    refine le_of_tendsto (htend.mono_left (nhdsLT_le_nhdsWithin_Icc_diff hδ)) ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith : tf - δ < tf)] with t ht
    rw [smul_eq_mul, (lc.memCycle_iff (x tf)).mp hmem, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_lt_zero.mpr (sub_neg.mpr ht.2)).le
      ((lc.isExterior_iff (x t)).mp (hext t ht)).le
  have hne : cf * x tf 1 * Ff ≠ 0 :=
    mul_ne_zero (mul_ne_zero hcf_pos.ne' hx2) hFf
  have hlt : cf * x tf 1 * Ff < 0 := lt_of_le_of_ne hle hne
  have hprod : x tf 1 * Ff < 0 := by nlinarith
  exact ⟨hprod, fun hneg ↦ by nlinarith, fun hpos ↦ by nlinarith⟩

/-- **Main Result 4 (`arXiv:2507.19560v2`, Eq. (19), interior case)**: if a trajectory under
constant terminal control `Ff ≠ 0` approaches `x(tf) ∈ {χ_lc = 0}` with `x₂(tf) ≠ 0` from the
interior (`χ_lc < 0` on `(tf - δ, tf)`), then `x₂(tf) * Ff > 0`, so `Ff < 0` when `x₂(tf) < 0`
and `Ff > 0` when `x₂(tf) > 0`. -/
theorem terminal_bang_sign_of_interior_of_snd_ne_zero (hδ : 0 < δ) (hFf : Ff ≠ 0)
    (hx_deriv : ∀ t ∈ Icc (tf - δ) tf,
      HasDerivWithinAt x (ODE.drivenLienardField μ h V (x t, Ff)) (Icc (tf - δ) tf) t)
    (hmem : lc.memCycle (x tf)) (hx2 : x tf 1 ≠ 0)
    (hint : ∀ t ∈ Ioo (tf - δ) tf, lc.isInterior (x t)) :
    0 < x tf 1 * Ff ∧ (x tf 1 < 0 → Ff < 0) ∧ (0 < x tf 1 → 0 < Ff) := by
  have htf_mem : tf ∈ Icc (tf - δ) tf := ⟨by linarith, le_rfl⟩
  obtain ⟨cf, hcf_pos, hderiv_g⟩ :=
    lc.hasDerivWithinAt_χ_comp_at_terminal (hx_deriv tf htf_mem) hmem
  have htend : Tendsto (fun t ↦ (t - tf)⁻¹ • (lc.χ (x t) - lc.χ (x tf)))
      (𝓝[Icc (tf - δ) tf \ {tf}] tf) (𝓝 (cf * x tf 1 * Ff)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hderiv_g
  have hge : 0 ≤ cf * x tf 1 * Ff := by
    refine ge_of_tendsto (htend.mono_left (nhdsLT_le_nhdsWithin_Icc_diff hδ)) ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith : tf - δ < tf)] with t ht
    rw [smul_eq_mul, (lc.memCycle_iff (x tf)).mp hmem, sub_zero]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_lt_zero.mpr (sub_neg.mpr ht.2)).le
      ((lc.isInterior_iff (x t)).mp (hint t ht)).le
  have hne : cf * x tf 1 * Ff ≠ 0 :=
    mul_ne_zero (mul_ne_zero hcf_pos.ne' hx2) hFf
  have hgt : 0 < cf * x tf 1 * Ff := lt_of_le_of_ne hge hne.symm
  have hprod : 0 < x tf 1 * Ff := by nlinarith
  exact ⟨hprod, fun hneg ↦ by nlinarith, fun hpos ↦ by nlinarith⟩

omit [ODE.IsLienard μ h V] in
/-- Left-hand terminal derivative of `x₂` at an extreme point (`x₂(tf) = 0`) under constant
control `Ff` (`Eq. (18b)` of `arXiv:2507.19560v2`). -/
theorem hasDerivWithinAt_snd_terminal (hδ : 0 < δ)
    (hx_deriv : ∀ t ∈ Icc (tf - δ) tf,
      HasDerivWithinAt x (ODE.drivenLienardField μ h V (x t, Ff)) (Icc (tf - δ) tf) t)
    (hx2 : x tf 1 = 0) :
    HasDerivWithinAt (fun t ↦ x t 1) (-deriv V (x tf 0) + Ff) (Icc (tf - δ) tf) tf := by
  have htf_mem : tf ∈ Icc (tf - δ) tf := ⟨by linarith, le_rfl⟩
  have hd := ODE.proj1CLM.hasFDerivAt.comp_hasDerivWithinAt tf (hx_deriv tf htf_mem)
  have hval : ODE.proj1CLM (ODE.drivenLienardField μ h V (x tf, Ff)) = -deriv V (x tf 0) + Ff := by
    change ODE.drivenLienardField μ h V (x tf, Ff) 1 = -deriv V (x tf 0) + Ff
    simp [hx2]
  change HasDerivWithinAt (fun t ↦ ODE.proj1CLM (x t))
    (-deriv V (x tf 0) + Ff) (Icc (tf - δ) tf) tf
  simpa only [Function.comp_def, hval] using hd

private lemma contDiff_drivenLienardField_const (Ff : ℝ) :
    ContDiff ℝ 1 (fun y ↦ ODE.drivenLienardField μ h V (y, Ff)) := by
  have heq : (fun y ↦ ODE.drivenLienardField μ h V (y, Ff)) =
      fun y ↦ ODE.classicalLienardField μ h V y + ODE.vec2 0 Ff := by
    funext y; rw [ODE.vec2_ext_iff]
    simp only [ODE.drivenLienardField_zero_coord, ODE.drivenLienardField_one_coord, PiLp.add_apply,
      ODE.lienardField_zero_coord, ODE.lienardField_one_coord, ODE.vec2_zero, ODE.vec2_one,
      add_zero, and_self]
  rw [heq]
  exact (ODE.contDiff_lienardField μ h V).add contDiff_const

private lemma pos_eventually_left_of_second_deriv {tf δ L : ℝ} {g g₁ : ℝ → ℝ} (hδ : 0 < δ)
    (hg_tf : g tf = 0) (hg1_tf : g₁ tf = 0)
    (hg_deriv_on : ∀ t ∈ Icc (tf - δ) tf, HasDerivWithinAt g (g₁ t) (Icc (tf - δ) tf) t)
    (hg1_deriv : HasDerivWithinAt g₁ L (Icc (tf - δ) tf) tf) (hL : 0 < L) :
    ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ ∀ t ∈ Ioo (tf - η) tf, 0 < g t := by
  have htend : Tendsto (fun t ↦ (t - tf)⁻¹ • (g₁ t - g₁ tf))
      (𝓝[Icc (tf - δ) tf \ {tf}] tf) (𝓝 L) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hg1_deriv
  have hev : ∀ᶠ s in 𝓝[<] tf, 0 < (s - tf)⁻¹ * g₁ s := by
    filter_upwards [(tendsto_order.mp (htend.mono_left (nhdsLT_le_nhdsWithin_Icc_diff hδ))).1
      0 hL] with s hs
    simpa [smul_eq_mul, hg1_tf] using hs
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := hev
  refine ⟨min r δ, lt_min hr_pos hδ, min_le_right _ _, fun t ht ↦ ?_⟩
  have ht_lt : t < tf := ht.2
  have ht_in : t ∈ Icc (tf - δ) tf := ⟨by linarith [ht.1, min_le_right r δ], ht_lt.le⟩
  have hg_cont : ContinuousOn g (Icc t tf) := fun s hs ↦
    ((hg_deriv_on s ⟨ht_in.1.trans hs.1, hs.2⟩).continuousWithinAt).mono
      (Icc_subset_Icc_left ht_in.1)
  have hg_ioo : ∀ s ∈ Ioo t tf, HasDerivAt g (g₁ s) s := fun s hs ↦
    (hg_deriv_on s ⟨ht_in.1.trans hs.1.le, hs.2.le⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [ht_in.1, hs.1]) hs.2)
  obtain ⟨s, hs_ioo, hs_slope⟩ := exists_hasDerivAt_eq_slope g g₁ ht_lt hg_cont hg_ioo
  have hs_dist : dist s tf < r := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_ioo.2)]
    linarith [ht.1, hs_ioo.1, min_le_left r δ]
  have hs_pos : 0 < (s - tf)⁻¹ * g₁ s := hr hs_dist hs_ioo.2
  have hg1_s_neg : g₁ s < 0 := by
    have hstf_neg : s - tf < 0 := sub_neg.mpr hs_ioo.2
    have hmul := mul_neg_of_neg_of_pos hstf_neg hs_pos
    rwa [mul_inv_cancel_left₀ hstf_neg.ne] at hmul
  rw [hg_tf, zero_sub] at hs_slope
  have hdiv_neg : -g t / (tf - t) < 0 := hs_slope.symm ▸ hg1_s_neg
  have htft_pos : 0 < tf - t := sub_pos.mpr ht_lt
  have hneg_lt : -g t < 0 := (div_neg_iff.mp hdiv_neg).resolve_left
    (fun h ↦ not_lt.mpr htft_pos.le h.2) |>.1
  linarith

/-- **Second-order terminal expansion at the extreme points `(±x_lc^max, 0)` (`Eq. (20)` of
`arXiv:2507.19560v2`)**: when `x₂(tf) = 0`, the first time derivative
`g₁(t) = Dχ_lc(x(t)) f(x(t), Ff)` vanishes at `tf` and has left derivative
`cf * (-V'(x₁(tf)) + Ff) * Ff` with `cf > 0`. Consequently, the sign of
`(-V'(x₁(tf)) + Ff) * Ff` determines whether `x(t)` lies in the exterior or interior of the
limit cycle immediately prior to `tf`. -/
theorem second_order_terminal_chi_sign (hδ : 0 < δ)
    (hx_deriv : ∀ t ∈ Icc (tf - δ) tf,
      HasDerivWithinAt x (ODE.drivenLienardField μ h V (x t, Ff)) (Icc (tf - δ) tf) t)
    (hmem : lc.memCycle (x tf)) (hx2 : x tf 1 = 0) :
    ∃ cf : ℝ, 0 < cf ∧
      HasDerivWithinAt
        (fun t ↦ fderiv ℝ lc.χ (x t) (ODE.drivenLienardField μ h V (x t, Ff)))
        (cf * (-deriv V (x tf 0) + Ff) * Ff) (Icc (tf - δ) tf) tf ∧
      (0 < (-deriv V (x tf 0) + Ff) * Ff →
        ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ ∀ t ∈ Ioo (tf - η) tf, lc.isExterior (x t)) ∧
      ((-deriv V (x tf 0) + Ff) * Ff < 0 →
        ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ ∀ t ∈ Ioo (tf - η) tf, lc.isInterior (x t)) := by
  obtain ⟨cf, hcf_pos, hd1_xf, hd22_xf⟩ := lc.second_partial_snd_at_extremes hmem hx2
  let field : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ ODE.drivenLienardField μ h V (y, Ff)
  let d1χ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ fderiv ℝ lc.χ y (ODE.vec2 1 0)
  let d2χ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ fderiv ℝ lc.χ y (ODE.vec2 0 1)
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ fderiv ℝ lc.χ y (field y)
  have hfield_cd : ContDiff ℝ 1 field := contDiff_drivenLienardField_const Ff
  have hd1_cd : ContDiff ℝ 1 d1χ :=
    ContDiff.fderiv_apply (lc.contDiff_χ.comp contDiff_snd) contDiff_id contDiff_const (by norm_num)
  have hd2_cd : ContDiff ℝ 1 d2χ :=
    ContDiff.fderiv_apply (lc.contDiff_χ.comp contDiff_snd) contDiff_id contDiff_const (by norm_num)
  have hψ_cd : ContDiff ℝ 1 ψ :=
    ContDiff.fderiv_apply (lc.contDiff_χ.comp contDiff_snd) contDiff_id hfield_cd (by norm_num)
  have hψ_eq : ψ = fun y ↦
      y 1 * d1χ y + (-μ * h (y 0) * y 1 - deriv V (y 0) + Ff) * d2χ y := by
    funext y
    have hfy : field y = y 1 • ODE.vec2 1 0 +
        (-μ * h (y 0) * y 1 - deriv V (y 0) + Ff) • ODE.vec2 0 1 := by
      rw [ODE.vec2_ext_iff]; simp [field]
    change fderiv ℝ lc.χ y (field y) = _
    rw [hfy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  let a2 : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ -μ * h (y 0) * y 1 - deriv V (y 0) + Ff
  have ha2_cd : ContDiff ℝ 1 a2 :=
    ((((contDiff_const.mul ((ODE.IsLienard.contDiff_h (μ := μ) (h := h) (V := V)).comp
      ODE.proj0CLM.contDiff)).mul ODE.proj1CLM.contDiff).sub
      ((ODE.contDiff_deriv_V μ h V).comp ODE.proj0CLM.contDiff)).add contDiff_const)
  have ha2_xf : a2 (x tf) = -deriv V (x tf 0) + Ff := by simp [a2, hx2]
  have hd1_val : d1χ (x tf) = cf * deriv V (x tf 0) := by
    dsimp only [d1χ]; rw [hd1_xf, ODE.vec2_zero, mul_one]
  have hd2_val : d2χ (x tf) = 0 := by
    dsimp only [d2χ]; rw [hd1_xf]; simp only [ODE.vec2_zero, mul_zero]
  let v : EuclideanSpace ℝ (Fin 2) := ODE.vec2 0 1
  have hterm1 : HasFDerivAt (fun y ↦ y 1 * d1χ y)
      (x tf 1 • fderiv ℝ d1χ (x tf) + d1χ (x tf) • ODE.proj1CLM) (x tf) :=
    ODE.proj1CLM.hasFDerivAt.mul (hd1_cd.differentiable (by norm_num) (x tf)).hasFDerivAt
  have hterm2 : HasFDerivAt (fun y ↦ a2 y * d2χ y)
      (a2 (x tf) • fderiv ℝ d2χ (x tf) + d2χ (x tf) • fderiv ℝ a2 (x tf)) (x tf) :=
    (ha2_cd.differentiable (by norm_num) (x tf)).hasFDerivAt.mul
      (hd2_cd.differentiable (by norm_num) (x tf)).hasFDerivAt
  have hψ_fderiv : HasFDerivAt ψ
      ((x tf 1 • fderiv ℝ d1χ (x tf) + d1χ (x tf) • ODE.proj1CLM) +
        (a2 (x tf) • fderiv ℝ d2χ (x tf) + d2χ (x tf) • fderiv ℝ a2 (x tf))) (x tf) := by
    rw [hψ_eq]; exact hterm1.add hterm2
  have hψ_v : fderiv ℝ ψ (x tf) v = cf * Ff := by
    rw [hψ_fderiv.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hx2,
      hd1_val, hd2_val, ha2_xf, zero_mul, zero_add, add_zero]
    have hp1v : ODE.proj1CLM v = 1 := rfl
    have hd2v : fderiv ℝ d2χ (x tf) v = cf := hd22_xf
    rw [hp1v, hd2v]; ring
  have hfield_xf : field (x tf) = (-deriv V (x tf 0) + Ff) • v := by
    rw [ODE.vec2_ext_iff]; simp [field, v, hx2]
  have htf_mem : tf ∈ Icc (tf - δ) tf := ⟨by linarith, le_rfl⟩
  have hg1_deriv : HasDerivWithinAt (fun t ↦ ψ (x t))
      (cf * (-deriv V (x tf 0) + Ff) * Ff) (Icc (tf - δ) tf) tf := by
    have hcomp := hψ_fderiv.comp_hasDerivWithinAt tf (hx_deriv tf htf_mem)
    have hval : fderiv ℝ ψ (x tf) (field (x tf)) = cf * (-deriv V (x tf 0) + Ff) * Ff := by
      rw [hfield_xf, map_smul, smul_eq_mul, hψ_v]; ring
    rw [hψ_fderiv.fderiv] at hval
    exact hcomp.congr_deriv hval
  let g : ℝ → ℝ := fun t ↦ lc.χ (x t)
  let g₁ : ℝ → ℝ := fun t ↦ ψ (x t)
  have hg_tf : g tf = 0 := (lc.memCycle_iff (x tf)).mp hmem
  have hg1_tf : g₁ tf = 0 := by
    obtain ⟨c', -, hc'⟩ := lc.fderiv_χ_drivenLienardField_eq hmem Ff
    dsimp only [g₁, ψ, field]; rw [hc', hx2]; ring
  have hg_deriv_on : ∀ t ∈ Icc (tf - δ) tf, HasDerivWithinAt g (g₁ t) (Icc (tf - δ) tf) t := by
    intro t ht
    have hdiff : DifferentiableAt ℝ lc.χ (x t) :=
      lc.contDiff_χ.differentiable (by norm_num) (x t)
    simpa only [Function.comp_def] using hdiff.hasFDerivAt.comp_hasDerivWithinAt t (hx_deriv t ht)
  refine ⟨cf, hcf_pos, hg1_deriv, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · obtain ⟨η, hη_pos, hη_le, hη⟩ := pos_eventually_left_of_second_deriv hδ hg_tf hg1_tf
      hg_deriv_on hg1_deriv (by rw [mul_assoc]; exact mul_pos hcf_pos hpos)
    exact ⟨η, hη_pos, hη_le, fun t ht ↦ (lc.isExterior_iff _).mpr (hη t ht)⟩
  · obtain ⟨η, hη_pos, hη_le, hη⟩ := pos_eventually_left_of_second_deriv hδ
      (g := fun t ↦ -g t) (g₁ := fun t ↦ -g₁ t) (by simp [hg_tf]) (by simp [hg1_tf])
      (fun t ht ↦ (hg_deriv_on t ht).neg) hg1_deriv.neg
      (by have : cf * (-deriv V (x tf 0) + Ff) * Ff < 0 := by
            rw [mul_assoc]; exact mul_neg_of_pos_of_neg hcf_pos hneg
          linarith)
    exact ⟨η, hη_pos, hη_le, fun t ht ↦ (lc.isInterior_iff _).mpr (neg_pos.mp (hη t ht))⟩

private lemma deriv_V_ne_of_extreme_terminal (hδ : 0 < δ)
    (hx_deriv : ∀ t ∈ Icc (tf - δ) tf,
      HasDerivWithinAt x (ODE.drivenLienardField μ h V (x t, Ff)) (Icc (tf - δ) tf) t)
    (hmem : lc.memCycle (x tf)) (hx2 : x tf 1 = 0)
    (hside : (∀ t ∈ Ioo (tf - δ) tf, lc.isExterior (x t)) ∨
      (∀ t ∈ Ioo (tf - δ) tf, lc.isInterior (x t))) :
    -deriv V (x tf 0) + Ff ≠ 0 := by
  intro heq
  have hfield_xf : ODE.drivenLienardField μ h V (x tf, Ff) = 0 := by
    rw [ODE.vec2_ext_iff]; simp [hx2, heq]
  have hx_cont : ContinuousOn x (Icc (tf - δ) tf) := fun t ht ↦ (hx_deriv t ht).continuousWithinAt
  have hcomp_S : IsCompact (x '' Icc (tf - δ) tf) := isCompact_Icc.image_of_continuousOn hx_cont
  obtain ⟨Klip, hlip⟩ :=
    ((contDiff_drivenLienardField_const (μ := μ) (h := h) (V := V) Ff).locallyLipschitz
      |>.locallyLipschitzOn (s := x '' Icc (tf - δ) tf)).exists_lipschitzOnWith_of_compact hcomp_S
  have htf_in_S : x tf ∈ x '' Icc (tf - δ) tf := ⟨tf, ⟨by linarith, le_rfl⟩, rfl⟩
  have heq_on : EqOn x (fun _ ↦ x tf) (Icc (tf - δ) tf) := by
    refine ODE_solution_unique_of_mem_Icc_left
      (v := fun _ y ↦ ODE.drivenLienardField μ h V (y, Ff))
      (s := fun _ ↦ x '' Icc (tf - δ) tf)
      (fun _ _ ↦ hlip) hx_cont
      (fun t ht ↦ ?_) (fun t ht ↦ ⟨t, Ioc_subset_Icc_self ht, rfl⟩)
      continuousOn_const
      (fun t _ ↦ hfield_xf.symm ▸ hasDerivWithinAt_const t (Iic t) (x tf))
      (fun _ _ ↦ htf_in_S) rfl
    have hsub : Icc (tf - δ) tf ∈ 𝓝[≤] t :=
      Filter.mem_of_superset (Ioc_mem_nhdsLE ht.1) fun _ hr ↦ ⟨hr.1.le, hr.2.trans ht.2⟩
    exact (hx_deriv t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin hsub
  have hmid_mem_ioo : tf - δ / 2 ∈ Ioo (tf - δ) tf := ⟨by linarith, by linarith⟩
  have hmid_eq : x (tf - δ / 2) = x tf := heq_on (Ioo_subset_Icc_self hmid_mem_ioo)
  rcases hside with hext | hint
  · have hpos := (lc.isExterior_iff _).mp (hext (tf - δ / 2) hmid_mem_ioo)
    rw [hmid_eq, (lc.memCycle_iff (x tf)).mp hmem] at hpos
    exact lt_irrefl 0 hpos
  · have hneg := (lc.isInterior_iff _).mp (hint (tf - δ / 2) hmid_mem_ioo)
    rw [hmid_eq, (lc.memCycle_iff (x tf)).mp hmem] at hneg
    exact lt_irrefl 0 hneg

private lemma left_deriv_signs_of_zero {tf δ δ' v : ℝ} {f : ℝ → ℝ} (hδ : 0 < δ)
    (hδ' : 0 < δ') (hδ'_le : δ' ≤ δ) (hf_tf : f tf = 0)
    (hf_deriv : HasDerivWithinAt f v (Icc (tf - δ) tf) tf) :
    ((∀ t ∈ Ioo (tf - δ') tf, f t < 0) → 0 ≤ v) ∧
      ((∀ t ∈ Ioo (tf - δ') tf, 0 < f t) → v ≤ 0) := by
  have htend : Tendsto (fun t ↦ (t - tf)⁻¹ • (f t - f tf))
      (𝓝[Icc (tf - δ) tf \ {tf}] tf) (𝓝 v) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hf_deriv
  have hioo_mem : Ioo (tf - δ') tf ∈ 𝓝[<] tf := by
    rw [← min_eq_left hδ'_le]
    exact Ioo_mem_nhdsLT (by linarith [lt_min hδ' hδ] : tf - min δ' δ < tf)
  refine ⟨fun hneg ↦ ?_, fun hpos ↦ ?_⟩
  · refine ge_of_tendsto (htend.mono_left (nhdsLT_le_nhdsWithin_Icc_diff hδ)) ?_
    filter_upwards [hioo_mem] with t ht
    rw [smul_eq_mul, hf_tf, sub_zero]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_lt_zero.mpr (sub_neg.mpr ht.2)).le (hneg t ht).le
  · refine le_of_tendsto (htend.mono_left (nhdsLT_le_nhdsWithin_Icc_diff hδ)) ?_
    filter_upwards [hioo_mem] with t ht
    rw [smul_eq_mul, hf_tf, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_lt_zero.mpr (sub_neg.mpr ht.2)).le (hpos t ht).le

/-- **Main Result 4 (`arXiv:2507.19560v2`, extreme exterior case)**: along a critical trajectory
approaching `(±x_lc^max, 0)` from outside the limit cycle (`χ_lc > 0` on `(tf - δ, tf)`), if
`x₂(t) < 0` (`x₂f⁻ < 0`) immediately prior to `tf`, then `Ff > 0`, whereas if `x₂(t) > 0`
(`x₂f⁻ > 0`), then `Ff < 0`. -/
theorem terminal_bang_sign_of_exterior_at_extreme (hδ : 0 < δ) (hFf : Ff ≠ 0)
    (hx_deriv : ∀ t ∈ Icc (tf - δ) tf,
      HasDerivWithinAt x (ODE.drivenLienardField μ h V (x t, Ff)) (Icc (tf - δ) tf) t)
    (hmem : lc.memCycle (x tf)) (hx2 : x tf 1 = 0)
    (hext : ∀ t ∈ Ioo (tf - δ) tf, lc.isExterior (x t))
    {δ' : ℝ} (hδ' : 0 < δ') (hδ'_le : δ' ≤ δ) :
    ((∀ t ∈ Ioo (tf - δ') tf, x t 1 < 0) → 0 < Ff) ∧
      ((∀ t ∈ Ioo (tf - δ') tf, 0 < x t 1) → Ff < 0) := by
  set v₂ := -deriv V (x tf 0) + Ff
  have hv₂_ne : v₂ ≠ 0 := deriv_V_ne_of_extreme_terminal hδ hx_deriv hmem hx2 (Or.inl hext)
  obtain ⟨-, -, -, -, h2_neg⟩ := second_order_terminal_chi_sign hδ hx_deriv hmem hx2
  have hv₂Ff_nonneg : 0 ≤ v₂ * Ff := by
    by_contra hlt
    push Not at hlt
    obtain ⟨η, hη_pos, hη_le, hint_η⟩ := h2_neg hlt
    linarith [(lc.isExterior_iff _).mp (hext (tf - η / 2) ⟨by linarith, by linarith⟩),
      (lc.isInterior_iff _).mp (hint_η (tf - η / 2) ⟨by linarith, by linarith⟩)]
  have hv₂Ff_pos : 0 < v₂ * Ff := lt_of_le_of_ne hv₂Ff_nonneg (mul_ne_zero hv₂_ne hFf).symm
  obtain ⟨hleft_neg, hleft_pos⟩ := left_deriv_signs_of_zero hδ hδ' hδ'_le hx2
    (hasDerivWithinAt_snd_terminal hδ hx_deriv hx2)
  refine ⟨fun hx2_neg ↦ ?_, fun hx2_pos ↦ ?_⟩
  · have hv₂_pos : 0 < v₂ := lt_of_le_of_ne (hleft_neg hx2_neg) hv₂_ne.symm
    exact (mul_pos_iff.mp hv₂Ff_pos).resolve_right (fun h ↦ not_lt.mpr hv₂_pos.le h.1) |>.2
  · have hv₂_neg : v₂ < 0 := lt_of_le_of_ne (hleft_pos hx2_pos) hv₂_ne
    exact (mul_pos_iff.mp hv₂Ff_pos).resolve_left (fun h ↦ not_lt.mpr hv₂_neg.le h.1) |>.2

/-- **Main Result 4 (`arXiv:2507.19560v2`, extreme interior case)**: along a critical trajectory
approaching `(±x_lc^max, 0)` from inside the limit cycle (`χ_lc < 0` on `(tf - δ, tf)`), the bang
signs are reversed relative to the exterior case (`Ff < 0` when `x₂f⁻ < 0`, `Ff > 0` when
`x₂f⁻ > 0`). -/
theorem terminal_bang_sign_of_interior_at_extreme (hδ : 0 < δ) (hFf : Ff ≠ 0)
    (hx_deriv : ∀ t ∈ Icc (tf - δ) tf,
      HasDerivWithinAt x (ODE.drivenLienardField μ h V (x t, Ff)) (Icc (tf - δ) tf) t)
    (hmem : lc.memCycle (x tf)) (hx2 : x tf 1 = 0)
    (hint : ∀ t ∈ Ioo (tf - δ) tf, lc.isInterior (x t))
    {δ' : ℝ} (hδ' : 0 < δ') (hδ'_le : δ' ≤ δ) :
    ((∀ t ∈ Ioo (tf - δ') tf, x t 1 < 0) → Ff < 0) ∧
      ((∀ t ∈ Ioo (tf - δ') tf, 0 < x t 1) → 0 < Ff) := by
  set v₂ := -deriv V (x tf 0) + Ff
  have hv₂_ne : v₂ ≠ 0 := deriv_V_ne_of_extreme_terminal hδ hx_deriv hmem hx2 (Or.inr hint)
  obtain ⟨-, -, -, h2_pos, -⟩ := second_order_terminal_chi_sign hδ hx_deriv hmem hx2
  have hv₂Ff_nonpos : v₂ * Ff ≤ 0 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨η, hη_pos, hη_le, hext_η⟩ := h2_pos hgt
    linarith [(lc.isInterior_iff _).mp (hint (tf - η / 2) ⟨by linarith, by linarith⟩),
      (lc.isExterior_iff _).mp (hext_η (tf - η / 2) ⟨by linarith, by linarith⟩)]
  have hv₂Ff_neg : v₂ * Ff < 0 := lt_of_le_of_ne hv₂Ff_nonpos (mul_ne_zero hv₂_ne hFf)
  obtain ⟨hleft_neg, hleft_pos⟩ := left_deriv_signs_of_zero hδ hδ' hδ'_le hx2
    (hasDerivWithinAt_snd_terminal hδ hx_deriv hx2)
  refine ⟨fun hx2_neg ↦ ?_, fun hx2_pos ↦ ?_⟩
  · have hv₂_pos : 0 < v₂ := lt_of_le_of_ne (hleft_neg hx2_neg) hv₂_ne.symm
    exact (mul_neg_iff.mp hv₂Ff_neg).resolve_right (fun h ↦ not_lt.mpr hv₂_pos.le h.1) |>.2
  · have hv₂_neg : v₂ < 0 := lt_of_le_of_ne (hleft_pos hx2_pos) hv₂_ne
    exact (mul_neg_iff.mp hv₂Ff_neg).resolve_left (fun h ↦ not_lt.mpr hv₂_neg.le h.1) |>.2

/-- **Small-bound extreme terminal bang (`Eq. (21)`, `arXiv:2507.19560v2`)**: when
`0 < K < V'(x_lc^max)` and `|Ff| = K`, approaching `(-x_lc^max, 0)` from outside uniquely forces
`Ff = +K` (`BL+`) and from inside forces `Ff = -K`, while approaching `(+x_lc^max, 0)` from
outside uniquely forces `Ff = -K` (`BR-`) and from inside forces `Ff = +K`. -/
theorem small_bound_extreme_terminal_bang {K : ℝ} (hδ : 0 < δ) (hK_pos : 0 < K)
    (hK_small : K < deriv V lc.xMax) (hFf_abs : |Ff| = K)
    (hx_deriv : ∀ t ∈ Icc (tf - δ) tf,
      HasDerivWithinAt x (ODE.drivenLienardField μ h V (x t, Ff)) (Icc (tf - δ) tf) t)
    (hmem : lc.memCycle (x tf)) :
    (x tf = ODE.vec2 (-lc.xMax) 0 →
      (∀ t ∈ Ioo (tf - δ) tf, lc.isExterior (x t)) → Ff = K) ∧
    (x tf = ODE.vec2 (-lc.xMax) 0 →
      (∀ t ∈ Ioo (tf - δ) tf, lc.isInterior (x t)) → Ff = -K) ∧
    (x tf = ODE.vec2 lc.xMax 0 →
      (∀ t ∈ Ioo (tf - δ) tf, lc.isExterior (x t)) → Ff = -K) ∧
    (x tf = ODE.vec2 lc.xMax 0 →
      (∀ t ∈ Ioo (tf - δ) tf, lc.isInterior (x t)) → Ff = K) := by
  have hFf_bd : -K ≤ Ff ∧ Ff ≤ K := abs_le.mp hFf_abs.le
  have hFf_cases : Ff = K ∨ Ff = -K := abs_eq (by linarith) |>.mp hFf_abs
  have hprod_ext : x tf 1 = 0 → (∀ t ∈ Ioo (tf - δ) tf, lc.isExterior (x t)) →
      0 ≤ (-deriv V (x tf 0) + Ff) * Ff := by
    intro hx2 hext
    obtain ⟨-, -, -, -, h2_neg⟩ := second_order_terminal_chi_sign hδ hx_deriv hmem hx2
    by_contra hlt
    push Not at hlt
    obtain ⟨η, hη_pos, hη_le, hint_η⟩ := h2_neg hlt
    linarith [(lc.isExterior_iff _).mp (hext (tf - η / 2) ⟨by linarith, by linarith⟩),
      (lc.isInterior_iff _).mp (hint_η (tf - η / 2) ⟨by linarith, by linarith⟩)]
  have hprod_int : x tf 1 = 0 → (∀ t ∈ Ioo (tf - δ) tf, lc.isInterior (x t)) →
      (-deriv V (x tf 0) + Ff) * Ff ≤ 0 := by
    intro hx2 hint
    obtain ⟨-, -, -, h2_pos, -⟩ := second_order_terminal_chi_sign hδ hx_deriv hmem hx2
    by_contra hgt
    push Not at hgt
    obtain ⟨η, hη_pos, hη_le, hext_η⟩ := h2_pos hgt
    linarith [(lc.isInterior_iff _).mp (hint (tf - η / 2) ⟨by linarith, by linarith⟩),
      (lc.isExterior_iff _).mp (hext_η (tf - η / 2) ⟨by linarith, by linarith⟩)]
  refine ⟨fun hL hext ↦ ?_, fun hL hint ↦ ?_, fun hR hext ↦ ?_, fun hR hint ↦ ?_⟩
  · have hx2 : x tf 1 = 0 := by rw [hL]; simp
    have hv₂_pos : 0 < -deriv V (x tf 0) + Ff := by
      rw [hL, ODE.vec2_zero, ODE.odd_deriv_V μ h V lc.xMax]; linarith [hFf_bd.1]
    have hprod := hprod_ext hx2 hext
    rcases hFf_cases with rfl | rfl
    · rfl
    · exfalso; linarith [mul_neg_of_pos_of_neg hv₂_pos (show -K < 0 by linarith)]
  · have hx2 : x tf 1 = 0 := by rw [hL]; simp
    have hv₂_pos : 0 < -deriv V (x tf 0) + Ff := by
      rw [hL, ODE.vec2_zero, ODE.odd_deriv_V μ h V lc.xMax]; linarith [hFf_bd.1]
    have hprod := hprod_int hx2 hint
    rcases hFf_cases with rfl | rfl
    · exfalso; linarith [mul_pos hv₂_pos hK_pos]
    · rfl
  · have hx2 : x tf 1 = 0 := by rw [hR]; simp
    have hv₂_neg : -deriv V (x tf 0) + Ff < 0 := by
      rw [hR, ODE.vec2_zero]; linarith [hFf_bd.2]
    have hprod := hprod_ext hx2 hext
    rcases hFf_cases with rfl | rfl
    · exfalso; linarith [mul_neg_of_neg_of_pos hv₂_neg hK_pos]
    · rfl
  · have hx2 : x tf 1 = 0 := by rw [hR]; simp
    have hv₂_neg : -deriv V (x tf 0) + Ff < 0 := by
      rw [hR, ODE.vec2_zero]; linarith [hFf_bd.2]
    have hprod := hprod_int hx2 hint
    rcases hFf_cases with rfl | rfl
    · rfl
    · exfalso; linarith [mul_pos_of_neg_of_neg hv₂_neg (show -K < 0 by linarith)]

end FinalBang

end Papers.arxiv_2507_19560
