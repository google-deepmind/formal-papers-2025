module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Pérez-Díaz, Li-Yong Shen, Xin-Yu Wang,
   R. Magdalena-Benedicto, "Infinity Branches and Asymptotic Analysis of Algebraic Space Curves:
   New Techniques and Applications", arXiv:2503.03390v1, https://arxiv.org/abs/2503.03390v1.
   Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.Algebra.Projectivization
public import Papers.arxiv_2503_03390.Defs
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Analytic Evaluation, Conjugates, and Isolated Zeros of Convergent Puiseux Branches

This module establishes the analytic foundations for convergent Puiseux series and spatial
infinity branches in Sonia Pérez-Díaz, Li-Yong Shen, Xin-Yu Wang, and R. Magdalena-Benedicto
(*Infinity Branches and Asymptotic Analysis of Algebraic Space Curves: New Techniques and
Applications*, `arXiv:2503.03390`), proved entirely under standard Lean axioms.

## Main results

* Closure of `IsConvergentAtZero` under ring operations, common ramification levels, exact level
  descent (`isConvergentAtZero_at_level`), and non-negative-exponent truncation
  (`isConvergentAtZero_truncNonneg`).
* Analyticity of representing power series on open discs (`evalAt_analyticOnNhd`,
  `evalAtInv_level_powerSeries_analyticAt`) and algebraic evaluation laws on `cobounded ℂ`
  (`evalAtInv_add_eventually`, `evalAtInv_sub_eventually`, `evalAtInv_mul_eventually`,
  `evalAtInv_tendsto_coeff_zero`).
* Remark 1: locus membership (`remark_R_definfinitybranch_mem_locus`),
  asymptotic slope limits (`remark_R_definfinitybranch_div_tendsto`), and projective convergence
  to the point at infinity (`remark_R_definfinitybranch_projective_tendsto`).
* Remark 2: sequential and filter characterizations of branch convergence via
  truncation (`tendsto_branchEval_sub_zero_of_seq`, `tendsto_branchEval_sub_zero_iff`,
  `remark_R_distance0_iff`, `remark_R_distance0_same_infinityPoint`, equivalence properties, and
  `branchDegree_eq_of_branchesConverge`).
* Conjugate Puiseux branches (`puiseuxConjugate`, `spaceBranchConjugate`,
  `spaceBranchConjugate_zero`, `spaceBranchConjugate_injective`,
  `branchDegree_spaceBranchConjugate`, `isSpaceInfinityBranchOf_conjugate`).
* Right half-plane Lipschitz bound (`branchEval_lipschitz_rightHalfPlane`) and isolated-zeros
  dichotomy for ideal membership (`isSpaceInfinityBranchOf_or_eventually_not_mem`).

## Source correspondence

From `SpacialCurves-Method.tex` (`arXiv:2503.03390`):
* Conjugacy class and cardinality `N = ν(φ)` (Section 2): `puiseuxConjugate`,
  `spaceBranchConjugate`, `spaceBranchConjugate_injective`, `isSpaceInfinityBranchOf_conjugate`.
* Remark 1: `remark_R_definfinitybranch_mem_locus`,
  `remark_R_definfinitybranch_div_tendsto`, `remark_R_definfinitybranch_projective_tendsto`.
* Remark 2: `remark_R_distance0_iff`, `remark_R_distance0_same_infinityPoint`.
-/

public section

open Filter Topology Bornology
open scoped LaurentSeries LinearAlgebra.Projectivization ENNReal

namespace Papers.arxiv_2503_03390

/-! ### Internal Helpers for Power Series Expansion, Truncation, and Shifts -/

private lemma rat_eq_intCast_div_of_den_dvd {q : ℚ} {N : ℕ+} (hd : q.den ∣ (N : ℕ)) :
    ((q.num * ((N : ℕ) / q.den : ℤ) : ℤ) : ℚ) / (N : ℕ) = q := by
  have hN : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (q.den : ℕ) * ((N : ℕ) / q.den) = (N : ℕ) := Nat.mul_div_cancel' hd
  have hq : (q.num : ℚ) = q * (q.den : ℚ) := by
    rw [eq_comm, ← eq_div_iff hden]
    exact (Rat.num_div_den q).symm
  have hdivZ : ((((N : ℕ) / q.den : ℕ) : ℤ) : ℚ) = (((N : ℕ) / q.den : ℕ) : ℚ) := Int.cast_natCast _
  have hdivInt : ((N : ℕ) : ℤ) / (q.den : ℤ) = (((N : ℕ) / q.den : ℕ) : ℤ) :=
    (Int.natCast_ediv (N : ℕ) q.den).symm
  rw [div_eq_iff hN, Int.cast_mul, hdivInt, hdivZ, hq]
  calc q * (q.den : ℚ) * ((N : ℕ) / q.den : ℕ)
      = q * (((q.den : ℕ) * ((N : ℕ) / q.den) : ℕ) : ℚ) := by rw [Nat.cast_mul]; ring
    _ = q * (N : ℕ) := by rw [hmul]

private lemma rat_den_dvd_of_eq_intCast_div {q : ℚ} {k : ℤ} {N : ℕ+}
    (h : q = (k : ℚ) / (N : ℕ)) : q.den ∣ (N : ℕ) := by
  have hN : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (q.num : ℚ) * (N : ℕ) = (k : ℚ) * (q.den : ℕ) := by
    have h1 : q * (N : ℕ) * (q.den : ℕ) = (k : ℚ) / (N : ℕ) * (N : ℕ) * (q.den : ℕ) :=
      congrArg (fun x : ℚ ↦ x * (N : ℕ) * (q.den : ℕ)) h
    rw [div_mul_cancel₀ _ hN] at h1
    have h2 : q * (q.den : ℚ) = (q.num : ℚ) := by
      rw [← eq_div_iff hden]; exact (Rat.num_div_den q).symm
    calc (q.num : ℚ) * (N : ℕ) = q * (q.den : ℚ) * (N : ℕ) := by rw [h2]
      _ = q * (N : ℕ) * (q.den : ℕ) := by ring
      _ = (k : ℚ) * (q.den : ℕ) := h1
  have hint : q.num * (N : ℤ) = k * (q.den : ℤ) := by exact_mod_cast hmul
  have hdvd : (q.den : ℤ) ∣ q.num * (N : ℤ) := ⟨k, by linarith⟩
  have hdvd_nat : q.den ∣ q.num.natAbs * (N : ℕ) := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa [Int.natAbs_mul] using h1
  exact q.reduced.symm.dvd_of_dvd_mul_left hdvd_nat

private lemma onOpenDisc_expand {g : PowerSeries ℂ} {R : ℝ} (hg : g.OnOpenDisc R)
    (d : ℕ+) : (PowerSeries.expand (d : ℕ) d.ne_zero g).OnOpenDisc (min R 1) := by
  rw [PowerSeries.onOpenDisc_iff]
  intro r hr hrR
  have hr1 : r < 1 := lt_of_lt_of_le hrR (min_le_right R 1)
  have hpow_pos : 0 < r ^ (d : ℕ) := pow_pos hr (d : ℕ)
  have hpow_lt : r ^ (d : ℕ) < R :=
    lt_of_le_of_lt (by simpa using pow_le_pow_of_le_one hr.le hr1.le d.pos)
      (lt_of_lt_of_le hrR (min_le_left R 1))
  have hres : g.IsRestricted (r ^ (d : ℕ)) :=
    (PowerSeries.onOpenDisc_iff.mp hg) (r ^ (d : ℕ)) hpow_pos hpow_lt
  rw [PowerSeries.isRestricted_iff', Metric.tendsto_atTop] at hres ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hres ε hε
  refine ⟨(d : ℕ) * K, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _))]
  by_cases hdvd : (d : ℕ) ∣ n
  · obtain ⟨k, rfl⟩ := hdvd
    have hKk := hK k (Nat.le_of_mul_le_mul_left hn d.pos)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hpow_pos.le _))] at hKk
    rwa [PowerSeries.coeff_expand_mul, pow_mul]
  · have hc : PowerSeries.coeff n (PowerSeries.expand (d : ℕ) d.ne_zero g) = 0 := by
      rw [PowerSeries.coeff_expand]; simp [hdvd]
    simpa [hc] using hε

private lemma exists_onOpenDisc_of_expand {g : PowerSeries ℂ} {d : ℕ+} {R : ℝ} (hR : 0 < R)
    (hexp : (PowerSeries.expand (d : ℕ) d.ne_zero g).OnOpenDisc R) :
    ∃ R' : ℝ, 0 < R' ∧ g.OnOpenDisc R' := by
  have hs_pos : 0 < R / 2 := half_pos hR
  have hres := (PowerSeries.onOpenDisc_iff.mp hexp) (R / 2) hs_pos (half_lt_self hR)
  rw [PowerSeries.isRestricted_iff'] at hres
  have hmul_tendsto : Tendsto (fun k : ℕ ↦ (d : ℕ) * k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦
      hk.trans (by simpa using Nat.mul_le_mul_right k d.pos)⟩
  have hg_res : g.IsRestricted ((R / 2) ^ (d : ℕ)) := by
    rw [PowerSeries.isRestricted_iff']
    refine (hres.comp hmul_tendsto).congr fun k ↦ ?_
    simp only [Function.comp_apply, PowerSeries.coeff_expand_mul, pow_mul]
  exact ⟨(R / 2) ^ (d : ℕ), pow_pos hs_pos (d : ℕ), hg_res.onOpenDisc⟩

private lemma evalAt_pow_X (k : ℕ) (w : ℂ) :
    PowerSeries.evalAt ((PowerSeries.X : PowerSeries ℂ) ^ k) w = w ^ k := by
  induction k with
  | zero => simp [PowerSeries.evalAt_one]
  | succ k ih =>
    have h1 : (PowerSeries.X : PowerSeries ℂ).OnOpenDisc (‖w‖ + 1) := PowerSeries.onOpenDisc_X
    rw [pow_succ, PowerSeries.OnOpenDisc.evalAt_mul (h1.pow k) h1 (lt_add_one ‖w‖), ih,
      PowerSeries.evalAt_X, pow_succ]

private lemma powerSeries_eq_X_pow_mul_shift {h : PowerSeries ℂ} {R : ℝ}
    (hh : h.OnOpenDisc R) {k : ℕ} (hk : ∀ j < k, PowerSeries.coeff j h = 0) :
    ∃ s : PowerSeries ℂ, s.OnOpenDisc R ∧
      PowerSeries.coeff 0 s = PowerSeries.coeff k h ∧
      h = PowerSeries.X ^ k * s := by
  let s : PowerSeries ℂ := PowerSeries.mk (fun j ↦ PowerSeries.coeff (j + k) h)
  refine ⟨s, ?_, by simp [s], ?_⟩
  · rw [PowerSeries.onOpenDisc_iff]
    intro r hr hrR
    have hres : h.IsRestricted r := (PowerSeries.onOpenDisc_iff.mp hh) r hr hrR
    rw [PowerSeries.isRestricted_iff'] at hres ⊢
    have hscaled : Tendsto
        (fun j : ℕ ↦ (‖PowerSeries.coeff (j + k) h‖ * r ^ (j + k)) * (r ^ k)⁻¹)
        atTop (𝓝 (0 * (r ^ k)⁻¹)) :=
      (hres.comp (Filter.tendsto_add_atTop_nat k)).mul_const (r ^ k)⁻¹
    rw [zero_mul] at hscaled
    refine hscaled.congr fun j ↦ ?_
    have hrk : r ^ k ≠ 0 := pow_ne_zero k hr.ne'
    simp only [s, PowerSeries.coeff_mk, pow_add]
    field_simp [hrk]
  · ext m
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hm
    · simp [s, Nat.sub_add_cancel hm]
    · push Not at hm
      exact hk m hm

private lemma norm_invRoot_lt_of_gt (N : ℕ+) {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : r⁻¹ ^ (N : ℕ) < ‖z‖) : ‖invRoot N z‖ < r := by
  have hz_ne : z ≠ 0 := norm_pos_iff.mp ((pow_pos (inv_pos.mpr hr) (N : ℕ)).trans hz)
  have hpow : ‖invRoot N z‖ ^ (N : ℕ) < r ^ (N : ℕ) := by
    rw [norm_invRoot_pow N hz_ne]
    calc ‖z‖⁻¹ < (r⁻¹ ^ (N : ℕ))⁻¹ := inv_strictAnti₀ (pow_pos (inv_pos.mpr hr) _) hz
      _ = r ^ (N : ℕ) := by rw [← inv_pow, inv_inv]
  exact lt_of_pow_lt_pow_left₀ (N : ℕ) hr.le hpow

private lemma eventually_norm_invRoot_lt (N : ℕ+) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z : ℂ in cobounded ℂ, ‖invRoot N z‖ < r := by
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) (r⁻¹ ^ (N : ℕ) + 1)] with z hz
  exact norm_invRoot_lt_of_gt N hr (lt_of_lt_of_le (lt_add_one _) hz)

private lemma levelEmbedding_one_ofPowerSeries_C (c : ℂ) :
    TauCeti.puiseuxField.levelEmbedding ℂ 1 (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C c)) =
      algebraMap ℂ (TauCeti.puiseuxField ℂ) c := by
  apply puiseuxField_ext
  intro q
  rw [puiseuxCoeff_algebraMap]
  by_cases hd : q.den ∣ (1 : ℕ+)
  · have hq := rat_eq_intCast_div_of_den_dvd hd
    set k : ℤ := q.num * (((1 : ℕ+) : ℕ) / q.den : ℤ)
    rw [← hq, puiseuxCoeff_levelEmbedding_intCast_div]
    cases k with
    | ofNat m =>
      change (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C c)).coeff (m : ℤ) = _
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_C]
      cases m with
      | zero => simp
      | succ m =>
        have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
        simp [hne]
    | negSucc m =>
      have h1 : (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C c)).coeff (Int.negSucc m) = 0 :=
        TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨_, rfl⟩ _ (Int.negSucc_lt_zero m)
      have hne : ((Int.negSucc m : ℤ) : ℚ) / ((1 : ℕ+) : ℕ) ≠ 0 := by
        have hlt : ((Int.negSucc m : ℤ) : ℚ) < 0 := Int.cast_lt_zero.mpr (Int.negSucc_lt_zero m)
        exact ne_of_lt (div_neg_of_neg_of_pos hlt (by positivity))
      rw [h1, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  · rw [puiseuxCoeff_levelEmbedding_of_not_dvd 1 _ hd]
    have hq_ne : q ≠ 0 := by
      rintro rfl
      exact hd (by simp)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq_ne)]

/-! ### Section 1: Convergent Puiseux Series Closure and Evaluation on `cobounded ℂ` -/

/-- `invRoot N z → 0` as `‖z‖ → ∞`. -/
theorem tendsto_invRoot_cobounded (N : ℕ+) :
    Tendsto (invRoot N) (cobounded ℂ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_norm_invRoot_lt N hε] with z hz
  simpa [Complex.dist_eq] using hz

/-- A Puiseux series is convergent at `0` iff it is represented at some level `N` by a power
series converging on some open disc of radius `R > 0`. -/
theorem isConvergentAtZero_iff_onOpenDisc (φ : TauCeti.puiseuxField ℂ) :
    IsConvergentAtZero φ ↔
      ∃ (N : ℕ+) (g : PowerSeries ℂ) (R : ℝ), 0 < R ∧ g.OnOpenDisc R ∧
        TauCeti.puiseuxField.levelEmbedding ℂ N (HahnSeries.ofPowerSeries ℤ ℂ g) = φ := by
  rw [isConvergentAtZero_iff]
  constructor
  · rintro ⟨N, g, hrad, hEq⟩
    obtain ⟨r, hr, hres⟩ := PowerSeries.radius_pos_iff.mp hrad
    exact ⟨N, g, r, hr, hres.onOpenDisc, hEq⟩
  · rintro ⟨N, g, R, hR, hdisc, hEq⟩
    exact ⟨N, g, PowerSeries.radius_pos_iff.mpr ⟨R / 2, half_pos hR,
      (PowerSeries.onOpenDisc_iff.mp hdisc) (R / 2) (half_pos hR) (half_lt_self hR)⟩, hEq⟩

/-- Any convergent Puiseux series `φ` admits a power-series representative on a positive open disc
at every ramification level `N` divisible by `ramificationIndex φ`. -/
theorem isConvergentAtZero_at_level {φ : TauCeti.puiseuxField ℂ}
    (hφ : IsConvergentAtZero φ) {N : ℕ+} (hN : ramificationIndex φ ∣ N) :
    ∃ (g : PowerSeries ℂ) (R : ℝ), 0 < R ∧ g.OnOpenDisc R ∧
      TauCeti.puiseuxField.levelEmbedding ℂ N (HahnSeries.ofPowerSeries ℤ ℂ g) = φ := by
  obtain ⟨f, hf⟩ := mem_range_levelEmbedding_iff_ramificationIndex_dvd.mpr hN
  have hf' : TauCeti.puiseuxField.levelEmbedding ℂ N f = φ := hf
  have hf_mem : f ∈ Set.range (HahnSeries.ofPowerSeries ℤ ℂ) := by
    rw [TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff]
    intro k hk
    have hq : ((k : ℚ) / (N : ℕ)) < 0 :=
      div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hk) (Nat.cast_pos.mpr N.pos)
    have hcoeff := puiseuxCoeff_eq_zero_of_lt_zero hφ hq
    rw [← hf', puiseuxCoeff_levelEmbedding_intCast_div] at hcoeff
    exact hcoeff
  obtain ⟨g, rfl⟩ := hf_mem
  obtain ⟨M, h, R, hR, hdisc, hEq⟩ := (isConvergentAtZero_iff_onOpenDisc φ).mp hφ
  have hexp_eq : PowerSeries.expand (M : ℕ) M.ne_zero g =
      PowerSeries.expand (N : ℕ) N.ne_zero h := by
    have h1 : TauCeti.puiseuxField.levelEmbedding ℂ (N * M)
        (LaurentSeries.expand ℂ M (HahnSeries.ofPowerSeries ℤ ℂ g)) =
        TauCeti.puiseuxField.levelEmbedding ℂ (N * M)
        (LaurentSeries.expand ℂ N (HahnSeries.ofPowerSeries ℤ ℂ h)) := by
      rw [TauCeti.puiseuxField.levelEmbedding_expand, hf', mul_comm N M,
        TauCeti.puiseuxField.levelEmbedding_expand, hEq]
    have h2 : LaurentSeries.expand ℂ M (HahnSeries.ofPowerSeries ℤ ℂ g) =
        LaurentSeries.expand ℂ N (HahnSeries.ofPowerSeries ℤ ℂ h) :=
      LaurentSeries.ramifiedEmbedding_injective (R := ℂ) (N * M)
        (by simpa only [← TauCeti.puiseuxField.coe_levelEmbedding] using congrArg Subtype.val h1)
    rw [LaurentSeries.expand_coe, LaurentSeries.expand_coe] at h2
    exact HahnSeries.ofPowerSeries_injective h2
  have hexp_disc : (PowerSeries.expand (M : ℕ) M.ne_zero g).OnOpenDisc (min R 1) := by
    rw [hexp_eq]; exact onOpenDisc_expand hdisc N
  obtain ⟨R', hR', hg_disc⟩ := exists_onOpenDisc_of_expand (lt_min hR one_pos) hexp_disc
  exact ⟨g, R', hR', hg_disc, hf'⟩

/-- Two convergent Puiseux series can be represented simultaneously at a common ramification level
and on a common positive open disc. -/
theorem isConvergentAtZero_of_common_level {φ₁ φ₂ : TauCeti.puiseuxField ℂ}
    (h₁ : IsConvergentAtZero φ₁) (h₂ : IsConvergentAtZero φ₂) :
    ∃ (N : ℕ+) (g₁ g₂ : PowerSeries ℂ) (R : ℝ), 0 < R ∧
      g₁.OnOpenDisc R ∧ g₂.OnOpenDisc R ∧
      TauCeti.puiseuxField.levelEmbedding ℂ N (HahnSeries.ofPowerSeries ℤ ℂ g₁) = φ₁ ∧
      TauCeti.puiseuxField.levelEmbedding ℂ N (HahnSeries.ofPowerSeries ℤ ℂ g₂) = φ₂ := by
  obtain ⟨N₁, f₁, R₁, hR₁, hd₁, hEq₁⟩ := (isConvergentAtZero_iff_onOpenDisc φ₁).mp h₁
  obtain ⟨N₂, f₂, R₂, hR₂, hd₂, hEq₂⟩ := (isConvergentAtZero_iff_onOpenDisc φ₂).mp h₂
  let R := min (min R₁ 1) (min R₂ 1)
  have hR : 0 < R := lt_min (lt_min hR₁ one_pos) (lt_min hR₂ one_pos)
  refine ⟨N₁ * N₂, PowerSeries.expand (N₂ : ℕ) N₂.ne_zero f₁,
    PowerSeries.expand (N₁ : ℕ) N₁.ne_zero f₂, R, hR,
    (onOpenDisc_expand hd₁ N₂).mono (min_le_left _ _),
    (onOpenDisc_expand hd₂ N₁).mono (min_le_right _ _), ?_, ?_⟩
  · rw [← LaurentSeries.expand_coe, TauCeti.puiseuxField.levelEmbedding_expand, hEq₁]
  · rw [mul_comm N₁ N₂, ← LaurentSeries.expand_coe,
      TauCeti.puiseuxField.levelEmbedding_expand, hEq₂]

/-- The zero Puiseux series is convergent at `0`. -/
theorem isConvergentAtZero_zero : IsConvergentAtZero 0 := by
  rw [isConvergentAtZero_iff]
  exact ⟨1, 0, by rw [PowerSeries.radius_zero]; exact ENNReal.zero_lt_top, by simp⟩

/-- Every constant Puiseux series is convergent at `0`. -/
theorem isConvergentAtZero_const (c : ℂ) :
    IsConvergentAtZero (algebraMap ℂ (TauCeti.puiseuxField ℂ) c) := by
  rw [isConvergentAtZero_iff_onOpenDisc]
  exact ⟨1, PowerSeries.C c, 1, one_pos, PowerSeries.onOpenDisc_C c,
    levelEmbedding_one_ofPowerSeries_C c⟩

/-- Convergent Puiseux series are closed under addition. -/
theorem isConvergentAtZero_add {φ₁ φ₂ : TauCeti.puiseuxField ℂ}
    (h₁ : IsConvergentAtZero φ₁) (h₂ : IsConvergentAtZero φ₂) :
    IsConvergentAtZero (φ₁ + φ₂) := by
  obtain ⟨N, g₁, g₂, R, hR, hd₁, hd₂, hEq₁, hEq₂⟩ := isConvergentAtZero_of_common_level h₁ h₂
  rw [isConvergentAtZero_iff_onOpenDisc]
  exact ⟨N, g₁ + g₂, R, hR, hd₁.add hd₂, by rw [map_add, map_add, hEq₁, hEq₂]⟩

/-- Convergent Puiseux series are closed under negation. -/
theorem isConvergentAtZero_neg {φ : TauCeti.puiseuxField ℂ} (hφ : IsConvergentAtZero φ) :
    IsConvergentAtZero (-φ) := by
  obtain ⟨N, g, R, hR, hd, hEq⟩ := (isConvergentAtZero_iff_onOpenDisc φ).mp hφ
  rw [isConvergentAtZero_iff_onOpenDisc]
  exact ⟨N, -g, R, hR, hd.neg, by rw [map_neg, map_neg, hEq]⟩

/-- Convergent Puiseux series are closed under subtraction. -/
theorem isConvergentAtZero_sub {φ₁ φ₂ : TauCeti.puiseuxField ℂ}
    (h₁ : IsConvergentAtZero φ₁) (h₂ : IsConvergentAtZero φ₂) :
    IsConvergentAtZero (φ₁ - φ₂) := by
  rw [sub_eq_add_neg]
  exact isConvergentAtZero_add h₁ (isConvergentAtZero_neg h₂)

/-- Convergent Puiseux series are closed under multiplication. -/
theorem isConvergentAtZero_mul {φ₁ φ₂ : TauCeti.puiseuxField ℂ}
    (h₁ : IsConvergentAtZero φ₁) (h₂ : IsConvergentAtZero φ₂) :
    IsConvergentAtZero (φ₁ * φ₂) := by
  obtain ⟨N, g₁, g₂, R, hR, hd₁, hd₂, hEq₁, hEq₂⟩ := isConvergentAtZero_of_common_level h₁ h₂
  rw [isConvergentAtZero_iff_onOpenDisc]
  exact ⟨N, g₁ * g₂, R, hR, hd₁.mul hd₂, by rw [map_mul, map_mul, hEq₁, hEq₂]⟩

/-- Truncating a convergent Puiseux series to exponents `q ≤ 1` yields a convergent (polynomial)
Puiseux series. -/
theorem isConvergentAtZero_truncNonneg {φ : TauCeti.puiseuxField ℂ} (hφ : IsConvergentAtZero φ) :
    IsConvergentAtZero (truncNonneg φ) := by
  obtain ⟨N, g, -, rfl⟩ := (isConvergentAtZero_iff φ).mp hφ
  rw [isConvergentAtZero_iff]
  refine ⟨N, (PowerSeries.trunc ((N : ℕ) + 1) g : PowerSeries ℂ),
    by rw [PowerSeries.radius_coe]; exact ENNReal.zero_lt_top, ?_⟩
  apply puiseuxField_ext
  intro q
  by_cases hd : q.den ∣ (N : ℕ)
  · have hq := rat_eq_intCast_div_of_den_dvd hd
    set k : ℤ := q.num * ((N : ℕ) / q.den : ℤ)
    rw [← hq, puiseuxCoeff_truncNonneg, puiseuxCoeff_levelEmbedding_intCast_div,
      puiseuxCoeff_levelEmbedding_intCast_div]
    cases k with
    | ofNat m =>
      change (HahnSeries.ofPowerSeries ℤ ℂ
          (PowerSeries.trunc ((N : ℕ) + 1) g : PowerSeries ℂ)).coeff (m : ℤ) =
        if ((m : ℤ) : ℚ) / (N : ℕ) ≤ 1 then (HahnSeries.ofPowerSeries ℤ ℂ g).coeff (m : ℤ) else 0
      rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
        Int.cast_natCast]
      have hle : ((m : ℚ) / (N : ℕ) ≤ 1) ↔ m < (N : ℕ) + 1 := by
        rw [div_le_one (Nat.cast_pos.mpr N.pos)]
        exact_mod_cast Nat.lt_succ_iff.symm
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      simp only [hle]
    | negSucc m =>
      have h1 : (HahnSeries.ofPowerSeries ℤ ℂ
          (PowerSeries.trunc ((N : ℕ) + 1) g : PowerSeries ℂ)).coeff (Int.negSucc m) = 0 :=
        TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨_, rfl⟩ _ (Int.negSucc_lt_zero m)
      have h2 : (HahnSeries.ofPowerSeries ℤ ℂ g).coeff (Int.negSucc m) = 0 :=
        TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨g, rfl⟩ _ (Int.negSucc_lt_zero m)
      rw [h1, h2, ite_self]
  · rw [puiseuxCoeff_truncNonneg, puiseuxCoeff_levelEmbedding_of_not_dvd N _ hd,
      puiseuxCoeff_levelEmbedding_of_not_dvd N _ hd, ite_self]

private lemma hasFPowerSeriesOnBall_evalAt {g : PowerSeries ℂ} {R : ℝ} (hR : 0 < R)
    (hg : g.OnOpenDisc R) :
    HasFPowerSeriesOnBall (PowerSeries.evalAt (A := ℂ) g)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n g) 0 (ENNReal.ofReal R) where
  r_le := by
    rw [← PowerSeries.radius_eq_radius_ofScalars ℂ g]
    refine le_of_forall_lt fun c hc ↦ ?_
    have hc_ne : c ≠ ⊤ := ne_top_of_lt hc
    obtain ⟨r, hcr, hrR⟩ := exists_between ((ENNReal.lt_ofReal_iff_toReal_lt hc_ne).mp hc)
    have hr_pos : 0 < r := lt_of_le_of_lt ENNReal.toReal_nonneg hcr
    have hle : ‖r‖ₑ ≤ g.radius :=
      PowerSeries.le_radius_of_isRestricted ((PowerSeries.onOpenDisc_iff.mp hg) r hr_pos hrR)
    have hcr' : c < ‖r‖ₑ := by
      rw [Real.eNorm_eq_ofReal hr_pos.le, ← ENNReal.ofReal_toReal hc_ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hcr
    exact hcr'.trans_le hle
  r_pos := ENNReal.ofReal_pos.mpr hR
  hasSum := by
    intro y hy
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hy
    have hyR : ‖y‖ < R := by
      have : ENNReal.ofReal ‖y‖ < ENNReal.ofReal R := by
        simpa [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg y)] using hy
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mp this
    rw [zero_add]
    refine (hg.hasSum_evalAt hyR).congr_fun fun n ↦ ?_
    exact FormalMultilinearSeries.ofScalars_apply_eq (c := fun m ↦ PowerSeries.coeff m g) y n

/-- A power series converging on the open disc of radius `R > 0` evaluates to an analytic function
on `Metric.ball 0 R`. -/
theorem evalAt_analyticOnNhd {g : PowerSeries ℂ} {R : ℝ} (hR : 0 < R) (hg : g.OnOpenDisc R) :
    AnalyticOnNhd ℂ (PowerSeries.evalAt (A := ℂ) g) (Metric.ball (0 : ℂ) R) := by
  have hball : Metric.ball (0 : ℂ) R = Metric.eball (0 : ℂ) (ENNReal.ofReal R) := by
    ext w
    rw [Metric.mem_ball, Metric.mem_eball, dist_zero_right, edist_zero_right, eNorm_eq_nnNorm,
      ← ENNReal.ofReal_lt_ofReal_iff hR]
    simp [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg w)]
  rw [hball]
  exact (hasFPowerSeriesOnBall_evalAt hR hg).analyticOnNhd

/-- Every power series `g ∈ ℂ⟦X⟧` with strictly positive radius of convergence evaluates to a
function analytic at `0`. -/
theorem evalAtInv_level_powerSeries_analyticAt {g : PowerSeries ℂ} (hg : 0 < g.radius) :
    AnalyticAt ℂ (PowerSeries.evalAt (A := ℂ) g) (0 : ℂ) := by
  obtain ⟨r, hr, hres⟩ := PowerSeries.radius_pos_iff.mp hg
  exact (hasFPowerSeriesOnBall_evalAt hr hres.onOpenDisc).analyticAt

@[simp]
theorem evalAtInv_zero (z : ℂ) : evalAtInv 0 z = 0 := by
  have h := evalAtInv_eq_evalAt isConvergentAtZero_zero (N := 1) (g := 0) (by simp) z
  simpa [PowerSeries.evalAt_zero] using h

@[simp]
theorem evalAtInv_const (c z : ℂ) :
    evalAtInv (algebraMap ℂ (TauCeti.puiseuxField ℂ) c) z = c := by
  have h := evalAtInv_eq_evalAt (isConvergentAtZero_const c) (N := 1) (g := PowerSeries.C c)
    (levelEmbedding_one_ofPowerSeries_C c) z
  simpa [PowerSeries.evalAt_C] using h

theorem evalAtInv_neg (φ : TauCeti.puiseuxField ℂ) (z : ℂ) :
    evalAtInv (-φ) z = -evalAtInv φ z := by
  by_cases hφ : IsConvergentAtZero φ
  · obtain ⟨N, g, -, hEq⟩ := (isConvergentAtZero_iff φ).mp hφ
    rw [evalAtInv_eq_evalAt (isConvergentAtZero_neg hφ) (N := N) (g := -g)
      (by rw [map_neg, map_neg, hEq]), evalAtInv_eq_evalAt hφ hEq, PowerSeries.evalAt_neg]
  · have hneg : ¬ IsConvergentAtZero (-φ) := fun h ↦ hφ (by simpa using isConvergentAtZero_neg h)
    rw [evalAtInv_of_not_convergent hneg, evalAtInv_of_not_convergent hφ, neg_zero]

/-- `evalAtInv` is eventually additive on `cobounded ℂ` for convergent Puiseux series. -/
theorem evalAtInv_add_eventually {φ₁ φ₂ : TauCeti.puiseuxField ℂ}
    (h₁ : IsConvergentAtZero φ₁) (h₂ : IsConvergentAtZero φ₂) :
    ∀ᶠ z : ℂ in cobounded ℂ, evalAtInv (φ₁ + φ₂) z = evalAtInv φ₁ z + evalAtInv φ₂ z := by
  obtain ⟨N, g₁, g₂, R, hR, hd₁, hd₂, hEq₁, hEq₂⟩ := isConvergentAtZero_of_common_level h₁ h₂
  filter_upwards [eventually_norm_invRoot_lt N hR] with z hz
  rw [evalAtInv_eq_evalAt (isConvergentAtZero_add h₁ h₂) (N := N) (g := g₁ + g₂)
      (by rw [map_add, map_add, hEq₁, hEq₂]),
    evalAtInv_eq_evalAt h₁ hEq₁, evalAtInv_eq_evalAt h₂ hEq₂,
    PowerSeries.OnOpenDisc.evalAt_add hd₁ hd₂ hz]

/-- `evalAtInv` is eventually subtractive on `cobounded ℂ` for convergent Puiseux series. -/
theorem evalAtInv_sub_eventually {φ₁ φ₂ : TauCeti.puiseuxField ℂ}
    (h₁ : IsConvergentAtZero φ₁) (h₂ : IsConvergentAtZero φ₂) :
    ∀ᶠ z : ℂ in cobounded ℂ, evalAtInv (φ₁ - φ₂) z = evalAtInv φ₁ z - evalAtInv φ₂ z := by
  filter_upwards [evalAtInv_add_eventually h₁ (isConvergentAtZero_neg h₂)] with z hz
  rw [sub_eq_add_neg, hz, evalAtInv_neg, ← sub_eq_add_neg]

/-- `evalAtInv` is eventually multiplicative on `cobounded ℂ` for convergent Puiseux series. -/
theorem evalAtInv_mul_eventually {φ₁ φ₂ : TauCeti.puiseuxField ℂ}
    (h₁ : IsConvergentAtZero φ₁) (h₂ : IsConvergentAtZero φ₂) :
    ∀ᶠ z : ℂ in cobounded ℂ, evalAtInv (φ₁ * φ₂) z = evalAtInv φ₁ z * evalAtInv φ₂ z := by
  obtain ⟨N, g₁, g₂, R, hR, hd₁, hd₂, hEq₁, hEq₂⟩ := isConvergentAtZero_of_common_level h₁ h₂
  filter_upwards [eventually_norm_invRoot_lt N hR] with z hz
  rw [evalAtInv_eq_evalAt (isConvergentAtZero_mul h₁ h₂) (N := N) (g := g₁ * g₂)
      (by rw [map_mul, map_mul, hEq₁, hEq₂]),
    evalAtInv_eq_evalAt h₁ hEq₁, evalAtInv_eq_evalAt h₂ hEq₂,
    PowerSeries.OnOpenDisc.evalAt_mul hd₁ hd₂ hz]

/-- As `‖z‖ → ∞`, `evalAtInv φ z` tends to the constant term `puiseuxCoeff φ 0`. -/
theorem evalAtInv_tendsto_coeff_zero {φ : TauCeti.puiseuxField ℂ} (hφ : IsConvergentAtZero φ) :
    Tendsto (evalAtInv φ) (cobounded ℂ) (𝓝 (puiseuxCoeff φ 0)) := by
  obtain ⟨N, g, hrad, hEq⟩ := (isConvergentAtZero_iff φ).mp hφ
  have hcont : ContinuousAt (PowerSeries.evalAt (A := ℂ) g) (0 : ℂ) :=
    (evalAtInv_level_powerSeries_analyticAt hrad).continuousAt
  have hval : PowerSeries.evalAt (A := ℂ) g 0 = puiseuxCoeff φ 0 := by
    rw [PowerSeries.evalAt_at_zero, ← hEq]
    have h0 : (0 : ℚ) = ((0 : ℤ) : ℚ) / (N : ℕ) := by simp
    rw [h0, puiseuxCoeff_levelEmbedding_intCast_div]
    change PowerSeries.constantCoeff g =
      (HahnSeries.ofPowerSeries ℤ ℂ g).coeff ((0 : ℕ) : ℤ)
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff]
  have hlim : Tendsto (fun z : ℂ ↦ PowerSeries.evalAt g (invRoot N z))
      (cobounded ℂ) (𝓝 (puiseuxCoeff φ 0)) := by
    rw [← hval]
    exact hcont.tendsto.comp (tendsto_invRoot_cobounded N)
  exact hlim.congr fun z ↦ (evalAtInv_eq_evalAt hφ hEq z).symm

/-! ### Section 2: Remark 1 -/

/-- Every point of a spatial infinity branch of `V(I)` lies in the vanishing locus of every
polynomial `f ∈ I` for `‖z‖ > M` (Remark 1). -/
theorem remark_R_definfinitybranch_mem_locus {I : Ideal (MvPolynomial (Fin 3) ℂ)}
    {B : SpaceInfinityBranch} (hB : IsSpaceInfinityBranchOf I B) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, M < ‖z‖ →
      ∀ f ∈ I, MvPolynomial.eval (spaceBranchCoords B z) f = 0 := by
  obtain ⟨M, hM, hmem⟩ := (isSpaceInfinityBranchOf_iff I B).mp hB
  exact ⟨M, hM, fun z hz f hf ↦ mem_spaceCurveLocus.mp (hmem z hz) f hf⟩

/-- Along any space infinity branch, `r_k(z) / z → m_k = φ_k(0)` as `‖z‖ → ∞`
(Remark 1). -/
theorem remark_R_definfinitybranch_div_tendsto (B : SpaceInfinityBranch) :
    Tendsto (fun z : ℂ ↦ branchEval B.φ₂ z / z) (cobounded ℂ) (𝓝 (puiseuxCoeff B.φ₂ 0)) ∧
    Tendsto (fun z : ℂ ↦ branchEval B.φ₃ z / z) (cobounded ℂ) (𝓝 (puiseuxCoeff B.φ₃ 0)) := by
  have hne : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz
    exact norm_pos_iff.mp (lt_of_lt_of_le one_pos hz)
  constructor
  · refine (evalAtInv_tendsto_coeff_zero B.hconv₂).congr' ?_
    filter_upwards [hne] with z hz
    rw [branchEval_def, mul_div_cancel_left₀ _ hz]
  · refine (evalAtInv_tendsto_coeff_zero B.hconv₃).congr' ?_
    filter_upwards [hne] with z hz
    rw [branchEval_def, mul_div_cancel_left₀ _ hz]

/-- Projective convergence `(1 : r₂(z)/z : r₃(z)/z : z⁻¹) → (1 : m₂ : m₃ : 0)` in `ℙ³(ℂ)` as
`‖z‖ → ∞` (Remark 1). -/
theorem remark_R_definfinitybranch_projective_tendsto (B : SpaceInfinityBranch) :
    Tendsto
      (fun z : ℂ ↦
        Projectivization.mk ℂ ![1, branchEval B.φ₂ z / z, branchEval B.φ₃ z / z, z⁻¹]
          (by intro h; have := congrFun h 0; simp at this))
      (cobounded ℂ) (𝓝 (spaceInfinityPoint B)) := by
  have hdiv := remark_R_definfinitybranch_div_tendsto B
  have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (cobounded ℂ) (𝓝 (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := ℂ))
    simpa [Function.comp_def, norm_inv] using h
  let v : ℂ → Fin 4 → ℂ := fun z ↦ ![1, branchEval B.φ₂ z / z, branchEval B.φ₃ z / z, z⁻¹]
  let v₀ : Fin 4 → ℂ := ![1, puiseuxCoeff B.φ₂ 0, puiseuxCoeff B.φ₃ 0, 0]
  have hv_ne : ∀ z : ℂ, v z ≠ 0 := fun z h ↦ by
    have := congrFun h 0; simp [v] at this
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by
    have := congrFun h 0; simp [v₀] at this
  have hv_tendsto : Tendsto v (cobounded ℂ) (𝓝 v₀) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp [v, v₀]
    · simpa [v, v₀] using hdiv.1
    · simpa [v, v₀] using hdiv.2
    · simpa [v, v₀] using hinv
  have hsub : Tendsto (fun z : ℂ ↦ (⟨v z, hv_ne z⟩ : {w : Fin 4 → ℂ // w ≠ 0}))
      (cobounded ℂ) (𝓝 ⟨v₀, hv₀_ne⟩) :=
    tendsto_subtype_rng.mpr hv_tendsto
  have hproj :=
    (Projectivization.continuous_mk' (K := ℂ) (V := Fin 4 → ℂ)).continuousAt.tendsto.comp hsub
  rw [spaceInfinityPoint_def]
  simpa [Function.comp_def, Projectivization.mk'_eq_mk, v, v₀] using hproj

/-! ### Section 3: Remark 2 -/

private lemma truncNonneg_eq_iff_coeff_sub_eq_zero {φ₁ φ₂ : TauCeti.puiseuxField ℂ}
    (h₁ : IsConvergentAtZero φ₁) (h₂ : IsConvergentAtZero φ₂)
    {N : ℕ+} {g₁ g₂ : PowerSeries ℂ}
    (hEq₁ : TauCeti.puiseuxField.levelEmbedding ℂ N (HahnSeries.ofPowerSeries ℤ ℂ g₁) = φ₁)
    (hEq₂ : TauCeti.puiseuxField.levelEmbedding ℂ N (HahnSeries.ofPowerSeries ℤ ℂ g₂) = φ₂) :
    truncNonneg φ₁ = truncNonneg φ₂ ↔ ∀ m : ℕ, m ≤ (N : ℕ) → PowerSeries.coeff m (g₁ - g₂) = 0 := by
  constructor
  · intro heq m hm
    have hq_le : ((m : ℚ) / (N : ℕ)) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr N.pos)]; exact_mod_cast hm
    have hc := congrArg (fun ψ ↦ puiseuxCoeff ψ ((m : ℚ) / (N : ℕ))) heq
    simp only [puiseuxCoeff_truncNonneg, hq_le, ↓reduceIte] at hc
    rw [← hEq₁, ← hEq₂] at hc
    have hcast : ((m : ℚ) / (N : ℕ)) = (((m : ℤ) : ℚ) / (N : ℕ)) := by simp
    rw [hcast, puiseuxCoeff_levelEmbedding_intCast_div,
      puiseuxCoeff_levelEmbedding_intCast_div] at hc
    simp only [HahnSeries.ofPowerSeries_apply_coeff] at hc
    rw [map_sub, hc, sub_self]
  · intro hcoeff
    apply puiseuxField_ext
    intro q
    rw [puiseuxCoeff_truncNonneg, puiseuxCoeff_truncNonneg]
    split_ifs with hq_le
    · by_cases hq_neg : q < 0
      · rw [puiseuxCoeff_eq_zero_of_lt_zero h₁ hq_neg, puiseuxCoeff_eq_zero_of_lt_zero h₂ hq_neg]
      · push Not at hq_neg
        by_cases hd : q.den ∣ (N : ℕ)
        · have hq := rat_eq_intCast_div_of_den_dvd hd
          set k : ℤ := q.num * ((N : ℕ) / q.den : ℤ)
          have hk_nonneg : 0 ≤ k := by
            have : (0 : ℚ) ≤ (k : ℚ) / (N : ℕ) := hq.symm ▸ hq_neg
            have h1 : (0 : ℚ) ≤ (k : ℚ) :=
              (div_nonneg_iff.mp this).elim (fun h ↦ h.1)
                (fun h ↦ absurd h.2 (not_le.mpr (Nat.cast_pos.mpr N.pos)))
            exact_mod_cast h1
          lift k to ℕ using hk_nonneg with m hm
          have hqm : ((m : ℚ) / (N : ℕ)) = q := by simpa using hq
          have hmN : m ≤ (N : ℕ) := by
            have : ((m : ℚ) / (N : ℕ)) ≤ 1 := hqm.symm ▸ hq_le
            rw [div_le_one (Nat.cast_pos.mpr N.pos)] at this
            exact_mod_cast this
          have hsub := hcoeff m hmN
          rw [map_sub, sub_eq_zero] at hsub
          rw [← hq, ← hEq₁, ← hEq₂, puiseuxCoeff_levelEmbedding_intCast_div,
            puiseuxCoeff_levelEmbedding_intCast_div]
          simpa [HahnSeries.ofPowerSeries_apply_coeff] using hsub
        · rw [← hEq₁, ← hEq₂, puiseuxCoeff_levelEmbedding_of_not_dvd N _ hd,
            puiseuxCoeff_levelEmbedding_of_not_dvd N _ hd]
    · rfl

/-- If `branchEval φ₁ (z n) - branchEval φ₂ (z n) → 0` along any sequence `‖z n‖ → ∞`, then the
non-negative-exponent truncations `truncNonneg φ₁` and `truncNonneg φ₂` coincide. -/
theorem tendsto_branchEval_sub_zero_of_seq {φ₁ φ₂ : TauCeti.puiseuxField ℂ}
    (h₁ : IsConvergentAtZero φ₁) (h₂ : IsConvergentAtZero φ₂)
    {z : ℕ → ℂ} (hz : Tendsto (fun n ↦ ‖z n‖) atTop atTop)
    (hdiff : Tendsto (fun n ↦ branchEval φ₁ (z n) - branchEval φ₂ (z n)) atTop (𝓝 0)) :
    truncNonneg φ₁ = truncNonneg φ₂ := by
  obtain ⟨N, g₁, g₂, R, hR, hd₁, hd₂, hEq₁, hEq₂⟩ := isConvergentAtZero_of_common_level h₁ h₂
  rw [truncNonneg_eq_iff_coeff_sub_eq_zero h₁ h₂ hEq₁ hEq₂]
  by_contra hnot
  push Not at hnot
  classical
  let m₀ : ℕ := Nat.find hnot
  have hm₀_spec : m₀ ≤ (N : ℕ) ∧ PowerSeries.coeff m₀ (g₁ - g₂) ≠ 0 := Nat.find_spec hnot
  have hm₀_min : ∀ j < m₀, PowerSeries.coeff j (g₁ - g₂) = 0 := fun j hj ↦ by
    by_contra hjne
    exact Nat.find_min hnot hj ⟨(lt_of_lt_of_le hj hm₀_spec.1).le, hjne⟩
  obtain ⟨s, hs_disc, hs_zero, hfactor⟩ := powerSeries_eq_X_pow_mul_shift (hd₁.sub hd₂) hm₀_min
  let r : ℝ := min R 1
  have hr : 0 < r := lt_min hR one_pos
  have hw_tendsto : Tendsto (fun n ↦ invRoot N (z n)) atTop (𝓝 0) :=
    (tendsto_invRoot_cobounded N).comp (tendsto_norm_atTop_iff_cobounded.mp hz)
  have hs_rad : 0 < s.radius := PowerSeries.radius_pos_iff.mpr
    ⟨R / 2, half_pos hR, (PowerSeries.onOpenDisc_iff.mp hs_disc) (R / 2) (half_pos hR)
      (half_lt_self hR)⟩
  have hs_tendsto : Tendsto (fun n ↦ ‖PowerSeries.evalAt (A := ℂ) s (invRoot N (z n))‖) atTop
      (𝓝 ‖PowerSeries.coeff m₀ (g₁ - g₂)‖) := by
    have hval : PowerSeries.evalAt (A := ℂ) s 0 = PowerSeries.coeff m₀ (g₁ - g₂) := by
      rw [PowerSeries.evalAt_at_zero, ← PowerSeries.coeff_zero_eq_constantCoeff, hs_zero]
      simp
    rw [← hval]
    exact ((evalAtInv_level_powerSeries_analyticAt hs_rad).continuousAt.tendsto.comp
      hw_tendsto).norm
  have hdiff_norm : Tendsto (fun n ↦ ‖branchEval φ₁ (z n) - branchEval φ₂ (z n)‖) atTop (𝓝 0) := by
    simpa using hdiff.norm
  have hle_ev : ∀ᶠ n in atTop,
      ‖PowerSeries.evalAt (A := ℂ) s (invRoot N (z n))‖ ≤
        ‖branchEval φ₁ (z n) - branchEval φ₂ (z n)‖ := by
    filter_upwards [hz.eventually (Filter.eventually_gt_atTop (r⁻¹ ^ (N : ℕ)))] with n hn
    have hz_pos : 0 < ‖z n‖ := (pow_pos (inv_pos.mpr hr) (N : ℕ)).trans hn
    have hz_ne : z n ≠ 0 := norm_pos_iff.mp hz_pos
    have hw_lt_r : ‖invRoot N (z n)‖ < r := norm_invRoot_lt_of_gt N hr hn
    have hw_lt_R : ‖invRoot N (z n)‖ < R := lt_of_lt_of_le hw_lt_r (min_le_left R 1)
    have hw_le_1 : ‖invRoot N (z n)‖ ≤ 1 := (lt_of_lt_of_le hw_lt_r (min_le_right R 1)).le
    have hdiff_eq : branchEval φ₁ (z n) - branchEval φ₂ (z n) =
        z n * (invRoot N (z n) ^ m₀ * PowerSeries.evalAt s (invRoot N (z n))) := by
      rw [branchEval_def, branchEval_def, ← mul_sub, evalAtInv_eq_evalAt h₁ hEq₁,
        evalAtInv_eq_evalAt h₂ hEq₂]
      congr 1
      have hsub_eval : PowerSeries.evalAt g₁ (invRoot N (z n)) -
          PowerSeries.evalAt g₂ (invRoot N (z n)) =
          PowerSeries.evalAt (g₁ - g₂) (invRoot N (z n)) := by
        rw [sub_eq_add_neg, sub_eq_add_neg,
          PowerSeries.OnOpenDisc.evalAt_add hd₁ hd₂.neg hw_lt_R, PowerSeries.evalAt_neg]
      rw [hsub_eval, hfactor,
        PowerSeries.OnOpenDisc.evalAt_mul (PowerSeries.onOpenDisc_X.pow m₀) hs_disc hw_lt_R,
        evalAt_pow_X]
    rw [hdiff_eq, norm_mul, norm_mul, norm_pow]
    have hge1 : 1 ≤ ‖z n‖ * ‖invRoot N (z n)‖ ^ m₀ := by
      have h1 : ‖z n‖ * ‖invRoot N (z n)‖ ^ (N : ℕ) = 1 := by
        rw [norm_invRoot_pow N hz_ne, mul_inv_cancel₀ hz_pos.ne']
      calc 1 = ‖z n‖ * ‖invRoot N (z n)‖ ^ (N : ℕ) := h1.symm
        _ ≤ ‖z n‖ * ‖invRoot N (z n)‖ ^ m₀ :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (norm_nonneg _) hw_le_1 hm₀_spec.1) (norm_nonneg _)
    calc ‖PowerSeries.evalAt s (invRoot N (z n))‖
        = 1 * ‖PowerSeries.evalAt s (invRoot N (z n))‖ := (one_mul _).symm
      _ ≤ (‖z n‖ * ‖invRoot N (z n)‖ ^ m₀) * ‖PowerSeries.evalAt s (invRoot N (z n))‖ :=
        mul_le_mul_of_nonneg_right hge1 (norm_nonneg _)
      _ = ‖z n‖ * (‖invRoot N (z n)‖ ^ m₀ * ‖PowerSeries.evalAt s (invRoot N (z n))‖) := by ring
  exact hm₀_spec.2 (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto hs_tendsto hdiff_norm hle_ev))

/-- Two convergent Puiseux branch coordinates satisfy `r₁(z) - r₂(z) → 0` as `‖z‖ → ∞` iff their
non-negative-exponent truncations agree. -/
theorem tendsto_branchEval_sub_zero_iff {φ₁ φ₂ : TauCeti.puiseuxField ℂ}
    (h₁ : IsConvergentAtZero φ₁) (h₂ : IsConvergentAtZero φ₂) :
    Tendsto (fun z : ℂ ↦ branchEval φ₁ z - branchEval φ₂ z) (cobounded ℂ) (𝓝 0) ↔
      truncNonneg φ₁ = truncNonneg φ₂ := by
  constructor
  · intro hlim
    have hz : Tendsto (fun n : ℕ ↦ ‖((n + 1 : ℕ) : ℂ)‖) atTop atTop := by
      have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      refine hnat.congr fun n ↦ ?_
      exact (Complex.norm_natCast (n + 1)).symm
    have hseq := hlim.comp (tendsto_norm_atTop_iff_cobounded.mp hz)
    exact tendsto_branchEval_sub_zero_of_seq h₁ h₂ hz hseq
  · intro htrunc
    obtain ⟨N, g₁, g₂, R, hR, hd₁, hd₂, hEq₁, hEq₂⟩ := isConvergentAtZero_of_common_level h₁ h₂
    have hcoeff := (truncNonneg_eq_iff_coeff_sub_eq_zero h₁ h₂ hEq₁ hEq₂).mp htrunc
    obtain ⟨s, hs_disc, -, hfactor⟩ := powerSeries_eq_X_pow_mul_shift (hd₁.sub hd₂)
      (fun j hj ↦ hcoeff j (Nat.lt_succ_iff.mp hj))
    have hs_rad : 0 < s.radius := PowerSeries.radius_pos_iff.mpr
      ⟨R / 2, half_pos hR, (PowerSeries.onOpenDisc_iff.mp hs_disc) (R / 2) (half_pos hR)
        (half_lt_self hR)⟩
    have hs_lim : Tendsto (fun z : ℂ ↦ PowerSeries.evalAt (A := ℂ) s (invRoot N z))
        (cobounded ℂ) (𝓝 (PowerSeries.evalAt (A := ℂ) s 0)) :=
      (evalAtInv_level_powerSeries_analyticAt hs_rad).continuousAt.tendsto.comp
        (tendsto_invRoot_cobounded N)
    have hprod : Tendsto (fun z : ℂ ↦ invRoot N z * PowerSeries.evalAt (A := ℂ) s (invRoot N z))
        (cobounded ℂ) (𝓝 0) := by
      simpa using (tendsto_invRoot_cobounded N).mul hs_lim
    refine hprod.congr' ?_
    have hz_ne : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
      filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz
      exact norm_pos_iff.mp (lt_of_lt_of_le one_pos hz)
    filter_upwards [hz_ne, eventually_norm_invRoot_lt N hR] with z hzne hwR
    rw [branchEval_def, branchEval_def, ← mul_sub, evalAtInv_eq_evalAt h₁ hEq₁,
      evalAtInv_eq_evalAt h₂ hEq₂]
    have hsub_eval : PowerSeries.evalAt g₁ (invRoot N z) -
        PowerSeries.evalAt g₂ (invRoot N z) =
        PowerSeries.evalAt (g₁ - g₂) (invRoot N z) := by
      rw [sub_eq_add_neg, sub_eq_add_neg,
        PowerSeries.OnOpenDisc.evalAt_add hd₁ hd₂.neg hwR, PowerSeries.evalAt_neg]
    rw [hsub_eval, hfactor,
      PowerSeries.OnOpenDisc.evalAt_mul (PowerSeries.onOpenDisc_X.pow ((N : ℕ) + 1)) hs_disc hwR,
      evalAt_pow_X, pow_succ, ← mul_assoc, ← mul_assoc, invRoot_pow N hzne,
      mul_inv_cancel₀ hzne, one_mul]

/-- Two space infinity branches converge iff their non-negative-exponent truncations agree in both
coordinates (Remark 2). -/
theorem remark_R_distance0_iff (B₁ B₂ : SpaceInfinityBranch) :
    BranchesConverge B₁ B₂ ↔
      truncNonneg B₁.φ₂ = truncNonneg B₂.φ₂ ∧ truncNonneg B₁.φ₃ = truncNonneg B₂.φ₃ := by
  rw [branchesConverge_iff, ← tendsto_branchEval_sub_zero_iff B₁.hconv₂ B₂.hconv₂,
    ← tendsto_branchEval_sub_zero_iff B₁.hconv₃ B₂.hconv₃]
  constructor
  · intro hdist
    have hnorm : Tendsto (fun z : ℂ ↦ ‖branchTail B₁ z - branchTail B₂ z‖) (cobounded ℂ) (𝓝 0) := by
      simpa only [dist_eq_norm] using hdist
    constructor
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun z ↦ ?_) hnorm
      simpa using PiLp.norm_apply_le (branchTail B₁ z - branchTail B₂ z) 0
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun z ↦ ?_) hnorm
      simpa using PiLp.norm_apply_le (branchTail B₁ z - branchTail B₂ z) 1
  · rintro ⟨h₂, h₃⟩
    have hsum : Tendsto (fun z : ℂ ↦ ‖branchEval B₁.φ₂ z - branchEval B₂.φ₂ z‖ +
        ‖branchEval B₁.φ₃ z - branchEval B₂.φ₃ z‖) (cobounded ℂ) (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp h₂).add
        (tendsto_zero_iff_norm_tendsto_zero.mp h₃)
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun z ↦ ?_) hsum
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : (branchTail B₁ z - branchTail B₂ z) 0 = branchEval B₁.φ₂ z - branchEval B₂.φ₂ z := by
      simp
    have h1 : (branchTail B₁ z - branchTail B₂ z) 1 = branchEval B₁.φ₃ z - branchEval B₂.φ₃ z := by
      simp
    rw [h0, h1]
    set a := ‖branchEval B₁.φ₂ z - branchEval B₂.φ₂ z‖
    set b := ‖branchEval B₁.φ₃ z - branchEval B₂.φ₃ z‖
    exact Real.sqrt_le_iff.mpr ⟨add_nonneg (norm_nonneg _) (norm_nonneg _),
      by nlinarith [norm_nonneg (branchEval B₁.φ₂ z - branchEval B₂.φ₂ z),
        norm_nonneg (branchEval B₁.φ₃ z - branchEval B₂.φ₃ z)]⟩

/-- Two convergent space infinity branches are associated with the same point at infinity
(Remark 2). -/
theorem remark_R_distance0_same_infinityPoint {B₁ B₂ : SpaceInfinityBranch}
    (h : BranchesConverge B₁ B₂) :
    spaceInfinityPoint B₁ = spaceInfinityPoint B₂ := by
  obtain ⟨h₂, h₃⟩ := (remark_R_distance0_iff B₁ B₂).mp h
  have hc₂ : puiseuxCoeff B₁.φ₂ 0 = puiseuxCoeff B₂.φ₂ 0 := by
    have := congrArg (fun ψ ↦ puiseuxCoeff ψ 0) h₂
    simpa [puiseuxCoeff_truncNonneg] using this
  have hc₃ : puiseuxCoeff B₁.φ₃ 0 = puiseuxCoeff B₂.φ₃ 0 := by
    have := congrArg (fun ψ ↦ puiseuxCoeff ψ 0) h₃
    simpa [puiseuxCoeff_truncNonneg] using this
  rw [spaceInfinityPoint_def, spaceInfinityPoint_def, Projectivization.mk_eq_mk_iff]
  refine ⟨1, ?_⟩
  simp [hc₂, hc₃]

theorem branchesConverge_refl (B : SpaceInfinityBranch) : BranchesConverge B B :=
  AlgebraicGeometry.branchesConverge_refl B

theorem branchesConverge_symm {B₁ B₂ : SpaceInfinityBranch} (h : BranchesConverge B₁ B₂) :
    BranchesConverge B₂ B₁ := by
  obtain ⟨h₂, h₃⟩ := (remark_R_distance0_iff B₁ B₂).mp h
  exact (remark_R_distance0_iff B₂ B₁).mpr ⟨h₂.symm, h₃.symm⟩

theorem branchesConverge_trans {B₁ B₂ B₃ : SpaceInfinityBranch}
    (h₁₂ : BranchesConverge B₁ B₂) (h₂₃ : BranchesConverge B₂ B₃) :
    BranchesConverge B₁ B₃ := by
  obtain ⟨h₂a, h₃a⟩ := (remark_R_distance0_iff B₁ B₂).mp h₁₂
  obtain ⟨h₂b, h₃b⟩ := (remark_R_distance0_iff B₂ B₃).mp h₂₃
  exact (remark_R_distance0_iff B₁ B₃).mpr ⟨h₂a.trans h₂b, h₃a.trans h₃b⟩

/-- Convergent space infinity branches have the same branch degree. -/
theorem branchDegree_eq_of_branchesConverge {B₁ B₂ : SpaceInfinityBranch}
    (h : BranchesConverge B₁ B₂) : branchDegree B₁ = branchDegree B₂ := by
  obtain ⟨h₂, h₃⟩ := (remark_R_distance0_iff B₁ B₂).mp h
  apply PNat.eq
  rw [branchDegree_def, branchDegree_def, h₂, h₃]

/-! ### Section 4: Conjugate Puiseux Branches -/

/-- Level-`N` Galois conjugation action on a Puiseux series `φ`: multiplies each coefficient of
exponent `q = k / N` (`q.den ∣ N`) by `ε ^ k`. -/
@[nolint defsWithUnderscore]
noncomputable def puiseuxConjugate (N : ℕ+) (ε : ℂ) (φ : TauCeti.puiseuxField ℂ) :
    TauCeti.puiseuxField ℂ := by
  classical
  refine ⟨⟨fun q ↦
    if q.den ∣ (N : ℕ) then
      ε ^ (q.num * ((N : ℕ) / q.den : ℤ)) * puiseuxCoeff φ q
    else puiseuxCoeff φ q, ?_⟩, ?_⟩
  · refine (φ : HahnSeries ℚ ℂ).isPWO_support.mono fun q hq ↦ ?_
    simp only [Function.mem_support, ne_eq] at hq ⊢
    intro hzero
    apply hq
    have hzero' : puiseuxCoeff φ q = 0 := by rwa [puiseuxCoeff_def]
    simp [hzero']
  · rw [TauCeti.mem_puiseuxField_iff_exists_den_dvd]
    obtain ⟨M, hM⟩ := TauCeti.mem_puiseuxField_iff_exists_den_dvd.mp φ.2
    refine ⟨M, fun q hq ↦ hM q ?_⟩
    change (if q.den ∣ (N : ℕ) then
      ε ^ (q.num * ((N : ℕ) / q.den : ℤ)) * puiseuxCoeff φ q else puiseuxCoeff φ q) ≠ 0 at hq
    intro hzero
    apply hq
    have hzero' : puiseuxCoeff φ q = 0 := by rwa [puiseuxCoeff_def]
    simp [hzero']

theorem puiseuxCoeff_puiseuxConjugate (N : ℕ+) (ε : ℂ) (φ : TauCeti.puiseuxField ℂ) (q : ℚ) :
    puiseuxCoeff (puiseuxConjugate N ε φ) q =
      if q.den ∣ (N : ℕ) then
        ε ^ (q.num * ((N : ℕ) / q.den : ℤ)) * puiseuxCoeff φ q
      else puiseuxCoeff φ q := by
  rw [puiseuxCoeff_def, puiseuxConjugate]

theorem puiseuxCoeff_puiseuxConjugate_intCast_div (N : ℕ+) (ε : ℂ)
    (φ : TauCeti.puiseuxField ℂ) (k : ℤ) :
    puiseuxCoeff (puiseuxConjugate N ε φ) ((k : ℚ) / (N : ℕ)) =
      ε ^ k * puiseuxCoeff φ ((k : ℚ) / (N : ℕ)) := by
  set q : ℚ := (k : ℚ) / (N : ℕ)
  have hd : q.den ∣ (N : ℕ) := rat_den_dvd_of_eq_intCast_div rfl
  have hk : q.num * ((N : ℕ) / q.den : ℤ) = k := by
    have h1 := rat_eq_intCast_div_of_den_dvd hd
    have hN : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
    have h2 : (((q.num * ((N : ℕ) / q.den : ℤ) : ℤ) : ℚ)) = (k : ℚ) := (div_left_inj₀ hN).mp h1
    exact_mod_cast h2
  rw [puiseuxCoeff_puiseuxConjugate, ite_eq_left_iff.mpr (fun h ↦ absurd hd h), hk]

theorem puiseuxCoeff_puiseuxConjugate_natCast_div (N : ℕ+) (ε : ℂ)
    (φ : TauCeti.puiseuxField ℂ) (k : ℕ) :
    puiseuxCoeff (puiseuxConjugate N ε φ) ((k : ℚ) / (N : ℕ)) =
      ε ^ k * puiseuxCoeff φ ((k : ℚ) / (N : ℕ)) := by
  simpa [zpow_natCast] using puiseuxCoeff_puiseuxConjugate_intCast_div N ε φ (k : ℤ)

@[simp]
theorem puiseuxConjugate_one (N : ℕ+) (φ : TauCeti.puiseuxField ℂ) :
    puiseuxConjugate N 1 φ = φ := by
  apply puiseuxField_ext
  intro q
  rw [puiseuxCoeff_puiseuxConjugate]
  simp

/-- Conjugation at level `N` acts on power series representatives by `PowerSeries.rescale ε`. -/
theorem puiseuxConjugate_levelEmbedding_ofPowerSeries (N : ℕ+) (ε : ℂ) (g : PowerSeries ℂ) :
    puiseuxConjugate N ε (TauCeti.puiseuxField.levelEmbedding ℂ N
      (HahnSeries.ofPowerSeries ℤ ℂ g)) =
      TauCeti.puiseuxField.levelEmbedding ℂ N
        (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.rescale ε g)) := by
  apply puiseuxField_ext
  intro q
  by_cases hd : q.den ∣ (N : ℕ)
  · have hq := rat_eq_intCast_div_of_den_dvd hd
    set k : ℤ := q.num * ((N : ℕ) / q.den : ℤ)
    rw [← hq, puiseuxCoeff_puiseuxConjugate_intCast_div,
      puiseuxCoeff_levelEmbedding_intCast_div, puiseuxCoeff_levelEmbedding_intCast_div]
    cases k with
    | ofNat m =>
      simp [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_rescale]
    | negSucc m =>
      have h1 : (HahnSeries.ofPowerSeries ℤ ℂ g).coeff (Int.negSucc m) = 0 :=
        TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨g, rfl⟩ _ (Int.negSucc_lt_zero m)
      have h2 : (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.rescale ε g)).coeff (Int.negSucc m) =
          0 :=
        TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨_, rfl⟩ _ (Int.negSucc_lt_zero m)
      rw [h1, h2, mul_zero]
  · rw [puiseuxCoeff_puiseuxConjugate, ite_eq_right_iff.mpr (fun h ↦ absurd h hd),
      puiseuxCoeff_levelEmbedding_of_not_dvd N _ hd,
      puiseuxCoeff_levelEmbedding_of_not_dvd N _ hd]

/-- Conjugation preserves analytic convergence at `0`. -/
theorem isConvergentAtZero_puiseuxConjugate {N : ℕ+} {ε : ℂ} {φ : TauCeti.puiseuxField ℂ}
    (hφ : IsConvergentAtZero φ) (hN : ramificationIndex φ ∣ N) :
    IsConvergentAtZero (puiseuxConjugate N ε φ) := by
  obtain ⟨g, R, hR, hdisc, hEq⟩ := isConvergentAtZero_at_level hφ hN
  rw [isConvergentAtZero_iff_onOpenDisc]
  let R' : ℝ := R / (‖ε‖ + 1)
  have hden_pos : 0 < ‖ε‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg ε) one_pos
  have hle : ‖ε‖ * R' ≤ R := by
    have : ‖ε‖ * R' = (‖ε‖ * R) / (‖ε‖ + 1) := by ring
    rw [this, div_le_iff₀ hden_pos]
    nlinarith
  refine ⟨N, PowerSeries.rescale ε g, R', div_pos hR hden_pos, (hdisc.mono hle).rescale, ?_⟩
  rw [← puiseuxConjugate_levelEmbedding_ofPowerSeries, hEq]

private lemma ramificationIndex_puiseuxConjugate_eq (N : ℕ+) {ε : ℂ} (hε : ε ≠ 0)
    (φ : TauCeti.puiseuxField ℂ) :
    ramificationIndex (puiseuxConjugate N ε φ) = ramificationIndex φ := by
  have hiff : ∀ M : ℕ+, ramificationIndex (puiseuxConjugate N ε φ) ∣ M ↔
      ramificationIndex φ ∣ M := by
    intro M
    rw [← mem_range_levelEmbedding_iff_ramificationIndex_dvd,
      ← mem_range_levelEmbedding_iff_ramificationIndex_dvd,
      TauCeti.puiseuxField.mem_range_levelEmbedding_iff,
      TauCeti.puiseuxField.mem_range_levelEmbedding_iff,
      LaurentSeries.mem_range_ramifiedEmbedding_iff,
      LaurentSeries.mem_range_ramifiedEmbedding_iff]
    refine forall_congr' fun q ↦ ?_
    have hsupp : (puiseuxConjugate N ε φ : HahnSeries ℚ ℂ).coeff q ≠ 0 ↔
        (φ : HahnSeries ℚ ℂ).coeff q ≠ 0 := by
      rw [← puiseuxCoeff_def, ← puiseuxCoeff_def, puiseuxCoeff_puiseuxConjugate]
      split_ifs
      · exact ⟨fun h ↦ right_ne_zero_of_mul h, fun h ↦ mul_ne_zero (zpow_ne_zero _ hε) h⟩
      · rfl
    exact ⟨fun h hq ↦ h (hsupp.mpr hq), fun h hq ↦ h (hsupp.mp hq)⟩
  apply PNat.eq
  exact Nat.dvd_antisymm (PNat.dvd_iff.mp ((hiff _).mpr dvd_rfl))
    (PNat.dvd_iff.mp ((hiff _).mp dvd_rfl))

private lemma truncNonneg_puiseuxConjugate (N : ℕ+) (ε : ℂ) (φ : TauCeti.puiseuxField ℂ) :
    truncNonneg (puiseuxConjugate N ε φ) = puiseuxConjugate N ε (truncNonneg φ) := by
  apply puiseuxField_ext
  intro q
  rw [puiseuxCoeff_truncNonneg, puiseuxCoeff_puiseuxConjugate, puiseuxCoeff_puiseuxConjugate,
    puiseuxCoeff_truncNonneg]
  split_ifs <;> simp

/-- The `j`-th conjugate of a spatial infinity branch `B`, acting via the `N`-th root of unity
`ε = exp(2π i j / N)` where `N = branchRamificationIndex B`. -/
@[nolint defsWithUnderscore]
noncomputable def spaceBranchConjugate (B : SpaceInfinityBranch) (j : ℕ) :
    SpaceInfinityBranch where
  φ₂ := puiseuxConjugate (branchRamificationIndex B)
    (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (branchRamificationIndex B : ℂ))) B.φ₂
  φ₃ := puiseuxConjugate (branchRamificationIndex B)
    (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (branchRamificationIndex B : ℂ))) B.φ₃
  hconv₂ := isConvergentAtZero_puiseuxConjugate B.hconv₂
    (PNat.dvd_iff.mpr (by rw [branchRamificationIndex_def]; exact Nat.dvd_lcm_left _ _))
  hconv₃ := isConvergentAtZero_puiseuxConjugate B.hconv₃
    (PNat.dvd_iff.mpr (by rw [branchRamificationIndex_def]; exact Nat.dvd_lcm_right _ _))

@[simp]
theorem spaceBranchConjugate_φ₂ (B : SpaceInfinityBranch) (j : ℕ) :
    (spaceBranchConjugate B j).φ₂ =
      puiseuxConjugate (branchRamificationIndex B)
        (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (branchRamificationIndex B : ℂ)))
        B.φ₂ := by
  rw [spaceBranchConjugate]

@[simp]
theorem spaceBranchConjugate_φ₃ (B : SpaceInfinityBranch) (j : ℕ) :
    (spaceBranchConjugate B j).φ₃ =
      puiseuxConjugate (branchRamificationIndex B)
        (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (branchRamificationIndex B : ℂ)))
        B.φ₃ := by
  rw [spaceBranchConjugate]

/-- The `0`-th conjugate of a branch `B` is `B` itself. -/
theorem spaceBranchConjugate_zero (B : SpaceInfinityBranch) :
    spaceBranchConjugate B 0 = B := by
  ext <;> simp

private lemma ramificationIndex_dvd_gcd_of_conjugate_eq {N : ℕ+} {φ : TauCeti.puiseuxField ℂ}
    (hφ : ramificationIndex φ ∣ N) {j₁ j₂ : ℕ}
    (heq : puiseuxConjugate N (Complex.exp (2 * Real.pi * Complex.I * (j₁ : ℂ) / (N : ℂ))) φ =
      puiseuxConjugate N (Complex.exp (2 * Real.pi * Complex.I * (j₂ : ℂ) / (N : ℂ))) φ) :
    (ramificationIndex φ : ℕ) ∣ Nat.gcd ((j₁ : ℤ) - (j₂ : ℤ)).natAbs (N : ℕ) := by
  set a : ℤ := (j₁ : ℤ) - (j₂ : ℤ)
  set d : ℕ := Nat.gcd a.natAbs (N : ℕ)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right a.natAbs N.pos
  let d' : ℕ+ := ⟨d, hd_pos⟩
  change (ramificationIndex φ : ℕ) ∣ (d' : ℕ)
  rw [← PNat.dvd_iff, ← mem_range_levelEmbedding_iff_ramificationIndex_dvd,
    TauCeti.puiseuxField.mem_range_levelEmbedding_iff,
    LaurentSeries.mem_range_ramifiedEmbedding_iff]
  intro q hq
  have hq' : puiseuxCoeff φ q ≠ 0 := by rwa [puiseuxCoeff_def]
  have hq_dvd_N : q.den ∣ (N : ℕ) :=
    (den_dvd_ramificationIndex hq').trans (PNat.dvd_iff.mp hφ)
  have hq_eq := rat_eq_intCast_div_of_den_dvd hq_dvd_N
  set k : ℤ := q.num * ((N : ℕ) / q.den : ℤ)
  have hc := congrArg (fun ψ ↦ puiseuxCoeff ψ ((k : ℚ) / (N : ℕ))) heq
  rw [puiseuxCoeff_puiseuxConjugate_intCast_div, puiseuxCoeff_puiseuxConjugate_intCast_div] at hc
  have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * (j₁ : ℂ) / (N : ℂ)) ^ k =
      Complex.exp (2 * Real.pi * Complex.I * (j₂ : ℂ) / (N : ℂ)) ^ k :=
    mul_right_cancel₀ (by rwa [hq_eq]) hc
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul] at hexp_eq
  have hexp_one : Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I * (j₁ : ℂ) / (N : ℂ)) -
      (k : ℂ) * (2 * Real.pi * Complex.I * (j₂ : ℂ) / (N : ℂ))) = 1 := by
    rw [Complex.exp_sub, hexp_eq, div_self (Complex.exp_ne_zero _)]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_one
  have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hN_ne : ((N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have hrew : (k : ℂ) * (2 * Real.pi * Complex.I * (j₁ : ℂ) / (N : ℂ)) -
      (k : ℂ) * (2 * Real.pi * Complex.I * (j₂ : ℂ) / (N : ℂ)) =
      (((k * a : ℤ) : ℂ) / (N : ℂ)) * (2 * Real.pi * Complex.I) := by
    simp only [a, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    field_simp [hN_ne]
  rw [hrew] at hm
  have hdiv : ((k * a : ℤ) : ℂ) / (N : ℂ) = (m : ℂ) := mul_right_cancel₀ h2pi hm
  have hmulZ : k * a = m * (N : ℤ) := by
    rw [div_eq_iff hN_ne] at hdiv
    exact Int.cast_injective (α := ℂ) (by rw [hdiv, Int.cast_mul, Int.cast_natCast])
  have hN_dvd_ka : (N : ℕ) ∣ k.natAbs * a.natAbs := by
    have h1 : (N : ℤ) ∣ k * a := ⟨m, by linarith⟩
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr h1
  set M : ℕ := (N : ℕ) / d
  set A : ℕ := a.natAbs / d
  have hN_eq : (N : ℕ) = d * M := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have ha_eq : a.natAbs = d * A := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hM_dvd_kA : M ∣ k.natAbs * A := by
    rw [hN_eq, ha_eq] at hN_dvd_ka
    exact (Nat.mul_dvd_mul_iff_left hd_pos).mp (by simpa [mul_left_comm, mul_assoc] using hN_dvd_ka)
  have hM_dvd_k : M ∣ k.natAbs :=
    (Nat.coprime_div_gcd_div_gcd hd_pos).symm.dvd_of_dvd_mul_right hM_dvd_kA
  obtain ⟨t, ht⟩ := Int.ofNat_dvd_left.mpr hM_dvd_k
  have hM_ne : (M : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd N.pos (Nat.gcd_dvd_right _ _)) hd_pos).ne'
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hq_div_d : q = (t : ℚ) / (d' : ℕ) := by
    rw [← hq_eq, ht, hN_eq]
    change (((M : ℤ) * t : ℤ) : ℚ) / ((d * M : ℕ) : ℚ) = (t : ℚ) / (d : ℚ)
    push_cast
    field_simp [hM_ne, hd_ne]
  exact rat_den_dvd_of_eq_intCast_div hq_div_d

/-- The `ν(B)` conjugates of a spatial infinity branch `B` are pairwise distinct, so the
conjugacy class has exact cardinality `branchRamificationIndex B`. -/
theorem spaceBranchConjugate_injective (B : SpaceInfinityBranch) :
    Function.Injective (fun j : Fin (branchRamificationIndex B) ↦ spaceBranchConjugate B j.1) := by
  intro j₁ j₂ heq
  have hφ₂ : (spaceBranchConjugate B j₁.1).φ₂ = (spaceBranchConjugate B j₂.1).φ₂ :=
    congrArg (fun b : SpaceInfinityBranch ↦ b.φ₂) heq
  have hφ₃ : (spaceBranchConjugate B j₁.1).φ₃ = (spaceBranchConjugate B j₂.1).φ₃ :=
    congrArg (fun b : SpaceInfinityBranch ↦ b.φ₃) heq
  simp only [spaceBranchConjugate_φ₂, spaceBranchConjugate_φ₃] at hφ₂ hφ₃
  have hdvd₂ := ramificationIndex_dvd_gcd_of_conjugate_eq
    (PNat.dvd_iff.mpr (by rw [branchRamificationIndex_def]; exact Nat.dvd_lcm_left _ _)) hφ₂
  have hdvd₃ := ramificationIndex_dvd_gcd_of_conjugate_eq
    (PNat.dvd_iff.mpr (by rw [branchRamificationIndex_def]; exact Nat.dvd_lcm_right _ _)) hφ₃
  set g : ℕ := Nat.gcd ((j₁.1 : ℤ) - (j₂.1 : ℤ)).natAbs (branchRamificationIndex B : ℕ)
  have hlcm : (branchRamificationIndex B : ℕ) ∣ g := by
    rw [branchRamificationIndex_def]
    exact Nat.lcm_dvd hdvd₂ hdvd₃
  have hN_dvd : (branchRamificationIndex B : ℕ) ∣ ((j₁.1 : ℤ) - (j₂.1 : ℤ)).natAbs :=
    hlcm.trans (Nat.gcd_dvd_left _ _)
  have hlt : ((j₁.1 : ℤ) - (j₂.1 : ℤ)).natAbs < (branchRamificationIndex B : ℕ) := by
    have h1 := j₁.2; have h2 := j₂.2; omega
  have hzero : ((j₁.1 : ℤ) - (j₂.1 : ℤ)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hN_dvd hlt
  exact Fin.ext (by omega)

/-- All conjugates of a spatial infinity branch share the same branch degree. -/
theorem branchDegree_spaceBranchConjugate (B : SpaceInfinityBranch) (j : ℕ) :
    branchDegree (spaceBranchConjugate B j) = branchDegree B := by
  have hε := Complex.exp_ne_zero
    (2 * Real.pi * Complex.I * (j : ℂ) / (branchRamificationIndex B : ℂ))
  apply PNat.eq
  rw [branchDegree_def, branchDegree_def, spaceBranchConjugate_φ₂, spaceBranchConjugate_φ₃,
    truncNonneg_puiseuxConjugate, truncNonneg_puiseuxConjugate,
    ramificationIndex_puiseuxConjugate_eq _ hε, ramificationIndex_puiseuxConjugate_eq _ hε]

private noncomputable def branchHomogPoly (N : ℕ+) (g₂ g₃ : PowerSeries ℂ)
    (f : MvPolynomial (Fin 3) ℂ) (t : ℂ) : ℂ :=
  ∑ m ∈ f.support,
    f.coeff m * t ^ ((N : ℕ) * (f.totalDegree - (m 0 + m 1 + m 2))) *
      (PowerSeries.evalAt (A := ℂ) g₂ t) ^ (m 1) * (PowerSeries.evalAt (A := ℂ) g₃ t) ^ (m 2)

private lemma branchHomogPoly_analyticOnNhd (N : ℕ+) {g₂ g₃ : PowerSeries ℂ} {R : ℝ} (hR : 0 < R)
    (hd₂ : g₂.OnOpenDisc R) (hd₃ : g₃.OnOpenDisc R) (f : MvPolynomial (Fin 3) ℂ) :
    AnalyticOnNhd ℂ (branchHomogPoly N g₂ g₃ f) (Metric.ball (0 : ℂ) R) := by
  have ha₂ := evalAt_analyticOnNhd hR hd₂
  have ha₃ := evalAt_analyticOnNhd hR hd₃
  unfold branchHomogPoly
  refine Finset.analyticOnNhd_fun_sum f.support fun m _ ↦ ?_
  exact (((analyticOnNhd_const.mul (analyticOnNhd_id.pow _)).mul (ha₂.pow _)).mul (ha₃.pow _))

private lemma branchHomogPoly_eq_mul_eval (N : ℕ+) (g₂ g₃ : PowerSeries ℂ)
    (f : MvPolynomial (Fin 3) ℂ) {t : ℂ} (ht : t ≠ 0) :
    branchHomogPoly N g₂ g₃ f t =
      t ^ ((N : ℕ) * f.totalDegree) *
        MvPolynomial.eval
          ![(t ^ (N : ℕ))⁻¹, (t ^ (N : ℕ))⁻¹ * PowerSeries.evalAt (A := ℂ) g₂ t,
            (t ^ (N : ℕ))⁻¹ * PowerSeries.evalAt (A := ℂ) g₃ t] f := by
  rw [branchHomogPoly, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : m 0 + m 1 + m 2 ≤ f.totalDegree := by
    have hsum : m.sum (fun _ k ↦ k) = m 0 + m 1 + m 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
    rw [← hsum]
    exact MvPolynomial.le_totalDegree hm
  have hprod : (∏ i : Fin 3,
      (![(t ^ (N : ℕ))⁻¹, (t ^ (N : ℕ))⁻¹ * PowerSeries.evalAt (A := ℂ) g₂ t,
        (t ^ (N : ℕ))⁻¹ * PowerSeries.evalAt (A := ℂ) g₃ t] i) ^ (m i)) =
      ((t ^ (N : ℕ))⁻¹) ^ (m 0 + m 1 + m 2) *
        (PowerSeries.evalAt (A := ℂ) g₂ t) ^ (m 1) *
        (PowerSeries.evalAt (A := ℂ) g₃ t) ^ (m 2) := by
    rw [Fin.prod_univ_three]
    have h0 : (![(t ^ (N : ℕ))⁻¹, (t ^ (N : ℕ))⁻¹ * PowerSeries.evalAt (A := ℂ) g₂ t,
        (t ^ (N : ℕ))⁻¹ * PowerSeries.evalAt (A := ℂ) g₃ t] : Fin 3 → ℂ) 0 =
        (t ^ (N : ℕ))⁻¹ := rfl
    have h1 : (![(t ^ (N : ℕ))⁻¹, (t ^ (N : ℕ))⁻¹ * PowerSeries.evalAt (A := ℂ) g₂ t,
        (t ^ (N : ℕ))⁻¹ * PowerSeries.evalAt (A := ℂ) g₃ t] : Fin 3 → ℂ) 1 =
        (t ^ (N : ℕ))⁻¹ * PowerSeries.evalAt (A := ℂ) g₂ t := rfl
    have h2 : (![(t ^ (N : ℕ))⁻¹, (t ^ (N : ℕ))⁻¹ * PowerSeries.evalAt (A := ℂ) g₂ t,
        (t ^ (N : ℕ))⁻¹ * PowerSeries.evalAt (A := ℂ) g₃ t] : Fin 3 → ℂ) 2 =
        (t ^ (N : ℕ))⁻¹ * PowerSeries.evalAt (A := ℂ) g₃ t := rfl
    rw [h0, h1, h2, mul_pow, mul_pow, pow_add, pow_add]
    ring
  rw [hprod]
  have hpow_cancel : t ^ ((N : ℕ) * f.totalDegree) * ((t ^ (N : ℕ))⁻¹) ^ (m 0 + m 1 + m 2) =
      t ^ ((N : ℕ) * (f.totalDegree - (m 0 + m 1 + m 2))) := by
    have hsub : (N : ℕ) * f.totalDegree =
        (N : ℕ) * (f.totalDegree - (m 0 + m 1 + m 2)) + (N : ℕ) * (m 0 + m 1 + m 2) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hdeg]
    rw [hsub, pow_add, inv_pow, ← pow_mul, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ ht), mul_one]
  calc f.coeff m * t ^ ((N : ℕ) * (f.totalDegree - (m 0 + m 1 + m 2))) *
        PowerSeries.evalAt g₂ t ^ m 1 * PowerSeries.evalAt g₃ t ^ m 2
      = f.coeff m * (t ^ ((N : ℕ) * f.totalDegree) * ((t ^ (N : ℕ))⁻¹) ^ (m 0 + m 1 + m 2)) *
        PowerSeries.evalAt g₂ t ^ m 1 * PowerSeries.evalAt g₃ t ^ m 2 := by rw [hpow_cancel]
    _ = t ^ ((N : ℕ) * f.totalDegree) *
        (f.coeff m * (((t ^ (N : ℕ))⁻¹) ^ (m 0 + m 1 + m 2) *
          PowerSeries.evalAt g₂ t ^ m 1 * PowerSeries.evalAt g₃ t ^ m 2)) := by ring

private lemma invRoot_inv_pow_real (N : ℕ+) {t : ℝ} (ht : 0 < t) :
    invRoot N (((t ^ (N : ℕ))⁻¹ : ℝ) : ℂ) = (t : ℂ) := by
  rw [invRoot_def]
  have hinv : ((((t ^ (N : ℕ))⁻¹ : ℝ) : ℂ))⁻¹ = (((t ^ (N : ℕ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, inv_inv]
  rw [hinv, ← Complex.ofReal_log (pow_pos ht _).le, Real.log_pow]
  have hN : ((N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have hdiv : (((N : ℕ) * Real.log t : ℝ) : ℂ) / (N : ℂ) = (Real.log t : ℂ) := by
    push_cast
    exact mul_div_cancel_left₀ _ hN
  rw [hdiv, ← Complex.ofReal_exp, Real.exp_log ht]

private lemma branchHomogPoly_eqOn_zero_of_isSpaceInfinityBranchOf
    {I : Ideal (MvPolynomial (Fin 3) ℂ)} {B : SpaceInfinityBranch}
    (hB : IsSpaceInfinityBranchOf I B) {N : ℕ+} {g₂ g₃ : PowerSeries ℂ} {R : ℝ}
    (hR : 0 < R) (hd₂ : g₂.OnOpenDisc R) (hd₃ : g₃.OnOpenDisc R)
    (hEq₂ : TauCeti.puiseuxField.levelEmbedding ℂ N (HahnSeries.ofPowerSeries ℤ ℂ g₂) = B.φ₂)
    (hEq₃ : TauCeti.puiseuxField.levelEmbedding ℂ N (HahnSeries.ofPowerSeries ℤ ℂ g₃) = B.φ₃)
    {f : MvPolynomial (Fin 3) ℂ} (hf : f ∈ I) :
    Set.EqOn (branchHomogPoly N g₂ g₃ f) 0 (Metric.ball 0 R) := by
  obtain ⟨M, hM, hmem⟩ := (isSpaceInfinityBranchOf_iff I B).mp hB
  have hana := branchHomogPoly_analyticOnNhd N hR hd₂ hd₃ f
  have hfreq : ∃ᶠ t in 𝓝[≠] (0 : ℂ), branchHomogPoly N g₂ g₃ f t = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [Metric.mem_nhdsWithin_iff] at hU
    obtain ⟨δ, hδ, hsub⟩ := hU
    let t : ℝ := min (δ / 2) (min (R / 2) (min (1 / 2) ((M + 1)⁻¹ / 2)))
    have ht_pos : 0 < t := lt_min (half_pos hδ)
      (lt_min (half_pos hR) (lt_min (by norm_num) (half_pos (inv_pos.mpr (by linarith)))))
    have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have ht_lt_1 : t < 1 := lt_of_le_of_lt
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by norm_num)
    have ht_lt_inv : t < (M + 1)⁻¹ := lt_of_le_of_lt
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      (half_lt_self (inv_pos.mpr (by linarith)))
    refine ⟨(t : ℂ), hsub ⟨?_, ?_⟩, ?_⟩
    · simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht_pos]
      exact ht_lt_δ
    · exact Set.mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr ht_pos.ne')
    · have htC_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      rw [branchHomogPoly_eq_mul_eval N g₂ g₃ f htC_ne]
      set z : ℂ := (((t ^ (N : ℕ))⁻¹ : ℝ) : ℂ)
      have hz_gt : M < ‖z‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht_pos _))]
        have hpow_le : t ^ (N : ℕ) ≤ t := by
          simpa using pow_le_pow_of_le_one ht_pos.le ht_lt_1.le N.pos
        have hgt1 : M + 1 < (t ^ (N : ℕ))⁻¹ := by
          simpa using inv_strictAnti₀ (pow_pos ht_pos (N : ℕ)) (lt_of_le_of_lt hpow_le ht_lt_inv)
        linarith
      have hcoords : ![((t : ℂ) ^ (N : ℕ))⁻¹,
          ((t : ℂ) ^ (N : ℕ))⁻¹ * PowerSeries.evalAt (A := ℂ) g₂ (t : ℂ),
          ((t : ℂ) ^ (N : ℕ))⁻¹ * PowerSeries.evalAt (A := ℂ) g₃ (t : ℂ)] =
          spaceBranchCoords B z := by
        have hinv_eq : ((t : ℂ) ^ (N : ℕ))⁻¹ = z := by simp [z]
        rw [spaceBranchCoords_def, branchEval_def, branchEval_def,
          evalAtInv_eq_evalAt B.hconv₂ hEq₂ z, evalAtInv_eq_evalAt B.hconv₃ hEq₃ z,
          invRoot_inv_pow_real N ht_pos, hinv_eq]
      have hzero := mem_spaceCurveLocus.mp (hmem z hz_gt) f hf
      rw [hcoords, hzero, mul_zero]
  exact hana.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) R).isPreconnected (Metric.mem_ball_self hR) hfreq

/-- Every conjugate of an infinity branch of `V(I)` is also an infinity branch of `V(I)`
(analytic continuation across the `ν(B)` roots of unity). -/
theorem isSpaceInfinityBranchOf_conjugate {I : Ideal (MvPolynomial (Fin 3) ℂ)}
    {B : SpaceInfinityBranch} (hB : IsSpaceInfinityBranchOf I B) (j : ℕ) :
    IsSpaceInfinityBranchOf I (spaceBranchConjugate B j) := by
  let N := branchRamificationIndex B
  obtain ⟨g₂, R₂, hR₂, hd₂, hEq₂⟩ := isConvergentAtZero_at_level B.hconv₂
    (PNat.dvd_iff.mpr (by rw [branchRamificationIndex_def]; exact Nat.dvd_lcm_left _ _))
  obtain ⟨g₃, R₃, hR₃, hd₃, hEq₃⟩ := isConvergentAtZero_at_level B.hconv₃
    (PNat.dvd_iff.mpr (by rw [branchRamificationIndex_def]; exact Nat.dvd_lcm_right _ _))
  let R := min R₂ R₃
  have hR : 0 < R := lt_min hR₂ hR₃
  have hd₂' : g₂.OnOpenDisc R := hd₂.mono (min_le_left _ _)
  have hd₃' : g₃.OnOpenDisc R := hd₃.mono (min_le_right _ _)
  let ε : ℂ := Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))
  have hε_norm : ‖ε‖ = 1 := by
    have hrew : 2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ) =
        (((2 * Real.pi * (j : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    change ‖Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))‖ = 1
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  have hε_pow : ε ^ (N : ℕ) = 1 := by
    change Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ)) ^ (N : ℕ) = 1
    rw [← Complex.exp_nat_mul]
    have hN_ne : ((N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
    have hrew : ((N : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ)) =
        ((j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hN_ne]; push_cast; ring
    rw [hrew, Complex.exp_int_mul_two_pi_mul_I]
  rw [isSpaceInfinityBranchOf_iff]
  refine ⟨R⁻¹ ^ (N : ℕ), pow_pos (inv_pos.mpr hR) (N : ℕ), fun z hz ↦ ?_⟩
  rw [mem_spaceCurveLocus]
  intro f hf
  have hEqOn := branchHomogPoly_eqOn_zero_of_isSpaceInfinityBranchOf hB hR hd₂' hd₃' hEq₂ hEq₃ hf
  have hz_ne : z ≠ 0 := norm_pos_iff.mp ((pow_pos (inv_pos.mpr hR) (N : ℕ)).trans hz)
  let w : ℂ := invRoot N z
  let t : ℂ := ε * w
  have ht_mem : t ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, hε_norm, one_mul]
    exact norm_invRoot_lt_of_gt N hR hz
  have ht_ne : t ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (invRoot_ne_zero N z)
  have ht_pow : (t ^ (N : ℕ))⁻¹ = z := by
    rw [show t = ε * w from rfl, mul_pow, hε_pow, one_mul, invRoot_pow N hz_ne, inv_inv]
  have hF0 : branchHomogPoly N g₂ g₃ f t = 0 := hEqOn ht_mem
  rw [branchHomogPoly_eq_mul_eval N g₂ g₃ f ht_ne] at hF0
  have heval0 : MvPolynomial.eval
      ![(t ^ (N : ℕ))⁻¹, (t ^ (N : ℕ))⁻¹ * PowerSeries.evalAt (A := ℂ) g₂ t,
        (t ^ (N : ℕ))⁻¹ * PowerSeries.evalAt (A := ℂ) g₃ t] f = 0 :=
    (mul_eq_zero.mp hF0).resolve_left (pow_ne_zero _ ht_ne)
  have hcoords : spaceBranchCoords (spaceBranchConjugate B j) z =
      ![(t ^ (N : ℕ))⁻¹, (t ^ (N : ℕ))⁻¹ * PowerSeries.evalAt (A := ℂ) g₂ t,
        (t ^ (N : ℕ))⁻¹ * PowerSeries.evalAt (A := ℂ) g₃ t] := by
    have hconj₂ : TauCeti.puiseuxField.levelEmbedding ℂ N
        (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.rescale ε g₂)) =
        (spaceBranchConjugate B j).φ₂ := by
      rw [spaceBranchConjugate_φ₂, ← hEq₂, puiseuxConjugate_levelEmbedding_ofPowerSeries]
    have hconj₃ : TauCeti.puiseuxField.levelEmbedding ℂ N
        (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.rescale ε g₃)) =
        (spaceBranchConjugate B j).φ₃ := by
      rw [spaceBranchConjugate_φ₃, ← hEq₃, puiseuxConjugate_levelEmbedding_ofPowerSeries]
    rw [spaceBranchCoords_def, branchEval_def, branchEval_def,
      evalAtInv_eq_evalAt (spaceBranchConjugate B j).hconv₂ hconj₂ z,
      evalAtInv_eq_evalAt (spaceBranchConjugate B j).hconv₃ hconj₃ z,
      PowerSeries.evalAt_rescale, PowerSeries.evalAt_rescale, ht_pow]
    rfl
  rwa [hcoords]

/-! ### Section 5: Right Half-Plane Lipschitz Bound and Isolated Zeros -/

/-- On a sufficiently far right half-plane `{z : ℂ | M < z.re}`, every convergent Puiseux branch
coordinate `branchEval φ` is globally Lipschitz. -/
theorem branchEval_lipschitz_rightHalfPlane {φ : TauCeti.puiseuxField ℂ}
    (hφ : IsConvergentAtZero φ) :
    ∃ (M L : ℝ), 0 < M ∧ 0 < L ∧
      ∀ z₁ z₂ : ℂ, M < z₁.re → M < z₂.re →
        ‖branchEval φ z₁ - branchEval φ z₂‖ ≤ L * ‖z₁ - z₂‖ := by
  obtain ⟨N, g, R, hR, hdisc, hEq⟩ := (isConvergentAtZero_iff_onOpenDisc φ).mp hφ
  have hana : AnalyticOnNhd ℂ (PowerSeries.evalAt (A := ℂ) g) (Metric.ball (0 : ℂ) R) :=
    evalAt_analyticOnNhd hR hdisc
  have hana_deriv : AnalyticOnNhd ℂ (deriv (PowerSeries.evalAt (A := ℂ) g))
      (Metric.ball (0 : ℂ) R) := hana.deriv
  have hsub : Metric.closedBall (0 : ℂ) (R / 2) ⊆ Metric.ball (0 : ℂ) R :=
    Metric.closedBall_subset_ball (half_lt_self hR)
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) (R / 2)) := isCompact_closedBall 0 (R / 2)
  obtain ⟨C₁, hC₁⟩ := hcomp.exists_bound_of_continuousOn (hana.continuousOn.mono hsub)
  obtain ⟨C₂, hC₂⟩ := hcomp.exists_bound_of_continuousOn (hana_deriv.continuousOn.mono hsub)
  let M : ℝ := max 1 ((R / 2)⁻¹ ^ (N : ℕ))
  let L : ℝ := max C₁ 0 + max C₂ 0 * (R / 2) + 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hL_pos : 0 < L := by
    change 0 < max C₁ 0 + max C₂ 0 * (R / 2) + 1
    have h1 : 0 ≤ max C₁ 0 := le_max_right _ _
    have h2 : 0 ≤ max C₂ 0 * (R / 2) := mul_nonneg (le_max_right _ _) (half_pos hR).le
    linarith
  refine ⟨M, L, hM_pos, hL_pos, fun z₁ z₂ hz₁ hz₂ ↦ ?_⟩
  let S : Set ℂ := {z : ℂ | M < z.re}
  have hS_convex : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have hx' : M < x.re := hx
    have hy' : M < y.re := hy
    change M < (a • x + b • y).re
    rw [Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
    simp only [zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, zero_add, one_mul]
      exact hy'
    · calc M = a * M + b * M := by nlinarith
        _ < a * x.re + b * y.re := add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left hx' ha_pos) (mul_le_mul_of_nonneg_left (le_of_lt hy') hb)
  let f' : ℂ → ℂ := fun z ↦
    PowerSeries.evalAt (A := ℂ) g (invRoot N z) -
      deriv (PowerSeries.evalAt (A := ℂ) g) (invRoot N z) * invRoot N z / (N : ℂ)
  have hderiv : ∀ z ∈ S, HasDerivWithinAt (branchEval φ) (f' z) S z := by
    intro z hz
    have hz_re_pos : 0 < z.re := hM_pos.trans hz
    have hz_gt_M : M < ‖z‖ := lt_of_lt_of_le hz (Complex.re_le_norm z)
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (hM_pos.trans hz_gt_M)
    have hz_inv_slit : z⁻¹ ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      rw [Complex.inv_re]
      exact div_pos hz_re_pos (Complex.normSq_pos.mpr hz_ne)
    have hw_lt : ‖invRoot N z‖ < R / 2 :=
      norm_invRoot_lt_of_gt N (half_pos hR) (lt_of_le_of_lt (le_max_right _ _) hz_gt_M)
    have hw_ball : invRoot N z ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hw_lt.trans (half_lt_self hR)
    have hw_deriv : HasDerivAt (invRoot N) (invRoot N z * (-z⁻¹ / (N : ℂ))) z := by
      have hexp := (((hasDerivAt_inv hz_ne).clog hz_inv_slit).div_const (N : ℂ)).cexp
      have hfun : (fun w : ℂ ↦ Complex.exp (Complex.log w⁻¹ / (N : ℂ))) = invRoot N :=
        funext fun w ↦ (invRoot_def N w).symm
      rw [hfun] at hexp
      have hsimp : Complex.exp (Complex.log z⁻¹ / (N : ℂ)) * ((-(z ^ 2)⁻¹ / z⁻¹) / (N : ℂ)) =
          invRoot N z * (-z⁻¹ / (N : ℂ)) := by
        rw [← invRoot_def]
        congr 1
        have hN_ne : ((N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
        field_simp [hz_ne, hN_ne]
      rwa [hsimp] at hexp
    have hg_deriv : HasDerivAt (PowerSeries.evalAt (A := ℂ) g)
        (deriv (PowerSeries.evalAt (A := ℂ) g) (invRoot N z)) (invRoot N z) :=
      (hana (invRoot N z) hw_ball).differentiableAt.hasDerivAt
    have hmul_deriv := (hasDerivAt_id z).mul (hg_deriv.comp z hw_deriv)
    have hfun_eq : (id * (PowerSeries.evalAt (A := ℂ) g ∘ invRoot N)) = branchEval φ :=
      funext fun w ↦ by
        simp only [Pi.mul_apply, id_eq, Function.comp_apply]
        rw [branchEval_def, evalAtInv_eq_evalAt hφ hEq w]
    rw [hfun_eq] at hmul_deriv
    have hval_eq : 1 * (PowerSeries.evalAt (A := ℂ) g ∘ invRoot N) z +
        id z * (deriv (PowerSeries.evalAt (A := ℂ) g) (invRoot N z) *
          (invRoot N z * (-z⁻¹ / (N : ℂ)))) = f' z := by
      have hN_ne : ((N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
      simp only [Function.comp_apply, id_eq, f']
      field_simp [hz_ne, hN_ne]
      ring
    rw [hval_eq] at hmul_deriv
    exact hmul_deriv.hasDerivWithinAt
  have hbound : ∀ z ∈ S, ‖f' z‖ ≤ L := by
    intro z hz
    have hz_gt_M : M < ‖z‖ := lt_of_lt_of_le hz (Complex.re_le_norm z)
    have hw_lt : ‖invRoot N z‖ < R / 2 :=
      norm_invRoot_lt_of_gt N (half_pos hR) (lt_of_le_of_lt (le_max_right _ _) hz_gt_M)
    have hw_cl : invRoot N z ∈ Metric.closedBall (0 : ℂ) (R / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hw_lt.le
    have h1 : ‖PowerSeries.evalAt (A := ℂ) g (invRoot N z)‖ ≤ max C₁ 0 :=
      (hC₁ _ hw_cl).trans (le_max_left _ _)
    have h2 : ‖deriv (PowerSeries.evalAt (A := ℂ) g) (invRoot N z)‖ ≤ max C₂ 0 :=
      (hC₂ _ hw_cl).trans (le_max_left _ _)
    have hN_ge : (1 : ℝ) ≤ (N : ℕ) := by exact_mod_cast N.pos
    have hdiv_le : ‖deriv (PowerSeries.evalAt (A := ℂ) g) (invRoot N z) *
        invRoot N z / (N : ℂ)‖ ≤ max C₂ 0 * (R / 2) := by
      rw [norm_div, norm_mul, Complex.norm_natCast]
      exact (div_le_self (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hN_ge).trans
        (mul_le_mul h2 hw_lt.le (norm_nonneg _) (le_max_right _ _))
    calc ‖f' z‖
        ≤ ‖PowerSeries.evalAt (A := ℂ) g (invRoot N z)‖ +
            ‖deriv (PowerSeries.evalAt (A := ℂ) g) (invRoot N z) * invRoot N z / (N : ℂ)‖ :=
          norm_sub_le _ _
      _ ≤ max C₁ 0 + max C₂ 0 * (R / 2) := add_le_add h1 hdiv_le
      _ ≤ L := by simp only [L]; linarith
  exact hS_convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hz₂ hz₁

/-- Isolated-zeros dichotomy for space infinity branches: for any ideal `I`, either `B` is an
infinity branch of `V(I)`, or `spaceBranchCoords B z` avoids `V(I)` for all sufficiently large
`‖z‖`. -/
theorem isSpaceInfinityBranchOf_or_eventually_not_mem (I : Ideal (MvPolynomial (Fin 3) ℂ))
    (B : SpaceInfinityBranch) :
    IsSpaceInfinityBranchOf I B ∨
      ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, M < ‖z‖ → spaceBranchCoords B z ∉ spaceCurveLocus I := by
  obtain ⟨N, g₂, g₃, R, hR, hd₂, hd₃, hEq₂, hEq₃⟩ :=
    isConvergentAtZero_of_common_level B.hconv₂ B.hconv₃
  by_cases hall : ∀ f ∈ I, Set.EqOn (branchHomogPoly N g₂ g₃ f) 0 (Metric.ball 0 R)
  · left
    rw [isSpaceInfinityBranchOf_iff]
    refine ⟨R⁻¹ ^ (N : ℕ), pow_pos (inv_pos.mpr hR) (N : ℕ), fun z hz ↦ ?_⟩
    rw [mem_spaceCurveLocus]
    intro f hf
    have hz_ne : z ≠ 0 := norm_pos_iff.mp ((pow_pos (inv_pos.mpr hR) (N : ℕ)).trans hz)
    let w : ℂ := invRoot N z
    have hw_mem : w ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]; exact norm_invRoot_lt_of_gt N hR hz
    have hw_ne : w ≠ 0 := invRoot_ne_zero N z
    have hF0 : branchHomogPoly N g₂ g₃ f w = 0 := hall f hf hw_mem
    rw [branchHomogPoly_eq_mul_eval N g₂ g₃ f hw_ne] at hF0
    have heval0 := (mul_eq_zero.mp hF0).resolve_left (pow_ne_zero _ hw_ne)
    have hw_pow : (w ^ (N : ℕ))⁻¹ = z := by
      rw [show w = invRoot N z from rfl, invRoot_pow N hz_ne, inv_inv]
    have hcoords : spaceBranchCoords B z =
        ![(w ^ (N : ℕ))⁻¹, (w ^ (N : ℕ))⁻¹ * PowerSeries.evalAt (A := ℂ) g₂ w,
          (w ^ (N : ℕ))⁻¹ * PowerSeries.evalAt (A := ℂ) g₃ w] := by
      rw [spaceBranchCoords_def, branchEval_def, branchEval_def,
        evalAtInv_eq_evalAt B.hconv₂ hEq₂ z, evalAtInv_eq_evalAt B.hconv₃ hEq₃ z, hw_pow]
    rwa [hcoords]
  · right
    push Not at hall
    obtain ⟨f, hf, hnotEq⟩ := hall
    have hana := branchHomogPoly_analyticOnNhd N hR hd₂ hd₃ f
    have hnotFreq : ¬ ∃ᶠ t in 𝓝[≠] (0 : ℂ), branchHomogPoly N g₂ g₃ f t = 0 := fun hfreq ↦
      hnotEq (hana.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball (0 : ℂ) R).isPreconnected (Metric.mem_ball_self hR) hfreq)
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℂ), branchHomogPoly N g₂ g₃ f t ≠ 0 :=
      Filter.not_frequently.mp hnotFreq
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_ne⟩ := hev
    let r : ℝ := min δ R
    have hr : 0 < r := lt_min hδ hR
    refine ⟨r⁻¹ ^ (N : ℕ), pow_pos (inv_pos.mpr hr) (N : ℕ), fun z hz hmem ↦ ?_⟩
    have hz_ne : z ≠ 0 := norm_pos_iff.mp ((pow_pos (inv_pos.mpr hr) (N : ℕ)).trans hz)
    let w : ℂ := invRoot N z
    have hw_lt_r : ‖w‖ < r := norm_invRoot_lt_of_gt N hr hz
    have hw_ne : w ≠ 0 := invRoot_ne_zero N z
    have hF_ne : branchHomogPoly N g₂ g₃ f w ≠ 0 :=
      hδ_ne (by simpa [dist_zero_right] using lt_of_lt_of_le hw_lt_r (min_le_left _ _))
        (Set.mem_compl_singleton_iff.mpr hw_ne)
    rw [branchHomogPoly_eq_mul_eval N g₂ g₃ f hw_ne] at hF_ne
    have hw_pow : (w ^ (N : ℕ))⁻¹ = z := by
      rw [show w = invRoot N z from rfl, invRoot_pow N hz_ne, inv_inv]
    have hcoords : spaceBranchCoords B z =
        ![(w ^ (N : ℕ))⁻¹, (w ^ (N : ℕ))⁻¹ * PowerSeries.evalAt (A := ℂ) g₂ w,
          (w ^ (N : ℕ))⁻¹ * PowerSeries.evalAt (A := ℂ) g₃ w] := by
      rw [spaceBranchCoords_def, branchEval_def, branchEval_def,
        evalAtInv_eq_evalAt B.hconv₂ hEq₂ z, evalAtInv_eq_evalAt B.hconv₃ hEq₃ z, hw_pow]
    have heval0 : MvPolynomial.eval (spaceBranchCoords B z) f = 0 :=
      mem_spaceCurveLocus.mp hmem f hf
    rw [hcoords] at heval0
    exact hF_ne (by rw [heval0, mul_zero])

end Papers.arxiv_2503_03390
