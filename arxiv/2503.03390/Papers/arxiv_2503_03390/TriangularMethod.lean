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

public import Papers.arxiv_2503_03390.Defs
public import Papers.arxiv_2503_03390.Examples
public import Papers.arxiv_2503_03390.ParamCurve
public import Papers.arxiv_2503_03390.TriangularCore

import Mathlib.GroupTheory.OrderOfElement
import Papers.arxiv_2503_03390.PuiseuxCovering
import Papers.arxiv_2503_03390.PuiseuxEval
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Triangular Asymptote Method for Implicit Algebraic Space Curves

This module connects the formal triangular algebraic system (`TriangularCore`) to genuine complex
algebraic space curves, birational plane-to-space lifting (`PuiseuxCovering`), and polynomial
parametrizations (`ParamCurve`), proving Theorem 3, Remark 6, and
Corollary 2 of Sonia Pérez-Díaz, Li-Yong Shen, Xin-Yu Wang, and
R. Magdalena-Benedicto (*Infinity Branches and Asymptotic Analysis of Algebraic Space Curves: New
Techniques and Applications*, `arXiv:2503.03390`), plus a joint-hypothesis instantiation on
Example 1. All results are proved under standard Lean axioms.

## Source correspondence

From `SpacialCurves-Method.tex` (`arXiv:2503.03390`):
* Theorem 3: `theorem_T_final`, `theorem_T_final_of_ramification_eq_degree`.
* Remark 6: items 1 & 3 in `theorem_T_final`, item 2 in
  `remark_R_infpoint3_infinityPoint`.
* Corollary 2: `corollary_C_final`.
* Example 1 / Example 3: `ex1_triangular_method_instantiation`.
-/

public section

open Filter Topology Bornology
open scoped LaurentSeries LinearAlgebra.Projectivization ENNReal

namespace Papers.arxiv_2503_03390

/-! ### Private Helpers for Open-Disc Evaluation, Shifts, and Expansions -/

private lemma eventually_ne_zero_cobounded : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz
  exact norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz)

private lemma eventually_norm_invRoot_lt_tm (k : ℕ+) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ z in cobounded ℂ, ‖invRoot k z‖ < R := by
  filter_upwards [(Metric.tendsto_nhds.mp (tendsto_invRoot_cobounded k)) R hR] with z hz
  simpa [Complex.dist_eq] using hz

private lemma evalAt_pow_X_tm (n : ℕ) (w : ℂ) :
    PowerSeries.evalAt (A := ℂ) ((PowerSeries.X : PowerSeries ℂ) ^ n) w = w ^ n := by
  induction n with
  | zero => simp [PowerSeries.evalAt_one]
  | succ n ih =>
    have hX : (PowerSeries.X : PowerSeries ℂ).OnOpenDisc (‖w‖ + 1) := PowerSeries.onOpenDisc_X
    rw [pow_succ, PowerSeries.OnOpenDisc.evalAt_mul (hX.pow n) hX (lt_add_one ‖w‖), ih,
      PowerSeries.evalAt_X, pow_succ]

private lemma aeval_onOpenDisc_and_evalAt {g : PowerSeries ℂ} {R : ℝ}
    (hg : g.OnOpenDisc R) (k : ℕ) (H : MvPolynomial (Fin 3) ℂ) :
    (MvPolynomial.aeval ![1, g, PowerSeries.X ^ k] H).OnOpenDisc R ∧
      ∀ w : ℂ, ‖w‖ < R →
        PowerSeries.evalAt (A := ℂ) (MvPolynomial.aeval ![1, g, PowerSeries.X ^ k] H) w =
          MvPolynomial.eval ![1, PowerSeries.evalAt (A := ℂ) g w, w ^ k] H := by
  induction H using MvPolynomial.induction_on with
  | C c => exact ⟨by simp [PowerSeries.onOpenDisc_C], fun _ _ ↦ by simp [PowerSeries.evalAt_C]⟩
  | add p q ihp ihq =>
    exact ⟨by rw [map_add]; exact ihp.1.add ihq.1, fun w hw ↦ by
      rw [map_add, map_add, PowerSeries.OnOpenDisc.evalAt_add ihp.1 ihq.1 hw,
        ihp.2 w hw, ihq.2 w hw]⟩
  | mul_X p i ihp =>
    have hi : ((![1, g, PowerSeries.X ^ k] : Fin 3 → PowerSeries ℂ) i).OnOpenDisc R := by
      fin_cases i
      · exact PowerSeries.onOpenDisc_one
      · exact hg
      · exact PowerSeries.onOpenDisc_X.pow k
    have hev : ∀ w : ℂ,
        PowerSeries.evalAt (A := ℂ) ((![1, g, PowerSeries.X ^ k] : Fin 3 → PowerSeries ℂ) i) w =
          (![1, PowerSeries.evalAt (A := ℂ) g w, w ^ k] : Fin 3 → ℂ) i := fun w ↦ by
      fin_cases i <;> simp [PowerSeries.evalAt_one, evalAt_pow_X_tm]
    exact ⟨by rw [map_mul, MvPolynomial.aeval_X]; exact ihp.1.mul hi, fun w hw ↦ by
      rw [map_mul, MvPolynomial.aeval_X, map_mul, MvPolynomial.eval_X,
        PowerSeries.OnOpenDisc.evalAt_mul ihp.1 hi hw, ihp.2 w hw, hev w]⟩

private lemma onOpenDisc_expand_tm {g : PowerSeries ℂ} {R : ℝ} (hg : g.OnOpenDisc R) (d : ℕ+) :
    (PowerSeries.expand (d : ℕ) d.ne_zero g).OnOpenDisc (min R 1) := by
  rw [PowerSeries.onOpenDisc_iff]
  intro r hr hrR
  have hpow_le : r ^ (d : ℕ) ≤ r := by
    simpa using pow_le_pow_of_le_one hr.le (lt_of_lt_of_le hrR (min_le_right R 1)).le d.pos
  have hres := (PowerSeries.onOpenDisc_iff.mp hg) (r ^ (d : ℕ)) (pow_pos hr _)
    (hpow_le.trans_lt (lt_of_lt_of_le hrR (min_le_left R 1)))
  rw [PowerSeries.isRestricted_iff', Metric.tendsto_atTop] at hres ⊢
  intro ε hε; obtain ⟨K, hK⟩ := hres ε hε
  refine ⟨(d : ℕ) * K, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _))]
  by_cases hdvd : (d : ℕ) ∣ n
  · obtain ⟨m, rfl⟩ := hdvd
    have hKm := hK m (Nat.le_of_mul_le_mul_left hn d.pos)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (pow_pos hr _).le _))] at hKm
    rwa [PowerSeries.coeff_expand_mul, pow_mul]
  · simp [PowerSeries.coeff_expand, hdvd, hε]

private lemma evalAt_expand_tm (d : ℕ+) (g : PowerSeries ℂ) (w : ℂ) :
    PowerSeries.evalAt (A := ℂ) (PowerSeries.expand (d : ℕ) d.ne_zero g) w =
      PowerSeries.evalAt (A := ℂ) g (w ^ (d : ℕ)) := by
  rw [PowerSeries.evalAt_def, PowerSeries.evalAt_def,
    ← (mul_right_injective₀ d.ne_zero).tsum_eq
      (f := fun n ↦ PowerSeries.coeff n (PowerSeries.expand (d : ℕ) d.ne_zero g) • w ^ n)]
  · exact tsum_congr fun m ↦ by rw [PowerSeries.coeff_expand_mul, pow_mul]
  · intro n hn; by_contra hnot
    exact hn (by simp [PowerSeries.coeff_expand, show ¬ (d : ℕ) ∣ n from
      fun ⟨m, hm⟩ ↦ hnot ⟨m, hm.symm⟩])

private lemma radius_pos_of_onOpenDisc {g : PowerSeries ℂ} {R : ℝ} (hR : 0 < R)
    (hg : g.OnOpenDisc R) : 0 < g.radius :=
  PowerSeries.radius_pos_iff.mpr ⟨R / 2, half_pos hR,
    (PowerSeries.onOpenDisc_iff.mp hg) (R / 2) (half_pos hR) (half_lt_self hR)⟩

private lemma exists_onOpenDisc_of_expand_tm {g : PowerSeries ℂ} {d : ℕ+} {R : ℝ} (hR : 0 < R)
    (hexp : (PowerSeries.expand (d : ℕ) d.ne_zero g).OnOpenDisc R) :
    ∃ R' : ℝ, 0 < R' ∧ g.OnOpenDisc R' := by
  have hres := (PowerSeries.onOpenDisc_iff.mp hexp) (R / 2) (half_pos hR) (half_lt_self hR)
  rw [PowerSeries.isRestricted_iff'] at hres
  have hmul : Tendsto (fun m : ℕ ↦ (d : ℕ) * m) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦
      hm.trans (by simpa using Nat.mul_le_mul_right m d.pos)⟩
  refine ⟨(R / 2) ^ (d : ℕ), pow_pos (half_pos hR) _, PowerSeries.IsRestricted.onOpenDisc ?_⟩
  rw [PowerSeries.isRestricted_iff']
  exact (hres.comp hmul).congr fun m ↦ by
    simp only [Function.comp_apply, PowerSeries.coeff_expand_mul, pow_mul]

private lemma powerSeries_shift_tm {h : PowerSeries ℂ} {R : ℝ} (hh : h.OnOpenDisc R)
    {N : ℕ} (hN : ∀ j < N, PowerSeries.coeff j h = 0) :
    ∃ s : PowerSeries ℂ, s.OnOpenDisc R ∧ PowerSeries.coeff 0 s = PowerSeries.coeff N h ∧
      h = PowerSeries.X ^ N * s := by
  let s : PowerSeries ℂ := PowerSeries.mk (fun j ↦ PowerSeries.coeff (j + N) h)
  refine ⟨s, ?_, by simp [s], ?_⟩
  · rw [PowerSeries.onOpenDisc_iff]; intro r hr hrR
    have hres := (PowerSeries.onOpenDisc_iff.mp hh) r hr hrR
    rw [PowerSeries.isRestricted_iff'] at hres ⊢
    have hsc := (hres.comp (Filter.tendsto_add_atTop_nat N)).mul_const (r ^ N)⁻¹
    rw [zero_mul] at hsc
    refine hsc.congr fun j ↦ ?_
    have hrN : r ^ N ≠ 0 := pow_ne_zero N hr.ne'
    simp only [s, PowerSeries.coeff_mk, Function.comp_apply, pow_add]; field_simp [hrN]
  · ext m; rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hm
    · simp [s, Nat.sub_add_cancel hm]
    · exact hN m (not_le.mp hm)

private lemma powerSeries_eq_zero_of_evalAt_seq_zero {h : PowerSeries ℂ} {R : ℝ}
    (hR : 0 < R) (hh : h.OnOpenDisc R) {t : ℕ → ℝ} (ht_pos : ∀ n, 0 < t n)
    (ht_lim : Tendsto t atTop (𝓝 0))
    (hzero : ∀ᶠ n in atTop, PowerSeries.evalAt (A := ℂ) h (t n : ℂ) = 0) : h = 0 := by
  suffices hall : ∀ n : ℕ, PowerSeries.coeff n h = 0 from
    PowerSeries.ext fun n ↦ by simpa using hall n
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨s, hs_disc, hs0, hfac⟩ := powerSeries_shift_tm hh ih
    have hs_cont : ContinuousAt (PowerSeries.evalAt (A := ℂ) s) 0 :=
      ((evalAt_analyticOnNhd hR hs_disc) 0 (Metric.mem_ball_self hR)).continuousAt
    have hlim : Tendsto (fun m ↦ PowerSeries.evalAt (A := ℂ) s (t m : ℂ)) atTop
        (𝓝 (PowerSeries.evalAt (A := ℂ) s 0)) :=
      hs_cont.tendsto.comp (Complex.continuous_ofReal.continuousAt.tendsto.comp ht_lim)
    have ht_small : ∀ᶠ m in atTop, ‖(t m : ℂ)‖ < R := by
      filter_upwards [(Metric.tendsto_nhds.mp ht_lim) R hR] with m hm
      simpa [Real.dist_eq, Complex.norm_real, Real.norm_eq_abs] using hm
    have hs_zero : ∀ᶠ m in atTop, PowerSeries.evalAt (A := ℂ) s (t m : ℂ) = 0 := by
      filter_upwards [hzero, ht_small] with m hm hlt
      rw [hfac, PowerSeries.OnOpenDisc.evalAt_mul (PowerSeries.onOpenDisc_X.pow n) hs_disc hlt,
        evalAt_pow_X_tm] at hm
      exact (mul_eq_zero.mp hm).resolve_left
        (pow_ne_zero n (Complex.ofReal_ne_zero.mpr (ht_pos m).ne'))
    have heq0 : PowerSeries.evalAt (A := ℂ) s 0 = 0 :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hs_zero.mono fun _ h ↦ h.symm))
    rw [PowerSeries.evalAt_at_zero, ← PowerSeries.coeff_zero_eq_constantCoeff] at heq0
    exact hs0.symm.trans heq0

private lemma invRoot_inv_pow_real_tm (N : ℕ+) {t : ℝ} (ht : 0 < t) :
    invRoot N (((t ^ (N : ℕ))⁻¹ : ℝ) : ℂ) = (t : ℂ) := by
  rw [invRoot_def, show ((((t ^ (N : ℕ))⁻¹ : ℝ) : ℂ))⁻¹ = (((t ^ (N : ℕ)) : ℝ) : ℂ) by
    rw [← Complex.ofReal_inv, inv_inv], ← Complex.ofReal_log (pow_pos ht _).le, Real.log_pow,
    show (((N : ℕ) * Real.log t : ℝ) : ℂ) / (N : ℂ) = (Real.log t : ℂ) by
      push_cast; exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr N.ne_zero),
    ← Complex.ofReal_exp, Real.exp_log ht]

private lemma nat_eq_rat_div_of_nonneg_le_one {q : ℚ} {N : ℕ+}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hd : q.den ∣ (N : ℕ)) :
    ∃ j : ℕ, j ≤ (N : ℕ) ∧ q = (j : ℚ) / (N : ℕ) := by
  let j : ℕ := q.num.toNat * ((N : ℕ) / q.den)
  have hj_eq : q = (j : ℚ) / (N : ℕ) := by
    have hq_num : (q.num : ℚ) = q * (q.den : ℚ) := by
      rw [eq_comm, ← eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz)]; exact (Rat.num_div_den q).symm
    have htoNat : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq0)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr N.ne_zero)]
    simp only [j, Nat.cast_mul, htoNat, hq_num]
    calc q * (N : ℕ) = q * (((q.den : ℕ) * ((N : ℕ) / q.den) : ℕ) : ℚ) := by
          rw [Nat.mul_div_cancel' hd]
      _ = q * (q.den : ℚ) * ((N : ℕ) / q.den : ℕ) := by rw [Nat.cast_mul]; ring
  exact ⟨j, by exact_mod_cast (by rwa [hj_eq, div_le_one (Nat.cast_pos.mpr N.pos)] at hq1 :
    (j : ℚ) ≤ (N : ℕ)), hj_eq⟩

private lemma evalAt_sub_onOpenDisc {f g : PowerSeries ℂ} {R : ℝ} (hf : f.OnOpenDisc R)
    (hg : g.OnOpenDisc R) {w : ℂ} (hw : ‖w‖ < R) :
    PowerSeries.evalAt (A := ℂ) (f - g) w =
      PowerSeries.evalAt (A := ℂ) f w - PowerSeries.evalAt (A := ℂ) g w := by
  rw [sub_eq_add_neg, PowerSeries.OnOpenDisc.evalAt_add hf hg.neg hw,
    show PowerSeries.evalAt (A := ℂ) (-g) w = -PowerSeries.evalAt (A := ℂ) g w by
      simpa only [neg_one_smul] using PowerSeries.OnOpenDisc.evalAt_smul hg (-1 : ℂ) hw,
    ← sub_eq_add_neg]

private noncomputable def truncPowerSeries (N : ℕ) (c : ℕ → ℂ) : PowerSeries ℂ :=
  ∑ j ∈ Finset.range (N + 1), PowerSeries.C (c j) * PowerSeries.X ^ j

private lemma coeff_truncPowerSeries (N : ℕ) (c : ℕ → ℂ) (d : ℕ) :
    PowerSeries.coeff d (truncPowerSeries N c) = if d ≤ N then c d else 0 := by
  rw [truncPowerSeries, map_sum]; simp only [PowerSeries.coeff_C_mul_X_pow]
  split_ifs with hd
  · rw [Finset.sum_eq_single d]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)) hnot
  · exact Finset.sum_eq_zero fun j hj ↦ by
      have hle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp [show d ≠ j by omega]

private lemma truncPowerSeries_onOpenDisc (N : ℕ) (c : ℕ → ℂ) (R : ℝ) :
    (truncPowerSeries N c).OnOpenDisc R :=
  PowerSeries.OnOpenDisc.sum fun j _ ↦
    (PowerSeries.onOpenDisc_C (c j)).mul (PowerSeries.onOpenDisc_X.pow j)

private lemma evalAt_truncPowerSeries (N : ℕ) (c : ℕ → ℂ) (w : ℂ) :
    PowerSeries.evalAt (A := ℂ) (truncPowerSeries N c) w =
      ∑ j ∈ Finset.range (N + 1), c j * w ^ j := by
  rw [truncPowerSeries, PowerSeries.OnOpenDisc.evalAt_sum (R₀ := ‖w‖ + 1) _ (fun j _ ↦
      (PowerSeries.onOpenDisc_C (c j)).mul (PowerSeries.onOpenDisc_X.pow j)) (lt_add_one ‖w‖)]
  refine Finset.sum_congr rfl fun j _ ↦ by
    rw [PowerSeries.OnOpenDisc.evalAt_mul (PowerSeries.onOpenDisc_C (c j))
        (PowerSeries.onOpenDisc_X.pow j) (lt_add_one ‖w‖),
      PowerSeries.evalAt_C, evalAt_pow_X_tm]; simp

/-! ### Section 1: Power-Series Lift Bridge -/

/-- **Power-series lift bridge**: given a valid `x₃`-projection `(fp, h₁, h₂)` of `V(I)` with
standard points at infinity, homogeneous lifts `H₁` (degree `d₂ + 1`) and `H₂` (degree `d₂`), a
plane infinity branch `Bp` of `V(fp)` along which `h₂` is eventually nonzero, and a level `k : ℕ+`
divisible by `ramificationIndex Bp.φ₂`, the plane branch lifts to a spatial branch `B` of `V(I)`
whose `x₃`-coordinate is represented at level `k` by the unique convergent quotient
`ψ = h1Series H₁ k a / h2Series H₂ k a`. -/
theorem triangular_lift_powerSeries
    {I : Ideal (MvPolynomial (Fin 3) ℂ)} {fp h₁ h₂ : MvPolynomial (Fin 2) ℂ}
    (hproj : IsValidX3Projection I fp h₁ h₂) (hstd : HasAllInfinityPointsStandard I)
    {H₁ H₂ : MvPolynomial (Fin 3) ℂ} {d₂ : ℕ}
    (hH₁ : H₁.IsHomogeneous (d₂ + 1)) (hH₂ : H₂.IsHomogeneous d₂)
    (hdeh₁ : TauCeti.dehomogenize 2 H₁ = h₁) (hdeh₂ : TauCeti.dehomogenize 2 H₂ = h₂)
    {Bp : PlaneInfinityBranch} (hBp : IsPlaneInfinityBranchOf fp Bp)
    (hden : ∀ᶠ z in cobounded ℂ, MvPolynomial.eval (planeBranchCoords Bp z) h₂ ≠ 0)
    {k : ℕ+} (hk : ramificationIndex Bp.φ₂ ∣ k) :
    let a : ℕ → ℂ := fun j ↦ puiseuxCoeff Bp.φ₂ ((j : ℚ) / (k : ℕ))
    Bp.φ₂ = TauCeti.puiseuxField.levelEmbedding ℂ k
        (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk a)) ∧
      0 < (PowerSeries.mk a).radius ∧ h2Series H₂ k a ≠ 0 ∧
      ∃ (j₀ : ℕ) (ψ : PowerSeries ℂ) (B : SpaceInfinityBranch),
        rhoLead H₂ k j₀ a ≠ 0 ∧
        (∀ s < j₀, PowerSeries.coeff s (h2Series H₂ k a) = 0) ∧
        (∀ s < j₀, PowerSeries.coeff s (h1Series H₁ k a) = 0) ∧
        ψ * h2Series H₂ k a = h1Series H₁ k a ∧ 0 < ψ.radius ∧ B.φ₂ = Bp.φ₂ ∧
        B.φ₃ = TauCeti.puiseuxField.levelEmbedding ℂ k (HahnSeries.ofPowerSeries ℤ ℂ ψ) ∧
        IsSpaceInfinityBranchOf I B := by
  classical
  intro a
  obtain ⟨g₂, R₂, hR₂, hg₂_disc, hg₂_eq⟩ := isConvergentAtZero_at_level Bp.hconv₂ hk
  have hg₂_mk : g₂ = PowerSeries.mk a := by
    ext j
    have hc := puiseuxCoeff_levelEmbedding_intCast_div k (HahnSeries.ofPowerSeries ℤ ℂ g₂) (j : ℤ)
    rw [hg₂_eq, Int.cast_natCast, HahnSeries.ofPowerSeries_apply_coeff] at hc
    simpa [PowerSeries.coeff_mk] using hc.symm
  subst hg₂_mk
  have ha_rad : 0 < (PowerSeries.mk a).radius := radius_pos_of_onOpenDisc hR₂ hg₂_disc
  have hS₂ := aeval_onOpenDisc_and_evalAt hg₂_disc (k : ℕ) H₂
  have hS₁ := aeval_onOpenDisc_and_evalAt hg₂_disc (k : ℕ) H₁
  have heval_homog : ∀ {d : ℕ} {H : MvPolynomial (Fin 3) ℂ} (hH : H.IsHomogeneous d)
      {z : ℂ}, z ≠ 0 → ‖invRoot k z‖ < R₂ →
      PowerSeries.evalAt (A := ℂ)
          (MvPolynomial.aeval ![1, PowerSeries.mk a, PowerSeries.X ^ (k : ℕ)] H) (invRoot k z) =
        (z⁻¹) ^ d * MvPolynomial.eval (planeBranchCoords Bp z) (TauCeti.dehomogenize 2 H) := by
    intro d H hH z hz hw
    rw [(aeval_onOpenDisc_and_evalAt hg₂_disc (k : ℕ) H).2 (invRoot k z) hw]
    let v : Fin 3 → ℂ := ![1, PowerSeries.evalAt (A := ℂ) (PowerSeries.mk a) (invRoot k z), z⁻¹]
    rw [show ![1, PowerSeries.evalAt (A := ℂ) (PowerSeries.mk a) (invRoot k z),
        invRoot k z ^ (k : ℕ)] = v by ext i; fin_cases i <;> simp [v, invRoot_pow k hz]]
    have hv_div : (fun j : Fin 2 ↦ v ((2 : Fin 3).succAbove j) / v 2) = planeBranchCoords Bp z := by
      ext j; fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, planeBranchCoords_zero]
        change v 0 / v 2 = z; simp [v]
      · simp only [Fin.mk_one, Fin.isValue, planeBranchCoords_one]
        change v 1 / v 2 = branchEval Bp.φ₂ z
        simp [v, branchEval_def, evalAtInv_eq_evalAt Bp.hconv₂ hg₂_eq z, div_inv_eq_mul, mul_comm]
    have hdeh := TauCeti.eval_dehomogenize_div (2 : Fin 3) hH v (inv_ne_zero hz)
    rw [hv_div] at hdeh
    rw [hdeh, show v 2 = z⁻¹ from rfl, inv_inv, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hz,
      one_pow, one_mul]
  obtain ⟨φ₃, h₃, hSpace, hrat⟩ := planeBranch_lift_to_space_with_eval hproj hstd hBp hden
  have hinv_small := eventually_norm_invRoot_lt_tm k hR₂
  have hh2_ne : h2Series H₂ k a ≠ 0 := by
    intro h0
    have hev : ∀ᶠ z : ℂ in cobounded ℂ, False := by
      filter_upwards [eventually_ne_zero_cobounded, hinv_small, hden] with z hz hw hne
      have hval := heval_homog hH₂ hz hw
      rw [hdeh₂, ← h2Series_def, h0, PowerSeries.evalAt_zero] at hval
      exact mul_ne_zero (pow_ne_zero d₂ (inv_ne_zero hz)) hne hval.symm
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℂ)) atTop (cobounded ℂ) :=
      tendsto_norm_atTop_iff_cobounded.mp (by simpa using tendsto_natCast_atTop_atTop)
    exact (hnat.eventually hev).exists.elim fun _ hf ↦ hf
  obtain ⟨M, g₃, R₃, hR₃, hg₃_disc, hg₃_eq⟩ := (isConvergentAtZero_iff_onOpenDisc φ₃).mp h₃
  let L : ℕ+ := k * M; let G₃ : PowerSeries ℂ := PowerSeries.expand (k : ℕ) k.ne_zero g₃
  let E₂ : PowerSeries ℂ := PowerSeries.expand (M : ℕ) M.ne_zero (h2Series H₂ k a)
  let E₁ : PowerSeries ℂ := PowerSeries.expand (M : ℕ) M.ne_zero (h1Series H₁ k a)
  let R₀ : ℝ := min (min R₂ 1) (min R₃ 1)
  have hR₀ : 0 < R₀ := lt_min (lt_min hR₂ one_pos) (lt_min hR₃ one_pos)
  have hG₃_disc : G₃.OnOpenDisc R₀ := (onOpenDisc_expand_tm hg₃_disc k).mono (min_le_right _ _)
  have hE₂_disc : E₂.OnOpenDisc R₀ :=
    (onOpenDisc_expand_tm (by simpa [h2Series_def] using hS₂.1) M).mono (min_le_left _ _)
  have hE₁_disc : E₁.OnOpenDisc R₀ :=
    (onOpenDisc_expand_tm (by simpa [h1Series_def] using hS₁.1) M).mono (min_le_left _ _)
  have hev_prod : ∀ᶠ z : ℂ in cobounded ℂ,
      evalAtInv φ₃ z * PowerSeries.evalAt (A := ℂ) (h2Series H₂ k a) (invRoot k z) =
        PowerSeries.evalAt (A := ℂ) (h1Series H₁ k a) (invRoot k z) := by
    filter_upwards [eventually_ne_zero_cobounded, hinv_small, hden, hrat] with z hz hw hne hr
    rw [h2Series_def, h1Series_def, heval_homog hH₂ hz hw, heval_homog hH₁ hz hw, hdeh₂, hdeh₁,
      show evalAtInv φ₃ z = z⁻¹ * (MvPolynomial.eval (planeBranchCoords Bp z) h₁ /
        MvPolynomial.eval (planeBranchCoords Bp z) h₂) by
        rw [← hr, branchEval_def, inv_mul_cancel_left₀ hz], pow_succ]
    field_simp [hne]
  let tseq : ℕ → ℝ := fun n ↦ (((n + 1 : ℕ) : ℝ))⁻¹
  have ht_pos : ∀ n, 0 < tseq n := fun _ ↦ inv_pos.mpr (by positivity)
  have ht_lim : Tendsto tseq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  let zseq : ℕ → ℂ := fun n ↦ (((tseq n ^ (L : ℕ))⁻¹ : ℝ) : ℂ)
  have hz_cob : Tendsto zseq atTop (cobounded ℂ) := by
    refine tendsto_norm_atTop_iff_cobounded.mp ?_
    rw [show (fun n ↦ ‖zseq n‖) = fun n ↦ (((n + 1 : ℕ) : ℝ) ^ (L : ℕ)) by
      ext n; simp only [zseq, tseq, inv_pow, inv_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (pow_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)) _)]]
    exact (tendsto_pow_atTop L.ne_zero).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hGE : G₃ * E₂ = E₁ := sub_eq_zero.mp <|
    powerSeries_eq_zero_of_evalAt_seq_zero hR₀ ((hG₃_disc.mul hE₂_disc).sub hE₁_disc)
      ht_pos ht_lim <| by
    have ht_small : ∀ᶠ n in atTop, ‖(tseq n : ℂ)‖ < R₀ := by
      filter_upwards [(Metric.tendsto_nhds.mp ht_lim) R₀ hR₀] with n hn
      simpa [Real.dist_eq, Complex.norm_real, Real.norm_eq_abs] using hn
    filter_upwards [hz_cob.eventually hev_prod, ht_small] with n hprod ht_norm
    have hinvL : invRoot (k * M) (zseq n) = (tseq n : ℂ) := invRoot_inv_pow_real_tm L (ht_pos n)
    rw [evalAt_sub_onOpenDisc (hG₃_disc.mul hE₂_disc) hE₁_disc ht_norm,
      PowerSeries.OnOpenDisc.evalAt_mul hG₃_disc hE₂_disc ht_norm,
      show PowerSeries.evalAt (A := ℂ) G₃ (tseq n : ℂ) = evalAtInv φ₃ (zseq n) by
        rw [evalAtInv_eq_evalAt h₃ hg₃_eq (zseq n), evalAt_expand_tm, ← hinvL, mul_comm k M,
          invRoot_mul_pow],
      show PowerSeries.evalAt (A := ℂ) E₂ (tseq n : ℂ) =
          PowerSeries.evalAt (A := ℂ) (h2Series H₂ k a) (invRoot k (zseq n)) by
        rw [evalAt_expand_tm, ← hinvL, invRoot_mul_pow],
      show PowerSeries.evalAt (A := ℂ) E₁ (tseq n : ℂ) =
          PowerSeries.evalAt (A := ℂ) (h1Series H₁ k a) (invRoot k (zseq n)) by
        rw [evalAt_expand_tm, ← hinvL, invRoot_mul_pow], hprod, sub_self]
  have hex : ∃ s : ℕ, PowerSeries.coeff s (h2Series H₂ k a) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hh2_ne (PowerSeries.ext fun s ↦ by simpa using hall s)
  let j₀ : ℕ := Nat.find hex
  have hlead : rhoLead H₂ k j₀ a ≠ 0 := by rw [rhoLead_def]; exact Nat.find_spec hex
  have hh2 : ∀ s < j₀, PowerSeries.coeff s (h2Series H₂ k a) = 0 := fun s hs ↦
    not_not.mp (Nat.find_min hex hs)
  have hh1 : ∀ s < j₀, PowerSeries.coeff s (h1Series H₁ k a) = 0 := fun s hs ↦ by
    have hce : PowerSeries.coeff ((M : ℕ) * s) E₁ = PowerSeries.coeff s (h1Series H₁ k a) := by
      dsimp only [E₁]; rw [PowerSeries.coeff_expand_mul]
    rw [← hce, ← hGE, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum : x.1 + x.2 = (M : ℕ) * s := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hx2_lt : x.2 < (M : ℕ) * j₀ :=
      lt_of_le_of_lt (by omega) (Nat.mul_lt_mul_of_pos_left hs M.pos)
    have hE2_x2 : PowerSeries.coeff x.2 E₂ = 0 := by
      by_cases hd : (M : ℕ) ∣ x.2
      · obtain ⟨q, hq⟩ := hd; rw [hq, PowerSeries.coeff_expand_mul]
        exact hh2 q (Nat.lt_of_mul_lt_mul_left (hq ▸ hx2_lt))
      · rw [PowerSeries.coeff_expand]; simp [hd]
    rw [hE2_x2, mul_zero]
  obtain ⟨ψ, hψ, -⟩ := existsUnique_powerSeries_quotient hlead hh2 hh1
  have hE2_ne : E₂ ≠ 0 := fun h0 ↦ hlead (by
    have h := congrArg (PowerSeries.coeff ((M : ℕ) * j₀)) h0
    rwa [PowerSeries.coeff_expand_mul, map_zero, ← rhoLead_def] at h)
  have hexp_ψ : PowerSeries.expand (M : ℕ) M.ne_zero ψ = G₃ :=
    mul_right_cancel₀ hE2_ne (by rw [← map_mul, hψ, hGE])
  obtain ⟨Rψ, hRψ, hψ_disc⟩ := exists_onOpenDisc_of_expand_tm hR₀ (hexp_ψ.symm ▸ hG₃_disc)
  have hφ₃_eq : φ₃ = TauCeti.puiseuxField.levelEmbedding ℂ k (HahnSeries.ofPowerSeries ℤ ℂ ψ) := by
    rw [← hg₃_eq, ← TauCeti.puiseuxField.levelEmbedding_expand M k, mul_comm M k,
      LaurentSeries.expand_coe, show PowerSeries.expand (k : ℕ) k.ne_zero g₃ = G₃ from rfl,
      ← hexp_ψ, ← LaurentSeries.expand_coe, TauCeti.puiseuxField.levelEmbedding_expand k M]
  exact ⟨hg₂_eq.symm, ha_rad, hh2_ne, j₀, ψ, ⟨Bp.φ₂, φ₃, Bp.hconv₂, h₃⟩,
    hlead, hh2, hh1, hψ, radius_pos_of_onOpenDisc hRψ hψ_disc, rfl, hφ₃_eq, hSpace⟩

/-! ### Section 2: Polynomial Truncation Helpers and Parametric Asymptote Convergence -/

/-- Homogenized polynomial truncation `∑_{j=0}^{k} c_j t^{k-j}` of a level-`k` branch. -/
@[nolint defsWithUnderscore]
noncomputable def truncBranchPoly (k : ℕ+) (c : ℕ → ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range ((k : ℕ) + 1), Polynomial.C (c j) * Polynomial.X ^ ((k : ℕ) - j)

theorem truncBranchPoly_def (k : ℕ+) (c : ℕ → ℂ) :
    truncBranchPoly k c =
      ∑ j ∈ Finset.range ((k : ℕ) + 1), Polynomial.C (c j) * Polynomial.X ^ ((k : ℕ) - j) := by
  rw [truncBranchPoly]

/-- Exact coefficient formula for `truncBranchPoly`. -/
theorem coeff_truncBranchPoly (k : ℕ+) (c : ℕ → ℂ) (d : ℕ) :
    (truncBranchPoly k c).coeff d = if d ≤ (k : ℕ) then c ((k : ℕ) - d) else 0 := by
  rw [truncBranchPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  split_ifs with hd
  · rw [Finset.sum_eq_single ((k : ℕ) - d)]
    · simp [Nat.sub_sub_self hd]
    · intro j hj hne; have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp [show d ≠ (k : ℕ) - j by omega]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · exact Finset.sum_eq_zero fun j hj ↦ by
      have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); simp [show d ≠ (k : ℕ) - j by omega]

/-- The degree of `truncBranchPoly k c` is at most `k`. -/
theorem natDegree_truncBranchPoly_le (k : ℕ+) (c : ℕ → ℂ) :
    (truncBranchPoly k c).natDegree ≤ (k : ℕ) :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hd ↦ by
    rw [coeff_truncBranchPoly, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hd)]

/-- Evaluation of `truncBranchPoly k c` at `t ≠ 0` factors out `t ^ k`. -/
theorem eval_truncBranchPoly_eq (k : ℕ+) (c : ℕ → ℂ) {t : ℂ} (ht : t ≠ 0) :
    (truncBranchPoly k c).eval t =
      t ^ (k : ℕ) * ∑ j ∈ Finset.range ((k : ℕ) + 1), c j * (t⁻¹) ^ j := by
  rw [truncBranchPoly_def]; change Polynomial.evalRingHom t _ = _
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ (k : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  change (Polynomial.C (c j) * Polynomial.X ^ ((k : ℕ) - j)).eval t = _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    show t ^ ((k : ℕ) - j) = t ^ (k : ℕ) * (t⁻¹) ^ j by
      calc t ^ ((k : ℕ) - j) = (t ^ ((k : ℕ) - j) * t ^ j) * (t ^ j)⁻¹ := by
            rw [mul_inv_cancel_right₀ (pow_ne_zero j ht)]
        _ = t ^ (k : ℕ) * (t⁻¹) ^ j := by rw [← pow_add, Nat.sub_add_cancel hle, inv_pow]]; ring

private lemma isConvergentAtZero_truncPowerSeries (k : ℕ+) (c : ℕ → ℂ) :
    IsConvergentAtZero (TauCeti.puiseuxField.levelEmbedding ℂ k
      (HahnSeries.ofPowerSeries ℤ ℂ (truncPowerSeries k c))) :=
  (isConvergentAtZero_iff_onOpenDisc _).mpr
    ⟨k, truncPowerSeries k c, 1, one_pos, truncPowerSeries_onOpenDisc k c 1, rfl⟩

/-- The truncated spatial infinity branch associated with `truncBranchPoly k a` and
`truncBranchPoly k b` at level `k`. -/
@[nolint defsWithUnderscore]
noncomputable def paramBranchOfTrunc (k : ℕ+) (a b : ℕ → ℂ) : SpaceInfinityBranch where
  φ₂ := TauCeti.puiseuxField.levelEmbedding ℂ k
    (HahnSeries.ofPowerSeries ℤ ℂ (truncPowerSeries k a))
  φ₃ := TauCeti.puiseuxField.levelEmbedding ℂ k
    (HahnSeries.ofPowerSeries ℤ ℂ (truncPowerSeries k b))
  hconv₂ := isConvergentAtZero_truncPowerSeries k a
  hconv₃ := isConvergentAtZero_truncPowerSeries k b

/-- `paramBranchOfTrunc k a b` is an infinity branch of
`V(paramCurveIdeal k (truncBranchPoly k a) (truncBranchPoly k b))`. -/
theorem isSpaceInfinityBranchOf_paramBranchOfTrunc (k : ℕ+) (a b : ℕ → ℂ) :
    IsSpaceInfinityBranchOf
      (paramCurveIdeal k (truncBranchPoly k a) (truncBranchPoly k b))
      (paramBranchOfTrunc k a b) := by
  rw [isSpaceInfinityBranchOf_iff]; refine ⟨1, one_pos, fun z hz ↦ ?_⟩
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hz)
  rw [spaceCurveLocus_paramCurveIdeal]
  let t : ℂ := (invRoot k z)⁻¹
  have ht_ne : t ≠ 0 := inv_ne_zero (invRoot_ne_zero k z)
  have ht_pow : t ^ (k : ℕ) = z := by simp only [t, inv_pow, invRoot_pow k hz_ne, inv_inv]
  refine ⟨t, funext fun i ↦ ?_⟩
  fin_cases i
  · simp [ht_pow]
  · simp only [Fin.mk_one, Fin.isValue, paramMap_one, spaceBranchCoords_one,
      eval_truncBranchPoly_eq k a ht_ne, ht_pow, branchEval_def,
      evalAtInv_eq_evalAt (paramBranchOfTrunc k a b).hconv₂ rfl z, evalAt_truncPowerSeries, t,
      inv_inv]
  · simp only [Fin.reduceFinMk, paramMap_two, spaceBranchCoords_two,
      eval_truncBranchPoly_eq k b ht_ne, ht_pow, branchEval_def,
      evalAtInv_eq_evalAt (paramBranchOfTrunc k a b).hconv₃ rfl z, evalAt_truncPowerSeries, t,
      inv_inv]

private lemma truncNonneg_eq_truncPowerSeries {φ : TauCeti.puiseuxField ℂ}
    (hφ : IsConvergentAtZero φ) {k : ℕ+} (hk : ramificationIndex (truncNonneg φ) ∣ k)
    {c : ℕ → ℂ} (hc : ∀ j ≤ (k : ℕ), c j = puiseuxCoeff φ ((j : ℚ) / (k : ℕ))) :
    truncNonneg (TauCeti.puiseuxField.levelEmbedding ℂ k
        (HahnSeries.ofPowerSeries ℤ ℂ (truncPowerSeries k c))) = truncNonneg φ := by
  apply puiseuxField_ext; intro q; rw [puiseuxCoeff_truncNonneg, puiseuxCoeff_truncNonneg]
  split_ifs with hq1
  · by_cases hq0 : q < 0
    · rw [puiseuxCoeff_eq_zero_of_lt_zero (isConvergentAtZero_truncPowerSeries k c) hq0,
        puiseuxCoeff_eq_zero_of_lt_zero hφ hq0]
    · by_cases hd : q.den ∣ (k : ℕ)
      · obtain ⟨j, hj_le, rfl⟩ := nat_eq_rat_div_of_nonneg_le_one (not_lt.mp hq0) hq1 hd
        have h1 := puiseuxCoeff_levelEmbedding_intCast_div k
          (HahnSeries.ofPowerSeries ℤ ℂ (truncPowerSeries k c)) (j : ℤ)
        rw [Int.cast_natCast, HahnSeries.ofPowerSeries_apply_coeff, coeff_truncPowerSeries,
          ite_eq_left_iff.mpr fun h ↦ absurd hj_le h] at h1
        rw [h1, hc j hj_le]
      · rw [puiseuxCoeff_levelEmbedding_of_not_dvd k _ hd]; by_contra hne
        exact hd ((den_dvd_ramificationIndex (by
          simpa [puiseuxCoeff_truncNonneg, hq1] using Ne.symm hne)).trans (PNat.dvd_iff.mp hk))
  · rfl

/-- If `a` and `b` match the level-`k` coefficients of `B` through degree `k`, then `B` and
`paramBranchOfTrunc k a b` converge. -/
theorem branchesConverge_paramBranchOfTrunc {B : SpaceInfinityBranch} {k : ℕ+}
    (h₂ : ramificationIndex (truncNonneg B.φ₂) ∣ k) (h₃ : ramificationIndex (truncNonneg B.φ₃) ∣ k)
    {a b : ℕ → ℂ} (ha : ∀ j ≤ (k : ℕ), a j = puiseuxCoeff B.φ₂ ((j : ℚ) / (k : ℕ)))
    (hb : ∀ j ≤ (k : ℕ), b j = puiseuxCoeff B.φ₃ ((j : ℚ) / (k : ℕ))) :
    BranchesConverge B (paramBranchOfTrunc k a b) :=
  (remark_R_distance0_iff _ _).mpr ⟨(truncNonneg_eq_truncPowerSeries B.hconv₂ h₂ ha).symm,
    (truncNonneg_eq_truncPowerSeries B.hconv₃ h₃ hb).symm⟩

/-- The parametric curve `V(paramCurveIdeal k (truncBranchPoly k a) (truncBranchPoly k b))`
approaches `B` whenever `a, b` match the first `k + 1` level-`k` coefficients of `B`. -/
theorem approachesAt_paramCurveIdeal_of_trunc {B : SpaceInfinityBranch} {k : ℕ+}
    (h₂ : ramificationIndex (truncNonneg B.φ₂) ∣ k) (h₃ : ramificationIndex (truncNonneg B.φ₃) ∣ k)
    {a b : ℕ → ℂ} (ha : ∀ j ≤ (k : ℕ), a j = puiseuxCoeff B.φ₂ ((j : ℚ) / (k : ℕ)))
    (hb : ∀ j ≤ (k : ℕ), b j = puiseuxCoeff B.φ₃ ((j : ℚ) / (k : ℕ))) :
    ApproachesAt (paramCurveIdeal k (truncBranchPoly k a) (truncBranchPoly k b)) B := by
  rw [approachesAt_iff]
  set J := paramCurveIdeal k (truncBranchPoly k a) (truncBranchPoly k b)
  set B' := paramBranchOfTrunc k a b
  obtain ⟨M, hM, hmem⟩ := (isSpaceInfinityBranchOf_iff J B').mp
    (isSpaceInfinityBranchOf_paramBranchOfTrunc k a b)
  refine ⟨⟨spaceBranchCoords B' ((M + 1 : ℝ) : ℂ), hmem _ (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith)⟩, ?_⟩
  have hbound : ∀ᶠ z : ℂ in cobounded ℂ,
      Metric.infDist (branchPoint B z) (spaceCurveEuclidean J) ≤
        dist (branchTail B z) (branchTail B' z) := by
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) (M + 1)] with z hz
    have hmem_euc : branchPoint B' z ∈ spaceCurveEuclidean J := by
      rw [mem_spaceCurveEuclidean, show (fun i ↦ branchPoint B' z i) = spaceBranchCoords B' z from
        funext fun i ↦ branchPoint_apply B' z i]
      exact hmem z (lt_of_lt_of_le (lt_add_one M) hz)
    have hdist_eq : dist (branchPoint B z) (branchPoint B' z) =
        dist (branchTail B z) (branchTail B' z) := by
      simp only [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two,
        PiLp.sub_apply, branchPoint_apply, spaceBranchCoords_zero, spaceBranchCoords_one,
        spaceBranchCoords_two, branchTail_zero, branchTail_one, sub_self, norm_zero, sq,
        mul_zero, zero_add]
    exact hdist_eq ▸ Metric.infDist_le_dist_of_mem hmem_euc
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) hbound
    ((branchesConverge_iff B B').mp (branchesConverge_paramBranchOfTrunc h₂ h₃ ha hb))

/-! ### Section 3: Proper Reparametrization at `branchDegree B` -/

private lemma truncBranchPoly_comp_pow_of_dvd {φ : TauCeti.puiseuxField ℂ}
    {nB d k : ℕ+} (hk : nB * d = k) (hdvd : ramificationIndex (truncNonneg φ) ∣ nB) {c : ℕ → ℂ}
    (hc : ∀ j ≤ (k : ℕ), c j = puiseuxCoeff φ ((j : ℚ) / (k : ℕ))) :
    (truncBranchPoly nB (fun i ↦ puiseuxCoeff φ ((i : ℚ) / (nB : ℕ)))).comp
        (Polynomial.X ^ (d : ℕ)) = truncBranchPoly k c := by
  have hk_nat : (nB : ℕ) * (d : ℕ) = (k : ℕ) := congrArg PNat.val hk
  rw [truncBranchPoly_def, truncBranchPoly_def, Polynomial.sum_comp]
  have hdi_bound : ∀ i ∈ Finset.range ((nB : ℕ) + 1), (d : ℕ) * i ≤ (k : ℕ) := fun i hi ↦ by
    rw [← hk_nat, mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hterm : ∀ i ∈ Finset.range ((nB : ℕ) + 1),
      (Polynomial.C (puiseuxCoeff φ ((i : ℚ) / (nB : ℕ))) *
          Polynomial.X ^ ((nB : ℕ) - i)).comp (Polynomial.X ^ (d : ℕ)) =
        Polynomial.C (c ((d : ℕ) * i)) * Polynomial.X ^ ((k : ℕ) - (d : ℕ) * i) := fun i hi ↦ by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul, hc ((d : ℕ) * i) (hdi_bound i hi),
      show (((d : ℕ) * i : ℕ) : ℚ) / ((k : ℕ) : ℚ) = (i : ℚ) / ((nB : ℕ) : ℚ) by
        rw [← hk_nat]; have hd_ne : ((d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.ne_zero
        push_cast; field_simp [hd_ne],
      show (d : ℕ) * ((nB : ℕ) - i) = (k : ℕ) - (d : ℕ) * i by
        rw [Nat.mul_sub_left_distrib, ← hk_nat, mul_comm (nB : ℕ) (d : ℕ)]]
  rw [Finset.sum_congr rfl hterm]
  have hfilter :
      ∑ j ∈ (Finset.range ((k : ℕ) + 1)).filter (fun j ↦ (d : ℕ) ∣ j),
          Polynomial.C (c j) * Polynomial.X ^ ((k : ℕ) - j) =
        ∑ j ∈ Finset.range ((k : ℕ) + 1), Polynomial.C (c j) * Polynomial.X ^ ((k : ℕ) - j) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
    have hj_le : j ≤ (k : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hndvd : ¬ (d : ℕ) ∣ j := fun hd ↦ hnot (Finset.mem_filter.mpr ⟨hj, hd⟩)
    have hcj : c j = 0 := by
      by_contra hne
      have hq1 : (j : ℚ) / (k : ℕ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr k.pos)]; exact_mod_cast hj_le
      have htr_ne : puiseuxCoeff (truncNonneg φ) ((j : ℚ) / (k : ℕ)) ≠ 0 := by
        rwa [puiseuxCoeff_truncNonneg, ite_eq_left_iff.mpr fun h ↦ absurd hq1 h, ← hc j hj_le]
      obtain ⟨i, -, hi⟩ := nat_eq_rat_div_of_nonneg_le_one (by positivity) hq1
        ((den_dvd_ramificationIndex htr_ne).trans (PNat.dvd_iff.mp hdvd))
      have hmul : (j : ℚ) * (nB : ℕ) = (i : ℚ) * ((nB : ℕ) * (d : ℕ)) := by
        rw [(div_eq_div_iff (Nat.cast_ne_zero.mpr k.ne_zero)
          (Nat.cast_ne_zero.mpr nB.ne_zero)).mp hi, ← hk_nat, Nat.cast_mul]
      have hmul_nat : j * (nB : ℕ) = ((d : ℕ) * i) * (nB : ℕ) := by
        have : j * (nB : ℕ) = i * ((nB : ℕ) * (d : ℕ)) := by exact_mod_cast hmul
        linarith
      exact hndvd ⟨i, Nat.eq_of_mul_eq_mul_right nB.pos hmul_nat⟩
    simp [hcj]
  rw [← hfilter]
  refine Finset.sum_bij (fun i _ ↦ (d : ℕ) * i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hdi_bound i hi)),
      dvd_mul_right (d : ℕ) i⟩)
    (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left d.pos h) ?_ (fun _ _ ↦ rfl)
  intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj; obtain ⟨i, rfl⟩ := hj.2
  have hdi : (d : ℕ) * i ≤ (d : ℕ) * (nB : ℕ) := by
    have h1 : (d : ℕ) * i ≤ (k : ℕ) := Nat.lt_succ_iff.mp hj.1
    rwa [← hk_nat, mul_comm (nB : ℕ) (d : ℕ)] at h1
  exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_left hdi d.pos)), rfl⟩

private lemma isProperParam_truncBranchPoly_branchDegree (B : SpaceInfinityBranch) :
    let nB := branchDegree B
    IsProperParam (paramMap nB
      (truncBranchPoly nB (fun i ↦ puiseuxCoeff B.φ₂ ((i : ℚ) / (nB : ℕ))))
      (truncBranchPoly nB (fun i ↦ puiseuxCoeff B.φ₃ ((i : ℚ) / (nB : ℕ))))) := by
  intro nB; apply isProperParam_paramMap_of_exponent_roots; intro ζ hζ ha_root hb_root
  set e : ℕ := orderOf ζ
  have he_pos : 0 < e := (isOfFinOrder_iff_pow_eq_one.mpr ⟨(nB : ℕ), nB.pos, hζ⟩).orderOf_pos
  have he_dvd : e ∣ (nB : ℕ) := orderOf_dvd_of_pow_eq_one hζ
  let N' : ℕ+ := ⟨(nB : ℕ) / e, Nat.div_pos (Nat.le_of_dvd nB.pos he_dvd) he_pos⟩
  have heN' : e * (N' : ℕ) = (nB : ℕ) := Nat.mul_div_cancel' he_dvd
  have hram_dvd : ∀ {φ : TauCeti.puiseuxField ℂ}, IsConvergentAtZero φ →
      ramificationIndex (truncNonneg φ) ∣ nB →
      (∀ m : ℕ, (truncBranchPoly nB (fun i ↦ puiseuxCoeff φ ((i : ℚ) / (nB : ℕ)))).coeff m ≠ 0 →
        ζ ^ m = 1) → ramificationIndex (truncNonneg φ) ∣ N' := by
    intro φ hφ hφ_dvd hroot
    rw [← mem_range_levelEmbedding_iff_ramificationIndex_dvd,
      TauCeti.puiseuxField.mem_range_levelEmbedding_iff,
      LaurentSeries.mem_range_ramifiedEmbedding_iff]
    intro q hq
    have hq' : puiseuxCoeff (truncNonneg φ) q ≠ 0 := by
      rwa [puiseuxCoeff_def, ← HahnSeries.mem_support]
    have hq1 : q ≤ 1 := by
      by_contra h
      rw [puiseuxCoeff_truncNonneg, ite_eq_right_iff.mpr fun h' ↦ absurd h' h] at hq'
      exact hq' rfl
    have hq_orig : puiseuxCoeff φ q ≠ 0 := by simpa [puiseuxCoeff_truncNonneg, hq1] using hq'
    have hq0 : 0 ≤ q := by
      by_contra h; exact hq_orig (puiseuxCoeff_eq_zero_of_lt_zero hφ (not_le.mp h))
    obtain ⟨i, hi_le, hqi⟩ := nat_eq_rat_div_of_nonneg_le_one hq0 hq1
      ((den_dvd_ramificationIndex hq').trans (PNat.dvd_iff.mp hφ_dvd))
    have hζ_sub : ζ ^ ((nB : ℕ) - i) = 1 := hroot ((nB : ℕ) - i) (by
      rw [coeff_truncBranchPoly, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.sub_le _ _) h,
        Nat.sub_sub_self hi_le, ← hqi]; exact hq_orig)
    have hζ_i : ζ ^ i = 1 := by
      have h1 : ζ ^ ((nB : ℕ) - i) * ζ ^ i = 1 := by rw [← pow_add, Nat.sub_add_cancel hi_le, hζ]
      simpa [hζ_sub] using h1
    obtain ⟨i', hi'⟩ := orderOf_dvd_of_pow_eq_one hζ_i
    have hq_red : q = (i' : ℚ) / (N' : ℕ) := by
      rw [hqi, show i = e * i' from hi', ← heN']
      have he_ne : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
      push_cast; field_simp [he_ne]
    have hmul : (q.num : ℚ) * (N' : ℕ) = (i' : ℚ) * (q.den : ℕ) := by
      have h1 : q * (N' : ℕ) * (q.den : ℕ) = (i' : ℚ) * (q.den : ℕ) := by
        rw [hq_red, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr N'.ne_zero)]
      have h2 : q * (q.den : ℚ) = (q.num : ℚ) := by
        rw [← eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz)]; exact (Rat.num_div_den q).symm
      linarith [show (q.num : ℚ) * (N' : ℕ) = q * (N' : ℕ) * (q.den : ℕ) by rw [← h2]; ring]
    have hdvdZ : (q.den : ℤ) ∣ q.num * (N' : ℤ) :=
      ⟨(i' : ℤ), by have : q.num * (N' : ℤ) = (i' : ℤ) * (q.den : ℤ) := by exact_mod_cast hmul
                    linarith⟩
    exact q.reduced.symm.dvd_of_dvd_mul_left (by
      simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvdZ)
  have h₂_dvd := hram_dvd B.hconv₂
    (PNat.dvd_iff.mpr (by rw [branchDegree_def]; exact Nat.dvd_lcm_left _ _)) ha_root
  have h₃_dvd := hram_dvd B.hconv₃
    (PNat.dvd_iff.mpr (by rw [branchDegree_def]; exact Nat.dvd_lcm_right _ _)) hb_root
  have hnB_le : (nB : ℕ) ≤ (N' : ℕ) := Nat.le_of_dvd N'.pos (by
    rw [branchDegree_def]; exact Nat.lcm_dvd (PNat.dvd_iff.mp h₂_dvd) (PNat.dvd_iff.mp h₃_dvd))
  exact orderOf_eq_one_iff.mp (show e = 1 by nlinarith [N'.pos])

/-! ### Section 4: Theorem 3, Remark 6, and Corollary 2 -/

private lemma coeff_eq_puiseuxCoeff_of_levelEmbedding {φ : TauCeti.puiseuxField ℂ} {k : ℕ+}
    {ψ : PowerSeries ℂ}
    (hφ : φ = TauCeti.puiseuxField.levelEmbedding ℂ k (HahnSeries.ofPowerSeries ℤ ℂ ψ)) (j : ℕ) :
    PowerSeries.coeff j ψ = puiseuxCoeff φ ((j : ℚ) / (k : ℕ)) := by
  have hc := puiseuxCoeff_levelEmbedding_intCast_div k (HahnSeries.ofPowerSeries ℤ ℂ ψ) (j : ℤ)
  rw [← hφ, Int.cast_natCast, HahnSeries.ofPowerSeries_apply_coeff] at hc; exact hc.symm

/-- **Theorem 3 (repaired)** together with **Remark 6** (items 1
and 3): under a valid `x₃`-projection `(fp, h₁, h₂)` with standard infinity points, homogeneous
lifts `H₁` (degree `d₂ + 1`) and `H₂` (degree `d₂`), a plane infinity branch `Bp` of `V(fp)` along
which `h₂` is eventually nonzero, and a level `k : ℕ+` divisible by `ramificationIndex Bp.φ₂`,
the triangular system `Λ_j = 0` (`j = 0, ..., k`) characterizes the non-negative-exponent
coefficients of `r₃(z)`, and any solution yields an approaching polynomial parametric curve of
degree `≤ k` with a proper reparametrization at `branchDegree B ∣ k`. -/
theorem theorem_T_final
    {I : Ideal (MvPolynomial (Fin 3) ℂ)} {fp h₁ h₂ : MvPolynomial (Fin 2) ℂ}
    (hproj : IsValidX3Projection I fp h₁ h₂) (hstd : HasAllInfinityPointsStandard I)
    {H₁ H₂ : MvPolynomial (Fin 3) ℂ} {d₂ : ℕ}
    (hH₁ : H₁.IsHomogeneous (d₂ + 1)) (hH₂ : H₂.IsHomogeneous d₂)
    (hdeh₁ : TauCeti.dehomogenize 2 H₁ = h₁) (hdeh₂ : TauCeti.dehomogenize 2 H₂ = h₂)
    {Bp : PlaneInfinityBranch} (hBp : IsPlaneInfinityBranchOf fp Bp)
    (hden : ∀ᶠ z in cobounded ℂ, MvPolynomial.eval (planeBranchCoords Bp z) h₂ ≠ 0)
    {k : ℕ+} (hk : ramificationIndex Bp.φ₂ ∣ k) :
    let a : ℕ → ℂ := fun j ↦ puiseuxCoeff Bp.φ₂ ((j : ℚ) / (k : ℕ))
    ∃ (j₀ : ℕ) (B : SpaceInfinityBranch),
      IsSpaceInfinityBranchOf I B ∧ B.toPlane = Bp ∧ rhoLead H₂ k j₀ a ≠ 0 ∧
      (∀ s < j₀, PowerSeries.coeff s (h2Series H₂ k a) = 0) ∧
      (∀ s < j₀, PowerSeries.coeff s (h1Series H₁ k a) = 0) ∧
      (∀ n ≥ j₀, ∀ b : ℕ → ℂ, ((∀ j ≤ (k : ℕ), lambdaCoeff H₁ H₂ d₂ k n 0 j₀ a b j = 0) ↔
        ∀ j ≤ (k : ℕ), b j = puiseuxCoeff B.φ₃ ((j : ℚ) / (k : ℕ)))) ∧
      (∀ n ≥ j₀, ∀ b : ℕ → ℂ, (∀ j ≤ (k : ℕ), lambdaCoeff H₁ H₂ d₂ k n 0 j₀ a b j = 0) →
        let q₂ := truncBranchPoly k a; let q₃ := truncBranchPoly k b; let nB := branchDegree B
        q₂.natDegree ≤ (k : ℕ) ∧ q₃.natDegree ≤ (k : ℕ) ∧
          ApproachesAt (paramCurveIdeal k q₂ q₃) B ∧
          curveDegree (spaceCurveLocus (paramCurveIdeal k q₂ q₃)) ≤ (k : ℕ∞) ∧ nB ∣ k ∧
          ∃ q₂_red q₃_red : Polynomial ℂ,
            q₂_red.natDegree ≤ (nB : ℕ) ∧ q₃_red.natDegree ≤ (nB : ℕ) ∧
            IsProperParam (paramMap nB q₂_red q₃_red) ∧
            (∀ t : ℂ, paramMap k q₂ q₃ t = paramMap nB q₂_red q₃_red (t ^ ((k : ℕ) / (nB : ℕ)))) ∧
            paramCurveIdeal k q₂ q₃ = paramCurveIdeal nB q₂_red q₃_red) := by
  intro a
  obtain ⟨-, -, -, j₀, ψ, B, hlead, hh2, hh1, hψ, -, hBφ₂, hBφ₃, hSpace⟩ :=
    triangular_lift_powerSeries hproj hstd hH₁ hH₂ hdeh₁ hdeh₂ hBp hden hk
  have hB_toPlane : B.toPlane = Bp := by ext : 1; rw [SpaceInfinityBranch.toPlane_φ₂]; exact hBφ₂
  have htr₂ : ramificationIndex (truncNonneg B.φ₂) ∣ k :=
    (ramificationIndex_truncNonneg_dvd B.φ₂).trans (hBφ₂ ▸ hk)
  have htr₃ : ramificationIndex (truncNonneg B.φ₃) ∣ k :=
    (ramificationIndex_truncNonneg_dvd B.φ₃).trans
      (mem_range_levelEmbedding_iff_ramificationIndex_dvd.mp
        ⟨HahnSeries.ofPowerSeries ℤ ℂ ψ, hBφ₃.symm⟩)
  have hiff : ∀ n ≥ j₀, ∀ b : ℕ → ℂ,
      (∀ j ≤ (k : ℕ), lambdaCoeff H₁ H₂ d₂ k n 0 j₀ a b j = 0) ↔
        ∀ j ≤ (k : ℕ), b j = puiseuxCoeff B.φ₃ ((j : ℚ) / (k : ℕ)) := fun n hn b ↦ by
    simpa only [Nat.add_zero, coeff_eq_puiseuxCoeff_of_levelEmbedding hBφ₃] using
      forall_lambdaCoeff_eq_zero_iff (m := 0) (k := (k : ℕ)) hH₁ hH₂ hlead hh2 hh1
        (by simpa using hn) hψ
  refine ⟨j₀, B, hSpace, hB_toPlane, hlead, hh2, hh1, hiff, fun n hn b hsol ↦ ?_⟩
  have hb_eq := (hiff n hn b).mp hsol
  have ha_eq : ∀ j ≤ (k : ℕ), a j = puiseuxCoeff B.φ₂ ((j : ℚ) / (k : ℕ)) := fun j _ ↦ by
    simp [a, hBφ₂]
  set q₂ := truncBranchPoly k a; set q₃ := truncBranchPoly k b; set nB := branchDegree B
  have hnB_dvd : nB ∣ k := by
    rw [PNat.dvd_iff, branchDegree_def]
    exact Nat.lcm_dvd (PNat.dvd_iff.mp htr₂) (PNat.dvd_iff.mp htr₃)
  let d : ℕ+ := ⟨(k : ℕ) / (nB : ℕ),
    Nat.div_pos (Nat.le_of_dvd k.pos (PNat.dvd_iff.mp hnB_dvd)) nB.pos⟩
  have hmul_k : nB * d = k := PNat.eq (Nat.mul_div_cancel' (PNat.dvd_iff.mp hnB_dvd))
  let q₂_red := truncBranchPoly nB (fun i ↦ puiseuxCoeff B.φ₂ ((i : ℚ) / (nB : ℕ)))
  let q₃_red := truncBranchPoly nB (fun i ↦ puiseuxCoeff B.φ₃ ((i : ℚ) / (nB : ℕ)))
  have hq₂_comp : q₂_red.comp (Polynomial.X ^ (d : ℕ)) = q₂ :=
    truncBranchPoly_comp_pow_of_dvd hmul_k
      (PNat.dvd_iff.mpr (by rw [branchDegree_def]; exact Nat.dvd_lcm_left _ _)) ha_eq
  have hq₃_comp : q₃_red.comp (Polynomial.X ^ (d : ℕ)) = q₃ :=
    truncBranchPoly_comp_pow_of_dvd hmul_k
      (PNat.dvd_iff.mpr (by rw [branchDegree_def]; exact Nat.dvd_lcm_right _ _)) hb_eq
  refine ⟨natDegree_truncBranchPoly_le k a, natDegree_truncBranchPoly_le k b,
    approachesAt_paramCurveIdeal_of_trunc htr₂ htr₃ ha_eq hb_eq,
    curveDegree_paramCurveIdeal_le (natDegree_truncBranchPoly_le k a)
      (natDegree_truncBranchPoly_le k b),
    hnB_dvd, q₂_red, q₃_red, natDegree_truncBranchPoly_le nB _, natDegree_truncBranchPoly_le nB _,
    isProperParam_truncBranchPoly_branchDegree B, fun t ↦ ?_, ?_⟩
  · rw [show (k : ℕ) / (nB : ℕ) = (d : ℕ) from rfl, ← hmul_k, ← hq₂_comp, ← hq₃_comp]
    exact paramMap_comp_pow nB d q₂_red q₃_red t
  · rw [← hmul_k, ← hq₂_comp, ← hq₃_comp]; exact paramCurveIdeal_comp_pow nB d q₂_red q₃_red

/-- Specialization of Theorem 3 to `k = planeBranchDegree Bp` whenever
`ramificationIndex Bp.φ₂ = planeBranchDegree Bp`. -/
theorem theorem_T_final_of_ramification_eq_degree
    {I : Ideal (MvPolynomial (Fin 3) ℂ)} {fp h₁ h₂ : MvPolynomial (Fin 2) ℂ}
    (hproj : IsValidX3Projection I fp h₁ h₂) (hstd : HasAllInfinityPointsStandard I)
    {H₁ H₂ : MvPolynomial (Fin 3) ℂ} {d₂ : ℕ}
    (hH₁ : H₁.IsHomogeneous (d₂ + 1)) (hH₂ : H₂.IsHomogeneous d₂)
    (hdeh₁ : TauCeti.dehomogenize 2 H₁ = h₁) (hdeh₂ : TauCeti.dehomogenize 2 H₂ = h₂)
    {Bp : PlaneInfinityBranch} (hBp : IsPlaneInfinityBranchOf fp Bp)
    (hden : ∀ᶠ z in cobounded ℂ, MvPolynomial.eval (planeBranchCoords Bp z) h₂ ≠ 0)
    (hram : ramificationIndex Bp.φ₂ = planeBranchDegree Bp) :
    let k := planeBranchDegree Bp; let a : ℕ → ℂ := fun j ↦ puiseuxCoeff Bp.φ₂ ((j : ℚ) / (k : ℕ))
    ∃ (j₀ : ℕ) (B : SpaceInfinityBranch),
      IsSpaceInfinityBranchOf I B ∧ B.toPlane = Bp ∧ rhoLead H₂ k j₀ a ≠ 0 ∧
      (∀ s < j₀, PowerSeries.coeff s (h2Series H₂ k a) = 0) ∧
      (∀ s < j₀, PowerSeries.coeff s (h1Series H₁ k a) = 0) ∧
      (∀ n ≥ j₀, ∀ b : ℕ → ℂ, ((∀ j ≤ (k : ℕ), lambdaCoeff H₁ H₂ d₂ k n 0 j₀ a b j = 0) ↔
        ∀ j ≤ (k : ℕ), b j = puiseuxCoeff B.φ₃ ((j : ℚ) / (k : ℕ)))) ∧
      (∀ n ≥ j₀, ∀ b : ℕ → ℂ, (∀ j ≤ (k : ℕ), lambdaCoeff H₁ H₂ d₂ k n 0 j₀ a b j = 0) →
        let q₂ := truncBranchPoly k a; let q₃ := truncBranchPoly k b; let nB := branchDegree B
        q₂.natDegree ≤ (k : ℕ) ∧ q₃.natDegree ≤ (k : ℕ) ∧
          ApproachesAt (paramCurveIdeal k q₂ q₃) B ∧
          curveDegree (spaceCurveLocus (paramCurveIdeal k q₂ q₃)) ≤ (k : ℕ∞) ∧ nB ∣ k ∧
          ∃ q₂_red q₃_red : Polynomial ℂ,
            q₂_red.natDegree ≤ (nB : ℕ) ∧ q₃_red.natDegree ≤ (nB : ℕ) ∧
            IsProperParam (paramMap nB q₂_red q₃_red) ∧
            (∀ t : ℂ, paramMap k q₂ q₃ t = paramMap nB q₂_red q₃_red (t ^ ((k : ℕ) / (nB : ℕ)))) ∧
            paramCurveIdeal k q₂ q₃ = paramCurveIdeal nB q₂_red q₃_red) :=
  theorem_T_final hproj hstd hH₁ hH₂ hdeh₁ hdeh₂ hBp hden (hram ▸ dvd_refl _)

/-- **Remark 6 (item 2)**: in the setting of Theorem 3, `b 0`
satisfies `Λ₀(b₀) = 0` if and only if `(1 : a₀ : b₀ : 0) ∈ ℙ³(ℂ)` equals the point at infinity
of the lifted spatial branch `B`. -/
theorem remark_R_infpoint3_infinityPoint
    {H₁ H₂ : MvPolynomial (Fin 3) ℂ} {d₂ : ℕ} {k : ℕ+} {n j₀ : ℕ}
    {a b : ℕ → ℂ} {B : SpaceInfinityBranch} {ψ : PowerSeries ℂ}
    (hH₁ : H₁.IsHomogeneous (d₂ + 1)) (hH₂ : H₂.IsHomogeneous d₂)
    (hlead : rhoLead H₂ k j₀ a ≠ 0)
    (hh2 : ∀ s < j₀, PowerSeries.coeff s (h2Series H₂ k a) = 0)
    (hh1 : ∀ s < j₀, PowerSeries.coeff s (h1Series H₁ k a) = 0)
    (hn : j₀ ≤ n) (hψ : ψ * h2Series H₂ k a = h1Series H₁ k a)
    (ha0 : a 0 = puiseuxCoeff B.φ₂ 0)
    (hφ₃ : B.φ₃ = TauCeti.puiseuxField.levelEmbedding ℂ k (HahnSeries.ofPowerSeries ℤ ℂ ψ)) :
    lambdaCoeff H₁ H₂ d₂ k n 0 j₀ a b 0 = 0 ↔
      spaceInfinityPoint B =
        Projectivization.mk ℂ ![1, a 0, b 0, 0]
          (by intro h; have := congrFun h 0; simp at this) := by
  have hb0 := remark_R_infpoint3_b0_iff (b := b) hH₁ hH₂ hlead hh2 hh1 hn hψ
  have hc0 : PowerSeries.coeff 0 ψ = puiseuxCoeff B.φ₃ 0 := by
    simpa using coeff_eq_puiseuxCoeff_of_levelEmbedding hφ₃ 0
  rw [hb0, hc0, spaceInfinityPoint_def, Projectivization.mk_eq_mk_iff]
  constructor
  · intro heq; exact ⟨1, by simp [ha0, heq]⟩
  · rintro ⟨c, hc⟩
    have hc1 : (c : ℂ) = 1 := by simpa [Units.smul_def, smul_eq_mul] using congrFun hc 0
    simpa [Units.smul_def, smul_eq_mul, hc1] using congrFun hc 2

/-- **Corollary 2**: under the hypotheses of Theorem 3, for every
`m : ℕ` and every `n ≥ j₀ + m`, the extended triangular system `Λ_j = 0` (`j = 0, ..., k + m`)
recovers `b₀, ..., b_{k+m}` of `r₃(z)`, and the truncated expansion has remainder `o(z^{-m/k})`. -/
theorem corollary_C_final
    {I : Ideal (MvPolynomial (Fin 3) ℂ)} {fp h₁ h₂ : MvPolynomial (Fin 2) ℂ}
    (hproj : IsValidX3Projection I fp h₁ h₂) (hstd : HasAllInfinityPointsStandard I)
    {H₁ H₂ : MvPolynomial (Fin 3) ℂ} {d₂ : ℕ}
    (hH₁ : H₁.IsHomogeneous (d₂ + 1)) (hH₂ : H₂.IsHomogeneous d₂)
    (hdeh₁ : TauCeti.dehomogenize 2 H₁ = h₁) (hdeh₂ : TauCeti.dehomogenize 2 H₂ = h₂)
    {Bp : PlaneInfinityBranch} (hBp : IsPlaneInfinityBranchOf fp Bp)
    (hden : ∀ᶠ z in cobounded ℂ, MvPolynomial.eval (planeBranchCoords Bp z) h₂ ≠ 0)
    {k : ℕ+} (hk : ramificationIndex Bp.φ₂ ∣ k) :
    let a : ℕ → ℂ := fun j ↦ puiseuxCoeff Bp.φ₂ ((j : ℚ) / (k : ℕ))
    ∃ (j₀ : ℕ) (B : SpaceInfinityBranch),
      IsSpaceInfinityBranchOf I B ∧ B.toPlane = Bp ∧ rhoLead H₂ k j₀ a ≠ 0 ∧
      (∀ (m n : ℕ), j₀ + m ≤ n → ∀ b : ℕ → ℂ,
        ((∀ j ≤ (k : ℕ) + m, lambdaCoeff H₁ H₂ d₂ k n m j₀ a b j = 0) ↔
          ∀ j ≤ (k : ℕ) + m, b j = puiseuxCoeff B.φ₃ ((j : ℚ) / (k : ℕ)))) ∧
      (∀ (m n : ℕ), j₀ + m ≤ n → ∀ b : ℕ → ℂ,
        (∀ j ≤ (k : ℕ) + m, lambdaCoeff H₁ H₂ d₂ k n m j₀ a b j = 0) →
        Tendsto (fun z : ℂ ↦ (invRoot k z) ^ (-(m : ℤ)) *
          (branchEval B.φ₃ z - z * ∑ j ∈ Finset.range ((k : ℕ) + m + 1), b j * (invRoot k z) ^ j))
          (cobounded ℂ) (𝓝 0)) := by
  intro a
  obtain ⟨-, -, -, j₀, ψ, B, hlead, hh2, hh1, hψ, hψ_rad, hBφ₂, hBφ₃, hSpace⟩ :=
    triangular_lift_powerSeries hproj hstd hH₁ hH₂ hdeh₁ hdeh₂ hBp hden hk
  have hB_toPlane : B.toPlane = Bp := by ext : 1; rw [SpaceInfinityBranch.toPlane_φ₂]; exact hBφ₂
  have hiff : ∀ (m n : ℕ), j₀ + m ≤ n → ∀ b : ℕ → ℂ,
      (∀ j ≤ (k : ℕ) + m, lambdaCoeff H₁ H₂ d₂ k n m j₀ a b j = 0) ↔
        ∀ j ≤ (k : ℕ) + m, b j = puiseuxCoeff B.φ₃ ((j : ℚ) / (k : ℕ)) := fun m n hn b ↦ by
    simpa only [coeff_eq_puiseuxCoeff_of_levelEmbedding hBφ₃] using
      forall_lambdaCoeff_eq_zero_iff (m := m) (k := (k : ℕ)) hH₁ hH₂ hlead hh2 hh1 hn hψ
  refine ⟨j₀, B, hSpace, hB_toPlane, hlead, hiff, fun m n hn b hsol ↦ ?_⟩
  have hb_eq : ∀ j ≤ (k : ℕ) + m, b j = PowerSeries.coeff j ψ := fun j hj ↦ by
    rw [(hiff m n hn b).mp hsol j hj, ← coeff_eq_puiseuxCoeff_of_levelEmbedding hBφ₃ j]
  obtain ⟨R, hR, hres⟩ := PowerSeries.radius_pos_iff.mp hψ_rad
  have hψ_disc : ψ.OnOpenDisc R := hres.onOpenDisc; let M₀ : ℕ := (k : ℕ) + m
  have hrem_zero : ∀ j < M₀ + 1, PowerSeries.coeff j (ψ - truncPowerSeries M₀ b) = 0 := by
    intro j hj; have hj_le : j ≤ M₀ := Nat.lt_succ_iff.mp hj
    rw [map_sub, coeff_truncPowerSeries, ite_eq_left_iff.mpr fun h ↦ absurd hj_le h,
      hb_eq j hj_le, sub_self]
  obtain ⟨s, hs_disc, -, hs_fac⟩ :=
    powerSeries_shift_tm (hψ_disc.sub (truncPowerSeries_onOpenDisc M₀ b R)) hrem_zero
  have hs_cont : ContinuousAt (PowerSeries.evalAt (A := ℂ) s) 0 :=
    ((evalAt_analyticOnNhd hR hs_disc) 0 (Metric.mem_ball_self hR)).continuousAt
  have hlim_prod : Tendsto (fun z : ℂ ↦ invRoot k z * PowerSeries.evalAt (A := ℂ) s (invRoot k z))
      (cobounded ℂ) (𝓝 0) := by
    simpa using
      (tendsto_invRoot_cobounded k).mul (hs_cont.tendsto.comp (tendsto_invRoot_cobounded k))
  refine hlim_prod.congr' ?_
  filter_upwards [eventually_ne_zero_cobounded, eventually_norm_invRoot_lt_tm k hR] with z hz hw
  let w : ℂ := invRoot k z; have hw_ne : w ≠ 0 := invRoot_ne_zero k z
  have hbr : branchEval B.φ₃ z - z * ∑ j ∈ Finset.range (M₀ + 1), b j * w ^ j =
      z * (w ^ (M₀ + 1) * PowerSeries.evalAt (A := ℂ) s w) := by
    rw [branchEval_def, evalAtInv_eq_evalAt B.hconv₃ hBφ₃.symm z, ← evalAt_truncPowerSeries M₀ b w,
      ← mul_sub, ← evalAt_sub_onOpenDisc hψ_disc (truncPowerSeries_onOpenDisc M₀ b R) hw, hs_fac,
      PowerSeries.OnOpenDisc.evalAt_mul (PowerSeries.onOpenDisc_X.pow (M₀ + 1)) hs_disc hw,
      evalAt_pow_X_tm]
  have hw_cancel : w ^ (-(m : ℤ)) * (z * w ^ (M₀ + 1)) = w := by
    rw [show w ^ (M₀ + 1) = w ^ (k : ℕ) * w ^ m * w by simp only [M₀, pow_add, pow_one],
      invRoot_pow k hz, zpow_neg, zpow_natCast]; field_simp [hz, hw_ne]
  change w * PowerSeries.evalAt (A := ℂ) s w =
    w ^ (-(m : ℤ)) * (branchEval B.φ₃ z - z * ∑ j ∈ Finset.range (M₀ + 1), b j * w ^ j)
  rw [hbr]; linear_combination -PowerSeries.evalAt (A := ℂ) s w * hw_cancel

/-! ### Section 5: Joint-Hypothesis Instantiation on Example 1 -/

/-- Homogeneous degree-2 lift `H₁(x₁, x₂, x₄) = x₁ x₂ - x₂²` of `ex1H1`. -/
@[nolint defsWithUnderscore]
noncomputable def ex1HomogH1 : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - (MvPolynomial.X 1) ^ 2

/-- Homogeneous degree-1 lift `H₂(x₁, x₂, x₄) = x₄` of `ex1H2 = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def ex1HomogH2 : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 2

theorem ex1HomogH1_isHomogeneous : ex1HomogH1.IsHomogeneous 2 :=
  ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).mul (MvPolynomial.isHomogeneous_X ℂ 1)).sub
    (by simpa using (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3)).pow 2)

theorem ex1HomogH2_isHomogeneous : ex1HomogH2.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℂ 2

theorem ex1HomogH1_dehomogenize : TauCeti.dehomogenize 2 ex1HomogH1 = ex1H1 := by
  simp only [ex1HomogH1, ex1H1_def, map_sub, map_mul, map_pow, TauCeti.dehomogenize_X]; rfl

theorem ex1HomogH2_dehomogenize : TauCeti.dehomogenize 2 ex1HomogH2 = ex1H2 := by
  simp only [ex1HomogH2, ex1H2_def, TauCeti.dehomogenize_X]; rfl

/-- Every point at infinity of the Example 1 curve `V(ex1F1, ex1F2)` is standard (`x₁ ≠ 0`). -/
theorem ex1_hasAllInfinityPointsStandard :
    HasAllInfinityPointsStandard (Ideal.span {ex1F1, ex1F2}) := by
  rw [hasAllInfinityPointsStandard_iff]; intro L hL v hv hv_ne hv3 hv0
  have hmem := mem_projectiveClosure_iff.mp hL
  have hC2 : (2 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 0 := by
    rw [← map_ofNat MvPolynomial.C 2]; exact MvPolynomial.isHomogeneous_C (Fin 4) 2
  let P₂ : MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.X 2 * MvPolynomial.X 3 - MvPolynomial.X 0 * MvPolynomial.X 1 +
      (MvPolynomial.X 1) ^ 2
  have hP₂_hom : P₂.IsHomogeneous 2 :=
    (((MvPolynomial.isHomogeneous_X ℂ (2 : Fin 4)).mul (MvPolynomial.isHomogeneous_X ℂ 3)).sub
      ((MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X ℂ 1))).add
      (by simpa using (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 4)).pow 2)
  have hP₂_deh : TauCeti.dehomogenize 3 P₂ ∈ Ideal.span {ex1F1, ex1F2} := by
    rw [show TauCeti.dehomogenize 3 P₂ = ex1F2 by
      simp only [P₂, ex1F2_def, map_add, map_sub, map_mul, map_pow, TauCeti.dehomogenize_X]
      change MvPolynomial.X 2 * 1 - MvPolynomial.X 0 * MvPolynomial.X 1 +
        (MvPolynomial.X 1) ^ 2 = _; rw [mul_one]]
    exact Ideal.subset_span (by simp)
  have hv1 : v 1 = 0 := by
    have h := hmem 2 P₂ hP₂_hom hP₂_deh v hv
    simp only [P₂, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_X, hv0, hv3, mul_zero,
      zero_mul, sub_zero, zero_add] at h
    exact sq_eq_zero_iff.mp h
  let P₁ : MvPolynomial (Fin 4) ℂ :=
    -(MvPolynomial.X 2) ^ 2 + 2 * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 3 +
      2 * (MvPolynomial.X 3) ^ 2
  have hP₁_hom : P₁.IsHomogeneous 2 := by
    have h22 : (-(MvPolynomial.X (2 : Fin 4) : MvPolynomial (Fin 4) ℂ) ^ 2).IsHomogeneous 2 := by
      simpa using ((MvPolynomial.isHomogeneous_X ℂ (2 : Fin 4)).pow 2).neg
    have h01 : (2 * MvPolynomial.X (0 : Fin 4) * MvPolynomial.X 1 : MvPolynomial (Fin 4) ℂ)
        |>.IsHomogeneous 2 := by
      rw [mul_assoc]
      simpa using hC2.mul
        ((MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X ℂ 1))
    exact (((h22.add h01).add ((MvPolynomial.isHomogeneous_X ℂ 0).mul
      (MvPolynomial.isHomogeneous_X ℂ 2))).sub ((MvPolynomial.isHomogeneous_X ℂ 1).mul
      (MvPolynomial.isHomogeneous_X ℂ 3))).add
      (by simpa using hC2.mul ((MvPolynomial.isHomogeneous_X ℂ (3 : Fin 4)).pow 2))
  have hP₁_deh : TauCeti.dehomogenize 3 P₁ ∈ Ideal.span {ex1F1, ex1F2} := by
    rw [show TauCeti.dehomogenize 3 P₁ = ex1F1 by
      simp only [P₁, ex1F1_def, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
        TauCeti.dehomogenize_X]
      change -(MvPolynomial.X 2) ^ 2 + 2 * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 * 1 + 2 * (1 : _) ^ 2 = _
      ring]
    exact Ideal.subset_span (by simp)
  have hv2 : v 2 = 0 := by
    have h := hmem 2 P₁ hP₁_hom hP₁_deh v hv
    simp only [P₁, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X,
      hv0, hv1, hv3] at h
    exact sq_eq_zero_iff.mp (by linear_combination -h : v 2 ^ 2 = 0)
  exact hv_ne (funext fun i ↦ by fin_cases i <;> assumption)

private lemma ex1Fp_totalDegree : ex1Fp.totalDegree = 4 := by
  refine le_antisymm ?_ (ex1Fp_degreeOf_one ▸ MvPolynomial.degreeOf_le_totalDegree ex1Fp 1)
  rw [ex1Fp_def]
  have hX0 := (MvPolynomial.totalDegree_X (R := ℂ) (0 : Fin 2)).le
  have hX1 := (MvPolynomial.totalDegree_X (R := ℂ) (1 : Fin 2)).le
  have h2 : (2 : MvPolynomial (Fin 2) ℂ).totalDegree = 0 := by
    rw [← map_ofNat MvPolynomial.C 2]; exact MvPolynomial.totalDegree_C 2
  have hp := MvPolynomial.totalDegree_pow (R := ℂ) (σ := Fin 2)
  have ha := MvPolynomial.totalDegree_add (R := ℂ) (σ := Fin 2)
  have hs := MvPolynomial.totalDegree_sub (R := ℂ) (σ := Fin 2)
  have hm := MvPolynomial.totalDegree_mul (R := ℂ) (σ := Fin 2)
  refine (ha _ _).trans (max_le ((hs _ _).trans (max_le ((ha _ _).trans (max_le
    ((hs _ _).trans (max_le ((ha _ _).trans (max_le ((hs _ _).trans (max_le
      ((ha _ _).trans (max_le ?_ ?_)) ?_)) ?_)) ?_)) ?_)) (by omega))) (by omega))
  · rw [neg_mul, MvPolynomial.totalDegree_neg]
    have := hm ((MvPolynomial.X 0) ^ 2) ((MvPolynomial.X 1) ^ 2)
    have := hp (MvPolynomial.X 0) 2; have := hp (MvPolynomial.X 1) 2; omega
  · have := hm (2 * MvPolynomial.X 0) ((MvPolynomial.X 1) ^ 3)
    have := hm 2 (MvPolynomial.X 0); have := hp (MvPolynomial.X 1) 3; omega
  · have := hp (MvPolynomial.X 1) 4; omega
  · have := hm ((MvPolynomial.X 0) ^ 2) (MvPolynomial.X 1); have := hp (MvPolynomial.X 0) 2; omega
  · have := hm (MvPolynomial.X 0) ((MvPolynomial.X 1) ^ 2); have := hp (MvPolynomial.X 1) 2; omega
  · have := hm (2 * MvPolynomial.X 0) (MvPolynomial.X 1); have := hm 2 (MvPolynomial.X 0); omega

private lemma ex1Fp_coeff_X1_four : ex1Fp.coeff (Finsupp.single (1 : Fin 2) 4) = -1 := by
  have hev : MvPolynomial.eval₂ Polynomial.C ![0, Polynomial.X] ex1Fp =
      -Polynomial.X ^ 4 - Polynomial.X + 2 := by
    rw [← MvPolynomial.coe_eval₂Hom]
    simp only [ex1Fp_def, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
      MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have h1 : (MvPolynomial.eval₂ Polynomial.C ![0, Polynomial.X] ex1Fp).coeff 4 = -1 := by
    rw [hev]; simp [Polynomial.coeff_X]
  rw [← h1, MvPolynomial.eval₂_eq', ← Polynomial.lcoeff_apply, map_sum,
    Finset.sum_eq_single (Finsupp.single (1 : Fin 2) 4)]
  · simp [Polynomial.lcoeff_apply, Fin.prod_univ_two]
  · intro m _ hm; rw [Polynomial.lcoeff_apply, Fin.prod_univ_two]
    by_cases h0 : m 0 = 0
    · simp [h0, Ne.symm (fun h1eq ↦ hm (by ext i; fin_cases i <;> simp [h0, h1eq]) : m 1 ≠ 4)]
    · simp [zero_pow h0]
  · intro hnot; simp [Polynomial.lcoeff_apply, MvPolynomial.notMem_support_iff.mp hnot]

private lemma ex1_quartic_deg_and_discr :
    let Q : Polynomial ℂ :=
      Polynomial.X ^ 4 + Polynomial.C 0 * Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X +
        Polynomial.C (-2)
    (Polynomial.C (-1) * Q).natDegree = 4 ∧ (Polynomial.C (-1) * Q).discr = -2075 := by
  intro Q
  have hQ_deg : Q.natDegree = 4 := by
    apply le_antisymm
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
            ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
          ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))) (by simp))
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
  have hQ_discr : Q.discr = -2075 := by
    dsimp only [Q]; rw [TauCeti.discr_depressedQuartic]; norm_num
  exact ⟨by rw [Polynomial.natDegree_C_mul (by norm_num : (-1 : ℂ) ≠ 0), hQ_deg],
    by rw [TauCeti.discr_C_mul (-1) (by norm_num), hQ_deg, hQ_discr]; norm_num⟩

private lemma ex1Fp_discr_ne_zero : (mvPolyToPolyX2 ex1Fp).discr ≠ 0 := by
  have hnoVert : ex1Fp.coeff (Finsupp.single (1 : Fin 2) ex1Fp.totalDegree) ≠ 0 := by
    rw [ex1Fp_totalDegree, ex1Fp_coeff_X1_four]; norm_num
  have hdegP : (mvPolyToPolyX2 ex1Fp).natDegree = 4 := by
    rw [natDegree_mvPolyToPolyX2 hnoVert, ex1Fp_totalDegree]
  let Q : Polynomial ℂ :=
    Polynomial.X ^ 4 + Polynomial.C 0 * Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X +
      Polynomial.C (-2)
  have ⟨hCQ_deg, hCQ_discr⟩ := ex1_quartic_deg_and_discr
  have hmap_eq : (mvPolyToPolyX2 ex1Fp).map (Polynomial.evalRingHom 0) = Polynomial.C (-1) * Q := by
    apply Polynomial.funext; intro y
    rw [eval_mvPolyToPolyX2 ex1Fp 0 y, ex1Fp_def]
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_neg,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat,
      map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hmap_discr := Polynomial.discr_map_of_natDegree_eq (f := mvPolyToPolyX2 ex1Fp)
    (Polynomial.evalRingHom 0) (by rw [hmap_eq, hCQ_deg, hdegP])
  rw [hmap_eq, hCQ_discr] at hmap_discr
  intro h0; rw [h0, map_zero] at hmap_discr; norm_num at hmap_discr

/-- Example 1 admits a genuine plane infinity branch of `V(ex1Fp)`. -/
theorem ex1_exists_planeInfinityBranch :
    ∃ Bp : PlaneInfinityBranch, IsPlaneInfinityBranchOf ex1Fp Bp := by
  have hd : 0 < ex1Fp.totalDegree := by rw [ex1Fp_totalDegree]; omega
  have hnoVert : ex1Fp.coeff (Finsupp.single (1 : Fin 2) ex1Fp.totalDegree) ≠ 0 := by
    rw [ex1Fp_totalDegree, ex1Fp_coeff_X1_four]; norm_num
  obtain ⟨-, Bs, -, hBs, -, -⟩ :=
    exists_puiseux_branches_plane_of_no_vertical_inf hd hnoVert ex1Fp_discr_ne_zero
  exact ⟨Bs ⟨0, hd⟩, hBs ⟨0, hd⟩⟩

/-- **Joint-hypothesis instantiation on Example 1**: witnesses that all hypotheses of
`theorem_T_final` hold jointly on the paper's flagship degree-4 space curve `V(ex1F1, ex1F2)`,
producing a lifted spatial infinity branch `B`, triangular-system solution `bStar`, and an
approaching polynomial parametric space curve of degree at most `k`. -/
theorem ex1_triangular_method_instantiation :
    ∃ (Bp : PlaneInfinityBranch) (k : ℕ+) (j₀ : ℕ) (B : SpaceInfinityBranch) (bStar : ℕ → ℂ),
      IsPlaneInfinityBranchOf ex1Fp Bp ∧ ramificationIndex Bp.φ₂ ∣ k ∧
      IsSpaceInfinityBranchOf (Ideal.span {ex1F1, ex1F2}) B ∧ B.toPlane = Bp ∧
      let a : ℕ → ℂ := fun j ↦ puiseuxCoeff Bp.φ₂ ((j : ℚ) / (k : ℕ))
      (∀ n ≥ j₀, ∀ j ≤ (k : ℕ), lambdaCoeff ex1HomogH1 ex1HomogH2 1 k n 0 j₀ a bStar j = 0) ∧
      ApproachesAt (paramCurveIdeal k (truncBranchPoly k a) (truncBranchPoly k bStar)) B ∧
      curveDegree (spaceCurveLocus
        (paramCurveIdeal k (truncBranchPoly k a) (truncBranchPoly k bStar))) ≤ (k : ℕ∞) := by
  obtain ⟨Bp, hBp⟩ := ex1_exists_planeInfinityBranch
  have hden : ∀ᶠ z in cobounded ℂ, MvPolynomial.eval (planeBranchCoords Bp z) ex1H2 ≠ 0 :=
    Eventually.of_forall fun _ ↦ by simp [ex1H2_def]
  let k : ℕ+ := ramificationIndex Bp.φ₂
  obtain ⟨j₀, B, hSpace, htoPlane, -, -, -, hiff, happ_all⟩ :=
    theorem_T_final ex1_isValidX3Projection ex1_hasAllInfinityPointsStandard
      ex1HomogH1_isHomogeneous ex1HomogH2_isHomogeneous
      ex1HomogH1_dehomogenize ex1HomogH2_dehomogenize hBp hden (k := k) (dvd_refl k)
  let bStar : ℕ → ℂ := fun j ↦ puiseuxCoeff B.φ₃ ((j : ℚ) / (k : ℕ))
  have hsol : ∀ n ≥ j₀, ∀ j ≤ (k : ℕ),
      lambdaCoeff ex1HomogH1 ex1HomogH2 1 k n 0 j₀
        (fun j ↦ puiseuxCoeff Bp.φ₂ ((j : ℚ) / (k : ℕ))) bStar j = 0 :=
    fun n hn ↦ (hiff n hn bStar).mpr fun _ _ ↦ rfl
  obtain ⟨-, -, happ, hdeg, -, -⟩ := happ_all j₀ le_rfl bStar (hsol j₀ le_rfl)
  exact ⟨Bp, k, j₀, B, bStar, hBp, dvd_refl k, hSpace, htoPlane, hsol, happ, hdeg⟩

end Papers.arxiv_2503_03390
