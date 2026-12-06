module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naokant Deo, Sandeep Kumar, "Durrmeyer type
   operators linked with Boas-Buck type polynomials", arXiv:2503.02243,
   https://arxiv.org/abs/2503.02243. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02243.MomentIdentities
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Bohman-Korovkin Uniform Convergence and Section 2 Errata

This module establishes uniform convergence on compact subsets $S \subseteq [0, \infty)$ for the
monomials $e_0(s) = 1$, $e_1(s) = s$, $e_2(s) = s^2$, the second central moment
$(s - x)^2$, and every continuous function $f \in C_\sigma[0, \infty)$ ($0 < \sigma \le 2$) under
the Boas-Buck-Durrmeyer operators $\tilde{\mathcal{B}}_n$ (Theorem 2.1 of `arXiv:2503.02243v1`),
verifies all hypotheses on the canonical exponential setup `canonicalBoasBuckSetup`, and provides
formal counterexamples on `canonicalBoasBuckSetup` for the three Section 2 errata. All results
are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_02243.tendstoUniformlyOn_boasBuckDurrmeyerOp_one`,
  `Papers.arxiv_2503_02243.tendstoUniformlyOn_boasBuckDurrmeyerOp_id`,
  `Papers.arxiv_2503_02243.tendstoUniformlyOn_boasBuckDurrmeyerOp_sq`,
  `Papers.arxiv_2503_02243.tendstoUniformlyOn_boasBuckDurrmeyerOp_central_two`: uniform
  convergence of the monomial moments and second central moment on compact subsets of
  $[0, \infty)$.
* `Papers.arxiv_2503_02243.tendstoUniformlyOn_boasBuckDurrmeyerOp`,
  `Papers.arxiv_2503_02243.tendstoUniformlyOn_boasBuckDurrmeyerOp_of_isConvergent`:
  Bohman-Korovkin uniform convergence on compact subsets of $[0, \infty)$ for
  $f \in C_\sigma[0, \infty)$ with $0 < \sigma \le 2$ (Theorem 2.1).
* `Papers.arxiv_2503_02243.canonicalBoasBuckSetup_isConvergent`,
  `Papers.arxiv_2503_02243.canonicalBoasBuckSetup_hasCentralMomentLimits`,
  `Papers.arxiv_2503_02243.canonicalBoasBuckSetup_korovkin_witness`: non-vacuity and
  asymptotic/Korovkin witness theorems for `canonicalBoasBuckSetup`.
* `Papers.arxiv_2503_02243.erratum_lemma2_2_V_deriv_sq`,
  `Papers.arxiv_2503_02243.erratum_sec2_l2_coeff`,
  `Papers.arxiv_2503_02243.erratum_lemma2_4_quad_bound`: formal disproofs of the three
  Section 2 slips in `arXiv:2503.02243v1`.

## Source correspondence

* Section 2, Theorem 2.1 (lines 166-172): `tendstoUniformlyOn_boasBuckDurrmeyerOp_one`,
  `tendstoUniformlyOn_boasBuckDurrmeyerOp_id`, `tendstoUniformlyOn_boasBuckDurrmeyerOp_sq`,
  `tendstoUniformlyOn_boasBuckDurrmeyerOp_central_two`,
  `tendstoUniformlyOn_boasBuckDurrmeyerOp`.

## Formalization Notes

* Section 2, Lemma 2.2, line 111 (`arXiv:2503.02243v1`): the $1 / (n(n-1))$ coefficient writes
  $(\mathcal{V}''(1))^2 \xi''(p(x)) / \xi(p(x))$ instead of
  $(\mathcal{V}'(1))^2 \xi''(p(x)) / \xi(p(x))$; disproved in `erratum_lemma2_2_V_deriv_sq`.
* Section 2, line 144 (`arXiv:2503.02243v1`): the printed $-n\,\xi'(p(x))/\xi(p(x))$ inside
  the limit for $\ell_2(x)$ replaces $-2$ and diverges to $-\infty$; disproved in
  `erratum_sec2_l2_coeff`.
* Section 2, Lemma 2.4, lines 158-163 (`arXiv:2503.02243v1`): the bound
  $\tilde{\mathcal{B}}_n((s-x)^2; x) \le \mathcal{M} x(x+1)/n$ fails at $x = 0$; disproved in
  `erratum_lemma2_4_quad_bound`.
-/

public section

namespace Papers.arxiv_2503_02243

open scoped Topology NNReal Nat
open Filter MeasureTheory Set

/-! ### Private Uniform-Convergence, Scale-Argument, and Canonical-Witness Helpers -/

private lemma tendstoUniformlyOn_real_iff {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {S : Set ℝ} :
    TendstoUniformlyOn F f atTop S ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, |F n x - f x| < ε := by
  rw [EMetric.tendstoUniformlyOn_iff]
  constructor
  · intro h ε hε
    filter_upwards [h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)] with n hn x hx
    have hlt := hn x hx
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε, Real.dist_eq, abs_sub_comm] at hlt
    exact hlt
  · intro h ε hε
    rcases eq_top_or_lt_top ε with rfl | htop
    · exact Filter.Eventually.of_forall fun _ _ _ ↦ edist_lt_top _ _
    · have hε0 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop.ne
      filter_upwards [h ε.toReal hε0] with n hn x hx
      have hlt := hn x hx
      rw [edist_dist, ← ENNReal.ofReal_toReal htop.ne, ENNReal.ofReal_lt_ofReal_iff hε0,
        Real.dist_eq, abs_sub_comm]
      exact hlt

private lemma exists_Icc_superset_of_isCompact_Ici {S : Set ℝ}
    (hS_comp : IsCompact S) (hS_sub : S ⊆ Ici 0) :
    ∃ R : ℝ, 1 ≤ R ∧ S ⊆ Icc 0 R := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, le_rfl, empty_subset _⟩
  · obtain ⟨R₀, hR₀⟩ := hS_comp.bddAbove
    refine ⟨max R₀ 1, le_max_right _ _, fun x hx ↦ ?_⟩
    exact ⟨hS_sub hx, (hR₀ hx).trans (le_max_left _ _)⟩

private lemma quadArg_ge_V_one (B : BoasBuckSetup) (n : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hT1 : 0 ≤ B.T 1) (hU1 : 0 < B.U 1) :
    B.V 1 ≤ B.quadArg n x := by
  rw [BoasBuckSetup.quadArg_def]
  have h1 : 0 ≤ (n : ℝ) ^ 2 * x ^ 2 * B.T 1 := by positivity
  have h2 : 0 ≤ (n : ℝ) * x * B.U 1 := by positivity
  linarith

private lemma quadArg_ge_linear (B : BoasBuckSetup) (n : ℕ) {δ x : ℝ}
    (hx : δ ≤ x) (hT1 : 0 ≤ B.T 1) (hU1 : 0 < B.U 1) :
    (n : ℝ) * δ * B.U 1 + B.V 1 ≤ B.quadArg n x := by
  rw [BoasBuckSetup.quadArg_def]
  have h1 : 0 ≤ (n : ℝ) ^ 2 * x ^ 2 * B.T 1 := by positivity
  have h2 : (n : ℝ) * δ * B.U 1 ≤ (n : ℝ) * x * B.U 1 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n)) hU1.le
  linarith

private lemma ξ_pos_on_Ici_V_one (B : BoasBuckSetup) (hT1 : 0 ≤ B.T 1) (hU1 : 0 < B.U 1)
    {t : ℝ} (ht : B.V 1 ≤ t) :
    0 < B.ξ t := by
  set b : ℝ := (t - B.V 1) / B.U 1
  have hb0 : 0 ≤ b := div_nonneg (sub_nonneg.mpr ht) hU1.le
  let q : ℝ → ℝ := fun x ↦ B.quadArg 1 x
  have hq_cont : Continuous q := by
    have hq_eq : q = fun x : ℝ ↦ x ^ 2 * B.T 1 + x * B.U 1 + B.V 1 := by
      ext x
      simp only [q, BoasBuckSetup.quadArg_def, Nat.cast_one, one_pow, one_mul]
    rw [hq_eq]
    fun_prop
  have hq0 : q 0 ≤ t := by
    simp only [q, BoasBuckSetup.quadArg_def, Nat.cast_one, one_pow, one_mul, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add]
    exact ht
  have hqb : t ≤ q b := by
    simp only [q, BoasBuckSetup.quadArg_def, Nat.cast_one, one_pow, one_mul]
    have hsq : 0 ≤ b ^ 2 * B.T 1 := by positivity
    have hlin : b * B.U 1 = t - B.V 1 := div_mul_cancel₀ _ hU1.ne'
    linarith
  obtain ⟨x, hx, hqx⟩ := intermediate_value_Icc hb0 hq_cont.continuousOn ⟨hq0, hqb⟩
  rw [← hqx]
  exact B.ξ_quadArg_pos 1 x le_rfl hx.1

private lemma exists_bound_on_Ici_of_tendsto {g : ℝ → ℝ} {a : ℝ}
    (hg_cont : ContinuousOn g (Ici a)) (hg_lim : Tendsto g atTop (𝓝 1)) :
    ∃ M > 0, ∀ t ∈ Ici a, |g t| ≤ M := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hg_lim.eventually (Metric.ball_mem_nhds 1 zero_lt_one))
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := max a T)).exists_bound_of_continuousOn
    (hg_cont.mono Icc_subset_Ici_self)
  refine ⟨max K 2, lt_of_lt_of_le zero_lt_two (le_max_right _ _), fun t ht ↦ ?_⟩
  rcases le_or_gt t (max a T) with hle | hgt
  · have hb := hK t ⟨ht, hle⟩
    rw [Real.norm_eq_abs] at hb
    exact hb.trans (le_max_left _ _)
  · have hb := hT t ((le_max_right _ _).trans hgt.le)
    rw [Real.dist_eq] at hb
    have htri : |g t| - |1| ≤ |g t - 1| := abs_sub_abs_le_abs_sub (g t) 1
    have h1 : |(1 : ℝ)| = 1 := abs_one
    have habs : |g t| ≤ 2 := by linarith
    exact habs.trans (le_max_right _ _)

private lemma exists_bound_deriv_div_ξ (B : BoasBuckSetup)
    (hξ1 : Tendsto (fun t : ℝ ↦ deriv B.ξ t / B.ξ t) atTop (𝓝 1))
    (hT1 : 0 ≤ B.T 1) (hU1 : 0 < B.U 1) :
    ∃ M₁ > 0, ∀ t ∈ Ici (B.V 1), |deriv B.ξ t / B.ξ t| ≤ M₁ := by
  have hξ_cont : Continuous B.ξ := B.contDiff_ξ.continuous
  have hd1_cont : Continuous (deriv B.ξ) := by
    rw [← iteratedDeriv_one]
    exact B.contDiff_ξ.continuous_iteratedDeriv (m := 1) (by norm_num)
  have hg1_cont : ContinuousOn (fun t : ℝ ↦ deriv B.ξ t / B.ξ t) (Ici (B.V 1)) :=
    hd1_cont.continuousOn.div hξ_cont.continuousOn fun t ht ↦ (ξ_pos_on_Ici_V_one B hT1 hU1 ht).ne'
  exact exists_bound_on_Ici_of_tendsto hg1_cont hξ1

private lemma exists_bound_iteratedDeriv_two_div_ξ (B : BoasBuckSetup)
    (hξ2 : Tendsto (fun t : ℝ ↦ iteratedDeriv 2 B.ξ t / B.ξ t) atTop (𝓝 1))
    (hT1 : 0 ≤ B.T 1) (hU1 : 0 < B.U 1) :
    ∃ M₂ > 0, ∀ t ∈ Ici (B.V 1), |iteratedDeriv 2 B.ξ t / B.ξ t| ≤ M₂ := by
  have hξ_cont : Continuous B.ξ := B.contDiff_ξ.continuous
  have hd2_cont : Continuous (iteratedDeriv 2 B.ξ) :=
    B.contDiff_ξ.continuous_iteratedDeriv (m := 2) le_rfl
  have hg2_cont : ContinuousOn (fun t : ℝ ↦ iteratedDeriv 2 B.ξ t / B.ξ t) (Ici (B.V 1)) :=
    hd2_cont.continuousOn.div hξ_cont.continuousOn fun t ht ↦ (ξ_pos_on_Ici_V_one B hT1 hU1 ht).ne'
  exact exists_bound_on_Ici_of_tendsto hg2_cont hξ2

private lemma eventually_abs_log_deriv_sub_one_lt (B : BoasBuckSetup) {g : ℝ → ℝ}
    (hg : Tendsto g atTop (𝓝 1)) (hT1 : 0 ≤ B.T 1) (hU1 : 0 < B.U 1)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, δ ≤ x → |g (B.quadArg n x) - 1| < η := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hg.eventually (Metric.ball_mem_nhds 1 hη))
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * δ * B.U 1 + B.V 1) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.atTop_mul_const hδ).atTop_mul_const hU1).atTop_add
      tendsto_const_nhds
  filter_upwards [hlim.eventually_ge_atTop T] with n hn x hx
  have hq : T ≤ B.quadArg n x := hn.trans (quadArg_ge_linear B n hx hT1 hU1)
  have hb := hT (B.quadArg n x) hq
  rwa [Real.dist_eq] at hb

private lemma tendsto_natCast_div_sub_one_korovkin :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) / ((n : ℝ) - 1) = (1 - 1 / (n : ℝ))⁻¹ := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      linarith
    field_simp [hn0, hn1]
  have hlim : Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ))⁻¹) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa using hinv.inv₀ (by norm_num)
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

private lemma tendsto_atTop_of_monotoneOn_quadArg (B : BoasBuckSetup) {g : ℝ → ℝ}
    (hg_mono : MonotoneOn g (Ici (B.V 1))) (hT1 : 0 ≤ B.T 1) (hU1 : 0 < B.U 1)
    (hg_seq : Tendsto (fun n : ℕ ↦ g (B.quadArg n 1)) atTop (𝓝 1)) :
    Tendsto g atTop (𝓝 1) := by
  have hq_lim : Tendsto (fun n : ℕ ↦ B.quadArg n 1) atTop atTop := by
    have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * 1 * B.U 1 + B.V 1) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.atTop_mul_const zero_lt_one).atTop_mul_const hU1).atTop_add
        tendsto_const_nhds
    exact tendsto_atTop_mono (fun n ↦ quadArg_ge_linear B n le_rfl hT1 hU1) hlin
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (hg_seq.eventually (lt_mem_nhds ha))
    refine eventually_atTop.mpr ⟨B.quadArg N 1, fun t ht ↦ ?_⟩
    have hN_mem : B.quadArg N 1 ∈ Ici (B.V 1) := quadArg_ge_V_one B N zero_le_one hT1 hU1
    exact lt_of_lt_of_le (hN N le_rfl) (hg_mono hN_mem (hN_mem.trans ht) ht)
  · refine eventually_atTop.mpr ⟨B.V 1, fun t ht ↦ ?_⟩
    obtain ⟨n, hnb, htn⟩ :=
      ((hg_seq.eventually (gt_mem_nhds hb)).and (hq_lim.eventually_ge_atTop t)).exists
    have hq_mem : B.quadArg n 1 ∈ Ici (B.V 1) := ht.trans htn
    exact lt_of_le_of_lt (hg_mono ht hq_mem htn) hnb

/-! ### Uniform Convergence of Monomials and Second Central Moment on Compact Sets -/

/-- Uniform convergence of `boasBuckDurrmeyerOp B n (fun _ ↦ 1)` to `1` on any subset
`S ⊆ [0, ∞)`. -/
theorem tendstoUniformlyOn_boasBuckDurrmeyerOp_one (B : BoasBuckSetup)
    {S : Set ℝ} (hS_sub : S ⊆ Ici 0) :
    TendstoUniformlyOn (fun n : ℕ ↦ boasBuckDurrmeyerOp B n (fun _ : ℝ ↦ 1))
      (fun _ : ℝ ↦ 1) atTop S := by
  refine tendstoUniformlyOn_real_iff.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_ge_atTop 1] with n hn x hx
  rw [boasBuckDurrmeyerOp_one B hn (hS_sub hx), sub_self, abs_zero]
  exact hε

/-- Uniform convergence of `boasBuckDurrmeyerOp B n (fun s ↦ s)` to `id` on any compact subset
`S ⊆ [0, ∞)` under `ξ'(t) / ξ(t) -> 1`, `0 ≤ T(1)`, and `0 < U(1)`. -/
theorem tendstoUniformlyOn_boasBuckDurrmeyerOp_id (B : BoasBuckSetup)
    (hξ1 : Tendsto (fun t : ℝ ↦ deriv B.ξ t / B.ξ t) atTop (𝓝 1))
    (hT1 : 0 ≤ B.T 1) (hU1 : 0 < B.U 1)
    {S : Set ℝ} (hS_comp : IsCompact S) (hS_sub : S ⊆ Ici 0) :
    TendstoUniformlyOn (fun n : ℕ ↦ boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s)) id atTop S := by
  obtain ⟨R, hR1, hSR⟩ := exists_Icc_superset_of_isCompact_Ici hS_comp hS_sub
  refine TendstoUniformlyOn.mono ?_ hSR
  obtain ⟨M₁, hM₁, hbound⟩ := exists_bound_deriv_div_ξ B hξ1 hT1 hU1
  refine tendstoUniformlyOn_real_iff.mpr fun ε hε ↦ ?_
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  set δ : ℝ := min R (ε / (2 * (M₁ + 1)))
  have hδ0 : 0 < δ := lt_min hR0 (by positivity)
  set C_tail : ℝ := |deriv B.S 1 / B.S 1| + |deriv B.V 1| * M₁ + 1
  have hC0 : 0 < C_tail := by positivity
  have htail_lim : Tendsto (fun n : ℕ ↦ C_tail / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hfar :=
    eventually_abs_log_deriv_sub_one_lt B hξ1 hT1 hU1 hδ0 (by positivity : 0 < ε / (2 * R))
  filter_upwards [eventually_ge_atTop 1, htail_lim.eventually (gt_mem_nhds (half_pos hε)),
    hfar] with n hn1 htail hfar_n x hx
  have hx0 : 0 ≤ x := hx.1
  have hxR : x ≤ R := hx.2
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hq_mem : B.quadArg n x ∈ Ici (B.V 1) := quadArg_ge_V_one B n hx0 hT1 hU1
  have hg1_le : |deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)| ≤ M₁ := hbound _ hq_mem
  rw [boasBuckDurrmeyerOp_id B hn1 hx0, id_eq]
  have hsplit :
      (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) * x +
        (1 / (n : ℝ)) *
          (deriv B.S 1 / B.S 1 +
            deriv B.V 1 * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) - x =
      (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x) - 1) * x +
        (1 / (n : ℝ)) *
          (deriv B.S 1 / B.S 1 +
            deriv B.V 1 * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) := by ring
  rw [hsplit]
  have hterm1 : |(deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x) - 1) * x| ≤ ε / 2 := by
    rw [abs_mul, abs_of_nonneg hx0]
    rcases le_or_gt x δ with hxδ | hxδ
    · have hd_le : |deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x) - 1| ≤ M₁ + 1 := by
        have h1 : |(-1 : ℝ)| = 1 := by norm_num
        calc |deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x) - 1|
            ≤ |deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)| + |(-1 : ℝ)| := abs_add_le _ _
          _ ≤ M₁ + 1 := by linarith
      calc |deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x) - 1| * x
          ≤ (M₁ + 1) * δ := mul_le_mul hd_le hxδ hx0 (by positivity)
        _ ≤ (M₁ + 1) * (ε / (2 * (M₁ + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ε / 2 := by field_simp [(by positivity : M₁ + 1 ≠ 0)]
    · have hf := hfar_n x hxδ.le
      calc |deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x) - 1| * x
          ≤ (ε / (2 * R)) * R := mul_le_mul hf.le hxR hx0 (by positivity)
        _ = ε / 2 := by field_simp [hR0.ne']
  have hterm2 :
      |(1 / (n : ℝ)) *
          (deriv B.S 1 / B.S 1 +
            deriv B.V 1 * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)))| < ε / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (n : ℝ))]
    have hnum :
        |deriv B.S 1 / B.S 1 +
            deriv B.V 1 * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))| < C_tail := by
      have hmul_le :
          |deriv B.V 1| * |deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)| ≤
            |deriv B.V 1| * M₁ :=
        mul_le_mul_of_nonneg_left hg1_le (abs_nonneg _)
      calc |deriv B.S 1 / B.S 1 +
              deriv B.V 1 * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))|
          ≤ |deriv B.S 1 / B.S 1| +
              |deriv B.V 1 * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))| := abs_add_le _ _
        _ = |deriv B.S 1 / B.S 1| +
              |deriv B.V 1| * |deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)| := by rw [abs_mul]
        _ < C_tail := by dsimp only [C_tail]; linarith
    calc (1 / (n : ℝ)) *
            |deriv B.S 1 / B.S 1 +
              deriv B.V 1 * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))|
        < (1 / (n : ℝ)) * C_tail := mul_lt_mul_of_pos_left hnum (by positivity)
      _ = C_tail / (n : ℝ) := by ring
      _ < ε / 2 := htail
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Uniform convergence of `boasBuckDurrmeyerOp B n (fun s ↦ s ^ 2)` to `fun x ↦ x ^ 2` on any
compact subset `S ⊆ [0, ∞)` under `ξ'(t) / ξ(t) -> 1`, `ξ''(t) / ξ(t) -> 1`, `0 ≤ T(1)`,
and `0 < U(1)`. -/
theorem tendstoUniformlyOn_boasBuckDurrmeyerOp_sq (B : BoasBuckSetup)
    (hξ1 : Tendsto (fun t : ℝ ↦ deriv B.ξ t / B.ξ t) atTop (𝓝 1))
    (hξ2 : Tendsto (fun t : ℝ ↦ iteratedDeriv 2 B.ξ t / B.ξ t) atTop (𝓝 1))
    (hT1 : 0 ≤ B.T 1) (hU1 : 0 < B.U 1)
    {S : Set ℝ} (hS_comp : IsCompact S) (hS_sub : S ⊆ Ici 0) :
    TendstoUniformlyOn (fun n : ℕ ↦ boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s ^ 2))
      (fun x : ℝ ↦ x ^ 2) atTop S := by
  obtain ⟨R, hR1, hSR⟩ := exists_Icc_superset_of_isCompact_Ici hS_comp hS_sub
  refine TendstoUniformlyOn.mono ?_ hSR
  obtain ⟨M₁, hM₁, hbound1⟩ := exists_bound_deriv_div_ξ B hξ1 hT1 hU1
  obtain ⟨M₂, hM₂, hbound2⟩ := exists_bound_iteratedDeriv_two_div_ξ B hξ2 hT1 hU1
  refine tendstoUniformlyOn_real_iff.mpr fun ε hε ↦ ?_
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  set δ : ℝ := min R (ε / (3 * R * (2 * M₂ + 1)))
  have hδ0 : 0 < δ := lt_min hR0 (by positivity)
  set C₁ : ℝ :=
    ((2 * |deriv B.S 1 / B.S 1| * M₁ + |2 + iteratedDeriv 2 B.U 1| * M₁ +
      2 * |deriv B.V 1| * M₂) * R) + 1
  set C₂ : ℝ :=
    (|(iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1| +
      |2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 + 2 * deriv B.V 1 + iteratedDeriv 2 B.V 1| * M₁ +
      (deriv B.V 1) ^ 2 * M₂) + 1
  have hC₁0 : 0 < C₁ := by positivity
  have hC₂0 : 0 < C₂ := by positivity
  have hlim1 : Tendsto (fun n : ℕ ↦ C₁ / ((n : ℝ) - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim2 : Tendsto (fun n : ℕ ↦ C₂ / ((n : ℝ) * ((n : ℝ) - 1))) atTop (𝓝 0) := by
    have hprod_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
      filter_upwards [eventually_ge_atTop 2] with n hn
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      nlinarith
    exact tendsto_const_nhds.div_atTop hprod_lim
  have hfar :=
    eventually_abs_log_deriv_sub_one_lt B hξ2 hT1 hU1 hδ0 (by positivity : 0 < ε / (6 * R ^ 2))
  have hratio_ev := tendsto_natCast_div_sub_one_korovkin.eventually
    (Metric.ball_mem_nhds 1 (by positivity : 0 < ε / (6 * R ^ 2 * M₂)))
  filter_upwards [eventually_ge_atTop 2, hlim1.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)),
    hlim2.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)),
    hratio_ev, hfar] with n hn2 ht1 ht2 hrat hfar_n x hx
  have hx0 : 0 ≤ x := hx.1
  have hxR : x ≤ R := hx.2
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_sub1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hq_mem : B.quadArg n x ∈ Ici (B.V 1) := quadArg_ge_V_one B n hx0 hT1 hU1
  have hg1_le : |deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)| ≤ M₁ := hbound1 _ hq_mem
  have hg2_le : |iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)| ≤ M₂ :=
    hbound2 _ hq_mem
  rw [boasBuckDurrmeyerOp_sq B hn2 hx0]
  have hsplit :
      ((n : ℝ) / ((n : ℝ) - 1)) *
          (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) * x ^ 2 +
        (1 / ((n : ℝ) - 1)) *
          ((2 * (deriv B.S 1 / B.S 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
            (2 + iteratedDeriv 2 B.U 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
            2 * deriv B.V 1 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) * x) +
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
          ((iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1 +
            (2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 +
              2 * deriv B.V 1 + iteratedDeriv 2 B.V 1) *
              (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
            (deriv B.V 1) ^ 2 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) -
        x ^ 2 =
      (((n : ℝ) / ((n : ℝ) - 1)) *
          (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) - 1) * x ^ 2 +
        (1 / ((n : ℝ) - 1)) *
          ((2 * (deriv B.S 1 / B.S 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
            (2 + iteratedDeriv 2 B.U 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
            2 * deriv B.V 1 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) * x) +
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
          ((iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1 +
            (2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 +
              2 * deriv B.V 1 + iteratedDeriv 2 B.V 1) *
              (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
            (deriv B.V 1) ^ 2 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) := by
    ring
  rw [hsplit]
  have hA :
      |(((n : ℝ) / ((n : ℝ) - 1)) *
          (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) - 1) * x ^ 2| ≤ ε / 3 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
    rcases le_or_gt x δ with hxδ | hxδ
    · have hrat_le : (n : ℝ) / ((n : ℝ) - 1) ≤ 2 := by
        rw [div_le_iff₀ hn_sub1]; linarith
      have hd_le :
          |((n : ℝ) / ((n : ℝ) - 1)) *
              (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) - 1| ≤
            2 * M₂ + 1 := by
        have h1 : |(-1 : ℝ)| = 1 := by norm_num
        calc |((n : ℝ) / ((n : ℝ) - 1)) *
                (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) - 1|
            ≤ |((n : ℝ) / ((n : ℝ) - 1)) *
                (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))| + |(-1 : ℝ)| :=
              abs_add_le _ _
          _ = ((n : ℝ) / ((n : ℝ) - 1)) *
                |iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)| + 1 := by
              rw [abs_mul, abs_of_pos (div_pos hn_pos hn_sub1), h1]
          _ ≤ 2 * M₂ + 1 := by
              have hmul_le := mul_le_mul hrat_le hg2_le (abs_nonneg _) zero_le_two
              linarith
      have hx2_le : x ^ 2 ≤ R * δ := by nlinarith
      calc |((n : ℝ) / ((n : ℝ) - 1)) *
              (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) - 1| * x ^ 2
          ≤ (2 * M₂ + 1) * (R * δ) :=
            mul_le_mul hd_le hx2_le (sq_nonneg x) (by positivity)
        _ ≤ (2 * M₂ + 1) * (R * (ε / (3 * R * (2 * M₂ + 1)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hR0.le) (by positivity)
        _ = ε / 3 := by
            have hden : 3 * R * (2 * M₂ + 1) ≠ 0 := by positivity
            field_simp [hden]
    · rw [Real.dist_eq] at hrat
      have hf := hfar_n x hxδ.le
      have hdecomp :
          ((n : ℝ) / ((n : ℝ) - 1)) *
              (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) - 1 =
            ((n : ℝ) / ((n : ℝ) - 1) - 1) *
              (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
            (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x) - 1) := by ring
      have hd_le :
          |((n : ℝ) / ((n : ℝ) - 1)) *
              (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) - 1| ≤
            ε / (3 * R ^ 2) := by
        rw [hdecomp]
        calc |((n : ℝ) / ((n : ℝ) - 1) - 1) *
                (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
              (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x) - 1)|
            ≤ |((n : ℝ) / ((n : ℝ) - 1) - 1)| *
                |iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)| +
              |iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x) - 1| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ (ε / (6 * R ^ 2 * M₂)) * M₂ + ε / (6 * R ^ 2) :=
              add_le_add (mul_le_mul hrat.le hg2_le (abs_nonneg _) (by positivity)) hf.le
          _ = ε / (3 * R ^ 2) := by field_simp [hR0.ne', hM₂.ne']; ring
      have hx2_le : x ^ 2 ≤ R ^ 2 := by nlinarith
      calc |((n : ℝ) / ((n : ℝ) - 1)) *
              (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) - 1| * x ^ 2
          ≤ (ε / (3 * R ^ 2)) * R ^ 2 := mul_le_mul hd_le hx2_le (sq_nonneg x) (by positivity)
        _ = ε / 3 := by field_simp [hR0.ne']
  have hB_term :
      |(1 / ((n : ℝ) - 1)) *
          ((2 * (deriv B.S 1 / B.S 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
            (2 + iteratedDeriv 2 B.U 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
            2 * deriv B.V 1 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) * x)| <
        ε / 3 := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hn_sub1), abs_mul, abs_of_nonneg hx0]
    have hbr :
        |2 * (deriv B.S 1 / B.S 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
          (2 + iteratedDeriv 2 B.U 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
          2 * deriv B.V 1 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))| ≤
        2 * |deriv B.S 1 / B.S 1| * M₁ + |2 + iteratedDeriv 2 B.U 1| * M₁ +
          2 * |deriv B.V 1| * M₂ := by
      have h1 :
          |2 * (deriv B.S 1 / B.S 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))| ≤
            2 * |deriv B.S 1 / B.S 1| * M₁ := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
        exact mul_le_mul_of_nonneg_left hg1_le (by positivity)
      have h2 :
          |(2 + iteratedDeriv 2 B.U 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))| ≤
            |2 + iteratedDeriv 2 B.U 1| * M₁ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hg1_le (abs_nonneg _)
      have h3 :
          |2 * deriv B.V 1 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))| ≤
            2 * |deriv B.V 1| * M₂ := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
        exact mul_le_mul_of_nonneg_left hg2_le (by positivity)
      have h12 := abs_add_le
        (2 * (deriv B.S 1 / B.S 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)))
        ((2 + iteratedDeriv 2 B.U 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)))
      have h123 := abs_add_le
        (2 * (deriv B.S 1 / B.S 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
          (2 + iteratedDeriv 2 B.U 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)))
        (2 * deriv B.V 1 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)))
      linarith
    have hnum :
        |2 * (deriv B.S 1 / B.S 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
          (2 + iteratedDeriv 2 B.U 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
          2 * deriv B.V 1 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))| * x <
        C₁ := by
      calc _ ≤ (2 * |deriv B.S 1 / B.S 1| * M₁ + |2 + iteratedDeriv 2 B.U 1| * M₁ +
              2 * |deriv B.V 1| * M₂) * R :=
            mul_le_mul hbr hxR hx0 (by positivity)
        _ < C₁ := by dsimp only [C₁]; linarith
    calc (1 / ((n : ℝ) - 1)) * _
        < (1 / ((n : ℝ) - 1)) * C₁ := mul_lt_mul_of_pos_left hnum (one_div_pos.mpr hn_sub1)
      _ = C₁ / ((n : ℝ) - 1) := by ring
      _ < ε / 3 := ht1
  have hC_term :
      |(1 / ((n : ℝ) * ((n : ℝ) - 1))) *
          ((iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1 +
            (2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 +
              2 * deriv B.V 1 + iteratedDeriv 2 B.V 1) *
              (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
            (deriv B.V 1) ^ 2 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)))| <
        ε / 3 := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr (mul_pos hn_pos hn_sub1))]
    have hnum :
        |(iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1 +
          (2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 +
            2 * deriv B.V 1 + iteratedDeriv 2 B.V 1) *
            (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
          (deriv B.V 1) ^ 2 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))| <
        C₂ := by
      have h2 :
          |(2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 +
              2 * deriv B.V 1 + iteratedDeriv 2 B.V 1) *
            (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))| ≤
          |2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 + 2 * deriv B.V 1 + iteratedDeriv 2 B.V 1| *
            M₁ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hg1_le (abs_nonneg _)
      have h3 :
          |(deriv B.V 1) ^ 2 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))| ≤
          (deriv B.V 1) ^ 2 * M₂ := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left hg2_le (sq_nonneg _)
      have h12 := abs_add_le
        ((iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1)
        ((2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 + 2 * deriv B.V 1 + iteratedDeriv 2 B.V 1) *
          (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)))
      have h123 := abs_add_le
        ((iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1 +
          (2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 + 2 * deriv B.V 1 + iteratedDeriv 2 B.V 1) *
            (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)))
        ((deriv B.V 1) ^ 2 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)))
      dsimp only [C₂]
      linarith
    calc (1 / ((n : ℝ) * ((n : ℝ) - 1))) * _
        < (1 / ((n : ℝ) * ((n : ℝ) - 1))) * C₂ :=
          mul_lt_mul_of_pos_left hnum (one_div_pos.mpr (mul_pos hn_pos hn_sub1))
      _ = C₂ / ((n : ℝ) * ((n : ℝ) - 1)) := by ring
      _ < ε / 3 := ht2
  have hAB := abs_add_le
    ((((n : ℝ) / ((n : ℝ) - 1)) *
        (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) - 1) * x ^ 2)
    ((1 / ((n : ℝ) - 1)) *
      ((2 * (deriv B.S 1 / B.S 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
        (2 + iteratedDeriv 2 B.U 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
        2 * deriv B.V 1 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) * x))
  have hABC := abs_add_le
    ((((n : ℝ) / ((n : ℝ) - 1)) *
        (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) - 1) * x ^ 2 +
      (1 / ((n : ℝ) - 1)) *
        ((2 * (deriv B.S 1 / B.S 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
          (2 + iteratedDeriv 2 B.U 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
          2 * deriv B.V 1 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) * x))
    ((1 / ((n : ℝ) * ((n : ℝ) - 1))) *
      ((iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1 +
        (2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 +
          2 * deriv B.V 1 + iteratedDeriv 2 B.V 1) *
          (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
        (deriv B.V 1) ^ 2 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))))
  linarith

/-- Uniform convergence of the second central moment `x ↦ tilde{B}_n((s - x)^2; x)` to `0` on
any compact subset `S ⊆ [0, ∞)` under `ξ'(t) / ξ(t) -> 1`, `ξ''(t) / ξ(t) -> 1`, `0 ≤ T(1)`,
and `0 < U(1)`. -/
theorem tendstoUniformlyOn_boasBuckDurrmeyerOp_central_two (B : BoasBuckSetup)
    (hξ1 : Tendsto (fun t : ℝ ↦ deriv B.ξ t / B.ξ t) atTop (𝓝 1))
    (hξ2 : Tendsto (fun t : ℝ ↦ iteratedDeriv 2 B.ξ t / B.ξ t) atTop (𝓝 1))
    (hT1 : 0 ≤ B.T 1) (hU1 : 0 < B.U 1)
    {S : Set ℝ} (hS_comp : IsCompact S) (hS_sub : S ⊆ Ici 0) :
    TendstoUniformlyOn
      (fun n : ℕ ↦ fun x : ℝ ↦ boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x)
      (fun _ : ℝ ↦ 0) atTop S := by
  obtain ⟨R, hR1, hSR⟩ := exists_Icc_superset_of_isCompact_Ici hS_comp hS_sub
  refine TendstoUniformlyOn.mono ?_ hSR
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have h_id := tendstoUniformlyOn_real_iff.mp
    (tendstoUniformlyOn_boasBuckDurrmeyerOp_id B hξ1 hT1 hU1
      (S := Icc 0 R) isCompact_Icc Icc_subset_Ici_self)
  have h_sq := tendstoUniformlyOn_real_iff.mp
    (tendstoUniformlyOn_boasBuckDurrmeyerOp_sq B hξ1 hξ2 hT1 hU1
      (S := Icc 0 R) isCompact_Icc Icc_subset_Ici_self)
  refine tendstoUniformlyOn_real_iff.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_ge_atTop 2, h_sq (ε / 2) (half_pos hε),
    h_id (ε / (4 * R)) (by positivity)] with n hn2 hsq_n hid_n x hx
  have hx0 : 0 ≤ x := hx.1
  have hxR : x ≤ R := hx.2
  rw [sub_zero, boasBuckDurrmeyerOp_central_two_eq_vermaSucuOp_add B hn2 hx0]
  have hdecomp :
      boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s ^ 2) x -
        2 * x * boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s) x + x ^ 2 =
      (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s ^ 2) x - x ^ 2) -
        2 * x * (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s) x - id x) := by
    simp only [id_eq]; ring
  rw [hdecomp]
  have h1 := hsq_n x hx
  have h2 := hid_n x hx
  have hmul : |2 * x * (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s) x - id x)| ≤ ε / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg hx0]
    calc 2 * x * |boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s) x - id x|
        ≤ 2 * R * (ε / (4 * R)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hxR zero_le_two) h2.le
            (abs_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [hR0.ne']; norm_num
  calc |(boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s ^ 2) x - x ^ 2) -
          2 * x * (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s) x - id x)|
      ≤ |boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s ^ 2) x - x ^ 2| +
          |2 * x * (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s) x - id x)| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le h1 hmul
    _ = ε := add_halves ε

/-! ### Bohman-Korovkin Uniform Convergence (Theorem 2.1) -/

private lemma exists_quad_majorant_on_Icc {f : ℝ → ℝ} (hf2 : MemPolyGrowth 2 f)
    {R : ℝ} (hR1 : 1 ≤ R) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ C > 0, ∀ x ∈ Icc (0 : ℝ) R, ∀ s : ℝ, 0 ≤ s →
      |f s - f x| ≤ ε₀ + C * (s - x) ^ 2 := by
  obtain ⟨hcont, M, hM, hgrowth⟩ := hf2
  have hcont_Icc : ContinuousOn f (Icc 0 (R + 1)) := hcont.mono Icc_subset_Ici_self
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R + 1)).exists_bound_of_continuousOn
    hcont_Icc
  set K : ℝ := max K₀ 1
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_bound : ∀ y ∈ Icc (0 : ℝ) (R + 1), |f y| ≤ K := fun y hy ↦ by
    have hb := (hK₀ y hy).trans (le_max_left K₀ 1)
    rwa [Real.norm_eq_abs] at hb
  have huc := EMetric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := R + 1)).uniformContinuousOn_of_continuous hcont_Icc)
  obtain ⟨δ_e, hδ_e, hδ_uc⟩ := huc (ENNReal.ofReal ε₀) (ENNReal.ofReal_pos.mpr hε₀)
  obtain ⟨δ, hδ0, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ δ_e := by
    rcases eq_top_or_lt_top δ_e with rfl | hδ_top
    · exact ⟨1, zero_lt_one, le_top⟩
    · exact ⟨δ_e.toReal, ENNReal.toReal_pos hδ_e.ne' hδ_top.ne,
        (ENNReal.ofReal_toReal hδ_top.ne).le⟩
  set C : ℝ := max (2 * K / δ ^ 2) (M * (1 + (R + 1) ^ 2) + K)
  refine ⟨C, by positivity, fun x hx s hs0 ↦ ?_⟩
  have hx0 : 0 ≤ x := hx.1
  have hxR : x ≤ R := hx.2
  have hx_mem : x ∈ Icc (0 : ℝ) (R + 1) := ⟨hx0, by linarith⟩
  rcases le_or_gt s (R + 1) with hsR1 | hsR1
  · have hs_mem : s ∈ Icc (0 : ℝ) (R + 1) := ⟨hs0, hsR1⟩
    rcases lt_or_ge |s - x| δ with hlt_sx | hge_sx
    · have hed : edist s x < δ_e := by
        have h1 : edist s x < ENNReal.ofReal δ := by
          rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ0, Real.dist_eq]
          exact hlt_sx
        exact lt_of_lt_of_le h1 hδ_le
      have hlt := hδ_uc hs_mem hx_mem hed
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε₀, Real.dist_eq] at hlt
      have hnonneg : 0 ≤ C * (s - x) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      linarith
    · have hsq_ge : δ ^ 2 ≤ (s - x) ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_pos hδ0])
      have h1_le : 1 ≤ (s - x) ^ 2 / δ ^ 2 := (one_le_div (sq_pos_of_pos hδ0)).mpr hsq_ge
      calc |f s - f x| ≤ |f s| + |f x| := abs_sub _ _
        _ ≤ K + K := add_le_add (hK_bound s hs_mem) (hK_bound x hx_mem)
        _ = (2 * K) * 1 := by ring
        _ ≤ (2 * K) * ((s - x) ^ 2 / δ ^ 2) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = (2 * K / δ ^ 2) * (s - x) ^ 2 := by ring
        _ ≤ C * (s - x) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        _ ≤ ε₀ + C * (s - x) ^ 2 := by linarith
  · have hsx1 : 1 ≤ s - x := by linarith
    have hsx2 : 1 ≤ (s - x) ^ 2 := one_le_pow₀ hsx1
    have hs_le : s ≤ (R + 1) * (s - x) := by nlinarith
    have hs_sq : s ^ 2 ≤ (R + 1) ^ 2 * (s - x) ^ 2 := by nlinarith
    have hfg : |f s| ≤ M * (1 + s ^ 2) := by simpa [Real.rpow_two] using hgrowth s hs0
    calc |f s - f x| ≤ |f s| + |f x| := abs_sub _ _
      _ ≤ M * (1 + s ^ 2) + K := add_le_add hfg (hK_bound x hx_mem)
      _ ≤ M * (1 + (R + 1) ^ 2 * (s - x) ^ 2) + K * (s - x) ^ 2 := by nlinarith
      _ ≤ (M * (1 + (R + 1) ^ 2) + K) * (s - x) ^ 2 := by nlinarith
      _ ≤ C * (s - x) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      _ ≤ ε₀ + C * (s - x) ^ 2 := by linarith

/-- Bohman-Korovkin uniform convergence theorem (Theorem 2.1 of `arXiv:2503.02243v1`): for any
compact subset `S ⊆ [0, ∞)` and any continuous function `f ∈ C_σ[0, ∞)` with `0 < σ ≤ 2`,
`tilde{B}_n(f; x)` converges uniformly to `f(x)` on `S` as `n -> ∞`. -/
theorem tendstoUniformlyOn_boasBuckDurrmeyerOp (B : BoasBuckSetup)
    (hξ1 : Tendsto (fun t : ℝ ↦ deriv B.ξ t / B.ξ t) atTop (𝓝 1))
    (hξ2 : Tendsto (fun t : ℝ ↦ iteratedDeriv 2 B.ξ t / B.ξ t) atTop (𝓝 1))
    (hT1 : 0 ≤ B.T 1) (hU1 : 0 < B.U 1)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ ≤ 2) {f : ℝ → ℝ} (hf : MemPolyGrowth σ f)
    {S : Set ℝ} (hS_comp : IsCompact S) (hS_sub : S ⊆ Ici 0) :
    TendstoUniformlyOn (fun n : ℕ ↦ boasBuckDurrmeyerOp B n f) f atTop S := by
  obtain ⟨R, hR1, hSR⟩ := exists_Icc_superset_of_isCompact_Ici hS_comp hS_sub
  refine TendstoUniformlyOn.mono ?_ hSR
  have hf2 : MemPolyGrowth 2 f := hf.mono hσ0 hσ2
  have hc2 := tendstoUniformlyOn_real_iff.mp
    (tendstoUniformlyOn_boasBuckDurrmeyerOp_central_two B hξ1 hξ2 hT1 hU1
      (S := Icc 0 R) isCompact_Icc Icc_subset_Ici_self)
  refine tendstoUniformlyOn_real_iff.mpr fun ε hε ↦ ?_
  set ε₀ : ℝ := ε / 2
  have hε₀ : 0 < ε₀ := half_pos hε
  obtain ⟨C, hC0, hpt⟩ := exists_quad_majorant_on_Icc hf2 hR1 hε₀
  filter_upwards [eventually_ge_atTop 2, hc2 (ε₀ / C) (div_pos hε₀ hC0)] with n hn2 hc2_n x hx
  have hn1 : 1 ≤ n := by omega
  have hx0 : 0 ≤ x := hx.1
  have hσn : σ < (n : ℝ) + 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
    linarith
  have hadm_f : DurrmeyerAdmissible n f := hf.durrmeyerAdmissible hσ0 hσn
  have hadm_fx : DurrmeyerAdmissible n (fun _ : ℝ ↦ f x) := durrmeyerAdmissible_const n (f x)
  have hadm_q : DurrmeyerAdmissible n (fun s : ℝ ↦ (s - x) ^ 2) := by
    have hfun : (fun s : ℝ ↦ (s - x) ^ 2) =
        fun s : ℝ ↦ s ^ 2 + ((-2 * x) * s + x ^ 2) := by ext s; ring
    rw [hfun]
    exact (durrmeyerAdmissible_sq hn2).add
      ((durrmeyerAdmissible_id hn1).const_mul (-2 * x) |>.add
        (durrmeyerAdmissible_const n (x ^ 2)))
  have hadm_rhs : DurrmeyerAdmissible n (fun s : ℝ ↦ ε₀ + C * (s - x) ^ 2) :=
    (durrmeyerAdmissible_const n ε₀).add (hadm_q.const_mul C)
  have hfx_op : boasBuckDurrmeyerOp B n (fun _ : ℝ ↦ f x) x = f x := by
    rw [show (fun _ : ℝ ↦ f x) = fun _ : ℝ ↦ f x * 1 by ext; ring,
      boasBuckDurrmeyerOp_const_mul B (f x) (durrmeyerAdmissible_const n 1) hx0,
      boasBuckDurrmeyerOp_one B hn1 hx0, mul_one]
  have hmono := boasBuckDurrmeyerOp_mono B hn1 (hadm_f.sub hadm_fx).abs hadm_rhs hx0 (hpt x hx)
  rw [boasBuckDurrmeyerOp_add B (durrmeyerAdmissible_const n ε₀) (hadm_q.const_mul C) hx0,
    boasBuckDurrmeyerOp_const_mul B C hadm_q hx0,
    show (fun _ : ℝ ↦ ε₀) = fun _ : ℝ ↦ ε₀ * 1 by ext; ring,
    boasBuckDurrmeyerOp_const_mul B ε₀ (durrmeyerAdmissible_const n 1) hx0,
    boasBuckDurrmeyerOp_one B hn1 hx0, mul_one] at hmono
  have habs_le := abs_boasBuckDurrmeyerOp_le B hn1 (hadm_f.sub hadm_fx) hx0
  rw [boasBuckDurrmeyerOp_sub B hadm_f hadm_fx hx0, hfx_op] at habs_le
  have hq_nn : 0 ≤ boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x :=
    boasBuckDurrmeyerOp_nonneg B hn1 hx0 fun s _ ↦ sq_nonneg _
  have hq_lt := hc2_n x hx
  rw [sub_zero, abs_of_nonneg hq_nn] at hq_lt
  calc |boasBuckDurrmeyerOp B n f x - f x|
      ≤ ε₀ + C * boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x := habs_le.trans hmono
    _ < ε₀ + C * (ε₀ / C) := by gcongr
    _ = ε := by field_simp [hC0.ne']; dsimp only [ε₀]; ring

/-- Corollary deducing Bohman-Korovkin uniform convergence from `IsConvergentBoasBuck B l₁ l₂`
together with `0 ≤ B.T 1`, `0 < B.U 1`, and monotonicity of the logarithmic derivative ratios
on `[V(1), ∞)`. -/
theorem tendstoUniformlyOn_boasBuckDurrmeyerOp_of_isConvergent (B : BoasBuckSetup)
    {l₁ l₂ : ℝ → ℝ} (hconv : IsConvergentBoasBuck B l₁ l₂)
    (hT1 : 0 ≤ B.T 1) (hU1 : 0 < B.U 1)
    (hmono1 : MonotoneOn (fun t : ℝ ↦ deriv B.ξ t / B.ξ t) (Ici (B.V 1)))
    (hmono2 : MonotoneOn (fun t : ℝ ↦ iteratedDeriv 2 B.ξ t / B.ξ t) (Ici (B.V 1)))
    {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ ≤ 2) {f : ℝ → ℝ} (hf : MemPolyGrowth σ f)
    {S : Set ℝ} (hS_comp : IsCompact S) (hS_sub : S ⊆ Ici 0) :
    TendstoUniformlyOn (fun n : ℕ ↦ boasBuckDurrmeyerOp B n f) f atTop S := by
  have hξ1 := tendsto_atTop_of_monotoneOn_quadArg B hmono1 hT1 hU1
    (hconv.tendsto_deriv_div 1 zero_le_one)
  have hξ2 := tendsto_atTop_of_monotoneOn_quadArg B hmono2 hT1 hU1
    (hconv.tendsto_iteratedDeriv_two_div 1 zero_le_one)
  exact tendstoUniformlyOn_boasBuckDurrmeyerOp B hξ1 hξ2 hT1 hU1 hσ0 hσ2 hf hS_comp hS_sub

/-! ### Canonical Exponential Witness and Section 2 Errata Disproofs -/

private lemma canonical_ξ_eq_exp : canonicalBoasBuckSetup.ξ = Real.exp := by
  ext t
  change (Complex.exp t).re = Real.exp t
  rw [← Complex.ofReal_exp, Complex.ofReal_re]

private lemma canonical_deriv_ξ_div (t : ℝ) :
    deriv canonicalBoasBuckSetup.ξ t / canonicalBoasBuckSetup.ξ t = 1 := by
  rw [canonical_ξ_eq_exp, Real.deriv_exp]
  exact div_self (Real.exp_ne_zero t)

private lemma canonical_iteratedDeriv_two_ξ_div (t : ℝ) :
    iteratedDeriv 2 canonicalBoasBuckSetup.ξ t / canonicalBoasBuckSetup.ξ t = 1 := by
  rw [canonical_ξ_eq_exp, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_exp, Real.deriv_exp]
  exact div_self (Real.exp_ne_zero t)

private lemma canonical_S_eq_exp : canonicalBoasBuckSetup.S = Real.exp := by
  ext s
  change (Complex.exp s).re = Real.exp s
  rw [← Complex.ofReal_exp, Complex.ofReal_re]

private lemma canonical_S_ratios :
    deriv canonicalBoasBuckSetup.S 1 / canonicalBoasBuckSetup.S 1 = 1 ∧
      (iteratedDeriv 2 canonicalBoasBuckSetup.S 1 + 2 * deriv canonicalBoasBuckSetup.S 1) /
        canonicalBoasBuckSetup.S 1 = 3 := by
  rw [canonical_S_eq_exp, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_exp, Real.deriv_exp]
  have he : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  refine ⟨div_self he, ?_⟩
  field_simp [he]
  ring

private lemma canonical_T_one : canonicalBoasBuckSetup.T 1 = 0 := by
  change ((0 : ℂ → ℂ) 1).re = 0
  simp

private lemma canonical_U_vals :
    canonicalBoasBuckSetup.U 1 = 1 / 2 ∧
      deriv canonicalBoasBuckSetup.U 1 = 1 ∧
      iteratedDeriv 2 canonicalBoasBuckSetup.U 1 = 1 := by
  have hU_eq : canonicalBoasBuckSetup.U = fun s : ℝ ↦ s ^ 2 / 2 := by
    ext s
    change (((s : ℂ) ^ 2 / 2)).re = s ^ 2 / 2
    rw [show ((s : ℂ) ^ 2 / 2) = Complex.ofReal (s ^ 2 / 2) by push_cast; rfl, Complex.ofReal_re]
  rw [hU_eq]
  have hd1 : deriv (fun s : ℝ ↦ s ^ 2 / 2) = fun s : ℝ ↦ s := by
    ext s
    have hd := ((hasDerivAt_pow 2 s).div_const 2).deriv
    linarith
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [hd1]
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_id'']

private lemma canonical_V_vals :
    canonicalBoasBuckSetup.V 1 = 1 ∧
      deriv canonicalBoasBuckSetup.V 1 = 3 ∧
      iteratedDeriv 2 canonicalBoasBuckSetup.V 1 = 6 := by
  have hV_eq : canonicalBoasBuckSetup.V = fun s : ℝ ↦ s ^ 3 := by
    ext s
    change (((s : ℂ) ^ 3)).re = s ^ 3
    rw [show ((s : ℂ) ^ 3) = Complex.ofReal (s ^ 3) by push_cast; rfl, Complex.ofReal_re]
  rw [hV_eq]
  have hd1 : deriv (fun s : ℝ ↦ s ^ 3) = fun s : ℝ ↦ 3 * s ^ 2 := by
    ext s
    rw [(hasDerivAt_pow 3 s).deriv]
    norm_num
  have hd2 : deriv (fun s : ℝ ↦ 3 * s ^ 2) = fun s : ℝ ↦ 6 * s := by
    ext s
    rw [((hasDerivAt_pow 2 s).const_mul 3).deriv]
    norm_num
    ring
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [hd1]; norm_num
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]; norm_num

/-- Non-vacuity witness showing that `canonicalBoasBuckSetup` satisfies `IsConvergentBoasBuck`
with `l₁(x) = 0` and `l₂(x) = 1`. -/
theorem canonicalBoasBuckSetup_isConvergent :
    IsConvergentBoasBuck canonicalBoasBuckSetup (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ 1) where
  tendsto_deriv_div _ _ := by
    simp_rw [canonical_deriv_ξ_div]
    exact tendsto_const_nhds
  tendsto_iteratedDeriv_two_div _ _ := by
    simp_rw [canonical_iteratedDeriv_two_ξ_div]
    exact tendsto_const_nhds
  tendsto_l₁ _ _ := by
    simp_rw [canonical_deriv_ξ_div, sub_self, mul_zero]
    exact tendsto_const_nhds
  tendsto_l₂ _ _ := by
    simp_rw [canonical_deriv_ξ_div, canonical_iteratedDeriv_two_ξ_div]
    have hev : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) * (((n : ℝ) / ((n : ℝ) - 1)) * 1 - 2 * 1 + 1) = (n : ℝ) / ((n : ℝ) - 1) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn1 : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
        linarith
      field_simp [hn1]
      ring
    exact tendsto_natCast_div_sub_one_korovkin.congr' (hev.mono fun _ h ↦ h.symm)

/-- Non-vacuity witness showing that `canonicalBoasBuckSetup` satisfies
`HasCentralMomentLimits` with `l₁ = 0`, `l₂ = 1`, and `M = 1`. -/
theorem canonicalBoasBuckSetup_hasCentralMomentLimits :
    HasCentralMomentLimits canonicalBoasBuckSetup (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ 1) 1 where
  toIsConvergent := canonicalBoasBuckSetup_isConvergent
  M_pos := zero_lt_one
  l₂_le_M _ _ := le_rfl
  U_second_deriv_nonneg := by
    rw [canonical_U_vals.2.2]
    norm_num

/-- Concrete Bohman-Korovkin witness theorem for `canonicalBoasBuckSetup`: all standing
asymptotic conditions hold, and `boasBuckDurrmeyerOp canonicalBoasBuckSetup n f` converges
uniformly to `f` on every compact subset `S ⊆ [0, ∞)` for every `f ∈ C_σ[0, ∞)` (`0 < σ ≤ 2`). -/
theorem canonicalBoasBuckSetup_korovkin_witness
    {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ ≤ 2) {f : ℝ → ℝ} (hf : MemPolyGrowth σ f)
    {S : Set ℝ} (hS_comp : IsCompact S) (hS_sub : S ⊆ Ici 0) :
    TendstoUniformlyOn (fun n : ℕ ↦ boasBuckDurrmeyerOp canonicalBoasBuckSetup n f) f atTop S := by
  refine tendstoUniformlyOn_boasBuckDurrmeyerOp canonicalBoasBuckSetup ?_ ?_ ?_ ?_
    hσ0 hσ2 hf hS_comp hS_sub
  · simp_rw [canonical_deriv_ξ_div]; exact tendsto_const_nhds
  · simp_rw [canonical_iteratedDeriv_two_ξ_div]; exact tendsto_const_nhds
  · rw [canonical_T_one]
  · rw [canonical_U_vals.1]; norm_num

/-- Erratum counterexample for Section 2, Lemma 2.2 (line 111 of `arXiv:2503.02243v1`): on
`canonicalBoasBuckSetup`, `deriv B.V 1 = 3 ≠ 6 = iteratedDeriv 2 B.V 1`, and for every `n ≥ 2`
and `x ≥ 0`, the printed right-hand side of Lemma 2.2 with `(V''(1))^2` differs from the true
second moment `tilde{B}_n(s^2; x)` by `27 / (n(n - 1)) > 0`. -/
theorem erratum_lemma2_2_V_deriv_sq {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    deriv canonicalBoasBuckSetup.V 1 ≠ iteratedDeriv 2 canonicalBoasBuckSetup.V 1 ∧
      let B := canonicalBoasBuckSetup
      let printedSq :=
        ((n : ℝ) / ((n : ℝ) - 1)) *
            (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) * x ^ 2 +
          (1 / ((n : ℝ) - 1)) *
            ((2 * (deriv B.S 1 / B.S 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
              (2 + iteratedDeriv 2 B.U 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
              2 * deriv B.V 1 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) * x) +
          (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
            ((iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1 +
              (2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 +
                2 * deriv B.V 1 + iteratedDeriv 2 B.V 1) *
                (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
              (iteratedDeriv 2 B.V 1) ^ 2 *
                (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)))
      printedSq - boasBuckDurrmeyerOp canonicalBoasBuckSetup n (fun s : ℝ ↦ s ^ 2) x =
        27 / ((n : ℝ) * ((n : ℝ) - 1)) ∧
      printedSq ≠ boasBuckDurrmeyerOp canonicalBoasBuckSetup n (fun s : ℝ ↦ s ^ 2) x := by
  have hV := canonical_V_vals
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_sub1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  refine ⟨by rw [hV.2.1, hV.2.2]; norm_num, ?_, ?_⟩
  · rw [boasBuckDurrmeyerOp_sq canonicalBoasBuckSetup hn hx,
      canonical_iteratedDeriv_two_ξ_div, hV.2.1, hV.2.2]
    ring
  · rw [boasBuckDurrmeyerOp_sq canonicalBoasBuckSetup hn hx,
      canonical_iteratedDeriv_two_ξ_div, hV.2.1, hV.2.2]
    intro heq
    have hdiff :
        (27 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 0 := by
      linear_combination heq
    have hpos : 0 < (27 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by positivity
    linarith

/-- Erratum counterexample for Section 2, line 144 of `arXiv:2503.02243v1`: on
`canonicalBoasBuckSetup` at `x = 1`, the printed expression
`n * ((n / (n - 1)) * (ξ''(p(x))/ξ(p(x))) - n * (ξ'(p(x))/ξ(p(x))) + 1)` diverges to `-∞`,
whereas replacing `-n` by `-2` yields limit `1`. -/
theorem erratum_sec2_l2_coeff :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * (((n : ℝ) / ((n : ℝ) - 1)) *
          (iteratedDeriv 2 canonicalBoasBuckSetup.ξ (canonicalBoasBuckSetup.quadArg n 1) /
            canonicalBoasBuckSetup.ξ (canonicalBoasBuckSetup.quadArg n 1)) -
        (n : ℝ) *
          (deriv canonicalBoasBuckSetup.ξ (canonicalBoasBuckSetup.quadArg n 1) /
            canonicalBoasBuckSetup.ξ (canonicalBoasBuckSetup.quadArg n 1)) + 1))
      atTop atBot ∧
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * (((n : ℝ) / ((n : ℝ) - 1)) *
          (iteratedDeriv 2 canonicalBoasBuckSetup.ξ (canonicalBoasBuckSetup.quadArg n 1) /
            canonicalBoasBuckSetup.ξ (canonicalBoasBuckSetup.quadArg n 1)) -
        2 *
          (deriv canonicalBoasBuckSetup.ξ (canonicalBoasBuckSetup.quadArg n 1) /
            canonicalBoasBuckSetup.ξ (canonicalBoasBuckSetup.quadArg n 1)) + 1))
      atTop (𝓝 1) := by
  refine ⟨?_, canonicalBoasBuckSetup_isConvergent.tendsto_l₂ 1 zero_le_one⟩
  simp_rw [canonical_deriv_ξ_div, canonical_iteratedDeriv_two_ξ_div, mul_one]
  refine tendsto_atBot.mpr fun b ↦ ?_
  filter_upwards [eventually_ge_atTop 3,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (max 3 (2 - b))] with n hn3 hnb
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn3
  have hn_sub1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnb' : 2 - b ≤ (n : ℝ) := (le_max_right _ _).trans hnb
  have hdiv : (n : ℝ) / ((n : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ hn_sub1]; linarith
  have hid :
      (n : ℝ) * ((n : ℝ) / ((n : ℝ) - 1) - (n : ℝ) + 1) =
        ((n : ℝ) + (n : ℝ) / ((n : ℝ) - 1)) - (n : ℝ) * ((n : ℝ) - 1) := by
    field_simp [hn_sub1.ne']
    ring
  rw [hid]
  have hquad : 2 * (n : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  linarith

/-- Erratum counterexample for Section 2, Lemma 2.4 (lines 158-163 of `arXiv:2503.02243v1`): on
`canonicalBoasBuckSetup` at `x = 0`, for every `n ≥ 2`,
`tilde{B}_n((s - 0)^2; 0) = 30 / (n(n - 1)) > 0`, refuting `tilde{B}_n((s - x)^2; x) ≤ M x(x+1)/n`
at `x = 0`. -/
theorem erratum_lemma2_4_quad_bound {n : ℕ} (hn : 2 ≤ n) (M : ℝ) :
    boasBuckDurrmeyerOp canonicalBoasBuckSetup n (fun s : ℝ ↦ (s - 0) ^ 2) 0 =
        30 / ((n : ℝ) * ((n : ℝ) - 1)) ∧
      0 < boasBuckDurrmeyerOp canonicalBoasBuckSetup n (fun s : ℝ ↦ (s - 0) ^ 2) 0 ∧
      ¬ (boasBuckDurrmeyerOp canonicalBoasBuckSetup n (fun s : ℝ ↦ (s - 0) ^ 2) 0 ≤
        M * 0 * (0 + 1) / (n : ℝ)) := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_sub1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hval :
      boasBuckDurrmeyerOp canonicalBoasBuckSetup n (fun s : ℝ ↦ (s - 0) ^ 2) 0 =
        30 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [boasBuckDurrmeyerOp_central_two canonicalBoasBuckSetup hn le_rfl,
      canonical_deriv_ξ_div, canonical_iteratedDeriv_two_ξ_div,
      canonical_S_ratios.1, canonical_S_ratios.2, canonical_V_vals.2.1, canonical_V_vals.2.2]
    ring
  have hpos : 0 < boasBuckDurrmeyerOp canonicalBoasBuckSetup n (fun s : ℝ ↦ (s - 0) ^ 2) 0 := by
    rw [hval]; positivity
  refine ⟨hval, hpos, fun hle ↦ ?_⟩
  simp only [mul_zero, zero_mul, zero_div] at hle
  linarith

end Papers.arxiv_2503_02243
