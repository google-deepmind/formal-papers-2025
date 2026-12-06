module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pawan Singh Mehta and Biswajyoti Saha, "Multiple polylogarithms, a regularisation process and an
admissible open domain of convergence", arXiv:2511.00889 (v1), https://arxiv.org/abs/2511.00889.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2511_00889.OpenDomainUrz

import PaperLib.NumberTheory.LSeries.DirichletEta.Series
import PaperLib.NumberTheory.Harmonic.OddHarmonic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Convergence and Holomorphicity of Multiple Polylogarithms on $U_r(\mathbf{z})$

Boundary-term decay, partial-tail $O(N^{-\epsilon})$ bounds on closed polydiscs, convergence and
holomorphicity of $\mathrm{Li}_{\mathbf{z}}(\mathbf{s})$ on the open domain $U_r(\mathbf{z})$, and
depth-$2$ boundary and integer-point examples (`arXiv:2511.00889v1`), proved under standard Lean
axioms.

## Main declarations

- `cor_lem`: uniform $O(M^{-\epsilon})$ decay of
  $\frac{z_1^M}{(M - 1)^{s_1 + \delta_1 - 1}} t_{(z_2, \ldots, z_r)}(s_2, \ldots, s_r)_M$ on a
  closed polydisc around any $\mathbf{a} \in U_r(\mathbf{z})$ for $r \ge 2$.
- `prop_Urz`: uniform $O(N^{-\epsilon})$ decay of $t_{\mathbf{z}}(\mathbf{s})_{M, N}$ on a closed
  polydisc inside $U_r(\mathbf{z})$ around any $\mathbf{a} \in U_r(\mathbf{z})$ for $r \ge 1$.
- `tendstoUniformlyOn_mplPartialSum_closedPolydisc`,
  `tendsto_mplPartialSum_mplSeries_of_mem_domainUz`, `differentiableOn_mplSeries_domainUz`,
  `analyticOnNhd_mplSeries_domainUz`: local uniform convergence, pointwise convergence, complex
  differentiability, and analyticity of $\mathrm{Li}_{\mathbf{z}}(\mathbf{s})$ on
  $U_r(\mathbf{z})$.
- `tendsto_mplPartialSum_one_neg_one_zeta`,
  `not_convergent_mplPartialSum_neg_one_one_one_zero`, `mem_frontier_domainUz_neg_one_one`,
  `tendsto_mplPartialSum_one_neg_one_neg_one_of_one_lt_re`,
  `mplPartialSum_one_neg_one_two_neg_one_asymptotic`: depth-$2$ examples on and outside the
  boundary of $U_2(\mathbf{z})$.

## Proof notes

In the proof of `cor_lem`, when $z_2 = 1$ ($\delta_2 = 0$), isolating the $k = 0$ term on the
right-hand side of the partial-tail translation identity produces a factor $(s_2 - 1)$ multiplying
the target function. Because $s_2 = 1$ may lie inside $U_r(\mathbf{z})$ while the target function
is entire in $s_2$, we apply the Maximum Modulus Principle on a disc around $s_2 = 1$ whenever
$|a_2 - 1|$ is small, transferring the uniform circle bound across $s_2 = 1$. In the inductive step
($r \ge 3$), the first coordinate of the second reduced point is chosen as
$a_1 + a_2 + \delta_1 + \delta_2 - 1 - \delta(z_1 z_2) \in U_{r-1}(z_{[1,2]}, z_3, \ldots, z_r)$
so that adding $\delta(z_1 z_2) - 1$ matches the exponent $s_1 + s_2 + \delta_1 + \delta_2 - 2$.

## Source correspondence

All references are to `MP-Domain.tex` (`arXiv:2511.00889v1`):
- Section 1 (lines 169–203): depth-$2$ examples (`\eqref{ex-0}`) and Theorem `\label{big-dom}`.
- Section 3 (lines 478–486, 649–781): Corollary `\label{cor-lem}` (`cor_lem`) and Proposition
  `\label{prop-Urz}` (`prop_Urz`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_00889

open Asymptotics Filter Metric Set Topology

/-! ### Norm, Shift, and Maximum Modulus Helpers -/

private lemma norm_div_sub_one_cpow_le {z₀ α : ℂ} {M : ℕ} (hz : ‖z₀‖ ≤ 1) (hM : 2 ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεα : ε ≤ α.re) :
    ‖z₀ ^ M / (M - 1 : ℂ) ^ α‖ ≤ (2 : ℝ) ^ ε * (M : ℝ) ^ (-ε) := by
  rw [show (M : ℂ) - 1 = ((M - 1 : ℕ) : ℂ) by rw [Nat.cast_sub (by omega), Nat.cast_one],
    norm_div, norm_pow, Complex.norm_natCast_cpow_of_pos (by omega),
    div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _)]
  have h1 : ‖z₀‖ ^ M ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  have hM1 : (1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M - 1)
  have h2 : ((M - 1 : ℕ) : ℝ) ^ (-α.re) ≤ ((M - 1 : ℕ) : ℝ) ^ (-ε) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have hhalf : (M : ℝ) / 2 ≤ ((M - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have h3 : ((M - 1 : ℕ) : ℝ) ^ (-ε) ≤ ((M : ℝ) / 2) ^ (-ε) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith)
  rw [Real.div_rpow (Nat.cast_nonneg _) (by norm_num), div_eq_mul_inv,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg] at h3
  calc ‖z₀‖ ^ M * ((M - 1 : ℕ) : ℝ) ^ (-α.re)
      ≤ 1 * ((M - 1 : ℕ) : ℝ) ^ (-α.re) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ (M : ℝ) ^ (-ε) * (2 : ℝ) ^ ε := by rw [one_mul]; exact h2.trans h3
    _ = (2 : ℝ) ^ ε * (M : ℝ) ^ (-ε) := mul_comm _ _

private lemma norm_mul_le_one {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖u * v‖ ≤ 1 := by
  simpa only [norm_mul, one_mul] using mul_le_mul hu hv (norm_nonneg _) zero_le_one

private lemma norm_sub_sub_le (x y z : ℂ) : ‖x - y - z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
  calc ‖x - y - z‖ ≤ ‖x - y‖ + ‖z‖ := norm_sub_le _ _
    _ ≤ (‖x‖ + ‖y‖) + ‖z‖ := by gcongr; exact norm_sub_le _ _

private lemma norm_sub_add_le (x y z : ℂ) : ‖x - y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
  calc ‖x - y + z‖ ≤ ‖x - y‖ + ‖z‖ := norm_add_le _ _
    _ ≤ (‖x‖ + ‖y‖) + ‖z‖ := by gcongr; exact norm_sub_le _ _

private lemma norm_le_supNorm_closedPolydisc {r : ℕ} {f : (Fin r → ℂ) → ℂ} (hf : Continuous f)
    {a : Fin r → ℂ} {ρ : Fin r → ℝ} {s : Fin r → ℂ} (hs : s ∈ closedPolydisc a ρ) :
    ‖f s‖ ≤ supNorm f (closedPolydisc a ρ) :=
  norm_le_supNorm (((isCompact_closedPolydisc a ρ).image hf.norm).bddAbove) hs

private lemma re_ge_of_mem_closedPolydisc {r : ℕ} {a s : Fin r → ℂ} {ρ : Fin r → ℝ}
    (hs : s ∈ closedPolydisc a ρ) (i : Fin r) : (a i).re - ρ i ≤ (s i).re := by
  have hdist := (mem_closedPolydisc_iff.mp hs) i
  rw [dist_eq_norm] at hdist
  have habs := (Complex.abs_re_le_norm (a i - s i)).trans
    (by simpa only [norm_sub_rev] using hdist)
  linarith [(abs_le.mp habs).2, show (a i - s i).re = (a i).re - (s i).re by simp]

private lemma norm_le_of_mem_closedPolydisc {r : ℕ} {a s : Fin r → ℂ} {ρ : Fin r → ℝ}
    (hs : s ∈ closedPolydisc a ρ) (i : Fin r) : ‖s i‖ ≤ ‖a i‖ + ρ i := by
  have hd := (mem_closedPolydisc_iff.mp hs) i
  rw [dist_eq_norm] at hd
  calc ‖s i‖ = ‖(s i - a i) + a i‖ := by ring_nf
    _ ≤ ‖s i - a i‖ + ‖a i‖ := norm_add_le _ _
    _ ≤ ‖a i‖ + ρ i := by linarith

private lemma norm_shift_pred_cpow_le {z₀ α : ℂ} {M : ℕ} (hz : ‖z₀‖ ≤ 1) (hM : 3 ≤ M)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : -α.re ≤ B) (w : ℂ) :
    ‖(z₀ ^ M / (M - 1 : ℂ) ^ α) * w‖ ≤
      (2 : ℝ) ^ B * ‖(z₀ ^ (M - 1) / ((M - 1 : ℕ) - 1 : ℂ) ^ α) * w‖ := by
  rw [norm_mul, norm_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg w)
  rw [show (M : ℂ) - 1 = ((M - 1 : ℕ) : ℂ) by rw [Nat.cast_sub (by omega), Nat.cast_one],
    show (((M - 1 : ℕ) : ℂ) - 1) = ((M - 2 : ℕ) : ℂ) by
      rw [show M - 2 = (M - 1) - 1 by omega, Nat.cast_sub (by omega : 1 ≤ M - 1), Nat.cast_one],
    norm_div, norm_div, norm_pow, norm_pow,
    Complex.norm_natCast_cpow_of_pos (by omega : 0 < M - 1),
    Complex.norm_natCast_cpow_of_pos (by omega : 0 < M - 2),
    div_eq_mul_inv, div_eq_mul_inv,
    ← Real.rpow_neg (Nat.cast_nonneg _), ← Real.rpow_neg (Nat.cast_nonneg _)]
  have hpowz : ‖z₀‖ ^ M ≤ ‖z₀‖ ^ (M - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ M), pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hz
  have hM2_pos : (0 : ℝ) < ((M - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 2)
  have hM_le : ((M - 1 : ℕ) : ℝ) ≤ 2 * ((M - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have : (3 : ℝ) ≤ M := by exact_mod_cast hM
    norm_num; linarith
  have hM_ge : ((M - 2 : ℕ) : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M - 2 ≤ M - 1)
  have hrpow : ((M - 1 : ℕ) : ℝ) ^ (-α.re) ≤ (2 : ℝ) ^ B * ((M - 2 : ℕ) : ℝ) ^ (-α.re) := by
    by_cases hexp : -α.re ≤ 0
    · calc ((M - 1 : ℕ) : ℝ) ^ (-α.re)
          ≤ ((M - 2 : ℕ) : ℝ) ^ (-α.re) := Real.rpow_le_rpow_of_nonpos hM2_pos hM_ge hexp
        _ ≤ (2 : ℝ) ^ B * ((M - 2 : ℕ) : ℝ) ^ (-α.re) :=
            le_mul_of_one_le_left (Real.rpow_nonneg hM2_pos.le _)
              (Real.one_le_rpow (by norm_num) hB0)
    · push Not at hexp
      calc ((M - 1 : ℕ) : ℝ) ^ (-α.re)
          ≤ (2 * ((M - 2 : ℕ) : ℝ)) ^ (-α.re) := Real.rpow_le_rpow (by positivity) hM_le hexp.le
        _ = (2 : ℝ) ^ (-α.re) * ((M - 2 : ℕ) : ℝ) ^ (-α.re) :=
            Real.mul_rpow (by norm_num) hM2_pos.le
        _ ≤ (2 : ℝ) ^ B * ((M - 2 : ℕ) : ℝ) ^ (-α.re) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hB)
              (Real.rpow_nonneg hM2_pos.le _)
  calc ‖z₀‖ ^ M * ((M - 1 : ℕ) : ℝ) ^ (-α.re)
      ≤ ‖z₀‖ ^ (M - 1) * ((2 : ℝ) ^ B * ((M - 2 : ℕ) : ℝ) ^ (-α.re)) :=
        mul_le_mul hpowz hrpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (pow_nonneg (norm_nonneg _) _)
    _ = (2 : ℝ) ^ B * (‖z₀‖ ^ (M - 1) * ((M - 2 : ℕ) : ℝ) ^ (-α.re)) := by ring

private lemma supNorm_le_of_mul_sub_one_le_closedPolydisc {r : ℕ}
    {F : (Fin (r + 2) → ℂ) → ℂ} (hF : Differentiable ℂ F) (a : Fin (r + 2) → ℂ)
    {ρ' : Fin (r + 2) → ℝ} (hρ' : ∀ i, 0 < ρ' i) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ s ∈ closedPolydisc a ρ', ‖(s 1 - 1) * F s‖ ≤ B) :
    ∀ s ∈ closedPolydisc a (Function.update ρ' 1 (ρ' 1 / 6)),
      ‖F s‖ ≤ (6 / ρ' 1) * B := by
  intro s hs
  let R₁ := ρ' 1
  have hR₁ : 0 < R₁ := hρ' 1
  have hs1 : dist (s 1) (a 1) ≤ R₁ / 6 := by
    simpa [R₁] using (mem_closedPolydisc_iff.mp hs) 1
  have hs_ne : ∀ j : Fin (r + 2), j ≠ 1 → dist (s j) (a j) ≤ ρ' j := fun j hj ↦ by
    simpa [Function.update_of_ne hj] using (mem_closedPolydisc_iff.mp hs) j
  by_cases hfar : R₁ / 3 ≤ dist 1 (a 1)
  · have hs_in : s ∈ closedPolydisc a ρ' := mem_closedPolydisc_iff.mpr fun j ↦ by
      by_cases hj : j = 1
      · subst hj; linarith
      · exact hs_ne j hj
    have hge : R₁ / 6 ≤ ‖s 1 - 1‖ := by
      have htri : dist (1 : ℂ) (a 1) ≤ dist (1 : ℂ) (s 1) + dist (s 1) (a 1) :=
        dist_triangle 1 (s 1) (a 1)
      rw [dist_comm 1 (s 1), dist_eq_norm (s 1) 1] at htri
      linarith
    have hmul := hbound s hs_in
    rw [norm_mul] at hmul
    have hle : (R₁ / 6) * ‖F s‖ ≤ B :=
      (mul_le_mul_of_nonneg_right hge (norm_nonneg _)).trans hmul
    rw [show (6 / R₁) * B = B / (R₁ / 6) by field_simp]
    rwa [le_div_iff₀' (by positivity)]
  · push Not at hfar
    let g : ℂ → ℂ := fun w ↦ F (Function.update s 1 w)
    have hg_diff : Differentiable ℂ g := by
      refine hF.comp (differentiable_pi.mpr fun j ↦ ?_)
      by_cases hj : j = 1
      · subst hj; simp [Function.update_self]
      · simp [Function.update_of_ne hj, differentiable_const]
    have hfront : ∀ w ∈ frontier (Metric.closedBall (1 : ℂ) (R₁ / 2)),
        ‖g w‖ ≤ (6 / R₁) * B := by
      intro w hw
      rw [frontier_closedBall' (1 : ℂ) (R₁ / 2), Metric.mem_sphere, dist_eq_norm] at hw
      have hupd_mem : Function.update s 1 w ∈ closedPolydisc a ρ' :=
        mem_closedPolydisc_iff.mpr fun j ↦ by
          by_cases hj : j = 1
          · subst hj
            simp only [Function.update_self]
            calc dist w (a 1) ≤ dist w 1 + dist (1 : ℂ) (a 1) := dist_triangle w 1 (a 1)
              _ = R₁ / 2 + dist (1 : ℂ) (a 1) := by rw [dist_eq_norm, hw]
              _ ≤ R₁ := by linarith
          · simpa [Function.update_of_ne hj] using hs_ne j hj
      have hmul := hbound (Function.update s 1 w) hupd_mem
      rw [Function.update_self, norm_mul, hw] at hmul
      have h2 : ‖g w‖ ≤ (2 / R₁) * B := by
        rw [show (2 / R₁) * B = B / (R₁ / 2) by field_simp, le_div_iff₀' (by positivity)]
        exact hmul
      exact h2.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) hR₁.le) hB)
    have hs1_mem : s 1 ∈ closure (Metric.closedBall (1 : ℂ) (R₁ / 2)) := by
      rw [isClosed_closedBall.closure_eq, Metric.mem_closedBall]
      calc dist (s 1) 1 ≤ dist (s 1) (a 1) + dist (a 1) 1 := dist_triangle (s 1) (a 1) 1
        _ = dist (s 1) (a 1) + dist (1 : ℂ) (a 1) := by rw [dist_comm (a 1) 1]
        _ ≤ R₁ / 2 := by linarith
    have hg_le := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_closedBall
      hg_diff.diffContOnCl hfront hs1_mem
    simpa [g, Function.update_eq_self] using hg_le

private lemma differentiable_prefactor_mul_partialSum {r : ℕ} (z : Fin (r + 2) → ℂ) {M : ℕ}
    (hM : 2 ≤ M) :
    Differentiable ℂ (fun s : Fin (r + 2) → ℂ ↦
      (z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (deltaInd (z 0) : ℂ) - 1)) *
        mplPartialSum (Fin.tail z) (Fin.tail s) M) := by
  have hne : ((M : ℂ) - 1) ≠ 0 := by
    rw [show (M : ℂ) - 1 = ((M - 1 : ℕ) : ℂ) by rw [Nat.cast_sub (by omega), Nat.cast_one]]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hexp : Differentiable ℂ (fun s : Fin (r + 2) → ℂ ↦ -(s 0 + (deltaInd (z 0) : ℂ) - 1)) :=
    (((differentiable_apply (0 : Fin (r + 2))).add_const _).sub_const _).neg
  have hpre : Differentiable ℂ
      (fun s : Fin (r + 2) → ℂ ↦ z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (deltaInd (z 0) : ℂ) - 1)) := by
    simpa only [div_eq_mul_inv, ← Complex.cpow_neg] using
      (hexp.const_cpow (.inl hne)).const_mul (z 0 ^ M)
  have htail : Differentiable ℂ
      (fun s : Fin (r + 2) → ℂ ↦ mplPartialSum (Fin.tail z) (Fin.tail s) M) :=
    (differentiable_mplPartialSum (Fin.tail z)).comp
      (differentiable_pi.mpr fun i ↦ differentiable_apply i.succ)
  exact hpre.mul htail

private lemma mplPartialSum_finOne_two' (z s : Fin 1 → ℂ) : mplPartialSum z s 2 = z 0 := by
  have hset : mplTupleSet 1 2 = {![1]} := by
    ext n; simp only [mem_mplTupleSet_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hb, _⟩ ↦ ?_, by rintro rfl; exact ⟨fun i ↦ by fin_cases i; simp,
      fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd hij (by decide)⟩⟩
    ext i; fin_cases i; simp only [Fin.zero_eta, Matrix.cons_val_zero]
    have := hb 0; omega
  rw [mplPartialSum_def, hset, Finset.sum_singleton, mplTerm_def]
  simp

private lemma mplTailSum_eq_zero_of_le {r M N : ℕ} (hr : 1 ≤ r) (hMN : M ≤ N)
    (z s : Fin r → ℂ) : mplTailSum z s M N = 0 := by
  rw [mplTailSum_def, Finset.sum_eq_zero]
  intro n hn
  obtain ⟨hb, _, htail⟩ := mem_mplTailTupleSet_iff.mp hn
  have hlt := (hb ⟨0, hr⟩).2
  have hge := htail hr
  omega

private lemma norm_hasSum_tail_le {f : ℕ → ℂ} {S : ℂ} (hf : HasSum f S) (δ : ℕ)
    {d : ℕ → ℝ} (hd_sum : Summable d) (hle : ∀ j : ℕ, ‖f (1 - δ + j)‖ ≤ d j) :
    (δ = 1 → ‖S‖ ≤ ∑' j, d j) ∧ (δ = 0 → ‖S - f 0‖ ≤ ∑' j, d j) := by
  refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
  · subst h1
    have hnorm_sum : Summable (fun j ↦ ‖f j‖) :=
      hd_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ by simpa using hle j
    rw [← hf.tsum_eq]
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans
      (hnorm_sum.tsum_le_tsum (fun j ↦ by simpa using hle j) hd_sum)
  · subst h0
    have hf1 : HasSum (fun j : ℕ ↦ f (j + 1)) (S - f 0) := by
      have hrange : ∑ i ∈ Finset.range 1, f i = f 0 := by simp
      rw [← hrange]
      exact (hasSum_nat_add_iff' 1).mpr hf
    have hle' : ∀ j : ℕ, ‖f (j + 1)‖ ≤ d j := fun j ↦ by simpa [Nat.add_comm] using hle j
    have hnorm_sum : Summable (fun j ↦ ‖f (j + 1)‖) :=
      hd_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle'
    rw [← hf1.tsum_eq]
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hle' hd_sum)

/-! ### Proof of `cor_lem` -/

private lemma mplPartialSum_two_cancel' {r : ℕ} (z : Fin (r + 2) → ℂ) (s₀ : ℂ)
    (sM sT : Fin (r + 1) → ℂ) :
    z 0 * mplPartialSum (Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z))) sM 2 =
      (z 0 ^ 2 / ((2 : ℕ) - 1 : ℂ) ^ s₀) * mplPartialSum (Fin.tail z) sT 2 := by
  rw [show ((2 : ℕ) - 1 : ℂ) ^ s₀ = 1 by norm_num, div_one]
  rcases r with _ | r
  · rw [mplPartialSum_finOne_two', mplPartialSum_finOne_two']
    simp only [Fin.cons_zero, Fin.tail, Fin.succ_zero_eq_one]; ring
  · rw [mplPartialSum_eq_zero_of_le (by omega) (by omega),
      mplPartialSum_eq_zero_of_le (by omega) (by omega), mul_zero, mul_zero]

private lemma rpow_pred_neg_le {M : ℕ} (hM : 2 ≤ M) {ε ε' : ℝ} (hε : 0 ≤ ε) (hle : ε ≤ ε') :
    ((M - 1 : ℕ) : ℝ) ^ (-ε') ≤ (2 : ℝ) ^ ε * (M : ℝ) ^ (-ε) := by
  have hM1 : (1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M - 1)
  have h1 : ((M - 1 : ℕ) : ℝ) ^ (-ε') ≤ ((M - 1 : ℕ) : ℝ) ^ (-ε) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have hhalf : (M : ℝ) / 2 ≤ ((M - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have h2 : ((M - 1 : ℕ) : ℝ) ^ (-ε) ≤ ((M : ℝ) / 2) ^ (-ε) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith)
  rw [Real.div_rpow (Nat.cast_nonneg _) (by norm_num), div_eq_mul_inv,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm] at h2
  exact h1.trans h2

private lemma isBigO_rpow_of_forall_ge {f : ℕ → ℝ} {C ε : ℝ} (hf : ∀ n, 2 ≤ n → 0 ≤ f n)
    (hle : ∀ n, 2 ≤ n → f n ≤ C * (n : ℝ) ^ (-ε)) :
    f =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-ε) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  rw [Real.norm_of_nonneg (hf n hn), Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact hle n hn

private lemma finish_cor_lem_cases {n : ℕ} {z a : Fin (n + 2) → ℂ} {ρ' ε B : ℝ}
    (hρ' : 0 < ρ') (hε : 0 < ε) (hB : 0 ≤ B)
    (hz1_eq : z 1 = 1 → ∀ M : ℕ, 2 ≤ M → ∀ s ∈ closedPolydisc a (fun _ ↦ ρ'),
      ‖(s 1 - 1) * ((z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (deltaInd (z 0) : ℂ) - 1)) *
        mplPartialSum (Fin.tail z) (Fin.tail s) M)‖ ≤ B * (M : ℝ) ^ (-ε))
    (hz1_ne : z 1 ≠ 1 → ∀ M : ℕ, 2 ≤ M → ∀ s ∈ closedPolydisc a (fun _ ↦ ρ'),
      ‖(z 1 - 1) * ((z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (deltaInd (z 0) : ℂ) - 1)) *
        mplPartialSum (Fin.tail z) (Fin.tail s) M)‖ ≤ B * (M : ℝ) ^ (-ε)) :
    ∃ (ρ : Fin (n + 2) → ℝ) (ε' C : ℝ),
      (∀ i, 0 < ρ i) ∧ 0 < ε' ∧ 0 ≤ C ∧
        ∀ M : ℕ, 2 ≤ M →
          supNorm
            (fun s : Fin (n + 2) → ℂ ↦
              (z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (deltaInd (z 0) : ℂ) - 1)) *
                mplPartialSum (Fin.tail z) (Fin.tail s) M)
            (closedPolydisc a ρ) ≤ C * (M : ℝ) ^ (-ε') := by
  by_cases hz1 : z 1 = 1
  · let ρ : Fin (n + 2) → ℝ := Function.update (fun _ ↦ ρ') 1 (ρ' / 6)
    have hρ : ∀ i, 0 < ρ i := fun i ↦ by
      by_cases hi : i = 1
      · subst hi; simp only [ρ, Function.update_self]; positivity
      · simp [ρ, Function.update_of_ne hi, hρ']
    refine ⟨ρ, ε, (6 / ρ') * B, hρ, hε, by positivity, fun M hM ↦ supNorm_le (by positivity) ?_⟩
    rw [mul_assoc]
    exact supNorm_le_of_mul_sub_one_le_closedPolydisc
      (differentiable_prefactor_mul_partialSum z hM) a (fun _ ↦ hρ')
      (mul_nonneg hB (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (hz1_eq hz1 M hM)
  · have hz1_pos : 0 < ‖z 1 - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
    refine ⟨fun _ ↦ ρ', ε, B / ‖z 1 - 1‖, fun _ ↦ hρ', hε, by positivity,
      fun M hM ↦ supNorm_le (by positivity) fun s hs ↦ ?_⟩
    have hmul := hz1_ne hz1 M hM s hs
    rw [norm_mul] at hmul
    rwa [show (B / ‖z 1 - 1‖) * (M : ℝ) ^ (-ε) = B * (M : ℝ) ^ (-ε) / ‖z 1 - 1‖ by ring,
      le_div_iff₀' hz1_pos]

private lemma cor_lem_aux :
    ∀ (r : ℕ) {z a : Fin (r + 2) → ℂ}, (∀ i, ‖z i‖ ≤ 1) → a ∈ domainUz z →
      ∃ (ρ : Fin (r + 2) → ℝ) (ε C : ℝ),
        (∀ i, 0 < ρ i) ∧ 0 < ε ∧ 0 ≤ C ∧
          ∀ M : ℕ, 2 ≤ M →
            supNorm
              (fun s : Fin (r + 2) → ℂ ↦
                (z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (deltaInd (z 0) : ℂ) - 1)) *
                  mplPartialSum (Fin.tail z) (Fin.tail s) M)
              (closedPolydisc a ρ) ≤ C * (M : ℝ) ^ (-ε)
  | 0, z, a, hz, ha => by
    let δ₀ := deltaInd (z 0); let δ₁ := deltaInd (z 1)
    obtain ⟨ρ₀, ε₀, C_ser, hρ₀, hε₀, hC_ser, hs0_ge, hser⟩ := cor_lem_tail_series_bound hz ha
    have hsum2 := two_lt_re_sum_two_add_deltaInd ha
    let η₂ : ℝ := (a 0).re + (a 1).re + (δ₀ : ℝ) + (δ₁ : ℝ) - 2
    have hη₂ : 0 < η₂ := by dsimp [η₂, δ₀, δ₁]; linarith
    let ρ₁ : ℝ := min ρ₀ (η₂ / 6); let ε : ℝ := min ε₀ (η₂ / 6)
    have hρ₁ : 0 < ρ₁ := lt_min hρ₀ (by positivity)
    have hε : 0 < ε := lt_min hε₀ (by positivity)
    have hsub₀ : closedPolydisc a (fun _ ↦ ρ₁) ⊆ closedPolydisc a (fun _ ↦ ρ₀) := fun s hs ↦
      mem_closedPolydisc_iff.mpr fun i ↦ ((mem_closedPolydisc_iff.mp hs) i).trans (min_le_left _ _)
    have hrpow_mono : ∀ {M : ℕ}, 1 ≤ M → (M : ℝ) ^ (-ε₀) ≤ (M : ℝ) ^ (-ε) := fun hM1 ↦
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) (neg_le_neg (min_le_left _ _))
    have hs01_ge : ∀ s ∈ closedPolydisc a (fun _ ↦ ρ₁),
        ε ≤ (s 0 + s 1 + (δ₀ : ℂ) + (δ₁ : ℂ) - 2).re := fun s hs ↦ by
      have hr0 := re_ge_of_mem_closedPolydisc hs 0; have hr1 := re_ge_of_mem_closedPolydisc hs 1
      have hρ₁_le : ρ₁ ≤ η₂ / 6 := min_le_right _ _; have hε_le : ε ≤ η₂ / 6 := min_le_right _ _
      simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re]; norm_num
      dsimp [η₂] at hρ₁_le hε_le; linarith
    have hs0_eps : ∀ s ∈ closedPolydisc a (fun _ ↦ ρ₁), ε ≤ (s 0 + (δ₀ : ℂ) - 1).re := fun s hs ↦ by
      have h := hs0_ge s (hsub₀ hs); have hε_le : ε ≤ ε₀ := min_le_left _ _
      simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]; linarith
    have hz01 : ‖z 0 * z 1‖ ≤ 1 := norm_mul_le_one (hz 0) (hz 1)
    have hcons_eq : ∀ (s : Fin 2 → ℂ) (w : ℂ), Fin.cons w (Fin.tail (Fin.tail s)) = ![w] :=
      fun _ _ ↦ by ext i; fin_cases i; rfl
    have hhasSum_finOne : ∀ {M : ℕ}, 2 < M → ∀ s : Fin 2 → ℂ,
        HasSum
          (fun k : ℕ ↦ ((ascPochhammer ℂ (k + 1)).eval (s 1 + (δ₁ : ℂ) - 1) /
            ((k + 1).factorial : ℂ)) *
            ((z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)) *
              mplTailSum (Fin.tail z) ![s 1 + (δ₁ : ℂ) + k] M 2))
          ((z 1 - 1) * ((z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)) *
              mplTailSum (Fin.tail z) ![s 1 + (δ₁ : ℂ) - 1] M 2) +
            z 1 ^ 2 * (z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)) -
            (z 0 * z 1) ^ M / (M - 1 : ℂ) ^ (s 0 + s 1 + (δ₀ : ℂ) + (δ₁ : ℂ) - 2)) := by
      intro M hM3 s
      let pre : ℂ := z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)
      have hMne : ((M : ℂ) - 1) ≠ 0 := by
        rw [show (M : ℂ) - 1 = ((M - 1 : ℕ) : ℂ) by rw [Nat.cast_sub (by omega), Nat.cast_one]]
        exact Nat.cast_ne_zero.mpr (by omega)
      have hcomb_eq : pre * (z 1 ^ M / (M - 1 : ℂ) ^ (s 1 + (δ₁ : ℂ) - 1)) =
          (z 0 * z 1) ^ M / (M - 1 : ℂ) ^ (s 0 + s 1 + (δ₀ : ℂ) + (δ₁ : ℂ) - 2) := by
        dsimp only [pre]; rw [div_mul_div_comm, ← mul_pow, ← Complex.cpow_add _ _ hMne]
        congr 2; ring
      have hhs := (hasSum_trans_tail_gen_finOne (Fin.tail z) (Fin.tail s) le_rfl hM3).mul_left pre
      have hsum_eq : pre * (((Fin.tail z) 0 - 1) *
            mplTailSum (Fin.tail z) ![(Fin.tail s) 0 + (deltaInd ((Fin.tail z) 0) : ℂ) - 1] M 2 +
          (Fin.tail z) 0 ^ 2 / ((2 : ℕ) - 1 : ℂ) ^
            ((Fin.tail s) 0 + (deltaInd ((Fin.tail z) 0) : ℂ) - 1) -
          (Fin.tail z) 0 ^ M / (M - 1 : ℂ) ^
            ((Fin.tail s) 0 + (deltaInd ((Fin.tail z) 0) : ℂ) - 1)) =
          (z 1 - 1) * (pre * mplTailSum (Fin.tail z) ![s 1 + (δ₁ : ℂ) - 1] M 2) + z 1 ^ 2 * pre -
            (z 0 * z 1) ^ M / (M - 1 : ℂ) ^ (s 0 + s 1 + (δ₀ : ℂ) + (δ₁ : ℂ) - 2) := by
        rw [show deltaInd ((Fin.tail z) 0) = δ₁ from rfl, show (Fin.tail z) 0 = z 1 from rfl,
          show (Fin.tail s) 0 = s 1 from rfl,
          show ((2 : ℕ) - 1 : ℂ) ^ (s 1 + (δ₁ : ℂ) - 1) = 1 by norm_num, div_one,
          mul_sub, hcomb_eq]; ring
      rw [hsum_eq] at hhs
      exact hhs.congr_fun fun k ↦ by
        simp only [show deltaInd ((Fin.tail z) 0) = δ₁ from rfl,
          show (Fin.tail s) 0 = s 1 from rfl]; ring
    let B₁ : ℝ := C_ser + (‖a 1‖ + ρ₁ + 2) * (2 : ℝ) ^ ε
    refine finish_cor_lem_cases hρ₁ hε (by positivity : 0 ≤ B₁) (fun hz1 M hM s hs ↦ ?_)
      (fun hz1 M hM s hs ↦ ?_)
    · have hs1_norm := norm_le_of_mem_closedPolydisc hs 1
      have hpre_le := norm_div_sub_one_cpow_le (hz 0) hM hε.le (hs0_eps s hs)
      rcases eq_or_lt_of_le hM with rfl | hM3
      · rw [mplPartialSum_finOne_two', norm_mul, norm_mul, show (Fin.tail z) 0 = z 1 from rfl,
          hz1, norm_one, mul_one]
        have hs1_le : ‖s 1 - 1‖ ≤ ‖a 1‖ + ρ₁ + 2 :=
          (norm_sub_le (s 1) 1).trans (by rw [norm_one]; linarith)
        exact ((mul_le_mul hs1_le hpre_le (norm_nonneg _) (by positivity)).trans_eq
          (mul_assoc _ _ _).symm).trans
          (mul_le_mul_of_nonneg_right (by dsimp [B₁]; linarith) (by positivity))
      · have hδ1_zero : δ₁ = 0 := by simp [δ₁, hz1]
        have hz1_sub : z 1 - 1 = 0 := sub_eq_zero.mpr hz1
        have hz1_sq : z 1 ^ 2 = 1 := by rw [hz1, one_pow]
        let pre : ℂ := z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)
        let comb : ℂ := (z 0 * z 1) ^ M / (M - 1 : ℂ) ^ (s 0 + s 1 + (δ₀ : ℂ) + (δ₁ : ℂ) - 2)
        obtain ⟨d, _, hd_sum, hd_tsum, hd_le⟩ := hser M hM s (hsub₀ hs)
        have htail_norm := ((norm_hasSum_tail_le (hhasSum_finOne hM3 s) δ₁ hd_sum fun j ↦ by
          simpa only [hcons_eq s] using hd_le j).2 hδ1_zero).trans
          (hd_tsum.trans (mul_le_mul_of_nonneg_left (hrpow_mono (by omega)) hC_ser))
        have hf0 : ((ascPochhammer ℂ 1).eval (s 1 + (δ₁ : ℂ) - 1) / ((1 : ℕ).factorial : ℂ)) *
            (pre * mplTailSum (Fin.tail z) ![s 1 + (δ₁ : ℂ) + (0 : ℕ)] M 2) =
            (s 1 - 1) * (pre * mplTailSum (Fin.tail z) (Fin.tail s) M 2) := by
          have hts : ![s 1] = Fin.tail s := by ext i; fin_cases i; rfl
          simp [hδ1_zero, ascPochhammer_one, hts]
        have hpart_eq : mplPartialSum (Fin.tail z) (Fin.tail s) M =
            mplTailSum (Fin.tail z) (Fin.tail s) M 2 + 1 := by
          rw [← mplPartialSum_sub_eq_mplTailSum le_rfl (by omega) hM,
            mplPartialSum_finOne_two', show (Fin.tail z) 0 = 1 from hz1]; ring
        change ‖_ - ((ascPochhammer ℂ 1).eval (s 1 + (δ₁ : ℂ) - 1) / ((1 : ℕ).factorial : ℂ)) *
          (pre * mplTailSum (Fin.tail z) ![s 1 + (δ₁ : ℂ) + (0 : ℕ)] M 2)‖ ≤ _ at htail_norm
        rw [hz1_sub, hz1_sq, zero_mul, zero_add, one_mul, hf0] at htail_norm
        have hcomb_le := norm_div_sub_one_cpow_le hz01 hM hε.le (hs01_ge s hs)
        have hs1_pre : ‖s 1 * pre‖ ≤ (‖a 1‖ + ρ₁) * ((2 : ℝ) ^ ε * (M : ℝ) ^ (-ε)) := by
          rw [norm_mul]; exact mul_le_mul hs1_norm hpre_le (norm_nonneg _) (by positivity)
        have htarget_eq : (s 1 - 1) * (pre * mplPartialSum (Fin.tail z) (Fin.tail s) M) =
            s 1 * pre - comb -
              (pre - comb - (s 1 - 1) * (pre * mplTailSum (Fin.tail z) (Fin.tail s) M 2)) := by
          rw [hpart_eq]; ring
        change ‖(s 1 - 1) * (pre * mplPartialSum (Fin.tail z) (Fin.tail s) M)‖ ≤ _
        rw [htarget_eq]; refine (norm_sub_sub_le _ _ _).trans ?_
        have hpos_m : 0 ≤ (2 : ℝ) ^ ε * (M : ℝ) ^ (-ε) := by positivity
        dsimp only [B₁, pre, comb] at hs1_pre htail_norm ⊢; linarith
    · have hpre_le := norm_div_sub_one_cpow_le (hz 0) hM hε.le (hs0_eps s hs)
      rcases eq_or_lt_of_le hM with rfl | hM3
      · rw [mplPartialSum_finOne_two', norm_mul, norm_mul, show (Fin.tail z) 0 = z 1 from rfl]
        have hz1_le2 : ‖z 1 - 1‖ ≤ ‖a 1‖ + ρ₁ + 2 :=
          (norm_sub_le (z 1) 1).trans (by rw [norm_one]; linarith [norm_nonneg (a 1), hz 1])
        have hprod := mul_le_of_le_one_right
          (norm_nonneg (z 0 ^ 2 / ((2 : ℕ) - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1))) (hz 1)
        exact ((mul_le_mul hz1_le2 (hprod.trans hpre_le) (by positivity) (by positivity)).trans_eq
          (mul_assoc _ _ _).symm).trans
          (mul_le_mul_of_nonneg_right (by dsimp [B₁]; linarith) (by positivity))
      · have hδ1_one : δ₁ = 1 := deltaInd_of_ne_one hz1
        let pre : ℂ := z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)
        let comb : ℂ := (z 0 * z 1) ^ M / (M - 1 : ℂ) ^ (s 0 + s 1 + (δ₀ : ℂ) + (δ₁ : ℂ) - 2)
        obtain ⟨d, _, hd_sum, hd_tsum, hd_le⟩ := hser M hM s (hsub₀ hs)
        have htail_norm := ((norm_hasSum_tail_le (hhasSum_finOne hM3 s) δ₁ hd_sum fun j ↦ by
          simpa only [hcons_eq s] using hd_le j).1 hδ1_one).trans
          (hd_tsum.trans (mul_le_mul_of_nonneg_left (hrpow_mono (by omega)) hC_ser))
        have hts : ![s 1 + (δ₁ : ℂ) - 1] = Fin.tail s := by
          ext i; fin_cases i; simp [hδ1_one]; rfl
        rw [hts] at htail_norm
        have hpart_eq : mplPartialSum (Fin.tail z) (Fin.tail s) M =
            mplTailSum (Fin.tail z) (Fin.tail s) M 2 + z 1 := by
          rw [← mplPartialSum_sub_eq_mplTailSum le_rfl (by omega) hM, mplPartialSum_finOne_two']
          simp [Fin.tail]
        have hcomb_le := norm_div_sub_one_cpow_le hz01 hM hε.le (hs01_ge s hs)
        have hz1_pre : ‖z 1 * pre‖ ≤ (2 : ℝ) ^ ε * (M : ℝ) ^ (-ε) := by
          rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hz 1)).trans hpre_le
        have htarget_eq : (z 1 - 1) * (pre * mplPartialSum (Fin.tail z) (Fin.tail s) M) =
            ((z 1 - 1) * (pre * mplTailSum (Fin.tail z) (Fin.tail s) M 2) +
              z 1 ^ 2 * pre - comb) - z 1 * pre + comb := by rw [hpart_eq]; ring
        change ‖(z 1 - 1) * (pre * mplPartialSum (Fin.tail z) (Fin.tail s) M)‖ ≤ _
        rw [htarget_eq]; refine (norm_sub_add_le _ _ _).trans ?_
        have hpos_m : 0 ≤ (‖a 1‖ + ρ₁) * ((2 : ℝ) ^ ε * (M : ℝ) ^ (-ε)) := by positivity
        dsimp only [B₁, pre, comb] at hz1_pre htail_norm ⊢; linarith
  | r + 1, z, a, hz, ha => by
    let δ₀ := deltaInd (z 0); let δ₁ := deltaInd (z 1); let δ₀₁ := deltaInd (z 0 * z 1)
    let z₁ : Fin (r + 2) → ℂ :=
      Fin.cons (z 0) (Fin.cons (z 1 * z 2) (Fin.tail (Fin.tail (Fin.tail z))) : Fin (r + 1) → ℂ)
    let s₁ : (Fin (r + 3) → ℂ) → Fin (r + 2) → ℂ := fun s ↦
      Fin.cons (s 0) (Fin.cons (s 1 + s 2 + (δ₁ : ℂ) - 1)
        (Fin.tail (Fin.tail (Fin.tail s))) : Fin (r + 1) → ℂ)
    let z₂ : Fin (r + 2) → ℂ := Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z))
    let s₂ : (Fin (r + 3) → ℂ) → Fin (r + 2) → ℂ := fun s ↦
      Fin.cons (s 0 + s 1 + (δ₀ : ℂ) + (δ₁ : ℂ) - 1 - (δ₀₁ : ℂ)) (Fin.tail (Fin.tail s))
    have hz01 : ‖z 0 * z 1‖ ≤ 1 := norm_mul_le_one (hz 0) (hz 1)
    have hz12 : ‖z 1 * z 2‖ ≤ 1 := norm_mul_le_one (hz 1) (hz 2)
    have hz₁ : ∀ i, ‖z₁ i‖ ≤ 1 := fun i ↦ by
      cases i using Fin.cases with
      | zero => exact hz 0
      | succ j => cases j using Fin.cases with
        | zero => exact hz12
        | succ k => exact hz k.succ.succ.succ
    have hz₂ : ∀ i, ‖z₂ i‖ ≤ 1 := fun i ↦ by
      cases i using Fin.cases with
      | zero => exact hz01
      | succ j => exact hz j.succ.succ
    obtain ⟨ρ_ih1, ε₁, C₁, hρ_ih1, hε₁, hC₁, hIH₁⟩ :=
      cor_lem_aux r hz₁ (cor_lem_red1_mem_domainUz ha)
    obtain ⟨ρ_ih2, ε₂, C₂, hρ_ih2, hε₂, hC₂, hIH₂⟩ :=
      cor_lem_aux r hz₂ (cor_lem_red2_mem_domainUz ha)
    obtain ⟨ρ₀, ε₀, C_ser, hρ₀, hε₀, hC_ser, hs0_ge, hser⟩ := cor_lem_tail_series_bound hz ha
    let R₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty ρ_ih1
    let R₂ : ℝ := Finset.univ.inf' Finset.univ_nonempty ρ_ih2
    have hR₁ : 0 < R₁ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hρ_ih1 i
    have hR₂ : 0 < R₂ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hρ_ih2 i
    let ρ' : ℝ := min ρ₀ (min (R₁ / 2) (R₂ / 2))
    let ε : ℝ := min ε₀ (min ε₁ ε₂)
    have hρ' : 0 < ρ' := lt_min hρ₀ (lt_min (by positivity) (by positivity))
    have hε : 0 < ε := lt_min hε₀ (lt_min hε₁ hε₂)
    have hsub₀ : closedPolydisc a (fun _ ↦ ρ') ⊆ closedPolydisc a (fun _ ↦ ρ₀) := fun s hs ↦
      mem_closedPolydisc_iff.mpr fun i ↦ ((mem_closedPolydisc_iff.mp hs) i).trans (min_le_left _ _)
    have hs₁_mem : ∀ s ∈ closedPolydisc a (fun _ ↦ ρ'), s₁ s ∈ closedPolydisc (s₁ a) ρ_ih1 := by
      intro s hs
      have hρ'_le : ρ' ≤ R₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      refine mem_closedPolydisc_iff.mpr fun j ↦ ?_
      have hj : R₁ ≤ ρ_ih1 j := Finset.inf'_le _ (Finset.mem_univ j)
      cases j using Fin.cases with
      | zero => exact ((mem_closedPolydisc_iff.mp hs) 0).trans (by linarith)
      | succ k => cases k using Fin.cases with
        | zero =>
          have hd1 := (mem_closedPolydisc_iff.mp hs) 1; have hd2 := (mem_closedPolydisc_iff.mp hs) 2
          rw [dist_eq_norm] at hd1 hd2 ⊢; simp only [s₁, Fin.cons_succ, Fin.cons_zero]
          rw [show (s 1 + s 2 + (δ₁ : ℂ) - 1) - (a 1 + a 2 + (δ₁ : ℂ) - 1) =
            (s 1 - a 1) + (s 2 - a 2) by ring]
          exact (norm_add_le _ _).trans (by linarith)
        | succ l => exact ((mem_closedPolydisc_iff.mp hs) l.succ.succ.succ).trans (by linarith)
    have hs₂_mem : ∀ s ∈ closedPolydisc a (fun _ ↦ ρ'), s₂ s ∈ closedPolydisc (s₂ a) ρ_ih2 := by
      intro s hs
      have hρ'_le : ρ' ≤ R₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      refine mem_closedPolydisc_iff.mpr fun j ↦ ?_
      have hj : R₂ ≤ ρ_ih2 j := Finset.inf'_le _ (Finset.mem_univ j)
      cases j using Fin.cases with
      | zero =>
        have hd0 := (mem_closedPolydisc_iff.mp hs) 0; have hd1 := (mem_closedPolydisc_iff.mp hs) 1
        rw [dist_eq_norm] at hd0 hd1 ⊢; simp only [s₂, Fin.cons_zero]
        rw [show (s 0 + s 1 + (δ₀ : ℂ) + (δ₁ : ℂ) - 1 - (δ₀₁ : ℂ)) -
          (a 0 + a 1 + (δ₀ : ℂ) + (δ₁ : ℂ) - 1 - (δ₀₁ : ℂ)) = (s 0 - a 0) + (s 1 - a 1) by ring]
        exact (norm_add_le _ _).trans (by linarith)
      | succ k => exact ((mem_closedPolydisc_iff.mp hs) k.succ.succ).trans (by linarith)
    let B₂ : ℝ := 2 + ‖a 0‖ + ‖a 1‖ + 2 * ρ'
    have hB₂ : 0 ≤ B₂ := by positivity
    have hB₂_bound : ∀ s ∈ closedPolydisc a (fun _ ↦ ρ'),
        -(s 0 + s 1 + (δ₀ : ℂ) + (δ₁ : ℂ) - 2).re ≤ B₂ := fun s hs ↦ by
      have hn0 := norm_le_of_mem_closedPolydisc hs 0; have hn1 := norm_le_of_mem_closedPolydisc hs 1
      have hr0 := (abs_le.mp (Complex.abs_re_le_norm (s 0))).1
      have hr1 := (abs_le.mp (Complex.abs_re_le_norm (s 1))).1
      have hδ0_nn : (0 : ℝ) ≤ (δ₀ : ℝ) := Nat.cast_nonneg _
      have hδ1_nn : (0 : ℝ) ≤ (δ₁ : ℝ) := Nat.cast_nonneg _
      simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re]; norm_num
      dsimp [B₂]; linarith
    have hterm1_bound : ∀ {M : ℕ}, 3 ≤ M → ∀ s ∈ closedPolydisc a (fun _ ↦ ρ'),
        ‖(z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)) *
          (z 1 * mplPartialSum (Fin.tail z₁) (Fin.tail (s₁ s)) (M - 1))‖ ≤
          (C₁ * (2 : ℝ) ^ ε) * (M : ℝ) ^ (-ε) := by
      intro M hM3 s hs
      have hs0_pos : -(s 0 + (δ₀ : ℂ) - 1).re ≤ 0 := by
        have h := hs0_ge s (hsub₀ hs)
        simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]; linarith
      rw [← mul_assoc, mul_comm _ (z 1), mul_assoc, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hz 1)).trans ?_
      have hsh := norm_shift_pred_cpow_le (hz 0) hM3 (B := 0) le_rfl hs0_pos
        (mplPartialSum (Fin.tail z₁) (Fin.tail (s₁ s)) (M - 1))
      rw [Real.rpow_zero, one_mul] at hsh
      have hsup := (norm_le_supNorm_closedPolydisc
        (differentiable_prefactor_mul_partialSum z₁ (M := M - 1) (by omega)).continuous
        (hs₁_mem s hs)).trans (hIH₁ (M - 1) (by omega))
      exact hsh.trans (hsup.trans ((mul_le_mul_of_nonneg_left
        (rpow_pred_neg_le (by omega) hε.le ((min_le_right _ _).trans (min_le_left _ _))) hC₁).trans
        (by ring_nf; exact le_rfl)))
    have hterm4_bound : ∀ {M : ℕ}, 3 ≤ M → ∀ s ∈ closedPolydisc a (fun _ ↦ ρ'),
        ‖((z 0 * z 1) ^ M / (M - 1 : ℂ) ^ (s 0 + s 1 + (δ₀ : ℂ) + (δ₁ : ℂ) - 2)) *
          mplPartialSum (Fin.tail (Fin.tail z)) (Fin.tail (Fin.tail s)) (M - 1)‖ ≤
          ((2 : ℝ) ^ B₂ * C₂ * (2 : ℝ) ^ ε) * (M : ℝ) ^ (-ε) := by
      intro M hM3 s hs
      have hsh := norm_shift_pred_cpow_le hz01 hM3 hB₂ (hB₂_bound s hs)
        (mplPartialSum (Fin.tail (Fin.tail z)) (Fin.tail (Fin.tail s)) (M - 1))
      have hexp2 : (s₂ s) 0 + (deltaInd (z₂ 0) : ℂ) - 1 =
          s 0 + s 1 + (δ₀ : ℂ) + (δ₁ : ℂ) - 2 := by simp only [s₂, z₂, Fin.cons_zero, δ₀₁]; ring
      have hsup := (norm_le_supNorm_closedPolydisc
        (differentiable_prefactor_mul_partialSum z₂ (M := M - 1) (by omega)).continuous
        (hs₂_mem s hs)).trans (hIH₂ (M - 1) (by omega))
      rw [hexp2] at hsup; dsimp only [z₂, s₂, Fin.cons_zero, Fin.tail_cons] at hsup
      exact hsh.trans (((mul_le_mul_of_nonneg_left hsup (by positivity)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (rpow_pred_neg_le (by omega) hε.le ((min_le_right _ _).trans (min_le_right _ _))) hC₂)
          (by positivity))).trans_eq (by ring))
    let B_step : ℝ := C_ser + (C₁ + (2 : ℝ) ^ B₂ * C₂) * (2 : ℝ) ^ ε
    have hrpow_mono : ∀ {M : ℕ}, 1 ≤ M → (M : ℝ) ^ (-ε₀) ≤ (M : ℝ) ^ (-ε) := fun hM1 ↦
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) (neg_le_neg (min_le_left _ _))
    have htail_eq_part : ∀ (w : Fin (r + 2) → ℂ) {M : ℕ}, 2 ≤ M →
        mplTailSum (Fin.tail z) w M 2 = mplPartialSum (Fin.tail z) w M := fun w {M} hM ↦ by
      rw [← mplPartialSum_sub_eq_mplTailSum (by omega) (by omega) hM,
        mplPartialSum_eq_zero_of_le (N := 2) (by omega) (by omega), sub_zero]
    have hhasSum_step : ∀ {M : ℕ}, 2 < M → ∀ s : Fin (r + 3) → ℂ,
        HasSum
          (fun k : ℕ ↦ ((ascPochhammer ℂ (k + 1)).eval (s 1 + (δ₁ : ℂ) - 1) /
            ((k + 1).factorial : ℂ)) *
            ((z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)) *
              mplTailSum (Fin.tail z)
                (Fin.cons (s 1 + (δ₁ : ℂ) + k) (Fin.tail (Fin.tail s))) M 2))
          ((z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)) *
            (z 1 * mplPartialSum (Fin.tail z₁) (Fin.tail (s₁ s)) (M - 1)) +
            (z 1 - 1) * ((z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)) *
              mplPartialSum (Fin.tail z)
                (Fin.cons (s 1 + (δ₁ : ℂ) - 1) (Fin.tail (Fin.tail s))) M) -
            ((z 0 * z 1) ^ M / (M - 1 : ℂ) ^ (s 0 + s 1 + (δ₀ : ℂ) + (δ₁ : ℂ) - 2)) *
              mplPartialSum (Fin.tail (Fin.tail z)) (Fin.tail (Fin.tail s)) (M - 1)) := by
      intro M hM3 s
      let pre : ℂ := z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)
      have hMne : ((M : ℂ) - 1) ≠ 0 := by
        rw [show (M : ℂ) - 1 = ((M - 1 : ℕ) : ℂ) by rw [Nat.cast_sub (by omega), Nat.cast_one]]
        exact Nat.cast_ne_zero.mpr (by omega)
      have hhs := (hasSum_trans_tail_gen_succ (Fin.tail z) (Fin.tail s) le_rfl hM3).mul_left pre
      have hlhs : pre * ((Fin.tail z) 0 *
            mplTailSum (Fin.cons ((Fin.tail z) 0 * (Fin.tail z) 1)
                (Fin.tail (Fin.tail (Fin.tail z))))
              (Fin.cons ((Fin.tail s) 0 + (Fin.tail s) 1 + (deltaInd ((Fin.tail z) 0) : ℂ) - 1)
                (Fin.tail (Fin.tail (Fin.tail s)))) (M - 1) 2 +
            ((Fin.tail z) 0 - 1) *
              mplTailSum (Fin.tail z)
                (Fin.cons ((Fin.tail s) 0 + (deltaInd ((Fin.tail z) 0) : ℂ) - 1)
                  (Fin.tail (Fin.tail s))) M 2 +
            ((Fin.tail z) 0 ^ 2 / ((2 : ℕ) - 1 : ℂ) ^
              ((Fin.tail s) 0 + (deltaInd ((Fin.tail z) 0) : ℂ) - 1)) *
              mplPartialSum (Fin.tail (Fin.tail z)) (Fin.tail (Fin.tail s)) 2 -
            ((Fin.tail z) 0 ^ M / (M - 1 : ℂ) ^
              ((Fin.tail s) 0 + (deltaInd ((Fin.tail z) 0) : ℂ) - 1)) *
              mplPartialSum (Fin.tail (Fin.tail z)) (Fin.tail (Fin.tail s)) (M - 1)) =
          pre * (z 1 * mplPartialSum (Fin.tail z₁) (Fin.tail (s₁ s)) (M - 1)) +
            (z 1 - 1) * (pre * mplPartialSum (Fin.tail z)
              (Fin.cons (s 1 + (δ₁ : ℂ) - 1) (Fin.tail (Fin.tail s))) M) -
            ((z 0 * z 1) ^ M / (M - 1 : ℂ) ^ (s 0 + s 1 + (δ₀ : ℂ) + (δ₁ : ℂ) - 2)) *
              mplPartialSum (Fin.tail (Fin.tail z)) (Fin.tail (Fin.tail s)) (M - 1) := by
        rw [show deltaInd ((Fin.tail z) 0) = δ₁ from rfl]
        have hcancel := mplPartialSum_two_cancel' (Fin.tail z) ((Fin.tail s) 0 + (δ₁ : ℂ) - 1)
          (Fin.cons ((Fin.tail s) 0 + (Fin.tail s) 1 + (δ₁ : ℂ) - 1)
            (Fin.tail (Fin.tail (Fin.tail s)))) (Fin.tail (Fin.tail s))
        rw [← mplPartialSum_sub_eq_mplTailSum (by omega) (by omega) (by omega : 2 ≤ M - 1),
          htail_eq_part _ (by omega : 2 ≤ M), mul_sub ((Fin.tail z) 0), hcancel]
        have hcomb_prod : pre * (((Fin.tail z) 0 ^ M / (M - 1 : ℂ) ^
              ((Fin.tail s) 0 + (δ₁ : ℂ) - 1)) *
              mplPartialSum (Fin.tail (Fin.tail z)) (Fin.tail (Fin.tail s)) (M - 1)) =
            ((z 0 * z 1) ^ M / (M - 1 : ℂ) ^ (s 0 + s 1 + (δ₀ : ℂ) + (δ₁ : ℂ) - 2)) *
              mplPartialSum (Fin.tail (Fin.tail z)) (Fin.tail (Fin.tail s)) (M - 1) := by
          dsimp only [pre]
          rw [← mul_assoc, show (Fin.tail z) 0 = z 1 from rfl, show (Fin.tail s) 0 = s 1 from rfl,
            div_mul_div_comm, ← mul_pow, ← Complex.cpow_add _ _ hMne]
          congr 2; congr 1; ring
        rw [show Fin.cons ((Fin.tail z) 0 * (Fin.tail z) 1) (Fin.tail (Fin.tail (Fin.tail z))) =
            Fin.tail z₁ from rfl,
          show Fin.cons ((Fin.tail s) 0 + (Fin.tail s) 1 + (δ₁ : ℂ) - 1)
            (Fin.tail (Fin.tail (Fin.tail s))) = Fin.tail (s₁ s) from rfl,
          mul_sub, hcomb_prod, show (Fin.tail z) 0 = z 1 from rfl,
          show (Fin.tail s) 0 = s 1 from rfl]; ring
      rw [hlhs] at hhs
      exact hhs.congr_fun fun k ↦ by
        simp only [show deltaInd ((Fin.tail z) 0) = δ₁ from rfl,
          show (Fin.tail s) 0 = s 1 from rfl]; ring
    refine finish_cor_lem_cases hρ' hε (by positivity : 0 ≤ B_step) (fun hz1 M hM s hs ↦ ?_)
      (fun hz1 M hM s hs ↦ ?_)
    · rcases eq_or_lt_of_le hM with rfl | hM3
      · rw [mplPartialSum_eq_zero_of_le (N := 2) (by omega) (by omega), mul_zero, mul_zero,
          norm_zero]; positivity
      · have hδ1_zero : δ₁ = 0 := by simp [δ₁, hz1]
        have hz1_sub : z 1 - 1 = 0 := sub_eq_zero.mpr hz1
        let pre : ℂ := z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)
        obtain ⟨d, _, hd_sum, hd_tsum, hd_le⟩ := hser M hM s (hsub₀ hs)
        have htail_norm := ((norm_hasSum_tail_le (hhasSum_step hM3 s) δ₁ hd_sum hd_le).2
          hδ1_zero).trans (hd_tsum.trans (mul_le_mul_of_nonneg_left (hrpow_mono (by omega)) hC_ser))
        have hf0 : ((ascPochhammer ℂ 1).eval (s 1 + (δ₁ : ℂ) - 1) / ((1 : ℕ).factorial : ℂ)) *
            (pre * mplTailSum (Fin.tail z) (Fin.cons (s 1 + (δ₁ : ℂ) + (0 : ℕ))
              (Fin.tail (Fin.tail s))) M 2) =
            (s 1 - 1) * (pre * mplPartialSum (Fin.tail z) (Fin.tail s) M) := by
          have hcons_ts : Fin.cons (s 1) (Fin.tail (Fin.tail s)) = Fin.tail s :=
            Fin.cons_self_tail (Fin.tail s)
          simp [hδ1_zero, ascPochhammer_one, hcons_ts, htail_eq_part _ hM]
        change ‖_ - ((ascPochhammer ℂ 1).eval (s 1 + (δ₁ : ℂ) - 1) / ((1 : ℕ).factorial : ℂ)) *
          (pre * mplTailSum (Fin.tail z) (Fin.cons (s 1 + (δ₁ : ℂ) + (0 : ℕ))
            (Fin.tail (Fin.tail s))) M 2)‖ ≤ _ at htail_norm
        rw [hz1_sub, zero_mul, add_zero, hf0] at htail_norm
        have h1 := hterm1_bound hM3 s hs; have h4 := hterm4_bound hM3 s hs
        have htarget : (s 1 - 1) * (pre * mplPartialSum (Fin.tail z) (Fin.tail s) M) =
            pre * (z 1 * mplPartialSum (Fin.tail z₁) (Fin.tail (s₁ s)) (M - 1)) -
            ((z 0 * z 1) ^ M / (M - 1 : ℂ) ^ (s 0 + s 1 + (δ₀ : ℂ) + (δ₁ : ℂ) - 2)) *
              mplPartialSum (Fin.tail (Fin.tail z)) (Fin.tail (Fin.tail s)) (M - 1) -
            (pre * (z 1 * mplPartialSum (Fin.tail z₁) (Fin.tail (s₁ s)) (M - 1)) -
              ((z 0 * z 1) ^ M / (M - 1 : ℂ) ^ (s 0 + s 1 + (δ₀ : ℂ) + (δ₁ : ℂ) - 2)) *
                mplPartialSum (Fin.tail (Fin.tail z)) (Fin.tail (Fin.tail s)) (M - 1) -
              (s 1 - 1) * (pre * mplPartialSum (Fin.tail z) (Fin.tail s) M)) := by ring
        change ‖(s 1 - 1) * (pre * mplPartialSum (Fin.tail z) (Fin.tail s) M)‖ ≤ _
        rw [htarget]; refine (norm_sub_sub_le _ _ _).trans ?_
        dsimp only [B_step, pre] at h1 htail_norm ⊢; linarith
    · rcases eq_or_lt_of_le hM with rfl | hM3
      · rw [mplPartialSum_eq_zero_of_le (N := 2) (by omega) (by omega), mul_zero, mul_zero,
          norm_zero]; positivity
      · have hδ1_one : δ₁ = 1 := deltaInd_of_ne_one hz1
        let pre : ℂ := z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)
        obtain ⟨d, _, hd_sum, hd_tsum, hd_le⟩ := hser M hM s (hsub₀ hs)
        have htail_norm := ((norm_hasSum_tail_le (hhasSum_step hM3 s) δ₁ hd_sum hd_le).1
          hδ1_one).trans (hd_tsum.trans (mul_le_mul_of_nonneg_left (hrpow_mono (by omega)) hC_ser))
        have hcons_ts : Fin.cons (s 1 + (δ₁ : ℂ) - 1) (Fin.tail (Fin.tail s)) = Fin.tail s := by
          rw [hδ1_one]; simp only [Nat.cast_one, add_sub_cancel_right]
          exact Fin.cons_self_tail (Fin.tail s)
        rw [hcons_ts] at htail_norm
        have h1 := hterm1_bound hM3 s hs; have h4 := hterm4_bound hM3 s hs
        have htarget : (z 1 - 1) * (pre * mplPartialSum (Fin.tail z) (Fin.tail s) M) =
            (pre * (z 1 * mplPartialSum (Fin.tail z₁) (Fin.tail (s₁ s)) (M - 1)) +
              (z 1 - 1) * (pre * mplPartialSum (Fin.tail z) (Fin.tail s) M) -
              ((z 0 * z 1) ^ M / (M - 1 : ℂ) ^ (s 0 + s 1 + (δ₀ : ℂ) + (δ₁ : ℂ) - 2)) *
                mplPartialSum (Fin.tail (Fin.tail z)) (Fin.tail (Fin.tail s)) (M - 1)) -
            pre * (z 1 * mplPartialSum (Fin.tail z₁) (Fin.tail (s₁ s)) (M - 1)) +
            ((z 0 * z 1) ^ M / (M - 1 : ℂ) ^ (s 0 + s 1 + (δ₀ : ℂ) + (δ₁ : ℂ) - 2)) *
              mplPartialSum (Fin.tail (Fin.tail z)) (Fin.tail (Fin.tail s)) (M - 1) := by ring
        change ‖(z 1 - 1) * (pre * mplPartialSum (Fin.tail z) (Fin.tail s) M)‖ ≤ _
        rw [htarget]; refine (norm_sub_add_le _ _ _).trans ?_
        dsimp only [B_step, pre] at h1 htail_norm ⊢; linarith

/-- Uniform $O(M^{-\epsilon})$ decay on a closed polydisc around any
$\mathbf{a} \in U_r(\mathbf{z})$ for the boundary term in the partial-tail translation identity
(`\label{cor-lem}`, `r ≥ 2`). -/
theorem cor_lem {r : ℕ} {z a : Fin (r + 2) → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) (ha : a ∈ domainUz z) :
    ∃ (ρ : Fin (r + 2) → ℝ) (ε C : ℝ),
      (∀ i, 0 < ρ i) ∧ 0 < ε ∧ 0 ≤ C ∧
        (∀ M : ℕ, 2 ≤ M →
          supNorm
            (fun s : Fin (r + 2) → ℂ ↦
              (z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (deltaInd (z 0) : ℂ) - 1)) *
                mplPartialSum (Fin.tail z) (Fin.tail s) M)
            (closedPolydisc a ρ) ≤ C * (M : ℝ) ^ (-ε)) ∧
        (fun M : ℕ ↦
          supNorm
            (fun s : Fin (r + 2) → ℂ ↦
              (z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (deltaInd (z 0) : ℂ) - 1)) *
                mplPartialSum (Fin.tail z) (Fin.tail s) M)
            (closedPolydisc a ρ)) =O[atTop] fun M : ℕ ↦ (M : ℝ) ^ (-ε) := by
  obtain ⟨ρ, ε, C, hρ, hε, hC, hbound⟩ := cor_lem_aux r hz ha
  exact ⟨ρ, ε, C, hρ, hε, hC, hbound,
    isBigO_rpow_of_forall_ge (fun _ _ ↦ supNorm_nonneg _ _) hbound⟩

/-! ### Proof of `prop_Urz` and Theorem `big-dom` -/

private lemma prop_Urz_tail_series_bound {m : ℕ} {z a : Fin (m + 1) → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ 1) (ha : a ∈ domainUz z) :
    ∃ (ρ_t : Fin (m + 1) → ℝ) (ε_t C_t : ℝ),
      (∀ i, 0 < ρ_t i) ∧ 0 < ε_t ∧ 0 ≤ C_t ∧
        ∀ M N : ℕ, 2 ≤ N → ∀ s ∈ closedPolydisc a ρ_t,
          ∃ d : ℕ → ℝ, Summable d ∧ (∑' j, d j) ≤ C_t * (N : ℝ) ^ (-ε_t) ∧
            ∀ j : ℕ,
              ‖((ascPochhammer ℂ ((1 - deltaInd (z 0) + j) + 1)).eval
                  (s 0 + (deltaInd (z 0) : ℂ) - 1) /
                  (((1 - deltaInd (z 0) + j) + 1).factorial : ℂ)) *
                mplTailSum z
                  (Fin.cons (s 0 + (deltaInd (z 0) : ℂ) + ((1 - deltaInd (z 0) + j : ℕ) : ℂ))
                    (Fin.tail s)) M N‖ ≤ d j := by
  let δ₀ := deltaInd (z 0)
  let b : Fin (m + 1) → ℂ := Fin.cons (a 0 + (δ₀ : ℂ)) (Fin.tail a)
  have hk₀ : minShiftDomainU b ≤ 1 - δ₀ := minShiftDomainU_le <| by
    have hnat : δ₀ + (1 - δ₀) = 1 := Nat.add_sub_of_le (deltaInd_le_one (z 0))
    have hadd : b 0 + ((1 - δ₀ : ℕ) : ℂ) = a 0 + 1 := by
      simp only [b, Fin.cons_zero, add_assoc]
      exact congrArg (a 0 + ·) (by exact_mod_cast hnat)
    simpa only [b, Fin.tail_cons, hadd] using cons_add_one_mem_domainU_of_mem_domainUz ha
  obtain ⟨ρ_t, ε_t, C_t, hρ_t, hε_t, hC_t, htail⟩ := tail_normal_tailSum hz b
  refine ⟨ρ_t, ε_t, C_t, hρ_t, hε_t, hC_t, fun M N hN s hs ↦ ?_⟩
  obtain ⟨hnorm, htsum⟩ := htail M N hN
  obtain ⟨hbdd, hsum⟩ := isNormallySummableOn_iff.mp hnorm
  let inj : ℕ → {k : ℕ // minShiftDomainU b ≤ k} := fun j ↦ ⟨1 - δ₀ + j, by omega⟩
  have hinj : Function.Injective inj := fun _ _ h ↦ by injection h; omega
  let f : {k : ℕ // minShiftDomainU b ≤ k} → ℝ := fun k ↦
    supNorm
      (fun t : Fin (m + 1) → ℂ ↦
        ((ascPochhammer ℂ (k.1 + 1)).eval (t 0 - 1) / ((k.1 + 1).factorial : ℂ)) *
          mplTailSum z (Fin.cons (t 0 + k.1) (Fin.tail t)) M N)
      (closedPolydisc b ρ_t)
  let t : Fin (m + 1) → ℂ := Fin.cons (s 0 + (δ₀ : ℂ)) (Fin.tail s)
  have ht_mem : t ∈ closedPolydisc b ρ_t := mem_closedPolydisc_iff.mpr fun i ↦ by
    cases i using Fin.cases with
    | zero => simpa [t, b, dist_add_right] using (mem_closedPolydisc_iff.mp hs) 0
    | succ k => simpa [t, b, Fin.tail] using (mem_closedPolydisc_iff.mp hs) k.succ
  refine ⟨f ∘ inj, hsum.comp_injective hinj,
    (tsum_comp_le_tsum_of_inj hsum (fun _ ↦ supNorm_nonneg _ _) hinj).trans htsum, fun j ↦ ?_⟩
  simpa only [Function.comp_apply, inj, t, Fin.cons_zero, Fin.tail_cons] using
    norm_le_supNorm (hbdd (inj j)) ht_mem

private lemma finish_prop_Urz_cases {m : ℕ} {z a : Fin (m + 1) → ℂ} {ρ₀ η₀ ε B : ℝ}
    (hρ₀ : 0 < ρ₀) (hη₀ : 0 < η₀) (hρ₀_le : ρ₀ ≤ η₀ / 4)
    (hη₀_eq : η₀ = (a 0).re + (deltaInd (z 0) : ℝ) - 1) (hε : 0 < ε) (hB : 0 ≤ B)
    (hz0_eq : z 0 = 1 → ∀ M N : ℕ, 2 ≤ N → N < M → ∀ s ∈ closedPolydisc a (fun _ ↦ ρ₀),
      ‖(s 0 - 1) * mplTailSum z s M N‖ ≤ B * (N : ℝ) ^ (-ε))
    (hz0_ne : z 0 ≠ 1 → ∀ M N : ℕ, 2 ≤ N → N < M → ∀ s ∈ closedPolydisc a (fun _ ↦ ρ₀),
      ‖(z 0 - 1) * mplTailSum z s M N‖ ≤ B * (N : ℝ) ^ (-ε)) :
    ∃ (ρ : Fin (m + 1) → ℝ) (ε' C : ℝ),
      (∀ i, 0 < ρ i) ∧ 0 < ε' ∧ 0 ≤ C ∧
        ∀ M N : ℕ, 2 ≤ N → N < M →
          supNorm (fun s ↦ mplTailSum z s M N) (closedPolydisc a ρ) ≤ C * (N : ℝ) ^ (-ε') := by
  by_cases hz0 : z 0 = 1
  · refine ⟨fun _ ↦ ρ₀, ε, (4 / η₀) * B, fun _ ↦ hρ₀, hε, by positivity,
      fun M N hN hNM ↦ supNorm_le (by positivity) fun s hs ↦ ?_⟩
    have hre0 := re_ge_of_mem_closedPolydisc hs 0
    have hδ0 : deltaInd (z 0) = 0 := by simp [hz0]
    have hge : η₀ / 4 ≤ ‖s 0 - 1‖ := by
      have habs := Complex.abs_re_le_norm (s 0 - 1)
      have hre_pos : η₀ / 4 ≤ (s 0 - 1).re := by
        rw [hδ0, Nat.cast_zero, add_zero] at hη₀_eq
        simp only [Complex.sub_re, Complex.one_re]; linarith
      exact hre_pos.trans ((le_abs_self _).trans habs)
    have hmul := hz0_eq hz0 M N hN hNM s hs
    rw [norm_mul] at hmul
    have hle : (η₀ / 4) * ‖mplTailSum z s M N‖ ≤ B * (N : ℝ) ^ (-ε) :=
      (mul_le_mul_of_nonneg_right hge (norm_nonneg _)).trans hmul
    rwa [show ((4 / η₀) * B) * (N : ℝ) ^ (-ε) = (B * (N : ℝ) ^ (-ε)) / (η₀ / 4) by field_simp,
      le_div_iff₀' (by positivity)]
  · have hz0_pos : 0 < ‖z 0 - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz0)
    refine ⟨fun _ ↦ ρ₀, ε, B / ‖z 0 - 1‖, fun _ ↦ hρ₀, hε, by positivity,
      fun M N hN hNM ↦ supNorm_le (by positivity) fun s hs ↦ ?_⟩
    have hmul := hz0_ne hz0 M N hN hNM s hs
    rw [norm_mul] at hmul
    rwa [show (B / ‖z 0 - 1‖) * (N : ℝ) ^ (-ε) = B * (N : ℝ) ^ (-ε) / ‖z 0 - 1‖ by ring,
      le_div_iff₀' hz0_pos]

private lemma prop_Urz_aux :
    ∀ (m : ℕ) {z a : Fin (m + 1) → ℂ}, (∀ i, ‖z i‖ ≤ 1) → a ∈ domainUz z →
      ∃ (ρ : Fin (m + 1) → ℝ) (ε C : ℝ),
        (∀ i, 0 < ρ i) ∧ 0 < ε ∧ 0 ≤ C ∧
          ∀ M N : ℕ, 2 ≤ N → N < M →
            supNorm (fun s ↦ mplTailSum z s M N) (closedPolydisc a ρ) ≤ C * (N : ℝ) ^ (-ε)
  | 0, z, a, hz, ha => by
    let δ₀ := deltaInd (z 0)
    obtain ⟨ρ_t, ε_t, C_t, hρ_t, hε_t, hC_t, hser⟩ := prop_Urz_tail_series_bound hz ha
    have ha0 := one_lt_re_add_deltaInd_of_mem_domainUz ha
    let η₀ : ℝ := (a 0).re + (δ₀ : ℝ) - 1
    have hη₀ : 0 < η₀ := by dsimp [η₀, δ₀]; linarith
    let ρ₀ : ℝ := min (ρ_t 0) (η₀ / 4)
    let ε : ℝ := min ε_t (η₀ / 4)
    have hρ₀ : 0 < ρ₀ := lt_min (hρ_t 0) (by positivity)
    have hε : 0 < ε := lt_min hε_t (by positivity)
    have hsub_t : closedPolydisc a (fun _ ↦ ρ₀) ⊆ closedPolydisc a ρ_t := fun s hs ↦
      mem_closedPolydisc_iff.mpr fun i ↦ by
        fin_cases i; exact ((mem_closedPolydisc_iff.mp hs) 0).trans (min_le_left _ _)
    have hs0_eps : ∀ s ∈ closedPolydisc a (fun _ ↦ ρ₀), ε ≤ (s 0 + (δ₀ : ℂ) - 1).re := fun s hs ↦ by
      have hre0 := re_ge_of_mem_closedPolydisc hs 0
      have hρ₀_le : ρ₀ ≤ η₀ / 4 := min_le_right _ _
      have hε_le : ε ≤ η₀ / 4 := min_le_right _ _
      simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
      dsimp [η₀] at hρ₀_le hε_le; linarith
    have hcons_eq : ∀ (s : Fin 1 → ℂ) (w : ℂ), Fin.cons w (Fin.tail s) = ![w] :=
      fun _ _ ↦ by ext i; fin_cases i; rfl
    have hrpow_t : ∀ {N : ℕ}, 1 ≤ N → (N : ℝ) ^ (-ε_t) ≤ (N : ℝ) ^ (-ε) := fun {N} hN1 ↦
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1 : (1 : ℝ) ≤ N)
        (neg_le_neg (min_le_left _ _))
    refine finish_prop_Urz_cases hρ₀ hη₀ (min_le_right _ _) rfl hε
      (by positivity : 0 ≤ C_t + 2 * (2 : ℝ) ^ ε) (fun hz0 M N hN hNM s hs ↦ ?_)
      (fun hz0 M N hN hNM s hs ↦ ?_)
    · have hδ0 : δ₀ = 0 := by simp [δ₀, hz0]
      have hz0_sub : z 0 - 1 = 0 := sub_eq_zero.mpr hz0
      obtain ⟨d, hd_sum, hd_tsum, hd_le⟩ := hser M N hN s (hsub_t hs)
      have htail_norm := ((norm_hasSum_tail_le (hasSum_trans_tail_gen_finOne z s hN hNM) δ₀
        hd_sum fun j ↦ by simpa only [hcons_eq s] using hd_le j).2 hδ0).trans
        (hd_tsum.trans (mul_le_mul_of_nonneg_left (hrpow_t (by omega)) hC_t))
      have hf0 : ((ascPochhammer ℂ 1).eval (s 0 + (δ₀ : ℂ) - 1) / ((1 : ℕ).factorial : ℂ)) *
          mplTailSum z ![s 0 + (δ₀ : ℂ) + (0 : ℕ)] M N = (s 0 - 1) * mplTailSum z s M N := by
        have hts : ![s 0] = s := by ext i; fin_cases i; rfl
        simp [hδ0, ascPochhammer_one, hts]
      change ‖_ - ((ascPochhammer ℂ 1).eval (s 0 + (δ₀ : ℂ) - 1) / ((1 : ℕ).factorial : ℂ)) *
        mplTailSum z ![s 0 + (δ₀ : ℂ) + (0 : ℕ)] M N‖ ≤ _ at htail_norm
      rw [show deltaInd (z 0) = δ₀ from rfl, hz0_sub, zero_mul, zero_add, hf0] at htail_norm
      have hN_le := norm_div_sub_one_cpow_le (hz 0) hN hε.le (hs0_eps s hs)
      have hM_le := (norm_div_sub_one_cpow_le (hz 0) (by omega : 2 ≤ M) hε.le
        (hs0_eps s hs)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (x := (N : ℝ)) (y := (M : ℝ)) (z := -ε)
            (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hNM.le) (by linarith))
          (by positivity))
      have htarget : (s 0 - 1) * mplTailSum z s M N =
          z 0 ^ N / (N - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1) -
          z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1) -
          (z 0 ^ N / (N - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1) -
            z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1) -
            (s 0 - 1) * mplTailSum z s M N) := by ring
      rw [htarget]
      exact (norm_sub_sub_le _ _ _).trans (by linarith)
    · have hδ0 : δ₀ = 1 := deltaInd_of_ne_one hz0
      obtain ⟨d, hd_sum, hd_tsum, hd_le⟩ := hser M N hN s (hsub_t hs)
      have htail_norm := ((norm_hasSum_tail_le (hasSum_trans_tail_gen_finOne z s hN hNM) δ₀
        hd_sum fun j ↦ by simpa only [hcons_eq s] using hd_le j).1 hδ0).trans
        (hd_tsum.trans (mul_le_mul_of_nonneg_left (hrpow_t (by omega)) hC_t))
      have hts : ![s 0 + (δ₀ : ℂ) - 1] = s := by ext i; fin_cases i; simp [hδ0]
      rw [show deltaInd (z 0) = δ₀ from rfl, hts] at htail_norm
      have hN_le := norm_div_sub_one_cpow_le (hz 0) hN hε.le (hs0_eps s hs)
      have hM_le := (norm_div_sub_one_cpow_le (hz 0) (by omega : 2 ≤ M) hε.le
        (hs0_eps s hs)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (x := (N : ℝ)) (y := (M : ℝ)) (z := -ε)
            (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hNM.le) (by linarith))
          (by positivity))
      have htarget : (z 0 - 1) * mplTailSum z s M N =
          ((z 0 - 1) * mplTailSum z s M N + z 0 ^ N / (N - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1) -
            z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)) -
          z 0 ^ N / (N - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1) +
          z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1) := by ring
      rw [htarget]
      exact (norm_sub_add_le _ _ _).trans (by linarith)
  | r + 1, z, a, hz, ha => by
    let δ₀ := deltaInd (z 0)
    let zM : Fin (r + 1) → ℂ := Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z))
    let sM : (Fin (r + 2) → ℂ) → Fin (r + 1) → ℂ := fun s ↦
      Fin.cons (s 0 + s 1 + (δ₀ : ℂ) - 1) (Fin.tail (Fin.tail s))
    have hzM : ∀ i, ‖zM i‖ ≤ 1 := fun i ↦ by
      cases i using Fin.cases with
      | zero => exact norm_mul_le_one (hz 0) (hz 1)
      | succ k => exact hz k.succ.succ
    obtain ⟨ρ_ih, ε_ih, C_ih, hρ_ih, hε_ih, hC_ih, hIH⟩ :=
      prop_Urz_aux r hzM (merge_prop_Urz_mem_domainUz ha)
    obtain ⟨ρ_cor, ε_cor, C_cor, hρ_cor, hε_cor, hC_cor, hCor⟩ := cor_lem_aux r hz ha
    obtain ⟨ρ_t, ε_t, C_t, hρ_t, hε_t, hC_t, hser⟩ := prop_Urz_tail_series_bound hz ha
    have ha0 := one_lt_re_add_deltaInd_of_mem_domainUz ha
    let η₀ : ℝ := (a 0).re + (δ₀ : ℝ) - 1
    have hη₀ : 0 < η₀ := by dsimp [η₀, δ₀]; linarith
    let R_ih : ℝ := Finset.univ.inf' Finset.univ_nonempty ρ_ih
    let R_cor : ℝ := Finset.univ.inf' Finset.univ_nonempty ρ_cor
    let R_t : ℝ := Finset.univ.inf' Finset.univ_nonempty ρ_t
    have hR_ih : 0 < R_ih := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hρ_ih i
    have hR_cor : 0 < R_cor := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hρ_cor i
    have hR_t : 0 < R_t := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hρ_t i
    let ρ₀ : ℝ := min (min R_t R_cor) (min (R_ih / 2) (η₀ / 4))
    let ε : ℝ := min (min ε_t ε_cor) (min ε_ih (η₀ / 4))
    have hρ₀ : 0 < ρ₀ := lt_min (lt_min hR_t hR_cor) (lt_min (by positivity) (by positivity))
    have hε : 0 < ε := lt_min (lt_min hε_t hε_cor) (lt_min hε_ih (by positivity))
    have hsub_t : closedPolydisc a (fun _ ↦ ρ₀) ⊆ closedPolydisc a ρ_t := fun s hs ↦
      mem_closedPolydisc_iff.mpr fun i ↦ ((mem_closedPolydisc_iff.mp hs) i).trans
        (((min_le_left _ _).trans (min_le_left _ _)).trans (Finset.inf'_le _ (Finset.mem_univ i)))
    have hsub_cor : closedPolydisc a (fun _ ↦ ρ₀) ⊆ closedPolydisc a ρ_cor := fun s hs ↦
      mem_closedPolydisc_iff.mpr fun i ↦ ((mem_closedPolydisc_iff.mp hs) i).trans
        (((min_le_left _ _).trans (min_le_right _ _)).trans (Finset.inf'_le _ (Finset.mem_univ i)))
    have hsM_mem : ∀ s ∈ closedPolydisc a (fun _ ↦ ρ₀), sM s ∈ closedPolydisc (sM a) ρ_ih := by
      intro s hs
      have hρ₀_ih : ρ₀ ≤ R_ih / 2 := (min_le_right _ _).trans (min_le_left _ _)
      refine mem_closedPolydisc_iff.mpr fun j ↦ ?_
      have hj : R_ih ≤ ρ_ih j := Finset.inf'_le _ (Finset.mem_univ j)
      cases j using Fin.cases with
      | zero =>
        have hd0 := (mem_closedPolydisc_iff.mp hs) 0; have hd1 := (mem_closedPolydisc_iff.mp hs) 1
        rw [dist_eq_norm] at hd0 hd1 ⊢; simp only [sM, Fin.cons_zero]
        rw [show (s 0 + s 1 + (δ₀ : ℂ) - 1) - (a 0 + a 1 + (δ₀ : ℂ) - 1) =
          (s 0 - a 0) + (s 1 - a 1) by ring]
        exact (norm_add_le _ _).trans (by linarith)
      | succ k => exact ((mem_closedPolydisc_iff.mp hs) k.succ.succ).trans (by linarith)
    have hs0_neg : ∀ s ∈ closedPolydisc a (fun _ ↦ ρ₀), -(s 0 + (δ₀ : ℂ) - 1).re ≤ 0 :=
        fun s hs ↦ by
      have hre0 := re_ge_of_mem_closedPolydisc hs 0
      have hρ₀_le : ρ₀ ≤ η₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
      simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
      dsimp [η₀] at hρ₀_le; linarith
    have hrpow_t : ∀ {N : ℕ}, 1 ≤ N → (N : ℝ) ^ (-ε_t) ≤ (N : ℝ) ^ (-ε) := fun {N} hN1 ↦
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1 : (1 : ℝ) ≤ N)
        (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _)))
    have hmerge_le : ∀ {M N : ℕ}, 2 ≤ N → N < M → ∀ s ∈ closedPolydisc a (fun _ ↦ ρ₀),
        ‖z 0 * mplTailSum zM (sM s) (M - 1) N‖ ≤ C_ih * (N : ℝ) ^ (-ε) := by
      intro M N hN hNM s hs
      rw [norm_mul]; refine (mul_le_of_le_one_left (norm_nonneg _) (hz 0)).trans ?_
      rcases eq_or_lt_of_le (by omega : N ≤ M - 1) with hEq | hlt
      · rw [← hEq, mplTailSum_eq_zero_of_le (Nat.succ_pos r) le_rfl, norm_zero]; positivity
      · have hexp : (N : ℝ) ^ (-ε_ih) ≤ (N : ℝ) ^ (-ε) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ N)
            (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _)))
        exact ((norm_le_supNorm_closedPolydisc (differentiable_mplTailSum zM).continuous
          (hsM_mem s hs)).trans (hIH (M - 1) N hN hlt)).trans
          (mul_le_mul_of_nonneg_left hexp hC_ih)
    have hcor_N : ∀ {K N : ℕ}, 2 ≤ N → N ≤ K → ∀ s ∈ closedPolydisc a (fun _ ↦ ρ₀),
        ‖(z 0 ^ K / (K - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)) *
          mplPartialSum (Fin.tail z) (Fin.tail s) K‖ ≤ C_cor * (N : ℝ) ^ (-ε) := by
      intro K N hN hNK s hs
      have hK2 : 2 ≤ K := hN.trans hNK
      have hsup := (norm_le_supNorm_closedPolydisc
        (differentiable_prefactor_mul_partialSum z hK2).continuous (hsub_cor hs)).trans (hCor K hK2)
      have hexp : (K : ℝ) ^ (-ε_cor) ≤ (K : ℝ) ^ (-ε) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ K) : (1 : ℝ) ≤ K)
          (neg_le_neg ((min_le_left _ _).trans (min_le_right _ _)))
      have hKN := Real.rpow_le_rpow_of_nonpos (x := (N : ℝ)) (y := (K : ℝ)) (z := -ε)
        (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hNK) (by linarith)
      exact hsup.trans (mul_le_mul_of_nonneg_left (hexp.trans hKN) hC_cor)
    have hcor_M : ∀ {M N : ℕ}, 2 ≤ N → N < M → ∀ s ∈ closedPolydisc a (fun _ ↦ ρ₀),
        ‖(z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)) *
          mplPartialSum (Fin.tail z) (Fin.tail s) (M - 1)‖ ≤ C_cor * (N : ℝ) ^ (-ε) := by
      intro M N hN hNM s hs
      have hsh := norm_shift_pred_cpow_le (hz 0) (by omega : 3 ≤ M) (B := 0) le_rfl
        (hs0_neg s hs) (mplPartialSum (Fin.tail z) (Fin.tail s) (M - 1))
      rw [Real.rpow_zero, one_mul] at hsh
      exact hsh.trans (hcor_N hN (by omega : N ≤ M - 1) s hs)
    let B : ℝ := C_t + C_ih + 2 * C_cor
    refine finish_prop_Urz_cases hρ₀ hη₀ ((min_le_right _ _).trans (min_le_right _ _)) rfl hε
      (by positivity : 0 ≤ B) (fun hz0 M N hN hNM s hs ↦ ?_) (fun hz0 M N hN hNM s hs ↦ ?_)
    · have hδ0 : δ₀ = 0 := by simp [δ₀, hz0]
      have hz0_sub : z 0 - 1 = 0 := sub_eq_zero.mpr hz0
      obtain ⟨d, hd_sum, hd_tsum, hd_le⟩ := hser M N hN s (hsub_t hs)
      have htail_norm := ((norm_hasSum_tail_le (hasSum_trans_tail_gen_succ z s hN hNM) δ₀
        hd_sum hd_le).2 hδ0).trans
        (hd_tsum.trans (mul_le_mul_of_nonneg_left (hrpow_t (by omega)) hC_t))
      have hf0 : ((ascPochhammer ℂ 1).eval (s 0 + (δ₀ : ℂ) - 1) / ((1 : ℕ).factorial : ℂ)) *
          mplTailSum z (Fin.cons (s 0 + (δ₀ : ℂ) + (0 : ℕ)) (Fin.tail s)) M N =
          (s 0 - 1) * mplTailSum z s M N := by
        simp [hδ0, ascPochhammer_one, Fin.cons_self_tail]
      change ‖_ - ((ascPochhammer ℂ 1).eval (s 0 + (δ₀ : ℂ) - 1) / ((1 : ℕ).factorial : ℂ)) *
        mplTailSum z (Fin.cons (s 0 + (δ₀ : ℂ) + (0 : ℕ)) (Fin.tail s)) M N‖ ≤ _ at htail_norm
      rw [show deltaInd (z 0) = δ₀ from rfl, hz0_sub, zero_mul, add_zero, hf0] at htail_norm
      have hm := hmerge_le hN hNM s hs
      have hbN := hcor_N hN le_rfl s hs
      have hbM := hcor_M hN hNM s hs
      let sum3 : ℂ := z 0 * mplTailSum zM (sM s) (M - 1) N +
        (z 0 ^ N / (N - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)) * mplPartialSum (Fin.tail z) (Fin.tail s) N -
        (z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)) *
          mplPartialSum (Fin.tail z) (Fin.tail s) (M - 1)
      have hsum3_le : ‖sum3‖ ≤ (C_ih + 2 * C_cor) * (N : ℝ) ^ (-ε) :=
        (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans (by linarith))
      have htarget : (s 0 - 1) * mplTailSum z s M N =
          sum3 - (sum3 - (s 0 - 1) * mplTailSum z s M N) := by ring
      rw [htarget]
      exact (norm_sub_le _ _).trans (by dsimp only [B, sum3] at htail_norm hsum3_le ⊢; linarith)
    · have hδ0 : δ₀ = 1 := deltaInd_of_ne_one hz0
      obtain ⟨d, hd_sum, hd_tsum, hd_le⟩ := hser M N hN s (hsub_t hs)
      have htail_norm := ((norm_hasSum_tail_le (hasSum_trans_tail_gen_succ z s hN hNM) δ₀
        hd_sum hd_le).1 hδ0).trans
        (hd_tsum.trans (mul_le_mul_of_nonneg_left (hrpow_t (by omega)) hC_t))
      have hcons_s : Fin.cons (s 0 + (δ₀ : ℂ) - 1) (Fin.tail s) = s := by
        rw [hδ0]; simp only [Nat.cast_one, add_sub_cancel_right]; exact Fin.cons_self_tail s
      rw [show deltaInd (z 0) = δ₀ from rfl, hcons_s] at htail_norm
      have hm := hmerge_le hN hNM s hs
      have hbN := hcor_N hN le_rfl s hs
      have hbM := hcor_M hN hNM s hs
      let rem : ℂ := z 0 * mplTailSum zM (sM s) (M - 1) N +
        (z 0 ^ N / (N - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)) * mplPartialSum (Fin.tail z) (Fin.tail s) N -
        (z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)) *
          mplPartialSum (Fin.tail z) (Fin.tail s) (M - 1)
      have hrem_le : ‖rem‖ ≤ (C_ih + 2 * C_cor) * (N : ℝ) ^ (-ε) :=
        (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans (by linarith))
      have htot : z 0 * mplTailSum zM (sM s) (M - 1) N + (z 0 - 1) * mplTailSum z s M N +
          (z 0 ^ N / (N - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)) *
            mplPartialSum (Fin.tail z) (Fin.tail s) N -
          (z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)) *
            mplPartialSum (Fin.tail z) (Fin.tail s) (M - 1) =
          (z 0 - 1) * mplTailSum z s M N + rem := by dsimp only [rem]; ring
      rw [htot] at htail_norm
      have htarget : (z 0 - 1) * mplTailSum z s M N =
          ((z 0 - 1) * mplTailSum z s M N + rem) - rem := by ring
      rw [htarget]
      exact (norm_sub_le _ _).trans (by dsimp only [B]; linarith)

/-- Uniform $O(N^{-\epsilon})$ decay of the partial tail $t_{\mathbf{z}}(\mathbf{s})_{M, N}$ on a
closed polydisc inside $U_r(\mathbf{z})$ around any $\mathbf{a} \in U_r(\mathbf{z})$
(`\label{prop-Urz}`, `r ≥ 1`). -/
theorem prop_Urz {r : ℕ} (hr : 1 ≤ r) {z a : Fin r → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    (ha : a ∈ domainUz z) :
    ∃ (ρ : Fin r → ℝ) (ε C : ℝ),
      (∀ i, 0 < ρ i) ∧ 0 < ε ∧ 0 ≤ C ∧ closedPolydisc a ρ ⊆ domainUz z ∧
        (∀ M N : ℕ, 2 ≤ N → N < M →
          supNorm (fun s ↦ mplTailSum z s M N) (closedPolydisc a ρ) ≤ C * (N : ℝ) ^ (-ε)) ∧
        ∀ M : ℕ → ℕ,
          (fun N : ℕ ↦ supNorm (fun s ↦ mplTailSum z s (M N) N) (closedPolydisc a ρ)) =O[atTop]
            fun N : ℕ ↦ (N : ℝ) ^ (-ε) := by
  rcases r with _ | m
  · exact absurd hr (by omega)
  · obtain ⟨ρ₁, ε, C, hρ₁, hε, hC, haux⟩ := prop_Urz_aux m hz ha
    obtain ⟨ρ₂, hρ₂, hsub₂⟩ := exists_closedPolydisc_subset_of_isOpen (isOpen_domainUz z) ha
    let ρ : Fin (m + 1) → ℝ := fun i ↦ min (ρ₁ i) (ρ₂ i)
    have hρ : ∀ i, 0 < ρ i := fun i ↦ lt_min (hρ₁ i) (hρ₂ i)
    have hsub₁ : closedPolydisc a ρ ⊆ closedPolydisc a ρ₁ := fun s hs ↦
      mem_closedPolydisc_iff.mpr fun i ↦ ((mem_closedPolydisc_iff.mp hs) i).trans (min_le_left _ _)
    have hsubU : closedPolydisc a ρ ⊆ domainUz z := fun s hs ↦
      hsub₂ (mem_closedPolydisc_iff.mpr fun i ↦
        ((mem_closedPolydisc_iff.mp hs) i).trans (min_le_right _ _))
    have hbound_all : ∀ M N : ℕ, 2 ≤ N →
        supNorm (fun s ↦ mplTailSum z s M N) (closedPolydisc a ρ) ≤ C * (N : ℝ) ^ (-ε) := by
      intro M N hN
      rcases le_or_gt M N with hMN | hNM
      · refine supNorm_le (by positivity) fun s _ ↦ ?_
        rw [mplTailSum_eq_zero_of_le (Nat.succ_pos m) hMN, norm_zero]; positivity
      · exact supNorm_le (by positivity) fun s hs ↦
          (norm_le_supNorm_closedPolydisc (differentiable_mplTailSum z).continuous
            (hsub₁ hs)).trans (haux M N hN hNM)
    exact ⟨ρ, ε, C, hρ, hε, hC, hsubU, fun M N hN _ ↦ hbound_all M N hN,
      fun M ↦ isBigO_rpow_of_forall_ge (fun _ _ ↦ supNorm_nonneg _ _)
        (fun N hN ↦ hbound_all (M N) N hN)⟩

private lemma mplPartialSum_zero (z s : Fin 0 → ℂ) (N : ℕ) : mplPartialSum z s N = 1 := by
  have huniv : mplTupleSet 0 N = {Fin.elim0} := by
    ext n; simp only [mem_mplTupleSet_iff, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
  rw [mplPartialSum_def, huniv, Finset.sum_singleton, mplTerm_zero]

/-- Around any $\mathbf{a} \in U_r(\mathbf{z})$ (`∀ i, ‖z i‖ ≤ 1`), there exists a closed polydisc
inside $U_r(\mathbf{z})$ on which `mplPartialSum z · N` converges uniformly to `mplSeries z`. -/
theorem tendstoUniformlyOn_mplPartialSum_closedPolydisc {r : ℕ} {z a : Fin r → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ 1) (ha : a ∈ domainUz z) :
    ∃ ρ : Fin r → ℝ, (∀ i, 0 < ρ i) ∧ closedPolydisc a ρ ⊆ domainUz z ∧
      TendstoUniformlyOn (fun N s ↦ mplPartialSum z s N) (mplSeries z) atTop
        (closedPolydisc a ρ) := by
  rcases r with _ | m
  · obtain ⟨ρ, hρ, hsub⟩ := exists_closedPolydisc_subset_of_isOpen (isOpen_domainUz z) ha
    refine ⟨ρ, hρ, hsub, Metric.tendstoUniformlyOn_iff.mpr fun δ hδ ↦
      Eventually.of_forall fun N s _ ↦ ?_⟩
    rw [mplSeries_def, funext (mplPartialSum_zero z s), tendsto_const_nhds.limUnder_eq, dist_self]
    exact hδ
  · obtain ⟨ρ, ε, C, hρ, hε, hC, hsub, hbound, _⟩ := prop_Urz (Nat.succ_pos m) hz ha
    let K := closedPolydisc a ρ
    have hdist_le : ∀ {s : Fin (m + 1) → ℂ}, s ∈ K → ∀ {M N : ℕ}, 2 ≤ N → N ≤ M →
        dist (mplPartialSum z s M) (mplPartialSum z s N) ≤ C * (N : ℝ) ^ (-ε) := by
      intro s hs M N hN hNM
      rcases eq_or_lt_of_le hNM with rfl | hlt
      · rw [dist_self]; positivity
      · rw [dist_eq_norm, mplPartialSum_sub_eq_mplTailSum (Nat.succ_pos m) (by omega) hNM]
        exact (norm_le_supNorm_closedPolydisc (differentiable_mplTailSum z).continuous hs).trans
          (hbound M N hN hlt)
    have hb_zero : Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ (-ε)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop).const_mul C
    have hpt : ∀ s ∈ K, Tendsto (mplPartialSum z s) atTop (𝓝 (mplSeries z s)) := fun s hs ↦ by
      have hcauchy : CauchySeq (mplPartialSum z s) := Metric.cauchySeq_iff.mpr fun δ hδ ↦ by
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
          (((tendsto_order.1 hb_zero).2 (δ / 2) (half_pos hδ)).and (eventually_ge_atTop 2))
        refine ⟨N₀, fun M hM N hN ↦ ?_⟩
        have htri := dist_triangle (mplPartialSum z s M) (mplPartialSum z s N₀)
          (mplPartialSum z s N)
        rw [dist_comm (mplPartialSum z s N₀) (mplPartialSum z s N)] at htri
        have hM₀ := hdist_le hs (hN₀ N₀ le_rfl).2 hM
        have hN₀' := hdist_le hs (hN₀ N₀ le_rfl).2 hN
        linarith [(hN₀ N₀ le_rfl).1]
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
      rwa [mplSeries_def, hL.limUnder_eq]
    refine ⟨ρ, hρ, hsub, Metric.tendstoUniformlyOn_iff.mpr fun δ hδ ↦ ?_⟩
    filter_upwards [((tendsto_order.1 hb_zero).2 δ hδ).and (eventually_ge_atTop 2)] with N
      ⟨hNδ, hN2⟩ s hs
    exact lt_of_le_of_lt (le_of_tendsto ((hpt s hs).dist tendsto_const_nhds)
      (eventually_ge_atTop N |>.mono fun M hM ↦ hdist_le hs hN2 hM)) hNδ

/-- Pointwise convergence of `mplPartialSum z s` to `mplSeries z s` at every
$\mathbf{s} \in U_r(\mathbf{z})$. -/
theorem tendsto_mplPartialSum_mplSeries_of_mem_domainUz {r : ℕ} {z s : Fin r → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ 1) (hs : s ∈ domainUz z) :
    Tendsto (mplPartialSum z s) atTop (𝓝 (mplSeries z s)) := by
  obtain ⟨ρ, hρ, _, hunif⟩ := tendstoUniformlyOn_mplPartialSum_closedPolydisc hz hs
  exact hunif.tendsto_at (mem_closedPolydisc_iff.mpr fun i ↦ by
    simpa only [dist_self] using (hρ i).le)

/-- When `∀ i, ‖z i‖ ≤ 1`, `mplSeries z` is complex differentiable on `domainUz z`. -/
theorem differentiableOn_mplSeries_domainUz {r : ℕ} {z : Fin r → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    DifferentiableOn ℂ (mplSeries z) (domainUz z) := fun a ha ↦ by
  obtain ⟨ρ, hρ, _, hunif⟩ := tendstoUniformlyOn_mplPartialSum_closedPolydisc hz ha
  have hpoly_sub : polydisc a ρ ⊆ closedPolydisc a ρ := fun s hs ↦
    mem_closedPolydisc_iff.mpr fun i ↦ ((mem_polydisc_iff.mp hs) i).le
  have hdiff : DifferentiableOn ℂ (mplSeries z) (polydisc a ρ) :=
    (hunif.mono hpoly_sub).differentiableOn
      (Eventually.of_forall fun _ ↦ (differentiable_mplPartialSum z).differentiableOn)
      (isOpen_polydisc a ρ)
  exact (hdiff.differentiableAt ((isOpen_polydisc a ρ).mem_nhds
    (mem_polydisc_iff.mpr fun i ↦ by simpa only [dist_self] using hρ i))).differentiableWithinAt

/-- When `∀ i, ‖z i‖ ≤ 1`, `mplSeries z` is analytic on `domainUz z`. -/
theorem analyticOnNhd_mplSeries_domainUz {r : ℕ} {z : Fin r → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    AnalyticOnNhd ℂ (mplSeries z) (domainUz z) :=
  (differentiableOn_mplSeries_domainUz hz).analyticOnNhd_of_finiteDimensional (isOpen_domainUz z)

/-! ### Section 1 Depth-2 Concrete Examples -/

private lemma mplPartialSum_finOne_Ioo {z s : Fin 1 → ℂ} (N : ℕ) :
    mplPartialSum z s N = ∑ n₀ ∈ Finset.Ioo 0 N, z 0 ^ n₀ / (n₀ : ℂ) ^ s 0 := by
  rw [mplPartialSum_succ]; simp only [mplPartialSum_zero, mul_one]

private lemma mplPartialSum_finTwo_Ioo {z s : Fin 2 → ℂ} (N : ℕ) :
    mplPartialSum z s N = ∑ n₁ ∈ Finset.Ioo 0 N,
      (z 0 ^ n₁ / (n₁ : ℂ) ^ s 0) * ∑ n₂ ∈ Finset.Ioo 0 n₁, z 1 ^ n₂ / (n₂ : ℂ) ^ s 1 := by
  rw [mplPartialSum_succ]; refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
  rw [mplPartialSum_succ]; simp only [mplPartialSum_zero, mul_one, Fin.tail]; rfl

private lemma summable_one_div_nat_add_one_rpow {p : ℝ} (hp : 1 < p) :
    Summable fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ) ^ p := by
  have hinj : Function.Injective (fun m : ℕ ↦ m + 1) := fun _ _ h ↦ Nat.add_right_cancel h
  exact (Real.summable_one_div_nat_rpow.mpr hp).comp_injective hinj

private lemma summable_one_div_nat_add_one_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable fun m : ℕ ↦ 1 / ((m : ℂ) + 1) ^ s := by
  refine Summable.of_norm ((summable_one_div_nat_add_one_rpow hs).congr fun m ↦ ?_)
  rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring, norm_div, norm_one,
    Complex.norm_natCast_cpow_of_pos (Nat.succ_pos m)]

/-- For `1 < s.re`, the depth-`2` partial sums `mplPartialSum ![1, -1] ![s, 0]` converge to
`-(2 : ℂ) ^ (-s) * riemannZeta s` (`MP-Domain.tex:170`). -/
theorem tendsto_mplPartialSum_one_neg_one_zeta {s : ℂ} (hs : 1 < s.re) :
    Tendsto (mplPartialSum ![1, -1] ![s, 0]) atTop (𝓝 (-(2 : ℂ) ^ (-s) * riemannZeta s)) ∧
      mplSeries ![1, -1] ![s, 0] = -(2 : ℂ) ^ (-s) * riemannZeta s := by
  have hsum_eq : ∀ N : ℕ, mplPartialSum ![1, -1] ![s, 0] N =
      -(2 : ℂ) ^ (-s) * ∑ m ∈ Finset.range ((N - 1) / 2), 1 / ((m : ℂ) + 1) ^ s := fun N ↦ by
    rw [mplPartialSum_finTwo_Ioo]
    have h1 : ∀ n₁ ∈ Finset.Ioo 0 N,
        ((![(1 : ℂ), -1] 0) ^ n₁ / (n₁ : ℂ) ^ (![s, 0] 0)) *
          ∑ n₂ ∈ Finset.Ioo 0 n₁, (![(1 : ℂ), -1] 1) ^ n₂ / (n₂ : ℂ) ^ (![s, 0] 1) =
        if Even n₁ then -(1 / (n₁ : ℂ) ^ s) else 0 := fun n₁ hn₁ ↦ by
      change ((1 : ℂ) ^ n₁ / (n₁ : ℂ) ^ s) *
          ∑ n₂ ∈ Finset.Ioo 0 n₁, (-1 : ℂ) ^ n₂ / (n₂ : ℂ) ^ (0 : ℂ) =
        if Even n₁ then -(1 / (n₁ : ℂ) ^ s) else 0
      simp only [one_pow, Complex.cpow_zero, div_one]
      rw [sum_Ioo_pow_eq_of_ne_one (by norm_num) (Finset.mem_Ioo.mp hn₁).1]
      split_ifs with he
      · rw [he.neg_one_pow]; ring
      · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.mul_sum]
    refine (Finset.sum_bij (fun m _ ↦ 2 * (m + 1)) (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun n₁ hn₁ ↦ ?_) (fun m _ ↦ ?_)).symm
    · rw [Finset.mem_range] at hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ⟨m + 1, by ring⟩⟩
    · rcases Finset.mem_filter.mp hn₁ with ⟨hnI, k, rfl⟩; rw [Finset.mem_Ioo] at hnI
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · have hpow : ((2 * (m + 1) : ℕ) : ℂ) ^ s = (2 : ℂ) ^ s * ((m : ℂ) + 1) ^ s := by
        have hm := Complex.mul_cpow_ofReal_nonneg (a := 2) (b := m + 1)
          (by positivity) (by positivity) s
        simpa only [Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_natCast,
          Complex.ofReal_one, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hm
      rw [hpow, one_div, one_div, mul_inv_rev, ← Complex.cpow_neg 2 s]; ring
  have ht_idx : Tendsto (fun N : ℕ ↦ (N - 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun K ↦ ⟨2 * K + 1, fun N hN ↦ by omega⟩
  have ht_zeta : Tendsto (fun k : ℕ ↦ ∑ m ∈ Finset.range k, 1 / ((m : ℂ) + 1) ^ s)
      atTop (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    exact (summable_one_div_nat_add_one_cpow hs).hasSum.tendsto_sum_nat
  have hL := ((ht_zeta.comp ht_idx).const_mul (-(2 : ℂ) ^ (-s))).congr fun N ↦ (hsum_eq N).symm
  exact ⟨hL, by rw [mplSeries_def, hL.limUnder_eq]⟩

/-- At `z = ![-1, 1]` and `s = ![1, 0]`, the partial sums `mplPartialSum ![-1, 1] ![1, 0]` do not
converge (`MP-Domain.tex:171`). -/
theorem not_convergent_mplPartialSum_neg_one_one_one_zero :
    ¬ ∃ L : ℂ, Tendsto (mplPartialSum ![-1, 1] ![1, 0]) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hdiff : Tendsto
      (fun N : ℕ ↦ mplPartialSum ![-1, 1] ![1, 0] (N + 1) - mplPartialSum ![-1, 1] ![1, 0] N)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self] using (hL.comp (tendsto_add_atTop_nat 1)).sub hL
  obtain ⟨N, hNlt, hN2⟩ :=
    (((tendsto_order.1 (tendsto_zero_iff_norm_tendsto_zero.mp hdiff)).2 (1 / 2)
      (by norm_num)).and (eventually_ge_atTop 2)).exists
  have hset : Finset.Ioo 0 (N + 1) = insert N (Finset.Ioo 0 N) := by
    ext k; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
  have hjump : mplPartialSum ![-1, 1] ![1, 0] (N + 1) - mplPartialSum ![-1, 1] ![1, 0] N =
      ((-1 : ℂ) ^ N / (N : ℂ)) * ((N - 1 : ℕ) : ℂ) := by
    rw [mplPartialSum_finTwo_Ioo, mplPartialSum_finTwo_Ioo, hset, Finset.sum_insert (by simp),
      add_sub_cancel_right]
    change ((-1 : ℂ) ^ N / (N : ℂ) ^ (1 : ℂ)) *
        ∑ n₂ ∈ Finset.Ioo 0 N, (1 : ℂ) ^ n₂ / (n₂ : ℂ) ^ (0 : ℂ) =
      ((-1 : ℂ) ^ N / (N : ℂ)) * ((N - 1 : ℕ) : ℂ)
    simp only [Complex.cpow_one, one_pow, Complex.cpow_zero, div_one, Finset.sum_const,
      Nat.card_Ioo, Nat.sub_zero, nsmul_eq_mul, mul_one]
  have hge : (1 / 2 : ℝ) ≤
      ‖mplPartialSum ![-1, 1] ![1, 0] (N + 1) - mplPartialSum ![-1, 1] ![1, 0] N‖ := by
    rw [hjump, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
      Complex.norm_natCast, one_div_mul_eq_div,
      div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast (by omega : 0 < N)),
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have hN2' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  linarith

/-- The point `(1, 0)` lies on the topological boundary `frontier (domainUz ![-1, 1])`
(`MP-Domain.tex:194`). -/
theorem mem_frontier_domainUz_neg_one_one :
    ![(1 : ℂ), 0] ∈ frontier (domainUz ![-1, 1]) := by
  have hq : qIndex ![(-1 : ℂ), 1] = 1 := (qIndex_eq_one_iff (by decide : 0 < 2) _).mpr (by norm_num)
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, ?_⟩
  · let w : Fin 2 → ℂ := ![1 + ((ε / 2 : ℝ) : ℂ), 0]
    have hw0 : w 0 = 1 + ((ε / 2 : ℝ) : ℂ) := rfl; have hw1 : w 1 = 0 := rfl
    refine ⟨w, mem_domainUz_iff.mpr fun m ↦ ?_, (dist_pi_lt_iff hε).mpr fun i ↦ ?_⟩
    · fin_cases m
      · simp only [Fin.zero_eta, zero_add, hq, lt_self_iff_false, ↓reduceIte, CharP.cast_eq_zero,
          show Finset.Iic (0 : Fin 2) = {0} by decide, Finset.sum_singleton, hw0, Complex.add_re,
          Complex.one_re, Complex.ofReal_re]
        linarith
      · simp only [Fin.mk_one, hq, show ¬(1 + 1 < 1) by omega, ↓reduceIte, Nat.cast_one,
          show Finset.Iic (1 : Fin 2) = {0, 1} by decide,
          Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), hw0, hw1, Complex.add_re,
          Complex.one_re, Complex.ofReal_re, Complex.zero_re, add_zero]
        linarith
    · fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, hw0, dist_eq_norm, sub_add_cancel_left,
          norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
        linarith
      · change dist (0 : ℂ) (w 1) < ε; rw [hw1, dist_self]; exact hε
  · rw [(isOpen_domainUz ![-1, 1]).interior_eq]; intro hs
    have hm := hs 1; simp [hq, show Finset.Iic (1 : Fin 2) = {0, 1} by decide] at hm

private lemma sum_Ioo_neg_one_pow_mul_natCast {n₁ : ℕ} (hn₁ : 1 ≤ n₁) :
    ∑ n₂ ∈ Finset.Ioo 0 n₁, (-1 : ℂ) ^ n₂ * (n₂ : ℂ) =
      -((-1 : ℂ) ^ n₁ / 2) * (n₁ : ℂ) + ((-1 : ℂ) ^ n₁ - 1) / 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn₁
  induction m with
  | zero => rw [show Finset.Ioo 0 1 = ∅ by decide]; norm_num
  | succ m ih =>
    have hset : Finset.Ioo 0 (m + 1 + 1) = insert (m + 1) (Finset.Ioo 0 (m + 1)) := by
      ext k; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp), ih (Nat.succ_pos m), pow_succ (-1 : ℂ) (m + 1)]
    push_cast; ring

private lemma mplPartialSum_one_neg_one_neg_one_eq (s : ℂ) (N : ℕ) :
    mplPartialSum ![1, -1] ![s, -1] N =
      -(1 / 2 : ℂ) * mplPartialSum ![-1] ![s - 1] N +
        ∑ n₁ ∈ Finset.Ioo 0 N, (((-1 : ℂ) ^ n₁ - 1) / 4) / (n₁ : ℂ) ^ s := by
  rw [mplPartialSum_finTwo_Ioo, mplPartialSum_finOne_Ioo, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
  have hn₁1 : 1 ≤ n₁ := (Finset.mem_Ioo.mp hn₁).1
  have hn₁_ne : (n₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinner : ∑ n₂ ∈ Finset.Ioo 0 n₁, (![(1 : ℂ), -1] 1) ^ n₂ / (n₂ : ℂ) ^ (![s, -1] 1) =
      -((-1 : ℂ) ^ n₁ / 2) * (n₁ : ℂ) + ((-1 : ℂ) ^ n₁ - 1) / 4 := by
    rw [← sum_Ioo_neg_one_pow_mul_natCast hn₁1]; refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
    change (-1 : ℂ) ^ n₂ / (n₂ : ℂ) ^ (-1 : ℂ) = (-1 : ℂ) ^ n₂ * (n₂ : ℂ)
    rw [Complex.cpow_neg, Complex.cpow_one, div_inv_eq_mul]
  rw [hinner]
  change ((1 : ℂ) ^ n₁ / (n₁ : ℂ) ^ s) *
      (-((-1 : ℂ) ^ n₁ / 2) * (n₁ : ℂ) + ((-1 : ℂ) ^ n₁ - 1) / 4) =
    -(1 / 2 : ℂ) * ((-1 : ℂ) ^ n₁ / (n₁ : ℂ) ^ (s - 1)) +
      (((-1 : ℂ) ^ n₁ - 1) / 4) / (n₁ : ℂ) ^ s
  rw [one_pow, Complex.cpow_sub _ _ hn₁_ne, Complex.cpow_one, div_div_eq_mul_div]; ring

/-- For `1 < s.re`, the depth-`2` partial sums `mplPartialSum ![1, -1] ![s, -1]` converge in `ℂ`
(`MP-Domain.tex:202`). -/
theorem tendsto_mplPartialSum_one_neg_one_neg_one_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    ∃ L : ℂ, Tendsto (mplPartialSum ![1, -1] ![s, -1]) atTop (𝓝 L) := by
  have hmem : ![s - 1] ∈ domainUz ![(-1 : ℂ)] := by
    have hq : qIndex ![(-1 : ℂ)] = 1 := (qIndex_eq_one_iff zero_lt_one _).mpr (by norm_num)
    rw [mem_domainUz_iff]; intro m; fin_cases m
    simp only [Fin.zero_eta, zero_add, hq, lt_self_iff_false, ↓reduceIte, CharP.cast_eq_zero,
      show Finset.Iic (0 : Fin 1) = {0} by decide, Finset.sum_singleton, Matrix.cons_val_zero,
      Complex.sub_re, Complex.one_re]
    linarith
  have ht1 := (tendsto_mplPartialSum_mplSeries_of_mem_domainUz
    (fun i ↦ by fin_cases i; simp) hmem).const_mul (-(1 / 2 : ℂ))
  let g : ℕ → ℂ := fun m ↦ (((-1 : ℂ) ^ (m + 1) - 1) / 4) / ((m : ℂ) + 1) ^ s
  have hg_sum : Summable g := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_one_div_nat_add_one_rpow hs))
    dsimp only [g]; rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.succ_pos m)]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num]
    have hle : ‖(-1 : ℂ) ^ (m + 1) - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_pow, norm_neg, norm_one, one_pow]; norm_num)
    linarith
  have ht_sub : Tendsto (fun N : ℕ ↦ N - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun K ↦ ⟨K + 1, fun N hN ↦ by omega⟩
  have ht2 : Tendsto
      (fun N : ℕ ↦ ∑ n₁ ∈ Finset.Ioo 0 N, (((-1 : ℂ) ^ n₁ - 1) / 4) / (n₁ : ℂ) ^ s)
      atTop (𝓝 (∑' m : ℕ, g m)) := by
    refine (hg_sum.hasSum.tendsto_sum_nat.comp ht_sub).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN; dsimp only [Function.comp_def, g]
    refine Finset.sum_bij (fun m _ ↦ m + 1) (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun n₁ hn₁ ↦ ?_) (fun m _ ↦ by push_cast; rfl)
    · rw [Finset.mem_range] at hm; exact Finset.mem_Ioo.mpr ⟨Nat.succ_pos m, by omega⟩
    · rw [Finset.mem_Ioo] at hn₁; exact ⟨n₁ - 1, Finset.mem_range.mpr (by omega), by omega⟩
  exact ⟨-(1 / 2 : ℂ) * mplSeries ![-1] ![s - 1] + ∑' m : ℕ, g m,
    by simpa only [← mplPartialSum_one_neg_one_neg_one_eq] using ht1.add ht2⟩

/-- At `z = ![1, -1]` and `s = ![2, -1]` (`(2, -1) ∈ V_2(1, -1) \ U_2(1, -1)`), the depth-`2`
partial sums converge to `(Real.log 2 : ℂ) / 2 - (Real.pi : ℂ) ^ 2 / 16`, satisfying the
asymptotic expansion `\eqref{ex-0}` (`MP-Domain.tex:198`). -/
theorem mplPartialSum_one_neg_one_two_neg_one_asymptotic :
    Tendsto (mplPartialSum ![1, -1] ![2, -1]) atTop
        (𝓝 ((Real.log 2 : ℂ) / 2 - (Real.pi : ℂ) ^ 2 / 16)) ∧
      ((fun N : ℕ ↦ mplPartialSum ![1, -1] ![2, -1] N -
          ((Real.log 2 : ℂ) / 2 - (Real.pi : ℂ) ^ 2 / 16)) =o[atTop] fun _ : ℕ ↦ (1 : ℂ)) ∧
      mplSeries ![1, -1] ![2, -1] = (Real.log 2 : ℂ) / 2 - (Real.pi : ℂ) ^ 2 / 16 := by
  have ht_sub : Tendsto (fun N : ℕ ↦ N - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun K ↦ ⟨K + 1, fun N hN ↦ by omega⟩
  have ht1 : Tendsto (fun N : ℕ ↦ -(1 / 2 : ℂ) * mplPartialSum ![-1] ![(2 : ℂ) - 1] N)
      atTop (𝓝 ((Real.log 2 : ℂ) / 2)) := by
    have hc : Tendsto (fun N : ℕ ↦ (1 / 2 : ℂ) *
        ((∑ m ∈ Finset.range (N - 1), (-1 : ℝ) ^ m / (m + 1 : ℝ) : ℝ) : ℂ))
        atTop (𝓝 ((Real.log 2 : ℂ) / 2)) := by
      simpa only [Function.comp_def, one_div_mul_eq_div] using
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp
          PaperLib.DirichletEta.tendsto_sum_alternating_harmonic).comp ht_sub).const_mul (1 / 2 : ℂ)
    refine hc.congr' ?_; filter_upwards [eventually_ge_atTop 1] with N hN
    rw [mplPartialSum_finOne_Ioo, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun m _ ↦ m + 1) (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun n₁ hn₁ ↦ ?_) (fun m _ ↦ ?_)
    · rw [Finset.mem_range] at hm; exact Finset.mem_Ioo.mpr ⟨Nat.succ_pos m, by omega⟩
    · rw [Finset.mem_Ioo] at hn₁; exact ⟨n₁ - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · change (1 / 2 : ℂ) * (((-1 : ℝ) ^ m / ((m : ℝ) + 1) : ℝ) : ℂ) =
        -(1 / 2 : ℂ) * ((-1 : ℂ) ^ (m + 1) / ((m + 1 : ℕ) : ℂ) ^ ((2 : ℂ) - 1))
      rw [show (2 : ℂ) - 1 = 1 by norm_num, Complex.cpow_one, pow_succ]; push_cast; ring
  have ht_div2 : Tendsto (fun N : ℕ ↦ N / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun K ↦ ⟨2 * K, fun N hN ↦ by omega⟩
  have hodd_sum : HasSum (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 8) := by
    have h := Harmonic.hasSum_one_div_two_mul_add_one_pow (n := 2) le_rfl
    rwa [Nat.cast_ofNat, Harmonic.riemannZeta_two_re,
      show (1 - 1 / (2 : ℝ) ^ 2) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 8 by ring] at h
  have ht2 : Tendsto
      (fun N : ℕ ↦ ∑ n₁ ∈ Finset.Ioo 0 N, (((-1 : ℂ) ^ n₁ - 1) / 4) / (n₁ : ℂ) ^ (2 : ℂ))
      atTop (𝓝 (-(Real.pi : ℂ) ^ 2 / 16)) := by
    have hc : Tendsto (fun N : ℕ ↦ -(1 / 2 : ℂ) *
        ((∑ k ∈ Finset.range (N / 2), 1 / (2 * (k : ℝ) + 1) ^ 2 : ℝ) : ℂ))
        atTop (𝓝 (-(Real.pi : ℂ) ^ 2 / 16)) := by
      have hlim := ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        hodd_sum.tendsto_sum_nat).comp ht_div2).const_mul (-(1 / 2 : ℂ))
      have hval : -(1 / 2 : ℂ) * ((Real.pi ^ 2 / 8 : ℝ) : ℂ) = -(Real.pi : ℂ) ^ 2 / 16 := by
        push_cast; ring
      simpa only [Function.comp_def, hval] using hlim
    refine hc.congr fun N ↦ ?_; rw [Complex.ofReal_sum, Finset.mul_sum]
    have h1 : ∀ n₁ ∈ Finset.Ioo 0 N,
        (((-1 : ℂ) ^ n₁ - 1) / 4) / (n₁ : ℂ) ^ (2 : ℂ) =
          if ¬ Even n₁ then -(1 / 2 : ℂ) * (1 / (n₁ : ℂ) ^ (2 : ℕ)) else 0 := fun n₁ _ ↦ by
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      by_cases he : Even n₁
      · simp only [he, not_true_eq_false, ↓reduceIte, he.neg_one_pow]; ring
      · simp only [he, not_false_eq_true, ↓reduceIte, (Nat.not_even_iff_odd.mp he).neg_one_pow]
        ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ 2 * k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun n₁ hn₁ ↦ ?_) (fun _ _ ↦ by push_cast; ring)
    · rw [Finset.mem_range] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩,
        by rw [Nat.even_iff]; omega⟩
    · rcases Finset.mem_filter.mp hn₁ with ⟨hnI, hnot⟩
      rcases Nat.not_even_iff_odd.mp hnot with ⟨k, rfl⟩; rw [Finset.mem_Ioo] at hnI
      exact ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
  have hL : Tendsto (mplPartialSum ![1, -1] ![2, -1]) atTop
      (𝓝 ((Real.log 2 : ℂ) / 2 - (Real.pi : ℂ) ^ 2 / 16)) := by
    rw [show (Real.log 2 : ℂ) / 2 - (Real.pi : ℂ) ^ 2 / 16 =
      (Real.log 2 : ℂ) / 2 + (-(Real.pi : ℂ) ^ 2 / 16) by ring]
    simpa only [← mplPartialSum_one_neg_one_neg_one_eq] using ht1.add ht2
  refine ⟨hL, (isLittleO_one_iff ℂ).mpr ?_, by rw [mplSeries_def, hL.limUnder_eq]⟩
  rw [← sub_self ((Real.log 2 : ℂ) / 2 - (Real.pi : ℂ) ^ 2 / 16)]
  exact hL.sub_const _

end Papers.arxiv_2511_00889
