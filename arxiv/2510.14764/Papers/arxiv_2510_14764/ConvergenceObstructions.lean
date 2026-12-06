module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Quantum
   Knizhnik-Zamolodchikov Equations and Integrability of Quantum Field Theories with
   Time-dependent Interaction Strength", arXiv:2510.14764 (v1),
   https://arxiv.org/abs/2510.14764. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14764.ExactWavefunction

import PaperLib.Analysis.SpecialFunctions.GammaDifference
import PaperLib.Algebra.QuantumGroup.XXXQKZ
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Convergence Obstructions for the Off-Shell Bethe Ansatz qKZ Series

Sharp non-summability obstructions showing that both `hc : (Complex.I / (α * (L : ℂ))).re < 0`
(excluding Hermitian real $\alpha$ and upper half-plane $\mathrm{Im}(\alpha) \ge 0$) and
`hNM : 2 * (M - 1) < N` are mathematically necessary for unconditional (`Summable`) convergence
of the literal $\mathbb{Z}^M$-series in `eq:ansatzstatefinalform` (`arXiv:2510.14764v1`, L458).

## Main declarations

- `offShellBetheTerm_not_summable_of_re_nonneg`, `offShellBetheTerm_not_summable_of_re_zero`:
  divergence of the $M = 1$ $\mathbb{Z}$-series for any nonzero $c$ with $\mathrm{Re}(c) \ge 0$.
- `qkzAmplitude_series_not_summable_of_im_nonneg`,
  `qkzAmplitude_series_not_summable_real_alpha`: specialization to $\mathrm{Im}(\alpha) \ge 0$
  (including real Hermitian $\alpha \ne 0$) and $L > 0$.
- `offShellBetheTerm_not_summable_two_two`: divergence at $N = 2, M = 2, c = -1$, where
  $\mathrm{Re}(c) < 0$ holds while $2(M - 1) < N$ fails.
-/

public section

namespace Papers.arxiv_2510_14764

open QuantumInformation XXXSpinChain
open scoped BigOperators Topology

section ConvergenceObstructions

private lemma gammaShiftRatio_neg_one_local {z : ℂ} (hnz : ∀ m : ℕ, z + m ≠ 0) :
    Complex.gammaShiftRatio z (-1) = z⁻¹ := by
  rw [Complex.gammaShiftRatio_def, sub_neg_eq_add, Complex.Gamma_add_one _ (by simpa using hnz 0),
    div_mul_cancel_right₀ (Complex.Gamma_ne_zero fun m e ↦ hnz m (by linear_combination e))]

private lemma spinLoweringOp_refVacuum_one_local {N : ℕ} {i : Fin N} {x : Fin N → Bool}
    (h : x i = true ∧ ∀ k, bitFlip i x k = false) : (spinLoweringOp i refVacuum).ofLp x = 1 := by
  simp only [spinLoweringOp_apply, refVacuum_apply, h.1, ↓reduceIte, funext h.2]

private lemma spinLoweringOp_refVacuum_zero_local {N : ℕ} {i : Fin N} {x : Fin N → Bool}
    (h : x i = false) : (spinLoweringOp i refVacuum).ofLp x = 0 := by
  simp [spinLoweringOp_apply, h]

private lemma gammaShiftRatio_re_nonneg_lower_bound {z c : ℂ} (hc : 0 ≤ c.re)
    (hz : ∀ n : ℤ, z + n ≠ 0) (hzc : ∀ n : ℤ, z - c + n ≠ 0) :
    ∃ C > 0, ∀ n : ℕ, C⁻¹ ≤ ‖Complex.gammaShiftRatio (z + n) c‖ := by
  have ha : ∀ m : ℕ, z - c + (m : ℂ) ≠ 0 := fun m e ↦
    hzc m (by simpa using e)
  have hb : ∀ m : ℕ, z + (m : ℂ) ≠ 0 := fun m e ↦
    hz m (by simpa using e)
  obtain ⟨C, hC0, hCle⟩ := Complex.norm_Gamma_add_natCast_div_le ha hb
  refine ⟨C, hC0, fun n ↦ ?_⟩
  have hgnz : Complex.Gamma (z + n) ≠ 0 := Complex.Gamma_ne_zero fun m e ↦
    hz ((n + m : ℕ) : ℤ) (by push_cast; linear_combination e)
  have hgcnz : Complex.Gamma (z - c + n) ≠ 0 := Complex.Gamma_ne_zero fun m e ↦
    hzc ((n + m : ℕ) : ℤ) (by push_cast; linear_combination e)
  have hdiv_nz : Complex.Gamma (z - c + n) / Complex.Gamma (z + n) ≠ 0 :=
    div_ne_zero hgcnz hgnz
  have hpow : (1 + (n : ℝ)) ^ ((z - c).re - z.re) ≤ 1 := by
    rw [show (z - c).re - z.re = -c.re by simp]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr hc)
  have hbd : ‖Complex.Gamma (z - c + n) / Complex.Gamma (z + n)‖ ≤ C :=
    (hCle n).trans (mul_le_of_le_one_right hC0.le hpow)
  rw [Complex.gammaShiftRatio_def, show z + n - c = z - c + n by ring,
    ← inv_div (Complex.Gamma (z - c + n)) (Complex.Gamma (z + n)), norm_inv]
  exact inv_anti₀ (norm_pos_iff.mpr hdiv_nz) hbd

/-- **Sharp half-plane convergence obstruction (`eq:ansatzstatefinalform`, L458)**: for any
$N \ge 1$, $M = 1$, and nonzero $c$ with $\mathrm{Re}(c) \ge 0$ (i.e. whenever
`hc : c.re < 0` fails), the literal $\mathbb{Z}$-sum of `offShellBetheTerm w uTilde c` is not
unconditionally `Summable`. -/
theorem offShellBetheTerm_not_summable_of_re_nonneg {N : ℕ} (w : Fin (N + 1) → ℂ)
    (uTilde : Fin 1 → ℂ) {c : ℂ} (hc_re : 0 ≤ c.re) (hc_ne : c ≠ 0)
    (hwu : ∀ (i : Fin (N + 1)) (n : ℤ), w i - uTilde 0 + n ≠ 0)
    (hwuc : ∀ (i : Fin (N + 1)) (n : ℤ), w i - uTilde 0 - c + n ≠ 0) :
    ¬ Summable (offShellBetheTerm w uTilde c) := by
  intro hsum
  let x₀ : Fin (N + 1) → Bool := fun k ↦ decide (k = Fin.last N)
  let π := PiLp.proj (𝕜 := ℂ) (2 : ENNReal) (fun _ : Fin (N + 1) → Bool ↦ ℂ) x₀
  have hsum_norm : Summable fun n : ℕ ↦
      ‖π (offShellBetheTerm w uTilde c (fun _ ↦ (n : ℤ)))‖ :=
    ((hsum.map π π.continuous).comp_injective
      fun a b hab ↦ Int.ofNat.inj (congrFun hab 0)).norm
  have hbd_each : ∀ i : Fin (N + 1), ∃ C > 0, ∀ n : ℕ,
      C⁻¹ ≤ ‖Complex.gammaShiftRatio (w i - uTilde 0 + n) c‖ := fun i ↦
    gammaShiftRatio_re_nonneg_lower_bound hc_re (hwu i) (hwuc i)
  choose C hC0 hCle using hbd_each
  let K : ℝ := (∏ i : Fin (N + 1), C i)⁻¹
  have hK0 : 0 < K := inv_pos.mpr (Finset.prod_pos fun i _ ↦ hC0 i)
  let B : ℕ := Nat.ceil ‖w (Fin.last N) - uTilde 0 - c‖ + 1
  have hB0 : 0 < B := Nat.succ_pos _
  have hlower : ∀ n : ℕ, (‖c‖ * K) / ((B + n : ℕ) : ℝ) ≤
      ‖π (offShellBetheTerm w uTilde c (fun _ ↦ (n : ℤ)))‖ := fun n ↦ by
    have hprod_ge : K ≤ ∏ i : Fin (N + 1), ‖Complex.gammaShiftRatio (w i - uTilde 0 + n) c‖ := by
      rw [show K = ∏ i : Fin (N + 1), (C i)⁻¹ by simp [K, Finset.prod_inv_distrib]]
      suffices hsub : ∀ s : Finset (Fin (N + 1)),
          ∏ i ∈ s, (C i)⁻¹ ≤ ∏ i ∈ s, ‖Complex.gammaShiftRatio (w i - uTilde 0 + n) c‖ from
        hsub Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hCle a n) ih (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (hC0 _).le)
            (norm_nonneg _)
    have hterm : π (offShellBetheTerm w uTilde c (fun _ ↦ (n : ℤ))) =
        (∏ i : Fin (N + 1), Complex.gammaShiftRatio (w i - uTilde 0 + n) c) *
          ((-c) / (w (Fin.last N) - uTilde 0 - c + n)) := by
      rw [PiLp.proj_apply, offShellBetheTerm_def, PiLp.smul_apply, smul_eq_mul]
      have hsc : offShellBetheScalar w (fun β : Fin 1 ↦ uTilde β - ((n : ℤ) : ℂ)) c =
          ∏ i : Fin (N + 1), Complex.gammaShiftRatio (w i - uTilde 0 + n) c := by
        rw [offShellBetheScalar_def, Fin.prod_univ_one]
        rw [show Finset.Ioi (0 : Fin 1) = ∅ by ext j; simp [Subsingleton.elim j 0]]
        simp only [Finset.prod_empty, mul_one, Fin.prod_univ_one]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        congr 1; push_cast; ring
      have hab : abaBProd w (fun β : Fin 1 ↦ uTilde β - ((n : ℤ) : ℂ)) c refVacuum =
          abaB w (uTilde 0 - (n : ℂ)) c refVacuum := by
        rw [abaBProd_def, show List.finRange 1 = [0] by decide, List.foldl_cons, one_mul,
          List.foldl_nil]
        rfl
      rw [hsc, hab, abaB_apply_refVacuum w (fun k e ↦ hwuc k n (by linear_combination e))]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply]
      rw [Finset.sum_eq_single (Fin.last N)]
      · have hIoi : Finset.Ioi (Fin.last N) = ∅ := by
          ext j; simp [Finset.mem_Ioi, Fin.not_lt.mpr (Fin.le_last j)]
        have hbit : ∀ k : Fin (N + 1), bitFlip (Fin.last N) x₀ k = false := fun k ↦ by
          by_cases hk : k = Fin.last N <;> simp [bitFlip, Function.update, hk, x₀]
        have hlow : (spinLoweringOp (Fin.last N) refVacuum).ofLp x₀ = 1 :=
          spinLoweringOp_refVacuum_one_local ⟨by simp [x₀], hbit⟩
        rw [hIoi, Finset.prod_empty, mul_one]
        simp only [Pi.smul_apply, smul_eq_mul, hlow, mul_one]
        rw [show w (Fin.last N) - (uTilde 0 - (n : ℂ)) - c =
            w (Fin.last N) - uTilde 0 - c + (n : ℂ) by ring]
      · intro i _ hi
        have hxi : x₀ i = false := by simp [x₀, hi]
        simp only [Pi.smul_apply, smul_eq_mul, spinLoweringOp_refVacuum_zero_local hxi, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hterm, norm_mul, Complex.norm_prod, norm_div, norm_neg]
    have hden_le : ‖w (Fin.last N) - uTilde 0 - c + (n : ℂ)‖ ≤ ((B + n : ℕ) : ℝ) := by
      refine (norm_add_le _ _).trans ?_
      have hceil : ‖w (Fin.last N) - uTilde 0 - c‖ ≤ (B : ℝ) := by
        have := Nat.le_ceil ‖w (Fin.last N) - uTilde 0 - c‖
        push_cast [B]; linarith
      push_cast; rw [Complex.norm_natCast]; linarith
    have hden_pos : 0 < ‖w (Fin.last N) - uTilde 0 - c + (n : ℂ)‖ :=
      norm_pos_iff.mpr (hwuc (Fin.last N) n)
    have hfrac : ‖c‖ / ((B + n : ℕ) : ℝ) ≤ ‖c‖ / ‖w (Fin.last N) - uTilde 0 - c + (n : ℂ)‖ :=
      div_le_div_of_nonneg_left (norm_nonneg c) hden_pos hden_le
    rw [mul_comm ‖c‖ K, mul_div_assoc]
    exact mul_le_mul hprod_ge hfrac (div_nonneg (norm_nonneg c) (by positivity))
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have hcomp : Summable fun n : ℕ ↦ (‖c‖ * K) / ((B + n : ℕ) : ℝ) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hlower hsum_norm
  have hpos_coef : 0 < ‖c‖ * K := mul_pos (norm_pos_iff.mpr hc_ne) hK0
  have hdiv_sum : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + B : ℕ) : ℝ) :=
    (hcomp.const_smul (‖c‖ * K)⁻¹).congr fun n ↦ by
      simp only [smul_eq_mul, add_comm B]; field_simp [hpos_coef.ne']
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff B).mp (by
    simpa [one_div] using hdiv_sum))

/-- **Convergence obstruction for Hermitian (real) $\alpha$ (`eq:ansatzstatefinalform`, L458)**:
for any $N \ge 1$, $M = 1$, and nonzero $c$ with $\mathrm{Re}(c) = 0$, the literal $\mathbb{Z}$-sum
of `offShellBetheTerm w uTilde c` is not unconditionally `Summable`. -/
theorem offShellBetheTerm_not_summable_of_re_zero {N : ℕ} (w : Fin (N + 1) → ℂ)
    (uTilde : Fin 1 → ℂ) {c : ℂ} (hc_re : c.re = 0) (hc_ne : c ≠ 0)
    (hwu : ∀ (i : Fin (N + 1)) (n : ℤ), w i - uTilde 0 + n ≠ 0)
    (hwuc : ∀ (i : Fin (N + 1)) (n : ℤ), w i - uTilde 0 - c + n ≠ 0) :
    ¬ Summable (offShellBetheTerm w uTilde c) :=
  offShellBetheTerm_not_summable_of_re_nonneg w uTilde hc_re.ge hc_ne hwu hwuc

/-- Sharp upper half-plane / real-axis divergence of the $M = 1$ `qkzAmplitude` series whenever
`0 ≤ α.im` (`α ≠ 0`, `L > 0`), showing `hc : (Complex.I / (α * (L : ℂ))).re < 0` cannot be
relaxed. -/
theorem qkzAmplitude_series_not_summable_of_im_nonneg {N : ℕ} (α : ℂ) (hα_im : 0 ≤ α.im)
    (hα : α ≠ 0) (β : ℂ) {L : ℝ} (hL : 0 < L) (uTilde : Fin 1 → ℂ) (N_L : ℕ)
    (z : Fin (N + 1) → ℝ)
    (hwu : ∀ (i : Fin (N + 1)) (n : ℤ),
      rescaledRapidities α β L N_L z i - uTilde 0 + n ≠ 0)
    (hwuc : ∀ (i : Fin (N + 1)) (n : ℤ),
      rescaledRapidities α β L N_L z i - uTilde 0 -
        Complex.I / (α * (L : ℂ)) + n ≠ 0) :
    ¬ Summable (offShellBetheTerm (rescaledRapidities α β L N_L z) uTilde
      (Complex.I / (α * (L : ℂ)))) := by
  have hden_ne : α * (L : ℂ) ≠ 0 := mul_ne_zero hα (Complex.ofReal_ne_zero.mpr hL.ne')
  have hc_re : 0 ≤ (Complex.I / (α * (L : ℂ))).re := by
    rw [Complex.div_re, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    simp only [zero_mul, one_mul, mul_zero, zero_div, zero_add]
    exact div_nonneg (mul_nonneg hα_im hL.le) (Complex.normSq_nonneg _)
  have hc_ne : Complex.I / (α * (L : ℂ)) ≠ 0 := div_ne_zero Complex.I_ne_zero hden_ne
  exact offShellBetheTerm_not_summable_of_re_nonneg _ uTilde hc_re hc_ne hwu hwuc

/-- Specialization of `qkzAmplitude_series_not_summable_of_im_nonneg` to real Hermitian slope
$\alpha \in \mathbb{R} \setminus \{0\}$ and $L > 0$. -/
theorem qkzAmplitude_series_not_summable_real_alpha {N : ℕ} (α : ℝ) (hα : α ≠ 0) (β : ℂ)
    {L : ℝ} (hL : 0 < L) (uTilde : Fin 1 → ℂ) (N_L : ℕ) (z : Fin (N + 1) → ℝ)
    (hwu : ∀ (i : Fin (N + 1)) (n : ℤ),
      rescaledRapidities (α : ℂ) β L N_L z i - uTilde 0 + n ≠ 0)
    (hwuc : ∀ (i : Fin (N + 1)) (n : ℤ),
      rescaledRapidities (α : ℂ) β L N_L z i - uTilde 0 -
        Complex.I / ((α : ℂ) * (L : ℂ)) + n ≠ 0) :
    ¬ Summable (offShellBetheTerm (rescaledRapidities (α : ℂ) β L N_L z) uTilde
      (Complex.I / ((α : ℂ) * (L : ℂ)))) :=
  qkzAmplitude_series_not_summable_of_im_nonneg (α : ℂ) (by simp) (Complex.ofReal_ne_zero.mpr hα)
    β hL uTilde N_L z hwu hwuc

/-- **Magnon-bound divergence obstruction ($2(M - 1) = N$, `eq:ansatzstatefinalform`, L458)**:
at $N = 2, M = 2, c = -1$ (so $\mathrm{Re}(c) < 0$ holds while $2(M - 1) < N$ fails),
`offShellBetheTerm` diverges along the slice $l = (n, 0)$. -/
theorem offShellBetheTerm_not_summable_two_two :
    let w : Fin 2 → ℂ := ![1 / 10, 1 / 5]
    let uTilde : Fin 2 → ℂ := ![0, 1 / 2]
    ¬ Summable (offShellBetheTerm w uTilde (-1)) := by
  intro w uTilde hsum
  let π := PiLp.proj (𝕜 := ℂ) (2 : ENNReal) (fun _ : Fin 2 → Bool ↦ ℂ) ![true, true]
  have hre : Summable fun n : ℕ ↦
      (π (offShellBetheTerm w uTilde (-1) ![(n : ℤ), 0])).re :=
    Complex.reCLM.summable ((hsum.map π π.continuous).comp_injective
      fun a b hab ↦ Int.ofNat.inj (congrFun hab 0))
  have hhalf_int : ∀ (n m : ℕ), -(n : ℂ) - 1 / 2 + (m : ℂ) ≠ 0 := fun n m e ↦ by
    have hre0 := congrArg Complex.re e
    simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re, Complex.div_ofNat_re,
      Complex.one_re, Complex.add_re, Complex.zero_re] at hre0
    have hnat : 2 * m = 2 * n + 1 := by exact_mod_cast (by linarith : (2 : ℝ) * m = 2 * n + 1)
    omega
  have hval : ∀ n : ℕ, (π (offShellBetheTerm w uTilde (-1) ![(n : ℤ), 0])).re =
      ((25 / 3 : ℝ) * ((n : ℝ) + 1 / 2) ^ 2 / (((n : ℝ) + 1 / 10) * ((n : ℝ) + 1 / 5))) *
        (((5 / 7 : ℝ) * (n : ℝ) + 23 / 14) / (((n : ℝ) + 11 / 10) * ((n : ℝ) + 6 / 5))) := by
    intro n
    rw [PiLp.proj_apply, offShellBetheTerm_def, PiLp.smul_apply, smul_eq_mul]
    let u : Fin 2 → ℂ := ![-(n : ℂ), 1 / 2]
    have hu : (fun β : Fin 2 ↦ uTilde β - (![(n : ℤ), 0] β : ℂ)) = u := by
      ext β; fin_cases β <;> simp [u, uTilde]
    rw [hu]
    have hgam : ∀ (z : ℂ), (∀ m : ℕ, z + m ≠ 0) →
        Complex.gammaShiftRatio z (-1) = z⁻¹ := fun z hz ↦ gammaShiftRatio_neg_one_local hz
    have hqkz : Complex.qkzKernel (-(n : ℂ) - 1 / 2) (-1) = ((n : ℂ) + 1 / 2) ^ 2 := by
      rw [Complex.qkzKernel_def, show -(n : ℂ) - 1 / 2 - (-1 : ℂ) = (-(n : ℂ) - 1 / 2) + 1 by ring,
        show -(n : ℂ) - 1 / 2 + (-1 : ℂ) + 1 = -(n : ℂ) - 1 / 2 by ring]
      have hnz : Complex.Gamma (-(n : ℂ) - 1 / 2) ≠ 0 := Complex.Gamma_ne_zero fun m e ↦
        hhalf_int n m (by linear_combination e)
      rw [Complex.Gamma_add_one _ (by simpa using hhalf_int n 0), ← mul_assoc,
        mul_div_cancel_right₀ _ hnz]
      ring
    have hsc : offShellBetheScalar w u (-1) =
        (25 / 3 : ℂ) * ((n : ℂ) + 1 / 2) ^ 2 / ((w 0 + n) * (w 1 + n)) := by
      rw [offShellBetheScalar_def, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
        Fin.prod_univ_two]
      simp only [show Finset.Ioi (0 : Fin 2) = {1} by ext i; fin_cases i <;> simp,
        show Finset.Ioi (1 : Fin 2) = ∅ by ext i; fin_cases i <;> simp,
        Finset.prod_singleton, Finset.prod_empty, mul_one,
        u, Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_add_neg, neg_neg]
      rw [hgam (w 0 + n) (fun m e ↦ by have h := congrArg Complex.re e; simp [w] at h; linarith),
        hgam (w 1 + n) (fun m e ↦ by have h := congrArg Complex.re e; simp [w] at h; linarith),
        hgam (w 0 + -(1 / 2 : ℂ)) (fun m e ↦ by
          have h := congrArg Complex.re e; simp [w] at h; norm_num at h
          rcases (by omega : m = 0 ∨ 1 ≤ m) with rfl | hm
          · norm_num at h
          · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
            linarith),
        hgam (w 1 + -(1 / 2 : ℂ)) (fun m e ↦ by
          have h := congrArg Complex.re e; simp [w] at h; norm_num at h
          rcases (by omega : m = 0 ∨ 1 ≤ m) with rfl | hm
          · norm_num at h
          · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
            linarith)]
      have hq' : Complex.qkzKernel (-(n : ℂ) + -(1 / 2 : ℂ)) (-1) = ((n : ℂ) + 1 / 2) ^ 2 := by
        simpa [sub_eq_add_neg] using hqkz
      rw [hq']
      have hw01 : w 0 + -(1 / 2 : ℂ) = -2 / 5 := by simp [w]; norm_num
      have hw11 : w 1 + -(1 / 2 : ℂ) = -3 / 10 := by simp [w]; norm_num
      have h0 : w 0 + (n : ℂ) ≠ 0 := fun e ↦ by
        have h := congrArg Complex.re e; simp [w] at h; linarith
      have h1 : w 1 + (n : ℂ) ≠ 0 := fun e ↦ by
        have h := congrArg Complex.re e; simp [w] at h; linarith
      rw [hw01, hw11]
      field_simp [h0, h1]; ring
    have hB1 : abaB w (1 / 2) (-1) refVacuum =
        (-5 / 7 : ℂ) • ket ![true, false] + (10 / 7 : ℂ) • ket ![false, true] := by
      rw [abaB_apply_refVacuum w (fun k e ↦ by fin_cases k <;> simp [w] at e <;> norm_num at e),
        Fin.sum_univ_two, show Finset.Ioi (0 : Fin 2) = {1} by ext i; fin_cases i <;> simp,
        show Finset.Ioi (1 : Fin 2) = ∅ by ext i; fin_cases i <;> simp,
        Finset.prod_singleton, Finset.prod_empty, mul_one]
      have hk0 : spinLoweringOp 0 (refVacuum : QubitSpace 2) = ket ![true, false] := by
        ext x; have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
        rw [hx]; rcases x 0 with _ | _ <;> rcases x 1 with _ | _ <;>
          simp [spinLoweringOp_apply, refVacuum_apply, ket_apply, bitFlip, funext_iff,
            Fin.forall_fin_two]
      have hk1 : spinLoweringOp 1 (refVacuum : QubitSpace 2) = ket ![false, true] := by
        ext x; have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
        rw [hx]; rcases x 0 with _ | _ <;> rcases x 1 with _ | _ <;>
          simp [spinLoweringOp_apply, refVacuum_apply, ket_apply, bitFlip, funext_iff,
            Fin.forall_fin_two]
      rw [hk0, hk1]
      have c0 : (-(-1 : ℂ) / (w 0 - 1 / 2 - (-1))) * ((w 1 - 1 / 2) / (w 1 - 1 / 2 - (-1))) =
          (-5 / 7 : ℂ) := by simp [w]; norm_num
      have c1 : -(-1 : ℂ) / (w 1 - 1 / 2 - (-1)) = (10 / 7 : ℂ) := by simp [w]; norm_num
      rw [c0, c1]
    have hB0_tf : (abaB w (-(n : ℂ)) (-1) (ket ![true, false])).ofLp ![true, true] =
        (w 0 + n) / ((w 0 + n + 1) * (w 1 + n + 1)) := by
      rw [abaB_def, monodromyMatrix_def, show List.finRange 2 = [0, 1] by decide,
        List.foldl_cons, one_mul, List.foldl_cons, List.foldl_nil, Matrix.mul_apply,
        Fin.sum_univ_two]
      simp only [LinearMap.add_apply, mul_apply_eq_comp,
        laxMatrix_apply, laxPolyMatrix_apply_zero_zero, laxPolyMatrix_apply_zero_one,
        laxPolyMatrix_apply_one_one, LinearMap.smul_apply,
        LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.id_apply,
        WithLp.ofLp_add, WithLp.ofLp_smul, sub_neg_eq_add]
      simp [show ![true, true] = Function.update ![true, false] 1 true by decide]
      have hnz0 : w 0 + (n : ℂ) + 1 ≠ 0 := fun e ↦ by
        have h := congrArg Complex.re e; simp [w] at h; linarith
      have hnz1 : w 1 + (n : ℂ) + 1 ≠ 0 := fun e ↦ by
        have h := congrArg Complex.re e; simp [w] at h; linarith
      field_simp [hnz0, hnz1]
    have hB0_ft : (abaB w (-(n : ℂ)) (-1) (ket ![false, true])).ofLp ![true, true] =
        1 / (w 0 + n + 1) := by
      rw [abaB_def, monodromyMatrix_def, show List.finRange 2 = [0, 1] by decide,
        List.foldl_cons, one_mul, List.foldl_cons, List.foldl_nil, Matrix.mul_apply,
        Fin.sum_univ_two]
      simp only [LinearMap.add_apply, mul_apply_eq_comp,
        laxMatrix_apply, laxPolyMatrix_apply_zero_zero, laxPolyMatrix_apply_zero_one,
        laxPolyMatrix_apply_one_one, LinearMap.smul_apply,
        LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.id_apply,
        WithLp.ofLp_add, WithLp.ofLp_smul, sub_neg_eq_add]
      simp [show ![true, true] = Function.update ![false, true] 0 true by decide]
      have hnz1 : w 1 + (n : ℂ) + 1 ≠ 0 := fun e ↦ by
        have h := congrArg Complex.re e; simp [w] at h; linarith
      field_simp [hnz1]
    have hprod : (abaBProd w u (-1) refVacuum).ofLp ![true, true] =
        ((5 / 7 : ℂ) * (n : ℂ) + 23 / 14) / ((w 0 + n + 1) * (w 1 + n + 1)) := by
      rw [abaBProd_def, show List.finRange 2 = [0, 1] by decide, List.foldl_cons, one_mul,
        List.foldl_cons, List.foldl_nil, mul_apply_eq_comp]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hB1, map_add, map_smul, map_smul, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hB0_tf, hB0_ft]
      have hw0_nz : w 0 + (n : ℂ) + 1 ≠ 0 := fun e ↦ by
        have h := congrArg Complex.re e; simp [w] at h; linarith
      have hw1_nz : w 1 + (n : ℂ) + 1 ≠ 0 := fun e ↦ by
        have h := congrArg Complex.re e; simp [w] at h; linarith
      field_simp [hw0_nz, hw1_nz]
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hsc, hprod]
    have hcast : (((25 / 3 : ℂ) * ((n : ℂ) + 1 / 2) ^ 2 / ((w 0 + n) * (w 1 + n))) *
        (((5 / 7 : ℂ) * (n : ℂ) + 23 / 14) / ((w 0 + n + 1) * (w 1 + n + 1)))) =
        ((((25 / 3 : ℝ) * ((n : ℝ) + 1 / 2) ^ 2 / (((n : ℝ) + 1 / 10) * ((n : ℝ) + 1 / 5))) *
          (((5 / 7 : ℝ) * (n : ℝ) + 23 / 14) /
            (((n : ℝ) + 11 / 10) * ((n : ℝ) + 6 / 5))) : ℝ) : ℂ) := by
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast; ring
    rw [hcast, Complex.ofReal_re]
  simp_rw [hval] at hre
  have hcomp : Summable fun n : ℕ ↦ 5 / ((n : ℝ) + 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hre
    rw [div_mul_div_comm]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (n : ℝ)]
  have hdiv : Summable fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2) :=
    (hcomp.const_smul (1 / 5 : ℝ)).congr fun n ↦ by simp only [smul_eq_mul]; ring
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).mp (by
    simpa [one_div] using hdiv))

end ConvergenceObstructions

end Papers.arxiv_2510_14764

end
