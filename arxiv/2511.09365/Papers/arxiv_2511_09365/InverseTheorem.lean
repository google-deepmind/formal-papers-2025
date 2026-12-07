module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Mehtaab Sawhney, "Bounds for
   monochromatic solutions to $\{x+y,xy\}$", arXiv:2511.09365, https://arxiv.org/abs/2511.09365v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09365.InverseTheoremCaseB
public import Papers.arxiv_2511_09365.InverseTheoremClaim
public import Papers.arxiv_2511_09365.InverseTheoremReduction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Inverse Theorem for Bilinear-Product Correlations (Proposition 5.1)

This module proves Proposition 5.1 (`\label{main-sec3}`, lines 532–535) of Green and Sawhney
(`arXiv:2511.09365v2`) under standard Lean axioms, combining the Section 5.2 reduction steps
(`InverseTheoremReduction`), the refutation of Case 1 `\label{eq304a}` via `lem4point3` and Claim
`\label{gen-avg-tau}` (`InverseTheoremClaim`), and the deduction of the local logarithmic
$U^1$-norm bound in Case 2 `\label{eq304b}` (`InverseTheoremCaseB`).

## Main declarations

* `main_sec3`: Proposition 5.1 — bilinear-product correlation
  `\label{key-assump}` implies $\delta^{O(1)} \le \|f_1\|_{U^1_{\log}[N; \lambda V, H]}$ for
  $V = \lfloor \delta^{-C} \rfloor!$ and $H \le P_1^{1/8}$.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`), Section 5
(`Proposition 5.1`, lines 532–732): `main_sec3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset

private lemma pow_div_factorial_le_exp {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    y ^ n / (n.factorial : ℝ) ≤ Real.exp y := by
  have hsum := Real.sum_le_exp_of_nonneg hy (n + 1)
  have hterm : y ^ n / (n.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (n + 1), y ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i ↦ y ^ i / (i.factorial : ℝ)) (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))
  exact hterm.trans hsum

private lemma exp_ge_rpow_of_ge {u : ℝ} {m : ℕ} (_hm : 1 ≤ m)
    (hu : (2 * ((10 * m + 1).factorial : ℝ) : ℝ) ≤ u) :
    u ^ (10 * m) ≤ Real.exp u := by
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hpow := pow_div_factorial_le_exp hu_pos.le (10 * m + 1)
  have hdiv : ((10 * m + 1).factorial : ℝ) ≤ u := le_trans (by
    have hfac_nn : (0 : ℝ) ≤ ((10 * m + 1).factorial : ℝ) := by positivity
    linarith) hu
  have h1 : u ^ (10 * m) * u / ((10 * m + 1).factorial : ℝ) = u ^ (10 * m + 1) /
      ((10 * m + 1).factorial : ℝ) := by rw [pow_succ]
  have h2 : u ^ (10 * m) ≤ u ^ (10 * m) * (u / ((10 * m + 1).factorial : ℝ)) := by
    have hle1 : (1 : ℝ) ≤ u / ((10 * m + 1).factorial : ℝ) := (one_le_div (by positivity)).mpr hdiv
    exact le_mul_of_one_le_right (by positivity) hle1
  exact h2.trans ((by rw [mul_div_assoc', h1] : u ^ (10 * m) * (u / ((10 * m + 1).factorial : ℝ)) =
    u ^ (10 * m + 1) / ((10 * m + 1).factorial : ℝ)) ▸ hpow)

/-- Proposition 5.1 (`\label{main-sec3}`, lines 532–535, with the tacit proof-implicit
interval-ratio condition `(3 / 2) * P₁ ≤ P₂` from line 584): if $f_1, f_2 : \mathbb{N} \to
\mathbb{C}$ are $1$-bounded, $\mathcal{P}$ is the primes in $[P_1, P_2)$ with
$(3/2) P_1 \le P_2$, $\mathcal{P}' \subset [P'_1, P'_2)$ is a $k$-fold almost-prime product over
disjoint prime intervals $I_\ell \subset [P'_1, P'_2)$ satisfying
$\log\log\max(I_\ell) - \log\log\min(I_\ell) \ge k \delta^{-4.1}$, and
$\big|\mathbb{E}^{\log}_{n \in [N], p \in \mathcal{P}, p' \in \mathcal{P}'}
f_1(n + \lambda p p') f_2(\lambda n p p')\big| \ge \delta$, then
$\|f_1\|_{U^1_{\log}[N; \lambda V, H]} \ge \delta^{C_{\mathrm{pow}}}$ with
$V = \lfloor \delta^{-C_{\mathrm{inv}}} \rfloor!$ for any $1 \le H \le P_1^{1/8}$. -/
theorem main_sec3 :
    ∃ (C_inv C_pow : ℕ) (δ₀ : ℝ), 1 ≤ C_inv ∧ 1 ≤ C_pow ∧ 0 < δ₀ ∧ δ₀ < 1 / 2 ∧
      ∀ {δ : ℝ} {N k lam H : ℕ} {P₁ P₂ P'₁ P'₂ : ℝ} {a b : Fin k → ℕ} {f₁ f₂ : ℤ → ℂ},
        0 < δ → δ ≤ δ₀ → 1 ≤ k →
        (k : ℝ) ≤ Real.log (Real.log (N : ℝ)) →
        1 / δ ≤ Real.log (Real.log (N : ℝ)) →
        (k : ℝ) ≤ δ ^ (-10 : ℤ) →
        Real.exp (Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ))) ≤ P'₁ →
        P'₁ < P'₂ → P'₂ < P₁ → (3 / 2 : ℝ) * P₁ ≤ P₂ →
        P₂ < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
        P'₂ ^ 10 ≤ P₁ →
        1 ≤ lam → (lam : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
        (∀ p : ℕ, p.Prime → p ∣ lam → (p : ℝ) < P'₁) →
        (∀ ℓ, P'₁ ≤ (a ℓ : ℝ) ∧ (b ℓ : ℝ) < P'₂) →
        (∀ p' ∈ almostPrimeSet a b, P'₁ ≤ (p' : ℝ) ∧ (p' : ℝ) < P'₂) →
        (∀ ℓ, (k : ℝ) * δ ^ (-(41 / 10 : ℝ)) ≤
          Real.log (Real.log (b ℓ : ℝ)) - Real.log (Real.log (a ℓ : ℝ))) →
        Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a ℓ₁) (b ℓ₁)) (Set.Icc (a ℓ₂) (b ℓ₂))) →
        1 ≤ H → (H : ℝ) ≤ P₁ ^ (1 / 8 : ℝ) →
        IsOneBounded f₁ → IsOneBounded f₂ →
        δ ≤ ‖logAvg (intervalIcc N) (fun n ↦
          logAvg ((Finset.Ico ⌈P₁⌉₊ ⌈P₂⌉₊).filter Nat.Prime) (fun p ↦
            logAvg (almostPrimeSet a b) (fun p' ↦
              f₁ ((n : ℤ) + (lam : ℤ) * (p : ℤ) * (p' : ℤ)) *
                f₂ ((lam : ℤ) * (n : ℤ) * (p : ℤ) * (p' : ℤ)))))‖ →
        δ ^ C_pow ≤ u1LogNorm N (lam * (⌊δ ^ (-(C_inv : ℝ))⌋₊).factorial) H f₁ := by
  obtain ⟨X₀, c_maj, C_avg, C_per, B_per, C_sup, C_h_fn, C_ginf_fn, B_ginf_fn, C_ghat_fn,
    hX₀, hc_maj, hC_avg, hC_per, hB_per, hC_sup, hC_fn, hdecomp⟩ := lem4point3
  let c_fourier : ℝ := 1 / (4 * (genAvgC₁ : ℝ))
  have hc0 : 0 < c_fourier := by
    have := one_le_genAvgC₁; positivity
  have hc1 : c_fourier < 1 := by
    have h1 : (1 : ℝ) ≤ (genAvgC₁ : ℝ) := by exact_mod_cast one_le_genAvgC₁
    dsimp [c_fourier]; rw [div_lt_one (by positivity)]; linarith
  obtain ⟨hC_h, hC_ginf, hB_ginf, hC_ghat⟩ := hC_fn hc0 hc1
  let C_h : ℝ := C_h_fn c_fourier
  let C_ginf : ℝ := C_ginf_fn c_fourier
  let B_ginf : ℝ := B_ginf_fn c_fourier
  let C_ghat : ℝ := C_ghat_fn c_fourier
  let C₂ : ℕ := max (Nat.ceil B_ginf + 1) (208 * genAvgC₁)
  have hC₂_ge1 : 1 ≤ C₂ :=
    (by have := one_le_genAvgC₁; omega : 1 ≤ 208 * genAvgC₁).trans (le_max_right _ _)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_half, hstep1⟩ := key_assump_to_dyadic_X
  obtain ⟨c_304, δ₂, hc_304, hδ₂_pos, hδ₂_half, hstep2⟩ :=
    dyadic_X_to_eq304a_or_eq304b hc_maj hC_avg
  let C_diff : ℝ := C_avg + C_per
  have hC_diff : 0 < C_diff := by positivity
  obtain ⟨δ₃, hδ₃_pos, hδ₃_half, hstep3⟩ :=
    eq304a_to_eq306e hc_304 hC_diff hB_per hC₂_ge1
  obtain ⟨δ₄, hδ₄_pos, hδ₄_half, hrefute⟩ :=
    refute_eq306e (by positivity : 0 < c_304 / 16) hC_h hC_ginf hB_ginf hC_ghat C₂ le_rfl
  obtain ⟨C_inv, C_pow, δ₅, hC_inv_ge1, hC_pow_ge1, hδ₅_pos, hδ₅_half, hcaseB⟩ :=
    case_eq304b_implies_u1LogNorm C_per B_per C_sup c_304 hC_per hB_per hC_sup hc_304 C₂ hC₂_ge1
  let U_req : ℝ := max (Real.log X₀ + 10) (2 * ((10 * C₂ + 1).factorial : ℝ))
  have hU_req_pos : 0 < U_req := by
    have hlogX₀_pos : 0 < Real.log X₀ := Real.log_pos (by linarith only [hX₀])
    exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let δ₀ : ℝ :=
    min (min (min δ₁ δ₂) (min δ₃ δ₄))
      (min δ₅ (min ((1 / 10 : ℝ) ^ (20 : ℕ)) (U_req ^ (-10 : ℝ))))
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_half : δ₀ < 1 / 2 :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by
      norm_num)))
  refine ⟨C_inv, C_pow, δ₀, hC_inv_ge1, hC_pow_ge1, hδ₀_pos, hδ₀_half, ?_⟩
  intro δ N k lam H P₁ P₂ P'₁ P'₂ a b f₁ f₂ hδ0 hδ hk hk_log hinvδ hk_δ
    hP'₁ hP'₁₂ hP'₂P₁ hP₁₂ hP₂ hP'₂_10 hlam1 hlamX hlam_prime hab_range hp'_range
    hab_log hdisj hH1 hH_le hf₁ hf₂ hkey
  have hδ_1 : δ ≤ δ₁ :=
    hδ.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ_2 : δ ≤ δ₂ :=
    hδ.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ_3 : δ ≤ δ₃ :=
    hδ.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_4 : δ ≤ δ₄ :=
    hδ.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ_5 : δ ≤ δ₅ := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_20 : δ ≤ (1 / 10 : ℝ) ^ (20 : ℕ) :=
    hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_10 : δ ≤ (1 / 10 : ℝ) := hδ_20.trans (by norm_num)
  have hδ_U : δ ≤ U_req ^ (-10 : ℝ) :=
    hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨X, I_p, hPX, hXP₂, hIp_sub, hIp_ne, hIp_sum, hIp_bd⟩ :=
    hstep1 hδ0 hδ_1 hk hk_log hinvδ hk_δ hP'₁ hP'₁₂ hP'₂P₁ hP₁₂ hP₂ hP'₂_10
      hlam1 hlamX hab_range hab_log hdisj hf₁ hf₂ hkey
  obtain ⟨_, _, _, _, ha_props, _⟩ := inv_thm_param_bounds hδ0 hδ_20 hk hk_log hinvδ
    hP'₁ hP'₂P₁ (hPX.trans hXP₂) hP₂ hab_range hab_log
  have hu_ge : U_req ≤ (Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ) := by
    have hinv_ge : U_req ^ (10 : ℝ) ≤ 1 / δ := by
      rw [one_div, le_inv_comm₀ (by positivity) hδ0]
      calc δ ≤ U_req ^ (-10 : ℝ) := hδ_U
        _ = (U_req ^ (10 : ℝ))⁻¹ := Real.rpow_neg hU_req_pos.le 10
    have h1 : U_req = (U_req ^ (10 : ℝ)) ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_mul hU_req_pos.le]; norm_num
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) (hinv_ge.trans hinvδ) (by norm_num)
  have hu_X₀ : Real.log X₀ + 10 ≤ (Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ) :=
    (le_max_left _ _).trans hu_ge
  have hu_fac :
      2 * ((10 * C₂ + 1).factorial : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ) :=
    (le_max_right _ _).trans hu_ge
  have hloglogN_pos : 0 < Real.log (Real.log (N : ℝ)) :=
    lt_of_lt_of_le (one_div_pos.mpr hδ0) hinvδ
  have hP'₁_X₀ : X₀ ≤ P'₁ := by
    have hX₀_pos : 0 < X₀ := by linarith only [hX₀]
    have hlog_lt : Real.log X₀ ≤ Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ)) :=
      (by linarith only [hu_X₀] :
        Real.log X₀ ≤ (Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ)).trans
        (by linarith [Real.add_one_le_exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ))])
    calc X₀ = Real.exp (Real.log X₀) := (Real.exp_log hX₀_pos).symm
      _ ≤ Real.exp (Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ))) :=
          Real.exp_le_exp.mpr hlog_lt
      _ ≤ P'₁ := hP'₁
  have hP'₁_pos : 0 < P'₁ := lt_of_lt_of_le (by linarith only [hX₀]) hP'₁_X₀
  have hP₁_pos : 0 < P₁ := by linarith only [hP'₁_pos, hP'₁₂, hP'₂P₁]
  have hP₁_lt_P₂ : P₁ < P₂ := by linarith only [hP₁_pos, hP₁₂]
  have hX_ge : X₀ ≤ X := by linarith only [hP'₁_X₀, hP'₁₂, hP'₂P₁, hPX]
  let Q : ℕ := ⌊δ ^ (-(C₂ : ℝ))⌋₊
  have hQ_ge3 : 3 ≤ Q := by
    refine Nat.le_floor ?_
    have hinv10 : (10 : ℝ) ≤ δ⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hδ0]; linarith only [hδ_10]
    have hC2_1 : (1 : ℝ) ≤ (C₂ : ℝ) := by exact_mod_cast hC₂_ge1
    calc (3 : ℝ) ≤ 10 := by norm_num
      _ ≤ δ⁻¹ := hinv10
      _ = (δ⁻¹) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (δ⁻¹) ^ (C₂ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hC2_1
      _ = δ ^ (-(C₂ : ℝ)) := by
          rw [← Real.rpow_neg_one δ, ← Real.rpow_mul hδ0.le]; norm_num
  have hQ_ge1 : 1 ≤ Q := by omega
  have hQ_le_logX : (Q : ℝ) ≤ Real.log X := by
    have hQ_r : (Q : ℝ) ≤ δ ^ (-(C₂ : ℝ)) := Nat.floor_le (by positivity)
    have h1 : δ ^ (-1 : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by
      rwa [Real.rpow_neg_one, ← one_div]
    have hδ_pow : δ ^ (-(C₂ : ℝ)) ≤
        ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ)) ^ (10 * C₂) := by
      calc δ ^ (-(C₂ : ℝ)) = (δ ^ (-1 : ℝ)) ^ (C₂ : ℕ) := by
            rw [← Real.rpow_natCast (δ ^ (-1 : ℝ)) C₂, ← Real.rpow_mul hδ0.le]; simp
        _ ≤ (Real.log (Real.log (N : ℝ))) ^ C₂ := pow_le_pow_left₀ (by positivity) h1 C₂
        _ = ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ)) ^ (10 * C₂) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hloglogN_pos.le]
            congr 1; push_cast; ring
    have hexp_t : ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ)) ^ (10 * C₂) ≤
        Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ)) :=
      exp_ge_rpow_of_ge hC₂_ge1 hu_fac
    have hlogP'₁ : Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ)) ≤ Real.log P'₁ := by
      have h := Real.log_le_log (Real.exp_pos _) hP'₁
      rwa [Real.log_exp] at h
    exact hQ_r.trans (hδ_pow.trans (hexp_t.trans (hlogP'₁.trans
      (Real.log_le_log hP'₁_pos (by linarith only [hP'₁₂, hP'₂P₁, hPX])))))
  obtain ⟨tildeLam, htilde_nn, htilde_maj, htilde_avg, hdecomp_c⟩ := hdecomp hX_ge
  obtain ⟨lamPer, h, m, g, hper, hshort, hdyad, hsup, hgbdd, hsub_eq, hh_bd, hginf_bd, hghat_bd⟩ :=
    hdecomp_c hc0 hc1 hQ_ge1 hQ_le_logX
  have hcase := hstep2 hδ0 hδ_2 hk hk_log hinvδ hk_δ hP'₁ hP'₁₂ hP'₂P₁ hP₁_lt_P₂ hP₂ hP'₂_10
    hlam1 hlamX hab_range hab_log hdisj hf₁ hPX hXP₂ hIp_sub hIp_ne hIp_sum hIp_bd
    htilde_nn htilde_maj htilde_avg (lamPer := lamPer)
  rcases hcase with h304a | h304b
  · exfalso
    let ψ : ℤ → ℝ := fun z ↦ tildeLam z - lamPer z
    have hlogQ_ge1 : 1 ≤ Real.log (Q : ℝ) := by
      have hQ_exp1 : Real.exp 1 ≤ (Q : ℝ) := by
        have h3 : (3 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge3
        linarith only [Real.exp_one_lt_d9, h3]
      have h1 := Real.log_le_log (Real.exp_pos 1) hQ_exp1
      rwa [Real.log_exp] at h1
    have hlogQ_pow1 : 1 ≤ (Real.log (Q : ℝ)) ^ B_per :=
      Real.one_le_rpow hlogQ_ge1 (by linarith only [hB_per])
    have hψ_avg : (unifAvg (dyadicInterval X) (fun x ↦ ((|ψ (x : ℤ)| : ℝ) : ℂ))).re ≤
        C_diff * (Real.log (Q : ℝ)) ^ B_per := by
      have htri_avg :
          (unifAvg (dyadicInterval X) (fun x ↦ ((|ψ (x : ℤ)| : ℝ) : ℂ))).re ≤
            (unifAvg (dyadicInterval X) (fun x ↦ (tildeLam (x : ℤ) : ℂ))).re +
              (unifAvg (dyadicInterval X) (fun x ↦ ((|lamPer (x : ℤ)| : ℝ) : ℂ))).re := by
        simp only [unifAvg_ofReal_re_eq]
        have hsum_le :
            ∑ x ∈ dyadicInterval X, |ψ (x : ℤ)| ≤
              (∑ x ∈ dyadicInterval X, tildeLam (x : ℤ)) +
                ∑ x ∈ dyadicInterval X, |lamPer (x : ℤ)| := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          dsimp [ψ]
          calc |tildeLam (x : ℤ) - lamPer (x : ℤ)|
              ≤ |tildeLam (x : ℤ)| + |lamPer (x : ℤ)| := abs_sub _ _
            _ = tildeLam (x : ℤ) + |lamPer (x : ℤ)| := by rw [abs_of_nonneg (htilde_nn _)]
        calc ((dyadicInterval X).card : ℝ)⁻¹ * ∑ x ∈ dyadicInterval X, |ψ (x : ℤ)|
            ≤ ((dyadicInterval X).card : ℝ)⁻¹ *
                ((∑ x ∈ dyadicInterval X, tildeLam (x : ℤ)) +
                  ∑ x ∈ dyadicInterval X, |lamPer (x : ℤ)|) := by gcongr
          _ = _ := by ring
      have hC_avg_le : C_avg ≤ C_avg * (Real.log (Q : ℝ)) ^ B_per :=
        le_mul_of_one_le_right hC_avg.le hlogQ_pow1
      dsimp [C_diff]
      linarith only [htri_avg, htilde_avg, hdyad, hC_avg_le]
    obtain ⟨j₁, j₂, a_I, b_I, hj₁, hj₂, hj₁_ne, hj₂_ne, _, _, _, _,
        _, hab_lt, _, hlen_ge, heq306e⟩ :=
      hstep3 hδ0 hδ_3 hk hk_log hinvδ hk_δ hP'₁ hP'₁₂ hP'₂P₁ hP₁_lt_P₂ hP₂ hP'₂_10
        hlam1 hlamX hab_range hab_log hdisj hf₁ hPX hXP₂ hψ_avg h304a
    obtain ⟨_, hunion, _⟩ := subdyadic_tuple_props hk
      (fun ℓ ↦ (ha_props ℓ).1) (fun ℓ ↦ (ha_props ℓ).2.1) hdisj
    have hp₁_bd : ∀ p ∈ almostPrimeSubblock a b j₁, (p : ℝ) ≤ P'₂ := fun p hp ↦ by
      have hj₁_mem : j₁ ∈ Fintype.piFinset fun ℓ ↦ Finset.range (subdyadicSteps k (a ℓ) (b ℓ)) :=
        Fintype.mem_piFinset.mpr fun ℓ ↦ Finset.mem_range.mpr (hj₁ ℓ)
      have hp_set : p ∈ almostPrimeSet a b := hunion ▸ Finset.mem_biUnion.mpr ⟨j₁, hj₁_mem, hp⟩
      exact (hp'_range p hp_set).2.le
    have hp₂_bd : ∀ p ∈ almostPrimeSubblock a b j₂, (p : ℝ) ≤ P'₂ := fun p hp ↦ by
      have hj₂_mem : j₂ ∈ Fintype.piFinset fun ℓ ↦ Finset.range (subdyadicSteps k (a ℓ) (b ℓ)) :=
        Fintype.mem_piFinset.mpr fun ℓ ↦ Finset.mem_range.mpr (hj₂ ℓ)
      have hp_set : p ∈ almostPrimeSet a b := hunion ▸ Finset.mem_biUnion.mpr ⟨j₂, hj₂_mem, hp⟩
      exact (hp'_range p hp_set).2.le
    exact hrefute hδ0 hδ_4 hk hk_log hinvδ hk_δ hP'₁ hP'₁₂ hP'₂P₁ hP₁_lt_P₂ hP₂ hP'₂_10
      hlam1 hlamX hPX hXP₂ hab_range (fun ℓ ↦ ⟨(ha_props ℓ).1, (ha_props ℓ).2.1⟩) hdisj
      hj₁ hj₂ hj₁_ne hj₂_ne hp₁_bd hp₂_bd hlen_ge hab_lt hf₁
      hgbdd hsub_eq hh_bd hginf_bd hghat_bd heq306e
  · exact hcaseB hδ0 hδ_5 hk hk_log hinvδ hk_δ hP'₁ hP'₁₂ hP'₂P₁ hP₁_lt_P₂ hP₂ hP'₂_10
      hlam1 hlamX hlam_prime hab_range hab_log hdisj hPX hXP₂ hH1 hH_le hf₁
      hper hshort hdyad hsup h304b

end Papers.arxiv_2511_09365
