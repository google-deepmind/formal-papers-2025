module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Fuchs, "The Fejér-Dirichlet Lift:
   Entire Functions and $ζ$-Factorization Identities", arXiv:2509.12297 (v1),
   https://arxiv.org/abs/2509.12297v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12297.FejerKernelBounds

import Mathlib.Analysis.Calculus.Taylor

/-!
# Uniform Derivative Bounds and Local Quadratic Taylor Expansions for `phiReal`

This module establishes uniform $C^3$ and $C^4$ derivative estimates for `phiReal · i` on
compact neighborhoods of integers (`lem:uniform-summability`, Master Taylor bound, and the
denominator-based bound used in `lem:third-derivative-uniform`), together with the repaired local
Taylor expansions around integers (`lem:second-derivatives` with $O(|\eta|^3)$ remainder for
$i \nmid m$ and $O(\eta^4)$ remainder for $i \mid m$).

## Main declarations

* `Papers.arxiv_2509_12297.abs_iteratedDeriv_phiReal_le_of_sin_ge`: uniform $C^3$ derivative
  bounds under $1 / (B i) \le |\sin(\pi x / i)|$ (used in `lem:third-derivative-uniform`).
* `Papers.arxiv_2509_12297.abs_iteratedDeriv_phiReal_le_of_dist_le`: uniform $C^3$ bound on
  $|x - m| \le \varepsilon$ ($\varepsilon < 1/2$) across all $i \ge 2$.
* `Papers.arxiv_2509_12297.exists_iteratedDeriv_four_phiReal_bound_of_dvd`: uniform $C^4$ bound
  for $i \mid m$ on $|x - m| \le 1/2$.
* `Papers.arxiv_2509_12297.exists_taylor_uniform_bound_phiReal`: Master Taylor bound.
* `Papers.arxiv_2509_12297.exists_uniform_deriv_bound_phiReal`: `lem:uniform-summability`.
* `Papers.arxiv_2509_12297.phiReal_add_sub_quadratic_of_not_dvd`: repaired
  `lem:second-derivatives` item 1 with $O(|\eta|^3)$ remainder.
* `Papers.arxiv_2509_12297.phiReal_add_sub_quadratic_of_dvd`: `lem:second-derivatives` item 2
  with $O(\eta^4)$ remainder.

## Source correspondence (`arXiv:2509.12297v1`)

* Appendices D--F (`app:standard-tools`, `app:real-zero-original`, `app:real-zero-fsharp`):
  Master Taylor bound, `lem:uniform-summability`, `lem:second-derivatives`, and derivative
  estimates for `lem:third-derivative-uniform`.

## Formalization Notes

* In `lem:second-derivatives` item 1 (`fejer_kernel_lift.tex` L2570) and `app:standard-tools`
  (L2099), `phiReal_add_sub_quadratic_of_not_dvd` proves the sharp $O(|\eta|^3)$ Taylor bound for
  $i \nmid m$ (witnessed not to be $O(\eta^4)$ at $m = 2, i = 3$ in `ErrataDetails.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2509_12297

open Complex Real Finset Filter Set
open scoped Topology

private lemma hasDerivAt_sin_pi_sq_u (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (π * t) ^ 2) (π * Real.sin (2 * π * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ π * t) π x := by
    simpa using (hasDerivAt_id' x).const_mul π
  have hsq := hlin.sin.pow 2
  convert hsq using 1
  rw [show 2 * π * x = 2 * (π * x) by ring, Real.sin_two_mul]
  ring

private lemma gInv_derivs {i : ℕ} (hi : 1 ≤ i) {x : ℝ} (hsin : Real.sin (π * x / (i : ℝ)) ≠ 0) :
    let g : ℝ → ℝ := fun t ↦ (Real.sin (π * t / (i : ℝ)) ^ 2)⁻¹
    ContDiffAt ℝ 3 g x ∧
      g x = (Real.sin (π * x / (i : ℝ)) ^ 2)⁻¹ ∧
      deriv g x = -(2 * π / (i : ℝ)) * Real.cos (π * x / (i : ℝ)) *
        (Real.sin (π * x / (i : ℝ)) ^ 3)⁻¹ ∧
      iteratedDeriv 2 g x = (π / (i : ℝ)) ^ 2 *
        (4 * Real.cos (π * x / (i : ℝ)) ^ 2 + 2) * (Real.sin (π * x / (i : ℝ)) ^ 4)⁻¹ ∧
      iteratedDeriv 3 g x = -(π / (i : ℝ)) ^ 3 *
        (8 * Real.cos (π * x / (i : ℝ)) * (2 + Real.cos (π * x / (i : ℝ)) ^ 2)) *
          (Real.sin (π * x / (i : ℝ)) ^ 5)⁻¹ := by
  intro g
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_ne : ∀ y : ℝ, Real.sin (π * y / (i : ℝ)) ≠ 0 → ContDiffAt ℝ 3 g y := fun y hy ↦ by
    have hcd : ContDiffAt ℝ 3 (fun t ↦ Real.sin (π * t / (i : ℝ)) ^ 2) y := by fun_prop
    exact hcd.inv (pow_ne_zero 2 hy)
  let s : ℝ → ℝ := fun t ↦ Real.sin (π * t / (i : ℝ))
  let c : ℝ → ℝ := fun t ↦ Real.cos (π * t / (i : ℝ))
  let a : ℝ := π / (i : ℝ)
  have hs_hd : ∀ y : ℝ, HasDerivAt s (a * c y) y := fun y ↦ by
    have hl : HasDerivAt (fun t : ℝ ↦ π * t / (i : ℝ)) a y := by
      simpa [a, mul_div_assoc] using ((hasDerivAt_id' y).const_mul π).div_const (i : ℝ)
    convert hl.sin using 1; ring
  have hc_hd : ∀ y : ℝ, HasDerivAt c (-a * s y) y := fun y ↦ by
    have hl : HasDerivAt (fun t : ℝ ↦ π * t / (i : ℝ)) a y := by
      simpa [a, mul_div_assoc] using ((hasDerivAt_id' y).const_mul π).div_const (i : ℝ)
    convert hl.cos using 1; ring
  have hpow_hd : ∀ (n : ℕ) (y : ℝ), s y ≠ 0 →
      HasDerivAt (fun t ↦ (s t ^ n)⁻¹) (-(n : ℝ) * a * c y * (s y ^ (n + 1))⁻¹) y := by
    intro n y hy
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [pow_zero, inv_one, Nat.cast_zero, neg_zero, zero_mul]
      exact hasDerivAt_const y 1
    · have hp : HasDerivAt (fun t ↦ s t ^ n) ((n : ℝ) * s y ^ (n - 1) * (a * c y)) y :=
        (hs_hd y).pow n
      have hinv := hp.inv (pow_ne_zero n hy)
      convert hinv using 1
      have hns : s y ^ n = s y ^ (n - 1) * s y := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [hns]
      field_simp [hy]
      have hpow2 : s y ^ (n + 1) = s y ^ (n - 1) * s y ^ 2 := by
        rw [← pow_add, show n - 1 + 2 = n + 1 by omega]
      rw [hpow2]
      ring
  have hd1 : ∀ y : ℝ, s y ≠ 0 → deriv g y =
      -(2 * a) * c y * (s y ^ 3)⁻¹ := fun y hy ↦ by
    change deriv (fun t ↦ (s t ^ 2)⁻¹) y = _
    rw [(hpow_hd 2 y hy).deriv]
    norm_num
  have hd1_hd : ∀ y : ℝ, s y ≠ 0 →
      HasDerivAt (fun t ↦ -(2 * a) * c t * (s t ^ 3)⁻¹)
        (a ^ 2 * (4 * c y ^ 2 + 2) * (s y ^ 4)⁻¹) y := fun y hy ↦ by
    have hp := (hc_hd y).const_mul (-(2 * a))
    have hq := hpow_hd 3 y hy
    convert hp.mul hq using 1
    have hcs := Real.cos_sq_add_sin_sq (π * y / (i : ℝ))
    have hs2 : s y ^ 2 = 1 - c y ^ 2 := by change Real.sin _ ^ 2 = 1 - Real.cos _ ^ 2; linarith
    have hs4 : s y ^ (3 + 1) = s y ^ 4 := rfl
    rw [hs4]
    have hpow4 : (s y ^ 3)⁻¹ = s y * (s y ^ 4)⁻¹ := by
      have h4 : s y ^ 4 = s y ^ 3 * s y := by ring
      rw [h4]
      field_simp [hy]
    rw [hpow4]
    have hcalc : -(2 * a) * (-a * s y) * (s y * (s y ^ 4)⁻¹) +
          -(2 * a) * c y * (-((3 : ℕ) : ℝ) * a * c y * (s y ^ 4)⁻¹) =
        a ^ 2 * (4 * c y ^ 2 + 2) * (s y ^ 4)⁻¹ := by
      calc -(2 * a) * (-a * s y) * (s y * (s y ^ 4)⁻¹) +
            -(2 * a) * c y * (-((3 : ℕ) : ℝ) * a * c y * (s y ^ 4)⁻¹)
        _ = (2 * a ^ 2 * s y ^ 2 + 6 * a ^ 2 * c y ^ 2) * (s y ^ 4)⁻¹ := by norm_num; ring
        _ = (2 * a ^ 2 * (1 - c y ^ 2) + 6 * a ^ 2 * c y ^ 2) * (s y ^ 4)⁻¹ := by rw [hs2]
        _ = a ^ 2 * (4 * c y ^ 2 + 2) * (s y ^ 4)⁻¹ := by ring
    exact hcalc.symm
  have hopen : IsOpen {y : ℝ | s y ≠ 0} :=
    isOpen_ne.preimage (by dsimp [s]; fun_prop)
  have hx_mem : x ∈ {y : ℝ | s y ≠ 0} := hsin
  have hd2 : ∀ y : ℝ, s y ≠ 0 → iteratedDeriv 2 g y =
      a ^ 2 * (4 * c y ^ 2 + 2) * (s y ^ 4)⁻¹ := fun y hy ↦ by
    have hev : deriv g =ᶠ[𝓝 y] fun t ↦ -(2 * a) * c t * (s t ^ 3)⁻¹ := by
      filter_upwards [hopen.mem_nhds hy] with t ht
      exact hd1 t ht
    rw [iteratedDeriv_succ', iteratedDeriv_one, hev.deriv_eq, (hd1_hd y hy).deriv]
  have hd2_hd : HasDerivAt (fun t ↦ a ^ 2 * (4 * c t ^ 2 + 2) * (s t ^ 4)⁻¹)
      (-(a ^ 3) * (8 * c x * (2 + c x ^ 2)) * (s x ^ 5)⁻¹) x := by
    have h4c : HasDerivAt (fun t ↦ a ^ 2 * (4 * c t ^ 2 + 2))
        (a ^ 2 * (8 * c x * (-a * s x))) x := by
      have hc2 := (hc_hd x).pow 2
      convert ((hc2.const_mul 4).add_const 2).const_mul (a ^ 2) using 1
      ring
    have hq := hpow_hd 4 x hsin
    convert h4c.mul hq using 1
    have hcs := Real.cos_sq_add_sin_sq (π * x / (i : ℝ))
    have hs2 : s x ^ 2 = 1 - c x ^ 2 := by change Real.sin _ ^ 2 = 1 - Real.cos _ ^ 2; linarith
    have hs5 : s x ^ (4 + 1) = s x ^ 5 := rfl
    rw [hs5]
    have hpow5 : (s x ^ 4)⁻¹ = s x * (s x ^ 5)⁻¹ := by
      have h5 : s x ^ 5 = s x ^ 4 * s x := by ring
      rw [h5]
      field_simp [hsin]
    rw [hpow5]
    have hcalc : a ^ 2 * (8 * c x * (-a * s x)) * (s x * (s x ^ 5)⁻¹) +
          a ^ 2 * (4 * c x ^ 2 + 2) * (-((4 : ℕ) : ℝ) * a * c x * (s x ^ 5)⁻¹) =
        -(a ^ 3) * (8 * c x * (2 + c x ^ 2)) * (s x ^ 5)⁻¹ := by
      calc a ^ 2 * (8 * c x * (-a * s x)) * (s x * (s x ^ 5)⁻¹) +
            a ^ 2 * (4 * c x ^ 2 + 2) * (-((4 : ℕ) : ℝ) * a * c x * (s x ^ 5)⁻¹)
        _ = -(a ^ 3) * (8 * c x * s x ^ 2 + 16 * c x ^ 3 + 8 * c x) * (s x ^ 5)⁻¹ := by
              norm_num; ring
        _ = -(a ^ 3) * (8 * c x * (1 - c x ^ 2) + 16 * c x ^ 3 + 8 * c x) *
              (s x ^ 5)⁻¹ := by rw [hs2]
        _ = -(a ^ 3) * (8 * c x * (2 + c x ^ 2)) * (s x ^ 5)⁻¹ := by ring
    exact hcalc.symm
  have hd3_ev : iteratedDeriv 2 g =ᶠ[𝓝 x] fun t ↦ a ^ 2 * (4 * c t ^ 2 + 2) * (s t ^ 4)⁻¹ := by
    filter_upwards [hopen.mem_nhds hx_mem] with y hy
    exact hd2 y hy
  have hd3 : iteratedDeriv 3 g x =
      -(a ^ 3) * (8 * c x * (2 + c x ^ 2)) * (s x ^ 5)⁻¹ := by
    rw [iteratedDeriv_succ, hd3_ev.deriv_eq]
    exact hd2_hd.deriv
  refine ⟨hs_ne x hsin, rfl, ?_, ?_, ?_⟩
  · have h := hd1 x hsin; dsimp [a, c, s] at h; convert h using 1; ring
  · have h := hd2 x hsin; dsimp [a, c, s] at h; convert h using 1
  · have h := hd3; dsimp [a, c, s] at h; convert h using 1

/-- Explicit derivative bounds for $\phi_i^{(k)}(x)$ ($k \le 3$) at points $x$ satisfying
$1 / (B i) \le |\sin(\pi x / i)|$ (`lem:third-derivative-uniform` and `lem:uniform-summability`). -/
theorem abs_iteratedDeriv_phiReal_le_of_sin_ge {i : ℕ} (hi : 1 ≤ i) {x B : ℝ} (hB : 0 < B)
    (hsin : 1 / (B * (i : ℝ)) ≤ |Real.sin (π * x / (i : ℝ))|) :
    |phiReal x i| ≤ B ^ 2 ∧
      |deriv (fun t ↦ phiReal t i) x| ≤ π * B ^ 2 + 2 * π * B ^ 3 ∧
      |iteratedDeriv 2 (fun t ↦ phiReal t i) x| ≤
        2 * π ^ 2 * B ^ 2 + 4 * π ^ 2 * B ^ 3 + 6 * π ^ 2 * B ^ 4 ∧
      |iteratedDeriv 3 (fun t ↦ phiReal t i) x| ≤
        π ^ 3 * (4 * B ^ 2 + 12 * B ^ 3 + 18 * B ^ 4 + 24 * B ^ 5) := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
  have hsin_ne : Real.sin (π * x / (i : ℝ)) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hsin
    have hpos : 0 < 1 / (B * (i : ℝ)) := by positivity
    linarith
  let f : ℝ → ℝ := fun t ↦ Real.sin (π * t) ^ 2
  let g : ℝ → ℝ := fun t ↦ (Real.sin (π * t / (i : ℝ)) ^ 2)⁻¹
  have hsin_open : IsOpen {t : ℝ | Real.sin (π * t / (i : ℝ)) ≠ 0} :=
    isOpen_ne.preimage (by fun_prop)
  have hev : (fun t ↦ phiReal t i) =ᶠ[𝓝 x] fun t ↦ ((i : ℝ) ^ 2)⁻¹ * (f t * g t) := by
    filter_upwards [hsin_open.mem_nhds hsin_ne] with t ht
    rw [phiReal_eq_sin_div_sq hi ht]
    dsimp [f, g]
    ring
  obtain ⟨hg_cd, hg0, hg1, hg2, hg3⟩ := gInv_derivs hi hsin_ne
  have hf_cd : ContDiff ℝ 3 f := by dsimp [f]; fun_prop
  have hsin_inv : |Real.sin (π * x / (i : ℝ))|⁻¹ ≤ B * (i : ℝ) := by
    have hmul : 1 ≤ |Real.sin (π * x / (i : ℝ))| * (B * (i : ℝ)) :=
      (div_le_iff₀ (by positivity)).mp hsin
    rw [inv_eq_one_div]
    exact (div_le_iff₀ (abs_pos.mpr hsin_ne)).mpr (by linarith)
  have hsin_pow_inv : ∀ k : ℕ, |(Real.sin (π * x / (i : ℝ)) ^ k)⁻¹| ≤ (B * (i : ℝ)) ^ k :=
    fun k ↦ by
      rw [abs_inv, abs_pow, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) hsin_inv k
  have hcos_bd : |Real.cos (π * x / (i : ℝ))| ≤ 1 := Real.abs_cos_le_one _
  have hg0_bd : |g x| ≤ B ^ 2 * (i : ℝ) ^ 2 := by
    dsimp [g]
    exact (hsin_pow_inv 2).trans_eq (by ring)
  have hg1_bd : |deriv g x| ≤ 2 * π * B ^ 3 * (i : ℝ) ^ 2 := by
    rw [hg1, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity)]
    calc 2 * π / (i : ℝ) * |Real.cos (π * x / (i : ℝ))| *
          |(Real.sin (π * x / (i : ℝ)) ^ 3)⁻¹|
      _ ≤ 2 * π / (i : ℝ) * 1 * (B * (i : ℝ)) ^ 3 := by gcongr; exact hsin_pow_inv 3
      _ = 2 * π * B ^ 3 * (i : ℝ) ^ 2 := by field_simp [hi_pos.ne']
  have hg2_bd : |iteratedDeriv 2 g x| ≤ 6 * π ^ 2 * B ^ 4 * (i : ℝ) ^ 2 := by
    rw [hg2, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    have h4c : |4 * Real.cos (π * x / (i : ℝ)) ^ 2 + 2| ≤ 6 := by
      have hc2 : Real.cos (π * x / (i : ℝ)) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcos_bd 2
      rw [abs_of_nonneg (by positivity)]
      linarith
    calc (π / (i : ℝ)) ^ 2 * |4 * Real.cos (π * x / (i : ℝ)) ^ 2 + 2| *
          |(Real.sin (π * x / (i : ℝ)) ^ 4)⁻¹|
      _ ≤ (π / (i : ℝ)) ^ 2 * 6 * (B * (i : ℝ)) ^ 4 := by gcongr; exact hsin_pow_inv 4
      _ = 6 * π ^ 2 * B ^ 4 * (i : ℝ) ^ 2 := by field_simp [hi_pos.ne']
  have hg3_bd : |iteratedDeriv 3 g x| ≤ 24 * π ^ 3 * B ^ 5 * (i : ℝ) ^ 2 := by
    rw [hg3, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    have h8c : |8 * Real.cos (π * x / (i : ℝ)) * (2 + Real.cos (π * x / (i : ℝ)) ^ 2)| ≤ 24 := by
      have hc2 : Real.cos (π * x / (i : ℝ)) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcos_bd 2
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 + Real.cos (π * x / (i : ℝ)) ^ 2)]
      nlinarith [hcos_bd, abs_nonneg (Real.cos (π * x / (i : ℝ)))]
    calc (π / (i : ℝ)) ^ 3 * |8 * Real.cos (π * x / (i : ℝ)) *
          (2 + Real.cos (π * x / (i : ℝ)) ^ 2)| * |(Real.sin (π * x / (i : ℝ)) ^ 5)⁻¹|
      _ ≤ (π / (i : ℝ)) ^ 3 * 24 * (B * (i : ℝ)) ^ 5 := by gcongr; exact hsin_pow_inv 5
      _ = 24 * π ^ 3 * B ^ 5 * (i : ℝ) ^ 2 := by field_simp [hi_pos.ne']
  have hf0_bd : |f x| ≤ 1 := by
    dsimp [f]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact Real.sin_sq_le_one _
  have hf1_eq : deriv f x = π * Real.sin (2 * π * x) := (hasDerivAt_sin_pi_sq_u x).deriv
  have hf1_bd : |deriv f x| ≤ π := by
    rw [hf1_eq, abs_mul, abs_of_pos Real.pi_pos]
    exact mul_le_of_le_one_right Real.pi_pos.le (Real.abs_sin_le_one _)
  have hf2_eq : iteratedDeriv 2 f x = 2 * π ^ 2 * Real.cos (2 * π * x) := by
    have h1 : deriv f = fun t ↦ π * Real.sin (2 * π * t) :=
      funext fun t ↦ (hasDerivAt_sin_pi_sq_u t).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_one, h1]
    have hd : HasDerivAt (fun u ↦ π * Real.sin (2 * π * u))
        (2 * π ^ 2 * Real.cos (2 * π * x)) x := by
      have hl : HasDerivAt (fun u ↦ 2 * π * u) (2 * π) x := by
        simpa using (hasDerivAt_id' x).const_mul (2 * π)
      convert hl.sin.const_mul π using 1; ring
    exact hd.deriv
  have hf2_bd : |iteratedDeriv 2 f x| ≤ 2 * π ^ 2 := by
    rw [hf2_eq, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hf3_eq : iteratedDeriv 3 f x = -4 * π ^ 3 * Real.sin (2 * π * x) := by
    have h2 : iteratedDeriv 2 f = fun t ↦ 2 * π ^ 2 * Real.cos (2 * π * t) := by
      ext t
      have h1 : deriv f = fun u ↦ π * Real.sin (2 * π * u) :=
        funext fun u ↦ (hasDerivAt_sin_pi_sq_u u).deriv
      rw [iteratedDeriv_succ', iteratedDeriv_one, h1]
      have hd : HasDerivAt (fun u ↦ π * Real.sin (2 * π * u))
          (2 * π ^ 2 * Real.cos (2 * π * t)) t := by
        have hl : HasDerivAt (fun u ↦ 2 * π * u) (2 * π) t := by
          simpa using (hasDerivAt_id' t).const_mul (2 * π)
        convert hl.sin.const_mul π using 1; ring
      exact hd.deriv
    rw [iteratedDeriv_succ, h2]
    have hd : HasDerivAt (fun u ↦ 2 * π ^ 2 * Real.cos (2 * π * u))
        (-4 * π ^ 3 * Real.sin (2 * π * x)) x := by
      have hl : HasDerivAt (fun u ↦ 2 * π * u) (2 * π) x := by
        simpa using (hasDerivAt_id' x).const_mul (2 * π)
      convert hl.cos.const_mul (2 * π ^ 2) using 1; ring
    exact hd.deriv
  have hf3_bd : |iteratedDeriv 3 f x| ≤ 4 * π ^ 3 := by
    rw [hf3_eq,
      show -4 * π ^ 3 * Real.sin (2 * π * x) = -(4 * π ^ 3) * Real.sin (2 * π * x) by ring,
      abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hscale : ∀ k : ℕ, iteratedDeriv k (fun t ↦ phiReal t i) x =
      ((i : ℝ) ^ 2)⁻¹ * iteratedDeriv k (f * g) x := fun k ↦ by
    rw [hev.iteratedDeriv_eq k]
    exact iteratedDeriv_const_mul_field ((i : ℝ) ^ 2)⁻¹ (f * g)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hev.eq_of_nhds, abs_mul, abs_inv, abs_of_nonneg (sq_nonneg _), abs_mul]
    calc ((i : ℝ) ^ 2)⁻¹ * (|f x| * |g x|)
      _ ≤ ((i : ℝ) ^ 2)⁻¹ * (1 * (B ^ 2 * (i : ℝ) ^ 2)) := by gcongr
      _ = B ^ 2 := by field_simp [hi_pos.ne']
  · rw [← iteratedDeriv_one (f := fun t ↦ phiReal t i), hscale 1, iteratedDeriv_one]
    change |((i : ℝ) ^ 2)⁻¹ * deriv (fun t ↦ f t * g t) x| ≤ _
    rw [deriv_fun_mul (hf_cd.differentiable (by decide) x) (hg_cd.differentiableAt (by decide)),
      abs_mul, abs_inv, abs_of_nonneg (sq_nonneg _)]
    calc ((i : ℝ) ^ 2)⁻¹ * |deriv f x * g x + f x * deriv g x|
      _ ≤ ((i : ℝ) ^ 2)⁻¹ * (|deriv f x| * |g x| + |f x| * |deriv g x|) := by
            gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ ((i : ℝ) ^ 2)⁻¹ * (π * (B ^ 2 * (i : ℝ) ^ 2) + 1 * (2 * π * B ^ 3 * (i : ℝ) ^ 2)) := by
            gcongr
      _ = π * B ^ 2 + 2 * π * B ^ 3 := by field_simp [hi_pos.ne']
  · rw [hscale 2, iteratedDeriv_mul (hf_cd.contDiffAt.of_le (by norm_num))
        (hg_cd.of_le (by norm_num)),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero,
      Nat.choose_one_right, Nat.cast_ofNat, Nat.choose_self]
    norm_num [Nat.choose, iteratedDeriv_one]
    change ((i : ℝ) ^ 2)⁻¹ * |f x * iteratedDeriv 2 g x + 2 * deriv f x * deriv g x +
        iteratedDeriv 2 f x * g x| ≤ _
    calc ((i : ℝ) ^ 2)⁻¹ * |f x * iteratedDeriv 2 g x + 2 * deriv f x * deriv g x +
          iteratedDeriv 2 f x * g x|
      _ ≤ ((i : ℝ) ^ 2)⁻¹ * (|f x| * |iteratedDeriv 2 g x| +
            2 * (|deriv f x| * |deriv g x|) + |iteratedDeriv 2 f x| * |g x|) := by
            gcongr
            calc |f x * iteratedDeriv 2 g x + 2 * deriv f x * deriv g x +
                    iteratedDeriv 2 f x * g x|
              _ ≤ |f x * iteratedDeriv 2 g x + 2 * deriv f x * deriv g x| +
                    |iteratedDeriv 2 f x * g x| := abs_add_le _ _
              _ ≤ |f x * iteratedDeriv 2 g x| + |2 * deriv f x * deriv g x| +
                    |iteratedDeriv 2 f x * g x| := by gcongr; exact abs_add_le _ _
              _ = |f x| * |iteratedDeriv 2 g x| + 2 * (|deriv f x| * |deriv g x|) +
                    |iteratedDeriv 2 f x| * |g x| := by
                    simp [abs_mul, mul_assoc]
      _ ≤ ((i : ℝ) ^ 2)⁻¹ * (1 * (6 * π ^ 2 * B ^ 4 * (i : ℝ) ^ 2) +
            2 * (π * (2 * π * B ^ 3 * (i : ℝ) ^ 2)) +
            2 * π ^ 2 * (B ^ 2 * (i : ℝ) ^ 2)) := by gcongr
      _ = 2 * π ^ 2 * B ^ 2 + 4 * π ^ 2 * B ^ 3 + 6 * π ^ 2 * B ^ 4 := by
            field_simp [hi_pos.ne']; ring
  · rw [hscale 3, iteratedDeriv_mul hf_cd.contDiffAt hg_cd,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero,
      Nat.choose_one_right, Nat.cast_ofNat, Nat.choose_succ_self_right, Nat.choose_self]
    norm_num [Nat.choose, iteratedDeriv_one]
    change ((i : ℝ) ^ 2)⁻¹ * |f x * iteratedDeriv 3 g x + 3 * deriv f x * iteratedDeriv 2 g x +
        3 * iteratedDeriv 2 f x * deriv g x + iteratedDeriv 3 f x * g x| ≤ _
    calc ((i : ℝ) ^ 2)⁻¹ * |f x * iteratedDeriv 3 g x + 3 * deriv f x * iteratedDeriv 2 g x +
          3 * iteratedDeriv 2 f x * deriv g x + iteratedDeriv 3 f x * g x|
      _ ≤ ((i : ℝ) ^ 2)⁻¹ * (|f x| * |iteratedDeriv 3 g x| +
            3 * (|deriv f x| * |iteratedDeriv 2 g x|) +
            3 * (|iteratedDeriv 2 f x| * |deriv g x|) + |iteratedDeriv 3 f x| * |g x|) := by
            gcongr
            calc |f x * iteratedDeriv 3 g x + 3 * deriv f x * iteratedDeriv 2 g x +
                    3 * iteratedDeriv 2 f x * deriv g x + iteratedDeriv 3 f x * g x|
              _ ≤ |f x * iteratedDeriv 3 g x + 3 * deriv f x * iteratedDeriv 2 g x +
                    3 * iteratedDeriv 2 f x * deriv g x| +
                    |iteratedDeriv 3 f x * g x| := abs_add_le _ _
              _ ≤ |f x * iteratedDeriv 3 g x + 3 * deriv f x * iteratedDeriv 2 g x| +
                    |3 * iteratedDeriv 2 f x * deriv g x| + |iteratedDeriv 3 f x * g x| := by
                    gcongr; exact abs_add_le _ _
              _ ≤ |f x * iteratedDeriv 3 g x| + |3 * deriv f x * iteratedDeriv 2 g x| +
                    |3 * iteratedDeriv 2 f x * deriv g x| + |iteratedDeriv 3 f x * g x| := by
                    gcongr; exact abs_add_le _ _
              _ = |f x| * |iteratedDeriv 3 g x| +
                    3 * (|deriv f x| * |iteratedDeriv 2 g x|) +
                    3 * (|iteratedDeriv 2 f x| * |deriv g x|) +
                    |iteratedDeriv 3 f x| * |g x| := by simp [abs_mul, mul_assoc]
      _ ≤ ((i : ℝ) ^ 2)⁻¹ * (1 * (24 * π ^ 3 * B ^ 5 * (i : ℝ) ^ 2) +
            3 * (π * (6 * π ^ 2 * B ^ 4 * (i : ℝ) ^ 2)) +
            3 * (2 * π ^ 2 * (2 * π * B ^ 3 * (i : ℝ) ^ 2)) +
            4 * π ^ 3 * (B ^ 2 * (i : ℝ) ^ 2)) := by gcongr
      _ = π ^ 3 * (4 * B ^ 2 + 12 * B ^ 3 + 18 * B ^ 4 + 24 * B ^ 5) := by
            field_simp [hi_pos.ne']; ring

private lemma iteratedDeriv_comp_const_mul_on {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (k : ℕ) (hf : ContDiffOn ℝ k f s) (c : ℝ) :
    ∀ j ≤ k, ∀ x : ℝ, c * x ∈ s →
      iteratedDeriv j (fun t ↦ f (c * t)) x = c ^ j * iteratedDeriv j f (c * x) := by
  intro j
  induction j with
  | zero => intro _ x _; simp
  | succ j ih =>
    intro hj x hx
    have hopen : IsOpen ((fun t : ℝ ↦ c * t) ⁻¹' s) :=
      hs.preimage (continuous_const.mul continuous_id)
    have hev : iteratedDeriv j (fun t ↦ f (c * t)) =ᶠ[𝓝 x]
        fun t ↦ c ^ j * iteratedDeriv j f (c * t) := by
      filter_upwards [hopen.mem_nhds hx] with t ht
      exact ih (Nat.le_of_succ_le hj) t ht
    have hdiff_on : DifferentiableOn ℝ (iteratedDerivWithin j f s) s :=
      hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj) hs.uniqueDiffOn
    have heq_f : iteratedDeriv j f =ᶠ[𝓝 (c * x)] iteratedDerivWithin j f s := by
      filter_upwards [hs.mem_nhds hx] with y hy
      exact (iteratedDerivWithin_of_isOpen hs hy).symm
    have hcd : DifferentiableAt ℝ (iteratedDeriv j f) (c * x) :=
      (hdiff_on.differentiableAt (hs.mem_nhds hx)).congr_of_eventuallyEq heq_f
    have hd : HasDerivAt (fun t ↦ c ^ j * iteratedDeriv j f (c * t))
        (c ^ j * (deriv (iteratedDeriv j f) (c * x) * c)) x := by
      have hl : HasDerivAt (fun t ↦ c * t) c x := by
        simpa using (hasDerivAt_id' x).const_mul c
      exact (hcd.hasDerivAt.comp x hl).const_mul (c ^ j)
    rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv, iteratedDeriv_succ, pow_succ]
    ring

private lemma sinc_inv_sq_contDiffOn_Ioo (n : ℕ) :
    ContDiffOn ℝ n (fun t : ℝ ↦ (Real.sinc t ^ 2)⁻¹) (Set.Ioo (-π) π) := by
  have hne : ∀ θ ∈ Set.Ioo (-π) π, Real.sinc θ ≠ 0 := fun θ hθ ↦ by
    by_cases h0 : θ = 0
    · simp [h0]
    · rw [Real.sinc_of_ne_zero h0]
      refine div_ne_zero ?_ h0
      intro hs
      rcases Real.sin_eq_zero_iff.mp hs with ⟨k, hk⟩
      have hk0 : k ≠ 0 := by rintro rfl; simp only [Int.cast_zero, zero_mul] at hk; exact h0 hk.symm
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have hk_eq : |θ| = |(k : ℝ)| * π := by rw [← hk, abs_mul, abs_of_pos Real.pi_pos]
      have hlt : |θ| < π := abs_lt.mpr ⟨hθ.1, hθ.2⟩
      nlinarith [Real.pi_pos]
  exact ((PaperLib.Real.contDiff_sinc.contDiffOn.of_le le_top).pow 2).inv
    fun θ hθ ↦ pow_ne_zero 2 (hne θ hθ)

private lemma uniform_deriv_bound_dvd :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℤ} {i : ℕ}, 2 ≤ i → (i : ℤ) ∣ m →
      ∀ x : ℝ, |x - (m : ℝ)| ≤ 1 / 2 → ∀ k ≤ 4,
        |iteratedDeriv k (fun t ↦ phiReal t i) x| ≤ C := by
  let g0 : ℝ → ℝ := fun t ↦ Real.sinc (π * t) ^ 2
  let w : ℝ → ℝ := fun t ↦ (Real.sinc t ^ 2)⁻¹
  let S : Set ℝ := Set.Icc (-π / 4) (π / 4)
  let Sf : Set ℝ := Set.Icc (-1 / 2 : ℝ) (1 / 2)
  have hg0_cd : ContDiff ℝ ⊤ g0 :=
    (PaperLib.Real.contDiff_sinc.comp (contDiff_const.mul contDiff_id)).pow 2
  have hMf : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ η ∈ Sf, |iteratedDeriv j g0 η| ≤ M := fun j ↦ by
    have hcont : Continuous (fun η ↦ |iteratedDeriv j g0 η|) :=
      (hg0_cd.continuous_iteratedDeriv j le_top).abs
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
      (⟨0, by simp [Sf]; norm_num⟩ : Sf.Nonempty) hcont.continuousOn
    exact ⟨|iteratedDeriv j g0 x₀|, abs_nonneg _, fun η hη ↦ hx₀ hη⟩
  have hw_cont : ∀ j : ℕ, ContinuousOn (fun θ ↦ |iteratedDeriv j w θ|) S := fun j ↦ by
    have hc := (sinc_inv_sq_contDiffOn_Ioo j).continuousOn_iteratedDerivWithin le_rfl
      isOpen_Ioo.uniqueDiffOn
    have hcon : ContinuousOn (iteratedDeriv j w) (Set.Ioo (-π) π) :=
      hc.congr fun θ hθ ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo hθ).symm
    exact hcon.abs.mono fun θ hθ ↦ by
      rw [Set.mem_Icc] at hθ; rw [Set.mem_Ioo]; constructor <;> linarith [Real.pi_pos]
  have hMw : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ θ ∈ S, |iteratedDeriv j w θ| ≤ M := fun j ↦ by
    obtain ⟨θ₀, _, hθ₀⟩ := isCompact_Icc.exists_isMaxOn
      (⟨0, by constructor <;> linarith [Real.pi_pos]⟩ : S.Nonempty) (hw_cont j)
    exact ⟨|iteratedDeriv j w θ₀|, abs_nonneg _, fun θ hθ ↦ hθ₀ hθ⟩
  choose Mf hMf0 hMf_bd using hMf
  choose Mw hMw0 hMw_bd using hMw
  let C : ℝ := 1 + ∑ k ∈ Finset.range 5, ∑ j ∈ Finset.range (k + 1),
    (k.choose j : ℝ) * Mf j * ((π / 2) ^ (k - j) * Mw (k - j))
  have hC_pos : 0 < C := by
    dsimp [C]
    have hsum : 0 ≤ ∑ k ∈ Finset.range 5, ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * Mf j * ((π / 2) ^ (k - j) * Mw (k - j)) := by
      refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMf0 j))
        (mul_nonneg (pow_nonneg (by positivity) _) (hMw0 (k - j)))
    linarith
  refine ⟨C, hC_pos, fun {m i} hi hdvd x hx k hk ↦ ?_⟩
  let η : ℝ := x - (m : ℝ)
  have hη_le : |η| ≤ 1 / 2 := hx
  have hη_mem : η ∈ Sf := by
    rcases abs_le.mp hη_le with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hshift : (fun t ↦ phiReal t i) = fun t ↦ phiReal (t - (m : ℝ)) i := by
    rcases hdvd with ⟨ℓ, rfl⟩
    ext t
    calc phiReal t i
      _ = phiReal ((t - ((i : ℤ) * ℓ : ℤ)) + (i : ℝ) * (ℓ : ℝ)) i := by
            push_cast; ring_nf
      _ = phiReal (t - ((i : ℤ) * ℓ : ℤ)) i := phiReal_add_mul_int _ i ℓ
  have heq_deriv : iteratedDeriv k (fun t ↦ phiReal t i) x =
      iteratedDeriv k (fun t ↦ phiReal t i) η := by
    conv_lhs => rw [hshift]
    rw [show (fun t ↦ phiReal (t - (m : ℝ)) i) = fun t ↦ phiReal (-(m : ℝ) + t) i by
      ext t; ring_nf]
    rw [congrFun (iteratedDeriv_comp_const_add (n := k) (f := fun t ↦ phiReal t i)
      (s := -(m : ℝ))) x, show -(m : ℝ) + x = η by dsimp [η]; ring]
  rw [heq_deriv]
  let c : ℝ := π / (i : ℝ)
  have hev : (fun t ↦ phiReal t i) =ᶠ[𝓝 η] fun t ↦ g0 t * w (c * t) := by
    have hη_Ioo : η ∈ Set.Ioo (-1 : ℝ) 1 := by
      rcases abs_le.mp hη_le with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    filter_upwards [isOpen_Ioo.mem_nhds hη_Ioo] with t ht
    rw [phiReal_eq_sinc_div_sq_near (by omega) (abs_lt.mpr ht)]
    dsimp [g0, w, c]
    rw [show π * t / (i : ℝ) = π / (i : ℝ) * t by ring]
    ring
  have hcη : |c * η| ≤ π / 4 := by
    dsimp [c]
    have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    rw [abs_mul, abs_of_pos (by positivity)]
    have hc_le : π / (i : ℝ) ≤ π / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hi2
    calc π / (i : ℝ) * |η|
      _ ≤ (π / 2) * (1 / 2) := mul_le_mul hc_le hη_le (abs_nonneg _) (by positivity)
      _ = π / 4 := by ring
  have hcη_S : c * η ∈ S := by
    rcases abs_le.mp hcη with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hcη_Ioo : c * η ∈ Set.Ioo (-π) π := by
    rw [Set.mem_Icc] at hcη_S; rw [Set.mem_Ioo]; constructor <;> linarith [Real.pi_pos]
  have hw_cd : ContDiffAt ℝ k (fun t ↦ w (c * t)) η := by
    have hcOn := sinc_inv_sq_contDiffOn_Ioo k
    have hwc := (hcOn.contDiffAt (isOpen_Ioo.mem_nhds hcη_Ioo)).comp η
      ((contDiff_const.mul contDiff_id).contDiffAt)
    simpa [Function.comp_def] using hwc
  have hmul_fn : (fun t ↦ g0 t * w (c * t)) = g0 * fun t ↦ w (c * t) := rfl
  rw [hev.iteratedDeriv_eq k, hmul_fn, iteratedDeriv_mul (hg0_cd.contDiffAt.of_le le_top) hw_cd]
  have hw_scaled : ∀ j ≤ k, |iteratedDeriv j (fun t ↦ w (c * t)) η| ≤
      (π / 2) ^ j * Mw j := fun j hj ↦ by
    rw [iteratedDeriv_comp_const_mul_on isOpen_Ioo k (sinc_inv_sq_contDiffOn_Ioo k)
      c j hj η hcη_Ioo, abs_mul, abs_pow]
    have hc_le : |c| ≤ π / 2 := by
      dsimp [c]
      have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
      rw [abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hi2
    have hpow : |c| ^ j ≤ (π / 2) ^ j := pow_le_pow_left₀ (abs_nonneg _) hc_le j
    exact mul_le_mul hpow (hMw_bd j (c * η) hcη_S) (abs_nonneg _) (by positivity)
  have hsum_le : |∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * (iteratedDeriv j g0 η * iteratedDeriv (k - j) (fun t ↦ w (c * t)) η)| ≤
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * Mf j * ((π / 2) ^ (k - j) * Mw (k - j)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [Finset.mem_range] at hj
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact mul_le_mul (hMf_bd j η hη_mem) (hw_scaled (k - j) (by omega))
      (abs_nonneg _) (hMf0 j)
  have hk_mem : k ∈ Finset.range 5 := Finset.mem_range.mpr (by omega)
  have hsingle : (∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * Mf j * ((π / 2) ^ (k - j) * Mw (k - j))) ≤
      ∑ r ∈ Finset.range 5, ∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℝ) * Mf j * ((π / 2) ^ (r - j) * Mw (r - j)) :=
    Finset.single_le_sum
      (f := fun r ↦ ∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℝ) * Mf j * ((π / 2) ^ (r - j) * Mw (r - j)))
      (fun r _ ↦ Finset.sum_nonneg fun j _ ↦ by
        refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMf0 j))
          (mul_nonneg (pow_nonneg (by positivity) _) (hMw0 (r - j)))) hk_mem
  have hfin : (∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * (iteratedDeriv j g0 η * iteratedDeriv (k - j) (fun t ↦ w (c * t)) η)) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * iteratedDeriv j g0 η *
          iteratedDeriv (k - j) (fun t ↦ w (c * t)) η :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← hfin]
  linarith [hsum_le, hsingle]

private lemma abs_sin_pi_div_ge_of_not_dvd {m : ℤ} {i : ℕ} (hi : 2 ≤ i) (hdvd : ¬ (i : ℤ) ∣ m)
    {x ε : ℝ} (_hε : ε < 1 / 2) (hx : |x - (m : ℝ)| ≤ ε) :
    2 * (1 - ε) / (i : ℝ) ≤ |Real.sin (π * x / (i : ℝ))| := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  let q : ℝ := x / (i : ℝ)
  let k : ℤ := round q
  have hqk : |q - (k : ℝ)| ≤ 1 / 2 := abs_sub_round q
  have hne : 1 ≤ |m - k * (i : ℤ)| :=
    Int.one_le_abs (fun h ↦ hdvd ⟨k, by linarith⟩)
  have hdist : 1 - ε ≤ |x - (k : ℝ) * (i : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(m : ℝ) - (k : ℝ) * (i : ℝ)| := by exact_mod_cast hne
    have htri : |(m : ℝ) - (k : ℝ) * (i : ℝ)| ≤ |x - (k : ℝ) * (i : ℝ)| + |x - (m : ℝ)| := by
      have hid : (m : ℝ) - (k : ℝ) * (i : ℝ) = (x - (k : ℝ) * (i : ℝ)) - (x - (m : ℝ)) := by ring
      rw [hid]
      exact abs_sub _ _
    linarith
  have hqk_lb : (1 - ε) / (i : ℝ) ≤ |q - (k : ℝ)| := by
    have hdiff : q - (k : ℝ) = (x - (k : ℝ) * (i : ℝ)) / (i : ℝ) := by
      dsimp [q]; field_simp [hi_pos.ne']
    rw [hdiff, abs_div, abs_of_pos hi_pos]
    exact div_le_div_of_nonneg_right hdist hi_pos.le
  let u : ℝ := π * (q - (k : ℝ))
  have hu_le : |u| ≤ π / 2 := by
    dsimp [u]; rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
  have hsin_eq : |Real.sin (π * x / (i : ℝ))| = |Real.sin u| := by
    have harg : π * x / (i : ℝ) = u + (k : ℝ) * π := by dsimp [u, q]; field_simp [hi_pos.ne']; ring
    rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hmul : 2 / π * |u| ≤ |Real.sin u| := by
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0] at hu_le ⊢
      have hm := Real.mul_le_sin hu0 hu_le
      have hsin0 : 0 ≤ Real.sin u :=
        Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
      rwa [abs_of_nonneg hsin0]
    · rw [abs_of_nonpos hu0] at hu_le ⊢
      have hm := Real.mul_le_sin (neg_nonneg.mpr hu0) hu_le
      rw [Real.sin_neg] at hm
      have hnegu : 0 ≤ -u := neg_nonneg.mpr hu0
      have hpos : 0 ≤ 2 / π * -u := by positivity
      have hsin0 : Real.sin u ≤ 0 := by linarith
      rw [abs_of_nonpos hsin0]
      exact hm
  rw [hsin_eq]
  have h2u : 2 * (1 - ε) / (i : ℝ) ≤ 2 / π * |u| := by
    dsimp [u]
    rw [abs_mul, abs_of_pos Real.pi_pos, show 2 / π * (π * |q - (k : ℝ)|) =
      2 * |q - (k : ℝ)| by field_simp [Real.pi_ne_zero]]
    calc 2 * (1 - ε) / (i : ℝ) = 2 * ((1 - ε) / (i : ℝ)) := by ring
      _ ≤ 2 * |q - (k : ℝ)| := by gcongr
  exact h2u.trans hmul

/-- Uniform derivative bound on $|x - m| \le \varepsilon$ ($\varepsilon < 1/2$) across all $i \ge 2$
and $0 \le k \le 3$, with a constant depending only on $\varepsilon$. -/
theorem abs_iteratedDeriv_phiReal_le_of_dist_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) {i : ℕ}, 2 ≤ i → ∀ x : ℝ, |x - (m : ℝ)| ≤ ε →
      ∀ k ≤ 3, |iteratedDeriv k (fun t ↦ phiReal t i) x| ≤ C := by
  obtain ⟨Cdvd, hCdvd_pos, hCdvd⟩ := uniform_deriv_bound_dvd
  let B : ℝ := 1 / (2 * (1 - ε))
  have hB_pos : 0 < B := div_pos one_pos (mul_pos two_pos (by linarith))
  let Cnd : ℝ := max (B ^ 2) (max (π * B ^ 2 + 2 * π * B ^ 3)
    (max (2 * π ^ 2 * B ^ 2 + 4 * π ^ 2 * B ^ 3 + 6 * π ^ 2 * B ^ 4)
      (π ^ 3 * (4 * B ^ 2 + 12 * B ^ 3 + 18 * B ^ 4 + 24 * B ^ 5))))
  have hCnd_pos : 0 < Cnd := lt_of_lt_of_le (pow_pos hB_pos 2) (le_max_left _ _)
  refine ⟨max Cdvd Cnd, lt_max_of_lt_left hCdvd_pos, fun m {i} hi x hx k hk ↦ ?_⟩
  by_cases hdvd : (i : ℤ) ∣ m
  · exact (hCdvd hi hdvd x (hx.trans (le_of_lt hε1)) k (by omega)).trans (le_max_left _ _)
  · have hsin : 1 / (B * (i : ℝ)) ≤ |Real.sin (π * x / (i : ℝ))| := by
      have h1 : 1 / (B * (i : ℝ)) = 2 * (1 - ε) / (i : ℝ) := by
        dsimp [B]; field_simp
      rw [h1]
      exact abs_sin_pi_div_ge_of_not_dvd hi hdvd hε1 hx
    obtain ⟨hb0, hb1, hb2, hb3⟩ := abs_iteratedDeriv_phiReal_le_of_sin_ge (by omega) hB_pos hsin
    refine le_trans ?_ (le_max_right Cdvd Cnd)
    interval_cases k
    · exact hb0.trans (le_max_left _ _)
    · rw [iteratedDeriv_one]
      exact hb1.trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact hb2.trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · exact hb3.trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- Uniform $C^4$ derivative bound when $i \mid m$ ($|x - m| \le 1/2$, $i \ge 2$). -/
theorem exists_iteratedDeriv_four_phiReal_bound_of_dvd :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℤ} {i : ℕ}, 2 ≤ i → (i : ℤ) ∣ m →
      ∀ x : ℝ, |x - (m : ℝ)| ≤ 1 / 2 →
        |iteratedDeriv 4 (fun t ↦ phiReal t i) x| ≤ C := by
  obtain ⟨C, hC_pos, hC⟩ := uniform_deriv_bound_dvd
  exact ⟨C, hC_pos, fun hi hdvd x hx ↦ hC hi hdvd x hx 4 le_rfl⟩

/-- Master Taylor bound: for any $m \in \mathbb{Z}$ and $\varepsilon \in (0, 1/3]$, there exist
$C_\varepsilon > 0$ and $\varepsilon_0 \in (0, \varepsilon]$ such that
$|\phi_i^{(k)}(x)| \le C_\varepsilon$ for all $i \ge 2$, $|x - m| \le \varepsilon_0$,
and $k \le 3$. -/
theorem exists_taylor_uniform_bound_phiReal (m : ℤ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3) :
    ∃ C > 0, ∃ ε₀ ∈ Set.Ioc 0 ε, ∀ {i : ℕ}, 2 ≤ i → ∀ x : ℝ, |x - (m : ℝ)| ≤ ε₀ →
      ∀ k ≤ 3, |iteratedDeriv k (fun t ↦ phiReal t i) x| ≤ C := by
  obtain ⟨C, hC_pos, hC⟩ := abs_iteratedDeriv_phiReal_le_of_dist_le hε0 (by linarith)
  exact ⟨C, hC_pos, ε, ⟨hε0, le_rfl⟩, fun hi x hx k hk ↦ hC m hi x hx k hk⟩

/-- Local uniform summability bound (`lem:uniform-summability`): for fixed $m \ge 1$ and
$\varepsilon \in (0, 1/2)$, there exists $C > 0$ such that on $|x - m| \le \varepsilon$ and for
all $i \ge 2$, $k \le 3$, $|\phi_i^{(k)}(x)| \le C / (\sin^2(\pi m/i) i^2)$ when $i \nmid m$
and $|\phi_i^{(k)}(x)| \le C$ when $i \mid m$. -/
theorem exists_uniform_deriv_bound_phiReal {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / 2) :
    ∃ C > 0, ∀ {i : ℕ}, 2 ≤ i → ∀ x : ℝ, |x - (m : ℝ)| ≤ ε → ∀ k ≤ 3,
      |iteratedDeriv k (fun t ↦ phiReal t i) x| ≤
        if (i : ℤ) ∣ (m : ℤ) then C
        else C / (Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 2 * (i : ℝ) ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := abs_iteratedDeriv_phiReal_le_of_dist_le hε0 hε1
  let K : ℝ := max 1 ((π * (m : ℝ)) ^ 2)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKpi : (π * (m : ℝ)) ^ 2 ≤ K := le_max_right _ _
  refine ⟨K * C₀, by positivity, fun {i} hi x hx k hk ↦ ?_⟩
  have hbd := hC₀ (m : ℤ) hi x (by simpa using hx) k hk
  split_ifs with hdvd
  · exact hbd.trans (le_mul_of_one_le_left hC₀_pos.le hK1)
  · have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsin_ne : Real.sin (π * (m : ℝ) / (i : ℝ)) ≠ 0 :=
      sin_pi_div_ne_zero_of_not_dvd (by omega) hdvd
    have hsin_le : |Real.sin (π * ((m : ℤ) : ℝ) / (i : ℝ))| ≤ |π * (m : ℝ) / (i : ℝ)| :=
      Real.abs_sin_le_abs
    have hsq : Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 2 * (i : ℝ) ^ 2 ≤ K := by
      have h1 : Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 2 ≤ (π * (m : ℝ) / (i : ℝ)) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
      have h2 : Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 2 * (i : ℝ) ^ 2 ≤ (π * (m : ℝ)) ^ 2 := by
        calc Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 2 * (i : ℝ) ^ 2
          _ ≤ (π * (m : ℝ) / (i : ℝ)) ^ 2 * (i : ℝ) ^ 2 := by gcongr
          _ = (π * (m : ℝ)) ^ 2 := by field_simp [hi_pos.ne']
      exact h2.trans hKpi
    have hden_pos : 0 < Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 2 * (i : ℝ) ^ 2 :=
      mul_pos (sq_pos_of_ne_zero hsin_ne) (pow_pos hi_pos 2)
    have h1_le : 1 ≤ K / (Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 2 * (i : ℝ) ^ 2) :=
      (one_le_div hden_pos).mpr hsq
    calc |iteratedDeriv k (fun t ↦ phiReal t i) x|
      _ ≤ C₀ := hbd
      _ ≤ (K / (Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 2 * (i : ℝ) ^ 2)) * C₀ :=
            le_mul_of_one_le_left hC₀_pos.le h1_le
      _ = K * C₀ / (Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 2 * (i : ℝ) ^ 2) := by ring

/-- Quadratic Taylor expansion at integers when $i \nmid m$ (repaired `lem:second-derivatives`
item 1 with $O(|\eta|^3)$ remainder): for any $m \in \mathbb{Z}$, $i \ge 2$ with $i \nmid m$,
there exists $C > 0$ such that for $|\eta| \le 1/3$,
$|\phi_i(m + \eta) - \frac{\pi^2}{i^2\sin^2(\pi m / i)} \eta^2| \le C |\eta|^3$. -/
theorem phiReal_add_sub_quadratic_of_not_dvd {m : ℤ} {i : ℕ} (hi : 2 ≤ i)
    (hdvd : ¬ (i : ℤ) ∣ m) :
    ∃ C > 0, ∀ η : ℝ, |η| ≤ 1 / 3 →
      |phiReal ((m : ℝ) + η) i -
        (π ^ 2 / ((i : ℝ) ^ 2 * Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 2)) * η ^ 2| ≤ C * |η| ^ 3 := by
  obtain ⟨M, hM_pos, hM⟩ := abs_iteratedDeriv_phiReal_le_of_dist_le
    (ε := 1 / 3) (by norm_num) (by norm_num)
  refine ⟨M / 6, by positivity, fun η hη ↦ ?_⟩
  rcases eq_or_ne η 0 with rfl | hη0
  · simp [phiReal_intCast, show ¬ ((i : ℤ) ∣ m) from hdvd]
  · have hxne : (m : ℝ) ≠ (m : ℝ) + η := fun h ↦ hη0 (by linarith)
    have hcd : ContDiffOn ℝ (2 + 1) (fun t ↦ phiReal t i) (Set.uIcc (m : ℝ) ((m : ℝ) + η)) :=
      (contDiff_phiReal i).contDiffOn
    obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hxne hcd
    have htw : taylorWithinEval (fun t ↦ phiReal t i) 2 (Set.uIcc (m : ℝ) ((m : ℝ) + η))
        (m : ℝ) ((m : ℝ) + η) =
        (π ^ 2 / ((i : ℝ) ^ 2 * Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 2)) * η ^ 2 := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hu := uniqueDiffOn_uIcc hxne
      have hm_mem : (m : ℝ) ∈ Set.uIcc (m : ℝ) ((m : ℝ) + η) := Set.left_mem_uIcc
      have hid0 : iteratedDerivWithin 0 (fun t ↦ phiReal t i) (Set.uIcc (m : ℝ) ((m : ℝ) + η))
          (m : ℝ) = phiReal (m : ℝ) i := by
        simp [iteratedDerivWithin_zero]
      have hid1 : iteratedDerivWithin 1 (fun t ↦ phiReal t i) (Set.uIcc (m : ℝ) ((m : ℝ) + η))
          (m : ℝ) = deriv (fun t ↦ phiReal t i) (m : ℝ) := by
        rw [iteratedDerivWithin_eq_iteratedDeriv hu ((contDiff_phiReal i).contDiffAt.of_le le_top)
          hm_mem, iteratedDeriv_one]
      have hid2 : iteratedDerivWithin 2 (fun t ↦ phiReal t i) (Set.uIcc (m : ℝ) ((m : ℝ) + η))
          (m : ℝ) = iteratedDeriv 2 (fun t ↦ phiReal t i) (m : ℝ) :=
        iteratedDerivWithin_eq_iteratedDeriv hu ((contDiff_phiReal i).contDiffAt.of_le le_top)
          hm_mem
      have h0 : phiReal (m : ℝ) i = 0 := by simp [phiReal_intCast, hdvd]
      rw [hid0, hid1, hid2, h0, deriv_phiReal_intCast,
        iteratedDeriv_two_phiReal_of_not_dvd (by omega) hdvd]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, smul_eq_mul,
        Nat.factorial_one, pow_one, mul_zero, add_zero, zero_add, Nat.factorial_two]
      norm_num
      ring
    rw [htw] at hrem
    have hx'_dist : |x' - (m : ℝ)| ≤ 1 / 3 := by
      have hx'_mem := Set.uIoo_subset_uIcc_self hx'
      rw [Set.mem_uIcc] at hx'_mem
      rcases hx'_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] at hη ⊢ <;> constructor <;> linarith
    have hbd := hM m hi x' hx'_dist 3 le_rfl
    have hrem_abs : |phiReal ((m : ℝ) + η) i -
        (π ^ 2 / ((i : ℝ) ^ 2 * Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 2)) * η ^ 2| =
        |iteratedDeriv 3 (fun t ↦ phiReal t i) x'| * |η| ^ 3 / 6 := by
      rw [hrem, show ((m : ℝ) + η - (m : ℝ)) = η by ring, abs_div, abs_mul, abs_pow,
        show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    rw [hrem_abs]
    calc |iteratedDeriv 3 (fun t ↦ phiReal t i) x'| * |η| ^ 3 / 6
      _ ≤ M * |η| ^ 3 / 6 := by gcongr
      _ = (M / 6) * |η| ^ 3 := by ring

/-- Quartic Taylor expansion at integers when $i \mid m$ (`lem:second-derivatives` item 2):
for any $m \in \mathbb{Z}$, $i \ge 2$ with $i \mid m$, there exists $C > 0$ such that for
$|\eta| \le 1/2$,
$|\phi_i(m + \eta) - (1 - \frac{\pi^2}{3}(1 - i^{-2}) \eta^2)| \le C \eta^4$. -/
theorem phiReal_add_sub_quadratic_of_dvd {m : ℤ} {i : ℕ} (hi : 2 ≤ i) (hdvd : (i : ℤ) ∣ m) :
    ∃ C > 0, ∀ η : ℝ, |η| ≤ 1 / 2 →
      |phiReal ((m : ℝ) + η) i -
        (1 - (π ^ 2 / 3) * (1 - 1 / (i : ℝ) ^ 2) * η ^ 2)| ≤ C * η ^ 4 := by
  obtain ⟨M, hM_pos, hM⟩ := exists_iteratedDeriv_four_phiReal_bound_of_dvd
  refine ⟨M / 24, by positivity, fun η hη ↦ ?_⟩
  rcases eq_or_ne η 0 with rfl | hη0
  · simp [phiReal_intCast, show i ≠ 0 by omega, hdvd]
  · have hxne : (m : ℝ) ≠ (m : ℝ) + η := fun h ↦ hη0 (by linarith)
    have hcd : ContDiffOn ℝ (3 + 1) (fun t ↦ phiReal t i) (Set.uIcc (m : ℝ) ((m : ℝ) + η)) :=
      (contDiff_phiReal i).contDiffOn
    obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hxne hcd
    have htw : taylorWithinEval (fun t ↦ phiReal t i) 3 (Set.uIcc (m : ℝ) ((m : ℝ) + η))
        (m : ℝ) ((m : ℝ) + η) =
        1 - (π ^ 2 / 3) * (1 - 1 / (i : ℝ) ^ 2) * η ^ 2 := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      have hu := uniqueDiffOn_uIcc hxne
      have hm_mem : (m : ℝ) ∈ Set.uIcc (m : ℝ) ((m : ℝ) + η) := Set.left_mem_uIcc
      have hid0 : iteratedDerivWithin 0 (fun t ↦ phiReal t i) (Set.uIcc (m : ℝ) ((m : ℝ) + η))
          (m : ℝ) = phiReal (m : ℝ) i := by simp [iteratedDerivWithin_zero]
      have hid1 : iteratedDerivWithin 1 (fun t ↦ phiReal t i) (Set.uIcc (m : ℝ) ((m : ℝ) + η))
          (m : ℝ) = deriv (fun t ↦ phiReal t i) (m : ℝ) := by
        rw [iteratedDerivWithin_eq_iteratedDeriv hu ((contDiff_phiReal i).contDiffAt.of_le le_top)
          hm_mem, iteratedDeriv_one]
      have hid2 : iteratedDerivWithin 2 (fun t ↦ phiReal t i) (Set.uIcc (m : ℝ) ((m : ℝ) + η))
          (m : ℝ) = iteratedDeriv 2 (fun t ↦ phiReal t i) (m : ℝ) :=
        iteratedDerivWithin_eq_iteratedDeriv hu ((contDiff_phiReal i).contDiffAt.of_le le_top)
          hm_mem
      have hid3 : iteratedDerivWithin 3 (fun t ↦ phiReal t i) (Set.uIcc (m : ℝ) ((m : ℝ) + η))
          (m : ℝ) = iteratedDeriv 3 (fun t ↦ phiReal t i) (m : ℝ) :=
        iteratedDerivWithin_eq_iteratedDeriv hu ((contDiff_phiReal i).contDiffAt.of_le le_top)
          hm_mem
      have h0 : phiReal (m : ℝ) i = 1 := by
        simp [phiReal_intCast, show i ≠ 0 by omega, hdvd]
      rw [hid0, hid1, hid2, hid3, h0, deriv_phiReal_intCast,
        iteratedDeriv_two_phiReal_of_dvd (by omega) hdvd,
        iteratedDeriv_three_phiReal_of_dvd (by omega) hdvd]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, smul_eq_mul,
        Nat.factorial_one, pow_one, mul_zero, add_zero, Nat.factorial_two]
      norm_num
      ring
    rw [htw] at hrem
    have hx'_dist : |x' - (m : ℝ)| ≤ 1 / 2 := by
      have hx'_mem := Set.uIoo_subset_uIcc_self hx'
      rw [Set.mem_uIcc] at hx'_mem
      rcases hx'_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] at hη ⊢ <;> constructor <;> linarith
    have hbd := hM hi hdvd x' hx'_dist
    have hrem_abs : |phiReal ((m : ℝ) + η) i -
        (1 - (π ^ 2 / 3) * (1 - 1 / (i : ℝ) ^ 2) * η ^ 2)| =
        |iteratedDeriv 4 (fun t ↦ phiReal t i) x'| * η ^ 4 / 24 := by
      rw [hrem, show ((m : ℝ) + η - (m : ℝ)) = η by ring, abs_div, abs_mul, abs_pow,
        show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
      have h4 : |η| ^ 4 = η ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      rw [h4]
    rw [hrem_abs]
    calc |iteratedDeriv 4 (fun t ↦ phiReal t i) x'| * η ^ 4 / 24
      _ ≤ M * η ^ 4 / 24 := by gcongr
      _ = (M / 24) * η ^ 4 := by ring

end Papers.arxiv_2509_12297
