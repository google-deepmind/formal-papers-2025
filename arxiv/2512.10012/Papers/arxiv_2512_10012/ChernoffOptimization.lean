module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattes Mollenhauer, Christian Fiedler,
   "Fuk-Nagaev inequality in smooth Banach spaces: Optimum bounds for distributions of
   heavy-tailed martingales", arXiv:2512.10012v2, https://arxiv.org/abs/2512.10012v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.InverseLegendre
public import Papers.arxiv_2512_10012.Definitions

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Chernoff Bound Optimization via Inverse Legendre Transform (arXiv:2512.10012v2)

Formalization of Section 4.4 (*Chernoff bound optimization*, Steps 1–7, equations (4.7)–(4.8))
of Mollenhauer–Fiedler (2025), *"Fuk–Nagaev inequality in smooth Banach spaces"*
(`arXiv:2512.10012v2`):

1. **Cumulant generating function majorants** (`fnEll0`, `fnEll1`, `fnPsiQ`, `fnEll2`) and
   constants `fnAlphaConst q D = D ^ 2 * min (1 / q) (1 / 5) + 1`,
   `fnSmoothConst q D = 1 / (2 * q) + fnAlphaConst q D + if 3 < q then D ^ 2 * q / 3 else 0`.
2. **Step 1** (`invLegendre_mul_fnEll2_le`): $\mathcal{T}[D^2 \ell_2](\hat{x}) \le \alpha_{q,D} L$
   at $L = \exp(\hat{x}/q)$ via Rio's factorial-tail bound (`Real.tsum_ite_div_factorial_le`).
3. **Step 2** (`invLegendre_mul_fnEll0_eq`): $\mathcal{T}[D^2 \ell_0](\hat{x}) = D \sigma
   \sqrt{2\hat{x}}$ via `invLegendre_quad_eq`.
4. **Step 3** (`invLegendre_cgf_le_of_le_three`): bound for $2 < q \le 3$ where $\ell_1 = 0$.
5. **Steps 4–6** (`invLegendre_mul_fnEll1_add_fnEll2_le`, `invLegendre_mul_fnEll0_add_fnEll1_le`,
   `invLegendre_cgf_le_of_three_lt`): split optimization for $q > 3$ via Bercu–Delyon–Rio's
   rational barrier (`invLegendre_le_bercu_of_le`) and case analysis on $\sigma^{-2/(q-2)}$.
6. **Step 7** (`quantile_bound_of_cgf_bound`): unified bound for all $q > 2$ combining the
   approximation term $\frac{1}{2q}(2/u)^{1/q}$ with `Real.log_le_div_exp_mul_rpow` to recover
   $D \sigma \sqrt{2 \log(2/u)} + \tilde{c}_{q,D} (2/u)^{1/q}$ (which specializes to $c_{q,1}$ at
   $D = 1$).

## Main declarations

* `Papers.arxiv_2512_10012.fnEll0`, `Papers.arxiv_2512_10012.fnEll1`,
  `Papers.arxiv_2512_10012.fnPsiQ`, `Papers.arxiv_2512_10012.fnEll2`,
  `Papers.arxiv_2512_10012.fnAlphaConst`, `Papers.arxiv_2512_10012.fnSmoothConst`,
  `Papers.arxiv_2512_10012.fnLinConst`
* `Papers.arxiv_2512_10012.invLegendre_mul_fnEll2_le`,
  `Papers.arxiv_2512_10012.invLegendre_mul_fnEll0_eq`,
  `Papers.arxiv_2512_10012.invLegendre_cgf_le_of_le_three`,
  `Papers.arxiv_2512_10012.invLegendre_mul_fnEll1_add_fnEll2_le`,
  `Papers.arxiv_2512_10012.invLegendre_mul_fnEll0_add_fnEll1_le`,
  `Papers.arxiv_2512_10012.invLegendre_cgf_le_of_three_lt`,
  `Papers.arxiv_2512_10012.invLegendre_add_mul_id_le`,
  `Papers.arxiv_2512_10012.quantile_bound_of_cgf_bound`,
  `Papers.arxiv_2512_10012.quantile_bound_of_cgf_bound_linear`

## Source correspondence

* `main.tex` (Section 4.3, Eq. (4.7) at line 950; Section 4.4, Steps 1–7, Eq. (4.8) at line 1385;
  Appendix B).

## Source notes

* Line 1416 (`main.tex`) substitutes $\alpha_{q,D} = D^2
  \min\{1/q, 1/5\} + 1$ into $\frac{1}{2q} + \alpha_{q,D} + \mathbf{1}_{q > 3}\frac{D^2 q}{3}$
  and omits the factor $D^2$ in front of $\min\{1/q, 1/5\}$ when $D > 1$; `fnSmoothConst q D`
  retains $D^2 \min\{1/q, 1/5\}$, while the linear-in-`D` bound `fnLinConst q D` sharpens this
  to `D * min (1 / q) (1 / 5)` and satisfies `fnLinConst q D ≤ fnConst q D` for all `3 < q, 1 ≤ D`
  as well as `fnLinConst q 1 = fnConst q 1` for all `2 < q`.
-/

public section

namespace Papers.arxiv_2512_10012

open Finset ProbabilityTheory Set
open scoped Nat

/-! ### Cumulant majorant profiles and auxiliary constants -/

/-- Quadratic variance profile $\ell_0(t) = \sigma^2 t^2 / 2$. -/
@[expose] noncomputable def fnEll0 (σ t : ℝ) : ℝ :=
  σ ^ 2 * t ^ 2 / 2

/-- Definitional equality for `Papers.arxiv_2512_10012.fnEll0`. -/
lemma fnEll0_def (σ t : ℝ) : fnEll0 σ t = σ ^ 2 * t ^ 2 / 2 := rfl

/-- Intermediate-moment polynomial profile
$\ell_1(t) = \sum_{2 < k < q} \sigma^{2(q - k)/(q - 2)} t^k / k!$. -/
@[expose] noncomputable def fnEll1 (σ q t : ℝ) : ℝ :=
  ∑' k : ℕ, if 2 < (k : ℝ) ∧ (k : ℝ) < q then
    σ ^ (2 * (q - (k : ℝ)) / (q - 2)) * (t ^ k / (k ! : ℝ)) else 0

/-- Definitional equality for `Papers.arxiv_2512_10012.fnEll1`. -/
lemma fnEll1_def (σ q t : ℝ) :
    fnEll1 σ q t = ∑' k : ℕ, if 2 < (k : ℝ) ∧ (k : ℝ) < q then
      σ ^ (2 * (q - (k : ℝ)) / (q - 2)) * (t ^ k / (k ! : ℝ)) else 0 := rfl

/-- Upper factorial tail series $\psi_q(t) = \sum_{k \ge q} t^k / k!$. -/
@[expose] noncomputable def fnPsiQ (q t : ℝ) : ℝ :=
  ∑' k : ℕ, if q ≤ (k : ℝ) then t ^ k / (k ! : ℝ) else 0

/-- Definitional equality for `Papers.arxiv_2512_10012.fnPsiQ`. -/
lemma fnPsiQ_def (q t : ℝ) :
    fnPsiQ q t = ∑' k : ℕ, if q ≤ (k : ℝ) then t ^ k / (k ! : ℝ) else 0 := rfl

/-- Truncation-tail profile $\ell_2(t) = L^{-q} \psi_q(L t)$. -/
@[expose] noncomputable def fnEll2 (q L t : ℝ) : ℝ :=
  L ^ (-q) * fnPsiQ q (L * t)

/-- Definitional equality for `Papers.arxiv_2512_10012.fnEll2`. -/
lemma fnEll2_def (q L t : ℝ) : fnEll2 q L t = L ^ (-q) * fnPsiQ q (L * t) := rfl

/-- Auxiliary constant $\alpha_{q,D} = D^2 \min\{1/q, 1/5\} + 1$. -/
@[expose] noncomputable def fnAlphaConst (q D : ℝ) : ℝ :=
  D ^ 2 * min (1 / q) (1 / 5) + 1

/-- Definitional equality for `Papers.arxiv_2512_10012.fnAlphaConst`. -/
lemma fnAlphaConst_def (q D : ℝ) :
    fnAlphaConst q D = D ^ 2 * min (1 / q) (1 / 5) + 1 := rfl

/-- Smooth-space Fuk–Nagaev polynomial constant
$\tilde{c}_{q,D} = \frac{1}{2q} + D^2 \min\{1/q, 1/5\} + 1 + \mathbf{1}_{q > 3}\frac{D^2 q}{3}$. -/
@[expose] noncomputable def fnSmoothConst (q D : ℝ) : ℝ :=
  1 / (2 * q) + D ^ 2 * min (1 / q) (1 / 5) + 1 + if 3 < q then D ^ 2 * q / 3 else 0

/-- Definitional equality for `Papers.arxiv_2512_10012.fnSmoothConst`. -/
lemma fnSmoothConst_def (q D : ℝ) :
    fnSmoothConst q D =
      1 / (2 * q) + D ^ 2 * min (1 / q) (1 / 5) + 1 + if 3 < q then D ^ 2 * q / 3 else 0 := rfl

/-- Decomposition $\tilde{c}_{q,D} = \frac{1}{2q} + \alpha_{q,D} +
\mathbf{1}_{q > 3} \frac{D^2 q}{3}$. -/
theorem fnSmoothConst_eq_add_fnAlphaConst (q D : ℝ) :
    fnSmoothConst q D =
      1 / (2 * q) + fnAlphaConst q D + if 3 < q then D ^ 2 * q / 3 else 0 := by
  rw [fnSmoothConst_def, fnAlphaConst_def]; ring

/-- At `D = 1` (Hilbert spaces), `fnSmoothConst q 1` equals `fnConst q 1`. -/
theorem fnSmoothConst_one (q : ℝ) : fnSmoothConst q 1 = fnConst q 1 := by
  rw [fnSmoothConst_def, fnConst_def]; ring

/-- For `0 ≤ q` and `1 ≤ D`, `fnConst q D ≤ fnSmoothConst q D`. -/
theorem fnConst_le_fnSmoothConst {q D : ℝ} (hq : 0 ≤ q) (hD : 1 ≤ D) :
    fnConst q D ≤ fnSmoothConst q D := by
  rw [fnConst_def, fnSmoothConst_def]
  have hD2 : 1 ≤ D ^ 2 := by nlinarith
  have hmin : 0 ≤ min (1 / q) (1 / 5) := le_min (by positivity) (by norm_num)
  nlinarith

/-! ### Finite-support representation, nonnegativity, and ray monotonicity -/

lemma fnEll1_eq_sum (σ q t : ℝ) :
    fnEll1 σ q t = ∑ k ∈ Finset.range (Nat.ceil q + 1),
      if 2 < (k : ℝ) ∧ (k : ℝ) < q then
        σ ^ (2 * (q - (k : ℝ)) / (q - 2)) * (t ^ k / (k ! : ℝ)) else 0 := by
  rw [fnEll1_def]
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [ite_eq_right]
  rintro ⟨_, hkq⟩
  have hk_real : (k : ℝ) ≤ (Nat.ceil q : ℝ) := hkq.le.trans (Nat.le_ceil q)
  have hk_ceil : k ≤ Nat.ceil q := by exact_mod_cast hk_real
  exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_ceil)) hk

lemma fnEll0_nonneg (σ t : ℝ) : 0 ≤ fnEll0 σ t := by
  rw [fnEll0_def]; positivity

lemma fnEll1_nonneg {σ q t : ℝ} (hσ : 0 ≤ σ) (ht : 0 ≤ t) : 0 ≤ fnEll1 σ q t := by
  rw [fnEll1_eq_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs with hk
  · exact mul_nonneg (Real.rpow_nonneg hσ _) (div_nonneg (pow_nonneg ht k) (Nat.cast_nonneg _))
  · exact le_rfl

lemma fnEll2_nonneg {q L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) : 0 ≤ fnEll2 q L t := by
  rw [fnEll2_def, fnPsiQ_def]
  refine mul_nonneg (Real.rpow_nonneg hL.le _) (tsum_nonneg fun k ↦ ?_)
  split_ifs
  · exact div_nonneg (pow_nonneg (mul_nonneg hL.le ht) k) (Nat.cast_nonneg _)
  · exact le_rfl

lemma fnEll1_eq_zero_of_le_three {q : ℝ} (hq : q ≤ 3) (σ t : ℝ) : fnEll1 σ q t = 0 := by
  rw [fnEll1_eq_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [ite_eq_right]
  rintro ⟨hk2, hkq⟩
  have h1 : (2 : ℝ) < (k : ℝ) := hk2
  have h2 : (k : ℝ) < 3 := hkq.trans_le hq
  have hk_gt : 2 < k := by exact_mod_cast h1
  have hk_lt : k < 3 := by exact_mod_cast h2
  omega

private lemma monotoneOn_inv_mul_fnEll0 {σ : ℝ} :
    MonotoneOn (fun t : ℝ ↦ t⁻¹ * fnEll0 σ t) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  have h1 : t₁⁻¹ * fnEll0 σ t₁ = σ ^ 2 / 2 * t₁ := by
    rw [fnEll0_def]; field_simp [ht₁.ne']
  have h2 : t₂⁻¹ * fnEll0 σ t₂ = σ ^ 2 / 2 * t₂ := by
    rw [fnEll0_def]; field_simp [ht₂.ne']
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

private lemma monotoneOn_inv_mul_fnEll1 {σ q : ℝ} (hσ : 0 ≤ σ) :
    MonotoneOn (fun t : ℝ ↦ t⁻¹ * fnEll1 σ q t) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  simp only [fnEll1_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  split_ifs with hk
  · have hk2 : 2 < k := by exact_mod_cast hk.1
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hpow1 : t₁⁻¹ * (σ ^ (2 * (q - ((m + 1 : ℕ) : ℝ)) / (q - 2)) *
        (t₁ ^ (m + 1) / ((m + 1)! : ℝ))) =
        σ ^ (2 * (q - ((m + 1 : ℕ) : ℝ)) / (q - 2)) / ((m + 1)! : ℝ) * t₁ ^ m := by
      rw [pow_succ']; field_simp [ht₁.ne']
    have hpow2 : t₂⁻¹ * (σ ^ (2 * (q - ((m + 1 : ℕ) : ℝ)) / (q - 2)) *
        (t₂ ^ (m + 1) / ((m + 1)! : ℝ))) =
        σ ^ (2 * (q - ((m + 1 : ℕ) : ℝ)) / (q - 2)) / ((m + 1)! : ℝ) * t₂ ^ m := by
      rw [pow_succ']; field_simp [ht₂.ne']
    rw [hpow1, hpow2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₁.le hle m)
      (div_nonneg (Real.rpow_nonneg hσ _) (Nat.cast_nonneg _))
  · simp

private lemma monotoneOn_inv_mul_fnEll2 {q L : ℝ} (hq : 2 < q) (hL : 0 < L) :
    MonotoneOn (fun t : ℝ ↦ t⁻¹ * fnEll2 q L t) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have ht₁' : 0 < t₁ := ht₁
  have ht₂' : 0 < t₂ := ht₂
  dsimp only
  simp only [fnEll2_def, fnPsiQ_def]
  have hrew1 : t₁⁻¹ * (L ^ (-q) * ∑' k : ℕ, if q ≤ (k : ℝ) then (L * t₁) ^ k / (k ! : ℝ) else 0) =
      L ^ (-q) * (t₁⁻¹ * ∑' k : ℕ, if q ≤ (k : ℝ) then (L * t₁) ^ k / (k ! : ℝ) else 0) := by ring
  have hrew2 : t₂⁻¹ * (L ^ (-q) * ∑' k : ℕ, if q ≤ (k : ℝ) then (L * t₂) ^ k / (k ! : ℝ) else 0) =
      L ^ (-q) * (t₂⁻¹ * ∑' k : ℕ, if q ≤ (k : ℝ) then (L * t₂) ^ k / (k ! : ℝ) else 0) := by ring
  rw [hrew1, hrew2]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hL.le _)
  have hsum1 : Summable (fun k : ℕ ↦ if q ≤ (k : ℝ) then (L * t₁) ^ k / (k ! : ℝ) else 0) :=
    (Real.summable_pow_div_factorial (L * t₁)).of_nonneg_of_le
      (fun k ↦ by split_ifs <;> positivity) (fun k ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hsum2 : Summable (fun k : ℕ ↦ if q ≤ (k : ℝ) then (L * t₂) ^ k / (k ! : ℝ) else 0) :=
    (Real.summable_pow_div_factorial (L * t₂)).of_nonneg_of_le
      (fun k ↦ by split_ifs <;> positivity) (fun k ↦ by split_ifs <;> [exact le_rfl; positivity])
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine (hsum1.mul_left t₁⁻¹).tsum_le_tsum (fun k ↦ ?_) (hsum2.mul_left t₂⁻¹)
  split_ifs with hk
  · have hk2 : 2 < k := by
      have : (2 : ℝ) < (k : ℝ) := hq.trans_le hk
      exact_mod_cast this
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hpow1 : t₁⁻¹ * ((L * t₁) ^ (m + 1) / ((m + 1)! : ℝ)) =
        L ^ (m + 1) / ((m + 1)! : ℝ) * t₁ ^ m := by
      rw [mul_pow, pow_succ']; field_simp [ht₁'.ne']; exact pow_succ' _ _
    have hpow2 : t₂⁻¹ * ((L * t₂) ^ (m + 1) / ((m + 1)! : ℝ)) =
        L ^ (m + 1) / ((m + 1)! : ℝ) * t₂ ^ m := by
      rw [mul_pow, pow_succ']; field_simp [ht₂'.ne']; exact pow_succ' _ _
    rw [hpow1, hpow2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₁'.le hle m) (by positivity)
  · simp

private lemma monotoneOn_inv_mul_const {c : ℝ} {ψ : ℝ → ℝ} (hc : 0 ≤ c)
    (hm : MonotoneOn (fun t : ℝ ↦ t⁻¹ * ψ t) (Set.Ioi 0)) :
    MonotoneOn (fun t : ℝ ↦ t⁻¹ * (c * ψ t)) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  have h1 : t₁⁻¹ * (c * ψ t₁) = c * (t₁⁻¹ * ψ t₁) := by ring
  have h2 : t₂⁻¹ * (c * ψ t₂) = c * (t₂⁻¹ * ψ t₂) := by ring
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left (hm ht₁ ht₂ hle) hc

private lemma monotoneOn_inv_mul_add {ψ₁ ψ₂ : ℝ → ℝ}
    (hm₁ : MonotoneOn (fun t : ℝ ↦ t⁻¹ * ψ₁ t) (Set.Ioi 0))
    (hm₂ : MonotoneOn (fun t : ℝ ↦ t⁻¹ * ψ₂ t) (Set.Ioi 0)) :
    MonotoneOn (fun t : ℝ ↦ t⁻¹ * (ψ₁ t + ψ₂ t)) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  have h1 : t₁⁻¹ * (ψ₁ t₁ + ψ₂ t₁) = t₁⁻¹ * ψ₁ t₁ + t₁⁻¹ * ψ₂ t₁ := mul_add _ _ _
  have h2 : t₂⁻¹ * (ψ₁ t₂ + ψ₂ t₂) = t₂⁻¹ * ψ₁ t₂ + t₂⁻¹ * ψ₂ t₂ := mul_add _ _ _
  rw [h1, h2]
  exact add_le_add (hm₁ ht₁ ht₂ hle) (hm₂ ht₁ ht₂ hle)

/-! ### Steps 1–7 of the inverse-Legendre Chernoff optimization -/

/-- **Step 1**: For `q > 2`, `D : ℝ`, `0 < xhat`, and `L = Real.exp (xhat / q)`,
`invLegendre (fun t ↦ D ^ 2 * fnEll2 q L t) xhat ≤ fnAlphaConst q D * L`. -/
theorem invLegendre_mul_fnEll2_le {q D xhat : ℝ} (hq : 2 < q) (hx : 0 < xhat) :
    let L := Real.exp (xhat / q)
    invLegendre (fun t ↦ D ^ 2 * fnEll2 q L t) xhat ≤ fnAlphaConst q D * L := by
  intro L
  have hq0 : 0 < q := by linarith
  have hL : 0 < L := Real.exp_pos _
  have hψ_nn : ∀ t > 0, 0 ≤ D ^ 2 * fnEll2 q L t :=
    fun t ht ↦ mul_nonneg (sq_nonneg D) (fnEll2_nonneg hL ht.le)
  have hs : 0 < xhat / L := div_pos hx hL
  have hle_eval : invLegendre (fun t ↦ D ^ 2 * fnEll2 q L t) xhat ≤
      (xhat / L)⁻¹ * (D ^ 2 * fnEll2 q L (xhat / L) + xhat) :=
    invLegendre_le hs hψ_nn hx.le
  have hL_mul : L * (xhat / L) = xhat := mul_div_cancel₀ _ hL.ne'
  have hLq_exp : L ^ (-q) * Real.exp xhat = 1 := by
    rw [Real.rpow_def_of_pos hL, Real.log_exp, ← Real.exp_add]
    have hzero : xhat / q * (-q) + xhat = 0 := by field_simp [hq0.ne']; ring
    rw [hzero, Real.exp_zero]
  have hpsi_le : fnPsiQ q xhat ≤ min (1 / q) (1 / 5) * xhat * Real.exp xhat :=
    Real.tsum_ite_div_factorial_le hq hx.le
  have hrew : (xhat / L)⁻¹ * (D ^ 2 * fnEll2 q L (xhat / L) + xhat) =
      D ^ 2 * L ^ (-q) * xhat⁻¹ * fnPsiQ q xhat * L + L := by
    rw [fnEll2_def, hL_mul, inv_div]
    field_simp [hx.ne', hL.ne']
  have hstep : D ^ 2 * L ^ (-q) * xhat⁻¹ * fnPsiQ q xhat * L ≤
      D ^ 2 * min (1 / q) (1 / 5) * L := by
    have h1 := mul_le_mul_of_nonneg_left hpsi_le
      (show 0 ≤ D ^ 2 * L ^ (-q) * xhat⁻¹ by positivity)
    have h2 : D ^ 2 * L ^ (-q) * xhat⁻¹ * (min (1 / q) (1 / 5) * xhat * Real.exp xhat) =
        D ^ 2 * min (1 / q) (1 / 5) * (L ^ (-q) * Real.exp xhat) := by
      field_simp [hx.ne']
    rw [h2, hLq_exp, mul_one] at h1
    exact mul_le_mul_of_nonneg_right h1 hL.le
  rw [hrew] at hle_eval
  rw [fnAlphaConst_def]
  linarith

/-- **Step 2**: Exact quadratic transform
`invLegendre (fun t ↦ D ^ 2 * fnEll0 σ t) xhat = D * σ * √(2 * xhat)` for `0 ≤ D`, `0 ≤ σ`,
`0 ≤ xhat`. -/
theorem invLegendre_mul_fnEll0_eq {D σ xhat : ℝ} (hD : 0 ≤ D) (hσ : 0 ≤ σ) (hx : 0 ≤ xhat) :
    invLegendre (fun t ↦ D ^ 2 * fnEll0 σ t) xhat = D * σ * Real.sqrt (2 * xhat) := by
  have hfn : (fun t : ℝ ↦ D ^ 2 * fnEll0 σ t) = fun t ↦ (D ^ 2 * σ ^ 2) * t ^ 2 / 2 := by
    ext t; rw [fnEll0_def]; ring
  rw [hfn, invLegendre_quad_eq (by positivity) hx]
  have hsq : Real.sqrt (2 * (D ^ 2 * σ ^ 2) * xhat) =
      Real.sqrt ((D * σ) ^ 2 * (2 * xhat)) := by congr 1; ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hD hσ)]

/-- **Step 3**: For `2 < q ≤ 3`, `0 ≤ D`, `0 ≤ σ`, `0 < xhat`, and `L = Real.exp (xhat / q)`,
`invLegendre (fun t ↦ D ^ 2 * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t)) xhat ≤
D * σ * √(2 * xhat) + fnAlphaConst q D * L`. -/
theorem invLegendre_cgf_le_of_le_three {q D σ xhat : ℝ} (hq2 : 2 < q) (hq3 : q ≤ 3)
    (hD : 0 ≤ D) (hσ : 0 ≤ σ) (hx : 0 < xhat) :
    let L := Real.exp (xhat / q)
    invLegendre (fun t ↦ D ^ 2 * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t)) xhat ≤
      D * σ * Real.sqrt (2 * xhat) + fnAlphaConst q D * L := by
  intro L
  have hfn : (fun t : ℝ ↦ D ^ 2 * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t)) =
      (fun t ↦ D ^ 2 * fnEll0 σ t) + (fun t ↦ D ^ 2 * fnEll2 q L t) := by
    ext t; simp [fnEll1_eq_zero_of_le_three hq3]; ring
  rw [hfn]
  have hL : 0 < L := Real.exp_pos _
  have hadd := invLegendre_add_le hx.le
    (fun t _ ↦ mul_nonneg (sq_nonneg D) (fnEll0_nonneg σ t))
    (fun t ht ↦ mul_nonneg (sq_nonneg D) (fnEll2_nonneg hL ht.le))
    (monotoneOn_inv_mul_const (sq_nonneg D) monotoneOn_inv_mul_fnEll0)
    (monotoneOn_inv_mul_const (sq_nonneg D) (monotoneOn_inv_mul_fnEll2 hq2 hL))
  exact hadd.trans (add_le_add (invLegendre_mul_fnEll0_eq hD hσ hx.le).le
    (invLegendre_mul_fnEll2_le hq2 hx))

/-- **Step 4**: For `3 < q`, `1 ≤ D`, `0 ≤ σ`, `0 < xhat`, and `L = Real.exp (xhat / q)`,
`invLegendre (fun t ↦ D ^ 2 * (fnEll1 σ q t + fnEll2 q L t)) xhat ≤
fnAlphaConst q D * L + D ^ 2 * (xhat * Real.exp 1 / 3) * fnEll1 σ q (q / Real.exp 1)`. -/
theorem invLegendre_mul_fnEll1_add_fnEll2_le {q D σ xhat : ℝ} (hq : 3 < q) (hD : 1 ≤ D)
    (hσ : 0 ≤ σ) (hx : 0 < xhat) :
    let L := Real.exp (xhat / q)
    invLegendre (fun t ↦ D ^ 2 * (fnEll1 σ q t + fnEll2 q L t)) xhat ≤
      fnAlphaConst q D * L + D ^ 2 * (xhat * Real.exp 1 / 3) * fnEll1 σ q (q / Real.exp 1) := by
  intro L
  have hq0 : 0 < q := by linarith
  have hq2 : 2 < q := by linarith
  have hL : 0 < L := Real.exp_pos _
  have h1L : 1 ≤ L := Real.one_le_exp (div_nonneg hx.le hq0.le)
  have hs : 0 < xhat / L := div_pos hx hL
  have hψ_nn : ∀ t > 0, 0 ≤ D ^ 2 * (fnEll1 σ q t + fnEll2 q L t) :=
    fun t ht ↦ mul_nonneg (sq_nonneg D)
      (add_nonneg (fnEll1_nonneg hσ ht.le) (fnEll2_nonneg hL ht.le))
  have hle_eval : invLegendre (fun t ↦ D ^ 2 * (fnEll1 σ q t + fnEll2 q L t)) xhat ≤
      (xhat / L)⁻¹ * (D ^ 2 * (fnEll1 σ q (xhat / L) + fnEll2 q L (xhat / L)) + xhat) :=
    invLegendre_le hs hψ_nn hx.le
  have hL_mul : L * (xhat / L) = xhat := mul_div_cancel₀ _ hL.ne'
  have hLq_exp : L ^ (-q) * Real.exp xhat = 1 := by
    rw [Real.rpow_def_of_pos hL, Real.log_exp, ← Real.exp_add]
    have hzero : xhat / q * (-q) + xhat = 0 := by field_simp [hq0.ne']; ring
    rw [hzero, Real.exp_zero]
  have hpsi_le : fnPsiQ q xhat ≤ min (1 / q) (1 / 5) * xhat * Real.exp xhat :=
    Real.tsum_ite_div_factorial_le hq2 hx.le
  have hpart2 : (xhat / L)⁻¹ * (D ^ 2 * fnEll2 q L (xhat / L) + xhat) ≤ fnAlphaConst q D * L := by
    have hrew : (xhat / L)⁻¹ * (D ^ 2 * fnEll2 q L (xhat / L) + xhat) =
        D ^ 2 * L ^ (-q) * xhat⁻¹ * fnPsiQ q xhat * L + L := by
      rw [fnEll2_def, hL_mul, inv_div]; field_simp [hx.ne', hL.ne']
    have h1 := mul_le_mul_of_nonneg_left hpsi_le
      (show 0 ≤ D ^ 2 * L ^ (-q) * xhat⁻¹ by positivity)
    have h2 : D ^ 2 * L ^ (-q) * xhat⁻¹ * (min (1 / q) (1 / 5) * xhat * Real.exp xhat) =
        D ^ 2 * min (1 / q) (1 / 5) * (L ^ (-q) * Real.exp xhat) := by
      field_simp [hx.ne']
    rw [h2, hLq_exp, mul_one] at h1
    rw [hrew, fnAlphaConst_def]
    linarith [mul_le_mul_of_nonneg_right h1 hL.le]
  have hxL_le : xhat / L ≤ q / Real.exp 1 := by
    have hse : xhat / q ≤ Real.exp (xhat / q - 1) := by
      linarith [Real.add_one_le_exp (xhat / q - 1)]
    rw [Real.exp_sub, div_le_div_iff₀ hq0 (Real.exp_pos 1)] at hse
    dsimp only [L]
    rw [div_le_div_iff₀ hL (Real.exp_pos 1)]
    linarith
  have hmono_sq : (xhat / L) ^ (-2 : ℝ) * fnEll1 σ q (xhat / L) ≤
      (q / Real.exp 1) ^ (-2 : ℝ) * fnEll1 σ q (q / Real.exp 1) := by
    simp only [fnEll1_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs with hk
    · have hk3 : 3 ≤ k := by
        have : (2 : ℝ) < (k : ℝ) := hk.1
        have : 2 < k := by exact_mod_cast this
        omega
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      have hrew1 : (xhat / L) ^ (-2 : ℝ) * (σ ^ (2 * (q - ((m + 2 : ℕ) : ℝ)) / (q - 2)) *
          ((xhat / L) ^ (m + 2) / ((m + 2)! : ℝ))) =
          σ ^ (2 * (q - ((m + 2 : ℕ) : ℝ)) / (q - 2)) / ((m + 2)! : ℝ) * (xhat / L) ^ m := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs.le, Real.rpow_natCast,
          pow_add]; field_simp [hs.ne']
      have hrew2 : (q / Real.exp 1) ^ (-2 : ℝ) * (σ ^ (2 * (q - ((m + 2 : ℕ) : ℝ)) / (q - 2)) *
          ((q / Real.exp 1) ^ (m + 2) / ((m + 2)! : ℝ))) =
          σ ^ (2 * (q - ((m + 2 : ℕ) : ℝ)) / (q - 2)) / ((m + 2)! : ℝ) *
            (q / Real.exp 1) ^ m := by
        have hqe_pos : 0 < q / Real.exp 1 := div_pos hq0 (Real.exp_pos 1)
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hqe_pos.le,
          Real.rpow_natCast, pow_add]; field_simp [hqe_pos.ne']
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hxL_le m)
        (div_nonneg (Real.rpow_nonneg hσ _) (Nat.cast_nonneg _))
    · simp
  have hpart1 : (xhat / L)⁻¹ * (D ^ 2 * fnEll1 σ q (xhat / L)) ≤
      D ^ 2 * (xhat * Real.exp 1 / 3) * fnEll1 σ q (q / Real.exp 1) := by
    have hsplit : (xhat / L)⁻¹ * fnEll1 σ q (xhat / L) =
        (xhat / L) * ((xhat / L) ^ (-2 : ℝ) * fnEll1 σ q (xhat / L)) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs.le, Real.rpow_natCast]
      field_simp [hs.ne']
    have h1 := mul_le_mul_of_nonneg_left hmono_sq hs.le
    have hqe_pos : 0 < q / Real.exp 1 := div_pos hq0 (Real.exp_pos 1)
    have h2 : (xhat / L) * ((q / Real.exp 1) ^ (-2 : ℝ) * fnEll1 σ q (q / Real.exp 1)) =
        (xhat * Real.exp 1 / 3) * (3 / q) * (Real.exp 1 / (q * L)) *
          fnEll1 σ q (q / Real.exp 1) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hqe_pos.le,
        Real.rpow_natCast]
      field_simp [hq0.ne', (Real.exp_pos 1).ne', hL.ne']
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h3q : 3 / q ≤ 1 := (div_le_one hq0).mpr hq.le
    have heqL : Real.exp 1 / (q * L) ≤ 1 :=
      (div_le_one (mul_pos hq0 hL)).mpr (by nlinarith)
    have hcoef : (xhat * Real.exp 1 / 3) * (3 / q) * (Real.exp 1 / (q * L)) ≤
        xhat * Real.exp 1 / 3 := by
      calc (xhat * Real.exp 1 / 3) * (3 / q) * (Real.exp 1 / (q * L))
          ≤ (xhat * Real.exp 1 / 3) * 1 * 1 := by gcongr
        _ = xhat * Real.exp 1 / 3 := by ring
    have hfn1_nn : 0 ≤ fnEll1 σ q (q / Real.exp 1) := fnEll1_nonneg hσ hqe_pos.le
    have h3 := (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right hcoef hfn1_nn)
    calc (xhat / L)⁻¹ * (D ^ 2 * fnEll1 σ q (xhat / L))
        = D ^ 2 * ((xhat / L)⁻¹ * fnEll1 σ q (xhat / L)) := by ring
      _ = D ^ 2 * ((xhat / L) * ((xhat / L) ^ (-2 : ℝ) * fnEll1 σ q (xhat / L))) := by rw [hsplit]
      _ ≤ D ^ 2 * ((xhat * Real.exp 1 / 3) * fnEll1 σ q (q / Real.exp 1)) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg D)
      _ = D ^ 2 * (xhat * Real.exp 1 / 3) * fnEll1 σ q (q / Real.exp 1) := by ring
  have hdecomp : (xhat / L)⁻¹ * (D ^ 2 * (fnEll1 σ q (xhat / L) + fnEll2 q L (xhat / L)) + xhat) =
      (xhat / L)⁻¹ * (D ^ 2 * fnEll1 σ q (xhat / L)) +
        (xhat / L)⁻¹ * (D ^ 2 * fnEll2 q L (xhat / L) + xhat) := by ring
  rw [hdecomp] at hle_eval
  linarith

private lemma two_mul_three_pow_le_factorial : ∀ m : ℕ, (2 : ℝ) * (3 : ℝ) ^ m ≤ ((m + 2)! : ℝ)
  | 0 => by norm_num
  | m + 1 => by
    have ih := two_mul_three_pow_le_factorial m
    rw [Nat.factorial_succ (m + 2)]
    push_cast
    have hm : (3 : ℝ) ≤ (m : ℝ) + 2 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    calc (2 : ℝ) * (3 : ℝ) ^ (m + 1) = 3 * (2 * (3 : ℝ) ^ m) := by ring
      _ ≤ ((m : ℝ) + 2 + 1) * ((m + 2)! : ℝ) :=
          mul_le_mul hm ih (by positivity) (by positivity)

/-- **Step 5**: For `3 < q`, `1 ≤ D`, `0 < σ`, and `0 < xhat`,
`invLegendre (fun t ↦ D ^ 2 * (fnEll0 σ t + fnEll1 σ q t)) xhat ≤
σ ^ (-2 / (q - 2)) * (xhat / 3) + D * σ * √(2 * xhat)`. -/
theorem invLegendre_mul_fnEll0_add_fnEll1_le {q D σ xhat : ℝ} (hq : 3 < q) (hD : 1 ≤ D)
    (hσ : 0 < σ) (hx : 0 < xhat) :
    invLegendre (fun t ↦ D ^ 2 * (fnEll0 σ t + fnEll1 σ q t)) xhat ≤
      σ ^ (-2 / (q - 2)) * (xhat / 3) + D * σ * Real.sqrt (2 * xhat) := by
  have hq2 : 0 < q - 2 := by linarith
  set r : ℝ := σ ^ (-2 / (q - 2))
  have hr : 0 < r := Real.rpow_pos_of_pos hσ _
  set c : ℝ := r / 3
  have hc : 0 < c := div_pos hr (by norm_num)
  set v : ℝ := D ^ 2 * σ ^ 2
  have hv : 0 ≤ v := by positivity
  have hdom : ∀ t ∈ Set.Ioo 0 c⁻¹,
      D ^ 2 * (fnEll0 σ t + fnEll1 σ q t) ≤ v * t ^ 2 / (2 * (1 - c * t)) := by
    intro t ⟨ht0, htc⟩
    have hct1 : c * t < 1 := by
      simpa [mul_inv_cancel₀ hc.ne'] using mul_lt_mul_of_pos_left htc hc
    have h1ct : 0 < 1 - c * t := by linarith
    set N : ℕ := Nat.ceil q + 1
    have hsum_eq : fnEll0 σ t + fnEll1 σ q t =
        ∑ k ∈ Finset.range N, if 2 ≤ (k : ℝ) ∧ (k : ℝ) < q then
          σ ^ (2 * (q - (k : ℝ)) / (q - 2)) * (t ^ k / (k ! : ℝ)) else 0 := by
      have hceil3 : 3 ≤ Nat.ceil q := by
        exact_mod_cast (show (3 : ℝ) ≤ (Nat.ceil q : ℝ) by linarith [Nat.le_ceil q])
      have hN3 : 3 ≤ N := by dsimp [N]; omega
      rw [fnEll1_eq_sum]
      change fnEll0 σ t + ∑ k ∈ Finset.range N, _ = _
      have hsplit := Finset.sum_range_add (fun k ↦ if 2 ≤ (k : ℝ) ∧ (k : ℝ) < q then
        σ ^ (2 * (q - (k : ℝ)) / (q - 2)) * (t ^ k / (k ! : ℝ)) else 0) 3 (N - 3)
      have hN_eq : 3 + (N - 3) = N := Nat.add_sub_of_le hN3
      rw [← hN_eq, hsplit]
      have hsplit2 := Finset.sum_range_add (fun k ↦ if 2 < (k : ℝ) ∧ (k : ℝ) < q then
        σ ^ (2 * (q - (k : ℝ)) / (q - 2)) * (t ^ k / (k ! : ℝ)) else 0) 3 (N - 3)
      rw [hsplit2]
      have hhead1 : ∑ k ∈ Finset.range 3, (if 2 ≤ (k : ℝ) ∧ (k : ℝ) < q then
          σ ^ (2 * (q - (k : ℝ)) / (q - 2)) * (t ^ k / (k ! : ℝ)) else 0) = fnEll0 σ t := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
          Nat.cast_one, Nat.cast_ofNat]
        have h0 : ¬ ((2 : ℝ) ≤ 0 ∧ (0 : ℝ) < q) := by norm_num
        have h1 : ¬ ((2 : ℝ) ≤ 1 ∧ (1 : ℝ) < q) := by norm_num
        have h2 : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) < q := ⟨le_rfl, by linarith⟩
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, fnEll0_def]
        have hexp : 2 * (q - 2) / (q - 2) = 2 := by field_simp [hq2.ne']
        rw [hexp, Real.rpow_two]
        have hfac2 : ((2 : ℕ)! : ℝ) = 2 := by norm_num
        rw [hfac2]; ring
      have hhead2 : ∑ k ∈ Finset.range 3, (if 2 < (k : ℝ) ∧ (k : ℝ) < q then
          σ ^ (2 * (q - (k : ℝ)) / (q - 2)) * (t ^ k / (k ! : ℝ)) else 0) = 0 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
          Nat.cast_one, Nat.cast_ofNat]
        rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num),
          ite_eq_right (by norm_num)]; ring
      have htail : ∑ x ∈ Finset.range (N - 3), (if 2 < ((3 + x : ℕ) : ℝ) ∧ ((3 + x : ℕ) : ℝ) < q
          then σ ^ (2 * (q - ((3 + x : ℕ) : ℝ)) / (q - 2)) * (t ^ (3 + x) / ((3 + x)! : ℝ))
          else 0) = ∑ x ∈ Finset.range (N - 3), (if 2 ≤ ((3 + x : ℕ) : ℝ) ∧ ((3 + x : ℕ) : ℝ) < q
          then σ ^ (2 * (q - ((3 + x : ℕ) : ℝ)) / (q - 2)) * (t ^ (3 + x) / ((3 + x)! : ℝ))
          else 0) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hx3 : (2 : ℝ) < ((3 + x : ℕ) : ℝ) := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) x]
        by_cases hxq : ((3 + x : ℕ) : ℝ) < q
        · rw [ite_eq_left ⟨hx3, hxq⟩, ite_eq_left ⟨hx3.le, hxq⟩]
        · rw [ite_eq_right (fun h ↦ hxq h.2), ite_eq_right (fun h ↦ hxq h.2)]
      rw [hhead1, hhead2, htail]; ring
    have hgeom_sum : ∑ m ∈ Finset.range N, (c * t) ^ m ≤ 1 / (1 - c * t) := by
      have hgeom := geom_sum_eq (show c * t ≠ 1 by linarith) N
      have hct_nn : 0 ≤ c * t := mul_nonneg hc.le ht0.le
      have hpow_le : (c * t) ^ N ≤ 1 := pow_le_one₀ hct_nn hct1.le
      have hmul_le : ((c * t) ^ N - 1) * (1 - c * t) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) h1ct.le
      have hid : (c * t) ^ N - 1 = (1 - (c * t) ^ N) * (-1) := by ring
      have hquot : ((c * t) ^ N - 1) / (c * t - 1) = (1 - (c * t) ^ N) / (1 - c * t) := by
        field_simp [show c * t - 1 ≠ 0 by linarith, h1ct.ne']; ring
      rw [hgeom, hquot, div_le_div_iff₀ h1ct h1ct]
      nlinarith [pow_nonneg hct_nn N]
    have hfin_le : fnEll0 σ t + fnEll1 σ q t ≤
        σ ^ 2 * t ^ 2 / 2 * ∑ m ∈ Finset.range (N - 2), (c * t) ^ m := by
      have hceil3 : 3 ≤ Nat.ceil q := by
        exact_mod_cast (show (3 : ℝ) ≤ (Nat.ceil q : ℝ) by linarith [Nat.le_ceil q])
      have hN2 : 2 ≤ N := by dsimp [N]; omega
      rw [hsum_eq, Finset.mul_sum]
      conv_lhs => rw [← Nat.add_sub_of_le hN2, Finset.sum_range_add]
      have hzero2 : ∑ k ∈ Finset.range 2, (if 2 ≤ (k : ℝ) ∧ (k : ℝ) < q then
          σ ^ (2 * (q - (k : ℝ)) / (q - 2)) * (t ^ k / (k ! : ℝ)) else 0) = 0 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
          Nat.cast_one]
        rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]; ring
      rw [hzero2, zero_add]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      split_ifs with hk
      · have hσ_split : σ ^ (2 * (q - ((2 + m : ℕ) : ℝ)) / (q - 2)) =
            σ ^ 2 * r ^ m := by
          dsimp only [r]
          rw [← Real.rpow_natCast σ 2, ← Real.rpow_natCast (σ ^ (-2 / (q - 2))) m,
            ← Real.rpow_mul hσ.le, ← Real.rpow_add hσ]
          congr 1; push_cast; field_simp [hq2.ne']; ring
        have hfact : σ ^ 2 * r ^ m * (t ^ (2 + m) / ((2 + m)! : ℝ)) ≤
            σ ^ 2 * t ^ 2 / 2 * (c * t) ^ m := by
          have hfac_ge := two_mul_three_pow_le_factorial m
          have hdiv_le : 1 / ((2 + m)! : ℝ) ≤ 1 / ((2 : ℝ) * (3 : ℝ) ^ m) := by
            rw [Nat.add_comm 2 m]
            exact one_div_le_one_div_of_le (by positivity) hfac_ge
          have hrew_lhs : σ ^ 2 * r ^ m * (t ^ (2 + m) / ((2 + m)! : ℝ)) =
              (σ ^ 2 * r ^ m * t ^ (2 + m)) * (1 / ((2 + m)! : ℝ)) := by ring
          have hrew_rhs : σ ^ 2 * t ^ 2 / 2 * (c * t) ^ m =
              (σ ^ 2 * r ^ m * t ^ (2 + m)) * (1 / ((2 : ℝ) * (3 : ℝ) ^ m)) := by
            dsimp only [c]; rw [mul_pow, div_pow, pow_add]; ring
          rw [hrew_lhs, hrew_rhs]
          exact mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        rwa [hσ_split]
      · positivity
    have hgeom_sub : ∑ m ∈ Finset.range (N - 2), (c * t) ^ m ≤ ∑ m ∈ Finset.range N, (c * t) ^ m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ ↦ pow_nonneg (mul_nonneg hc.le ht0.le) _)
    calc D ^ 2 * (fnEll0 σ t + fnEll1 σ q t)
        ≤ D ^ 2 * (σ ^ 2 * t ^ 2 / 2 * ∑ m ∈ Finset.range (N - 2), (c * t) ^ m) :=
          mul_le_mul_of_nonneg_left hfin_le (sq_nonneg D)
      _ ≤ D ^ 2 * (σ ^ 2 * t ^ 2 / 2 * (1 / (1 - c * t))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hgeom_sub.trans hgeom_sum) (by positivity)) (sq_nonneg D)
      _ = v * t ^ 2 / (2 * (1 - c * t)) := by
          dsimp only [v]; field_simp [h1ct.ne']
  have hbercu := invLegendre_le_bercu_of_le hc hx hv
    (fun t ht ↦ mul_nonneg (sq_nonneg D)
      (add_nonneg (fnEll0_nonneg σ t) (fnEll1_nonneg hσ.le ht.le)))
    hdom
  have hrhs_eq : c * xhat + Real.sqrt (2 * xhat * v) =
      σ ^ (-2 / (q - 2)) * (xhat / 3) + D * σ * Real.sqrt (2 * xhat) := by
    have hsq : Real.sqrt (2 * xhat * v) = Real.sqrt ((D * σ) ^ 2 * (2 * xhat)) := by
      dsimp only [v]; congr 1; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (by linarith) hσ.le)]
    dsimp only [c, r]; ring
  exact hbercu.trans_eq hrhs_eq

/-- **Step 6**: For `3 < q`, `1 ≤ D`, `0 ≤ σ`, `0 < xhat`, and `L = Real.exp (xhat / q)`,
`invLegendre (fun t ↦ D ^ 2 * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t)) xhat ≤
D * σ * √(2 * xhat) + fnAlphaConst q D * L + D ^ 2 * Real.exp 1 * xhat / 3`. -/
theorem invLegendre_cgf_le_of_three_lt {q D σ xhat : ℝ} (hq : 3 < q) (hD : 1 ≤ D)
    (hσ : 0 ≤ σ) (hx : 0 < xhat) :
    let L := Real.exp (xhat / q)
    invLegendre (fun t ↦ D ^ 2 * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t)) xhat ≤
      D * σ * Real.sqrt (2 * xhat) + fnAlphaConst q D * L + D ^ 2 * Real.exp 1 * xhat / 3 := by
  intro L
  have hq2 : 2 < q := by linarith
  have hq_sub : 0 < q - 2 := by linarith
  have hL : 0 < L := Real.exp_pos _
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · have hfn0 : ∀ t : ℝ, fnEll0 0 t = 0 := fun t ↦ by simp [fnEll0_def]
    have hfn1 : ∀ t : ℝ, fnEll1 0 q t = 0 := fun t ↦ by
      rw [fnEll1_eq_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hk
      · have hpos : 0 < 2 * (q - (k : ℝ)) / (q - 2) := div_pos (by linarith [hk.2]) hq_sub
        rw [Real.zero_rpow hpos.ne', zero_mul]
      · rfl
    have hfn : (fun t : ℝ ↦ D ^ 2 * (fnEll0 0 t + fnEll1 0 q t + fnEll2 q L t)) =
        fun t ↦ D ^ 2 * fnEll2 q L t := by
      ext t; simp [hfn0, hfn1]
    rw [hfn, mul_zero, zero_mul]
    have h1 := invLegendre_mul_fnEll2_le (D := D) hq2 hx
    have h3 : 0 ≤ D ^ 2 * Real.exp 1 * xhat / 3 := by positivity
    linarith
  · have hbranch1 :
        invLegendre (fun t ↦ D ^ 2 * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t)) xhat ≤
          D * σ * Real.sqrt (2 * xhat) + fnAlphaConst q D * L +
            xhat / 3 * (D ^ 2 * Real.exp 1 * fnEll1 σ q (q / Real.exp 1)) := by
      have hsplit : (fun t : ℝ ↦ D ^ 2 * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t)) =
          (fun t ↦ D ^ 2 * fnEll0 σ t) + (fun t ↦ D ^ 2 * (fnEll1 σ q t + fnEll2 q L t)) := by
        ext t; simp only [Pi.add_apply]; ring
      rw [hsplit]
      have hadd := invLegendre_add_le (ψ₁ := fun t ↦ D ^ 2 * fnEll0 σ t)
        (ψ₂ := fun t ↦ D ^ 2 * (fnEll1 σ q t + fnEll2 q L t)) hx.le
        (fun t _ ↦ mul_nonneg (sq_nonneg D) (fnEll0_nonneg σ t))
        (fun t ht ↦ mul_nonneg (sq_nonneg D)
          (add_nonneg (fnEll1_nonneg hσ_pos.le ht.le) (fnEll2_nonneg hL ht.le)))
        (monotoneOn_inv_mul_const (sq_nonneg D) monotoneOn_inv_mul_fnEll0)
        (monotoneOn_inv_mul_const (sq_nonneg D)
          (monotoneOn_inv_mul_add (monotoneOn_inv_mul_fnEll1 hσ_pos.le)
            (monotoneOn_inv_mul_fnEll2 hq2 hL)))
      have h0 := invLegendre_mul_fnEll0_eq (by linarith : 0 ≤ D) hσ_pos.le hx.le
      have h12 := invLegendre_mul_fnEll1_add_fnEll2_le hq hD hσ_pos.le hx
      have heq : D ^ 2 * (xhat * Real.exp 1 / 3) * fnEll1 σ q (q / Real.exp 1) =
          xhat / 3 * (D ^ 2 * Real.exp 1 * fnEll1 σ q (q / Real.exp 1)) := by ring
      linarith [hadd, h0, h12, heq]
    have hbranch2 :
        invLegendre (fun t ↦ D ^ 2 * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t)) xhat ≤
          D * σ * Real.sqrt (2 * xhat) + fnAlphaConst q D * L +
            xhat / 3 * σ ^ (-2 / (q - 2)) := by
      have hsplit : (fun t : ℝ ↦ D ^ 2 * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t)) =
          (fun t ↦ D ^ 2 * (fnEll0 σ t + fnEll1 σ q t)) + (fun t ↦ D ^ 2 * fnEll2 q L t) := by
        ext t; simp only [Pi.add_apply]; ring
      rw [hsplit]
      have hadd := invLegendre_add_le (ψ₁ := fun t ↦ D ^ 2 * (fnEll0 σ t + fnEll1 σ q t))
        (ψ₂ := fun t ↦ D ^ 2 * fnEll2 q L t) hx.le
        (fun t ht ↦ mul_nonneg (sq_nonneg D)
          (add_nonneg (fnEll0_nonneg σ t) (fnEll1_nonneg hσ_pos.le ht.le)))
        (fun t ht ↦ mul_nonneg (sq_nonneg D) (fnEll2_nonneg hL ht.le))
        (monotoneOn_inv_mul_const (sq_nonneg D)
          (monotoneOn_inv_mul_add monotoneOn_inv_mul_fnEll0
            (monotoneOn_inv_mul_fnEll1 hσ_pos.le)))
        (monotoneOn_inv_mul_const (sq_nonneg D) (monotoneOn_inv_mul_fnEll2 hq2 hL))
      have h01 := invLegendre_mul_fnEll0_add_fnEll1_le hq hD hσ_pos hx
      have h2 := invLegendre_mul_fnEll2_le (D := D) hq2 hx
      have heq : σ ^ (-2 / (q - 2)) * (xhat / 3) = xhat / 3 * σ ^ (-2 / (q - 2)) := by ring
      linarith [hadd, h01, h2, heq]
    have hD2 : 1 ≤ D ^ 2 := by nlinarith
    have hmin_le : min (D ^ 2 * Real.exp 1 * fnEll1 σ q (q / Real.exp 1))
        (σ ^ (-2 / (q - 2))) ≤ D ^ 2 * Real.exp 1 := by
      by_cases hcase : σ ^ (-2 / (q - 2)) ≤ Real.exp 1
      · refine (min_le_right _ _).trans (hcase.trans ?_)
        nlinarith [Real.exp_pos 1]
      · push Not at hcase
        refine (min_le_left _ _).trans ?_
        have hfn1_le : fnEll1 σ q (q / Real.exp 1) ≤ 1 := by
          rw [fnEll1_eq_sum]
          have hsum_le : ∑ k ∈ Finset.range (Nat.ceil q + 1),
              (if 2 < (k : ℝ) ∧ (k : ℝ) < q then
                σ ^ (2 * (q - (k : ℝ)) / (q - 2)) * ((q / Real.exp 1) ^ k / (k ! : ℝ)) else 0) ≤
              ∑ k ∈ Finset.range (Nat.ceil q + 1),
                Real.exp (-q) * (q ^ k / (k ! : ℝ)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            split_ifs with hk
            · have hqk : 0 < q - (k : ℝ) := by linarith [hk.2]
              have hσ_term : σ ^ (2 * (q - (k : ℝ)) / (q - 2)) ≤ Real.exp ((k : ℝ) - q) := by
                have hbase : σ ^ (2 / (q - 2)) ≤ Real.exp (-1) := by
                  have hinv := inv_anti₀ (Real.exp_pos 1) hcase.le
                  rw [← Real.rpow_neg hσ_pos.le, neg_div, neg_neg] at hinv
                  rwa [Real.exp_neg]
                have hrp := Real.rpow_le_rpow (Real.rpow_nonneg hσ_pos.le _) hbase hqk.le
                rw [← Real.rpow_mul hσ_pos.le, ← Real.exp_mul] at hrp
                have he1 : 2 / (q - 2) * (q - (k : ℝ)) = 2 * (q - (k : ℝ)) / (q - 2) := by ring
                have he2 : -1 * (q - (k : ℝ)) = (k : ℝ) - q := by ring
                rwa [he1, he2] at hrp
              have hrew_term : Real.exp ((k : ℝ) - q) * ((q / Real.exp 1) ^ k / (k ! : ℝ)) =
                  Real.exp (-q) * (q ^ k / (k ! : ℝ)) := by
                rw [sub_eq_add_neg, Real.exp_add, div_pow, ← Real.exp_nat_mul, mul_one]
                field_simp [(Real.exp_pos k).ne']
              exact (mul_le_mul_of_nonneg_right hσ_term (by positivity)).trans_eq hrew_term
            · positivity
          have hpart : ∑ k ∈ Finset.range (Nat.ceil q + 1), Real.exp (-q) * (q ^ k / (k ! : ℝ)) ≤
              ∑' k : ℕ, Real.exp (-q) * (q ^ k / (k ! : ℝ)) :=
            ((Real.summable_pow_div_factorial q).mul_left (Real.exp (-q))).sum_le_tsum
              (Finset.range (Nat.ceil q + 1)) (fun k _ ↦ by positivity)
          rw [tsum_mul_left] at hpart
          have hseries : ∑' k : ℕ, q ^ k / (k ! : ℝ) = Real.exp q := by
            rw [Real.exp_eq_exp_ℝ]
            exact NormedSpace.expSeries_div_hasSum_exp q |>.tsum_eq
          rw [hseries, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hpart
          exact hsum_le.trans hpart
        have hD2_pos : 0 < D ^ 2 * Real.exp 1 := by positivity
        nlinarith
    have hmin_combined :
        invLegendre (fun t ↦ D ^ 2 * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t)) xhat ≤
          D * σ * Real.sqrt (2 * xhat) + fnAlphaConst q D * L +
            xhat / 3 * min (D ^ 2 * Real.exp 1 * fnEll1 σ q (q / Real.exp 1))
              (σ ^ (-2 / (q - 2))) :=
      le_min hbranch1 hbranch2 |>.trans_eq (by
        rw [mul_min_of_nonneg _ _ (by positivity), add_min])
    have hmul_min := mul_le_mul_of_nonneg_left hmin_le (show 0 ≤ xhat / 3 by positivity)
    have heq_end : xhat / 3 * (D ^ 2 * Real.exp 1) = D ^ 2 * Real.exp 1 * xhat / 3 := by ring
    linarith

/-- **Step 7**: Unified inverse-Legendre quantile bound for all `q > 2`, `1 ≤ D`, `0 ≤ σ`, and
`u ∈ Set.Ioo 0 1` with `xhat = Real.log (2 / u)` and `L = (2 / u) ^ (1 / q)`. -/
theorem quantile_bound_of_cgf_bound {q D σ u : ℝ} (hq : 2 < q) (hD : 1 ≤ D) (hσ : 0 ≤ σ)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    let xhat := Real.log (2 / u)
    let L := (2 / u) ^ (1 / q)
    1 / (2 * q) * (2 / u) ^ (1 / q) +
      invLegendre (fun t ↦ D ^ 2 * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t)) xhat ≤
      D * σ * Real.sqrt (2 * Real.log (2 / u)) + fnSmoothConst q D * (2 / u) ^ (1 / q) := by
  intro xhat L
  have hq0 : 0 < q := by linarith
  have h2u_gt_two : 2 < 2 / u := (lt_div_iff₀ hu.1).mpr (by linarith [hu.2])
  have h2u_pos : 0 < 2 / u := by linarith
  have hx_pos : 0 < xhat := Real.log_pos (by linarith)
  have hL_eq : Real.exp (xhat / q) = L := by
    dsimp only [xhat, L]
    rw [Real.rpow_def_of_pos h2u_pos, div_eq_mul_inv, one_div]
  rw [fnSmoothConst_eq_add_fnAlphaConst]
  by_cases hq3 : q ≤ 3
  · have h3 := invLegendre_cgf_le_of_le_three (D := D) hq hq3 (by linarith) hσ hx_pos
    rw [hL_eq] at h3
    rw [ite_eq_right (not_lt.mpr hq3), add_zero, add_mul]
    linarith
  · push Not at hq3
    have h6 := invLegendre_cgf_le_of_three_lt hq3 hD hσ hx_pos
    rw [hL_eq] at h6
    rw [ite_eq_left hq3, add_mul, add_mul]
    have hlog := Real.log_le_div_exp_mul_rpow h2u_pos hq0
    have hlog_mul : D ^ 2 * Real.exp 1 * xhat / 3 ≤ D ^ 2 * q / 3 * L := by
      have h1 : Real.exp 1 * xhat ≤ q * L := by
        calc Real.exp 1 * xhat ≤ Real.exp 1 * ((q / Real.exp 1) * L) :=
              mul_le_mul_of_nonneg_left hlog (Real.exp_pos 1).le
          _ = q * L := by field_simp [(Real.exp_pos 1).ne']
      calc D ^ 2 * Real.exp 1 * xhat / 3 = D ^ 2 / 3 * (Real.exp 1 * xhat) := by ring
        _ ≤ D ^ 2 / 3 * (q * L) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = D ^ 2 * q / 3 * L := by ring
    linarith

/-! ### Linear-in-`D` constant, drift shift, and linear-`D` quantile bound -/

/-- Linear-in-`D` Fuk–Nagaev polynomial constant
$c^{\mathrm{lin}}_{q,D} =
  \frac{1}{2q} + D \min\{1/q, 1/5\} + 1 + \mathbf{1}_{q > 3} \frac{D q}{3}$. -/
@[expose] noncomputable def fnLinConst (q D : ℝ) : ℝ :=
  1 / (2 * q) + D * min (1 / q) (1 / 5) + 1 + if 3 < q then D * q / 3 else 0

/-- Definitional equality for `Papers.arxiv_2512_10012.fnLinConst`. -/
lemma fnLinConst_def (q D : ℝ) :
    fnLinConst q D =
      1 / (2 * q) + D * min (1 / q) (1 / 5) + 1 + if 3 < q then D * q / 3 else 0 := rfl

/-- At `D = 1` (Hilbert spaces), `fnLinConst q 1` equals `fnConst q 1`. -/
@[simp] theorem fnLinConst_one (q : ℝ) : fnLinConst q 1 = fnConst q 1 := by
  rw [fnLinConst_def, fnConst_def]
  split_ifs <;> ring

/-- For `0 < q` and `0 ≤ D`, `fnLinConst q D` is strictly positive. -/
theorem fnLinConst_pos {q D : ℝ} (hq : 0 < q) (hD : 0 ≤ D) : 0 < fnLinConst q D := by
  rw [fnLinConst_def]
  have hmin : 0 ≤ min (1 / q) (1 / 5) := le_min (by positivity) (by norm_num)
  have h1 : 0 ≤ 1 / (2 * q) := by positivity
  have h2 : 0 ≤ D * min (1 / q) (1 / 5) := mul_nonneg hD hmin
  have h3 : 0 ≤ if 3 < q then D * q / 3 else 0 := by split_ifs <;> positivity
  linarith

/-- For `3 < q` and `1 ≤ D`, `fnLinConst q D ≤ fnConst q D`. -/
theorem fnLinConst_le_fnConst_of_three_lt {q D : ℝ} (hq : 3 < q) (hD : 1 ≤ D) :
    fnLinConst q D ≤ fnConst q D := by
  rw [fnLinConst_def, fnConst_def]
  simp only [hq, ↓reduceIte]
  have hmin : min (1 / q) (1 / 5) ≤ 1 / 5 := min_le_right _ _
  have hdiff :
      (1 / (2 * q) + min (1 / q) (1 / 5) + 1 + D ^ 2 * q / 3) -
        (1 / (2 * q) + D * min (1 / q) (1 / 5) + 1 + D * q / 3) =
      (D - 1) * (D * q / 3 - min (1 / q) (1 / 5)) := by ring
  have hfac : 0 ≤ D * q / 3 - min (1 / q) (1 / 5) := by nlinarith
  have hmul : 0 ≤ (D - 1) * (D * q / 3 - min (1 / q) (1 / 5)) :=
    mul_nonneg (by linarith) hfac
  linarith

/-- For `0 < q` and `1 ≤ D`, `fnLinConst q D ≤ fnSmoothConst q D`. -/
theorem fnLinConst_le_fnSmoothConst {q D : ℝ} (hq : 0 < q) (hD : 1 ≤ D) :
    fnLinConst q D ≤ fnSmoothConst q D := by
  rw [fnLinConst_def, fnSmoothConst_def]
  have hDle : D ≤ D ^ 2 := by nlinarith
  have hmin : 0 ≤ min (1 / q) (1 / 5) := le_min (by positivity) (by norm_num)
  split_ifs <;> nlinarith

/-- Adding a nonnegative linear drift `t ↦ t * c` to a nonnegative profile `ψ` increases its
inverse Legendre transform by at most `c`. -/
theorem invLegendre_add_mul_id_le {ψ : ℝ → ℝ} {c x : ℝ}
    (hψ : ∀ t > 0, 0 ≤ ψ t) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    invLegendre (fun t ↦ t * c + ψ t) x ≤ c + invLegendre ψ x := by
  rw [← sub_le_iff_le_add', invLegendre_apply ψ x]
  refine le_csInf ⟨1⁻¹ * (ψ 1 + x), 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  have ht' : 0 < t := ht
  have hnonneg : ∀ s > 0, 0 ≤ s * c + ψ s :=
    fun s hs ↦ add_nonneg (mul_nonneg hs.le hc) (hψ s hs)
  have hle := invLegendre_le ht' hnonneg hx
  have hrew : t⁻¹ * (t * c + ψ t + x) = c + t⁻¹ * (ψ t + x) := by
    field_simp [ht'.ne']; ring
  linarith

/-- Linear-in-`D` inverse-Legendre quantile bound with linear drift
`c = 1 / (2 * q * L ^ (q - 1))` for `q > 2`, `1 ≤ D`, `0 ≤ σ`, and `u ∈ Set.Ioo 0 1`. -/
theorem quantile_bound_of_cgf_bound_linear {q D σ u : ℝ} (hq : 2 < q) (hD : 1 ≤ D) (hσ : 0 ≤ σ)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    let xhat := Real.log (2 / u)
    let L := (2 / u) ^ (1 / q)
    let c := 1 / (2 * q * L ^ (q - 1))
    1 / (4 * q) * L +
      invLegendre (fun t ↦ t * c + D * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t)) xhat ≤
      Real.sqrt D * σ * Real.sqrt (2 * Real.log (2 / u)) + fnLinConst q D * (2 / u) ^ (1 / q) := by
  intro xhat L c
  have hq0 : 0 < q := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hsD : 1 ≤ Real.sqrt D := Real.one_le_sqrt.mpr hD
  have hsD_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD0
  have h2u_gt_two : 2 < 2 / u := (lt_div_iff₀ hu.1).mpr (by linarith [hu.2])
  have h2u_pos : 0 < 2 / u := by linarith
  have hx_pos : 0 < xhat := Real.log_pos (by linarith)
  have hL_pos : 0 < L := Real.rpow_pos_of_pos h2u_pos _
  have hL_pow : L ^ (q - 1) * L = 2 / u := by
    calc L ^ (q - 1) * L = L ^ (q - 1) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = L ^ (q - 1 + 1) := (Real.rpow_add hL_pos _ _).symm
      _ = ((2 / u) ^ (1 / q)) ^ q := by rw [sub_add_cancel]
      _ = (2 / u) ^ (1 / q * q) := (Real.rpow_mul h2u_pos.le _ _).symm
      _ = 2 / u := by rw [one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hc_eq : c = u / (4 * q) * L := by
    have hLp_pos : 0 < L ^ (q - 1) := Real.rpow_pos_of_pos hL_pos _
    dsimp only [c]
    have h1 : 1 / (2 * q * L ^ (q - 1)) = L / (2 * q * (L ^ (q - 1) * L)) := by
      field_simp [hq0.ne', hLp_pos.ne', hL_pos.ne']
    rw [h1, hL_pow]
    field_simp [hq0.ne', hu.1.ne']; ring
  have hc_le : c ≤ 1 / (4 * q) * L := by
    rw [hc_eq]
    have hdiv : u / (4 * q) ≤ 1 / (4 * q) := div_le_div_of_nonneg_right hu.2.le (by positivity)
    exact mul_le_mul_of_nonneg_right hdiv hL_pos.le
  have hdrift :
      invLegendre (fun t ↦ t * c + D * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t)) xhat ≤
        c + invLegendre (fun t ↦ D * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t)) xhat :=
    invLegendre_add_mul_id_le
      (fun t ht ↦ mul_nonneg hD0 (add_nonneg (add_nonneg (fnEll0_nonneg σ t)
        (fnEll1_nonneg hσ ht.le)) (fnEll2_nonneg hL_pos ht.le)))
      (by dsimp only [c]; positivity) hx_pos.le
  have hbase := quantile_bound_of_cgf_bound hq hsD hσ hu
  dsimp only at hbase
  have hfun : (fun t ↦ Real.sqrt D ^ 2 * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t)) =
      fun t ↦ D * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t) := by
    ext t; rw [hsD_sq]
  have hconst : fnSmoothConst q (Real.sqrt D) = fnLinConst q D := by
    rw [fnSmoothConst_def, fnLinConst_def, hsD_sq]
  rw [hfun, hconst] at hbase
  have hsum_L : 1 / (4 * q) * L + c ≤ 1 / (2 * q) * L := by
    have : 1 / (4 * q) * L + 1 / (4 * q) * L = 1 / (2 * q) * L := by
      field_simp [hq0.ne']; ring
    linarith
  linarith

end Papers.arxiv_2512_10012
