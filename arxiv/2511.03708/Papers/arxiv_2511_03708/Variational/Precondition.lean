module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Jiang, Cong Ma, "The Adaptivity
   Barrier in Batched Nonparametric Bandits: Sharp Characterization of the Price of Unknown
   Margin", arXiv:2511.03708, https://arxiv.org/abs/2511.03708. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03708.Variational.System

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Consecutive Exponent-Grid Precondition for Optimal Batch Allocation

Establishes the quantitative consecutive-coordinate inequality (`lemma_precondition`,
`Lemma 13`, `main.tex:2598–2605` in `arXiv:2511.03708v2`)

`u_{i-1}^\star ≤ u_i^\star * (γ_{i+1} + 1 / 2)` for all `2 ≤ i ≤ M - 1` (`3 ≤ M`),

along with all intermediate variational lower-bound lemmas from Appendix B.2.4:

1. Terminal-rate lower bound on `u_1^\star + φ_M(u_{M-1}^\star)` when `γ_M < c`
   (`lemma_uM_greater_one`), yielding `9 / 20 ≤ γ_M` (`optGammaSeq_last_ge_nine_twentieths`) and
   `1 / 2 ≤ γ_M` (`optGammaSeq_last_ge_half_of_ten_le`) for `M ≥ 10` as well as for
   `d ≥ 2, M ≥ 7`.
2. Penultimate-rate shift lower bound when `γ_{M-1} < 1 / 2` (`lemma_g_shift_bound`), yielding
   `1 / 2 ≤ γ_{M-1}` (`optGammaSeq_penult_ge_half`) for all `3 ≤ M`.
3. Direct gap-ratio terminal inequality (`lemma_direct_last_ineq`) closing the remaining low-`M`
   and `d = 1, M ∈ {7, 8, 9}` regimes in `lemma_precondition`.

Provides quantitative prerequisites under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2511_03708.lemma_uM_greater_one`
- `Papers.arxiv_2511_03708.optGammaSeq_last_ge_half_of_ten_le`
- `Papers.arxiv_2511_03708.optGammaSeq_last_ge_nine_twentieths`
- `Papers.arxiv_2511_03708.lemma_g_shift_bound`
- `Papers.arxiv_2511_03708.optGammaSeq_penult_ge_half`
- `Papers.arxiv_2511_03708.lemma_direct_last_ineq`
- `Papers.arxiv_2511_03708.lemma_precondition`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):

- Appendix B.2.2 (`Lemma 13`, lines 2598–2605): consecutive grid-ratio
  precondition `u_{i-1} ≤ u_i (γ_{i+1} + 1 / 2)`.
- Appendix B.2.4 (lines 2790–3041): proofs of
  the auxiliary lower bounds on `γ_M`, `γ_{M-1}`, and the terminal inequality.

## Formalization Notes

None.
-/

public section

open Real Set
open scoped BigOperators

namespace Papers.arxiv_2511_03708

/-! ### Endpoint identities, tangent lower bound, and `lemma_uM_greater_one` -/

section TerminalLowerBound

private lemma gMin_eq_one_sub_gMax {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β) :
    gMin d β = 1 - gMax d β := by
  rw [gMin_def, gMax_def]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hden : 2 * β + (d : ℝ) ≠ 0 := by positivity
  field_simp [hden]
  ring

private lemma three_quarters_le_gMax {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    3 / 4 ≤ gMax d β := by
  rw [gMax_def, div_le_div_iff₀ (by norm_num)
    (by have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); positivity)]
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

private lemma half_mem_gammaInterval {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (1 / 2 : ℝ) ∈ gammaInterval d β := by
  rw [gammaInterval_def]
  exact ⟨(gMin_lt_half hd hβ0).le,
    le_trans (by norm_num : (1 / 2 : ℝ) ≤ 2 / 3) (two_thirds_le_gMax hd hβ0 hβ1)⟩

private lemma hFun_tangent_le {M : ℕ} (hM : 2 ≤ M) {c γ : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    hFun M c + hFunDeriv M c * (γ - c) ≤ hFun M γ := by
  have hM1 : 1 ≤ M := by omega
  let f : ℝ → ℝ := fun t ↦ hFun M t - hFunDeriv M c * t
  have hderiv : ∀ t, 0 ≤ t → t < 1 → HasDerivAt f (hFunDeriv M t - hFunDeriv M c) t :=
    fun t ht0 ht1 ↦ (hasDerivAt_hFun hM1 ht0 ht1).sub
      (by simpa using (hasDerivAt_id t).const_mul (hFunDeriv M c))
  rcases le_total c γ with hle | hle
  · have hmono : MonotoneOn f (Set.Icc c γ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc c γ) ?_ ?_ ?_
      · intro t ht
        exact (hderiv t (hc0.le.trans ht.1) (lt_of_le_of_lt ht.2 hγ1)).continuousAt
          |>.continuousWithinAt
      · rw [interior_Icc]
        intro t ht
        exact (hderiv t (hc0.trans ht.1).le (ht.2.trans hγ1)).differentiableAt
          |>.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(hderiv t (hc0.trans ht.1).le (ht.2.trans hγ1)).deriv]
        have hm := strictMono_hFunDeriv hM ⟨hc0, hc1⟩ ⟨hc0.trans ht.1, ht.2.trans hγ1⟩ ht.1
        linarith
    have h := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    dsimp [f] at h
    linarith [show hFunDeriv M c * (γ - c) = hFunDeriv M c * γ - hFunDeriv M c * c by ring]
  · have hanti : AntitoneOn f (Set.Icc γ c) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc γ c) ?_ ?_ ?_
      · intro t ht
        exact (hderiv t (hγ0.trans ht.1) (lt_of_le_of_lt ht.2 hc1)).continuousAt
          |>.continuousWithinAt
      · rw [interior_Icc]
        intro t ht
        exact (hderiv t (lt_of_le_of_lt hγ0 ht.1).le (ht.2.trans hc1)).differentiableAt
          |>.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(hderiv t (lt_of_le_of_lt hγ0 ht.1).le (ht.2.trans hc1)).deriv]
        have hm := strictMono_hFunDeriv hM ⟨lt_of_le_of_lt hγ0 ht.1, ht.2.trans hc1⟩ ⟨hc0, hc1⟩
          ht.2
        linarith
    have h := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    dsimp [f] at h
    linarith [show hFunDeriv M c * (γ - c) = hFunDeriv M c * γ - hFunDeriv M c * c by ring]

private lemma phiM_neg_hFunDeriv_eq {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β c : ℝ}
    (hβ0 : 0 < β) (hc : c ∈ gammaInterval d β) :
    phiM d M β (-hFunDeriv M c) = -c * hFunDeriv M c + hFun M c := by
  have hc_Ioo := gammaInterval_subset_Ioo hd hβ0 hc
  have hmin : IsMinOn (fun γ ↦ γ * (-hFunDeriv M c) + hFun M γ) (gammaInterval d β) c := by
    intro γ hγ
    change c * (-hFunDeriv M c) + hFun M c ≤ γ * (-hFunDeriv M c) + hFun M γ
    have hγ_Ioo := gammaInterval_subset_Ioo hd hβ0 hγ
    have ht := hFun_tangent_le hM hc_Ioo.1 hc_Ioo.2 hγ_Ioo.1.le hγ_Ioo.2
    linarith [show hFunDeriv M c * (γ - c) = c * (-hFunDeriv M c) - γ * (-hFunDeriv M c) by ring]
  have hgs : gammaStar d M β (-hFunDeriv M c) = c :=
    (eq_gammaStar_of_isMinOn hd hM hβ0 hc hmin).symm
  rw [phiM_eq_eval_gammaStar hd (by omega : 1 ≤ M) hβ0, hgs]
  ring

/-- Lower bound on `optExpStd d M β + phiM d M β u_{M-1}^\star` whenever `γ_M < c ≤ 1 / 2`. -/
theorem lemma_uM_greater_one {d M : ℕ} (hd : 1 ≤ d) (hM : 3 ≤ M) {β c : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc_gt : gMin d β < c) (hc_half : c ≤ 1 / 2)
    (hγM : optGammaSeq d M β ⟨M - 1, by omega⟩ < c) :
    (c⁻¹ * (gMax d β) ^ (-((M : ℤ) - 3)) * (1 - hFun M c) -
        hFun M (gMax d β) * invGeomSum (M - 2) (gMax d β)) /
      (invGeomSum (M - 2) (gMax d β) + gMax d β + c⁻¹ * (gMax d β) ^ (-((M : ℤ) - 3))) -
      c * hFunDeriv M c + hFun M c <
      optExpStd d M β + phiM d M β (uExt M (optGridStd d M β) (M - 1)) := by
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hc_lt_gMax : c < gMax d β :=
    lt_of_le_of_lt hc_half (lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 2 / 3)
      (two_thirds_le_gMax hd hβ0 hβ1))
  have hc_mem : c ∈ gammaInterval d β := by
    rw [gammaInterval_def]; exact ⟨hc_gt.le, hc_lt_gMax.le⟩
  have hc_Ioo := gammaInterval_subset_Ioo hd hβ0 hc_mem
  let iM : Fin M := ⟨M - 1, by omega⟩
  have hγM_mem : optGammaSeq d M β iM ∈ gammaInterval d β :=
    optGammaSeq_mem_gammaInterval hd hM1 hβ0 iM
  have hγM_Ioo := gammaInterval_subset_Ioo hd hβ0 hγM_mem
  have hγM_lt_gMax : gammaStar d M β (uExt M (optGridStd d M β) (M - 1)) < gMax d β := by
    rw [← optGammaSeq_def d M β iM]
    exact hγM.trans hc_lt_gMax
  have hu_ge : -hFunDeriv M (optGammaSeq d M β iM) ≤ uExt M (optGridStd d M β) (M - 1) := by
    rw [optGammaSeq_def]
    exact neg_hFunDeriv_le_of_gammaStar_lt_gMax hd hM1 hβ0 hγM_lt_gMax
  have hderiv_lt : hFunDeriv M (optGammaSeq d M β iM) < hFunDeriv M c :=
    strictMono_hFunDeriv hM2 hγM_Ioo hc_Ioo hγM
  have hu_gt : -hFunDeriv M c < uExt M (optGridStd d M β) (M - 1) := by linarith
  have hphi_lt : -c * hFunDeriv M c + hFun M c <
      phiM d M β (uExt M (optGridStd d M β) (M - 1)) := by
    rw [← phiM_neg_hFunDeriv_eq hd hM2 hβ0 hc_mem]
    exact strictMono_phiM hd hM1 hβ0 hu_gt
  have hu1_lb := lemma_u1_lb_strengthen hd hM2 hβ0 hc_mem
  linarith

end TerminalLowerBound

/-! ### Algebraic reduction of `u_1` lower bounds and rational interval certificates -/

section AlgebraicCertificates

private noncomputable def u1LbRaw (M : ℕ) (g c : ℝ) : ℝ :=
  (c⁻¹ * g ^ (-((M : ℤ) - 3)) * (1 - hFun M c) - hFun M g * invGeomSum (M - 2) g) /
    (invGeomSum (M - 2) g + g + c⁻¹ * g ^ (-((M : ℤ) - 3)))

private lemma geomPoly_succ (n : ℕ) (x : ℝ) :
    geomPoly (n + 1) x = geomPoly n x + x ^ n := by
  rw [geomPoly_def (n + 1), Finset.sum_range_succ, ← geomPoly_def n]

private lemma monotoneOn_geomPoly (n : ℕ) : MonotoneOn (geomPoly n) (Set.Ici 0) := by
  intro a ha b _ hab
  rw [geomPoly_def, geomPoly_def]
  exact Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ ha hab k

private lemma antitoneOn_geomPoly_sub_two_div {M : ℕ} (hM : 2 ≤ M) :
    AntitoneOn (fun g ↦ geomPoly (M - 2) g / geomPoly M g) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := le_of_lt ha
  have hb0 : 0 ≤ b := le_of_lt hb
  have hpa : 0 < geomPoly M a := by linarith [geomPoly_pos (by omega : 1 ≤ M) ha0]
  have hpb : 0 < geomPoly M b := by linarith [geomPoly_pos (by omega : 1 ≤ M) hb0]
  rw [div_le_div_iff₀ hpb hpa]
  have hsplit (x : ℝ) : geomPoly M x = geomPoly (M - 2) x + x ^ (M - 2) * (1 + x) := by
    conv_lhs => rw [show M = (M - 2) + 1 + 1 by omega]
    rw [geomPoly_succ, geomPoly_succ, pow_succ]
    ring
  rw [hsplit a, hsplit b]
  suffices geomPoly (M - 2) b * (a ^ (M - 2) * (1 + a)) ≤
      geomPoly (M - 2) a * (b ^ (M - 2) * (1 + b)) by linarith
  rw [geomPoly_def, geomPoly_def, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkM : k ≤ M - 2 := Nat.le_of_lt (Finset.mem_range.mp hk)
  have hpow_a : b ^ k * (a ^ (M - 2) * (1 + a)) =
      (a * b) ^ k * (a ^ (M - 2 - k) * (1 + a)) := by
    calc b ^ k * (a ^ (M - 2) * (1 + a))
        = b ^ k * ((a ^ k * a ^ (M - 2 - k)) * (1 + a)) := by
            rw [← pow_add, Nat.add_sub_of_le hkM]
      _ = (a ^ k * b ^ k) * (a ^ (M - 2 - k) * (1 + a)) := by ring
      _ = (a * b) ^ k * (a ^ (M - 2 - k) * (1 + a)) := by rw [← mul_pow]
  have hpow_b : a ^ k * (b ^ (M - 2) * (1 + b)) =
      (a * b) ^ k * (b ^ (M - 2 - k) * (1 + b)) := by
    calc a ^ k * (b ^ (M - 2) * (1 + b))
        = a ^ k * ((b ^ k * b ^ (M - 2 - k)) * (1 + b)) := by
            rw [← pow_add, Nat.add_sub_of_le hkM]
      _ = (a ^ k * b ^ k) * (b ^ (M - 2 - k) * (1 + b)) := by ring
      _ = (a * b) ^ k * (b ^ (M - 2 - k) * (1 + b)) := by rw [← mul_pow]
  rw [hpow_a, hpow_b]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (mul_nonneg ha0 hb0) k)
  exact mul_le_mul (pow_le_pow_left₀ ha0 hab _) (by linarith) (by positivity) (by positivity)

private lemma u1LbRaw_eq_clean {M : ℕ} (hM : 2 ≤ M) {g c : ℝ}
    (hg0 : 0 < g) (hg1 : g < 1) (hc0 : 0 < c) :
    u1LbRaw M g c =
      (c⁻¹ * (1 - hFun M c) - geomPoly (M - 2) g / geomPoly M g) /
        (geomPoly (M - 1) g + c⁻¹) := by
  rw [u1LbRaw]
  have hz_term : g ^ (M - 2) * (c⁻¹ * g ^ (-((M : ℤ) - 3))) = g * c⁻¹ := by
    calc g ^ (M - 2) * (c⁻¹ * g ^ (-((M : ℤ) - 3)))
        = c⁻¹ * (g ^ ((M - 2 : ℕ) : ℤ) * g ^ (-((M : ℤ) - 3))) := by
            rw [zpow_natCast]; ring
      _ = c⁻¹ * g ^ ((1 : ℤ)) := by
            rw [← zpow_add₀ hg0.ne']
            congr 2; omega
      _ = g * c⁻¹ := by rw [zpow_one, mul_comm]
  have hz_sum : g ^ (M - 2) * invGeomSum (M - 2) g = g * geomPoly (M - 2) g := by
    rw [← zpow_natCast g (M - 2)]
    exact zpow_mul_invGeomSum_eq_mul_geomPoly (M - 2) hg0.ne'
  have hpm1 : geomPoly (M - 1) g = geomPoly (M - 2) g + g ^ (M - 2) := by
    conv_lhs => rw [show M - 1 = (M - 2) + 1 by omega]
    exact geomPoly_succ (M - 2) g
  have hden_pos : 0 < geomPoly (M - 1) g + c⁻¹ :=
    add_pos (by linarith [geomPoly_pos (by omega : 1 ≤ M - 1) hg0.le]) (inv_pos.mpr hc0)
  have hden_mul : g ^ (M - 2) * (invGeomSum (M - 2) g + g + c⁻¹ * g ^ (-((M : ℤ) - 3))) =
      g * (geomPoly (M - 1) g + c⁻¹) := by
    calc g ^ (M - 2) * (invGeomSum (M - 2) g + g + c⁻¹ * g ^ (-((M : ℤ) - 3)))
        = g ^ (M - 2) * invGeomSum (M - 2) g + g * g ^ (M - 2) +
            g ^ (M - 2) * (c⁻¹ * g ^ (-((M : ℤ) - 3))) := by ring
      _ = g * geomPoly (M - 2) g + g * g ^ (M - 2) + g * c⁻¹ := by rw [hz_sum, hz_term]
      _ = g * (geomPoly (M - 1) g + c⁻¹) := by rw [hpm1]; ring
  have hnum_mul : g ^ (M - 2) *
        (c⁻¹ * g ^ (-((M : ℤ) - 3)) * (1 - hFun M c) - hFun M g * invGeomSum (M - 2) g) =
      g * (c⁻¹ * (1 - hFun M c) - geomPoly (M - 2) g / geomPoly M g) := by
    rw [hFun_eq_inv_geomPoly hg1.ne]
    calc g ^ (M - 2) *
            (c⁻¹ * g ^ (-((M : ℤ) - 3)) * (1 - hFun M c) -
              (geomPoly M g)⁻¹ * invGeomSum (M - 2) g)
        = (g ^ (M - 2) * (c⁻¹ * g ^ (-((M : ℤ) - 3)))) * (1 - hFun M c) -
            (geomPoly M g)⁻¹ * (g ^ (M - 2) * invGeomSum (M - 2) g) := by ring
      _ = (g * c⁻¹) * (1 - hFun M c) - (geomPoly M g)⁻¹ * (g * geomPoly (M - 2) g) := by
            rw [hz_term, hz_sum]
      _ = g * (c⁻¹ * (1 - hFun M c) - geomPoly (M - 2) g / geomPoly M g) := by
            rw [div_eq_mul_inv]; ring
  have hpow_ne : g ^ (M - 2) ≠ 0 := pow_ne_zero _ hg0.ne'
  have horig_den_ne : invGeomSum (M - 2) g + g + c⁻¹ * g ^ (-((M : ℤ) - 3)) ≠ 0 :=
    fun h0 ↦ (mul_pos hg0 hden_pos).ne' (by rw [← hden_mul, h0, mul_zero])
  rw [div_eq_iff horig_den_ne]
  apply mul_left_cancel₀ hpow_ne
  calc g ^ (M - 2) *
          (c⁻¹ * g ^ (-((M : ℤ) - 3)) * (1 - hFun M c) - hFun M g * invGeomSum (M - 2) g)
      = g * (c⁻¹ * (1 - hFun M c) - geomPoly (M - 2) g / geomPoly M g) := hnum_mul
    _ = (c⁻¹ * (1 - hFun M c) - geomPoly (M - 2) g / geomPoly M g) /
          (geomPoly (M - 1) g + c⁻¹) * (g * (geomPoly (M - 1) g + c⁻¹)) := by
          symm
          calc (c⁻¹ * (1 - hFun M c) - geomPoly (M - 2) g / geomPoly M g) /
                (geomPoly (M - 1) g + c⁻¹) * (g * (geomPoly (M - 1) g + c⁻¹))
              = g * ((c⁻¹ * (1 - hFun M c) - geomPoly (M - 2) g / geomPoly M g) /
                  (geomPoly (M - 1) g + c⁻¹) * (geomPoly (M - 1) g + c⁻¹)) := by ring
            _ = g * (c⁻¹ * (1 - hFun M c) - geomPoly (M - 2) g / geomPoly M g) := by
                rw [div_mul_cancel₀ _ hden_pos.ne']
    _ = (c⁻¹ * (1 - hFun M c) - geomPoly (M - 2) g / geomPoly M g) /
          (geomPoly (M - 1) g + c⁻¹) *
          (g ^ (M - 2) * (invGeomSum (M - 2) g + g + c⁻¹ * g ^ (-((M : ℤ) - 3)))) := by
          rw [← hden_mul]
    _ = g ^ (M - 2) *
          ((c⁻¹ * (1 - hFun M c) - geomPoly (M - 2) g / geomPoly M g) /
            (geomPoly (M - 1) g + c⁻¹) *
            (invGeomSum (M - 2) g + g + c⁻¹ * g ^ (-((M : ℤ) - 3)))) := by ring

private lemma one_le_uM_rhs_of_clean {M : ℕ} (hM : 2 ≤ M) {g c : ℝ}
    (hg0 : 0 < g) (hg1 : g < 1) (hc0 : 0 < c)
    (hle : geomPoly (M - 2) g / geomPoly M g +
      (1 - hFun M c + c * hFunDeriv M c) * geomPoly (M - 1) g ≤ -hFunDeriv M c) :
    1 ≤ u1LbRaw M g c - c * hFunDeriv M c + hFun M c := by
  rw [u1LbRaw_eq_clean hM hg0 hg1 hc0]
  have hden_pos : 0 < geomPoly (M - 1) g + c⁻¹ :=
    add_pos (by linarith [geomPoly_pos (by omega : 1 ≤ M - 1) hg0.le]) (inv_pos.mpr hc0)
  suffices 1 - hFun M c + c * hFunDeriv M c ≤
      (c⁻¹ * (1 - hFun M c) - geomPoly (M - 2) g / geomPoly M g) /
        (geomPoly (M - 1) g + c⁻¹) by linarith
  rw [le_div_iff₀ hden_pos]
  have hmul : (1 - hFun M c + c * hFunDeriv M c) * (geomPoly (M - 1) g + c⁻¹) =
      (1 - hFun M c + c * hFunDeriv M c) * geomPoly (M - 1) g +
        c⁻¹ * (1 - hFun M c) + hFunDeriv M c := by
    have hc_inv : c * c⁻¹ = 1 := mul_inv_cancel₀ hc0.ne'
    calc (1 - hFun M c + c * hFunDeriv M c) * (geomPoly (M - 1) g + c⁻¹)
        = (1 - hFun M c + c * hFunDeriv M c) * geomPoly (M - 1) g +
            c⁻¹ * (1 - hFun M c) + (c * c⁻¹) * hFunDeriv M c := by ring
      _ = (1 - hFun M c + c * hFunDeriv M c) * geomPoly (M - 1) g +
            c⁻¹ * (1 - hFun M c) + hFunDeriv M c := by rw [hc_inv, one_mul]
  linarith

private def AllIntervals (f : ℝ → ℝ → Prop) : List ℝ → Prop
  | [] => True
  | [_] => True
  | lo :: hi :: rest => lo ≤ hi ∧ f lo hi ∧ AllIntervals f (hi :: rest)

private def listLast (a : ℝ) : List ℝ → ℝ
  | [] => a
  | x :: xs => listLast x xs

private lemma le_listLast_of_allIntervals {f : ℝ → ℝ → Prop} :
    ∀ (a : ℝ) (rest : List ℝ), AllIntervals f (a :: rest) → a ≤ listLast a rest
  | _, [], _ => le_rfl
  | _, b :: xs, ⟨hab, _, htail⟩ => hab.trans (le_listLast_of_allIntervals b xs htail)

private lemma exists_interval_of_allIntervals {f : ℝ → ℝ → Prop} :
    ∀ (a : ℝ) (rest : List ℝ), rest ≠ [] → AllIntervals f (a :: rest) →
      ∀ g, a ≤ g → g ≤ listLast a rest →
        ∃ lo hi, a ≤ lo ∧ hi ≤ listLast a rest ∧ lo ≤ g ∧ g ≤ hi ∧ f lo hi
  | _, [], hne, _ => (hne rfl).elim
  | a, [b], _, ⟨_, hfab, _⟩ => fun g hga hgb ↦ ⟨a, b, le_rfl, le_rfl, hga, hgb, hfab⟩
  | a, b :: d :: xs, _, ⟨hab, hfab, htail⟩ => fun g hga hglast ↦ by
      have hb_le_last : b ≤ listLast b (d :: xs) :=
        le_listLast_of_allIntervals b (d :: xs) htail
      rcases le_total g b with hgb | hbg
      · exact ⟨a, b, le_rfl, hb_le_last, hga, hgb, hfab⟩
      · obtain ⟨lo, hi, h1, h2, h3, h4, hf⟩ :=
          exists_interval_of_allIntervals b (d :: xs) (List.cons_ne_nil d xs) htail g hbg hglast
        exact ⟨lo, hi, hab.trans h1, h2, h3, h4, hf⟩

private def uMCert (M : ℕ) (c lo hi : ℝ) : Prop :=
  geomPoly (M - 2) lo / geomPoly M lo +
    (1 - (geomPoly M c)⁻¹ - c * geomPolyDeriv M c / (geomPoly M c) ^ 2) * geomPoly (M - 1) hi ≤
    geomPolyDeriv M c / (geomPoly M c) ^ 2

private lemma optGammaSeq_last_ge_of_knots {d M : ℕ} (hd : 1 ≤ d) (hM : 3 ≤ M) {β c g₀ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hg₀_pos : 0 < g₀) (hg₀_le : g₀ ≤ gMax d β)
    (hc_gt : 1 - g₀ < c) (hc_half : c ≤ 1 / 2)
    (rest : List ℝ) (hrest : rest ≠ []) (hlast : listLast g₀ rest = 1)
    (hcert : AllIntervals (uMCert M c) (g₀ :: rest)) :
    c ≤ optGammaSeq d M β ⟨M - 1, by omega⟩ := by
  by_contra hlt
  push Not at hlt
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hc_pos : 0 < c := by linarith [gMax_lt_one hd hβ0]
  have hc_lt1 : c < 1 := by linarith
  have hc_gt_gMin : gMin d β < c := by
    rw [gMin_eq_one_sub_gMax hd hβ0]; linarith
  have hstrict := lemma_uM_greater_one hd hM hβ0 hβ1 hc_gt_gMin hc_half hlt
  have huM_eq : optExpStd d M β + phiM d M β (uExt M (optGridStd d M β) (M - 1)) = 1 := by
    rw [← uExt_optGridStd_eq_add_phiM hd hM2 hβ0 hM2 le_rfl, uExt_M hM1]
  set g := gMax d β
  have hg_lt1 : g < 1 := gMax_lt_one hd hβ0
  have hg_pos : 0 < g := lt_of_lt_of_le hg₀_pos hg₀_le
  obtain ⟨lo, hi, hg₀_lo, _, hlo_g, hg_hi, hstep⟩ :=
    exists_interval_of_allIntervals g₀ rest hrest hcert g hg₀_le (hlast.symm ▸ hg_lt1.le)
  have hlo_pos : 0 < lo := lt_of_lt_of_le hg₀_pos hg₀_lo
  have hanti := antitoneOn_geomPoly_sub_two_div hM2 hlo_pos hg_pos hlo_g
  have hmono := monotoneOn_geomPoly (M - 1) hg_pos.le (hg_pos.le.trans hg_hi) hg_hi
  have hA_eq : 1 - hFun M c + c * hFunDeriv M c =
      1 - (geomPoly M c)⁻¹ - c * geomPolyDeriv M c / (geomPoly M c) ^ 2 := by
    rw [hFun_eq_inv_geomPoly hc_lt1.ne, hFunDeriv_def]; ring
  have hA_nn : 0 ≤ 1 - hFun M c + c * hFunDeriv M c := by
    have heq := one_add_mul_hFunDeriv_sub_hFun_eq hM1 hc_pos.le hc_lt1
    have hprod : (1 - c) * geomPoly M c = 1 - c ^ M := by
      rw [geomPoly_def]; simpa [mul_comm] using geom_sum_mul_neg c M
    have hp_le_M : geomPoly M c ≤ M := by
      rw [geomPoly_def]
      calc ∑ k ∈ Finset.range M, c ^ k ≤ ∑ _k ∈ Finset.range M, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ pow_le_one₀ hc_pos.le hc_lt1.le
        _ = M := by simp
    have hnum_nn : 0 ≤ (M : ℝ) * (1 - c) - 1 + c ^ M := by
      have hm := mul_le_mul_of_nonneg_left hp_le_M (sub_nonneg.mpr hc_lt1.le)
      linarith [hprod]
    have hval_nn : 0 ≤ 1 + c * hFunDeriv M c - hFun M c := by
      rw [heq]
      exact div_nonneg (mul_nonneg (pow_nonneg hc_pos.le _) hnum_nn) (sq_nonneg _)
    linarith
  have hneg_hd : -hFunDeriv M c = geomPolyDeriv M c / (geomPoly M c) ^ 2 := by
    rw [hFunDeriv_def]; ring
  rw [uMCert, ← hA_eq, ← hneg_hd] at hstep
  have hclean : geomPoly (M - 2) g / geomPoly M g +
      (1 - hFun M c + c * hFunDeriv M c) * geomPoly (M - 1) g ≤ -hFunDeriv M c := by
    nlinarith [mul_le_mul_of_nonneg_left hmono hA_nn]
  have hge1 := one_le_uM_rhs_of_clean hM2 hg_pos hg_lt1 hc_pos hclean
  rw [u1LbRaw] at hge1
  linarith

private lemma am_half_le {M : ℕ} (hM : 3 ≤ M) :
    1 - hFun M (1 / 2) + 1 / 2 * hFunDeriv M (1 / 2) ≤ (M : ℝ) * (1 / 2 : ℝ) ^ (M + 1) := by
  have hM1 : 1 ≤ M := by omega
  have heq := one_add_mul_hFunDeriv_sub_hFun_eq hM1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hlhs : 1 - hFun M (1 / 2) + 1 / 2 * hFunDeriv M (1 / 2) =
      1 + 1 / 2 * hFunDeriv M (1 / 2) - hFun M (1 / 2) := by ring
  rw [hlhs, heq]
  have hm_pow_le1 : ((M : ℝ) + 1) * (1 / 2 : ℝ) ^ M ≤ 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
    clear hM hM1 heq hlhs
    induction k with
    | zero => norm_num
    | succ k ih =>
      calc (((k + 1 + 3 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (k + 1 + 3)
          = (((k + 3 : ℕ) : ℝ) + 2) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 3)) := by
              rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ']; push_cast; ring
        _ ≤ (2 * (((k + 3 : ℕ) : ℝ) + 1)) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 3)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
              push_cast; linarith
        _ = (((k + 3 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (k + 3) := by ring
        _ ≤ 1 := ih
  have hpos_den : 0 < 1 - (1 / 2 : ℝ) ^ M := by
    have : (1 / 2 : ℝ) ^ M < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  rw [div_le_iff₀ (sq_pos_of_pos hpos_den)]
  have hpow_succ : (M : ℝ) * (1 / 2 : ℝ) ^ (M + 1) = (1 / 2 : ℝ) ^ M * ((M : ℝ) / 2) := by
    rw [pow_succ]; ring
  rw [hpow_succ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) M)
  have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hsq_nn : 0 ≤ (M : ℝ) / 2 * ((1 / 2 : ℝ) ^ M) ^ 2 := by positivity
  nlinarith

private lemma uMCert_half_ge_eighteen {M : ℕ} (hM : 18 ≤ M) :
    uMCert M (1 / 2) (2 / 3) 1 := by
  rw [uMCert]
  have hM1 : 1 ≤ M := by omega
  have hM3 : 3 ≤ M := by omega
  have hp_twothirds_lt : geomPoly M (2 / 3) < 3 := by
    have hprod : (1 - 2 / 3 : ℝ) * geomPoly M (2 / 3) = 1 - (2 / 3 : ℝ) ^ M := by
      rw [geomPoly_def]; simpa [mul_comm] using geom_sum_mul_neg (2 / 3 : ℝ) M
    have hpow_pos : 0 < (2 / 3 : ℝ) ^ M := by positivity
    linarith
  have hp_twothirds_pos : 0 < geomPoly M (2 / 3) := by
    linarith [geomPoly_pos hM1 (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  have hgap :
      5 / 9 * (2 / 3 : ℝ) ^ (M - 2) ≤ 1 - geomPoly (M - 2) (2 / 3) / geomPoly M (2 / 3) := by
    have hsplit : geomPoly M (2 / 3) =
        geomPoly (M - 2) (2 / 3) + (2 / 3 : ℝ) ^ (M - 2) * (5 / 3) := by
      conv_lhs => rw [show M = (M - 2) + 1 + 1 by omega]
      rw [geomPoly_succ, geomPoly_succ, pow_succ]; ring
    have heq : 1 - geomPoly (M - 2) (2 / 3) / geomPoly M (2 / 3) =
        ((2 / 3 : ℝ) ^ (M - 2) * (5 / 3)) / geomPoly M (2 / 3) := by
      rw [one_sub_div hp_twothirds_pos.ne', hsplit]; ring
    rw [heq, le_div_iff₀ hp_twothirds_pos]
    have hnn : 0 ≤ (2 / 3 : ℝ) ^ (M - 2) := by positivity
    nlinarith
  have hp_half : geomPoly M (1 / 2) = 2 * (1 - (1 / 2 : ℝ) ^ M) := by
    have hprod : (1 - 1 / 2 : ℝ) * geomPoly M (1 / 2) = 1 - (1 / 2 : ℝ) ^ M := by
      rw [geomPoly_def]; simpa [mul_comm] using geom_sum_mul_neg (1 / 2 : ℝ) M
    linarith
  have hpowM : (1 / 2 : ℝ) ^ M = (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (M - 2) := by
    conv_lhs => rw [show M = 2 + (M - 2) by omega, pow_add]
  have hpd_half : geomPolyDeriv M (1 / 2) = 4 - ((M : ℝ) + 1) * (1 / 2 : ℝ) ^ (M - 2) := by
    have hid := one_sub_mul_geomPolyDeriv hM1 (1 / 2 : ℝ)
    rw [hp_half] at hid
    have hpow2 : (1 / 2 : ℝ) ^ (M - 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (M - 2) := by
      conv_lhs => rw [show M - 1 = (M - 2) + 1 by omega, pow_succ']
    rw [hpowM, hpow2] at hid
    linarith
  have hp_half_pos : 0 < geomPoly M (1 / 2) := by
    linarith [geomPoly_pos hM1 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hp_half_sq_le : (geomPoly M (1 / 2)) ^ 2 ≤ 4 := by
    have hpow_pos : 0 < (1 / 2 : ℝ) ^ M := by positivity
    have hlt2 : geomPoly M (1 / 2) ≤ 2 := by linarith [hp_half]
    nlinarith
  have hpd_half_nn : 0 ≤ geomPolyDeriv M (1 / 2) := by
    rw [geomPolyDeriv_def]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg k) (by positivity)
  have hrhs_ge : 1 - ((M : ℝ) + 1) * (1 / 2 : ℝ) ^ M ≤
      geomPolyDeriv M (1 / 2) / (geomPoly M (1 / 2)) ^ 2 := by
    have h1 : 1 - ((M : ℝ) + 1) * (1 / 2 : ℝ) ^ M = geomPolyDeriv M (1 / 2) / 4 := by
      rw [hpd_half, hpowM]; ring
    rw [h1]
    exact div_le_div_of_nonneg_left hpd_half_nn (sq_pos_of_pos hp_half_pos) hp_half_sq_le
  have ham_eq : 1 - (geomPoly M (1 / 2))⁻¹ -
      (1 / 2 : ℝ) * geomPolyDeriv M (1 / 2) / (geomPoly M (1 / 2)) ^ 2 =
      1 - hFun M (1 / 2) + 1 / 2 * hFunDeriv M (1 / 2) := by
    rw [hFun_eq_inv_geomPoly (by norm_num : (1 / 2 : ℝ) ≠ 1), hFunDeriv_def]; ring
  have hgp1 : geomPoly (M - 1) 1 ≤ (M : ℝ) := by
    rw [geomPoly_def]
    calc ∑ k ∈ Finset.range (M - 1), (1 : ℝ) ^ k
        = ((M - 1 : ℕ) : ℝ) := by simp
      _ ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
  have hgp1_nn : 0 ≤ geomPoly (M - 1) 1 := by
    linarith [geomPoly_pos (by omega : 1 ≤ M - 1) (by norm_num : (0 : ℝ) ≤ 1)]
  have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have ham_prod : (1 - (geomPoly M (1 / 2))⁻¹ -
        (1 / 2 : ℝ) * geomPolyDeriv M (1 / 2) / (geomPoly M (1 / 2)) ^ 2) *
        geomPoly (M - 1) 1 ≤ ((M : ℝ) ^ 2 / 2) * (1 / 2 : ℝ) ^ M := by
    rw [ham_eq]
    calc (1 - hFun M (1 / 2) + 1 / 2 * hFunDeriv M (1 / 2)) * geomPoly (M - 1) 1
        ≤ ((M : ℝ) * (1 / 2 : ℝ) ^ (M + 1)) * (M : ℝ) :=
          mul_le_mul (am_half_le hM3) hgp1 hgp1_nn (by positivity)
      _ = ((M : ℝ) ^ 2 / 2) * (1 / 2 : ℝ) ^ M := by rw [pow_succ]; ring
  have hexp_bound : (((M : ℝ) ^ 2 / 2) + (M : ℝ) + 1) * (1 / 2 : ℝ) ^ M ≤
      5 / 9 * (2 / 3 : ℝ) ^ (M - 2) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
    clear hM hM1 hM3 hp_twothirds_lt hp_twothirds_pos hgap hp_half hpowM hpd_half hp_half_pos
      hp_half_sq_le hpd_half_nn hrhs_ge ham_eq hgp1 hgp1_nn hM_nn ham_prod
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hstep_poly : ((((k + 1 + 18 : ℕ) : ℝ) ^ 2 / 2) + ((k + 1 + 18 : ℕ) : ℝ) + 1) *
            (1 / 2 : ℝ) ≤
          ((((k + 18 : ℕ) : ℝ) ^ 2 / 2) + ((k + 18 : ℕ) : ℝ) + 1) * (2 / 3 : ℝ) := by
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        push_cast
        nlinarith
      have hpow_l : (1 / 2 : ℝ) ^ (k + 1 + 18) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 18) := by
        rw [show k + 1 + 18 = (k + 18) + 1 by omega, pow_succ']
      have hpow_r : (2 / 3 : ℝ) ^ (k + 1 + 18 - 2) =
          (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ (k + 18 - 2) := by
        rw [show k + 1 + 18 - 2 = (k + 18 - 2) + 1 by omega, pow_succ']
      rw [hpow_l, hpow_r]
      calc ((((k + 1 + 18 : ℕ) : ℝ) ^ 2 / 2) + ((k + 1 + 18 : ℕ) : ℝ) + 1) *
              ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 18))
          = (((((k + 1 + 18 : ℕ) : ℝ) ^ 2 / 2) + ((k + 1 + 18 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ)) *
              (1 / 2 : ℝ) ^ (k + 18) := by ring
        _ ≤ (((((k + 18 : ℕ) : ℝ) ^ 2 / 2) + ((k + 18 : ℕ) : ℝ) + 1) * (2 / 3 : ℝ)) *
              (1 / 2 : ℝ) ^ (k + 18) :=
              mul_le_mul_of_nonneg_right hstep_poly (by positivity)
        _ = (2 / 3 : ℝ) *
              (((((k + 18 : ℕ) : ℝ) ^ 2 / 2) + ((k + 18 : ℕ) : ℝ) + 1) *
                (1 / 2 : ℝ) ^ (k + 18)) := by ring
        _ ≤ (2 / 3 : ℝ) * (5 / 9 * (2 / 3 : ℝ) ^ (k + 18 - 2)) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 5 / 9 * ((2 / 3 : ℝ) * (2 / 3 : ℝ) ^ (k + 18 - 2)) := by ring
  have hsplit_exp : (((M : ℝ) ^ 2 / 2) + (M : ℝ) + 1) * (1 / 2 : ℝ) ^ M =
      ((M : ℝ) ^ 2 / 2) * (1 / 2 : ℝ) ^ M + ((M : ℝ) + 1) * (1 / 2 : ℝ) ^ M := by ring
  linarith

/-- For `10 ≤ M`, the terminal batch-rate exponent satisfies `1 / 2 ≤ γ_M`. -/
theorem optGammaSeq_last_ge_half_of_ten_le {d M : ℕ} (hd : 1 ≤ d) (hM : 10 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    1 / 2 ≤ optGammaSeq d M β ⟨M - 1, by omega⟩ := by
  have hg₀ := two_thirds_le_gMax hd hβ0 hβ1
  by_cases hM18 : 18 ≤ M
  · exact optGammaSeq_last_ge_of_knots hd (by omega) hβ0 hβ1 (by norm_num) hg₀ (by norm_num)
      le_rfl [1] (by simp) rfl ⟨by norm_num, uMCert_half_ge_eighteen hM18, trivial⟩
  · have hcases : M = 10 ∨ M = 11 ∨ M = 12 ∨ M = 13 ∨ M = 14 ∨ M = 15 ∨ M = 16 ∨ M = 17 := by
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact optGammaSeq_last_ge_of_knots hd (by omega) hβ0 hβ1 (by norm_num) hg₀ (by norm_num)
        le_rfl [17 / 24, 3 / 4, 19 / 24, 5 / 6, 7 / 8, 11 / 12, 23 / 24, 1] (by simp) rfl
        (by simp only [AllIntervals, uMCert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact optGammaSeq_last_ge_of_knots hd (by omega) hβ0 hβ1 (by norm_num) hg₀ (by norm_num)
        le_rfl [7 / 9, 8 / 9, 1] (by simp) rfl
        (by simp only [AllIntervals, uMCert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact optGammaSeq_last_ge_of_knots hd (by omega) hβ0 hβ1 (by norm_num) hg₀ (by norm_num)
        le_rfl [5 / 6, 1] (by simp) rfl
        (by simp only [AllIntervals, uMCert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact optGammaSeq_last_ge_of_knots hd (by omega) hβ0 hβ1 (by norm_num) hg₀ (by norm_num)
        le_rfl [5 / 6, 1] (by simp) rfl
        (by simp only [AllIntervals, uMCert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact optGammaSeq_last_ge_of_knots hd (by omega) hβ0 hβ1 (by norm_num) hg₀ (by norm_num)
        le_rfl [5 / 6, 1] (by simp) rfl
        (by simp only [AllIntervals, uMCert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact optGammaSeq_last_ge_of_knots hd (by omega) hβ0 hβ1 (by norm_num) hg₀ (by norm_num)
        le_rfl [5 / 6, 1] (by simp) rfl
        (by simp only [AllIntervals, uMCert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact optGammaSeq_last_ge_of_knots hd (by omega) hβ0 hβ1 (by norm_num) hg₀ (by norm_num)
        le_rfl [1] (by simp) rfl
        (by simp only [AllIntervals, uMCert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact optGammaSeq_last_ge_of_knots hd (by omega) hβ0 hβ1 (by norm_num) hg₀ (by norm_num)
        le_rfl [1] (by simp) rfl
        (by simp only [AllIntervals, uMCert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

/-- For all `3 ≤ M`, the terminal batch-rate exponent satisfies `9 / 20 ≤ γ_M`. -/
theorem optGammaSeq_last_ge_nine_twentieths {d M : ℕ} (hd : 1 ≤ d) (hM : 3 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    9 / 20 ≤ optGammaSeq d M β ⟨M - 1, by omega⟩ := by
  by_cases hM10 : 10 ≤ M
  · exact le_trans (by norm_num : (9 / 20 : ℝ) ≤ 1 / 2)
      (optGammaSeq_last_ge_half_of_ten_le hd hM10 hβ0 hβ1)
  · have hg₀ := two_thirds_le_gMax hd hβ0 hβ1
    have hcases : M = 3 ∨ M = 4 ∨ M = 5 ∨ M = 6 ∨ M = 7 ∨ M = 8 ∨ M = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact optGammaSeq_last_ge_of_knots hd (by omega) hβ0 hβ1 (by norm_num) hg₀ (by norm_num)
        (by norm_num) [1] (by simp) rfl
        (by simp only [AllIntervals, uMCert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact optGammaSeq_last_ge_of_knots hd (by omega) hβ0 hβ1 (by norm_num) hg₀ (by norm_num)
        (by norm_num) [7 / 9, 8 / 9, 1] (by simp) rfl
        (by simp only [AllIntervals, uMCert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact optGammaSeq_last_ge_of_knots hd (by omega) hβ0 hβ1 (by norm_num) hg₀ (by norm_num)
        (by norm_num) [13 / 18, 7 / 9, 5 / 6, 8 / 9, 17 / 18, 1] (by simp) rfl
        (by simp only [AllIntervals, uMCert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact optGammaSeq_last_ge_of_knots hd (by omega) hβ0 hβ1 (by norm_num) hg₀ (by norm_num)
        (by norm_num) [7 / 9, 8 / 9, 1] (by simp) rfl
        (by simp only [AllIntervals, uMCert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact optGammaSeq_last_ge_of_knots hd (by omega) hβ0 hβ1 (by norm_num) hg₀ (by norm_num)
        (by norm_num) [5 / 6, 1] (by simp) rfl
        (by simp only [AllIntervals, uMCert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact optGammaSeq_last_ge_of_knots hd (by omega) hβ0 hβ1 (by norm_num) hg₀ (by norm_num)
        (by norm_num) [5 / 6, 1] (by simp) rfl
        (by simp only [AllIntervals, uMCert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact optGammaSeq_last_ge_of_knots hd (by omega) hβ0 hβ1 (by norm_num) hg₀ (by norm_num)
        (by norm_num) [1] (by simp) rfl
        (by simp only [AllIntervals, uMCert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

private lemma optGammaSeq_last_ge_half_of_d_ge_two {d M : ℕ} (hd : 2 ≤ d) (hM : 7 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    1 / 2 ≤ optGammaSeq d M β ⟨M - 1, by omega⟩ := by
  by_cases hM10 : 10 ≤ M
  · exact optGammaSeq_last_ge_half_of_ten_le (by omega) hM10 hβ0 hβ1
  · have hg₀ := three_quarters_le_gMax hd hβ0 hβ1
    have hcases : M = 7 ∨ M = 8 ∨ M = 9 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact optGammaSeq_last_ge_of_knots (by omega) (by omega) hβ0 hβ1 (by norm_num) hg₀
        (by norm_num) le_rfl [19 / 24, 5 / 6, 7 / 8, 11 / 12, 23 / 24, 1] (by simp) rfl
        (by simp only [AllIntervals, uMCert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact optGammaSeq_last_ge_of_knots (by omega) (by omega) hβ0 hβ1 (by norm_num) hg₀
        (by norm_num) le_rfl [7 / 8, 1] (by simp) rfl
        (by simp only [AllIntervals, uMCert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact optGammaSeq_last_ge_of_knots (by omega) (by omega) hβ0 hβ1 (by norm_num) hg₀
        (by norm_num) le_rfl [7 / 8, 1] (by simp) rfl
        (by simp only [AllIntervals, uMCert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

private lemma optGammaSeq_last_d1_seven {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    47 / 100 ≤ optGammaSeq 1 7 β ⟨6, by omega⟩ :=
  optGammaSeq_last_ge_of_knots le_rfl (by omega) hβ0 hβ1 (by norm_num)
    (two_thirds_le_gMax le_rfl hβ0 hβ1) (by norm_num) (by norm_num)
    [17 / 24, 3 / 4, 19 / 24, 5 / 6, 7 / 8, 11 / 12, 23 / 24, 1] (by simp) rfl
    (by simp only [AllIntervals, uMCert, geomPoly_def, geomPolyDeriv_def,
      Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

private lemma optGammaSeq_last_d1_eight {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    12 / 25 ≤ optGammaSeq 1 8 β ⟨7, by omega⟩ :=
  optGammaSeq_last_ge_of_knots le_rfl (by omega) hβ0 hβ1 (by norm_num)
    (two_thirds_le_gMax le_rfl hβ0 hβ1) (by norm_num) (by norm_num)
    [13 / 18, 7 / 9, 5 / 6, 8 / 9, 17 / 18, 1] (by simp) rfl
    (by simp only [AllIntervals, uMCert, geomPoly_def, geomPolyDeriv_def,
      Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

private lemma optGammaSeq_last_d1_nine {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    49 / 100 ≤ optGammaSeq 1 9 β ⟨8, by omega⟩ :=
  optGammaSeq_last_ge_of_knots le_rfl (by omega) hβ0 hβ1 (by norm_num)
    (two_thirds_le_gMax le_rfl hβ0 hβ1) (by norm_num) (by norm_num)
    [13 / 18, 7 / 9, 5 / 6, 8 / 9, 17 / 18, 1] (by simp) rfl
    (by simp only [AllIntervals, uMCert, geomPoly_def, geomPolyDeriv_def,
      Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

end AlgebraicCertificates

/-! ### Penultimate shift bound `lemma_g_shift_bound` and `1 / 2 ≤ γ_{M-1}` -/

section PenultimateBound

private def x0Cert (M : ℕ) (lo hi : ℝ) : Prop :=
  0 < 2 * (1 - (geomPoly M (1 / 2))⁻¹) - geomPoly (M - 2) lo / geomPoly M lo ∧
    geomPolyDeriv M (1 - hi) / (geomPoly M (1 - hi)) ^ 2 ≤
      (2 * (1 - (geomPoly M (1 / 2))⁻¹) - geomPoly (M - 2) lo / geomPoly M lo) /
        (geomPoly (M - 1) hi + 2) +
      (geomPoly M (1 / 2))⁻¹ + (1 / 2 : ℝ) * geomPolyDeriv M (1 / 2) / (geomPoly M (1 / 2)) ^ 2

private lemma neg_hFunDeriv_at_zero {M : ℕ} (hM : 2 ≤ M) :
    -hFunDeriv M 0 = 1 := by
  rw [hFunDeriv_def, geomPoly_def, geomPolyDeriv_def]
  have hp : ∑ k ∈ Finset.range M, (0 : ℝ) ^ k = 1 := by
    rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ', pow_zero]
    have h0 : ∑ k ∈ Finset.range (M - 1), (0 : ℝ) ^ (k + 1) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ zero_pow (by omega)
    linarith
  have hpd : ∑ k ∈ Finset.range M, (k : ℝ) * (0 : ℝ) ^ (k - 1) = 1 := by
    rw [show M = (M - 2) + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : ∑ k ∈ Finset.range (M - 2), ((k + 1 + 1 : ℕ) : ℝ) * (0 : ℝ) ^ (k + 1 + 1 - 1) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [show k + 1 + 1 - 1 = k + 1 by omega, zero_pow (by omega), mul_zero]
    rw [h0]; norm_num
  rw [hp, hpd]; norm_num

private lemma antitoneOn_neg_hFunDeriv_Ico {M : ℕ} (hM : 2 ≤ M) :
    AntitoneOn (fun x ↦ -hFunDeriv M x) (Set.Ico (0 : ℝ) 1) := by
  intro a ha b hb hab
  dsimp only
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
    · rw [neg_hFunDeriv_at_zero hM]
      have := one_add_hFunDeriv_pos hM hlt hb.2
      linarith
    · have := strictMono_hFunDeriv hM ⟨ha_pos, hlt.trans hb.2⟩ ⟨ha_pos.trans hlt, hb.2⟩ hlt
      linarith

private lemma neg_hFunDeriv_gMin_le_x0_of_knots {d M : ℕ} (hd : 1 ≤ d) (hM : 3 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (rest : List ℝ) (hrest : rest ≠ [])
    (hlast : listLast (2 / 3) rest = 1) (hcert : AllIntervals (x0Cert M) ((2 / 3 : ℝ) :: rest)) :
    -hFunDeriv M (gMin d β) ≤
      optExpStd d M β - 1 / 2 * hFunDeriv M (1 / 2) + hFun M (1 / 2) := by
  have hM2 : 2 ≤ M := by omega
  set g := gMax d β
  have hg₀_le : 2 / 3 ≤ g := two_thirds_le_gMax hd hβ0 hβ1
  have hg_lt1 : g < 1 := gMax_lt_one hd hβ0
  have hg_pos : 0 < g := by linarith
  obtain ⟨lo, hi, hg₀_lo, hhi_1, hlo_g, hg_hi, hnum_pos, hstep⟩ :=
    exists_interval_of_allIntervals (2 / 3) rest hrest hcert g hg₀_le (hlast.symm ▸ hg_lt1.le)
  have hlo_pos : 0 < lo := by linarith
  have h1hi_Ico : 1 - hi ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1g_Ico : 1 - g ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hanti_hd : -hFunDeriv M (gMin d β) ≤ -hFunDeriv M (1 - hi) := by
    rw [gMin_eq_one_sub_gMax hd hβ0]
    exact antitoneOn_neg_hFunDeriv_Ico hM2 h1hi_Ico h1g_Ico (by linarith)
  have hu1_ge : (2 * (1 - hFun M (1 / 2)) - geomPoly (M - 2) g / geomPoly M g) /
      (geomPoly (M - 1) g + 2) ≤ optExpStd d M β := by
    have hlb := lemma_u1_lb_strengthen hd hM2 hβ0 (half_mem_gammaInterval hd hβ0 hβ1)
    have hclean := u1LbRaw_eq_clean hM2 hg_pos hg_lt1 (by norm_num : (0 : ℝ) < 1 / 2)
    rw [u1LbRaw] at hclean
    rw [show ((1 / 2 : ℝ)⁻¹ : ℝ) = 2 by norm_num] at hclean
    linarith
  have hanti_gp := antitoneOn_geomPoly_sub_two_div hM2 hlo_pos hg_pos hlo_g
  have hmono_gp := monotoneOn_geomPoly (M - 1) hg_pos.le (hg_pos.le.trans hg_hi) hg_hi
  have hh_half : hFun M (1 / 2) = (geomPoly M (1 / 2))⁻¹ :=
    hFun_eq_inv_geomPoly (by norm_num)
  have hhd_half : -1 / 2 * hFunDeriv M (1 / 2) =
      (1 / 2 : ℝ) * geomPolyDeriv M (1 / 2) / (geomPoly M (1 / 2)) ^ 2 := by
    rw [hFunDeriv_def]; ring
  have hhd_hi : -hFunDeriv M (1 - hi) =
      geomPolyDeriv M (1 - hi) / (geomPoly M (1 - hi)) ^ 2 := by
    rw [hFunDeriv_def]; ring
  have hden_g_pos : 0 < geomPoly (M - 1) g + 2 := by
    linarith [geomPoly_pos (by omega : 1 ≤ M - 1) hg_pos.le]
  have hden_le : geomPoly (M - 1) g + 2 ≤ geomPoly (M - 1) hi + 2 := by linarith
  have hnum_le : 2 * (1 - (geomPoly M (1 / 2))⁻¹) - geomPoly (M - 2) lo / geomPoly M lo ≤
      2 * (1 - hFun M (1 / 2)) - geomPoly (M - 2) g / geomPoly M g := by
    rw [hh_half]; linarith
  have hfrac_le : (2 * (1 - (geomPoly M (1 / 2))⁻¹) - geomPoly (M - 2) lo / geomPoly M lo) /
      (geomPoly (M - 1) hi + 2) ≤ optExpStd d M β := by
    refine le_trans ?_ hu1_ge
    exact (div_le_div_of_nonneg_left hnum_pos.le hden_g_pos hden_le).trans
      (div_le_div_of_nonneg_right hnum_le hden_g_pos.le)
  rw [← hhd_hi] at hstep
  linarith

private lemma neg_hFunDeriv_gMin_le_x0_ge_sixteen {d M : ℕ} (hd : 1 ≤ d) (hM : 16 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    -hFunDeriv M (gMin d β) ≤
      optExpStd d M β - 1 / 2 * hFunDeriv M (1 / 2) + hFun M (1 / 2) := by
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hM3 : 3 ≤ M := by omega
  have hgmin_pos : 0 < gMin d β := gMin_pos hd hβ0
  have hgmin_lt1 : gMin d β < 1 := (gMin_lt_half hd hβ0).trans (by norm_num)
  have hhd_lt1 : -hFunDeriv M (gMin d β) < 1 := by
    linarith [one_add_hFunDeriv_pos hM2 hgmin_pos hgmin_lt1]
  suffices 1 - hFun M (1 / 2) + 1 / 2 * hFunDeriv M (1 / 2) ≤ optExpStd d M β by linarith
  refine (am_half_le hM3).trans (le_trans ?_ (optExpStd_ge_div_geomPoly_sq hd hM2 hβ0))
  set g := gMax d β
  have hg₀ : 2 / 3 ≤ g := two_thirds_le_gMax hd hβ0 hβ1
  have hg1 : g < 1 := gMax_lt_one hd hβ0
  have hg_pos : 0 < g := by linarith
  have hp_pos : 0 < geomPoly M g := by linarith [geomPoly_pos hM1 hg_pos.le]
  have hp_inv_bound : ∀ u : ℝ, g ≤ u → u < 1 → geomPoly M g ≤ 1 / (1 - u) := fun u hgu hu1 ↦ by
    have hmono := monotoneOn_geomPoly M hg_pos.le (hg_pos.le.trans hgu) hgu
    have hprod : (1 - u) * geomPoly M u = 1 - u ^ M := by
      rw [geomPoly_def]; simpa [mul_comm] using geom_sum_mul_neg u M
    have hu_pos : 0 < 1 - u := sub_pos.mpr hu1
    have hle1 : geomPoly M u * (1 - u) ≤ 1 := by
      linarith [hprod, pow_nonneg (hg_pos.le.trans hgu) M]
    exact hmono.trans ((le_div_iff₀ hu_pos).mpr hle1)
  rcases le_total g (3 / 4) with hg34 | hg34
  · have hp_le4 : geomPoly M g ≤ 4 :=
      (hp_inv_bound (3 / 4) hg34 (by norm_num)).trans (by norm_num)
    have hsq_le : (geomPoly M g) ^ 2 ≤ 16 := by nlinarith
    have hpow_ge : (2 / 3 : ℝ) ^ (M - 1) ≤ g ^ (M - 1) :=
      pow_le_pow_left₀ (by norm_num) hg₀ (M - 1)
    suffices (M : ℝ) * (1 / 2 : ℝ) ^ (M + 1) ≤ (2 / 3 : ℝ) ^ (M - 1) / 16 from
      this.trans ((div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hp_pos) hsq_le).trans
        (div_le_div_of_nonneg_right hpow_ge (sq_nonneg _)))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
    clear hM hM1 hM2 hM3 hgmin_pos hgmin_lt1 hhd_lt1 hg₀ hg1 hg_pos hp_pos hp_inv_bound hg34
      hp_le4 hsq_le hpow_ge g
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hk_step : (((k + 1 + 16 : ℕ) : ℝ) * (1 / 2 : ℝ)) ≤
          ((k + 16 : ℕ) : ℝ) * (2 / 3 : ℝ) := by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        push_cast; linarith
      have hl : (1 / 2 : ℝ) ^ (k + 1 + 16 + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 16 + 1) := by
        rw [show k + 1 + 16 + 1 = (k + 16 + 1) + 1 by omega, pow_succ']
      have hr : (2 / 3 : ℝ) ^ (k + 1 + 16 - 1) = (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ (k + 16 - 1) := by
        rw [show k + 1 + 16 - 1 = (k + 16 - 1) + 1 by omega, pow_succ']
      rw [hl, hr]
      calc ((k + 1 + 16 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 16 + 1))
          = (((k + 1 + 16 : ℕ) : ℝ) * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (k + 16 + 1) := by ring
        _ ≤ (((k + 16 : ℕ) : ℝ) * (2 / 3 : ℝ)) * (1 / 2 : ℝ) ^ (k + 16 + 1) :=
            mul_le_mul_of_nonneg_right hk_step (by positivity)
        _ = (2 / 3 : ℝ) * (((k + 16 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 16 + 1)) := by ring
        _ ≤ (2 / 3 : ℝ) * ((2 / 3 : ℝ) ^ (k + 16 - 1) / 16) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = ((2 / 3 : ℝ) * (2 / 3 : ℝ) ^ (k + 16 - 1)) / 16 := by ring
  · rcases le_total g (7 / 8) with hg78 | hg78
    · have hp_le8 : geomPoly M g ≤ 8 :=
        (hp_inv_bound (7 / 8) hg78 (by norm_num)).trans (by norm_num)
      have hsq_le : (geomPoly M g) ^ 2 ≤ 64 := by nlinarith
      have hpow_ge : (3 / 4 : ℝ) ^ (M - 1) ≤ g ^ (M - 1) :=
        pow_le_pow_left₀ (by norm_num) hg34 (M - 1)
      suffices (M : ℝ) * (1 / 2 : ℝ) ^ (M + 1) ≤ (3 / 4 : ℝ) ^ (M - 1) / 64 from
        this.trans ((div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hp_pos)
          hsq_le).trans (div_le_div_of_nonneg_right hpow_ge (sq_nonneg _)))
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
      clear hM hM1 hM2 hM3 hgmin_pos hgmin_lt1 hhd_lt1 hg₀ hg1 hg_pos hp_pos hp_inv_bound hg34
        hg78 hp_le8 hsq_le hpow_ge g
      induction k with
      | zero => norm_num
      | succ k ih =>
        have hk_step : (((k + 1 + 16 : ℕ) : ℝ) * (1 / 2 : ℝ)) ≤
            ((k + 16 : ℕ) : ℝ) * (3 / 4 : ℝ) := by
          have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          push_cast; linarith
        have hl : (1 / 2 : ℝ) ^ (k + 1 + 16 + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 16 + 1) := by
          rw [show k + 1 + 16 + 1 = (k + 16 + 1) + 1 by omega, pow_succ']
        have hr : (3 / 4 : ℝ) ^ (k + 1 + 16 - 1) = (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ (k + 16 - 1) := by
          rw [show k + 1 + 16 - 1 = (k + 16 - 1) + 1 by omega, pow_succ']
        rw [hl, hr]
        calc ((k + 1 + 16 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 16 + 1))
            = (((k + 1 + 16 : ℕ) : ℝ) * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (k + 16 + 1) := by ring
          _ ≤ (((k + 16 : ℕ) : ℝ) * (3 / 4 : ℝ)) * (1 / 2 : ℝ) ^ (k + 16 + 1) :=
              mul_le_mul_of_nonneg_right hk_step (by positivity)
          _ = (3 / 4 : ℝ) * (((k + 16 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 16 + 1)) := by ring
          _ ≤ (3 / 4 : ℝ) * ((3 / 4 : ℝ) ^ (k + 16 - 1) / 64) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = ((3 / 4 : ℝ) * (3 / 4 : ℝ) ^ (k + 16 - 1)) / 64 := by ring
    · have hp_leM : geomPoly M g ≤ M := by
        rw [geomPoly_def]
        calc ∑ k ∈ Finset.range M, g ^ k ≤ ∑ _k ∈ Finset.range M, (1 : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ pow_le_one₀ hg_pos.le hg1.le
          _ = M := by simp
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
      have hsq_le : (geomPoly M g) ^ 2 ≤ (M : ℝ) ^ 2 :=
        pow_le_pow_left₀ hp_pos.le hp_leM 2
      have hpow_ge : (7 / 8 : ℝ) ^ (M - 1) ≤ g ^ (M - 1) :=
        pow_le_pow_left₀ (by norm_num) hg78 (M - 1)
      suffices (M : ℝ) ^ 3 * (1 / 2 : ℝ) ^ (M + 1) ≤ (7 / 8 : ℝ) ^ (M - 1) by
        have hdiv : (M : ℝ) * (1 / 2 : ℝ) ^ (M + 1) ≤ (7 / 8 : ℝ) ^ (M - 1) / (M : ℝ) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hM_pos)]
          have hcube : (M : ℝ) * (1 / 2 : ℝ) ^ (M + 1) * (M : ℝ) ^ 2 =
              (M : ℝ) ^ 3 * (1 / 2 : ℝ) ^ (M + 1) := by ring
          linarith
        exact hdiv.trans ((div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hp_pos)
          hsq_le).trans (div_le_div_of_nonneg_right hpow_ge (sq_nonneg _)))
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
      clear hM hM1 hM2 hM3 hgmin_pos hgmin_lt1 hhd_lt1 hg₀ hg1 hg_pos hp_pos hp_inv_bound hg34
        hg78 hp_leM hM_pos hsq_le hpow_ge g
      induction k with
      | zero => norm_num
      | succ k ih =>
        have hk_step : (((k + 1 + 16 : ℕ) : ℝ) ^ 3 * (1 / 2 : ℝ)) ≤
            ((k + 16 : ℕ) : ℝ) ^ 3 * (7 / 8 : ℝ) := by
          have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have hk2 : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg (k : ℝ)
          have hk3 : 0 ≤ (k : ℝ) ^ 3 := pow_nonneg hk 3
          push_cast; nlinarith
        have hl : (1 / 2 : ℝ) ^ (k + 1 + 16 + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 16 + 1) := by
          rw [show k + 1 + 16 + 1 = (k + 16 + 1) + 1 by omega, pow_succ']
        have hr : (7 / 8 : ℝ) ^ (k + 1 + 16 - 1) = (7 / 8 : ℝ) * (7 / 8 : ℝ) ^ (k + 16 - 1) := by
          rw [show k + 1 + 16 - 1 = (k + 16 - 1) + 1 by omega, pow_succ']
        rw [hl, hr]
        calc ((k + 1 + 16 : ℕ) : ℝ) ^ 3 * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 16 + 1))
            = (((k + 1 + 16 : ℕ) : ℝ) ^ 3 * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (k + 16 + 1) := by ring
          _ ≤ (((k + 16 : ℕ) : ℝ) ^ 3 * (7 / 8 : ℝ)) * (1 / 2 : ℝ) ^ (k + 16 + 1) :=
              mul_le_mul_of_nonneg_right hk_step (by positivity)
          _ = (7 / 8 : ℝ) * (((k + 16 : ℕ) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ (k + 16 + 1)) := by ring
          _ ≤ (7 / 8 : ℝ) * (7 / 8 : ℝ) ^ (k + 16 - 1) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)

private lemma neg_hFunDeriv_gMin_le_x0 {d M : ℕ} (hd : 1 ≤ d) (hM : 3 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    -hFunDeriv M (gMin d β) ≤
      optExpStd d M β - 1 / 2 * hFunDeriv M (1 / 2) + hFun M (1 / 2) := by
  by_cases hM16 : 16 ≤ M
  · exact neg_hFunDeriv_gMin_le_x0_ge_sixteen hd hM16 hβ0 hβ1
  · have hcases : M = 3 ∨ M = 4 ∨ M = 5 ∨ M = 6 ∨ M = 7 ∨ M = 8 ∨ M = 9 ∨ M = 10 ∨
        M = 11 ∨ M = 12 ∨ M = 13 ∨ M = 14 ∨ M = 15 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact neg_hFunDeriv_gMin_le_x0_of_knots hd (by omega) hβ0 hβ1 [287 / 300, 1] (by simp) rfl
        (by simp only [AllIntervals, x0Cert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact neg_hFunDeriv_gMin_le_x0_of_knots hd (by omega) hβ0 hβ1
        [121 / 150, 53 / 60, 73 / 75, 1] (by simp) rfl
        (by simp only [AllIntervals, x0Cert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact neg_hFunDeriv_gMin_le_x0_of_knots hd (by omega) hβ0 hβ1
        [73 / 100, 77 / 100, 4 / 5, 62 / 75, 43 / 50, 137 / 150, 1] (by simp) rfl
        (by simp only [AllIntervals, x0Cert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact neg_hFunDeriv_gMin_le_x0_of_knots hd (by omega) hβ0 hβ1
        [52 / 75, 71 / 100, 217 / 300, 221 / 300, 3 / 4, 23 / 30, 79 / 100, 83 / 100,
          23 / 25, 1] (by simp) rfl
        (by simp only [AllIntervals, x0Cert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact neg_hFunDeriv_gMin_le_x0_of_knots hd (by omega) hβ0 hβ1
        [101 / 150, 203 / 300, 17 / 25, 41 / 60, 103 / 150, 52 / 75, 7 / 10, 53 / 75,
          43 / 60, 11 / 15, 229 / 300, 251 / 300, 1] (by simp) rfl
        (by simp only [AllIntervals, x0Cert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact neg_hFunDeriv_gMin_le_x0_of_knots hd (by omega) hβ0 hβ1
        [401 / 600, 403 / 600, 27 / 40, 409 / 600, 83 / 120, 427 / 600, 457 / 600,
          11 / 12, 1] (by simp) rfl
        (by simp only [AllIntervals, x0Cert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact neg_hFunDeriv_gMin_le_x0_of_knots hd (by omega) hβ0 hβ1
        [409 / 600, 109 / 150, 533 / 600, 1] (by simp) rfl
        (by simp only [AllIntervals, x0Cert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact neg_hFunDeriv_gMin_le_x0_of_knots hd (by omega) hβ0 hβ1
        [109 / 150, 143 / 150, 1] (by simp) rfl
        (by simp only [AllIntervals, x0Cert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact neg_hFunDeriv_gMin_le_x0_of_knots hd (by omega) hβ0 hβ1
        [239 / 300, 1] (by simp) rfl
        (by simp only [AllIntervals, x0Cert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact neg_hFunDeriv_gMin_le_x0_of_knots hd (by omega) hβ0 hβ1
        [103 / 120, 1] (by simp) rfl
        (by simp only [AllIntervals, x0Cert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact neg_hFunDeriv_gMin_le_x0_of_knots hd (by omega) hβ0 hβ1
        [68 / 75, 1] (by simp) rfl
        (by simp only [AllIntervals, x0Cert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact neg_hFunDeriv_gMin_le_x0_of_knots hd (by omega) hβ0 hβ1
        [71 / 75, 1] (by simp) rfl
        (by simp only [AllIntervals, x0Cert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact neg_hFunDeriv_gMin_le_x0_of_knots hd (by omega) hβ0 hβ1
        [9 / 10, 1] (by simp) rfl
        (by simp only [AllIntervals, x0Cert, geomPoly_def, geomPolyDeriv_def,
          Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

/-- Lower bound on `optExpStd d M β + phiM d M β u_{M-1}^\star` whenever `γ_{M-1} < 1 / 2`. -/
theorem lemma_g_shift_bound {d M : ℕ} (hd : 1 ≤ d) (hM : 3 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hγ : optGammaSeq d M β ⟨M - 2, by omega⟩ < 1 / 2) :
    (1 + gMin d β) * optExpStd d M β +
        (hFun M (1 / 2) - 1 / 2 * hFunDeriv M (1 / 2)) * gMin d β + hFun M (gMin d β) <
      optExpStd d M β + phiM d M β (uExt M (optGridStd d M β) (M - 1)) := by
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hhalf_mem := half_mem_gammaInterval hd hβ0 hβ1
  have hhalf_lt_gMax : (1 / 2 : ℝ) < gMax d β :=
    lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 2 / 3) (two_thirds_le_gMax hd hβ0 hβ1)
  let iPen : Fin M := ⟨M - 2, by omega⟩
  have hγ_Ioo := gammaInterval_subset_Ioo hd hβ0 (optGammaSeq_mem_gammaInterval hd hM1 hβ0 iPen)
  have hγ_lt_gMax : gammaStar d M β (uExt M (optGridStd d M β) (M - 2)) < gMax d β := by
    rw [← optGammaSeq_def d M β iPen]
    exact hγ.trans hhalf_lt_gMax
  have huM2_ge : -hFunDeriv M (optGammaSeq d M β iPen) ≤ uExt M (optGridStd d M β) (M - 2) := by
    rw [optGammaSeq_def]
    exact neg_hFunDeriv_le_of_gammaStar_lt_gMax hd hM1 hβ0 hγ_lt_gMax
  have hderiv_lt : hFunDeriv M (optGammaSeq d M β iPen) < hFunDeriv M (1 / 2) :=
    strictMono_hFunDeriv hM2 hγ_Ioo ⟨by norm_num, by norm_num⟩ hγ
  have huM2_gt : -hFunDeriv M (1 / 2) < uExt M (optGridStd d M β) (M - 2) := by linarith
  have hphi_M2 : -1 / 2 * hFunDeriv M (1 / 2) + hFun M (1 / 2) <
      phiM d M β (uExt M (optGridStd d M β) (M - 2)) := by
    have h12 := phiM_neg_hFunDeriv_eq hd hM2 hβ0 hhalf_mem
    have hlt := strictMono_phiM hd hM1 hβ0 huM2_gt
    linarith
  set x₀ := optExpStd d M β - 1 / 2 * hFunDeriv M (1 / 2) + hFun M (1 / 2)
  have hx₀_lt : x₀ < uExt M (optGridStd d M β) (M - 1) := by
    have hsys := uExt_optGridStd_eq_add_phiM hd hM2 hβ0 (m := M - 1) (by omega) (by omega)
    rw [show M - 1 - 1 = M - 2 by omega] at hsys
    dsimp [x₀]
    linarith
  have hgs_x₀ : gammaStar d M β x₀ = gMin d β :=
    (gammaStar_eq_gMin_iff hd hM2 hβ0 x₀).mpr (neg_hFunDeriv_gMin_le_x0 hd hM hβ0 hβ1)
  have hphi_x₀ : phiM d M β x₀ = gMin d β * x₀ + hFun M (gMin d β) := by
    rw [phiM_eq_eval_gammaStar hd hM1 hβ0 x₀, hgs_x₀]
  have hphi_M1 : phiM d M β x₀ < phiM d M β (uExt M (optGridStd d M β) (M - 1)) :=
    strictMono_phiM hd hM1 hβ0 hx₀_lt
  rw [hphi_x₀] at hphi_M1
  dsimp [x₀] at hphi_M1
  linarith

private def gShiftCert (M : ℕ) : Prop :=
  let u1_lo := ((3 / 2 : ℝ) * (1 - (geomPoly M (2 / 3))⁻¹) -
      geomPoly (M - 2) (2 / 3) / geomPoly M (2 / 3)) / (geomPoly (M - 1) 1 + 3 / 2)
  let slope := u1_lo + (geomPoly M (1 / 2))⁻¹ +
      (1 / 2 : ℝ) * geomPolyDeriv M (1 / 2) / (geomPoly M (1 / 2)) ^ 2 - 1
  0 < (3 / 2 : ℝ) * (1 - (geomPoly M (2 / 3))⁻¹) -
      geomPoly (M - 2) (2 / 3) / geomPoly M (2 / 3) ∧
    0 ≤ u1_lo ∧ 0 ≤ u1_lo + (1 / 3 : ℝ) * slope

private lemma gShift_ge_one_of_cert {d M : ℕ} (hd : 1 ≤ d) (hM : 3 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc : gShiftCert M) :
    1 ≤ (1 + gMin d β) * optExpStd d M β +
      (hFun M (1 / 2) - 1 / 2 * hFunDeriv M (1 / 2)) * gMin d β + hFun M (gMin d β) := by
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  rcases hc with ⟨hnum_pos, hu1_lo_nn, hval_nn⟩
  set g := gMax d β
  have hg₀ : 2 / 3 ≤ g := two_thirds_le_gMax hd hβ0 hβ1
  have hg1 : g < 1 := gMax_lt_one hd hβ0
  have hg_pos : 0 < g := by linarith
  have hc23_mem : (2 / 3 : ℝ) ∈ gammaInterval d β := by
    rw [gammaInterval_def, gMin_eq_one_sub_gMax hd hβ0]
    exact ⟨by linarith, hg₀⟩
  have hu1_ge : ((3 / 2 : ℝ) * (1 - hFun M (2 / 3)) - geomPoly (M - 2) g / geomPoly M g) /
      (geomPoly (M - 1) g + 3 / 2) ≤ optExpStd d M β := by
    have hlb := lemma_u1_lb_strengthen hd hM2 hβ0 hc23_mem
    have hclean := u1LbRaw_eq_clean hM2 hg_pos hg1 (by norm_num : (0 : ℝ) < 2 / 3)
    rw [u1LbRaw] at hclean
    rw [show ((2 / 3 : ℝ)⁻¹ : ℝ) = 3 / 2 by norm_num] at hclean
    linarith
  have hanti_gp := antitoneOn_geomPoly_sub_two_div hM2 (by norm_num : (0 : ℝ) < 2 / 3) hg_pos hg₀
  have hmono_gp := monotoneOn_geomPoly (M - 1) hg_pos.le (by norm_num) hg1.le
  set u1_lo := ((3 / 2 : ℝ) * (1 - (geomPoly M (2 / 3))⁻¹) -
      geomPoly (M - 2) (2 / 3) / geomPoly M (2 / 3)) / (geomPoly (M - 1) 1 + 3 / 2)
  have hu1_lo_le : u1_lo ≤ optExpStd d M β := by
    refine le_trans ?_ hu1_ge
    have hden_pos : 0 < geomPoly (M - 1) g + 3 / 2 := by
      linarith [geomPoly_pos (by omega : 1 ≤ M - 1) hg_pos.le]
    have hh23 : hFun M (2 / 3) = (geomPoly M (2 / 3))⁻¹ := hFun_eq_inv_geomPoly (by norm_num)
    exact (div_le_div_of_nonneg_left hnum_pos.le hden_pos (by linarith)).trans
      (div_le_div_of_nonneg_right (by rw [hh23]; linarith) hden_pos.le)
  set x := gMin d β
  have hx_eq : x = 1 - g := gMin_eq_one_sub_gMax hd hβ0
  have hx_pos : 0 < x := gMin_pos hd hβ0
  have hx_le : x ≤ 1 / 3 := by linarith
  have hx_lt1 : x < 1 := by linarith
  have hh_x_ge : 1 - x ≤ hFun M x := by
    rw [hFun_eq_inv_geomPoly hx_lt1.ne, inv_eq_one_div,
      le_div_iff₀ (by linarith [geomPoly_pos hM1 hx_pos.le])]
    have hprod : (1 - x) * geomPoly M x = 1 - x ^ M := by
      rw [geomPoly_def]; simpa [mul_comm] using geom_sum_mul_neg x M
    linarith [pow_nonneg hx_pos.le M]
  have hh_half : hFun M (1 / 2) - 1 / 2 * hFunDeriv M (1 / 2) =
      (geomPoly M (1 / 2))⁻¹ +
        (1 / 2 : ℝ) * geomPolyDeriv M (1 / 2) / (geomPoly M (1 / 2)) ^ 2 := by
    rw [hFun_eq_inv_geomPoly (by norm_num), hFunDeriv_def]; ring
  set slope := u1_lo + (geomPoly M (1 / 2))⁻¹ +
      (1 / 2 : ℝ) * geomPolyDeriv M (1 / 2) / (geomPoly M (1 / 2)) ^ 2 - 1
  have hsl_bound : 0 ≤ u1_lo + x * slope := by
    rcases le_total 0 slope with hsl | hsl
    · nlinarith [mul_nonneg hx_pos.le hsl]
    · nlinarith
  have h1x_nn : 0 ≤ 1 + x := by linarith
  have hmul_u1 : (1 + x) * u1_lo ≤ (1 + x) * optExpStd d M β :=
    mul_le_mul_of_nonneg_left hu1_lo_le h1x_nn
  rw [hh_half]
  dsimp [slope] at hsl_bound
  linarith

/-- For all `3 ≤ M`, the penultimate batch-rate exponent satisfies `1 / 2 ≤ γ_{M-1}`. -/
theorem optGammaSeq_penult_ge_half {d M : ℕ} (hd : 1 ≤ d) (hM : 3 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    1 / 2 ≤ optGammaSeq d M β ⟨M - 2, by omega⟩ := by
  by_cases hM10 : 10 ≤ M
  · exact (optGammaSeq_last_ge_half_of_ten_le hd hM10 hβ0 hβ1).trans
      (antitone_optGammaSeq hd (by omega : 1 ≤ M) hβ0
        (Fin.mk_le_mk.mpr (by omega : M - 2 ≤ M - 1)))
  · by_contra hlt
    push Not at hlt
    have hstrict := lemma_g_shift_bound hd hM hβ0 hβ1 hlt
    have huM_eq : optExpStd d M β + phiM d M β (uExt M (optGridStd d M β) (M - 1)) = 1 := by
      rw [← uExt_optGridStd_eq_add_phiM hd (by omega : 2 ≤ M) hβ0 (by omega : 2 ≤ M) le_rfl,
        uExt_M (by omega : 1 ≤ M)]
    have hge1 : 1 ≤ (1 + gMin d β) * optExpStd d M β +
        (hFun M (1 / 2) - 1 / 2 * hFunDeriv M (1 / 2)) * gMin d β + hFun M (gMin d β) := by
      have hcases : M = 3 ∨ M = 4 ∨ M = 5 ∨ M = 6 ∨ M = 7 ∨ M = 8 ∨ M = 9 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact gShift_ge_one_of_cert hd (by omega) hβ0 hβ1
          (by simp only [gShiftCert, geomPoly_def, geomPolyDeriv_def,
            Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    linarith

end PenultimateBound

/-! ### Terminal ratio inequality `lemma_direct_last_ineq` and `lemma_precondition` -/

section MainPrecondition

private lemma direct_last_ineq_of_le {d M : ℕ} (hd : 1 ≤ d) (hM : 3 ≤ M) {β b : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hb_gt : gMin d β < b)
    (hb_le : b ≤ optGammaSeq d M β ⟨M - 1, by omega⟩)
    (hγM_lt : optGammaSeq d M β ⟨M - 1, by omega⟩ < 1 / 2)
    (hcond : optGammaSeq d M β ⟨M - 2, by omega⟩ <
      (1 + hFunDeriv M b) * (1 + optGammaSeq d M β ⟨M - 1, by omega⟩ * (1 / 2 - b)) /
        (1 / 2 - b)) :
    uExt M (optGridStd d M β) (M - 2) <
      uExt M (optGridStd d M β) (M - 1) * (optGammaSeq d M β ⟨M - 1, by omega⟩ + 1 / 2) := by
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  set u := optGridStd d M β
  let iM : Fin M := ⟨M - 1, by omega⟩
  let iPen : Fin M := ⟨M - 2, by omega⟩
  set γM := optGammaSeq d M β iM
  set γPen := optGammaSeq d M β iPen
  have hb_pos : 0 < b := (gMin_pos hd hβ0).trans hb_gt
  have hγM_pos : 0 < γM := hb_pos.trans_le hb_le
  have hγPen_pos : 0 < γPen := hγM_pos.trans_le
    (antitone_optGammaSeq hd hM1 hβ0 (Fin.mk_le_mk.mpr (by omega : M - 2 ≤ M - 1)))
  have hγM_lt_gMax : gammaStar d M β (uExt M u (M - 1)) < gMax d β := by
    rw [← optGammaSeq_def d M β iM]
    exact hγM_lt.trans (lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 2 / 3)
      (two_thirds_le_gMax hd hβ0 hβ1))
  have hγM_gt_gMin : gMin d β < gammaStar d M β (uExt M u (M - 1)) := by
    rw [← optGammaSeq_def d M β iM]
    exact hb_gt.trans_le hb_le
  have huM1_eq : -hFunDeriv M γM = uExt M u (M - 1) := by
    dsimp [γM, iM]
    rw [optGammaSeq_def]
    exact neg_hFunDeriv_gammaStar_eq hd hM1 hβ0 hγM_gt_gMin hγM_lt_gMax
  obtain ⟨hrat_lo, hrat_hi⟩ := lemma_delta_ratio hd hM hβ0
  have hΔM2_pos : 0 < optGridGap d M β (M - 2) := optGridGap_pos hd hM2 hβ0 (by omega)
  have hΔM1_eq : optGridGap d M β (M - 1) = 1 - uExt M u (M - 1) := by
    rw [optGridGap_def, show M - 1 + 1 = M by omega, uExt_M hM1]
  have hΔM1_ge : γM * optGridGap d M β (M - 2) ≤ optGridGap d M β (M - 1) :=
    (le_div_iff₀ hΔM2_pos).mp hrat_lo
  have hΔM2_ge : (1 + hFunDeriv M γM) / γPen ≤ optGridGap d M β (M - 2) := by
    have h1 : optGridGap d M β (M - 1) ≤ γPen * optGridGap d M β (M - 2) :=
      (div_le_iff₀ hΔM2_pos).mp hrat_hi
    rw [div_le_iff₀ hγPen_pos]
    linarith [hΔM1_eq, huM1_eq]
  have hsub_b : 0 < 1 / 2 - b := by linarith
  have hsub_γM : 0 < 1 / 2 - γM := by linarith
  have hfac1_pos : 0 < 1 + hFunDeriv M b := one_add_hFunDeriv_pos hM2 hb_pos (by linarith)
  have hfac1_le : 1 + hFunDeriv M b ≤ 1 + hFunDeriv M γM := by
    have := (strictMono_hFunDeriv hM2).monotoneOn ⟨hb_pos, by linarith⟩ ⟨hγM_pos, by linarith⟩
      hb_le
    linarith
  have hfac2_pos : 0 < (1 / 2 - b)⁻¹ + γM := add_pos (inv_pos.mpr hsub_b) hγM_pos
  have hfac2_le : (1 / 2 - b)⁻¹ + γM ≤ (1 / 2 - γM)⁻¹ + γM := by
    have hinv : (1 / 2 - b)⁻¹ ≤ (1 / 2 - γM)⁻¹ := by
      rcases eq_or_lt_of_le hb_le with hbeq | hblt
      · rw [hbeq]
      · exact (inv_strictAnti₀ hsub_γM (by linarith)).le
    linarith
  have hrhs_le : (1 + hFunDeriv M b) * (1 + γM * (1 / 2 - b)) / (1 / 2 - b) ≤
      (1 + hFunDeriv M γM) * (1 + γM * (1 / 2 - γM)) / (1 / 2 - γM) := by
    have heq_b : (1 + hFunDeriv M b) * (1 + γM * (1 / 2 - b)) / (1 / 2 - b) =
        (1 + hFunDeriv M b) * ((1 / 2 - b)⁻¹ + γM) := by
      rw [mul_div_assoc, add_div, mul_div_cancel_right₀ _ hsub_b.ne', one_div]
    have heq_γ : (1 + hFunDeriv M γM) * (1 + γM * (1 / 2 - γM)) / (1 / 2 - γM) =
        (1 + hFunDeriv M γM) * ((1 / 2 - γM)⁻¹ + γM) := by
      rw [mul_div_assoc, add_div, mul_div_cancel_right₀ _ hsub_γM.ne', one_div]
    rw [heq_b, heq_γ]
    exact mul_le_mul hfac1_le hfac2_le hfac2_pos.le (hfac1_pos.le.trans hfac1_le)
  have hγPen_lt := hcond.trans_le hrhs_le
  have hden_γM_pos : 0 < 1 + γM * (1 / 2 - γM) := by positivity
  have hmid : (1 / 2 - γM) / (1 + γM * (1 / 2 - γM)) < (1 + hFunDeriv M γM) / γPen := by
    rw [div_lt_div_iff₀ hden_γM_pos hγPen_pos]
    have hlt' := (lt_div_iff₀ hsub_γM).mp hγPen_lt
    nlinarith
  have hΔM2_strict : (1 / 2 - γM) / (1 + γM * (1 / 2 - γM)) < optGridGap d M β (M - 2) :=
    hmid.trans_le hΔM2_ge
  have hmul_strict : 1 / 2 - γM < optGridGap d M β (M - 2) * (1 + γM * (1 / 2 - γM)) :=
    (div_lt_iff₀ hden_γM_pos).mp hΔM2_strict
  have huM1_step : uExt M u (M - 1) * (1 / 2 - γM) ≤
      (1 - γM * optGridGap d M β (M - 2)) * (1 / 2 - γM) := by
    have hle : uExt M u (M - 1) ≤ 1 - γM * optGridGap d M β (M - 2) := by linarith
    exact mul_le_mul_of_nonneg_right hle hsub_γM.le
  have hΔM2_eq : optGridGap d M β (M - 2) = uExt M u (M - 1) - uExt M u (M - 2) := by
    rw [optGridGap_def, show M - 2 + 1 = M - 1 by omega]
  nlinarith

/-- Direct gap-ratio terminal inequality `u_{M-2}^\star < u_{M-1}^\star * (γ_M + 1 / 2)` when
`gMin < b < γ_M < 1 / 2`. -/
theorem lemma_direct_last_ineq {d M : ℕ} (hd : 1 ≤ d) (hM : 3 ≤ M) {β b : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hb_gt : gMin d β < b)
    (hb_lt : b < optGammaSeq d M β ⟨M - 1, by omega⟩)
    (hγM_lt : optGammaSeq d M β ⟨M - 1, by omega⟩ < 1 / 2)
    (hcond : optGammaSeq d M β ⟨M - 2, by omega⟩ <
      (1 + hFunDeriv M b) * (1 + optGammaSeq d M β ⟨M - 1, by omega⟩ * (1 / 2 - b)) /
        (1 / 2 - b)) :
    uExt M (optGridStd d M β) (M - 2) <
      uExt M (optGridStd d M β) (M - 1) * (optGammaSeq d M β ⟨M - 1, by omega⟩ + 1 / 2) :=
  direct_last_ineq_of_le hd hM hβ0 hβ1 hb_gt hb_lt.le hγM_lt hcond

private lemma uExt_prev_lt_of_half_le {d M : ℕ} (hd : 1 ≤ d) (hM : 3 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) {i : ℕ} (hi1 : 1 ≤ i) (hiM : i < M)
    (hγ : 1 / 2 ≤ optGammaSeq d M β ⟨i, hiM⟩) :
    uExt M (optGridStd d M β) (i - 1) <
      uExt M (optGridStd d M β) i * (optGammaSeq d M β ⟨i, hiM⟩ + 1 / 2) := by
  have hM2 : 2 ≤ M := by omega
  have hgap : 0 < optGridGap d M β (i - 1) := optGridGap_pos hd hM2 hβ0 (by omega)
  rw [optGridGap_def, show i - 1 + 1 = i by omega] at hgap
  have hui_pos : 0 < uExt M (optGridStd d M β) i := by
    have hint := optGridStd_mem_uGridInterior hd hM2 hβ0
    rw [mem_uGridInterior_iff] at hint
    have h := (hint.2 ⟨i - 1, by omega⟩).1
    have heq : uExt M (optGridStd d M β) i = optGridStd d M β ⟨i - 1, by omega⟩ := by
      simpa [show i - 1 + 1 = i by omega] using
        uExt_succ (optGridStd d M β) ⟨i - 1, by omega⟩
    rwa [heq]
  have h1 : 1 ≤ optGammaSeq d M β ⟨i, hiM⟩ + 1 / 2 := by linarith
  have hmul : uExt M (optGridStd d M β) i ≤
      uExt M (optGridStd d M β) i * (optGammaSeq d M β ⟨i, hiM⟩ + 1 / 2) :=
    le_mul_of_one_le_right hui_pos.le h1
  linarith

private lemma apply_direct_last_of_lb {d M : ℕ} (hd : 1 ≤ d) (hM : 3 ≤ M) {β b : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hb_ge : 9 / 20 ≤ b) (hb_lt_half : b < 1 / 2)
    (hγM_ge : b ≤ optGammaSeq d M β ⟨M - 1, by omega⟩)
    (hcert : 1 ≤ (1 + (-geomPolyDeriv M b / (geomPoly M b) ^ 2)) *
      (1 + b * (1 / 2 - b)) / (1 / 2 - b)) :
    uExt M (optGridStd d M β) (M - 2) <
      uExt M (optGridStd d M β) (M - 1) * (optGammaSeq d M β ⟨M - 1, by omega⟩ + 1 / 2) := by
  by_cases hγM_half : 1 / 2 ≤ optGammaSeq d M β ⟨M - 1, by omega⟩
  · simpa [show M - 1 - 1 = M - 2 by omega] using
      uExt_prev_lt_of_half_le hd hM hβ0 (i := M - 1) (by omega) (by omega) hγM_half
  · push Not at hγM_half
    have hb_gt_gMin : gMin d β < b := by
      rw [gMin_eq_one_sub_gMax hd hβ0]
      have := two_thirds_le_gMax hd hβ0 hβ1
      linarith
    have hγPen_lt1 : optGammaSeq d M β ⟨M - 2, by omega⟩ < 1 := by
      have hm := optGammaSeq_mem_gammaInterval hd (by omega : 1 ≤ M) hβ0 ⟨M - 2, by omega⟩
      rw [gammaInterval_def] at hm
      exact lt_of_le_of_lt hm.2 (gMax_lt_one hd hβ0)
    have hsub_pos : 0 < 1 / 2 - b := by linarith
    have h1hd_pos : 0 < 1 + hFunDeriv M b :=
      one_add_hFunDeriv_pos (by omega : 2 ≤ M) (by linarith) (by linarith)
    have hcond : optGammaSeq d M β ⟨M - 2, by omega⟩ <
        (1 + hFunDeriv M b) * (1 + optGammaSeq d M β ⟨M - 1, by omega⟩ * (1 / 2 - b)) /
          (1 / 2 - b) := by
      have hcert' : 1 ≤ (1 + hFunDeriv M b) * (1 + b * (1 / 2 - b)) / (1 / 2 - b) := by
        rwa [hFunDeriv_def]
      have hle_rhs : (1 + hFunDeriv M b) * (1 + b * (1 / 2 - b)) / (1 / 2 - b) ≤
          (1 + hFunDeriv M b) * (1 + optGammaSeq d M β ⟨M - 1, by omega⟩ * (1 / 2 - b)) /
            (1 / 2 - b) := by
        refine div_le_div_of_nonneg_right ?_ hsub_pos.le
        refine mul_le_mul_of_nonneg_left ?_ h1hd_pos.le
        nlinarith
      linarith
    exact direct_last_ineq_of_le hd hM hβ0 hβ1 hb_gt_gMin hγM_ge hγM_half hcond

/-- **Lemma**:
For all `1 ≤ d`, `3 ≤ M`, `0 < β ≤ 1`, and `2 ≤ i ≤ M - 1`,
`u_{i-1}^\star ≤ u_i^\star * (γ_{i+1} + 1 / 2)`. -/
theorem lemma_precondition {d M : ℕ} (hd : 1 ≤ d) (hM : 3 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) {i : ℕ} (hi2 : 2 ≤ i) (hiM : i ≤ M - 1) :
    uExt M (optGridStd d M β) (i - 1) ≤
      uExt M (optGridStd d M β) i * (optGammaSeq d M β ⟨i, by omega⟩ + 1 / 2) := by
  refine le_of_lt ?_
  by_cases hi_pen : i ≤ M - 2
  · have hγ_ge : 1 / 2 ≤ optGammaSeq d M β ⟨i, by omega⟩ :=
      (optGammaSeq_penult_ge_half hd hM hβ0 hβ1).trans
        (antitone_optGammaSeq hd (by omega : 1 ≤ M) hβ0 (Fin.mk_le_mk.mpr hi_pen))
    exact uExt_prev_lt_of_half_le hd hM hβ0 (by omega) (by omega) hγ_ge
  · have hi_eq : i = M - 1 := by omega
    subst hi_eq
    by_cases hM6 : M ≤ 6
    · rw [show M - 1 - 1 = M - 2 by omega]
      have hγ920 := optGammaSeq_last_ge_nine_twentieths hd hM hβ0 hβ1
      have hcases : M = 3 ∨ M = 4 ∨ M = 5 ∨ M = 6 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;>
        exact apply_direct_last_of_lb hd (by omega) hβ0 hβ1 le_rfl (by norm_num) hγ920
          (by simp only [geomPoly_def, geomPolyDeriv_def,
            Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · by_cases hd2 : 2 ≤ d
      · exact uExt_prev_lt_of_half_le hd hM hβ0 (i := M - 1) (by omega) (by omega)
          (optGammaSeq_last_ge_half_of_d_ge_two hd2 (by omega) hβ0 hβ1)
      · have hd_eq : d = 1 := by omega
        subst hd_eq
        by_cases hM10 : 10 ≤ M
        · exact uExt_prev_lt_of_half_le le_rfl hM hβ0 (i := M - 1) (by omega) (by omega)
            (optGammaSeq_last_ge_half_of_ten_le le_rfl hM10 hβ0 hβ1)
        · rw [show M - 1 - 1 = M - 2 by omega]
          have hcases : M = 7 ∨ M = 8 ∨ M = 9 := by omega
          rcases hcases with rfl | rfl | rfl
          · exact apply_direct_last_of_lb le_rfl (by omega) hβ0 hβ1 (by norm_num) (by norm_num)
              (optGammaSeq_last_d1_seven hβ0 hβ1)
              (by simp only [geomPoly_def, geomPolyDeriv_def,
                Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
          · exact apply_direct_last_of_lb le_rfl (by omega) hβ0 hβ1 (by norm_num) (by norm_num)
              (optGammaSeq_last_d1_eight hβ0 hβ1)
              (by simp only [geomPoly_def, geomPolyDeriv_def,
                Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
          · exact apply_direct_last_of_lb le_rfl (by omega) hβ0 hβ1 (by norm_num) (by norm_num)
              (optGammaSeq_last_d1_nine hβ0 hβ1)
              (by simp only [geomPoly_def, geomPolyDeriv_def,
                Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

end MainPrecondition

end Papers.arxiv_2511_03708
