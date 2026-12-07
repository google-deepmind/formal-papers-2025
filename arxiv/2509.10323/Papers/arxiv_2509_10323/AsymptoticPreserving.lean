module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hélène Hivert and Tino Laidin,
   "Numerical analysis of the large deviation regime of a kinetic equation with a nonlocal
   Hamilton-Jacobi limit", arXiv:2509.10323 (v1), https://arxiv.org/abs/2509.10323.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2509_10323.Schemes

/-!
# Asymptotic-Preserving Stability and $\varepsilon \to 0$ Limit

Formalizes Section 3 and Theorem 2.1 of `arXiv:2509.10323v1`.

## Source correspondence (`article_APNLHJ.tex`)
- Lemma 3.1: `semiTVPhi_eq_equilibrium`, `semiTVMu_eq_equilibrium`,
  `velQuad_invHopfCole_semiTVPhi_eq`.
- Lemma 3.2 (compiled; the source Maximum Principle lemma is suppressed in the compiled PDF):
  `semiTV_mono`, `semiTV_translate`, `semiTV_add_const`.
- Corollary 3.3 (compiled): `semiTVPhi_abs_sub_sq_le`, `semiTVMu_abs_add_mul_log_le`,
  `semiTVPhi_lipschitzWith`, `semiTV_bounds_succ`.
- Lemma 3.4 (compiled): `exists_nat_abs_le_of_semiTVPhi_eq_semiTVMin`.
- Remark 1: `fullAP_eq_equilibrium`, `fullAP_mono`, `fullAP_translate`,
  `fullAP_add_const`, `fullAP_abs_sub_sq_le`, `fullAPMu_abs_add_mul_log_le`, `fullAP_lipschitz`,
  `fullAP_bounds_succ`, `exists_nat_abs_le_of_fullAPPhi_eq_fullMin`.
- Theorem 2.1: `tendsto_semiTV_limitSemiTV`, `tendsto_fullAP_limitFull`.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2509_10323

open NumericalAnalysis

section GenericStepHelpers
private lemma invHopfCole_le_iff {ε a b : ℝ} (hε : 0 < ε) :
    invHopfCole ε a ≤ invHopfCole ε b ↔ b ≤ a := by
  simp only [invHopfCole_apply, Real.exp_le_exp, neg_div, neg_le_neg_iff,
    div_le_div_iff_of_pos_right hε]
private lemma exp_neg_div_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : Real.exp (-a / b) ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hb.le)
private lemma summable_invHopfCole_of_quadLower {ε dv M : ℝ} (hε : 0 < ε) (hdv : dv ≠ 0)
    {u : ℤ → ℝ} (hu : ∀ j : ℤ, -M + (velNode dv j) ^ 2 / 2 ≤ u j) :
    Summable (fun j : ℤ ↦ invHopfCole ε (u j) * dv) := .of_norm_bounded
  ((summable_discGaussianConst hε hdv).abs.mul_left (Real.exp (M / ε))) fun j ↦ by
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (invHopfCole_pos _ _),
      abs_of_pos (Real.exp_pos _), ← mul_assoc, invHopfCole_apply, ← Real.exp_add] using
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((div_le_div_of_nonneg_right
        (by linarith [hu j] : -u j ≤ M - (velNode dv j) ^ 2 / 2) hε.le).trans_eq (by ring)))
        (abs_nonneg dv)
private lemma ciInf_add_const {ι : Type*} [Nonempty ι] {u : ι → ℝ} (hb : BddBelow (Set.range u))
    (K : ℝ) : (⨅ j, (u j + K)) = (⨅ j, u j) + K :=
  let ⟨c, hc⟩ := hb; le_antisymm (sub_le_iff_le_add.mp (le_ciInf fun j ↦ sub_le_iff_le_add.mpr
    (ciInf_le ⟨c + K, by rintro _ ⟨k, rfl⟩; linarith [hc ⟨k, rfl⟩]⟩ j)))
    (le_ciInf fun j ↦ by linarith [ciInf_le ⟨c, hc⟩ j])
private def stepMuVal (ε dv : ℝ) (u : ℤ → ℝ) : ℝ :=
  (⨅ j : ℤ, u j) - ε * Real.log (velQuad dv (fun j ↦ Real.exp (-(u j - ⨅ k : ℤ, u k) / ε)))
private def stepPhiVal (ε dt dv a μVal : ℝ) (j : ℤ) : ℝ :=
  let b := (velNode dv j) ^ 2 / 2 + μVal; let M := min (a + dt) b
  M - ε * Real.log (discGaussianConst ε dv * Real.exp (-(a + dt - M) / ε) +
    (1 - Real.exp (-dt / ε)) * Real.exp (-(b - M) / ε)) + ε * Real.log (discGaussianConst ε dv)
private lemma invHopfCole_stepMuVal {ε dv M : ℝ} (hε : 0 < ε) (hdv : 0 < dv) {u : ℤ → ℝ}
    (hu : ∀ j : ℤ, -M + (velNode dv j) ^ 2 / 2 ≤ u j) :
    invHopfCole ε (stepMuVal ε dv u) = velQuad dv (fun j ↦ invHopfCole ε (u j)) := by
  let m := ⨅ j : ℤ, u j; let Q := velQuad dv (fun j ↦ invHopfCole ε (u j))
  have hQ := lt_of_lt_of_le (mul_pos (invHopfCole_pos _ _) hdv) (le_velQuad_of_nonneg hdv.le
    (summable_invHopfCole_of_quadLower hε hdv.ne' hu) (fun _ ↦ (invHopfCole_pos _ _).le) 0)
  have hq : velQuad dv (fun j ↦ Real.exp (-(u j - m) / ε)) = Real.exp (m / ε) * Q := by
    rw [← velQuad_const_mul]; congr 1; ext j; rw [invHopfCole_apply, ← Real.exp_add]; congr 1; ring
  rw [stepMuVal, invHopfCole_apply, hq, show -(m - ε * Real.log (Real.exp (m / ε) * Q)) / ε =
      -(m / ε) + Real.log (Real.exp (m / ε) * Q) by field_simp [hε.ne']; ring, Real.exp_add,
    Real.exp_log (mul_pos (Real.exp_pos _) hQ), Real.exp_neg,
    inv_mul_cancel_left₀ (Real.exp_pos _).ne']
private lemma invHopfCole_stepPhiVal {ε dt dv : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv)
    (a μVal : ℝ) (j : ℤ) : invHopfCole ε (stepPhiVal ε dt dv a μVal j) =
    Real.exp (-dt / ε) * invHopfCole ε a + (1 - Real.exp (-dt / ε)) * invHopfCole ε
      ((velNode dv j) ^ 2 / 2 + μVal + ε * Real.log (discGaussianConst ε dv)) := by
  have h := invHopfCole_semiTVStepPhi hε hdt hdv (fun _ _ ↦ a) (fun _ ↦ μVal) j 0
  simp only [semiTVStepPhi_apply, semiTVCapM_apply] at h; rw [stepPhiVal, h]
  simp only [invHopfCole_apply, show -((velNode dv j) ^ 2 / 2 + μVal + ε * Real.log
    (discGaussianConst ε dv)) / ε = -Real.log (discGaussianConst ε dv) + -(velNode dv j) ^ 2 /
    (2 * ε) + -μVal / ε by field_simp [hε.ne']; ring, Real.exp_add, Real.exp_neg,
    Real.exp_log (discGaussianConst_pos hε hdv)]; ring
private lemma stepPhiVal_bounds {ε dt dv : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv)
    (a μVal : ℝ) (j : ℤ) :
    let β := (velNode dv j) ^ 2 / 2 + μVal + ε * Real.log (discGaussianConst ε dv)
    min a β ≤ stepPhiVal ε dt dv a μVal j ∧ stepPhiVal ε dt dv a μVal j ≤ max a β := by
  intro β; have h1 := (Real.exp_pos (-dt / ε)).le
  have h2 := sub_nonneg.mpr (exp_neg_div_le_one hdt hε)
  have hy := invHopfCole_stepPhiVal hε hdt hdv a μVal j
  rcases le_total a β with h | h <;> have hc := (invHopfCole_le_iff hε).mpr h <;>
    [rw [min_eq_left h, max_eq_right h]; rw [min_eq_right h, max_eq_left h]] <;>
    exact ⟨(invHopfCole_le_iff hε).mp (by rw [hy]; nlinarith),
      (invHopfCole_le_iff hε).mp (by rw [hy]; nlinarith)⟩
private lemma stepPhiVal_mono {ε dt dv : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv)
    {a₁ a₂ μ₁ μ₂ : ℝ} {j : ℤ} (ha : a₁ ≤ a₂) (hμ : μ₁ ≤ μ₂) :
    stepPhiVal ε dt dv a₁ μ₁ j ≤ stepPhiVal ε dt dv a₂ μ₂ j := by
  rw [← invHopfCole_le_iff hε, invHopfCole_stepPhiVal hε hdt hdv, invHopfCole_stepPhiVal hε hdt hdv]
  have h1 := (Real.exp_pos (-dt / ε)).le; have h2 := sub_nonneg.mpr (exp_neg_div_le_one hdt hε)
  have hb : (velNode dv j) ^ 2 / 2 + μ₁ + ε * Real.log (discGaussianConst ε dv) ≤
      (velNode dv j) ^ 2 / 2 + μ₂ + ε * Real.log (discGaussianConst ε dv) := by linarith
  nlinarith [(invHopfCole_le_iff hε).mpr ha, (invHopfCole_le_iff hε).mpr hb]
private lemma stepMuVal_mono {ε dv M : ℝ} (hε : 0 < ε) (hdv : 0 < dv) {u w : ℤ → ℝ}
    (hu : ∀ j : ℤ, -M + (velNode dv j) ^ 2 / 2 ≤ u j) (hle : ∀ j : ℤ, u j ≤ w j) :
    stepMuVal ε dv u ≤ stepMuVal ε dv w := by
  rw [← invHopfCole_le_iff hε, invHopfCole_stepMuVal hε hdv hu,
    invHopfCole_stepMuVal hε hdv fun j ↦ (hu j).trans (hle j)]
  exact velQuad_mono hdv.le (summable_invHopfCole_of_quadLower hε hdv.ne' fun j ↦ (hu j).trans
    (hle j)) (summable_invHopfCole_of_quadLower hε hdv.ne' hu)
    fun j ↦ (invHopfCole_le_iff hε).mpr (hle j)
private lemma stepMuVal_quad_shift (ε dv C : ℝ) :
    stepMuVal ε dv (fun j ↦ C + (velNode dv j) ^ 2 / 2) =
      C - ε * Real.log (discGaussianConst ε dv) := by
  have hi : (⨅ j : ℤ, C + (velNode dv j) ^ 2 / 2) = C := le_antisymm ((ciInf_le
    (bddBelow_of_quadratic_lower_bound (dv := dv) fun _ ↦ le_rfl) 0).trans_eq (by
    rw [velNode_zero]; ring)) (le_ciInf fun j ↦ by linarith [sq_nonneg (velNode dv j)])
  simp only [stepMuVal, hi, add_sub_cancel_left, show ∀ j : ℤ, -((velNode dv j) ^ 2 / 2) / ε =
    -(velNode dv j) ^ 2 / (2 * ε) by intro j; ring, ← discGaussianConst_apply]
private lemma stepMuVal_abs_add_log_le {ε dv M : ℝ} (hε : 0 < ε) (hdv : 0 < dv) {u : ℤ → ℝ}
    (hu : ∀ j : ℤ, |u j - (velNode dv j) ^ 2 / 2| ≤ M) :
    |stepMuVal ε dv u + ε * Real.log (discGaussianConst ε dv)| ≤ M := by
  have hlb j := le_sub_iff_add_le.mp (abs_le.mp (hu j)).1
  have hlo := (stepMuVal_quad_shift ε dv (-M)).symm.trans_le
    (stepMuVal_mono (M := M) hε hdv (fun _ ↦ le_rfl) hlb)
  have hhi := (stepMuVal_mono (M := M) hε hdv hlb
    fun j ↦ sub_le_iff_le_add.mp (abs_le.mp (hu j)).2).trans_eq (stepMuVal_quad_shift ε dv M)
  exact abs_le.mpr ⟨by linarith, by linarith⟩
private lemma stepMuVal_add_const (ε dv : ℝ) {u : ℤ → ℝ} (hb : BddBelow (Set.range u)) (K : ℝ) :
    stepMuVal ε dv (fun j ↦ u j + K) = stepMuVal ε dv u + K := by
  simp only [stepMuVal, ciInf_add_const hb K, add_sub_add_right_eq_sub]; ring
private lemma stepPhiVal_add_const (ε dt dv a μVal K : ℝ) (j : ℤ) :
    stepPhiVal ε dt dv (a + K) (μVal + K) j = stepPhiVal ε dt dv a μVal j + K := by
  simp only [stepPhiVal, add_right_comm a K dt, ← add_assoc ((velNode dv j) ^ 2 / 2) μVal K,
    min_add_add_right, add_sub_add_right_eq_sub]; ring
private lemma exists_nat_abs_le_of_quad_bounds {dv M : ℝ} (hdv : 0 < dv) :
    ∃ J : ℕ, ∀ {u : ℤ → ℝ}, (∀ j : ℤ, |u j - (velNode dv j) ^ 2 / 2| ≤ M) →
      (∃ j₀ : ℤ, u j₀ = ⨅ j : ℤ, u j) ∧ (∀ j : ℤ, u j = (⨅ k : ℤ, u k) → j.natAbs ≤ J) := by
  refine ⟨Nat.ceil (4 * max M 0 / dv ^ 2), fun {u} hu ↦ ?_⟩
  have hlb j := le_sub_iff_add_le.mp (abs_le.mp (hu j)).1
  refine ⟨(exists_ciInf_eq_of_quadratic_lower_bound hdv.ne' hlb).imp fun _ h ↦ h.symm,
    fun j hj ↦ by_contra fun hgt ↦ ?_⟩
  have hm := (ciInf_le (bddBelow_of_quadratic_lower_bound hlb) 0).trans
    (by simpa [velNode_zero] using (abs_le.mp (hu 0)).2 : u 0 ≤ M)
  have hlt : 4 * max M 0 / dv ^ 2 < (j : ℝ) ^ 2 := by
    rw [← Int.cast_pow, ← Int.natAbs_sq, Int.cast_pow, Int.cast_natCast]
    exact (Nat.le_ceil _).trans_lt <| lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_of_not_le hgt))
      (by exact_mod_cast Nat.le_self_pow (by decide) _)
  have hvj : (velNode dv j) ^ 2 = (j : ℝ) ^ 2 * dv ^ 2 := by
    simp only [velNode_apply, uniformGridNode_apply]; ring
  linarith [(div_lt_iff₀ (sq_pos_of_ne_zero hdv.ne')).mp hlt, hlb j, le_max_left M 0]
private def muErrConst (dv M : ℝ) : ℝ :=
  max |Real.log dv| |Real.log (Real.exp (2 * M) * discGaussianConst 1 dv)|
private def phiErrConst (dt dv : ℝ) : ℝ :=
  max |Real.log (min dv (1 - Real.exp (-dt)))| |Real.log (Real.sqrt (2 * Real.pi) + dv + 1)| +
    max |Real.log dv| |Real.log (Real.sqrt (2 * Real.pi) + dv)|
private lemma abs_log_le_max_of_mem_Icc {a b x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    |Real.log x| ≤ max |Real.log a| |Real.log b| :=
  abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (Real.log_le_log ha hax)),
    (Real.log_le_log (ha.trans_le hax) hxb).trans ((le_abs_self _).trans (le_max_right _ _))⟩
private lemma abs_min_sub_min_le {a a' b b' δ : ℝ} (ha : |a - a'| ≤ δ) (hb : |b - b'| ≤ δ) :
    |min a b - min a' b'| ≤ δ := by
  rw [abs_le] at ha hb ⊢
  have h1 := le_min (by linarith [min_le_left a' b'] : min a' b' - δ ≤ a)
    (by linarith [min_le_right a' b'] : min a' b' - δ ≤ b)
  have h2 := le_min (by linarith [min_le_left a b] : min a b - δ ≤ a')
    (by linarith [min_le_right a b] : min a b - δ ≤ b')
  exact ⟨by linarith, by linarith⟩
private lemma abs_iInf_sub_iInf_le {u w : ℤ → ℝ} {δ : ℝ} (hu : BddBelow (Set.range u))
    (hw : BddBelow (Set.range w)) (h : ∀ j, |u j - w j| ≤ δ) : |(⨅ j, u j) - ⨅ j, w j| ≤ δ := by
  have h1 : (⨅ j, u j) - δ ≤ ⨅ j, w j := le_ciInf fun j ↦
    sub_le_iff_le_add'.mpr ((ciInf_le hu j).trans (by linarith [(abs_le.mp (h j)).2]))
  have h2 : (⨅ j, w j) - δ ≤ ⨅ j, u j := le_ciInf fun j ↦
    sub_le_iff_le_add'.mpr ((ciInf_le hw j).trans (by linarith [(abs_le.mp (h j)).1]))
  exact abs_le.mpr ⟨by linarith, by linarith⟩
private lemma stepMuVal_sub_iInf_le {dv M ε : ℝ} (hdv : 0 < dv) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    {u : ℤ → ℝ} (hu : ∀ j : ℤ, |u j - (velNode dv j) ^ 2 / 2| ≤ M) :
    |stepMuVal ε dv u - ⨅ j : ℤ, u j| ≤ ε * muErrConst dv M := by
  let m := ⨅ j : ℤ, u j; have hlb j := le_sub_iff_add_le.mp (abs_le.mp (hu j)).1
  have hbdd := bddBelow_of_quadratic_lower_bound hlb
  obtain ⟨j₀, hj₀⟩ := exists_ciInf_eq_of_quadratic_lower_bound hdv.ne' hlb
  have hm : m ≤ M := (ciInf_le hbdd 0).trans (by simpa [velNode_zero] using (abs_le.mp (hu 0)).2)
  have hpt j : Real.exp (-(u j - m) / ε) * dv ≤
      Real.exp (2 * M) * (Real.exp (-(velNode dv j) ^ 2 / (2 * 1)) * dv) := by
    rw [← mul_assoc, ← Real.exp_add]; refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (((div_le_iff₀ hε.1).mpr (by nlinarith [hε.2, ciInf_le hbdd j] :
        -(u j - m) ≤ -(u j - m) * ε)).trans (by linarith [hlb j]))) hdv.le
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_pos _).le hdv.le) hpt
    ((summable_discGaussianConst one_pos hdv.ne').mul_left _)
  have hlo := le_velQuad_of_nonneg hdv.le hsum (fun _ ↦ (Real.exp_pos _).le) j₀
  rw [← hj₀, sub_self, neg_zero, zero_div, Real.exp_zero, one_mul] at hlo
  rw [stepMuVal, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hε.1]
  exact mul_le_mul_of_nonneg_left (abs_log_le_max_of_mem_Icc hdv hlo <| by
    simpa only [velQuad_apply, tsum_mul_left, discGaussianConst_apply] using
      hsum.tsum_le_tsum hpt ((summable_discGaussianConst one_pos hdv.ne').mul_left _)) hε.1.le
private lemma stepPhiVal_sub_min_le {dt dv ε : ℝ} (hdt : 0 < dt) (hdv : 0 < dv)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (a μVal : ℝ) (j : ℤ) :
    |stepPhiVal ε dt dv a μVal j - min (a + dt) ((velNode dv j) ^ 2 / 2 + μVal)| ≤
      ε * phiErrConst dt dv := by
  let b := (velNode dv j) ^ 2 / 2 + μVal; let M := min (a + dt) b; let c := discGaussianConst ε dv
  let S := c * Real.exp (-(a + dt - M) / ε) + (1 - Real.exp (-dt / ε)) * Real.exp (-(b - M) / ε)
  have hα := sub_nonneg.mpr (exp_neg_div_le_one hdt.le hε.1)
  have hS_hi : S ≤ Real.sqrt (2 * Real.pi) + dv + 1 := by
    have := Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos, hε.2] : 2 * Real.pi * ε ≤ 2 * Real.pi)
    linarith [discGaussianConst_le_sqrt_add hε.1 hdv, Real.exp_pos (-dt / ε),
      mul_le_of_le_one_right (discGaussianConst_pos hε.1 hdv).le (exp_neg_div_le_one
        (sub_nonneg.mpr (min_le_left (a + dt) b)) hε.1), mul_le_of_le_one_right hα
        (exp_neg_div_le_one (sub_nonneg.mpr (min_le_right (a + dt) b)) hε.1)]
  have hS_lo : min dv (1 - Real.exp (-dt)) ≤ S := by
    have h1m := sub_le_sub_left (Real.exp_le_exp.mpr
      ((div_le_iff₀ hε.1).mpr (by nlinarith [hε.2]) : -dt / ε ≤ -dt)) 1
    rcases le_total (a + dt) b with h | h
    · exact (min_le_left _ _).trans ((dv_le_discGaussianConst hε.1 hdv).trans <| by
        dsimp only [S]; rw [show -(a + dt - M) / ε = 0 by simp [M, min_eq_left h], Real.exp_zero]
        linarith [mul_nonneg hα (Real.exp_pos (-(b - M) / ε)).le])
    · exact (min_le_right _ _).trans (h1m.trans <| by
        dsimp only [S]; rw [show -(b - M) / ε = 0 by simp [M, min_eq_right h], Real.exp_zero]
        linarith [mul_nonneg (discGaussianConst_pos hε.1 hdv).le (Real.exp_pos (-(a+dt-M)/ε)).le])
  rw [show stepPhiVal ε dt dv a μVal j - M = -(ε * Real.log S) + ε * Real.log c by
    simp only [stepPhiVal, M, b, c, S]; ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_neg, abs_mul, abs_of_pos hε.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left (abs_log_le_max_of_mem_Icc
    (lt_min hdv (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hdt)))) hS_lo hS_hi)
    hε.1.le) (abs_mul_log_discGaussianConst_le hdv hε)).trans_eq (by simp only [phiErrConst]; ring)
private lemma tendstoUniformly_of_bound {α : Type*} {F : ℝ → α → ℝ} {f : α → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ y : α, |F ε y - f y| ≤ ε * C) :
    TendstoUniformly F f (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [Metric.tendstoUniformly_iff]; intro η hη; have hC1 : 0 < C + 1 := by linarith
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (div_pos hη hC1))] with ε hε y
  have h1 := (lt_div_iff₀ hC1).mp (hε.2.trans_le (min_le_right _ _))
  rw [Real.dist_eq, abs_sub_comm]
  exact (h ε ⟨hε.1, hε.2.le.trans (min_le_left _ _)⟩ y).trans_lt (by nlinarith [hε.1])
private lemma le_add_mul_abs_of_isKineticInitData {φ_in : ℝ → ℝ → ℝ} {M : ℝ} {L : NNReal}
    (hφ : IsKineticInitData φ_in M L) (d x v : ℝ) : φ_in x v ≤ φ_in (x + d) v + (L : ℝ) * |d| := by
  have h := (lipschitzWith_iff_dist_le_mul.mp (((isKineticInitData_iff ..).mp hφ).2.2 v)) x (x + d)
  rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right, sub_add_cancel_left, abs_neg] at h
  linarith [(abs_le.mp h).2]
end GenericStepHelpers

section UnifiedSchemes
private def IsStepOp (dv : ℝ) {ι : Type*} (T : (ι → ℤ → ℝ) → ι → ℤ → ℝ) : Prop :=
  (∀ ⦃φ ψ⦄, (∀ x j, φ x j ≤ ψ x j) → ∀ x j, T φ x j ≤ T ψ x j) ∧
  (∀ C x j, T (fun _ k ↦ C + (velNode dv k) ^ 2 / 2) x j = C + (velNode dv j) ^ 2 / 2) ∧
  (∀ φ K x j, T (fun x' j' ↦ φ x' j' + K) x j = T φ x j + K)
private def genAPPhi (ε dt dv : ℝ) {ι : Type*} (T : (ι → ℤ → ℝ) → ι → ℤ → ℝ)
    (φ₀ : ι → ℤ → ℝ) : ℕ → ι → ℤ → ℝ
  | 0 => φ₀ | n + 1 => fun x j ↦ stepPhiVal ε dt dv (T (genAPPhi ε dt dv T φ₀ n) x j)
      (stepMuVal ε dv (T (genAPPhi ε dt dv T φ₀ n) x)) j
private def genAPMu (ε dt dv : ℝ) {ι : Type*} (T : (ι → ℤ → ℝ) → ι → ℤ → ℝ)
    (φ₀ : ι → ℤ → ℝ) : ℕ → ι → ℝ
  | 0 => fun x ↦ ⨅ j, T φ₀ x j | n + 1 => fun x ↦ stepMuVal ε dv (T (genAPPhi ε dt dv T φ₀ n) x)
private def genLimPhi (dt dv : ℝ) {ι : Type*} (T : (ι → ℤ → ℝ) → ι → ℤ → ℝ)
    (φ₀ : ι → ℤ → ℝ) : ℕ → ι → ℤ → ℝ
  | 0 => φ₀ | n + 1 => fun x j ↦ min (T (genLimPhi dt dv T φ₀ n) x j + dt)
      ((velNode dv j) ^ 2 / 2 + ⨅ k, T (genLimPhi dt dv T φ₀ n) x k)
private def genLimMu (dt dv : ℝ) {ι : Type*} (T : (ι → ℤ → ℝ) → ι → ℤ → ℝ)
    (φ₀ : ι → ℤ → ℝ) : ℕ → ι → ℝ
  | 0 => fun x ↦ ⨅ j, T φ₀ x j | n + 1 => fun x ↦ ⨅ j, T (genLimPhi dt dv T φ₀ n) x j
variable {ε dt dv M : ℝ} {ι : Type*} {T : (ι → ℤ → ℝ) → ι → ℤ → ℝ}
private lemma stepOp_quad_lower (hT : IsStepOp dv T) {φ : ι → ℤ → ℝ}
    (hφ : ∀ x j, -M + (velNode dv j) ^ 2 / 2 ≤ φ x j) (x : ι) (j : ℤ) :
    -M + (velNode dv j) ^ 2 / 2 ≤ T φ x j := (hT.2.1 (-M) x j).symm.trans_le (hT.1 hφ x j)
private lemma stepOp_abs_sub_sq_le (hT : IsStepOp dv T) {φ : ι → ℤ → ℝ}
    (hφ : ∀ x j, |φ x j - (velNode dv j) ^ 2 / 2| ≤ M) (x : ι) (j : ℤ) :
    |T φ x j - (velNode dv j) ^ 2 / 2| ≤ M := abs_le.mpr ⟨le_sub_iff_add_le.mpr
  (stepOp_quad_lower hT (fun a k ↦ le_sub_iff_add_le.mp (abs_le.mp (hφ a k)).1) x j),
  sub_le_iff_le_add.mpr ((hT.1 (fun a k ↦ sub_le_iff_le_add.mp (abs_le.mp (hφ a k)).2) x j
    ).trans_eq (hT.2.1 M x j))⟩
private lemma genAPPhi_quad_lower (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv) (hT : IsStepOp dv T)
    {φ₀ : ι → ℤ → ℝ} (hφ₀ : ∀ x j, -M + (velNode dv j) ^ 2 / 2 ≤ φ₀ x j) :
    ∀ n x j, -M + (velNode dv j) ^ 2 / 2 ≤ genAPPhi ε dt dv T φ₀ n x j
  | 0, x, j => hφ₀ x j
  | n + 1, x, j =>
    have hTn := stepOp_quad_lower hT (genAPPhi_quad_lower hε hdt hdv hT hφ₀ n)
    have hlo := (stepMuVal_quad_shift ε dv (-M)).symm.trans_le
      (stepMuVal_mono (M := M) hε hdv (fun _ ↦ le_rfl) (hTn x))
    (le_min (hTn x j) (by linarith)).trans (stepPhiVal_bounds hε hdt hdv _ _ j).1
private lemma genAP_eq_equilibrium (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv)
    (hT : IsStepOp dv T) (n : ℕ) :
    (∀ x j, genAPPhi ε dt dv T (fun _ k ↦ (velNode dv k) ^ 2 / 2) n x j =
        (velNode dv j) ^ 2 / 2) ∧ (∀ x, genAPMu ε dt dv T (fun _ k ↦
        (velNode dv k) ^ 2 / 2) (n + 1) x = -ε * Real.log (discGaussianConst ε dv)) := by
  let e₀ : ℤ → ℝ := fun k ↦ (velNode dv k) ^ 2 / 2
  have hTeq {φ} (h : ∀ x k, φ x k = e₀ k) x : T φ x = e₀ :=
    funext fun k ↦ by rw [funext₂ h]; simpa only [zero_add] using hT.2.1 0 x k
  have hμ0 : stepMuVal ε dv e₀ = -ε * Real.log (discGaussianConst ε dv) := by
    simpa only [zero_add, zero_sub, neg_mul] using stepMuVal_quad_shift ε dv 0
  have hφ : ∀ m x j, genAPPhi ε dt dv T (fun _ ↦ e₀) m x j = e₀ j := fun m ↦ by
    induction m with
    | zero => exact fun _ _ ↦ rfl
    | succ m ih =>
      intro x j; dsimp only [genAPPhi]; rw [hTeq ih x, hμ0]
      have hb := stepPhiVal_bounds hε hdt hdv (e₀ j) (-ε * Real.log (discGaussianConst ε dv)) j
      dsimp only [e₀] at hb ⊢
      rw [show (velNode dv j) ^ 2 / 2 + -ε * Real.log (discGaussianConst ε dv) +
        ε * Real.log (discGaussianConst ε dv) = (velNode dv j) ^ 2 / 2 by ring,
        min_self, max_self] at hb; exact le_antisymm hb.2 hb.1
  exact ⟨hφ n, fun x ↦ by dsimp only [genAPMu]; rw [hTeq (hφ n) x, hμ0]⟩
private lemma genAP_mono (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv) (hT : IsStepOp dv T)
    {φ₀ ψ₀ : ι → ℤ → ℝ} (hφ₀ : ∀ x j, -M + (velNode dv j) ^ 2 / 2 ≤ φ₀ x j)
    (hle : ∀ x j, φ₀ x j ≤ ψ₀ x j) : ∀ n : ℕ,
    (∀ x, genAPMu ε dt dv T φ₀ n x ≤ genAPMu ε dt dv T ψ₀ n x) ∧
    (∀ x j, genAPPhi ε dt dv T φ₀ n x j ≤ genAPPhi ε dt dv T ψ₀ n x j)
  | 0 => ⟨fun x ↦ ciInf_mono (bddBelow_of_quadratic_lower_bound (stepOp_quad_lower hT hφ₀ x))
      (hT.1 hle x), hle⟩
  | n + 1 =>
    have ih := genAP_mono hε hdt hdv hT hφ₀ hle n
    have hμ x := stepMuVal_mono hε hdv (stepOp_quad_lower hT (genAPPhi_quad_lower hε hdt hdv hT
      hφ₀ n) x) (hT.1 ih.2 x)
    ⟨hμ, fun x j ↦ stepPhiVal_mono hε hdt hdv (hT.1 ih.2 x j) (hμ x)⟩
private lemma genAP_translate (ε dt dv : ℝ) (T : (ι → ℤ → ℝ) → ι → ℤ → ℝ) (σ : ι → ι)
    (hTσ : ∀ φ x j, T (fun x' j' ↦ φ (σ x') j') x j = T φ (σ x) j) {φ₀ ψ₀ : ι → ℤ → ℝ}
    (hψ₀ : ∀ x j, ψ₀ x j = φ₀ (σ x) j) : ∀ n : ℕ,
    (∀ x, genAPMu ε dt dv T ψ₀ n x = genAPMu ε dt dv T φ₀ n (σ x)) ∧
    (∀ x j, genAPPhi ε dt dv T ψ₀ n x j = genAPPhi ε dt dv T φ₀ n (σ x) j)
  | 0 => ⟨fun x ↦ by simp only [genAPMu, show ψ₀ = fun x' j' ↦ φ₀ (σ x') j' from funext₂ hψ₀,
      hTσ], hψ₀⟩
  | n + 1 =>
    have hT x : T (genAPPhi ε dt dv T ψ₀ n) x = T (genAPPhi ε dt dv T φ₀ n) (σ x) :=
      funext fun j ↦ by rw [funext₂ (genAP_translate ε dt dv T σ hTσ hψ₀ n).2, hTσ]
    ⟨fun x ↦ by dsimp only [genAPMu]; rw [hT x], fun x j ↦ by dsimp only [genAPPhi]; rw [hT x]⟩
private lemma genAP_add_const (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv) (hT : IsStepOp dv T)
    {φ₀ ψ₀ : ι → ℤ → ℝ} (hφ₀ : ∀ x j, -M + (velNode dv j) ^ 2 / 2 ≤ φ₀ x j) (K : ℝ)
    (hψ₀ : ∀ x j, ψ₀ x j = φ₀ x j + K) : ∀ n : ℕ, (∀ x, genAPMu ε dt dv T ψ₀ n x =
      genAPMu ε dt dv T φ₀ n x + K) ∧ (∀ x j, genAPPhi ε dt dv T ψ₀ n x j =
        genAPPhi ε dt dv T φ₀ n x j + K)
  | 0 => ⟨fun x ↦ by simp only [genAPMu, funext fun j ↦ show T ψ₀ x j = T φ₀ x j + K by
      rw [funext₂ hψ₀, hT.2.2]]; exact ciInf_add_const (bddBelow_of_quadratic_lower_bound
      (stepOp_quad_lower hT hφ₀ x)) K, hψ₀⟩
  | n + 1 =>
    have ih := genAP_add_const hε hdt hdv hT hφ₀ K hψ₀ n
    have hTn x : T (genAPPhi ε dt dv T ψ₀ n) x = fun j ↦ T (genAPPhi ε dt dv T φ₀ n) x j + K :=
      funext fun j ↦ by rw [funext₂ ih.2, hT.2.2]
    have hμ x : genAPMu ε dt dv T ψ₀ (n + 1) x = genAPMu ε dt dv T φ₀ (n + 1) x + K := by
      simp only [genAPMu, hTn x]; exact stepMuVal_add_const ε dv (bddBelow_of_quadratic_lower_bound
        (stepOp_quad_lower hT (genAPPhi_quad_lower hε hdt hdv hT hφ₀ n) x)) K
    ⟨hμ, fun x j ↦ by dsimp only [genAPPhi]; rw [congrFun (hTn x) j, show stepMuVal ε dv _ =
        genAPMu ε dt dv T ψ₀ (n + 1) x from rfl, hμ x]; exact stepPhiVal_add_const _ _ _ _ _ K j⟩
private lemma genAP_abs_sub_le (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv) [AddCommGroup ι]
    (hT : IsStepOp dv T) (hTσ : ∀ (d : ι) φ x j, T (fun x' j' ↦ φ (x' + d) j') x j = T φ (x + d) j)
    (φ₀ : ι → ℤ → ℝ) (hφ₀ : ∀ x j, -M + (velNode dv j) ^ 2 / 2 ≤ φ₀ x j) (K : ι → ℝ)
    (hKe : ∀ d, K (-d) = K d) (hsh : ∀ d x j, φ₀ x j ≤ φ₀ (x + d) j + K d)
    (n : ℕ) (x₁ x₂ : ι) (j : ℤ) :
    |genAPPhi ε dt dv T φ₀ n x₁ j - genAPPhi ε dt dv T φ₀ n x₂ j| ≤ K (x₂ - x₁) := by
  have hle a d : genAPPhi ε dt dv T φ₀ n a j - genAPPhi ε dt dv T φ₀ n (a + d) j ≤ K d := by
    have hm := (genAP_mono hε hdt hdv hT hφ₀ (hsh d) n).2 a j
    have ha := (genAP_add_const hε hdt hdv hT (φ₀ := fun x' j' ↦ φ₀ (x' + d) j')
      (fun x' j' ↦ hφ₀ (x' + d) j') (K d) (fun _ _ ↦ rfl) n).2 a j
    have ht := (genAP_translate ε dt dv T (fun x' ↦ x' + d) (hTσ d) (φ₀ := φ₀)
      (fun _ _ ↦ rfl) n).2 a j; linarith
  have h1 := hle x₁ (x₂ - x₁); have h2 := hle x₂ (x₁ - x₂)
  rw [add_sub_cancel] at h1; rw [add_sub_cancel, ← neg_sub x₂ x₁, hKe] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩
private lemma genAP_bounds_of_abs_le (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv)
    (hT : IsStepOp dv T) {φ₀ : ι → ℤ → ℝ} (hφ₀ : ∀ x j, |φ₀ x j - (velNode dv j) ^ 2 / 2| ≤ M)
    (n : ℕ) : (∀ x j, |genAPPhi ε dt dv T φ₀ n x j - (velNode dv j) ^ 2 / 2| ≤ M) ∧
    (∀ x, |genAPMu ε dt dv T φ₀ (n + 1) x + ε * Real.log (discGaussianConst ε dv)| ≤ M) ∧
    (∀ x, |genAPMu ε dt dv T φ₀ n x| ≤ M + |ε * Real.log (discGaussianConst ε dv)|) := by
  have hφ : ∀ m x j, |genAPPhi ε dt dv T φ₀ m x j - (velNode dv j) ^ 2 / 2| ≤ M := fun m ↦ by
    induction m with
    | zero => exact hφ₀
    | succ m ih =>
      intro x j; let μ := stepMuVal ε dv (T (genAPPhi ε dt dv T φ₀ m) x)
      have hμ := abs_le.mp (stepMuVal_abs_add_log_le hε hdv (stepOp_abs_sub_sq_le hT ih x))
      have hu := abs_le.mp (stepOp_abs_sub_sq_le hT ih x j)
      have hb := stepPhiVal_bounds hε hdt hdv (T (genAPPhi ε dt dv T φ₀ m) x j) μ j
      dsimp only at hb; dsimp only [genAPPhi]
      exact abs_le.mpr ⟨le_sub_iff_add_le.mpr ((le_min (by linarith [hu.1])
          (by linarith [hμ.1])).trans hb.1), sub_le_iff_le_add.mpr (hb.2.trans
          (max_le (by linarith [hu.2]) (by linarith [hμ.2])))⟩
  have hμ m x := stepMuVal_abs_add_log_le hε hdv (stepOp_abs_sub_sq_le hT (hφ m) x)
  refine ⟨hφ n, hμ n, fun x ↦ ?_⟩; cases n with
  | zero =>
    have hTn := stepOp_abs_sub_sq_le hT hφ₀ x
    have hlb j := le_sub_iff_add_le.mp (abs_le.mp (hTn j)).1
    exact (abs_le.mpr ⟨le_ciInf fun j ↦ by linarith [hlb j, sq_nonneg (velNode dv j)],
      (ciInf_le (bddBelow_of_quadratic_lower_bound hlb) 0).trans
        (by simpa [velNode_zero] using (abs_le.mp (hTn 0)).2)⟩).trans
      (le_add_of_nonneg_right (abs_nonneg _))
  | succ m =>
    have hm := abs_le.mp (hμ m x)
    have hca := abs_le.mp (le_rfl : |ε * Real.log (discGaussianConst ε dv)| ≤ _)
    dsimp only [genAPMu]; exact abs_le.mpr ⟨by linarith, by linarith⟩
private lemma genAP_tendsto_genLim (hdt : 0 < dt) (hdv : 0 < dv) (hT : IsStepOp dv T)
    (hTd : ∀ {δ : ℝ} {φ ψ : ι → ℤ → ℝ}, (∀ x j, |φ x j - ψ x j| ≤ δ) →
      ∀ x j, |T φ x j - T ψ x j| ≤ δ) (φ₀ : ι → ℤ → ℝ)
    (hφ₀ : ∀ x j, |φ₀ x j - (velNode dv j) ^ 2 / 2| ≤ M) (n : ℕ) :
    TendstoUniformly (fun ε ↦ genAPMu ε dt dv T φ₀ n) (genLimMu dt dv T φ₀ n)
      (nhdsWithin 0 (Set.Ioi 0)) ∧
    TendstoUniformly (fun ε (p : ι × ℤ) ↦ genAPPhi ε dt dv T φ₀ n p.1 p.2)
      (fun p : ι × ℤ ↦ genLimPhi dt dv T φ₀ n p.1 p.2) (nhdsWithin 0 (Set.Ioi 0)) := by
  have hLimLb : ∀ m x j, -M + (velNode dv j) ^ 2 / 2 ≤ genLimPhi dt dv T φ₀ m x j := fun m ↦ by
    induction m with
    | zero => exact fun x j ↦ le_sub_iff_add_le.mp (abs_le.mp (hφ₀ x j)).1
    | succ m ih => exact fun x j ↦ le_min (by linarith [stepOp_quad_lower hT ih x j]) (by
      linarith [le_ciInf fun k ↦ le_trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _)
        zero_le_two)) (stepOp_quad_lower hT ih x k)])
  have hCμ : 0 ≤ muErrConst dv M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hCφ : 0 ≤ phiErrConst dt dv := add_nonneg
    (le_trans (abs_nonneg _) (le_max_left _ _)) (le_trans (abs_nonneg _) (le_max_left _ _))
  let C := muErrConst dv M + phiErrConst dt dv
  have hb : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ m,
      (∀ x, |genAPMu ε dt dv T φ₀ m x - genLimMu dt dv T φ₀ m x| ≤ ε * ((m : ℝ) * C)) ∧
      (∀ x j, |genAPPhi ε dt dv T φ₀ m x j - genLimPhi dt dv T φ₀ m x j| ≤ ε * ((m : ℝ) * C)) := by
    intro ε hε m; let Φ := genAPPhi ε dt dv T φ₀; let Ψ := genLimPhi dt dv T φ₀
    let Mε := genAPMu ε dt dv T φ₀; let M₀ := genLimMu dt dv T φ₀
    induction m with
    | zero => simp only [genAPMu, genLimMu, genAPPhi, genLimPhi, sub_self, abs_zero,
        Nat.cast_zero, zero_mul, mul_zero, le_refl, implies_true, and_self]
    | succ m ih =>
      let δ := ε * ((m : ℝ) * C)
      have hμ x : |Mε (m + 1) x - M₀ (m + 1) x| ≤ ε * muErrConst dv M + δ := by
        have hu := stepOp_abs_sub_sq_le hT (genAP_bounds_of_abs_le hε.1 hdt.le hdv hT hφ₀ m).1 x
        exact (abs_sub_le _ (⨅ j : ℤ, T (Φ m) x j) _).trans (add_le_add (stepMuVal_sub_iInf_le hdv
          hε hu) (abs_iInf_sub_iInf_le (bddBelow_of_quadratic_lower_bound (dv := dv) (C := -M)
            fun j ↦ le_sub_iff_add_le.mp (abs_le.mp (hu j)).1)
            (bddBelow_of_quadratic_lower_bound (stepOp_quad_lower hT (hLimLb m) x)) (hTd ih.2 x)))
      refine ⟨fun x ↦ (hμ x).trans (by push_cast; nlinarith [hε.1]), fun x j ↦ ?_⟩
      have ha : |T (Φ m) x j + dt - (T (Ψ m) x j + dt)| ≤ ε * muErrConst dv M + δ := by
        rw [add_sub_add_right_eq_sub]; exact le_add_of_nonneg_of_le (mul_nonneg hε.1.le hCμ)
          (hTd ih.2 x j)
      have hb' : |(velNode dv j) ^ 2 / 2 + Mε (m + 1) x - ((velNode dv j) ^ 2 / 2 + M₀ (m + 1) x)|
          ≤ ε * muErrConst dv M + δ := by rw [add_sub_add_left_eq_sub]; exact hμ x
      exact ((abs_sub_le _ (min (T (Φ m) x j + dt) ((velNode dv j) ^ 2 / 2 + Mε (m + 1) x)) _
        ).trans (add_le_add (stepPhiVal_sub_min_le hdt hdv hε _ _ j)
          (abs_min_sub_min_le ha hb'))).trans_eq (by dsimp only [δ, C]; push_cast; ring)
  have hCn : 0 ≤ (n : ℝ) * C := mul_nonneg (Nat.cast_nonneg n) (add_nonneg hCμ hCφ)
  exact ⟨tendstoUniformly_of_bound hCn fun ε hε x ↦ (hb ε hε n).1 x,
    tendstoUniformly_of_bound hCn fun ε hε p ↦ (hb ε hε n).2 p.1 p.2⟩
end UnifiedSchemes

section SemiDiscreteStability
private def semiOp (dt dv : ℝ) (φ : ℝ → ℤ → ℝ) (x : ℝ) (j : ℤ) : ℝ := φ (x - dt * velNode dv j) j
private def semiInit (dv : ℝ) (φ_in : ℝ → ℝ → ℝ) (x : ℝ) (j : ℤ) : ℝ := φ_in x (velNode dv j)
private lemma semiOp_stepOp (dt dv : ℝ) : IsStepOp dv (semiOp dt dv) :=
  ⟨fun _ _ h _ _ ↦ h _ _, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
private lemma semiTV_eq_genAP (ε dt dv : ℝ) (φ_in : ℝ → ℝ → ℝ) : ∀ n,
    semiTVMu ε dt dv φ_in n = genAPMu ε dt dv (semiOp dt dv) (semiInit dv φ_in) n ∧
    ∀ j x, semiTVPhi ε dt dv φ_in n j x = genAPPhi ε dt dv (semiOp dt dv) (semiInit dv φ_in) n x j
  | 0 => ⟨funext fun _ ↦ by
      simp [semiTVMu_zero, semiTVInitMu_apply, genAPMu, semiOp, semiInit],
      fun _ _ ↦ by simp [semiTVPhi_zero, semiTVInitPhi_apply, genAPPhi, semiInit]⟩
  | n + 1 =>
    have h := (semiTV_eq_genAP ε dt dv φ_in n).2
    have hμ : semiTVMu ε dt dv φ_in (n + 1) = _ := funext fun _ ↦ by
      simp only [semiTVMu_succ, semiTVStepMu_apply, semiTVMin_apply, h]; rfl
    ⟨hμ, fun _ _ ↦ by simp only [semiTVPhi_succ, semiTVStepPhi_apply, semiTVCapM_apply, h, hμ]; rfl⟩

/-- Equilibrium preservation for $\varphi_j^{\varepsilon, n}$ (`lem:WBeps`). -/
theorem semiTVPhi_eq_equilibrium {ε dt dv : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv)
    (n : ℕ) (j : ℤ) (x : ℝ) :
    semiTVPhi ε dt dv (fun _ v ↦ v ^ 2 / 2) n j x = (velNode dv j) ^ 2 / 2 :=
  (semiTV_eq_genAP ..).2 j x ▸ (genAP_eq_equilibrium hε hdt hdv (semiOp_stepOp dt dv) n).1 x j

/-- Equilibrium value of $\mu^{\varepsilon, n+1}$ (`lem:WBeps`). -/
theorem semiTVMu_eq_equilibrium {ε dt dv : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv)
    (n : ℕ) (x : ℝ) :
    semiTVMu ε dt dv (fun _ v ↦ v ^ 2 / 2) (n + 1) x = -ε * Real.log (discGaussianConst ε dv) :=
  (congrFun (semiTV_eq_genAP ..).1 x).trans
    ((genAP_eq_equilibrium hε hdt hdv (semiOp_stepOp dt dv) n).2 x)

/-- Monotonicity of $\mathcal{S}^\varepsilon_{\Delta t, \Delta v}$ (`lem:MonoTransConstEps`). -/
theorem semiTV_mono {ε dt dv M : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv)
    {φ_in ψ_in : ℝ → ℝ → ℝ} (hφ : ∀ x v, -M + v ^ 2 / 2 ≤ φ_in x v)
    (hle : ∀ x v, φ_in x v ≤ ψ_in x v) (n : ℕ) :
    (∀ x, semiTVMu ε dt dv φ_in n x ≤ semiTVMu ε dt dv ψ_in n x) ∧
    (∀ j x, semiTVPhi ε dt dv φ_in n j x ≤ semiTVPhi ε dt dv ψ_in n j x) :=
  have h := genAP_mono hε hdt hdv (semiOp_stepOp dt dv) (φ₀ := semiInit dv φ_in)
    (ψ₀ := semiInit dv ψ_in) (fun x _ ↦ hφ x _) (fun x _ ↦ hle x _) n
  by simp only [(semiTV_eq_genAP ..).1, (semiTV_eq_genAP ..).2]; exact ⟨h.1, fun j x ↦ h.2 x j⟩

/-- Spatial translation invariance (`lem:MonoTransConstEps`). -/
theorem semiTV_translate (ε dt dv : ℝ) {φ_in ψ_in : ℝ → ℝ → ℝ} (y : ℝ)
    (hψ : ∀ x v, ψ_in x v = φ_in (x + y) v) (n : ℕ) :
    (∀ x, semiTVMu ε dt dv ψ_in n x = semiTVMu ε dt dv φ_in n (x + y)) ∧
    (∀ j x, semiTVPhi ε dt dv ψ_in n j x = semiTVPhi ε dt dv φ_in n j (x + y)) :=
  have h := genAP_translate ε dt dv (semiOp dt dv) (fun x ↦ x + y) (fun _ _ _ ↦ by
    simp only [semiOp]; congr 1; ring) (φ₀ := semiInit dv φ_in) (ψ₀ := semiInit dv ψ_in)
    (fun x _ ↦ hψ x _) n
  by simp only [(semiTV_eq_genAP ..).1, (semiTV_eq_genAP ..).2]; exact ⟨h.1, fun j x ↦ h.2 x j⟩

/-- Constant commutation (`lem:MonoTransConstEps`). -/
theorem semiTV_add_const {ε dt dv M : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv)
    {φ_in ψ_in : ℝ → ℝ → ℝ} (hφ : ∀ x v, -M + v ^ 2 / 2 ≤ φ_in x v) (K : ℝ)
    (hψ : ∀ x v, ψ_in x v = φ_in x v + K) (n : ℕ) :
    (∀ x, semiTVMu ε dt dv ψ_in n x = semiTVMu ε dt dv φ_in n x + K) ∧
    (∀ j x, semiTVPhi ε dt dv ψ_in n j x = semiTVPhi ε dt dv φ_in n j x + K) :=
  have h := genAP_add_const hε hdt hdv (semiOp_stepOp dt dv) (φ₀ := semiInit dv φ_in)
    (ψ₀ := semiInit dv ψ_in) (fun x _ ↦ hφ x _) K (fun x _ ↦ hψ x _) n
  by simp only [(semiTV_eq_genAP ..).1, (semiTV_eq_genAP ..).2]; exact ⟨h.1, fun j x ↦ h.2 x j⟩

/-- Uniform quadratic $L^\infty$ bound for $\varphi_j^{\varepsilon, n}(x) - v_j^2 / 2$. -/
theorem semiTVPhi_abs_sub_sq_le {ε dt dv M : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv)
    {φ_in : ℝ → ℝ → ℝ} (hφ : ∀ x v, |φ_in x v - v ^ 2 / 2| ≤ M) (n : ℕ) (j : ℤ) (x : ℝ) :
    |semiTVPhi ε dt dv φ_in n j x - (velNode dv j) ^ 2 / 2| ≤ M :=
  (semiTV_eq_genAP ..).2 j x ▸ (genAP_bounds_of_abs_le hε hdt hdv (semiOp_stepOp dt dv)
    (fun x _ ↦ hφ x _) n).1 x j

/-- $L^\infty$ bound for $\mu^{\varepsilon, n+1}(x) + \varepsilon \ln(c^\varepsilon_{\Delta v})$. -/
theorem semiTVMu_abs_add_mul_log_le {ε dt dv M : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv)
    {φ_in : ℝ → ℝ → ℝ} (hφ : ∀ x v, |φ_in x v - v ^ 2 / 2| ≤ M) (n : ℕ) (x : ℝ) :
    |semiTVMu ε dt dv φ_in (n + 1) x + ε * Real.log (discGaussianConst ε dv)| ≤ M := by
  rw [(semiTV_eq_genAP ..).1]
  exact (genAP_bounds_of_abs_le hε hdt hdv (semiOp_stepOp dt dv) (fun x _ ↦ hφ x _) n).2.1 x

/-- Spatial $L$-Lipschitz propagation (`cor:LipBoundEps`). -/
theorem semiTVPhi_lipschitzWith {ε dt dv M : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv)
    {L : NNReal} {φ_in : ℝ → ℝ → ℝ} (hφ : IsKineticInitData φ_in M L) (n : ℕ) (j : ℤ) :
    LipschitzWith L (fun x ↦ semiTVPhi ε dt dv φ_in n j x - (velNode dv j) ^ 2 / 2) :=
  lipschitzWith_iff_dist_le_mul.mpr fun x₁ x₂ ↦ by
    have hφ_bdd := ((isKineticInitData_iff ..).mp hφ).2.1
    rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right, (semiTV_eq_genAP ..).2,
      (semiTV_eq_genAP ..).2, abs_sub_comm x₁ x₂]
    exact genAP_abs_sub_le (M := M) hε hdt hdv (semiOp_stepOp dt dv) (fun _ _ _ _ ↦ by
      simp only [semiOp]; congr 1; ring) (semiInit dv φ_in)
      (fun x k ↦ le_sub_iff_add_le.mp (abs_le.mp (hφ_bdd x (velNode dv k))).1)
      (fun d ↦ (L : ℝ) * |d|) (fun _ ↦ by rw [abs_neg])
      (fun d x k ↦ le_add_mul_abs_of_isKineticInitData hφ d x (velNode dv k)) n x₁ x₂ j

/-- Propagation of uniform $L^\infty$ and spatial $L$-Lipschitz bounds along
$\mathcal{S}^\varepsilon_{\Delta t, \Delta v}$ for `n + 1 ≥ 1` (`cor:LipBoundEps`). -/
theorem semiTV_bounds_succ {ε dt dv M : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv)
    {L : NNReal} {φ_in : ℝ → ℝ → ℝ} (hφ : IsKineticInitData φ_in M L) (n : ℕ) :
    (∀ j : ℤ, ∀ x : ℝ, |semiTVPhi ε dt dv φ_in (n + 1) j x - (velNode dv j) ^ 2 / 2| ≤ M) ∧
      (∀ x : ℝ, |semiTVMu ε dt dv φ_in (n + 1) x + ε * Real.log (discGaussianConst ε dv)| ≤ M) ∧
      (∀ j : ℤ, LipschitzWith L
        (fun x ↦ semiTVPhi ε dt dv φ_in (n + 1) j x - (velNode dv j) ^ 2 / 2)) :=
  let hb := ((isKineticInitData_iff ..).mp hφ).2.1
  ⟨semiTVPhi_abs_sub_sq_le hε hdt hdv hb (n + 1),
   semiTVMu_abs_add_mul_log_le hε hdt hdv hb n,
   semiTVPhi_lipschitzWith hε hdt hdv hφ (n + 1)⟩

/-- Localization of velocity minimizers (`lem:LocMinimaEps`). -/
theorem exists_nat_abs_le_of_semiTVPhi_eq_semiTVMin {dt dv M : ℝ} (hdt : 0 ≤ dt) (hdv : 0 < dv)
    {φ_in : ℝ → ℝ → ℝ} (hφ : ∀ x v, |φ_in x v - v ^ 2 / 2| ≤ M) :
    ∃ J : ℕ, ∀ (ε : ℝ), 0 < ε → ∀ (n : ℕ) (x : ℝ),
      (∃ j₀ : ℤ, semiTVPhi ε dt dv φ_in n j₀ (x - dt * velNode dv j₀) =
          semiTVMin dt dv (semiTVPhi ε dt dv φ_in n) x) ∧
      (∀ j : ℤ, semiTVPhi ε dt dv φ_in n j (x - dt * velNode dv j) =
          semiTVMin dt dv (semiTVPhi ε dt dv φ_in n) x → j.natAbs ≤ J) :=
  let ⟨J, hJ⟩ := exists_nat_abs_le_of_quad_bounds (M := M) hdv
  ⟨J, fun _ hε n x ↦ by rw [semiTVMin_apply]; exact hJ fun j ↦
    semiTVPhi_abs_sub_sq_le hε hdt hdv hφ n j _⟩

/-- Exact discrete mass conservation of the inverse Hopf–Cole transform. -/
theorem velQuad_invHopfCole_semiTVPhi_eq {ε dt dv M : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt)
    (hdv : 0 < dv) {φ_in : ℝ → ℝ → ℝ} (hφ : ∀ x v, |φ_in x v - v ^ 2 / 2| ≤ M)
    (n : ℕ) (x : ℝ) :
    velQuad dv (fun j ↦ invHopfCole ε (semiTVPhi ε dt dv φ_in (n + 1) j x)) =
      invHopfCole ε (semiTVMu ε dt dv φ_in (n + 1) x) := by
  let α := Real.exp (-dt / ε); let μ := invHopfCole ε (semiTVMu ε dt dv φ_in (n + 1) x)
  let c := discGaussianConst ε dv; let φn := semiTVPhi ε dt dv φ_in n
  have hs1 := (summable_invHopfCole_of_quadLower (M := M) hε hdv.ne' fun j ↦ le_sub_iff_add_le.mp
    (abs_le.mp (semiTVPhi_abs_sub_sq_le hε hdt hdv hφ n j (x - dt * velNode dv j))).1).mul_left α
  have hs2 := (summable_discGaussianConst hε hdv.ne').mul_left ((1 - α) * c⁻¹ * μ)
  have hq : velQuad dv (fun j ↦ invHopfCole ε (φn j (x - dt * velNode dv j))) = μ := by
    dsimp only [μ, φn]; rw [semiTVMu_succ]
    exact (invHopfCole_semiTVStepMu hε hdv (semiTVPhi_abs_sub_sq_le hε hdt hdv hφ n) x).symm
  rw [show (fun j ↦ invHopfCole ε (semiTVPhi ε dt dv φ_in (n + 1) j x)) = fun j ↦
      α * invHopfCole ε (φn j (x - dt * velNode dv j)) +
        ((1 - α) * c⁻¹ * μ) * Real.exp (-(velNode dv j) ^ 2 / (2 * ε)) from funext fun j ↦ by
      rw [semiTVPhi_succ, invHopfCole_semiTVStepPhi hε hdt hdv]; dsimp only [α, μ, c, φn]; ring,
    velQuad_add (by simpa only [mul_assoc] using hs1) (by simpa only [mul_assoc] using hs2),
    velQuad_const_mul, velQuad_const_mul, ← discGaussianConst_apply, hq,
    show α * μ + (1 - α) * c⁻¹ * μ * c = α * μ + (1 - α) * μ * (c * c⁻¹) by ring,
    mul_inv_cancel₀ (discGaussianConst_pos hε hdv).ne']; ring
end SemiDiscreteStability

section FullyDiscreteStability
private def fullInit (dx dv : ℝ) (φ_in : ℝ → ℝ → ℝ) (i j : ℤ) : ℝ :=
  φ_in (posNode dx i) (velNode dv j)
private lemma posNode_add (dx : ℝ) (i k : ℤ) :
    posNode dx (i + k) = posNode dx i + posNode dx k := by
  simp only [posNode_apply, uniformGridNode_apply, Int.cast_add]; ring
private lemma ti_stepOp (dt dx dv : ℝ) : IsStepOp dv (transportInterp dt dx dv) :=
  ⟨fun _ _ h ↦ transportInterp_mono dt dx dv h, fun C ↦ transportInterp_const_pos dt dx dv
    (fun k ↦ C + (velNode dv k) ^ 2 / 2), transportInterp_add_const dt dx dv⟩
private lemma transportInterp_sub_le {dt dx dv δ : ℝ} {φ ψ : ℤ → ℤ → ℝ}
    (h : ∀ i j, |φ i j - ψ i j| ≤ δ) (i j : ℤ) :
    |transportInterp dt dx dv φ i j - transportInterp dt dx dv ψ i j| ≤ δ := by
  let α := interpWeight dt dx dv j; let k := footIndex dt dx dv i j
  have h0 := interpWeight_nonneg dt dx dv j; have h1 := one_sub_interpWeight_nonneg dt dx dv j
  simp only [transportInterp_apply]; rw [show α * φ k j + (1 - α) * φ (k - 1) j -
    (α * ψ k j + (1 - α) * ψ (k - 1) j) = α * (φ k j - ψ k j) + (1 - α) *
      (φ (k - 1) j - ψ (k - 1) j) by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1]
  linarith [mul_le_mul_of_nonneg_left (h k j) h0, mul_le_mul_of_nonneg_left (h (k - 1) j) h1]
private lemma fullAP_eq_genAP (ε dt dx dv : ℝ) (φ_in : ℝ → ℝ → ℝ) : ∀ n,
    fullAPMu ε dt dx dv φ_in n = genAPMu ε dt dv (transportInterp dt dx dv) (fullInit dx dv φ_in) n
    ∧ fullAPPhi ε dt dx dv φ_in n =
      genAPPhi ε dt dv (transportInterp dt dx dv) (fullInit dx dv φ_in) n
  | 0 => ⟨funext fun _ ↦ by
      simp [fullAPMu_zero, fullInitMu_apply, fullMin_apply, genAPMu, fullInit],
      funext₂ fun _ _ ↦ by simp [fullAPPhi_zero, fullInitPhi_apply, genAPPhi, fullInit]⟩
  | n + 1 => have ⟨_, h⟩ := fullAP_eq_genAP ε dt dx dv φ_in n
    ⟨funext fun _ ↦ by simp only [fullAPMu_succ, fullStepMu_apply, fullMin_apply, h]; rfl,
     funext₂ fun _ _ ↦ by simp only [fullAPPhi_succ, fullStepPhi_apply, fullCapM_apply, h,
       fullAPMu_succ, fullStepMu_apply, fullMin_apply]; rfl⟩

/-- Equilibrium preservation for $\mathcal{S}^\varepsilon$ (`rem:convEpsFull`). -/
theorem fullAP_eq_equilibrium {ε dt dx dv : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv)
    (n : ℕ) : (∀ i j : ℤ, fullAPPhi ε dt dx dv (fun _ v ↦ v ^ 2 / 2) n i j =
      (velNode dv j) ^ 2 / 2) ∧ (∀ i : ℤ, fullAPMu ε dt dx dv (fun _ v ↦ v ^ 2 / 2) (n + 1) i =
        -ε * Real.log (discGaussianConst ε dv)) :=
  (fullAP_eq_genAP ..).1 ▸ (fullAP_eq_genAP ..).2 ▸
    genAP_eq_equilibrium hε hdt hdv (ti_stepOp dt dx dv) n

/-- Monotonicity of $\mathcal{S}^\varepsilon$ (`rem:convEpsFull`). -/
theorem fullAP_mono {ε dt dx dv M : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv)
    {φ_in ψ_in : ℝ → ℝ → ℝ} (hφ : ∀ x v, -M + v ^ 2 / 2 ≤ φ_in x v)
    (hle : ∀ x v, φ_in x v ≤ ψ_in x v) (n : ℕ) :
    (∀ i, fullAPMu ε dt dx dv φ_in n i ≤ fullAPMu ε dt dx dv ψ_in n i) ∧
    (∀ i j, fullAPPhi ε dt dx dv φ_in n i j ≤ fullAPPhi ε dt dx dv ψ_in n i j) := by
  simp only [(fullAP_eq_genAP ..).1, (fullAP_eq_genAP ..).2]
  exact genAP_mono hε hdt hdv (ti_stepOp dt dx dv) (fun i _ ↦ hφ _ _) (fun i _ ↦ hle _ _) n

/-- Grid-shift translation invariance of $\mathcal{S}^\varepsilon$ (`rem:convEpsFull`). -/
theorem fullAP_translate (ε dt dx dv : ℝ) {φ_in ψ_in : ℝ → ℝ → ℝ} (k : ℤ)
    (hψ : ∀ x v, ψ_in x v = φ_in (x + posNode dx k) v) (n : ℕ) :
    (∀ i, fullAPMu ε dt dx dv ψ_in n i = fullAPMu ε dt dx dv φ_in n (i + k)) ∧
    (∀ i j, fullAPPhi ε dt dx dv ψ_in n i j = fullAPPhi ε dt dx dv φ_in n (i + k) j) := by
  simp only [(fullAP_eq_genAP ..).1, (fullAP_eq_genAP ..).2]
  exact genAP_translate ε dt dv (transportInterp dt dx dv) (fun i ↦ i + k)
    (fun φ i j ↦ transportInterp_shift dt dx dv φ k i j) (φ₀ := fullInit dx dv φ_in)
    (ψ₀ := fullInit dx dv ψ_in) (fun i j ↦ by dsimp only [fullInit]; rw [hψ, posNode_add]) n

/-- Constant commutation of $\mathcal{S}^\varepsilon$ (`rem:convEpsFull`). -/
theorem fullAP_add_const {ε dt dx dv M : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv)
    {φ_in ψ_in : ℝ → ℝ → ℝ} (hφ : ∀ x v, -M + v ^ 2 / 2 ≤ φ_in x v) (K : ℝ)
    (hψ : ∀ x v, ψ_in x v = φ_in x v + K) (n : ℕ) :
    (∀ i, fullAPMu ε dt dx dv ψ_in n i = fullAPMu ε dt dx dv φ_in n i + K) ∧
    (∀ i j, fullAPPhi ε dt dx dv ψ_in n i j = fullAPPhi ε dt dx dv φ_in n i j + K) := by
  simp only [(fullAP_eq_genAP ..).1, (fullAP_eq_genAP ..).2]
  exact genAP_add_const hε hdt hdv (ti_stepOp dt dx dv) (fun i _ ↦ hφ _ _) K (fun i _ ↦ hψ _ _) n

/-- $L^\infty$ bound for $\varphi_{ij}^{\varepsilon, n} - v_j^2 / 2$ (`rem:convEpsFull`). -/
theorem fullAP_abs_sub_sq_le {ε dt dx dv M : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv)
    {φ_in : ℝ → ℝ → ℝ} (hφ : ∀ x v, |φ_in x v - v ^ 2 / 2| ≤ M) (n : ℕ) (i j : ℤ) :
    |fullAPPhi ε dt dx dv φ_in n i j - (velNode dv j) ^ 2 / 2| ≤ M := by
  rw [(fullAP_eq_genAP ..).2]
  exact (genAP_bounds_of_abs_le hε hdt hdv (ti_stepOp dt dx dv) (fun i _ ↦ hφ _ _) n).1 i j

/-- $L^\infty$ bound for $\mu_i^{\varepsilon, n+1} + \varepsilon \ln(c^\varepsilon_{\Delta v})$
(`rem:convEpsFull`). -/
theorem fullAPMu_abs_add_mul_log_le {ε dt dx dv M : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv)
    {φ_in : ℝ → ℝ → ℝ} (hφ : ∀ x v, |φ_in x v - v ^ 2 / 2| ≤ M) (n : ℕ) (i : ℤ) :
    |fullAPMu ε dt dx dv φ_in (n + 1) i + ε * Real.log (discGaussianConst ε dv)| ≤ M := by
  rw [(fullAP_eq_genAP ..).1]
  exact (genAP_bounds_of_abs_le hε hdt hdv (ti_stepOp dt dx dv) (fun i _ ↦ hφ _ _) n).2.1 i

/-- Discrete spatial $L$-Lipschitz regularity of $\mathcal{S}^\varepsilon$ (`rem:convEpsFull`). -/
theorem fullAP_lipschitz {ε dt dx dv M : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv)
    {L : NNReal} {φ_in : ℝ → ℝ → ℝ} (hφ : IsKineticInitData φ_in M L) (n : ℕ) (i₁ i₂ j : ℤ) :
    |fullAPPhi ε dt dx dv φ_in n i₁ j - fullAPPhi ε dt dx dv φ_in n i₂ j| ≤
      (L : ℝ) * |posNode dx i₁ - posNode dx i₂| := by
  have hφ_bdd := ((isKineticInitData_iff ..).mp hφ).2.1
  have hd : posNode dx (i₂ - i₁) = -(posNode dx i₁ - posNode dx i₂) := by
    simp only [posNode_apply, uniformGridNode_apply, Int.cast_sub]; ring
  rw [(fullAP_eq_genAP ..).2, ← abs_neg (posNode dx i₁ - posNode dx i₂), ← hd]
  exact genAP_abs_sub_le (M := M) hε hdt hdv (ti_stepOp dt dx dv)
    (fun k φ i j ↦ transportInterp_shift dt dx dv φ k i j) (fullInit dx dv φ_in)
    (fun i m ↦ le_sub_iff_add_le.mp (abs_le.mp (hφ_bdd (posNode dx i) (velNode dv m))).1)
    (fun k ↦ (L : ℝ) * |posNode dx k|)
    (fun k ↦ by simp only [posNode_apply, uniformGridNode_apply, Int.cast_neg, neg_mul, abs_neg])
    (fun k i m ↦ by simpa only [fullInit, posNode_add] using
      le_add_mul_abs_of_isKineticInitData hφ (posNode dx k) (posNode dx i) (velNode dv m)) n i₁ i₂ j

/-- Propagation of uniform $L^\infty$ and discrete spatial $L$-Lipschitz bounds along
$\mathcal{S}^\varepsilon$ for `n + 1 ≥ 1` (`rem:convEpsFull`). -/
theorem fullAP_bounds_succ {ε dt dx dv M : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv)
    {L : NNReal} {φ_in : ℝ → ℝ → ℝ} (hφ : IsKineticInitData φ_in M L) (n : ℕ) :
    (∀ i j : ℤ, |fullAPPhi ε dt dx dv φ_in (n + 1) i j - (velNode dv j) ^ 2 / 2| ≤ M) ∧
      (∀ i : ℤ, |fullAPMu ε dt dx dv φ_in (n + 1) i +
          ε * Real.log (discGaussianConst ε dv)| ≤ M) ∧
      (∀ i₁ i₂ j : ℤ, |fullAPPhi ε dt dx dv φ_in (n + 1) i₁ j -
          fullAPPhi ε dt dx dv φ_in (n + 1) i₂ j| ≤ (L : ℝ) * |posNode dx i₁ - posNode dx i₂|) :=
  let hb := ((isKineticInitData_iff ..).mp hφ).2.1
  ⟨fullAP_abs_sub_sq_le hε hdt hdv hb (n + 1),
   fullAPMu_abs_add_mul_log_le hε hdt hdv hb n,
   fullAP_lipschitz hε hdt hdv hφ (n + 1)⟩

/-- Localization of velocity minimizers in $\mathcal{S}^\varepsilon$ (`rem:convEpsFull`). -/
theorem exists_nat_abs_le_of_fullAPPhi_eq_fullMin {dt dx dv M : ℝ} (hdt : 0 ≤ dt) (hdv : 0 < dv)
    {φ_in : ℝ → ℝ → ℝ} (hφ : ∀ x v, |φ_in x v - v ^ 2 / 2| ≤ M) :
    ∃ J : ℕ, ∀ (ε : ℝ), 0 < ε → ∀ (n : ℕ) (i : ℤ),
      (∃ j₀ : ℤ, transportInterp dt dx dv (fullAPPhi ε dt dx dv φ_in n) i j₀ =
          fullMin dt dx dv (fullAPPhi ε dt dx dv φ_in n) i) ∧
      (∀ j : ℤ, transportInterp dt dx dv (fullAPPhi ε dt dx dv φ_in n) i j =
          fullMin dt dx dv (fullAPPhi ε dt dx dv φ_in n) i → j.natAbs ≤ J) :=
  let ⟨J, hJ⟩ := exists_nat_abs_le_of_quad_bounds (M := M) hdv
  ⟨J, fun _ hε n i ↦ by rw [fullMin_apply]; exact hJ (stepOp_abs_sub_sq_le (ti_stepOp dt dx dv)
    (fullAP_abs_sub_sq_le (dx := dx) hε hdt hdv hφ n) i)⟩
end FullyDiscreteStability

section AsymptoticPreservingLimit
private lemma limitSemiTV_eq_genLim (dt dv : ℝ) (φ_in : ℝ → ℝ → ℝ) : ∀ n,
    limitSemiTVMu dt dv φ_in n = genLimMu dt dv (semiOp dt dv) (semiInit dv φ_in) n ∧
    ∀ j x, limitSemiTVPhi dt dv φ_in n j x = genLimPhi dt dv (semiOp dt dv) (semiInit dv φ_in) n x j
  | 0 => ⟨funext fun _ ↦ by
      simp [limitSemiTVMu_zero, semiTVInitMu_apply, genLimMu, semiOp, semiInit],
      fun _ _ ↦ by simp [limitSemiTVPhi_zero, semiTVInitPhi_apply, genLimPhi, semiInit]⟩
  | n + 1 => have ⟨_, h⟩ := limitSemiTV_eq_genLim dt dv φ_in n
    ⟨funext fun _ ↦ by
       simp only [limitSemiTVMu_succ, limitSemiTVStepMu_apply, semiTVMin_apply, h]; rfl,
     fun _ _ ↦ by simp only [limitSemiTVPhi_succ, limitSemiTVStepPhi_apply, semiTVCapM_apply, h,
       limitSemiTVMu_succ, limitSemiTVStepMu_apply, semiTVMin_apply]; rfl⟩
private lemma limitFull_eq_genLim (dt dx dv : ℝ) (φ_in : ℝ → ℝ → ℝ) : ∀ n,
    limitFullMu dt dx dv φ_in n = genLimMu dt dv (transportInterp dt dx dv) (fullInit dx dv φ_in) n
    ∧ limitFullPhi dt dx dv φ_in n =
      genLimPhi dt dv (transportInterp dt dx dv) (fullInit dx dv φ_in) n
  | 0 => ⟨funext fun _ ↦ by
      simp [limitFullMu_zero, fullInitMu_apply, fullMin_apply, genLimMu, fullInit],
      funext₂ fun _ _ ↦ by simp [limitFullPhi_zero, fullInitPhi_apply, genLimPhi, fullInit]⟩
  | n + 1 => have ⟨_, h⟩ := limitFull_eq_genLim dt dx dv φ_in n
    ⟨funext fun _ ↦ by simp only [limitFullMu_succ, limitFullStepMu_apply, fullMin_apply, h]; rfl,
     funext₂ fun _ _ ↦ by simp only [limitFullPhi_succ, limitFullStepPhi_apply, fullCapM_apply, h,
       limitFullMu_succ, limitFullStepMu_apply, fullMin_apply]; rfl⟩

/-- Uniform convergence as $\varepsilon \to 0^+$ of $\mathcal{S}^\varepsilon_{\Delta t, \Delta v}$
towards $\mathcal{S}^0_{\Delta t, \Delta v}$ (`thm:AP`). -/
theorem tendsto_semiTV_limitSemiTV {dt dv M : ℝ} {L : NNReal} (hdt : 0 < dt) (hdv : 0 < dv)
    {φ_in : ℝ → ℝ → ℝ} (hφ : IsKineticInitData φ_in M L) (n : ℕ) :
    TendstoUniformly (fun ε ↦ semiTVMu ε dt dv φ_in n) (limitSemiTVMu dt dv φ_in n)
      (nhdsWithin 0 (Set.Ioi 0)) ∧
    TendstoUniformly (fun ε (p : ℤ × ℝ) ↦ semiTVPhi ε dt dv φ_in n p.1 p.2)
      (fun p : ℤ × ℝ ↦ limitSemiTVPhi dt dv φ_in n p.1 p.2) (nhdsWithin 0 (Set.Ioi 0)) := by
  have hφ_bdd := ((isKineticInitData_iff ..).mp hφ).2.1
  have hg := genAP_tendsto_genLim hdt hdv (semiOp_stepOp dt dv)
    (fun h _ _ ↦ h _ _) (semiInit dv φ_in) (fun x _ ↦ hφ_bdd x _) n
  simp only [(semiTV_eq_genAP _ dt dv φ_in n).1, (semiTV_eq_genAP _ dt dv φ_in n).2,
    (limitSemiTV_eq_genLim dt dv φ_in n).1, (limitSemiTV_eq_genLim dt dv φ_in n).2]
  exact ⟨hg.1, hg.2.comp (fun p : ℤ × ℝ ↦ (p.2, p.1))⟩

/-- Uniform convergence as $\varepsilon \to 0^+$ of $\mathcal{S}^\varepsilon$ towards
$\mathcal{S}^0$ (`thm:AP`), with fixed discretization parameters independent of $\varepsilon$. -/
theorem tendsto_fullAP_limitFull {dt dx dv M : ℝ} {L : NNReal} (hdt : 0 < dt) (hdv : 0 < dv)
    {φ_in : ℝ → ℝ → ℝ} (hφ : IsKineticInitData φ_in M L) (n : ℕ) :
    TendstoUniformly (fun ε ↦ fullAPMu ε dt dx dv φ_in n) (limitFullMu dt dx dv φ_in n)
      (nhdsWithin 0 (Set.Ioi 0)) ∧
    TendstoUniformly (fun ε (p : ℤ × ℤ) ↦ fullAPPhi ε dt dx dv φ_in n p.1 p.2)
      (fun p : ℤ × ℤ ↦ limitFullPhi dt dx dv φ_in n p.1 p.2) (nhdsWithin 0 (Set.Ioi 0)) := by
  have hφ_bdd := ((isKineticInitData_iff ..).mp hφ).2.1
  have hg := genAP_tendsto_genLim hdt hdv (ti_stepOp dt dx dv)
    (fun h ↦ transportInterp_sub_le h) (fullInit dx dv φ_in) (fun i _ ↦ hφ_bdd _ _) n
  simp only [(fullAP_eq_genAP _ dt dx dv φ_in n).1, (fullAP_eq_genAP _ dt dx dv φ_in n).2,
    (limitFull_eq_genLim dt dx dv φ_in n).1, (limitFull_eq_genLim dt dx dv φ_in n).2]
  exact hg
end AsymptoticPreservingLimit

end Papers.arxiv_2509_10323
