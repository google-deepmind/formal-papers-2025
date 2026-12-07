module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. E. M. Janssen, "Analysis of
   quantities determining the critical inverse temperature in the annealed Potts model with
   Pareto vertex weights", arXiv:2508.21409 (v3), https://arxiv.org/abs/2508.21409. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21409.Bounds

/-!
# The Homogeneous Case ($\tau \to \infty$) and Monotonicity Properties of $T(q) = t_{H,c}'$

Formalization of Section 8 (`\ref{e135}`–`\ref{e139}`) and the monotonicity and limiting
properties in Section 9 (`\ref{e143}`–`\ref{e170}`, Lemmas 9.1–9.3) of A. J. E. M. Janssen,
*Analysis of quantities determining the critical inverse temperature in the annealed Potts model
with Pareto vertex weights* (`arXiv:2508.21409v3`).
-/

@[expose] public section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Real Set Filter

namespace Papers.arxiv_2508_21409

private lemma strictAntiOn_Icc_hd (a b : ℝ) {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hneg : ∀ x ∈ Ioo a b, f' x < 0) :
    StrictAntiOn f (Icc a b) :=
  strictAntiOn_of_deriv_neg (convex_Icc a b)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hd x (Ioo_subset_Icc_self hx)).deriv]; exact hneg x hx

private lemma strictMonoOn_convex_hd {s : Set ℝ} (hs : Convex ℝ s) {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ s, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ interior s, 0 < f' x) :
    StrictMonoOn f s :=
  strictMonoOn_of_deriv_pos hs (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    fun x hx ↦ by rw [(hd x (interior_subset hx)).deriv]; exact hpos x hx

private lemma nonneg_twice_diff (f f' f'' : ℝ → ℝ) (hf0 : 0 ≤ f 0) (hf'0 : 0 ≤ f' 0)
    (hd1 : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x)
    (hd2 : ∀ x, 0 ≤ x → HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x, 0 < x → 0 ≤ f'' x) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have step : ∀ {g g' : ℝ → ℝ}, 0 ≤ g 0 → (∀ x, 0 ≤ x → HasDerivAt g (g' x) x) →
      (∀ x, 0 < x → 0 ≤ g' x) → ∀ x, 0 ≤ x → 0 ≤ g x := fun hg0 hdg hgp x hx ↦ by
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun z hz ↦ (hdg z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ by
        rw [interior_Ici] at hz; exact (hdg z hz.le).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by rw [interior_Ici] at hz; rw [(hdg z hz.le).deriv]; exact hgp z hz)
    linarith [hm (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx]
  exact step hf0 hd1 (fun _ hx ↦ step hf'0 hd2 hf'' _ hx.le) t ht

private lemma tendsto_sub_const_atTop (c : ℝ) : Tendsto (fun x : ℝ ↦ x - c) atTop atTop := by
  simpa [sub_eq_add_neg] using tendsto_id.atTop_add (tendsto_const_nhds (x := -c))

private lemma tendsto_sub_one_nhdsGT_two : Tendsto (fun q : ℝ ↦ q - 1) (𝓝[>] 2) (𝓝 1) := by
  have h := ((tendsto_id : Tendsto id (𝓝 (2 : ℝ)) (𝓝 2)).sub_const (1 : ℝ)).mono_left
    (nhdsWithin_le_nhds (s := Ioi (2 : ℝ)))
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at h; exact h

/-! ### Section 8: Homogeneous Criticality Functions (`\ref{e135}`–`\ref{e138}`) -/

/-- Homogeneous normalized expected response function $\mathcal{F}_{0,H}(t)$ (`\ref{e135}`). -/
noncomputable def homogF0 (q t : ℝ) : ℝ := (Real.exp t - 1) / (Real.exp t + q - 1)

/-- Homogeneous criticality potential $\mathcal{K}_H(t)$ (`\ref{e136}`). -/
noncomputable def homogK (q t : ℝ) : ℝ :=
  Real.log ((Real.exp t + q - 1) / q) - ((q + 1) / (2 * q)) * t +
    (1 / 2) * ((q - 1) / (Real.exp t + q - 1)) * t

@[simp] theorem homogK_zero (q : ℝ) : homogK q 0 = 0 := by simp [homogK]

/-- Specialization of $\mathcal{F}_0$ to the Dirac measure $\delta_1$ (`\ref{e135}`). -/
theorem annealedF0_dirac_one (q t : ℝ) : annealedF0 (Measure.dirac 1) q t = homogF0 q t := by
  rw [annealedF0_def]; simp [homogF0]

/-- Specialization of $\mathcal{K}$ to the Dirac measure $\delta_1$ (`\ref{e136}`). -/
theorem annealedK_dirac_one {q : ℝ} (hq : 1 < q) (t : ℝ) :
    annealedK (Measure.dirac 1) q t = homogK q t := by
  rw [annealedK_def, annealedF0_dirac_one]
  simp only [MeasureTheory.integral_dirac, mul_one, one_div, inv_one]; dsimp [homogF0, homogK]
  have ⟨hq0, hden⟩ : q ≠ 0 ∧ Real.exp t + q - 1 ≠ 0 :=
    ⟨by linarith, by have := Real.exp_pos t; linarith⟩
  field_simp; ring

private lemma hasDerivAt_exp_add (q t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp s + q - 1) (Real.exp t) t := by
  simpa [add_sub_assoc] using (Real.hasDerivAt_exp t).add_const (q - 1)

private lemma hasDerivAt_inv_exp_add {q : ℝ} (hq : 2 < q) (t : ℝ) :
    HasDerivAt (fun s ↦ 1 / (Real.exp s + q - 1))
      (-(Real.exp t / (Real.exp t + q - 1) ^ 2)) t := by
  have hden : Real.exp t + q - 1 ≠ 0 := by have := Real.exp_pos t; linarith
  exact (((hasDerivAt_exp_add q t).inv hden).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [one_div])).congr_deriv (by ring)

/-- Derivative of $\mathcal{K}_H(t)$ (`\ref{e137}`). -/
theorem hasDerivAt_homogK {q : ℝ} (hq : 2 < q) (t : ℝ) :
    HasDerivAt (homogK q) ((1 / 2) * (q - 1) * (1 / q - 1 / (Real.exp t + q - 1) -
      t * Real.exp t / (Real.exp t + q - 1) ^ 2)) t := by
  have ⟨hden, hq0⟩ : Real.exp t + q - 1 ≠ 0 ∧ q ≠ 0 :=
    ⟨by have := Real.exp_pos t; linarith, by linarith⟩
  have hden2 : (Real.exp t + q - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  have h1 := (((hasDerivAt_exp_add q t).div_const q).log (div_ne_zero hden hq0)).congr_deriv
    (div_div_div_cancel_right₀ hq0 (Real.exp t) (Real.exp t + q - 1))
  have h3 := ((hasDerivAt_inv_exp_add hq t).mul (hasDerivAt_id t)).const_mul ((1 / 2) * (q - 1))
  refine (((h1.sub ((hasDerivAt_id t).const_mul ((q + 1) / (2 * q)))).add h3).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by dsimp [homogK]; simp only [one_div]; ring)).congr_deriv ?_
  simp only [id_eq]; field_simp; ring

/-- Second derivative of $\mathcal{K}_H(t)$ (`\ref{e138}`). -/
theorem hasDerivAt_deriv_homogK {q : ℝ} (hq : 2 < q) (t : ℝ) :
    HasDerivAt (deriv (homogK q)) (-(1 / 2) * (q - 1) * t * phiIntegrand q t) t := by
  rw [show deriv (homogK q) = fun s ↦ (1 / 2) * (q - 1) * (1 / q - 1 / (Real.exp s + q - 1) -
      s * Real.exp s / (Real.exp s + q - 1) ^ 2) from
    funext fun s ↦ (hasDerivAt_homogK hq s).deriv]
  have hden : Real.exp t + q - 1 ≠ 0 := by have := Real.exp_pos t; linarith
  have hden22 : ((Real.exp t + q - 1) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hden)
  have h2 := ((hasDerivAt_id t).mul (Real.hasDerivAt_exp t)).div
    ((hasDerivAt_exp_add q t).pow 2) (pow_ne_zero 2 hden)
  refine (((hasDerivAt_const t (1 / q)).sub (hasDerivAt_inv_exp_add hq t)).sub h2 |>.const_mul
    ((1 / 2) * (q - 1))).congr_deriv ?_
  rw [phiIntegrand_def, show Real.exp (2 * t) = Real.exp t * Real.exp t by
    rw [two_mul, Real.exp_add]]
  simp only [id_eq, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]; field_simp; ring

/-- Exact critical root $t_{H,c} = 2 \ln(q - 1)$ of $\mathcal{K}_H$ (`\ref{sec8}`). -/
theorem homogK_two_mul_log {q : ℝ} (hq : 2 < q) : homogK q (2 * Real.log (q - 1)) = 0 := by
  dsimp [homogK]; have ⟨hq1, hq0⟩ : 0 < q - 1 ∧ q ≠ 0 := ⟨by linarith, by linarith⟩
  have hq1' : q - 1 ≠ 0 := hq1.ne'
  rw [show Real.exp (2 * Real.log (q - 1)) = (q - 1) ^ 2 by
      rw [two_mul, Real.exp_add, Real.exp_log hq1, sq],
    show (q - 1) ^ 2 + q - 1 = q * (q - 1) by ring, mul_div_cancel_left₀ _ hq0]
  field_simp; ring

/-- Exact inflection point $t_{H,c}'' = \ln(q - 1)$ of $\mathcal{K}_H$ (`\ref{sec8}`). -/
theorem deriv_deriv_homogK_log {q : ℝ} (hq : 2 < q) :
    deriv (deriv (homogK q)) (Real.log (q - 1)) = 0 := by
  rw [(hasDerivAt_deriv_homogK hq _).deriv, phiIntegrand_log_sub_one hq, mul_zero]

/-- Unique positive zero $T(q) = t_{H,c}'$ of $\mathcal{K}_H'$ (`\ref{e25}`, `\ref{sec8}`). -/
noncomputable def homogCriticalTempPrime (q : ℝ) : ℝ :=
  Classical.epsilon (fun t ↦ 0 < t ∧ deriv (homogK q) t = 0)

private lemma deriv_homogK_eq_zero_iff {q : ℝ} (hq : 2 < q) (t : ℝ) : deriv (homogK q) t = 0 ↔
      t * Real.exp t / (Real.exp t + q - 1) ^ 2 + 1 / (Real.exp t + q - 1) - 1 / q = 0 := by
  rw [(hasDerivAt_homogK hq t).deriv]; have hq1 : (1 / 2) * (q - 1) ≠ 0 := by linarith
  refine ⟨fun h ↦ by linarith [(mul_eq_zero.mp h).resolve_left hq1], fun h ↦ ?_⟩
  rw [show 1 / q - 1 / (Real.exp t + q - 1) - t * Real.exp t / (Real.exp t + q - 1) ^ 2 =
      -(t * Real.exp t / (Real.exp t + q - 1) ^ 2 + 1 / (Real.exp t + q - 1) - 1 / q) by ring,
    h, neg_zero, mul_zero]

/-- Identification of $t_{H,c}'$ (`\ref{sec8}`, `\ref{sec9}`) with `homogTcPrime q`. -/
theorem homogCriticalTempPrime_eq_homogTcPrime {q : ℝ} (hq : 2 < q) :
    homogCriticalTempPrime q = homogTcPrime q := by
  obtain ⟨hpos, heq, _, _, huniq⟩ := homogTcPrime_spec hq
  have hε := Classical.epsilon_spec (p := fun t ↦ 0 < t ∧ deriv (homogK q) t = 0)
    ⟨homogTcPrime q, hpos, (deriv_homogK_eq_zero_iff hq _).mpr heq⟩
  exact huniq _ hε.1 ((deriv_homogK_eq_zero_iff hq _).mp hε.2)

/-- Existence, uniqueness, and bounds $\ln(q - 1) < T(q) < \frac{3}{2}\ln(q - 1)$
(`\ref{e25}`, `\ref{e76}`, `\ref{sec8}`). -/
theorem homogCriticalTempPrime_spec {q : ℝ} (hq : 2 < q) :
    0 < homogCriticalTempPrime q ∧ deriv (homogK q) (homogCriticalTempPrime q) = 0 ∧
      Real.log (q - 1) < homogCriticalTempPrime q ∧
      homogCriticalTempPrime q < (3 / 2) * Real.log (q - 1) ∧
      ∀ t : ℝ, 0 < t → deriv (homogK q) t = 0 → t = homogCriticalTempPrime q := by
  obtain ⟨hpos, heq, hlt1, hlt2, huniq⟩ := homogTcPrime_spec hq
  rw [← homogCriticalTempPrime_eq_homogTcPrime hq] at hpos heq hlt1 hlt2 huniq
  exact ⟨hpos, (deriv_homogK_eq_zero_iff hq _).mpr heq, hlt1, hlt2,
    fun t ht hd ↦ huniq t ht ((deriv_homogK_eq_zero_iff hq t).mp hd)⟩

/-- Equation indicator $Q(q, t) = \frac{1}{q}(e^t - 1)^2 - (t - 1) e^t - 1$ (`\ref{e144}`). -/
noncomputable def homogQPoly (q t : ℝ) : ℝ :=
  (1 / q) * (Real.exp t - 1) ^ 2 - (t - 1) * Real.exp t - 1

/-- Unfolding lemma for `homogQPoly`. -/
theorem homogQPoly_def (q t : ℝ) :
    homogQPoly q t = (1 / q) * (Real.exp t - 1) ^ 2 - (t - 1) * Real.exp t - 1 := rfl

private lemma homogQPoly_fac_pos {q : ℝ} (hq : 2 < q) (t : ℝ) :
    0 < 2 * (Real.exp t + q - 1) ^ 2 / (q - 1) := by
  have hden : 0 < Real.exp t + q - 1 := by linarith [Real.exp_pos t]
  have hq1 : 0 < q - 1 := by linarith
  positivity

/-- Factorization relating `homogQPoly q t` and $\mathcal{K}_H'(t)$ (`\ref{e143}`). -/
theorem homogQPoly_eq_mul_deriv {q : ℝ} (hq : 2 < q) (t : ℝ) :
    homogQPoly q t = (2 * (Real.exp t + q - 1) ^ 2 / (q - 1)) * deriv (homogK q) t := by
  rw [(hasDerivAt_homogK hq t).deriv]; dsimp [homogQPoly]
  have ⟨hq0, hq1, hden⟩ : q ≠ 0 ∧ q - 1 ≠ 0 ∧ Real.exp t + q - 1 ≠ 0 :=
    ⟨by linarith, by linarith, by have := Real.exp_pos t; linarith⟩
  field_simp; ring

private lemma deriv_homogK_neg_iff {q t : ℝ} (hq : 2 < q) (ht : 0 < t) :
    deriv (homogK q) t < 0 ↔ t < homogCriticalTempPrime q := by
  obtain ⟨_, hT_zero, hb_lt_T, _, _⟩ := homogCriticalTempPrime_spec hq
  set b : ℝ := Real.log (q - 1); have hb : 0 < b := Real.log_pos (by linarith)
  have hanti := strictAntiOn_Icc_hd 0 b (fun s _ ↦ hasDerivAt_deriv_homogK hq s) fun s hs ↦ by
    have ⟨ha, hq1, hs0⟩ : 0 < phiIntegrand q s ∧ 0 < q - 1 ∧ 0 < s :=
      ⟨phiIntegrand_pos hq hs.2, by linarith, hs.1⟩
    linarith [show 0 < (1 / 2) * (q - 1) * s * phiIntegrand q s by positivity]
  have hmono := strictMonoOn_convex_hd (convex_Ici b)
    (fun s _ ↦ hasDerivAt_deriv_homogK hq s) fun s hs ↦ by
    rw [interior_Ici] at hs
    have ⟨ha, hq1, hs0⟩ : 0 < -phiIntegrand q s ∧ 0 < q - 1 ∧ 0 < s :=
      ⟨neg_pos.mpr (phiIntegrand_neg hq hs), by linarith, lt_trans hb hs⟩
    linarith [show 0 < (1 / 2) * (q - 1) * s * (-phiIntegrand q s) by positivity]
  have hd0 : deriv (homogK q) 0 = 0 := by rw [(hasDerivAt_homogK hq 0).deriv]; simp
  refine ⟨fun hd ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hge; push Not at hge; rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith
    · linarith [hmono hb_lt_T.le (le_trans hb_lt_T.le hgt.le) hgt]
  · by_cases hle : t ≤ b
    · linarith [hanti ⟨le_rfl, hb.le⟩ ⟨ht.le, hle⟩ ht]
    · push Not at hle; linarith [hmono hle.le hb_lt_T.le hlt]

/-- Sign characterization: `homogQPoly q t < 0` iff `t < T(q)` for $t > 0$ (`\ref{e144}`). -/
theorem homogQPoly_neg_iff {q t : ℝ} (hq : 2 < q) (ht : 0 < t) :
    homogQPoly q t < 0 ↔ t < homogCriticalTempPrime q := by
  have hfac := homogQPoly_fac_pos hq t; rw [homogQPoly_eq_mul_deriv hq t]
  exact ⟨fun h ↦ (deriv_homogK_neg_iff hq ht).mp (neg_of_mul_neg_right h hfac.le),
    fun hlt ↦ mul_neg_of_pos_of_neg hfac ((deriv_homogK_neg_iff hq ht).mpr hlt)⟩

/-- Sign characterization: `0 < homogQPoly q t` iff `T(q) < t` for $t > 0$ (`\ref{e144}`). -/
theorem homogQPoly_pos_iff {q t : ℝ} (hq : 2 < q) (ht : 0 < t) :
    0 < homogQPoly q t ↔ homogCriticalTempPrime q < t := by
  obtain ⟨_, hT_zero, _, _, huniq⟩ := homogCriticalTempPrime_spec hq
  have hfac := homogQPoly_fac_pos hq t; refine ⟨fun hp ↦ ?_, fun hgt ↦ ?_⟩
  · by_contra hle; push Not at hle; rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [homogQPoly_eq_mul_deriv hq (homogCriticalTempPrime q), hT_zero, mul_zero] at hp
      exact lt_irrefl 0 hp
    · linarith [(homogQPoly_neg_iff hq ht).mpr hlt]
  · by_contra hle; push Not at hle; rcases eq_or_lt_of_le hle with heq | hn
    · rw [homogQPoly_eq_mul_deriv hq t] at heq
      linarith [huniq t ht ((mul_eq_zero.mp heq).resolve_left hfac.ne')]
    · linarith [(homogQPoly_neg_iff hq ht).mp hn]

/-! ### Exact Differential Identities (`\ref{e139}`) and $\tau \to \infty$ Sharpness -/

/-- First exact differential identity relating $\mathcal{K}$ and $\mathcal{K}_H$ (`\ref{e139}`). -/
theorem paretoK_homogK_identity {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    ((τ - 1) / (τ - 2)) * annealedK (paretoWeightMeasure τ) q t -
      (t / (τ - 2)) * deriv (annealedK (paretoWeightMeasure τ) q) t = homogK q t := by
  rw [paretoK_eq hτ hq ht.le, (hasDerivAt_paretoK hτ hq ht).deriv]; dsimp [homogK]
  have ⟨hτ1, hτ2, hq0, hden⟩ :
      τ - 1 ≠ 0 ∧ τ - 2 ≠ 0 ∧ q ≠ 0 ∧ Real.exp t + q - 1 ≠ 0 :=
    ⟨by linarith, by linarith, by linarith, by have := Real.exp_pos t; linarith⟩
  field_simp; ring

/-- Second exact differential identity (`\ref{e139}`). -/
theorem deriv_paretoK_homogK_identity {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    deriv (annealedK (paretoWeightMeasure τ) q) t -
      (t / (τ - 2)) * deriv (deriv (annealedK (paretoWeightMeasure τ) q)) t =
      deriv (homogK q) t := by
  rw [(hasDerivAt_paretoK hτ hq ht).deriv, (hasDerivAt_deriv_paretoK hτ hq ht).deriv,
    (hasDerivAt_homogK hq t).deriv]
  have ⟨hτ2, hden⟩ : τ - 2 ≠ 0 ∧ Real.exp t + q - 1 ≠ 0 :=
    ⟨by linarith, by have := Real.exp_pos t; linarith⟩
  field_simp; ring

private lemma tendsto_deriv_paretoK_atTop {q t : ℝ} (hq : 2 < q) (ht : 0 < t) :
    Tendsto (fun τ : ℝ ↦ deriv (annealedK (paretoWeightMeasure τ) q) t)
      atTop (𝓝 (deriv (homogK q) t)) := by
  have h_rem : Tendsto (fun τ : ℝ ↦
      (t / (τ - 2)) * deriv (deriv (annealedK (paretoWeightMeasure τ) q)) t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 / 2) * (q - 1) * t ^ 2)).div_atTop
        (tendsto_sub_const_atTop 4)) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (4 : ℝ)] with τ hτ
    have htpow : 0 < t ^ (τ - 3) := Real.rpow_pos_of_pos ht _
    have hq1 : 0 < q - 1 := by linarith
    have hτ2_pos : 0 < τ - 2 := by linarith
    have hneg : -(1 / 2) * (q - 1) * (τ - 2) * t ^ (τ - 3) < 0 := by
      have : 0 < (1 / 2) * (q - 1) * (τ - 2) * t ^ (τ - 3) := by positivity
      linarith
    rw [(hasDerivAt_deriv_paretoK_eq_paretoPhi hτ.le hq ht).deriv, Real.norm_eq_abs, abs_mul,
      abs_mul, abs_div, abs_of_pos ht, abs_of_pos hτ2_pos, abs_of_neg hneg]
    have hphi_le : |paretoPhi τ q t| ≤ t ^ (-τ + 4) / (τ - 4) := by
      rw [paretoPhi_def, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
        (integrableOn_paretoPhi hτ.le hq ht).norm
        (integrableOn_Ioi_rpow_of_lt (by linarith : -τ + 3 < -1) ht) measurableSet_Ioi
        fun x hx ↦ ?_).trans_eq ?_)
      · have hx0 : 0 < x := lt_trans ht (mem_Ioi.mp hx)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
        have ha := abs_phiIntegrand_le_exp_neg hq (x := x)
        have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith [Real.rpow_pos_of_pos hx0 (-τ + 3)]
      · rw [integral_Ioi_rpow_of_lt (by linarith : -τ + 3 < -1) ht,
          show -τ + 3 + 1 = -τ + 4 by ring]
        have ⟨h1, h2⟩ : -τ + 4 ≠ 0 ∧ τ - 4 ≠ 0 := ⟨by linarith, by linarith⟩
        field_simp; ring
    have hpow : t ^ (τ - 3) * t ^ (-τ + 4) = t := by
      rw [← Real.rpow_add ht, show τ - 3 + (-τ + 4) = (1 : ℝ) by ring, Real.rpow_one]
    have ⟨hτ2, hτ4⟩ : τ - 2 ≠ 0 ∧ τ - 4 ≠ 0 := ⟨by linarith, by linarith⟩
    calc
      (t / (τ - 2)) * (-(-(1 / 2) * (q - 1) * (τ - 2) * t ^ (τ - 3)) * |paretoPhi τ q t|)
        = (t / (τ - 2)) * ((1 / 2) * (q - 1) * (τ - 2) * t ^ (τ - 3)) * |paretoPhi τ q t| := by
            ring
      _ ≤ (t / (τ - 2)) * ((1 / 2) * (q - 1) * (τ - 2) * t ^ (τ - 3)) *
          (t ^ (-τ + 4) / (τ - 4)) :=
          mul_le_mul_of_nonneg_left hphi_le (by positivity)
      _ = ((1 / 2) * (q - 1) * t * (t ^ (τ - 3) * t ^ (-τ + 4))) / (τ - 4) := by field_simp
      _ = (1 / 2) * (q - 1) * t ^ 2 / (τ - 4) := by rw [hpow]; ring
  rw [← add_zero (deriv (homogK q) t)]
  refine ((tendsto_const_nhds (x := deriv (homogK q) t)).add h_rem).congr' ?_
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with τ hτ
  linarith [deriv_paretoK_homogK_identity hτ hq ht]

private lemma tendsto_paretoK_atTop {q t : ℝ} (hq : 2 < q) (ht : 0 < t) :
    Tendsto (fun τ : ℝ ↦ annealedK (paretoWeightMeasure τ) q t)
      atTop (𝓝 (homogK q t)) := by
  have h1 : Tendsto (fun τ : ℝ ↦ (τ - 2) / (τ - 1)) atTop (𝓝 1) := by
    have hlim0 : Tendsto (fun τ : ℝ ↦ (τ - 2) / (τ - 1)) atTop (𝓝 (1 - 0)) := by
      refine ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp (tendsto_sub_const_atTop 1))).congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with τ hτ
      have hτ1 : τ - 1 ≠ 0 := by linarith
      simp only [Function.comp_apply, ← one_div]
      rw [one_sub_div hτ1]; congr 1; ring
    simpa using hlim0
  have h2 := (tendsto_const_nhds (x := t)).div_atTop (tendsto_sub_const_atTop 2)
  have htot := h1.mul ((tendsto_const_nhds (x := homogK q t)).add
    (h2.mul (tendsto_deriv_paretoK_atTop hq ht)))
  rw [show homogK q t = 1 * (homogK q t + 0 * deriv (homogK q) t) by ring]
  refine htot.congr' ?_; filter_upwards [eventually_ge_atTop (4 : ℝ)] with τ hτ
  have ⟨hτ1, hτ2⟩ : τ - 1 ≠ 0 ∧ τ - 2 ≠ 0 := ⟨by linarith, by linarith⟩
  rw [← paretoK_homogK_identity hτ hq ht]; field_simp; ring

private lemma homogK_neg_on_Ioo {q t : ℝ} (hq : 2 < q) (ht0 : 0 < t)
    (ht2 : t < 2 * Real.log (q - 1)) : homogK q t < 0 := by
  obtain ⟨hT_pos, _, _, _, _⟩ := homogCriticalTempPrime_spec hq
  have hanti_K := strictAntiOn_Icc_hd 0 (homogCriticalTempPrime q)
    (fun s _ ↦ hasDerivAt_homogK hq s) fun s hs ↦ by
      rw [← (hasDerivAt_homogK hq s).deriv]; exact (deriv_homogK_neg_iff hq hs.1).mpr hs.2
  have hmono_K := strictMonoOn_convex_hd (convex_Ici (homogCriticalTempPrime q))
    (fun s _ ↦ hasDerivAt_homogK hq s) fun s hs ↦ by
      rw [interior_Ici] at hs
      have hfac := homogQPoly_fac_pos hq s
      have hpos := (homogQPoly_pos_iff hq (lt_trans hT_pos hs)).mpr hs
      rw [homogQPoly_eq_mul_deriv hq s] at hpos
      have hd := (mul_pos_iff.mp hpos).resolve_right (fun h ↦ by linarith [h.1, hfac]) |>.2
      rw [← (hasDerivAt_homogK hq s).deriv]; exact hd
  by_cases hle : t ≤ homogCriticalTempPrime q
  · simpa using hanti_K ⟨le_rfl, hT_pos.le⟩ ⟨ht0.le, hle⟩ ht0
  · push Not at hle; have := hmono_K hle.le (le_trans hle.le ht2.le) ht2
    rwa [homogK_two_mul_log hq] at this

/-- $\tau \to \infty$ sharpness limit for $t_c(\tau, q)$ (`\ref{sec8}`):
$t_c(\tau, q) \to 2 \ln(q - 1)$ as $\tau \to \infty$. -/
theorem tendsto_paretoTc_atTop {q : ℝ} (hq : 2 < q) :
    Tendsto (fun τ : ℝ ↦ paretoTc τ q) atTop (𝓝 (2 * Real.log (q - 1))) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  set b : ℝ := Real.log (q - 1); have hb : 0 < b := Real.log_pos (by linarith)
  set δ : ℝ := min (ε / 2) b; have hδ_pos : 0 < δ := lt_min (half_pos hε) hb
  have ⟨hδ1, hδ2⟩ : δ ≤ ε / 2 ∧ δ ≤ b := ⟨min_le_left _ _, min_le_right _ _⟩
  set t_lo : ℝ := 2 * b - δ; have ht0 : 0 < t_lo := by dsimp [t_lo]; linarith
  filter_upwards [eventually_ge_atTop (4 : ℝ), (tendsto_paretoK_atTop hq ht0).eventually
    (Iio_mem_nhds (homogK_neg_on_Ioo hq ht0 (by dsimp [t_lo]; linarith)))] with τ hτ hKτ
  have hlt : paretoTc τ q < 2 * Real.log (q - 1) := paretoTc_lt_two_log hτ hq
  have hgt : t_lo < paretoTc τ q := (paretoK_neg_iff hτ hq ht0).mp hKτ
  rw [Real.dist_eq, abs_lt]; dsimp [t_lo, b] at hgt hδ2 ⊢; constructor <;> linarith

/-- $\tau \to \infty$ sharpness limit for $t_c'(\tau, q)$ (`\ref{sec8}`):
$t_c'(\tau, q) \to T(q)$ as $\tau \to \infty$. -/
theorem tendsto_paretoTcPrime_atTop {q : ℝ} (hq : 2 < q) :
    Tendsto (fun τ : ℝ ↦ paretoTcPrime τ q) atTop (𝓝 (homogCriticalTempPrime q)) := by
  obtain ⟨_, _, hb_lt_T, _, _⟩ := homogCriticalTempPrime_spec hq
  rw [Metric.tendsto_nhds]; intro ε hε
  set δ : ℝ := min (ε / 2) ((homogCriticalTempPrime q - Real.log (q - 1)) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hb_lt_T))
  have ⟨hδ1, hδ2⟩ :
      δ ≤ ε / 2 ∧ δ ≤ (homogCriticalTempPrime q - Real.log (q - 1)) / 2 :=
    ⟨min_le_left _ _, min_le_right _ _⟩
  set t_lo : ℝ := homogCriticalTempPrime q - δ; have ht0 : 0 < t_lo := by
    have hb : 0 < Real.log (q - 1) := Real.log_pos (by linarith); dsimp [t_lo]; linarith
  filter_upwards [eventually_ge_atTop (4 : ℝ), (tendsto_deriv_paretoK_atTop hq ht0).eventually
    (Iio_mem_nhds ((deriv_homogK_neg_iff hq ht0).mpr (by dsimp [t_lo]; linarith)))] with
    τ hτ hdKτ
  have htc_lt : paretoTcPrime τ q < homogCriticalTempPrime q := by
    rw [homogCriticalTempPrime_eq_homogTcPrime hq]; exact paretoTcPrime_lt_homogTcPrime hτ hq
  have htc_gt : t_lo < paretoTcPrime τ q := (deriv_paretoK_neg_iff hτ hq ht0).mp hdKτ
  rw [Real.dist_eq, abs_lt]; dsimp [t_lo] at htc_gt hδ2 ⊢; constructor <;> linarith

/-- $\tau \to \infty$ sharpness limit for $t_c''(\tau, q)$ (`\ref{sec8}`):
$t_c''(\tau, q) \to \ln(q - 1)$ as $\tau \to \infty$. -/
theorem tendsto_paretoTcDoublePrime_atTop {q : ℝ} (hq : 2 < q) :
    Tendsto (fun τ : ℝ ↦ paretoTcDoublePrime τ q) atTop (𝓝 (Real.log (q - 1))) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  set b : ℝ := Real.log (q - 1); have hb : 0 < b := Real.log_pos (by linarith)
  set δ : ℝ := min (ε / 2) (b / 2); have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hb)
  have ⟨hδ1, hδ2⟩ : δ ≤ ε / 2 ∧ δ ≤ b / 2 := ⟨min_le_left _ _, min_le_right _ _⟩
  set t_lo : ℝ := b - δ; set b_mid : ℝ := b - δ / 2
  have ⟨ht0, ht_mid, hmid_b⟩ : 0 < t_lo ∧ t_lo < b_mid ∧ b_mid < b := by
    dsimp [t_lo, b_mid]; exact ⟨by linarith, by linarith, by linarith⟩
  have hb_mid_pos : 0 < b_mid := lt_trans ht0 ht_mid
  have ha_cont : ContinuousOn (phiIntegrand q) (Icc t_lo b_mid) := by
    rw [funext (phiIntegrand_def q)]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro x _; have := Real.exp_pos x; exact pow_ne_zero 3 (by linarith)
  obtain ⟨x_min, hx_mem, hx_le⟩ :=
    isCompact_Icc.exists_isMinOn ⟨t_lo, left_mem_Icc.mpr ht_mid.le⟩ ha_cont
  set c_min : ℝ := phiIntegrand q x_min
  have hc_pos : 0 < c_min := phiIntegrand_pos hq (lt_of_le_of_lt hx_mem.2 hmid_b)
  have hlen_pos : 0 < b_mid - t_lo := sub_pos.mpr ht_mid
  filter_upwards [eventually_gt_atTop (4 + b_mid / (c_min * (b_mid - t_lo)))] with τ hτ_gt
  have hpos_b : 0 < b_mid / (c_min * (b_mid - t_lo)) := by positivity
  have hτ : 4 ≤ τ := by linarith
  have hphi_pos : 0 < paretoPhi τ q t_lo := by
    have hsplit : Ioi t_lo = Ioc t_lo b_mid ∪ Ioi b_mid := (Ioc_union_Ioi_eq_Ioi ht_mid.le).symm
    have hint := integrableOn_paretoPhi hτ hq ht0
    have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set (hsplit ▸ subset_union_left)) (hint.mono_set (hsplit ▸ subset_union_right))
    have h1 : c_min * (b_mid - t_lo) * b_mid ^ (-τ + 3) ≤
        ∫ x in Ioc t_lo b_mid, x ^ (-τ + 3) * phiIntegrand q x := by
      have hvol : (volume (Ioc t_lo b_mid)).toReal = b_mid - t_lo := by
        rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht_mid.le)]
      have hconst_int : ∫ _ in Ioc t_lo b_mid, c_min = c_min * (b_mid - t_lo) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol, mul_comm]
      rw [← hconst_int, ← integral_mul_const]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hint.mono_set (hsplit ▸ subset_union_left)) measurableSet_Ioc fun x hx ↦ ?_
      have hx0 : 0 < x := lt_trans ht0 hx.1
      have hcx : c_min ≤ phiIntegrand q x := hx_le (Ioc_subset_Icc_self hx)
      nlinarith [Real.rpow_le_rpow_of_nonpos hx0 hx.2 (by linarith : -τ + 3 ≤ 0),
        Real.rpow_nonneg hx0.le (-τ + 3)]
    have h2 : -(b_mid ^ (-τ + 4) / (τ - 4)) ≤
        ∫ x in Ioi b_mid, x ^ (-τ + 3) * phiIntegrand q x := by
      rw [show -(b_mid ^ (-τ + 4) / (τ - 4)) = ∫ x in Ioi b_mid, -(x ^ (-τ + 3)) by
        rw [integral_neg, integral_Ioi_rpow_of_lt (by linarith : -τ + 3 < -1) hb_mid_pos,
          show -τ + 3 + 1 = -τ + 4 by ring]
        have ⟨h1', h2'⟩ : -τ + 4 ≠ 0 ∧ τ - 4 ≠ 0 := ⟨by linarith, by linarith⟩
        field_simp; ring]
      refine setIntegral_mono_on
        (integrableOn_Ioi_rpow_of_lt (by linarith : -τ + 3 < -1) hb_mid_pos).neg
        (hint.mono_set (hsplit ▸ subset_union_right)) measurableSet_Ioi fun x hx ↦ ?_
      have ⟨hx0, hexp, hq1⟩ : 0 < x ∧ 0 < Real.exp x ∧ 0 < q - 1 :=
        ⟨lt_trans hb_mid_pos (mem_Ioi.mp hx), Real.exp_pos _, by linarith⟩
      have ha_gt : -1 ≤ phiIntegrand q x := by
        rw [phiIntegrand_def, show Real.exp (2 * x) = Real.exp x ^ 2 by
            rw [two_mul, Real.exp_add, sq], le_div_iff₀ (pow_pos (by linarith) 3)]
        nlinarith [sq_nonneg (Real.exp x + q - 1), sq_nonneg (Real.exp x)]
      nlinarith [Real.rpow_pos_of_pos hx0 (-τ + 3)]
    have hstrict : b_mid ^ (-τ + 4) / (τ - 4) < c_min * (b_mid - t_lo) * b_mid ^ (-τ + 3) := by
      rw [show b_mid ^ (-τ + 4) = b_mid ^ (-τ + 3) * b_mid by
          rw [show (-τ + 4 : ℝ) = (-τ + 3) + 1 by ring,
            Real.rpow_add_one hb_mid_pos.ne' (-τ + 3)],
        div_lt_iff₀ (by linarith : 0 < τ - 4)]
      have := (div_lt_iff₀' (by positivity : 0 < c_min * (b_mid - t_lo))).mp
        (by linarith : b_mid / (c_min * (b_mid - t_lo)) < τ - 4)
      nlinarith [Real.rpow_pos_of_pos hb_mid_pos (-τ + 3)]
    rw [paretoPhi_def, hsplit, hu]; linarith
  rw [Real.dist_eq, abs_lt]; dsimp [t_lo, b] at hδ2 ⊢
  constructor <;>
    linarith [paretoTcDoublePrime_lt_log hτ hq, (paretoPhi_pos_iff hτ hq ht0).mp hphi_pos]

/-! ### Section 9: Monotonicity and Ratio Anti-Monotonicity (`\ref{e143}`–`\ref{e170}`) -/

/-- Strict monotonicity of $T(q) = t_{H,c}'$ on $(2, \infty)$ (`\ref{e143}`–`\ref{e144}`). -/
theorem homogCriticalTempPrime_strictMonoOn : StrictMonoOn homogCriticalTempPrime (Ioi 2) := by
  intro q1 hq1 q2 hq2 hlt
  have ⟨hq1_gt, hq2_gt⟩ : 2 < q1 ∧ 2 < q2 := ⟨mem_Ioi.mp hq1, mem_Ioi.mp hq2⟩
  obtain ⟨hT1_pos, hT1_zero, _, _, _⟩ := homogCriticalTempPrime_spec hq1_gt
  have hQ2_lt : homogQPoly q2 (homogCriticalTempPrime q1) < 0 := by
    have hQ1 : homogQPoly q1 (homogCriticalTempPrime q1) = 0 := by
      rw [homogQPoly_eq_mul_deriv hq1_gt, hT1_zero, mul_zero]
    rw [← hQ1]; dsimp [homogQPoly]
    have : 1 < Real.exp (homogCriticalTempPrime q1) := Real.one_lt_exp_iff.mpr hT1_pos
    have : 0 < (Real.exp (homogCriticalTempPrime q1) - 1) ^ 2 := by positivity
    have : 1 / q2 < 1 / q1 := one_div_lt_one_div_of_lt (by linarith) hlt; nlinarith
  exact (homogQPoly_neg_iff hq2_gt hT1_pos).mp hQ2_lt

/-- Small-$(q - 2)$ limit $T(q) \to 0$ as $q \downarrow 2$ (`\ref{sec9}`). -/
theorem tendsto_homogCriticalTempPrime_nhdsGT_two :
    Tendsto homogCriticalTempPrime (𝓝[>] 2) (𝓝 0) := by
  have hb0 : Tendsto (fun q : ℝ ↦ Real.log (q - 1)) (𝓝[>] 2) (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_sub_one_nhdsGT_two
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hb0 (by simpa using hb0.const_mul (3 / 2))
    (by filter_upwards [self_mem_nhdsWithin] with q hq
        exact (homogCriticalTempPrime_spec (mem_Ioi.mp hq)).2.2.1.le)
    (by filter_upwards [self_mem_nhdsWithin] with q hq
        exact (homogCriticalTempPrime_spec (mem_Ioi.mp hq)).2.2.2.1.le)

/-- Large-$q$ limit $T(q) \to \infty$ as $q \to \infty$ (`\ref{sec9}`). -/
theorem tendsto_homogCriticalTempPrime_atTop : Tendsto homogCriticalTempPrime atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_log_atTop.comp (tendsto_sub_const_atTop 1))
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with q hq
  exact (homogCriticalTempPrime_spec hq).2.2.1.le

private lemma homogRatio_factor_pos_of_zero {β y1 : ℝ} (hβ1 : 2 / 3 < β) (hβ2 : β < 1)
    (hy1 : 1 < y1)
    (hp0 : y1 ^ (2 - β) - y1 ^ (1 - β) - (y1 + y1 ^ (1 - β)) * Real.log y1 + y1 - 1 = 0) :
    ∀ y2 > y1,
      0 < y2 ^ (2 - β) - y2 ^ (1 - β) - (y2 + y2 ^ (1 - β)) * Real.log y2 + y2 - 1 := by
  let p : ℝ → ℝ :=
    fun y ↦ y ^ (2 - β) - y ^ (1 - β) - (y + y ^ (1 - β)) * Real.log y + y - 1
  let p' : ℝ → ℝ := fun y ↦
    (2 - β) * y ^ (1 - β) - (2 - β) * y ^ (-β) - (1 + (1 - β) * y ^ (-β)) * Real.log y
  let r : ℝ → ℝ :=
    fun y ↦ (2 - β) * (1 - β) * y - (β ^ 2 - 3 * β + 1) + (1 - β) * β * Real.log y - y ^ β
  let r' : ℝ → ℝ := fun y ↦ (2 - β) * (1 - β) + (1 - β) * β * y⁻¹ - β * y ^ (β - 1)
  have ⟨hp1, hp'1, hr1⟩ : p 1 = 0 ∧ p' 1 = 0 ∧ r 1 = 0 :=
    ⟨by dsimp [p]; simp, by dsimp [p']; simp, by dsimp [r]; simp; ring⟩
  have hr'1 : r' 1 < 0 := by dsimp [r']; simp; ring_nf; linarith
  have hrp (q z : ℝ) (hz : 0 < z) : HasDerivAt (fun w : ℝ ↦ w ^ q) (q * z ^ (q - 1)) z :=
    Real.hasDerivAt_rpow_const (Or.inl hz.ne')
  have hpd (z : ℝ) (hz : 1 ≤ z) : HasDerivAt p (p' z) z := by
    have hz0 : 0 < z := by linarith
    refine ((((hrp (2 - β) z hz0).sub (hrp (1 - β) z hz0)).sub
      (((hasDerivAt_id z).add (hrp (1 - β) z hz0)).mul (Real.hasDerivAt_log hz0.ne'))).add
      (hasDerivAt_id z) |>.sub_const 1).congr_deriv ?_
    have h1m : z ^ (1 - β) = z ^ (-β) * z := by
      rw [show (1 - β : ℝ) = -β + 1 by ring, Real.rpow_add_one hz0.ne' (-β)]
    dsimp [p']; rw [show 2 - β - 1 = 1 - β by ring, show 1 - β - 1 = -β by ring, h1m]
    field_simp; ring
  have hp'd (z : ℝ) (hz : 1 ≤ z) : HasDerivAt p' (z ^ (-β - 1) * r z) z := by
    have hz0 : 0 < z := by linarith
    refine ((((hrp (1 - β) z hz0).const_mul (2 - β)).sub
      ((hrp (-β) z hz0).const_mul (2 - β))).sub
      (((hasDerivAt_const z 1).add ((hrp (-β) z hz0).const_mul (1 - β))).mul
        (Real.hasDerivAt_log hz0.ne'))).congr_deriv ?_
    have h1 : z ^ (1 - β - 1) = z ^ (-β - 1) * z := by
      rw [show (1 - β - 1 : ℝ) = (-β - 1) + 1 by ring, Real.rpow_add_one hz0.ne' (-β - 1)]
    have h2 : z ^ (-β) * z⁻¹ = z ^ (-β - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hz0]; congr 1
    have h3 : z⁻¹ = z ^ (-β - 1) * z ^ β := by
      rw [← Real.rpow_add hz0, show (-β - 1 + β : ℝ) = -1 by ring, Real.rpow_neg_one]
    simp only [Pi.add_apply, add_mul, one_mul, mul_assoc]; dsimp [r]; rw [h1, h2, h3]; ring
  have hrd (z : ℝ) (hz : 1 ≤ z) : HasDerivAt r (r' z) z := by
    have hz0 : 0 < z := by linarith
    refine ((((hasDerivAt_id z).const_mul ((2 - β) * (1 - β))).sub_const
      (β ^ 2 - 3 * β + 1)).add ((Real.hasDerivAt_log hz0.ne').const_mul ((1 - β) * β)) |>.sub
      (hrp β z hz0)).congr_deriv (by dsimp [r']; ring)
  have hr'_mono : StrictMonoOn r' (Ici 1) :=
    strictMonoOn_convex_hd (convex_Ici 1) (fun y hy ↦ by
      have hy0 : 0 < y := by linarith [mem_Ici.mp hy]
      refine (((hasDerivAt_const y ((2 - β) * (1 - β))).add
        (((hasDerivAt_id y).inv hy0.ne').const_mul ((1 - β) * β))).sub
        ((hrp (β - 1) y hy0).const_mul β)).congr_deriv (by dsimp [r'])) fun y hy ↦ by
      rw [interior_Ici] at hy
      have ⟨hy1, hy0⟩ : 1 < y ∧ 0 < y := ⟨mem_Ioi.mp hy, by linarith [mem_Ioi.mp hy]⟩
      have ⟨hy_ne, hy2_ne⟩ : y ≠ 0 ∧ y ^ 2 ≠ 0 := ⟨hy0.ne', pow_ne_zero 2 hy0.ne'⟩
      have hpow_lt : (y ^ 2)⁻¹ < y ^ (β - 1 - 1) := by
        have := Real.rpow_lt_rpow_of_exponent_lt hy1 (by linarith : (-2 : ℝ) < β - 1 - 1)
        rwa [Real.rpow_neg hy0.le 2, Real.rpow_two] at this
      rw [show 0 + (1 - β) * β * (-1 / y ^ 2) - β * ((β - 1) * y ^ (β - 1 - 1)) =
          (1 - β) * β * (y ^ (β - 1 - 1) - (y ^ 2)⁻¹) by field_simp; ring]
      exact mul_pos (by nlinarith) (sub_pos.mpr hpow_lt)
  have hr_pos_Ioi {u : ℝ} (hu1 : 1 < u) (hru : 0 < r u) {y : ℝ} (hy : y ∈ Ioi u) :
      0 < r y := by
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope r r' hu1
      (fun z hz ↦ (hrd z hz.1).continuousAt.continuousWithinAt) (fun z hz ↦ hrd z hz.1.le)
    have hc_pos : 0 < r' c := by rw [hc_eq, hr1, sub_zero]; exact div_pos hru (sub_pos.mpr hu1)
    have hm := strictMonoOn_convex_hd (convex_Ici u)
      (fun z hz ↦ hrd z (by linarith [mem_Ici.mp hz])) fun z hz ↦ by
        rw [interior_Ici] at hz
        exact lt_trans hc_pos (hr'_mono (mem_Ici.mpr hc.1.le)
          (mem_Ici.mpr (by linarith [hc.1, mem_Ioi.mp hz])) (lt_trans hc.2 hz))
    exact lt_trans hru (hm le_rfl (mem_Ioi.mp hy).le hy)
  have hr_neg_before {u : ℝ} (hu1 : 1 < u) (hru : r u ≤ 0) {y : ℝ} (hy : y ∈ Ioo 1 u) :
      r y < 0 := by
    by_cases hr'u : r' u ≤ 0
    · simpa [hr1] using (strictAntiOn_Icc_hd 1 u (fun z hz ↦ hrd z hz.1) fun z hz ↦
        lt_of_lt_of_le (hr'_mono (mem_Ici.mpr hz.1.le) (mem_Ici.mpr (by linarith)) hz.2) hr'u)
        ⟨le_rfl, hu1.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1
    · push Not at hr'u
      have hr'_cont : ContinuousOn r' (Icc 1 u) :=
        ContinuousOn.sub
          (ContinuousOn.add continuousOn_const
            (continuousOn_const.mul (continuousOn_inv₀.mono fun z hz ↦
              ne_of_gt (lt_of_lt_of_le zero_lt_one hz.1))))
          (continuousOn_const.mul
            (ContinuousOn.rpow_const continuousOn_id fun z hz ↦
              Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one hz.1))))
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hu1.le hr'_cont ⟨hr'1.le, hr'u.le⟩
      have ⟨hc1, hcu⟩ : 1 < c ∧ c < u :=
        ⟨lt_of_le_of_ne hc.1 fun h ↦ by rw [h, hc0] at hr'1; linarith,
         lt_of_le_of_ne hc.2 fun h ↦ by rw [← h, hc0] at hr'u; linarith⟩
      by_cases hyc : y ≤ c
      · simpa [hr1] using (strictAntiOn_Icc_hd 1 c (fun z hz ↦ hrd z hz.1)
          fun z hz ↦ by rw [← hc0]; exact hr'_mono (mem_Ici.mpr hz.1.le) hc.1 hz.2)
          ⟨le_rfl, hc1.le⟩ ⟨hy.1.le, hyc⟩ hy.1
      · push Not at hyc
        have := (strictMonoOn_convex_hd (convex_Icc c u)
          (fun z hz ↦ hrd z (by linarith [hc1, hz.1])) fun z hz ↦ by
            rw [interior_Icc] at hz
            have hc1' : (1 : ℝ) ≤ c := hc.1
            rw [← hc0]; exact hr'_mono hc.1 (mem_Ici.mpr (by linarith [hc1', hz.1])) hz.1)
          ⟨hyc.le, hy.2.le⟩ ⟨hcu.le, le_rfl⟩ hy.2
        linarith
  have hp'_neg {u : ℝ} (hu1 : 1 < u) (hru : r u ≤ 0) : p' u < 0 := by
    simpa [hp'1] using (strictAntiOn_Icc_hd 1 u (fun y hy ↦ hp'd y hy.1) fun y hy ↦
      mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (by linarith [hy.1]) _)
        (hr_neg_before hu1 hru hy)) ⟨le_rfl, hu1.le⟩ ⟨hu1.le, le_rfl⟩ hu1
  have hr_y1_pos : 0 < r y1 := by
    by_contra hle; push Not at hle
    have hlt := (strictAntiOn_Icc_hd 1 y1 (fun y hy ↦ hpd y hy.1) fun y hy ↦
      hp'_neg hy.1 (hr_neg_before hy1 hle hy).le) ⟨le_rfl, hy1.le⟩ ⟨hy1.le, le_rfl⟩ hy1
    dsimp [p] at hlt; linarith
  have hp'_pos_Ioi {u : ℝ} (hu1 : 1 < u) (hru : 0 < r u) {y : ℝ} (hy : y ∈ Ioi u) :
      p' u < p' y :=
    (strictMonoOn_convex_hd (convex_Ici u) (fun z hz ↦ hp'd z (by linarith [hu1, mem_Ici.mp hz]))
      fun z hz ↦ by
        rw [interior_Ici] at hz
        exact mul_pos (Real.rpow_pos_of_pos (by linarith [hu1, mem_Ioi.mp hz]) _)
          (hr_pos_Ioi hu1 hru hz)) le_rfl (mem_Ioi.mp hy).le hy
  have hp'y1_pos : 0 < p' y1 := by
    obtain ⟨yh, hyh, hyh_eq⟩ := exists_hasDerivAt_eq_slope p p' hy1
      (fun z hz ↦ (hpd z hz.1).continuousAt.continuousWithinAt) (fun z hz ↦ hpd z hz.1.le)
    have hr_yh : 0 < r yh := by
      by_contra hryh; push Not at hryh
      have := hp'_neg hyh.1 hryh
      have hyh_zero : p' yh = 0 := by
        rw [hyh_eq, show p y1 = 0 from hp0, show p 1 = 0 from hp1, sub_zero, zero_div]
      linarith
    have hyh_zero : p' yh = 0 := by
      rw [hyh_eq, show p y1 = 0 from hp0, show p 1 = 0 from hp1, sub_zero, zero_div]
    exact lt_of_eq_of_lt hyh_zero.symm (hp'_pos_Ioi hyh.1 hr_yh hyh.2)
  intro y2 hy2
  have hgt := strictMonoOn_convex_hd (convex_Ici y1)
    (fun y hy ↦ hpd y (by linarith [hy1, mem_Ici.mp hy]))
    (fun y hy ↦ by
      rw [interior_Ici] at hy
      exact lt_trans hp'y1_pos (hp'_pos_Ioi hy1 hr_y1_pos hy)) le_rfl hy2.le hy2
  dsimp [p] at hgt; linarith

/-- Strict anti-monotonicity of $T(q) / \ln(q - 1)$ on $(2, \infty)$
(`\ref{e145}`–`\ref{e170}`, Lemmas 9.1–9.3). -/
theorem homogCriticalTempPrime_div_log_strictAntiOn :
    StrictAntiOn (fun q : ℝ ↦ homogCriticalTempPrime q / Real.log (q - 1)) (Ioi 2) := by
  intro q1 hq1 q2 hq2 hlt
  have ⟨hq1_gt, hq2_gt⟩ : 2 < q1 ∧ 2 < q2 := ⟨mem_Ioi.mp hq1, mem_Ioi.mp hq2⟩
  set x1 : ℝ := q1 - 1; set x2 : ℝ := q2 - 1
  have ⟨hx1, hx1_pos, hx2_pos, hx12⟩ : 1 < x1 ∧ 0 < x1 ∧ 0 < x2 ∧ x1 < x2 := by
    dsimp [x1, x2]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have ⟨hb1, hb2⟩ : 0 < Real.log x1 ∧ 0 < Real.log x2 :=
    ⟨Real.log_pos hx1, Real.log_pos (lt_trans hx1 hx12)⟩
  obtain ⟨_, hT1_zero, hb1_lt, hT1_lt, _⟩ := homogCriticalTempPrime_spec hq1_gt
  set α : ℝ := homogCriticalTempPrime q1 / Real.log x1
  have ⟨hα_gt1, hα_lt32⟩ : 1 < α ∧ α < 3 / 2 :=
    ⟨(one_lt_div hb1).mpr hb1_lt, (div_lt_iff₀ hb1).mpr (by linarith)⟩
  set β : ℝ := 1 / α; have ⟨hβ1, hβ2⟩ : 2 / 3 < β ∧ β < 1 :=
    ⟨by dsimp [β]; rw [lt_div_iff₀ (by linarith)]; linarith,
     (div_lt_one (by linarith)).mpr hα_gt1⟩
  set y1 : ℝ := x1 ^ α; set y2 : ℝ := x2 ^ α; have ⟨hy1_gt1, hy12⟩ : 1 < y1 ∧ y1 < y2 :=
    ⟨Real.one_lt_rpow hx1 (by linarith), Real.rpow_lt_rpow hx1_pos.le hx12 (by linarith)⟩
  have hy_pow {x : ℝ} (hx : 0 < x) : (x ^ α) ^ β = x ∧ Real.log (x ^ α) = α * Real.log x :=
    ⟨by rw [← Real.rpow_mul hx.le, show α * β = 1 by dsimp [β]; field_simp, Real.rpow_one],
     Real.log_rpow hx α⟩
  have hp_rel {x y : ℝ} (hy1_y : 1 < y) (hyβ : y ^ β = x) :
      homogQPoly (x + 1) (Real.log y) = (y ^ β / (y ^ β + 1)) *
        (y ^ (2 - β) - y ^ (1 - β) - (y + y ^ (1 - β)) * Real.log y + y - 1) := by
    have hy0 : 0 < y := by linarith
    have hpow2 : y ^ β * y ^ (2 - β) = y ^ 2 := by
      rw [mul_comm, ← Real.rpow_add hy0, show 2 - β + β = (2 : ℝ) by ring, Real.rpow_two]
    have hpow1 : y ^ β * y ^ (1 - β) = y := by
      rw [mul_comm, ← Real.rpow_add hy0, show 1 - β + β = (1 : ℝ) by ring, Real.rpow_one]
    dsimp [homogQPoly]; rw [Real.exp_log hy0, ← hyβ, div_mul_eq_mul_div (y ^ β)]
    have hden1 : y ^ β + 1 ≠ 0 := by linarith [Real.rpow_pos_of_pos hy0 β]
    field_simp; linear_combination (1 + Real.log y) * hpow1 - hpow2
  have hp0 : y1 ^ (2 - β) - y1 ^ (1 - β) - (y1 + y1 ^ (1 - β)) * Real.log y1 + y1 - 1 = 0 := by
    have h1 := hp_rel hy1_gt1 (hy_pow hx1_pos).1
    have harg : Real.log y1 = homogCriticalTempPrime q1 := by
      dsimp [y1, α]; rw [Real.log_rpow hx1_pos, div_mul_cancel₀ _ hb1.ne']
    have hq1_eq : x1 + 1 = q1 := by dsimp [x1]; ring
    have hlhs : homogQPoly (x1 + 1) (Real.log y1) = 0 := by
      rw [hq1_eq, harg, homogQPoly_eq_mul_deriv hq1_gt, hT1_zero, mul_zero]
    rw [hlhs] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (by positivity : y1 ^ β / (y1 ^ β + 1) ≠ 0)
  have hQ2_pos : 0 < homogQPoly q2 (α * Real.log x2) := by
    have h1 := hp_rel (lt_trans hy1_gt1 hy12) (hy_pow hx2_pos).1
    rw [show x2 + 1 = q2 by dsimp [x2]; ring] at h1; rw [← (hy_pow hx2_pos).2, h1]
    exact mul_pos (by positivity) (homogRatio_factor_pos_of_zero hβ1 hβ2 hy1_gt1 hp0 y2 hy12)
  exact (div_lt_iff₀ hb2).mpr ((homogQPoly_pos_iff hq2_gt (mul_pos (by linarith) hb2)).mp hQ2_pos)

private lemma log_sub_ge_poly {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 / 2 - t ^ 3 / 6 ≤ (1 + t) * Real.log (1 + t) - t := by
  have h0 := nonneg_twice_diff (fun z ↦ (1 + z) * Real.log (1 + z) - z - z ^ 2 / 2 + z ^ 3 / 6)
    (fun z ↦ Real.log (1 + z) - z + z ^ 2 / 2) (fun z ↦ z ^ 2 / (1 + z)) (by simp) (by simp)
    (fun z hz ↦ (((((hasDerivAt_id z).const_add 1).mul (((hasDerivAt_id z).const_add 1).log
      (by simp only [id_eq]; linarith))).sub (hasDerivAt_id z)).sub
      ((hasDerivAt_pow 2 z).div_const 2) |>.add ((hasDerivAt_pow 3 z).div_const 6)).congr_deriv
      (by
        have : 1 + z ≠ 0 := by linarith
        simp only [id_eq, Nat.cast_ofNat]
        norm_num
        field_simp
        ring))
    (fun z hz ↦ (((((hasDerivAt_id z).const_add 1).log (by simp only [id_eq]; linarith)).sub
      (hasDerivAt_id z)).add ((hasDerivAt_pow 2 z).div_const 2)).congr_deriv
      (by
        have : 1 + z ≠ 0 := by linarith
        simp only [id_eq, Nat.cast_ofNat]
        norm_num
        field_simp
        ring))
    (fun z hz ↦ by positivity) ht
  have h1 : (1 + t) * Real.log (1 + t) - t - t ^ 2 / 2 + t ^ 3 / 6 =
      ((1 + t) * Real.log (1 + t) - t) - (t ^ 2 / 2 - t ^ 3 / 6) := by ring
  rw [h1, sub_nonneg] at h0
  exact h0

/-- Small-$(q - 2)$ limit $T(q) / \ln(q - 1) \to 3 / 2$ as $q \downarrow 2$ (`\ref{sec9}`). -/
theorem tendsto_homogCriticalTempPrime_div_log_nhdsGT_two :
    Tendsto (fun q : ℝ ↦ homogCriticalTempPrime q / Real.log (q - 1))
      (𝓝[>] 2) (𝓝 (3 / 2)) := by
  rw [Metric.tendsto_nhds]; intro ε hε; set α : ℝ := max (5 / 4) (3 / 2 - ε / 2)
  have ⟨hα_gt1, hα_ge, hα_lt32⟩ : 1 < α ∧ 3 / 2 - ε / 2 ≤ α ∧ α < 3 / 2 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), le_max_right _ _,
     max_lt (by norm_num) (by linarith)⟩
  set β : ℝ := 1 / α; have ⟨hβ1, hβ2, hβ_pos⟩ : 2 / 3 < β ∧ β < 1 ∧ 0 < β :=
    ⟨by dsimp [β]; rw [lt_div_iff₀ (by linarith)]; linarith,
     (div_lt_one (by linarith)).mpr hα_gt1, by positivity⟩
  have hlog_ge {t : ℝ} (ht : 0 ≤ t) :
      t ^ 2 / 2 - t ^ 3 / 6 ≤ (1 + t) * Real.log (1 + t) - t :=
    log_sub_ge_poly ht
  have hrpow_ge {t : ℝ} (ht : 0 ≤ t) :
      2 + β * t + β * (β - 1) / 2 * t ^ 2 ≤ (1 + t) ^ β + 1 := by
    have hd (p u : ℝ) (hu : 0 ≤ u) :
        HasDerivAt (fun w ↦ (1 + w) ^ p) (p * (1 + u) ^ (p - 1)) u := by
      simpa using (((hasDerivAt_id u).const_add 1).rpow_const
        (Or.inl (by simp only [id_eq]; linarith)))
    have h0 := nonneg_twice_diff (fun z ↦ (1 + z) ^ β - 1 - β * z - β * (β - 1) / 2 * z ^ 2)
      (fun z ↦ β * (1 + z) ^ (β - 1) - β - β * (β - 1) * z)
      (fun z ↦ β * (β - 1) * ((1 + z) ^ (β - 2) - 1)) (by simp) (by simp)
      (fun z hz ↦ ((((hd β z hz).sub_const 1).sub ((hasDerivAt_id z).const_mul β)).sub
        ((hasDerivAt_pow 2 z).const_mul (β * (β - 1) / 2))).congr_deriv
        (by simp only [Nat.cast_ofNat]; ring))
      (fun z hz ↦ ((((hd (β - 1) z hz).const_mul β).sub_const β).sub
        ((hasDerivAt_id z).const_mul (β * (β - 1)))).congr_deriv
        (by rw [show (1 + z) ^ (β - 1 - 1) = (1 + z) ^ (β - 2) by congr 1; ring]; ring))
      (fun z hz ↦ mul_nonneg_of_nonpos_of_nonpos (by nlinarith)
        (sub_nonpos.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)))) ht
    linarith
  have hy_lim : Tendsto (fun q : ℝ ↦ (q - 1) ^ α) (𝓝[>] 2) (𝓝 1) := by
    simpa [Function.comp_def] using
      ((Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).tendsto.comp
        tendsto_sub_one_nhdsGT_two)
  set δ : ℝ := min (1 / 2) ((3 * β - 2) / 10)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  filter_upwards [self_mem_nhdsWithin,
    hy_lim.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + δ))] with q hq hy_lt
  have hq_gt2 : 2 < q := mem_Ioi.mp hq; set x : ℝ := q - 1
  have ⟨hx1, hx0⟩ : 1 < x ∧ 0 < x := by dsimp [x]; exact ⟨by linarith, by linarith⟩
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  set y : ℝ := x ^ α; have hy1 : 1 < y := Real.one_lt_rpow hx1 (by linarith)
  set t : ℝ := y - 1; have ht0 : 0 < t := by dsimp [t]; linarith
  have ⟨ht_half, ht_b⟩ : t < 1 / 2 ∧ t < (3 * β - 2) / 10 :=
    ⟨lt_of_lt_of_le (by dsimp [t, y, x]; linarith) (min_le_left _ _),
     lt_of_lt_of_le (by dsimp [t, y, x]; linarith) (min_le_right _ _)⟩
  set D : ℝ := 2 + β * t + β * (β - 1) / 2 * t ^ 2
  have hD_pos : 0 < D := by
    have : t ^ 2 ≤ t := by nlinarith
    have : -1 ≤ β * (β - 1) / 2 := by nlinarith
    have : -t ≤ β * (β - 1) / 2 * t ^ 2 := by nlinarith [sq_nonneg t]
    dsimp [D]; nlinarith
  have hD_le : D ≤ y ^ β + 1 := by rw [show y = 1 + t by dsimp [t]; ring]; exact hrpow_ge ht0.le
  have hfrac_lt : t ^ 2 / D < t ^ 2 / 2 - t ^ 3 / 6 := by
    rw [div_lt_iff₀ hD_pos]
    have halg : (t ^ 2 / 2 - t ^ 3 / 6) * D - t ^ 2 = (t ^ 3 / 6) *
        ((3 * β - 2) - (β * (5 - 3 * β) / 2) * t - (1 / 2) * β * (β - 1) * t ^ 2) := by
      dsimp [D]; ring
    have : 0 ≤ -(1 / 2) * β * (β - 1) * t ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg t)
    have : (β * (5 - 3 * β) / 2) * t ≤ 2 * t := mul_le_mul_of_nonneg_right (by nlinarith) ht0.le
    linarith [mul_pos (show 0 < t ^ 3 / 6 by positivity) (show
      0 < (3 * β - 2) - (β * (5 - 3 * β) / 2) * t - (1 / 2) * β * (β - 1) * t ^ 2 by linarith)]
  have hyβ : y ^ β = x := by
    dsimp [y, β]
    rw [← Real.rpow_mul hx0.le, mul_one_div_cancel (by linarith : α ≠ 0), Real.rpow_one]
  have hQ_neg : homogQPoly q (α * Real.log x) < 0 := by
    dsimp [homogQPoly]; rw [show Real.exp (α * Real.log x) = y by
        dsimp [y]; rw [mul_comm, Real.exp_mul, Real.exp_log hx0],
      ← Real.log_rpow hx0 α, show q = y ^ β + 1 by rw [hyβ]; dsimp [x]; ring]
    have h1 := div_le_div_of_nonneg_left (sq_nonneg t) hD_pos hD_le
    have h2 : t ^ 2 / 2 - t ^ 3 / 6 ≤ y * (Real.log y - 1) + 1 := by
      have := hlog_ge ht0.le; rw [show 1 + t = y by dsimp [t]; ring] at this; linarith
    dsimp [t] at h1 hfrac_lt
    linarith [show (1 / (y ^ β + 1)) * (y - 1) ^ 2 = (y - 1) ^ 2 / (y ^ β + 1) by ring]
  obtain ⟨_, _, _, hT_lt, _⟩ := homogCriticalTempPrime_spec hq_gt2
  have hα_lt : α < homogCriticalTempPrime q / Real.log x := (lt_div_iff₀ hlog_pos).mpr
    ((homogQPoly_neg_iff hq_gt2 (mul_pos (by linarith) hlog_pos)).mp hQ_neg)
  have hhi : homogCriticalTempPrime q / Real.log x < 3 / 2 := (div_lt_iff₀ hlog_pos).mpr hT_lt
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Large-$q$ limit $T(q) / \ln(q - 1) \to 1$ as $q \to \infty$ (`\ref{sec9}`). -/
theorem tendsto_homogCriticalTempPrime_div_log_atTop :
    Tendsto (fun q : ℝ ↦ homogCriticalTempPrime q / Real.log (q - 1)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε; set α : ℝ := 1 + ε / 2; set β : ℝ := (α - 1) / 2
  have ⟨hα_gt1, hα_pos, hβ_pos⟩ : 1 < α ∧ 0 < α ∧ 0 < β := by
    dsimp [α, β]; exact ⟨by linarith, by linarith, by linarith⟩
  filter_upwards [eventually_gt_atTop (3 : ℝ),
    ((tendsto_rpow_atTop hβ_pos).comp (tendsto_sub_const_atTop 1)).eventually_gt_atTop
      ((8 * α + 16) / β)] with q hq3 hbig
  have hq : 2 < q := by linarith
  set x : ℝ := q - 1; have ⟨hx2, hx1, hx0⟩ : 2 < x ∧ 1 < x ∧ 0 < x := by
    dsimp [x]; exact ⟨by linarith, by linarith, by linarith⟩
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  have hxα_gt2 : 2 < x ^ α := by
    have hlt := Real.rpow_lt_rpow_of_exponent_lt hx1 hα_gt1; rw [Real.rpow_one] at hlt; linarith
  have hQ_pos : 0 < homogQPoly q (α * Real.log x) := by
    dsimp [homogQPoly]
    rw [show Real.exp (α * Real.log x) = x ^ α by rw [mul_comm, Real.exp_mul, Real.exp_log hx0]]
    have hpow_eq : x ^ (2 * α - 1) = (x ^ α) ^ 2 / x := by
      rw [← Real.rpow_natCast (x ^ α) 2, ← Real.rpow_mul hx0.le,
        show α * (2 : ℕ) = (2 * α - 1) + 1 by ring, Real.rpow_add_one hx0.ne']; field_simp
    have h1 : (1 / 8) * x ^ (2 * α - 1) ≤ (1 / (x + 1)) * (x ^ α - 1) ^ 2 := by
      rw [hpow_eq, show (1 / 8) * ((x ^ α) ^ 2 / x) = (1 / (2 * x)) * ((1 / 2) * x ^ α) ^ 2 by
        field_simp; ring]
      exact mul_le_mul (one_div_le_one_div_of_le (by linarith) (by linarith))
        (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity) (by positivity)
    have h2 : (α * Real.log x - 1) * x ^ α + 1 < (1 / 8) * x ^ (2 * α - 1) := by
      have hy_pos : 0 < x ^ β := Real.rpow_pos_of_pos hx0 β
      have hlog_le : β * Real.log x ≤ x ^ β := by
        rw [← Real.log_rpow hx0 β]; linarith [Real.log_le_sub_one_of_pos hy_pos]
      have hsq_eq : (x ^ β) ^ 2 = x ^ (α - 1) := by
        rw [← Real.rpow_natCast (x ^ β) 2, ← Real.rpow_mul hx0.le,
          show β * (2 : ℕ) = α - 1 by dsimp [β]; ring]
      have hbig' : (8 * α + 16) * Real.log x < x ^ (α - 1) := by
        rw [Function.comp_apply] at hbig; rw [← hsq_eq]
        have := (div_lt_iff₀ hβ_pos).mp hbig
        nlinarith
      rw [show x ^ (2 * α - 1) = x ^ α * x ^ (α - 1) by
        rw [← Real.rpow_add hx0, show α + (α - 1) = 2 * α - 1 by ring]]
      nlinarith [Real.rpow_pos_of_pos hx0 α]
    rw [show q = x + 1 by dsimp [x]; ring]; linarith
  obtain ⟨_, _, hb_lt_T, _, _⟩ := homogCriticalTempPrime_spec hq
  have hT_lt := (homogQPoly_pos_iff hq (mul_pos hα_pos hlog_pos)).mp hQ_pos
  have hT_lt' : homogCriticalTempPrime q / Real.log x < 1 + ε / 2 :=
    (div_lt_iff₀ hlog_pos).mpr hT_lt
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [(one_lt_div hlog_pos).mpr hb_lt_T]

end Papers.arxiv_2508_21409
