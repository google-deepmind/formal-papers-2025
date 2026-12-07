/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Maximiliano Lioi,
   Emilio Vilches, "Inexact Catching-Up Algorithm for Moreau's Sweeping Processes",
   arXiv:2501.04781, https://arxiv.org/abs/2501.04781. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04781.Defs

import Papers.arxiv_2501_04781.ApproxProjection
import Papers.arxiv_2501_04781.CatchingUpGrid
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Inexact Catching-Up Algorithm: A Priori Bounds and Differential Inclusion

Formalization of Theorem 3.2 in Section 3 of Garrido–Lioi–Vilches
(`arXiv:2501.04781`):

- **Part (a)(i)–(vi)**: Uniform a priori bounds on the distance to $C(\theta_n(t))$, the
  iterates $x_n(\theta_n(t)) - x_0$, the trajectory $x_n(t)$, the step increment
  $x_n(\theta_n(t)) - x_n(\delta_n(t))$, and the interpolation error
  $x_n(t) - x_n(\theta_n(t))$.
- **Part (b)**: Cross-grid distance bound $d_{C(\theta_n(t))}(x_m(t))$.
- **Part (c)**: Uniform almost-everywhere derivative bound $\|\dot{x}_n(t)\| \le K_7$.
- **Part (d)**: Discrete proximal subdifferential inclusion for $\dot{x}_n(t)$ on
  $]t_k^n, t_{k+1}^n[$.

## Main declarations

- `Papers.arxiv_2501_04781.inexactCatchingUp_properties` (Theorem 3.2(a)–(d)).

## Source correspondence

- `Inexact_Catching-Up_Algorithm_for_Moreau_s_Sweeping_Processes_arxiv.tex` (`arXiv:2501.04781`):
  - Section 3, Theorem 3.2.

## Formalization Notes

None.
-/

public section

open Filter intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2501_04781

/-! ### Theorem 3.2: A Priori Bounds and Differential Inclusion -/

section SchemeProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma discrete_gronwall_bound {n : ℕ} {u : ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu_nonneg : ∀ j ≤ n, 0 ≤ u j) (hu0 : u 0 = 0)
    (hrec : ∀ k < n, u (k + 1) ≤ (1 + a) * u k + b) :
    ∀ k ≤ n, u k ≤ (k : ℝ) * b * Real.exp ((k : ℝ) * a) := by
  intro k hk
  induction k with
  | zero =>
    simp [hu0]
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    have hstep := hrec k hk_lt
    have hih := ih hk_lt.le
    have hexp1 : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    have hexp2 : 1 ≤ Real.exp (((k : ℝ) + 1) * a) := Real.one_le_exp (by positivity)
    have hterm1 : (1 + a) * u k ≤ Real.exp a * ((k : ℝ) * b * Real.exp ((k : ℝ) * a)) :=
      mul_le_mul hexp1 hih (hu_nonneg k hk_lt.le) (Real.exp_nonneg a)
    have hterm2 : b ≤ b * Real.exp (((k : ℝ) + 1) * a) :=
      le_mul_of_one_le_right hb hexp2
    have hprod : Real.exp a * ((k : ℝ) * b * Real.exp ((k : ℝ) * a)) =
        (k : ℝ) * b * Real.exp (((k : ℝ) + 1) * a) := by
      have : ((k : ℝ) + 1) * a = a + (k : ℝ) * a := by ring
      rw [this, Real.exp_add]
      ring
    calc u (k + 1) ≤ (1 + a) * u k + b := hstep
      _ ≤ (k : ℝ) * b * Real.exp (((k : ℝ) + 1) * a) + b * Real.exp (((k : ℝ) + 1) * a) := by
          linarith
      _ = ((k : ℝ) + 1) * b * Real.exp (((k : ℝ) + 1) * a) := by ring
      _ = ((k + 1 : ℕ) : ℝ) * b * Real.exp (((k + 1 : ℕ) : ℝ) * a) := by push_cast; rfl

/-- **Theorem 3.2 (`arXiv:2501.04781`, Section 3)**: a priori estimates (a)(i)–(vi), cross-grid
estimate (b), uniform almost-everywhere derivative bound (c), and discrete proximal subdifferential
inclusion (d) for the inexact catching-up algorithm. -/
theorem inexactCatchingUp_properties
    [CompleteSpace H]
    {C : ℝ → Set H} {F : ℝ → H → Set H} {f : ℝ → H → H}
    {h : H → ℝ} {T L_h γ L_C : ℝ} {x₀ : H} {ε η : ℕ → ℝ}
    {xGrid : ℕ → ℕ → H} {xCurve : ℕ → ℝ → H}
    (hT : 0 < T)
    (_hF1 : HypF1 F T)
    (hF2 : HypF2 F T h L_h)
    (hF3 : HypF3 F T γ f)
    (hLC : 0 ≤ L_C)
    (hx₀ : x₀ ∈ C 0)
    (hC_ne : ∀ t ∈ Set.Icc 0 T, (C t).Nonempty)
    (hC_cl : ∀ t ∈ Set.Icc 0 T, IsClosed (C t))
    (hC_fin : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, Metric.hausdorffEDist (C t) (C s) ≠ ⊤)
    (hC_lip : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T,
      Metric.hausdorffDist (C t) (C s) ≤ L_C * |t - s|)
    (h_tol : ∀ n > 0, 0 < ε n ∧ 0 < η n)
    (hε_lim : Tendsto (fun n ↦ ε n / (T / (n : ℝ)) ^ 2) atTop (𝓝 0))
    (hη_lim : Tendsto (fun n ↦ η n / (T / (n : ℝ))) atTop (𝓝 0))
    (hseq : IsInexactCatchingUpSeq C f T x₀ ε η xGrid xCurve) :
    -- Part (a): uniform a priori bounds
    (∃ K₁ ≥ 0, ∃ K₂ ≥ 0, ∃ K₃ ≥ 0, ∃ K₄ ≥ 0, ∃ K₅ ≥ 0,
      ∀ n > 0, ∀ t ∈ Set.Icc 0 T,
        -- (a)(i)
        Metric.infDist
          (xCurve n (gridStepLeft T n t) +
            ∫ s in gridStepLeft T n t..gridStepRight T n t,
              f s (xCurve n (gridStepLeft T n t)))
          (C (gridStepRight T n t)) ≤
          (L_C + h (xCurve n (gridStepLeft T n t)) + Real.sqrt γ) * (T / (n : ℝ)) + η n ∧
        -- (a)(ii)
        ‖xCurve n (gridStepRight T n t) - x₀‖ ≤ K₁ ∧
        -- (a)(iii)
        ‖xCurve n t‖ ≤ K₂ ∧
        -- (a)(iv)
        Metric.infDist
          (xCurve n (gridStepLeft T n t) +
            ∫ s in gridStepLeft T n t..gridStepRight T n t,
              f s (xCurve n (gridStepLeft T n t)))
          (C (gridStepRight T n t)) ≤
          K₃ * (T / (n : ℝ)) + η n ∧
        -- (a)(v)
        ‖xCurve n (gridStepRight T n t) - xCurve n (gridStepLeft T n t)‖ ≤
          K₄ * (T / (n : ℝ)) + Real.sqrt (ε n) + η n ∧
        -- (a)(vi)
        ‖xCurve n t - xCurve n (gridStepRight T n t)‖ ≤
          K₅ * (T / (n : ℝ)) + 2 * Real.sqrt (ε n) + 2 * η n) ∧
    -- Part (b): cross-grid distance estimate
    (∃ K₆ > 0, ∀ m > 0, ∀ n > 0, ∀ t ∈ Set.Icc 0 T,
      Metric.infDist (xCurve m t) (C (gridStepRight T n t)) ≤
        K₆ * (T / (m : ℝ)) + L_C * (T / (n : ℝ)) + 2 * Real.sqrt (ε m) + 3 * η m) ∧
    -- Part (c): uniform almost-everywhere derivative bound
    (∃ K₇ > 0, ∀ n > 0,
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
        ∃ dx : H, HasDerivAt (xCurve n) dx t ∧ ‖dx‖ ≤ K₇) ∧
    -- Part (d): discrete proximal subdifferential inclusion
    (∃ K₃ ≥ 0,
      let σ : ℕ → ℝ := fun n ↦ 2 * ε n + 2 * K₃ * η n * (T / (n : ℝ)) + 4 * η n ^ 2
      let lam_n : ℕ → ℝ → ℝ := fun n t ↦
        4 * Real.sqrt (σ n) +
          (L_C + h (xCurve n (gridStepLeft T n t)) + Real.sqrt γ) * (T / (n : ℝ)) + η n
      Tendsto (fun n ↦ Real.sqrt (σ n) / (T / (n : ℝ))) atTop (𝓝 0) ∧
      ∀ n > 0, ∀ k < n, ∃ v ∈ C (gridTime T n (k + 1)),
        ‖v - xCurve n (gridTime T n (k + 1))‖ < 2 * Real.sqrt (σ n) + η n ∧
        ∀ᵐ t ∂(MeasureTheory.volume.restrict
            (Set.Ioo (gridTime T n k) (gridTime T n (k + 1)))),
          ∃ dx : H, HasDerivAt (xCurve n) dx t ∧
            dx ∈ (-(lam_n n t / (T / (n : ℝ)))) •
              proximalSubdiff (fun z ↦ Metric.infDist z (C (gridStepRight T n t))) v +
              {f t (xCurve n (gridStepLeft T n t))} +
              Metric.closedBall 0 ((3 * Real.sqrt (σ n) + η n) / (T / (n : ℝ)))) := by
  obtain ⟨hLh_pos, hh_nonneg, hh_lip, hh_bound⟩ := hF2
  obtain ⟨hγ_pos, hf_sel⟩ := hF3
  let μ : ℕ → ℝ := fun n ↦ T / (n : ℝ)
  have hμ_pos : ∀ {n : ℕ}, 0 < n → 0 < μ n := fun hn ↦ div_pos hT (Nat.cast_pos.mpr hn)
  have hμ_le_T : ∀ {n : ℕ}, 0 < n → μ n ≤ T := fun hn ↦ by
    dsimp [μ]
    exact div_le_self hT.le (Nat.one_le_cast.mpr hn)
  -- Norm bound and interval integrability of `f · x`
  have hf_norm_ae : ∀ x : H,
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)), ‖f t x‖ ≤ h x + Real.sqrt γ := by
    intro x
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_restrict_iff' measurableSet_Icc |>.mp (hh_bound x)] with t hdt ht
    have hsel := (hf_sel x).2 t ht
    rw [mem_approxProj_iff, zero_sub, norm_neg] at hsel
    have hd_nonneg : 0 ≤ Metric.infDist 0 (F t x) := Metric.infDist_nonneg
    have hsq : ‖f t x‖ ^ 2 < (Metric.infDist 0 (F t x) + Real.sqrt γ) ^ 2 := by
      have : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ_pos.le
      nlinarith [Real.sqrt_nonneg γ]
    have hlt : ‖f t x‖ ≤ Metric.infDist 0 (F t x) + Real.sqrt γ := by
      nlinarith [norm_nonneg (f t x), Real.sqrt_nonneg γ]
    linarith [hdt ht]
  have hf_int_Icc : ∀ (x : H) {a b : ℝ}, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T →
      IntervalIntegrable (fun s ↦ f s x) volume a b := by
    intro x a b ha hb
    have hsub : Set.uIoc a b ⊆ Set.Icc 0 T := by
      intro s hs
      rw [Set.mem_uIoc] at hs
      rcases hs with ⟨has, hsb⟩ | ⟨hbs, hsa⟩
      · exact ⟨ha.1.trans has.le, hsb.trans hb.2⟩
      · exact ⟨hb.1.trans hbs.le, hsa.trans ha.2⟩
    have hae_uIoc : ∀ᵐ s ∂(volume.restrict (Set.uIoc a b)), ‖f s x‖ ≤ h x + Real.sqrt γ := by
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [ae_restrict_iff' measurableSet_Icc |>.mp (hf_norm_ae x)] with s hs hmem
      exact hs (hsub hmem)
    have : Fact (volume (Set.uIoc a b) < ⊤) := ⟨measure_Ioc_lt_top⟩
    exact intervalIntegrable_iff.mpr
      (Integrable.of_bound ((hf_sel x).1.mono_set hsub) (h x + Real.sqrt γ) hae_uIoc)
  have hf_integral_norm_le : ∀ (x : H) {a b : ℝ}, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T → a ≤ b →
      ‖∫ s in a..b, f s x‖ ≤ (h x + Real.sqrt γ) * (b - a) := by
    intro x a b ha hb hab
    have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc a b → ‖f s x‖ ≤ h x + Real.sqrt γ := by
      rw [Set.uIoc_of_le hab]
      filter_upwards [ae_restrict_iff' measurableSet_Icc |>.mp (hf_norm_ae x)] with s hs hmem
      exact hs (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha.1 hb.2) hmem)
    simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using
      intervalIntegral.norm_integral_le_of_norm_le_const_ae hae
  -- Bound on `𝔠 := sup (√ε_n + η_n) / μ_n`
  have hμ_tendsto : Tendsto μ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsqrt_eps_lim : Tendsto (fun n ↦ Real.sqrt (ε n) / μ n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using Real.continuous_sqrt.continuousAt.tendsto.comp hε_lim)
    by_cases hn : n = 0
    · subst hn; simp [μ]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have hμp := hμ_pos hn_pos
      have hεp := (h_tol n hn_pos).1
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq : (Real.sqrt (ε n) / μ n) ^ 2 = ε n / μ n ^ 2 := by
        rw [div_pow, Real.sq_sqrt hεp.le]
      have h1 : Real.sqrt (ε n) / μ n ≤ Real.sqrt ((Real.sqrt (ε n) / μ n) ^ 2) :=
        (Real.sqrt_sq (by positivity)).ge
      rwa [hsq] at h1
  have hq_lim : Tendsto (fun n ↦ (Real.sqrt (ε n) + η n) / μ n) atTop (𝓝 0) := by
    have : (fun n ↦ (Real.sqrt (ε n) + η n) / μ n) =
        fun n ↦ Real.sqrt (ε n) / μ n + η n / μ n := by ext n; ring
    rw [this]
    simpa using hsqrt_eps_lim.add hη_lim
  obtain ⟨𝔠₀, h𝔠₀⟩ := hq_lim.bddAbove_range
  let 𝔠 : ℝ := max 0 𝔠₀
  have h𝔠_nonneg : 0 ≤ 𝔠 := le_max_left _ _
  have htol_le_𝔠 : ∀ {n : ℕ}, 0 < n → Real.sqrt (ε n) + η n ≤ 𝔠 * μ n := by
    intro n hn
    have hmem : (Real.sqrt (ε n) + η n) / μ n ≤ 𝔠 :=
      (h𝔠₀ ⟨n, rfl⟩).trans (le_max_right _ _)
    exact (div_le_iff₀ (hμ_pos hn)).mp hmem
  -- Define the explicit constants K₁..K₇ from Theorem 3.2
  let K₁ : ℝ := T * (L_C + 2 * h x₀ + 2 * Real.sqrt γ + 𝔠) * Real.exp (2 * L_h * T)
  let K₂ : ℝ := K₁ + ‖x₀‖ + T * (L_C + 2 * (h x₀ + L_h * K₁ + Real.sqrt γ) + 𝔠)
  let K₃ : ℝ := L_C + h x₀ + L_h * (K₂ + ‖x₀‖) + Real.sqrt γ
  let K₄ : ℝ := L_C + 2 * (h x₀ + L_h * K₁ + Real.sqrt γ)
  let K₅ : ℝ := K₄ + L_C + 2 * (h x₀ + L_h * K₁) + 2 * Real.sqrt γ
  let K₆ : ℝ := K₅ + L_C
  let K₇ : ℝ := 𝔠 + L_C + 2 * (h x₀ + L_h * K₁ + Real.sqrt γ)
  have hK₁_pos : 0 < K₁ := by
    have := hh_nonneg x₀
    have := Real.sqrt_pos.mpr hγ_pos
    positivity
  have hK₂_pos : 0 < K₂ := by
    have := hh_nonneg x₀
    have := Real.sqrt_pos.mpr hγ_pos
    positivity
  have hK₃_pos : 0 < K₃ := by
    have := hh_nonneg x₀
    have := Real.sqrt_pos.mpr hγ_pos
    positivity
  have hK₄_pos : 0 < K₄ := by
    have := hh_nonneg x₀
    have := Real.sqrt_pos.mpr hγ_pos
    positivity
  have hK₅_pos : 0 < K₅ := by
    have := hh_nonneg x₀
    have := Real.sqrt_pos.mpr hγ_pos
    positivity
  have hK₆_pos : 0 < K₆ := by positivity
  have hK₇_pos : 0 < K₇ := by
    have := hh_nonneg x₀
    have := Real.sqrt_pos.mpr hγ_pos
    positivity
  -- Every discrete iterate `xGrid n k` (`k ≤ n`) lies within `η n` of `C (gridTime T n k)`
  have hgrid_mem_enlargement : ∀ {n k : ℕ}, 0 < n → k ≤ n →
      ∃ s ∈ C (gridTime T n k), ‖xGrid n k - s‖ ≤ η n := by
    intro n k hn hk
    obtain ⟨hx0, hstep, _⟩ := hseq n hn
    cases k with
    | zero =>
      rw [hx0, gridTime_zero]
      exact ⟨x₀, hx₀, by rw [sub_self, norm_zero]; exact (h_tol n hn).2.le⟩
    | succ j =>
      have hj : j < n := Nat.lt_of_succ_le hk
      have htk1 : gridTime T n (j + 1) ∈ Set.Icc 0 T := gridTime_mem_Icc hT.le hn hk
      have hη_pos := (h_tol n hn).2
      have hmem := hstep j hj
      rw [mem_approxProjEta_iff_of_isClosed (hC_cl _ htk1) hη_pos.le] at hmem
      obtain ⟨s, hsC, b, hb, hsb_eq⟩ := hmem.1
      rw [Metric.mem_closedBall, dist_zero_right] at hb
      refine ⟨s, hsC, ?_⟩
      dsimp only at hsb_eq
      have : xGrid n (j + 1) - s = b := sub_eq_iff_eq_add.mpr (by rw [← hsb_eq, add_comm])
      rw [this]
      exact hb
  -- Bound on `Metric.infDist (xGrid n k + ∫_{t_k}^{t_{k+1}} f(s, xGrid n k)) (C (t_{k+1}))`
  have hstep_dist_bound : ∀ {n k : ℕ}, 0 < n → k < n →
      Metric.infDist
        (xGrid n k + ∫ s in gridTime T n k..gridTime T n (k + 1), f s (xGrid n k))
        (C (gridTime T n (k + 1))) ≤
        (L_C + h (xGrid n k) + Real.sqrt γ) * μ n + η n := by
    intro n k hn hk
    set tk : ℝ := gridTime T n k
    set tk1 : ℝ := gridTime T n (k + 1)
    have htk : tk ∈ Set.Icc 0 T := gridTime_mem_Icc hT.le hn hk.le
    have htk1 : tk1 ∈ Set.Icc 0 T := gridTime_mem_Icc hT.le hn (Nat.succ_le_of_lt hk)
    obtain ⟨s, hsC, hxs⟩ := hgrid_mem_enlargement hn hk.le
    have hd_tk1_xk : Metric.infDist (xGrid n k) (C tk1) ≤ L_C * μ n + η n := by
      have hd_tk_xk : Metric.infDist (xGrid n k) (C tk) ≤ η n := by
        calc Metric.infDist (xGrid n k) (C tk) ≤ dist (xGrid n k) s :=
              Metric.infDist_le_dist_of_mem hsC
          _ = ‖xGrid n k - s‖ := dist_eq_norm _ _
          _ ≤ η n := hxs
      have hhaus :=
        Metric.infDist_le_infDist_add_hausdorffDist (x := xGrid n k) (hC_fin tk htk tk1 htk1)
      have hlip := hC_lip tk htk tk1 htk1
      have hdiff : |tk - tk1| = μ n := by
        have : tk - tk1 = -μ n := by dsimp [tk, tk1, μ]; rw [gridTime_succ]; ring
        rw [this, abs_neg, abs_of_pos (hμ_pos hn)]
      have hmul : Metric.hausdorffDist (C tk) (C tk1) ≤ L_C * μ n := by
        simpa [hdiff] using hlip
      linarith only [hd_tk_xk, hhaus, hmul]
    have hlip_dist :
        Metric.infDist (xGrid n k + ∫ s in tk..tk1, f s (xGrid n k)) (C tk1) ≤
          Metric.infDist (xGrid n k) (C tk1) + ‖∫ s in tk..tk1, f s (xGrid n k)‖ := by
      have h1 := (Metric.lipschitz_infDist_pt (C tk1)).dist_le_mul
        (xGrid n k + ∫ s in tk..tk1, f s (xGrid n k)) (xGrid n k)
      have h1' : dist (Metric.infDist (xGrid n k + ∫ s in tk..tk1, f s (xGrid n k)) (C tk1))
          (Metric.infDist (xGrid n k) (C tk1)) ≤ ‖∫ s in tk..tk1, f s (xGrid n k)‖ := by
        simpa [one_mul, dist_eq_norm] using h1
      rw [Real.dist_eq] at h1'
      linarith [le_abs_self
        (Metric.infDist (xGrid n k + ∫ s in tk..tk1, f s (xGrid n k)) (C tk1) -
          Metric.infDist (xGrid n k) (C tk1))]
    have hint_norm :
        ‖∫ s in tk..tk1, f s (xGrid n k)‖ ≤ (h (xGrid n k) + Real.sqrt γ) * μ n := by
      have hle : tk ≤ tk1 := gridTime_mono hT.le n (Nat.le_succ k)
      have hsub : tk1 - tk = μ n := by dsimp [tk, tk1, μ]; rw [gridTime_succ]; ring
      simpa [hsub] using hf_integral_norm_le (xGrid n k) htk htk1 hle
    linarith
  -- Bounds on `‖xGrid n (k + 1) - (xGrid n k + ∫ f)‖` and `‖xGrid n (k + 1) - xGrid n k‖`
  have hstep_diff_bound : ∀ {n k : ℕ}, 0 < n → k < n →
      ‖xGrid n (k + 1) -
          (xGrid n k + ∫ s in gridTime T n k..gridTime T n (k + 1), f s (xGrid n k))‖ ≤
        (L_C + h (xGrid n k) + Real.sqrt γ) * μ n + η n + Real.sqrt (ε n) ∧
      ‖xGrid n (k + 1) - xGrid n k‖ ≤
        (L_C + 2 * h (xGrid n k) + 2 * Real.sqrt γ) * μ n + η n + Real.sqrt (ε n) := by
    intro n k hn hk
    set tk : ℝ := gridTime T n k
    set tk1 : ℝ := gridTime T n (k + 1)
    set τ : H := xGrid n k + ∫ s in tk..tk1, f s (xGrid n k)
    have htk : tk ∈ Set.Icc 0 T := gridTime_mem_Icc hT.le hn hk.le
    have htk1 : tk1 ∈ Set.Icc 0 T := gridTime_mem_Icc hT.le hn (Nat.succ_le_of_lt hk)
    obtain ⟨_, hstep, _⟩ := hseq n hn
    obtain ⟨hε, _⟩ := h_tol n hn
    have hmem := hstep k hk
    rw [mem_approxProjEta_iff_of_isClosed (hC_cl _ htk1) (h_tol n hn).2.le] at hmem
    have hlt_sq : ‖τ - xGrid n (k + 1)‖ ^ 2 < Metric.infDist τ (C tk1) ^ 2 + ε n := hmem.2
    have hlt1 : ‖xGrid n (k + 1) - τ‖ ≤ Metric.infDist τ (C tk1) + Real.sqrt (ε n) := by
      rw [norm_sub_rev]
      have hd_nonneg : 0 ≤ Metric.infDist τ (C tk1) := Metric.infDist_nonneg
      have hsq :
          ‖τ - xGrid n (k + 1)‖ ^ 2 < (Metric.infDist τ (C tk1) + Real.sqrt (ε n)) ^ 2 := by
        have hsqrt_sq : Real.sqrt (ε n) ^ 2 = ε n := Real.sq_sqrt hε.le
        have hprod_nonneg : 0 ≤ 2 * Metric.infDist τ (C tk1) * Real.sqrt (ε n) :=
          mul_nonneg (mul_nonneg (by norm_num) hd_nonneg) (Real.sqrt_nonneg (ε n))
        have hexp : (Metric.infDist τ (C tk1) + Real.sqrt (ε n)) ^ 2 =
            Metric.infDist τ (C tk1) ^ 2 + 2 * Metric.infDist τ (C tk1) * Real.sqrt (ε n) +
              Real.sqrt (ε n) ^ 2 := by ring
        linarith only [hlt_sq, hsqrt_sq, hprod_nonneg, hexp]
      by_contra hnot
      push Not at hnot
      have hsq_ge :
          (Metric.infDist τ (C tk1) + Real.sqrt (ε n)) ^ 2 ≤ ‖τ - xGrid n (k + 1)‖ ^ 2 :=
        pow_le_pow_left₀ (add_nonneg hd_nonneg (Real.sqrt_nonneg (ε n))) hnot.le 2
      linarith only [hsq, hsq_ge]
    have hbd1 : ‖xGrid n (k + 1) - τ‖ ≤
        (L_C + h (xGrid n k) + Real.sqrt γ) * μ n + η n + Real.sqrt (ε n) := by
      linarith [hstep_dist_bound hn hk]
    have hint_norm :
        ‖∫ s in tk..tk1, f s (xGrid n k)‖ ≤ (h (xGrid n k) + Real.sqrt γ) * μ n := by
      have hle : tk ≤ tk1 := gridTime_mono hT.le n (Nat.le_succ k)
      have hsub : tk1 - tk = μ n := by dsimp [tk, tk1, μ]; rw [gridTime_succ]; ring
      simpa [hsub] using hf_integral_norm_le (xGrid n k) htk htk1 hle
    have hsplit : xGrid n (k + 1) - xGrid n k =
        (xGrid n (k + 1) - τ) + ∫ s in tk..tk1, f s (xGrid n k) := by
      dsimp [τ]; abel
    refine ⟨hbd1, ?_⟩
    calc ‖xGrid n (k + 1) - xGrid n k‖
        ≤ ‖xGrid n (k + 1) - τ‖ + ‖∫ s in tk..tk1, f s (xGrid n k)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ (L_C + 2 * h (xGrid n k) + 2 * Real.sqrt γ) * μ n + η n + Real.sqrt (ε n) := by
          linarith
  -- Discrete Grönwall bound on `‖xGrid n k - x₀‖ ≤ K₁` for all `k ≤ n`
  have hgrid_x0_bound : ∀ {n k : ℕ}, 0 < n → k ≤ n → ‖xGrid n k - x₀‖ ≤ K₁ := by
    intro n k hn hk
    obtain ⟨hx0, _, _⟩ := hseq n hn
    let a : ℝ := 2 * L_h * μ n
    let b : ℝ := (L_C + 2 * h x₀ + 2 * Real.sqrt γ) * μ n + η n + Real.sqrt (ε n)
    have ha : 0 ≤ a := by have := hμ_pos hn; positivity
    have hb : 0 ≤ b := by
      have := hμ_pos hn; have := hh_nonneg x₀; have := (h_tol n hn).2
      positivity
    have hrec : ∀ j < n, ‖xGrid n (j + 1) - x₀‖ ≤ (1 + a) * ‖xGrid n j - x₀‖ + b := by
      intro j hj
      have hlip_h : h (xGrid n j) ≤ h x₀ + L_h * ‖xGrid n j - x₀‖ := by
        have hd := hh_lip.dist_le_mul (xGrid n j) x₀
        rw [Real.coe_toNNReal L_h hLh_pos.le, Real.dist_eq, dist_eq_norm] at hd
        linarith [le_abs_self (h (xGrid n j) - h x₀)]
      have hdiff := (hstep_diff_bound hn hj).2
      have htri : ‖xGrid n (j + 1) - x₀‖ ≤ ‖xGrid n j - x₀‖ + ‖xGrid n (j + 1) - xGrid n j‖ := by
        have hrew : xGrid n (j + 1) - x₀ = (xGrid n j - x₀) + (xGrid n (j + 1) - xGrid n j) := by
          abel
        rw [hrew]; exact norm_add_le _ _
      have hμ_nonneg := (hμ_pos hn).le
      have hmul_h : 2 * h (xGrid n j) * μ n ≤ 2 * (h x₀ + L_h * ‖xGrid n j - x₀‖) * μ n :=
        mul_le_mul_of_nonneg_right (by linarith only [hlip_h]) hμ_nonneg
      have hdist_expand :
          (L_C + 2 * h (xGrid n j) + 2 * Real.sqrt γ) * μ n + η n + Real.sqrt (ε n) =
            (L_C + 2 * Real.sqrt γ) * μ n + 2 * h (xGrid n j) * μ n + η n + Real.sqrt (ε n) := by
        ring
      have hrhs_expand :
          (1 + a) * ‖xGrid n j - x₀‖ + b =
            ‖xGrid n j - x₀‖ + (L_C + 2 * Real.sqrt γ) * μ n +
              2 * (h x₀ + L_h * ‖xGrid n j - x₀‖) * μ n + η n + Real.sqrt (ε n) := by
        dsimp [a, b]; ring
      linarith only [htri, hdiff, hmul_h, hdist_expand, hrhs_expand]
    have hgron := discrete_gronwall_bound (u := fun j ↦ ‖xGrid n j - x₀‖) ha hb
      (fun _ _ ↦ norm_nonneg _) (by rw [hx0, sub_self, norm_zero]) hrec k hk
    have hk_le_n : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hkμ : (k : ℝ) * μ n ≤ T := by
      calc (k : ℝ) * μ n ≤ (n : ℝ) * (T / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hk_le_n (hμ_pos hn).le
        _ = T := mul_div_cancel₀ T hn_ne
    have hb_le : b ≤ (L_C + 2 * h x₀ + 2 * Real.sqrt γ + 𝔠) * μ n := by
      have htol := htol_le_𝔠 hn
      dsimp [b]
      linarith
    have hkb : (k : ℝ) * b ≤ T * (L_C + 2 * h x₀ + 2 * Real.sqrt γ + 𝔠) := by
      calc (k : ℝ) * b ≤ (k : ℝ) * ((L_C + 2 * h x₀ + 2 * Real.sqrt γ + 𝔠) * μ n) :=
            mul_le_mul_of_nonneg_left hb_le (Nat.cast_nonneg k)
        _ = ((k : ℝ) * μ n) * (L_C + 2 * h x₀ + 2 * Real.sqrt γ + 𝔠) := by ring
        _ ≤ T * (L_C + 2 * h x₀ + 2 * Real.sqrt γ + 𝔠) := by
            have := hh_nonneg x₀
            have := Real.sqrt_pos.mpr hγ_pos
            exact mul_le_mul_of_nonneg_right hkμ (by positivity)
    have hexp_le : Real.exp ((k : ℝ) * a) ≤ Real.exp (2 * L_h * T) := by
      apply Real.exp_le_exp.mpr
      have : (k : ℝ) * a = 2 * L_h * ((k : ℝ) * μ n) := by dsimp [a]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hkμ (by positivity)
    calc ‖xGrid n k - x₀‖ ≤ (k : ℝ) * b * Real.exp ((k : ℝ) * a) := hgron
      _ ≤ (T * (L_C + 2 * h x₀ + 2 * Real.sqrt γ + 𝔠)) * Real.exp (2 * L_h * T) :=
          mul_le_mul hkb hexp_le (Real.exp_nonneg _) (by
            have := hh_nonneg x₀; have := Real.sqrt_pos.mpr hγ_pos; positivity)
      _ = K₁ := rfl
  -- Bound on `h (xGrid n k) ≤ h x₀ + L_h * K₁` for all `k ≤ n`
  have hh_grid_bound : ∀ {n k : ℕ}, 0 < n → k ≤ n → h (xGrid n k) ≤ h x₀ + L_h * K₁ := by
    intro n k hn hk
    have hd := hh_lip.dist_le_mul (xGrid n k) x₀
    rw [Real.coe_toNNReal L_h hLh_pos.le, Real.dist_eq, dist_eq_norm] at hd
    have h1 : h (xGrid n k) - h x₀ ≤ L_h * ‖xGrid n k - x₀‖ :=
      (le_abs_self _).trans hd
    have hmul : L_h * ‖xGrid n k - x₀‖ ≤ L_h * K₁ :=
      mul_le_mul_of_nonneg_left (hgrid_x0_bound hn hk) hLh_pos.le
    linarith only [h1, hmul]
  -- Helper linking `xCurve n` on `[0, T]` to `xGrid n`
  have hcurve_val_bound : ∀ {n : ℕ}, 0 < n → ∀ t ∈ Set.Icc 0 T,
      ‖xCurve n t‖ ≤ K₂ ∧
      ‖xCurve n t - xCurve n (gridStepRight T n t)‖ ≤ K₅ * μ n + 2 * Real.sqrt (ε n) + 2 * η n := by
    intro n hn t ht
    obtain ⟨_, _, hcurve_eq⟩ := hseq n hn
    obtain ⟨hk, hL, hR, htIcc⟩ := grid_index_spec hT hn ht
    set k : ℕ := if t = T then n - 1 else ⌊t / (T / (n : ℝ))⌋₊
    have hcurve_t : xCurve n t = inexactCatchingUpInterp T n f (xGrid n) t := hcurve_eq t ht
    have hcurve_R : xCurve n (gridStepRight T n t) = xGrid n (k + 1) := by
      rw [hcurve_eq _ (gridStepRight_mem_Icc hT hn ht),
        (interp_at_grid_endpoints hT hn f (xGrid n) ht).2]
    rcases eq_or_lt_of_le htIcc.1 with htk_eq | htk_lt
    · -- `t = gridTime T n k`
      have hcurve_tk : xCurve n t = xGrid n k := by
        rw [hcurve_t, ← htk_eq, inexactCatchingUpInterp_gridTime hT hn hk.le]
      have hxk_norm : ‖xGrid n k‖ ≤ K₁ + ‖x₀‖ := by
        have : xGrid n k = (xGrid n k - x₀) + x₀ := by abel
        rw [this]
        linarith [norm_add_le (xGrid n k - x₀) x₀, hgrid_x0_bound hn hk.le]
      have hdiff_k : ‖xGrid n (k + 1) - xGrid n k‖ ≤
          K₄ * μ n + Real.sqrt (ε n) + η n := by
        have h1 := (hstep_diff_bound hn hk).2
        have hh1 := hh_grid_bound hn hk.le
        have hμ_nonneg := (hμ_pos hn).le
        have hmul :
            (L_C + 2 * h (xGrid n k) + 2 * Real.sqrt γ) * μ n ≤ K₄ * μ n := by
          dsimp [K₄]
          exact mul_le_mul_of_nonneg_right (by linarith only [hh1]) hμ_nonneg
        linarith only [h1, hmul]
      refine ⟨?_, ?_⟩
      · rw [hcurve_tk]
        have : 0 ≤ T * (L_C + 2 * (h x₀ + L_h * K₁ + Real.sqrt γ) + 𝔠) := by
          have := hh_nonneg x₀; have := Real.sqrt_pos.mpr hγ_pos; positivity
        dsimp [K₂]
        linarith
      · rw [hcurve_tk, hcurve_R, norm_sub_rev]
        have hμ_nonneg := (hμ_pos hn).le
        have hε_nonneg := Real.sqrt_nonneg (ε n)
        have hη_nonneg := (h_tol n hn).2.le
        have hK_le : K₄ ≤ K₅ := by
          have : 0 ≤ L_C + 2 * (h x₀ + L_h * K₁ + Real.sqrt γ) := by
            have := hh_nonneg x₀; have := Real.sqrt_pos.mpr hγ_pos; positivity
          dsimp [K₅]
          linarith
        have hmul : K₄ * μ n ≤ K₅ * μ n := mul_le_mul_of_nonneg_right hK_le hμ_nonneg
        linarith only [hdiff_k, hmul, hε_nonneg, hη_nonneg]
    · -- `t ∈ Set.Ioc (gridTime T n k) (gridTime T n (k + 1))`
      set tk : ℝ := gridTime T n k
      set tk1 : ℝ := gridTime T n (k + 1)
      have htk_mem : tk ∈ Set.Icc 0 T := gridTime_mem_Icc hT.le hn hk.le
      have htk1_mem : tk1 ∈ Set.Icc 0 T := gridTime_mem_Icc hT.le hn (Nat.succ_le_of_lt hk)
      have hformula :=
        inexactCatchingUpInterp_eq_of_mem_Ioc hT hn hk f (xGrid n) ⟨htk_lt, htIcc.2⟩
      rw [← hcurve_t] at hformula
      set α : ℝ := (t - tk) / μ n
      have hα_nonneg : 0 ≤ α := div_nonneg (sub_nonneg.mpr htIcc.1) (hμ_pos hn).le
      have hα_le_one : α ≤ 1 := by
        rw [div_le_one (hμ_pos hn)]
        have : tk1 = tk + μ n := gridTime_succ T n k
        linarith [htIcc.2]
      have hdiff1 := (hstep_diff_bound hn hk).1
      have hh1 := hh_grid_bound hn hk.le
      have hμ_nonneg := (hμ_pos hn).le
      have hdiff1' :
          ‖xGrid n (k + 1) - (xGrid n k + ∫ s in tk..tk1, f s (xGrid n k))‖ ≤
            (L_C + h x₀ + L_h * K₁ + Real.sqrt γ) * μ n + η n + Real.sqrt (ε n) := by
        have hmul :
            (L_C + h (xGrid n k) + Real.sqrt γ) * μ n ≤
              (L_C + h x₀ + L_h * K₁ + Real.sqrt γ) * μ n :=
          mul_le_mul_of_nonneg_right (by linarith only [hh1]) hμ_nonneg
        linarith only [hdiff1, hmul]
      have hint_t : ‖∫ s in tk..t, f s (xGrid n k)‖ ≤ (h x₀ + L_h * K₁ + Real.sqrt γ) * μ n := by
        have h1 := hf_integral_norm_le (xGrid n k) htk_mem ht htIcc.1
        have ht_sub : t - tk ≤ μ n := by
          have : tk1 = tk + μ n := gridTime_succ T n k
          linarith [htIcc.2]
        have hh_nonneg_k : 0 ≤ h (xGrid n k) + Real.sqrt γ := by
          have := hh_nonneg (xGrid n k); have := Real.sqrt_pos.mpr hγ_pos; positivity
        have h2 : (h (xGrid n k) + Real.sqrt γ) * (t - tk) ≤
            (h x₀ + L_h * K₁ + Real.sqrt γ) * μ n :=
          mul_le_mul (by linarith only [hh1]) ht_sub (sub_nonneg.mpr htIcc.1)
            (by linarith only [hh_nonneg_k, hh1])
        linarith only [h1, h2]
      have hxk_norm : ‖xGrid n k‖ ≤ K₁ + ‖x₀‖ := by
        have : xGrid n k = (xGrid n k - x₀) + x₀ := by abel
        rw [this]
        linarith [norm_add_le (xGrid n k - x₀) x₀, hgrid_x0_bound hn hk.le]
      have h_rem_norm :
          ‖α • (xGrid n (k + 1) - xGrid n k - ∫ s in tk..tk1, f s (xGrid n k))‖ ≤
            (L_C + h x₀ + L_h * K₁ + Real.sqrt γ) * μ n + η n + Real.sqrt (ε n) := by
        rw [norm_smul, Real.norm_of_nonneg hα_nonneg]
        have heq_sub : xGrid n (k + 1) - xGrid n k - ∫ s in tk..tk1, f s (xGrid n k) =
            xGrid n (k + 1) - (xGrid n k + ∫ s in tk..tk1, f s (xGrid n k)) := by abel
        rw [heq_sub]
        exact (mul_le_of_le_one_left (norm_nonneg _) hα_le_one).trans hdiff1'
      refine ⟨?_, ?_⟩
      · -- (a)(iii): `‖xCurve n t‖ ≤ K₂`
        have htri : ‖xCurve n t‖ ≤ ‖xGrid n k‖ +
            ‖α • (xGrid n (k + 1) - xGrid n k - ∫ s in tk..tk1, f s (xGrid n k))‖ +
            ‖∫ s in tk..t, f s (xGrid n k)‖ := by
          rw [hformula]
          linarith [norm_add_le (xGrid n k +
            α • (xGrid n (k + 1) - xGrid n k - ∫ s in tk..tk1, f s (xGrid n k)))
            (∫ s in tk..t, f s (xGrid n k)),
            norm_add_le (xGrid n k)
              (α • (xGrid n (k + 1) - xGrid n k - ∫ s in tk..tk1, f s (xGrid n k)))]
        have htol := htol_le_𝔠 hn
        have hμT := hμ_le_T hn
        have hpos_coef : 0 ≤ L_C + 2 * (h x₀ + L_h * K₁ + Real.sqrt γ) + 𝔠 := by
          have := hh_nonneg x₀; have := Real.sqrt_pos.mpr hγ_pos; positivity
        have hmulT : (L_C + 2 * (h x₀ + L_h * K₁ + Real.sqrt γ) + 𝔠) * μ n ≤
            T * (L_C + 2 * (h x₀ + L_h * K₁ + Real.sqrt γ) + 𝔠) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hμT hpos_coef
        dsimp [K₂]
        linarith
      · -- (a)(vi): `‖xCurve n t - xCurve n (gridStepRight T n t)‖ ≤ K₅ * μ n + 2 * √ε_n + 2 * η_n`
        have hdiff_k : ‖xGrid n (k + 1) - xGrid n k‖ ≤
            K₄ * μ n + Real.sqrt (ε n) + η n := by
          have h1 := (hstep_diff_bound hn hk).2
          have hmul :
              (L_C + 2 * h (xGrid n k) + 2 * Real.sqrt γ) * μ n ≤ K₄ * μ n := by
            dsimp [K₄]
            exact mul_le_mul_of_nonneg_right (by linarith only [hh1]) hμ_nonneg
          linarith only [h1, hmul]
        have hsplit : xCurve n t - xCurve n (gridStepRight T n t) =
            (xGrid n k - xGrid n (k + 1)) +
              α • (xGrid n (k + 1) - xGrid n k - ∫ s in tk..tk1, f s (xGrid n k)) +
              ∫ s in tk..t, f s (xGrid n k) := by
          rw [hformula, hcurve_R]; abel
        have htri : ‖xCurve n t - xCurve n (gridStepRight T n t)‖ ≤
            ‖xGrid n (k + 1) - xGrid n k‖ +
              ‖α • (xGrid n (k + 1) - xGrid n k - ∫ s in tk..tk1, f s (xGrid n k))‖ +
              ‖∫ s in tk..t, f s (xGrid n k)‖ := by
          rw [hsplit, ← norm_neg (xGrid n (k + 1) - xGrid n k), neg_sub]
          linarith [norm_add_le (xGrid n k - xGrid n (k + 1) +
            α • (xGrid n (k + 1) - xGrid n k - ∫ s in tk..tk1, f s (xGrid n k)))
            (∫ s in tk..t, f s (xGrid n k)),
            norm_add_le (xGrid n k - xGrid n (k + 1))
              (α • (xGrid n (k + 1) - xGrid n k - ∫ s in tk..tk1, f s (xGrid n k)))]
        dsimp [K₅]
        linarith
  -- Assemble Part (a)
  have hpart_a :
      ∃ K₁ ≥ 0, ∃ K₂ ≥ 0, ∃ K₃ ≥ 0, ∃ K₄ ≥ 0, ∃ K₅ ≥ 0,
        ∀ n > 0, ∀ t ∈ Set.Icc 0 T,
          Metric.infDist
            (xCurve n (gridStepLeft T n t) +
              ∫ s in gridStepLeft T n t..gridStepRight T n t,
                f s (xCurve n (gridStepLeft T n t)))
            (C (gridStepRight T n t)) ≤
            (L_C + h (xCurve n (gridStepLeft T n t)) + Real.sqrt γ) * (T / (n : ℝ)) + η n ∧
          ‖xCurve n (gridStepRight T n t) - x₀‖ ≤ K₁ ∧
          ‖xCurve n t‖ ≤ K₂ ∧
          Metric.infDist
            (xCurve n (gridStepLeft T n t) +
              ∫ s in gridStepLeft T n t..gridStepRight T n t,
                f s (xCurve n (gridStepLeft T n t)))
            (C (gridStepRight T n t)) ≤
            K₃ * (T / (n : ℝ)) + η n ∧
          ‖xCurve n (gridStepRight T n t) - xCurve n (gridStepLeft T n t)‖ ≤
            K₄ * (T / (n : ℝ)) + Real.sqrt (ε n) + η n ∧
          ‖xCurve n t - xCurve n (gridStepRight T n t)‖ ≤
            K₅ * (T / (n : ℝ)) + 2 * Real.sqrt (ε n) + 2 * η n := by
    refine ⟨K₁, hK₁_pos.le, K₂, hK₂_pos.le, K₃, hK₃_pos.le, K₄, hK₄_pos.le, K₅, hK₅_pos.le, ?_⟩
    intro n hn t ht
    obtain ⟨_, _, hcurve_eq⟩ := hseq n hn
    obtain ⟨hk, hL, hR, _⟩ := grid_index_spec hT hn ht
    set k : ℕ := if t = T then n - 1 else ⌊t / (T / (n : ℝ))⌋₊
    have hcurve_L : xCurve n (gridStepLeft T n t) = xGrid n k := by
      rw [hcurve_eq _ (gridStepLeft_mem_Icc hT hn ht),
        (interp_at_grid_endpoints hT hn f (xGrid n) ht).1]
    have hcurve_R : xCurve n (gridStepRight T n t) = xGrid n (k + 1) := by
      rw [hcurve_eq _ (gridStepRight_mem_Icc hT hn ht),
        (interp_at_grid_endpoints hT hn f (xGrid n) ht).2]
    have hai : Metric.infDist
        (xCurve n (gridStepLeft T n t) +
          ∫ s in gridStepLeft T n t..gridStepRight T n t,
            f s (xCurve n (gridStepLeft T n t)))
        (C (gridStepRight T n t)) ≤
        (L_C + h (xCurve n (gridStepLeft T n t)) + Real.sqrt γ) * (T / (n : ℝ)) + η n := by
      rw [hcurve_L, hL, hR]
      exact hstep_dist_bound hn hk
    have haii : ‖xCurve n (gridStepRight T n t) - x₀‖ ≤ K₁ := by
      rw [hcurve_R]
      exact hgrid_x0_bound hn (Nat.succ_le_of_lt hk)
    obtain ⟨haiii, havi⟩ := hcurve_val_bound hn t ht
    have haiv : Metric.infDist
        (xCurve n (gridStepLeft T n t) +
          ∫ s in gridStepLeft T n t..gridStepRight T n t,
            f s (xCurve n (gridStepLeft T n t)))
        (C (gridStepRight T n t)) ≤ K₃ * (T / (n : ℝ)) + η n := by
      have hlip_h : h (xCurve n (gridStepLeft T n t)) ≤
          h x₀ + L_h * ‖xCurve n (gridStepLeft T n t) - x₀‖ := by
        have hd := hh_lip.dist_le_mul (xCurve n (gridStepLeft T n t)) x₀
        rw [Real.coe_toNNReal L_h hLh_pos.le, Real.dist_eq, dist_eq_norm] at hd
        linarith [le_abs_self (h (xCurve n (gridStepLeft T n t)) - h x₀)]
      have hnorm_L : ‖xCurve n (gridStepLeft T n t) - x₀‖ ≤ K₂ + ‖x₀‖ := by
        have hL_bd := (hcurve_val_bound hn _ (gridStepLeft_mem_Icc hT hn ht)).1
        linarith [norm_sub_le (xCurve n (gridStepLeft T n t)) x₀]
      have hμ_nonneg := (hμ_pos hn).le
      have hmul_h : L_h * ‖xCurve n (gridStepLeft T n t) - x₀‖ ≤ L_h * (K₂ + ‖x₀‖) :=
        mul_le_mul_of_nonneg_left hnorm_L hLh_pos.le
      have hmul_mu :
          (L_C + h (xCurve n (gridStepLeft T n t)) + Real.sqrt γ) * μ n ≤ K₃ * μ n := by
        dsimp [K₃]
        exact mul_le_mul_of_nonneg_right (by linarith only [hlip_h, hmul_h]) hμ_nonneg
      dsimp [μ] at hmul_mu
      linarith only [hai, hmul_mu]
    have hav : ‖xCurve n (gridStepRight T n t) - xCurve n (gridStepLeft T n t)‖ ≤
        K₄ * (T / (n : ℝ)) + Real.sqrt (ε n) + η n := by
      rw [hcurve_L, hcurve_R]
      have h1 := (hstep_diff_bound hn hk).2
      have hh1 := hh_grid_bound hn hk.le
      have hμ_nonneg := (hμ_pos hn).le
      have hmul :
          (L_C + 2 * h (xGrid n k) + 2 * Real.sqrt γ) * μ n ≤ K₄ * μ n := by
        dsimp [K₄]
        exact mul_le_mul_of_nonneg_right (by linarith only [hh1]) hμ_nonneg
      dsimp [μ] at h1 hmul
      linarith only [h1, hmul]
    exact ⟨hai, haii, haiii, haiv, hav, havi⟩
  -- Part (b): cross-grid distance bound
  have hpart_b :
      ∃ K₆ > 0, ∀ m > 0, ∀ n > 0, ∀ t ∈ Set.Icc 0 T,
        Metric.infDist (xCurve m t) (C (gridStepRight T n t)) ≤
          K₆ * (T / (m : ℝ)) + L_C * (T / (n : ℝ)) + 2 * Real.sqrt (ε m) + 3 * η m := by
    refine ⟨K₆, hK₆_pos, ?_⟩
    intro m hm n hn t ht
    obtain ⟨_, _, hcurve_m_eq⟩ := hseq m hm
    obtain ⟨hk_m, _, hR_m, _⟩ := grid_index_spec hT hm ht
    set km : ℕ := if t = T then m - 1 else ⌊t / (T / (m : ℝ))⌋₊
    have hm_R_mem : gridStepRight T m t ∈ Set.Icc 0 T := gridStepRight_mem_Icc hT hm ht
    have hn_R_mem : gridStepRight T n t ∈ Set.Icc 0 T := gridStepRight_mem_Icc hT hn ht
    have hcurve_m_R : xCurve m (gridStepRight T m t) = xGrid m (km + 1) := by
      rw [hcurve_m_eq _ hm_R_mem, (interp_at_grid_endpoints hT hm f (xGrid m) ht).2]
    obtain ⟨s, hsC, hxs⟩ := hgrid_mem_enlargement hm (Nat.succ_le_of_lt hk_m)
    rw [← hR_m] at hsC
    rw [Nat.succ_eq_add_one, ← hcurve_m_R] at hxs
    have hd_Rm :
        Metric.infDist (xCurve m (gridStepRight T m t)) (C (gridStepRight T m t)) ≤ η m := by
      calc Metric.infDist (xCurve m (gridStepRight T m t)) (C (gridStepRight T m t))
          ≤ dist (xCurve m (gridStepRight T m t)) s := Metric.infDist_le_dist_of_mem hsC
        _ = ‖xCurve m (gridStepRight T m t) - s‖ := dist_eq_norm _ _
        _ ≤ η m := hxs
    have hd_Rn : Metric.infDist (xCurve m (gridStepRight T m t)) (C (gridStepRight T n t)) ≤
        L_C * (T / (n : ℝ) + T / (m : ℝ)) + η m := by
      have hhaus := Metric.infDist_le_infDist_add_hausdorffDist
        (x := xCurve m (gridStepRight T m t)) (hC_fin _ hm_R_mem _ hn_R_mem)
      have hlip := hC_lip _ hm_R_mem _ hn_R_mem
      have habs := abs_gridStepRight_sub_gridStepRight_le hT hm hn ht
      rw [abs_sub_comm] at habs
      have hmul : Metric.hausdorffDist (C (gridStepRight T m t)) (C (gridStepRight T n t)) ≤
          L_C * (T / (n : ℝ) + T / (m : ℝ)) :=
        hlip.trans (mul_le_mul_of_nonneg_left habs hLC)
      linarith only [hd_Rm, hhaus, hmul]
    have htri_dist : Metric.infDist (xCurve m t) (C (gridStepRight T n t)) ≤
        Metric.infDist (xCurve m (gridStepRight T m t)) (C (gridStepRight T n t)) +
          ‖xCurve m t - xCurve m (gridStepRight T m t)‖ := by
      have h1 := (Metric.lipschitz_infDist_pt (C (gridStepRight T n t))).dist_le_mul
        (xCurve m t) (xCurve m (gridStepRight T m t))
      have h1' : dist (Metric.infDist (xCurve m t) (C (gridStepRight T n t)))
          (Metric.infDist (xCurve m (gridStepRight T m t)) (C (gridStepRight T n t))) ≤
          ‖xCurve m t - xCurve m (gridStepRight T m t)‖ := by
        simpa [one_mul, dist_eq_norm] using h1
      rw [Real.dist_eq] at h1'
      linarith [le_abs_self
        (Metric.infDist (xCurve m t) (C (gridStepRight T n t)) -
          Metric.infDist (xCurve m (gridStepRight T m t)) (C (gridStepRight T n t)))]
    have hvi := (hcurve_val_bound hm t ht).2
    dsimp [K₆, μ] at *
    linarith
  -- Part (c): uniform a.e. derivative bound on `[0, T]`
  have hpart_c :
      ∃ K₇ > 0, ∀ n > 0,
        ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
          ∃ dx : H, HasDerivAt (xCurve n) dx t ∧ ‖dx‖ ≤ K₇ := by
    refine ⟨K₇, hK₇_pos, ?_⟩
    intro n hn
    obtain ⟨_, _, hcurve_eq⟩ := hseq n hn
    have h_on_Ioo : ∀ k < n,
        ∀ᵐ t ∂(MeasureTheory.volume.restrict
            (Set.Ioo (gridTime T n k) (gridTime T n (k + 1)))),
          ∃ dx : H, HasDerivAt (xCurve n) dx t ∧ ‖dx‖ ≤ K₇ := by
      intro k hk
      set tk : ℝ := gridTime T n k
      set tk1 : ℝ := gridTime T n (k + 1)
      have htk_mem : tk ∈ Set.Icc 0 T := gridTime_mem_Icc hT.le hn hk.le
      have htk1_mem : tk1 ∈ Set.Icc 0 T := gridTime_mem_Icc hT.le hn (Nat.succ_le_of_lt hk)
      have hae_deriv := ae_hasDerivAt_inexactCatchingUpInterp hT hn hk f (xGrid n)
        (hf_int_Icc (xGrid n k) (Set.left_mem_Icc.mpr hT.le) (Set.right_mem_Icc.mpr hT.le))
      have hae_f := hf_norm_ae (xGrid n k)
      rw [ae_restrict_iff' measurableSet_Icc] at hae_f
      have hae_f_res : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo tk tk1)),
          t ∈ Set.Icc 0 T → ‖f t (xGrid n k)‖ ≤ h (xGrid n k) + Real.sqrt γ :=
        ae_restrict_of_ae hae_f
      filter_upwards [hae_deriv, hae_f_res, ae_restrict_mem measurableSet_Ioo] with
        t ht_deriv ht_f ht_mem
      have ht_Icc : t ∈ Set.Icc 0 T :=
        ⟨htk_mem.1.trans ht_mem.1.le, ht_mem.2.le.trans htk1_mem.2⟩
      have hcongr : HasDerivAt (xCurve n)
          ((μ n)⁻¹ •
              (xGrid n (k + 1) - xGrid n k - ∫ s in tk..tk1, f s (xGrid n k)) +
            f t (xGrid n k)) t := by
        refine ht_deriv.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with s hs
        exact hcurve_eq s ⟨htk_mem.1.trans hs.1.le, hs.2.le.trans htk1_mem.2⟩
      refine ⟨_, hcongr, ?_⟩
      have hdiff1 := (hstep_diff_bound hn hk).1
      have hh1 := hh_grid_bound hn hk.le
      have hμp := hμ_pos hn
      have h1 : ‖(μ n)⁻¹ • (xGrid n (k + 1) - xGrid n k - ∫ s in tk..tk1, f s (xGrid n k))‖ ≤
          L_C + h x₀ + L_h * K₁ + Real.sqrt γ + 𝔠 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμp.le)]
        have heq_sub : xGrid n (k + 1) - xGrid n k - ∫ s in tk..tk1, f s (xGrid n k) =
            xGrid n (k + 1) - (xGrid n k + ∫ s in tk..tk1, f s (xGrid n k)) := by abel
        rw [heq_sub, inv_mul_le_iff₀ hμp]
        have htol := htol_le_𝔠 hn
        have hmul :
            (L_C + h (xGrid n k) + Real.sqrt γ) * μ n ≤
              (L_C + h x₀ + L_h * K₁ + Real.sqrt γ) * μ n :=
          mul_le_mul_of_nonneg_right (by linarith only [hh1]) hμp.le
        have hexp :
            (L_C + h x₀ + L_h * K₁ + Real.sqrt γ + 𝔠) * μ n =
              (L_C + h x₀ + L_h * K₁ + Real.sqrt γ) * μ n + 𝔠 * μ n := by ring
        linarith only [hdiff1, htol, hmul, hexp]
      have h2 : ‖f t (xGrid n k)‖ ≤ h x₀ + L_h * K₁ + Real.sqrt γ := by
        linarith [ht_f ht_Icc]
      have htri := norm_add_le
        ((μ n)⁻¹ • (xGrid n (k + 1) - xGrid n k - ∫ s in tk..tk1, f s (xGrid n k)))
        (f t (xGrid n k))
      dsimp [K₇]
      linarith
    -- Cover `Set.Icc 0 T` up to the finite set of grid nodes `{gridTime T n k | k ≤ n}`
    have hae_all_k : ∀ᵐ t ∂volume, ∀ k ∈ Finset.range n,
        t ∈ Set.Ioo (gridTime T n k) (gridTime T n (k + 1)) →
          ∃ dx : H, HasDerivAt (xCurve n) dx t ∧ ‖dx‖ ≤ K₇ := by
      rw [eventually_all_finset]
      intro k hk
      exact (ae_restrict_iff' measurableSet_Ioo).mp (h_on_Ioo k (Finset.mem_range.mp hk))
    have hae_not_grid : ∀ᵐ t ∂volume, t ∉ (Finset.range (n + 1)).image (gridTime T n) := by
      have h0 : volume ((Finset.range (n + 1)).image (gridTime T n) : Set ℝ) = 0 :=
        (Finset.finite_toSet _).measure_zero volume
      rw [ae_iff]
      have hset : {t : ℝ | ¬ t ∉ (Finset.range (n + 1)).image (gridTime T n)} =
          ((Finset.range (n + 1)).image (gridTime T n) : Set ℝ) := by
        ext t; simp
      rw [hset]
      exact h0
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae_all_k, hae_not_grid] with t ht_k ht_not_grid ht_Icc
    obtain ⟨hk, hL, hR, ht_sub⟩ := grid_index_spec hT hn ht_Icc
    set k : ℕ := if t = T then n - 1 else ⌊t / (T / (n : ℝ))⌋₊
    have hne_left : t ≠ gridTime T n k := fun h ↦
      ht_not_grid
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt hk), h.symm⟩)
    have hne_right : t ≠ gridTime T n (k + 1) := fun h ↦
      ht_not_grid
        (Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (Nat.succ_lt_succ hk), h.symm⟩)
    exact ht_k k (Finset.mem_range.mpr hk)
      ⟨lt_of_le_of_ne ht_sub.1 hne_left.symm, lt_of_le_of_ne ht_sub.2 hne_right⟩
  -- Part (d): discrete proximal subdifferential inclusion
  have hpart_d :
      ∃ K₃ ≥ 0,
        let σ : ℕ → ℝ := fun n ↦ 2 * ε n + 2 * K₃ * η n * (T / (n : ℝ)) + 4 * η n ^ 2
        let lam_n : ℕ → ℝ → ℝ := fun n t ↦
          4 * Real.sqrt (σ n) +
            (L_C + h (xCurve n (gridStepLeft T n t)) + Real.sqrt γ) * (T / (n : ℝ)) + η n
        Tendsto (fun n ↦ Real.sqrt (σ n) / (T / (n : ℝ))) atTop (𝓝 0) ∧
        ∀ n > 0, ∀ k < n, ∃ v ∈ C (gridTime T n (k + 1)),
          ‖v - xCurve n (gridTime T n (k + 1))‖ < 2 * Real.sqrt (σ n) + η n ∧
          ∀ᵐ t ∂(MeasureTheory.volume.restrict
              (Set.Ioo (gridTime T n k) (gridTime T n (k + 1)))),
            ∃ dx : H, HasDerivAt (xCurve n) dx t ∧
              dx ∈ (-(lam_n n t / (T / (n : ℝ)))) •
                proximalSubdiff (fun z ↦ Metric.infDist z (C (gridStepRight T n t))) v +
                {f t (xCurve n (gridStepLeft T n t))} +
                Metric.closedBall 0 ((3 * Real.sqrt (σ n) + η n) / (T / (n : ℝ))) := by
    refine ⟨K₃, hK₃_pos.le, ?_⟩
    dsimp only
    set σ : ℕ → ℝ := fun n ↦ 2 * ε n + 2 * K₃ * η n * (T / (n : ℝ)) + 4 * η n ^ 2
    have hσ_lim : Tendsto (fun n ↦ σ n / μ n ^ 2) atTop (𝓝 0) := by
      have heq : (fun n ↦ σ n / μ n ^ 2) =
          fun n ↦ 2 * (ε n / μ n ^ 2) + 2 * K₃ * (η n / μ n) + 4 * (η n / μ n) ^ 2 := by
        ext n
        by_cases hn : n = 0
        · subst hn; simp [σ, μ]
        · have hμ0 : μ n ≠ 0 := (hμ_pos (Nat.pos_of_ne_zero hn)).ne'
          dsimp [σ, μ] at hμ0 ⊢
          field_simp [hμ0]
      rw [heq]
      have hlim := ((hε_lim.const_mul 2).add (hη_lim.const_mul (2 * K₃))).add
        ((hη_lim.pow 2).const_mul 4)
      simpa using hlim
    have hsqrt_σ_lim : Tendsto (fun n ↦ Real.sqrt (σ n) / μ n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using Real.continuous_sqrt.continuousAt.tendsto.comp hσ_lim)
      by_cases hn : n = 0
      · subst hn; simp [σ, μ]
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
        have hμp := hμ_pos hn_pos
        have hεp := (h_tol n hn_pos).1
        have hηp := (h_tol n hn_pos).2
        have hσp : 0 ≤ σ n := by dsimp [σ]; positivity
        rw [Real.norm_of_nonneg (by positivity)]
        have hsq : (Real.sqrt (σ n) / μ n) ^ 2 = σ n / μ n ^ 2 := by
          rw [div_pow, Real.sq_sqrt hσp]
        have h1 : Real.sqrt (σ n) / μ n ≤ Real.sqrt ((Real.sqrt (σ n) / μ n) ^ 2) :=
          (Real.sqrt_sq (by positivity)).ge
        rwa [hsq] at h1
    refine ⟨hsqrt_σ_lim, ?_⟩
    intro n hn k hk
    obtain ⟨_, hstep, hcurve_eq⟩ := hseq n hn
    obtain ⟨hε, hη⟩ := h_tol n hn
    set tk : ℝ := gridTime T n k
    set tk1 : ℝ := gridTime T n (k + 1)
    have htk_mem : tk ∈ Set.Icc 0 T := gridTime_mem_Icc hT.le hn hk.le
    have htk1_mem : tk1 ∈ Set.Icc 0 T := gridTime_mem_Icc hT.le hn (Nat.succ_le_of_lt hk)
    set τ : H := xGrid n k + ∫ s in tk..tk1, f s (xGrid n k)
    set ε' : ℝ := ε n + 2 * η n * (Metric.infDist τ (C tk1) + Real.sqrt (ε n)) + η n ^ 2
    have hε'_pos : 0 < ε' := by
      have := Metric.infDist_nonneg (x := τ) (s := C tk1)
      positivity
    obtain ⟨v, hv_proj, hxv_lt, g, hg_sub, e, he_ball, hτx_eq⟩ :=
      exists_approxProj_proximalSubdiff_infDist_of_mem_approxProjEta (hC_ne tk1 htk1_mem)
        (hC_cl tk1 htk1_mem) τ hε hη.le (hstep k hk)
    rw [Metric.mem_closedBall, dist_zero_right] at he_ball
    -- Show `ε' ≤ σ n`
    have hε'_le_σ : ε' ≤ σ n := by
      have hd_le : Metric.infDist τ (C tk1) ≤ K₃ * μ n + η n := by
        have h1 := hstep_dist_bound hn hk
        have hh1 := hh_grid_bound hn hk.le
        have hμp := (hμ_pos hn).le
        have hK1_le : K₁ ≤ K₂ + ‖x₀‖ := by
          have : 0 ≤ T * (L_C + 2 * (h x₀ + L_h * K₁ + Real.sqrt γ) + 𝔠) := by
            have := hh_nonneg x₀; have := Real.sqrt_pos.mpr hγ_pos; positivity
          dsimp [K₂]
          linarith [norm_nonneg x₀]
        have hmul :
            (L_C + h (xGrid n k) + Real.sqrt γ) * μ n ≤ K₃ * μ n := by
          dsimp [K₃]
          exact mul_le_mul_of_nonneg_right
            (by linarith only [hh1, mul_le_mul_of_nonneg_left hK1_le hLh_pos.le]) hμp
        dsimp [τ]
        linarith only [h1, hmul]
      have h2η_sqrt : 2 * η n * Real.sqrt (ε n) ≤ ε n + η n ^ 2 := by
        have hsq : 0 ≤ (Real.sqrt (ε n) - η n) ^ 2 := sq_nonneg _
        have hsq2 : Real.sqrt (ε n) ^ 2 = ε n := Real.sq_sqrt hε.le
        have hexp : (Real.sqrt (ε n) - η n) ^ 2 =
            Real.sqrt (ε n) ^ 2 - 2 * η n * Real.sqrt (ε n) + η n ^ 2 := by ring
        linarith only [hsq, hsq2, hexp]
      have hmul_d : 2 * η n * Metric.infDist τ (C tk1) ≤ 2 * η n * (K₃ * μ n + η n) :=
        mul_le_mul_of_nonneg_left hd_le (by linarith only [hη])
      have hexp1 : 2 * η n * (Metric.infDist τ (C tk1) + Real.sqrt (ε n)) =
          2 * η n * Metric.infDist τ (C tk1) + 2 * η n * Real.sqrt (ε n) := by ring
      have hexp2 :
          ε n + (2 * η n * (K₃ * μ n + η n) + (ε n + η n ^ 2)) + η n ^ 2 =
            2 * ε n + 2 * K₃ * η n * μ n + 4 * η n ^ 2 := by ring
      dsimp [ε', σ, μ] at *
      linarith only [hmul_d, h2η_sqrt, hexp1, hexp2]
    have hsqrt_ε'_le : Real.sqrt ε' ≤ Real.sqrt (σ n) := Real.sqrt_le_sqrt hε'_le_σ
    have hcurve_tk1 : xCurve n tk1 = xGrid n (k + 1) := by
      rw [hcurve_eq tk1 htk1_mem,
        inexactCatchingUpInterp_gridTime hT hn (Nat.succ_le_of_lt hk)]
    refine ⟨v, hv_proj.1, ?_, ?_⟩
    · rw [hcurve_tk1, norm_sub_rev]
      linarith
    · have hae_deriv := ae_hasDerivAt_inexactCatchingUpInterp hT hn hk f (xGrid n)
        (hf_int_Icc (xGrid n k) (Set.left_mem_Icc.mpr hT.le) (Set.right_mem_Icc.mpr hT.le))
      filter_upwards [hae_deriv, ae_restrict_mem measurableSet_Ioo] with t ht_deriv ht_mem
      have ht_Icc : t ∈ Set.Icc 0 T :=
        ⟨htk_mem.1.trans ht_mem.1.le, ht_mem.2.le.trans htk1_mem.2⟩
      have hL_eq : gridStepLeft T n t = tk := gridStepLeft_eq_of_mem_Ioo hT hn hk ht_mem
      have hR_eq : gridStepRight T n t = tk1 := gridStepRight_eq_of_mem_Ioo hT hn hk ht_mem
      have hcurve_L : xCurve n (gridStepLeft T n t) = xGrid n k := by
        rw [hL_eq, hcurve_eq tk htk_mem, inexactCatchingUpInterp_gridTime hT hn hk.le]
      set dx : H :=
        (μ n)⁻¹ • (xGrid n (k + 1) - xGrid n k - ∫ s in tk..tk1, f s (xGrid n k)) +
          f t (xGrid n k)
      have hcongr : HasDerivAt (xCurve n) dx t := by
        refine ht_deriv.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with s hs
        exact hcurve_eq s ⟨htk_mem.1.trans hs.1.le, hs.2.le.trans htk1_mem.2⟩
      refine ⟨dx, hcongr, ?_⟩
      -- Show `α_n(t) := 4 * √ε' + d_{C(tk1)}(τ) ≤ lam_n n t`
      set αt : ℝ := 4 * Real.sqrt ε' + Metric.infDist τ (C tk1)
      set lam_t : ℝ := 4 * Real.sqrt (σ n) +
        (L_C + h (xCurve n (gridStepLeft T n t)) + Real.sqrt γ) * μ n + η n
      have hαt_nonneg : 0 ≤ αt := by
        have := Metric.infDist_nonneg (x := τ) (s := C tk1); positivity
      have hαt_le_lam_t : αt ≤ lam_t := by
        have hd1 := hstep_dist_bound hn hk
        have h4 : 4 * Real.sqrt ε' ≤ 4 * Real.sqrt (σ n) := by linarith only [hsqrt_ε'_le]
        have hsum := add_le_add h4 hd1
        dsimp only [αt, lam_t, τ, tk, tk1]
        rw [hcurve_L]
        rw [← add_assoc] at hsum
        exact hsum
      have hlam_t_pos : 0 < lam_t := by
        have := hh_nonneg (xCurve n (gridStepLeft T n t))
        have := Real.sqrt_pos.mpr hγ_pos
        have := hμ_pos hn
        positivity
      -- Unpack `g = αt • g₀` with `g₀ ∈ ∂_P d_{C(tk1)}(v) = N^P(C(tk1); v) ∩ 𝔹`
      -- and scale `g₀` by `αt / lam_t ∈ [0, 1]`
      rcases hg_sub with ⟨g₀, hg₀_sub, rfl⟩
      have hscaled_mem : (αt / lam_t) • g₀ ∈
          proximalSubdiff (fun z ↦ Metric.infDist z (C (gridStepRight T n t))) v := by
        rw [hR_eq]
        rw [← proximalNormalCone_inter_closedBall_eq_proximalSubdiff_infDist hv_proj.1] at hg₀_sub ⊢
        have hratio_nonneg : 0 ≤ αt / lam_t := div_nonneg hαt_nonneg hlam_t_pos.le
        have hratio_le_one : αt / lam_t ≤ 1 := (div_le_one hlam_t_pos).mpr hαt_le_lam_t
        refine ⟨smul_mem_proximalNormalCone hratio_nonneg hg₀_sub.1, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hratio_nonneg]
        have hg₀_norm : ‖g₀‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hg₀_sub.2
        exact (mul_le_of_le_one_left (norm_nonneg g₀) hratio_le_one).trans hg₀_norm
      have hμp := hμ_pos hn
      have hdx_eq : dx =
          (-(lam_t / μ n)) • ((αt / lam_t) • g₀) + f t (xCurve n (gridStepLeft T n t)) +
            (-(μ n)⁻¹) • e := by
        rw [hcurve_L, smul_smul]
        have hcoef : -(lam_t / μ n) * (αt / lam_t) = -((μ n)⁻¹ * αt) := by
          field_simp [hlam_t_pos.ne', hμp.ne']
        rw [hcoef, neg_smul, ← smul_smul, ← neg_smul]
        have hsub_τ : xGrid n (k + 1) - xGrid n k - ∫ s in tk..tk1, f s (xGrid n k) =
            -(τ - xGrid n (k + 1)) := by dsimp [τ]; abel
        change αt • g₀ + e = τ - xGrid n (k + 1) at hτx_eq
        dsimp [dx]
        rw [hsub_τ, ← hτx_eq, neg_add, smul_add, smul_neg, ← neg_smul]
        simp only [smul_neg, neg_smul]
        abel
      have hmem_sum :
          (-(lam_t / μ n)) • ((αt / lam_t) • g₀) + f t (xCurve n (gridStepLeft T n t)) ∈
            (-(lam_t / μ n)) •
              proximalSubdiff (fun z ↦ Metric.infDist z (C (gridStepRight T n t))) v +
            {f t (xCurve n (gridStepLeft T n t))} :=
        Set.add_mem_add ⟨(αt / lam_t) • g₀, hscaled_mem, rfl⟩ (Set.mem_singleton _)
      have herr_mem :
          (-(μ n)⁻¹) • e ∈
            Metric.closedBall 0 ((3 * Real.sqrt (σ n) + η n) / (T / (n : ℝ))) := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_neg,
          Real.norm_of_nonneg (inv_nonneg.mpr hμp.le), inv_mul_le_iff₀ hμp,
          mul_div_cancel₀ _ hμp.ne']
        linarith
      rw [hdx_eq]
      exact Set.add_mem_add hmem_sum herr_mem
  exact ⟨hpart_a, hpart_b, hpart_c, hpart_d⟩

end SchemeProperties

end Papers.arxiv_2501_04781
