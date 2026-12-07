module

/-
Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulin Aubert, Etienne Chevalier, Vathana
   Ly Vath, "Option market making with hedging-induced market impact", arXiv:2511.02518 (v2),
   https://arxiv.org/abs/2511.02518, DOI: https://doi.org/10.1080/1350486X.2026.2671725.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02518.VariationOfConstants

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Analytic Regularity, Pre-Jump Limits, and Post-Jump Anchor Invariants

Provides general analytic regularity tools and repaired Lemma 2.2 path invariants used to eliminate
external oracle hypotheses in the coupled market model of Paulin Aubert, Etienne Chevalier, and
Vathana Ly Vath, *Option market making with hedging-induced market impact*
(`main.tex`, `arXiv:2511.02518v2`, §2.1.3 & Lemma 2.2):

- `integrable_of_linearHawkesSDE`: derives slicewise `Integrable (lam s) μ` from
  `IsStochasticIntensity`, nonnegativity of `(θ, μ0, κ, lam0)`, `Integrable (H s) μ`, and the
  linear Hawkes integral SDE;
- `aestronglyMeasurable_prod_of_rightContinuous`: dyadic step-approximation theorem proving joint
  `AEStronglyMeasurable` on `(volume.restrict (Ioc t T)).prod μ` for right-continuous processes
  with slicewise `AEStronglyMeasurable` sections;
- `leftLim_*` and `preJumpBest*`: `Function.leftLim` nonnegativity and bound propagation lemmas;
- `IsPostJumpAnchorInvariant`: repaired Lemma 2.2 post-jump invariant `D_{t₀+} ≤ B_{t₀+}` implying
  pointwise and left-limit quote nonnegativity without assuming `0 ≤ D_u`.

## Main declarations

- **Hawkes SDE integrability & joint measurability**: `integrable_of_linearHawkesSDE`,
  `aestronglyMeasurable_prod_of_rightContinuous`.
- **Pre-jump left-limit regularity**: `leftLim_nonneg_of_nonneg_on_Ico`,
  `abs_leftLim_le_of_le_on_Ico`, `leftLim_le_of_le_on_Ico`, `le_leftLim_of_le_on_Ico`,
  `preJumpBestBid_nonneg_of_left_limit`, `preJumpBestBid_le_of_on_Ico`,
  `preJumpBestAsk_nonneg_of_left_limit`.
- **Repaired Lemma 2.2 invariant**: `IsPostJumpAnchorInvariant`,
  `IsPostJumpAnchorInvariant.quotes_nonneg`, `IsPostJumpAnchorInvariant.preJump_quotes_nonneg`.

## Source correspondence

- `\label{LEM:market_making_positivity_quotes}` (`main.tex` lines 418–467):
  `IsPostJumpAnchorInvariant`, `IsPostJumpAnchorInvariant.quotes_nonneg`,
  `IsPostJumpAnchorInvariant.preJump_quotes_nonneg`.

## Formalization notes

See `README.md#formalization-notes` Item 1 regarding Lemma 2.2's post-jump invariant
`D_{u+} ≤ B_{u+}`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_02518

section AnalyticRegularity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ mΩ} {μ : Measure Ω}

/-- From `IsStochasticIntensity ℱ μ N lam`, `0 ≤ θ, μ0, κ, lam0`, `0 ≤ H s`, `Integrable (H s) μ`,
and the linear Hawkes integral SDE `lam s = lam0 + θ μ0 s - θ ∫_0^s lam + κ N_s + κ H_s`,
`lam s` is `Integrable` on `μ` when `IsFiniteMeasure μ`. -/
theorem integrable_of_linearHawkesSDE [IsFiniteMeasure μ] {N lam H : ℝ → Ω → ℝ}
    {θ μ0 κ lam0 T s : ℝ}
    (hθ : 0 ≤ θ) (hμ0 : 0 ≤ μ0) (hκ : 0 ≤ κ) (_hlam0 : 0 ≤ lam0)
    (hs : s ∈ Icc 0 T) (hr : IsStochasticIntensity ℱ μ N lam)
    (hH_nn : ∀ ω, 0 ≤ H s ω) (hH_int : Integrable (H s) μ)
    (hsde : ∀ ω, lam s ω =
      lam0 + θ * μ0 * s - θ * (∫ v in Ioc 0 s, lam v ω) + κ * N s ω + κ * H s ω) :
    Integrable (lam s) μ := by
  have hlam_meas : AEStronglyMeasurable (lam s) μ := by
    have hsde_fn : lam s = fun ω ↦
        lam0 + θ * μ0 * s - θ * integratedIntensity lam s ω + κ * N s ω + κ * H s ω := by
      ext ω
      rw [integratedIntensity_apply]
      exact hsde ω
    rw [hsde_fn]
    have hΛ_m : AEStronglyMeasurable (integratedIntensity lam s) μ :=
      ((hr.adapted_integratedIntensity s).mono (ℱ.le s) le_rfl).aestronglyMeasurable
    have hN_m : AEStronglyMeasurable (N s) μ :=
      ((hr.stronglyAdapted_process s).mono (ℱ.le s)).aestronglyMeasurable
    exact (((aestronglyMeasurable_const.sub (hΛ_m.const_mul θ)).add (hN_m.const_mul κ)).add
      (hH_int.aestronglyMeasurable.const_mul κ))
  let dom : Ω → ℝ := fun ω ↦ lam0 + θ * μ0 * T + κ * |N s ω| + κ * H s ω
  have hdom_int : Integrable dom μ :=
    (((integrable_const (lam0 + θ * μ0 * T)).add
      ((hr.integrable_process s).abs.const_mul κ)).add (hH_int.const_mul κ))
  refine hdom_int.mono hlam_meas (ae_of_all μ fun ω ↦ ?_)
  have hlam_nn : 0 ≤ lam s ω := hr.nonneg hs.1 ω
  have hΛ_nn : 0 ≤ ∫ v in Ioc 0 s, lam v ω :=
    setIntegral_nonneg measurableSet_Ioc fun v hv ↦ hr.nonneg hv.1.le ω
  have hs_le : θ * μ0 * s ≤ θ * μ0 * T := mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hθ hμ0)
  have hN_le : κ * N s ω ≤ κ * |N s ω| := mul_le_mul_of_nonneg_left (le_abs_self _) hκ
  have hle : lam s ω ≤ dom ω := by
    have hθΛ : 0 ≤ θ * (∫ v in Ioc 0 s, lam v ω) := mul_nonneg hθ hΛ_nn
    rw [hsde ω]
    dsimp only [dom]
    linarith only [hs_le, hθΛ, hN_le]
  have hdom_nn : 0 ≤ dom ω := by
    dsimp only [dom]
    have hH_w := hH_nn ω
    have hlam_dom : 0 ≤ lam s ω := hlam_nn
    linarith only [hlam_dom, hle]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlam_nn, abs_of_nonneg hdom_nn]
  exact hle

/-- Joint product `AEStronglyMeasurable` on `(volume.restrict (Ioc t T)).prod μ` for any
real-valued process `F : ℝ → Ω → ℝ` that is slicewise `AEStronglyMeasurable` on `u ∈ Ioc t T`
and right-continuous on `[t, T)` (`∀ ω, ∀ u ∈ Ico t T, ContinuousWithinAt (fun v ↦ F v ω)
(Ici u) u`). Proved by explicit dyadic step approximation from the right. -/
theorem aestronglyMeasurable_prod_of_rightContinuous [SFinite μ] {t T : ℝ} (htT : t ≤ T)
    {F : ℝ → Ω → ℝ}
    (hslice : ∀ u ∈ Ioc t T, AEStronglyMeasurable (F u) μ)
    (hrc : ∀ ω, ∀ u ∈ Ico t T, ContinuousWithinAt (fun v ↦ F v ω) (Ici u) u) :
    AEStronglyMeasurable (uncurry F) ((volume.restrict (Ioc t T)).prod μ) := by
  rcases eq_or_lt_of_le htT with rfl | hlt
  · simp [Measure.restrict_empty, Measure.zero_prod]
  · let ν := volume.restrict (Ioc t T)
    have hsub_pos : 0 < T - t := sub_pos.mpr hlt
    let g (n k : ℕ) : ℝ := t + ((k + 1 : ℕ) : ℝ) * (T - t) / (2 : ℝ) ^ n
    let a (n k : ℕ) : ℝ := t + (k : ℝ) * (T - t) / (2 : ℝ) ^ n
    let stepFn (n : ℕ) (p : ℝ × Ω) : ℝ :=
      ∑ k ∈ Finset.range (2 ^ n),
        (Ioc (a n k) (g n k)).indicator (fun _ ↦ F (g n k) p.2) p.1
    have hstep_meas (n : ℕ) : AEStronglyMeasurable (stepFn n) (ν.prod μ) := by
      have heq : stepFn n = ∑ k ∈ Finset.range (2 ^ n), fun p : ℝ × Ω ↦
          (Ioc (a n k) (g n k)).indicator (fun _ ↦ F (g n k) p.2) p.1 := by
        ext ⟨u, ω⟩; simp [stepFn]
      rw [heq]
      refine Finset.aestronglyMeasurable_sum (Finset.range (2 ^ n)) fun k hk ↦ ?_
      have hk_lt : k < 2 ^ n := Finset.mem_range.mp hk
      have hg_mem : g n k ∈ Ioc t T := by
        have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hk_lt
        have hle1 : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := (div_le_one h2n).mpr hk1_le
        refine ⟨by dsimp [g]; linarith [div_pos (mul_pos hk1_pos hsub_pos) h2n], ?_⟩
        dsimp [g]
        calc t + ((k + 1 : ℕ) : ℝ) * (T - t) / (2 : ℝ) ^ n
            = t + (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (T - t) := by ring
          _ ≤ t + 1 * (T - t) :=
              add_le_add_right (mul_le_mul_of_nonneg_right hle1 hsub_pos.le) t
          _ = T := by ring
      have hcomp : AEStronglyMeasurable (fun p : ℝ × Ω ↦ F (g n k) p.2) (ν.prod μ) :=
        (hslice (g n k) hg_mem).comp_snd
      have hind_eq : (fun p : ℝ × Ω ↦ (Ioc (a n k) (g n k)).indicator
          (fun _ ↦ F (g n k) p.2) p.1) =
          ((Ioc (a n k) (g n k)) ×ˢ (univ : Set Ω)).indicator
            (fun p : ℝ × Ω ↦ F (g n k) p.2) := by
        ext ⟨u, ω⟩; simp [Set.indicator_apply]
      rw [hind_eq]
      exact hcomp.indicator (measurableSet_Ioc.prod MeasurableSet.univ)
    have hae_tend : ∀ᵐ p : ℝ × Ω ∂(ν.prod μ),
        Tendsto (fun n ↦ stepFn n p) atTop (𝓝 (uncurry F p)) := by
      have hbox : ν.prod μ = (volume.prod μ).restrict ((Ioc t T) ×ˢ (univ : Set Ω)) := by
        simpa [ν] using Measure.prod_restrict (μ := volume) (ν := μ) (Ioc t T) univ
      rw [hbox, ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)]
      refine ae_of_all (volume.prod μ) fun ⟨u, ω⟩ ⟨hu, _⟩ ↦ ?_
      dsimp only [uncurry_apply_pair]
      have h_exists_k (n : ℕ) :
          ∃ k ∈ Finset.range (2 ^ n), u ∈ Ioc (a n k) (g n k) ∧
            ∀ j ∈ Finset.range (2 ^ n), u ∈ Ioc (a n j) (g n j) → j = k := by
        let idx : ℕ := Nat.ceil ((2 : ℝ) ^ n * (u - t) / (T - t)) - 1
        have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hx_pos : 0 < (2 : ℝ) ^ n * (u - t) / (T - t) := by
          have : 0 < u - t := sub_pos.mpr hu.1
          positivity
        have hx_le : (2 : ℝ) ^ n * (u - t) / (T - t) ≤ (2 : ℝ) ^ n := by
          rw [div_le_iff₀ hsub_pos]
          have : u - t ≤ T - t := sub_le_sub_right hu.2 t
          nlinarith
        have hceil_pos : 0 < Nat.ceil ((2 : ℝ) ^ n * (u - t) / (T - t)) :=
          Nat.ceil_pos.mpr hx_pos
        have hceil_le : Nat.ceil ((2 : ℝ) ^ n * (u - t) / (T - t)) ≤ 2 ^ n :=
          Nat.ceil_le.mpr (by exact_mod_cast hx_le)
        have hidx_lt : idx < 2 ^ n := by omega
        have hidx1 : idx + 1 = Nat.ceil ((2 : ℝ) ^ n * (u - t) / (T - t)) := by omega
        have h_lt_ceil : (idx : ℝ) < (2 : ℝ) ^ n * (u - t) / (T - t) := by
          by_contra! hle
          have hceil_le' : Nat.ceil ((2 : ℝ) ^ n * (u - t) / (T - t)) ≤ idx :=
            Nat.ceil_le.mpr hle
          omega
        have h_le_ceil : (2 : ℝ) ^ n * (u - t) / (T - t) ≤ ((idx + 1 : ℕ) : ℝ) := by
          rw [hidx1]; exact Nat.le_ceil _
        have h_mem : u ∈ Ioc (a n idx) (g n idx) := by
          dsimp only [a, g, mem_Ioc]
          have h_id : (2 : ℝ) ^ n * (u - t) / (T - t) * ((T - t) / (2 : ℝ) ^ n) = u - t := by
            field_simp [hsub_pos.ne', h2n.ne']
          have h1 := mul_lt_mul_of_pos_right h_lt_ceil (div_pos hsub_pos h2n)
          have h2 := mul_le_mul_of_nonneg_right h_le_ceil (div_nonneg hsub_pos.le h2n.le)
          rw [h_id] at h1 h2
          constructor
          · linarith [show (idx : ℝ) * ((T - t) / (2 : ℝ) ^ n) =
              (idx : ℝ) * (T - t) / (2 : ℝ) ^ n by ring]
          · linarith [show ((idx + 1 : ℕ) : ℝ) * ((T - t) / (2 : ℝ) ^ n) =
              ((idx + 1 : ℕ) : ℝ) * (T - t) / (2 : ℝ) ^ n by ring]
        refine ⟨idx, Finset.mem_range.mpr hidx_lt, h_mem, fun k _ hk_mem ↦ ?_⟩
        by_contra! hne
        rcases lt_or_gt_of_ne hne with hlt_k | hgt_k
        · have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (idx : ℝ) := by exact_mod_cast hlt_k
          have h_gk_le : g n k ≤ a n idx := by
            dsimp only [g, a]
            have := mul_le_mul_of_nonneg_right hk1 (div_nonneg hsub_pos.le h2n.le)
            linarith [show ((k + 1 : ℕ) : ℝ) * ((T - t) / (2 : ℝ) ^ n) =
                ((k + 1 : ℕ) : ℝ) * (T - t) / (2 : ℝ) ^ n by ring,
              show (idx : ℝ) * ((T - t) / (2 : ℝ) ^ n) =
                (idx : ℝ) * (T - t) / (2 : ℝ) ^ n by ring]
          linarith [hk_mem.2, h_mem.1]
        · have hidx1_le : ((idx + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt_k
          have h_gi_le : g n idx ≤ a n k := by
            dsimp only [g, a]
            have := mul_le_mul_of_nonneg_right hidx1_le (div_nonneg hsub_pos.le h2n.le)
            linarith [show ((idx + 1 : ℕ) : ℝ) * ((T - t) / (2 : ℝ) ^ n) =
                ((idx + 1 : ℕ) : ℝ) * (T - t) / (2 : ℝ) ^ n by ring,
              show (k : ℝ) * ((T - t) / (2 : ℝ) ^ n) =
                (k : ℝ) * (T - t) / (2 : ℝ) ^ n by ring]
          linarith [h_mem.2, hk_mem.1]
      have h_step_bounds : ∀ n : ℕ, ∃ y, u ≤ y ∧ y ≤ u + (T - t) / (2 : ℝ) ^ n ∧
          stepFn n (u, ω) = F y ω := by
        intro n
        obtain ⟨k, hk_mem_range, hk_mem_Ioc, hk_uniq⟩ := h_exists_k n
        have hstep_eq : stepFn n (u, ω) = F (g n k) ω := by
          dsimp only [stepFn]
          rw [Finset.sum_eq_single k]
          · exact indicator_of_mem hk_mem_Ioc _
          · intro j hj hjk
            exact indicator_of_notMem (fun hju ↦ hjk (hk_uniq j hj hju)) _
          · intro hnot; exact absurd hk_mem_range hnot
        have h_diff_le : g n k - u ≤ (T - t) / (2 : ℝ) ^ n := by
          have hg_sub_a : g n k - a n k = (T - t) / (2 : ℝ) ^ n := by
            dsimp only [g, a]; push_cast; ring
          linarith [hk_mem_Ioc.1]
        exact ⟨g n k, hk_mem_Ioc.2, by linarith, hstep_eq⟩
      rcases eq_or_lt_of_le hu.2 with huT | hu_lt
      · subst huT
        have h_all_T : ∀ n : ℕ, stepFn n (u, ω) = F u ω := by
          intro n
          obtain ⟨k, hk_range, hk_Ioc, hk_uniq⟩ := h_exists_k n
          have hk_lt : k < 2 ^ n := Finset.mem_range.mp hk_range
          have hk_eq : k + 1 = 2 ^ n := by
            by_contra hne
            have hk1_lt : ((k + 1 : ℕ) : ℝ) < (2 : ℝ) ^ n := by
              exact_mod_cast (by omega : k + 1 < 2 ^ n)
            have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
            have hgk_lt : g n k < u := by
              dsimp only [g]
              have h1 : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n < 1 := (div_lt_one h2n).mpr hk1_lt
              have h2 := mul_lt_mul_of_pos_right h1 hsub_pos
              linarith [show ((k + 1 : ℕ) : ℝ) * (u - t) / (2 : ℝ) ^ n =
                (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (u - t) by ring]
            linarith [hk_Ioc.2]
          have hgk_T : g n k = u := by
            dsimp only [g]; rw [hk_eq]
            have h2ne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
            push_cast; field_simp [h2ne]; ring
          dsimp only [stepFn]
          rw [Finset.sum_eq_single k]
          · rw [indicator_of_mem hk_Ioc, hgk_T]
          · intro j hj hjk
            exact indicator_of_notMem (fun hju ↦ hjk (hk_uniq j hj hju)) _
          · intro hnot; exact absurd hk_range hnot
        simp_rw [h_all_T]
        exact tendsto_const_nhds
      · choose y hy_ge hy_le hy_eq using h_step_bounds
        have hy_tend_right : Tendsto y atTop (𝓝[Ici u] u) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall hy_ge⟩
          have htend0 : Tendsto (fun n : ℕ ↦ (T - t) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
            have hpow : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ)) ^ n) atTop (𝓝 0) :=
              tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
            simpa [div_eq_mul_inv, one_div] using hpow.const_mul (T - t)
          have hadd : Tendsto (fun n : ℕ ↦ u + (T - t) / (2 : ℝ) ^ n) atTop (𝓝 u) := by
            simpa using htend0.const_add u
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd hy_ge hy_le
        have hcomp := (hrc ω u ⟨hu.1.le, hu_lt⟩).tendsto.comp hy_tend_right
        exact hcomp.congr fun n ↦ (hy_eq n).symm
    exact _root_.aestronglyMeasurable_of_tendsto_ae atTop hstep_meas hae_tend

/-- Pure `Function.leftLim` nonnegativity on `[a, t]` for `a < t`: if `0 ≤ f u` on `Ico a t`
and `0 ≤ f t`, then `0 ≤ Function.leftLim f t`. -/
theorem leftLim_nonneg_of_nonneg_on_Ico {f : ℝ → ℝ} {a t : ℝ} (hat : a < t)
    (hf : ∀ u ∈ Ico a t, 0 ≤ f u) (hf_t : 0 ≤ f t) : 0 ≤ Function.leftLim f t := by
  by_cases hex : ∃ y, Tendsto f (𝓝[<] t) (𝓝 y)
  · have htend := tendsto_leftLim_of_tendsto hex
    have hev : ∀ᶠ u in 𝓝[<] t, 0 ≤ f u :=
      Eventually.mono (Ioo_mem_nhdsLT hat) fun u hu ↦ hf u ⟨hu.1.le, hu.2⟩
    exact ge_of_tendsto htend hev
  · rw [leftLim_eq_of_not_tendsto f hex]; exact hf_t

/-- Pure `Function.leftLim` absolute bound on `[a, t]` for `a < t`: if `|f u| ≤ C` on `Ico a t`
and `|f t| ≤ C`, then `|Function.leftLim f t| ≤ C`. -/
theorem abs_leftLim_le_of_le_on_Ico {f : ℝ → ℝ} {a t C : ℝ} (hat : a < t)
    (hf : ∀ u ∈ Ico a t, |f u| ≤ C) (hf_t : |f t| ≤ C) : |Function.leftLim f t| ≤ C := by
  by_cases hex : ∃ y, Tendsto f (𝓝[<] t) (𝓝 y)
  · have htend := (tendsto_leftLim_of_tendsto hex).abs
    have hev : ∀ᶠ u in 𝓝[<] t, |f u| ≤ C :=
      Eventually.mono (Ioo_mem_nhdsLT hat) fun u hu ↦ hf u ⟨hu.1.le, hu.2⟩
    exact le_of_tendsto htend hev
  · rw [leftLim_eq_of_not_tendsto f hex]; exact hf_t

/-- Pure `Function.leftLim` upper bound on `[a, t]` for `a < t`: if `f u ≤ C` on `Ico a t`
and `f t ≤ C`, then `Function.leftLim f t ≤ C`. -/
theorem leftLim_le_of_le_on_Ico {f : ℝ → ℝ} {a t C : ℝ} (hat : a < t)
    (hf : ∀ u ∈ Ico a t, f u ≤ C) (hf_t : f t ≤ C) : Function.leftLim f t ≤ C := by
  by_cases hex : ∃ y, Tendsto f (𝓝[<] t) (𝓝 y)
  · have htend := tendsto_leftLim_of_tendsto hex
    have hev : ∀ᶠ u in 𝓝[<] t, f u ≤ C :=
      Eventually.mono (Ioo_mem_nhdsLT hat) fun u hu ↦ hf u ⟨hu.1.le, hu.2⟩
    exact le_of_tendsto htend hev
  · rw [leftLim_eq_of_not_tendsto f hex]; exact hf_t

/-- Pure `Function.leftLim` lower bound on `[a, t]` for `a < t`: if `C ≤ f u` on `Ico a t`
and `C ≤ f t`, then `C ≤ Function.leftLim f t`. -/
theorem le_leftLim_of_le_on_Ico {f : ℝ → ℝ} {a t C : ℝ} (hat : a < t)
    (hf : ∀ u ∈ Ico a t, C ≤ f u) (hf_t : C ≤ f t) : C ≤ Function.leftLim f t := by
  by_cases hex : ∃ y, Tendsto f (𝓝[<] t) (𝓝 y)
  · have htend := tendsto_leftLim_of_tendsto hex
    have hev : ∀ᶠ u in 𝓝[<] t, C ≤ f u :=
      Eventually.mono (Ioo_mem_nhdsLT hat) fun u hu ↦ hf u ⟨hu.1.le, hu.2⟩
    exact ge_of_tendsto htend hev
  · rw [leftLim_eq_of_not_tendsto f hex]; exact hf_t

/-- Pre-jump best bid `preJumpBestBid P S u ω` is non-negative when `a < u`, `0 ≤ bestBid (P v ω)
(S v ω)` on `[a, u]`, and `(P · ω)`, `(S · ω)` both have left limits at `u`. -/
theorem preJumpBestBid_nonneg_of_left_limit {P S : ℝ → Ω → ℝ} {a u : ℝ} {ω : Ω}
    (hau : a < u) (hB : ∀ v ∈ Icc a u, 0 ≤ bestBid (P v ω) (S v ω))
    (hP_lim : ∃ y, Tendsto (fun v ↦ P v ω) (𝓝[<] u) (𝓝 y))
    (hS_lim : ∃ y, Tendsto (fun v ↦ S v ω) (𝓝[<] u) (𝓝 y)) :
    0 ≤ preJumpBestBid P S u ω := by
  rw [preJumpBestBid_apply, bestBid_apply]
  have htP := tendsto_leftLim_of_tendsto hP_lim
  have htS := tendsto_leftLim_of_tendsto hS_lim
  have htB : Tendsto (fun v ↦ P v ω - S v ω / 2) (𝓝[<] u)
      (𝓝 (Function.leftLim (fun v ↦ P v ω) u - Function.leftLim (fun v ↦ S v ω) u / 2)) :=
    htP.sub (htS.div_const 2)
  have hev : ∀ᶠ v in 𝓝[<] u, 0 ≤ P v ω - S v ω / 2 :=
    Eventually.mono (Ioo_mem_nhdsLT hau) fun v hv ↦ by
      simpa only [bestBid_apply] using hB v ⟨hv.1.le, hv.2.le⟩
  exact ge_of_tendsto htB hev

/-- Upper bound `preJumpBestBid P S u ω ≤ Pbar` whenever `a < u`, `|P v ω| ≤ Pbar` on `[a, u]`,
and `0 ≤ S v ω` on `[a, u]`. -/
theorem preJumpBestBid_le_of_on_Ico {P S : ℝ → Ω → ℝ} {a u Pbar : ℝ} {ω : Ω}
    (hau : a < u)
    (hP : ∀ v ∈ Icc a u, |P v ω| ≤ Pbar)
    (hS : ∀ v ∈ Icc a u, 0 ≤ S v ω) :
    preJumpBestBid P S u ω ≤ Pbar := by
  rw [preJumpBestBid_apply, bestBid_apply]
  have hP_le : Function.leftLim (fun v ↦ P v ω) u ≤ Pbar :=
    (le_abs_self _).trans (abs_leftLim_le_of_le_on_Ico hau (fun v hv ↦ hP v ⟨hv.1, hv.2.le⟩)
      (hP u ⟨hau.le, le_rfl⟩))
  have hS_nn : 0 ≤ Function.leftLim (fun v ↦ S v ω) u :=
    leftLim_nonneg_of_nonneg_on_Ico hau (fun v hv ↦ hS v ⟨hv.1, hv.2.le⟩) (hS u ⟨hau.le, le_rfl⟩)
  linarith only [hP_le, hS_nn]

/-- Under left limits and `0 ≤ bestAsk` on `[a, u]`, `0 ≤ preJumpBestAsk P S u ω`. -/
theorem preJumpBestAsk_nonneg_of_left_limit {P S : ℝ → Ω → ℝ} {a u : ℝ} {ω : Ω}
    (hau : a < u) (hA : ∀ v ∈ Icc a u, 0 ≤ bestAsk (P v ω) (S v ω))
    (hP_lim : ∃ y, Tendsto (fun v ↦ P v ω) (𝓝[<] u) (𝓝 y))
    (hS_lim : ∃ y, Tendsto (fun v ↦ S v ω) (𝓝[<] u) (𝓝 y)) :
    0 ≤ preJumpBestAsk P S u ω := by
  rw [preJumpBestAsk_apply, bestAsk_apply]
  have htP := tendsto_leftLim_of_tendsto hP_lim
  have htS := tendsto_leftLim_of_tendsto hS_lim
  have htA : Tendsto (fun v ↦ P v ω + S v ω / 2) (𝓝[<] u)
      (𝓝 (Function.leftLim (fun v ↦ P v ω) u + Function.leftLim (fun v ↦ S v ω) u / 2)) :=
    htP.add (htS.div_const 2)
  have hev : ∀ᶠ v in 𝓝[<] u, 0 ≤ P v ω + S v ω / 2 :=
    Eventually.mono (Ioo_mem_nhdsLT hau) fun v hv ↦ by
      simpa only [bestAsk_apply] using hA v ⟨hv.1.le, hv.2.le⟩
  exact ge_of_tendsto htA hev

/-- Repaired Lemma 2.2 post-jump anchor invariant on `[0, T]` (`main.tex` lines 418–467 &
`README.md#formalization-notes` Item 1): on `[0, T]`, every time `u ∈ [0, T]` evolves via inter-jump
ODEs from an
anchor `t₀ ∈ [0, u]` whose post-jump state satisfies `0 ≤ B_{t₀}`, `D_{t₀} ≤ B_{t₀}`, and
`δ ≤ S_{t₀}`. -/
def IsPostJumpAnchorInvariant (r ρ δ T : ℝ) (P D S : ℝ → Ω → ℝ) : Prop :=
  ∀ ω, ∀ u ∈ Icc 0 T, ∃ t₀ ∈ Icc 0 u,
    0 ≤ bestBid (P t₀ ω) (S t₀ ω) ∧
    D t₀ ω ≤ bestBid (P t₀ ω) (S t₀ ω) ∧
    δ ≤ S t₀ ω ∧
    P u ω = interJumpMidPrice r (P t₀ ω) (D t₀ ω) t₀ u ∧
    S u ω = interJumpSpread ρ δ (S t₀ ω) t₀ u

/-- Characterization of `IsPostJumpAnchorInvariant`. -/
@[simp, grind =]
theorem isPostJumpAnchorInvariant_iff {r ρ δ T : ℝ} {P D S : ℝ → Ω → ℝ} :
    IsPostJumpAnchorInvariant r ρ δ T P D S ↔
      ∀ ω, ∀ u ∈ Icc 0 T, ∃ t₀ ∈ Icc 0 u,
        0 ≤ bestBid (P t₀ ω) (S t₀ ω) ∧
        D t₀ ω ≤ bestBid (P t₀ ω) (S t₀ ω) ∧
        δ ≤ S t₀ ω ∧
        P u ω = interJumpMidPrice r (P t₀ ω) (D t₀ ω) t₀ u ∧
        S u ω = interJumpSpread ρ δ (S t₀ ω) t₀ u := Iff.rfl

/-- Pointwise quote nonnegativity `0 ≤ bestBid (P u ω) (S u ω) ∧ 0 ≤ bestAsk (P u ω) (S u ω)`
for all `u ∈ [0, T]` derived from `IsPostJumpAnchorInvariant`. -/
theorem IsPostJumpAnchorInvariant.quotes_nonneg {r ρ δ T : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hδ : 0 ≤ δ) {P D S : ℝ → Ω → ℝ} (hinv : IsPostJumpAnchorInvariant r ρ δ T P D S)
    {u : ℝ} (hu : u ∈ Icc 0 T) (ω : Ω) :
    0 ≤ bestBid (P u ω) (S u ω) ∧ 0 ≤ bestAsk (P u ω) (S u ω) := by
  rcases hinv ω u hu with ⟨t₀, ht₀, hb0, hd0, hs0, hPu, hSu⟩
  rw [hPu, hSu, ← interJumpBid_apply, ← interJumpAsk_apply]
  exact ⟨interJumpBid_nonneg hr hρ hs0 ht₀.2 hb0 hd0,
    interJumpAsk_nonneg hr hρ hδ hs0 ht₀.2 hb0 hd0⟩

/-- Pre-jump left-limit nonnegativity `0 ≤ preJumpBestBid P S u ω ∧ 0 ≤ preJumpBestAsk P S u ω`
at any positive time `u ∈ (0, T]` when `P, S` have left limits and `IsPostJumpAnchorInvariant`
holds. -/
theorem IsPostJumpAnchorInvariant.preJump_quotes_nonneg {r ρ δ T : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hδ : 0 ≤ δ) {P D S : ℝ → Ω → ℝ} (hinv : IsPostJumpAnchorInvariant r ρ δ T P D S)
    {u : ℝ} (hu_pos : 0 < u) (hu_le : u ≤ T) {ω : Ω}
    (hP_lim : ∃ y, Tendsto (fun v ↦ P v ω) (𝓝[<] u) (𝓝 y))
    (hS_lim : ∃ y, Tendsto (fun v ↦ S v ω) (𝓝[<] u) (𝓝 y)) :
    0 ≤ preJumpBestBid P S u ω ∧ 0 ≤ preJumpBestAsk P S u ω := by
  have hB : ∀ v ∈ Icc 0 u, 0 ≤ bestBid (P v ω) (S v ω) := fun v hv ↦
    (hinv.quotes_nonneg hr hρ hδ ⟨hv.1, hv.2.trans hu_le⟩ ω).1
  have hA : ∀ v ∈ Icc 0 u, 0 ≤ bestAsk (P v ω) (S v ω) := fun v hv ↦
    (hinv.quotes_nonneg hr hρ hδ ⟨hv.1, hv.2.trans hu_le⟩ ω).2
  exact ⟨preJumpBestBid_nonneg_of_left_limit hu_pos hB hP_lim hS_lim,
    preJumpBestAsk_nonneg_of_left_limit hu_pos hA hP_lim hS_lim⟩

end AnalyticRegularity

end Papers.arxiv_2511_02518
