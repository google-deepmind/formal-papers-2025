module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "Clarke Differentials and the
   Envelope Theorem in Dynamic Programming", arXiv:2509.17103v4, https://arxiv.org/abs/2509.17103v4,
   DOI: https://doi.org/10.23952/cot.2027.1. Original paper copyright (c) 2025 Yuhki Hosoya,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_17103.EconomicModels
public import Papers.arxiv_2509_17103.EnvelopeTheorem

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Ramsey–Cass–Koopmans Model with a Government Expenditure Rule

Formalization of `sagara2.tex` Section 3.3 paragraph 3
(lines 521–525) for Yuhki Hosoya, *Clarke Differentials and the Envelope Theorem in Dynamic
Programming* (`arXiv:2509.17103`):

1. `rckProductionWithGov`: gross output `F(k) = f(k) + (1 - d) * k - g(k)` under a government
   expenditure rule `g`. When `g` is not convex, `F` need not be concave even if `f` and `g` are
   smooth, so `correspondenceGraph (closure rckStateSet) (rckCorr F)` can fail to be convex.
2. `rck_gov_expenditure_clarke_envelope_without_convexity`: non-convex, non-smooth Clarke envelope
   theorem when `u(0) = -∞`, `u` is concave on `ℝ_+`, `F` is locally Lipschitz on `ℝ_{++}`, and
   `w(k, k') = u(F(k) - k')` is Clarke regular on `{k̄} × G(k̄)`.
3. `rck_gov_expenditure_of_f_g_clarke_envelope`: `(f, g, d)`-parameterized form with
   `F(k) = f(k) + (1 - d) * k - g(k)`, deriving local Lipschitzness of `F` on `(0, ∞)` from
   local Lipschitzness of `f` and `g` on `(0, ∞)`.
4. `rck_gov_expenditure_clarke_envelope_of_nonsmooth_inada` and
   `rck_gov_expenditure_clarke_envelope_of_inada`: finite-at-zero nonsmooth and `C¹` Inada
   companions (`u(0) > -∞` and `u'_+(c) → +∞` as `c → 0⁺`, without convexity of `F` or `C¹`
   smoothness of `u` or `F`, and without extra regularity assumptions on `V̄`).
5. `rck_gov_expenditure_clarke_envelope_smooth`: `ContDiffOn ℝ 1` corollary via
   `contDiffOn_one_and_locallyLipschitzOn_of_hasFDerivAt_continuousOn` and Proposition 6.
6. `rck_gov_expenditure_nonconvex_witness` and `rck_gov_expenditure_inada_nonconvex_witness`:
   explicit smooth non-convex RCK witnesses (`f(k) = k^(1/2)`, `d = 1/2`,
   `g(k) = (1/8) * (1 - cos (2 * k))`, `δ = 1/2`) for `u = crraUtilityEReal 1` and
   `u = crraUtilityEReal (1 / 2)`.
-/

@[expose] public section

namespace Papers.arxiv_2509_17103

noncomputable section

open Filter Set Metric Topology VariationalAnalysis
open scoped NNReal ContDiff

namespace DynamicProgramming

/-! ### Production Technology with a Government Expenditure Rule -/

section GovernmentProduction

/-- Gross output `F(k) = f(k) + (1 - d) * k - g(k)` in the RCK model with production `f`,
depreciation rate `d`, and government expenditure rule `g` (`sagara2.tex` Section 3.3, line 523). -/
def rckProductionWithGov (f g : ℝ → ℝ) (d k : ℝ) : ℝ := f k + (1 - d) * k - g k

/-- Definitional unfolding of `DynamicProgramming.rckProductionWithGov`. -/
theorem rckProductionWithGov_def (f g : ℝ → ℝ) (d k : ℝ) :
    rckProductionWithGov f g d k = f k + (1 - d) * k - g k := rfl

/-- Evaluation rule for `DynamicProgramming.rckProductionWithGov`. -/
@[simp, grind =]
theorem rckProductionWithGov_apply (f g : ℝ → ℝ) (d k : ℝ) :
    rckProductionWithGov f g d k = f k + (1 - d) * k - g k := rfl

/-- Relationship between `rckProductionWithGov` and `rckProduction`. -/
theorem rckProductionWithGov_eq_rckProduction_sub (f g : ℝ → ℝ) (d k : ℝ) :
    rckProductionWithGov f g d k = rckProduction f d k - g k := rfl

/-- Equivalence between the 4-variable RCK trajectory system with government expenditure rule
`g(k)` (`k_{t+1} = f(k_t) + (1 - d) * k_t - g(k_t) - c_t`, `sagara2.tex` line 522) and
reduced-form feasible capital paths `k ∈ feasiblePaths rckStateSet (rckCorr F) kBar` with
`F = rckProductionWithGov f g d` and `c_t = F(k_t) - k_{t+1}`. -/
theorem rck_gov_original_problem_equiv_reduced (f g : ℝ → ℝ) (d : ℝ) {kBar : ℝ} (hkBar : 0 ≤ kBar)
    (k c : ℕ → ℝ) :
    ((∀ t : ℕ, 0 ≤ k t ∧ 0 ≤ c t ∧ k (t + 1) = f (k t) + (1 - d) * k t - g (k t) - c t) ∧
      k 0 = kBar) ↔
      (k ∈ feasiblePaths rckStateSet (rckCorr (rckProductionWithGov f g d)) kBar ∧
        ∀ t : ℕ, c t = rckProductionWithGov f g d (k t) - k (t + 1)) := by
  rw [mem_feasiblePaths_rck_iff hkBar]
  refine ⟨fun ⟨h, hk0⟩ ↦ ⟨⟨hk0, fun t ↦ ⟨(h (t + 1)).1, ?_⟩⟩, fun t ↦ ?_⟩,
    fun ⟨⟨hk0, hstep⟩, hc⟩ ↦ ⟨fun t ↦ ?_, hk0⟩⟩
  · obtain ⟨_, hct, hk_next⟩ := h t; rw [rckProductionWithGov_apply]; linarith
  · obtain ⟨_, _, hk_next⟩ := h t; rw [rckProductionWithGov_apply]; linarith
  · have hk_t : 0 ≤ k t := by
      cases t with
      | zero => rw [hk0]; exact hkBar
      | succ n => exact (hstep n).1
    have hF_le : k (t + 1) ≤ f (k t) + (1 - d) * k t - g (k t) := by
      simpa [rckProductionWithGov_apply] using (hstep t).2
    have hct := hc t
    rw [rckProductionWithGov_apply] at hct
    exact ⟨hk_t, by linarith, by linarith⟩

end GovernmentProduction

/-! ### Local Lipschitz Regularity and Clarke Envelope Helpers for Non-Convex RCK Models -/

section NonconvexRCKCore

private def rckInteriorDomain (F : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ 0 < F p.1 - p.2}

private lemma isOpen_rckInteriorDomain {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Set.Ici 0)) :
    IsOpen (rckInteriorDomain F) := by
  let F' : ℝ → ℝ := fun k ↦ F (max 0 k)
  have hF'_cont : Continuous F' :=
    hF_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left 0 _
  have heq : rckInteriorDomain F =
      {p : ℝ × ℝ | 0 < p.1} ∩ ({p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | 0 < F' p.1 - p.2}) := by
    ext p; simp only [rckInteriorDomain, Set.mem_ofPred_eq, mem_inter_iff, F']
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by rwa [max_eq_right h1.le]⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by rwa [max_eq_right h1.le] at h3⟩⟩
  rw [heq]
  exact (isOpen_Ioi.preimage continuous_fst).inter ((isOpen_Ioi.preimage continuous_snd).inter
    (isOpen_Ioi.preimage ((hF'_cont.comp continuous_fst).sub continuous_snd)))

private lemma locallyLipschitzOn_comp {X Y Z : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] [SeminormedAddCommGroup Z] {s : Set X} {t : Set Y}
    {g : X → Y} {f : Y → Z} (hf : LocallyLipschitzOn t f) (hg : LocallyLipschitzOn s g)
    (hst : ∀ x ∈ s, g x ∈ t) : LocallyLipschitzOn s (f ∘ g) := by
  rw [locallyLipschitzOn_iff_forall_ball_pos] at hf hg ⊢; intro x hx
  obtain ⟨rf, hrf, Lf, hLf, hbf⟩ := hf (g x) (hst x hx); obtain ⟨rg, hrg, Lg, hLg, hbg⟩ := hg x hx
  let r : ℝ := min rg (rf / Lg); have hr : 0 < r := lt_min hrg (div_pos hrf hLg)
  have hmem_f : ∀ {w : X}, w ∈ Metric.ball x r ∩ s → g w ∈ Metric.ball (g x) rf ∩ t :=
    fun {w} hw ↦ ⟨Metric.mem_ball.2 (by
      rw [dist_eq_norm]
      calc ‖g w - g x‖ ≤ Lg * ‖w - x‖ := hbg w ⟨Metric.ball_subset_ball (min_le_left _ _) hw.1,
              hw.2⟩ x ⟨Metric.mem_ball_self hrg, hx⟩
        _ < Lg * r :=
            mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using Metric.mem_ball.1 hw.1) hLg
        _ ≤ Lg * (rf / Lg) := mul_le_mul_of_nonneg_left (min_le_right _ _) hLg.le
        _ = rf := mul_div_cancel₀ _ hLg.ne'), hst w hw.2⟩
  refine ⟨r, hr, Lf * Lg, mul_pos hLf hLg, fun y hy z hz ↦ ?_⟩
  calc ‖f (g y) - f (g z)‖ ≤ Lf * ‖g y - g z‖ := hbf (g y) (hmem_f hy) (g z) (hmem_f hz)
    _ ≤ Lf * (Lg * ‖y - z‖) := mul_le_mul_of_nonneg_left (hbg y
        ⟨Metric.ball_subset_ball (min_le_left _ _) hy.1, hy.2⟩ z
        ⟨Metric.ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩) hLf.le
    _ = (Lf * Lg) * ‖y - z‖ := (mul_assoc _ _ _).symm

private lemma hasGateauxDerivAt_of_hasFDerivAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {T : E →L[ℝ] F}
    {x : E} (hf : HasFDerivAt f T x) : HasGateauxDerivAt f T x := fun v ↦ by
  have hf0 : HasFDerivAt f T (x + (0 : ℝ) • v) := by simpa using hf
  have hd : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (T v) 0 := by
    simpa [Function.comp_def] using
      hf0.comp_hasDerivAt 0 (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v)
  exact ((hasDerivAt_iff_tendsto_slope_zero.1 hd).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) (t := {(0 : ℝ)}ᶜ) fun _ ht ↦ ne_of_gt ht)).congr
    fun t ↦ by simp

private lemma concaveOn_toReal_of_ereal_concave {u : ℝ → EReal}
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu0 : u 0 ≠ ⊥) (hu_mono : MonotoneOn u (Set.Ici 0))
    (hu_conc : ∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 → (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂)) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun c ↦ (u c).toReal) := by
  have hu_fin : ∀ c ≥ 0, u c ≠ ⊥ ∧ u c ≠ ⊤ := fun c hc ↦
    ⟨ne_bot_of_le_ne_bot hu0 (hu_mono Set.self_mem_Ici (Set.mem_Ici.2 hc) hc), hu_top c hc⟩
  refine ⟨convex_Ici 0, fun c₁ hc₁ c₂ hc₂ a b ha hb hab ↦ ?_⟩
  have hc_nn : 0 ≤ a * c₁ + b * c₂ := by nlinarith [Set.mem_Ici.1 hc₁, Set.mem_Ici.1 hc₂]
  have hconc := hu_conc c₁ hc₁ c₂ hc₂ a b ha hb hab
  rw [← EReal.coe_toReal (hu_fin c₁ hc₁).2 (hu_fin c₁ hc₁).1,
    ← EReal.coe_toReal (hu_fin c₂ hc₂).2 (hu_fin c₂ hc₂).1,
    ← EReal.coe_toReal (hu_fin _ hc_nn).2 (hu_fin _ hc_nn).1,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hconc
  simpa [smul_eq_mul] using hconc

private lemma rckReward_toReal_locallyLipschitzOn {u : ℝ → EReal} {F : ℝ → ℝ}
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_strictMono : StrictMonoOn u (Set.Ici 0))
    (hu_conc : ∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 → (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂))
    (hF_lip : LocallyLipschitzOn (Set.Ioi 0) F) :
    LocallyLipschitzOn (rckInteriorDomain F) (fun p ↦ (rckReward u F p).toReal) := by
  let uReal : ℝ → ℝ := fun c ↦ (u c).toReal
  have hu_fin : ∀ c > 0, u c ≠ ⊥ ∧ u c ≠ ⊤ := fun c hc ↦
    ⟨ne_bot_of_gt (bot_le.trans_lt (hu_strictMono Set.self_mem_Ici (Set.mem_Ici.2 hc.le) hc)),
      hu_top c hc.le⟩
  have huReal_conc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) uReal := by
    refine ⟨convex_Ioi 0, fun c₁ hc₁ c₂ hc₂ a b ha hb hab ↦ ?_⟩
    have hc_pos : 0 < a * c₁ + b * c₂ := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hc₂
      · linarith [mul_pos ha_pos hc₁, mul_nonneg hb (le_of_lt hc₂)]
    have hconc := hu_conc c₁ (le_of_lt hc₁) c₂ (le_of_lt hc₂) a b ha hb hab
    rw [← EReal.coe_toReal (hu_fin c₁ hc₁).2 (hu_fin c₁ hc₁).1,
      ← EReal.coe_toReal (hu_fin c₂ hc₂).2 (hu_fin c₂ hc₂).1,
      ← EReal.coe_toReal (hu_fin _ hc_pos).2 (hu_fin _ hc_pos).1,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hconc
    simpa [uReal, smul_eq_mul] using hconc
  have huReal_lip := locallyLipschitzOn_of_convexOn_or_concaveOn_finiteDimensional
    isOpen_Ioi (Or.inr huReal_conc)
  have hF1_lip : LocallyLipschitzOn (rckInteriorDomain F) (fun p : ℝ × ℝ ↦ F p.1) :=
    locallyLipschitzOn_comp hF_lip LipschitzWith.prod_fst.locallyLipschitz.locallyLipschitzOn
      fun _ hp ↦ hp.1
  exact locallyLipschitzOn_comp huReal_lip
    (hF1_lip.sub LipschitzWith.prod_snd.locallyLipschitz.locallyLipschitzOn) fun _ hp ↦ hp.2.2

private lemma discountedPartialSum_eq_coe_sum {δ : ℝ} {X : Type*} {w : X × X → EReal}
    {π : ℕ → X} {N : ℕ} (hw_bot : ∀ t < N, w (π t, π (t + 1)) ≠ ⊥)
    (hw_top : ∀ t < N, w (π t, π (t + 1)) ≠ ⊤) :
    discountedPartialSum δ w π N =
      ((∑ t ∈ Finset.range N, δ ^ t * (w (π t, π (t + 1))).toReal : ℝ) : EReal) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [discountedPartialSum_succ, ih (fun t ht ↦ hw_bot t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hw_top t (Nat.lt_succ_of_lt ht)), stepReward_def,
      ← EReal.coe_toReal (hw_top n (Nat.lt_succ_self n)) (hw_bot n (Nat.lt_succ_self n)),
      ← EReal.coe_mul, ← EReal.coe_add, Finset.sum_range_succ]

private lemma discountedUtility_eq_partialSum_add_tail {δ : ℝ} (hδ₀ : 0 < δ) {X : Type*}
    {w : X × X → EReal} {π : ℕ → X} (hw : ∀ t, w (π t, π (t + 1)) ≠ ⊤) (N : ℕ) :
    discountedUtility δ w π = discountedPartialSum δ w π N +
      ((δ ^ N : ℝ) : EReal) * discountedUtility δ w (tailPath^[N] π) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [ih, Function.iterate_succ_apply' tailPath n π]
    have ht1 : (tailPath^[n] π) 0 = π n := by simp
    have ht2 : (tailPath^[n] π) 1 = π (n + 1) := by rw [tailPath_iterate_apply, Nat.add_comm 1 n]
    have htail := discountedUtility_tailPath hδ₀ (w := w) (π := tailPath^[n] π)
      (by rw [ht1, ht2]; exact hw n)
    rw [htail, ht1, ht2, EReal.left_distrib_of_nonneg_of_ne_top
      (EReal.coe_nonneg.2 (pow_nonneg hδ₀.le n)) (EReal.coe_ne_top _),
      ← mul_assoc, ← EReal.coe_mul, ← pow_succ, discountedPartialSum_succ, stepReward_def,
      add_assoc]

private lemma discountedUtility_lt_of_tail_eq {δ : ℝ} (hδ₀ : 0 < δ) {X : Type*}
    {w : X × X → EReal} {π₁ π₂ : ℕ → X} {N : ℕ}
    (hw₁_top : ∀ t, w (π₁ t, π₁ (t + 1)) ≠ ⊤) (hw₂_top : ∀ t, w (π₂ t, π₂ (t + 1)) ≠ ⊤)
    (hw₁_bot : ∀ t < N, w (π₁ t, π₁ (t + 1)) ≠ ⊥) (hw₂_bot : ∀ t < N, w (π₂ t, π₂ (t + 1)) ≠ ⊥)
    (htail_eq : discountedUtility δ w (tailPath^[N] π₁) =
      discountedUtility δ w (tailPath^[N] π₂))
    (htail_bot : discountedUtility δ w (tailPath^[N] π₁) ≠ ⊥)
    (htail_top : discountedUtility δ w (tailPath^[N] π₁) ≠ ⊤)
    (hsum_lt : ∑ t ∈ Finset.range N, δ ^ t * (w (π₁ t, π₁ (t + 1))).toReal <
      ∑ t ∈ Finset.range N, δ ^ t * (w (π₂ t, π₂ (t + 1))).toReal) :
    discountedUtility δ w π₁ < discountedUtility δ w π₂ := by
  rw [discountedUtility_eq_partialSum_add_tail hδ₀ hw₁_top N,
    discountedUtility_eq_partialSum_add_tail hδ₀ hw₂_top N,
    discountedPartialSum_eq_coe_sum hw₁_bot (fun t _ ↦ hw₁_top t),
    discountedPartialSum_eq_coe_sum hw₂_bot (fun t _ ↦ hw₂_top t), ← htail_eq,
    ← EReal.coe_toReal htail_top htail_bot, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_lt_coe_iff]
  linarith

private lemma rck_prod_notMem_policyCorr_of_inada_of_locallyLipschitzOn
    {δ : ℝ} {u : ℝ → EReal} {F : ℝ → ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu0 : u 0 ≠ ⊥) (hu_strictMono : StrictMonoOn u (Set.Ici 0))
    (hu_conc : ∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 → (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂))
    (hu_inada : Tendsto (fun c : ℝ ↦ derivWithin (fun x ↦ (u x).toReal) (Set.Ioi c) c)
      (𝓝[>] 0) atTop)
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0) (hF_lip : LocallyLipschitzOn (Set.Ioi 0) F)
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1)
    (hF_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k)
    (hV_fin : ∀ k > 0, valueFunction rckStateSet (rckCorr F) δ (rckReward u F) k ≠ ⊥ ∧
      valueFunction rckStateSet (rckCorr F) δ (rckReward u F) k ≠ ⊤)
    {kBar : ℝ} (hkBar : 0 < kBar) :
    F kBar ∉ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar := by
  classical
  let uReal : ℝ → ℝ := fun c ↦ (u c).toReal
  have hu_mono : MonotoneOn u (Set.Ici 0) := hu_strictMono.monotoneOn
  have hu_fin : ∀ c ≥ 0, u c ≠ ⊥ ∧ u c ≠ ⊤ := fun c hc ↦
    ⟨ne_bot_of_le_ne_bot hu0 (hu_mono Set.self_mem_Ici (Set.mem_Ici.2 hc) hc), hu_top c hc⟩
  have huReal_coe : ∀ c ≥ 0, (uReal c : EReal) = u c :=
    fun c hc ↦ EReal.coe_toReal (hu_fin c hc).2 (hu_fin c hc).1
  have huReal_conc := concaveOn_toReal_of_ereal_concave hu_top hu0 hu_mono hu_conc
  have hF_nonneg : ∀ k ≥ 0, 0 ≤ F k := fun k hk ↦ by
    rw [← hF_zero]; exact hF_mono Set.self_mem_Ici (Set.mem_Ici.2 hk) hk
  obtain ⟨εStar, hεStar, hgt⟩ := hF_gt
  have hFkBar_pos : 0 < F kBar :=
    ((lt_min hεStar hkBar).trans (hgt _ ⟨lt_min hεStar hkBar, min_le_left _ _⟩)).trans_le
      (hF_mono (lt_min hεStar hkBar).le hkBar.le (min_le_right _ _))
  have hw_top : ∀ p ∈ correspondenceGraph (closure rckStateSet) (rckCorr F), rckReward u F p ≠ ⊤ :=
    fun _ hp ↦ hu_top _ (sub_nonneg.2 (mem_rckCorr_iff.1 hp.2).2)
  have hw_x_top : ∀ x ≥ 0, ∀ z ∈ rckCorr F x, rckReward u F (x, z) ≠ ⊤ :=
    fun _ _ _ hz ↦ hu_top _ (sub_nonneg.2 (mem_rckCorr_iff.1 hz).2)
  intro hF_mem
  obtain ⟨⟨σ, hσ_opt⟩, _⟩ := rck_exists_optimalPath hδ₀ hδ₁ hu_top hu_cont hu_mono hF_cont
    hF_mono hF_zero hF_limsup hFkBar_pos.le
  let kStar : ℕ → ℝ := consPath kBar σ
  have hkStar_feas : kStar ∈ feasiblePaths rckStateSet (rckCorr F) kBar :=
    consPath_mem_feasiblePaths (by rw [closure_rckStateSet]; exact hkBar.le)
      ⟨hFkBar_pos.le, le_rfl⟩ hσ_opt.1
  have hkStar_0 : kStar 0 = kBar := rfl
  have hkStar_1 : kStar 1 = F kBar := hσ_opt.1.1
  have hkStar_opt : IsOptimalPath rckStateSet (rckCorr F) δ (rckReward u F) kBar kStar := by
    refine ⟨hkStar_feas, ?_⟩
    rw [discountedUtility_consPath hδ₀
      (hw_x_top kBar hkBar.le _ (by rw [hσ_opt.1.1]; exact ⟨hFkBar_pos.le, le_rfl⟩)),
      hσ_opt.1.1, hσ_opt.2]
    exact ((mem_policyCorr_iff_eq_bellmanObj hδ₀ (by rw [closure_rckStateSet]; exact hkBar.le)
      (hw_x_top kBar hkBar.le)).1 hF_mem).2.symm
  have hkStar_nonneg : ∀ t, 0 ≤ kStar t := fun t ↦ by
    have ht := hkStar_feas.2.1 t
    rwa [closure_rckStateSet] at ht
  have hkStar_step : ∀ t, 0 ≤ kStar (t + 1) ∧ kStar (t + 1) ≤ F (kStar t) :=
    ((mem_feasiblePaths_rck_iff hkBar.le).1 hkStar_feas).2
  have hkStar_rew_fin : ∀ {π : ℕ → ℝ}, π ∈ feasiblePaths rckStateSet (rckCorr F) kBar →
      ∀ t, rckReward u F (π t, π (t + 1)) ≠ ⊥ ∧ rckReward u F (π t, π (t + 1)) ≠ ⊤ :=
    fun hπ t ↦ hu_fin _ (sub_nonneg.2 (((mem_feasiblePaths_rck_iff hkBar.le).1 hπ).2 t).2)
  by_cases h_all : ∀ t ≥ 1, kStar (t + 1) = F (kStar t)
  · have h_eq_all : ∀ t, kStar (t + 1) = F (kStar t) := by
      rintro (_ | t)
      · rw [hkStar_0, hkStar_1]
      · exact h_all (t + 1) (Nat.le_add_left 1 t)
    have hkStar_rew : ∀ t, rckReward u F (kStar t, kStar (t + 1)) = u 0 := fun t ↦ by
      rw [rckReward_apply, h_eq_all t, sub_self]
    let kAlt : ℕ → ℝ := fun t ↦ match t with
      | 0 => kBar
      | 1 => F kBar / 2
      | _ + 2 => 0
    have hkAlt_feas : kAlt ∈ feasiblePaths rckStateSet (rckCorr F) kBar :=
      (mem_feasiblePaths_rck_iff hkBar.le).2 ⟨rfl, fun t ↦ by
        rcases t with _ | _ | t
        · change 0 ≤ F kBar / 2 ∧ F kBar / 2 ≤ F kBar
          exact ⟨by linarith, by linarith⟩
        · change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ F (F kBar / 2)
          exact ⟨le_rfl, hF_nonneg _ (by linarith)⟩
        · change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ F 0
          rw [hF_zero]; exact ⟨le_rfl, le_rfl⟩⟩
    have htail_rew : ∀ t, rckReward u F ((tailPath^[2] kAlt) t, (tailPath^[2] kAlt) (t + 1)) =
        u 0 := fun t ↦ by
      rw [tailPath_iterate_apply, tailPath_iterate_apply]
      change rckReward u F (0, 0) = u 0
      rw [rckReward_apply, hF_zero, sub_self]
    have htail_eq : discountedUtility δ (rckReward u F) (tailPath^[2] kStar) =
        discountedUtility δ (rckReward u F) (tailPath^[2] kAlt) := by
      simp only [discountedUtility_def]
      congr 1; ext N; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [stepReward_def, stepReward_def, htail_rew t, tailPath_iterate_apply,
        tailPath_iterate_apply, show t + 1 + 2 = (t + 2) + 1 by omega, hkStar_rew]
    have htail_val : discountedUtility δ (rckReward u F) (tailPath^[2] kStar) =
        ((uReal 0 / (1 - δ) : ℝ) : EReal) :=
      le_antisymm
        (discountedUtility_le_of_le_const hδ₀.le hδ₁ fun t ↦ by
          rw [tailPath_iterate_apply, tailPath_iterate_apply,
            show t + 1 + 2 = (t + 2) + 1 by omega, hkStar_rew, huReal_coe 0 le_rfl])
        (le_discountedUtility_of_ge_const hδ₀.le hδ₁ fun t ↦ by
          rw [tailPath_iterate_apply, tailPath_iterate_apply,
            show t + 1 + 2 = (t + 2) + 1 by omega, hkStar_rew, huReal_coe 0 le_rfl])
    have hu_half_gt : uReal 0 < uReal (F kBar / 2) := by
      rw [← EReal.coe_lt_coe_iff, huReal_coe 0 le_rfl, huReal_coe _ (half_pos hFkBar_pos).le]
      exact hu_strictMono Set.self_mem_Ici (Set.mem_Ici.2 (half_pos hFkBar_pos).le)
        (half_pos hFkBar_pos)
    have hu_Fhalf_ge : uReal 0 ≤ uReal (F (F kBar / 2)) := by
      rw [← EReal.coe_le_coe_iff, huReal_coe 0 le_rfl,
        huReal_coe _ (hF_nonneg _ (half_pos hFkBar_pos).le)]
      exact hu_mono Set.self_mem_Ici (Set.mem_Ici.2 (hF_nonneg _ (half_pos hFkBar_pos).le))
        (hF_nonneg _ (half_pos hFkBar_pos).le)
    have hsum_lt : ∑ t ∈ Finset.range 2, δ ^ t * (rckReward u F (kStar t, kStar (t + 1))).toReal <
        ∑ t ∈ Finset.range 2, δ ^ t * (rckReward u F (kAlt t, kAlt (t + 1))).toReal := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        pow_one, one_mul, hkStar_rew, rckReward_apply]
      have hkAlt0 : F (kAlt 0) - kAlt 1 = F kBar / 2 := by
        dsimp only [kAlt]; ring
      have hkAlt1 : F (kAlt 1) - kAlt 2 = F (F kBar / 2) := by
        dsimp only [kAlt]; ring
      rw [hkAlt0, hkAlt1]
      change uReal 0 + δ * uReal 0 < uReal (F kBar / 2) + δ * uReal (F (F kBar / 2))
      linarith [mul_le_mul_of_nonneg_left hu_Fhalf_ge hδ₀.le]
    have hlt := discountedUtility_lt_of_tail_eq hδ₀
      (fun t ↦ (hkStar_rew_fin hkStar_feas t).2) (fun t ↦ (hkStar_rew_fin hkAlt_feas t).2)
      (fun t _ ↦ (hkStar_rew_fin hkStar_feas t).1) (fun t _ ↦ (hkStar_rew_fin hkAlt_feas t).1)
      htail_eq (htail_val ▸ EReal.coe_ne_bot _) (htail_val ▸ EReal.coe_ne_top _) hsum_lt
    exact not_lt_of_ge ((discountedUtility_le_valueFunction hkAlt_feas).trans_eq hkStar_opt.2.symm)
      hlt
  · push Not at h_all
    have h_ex : ∃ t, 1 ≤ t ∧ kStar (t + 1) < F (kStar t) := by
      obtain ⟨t, ht, hne⟩ := h_all
      exact ⟨t, ht, lt_of_le_of_ne (hkStar_step t).2 hne⟩
    let T : ℕ := Nat.find h_ex
    have hT_ge : 1 ≤ T := (Nat.find_spec h_ex).1
    have hT_lt : kStar (T + 1) < F (kStar T) := (Nat.find_spec h_ex).2
    have h_eq_lt : ∀ t < T, kStar (t + 1) = F (kStar t) := fun t ht ↦ by
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · rw [hkStar_0, hkStar_1]
      · exact le_antisymm (hkStar_step t).2
          (not_lt.1 fun hlt ↦ Nat.find_min h_ex ht ⟨ht_pos, hlt⟩)
    have hkStar_T_pos : 0 < kStar T := by
      by_contra hle
      have h0 : kStar T = 0 := le_antisymm (not_lt.1 hle) (hkStar_nonneg T)
      have hFT : F (kStar T) = 0 := by rw [h0, hF_zero]
      linarith [(hkStar_step T).1]
    have hkStar_pos : ∀ s ≤ T, 0 < kStar s := fun s hs ↦ by
      by_contra hle
      have hs0 : kStar s = 0 := le_antisymm (not_lt.1 hle) (hkStar_nonneg s)
      have hzero_add : ∀ m, s + m ≤ T → kStar (s + m) = 0 := fun m ↦ by
        induction m with
        | zero => intro _; simpa using hs0
        | succ m ih =>
          intro hm
          rw [← Nat.add_assoc, h_eq_lt _ (by omega), ih (by omega), hF_zero]
      have hT0 := hzero_add (T - s) (by omega)
      rw [Nat.add_sub_cancel' hs] at hT0
      exact hkStar_T_pos.ne' hT0
    let kPert : ℝ → ℕ → ℝ := fun ε t ↦
      if t = 0 then kBar else if t ≤ T then F^[t - 1] (F kBar - ε) else kStar t
    have hkPert_0 : ∀ ε, kPert ε 0 = kBar := fun _ ↦ ite_eq_left_iff.2 fun h ↦ (h rfl).elim
    have hkPert_1 : ∀ ε, kPert ε 1 = F kBar - ε := fun ε ↦ by simp [kPert, hT_ge]
    have hkPert_succ : ∀ ε t, 1 ≤ t → t < T → kPert ε (t + 1) = F (kPert ε t) := by
      intro ε t ht1 htT
      simp only [kPert, Nat.succ_ne_zero, ↓reduceIte, htT.le, show t ≠ 0 by omega,
        show t + 1 ≤ T by omega, Nat.add_sub_cancel]
      conv_lhs => rw [← Nat.sub_add_cancel ht1, Function.iterate_succ_apply']
    have hkPert_lip : ∀ s, 1 ≤ s → s ≤ T → ∃ r > (0 : ℝ), ∃ C ≥ (0 : ℝ),
        (∀ t, 1 ≤ t → t ≤ s → ∀ ε ∈ Set.Icc 0 r, 0 < kPert ε t) ∧
          ∀ ε ∈ Set.Icc 0 r, |kPert ε s - kStar s| ≤ C * ε := by
      intro s
      induction s with
      | zero => intro h; omega
      | succ s ih =>
        intro hs1 hsT
        rcases Nat.eq_zero_or_pos s with rfl | hs_pos
        · refine ⟨F kBar / 2, half_pos hFkBar_pos, 1, zero_le_one, ?_, ?_⟩
          · intro t ht1 htle ε hε
            have ht_eq : t = 1 := by omega
            subst ht_eq
            rw [hkPert_1]
            linarith [hε.2]
          · intro ε hε
            rw [show (0 + 1 : ℕ) = 1 from rfl, hkPert_1, hkStar_1, sub_sub_cancel_left, abs_neg,
              abs_of_nonneg hε.1, one_mul]
        · obtain ⟨r_s, hr_s, C_s, hC_s, hpos_s, hlip_s⟩ := ih hs_pos (by omega)
          obtain ⟨ρ, hρ, L, hL, hF_ball⟩ :=
            locallyLipschitzOn_iff_forall_ball_pos.1 hF_lip (kStar s) (hkStar_pos s (by omega))
          have hpos_s1 : 0 < kStar (s + 1) := hkStar_pos (s + 1) hsT
          let r : ℝ := min r_s (min (ρ / (2 * (C_s + 1)))
            (kStar (s + 1) / (2 * (L * (C_s + 1) + 1))))
          have hr_pos : 0 < r := by positivity
          have hbound_s1 : ∀ ε ∈ Set.Icc 0 r, |kPert ε (s + 1) - kStar (s + 1)| ≤
            (L * C_s) * ε := by
            intro ε hε
            have hε_s : ε ∈ Set.Icc 0 r_s := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
            have hk_pos : 0 < kPert ε s := hpos_s s hs_pos le_rfl ε hε_s
            have h_dist : |kPert ε s - kStar s| ≤ C_s * ε := hlip_s ε hε_s
            have h_rho : |kPert ε s - kStar s| < ρ := calc
              |kPert ε s - kStar s| ≤ C_s * ε := h_dist
              _ ≤ (C_s + 1) * r := mul_le_mul (by linarith) hε.2 hε.1 (by positivity)
              _ ≤ (C_s + 1) * (ρ / (2 * (C_s + 1))) := mul_le_mul_of_nonneg_left
                    ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)
              _ = ρ / 2 := by field_simp [show (C_s + 1 : ℝ) ≠ 0 by linarith]
              _ < ρ := half_lt_self hρ
            have h_ball : kPert ε s ∈ Metric.ball (kStar s) ρ ∩ Set.Ioi 0 :=
              ⟨Metric.mem_ball.2 (by simpa [Real.dist_eq] using h_rho), hk_pos⟩
            have h_self : kStar s ∈ Metric.ball (kStar s) ρ ∩ Set.Ioi 0 :=
              ⟨Metric.mem_ball_self hρ, hkStar_pos s (by omega)⟩
            rw [hkPert_succ ε s hs_pos (by omega), h_eq_lt s (by omega)]
            have hF_le := hF_ball (kPert ε s) h_ball (kStar s) h_self
            rw [Real.norm_eq_abs, Real.norm_eq_abs] at hF_le
            exact hF_le.trans
              ((mul_le_mul_of_nonneg_left h_dist hL.le).trans_eq (mul_assoc _ _ _).symm)
          refine ⟨r, hr_pos, L * C_s, by positivity, ?_, hbound_s1⟩
          intro t ht1 htle ε hε
          rcases eq_or_lt_of_le htle with rfl | hlt
          · have hlt_val : |kPert ε (s + 1) - kStar (s + 1)| < kStar (s + 1) := calc
              |kPert ε (s + 1) - kStar (s + 1)| ≤ (L * C_s) * ε := hbound_s1 ε hε
              _ ≤ (L * (C_s + 1) + 1) * r := mul_le_mul (by nlinarith) hε.2 hε.1 (by positivity)
              _ ≤ (L * (C_s + 1) + 1) * (kStar (s + 1) / (2 * (L * (C_s + 1) + 1))) :=
                    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
                      (by positivity)
              _ = kStar (s + 1) / 2 := by
                    field_simp [show L * (C_s + 1) + 1 ≠ 0 by positivity]
              _ < kStar (s + 1) := half_lt_self hpos_s1
            linarith [(abs_lt.1 hlt_val).1]
          · exact hpos_s t ht1 (by omega) ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
    obtain ⟨r_T, hr_T, C_T, hC_T, hpos_T, hlip_T⟩ := hkPert_lip T hT_ge le_rfl
    let c_T : ℝ := F (kStar T) - kStar (T + 1)
    have hc_T : 0 < c_T := sub_pos.2 hT_lt
    obtain ⟨r_F, hr_F, L_F, hL_F, hF_ball⟩ :=
      locallyLipschitzOn_iff_forall_ball_pos.1 hF_lip (kStar T) (hkStar_pos T le_rfl)
    have huReal_lip : LocallyLipschitzOn (Set.Ioi 0) uReal :=
      locallyLipschitzOn_of_convexOn_or_concaveOn_finiteDimensional isOpen_Ioi
        (Or.inr (huReal_conc.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)))
    obtain ⟨r_u, hr_u, L_u, hL_u, hu_ball⟩ :=
      locallyLipschitzOn_iff_forall_ball_pos.1 huReal_lip c_T hc_T
    let r : ℝ := min r_T (min (F kBar / 2) (min (r_F / (2 * (C_T + 1)))
      (min (r_u / (2 * (L_F * C_T + 1))) (c_T / (2 * (L_F * C_T + 1))))))
    have hr_pos : 0 < r := by positivity
    let M_0 : ℝ := L_u * (L_F * C_T)
    obtain ⟨ε, hε_gt, hε_pos, hε_lt⟩ :=
      ((hu_inada.eventually (eventually_gt_atTop (δ ^ T * M_0))).and
      (Ioo_mem_nhdsGT hr_pos)).exists
    have hε_T : ε ∈ Set.Icc 0 r_T := ⟨hε_pos.le, hε_lt.le.trans (min_le_left _ _)⟩
    have hε_F : ε < F kBar / 2 := hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hT_dist : |kPert ε T - kStar T| ≤ C_T * ε := hlip_T ε hε_T
    have hT_rF : |kPert ε T - kStar T| < r_F := calc
      |kPert ε T - kStar T| ≤ C_T * ε := hT_dist
      _ < (C_T + 1) * r := mul_lt_mul' (by linarith) hε_lt hε_pos.le (by positivity)
      _ ≤ (C_T + 1) * (r_F / (2 * (C_T + 1))) := mul_le_mul_of_nonneg_left
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by positivity)
      _ = r_F / 2 := by field_simp [show (C_T + 1 : ℝ) ≠ 0 by linarith]
      _ < r_F := half_lt_self hr_F
    have hFT_le : |F (kPert ε T) - F (kStar T)| ≤ (L_F * C_T) * ε := by
      have h1 := hF_ball (kPert ε T)
        ⟨Metric.mem_ball.2 (by simpa [Real.dist_eq] using hT_rF), hpos_T T hT_ge le_rfl ε hε_T⟩
        (kStar T) ⟨Metric.mem_ball_self hr_F, hkStar_pos T le_rfl⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hT_dist hL_F.le).trans_eq (mul_assoc _ _ _).symm)
    have hc_diff_eq : (F (kPert ε T) - kStar (T + 1)) - c_T = F (kPert ε T) - F (kStar T) := by
      dsimp only [c_T]; ring
    have hc_ru : |(F (kPert ε T) - kStar (T + 1)) - c_T| < r_u := calc
      |(F (kPert ε T) - kStar (T + 1)) - c_T| = |F (kPert ε T) - F (kStar T)| := by
        rw [hc_diff_eq]
      _ ≤ (L_F * C_T) * ε := hFT_le
      _ < (L_F * C_T + 1) * r := mul_lt_mul' (by linarith) hε_lt hε_pos.le (by positivity)
      _ ≤ (L_F * C_T + 1) * (r_u / (2 * (L_F * C_T + 1))) := mul_le_mul_of_nonneg_left
            ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
              (min_le_left _ _)))) (by positivity)
      _ = r_u / 2 := by field_simp [show L_F * C_T + 1 ≠ 0 by positivity]
      _ < r_u := half_lt_self hr_u
    have hc_cT : |(F (kPert ε T) - kStar (T + 1)) - c_T| < c_T := calc
      |(F (kPert ε T) - kStar (T + 1)) - c_T| = |F (kPert ε T) - F (kStar T)| := by
        rw [hc_diff_eq]
      _ ≤ (L_F * C_T) * ε := hFT_le
      _ < (L_F * C_T + 1) * r := mul_lt_mul' (by linarith) hε_lt hε_pos.le (by positivity)
      _ ≤ (L_F * C_T + 1) * (c_T / (2 * (L_F * C_T + 1))) := mul_le_mul_of_nonneg_left
            ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
              (min_le_right _ _)))) (by positivity)
      _ = c_T / 2 := by field_simp [show L_F * C_T + 1 ≠ 0 by positivity]
      _ < c_T := half_lt_self hc_T
    have hc_pert_pos : 0 < F (kPert ε T) - kStar (T + 1) := by linarith [(abs_lt.1 hc_cT).1]
    have hu_T_lip : |uReal (F (kPert ε T) - kStar (T + 1)) - uReal c_T| ≤ M_0 * ε := by
      have h1 := hu_ball (F (kPert ε T) - kStar (T + 1))
        ⟨Metric.mem_ball.2 (by rw [Real.dist_eq]; exact hc_ru), hc_pert_pos⟩
        c_T ⟨Metric.mem_ball_self hr_u, hc_T⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hc_diff_eq] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hFT_le hL_u.le).trans_eq (mul_assoc _ _ _).symm)
    have hkPert_feas : kPert ε ∈ feasiblePaths rckStateSet (rckCorr F) kBar := by
      refine (mem_feasiblePaths_rck_iff hkBar.le).2 ⟨rfl, fun t ↦ ?_⟩
      rcases lt_trichotomy t T with htT | rfl | htT
      · rcases Nat.eq_zero_or_pos t with rfl | ht_pos
        · rw [hkPert_0, show (0 + 1 : ℕ) = 1 from rfl, hkPert_1]
          exact ⟨by linarith, by linarith⟩
        · rw [hkPert_succ ε t ht_pos htT]
          exact ⟨(hpos_T (t + 1) (by omega) (Nat.succ_le_of_lt htT) ε hε_T).le.trans_eq
            (hkPert_succ ε t ht_pos htT), le_rfl⟩
      · have hkpT1 : kPert ε (T + 1) = kStar (T + 1) := by
          simp only [kPert, Nat.succ_ne_zero, ↓reduceIte, show ¬ T + 1 ≤ T by omega]
        rw [hkpT1]
        exact ⟨(hkStar_step T).1, by linarith⟩
      · have hkp1 : kPert ε t = kStar t := by
          simp only [kPert, show t ≠ 0 by omega, ↓reduceIte, show ¬ t ≤ T by omega]
        have hkp2 : kPert ε (t + 1) = kStar (t + 1) := by
          simp only [kPert, Nat.succ_ne_zero, ↓reduceIte, show ¬ t + 1 ≤ T by omega]
        rw [hkp1, hkp2]
        exact hkStar_step t
    have htail_eq : discountedUtility δ (rckReward u F) (tailPath^[T + 1] kStar) =
        discountedUtility δ (rckReward u F) (tailPath^[T + 1] (kPert ε)) := by
      have hfun : tailPath^[T + 1] kStar = tailPath^[T + 1] (kPert ε) := by
        ext s
        simp only [tailPath_iterate_apply, kPert, show s + (T + 1) ≠ 0 by omega, ↓reduceIte,
          show ¬ s + (T + 1) ≤ T by omega]
      rw [hfun]
    have hopt_all := forall_mem_policyCorr_of_isOptimalPath hδ₀ hw_top (hV_fin kBar hkBar).1
      (hV_fin kBar hkBar).2 hkStar_opt
    have htail_val_eq : discountedUtility δ (rckReward u F) (tailPath^[T + 1] kStar) =
        valueFunction rckStateSet (rckCorr F) δ (rckReward u F) (kStar (T + 1)) :=
      (hopt_all (T + 1)).1.2
    have htail_fin := valueFunctionReal_eq_partialSum_add_tail hδ₀ hw_top hkStar_feas
      (hV_fin kBar hkBar).1 (hV_fin kBar hkBar).2 (fun t ↦ (hopt_all t).2) (T + 1)
    have hu_ge : derivWithin uReal (Set.Ioi ε) ε * ε ≤ uReal ε - uReal 0 := by
      have hdiff_l : DifferentiableWithinAt ℝ uReal (Set.Iio ε) ε := by
        simpa using (huReal_conc.neg.differentiableWithinAt_Iio_of_mem_interior
          (by rw [interior_Ici]; exact hε_pos)).neg
      have hs := huReal_conc.leftDeriv_le_slope Set.self_mem_Ici
        (Set.mem_Ici.2 hε_pos.le) hε_pos hdiff_l
      have hlr : derivWithin uReal (Set.Ioi ε) ε ≤ derivWithin uReal (Set.Iio ε) ε := by
        simpa [derivWithin.neg] using huReal_conc.neg.leftDeriv_le_rightDeriv_of_mem_interior
          (by rw [interior_Ici]; exact hε_pos)
      have hle := hlr.trans hs; rwa [slope_def_field, sub_zero, le_div_iff₀ hε_pos] at hle
    have hsum_split : ∀ (π : ℕ → ℝ),
        ∑ t ∈ Finset.range (T + 1), δ ^ t * (rckReward u F (π t, π (t + 1))).toReal =
          (∑ t ∈ Finset.range (T - 1), δ ^ (t + 1) * (rckReward u F (π (t + 1), π (t +
            2))).toReal) +
            (rckReward u F (π 0, π 1)).toReal +
            δ ^ T * (rckReward u F (π T, π (T + 1))).toReal := fun π ↦ by
      rw [Finset.sum_range_succ, ← Nat.sub_add_cancel hT_ge, Finset.sum_range_succ', pow_zero,
        one_mul, Nat.sub_add_cancel hT_ge]
    have hmid_star :
        ∑ t ∈ Finset.range (T - 1), δ ^ (t + 1) * (rckReward u F (kStar (t + 1), kStar (t +
          2))).toReal =
          ∑ t ∈ Finset.range (T - 1), δ ^ (t + 1) * uReal 0 := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      rw [rckReward_apply, h_eq_lt (t + 1) (by omega), sub_self]
    have hmid_pert :
        ∑ t ∈ Finset.range (T - 1), δ ^ (t + 1) *
            (rckReward u F (kPert ε (t + 1), kPert ε (t + 2))).toReal =
          ∑ t ∈ Finset.range (T - 1), δ ^ (t + 1) * uReal 0 := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      rw [rckReward_apply, hkPert_succ ε (t + 1) (by omega) (by omega), sub_self]
    have hsum_lt :
        ∑ t ∈ Finset.range (T + 1), δ ^ t * (rckReward u F (kStar t, kStar (t + 1))).toReal <
          ∑ t ∈ Finset.range (T + 1), δ ^ t * (rckReward u F (kPert ε t, kPert ε (t +
            1))).toReal := by
      rw [hsum_split kStar, hsum_split (kPert ε), hmid_star, hmid_pert]
      have h0_star : (rckReward u F (kStar 0, kStar 1)).toReal = uReal 0 := by
        rw [rckReward_apply, hkStar_0, hkStar_1, sub_self]
      have h0_pert : (rckReward u F (kPert ε 0, kPert ε 1)).toReal = uReal ε := by
        rw [rckReward_apply, hkPert_0, hkPert_1, sub_sub_cancel]
      have hT_pert : (rckReward u F (kPert ε T, kPert ε (T + 1))).toReal =
          uReal (F (kPert ε T) - kStar (T + 1)) := by
        have hkT1 : kPert ε (T + 1) = kStar (T + 1) := by
          simp only [kPert, Nat.succ_ne_zero, ↓reduceIte, show ¬ T + 1 ≤ T by omega]
        rw [rckReward_apply, hkT1]
      rw [h0_star, h0_pert, hT_pert]
      change _ + uReal 0 + δ ^ T * uReal c_T < _ + uReal ε +
        δ ^ T * uReal (F (kPert ε T) - kStar (T + 1))
      have h_gain : δ ^ T * M_0 * ε < uReal ε - uReal 0 :=
        (mul_lt_mul_of_pos_right hε_gt hε_pos).trans_le hu_ge
      have h_loss : -(M_0 * ε) ≤ uReal (F (kPert ε T) - kStar (T + 1)) - uReal c_T :=
        (neg_le_of_abs_le hu_T_lip)
      have h_dloss : -(δ ^ T * M_0 * ε) ≤
          δ ^ T * (uReal (F (kPert ε T) - kStar (T + 1)) - uReal c_T) := by
        have := mul_le_mul_of_nonneg_left h_loss (pow_nonneg hδ₀.le T)
        linarith
      linarith
    have hlt := discountedUtility_lt_of_tail_eq hδ₀
      (fun t ↦ (hkStar_rew_fin hkStar_feas t).2) (fun t ↦ (hkStar_rew_fin hkPert_feas t).2)
      (fun t _ ↦ (hkStar_rew_fin hkStar_feas t).1) (fun t _ ↦ (hkStar_rew_fin hkPert_feas t).1)
      htail_eq (htail_val_eq ▸ htail_fin.1) (htail_val_eq ▸ htail_fin.2.1) hsum_lt
    exact not_lt_of_ge ((discountedUtility_le_valueFunction hkPert_feas).trans_eq hkStar_opt.2.symm)
      hlt

private lemma rck_clarke_envelope_of_interior_policyCorr {δ : ℝ} {u : ℝ → EReal} {F : ℝ → ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_strictMono : StrictMonoOn u (Set.Ici 0))
    (hu_conc : ∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 → (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂))
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0) (hF_lip : LocallyLipschitzOn (Set.Ioi 0) F)
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1)
    (hF_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k)
    {kBar : ℝ} (hkBar : 0 < kBar)
    (h0_not : (0 : ℝ) ∉ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar)
    (hF_not : F kBar ∉ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar)
    (hreg : ∀ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
      IsClarkeRegularAt (fun p ↦ (rckReward u F p).toReal) (kBar, k')) :
    IsLocallyLipschitzAt (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar ∧
      (∀ v : ℝ, ∃ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
        clarkeDirDeriv (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar v ≤
          partialClarkeDirDerivX (fun p ↦ (rckReward u F p).toReal) kBar k' v) ∧
      clarkeSubdiff (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar ⊆
        weakStarClosure (convexHull ℝ
          (⋃ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
            partialClarkeSubdiffX (fun p ↦ (rckReward u F p).toReal) kBar k')) := by
  have hu_pos : ∀ c > 0, u c ≠ ⊥ := fun c hc ↦
    ne_bot_of_gt (bot_le.trans_lt (hu_strictMono Set.self_mem_Ici (Set.mem_Ici.2 hc.le) hc))
  have hF_nonneg : ∀ k ≥ 0, 0 ≤ F k := fun k hk ↦ by
    rw [← hF_zero]; exact hF_mono Set.self_mem_Ici (Set.mem_Ici.2 hk) hk
  have hV_cont_Ici := rck_valueFunction_continuousOn hδ₀ hδ₁ hu_top hu_cont
    hu_strictMono.monotoneOn hF_cont hF_mono hF_zero hF_limsup
  have hV_fin_pos := fun k (hk : 0 < k) ↦ rck_valueFunction_finite_of_gt_on_Ioc hδ₀ hδ₁ hu_top
    hu_strictMono.monotoneOn hu_pos hF_mono hF_zero hF_limsup hF_gt hk
  obtain ⟨_, hG_cpt, hG_uhc_Ici⟩ := rck_policyCorr_nonempty_compact_uhc hδ₀ hδ₁ hu_top hu_cont
    hu_strictMono.monotoneOn hF_cont hF_mono hF_zero hF_limsup
  have hG_cl_eq : closure (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar) =
      policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar :=
    (hG_cpt kBar hkBar.le).isClosed.closure_eq
  have hΓ_uhc : UpperHemicontinuousAt (rckCorr F) kBar := fun U hU ↦ by
    filter_upwards [eventually_nhdsWithin_iff.1
      (rckCorr_upperHemicontinuousOn hF_cont hF_nonneg kBar hkBar.le U hU),
      Ici_mem_nhds hkBar] with _ h1 h2 using h1 h2
  have hG_uhc : UpperHemicontinuousAt (policyCorr rckStateSet (rckCorr F) δ (rckReward u F)) kBar :=
    fun U hU ↦ by
      filter_upwards [eventually_nhdsWithin_iff.1 (hG_uhc_Ici kBar hkBar.le U hU),
        Ici_mem_nhds hkBar] with _ h1 h2 using h1 h2
  have hw_ne_top : ∀ p ∈ correspondenceGraph (closure rckStateSet) (rckCorr F),
      rckReward u F p ≠ ⊤ := fun p hp ↦ hu_top _ (sub_nonneg.2 (mem_rckCorr_iff.1 hp.2).2)
  have hw_cont : ContinuousOn (rckReward u F)
      (correspondenceGraph (closure rckStateSet) (rckCorr F)) := by
    rw [closure_rckStateSet]
    exact hu_cont.comp ((hF_cont.comp continuous_fst.continuousOn
      fun _ (hp : _ ∈ correspondenceGraph (Set.Ici 0) (rckCorr F)) ↦ hp.1).sub
        continuous_snd.continuousOn)
      fun _ (hp : _ ∈ correspondenceGraph (Set.Ici 0) (rckCorr F)) ↦
        Set.mem_Ici.2 (sub_nonneg.2 hp.2.2)
  obtain ⟨W', hW'_sub, hW'_open, hxBar_W', hinter_all⟩ :=
    neighborhood_policy_subset_of_continuous_barrier
      (X := ℝ) (W := rckStateSet) (Γ := rckCorr F) (δ := δ) (w := rckReward u F)
      (V := valueFunction rckStateSet (rckCorr F) δ (rckReward u F)) (H := rckBarrier F)
      isOpen_Ioi hkBar (fun z _ _ hy ↦ by rw [closure_rckStateSet]; exact hy.1)
      (fun x hx ↦ ⟨0, le_rfl, hF_nonneg x (le_of_lt hx)⟩) (fun _ _ ↦ isCompact_Icc)
      hΓ_uhc hδ₀ hw_ne_top hw_cont
      (fun z hz ↦ (rck_valueFunction_lt_top hδ₀ hδ₁ hu_top hu_strictMono.monotoneOn hF_mono
        hF_zero hF_limsup (by rwa [closure_rckStateSet] at hz)).ne)
      (by rwa [closure_rckStateSet])
      (fun x hx ↦ valueFunction_eq_bellmanRHS hδ₀ (subset_closure hx)
        (fun y hy ↦ hw_ne_top (x, y) ⟨subset_closure hx, hy⟩))
      ((rckBarrier_continuousOn hF_cont).mono
        fun _ (hp : _ ∈ closure rckStateSet ×ˢ closure rckStateSet) ↦ by
          rw [closure_rckStateSet] at hp; exact ⟨hp.1, Set.mem_univ _⟩)
      (fun x hx _ _ hH ↦ rckBarrier_nonpos_imp_mem
        (hF_nonneg x (by rwa [closure_rckStateSet] at hx)) hH)
      (fun yBar hyBar ↦ rck_interior_barrier_lt_zero h0_not hF_not yBar hyBar)
  have hintT_open := isOpen_rckInteriorDomain hF_cont
  have hwReal_lip := rckReward_toReal_locallyLipschitzOn hu_top hu_strictMono hu_conc hF_lip
  have hy_intT : ∀ y ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
      (kBar, y) ∈ rckInteriorDomain F := fun y hy ↦ by
    have hmem := policyCorr_subset rckStateSet (rckCorr F) δ (rckReward u F) kBar hy
    exact ⟨hkBar, lt_of_le_of_ne hmem.1 fun heq ↦ h0_not (heq ▸ hy),
      sub_pos.2 (lt_of_le_of_ne hmem.2 fun heq ↦ hF_not (heq ▸ hy))⟩
  have hw_lip : ∀ y ∈ closure (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar),
      (∀ᶠ p in 𝓝 (kBar, y), rckReward u F p ≠ ⊥ ∧ rckReward u F p ≠ ⊤) ∧
        IsLocallyLipschitzAt (fun p ↦ (rckReward u F p).toReal) (kBar, y) := fun y hy ↦ by
    rw [hG_cl_eq] at hy
    refine ⟨?_, isLocallyLipschitzAt_of_locallyLipschitzOn hintT_open hwReal_lip (hy_intT y hy)⟩
    filter_upwards [hintT_open.mem_nhds (hy_intT y hy)] with p hp
    exact ⟨hu_pos _ hp.2.2, hu_top _ (le_of_lt hp.2.2)⟩
  obtain ⟨hV_lip, hdir, hsub⟩ := clarke_envelope_weakStarClosure_convexHull hδ₀ hw_ne_top hV_fin_pos
    hW'_sub hW'_open hxBar_W' isCompact_Icc
    (fun x hx x' hx' ↦ by
      obtain ⟨⟨y, hy⟩, hsub'⟩ := hinter_all x hx x' hx'; exact ⟨y, hy, hsub' hy⟩)
    hw_lip (fun y hy ↦ by rw [hG_cl_eq] at hy; exact hreg y hy.1)
    (fun y hy ↦ by rw [hG_cl_eq] at hy; exact (hy_intT y hy).2.1) hG_uhc
  refine ⟨hV_lip, fun v ↦ ?_, ?_⟩
  · obtain ⟨yBar, hyBar, hle⟩ := hdir v; rw [hG_cl_eq] at hyBar; exact ⟨yBar, hyBar, hle⟩
  · simpa only [hG_cl_eq] using hsub

end NonconvexRCKCore

/-! ### Clarke Envelope Theorems for RCK Models with Government Expenditure -/

section GovernmentRCKEnvelope

/-- **Non-convex, non-smooth Clarke envelope theorem (`sagara2.tex` Section 3.3, lines 521–524)**:
when `u(0) = -∞`, `u` is concave on `ℝ_+`, `F` is locally Lipschitz on `ℝ_{++}` (without convexity
of `F` or `C¹` smoothness of `u` or `F`), and `w(k, k') = u(F(k) - k')` is Clarke regular on
`{k̄} × G(k̄)`, `V̄` is locally Lipschitz at `k̄` and satisfies the Clarke envelope inclusions. -/
theorem rck_gov_expenditure_clarke_envelope_without_convexity
    {δ : ℝ} {u : ℝ → EReal} {F : ℝ → ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_strictMono : StrictMonoOn u (Set.Ici 0))
    (hu_conc : ∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 → (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂))
    (hu0 : u 0 = ⊥)
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0) (hF_lip : LocallyLipschitzOn (Set.Ioi 0) F)
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1)
    (hF_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k)
    {kBar : ℝ} (hkBar : 0 < kBar)
    (hreg : ∀ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
      IsClarkeRegularAt (fun p ↦ (rckReward u F p).toReal) (kBar, k')) :
    IsLocallyLipschitzAt (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar ∧
      (∀ v : ℝ, ∃ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
        clarkeDirDeriv (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar v ≤
          partialClarkeDirDerivX (fun p ↦ (rckReward u F p).toReal) kBar k' v) ∧
      clarkeSubdiff (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar ⊆
        weakStarClosure (convexHull ℝ
          (⋃ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
            partialClarkeSubdiffX (fun p ↦ (rckReward u F p).toReal) kBar k')) := by
  have hu_pos : ∀ c > 0, u c ≠ ⊥ := fun c hc ↦
    ne_bot_of_gt (bot_le.trans_lt (hu_strictMono Set.self_mem_Ici (Set.mem_Ici.2 hc.le) hc))
  have hV_fin := rck_valueFunction_finite_of_gt_on_Ioc hδ₀ hδ₁ hu_top hu_strictMono.monotoneOn
    hu_pos hF_mono hF_zero hF_limsup hF_gt hkBar
  exact rck_clarke_envelope_of_interior_policyCorr hδ₀ hδ₁ hu_top hu_cont hu_strictMono hu_conc
    hF_cont hF_mono hF_zero hF_lip hF_limsup hF_gt hkBar
    (rck_zero_notMem_policyCorr_of_bot hδ₀ hu_top hu0 hF_zero hkBar.le hV_fin.1 hV_fin.2)
    (rck_prod_notMem_policyCorr_of_bot hδ₀ hu_top hu0 hkBar.le hV_fin.1 hV_fin.2) hreg

/-- **Non-convex Clarke envelope theorem for RCK models with production and government
expenditure**: for gross output `F(k) = f(k) + (1 - d) * k - g(k)` with `f` and `g` locally
Lipschitz on `(0, ∞)` (without requiring concavity of `F` or `C¹` smoothness), `F` is locally
Lipschitz on `(0, ∞)` and the value function `V̄` satisfies the Clarke envelope bounds at every
`k̄ > 0`. -/
theorem rck_gov_expenditure_of_f_g_clarke_envelope
    {δ : ℝ} {u : ℝ → EReal} (f g : ℝ → ℝ) (d : ℝ)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_strictMono : StrictMonoOn u (Set.Ici 0))
    (hu_conc : ∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 →
        (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂))
    (hu0 : u 0 = ⊥)
    (hf_lip : LocallyLipschitzOn (Set.Ioi 0) f)
    (hg_lip : LocallyLipschitzOn (Set.Ioi 0) g)
    (hF_cont : ContinuousOn (rckProductionWithGov f g d) (Set.Ici 0))
    (hF_mono : MonotoneOn (rckProductionWithGov f g d) (Set.Ici 0))
    (hF_zero : rckProductionWithGov f g d 0 = 0)
    (hF_limsup :
      Filter.limsup (fun k : ℝ ↦ ((rckProductionWithGov f g d k / k : ℝ) : EReal)) atTop < 1)
    (hF_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < rckProductionWithGov f g d k)
    {kBar : ℝ} (hkBar : 0 < kBar)
    (hreg : ∀ k' ∈ policyCorr rckStateSet (rckCorr (rckProductionWithGov f g d)) δ
        (rckReward u (rckProductionWithGov f g d)) kBar,
      IsClarkeRegularAt
        (fun p ↦ (rckReward u (rckProductionWithGov f g d) p).toReal) (kBar, k')) :
    IsLocallyLipschitzAt
        (valueFunctionReal rckStateSet (rckCorr (rckProductionWithGov f g d)) δ
          (rckReward u (rckProductionWithGov f g d))) kBar ∧
      (∀ v : ℝ, ∃ k' ∈ policyCorr rckStateSet (rckCorr (rckProductionWithGov f g d)) δ
          (rckReward u (rckProductionWithGov f g d)) kBar,
        clarkeDirDeriv
          (valueFunctionReal rckStateSet (rckCorr (rckProductionWithGov f g d)) δ
            (rckReward u (rckProductionWithGov f g d))) kBar v ≤
          partialClarkeDirDerivX
            (fun p ↦ (rckReward u (rckProductionWithGov f g d) p).toReal) kBar k' v) ∧
      clarkeSubdiff
          (valueFunctionReal rckStateSet (rckCorr (rckProductionWithGov f g d)) δ
            (rckReward u (rckProductionWithGov f g d))) kBar ⊆
        weakStarClosure (convexHull ℝ
          (⋃ k' ∈ policyCorr rckStateSet (rckCorr (rckProductionWithGov f g d)) δ
              (rckReward u (rckProductionWithGov f g d)) kBar,
            partialClarkeSubdiffX
              (fun p ↦ (rckReward u (rckProductionWithGov f g d) p).toReal) kBar k')) := by
  have hlin_lip : LocallyLipschitzOn (Set.Ioi 0) (fun k : ℝ ↦ (1 - d) * k) :=
    ((1 - d) • ContinuousLinearMap.id ℝ ℝ).lipschitzWith.locallyLipschitz.locallyLipschitzOn
  have hF_lip : LocallyLipschitzOn (Set.Ioi 0) (rckProductionWithGov f g d) :=
    (hf_lip.add hlin_lip).sub hg_lip
  exact rck_gov_expenditure_clarke_envelope_without_convexity hδ₀ hδ₁ hu_top hu_cont
    hu_strictMono hu_conc hu0 hF_cont hF_mono hF_zero hF_lip hF_limsup hF_gt hkBar hreg

private lemma rck_zero_notMem_policyCorr_of_nonsmooth_inada_nonconvex
    {δ : ℝ} {u : ℝ → EReal} {F : ℝ → ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_bot : u 0 ≠ ⊥) (hu_mono : MonotoneOn u (Set.Ici 0))
    (hu_conc : ConcaveOn ℝ (Set.Ici 0) (fun c ↦ (u c).toReal))
    (hu_inada : Tendsto (fun c : ℝ ↦ derivWithin (fun x ↦ (u x).toReal) (Set.Ioi c) c)
      (𝓝[>] 0) atTop)
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0)) (hF_zero : F 0 = 0)
    (hF_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k) {kBar : ℝ} (hkBar : 0 < kBar) :
    (0 : ℝ) ∉ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar := by
  let uReal : ℝ → ℝ := fun c ↦ (u c).toReal
  have hu_fin : ∀ c ≥ 0, u c ≠ ⊥ ∧ u c ≠ ⊤ := fun c hc ↦
    ⟨ne_bot_of_le_ne_bot hu_bot (hu_mono Set.self_mem_Ici (Set.mem_Ici.2 hc) hc), hu_top c hc⟩
  obtain ⟨εStar, hεStar, hgt⟩ := hF_gt
  have hFkBar_pos : 0 < F kBar :=
    ((lt_min hεStar hkBar).trans (hgt _ ⟨lt_min hεStar hkBar, min_le_left _ _⟩)).trans_le
      (hF_mono (lt_min hεStar hkBar).le hkBar.le (min_le_right _ _))
  have hF_nhdsGT : Tendsto F (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨(by
      simpa [hF_zero] using (hF_cont 0 Set.self_mem_Ici).tendsto :
      Tendsto F (𝓝[≥] 0) (𝓝 0)).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self),
    Filter.mem_of_superset (Ioo_mem_nhdsGT hεStar)
      fun ε ⟨hε₀, hε₁⟩ ↦ hε₀.trans (hgt ε ⟨hε₀, hε₁.le⟩)⟩
  let M : ℝ := derivWithin uReal (Set.Ioi (F kBar / 2)) (F kBar / 2) / δ
  obtain ⟨ε, hε_gt, hε_pos, hε_lt⟩ := (((hu_inada.comp hF_nhdsGT).eventually
    (eventually_gt_atTop (max M 0))).and
    (Ioo_mem_nhdsGT (lt_min hεStar (half_pos hFkBar_pos)))).exists
  have hFε_gt : ε < F ε := hgt ε ⟨hε_pos, (hε_lt.trans_le (min_le_left _ _)).le⟩
  have hFε_pos : 0 < F ε := hε_pos.trans hFε_gt
  have hc_pos : 0 < F kBar - ε := by linarith [hε_lt.trans_le (min_le_right _ _)]
  have hderiv_gt : derivWithin uReal (Set.Ioi (F kBar / 2)) (F kBar / 2) <
      δ * derivWithin uReal (Set.Ioi (F ε)) (F ε) := by
    have hM : M < derivWithin uReal (Set.Ioi (F ε)) (F ε) := lt_of_le_of_lt (le_max_left M 0) hε_gt
    dsimp only [M] at hM; rwa [div_lt_iff₀ hδ₀, mul_comm] at hM
  have hderiv_anti : derivWithin uReal (Set.Ioi (F kBar - ε)) (F kBar - ε) ≤
      derivWithin uReal (Set.Ioi (F kBar / 2)) (F kBar / 2) := by
    simpa [derivWithin.neg] using hu_conc.neg.monotoneOn_rightDeriv
      (by rw [interior_Ici]; exact half_pos hFkBar_pos) (by rw [interior_Ici]; exact hc_pos)
      (by linarith [hε_lt.trans_le (min_le_right _ _)])
  have hleft : uReal (F kBar) - uReal (F kBar - ε) ≤
      derivWithin uReal (Set.Ioi (F kBar - ε)) (F kBar - ε) * ε := by
    have hdiff_r : DifferentiableWithinAt ℝ uReal (Set.Ioi (F kBar - ε)) (F kBar - ε) := by
      simpa using (hu_conc.neg.differentiableWithinAt_Ioi_of_mem_interior
        (by rw [interior_Ici]; exact hc_pos)).neg
    have hs := hu_conc.slope_le_rightDeriv (Set.mem_Ici.2 hc_pos.le)
      (Set.mem_Ici.2 hFkBar_pos.le) (by linarith) hdiff_r
    rwa [slope_def_field, show F kBar - (F kBar - ε) = ε by ring, div_le_iff₀ hε_pos] at hs
  have hright : derivWithin uReal (Set.Ioi (F ε)) (F ε) * F ε ≤ uReal (F ε) - uReal 0 := by
    have hdiff_l : DifferentiableWithinAt ℝ uReal (Set.Iio (F ε)) (F ε) := by
      simpa using (hu_conc.neg.differentiableWithinAt_Iio_of_mem_interior
        (by rw [interior_Ici]; exact hFε_pos)).neg
    have hs := hu_conc.leftDeriv_le_slope Set.self_mem_Ici
      (Set.mem_Ici.2 hFε_pos.le) hFε_pos hdiff_l
    have hlr : derivWithin uReal (Set.Ioi (F ε)) (F ε) ≤
      derivWithin uReal (Set.Iio (F ε)) (F ε) := by
      simpa [derivWithin.neg] using hu_conc.neg.leftDeriv_le_rightDeriv_of_mem_interior
        (by rw [interior_Ici]; exact hFε_pos)
    have hle := hlr.trans hs; rwa [slope_def_field, sub_zero, le_div_iff₀ hFε_pos] at hle
  have hstrict : uReal (F kBar) - uReal (F kBar - ε) < δ * (uReal (F ε) - uReal 0) := by
    have h1 := mul_le_mul_of_nonneg_right hderiv_anti hε_pos.le
    have h2 := mul_lt_mul_of_pos_right hderiv_gt hε_pos
    have h3 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hFε_gt.le (lt_of_le_of_lt (le_max_right M 0) hε_gt).le) hδ₀.le
    have h4 := mul_le_mul_of_nonneg_left hright hδ₀.le
    dsimp only [Function.comp_def] at h3; dsimp only [uReal] at h1 h2 h4; linarith
  let V := valueFunction rckStateSet (rckCorr F) δ (rckReward u F)
  have hV0 : V 0 = ((uReal 0 / (1 - δ) : ℝ) : EReal) := by
    let z0 : ℕ → ℝ := fun _ ↦ 0
    have huniq : ∀ π ∈ feasiblePaths rckStateSet (rckCorr F) 0, π = z0 := fun π hπ ↦ by
      ext t; induction t with | zero => exact hπ.1 | succ t ih =>
        have hstep := ((mem_feasiblePaths_rck_iff le_rfl).1 hπ).2 t
        have hzt : π t = 0 := ih; rw [hzt, hF_zero] at hstep; exact le_antisymm hstep.2 hstep.1
    have hc : ∀ _ : ℕ, rckReward u F (0, 0) = ((uReal 0 : ℝ) : EReal) := fun _ ↦ by
      simp [rckReward_apply, hF_zero, uReal, EReal.coe_toReal (hu_top 0 le_rfl) hu_bot]
    have hz0_U : discountedUtility δ (rckReward u F) z0 = ((uReal 0 / (1 - δ) : ℝ) : EReal) :=
      le_antisymm (discountedUtility_le_of_le_const hδ₀.le hδ₁ fun t ↦ (hc t).le)
        (le_discountedUtility_of_ge_const hδ₀.le hδ₁ fun t ↦ (hc t).ge)
    exact le_antisymm (iSup₂_le fun π hπ ↦ by rw [huniq π hπ, hz0_U])
      (hz0_U ▸ discountedUtility_le_valueFunction
        ((mem_feasiblePaths_rck_iff le_rfl).2 ⟨rfl, fun _ ↦ by simp [z0, hF_zero]⟩))
  have hVε_ge : u (F ε) + ((δ : ℝ) : EReal) * V 0 ≤ V ε := by
    simpa [V, bellmanObj_apply, rckReward_apply] using le_valueFunction_bellman (W := rckStateSet)
      (Γ := rckCorr F) (δ := δ) (w := rckReward u F) (x := ε) (y := 0) hδ₀
      (by rw [closure_rckStateSet]; exact hε_pos.le) ⟨le_rfl, hFε_pos.le⟩
      (by simp only [rckReward_apply, sub_zero]; exact hu_top _ hFε_pos.le)
  intro h0_mem; have hmax := (mem_policyCorr_iff.1 h0_mem).2 ε ⟨hε_pos.le, by linarith⟩
  have hstep1 : rckReward u F (kBar, 0) + ((δ : ℝ) : EReal) * V 0 <
      rckReward u F (kBar, ε) + ((δ : ℝ) : EReal) * (u (F ε) + ((δ : ℝ) : EReal) * V 0) := by
    simp only [rckReward_apply, sub_zero, hV0]
    rw [← EReal.coe_toReal (hu_fin _ hFkBar_pos.le).2 (hu_fin _ hFkBar_pos.le).1,
      ← EReal.coe_toReal (hu_fin _ hc_pos.le).2 (hu_fin _ hc_pos.le).1,
      ← EReal.coe_toReal (hu_fin _ hFε_pos.le).2 (hu_fin _ hFε_pos.le).1]; norm_cast
    change uReal (F kBar) + δ * (uReal 0 / (1 - δ)) <
      uReal (F kBar - ε) + δ * (uReal (F ε) + δ * (uReal 0 / (1 - δ)))
    have hgeom : δ * (uReal 0 / (1 - δ)) = δ * uReal 0 + δ * (δ * (uReal 0 / (1 - δ))) := by
      field_simp [sub_ne_zero.2 hδ₁.ne']; ring
    linarith
  exact not_lt_of_ge hmax (hstep1.trans_le (add_le_add_right
    (mul_le_mul_of_nonneg_left hVε_ge (EReal.coe_nonneg.2 hδ₀.le)) _))

/-- **Nonsmooth Inada finite-at-zero Clarke envelope theorem (`sagara2.tex` Section 3.3,
lines 519–524)**: proves the Clarke envelope conclusions without convexity of `F` and without
`C¹` smoothness of either `u` or `F`, assuming `u 0 ≠ ⊥`, concave `u` satisfying the nonsmooth
right-derivative Inada condition `u'_+(c) → +∞` as `c → 0⁺`, `LocallyLipschitzOn (Set.Ioi 0) F`,
and Clarke regularity of `w(k, k') = u(F(k) - k')` on `{k̄} × G(k̄)`. -/
theorem rck_gov_expenditure_clarke_envelope_of_nonsmooth_inada
    {δ : ℝ} {u : ℝ → EReal} {F : ℝ → ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_strictMono : StrictMonoOn u (Set.Ici 0))
    (hu_conc : ∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 → (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂))
    (hu0 : u 0 ≠ ⊥)
    (hu_inada : Tendsto (fun c : ℝ ↦ derivWithin (fun x ↦ (u x).toReal) (Set.Ioi c) c)
      (𝓝[>] 0) atTop)
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0) (hF_lip : LocallyLipschitzOn (Set.Ioi 0) F)
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1)
    (hF_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k)
    {kBar : ℝ} (hkBar : 0 < kBar)
    (hreg : ∀ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
      IsClarkeRegularAt (fun p ↦ (rckReward u F p).toReal) (kBar, k')) :
    IsLocallyLipschitzAt (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar ∧
      (∀ v : ℝ, ∃ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
        clarkeDirDeriv (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar v ≤
          partialClarkeDirDerivX (fun p ↦ (rckReward u F p).toReal) kBar k' v) ∧
      clarkeSubdiff (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar ⊆
        weakStarClosure (convexHull ℝ
          (⋃ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
            partialClarkeSubdiffX (fun p ↦ (rckReward u F p).toReal) kBar k')) := by
  have hu_pos : ∀ c > 0, u c ≠ ⊥ := fun c hc ↦
    ne_bot_of_gt (bot_le.trans_lt (hu_strictMono Set.self_mem_Ici (Set.mem_Ici.2 hc.le) hc))
  have huReal_conc := concaveOn_toReal_of_ereal_concave hu_top hu0 hu_strictMono.monotoneOn hu_conc
  have hV_fin := fun k (hk : 0 < k) ↦ rck_valueFunction_finite_of_gt_on_Ioc hδ₀ hδ₁ hu_top
    hu_strictMono.monotoneOn hu_pos hF_mono hF_zero hF_limsup hF_gt hk
  exact rck_clarke_envelope_of_interior_policyCorr hδ₀ hδ₁ hu_top hu_cont hu_strictMono hu_conc
    hF_cont hF_mono hF_zero hF_lip hF_limsup hF_gt hkBar
    (rck_zero_notMem_policyCorr_of_nonsmooth_inada_nonconvex hδ₀ hδ₁ hu_top hu0
      hu_strictMono.monotoneOn huReal_conc hu_inada hF_cont hF_mono hF_zero hF_gt hkBar)
    (rck_prod_notMem_policyCorr_of_inada_of_locallyLipschitzOn hδ₀ hδ₁ hu_top hu_cont hu0
      hu_strictMono hu_conc hu_inada hF_cont hF_mono hF_zero hF_lip hF_limsup hF_gt hV_fin hkBar)
    hreg

/-- **Inada finite-at-zero Clarke envelope theorem for non-convex RCK models**: companion when
`u(0) > -∞` and `u` is `C¹` on `(0, ∞)` with `u'(c) → +∞` as `c → 0⁺`, without convexity of `F`
or extra regularity assumptions on `V̄`. -/
theorem rck_gov_expenditure_clarke_envelope_of_inada
    {δ : ℝ} {u : ℝ → EReal} {F : ℝ → ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_strictMono : StrictMonoOn u (Set.Ici 0))
    (hu_conc : ∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 → (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂))
    (hu0 : u 0 ≠ ⊥)
    (hu_c1 : ContDiffOn ℝ 1 (fun c ↦ (u c).toReal) (Set.Ioi 0))
    (hu_inada : Tendsto (deriv (fun c ↦ (u c).toReal)) (𝓝[>] 0) atTop)
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0) (hF_lip : LocallyLipschitzOn (Set.Ioi 0) F)
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1)
    (hF_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k)
    {kBar : ℝ} (hkBar : 0 < kBar)
    (hreg : ∀ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
      IsClarkeRegularAt (fun p ↦ (rckReward u F p).toReal) (kBar, k')) :
    IsLocallyLipschitzAt (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar ∧
      (∀ v : ℝ, ∃ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
        clarkeDirDeriv (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar v ≤
          partialClarkeDirDerivX (fun p ↦ (rckReward u F p).toReal) kBar k' v) ∧
      clarkeSubdiff (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar ⊆
        weakStarClosure (convexHull ℝ
          (⋃ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
            partialClarkeSubdiffX (fun p ↦ (rckReward u F p).toReal) kBar k')) := by
  have hu_inada_within :
      Tendsto (fun c : ℝ ↦ derivWithin (fun x ↦ (u x).toReal) (Set.Ioi c) c) (𝓝[>] 0) atTop := by
    refine hu_inada.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with c hc
    have hdiff : DifferentiableAt ℝ (fun x ↦ (u x).toReal) c :=
      ((hu_c1.differentiableOn one_ne_zero) c hc).differentiableAt (isOpen_Ioi.mem_nhds hc)
    exact (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi c)).symm
  exact rck_gov_expenditure_clarke_envelope_of_nonsmooth_inada hδ₀ hδ₁ hu_top hu_cont
    hu_strictMono hu_conc hu0 hu_inada_within hF_cont hF_mono hF_zero hF_lip hF_limsup hF_gt
    hkBar hreg

private lemma rck_reward_isClarkeRegularAt_of_c1 {u : ℝ → EReal} {F : ℝ → ℝ}
    (hu_c1 : ContDiffOn ℝ 1 (fun c ↦ (u c).toReal) (Set.Ioi 0))
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_c1 : ContDiffOn ℝ 1 F (Set.Ioi 0))
    {q : ℝ × ℝ} (hq : q ∈ rckInteriorDomain F) :
    IsClarkeRegularAt (fun p ↦ (rckReward u F p).toReal) q := by
  let uReal : ℝ → ℝ := fun c ↦ (u c).toReal
  have hu_diff := hu_c1.differentiableOn one_ne_zero
  have hu_fderiv_cont := hu_c1.continuousOn_fderiv_of_isOpen isOpen_Ioi le_rfl
  have hF_diff := hF_c1.differentiableOn one_ne_zero
  have hF_fderiv_cont := hF_c1.continuousOn_fderiv_of_isOpen isOpen_Ioi le_rfl
  have hintT_open := isOpen_rckInteriorDomain hF_cont
  let D_G : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦
    (fderiv ℝ uReal (F p.1 - p.2)).comp
      ((fderiv ℝ F p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) - ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hfderiv_w : ∀ p ∈ rckInteriorDomain F,
      HasFDerivAt (fun x : ℝ × ℝ ↦ uReal (F x.1 - x.2)) (D_G p) p := fun p hp ↦ by
    have hu_at : HasFDerivAt uReal (fderiv ℝ uReal (F p.1 - p.2)) (F p.1 - p.2) :=
      ((hu_diff (F p.1 - p.2) hp.2.2).differentiableAt (isOpen_Ioi.mem_nhds hp.2.2)).hasFDerivAt
    have hF_at : HasFDerivAt F (fderiv ℝ F p.1) p.1 :=
      ((hF_diff p.1 hp.1).differentiableAt (isOpen_Ioi.mem_nhds hp.1)).hasFDerivAt
    exact hu_at.comp p ((hF_at.comp p (hasFDerivAt_fst (𝕜 := ℝ))).sub (hasFDerivAt_snd (𝕜 := ℝ)))
  have hDG_cont : ContinuousOn D_G (rckInteriorDomain F) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ uReal (F p.1 - p.2))
        (rckInteriorDomain F) :=
      hu_fderiv_cont.comp ((hF_cont.comp continuous_fst.continuousOn
        fun _ (hp : _ ∈ rckInteriorDomain F) ↦ le_of_lt hp.1).sub
        continuous_snd.continuousOn) fun _ (hp : _ ∈ rckInteriorDomain F) ↦ hp.2.2
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦
        (fderiv ℝ F p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) - ContinuousLinearMap.snd ℝ ℝ ℝ)
        (rckInteriorDomain F) :=
      ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℝ ℝ).continuous₂.comp_continuousOn
        ((hF_fderiv_cont.comp continuous_fst.continuousOn
          fun _ (hp : _ ∈ rckInteriorDomain F) ↦ hp.1).prodMk continuousOn_const)).sub
        continuousOn_const
    exact (ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℝ ℝ).continuous₂.comp_continuousOn (h1.prodMk h2)
  exact (hasFDerivAt_and_hasStrongDerivAt_of_continuousWithinAt_gateauxDeriv hintT_open hq
    (fun p hp ↦ hasGateauxDerivAt_of_hasFDerivAt (hfderiv_w p hp))
      (hDG_cont q hq)).2.isClarkeRegularAt

/-- **Smooth (`C¹`) corollary for non-convex RCK models with a government expenditure rule**:
deduces local Lipschitzness of `F` and Clarke regularity of `w` from `ContDiffOn ℝ 1` on `(0, ∞)`
via `contDiffOn_one_and_locallyLipschitzOn_of_hasFDerivAt_continuousOn` and Proposition 6. -/
theorem rck_gov_expenditure_clarke_envelope_smooth
    {δ : ℝ} {u : ℝ → EReal} {F : ℝ → ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_strictMono : StrictMonoOn u (Set.Ici 0))
    (hu_conc : ∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 → (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂))
    (hu0 : u 0 = ⊥)
    (hu_c1 : ContDiffOn ℝ 1 (fun c ↦ (u c).toReal) (Set.Ioi 0))
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0) (hF_c1 : ContDiffOn ℝ 1 F (Set.Ioi 0))
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1)
    (hF_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k)
    {kBar : ℝ} (hkBar : 0 < kBar) :
    IsLocallyLipschitzAt (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar ∧
      (∀ v : ℝ, ∃ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
        clarkeDirDeriv (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar v ≤
          partialClarkeDirDerivX (fun p ↦ (rckReward u F p).toReal) kBar k' v) ∧
      clarkeSubdiff (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar ⊆
        weakStarClosure (convexHull ℝ
          (⋃ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
            partialClarkeSubdiffX (fun p ↦ (rckReward u F p).toReal) kBar k')) := by
  have hF_diff := hF_c1.differentiableOn one_ne_zero
  have hF_fderiv_cont := hF_c1.continuousOn_fderiv_of_isOpen isOpen_Ioi le_rfl
  have hF_lip : LocallyLipschitzOn (Set.Ioi 0) F :=
    (contDiffOn_one_and_locallyLipschitzOn_of_hasFDerivAt_continuousOn isOpen_Ioi
      (fun k hk ↦ ((hF_diff k hk).differentiableAt (isOpen_Ioi.mem_nhds hk)).hasFDerivAt)
      hF_fderiv_cont).2
  have hu_pos : ∀ c > 0, u c ≠ ⊥ := fun c hc ↦
    ne_bot_of_gt (bot_le.trans_lt (hu_strictMono Set.self_mem_Ici (Set.mem_Ici.2 hc.le) hc))
  have hV_fin := rck_valueFunction_finite_of_gt_on_Ioc hδ₀ hδ₁ hu_top hu_strictMono.monotoneOn
    hu_pos hF_mono hF_zero hF_limsup hF_gt hkBar
  have h0_not := rck_zero_notMem_policyCorr_of_bot hδ₀ hu_top hu0 hF_zero hkBar.le hV_fin.1 hV_fin.2
  have hF_not := rck_prod_notMem_policyCorr_of_bot hδ₀ hu_top hu0 hkBar.le hV_fin.1 hV_fin.2
  refine rck_gov_expenditure_clarke_envelope_without_convexity hδ₀ hδ₁ hu_top hu_cont
    hu_strictMono hu_conc hu0 hF_cont hF_mono hF_zero hF_lip hF_limsup hF_gt hkBar
    fun k' hk' ↦ ?_
  have hmem := policyCorr_subset rckStateSet (rckCorr F) δ (rckReward u F) kBar hk'
  have hk'_intT : (kBar, k') ∈ rckInteriorDomain F :=
    ⟨hkBar, lt_of_le_of_ne hmem.1 fun heq ↦ h0_not (heq ▸ hk'),
      sub_pos.2 (lt_of_le_of_ne hmem.2 fun heq ↦ hF_not (heq ▸ hk'))⟩
  exact rck_reward_isClarkeRegularAt_of_c1 hu_c1 hF_cont hF_c1 hk'_intT

end GovernmentRCKEnvelope

/-! ### Non-Convex RCK Witnesses with Smooth Government Expenditure Rule -/

section NonconvexRCKWitness

private lemma gov_nonconvex_F_spec :
    let f := cobbDouglas (1 / 2)
    let g : ℝ → ℝ := fun k ↦ (1 / 8) * (1 - Real.cos (2 * k))
    let F := rckProductionWithGov f g (1 / 2)
    ContinuousOn F (Set.Ici 0) ∧ MonotoneOn F (Set.Ici 0) ∧ F 0 = 0 ∧
      ContDiffOn ℝ 1 F (Set.Ioi 0) ∧ LocallyLipschitzOn (Set.Ioi 0) F ∧
      Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1 ∧
      (∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k) ∧
      ¬ Convex ℝ (correspondenceGraph (closure rckStateSet) (rckCorr F)) := by
  intro f g F
  obtain ⟨hF₀_cont, _, hF₀_zero, _, hF₀_limsup, _, _⟩ :=
    cobbDouglas_rckProduction_prop7_hypotheses (a := 1 / 2) (d := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hg_cont : Continuous g := continuous_const.mul
    (continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hF_cont : ContinuousOn F (Set.Ici 0) := by
    have heq : F = fun k ↦ rckProduction f (1 / 2) k - g k :=
      funext (rckProductionWithGov_eq_rckProduction_sub f g (1 / 2))
    rw [heq]; exact hF₀_cont.sub hg_cont.continuousOn
  have hF_zero : F 0 = 0 := by
    dsimp only [F]; rw [rckProductionWithGov_eq_rckProduction_sub, hF₀_zero]; simp [g]
  have hF_deriv : ∀ k > (0 : ℝ), HasDerivAt F
      ((1 / 2 : ℝ) * k ^ ((1 / 2 : ℝ) - 1) + 1 / 2 - (1 / 4 : ℝ) * Real.sin (2 * k)) k := by
    intro k hk
    have hf_d : HasDerivAt f ((1 / 2 : ℝ) * k ^ ((1 / 2 : ℝ) - 1)) k := by
      rw [show f = fun x : ℝ ↦ x ^ (1 / 2 : ℝ) from funext (cobbDouglas_apply (1 / 2))]
      exact Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (.inl (ne_of_gt hk))
    have hlin_d : HasDerivAt (fun x : ℝ ↦ (1 - (1 / 2 : ℝ)) * x) (1 / 2) k := by
      have hd := (hasDerivAt_id k).const_mul (1 - (1 / 2 : ℝ))
      rw [show (1 - (1 / 2 : ℝ)) * 1 = 1 / 2 by norm_num] at hd; exact hd
    have hg_d : HasDerivAt g ((1 / 4 : ℝ) * Real.sin (2 * k)) k := by
      have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * x)) (-Real.sin (2 * k) * 2) k :=
        (Real.hasDerivAt_cos (2 * k)).comp k (by simpa using (hasDerivAt_id k).const_mul (2 : ℝ))
      convert ((hasDerivAt_const k (1 : ℝ)).sub hcos).const_mul (1 / 8 : ℝ) using 1; ring
    exact (hf_d.add hlin_d).sub hg_d
  have hF_reg : ContDiffOn ℝ 1 F (Set.Ioi 0) ∧ LocallyLipschitzOn (Set.Ioi 0) F := by
    let F' : ℝ → ℝ →L[ℝ] ℝ := fun k ↦
      ((1 / 2 : ℝ) * k ^ ((1 / 2 : ℝ) - 1) + 1 / 2 - (1 / 4 : ℝ) * Real.sin (2 * k)) •
        ContinuousLinearMap.id ℝ ℝ
    have hcont_val : ContinuousOn (fun k : ℝ ↦
        (1 / 2 : ℝ) * k ^ ((1 / 2 : ℝ) - 1) + 1 / 2 - (1 / 4 : ℝ) * Real.sin (2 * k))
        (Set.Ioi 0) :=
      ((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
        fun _ (hx : _ ∈ Set.Ioi (0 : ℝ)) ↦ Or.inl (ne_of_gt hx))).add continuousOn_const).sub
        (continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.mul continuous_id))).continuousOn
    exact contDiffOn_one_and_locallyLipschitzOn_of_hasFDerivAt_continuousOn (f' := F')
      isOpen_Ioi (fun k hk ↦ by convert (hF_deriv k hk).hasFDerivAt using 1; ext; simp [F'])
      (hcont_val.smul continuousOn_const)
  have hF_mono : MonotoneOn F (Set.Ici 0) :=
    (strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) hF_cont fun k hk ↦ by
      rw [interior_Ici] at hk; rw [(hF_deriv k hk).deriv]
      linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
        (Real.rpow_pos_of_pos hk ((1 / 2 : ℝ) - 1)), Real.sin_le_one (2 * k)]).monotoneOn
  have hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1 := by
    refine (Filter.limsup_le_limsup ?_).trans_lt hF₀_limsup
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    dsimp only [F]; rw [EReal.coe_le_coe_iff, rckProductionWithGov_eq_rckProduction_sub]
    have hg_nn : 0 ≤ g k := mul_nonneg (by norm_num) (sub_nonneg.2 (Real.cos_le_one (2 * k)))
    exact div_le_div_of_nonneg_right (by linarith) hk.le
  have hF_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k := by
    refine ⟨1 / 4, by norm_num, fun k ⟨hk₀, hk_le⟩ ↦ ?_⟩
    have hg_le : g k ≤ (1 / 4 : ℝ) * k := by
      have hdist := Real.lipschitzWith_cos.dist_le_mul 0 (2 * k)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.cos_zero, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg (by linarith : 0 ≤ 2 * k)] at hdist
      have hcos_lip : 1 - Real.cos (2 * k) ≤ 2 * k := (le_abs_self _).trans hdist
      dsimp only [g]; linarith
    have hk_lt_sqrt : k < k ^ (1 / 2 : ℝ) := by
      calc k = (k ^ 2) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast k 2, ← Real.rpow_mul hk₀.le]; norm_num
        _ < k ^ (1 / 2 : ℝ) := Real.rpow_lt_rpow (sq_nonneg k) (by nlinarith) (by norm_num)
    dsimp only [F, f]; simp only [rckProductionWithGov_apply, cobbDouglas_apply]; linarith
  have hnot_conv : ¬ Convex ℝ (correspondenceGraph (closure rckStateSet) (rckCorr F)) := by
    intro hconv; have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have hpi_lt : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
    have hgraph_mem : ∀ {k : ℝ}, 0 ≤ k →
        (k, F k) ∈ correspondenceGraph (closure rckStateSet) (rckCorr F) := fun {k} hk ↦ by
      rw [mem_correspondenceGraph_iff, closure_rckStateSet, mem_rckCorr_iff]
      exact ⟨hk, by rw [← hF_zero]; exact hF_mono Set.self_mem_Ici hk hk, le_rfl⟩
    have hmid := hconv (hgraph_mem (by linarith : 0 ≤ Real.pi / 4))
      (hgraph_mem (by linarith : 0 ≤ 3 * Real.pi / 4))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [mem_correspondenceGraph_iff, mem_rckCorr_iff] at hmid
    have hmid_eq : ((1 / 2 : ℝ) • (Real.pi / 4, F (Real.pi / 4)) +
        (1 / 2 : ℝ) • (3 * Real.pi / 4, F (3 * Real.pi / 4))) =
        (Real.pi / 2, (F (Real.pi / 4) + F (3 * Real.pi / 4)) / 2) := by ext <;> simp <;> ring
    rw [hmid_eq] at hmid
    have hle_mid : (F (Real.pi / 4) + F (3 * Real.pi / 4)) / 2 ≤ F (Real.pi / 2) := hmid.2.2
    have hF1 : F (Real.pi / 4) = (Real.pi / 4) ^ (1 / 2 : ℝ) + Real.pi / 8 - 1 / 8 := by
      dsimp only [F, f]; simp only [rckProductionWithGov_apply, cobbDouglas_apply, g,
        show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]; ring
    have hF2 : F (3 * Real.pi / 4) = (3 * Real.pi / 4) ^ (1 / 2 : ℝ) + 3 * Real.pi / 8 - 1 / 8 := by
      have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
        rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
          Real.cos_pi_div_two, neg_zero]
      dsimp only [F, f]; simp only [rckProductionWithGov_apply, cobbDouglas_apply, g,
        show 2 * (3 * Real.pi / 4) = 3 * Real.pi / 2 by ring, hcos3]; ring
    have hFm : F (Real.pi / 2) = (Real.pi / 2) ^ (1 / 2 : ℝ) + Real.pi / 4 - 1 / 4 := by
      dsimp only [F, f]; simp only [rckProductionWithGov_apply, cobbDouglas_apply, g,
        show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]; ring
    have hpow_gt : ∀ a b : ℝ, 0 ≤ a → a ^ 2 < b → a < b ^ (1 / 2 : ℝ) := fun a b ha hab ↦ by
      calc a = (a ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
        _ < b ^ (1 / 2 : ℝ) := Real.rpow_lt_rpow (sq_nonneg a) hab (by norm_num)
    have hs1 := hpow_gt (88 / 100) (Real.pi / 4) (by norm_num) (by linarith)
    have hs2 := hpow_gt (153 / 100) (3 * Real.pi / 4) (by norm_num) (by linarith)
    have hsm : (Real.pi / 2) ^ (1 / 2 : ℝ) < 13 / 10 := by
      calc (Real.pi / 2) ^ (1 / 2 : ℝ) < ((13 / 10 : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_lt_rpow (by linarith) (by linarith) (by norm_num)
        _ = 13 / 10 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  exact ⟨hF_cont, hF_mono, hF_zero, hF_reg.1, hF_reg.2, hF_limsup, hF_gt, hnot_conv⟩

/-- **Concrete witness for a smooth non-convex RCK model (`sagara2.tex` Section 3.3,
lines 521–525)**: with Cobb–Douglas technology `f(k) = k^(1/2)`, depreciation `d = 1/2`, smooth
non-convex government expenditure rule `g(k) = (1/8) * (1 - cos (2 * k))`, logarithmic CRRA
utility `u = crraUtilityEReal 1`, and discount factor `δ = 1/2`:
1. All Proposition 7 hypotheses and `C¹` smoothness hypotheses hold;
2. The correspondence graph `correspondenceGraph (closure rckStateSet) (rckCorr F)` is NOT convex
   (so the Benveniste–Scheinkman theorem is inapplicable);
3. For every `kBar > 0`, `V̄` is locally Lipschitz at `kBar`, satisfies the directional envelope
   bound, and satisfies the weak-* closed convex hull Clarke subdifferential inclusion. -/
theorem rck_gov_expenditure_nonconvex_witness :
    let f := cobbDouglas (1 / 2)
    let g : ℝ → ℝ := fun k ↦ (1 / 8) * (1 - Real.cos (2 * k))
    let F := rckProductionWithGov f g (1 / 2)
    let u := crraUtilityEReal 1
    let δ : ℝ := 1 / 2
    (0 < δ ∧ δ < 1) ∧
      (∀ c ≥ 0, u c ≠ ⊤) ∧ ContinuousOn u (Set.Ici 0) ∧ StrictMonoOn u (Set.Ici 0) ∧
      (∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
        0 ≤ a → 0 ≤ b → a + b = 1 → (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂)) ∧
      u 0 = ⊥ ∧ ContDiffOn ℝ 1 (fun c ↦ (u c).toReal) (Set.Ioi 0) ∧
      ContinuousOn F (Set.Ici 0) ∧ MonotoneOn F (Set.Ici 0) ∧ F 0 = 0 ∧
      ContDiffOn ℝ 1 F (Set.Ioi 0) ∧
      Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1 ∧
      (∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k) ∧
      ¬ Convex ℝ (correspondenceGraph (closure rckStateSet) (rckCorr F)) ∧
      let V := valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)
      let G := policyCorr rckStateSet (rckCorr F) δ (rckReward u F)
      ∀ kBar > (0 : ℝ), IsLocallyLipschitzAt V kBar ∧
        (∀ v : ℝ, ∃ k' ∈ G kBar, clarkeDirDeriv V kBar v ≤
          partialClarkeDirDerivX (fun p ↦ (rckReward u F p).toReal) kBar k' v) ∧
        clarkeSubdiff V kBar ⊆ weakStarClosure (convexHull ℝ
          (⋃ k' ∈ G kBar, partialClarkeSubdiffX (fun p ↦ (rckReward u F p).toReal) kBar k')) := by
  intro f g F u δ
  have hδ₀ : (0 : ℝ) < δ := by norm_num [δ]
  have hδ₁ : δ < 1 := by norm_num [δ]
  have hu_top : ∀ c ≥ 0, u c ≠ ⊤ := fun c _ ↦ crraUtilityEReal_ne_top 1 c
  have hu_cont : ContinuousOn u (Set.Ici 0) := crraUtilityEReal_continuousOn zero_lt_one
  have hu_smono : StrictMonoOn u (Set.Ici 0) := crraUtilityEReal_strictMonoOn 1
  have hu_conc := crraUtilityEReal_concave zero_lt_one
  have hu0 : u 0 = ⊥ := crraUtilityEReal_of_nonpos_of_one_le le_rfl le_rfl
  have hu_c1 : ContDiffOn ℝ 1 (fun c ↦ (u c).toReal) (Set.Ioi 0) := by
    let u' : ℝ → ℝ →L[ℝ] ℝ := fun c ↦ c⁻¹ • ContinuousLinearMap.id ℝ ℝ
    refine (contDiffOn_one_and_locallyLipschitzOn_of_hasFDerivAt_continuousOn (f' := u')
      isOpen_Ioi (fun c hc ↦ ?_)
      ((continuousOn_inv₀.mono fun _ hc ↦ ne_of_gt hc).smul continuousOn_const)).1
    have hlog : HasDerivAt (fun x ↦ (u x).toReal) c⁻¹ c := by
      refine (Real.hasDerivAt_log (ne_of_gt hc)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hc] with x hx; simp [u, crraUtilityEReal_of_pos 1 hx]
    convert hlog.hasFDerivAt using 1; ext; simp [u']
  obtain ⟨hF_cont, hF_mono, hF_zero, hF_c1, _, hF_limsup, hF_gt, hnot_conv⟩ := gov_nonconvex_F_spec
  exact ⟨⟨hδ₀, hδ₁⟩, hu_top, hu_cont, hu_smono, hu_conc, hu0, hu_c1, hF_cont, hF_mono, hF_zero,
    hF_c1, hF_limsup, hF_gt, hnot_conv, fun kBar hkBar ↦
      rck_gov_expenditure_clarke_envelope_smooth hδ₀ hδ₁ hu_top hu_cont hu_smono hu_conc hu0 hu_c1
        hF_cont hF_mono hF_zero hF_c1 hF_limsup hF_gt hkBar⟩

/-- **Unconditional Inada non-convex RCK witness (`sagara2.tex` Section 3.3, lines 521–525)**:
with Cobb–Douglas technology `f(k) = k^(1/2)`, depreciation `d = 1/2`, smooth non-convex
government expenditure rule `g(k) = (1/8) * (1 - cos (2 * k))`, finite-at-zero CRRA utility
`u = crraUtilityEReal (1 / 2)` (`u 0 = -2 ≠ ⊥`, `u'(c) = c ^ (-1/2) → +∞`), and `δ = 1/2`:
1. All hypotheses of `rck_gov_expenditure_clarke_envelope_of_inada` hold without convexity of `T`
   and without assuming local Lipschitzness of `V̄`;
2. `correspondenceGraph (closure rckStateSet) (rckCorr F)` is NOT convex;
3. For every `kBar > 0` (including `kBar = 1`), `w` is Clarke regular on `{kBar} × G(kBar)`,
   `V̄` is locally Lipschitz at `kBar`, and both Clarke envelope inclusions hold. -/
theorem rck_gov_expenditure_inada_nonconvex_witness :
    let f := cobbDouglas (1 / 2)
    let g : ℝ → ℝ := fun k ↦ (1 / 8) * (1 - Real.cos (2 * k))
    let F := rckProductionWithGov f g (1 / 2)
    let u := crraUtilityEReal (1 / 2)
    let δ : ℝ := 1 / 2
    (0 < δ ∧ δ < 1) ∧
      (∀ c ≥ 0, u c ≠ ⊤) ∧ ContinuousOn u (Set.Ici 0) ∧ StrictMonoOn u (Set.Ici 0) ∧
      (∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
        0 ≤ a → 0 ≤ b → a + b = 1 → (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂)) ∧
      u 0 = ((-2 : ℝ) : EReal) ∧ u 0 ≠ ⊥ ∧
      ContDiffOn ℝ 1 (fun c ↦ (u c).toReal) (Set.Ioi 0) ∧
      Tendsto (deriv (fun c ↦ (u c).toReal)) (𝓝[>] 0) atTop ∧
      ContinuousOn F (Set.Ici 0) ∧ MonotoneOn F (Set.Ici 0) ∧ F 0 = 0 ∧
      LocallyLipschitzOn (Set.Ioi 0) F ∧
      Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1 ∧
      (∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k) ∧
      ¬ Convex ℝ (correspondenceGraph (closure rckStateSet) (rckCorr F)) ∧
      ∀ kBar > (0 : ℝ),
        (∀ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
          IsClarkeRegularAt (fun p ↦ (rckReward u F p).toReal) (kBar, k')) ∧
        IsLocallyLipschitzAt (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar ∧
          (∀ v : ℝ, ∃ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
            clarkeDirDeriv (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar v ≤
              partialClarkeDirDerivX (fun p ↦ (rckReward u F p).toReal) kBar k' v) ∧
          clarkeSubdiff (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar ⊆
            weakStarClosure (convexHull ℝ
              (⋃ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
                partialClarkeSubdiffX (fun p ↦ (rckReward u F p).toReal) kBar k')) := by
  intro f g F u δ
  have hθ₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hθ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hδ₀ : (0 : ℝ) < δ := by norm_num [δ]
  have hδ₁ : δ < 1 := by norm_num [δ]
  have hu_top : ∀ c ≥ 0, u c ≠ ⊤ := fun c _ ↦ crraUtilityEReal_ne_top (1 / 2) c
  have hu_cont : ContinuousOn u (Set.Ici 0) := crraUtilityEReal_continuousOn hθ₀
  have hu_smono : StrictMonoOn u (Set.Ici 0) := crraUtilityEReal_strictMonoOn (1 / 2)
  have hu_conc := crraUtilityEReal_concave hθ₀
  have hu0_eq : u 0 = ((-2 : ℝ) : EReal) := by
    rw [show u 0 = ((-1 / (1 - (1 / 2 : ℝ)) : ℝ) : EReal) from
      crraUtilityEReal_of_nonpos_of_lt_one le_rfl hθ₁]
    norm_num
  have hu0 : u 0 ≠ ⊥ := by rw [hu0_eq]; exact EReal.coe_ne_bot _
  have huReal_ev : ∀ c > 0, (fun x ↦ (u x).toReal) =ᶠ[𝓝 c] crraUtility (1 / 2) := fun c hc ↦ by
    filter_upwards [Ioi_mem_nhds hc] with x hx
    rw [show u x = (crraUtility (1 / 2) x : EReal) from crraUtilityEReal_of_pos (1 / 2) hx,
      EReal.toReal_coe]
  have hu_hasDeriv : ∀ c > 0, HasDerivAt (fun x ↦ (u x).toReal) (c ^ (-(1 / 2 : ℝ))) c :=
    fun c hc ↦ (hasDerivAt_crraUtility (1 / 2) hc).congr_of_eventuallyEq (huReal_ev c hc)
  have hu_c1 : ContDiffOn ℝ 1 (fun c ↦ (u c).toReal) (Set.Ioi 0) := by
    let u' : ℝ → ℝ →L[ℝ] ℝ := fun c ↦ c ^ (-(1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ ℝ
    have hcont_val : ContinuousOn (fun c : ℝ ↦ c ^ (-(1 / 2 : ℝ))) (Set.Ioi 0) :=
      ContinuousOn.rpow_const continuousOn_id fun _ (hx : _ ∈ Set.Ioi (0 : ℝ)) ↦
        Or.inl (ne_of_gt hx)
    refine (contDiffOn_one_and_locallyLipschitzOn_of_hasFDerivAt_continuousOn (f' := u')
      isOpen_Ioi (fun c hc ↦ ?_) (hcont_val.smul continuousOn_const)).1
    convert (hu_hasDeriv c hc).hasFDerivAt using 1; ext; simp [u']
  have hu_inada : Tendsto (deriv (fun c ↦ (u c).toReal)) (𝓝[>] 0) atTop := by
    have hpos : Tendsto (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        have h0 : ContinuousAt (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) 0 :=
          continuousAt_id.rpow_const (.inr hθ₀.le)
        exact (by simpa [Real.zero_rpow hθ₀.ne'] using h0.tendsto :
          Tendsto (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with x hx
        exact Real.rpow_pos_of_pos hx (1 / 2)⟩
    refine (tendsto_inv_nhdsGT_zero.comp hpos).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with c hc
    dsimp only [Function.comp_def]
    rw [← Real.rpow_neg hc.le, (hu_hasDeriv c hc).deriv]
  obtain ⟨hF_cont, hF_mono, hF_zero, hF_c1, hF_lip, hF_limsup, hF_gt, hnot_conv⟩ :=
    gov_nonconvex_F_spec
  have hu_pos : ∀ c > 0, u c ≠ ⊥ := fun c hc ↦
    ne_bot_of_gt (bot_le.trans_lt (hu_smono Set.self_mem_Ici (Set.mem_Ici.2 hc.le) hc))
  have huReal_conc := concaveOn_toReal_of_ereal_concave hu_top hu0 hu_smono.monotoneOn hu_conc
  have hV_fin := fun k (hk : 0 < k) ↦ rck_valueFunction_finite_of_gt_on_Ioc hδ₀ hδ₁ hu_top
    hu_smono.monotoneOn hu_pos hF_mono hF_zero hF_limsup hF_gt hk
  have hu_inada_within :
      Tendsto (fun c : ℝ ↦ derivWithin (fun x ↦ (u x).toReal) (Set.Ioi c) c) (𝓝[>] 0) atTop := by
    refine hu_inada.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with c hc
    rw [(hu_hasDeriv c hc).deriv]
    exact ((hu_hasDeriv c hc).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi c)).symm
  have hreg_all : ∀ kBar > (0 : ℝ),
      ∀ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
        IsClarkeRegularAt (fun p ↦ (rckReward u F p).toReal) (kBar, k') := by
    intro kBar hkBar k' hk'
    have h0_not := rck_zero_notMem_policyCorr_of_inada hδ₀ hδ₁ hu_top hu0 hu_smono.monotoneOn
      huReal_conc (fun c hc ↦ (hu_hasDeriv c hc).differentiableAt) hu_inada hF_cont hF_mono
      hF_zero hF_gt hkBar
    have hF_not := rck_prod_notMem_policyCorr_of_inada_of_locallyLipschitzOn hδ₀ hδ₁ hu_top
      hu_cont hu0 hu_smono hu_conc hu_inada_within hF_cont hF_mono hF_zero hF_lip hF_limsup
      hF_gt hV_fin hkBar
    have hmem := policyCorr_subset rckStateSet (rckCorr F) δ (rckReward u F) kBar hk'
    have hk'_intT : (kBar, k') ∈ rckInteriorDomain F := by
      refine ⟨hkBar, lt_of_le_of_ne hmem.1 fun heq ↦ h0_not (heq.symm ▸ hk'),
        sub_pos.2 (lt_of_le_of_ne hmem.2 fun heq ↦ hF_not ?_)⟩
      convert hk' using 1
      exact heq.symm
    exact rck_reward_isClarkeRegularAt_of_c1 hu_c1 hF_cont hF_c1 hk'_intT
  exact ⟨⟨hδ₀, hδ₁⟩, hu_top, hu_cont, hu_smono, hu_conc, hu0_eq, hu0, hu_c1, hu_inada,
    hF_cont, hF_mono, hF_zero, hF_lip, hF_limsup, hF_gt, hnot_conv, fun kBar hkBar ↦
      ⟨hreg_all kBar hkBar, rck_gov_expenditure_clarke_envelope_of_inada hδ₀ hδ₁ hu_top hu_cont
        hu_smono hu_conc hu0 hu_c1 hu_inada hF_cont hF_mono hF_zero hF_lip hF_limsup hF_gt hkBar
        (hreg_all kBar hkBar)⟩⟩

end NonconvexRCKWitness
end DynamicProgramming
end
end Papers.arxiv_2509_17103
