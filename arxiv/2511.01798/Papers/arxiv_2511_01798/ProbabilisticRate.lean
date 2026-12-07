module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Tyrovolas, Sotiris A. Tegos, Yue
   Xiao, Panagiotis D. Diamantoulakis, Sotiris Ioannidis, Christos Liaskos, George K.
   Karagiannidis, Stylianos D. Asimonis, "Ergodic Rate Analysis of Two-State Pinching-Antenna
   Systems", arXiv:2511.01798 (v2), https://arxiv.org/abs/2511.01798. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2511_01798.RateAnalysis
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Basic

/-!
# Probabilistic Ergodic Rate, Active-PA Pushforward, and Section IV Convergence

This module connects the deterministic integral evaluations of
`Papers.arxiv_2511_01798.RateAnalysis` to the canonical measure-theoretic probability model of
*Ergodic Rate Analysis of Two-State Pinching-Antenna Systems* (`arXiv:2511.01798v2`), and
establishes the quantitative convergence and comparative statics underlying Section IV.

Specifically, we prove:
1. For a user $x$-coordinate $X_m \sim \mathcal{U}[0, D_x]$ distributed uniformly along a waveguide
   of length $D_x > 0$ equipped with $M \ge 1$ pinching antennas spaced by $\delta = D_x / M$,
   the nearest pinching antenna horizontal offset $\varepsilon = X_m - x_p$ has exact law
   $\mathcal{U}[-\delta/2, \delta/2]$ and remains independent of $Y_m$.
2. The probabilistic expectation $\mathbb{E}[\log_2(1 + \gamma_r)]$ under independent uniform
   $(\varepsilon, Y_m)$ (and under independent uniform $(X_m, Y_m)$ with optimal active-PA
   selection $\max_{1 \le k \le M} \gamma^{(k)}$) equals both `ergodicRate` and the closed-form
   formula of **Proposition 1**, with a concrete non-vacuity instantiation on the Section IV
   product probability space.
3. The ideal continuous PAS expectation $\mathbb{E}[\log_2(1 + C / (h^2 + Y_m^2))]$ equals
   `continuousErgodicRate` and its closed form.
4. Quantitative convergence $0 \le R_{\mathrm{c}} - \overline{R} \le \delta^2 / (4 h^2 \ln 2)$,
   convergence $\overline{R} \to R_{\mathrm{c}}$ as $\delta \to 0^+$ or $M \to \infty$,
   convergence $\overline{\eta}_r \to 1$ as $M \to \infty$, monotonicity in the SNR constant $C$,
   and antitonicity in the waveguide length $D_x$.

## Main declarations

* `Papers.arxiv_2511_01798.map_nearestPaOffset_uniformMeasure`: pushforward of
  $\mathcal{U}[0, D_x]$ by `nearestPaOffset` equals $\mathcal{U}[-\delta/2, \delta/2]$.
* `Papers.arxiv_2511_01798.hasLaw_nearestPaOffset` / `indepFun_nearestPaOffset`: law and
  independence of the active-PA offset $\varepsilon = X_m - x_p$.
* `Papers.arxiv_2511_01798.expectation_logb_offsetSnr_eq_ergodicRate` /
  `proposition1_probabilistic`: probabilistic expectation forms of Eq. (9) and Proposition 1.
* `Papers.arxiv_2511_01798.expectation_logb_maxReceivedSnr_eq_ergodicRate` /
  `proposition1_active_pa_probabilistic`: end-to-end probabilistic Proposition 1 for active-PA
  selection on $(X_m, Y_m)$.
* `Papers.arxiv_2511_01798.expectation_continuous_pas_eq_continuousErgodicRate` /
  `expectation_continuous_pas_eq_closedForm`: probabilistic expectation forms of $R_{\mathrm{c}}$.
* `Papers.arxiv_2511_01798.proposition1_active_pa_probabilistic_nonvacuous`: concrete Section IV
  product-space witness verifying joint satisfiability.
* `Papers.arxiv_2511_01798.continuousErgodicRate_sub_ergodicRate_le`: explicit $O(\delta^2)$
  discretization-gap bound $R_{\mathrm{c}} - \overline{R} \le \delta^2 / (4 h^2 \ln 2)$.
* `Papers.arxiv_2511_01798.tendsto_ergodicRate_zero` / `tendsto_ergodicRate_atTop` /
  `tendsto_pinchingDiscretizationEfficiency_atTop`: convergence $\overline{R} \to R_{\mathrm{c}}$
  and $\overline{\eta}_r \to 1$.
* `Papers.arxiv_2511_01798.ergodicRate_mono_snrConstant` / `ergodicRate_antitone_Dx` /
  `pinchingDiscretizationEfficiency_antitone_Dx`: comparative statics in $C$ and $D_x$.

## Source correspondence

* `main.tex`, Section II (line 285), Section III (Eqs. (6), (9),
  Proposition 1, lines 293–300, 369–398), and Section IV (lines 400, 604, 699, Figs. 2–3)
  (`arXiv:2511.01798v2`).
-/

public section

namespace Papers.arxiv_2511_01798

open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

/-! ### 1. Exact Uniform Pushforward of the Nearest-PA Offset $\varepsilon = x_m - x_p$ -/

private lemma iUnion_Ico_cells_eq_Ico {D_x : ℝ} {M : ℕ} (hDx : 0 < D_x) (hM : 1 ≤ M) :
    (⋃ k ∈ Finset.Icc 1 M,
      Set.Ico (((k : ℝ) - 1) * paSpacing D_x M) ((k : ℝ) * paSpacing D_x M)) =
      Set.Ico 0 D_x := by
  have hMpos : 0 < M := by omega
  have hδ : 0 < paSpacing D_x M := paSpacing_pos hDx hMpos
  ext x
  simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop, Set.mem_Ico]
  constructor
  · rintro ⟨k, ⟨hk1, hkM⟩, hlo, hhi⟩
    have hk1' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    have hkM' : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hkM
    refine ⟨le_trans (mul_nonneg (by linarith) hδ.le) hlo, ?_⟩
    calc x < (k : ℝ) * paSpacing D_x M := hhi
      _ ≤ (M : ℝ) * paSpacing D_x M := mul_le_mul_of_nonneg_right hkM' hδ.le
      _ = D_x := natCast_mul_paSpacing D_x (by omega)
  · rintro ⟨hx0, hxDx⟩
    set n := Nat.floor (x / paSpacing D_x M)
    have hnonneg : 0 ≤ x / paSpacing D_x M := div_nonneg hx0 hδ.le
    have hn_lt : n < M := (Nat.floor_lt hnonneg).mpr <| by
      rw [div_lt_iff₀ hδ, natCast_mul_paSpacing D_x (by omega)]
      exact hxDx
    refine ⟨n + 1, ⟨Nat.succ_le_succ (Nat.zero_le n), hn_lt⟩, ?_, ?_⟩
    · push_cast
      rw [add_sub_cancel_right]
      exact (le_div_iff₀ hδ).mp (Nat.floor_le hnonneg)
    · push_cast
      exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)

private lemma pairwiseDisjoint_Ico_cells {D_x : ℝ} {M : ℕ} (hDx : 0 < D_x) (hM : 1 ≤ M) :
    ((Finset.Icc 1 M : Set ℕ)).PairwiseDisjoint
      (fun k => Set.Ico (((k : ℝ) - 1) * paSpacing D_x M) ((k : ℝ) * paSpacing D_x M)) := by
  have hδ : 0 < paSpacing D_x M := paSpacing_pos hDx (by omega)
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (k₁ : ℝ) ≤ (k₂ : ℝ) - 1 := by
      have : k₁ + 1 ≤ k₂ := hlt
      have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast this
      linarith
    have : (k₁ : ℝ) * paSpacing D_x M ≤ ((k₂ : ℝ) - 1) * paSpacing D_x M :=
      mul_le_mul_of_nonneg_right hle hδ.le
    linarith [hx₁.2, hx₂.1]
  · have hle : (k₂ : ℝ) ≤ (k₁ : ℝ) - 1 := by
      have : k₂ + 1 ≤ k₁ := hgt
      have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast this
      linarith
    have : (k₂ : ℝ) * paSpacing D_x M ≤ ((k₁ : ℝ) - 1) * paSpacing D_x M :=
      mul_le_mul_of_nonneg_right hle hδ.le
    linarith [hx₂.2, hx₁.1]

private lemma preimage_nearestPaOffset_inter_cell {D_x : ℝ} {M k : ℕ}
    (hDx : 0 < D_x) (hk1 : 1 ≤ k) (hkM : k ≤ M) (s : Set ℝ) :
    nearestPaOffset D_x M ⁻¹' s ∩
        Set.Ico (((k : ℝ) - 1) * paSpacing D_x M) ((k : ℝ) * paSpacing D_x M) =
      (fun x => x - paCoordX (paSpacing D_x M) k) ⁻¹'
        (s ∩ Set.Ico (-paSpacing D_x M / 2) (paSpacing D_x M / 2)) := by
  set δ := paSpacing D_x M
  have hlo_eq : ((k : ℝ) - 1) * δ - paCoordX δ k = -δ / 2 := by
    rw [paCoordX_def]
    ring
  have hhi_eq : (k : ℝ) * δ - paCoordX δ k = δ / 2 := by
    rw [paCoordX_def]
    ring
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
  constructor
  · rintro ⟨hxs, hxlo, hxhi⟩
    have hoff := nearestPaOffset_eq_of_mem_Ico hDx hk1 hkM ⟨hxlo, hxhi⟩
    refine ⟨?_, ?_, ?_⟩
    · rwa [← hoff]
    · linarith
    · linarith
  · rintro ⟨hxs, hxlo, hxhi⟩
    have hxcell : x ∈ Set.Ico (((k : ℝ) - 1) * δ) ((k : ℝ) * δ) := ⟨by linarith, by linarith⟩
    have hoff := nearestPaOffset_eq_of_mem_Ico hDx hk1 hkM hxcell
    exact ⟨by rwa [hoff], hxcell⟩

private lemma volume_inter_Ioc_eq_inter_Ico (s : Set ℝ) (a b : ℝ) :
    volume (s ∩ Set.Ioc a b) = volume (s ∩ Set.Ico a b) := by
  refine measure_congr ?_
  have hnull : volume ({a, b} : Set ℝ) = 0 := (Set.toFinite ({a, b} : Set ℝ)).measure_zero volume
  have hae : ∀ᵐ x : ℝ ∂volume, x ∉ ({a, b} : Set ℝ) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hnull
  filter_upwards [hae] with x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ico]
  exact and_congr_right fun _ =>
    ⟨fun ⟨h1, h2⟩ => ⟨h1.le, lt_of_le_of_ne h2 hx.2⟩,
     fun ⟨h1, h2⟩ => ⟨lt_of_le_of_ne h1 (Ne.symm hx.1), h2.le⟩⟩

/-- Exact uniform pushforward of the nearest-PA horizontal offset $\varepsilon = x_m - x_p$:
if $x_m \sim \mathcal{U}[0, D_x]$ on a waveguide of length $D_x > 0$ with $M \ge 1$ pinching
antennas spaced by $\delta = D_x / M$, then the pushforward of $\mathcal{U}[0, D_x]$ by
`nearestPaOffset D_x M` is $\mathcal{U}[-\delta/2, \delta/2]$. -/
theorem map_nearestPaOffset_uniformMeasure {D_x : ℝ} {M : ℕ}
    (hDx : 0 < D_x) (hM : 1 ≤ M) :
    (TauCeti.Probability.uniformMeasure 0 D_x).map (nearestPaOffset D_x M) =
      TauCeti.Probability.uniformMeasure (-paSpacing D_x M / 2) (paSpacing D_x M / 2) := by
  set δ := paSpacing D_x M
  have hMpos : 0 < M := by omega
  have hδ : 0 < δ := paSpacing_pos hDx hMpos
  ext s hs
  rw [Measure.map_apply (measurable_nearestPaOffset D_x M) hs,
    TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply,
    sub_zero, show δ / 2 - -δ / 2 = δ by ring,
    volume_inter_Ioc_eq_inter_Ico (nearestPaOffset D_x M ⁻¹' s) 0 D_x,
    volume_inter_Ioc_eq_inter_Ico s (-δ / 2) (δ / 2)]
  have hpart :
      nearestPaOffset D_x M ⁻¹' s ∩ Set.Ico 0 D_x =
        ⋃ k ∈ Finset.Icc 1 M,
          (nearestPaOffset D_x M ⁻¹' s ∩
            Set.Ico (((k : ℝ) - 1) * δ) ((k : ℝ) * δ)) := by
    rw [← iUnion_Ico_cells_eq_Ico hDx hM, Set.inter_iUnion₂]
  have hdisj :
      ((Finset.Icc 1 M : Set ℕ)).PairwiseDisjoint
        (fun k => nearestPaOffset D_x M ⁻¹' s ∩
          Set.Ico (((k : ℝ) - 1) * δ) ((k : ℝ) * δ)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    exact (pairwiseDisjoint_Ico_cells hDx hM hk₁ hk₂ hne).mono
      Set.inter_subset_right Set.inter_subset_right
  have hmeas : ∀ k ∈ Finset.Icc 1 M,
      MeasurableSet (nearestPaOffset D_x M ⁻¹' s ∩
        Set.Ico (((k : ℝ) - 1) * δ) ((k : ℝ) * δ)) := fun k _ =>
    (measurable_nearestPaOffset D_x M hs).inter measurableSet_Ico
  rw [hpart, measure_biUnion_finset hdisj hmeas]
  have hcell_vol : ∀ k ∈ Finset.Icc 1 M,
      volume (nearestPaOffset D_x M ⁻¹' s ∩
          Set.Ico (((k : ℝ) - 1) * δ) ((k : ℝ) * δ)) =
        volume (s ∩ Set.Ico (-δ / 2) (δ / 2)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [preimage_nearestPaOffset_inter_cell hDx hk.1 hk.2 s]
    exact (measurePreserving_sub_right volume (paCoordX δ k)).measure_preimage
      (hs.inter measurableSet_Ico).nullMeasurableSet
  rw [Finset.sum_congr rfl hcell_vol, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul]
  have hDx_eq : ENNReal.ofReal D_x = (M : ENNReal) * ENNReal.ofReal δ := by
    rw [← natCast_mul_paSpacing D_x (by omega : M ≠ 0),
      ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]
  have hM_ne_zero : (M : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_ne_top : (M : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top M
  rw [hDx_eq, ENNReal.mul_inv (Or.inl hM_ne_zero) (Or.inl hM_ne_top)]
  calc
    ((M : ENNReal)⁻¹ * (ENNReal.ofReal δ)⁻¹) *
        ((M : ENNReal) * volume (s ∩ Set.Ico (-δ / 2) (δ / 2)))
      = ((M : ENNReal)⁻¹ * (M : ENNReal)) *
          ((ENNReal.ofReal δ)⁻¹ * volume (s ∩ Set.Ico (-δ / 2) (δ / 2))) := by ring
    _ = 1 * ((ENNReal.ofReal δ)⁻¹ * volume (s ∩ Set.Ico (-δ / 2) (δ / 2))) := by
        rw [ENNReal.inv_mul_cancel hM_ne_zero hM_ne_top]
    _ = (ENNReal.ofReal δ)⁻¹ * volume (s ∩ Set.Ico (-δ / 2) (δ / 2)) := one_mul _

/-- Distribution of the active-PA horizontal offset $\varepsilon = X_m - x_p$: if
$X_m \sim \mathcal{U}[0, D_x]$, then $\varepsilon \sim \mathcal{U}[-\delta/2, \delta/2]$. -/
theorem hasLaw_nearestPaOffset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_m : Ω → ℝ} {D_x : ℝ} {M : ℕ} (hDx : 0 < D_x) (hM : 1 ≤ M)
    (hX : ProbabilityTheory.HasLaw X_m (TauCeti.Probability.uniformMeasure 0 D_x) P) :
    ProbabilityTheory.HasLaw (fun ω => nearestPaOffset D_x M (X_m ω))
      (TauCeti.Probability.uniformMeasure (-paSpacing D_x M / 2) (paSpacing D_x M / 2)) P :=
  (MeasurePreserving.mk (measurable_nearestPaOffset D_x M)
    (map_nearestPaOffset_uniformMeasure hDx hM)).fun_comp_hasLaw hX

/-- Independence preservation: if $X_m$ and $Y_m$ are independent random variables, then the
nearest-PA horizontal offset $\varepsilon = X_m - x_p$ is independent of $Y_m$. -/
theorem indepFun_nearestPaOffset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_m Y_m : Ω → ℝ} {D_x : ℝ} {M : ℕ}
    (hind : ProbabilityTheory.IndepFun X_m Y_m P) :
    ProbabilityTheory.IndepFun (fun ω => nearestPaOffset D_x M (X_m ω)) Y_m P :=
  hind.comp (measurable_nearestPaOffset D_x M) measurable_id

/-! ### 2. Probabilistic Expectation Form of Eq. (9) and Proposition 1 -/

private lemma continuous_logb_offsetSnr_pair {C h : ℝ} (hCh : 0 < C + h ^ 2) (hh : h ≠ 0) :
    Continuous (fun p : ℝ × ℝ => Real.logb 2 (1 + C / (h ^ 2 + p.1 ^ 2 + p.2 ^ 2))) := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hden : ∀ p : ℝ × ℝ, 0 < h ^ 2 + p.1 ^ 2 + p.2 ^ 2 := fun p => by
    have : 0 ≤ p.1 ^ 2 := sq_nonneg p.1
    have : 0 ≤ p.2 ^ 2 := sq_nonneg p.2
    linarith
  have harg : ∀ p : ℝ × ℝ, 0 < 1 + C / (h ^ 2 + p.1 ^ 2 + p.2 ^ 2) := fun p => by
    have hd := hden p
    have hnum : 0 < C + h ^ 2 + p.1 ^ 2 + p.2 ^ 2 := by
      have : 0 ≤ p.1 ^ 2 := sq_nonneg p.1
      have : 0 ≤ p.2 ^ 2 := sq_nonneg p.2
      linarith
    have hr : 1 + C / (h ^ 2 + p.1 ^ 2 + p.2 ^ 2) =
        (C + h ^ 2 + p.1 ^ 2 + p.2 ^ 2) / (h ^ 2 + p.1 ^ 2 + p.2 ^ 2) := by
      field_simp [hd.ne']
      ring
    rw [hr]
    exact div_pos hnum hd
  refine (Continuous.log ?_ fun p => (harg p).ne').div_const (Real.log 2)
  exact continuous_const.add (continuous_const.div (by fun_prop) fun p => (hden p).ne')

private lemma continuous_logb_continuous_pas {C h : ℝ} (hCh : 0 < C + h ^ 2) (hh : h ≠ 0) :
    Continuous (fun y_m : ℝ => Real.logb 2 (1 + C / (h ^ 2 + y_m ^ 2))) := by
  have hcomp :
      ((fun p : ℝ × ℝ => Real.logb 2 (1 + C / (h ^ 2 + p.1 ^ 2 + p.2 ^ 2))) ∘
        fun y_m : ℝ => ((0 : ℝ), y_m)) =
      fun y_m : ℝ => Real.logb 2 (1 + C / (h ^ 2 + y_m ^ 2)) := by
    ext y_m
    simp only [Function.comp_apply, zero_pow two_ne_zero, add_zero]
  rw [← hcomp]
  exact (continuous_logb_offsetSnr_pair hCh hh).comp (continuous_const.prodMk continuous_id)

private lemma integrable_continuous_uniformProd {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) :
    Integrable f
      ((TauCeti.Probability.uniformMeasure a₁ b₁).prod
        (TauCeti.Probability.uniformMeasure a₂ b₂)) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a₁ b₁) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab₁
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a₂ b₂) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab₂
  set μ₁ := TauCeti.Probability.uniformMeasure a₁ b₁
  set μ₂ := TauCeti.Probability.uniformMeasure a₂ b₂
  have hcomp : IsCompact (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
  have hae₁ : ∀ᵐ p ∂(μ₁.prod μ₂), p.1 ∈ Set.Ioc a₁ b₁ :=
    (MeasureTheory.measurePreserving_fst (μ := μ₁) (ν := μ₂)).quasiMeasurePreserving.ae
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  have hae₂ : ∀ᵐ p ∂(μ₁.prod μ₂), p.2 ∈ Set.Ioc a₂ b₂ :=
    (MeasureTheory.measurePreserving_snd (μ := μ₁) (ν := μ₂)).quasiMeasurePreserving.ae
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  refine Integrable.of_bound hf.aestronglyMeasurable B ?_
  filter_upwards [hae₁, hae₂] with p hp₁ hp₂
  exact hB p ⟨Set.Ioc_subset_Icc_self hp₁, Set.Ioc_subset_Icc_self hp₂⟩

/-- Probabilistic expectation form of the ergodic data rate: for independent uniform random
variables $\varepsilon \sim \mathcal{U}[-\delta/2, \delta/2]$ and
$Y_m \sim \mathcal{U}[-D_y/2, D_y/2]$, the expectation
$\mathbb{E}[\log_2(1 + C / (h^2 + \varepsilon^2 + Y_m^2))]$ equals `ergodicRate δ D_y C h`. -/
theorem expectation_logb_offsetSnr_eq_ergodicRate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {eps Y_m : Ω → ℝ} {δ D_y C h : ℝ}
    (hδ : 0 < δ) (hDy : 0 < D_y) (hCh : 0 < C + h ^ 2) (hh : h ≠ 0)
    (heps : ProbabilityTheory.HasLaw eps
      (TauCeti.Probability.uniformMeasure (-δ / 2) (δ / 2)) P)
    (hY : ProbabilityTheory.HasLaw Y_m
      (TauCeti.Probability.uniformMeasure (-D_y / 2) (D_y / 2)) P)
    (hind : ProbabilityTheory.IndepFun eps Y_m P) :
    (∫ ω, Real.logb 2 (1 + C / (h ^ 2 + eps ω ^ 2 + Y_m ω ^ 2)) ∂P) =
      ergodicRate δ D_y C h := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-δ / 2) (δ / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-D_y / 2) (D_y / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have : IsProbabilityMeasure P := heps.isProbabilityMeasure
  set μ_ε := TauCeti.Probability.uniformMeasure (-δ / 2) (δ / 2)
  set μ_y := TauCeti.Probability.uniformMeasure (-D_y / 2) (D_y / 2)
  set f : ℝ × ℝ → ℝ := fun p => Real.logb 2 (1 + C / (h ^ 2 + p.1 ^ 2 + p.2 ^ 2))
  have hf : Continuous f := continuous_logb_offsetSnr_pair hCh hh
  have hjoint : ProbabilityTheory.HasLaw (fun ω => (eps ω, Y_m ω)) (μ_ε.prod μ_y) P :=
    (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod heps hY).mp hind
  have hf_int : Integrable f (μ_ε.prod μ_y) :=
    integrable_continuous_uniformProd hf (by linarith) (by linarith)
  change (∫ ω, (f ∘ fun ω => (eps ω, Y_m ω)) ω ∂P) = ergodicRate δ D_y C h
  rw [hjoint.integral_comp hf.aestronglyMeasurable, MeasureTheory.integral_prod_symm f hf_int]
  dsimp only [μ_ε, μ_y, f]
  simp_rw [TauCeti.Probability.integral_uniformMeasure (by linarith : -δ / 2 ≤ δ / 2)]
  rw [TauCeti.Probability.integral_uniformMeasure (by linarith : -D_y / 2 ≤ D_y / 2)]
  rw [show δ / 2 - -δ / 2 = δ by ring, show D_y / 2 - -D_y / 2 = D_y by ring]
  simp only [smul_eq_mul, intervalIntegral.integral_const_mul]
  rw [ergodicRate_def, ← mul_assoc]
  congr 1
  field_simp [hδ.ne', hDy.ne']

/-- Probabilistic form of **Proposition 1**: under independent uniform
$\varepsilon \sim \mathcal{U}[-\delta/2, \delta/2]$ and $Y_m \sim \mathcal{U}[-D_y/2, D_y/2]$,
the ergodic data rate expectation equals `closedFormErgodicRate δ D_y C h`. -/
theorem proposition1_probabilistic
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {eps Y_m : Ω → ℝ} {δ D_y C h : ℝ}
    (hδ : 0 < δ) (hDy : 0 < D_y) (hCh : 0 < C + h ^ 2) (hh : h ≠ 0)
    (heps : ProbabilityTheory.HasLaw eps
      (TauCeti.Probability.uniformMeasure (-δ / 2) (δ / 2)) P)
    (hY : ProbabilityTheory.HasLaw Y_m
      (TauCeti.Probability.uniformMeasure (-D_y / 2) (D_y / 2)) P)
    (hind : ProbabilityTheory.IndepFun eps Y_m P) :
    (∫ ω, Real.logb 2 (1 + C / (h ^ 2 + eps ω ^ 2 + Y_m ω ^ 2)) ∂P) =
      closedFormErgodicRate δ D_y C h := by
  rw [expectation_logb_offsetSnr_eq_ergodicRate hδ hDy hCh hh heps hY hind,
    ergodicRate_eq_closedFormErgodicRate hδ hCh hh]

/-- Active-PA probabilistic expectation reduction: for independent uniform user coordinates
$X_m \sim \mathcal{U}[0, D_x]$ and $Y_m \sim \mathcal{U}[-D_y/2, D_y/2]$, the expected
instantaneous rate under optimal pinching-antenna selection `maxReceivedSnr` equals
`ergodicRate (paSpacing D_x M) D_y (snrConstant P_t sigma_sq lam) h`. -/
theorem expectation_logb_maxReceivedSnr_eq_ergodicRate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X_m Y_m : Ω → ℝ}
    {P_t sigma_sq lam D_x D_y h : ℝ} {M : ℕ}
    (hPt : 0 < P_t) (hsigma : 0 < sigma_sq) (hlam : lam ≠ 0)
    (hDx : 0 < D_x) (hDy : 0 < D_y) (hh : h ≠ 0) (hM : 1 ≤ M)
    (hX : ProbabilityTheory.HasLaw X_m (TauCeti.Probability.uniformMeasure 0 D_x) P)
    (hY : ProbabilityTheory.HasLaw Y_m
      (TauCeti.Probability.uniformMeasure (-D_y / 2) (D_y / 2)) P)
    (hind : ProbabilityTheory.IndepFun X_m Y_m P) :
    (∫ ω, Real.logb 2
        (1 + maxReceivedSnr P_t sigma_sq lam (X_m ω) (Y_m ω) D_x h M hM) ∂P) =
      ergodicRate (paSpacing D_x M) D_y (snrConstant P_t sigma_sq lam) h := by
  have hIoc_ae : ∀ᵐ ω ∂P, X_m ω ∈ Set.Ioc 0 D_x :=
    MeasureTheory.ae_of_ae_map hX.aemeasurable
      (by rw [hX.map_eq]; exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure)
  have hae_eq :
      (fun ω => Real.logb 2
          (1 + maxReceivedSnr P_t sigma_sq lam (X_m ω) (Y_m ω) D_x h M hM)) =ᵐ[P]
        fun ω => Real.logb 2
          (1 + snrConstant P_t sigma_sq lam /
            (h ^ 2 + nearestPaOffset D_x M (X_m ω) ^ 2 + Y_m ω ^ 2)) := by
    filter_upwards [hIoc_ae] with ω hω
    rw [maxReceivedSnr_eq_offsetSnr_nearestPaOffset hPt hsigma hlam hh hDx hM
      (Set.Ioc_subset_Icc_self hω), offsetSnr_eq_snrConstant_div]
    congr 3
    ring
  rw [MeasureTheory.integral_congr_ae hae_eq]
  have hδ : 0 < paSpacing D_x M := paSpacing_pos hDx (by omega)
  have hCh : 0 < snrConstant P_t sigma_sq lam + h ^ 2 :=
    add_pos (snrConstant_pos hPt hsigma hlam) (sq_pos_of_ne_zero hh)
  exact expectation_logb_offsetSnr_eq_ergodicRate hδ hDy hCh hh
    (hasLaw_nearestPaOffset hDx hM hX) hY (indepFun_nearestPaOffset hind)

/-- End-to-end probabilistic **Proposition 1** with active-PA selection: for independent uniform
user coordinates $X_m \sim \mathcal{U}[0, D_x]$ and $Y_m \sim \mathcal{U}[-D_y/2, D_y/2]$, the
expected data rate $\mathbb{E}[\log_2(1 + \max_{1 \le k \le M} \gamma^{(k)})]$ equals the exact
closed-form expression
`closedFormErgodicRate (paSpacing D_x M) D_y (snrConstant P_t sigma_sq lam) h`. -/
theorem proposition1_active_pa_probabilistic
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X_m Y_m : Ω → ℝ}
    {P_t sigma_sq lam D_x D_y h : ℝ} {M : ℕ}
    (hPt : 0 < P_t) (hsigma : 0 < sigma_sq) (hlam : lam ≠ 0)
    (hDx : 0 < D_x) (hDy : 0 < D_y) (hh : h ≠ 0) (hM : 1 ≤ M)
    (hX : ProbabilityTheory.HasLaw X_m (TauCeti.Probability.uniformMeasure 0 D_x) P)
    (hY : ProbabilityTheory.HasLaw Y_m
      (TauCeti.Probability.uniformMeasure (-D_y / 2) (D_y / 2)) P)
    (hind : ProbabilityTheory.IndepFun X_m Y_m P) :
    (∫ ω, Real.logb 2
        (1 + maxReceivedSnr P_t sigma_sq lam (X_m ω) (Y_m ω) D_x h M hM) ∂P) =
      closedFormErgodicRate (paSpacing D_x M) D_y (snrConstant P_t sigma_sq lam) h := by
  have hδ : 0 < paSpacing D_x M := paSpacing_pos hDx (by omega)
  have hCh : 0 < snrConstant P_t sigma_sq lam + h ^ 2 :=
    add_pos (snrConstant_pos hPt hsigma hlam) (sq_pos_of_ne_zero hh)
  rw [expectation_logb_maxReceivedSnr_eq_ergodicRate hPt hsigma hlam hDx hDy hh hM hX hY hind,
    ergodicRate_eq_closedFormErgodicRate hδ hCh hh]

/-- Probabilistic expectation form of the ideal continuous PAS benchmark rate $R_{\mathrm{c}}$:
for $Y_m \sim \mathcal{U}[-D_y/2, D_y/2]$,
$\mathbb{E}[\log_2(1 + C / (h^2 + Y_m^2))] = \mathrm{continuousErgodicRate}(D_y, C, h)$. -/
theorem expectation_continuous_pas_eq_continuousErgodicRate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y_m : Ω → ℝ} {D_y C h : ℝ}
    (hDy : 0 < D_y) (hCh : 0 < C + h ^ 2) (hh : h ≠ 0)
    (hY : ProbabilityTheory.HasLaw Y_m
      (TauCeti.Probability.uniformMeasure (-D_y / 2) (D_y / 2)) P) :
    (∫ ω, Real.logb 2 (1 + C / (h ^ 2 + Y_m ω ^ 2)) ∂P) =
      continuousErgodicRate D_y C h := by
  set f : ℝ → ℝ := fun y_m => Real.logb 2 (1 + C / (h ^ 2 + y_m ^ 2))
  have hf : Continuous f := continuous_logb_continuous_pas hCh hh
  change (∫ ω, (f ∘ Y_m) ω ∂P) = continuousErgodicRate D_y C h
  rw [hY.integral_comp hf.aestronglyMeasurable,
    TauCeti.Probability.integral_uniformMeasure (by linarith : -D_y / 2 ≤ D_y / 2),
    smul_eq_mul, show D_y / 2 - -D_y / 2 = D_y by ring, continuousErgodicRate_def, one_div]

/-- Closed-form probabilistic expectation of the ideal continuous PAS benchmark rate
$R_{\mathrm{c}}$ for $Y_m \sim \mathcal{U}[-D_y/2, D_y/2]$. -/
theorem expectation_continuous_pas_eq_closedForm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y_m : Ω → ℝ} {D_y C h : ℝ}
    (hDy : 0 < D_y) (hCh : 0 < C + h ^ 2) (hh : h ≠ 0)
    (hY : ProbabilityTheory.HasLaw Y_m
      (TauCeti.Probability.uniformMeasure (-D_y / 2) (D_y / 2)) P) :
    (∫ ω, Real.logb 2 (1 + C / (h ^ 2 + Y_m ω ^ 2)) ∂P) =
      closedFormContinuousErgodicRate D_y C h := by
  rw [expectation_continuous_pas_eq_continuousErgodicRate hDy hCh hh hY,
    continuousErgodicRate_eq_closedFormContinuousErgodicRate hCh hh]

/-- Intended-domain non-vacuity witness for `proposition1_active_pa_probabilistic`: on the
canonical product probability space $\Omega = \mathbb{R} \times \mathbb{R}$ equipped with
$P = \mathcal{U}[0, 10] \otimes \mathcal{U}[-5, 5]$, coordinate projections $X_m = \mathrm{fst}$
and $Y_m = \mathrm{snd}$, and concrete deployment parameters ($D_x = 10$, $D_y = 10$, $h = 3$,
$M = 2$, $P_t = 1$, $\sigma^2 = 10^{-12}$, $\lambda = 3 \times 10^8 / (28 \times 10^9)$),
all probabilistic hypotheses hold jointly and the expected active-PA rate equals the closed-form
formula of **Proposition 1**. -/
theorem proposition1_active_pa_probabilistic_nonvacuous :
    let P : Measure (ℝ × ℝ) :=
      (TauCeti.Probability.uniformMeasure 0 10).prod
        (TauCeti.Probability.uniformMeasure (-5) 5)
    IsProbabilityMeasure P ∧
    ProbabilityTheory.HasLaw (Prod.fst : ℝ × ℝ → ℝ)
      (TauCeti.Probability.uniformMeasure 0 10) P ∧
    ProbabilityTheory.HasLaw (Prod.snd : ℝ × ℝ → ℝ)
      (TauCeti.Probability.uniformMeasure (-5) 5) P ∧
    ProbabilityTheory.IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) P ∧
    (∫ ω, Real.logb 2
        (1 + maxReceivedSnr 1 (1e-12 : ℝ) (3e8 / 28e9) ω.1 ω.2 10 3 2 (by decide)) ∂P) =
      closedFormErgodicRate (paSpacing 10 2) 10 (snrConstant 1 (1e-12 : ℝ) (3e8 / 28e9)) 3 := by
  intro P
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (0 : ℝ) 10) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-5 : ℝ) 5) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hP : IsProbabilityMeasure P := inferInstance
  have hX : ProbabilityTheory.HasLaw (Prod.fst : ℝ × ℝ → ℝ)
      (TauCeti.Probability.uniformMeasure 0 10) P :=
    (MeasureTheory.measurePreserving_fst
      (μ := TauCeti.Probability.uniformMeasure (0 : ℝ) 10)
      (ν := TauCeti.Probability.uniformMeasure (-5 : ℝ) 5)).hasLaw
  have hY : ProbabilityTheory.HasLaw (Prod.snd : ℝ × ℝ → ℝ)
      (TauCeti.Probability.uniformMeasure (-5) 5) P :=
    (MeasureTheory.measurePreserving_snd
      (μ := TauCeti.Probability.uniformMeasure (0 : ℝ) 10)
      (ν := TauCeti.Probability.uniformMeasure (-5 : ℝ) 5)).hasLaw
  have hind : ProbabilityTheory.IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) P :=
    (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod hX hY).mpr ProbabilityTheory.HasLaw.id
  refine ⟨hP, hX, hY, hind, ?_⟩
  have hY' : ProbabilityTheory.HasLaw (Prod.snd : ℝ × ℝ → ℝ)
      (TauCeti.Probability.uniformMeasure (-10 / 2) (10 / 2)) P := by
    convert hY using 2 <;> norm_num
  exact proposition1_active_pa_probabilistic (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide) hX hY' hind

/-! ### 3. Section IV Quantitative Convergence and Comparative Statics -/

private lemma continuous_unit_inner_log {δ C h : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hh : h ≠ 0) :
    Continuous (fun y_m : ℝ =>
      ∫ u in (0 : ℝ)..1, Real.log (1 + C / ((δ / 2 * u) ^ 2 + y_m ^ 2 + h ^ 2))) := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hCh : 0 < C + h ^ 2 := add_pos_of_nonneg_of_pos hC hh2
  have hδ2 : δ / 2 ≠ 0 := div_ne_zero hδ.ne' two_ne_zero
  have heq : (fun y_m : ℝ =>
      ∫ u in (0 : ℝ)..1, Real.log (1 + C / ((δ / 2 * u) ^ 2 + y_m ^ 2 + h ^ 2))) =
      fun y_m : ℝ => (δ / 2)⁻¹ *
        ∫ eps in (0 : ℝ)..(δ / 2), Real.log (1 + C / (eps ^ 2 + y_m ^ 2 + h ^ 2)) := by
    ext y_m
    have hcomp :=
      intervalIntegral.integral_comp_mul_left
        (f := fun eps : ℝ => Real.log (1 + C / (eps ^ 2 + y_m ^ 2 + h ^ 2)))
        (a := (0 : ℝ)) (b := 1) hδ2
    simpa [mul_zero, mul_one, smul_eq_mul] using hcomp
  rw [heq]
  simp_rw [integral_eps_log_one_add_snr hCh hh]
  have hcLog : ∀ {x : ℝ}, 0 < x →
      Continuous (fun y_m : ℝ => (δ / 2) * Real.log (δ ^ 2 / 4 + x + y_m ^ 2)) := fun hx =>
    continuous_const.mul (Continuous.log (by fun_prop) fun y_m => ne_of_gt (by positivity))
  have hcAtan : ∀ {x : ℝ}, 0 < x →
      Continuous (fun y_m : ℝ =>
        2 * Real.sqrt (x + y_m ^ 2) * Real.arctan (δ / (2 * Real.sqrt (x + y_m ^ 2)))) :=
    fun hx => Continuous.mul (by fun_prop)
      (Real.continuous_arctan.comp (continuous_const.div (by fun_prop) fun y_m => by positivity))
  exact continuous_const.mul
    (((hcLog hCh).add (hcAtan hCh)).sub ((hcLog hh2).add (hcAtan hh2)))

private lemma log_snr_sub_log_offsetSnr_le {a b C : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hC : 0 ≤ C) :
    Real.log (1 + C / a) - Real.log (1 + C / (b + a)) ≤ b / a := by
  have hba : 0 < b + a := by linarith
  have h1 : 0 < 1 + C / a := by positivity
  have h2 : 0 < 1 + C / (b + a) := by positivity
  have hrat : (1 + C / a) / (1 + C / (b + a)) ≤ 1 + b / a := by
    have hbaC : 0 < b + a + C := by linarith
    have hEq : (1 + C / a) / (1 + C / (b + a)) =
        ((a + C) / (b + a + C)) * ((b + a) / a) := by
      field_simp [ha.ne', hba.ne', hbaC.ne']
    rw [hEq]
    have hle1 : (a + C) / (b + a + C) ≤ 1 := (div_le_one hbaC).mpr (by linarith)
    have hEq2 : 1 + b / a = (b + a) / a := by
      field_simp [ha.ne']
      ring
    rw [hEq2]
    calc
      ((a + C) / (b + a + C)) * ((b + a) / a)
        ≤ 1 * ((b + a) / a) := mul_le_mul_of_nonneg_right hle1 (by positivity)
      _ = (b + a) / a := one_mul _
  rw [← Real.log_div h1.ne' h2.ne']
  calc
    Real.log ((1 + C / a) / (1 + C / (b + a)))
      ≤ Real.log (1 + b / a) := Real.log_le_log (div_pos h1 h2) hrat
    _ ≤ (1 + b / a) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = b / a := by ring

/-- Quantitative discretization-gap upper bound: the difference between the ideal continuous PAS
rate $R_{\mathrm{c}}$ and the discrete two-state PAS rate $\overline{R}$ satisfies
$R_{\mathrm{c}} - \overline{R} \le \delta^2 / (4 h^2 \ln 2)$. -/
theorem continuousErgodicRate_sub_ergodicRate_le {δ D_y C h : ℝ}
    (hδ : 0 < δ) (hDy : 0 < D_y) (hC : 0 ≤ C) (hh : h ≠ 0) :
    continuousErgodicRate D_y C h - ergodicRate δ D_y C h ≤
      δ ^ 2 / (4 * h ^ 2 * Real.log 2) := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [continuousErgodicRate_eq_half_integral, ergodicRate_eq_unit_integral hδ.ne', ← mul_sub]
  have hcont_c : Continuous (fun y_m : ℝ => Real.log (1 + C / (h ^ 2 + y_m ^ 2))) := by
    refine Continuous.log (continuous_const.add (continuous_const.div (by fun_prop) ?_)) ?_
    · intro y_m; positivity
    · intro y_m; positivity
  have hint_c : IntervalIntegrable (fun y_m : ℝ => Real.log (1 + C / (h ^ 2 + y_m ^ 2)))
      volume 0 (D_y / 2) := hcont_c.intervalIntegrable 0 (D_y / 2)
  have hint_d : IntervalIntegrable
      (fun y_m : ℝ =>
        ∫ u in (0 : ℝ)..1, Real.log (1 + C / ((δ / 2 * u) ^ 2 + y_m ^ 2 + h ^ 2)))
      volume 0 (D_y / 2) :=
    (continuous_unit_inner_log hδ hC hh).intervalIntegrable 0 (D_y / 2)
  rw [← intervalIntegral.integral_sub hint_c hint_d]
  have hbound :
      (∫ y_m in (0 : ℝ)..(D_y / 2),
          (Real.log (1 + C / (h ^ 2 + y_m ^ 2)) -
            ∫ u in (0 : ℝ)..1, Real.log (1 + C / ((δ / 2 * u) ^ 2 + y_m ^ 2 + h ^ 2)))) ≤
        ∫ _ : ℝ in (0 : ℝ)..(D_y / 2), (δ ^ 2 / (4 * h ^ 2)) := by
    refine intervalIntegral.integral_mono (by linarith) (hint_c.sub hint_d)
      intervalIntegrable_const fun y_m => ?_
    have hcont_u : Continuous (fun u : ℝ =>
        Real.log (1 + C / ((δ / 2 * u) ^ 2 + y_m ^ 2 + h ^ 2))) := by
      refine Continuous.log (continuous_const.add (continuous_const.div (by fun_prop) ?_)) ?_
      · intro u; positivity
      · intro u; positivity
    have hconst : Real.log (1 + C / (h ^ 2 + y_m ^ 2)) =
        ∫ _ : ℝ in (0 : ℝ)..1, Real.log (1 + C / (h ^ 2 + y_m ^ 2)) := by simp
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hcont_u.intervalIntegrable 0 1)]
    have hconst_rhs : δ ^ 2 / (4 * h ^ 2) = ∫ _ : ℝ in (0 : ℝ)..1, (δ ^ 2 / (4 * h ^ 2)) := by
      simp
    rw [hconst_rhs]
    refine intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const.sub (hcont_u.intervalIntegrable 0 1))
      intervalIntegrable_const fun u hu => ?_
    have ha : 0 < h ^ 2 + y_m ^ 2 := add_pos_of_pos_of_nonneg hh2 (sq_nonneg y_m)
    have hstep := log_snr_sub_log_offsetSnr_le ha (sq_nonneg (δ / 2 * u)) hC
    rw [show (δ / 2 * u) ^ 2 + y_m ^ 2 + h ^ 2 = (δ / 2 * u) ^ 2 + (h ^ 2 + y_m ^ 2) by ring]
    refine hstep.trans ?_
    have hu_sq : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    have hnum : (δ / 2 * u) ^ 2 ≤ δ ^ 2 / 4 := by
      rw [mul_pow, div_pow]
      nlinarith [sq_nonneg δ]
    calc
      (δ / 2 * u) ^ 2 / (h ^ 2 + y_m ^ 2)
        ≤ (δ ^ 2 / 4) / (h ^ 2 + y_m ^ 2) :=
          div_le_div_of_nonneg_right hnum ha.le
      _ ≤ (δ ^ 2 / 4) / h ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) hh2 (by linarith [sq_nonneg y_m])
      _ = δ ^ 2 / (4 * h ^ 2) := by ring
  calc
    (2 / (D_y * Real.log 2)) *
        ∫ y_m in (0 : ℝ)..(D_y / 2),
          (Real.log (1 + C / (h ^ 2 + y_m ^ 2)) -
            ∫ u in (0 : ℝ)..1, Real.log (1 + C / ((δ / 2 * u) ^ 2 + y_m ^ 2 + h ^ 2)))
      ≤ (2 / (D_y * Real.log 2)) * ∫ _ : ℝ in (0 : ℝ)..(D_y / 2), (δ ^ 2 / (4 * h ^ 2)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (2 / (D_y * Real.log 2)) * ((D_y / 2) * (δ ^ 2 / (4 * h ^ 2))) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    _ = δ ^ 2 / (4 * h ^ 2 * Real.log 2) := by
        field_simp [hDy.ne', hh, hlog2.ne']

/-- Small-spacing limit: as the inter-antenna spacing $\delta \to 0^+$, the discrete two-state PAS
ergodic data rate $\overline{R}$ converges to the ideal continuous PAS rate $R_{\mathrm{c}}$. -/
theorem tendsto_ergodicRate_zero {D_y C h : ℝ}
    (hDy : 0 < D_y) (hC : 0 ≤ C) (hh : h ≠ 0) :
    Filter.Tendsto (fun δ => ergodicRate δ D_y C h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (continuousErgodicRate D_y C h)) := by
  have hlower :
      Filter.Tendsto
        (fun δ : ℝ => continuousErgodicRate D_y C h - δ ^ 2 / (4 * h ^ 2 * Real.log 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (continuousErgodicRate D_y C h)) := by
    have hcont : Continuous
        (fun δ : ℝ => continuousErgodicRate D_y C h - δ ^ 2 / (4 * h ^ 2 * Real.log 2)) := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hgap := continuousErgodicRate_sub_ergodicRate_le hδ hDy hC hh
    linarith
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact ergodicRate_le_continuousErgodicRate hδ hDy hC hh

/-- Large-antenna-count limit: as the number of pinching antennas $M \to \infty$ along a fixed
waveguide of length $D_x > 0$, the ergodic data rate $\overline{R}$ converges to the ideal
continuous PAS rate $R_{\mathrm{c}}$. -/
theorem tendsto_ergodicRate_atTop {D_x D_y C h : ℝ}
    (hDx : 0 < D_x) (hDy : 0 < D_y) (hC : 0 ≤ C) (hh : h ≠ 0) :
    Filter.Tendsto (fun M : ℕ => ergodicRate (paSpacing D_x M) D_y C h)
      Filter.atTop (nhds (continuousErgodicRate D_y C h)) := by
  have hδ_tendsto :
      Filter.Tendsto (fun M : ℕ => paSpacing D_x M) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa [paSpacing_def] using tendsto_const_div_atTop_nhds_zero_nat D_x
    · refine Filter.eventually_atTop.mpr ⟨1, fun M hM => ?_⟩
      exact paSpacing_pos hDx (by omega)
  exact (tendsto_ergodicRate_zero hDy hC hh).comp hδ_tendsto

/-- Asymptotic efficiency limit: as the number of pinching antennas $M \to \infty$, the pinching
discretization efficiency $\overline{\eta}_r = \overline{R} / R_{\mathrm{c}}$ converges to $1$. -/
theorem tendsto_pinchingDiscretizationEfficiency_atTop {D_x D_y C h : ℝ}
    (hDx : 0 < D_x) (hDy : 0 < D_y) (hC : 0 < C) (hh : h ≠ 0) :
    Filter.Tendsto (fun M : ℕ => pinchingDiscretizationEfficiency (paSpacing D_x M) D_y C h)
      Filter.atTop (nhds 1) := by
  have hRc_ne : continuousErgodicRate D_y C h ≠ 0 :=
    (continuousErgodicRate_pos hDy hC hh).ne'
  simp_rw [pinchingDiscretizationEfficiency_def]
  simpa [div_self hRc_ne] using
    (tendsto_ergodicRate_atTop hDx hDy hC.le hh).div_const (continuousErgodicRate D_y C h)

/-- Monotonicity of the ergodic data rate $\overline{R}$ with respect to the normalized SNR
constant $C = \eta P_t / \sigma^2$: higher transmit power or lower noise variance yields a higher
ergodic data rate. -/
theorem ergodicRate_mono_snrConstant {δ D_y C₁ C₂ h : ℝ}
    (hδ : 0 < δ) (hDy : 0 < D_y) (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂) (hh : h ≠ 0) :
    ergodicRate δ D_y C₁ h ≤ ergodicRate δ D_y C₂ h := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hC₂ : 0 ≤ C₂ := hC₁.trans hC
  rw [ergodicRate_eq_unit_integral hδ.ne', ergodicRate_eq_unit_integral hδ.ne']
  apply mul_le_mul_of_nonneg_left _
    (div_nonneg zero_le_two (mul_nonneg hDy.le (Real.log_nonneg one_le_two)))
  refine intervalIntegral.integral_mono (by linarith)
    ((continuous_unit_inner_log hδ hC₁ hh).intervalIntegrable 0 (D_y / 2))
    ((continuous_unit_inner_log hδ hC₂ hh).intervalIntegrable 0 (D_y / 2)) fun y_m => ?_
  have hcont : ∀ {C : ℝ}, 0 ≤ C → Continuous (fun u : ℝ =>
      Real.log (1 + C / ((δ / 2 * u) ^ 2 + y_m ^ 2 + h ^ 2))) := fun hC0 => by
    refine Continuous.log (continuous_const.add (continuous_const.div (by fun_prop) ?_)) ?_
    · intro u; positivity
    · intro u; positivity
  refine intervalIntegral.integral_mono zero_le_one
    ((hcont hC₁).intervalIntegrable 0 1) ((hcont hC₂).intervalIntegrable 0 1) fun u => ?_
  apply Real.log_le_log (by positivity)
  have hdiv : C₁ / ((δ / 2 * u) ^ 2 + y_m ^ 2 + h ^ 2) ≤
      C₂ / ((δ / 2 * u) ^ 2 + y_m ^ 2 + h ^ 2) :=
    div_le_div_of_nonneg_right hC (by positivity)
  linarith

/-- Antitonicity of the ergodic data rate $\overline{R}$ with respect to the waveguide length
$D_x$: for a fixed number of pinching antennas $M > 0$, increasing $D_x$ widens the spacing
$\delta = D_x / M$ and therefore decreases the ergodic data rate. -/
theorem ergodicRate_antitone_Dx {D_x₁ D_x₂ D_y C h : ℝ} {M : ℕ}
    (hDx₁ : 0 < D_x₁) (hDx : D_x₁ ≤ D_x₂) (hDy : 0 < D_y) (hC : 0 ≤ C) (hh : h ≠ 0)
    (hM : 0 < M) :
    ergodicRate (paSpacing D_x₂ M) D_y C h ≤ ergodicRate (paSpacing D_x₁ M) D_y C h := by
  apply ergodicRate_antitone_delta (paSpacing_pos hDx₁ hM) _ hDy hC hh
  rw [paSpacing_def, paSpacing_def]
  exact div_le_div_of_nonneg_right hDx (Nat.cast_nonneg M)

/-- Antitonicity of the pinching discretization efficiency $\overline{\eta}_r$ with respect to the
waveguide length $D_x$: for fixed $M > 0$, widening $D_x$ reduces $\overline{\eta}_r$. -/
theorem pinchingDiscretizationEfficiency_antitone_Dx {D_x₁ D_x₂ D_y C h : ℝ} {M : ℕ}
    (hDx₁ : 0 < D_x₁) (hDx : D_x₁ ≤ D_x₂) (hDy : 0 < D_y) (hC : 0 < C) (hh : h ≠ 0)
    (hM : 0 < M) :
    pinchingDiscretizationEfficiency (paSpacing D_x₂ M) D_y C h ≤
      pinchingDiscretizationEfficiency (paSpacing D_x₁ M) D_y C h := by
  simp only [pinchingDiscretizationEfficiency_def]
  exact div_le_div_of_nonneg_right
    (ergodicRate_antitone_Dx hDx₁ hDx hDy hC.le hh hM)
    (continuousErgodicRate_pos hDy hC hh).le

end Papers.arxiv_2511_01798
