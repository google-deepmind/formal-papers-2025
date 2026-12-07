module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Fischer, Jobst Ziebell, "Tikhonov
   Well-Posedness and Differentiability on Asymmetrically Normed Spaces", arXiv:2504.00675 (v2),
   https://arxiv.org/abs/2504.00675v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00675.CumulantSpaces

import PaperLib.MeasureTheory.Integral.KomlosL1
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Basic

/-!
# Section 5, Example 2 (Part II): Properties (3)–(5) and Dual Reduction

Formalizes Properties `(3)`–`(5)` and the sharp dual reduction of Section 5, Example 2
(`document.tex:973-979`) of Jan Fischer and Jobst Ziebell, *Tikhonov Well-Posedness and
Differentiability on Asymmetrically Normed Spaces*, `arXiv:2504.00675v2`, under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2504_00675.cumulantWbar_mem_cumulantL_and_integral_nonneg`: Property `(3)`
  (`document.tex:973`), showing $\mathrm{dom}\,\overline{W}_\mu \subseteq \mathcal{L}(\mu)$ and
  $\int_X T\,d\mu \ge 0$ for all $T \in \mathrm{dom}\,\overline{W}_\mu$.
- `Papers.arxiv_2504_00675.cumulantW_eq_expCumulant_of_lt_top`: formula
  $W_\mu(T) = \ln \int_X \exp[T]\,d\mu$ and $\int_X T\,d\mu \ge 0$ on $\mathrm{dom}\,W_\mu$.
- `Papers.arxiv_2504_00675.dense_graph_cumulantV_in_graph_cumulantW`: Property `(4)`
  (`document.tex:974`), density of $\mathrm{gr}\,V_\mu$ in $\mathrm{gr}\,W_\mu$ with respect to
  $(\mathcal{L}(\mu), \bar{p}_\mu) \times \mathbb{R}$.
- `Papers.arxiv_2504_00675.cumulantW_ge_max_log_l1_zero`: Property `(5)` (`document.tex:975`),
  coercivity lower bound $W_\mu(T) \ge \max\{\ln \|T\|_{L^1(\mu)}, 0\}$.
- `Papers.arxiv_2504_00675.fenchelConj_cumulantW_eq_iSup_cumulantK`: sharp reduction of
  $W_\mu^*(y)$ to the supremum over $\mathcal{K}(\mu)$ (`document.tex:979`) for
  $\bar{p}_\mu$-lower semicontinuous functionals $y \in \overline{\mathcal{L}(\mu)}^*$.

## Source correspondence

Corresponds to Section 5, Example 2 (`document.tex:973-979`) of `arXiv:2504.00675v2`:

- Property `(3)` (`document.tex:973`):
  `Papers.arxiv_2504_00675.cumulantWbar_mem_cumulantL_and_integral_nonneg`.
- Property `(4)` (`document.tex:974`):
  `Papers.arxiv_2504_00675.dense_graph_cumulantV_in_graph_cumulantW`.
- Property `(5)` (`document.tex:975`):
  `Papers.arxiv_2504_00675.cumulantW_ge_max_log_l1_zero`.
- Reduction of $W_\mu^*$ to $\mathcal{K}(\mu)$ (`document.tex:979`):
  `Papers.arxiv_2504_00675.fenchelConj_cumulantW_eq_iSup_cumulantK`.

## Formalization notes

- `document.tex:979` asserts unconditionally that $W_\mu^*$ can be determined by taking the
  supremum over $\mathcal{K}(\mu)$ instead of $\mathcal{L}(\mu)$. As noted in `document.tex:953`,
  when $\mu$ is not scalarly centred at zero, $\mathcal{L}(\mu)$ contains nonzero constant
  classes $c\mathbf{1} \notin \mathcal{K}(\mu)$. While every $y \in \overline{\mathcal{L}(\mu)}^*$
  is $\bar{p}_\mu$-upper semicontinuous ($y(\phi) \le C\,\bar{p}_\mu(\phi)$), passing from
  $\mathrm{gr}\,V_\mu$ to $\mathrm{gr}\,W_\mu$ requires $y(T) \le \limsup_n y(U_n)$ along
  $\bar{p}_\mu$-convergent sequences $U_n \to T$, i.e., $\bar{p}_\mu$-lower semicontinuity
  (equivalently $\bar{p}_\mu$-continuity) of $y$. A concrete counterexample to the unguarded
  claim is formalized in `Papers.arxiv_2504_00675.CumulantCounterexample`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_00675

/-! ### 1. Measure-Theoretic and Uniform Integrability Helpers -/

section Helpers

private lemma max_zero_le_exp (u : ℝ) : max u 0 ≤ Real.exp u :=
  max_le (by linarith [Real.add_one_le_exp u]) (Real.exp_nonneg u)

private lemma exp_max_zero_le_exp_add_one (u : ℝ) :
    Real.exp (max u 0) ≤ Real.exp u + 1 := by
  rcases le_total 0 u with hu | hu
  · rw [max_eq_left hu]
    linarith
  · rw [max_eq_right hu, Real.exp_zero]
    linarith [Real.exp_nonneg u]

private lemma two_mul_max_zero_le_exp (u : ℝ) : 2 * max u 0 ≤ Real.exp u := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu, mul_zero]
    exact Real.exp_nonneg u
  · rw [max_eq_left hu]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    have h1 : u ≤ Real.exp (u - Real.log 2) := by
      linarith [Real.add_one_le_exp (u - Real.log 2)]
    rw [Real.exp_sub, Real.exp_log zero_lt_two, le_div_iff₀ zero_lt_two] at h1
    linarith

private lemma max_sub_zero_le_max_add_max_neg (a b : ℝ) :
    max (a - b) 0 ≤ max a 0 + max (-b) 0 := by
  refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
  linarith [le_max_left a 0, le_max_left (-b) 0]

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) :
    |max a 0 - max b 0| ≤ |a - b| := by
  rw [abs_le]
  constructor
  · have h1 : max b 0 ≤ max a 0 + max (b - a) 0 :=
      max_le (by linarith [le_max_left a 0, le_max_left (b - a) 0])
        (add_nonneg (le_max_right _ _) (le_max_right _ _))
    have h2 : max (b - a) 0 ≤ |a - b| :=
      max_le ((le_abs_self _).trans_eq (abs_sub_comm b a)) (abs_nonneg _)
    linarith
  · have h1 : max a 0 ≤ max b 0 + max (a - b) 0 :=
      max_le (by linarith [le_max_left b 0, le_max_left (a - b) 0])
        (add_nonneg (le_max_right _ _) (le_max_right _ _))
    have h2 : max (a - b) 0 ≤ |a - b| := max_le (le_abs_self _) (abs_nonneg _)
    linarith

private lemma tendstoInMeasure_posPart {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} (hf : TendstoInMeasure μ f atTop g) :
    TendstoInMeasure μ (fun n x ↦ max (f n x) 0) atTop (fun x ↦ max (g x) 0) := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf ε hε)
    (fun _ ↦ bot_le) (fun n ↦ measure_mono fun x hx ↦ ?_)
  simp only [mem_ofPred_eq, Real.norm_eq_abs] at hx ⊢
  exact hx.trans (abs_max_zero_sub_max_zero_le (f n x) (g x))

private lemma uniformIntegrable_posPart_of_integral_exp_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : ℕ → X → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) μ)
    (hexp : ∀ n, Integrable (fun x ↦ Real.exp (f n x)) μ)
    {M : ℝ} (hbdd : ∀ n, ∫ x, Real.exp (f n x) ∂μ ≤ M) :
    UniformIntegrable (fun n x ↦ max (f n x) 0) 1 μ := by
  have hint_exp_max : ∀ n, Integrable (fun x ↦ Real.exp (max (f n x) 0)) μ := fun n ↦
    ((hexp n).add (integrable_const 1)).mono'
      (Real.measurable_exp.comp_aemeasurable
        ((hf_meas n).aemeasurable.max aemeasurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact exp_max_zero_le_exp_add_one (f n x))
  refine uniformIntegrable_posPart_of_exp_integral_le (C := M + μ.real Set.univ) hint_exp_max
    fun n ↦ ?_
  calc ∫ x, Real.exp (max (f n x) 0) ∂μ
      ≤ ∫ x, (Real.exp (f n x) + 1) ∂μ :=
        integral_mono (hint_exp_max n) ((hexp n).add (integrable_const 1))
          (fun x ↦ exp_max_zero_le_exp_add_one (f n x))
    _ = (∫ x, Real.exp (f n x) ∂μ) + μ.real Set.univ := by
        rw [integral_add (hexp n) (integrable_const 1), integral_const, smul_eq_mul, mul_one]
    _ ≤ M + μ.real Set.univ := by linarith [hbdd n]

private lemma aestronglyMeasurable_indicator_nnnorm_ge {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : AEStronglyMeasurable f μ) (C : ℝ≥0) :
    AEStronglyMeasurable ({x | C ≤ ‖f x‖₊}.indicator f) μ := by
  have hset : MeasurableSet {x | C ≤ ‖hf.mk f x‖₊} :=
    measurableSet_le (measurable_const : Measurable fun _ : X ↦ C)
      hf.stronglyMeasurable_mk.measurable.nnNorm
  refine ((hf.stronglyMeasurable_mk.indicator hset).aestronglyMeasurable).congr ?_
  filter_upwards [hf.ae_eq_mk] with x hx
  simp only [Set.indicator_apply, mem_ofPred_eq, hx]

private lemma nnnorm_ge_iff_of_nonneg {y : ℝ} (hy : 0 ≤ y) (c : ℝ≥0) :
    c ≤ ‖y‖₊ ↔ (c : ℝ) ≤ y := by
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg hy]

private lemma exists_eLpNorm_indicator_le_of_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {g : X → ℝ} (hg_int : Integrable g μ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C : ℝ≥0, eLpNorm ({x | C ≤ ‖g x‖₊}.indicator g) 1 μ ≤ ε := by
  have hind_int : ∀ k : ℕ, Integrable ({x | (k : ℝ≥0) ≤ ‖g x‖₊}.indicator g) μ := by
    intro k
    refine (hg_int.indicator (measurableSet_le (measurable_const : Measurable fun _ : X ↦ (k : ℝ≥0))
      hg_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable.nnNorm)).congr ?_
    filter_upwards [hg_int.aestronglyMeasurable.ae_eq_mk] with x hx
    simp only [Set.indicator_apply, mem_ofPred_eq, hx]
  have ht_int : Tendsto (fun k : ℕ ↦ ∫ x, ‖{x | (k : ℝ≥0) ≤ ‖g x‖₊}.indicator g x‖ ∂μ)
      atTop (𝓝 0) := by
    rw [← integral_zero (α := X) (G := ℝ) (μ := μ)]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖g x‖) (fun k ↦ (hind_int k).norm.aestronglyMeasurable) hg_int.norm
      (fun k ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (norm_nonneg _), norm_indicator_eq_indicator_norm]
      by_cases hmem : x ∈ {x | (k : ℝ≥0) ≤ ‖g x‖₊}
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]; exact norm_nonneg _
    · obtain ⟨N, hN⟩ := exists_nat_gt (‖g x‖₊ : ℝ)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
      have hnot : x ∉ {x | (k : ℝ≥0) ≤ ‖g x‖₊} := by
        simp only [mem_ofPred_eq, not_le]
        exact NNReal.coe_lt_coe.mp (lt_of_lt_of_le hN (by exact_mod_cast hk))
      rw [Set.indicator_of_notMem hnot, norm_zero]
  have ht_elp : Tendsto (fun k : ℕ ↦ eLpNorm ({x | (k : ℝ≥0) ≤ ‖g x‖₊}.indicator g) 1 μ)
      atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ eLpNorm ({x | (k : ℝ≥0) ≤ ‖g x‖₊}.indicator g) 1 μ) =
        fun k : ℕ ↦ ENNReal.ofReal (∫ x, ‖{x | (k : ℝ≥0) ≤ ‖g x‖₊}.indicator g x‖ ∂μ) := by
      ext k
      rw [eLpNorm_one_eq_lintegral_eNorm (hind_int k).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (hind_int k)]
    rw [heq]
    have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht_int
    rwa [ENNReal.ofReal_zero] at hcomp
  obtain ⟨k, hk⟩ := (ht_elp.eventually (Iio_mem_nhds hε)).exists
  exact ⟨(k : ℝ≥0), hk.le⟩

private lemma uniformIntegrable_posPart_sub_of_integral_exp_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {h u : ℕ → X → ℝ} {g : X → ℝ}
    (hh_meas : ∀ n, AEStronglyMeasurable (h n) μ)
    (hh_nonneg : ∀ n x, 0 ≤ h n x)
    (hh_ae_le : ∀ n, ∀ᵐ x ∂μ, h n x ≤ max (u n x) 0 + g x)
    (hexp : ∀ n, Integrable (fun x ↦ Real.exp (u n x)) μ)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ n, ∫ x, Real.exp (u n x) ∂μ ≤ M)
    (hg_int : Integrable g μ) (hg_nonneg : ∀ x, 0 ≤ g x) :
    UniformIntegrable h 1 μ := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top hh_meas fun ε hε ↦ ?_
  have hε4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' (ENNReal.coe_ne_top (r := 4))
  let δ : ℝ := min 1 (if ε / 4 = ⊤ then 1 else (ε / 4).toReal)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by
    split_ifs with htop
    · exact zero_lt_one
    · exact ENNReal.toReal_pos hε4.ne' htop)
  have hδ_le : ENNReal.ofReal δ ≤ ε / 4 :=
    (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (by
      split_ifs with htop
      · simp [htop]
      · rw [ENNReal.ofReal_toReal htop])
  let C₁ : ℝ≥0 := ⟨max 27 ((M + 1) / δ), by positivity⟩
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_indicator_le_of_integrable hg_int hε4
  let C : ℝ≥0 := 2 * max C₁ C₂
  refine ⟨C, fun n ↦ ?_⟩
  have hfu_meas : AEStronglyMeasurable (fun x ↦ max (u n x) 0) μ :=
    ((Real.measurable_log.comp_aemeasurable (hexp n).aemeasurable).max
      (aemeasurable_const : AEMeasurable (fun _ : X ↦ (0 : ℝ)) μ)).aestronglyMeasurable.congr
      (Eventually.of_forall fun x ↦ by simp [Real.log_exp])
  have hae_pt : ∀ᵐ x ∂μ, ‖{x | C ≤ ‖h n x‖₊}.indicator (h n) x‖ ≤
      ‖(2 : ℝ) • {x | C₁ ≤ ‖max (u n x) 0‖₊}.indicator (fun x ↦ max (u n x) 0) x +
        (2 : ℝ) • {x | C₂ ≤ ‖g x‖₊}.indicator g x‖ := by
    filter_upwards [hh_ae_le n] with x hx
    have hind_f_nn : 0 ≤ {x | C₁ ≤ ‖max (u n x) 0‖₊}.indicator (fun x ↦ max (u n x) 0) x :=
      Set.indicator_nonneg (fun y _ ↦ le_max_right _ _) x
    have hind_g_nn : 0 ≤ {x | C₂ ≤ ‖g x‖₊}.indicator g x :=
      Set.indicator_nonneg (fun y _ ↦ hg_nonneg y) x
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun y _ ↦ hh_nonneg n y) x),
      Real.norm_of_nonneg (by positivity)]
    by_cases hxh : C ≤ ‖h n x‖₊
    · rw [Set.indicator_of_mem (show x ∈ {x | C ≤ ‖h n x‖₊} from hxh)]
      have hCx : (C : ℝ) ≤ h n x := (nnnorm_ge_iff_of_nonneg (hh_nonneg n x) C).mp hxh
      have hC_eq : (C : ℝ) = 2 * max (C₁ : ℝ) (C₂ : ℝ) := by dsimp [C]; push_cast; rfl
      have hC1_le : (C₁ : ℝ) ≤ max (C₁ : ℝ) (C₂ : ℝ) := le_max_left _ _
      have hC2_le : (C₂ : ℝ) ≤ max (C₁ : ℝ) (C₂ : ℝ) := le_max_right _ _
      by_cases hxf : C₁ ≤ ‖max (u n x) 0‖₊
      · rw [Set.indicator_of_mem (show x ∈ {x | C₁ ≤ ‖max (u n x) 0‖₊} from hxf)]
        have hfx_ge := (nnnorm_ge_iff_of_nonneg (le_max_right _ _) C₁).mp hxf
        by_cases hxg : C₂ ≤ ‖g x‖₊
        · rw [Set.indicator_of_mem (show x ∈ {x | C₂ ≤ ‖g x‖₊} from hxg),
            smul_eq_mul, smul_eq_mul]
          linarith [le_max_right (u n x) 0, hg_nonneg x]
        · rw [Set.indicator_of_notMem (show x ∉ {x | C₂ ≤ ‖g x‖₊} from hxg),
            smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
          have hgx_lt : g x < C₂ :=
            not_le.mp ((nnnorm_ge_iff_of_nonneg (hg_nonneg x) C₂).not.mp hxg)
          linarith
      · rw [Set.indicator_of_notMem (show x ∉ {x | C₁ ≤ ‖max (u n x) 0‖₊} from hxf),
          smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
        have hfx_lt : max (u n x) 0 < C₁ :=
          not_le.mp ((nnnorm_ge_iff_of_nonneg (le_max_right _ _) C₁).not.mp hxf)
        have hgx_ge : (C₂ : ℝ) ≤ g x := by linarith
        rw [Set.indicator_of_mem (show x ∈ {x | C₂ ≤ ‖g x‖₊} from
          (nnnorm_ge_iff_of_nonneg (hg_nonneg x) C₂).mpr hgx_ge)]
        linarith
    · rw [Set.indicator_of_notMem (show x ∉ {x | C ≤ ‖h n x‖₊} from hxh)]
      positivity
  have hC₁_ge_27 : (27 : ℝ) ≤ (C₁ : ℝ) := le_max_left _ _
  have hC₁_ge_div : (M + 1) / δ ≤ (C₁ : ℝ) := le_max_right _ _
  have hC₁_pos : 0 < (C₁ : ℝ) := by linarith
  have hf_bound :
      eLpNorm ({x | C₁ ≤ ‖max (u n x) 0‖₊}.indicator (fun x ↦ max (u n x) 0)) 1 μ ≤ ε / 4 := by
    refine (eLpNorm_indicator_le_of_dom_exp (α := (C₁ : ℝ)⁻¹) hfu_meas (hexp n)
      (fun x ↦ (Real.exp_pos _).le) (by positivity) (fun x hx ↦ ?_) ?_).trans hδ_le
    · rw [Real.norm_of_nonneg (le_max_right _ _)]
      have hCx := (nnnorm_ge_iff_of_nonneg (le_max_right _ _) C₁).mp hx
      have hu27 : 27 ≤ u n x := by
        have h27' : (27 : ℝ) ≤ max (u n x) 0 := hC₁_ge_27.trans hCx
        rcases le_total (u n x) 0 with hu | hu
        · rw [max_eq_right hu] at h27'; linarith
        · rwa [max_eq_left hu] at h27'
      have hthird : u n x / 3 ≤ Real.exp (u n x / 3) := by
        linarith [Real.add_one_le_exp (u n x / 3)]
      have h1 : (C₁ : ℝ) * max (u n x) 0 ≤ Real.exp (u n x) := by
        calc (C₁ : ℝ) * max (u n x) 0
            ≤ max (u n x) 0 * max (u n x) 0 :=
              mul_le_mul_of_nonneg_right hCx (le_max_right _ _)
          _ = u n x * u n x := by rw [max_eq_left (by linarith)]
          _ ≤ (u n x / 3) * (u n x / 3) * (u n x / 3) := by nlinarith
          _ ≤ Real.exp (u n x / 3) * Real.exp (u n x / 3) * Real.exp (u n x / 3) :=
              mul_le_mul (mul_self_le_mul_self (by positivity) hthird) hthird
                (by positivity) (by positivity)
          _ = Real.exp (u n x) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      exact (le_inv_mul_iff₀ hC₁_pos).mpr h1
    · have hC₁_inv_le : (C₁ : ℝ)⁻¹ ≤ δ / (M + 1) :=
        (inv_anti₀ (div_pos (by linarith) hδ_pos) hC₁_ge_div).trans_eq (inv_div _ _)
      calc (C₁ : ℝ)⁻¹ * ∫ x, Real.exp (u n x) ∂μ
          ≤ (δ / (M + 1)) * (M + 1) :=
            mul_le_mul hC₁_inv_le (by linarith [hbdd n])
              (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (by positivity)
        _ = δ := div_mul_cancel₀ δ (by linarith)
  calc eLpNorm ({x | C ≤ ‖h n x‖₊}.indicator (h n)) 1 μ
      ≤ eLpNorm ((2 : ℝ) • {x | C₁ ≤ ‖max (u n x) 0‖₊}.indicator (fun x ↦ max (u n x) 0) +
          (2 : ℝ) • {x | C₂ ≤ ‖g x‖₊}.indicator g) 1 μ :=
        eLpNorm_mono_ae (aestronglyMeasurable_indicator_nnnorm_ge (hh_meas n) C) hae_pt
    _ ≤ (2 : ℝ≥0∞) * eLpNorm ({x | C₁ ≤ ‖max (u n x) 0‖₊}.indicator
          (fun x ↦ max (u n x) 0)) 1 μ +
        (2 : ℝ≥0∞) * eLpNorm ({x | C₂ ≤ ‖g x‖₊}.indicator g) 1 μ := by
        refine (eLpNorm_add_le le_rfl).trans_eq ?_
        rw [eLpNorm_const_smul, eLpNorm_const_smul]
        simp [Real.eNorm_eq_ofReal_abs]
    _ ≤ (2 : ℝ≥0∞) * (ε / 4) + (2 : ℝ≥0∞) * (ε / 4) := by gcongr
    _ = ε := by
        rw [← add_mul]
        norm_num
        exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)

lemma tendsto_conj_sub_of_tendstoInMeasure_of_integral_exp_le
    {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {U : ℕ → cumulantL μ} {S : cumulantL μ}
    (hU_inm : TendstoInMeasure μ (fun n x ↦ (U n : X → ℝ) x) atTop (S : X → ℝ))
    (hexp : ∀ n, Integrable (fun x ↦ Real.exp ((U n : X → ℝ) x)) μ)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ n, ∫ x, Real.exp ((U n : X → ℝ) x) ∂μ ≤ M) :
    Tendsto (fun n ↦ (cumulantAsymmNorm μ).conj (U n - S)) atTop (𝓝 0) := by
  have hdiff_inm : TendstoInMeasure μ
      (fun n x ↦ ((U n - S : cumulantL μ) : X → ℝ) x) atTop 0 := by
    have hsub_inm := tendstoInMeasure_add_real hU_inm
      (tendstoInMeasure_const_smul_real (-1)
        (tendstoInMeasure_of_tendsto_ae (fun _ ↦ S.1.aestronglyMeasurable)
          (Eventually.of_forall fun _ ↦ tendsto_const_nhds)))
    refine hsub_inm.congr' (Eventually.of_forall fun n ↦ ?_)
      (Eventually.of_forall fun x ↦ by simp only [Pi.zero_apply]; ring)
    filter_upwards [AEEqFun.coeFn_sub (U n).1 S.1] with x hx
    simp only [Submodule.coe_sub, hx, Pi.sub_apply]; ring
  have hui_diff : UniformIntegrable
      (fun n x ↦ max (((U n - S : cumulantL μ) : X → ℝ) x) 0) 1 μ := by
    refine uniformIntegrable_posPart_sub_of_integral_exp_le
      (fun n ↦ (((U n - S : cumulantL μ).1.aemeasurable).max
        (aemeasurable_const : AEMeasurable (fun _ : X ↦ (0 : ℝ)) μ)).aestronglyMeasurable)
      (fun _ _ ↦ le_max_right _ _) (fun n ↦ ?_) hexp hM hbdd
      (Integrable.pos_part S.2.2.neg) (fun _ ↦ le_max_right _ _)
    filter_upwards [AEEqFun.coeFn_sub (U n).1 S.1] with x hx
    simp only [Submodule.coe_sub, hx, Pi.sub_apply]
    exact max_sub_zero_le_max_add_max_neg _ _
  have hlim := tendsto_integral_of_ui_tendstoInMeasure hui_diff (integrable_zero X ℝ μ)
    ((tendstoInMeasure_posPart hdiff_inm).congr'
      (Eventually.of_forall fun _ ↦ Filter.EventuallyEq.rfl)
      (Eventually.of_forall fun _ ↦ by simp only [Pi.zero_apply, max_self]))
  simp only [Pi.zero_apply, integral_zero] at hlim
  have hconj_eq : (fun n ↦ (cumulantAsymmNorm μ).conj (U n - S)) =
      fun n ↦ ∫ x, max (((U n - S : cumulantL μ) : X → ℝ) x) 0 ∂μ := by
    ext n; rw [cumulantAsymmNorm_conj_apply]
  rw [hconj_eq]; exact hlim

end Helpers

/-! ### 2. Properties (3)–(5) of Example 2 (`document.tex:973-975`) -/

section PropertiesThreeToFive

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Property (3)** (`document.tex:973`): for a scalarly first-order mean-zero probability
measure $\mu$, every $T \in \mathrm{dom}\,\overline{W}_\mu$ belongs to $\mathcal{L}(\mu)$ and
satisfies $\int_X T\,d\mu \ge 0$. -/
theorem cumulantWbar_mem_cumulantL_and_integral_nonneg {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0)
    {T : cumulantM μ} (hT : cumulantWbar μ T < ⊤) :
    T.1 ∈ cumulantL μ ∧ 0 ≤ ∫ x, (T.1 : X → ℝ) x ∂μ := by
  have hexp_eq := cumulantWbar_eq_expCumulant_of_lt_top hμ_int hμ_zero hT
  have hT_exp : Integrable (fun x ↦ Real.exp ((T.1 : X → ℝ) x)) μ :=
    expCumulant_lt_top_iff.mp (hexp_eq ▸ hT)
  obtain ⟨U, _, R, _, hU_tend, _, _, hexp_U, hint_exp_le⟩ :=
    exists_seq_cumulantK_epi_of_cumulantWbar_lt_top hμ_int hμ_zero hT
  have hU_inm : TendstoInMeasure μ (fun n x ↦ (U n : X → ℝ) x) atTop (T.1 : X → ℝ) :=
    KyFanInMeasure.tendsto_kyFanInMeasure_iff_tendstoInMeasure.mp hU_tend
  have hU_int : ∀ n, Integrable (U n : X → ℝ) μ := fun n ↦
    cumulantK_le_cumulantL μ hμ_int (U n).2 |>.2
  have hU_zero : ∀ n, ∫ x, (U n : X → ℝ) x ∂μ = 0 := by
    intro n
    obtain ⟨φ, hφ⟩ := (U n).2
    have hae : (U n : X → ℝ) =ᵐ[μ] φ :=
      hφ ▸ AEEqFun.coeFn_mk φ φ.continuous.measurable.aestronglyMeasurable
    rw [integral_congr_ae hae, hμ_zero φ]
  have hU_pos_eq_neg : ∀ n,
      ∫ x, max (-(U n : X → ℝ) x) 0 ∂μ = ∫ x, max ((U n : X → ℝ) x) 0 ∂μ := by
    intro n
    have hsub := integral_eq_conj_sub_cumulantAsymmNorm μ (toCumulantL μ hμ_int (U n))
    rw [coe_toCumulantL, hU_zero n, cumulantAsymmNorm_conj_apply, cumulantAsymmNorm_apply,
      coe_toCumulantL] at hsub
    linarith
  have hui_U : UniformIntegrable (fun n x ↦ max ((U n : X → ℝ) x) 0) 1 μ :=
    uniformIntegrable_posPart_of_integral_exp_le
      (fun n ↦ (U n).1.aestronglyMeasurable) hexp_U hint_exp_le
  have hT_pos_int : Integrable (fun x ↦ max ((T.1 : X → ℝ) x) 0) μ :=
    hT_exp.mono'
      ((T.1.aemeasurable.max aemeasurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_zero_le_exp _)
  have hpos_tend : Tendsto (fun n ↦ ∫ x, max ((U n : X → ℝ) x) 0 ∂μ) atTop
      (𝓝 (∫ x, max ((T.1 : X → ℝ) x) 0 ∂μ)) :=
    tendsto_integral_of_ui_tendstoInMeasure hui_U hT_pos_int (tendstoInMeasure_posPart hU_inm)
  obtain ⟨ns, hns_mono, hae⟩ := hU_inm.exists_seq_tendsto_ae
  have hfatou : ∫⁻ x, ENNReal.ofReal (max (-(T.1 : X → ℝ) x) 0) ∂μ ≤
      liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (max (-(U (ns k) : X → ℝ) x) 0) ∂μ) atTop := by
    refine (lintegral_liminf_le' fun k ↦
      ((U (ns k)).1.aemeasurable.neg.max aemeasurable_const).ennreal_ofReal).trans_eq' ?_
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    have hcont : Continuous (fun r : ℝ ↦ ENNReal.ofReal (max (-r) 0)) :=
      ENNReal.continuous_ofReal.comp (continuous_neg.max continuous_const)
    exact (hcont.continuousAt.tendsto.comp hx).liminf_eq
  have hlim_rhs : Tendsto
      (fun k ↦ ∫⁻ x, ENNReal.ofReal (max (-(U (ns k) : X → ℝ) x) 0) ∂μ) atTop
      (𝓝 (ENNReal.ofReal (∫ x, max ((T.1 : X → ℝ) x) 0 ∂μ))) := by
    have heq : (fun k ↦ ∫⁻ x, ENNReal.ofReal (max (-(U (ns k) : X → ℝ) x) 0) ∂μ) =
        fun k ↦ ENNReal.ofReal (∫ x, max ((U (ns k) : X → ℝ) x) 0 ∂μ) := by
      ext k
      rw [← ofReal_integral_eq_lintegral_ofReal
        (show Integrable (fun x ↦ max (-(U (ns k) : X → ℝ) x) 0) μ from
          (hU_int (ns k)).neg.pos_part)
        (Eventually.of_forall fun _ ↦ le_max_right _ _), hU_pos_eq_neg (ns k)]
    rw [heq]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (hpos_tend.comp hns_mono.tendsto_atTop)
  have hneg_lint : ∫⁻ x, ENNReal.ofReal (max (-(T.1 : X → ℝ) x) 0) ∂μ ≤
      ENNReal.ofReal (∫ x, max ((T.1 : X → ℝ) x) 0 ∂μ) :=
    hfatou.trans_eq hlim_rhs.liminf_eq
  have hT_neg_int : Integrable (fun x ↦ max (-(T.1 : X → ℝ) x) 0) μ := by
    refine ⟨(T.1.aemeasurable.neg.max aemeasurable_const).aestronglyMeasurable, ?_⟩
    have hcongr : (∫⁻ x, ‖max (-(T.1 : X → ℝ) x) 0‖ₑ ∂μ) =
        ∫⁻ x, ENNReal.ofReal (max (-(T.1 : X → ℝ) x) 0) ∂μ :=
      lintegral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_max_right _ _)])
    exact lt_of_le_of_lt (hcongr ▸ hneg_lint) ENNReal.ofReal_lt_top
  have hneg_le_pos : ∫ x, max (-(T.1 : X → ℝ) x) 0 ∂μ ≤ ∫ x, max ((T.1 : X → ℝ) x) 0 ∂μ := by
    have h1 : ENNReal.ofReal (∫ x, max (-(T.1 : X → ℝ) x) 0 ∂μ) ≤
        ENNReal.ofReal (∫ x, max ((T.1 : X → ℝ) x) 0 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hT_neg_int
        (Eventually.of_forall fun _ ↦ le_max_right _ _)]
      exact hneg_lint
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ le_max_right _ _)).mp h1
  have hT_decomp : (T.1 : X → ℝ) =
      fun x ↦ max ((T.1 : X → ℝ) x) 0 - max (-(T.1 : X → ℝ) x) 0 := by
    ext x; rcases le_total 0 ((T.1 : X → ℝ) x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
  refine ⟨⟨T.2, hT_decomp ▸ hT_pos_int.sub hT_neg_int⟩, ?_⟩
  have hint_sub : ∫ x, (T.1 : X → ℝ) x ∂μ =
      (∫ x, max ((T.1 : X → ℝ) x) 0 ∂μ) - ∫ x, max (-(T.1 : X → ℝ) x) 0 ∂μ := by
    conv_lhs => rw [hT_decomp]
    exact integral_sub hT_pos_int hT_neg_int
  linarith

/-- On $\mathcal{L}(\mu)$, every $T \in \mathrm{dom}\,W_\mu$ satisfies
$W_\mu(T) = \ln \int_X \exp[T]\,d\mu$ and $\int_X T\,d\mu \ge 0$. -/
theorem cumulantW_eq_expCumulant_of_lt_top {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0)
    {T : cumulantL μ} (hT : cumulantW μ T < ⊤) :
    cumulantW μ T = expCumulant μ (T : X → ℝ) ∧ 0 ≤ ∫ x, (T : X → ℝ) x ∂μ :=
  ⟨cumulantWbar_eq_expCumulant_of_lt_top hμ_int hμ_zero hT,
    (cumulantWbar_mem_cumulantL_and_integral_nonneg hμ_int hμ_zero hT).2⟩

/-- **Property (4)** (`document.tex:974`): $\mathrm{gr}\,V_\mu$ is dense in $\mathrm{gr}\,W_\mu$
equipped with the subspace topology of $(\mathcal{L}(\mu), \bar{p}_\mu) \times \mathbb{R}$. -/
theorem dense_graph_cumulantV_in_graph_cumulantW {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0) :
    let _ : TopologicalSpace (cumulantL μ) := (cumulantAsymmNorm μ).conj.toTopologicalSpace
    {q : cumulantL μ × ℝ | cumulantW μ q.1 = (q.2 : EReal)} ⊆
      closure {q : cumulantL μ × ℝ | ∃ U : cumulantK μ,
        q = (toCumulantL μ hμ_int U, q.2) ∧ cumulantV μ U = (q.2 : EReal)} := by
  let instTop : TopologicalSpace (cumulantL μ) := (cumulantAsymmNorm μ).conj.toTopologicalSpace
  intro _ q hTr
  obtain ⟨T₀, r⟩ := q
  change cumulantW μ T₀ = (r : EReal) at hTr
  have hT_lt : cumulantWbar μ (cumulantLToM μ T₀) < ⊤ := by
    rw [← cumulantW_apply, hTr]; exact EReal.coe_lt_top r
  obtain ⟨U, s, R, _, hU_tend, hs_tend, hV_le, hexp_U, hint_exp_le⟩ :=
    exists_seq_cumulantK_epi_of_cumulantWbar_lt_top hμ_int hμ_zero hT_lt
  have htoReal_eq : (cumulantWbar μ (cumulantLToM μ T₀)).toReal = r := by
    rw [← cumulantW_apply, hTr, EReal.toReal_coe]
  rw [htoReal_eq] at hs_tend
  let rₙ : ℕ → ℝ := fun n ↦ (cumulantV μ (U n)).toReal
  have hrₙ_eq : ∀ n, cumulantV μ (U n) = (rₙ n : EReal) := fun n ↦
    (EReal.coe_toReal (lt_of_le_of_lt (hV_le n) (EReal.coe_lt_top _)).ne
      (expCumulant_ne_bot μ _)).symm
  have hrₙ_le_s : ∀ n, rₙ n ≤ s n := fun n ↦ by
    have hle := hV_le n; rwa [hrₙ_eq n, EReal.coe_le_coe_iff] at hle
  have hrₙ_tend : Tendsto rₙ atTop (𝓝 r) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hs_tend) (ε / 2) (half_pos hε)
    have hhi : ∀ n ≥ N₁, rₙ n < r + ε := fun n hn ↦ by
      linarith [hrₙ_le_s n, (abs_lt.mp (Real.dist_eq (s n) r ▸ hN₁ n hn)).2]
    have hlo : ∃ N₂ : ℕ, ∀ n ≥ N₂, r - ε < rₙ n := by
      by_contra! hnot
      have hex : ∀ k : ℕ, ∃ n ≥ k, rₙ n ≤ r - ε := fun k ↦ hnot k
      let ns : ℕ → ℕ := Nat.rec (hex 0).choose fun k prev ↦ (hex (prev + 1)).choose
      have hns_mono : StrictMono ns := strictMono_nat_of_lt_succ fun k ↦
        Nat.lt_of_succ_le (hex (ns k + 1)).choose_spec.1
      have hns_le : ∀ k, rₙ (ns k) ≤ r - ε := fun k ↦ match k with
        | 0 => (hex 0).choose_spec.2
        | k + 1 => (hex (ns k + 1)).choose_spec.2
      have hmem_cl : (cumulantLToM μ T₀, r - ε) ∈ cumulantVEpiClosure μ := by
        rw [cumulantVEpiClosure_mem_iff_seq_limit]
        refine ⟨fun k ↦ (toCumulantM μ (U (ns k)), r - ε), fun k ↦ ⟨(U (ns k)).2, ?_⟩,
          hU_tend.comp hns_mono.tendsto_atTop, tendsto_const_nhds⟩
        have hsub : (⟨(toCumulantM μ (U (ns k))).1, (U (ns k)).2⟩ : cumulantK μ) = U (ns k) :=
          Subtype.ext rfl
        rw [hsub, hrₙ_eq (ns k), EReal.coe_le_coe_iff]; exact hns_le k
      have hle_r : cumulantWbar μ (cumulantLToM μ T₀) ≤ ((r - ε : ℝ) : EReal) :=
        iInf₂_le (r - ε) hmem_cl
      rw [← cumulantW_apply, hTr, EReal.coe_le_coe_iff] at hle_r; linarith
    obtain ⟨N₂, hN₂⟩ := hlo
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hN₂ n (le_trans (le_max_right _ _) hn)],
      by linarith [hhi n (le_trans (le_max_left _ _) hn)]⟩
  have hU_nhds : @Tendsto ℕ (cumulantL μ) (fun n ↦ toCumulantL μ hμ_int (U n)) atTop
      (@nhds (cumulantL μ) instTop T₀) :=
    ((cumulantAsymmNorm μ).conj.tendsto_nhds_iff).mpr
      (tendsto_conj_sub_of_tendstoInMeasure_of_integral_exp_le
        (KyFanInMeasure.tendsto_kyFanInMeasure_iff_tendstoInMeasure.mp hU_tend)
        hexp_U (Real.exp_pos R).le hint_exp_le)
  have hprod : @Tendsto ℕ (cumulantL μ × ℝ) (fun n ↦ (toCumulantL μ hμ_int (U n), rₙ n)) atTop
      (@nhds (cumulantL μ × ℝ) (@instTopologicalSpaceProd _ _ instTop _) (T₀, r)) :=
    Filter.Tendsto.prodMk_nhds hU_nhds hrₙ_tend
  exact mem_closure_of_tendsto hprod (Eventually.of_forall fun n ↦ ⟨U n, rfl, hrₙ_eq n⟩)

/-- **Property (5)** (`document.tex:975`): $W_\mu(T) \ge \max\{\ln \|T\|_{L^1(\mu)}, 0\}$ for every
$T \in \mathcal{L}(\mu)$. -/
theorem cumulantW_ge_max_log_l1_zero {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0)
    (T : cumulantL μ) :
    ((max (Real.log (∫ x, |(T : X → ℝ) x| ∂μ)) 0 : ℝ) : EReal) ≤ cumulantW μ T := by
  by_cases htop : cumulantW μ T = ⊤
  · simp [htop]
  · have hT_lt : cumulantW μ T < ⊤ := lt_top_iff_ne_top.mpr htop
    obtain ⟨hexp_eq, hT_nonneg⟩ := cumulantW_eq_expCumulant_of_lt_top hμ_int hμ_zero hT_lt
    have hT_exp : Integrable (fun x ↦ Real.exp ((T : X → ℝ) x)) μ :=
      expCumulant_lt_top_iff.mp (hexp_eq ▸ hT_lt)
    have h0_le : ((0 : ℝ) : EReal) ≤ cumulantW μ T := cumulantW_nonneg hμ_int hμ_zero T
    have hlog_le : ((Real.log (∫ x, |(T : X → ℝ) x| ∂μ) : ℝ) : EReal) ≤ cumulantW μ T := by
      rcases eq_or_lt_of_le (integral_nonneg fun x ↦ abs_nonneg ((T : X → ℝ) x)) with h0 | hpos
      · rw [← h0, Real.log_zero]; exact h0_le
      · have hl1_le_exp : ∫ x, |(T : X → ℝ) x| ∂μ ≤ ∫ x, Real.exp ((T : X → ℝ) x) ∂μ := by
          calc ∫ x, |(T : X → ℝ) x| ∂μ
              ≤ 2 * (cumulantAsymmNorm μ).conj T :=
                integral_abs_le_two_mul_conj_of_integral_nonneg hT_nonneg
            _ = ∫ x, 2 * max ((T : X → ℝ) x) 0 ∂μ := by
                rw [cumulantAsymmNorm_conj_apply, integral_const_mul]
            _ ≤ ∫ x, Real.exp ((T : X → ℝ) x) ∂μ :=
                integral_mono ((Integrable.pos_part T.2.2).const_mul 2) hT_exp
                  (fun x ↦ two_mul_max_zero_le_exp ((T : X → ℝ) x))
        rw [hexp_eq, expCumulant_eq_of_integrable hT_exp, EReal.coe_le_coe_iff]
        exact Real.log_le_log hpos hl1_le_exp
    rcases le_total (Real.log (∫ x, |(T : X → ℝ) x| ∂μ)) 0 with hle | hge
    · rwa [max_eq_right hle]
    · rwa [max_eq_left hge]

end PropertiesThreeToFive

/-! ### 3. Reduction of $W_\mu^*$ to $\mathcal{K}(\mu)$ (`document.tex:979`) -/

section DualReduction

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Reduction of $W_\mu^*$ to $\mathcal{K}(\mu)$** (`document.tex:979`): for any
$\bar{p}_\mu$-lower semicontinuous functional $y \in \overline{\mathcal{L}(\mu)}^*$,
$W_\mu^*(y) = \sup_{U \in \mathcal{K}(\mu)} [y(U) - V_\mu(U)]$. -/
theorem fenchelConj_cumulantW_eq_iSup_cumulantK {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0)
    (y : AsymmetricNorm.DualCone (cumulantAsymmNorm μ).conj)
    (hy_lsc : @LowerSemicontinuous (cumulantL μ) ℝ
      (cumulantAsymmNorm μ).conj.toTopologicalSpace _ y) :
    fenchelConj (cumulantAsymmNorm μ) (cumulantW μ) y =
      ⨆ U : cumulantK μ,
        ((y (toCumulantL μ hμ_int U) : EReal) - cumulantV μ U) := by
  let _ : TopologicalSpace (cumulantL μ) := (cumulantAsymmNorm μ).conj.toTopologicalSpace
  let _ : FirstCountableTopology (cumulantL μ) :=
    (cumulantAsymmNorm μ).conj.firstCountableTopology
  refine le_antisymm ?_ ?_
  · rw [fenchelConj_apply]
    refine iSup_le fun T ↦ ?_
    by_cases htop : cumulantW μ T = ⊤
    · simp [htop]
    · let r : ℝ := (cumulantW μ T).toReal
      have hr : cumulantW μ T = (r : EReal) :=
        (EReal.coe_toReal htop (cumulantWbar_ne_bot hμ_int hμ_zero _)).symm
      have hcl := dense_graph_cumulantV_in_graph_cumulantW hμ_int hμ_zero (a := (T, r)) hr
      rw [mem_closure_iff_seq_limit] at hcl
      obtain ⟨q, hq_mem, hq_tend⟩ := hcl
      choose U hq_eq hV_eq using hq_mem
      have hU_tend : Tendsto (fun n ↦ toCumulantL μ hμ_int (U n)) atTop (𝓝 T) := by
        have h1 : Tendsto (fun n ↦ (q n).1) atTop (𝓝 T) :=
          continuous_fst.continuousAt.tendsto.comp hq_tend
        have heq : (fun n ↦ (q n).1) = fun n ↦ toCumulantL μ hμ_int (U n) := funext fun n ↦ by
          rw [hq_eq n]
        rwa [heq] at h1
      have hr_tend : Tendsto (fun n ↦ (q n).2) atTop (𝓝 r) :=
        continuous_snd.continuousAt.tendsto.comp hq_tend
      rw [hr, ← EReal.coe_sub]
      refine le_of_forall_lt fun b hb ↦ ?_
      cases b using EReal.rec with
      | bot =>
        have h0 := le_iSup
          (fun V : cumulantK μ ↦ (y (toCumulantL μ hμ_int V) : EReal) - cumulantV μ V) 0
        rw [cumulantV_zero, sub_zero] at h0
        exact lt_of_lt_of_le (EReal.bot_lt_coe _) h0
      | top => exact absurd hb (not_lt_of_ge le_top)
      | coe c =>
        have hc_lt : c < y T - r := EReal.coe_lt_coe_iff.mp hb
        let δ : ℝ := (y T - r - c) / 2
        have hδ : 0 < δ := by dsimp [δ]; linarith
        obtain ⟨n, hyn, hrn⟩ :=
          ((hU_tend.eventually (hy_lsc T (y T - δ) (by linarith))).and
           (hr_tend (Iio_mem_nhds (show r < r + δ by linarith)))).exists
        have hstep : (c : EReal) <
            ((y (toCumulantL μ hμ_int (U n)) : EReal) - cumulantV μ (U n)) := by
          rw [hV_eq n, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
          replace hrn : (q n).2 < r + δ := hrn
          dsimp [δ] at hyn hrn
          linarith
        exact lt_of_lt_of_le hstep
          (le_iSup
            (fun V : cumulantK μ ↦ (y (toCumulantL μ hμ_int V) : EReal) - cumulantV μ V)
            (U n))
  · refine iSup_le fun U ↦ ?_
    rw [fenchelConj_apply,
      (cumulant_eq_on_K hμ_int hμ_zero U).1.trans (cumulant_eq_on_K hμ_int hμ_zero U).2]
    exact le_iSup (fun T : cumulantL μ ↦ (y T : EReal) - cumulantW μ T)
      (toCumulantL μ hμ_int U)

end DualReduction

end Papers.arxiv_2504_00675
