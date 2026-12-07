module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Juan Felipe Gomez, Shahab
   Asoodeh, Flavio P. Calmon, Oliver Kosut, Lalitha Sankar, "Optimizing Noise Distributions for
   Differential Privacy", arXiv:2504.14730 (v2), https://arxiv.org/abs/2504.14730. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2504_14730.CostAndVariance
public import Papers.arxiv_2504_14730.ObjectiveFormula

/-!
# Finite-Dimensional Convex Optimization Reformulation and Scale Invariance

This module formalizes Theorem 3.6 (`thm:rdp-obj`, `main.tex:513-537`) and Remark 3.7
(`eq:modified-var`, Eq. (26), `main.tex:667-677`) of Gilani et al. (`arXiv:2504.14730v2`), reducing
continuous and discrete minimax Rényi DP noise optimization over symmetric families to identical
finite-dimensional convex programs in $\mathbf{p} \in \mathbb{R}^{N+1}$, and proving $\sigma / s$
scale invariance under quadratic cost at $\Delta = s / m$.

## Main declarations

- Shift reductions & coincidence: `gPointwise_zero`, `one_le_gPointwise`,
  `gPointwise_discreteNoiseMeasure_neg`, `gPointwise_continuousNoiseMeasure_neg`,
  `gMax_discreteNoiseMeasure_eq_iSup`, `gMax_discreteNoiseMeasure_eq_iSup_formula`,
  `gMaxReal_discreteNoiseMeasure_eq_sup'`, `rdpMax_discreteNoiseMeasure_eq_ofReal`,
  `gMax_continuousNoiseMeasure_eq_discrete`, `rdpMax_continuousNoiseMeasure_eq_discrete`,
  `gMax_continuousNoiseMeasure_eq_iSup`, `gMax_continuousNoiseMeasure_eq_iSup_formula`,
  `gMaxReal_continuousNoiseMeasure_eq_sup'`, `rdpMax_continuousNoiseMeasure_eq_ofReal`.
- Feasible sets & convexity in $p$: `IsContFeasibleWeights`, `IsDiscFeasibleWeights`,
  `mem_Icc_of_isNormalizedWeights`, `isContFeasibleWeights_iff_linear`,
  `isDiscFeasibleWeights_iff_linear`, `convex_contFeasibleWeights`, `convex_discFeasibleWeights`,
  `convexOn_sup_gObjUnrestricted`, `convexOn_sup_gObjFormula`.
- Minimax reformulations (including boundary $p_j = 0$): `iInf_gMax_contFeasibleWeights_eq`,
  `iInf_gMax_contFeasibleWeights_eq_formula`, `iInf_rdpMax_contFeasibleWeights_eq`,
  `iInf_rdpMax_contFeasibleWeights_eq_formula`, `iInf_gMax_discFeasibleWeights_eq`,
  `iInf_gMax_discFeasibleWeights_eq_formula`, `iInf_rdpMax_discFeasibleWeights_eq`,
  `iInf_rdpMax_discFeasibleWeights_eq_formula`, `iInf_formula_ne_counterexample`.
- Scale invariance & witness: `variance_continuousNoiseMeasure_div_sq`,
  `isContFeasibleWeights_sq_div_iff`, `contFeasibleWeights_sq_eq_of_div_eq`,
  `iInf_gMax_contFeasibleWeights_sq_eq_of_div_eq`,
  `iInf_rdpMax_contFeasibleWeights_sq_eq_of_div_eq`, `contFeasibleWeights_sq_scale_invariant`,
  `iInf_rdpMax_contFeasibleWeights_sq_scale_invariant`, `exists_convex_optimization_scale_witness`.

## Source correspondence

- Shift reduction (`main.tex:513-536, 1084-1090`): `gMax_continuousNoiseMeasure_eq_discrete`,
  `rdpMax_continuousNoiseMeasure_eq_discrete`, `gMax_continuousNoiseMeasure_eq_iSup`,
  `gMax_discreteNoiseMeasure_eq_iSup`.
- Convexity & Theorem 3.6 (`thm:rdp-obj`, `main.tex:513-530, 868`):
  `convex_contFeasibleWeights`, `convex_discFeasibleWeights`, `convexOn_sup_gObjUnrestricted`,
  `convexOn_sup_gObjFormula`, `iInf_rdpMax_contFeasibleWeights_eq`,
  `iInf_rdpMax_discFeasibleWeights_eq`, `iInf_formula_ne_counterexample`.
- Remark 3.7 (`eq:modified-var`, Eq. (26), `main.tex:667-677`):
  `variance_continuousNoiseMeasure_div_sq`, `contFeasibleWeights_sq_eq_of_div_eq`,
  `iInf_rdpMax_contFeasibleWeights_sq_eq_of_div_eq`,
  `iInf_rdpMax_contFeasibleWeights_sq_scale_invariant`.

## Formalization notes

Theorem 3.6 (`main.tex:513-530`) states the inner objective via Eq. (24) (`eq:obj-func`,
`gObjFormula`) for arbitrary $M = s / \Delta \ge 1$. As proved in `ObjectiveFormula`, `gObjFormula`
agrees with `gObjUnrestricted` when $M \le 2N + 1$ (and overlaps when $M > 2N + 1$); all theorems
here hold for all $M \ge 1$ via `gObjUnrestricted` and specialize to `gObjFormula` for
$M \le 2N + 1$. Moreover, `iInf_formula_ne_counterexample` shows that all four minimax `⨅`
reformulations via `gObjFormula` strictly fail without `M ≤ 2 * N + 1`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2504_14730

section WorstCaseShiftReduction

variable {N M : ℕ} {r Δ α : ℝ} {p : Fin (N + 1) → ℝ}

/-- At zero shift $t = 0$, the pointwise Hellinger objective of any probability measure equals $1$
for all $\alpha \ge 0$. -/
theorem gPointwise_zero {Z : Type*} [MeasurableSpace Z] [AddZeroClass Z] (hα : 0 ≤ α)
    (P : Measure Z) [IsProbabilityMeasure P] : gPointwise α P 0 = 1 := by
  rw [gPointwise_def, shiftMeasure_zero, hellingerIntegral_self P hα, measure_univ]

/-- For $\alpha > 1$ and any probability measure $P$, $1 \le g_\alpha(P, t)$ at every shift $t$. -/
theorem one_le_gPointwise {Z : Type*} [MeasurableSpace Z] [Add Z] [MeasurableAdd Z] (hα : 1 < α)
    (P : Measure Z) [IsProbabilityMeasure P] (t : Z) : 1 ≤ gPointwise α P t := by
  have : IsProbabilityMeasure (shiftMeasure t P) := isProbabilityMeasure_shiftMeasure t P
  exact one_le_hellingerIntegral hα

/-- Symmetry of the discrete pointwise Hellinger objective under integer shift negation. -/
theorem gPointwise_discreteNoiseMeasure_neg (hN : 0 < N) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hp : ∀ j, 0 ≤ p j) (hp_norm : IsNormalizedWeights N r p) (α : ℝ) (a : ℤ) :
    gPointwise α (discreteNoiseMeasure N r p) (-a) =
      gPointwise α (discreteNoiseMeasure N r p) a := by
  have : IsProbabilityMeasure (discreteNoiseMeasure N r p) :=
    isProbabilityMeasure_discreteNoiseMeasure hN hr0 hr1 hp hp_norm
  rw [← gPointwise_reflect α (discreteNoiseMeasure N r p) a, reflectMeasure_discreteNoiseMeasure]

/-- Symmetry of the continuous pointwise Hellinger objective under shift negation. -/
theorem gPointwise_continuousNoiseMeasure_neg (hN : 0 < N) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hΔ : 0 < Δ) (hp : ∀ j, 0 ≤ p j) (hp_norm : IsNormalizedWeights N r p) (α : ℝ) (t : ℝ) :
    gPointwise α (continuousNoiseMeasure N r Δ p) (-t) =
      gPointwise α (continuousNoiseMeasure N r Δ p) t := by
  have : IsProbabilityMeasure (continuousNoiseMeasure N r Δ p) :=
    isProbabilityMeasure_continuousNoiseMeasure hN hr0 hr1 hΔ hp hp_norm
  rw [← gPointwise_reflect α (continuousNoiseMeasure N r Δ p) t,
    reflectMeasure_continuousNoiseMeasure N r hΔ p]

private lemma iSup_Icc_ofReal_eq_sup' (hM : 1 ≤ M) (f : ℕ → ℝ) :
    (⨆ t ∈ Finset.Icc 1 M, ENNReal.ofReal (f t)) =
      ENNReal.ofReal ((Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM) f) := by
  obtain ⟨t₀, ht₀, hmax⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hM) f
  refine le_antisymm (iSup₂_le fun t ht ↦ ENNReal.ofReal_le_ofReal (Finset.le_sup' f ht)) ?_
  rw [hmax]; exact le_iSup₂ (f := fun t _ ↦ ENNReal.ofReal (f t)) t₀ ht₀

private lemma rdpMax_eq_of_gMax_eq_ofReal {Z : Type*} [MeasurableSpace Z] [Add Z] (hα : 1 < α)
    {S : Set Z} {P : Measure Z} {V : ℝ} (hV : 1 ≤ V) (hgMax : gMax α S P = ENNReal.ofReal V)
    (hatt : ∃ t₀ ∈ S, gPointwise α P t₀ = ENNReal.ofReal V) :
    rdpMax α S P = ENNReal.ofReal (Real.log V / (α - 1)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hnn : 0 ≤ Real.log V / (α - 1) := div_nonneg (Real.log_nonneg hV) (sub_pos.mpr hα).le
  have heval : (((α - 1)⁻¹ : ℝ) * ENNReal.log (ENNReal.ofReal V)).toENNReal =
      ENNReal.ofReal (Real.log V / (α - 1)) := by
    rw [ENNReal.log_ofReal_of_pos (zero_lt_one.trans_le hV), ← EReal.coe_mul, ← div_eq_inv_mul,
      show ((Real.log V / (α - 1) : ℝ) : EReal) =
          (ENNReal.ofReal (Real.log V / (α - 1)) : EReal) by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hnn], EReal.toENNReal_coe]
  rw [rdpMax_def]; refine le_antisymm (iSup₂_le fun t ht ↦ ?_) ?_
  · rw [renyiDiv_ofReal hα0 hα.ne', ← gPointwise_def, ← heval]
    exact EReal.toENNReal_le_toENNReal (mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone ((le_iSup₂ (f := fun u _ ↦ gPointwise α P u) t ht).trans_eq
        (gMax_def α S P ▸ hgMax)))
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr (sub_pos.mpr hα).le)))
  · obtain ⟨t₀, ht₀, hpt₀⟩ := hatt
    exact (show renyiDiv (ENNReal.ofReal α) P (shiftMeasure t₀ P) =
        ENNReal.ofReal (Real.log V / (α - 1)) by
      rw [renyiDiv_ofReal hα0 hα.ne', ← gPointwise_def, hpt₀, heval]) ▸
      le_iSup₂ (f := fun u _ ↦ renyiDiv (ENNReal.ofReal α) P (shiftMeasure u P)) t₀ ht₀

private lemma one_le_sup'_gObjUnrestricted (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1) (hα : 1 < α)
    (hp : ∀ j, 0 < p j) (hp_norm : IsNormalizedWeights N r p) (hM : 1 ≤ M) :
    1 ≤ (Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM) (gObjUnrestricted N r α p) := by
  have : IsProbabilityMeasure (discreteNoiseMeasure N r p) :=
    isProbabilityMeasure_discreteNoiseMeasure hN hr0.le hr1 (fun j ↦ (hp j).le) hp_norm
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (gObjUnrestricted N r α p 1) :=
    gPointwise_discreteNoiseMeasure_natCast hr0 hr1 hα hp 1 ▸
      one_le_gPointwise hα (discreteNoiseMeasure N r p) (1 : ℤ)
  exact ((ENNReal.ofReal_le_ofReal_iff (gObjUnrestricted_pos hr0 hr1 α hp 1).le).mp
    (by simpa using h1)).trans
    (Finset.le_sup' (gObjUnrestricted N r α p) (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩))

private lemma gMax_discreteNoiseMeasure_eq_ofReal_sup' (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1)
    (hα : 1 < α) (hp : ∀ j, 0 < p j) (hp_norm : IsNormalizedWeights N r p) (hM : 1 ≤ M) :
    gMax α (discShiftSet (M : ℤ)) (discreteNoiseMeasure N r p) = ENNReal.ofReal
      ((Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM) (gObjUnrestricted N r α p)) := by
  have hp_nn : ∀ j, 0 ≤ p j := fun j ↦ (hp j).le
  have : IsProbabilityMeasure (discreteNoiseMeasure N r p) :=
    isProbabilityMeasure_discreteNoiseMeasure hN hr0.le hr1 hp_nn hp_norm
  set V := (Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM) (gObjUnrestricted N r α p)
  rw [gMax_def]; refine le_antisymm (iSup₂_le fun a ha ↦ ?_) ?_
  · rw [mem_discShiftSet] at ha
    rcases lt_trichotomy a 0 with hneg | rfl | hpos
    · rw [show a = -((-a).toNat : ℤ) by omega,
        gPointwise_discreteNoiseMeasure_neg hN hr0.le hr1 hp_nn hp_norm α,
        gPointwise_discreteNoiseMeasure_natCast hr0 hr1 hα hp]
      exact ENNReal.ofReal_le_ofReal
        (Finset.le_sup' (gObjUnrestricted N r α p) (by rw [Finset.mem_Icc]; omega))
    · rw [gPointwise_zero (zero_lt_one.trans hα).le]
      exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
        (one_le_sup'_gObjUnrestricted hN hr0 hr1 hα hp hp_norm hM)
    · rw [show a = (a.toNat : ℤ) by omega, gPointwise_discreteNoiseMeasure_natCast hr0 hr1 hα hp]
      exact ENNReal.ofReal_le_ofReal
        (Finset.le_sup' (gObjUnrestricted N r α p) (by rw [Finset.mem_Icc]; omega))
  · obtain ⟨t₀, ht₀, hmax⟩ :=
      Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hM) (gObjUnrestricted N r α p)
    rw [show V = gObjUnrestricted N r α p t₀ from hmax,
      ← gPointwise_discreteNoiseMeasure_natCast hr0 hr1 hα hp t₀]
    exact le_iSup₂ (f := fun a _ ↦ gPointwise α (discreteNoiseMeasure N r p) a) (t₀ : ℤ)
      (by rw [Finset.mem_Icc] at ht₀; rw [mem_discShiftSet]; omega)

/-- **Discrete worst-case shift reduction**: for strictly positive normalized weights and $M \ge 1$,
the worst-case Hellinger objective over $\{-M, \dots, M\}$ equals the maximum over
$t \in \{1, \dots, M\}$. -/
theorem gMax_discreteNoiseMeasure_eq_iSup (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1) (hα : 1 < α)
    (hp : ∀ j, 0 < p j) (hp_norm : IsNormalizedWeights N r p) (hM : 1 ≤ M) :
    gMax α (discShiftSet (M : ℤ)) (discreteNoiseMeasure N r p) =
      ⨆ t ∈ Finset.Icc 1 M, ENNReal.ofReal (gObjUnrestricted N r α p t) := by
  rw [gMax_discreteNoiseMeasure_eq_ofReal_sup' hN hr0 hr1 hα hp hp_norm hM,
    iSup_Icc_ofReal_eq_sup' hM]

/-- **Discrete worst-case shift reduction ($M \le 2N + 1$)**: when $1 \le M \le 2N + 1$, the
discrete worst-case Hellinger objective equals the maximum of `gObjFormula` over
$t \in \{1, \dots, M\}$. -/
theorem gMax_discreteNoiseMeasure_eq_iSup_formula (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1)
    (hα : 1 < α) (hp : ∀ j, 0 < p j) (hp_norm : IsNormalizedWeights N r p) (hM : 1 ≤ M)
    (hMN : M ≤ 2 * N + 1) :
    gMax α (discShiftSet (M : ℤ)) (discreteNoiseMeasure N r p) =
      ⨆ t ∈ Finset.Icc 1 M, ENNReal.ofReal (gObjFormula N r α p t) := by
  rw [gMax_discreteNoiseMeasure_eq_iSup hN hr0 hr1 hα hp hp_norm hM]
  exact iSup_congr fun t ↦ iSup_congr fun ht ↦ by
    rw [gObjUnrestricted_eq_gObjFormula hr0 α hp ((Finset.mem_Icc.mp ht).2.trans hMN)]

/-- Real-valued discrete worst-case Hellinger objective over $\{1, \dots, M\}$. -/
theorem gMaxReal_discreteNoiseMeasure_eq_sup' (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1) (hα : 1 < α)
    (hp : ∀ j, 0 < p j) (hp_norm : IsNormalizedWeights N r p) (hM : 1 ≤ M) :
    gMaxReal α (discShiftSet (M : ℤ)) (discreteNoiseMeasure N r p) =
      (Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM) (gObjUnrestricted N r α p) := by
  rw [gMaxReal_def, gMax_discreteNoiseMeasure_eq_ofReal_sup' hN hr0 hr1 hα hp hp_norm hM,
    ENNReal.toReal_ofReal
      (zero_le_one.trans (one_le_sup'_gObjUnrestricted hN hr0 hr1 hα hp hp_norm hM))]

/-- Closed-form discrete worst-case Rényi divergence over $\{-M, \dots, M\}$ for $M \ge 1$. -/
theorem rdpMax_discreteNoiseMeasure_eq_ofReal (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1) (hα : 1 < α)
    (hp : ∀ j, 0 < p j) (hp_norm : IsNormalizedWeights N r p) (hM : 1 ≤ M) :
    rdpMax α (discShiftSet (M : ℤ)) (discreteNoiseMeasure N r p) = ENNReal.ofReal
      (Real.log ((Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM) (gObjUnrestricted N r α p)) /
        (α - 1)) := by
  obtain ⟨t₀, ht₀, hmax⟩ :=
    Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hM) (gObjUnrestricted N r α p)
  refine rdpMax_eq_of_gMax_eq_ofReal hα (one_le_sup'_gObjUnrestricted hN hr0 hr1 hα hp hp_norm hM)
    (gMax_discreteNoiseMeasure_eq_ofReal_sup' hN hr0 hr1 hα hp hp_norm hM)
    ⟨(t₀ : ℤ), by rw [Finset.mem_Icc] at ht₀; rw [mem_discShiftSet]; omega, ?_⟩
  rw [gPointwise_discreteNoiseMeasure_natCast hr0 hr1 hα hp t₀, hmax]

/-- **Exact coincidence of continuous and discrete worst-case Hellinger objectives**: for
sensitivity $s = M\Delta$, the continuous objective over $[-M\Delta, M\Delta]$ equals the discrete
objective over $\{-M, \dots, M\}$ identically in $\mathbf{p}$ and $M$. -/
theorem gMax_continuousNoiseMeasure_eq_discrete (hr0 : 0 < r) (hr1 : r < 1) (hΔ : 0 < Δ)
    (hα : 1 < α) (hp : ∀ j, 0 < p j) (M : ℕ) :
    gMax α (contShiftSet ((M : ℝ) * Δ)) (continuousNoiseMeasure N r Δ p) =
      gMax α (discShiftSet (M : ℤ)) (discreteNoiseMeasure N r p) := by
  rw [gMax_def, gMax_def]; refine le_antisymm (iSup₂_le fun t ht ↦ ?_) (iSup₂_le fun a ha ↦ ?_)
  · rw [mem_contShiftSet] at ht
    rcases ht.2.eq_or_lt with rfl | hlt
    · rw [show ((M : ℝ) * Δ) = (((M : ℤ) : ℝ) * Δ) by simp,
        gPointwise_continuousNoiseMeasure_eq_discrete hr0 hr1 hΔ hα hp (M : ℤ)]
      exact le_iSup₂ (f := fun u _ ↦ gPointwise α (discreteNoiseMeasure N r p) u) (M : ℤ)
        (by rw [mem_discShiftSet]; omega)
    · let m : ℤ := ⌊t / Δ⌋; let θ : ℝ := t / Δ - (m : ℝ)
      have hm_ge : -(M : ℤ) ≤ m :=
        Int.le_floor.mpr (by simpa using (le_div_iff₀ hΔ).mpr (by linarith [ht.1]))
      have hm_lt : m < (M : ℤ) := Int.floor_lt.mpr (by simpa using (div_lt_iff₀ hΔ).mpr hlt)
      rw [show t = ((m : ℝ) + θ) * Δ by dsimp [θ]; field_simp [hΔ.ne']; ring]
      refine (gPointwise_continuousNoiseMeasure_le_max_endpoints hr0 hr1 hΔ hα hp m
        ⟨sub_nonneg.mpr (Int.floor_le (t / Δ)),
          sub_le_iff_le_add'.mpr (Int.lt_floor_add_one (t / Δ)).le⟩).trans ?_
      rw [gPointwise_continuousNoiseMeasure_eq_discrete hr0 hr1 hΔ hα hp m,
        gPointwise_continuousNoiseMeasure_eq_discrete hr0 hr1 hΔ hα hp (m + 1)]
      exact max_le (le_iSup₂ (f := fun u _ ↦ gPointwise α (discreteNoiseMeasure N r p) u) m
          (by rw [mem_discShiftSet]; omega))
        (le_iSup₂ (f := fun u _ ↦ gPointwise α (discreteNoiseMeasure N r p) u) (m + 1)
          (by rw [mem_discShiftSet]; omega))
  · rw [mem_discShiftSet] at ha
    have h1 : -(M : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
    have h2 : (a : ℝ) ≤ (M : ℝ) := by exact_mod_cast ha.2
    rw [← gPointwise_continuousNoiseMeasure_eq_discrete hr0 hr1 hΔ hα hp a]
    exact le_iSup₂ (f := fun u _ ↦ gPointwise α (continuousNoiseMeasure N r Δ p) u) ((a : ℝ) * Δ)
      (by rw [mem_contShiftSet]; exact ⟨by nlinarith, by nlinarith⟩)

/-- **Continuous worst-case shift reduction**: for strictly positive normalized weights and
$s = M\Delta$ ($M \ge 1$), the continuous worst-case Hellinger objective equals the maximum over
$t \in \{1, \dots, M\}$. -/
theorem gMax_continuousNoiseMeasure_eq_iSup (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1) (hΔ : 0 < Δ)
    (hα : 1 < α) (hp : ∀ j, 0 < p j) (hp_norm : IsNormalizedWeights N r p) (hM : 1 ≤ M) :
    gMax α (contShiftSet ((M : ℝ) * Δ)) (continuousNoiseMeasure N r Δ p) =
      ⨆ t ∈ Finset.Icc 1 M, ENNReal.ofReal (gObjUnrestricted N r α p t) := by
  rw [gMax_continuousNoiseMeasure_eq_discrete hr0 hr1 hΔ hα hp M,
    gMax_discreteNoiseMeasure_eq_iSup hN hr0 hr1 hα hp hp_norm hM]

/-- **Continuous worst-case shift reduction ($M \le 2N + 1$)**: specialization to `gObjFormula`
when $1 \le M \le 2N + 1$. -/
theorem gMax_continuousNoiseMeasure_eq_iSup_formula (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1)
    (hΔ : 0 < Δ) (hα : 1 < α) (hp : ∀ j, 0 < p j) (hp_norm : IsNormalizedWeights N r p)
    (hM : 1 ≤ M) (hMN : M ≤ 2 * N + 1) :
    gMax α (contShiftSet ((M : ℝ) * Δ)) (continuousNoiseMeasure N r Δ p) =
      ⨆ t ∈ Finset.Icc 1 M, ENNReal.ofReal (gObjFormula N r α p t) := by
  rw [gMax_continuousNoiseMeasure_eq_discrete hr0 hr1 hΔ hα hp M,
    gMax_discreteNoiseMeasure_eq_iSup_formula hN hr0 hr1 hα hp hp_norm hM hMN]

/-- Real-valued continuous worst-case Hellinger objective over $\{1, \dots, M\}$. -/
theorem gMaxReal_continuousNoiseMeasure_eq_sup' (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1)
    (hΔ : 0 < Δ) (hα : 1 < α) (hp : ∀ j, 0 < p j) (hp_norm : IsNormalizedWeights N r p)
    (hM : 1 ≤ M) :
    gMaxReal α (contShiftSet ((M : ℝ) * Δ)) (continuousNoiseMeasure N r Δ p) =
      (Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM) (gObjUnrestricted N r α p) := by
  rw [gMaxReal_def, gMax_continuousNoiseMeasure_eq_discrete hr0 hr1 hΔ hα hp M, ← gMaxReal_def,
    gMaxReal_discreteNoiseMeasure_eq_sup' hN hr0 hr1 hα hp hp_norm hM]

/-- Closed-form continuous worst-case Rényi divergence over $[-M\Delta, M\Delta]$ for $M \ge 1$. -/
theorem rdpMax_continuousNoiseMeasure_eq_ofReal (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1)
    (hΔ : 0 < Δ) (hα : 1 < α) (hp : ∀ j, 0 < p j) (hp_norm : IsNormalizedWeights N r p)
    (hM : 1 ≤ M) :
    rdpMax α (contShiftSet ((M : ℝ) * Δ)) (continuousNoiseMeasure N r Δ p) = ENNReal.ofReal
      (Real.log ((Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM) (gObjUnrestricted N r α p)) /
        (α - 1)) := by
  obtain ⟨t₀, ht₀, hmax⟩ :=
    Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hM) (gObjUnrestricted N r α p)
  refine rdpMax_eq_of_gMax_eq_ofReal hα (one_le_sup'_gObjUnrestricted hN hr0 hr1 hα hp hp_norm hM)
    (by rw [gMax_continuousNoiseMeasure_eq_discrete hr0 hr1 hΔ hα hp M,
      gMax_discreteNoiseMeasure_eq_ofReal_sup' hN hr0 hr1 hα hp hp_norm hM])
    ⟨(t₀ : ℝ) * Δ, by
      rw [Finset.mem_Icc] at ht₀; rw [mem_contShiftSet]
      have h2 : (t₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast ht₀.2
      exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) M], by nlinarith⟩, ?_⟩
  rw [gPointwise_continuousNoiseMeasure_nat_mul hr0 hr1 hΔ hα hp t₀, hmax]

/-- Exact coincidence of continuous and discrete worst-case Rényi divergences for $M \ge 1$. -/
theorem rdpMax_continuousNoiseMeasure_eq_discrete (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1)
    (hΔ : 0 < Δ) (hα : 1 < α) (hp : ∀ j, 0 < p j) (hp_norm : IsNormalizedWeights N r p)
    (hM : 1 ≤ M) :
    rdpMax α (contShiftSet ((M : ℝ) * Δ)) (continuousNoiseMeasure N r Δ p) =
      rdpMax α (discShiftSet (M : ℤ)) (discreteNoiseMeasure N r p) := by
  rw [rdpMax_continuousNoiseMeasure_eq_ofReal hN hr0 hr1 hΔ hα hp hp_norm hM,
    rdpMax_discreteNoiseMeasure_eq_ofReal hN hr0 hr1 hα hp hp_norm hM]

end WorstCaseShiftReduction

section FiniteDimensionalConvexity

variable {N M : ℕ} {r Δ α C : ℝ} {p : Fin (N + 1) → ℝ}

/-- Finite-dimensional feasibility predicate for the continuous symmetric piecewise-constant noise
family: nonnegative normalized weights satisfying $\mathbb{E}[c(Z)] \le C$. -/
@[nolint defsWithUnderscore]
def IsContFeasibleWeights (N : ℕ) (r Δ : ℝ) (c : ℝ → ℝ) (C : ℝ) (p : Fin (N + 1) → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ IsNormalizedWeights N r p ∧
    IsFeasibleNoise c C (continuousNoiseMeasure N r Δ p)

/-- Unfolding formula for `IsContFeasibleWeights`. -/
lemma isContFeasibleWeights_def (N : ℕ) (r Δ : ℝ) (c : ℝ → ℝ) (C : ℝ) (p : Fin (N + 1) → ℝ) :
    IsContFeasibleWeights N r Δ c C p = ((∀ j, 0 ≤ p j) ∧ IsNormalizedWeights N r p ∧
      IsFeasibleNoise c C (continuousNoiseMeasure N r Δ p)) := by rfl

/-- Characterization of `IsContFeasibleWeights`. -/
@[grind =]
lemma isContFeasibleWeights_iff {c : ℝ → ℝ} :
    IsContFeasibleWeights N r Δ c C p ↔ (∀ j, 0 ≤ p j) ∧ IsNormalizedWeights N r p ∧
      IsFeasibleNoise c C (continuousNoiseMeasure N r Δ p) := by rw [isContFeasibleWeights_def]

/-- Finite-dimensional feasibility predicate for the discrete symmetric noise family: nonnegative
normalized weights satisfying $\mathbb{E}[c(Z)] \le C$. -/
@[nolint defsWithUnderscore]
def IsDiscFeasibleWeights (N : ℕ) (r : ℝ) (c : ℤ → ℝ) (C : ℝ) (p : Fin (N + 1) → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ IsNormalizedWeights N r p ∧ IsFeasibleNoise c C (discreteNoiseMeasure N r p)

/-- Unfolding formula for `IsDiscFeasibleWeights`. -/
lemma isDiscFeasibleWeights_def (N : ℕ) (r : ℝ) (c : ℤ → ℝ) (C : ℝ) (p : Fin (N + 1) → ℝ) :
    IsDiscFeasibleWeights N r c C p = ((∀ j, 0 ≤ p j) ∧ IsNormalizedWeights N r p ∧
      IsFeasibleNoise c C (discreteNoiseMeasure N r p)) := by rfl

/-- Characterization of `IsDiscFeasibleWeights`. -/
@[grind =]
lemma isDiscFeasibleWeights_iff {c : ℤ → ℝ} :
    IsDiscFeasibleWeights N r c C p ↔ (∀ j, 0 ≤ p j) ∧ IsNormalizedWeights N r p ∧
      IsFeasibleNoise c C (discreteNoiseMeasure N r p) := by rw [isDiscFeasibleWeights_def]

/-- Every coordinate of a nonnegative normalized weight vector lies in $[0, 1]$. -/
theorem mem_Icc_of_isNormalizedWeights (hN : 0 < N) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hp : ∀ j, 0 ≤ p j) (hp_norm : IsNormalizedWeights N r p) (j : Fin (N + 1)) :
    p j ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hp j, ?_⟩
  have hsum : HasSum (pcWeight N r p) 1 :=
    isNormalizedWeights_iff.mp hp_norm ▸ hasSum_pcWeight hN hr0 hr1 p
  have hw_eq : pcWeight N r p (j.1 : ℤ) = p j := by
    rcases (Nat.le_of_lt_succ j.2).lt_or_eq with hj_lt | hj_eq
    · rw [pcWeight_of_natAbs_lt r p (by simp [hj_lt])]; exact congrArg p (Fin.ext (by simp))
    · rw [pcWeight_of_le_natAbs r p (by simp [hj_eq])]
      simp only [Int.natAbs_natCast, hj_eq, tsub_self, pow_zero, mul_one]
      exact congrArg p (Fin.ext hj_eq.symm)
  exact hw_eq ▸ hsum.tsum_eq ▸
    hsum.summable.le_tsum (j.1 : ℤ) (fun i _ ↦ pcWeight_nonneg hr0 hp i)

/-- Explicit linear-inequality characterization of `IsContFeasibleWeights` for symmetric costs. -/
theorem isContFeasibleWeights_iff_linear (hN : 0 < N) (hr0 : 0 ≤ r) (hr1 : r < 1) (hΔ : 0 < Δ)
    {c : ℝ → ℝ} (hc_symm : ∀ z, c (-z) = c z) :
    IsContFeasibleWeights N r Δ c C p ↔
      (∀ j, p j ∈ Set.Icc (0 : ℝ) 1) ∧ IsNormalizedWeights N r p ∧
        Integrable c (continuousNoiseMeasure N r Δ p) ∧
        p ⟨0, Nat.zero_lt_succ N⟩ * continuousBinAvg Δ c 0 +
          2 * (∑ j : Fin N,
            if j.1 = 0 then (0 : ℝ) else p j.castSucc * continuousBinAvg Δ c j.1) +
          2 * p ⟨N, Nat.lt_succ_self N⟩ *
            ∑' k : ℕ, r ^ k * continuousBinAvg Δ c (k + N : ℕ) ≤ C := by
  rw [isContFeasibleWeights_iff, isFeasibleNoise_iff]
  exact ⟨fun ⟨hp, hn, _, hi, hc⟩ ↦ ⟨mem_Icc_of_isNormalizedWeights hN hr0 hr1 hp hn, hn, hi,
      expectedCost_continuousNoiseMeasure hN hr0 hΔ hp hc_symm hi ▸ hc⟩,
    fun ⟨hI, hn, hi, hl⟩ ↦ ⟨fun j ↦ (hI j).1, hn,
      isProbabilityMeasure_continuousNoiseMeasure hN hr0 hr1 hΔ (fun j ↦ (hI j).1) hn, hi,
      (expectedCost_continuousNoiseMeasure hN hr0 hΔ (fun j ↦ (hI j).1) hc_symm hi).trans_le hl⟩⟩

/-- Explicit linear-inequality characterization of `IsDiscFeasibleWeights` for symmetric costs. -/
theorem isDiscFeasibleWeights_iff_linear (hN : 0 < N) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {c : ℤ → ℝ} (hc_symm : ∀ i, c (-i) = c i) :
    IsDiscFeasibleWeights N r c C p ↔
      (∀ j, p j ∈ Set.Icc (0 : ℝ) 1) ∧ IsNormalizedWeights N r p ∧
        Integrable c (discreteNoiseMeasure N r p) ∧
        p ⟨0, Nat.zero_lt_succ N⟩ * c 0 +
          2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc * c j.1) +
          2 * p ⟨N, Nat.lt_succ_self N⟩ * ∑' k : ℕ, r ^ k * c (k + N : ℕ) ≤ C := by
  rw [isDiscFeasibleWeights_iff, isFeasibleNoise_iff]
  exact ⟨fun ⟨hp, hn, _, hi, hc⟩ ↦ ⟨mem_Icc_of_isNormalizedWeights hN hr0 hr1 hp hn, hn, hi,
      expectedCost_discreteNoiseMeasure hN hr0 hp hc_symm hi ▸ hc⟩,
    fun ⟨hI, hn, hi, hl⟩ ↦ ⟨fun j ↦ (hI j).1, hn,
      isProbabilityMeasure_discreteNoiseMeasure hN hr0 hr1 (fun j ↦ (hI j).1) hn, hi,
      (expectedCost_discreteNoiseMeasure hN hr0 (fun j ↦ (hI j).1) hc_symm hi).trans_le hl⟩⟩

private lemma isNormalizedWeights_add_smul {a b : ℝ} (hab : a + b = 1) {q : Fin (N + 1) → ℝ}
    (hp : IsNormalizedWeights N r p) (hq : IsNormalizedWeights N r q) :
    IsNormalizedWeights N r (a • p + b • q) := by
  rw [isNormalizedWeights_iff] at hp hq ⊢
  have hsum : (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else (a • p + b • q) j.castSucc) =
      a * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc) +
        b * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else q j.castSucc) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [Pi.add_apply, Pi.smul_apply]
  rw [hsum]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination a * hp + b * hq + hab

/-- Convexity of the finite-dimensional continuous feasible weight set in $\mathbb{R}^{N+1}$. -/
theorem convex_contFeasibleWeights (hr0 : 0 ≤ r) (hΔ : 0 < Δ) (c : ℝ → ℝ) (C : ℝ) :
    Convex ℝ {p : Fin (N + 1) → ℝ | IsContFeasibleWeights N r Δ c C p} :=
  fun p hp q hq a b ha hb hab ↦ by
    rw [mem_ofPred_eq, isContFeasibleWeights_iff] at hp hq ⊢
    refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hp.1 j)) (mul_nonneg hb (hq.1 j)),
      isNormalizedWeights_add_smul hab hp.2.1 hq.2.1, ?_⟩
    rw [show a • p + b • q = fun j ↦ a * p j + b * q j from rfl,
      continuousNoiseMeasure_add_smul hr0 hΔ ha hb hp.1 hq.1]
    exact isFeasibleNoise_convex hp.2.2 hq.2.2 ha hb hab

/-- Convexity of the finite-dimensional discrete feasible weight set in $\mathbb{R}^{N+1}$. -/
theorem convex_discFeasibleWeights (hr0 : 0 ≤ r) (c : ℤ → ℝ) (C : ℝ) :
    Convex ℝ {p : Fin (N + 1) → ℝ | IsDiscFeasibleWeights N r c C p} :=
  fun p hp q hq a b ha hb hab ↦ by
    rw [mem_ofPred_eq, isDiscFeasibleWeights_iff] at hp hq ⊢
    refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hp.1 j)) (mul_nonneg hb (hq.1 j)),
      isNormalizedWeights_add_smul hab hp.2.1 hq.2.1, ?_⟩
    rw [show a • p + b • q = fun j ↦ a * p j + b * q j from rfl,
      discreteNoiseMeasure_add_smul hr0 ha hb hp.1 hq.1]
    exact isFeasibleNoise_convex hp.2.2 hq.2.2 ha hb hab

/-- **Convexity of the finite-dimensional worst-case Hellinger objective in $\mathbf{p}$** on
strictly positive normalized weight vectors for all $\alpha > 1$ and $M \ge 1$. -/
theorem convexOn_sup_gObjUnrestricted (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1) (hα : 1 < α)
    (hM : 1 ≤ M) :
    ConvexOn ℝ {p : Fin (N + 1) → ℝ | (∀ j, 0 < p j) ∧ IsNormalizedWeights N r p}
      (fun p ↦ (Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM) (gObjUnrestricted N r α p)) := by
  have hconv_dom : Convex ℝ {p : Fin (N + 1) → ℝ | (∀ j, 0 < p j) ∧ IsNormalizedWeights N r p} := by
    intro p hp q hq a b ha hb hab
    refine ⟨fun j ↦ ?_, isNormalizedWeights_add_smul hab hp.2 hq.2⟩
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa using hq.1 j
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hp.1 j)) (mul_nonneg hb (hq.1 j).le)
  refine ⟨hconv_dom, fun p hp q hq a b ha hb hab ↦ ?_⟩
  have hpq := hconv_dom hp hq ha hb hab
  have : IsProbabilityMeasure (discreteNoiseMeasure N r p) :=
    isProbabilityMeasure_discreteNoiseMeasure hN hr0.le hr1 (fun j ↦ (hp.1 j).le) hp.2
  have : IsProbabilityMeasure (discreteNoiseMeasure N r q) :=
    isProbabilityMeasure_discreteNoiseMeasure hN hr0.le hr1 (fun j ↦ (hq.1 j).le) hq.2
  dsimp only [smul_eq_mul]
  rw [← gMaxReal_discreteNoiseMeasure_eq_sup' hN hr0 hr1 hα hpq.1 hpq.2 hM,
    ← gMaxReal_discreteNoiseMeasure_eq_sup' hN hr0 hr1 hα hp.1 hp.2 hM,
    ← gMaxReal_discreteNoiseMeasure_eq_sup' hN hr0 hr1 hα hq.1 hq.2 hM,
    show a • p + b • q = fun j ↦ a * p j + b * q j from rfl,
    discreteNoiseMeasure_add_smul hr0.le ha hb (fun j ↦ (hp.1 j).le) (fun j ↦ (hq.1 j).le)]
  exact gMaxReal_convex hα ha hb hab (discShiftSet (M : ℤ))
    (gMax_discreteNoiseMeasure_eq_ofReal_sup' hN hr0 hr1 hα hp.1 hp.2 hM ▸ ENNReal.ofReal_ne_top)
    (gMax_discreteNoiseMeasure_eq_ofReal_sup' hN hr0 hr1 hα hq.1 hq.2 hM ▸ ENNReal.ofReal_ne_top)

/-- **Convexity of the four-term Hellinger objective in $\mathbf{p}$ ($M \le 2N + 1$)** on strictly
positive normalized weight vectors. -/
theorem convexOn_sup_gObjFormula (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1) (hα : 1 < α)
    (hM : 1 ≤ M) (hMN : M ≤ 2 * N + 1) :
    ConvexOn ℝ {p : Fin (N + 1) → ℝ | (∀ j, 0 < p j) ∧ IsNormalizedWeights N r p}
      (fun p ↦ (Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM) (gObjFormula N r α p)) :=
  (convexOn_sup_gObjUnrestricted hN hr0 hr1 hα hM).congr fun _ hp ↦
    Finset.sup'_congr (Finset.nonempty_Icc.mpr hM) rfl fun _ ht ↦
      gObjUnrestricted_eq_gObjFormula hr0 α hp.1 ((Finset.mem_Icc.mp ht).2.trans hMN)

end FiniteDimensionalConvexity

section MinimaxReformulation

variable {N M : ℕ} {r Δ α : ℝ}

private lemma iInf_eq_of_pos_or_top {Feas : (Fin (N + 1) → ℝ) → Prop}
    {F G : (Fin (N + 1) → ℝ) → ℝ≥0∞} (hnn : ∀ p, Feas p → ∀ j, 0 ≤ p j)
    (hpos : ∀ p, Feas p → (∀ j, 0 < p j) → F p = G p)
    (htop : ∀ p, Feas p → (∃ j, p j = 0) → F p = ∞) :
    (⨅ (p) (_ : Feas p), F p) = ⨅ (p) (_ : Feas p ∧ ∀ j, 0 < p j), G p := by
  refine le_antisymm (le_iInf₂ fun p hp ↦ (iInf₂_le p hp.1).trans_eq (hpos p hp.1 hp.2))
    (le_iInf₂ fun p hp ↦ ?_)
  by_cases hgt : ∀ j, 0 < p j
  · exact (iInf₂_le p ⟨hp, hgt⟩).trans_eq (hpos p hp hgt).symm
  · push Not at hgt; obtain ⟨j, hj⟩ := hgt
    rw [htop p hp ⟨j, le_antisymm hj (hnn p hp j)⟩]; exact le_top

private lemma sup'_gObjUnrestricted_eq_formula (hr0 : 0 < r) (α : ℝ) {p : Fin (N + 1) → ℝ}
    (hp : ∀ j, 0 < p j) (hM : 1 ≤ M) (hMN : M ≤ 2 * N + 1) :
    (Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM) (gObjUnrestricted N r α p) =
      (Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM) (gObjFormula N r α p) :=
  Finset.sup'_congr (Finset.nonempty_Icc.mpr hM) rfl fun _ ht ↦
    gObjUnrestricted_eq_gObjFormula hr0 α hp ((Finset.mem_Icc.mp ht).2.trans hMN)

/-- **Continuous minimax Hellinger reformulation** over strictly positive feasible weights. -/
theorem iInf_gMax_contFeasibleWeights_eq (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1) (hΔ : 0 < Δ)
    (hα : 1 < α) (c : ℝ → ℝ) (C : ℝ) (hM : 1 ≤ M) :
    (⨅ (p) (_ : IsContFeasibleWeights N r Δ c C p),
        gMax α (contShiftSet ((M : ℝ) * Δ)) (continuousNoiseMeasure N r Δ p)) =
      ⨅ (p) (_ : IsContFeasibleWeights N r Δ c C p ∧ ∀ j, 0 < p j), ENNReal.ofReal
        ((Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM) (gObjUnrestricted N r α p)) :=
  iInf_eq_of_pos_or_top (fun _ hp ↦ (isContFeasibleWeights_iff.mp hp).1)
    (fun _ hp hpos ↦ (gMax_continuousNoiseMeasure_eq_discrete hr0 hr1 hΔ hα hpos M).trans
      (gMax_discreteNoiseMeasure_eq_ofReal_sup' hN hr0 hr1 hα hpos
        (isContFeasibleWeights_iff.mp hp).2.1 hM))
    (fun _ hp hz ↦ let ⟨hp0, hn, _⟩ := isContFeasibleWeights_iff.mp hp
      gMax_continuousNoiseMeasure_eq_top_of_exists_zero hN hr0 hr1 hΔ hα hp0 hn hz
        (le_mul_of_one_le_left hΔ.le (by exact_mod_cast hM)))

/-- **Continuous minimax Hellinger reformulation ($M \le 2N + 1$)** via `gObjFormula`. -/
theorem iInf_gMax_contFeasibleWeights_eq_formula (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1)
    (hΔ : 0 < Δ) (hα : 1 < α) (c : ℝ → ℝ) (C : ℝ) (hM : 1 ≤ M) (hMN : M ≤ 2 * N + 1) :
    (⨅ (p) (_ : IsContFeasibleWeights N r Δ c C p),
        gMax α (contShiftSet ((M : ℝ) * Δ)) (continuousNoiseMeasure N r Δ p)) =
      ⨅ (p) (_ : IsContFeasibleWeights N r Δ c C p ∧ ∀ j, 0 < p j), ENNReal.ofReal
        ((Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM) (gObjFormula N r α p)) :=
  (iInf_gMax_contFeasibleWeights_eq hN hr0 hr1 hΔ hα c C hM).trans <| iInf_congr fun _ ↦
    iInf_congr fun hp ↦ by rw [sup'_gObjUnrestricted_eq_formula hr0 α hp.2 hM hMN]

/-- **Continuous minimax Rényi divergence reformulation** over positive feasible weights. -/
theorem iInf_rdpMax_contFeasibleWeights_eq (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1) (hΔ : 0 < Δ)
    (hα : 1 < α) (c : ℝ → ℝ) (C : ℝ) (hM : 1 ≤ M) :
    (⨅ (p) (_ : IsContFeasibleWeights N r Δ c C p),
        rdpMax α (contShiftSet ((M : ℝ) * Δ)) (continuousNoiseMeasure N r Δ p)) =
      ⨅ (p) (_ : IsContFeasibleWeights N r Δ c C p ∧ ∀ j, 0 < p j), ENNReal.ofReal
        (Real.log ((Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM)
          (gObjUnrestricted N r α p)) / (α - 1)) :=
  iInf_eq_of_pos_or_top (fun _ hp ↦ (isContFeasibleWeights_iff.mp hp).1)
    (fun _ hp hpos ↦ rdpMax_continuousNoiseMeasure_eq_ofReal hN hr0 hr1 hΔ hα hpos
      (isContFeasibleWeights_iff.mp hp).2.1 hM)
    (fun _ hp hz ↦ let ⟨hp0, hn, _⟩ := isContFeasibleWeights_iff.mp hp
      rdpMax_continuousNoiseMeasure_eq_top_of_exists_zero hN hr0 hr1 hΔ hα hp0 hn hz
        (le_mul_of_one_le_left hΔ.le (by exact_mod_cast hM)))

/-- **Continuous minimax Rényi divergence reformulation ($M \le 2N + 1$)** via `gObjFormula`. -/
theorem iInf_rdpMax_contFeasibleWeights_eq_formula (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1)
    (hΔ : 0 < Δ) (hα : 1 < α) (c : ℝ → ℝ) (C : ℝ) (hM : 1 ≤ M) (hMN : M ≤ 2 * N + 1) :
    (⨅ (p) (_ : IsContFeasibleWeights N r Δ c C p),
        rdpMax α (contShiftSet ((M : ℝ) * Δ)) (continuousNoiseMeasure N r Δ p)) =
      ⨅ (p) (_ : IsContFeasibleWeights N r Δ c C p ∧ ∀ j, 0 < p j), ENNReal.ofReal (Real.log
        ((Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM) (gObjFormula N r α p)) / (α - 1)) :=
  (iInf_rdpMax_contFeasibleWeights_eq hN hr0 hr1 hΔ hα c C hM).trans <| iInf_congr fun _ ↦
    iInf_congr fun hp ↦ by rw [sup'_gObjUnrestricted_eq_formula hr0 α hp.2 hM hMN]

/-- **Discrete minimax Hellinger reformulation** over strictly positive feasible weights. -/
theorem iInf_gMax_discFeasibleWeights_eq (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1) (hα : 1 < α)
    (c : ℤ → ℝ) (C : ℝ) (hM : 1 ≤ M) :
    (⨅ (p) (_ : IsDiscFeasibleWeights N r c C p),
        gMax α (discShiftSet (M : ℤ)) (discreteNoiseMeasure N r p)) =
      ⨅ (p) (_ : IsDiscFeasibleWeights N r c C p ∧ ∀ j, 0 < p j), ENNReal.ofReal
        ((Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM) (gObjUnrestricted N r α p)) :=
  iInf_eq_of_pos_or_top (fun _ hp ↦ (isDiscFeasibleWeights_iff.mp hp).1)
    (fun _ hp hpos ↦ gMax_discreteNoiseMeasure_eq_ofReal_sup' hN hr0 hr1 hα hpos
      (isDiscFeasibleWeights_iff.mp hp).2.1 hM)
    (fun _ hp hz ↦ let ⟨hp0, hn, _⟩ := isDiscFeasibleWeights_iff.mp hp
      gMax_discreteNoiseMeasure_eq_top_of_exists_zero hN hr0 hr1 hα hp0 hn hz
        (by exact_mod_cast hM))

/-- **Discrete minimax Hellinger reformulation ($M \le 2N + 1$)** via `gObjFormula`. -/
theorem iInf_gMax_discFeasibleWeights_eq_formula (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1)
    (hα : 1 < α) (c : ℤ → ℝ) (C : ℝ) (hM : 1 ≤ M) (hMN : M ≤ 2 * N + 1) :
    (⨅ (p) (_ : IsDiscFeasibleWeights N r c C p),
        gMax α (discShiftSet (M : ℤ)) (discreteNoiseMeasure N r p)) =
      ⨅ (p) (_ : IsDiscFeasibleWeights N r c C p ∧ ∀ j, 0 < p j), ENNReal.ofReal
        ((Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM) (gObjFormula N r α p)) :=
  (iInf_gMax_discFeasibleWeights_eq hN hr0 hr1 hα c C hM).trans <| iInf_congr fun _ ↦
    iInf_congr fun hp ↦ by rw [sup'_gObjUnrestricted_eq_formula hr0 α hp.2 hM hMN]

/-- **Discrete minimax Rényi divergence reformulation** over strictly positive feasible weights. -/
theorem iInf_rdpMax_discFeasibleWeights_eq (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1) (hα : 1 < α)
    (c : ℤ → ℝ) (C : ℝ) (hM : 1 ≤ M) :
    (⨅ (p) (_ : IsDiscFeasibleWeights N r c C p),
        rdpMax α (discShiftSet (M : ℤ)) (discreteNoiseMeasure N r p)) =
      ⨅ (p) (_ : IsDiscFeasibleWeights N r c C p ∧ ∀ j, 0 < p j), ENNReal.ofReal (Real.log
        ((Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM) (gObjUnrestricted N r α p)) /
          (α - 1)) :=
  iInf_eq_of_pos_or_top (fun _ hp ↦ (isDiscFeasibleWeights_iff.mp hp).1)
    (fun _ hp hpos ↦ rdpMax_discreteNoiseMeasure_eq_ofReal hN hr0 hr1 hα hpos
      (isDiscFeasibleWeights_iff.mp hp).2.1 hM)
    (fun _ hp hz ↦ let ⟨hp0, hn, _⟩ := isDiscFeasibleWeights_iff.mp hp
      rdpMax_discreteNoiseMeasure_eq_top_of_exists_zero hN hr0 hr1 hα hp0 hn hz
        (by exact_mod_cast hM))

/-- **Discrete minimax Rényi divergence reformulation ($M \le 2N + 1$)** via `gObjFormula`. -/
theorem iInf_rdpMax_discFeasibleWeights_eq_formula (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1)
    (hα : 1 < α) (c : ℤ → ℝ) (C : ℝ) (hM : 1 ≤ M) (hMN : M ≤ 2 * N + 1) :
    (⨅ (p) (_ : IsDiscFeasibleWeights N r c C p),
        rdpMax α (discShiftSet (M : ℤ)) (discreteNoiseMeasure N r p)) =
      ⨅ (p) (_ : IsDiscFeasibleWeights N r c C p ∧ ∀ j, 0 < p j), ENNReal.ofReal (Real.log
        ((Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM) (gObjFormula N r α p)) / (α - 1)) :=
  (iInf_rdpMax_discFeasibleWeights_eq hN hr0 hr1 hα c C hM).trans <| iInf_congr fun _ ↦
    iInf_congr fun hp ↦ by rw [sup'_gObjUnrestricted_eq_formula hr0 α hp.2 hM hMN]

private lemma sum_Icc4_int (a : ℤ) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Icc a (a + 3), f j) = f a + f (a + 1) + f (a + 2) + f (a + 3) := by
  have h1 : Finset.Icc a (a + 3) = insert (a + 3) (Finset.Icc a (a + 2)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h2 : Finset.Icc a (a + 2) = insert (a + 2) (Finset.Icc a (a + 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h3 : Finset.Icc a (a + 1) = insert (a + 1) (Finset.Icc a a) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp),
    h3, Finset.sum_insert (by simp), Finset.Icc_self, Finset.sum_singleton]
  ring

private lemma gObjFormula_N1_four_ge {p : Fin 2 → ℝ} (hp0 : 0 < p 0) (hp1 : 0 < p 1)
    (hp_norm : IsNormalizedWeights 1 (1 / 2) p) (hle : p 1 ≤ 1 / 24) :
    134 + 2697 / 3072 ≤ gObjFormula 1 (1 / 2) 2 p 4 := by
  have hnorm : p 0 = 1 - 4 * p 1 := by
    rw [isNormalizedWeights_iff] at hp_norm
    simp only [Fin.sum_univ_one, Fin.val_zero, ↓reduceIte] at hp_norm
    change p 0 + 2 * 0 + 2 * p 1 / (1 - 1 / 2) = 1 at hp_norm
    norm_num at hp_norm
    linarith
  have h12 : (1 - (2 : ℝ)) = (-1 : ℝ) := by norm_num
  have hrpow_m1 : ∀ x : ℝ, 0 < x → x ^ (-1 : ℝ) = x⁻¹ := fun x hx ↦ by
    rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; simp
  have hval : gObjFormula 1 (1 / 2) 2 p 4 =
      8 / p 1 - 64 + (21129 / 128) * p 1 + p 1 ^ 2 / (64 * p 0) := by
    rw [gObjFormula_def]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    rw [show Finset.Icc (-1 : ℤ) (1 - 4) = ∅ by decide, Finset.sum_empty,
      show Finset.Icc ((1 : ℤ) - 4 + 1) 1 = Finset.Icc (-2) (-2 + 3) by decide,
      sum_Icc4_int (-2),
      show Finset.Icc (-(4 : ℤ) - 1) (-1 - 1) = Finset.Icc (-5) (-5 + 3) by decide,
      sum_Icc4_int (-5)]
    simp only [Int.reduceAdd, Int.reduceNeg, pcWeight_def]
    norm_num [h12]
    rw [hrpow_m1 _ (by positivity), hrpow_m1 _ hp1, hrpow_m1 _ hp0,
      show p 0 ^ 2 = (1 - 4 * p 1) ^ 2 by rw [hnorm]]
    field_simp [hp1.ne', hp0.ne']
    ring
  rw [hval]
  have hsq_nonneg : 0 ≤ p 1 ^ 2 / (64 * p 0) := div_nonneg (sq_nonneg _) (by positivity)
  have hdiff : (8 / p 1 - 64 + (21129 / 128) * p 1) - (134 + 2697 / 3072) =
      ((1 - 24 * p 1) * (24576 - 21129 * p 1)) / (3072 * p 1) := by
    field_simp [hp1.ne']; ring
  have hnum1 : 0 ≤ 1 - 24 * p 1 := by linarith
  have hnum2 : 0 ≤ 24576 - 21129 * p 1 := by linarith
  have hge : 134 + 2697 / 3072 ≤ 8 / p 1 - 64 + (21129 / 128) * p 1 :=
    sub_nonneg.mp (hdiff ▸ div_nonneg (mul_nonneg hnum1 hnum2) (by positivity))
  linarith

private lemma gObjUnrestricted_N1_witness_le {t : ℕ} (ht : t ∈ Finset.Icc 1 4) :
    gObjUnrestricted 1 (1 / 2) 2 (![5 / 6, 1 / 24]) t ≤ 134 + 26331 / 30720 := by
  have hexp : ∀ n : ℕ,
      gObjUnrestricted 1 (1 / 2) 2 (![5 / 6, 1 / 24]) n =
        (![5 / 6, 1 / 24] ⟨1, Nat.lt_succ_self 1⟩ * (1 / 2) / (1 - 1 / 2)) *
          ((1 / 2 : ℝ) ^ ((1 - 2) * (n : ℝ)) + (1 / 2 : ℝ) ^ (2 * (n : ℝ))) +
        ∑ k ∈ Finset.range (n + 3),
          pcWeight 1 (1 / 2) (![5 / 6, 1 / 24]) ((n : ℤ) + (-(n : ℤ) - 1 + (k : ℤ))) ^ (2 : ℝ) *
            pcWeight 1 (1 / 2) (![5 / 6, 1 / 24]) (-(n : ℤ) - 1 + (k : ℤ)) ^ (1 - (2 : ℝ)) := by
    intro n; rw [gObjUnrestricted_def]; congr 1
    have hIcc : Finset.Icc (-(n : ℤ) - ((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) =
        Finset.Icc (-(n : ℤ) - 1) (-(n : ℤ) - 1 + ((n + 3 : ℕ) : ℤ) - 1) := by
      congr 1; omega
    rw [hIcc]
    have hsum : ∀ (a : ℤ) (m : ℕ) (f : ℤ → ℝ),
        (∑ j ∈ Finset.Icc a (a + (m : ℤ) - 1), f j) = ∑ k ∈ Finset.range m, f (a + (k : ℤ)) := by
      intro a m f
      refine Finset.sum_bij (fun j _ ↦ (j - a).toNat) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨a + (k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [show a + (((j - a).toNat : ℕ) : ℤ) = j by omega]
    exact hsum _ _ _
  have hmem : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by rw [Finset.mem_Icc] at ht; omega
  rcases hmem with rfl | rfl | rfl | rfl <;>
    { rw [hexp]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, pcWeight_def]; norm_num }

/-- **Sharpness counterexample for the outer minimax reformulation ($M > 2N + 1$)**: at $N = 1$,
$r = 1/2$, $\Delta = 1$, $\alpha = 2$, and shift bound $M = 4 > 2N + 1 = 3$, all four
`gObjFormula`-based minimax infima over quadratic-cost feasible weights strictly exceed the true
continuous and discrete minimax objectives (witnessed at $C = 1$ discrete and $C = 13/12$
continuous). -/
theorem iInf_formula_ne_counterexample :
    let p_w : Fin 2 → ℝ := ![5 / 6, 1 / 24]
    let c_cont : ℝ → ℝ := fun z ↦ z ^ 2
    let c_disc : ℤ → ℝ := fun i ↦ (i : ℝ) ^ 2
    have hM : 1 ≤ (4 : ℕ) := by decide
    2 * 1 + 1 < 4 ∧
    (⨅ (p) (_ : IsContFeasibleWeights 1 (1 / 2) 1 c_cont (13 / 12) p),
        gMax 2 (contShiftSet ((4 : ℕ) * (1 : ℝ))) (continuousNoiseMeasure 1 (1 / 2) 1 p)) <
      (⨅ (p) (_ : IsContFeasibleWeights 1 (1 / 2) 1 c_cont (13 / 12) p ∧ ∀ j, 0 < p j),
        ENNReal.ofReal ((Finset.Icc 1 4).sup' (Finset.nonempty_Icc.mpr hM)
          (gObjFormula 1 (1 / 2) 2 p))) ∧
    (⨅ (p) (_ : IsContFeasibleWeights 1 (1 / 2) 1 c_cont (13 / 12) p),
        rdpMax 2 (contShiftSet ((4 : ℕ) * (1 : ℝ))) (continuousNoiseMeasure 1 (1 / 2) 1 p)) <
      (⨅ (p) (_ : IsContFeasibleWeights 1 (1 / 2) 1 c_cont (13 / 12) p ∧ ∀ j, 0 < p j),
        ENNReal.ofReal (Real.log ((Finset.Icc 1 4).sup' (Finset.nonempty_Icc.mpr hM)
          (gObjFormula 1 (1 / 2) 2 p)) / (2 - 1))) ∧
    (⨅ (p) (_ : IsDiscFeasibleWeights 1 (1 / 2) c_disc 1 p),
        gMax 2 (discShiftSet (4 : ℤ)) (discreteNoiseMeasure 1 (1 / 2) p)) <
      (⨅ (p) (_ : IsDiscFeasibleWeights 1 (1 / 2) c_disc 1 p ∧ ∀ j, 0 < p j),
        ENNReal.ofReal ((Finset.Icc 1 4).sup' (Finset.nonempty_Icc.mpr hM)
          (gObjFormula 1 (1 / 2) 2 p))) ∧
    (⨅ (p) (_ : IsDiscFeasibleWeights 1 (1 / 2) c_disc 1 p),
        rdpMax 2 (discShiftSet (4 : ℤ)) (discreteNoiseMeasure 1 (1 / 2) p)) <
      (⨅ (p) (_ : IsDiscFeasibleWeights 1 (1 / 2) c_disc 1 p ∧ ∀ j, 0 < p j),
        ENNReal.ofReal (Real.log ((Finset.Icc 1 4).sup' (Finset.nonempty_Icc.mpr hM)
          (gObjFormula 1 (1 / 2) 2 p)) / (2 - 1))) ∧
    (∀ j, 0 < p_w j) ∧ IsNormalizedWeights 1 (1 / 2) p_w := by
  dsimp only
  let p_w : Fin 2 → ℝ := ![5 / 6, 1 / 24]
  let c_cont : ℝ → ℝ := fun z ↦ z ^ 2
  let c_disc : ℤ → ℝ := fun i ↦ (i : ℝ) ^ 2
  have hM : 1 ≤ (4 : ℕ) := by decide
  have hne : (Finset.Icc 1 4).Nonempty := Finset.nonempty_Icc.mpr hM
  have hp_pos : ∀ j : Fin 2, 0 < p_w j := fun j ↦ by fin_cases j <;> norm_num [p_w]
  have hp_nn : ∀ j : Fin 2, 0 ≤ p_w j := fun j ↦ (hp_pos j).le
  have hp_norm : IsNormalizedWeights 1 (1 / 2) p_w := by
    rw [isNormalizedWeights_iff]; simp [p_w]; norm_num
  have htail : tailSqMoment 1 (1 / 2) = 12 := by rw [tailSqMoment_def]; norm_num
  have hp_cont : IsContFeasibleWeights 1 (1 / 2) 1 c_cont (13 / 12) p_w := by
    rw [isContFeasibleWeights_iff, isFeasibleNoise_iff]
    refine ⟨hp_nn, hp_norm, isProbabilityMeasure_continuousNoiseMeasure Nat.one_pos (by norm_num)
      (by norm_num) zero_lt_one hp_nn hp_norm,
      integrable_pow_continuousNoiseMeasure Nat.one_pos (by norm_num) (by norm_num)
        zero_lt_one hp_nn 2, ?_⟩
    have hvar : variance (id : ℝ → ℝ) (continuousNoiseMeasure 1 (1 / 2) 1 p_w) =
        ∫ z : ℝ, c_cont z ∂continuousNoiseMeasure 1 (1 / 2) 1 p_w :=
      variance_of_integral_eq_zero aemeasurable_id
        (integral_id_continuousNoiseMeasure Nat.one_pos (by norm_num) (by norm_num)
          zero_lt_one hp_nn)
    rw [← hvar, variance_continuousNoiseMeasure Nat.one_pos (by norm_num) (by norm_num)
      zero_lt_one hp_nn hp_norm, htail]
    simp [p_w]; norm_num
  have hp_disc : IsDiscFeasibleWeights 1 (1 / 2) c_disc 1 p_w := by
    rw [isDiscFeasibleWeights_iff, isFeasibleNoise_iff]
    refine ⟨hp_nn, hp_norm, isProbabilityMeasure_discreteNoiseMeasure Nat.one_pos (by norm_num)
      (by norm_num) hp_nn hp_norm,
      integrable_pow_discreteNoiseMeasure Nat.one_pos (by norm_num) (by norm_num) hp_nn 2, ?_⟩
    have hvar : variance (Int.cast : ℤ → ℝ) (discreteNoiseMeasure 1 (1 / 2) p_w) =
        ∫ i : ℤ, c_disc i ∂discreteNoiseMeasure 1 (1 / 2) p_w :=
      variance_of_integral_eq_zero (measurable_from_top (f := (Int.cast : ℤ → ℝ))).aemeasurable
        (integral_id_discreteNoiseMeasure Nat.one_pos (by norm_num) (by norm_num) hp_nn)
    rw [← hvar, variance_discreteNoiseMeasure Nat.one_pos (by norm_num) (by norm_num) hp_nn, htail]
    simp [p_w]; norm_num
  have hsup_w : (Finset.Icc 1 4).sup' hne (gObjUnrestricted 1 (1 / 2) 2 p_w) ≤
      134 + 26331 / 30720 :=
    Finset.sup'_le hne _ fun _ ht ↦ gObjUnrestricted_N1_witness_le ht
  have hsup_w_pos : 0 < (Finset.Icc 1 4).sup' hne (gObjUnrestricted 1 (1 / 2) 2 p_w) :=
    lt_of_lt_of_le (gObjUnrestricted_pos (by norm_num) (by norm_num) 2 hp_pos 1)
      (Finset.le_sup' (gObjUnrestricted 1 (1 / 2) 2 p_w) (by decide))
  have hdisc_le_124 : ∀ p : Fin 2 → ℝ,
      IsDiscFeasibleWeights 1 (1 / 2) c_disc 1 p → p 1 ≤ 1 / 24 := by
    intro p hp
    obtain ⟨hp_nn', _, _, _, hcost⟩ := isDiscFeasibleWeights_iff.mp hp
    have hvar : variance (Int.cast : ℤ → ℝ) (discreteNoiseMeasure 1 (1 / 2) p) =
        ∫ i : ℤ, (i : ℝ) ^ 2 ∂discreteNoiseMeasure 1 (1 / 2) p :=
      variance_of_integral_eq_zero (measurable_from_top (f := (Int.cast : ℤ → ℝ))).aemeasurable
        (integral_id_discreteNoiseMeasure Nat.one_pos (by norm_num) (by norm_num) hp_nn')
    rw [← hvar, variance_discreteNoiseMeasure Nat.one_pos (by norm_num) (by norm_num) hp_nn',
      htail] at hcost
    simp only [Fin.sum_univ_one, Fin.val_zero, ↓reduceIte] at hcost
    change 2 * 0 + 2 * p 1 * 12 ≤ 1 at hcost
    linarith
  have hcont_le_124 : ∀ p : Fin 2 → ℝ,
      IsContFeasibleWeights 1 (1 / 2) 1 c_cont (13 / 12) p → p 1 ≤ 1 / 24 := by
    intro p hp
    obtain ⟨hp_nn', hp_norm', _, _, hcost⟩ := isContFeasibleWeights_iff.mp hp
    have hvar : variance (id : ℝ → ℝ) (continuousNoiseMeasure 1 (1 / 2) 1 p) =
        ∫ z : ℝ, z ^ 2 ∂continuousNoiseMeasure 1 (1 / 2) 1 p :=
      variance_of_integral_eq_zero aemeasurable_id
        (integral_id_continuousNoiseMeasure Nat.one_pos (by norm_num) (by norm_num)
          zero_lt_one hp_nn')
    rw [← hvar, variance_continuousNoiseMeasure Nat.one_pos (by norm_num) (by norm_num)
      zero_lt_one hp_nn' hp_norm', htail] at hcost
    simp only [Fin.sum_univ_one, Fin.val_zero, ↓reduceIte] at hcost
    change 1 ^ 2 / 12 + 2 * 1 ^ 2 * 0 + 2 * p 1 * 1 ^ 2 * 12 ≤ 13 / 12 at hcost
    linarith
  have hgap : (134 + 26331 / 30720 : ℝ) < 134 + 2697 / 3072 := by norm_num
  have hlog_gap : Real.log (134 + 26331 / 30720) / (2 - 1) <
      Real.log (134 + 2697 / 3072) / (2 - 1) := by
    have h1 := Real.log_lt_log (by norm_num) hgap; linarith
  have hlog_pos : 0 < Real.log (134 + 2697 / 3072) / (2 - 1) := by
    have h1 := Real.log_pos (by norm_num : (1 : ℝ) < 134 + 2697 / 3072); linarith
  have hg_cont_lb : ENNReal.ofReal (134 + 2697 / 3072) ≤
      ⨅ (p) (_ : IsContFeasibleWeights 1 (1 / 2) 1 c_cont (13 / 12) p ∧ ∀ j, 0 < p j),
        ENNReal.ofReal ((Finset.Icc 1 4).sup' hne (gObjFormula 1 (1 / 2) 2 p)) := by
    refine le_iInf₂ fun p hp ↦ ENNReal.ofReal_le_ofReal ?_
    have hle := hcont_le_124 p hp.1
    have hnorm := (isContFeasibleWeights_iff.mp hp.1).2.1
    exact (gObjFormula_N1_four_ge (hp.2 0) (hp.2 1) hnorm hle).trans
      (Finset.le_sup' (gObjFormula 1 (1 / 2) 2 p) (by decide : 4 ∈ Finset.Icc 1 4))
  have hrdp_cont_lb : ENNReal.ofReal (Real.log (134 + 2697 / 3072) / (2 - 1)) ≤
      ⨅ (p) (_ : IsContFeasibleWeights 1 (1 / 2) 1 c_cont (13 / 12) p ∧ ∀ j, 0 < p j),
        ENNReal.ofReal (Real.log ((Finset.Icc 1 4).sup' hne (gObjFormula 1 (1 / 2) 2 p)) /
          (2 - 1)) := by
    refine le_iInf₂ fun p hp ↦ ENNReal.ofReal_le_ofReal ?_
    have hle := hcont_le_124 p hp.1
    have hnorm := (isContFeasibleWeights_iff.mp hp.1).2.1
    have hf := gObjFormula_N1_four_ge (hp.2 0) (hp.2 1) hnorm hle
    have hsup := hf.trans
      (Finset.le_sup' (gObjFormula 1 (1 / 2) 2 p) (by decide : 4 ∈ Finset.Icc 1 4))
    have hlog := Real.log_le_log (by norm_num) hsup
    linarith
  have hg_disc_lb : ENNReal.ofReal (134 + 2697 / 3072) ≤
      ⨅ (p) (_ : IsDiscFeasibleWeights 1 (1 / 2) c_disc 1 p ∧ ∀ j, 0 < p j),
        ENNReal.ofReal ((Finset.Icc 1 4).sup' hne (gObjFormula 1 (1 / 2) 2 p)) := by
    refine le_iInf₂ fun p hp ↦ ENNReal.ofReal_le_ofReal ?_
    have hle := hdisc_le_124 p hp.1
    have hnorm := (isDiscFeasibleWeights_iff.mp hp.1).2.1
    exact (gObjFormula_N1_four_ge (hp.2 0) (hp.2 1) hnorm hle).trans
      (Finset.le_sup' (gObjFormula 1 (1 / 2) 2 p) (by decide : 4 ∈ Finset.Icc 1 4))
  have hrdp_disc_lb : ENNReal.ofReal (Real.log (134 + 2697 / 3072) / (2 - 1)) ≤
      ⨅ (p) (_ : IsDiscFeasibleWeights 1 (1 / 2) c_disc 1 p ∧ ∀ j, 0 < p j),
        ENNReal.ofReal (Real.log ((Finset.Icc 1 4).sup' hne (gObjFormula 1 (1 / 2) 2 p)) /
          (2 - 1)) := by
    refine le_iInf₂ fun p hp ↦ ENNReal.ofReal_le_ofReal ?_
    have hle := hdisc_le_124 p hp.1
    have hnorm := (isDiscFeasibleWeights_iff.mp hp.1).2.1
    have hf := gObjFormula_N1_four_ge (hp.2 0) (hp.2 1) hnorm hle
    have hsup := hf.trans
      (Finset.le_sup' (gObjFormula 1 (1 / 2) 2 p) (by decide : 4 ∈ Finset.Icc 1 4))
    have hlog := Real.log_le_log (by norm_num) hsup
    linarith
  have hg_cont_ub :
      (⨅ (p) (_ : IsContFeasibleWeights 1 (1 / 2) 1 c_cont (13 / 12) p),
          gMax 2 (contShiftSet ((4 : ℕ) * (1 : ℝ))) (continuousNoiseMeasure 1 (1 / 2) 1 p)) ≤
        ENNReal.ofReal (134 + 26331 / 30720) := by
    refine (iInf₂_le p_w hp_cont).trans ?_
    rw [gMax_continuousNoiseMeasure_eq_discrete (by norm_num) (by norm_num) zero_lt_one
        one_lt_two hp_pos 4,
      gMax_discreteNoiseMeasure_eq_ofReal_sup' Nat.one_pos (by norm_num) (by norm_num) one_lt_two
        hp_pos hp_norm hM]
    exact ENNReal.ofReal_le_ofReal hsup_w
  have hrdp_cont_ub :
      (⨅ (p) (_ : IsContFeasibleWeights 1 (1 / 2) 1 c_cont (13 / 12) p),
          rdpMax 2 (contShiftSet ((4 : ℕ) * (1 : ℝ))) (continuousNoiseMeasure 1 (1 / 2) 1 p)) ≤
        ENNReal.ofReal (Real.log (134 + 26331 / 30720) / (2 - 1)) := by
    refine (iInf₂_le p_w hp_cont).trans ?_
    rw [rdpMax_continuousNoiseMeasure_eq_ofReal Nat.one_pos (by norm_num) (by norm_num)
      zero_lt_one one_lt_two hp_pos hp_norm hM]
    exact ENNReal.ofReal_le_ofReal (by
      have hlog := Real.log_le_log hsup_w_pos hsup_w; linarith)
  have hg_disc_ub :
      (⨅ (p) (_ : IsDiscFeasibleWeights 1 (1 / 2) c_disc 1 p),
          gMax 2 (discShiftSet (4 : ℤ)) (discreteNoiseMeasure 1 (1 / 2) p)) ≤
        ENNReal.ofReal (134 + 26331 / 30720) := by
    refine (iInf₂_le p_w hp_disc).trans ?_
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl,
      gMax_discreteNoiseMeasure_eq_ofReal_sup' Nat.one_pos (by norm_num) (by norm_num) one_lt_two
        hp_pos hp_norm hM]
    exact ENNReal.ofReal_le_ofReal hsup_w
  have hrdp_disc_ub :
      (⨅ (p) (_ : IsDiscFeasibleWeights 1 (1 / 2) c_disc 1 p),
          rdpMax 2 (discShiftSet (4 : ℤ)) (discreteNoiseMeasure 1 (1 / 2) p)) ≤
        ENNReal.ofReal (Real.log (134 + 26331 / 30720) / (2 - 1)) := by
    refine (iInf₂_le p_w hp_disc).trans ?_
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl,
      rdpMax_discreteNoiseMeasure_eq_ofReal Nat.one_pos (by norm_num) (by norm_num) one_lt_two
        hp_pos hp_norm hM]
    exact ENNReal.ofReal_le_ofReal (by
      have hlog := Real.log_le_log hsup_w_pos hsup_w; linarith)
  refine ⟨by omega,
    hg_cont_ub.trans_lt (((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hgap).trans_le
      hg_cont_lb),
    hrdp_cont_ub.trans_lt (((ENNReal.ofReal_lt_ofReal_iff hlog_pos).mpr hlog_gap).trans_le
      hrdp_cont_lb),
    hg_disc_ub.trans_lt (((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hgap).trans_le
      hg_disc_lb),
    hrdp_disc_ub.trans_lt (((ENNReal.ofReal_lt_ofReal_iff hlog_pos).mpr hlog_gap).trans_le
      hrdp_disc_lb),
    hp_pos, hp_norm⟩

end MinimaxReformulation

section ScaleInvariance

variable {N m : ℕ} {r Δ α : ℝ} {p : Fin (N + 1) → ℝ}

/-- Normalized continuous variance identity ($\text{Var}(Z) / \Delta^2$ is independent of
$\Delta$). -/
theorem variance_continuousNoiseMeasure_div_sq (hN : 0 < N) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hΔ : 0 < Δ) (hp : ∀ j, 0 ≤ p j) (hp_norm : IsNormalizedWeights N r p) :
    variance (id : ℝ → ℝ) (continuousNoiseMeasure N r Δ p) / Δ ^ 2 =
      1 / 12 + 2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc * (j.1 : ℝ) ^ 2) +
        2 * p ⟨N, Nat.lt_succ_self N⟩ * tailSqMoment N r := by
  rw [variance_continuousNoiseMeasure hN hr0 hr1 hΔ hp hp_norm]; field_simp [hΔ.ne']

/-- For $\Delta = s / m$ ($m \ge 1$, $s > 0$), quadratic-cost feasibility depends on $(\sigma, s)$
solely through $(\sigma / s)^2$. -/
theorem isContFeasibleWeights_sq_div_iff (hN : 0 < N) (hr0 : 0 ≤ r) (hr1 : r < 1) (hm : 1 ≤ m)
    {s : ℝ} (hs : 0 < s) (σ : ℝ) :
    IsContFeasibleWeights N r (s / (m : ℝ)) (fun z ↦ z ^ 2) (σ ^ 2) p ↔
      (∀ j, 0 ≤ p j) ∧ IsNormalizedWeights N r p ∧
        1 / 12 + 2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc * (j.1 : ℝ) ^ 2) +
          2 * p ⟨N, Nat.lt_succ_self N⟩ * tailSqMoment N r ≤ (m : ℝ) ^ 2 * (σ / s) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔ : 0 < s / (m : ℝ) := div_pos hs hm_pos
  rw [isContFeasibleWeights_iff, isFeasibleNoise_iff]
  refine ⟨fun ⟨hp, hn, _, _, hc⟩ ↦ ⟨hp, hn, ?_⟩, fun ⟨hp, hn, hb⟩ ↦ ⟨hp, hn,
    isProbabilityMeasure_continuousNoiseMeasure hN hr0 hr1 hΔ hp hn,
    integrable_pow_continuousNoiseMeasure hN hr0 hr1 hΔ hp 2, ?_⟩⟩
  · have hvar : variance (id : ℝ → ℝ) (continuousNoiseMeasure N r (s / (m : ℝ)) p) =
        ∫ z, z ^ 2 ∂continuousNoiseMeasure N r (s / (m : ℝ)) p :=
      variance_of_integral_eq_zero aemeasurable_id
        (integral_id_continuousNoiseMeasure hN hr0 hr1 hΔ hp)
    rw [← variance_continuousNoiseMeasure_div_sq hN hr0 hr1 hΔ hp hn, hvar,
      div_le_iff₀ (sq_pos_of_pos hΔ)]
    exact hc.trans_eq (by field_simp [hs.ne', hm_pos.ne'])
  · have hvar : variance (id : ℝ → ℝ) (continuousNoiseMeasure N r (s / (m : ℝ)) p) =
        ∫ z, z ^ 2 ∂continuousNoiseMeasure N r (s / (m : ℝ)) p :=
      variance_of_integral_eq_zero aemeasurable_id
        (integral_id_continuousNoiseMeasure hN hr0 hr1 hΔ hp)
    exact hvar ▸ ((div_le_iff₀ (sq_pos_of_pos hΔ)).mp
      ((variance_continuousNoiseMeasure_div_sq hN hr0 hr1 hΔ hp hn).trans_le hb)).trans_eq
      (by field_simp [hs.ne', hm_pos.ne'])

private lemma contFeasibleWeights_sq_iff_of_div_eq (hN : 0 < N) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hm : 1 ≤ m) {s₁ s₂ σ₁ σ₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hratio : σ₁ / s₁ = σ₂ / s₂)
    (p : Fin (N + 1) → ℝ) :
    IsContFeasibleWeights N r (s₁ / (m : ℝ)) (fun z ↦ z ^ 2) (σ₁ ^ 2) p ↔
      IsContFeasibleWeights N r (s₂ / (m : ℝ)) (fun z ↦ z ^ 2) (σ₂ ^ 2) p := by
  rw [isContFeasibleWeights_sq_div_iff hN hr0 hr1 hm hs₁ σ₁,
    isContFeasibleWeights_sq_div_iff hN hr0 hr1 hm hs₂ σ₂, hratio]

/-- Whenever $\sigma_1 / s_1 = \sigma_2 / s_2$ ($s_1, s_2 > 0$, $m \ge 1$), the quadratic-cost
feasible weight sets at $\Delta_1 = s_1 / m$ and $\Delta_2 = s_2 / m$ coincide. -/
theorem contFeasibleWeights_sq_eq_of_div_eq (hN : 0 < N) (hr0 : 0 ≤ r) (hr1 : r < 1) (hm : 1 ≤ m)
    {s₁ s₂ σ₁ σ₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hratio : σ₁ / s₁ = σ₂ / s₂) :
    {p | IsContFeasibleWeights N r (s₁ / (m : ℝ)) (fun z ↦ z ^ 2) (σ₁ ^ 2) p} =
      {p | IsContFeasibleWeights N r (s₂ / (m : ℝ)) (fun z ↦ z ^ 2) (σ₂ ^ 2) p} :=
  Set.ext (contFeasibleWeights_sq_iff_of_div_eq hN hr0 hr1 hm hs₁ hs₂ hratio)

/-- **Scale invariance of the optimal Hellinger objective in $\sigma / s$** at $\Delta = s / m$. -/
theorem iInf_gMax_contFeasibleWeights_sq_eq_of_div_eq (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1)
    (hα : 1 < α) (hm : 1 ≤ m) {s₁ s₂ σ₁ σ₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hratio : σ₁ / s₁ = σ₂ / s₂) :
    (⨅ (p) (_ : IsContFeasibleWeights N r (s₁ / (m : ℝ)) (fun z ↦ z ^ 2) (σ₁ ^ 2) p),
        gMax α (contShiftSet s₁) (continuousNoiseMeasure N r (s₁ / (m : ℝ)) p)) =
      ⨅ (p) (_ : IsContFeasibleWeights N r (s₂ / (m : ℝ)) (fun z ↦ z ^ 2) (σ₂ ^ 2) p),
        gMax α (contShiftSet s₂) (continuousNoiseMeasure N r (s₂ / (m : ℝ)) p) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show contShiftSet s₁ = contShiftSet ((m : ℝ) * (s₁ / (m : ℝ))) by
      rw [mul_div_cancel₀ _ hm_pos.ne'],
    show contShiftSet s₂ = contShiftSet ((m : ℝ) * (s₂ / (m : ℝ))) by
      rw [mul_div_cancel₀ _ hm_pos.ne'],
    iInf_gMax_contFeasibleWeights_eq hN hr0 hr1 (div_pos hs₁ hm_pos) hα _ _ hm,
    iInf_gMax_contFeasibleWeights_eq hN hr0 hr1 (div_pos hs₂ hm_pos) hα _ _ hm]
  exact iInf_congr fun p ↦ iInf_congr_Prop (and_congr_left'
    (contFeasibleWeights_sq_iff_of_div_eq hN hr0.le hr1 hm hs₁ hs₂ hratio p)) fun _ ↦ rfl

/-- **Scale invariance of the optimal Rényi divergence in $\sigma / s$** at $\Delta = s / m$. -/
theorem iInf_rdpMax_contFeasibleWeights_sq_eq_of_div_eq (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1)
    (hα : 1 < α) (hm : 1 ≤ m) {s₁ s₂ σ₁ σ₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hratio : σ₁ / s₁ = σ₂ / s₂) :
    (⨅ (p) (_ : IsContFeasibleWeights N r (s₁ / (m : ℝ)) (fun z ↦ z ^ 2) (σ₁ ^ 2) p),
        rdpMax α (contShiftSet s₁) (continuousNoiseMeasure N r (s₁ / (m : ℝ)) p)) =
      ⨅ (p) (_ : IsContFeasibleWeights N r (s₂ / (m : ℝ)) (fun z ↦ z ^ 2) (σ₂ ^ 2) p),
        rdpMax α (contShiftSet s₂) (continuousNoiseMeasure N r (s₂ / (m : ℝ)) p) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show contShiftSet s₁ = contShiftSet ((m : ℝ) * (s₁ / (m : ℝ))) by
      rw [mul_div_cancel₀ _ hm_pos.ne'],
    show contShiftSet s₂ = contShiftSet ((m : ℝ) * (s₂ / (m : ℝ))) by
      rw [mul_div_cancel₀ _ hm_pos.ne'],
    iInf_rdpMax_contFeasibleWeights_eq hN hr0 hr1 (div_pos hs₁ hm_pos) hα _ _ hm,
    iInf_rdpMax_contFeasibleWeights_eq hN hr0 hr1 (div_pos hs₂ hm_pos) hα _ _ hm]
  exact iInf_congr fun p ↦ iInf_congr_Prop (and_congr_left'
    (contFeasibleWeights_sq_iff_of_div_eq hN hr0.le hr1 hm hs₁ hs₂ hratio p)) fun _ ↦ rfl

/-- Rescaling $(\sigma, s) \mapsto (\kappa \sigma, \kappa s)$ ($\kappa > 0$) preserves the
quadratic-cost continuous feasible weight set at $\Delta = s / m$. -/
theorem contFeasibleWeights_sq_scale_invariant (hN : 0 < N) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hm : 1 ≤ m) {s σ κ : ℝ} (hs : 0 < s) (hκ : 0 < κ) :
    {p | IsContFeasibleWeights N r ((κ * s) / (m : ℝ)) (fun z ↦ z ^ 2) ((κ * σ) ^ 2) p} =
      {p | IsContFeasibleWeights N r (s / (m : ℝ)) (fun z ↦ z ^ 2) (σ ^ 2) p} :=
  contFeasibleWeights_sq_eq_of_div_eq hN hr0 hr1 hm (mul_pos hκ hs) hs (mul_div_mul_left σ s hκ.ne')

/-- Rescaling $(\sigma, s) \mapsto (\kappa \sigma, \kappa s)$ ($\kappa > 0$) preserves the optimal
minimax Rényi divergence under quadratic cost at $\Delta = s / m$. -/
theorem iInf_rdpMax_contFeasibleWeights_sq_scale_invariant (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1)
    (hα : 1 < α) (hm : 1 ≤ m) {s σ κ : ℝ} (hs : 0 < s) (hκ : 0 < κ) :
    (⨅ (p) (_ : IsContFeasibleWeights N r ((κ * s) / (m : ℝ)) (fun z ↦ z ^ 2) ((κ * σ) ^ 2) p),
        rdpMax α (contShiftSet (κ * s)) (continuousNoiseMeasure N r ((κ * s) / (m : ℝ)) p)) =
      ⨅ (p) (_ : IsContFeasibleWeights N r (s / (m : ℝ)) (fun z ↦ z ^ 2) (σ ^ 2) p),
        rdpMax α (contShiftSet s) (continuousNoiseMeasure N r (s / (m : ℝ)) p) :=
  iInf_rdpMax_contFeasibleWeights_sq_eq_of_div_eq hN hr0 hr1 hα hm (mul_pos hκ hs) hs
    (mul_div_mul_left σ s hκ.ne')

/-- Concrete intended-domain non-vacuity witness ($N = 1$, $r = 1/2$, $m = 2$, $s = 2$,
$\sigma = 3$, $\alpha = 2$, $\mathbf{p} = (1/3, 1/6)$). -/
lemma exists_convex_optimization_scale_witness :
    ∃ p : Fin 2 → ℝ, (∀ j, 0 < p j) ∧
      IsContFeasibleWeights 1 (1 / 2) (2 / (2 : ℕ)) (fun z ↦ z ^ 2) (3 ^ 2) p ∧
      IsDiscFeasibleWeights 1 (1 / 2) (fun i : ℤ ↦ (i : ℝ) ^ 2) (3 ^ 2) p ∧
      (⨅ (q) (_ : IsContFeasibleWeights 1 (1 / 2) (2 / (2 : ℕ)) (fun z ↦ z ^ 2) (3 ^ 2) q),
          rdpMax 2 (contShiftSet 2) (continuousNoiseMeasure 1 (1 / 2) (2 / (2 : ℕ)) q)) < ∞ := by
  let p : Fin 2 → ℝ := ![1 / 3, 1 / 6]
  have hp_pos : ∀ j : Fin 2, 0 < p j := fun j ↦ by fin_cases j <;> norm_num [p]
  have hp_nn : ∀ j : Fin 2, 0 ≤ p j := fun j ↦ (hp_pos j).le
  have hp_norm : IsNormalizedWeights 1 (1 / 2) p := by
    rw [isNormalizedWeights_iff]; simp [p]; norm_num
  have hp_cont : IsContFeasibleWeights 1 (1 / 2) (2 / (2 : ℕ)) (fun z ↦ z ^ 2) (3 ^ 2) p := by
    rw [isContFeasibleWeights_sq_div_iff Nat.one_pos (by norm_num) (by norm_num) (by omega)
      zero_lt_two 3]; refine ⟨hp_nn, hp_norm, ?_⟩; rw [tailSqMoment_def]; simp [p]; norm_num
  have hp_disc : IsDiscFeasibleWeights 1 (1 / 2) (fun i : ℤ ↦ (i : ℝ) ^ 2) (3 ^ 2) p := by
    rw [isDiscFeasibleWeights_iff, isFeasibleNoise_iff]
    refine ⟨hp_nn, hp_norm, isProbabilityMeasure_discreteNoiseMeasure Nat.one_pos (by norm_num)
      (by norm_num) hp_nn hp_norm, integrable_pow_discreteNoiseMeasure Nat.one_pos (by norm_num)
      (by norm_num) hp_nn 2, ?_⟩
    rw [(variance_of_integral_eq_zero (measurable_from_top (f := (Int.cast : ℤ → ℝ))).aemeasurable
        (integral_id_discreteNoiseMeasure Nat.one_pos (by norm_num) (by norm_num) hp_nn)).symm,
      variance_discreteNoiseMeasure Nat.one_pos (by norm_num) (by norm_num) hp_nn, tailSqMoment_def]
    simp [p]; norm_num
  refine ⟨p, hp_pos, hp_cont, hp_disc, (iInf₂_le p hp_cont).trans_lt ?_⟩
  rw [show contShiftSet (2 : ℝ) = contShiftSet (((2 : ℕ) : ℝ) * (2 / (2 : ℕ))) by norm_num,
    rdpMax_continuousNoiseMeasure_eq_ofReal Nat.one_pos (by norm_num) (by norm_num) (by norm_num)
      one_lt_two hp_pos hp_norm (by omega : 1 ≤ 2)]; exact ENNReal.ofReal_lt_top

end ScaleInvariance

end Papers.arxiv_2504_14730
