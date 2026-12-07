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

public import Papers.arxiv_2504_14730.DistributionFamilies

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Measure

/-!
# Closed-Form Hellinger Objective Evaluation and Piecewise-Linearity

This module formalizes the pointwise Hellinger integral analysis from Section 3.2 (Eq. (24)
`eq:obj-func`), Section 4 (`main.tex:868`), and Appendix C (`proof:thm-rdp-obj`,
`main.tex:1044-1134`) of Gilani et al. (`arXiv:2504.14730v2`), together with the validity range
$t \le 2N + 1$ of Eq. (24) and a sharpness counterexample for $t > 2N + 1$.

## Main declarations

- `not_ac_discreteNoiseMeasure_shift_of_exists_zero`,
  `gPointwise_discreteNoiseMeasure_eq_top_of_exists_zero`,
  `gMax_discreteNoiseMeasure_eq_top_of_exists_zero`,
  `rdpMax_discreteNoiseMeasure_eq_top_of_exists_zero`,
  `not_ac_continuousNoiseMeasure_shift_of_exists_zero`,
  `gPointwise_continuousNoiseMeasure_eq_top_of_exists_zero`,
  `gMax_continuousNoiseMeasure_eq_top_of_exists_zero`,
  `rdpMax_continuousNoiseMeasure_eq_top_of_exists_zero`: boundary zero singularity ($p_j = 0$).
- `summable_pcWeight_rpow_mul`, `gPointwise_discreteNoiseMeasure_eq_tsum`,
  `gPointwise_continuousNoiseMeasure_affine_interp`, `gPointwise_continuousNoiseMeasure_int_mul`,
  `gPointwise_continuousNoiseMeasure_eq_discrete`,
  `gPointwise_continuousNoiseMeasure_le_max_endpoints`: affine interpolation and endpoint bounds.
- `tsum_pcWeight_rpow_eq_gObjUnrestricted`, `gObjUnrestricted_pos`,
  `gPointwise_discreteNoiseMeasure_natCast`, `gPointwise_continuousNoiseMeasure_nat_mul`,
  `gObjUnrestricted_eq_gObjFormula`, `gObjUnrestricted_eq_gObjFormulaFin`,
  `gObjFormula_gt_gObjUnrestricted_counterexample`: closed-form sum and $t > 2N + 1$ witness.

## Source correspondence

- Boundary zero singularity (`main.tex:868`): `gPointwise_*_eq_top_of_exists_zero`,
  `gMax_*_eq_top_of_exists_zero`, `rdpMax_*_eq_top_of_exists_zero`.
- Appendix C piecewise-linear derivation (`proof:thm-rdp-obj`, `main.tex:1044-1090`):
  `gPointwise_discreteNoiseMeasure_eq_tsum`, `gPointwise_continuousNoiseMeasure_affine_interp`,
  `gPointwise_continuousNoiseMeasure_eq_discrete`,
  `gPointwise_continuousNoiseMeasure_le_max_endpoints`.
- Appendix C geometric-tail summation & Section 3.2 objective (`main.tex:525-530, 1091-1134`,
  Eq. (24) `eq:obj-func`): `tsum_pcWeight_rpow_eq_gObjUnrestricted`,
  `gObjUnrestricted_eq_gObjFormula`, `gObjUnrestricted_eq_gObjFormulaFin`.

## Formalization notes

In `arXiv:2504.14730v2`, the Theorem 3.6 objective formula (`main.tex:526-528`) and Appendix C
(`main.tex:1103-1105`, `1118-1121`, `1127-1134`) split $\sum_{j = -t - N}^{N} w_{t+j}^\alpha
w_j^{1-\alpha}$ (`main.tex:1101`, `gObjUnrestricted`) into $[-t - N, -N - 1]$, $[-N, N - t]$, and
$[N - t + 1, N]$ (`gObjFormula`). When $t \le 2N + 1$, these intervals partition $[-t - N, N]$
(`gObjUnrestricted_eq_gObjFormula`). When $t > 2N + 1$, $N - t + 1 \le -N - 1$, so $[-t - N,
-N - 1]$ and $[N - t + 1, N]$ overlap and indices $j < -N$ in $[N - t + 1, N]$ violate $|j| \le N$;
see `gObjFormula_gt_gObjUnrestricted_counterexample` ($N = 1, r = 1/2, \Delta = 1, \alpha = 2,
\mathbf{p} = (1/3, 1/6), s = 4, t = 4$), where `gObjFormula` exceeds `gObjUnrestricted` by $1/12$.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2504_14730

section BoundaryZeroSingularity

private lemma exists_step_transition (Q : ℕ → Prop) (h0 : ¬ Q 0) (hex : ∃ m, Q m) :
    ∃ m : ℕ, ¬ Q m ∧ Q (m + 1) := by
  classical
  have hspec := Nat.find_spec hex
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (fun h : Nat.find hex = 0 ↦ h0 (h ▸ hspec))
  rw [hm'] at hspec
  exact ⟨m', Nat.find_min hex (by omega), hspec⟩

private lemma exists_pos_pcWeight_shift_zero {N : ℕ} (hN : 0 < N) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) (hp_norm : IsNormalizedWeights N r p)
    (hzero : ∃ j, p j = 0) {a : ℤ} (ha : a ≠ 0) :
    ∃ k : ℤ, 0 < pcWeight N r p k ∧ pcWeight N r p (k - a) = 0 := by
  classical
  have ha_abs : 1 ≤ a.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr ha)
  have hstep_ge : ∀ k₀ b : ℤ, b.natAbs = a.natAbs →
      N ≤ (k₀ + ((k₀.natAbs + N + 1 : ℕ) : ℤ) * b).natAbs := fun k₀ b hb ↦ by
    have hmul : k₀.natAbs + N + 1 ≤ (((k₀.natAbs + N + 1 : ℕ) : ℤ) * b).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, hb]; exact Nat.le_mul_of_pos_right _ ha_abs
    omega
  by_cases hpN : p ⟨N, Nat.lt_succ_self N⟩ = 0
  · have hsum : HasSum (pcWeight N r p) 1 :=
      isNormalizedWeights_iff.mp hp_norm ▸ hasSum_pcWeight hN hr0.le hr1 p
    have ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, 0 < pcWeight N r p k₀ := by
      by_contra! hle
      exact zero_ne_one (hasSum_zero.unique
        ((funext fun i ↦ le_antisymm (hle i) (pcWeight_nonneg hr0.le hp i)) ▸ hsum))
    obtain ⟨m, hm_ne, hm_eq⟩ := exists_step_transition
      (fun m : ℕ ↦ pcWeight N r p (k₀ + (m : ℤ) * (-a)) = 0) (by simpa using hk₀.ne')
      ⟨k₀.natAbs + N + 1, by
        rw [pcWeight_of_le_natAbs r p (hstep_ge k₀ (-a) (Int.natAbs_neg a)), hpN, zero_mul]⟩
    refine ⟨k₀ + (m : ℤ) * (-a), lt_of_le_of_ne (pcWeight_nonneg hr0.le hp _) (Ne.symm hm_ne), ?_⟩
    rw [show k₀ + (m : ℤ) * (-a) - a = k₀ + ((m + 1 : ℕ) : ℤ) * (-a) by push_cast; ring, hm_eq]
  · have hpN_pos : 0 < p ⟨N, Nat.lt_succ_self N⟩ :=
      lt_of_le_of_ne (hp ⟨N, Nat.lt_succ_self N⟩) (Ne.symm hpN)
    obtain ⟨j₀, hj₀⟩ := hzero
    have hj₀_lt : j₀.1 < N := (Nat.le_of_lt_succ j₀.2).lt_or_eq.resolve_right fun heq ↦
      hpN ((congrArg p (Fin.ext heq)).symm.trans hj₀)
    have hk₀_zero : pcWeight N r p (j₀.1 : ℤ) = 0 := by
      rw [pcWeight_of_natAbs_lt r p (by simp [hj₀_lt])]
      exact (congrArg p (Fin.ext (by simp))).trans hj₀
    obtain ⟨m, hm_not, hm_pos⟩ := exists_step_transition
      (fun m : ℕ ↦ 0 < pcWeight N r p ((j₀.1 : ℤ) + (m : ℤ) * a)) (by simp [hk₀_zero])
      ⟨(j₀.1 : ℤ).natAbs + N + 1, by
        rw [pcWeight_of_le_natAbs r p (hstep_ge (j₀.1 : ℤ) a rfl)]
        exact mul_pos hpN_pos (pow_pos hr0 _)⟩
    refine ⟨(j₀.1 : ℤ) + ((m + 1 : ℕ) : ℤ) * a, hm_pos, ?_⟩
    rw [show (j₀.1 : ℤ) + ((m + 1 : ℕ) : ℤ) * a - a = (j₀.1 : ℤ) + (m : ℤ) * a by push_cast; ring]
    exact le_antisymm (not_lt.mp hm_not) (pcWeight_nonneg hr0.le hp _)

private lemma gMax_eq_top_of_gPointwise {Z : Type*} [MeasurableSpace Z] [Add Z] {α : ℝ}
    {S : Set Z} {P : Measure Z} {t : Z} (ht : t ∈ S) (hg : gPointwise α P t = ∞) :
    gMax α S P = ∞ :=
  eq_top_iff.mpr (gMax_def α S P ▸ hg.symm.trans_le (le_iSup₂ (f := fun u _ ↦ gPointwise α P u)
    t ht))

private lemma rdpMax_eq_top_of_gPointwise {Z : Type*} [MeasurableSpace Z] [Add Z] {α : ℝ}
    (hα : 1 < α) {S : Set Z} {P : Measure Z} {t : Z} (ht : t ∈ S) (hg : gPointwise α P t = ∞) :
    rdpMax α S P = ∞ := by
  rw [eq_top_iff, rdpMax_def]
  have htop : renyiDiv (ENNReal.ofReal α) P (shiftMeasure t P) = ∞ := by
    rw [renyiDiv_ofReal (zero_lt_one.trans hα) hα.ne', ← gPointwise_def, hg, ENNReal.log_top,
      EReal.coe_mul_top_of_pos (inv_pos.mpr (sub_pos.mpr hα)), EReal.toENNReal_top]
  exact htop ▸ le_iSup₂ (f := fun u _ ↦ renyiDiv (ENNReal.ofReal α) P (shiftMeasure u P)) t ht

/-- If a normalized nonnegative weight vector $p$ has at least one zero coordinate $p_j = 0$, then
for every nonzero integer shift $a \neq 0$, `discreteNoiseMeasure N r p` is not absolutely
continuous with respect to its $a$-shift. -/
theorem not_ac_discreteNoiseMeasure_shift_of_exists_zero {N : ℕ} (hN : 0 < N) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) (hp_norm : IsNormalizedWeights N r p)
    (hzero : ∃ j, p j = 0) {a : ℤ} (ha : a ≠ 0) :
    ¬ (discreteNoiseMeasure N r p ≪ shiftMeasure a (discreteNoiseMeasure N r p)) := by
  obtain ⟨k, hk_pos, hk_zero⟩ := exists_pos_pcWeight_shift_zero hN hr0 hr1 hp hp_norm hzero ha
  intro hac
  have hshift0 : shiftMeasure a (discreteNoiseMeasure N r p) {k} = 0 := by
    rw [shiftMeasure_apply a _ (measurable_add_const a) (measurableSet_singleton k),
      show ((· + a) ⁻¹' ({k} : Set ℤ)) = ({k - a} : Set ℤ) by
        ext z; simp only [mem_preimage, mem_singleton_iff]; omega,
      discreteNoiseMeasure_singleton, hk_zero, ENNReal.ofReal_zero]
  exact (ENNReal.ofReal_pos.mpr hk_pos).ne' (discreteNoiseMeasure_singleton N r p k ▸ hac hshift0)

/-- For $\alpha > 1$, if a normalized nonnegative weight vector $p$ has $p_j = 0$ for some $j$,
then $g_\alpha(P_Z, a) = \infty$ for every nonzero integer shift $a \neq 0$. -/
theorem gPointwise_discreteNoiseMeasure_eq_top_of_exists_zero {N : ℕ} (hN : 0 < N) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {α : ℝ} (hα : 1 < α) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hp_norm : IsNormalizedWeights N r p) (hzero : ∃ j, p j = 0) {a : ℤ} (ha : a ≠ 0) :
    gPointwise α (discreteNoiseMeasure N r p) a = ∞ :=
  gPointwise_def α (discreteNoiseMeasure N r p) a ▸ hellingerIntegral_of_one_lt_of_not_ac hα
    (not_ac_discreteNoiseMeasure_shift_of_exists_zero hN hr0 hr1 hp hp_norm hzero ha)

/-- For $\alpha > 1$ and sensitivity $s \ge 1$, any boundary zero $p_j = 0$ forces the discrete
worst-case Hellinger objective $g_\alpha(P_Z)$ to equal $\infty$. -/
theorem gMax_discreteNoiseMeasure_eq_top_of_exists_zero {N : ℕ} (hN : 0 < N) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {α : ℝ} (hα : 1 < α) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hp_norm : IsNormalizedWeights N r p) (hzero : ∃ j, p j = 0) {s : ℤ} (hs : 1 ≤ s) :
    gMax α (discShiftSet s) (discreteNoiseMeasure N r p) = ∞ :=
  gMax_eq_top_of_gPointwise (t := (1 : ℤ)) (by rw [mem_discShiftSet]; omega)
    (gPointwise_discreteNoiseMeasure_eq_top_of_exists_zero hN hr0 hr1 hα hp hp_norm hzero
      one_ne_zero)

/-- For $\alpha > 1$ and sensitivity $s \ge 1$, any boundary zero $p_j = 0$ forces the discrete
worst-case Rényi divergence $\sup_{t \in \{-s, \dots, s\}} D_\alpha(P_Z \Vert T_t P_Z)$ to equal
$\infty$. -/
theorem rdpMax_discreteNoiseMeasure_eq_top_of_exists_zero {N : ℕ} (hN : 0 < N) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {α : ℝ} (hα : 1 < α) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hp_norm : IsNormalizedWeights N r p) (hzero : ∃ j, p j = 0) {s : ℤ} (hs : 1 ≤ s) :
    rdpMax α (discShiftSet s) (discreteNoiseMeasure N r p) = ∞ :=
  rdpMax_eq_top_of_gPointwise hα (t := (1 : ℤ)) (by rw [mem_discShiftSet]; omega)
    (gPointwise_discreteNoiseMeasure_eq_top_of_exists_zero hN hr0 hr1 hα hp hp_norm hzero
      one_ne_zero)

private lemma continuousNoiseMeasure_binInterval {N : ℕ} {r Δ : ℝ} (hr0 : 0 ≤ r) (hΔ : 0 < Δ)
    {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) (i : ℤ) :
    continuousNoiseMeasure N r Δ p (binInterval Δ i) = ENNReal.ofReal (pcWeight N r p i) := by
  rw [continuousNoiseMeasure_def, withDensity_apply _ (measurableSet_binInterval Δ i)]
  have hc : (fun z ↦ ENNReal.ofReal (pcPdf N r Δ p z)) =ᵐ[volume.restrict (binInterval Δ i)]
      fun _ ↦ ENNReal.ofReal (pcWeight N r p i / Δ) := by
    filter_upwards [ae_restrict_mem (measurableSet_binInterval Δ i)] with z hz
    rw [pcPdf_of_mem_binInterval N r hΔ p hz]
  rw [lintegral_congr_ae hc, setLIntegral_const, volume_binInterval Δ i,
    ← ENNReal.ofReal_mul (div_nonneg (pcWeight_nonneg hr0 hp i) hΔ.le), div_mul_cancel₀ _ hΔ.ne']

/-- If a normalized nonnegative weight vector $p$ has at least one zero coordinate $p_j = 0$, then
for every nonzero integer multiple $a\Delta$ ($a \neq 0$, $\Delta > 0$),
`continuousNoiseMeasure N r Δ p` is not absolutely continuous with respect to its shift by
$a\Delta$. -/
theorem not_ac_continuousNoiseMeasure_shift_of_exists_zero {N : ℕ} (hN : 0 < N) {r Δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hΔ : 0 < Δ) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hp_norm : IsNormalizedWeights N r p) (hzero : ∃ j, p j = 0) {a : ℤ} (ha : a ≠ 0) :
    ¬ (continuousNoiseMeasure N r Δ p ≪
        shiftMeasure ((a : ℝ) * Δ) (continuousNoiseMeasure N r Δ p)) := by
  obtain ⟨k, hk_pos, hk_zero⟩ := exists_pos_pcWeight_shift_zero hN hr0 hr1 hp hp_norm hzero ha
  intro hac
  have hpre : (· + (a : ℝ) * Δ) ⁻¹' binInterval Δ k = binInterval Δ (k - a) := by
    ext z; simp only [mem_preimage, mem_binInterval, Int.cast_sub]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hshift0 : shiftMeasure ((a : ℝ) * Δ) (continuousNoiseMeasure N r Δ p)
      (binInterval Δ k) = 0 := by
    rw [shiftMeasure_apply _ _ (measurable_add_const _) (measurableSet_binInterval Δ k), hpre,
      continuousNoiseMeasure_binInterval hr0.le hΔ hp (k - a), hk_zero, ENNReal.ofReal_zero]
  exact (ENNReal.ofReal_pos.mpr hk_pos).ne'
    (continuousNoiseMeasure_binInterval hr0.le hΔ hp k ▸ hac hshift0)

/-- For $\alpha > 1$ and $\Delta > 0$, if a normalized nonnegative weight vector $p$ has $p_j = 0$
for some $j$, then $g_\alpha(P_Z, a\Delta) = \infty$ for every nonzero integer $a \neq 0$. -/
theorem gPointwise_continuousNoiseMeasure_eq_top_of_exists_zero {N : ℕ} (hN : 0 < N) {r Δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hΔ : 0 < Δ) {α : ℝ} (hα : 1 < α) {p : Fin (N + 1) → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hp_norm : IsNormalizedWeights N r p) (hzero : ∃ j, p j = 0)
    {a : ℤ} (ha : a ≠ 0) :
    gPointwise α (continuousNoiseMeasure N r Δ p) ((a : ℝ) * Δ) = ∞ :=
  gPointwise_def α (continuousNoiseMeasure N r Δ p) ((a : ℝ) * Δ) ▸
    hellingerIntegral_of_one_lt_of_not_ac hα
      (not_ac_continuousNoiseMeasure_shift_of_exists_zero hN hr0 hr1 hΔ hp hp_norm hzero ha)

/-- For $\alpha > 1$, $\Delta > 0$, and sensitivity $s \ge \Delta$, any boundary zero $p_j = 0$
forces the continuous worst-case Hellinger objective $g_\alpha(P_Z)$ over $[-s, s]$ to equal
$\infty$. -/
theorem gMax_continuousNoiseMeasure_eq_top_of_exists_zero {N : ℕ} (hN : 0 < N) {r Δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hΔ : 0 < Δ) {α : ℝ} (hα : 1 < α) {p : Fin (N + 1) → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hp_norm : IsNormalizedWeights N r p) (hzero : ∃ j, p j = 0)
    {s : ℝ} (hs : Δ ≤ s) :
    gMax α (contShiftSet s) (continuousNoiseMeasure N r Δ p) = ∞ :=
  gMax_eq_top_of_gPointwise (t := ((1 : ℤ) : ℝ) * Δ)
    (by rw [mem_contShiftSet]; simp only [Int.cast_one, one_mul]; exact ⟨by linarith, hs⟩)
    (gPointwise_continuousNoiseMeasure_eq_top_of_exists_zero hN hr0 hr1 hΔ hα hp hp_norm hzero
      one_ne_zero)

/-- For $\alpha > 1$, $\Delta > 0$, and sensitivity $s \ge \Delta$, any boundary zero $p_j = 0$
forces the continuous worst-case Rényi divergence $\sup_{t \in [-s, s]} D_\alpha(P_Z \Vert T_t P_Z)$
to equal $\infty$. -/
theorem rdpMax_continuousNoiseMeasure_eq_top_of_exists_zero {N : ℕ} (hN : 0 < N) {r Δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hΔ : 0 < Δ) {α : ℝ} (hα : 1 < α) {p : Fin (N + 1) → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hp_norm : IsNormalizedWeights N r p) (hzero : ∃ j, p j = 0)
    {s : ℝ} (hs : Δ ≤ s) :
    rdpMax α (contShiftSet s) (continuousNoiseMeasure N r Δ p) = ∞ :=
  rdpMax_eq_top_of_gPointwise hα (t := ((1 : ℤ) : ℝ) * Δ)
    (by rw [mem_contShiftSet]; simp only [Int.cast_one, one_mul]; exact ⟨by linarith, hs⟩)
    (gPointwise_continuousNoiseMeasure_eq_top_of_exists_zero hN hr0 hr1 hΔ hα hp hp_norm hzero
      one_ne_zero)

end BoundaryZeroSingularity

section PositiveSeriesAndPiecewiseLinearity

private lemma hasSum_ennreal_ofReal_int {f : ℤ → ℝ} (hf : ∀ i, 0 ≤ f i) {S : ℝ}
    (hsum : HasSum f S) :
    HasSum (fun i : ℤ ↦ ENNReal.ofReal (f i)) (ENNReal.ofReal S) := by
  have hS : 0 ≤ S := hsum.nonneg hf
  have henn := ENNReal.hasSum_coe.mpr
    (NNReal.hasSum_coe (f := fun i ↦ (⟨f i, hf i⟩ : ℝ≥0)) (r := (⟨S, hS⟩ : ℝ≥0)) |>.mp hsum)
  convert henn using 1
  · ext i; exact ENNReal.ofReal_eq_coe_nnreal (hf i)
  · exact ENNReal.ofReal_eq_coe_nnreal hS

private lemma hasSum_right_tail_pcWeight_rpow {N : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (α : ℝ) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 < p j) (a : ℤ) :
    let U : ℤ := max (N : ℤ) ((N : ℤ) - a)
    HasSum (fun k : ℕ ↦
        pcWeight N r p (a + (U + 1 + (k : ℤ))) ^ α * pcWeight N r p (U + 1 + (k : ℤ)) ^ (1 - α))
      ((p ⟨N, Nat.lt_succ_self N⟩ * r ^ (α * (a : ℝ) + ((U : ℝ) - (N : ℝ)) + 1)) / (1 - r)) := by
  intro U
  have hpN : 0 < p ⟨N, Nat.lt_succ_self N⟩ := hp ⟨N, Nat.lt_succ_self N⟩
  have hU_ge_N : (N : ℤ) ≤ U := le_max_left _ _
  have hU_ge_sub : (N : ℤ) - a ≤ U := le_max_right _ _
  rw [div_eq_mul_inv]
  refine ((hasSum_geometric_of_lt_one hr0.le hr1).mul_left
    (p ⟨N, Nat.lt_succ_self N⟩ * r ^ (α * (a : ℝ) + ((U : ℝ) - (N : ℝ)) + 1))).congr_fun fun k ↦ ?_
  have hj_abs : N ≤ (U + 1 + (k : ℤ)).natAbs := by omega
  have haj_abs : N ≤ (a + (U + 1 + (k : ℤ))).natAbs := by omega
  rw [pcWeight_of_le_natAbs r p haj_abs, pcWeight_of_le_natAbs r p hj_abs,
    Real.mul_rpow hpN.le (pow_nonneg hr0.le _), Real.mul_rpow hpN.le (pow_nonneg hr0.le _),
    ← Real.rpow_natCast r, ← Real.rpow_natCast r, ← Real.rpow_mul hr0.le, ← Real.rpow_mul hr0.le]
  have hj_cast : (((U + 1 + (k : ℤ)).natAbs - N : ℕ) : ℝ) = (U : ℝ) + 1 + (k : ℝ) - (N : ℝ) := by
    exact_mod_cast (by omega : (((U + 1 + (k : ℤ)).natAbs - N : ℕ) : ℤ) =
      U + 1 + (k : ℤ) - (N : ℤ))
  have haj_cast : (((a + (U + 1 + (k : ℤ))).natAbs - N : ℕ) : ℝ) =
      (a : ℝ) + (U : ℝ) + 1 + (k : ℝ) - (N : ℝ) := by
    exact_mod_cast (by omega : (((a + (U + 1 + (k : ℤ))).natAbs - N : ℕ) : ℤ) =
      a + U + 1 + (k : ℤ) - (N : ℤ))
  calc (p ⟨N, Nat.lt_succ_self N⟩ ^ α *
        r ^ ((((a + (U + 1 + (k : ℤ))).natAbs - N : ℕ) : ℝ) * α)) *
      (p ⟨N, Nat.lt_succ_self N⟩ ^ (1 - α) *
        r ^ ((((U + 1 + (k : ℤ)).natAbs - N : ℕ) : ℝ) * (1 - α)))
      = (p ⟨N, Nat.lt_succ_self N⟩ ^ α * p ⟨N, Nat.lt_succ_self N⟩ ^ (1 - α)) *
          (r ^ ((((a + (U + 1 + (k : ℤ))).natAbs - N : ℕ) : ℝ) * α) *
            r ^ ((((U + 1 + (k : ℤ)).natAbs - N : ℕ) : ℝ) * (1 - α))) := by ring
    _ = p ⟨N, Nat.lt_succ_self N⟩ *
          r ^ ((α * (a : ℝ) + ((U : ℝ) - (N : ℝ)) + 1) + (k : ℝ)) := by
        rw [← Real.rpow_add hpN, add_sub_cancel, Real.rpow_one, ← Real.rpow_add hr0,
          haj_cast, hj_cast]
        congr 2; ring
    _ = p ⟨N, Nat.lt_succ_self N⟩ *
          r ^ (α * (a : ℝ) + ((U : ℝ) - (N : ℝ)) + 1) * r ^ k := by
        rw [Real.rpow_add hr0, Real.rpow_natCast, mul_assoc]

private lemma sum_Icc_int_expand (a : ℤ) (n : ℕ) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Icc a (a + (n : ℤ) - 1), f j) = ∑ k ∈ Finset.range n, f (a + (k : ℤ)) :=
  Finset.sum_bij (fun j _ ↦ (j - a).toNat)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
    (fun _ hj₁ _ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
    (fun k hk ↦ ⟨a + (k : ℤ), by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega,
      by rw [Finset.mem_range] at hk; omega⟩)
    (fun _ hj ↦ by rw [Finset.mem_Icc] at hj; congr 1; omega)

private lemma hasSum_int_three_parts (f : ℤ → ℝ) {L U : ℤ} (hL : L ≤ 0) (hU : 0 ≤ U)
    {SL SR : ℝ} (hleft : HasSum (fun k : ℕ ↦ f (L - 1 - (k : ℤ))) SL)
    (hright : HasSum (fun k : ℕ ↦ f (U + 1 + (k : ℤ))) SR) :
    HasSum f (SL + SR + ∑ j ∈ Finset.Icc L U, f j) := by
  have hnat := (hasSum_nat_add_iff (U.toNat + 1) (f := fun n : ℕ ↦ f (n : ℤ))).mp
    (hright.congr_fun fun k ↦ by congr 1; omega)
  have hneg := (hasSum_nat_add_iff (-L).toNat
    (f := fun n : ℕ ↦ f (-((n + 1 : ℕ) : ℤ)))).mp (hleft.congr_fun fun k ↦ by congr 1; omega)
  have hfin_pos : (∑ i ∈ Finset.range (U.toNat + 1), f (i : ℤ)) = ∑ j ∈ Finset.Icc 0 U, f j := by
    rw [show Finset.Icc (0 : ℤ) U = Finset.Icc 0 (0 + ((U.toNat + 1 : ℕ) : ℤ) - 1) by
      congr 1; omega, sum_Icc_int_expand]; simp
  have hfin_neg : (∑ i ∈ Finset.range (-L).toNat, f (-((i + 1 : ℕ) : ℤ))) =
      ∑ j ∈ Finset.Icc L (-1), f j := by
    rw [show Finset.Icc L (-1) = Finset.Icc L (L + ((-L).toNat : ℤ) - 1) by congr 1; omega,
      sum_Icc_int_expand, ← Finset.sum_range_reflect]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_range] at hk; congr 1; omega
  have hunion : Finset.Icc L (-1) ∪ Finset.Icc 0 U = Finset.Icc L U := by
    ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc L (-1)) (Finset.Icc 0 U) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
  have htot := HasSum.of_nat_of_neg_add_one hnat hneg
  rw [hfin_pos, hfin_neg] at htot
  convert htot using 1; rw [← hunion, Finset.sum_union hdisj]; ring

private lemma hasSum_pcWeight_rpow_mul {N : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (α : ℝ)
    {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 < p j) (a : ℤ) :
    let L : ℤ := min (-(N : ℤ) - a) (-(N : ℤ))
    let U : ℤ := max (N : ℤ) ((N : ℤ) - a)
    let Uneg : ℤ := max (N : ℤ) ((N : ℤ) - (-a))
    HasSum (fun j : ℤ ↦ pcWeight N r p (a + j) ^ α * pcWeight N r p j ^ (1 - α))
      ((p ⟨N, Nat.lt_succ_self N⟩ * r ^ (α * ((-a : ℤ) : ℝ) + ((Uneg : ℝ) - (N : ℝ)) + 1)) /
          (1 - r) +
        (p ⟨N, Nat.lt_succ_self N⟩ * r ^ (α * (a : ℝ) + ((U : ℝ) - (N : ℝ)) + 1)) / (1 - r) +
        ∑ j ∈ Finset.Icc L U, pcWeight N r p (a + j) ^ α * pcWeight N r p j ^ (1 - α)) := by
  intro L U Uneg
  have hLU : L = -Uneg := by dsimp only [L, Uneg]; omega
  have hleft : HasSum (fun k : ℕ ↦
      pcWeight N r p (a + (L - 1 - (k : ℤ))) ^ α * pcWeight N r p (L - 1 - (k : ℤ)) ^ (1 - α))
      ((p ⟨N, Nat.lt_succ_self N⟩ * r ^ (α * ((-a : ℤ) : ℝ) + ((Uneg : ℝ) - (N : ℝ)) + 1)) /
        (1 - r)) :=
    (hasSum_right_tail_pcWeight_rpow hr0 hr1 α hp (-a)).congr_fun fun k ↦ by
      rw [show a + (L - 1 - (k : ℤ)) = -((-a) + (Uneg + 1 + (k : ℤ))) by omega,
        show L - 1 - (k : ℤ) = -(Uneg + 1 + (k : ℤ)) by omega, pcWeight_neg, pcWeight_neg]
  exact hasSum_int_three_parts _ (min_le_of_right_le (by omega)) (le_max_of_le_left (by omega))
    hleft (hasSum_right_tail_pcWeight_rpow hr0 hr1 α hp a)

/-- For $0 < r < 1$ and strictly positive weights $p_j > 0$, the series
$\sum_{j \in \mathbb{Z}} w_{a+j}^\alpha w_j^{1-\alpha}$ is summable for every $\alpha \in
\mathbb{R}$ and every integer shift $a \in \mathbb{Z}$. -/
theorem summable_pcWeight_rpow_mul {N : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (α : ℝ)
    {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 < p j) (a : ℤ) :
    Summable (fun j : ℤ ↦ pcWeight N r p (a + j) ^ α * pcWeight N r p j ^ (1 - α)) :=
  (hasSum_pcWeight_rpow_mul hr0 hr1 α hp a).summable

private lemma tsum_pcWeight_rpow_nonneg {N : ℕ} {r : ℝ} (hr0 : 0 < r) (α : ℝ)
    {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 < p j) (a : ℤ) :
    0 ≤ ∑' j : ℤ, pcWeight N r p (a + j) ^ α * pcWeight N r p j ^ (1 - α) :=
  tsum_nonneg fun j ↦ mul_nonneg (Real.rpow_nonneg (pcWeight_pos hr0 hp (a + j)).le _)
    (Real.rpow_nonneg (pcWeight_pos hr0 hp j).le _)

/-- For $0 < r < 1$, $\alpha > 1$, and strictly positive weights $p_j > 0$, the discrete pointwise
Hellinger objective at integer shift $a \in \mathbb{Z}$ equals
$\sum_{j \in \mathbb{Z}} w_{a+j}^\alpha w_j^{1-\alpha}$. -/
theorem gPointwise_discreteNoiseMeasure_eq_tsum {N : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {α : ℝ} (hα : 1 < α) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 < p j) (a : ℤ) :
    gPointwise α (discreteNoiseMeasure N r p) a =
      ENNReal.ofReal (∑' j : ℤ, pcWeight N r p (a + j) ^ α * pcWeight N r p j ^ (1 - α)) := by
  have hshift : shiftMeasure a (discreteNoiseMeasure N r p) =
      Measure.count.withDensity (fun i : ℤ ↦ ENNReal.ofReal (pcWeight N r p (i - a))) := by
    refine Measure.ext_of_singleton fun i ↦ ?_
    rw [shiftMeasure_apply a _ (measurable_add_const a) (measurableSet_singleton i),
      show ((· + a) ⁻¹' ({i} : Set ℤ)) = ({i - a} : Set ℤ) by
        ext z; simp only [mem_preimage, mem_singleton_iff]; omega,
      discreteNoiseMeasure_singleton, withDensity_apply _ (measurableSet_singleton i),
      lintegral_singleton, Measure.count_singleton, mul_one]
  rw [gPointwise_def, hshift, discreteNoiseMeasure_def,
    hellingerIntegral_withDensity_pos measurable_from_top measurable_from_top
      (pcWeight_pos hr0 hp) (fun i ↦ pcWeight_pos hr0 hp (i - a)) hα,
    lintegral_count, ← (Equiv.addLeft a).tsum_eq]
  simp_rw [show ∀ j : ℤ, Equiv.addLeft a j = a + j from fun _ ↦ rfl, add_sub_cancel_left]
  exact (hasSum_ennreal_ofReal_int
    (fun j ↦ mul_nonneg (Real.rpow_nonneg (pcWeight_pos hr0 hp (a + j)).le _)
      (Real.rpow_nonneg (pcWeight_pos hr0 hp j).le _))
    (summable_pcWeight_rpow_mul hr0 hr1 α hp a).hasSum).tsum_eq

private lemma shiftMeasure_continuousNoiseMeasure_eq_withDensity (N : ℕ) (r : ℝ) {Δ : ℝ}
    (hΔ : 0 < Δ) (p : Fin (N + 1) → ℝ) (t : ℝ) :
    shiftMeasure t (continuousNoiseMeasure N r Δ p) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (pcPdfPos N r Δ p (z - t))) := by
  rw [shiftMeasure_def, continuousNoiseMeasure_eq_withDensity_pcPdfPos N r hΔ p]
  have h := MeasurableEquiv.map_withDensity (MeasurableEquiv.addRight t) volume
    (fun z ↦ ENNReal.ofReal (pcPdfPos N r Δ p z))
  have hvol : (volume : Measure ℝ).map (MeasurableEquiv.addRight t) = volume :=
    map_add_right_eq_self volume t
  have hcoe : ⇑(MeasurableEquiv.addRight t) = (· + t) := rfl
  rw [hvol, hcoe] at h
  simpa only [show ∀ z : ℝ, (MeasurableEquiv.addRight t).symm z = z - t from
    fun z ↦ (sub_eq_add_neg z t).symm] using h

private lemma lintegral_binInterval_split {Δ : ℝ} (hΔ : 0 < Δ) (i : ℤ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (H : ℝ → ℝ≥0∞) :
    ∫⁻ z in binInterval Δ i, H z ∂volume =
      (∫⁻ z in Set.Ioo (((i : ℝ) - 1 / 2) * Δ) (((i : ℝ) - 1 / 2 + θ) * Δ), H z ∂volume) +
        (∫⁻ z in Set.Ioo (((i : ℝ) - 1 / 2 + θ) * Δ) (((i : ℝ) + 1 / 2) * Δ), H z ∂volume) := by
  let a : ℝ := ((i : ℝ) - 1 / 2) * Δ
  let c : ℝ := ((i : ℝ) - 1 / 2 + θ) * Δ
  let b : ℝ := ((i : ℝ) + 1 / 2) * Δ
  have hac : a ≤ c := by dsimp [a, c]; nlinarith
  have hcb : c ≤ b := by dsimp [c, b]; nlinarith
  have hdisj : Disjoint (Set.Ioo a c) (Set.Ioo c b) :=
    Set.disjoint_left.mpr fun _ hz1 hz2 ↦ lt_asymm hz1.2 hz2.1
  have hae : (Set.Ioo a c ∪ Set.Ioo c b : Set ℝ) =ᵐ[volume] Set.Ioo a b := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun z hz ↦ ?_) measure_empty, measure_mono_null (t := {c})
      (fun z hz ↦ ?_) ((Set.countable_singleton c).measure_zero volume)⟩
    · exact hz.1.elim (fun h ↦ hz.2 ⟨h.1, h.2.trans_le hcb⟩) (fun h ↦ hz.2 ⟨hac.trans_lt h.1, h.2⟩)
    · simp only [mem_sdiff, mem_Ioo, mem_union, not_or, not_and, not_lt] at hz
      exact mem_singleton_iff.mpr (le_antisymm (by by_contra h; exact (hz.1.2.not_ge (hz.2.2
        (lt_of_not_ge h)))) (hz.2.1 hz.1.1))
  rw [binInterval_def, ← setLIntegral_congr hae, lintegral_union measurableSet_Ioo hdisj]

private lemma tsum_ofReal_mul_pcWeight_shift {N : ℕ} {r c : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hc : 0 ≤ c) (α : ℝ) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 < p j) (k : ℤ) :
    (∑' i : ℤ, ENNReal.ofReal (c * (pcWeight N r p i ^ α * pcWeight N r p (i - k) ^ (1 - α)))) =
      ENNReal.ofReal (c * ∑' j : ℤ, pcWeight N r p (k + j) ^ α * pcWeight N r p j ^ (1 - α)) := by
  rw [← (Equiv.addLeft k).tsum_eq]
  simp_rw [show ∀ j : ℤ, Equiv.addLeft k j = k + j from fun _ ↦ rfl, add_sub_cancel_left]
  exact (hasSum_ennreal_ofReal_int (fun j ↦ mul_nonneg hc
    (mul_nonneg (Real.rpow_nonneg (pcWeight_pos hr0 hp (k + j)).le _)
      (Real.rpow_nonneg (pcWeight_pos hr0 hp j).le _)))
    ((summable_pcWeight_rpow_mul hr0 hr1 α hp k).hasSum.mul_left c)).tsum_eq

/-- **Affine interpolation of the continuous Hellinger objective**: for $0 < r < 1$, $\Delta > 0$,
$\alpha > 1$, strictly positive weights $p_j > 0$, $m \in \mathbb{Z}$, and $\theta \in [0, 1]$,
$g_\alpha(P_Z, (m + \theta)\Delta) = (1 - \theta) \sum_{j \in \mathbb{Z}} w_{m+j}^\alpha
w_j^{1-\alpha} + \theta \sum_{j \in \mathbb{Z}} w_{m+1+j}^\alpha w_j^{1-\alpha}$. -/
theorem gPointwise_continuousNoiseMeasure_affine_interp {N : ℕ} {r Δ : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (hΔ : 0 < Δ) {α : ℝ} (hα : 1 < α) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 < p j)
    (m : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    gPointwise α (continuousNoiseMeasure N r Δ p) (((m : ℝ) + θ) * Δ) = ENNReal.ofReal
      ((1 - θ) * (∑' j : ℤ, pcWeight N r p (m + j) ^ α * pcWeight N r p j ^ (1 - α)) +
        θ * (∑' j : ℤ, pcWeight N r p (m + 1 + j) ^ α * pcWeight N r p j ^ (1 - α))) := by
  rcases hθ with ⟨hθ0, hθ1⟩; set t : ℝ := ((m : ℝ) + θ) * Δ
  have hg_meas : Measurable (fun z ↦ pcPdfPos N r Δ p (z - t)) :=
    (measurable_pcPdfPos N r Δ p).comp (measurable_sub_const t)
  rw [gPointwise_def, shiftMeasure_continuousNoiseMeasure_eq_withDensity N r hΔ p t,
    continuousNoiseMeasure_eq_withDensity_pcPdfPos N r hΔ p,
    hellingerIntegral_withDensity_pos (measurable_pcPdfPos N r Δ p) hg_meas
      (pcPdfPos_pos hr0 hΔ hp) (fun z ↦ pcPdfPos_pos hr0 hΔ hp (z - t)) hα]
  let H : ℝ → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (pcPdfPos N r Δ p z ^ α * pcPdfPos N r Δ p (z - t) ^ (1 - α))
  rw [show ∫⁻ z, H z ∂volume = ∫⁻ z in ⋃ i : ℤ, binInterval Δ i, H z ∂volume by
      rw [← setLIntegral_univ]
      exact (setLIntegral_congr (ae_eq_univ.mpr (ae_mem_iUnion_binInterval hΔ))).symm,
    lintegral_iUnion (measurableSet_binInterval Δ) (pairwise_disjoint_binInterval hΔ)]
  have hval : ∀ {i k : ℤ} {z : ℝ}, z ∈ binInterval Δ i → z - t ∈ binInterval Δ k →
      H z = ENNReal.ofReal ((pcWeight N r p i ^ α * pcWeight N r p k ^ (1 - α)) / Δ) :=
    fun {i k z} hzi hzk ↦ by
      dsimp only [H]
      rw [pcPdfPos_of_mem_binInterval N r hΔ p hzi, pcPdfPos_of_mem_binInterval N r hΔ p hzk,
        Real.div_rpow (pcWeight_pos hr0 hp i).le hΔ.le,
        Real.div_rpow (pcWeight_pos hr0 hp k).le hΔ.le, div_mul_div_comm, ← Real.rpow_add hΔ,
        add_sub_cancel, Real.rpow_one]
  have hbin : ∀ i : ℤ, ∫⁻ z in binInterval Δ i, H z ∂volume =
      ENNReal.ofReal (θ * (pcWeight N r p i ^ α * pcWeight N r p (i - (m + 1)) ^ (1 - α))) +
        ENNReal.ofReal
          ((1 - θ) * (pcWeight N r p i ^ α * pcWeight N r p (i - m) ^ (1 - α))) := fun i ↦ by
    rw [lintegral_binInterval_split hΔ i hθ0 hθ1 H]
    let Lset : Set ℝ := Set.Ioo (((i : ℝ) - 1 / 2) * Δ) (((i : ℝ) - 1 / 2 + θ) * Δ)
    let Rset : Set ℝ := Set.Ioo (((i : ℝ) - 1 / 2 + θ) * Δ) (((i : ℝ) + 1 / 2) * Δ)
    have hL : H =ᵐ[volume.restrict Lset] fun _ ↦ ENNReal.ofReal
        ((pcWeight N r p i ^ α * pcWeight N r p (i - (m + 1)) ^ (1 - α)) / Δ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      exact hval ⟨hz.1, hz.2.trans_le (by nlinarith)⟩ (by
        rw [mem_binInterval]; push_cast; exact ⟨by dsimp [t]; nlinarith [hz.1],
          by dsimp [t]; nlinarith [hz.2]⟩)
    have hR : H =ᵐ[volume.restrict Rset] fun _ ↦ ENNReal.ofReal
        ((pcWeight N r p i ^ α * pcWeight N r p (i - m) ^ (1 - α)) / Δ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      exact hval ⟨(by nlinarith : ((i : ℝ) - 1 / 2) * Δ ≤ _).trans_lt hz.1, hz.2⟩ (by
        rw [mem_binInterval]; push_cast; exact ⟨by dsimp [t]; nlinarith [hz.1],
          by dsimp [t]; nlinarith [hz.2]⟩)
    have hwi : 0 ≤ pcWeight N r p i ^ α := Real.rpow_nonneg (pcWeight_pos hr0 hp i).le α
    rw [lintegral_congr_ae hL, lintegral_congr_ae hR, setLIntegral_const, setLIntegral_const,
      show volume Lset = ENNReal.ofReal (θ * Δ) by rw [Real.volume_Ioo]; congr 1; ring,
      show volume Rset = ENNReal.ofReal ((1 - θ) * Δ) by rw [Real.volume_Ioo]; congr 1; ring,
      ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hwi
        (Real.rpow_nonneg (pcWeight_pos hr0 hp _).le _)) hΔ.le),
      ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hwi
        (Real.rpow_nonneg (pcWeight_pos hr0 hp _).le _)) hΔ.le)]
    congr 2 <;> field_simp [hΔ.ne']
  simp_rw [hbin]; rw [tsum_add, tsum_ofReal_mul_pcWeight_shift hr0 hr1 hθ0 α hp (m + 1),
    tsum_ofReal_mul_pcWeight_shift hr0 hr1 (sub_nonneg.mpr hθ1) α hp m, add_comm,
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ1) (tsum_pcWeight_rpow_nonneg hr0 α hp m))
      (mul_nonneg hθ0 (tsum_pcWeight_rpow_nonneg hr0 α hp (m + 1)))]

/-- At any integer multiple $a\Delta$ ($a \in \mathbb{Z}$), the continuous Hellinger objective
equals $\sum_{j \in \mathbb{Z}} w_{a+j}^\alpha w_j^{1-\alpha}$. -/
theorem gPointwise_continuousNoiseMeasure_int_mul {N : ℕ} {r Δ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hΔ : 0 < Δ) {α : ℝ} (hα : 1 < α) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 < p j) (a : ℤ) :
    gPointwise α (continuousNoiseMeasure N r Δ p) ((a : ℝ) * Δ) =
      ENNReal.ofReal (∑' j : ℤ, pcWeight N r p (a + j) ^ α * pcWeight N r p j ^ (1 - α)) := by
  simpa using gPointwise_continuousNoiseMeasure_affine_interp hr0 hr1 hΔ hα hp a
    (θ := 0) ⟨le_rfl, zero_le_one⟩

/-- For strictly positive weights, the continuous Hellinger objective at shift $a\Delta$ coincides
identically with the discrete Hellinger objective at integer shift $a \in \mathbb{Z}$. -/
theorem gPointwise_continuousNoiseMeasure_eq_discrete {N : ℕ} {r Δ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hΔ : 0 < Δ) {α : ℝ} (hα : 1 < α) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 < p j) (a : ℤ) :
    gPointwise α (continuousNoiseMeasure N r Δ p) ((a : ℝ) * Δ) =
      gPointwise α (discreteNoiseMeasure N r p) a := by
  rw [gPointwise_continuousNoiseMeasure_int_mul hr0 hr1 hΔ hα hp a,
    gPointwise_discreteNoiseMeasure_eq_tsum hr0 hr1 hα hp a]

/-- **Piecewise-linear endpoint bound**: for every $m \in \mathbb{Z}$ and $\theta \in [0, 1]$,
$g_\alpha(P_Z, (m + \theta)\Delta) \le \max(g_\alpha(P_Z, m\Delta), g_\alpha(P_Z, (m + 1)\Delta))$.
-/
theorem gPointwise_continuousNoiseMeasure_le_max_endpoints {N : ℕ} {r Δ : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (hΔ : 0 < Δ) {α : ℝ} (hα : 1 < α) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 < p j)
    (m : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    gPointwise α (continuousNoiseMeasure N r Δ p) (((m : ℝ) + θ) * Δ) ≤
      max (gPointwise α (continuousNoiseMeasure N r Δ p) ((m : ℝ) * Δ))
        (gPointwise α (continuousNoiseMeasure N r Δ p) (((m + 1 : ℤ) : ℝ) * Δ)) := by
  rcases hθ with ⟨hθ0, hθ1⟩
  rw [gPointwise_continuousNoiseMeasure_affine_interp hr0 hr1 hΔ hα hp m ⟨hθ0, hθ1⟩,
    gPointwise_continuousNoiseMeasure_int_mul hr0 hr1 hΔ hα hp m,
    gPointwise_continuousNoiseMeasure_int_mul hr0 hr1 hΔ hα hp (m + 1), ← ENNReal.ofReal_max]
  refine ENNReal.ofReal_le_ofReal ?_
  set Sm := ∑' j : ℤ, pcWeight N r p (m + j) ^ α * pcWeight N r p j ^ (1 - α)
  set Sm1 := ∑' j : ℤ, pcWeight N r p (m + 1 + j) ^ α * pcWeight N r p j ^ (1 - α)
  calc (1 - θ) * Sm + θ * Sm1 ≤ (1 - θ) * max Sm Sm1 + θ * max Sm Sm1 :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left Sm Sm1) (sub_nonneg.mpr hθ1))
          (mul_le_mul_of_nonneg_left (le_max_right Sm Sm1) hθ0)
    _ = max Sm Sm1 := by ring

end PositiveSeriesAndPiecewiseLinearity

section ClosedFormAndCounterexample

/-- Closed-form finite-sum identity valid for all $t \in \mathbb{N}$ (with no upper bound on $t$):
$\sum_{j \in \mathbb{Z}} w_{t+j}^\alpha w_j^{1-\alpha} = g_\alpha^{\mathrm{unr}}(\mathbf{p}, t)$. -/
theorem tsum_pcWeight_rpow_eq_gObjUnrestricted {N : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (α : ℝ) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 < p j) (t : ℕ) :
    (∑' j : ℤ, pcWeight N r p ((t : ℤ) + j) ^ α * pcWeight N r p j ^ (1 - α)) =
      gObjUnrestricted N r α p t := by
  rw [(hasSum_pcWeight_rpow_mul hr0 hr1 α hp (t : ℤ)).tsum_eq, gObjUnrestricted_def,
    show min (-(N : ℤ) - (t : ℤ)) (-(N : ℤ)) = -(t : ℤ) - (N : ℤ) by omega,
    show max (N : ℤ) ((N : ℤ) - (t : ℤ)) = (N : ℤ) by omega,
    show max (N : ℤ) ((N : ℤ) - (-(t : ℤ))) = (N : ℤ) + (t : ℤ) by omega]
  congr 1
  rw [show α * ((-(t : ℤ) : ℤ) : ℝ) + ((((N : ℤ) + (t : ℤ) : ℤ) : ℝ) - (N : ℝ)) + 1 =
      1 + (1 - α) * (t : ℝ) by push_cast; ring,
    show α * ((t : ℤ) : ℝ) + (((N : ℤ) : ℝ) - (N : ℝ)) + 1 =
      1 + α * (t : ℝ) by push_cast; ring,
    Real.rpow_add hr0, Real.rpow_add hr0, Real.rpow_one]
  ring

/-- For $0 < r < 1$ and strictly positive weights $p_j > 0$, `gObjUnrestricted N r α p t` is
strictly positive for all $\alpha \in \mathbb{R}$ and $t \in \mathbb{N}$. -/
lemma gObjUnrestricted_pos {N : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (α : ℝ)
    {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 < p j) (t : ℕ) : 0 < gObjUnrestricted N r α p t := by
  rw [gObjUnrestricted_def]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (div_pos (mul_pos (hp _) hr0) (sub_pos.mpr hr1))
      (add_pos (Real.rpow_pos_of_pos hr0 _) (Real.rpow_pos_of_pos hr0 _)))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.rpow_nonneg (pcWeight_pos hr0 hp _).le _)
      (Real.rpow_nonneg (pcWeight_pos hr0 hp j).le _))

/-- Discrete integer-shift evaluation in closed finite-sum form for all $t \in \mathbb{N}$:
$g_\alpha(P_Z, t) = g_\alpha^{\mathrm{unr}}(\mathbf{p}, t)$. -/
theorem gPointwise_discreteNoiseMeasure_natCast {N : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {α : ℝ} (hα : 1 < α) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 < p j) (t : ℕ) :
    gPointwise α (discreteNoiseMeasure N r p) (t : ℤ) =
      ENNReal.ofReal (gObjUnrestricted N r α p t) := by
  rw [gPointwise_discreteNoiseMeasure_eq_tsum hr0 hr1 hα hp (t : ℤ),
    tsum_pcWeight_rpow_eq_gObjUnrestricted hr0 hr1 α hp t]

/-- Continuous integer-multiple shift evaluation in closed finite-sum form for all $t \in
\mathbb{N}$: $g_\alpha(P_Z, t\Delta) = g_\alpha^{\mathrm{unr}}(\mathbf{p}, t)$. -/
theorem gPointwise_continuousNoiseMeasure_nat_mul {N : ℕ} {r Δ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hΔ : 0 < Δ) {α : ℝ} (hα : 1 < α) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 < p j) (t : ℕ) :
    gPointwise α (continuousNoiseMeasure N r Δ p) ((t : ℝ) * Δ) =
      ENNReal.ofReal (gObjUnrestricted N r α p t) := by
  rw [show ((t : ℝ) * Δ) = (((t : ℤ) : ℝ) * Δ) by simp,
    gPointwise_continuousNoiseMeasure_int_mul hr0 hr1 hΔ hα hp (t : ℤ),
    tsum_pcWeight_rpow_eq_gObjUnrestricted hr0 hr1 α hp t]

/-- Whenever $t \le 2N + 1$, the unrestricted finite-sum Hellinger objective
`gObjUnrestricted N r α p t` agrees identically with the four-term formula
`gObjFormula N r α p t`. -/
theorem gObjUnrestricted_eq_gObjFormula {N : ℕ} {r : ℝ} (hr0 : 0 < r) (α : ℝ)
    {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 < p j) {t : ℕ} (htN : t ≤ 2 * N + 1) :
    gObjUnrestricted N r α p t = gObjFormula N r α p t := by
  rw [gObjUnrestricted_def, gObjFormula_def]
  have hpN : 0 < p ⟨N, Nat.lt_succ_self N⟩ := hp ⟨N, Nat.lt_succ_self N⟩
  let I₁ := Finset.Icc (-(N : ℤ)) ((N : ℤ) - (t : ℤ))
  let I₂ := Finset.Icc ((N : ℤ) - (t : ℤ) + 1) (N : ℤ)
  let I₃ := Finset.Icc (-(t : ℤ) - (N : ℤ)) (-(N : ℤ) - 1)
  have hdisj12 : Disjoint I₁ I₂ :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
  have hdisj12_3 : Disjoint (I₁ ∪ I₂) I₃ := Finset.disjoint_left.mpr fun j h12 h3 ↦ by
    simp only [Finset.mem_union, Finset.mem_Icc, I₁, I₂, I₃] at h12 h3; omega
  have hunion : (I₁ ∪ I₂) ∪ I₃ = Finset.Icc (-(t : ℤ) - (N : ℤ)) (N : ℤ) := by
    ext j; simp only [Finset.mem_union, Finset.mem_Icc, I₁, I₂, I₃]; omega
  have hs2 : (∑ j ∈ I₂, pcWeight N r p ((t : ℤ) + j) ^ α * pcWeight N r p j ^ (1 - α)) =
      p ⟨N, Nat.lt_succ_self N⟩ ^ α * r ^ (α * ((t : ℝ) - (N : ℝ))) *
        ∑ j ∈ I₂, r ^ (α * (j : ℝ)) * pcWeight N r p j ^ (1 - α) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_mem := Finset.mem_Icc.mp hj
    have hcast : ((((t : ℤ) + j).natAbs - N : ℕ) : ℝ) = (t : ℝ) + (j : ℝ) - (N : ℝ) := by
      exact_mod_cast (by omega : ((((t : ℤ) + j).natAbs - N : ℕ) : ℤ) = (t : ℤ) + j - (N : ℤ))
    rw [pcWeight_of_le_natAbs r p (i := (t : ℤ) + j) (by omega),
      Real.mul_rpow hpN.le (pow_nonneg hr0.le _), ← Real.rpow_natCast r, ← Real.rpow_mul hr0.le,
      hcast,
      show ((t : ℝ) + (j : ℝ) - (N : ℝ)) * α = α * ((t : ℝ) - (N : ℝ)) + α * (j : ℝ) by ring,
      Real.rpow_add hr0]
    ring
  have hs3 : (∑ j ∈ I₃, pcWeight N r p ((t : ℤ) + j) ^ α * pcWeight N r p j ^ (1 - α)) =
      p ⟨N, Nat.lt_succ_self N⟩ ^ (1 - α) * r ^ (-(N : ℝ) * (1 - α)) *
        ∑ j ∈ I₃, pcWeight N r p ((t : ℤ) + j) ^ α * r ^ (-(j : ℝ) * (1 - α)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_mem := Finset.mem_Icc.mp hj
    have hcast : ((j.natAbs - N : ℕ) : ℝ) = -(j : ℝ) - (N : ℝ) := by
      exact_mod_cast (by omega : ((j.natAbs - N : ℕ) : ℤ) = -j - (N : ℤ))
    rw [pcWeight_of_le_natAbs r p (i := j) (by omega), Real.mul_rpow hpN.le (pow_nonneg hr0.le _),
      ← Real.rpow_natCast r, ← Real.rpow_mul hr0.le, hcast,
      show (-(j : ℝ) - (N : ℝ)) * (1 - α) = -(N : ℝ) * (1 - α) + (-(j : ℝ) * (1 - α)) by ring,
      Real.rpow_add hr0]
    ring
  rw [← hunion, Finset.sum_union hdisj12_3, Finset.sum_union hdisj12, hs2, hs3]; ring

/-- Whenever $1 \le t \le 2N + 1$, `gObjUnrestricted N r α p t` agrees identically with the pure
`Fin (N + 1)`-indexed formula `gObjFormulaFin r α p ht1 htN`. -/
theorem gObjUnrestricted_eq_gObjFormulaFin {N : ℕ} {r : ℝ} (hr0 : 0 < r) (α : ℝ)
    {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 < p j) {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ 2 * N + 1) :
    gObjUnrestricted N r α p t = gObjFormulaFin r α p ht1 htN := by
  rw [gObjUnrestricted_eq_gObjFormula hr0 α hp htN, gObjFormula_eq_gObjFormulaFin r α p ht1 htN]

private lemma gObjUnrestricted_witness_range (t : ℕ) :
    gObjUnrestricted 1 (1 / 2) 2 (![1 / 3, 1 / 6]) t =
      (![1 / 3, 1 / 6] ⟨1, Nat.lt_succ_self 1⟩ * (1 / 2) / (1 - 1 / 2)) *
        ((1 / 2 : ℝ) ^ ((1 - 2) * (t : ℝ)) + (1 / 2 : ℝ) ^ (2 * (t : ℝ))) +
      ∑ k ∈ Finset.range (t + 3),
        pcWeight 1 (1 / 2) (![1 / 3, 1 / 6]) ((t : ℤ) + (-(t : ℤ) - 1 + (k : ℤ))) ^ (2 : ℝ) *
          pcWeight 1 (1 / 2) (![1 / 3, 1 / 6]) (-(t : ℤ) - 1 + (k : ℤ)) ^ (1 - (2 : ℝ)) := by
  rw [gObjUnrestricted_def]; congr 1
  rw [show Finset.Icc (-(t : ℤ) - ((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) =
    Finset.Icc (-(t : ℤ) - 1) (-(t : ℤ) - 1 + ((t + 3 : ℕ) : ℤ) - 1) by congr 1; omega,
    sum_Icc_int_expand]

private lemma gObjUnrestricted_witness_val_four :
    gObjUnrestricted 1 (1 / 2) 2 (![1 / 3, 1 / 6]) 4 = 1463 / 128 := by
  rw [gObjUnrestricted_witness_range 4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pcWeight_def]; norm_num

private lemma gObjFormula_witness_val_four :
    gObjFormula 1 (1 / 2) 2 (![1 / 3, 1 / 6]) 4 = 4421 / 384 := by
  rw [gObjFormula_def]; simp only [Nat.cast_ofNat, Nat.cast_one]
  rw [show Finset.Icc (-1 : ℤ) (1 - 4) = ∅ by decide, Finset.sum_empty,
    show (1 - 4 + 1 : ℤ) = -2 by ring,
    show Finset.Icc (-2 : ℤ) 1 = Finset.Icc (-2 : ℤ) (-2 + ((4 : ℕ) : ℤ) - 1) by decide,
    sum_Icc_int_expand (-2) 4, show (-4 - 1 : ℤ) = -5 by ring,
    show Finset.Icc (-5 : ℤ) (-1 - 1) = Finset.Icc (-5 : ℤ) (-5 + ((4 : ℕ) : ℤ) - 1) by decide,
    sum_Icc_int_expand (-5) 4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pcWeight_def]; norm_num

private lemma gObjUnrestricted_witness_le_four {t : ℕ} (ht : t ∈ Finset.Icc 1 4) :
    gObjUnrestricted 1 (1 / 2) 2 (![1 / 3, 1 / 6]) t ≤ 1463 / 128 := by
  have hmem : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by rw [Finset.mem_Icc] at ht; omega
  rcases hmem with rfl | rfl | rfl | rfl <;>
    { rw [gObjUnrestricted_witness_range]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pcWeight_def]; norm_num }

/-- **Sharpness counterexample for $t > 2N + 1$**: at $N = 1$, $r = 1/2$, $\Delta = 1$,
$\alpha = 2$, strictly positive normalized weights $\mathbf{p} = (1/3, 1/6)$, and shift
$t = 4 > 2N + 1 = 3$, the four-term formula `gObjFormula` exceeds the true Hellinger integral
`gObjUnrestricted` by $1/12$, so `gObjFormula` disagrees with both the pointwise continuous and
discrete Hellinger objectives at $t = 4$ and their maxima over $t \in \{1, 2, 3, 4\}$. -/
theorem gObjFormula_gt_gObjUnrestricted_counterexample :
    let p : Fin 2 → ℝ := ![1 / 3, 1 / 6]
    0 < (1 : ℕ) ∧ 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (∀ j, 0 < p j) ∧
    IsNormalizedWeights 1 (1 / 2) p ∧ 2 * 1 + 1 < 4 ∧
    gObjFormula 1 (1 / 2) 2 p 4 - gObjUnrestricted 1 (1 / 2) 2 p 4 = 1 / 12 ∧
    ENNReal.ofReal (gObjFormula 1 (1 / 2) 2 p 4) ≠
      gPointwise 2 (discreteNoiseMeasure 1 (1 / 2) p) (4 : ℤ) ∧
    ENNReal.ofReal (gObjFormula 1 (1 / 2) 2 p 4) ≠
      gPointwise 2 (continuousNoiseMeasure 1 (1 / 2) 1 p) ((4 : ℝ) * 1) ∧
    (⨆ t ∈ Finset.Icc (1 : ℕ) 4, ENNReal.ofReal (gObjFormula 1 (1 / 2) 2 p t)) ≠
      (⨆ t ∈ Finset.Icc (1 : ℕ) 4, gPointwise 2 (discreteNoiseMeasure 1 (1 / 2) p) (t : ℤ)) := by
  dsimp only
  let p : Fin 2 → ℝ := ![1 / 3, 1 / 6]
  have hp_pos : ∀ j : Fin 2, 0 < p j := fun j ↦ by fin_cases j <;> norm_num [p]
  have hp_norm : IsNormalizedWeights 1 (1 / 2) p := by
    rw [isNormalizedWeights_iff]; simp [p]; norm_num
  have hdiff : gObjFormula 1 (1 / 2) 2 p 4 - gObjUnrestricted 1 (1 / 2) 2 p 4 = 1 / 12 := by
    rw [gObjFormula_witness_val_four, gObjUnrestricted_witness_val_four]; norm_num
  have hdisc4 : gPointwise 2 (discreteNoiseMeasure 1 (1 / 2) p) (4 : ℤ) =
      ENNReal.ofReal (1463 / 128) := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl,
      gPointwise_discreteNoiseMeasure_natCast (by norm_num) (by norm_num) one_lt_two hp_pos 4,
      gObjUnrestricted_witness_val_four]
  have hcont4 : gPointwise 2 (continuousNoiseMeasure 1 (1 / 2) 1 p) ((4 : ℝ) * 1) =
      ENNReal.ofReal (1463 / 128) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      gPointwise_continuousNoiseMeasure_nat_mul (by norm_num) (by norm_num) zero_lt_one one_lt_two
        hp_pos 4, gObjUnrestricted_witness_val_four]
  have hne_val : ENNReal.ofReal (gObjFormula 1 (1 / 2) 2 p 4) ≠ ENNReal.ofReal (1463 / 128) := by
    rw [gObjFormula_witness_val_four]; intro heq
    have hle := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1463 / 128)).mp heq.le
    norm_num at hle
  refine ⟨Nat.one_pos, by norm_num, by norm_num, hp_pos, hp_norm, by omega, hdiff,
    hdisc4 ▸ hne_val, hcont4 ▸ hne_val, fun hsup_eq ↦ ?_⟩
  have hge : ENNReal.ofReal (4421 / 384) ≤
      ⨆ t ∈ Finset.Icc (1 : ℕ) 4, ENNReal.ofReal (gObjFormula 1 (1 / 2) 2 p t) :=
    gObjFormula_witness_val_four ▸ le_iSup₂
      (f := fun t _ ↦ ENNReal.ofReal (gObjFormula 1 (1 / 2) 2 p t)) (4 : ℕ) (by decide)
  have hle : (⨆ t ∈ Finset.Icc (1 : ℕ) 4,
      gPointwise 2 (discreteNoiseMeasure 1 (1 / 2) p) (t : ℤ)) ≤ ENNReal.ofReal (1463 / 128) :=
    iSup₂_le fun t ht ↦ by
      rw [gPointwise_discreteNoiseMeasure_natCast (N := 1) (r := 1 / 2) (by norm_num)
        (by norm_num) one_lt_two hp_pos t]
      exact ENNReal.ofReal_le_ofReal (gObjUnrestricted_witness_le_four ht)
  have hbad := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1463 / 128)).mp
    ((hge.trans_eq hsup_eq).trans hle)
  norm_num at hbad

end ClosedFormAndCounterexample

end Papers.arxiv_2504_14730
