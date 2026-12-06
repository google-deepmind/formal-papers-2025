module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Juan Felipe Gomez, Shahab
   Asoodeh, Flavio P. Calmon, Oliver Kosut, Lalitha Sankar, "Optimizing Noise Distributions for
   Differential Privacy", arXiv:2504.14730 (v1), https://arxiv.org/abs/2504.14730. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Function.Floor
public import Papers.arxiv_2504_14730.SymmetryOptimality
public import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Finite-Dimensional Symmetric Noise Distribution Families

This module formalizes Section 3.1 (Remark 3.2 and Definitions 3.3 (`def-pc-pdf`) and 3.4
(`def:pmf-fam`)) together with the finite-dimensional objective expressions from Section 3.2
(Eq. (24) `eq:obj-func`) of Gilani et al. (`arXiv:2504.14730v1`).

## Main declarations

- `Papers.arxiv_2504_14730.binInterval`, `pairwise_disjoint_binInterval`, `volume_binInterval`,
  `ae_mem_iUnion_binInterval`: open bin intervals $I_i = ((i - 1/2)\Delta, (i + 1/2)\Delta)$ and
  Lebesgue nullity of breakpoints (Remark 3.2).
- `Papers.arxiv_2504_14730.pcWeight`: piecewise-constant / geometric-tail bin weights $p_{|i|}$
  ($|i| < N$) and $p_N r^{|i| - N}$ ($|i| \ge N$), with symmetry and positivity API.
- `Papers.arxiv_2504_14730.pcPdf`, `Papers.arxiv_2504_14730.pcPdfPos`: continuous symmetric
  piecewise-constant PDF $f_{\mathbf{p}, r, N, \Delta}$ and its floor-based a.e. representative.
- `Papers.arxiv_2504_14730.IsNormalizedWeights`, `continuousNoiseMeasure`,
  `discreteNoiseMeasure`, `discreteNoisePMF`: normalization constraint, probability measure
  proofs, `HasPDF`, and reflection symmetry (`IsSymmetricNoise`).
- `Papers.arxiv_2504_14730.gObjUnrestricted`, `Papers.arxiv_2504_14730.gObjFormula`,
  `Papers.arxiv_2504_14730.gObjFormulaFin`: finite-sum Hellinger objective formulas in
  $\mathbf{p}$ for Section 3.2 (Eq. (24)).

## Source correspondence

From `main.tex` (`arXiv:2504.14730v1`):
- Remark 3.2 (`main.tex:407-409`): `ae_mem_iUnion_binInterval`, `pcPdf_eq_ae_pcPdfPos`.
- Definition 3.3 (`def-pc-pdf`, `main.tex:411-424`): `binInterval`, `pcWeight`, `pcPdf`,
  `pcPdfPos`, `IsNormalizedWeights`, `continuousNoiseMeasure`,
  `isProbabilityMeasure_continuousNoiseMeasure`, `hasPDF_continuousNoiseMeasure`,
  `reflectMeasure_continuousNoiseMeasure`, `isSymmetricNoise_continuousNoiseMeasure`.
- Definition 3.4 (`def:pmf-fam`, `main.tex:447-459`): `discreteNoiseMeasure`,
  `discreteNoisePMF`, `isProbabilityMeasure_discreteNoiseMeasure`,
  `reflectMeasure_discreteNoiseMeasure`, `isSymmetricNoise_discreteNoiseMeasure`.
- Equation (24) (`eq:obj-func`, `main.tex:525-528`): `gObjUnrestricted`, `gObjFormula`,
  `gObjFormulaFin`, `gObjFormula_eq_gObjFormulaFin`.

## Formalization notes

See `ObjectiveFormula.lean` and `README.md#formalization-notes` regarding the shift-range bound
$t \le 2N + 1$ in the Theorem 3.6 objective formula.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Function

namespace Papers.arxiv_2504_14730

section BinIntervals

/-- Open bin interval $I_i = ((i - 1/2)\Delta, (i + 1/2)\Delta)$ of width $\Delta$ centered at
$i\Delta$. -/
@[expose, nolint defsWithUnderscore] noncomputable def binInterval (Δ : ℝ) (i : ℤ) : Set ℝ :=
  Set.Ioo ((i - 1 / 2 : ℝ) * Δ) ((i + 1 / 2 : ℝ) * Δ)

/-- Unfolding formula for `binInterval`. -/
lemma binInterval_def (Δ : ℝ) (i : ℤ) :
    binInterval Δ i = Set.Ioo ((i - 1 / 2 : ℝ) * Δ) ((i + 1 / 2 : ℝ) * Δ) := rfl

/-- Membership characterization for `binInterval`. -/
@[simp, grind =]
lemma mem_binInterval {Δ : ℝ} {i : ℤ} {z : ℝ} :
    z ∈ binInterval Δ i ↔ (i - 1 / 2 : ℝ) * Δ < z ∧ z < (i + 1 / 2 : ℝ) * Δ := Iff.rfl

/-- Each `binInterval Δ i` is measurable. -/
lemma measurableSet_binInterval (Δ : ℝ) (i : ℤ) : MeasurableSet (binInterval Δ i) :=
  measurableSet_Ioo

/-- For $\Delta > 0$, bin intervals $I_i$ and $I_j$ for distinct integers $i \neq j$ are
disjoint. -/
lemma disjoint_binInterval {Δ : ℝ} (hΔ : 0 < Δ) {i j : ℤ} (hij : i ≠ j) :
    Disjoint (binInterval Δ i) (binInterval Δ j) := by
  rw [Set.disjoint_left]; intro z hzi hzj; rw [mem_binInterval] at hzi hzj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    nlinarith [hzi.2, hzj.1]
  · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    nlinarith [hzj.2, hzi.1]

/-- For $\Delta > 0$, the family $\{I_i\}_{i \in \mathbb{Z}}$ is pairwise disjoint. -/
lemma pairwise_disjoint_binInterval {Δ : ℝ} (hΔ : 0 < Δ) :
    Pairwise (Disjoint on binInterval Δ) := fun _ _ hij ↦ disjoint_binInterval hΔ hij

/-- Lebesgue volume of `binInterval Δ i` is $\mathrm{ofReal}\,\Delta$. -/
@[simp, grind =]
lemma volume_binInterval (Δ : ℝ) (i : ℤ) : volume (binInterval Δ i) = ENNReal.ofReal Δ := by
  rw [binInterval_def, Real.volume_Ioo]; congr 1; ring

/-- Negating a point in `binInterval Δ i` lands in `binInterval Δ (-i)`. -/
lemma neg_mem_binInterval {Δ : ℝ} {i : ℤ} {z : ℝ} :
    -z ∈ binInterval Δ (-i) ↔ z ∈ binInterval Δ i := by
  simp only [mem_binInterval, Int.cast_neg]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Preimage of `binInterval Δ i` under negation is `binInterval Δ (-i)`. -/
lemma preimage_neg_binInterval (Δ : ℝ) (i : ℤ) :
    Neg.neg ⁻¹' binInterval Δ i = binInterval Δ (-i) := by
  ext z; simp only [mem_preimage]; rw [← neg_neg i]
  simpa only [neg_neg] using (neg_mem_binInterval (Δ := Δ) (i := -i) (z := z))

/-- Characterization of the integer bin index $i = \lfloor z/\Delta + 1/2 \rfloor$ when $z \in
I_i$. -/
lemma floor_div_add_half_eq_of_mem_binInterval {Δ : ℝ} (hΔ : 0 < Δ) {i : ℤ} {z : ℝ}
    (hz : z ∈ binInterval Δ i) : Int.floor (z / Δ + 1 / 2) = i := by
  rw [mem_binInterval] at hz; rw [Int.floor_eq_iff]
  exact ⟨by linarith [(lt_div_iff₀ hΔ).mpr hz.1], by linarith [(div_lt_iff₀ hΔ).mpr hz.2]⟩

/-- For $\Delta > 0$, any point not in any open bin $I_i$ is a breakpoint $(k + 1/2)\Delta$. -/
lemma eq_breakpoint_of_notMem_iUnion_binInterval {Δ : ℝ} (hΔ : 0 < Δ) {z : ℝ}
    (hz : z ∉ ⋃ i : ℤ, binInterval Δ i) : ∃ k : ℤ, z = (k + 1 / 2 : ℝ) * Δ := by
  set k := Int.floor (z / Δ + 1 / 2)
  have hk_le : (k : ℝ) ≤ z / Δ + 1 / 2 := Int.floor_le _
  have hk_lt : z / Δ + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hnot : z ∉ binInterval Δ k := fun hm ↦ hz (mem_iUnion.mpr ⟨k, hm⟩)
  rw [mem_binInterval, not_and_or, not_lt, not_lt] at hnot
  rcases hnot with hle | hge
  · refine ⟨k - 1, ?_⟩
    have heq : z / Δ = (k : ℝ) - 1 / 2 := le_antisymm ((div_le_iff₀ hΔ).mpr hle) (by linarith)
    calc z = (z / Δ) * Δ := (div_mul_cancel₀ z hΔ.ne').symm
      _ = (((k - 1 : ℤ) : ℝ) + 1 / 2 : ℝ) * Δ := by rw [heq]; push_cast; ring
  · exfalso; linarith [(le_div_iff₀ hΔ).mpr hge]

/-- Lebesgue almost every $z \in \mathbb{R}$ lies in $\bigcup_{i \in \mathbb{Z}} I_i$ since the
countable set of bin breakpoints has Lebesgue measure zero. -/
theorem ae_mem_iUnion_binInterval {Δ : ℝ} (hΔ : 0 < Δ) :
    ∀ᵐ z ∂volume, z ∈ ⋃ i : ℤ, binInterval Δ i := by
  have hsub : (⋃ i : ℤ, binInterval Δ i)ᶜ ⊆ Set.range (fun k : ℤ ↦ (k + 1 / 2 : ℝ) * Δ) :=
    fun _ hz ↦ let ⟨k, hk⟩ := eq_breakpoint_of_notMem_iUnion_binInterval hΔ hz; ⟨k, hk.symm⟩
  exact ae_iff.mpr (measure_mono_null hsub ((Set.countable_range _).measure_zero volume))

end BinIntervals

section WeightsAndDensities

/-- Symmetric piecewise-constant / geometric-tail bin probability weight:
$p_{|i|}$ for $|i| < N$ and $p_N r^{|i| - N}$ for $|i| \ge N$. -/
@[expose, nolint defsWithUnderscore]
def pcWeight (N : ℕ) (r : ℝ) (p : Fin (N + 1) → ℝ) (i : ℤ) : ℝ :=
  if h : i.natAbs < N then p ⟨i.natAbs, Nat.lt_succ_of_lt h⟩
  else p ⟨N, Nat.lt_succ_self N⟩ * r ^ (i.natAbs - N)

/-- Unfolding formula for `pcWeight`. -/
lemma pcWeight_def (N : ℕ) (r : ℝ) (p : Fin (N + 1) → ℝ) (i : ℤ) :
    pcWeight N r p i = if h : i.natAbs < N then p ⟨i.natAbs, Nat.lt_succ_of_lt h⟩
      else p ⟨N, Nat.lt_succ_self N⟩ * r ^ (i.natAbs - N) := rfl

/-- Reflection symmetry `pcWeight N r p (-i) = pcWeight N r p i`. -/
@[simp, grind =]
lemma pcWeight_neg (N : ℕ) (r : ℝ) (p : Fin (N + 1) → ℝ) (i : ℤ) :
    pcWeight N r p (-i) = pcWeight N r p i := by simp only [pcWeight_def, Int.natAbs_neg]

/-- Value of `pcWeight` when $|i| < N$. -/
@[simp, grind =]
lemma pcWeight_of_natAbs_lt {N : ℕ} (r : ℝ) (p : Fin (N + 1) → ℝ) {i : ℤ}
    (h : i.natAbs < N) : pcWeight N r p i = p ⟨i.natAbs, Nat.lt_succ_of_lt h⟩ := by
  rw [pcWeight_def, dite_eq_left h]

/-- Value of `pcWeight` when $|i| \le N$. -/
@[simp, grind =]
lemma pcWeight_of_natAbs_le {N : ℕ} (r : ℝ) (p : Fin (N + 1) → ℝ) {i : ℤ}
    (h : i.natAbs ≤ N) : pcWeight N r p i = p ⟨i.natAbs, Nat.lt_succ_of_le h⟩ := by
  rcases lt_or_eq_of_le h with hlt | heq
  · rw [pcWeight_of_natAbs_lt r p hlt]
  · simp [pcWeight_def, heq]

/-- Value of `pcWeight` in the geometric tail $|i| \ge N$. -/
@[simp, grind =]
lemma pcWeight_of_le_natAbs {N : ℕ} (r : ℝ) (p : Fin (N + 1) → ℝ) {i : ℤ}
    (h : N ≤ i.natAbs) : pcWeight N r p i = p ⟨N, Nat.lt_succ_self N⟩ * r ^ (i.natAbs - N) := by
  rw [pcWeight_def, dite_eq_right_iff.mpr fun hlt ↦ absurd h (not_le_of_gt hlt)]

/-- `pcWeight` is nonnegative when $p_j \ge 0$ and $r \ge 0$. -/
@[simp]
lemma pcWeight_nonneg {N : ℕ} {r : ℝ} {p : Fin (N + 1) → ℝ}
    (hr : 0 ≤ r) (hp : ∀ j, 0 ≤ p j) (i : ℤ) : 0 ≤ pcWeight N r p i := by
  rw [pcWeight_def]; split_ifs; exacts [hp _, mul_nonneg (hp _) (pow_nonneg hr _)]

/-- `pcWeight` is strictly positive when $p_j > 0$ and $r > 0$. -/
@[simp]
lemma pcWeight_pos {N : ℕ} {r : ℝ} {p : Fin (N + 1) → ℝ}
    (hr : 0 < r) (hp : ∀ j, 0 < p j) (i : ℤ) : 0 < pcWeight N r p i := by
  rw [pcWeight_def]; split_ifs; exacts [hp _, mul_pos (hp _) (pow_pos hr _)]

/-- Affine linearity of `pcWeight` in the probability vector `p`. -/
lemma pcWeight_add_smul (N : ℕ) (r a b : ℝ) (p q : Fin (N + 1) → ℝ) (i : ℤ) :
    pcWeight N r (fun j ↦ a * p j + b * q j) i =
      a * pcWeight N r p i + b * pcWeight N r q i := by
  rw [pcWeight_def, pcWeight_def, pcWeight_def]
  split_ifs <;> ring

/-- Evaluation of `pcWeight` on nonnegative integer casts `(n : ℤ)`. -/
@[simp]
lemma pcWeight_natCast (N : ℕ) (r : ℝ) (p : Fin (N + 1) → ℝ) (n : ℕ) :
    pcWeight N r p (n : ℤ) = if h : n < N then p ⟨n, Nat.lt_succ_of_lt h⟩
      else p ⟨N, Nat.lt_succ_self N⟩ * r ^ (n - N) := by
  simp only [pcWeight_def, Int.natAbs_natCast]

/-- Symmetric piecewise-constant probability density function $f_{\mathbf{p}, r, N, \Delta}(z)$,
equal to `pcWeight N r p i / Δ` on each open bin $I_i$ and $0$ at breakpoints. -/
@[expose, nolint defsWithUnderscore]
noncomputable def pcPdf (N : ℕ) (r Δ : ℝ) (p : Fin (N + 1) → ℝ) (z : ℝ) : ℝ :=
  @ite ℝ (∃ i : ℤ, z ∈ binInterval Δ i) (Classical.propDecidable _)
    (pcWeight N r p (Int.floor (z / Δ + 1 / 2)) / Δ) 0

/-- Unfolding formula for `pcPdf`. -/
lemma pcPdf_def (N : ℕ) (r Δ : ℝ) (p : Fin (N + 1) → ℝ) (z : ℝ) :
    pcPdf N r Δ p z = @ite ℝ (∃ i : ℤ, z ∈ binInterval Δ i) (Classical.propDecidable _)
      (pcWeight N r p (Int.floor (z / Δ + 1 / 2)) / Δ) 0 := rfl

/-- Everywhere-defined floor-based representative of $f_{\mathbf{p}, r, N, \Delta}(z)$ that is
strictly positive everywhere when $p > 0$, $r > 0$, $\Delta > 0$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def pcPdfPos (N : ℕ) (r Δ : ℝ) (p : Fin (N + 1) → ℝ) (z : ℝ) : ℝ :=
  pcWeight N r p (Int.floor (z / Δ + 1 / 2)) / Δ

/-- Unfolding formula for `pcPdfPos`. -/
lemma pcPdfPos_def (N : ℕ) (r Δ : ℝ) (p : Fin (N + 1) → ℝ) (z : ℝ) :
    pcPdfPos N r Δ p z = pcWeight N r p (Int.floor (z / Δ + 1 / 2)) / Δ := rfl

/-- Evaluation of `pcPdf` on `binInterval Δ i` for $\Delta > 0$. -/
lemma pcPdf_of_mem_binInterval (N : ℕ) (r : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (p : Fin (N + 1) → ℝ) {i : ℤ} {z : ℝ} (hz : z ∈ binInterval Δ i) :
    pcPdf N r Δ p z = pcWeight N r p i / Δ := by
  classical
  rw [pcPdf_def, ite_eq_left_iff.mpr fun hn ↦ absurd ⟨i, hz⟩ hn,
    floor_div_add_half_eq_of_mem_binInterval hΔ hz]

/-- Evaluation of `pcPdfPos` on `binInterval Δ i` for $\Delta > 0$. -/
lemma pcPdfPos_of_mem_binInterval (N : ℕ) (r : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (p : Fin (N + 1) → ℝ) {i : ℤ} {z : ℝ} (hz : z ∈ binInterval Δ i) :
    pcPdfPos N r Δ p z = pcWeight N r p i / Δ := by
  rw [pcPdfPos_def, floor_div_add_half_eq_of_mem_binInterval hΔ hz]

/-- On breakpoints $(z \notin \bigcup_i I_i)$, `pcPdf` vanishes. -/
lemma pcPdf_of_notMem_iUnion (N : ℕ) (r Δ : ℝ) (p : Fin (N + 1) → ℝ) {z : ℝ}
    (hz : z ∉ ⋃ i : ℤ, binInterval Δ i) : pcPdf N r Δ p z = 0 := by
  classical
  rw [pcPdf_def, ite_eq_right_iff.mpr fun h ↦ absurd (mem_iUnion.mpr h) hz]

/-- `pcPdfPos` is measurable. -/
lemma measurable_pcPdfPos (N : ℕ) (r Δ : ℝ) (p : Fin (N + 1) → ℝ) :
    Measurable (pcPdfPos N r Δ p) :=
  ((measurable_from_top (f := pcWeight N r p)).comp
    (Int.measurable_floor.comp ((measurable_id.div_const Δ).add_const (1 / 2)))).div_const Δ

/-- `pcPdf` is measurable. -/
lemma measurable_pcPdf (N : ℕ) (r Δ : ℝ) (p : Fin (N + 1) → ℝ) : Measurable (pcPdf N r Δ p) := by
  classical
  have heq : pcPdf N r Δ p = (⋃ i : ℤ, binInterval Δ i).indicator (pcPdfPos N r Δ p) := by
    ext z; by_cases hz : z ∈ ⋃ i : ℤ, binInterval Δ i
    · rw [Set.indicator_of_mem hz, pcPdfPos_def, pcPdf_def,
        ite_eq_left_iff.mpr fun hn ↦ absurd (Set.mem_iUnion.mp hz) hn]
    · rw [Set.indicator_of_notMem hz, pcPdf_of_notMem_iUnion N r Δ p hz]
  rw [heq]
  exact (measurable_pcPdfPos N r Δ p).indicator
    (MeasurableSet.iUnion (measurableSet_binInterval Δ))

/-- For $\Delta > 0$, `pcPdf` equals `pcPdfPos` Lebesgue almost everywhere. -/
lemma pcPdf_eq_ae_pcPdfPos (N : ℕ) (r : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (p : Fin (N + 1) → ℝ) :
    pcPdf N r Δ p =ᵐ[volume] pcPdfPos N r Δ p := by
  filter_upwards [ae_mem_iUnion_binInterval hΔ] with z hz
  obtain ⟨i, hzi⟩ := mem_iUnion.mp hz
  rw [pcPdf_of_mem_binInterval N r hΔ p hzi, pcPdfPos_of_mem_binInterval N r hΔ p hzi]

/-- Reflection symmetry `pcPdf N r Δ p (-z) = pcPdf N r Δ p z` for all $z \in \mathbb{R}$ when
$\Delta > 0$. -/
@[simp, grind =]
lemma pcPdf_neg (N : ℕ) (r : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (p : Fin (N + 1) → ℝ) (z : ℝ) :
    pcPdf N r Δ p (-z) = pcPdf N r Δ p z := by
  classical
  by_cases hz : ∃ i : ℤ, z ∈ binInterval Δ i
  · obtain ⟨i, hzi⟩ := hz
    rw [pcPdf_of_mem_binInterval N r hΔ p (neg_mem_binInterval.mpr hzi),
      pcPdf_of_mem_binInterval N r hΔ p hzi, pcWeight_neg]
  · have hneg : ¬ ∃ i : ℤ, -z ∈ binInterval Δ i := fun ⟨i, hi⟩ ↦ hz ⟨-i, by
      simpa using (neg_mem_binInterval (Δ := Δ) (i := i) (z := -z)).mpr hi⟩
    rw [pcPdf_def, pcPdf_def, ite_eq_right_iff.mpr fun hex ↦ absurd hex hneg,
      ite_eq_right_iff.mpr fun hex ↦ absurd hex hz]

/-- `pcPdf` is nonnegative everywhere when $p_j \ge 0$, $r \ge 0$, $\Delta > 0$. -/
lemma pcPdf_nonneg {N : ℕ} {r Δ : ℝ} (hr : 0 ≤ r) (hΔ : 0 < Δ) {p : Fin (N + 1) → ℝ}
    (hp : ∀ j, 0 ≤ p j) (z : ℝ) : 0 ≤ pcPdf N r Δ p z := by
  classical
  by_cases hz : ∃ i : ℤ, z ∈ binInterval Δ i
  · obtain ⟨i, hzi⟩ := hz
    rw [pcPdf_of_mem_binInterval N r hΔ p hzi]; exact div_nonneg (pcWeight_nonneg hr hp i) hΔ.le
  · rw [pcPdf_def, ite_eq_right_iff.mpr fun hex ↦ absurd hex hz]

/-- `pcPdfPos` is nonnegative everywhere when $p_j \ge 0$, $r \ge 0$, $\Delta > 0$. -/
lemma pcPdfPos_nonneg {N : ℕ} {r Δ : ℝ} (hr : 0 ≤ r) (hΔ : 0 < Δ) {p : Fin (N + 1) → ℝ}
    (hp : ∀ j, 0 ≤ p j) (z : ℝ) : 0 ≤ pcPdfPos N r Δ p z :=
  div_nonneg (pcWeight_nonneg hr hp _) hΔ.le

/-- `pcPdfPos` is strictly positive everywhere when $p_j > 0$, $r > 0$, $\Delta > 0$. -/
@[simp]
lemma pcPdfPos_pos {N : ℕ} {r Δ : ℝ} (hr : 0 < r) (hΔ : 0 < Δ) {p : Fin (N + 1) → ℝ}
    (hp : ∀ j, 0 < p j) (z : ℝ) : 0 < pcPdfPos N r Δ p z :=
  div_pos (pcWeight_pos hr hp _) hΔ

end WeightsAndDensities

section NormalizationAndMeasures

/-- Symmetric geometric-tail probability normalization constraint:
$p_0 + 2 \sum_{j=1}^{N-1} p_j + \frac{2 p_N}{1 - r} = 1$. -/
@[expose, nolint defsWithUnderscore]
def IsNormalizedWeights (N : ℕ) (r : ℝ) (p : Fin (N + 1) → ℝ) : Prop :=
  p ⟨0, Nat.zero_lt_succ N⟩ +
    2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc) +
    2 * p ⟨N, Nat.lt_succ_self N⟩ / (1 - r) = 1

/-- Unfolding formula for `IsNormalizedWeights`. -/
lemma isNormalizedWeights_def (N : ℕ) (r : ℝ) (p : Fin (N + 1) → ℝ) :
    IsNormalizedWeights N r p =
      (p ⟨0, Nat.zero_lt_succ N⟩ +
        2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc) +
        2 * p ⟨N, Nat.lt_succ_self N⟩ / (1 - r) = 1) := rfl

/-- Characterization of `IsNormalizedWeights`. -/
@[simp, grind =]
lemma isNormalizedWeights_iff {N : ℕ} {r : ℝ} {p : Fin (N + 1) → ℝ} :
    IsNormalizedWeights N r p ↔
      p ⟨0, Nat.zero_lt_succ N⟩ +
        2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc) +
        2 * p ⟨N, Nat.lt_succ_self N⟩ / (1 - r) = 1 := Iff.rfl

/-- Symmetry-splitting `HasSum` over $\mathbb{Z}$ from positive indices $n + 1$. -/
lemma hasSum_symm_nat_and_neg_add_one (f : ℤ → ℝ) (hf_neg : ∀ i, f (-i) = f i)
    {a : ℝ} (hpos : HasSum (fun n : ℕ ↦ f (n + 1 : ℕ)) a) : HasSum f (f 0 + 2 * a) := by
  have hnat : HasSum (fun n : ℕ ↦ f n) (f 0 + a) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero, add_sub_cancel_left]
    simpa using hpos
  have hneg : HasSum (fun n : ℕ ↦ f (-(n + 1 : ℕ))) a :=
    hpos.congr_fun fun n ↦ by simpa using hf_neg (n + 1 : ℕ)
  simpa [add_comm, add_left_comm, add_assoc, two_mul] using HasSum.of_nat_of_neg_add_one hnat hneg

private lemma sum_fin_eq_sum_range_succ {N : ℕ} (hN : 0 < N) (u : ℕ → ℝ) :
    (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else u j.1) =
      ∑ i ∈ Finset.range (N - 1), u (i + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i = 0 then (0 : ℝ) else u i) N]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [Finset.sum_range_succ']; simp

/-- Positive-index `HasSum` decomposition for `pcWeight N r p (n + 1) * g (n + 1)`. -/
lemma hasSum_pcWeight_tail_mul {N : ℕ} (hN : 0 < N) {r : ℝ} (p : Fin (N + 1) → ℝ)
    (g : ℤ → ℝ)
    (hgs : HasSum (fun k : ℕ ↦ r ^ k * g (k + N : ℕ)) (∑' k : ℕ, r ^ k * g (k + N : ℕ))) :
    HasSum (fun n : ℕ ↦ pcWeight N r p (n + 1 : ℕ) * g (n + 1 : ℕ))
      ((∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc * g (j.1 : ℤ)) +
        p ⟨N, Nat.lt_succ_self N⟩ * ∑' k : ℕ, r ^ k * g (k + N : ℕ)) := by
  have hshift : HasSum (fun n : ℕ ↦ pcWeight N r p ((n + (N - 1) : ℕ) + 1 : ℕ) *
      g ((n + (N - 1) : ℕ) + 1 : ℕ))
      (p ⟨N, Nat.lt_succ_self N⟩ * ∑' k : ℕ, r ^ k * g (k + N : ℕ)) := by
    refine (hgs.mul_left (p ⟨N, Nat.lt_succ_self N⟩)).congr_fun fun k ↦ ?_
    have hk_eq : (k + (N - 1) : ℕ) + 1 = k + N := by omega
    have hk_le : N ≤ (((k + N : ℕ) : ℤ)).natAbs := by rw [Int.natAbs_natCast]; omega
    rw [hk_eq, pcWeight_of_le_natAbs r p hk_le, Int.natAbs_natCast, Nat.add_sub_cancel]; ring
  rw [hasSum_nat_add_iff (N - 1)
    (f := fun n : ℕ ↦ pcWeight N r p (n + 1 : ℕ) * g (n + 1 : ℕ))] at hshift
  let u : ℕ → ℝ := fun i ↦ if h : i < N then p ⟨i, Nat.lt_succ_of_lt h⟩ * g (i : ℤ) else 0
  have hu : ∑ j : Fin N, (if j.1 = 0 then (0 : ℝ) else p j.castSucc * g (j.1 : ℤ)) =
      ∑ j : Fin N, (if j.1 = 0 then (0 : ℝ) else u j.1) :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hcast : j.castSucc = ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := rfl
      by_cases hj : j.1 = 0
      · simp [hj]
      · simp [hj, u, j.2, hcast]
  have hfin : ∑ i ∈ Finset.range (N - 1), pcWeight N r p (i + 1 : ℕ) * g (i + 1 : ℕ) =
      ∑ i ∈ Finset.range (N - 1), u (i + 1) := Finset.sum_congr rfl fun i hi ↦ by
    have hi_lt : i + 1 < N := by rw [Finset.mem_range] at hi; omega
    have hi_abs : (((i + 1 : ℕ) : ℤ)).natAbs < N := by rw [Int.natAbs_natCast]; exact hi_lt
    rw [pcWeight_of_natAbs_lt r p hi_abs]; simp only [u, hi_lt, ↓reduceDIte, Int.natAbs_natCast]
  rw [hu, sum_fin_eq_sum_range_succ hN u, ← hfin]; simpa [add_comm] using hshift

/-- Exact `HasSum` for `pcWeight N r p i * g i` when $N \ge 1$, $g$ is even, and the geometric
tail is summable. -/
lemma hasSum_pcWeight_mul {N : ℕ} (hN : 0 < N) {r : ℝ} (p : Fin (N + 1) → ℝ) {g : ℤ → ℝ}
    (hg_symm : ∀ i, g (-i) = g i) (hgs : Summable fun k : ℕ ↦ r ^ k * g (k + N : ℕ)) :
    HasSum (fun i : ℤ ↦ pcWeight N r p i * g i)
      (p ⟨0, Nat.zero_lt_succ N⟩ * g 0 +
        2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc * g (j.1 : ℤ)) +
        2 * p ⟨N, Nat.lt_succ_self N⟩ * ∑' k : ℕ, r ^ k * g (k + N : ℕ)) := by
  have hpos := hasSum_pcWeight_tail_mul hN p g hgs.hasSum
  have h0 : pcWeight N r p 0 * g 0 = p ⟨0, Nat.zero_lt_succ N⟩ * g 0 := by
    rw [pcWeight_of_natAbs_lt r p (by simpa using hN)]; rfl
  have htot := hasSum_symm_nat_and_neg_add_one (fun i ↦ pcWeight N r p i * g i)
    (fun i ↦ by rw [pcWeight_neg, hg_symm]) hpos
  rw [h0] at htot; simpa [mul_add, mul_assoc, add_assoc] using htot

/-- Exact `HasSum` for `pcWeight N r p` over $\mathbb{Z}$ when $N \ge 1$ and $0 \le r < 1$. -/
lemma hasSum_pcWeight {N : ℕ} (hN : 0 < N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (p : Fin (N + 1) → ℝ) :
    HasSum (pcWeight N r p)
      (p ⟨0, Nat.zero_lt_succ N⟩ +
        2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc) +
        2 * p ⟨N, Nat.lt_succ_self N⟩ / (1 - r)) := by
  have hmul := hasSum_pcWeight_mul hN p (g := fun _ ↦ (1 : ℝ)) (fun _ ↦ rfl)
    (by simpa using summable_geometric_of_lt_one hr0 hr1)
  rw [show (∑' k : ℕ, r ^ k * (1 : ℝ)) = (1 - r)⁻¹ by
    simpa using tsum_geometric_of_lt_one hr0 hr1] at hmul
  simpa [div_eq_mul_inv] using hmul

private lemma hasSum_pcWeight_one_of_isNormalized {N : ℕ} (hN : 0 < N) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) {p : Fin (N + 1) → ℝ} (hp_norm : IsNormalizedWeights N r p) :
    HasSum (pcWeight N r p) 1 :=
  isNormalizedWeights_iff.mp hp_norm ▸ hasSum_pcWeight hN hr0 hr1 p

private lemma hasSum_ennreal_ofReal_pcWeight {N : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) {S : ℝ} (hsum : HasSum (pcWeight N r p) S) :
    HasSum (fun i : ℤ ↦ ENNReal.ofReal (pcWeight N r p i)) (ENNReal.ofReal S) := by
  have hnn := pcWeight_nonneg hr0 hp
  have hS : 0 ≤ S := hsum.nonneg hnn
  have henn := ENNReal.hasSum_coe.mpr
    (NNReal.hasSum_coe (f := fun i ↦ (⟨pcWeight N r p i, hnn i⟩ : ℝ≥0))
      (r := (⟨S, hS⟩ : ℝ≥0)) |>.mp hsum)
  convert henn using 1
  · ext i; exact ENNReal.ofReal_eq_coe_nnreal (hnn i)
  · exact ENNReal.ofReal_eq_coe_nnreal hS

private lemma lintegral_pcPdf {N : ℕ} (hN : 0 < N) {r Δ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hΔ : 0 < Δ) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) :
    ∫⁻ z, ENNReal.ofReal (pcPdf N r Δ p z) ∂volume =
      ENNReal.ofReal (p ⟨0, Nat.zero_lt_succ N⟩ +
        2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc) +
        2 * p ⟨N, Nat.lt_succ_self N⟩ / (1 - r)) := by
  have hcover : ∫⁻ z, ENNReal.ofReal (pcPdf N r Δ p z) ∂volume =
      ∫⁻ z in ⋃ i : ℤ, binInterval Δ i, ENNReal.ofReal (pcPdf N r Δ p z) ∂volume := by
    rw [← setLIntegral_univ]
    exact (setLIntegral_congr (ae_eq_univ.mpr (ae_mem_iUnion_binInterval hΔ))).symm
  rw [hcover, lintegral_iUnion (measurableSet_binInterval Δ) (pairwise_disjoint_binInterval hΔ)]
  have hbin : ∀ i : ℤ, ∫⁻ z in binInterval Δ i, ENNReal.ofReal (pcPdf N r Δ p z) ∂volume =
      ENNReal.ofReal (pcWeight N r p i) := fun i ↦ by
    have hc : (fun z ↦ ENNReal.ofReal (pcPdf N r Δ p z)) =ᵐ[volume.restrict (binInterval Δ i)]
        fun _ ↦ ENNReal.ofReal (pcWeight N r p i / Δ) := by
      filter_upwards [ae_restrict_mem (measurableSet_binInterval Δ i)] with z hz
      rw [pcPdf_of_mem_binInterval N r hΔ p hz]
    rw [lintegral_congr_ae hc, setLIntegral_const, volume_binInterval Δ i, ← ENNReal.ofReal_mul
      (div_nonneg (pcWeight_nonneg hr0 hp i) hΔ.le), div_mul_cancel₀ _ hΔ.ne']
  simp_rw [hbin]
  exact (hasSum_ennreal_ofReal_pcWeight hr0 hp (hasSum_pcWeight hN hr0 hr1 p)).tsum_eq

/-- Continuous symmetric piecewise-constant noise distribution on $\mathbb{R}$, defined as
`volume.withDensity (fun z ↦ ENNReal.ofReal (pcPdf N r Δ p z))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def continuousNoiseMeasure (N : ℕ) (r Δ : ℝ) (p : Fin (N + 1) → ℝ) :
    Measure ℝ :=
  volume.withDensity fun z ↦ ENNReal.ofReal (pcPdf N r Δ p z)

/-- Unfolding formula for `continuousNoiseMeasure`. -/
lemma continuousNoiseMeasure_def (N : ℕ) (r Δ : ℝ) (p : Fin (N + 1) → ℝ) :
    continuousNoiseMeasure N r Δ p =
      volume.withDensity fun z ↦ ENNReal.ofReal (pcPdf N r Δ p z) := rfl

/-- `continuousNoiseMeasure` coincides with the density measure of `pcPdfPos`. -/
lemma continuousNoiseMeasure_eq_withDensity_pcPdfPos (N : ℕ) (r : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (p : Fin (N + 1) → ℝ) :
    continuousNoiseMeasure N r Δ p =
      volume.withDensity fun z ↦ ENNReal.ofReal (pcPdfPos N r Δ p z) :=
  withDensity_congr_ae (by filter_upwards [pcPdf_eq_ae_pcPdfPos N r hΔ p] with z hz; rw [hz])

/-- Affine convexity/linearity of `continuousNoiseMeasure` in nonnegative probability vectors. -/
lemma continuousNoiseMeasure_add_smul {N : ℕ} {r Δ : ℝ} (hr0 : 0 ≤ r) (hΔ : 0 < Δ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p q : Fin (N + 1) → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) :
    continuousNoiseMeasure N r Δ (fun j ↦ a * p j + b * q j) =
      ENNReal.ofReal a • continuousNoiseMeasure N r Δ p +
        ENNReal.ofReal b • continuousNoiseMeasure N r Δ q := by
  rw [continuousNoiseMeasure_eq_withDensity_pcPdfPos N r hΔ,
    continuousNoiseMeasure_eq_withDensity_pcPdfPos N r hΔ,
    continuousNoiseMeasure_eq_withDensity_pcPdfPos N r hΔ]
  have hfun : (fun z ↦ ENNReal.ofReal (pcPdfPos N r Δ (fun j ↦ a * p j + b * q j) z)) =
      (ENNReal.ofReal a • fun z ↦ ENNReal.ofReal (pcPdfPos N r Δ p z)) +
        (ENNReal.ofReal b • fun z ↦ ENNReal.ofReal (pcPdfPos N r Δ q z)) := by
    ext z
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hlin : pcPdfPos N r Δ (fun j ↦ a * p j + b * q j) z =
        a * pcPdfPos N r Δ p z + b * pcPdfPos N r Δ q z := by
      simp only [pcPdfPos_def, pcWeight_add_smul]; ring
    rw [hlin, ENNReal.ofReal_add (mul_nonneg ha (pcPdfPos_nonneg hr0 hΔ hp z))
      (mul_nonneg hb (pcPdfPos_nonneg hr0 hΔ hq z)),
      ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  rw [hfun, withDensity_add_left
    ((measurable_pcPdfPos N r Δ p).ennreal_ofReal.const_smul _),
    withDensity_smul _ (measurable_pcPdfPos N r Δ p).ennreal_ofReal,
    withDensity_smul _ (measurable_pcPdfPos N r Δ q).ennreal_ofReal]

/-- Under $N \ge 1$, $0 \le r < 1$, $\Delta > 0$, $p \ge 0$, and the normalization constraint,
`continuousNoiseMeasure N r Δ p` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_continuousNoiseMeasure {N : ℕ} (hN : 0 < N) {r Δ : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hΔ : 0 < Δ) {p : Fin (N + 1) → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hp_norm : IsNormalizedWeights N r p) :
    IsProbabilityMeasure (continuousNoiseMeasure N r Δ p) :=
  ⟨by rw [continuousNoiseMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_pcPdf hN hr0 hr1 hΔ hp, isNormalizedWeights_iff.mp hp_norm,
    ENNReal.ofReal_one]⟩

/-- The identity random variable under `continuousNoiseMeasure` has PDF `ENNReal.ofReal ∘ pcPdf`
with respect to Lebesgue measure. -/
theorem hasPDF_continuousNoiseMeasure (N : ℕ) (r Δ : ℝ) (p : Fin (N + 1) → ℝ) :
    HasPDF id (continuousNoiseMeasure N r Δ p) volume :=
  hasPDF_of_hasLaw_withDensity (measurable_pcPdf N r Δ p).ennreal_ofReal.aemeasurable
    ⟨aemeasurable_id, by simp [continuousNoiseMeasure_def]⟩

/-- The Radon–Nikodym derivative of `continuousNoiseMeasure` with respect to Lebesgue measure
is `ENNReal.ofReal ∘ pcPdf`. -/
theorem pdf_continuousNoiseMeasure (N : ℕ) (r Δ : ℝ) (p : Fin (N + 1) → ℝ) :
    pdf id (continuousNoiseMeasure N r Δ p) volume =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (pcPdf N r Δ p z) :=
  pdf_eq_of_hasLaw_withDensity (measurable_pcPdf N r Δ p).ennreal_ofReal.aemeasurable
    ⟨aemeasurable_id, by simp [continuousNoiseMeasure_def]⟩

/-- Integrability transfer for `continuousNoiseMeasure`. -/
lemma integrable_continuousNoiseMeasure_iff {N : ℕ} {r Δ : ℝ} (hr0 : 0 ≤ r) (hΔ : 0 < Δ)
    {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} :
    Integrable g (continuousNoiseMeasure N r Δ p) ↔
      Integrable (fun z ↦ pcPdf N r Δ p z • g z) volume :=
  integrable_withDensity_ofReal_iff (measurable_pcPdf N r Δ p).aemeasurable
    (ae_of_all _ (pcPdf_nonneg hr0 hΔ hp))

/-- Integral transfer for `continuousNoiseMeasure`. -/
lemma integral_continuousNoiseMeasure {N : ℕ} {r Δ : ℝ} (hr0 : 0 ≤ r) (hΔ : 0 < Δ)
    {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ z, g z ∂continuousNoiseMeasure N r Δ p = ∫ z, pcPdf N r Δ p z • g z ∂volume :=
  integral_withDensity_ofReal (measurable_pcPdf N r Δ p).aemeasurable
    (ae_of_all _ (pcPdf_nonneg hr0 hΔ hp)) g

/-- Reflection invariance of `continuousNoiseMeasure`: $P_{-Z} = P_Z$. -/
theorem reflectMeasure_continuousNoiseMeasure (N : ℕ) (r : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (p : Fin (N + 1) → ℝ) :
    reflectMeasure (continuousNoiseMeasure N r Δ p) = continuousNoiseMeasure N r Δ p := by
  have h := MeasurableEquiv.map_withDensity (MeasurableEquiv.neg ℝ) volume
    (fun z ↦ ENNReal.ofReal (pcPdf N r Δ p z))
  have hvol : volume.map (MeasurableEquiv.neg ℝ) = (volume : Measure ℝ) :=
    Measure.map_neg_eq_self (volume : Measure ℝ)
  simpa [reflectMeasure_def, continuousNoiseMeasure_def, MeasurableEquiv.neg_apply,
    MeasurableEquiv.symm_neg, hvol, pcPdf_neg N r hΔ p] using h

/-- `continuousNoiseMeasure` satisfies `IsSymmetricNoise`. -/
theorem isSymmetricNoise_continuousNoiseMeasure (N : ℕ) (r : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (p : Fin (N + 1) → ℝ) :
    IsSymmetricNoise (continuousNoiseMeasure N r Δ p) :=
  reflectMeasure_continuousNoiseMeasure N r hΔ p

/-- Discrete symmetric geometric-tail noise distribution on $\mathbb{Z}$, defined as
`Measure.count.withDensity (fun i ↦ ENNReal.ofReal (pcWeight N r p i))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def discreteNoiseMeasure (N : ℕ) (r : ℝ) (p : Fin (N + 1) → ℝ) :
    Measure ℤ :=
  Measure.count.withDensity fun i : ℤ ↦ ENNReal.ofReal (pcWeight N r p i)

/-- Unfolding formula for `discreteNoiseMeasure`. -/
lemma discreteNoiseMeasure_def (N : ℕ) (r : ℝ) (p : Fin (N + 1) → ℝ) :
    discreteNoiseMeasure N r p =
      Measure.count.withDensity fun i : ℤ ↦ ENNReal.ofReal (pcWeight N r p i) := rfl

/-- Affine convexity/linearity of `discreteNoiseMeasure` in nonnegative probability vectors. -/
lemma discreteNoiseMeasure_add_smul {N : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p q : Fin (N + 1) → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) :
    discreteNoiseMeasure N r (fun j ↦ a * p j + b * q j) =
      ENNReal.ofReal a • discreteNoiseMeasure N r p +
        ENNReal.ofReal b • discreteNoiseMeasure N r q := by
  rw [discreteNoiseMeasure_def, discreteNoiseMeasure_def, discreteNoiseMeasure_def]
  have hfun : (fun i : ℤ ↦ ENNReal.ofReal (pcWeight N r (fun j ↦ a * p j + b * q j) i)) =
      (ENNReal.ofReal a • fun i : ℤ ↦ ENNReal.ofReal (pcWeight N r p i)) +
        (ENNReal.ofReal b • fun i : ℤ ↦ ENNReal.ofReal (pcWeight N r q i)) := by
    ext i
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [pcWeight_add_smul, ENNReal.ofReal_add (mul_nonneg ha (pcWeight_nonneg hr0 hp i))
      (mul_nonneg hb (pcWeight_nonneg hr0 hq i)),
      ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  rw [hfun, withDensity_add_left measurable_from_top,
    withDensity_smul _ measurable_from_top, withDensity_smul _ measurable_from_top]

/-- Singleton measure of `{i}` under `discreteNoiseMeasure`. -/
@[simp, grind =]
lemma discreteNoiseMeasure_singleton (N : ℕ) (r : ℝ) (p : Fin (N + 1) → ℝ) (i : ℤ) :
    discreteNoiseMeasure N r p {i} = ENNReal.ofReal (pcWeight N r p i) := by
  rw [discreteNoiseMeasure_def, withDensity_apply _ (measurableSet_singleton i),
    lintegral_singleton, Measure.count_singleton, mul_one]

/-- Real singleton mass of `{i}` under `discreteNoiseMeasure`. -/
@[simp, grind =]
lemma discreteNoiseMeasure_real_singleton {N : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) (i : ℤ) :
    (discreteNoiseMeasure N r p).real {i} = pcWeight N r p i := by
  rw [measureReal_def, discreteNoiseMeasure_singleton,
    ENNReal.toReal_ofReal (pcWeight_nonneg hr0 hp i)]

/-- Under $N \ge 1$, $0 \le r < 1$, $p \ge 0$, and normalization, `discreteNoiseMeasure N r p`
is a probability measure on $\mathbb{Z}$. -/
theorem isProbabilityMeasure_discreteNoiseMeasure {N : ℕ} (hN : 0 < N) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hp_norm : IsNormalizedWeights N r p) :
    IsProbabilityMeasure (discreteNoiseMeasure N r p) := by
  refine ⟨?_⟩
  rw [discreteNoiseMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count]
  simpa using (hasSum_ennreal_ofReal_pcWeight hr0 hp
    (hasSum_pcWeight_one_of_isNormalized hN hr0 hr1 hp_norm)).tsum_eq

/-- Probability mass function (`PMF ℤ`) associated with `discreteNoiseMeasure N r p`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def discreteNoisePMF {N : ℕ} (hN : 0 < N) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hp_norm : IsNormalizedWeights N r p) : PMF ℤ :=
  ⟨fun i ↦ ENNReal.ofReal (pcWeight N r p i), by
    simpa using hasSum_ennreal_ofReal_pcWeight hr0 hp
      (hasSum_pcWeight_one_of_isNormalized hN hr0 hr1 hp_norm)⟩

/-- Evaluation of `discreteNoisePMF`. -/
@[simp, grind =]
lemma discreteNoisePMF_apply {N : ℕ} (hN : 0 < N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) (hp_norm : IsNormalizedWeights N r p) (i : ℤ) :
    discreteNoisePMF hN hr0 hr1 hp hp_norm i = ENNReal.ofReal (pcWeight N r p i) := rfl

/-- `discreteNoisePMF.toMeasure` equals `discreteNoiseMeasure`. -/
lemma discreteNoisePMF_toMeasure {N : ℕ} (hN : 0 < N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) (hp_norm : IsNormalizedWeights N r p) :
    (discreteNoisePMF hN hr0 hr1 hp hp_norm).toMeasure = discreteNoiseMeasure N r p :=
  Measure.ext_of_singleton fun i ↦ by
    rw [PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i), discreteNoisePMF_apply,
      discreteNoiseMeasure_singleton]

/-- Reflection invariance of `discreteNoiseMeasure`: $P_{-Z} = P_Z$. -/
theorem reflectMeasure_discreteNoiseMeasure (N : ℕ) (r : ℝ) (p : Fin (N + 1) → ℝ) :
    reflectMeasure (discreteNoiseMeasure N r p) = discreteNoiseMeasure N r p :=
  Measure.ext_of_singleton fun i ↦ by
    rw [reflectMeasure_apply _ (measurableSet_singleton i),
      show (Neg.neg ⁻¹' ({i} : Set ℤ)) = ({-i} : Set ℤ) by ext k; simp,
      discreteNoiseMeasure_singleton, discreteNoiseMeasure_singleton, pcWeight_neg]

/-- `discreteNoiseMeasure` satisfies `IsSymmetricNoise`. -/
theorem isSymmetricNoise_discreteNoiseMeasure (N : ℕ) (r : ℝ) (p : Fin (N + 1) → ℝ) :
    IsSymmetricNoise (discreteNoiseMeasure N r p) :=
  reflectMeasure_discreteNoiseMeasure N r p

end NormalizationAndMeasures

section ObjectiveExpressions

/-- Unrestricted finite-sum Hellinger objective $g_\alpha(\mathbf{p}, t)$ valid for all $N \ge 1$
and all integer shifts $t \ge 0$:
$\frac{p_N r}{1 - r}(r^{(1-\alpha)t} + r^{\alpha t}) +
\sum_{j = -t - N}^{N} w_{t+j}^\alpha w_j^{1-\alpha}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gObjUnrestricted (N : ℕ) (r α : ℝ) (p : Fin (N + 1) → ℝ)
    (t : ℕ) : ℝ :=
  (p ⟨N, Nat.lt_succ_self N⟩ * r / (1 - r)) *
      (r ^ ((1 - α) * (t : ℝ)) + r ^ (α * (t : ℝ))) +
    ∑ j ∈ Finset.Icc (-(t : ℤ) - (N : ℤ)) (N : ℤ),
      pcWeight N r p ((t : ℤ) + j) ^ α * pcWeight N r p j ^ (1 - α)

/-- Unfolding formula for `gObjUnrestricted`. -/
lemma gObjUnrestricted_def (N : ℕ) (r α : ℝ) (p : Fin (N + 1) → ℝ) (t : ℕ) :
    gObjUnrestricted N r α p t =
      (p ⟨N, Nat.lt_succ_self N⟩ * r / (1 - r)) *
          (r ^ ((1 - α) * (t : ℝ)) + r ^ (α * (t : ℝ))) +
        ∑ j ∈ Finset.Icc (-(t : ℤ) - (N : ℤ)) (N : ℤ),
          pcWeight N r p ((t : ℤ) + j) ^ α * pcWeight N r p j ^ (1 - α) := rfl

/-- Four-term partitioned Hellinger objective expression:
$\frac{p_N r}{1 - r}(r^{(1-\alpha)t} + r^{\alpha t}) + \sum_{j=-N}^{N-t} p_{|t+j|}^\alpha
p_{|j|}^{1-\alpha} + p_N^\alpha r^{\alpha(t-N)} \sum_{j=N-t+1}^{N} r^{\alpha j} p_{|j|}^{1-\alpha}
+ p_N^{1-\alpha} r^{-N(1-\alpha)} \sum_{j=-t-N}^{-N-1} p_{|t+j|}^\alpha r^{-j(1-\alpha)}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gObjFormula (N : ℕ) (r α : ℝ) (p : Fin (N + 1) → ℝ) (t : ℕ) : ℝ :=
  (p ⟨N, Nat.lt_succ_self N⟩ * r / (1 - r)) *
      (r ^ ((1 - α) * (t : ℝ)) + r ^ (α * (t : ℝ))) +
    (∑ j ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - (t : ℤ)),
      pcWeight N r p ((t : ℤ) + j) ^ α * pcWeight N r p j ^ (1 - α)) +
    p ⟨N, Nat.lt_succ_self N⟩ ^ α * r ^ (α * ((t : ℝ) - (N : ℝ))) *
      (∑ j ∈ Finset.Icc ((N : ℤ) - (t : ℤ) + 1) (N : ℤ),
        r ^ (α * (j : ℝ)) * pcWeight N r p j ^ (1 - α)) +
    p ⟨N, Nat.lt_succ_self N⟩ ^ (1 - α) * r ^ (-(N : ℝ) * (1 - α)) *
      (∑ j ∈ Finset.Icc (-(t : ℤ) - (N : ℤ)) (-(N : ℤ) - 1),
        pcWeight N r p ((t : ℤ) + j) ^ α * r ^ (-(j : ℝ) * (1 - α)))

/-- Unfolding formula for `gObjFormula`. -/
lemma gObjFormula_def (N : ℕ) (r α : ℝ) (p : Fin (N + 1) → ℝ) (t : ℕ) :
    gObjFormula N r α p t =
      (p ⟨N, Nat.lt_succ_self N⟩ * r / (1 - r)) *
          (r ^ ((1 - α) * (t : ℝ)) + r ^ (α * (t : ℝ))) +
        (∑ j ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - (t : ℤ)),
          pcWeight N r p ((t : ℤ) + j) ^ α * pcWeight N r p j ^ (1 - α)) +
        p ⟨N, Nat.lt_succ_self N⟩ ^ α * r ^ (α * ((t : ℝ) - (N : ℝ))) *
          (∑ j ∈ Finset.Icc ((N : ℤ) - (t : ℤ) + 1) (N : ℤ),
            r ^ (α * (j : ℝ)) * pcWeight N r p j ^ (1 - α)) +
        p ⟨N, Nat.lt_succ_self N⟩ ^ (1 - α) * r ^ (-(N : ℝ) * (1 - α)) *
          (∑ j ∈ Finset.Icc (-(t : ℤ) - (N : ℤ)) (-(N : ℤ) - 1),
            pcWeight N r p ((t : ℤ) + j) ^ α * r ^ (-(j : ℝ) * (1 - α))) := rfl

/-- Pure `Fin (N + 1)`-indexed formulation of the partitioned Hellinger objective when
$1 \le t \le 2N + 1$, indexing `p` directly without any tail-extension lookup. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gObjFormulaFin {N : ℕ} (r α : ℝ) (p : Fin (N + 1) → ℝ)
    {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ 2 * N + 1) : ℝ :=
  (p ⟨N, Nat.lt_succ_self N⟩ * r / (1 - r)) *
      (r ^ ((1 - α) * (t : ℝ)) + r ^ (α * (t : ℝ))) +
    (∑ j ∈ (Finset.Icc (-(N : ℤ)) ((N : ℤ) - (t : ℤ))).attach,
      p ⟨((t : ℤ) + j.1).natAbs, by
          have hj := Finset.mem_Icc.mp j.2; omega⟩ ^ α *
        p ⟨j.1.natAbs, by have hj := Finset.mem_Icc.mp j.2; omega⟩ ^ (1 - α)) +
    p ⟨N, Nat.lt_succ_self N⟩ ^ α * r ^ (α * ((t : ℝ) - (N : ℝ))) *
      (∑ j ∈ (Finset.Icc ((N : ℤ) - (t : ℤ) + 1) (N : ℤ)).attach,
        r ^ (α * (j.1 : ℝ)) *
          p ⟨j.1.natAbs, by
              have hj := Finset.mem_Icc.mp j.2; omega⟩ ^ (1 - α)) +
    p ⟨N, Nat.lt_succ_self N⟩ ^ (1 - α) * r ^ (-(N : ℝ) * (1 - α)) *
      (∑ j ∈ (Finset.Icc (-(t : ℤ) - (N : ℤ)) (-(N : ℤ) - 1)).attach,
        p ⟨((t : ℤ) + j.1).natAbs, by
            have hj := Finset.mem_Icc.mp j.2; omega⟩ ^ α *
          r ^ (-(j.1 : ℝ) * (1 - α)))

/-- For $1 \le t \le 2N + 1$, `gObjFormula` agrees identically with `gObjFormulaFin`, referencing
only coordinates $p_0, \dots, p_N$. -/
lemma gObjFormula_eq_gObjFormulaFin {N : ℕ} (r α : ℝ) (p : Fin (N + 1) → ℝ)
    {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ 2 * N + 1) :
    gObjFormula N r α p t = gObjFormulaFin r α p ht1 htN := by
  rw [gObjFormula_def, gObjFormulaFin]
  have hs1 : (∑ j ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - (t : ℤ)),
      pcWeight N r p ((t : ℤ) + j) ^ α * pcWeight N r p j ^ (1 - α)) =
      ∑ j ∈ (Finset.Icc (-(N : ℤ)) ((N : ℤ) - (t : ℤ))).attach,
        p ⟨((t : ℤ) + j.1).natAbs, by have hj := Finset.mem_Icc.mp j.2; omega⟩ ^ α *
          p ⟨j.1.natAbs, by have hj := Finset.mem_Icc.mp j.2; omega⟩ ^ (1 - α) := by
    rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := Finset.mem_Icc.mp j.2
    rw [pcWeight_of_natAbs_le r p (by omega), pcWeight_of_natAbs_le r p (by omega)]
  have hs2 : (∑ j ∈ Finset.Icc ((N : ℤ) - (t : ℤ) + 1) (N : ℤ),
      r ^ (α * (j : ℝ)) * pcWeight N r p j ^ (1 - α)) =
      ∑ j ∈ (Finset.Icc ((N : ℤ) - (t : ℤ) + 1) (N : ℤ)).attach,
        r ^ (α * (j.1 : ℝ)) *
          p ⟨j.1.natAbs, by have hj := Finset.mem_Icc.mp j.2; omega⟩ ^ (1 - α) := by
    rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := Finset.mem_Icc.mp j.2
    rw [pcWeight_of_natAbs_le r p (by omega)]
  have hs3 : (∑ j ∈ Finset.Icc (-(t : ℤ) - (N : ℤ)) (-(N : ℤ) - 1),
      pcWeight N r p ((t : ℤ) + j) ^ α * r ^ (-(j : ℝ) * (1 - α))) =
      ∑ j ∈ (Finset.Icc (-(t : ℤ) - (N : ℤ)) (-(N : ℤ) - 1)).attach,
        p ⟨((t : ℤ) + j.1).natAbs, by have hj := Finset.mem_Icc.mp j.2; omega⟩ ^ α *
          r ^ (-(j.1 : ℝ) * (1 - α)) := by
    rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := Finset.mem_Icc.mp j.2
    rw [pcWeight_of_natAbs_le r p (by omega)]
  rw [hs1, hs2, hs3]

end ObjectiveExpressions

end Papers.arxiv_2504_14730
