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

public import Papers.arxiv_2504_14730.Preliminaries

/-!
# Symmetry and Convexity Optimality for Minimax Rényi DP Noise

This module formalizes Section 3 (Eqs. (11)–(13)) and Theorem 3.1 (`prop:sym-optimality`, with
complete proof from Appendix A) of Gilani et al. (`arXiv:2504.14730v2`).

## Main declarations

- `Papers.arxiv_2504_14730.contShiftSet`, `Papers.arxiv_2504_14730.discShiftSet`:
  continuous shift interval $\mathcal{S} = [-s, s] \subseteq \mathbb{R}$ and discrete shift set
  $\mathcal{S} = \{-s, \dots, s\} \subseteq \mathbb{Z}$.
- `Papers.arxiv_2504_14730.gPointwise`, `Papers.arxiv_2504_14730.gMax`,
  `Papers.arxiv_2504_14730.gMaxReal`, `Papers.arxiv_2504_14730.rdpMax`:
  inner Hellinger objective $g_\alpha(P_Z, t) = H_\alpha(P_Z \Vert T_t P_Z)$ and worst-case shift
  suprema $g_\alpha(P_Z) = \sup_{t \in \mathcal{S}} g_\alpha(P_Z, t)$ and
  $\sup_{t \in \mathcal{S}} D_\alpha(P_Z \Vert T_t P_Z)$.
- `Papers.arxiv_2504_14730.IsFeasibleNoise`, `Papers.arxiv_2504_14730.IsSymmetricNoise`,
  `Papers.arxiv_2504_14730.symmetrizeMeasure`:
  cost-constrained feasible noise distributions $\mathcal{P}_f$, reflection symmetry
  $P_{-Z} = P_Z$, and symmetrization $\frac{1}{2}(P_Z + P_{-Z})$.
- `Papers.arxiv_2504_14730.gPointwise_convex`, `Papers.arxiv_2504_14730.gMax_convex`,
  `Papers.arxiv_2504_14730.gMaxReal_convex`:
  convexity of $g_\alpha(P_Z, t)$ and $g_\alpha(P_Z)$ in $P_Z$ for $\alpha > 1$.
- `Papers.arxiv_2504_14730.isFeasibleNoise_convex`,
  `Papers.arxiv_2504_14730.isFeasibleNoise_reflect`,
  `Papers.arxiv_2504_14730.gPointwise_reflect`, `Papers.arxiv_2504_14730.gMax_reflect`:
  convexity and reflection invariance of $\mathcal{P}_f$ and reflection invariance
  $g_\alpha(P_{-Z}) = g_\alpha(P_Z)$.
- `Papers.arxiv_2504_14730.gMax_symmetrizeMeasure_le`,
  `Papers.arxiv_2504_14730.rdpMax_symmetrizeMeasure_le`,
  `Papers.arxiv_2504_14730.iInf_gMax_symm_eq`,
  `Papers.arxiv_2504_14730.iInf_rdpMax_symm_eq`,
  `Papers.arxiv_2504_14730.exists_symm_minimizer_of_minimizer`:
  **Theorem 3.1 (`prop:sym-optimality`)** — symmetrization dominates any feasible noise
  distribution, infima over all feasible vs symmetric feasible distributions coincide, and every
  optimal noise distribution admits a symmetric optimal counterpart.
- `Papers.arxiv_2504_14730.cont_symmetry_optimality`,
  `Papers.arxiv_2504_14730.disc_symmetry_optimality`,
  `Papers.arxiv_2504_14730.exists_symm_feasible_quadratic_witness`:
  concrete continuous ($\mathbb{R}$) and discrete ($\mathbb{Z}$) specializations and
  non-vacuity witness.

## Source correspondence

From `main.tex` (`arXiv:2504.14730v2`), Section 3 & Appendix A:

- Minimax setup (`main.tex:343-361`, Eqs. (11)–(13)):
  `contShiftSet`, `discShiftSet`, `gPointwise`, `gMax`, `gMaxReal`, `rdpMax`, `IsFeasibleNoise`.
- Theorem 3.1 (`prop:sym-optimality`, `main.tex:363-365`) & Appendix A
  (`main.tex:935-1008`):
  `isFeasibleNoise_convex`, `isFeasibleNoise_reflect`, `gPointwise_convex`, `gMax_convex`,
  `gPointwise_reflect`, `gMax_reflect`, `gMax_symmetrizeMeasure_le`, `rdpMax_symmetrizeMeasure_le`,
  `iInf_gMax_symm_eq`, `iInf_rdpMax_symm_eq`, `exists_symm_minimizer_of_minimizer`,
  `cont_symmetry_optimality`, `disc_symmetry_optimality`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2504_14730

section MinimaxSetup

/-- Continuous sensitivity shift set $\mathcal{S} = [-s, s] \subseteq \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore] def contShiftSet (s : ℝ) : Set ℝ := Set.Icc (-s) s

/-- Unfolding formula for `contShiftSet`. -/
lemma contShiftSet_def (s : ℝ) : contShiftSet s = Set.Icc (-s) s := rfl

/-- Membership characterization for `contShiftSet`. -/
@[simp, grind =]
lemma mem_contShiftSet {s t : ℝ} : t ∈ contShiftSet s ↔ -s ≤ t ∧ t ≤ s := Iff.rfl

/-- Reflection invariance of `contShiftSet`. -/
lemma neg_mem_contShiftSet {s t : ℝ} (ht : t ∈ contShiftSet s) : -t ∈ contShiftSet s := by
  rw [mem_contShiftSet] at ht ⊢
  exact ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩

/-- Discrete sensitivity shift set $\mathcal{S} = \{-s, \dots, s\} \subseteq \mathbb{Z}$. -/
@[expose, nolint defsWithUnderscore] def discShiftSet (s : ℤ) : Set ℤ := Set.Icc (-s) s

/-- Unfolding formula for `discShiftSet`. -/
lemma discShiftSet_def (s : ℤ) : discShiftSet s = Set.Icc (-s) s := rfl

/-- Membership characterization for `discShiftSet`. -/
@[simp, grind =]
lemma mem_discShiftSet {s t : ℤ} : t ∈ discShiftSet s ↔ -s ≤ t ∧ t ≤ s := Iff.rfl

/-- Reflection invariance of `discShiftSet`. -/
lemma neg_mem_discShiftSet {s t : ℤ} (ht : t ∈ discShiftSet s) : -t ∈ discShiftSet s := by
  rw [mem_discShiftSet] at ht ⊢
  exact ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩

variable {Z : Type*} [MeasurableSpace Z]

/-- Pointwise inner Hellinger objective $g_\alpha(P_Z, t) = H_\alpha(P_Z \Vert T_t P_Z)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gPointwise [Add Z] (α : ℝ) (P : Measure Z) (t : Z) : ℝ≥0∞ :=
  hellingerIntegral α P (shiftMeasure t P)

/-- Unfolding formula for `gPointwise`. -/
lemma gPointwise_def [Add Z] (α : ℝ) (P : Measure Z) (t : Z) :
    gPointwise α P t = hellingerIntegral α P (shiftMeasure t P) := rfl

/-- Evaluation of `gPointwise`. -/
@[simp, grind =]
lemma gPointwise_apply [Add Z] (α : ℝ) (P : Measure Z) (t : Z) :
    gPointwise α P t = hellingerIntegral α P (shiftMeasure t P) := rfl

/-- Inner maximization objective $g_\alpha(P_Z) = \sup_{t \in \mathcal{S}} g_\alpha(P_Z, t)$
in $[0, \infty]$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gMax [Add Z] (α : ℝ) (S : Set Z) (P : Measure Z) : ℝ≥0∞ :=
  ⨆ t ∈ S, gPointwise α P t

/-- Unfolding formula for `gMax`. -/
lemma gMax_def [Add Z] (α : ℝ) (S : Set Z) (P : Measure Z) :
    gMax α S P = ⨆ t ∈ S, gPointwise α P t := rfl

/-- Real-valued inner maximization objective $g_\alpha(P_Z) \in \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gMaxReal [Add Z] (α : ℝ) (S : Set Z) (P : Measure Z) : ℝ :=
  (gMax α S P).toReal

/-- Unfolding formula for `gMaxReal`. -/
lemma gMaxReal_def [Add Z] (α : ℝ) (S : Set Z) (P : Measure Z) :
    gMaxReal α S P = (gMax α S P).toReal := rfl

/-- Worst-case Rényi divergence over shifts $t \in \mathcal{S}$:
$\sup_{t \in \mathcal{S}} D_\alpha(P_Z \Vert T_t P_Z)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rdpMax [Add Z] (α : ℝ) (S : Set Z) (P : Measure Z) : ℝ≥0∞ :=
  ⨆ t ∈ S, renyiDiv (ENNReal.ofReal α) P (shiftMeasure t P)

/-- Unfolding formula for `rdpMax`. -/
lemma rdpMax_def [Add Z] (α : ℝ) (S : Set Z) (P : Measure Z) :
    rdpMax α S P = ⨆ t ∈ S, renyiDiv (ENNReal.ofReal α) P (shiftMeasure t P) := rfl

/-- Feasible noise distribution predicate $P_Z \in \mathcal{P}_f$: $P_Z$ is a probability measure
with integrable cost $c$ satisfying $\mathbb{E}_{P_Z}[c(Z)] \le C$. -/
@[expose, nolint defsWithUnderscore]
def IsFeasibleNoise (c : Z → ℝ) (C : ℝ) (P : Measure Z) : Prop :=
  IsProbabilityMeasure P ∧ Integrable c P ∧ ∫ z, c z ∂P ≤ C

/-- Unfolding formula for `IsFeasibleNoise`. -/
lemma isFeasibleNoise_def (c : Z → ℝ) (C : ℝ) (P : Measure Z) :
    IsFeasibleNoise c C P = (IsProbabilityMeasure P ∧ Integrable c P ∧ ∫ z, c z ∂P ≤ C) := rfl

/-- Characterization of `IsFeasibleNoise`. -/
@[simp, grind =]
lemma isFeasibleNoise_iff {c : Z → ℝ} {C : ℝ} {P : Measure Z} :
    IsFeasibleNoise c C P ↔ IsProbabilityMeasure P ∧ Integrable c P ∧ ∫ z, c z ∂P ≤ C := Iff.rfl

/-- Reflection symmetry predicate $P_{-Z} = P_Z$. -/
@[expose, nolint defsWithUnderscore]
def IsSymmetricNoise [Neg Z] (P : Measure Z) : Prop :=
  reflectMeasure P = P

/-- Unfolding formula for `IsSymmetricNoise`. -/
lemma isSymmetricNoise_def [Neg Z] (P : Measure Z) :
    IsSymmetricNoise P = (reflectMeasure P = P) := rfl

/-- Characterization of `IsSymmetricNoise`. -/
@[simp, grind =]
lemma isSymmetricNoise_iff [Neg Z] {P : Measure Z} :
    IsSymmetricNoise P ↔ reflectMeasure P = P := Iff.rfl

/-- Symmetrization of a measure $P_Z$: $\bar{P}_Z = \frac{1}{2} P_Z + \frac{1}{2} P_{-Z}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def symmetrizeMeasure [Neg Z] (P : Measure Z) : Measure Z :=
  ENNReal.ofReal (1 / 2) • P + ENNReal.ofReal (1 / 2) • reflectMeasure P

/-- Unfolding formula for `symmetrizeMeasure`. -/
lemma symmetrizeMeasure_def [Neg Z] (P : Measure Z) :
    symmetrizeMeasure P =
      ENNReal.ofReal (1 / 2) • P + ENNReal.ofReal (1 / 2) • reflectMeasure P := rfl

end MinimaxSetup

section ConvexityAndSymmetry

variable {Z : Type*} [MeasurableSpace Z]

/-- Convex combinations of probability measures are probability measures. -/
lemma isProbabilityMeasure_add_smul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (P Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (ENNReal.ofReal a • P + ENNReal.ofReal b • Q) := by
  refine ⟨?_⟩
  rw [add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]

/-- Convexity of the feasible region $\mathcal{P}_f$: if $P_Z, Q_Z \in \mathcal{P}_f$ and
$a, b \ge 0$ with $a + b = 1$, then $a P_Z + b Q_Z \in \mathcal{P}_f$. -/
theorem isFeasibleNoise_convex {c : Z → ℝ} {C : ℝ} {P Q : Measure Z}
    (hP : IsFeasibleNoise c C P) (hQ : IsFeasibleNoise c C Q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsFeasibleNoise c C (ENNReal.ofReal a • P + ENNReal.ofReal b • Q) := by
  have : IsProbabilityMeasure P := hP.1
  have : IsProbabilityMeasure Q := hQ.1
  refine ⟨isProbabilityMeasure_add_smul ha hb hab P Q, ?_, ?_⟩
  · exact (hP.2.1.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hQ.2.1.smul_measure ENNReal.ofReal_ne_top)
  · rw [integral_add_measure (hP.2.1.smul_measure ENNReal.ofReal_ne_top)
        (hQ.2.1.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
    calc
      a * ∫ z, c z ∂P + b * ∫ z, c z ∂Q ≤ a * C + b * C :=
        add_le_add (mul_le_mul_of_nonneg_left hP.2.2 ha)
          (mul_le_mul_of_nonneg_left hQ.2.2 hb)
      _ = (a + b) * C := by ring
      _ = C := by rw [hab, one_mul]

/-- Reflection invariance of the feasible region $\mathcal{P}_f$: when $c(-z) = c(z)$,
$P_Z \in \mathcal{P}_f \implies P_{-Z} \in \mathcal{P}_f$. -/
theorem isFeasibleNoise_reflect [Neg Z] [MeasurableNeg Z]
    {c : Z → ℝ} (hc_meas : Measurable c) (hc_symm : ∀ z, c (-z) = c z)
    {C : ℝ} {P : Measure Z} (hP : IsFeasibleNoise c C P) :
    IsFeasibleNoise c C (reflectMeasure P) := by
  have : IsProbabilityMeasure P := hP.1
  refine ⟨@isProbabilityMeasure_reflectMeasure Z _ _ _ P hP.1, ?_, ?_⟩
  · rw [reflectMeasure_def, integrable_map_measure hc_meas.aestronglyMeasurable
      measurable_neg.aemeasurable]
    change Integrable (fun z ↦ c (-z)) P
    simpa [hc_symm] using hP.2.1
  · rw [reflectMeasure_def, integral_map measurable_neg.aemeasurable
      hc_meas.aestronglyMeasurable]
    simpa [hc_symm] using hP.2.2

/-- Convexity of $g_\alpha(P_Z, t)$ in $P_Z$ for $\alpha > 1$. -/
theorem gPointwise_convex [Add Z] [MeasurableAdd Z] {α : ℝ} (hα : 1 < α)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (P Q : Measure Z)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (t : Z) :
    gPointwise α (ENNReal.ofReal a • P + ENNReal.ofReal b • Q) t ≤
      ENNReal.ofReal a * gPointwise α P t + ENNReal.ofReal b * gPointwise α Q t := by
  rw [gPointwise_apply, gPointwise_apply, gPointwise_apply, shiftMeasure_add_smul]
  exact hellingerIntegral_smul_add_smul_le ha hb hab hα

/-- Convexity of $g_\alpha(P_Z) = \sup_{t \in \mathcal{S}} g_\alpha(P_Z, t)$ in $P_Z$ for
$\alpha > 1$. -/
theorem gMax_convex [Add Z] [MeasurableAdd Z] {α : ℝ} (hα : 1 < α)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (S : Set Z) (P Q : Measure Z)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    gMax α S (ENNReal.ofReal a • P + ENNReal.ofReal b • Q) ≤
      ENNReal.ofReal a * gMax α S P + ENNReal.ofReal b * gMax α S Q := by
  refine iSup₂_le fun t ht ↦ ?_
  refine (gPointwise_convex hα ha hb hab P Q t).trans ?_
  exact add_le_add (mul_le_mul_right (le_iSup₂ (f := fun t _ ↦ gPointwise α P t) t ht) _)
    (mul_le_mul_right (le_iSup₂ (f := fun t _ ↦ gPointwise α Q t) t ht) _)

/-- Real-valued convexity of $g_\alpha(P_Z)$ in $P_Z$ for $\alpha > 1$ when $g_\alpha(P_Z) < \infty$
and $g_\alpha(Q_Z) < \infty$. -/
theorem gMaxReal_convex [Add Z] [MeasurableAdd Z] {α : ℝ} (hα : 1 < α)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (S : Set Z) {P Q : Measure Z}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : gMax α S P ≠ ∞) (hQ : gMax α S Q ≠ ∞) :
    gMaxReal α S (ENNReal.ofReal a • P + ENNReal.ofReal b • Q) ≤
      a * gMaxReal α S P + b * gMaxReal α S Q := by
  rw [gMaxReal_def, gMaxReal_def, gMaxReal_def]
  have hrhs : ENNReal.ofReal a * gMax α S P + ENNReal.ofReal b * gMax α S Q =
      ENNReal.ofReal (a * (gMax α S P).toReal + b * (gMax α S Q).toReal) := by
    rw [ENNReal.ofReal_add (mul_nonneg ha ENNReal.toReal_nonneg)
        (mul_nonneg hb ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb,
      ENNReal.ofReal_toReal hP, ENNReal.ofReal_toReal hQ]
  have hle : gMax α S (ENNReal.ofReal a • P + ENNReal.ofReal b • Q) ≤
      ENNReal.ofReal (a * (gMax α S P).toReal + b * (gMax α S Q).toReal) :=
    (gMax_convex hα ha hb hab S P Q).trans_eq hrhs
  exact ENNReal.toReal_le_of_le_ofReal
    (add_nonneg (mul_nonneg ha ENNReal.toReal_nonneg) (mul_nonneg hb ENNReal.toReal_nonneg)) hle

/-- Pointwise reflection identity $g_\alpha(P_{-Z}, t) = g_\alpha(P_Z, -t)$. -/
theorem gPointwise_reflect [AddCommGroup Z] [MeasurableAdd Z] [MeasurableNeg Z]
    (α : ℝ) (P : Measure Z) [IsFiniteMeasure P] (t : Z) :
    gPointwise α (reflectMeasure P) t = gPointwise α P (-t) := by
  let e : Z ≃ᵐ Z :=
    { toFun := Neg.neg
      invFun := Neg.neg
      left_inv := neg_neg
      right_inv := neg_neg
      measurable_toFun := measurable_neg
      measurable_invFun := measurable_neg }
  have h1 : (reflectMeasure P).map e = P := by
    change reflectMeasure (reflectMeasure P) = P
    exact reflectMeasure_reflectMeasure P
  have h2 : (shiftMeasure t (reflectMeasure P)).map e = shiftMeasure (-t) P := by
    change reflectMeasure (shiftMeasure t (reflectMeasure P)) = shiftMeasure (-t) P
    rw [shiftMeasure_reflectMeasure, reflectMeasure_reflectMeasure]
  have hf1 : IsFiniteMeasure (reflectMeasure P) :=
    ⟨by rw [reflectMeasure_apply P MeasurableSet.univ, preimage_univ]
        exact measure_lt_top P univ⟩
  have hf2 : IsFiniteMeasure (shiftMeasure t (reflectMeasure P)) :=
    ⟨by rw [shiftMeasure_apply t (reflectMeasure P) (measurable_add_const t) MeasurableSet.univ,
      preimage_univ]; exact measure_lt_top (reflectMeasure P) univ⟩
  rw [gPointwise_def, gPointwise_def, ← hellingerIntegral_map_measurableEquiv α e, h1, h2]

/-- Reflection invariance of the inner maximization $g_\alpha(P_{-Z}) = g_\alpha(P_Z)$ when
$\mathcal{S} = -\mathcal{S}$. -/
theorem gMax_reflect [AddCommGroup Z] [MeasurableAdd Z] [MeasurableNeg Z]
    (α : ℝ) {S : Set Z} (hS : ∀ t ∈ S, -t ∈ S) (P : Measure Z) [IsFiniteMeasure P] :
    gMax α S (reflectMeasure P) = gMax α S P := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun t ht ↦ ?_
    rw [gPointwise_reflect]
    exact le_iSup₂ (f := fun u _ ↦ gPointwise α P u) (-t) (hS t ht)
  · refine iSup₂_le fun t ht ↦ ?_
    have hneg : gPointwise α P t = gPointwise α (reflectMeasure P) (-t) := by
      rw [gPointwise_reflect, neg_neg]
    rw [hneg]
    exact le_iSup₂ (f := fun u _ ↦ gPointwise α (reflectMeasure P) u) (-t) (hS t ht)

end ConvexityAndSymmetry

section SymmetryOptimalityTheorem

variable {Z : Type*} [MeasurableSpace Z]

private lemma renyiDiv_le_of_hellingerIntegral_le {X : Type*} [MeasurableSpace X]
    {P₁ Q₁ P₂ Q₂ : Measure X} {α : ℝ} (hα : 1 < α)
    (hH : hellingerIntegral α P₁ Q₁ ≤ hellingerIntegral α P₂ Q₂) :
    renyiDiv (ENNReal.ofReal α) P₁ Q₁ ≤ renyiDiv (ENNReal.ofReal α) P₂ Q₂ := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  rw [renyiDiv_ofReal hα0 hα.ne', renyiDiv_ofReal hα0 hα.ne']
  refine EReal.toENNReal_le_toENNReal ?_
  exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hH)
    (EReal.coe_nonneg.mpr (inv_nonneg.mpr (sub_pos.mpr hα).le))

/-- `symmetrizeMeasure P` is always reflection-symmetric: $(P_{\mathrm{sym}})_{-Z} =
P_{\mathrm{sym}}$. -/
theorem isSymmetricNoise_symmetrizeMeasure [InvolutiveNeg Z] [MeasurableNeg Z] (P : Measure Z) :
    IsSymmetricNoise (symmetrizeMeasure P) := by
  rw [isSymmetricNoise_iff, symmetrizeMeasure_def, reflectMeasure_add_smul,
    reflectMeasure_reflectMeasure, add_comm]

/-- If $P_Z$ is feasible and $c$ is symmetric, then `symmetrizeMeasure P` is feasible. -/
theorem isFeasibleNoise_symmetrizeMeasure [InvolutiveNeg Z] [MeasurableNeg Z]
    {c : Z → ℝ} (hc_meas : Measurable c) (hc_symm : ∀ z, c (-z) = c z)
    {C : ℝ} {P : Measure Z} (hP : IsFeasibleNoise c C P) :
    IsFeasibleNoise c C (symmetrizeMeasure P) :=
  isFeasibleNoise_convex hP (isFeasibleNoise_reflect hc_meas hc_symm hP)
    (by norm_num) (by norm_num) (by norm_num)

/-- Symmetrization domination for $g_\alpha$:
$g_\alpha(\frac{1}{2}(P_Z + P_{-Z})) \le g_\alpha(P_Z)$ for all $\alpha > 1$ and symmetric
shift sets $\mathcal{S}$. -/
theorem gMax_symmetrizeMeasure_le [AddCommGroup Z] [MeasurableAdd Z] [MeasurableNeg Z]
    {α : ℝ} (hα : 1 < α) {S : Set Z} (hS : ∀ t ∈ S, -t ∈ S)
    (P : Measure Z) [IsProbabilityMeasure P] :
    gMax α S (symmetrizeMeasure P) ≤ gMax α S P := by
  rw [symmetrizeMeasure_def]
  calc
    gMax α S (ENNReal.ofReal (1 / 2) • P + ENNReal.ofReal (1 / 2) • reflectMeasure P)
        ≤ ENNReal.ofReal (1 / 2) * gMax α S P +
            ENNReal.ofReal (1 / 2) * gMax α S (reflectMeasure P) :=
      gMax_convex hα (by norm_num) (by norm_num) (by norm_num) S P (reflectMeasure P)
    _ = ENNReal.ofReal (1 / 2) * gMax α S P + ENNReal.ofReal (1 / 2) * gMax α S P := by
      rw [gMax_reflect α hS P]
    _ = (ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2)) * gMax α S P := by rw [add_mul]
    _ = gMax α S P := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num

/-- Symmetrization domination for worst-case Rényi divergence:
$\sup_{t \in \mathcal{S}} D_\alpha(\bar{P}_Z \Vert T_t \bar{P}_Z) \le
\sup_{t \in \mathcal{S}} D_\alpha(P_Z \Vert T_t P_Z)$. -/
theorem rdpMax_symmetrizeMeasure_le [AddCommGroup Z] [MeasurableAdd Z] [MeasurableNeg Z]
    {α : ℝ} (hα : 1 < α) {S : Set Z} (hS : ∀ t ∈ S, -t ∈ S)
    (P : Measure Z) [IsProbabilityMeasure P] :
    rdpMax α S (symmetrizeMeasure P) ≤ rdpMax α S P := by
  refine iSup₂_le fun t ht ↦ ?_
  have hconv : gPointwise α (symmetrizeMeasure P) t ≤
      ENNReal.ofReal (1 / 2) * gPointwise α P t + ENNReal.ofReal (1 / 2) * gPointwise α P (-t) := by
    rw [symmetrizeMeasure_def, ← gPointwise_reflect α P t]
    exact gPointwise_convex hα (by norm_num) (by norm_num) (by norm_num) P (reflectMeasure P) t
  rcases le_total (gPointwise α P t) (gPointwise α P (-t)) with hle | hle
  · have hH : hellingerIntegral α (symmetrizeMeasure P) (shiftMeasure t (symmetrizeMeasure P)) ≤
        hellingerIntegral α P (shiftMeasure (-t) P) := by
      calc
        gPointwise α (symmetrizeMeasure P) t
            ≤ ENNReal.ofReal (1 / 2) * gPointwise α P t +
                ENNReal.ofReal (1 / 2) * gPointwise α P (-t) := hconv
        _ ≤ ENNReal.ofReal (1 / 2) * gPointwise α P (-t) +
                ENNReal.ofReal (1 / 2) * gPointwise α P (-t) :=
          add_le_add (mul_le_mul_right hle _) le_rfl
        _ = (ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2)) * gPointwise α P (-t) := by
          rw [add_mul]
        _ = gPointwise α P (-t) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
    exact (renyiDiv_le_of_hellingerIntegral_le hα hH).trans
      (le_iSup₂ (f := fun u _ ↦ renyiDiv (ENNReal.ofReal α) P (shiftMeasure u P)) (-t) (hS t ht))
  · have hH : hellingerIntegral α (symmetrizeMeasure P) (shiftMeasure t (symmetrizeMeasure P)) ≤
        hellingerIntegral α P (shiftMeasure t P) := by
      calc
        gPointwise α (symmetrizeMeasure P) t
            ≤ ENNReal.ofReal (1 / 2) * gPointwise α P t +
                ENNReal.ofReal (1 / 2) * gPointwise α P (-t) := hconv
        _ ≤ ENNReal.ofReal (1 / 2) * gPointwise α P t +
                ENNReal.ofReal (1 / 2) * gPointwise α P t :=
          add_le_add le_rfl (mul_le_mul_right hle _)
        _ = (ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2)) * gPointwise α P t := by
          rw [add_mul]
        _ = gPointwise α P t := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
    exact (renyiDiv_le_of_hellingerIntegral_le hα hH).trans
      (le_iSup₂ (f := fun u _ ↦ renyiDiv (ENNReal.ofReal α) P (shiftMeasure u P)) t ht)

/-- Symmetry optimality for the inner Hellinger objective:
$\inf_{P_Z \in \mathcal{P}_f^{\mathrm{sym}}} g_\alpha(P_Z) =
\inf_{P_Z \in \mathcal{P}_f} g_\alpha(P_Z)$. -/
theorem iInf_gMax_symm_eq [AddCommGroup Z] [MeasurableAdd Z] [MeasurableNeg Z]
    {α : ℝ} (hα : 1 < α) {S : Set Z} (hS : ∀ t ∈ S, -t ∈ S)
    {c : Z → ℝ} (hc_meas : Measurable c) (hc_symm : ∀ z, c (-z) = c z) (C : ℝ) :
    (⨅ (P : Measure Z) (_ : IsFeasibleNoise c C P ∧ IsSymmetricNoise P), gMax α S P) =
      ⨅ (P : Measure Z) (_ : IsFeasibleNoise c C P), gMax α S P := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun P hP ↦ ?_
    have : IsProbabilityMeasure P := hP.1
    have hsym_feas : IsFeasibleNoise c C (symmetrizeMeasure P) :=
      isFeasibleNoise_symmetrizeMeasure hc_meas hc_symm hP
    have hsym_symm : IsSymmetricNoise (symmetrizeMeasure P) :=
      isSymmetricNoise_symmetrizeMeasure P
    exact (iInf₂_le (symmetrizeMeasure P) ⟨hsym_feas, hsym_symm⟩).trans
      (gMax_symmetrizeMeasure_le hα hS P)
  · exact le_iInf₂ fun P hP ↦ iInf₂_le P hP.1

/-- Symmetry optimality for minimax Rényi divergence:
$\inf_{P_Z \in \mathcal{P}_f^{\mathrm{sym}}} \sup_{t \in \mathcal{S}} D_\alpha(P_Z \Vert T_t P_Z)
= \inf_{P_Z \in \mathcal{P}_f} \sup_{t \in \mathcal{S}} D_\alpha(P_Z \Vert T_t P_Z)$. -/
theorem iInf_rdpMax_symm_eq [AddCommGroup Z] [MeasurableAdd Z] [MeasurableNeg Z]
    {α : ℝ} (hα : 1 < α) {S : Set Z} (hS : ∀ t ∈ S, -t ∈ S)
    {c : Z → ℝ} (hc_meas : Measurable c) (hc_symm : ∀ z, c (-z) = c z) (C : ℝ) :
    (⨅ (P : Measure Z) (_ : IsFeasibleNoise c C P ∧ IsSymmetricNoise P), rdpMax α S P) =
      ⨅ (P : Measure Z) (_ : IsFeasibleNoise c C P), rdpMax α S P := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun P hP ↦ ?_
    have : IsProbabilityMeasure P := hP.1
    have hsym_feas : IsFeasibleNoise c C (symmetrizeMeasure P) :=
      isFeasibleNoise_symmetrizeMeasure hc_meas hc_symm hP
    have hsym_symm : IsSymmetricNoise (symmetrizeMeasure P) :=
      isSymmetricNoise_symmetrizeMeasure P
    exact (iInf₂_le (symmetrizeMeasure P) ⟨hsym_feas, hsym_symm⟩).trans
      (rdpMax_symmetrizeMeasure_le hα hS P)
  · exact le_iInf₂ fun P hP ↦ iInf₂_le P hP.1

/-- Minimizer preservation for $g_\alpha$ under symmetrization: if $P_Z^* \in \mathcal{P}_f$
minimizes $g_\alpha$ over $\mathcal{P}_f$, then its symmetrization
$\frac{1}{2}(P_Z^* + P_{-Z}^*)$ is feasible, symmetric, and also minimizes $g_\alpha$ over
$\mathcal{P}_f$. -/
theorem exists_symm_minimizer_of_minimizer [AddCommGroup Z] [MeasurableAdd Z] [MeasurableNeg Z]
    {α : ℝ} (hα : 1 < α) {S : Set Z} (hS : ∀ t ∈ S, -t ∈ S)
    {c : Z → ℝ} (hc_meas : Measurable c) (hc_symm : ∀ z, c (-z) = c z) {C : ℝ}
    {Pstar : Measure Z} (hPstar : IsFeasibleNoise c C Pstar)
    (hmin : ∀ Q : Measure Z, IsFeasibleNoise c C Q → gMax α S Pstar ≤ gMax α S Q) :
    ∃ Qstar : Measure Z, IsFeasibleNoise c C Qstar ∧ IsSymmetricNoise Qstar ∧
      (∀ Q : Measure Z, IsFeasibleNoise c C Q → gMax α S Qstar ≤ gMax α S Q) := by
  have : IsProbabilityMeasure Pstar := hPstar.1
  refine ⟨symmetrizeMeasure Pstar, isFeasibleNoise_symmetrizeMeasure hc_meas hc_symm hPstar,
    isSymmetricNoise_symmetrizeMeasure Pstar, fun Q hQ ↦ ?_⟩
  exact (gMax_symmetrizeMeasure_le hα hS Pstar).trans (hmin Q hQ)

/-- Minimizer preservation for minimax Rényi divergence under symmetrization: if
$P_Z^* \in \mathcal{P}_f$ minimizes $\sup_{t \in \mathcal{S}} D_\alpha(P_Z \Vert T_t P_Z)$ over
$\mathcal{P}_f$, then its symmetrization $\frac{1}{2}(P_Z^* + P_{-Z}^*)$ is feasible, symmetric,
and also minimizes $\sup_{t \in \mathcal{S}} D_\alpha(P_Z \Vert T_t P_Z)$ over $\mathcal{P}_f$. -/
theorem exists_symm_rdpMax_minimizer_of_minimizer
    [AddCommGroup Z] [MeasurableAdd Z] [MeasurableNeg Z]
    {α : ℝ} (hα : 1 < α) {S : Set Z} (hS : ∀ t ∈ S, -t ∈ S)
    {c : Z → ℝ} (hc_meas : Measurable c) (hc_symm : ∀ z, c (-z) = c z) {C : ℝ}
    {Pstar : Measure Z} (hPstar : IsFeasibleNoise c C Pstar)
    (hmin : ∀ Q : Measure Z, IsFeasibleNoise c C Q → rdpMax α S Pstar ≤ rdpMax α S Q) :
    ∃ Qstar : Measure Z, IsFeasibleNoise c C Qstar ∧ IsSymmetricNoise Qstar ∧
      (∀ Q : Measure Z, IsFeasibleNoise c C Q → rdpMax α S Qstar ≤ rdpMax α S Q) := by
  have : IsProbabilityMeasure Pstar := hPstar.1
  refine ⟨symmetrizeMeasure Pstar, isFeasibleNoise_symmetrizeMeasure hc_meas hc_symm hPstar,
    isSymmetricNoise_symmetrizeMeasure Pstar, fun Q hQ ↦ ?_⟩
  exact (rdpMax_symmetrizeMeasure_le hα hS Pstar).trans (hmin Q hQ)

/-- Continuous domain ($\mathcal{Z} = \mathbb{R}$, $\mathcal{S} = [-s, s]$) symmetry optimality for
minimax Rényi divergence. -/
theorem cont_symmetry_optimality {α : ℝ} (hα : 1 < α) (s : ℝ)
    {c : ℝ → ℝ} (hc_meas : Measurable c) (hc_symm : ∀ z, c (-z) = c z) (C : ℝ) :
    (⨅ (P : Measure ℝ) (_ : IsFeasibleNoise c C P ∧ IsSymmetricNoise P),
        rdpMax α (contShiftSet s) P) =
      ⨅ (P : Measure ℝ) (_ : IsFeasibleNoise c C P), rdpMax α (contShiftSet s) P :=
  iInf_rdpMax_symm_eq hα (fun _ ht ↦ neg_mem_contShiftSet ht) hc_meas hc_symm C

/-- Discrete domain ($\mathcal{Z} = \mathbb{Z}$, $\mathcal{S} = \{-s, \dots, s\}$) symmetry
optimality for minimax Rényi divergence. -/
theorem disc_symmetry_optimality {α : ℝ} (hα : 1 < α) (s : ℤ)
    {c : ℤ → ℝ} (hc_meas : Measurable c) (hc_symm : ∀ z, c (-z) = c z) (C : ℝ) :
    (⨅ (P : Measure ℤ) (_ : IsFeasibleNoise c C P ∧ IsSymmetricNoise P),
        rdpMax α (discShiftSet s) P) =
      ⨅ (P : Measure ℤ) (_ : IsFeasibleNoise c C P), rdpMax α (discShiftSet s) P :=
  iInf_rdpMax_symm_eq hα (fun _ ht ↦ neg_mem_discShiftSet ht) hc_meas hc_symm C

end SymmetryOptimalityTheorem

section NonVacuityWitness

/-- Non-vacuity witness: on $\mathbb{Z}$ with quadratic cost $c(z) = z^2$, budget $C = 1$, and
sensitivity $s = 1$, the asymmetric distribution $P = \frac{3}{4}\delta_1 + \frac{1}{4}\delta_{-1}$
is feasible ($\mathbb{E}[Z^2] = 1 \le 1$) and asymmetric, while its symmetrization
$\bar{P} = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_{-1}$ is symmetric, feasible, and satisfies
$g_2(\bar{P}) \le g_2(P)$. -/
lemma exists_symm_feasible_quadratic_witness :
    ∃ P : Measure ℤ,
      IsFeasibleNoise (fun z : ℤ ↦ (z : ℝ) ^ 2) 1 P ∧
      ¬ IsSymmetricNoise P ∧
      IsFeasibleNoise (fun z : ℤ ↦ (z : ℝ) ^ 2) 1 (symmetrizeMeasure P) ∧
      IsSymmetricNoise (symmetrizeMeasure P) ∧
      gMax 2 (discShiftSet 1) (symmetrizeMeasure P) ≤ gMax 2 (discShiftSet 1) P := by
  let P : Measure ℤ :=
    ENNReal.ofReal (3 / 4) • Measure.dirac 1 + ENNReal.ofReal (1 / 4) • Measure.dirac (-1)
  have hp : IsProbabilityMeasure P :=
    isProbabilityMeasure_add_smul (by norm_num) (by norm_num) (by norm_num)
      (Measure.dirac 1) (Measure.dirac (-1))
  have hc_meas : Measurable (fun z : ℤ ↦ (z : ℝ) ^ 2) := measurable_from_top
  have hc_symm : ∀ z : ℤ, ((-z : ℤ) : ℝ) ^ 2 = (z : ℝ) ^ 2 := fun z ↦ by push_cast; ring
  have hint1 : Integrable (fun z : ℤ ↦ (z : ℝ) ^ 2) (Measure.dirac (1 : ℤ)) :=
    integrable_dirac (by norm_num)
  have hint2 : Integrable (fun z : ℤ ↦ (z : ℝ) ^ 2) (Measure.dirac (-1 : ℤ)) :=
    integrable_dirac (by norm_num)
  have hintP : Integrable (fun z : ℤ ↦ (z : ℝ) ^ 2) P :=
    (hint1.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hint2.smul_measure ENNReal.ofReal_ne_top)
  have hcostP : ∫ z : ℤ, (z : ℝ) ^ 2 ∂P ≤ 1 := by
    rw [integral_add_measure (hint1.smul_measure ENNReal.ofReal_ne_top)
        (hint2.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
    norm_num
  have hfeas : IsFeasibleNoise (fun z : ℤ ↦ (z : ℝ) ^ 2) 1 P := ⟨hp, hintP, hcostP⟩
  have hnsymm : ¬ IsSymmetricNoise P := by
    rw [isSymmetricNoise_iff]
    intro heq
    have hval1 : P {1} = ENNReal.ofReal (3 / 4) := by simp [P]
    have hval2 : reflectMeasure P {1} = ENNReal.ofReal (1 / 4) := by
      rw [reflectMeasure_apply P (MeasurableSet.singleton 1)]
      have hpre : (Neg.neg ⁻¹' ({1} : Set ℤ)) = ({-1} : Set ℤ) := by ext z; simp
      rw [hpre]
      simp [P]
    rw [heq, hval1] at hval2
    have hle : ENNReal.ofReal (3 / 4) ≤ ENNReal.ofReal (1 / 4) := le_of_eq hval2
    rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
    norm_num at hle
  refine ⟨P, hfeas, hnsymm, isFeasibleNoise_symmetrizeMeasure hc_meas hc_symm hfeas,
    isSymmetricNoise_symmetrizeMeasure P,
    gMax_symmetrizeMeasure_le one_lt_two (fun _ ht ↦ neg_mem_discShiftSet ht) P⟩

end NonVacuityWitness

end Papers.arxiv_2504_14730
