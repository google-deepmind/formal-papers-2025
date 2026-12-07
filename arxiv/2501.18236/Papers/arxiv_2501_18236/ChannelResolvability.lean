module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Li, Matthias Frey, Ehsan Tohidi,
   Igor Bjelaković, Sławomir Stańczak, "RIS-assisted Physical Layer Security", arXiv:2501.18236
   (v1), https://arxiv.org/abs/2501.18236. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedDifferences
public import Papers.arxiv_2501_18236.AuxiliaryResults
public import Papers.arxiv_2501_18236.SystemModel

import PaperLib.InformationTheory.Renyi.Hellinger
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Channel Resolvability and Distinguishing Security Achievability

Channel-resolvability concentration and exponential expectation decay bounds for distinguishing
security in `arXiv:2501.18236v1` under standard Lean axioms.

## Source correspondence

In `arXiv:2501.18236v1`:
- `sections/4-Main_Results.tex:89-117`, Subsection 4.2.1, Eqs. (16)–(19): `resolvabilityTV`,
  `measurable_resolvabilityTV`, `resolvabilityTV_eq_of_ne`,
  `probTvDist_eveCondOutput_eq_of_diff_one`, `hasBoundedDifferences_resolvabilityTV`,
  `abs_resolvabilityTV_sub_le`, and `measureReal_resolvabilityTV_sub_integral_ge_le`.
- `sections/4-Main_Results.tex:129-151, 181`, Subsection 4.2.1, Eqs. (21), (25)–(26), and (34):
  `resolvabilityTypicalSet`, `resolvabilityAtypicalSet`, `resolvabilityTypicalSlice`,
  `resolvabilityAtypicalSlice`, `typicalOutputPart`, `atypicalOutputPart`,
  `eveCondOutput_eq_typical_add_atypical`, and `expect_atypicalOutputPart_univ`.
- `sections/4-Main_Results.tex:153-157`, Lemma 2, and `sections/8-Appendix.tex:36-92`,
  Subsection 8.2: `typicalTerms_expect_le_five_mul_exp`, `typicalTerms_eventually_le_exp_neg`,
  and `exists_typicalTerms_exp_bound`.
- `sections/4-Main_Results.tex:167-172`, Lemma 3, and `sections/8-Appendix.tex:93-128`,
  Subsection 8.2: `atypicalTerms_measureReal_le_exp` and `exists_atypicalTerms_exp_bound`.
- `sections/4-Main_Results.tex:120-126, 174-202`, Lemma 1 and Eq. (40):
  `expect_resolvabilityTV_le_typical_add_atypical`, `expect_resolvabilityTV_eventually_le_exp`,
  `resolvabilityTV_double_exp_tail`, `probTvDist_risEveCondOutput_eq_resolvabilityTV`,
  `ris_expect_tv_eventually_le_exp`, and `ris_tv_double_exp_tail`.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_18236

/-- Finite-block product σ-algebras over a countably generated measurable space are countably
generated. -/
scoped instance instCountablyGeneratedFinPi {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] :
    ∀ n : ℕ, MeasurableSpace.CountablyGenerated (Fin n → Ω)
  | 0 => inferInstance
  | n + 1 =>
    have := instCountablyGeneratedFinPi (Ω := Ω) n
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) 0
    e.measurableEmbedding.comap_eq ▸ MeasurableSpace.CountablyGenerated.comap e

private lemma integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {X : ι → Ω → ℝ} (hX : ∀ k ∈ s, Integrable (X k) P) :
    Integrable (fun ω ↦ ∑ k ∈ s, X k ω) P ∧
      ∫ ω, (∑ k ∈ s, X k ω) ∂P = ∑ k ∈ s, ∫ ω, X k ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨integrable_zero _ _ _, by simp⟩
  | insert a s ha ih =>
    have ha_int : Integrable (X a) P := hX a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun k hk ↦ hX k (Finset.mem_insert_of_mem hk)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩

/-! ### Total-variation resolvability observable, bounded differences, and McDiarmid tail bound

Source correspondence: `sections/4-Main_Results.tex:89-117` (Eqs. (16)–(19)). -/

section ResolvabilityObservable

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- Channel-resolvability total-variation observable
$f(\mathcal{C}_n) = \lVert P_{Z^n \mid X^n(m, \cdot)} - Q_Z^n \rVert_{\mathrm{TV}}$. -/
noncomputable def resolvabilityTV (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    {n L L₁ : ℕ} (m : Fin L) (C : Fin L × Fin L₁ → Fin n → X) : ℝ :=
  probTvDist (eveCondOutput κ (codebookEnc C) (unifFinMeasure L₁) m) (blockMeasure (κ ∘ₘ Q_X) n)

/-- Unapplied definitional unfolding of `resolvabilityTV`. -/
theorem resolvabilityTV_def (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    {n L L₁ : ℕ} (m : Fin L) :
    resolvabilityTV κ Q_X m = fun C : Fin L × Fin L₁ → Fin n → X ↦
      probTvDist (eveCondOutput κ (codebookEnc C) (unifFinMeasure L₁) m)
        (blockMeasure (κ ∘ₘ Q_X) n) := by rfl

/-- Pointwise evaluation of `resolvabilityTV`. -/
@[simp, grind =]
theorem resolvabilityTV_apply (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    {n L L₁ : ℕ} (m : Fin L) (C : Fin L × Fin L₁ → Fin n → X) :
    resolvabilityTV κ Q_X m C =
      probTvDist (eveCondOutput κ (codebookEnc C) (unifFinMeasure L₁) m)
        (blockMeasure (κ ∘ₘ Q_X) n) := by rfl

/-- Nonnegativity of `resolvabilityTV`. -/
theorem resolvabilityTV_nonneg (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    {n L L₁ : ℕ} (m : Fin L) (C : Fin L × Fin L₁ → Fin n → X) :
    0 ≤ resolvabilityTV κ Q_X m C := probTvDist_nonneg _ _

/-- Upper bound `resolvabilityTV ≤ 1` when `Q_X` is a probability measure and `L₁ ≠ 0`. -/
theorem resolvabilityTV_le_one (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    [IsProbabilityMeasure Q_X] {n L L₁ : ℕ} [NeZero L₁] (m : Fin L)
    (C : Fin L × Fin L₁ → Fin n → X) :
    resolvabilityTV κ Q_X m C ≤ 1 := probTvDist_le_one _ _

/-- Measurability of `C ↦ resolvabilityTV κ Q_X m C` when `Z` is countably generated. -/
@[fun_prop]
theorem measurable_resolvabilityTV [MeasurableSpace.CountablyGenerated Z]
    (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X) [IsProbabilityMeasure Q_X]
    {n L L₁ : ℕ} [NeZero L₁] (m : Fin L) :
    Measurable (resolvabilityTV κ Q_X m : (Fin L × Fin L₁ → Fin n → X) → ℝ) := by
  let f : (Fin L × Fin L₁ → Fin n → X) → Measure (Fin n → Z) :=
    fun C ↦ eveCondOutput κ (codebookEnc C) (unifFinMeasure L₁) m
  have hf : Measurable f := Measure.measurable_of_measurable_coe f fun A hA ↦ by
    simp_rw [f, eveCondOutput_apply, codebookEnc_apply]
    exact Finset.measurable_sum _ fun w _ ↦ measurable_const.mul
      (((memorylessKernel n κ).measurable_coe hA).comp (measurable_codeword (m, w)))
  let π : Kernel (Fin L × Fin L₁ → Fin n → X) (Fin n → Z) := ⟨f, hf⟩
  have hπ : IsMarkovKernel π :=
    ⟨fun C ↦ instIsProbabilityMeasureEveCondOutput κ (codebookEnc C) (unifFinMeasure L₁) m⟩
  exact measurable_probTvDist_kernel π (blockMeasure (κ ∘ₘ Q_X) n)

private lemma abs_probTvDist_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (P₁ P₂ Q : Measure Ω) [IsFiniteMeasure P₁] [IsFiniteMeasure P₂] :
    |probTvDist P₁ Q - probTvDist P₂ Q| ≤ probTvDist P₁ P₂ := by
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr (probTvDist_triangle P₁ P₂ Q), ?_⟩
  rw [probTvDist_comm P₁ P₂]; exact sub_le_iff_le_add.mpr (probTvDist_triangle P₂ P₁ Q)

private lemma probTvDist_le_of_forall_measurableSet {Ω : Type*} [MeasurableSpace Ω]
    (P₁ P₂ : Measure Ω) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ A : Set Ω, MeasurableSet A → |P₁.real A - P₂.real A| ≤ c) :
    probTvDist P₁ P₂ ≤ c := by
  rw [probTvDist_eq_iSup_measurableSet]; refine ciSup_le fun A ↦ ?_
  by_cases hA : MeasurableSet A <;> [simpa [ciSup_pos hA] using h A hA; simp [hA, hc]]

/-- Changing a codeword at `p'` with `p'.1 ≠ m` leaves `resolvabilityTV κ Q_X m` unchanged. -/
theorem resolvabilityTV_eq_of_ne (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    {n L L₁ : ℕ} {m : Fin L} {p' : Fin L × Fin L₁} (hp' : p'.1 ≠ m)
    {C C' : Fin L × Fin L₁ → Fin n → X} (hC : ∀ p, p ≠ p' → C p = C' p) :
    resolvabilityTV κ Q_X m C = resolvabilityTV κ Q_X m C' := by
  have heq : eveCondOutput κ (codebookEnc C) (unifFinMeasure L₁) m =
      eveCondOutput κ (codebookEnc C') (unifFinMeasure L₁) m := by
    rw [eveCondOutput_def, eveCondOutput_def]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [codebookEnc_apply, codebookEnc_apply, hC (m, w) fun h ↦ hp' (congrArg Prod.fst h).symm]
  rw [resolvabilityTV_apply, resolvabilityTV_apply, heq]

/-- Single-codeword total-variation scaling identity when `C` and `C'` agree outside `(m, w')`. -/
theorem probTvDist_eveCondOutput_eq_of_diff_one (κ : Kernel X Z) [IsMarkovKernel κ]
    {n L L₁ : ℕ} [NeZero L₁] (m : Fin L) (w' : Fin L₁)
    {C C' : Fin L × Fin L₁ → Fin n → X} (hC : ∀ p, p ≠ (m, w') → C p = C' p) :
    probTvDist (eveCondOutput κ (codebookEnc C) (unifFinMeasure L₁) m)
        (eveCondOutput κ (codebookEnc C') (unifFinMeasure L₁) m) =
      (1 / (L₁ : ℝ)) *
        probTvDist (memorylessKernel n κ (C (m, w'))) (memorylessKernel n κ (C' (m, w'))) := by
  let P₁ := eveCondOutput κ (codebookEnc C) (unifFinMeasure L₁) m
  let P₂ := eveCondOutput κ (codebookEnc C') (unifFinMeasure L₁) m
  let μ₁ := memorylessKernel n κ (C (m, w'))
  let μ₂ := memorylessKernel n κ (C' (m, w'))
  have hL₁_pos : (0 : ℝ) < (L₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos L₁)
  have hev : ∀ A : Set (Fin n → Z),
      |P₁.real A - P₂.real A| = (1 / (L₁ : ℝ)) * |μ₁.real A - μ₂.real A| := fun A ↦ by
    have hdiff : P₁.real A - P₂.real A = (L₁ : ℝ)⁻¹ * (μ₁.real A - μ₂.real A) := by
      rw [eveCondOutput_unif, eveCondOutput_unif, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
      rw [Finset.sum_eq_single w']
      · simp [μ₁, μ₂]
      · intro w _ hw; simp [codebookEnc_apply, hC (m, w) fun h ↦ hw (Prod.mk.inj h).2]
      · exact fun h ↦ False.elim (h (Finset.mem_univ w'))
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hL₁_pos), one_div]
  refine le_antisymm ?_ ?_
  · refine probTvDist_le_of_forall_measurableSet P₁ P₂
      (mul_nonneg (by positivity) (probTvDist_nonneg μ₁ μ₂)) fun A hA ↦ ?_
    rw [hev A]
    exact mul_le_mul_of_nonneg_left (abs_measureReal_sub_le_probTvDist μ₁ μ₂ hA) (by positivity)
  · have hle : probTvDist μ₁ μ₂ ≤ (L₁ : ℝ) * probTvDist P₁ P₂ := by
      refine probTvDist_le_of_forall_measurableSet μ₁ μ₂
        (mul_nonneg hL₁_pos.le (probTvDist_nonneg P₁ P₂)) fun A hA ↦ ?_
      have hmul := mul_le_mul_of_nonneg_left (hev A ▸ abs_measureReal_sub_le_probTvDist P₁ P₂ hA)
        hL₁_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hL₁_pos.ne', one_mul] at hmul
    calc (1 / (L₁ : ℝ)) * probTvDist μ₁ μ₂
        ≤ (1 / (L₁ : ℝ)) * ((L₁ : ℝ) * probTvDist P₁ P₂) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = probTvDist P₁ P₂ := by rw [← mul_assoc, one_div_mul_cancel hL₁_pos.ne', one_mul]

/-- Coordinatewise bounded-differences property of `resolvabilityTV κ Q_X m`. -/
theorem hasBoundedDifferences_resolvabilityTV (κ : Kernel X Z) [IsMarkovKernel κ]
    (Q_X : Measure X) {n L L₁ : ℕ} [NeZero L₁] (m : Fin L) :
    HasBoundedDifferences (resolvabilityTV κ Q_X m : (Fin L × Fin L₁ → Fin n → X) → ℝ)
      (fun p : Fin L × Fin L₁ ↦ if p.1 = m then 1 / (L₁ : ℝ) else 0) := by
  rw [hasBoundedDifferences_iff]; intro p' C C' hC
  by_cases hp' : p'.1 = m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp' h]
    rcases p' with ⟨m', w'⟩; simp only at hp'; subst m'
    calc |resolvabilityTV κ Q_X m C - resolvabilityTV κ Q_X m C'|
        ≤ probTvDist (eveCondOutput κ (codebookEnc C) (unifFinMeasure L₁) m)
            (eveCondOutput κ (codebookEnc C') (unifFinMeasure L₁) m) := abs_probTvDist_sub_le _ _ _
      _ = (1 / (L₁ : ℝ)) * probTvDist (memorylessKernel n κ (C (m, w')))
            (memorylessKernel n κ (C' (m, w'))) := probTvDist_eveCondOutput_eq_of_diff_one κ m w' hC
      _ ≤ (1 / (L₁ : ℝ)) * 1 := mul_le_mul_of_nonneg_left (probTvDist_le_one _ _) (by positivity)
      _ = 1 / (L₁ : ℝ) := mul_one _
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp',
      resolvabilityTV_eq_of_ne κ Q_X hp' hC, sub_self, abs_zero]

/-- Uniform bounded-differences inequality `|f(C) - f(C')| ≤ 1 / L₁` on adjacent codebooks. -/
theorem abs_resolvabilityTV_sub_le (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    {n L L₁ : ℕ} [NeZero L₁] (m : Fin L) {p' : Fin L × Fin L₁}
    {C C' : Fin L × Fin L₁ → Fin n → X} (hC : ∀ p, p ≠ p' → C p = C' p) :
    |resolvabilityTV κ Q_X m C - resolvabilityTV κ Q_X m C'| ≤ 1 / (L₁ : ℝ) := by
  refine (hasBoundedDifferences_iff.mp (hasBoundedDifferences_resolvabilityTV κ Q_X m)
    p' C C' hC).trans ?_
  split_ifs <;> [exact le_rfl; positivity]

/-- McDiarmid upper-tail concentration of `resolvabilityTV` over `randomCodebookMeasure`. -/
theorem measureReal_resolvabilityTV_sub_integral_ge_le [MeasurableSpace.CountablyGenerated Z]
    (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X) [IsProbabilityMeasure Q_X]
    {n L L₁ : ℕ} [NeZero L₁] (m : Fin L) {ε : ℝ} (hε : 0 ≤ ε) :
    (randomCodebookMeasure Q_X n L L₁).real
        {C | ε ≤ resolvabilityTV κ Q_X m C -
          ∫ C', resolvabilityTV κ Q_X m C' ∂randomCodebookMeasure Q_X n L L₁} ≤
      Real.exp (-2 * ε ^ 2 * (L₁ : ℝ)) := by
  rw [randomCodebookMeasure_def]
  have htail := (hasBoundedDifferences_resolvabilityTV κ Q_X m).measureReal_sub_integral_ge_le
    (fun _ : Fin L × Fin L₁ ↦ blockMeasure Q_X n) (measurable_resolvabilityTV κ Q_X m) hε
  have hL₁_ne : (L₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L₁)
  have hsum : (∑ p : Fin L × Fin L₁,
      (if p.1 = m then 1 / (L₁ : ℝ) else 0) ^ 2) = 1 / (L₁ : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ m' : Fin L,
        (∑ _w : Fin L₁, (if m' = m then 1 / (L₁ : ℝ) else 0) ^ 2) =
          if m' = m then 1 / (L₁ : ℝ) else 0 := fun m' ↦ by
      split_ifs with hm'
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hL₁_ne]
      · simp
    simp_rw [hrow]; simp
  rw [hsum] at htail
  have hexp : -2 * ε ^ 2 / (1 / (L₁ : ℝ)) = -2 * ε ^ 2 * (L₁ : ℝ) := by field_simp [hL₁_ne]
  rwa [hexp] at htail

end ResolvabilityObservable

/-! ### Information-density typical sets and output measure splitting

Source correspondence: `sections/4-Main_Results.tex:129-151, 181`
(Eqs. (21), (25)–(26), and (34)). -/

section TypicalSplitting

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace.CountablyGenerated Z]

/-- Joint channel-resolvability typical set
$\mathcal{T}_\varepsilon = \{(x^n, z^n) : i(x^n; z^n) \le n (I(X; Z) + \varepsilon)\}$. -/
def resolvabilityTypicalSet (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    (n : ℕ) (ε : ℝ) : Set ((Fin n → X) × (Fin n → Z)) :=
  {p | infoDensity (memorylessKernel n κ) (blockMeasure (κ ∘ₘ Q_X) n) p.1 p.2 ≤
    (((n : ℝ) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal + ε) : ℝ) : EReal)}

/-- Definitional unfolding of `resolvabilityTypicalSet`. -/
theorem resolvabilityTypicalSet_def (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    (n : ℕ) (ε : ℝ) :
    resolvabilityTypicalSet κ Q_X n ε =
      {p | infoDensity (memorylessKernel n κ) (blockMeasure (κ ∘ₘ Q_X) n) p.1 p.2 ≤
        (((n : ℝ) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal + ε) : ℝ) : EReal)} := by rfl

/-- Membership characterization for `resolvabilityTypicalSet`. -/
@[simp, grind =]
theorem mem_resolvabilityTypicalSet_iff (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    (n : ℕ) (ε : ℝ) (p : (Fin n → X) × (Fin n → Z)) :
    p ∈ resolvabilityTypicalSet κ Q_X n ε ↔
      infoDensity (memorylessKernel n κ) (blockMeasure (κ ∘ₘ Q_X) n) p.1 p.2 ≤
        (((n : ℝ) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal + ε) : ℝ) : EReal) := Iff.rfl

/-- Joint channel-resolvability atypical set $\mathcal{T}_\varepsilon^c$. -/
def resolvabilityAtypicalSet (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    (n : ℕ) (ε : ℝ) : Set ((Fin n → X) × (Fin n → Z)) :=
  (resolvabilityTypicalSet κ Q_X n ε)ᶜ

/-- Definitional unfolding of `resolvabilityAtypicalSet`. -/
theorem resolvabilityAtypicalSet_def (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    (n : ℕ) (ε : ℝ) :
    resolvabilityAtypicalSet κ Q_X n ε = (resolvabilityTypicalSet κ Q_X n ε)ᶜ := by rfl

/-- Membership characterization for `resolvabilityAtypicalSet`. -/
@[simp, grind =]
theorem mem_resolvabilityAtypicalSet_iff (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    (n : ℕ) (ε : ℝ) (p : (Fin n → X) × (Fin n → Z)) :
    p ∈ resolvabilityAtypicalSet κ Q_X n ε ↔
      (((n : ℝ) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal + ε) : ℝ) : EReal) <
        infoDensity (memorylessKernel n κ) (blockMeasure (κ ∘ₘ Q_X) n) p.1 p.2 := by
  rw [resolvabilityAtypicalSet_def, mem_compl_iff, mem_resolvabilityTypicalSet_iff, not_le]

/-- Codeword slice $\mathcal{T}_\varepsilon(x^n)$ of `resolvabilityTypicalSet`. -/
def resolvabilityTypicalSlice (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    (n : ℕ) (ε : ℝ) (x : Fin n → X) : Set (Fin n → Z) :=
  Prod.mk x ⁻¹' resolvabilityTypicalSet κ Q_X n ε

/-- Definitional unfolding of `resolvabilityTypicalSlice`. -/
theorem resolvabilityTypicalSlice_def (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    (n : ℕ) (ε : ℝ) (x : Fin n → X) :
    resolvabilityTypicalSlice κ Q_X n ε x =
      Prod.mk x ⁻¹' resolvabilityTypicalSet κ Q_X n ε := by rfl

/-- Membership characterization for `resolvabilityTypicalSlice`. -/
@[simp, grind =]
theorem mem_resolvabilityTypicalSlice_iff (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    (n : ℕ) (ε : ℝ) (x : Fin n → X) (z : Fin n → Z) :
    z ∈ resolvabilityTypicalSlice κ Q_X n ε x ↔ (x, z) ∈ resolvabilityTypicalSet κ Q_X n ε :=
  Iff.rfl

/-- Codeword slice $\mathcal{T}_\varepsilon^c(x^n)$ of `resolvabilityAtypicalSet`. -/
def resolvabilityAtypicalSlice (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    (n : ℕ) (ε : ℝ) (x : Fin n → X) : Set (Fin n → Z) :=
  Prod.mk x ⁻¹' resolvabilityAtypicalSet κ Q_X n ε

/-- Definitional unfolding of `resolvabilityAtypicalSlice`. -/
theorem resolvabilityAtypicalSlice_def (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    (n : ℕ) (ε : ℝ) (x : Fin n → X) :
    resolvabilityAtypicalSlice κ Q_X n ε x =
      Prod.mk x ⁻¹' resolvabilityAtypicalSet κ Q_X n ε := by rfl

/-- Membership characterization for `resolvabilityAtypicalSlice`. -/
@[simp, grind =]
theorem mem_resolvabilityAtypicalSlice_iff (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    (n : ℕ) (ε : ℝ) (x : Fin n → X) (z : Fin n → Z) :
    z ∈ resolvabilityAtypicalSlice κ Q_X n ε x ↔ (x, z) ∈ resolvabilityAtypicalSet κ Q_X n ε :=
  Iff.rfl

/-- `resolvabilityAtypicalSlice` is the set complement of `resolvabilityTypicalSlice`. -/
theorem resolvabilityAtypicalSlice_eq_compl (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    (n : ℕ) (ε : ℝ) (x : Fin n → X) :
    resolvabilityAtypicalSlice κ Q_X n ε x = (resolvabilityTypicalSlice κ Q_X n ε x)ᶜ := by rfl

/-- Measurability of `resolvabilityTypicalSet`. -/
theorem measurableSet_resolvabilityTypicalSet (κ : Kernel X Z) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) :
    MeasurableSet (resolvabilityTypicalSet κ Q_X n ε) :=
  measurableSet_le (measurable_infoDensity _ _) measurable_const

/-- Measurability of `resolvabilityAtypicalSet`. -/
theorem measurableSet_resolvabilityAtypicalSet (κ : Kernel X Z) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) :
    MeasurableSet (resolvabilityAtypicalSet κ Q_X n ε) :=
  (measurableSet_resolvabilityTypicalSet κ Q_X n ε).compl

/-- Measurability of `resolvabilityTypicalSlice`. -/
theorem measurableSet_resolvabilityTypicalSlice (κ : Kernel X Z) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) (x : Fin n → X) :
    MeasurableSet (resolvabilityTypicalSlice κ Q_X n ε x) :=
  measurable_prodMk_left (measurableSet_resolvabilityTypicalSet κ Q_X n ε)

/-- Measurability of `resolvabilityAtypicalSlice`. -/
theorem measurableSet_resolvabilityAtypicalSlice (κ : Kernel X Z) [IsMarkovKernel κ]
    (Q_X : Measure X) (n : ℕ) (ε : ℝ) (x : Fin n → X) :
    MeasurableSet (resolvabilityAtypicalSlice κ Q_X n ε x) :=
  measurable_prodMk_left (measurableSet_resolvabilityAtypicalSet κ Q_X n ε)

/-- Typical part $P_{\mathcal{C}_n, 1}$ of Eve's conditional output distribution given `m`. -/
noncomputable def typicalOutputPart (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    (ε : ℝ) {n L L₁ : ℕ} (m : Fin L) (C : Fin L × Fin L₁ → Fin n → X) : Measure (Fin n → Z) :=
  ∑ w : Fin L₁, (unifFinMeasure L₁) {w} •
    (memorylessKernel n κ (C (m, w))).restrict (resolvabilityTypicalSlice κ Q_X n ε (C (m, w)))

/-- Definitional unfolding of `typicalOutputPart`. -/
theorem typicalOutputPart_def (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    (ε : ℝ) {n L L₁ : ℕ} (m : Fin L) (C : Fin L × Fin L₁ → Fin n → X) :
    typicalOutputPart κ Q_X ε m C =
      ∑ w : Fin L₁, (unifFinMeasure L₁) {w} •
        (memorylessKernel n κ (C (m, w))).restrict
          (resolvabilityTypicalSlice κ Q_X n ε (C (m, w))) := by rfl

/-- Evaluating `typicalOutputPart` on any subset `A ⊆ (Fin n → Z)`. -/
@[simp]
theorem typicalOutputPart_apply (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    (ε : ℝ) {n L L₁ : ℕ} (m : Fin L) (C : Fin L × Fin L₁ → Fin n → X) (A : Set (Fin n → Z)) :
    typicalOutputPart κ Q_X ε m C A =
      ∑ w : Fin L₁, (unifFinMeasure L₁) {w} *
        memorylessKernel n κ (C (m, w)) (A ∩ resolvabilityTypicalSlice κ Q_X n ε (C (m, w))) := by
  rw [typicalOutputPart_def]; simp only [sum_apply, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [Measure.restrict_apply' (measurableSet_resolvabilityTypicalSlice κ Q_X n ε (C (m, w)))]

/-- Atypical part $P_{\mathcal{C}_n, 2}$ of Eve's conditional output distribution given `m`. -/
noncomputable def atypicalOutputPart (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    (ε : ℝ) {n L L₁ : ℕ} (m : Fin L) (C : Fin L × Fin L₁ → Fin n → X) : Measure (Fin n → Z) :=
  ∑ w : Fin L₁, (unifFinMeasure L₁) {w} •
    (memorylessKernel n κ (C (m, w))).restrict (resolvabilityAtypicalSlice κ Q_X n ε (C (m, w)))

/-- Definitional unfolding of `atypicalOutputPart`. -/
theorem atypicalOutputPart_def (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    (ε : ℝ) {n L L₁ : ℕ} (m : Fin L) (C : Fin L × Fin L₁ → Fin n → X) :
    atypicalOutputPart κ Q_X ε m C =
      ∑ w : Fin L₁, (unifFinMeasure L₁) {w} •
        (memorylessKernel n κ (C (m, w))).restrict
          (resolvabilityAtypicalSlice κ Q_X n ε (C (m, w))) := by rfl

/-- Evaluating `atypicalOutputPart` on any subset `A ⊆ (Fin n → Z)`. -/
@[simp]
theorem atypicalOutputPart_apply (κ : Kernel X Z) [IsMarkovKernel κ] (Q_X : Measure X)
    (ε : ℝ) {n L L₁ : ℕ} (m : Fin L) (C : Fin L × Fin L₁ → Fin n → X) (A : Set (Fin n → Z)) :
    atypicalOutputPart κ Q_X ε m C A =
      ∑ w : Fin L₁, (unifFinMeasure L₁) {w} *
        memorylessKernel n κ (C (m, w))
          (A ∩ resolvabilityAtypicalSlice κ Q_X n ε (C (m, w))) := by
  rw [atypicalOutputPart_def]; simp only [sum_apply, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [Measure.restrict_apply' (measurableSet_resolvabilityAtypicalSlice κ Q_X n ε (C (m, w)))]

/-- `typicalOutputPart` is always a finite measure. -/
instance instIsFiniteMeasureTypicalOutputPart (κ : Kernel X Z) [IsMarkovKernel κ]
    (Q_X : Measure X) (ε : ℝ) {n L L₁ : ℕ} (m : Fin L) (C : Fin L × Fin L₁ → Fin n → X) :
    IsFiniteMeasure (typicalOutputPart κ Q_X ε m C) where
  measure_univ_lt_top := by
    rw [typicalOutputPart_apply]
    refine ENNReal.sum_lt_top.mpr fun w _ ↦ ENNReal.mul_lt_top ?_ (measure_lt_top _ _)
    rw [unifFinMeasure_singleton, ENNReal.inv_lt_top]; exact Nat.cast_pos.mpr w.pos

/-- `atypicalOutputPart` is always a finite measure. -/
instance instIsFiniteMeasureAtypicalOutputPart (κ : Kernel X Z) [IsMarkovKernel κ]
    (Q_X : Measure X) (ε : ℝ) {n L L₁ : ℕ} (m : Fin L) (C : Fin L × Fin L₁ → Fin n → X) :
    IsFiniteMeasure (atypicalOutputPart κ Q_X ε m C) where
  measure_univ_lt_top := by
    rw [atypicalOutputPart_apply]
    refine ENNReal.sum_lt_top.mpr fun w _ ↦ ENNReal.mul_lt_top ?_ (measure_lt_top _ _)
    rw [unifFinMeasure_singleton, ENNReal.inv_lt_top]; exact Nat.cast_pos.mpr w.pos

/-- Decomposition $P_{Z^n \mid X^n(m, \cdot)} = P_{\mathcal{C}_n, 1} + P_{\mathcal{C}_n, 2}$. -/
theorem eveCondOutput_eq_typical_add_atypical (κ : Kernel X Z) [IsMarkovKernel κ]
    (Q_X : Measure X) (ε : ℝ) {n L L₁ : ℕ} (m : Fin L) (C : Fin L × Fin L₁ → Fin n → X) :
    eveCondOutput κ (codebookEnc C) (unifFinMeasure L₁) m =
      typicalOutputPart κ Q_X ε m C + atypicalOutputPart κ Q_X ε m C := by
  rw [eveCondOutput_def, typicalOutputPart_def, atypicalOutputPart_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← smul_add, codebookEnc_apply, resolvabilityAtypicalSlice_eq_compl,
    Measure.restrict_add_restrict_compl (measurableSet_resolvabilityTypicalSlice κ Q_X n ε _)]

private lemma atypicalOutputPart_real_univ_eq (κ : Kernel X Z) [IsMarkovKernel κ]
    (Q_X : Measure X) (ε : ℝ) {n L L₁ : ℕ} [NeZero L₁] (m : Fin L)
    (C : Fin L × Fin L₁ → Fin n → X) :
    (atypicalOutputPart κ Q_X ε m C).real Set.univ =
      ∑ w : Fin L₁, (L₁ : ℝ)⁻¹ *
        (memorylessKernel n κ (C (m, w))).real
          (Prod.mk (C (m, w)) ⁻¹' resolvabilityAtypicalSet κ Q_X n ε) := by
  rw [measureReal_def, atypicalOutputPart_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Set.univ_inter, ENNReal.toReal_mul, unifFinMeasure_singleton, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]; rfl
  · refine fun w _ ↦ ENNReal.mul_ne_top ?_ (measure_ne_top _ _)
    rw [unifFinMeasure_singleton, ne_eq, ENNReal.inv_eq_top]
    exact Nat.cast_ne_zero.mpr (NeZero.ne L₁)

/-- Random-codebook expectation of the atypical output mass equals the joint block probability of
`resolvabilityAtypicalSet`. -/
theorem expect_atypicalOutputPart_univ (κ : Kernel X Z) [IsMarkovKernel κ]
    (Q_X : Measure X) [IsProbabilityMeasure Q_X] (ε : ℝ) {n L L₁ : ℕ} [NeZero L₁] (m : Fin L) :
    ∫ C, (atypicalOutputPart κ Q_X ε m C).real Set.univ ∂randomCodebookMeasure Q_X n L L₁ =
      (blockMeasure Q_X n ⊗ₘ memorylessKernel n κ).real
        (resolvabilityAtypicalSet κ Q_X n ε) := by
  let A := resolvabilityAtypicalSet κ Q_X n ε
  have hA : MeasurableSet A := measurableSet_resolvabilityAtypicalSet κ Q_X n ε
  let g : (Fin n → X) → ℝ := fun x ↦ (memorylessKernel n κ x).real (Prod.mk x ⁻¹' A)
  have hg_meas_enn : Measurable fun x : Fin n → X ↦ memorylessKernel n κ x (Prod.mk x ⁻¹' A) :=
    Kernel.measurable_kernel_prodMk_left hA
  have hg_meas : Measurable g := hg_meas_enn.ennreal_toReal
  simp_rw [atypicalOutputPart_real_univ_eq]
  have hw_int : ∀ w : Fin L₁, Integrable (fun C : Fin L × Fin L₁ → Fin n → X ↦
      (L₁ : ℝ)⁻¹ * g (C (m, w))) (randomCodebookMeasure Q_X n L L₁) := fun w ↦
    Integrable.const_mul (Integrable.of_mem_Icc 0 1
      (hg_meas.comp (measurable_codeword (m, w))).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)) _
  rw [(integrable_and_integral_finset_sum Finset.univ fun w _ ↦ hw_int w).2]
  have hw_eval : ∀ w : Fin L₁,
      (∫ C, (L₁ : ℝ)⁻¹ * g (C (m, w)) ∂randomCodebookMeasure Q_X n L L₁) =
        (L₁ : ℝ)⁻¹ * ∫ x, g x ∂blockMeasure Q_X n := fun w ↦ by
    rw [integral_const_mul]; congr 1
    rw [← map_codeword_randomCodebookMeasure Q_X n L L₁ (m, w),
      integral_map (measurable_codeword (m, w)).aemeasurable hg_meas.aestronglyMeasurable]
  simp_rw [hw_eval]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne L₁)), one_mul]
  simp_rw [g, measureReal_def]
  rw [integral_toReal hg_meas_enn.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _),
    ← Measure.compProd_apply hA, ← measureReal_def]

end TypicalSplitting

/-! ### Exponential bound for typical resolvability terms

Source correspondence: `sections/4-Main_Results.tex:153-157` (Lemma 2) and
`sections/8-Appendix.tex:36-92`. -/

section TypicalBound

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace.CountablyGenerated Z]

private noncomputable def typicalTermDensity (κ : Kernel X Z) [IsMarkovKernel κ]
    (Q_X : Measure X) (ε : ℝ) (n L₁ : ℕ) (x : Fin n → X) (z : Fin n → Z) : ℝ :=
  (1 / (L₁ : ℝ)) * (resolvabilityTypicalSet κ Q_X n ε).indicator
    (fun p ↦ (Kernel.rnDeriv (memorylessKernel n κ)
      (Kernel.const (Fin n → X) (blockMeasure (κ ∘ₘ Q_X) n)) p.1 p.2).toReal) (x, z)

private lemma measurable_typicalTermDensity (κ : Kernel X Z) [IsMarkovKernel κ]
    (Q_X : Measure X) (ε : ℝ) (n L₁ : ℕ) :
    Measurable (fun p : (Fin n → X) × (Fin n → Z) ↦ typicalTermDensity κ Q_X ε n L₁ p.1 p.2) :=
  measurable_const.mul ((Kernel.measurable_rnDeriv _ _).ennreal_toReal.indicator
    (measurableSet_resolvabilityTypicalSet κ Q_X n ε))

private lemma typicalTermDensity_nonneg (κ : Kernel X Z) [IsMarkovKernel κ]
    (Q_X : Measure X) (ε : ℝ) (n L₁ : ℕ) (x : Fin n → X) (z : Fin n → Z) :
    0 ≤ typicalTermDensity κ Q_X ε n L₁ x z :=
  mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _)

private lemma typicalSlice_rnDeriv_le_ofReal_exp (κ : Kernel X Z) [IsMarkovKernel κ]
    (Q_X : Measure X) (ε : ℝ) (n : ℕ) {x : Fin n → X} {z : Fin n → Z}
    (hz : z ∈ resolvabilityTypicalSlice κ Q_X n ε x) :
    Kernel.rnDeriv (memorylessKernel n κ)
        (Kernel.const (Fin n → X) (blockMeasure (κ ∘ₘ Q_X) n)) x z ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal + ε))) := by
  have hmem := (mem_resolvabilityTypicalSlice_iff κ Q_X n ε x z).mp hz
  rw [mem_resolvabilityTypicalSet_iff, infoDensity_apply] at hmem
  have hexp := EReal.exp_monotone hmem
  rwa [ENNReal.exp_log, EReal.exp_coe] at hexp

private lemma typicalTermDensity_le_exp (κ : Kernel X Z) [IsMarkovKernel κ]
    (Q_X : Measure X) {ε R₁ : ℝ} {n L₁ : ℕ}
    (hR₁ : (mutualInfo (Q_X ⊗ₘ κ)).toReal + 2 * ε ≤ R₁)
    (hL₁ : Real.exp ((n : ℝ) * R₁) ≤ (L₁ : ℝ)) (x : Fin n → X) (z : Fin n → Z) :
    typicalTermDensity κ Q_X ε n L₁ x z ≤ Real.exp (-(n : ℝ) * ε) := by
  dsimp only [typicalTermDensity]
  by_cases hmem : (x, z) ∈ resolvabilityTypicalSet κ Q_X n ε
  · rw [Set.indicator_of_mem hmem]
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (typicalSlice_rnDeriv_le_ofReal_exp κ Q_X ε n hmem)
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hr
    have hinv : 1 / (L₁ : ℝ) ≤ Real.exp (-(n : ℝ) * R₁) := by
      rw [neg_mul, Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) hL₁
    calc (1 / (L₁ : ℝ)) * _
        ≤ Real.exp (-(n : ℝ) * R₁) *
            Real.exp ((n : ℝ) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal + ε)) :=
          mul_le_mul hinv hr ENNReal.toReal_nonneg (Real.exp_pos _).le
      _ = Real.exp (-(n : ℝ) * R₁ + (n : ℝ) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal + ε)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(n : ℝ) * ε) :=
          Real.exp_le_exp.mpr (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith)
  · rw [Set.indicator_of_notMem hmem, mul_zero]; exact (Real.exp_pos _).le

private lemma withDensity_ofReal_finset_sum {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) {f : ι → Ω → ℝ}
    (hf_meas : ∀ i ∈ s, Measurable (f i)) (hf_nn : ∀ i ∈ s, ∀ ω, 0 ≤ f i ω) :
    μ.withDensity (fun ω ↦ ENNReal.ofReal (∑ i ∈ s, f i ω)) =
      ∑ i ∈ s, μ.withDensity (fun ω ↦ ENNReal.ofReal (f i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_m : Measurable (f a) := hf_meas a (Finset.mem_insert_self a s)
    have ha_nn : ∀ ω, 0 ≤ f a ω := hf_nn a (Finset.mem_insert_self a s)
    have hs_nn : ∀ ω, 0 ≤ ∑ i ∈ s, f i ω := fun ω ↦
      Finset.sum_nonneg fun i hi ↦ hf_nn i (Finset.mem_insert_of_mem hi) ω
    have hfun : (fun ω ↦ ENNReal.ofReal (∑ i ∈ insert a s, f i ω)) =
        (fun ω ↦ ENNReal.ofReal (f a ω)) + (fun ω ↦ ENNReal.ofReal (∑ i ∈ s, f i ω)) := by
      ext ω; rw [Finset.sum_insert ha, Pi.add_apply, ENNReal.ofReal_add (ha_nn ω) (hs_nn ω)]
    rw [hfun, withDensity_add_left ha_m.ennreal_ofReal, Finset.sum_insert ha,
      ih (fun i hi ↦ hf_meas i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf_nn i (Finset.mem_insert_of_mem hi))]

private lemma typicalOutputPart_eq_withDensity_of_ac (κ : Kernel X Z) [IsMarkovKernel κ]
    (Q_X : Measure X) [IsProbabilityMeasure Q_X] (ε : ℝ) {n L L₁ : ℕ} [NeZero L₁] (m : Fin L)
    {C : Fin L × Fin L₁ → Fin n → X}
    (hC : ∀ w : Fin L₁, memorylessKernel n κ (C (m, w)) ≪ blockMeasure (κ ∘ₘ Q_X) n) :
    typicalOutputPart κ Q_X ε m C =
      (blockMeasure (κ ∘ₘ Q_X) n).withDensity (fun z ↦
        ENNReal.ofReal (∑ w : Fin L₁, typicalTermDensity κ Q_X ε n L₁ (C (m, w)) z)) := by
  let Q_Z_n := blockMeasure (κ ∘ₘ Q_X) n
  let κ_n := memorylessKernel n κ
  let η_n := Kernel.const (Fin n → X) Q_Z_n
  rw [withDensity_ofReal_finset_sum Q_Z_n Finset.univ
    (f := fun w z ↦ typicalTermDensity κ Q_X ε n L₁ (C (m, w)) z)
    (fun w _ ↦ (measurable_typicalTermDensity κ Q_X ε n L₁).comp measurable_prodMk_left)
    (fun w _ ↦ typicalTermDensity_nonneg κ Q_X ε n L₁ (C (m, w))), typicalOutputPart_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  let x := C (m, w)
  let S := resolvabilityTypicalSlice κ Q_X n ε x
  have hS : MeasurableSet S := measurableSet_resolvabilityTypicalSlice κ Q_X n ε x
  have hκ_eq : κ_n x = Q_Z_n.withDensity (Kernel.rnDeriv κ_n η_n x) := by
    have hrn := Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ_n) (η := η_n) (a := x)
    rw [Kernel.const_apply] at hrn
    exact (Measure.withDensity_rnDeriv_eq (κ_n x) Q_Z_n (hC w)).symm.trans
      (withDensity_congr_ae hrn.symm)
  have hrest : (κ_n x).restrict S = Q_Z_n.withDensity (S.indicator (Kernel.rnDeriv κ_n η_n x)) := by
    rw [hκ_eq, restrict_withDensity hS, withDensity_indicator hS]
  have hc_ne : (unifFinMeasure L₁) {w} ≠ ⊤ := by
    rw [unifFinMeasure_singleton, ne_eq, ENNReal.inv_eq_top]
    exact Nat.cast_ne_zero.mpr (NeZero.ne L₁)
  rw [hrest, ← withDensity_smul' _ _ hc_ne]; congr 1; ext z
  rw [Pi.smul_apply, smul_eq_mul, unifFinMeasure_singleton]; dsimp only [typicalTermDensity]
  by_cases hz : z ∈ S
  · have hne_top : Kernel.rnDeriv κ_n η_n x z ≠ ⊤ :=
      ((typicalSlice_rnDeriv_le_ofReal_exp κ Q_X ε n hz).trans_lt ENNReal.ofReal_lt_top).ne
    have hz' : (x, z) ∈ resolvabilityTypicalSet κ Q_X n ε := hz
    rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz',
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hne_top, one_div,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (NeZero.pos L₁)), ENNReal.ofReal_natCast]
  · have hz' : (x, z) ∉ resolvabilityTypicalSet κ Q_X n ε := hz
    rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz', mul_zero, mul_zero,
      ENNReal.ofReal_zero]

private lemma ae_codebook_memorylessKernel_ac (κ : Kernel X Z) [IsMarkovKernel κ]
    {Q_X : Measure X} [IsProbabilityMeasure Q_X]
    (h_ac : Q_X ⊗ₘ κ ≪ Q_X.prod (κ ∘ₘ Q_X)) (n L L₁ : ℕ) (m : Fin L) :
    ∀ᵐ C ∂randomCodebookMeasure Q_X n L L₁,
      ∀ w : Fin L₁, memorylessKernel n κ (C (m, w)) ≪ blockMeasure (κ ∘ₘ Q_X) n := by
  rw [eventually_all]; intro w
  have hae := ae_memorylessKernel_ac h_ac n
  rw [← map_codeword_randomCodebookMeasure Q_X n L L₁ (m, w)] at hae
  exact ae_of_ae_map (measurable_codeword (m, w)).aemeasurable hae

private noncomputable def typicalPosPartProxy (κ : Kernel X Z) [IsMarkovKernel κ]
    (Q_X : Measure X) (ε : ℝ) {n L L₁ : ℕ} (m : Fin L)
    (p : (Fin L × Fin L₁ → Fin n → X) × (Fin n → Z)) : ℝ :=
  max ((∑ w : Fin L₁, typicalTermDensity κ Q_X ε n L₁ (p.1 (m, w)) p.2) - 1) 0

private lemma measurable_typicalPosPartProxy (κ : Kernel X Z) [IsMarkovKernel κ]
    (Q_X : Measure X) (ε : ℝ) {n L L₁ : ℕ} (m : Fin L) :
    Measurable (typicalPosPartProxy κ Q_X ε (n := n) (L := L) (L₁ := L₁) m) :=
  ((Finset.measurable_sum Finset.univ fun w _ ↦
    (measurable_typicalTermDensity κ Q_X ε n L₁).comp
      (((measurable_codeword (m, w)).comp measurable_fst).prodMk measurable_snd)).sub
    measurable_const).max measurable_const

private lemma typicalPosPartProxy_mem_Icc (κ : Kernel X Z) [IsMarkovKernel κ]
    (Q_X : Measure X) (ε : ℝ) {n L L₁ : ℕ} [NeZero L₁] (m : Fin L)
    (p : (Fin L × Fin L₁ → Fin n → X) × (Fin n → Z)) :
    typicalPosPartProxy κ Q_X ε m p ∈
      Set.Icc (0 : ℝ) (Real.exp ((n : ℝ) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal + ε))) := by
  let B : ℝ := Real.exp ((n : ℝ) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal + ε))
  refine ⟨le_max_right _ _, max_le ?_ (Real.exp_pos _).le⟩
  have hterm : ∀ w : Fin L₁, typicalTermDensity κ Q_X ε n L₁ (p.1 (m, w)) p.2 ≤
      (1 / (L₁ : ℝ)) * B := fun w ↦ by
    dsimp only [typicalTermDensity]
    by_cases hmem : (p.1 (m, w), p.2) ∈ resolvabilityTypicalSet κ Q_X n ε
    · rw [Set.indicator_of_mem hmem]
      have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (typicalSlice_rnDeriv_le_ofReal_exp κ Q_X ε n hmem)
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hr
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    · rw [Set.indicator_of_notMem hmem, mul_zero]; positivity
  have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hterm w
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (NeZero.ne L₁)), one_mul] at hsum
  linarith

private lemma integrable_typicalPosPartProxy (κ : Kernel X Z) [IsMarkovKernel κ]
    (Q_X : Measure X) [IsProbabilityMeasure Q_X] (ε : ℝ) {n L L₁ : ℕ} [NeZero L₁] (m : Fin L) :
    Integrable (typicalPosPartProxy κ Q_X ε m)
      ((randomCodebookMeasure Q_X n L L₁).prod (blockMeasure (κ ∘ₘ Q_X) n)) :=
  Integrable.of_mem_Icc 0 _ (measurable_typicalPosPartProxy κ Q_X ε m).aemeasurable
    (Filter.Eventually.of_forall (typicalPosPartProxy_mem_Icc κ Q_X ε m))

private lemma ae_typicalOutputPart_posPart_eq (κ : Kernel X Z) [IsMarkovKernel κ]
    {Q_X : Measure X} [IsProbabilityMeasure Q_X]
    (h_ac : Q_X ⊗ₘ κ ≪ Q_X.prod (κ ∘ₘ Q_X)) (ε : ℝ) {n L L₁ : ℕ} [NeZero L₁] (m : Fin L) :
    (fun C ↦ ∫ z, max (((typicalOutputPart κ Q_X ε m C).rnDeriv
        (blockMeasure (κ ∘ₘ Q_X) n) z).toReal - 1) 0 ∂blockMeasure (κ ∘ₘ Q_X) n) =ᵐ[
      randomCodebookMeasure Q_X n L L₁]
      fun C ↦ ∫ z, typicalPosPartProxy κ Q_X ε m (C, z) ∂blockMeasure (κ ∘ₘ Q_X) n := by
  let Q_Z_n := blockMeasure (κ ∘ₘ Q_X) n
  filter_upwards [ae_codebook_memorylessKernel_ac κ h_ac n L L₁ m] with C hC
  have hwd := typicalOutputPart_eq_withDensity_of_ac κ Q_X ε m hC
  have hSz_meas : Measurable fun z ↦
      ENNReal.ofReal (∑ w : Fin L₁, typicalTermDensity κ Q_X ε n L₁ (C (m, w)) z) :=
    (Finset.measurable_sum Finset.univ fun w _ ↦
      (measurable_typicalTermDensity κ Q_X ε n L₁).comp measurable_prodMk_left).ennreal_ofReal
  refine integral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity Q_Z_n hSz_meas] with z hz
  have hS_nn : 0 ≤ ∑ w : Fin L₁, typicalTermDensity κ Q_X ε n L₁ (C (m, w)) z :=
    Finset.sum_nonneg fun w _ ↦ typicalTermDensity_nonneg κ Q_X ε n L₁ (C (m, w)) z
  rw [hwd, hz, ENNReal.toReal_ofReal hS_nn]; rfl

private lemma ae_lintegral_kernel_rnDeriv_le_one (κ : Kernel X Z) [IsMarkovKernel κ]
    (Q_X : Measure X) [IsProbabilityMeasure Q_X] (n : ℕ) :
    ∀ᵐ z ∂blockMeasure (κ ∘ₘ Q_X) n,
      ∫⁻ x, Kernel.rnDeriv (memorylessKernel n κ)
        (Kernel.const (Fin n → X) (blockMeasure (κ ∘ₘ Q_X) n)) x z
          ∂blockMeasure Q_X n ≤ 1 := by
  let Q_X_n := blockMeasure Q_X n
  let Q_Z_n := blockMeasure (κ ∘ₘ Q_X) n
  let κ_n := memorylessKernel n κ
  let η_n := Kernel.const (Fin n → X) Q_Z_n
  have hmeas_r : Measurable fun p : (Fin n → X) × (Fin n → Z) ↦ Kernel.rnDeriv κ_n η_n p.1 p.2 :=
    Kernel.measurable_rnDeriv κ_n η_n
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hmeas_r.lintegral_prod_left'
    fun B hB _hBfin ↦ ?_
  have hiter := lintegral_prod_eq_iterated Q_X_n (Q_Z_n.restrict B) hmeas_r
  rw [hiter.2.symm.trans hiter.1]
  have hle_B : ∀ x : Fin n → X, ∫⁻ z in B, Kernel.rnDeriv κ_n η_n x z ∂Q_Z_n ≤ κ_n x B :=
    fun x ↦ by
      have hrn := Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ_n) (η := η_n) (a := x)
      rw [Kernel.const_apply] at hrn
      exact (setLIntegral_congr_fun_ae hB (hrn.mono fun _ hz _ ↦ hz)).trans_le
        (Measure.setLIntegral_rnDeriv_le B)
  calc ∫⁻ x, (∫⁻ z in B, Kernel.rnDeriv κ_n η_n x z ∂Q_Z_n) ∂Q_X_n
      ≤ ∫⁻ x, κ_n x B ∂Q_X_n := lintegral_mono hle_B
    _ = (κ_n ∘ₘ Q_X_n) B := (Measure.bind_apply hB κ_n.aemeasurable).symm
    _ = Q_Z_n B := by rw [memorylessKernel_comp_blockMeasure]
    _ = ∫⁻ _z in B, (1 : ℝ≥0∞) ∂Q_Z_n := by simp

private lemma chernoff_tail_integrable_and_le {J : ℝ} (hJ_pos : 0 < J) (hJ_le : J ≤ 1) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * (1 + t / 3) * J))) (Set.Ioi 0) volume ∧
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2 / (2 * (1 + t / 3) * J)) ≤ 5 * Real.sqrt J := by
  set b : ℝ := 1 / (3 * J)
  have hb : 0 < b := by positivity
  have hg_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-b * t ^ 2)) (Set.Ioi 0) volume :=
    (integrable_exp_neg_mul_sq hb).integrableOn
  have he_eval : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-b * t) = b⁻¹ := by
    have hcomp := integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u)) 0 hb
    simp only [mul_zero, smul_eq_mul, integral_exp_neg_Ioi, neg_zero, Real.exp_zero, mul_one]
      at hcomp
    simpa [neg_mul] using hcomp
  have he_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-b * t)) (Set.Ioi 0) volume := by
    by_contra hnot
    have hzero := he_eval
    change ¬ Integrable _ _ at hnot
    rw [integral_undef hnot] at hzero
    exact (inv_pos.mpr hb).ne hzero
  have hf_meas : Measurable fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * (1 + t / 3) * J)) :=
    Real.measurable_exp.comp ((measurable_id.pow_const 2).neg.div
      (((measurable_const.add (measurable_id.div_const 3)).const_mul 2).mul_const J))
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), Real.exp (-t ^ 2 / (2 * (1 + t / 3) * J)) ≤
      Real.exp (-b * t ^ 2) + Real.exp (-b * t) := by
    intro t ht; rw [mem_Ioi] at ht
    rcases le_or_gt t 1 with ht1 | ht1
    · have hdiv : t ^ 2 / (3 * J) ≤ t ^ 2 / (2 * (1 + t / 3) * J) :=
        div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by nlinarith)
      have hrew : -b * t ^ 2 = -(t ^ 2 / (3 * J)) := by dsimp only [b]; ring
      exact (Real.exp_le_exp.mpr (by rw [neg_div, hrew]; linarith)).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have hdiv : t ^ 2 / (3 * t * J) ≤ t ^ 2 / (2 * (1 + t / 3) * J) :=
        div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by nlinarith)
      have hrew : t ^ 2 / (3 * t * J) = b * t := by dsimp only [b]; field_simp [ht.ne', hJ_pos.ne']
      rw [hrew] at hdiv
      exact (Real.exp_le_exp.mpr (by rw [neg_div, neg_mul]; linarith)).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hf_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * (1 + t / 3) * J)))
      (Set.Ioi 0) volume := by
    refine (hg_int.add he_int).mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt t ht
  refine ⟨hf_int, ?_⟩
  have hint_le : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2 / (2 * (1 + t / 3) * J)) ≤
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-b * t ^ 2)) +
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-b * t) := by
    rw [← integral_add hg_int he_int]
    refine integral_mono_ae hf_int (hg_int.add he_int) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hpt t ht
  rw [integral_gaussian_Ioi b, he_eval] at hint_le
  have hb_div : Real.pi / b = (3 * Real.pi) * J := by dsimp only [b]; field_simp [hJ_pos.ne']
  have hb_inv : b⁻¹ = 3 * J := by dsimp only [b]; field_simp [hJ_pos.ne']
  rw [hb_div, Real.sqrt_mul (by positivity), hb_inv] at hint_le
  have hsqrt_pi : Real.sqrt (3 * Real.pi) / 2 ≤ 2 := by
    have hs : Real.sqrt (3 * Real.pi) ≤ 4 :=
      (Real.sqrt_le_sqrt (by linarith [Real.pi_le_four] : 3 * Real.pi ≤ 4 ^ 2)).trans_eq
        (Real.sqrt_sq (by positivity))
    linarith
  have hJ_sqrt : J ≤ Real.sqrt J := by
    have hs1 : Real.sqrt J ≤ 1 := (Real.sqrt_le_sqrt hJ_le).trans_eq Real.sqrt_one
    calc J = Real.sqrt J * Real.sqrt J := (Real.mul_self_sqrt hJ_pos.le).symm
      _ ≤ 1 * Real.sqrt J := mul_le_mul_of_nonneg_right hs1 (Real.sqrt_nonneg J)
      _ = Real.sqrt J := one_mul _
  have hsqrt_nn : 0 ≤ Real.sqrt J := Real.sqrt_nonneg J
  nlinarith

/-- Non-asymptotic expectation bound for the typical output excess:
$\mathbb{E}_{\mathcal{C}_n}\mathbb{E}_{Q_Z^n}[(dP_{\mathcal{C}_n, 1}/dQ_Z^n - 1)^+] \le
5 \exp(-n\varepsilon / 2)$. -/
theorem typicalTerms_expect_le_five_mul_exp (κ : Kernel X Z) [IsMarkovKernel κ]
    {Q_X : Measure X} [IsProbabilityMeasure Q_X]
    (h_ac : Q_X ⊗ₘ κ ≪ Q_X.prod (κ ∘ₘ Q_X))
    {n L L₁ : ℕ} (hn : 0 < n) [NeZero L₁] (m : Fin L) {ε R₁ : ℝ} (hε : 0 < ε)
    (hR₁ : (mutualInfo (Q_X ⊗ₘ κ)).toReal + 2 * ε ≤ R₁)
    (hL₁ : Real.exp ((n : ℝ) * R₁) ≤ (L₁ : ℝ)) :
    ∫ C, (∫ z, max (((typicalOutputPart κ Q_X ε m C).rnDeriv
        (blockMeasure (κ ∘ₘ Q_X) n) z).toReal - 1) 0 ∂blockMeasure (κ ∘ₘ Q_X) n)
          ∂randomCodebookMeasure Q_X n L L₁ ≤
      5 * Real.exp (-((n : ℝ) * ε / 2)) := by
  let Q_X_n := blockMeasure Q_X n
  let Q_Z_n := blockMeasure (κ ∘ₘ Q_X) n
  let P_C := randomCodebookMeasure Q_X n L L₁
  let J : ℝ := Real.exp (-(n : ℝ) * ε)
  have hJ_pos : 0 < J := Real.exp_pos _
  have hJ_le : J ≤ 1 := by
    dsimp only [J]; rw [Real.exp_le_one_iff]
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; nlinarith
  have hF_int := integrable_typicalPosPartProxy κ Q_X ε (n := n) (L := L) (L₁ := L₁) m
  rw [integral_congr_ae (ae_typicalOutputPart_posPart_eq κ h_ac ε m),
    ← (integral_prod_eq_iterated P_C Q_Z_n hF_int).1,
    (integral_prod_eq_iterated P_C Q_Z_n hF_int).2]
  obtain ⟨hdom_int, hdom_le⟩ := chernoff_tail_integrable_and_le hJ_pos hJ_le
  have hz_bound : ∀ᵐ z ∂Q_Z_n,
      ∫ C, typicalPosPartProxy κ Q_X ε m (C, z) ∂P_C ≤ 5 * Real.sqrt J := by
    filter_upwards [ae_lintegral_kernel_rnDeriv_le_one κ Q_X n] with z hz_rn
    let S_z : (Fin L × Fin L₁ → Fin n → X) → ℝ :=
      fun C ↦ ∑ w : Fin L₁, typicalTermDensity κ Q_X ε n L₁ (C (m, w)) z
    have hSz_meas : Measurable S_z := Finset.measurable_sum Finset.univ fun w _ ↦
      ((measurable_typicalTermDensity κ Q_X ε n L₁).comp measurable_prodMk_right).comp
        (measurable_codeword (m, w))
    have hY_int : Integrable (fun C ↦ max (S_z C - 1) 0) P_C :=
      Integrable.of_mem_Icc 0 _
        ((measurable_typicalPosPartProxy κ Q_X ε m).comp measurable_prodMk_right).aemeasurable
        (Filter.Eventually.of_forall fun C ↦ typicalPosPartProxy_mem_Icc κ Q_X ε m (C, z))
    change ∫ C, max (S_z C - 1) 0 ∂P_C ≤ 5 * Real.sqrt J
    rw [integral_posPart_sub_one_eq_integral_tail hY_int]
    let X_w : Fin L₁ → (Fin L × Fin L₁ → Fin n → X) → ℝ :=
      fun w C ↦ typicalTermDensity κ Q_X ε n L₁ (C (m, w)) z
    have h_indep : iIndepFun X_w P_C :=
      ((iIndepFun_codewords Q_X n L L₁).precomp (fun _ _ h ↦ (Prod.mk.inj h).2 :
        Function.Injective fun w : Fin L₁ ↦ (m, w))).comp
        (fun _ x ↦ typicalTermDensity κ Q_X ε n L₁ x z)
        (fun _ ↦ (measurable_typicalTermDensity κ Q_X ε n L₁).comp measurable_prodMk_right)
    have hX_meas : ∀ w ∈ (Finset.univ : Finset (Fin L₁)), AEMeasurable (X_w w) P_C :=
      fun w _ ↦ (((measurable_typicalTermDensity κ Q_X ε n L₁).comp
        measurable_prodMk_right).comp (measurable_codeword (m, w))).aemeasurable
    have hX_bdd : ∀ w ∈ (Finset.univ : Finset (Fin L₁)), ∀ᵐ C ∂P_C,
        X_w w C ∈ Set.Icc (0 : ℝ) J := fun w _ ↦
      Filter.Eventually.of_forall fun C ↦
        ⟨typicalTermDensity_nonneg κ Q_X ε n L₁ (C (m, w)) z,
          typicalTermDensity_le_exp κ Q_X hR₁ hL₁ (C (m, w)) z⟩
    have hmean_le : ∫ C, (∑ w : Fin L₁, X_w w C) ∂P_C ≤ 1 := by
      have hw_int : ∀ w : Fin L₁, Integrable (X_w w) P_C := fun w ↦
        Integrable.of_mem_Icc 0 J (hX_meas w (Finset.mem_univ w)) (hX_bdd w (Finset.mem_univ w))
      rw [(integrable_and_integral_finset_sum Finset.univ fun w _ ↦ hw_int w).2]
      have hsingle : ∫ x, typicalTermDensity κ Q_X ε n L₁ x z ∂Q_X_n ≤ (L₁ : ℝ)⁻¹ := by
        have hg_m : Measurable fun x ↦ typicalTermDensity κ Q_X ε n L₁ x z :=
          (measurable_typicalTermDensity κ Q_X ε n L₁).comp measurable_prodMk_right
        rw [integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun x ↦ typicalTermDensity_nonneg κ Q_X ε n L₁ x z)
          hg_m.aestronglyMeasurable]
        have hle_pt : ∀ x, ENNReal.ofReal (typicalTermDensity κ Q_X ε n L₁ x z) ≤
            (L₁ : ℝ≥0∞)⁻¹ * Kernel.rnDeriv (memorylessKernel n κ)
              (Kernel.const (Fin n → X) Q_Z_n) x z := fun x ↦ by
          dsimp only [typicalTermDensity]
          by_cases hx : (x, z) ∈ resolvabilityTypicalSet κ Q_X n ε
          · have hne : Kernel.rnDeriv (memorylessKernel n κ)
                (Kernel.const (Fin n → X) Q_Z_n) x z ≠ ⊤ :=
              ((typicalSlice_rnDeriv_le_ofReal_exp κ Q_X ε n hx).trans_lt
                ENNReal.ofReal_lt_top).ne
            rw [Set.indicator_of_mem hx, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_toReal hne, one_div,
              ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (NeZero.pos L₁)),
              ENNReal.ofReal_natCast]
          · rw [Set.indicator_of_notMem hx, mul_zero, ENNReal.ofReal_zero]; exact zero_le
        have hlint_le : ∫⁻ x, ENNReal.ofReal (typicalTermDensity κ Q_X ε n L₁ x z) ∂Q_X_n ≤
            (L₁ : ℝ≥0∞)⁻¹ := by
          calc ∫⁻ x, ENNReal.ofReal (typicalTermDensity κ Q_X ε n L₁ x z) ∂Q_X_n
              ≤ ∫⁻ x, (L₁ : ℝ≥0∞)⁻¹ * Kernel.rnDeriv (memorylessKernel n κ)
                  (Kernel.const (Fin n → X) Q_Z_n) x z ∂Q_X_n := lintegral_mono hle_pt
            _ = (L₁ : ℝ≥0∞)⁻¹ * ∫⁻ x, Kernel.rnDeriv (memorylessKernel n κ)
                  (Kernel.const (Fin n → X) Q_Z_n) x z ∂Q_X_n :=
                lintegral_const_mul _ ((Kernel.measurable_rnDeriv _ _).comp measurable_prodMk_right)
            _ ≤ (L₁ : ℝ≥0∞)⁻¹ * 1 := mul_le_mul_of_nonneg_left hz_rn zero_le
            _ = (L₁ : ℝ≥0∞)⁻¹ := mul_one _
        have hinv_ne : (L₁ : ℝ≥0∞)⁻¹ ≠ ⊤ := by
          rw [ne_eq, ENNReal.inv_eq_top]; exact Nat.cast_ne_zero.mpr (NeZero.ne L₁)
        exact (ENNReal.toReal_mono hinv_ne hlint_le).trans_eq
          (by rw [ENNReal.toReal_inv, ENNReal.toReal_natCast])
      have hw_eq : ∀ w : Fin L₁, ∫ C, X_w w C ∂P_C =
          ∫ x, typicalTermDensity κ Q_X ε n L₁ x z ∂Q_X_n := fun w ↦ by
        dsimp only [Q_X_n, P_C, X_w]
        rw [← map_codeword_randomCodebookMeasure Q_X n L L₁ (m, w)]
        exact (integral_map (f := fun x ↦ typicalTermDensity κ Q_X ε n L₁ x z)
          (measurable_codeword (m, w)).aemeasurable
          ((measurable_typicalTermDensity κ Q_X ε n L₁).comp
            measurable_prodMk_right).aestronglyMeasurable).symm
      simp_rw [hw_eq]
      calc (∑ _w : Fin L₁, ∫ x, typicalTermDensity κ Q_X ε n L₁ x z ∂Q_X_n)
          ≤ ∑ _w : Fin L₁, (L₁ : ℝ)⁻¹ := Finset.sum_le_sum fun _ _ ↦ hsingle
        _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne L₁))]
    have htail_pt : ∀ t ∈ Set.Ioi (0 : ℝ),
        P_C.real {C | t + 1 ≤ S_z C} ≤ Real.exp (-t ^ 2 / (2 * (1 + t / 3) * J)) := by
      intro t ht
      have hch := measureReal_sum_ge_one_add_mul_le_exp_chernoff h_indep hX_meas hJ_pos hX_bdd
        hmean_le (mem_Ioi.mp ht)
      have hev : {C | (1 + t) * 1 ≤ ∑ w : Fin L₁, X_w w C} = {C | t + 1 ≤ S_z C} := by
        ext C; simp only [Set.mem_ofPred_eq, S_z, X_w]; constructor <;> intro h <;> linarith
      have hexp_eq : -(t ^ 2 * 1) / (2 * (1 + t / 3) * J) = -t ^ 2 / (2 * (1 + t / 3) * J) := by
        ring
      rwa [hev, hexp_eq] at hch
    have hE_meas : MeasurableSet {q : ℝ × (Fin L × Fin L₁ → Fin n → X) | q.1 + 1 ≤ S_z q.2} :=
      measurableSet_le (measurable_fst.add measurable_const) (hSz_meas.comp measurable_snd)
    have hprob_meas : Measurable fun t : ℝ ↦ P_C.real {C | t + 1 ≤ S_z C} :=
      (Kernel.measurable_kernel_prodMk_left (κ := Kernel.const ℝ P_C) hE_meas).ennreal_toReal
    have hprob_int : IntegrableOn (fun t : ℝ ↦ P_C.real {C | t + 1 ≤ S_z C})
        (Set.Ioi 0) volume := by
      refine hdom_int.mono' hprob_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact htail_pt t ht
    refine (integral_mono_ae hprob_int hdom_int ?_).trans hdom_le
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact htail_pt t ht
  have hle_const : ∫ z, (∫ C, typicalPosPartProxy κ Q_X ε m (C, z) ∂P_C) ∂Q_Z_n ≤
      5 * Real.sqrt J := by
    calc ∫ z, (∫ C, typicalPosPartProxy κ Q_X ε m (C, z) ∂P_C) ∂Q_Z_n
        ≤ ∫ _z, (5 * Real.sqrt J) ∂Q_Z_n :=
          integral_mono_ae hF_int.integral_prod_right (integrable_const _) hz_bound
      _ = 5 * Real.sqrt J := by simp [Q_Z_n]
  have hsqrt_J : Real.sqrt J = Real.exp (-((n : ℝ) * ε / 2)) := by
    dsimp only [J]; rw [← Real.exp_half, neg_mul, neg_div]
  rwa [hsqrt_J] at hle_const

/-- Asymptotic exponential bound for the typical output excess when $\beta_1 < \varepsilon / 2$. -/
theorem typicalTerms_eventually_le_exp_neg (κ : Kernel X Z) [IsMarkovKernel κ]
    {Q_X : Measure X} [IsProbabilityMeasure Q_X]
    (h_ac : Q_X ⊗ₘ κ ≪ Q_X.prod (κ ∘ₘ Q_X))
    {ε β₁ : ℝ} (hε : 0 < ε) (hβ₁_lt : β₁ < ε / 2) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ {L L₁ : ℕ} [NeZero L₁] {R₁ : ℝ},
      (mutualInfo (Q_X ⊗ₘ κ)).toReal + 2 * ε ≤ R₁ →
      Real.exp ((n : ℝ) * R₁) ≤ (L₁ : ℝ) →
      ∀ m : Fin L,
        ∫ C, (∫ z, max (((typicalOutputPart κ Q_X ε m C).rnDeriv
            (blockMeasure (κ ∘ₘ Q_X) n) z).toReal - 1) 0 ∂blockMeasure (κ ∘ₘ Q_X) n)
              ∂randomCodebookMeasure Q_X n L L₁ ≤
          Real.exp (-(n : ℝ) * β₁) := by
  let δ : ℝ := ε / 2 - β₁
  have hδ : 0 < δ := sub_pos.mpr hβ₁_lt
  refine ⟨Nat.succ (Nat.ceil (Real.log 5 / δ)), fun n hn L L₁ _ _R₁ hR₁ hL₁ m ↦ ?_⟩
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos _) hn
  have hlog : Real.log 5 ≤ (n : ℝ) * δ := (div_le_iff₀ hδ).mp
    ((Nat.le_ceil _).trans ((Nat.cast_le.mpr (Nat.le_succ _)).trans (Nat.cast_le.mpr hn)))
  calc ∫ C, (∫ z, max (((typicalOutputPart κ Q_X ε m C).rnDeriv
          (blockMeasure (κ ∘ₘ Q_X) n) z).toReal - 1) 0 ∂blockMeasure (κ ∘ₘ Q_X) n)
            ∂randomCodebookMeasure Q_X n L L₁
      ≤ 5 * Real.exp (-((n : ℝ) * ε / 2)) :=
        typicalTerms_expect_le_five_mul_exp κ h_ac hn_pos m hε hR₁ hL₁
    _ = Real.exp (Real.log 5 - (n : ℝ) * ε / 2) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 5)]
    _ ≤ Real.exp (-(n : ℝ) * β₁) := Real.exp_le_exp.mpr (by dsimp only [δ] at hlog; linarith)

/-- Existence of a positive exponential decay rate $\beta_1 > 0$ for the typical output excess
(Lemma 2, `sections/4-Main_Results.tex:153-157`). -/
theorem exists_typicalTerms_exp_bound (κ : Kernel X Z) [IsMarkovKernel κ]
    {Q_X : Measure X} [IsProbabilityMeasure Q_X]
    (h_ac : Q_X ⊗ₘ κ ≪ Q_X.prod (κ ∘ₘ Q_X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ β₁ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ {L L₁ : ℕ} [NeZero L₁] {R₁ : ℝ},
      (mutualInfo (Q_X ⊗ₘ κ)).toReal + 2 * ε ≤ R₁ →
      Real.exp ((n : ℝ) * R₁) ≤ (L₁ : ℝ) →
      ∀ m : Fin L,
        ∫ C, (∫ z, max (((typicalOutputPart κ Q_X ε m C).rnDeriv
            (blockMeasure (κ ∘ₘ Q_X) n) z).toReal - 1) 0 ∂blockMeasure (κ ∘ₘ Q_X) n)
              ∂randomCodebookMeasure Q_X n L L₁ ≤
          Real.exp (-(n : ℝ) * β₁) :=
  ⟨ε / 4, by positivity, typicalTerms_eventually_le_exp_neg κ h_ac hε (by linarith)⟩

end TypicalBound

/-! ### Rényi-divergence exponential bound for atypical resolvability terms

Source correspondence: `sections/4-Main_Results.tex:167-172` (Lemma 3) and
`sections/8-Appendix.tex:93-128`. -/

section AtypicalBound

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace.CountablyGenerated Z]

/-- Rényi-divergence exponential upper bound on the atypical joint probability:
$(Q_X^n \otimes K^{\otimes n})(\mathcal{T}_\varepsilon^c) \le \exp(-n\beta_2)$. -/
theorem atypicalTerms_measureReal_le_exp (κ : Kernel X Z) [IsMarkovKernel κ]
    (Q_X : Measure X) [IsProbabilityMeasure Q_X]
    {α ε β₂ : ℝ} (hα : 1 < α)
    (hfin : renyiDiv (ENNReal.ofReal α) (Q_X ⊗ₘ κ) (Q_X.prod (κ ∘ₘ Q_X)) ≠ ⊤)
    (n : ℕ)
    (hβ₂ : β₂ ≤ (α - 1) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal + ε -
      (renyiDiv (ENNReal.ofReal α) (Q_X ⊗ₘ κ) (Q_X.prod (κ ∘ₘ Q_X))).toReal)) :
    (blockMeasure Q_X n ⊗ₘ memorylessKernel n κ).real
        (resolvabilityAtypicalSet κ Q_X n ε) ≤
      Real.exp (-(n : ℝ) * β₂) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  obtain ⟨hH_ne_top, _⟩ := hellingerIntegral_toReal_eq_exp_mul_renyiDiv hα₀ hα.ne' hfin
  have h_ac : Q_X ⊗ₘ κ ≪ Q_X.prod (κ ∘ₘ Q_X) :=
    fun A hQ ↦ by_contra fun hne ↦ hH_ne_top
      (hellingerIntegral_of_one_lt_of_not_ac hα fun hac ↦ hne (hac hQ))
  let Q_X_n := blockMeasure Q_X n
  let Q_Z_n := blockMeasure (κ ∘ₘ Q_X) n
  let κ_n := memorylessKernel n κ
  let P_n := Q_X_n ⊗ₘ κ_n
  have hcomp_n : κ_n ∘ₘ Q_X_n = Q_Z_n := memorylessKernel_comp_blockMeasure n κ Q_X
  have h_ac_n : P_n ≪ Q_X_n.prod (κ_n ∘ₘ Q_X_n) := hcomp_n ▸ ac_block_compProd h_ac n
  set t : ℝ := α - 1
  have ht : 0 < t := sub_pos.mpr hα
  set c : ℝ := (n : ℝ) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal + ε)
  let g : (Fin n → X) × (Fin n → Z) → ℝ≥0∞ :=
    fun p ↦ Kernel.rnDeriv κ_n (Kernel.const (Fin n → X) Q_Z_n) p.1 p.2 ^ t
  have hg_meas : Measurable g := (Kernel.measurable_rnDeriv _ _).pow_const t
  have hsub : resolvabilityAtypicalSet κ Q_X n ε ⊆
      {p | ENNReal.ofReal (Real.exp (t * c)) ≤ g p} := fun p hp ↦ by
    have hlt := (mem_resolvabilityAtypicalSet_iff κ Q_X n ε p).mp hp
    have hmul : ((t * c : ℝ) : EReal) ≤ (t : EReal) * infoDensity κ_n Q_Z_n p.1 p.2 :=
      EReal.coe_mul t c ▸ mul_le_mul_of_nonneg_left hlt.le (EReal.coe_nonneg.mpr ht.le)
    have hexp := EReal.exp_monotone hmul
    rwa [EReal.exp_coe, ereal_exp_mul_infoDensity] at hexp
  have hmarkov : ENNReal.ofReal (Real.exp (t * c)) * P_n (resolvabilityAtypicalSet κ Q_X n ε) ≤
      ∫⁻ p, g p ∂P_n :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
      (mul_meas_ge_le_lintegral₀ hg_meas.aemeasurable _)
  have hlint_eq : ∫⁻ p, g p ∂P_n = hellingerIntegral α P_n (Q_X_n.prod Q_Z_n) := by
    have h1t : 1 + t = α := by dsimp only [t]; ring
    have hH := hellingerIntegral_one_add_eq_lintegral_rnDeriv_rpow h_ac_n ht
    rw [h1t, hcomp_n] at hH; exact hH.symm
  rw [hlint_eq] at hmarkov
  have hrenyi_n : renyiDiv (ENNReal.ofReal α) P_n (Q_X_n.prod Q_Z_n) =
      (n : ℝ≥0∞) * renyiDiv (ENNReal.ofReal α) (Q_X ⊗ₘ κ) (Q_X.prod (κ ∘ₘ Q_X)) :=
    renyiDiv_block_compProd (ENNReal.ofReal α) Q_X κ n
  have hfin_n : renyiDiv (ENNReal.ofReal α) P_n (Q_X_n.prod Q_Z_n) ≠ ⊤ :=
    hrenyi_n ▸ ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hfin
  obtain ⟨hHn_ne_top, hHn_toReal⟩ :=
    hellingerIntegral_toReal_eq_exp_mul_renyiDiv hα₀ hα.ne' hfin_n
  have hreal_le := ENNReal.toReal_mono hHn_ne_top hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← measureReal_def,
    hHn_toReal, hrenyi_n, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal_le
  have hdiv : P_n.real (resolvabilityAtypicalSet κ Q_X n ε) ≤
      Real.exp (-(t * c)) * Real.exp ((α - 1) * ((n : ℝ) *
        (renyiDiv (ENNReal.ofReal α) (Q_X ⊗ₘ κ) (Q_X.prod (κ ∘ₘ Q_X))).toReal)) := by
    rw [Real.exp_neg]; exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr hreal_le
  rw [← Real.exp_add] at hdiv
  refine hdiv.trans (Real.exp_le_exp.mpr ?_)
  have hmul_β := mul_le_mul_of_nonneg_left hβ₂ (Nat.cast_nonneg n)
  dsimp only [t, c]; nlinarith

/-- Existence of a positive exponential decay rate $\beta_2 > 0$ for the atypical joint probability
under `HasFiniteInfoDensityMGF Q_X κ`. -/
theorem exists_atypicalTerms_exp_bound {Q_X : Measure X} [IsProbabilityMeasure Q_X]
    {κ : Kernel X Z} [IsMarkovKernel κ]
    (hMGF : HasFiniteInfoDensityMGF Q_X κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ β₂ > 0, ∀ n : ℕ,
      (blockMeasure Q_X n ⊗ₘ memorylessKernel n κ).real
          (resolvabilityAtypicalSet κ Q_X n ε) ≤
        Real.exp (-(n : ℝ) * β₂) := by
  obtain ⟨α, hα, hfin, hpos⟩ := hMGF.exists_renyi_exponent_pos hε
  exact ⟨_, hpos, fun n ↦ atypicalTerms_measureReal_le_exp κ Q_X hα hfin n le_rfl⟩

end AtypicalBound

/-! ### Expectation decay, double-exponential concentration, and RIS multi-eavesdropper bounds

Source correspondence: `sections/4-Main_Results.tex:120-126, 174-202` (Lemma 1 and Eq. (40)). -/

section MainResolvability

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace.CountablyGenerated Z]

/-- Non-asymptotic splitting bound for the expected total-variation distance into typical and
atypical terms. -/
theorem expect_resolvabilityTV_le_typical_add_atypical (κ : Kernel X Z) [IsMarkovKernel κ]
    {Q_X : Measure X} [IsProbabilityMeasure Q_X]
    (h_ac : Q_X ⊗ₘ κ ≪ Q_X.prod (κ ∘ₘ Q_X))
    (ε : ℝ) {n L L₁ : ℕ} [NeZero L₁] (m : Fin L) :
    ∫ C, resolvabilityTV κ Q_X m C ∂randomCodebookMeasure Q_X n L L₁ ≤
      (∫ C, (∫ z, max (((typicalOutputPart κ Q_X ε m C).rnDeriv
          (blockMeasure (κ ∘ₘ Q_X) n) z).toReal - 1) 0 ∂blockMeasure (κ ∘ₘ Q_X) n)
            ∂randomCodebookMeasure Q_X n L L₁) +
        (blockMeasure Q_X n ⊗ₘ memorylessKernel n κ).real
          (resolvabilityAtypicalSet κ Q_X n ε) := by
  let Q_Z_n := blockMeasure (κ ∘ₘ Q_X) n
  let P_C := randomCodebookMeasure Q_X n L L₁
  have htv_int : Integrable (resolvabilityTV κ Q_X m) P_C :=
    Integrable.of_mem_Icc 0 1 (measurable_resolvabilityTV κ Q_X m).aemeasurable
      (Filter.Eventually.of_forall fun C ↦
        ⟨resolvabilityTV_nonneg κ Q_X m C, resolvabilityTV_le_one κ Q_X m C⟩)
  have htyp_int : Integrable
      (fun C ↦ ∫ z, max (((typicalOutputPart κ Q_X ε m C).rnDeriv Q_Z_n z).toReal - 1) 0 ∂Q_Z_n)
      P_C :=
    ((integrable_typicalPosPartProxy κ Q_X ε m).integral_prod_left).congr
      (ae_typicalOutputPart_posPart_eq κ h_ac ε m).symm
  have hatyp_int : Integrable (fun C ↦ (atypicalOutputPart κ Q_X ε m C).real Set.univ) P_C := by
    let hA := measurableSet_resolvabilityAtypicalSet κ Q_X n ε
    have hg_meas : Measurable fun x : Fin n → X ↦
        (memorylessKernel n κ x).real (Prod.mk x ⁻¹' resolvabilityAtypicalSet κ Q_X n ε) :=
      (Kernel.measurable_kernel_prodMk_left hA).ennreal_toReal
    have heq : (fun C : Fin L × Fin L₁ → Fin n → X ↦
        (atypicalOutputPart κ Q_X ε m C).real Set.univ) =
          fun C ↦ ∑ w : Fin L₁, (L₁ : ℝ)⁻¹ * (memorylessKernel n κ (C (m, w))).real
            (Prod.mk (C (m, w)) ⁻¹' resolvabilityAtypicalSet κ Q_X n ε) :=
      funext (atypicalOutputPart_real_univ_eq κ Q_X ε m)
    rw [heq]
    exact (integrable_and_integral_finset_sum Finset.univ fun w _ ↦
      Integrable.const_mul (Integrable.of_mem_Icc 0 1
        (hg_meas.comp (measurable_codeword (m, w))).aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)) _).1
  have hpt_ae : ∀ᵐ C ∂P_C, resolvabilityTV κ Q_X m C ≤
      (∫ z, max (((typicalOutputPart κ Q_X ε m C).rnDeriv Q_Z_n z).toReal - 1) 0 ∂Q_Z_n) +
        (atypicalOutputPart κ Q_X ε m C).real Set.univ := by
    filter_upwards [ae_codebook_memorylessKernel_ac κ h_ac n L L₁ m] with C hC
    let P₁ := typicalOutputPart κ Q_X ε m C
    let P₂ := atypicalOutputPart κ Q_X ε m C
    have hP_ac : eveCondOutput κ (codebookEnc C) (unifFinMeasure L₁) m ≪ Q_Z_n :=
      Measure.AbsolutelyContinuous.mk fun A _hA hQ ↦ by
        rw [eveCondOutput_apply]
        exact Finset.sum_eq_zero fun w _ ↦ by rw [codebookEnc_apply, hC w hQ, mul_zero]
    have hP₂_ac : P₂ ≪ Q_Z_n := Measure.AbsolutelyContinuous.mk fun A _hA hQ ↦ by
      rw [atypicalOutputPart_apply]
      exact Finset.sum_eq_zero fun w _ ↦ by
        rw [hC w (measure_mono_null Set.inter_subset_left hQ), mul_zero]
    rw [resolvabilityTV_apply, probTvDist_eq_integral_posPart_of_ac hP_ac,
      eveCondOutput_eq_typical_add_atypical κ Q_X ε m C]
    have hpos_int₁ := integrable_posPart_rnDeriv_sub_one P₁ Q_Z_n
    have hrn₂_int : Integrable (fun z ↦ (P₂.rnDeriv Q_Z_n z).toReal) Q_Z_n :=
      Measure.integrable_toReal_rnDeriv
    have hle_z : ∀ᵐ z ∂Q_Z_n,
        max (((P₁ + P₂).rnDeriv Q_Z_n z).toReal - 1) 0 ≤
          max ((P₁.rnDeriv Q_Z_n z).toReal - 1) 0 + (P₂.rnDeriv Q_Z_n z).toReal := by
      filter_upwards [Measure.rnDeriv_add P₁ P₂ Q_Z_n, Measure.rnDeriv_ne_top P₁ Q_Z_n,
        Measure.rnDeriv_ne_top P₂ Q_Z_n] with z hz htop₁ htop₂
      rw [hz, Pi.add_apply, ENNReal.toReal_add htop₁ htop₂]
      have hb : 0 ≤ (P₂.rnDeriv Q_Z_n z).toReal := ENNReal.toReal_nonneg
      rcases le_or_gt 1 ((P₁.rnDeriv Q_Z_n z).toReal + (P₂.rnDeriv Q_Z_n z).toReal) with h1 | h1
      · rw [max_eq_left (by linarith)]
        linarith [le_max_left ((P₁.rnDeriv Q_Z_n z).toReal - 1) 0]
      · rw [max_eq_right (by linarith)]; exact add_nonneg (le_max_right _ _) hb
    calc ∫ z, max (((P₁ + P₂).rnDeriv Q_Z_n z).toReal - 1) 0 ∂Q_Z_n
        ≤ ∫ z, (max ((P₁.rnDeriv Q_Z_n z).toReal - 1) 0 + (P₂.rnDeriv Q_Z_n z).toReal) ∂Q_Z_n :=
          integral_mono_ae (integrable_posPart_rnDeriv_sub_one (P₁ + P₂) Q_Z_n)
            (hpos_int₁.add hrn₂_int) hle_z
      _ = (∫ z, max ((P₁.rnDeriv Q_Z_n z).toReal - 1) 0 ∂Q_Z_n) + P₂.real Set.univ := by
          rw [integral_add hpos_int₁ hrn₂_int, Measure.integral_toReal_rnDeriv hP₂_ac]
  refine (integral_mono_ae htv_int (htyp_int.add hatyp_int) hpt_ae).trans_eq ?_
  simp_rw [Pi.add_apply]
  rw [integral_add htyp_int hatyp_int, expect_atypicalOutputPart_univ]

private lemma two_mul_exp_neg_le_exp_neg {γ β : ℝ} (hgap : 0 < γ - β) {n : ℕ}
    (hn : Nat.ceil (Real.log 2 / (γ - β)) ≤ n) :
    2 * Real.exp (-(n : ℝ) * γ) ≤ Real.exp (-(n : ℝ) * β) := by
  have hlog2 : Real.log 2 ≤ (n : ℝ) * (γ - β) :=
    (div_le_iff₀ hgap).mp ((Nat.le_ceil _).trans (by exact_mod_cast hn))
  calc 2 * Real.exp (-(n : ℝ) * γ)
      = Real.exp (Real.log 2 - (n : ℝ) * γ) := by
        rw [neg_mul, sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ Real.exp (-(n : ℝ) * β) := Real.exp_le_exp.mpr (by linarith)

/-- Exponential decay of the expected total-variation distance over random wiretap codebooks under
`HasFiniteInfoDensityMGF Q_X κ` and $R_1 > I(X; Z)$. -/
theorem expect_resolvabilityTV_eventually_le_exp {Q_X : Measure X} [IsProbabilityMeasure Q_X]
    {κ : Kernel X Z} [IsMarkovKernel κ]
    (hMGF : HasFiniteInfoDensityMGF Q_X κ) {R₁ : ℝ}
    (hR₁ : (mutualInfo (Q_X ⊗ₘ κ)).toReal < R₁) :
    ∃ β > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ {L L₁ : ℕ} [NeZero L₁],
      Real.exp ((n : ℝ) * R₁) ≤ (L₁ : ℝ) →
      ∀ m : Fin L,
        ∫ C, resolvabilityTV κ Q_X m C ∂randomCodebookMeasure Q_X n L L₁ ≤
          Real.exp (-(n : ℝ) * β) := by
  let ε : ℝ := (R₁ - (mutualInfo (Q_X ⊗ₘ κ)).toReal) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hR₁_eq : (mutualInfo (Q_X ⊗ₘ κ)).toReal + 2 * ε ≤ R₁ := by dsimp only [ε]; linarith
  obtain ⟨β₁, hβ₁_pos, N₁, htyp⟩ := exists_typicalTerms_exp_bound κ hMGF.ac_compProd hε
  obtain ⟨β₂, hβ₂_pos, hatyp⟩ := exists_atypicalTerms_exp_bound hMGF hε
  let γ : ℝ := min β₁ β₂
  have hγ_pos : 0 < γ := lt_min hβ₁_pos hβ₂_pos
  let β : ℝ := γ / 2
  have hgap : 0 < γ - β := by dsimp only [β]; linarith
  refine ⟨β, half_pos hγ_pos, max N₁ (Nat.ceil (Real.log 2 / (γ - β))), ?_⟩
  intro n hn L L₁ _ hL₁ m
  have hnN₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn_ceil : Nat.ceil (Real.log 2 / (γ - β)) ≤ n := (le_max_right _ _).trans hn
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : Real.exp (-(n : ℝ) * β₁) ≤ Real.exp (-(n : ℝ) * γ) :=
    Real.exp_le_exp.mpr (by have := min_le_left β₁ β₂; nlinarith)
  have h2 : Real.exp (-(n : ℝ) * β₂) ≤ Real.exp (-(n : ℝ) * γ) :=
    Real.exp_le_exp.mpr (by have := min_le_right β₁ β₂; nlinarith)
  exact (expect_resolvabilityTV_le_typical_add_atypical κ hMGF.ac_compProd ε m).trans
    ((add_le_add (htyp n hnN₁ hR₁_eq hL₁ m) (hatyp n)).trans
      ((by linarith : _ ≤ 2 * Real.exp (-(n : ℝ) * γ)).trans
        (two_mul_exp_neg_le_exp_neg hgap hn_ceil)))

/-- Double-exponential concentration of `resolvabilityTV` over random wiretap codebooks under
`HasFiniteInfoDensityMGF Q_X κ` and $R_1 > I(X; Z)$. -/
theorem resolvabilityTV_double_exp_tail {Q_X : Measure X} [IsProbabilityMeasure Q_X]
    {κ : Kernel X Z} [IsMarkovKernel κ]
    (hMGF : HasFiniteInfoDensityMGF Q_X κ) {R₁ : ℝ}
    (hR₁ : (mutualInfo (Q_X ⊗ₘ κ)).toReal < R₁) :
    ∃ ζ₁ > 0, ∃ ζ₂ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ {L L₁ : ℕ} [NeZero L₁],
      Real.exp ((n : ℝ) * R₁) ≤ (L₁ : ℝ) →
      ∀ m : Fin L,
        (randomCodebookMeasure Q_X n L L₁).real
            {C | Real.exp (-(n : ℝ) * ζ₁) ≤ resolvabilityTV κ Q_X m C} ≤
          Real.exp (-Real.exp ((n : ℝ) * ζ₂)) := by
  have hR₁_pos : 0 < R₁ := ENNReal.toReal_nonneg.trans_lt hR₁
  obtain ⟨β, hβ_pos, N₁, hexp_tv⟩ := expect_resolvabilityTV_eventually_le_exp hMGF hR₁
  let b : ℝ := R₁ / 2
  let ζ₂ : ℝ := R₁ - b
  have hζ₂_pos : 0 < ζ₂ := by dsimp only [ζ₂, b]; linarith
  let γ : ℝ := min β (b / 2)
  have hγ_pos : 0 < γ := lt_min hβ_pos (half_pos (half_pos hR₁_pos))
  let ζ₁ : ℝ := γ / 2
  have hgap : 0 < γ - ζ₁ := by dsimp only [ζ₁]; linarith
  refine ⟨ζ₁, half_pos hγ_pos, ζ₂, hζ₂_pos, max N₁ (Nat.ceil (Real.log 2 / (γ - ζ₁))), ?_⟩
  intro n hn L L₁ _ hL₁ m
  have hnN₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn_ceil : Nat.ceil (Real.log 2 / (γ - ζ₁)) ≤ n := (le_max_right _ _).trans hn
  let ε_n : ℝ := (1 / Real.sqrt 2) * Real.exp (-(n : ℝ) * (b / 2))
  have hinv_sqrt2_le : 1 / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr zero_lt_two), ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsum_le : Real.exp (-(n : ℝ) * β) + ε_n ≤ Real.exp (-(n : ℝ) * ζ₁) := by
    have h1 : Real.exp (-(n : ℝ) * β) ≤ Real.exp (-(n : ℝ) * γ) :=
      Real.exp_le_exp.mpr (by have := min_le_left β (b / 2); nlinarith)
    have h2 : ε_n ≤ Real.exp (-(n : ℝ) * γ) :=
      (mul_le_mul_of_nonneg_right hinv_sqrt2_le (Real.exp_pos _).le).trans
        ((one_mul _).trans_le (Real.exp_le_exp.mpr (by have := min_le_right β (b / 2); nlinarith)))
    exact (by linarith : _ ≤ 2 * Real.exp (-(n : ℝ) * γ)).trans
      (two_mul_exp_neg_le_exp_neg hgap hn_ceil)
  have hmean := hexp_tv n hnN₁ hL₁ m
  have hsub_ev : {C : Fin L × Fin L₁ → Fin n → X |
        Real.exp (-(n : ℝ) * ζ₁) ≤ resolvabilityTV κ Q_X m C} ⊆
      {C : Fin L × Fin L₁ → Fin n → X | ε_n ≤ resolvabilityTV κ Q_X m C -
        ∫ C', resolvabilityTV κ Q_X m C' ∂randomCodebookMeasure Q_X n L L₁} := by
    intro C hC; rw [Set.mem_ofPred_eq] at hC ⊢; linarith
  have htwo_sq : 2 * ε_n ^ 2 = Real.exp (-(n : ℝ) * b) := by
    dsimp only [ε_n]
    have hsq2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [mul_pow, hsq2, ← mul_assoc]; norm_num
    rw [sq, ← Real.exp_add]; congr 1; ring
  refine (measureReal_mono hsub_ev).trans
    ((measureReal_resolvabilityTV_sub_integral_ge_le κ Q_X m (by positivity)).trans
      (Real.exp_le_exp.mpr ?_))
  have hprod : Real.exp ((n : ℝ) * ζ₂) ≤ 2 * ε_n ^ 2 * (L₁ : ℝ) := by
    calc Real.exp ((n : ℝ) * ζ₂)
        = Real.exp (-(n : ℝ) * b) * Real.exp ((n : ℝ) * R₁) := by
          rw [← Real.exp_add]; congr 1; dsimp only [ζ₂]; ring
      _ = 2 * ε_n ^ 2 * Real.exp ((n : ℝ) * R₁) := by rw [htwo_sq]
      _ ≤ 2 * ε_n ^ 2 * (L₁ : ℝ) := mul_le_mul_of_nonneg_left hL₁ (by positivity)
  linarith

end MainResolvability

/-! ### Multi-eavesdropper RIS wiretap channel specializations

Source correspondence: `sections/4-Main_Results.tex:120-126, 190-202` specialized to
`T : RISWiretapChannel Θ X Y d Z` across eavesdroppers `j : Fin d`. -/

section RISMultiEavesdropper

variable {Θ X Y : Type*} {d : ℕ} {Z : Fin d → Type*}
  [MeasurableSpace X] [MeasurableSpace Y] [∀ j, MeasurableSpace (Z j)]

/-- Identification of the `j`-th RIS eavesdropper conditional total-variation distance with
`resolvabilityTV (T.eveKernel θ j) Q_X m C`. -/
@[simp]
theorem probTvDist_risEveCondOutput_eq_resolvabilityTV
    (T : RISWiretapChannel Θ X Y d Z) (θ : Θ) (j : Fin d) (Q_X : Measure (X × X))
    {n L L₁ : ℕ} (m : Fin L) (C : Fin L × Fin L₁ → Fin n → X × X) :
    probTvDist (risEveCondOutput T θ j (codebookEnc C) (unifFinMeasure L₁) m)
        (blockMeasure (T.eveMarginal θ j Q_X) n) =
      resolvabilityTV (T.eveKernel θ j) Q_X m C := by
  rw [risEveCondOutput_def T θ j, RISWiretapChannel.eveMarginal_def, resolvabilityTV_apply]

/-- Multi-eavesdropper expected total-variation decay for `RISWiretapChannel`. -/
theorem ris_expect_tv_eventually_le_exp [∀ j, MeasurableSpace.CountablyGenerated (Z j)]
    [NeZero d] (T : RISWiretapChannel Θ X Y d Z) (θ : Θ)
    (Q_X : Measure (X × X)) [IsProbabilityMeasure Q_X]
    (hMGF : ∀ j : Fin d, HasFiniteInfoDensityMGF Q_X (T.eveKernel θ j))
    {R₁ : ℝ}
    (hR₁ : Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin d ↦ (mutualInfo (Q_X ⊗ₘ T.eveKernel θ j)).toReal) < R₁) :
    ∃ (β : Fin d → ℝ) (N₀ : ℕ), (∀ j : Fin d, 0 < β j) ∧
      ∀ n ≥ N₀, ∀ {L L₁ : ℕ} [NeZero L₁],
        Real.exp ((n : ℝ) * R₁) ≤ (L₁ : ℝ) →
        ∀ (j : Fin d) (m : Fin L),
          ∫ C, probTvDist (risEveCondOutput T θ j (codebookEnc C) (unifFinMeasure L₁) m)
              (blockMeasure (T.eveMarginal θ j Q_X) n) ∂randomCodebookMeasure Q_X n L L₁ ≤
            Real.exp (-(n : ℝ) * β j) := by
  have hj_bound : ∀ j : Fin d, ∃ β > 0, ∃ N_j : ℕ, ∀ n ≥ N_j,
      ∀ {L L₁ : ℕ} [NeZero L₁],
        Real.exp ((n : ℝ) * R₁) ≤ (L₁ : ℝ) → ∀ m : Fin L,
          ∫ C, resolvabilityTV (T.eveKernel θ j) Q_X m C ∂randomCodebookMeasure Q_X n L L₁ ≤
            Real.exp (-(n : ℝ) * β) := fun j ↦
    expect_resolvabilityTV_eventually_le_exp (hMGF j)
      ((Finset.le_sup' (fun k : Fin d ↦ (mutualInfo (Q_X ⊗ₘ T.eveKernel θ k)).toReal)
        (Finset.mem_univ j)).trans_lt hR₁)
  choose β hβ_pos N_j hN_j using hj_bound
  refine ⟨β, Finset.univ.sup N_j, hβ_pos, fun n hn _L _L₁ _ hL₁ j m ↦ ?_⟩
  simp_rw [probTvDist_risEveCondOutput_eq_resolvabilityTV]
  exact hN_j j n ((Finset.le_sup (f := N_j) (Finset.mem_univ j)).trans hn) hL₁ m

/-- Uniform multi-eavesdropper double-exponential concentration for `RISWiretapChannel`. -/
theorem ris_tv_double_exp_tail [∀ j, MeasurableSpace.CountablyGenerated (Z j)]
    [NeZero d] (T : RISWiretapChannel Θ X Y d Z) (θ : Θ)
    (Q_X : Measure (X × X)) [IsProbabilityMeasure Q_X]
    (hMGF : ∀ j : Fin d, HasFiniteInfoDensityMGF Q_X (T.eveKernel θ j))
    {R₁ : ℝ}
    (hR₁ : Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin d ↦ (mutualInfo (Q_X ⊗ₘ T.eveKernel θ j)).toReal) < R₁) :
    ∃ (ζ₁ ζ₂ : Fin d → ℝ) (N₀ : ℕ),
      (∀ j : Fin d, 0 < ζ₁ j) ∧ (∀ j : Fin d, 0 < ζ₂ j) ∧
      ∀ n ≥ N₀, ∀ {L L₁ : ℕ} [NeZero L₁],
        Real.exp ((n : ℝ) * R₁) ≤ (L₁ : ℝ) →
        ∀ (j : Fin d) (m : Fin L),
          (randomCodebookMeasure Q_X n L L₁).real
              {C | Real.exp (-(n : ℝ) * ζ₁ j) ≤
                probTvDist (risEveCondOutput T θ j (codebookEnc C) (unifFinMeasure L₁) m)
                  (blockMeasure (T.eveMarginal θ j Q_X) n)} ≤
            Real.exp (-Real.exp ((n : ℝ) * ζ₂ j)) := by
  have hj_tail : ∀ j : Fin d, ∃ ζ₁ > 0, ∃ ζ₂ > 0, ∃ N_j : ℕ, ∀ n ≥ N_j,
      ∀ {L L₁ : ℕ} [NeZero L₁],
        Real.exp ((n : ℝ) * R₁) ≤ (L₁ : ℝ) → ∀ m : Fin L,
          (randomCodebookMeasure Q_X n L L₁).real
              {C | Real.exp (-(n : ℝ) * ζ₁) ≤
                resolvabilityTV (T.eveKernel θ j) Q_X m C} ≤
            Real.exp (-Real.exp ((n : ℝ) * ζ₂)) := fun j ↦
    resolvabilityTV_double_exp_tail (hMGF j)
      ((Finset.le_sup' (fun k : Fin d ↦ (mutualInfo (Q_X ⊗ₘ T.eveKernel θ k)).toReal)
        (Finset.mem_univ j)).trans_lt hR₁)
  choose ζ₁ hζ₁_pos ζ₂ hζ₂_pos N_j hN_j using hj_tail
  refine ⟨ζ₁, ζ₂, Finset.univ.sup N_j, hζ₁_pos, hζ₂_pos, fun n hn _L _L₁ _ hL₁ j m ↦ ?_⟩
  simp_rw [probTvDist_risEveCondOutput_eq_resolvabilityTV]
  exact hN_j j n ((Finset.le_sup (f := N_j) (Finset.mem_univ j)).trans hn) hL₁ m

end RISMultiEavesdropper

end Papers.arxiv_2501_18236
