module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattes Mollenhauer, Christian Fiedler,
   "Fuk-Nagaev inequality in smooth Banach spaces: Optimum bounds for distributions of
   heavy-tailed martingales", arXiv:2512.10012v2, https://arxiv.org/abs/2512.10012v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Doob Martingale Representation and Conditional Moment / Hölder Bounds

Formalization of the Doob martingale representation, conditional moment bounds for coordinate-slice
deviations, and Hölder / normed-space reductions from Section 3 and Section 3.1 of the paper.

## Main declarations

* `Papers.arxiv_2512_10012.banachCoordExp`, `Papers.arxiv_2512_10012.banachCoordExp_def`,
  `Papers.arxiv_2512_10012.banachCoordExp_update`, `Papers.arxiv_2512_10012.condSliceFun`,
  `Papers.arxiv_2512_10012.condSliceFun_def`, `Papers.arxiv_2512_10012.banachPrefixExp`,
  `Papers.arxiv_2512_10012.banachPrefixExp_def`
* `Papers.arxiv_2512_10012.prefixFiltration`, `Papers.arxiv_2512_10012.prefixFiltration_apply`,
  `Papers.arxiv_2512_10012.prefixFiltration_zero`,
  `Papers.arxiv_2512_10012.measurable_prefixFiltration_of_lt`
* `Papers.arxiv_2512_10012.doobMartingale`, `Papers.arxiv_2512_10012.doobMartingale_def`,
  `Papers.arxiv_2512_10012.doobMartingale_zero`, `Papers.arxiv_2512_10012.doobMartingale_ge`,
  `Papers.arxiv_2512_10012.doobMartingale_ae_eq_condExp`,
  `Papers.arxiv_2512_10012.martingale_doobMartingale`
* `Papers.arxiv_2512_10012.integrable_norm_doobMartingale_sub_rpow`,
  `Papers.arxiv_2512_10012.condExp_norm_doobMartingale_sub_rpow_le_of_le`,
  `Papers.arxiv_2512_10012.condExp_norm_doobMartingale_sub_rpow_le`
* `Papers.arxiv_2512_10012.sumMetricDist`, `Papers.arxiv_2512_10012.sumMetricDist_def`,
  `Papers.arxiv_2512_10012.sumMetricDist_nonneg`, `Papers.arxiv_2512_10012.sumMetricDist_self`,
  `Papers.arxiv_2512_10012.sumMetricDist_update_update`,
  `Papers.arxiv_2512_10012.integral_norm_condSliceFun_sub_le_holder`,
  `Papers.arxiv_2512_10012.integrable_dist_rpow_of_aestronglyMeasurable`,
* `Papers.arxiv_2512_10012.integral_dist_rpow_le_two_pow_mul_integral_norm_rpow`,
  `Papers.arxiv_2512_10012.integral_dist_rpow_le_two_mul_integral_norm_rpow`,
  `Papers.arxiv_2512_10012.integral_dist_rpow_le_max_two_pow_mul_integral_norm_rpow`,
  `Papers.arxiv_2512_10012.integrable_norm_condSliceFun_rpow_of_holder`,
  `Papers.arxiv_2512_10012.integrable_norm_comp_rpow_of_holder`
* `Papers.arxiv_2512_10012.exists_nontrivial_doobMartingale_holder_witness`

## Source correspondence

* `main.tex` (Section 3, lines 455–584; Section 3.1, lines 586–664).
-/

public section

namespace Papers.arxiv_2512_10012

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

section CoordAndSlice
variable {Ω : Type*} {n : ℕ} {Z_ty : Fin n → Type*} {E : Type*}

/-- Coordinate-slice evaluation $f_k(\mathbf{z}; \mathbf{Z})(\omega) =
f(\mathrm{update}(\mathbf{z}, k, Z_k(\omega)))$. -/
def condSliceFun (f : (∀ i, Z_ty i) → E) (k : Fin n) (z : ∀ i, Z_ty i)
    (Z : ∀ i, Ω → Z_ty i) (ω : Ω) : E := f (Function.update z k (Z k ω))

/-- Definitional unfolding of `Papers.arxiv_2512_10012.condSliceFun`. -/
theorem condSliceFun_def (f : (∀ i, Z_ty i) → E) (k : Fin n) (z : ∀ i, Z_ty i)
    (Z : ∀ i, Ω → Z_ty i) (ω : Ω) :
    condSliceFun f k z Z ω = f (Function.update z k (Z k ω)) := by rfl

private def prefixSplice (k : ℕ) (x z : ∀ i : Fin n, Z_ty i) : ∀ i : Fin n, Z_ty i :=
  fun i ↦ if i.val < k then x i else z i

private lemma prefixSplice_succ_eq_update (k : Fin n) (x z : ∀ i : Fin n, Z_ty i) :
    prefixSplice (k.val + 1) x z = Function.update (prefixSplice k.val x z) k (x k) := by
  ext i; by_cases hik : i = k
  · subst hik; simp [prefixSplice]
  · rw [Function.update_of_ne hik]; by_cases hi : i.val < k.val
    · simp [prefixSplice, hi, Nat.lt_succ_of_lt hi]
    · simp [prefixSplice, hi, show ¬ i.val < k.val + 1 from fun h ↦ hik (Fin.ext (by omega))]

private lemma prefixSplice_update_left (k : Fin n) (x z : ∀ i : Fin n, Z_ty i) (y : Z_ty k) :
    prefixSplice k.val (Function.update x k y) z = prefixSplice k.val x z := by
  ext i; by_cases hi : i.val < k.val
  · simp [prefixSplice, hi,
      Function.update_of_ne (fun h ↦ absurd (congrArg Fin.val h ▸ hi) (lt_irrefl _))]
  · simp [prefixSplice, hi]

private lemma update_prefixSplice_succ (k : Fin n) (x z : ∀ i : Fin n, Z_ty i) (y : Z_ty k) :
    Function.update (prefixSplice (k.val + 1) x z) k y =
      prefixSplice k.val x (Function.update z k y) := by
  ext i; by_cases hik : i = k
  · subst hik; simp [prefixSplice]
  · rw [Function.update_of_ne hik]; by_cases hi : i.val < k.val
    · simp [prefixSplice, hi, Nat.lt_succ_of_lt hi]
    · simp [prefixSplice, hi, show ¬ i.val < k.val + 1 from fun h ↦ hik (Fin.ext (by omega)),
        Function.update_of_ne hik]

section BochnerOps
variable [∀ i, MeasurableSpace (Z_ty i)] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single-coordinate Bochner expectation on a finite product space, integrating out coordinate `k`
against `μ k` with all other coordinates of `z` held fixed. -/
noncomputable def banachCoordExp (μ : ∀ i, Measure (Z_ty i)) (k : Fin n)
    (f : (∀ i, Z_ty i) → E) (z : ∀ i, Z_ty i) : E := ∫ y, f (Function.update z k y) ∂(μ k)

/-- Definitional unfolding of `Papers.arxiv_2512_10012.banachCoordExp`. -/
theorem banachCoordExp_def (μ : ∀ i, Measure (Z_ty i)) (k : Fin n)
    (f : (∀ i, Z_ty i) → E) (z : ∀ i, Z_ty i) :
    banachCoordExp μ k f z = ∫ y, f (Function.update z k y) ∂(μ k) := by rfl

/-- Updating the already-integrated coordinate `k` leaves `banachCoordExp μ k f` unchanged. -/
@[simp, grind =]
theorem banachCoordExp_update (μ : ∀ i, Measure (Z_ty i)) (k : Fin n)
    (f : (∀ i, Z_ty i) → E) (z : ∀ i, Z_ty i) (y : Z_ty k) :
    banachCoordExp μ k f (Function.update z k y) = banachCoordExp μ k f z := by
  simp [banachCoordExp_def]

/-- Prefix Bochner expectation integrating out coordinates `i ≥ k` against `Measure.pi μ`. -/
noncomputable def banachPrefixExp (μ : ∀ i, Measure (Z_ty i)) (k : ℕ)
    (f : (∀ i, Z_ty i) → E) (x : ∀ i, Z_ty i) : E := ∫ z, f (prefixSplice k x z) ∂Measure.pi μ

/-- Definitional unfolding of `Papers.arxiv_2512_10012.banachPrefixExp`. -/
theorem banachPrefixExp_def (μ : ∀ i, Measure (Z_ty i)) (k : ℕ)
    (f : (∀ i, Z_ty i) → E) (x : ∀ i, Z_ty i) :
    banachPrefixExp μ k f x = ∫ z, f (fun i ↦ if i.val < k then x i else z i) ∂Measure.pi μ := by
  rfl

end BochnerOps
end CoordAndSlice

section PrefixFiltration
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {Z_ty : Fin n → Type*}
  [∀ i, MeasurableSpace (Z_ty i)]

@[instance_reducible]
private def prefixProductMeasSpace (Z_ty : Fin n → Type*) [∀ i, MeasurableSpace (Z_ty i)]
    (k : ℕ) : MeasurableSpace (∀ i : Fin n, Z_ty i) :=
  MeasurableSpace.comap (fun (x : ∀ i, Z_ty i) (i : {i : Fin n // i.val < k}) ↦ x i.1) inferInstance

private lemma prefixProductMeasSpace_le (k : ℕ) :
    prefixProductMeasSpace Z_ty k ≤ MeasurableSpace.pi :=
  (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).comap_le

/-- The coordinate-prefix filtration $\mathcal{F}_k = \sigma(Z_i : i < k)$ indexed by `k : ℕ`. -/
def prefixFiltration (Z : ∀ i, Ω → Z_ty i) (hZm : ∀ i, Measurable (Z i)) :
    Filtration ℕ ‹MeasurableSpace Ω› where
  seq k := MeasurableSpace.comap (fun ω (i : {i : Fin n // i.val < k}) ↦ Z i.1 ω) inferInstance
  mono' a b hab := by
    let r : (∀ i : {i : Fin n // i.val < b}, Z_ty i.1) →
        (∀ i : {i : Fin n // i.val < a}, Z_ty i.1) := fun u i ↦ u ⟨i.1, lt_of_lt_of_le i.2 hab⟩
    change MeasurableSpace.comap
        (r ∘ fun ω (i : {i : Fin n // i.val < b}) ↦ Z i.1 ω) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _).comap_le
  le' k := (measurable_pi_iff.mpr fun i ↦ hZm i.1).comap_le

/-- Definitional characterization of `(prefixFiltration Z hZm) k`. -/
theorem prefixFiltration_apply (Z : ∀ i, Ω → Z_ty i) (hZm : ∀ i, Measurable (Z i)) (k : ℕ) :
    prefixFiltration Z hZm k =
      MeasurableSpace.comap (fun ω (i : {i : Fin n // i.val < k}) ↦ Z i.1 ω) inferInstance := by
  rfl

/-- At `k = 0`, `prefixFiltration Z hZm 0` is the trivial $\sigma$-algebra `⊥`. -/
@[simp]
theorem prefixFiltration_zero (Z : ∀ i, Ω → Z_ty i) (hZm : ∀ i, Measurable (Z i)) :
    prefixFiltration Z hZm 0 = ⊥ := by
  refine eq_bot_iff.mpr fun s hs ↦ ?_
  rw [prefixFiltration_apply] at hs; obtain ⟨A, -, rfl⟩ := hs
  have hsub : Subsingleton (∀ i : {i : Fin n // i.val < 0}, Z_ty i.1) :=
    ⟨fun _ _ ↦ funext fun i ↦ False.elim (Nat.not_lt_zero _ i.2)⟩
  rcases Set.eq_empty_or_nonempty A with rfl | ⟨u, hu⟩
  · simp [MeasurableSet.empty]
  · have hA : A = Set.univ := Set.eq_univ_of_forall fun v ↦ Subsingleton.elim v u ▸ hu
    rw [hA, Set.preimage_univ]; exact MeasurableSet.univ

/-- Each coordinate `Z i` with `i.val < k` is `prefixFiltration Z hZm k`-measurable. -/
theorem measurable_prefixFiltration_of_lt (Z : ∀ i, Ω → Z_ty i) (hZm : ∀ i, Measurable (Z i))
    {k : ℕ} {i : Fin n} (hik : i.val < k) : Measurable[prefixFiltration Z hZm k] (Z i) := by
  rw [prefixFiltration_apply]
  exact (@measurable_pi_apply _ (fun j : {j : Fin n // j.val < k} ↦ Z_ty j.1) _
    ⟨i, hik⟩).comp (comap_measurable (fun ω (j : {j : Fin n // j.val < k}) ↦ Z j.1 ω))

private lemma prefixFiltration_eq_comap (Z : ∀ i, Ω → Z_ty i) (hZm : ∀ i, Measurable (Z i))
    (k : ℕ) :
    prefixFiltration Z hZm k = (prefixProductMeasSpace Z_ty k).comap (fun ω i ↦ Z i ω) := by
  rw [prefixFiltration_apply, prefixProductMeasSpace, MeasurableSpace.comap_comp]; rfl

end PrefixFiltration

section DoobMartingale
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {Z_ty : Fin n → Type*}
  [∀ i, MeasurableSpace (Z_ty i)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Centered Doob martingale $M_k = \mathbb{E}[f(\mathbf{Z}) \mid \mathcal{F}_k] -
\mathbb{E}[f(\mathbf{Z})]$ realized via `banachPrefixExp` against the marginal product measure
`Measure.pi (fun i ↦ P.map (Z i))`. -/
noncomputable def doobMartingale (P : Measure Ω) (Z : ∀ i, Ω → Z_ty i)
    (f : (∀ i, Z_ty i) → E) (k : ℕ) (ω : Ω) : E :=
  banachPrefixExp (fun i ↦ P.map (Z i)) k f (fun i ↦ Z i ω) -
    ∫ x, f x ∂Measure.pi (fun i ↦ P.map (Z i))

/-- Definitional unfolding of `Papers.arxiv_2512_10012.doobMartingale`. -/
theorem doobMartingale_def (P : Measure Ω) (Z : ∀ i, Ω → Z_ty i)
    (f : (∀ i, Z_ty i) → E) (k : ℕ) (ω : Ω) :
    doobMartingale P Z f k ω = banachPrefixExp (fun i ↦ P.map (Z i)) k f (fun i ↦ Z i ω) -
      ∫ x, f x ∂Measure.pi (fun i ↦ P.map (Z i)) := by rfl

/-- At `k = 0`, `doobMartingale P Z f 0` vanishes identically. -/
@[simp]
theorem doobMartingale_zero (P : Measure Ω) (Z : ∀ i, Ω → Z_ty i)
    (f : (∀ i, Z_ty i) → E) (ω : Ω) : doobMartingale P Z f 0 ω = 0 := by
  simp [doobMartingale_def, banachPrefixExp_def]

private lemma isProbabilityMeasure_map_of_measurable {P : Measure Ω} [IsProbabilityMeasure P]
    {β : Type*} [MeasurableSpace β] {g : Ω → β} (hg : Measurable g) :
    IsProbabilityMeasure (P.map g) :=
  ⟨by rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma measurePreserving_eval_pi {P : Measure Ω}
    {Z : ∀ i, Ω → Z_ty i} (hindep : iIndepFun Z P) (hZm : ∀ i, Measurable (Z i)) :
    MeasurePreserving (fun ω i ↦ Z i ω) P (Measure.pi fun i ↦ P.map (Z i)) :=
  ⟨measurable_pi_iff.mpr hZm, hindep.map_fun_eq_pi_map fun i ↦ (hZm i).aemeasurable⟩

private lemma integral_mp_comp {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {φ : α → β} (hmp : MeasurePreserving φ μ ν)
    {g : β → F} [NormedAddCommGroup F] [NormedSpace ℝ F] (hg : AEStronglyMeasurable g ν) :
    ∫ a, g (φ a) ∂μ = ∫ b, g b ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hg)]

private lemma integrable_of_mp_comp {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {φ : α → β} (hmp : MeasurePreserving φ μ ν)
    {f : β → F} [NormedAddCommGroup F] (hf_sm : AEStronglyMeasurable f ν)
    (hf_comp : Integrable (fun a ↦ f (φ a)) μ) : Integrable f ν := by
  rw [← hmp.map_eq]
  exact (integrable_map_measure (hmp.map_eq ▸ hf_sm) hmp.measurable.aemeasurable).mpr hf_comp

private lemma measurable_update_prod (k : Fin n) :
    Measurable (fun p : (∀ i, Z_ty i) × Z_ty k ↦ Function.update p.1 k p.2) :=
  measurable_pi_iff.mpr fun i ↦ by
    by_cases h : i = k <;> [subst h; simpa [Function.update_of_ne h, Function.comp_def] using
      (measurable_pi_apply i).comp measurable_fst]; simpa using measurable_snd

private lemma measurePreserving_update (μ : ∀ i, Measure (Z_ty i))
    [∀ i, IsProbabilityMeasure (μ i)] (k : Fin n) :
    MeasurePreserving (fun p : (∀ i, Z_ty i) × Z_ty k ↦ Function.update p.1 k p.2)
      ((Measure.pi μ).prod (μ k)) (Measure.pi μ) := by
  refine ⟨measurable_update_prod k, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_update_prod k) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (∀ i, Z_ty i) × Z_ty k ↦ Function.update p.1 k p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i ↦ if i = k then Set.univ else s i) ×ˢ s k := by
    ext ⟨x, y⟩; simp only [Set.mem_preimage, mem_univ_pi, mem_prod]
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, by simpa using h k⟩, fun ⟨hx, hy⟩ i ↦ ?_⟩
    · by_cases hi : i = k <;> [simp [hi]; simpa [hi, Function.update_of_ne hi] using h i]
    · by_cases hi : i = k <;> [subst hi; simpa [Function.update_of_ne hi, hi] using hx i]
      simpa using hy
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
    ← mul_prod_erase univ (fun i ↦ μ i (if i = k then Set.univ else s i)) (mem_univ k),
    ← mul_prod_erase univ (fun i ↦ μ i (s i)) (mem_univ k)]
  simp only [↓reduceIte, measure_univ, one_mul, mul_comm (μ k (s k))]
  congr 1; exact prod_congr rfl fun i hi ↦ by simp [ne_of_mem_erase hi]

private lemma measurable_prefixSplice (k : ℕ) :
    Measurable (fun p : (∀ i : Fin n, Z_ty i) × (∀ i : Fin n, Z_ty i) ↦
      prefixSplice k p.1 p.2) :=
  measurable_pi_iff.mpr fun i ↦ by
    by_cases hi : i.val < k <;> [simpa [prefixSplice, hi, Function.comp_def] using
      (measurable_pi_apply i).comp measurable_fst;
      simpa [prefixSplice, hi, Function.comp_def] using (measurable_pi_apply i).comp measurable_snd]

private lemma measurePreserving_prefixSplice (μ : ∀ i : Fin n, Measure (Z_ty i))
    [∀ i, IsProbabilityMeasure (μ i)] (k : ℕ) :
    MeasurePreserving (fun p : (∀ i, Z_ty i) × (∀ i, Z_ty i) ↦ prefixSplice k p.1 p.2)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  refine ⟨measurable_prefixSplice k, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_prefixSplice k) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (∀ i, Z_ty i) × (∀ i, Z_ty i) ↦ prefixSplice k p.1 p.2) ⁻¹'
      Set.univ.pi s = Set.univ.pi (fun i ↦ if i.val < k then s i else Set.univ) ×ˢ
        Set.univ.pi (fun i ↦ if i.val < k then Set.univ else s i) := by
    ext ⟨x, z⟩; simp only [Set.mem_preimage, mem_univ_pi, mem_prod]
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨hx, hz⟩ i ↦ ?_⟩
    · by_cases hi : i.val < k <;> [simpa [prefixSplice, hi] using h i; simp [hi]]
    · by_cases hi : i.val < k <;> [simp [hi]; simpa [prefixSplice, hi] using h i]
    · by_cases hi : i.val < k <;> [simpa [prefixSplice, hi] using hx i;
        simpa [prefixSplice, hi] using hz i]
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by by_cases hi : i.val < k <;> simp [hi]

private lemma stronglyMeasurable_banachPrefixExp (μ : ∀ i : Fin n, Measure (Z_ty i))
    [∀ i, IsProbabilityMeasure (μ i)] (k : ℕ) {f : (∀ i, Z_ty i) → E}
    (hf : StronglyMeasurable f) :
    StronglyMeasurable[prefixProductMeasSpace Z_ty k] (banachPrefixExp μ k f) := by
  let sf : (∀ i : {i : Fin n // i.val < k}, Z_ty i.1) × (∀ i : Fin n, Z_ty i) →
      ∀ i : Fin n, Z_ty i := fun p i ↦ if h : i.val < k then p.1 ⟨i, h⟩ else p.2 i
  have hsm_sf : Measurable sf := measurable_pi_iff.mpr fun i ↦ by
    by_cases h : i.val < k <;> [simpa [sf, h, Function.comp_def] using
      (measurable_pi_apply (⟨i, h⟩ : {i : Fin n // i.val < k})).comp measurable_fst;
      simpa [sf, h, Function.comp_def] using (measurable_pi_apply i).comp measurable_snd]
  exact ((hf.comp_measurable hsm_sf).integral_prod_right' (ν := Measure.pi μ)).comp_measurable
    (comap_measurable _)

private lemma stronglyMeasurable_doobMartingale (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ∀ i, Ω → Z_ty i) (hZm : ∀ i, Measurable (Z i)) {f : (∀ i, Z_ty i) → E}
    (hf_sm : StronglyMeasurable f) (k : ℕ) :
    StronglyMeasurable[prefixFiltration Z hZm k] (doobMartingale P Z f k) := by
  let _ : ∀ i, IsProbabilityMeasure (P.map (Z i)) := fun i ↦
    isProbabilityMeasure_map_of_measurable (hZm i)
  have hmeas_eval : Measurable[prefixFiltration Z hZm k, prefixProductMeasSpace Z_ty k]
      (fun ω i ↦ Z i ω) := by rw [prefixFiltration_eq_comap]; exact comap_measurable _
  exact ((stronglyMeasurable_banachPrefixExp (fun i ↦ P.map (Z i)) k hf_sm).comp_measurable
    hmeas_eval).sub stronglyMeasurable_const

/-- For `n ≤ k`, `doobMartingale P Z f k` recovers
`f (fun i ↦ Z i ω) - ∫ ω', f (fun i ↦ Z i ω') ∂P` pointwise on `Ω`. -/
theorem doobMartingale_ge {P : Measure Ω} [IsProbabilityMeasure P] [CompleteSpace E]
    {Z : ∀ i, Ω → Z_ty i} (hindep : iIndepFun Z P) (hZm : ∀ i, Measurable (Z i))
    {f : (∀ i, Z_ty i) → E} (hf_sm : StronglyMeasurable f) {k : ℕ} (hnk : n ≤ k) (ω : Ω) :
    doobMartingale P Z f k ω = f (fun i ↦ Z i ω) - ∫ ω', f (fun i ↦ Z i ω') ∂P := by
  let μ : ∀ i, Measure (Z_ty i) := fun i ↦ P.map (Z i)
  let _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    isProbabilityMeasure_map_of_measurable (hZm i)
  have hsp : ∀ z : ∀ i, Z_ty i, prefixSplice k (fun i ↦ Z i ω) z = fun i ↦ Z i ω := fun z ↦ by
    ext i; simp [prefixSplice, lt_of_lt_of_le i.isLt hnk]
  have h1 : banachPrefixExp μ k f (fun i ↦ Z i ω) = f (fun i ↦ Z i ω) := by
    rw [banachPrefixExp]; simp_rw [hsp]; rw [integral_const, probReal_univ, one_smul]
  rw [doobMartingale_def, h1,
    ← integral_mp_comp (measurePreserving_eval_pi hindep hZm) hf_sm.aestronglyMeasurable]

private lemma setIntegral_prefix_comp {P : Measure Ω}
    {Z : ∀ i, Ω → Z_ty i} (hindep : iIndepFun Z P) (hZm : ∀ i, Measurable (Z i)) {k : ℕ}
    {A : Set (∀ i : {i : Fin n // i.val < k}, Z_ty i.1)} (hA : MeasurableSet A)
    {g : (∀ i, Z_ty i) → E} (hg : StronglyMeasurable g) :
    ∫ ω in (fun ω (i : {i : Fin n // i.val < k}) ↦ Z i.1 ω) ⁻¹' A, g (fun i ↦ Z i ω) ∂P =
      ∫ x in (fun (x : ∀ i, Z_ty i) (i : {i : Fin n // i.val < k}) ↦ x i.1) ⁻¹' A,
        g x ∂Measure.pi (fun i ↦ P.map (Z i)) := by
  let s' : Set (∀ i, Z_ty i) :=
    (fun (x : ∀ i, Z_ty i) (i : {i : Fin n // i.val < k}) ↦ x i.1) ⁻¹' A
  have hs'_pi : MeasurableSet s' := (prefixProductMeasSpace_le k) s' ⟨A, hA, rfl⟩
  have hmp_Φ := measurePreserving_eval_pi hindep hZm
  rw [show (fun ω (i : {i : Fin n // i.val < k}) ↦ Z i.1 ω) ⁻¹' A = (fun ω i ↦ Z i ω) ⁻¹' s'
      from rfl, ← integral_indicator (hmp_Φ.measurable hs'_pi), ← integral_indicator hs'_pi]
  have hind : ((fun ω i ↦ Z i ω) ⁻¹' s').indicator (fun ω ↦ g (fun i ↦ Z i ω)) =
      fun ω ↦ s'.indicator g (fun i ↦ Z i ω) := by
    ext ω; by_cases h : (fun i ↦ Z i ω) ∈ s' <;> simp [h]
  rw [hind]; exact integral_mp_comp hmp_Φ (hg.indicator hs'_pi).aestronglyMeasurable

/-- `doobMartingale P Z f k` is almost surely equal to the conditional expectation of
`f (fun i ↦ Z i ·) - ∫ y, f (fun i ↦ Z i y) ∂P` given `prefixFiltration Z hZm k`. -/
theorem doobMartingale_ae_eq_condExp {P : Measure Ω} [IsProbabilityMeasure P] [CompleteSpace E]
    {Z : ∀ i, Ω → Z_ty i} (hindep : iIndepFun Z P) (hZm : ∀ i, Measurable (Z i))
    {f : (∀ i, Z_ty i) → E} (hf_sm : StronglyMeasurable f)
    (hf_int : Integrable (fun ω ↦ f (fun i ↦ Z i ω)) P) (k : ℕ) :
    doobMartingale P Z f k =ᵐ[P]
      P[fun ω' ↦ f (fun i ↦ Z i ω') - ∫ y, f (fun i ↦ Z i y) ∂P | prefixFiltration Z hZm k] := by
  let μ : ∀ i, Measure (Z_ty i) := fun i ↦ P.map (Z i)
  let _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    isProbabilityMeasure_map_of_measurable (hZm i)
  have hmp_Φ := measurePreserving_eval_pi hindep hZm
  have hf_pi := integrable_of_mp_comp hmp_Φ hf_sm.aestronglyMeasurable hf_int
  have hmp_sp := measurePreserving_prefixSplice μ k
  have hbp_int := (hmp_sp.integrable_comp_of_integrable hf_pi).integral_prod_left
  have hbp_sm := (stronglyMeasurable_banachPrefixExp μ k hf_sm).mono (prefixProductMeasSpace_le k)
  have hbp_cond : (fun ω ↦ banachPrefixExp μ k f (fun i ↦ Z i ω)) =ᵐ[P]
      P[fun ω' ↦ f (fun i ↦ Z i ω') | prefixFiltration Z hZm k] := by
    have hm := (prefixFiltration Z hZm).le k
    have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
      (fun _ _ _ ↦ (hmp_Φ.integrable_comp_of_integrable hbp_int).integrableOn)
      (fun s hs _ ↦ ?_) ((stronglyMeasurable_banachPrefixExp μ k hf_sm).comp_measurable (by
        rw [prefixFiltration_eq_comap]; exact comap_measurable _)).aestronglyMeasurable
    rw [prefixFiltration_apply] at hs; obtain ⟨A, hA, rfl⟩ := hs
    let s' : Set (∀ i, Z_ty i) :=
      (fun (x : ∀ i, Z_ty i) (i : {i : Fin n // i.val < k}) ↦ x i.1) ⁻¹' A
    have hs'_pi : MeasurableSet s' := (prefixProductMeasSpace_le k) s' ⟨A, hA, rfl⟩
    have hmem : ∀ x z : ∀ i, Z_ty i, prefixSplice k x z ∈ s' ↔ x ∈ s' := fun x z ↦ by
      change (fun i : {i : Fin n // i.val < k} ↦ prefixSplice k x z i.1) ∈ A ↔ _
      rw [show (fun i : {i : Fin n // i.val < k} ↦ prefixSplice k x z i.1) =
          fun i : {i : Fin n // i.val < k} ↦ x i.1 by ext i; simp [prefixSplice, i.2]]; rfl
    have hind : ∀ x, s'.indicator (banachPrefixExp μ k f) x =
        ∫ z, s'.indicator f (prefixSplice k x z) ∂Measure.pi μ := fun x ↦ by
      by_cases hx : x ∈ s'
      · simp only [Set.indicator_of_mem hx, banachPrefixExp]
        exact integral_congr_ae (ae_of_all _ fun z ↦
          (Set.indicator_of_mem ((hmem x z).mpr hx) f).symm)
      · simp only [Set.indicator_of_notMem hx]; symm
        rw [integral_congr_ae (ae_of_all _ fun z ↦
          Set.indicator_of_notMem (mt (hmem x z).mp hx) f), integral_zero]
    rw [setIntegral_prefix_comp hindep hZm hA hbp_sm, setIntegral_prefix_comp hindep hZm hA hf_sm,
      ← integral_indicator hs'_pi, ← integral_indicator hs'_pi]
    change (∫ x, s'.indicator (banachPrefixExp μ k f) x ∂Measure.pi μ) =
      ∫ x, s'.indicator f x ∂Measure.pi μ
    simp_rw [hind]
    rw [← integral_prod (fun p : (∀ i, Z_ty i) × (∀ i, Z_ty i) ↦
        s'.indicator f (prefixSplice k p.1 p.2))
      (hmp_sp.integrable_comp_of_integrable (hf_pi.indicator hs'_pi))]
    exact integral_mp_comp hmp_sp (hf_sm.indicator hs'_pi).aestronglyMeasurable
  have hconst_eq := (integral_mp_comp hmp_Φ hf_sm.aestronglyMeasurable).symm
  have hsub : P[fun ω' ↦ f (fun i ↦ Z i ω') - ∫ y, f (fun i ↦ Z i y) ∂P |
        prefixFiltration Z hZm k] =ᵐ[P]
      P[fun ω' ↦ f (fun i ↦ Z i ω') | prefixFiltration Z hZm k] -
        P[fun _ : Ω ↦ ∫ y, f (fun i ↦ Z i y) ∂P | prefixFiltration Z hZm k] :=
    condExp_sub hf_int (integrable_const _) (prefixFiltration Z hZm k)
  have hcc : P[fun _ : Ω ↦ ∫ y, f (fun i ↦ Z i y) ∂P | prefixFiltration Z hZm k] =
      fun _ ↦ ∫ y, f (fun i ↦ Z i y) ∂P := condExp_const ((prefixFiltration Z hZm).le k) _
  filter_upwards [hbp_cond, hsub] with ω h1 h2
  rw [doobMartingale_def, hconst_eq, h2, Pi.sub_apply, hcc, h1]

/-- `doobMartingale P Z f` is a martingale with respect to `prefixFiltration Z hZm` and `P`. -/
theorem martingale_doobMartingale {P : Measure Ω} [IsProbabilityMeasure P] [CompleteSpace E]
    {Z : ∀ i, Ω → Z_ty i} (hindep : iIndepFun Z P) (hZm : ∀ i, Measurable (Z i))
    {f : (∀ i, Z_ty i) → E} (hf_sm : StronglyMeasurable f)
    (hf_int : Integrable (fun ω ↦ f (fun i ↦ Z i ω)) P) :
    Martingale (doobMartingale P Z f) (prefixFiltration Z hZm) P :=
  (martingale_condExp (fun ω' ↦ f (fun i ↦ Z i ω') - ∫ y, f (fun i ↦ Z i y) ∂P)
    (prefixFiltration Z hZm) P).congr
    (fun k ↦ stronglyMeasurable_doobMartingale P Z hZm hf_sm k)
    (fun k ↦ (doobMartingale_ae_eq_condExp hindep hZm hf_sm hf_int k).symm)

end DoobMartingale

section CondMomentBounds

private lemma norm_integral_rpow_le_integral_norm_rpow {α E : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : α → E} {p : ℝ} (hp : 1 ≤ p) (hg : MemLp g (ENNReal.ofReal p) ν) :
    ‖∫ y, g y ∂ν‖ ^ p ≤ ∫ y, ‖g y‖ ^ p ∂ν := by
  have hp0 : 0 < p := by linarith
  have hle : (eLpNorm g 1 ν).toReal ≤ (eLpNorm g (ENNReal.ofReal p) ν).toReal :=
    ENNReal.toReal_mono hg.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp))
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal one_ne_zero ENNReal.one_ne_top
      hg.aestronglyMeasurable, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at hle
  simp only [ENNReal.toReal_one, Real.rpow_one, ← one_div, div_one] at hle
  exact (Real.rpow_le_rpow (norm_nonneg _) ((norm_integral_le_integral_norm g).trans hle)
    hp0.le).trans_eq <| by
      rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
        one_div_mul_cancel hp0.ne', Real.rpow_one]

private lemma memLp_of_integrable_norm_rpow {α E : Type*} [MeasurableSpace α] {ν : Measure α}
    {g : α → E} [NormedAddCommGroup E] {p : ℝ} (hp : 0 < p) (hgm : AEStronglyMeasurable g ν)
    (hg : Integrable (fun x ↦ ‖g x‖ ^ p) ν) : MemLp g (ENNReal.ofReal p) ν := by
  rw [← integrable_norm_rpow_iff hgm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]
  simpa only [ENNReal.toReal_ofReal hp.le] using hg

private lemma memLp_integral_prod_of_mp {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {η : Measure β} [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : α × β → α}
    (hmp : MeasurePreserving φ (ν.prod η) ν) {p : ℝ} (hp : 1 ≤ p) {f : α → E}
    (hf_sm : StronglyMeasurable f) (hf : MemLp f (ENNReal.ofReal p) ν) :
    MemLp (fun x ↦ ∫ y, f (φ (x, y)) ∂η) (ENNReal.ofReal p) ν := by
  have hp0 : 0 < p := by linarith
  have hcomp_p : Integrable (fun q : α × β ↦ ‖f (φ q)‖ ^ p) (ν.prod η) := by
    simpa only [Function.comp_apply, ENNReal.toReal_ofReal hp0.le] using
      (hf.comp_measurePreserving hmp).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hsm_out := (hf_sm.comp_measurable hmp.measurable).integral_prod_right' (ν := η)
  refine memLp_of_integrable_norm_rpow hp0 hsm_out.aestronglyMeasurable
    (hcomp_p.integral_prod_left.mono'
      ((continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp_stronglyMeasurable
        hsm_out).aestronglyMeasurable ?_)
  filter_upwards [hcomp_p.prod_right_ae] with x hxp
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  have hm_y : Measurable (fun y : β ↦ φ (x, y)) :=
    hmp.measurable.comp (measurable_const.prodMk measurable_id)
  exact norm_integral_rpow_le_integral_norm_rpow hp <|
    memLp_of_integrable_norm_rpow hp0 (hf_sm.comp_measurable hm_y).aestronglyMeasurable hxp

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {Z_ty : Fin n → Type*}
  [∀ i, MeasurableSpace (Z_ty i)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma memLp_banachPrefixExp_comp {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ∀ i, Ω → Z_ty i} (hindep : iIndepFun Z P) (hZm : ∀ i, Measurable (Z i))
    {f : (∀ i, Z_ty i) → E} (hf_sm : StronglyMeasurable f) {p : ℝ} (hp : 1 ≤ p)
    (hf_p : Integrable (fun ω ↦ ‖f (fun i ↦ Z i ω)‖ ^ p) P) (j : ℕ) :
    MemLp (fun ω ↦ banachPrefixExp (fun i ↦ P.map (Z i)) j f (fun i ↦ Z i ω))
      (ENNReal.ofReal p) P := by
  have hp0 : 0 < p := by linarith
  let _ : ∀ i, IsProbabilityMeasure (P.map (Z i)) := fun i ↦
    isProbabilityMeasure_map_of_measurable (hZm i)
  have hmp_Φ := measurePreserving_eval_pi hindep hZm
  have hf_pi_p := integrable_of_mp_comp hmp_Φ
    ((continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp_stronglyMeasurable
      hf_sm).aestronglyMeasurable hf_p
  exact (memLp_integral_prod_of_mp (measurePreserving_prefixSplice _ j) hp hf_sm
    (memLp_of_integrable_norm_rpow hp0 hf_sm.aestronglyMeasurable hf_pi_p)).comp_measurePreserving
    hmp_Φ

/-- For `1 ≤ p` and `k : Fin n`, the `p`-th power norm of the Doob martingale increment
`doobMartingale P Z f (k.val + 1) - doobMartingale P Z f k.val` is integrable when
`ω ↦ ‖f (fun i ↦ Z i ω)‖ ^ p` is integrable. -/
theorem integrable_norm_doobMartingale_sub_rpow {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ∀ i, Ω → Z_ty i} (hindep : iIndepFun Z P) (hZm : ∀ i, Measurable (Z i))
    {f : (∀ i, Z_ty i) → E} (hf_sm : StronglyMeasurable f) {p : ℝ} (hp : 1 ≤ p)
    (hf_p : Integrable (fun ω ↦ ‖f (fun i ↦ Z i ω)‖ ^ p) P) (k : Fin n) :
    Integrable (fun ω ↦
      ‖doobMartingale P Z f (k.val + 1) ω - doobMartingale P Z f k.val ω‖ ^ p) P := by
  have hp0 : 0 < p := by linarith
  have hdiff : MemLp (fun ω ↦ doobMartingale P Z f (k.val + 1) ω - doobMartingale P Z f k.val ω)
      (ENNReal.ofReal p) P := by
    convert (memLp_banachPrefixExp_comp hindep hZm hf_sm hp hf_p (k.val + 1)).sub
      (memLp_banachPrefixExp_comp hindep hZm hf_sm hp hf_p k.val) using 1
    ext ω; simp [doobMartingale_def]
  simpa only [ENNReal.toReal_ofReal hp0.le] using
    hdiff.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top

private lemma setIntegral_slice_le {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ∀ i, Ω → Z_ty i} (hZm : ∀ i, Measurable (Z i)) {f : (∀ i, Z_ty i) → E}
    (hf_sm : StronglyMeasurable f) {p : ℝ} (hp0 : 0 < p) (k : Fin n) {M : ℝ}
    (hM : ∀ z : ∀ i, Z_ty i,
      ∫ ω, ‖condSliceFun f k z Z ω - ∫ ω', condSliceFun f k z Z ω' ∂P‖ ^ p ∂P ≤ M)
    (s' : Set (∀ i, Z_ty i)) (hs'_pi : MeasurableSet s')
    (hs'_upd : ∀ (x : ∀ i, Z_ty i) (y : Z_ty k), Function.update x k y ∈ s' ↔ x ∈ s')
    (hH_prod_p : Integrable (fun q : (∀ i, Z_ty i) × (∀ i, Z_ty i) ↦
        ‖f (prefixSplice (k.val + 1) q.1 q.2) -
          banachCoordExp (fun i ↦ P.map (Z i)) k f (prefixSplice (k.val + 1) q.1 q.2)‖ ^ p)
      ((Measure.pi fun i ↦ P.map (Z i)).prod (Measure.pi fun i ↦ P.map (Z i)))) :
    ∫ x in s', (∫ z, ‖f (prefixSplice (k.val + 1) x z) -
        banachCoordExp (fun i ↦ P.map (Z i)) k f (prefixSplice (k.val + 1) x z)‖ ^ p
      ∂Measure.pi fun i ↦ P.map (Z i)) ∂Measure.pi (fun i ↦ P.map (Z i)) ≤
      M * (Measure.pi fun i ↦ P.map (Z i)).real s' := by
  let μ : ∀ i, Measure (Z_ty i) := fun i ↦ P.map (Z i)
  let _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    isProbabilityMeasure_map_of_measurable (hZm i)
  let H : (∀ i, Z_ty i) → (∀ i, Z_ty i) → ℝ := fun x z ↦
    ‖f (prefixSplice (k.val + 1) x z) - banachCoordExp μ k f (prefixSplice (k.val + 1) x z)‖ ^ p
  have hH_res : Integrable (fun q : (∀ i, Z_ty i) × (∀ i, Z_ty i) ↦ H q.1 q.2)
      (((Measure.pi μ).restrict s').prod (Measure.pi μ)) :=
    hH_prod_p.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  rw [integral_integral_swap hH_res]
  have hmp_u := measurePreserving_update μ k
  refine (integral_mono_ae hH_res.integral_prod_right
    (integrable_const (M * (Measure.pi μ).real s')) ?_).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])
  filter_upwards [hH_prod_p.prod_left_ae] with z hz_int
  let slice : (∀ i, Z_ty i) → Z_ty k → ℝ := fun w y ↦
    ‖f (Function.update w k y) - banachCoordExp μ k f w‖ ^ p
  have hind_eq : ∀ x, s'.indicator (fun x ↦ H x z) x =
      s'.indicator (fun _ ↦ (1 : ℝ)) x * slice (prefixSplice k.val x z) (x k) := fun x ↦ by
    by_cases hx : x ∈ s' <;> simp [hx, H, slice, prefixSplice_succ_eq_update, banachCoordExp_update]
  let comp : (∀ i, Z_ty i) × Z_ty k → ℝ := fun q ↦
    s'.indicator (fun _ ↦ (1 : ℝ)) q.1 * slice (prefixSplice k.val q.1 z) q.2
  have hcomp_eq : comp = (fun x ↦ s'.indicator (fun x ↦ H x z) x) ∘
      (fun q : (∀ i, Z_ty i) × Z_ty k ↦ Function.update q.1 k q.2) := by
    ext ⟨x, y⟩; dsimp only [comp, Function.comp_apply]
    rw [hind_eq, Function.update_self, prefixSplice_update_left]
    congr 1; by_cases hx : x ∈ s' <;> simp [hx, hs'_upd x y]
  have hcomp_int : Integrable comp ((Measure.pi μ).prod (μ k)) :=
    hcomp_eq ▸ hmp_u.integrable_comp_of_integrable (hz_int.indicator hs'_pi)
  have hset_u : ∫ x in s', H x z ∂Measure.pi μ =
      ∫ x in s', (∫ y, slice (prefixSplice k.val x z) y ∂(μ k)) ∂Measure.pi μ := by
    have h1 : ∫ x, s'.indicator (fun x ↦ H x z) x ∂Measure.pi μ =
        ∫ q, comp q ∂((Measure.pi μ).prod (μ k)) :=
      hcomp_eq ▸ (integral_mp_comp hmp_u (hz_int.indicator hs'_pi).aestronglyMeasurable).symm
    rw [← integral_indicator hs'_pi, h1, integral_prod _ hcomp_int, ← integral_indicator hs'_pi]
    congr 1; ext x; dsimp only [comp]; rw [integral_const_mul]; by_cases hx : x ∈ s' <;> simp [hx]
  have hslice_le : ∀ w : ∀ i, Z_ty i, ∫ y, slice w y ∂(μ k) ≤ M := fun w ↦ by
    have hzk_sm : StronglyMeasurable (fun y ↦ f (Function.update w k y)) :=
      hf_sm.comp_measurable (measurable_pi_iff.mpr fun i ↦ by
        by_cases hi : i = k <;> [subst hi; simp [Function.update_of_ne hi]]
        simp only [Function.update_self]; exact measurable_id)
    have hce_w : banachCoordExp μ k f w = ∫ ω', condSliceFun f k w Z ω' ∂P := by
      rw [banachCoordExp_def, show μ k = P.map (Z k) from rfl,
        integral_map (hZm k).aemeasurable hzk_sm.aestronglyMeasurable]; rfl
    rw [show ∫ y, slice w y ∂(μ k) =
        ∫ ω', ‖condSliceFun f k w Z ω' - ∫ ω'', condSliceFun f k w Z ω'' ∂P‖ ^ p ∂P from by
      dsimp only [slice]; rw [hce_w, show μ k = P.map (Z k) from rfl]
      exact integral_map (hZm k).aemeasurable
        ((continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp_stronglyMeasurable
          (hzk_sm.sub stronglyMeasurable_const)).aestronglyMeasurable]
    exact hM w
  have hinter_int : Integrable (fun x ↦ ∫ y, slice (prefixSplice k.val x z) y ∂(μ k))
      ((Measure.pi μ).restrict s') :=
    hcomp_int.integral_prod_left.restrict.congr (by
      filter_upwards [ae_restrict_mem hs'_pi] with x hx
      dsimp only [comp]; rw [integral_const_mul, Set.indicator_of_mem hx, one_mul])
  rw [hset_u]; simpa [setIntegral_const, smul_eq_mul, mul_comm] using
    integral_mono_ae hinter_int (integrable_const M)
      (ae_of_all _ fun x ↦ hslice_le (prefixSplice k.val x z))

/-- Conditional $p$-th moment bound ($p \ge 1$) for a Doob martingale increment given an explicit
uniform bound `M` across all coordinate slices `condSliceFun f k z Z`. -/
theorem condExp_norm_doobMartingale_sub_rpow_le_of_le {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ∀ i, Ω → Z_ty i} (hindep : iIndepFun Z P) (hZm : ∀ i, Measurable (Z i))
    {f : (∀ i, Z_ty i) → E} (hf_sm : StronglyMeasurable f) {p : ℝ} (hp : 1 ≤ p)
    (hf_p : Integrable (fun ω ↦ ‖f (fun i ↦ Z i ω)‖ ^ p) P) (k : Fin n) {M : ℝ}
    (hM : ∀ z : ∀ i, Z_ty i,
      ∫ ω, ‖condSliceFun f k z Z ω - ∫ ω', condSliceFun f k z Z ω' ∂P‖ ^ p ∂P ≤ M) :
    P[fun ω ↦ ‖doobMartingale P Z f (k.val + 1) ω - doobMartingale P Z f k.val ω‖ ^ p |
        prefixFiltration Z hZm k.val] ≤ᵐ[P] fun _ ↦ M := by
  have hp0 : 0 < p := by linarith
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp
  let μ : ∀ i, Measure (Z_ty i) := fun i ↦ P.map (Z i)
  let _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    isProbabilityMeasure_map_of_measurable (hZm i)
  have hmp_Φ := measurePreserving_eval_pi hindep hZm
  have hf_pi_lp : MemLp f (ENNReal.ofReal p) (Measure.pi μ) :=
    memLp_of_integrable_norm_rpow hp0 hf_sm.aestronglyMeasurable (integrable_of_mp_comp hmp_Φ
      ((continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp_stronglyMeasurable
        hf_sm).aestronglyMeasurable hf_p)
  have hf_pi : Integrable f (Measure.pi μ) := hf_pi_lp.integrable h1p
  have hint_inc := integrable_norm_doobMartingale_sub_rpow hindep hZm hf_sm hp hf_p k
  have hm := (prefixFiltration Z hZm).le k.val
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  refine ae_le_of_ae_le_trim (hm := hm) (ae_le_of_forall_setIntegral_le
    (integrable_condExp.trim hm stronglyMeasurable_condExp)
    ((integrable_const M).trim hm stronglyMeasurable_const) fun s hs _ ↦ ?_)
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hs,
    ← setIntegral_trim hm stronglyMeasurable_const hs, setIntegral_condExp hm hint_inc hs,
    setIntegral_const, smul_eq_mul, mul_comm]
  rw [prefixFiltration_apply] at hs; obtain ⟨A, hA, rfl⟩ := hs
  let s' : Set (∀ i, Z_ty i) :=
    (fun (x : ∀ i, Z_ty i) (i : {i : Fin n // i.val < k.val}) ↦ x i.1) ⁻¹' A
  have hs'_pi : MeasurableSet s' := (prefixProductMeasSpace_le k.val) s' ⟨A, hA, rfl⟩
  have hs'_upd : ∀ (x : ∀ i, Z_ty i) (y : Z_ty k), Function.update x k y ∈ s' ↔ x ∈ s' :=
    fun x y ↦ by
      change (fun i : {i : Fin n // i.val < k.val} ↦ Function.update x k y i.1) ∈ A ↔ _
      rw [show (fun i : {i : Fin n // i.val < k.val} ↦ Function.update x k y i.1) =
          fun i : {i : Fin n // i.val < k.val} ↦ x i.1 by
        ext i; exact Function.update_of_ne
          (fun h ↦ absurd (congrArg Fin.val h ▸ i.2) (lt_irrefl _)) y x]; rfl
  have hsm_norm : StronglyMeasurable
      (fun x ↦ ‖banachPrefixExp μ (k.val + 1) f x - banachPrefixExp μ k.val f x‖ ^ p) :=
    (continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp_stronglyMeasurable
      (((stronglyMeasurable_banachPrefixExp μ (k.val + 1) hf_sm).mono
        (prefixProductMeasSpace_le (k.val + 1))).sub
        ((stronglyMeasurable_banachPrefixExp μ k.val hf_sm).mono (prefixProductMeasSpace_le k.val)))
  have hreal_s : P.real ((fun ω (i : {i : Fin n // i.val < k.val}) ↦ Z i.1 ω) ⁻¹' A) =
      (Measure.pi μ).real s' := by
    change P.real ((fun ω i ↦ Z i ω) ⁻¹' s') = (Measure.pi μ).real s'
    rw [measureReal_def, measureReal_def, ← hmp_Φ.map_eq, Measure.map_apply hmp_Φ.measurable hs'_pi]
  simp_rw [doobMartingale_def, sub_sub_sub_cancel_right]
  rw [setIntegral_prefix_comp hindep hZm hA hsm_norm, hreal_s]
  have hmp_u := measurePreserving_update μ k
  have hmp_sp := measurePreserving_prefixSplice μ k.val
  have hmp_sp1 := measurePreserving_prefixSplice μ (k.val + 1)
  have hce_lp : MemLp (banachCoordExp μ k f) (ENNReal.ofReal p) (Measure.pi μ) :=
    memLp_integral_prod_of_mp hmp_u hp hf_sm hf_pi_lp
  have hΔ_p : Integrable (fun x ↦ ‖f x - banachCoordExp μ k f x‖ ^ p) (Measure.pi μ) := by
    simpa only [Pi.sub_apply, ENNReal.toReal_ofReal hp0.le] using
      (hf_pi_lp.sub hce_lp).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top
  have hH_prod_p : Integrable
      (fun q : (∀ i, Z_ty i) × (∀ i, Z_ty i) ↦
        ‖f (prefixSplice (k.val + 1) q.1 q.2) -
          banachCoordExp μ k f (prefixSplice (k.val + 1) q.1 q.2)‖ ^ p)
      ((Measure.pi μ).prod (Measure.pi μ)) := hmp_sp1.integrable_comp_of_integrable hΔ_p
  have hf_k := hmp_sp.integrable_comp_of_integrable hf_pi
  have hf_k1 := hmp_sp1.integrable_comp_of_integrable hf_pi
  have hce_k1 := hmp_sp1.integrable_comp_of_integrable (hce_lp.integrable h1p)
  have hpt_ae : ∀ᵐ x ∂Measure.pi μ,
      ‖banachPrefixExp μ (k.val + 1) f x - banachPrefixExp μ k.val f x‖ ^ p ≤
        ∫ z, ‖f (prefixSplice (k.val + 1) x z) -
          banachCoordExp μ k f (prefixSplice (k.val + 1) x z)‖ ^ p ∂Measure.pi μ := by
    filter_upwards [hf_k.prod_right_ae, hf_k1.prod_right_ae, hce_k1.prod_right_ae,
      hH_prod_p.prod_right_ae] with x hxk hxk1 hxce hxH
    have hk_eq : banachPrefixExp μ k.val f x =
        banachPrefixExp μ (k.val + 1) (banachCoordExp μ k f) x := by
      have hcomp_k : Integrable (fun q : (∀ i, Z_ty i) × Z_ty k ↦
          f (prefixSplice k.val x (Function.update q.1 k q.2))) ((Measure.pi μ).prod (μ k)) :=
        hmp_u.integrable_comp_of_integrable hxk
      dsimp only [banachPrefixExp]; simp_rw [banachCoordExp_def, update_prefixSplice_succ]
      rw [← integral_prod _ hcomp_k]
      exact (integral_mp_comp hmp_u (hf_sm.comp_measurable
        (hmp_sp.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable).symm
    rw [hk_eq, banachPrefixExp, banachPrefixExp,
      ← integral_sub (by simpa only [Function.comp_apply] using hxk1)
        (by simpa only [Function.comp_apply] using hxce)]
    have hsp_m : Measurable (fun z : ∀ i, Z_ty i ↦ prefixSplice (k.val + 1) x z) :=
      hmp_sp1.measurable.comp (measurable_const.prodMk measurable_id)
    exact norm_integral_rpow_le_integral_norm_rpow hp <| memLp_of_integrable_norm_rpow hp0
      ((hf_sm.comp_measurable hsp_m).sub
        (((hf_sm.comp_measurable (measurable_update_prod k)).integral_prod_right').comp_measurable
          hsp_m)).aestronglyMeasurable hxH
  have hlhs_int := integrable_of_mp_comp hmp_Φ hsm_norm.aestronglyMeasurable
    (by simpa [doobMartingale_def] using hint_inc)
  exact (setIntegral_mono_ae hlhs_int.integrableOn hH_prod_p.integral_prod_left.integrableOn
    hpt_ae).trans (setIntegral_slice_le hZm hf_sm hp0 k hM s' hs'_pi hs'_upd hH_prod_p)

/-- Conditional $p$-th moment bound ($p \ge 1$) for a Doob martingale increment in terms of the
supremum of slice-centered $p$-th moments over `∀ i, Z_ty i`. -/
theorem condExp_norm_doobMartingale_sub_rpow_le {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ∀ i, Ω → Z_ty i} (hindep : iIndepFun Z P) (hZm : ∀ i, Measurable (Z i))
    {f : (∀ i, Z_ty i) → E} (hf_sm : StronglyMeasurable f) {p : ℝ} (hp : 1 ≤ p)
    (hf_p : Integrable (fun ω ↦ ‖f (fun i ↦ Z i ω)‖ ^ p) P) (k : Fin n)
    (hbdd : BddAbove (Set.range fun z : ∀ i, Z_ty i ↦
      ∫ ω, ‖condSliceFun f k z Z ω - ∫ ω', condSliceFun f k z Z ω' ∂P‖ ^ p ∂P)) :
    P[fun ω ↦ ‖doobMartingale P Z f (k.val + 1) ω - doobMartingale P Z f k.val ω‖ ^ p |
        prefixFiltration Z hZm k.val] ≤ᵐ[P]
      fun _ ↦ ⨆ z : ∀ i, Z_ty i,
        ∫ ω, ‖condSliceFun f k z Z ω - ∫ ω', condSliceFun f k z Z ω' ∂P‖ ^ p ∂P :=
  condExp_norm_doobMartingale_sub_rpow_le_of_le hindep hZm hf_sm hp hf_p k fun z ↦
    le_ciSup hbdd z

end CondMomentBounds

section SumMetricHolder

section SumMetric
variable {n : ℕ} {Z_ty : Fin n → Type*} [∀ i, PseudoMetricSpace (Z_ty i)]

/-- Sum metric $d(z, z') = \sum_{i : \mathrm{Fin}\,n} d_i(z_i, z'_i)$ on a finite product of
pseudometric spaces. -/
def sumMetricDist (z z' : ∀ i, Z_ty i) : ℝ := ∑ i : Fin n, dist (z i) (z' i)

/-- Definitional unfolding of `Papers.arxiv_2512_10012.sumMetricDist`. -/
theorem sumMetricDist_def (z z' : ∀ i, Z_ty i) :
    sumMetricDist z z' = ∑ i : Fin n, dist (z i) (z' i) := by rfl

/-- Nonnegativity of `Papers.arxiv_2512_10012.sumMetricDist`. -/
theorem sumMetricDist_nonneg (z z' : ∀ i, Z_ty i) : 0 ≤ sumMetricDist z z' :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- `sumMetricDist z z = 0`. -/
@[simp]
theorem sumMetricDist_self (z : ∀ i, Z_ty i) : sumMetricDist z z = 0 := by simp [sumMetricDist_def]

/-- Updating both arguments of `sumMetricDist` at the same coordinate `k` reduces the sum metric
to `dist a b`. -/
@[simp, grind =]
theorem sumMetricDist_update_update (z : ∀ i, Z_ty i) (k : Fin n) (a b : Z_ty k) :
    sumMetricDist (Function.update z k a) (Function.update z k b) = dist a b := by
  rw [sumMetricDist_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    Function.update_self, Function.update_self]
  rw [Finset.sum_eq_zero fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
        Function.update_of_ne (Finset.ne_of_mem_erase hi), dist_self], add_zero]

end SumMetric

/-- Hölder-continuity reduction for coordinate-slice $p$-th moments ($p \ge 1$,
$\alpha \in (0, 1]$):
$\mathbb{E}[\|f_k(\mathbf{z}; \mathbf{Z}) - \mathbb{E}[f_k(\mathbf{z}; \mathbf{Z})]\|^p] \le
L^p\,\mathbb{E}[d_k(Z_k, \hat Z_k)^{\alpha p}]$. -/
theorem integral_norm_condSliceFun_sub_le_holder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Z_ty : Fin n → Type*} [∀ i, MeasurableSpace (Z_ty i)]
    [∀ i, PseudoMetricSpace (Z_ty i)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Z : ∀ i, Ω → Z_ty i} (hZm : ∀ i, Measurable (Z i))
    {f : (∀ i, Z_ty i) → E} (hf_sm : StronglyMeasurable f) (k : Fin n) (z : ∀ i, Z_ty i)
    {α L p : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hL : 0 ≤ L) (hp : 1 ≤ p)
    (hhold : ∀ z₁ z₂, ‖f z₁ - f z₂‖ ≤ L * sumMetricDist z₁ z₂ ^ α)
    (hg_p : Integrable (fun ω ↦ ‖condSliceFun f k z Z ω‖ ^ p) P)
    (hdist : Integrable (fun q : Ω × Ω ↦ dist (Z k q.1) (Z k q.2) ^ (α * p)) (P.prod P)) :
    ∫ ω, ‖condSliceFun f k z Z ω - ∫ ω', condSliceFun f k z Z ω' ∂P‖ ^ p ∂P ≤
      L ^ p * ∫ q : Ω × Ω, dist (Z k q.1) (Z k q.2) ^ (α * p) ∂(P.prod P) := by
  have hp0 : 0 < p := by linarith
  let g : Ω → E := condSliceFun f k z Z
  have hg_sm : StronglyMeasurable g := hf_sm.comp_measurable (measurable_pi_iff.mpr fun i ↦ by
    by_cases hi : i = k <;> [subst hi; simp [Function.update_of_ne hi]]; simpa using hZm i)
  have hg_lp : MemLp g (ENNReal.ofReal p) P :=
    memLp_of_integrable_norm_rpow hp0 hg_sm.aestronglyMeasurable hg_p
  have hg_int : Integrable g P :=
    hg_lp.integrable (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp)
  have hg_diff_prod_p : Integrable (fun q : Ω × Ω ↦ ‖g q.1 - g q.2‖ ^ p) (P.prod P) := by
    simpa only [Pi.sub_apply, Function.comp_apply, ENNReal.toReal_ofReal hp0.le] using
      ((hg_lp.comp_measurePreserving measurePreserving_fst).sub
        (hg_lp.comp_measurePreserving measurePreserving_snd)).integrable_norm_rpow
          (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hg_sub_p : Integrable (fun ω ↦ ‖g ω - ∫ ω', g ω' ∂P‖ ^ p) P := by
    simpa only [Pi.sub_apply, ENNReal.toReal_ofReal hp0.le] using
      (hg_lp.sub (memLp_const _)).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hstep1 : ∫ ω, ‖g ω - ∫ ω', g ω' ∂P‖ ^ p ∂P ≤
      ∫ q : Ω × Ω, ‖g q.1 - g q.2‖ ^ p ∂(P.prod P) := by
    rw [integral_prod _ hg_diff_prod_p]
    refine integral_mono_ae hg_sub_p hg_diff_prod_p.integral_prod_left ?_
    filter_upwards [hg_diff_prod_p.prod_right_ae] with ω hω_int
    rw [show g ω - ∫ ω', g ω' ∂P = ∫ ω', (g ω - g ω') ∂P by
      rw [integral_sub (integrable_const (g ω)) hg_int, integral_const, probReal_univ, one_smul]]
    exact norm_integral_rpow_le_integral_norm_rpow hp <|
      memLp_of_integrable_norm_rpow hp0 (stronglyMeasurable_const.sub hg_sm).aestronglyMeasurable
        hω_int
  rw [← integral_const_mul]
  refine hstep1.trans (integral_mono hg_diff_prod_p (hdist.const_mul (L ^ p)) fun q ↦ ?_)
  have hle : ‖g q.1 - g q.2‖ ≤ L * dist (Z k q.1) (Z k q.2) ^ α := by
    simpa [g, condSliceFun_def] using
      hhold (Function.update z k (Z k q.1)) (Function.update z k (Z k q.2))
  rcases (dist_nonneg (x := Z k q.1) (y := Z k q.2)).eq_or_lt with hd0 | _
  · rw [← hd0, Real.zero_rpow hα.1.ne', mul_zero] at hle
    rw [le_antisymm hle (norm_nonneg _), ← hd0, Real.zero_rpow hp0.ne',
      Real.zero_rpow (mul_pos hα.1 hp0).ne', mul_zero]
  · have hr := Real.rpow_le_rpow (norm_nonneg _) hle hp0.le
    rwa [Real.mul_rpow hL (Real.rpow_nonneg dist_nonneg _), ← Real.rpow_mul dist_nonneg] at hr

private lemma dist_rpow_le_two_pow_sub_one_mul {α : Type*} [SeminormedAddCommGroup α] (a b : α)
    {p : ℝ} (hp : 1 ≤ p) : dist a b ^ p ≤ (2 : ℝ) ^ (p - 1) * (‖a‖ ^ p + ‖b‖ ^ p) := by
  have hpow1 := Real.rpow_le_rpow dist_nonneg (dist_eq_norm a b ▸ norm_sub_le a b)
    (by linarith : 0 ≤ p)
  lift ‖a‖ to ℝ≥0 using norm_nonneg _ with x
  lift ‖b‖ to ℝ≥0 using norm_nonneg _ with y
  exact hpow1.trans (by exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow x y hp)

/-- Integrability of `dist (Z k q.1) (Z k q.2) ^ r` on `P.prod P` when `Z k` is a.e.-strongly
measurable in a seminormed group and `‖Z k ·‖ ^ r` is `P`-integrable (`r ≥ 0`). -/
theorem integrable_dist_rpow_of_aestronglyMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {Z_ty : Fin n → Type*}
    [∀ i, SeminormedAddCommGroup (Z_ty i)] {Z : ∀ i, Ω → Z_ty i} (k : Fin n)
    (hZkm : AEStronglyMeasurable (Z k) P) {r : ℝ} (hr : 0 ≤ r)
    (hZk_r : Integrable (fun ω ↦ ‖Z k ω‖ ^ r) P) :
    Integrable (fun q : Ω × Ω ↦ dist (Z k q.1) (Z k q.2) ^ r) (P.prod P) := by
  have h1_sm := hZkm.comp_quasiMeasurePreserving
    (measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving
  have h2_sm := hZkm.comp_quasiMeasurePreserving
    (measurePreserving_snd (μ := P) (ν := P)).quasiMeasurePreserving
  have hg_sm : AEStronglyMeasurable (fun q : Ω × Ω ↦ dist (Z k q.1) (Z k q.2) ^ r) (P.prod P) := by
    simp_rw [dist_eq_norm]
    exact (continuous_norm.rpow_const fun _ ↦ Or.inr hr).comp_aestronglyMeasurable (h1_sm.sub h2_sm)
  have h1_int := (measurePreserving_fst (μ := P) (ν := P)).integrable_comp_of_integrable hZk_r
  have h2_int := (measurePreserving_snd (μ := P) (ν := P)).integrable_comp_of_integrable hZk_r
  refine ((h1_int.add h2_int).const_mul ((2 : ℝ) ^ r)).mono' hg_sm (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg r)]
  dsimp only [Function.comp_apply, Pi.add_apply]
  rcases le_or_gt r 1 with hr1 | hr1
  · have htri : dist (Z k q.1) (Z k q.2) ≤ ‖Z k q.1‖ + ‖Z k q.2‖ := by
      rw [dist_eq_norm]; exact norm_sub_le _ _
    have hpow1 := Real.rpow_le_rpow dist_nonneg htri hr
    have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ r := Real.one_le_rpow one_le_two hr
    have hadd := Real.rpow_add_le_add_rpow (norm_nonneg (Z k q.1)) (norm_nonneg (Z k q.2)) hr hr1
    nlinarith [Real.rpow_nonneg (norm_nonneg (Z k q.1)) r,
      Real.rpow_nonneg (norm_nonneg (Z k q.2)) r]
  · have h2 := dist_rpow_le_two_pow_sub_one_mul (Z k q.1) (Z k q.2) hr1.le
    have h2le : (2 : ℝ) ^ (r - 1) ≤ (2 : ℝ) ^ r :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    nlinarith [Real.rpow_nonneg (norm_nonneg (Z k q.1)) r,
      Real.rpow_nonneg (norm_nonneg (Z k q.2)) r]

/-- Normed-space symmetric distance moment reduction ($p \ge 1$):
$\mathbb{E}_{Z_k, \hat Z_k}[\|Z_k - \hat Z_k\|^p] \le 2^p\,\mathbb{E}[\|Z_k\|^p]$. -/
theorem integral_dist_rpow_le_two_pow_mul_integral_norm_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {Z_ty : Fin n → Type*}
    [∀ i, SeminormedAddCommGroup (Z_ty i)] (Z : ∀ i, Ω → Z_ty i) (k : Fin n)
    (hZkm : AEStronglyMeasurable (Z k) P) {p : ℝ}
    (hp : 1 ≤ p) (hZk_p : Integrable (fun ω ↦ ‖Z k ω‖ ^ p) P) :
    ∫ q : Ω × Ω, dist (Z k q.1) (Z k q.2) ^ p ∂(P.prod P) ≤ 2 ^ p * ∫ ω, ‖Z k ω‖ ^ p ∂P := by
  have hg_int : Integrable (fun q : Ω × Ω ↦ dist (Z k q.1) (Z k q.2) ^ p) (P.prod P) :=
    integrable_dist_rpow_of_aestronglyMeasurable k hZkm (by linarith) hZk_p
  have h1_int := (measurePreserving_fst (μ := P) (ν := P)).integrable_comp_of_integrable hZk_p
  have h2_int := (measurePreserving_snd (μ := P) (ν := P)).integrable_comp_of_integrable hZk_p
  refine (integral_mono hg_int ((h1_int.add h2_int).const_mul ((2 : ℝ) ^ (p - 1))) fun q ↦
    dist_rpow_le_two_pow_sub_one_mul (Z k q.1) (Z k q.2) hp).trans_eq ?_
  rw [integral_const_mul, integral_add' h1_int h2_int]
  have hfst : ∫ q : Ω × Ω, (fun ω ↦ ‖Z k ω‖ ^ p) q.1 ∂P.prod P = ∫ ω, ‖Z k ω‖ ^ p ∂P :=
    integral_mp_comp (measurePreserving_fst (μ := P) (ν := P)) hZk_p.aestronglyMeasurable
  have hsnd : ∫ q : Ω × Ω, (fun ω ↦ ‖Z k ω‖ ^ p) q.2 ∂P.prod P = ∫ ω, ‖Z k ω‖ ^ p ∂P :=
    integral_mp_comp (measurePreserving_snd (μ := P) (ν := P)) hZk_p.aestronglyMeasurable
  change (2 : ℝ) ^ (p - 1) * ((∫ q : Ω × Ω, (fun ω ↦ ‖Z k ω‖ ^ p) q.1 ∂P.prod P) +
      ∫ q : Ω × Ω, (fun ω ↦ ‖Z k ω‖ ^ p) q.2 ∂P.prod P) = _
  rw [hfst, hsnd, ← two_mul, ← mul_assoc]
  calc ((2 : ℝ) ^ (p - 1) * 2) * ∫ ω, ‖Z k ω‖ ^ p ∂P
      = (2 ^ (p - 1) * (2 : ℝ) ^ (1 : ℝ)) * ∫ ω, ‖Z k ω‖ ^ p ∂P := by rw [Real.rpow_one]
    _ = 2 ^ p * ∫ ω, ‖Z k ω‖ ^ p ∂P := by rw [← Real.rpow_add two_pos]; congr 2; ring

/-- Normed-space symmetric distance moment reduction ($0 < p \le 1$):
$\mathbb{E}_{Z_k, \hat Z_k}[\|Z_k - \hat Z_k\|^p] \le 2\,\mathbb{E}[\|Z_k\|^p]$. -/
theorem integral_dist_rpow_le_two_mul_integral_norm_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {Z_ty : Fin n → Type*}
    [∀ i, SeminormedAddCommGroup (Z_ty i)] (Z : ∀ i, Ω → Z_ty i) (k : Fin n)
    (hZkm : AEStronglyMeasurable (Z k) P) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hZk_p : Integrable (fun ω ↦ ‖Z k ω‖ ^ p) P) :
    ∫ q : Ω × Ω, dist (Z k q.1) (Z k q.2) ^ p ∂(P.prod P) ≤ 2 * ∫ ω, ‖Z k ω‖ ^ p ∂P := by
  have hg_int : Integrable (fun q : Ω × Ω ↦ dist (Z k q.1) (Z k q.2) ^ p) (P.prod P) :=
    integrable_dist_rpow_of_aestronglyMeasurable k hZkm hp0.le hZk_p
  have h1_int := (measurePreserving_fst (μ := P) (ν := P)).integrable_comp_of_integrable hZk_p
  have h2_int := (measurePreserving_snd (μ := P) (ν := P)).integrable_comp_of_integrable hZk_p
  refine (integral_mono hg_int (h1_int.add h2_int) fun q ↦ ?_).trans_eq ?_
  · have htri : dist (Z k q.1) (Z k q.2) ≤ ‖Z k q.1‖ + ‖Z k q.2‖ := by
      rw [dist_eq_norm]; exact norm_sub_le _ _
    exact (Real.rpow_le_rpow dist_nonneg htri hp0.le).trans
      (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hp0.le hp1)
  · rw [integral_add' h1_int h2_int]
    have hfst : ∫ q : Ω × Ω, (fun ω ↦ ‖Z k ω‖ ^ p) q.1 ∂P.prod P = ∫ ω, ‖Z k ω‖ ^ p ∂P :=
      integral_mp_comp (measurePreserving_fst (μ := P) (ν := P)) hZk_p.aestronglyMeasurable
    have hsnd : ∫ q : Ω × Ω, (fun ω ↦ ‖Z k ω‖ ^ p) q.2 ∂P.prod P = ∫ ω, ‖Z k ω‖ ^ p ∂P :=
      integral_mp_comp (measurePreserving_snd (μ := P) (ν := P)) hZk_p.aestronglyMeasurable
    change (∫ q : Ω × Ω, (fun ω ↦ ‖Z k ω‖ ^ p) q.1 ∂P.prod P) +
        ∫ q : Ω × Ω, (fun ω ↦ ‖Z k ω‖ ^ p) q.2 ∂P.prod P = _
    rw [hfst, hsnd, ← two_mul]

/-- Unified normed-space symmetric distance moment reduction for all $p > 0$:
$\mathbb{E}_{Z_k, \hat Z_k}[\|Z_k - \hat Z_k\|^p] \le \max(2, 2^p)\,\mathbb{E}[\|Z_k\|^p]$. -/
theorem integral_dist_rpow_le_max_two_pow_mul_integral_norm_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {Z_ty : Fin n → Type*}
    [∀ i, SeminormedAddCommGroup (Z_ty i)] (Z : ∀ i, Ω → Z_ty i) (k : Fin n)
    (hZkm : AEStronglyMeasurable (Z k) P) {p : ℝ}
    (hp0 : 0 < p) (hZk_p : Integrable (fun ω ↦ ‖Z k ω‖ ^ p) P) :
    ∫ q : Ω × Ω, dist (Z k q.1) (Z k q.2) ^ p ∂(P.prod P) ≤
      max 2 ((2 : ℝ) ^ p) * ∫ ω, ‖Z k ω‖ ^ p ∂P := by
  have hnn : 0 ≤ ∫ ω, ‖Z k ω‖ ^ p ∂P := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  rcases le_total p 1 with hp1 | hp1
  · exact (integral_dist_rpow_le_two_mul_integral_norm_rpow Z k hZkm hp0 hp1 hZk_p).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
  · exact (integral_dist_rpow_le_two_pow_mul_integral_norm_rpow Z k hZkm hp1 hZk_p).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)

private lemma add_rpow_le_two_rpow_mul {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  have hm : 0 ≤ max a b := le_max_of_le_left ha
  have hle : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc (a + b) ^ r ≤ (2 * max a b) ^ r := Real.rpow_le_rpow (add_nonneg ha hb) hle hr
    _ = (2 : ℝ) ^ r * (max a b) ^ r := Real.mul_rpow zero_le_two hm
    _ ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two r)
      rcases max_choice a b with h | h <;> rw [h]
      · exact le_add_of_nonneg_right (Real.rpow_nonneg hb r)
      · exact le_add_of_nonneg_left (Real.rpow_nonneg ha r)

private lemma finset_sum_rpow_le_card_rpow_mul {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    {r : ℝ} (hr : 0 < r) :
    (∑ i : Fin n, a i) ^ r ≤ (n : ℝ) ^ r * ∑ i : Fin n, a i ^ r := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow hr.ne']
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ a hne
    have hsum_le : ∑ i : Fin n, a i ≤ (n : ℝ) * a j := by
      calc ∑ i : Fin n, a i
          ≤ ∑ _i : Fin n, a j := Finset.sum_le_sum fun i _ ↦ hj i (Finset.mem_univ i)
        _ = (n : ℝ) * a j := by simp
    have h1 := Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ ha i) hsum_le hr.le
    rw [Real.mul_rpow (Nat.cast_nonneg n) (ha j)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (ha i) r) (Finset.mem_univ j))
      (Real.rpow_nonneg (Nat.cast_nonneg n) r))

/-- Automatic $q$-th moment integrability of coordinate slices `condSliceFun f k z Z` from
$\alpha$-Hölder continuity of `f` and product distance moment integrability at coordinate `k`. -/
theorem integrable_norm_condSliceFun_rpow_of_holder {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {Z_ty : Fin n → Type*}
    [∀ i, MeasurableSpace (Z_ty i)] [∀ i, PseudoMetricSpace (Z_ty i)]
    {E : Type*} [NormedAddCommGroup E] {Z : ∀ i, Ω → Z_ty i} (hZm : ∀ i, Measurable (Z i))
    {f : (∀ i, Z_ty i) → E} (hf_sm : StronglyMeasurable f) (k : Fin n) (z : ∀ i, Z_ty i)
    {α L q : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hL : 0 ≤ L) (hq : 1 ≤ q)
    (hhold : ∀ z₁ z₂, ‖f z₁ - f z₂‖ ≤ L * sumMetricDist z₁ z₂ ^ α)
    (hdist : Integrable (fun p : Ω × Ω ↦ dist (Z k p.1) (Z k p.2) ^ (α * q)) (P.prod P)) :
    Integrable (fun ω ↦ ‖condSliceFun f k z Z ω‖ ^ q) P := by
  have hq0 : 0 < q := by linarith
  obtain ⟨ω₀, hω₀⟩ := hdist.prod_left_ae.exists
  let u : ∀ i, Z_ty i := Function.update z k (Z k ω₀)
  have hg_sm : StronglyMeasurable (condSliceFun f k z Z) :=
    hf_sm.comp_measurable (measurable_pi_iff.mpr fun i ↦ by
      by_cases hi : i = k <;> [subst hi; simp [Function.update_of_ne hi]]; simpa using hZm i)
  have hgq_sm : AEStronglyMeasurable (fun ω ↦ ‖condSliceFun f k z Z ω‖ ^ q) P :=
    ((continuous_norm.rpow_const fun _ ↦ Or.inr hq0.le).comp_stronglyMeasurable
      hg_sm).aestronglyMeasurable
  refine (((integrable_const (‖f u‖ ^ q)).add (hω₀.const_mul (L ^ q))).const_mul
    ((2 : ℝ) ^ q)).mono' hgq_sm (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
  have hdiff : ‖condSliceFun f k z Z ω - f u‖ ≤ L * dist (Z k ω) (Z k ω₀) ^ α := by
    simpa [condSliceFun_def, u] using hhold (Function.update z k (Z k ω)) u
  rcases (dist_nonneg (x := Z k ω) (y := Z k ω₀)).eq_or_lt with hd0 | hdpos
  · rw [← hd0, Real.zero_rpow hα.1.ne', mul_zero] at hdiff
    have hnorm : ‖condSliceFun f k z Z ω‖ ≤ ‖f u‖ := by
      linarith [norm_sub_norm_le (condSliceFun f k z Z ω) (f u)]
    have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ q := Real.one_le_rpow one_le_two hq0.le
    have hpow := Real.rpow_le_rpow (norm_nonneg _) hnorm hq0.le
    have hterm : 0 ≤ L ^ q * dist (Z k ω) (Z k ω₀) ^ (α * q) :=
      mul_nonneg (Real.rpow_nonneg hL q) (Real.rpow_nonneg dist_nonneg _)
    dsimp only [Pi.add_apply]
    nlinarith [Real.rpow_nonneg (norm_nonneg (f u)) q]
  · have hnorm : ‖condSliceFun f k z Z ω‖ ≤ ‖f u‖ + L * dist (Z k ω) (Z k ω₀) ^ α := by
      linarith [norm_sub_norm_le (condSliceFun f k z Z ω) (f u)]
    have hr := Real.rpow_le_rpow (norm_nonneg _) hnorm hq0.le
    have hadd := add_rpow_le_two_rpow_mul (norm_nonneg (f u))
      (mul_nonneg hL (Real.rpow_nonneg hdpos.le α)) hq0.le
    rw [Real.mul_rpow hL (Real.rpow_nonneg hdpos.le α), ← Real.rpow_mul hdpos.le] at hadd
    simpa only [Pi.add_apply] using hr.trans hadd

/-- Automatic $q$-th moment integrability of `ω ↦ f (fun i ↦ Z i ω)` from $\alpha$-Hölder
continuity of `f` and coordinatewise product distance moment integrability. -/
theorem integrable_norm_comp_rpow_of_holder {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {Z_ty : Fin n → Type*}
    [∀ i, MeasurableSpace (Z_ty i)] [∀ i, PseudoMetricSpace (Z_ty i)]
    {E : Type*} [NormedAddCommGroup E] {Z : ∀ i, Ω → Z_ty i} (hZm : ∀ i, Measurable (Z i))
    {f : (∀ i, Z_ty i) → E} (hf_sm : StronglyMeasurable f)
    {α L q : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hL : 0 ≤ L) (hq : 1 ≤ q)
    (hhold : ∀ z₁ z₂, ‖f z₁ - f z₂‖ ≤ L * sumMetricDist z₁ z₂ ^ α)
    (hdist : ∀ k : Fin n,
      Integrable (fun p : Ω × Ω ↦ dist (Z k p.1) (Z k p.2) ^ (α * q)) (P.prod P)) :
    Integrable (fun ω ↦ ‖f (fun i ↦ Z i ω)‖ ^ q) P := by
  have hq0 : 0 < q := by linarith
  have hαq : 0 < α * q := mul_pos hα.1 hq0
  obtain ⟨ω₀, hω₀⟩ := (ae_all_iff.mpr fun k : Fin n ↦ (hdist k).prod_left_ae).exists
  let z₀ : ∀ i, Z_ty i := fun i ↦ Z i ω₀
  have hfZ_sm : StronglyMeasurable (fun ω ↦ f (fun i ↦ Z i ω)) :=
    hf_sm.comp_measurable (measurable_pi_iff.mpr hZm)
  have hfZq_sm : AEStronglyMeasurable (fun ω ↦ ‖f (fun i ↦ Z i ω)‖ ^ q) P :=
    ((continuous_norm.rpow_const fun _ ↦ Or.inr hq0.le).comp_stronglyMeasurable
      hfZ_sm).aestronglyMeasurable
  have hsum_int : Integrable (fun ω ↦ ∑ k : Fin n, dist (Z k ω) (Z k ω₀) ^ (α * q)) P := by
    refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp) fun a s ha ih ↦ ?_
    simpa only [Finset.sum_insert ha, Pi.add_def] using (hω₀ a).add ih
  refine (((integrable_const (‖f z₀‖ ^ q)).add
    ((hsum_int.const_mul ((n : ℝ) ^ (α * q))).const_mul (L ^ q))).const_mul
    ((2 : ℝ) ^ q)).mono' hfZq_sm (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
  have hdiff : ‖f (fun i ↦ Z i ω) - f z₀‖ ≤ L * sumMetricDist (fun i ↦ Z i ω) z₀ ^ α :=
    hhold (fun i ↦ Z i ω) z₀
  have hnorm : ‖f (fun i ↦ Z i ω)‖ ≤ ‖f z₀‖ + L * sumMetricDist (fun i ↦ Z i ω) z₀ ^ α := by
    linarith [norm_sub_norm_le (f (fun i ↦ Z i ω)) (f z₀)]
  have hr := Real.rpow_le_rpow (norm_nonneg _) hnorm hq0.le
  have hsm_nn : 0 ≤ sumMetricDist (fun i ↦ Z i ω) z₀ := sumMetricDist_nonneg _ _
  have hadd := add_rpow_le_two_rpow_mul (norm_nonneg (f z₀))
    (mul_nonneg hL (Real.rpow_nonneg hsm_nn α)) hq0.le
  rw [Real.mul_rpow hL (Real.rpow_nonneg hsm_nn α), ← Real.rpow_mul hsm_nn] at hadd
  have hsd : sumMetricDist (fun i ↦ Z i ω) z₀ ^ (α * q) ≤
      (n : ℝ) ^ (α * q) * ∑ k : Fin n, dist (Z k ω) (Z k ω₀) ^ (α * q) := by
    rw [sumMetricDist_def]
    exact finset_sum_rpow_le_card_rpow_mul (fun k ↦ dist_nonneg) hαq
  dsimp only [Pi.add_apply]
  refine hr.trans (hadd.trans ?_)
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsd (Real.rpow_nonneg hL q)))
    (Real.rpow_nonneg zero_le_two q)

end SumMetricHolder

section Witness

/-- Joint non-vacuity witness for `martingale_doobMartingale`,
`condExp_norm_doobMartingale_sub_rpow_le`, `integral_norm_condSliceFun_sub_le_holder`, and
`integral_dist_rpow_le_two_pow_mul_integral_norm_rpow` on `Fin 2 → ℝ` with Dirac coordinates at
`1 : ℝ`, $f(z) = z_0$, $p = 2$, and $\alpha = L = 1$. -/
theorem exists_nontrivial_doobMartingale_holder_witness :
    ∃ (P : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure P) (Z : Fin 2 → (Fin 2 → ℝ) → ℝ)
      (hZm : ∀ i, Measurable (Z i)) (f : (Fin 2 → ℝ) → ℝ),
      StronglyMeasurable f ∧ Martingale (doobMartingale P Z f) (prefixFiltration Z hZm) P ∧
        (∀ k : Fin 2, P[fun ω ↦ ‖doobMartingale P Z f (k.val + 1) ω -
            doobMartingale P Z f k.val ω‖ ^ (2 : ℝ) | prefixFiltration Z hZm k.val] ≤ᵐ[P]
          fun _ ↦ ⨆ z : Fin 2 → ℝ,
            ∫ ω, ‖condSliceFun f k z Z ω - ∫ ω', condSliceFun f k z Z ω' ∂P‖ ^ (2 : ℝ) ∂P) ∧
        (∀ k : Fin 2,
          ∫ q : (Fin 2 → ℝ) × (Fin 2 → ℝ), dist (Z k q.1) (Z k q.2) ^ (2 : ℝ) ∂(P.prod P) ≤
            2 ^ (2 : ℝ) * ∫ ω, ‖Z k ω‖ ^ (2 : ℝ) ∂P) ∧
        (∫ ω, ‖f (fun i ↦ Z i ω)‖ ^ (2 : ℝ) ∂P = 1) := by
  let μ₀ : Measure ℝ := Measure.dirac (1 : ℝ)
  let P : Measure (Fin 2 → ℝ) := Measure.pi (fun _ ↦ μ₀)
  let Z : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  have hZm : ∀ i, Measurable (Z i) := fun i ↦ measurable_pi_apply i
  have hindep : iIndepFun Z P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hZm i).aemeasurable]
    simp_rw [show ∀ i : Fin 2, P.map (Z i) = μ₀ from fun i ↦
      (measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) i).map_eq]
    change Measure.map id P = P; rw [Measure.map_id]
  let f : (Fin 2 → ℝ) → ℝ := fun z ↦ z 0
  have hf_sm : StronglyMeasurable f := (continuous_apply 0).stronglyMeasurable
  have hae₀ : ∀ᵐ x : ℝ ∂μ₀, x = 1 := by
    rw [ae_iff, show {x : ℝ | ¬x = 1} = ({(1 : ℝ)} : Set ℝ)ᶜ by ext; simp,
      Measure.dirac_apply' _ (by simp)]; simp
  have hae_Z : ∀ᵐ ω ∂P, ∀ i : Fin 2, Z i ω = 1 :=
    ae_all_iff.mpr fun i ↦ (measurePreserving_eval (fun _ ↦ μ₀) i).quasiMeasurePreserving.ae hae₀
  have hZk_int : ∀ k : Fin 2, Integrable (fun ω ↦ ‖Z k ω‖ ^ (2 : ℝ)) P := fun k ↦
    (integrable_const (1 : ℝ)).congr (hae_Z.mono fun ω hω ↦ by dsimp only; rw [hω k]; norm_num)
  have hf_int : Integrable (fun ω ↦ f (fun i ↦ Z i ω)) P :=
    (integrable_const (1 : ℝ)).congr (hae_Z.mono fun ω hω ↦ by dsimp only [f, Z]; exact (hω 0).symm)
  have hslice_int : ∀ (k : Fin 2) (z : Fin 2 → ℝ),
      Integrable (fun ω ↦ ‖condSliceFun f k z Z ω‖ ^ (2 : ℝ)) P := fun k z ↦ by
    fin_cases k
    · exact (integrable_const (1 : ℝ)).congr (hae_Z.mono fun ω hω ↦ by
        dsimp only; rw [condSliceFun_def]; simp only [f]
        change 1 = ‖Function.update z 0 (Z 0 ω) 0‖ ^ (2 : ℝ)
        rw [Function.update_self, hω 0]; norm_num)
    · exact (integrable_const (‖z 0‖ ^ (2 : ℝ))).congr (ae_of_all _ fun ω ↦ by
        dsimp only; rw [condSliceFun_def]; simp only [f]; rw [Function.update_of_ne (by decide)])
  have hhold : ∀ z₁ z₂ : Fin 2 → ℝ, ‖f z₁ - f z₂‖ ≤ 1 * sumMetricDist z₁ z₂ ^ (1 : ℝ) := by
    intro z₁ z₂; rw [one_mul, Real.rpow_one, sumMetricDist_def, Fin.sum_univ_two, Real.norm_eq_abs]
    simp only [f, Real.dist_eq]; linarith [abs_nonneg (z₁ 1 - z₂ 1)]
  have hbdd : ∀ k : Fin 2, BddAbove (Set.range fun z : Fin 2 → ℝ ↦
      ∫ ω, ‖condSliceFun f k z Z ω - ∫ ω', condSliceFun f k z Z ω' ∂P‖ ^ (2 : ℝ) ∂P) := fun k ↦
    ⟨1 ^ (2 : ℝ) * ∫ q : (Fin 2 → ℝ) × (Fin 2 → ℝ),
        dist (Z k q.1) (Z k q.2) ^ ((1 : ℝ) * 2) ∂(P.prod P), by
      rintro _ ⟨z, rfl⟩
      exact integral_norm_condSliceFun_sub_le_holder hZm hf_sm k z ⟨zero_lt_one, le_rfl⟩
        zero_le_one (by norm_num) hhold (hslice_int k z) (by
          rw [one_mul]
          exact integrable_dist_rpow_of_aestronglyMeasurable k (hZm k).aestronglyMeasurable
            zero_le_two (hZk_int k))⟩
  refine ⟨P, inferInstance, Z, hZm, f, hf_sm, martingale_doobMartingale hindep hZm hf_sm hf_int,
    fun k ↦ condExp_norm_doobMartingale_sub_rpow_le hindep hZm hf_sm (by norm_num)
      (hZk_int 0) k (hbdd k),
    fun k ↦ integral_dist_rpow_le_two_pow_mul_integral_norm_rpow Z k (hZm k).aestronglyMeasurable
      (by norm_num) (hZk_int k), ?_⟩
  have hae_one : (fun ω ↦ ‖f (fun i ↦ Z i ω)‖ ^ (2 : ℝ)) =ᵐ[P] fun _ ↦ (1 : ℝ) :=
    hae_Z.mono fun ω hω ↦ by dsimp only [f, Z]; rw [show ω 0 = 1 from hω 0]; norm_num
  rw [integral_congr_ae hae_one, integral_const, probReal_univ, one_smul]

end Witness

end Papers.arxiv_2512_10012
