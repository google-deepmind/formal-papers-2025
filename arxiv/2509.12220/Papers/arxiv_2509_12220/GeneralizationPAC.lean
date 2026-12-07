module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hardeep Bassi, Yuanran Zhu, Erika Ye, Pu
   Ren, Alec Dektor, Michael W. Mahoney, Harish S. Bhat, Chao Yang, "RELift: Learned
   Coarse-to-Fine Propagators for Time-Dependent PDEs with Applications to Electron Dynamics",
   arXiv:2509.12220, https://arxiv.org/abs/2509.12220. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12220.Generalization
public import Papers.arxiv_2509_12220.NeuralLiftAndArchitectures
import TauCeti.Probability.McDiarmid.Basic

/-!
# McDiarmid Concentration and Data-Dependent PAC Generalization Bounds for RELift

Formalizes McDiarmid bounded-differences tail bounds for the uniform deviation functional,
single-coordinate $B / m$ bounded differences and lower-tail concentration of empirical Rademacher
complexity, high-probability parameter-space PAC generalization bounds on `AvgL1Grid`, and a
concrete ReLU neural-lift non-vacuity witness for `arXiv:2509.12220` (`2026-03-13` revision)
under standard Lean axioms.

## Source correspondence

- `arXiv:2509.12220` (`2026-03-13` revision): Section VI (`main.tex:1142--1150`, item 2) and
  Appendix E (`main.tex:3156--3241`, Eq. (30)).
-/

public section

namespace Papers.arxiv_2509_12220

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### McDiarmid Bounded-Differences Concentration for the Deviation Functional -/

private lemma abs_le_of_mem_Icc_zero {B x : ℝ} (hx : x ∈ Set.Icc 0 B) : |x| ≤ B :=
  (abs_of_nonneg hx.1).trans_le hx.2

private lemma abs_sub_le_of_mem_Icc_zero {B x y : ℝ}
    (hx : x ∈ Set.Icc 0 B) (hy : y ∈ Set.Icc 0 B) : |x - y| ≤ B :=
  abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private lemma genDeviation_eq_zero_of_bdd_zero {α : Type*} [MeasurableSpace α] (D : Measure α)
    {m : ℕ} {ℱ : Set (α → ℝ)} (hbdd : ∀ f ∈ ℱ, ∀ u, f u ∈ Set.Icc 0 (0 : ℝ)) (S : Fin m → α) :
    genDeviation D ℱ S = 0 := by
  rw [genDeviation_eq_sSup]
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hzero : ∀ f ∈ ℱ, f = 0 := fun f hf ↦
      funext fun u ↦ le_antisymm (hbdd f hf u).2 (hbdd f hf u).1
    have himg : ((fun f ↦ (∫ u, f u ∂D) - ProbabilityTheory.empiricalExpectation S f) '' ℱ) =
        {0} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      refine ⟨?_, fun hy ↦ let ⟨f₀, hf₀⟩ := hne; ⟨f₀, hf₀, by simp [hzero f₀ hf₀, hy]⟩⟩
      rintro ⟨f, hf, rfl⟩; simp [hzero f hf]
    rw [himg, csSup_singleton]

private lemma exp_mcdiarmid_half_eq {m : ℕ} (hm : 0 < m) {B δ : ℝ} (hB : 0 < B)
    (hδ : 0 < δ) (hδ2 : δ ≤ 2) :
    Real.exp (-2 * (m : ℝ) * (B * √(Real.log (2 / δ) / (2 * (m : ℝ)))) ^ 2 / B ^ 2) = δ / 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hB_ne : B ≠ 0 := hB.ne'
  have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ2)
  have harg : -2 * (m : ℝ) * (B * √(Real.log (2 / δ) / (2 * (m : ℝ)))) ^ 2 / B ^ 2 =
      -Real.log (2 / δ) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn (by positivity))]; field_simp
  rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ)]; field_simp

private lemma measureReal_compl_ge_one_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A E : Set Ω} (huniv : Set.univ ⊆ A ∪ E) {η : ℝ}
    (hE : μ.real E ≤ η) : 1 - η ≤ μ.real A := by
  have hun : 1 ≤ μ.real A + μ.real E :=
    (probReal_univ (μ := μ)).symm.le.trans
      ((measureReal_mono huniv).trans (measureReal_union_le A E))
  linarith

/-- One-sided McDiarmid tail bound for `genDeviation D ℱ` above its expectation (`0 < B`). -/
theorem measureReal_genDeviation_sub_mean_ge_le {α : Type*} [MeasurableSpace α] (D : Measure α)
    [IsProbabilityMeasure D] {m : ℕ} (hm : 0 < m) {ℱ : Set (α → ℝ)}
    (hsep : ProbabilityTheory.HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B : ℝ} (hB : 0 < B) (hbdd : ∀ f ∈ ℱ, ∀ u, f u ∈ Set.Icc 0 B) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin m ↦ D).real
        {S : Fin m → α | t ≤ genDeviation D ℱ S -
          ∫ S', genDeviation D ℱ S' ∂Measure.pi (fun _ : Fin m ↦ D)} ≤
      Real.exp (-2 * (m : ℝ) * t ^ 2 / B ^ 2) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rw [ProbabilityTheory.hasCountablePointwiseDense_def] at hsep
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  have heq := genDeviation_eq_empiricalSupExcess_dense (m := m) D hsub hmeas hbdd hlim
  have hm_neg : ∀ g ∈ (-·) '' ℱ₀, Measurable g := by
    rintro _ ⟨f, hf, rfl⟩; exact (hmeas f (hsub hf)).neg
  have hint_neg : ∀ g ∈ (-·) '' ℱ₀, Integrable g D := by
    rintro _ ⟨f, hf, rfl⟩
    refine Integrable.of_bound (hmeas f (hsub hf)).neg.aestronglyMeasurable B
      (ae_of_all D fun u ↦ ?_)
    dsimp only; rw [Pi.neg_apply, Real.norm_eq_abs, abs_neg]
    exact abs_le_of_mem_Icc_zero (hbdd f (hsub hf) u)
  have hosc_neg : ∀ g ∈ (-·) '' ℱ₀, ∀ a b : α, |g a - g b| ≤ B := by
    rintro _ ⟨f, hf, rfl⟩ a b; dsimp only
    rw [Pi.neg_apply, Pi.neg_apply, show -f a - -f b = -(f a - f b) by ring, abs_neg]
    exact abs_sub_le_of_mem_Icc_zero (hbdd f (hsub hf) a) (hbdd f (hsub hf) b)
  simp_rw [heq]
  simpa [Fintype.card_fin] using
    ProbabilityTheory.measureReal_empiricalSupExcess_sub_ge_le_of_osc (κ := Fin m) D
      (hcnt.image _) hm_neg hint_neg hB hosc_neg ht

/-- High-probability McDiarmid bound for `genDeviation` around its expectation at level `δ / 2`. -/
theorem measureReal_genDeviation_le_mean_add_ge_half {α : Type*} [MeasurableSpace α]
    (D : Measure α) [IsProbabilityMeasure D] {m : ℕ} (hm : 0 < m) {ℱ : Set (α → ℝ)}
    (hsep : ProbabilityTheory.HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ u, f u ∈ Set.Icc 0 B)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ / 2 ≤ (Measure.pi fun _ : Fin m ↦ D).real
      {S : Fin m → α | genDeviation D ℱ S ≤
        (∫ S', genDeviation D ℱ S' ∂Measure.pi (fun _ : Fin m ↦ D)) +
          B * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have h0 := genDeviation_eq_zero_of_bdd_zero (m := m) D hbdd
    have huniv : {S : Fin m → α | genDeviation D ℱ S ≤
        (∫ S', genDeviation D ℱ S' ∂Measure.pi (fun _ : Fin m ↦ D)) +
          0 * √(Real.log (2 / δ) / (2 * (m : ℝ)))} = Set.univ := by ext S; simp [h0]
    rw [huniv, probReal_univ]; linarith
  · let t : ℝ := B * √(Real.log (2 / δ) / (2 * (m : ℝ)))
    have ht : 0 ≤ t := mul_nonneg hB_pos.le (Real.sqrt_nonneg _)
    refine measureReal_compl_ge_one_sub (fun S _ ↦ ?_)
      ((measureReal_genDeviation_sub_mean_ge_le D hm hsep hmeas hB_pos hbdd ht).trans_eq
        (exp_mcdiarmid_half_eq hm hB_pos hδ (by linarith)))
    rcases le_total (genDeviation D ℱ S)
      ((∫ S', genDeviation D ℱ S' ∂Measure.pi (fun _ : Fin m ↦ D)) + t) with hle | hge
    · exact Or.inl hle
    · exact Or.inr (by simp only [Set.mem_ofPred_eq]; linarith)

/-- High-probability McDiarmid bound for `genDeviation` around its expectation at level `1 - δ`. -/
theorem measureReal_genDeviation_le_mean_add_ge {α : Type*} [MeasurableSpace α]
    (D : Measure α) [IsProbabilityMeasure D] {m : ℕ} (hm : 0 < m) {ℱ : Set (α → ℝ)}
    (hsep : ProbabilityTheory.HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ u, f u ∈ Set.Icc 0 B)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real
      {S : Fin m → α | genDeviation D ℱ S ≤
        (∫ S', genDeviation D ℱ S' ∂Measure.pi (fun _ : Fin m ↦ D)) +
          B * √(Real.log (2 / δ) / (2 * (m : ℝ)))} :=
  (by linarith : 1 - δ ≤ 1 - δ / 2).trans
    (measureReal_genDeviation_le_mean_add_ge_half D hm hsep hmeas hB hbdd hδ hδ1)

/-- Combined symmetrization and McDiarmid bound for `genDeviation` at failure level `δ / 2`. -/
theorem measureReal_genDeviation_le_two_mul_popRad_add_ge_half {α : Type*} [MeasurableSpace α]
    (D : Measure α) [IsProbabilityMeasure D] {m : ℕ} (hm : 0 < m) {ℱ : Set (α → ℝ)}
    (hsep : ProbabilityTheory.HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ u, f u ∈ Set.Icc 0 B)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ / 2 ≤ (Measure.pi fun _ : Fin m ↦ D).real
      {S : Fin m → α | genDeviation D ℱ S ≤
        2 * ProbabilityTheory.populationRademacherComplexity (Fin m) D ℱ +
          B * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have hsym := integral_genDeviation_le_two_mul_popRad D hm hsep hmeas hB hbdd
  refine (measureReal_genDeviation_le_mean_add_ge_half D hm hsep hmeas hB hbdd hδ hδ1).trans
    (measureReal_mono fun S hS ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hS ⊢; linarith

/-- Combined symmetrization and McDiarmid bound for `genDeviation` at confidence `1 - δ`. -/
theorem measureReal_genDeviation_le_two_mul_popRad_add_ge {α : Type*} [MeasurableSpace α]
    (D : Measure α) [IsProbabilityMeasure D] {m : ℕ} (hm : 0 < m) {ℱ : Set (α → ℝ)}
    (hsep : ProbabilityTheory.HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ u, f u ∈ Set.Icc 0 B)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real
      {S : Fin m → α | genDeviation D ℱ S ≤
        2 * ProbabilityTheory.populationRademacherComplexity (Fin m) D ℱ +
          B * √(Real.log (2 / δ) / (2 * (m : ℝ)))} :=
  (by linarith : 1 - δ ≤ 1 - δ / 2).trans
    (measureReal_genDeviation_le_two_mul_popRad_add_ge_half D hm hsep hmeas hB hbdd hδ hδ1)

/-! ### Empirical Rademacher Bounded Differences and Data-Dependent PAC Bound -/

private lemma abs_csSup_image_sub_le {ι : Type*} {A : Set ι} {u v : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hu : BddAbove (u '' A)) (hv : BddAbove (v '' A)) (hdiff : ∀ f ∈ A, |u f - v f| ≤ c) :
    |sSup (u '' A) - sSup (v '' A)| ≤ c := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simpa using hc
  · refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr (csSup_le (hne.image u) ?_),
      sub_le_iff_le_add.mpr (csSup_le (hne.image v) ?_)⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact (by linarith [(abs_sub_le_iff.mp (hdiff f hf)).1] : u f ≤ c + v f).trans
        (add_le_add_right (le_csSup hv ⟨f, hf, rfl⟩) c)
    · rintro _ ⟨f, hf, rfl⟩
      exact (by linarith [(abs_sub_le_iff.mp (hdiff f hf)).2] : v f ≤ c + u f).trans
        (add_le_add_right (le_csSup hu ⟨f, hf, rfl⟩) c)

/-- Single-coordinate `B / m` bounded-differences stability of `empiricalRademacherComplexity`
for `[0, B]`-valued classes (`0 ≤ B`). -/
theorem abs_empiricalRademacherComplexity_sub_le {α : Type*} {m : ℕ} {ℱ : Set (α → ℝ)} {B : ℝ}
    (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ u, f u ∈ Set.Icc 0 B) (i : Fin m) {S S' : Fin m → α}
    (hSS' : ∀ l, l ≠ i → S l = S' l) :
    |ProbabilityTheory.empiricalRademacherComplexity ℱ S -
        ProbabilityTheory.empiricalRademacherComplexity ℱ S'| ≤ B / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr i.pos
  let _ : DecidableEq (Fin m) := Classical.decEq (Fin m)
  have hS := ProbabilityTheory.empiricalRademacherComplexity_def ℱ S
  have hS' := ProbabilityTheory.empiricalRademacherComplexity_def ℱ S'
  dsimp only at hS hS'; rw [hS, hS', Fintype.card_fin]
  let rad (x : Fin m → α) (ε : Fin m → ℤˣ) (f : α → ℝ) : ℝ :=
    (m : ℝ)⁻¹ * ∑ j : Fin m, ((ε j : ℤ) : ℝ) * f (x j)
  have hrad_bdd (x : Fin m → α) (ε : Fin m → ℤˣ) : BddAbove (rad x ε '' ℱ) := by
    refine ⟨B, ?_⟩; rintro _ ⟨f, hf, rfl⟩
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (inv_nonneg.mpr hm_pos.le)).trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ ↦ B) fun j _ ↦ ?_)
      (inv_nonneg.mpr hm_pos.le)).trans_eq (by simp [hm_pos.ne'])
    rcases Int.units_eq_one_or (ε j) with hε | hε <;>
      simp [hε, abs_le_of_mem_Icc_zero (hbdd f hf (x j))]
  have hpt (ε : Fin m → ℤˣ) : |sSup (rad S ε '' ℱ) - sSup (rad S' ε '' ℱ)| ≤ B / (m : ℝ) := by
    refine abs_csSup_image_sub_le (div_nonneg hB hm_pos.le) (hrad_bdd S ε) (hrad_bdd S' ε)
      fun f hf ↦ ?_
    have hdiff : rad S ε f - rad S' ε f =
        (m : ℝ)⁻¹ * (((ε i : ℤ) : ℝ) * (f (S i) - f (S' i))) := by
      dsimp only [rad]; rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · ring
      · intro l _ hli; rw [hSS' l hli, sub_self]
      · simp
    have hεi : |((ε i : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (ε i) with hε | hε <;> simp [hε]
    rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le), hεi, one_mul,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_sub_le_of_mem_Icc_zero (hbdd f hf (S i)) (hbdd f hf (S' i)))
      (inv_nonneg.mpr hm_pos.le)
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, ← sub_div,
    ← Finset.sum_sub_distrib]
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin m → ℤˣ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [abs_div, abs_of_nonneg hcard_pos.le, div_le_iff₀ hcard_pos]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ hpt x)).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm])

/-- Product Borel measurability of `empiricalRademacherComplexity ℱ` for separable classes. -/
theorem measurable_empiricalRademacherComplexity_of_pointwiseDense {α : Type*}
    [MeasurableSpace α] {m : ℕ} {ℱ : Set (α → ℝ)}
    (hsep : ProbabilityTheory.HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ u, f u ∈ Set.Icc 0 B) :
    Measurable (ProbabilityTheory.empiricalRademacherComplexity ℱ : (Fin m → α) → ℝ) := by
  rw [ProbabilityTheory.hasCountablePointwiseDense_def] at hsep
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  rw [funext (ProbabilityTheory.empiricalRademacherComplexity_eq_of_pointwiseDense (κ := Fin m)
    hsub (fun f hf u ↦ abs_le_of_mem_Icc_zero (hbdd f hf u)) hlim)]
  exact ProbabilityTheory.measurable_empiricalRademacherComplexity hcnt
    (fun f hf ↦ hmeas f (hsub hf))

/-- Lower-tail McDiarmid concentration of `empiricalRademacherComplexity ℱ` (`0 < B`). -/
theorem measureReal_popRad_sub_empRad_ge_le {α : Type*} [MeasurableSpace α] (D : Measure α)
    [IsProbabilityMeasure D] {m : ℕ} (hm : 0 < m) {ℱ : Set (α → ℝ)}
    (hsep : ProbabilityTheory.HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B : ℝ} (hB : 0 < B) (hbdd : ∀ f ∈ ℱ, ∀ u, f u ∈ Set.Icc 0 B) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin m ↦ D).real
        {S : Fin m → α | t ≤ ProbabilityTheory.populationRademacherComplexity (Fin m) D ℱ -
          ProbabilityTheory.empiricalRademacherComplexity ℱ S} ≤
      Real.exp (-2 * (m : ℝ) * t ^ 2 / B ^ 2) := by
  rw [ProbabilityTheory.hasCountablePointwiseDense_def] at hsep
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  have hbdd_abs : ∀ f ∈ ℱ, ∀ u, |f u| ≤ B := fun f hf u ↦ abs_le_of_mem_Icc_zero (hbdd f hf u)
  have heq_emp :=
    ProbabilityTheory.empiricalRademacherComplexity_eq_of_pointwiseDense (κ := Fin m) hsub
      hbdd_abs hlim
  have heq_pop :=
    ProbabilityTheory.populationRademacherComplexity_eq_of_pointwiseDense D (Fin m) hsub
      hbdd_abs hlim
  let g : (Fin m → α) → ℝ := fun S ↦ -ProbabilityTheory.empiricalRademacherComplexity ℱ₀ S
  have hg_meas : Measurable g :=
    (ProbabilityTheory.measurable_empiricalRademacherComplexity hcnt
      (fun f hf ↦ hmeas f (hsub hf))).neg
  have hsubG :=
    TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences (fun _ : Fin m ↦ D) g hg_meas
      (fun _ : Fin m ↦ B / (m : ℝ)) fun i S S' hSS' ↦ by
      dsimp only [g]
      rw [show -ProbabilityTheory.empiricalRademacherComplexity ℱ₀ S -
          -ProbabilityTheory.empiricalRademacherComplexity ℱ₀ S' =
        -(ProbabilityTheory.empiricalRademacherComplexity ℱ₀ S -
          ProbabilityTheory.empiricalRademacherComplexity ℱ₀ S') by ring, abs_neg]
      exact abs_empiricalRademacherComplexity_sub_le hB.le (fun f hf ↦ hbdd f (hsub hf)) i hSS'
  have hint_g : ∫ S', g S' ∂Measure.pi (fun _ : Fin m ↦ D) =
      -ProbabilityTheory.populationRademacherComplexity (Fin m) D ℱ₀ := by
    dsimp only [g]; rw [integral_neg, ProbabilityTheory.populationRademacherComplexity_def]
  have hset : {S : Fin m → α |
      t ≤ ProbabilityTheory.populationRademacherComplexity (Fin m) D ℱ -
        ProbabilityTheory.empiricalRademacherComplexity ℱ S} =
      {S : Fin m → α | t ≤ g S - ∫ S', g S' ∂Measure.pi (fun _ : Fin m ↦ D)} := by
    ext S; simp only [Set.mem_ofPred_eq, heq_pop, heq_emp S, hint_g, g]
    constructor <;> intro h <;> linarith
  have hexp_eq : -t ^ 2 / (2 * ((∑ _ : Fin m, (B / (m : ℝ)).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ)) =
      -2 * (m : ℝ) * t ^ 2 / B ^ 2 := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hB_ne : B ≠ 0 := hB.ne'
    rw [TauCeti.Probability.coe_sum_toNNReal_sq_div_four
      (fun _ ↦ div_nonneg hB.le (Nat.cast_nonneg m)),
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp
  rw [hset]; exact (hsubG.measure_ge_le ht).trans_eq (congrArg Real.exp hexp_eq)

/-- High-probability bound on `populationRademacherComplexity - empiricalRademacherComplexity`
at failure level `δ / 2`. -/
theorem measureReal_popRad_sub_empRad_le_ge_half {α : Type*} [MeasurableSpace α] (D : Measure α)
    [IsProbabilityMeasure D] {m : ℕ} (hm : 0 < m) {ℱ : Set (α → ℝ)}
    (hsep : ProbabilityTheory.HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ u, f u ∈ Set.Icc 0 B)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ / 2 ≤ (Measure.pi fun _ : Fin m ↦ D).real
      {S : Fin m → α | ProbabilityTheory.populationRademacherComplexity (Fin m) D ℱ -
        ProbabilityTheory.empiricalRademacherComplexity ℱ S ≤
          B * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have hemp0 : ∀ S : Fin m → α, ProbabilityTheory.empiricalRademacherComplexity ℱ S = 0 := by
      intro S
      have h0 : ∀ f ∈ ℱ, ∀ i : Fin m, |f (S i)| ≤ 0 := fun f hf i ↦
        abs_le_of_mem_Icc_zero (hbdd f hf (S i))
      exact le_antisymm
        ((ProbabilityTheory.empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity
          ⟨0, h0⟩).trans (ProbabilityTheory.absEmpiricalRademacherComplexity_le_of_bdd le_rfl h0))
        (ProbabilityTheory.empiricalRademacherComplexity_nonneg ⟨0, h0⟩)
    have hpop0 : ProbabilityTheory.populationRademacherComplexity (Fin m) D ℱ = 0 := by
      simp [ProbabilityTheory.populationRademacherComplexity_def, hemp0]
    have huniv : {S : Fin m → α | ProbabilityTheory.populationRademacherComplexity (Fin m) D ℱ -
        ProbabilityTheory.empiricalRademacherComplexity ℱ S ≤
          0 * √(Real.log (2 / δ) / (2 * (m : ℝ)))} = Set.univ := by ext S; simp [hemp0 S, hpop0]
    rw [huniv, probReal_univ]; linarith
  · let t : ℝ := B * √(Real.log (2 / δ) / (2 * (m : ℝ)))
    have ht : 0 ≤ t := mul_nonneg hB_pos.le (Real.sqrt_nonneg _)
    refine measureReal_compl_ge_one_sub (fun S _ ↦ ?_)
      ((measureReal_popRad_sub_empRad_ge_le D hm hsep hmeas hB_pos hbdd ht).trans_eq
        (exp_mcdiarmid_half_eq hm hB_pos hδ (by linarith)))
    exact (le_total (ProbabilityTheory.populationRademacherComplexity (Fin m) D ℱ -
      ProbabilityTheory.empiricalRademacherComplexity ℱ S) t).elim Or.inl Or.inr

private lemma measureReal_inter_subset_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E₁ E₂ G : Set Ω} (hE₁ : MeasurableSet E₁)
    (hE₂ : MeasurableSet E₂) (hsub : E₁ ∩ E₂ ⊆ G) {δ₁ δ₂ : ℝ}
    (h₁ : 1 - δ₁ ≤ μ.real E₁) (h₂ : 1 - δ₂ ≤ μ.real E₂) : 1 - (δ₁ + δ₂) ≤ μ.real G := by
  have hsum₁ : μ.real E₁ + μ.real E₁ᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hE₁.compl, Set.union_compl_self, probReal_univ]
  have hsum₂ : μ.real E₂ + μ.real E₂ᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hE₂.compl, Set.union_compl_self, probReal_univ]
  have huniv : Set.univ ⊆ G ∪ (E₁ᶜ ∪ E₂ᶜ) := fun ω _ ↦ by
    by_cases hω₁ : ω ∈ E₁
    · by_cases hω₂ : ω ∈ E₂
      · exact Or.inl (hsub ⟨hω₁, hω₂⟩)
      · exact Or.inr (Or.inr hω₂)
    · exact Or.inr (Or.inl hω₁)
  refine measureReal_compl_ge_one_sub huniv ?_
  exact (measureReal_union_le E₁ᶜ E₂ᶜ).trans (by linarith)

/-- Data-dependent uniform PAC bound for `genDeviation D ℱ` at confidence level `1 - δ`. -/
theorem measureReal_genDeviation_le_two_mul_empRad_add_ge {α : Type*} [MeasurableSpace α]
    (D : Measure α) [IsProbabilityMeasure D] {m : ℕ} (hm : 0 < m) {ℱ : Set (α → ℝ)}
    (hsep : ProbabilityTheory.HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ u, f u ∈ Set.Icc 0 B)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real
      {S : Fin m → α | genDeviation D ℱ S ≤
        2 * ProbabilityTheory.empiricalRademacherComplexity ℱ S +
          3 * B * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  let r : ℝ := B * √(Real.log (2 / δ) / (2 * (m : ℝ)))
  have hE₁ : MeasurableSet {S : Fin m → α | genDeviation D ℱ S ≤
      2 * ProbabilityTheory.populationRademacherComplexity (Fin m) D ℱ + r} :=
    measurableSet_le (measurable_genDeviation D hsep hmeas hbdd) measurable_const
  have hE₂ : MeasurableSet {S : Fin m → α |
      ProbabilityTheory.populationRademacherComplexity (Fin m) D ℱ -
        ProbabilityTheory.empiricalRademacherComplexity ℱ S ≤ r} :=
    measurableSet_le (measurable_const.sub
      (measurable_empiricalRademacherComplexity_of_pointwiseDense hsep hmeas hbdd))
      measurable_const
  have hbound := measureReal_inter_subset_ge hE₁ hE₂
    (G := {S : Fin m → α | genDeviation D ℱ S ≤
      2 * ProbabilityTheory.empiricalRademacherComplexity ℱ S + 3 * r})
    (fun S ⟨hS₁, hS₂⟩ ↦ by simp only [Set.mem_ofPred_eq] at hS₁ hS₂ ⊢; linarith)
    (measureReal_genDeviation_le_two_mul_popRad_add_ge_half D hm hsep hmeas hB hbdd hδ hδ1)
    (measureReal_popRad_sub_empRad_le_ge_half D hm hsep hmeas hB hbdd hδ hδ1)
  simpa only [add_halves, mul_assoc] using hbound

/-- Empirical Rademacher PAC generalization bound for `[0, B]`-valued separable classes. -/
theorem measureReal_forall_integral_le_empExp_add_two_mul_empRad_ge {α : Type*}
    [MeasurableSpace α] (D : Measure α) [IsProbabilityMeasure D] {m : ℕ} (hm : 0 < m)
    {ℱ : Set (α → ℝ)} (hsep : ProbabilityTheory.HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ f ∈ ℱ, ∀ u, f u ∈ Set.Icc 0 B) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real
      {S : Fin m → α | ∀ f ∈ ℱ, ∫ u, f u ∂D ≤ ProbabilityTheory.empiricalExpectation S f +
        2 * ProbabilityTheory.empiricalRademacherComplexity ℱ S +
        3 * B * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  refine (measureReal_genDeviation_le_two_mul_empRad_add_ge D hm hsep hmeas hB hbdd hδ hδ1).trans
    (measureReal_mono fun S hS f hf ↦ ?_)
  have hle := sub_le_genDeviation D hbdd hf S
  simp only [Set.mem_ofPred_eq] at hS; linarith

/-- Almost-everywhere `[0, B]` empirical Rademacher PAC generalization bound. -/
theorem measureReal_forall_integral_le_empExp_add_two_mul_empRad_ge_ae {α : Type*}
    [MeasurableSpace α] (D : Measure α) [IsProbabilityMeasure D] {m : ℕ} (hm : 0 < m)
    {ℱ : Set (α → ℝ)} (hsep : ProbabilityTheory.HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ f ∈ ℱ, ∀ᵐ u ∂D, f u ∈ Set.Icc 0 B) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real
      {S : Fin m → α | ∀ f ∈ ℱ, ∫ u, f u ∂D ≤ ProbabilityTheory.empiricalExpectation S f +
        2 * ProbabilityTheory.empiricalRademacherComplexity ℱ S +
        3 * B * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  rw [ProbabilityTheory.hasCountablePointwiseDense_def] at hsep
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  let Ω : Set α := {u : α | ∀ g ∈ ℱ₀, g u ∈ Set.Icc 0 B}
  have hΩ_meas : MeasurableSet Ω := (show Ω = ⋂ g ∈ ℱ₀, g ⁻¹' Set.Icc 0 B by ext; simp [Ω]) ▸
    MeasurableSet.biInter hcnt fun g hg ↦ (hmeas g (hsub hg)) measurableSet_Icc
  have hΩ_ae : ∀ᵐ u ∂D, u ∈ Ω := (ae_ball_iff hcnt).mpr fun g hg ↦ hbdd g (hsub hg)
  have hℱ_Ω : ∀ f ∈ ℱ, ∀ u ∈ Ω, f u ∈ Set.Icc 0 B := fun f hf u hu ↦ by
    obtain ⟨u_seq, hseq, htend⟩ := hlim f hf
    exact isClosed_Icc.mem_of_tendsto (htend u) (Eventually.of_forall fun k ↦ hu (u_seq k) (hseq k))
  let ℱ' : Set (α → ℝ) := (fun f ↦ Ω.indicator f) '' ℱ
  have hsep' : ProbabilityTheory.HasCountablePointwiseDense ℱ' := by
    rw [ProbabilityTheory.hasCountablePointwiseDense_def]
    refine ⟨(fun f ↦ Ω.indicator f) '' ℱ₀, Set.image_mono hsub, hcnt.image _, ?_⟩
    rintro _ ⟨f, hf, rfl⟩; obtain ⟨u_seq, hseq, htend⟩ := hlim f hf
    refine ⟨fun k ↦ Ω.indicator (u_seq k), fun k ↦ mem_image_of_mem _ (hseq k), fun u ↦ ?_⟩
    by_cases hu : u ∈ Ω <;> simp [hu, htend u]
  have hmeas' : ∀ g ∈ ℱ', Measurable g := by
    rintro _ ⟨f, hf, rfl⟩; exact (hmeas f hf).indicator hΩ_meas
  have hbdd' : ∀ g ∈ ℱ', ∀ u : α, g u ∈ Set.Icc 0 B := by
    rintro _ ⟨f, hf, rfl⟩ u; dsimp only
    by_cases hu : u ∈ Ω
    · rw [Set.indicator_of_mem hu]; exact hℱ_Ω f hf u hu
    · rw [Set.indicator_of_notMem hu]; exact ⟨le_rfl, hB⟩
  let E_dev : Set (Fin m → α) := {S | genDeviation D ℱ' S ≤
    2 * ProbabilityTheory.empiricalRademacherComplexity ℱ' S +
      3 * B * √(Real.log (2 / δ) / (2 * (m : ℝ)))}
  have hE_dev_meas : MeasurableSet E_dev :=
    measurableSet_le (measurable_genDeviation D hsep' hmeas' hbdd') ((measurable_const.mul
      (measurable_empiricalRademacherComplexity_of_pointwiseDense hsep' hmeas' hbdd')).add
      measurable_const)
  let Ω_pi : Set (Fin m → α) := {S | ∀ i : Fin m, S i ∈ Ω}
  have hΩ_pi_meas : MeasurableSet Ω_pi :=
    (show Ω_pi = ⋂ i : Fin m, (fun S : Fin m → α ↦ S i) ⁻¹' Ω by ext; simp [Ω_pi]) ▸
      MeasurableSet.iInter fun i ↦ hΩ_meas.preimage (measurable_pi_apply i)
  have hΩ_pi_ae : ∀ᵐ S ∂Measure.pi (fun _ : Fin m ↦ D), S ∈ Ω_pi :=
    ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : Fin m ↦ D) i).map_eq.symm ▸ hΩ_ae)
  have hΩ_pi_prob : 1 - (0 : ℝ) ≤ (Measure.pi fun _ : Fin m ↦ D).real Ω_pi := by
    rw [sub_zero, measureReal_def, (mem_ae_iff_prob_eq_one hΩ_pi_meas).mp hΩ_pi_ae,
      ENNReal.toReal_one]
  have hmain := measureReal_inter_subset_ge hE_dev_meas hΩ_pi_meas
    (G := {S : Fin m → α | ∀ f ∈ ℱ, ∫ u, f u ∂D ≤ ProbabilityTheory.empiricalExpectation S f +
      2 * ProbabilityTheory.empiricalRademacherComplexity ℱ S +
      3 * B * √(Real.log (2 / δ) / (2 * (m : ℝ)))})
    (fun S ⟨hS_dev, hS_Ω⟩ f hf ↦ by
      have hint_eq : ∫ u, Ω.indicator f u ∂D = ∫ u, f u ∂D :=
        integral_congr_ae (hΩ_ae.mono fun u hu ↦ Set.indicator_of_mem hu f)
      have hemp_eq : ProbabilityTheory.empiricalExpectation S (Ω.indicator f) =
          ProbabilityTheory.empiricalExpectation S f := by
        simp_rw [ProbabilityTheory.empiricalExpectation_def]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ Set.indicator_of_mem (hS_Ω i) f
      have hrad_eq : ProbabilityTheory.empiricalRademacherComplexity ℱ' S =
          ProbabilityTheory.empiricalRademacherComplexity ℱ S := by
        rw [ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity,
          ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity, Set.image_image]
        congr 1; refine Set.image_congr fun h _ ↦ funext fun i ↦ Set.indicator_of_mem (hS_Ω i) h
      have hsub_ind := sub_le_genDeviation D hbdd' ⟨f, hf, rfl⟩ S
      simp only [Set.mem_ofPred_eq, E_dev] at hS_dev; linarith)
    (measureReal_genDeviation_le_two_mul_empRad_add_ge D hm hsep' hmeas' hB hbdd' hδ hδ1)
    hΩ_pi_prob
  simpa only [add_zero] using hmain

/-! ### Concrete RELift Parameter-Space Generalization Theorem and Neural Lift Witness -/

/-- Second-countable parameter continuity on `Θ_set` implies countable pointwise separability of
`reliftLossClass`. -/
theorem hasCountablePointwiseDense_reliftLossClass {Θ U_f U_c : Type*}
    [TopologicalSpace Θ] [SecondCountableTopology Θ] [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (P_c : U_c → U_c) (P : U_f → U_c) (N : Θ → U_c → U_f)
    (Θ_set : Set Θ) (hcont : ∀ w : U_c, ContinuousOn (fun θ ↦ N θ w) Θ_set) :
    ProbabilityTheory.HasCountablePointwiseDense (reliftLossClass P_f P_c P N Θ_set) := by
  let Φ : ↥Θ_set → U_f → ℝ := fun θ ↦ oneStepLoss P_f (N θ.1) P_c P
  have hΦ_cont : ∀ u : U_f, Continuous (fun θ : ↥Θ_set ↦ Φ θ u) := fun u ↦
    (continuous_const.sub (continuousOn_iff_continuous_domRestrict.mp (hcont (P_c (P u))))).norm
  have himg : Φ '' (Set.univ : Set ↥Θ_set) = reliftLossClass P_f P_c P N Θ_set := by
    ext f; simp [mem_reliftLossClass_iff, Φ]
  rw [← himg]
  exact ProbabilityTheory.hasCountablePointwiseDense_image_of_continuous Set.univ Φ hΦ_cont

/-- One-step statistical generalization bound for RELift on `AvgL1Grid N_f` and `AvgL1Grid N_c`
over a second-countable parameter space `Θ` under `D`-a.e. bounded per-step loss. -/
theorem relift_one_step_generalization_bound {N_f N_c : ℕ} [Fact (0 < N_f)] [Fact (0 < N_c)]
    {Θ : Type*} [TopologicalSpace Θ] [SecondCountableTopology Θ] (Θ_set : Set Θ)
    (D : Measure (AvgL1Grid N_f)) [IsProbabilityMeasure D]
    {P_f : AvgL1Grid N_f → AvgL1Grid N_f} {P_c : AvgL1Grid N_c → AvgL1Grid N_c}
    {P : AvgL1Grid N_f → AvgL1Grid N_c} {N : Θ → AvgL1Grid N_c → AvgL1Grid N_f}
    (hPf : Measurable P_f) (hPc : Measurable P_c) (hP : Measurable P)
    (hN_meas : ∀ θ ∈ Θ_set, Measurable (N θ))
    (hcont : ∀ w : AvgL1Grid N_c, ContinuousOn (fun θ ↦ N θ w) Θ_set)
    {m : ℕ} (hm : 0 < m) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ θ ∈ Θ_set, ∀ᵐ u ∂D, oneStepLoss P_f (N θ) P_c P u ≤ B)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real
      {S : Fin m → AvgL1Grid N_f | ∀ θ ∈ Θ_set, populationRisk D P_f (N θ) P_c P ≤
        empiricalRisk P_f (N θ) P_c P S +
          2 * ProbabilityTheory.empiricalRademacherComplexity
            (reliftLossClass P_f P_c P N Θ_set) S +
          3 * B * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  let ℱ := reliftLossClass P_f P_c P N Θ_set
  have hsep := hasCountablePointwiseDense_reliftLossClass P_f P_c P N Θ_set hcont
  have hmeas : ∀ f ∈ ℱ, Measurable f := by
    rintro _ ⟨θ, hθ, rfl⟩; exact measurable_oneStepLoss hPf (hN_meas θ hθ) hPc hP
  have hbdd_Icc : ∀ f ∈ ℱ, ∀ᵐ u ∂D, f u ∈ Set.Icc 0 B := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact (hbdd θ hθ).mono fun u hu ↦ ⟨oneStepLoss_nonneg P_f (N θ) P_c P u, hu⟩
  refine (measureReal_forall_integral_le_empExp_add_two_mul_empRad_ge_ae D hm hsep hmeas hB
    hbdd_Icc hδ hδ1).trans (measureReal_mono fun S hS θ hθ ↦ ?_)
  simpa only [populationRisk_def, empiricalRisk_apply] using
    hS (oneStepLoss P_f (N θ) P_c P) (oneStepLoss_mem_reliftLossClass hθ)

/-- Pointwise-everywhere specialization of `relift_one_step_generalization_bound`. -/
theorem relift_one_step_generalization_bound_of_forall {N_f N_c : ℕ}
    [Fact (0 < N_f)] [Fact (0 < N_c)]
    {Θ : Type*} [TopologicalSpace Θ] [SecondCountableTopology Θ] (Θ_set : Set Θ)
    (D : Measure (AvgL1Grid N_f)) [IsProbabilityMeasure D]
    {P_f : AvgL1Grid N_f → AvgL1Grid N_f} {P_c : AvgL1Grid N_c → AvgL1Grid N_c}
    {P : AvgL1Grid N_f → AvgL1Grid N_c} {N : Θ → AvgL1Grid N_c → AvgL1Grid N_f}
    (hPf : Measurable P_f) (hPc : Measurable P_c) (hP : Measurable P)
    (hN_meas : ∀ θ ∈ Θ_set, Measurable (N θ))
    (hcont : ∀ w : AvgL1Grid N_c, ContinuousOn (fun θ ↦ N θ w) Θ_set)
    {m : ℕ} (hm : 0 < m) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ θ ∈ Θ_set, ∀ u : AvgL1Grid N_f, oneStepLoss P_f (N θ) P_c P u ≤ B)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real
      {S : Fin m → AvgL1Grid N_f | ∀ θ ∈ Θ_set, populationRisk D P_f (N θ) P_c P ≤
        empiricalRisk P_f (N θ) P_c P S +
          2 * ProbabilityTheory.empiricalRademacherComplexity
            (reliftLossClass P_f P_c P N Θ_set) S +
          3 * B * √(Real.log (2 / δ) / (2 * (m : ℝ)))} :=
  relift_one_step_generalization_bound Θ_set D hPf hPc hP hN_meas hcont hm hB
    (fun θ hθ ↦ Filter.Eventually.of_forall (hbdd θ hθ)) hδ hδ1

/-- Topology-free specialization of the RELift PAC generalization bound for any countable
parameter subset `Θ_set`, requiring only measurability without `SecondCountableTopology Θ` or
`ContinuousOn`. -/
theorem relift_one_step_generalization_bound_countable {N_f N_c : ℕ}
    [Fact (0 < N_f)] [Fact (0 < N_c)] {Θ : Type*} {Θ_set : Set Θ} (hcnt : Θ_set.Countable)
    (D : Measure (AvgL1Grid N_f)) [IsProbabilityMeasure D]
    {P_f : AvgL1Grid N_f → AvgL1Grid N_f} {P_c : AvgL1Grid N_c → AvgL1Grid N_c}
    {P : AvgL1Grid N_f → AvgL1Grid N_c} {N : Θ → AvgL1Grid N_c → AvgL1Grid N_f}
    (hPf : Measurable P_f) (hPc : Measurable P_c) (hP : Measurable P)
    (hN_meas : ∀ θ ∈ Θ_set, Measurable (N θ))
    {m : ℕ} (hm : 0 < m) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ θ ∈ Θ_set, ∀ᵐ u ∂D, oneStepLoss P_f (N θ) P_c P u ≤ B)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real
      {S : Fin m → AvgL1Grid N_f | ∀ θ ∈ Θ_set, populationRisk D P_f (N θ) P_c P ≤
        empiricalRisk P_f (N θ) P_c P S +
          2 * ProbabilityTheory.empiricalRademacherComplexity
            (reliftLossClass P_f P_c P N Θ_set) S +
          3 * B * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  let ℱ := reliftLossClass P_f P_c P N Θ_set
  have hsep : ProbabilityTheory.HasCountablePointwiseDense ℱ := by
    rw [ProbabilityTheory.hasCountablePointwiseDense_def]
    exact ⟨ℱ, Subset.rfl, hcnt.image _,
      fun f hf ↦ ⟨fun _ ↦ f, fun _ ↦ hf, fun _ ↦ tendsto_const_nhds⟩⟩
  have hmeas : ∀ f ∈ ℱ, Measurable f := by
    rintro _ ⟨θ, hθ, rfl⟩; exact measurable_oneStepLoss hPf (hN_meas θ hθ) hPc hP
  have hbdd_Icc : ∀ f ∈ ℱ, ∀ᵐ u ∂D, f u ∈ Set.Icc 0 B := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact (hbdd θ hθ).mono fun u hu ↦ ⟨oneStepLoss_nonneg P_f (N θ) P_c P u, hu⟩
  refine (measureReal_forall_integral_le_empExp_add_two_mul_empRad_ge_ae D hm hsep hmeas hB
    hbdd_Icc hδ hδ1).trans (measureReal_mono fun S hS θ hθ ↦ ?_)
  simpa only [populationRisk_def, empiricalRisk_apply] using
    hS (oneStepLoss P_f (N θ) P_c P) (oneStepLoss_mem_reliftLossClass hθ)

/-- Non-vacuity witness on `AvgL1Grid 4` and `AvgL1Grid 2` instantiating
`relift_one_step_generalization_bound` with `subsampleCLM`, `expPropagator`, a 2-layer ReLU
`annLift` family over `θ ∈ [-1, 1]`, and a probability measure supported on the closed unit ball. -/
theorem exists_relift_generalization_witness :
    ∃ (D : Measure (AvgL1Grid 4)) (_ : IsProbabilityMeasure D)
      (ι : Fin 2 ↪ Fin 4) (L_f : AvgL1Grid 4 →L[ℝ] AvgL1Grid 4)
      (L_c : AvgL1Grid 2 →L[ℝ] AvgL1Grid 2)
      (Φ : ℝ → NeuralNetwork.ANN) (hin : ∀ θ, (Φ θ).inDim = 2) (hout : ∀ θ, (Φ θ).outDim = 4)
      (B : ℝ),
      D (Metric.closedBall (0 : AvgL1Grid 4) 1)ᶜ = 0 ∧ 0 < B ∧
      let P_f : AvgL1Grid 4 → AvgL1Grid 4 := expPropagator L_f 1
      let P_c : AvgL1Grid 2 → AvgL1Grid 2 := expPropagator L_c 1
      let P : AvgL1Grid 4 → AvgL1Grid 2 := subsampleCLM ι
      let N : ℝ → AvgL1Grid 2 → AvgL1Grid 4 :=
        fun θ ↦ annLift (Φ θ) (hin θ) (hout θ) (fun x ↦ max 0 x)
      (reliftLossClass P_f P_c P N (Set.Icc (-1 : ℝ) 1)).Nontrivial ∧
      1 - (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin 8 ↦ D).real
        {S : Fin 8 → AvgL1Grid 4 | ∀ θ ∈ Set.Icc (-1 : ℝ) 1, populationRisk D P_f (N θ) P_c P ≤
          empiricalRisk P_f (N θ) P_c P S +
            2 * ProbabilityTheory.empiricalRademacherComplexity
              (reliftLossClass P_f P_c P N (Set.Icc (-1 : ℝ) 1)) S +
            3 * B * √(Real.log (2 / (1 / 2 : ℝ)) / (2 * (8 : ℝ)))} := by
  let u₁ : AvgL1Grid 4 := AvgL1Grid.ofFn fun _ ↦ 1
  have hu₁_norm : ‖u₁‖ = 1 := by simp [u₁, AvgL1Grid.norm_def]
  let emb : ℝ → AvgL1Grid 4 := fun s ↦ max (-1) (min 1 s) • u₁
  have hemb_cont : Continuous emb :=
    (continuous_const.max (continuous_const.min continuous_id)).smul continuous_const
  let D : Measure (AvgL1Grid 4) := TauCeti.Probability.rademacherMeasure.map emb
  have hD_prob : IsProbabilityMeasure D :=
    ⟨by rw [Measure.map_apply hemb_cont.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hemb_ball : ∀ s : ℝ, ‖emb s‖ ≤ 1 := fun s ↦ by
    rw [norm_smul, hu₁_norm, mul_one, Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 s)⟩
  have hD_supp : D (Metric.closedBall (0 : AvgL1Grid 4) 1)ᶜ = 0 := by
    rw [Measure.map_apply hemb_cont.measurable
      Metric.isClosed_closedBall.isOpen_compl.measurableSet]
    have hempty : emb ⁻¹' (Metric.closedBall (0 : AvgL1Grid 4) 1)ᶜ = ∅ := by
      ext s
      simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
        Set.mem_empty_iff_false, iff_false, not_not]
      exact hemb_ball s
    rw [hempty, measure_empty]
  let ι : Fin 2 ↪ Fin 4 := ⟨fun i ↦ ⟨2 * i.1, by omega⟩, fun i j h ↦ by
    simp only [Fin.ext_iff] at h; exact Fin.ext (by omega)⟩
  let L_f : AvgL1Grid 4 →L[ℝ] AvgL1Grid 4 := ContinuousLinearMap.id ℝ (AvgL1Grid 4)
  let L_c : AvgL1Grid 2 →L[ℝ] AvgL1Grid 2 := ContinuousLinearMap.id ℝ (AvgL1Grid 2)
  let L_head (θ : ℝ) : NeuralNetwork.AffineLayer 2 2 := ⟨1, fun _ ↦ θ⟩
  let L_tail : NeuralNetwork.AffineLayer 2 4 :=
    ⟨Matrix.of fun k j ↦ if j.1 = k.1 / 2 then 1 else 0, 0⟩
  let Φ (θ : ℝ) : NeuralNetwork.ANN := ⟨2, 4, .cons (L_head θ) (.single L_tail)⟩
  let P_f : AvgL1Grid 4 → AvgL1Grid 4 := expPropagator L_f 1
  let P_c : AvgL1Grid 2 → AvgL1Grid 2 := expPropagator L_c 1
  let P : AvgL1Grid 4 → AvgL1Grid 2 := subsampleCLM ι
  let N : ℝ → AvgL1Grid 2 → AvgL1Grid 4 := fun θ ↦ annLift (Φ θ) rfl rfl (fun x ↦ max 0 x)
  let B : ℝ := 1 + ‖expPropagator L_f 1‖ + 4 * ‖expPropagator L_c 1‖
  have hB_pos : 0 < B := by
    linarith [norm_nonneg (expPropagator L_f 1), norm_nonneg (expPropagator L_c 1)]
  have hN_eval : ∀ (θ : ℝ) (w : AvgL1Grid 2) (k : Fin 4),
      N θ w k = max 0 (w ⟨k.1 / 2, by omega⟩ + θ) := fun θ w k ↦ by
    let k₂ : Fin 2 := ⟨k.1 / 2, by omega⟩
    simp only [N, Φ, L_head, L_tail, annLift_apply, NeuralNetwork.ANN.realizeAt_rfl,
      NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
      NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply,
      Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, Matrix.of_apply,
      NeuralNetwork.multidimAct_apply]
    rw [Finset.sum_eq_single k₂]
    · simp only [k₂, ↓reduceIte, one_mul]; congr 1; congr 1
      rw [Finset.sum_eq_single k₂]
      · simp [k₂]
      · intro j _ hjk
        rw [Matrix.one_apply_ne hjk.symm, zero_mul]
      · simp
    · intro j _ hjk; simp [show j.1 ≠ k.1 / 2 from fun h ↦ hjk (Fin.ext h)]
    · simp
  refine ⟨D, hD_prob, ι, L_f, L_c, Φ, fun _ ↦ rfl, fun _ ↦ rfl, B, hD_supp, hB_pos, ?_, ?_⟩
  · refine ⟨oneStepLoss P_f (N 1) P_c P, oneStepLoss_mem_reliftLossClass (by norm_num),
      oneStepLoss P_f (N (-1)) P_c P, oneStepLoss_mem_reliftLossClass (by norm_num), fun heq ↦ ?_⟩
    have hN1 : N 1 (P_c (P 0)) = u₁ := by
      ext k; simp [P_c, P, u₁, hN_eval]
    have hNm1 : N (-1) (P_c (P 0)) = 0 := by
      ext k; simp [P_c, P, hN_eval]
    have hval := congrFun heq 0
    simp only [oneStepLoss_apply, effectivePropagator_apply, P_f, map_zero, hN1, hNm1, zero_sub,
      norm_neg, sub_zero, norm_zero, hu₁_norm] at hval
    norm_num at hval
  · have hcont : ∀ w : AvgL1Grid 2, ContinuousOn (fun θ ↦ N θ w) (Set.Icc (-1 : ℝ) 1) := fun w ↦ by
      refine Continuous.continuousOn ?_
      have hofFn : Continuous (AvgL1Grid.ofFn : (Fin 4 → ℝ) → AvgL1Grid 4) :=
        (AvgL1Grid.linearEquivPi 4).symm.toLinearMap.continuous_of_finiteDimensional
      rw [show (fun θ : ℝ ↦ N θ w) = AvgL1Grid.ofFn ∘ fun θ k ↦ max 0 (w ⟨k.1 / 2, by omega⟩ + θ)
        from by ext θ k; exact hN_eval θ w k]
      exact hofFn.comp (continuous_pi fun _ ↦
        continuous_const.max (continuous_const.add continuous_id))
    have hbdd : ∀ θ ∈ Set.Icc (-1 : ℝ) 1, ∀ᵐ u ∂D, oneStepLoss P_f (N θ) P_c P u ≤ B := by
      intro θ hθ
      refine (ae_iff.mpr hD_supp).mono fun u hu ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      have hPf_le : ‖P_f u‖ ≤ ‖expPropagator L_f 1‖ :=
        ((expPropagator L_f 1).le_opNorm u).trans
          ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_eq (mul_one _))
      have hPu_le : ‖P u‖ ≤ 2 := by
        have h := (subsampleCLM ι).le_opNorm u
        rw [norm_subsampleCLM] at h; linarith
      have hPcPu_le : ‖P_c (P u)‖ ≤ 2 * ‖expPropagator L_c 1‖ :=
        ((expPropagator L_c 1).le_opNorm (P u)).trans
          ((mul_le_mul_of_nonneg_left hPu_le (norm_nonneg _)).trans_eq (mul_comm _ _))
      have hN_le : ∀ z : AvgL1Grid 2, ‖N θ z‖ ≤ 2 * ‖z‖ + 1 := fun z ↦ by
        rw [AvgL1Grid.norm_def, AvgL1Grid.norm_def]
        have hcoord : ∀ k : Fin 4, |N θ z k| ≤ (∑ j : Fin 2, |z j|) + 1 := fun k ↦ by
          rw [hN_eval, abs_of_nonneg (le_max_left 0 _)]
          have hz_le : |z ⟨k.1 / 2, by omega⟩| ≤ ∑ j : Fin 2, |z j| :=
            Finset.single_le_sum (fun j _ ↦ abs_nonneg (z j)) (Finset.mem_univ _)
          have hθ_le : |θ| ≤ 1 := abs_le.mpr hθ
          exact max_le (by positivity) ((le_abs_self _).trans
            ((abs_add_le _ _).trans (add_le_add hz_le hθ_le)))
        exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hcoord k)
          (by norm_num)).trans_eq (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)
      rw [oneStepLoss_apply, effectivePropagator_apply]
      exact (norm_sub_le _ _).trans (by linarith [hN_le (P_c (P u))])
    exact relift_one_step_generalization_bound (Set.Icc (-1 : ℝ) 1) D
      (expPropagator L_f 1).continuous.measurable (expPropagator L_c 1).continuous.measurable
      (subsampleCLM ι).continuous.measurable
      (fun θ _ ↦ (lipschitzWith_annLift_relu (Φ θ) rfl rfl).continuous.measurable)
      hcont (by decide) hB_pos.le hbdd (by norm_num) (by norm_num)

end Papers.arxiv_2509_12220
