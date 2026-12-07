module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borna Khodabandeh, Amirabbas Afzali,
   Amirhossein Afsharrad, Seyed Shahabeddin Mousavi, Sanjay Lall, Sajjad Amini, Seyed-Mohsen
   Moosavi-Dezfooli, "LORE: Lagrangian-Optimized Robust Embeddings for Visual Encoders",
   arXiv:2505.18884 (v2), https://arxiv.org/abs/2505.18884v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2505_18884.Basic

/-!
# Generalization Gap in Adversarial Training and Cosine Similarity Deviation

This module formalizes Appendices E and F of LORE
("Lagrangian-Optimized Robust Embeddings for Visual Encoders", `arXiv:2505.18884v2`):

1. **Adversarial Generalization Gap (Appendix E, Theorem E.1)**:
   * Norm-based pointwise adversarial loss `advNormLoss` and induced loss class `advNormLossClass`.
   * Uniform loss bound `B ≤ 2 * K` under bounded embeddings `‖φ(x)‖ ≤ K`, `‖φ₀(x)‖ ≤ K`.
   * Negation invariance of `populationRademacherComplexity`.
   * One-sided and two-sided Rademacher generalization bounds with McDiarmid concentration for
     bounded `[0, B]` pointwise-separable classes, plus specialization to `advNormLossClass` and
     monotonicity under hypothesis-class restriction `H_ρ ⊆ H`.
   * Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with an uncountable parametric
     class and a two-point probability measure.
2. **Cosine Similarity Deviation (Appendix F, Assumption F.1 & Proposition F.2; Method)**:
   * Cosine similarity `cosSim` via `InnerProductGeometry.angle`.
   * Deviation bound `|cosSim u v - cosSim u_hat v| ≤ 2 * ‖u - u_hat‖ / ‖u‖` and
     `2 * √ρ` rate under `‖u_hat - u‖ ^ 2 ≤ ρ * ‖u‖ ^ 2` for `ρ ∈ [0, 1)`.
   * Specialization to LORE's `sqL2Dist` / `sqL2Margin` fidelity constraint and `fidelityClass`.
   * Concrete sharpness witness in `EuclideanSpace ℝ (Fin 2)` attaining
     `|cosSim u v - cosSim u_hat v| = √ρ`.

## Main declarations

* `Papers.arxiv_2505_18884.advNormLoss`, `Papers.arxiv_2505_18884.advNormLossClass`,
  `Papers.arxiv_2505_18884.advLossSupBound`
* `Papers.arxiv_2505_18884.advNormLoss_nonneg`,
  `Papers.arxiv_2505_18884.advNormLoss_le_two_mul`,
  `Papers.arxiv_2505_18884.sSup_advNormLoss_le_two_mul`
* `Papers.arxiv_2505_18884.populationRademacherComplexity_neg`
* `Papers.arxiv_2505_18884.measureReal_empiricalSupExcess_le_rad_ge`,
  `Papers.arxiv_2505_18884.measureReal_empiricalSupDiscrepancy_le_two_mul_rad_ge`
* `Papers.arxiv_2505_18884.generalization_gap_adversarial`,
  `Papers.arxiv_2505_18884.generalization_gap_adversarial_pointwise`,
  `Papers.arxiv_2505_18884.populationRademacherComplexity_advNormLossClass_mono`,
  `Papers.arxiv_2505_18884.exists_generalization_gap_witness`
* `Papers.arxiv_2505_18884.cosSim`, `Papers.arxiv_2505_18884.cosSim_eq_inner_div`,
  `Papers.arxiv_2505_18884.abs_cosSim_sub_le_two_mul_norm_div`,
  `Papers.arxiv_2505_18884.cosine_similarity_deviation`,
  `Papers.arxiv_2505_18884.cosine_similarity_deviation_encoder`,
  `Papers.arxiv_2505_18884.exists_cosine_similarity_witness`

## Source correspondence

* `sec/appendix.tex:578-597` (Appendix E, Theorem E.1, Generalization Gap in Adversarial Training):
  `advNormLoss`, `advNormLossClass`, `advNormLoss_nonneg`, `advNormLoss_le_two_mul`,
  `sSup_advNormLoss_le_two_mul`, `populationRademacherComplexity_neg`,
  `measureReal_empiricalSupExcess_le_rad_ge`,
  `measureReal_empiricalSupDiscrepancy_le_two_mul_rad_ge`,
  `generalization_gap_adversarial`, `generalization_gap_adversarial_pointwise`,
  `populationRademacherComplexity_advNormLossClass_mono`
* `sec/appendix.tex:626-698`, `sec/method.tex:227` (Appendix F, Assumption F.1 & Proposition F.2):
  `cosSim`, `cosSim_eq_inner_div`, `abs_cosSim_sub_le_two_mul_norm_div`,
  `cosine_similarity_deviation`, `cosine_similarity_deviation_encoder`,
  `cosine_similarity_deviation_of_mem_fidelityClass`, `exists_cosine_similarity_witness`

## Formalization Notes

* In Theorem E.1 (`sec/appendix.tex:581-592`), the display uses the population Rademacher complexity
  symbol $\mathfrak{R}_n(\mathcal{L}_{\mathcal{H}})$ and the single-McDiarmid constant
  $B\sqrt{\log(1/\delta)/(2n)}$ (rather than the empirical Rademacher constant $3B$), while prose
  at `sec/appendix.tex:591` calls $\mathfrak{R}_n(\mathcal{L}_{\mathcal{H}})$ "empirical";
  `generalization_gap_adversarial` formalizes $\mathfrak{R}_n(\mathcal{L}_{\mathcal{H}})$ as
  `populationRademacherComplexity`, with explicit `Measurable`, `HasCountablePointwiseDense`,
  `‖φ₀ z‖ ≤ K`, and `Δ = lInfBall k ε` (`0 ≤ ε`) hypotheses.
* In Assumption F.1 / Proposition F.2 (`sec/appendix.tex:627-646`), `cosine_similarity_deviation`
  states the implicitly assumed nondegeneracy `u ≠ 0` (`φ₀ x ≠ 0` in
  `cosine_similarity_deviation_encoder`) required both for $S_C(u, v)$ to be defined without
  zero-division and to conclude `u_hat ≠ 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_18884

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### 1. Adversarial Norm Loss and Uniform Bounds (Appendix E) -/
section AdversarialLoss

/-- Norm-based pointwise adversarial loss
$\ell_{\mathrm{adv}}(\phi, x; \phi_0) =
\sup_{\|\delta\|_\infty \le \varepsilon} \|\phi(x + \delta) - \phi_0(x)\|$. -/
def advNormLoss {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (φ φ₀ : EuclideanSpace ℝ (Fin k) → Y) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  pointwiseAdvLoss (fun u v ↦ ‖u - v‖) (lInfBall k ε) φ φ₀ x

/-- Definitional expansion of `advNormLoss`. -/
lemma advNormLoss_def {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (φ φ₀ : EuclideanSpace ℝ (Fin k) → Y) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    advNormLoss φ φ₀ ε x =
      pointwiseAdvLoss (fun u v ↦ ‖u - v‖) (lInfBall k ε) φ φ₀ x := by rfl

/-- The adversarial loss class $\mathcal{L}_{\mathcal{H}} =
\{\ell_{\mathrm{adv}}(\phi, \cdot; \phi_0) \mid \phi \in \mathcal{H}\}$. -/
def advNormLossClass {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (H : Set (EuclideanSpace ℝ (Fin k) → Y))
    (φ₀ : EuclideanSpace ℝ (Fin k) → Y) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin k) → ℝ) :=
  (fun φ ↦ advNormLoss φ φ₀ ε) '' H

/-- Definitional expansion of `advNormLossClass`. -/
lemma advNormLossClass_def {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (H : Set (EuclideanSpace ℝ (Fin k) → Y))
    (φ₀ : EuclideanSpace ℝ (Fin k) → Y) (ε : ℝ) :
    advNormLossClass H φ₀ ε = (fun φ ↦ advNormLoss φ φ₀ ε) '' H := by rfl

/-- Membership characterization for `advNormLossClass`. -/
@[grind =] theorem mem_advNormLossClass_iff {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {H : Set (EuclideanSpace ℝ (Fin k) → Y)} {φ₀ : EuclideanSpace ℝ (Fin k) → Y} {ε : ℝ}
    {g : EuclideanSpace ℝ (Fin k) → ℝ} :
    g ∈ advNormLossClass H φ₀ ε ↔ ∃ φ ∈ H, advNormLoss φ φ₀ ε = g := Iff.rfl

/-- Monotonicity of `advNormLossClass` under hypothesis-class inclusion. -/
theorem advNormLossClass_mono {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {H₁ H₂ : Set (EuclideanSpace ℝ (Fin k) → Y)} (hsub : H₁ ⊆ H₂)
    (φ₀ : EuclideanSpace ℝ (Fin k) → Y) (ε : ℝ) :
    advNormLossClass H₁ φ₀ ε ⊆ advNormLossClass H₂ φ₀ ε :=
  image_mono hsub

/-- `advNormLoss` is unconditionally nonnegative. -/
theorem advNormLoss_nonneg {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (φ φ₀ : EuclideanSpace ℝ (Fin k) → Y) (ε : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    0 ≤ advNormLoss φ φ₀ ε x :=
  pointwiseAdvLoss_nonneg (fun u v ↦ norm_nonneg (u - v)) _ φ φ₀ x

/-- Under bounded embeddings `‖φ y‖ ≤ K` and `‖φ₀ y‖ ≤ K` with `0 ≤ ε`,
`advNormLoss φ φ₀ ε x ≤ 2 * K`. -/
theorem advNormLoss_le_two_mul {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {φ φ₀ : EuclideanSpace ℝ (Fin k) → Y} {ε K : ℝ} (hε : 0 ≤ ε)
    (hφ : ∀ y, ‖φ y‖ ≤ K) (hφ₀ : ∀ y, ‖φ₀ y‖ ≤ K)
    (x : EuclideanSpace ℝ (Fin k)) :
    advNormLoss φ φ₀ ε x ≤ 2 * K := by
  rw [advNormLoss_def]
  refine pointwiseAdvLoss_le (lInfBall_nonempty k hε) φ φ₀ x fun δ _ ↦ ?_
  calc ‖φ (x + δ) - φ₀ x‖ ≤ ‖φ (x + δ)‖ + ‖φ₀ x‖ := norm_sub_le _ _
    _ ≤ K + K := add_le_add (hφ (x + δ)) (hφ₀ x)
    _ = 2 * K := (two_mul K).symm

/-- Absolute upper bound `|advNormLoss φ φ₀ ε x| ≤ 2 * K` under bounded embeddings. -/
theorem abs_advNormLoss_le_two_mul {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {φ φ₀ : EuclideanSpace ℝ (Fin k) → Y} {ε K : ℝ} (hε : 0 ≤ ε)
    (hφ : ∀ y, ‖φ y‖ ≤ K) (hφ₀ : ∀ y, ‖φ₀ y‖ ≤ K)
    (x : EuclideanSpace ℝ (Fin k)) :
    |advNormLoss φ φ₀ ε x| ≤ 2 * K :=
  abs_of_nonneg (advNormLoss_nonneg φ φ₀ ε x) |>.trans_le
    (advNormLoss_le_two_mul hε hφ hφ₀ x)

/-- Uniform pointwise bounds `0 ≤ advNormLoss φ φ₀ ε x ∧ |advNormLoss φ φ₀ ε x| ≤ 2 * K`
across all `φ ∈ H` and `x`. -/
theorem advNormLoss_bounds_of_mem {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {H : Set (EuclideanSpace ℝ (Fin k) → Y)} {φ₀ : EuclideanSpace ℝ (Fin k) → Y} {ε K : ℝ}
    (hε : 0 ≤ ε) (hφ : ∀ φ ∈ H, ∀ y, ‖φ y‖ ≤ K) (hφ₀ : ∀ y, ‖φ₀ y‖ ≤ K) :
    ∀ φ ∈ H, ∀ x, 0 ≤ advNormLoss φ φ₀ ε x ∧ |advNormLoss φ φ₀ ε x| ≤ 2 * K :=
  fun φ hφH x ↦
    ⟨advNormLoss_nonneg φ φ₀ ε x, abs_advNormLoss_le_two_mul hε (hφ φ hφH) hφ₀ x⟩

/-- Uniform supremum bound $B := \sup_{\phi \in \mathcal{H}, x} |\ell_{\mathrm{adv}}(\phi, x)|$. -/
def advLossSupBound {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (H : Set (EuclideanSpace ℝ (Fin k) → Y))
    (φ₀ : EuclideanSpace ℝ (Fin k) → Y) (ε : ℝ) : ℝ :=
  sSup ((fun p : (EuclideanSpace ℝ (Fin k) → Y) × EuclideanSpace ℝ (Fin k) ↦
    |advNormLoss p.1 φ₀ ε p.2|) '' (H ×ˢ Set.univ))

/-- Definitional expansion of `advLossSupBound`. -/
lemma advLossSupBound_def {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (H : Set (EuclideanSpace ℝ (Fin k) → Y))
    (φ₀ : EuclideanSpace ℝ (Fin k) → Y) (ε : ℝ) :
    advLossSupBound H φ₀ ε =
      sSup ((fun p : (EuclideanSpace ℝ (Fin k) → Y) × EuclideanSpace ℝ (Fin k) ↦
        |advNormLoss p.1 φ₀ ε p.2|) '' (H ×ˢ Set.univ)) := by rfl

/-- `advLossSupBound` is unconditionally nonnegative. -/
theorem advLossSupBound_nonneg {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (H : Set (EuclideanSpace ℝ (Fin k) → Y))
    (φ₀ : EuclideanSpace ℝ (Fin k) → Y) (ε : ℝ) :
    0 ≤ advLossSupBound H φ₀ ε :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

/-- Under uniform boundedness, `advLossSupBound H φ₀ ε ≤ 2 * K`. -/
theorem sSup_advNormLoss_le_two_mul {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {H : Set (EuclideanSpace ℝ (Fin k) → Y)} {φ₀ : EuclideanSpace ℝ (Fin k) → Y} {ε K : ℝ}
    (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hφ : ∀ φ ∈ H, ∀ y, ‖φ y‖ ≤ K) (hφ₀ : ∀ y, ‖φ₀ y‖ ≤ K) :
    advLossSupBound H φ₀ ε ≤ 2 * K := by
  rcases H.eq_empty_or_nonempty with rfl | hne
  · simp [advLossSupBound_def, mul_nonneg zero_le_two hK]
  · refine csSup_le ((hne.prod Set.univ_nonempty).image _) ?_
    rintro _ ⟨⟨φ, x⟩, ⟨hφH, _⟩, rfl⟩
    exact abs_advNormLoss_le_two_mul hε (hφ φ hφH) hφ₀ x

/-- Under uniform boundedness `‖φ y‖ ≤ K`, `‖φ₀ y‖ ≤ K`, every `g ∈ advNormLossClass H φ₀ ε`
takes values in `Set.Icc 0 (advLossSupBound H φ₀ ε)`. -/
theorem mem_advNormLossClass_Icc_advLossSupBound {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {H : Set (EuclideanSpace ℝ (Fin k) → Y)} {φ₀ : EuclideanSpace ℝ (Fin k) → Y} {ε K : ℝ}
    (hε : 0 ≤ ε) (hφ : ∀ φ ∈ H, ∀ y, ‖φ y‖ ≤ K) (hφ₀ : ∀ y, ‖φ₀ y‖ ≤ K) :
    ∀ g ∈ advNormLossClass H φ₀ ε, ∀ x, g x ∈ Set.Icc 0 (advLossSupBound H φ₀ ε) := by
  rintro _ ⟨φ, hφH, rfl⟩ x
  have hbdd : BddAbove ((fun p : (EuclideanSpace ℝ (Fin k) → Y) × EuclideanSpace ℝ (Fin k) ↦
      |advNormLoss p.1 φ₀ ε p.2|) '' (H ×ˢ Set.univ)) :=
    ⟨2 * K, fun _ ⟨⟨ψ, y⟩, ⟨hψH, _⟩, h⟩ ↦
      h ▸ abs_advNormLoss_le_two_mul hε (hφ ψ hψH) hφ₀ y⟩
  have hle : advNormLoss φ φ₀ ε x ≤ advLossSupBound H φ₀ ε :=
    (le_abs_self _).trans (le_csSup hbdd ⟨⟨φ, x⟩, ⟨hφH, Set.mem_univ x⟩, rfl⟩)
  exact ⟨advNormLoss_nonneg φ φ₀ ε x, hle⟩

end AdversarialLoss

/-! ### 2. Rademacher Generalization Bounds for Nonnegative Bounded Classes (Appendix E) -/
section RademacherGeneralization

/-- Population Rademacher complexity is invariant under pointwise negation of the function class. -/
theorem populationRademacherComplexity_neg {α : Type*} [MeasurableSpace α] (κ : Type*)
    [Fintype κ] (P : Measure α) (ℒ : Set (α → ℝ)) :
    populationRademacherComplexity κ P ((-·) '' ℒ) = populationRademacherComplexity κ P ℒ := by
  simp_rw [populationRademacherComplexity_def, empiricalRademacherComplexity_neg]

private lemma measureReal_compl_ge_one_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Set Ω} (huniv : Set.univ ⊆ A ∪ B) {δ : ℝ}
    (hB : μ.real B ≤ δ) :
    1 - δ ≤ μ.real A := by
  have hun : 1 ≤ μ.real A + μ.real B :=
    (probReal_univ (μ := μ)).symm.le.trans
      ((measureReal_mono huniv).trans (measureReal_union_le _ _))
  linarith

private lemma measureReal_empiricalSupExcess_gt_rad_le_of_osc {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {ℒ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℒ) (hmeas : ∀ g ∈ ℒ, Measurable g)
    {M B : ℝ} (hM : 0 ≤ M) (hbdd : ∀ g ∈ ℒ, ∀ z, |g z| ≤ M)
    (hB : 0 ≤ B) (hosc : ∀ g ∈ ℒ, ∀ a b : α, |g a - g b| ≤ B)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → α |
        2 * populationRademacherComplexity (Fin n) P ℒ +
          B * √(Real.log (1 / δ) / (2 * (n : ℝ))) < empiricalSupExcess P ℒ x} ≤ δ := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P
  let rad : ℝ := populationRademacherComplexity (Fin n) P ℒ
  let t : ℝ := B * √(Real.log (1 / δ) / (2 * (n : ℝ)))
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hrad_nn : 0 ≤ rad := by
    rw [show rad = populationRademacherComplexity (Fin n) P ℒ from rfl,
      populationRademacherComplexity_def]
    exact integral_nonneg fun x ↦
      empiricalRademacherComplexity_nonneg ⟨M, fun g hg i ↦ hbdd g hg (x i)⟩
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have ht_nn : 0 ≤ t := mul_nonneg hB (Real.sqrt_nonneg _)
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have hsup_le : ∀ x : Fin n → α, empiricalSupExcess P ℒ x ≤ 2 * rad + 0 := by
      intro x
      rcases ℒ.eq_empty_or_nonempty with rfl | hne
      · simp only [empiricalSupExcess_empty, add_zero]
        exact mul_nonneg zero_le_two hrad_nn
      · obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure P
        rw [empiricalSupExcess_def]
        refine (csSup_le (hne.image _) (a := 0) ?_).trans (by linarith)
        rintro _ ⟨g, hg, rfl⟩
        have hconst : g = fun _ ↦ g a₀ :=
          funext fun z ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (hosc g hg z a₀))
        dsimp only
        rw [hconst, empiricalExpectation_const, integral_const, probReal_univ,
          one_smul, sub_self]
    have hem : {x : Fin n → α | 2 * rad + t < empiricalSupExcess P ℒ x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      simpa [t] using hsup_le x
    rw [hem, measureReal_empty]
    exact hδ.le
  · obtain ⟨ℒ₀, hsub, hcnt, hlim⟩ := hsep
    have hm₀ : ∀ g ∈ ℒ₀, Measurable g := fun g hg ↦ hmeas g (hsub hg)
    have hbd₀ : ∀ g ∈ ℒ₀, ∀ z, |g z| ≤ M := fun g hg ↦ hbdd g (hsub hg)
    have hint₀ : ∀ g ∈ ℒ₀, Integrable g P := fun g hg ↦
      Integrable.of_bound (hm₀ g hg).aestronglyMeasurable M
        (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (hbd₀ g hg z))
    have hosc₀ : ∀ g ∈ ℒ₀, ∀ a b : α, |g a - g b| ≤ B := fun g hg ↦ hosc g (hsub hg)
    have hsym := integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin n) P hcnt hm₀ hM hbd₀
    have hmc := measureReal_empiricalSupExcess_sub_ge_le_of_osc
      (κ := Fin n) P hcnt hm₀ hint₀ hB_pos hosc₀ ht_nn
    have heq_sup := empiricalSupExcess_eq_of_pointwiseDense (κ := Fin n) P hsub hmeas hbdd hlim
    have heq_rad := populationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hbdd hlim
    have hset : {x : Fin n → α | 2 * rad + t < empiricalSupExcess P ℒ x} ⊆
        {x : Fin n → α | t ≤ empiricalSupExcess P ℒ₀ x -
          ∫ y, empiricalSupExcess P ℒ₀ y ∂Pn} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      have hx' : 2 * populationRademacherComplexity (Fin n) P ℒ₀ + t <
          empiricalSupExcess P ℒ₀ x := by
        simpa [rad, heq_sup x, heq_rad] using hx
      linarith
    have hexp : Real.exp (-2 * (Fintype.card (Fin n) : ℝ) * t ^ 2 / B ^ 2) = δ := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hB_ne : B ≠ 0 := hB_pos.ne'
      have harg : -2 * (Fintype.card (Fin n) : ℝ) * t ^ 2 / B ^ 2 = -Real.log (1 / δ) := by
        rw [Fintype.card_fin]
        dsimp [t]
        rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn (by positivity))]
        field_simp
      rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_one hδ)]
      field_simp
    exact ((measureReal_mono hset).trans hmc).trans_eq hexp

/-- One-sided high-probability Rademacher generalization bound for bounded `[0, B]`
pointwise-separable classes, using McDiarmid's inequality with oscillation `B`. -/
theorem measureReal_empiricalSupExcess_le_rad_ge {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {ℒ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℒ) (hmeas : ∀ g ∈ ℒ, Measurable g)
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ g ∈ ℒ, ∀ z, g z ∈ Set.Icc 0 B)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → α | empiricalSupExcess P ℒ x ≤
        2 * populationRademacherComplexity (Fin n) P ℒ +
          B * √(Real.log (1 / δ) / (2 * (n : ℝ)))} := by
  have hbd_abs : ∀ g ∈ ℒ, ∀ z, |g z| ≤ B := fun g hg z ↦
    abs_le.mpr ⟨by linarith [(hbdd g hg z).1], (hbdd g hg z).2⟩
  have hosc : ∀ g ∈ ℒ, ∀ a b : α, |g a - g b| ≤ B := fun g hg a b ↦
    abs_le.mpr ⟨by linarith [(hbdd g hg a).1, (hbdd g hg b).2],
      by linarith [(hbdd g hg a).2, (hbdd g hg b).1]⟩
  exact measureReal_compl_ge_one_sub
    (fun x _ ↦ (le_or_gt (empiricalSupExcess P ℒ x) _).elim Or.inl Or.inr)
    (measureReal_empiricalSupExcess_gt_rad_le_of_osc P hn hsep hmeas hB hbd_abs hB hosc hδ hδ1)

/-- Two-sided `1 - 2 * δ` Rademacher generalization bound for bounded `[0, B]`
pointwise-separable classes, obtained by combining one-sided bounds for `ℒ` and `(-·) '' ℒ`. -/
theorem measureReal_empiricalSupDiscrepancy_le_two_mul_rad_ge {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {ℒ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℒ) (hmeas : ∀ g ∈ ℒ, Measurable g)
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ g ∈ ℒ, ∀ z, g z ∈ Set.Icc 0 B)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - 2 * δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → α | empiricalSupDiscrepancy P ℒ x ≤
        2 * populationRademacherComplexity (Fin n) P ℒ +
          B * √(Real.log (1 / δ) / (2 * (n : ℝ)))} := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P
  let R : ℝ := 2 * populationRademacherComplexity (Fin n) P ℒ +
    B * √(Real.log (1 / δ) / (2 * (n : ℝ)))
  have hbd_abs : ∀ g ∈ ℒ, ∀ z, |g z| ≤ B := fun g hg z ↦
    abs_le.mpr ⟨by linarith [(hbdd g hg z).1], (hbdd g hg z).2⟩
  have hosc : ∀ g ∈ ℒ, ∀ a b : α, |g a - g b| ≤ B := fun g hg a b ↦
    abs_le.mpr ⟨by linarith [(hbdd g hg a).1, (hbdd g hg b).2],
      by linarith [(hbdd g hg a).2, (hbdd g hg b).1]⟩
  have hint : ∀ g ∈ ℒ, Integrable g P := fun g hg ↦
    Integrable.of_bound (hmeas g hg).aestronglyMeasurable B
      (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (hbd_abs g hg z))
  have h1 : Pn.real {x : Fin n → α | R < empiricalSupExcess P ℒ x} ≤ δ :=
    measureReal_empiricalSupExcess_gt_rad_le_of_osc P hn hsep hmeas hB hbd_abs hB hosc hδ hδ1
  have hmeas_neg : ∀ h ∈ (-·) '' ℒ, Measurable h := by
    rintro _ ⟨g, hg, rfl⟩; exact (hmeas g hg).neg
  have hbd_neg : ∀ h ∈ (-·) '' ℒ, ∀ z, |h z| ≤ B := by
    rintro _ ⟨g, hg, rfl⟩ z; simpa using hbd_abs g hg z
  have hosc_neg : ∀ h ∈ (-·) '' ℒ, ∀ a b : α, |h a - h b| ≤ B := by
    rintro _ ⟨g, hg, rfl⟩ a b
    change |-(g a) - -(g b)| ≤ B
    rw [neg_sub_neg, abs_sub_comm]
    exact hosc g hg a b
  have hint_neg : ∀ h ∈ (-·) '' ℒ, Integrable h P := by
    rintro _ ⟨g, hg, rfl⟩; exact (hint g hg).neg
  have h2_raw := measureReal_empiricalSupExcess_gt_rad_le_of_osc P hn hsep.neg hmeas_neg
    hB hbd_neg hB hosc_neg hδ hδ1
  have h2 : Pn.real {x : Fin n → α | R < empiricalSupExcess P ((-·) '' ℒ) x} ≤ δ := by
    dsimp only [R]
    rwa [← populationRademacherComplexity_neg (Fin n) P ℒ]
  have hR_nn : 0 ≤ R := by
    have hrad_nn : 0 ≤ populationRademacherComplexity (Fin n) P ℒ := by
      rw [populationRademacherComplexity_def]
      exact integral_nonneg fun x ↦
        empiricalRademacherComplexity_nonneg ⟨B, fun g hg i ↦ hbd_abs g hg (x i)⟩
    exact add_nonneg (mul_nonneg zero_le_two hrad_nn) (mul_nonneg hB (Real.sqrt_nonneg _))
  let B₁ : Set (Fin n → α) := {x | R < empiricalSupExcess P ℒ x}
  let B₂ : Set (Fin n → α) := {x | R < empiricalSupExcess P ((-·) '' ℒ) x}
  have huniv : Set.univ ⊆ {x : Fin n → α | empiricalSupDiscrepancy P ℒ x ≤ R} ∪ (B₁ ∪ B₂) := by
    intro x _
    by_cases hx₁ : R < empiricalSupExcess P ℒ x
    · exact Or.inr (Or.inl hx₁)
    · by_cases hx₂ : R < empiricalSupExcess P ((-·) '' ℒ) x
      · exact Or.inr (Or.inr hx₂)
      · refine Or.inl ?_
        have hsup₁ : empiricalSupExcess P ℒ x ≤ R := not_lt.mp hx₁
        have hsup₂ : empiricalSupExcess P ((-·) '' ℒ) x ≤ R := not_lt.mp hx₂
        simp only [Set.mem_ofPred_eq]
        rw [empiricalSupDiscrepancy_le_iff hR_nn
          (bddAbove_empiricalSupDiscrepancy_of_osc P hint hosc x)]
        intro g hg
        have hpos : empiricalExpectation x g - ∫ z, g z ∂P ≤ R :=
          (le_empiricalSupExcess (bddAbove_empiricalSupExcess_of_osc P hint hosc x) hg).trans
            hsup₁
        have hneg : -(empiricalExpectation x g - ∫ z, g z ∂P) ≤ R := by
          have heq : -(empiricalExpectation x g - ∫ z, g z ∂P) =
              empiricalExpectation x (-g) - ∫ z, (-g) z ∂P := by
            change -(empiricalExpectation x g - ∫ z, g z ∂P) =
              empiricalExpectation x (fun a ↦ -g a) - ∫ z, -g z ∂P
            rw [empiricalExpectation_neg, integral_neg]
            ring
          rw [heq]
          exact (le_empiricalSupExcess
            (bddAbove_empiricalSupExcess_of_osc P hint_neg hosc_neg x)
            (mem_image_of_mem _ hg)).trans hsup₂
        exact abs_le.mpr ⟨by linarith, hpos⟩
  have hun : 1 ≤ Pn.real {x : Fin n → α | empiricalSupDiscrepancy P ℒ x ≤ R} +
      (Pn.real B₁ + Pn.real B₂) := by
    calc 1 = Pn.real Set.univ := (probReal_univ (μ := Pn)).symm
      _ ≤ Pn.real ({x : Fin n → α | empiricalSupDiscrepancy P ℒ x ≤ R} ∪ (B₁ ∪ B₂)) :=
          measureReal_mono huniv
      _ ≤ Pn.real {x : Fin n → α | empiricalSupDiscrepancy P ℒ x ≤ R} + Pn.real (B₁ ∪ B₂) :=
          measureReal_union_le _ _
      _ ≤ Pn.real {x : Fin n → α | empiricalSupDiscrepancy P ℒ x ≤ R} +
          (Pn.real B₁ + Pn.real B₂) :=
          add_le_add_right (measureReal_union_le B₁ B₂) _
  linarith

end RademacherGeneralization

/-! ### 3. Adversarial Generalization Gap Theorem and Witness (Appendix E, Theorem E.1) -/
section AppendixE

private lemma two_mul_sqrt_div_two_eq {K r : ℝ} (hr : 0 ≤ r) :
    2 * K * √(r / 2) = K * √(2 * r) := by
  have hsq : 2 * √(r / 2) = √(2 * r) := by
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt (div_nonneg hr zero_le_two), Real.sq_sqrt (mul_nonneg zero_le_two hr)]
    ring
  rw [mul_comm 2 K, mul_assoc, hsq]

/-- Generalization gap bound for `advNormLossClass` given any uniform loss bound `B ≤ 2 * K`. -/
theorem generalization_gap_adversarial_of_bound {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (P : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure P]
    {H : Set (EuclideanSpace ℝ (Fin k) → Y)} {φ₀ : EuclideanSpace ℝ (Fin k) → Y}
    {ε K B : ℝ} (hB : 0 ≤ B) (hBK : B ≤ 2 * K)
    (hbdd : ∀ φ ∈ H, ∀ z, advNormLoss φ φ₀ ε z ≤ B)
    (hsep : HasCountablePointwiseDense (advNormLossClass H φ₀ ε))
    (hmeas : ∀ φ ∈ H, Measurable (advNormLoss φ φ₀ ε))
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    2 * populationRademacherComplexity (Fin n) P (advNormLossClass H φ₀ ε) +
        B * √(Real.log (1 / δ) / (2 * (n : ℝ))) ≤
      2 * populationRademacherComplexity (Fin n) P (advNormLossClass H φ₀ ε) +
        K * √(2 * Real.log (1 / δ) / (n : ℝ)) ∧
    1 - 2 * δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → EuclideanSpace ℝ (Fin k) |
        empiricalSupDiscrepancy P (advNormLossClass H φ₀ ε) x ≤
          2 * populationRademacherComplexity (Fin n) P (advNormLossClass H φ₀ ε) +
            B * √(Real.log (1 / δ) / (2 * (n : ℝ)))} := by
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have hdiv_nn : 0 ≤ Real.log (1 / δ) / (n : ℝ) := div_nonneg hlog_nn (Nat.cast_nonneg n)
  have hterm : B * √(Real.log (1 / δ) / (2 * (n : ℝ))) ≤ K * √(2 * Real.log (1 / δ) / (n : ℝ)) := by
    calc B * √(Real.log (1 / δ) / (2 * (n : ℝ)))
        ≤ (2 * K) * √(Real.log (1 / δ) / (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hBK (Real.sqrt_nonneg _)
      _ = 2 * K * √((Real.log (1 / δ) / (n : ℝ)) / 2) := by
          rw [div_div, mul_comm (n : ℝ) 2]
      _ = K * √(2 * (Real.log (1 / δ) / (n : ℝ))) := two_mul_sqrt_div_two_eq hdiv_nn
      _ = K * √(2 * Real.log (1 / δ) / (n : ℝ)) := by rw [mul_div_assoc']
  refine ⟨add_le_add_right hterm _, ?_⟩
  have hmeas' : ∀ g ∈ advNormLossClass H φ₀ ε, Measurable g := by
    rintro _ ⟨φ, hφH, rfl⟩; exact hmeas φ hφH
  have hbdd' : ∀ g ∈ advNormLossClass H φ₀ ε, ∀ z, g z ∈ Set.Icc 0 B := by
    rintro _ ⟨φ, hφH, rfl⟩ z; exact ⟨advNormLoss_nonneg φ φ₀ ε z, hbdd φ hφH z⟩
  exact measureReal_empiricalSupDiscrepancy_le_two_mul_rad_ge
    P hn hsep hmeas' hB hbdd' hδ hδ1

/-- Theorem E.1 (Appendix E, Generalization Gap in Adversarial Training):
under uniform embedding bounds `‖φ(x)‖ ≤ K` and `‖φ₀(x)‖ ≤ K`, the supremum bound `B :=
advLossSupBound H φ₀ ε` satisfies `B ≤ 2 * K`, and with probability at least `1 - 2 * δ` the
two-sided empirical discrepancy over `advNormLossClass H φ₀ ε` is at most
`2 * ℜ_n + B * √(log(1/δ)/(2n)) ≤ 2 * ℜ_n + K * √(2 * log(1/δ) / n)`. -/
theorem generalization_gap_adversarial {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (P : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure P]
    {H : Set (EuclideanSpace ℝ (Fin k) → Y)} {φ₀ : EuclideanSpace ℝ (Fin k) → Y}
    {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hφ : ∀ φ ∈ H, ∀ z, ‖φ z‖ ≤ K) (hφ₀ : ∀ z, ‖φ₀ z‖ ≤ K)
    (hsep : HasCountablePointwiseDense (advNormLossClass H φ₀ ε))
    (hmeas : ∀ φ ∈ H, Measurable (advNormLoss φ φ₀ ε))
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let B := advLossSupBound H φ₀ ε
    B ≤ 2 * K ∧
    2 * populationRademacherComplexity (Fin n) P (advNormLossClass H φ₀ ε) +
        B * √(Real.log (1 / δ) / (2 * (n : ℝ))) ≤
      2 * populationRademacherComplexity (Fin n) P (advNormLossClass H φ₀ ε) +
        K * √(2 * Real.log (1 / δ) / (n : ℝ)) ∧
    1 - 2 * δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → EuclideanSpace ℝ (Fin k) |
        empiricalSupDiscrepancy P (advNormLossClass H φ₀ ε) x ≤
          2 * populationRademacherComplexity (Fin n) P (advNormLossClass H φ₀ ε) +
            B * √(Real.log (1 / δ) / (2 * (n : ℝ)))} := by
  have hBK : advLossSupBound H φ₀ ε ≤ 2 * K := sSup_advNormLoss_le_two_mul hε hK hφ hφ₀
  have hbddB : ∀ φ ∈ H, ∀ z, advNormLoss φ φ₀ ε z ≤ advLossSupBound H φ₀ ε := fun φ hφH z ↦
    (mem_advNormLossClass_Icc_advLossSupBound hε hφ hφ₀ _ ⟨φ, hφH, rfl⟩ z).2
  have hmain := generalization_gap_adversarial_of_bound P (advLossSupBound_nonneg H φ₀ ε) hBK
    hbddB hsep hmeas hn hδ hδ1
  exact ⟨hBK, hmain.1, hmain.2⟩

/-- Pointwise-over-`φ ∈ H` corollary of `generalization_gap_adversarial`:
with probability at least `1 - 2 * δ`, simultaneously for every `φ ∈ H`,
`|empiricalExpectation x (advNormLoss φ φ₀ ε) - ∫ z, advNormLoss φ φ₀ ε z ∂P|`
is bounded by both `2 * ℜ_n + B * √(log(1/δ)/(2n))` and `2 * ℜ_n + K * √(2 * log(1/δ) / n)`. -/
theorem generalization_gap_adversarial_pointwise {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (P : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure P]
    {H : Set (EuclideanSpace ℝ (Fin k) → Y)} {φ₀ : EuclideanSpace ℝ (Fin k) → Y}
    {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hφ : ∀ φ ∈ H, ∀ z, ‖φ z‖ ≤ K) (hφ₀ : ∀ z, ‖φ₀ z‖ ≤ K)
    (hsep : HasCountablePointwiseDense (advNormLossClass H φ₀ ε))
    (hmeas : ∀ φ ∈ H, Measurable (advNormLoss φ φ₀ ε))
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - 2 * δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → EuclideanSpace ℝ (Fin k) |
        ∀ φ ∈ H,
          |empiricalExpectation x (advNormLoss φ φ₀ ε) -
            ∫ z, advNormLoss φ φ₀ ε z ∂P| ≤
            2 * populationRademacherComplexity (Fin n) P (advNormLossClass H φ₀ ε) +
              advLossSupBound H φ₀ ε * √(Real.log (1 / δ) / (2 * (n : ℝ))) ∧
          |empiricalExpectation x (advNormLoss φ φ₀ ε) -
            ∫ z, advNormLoss φ φ₀ ε z ∂P| ≤
            2 * populationRademacherComplexity (Fin n) P (advNormLossClass H φ₀ ε) +
              K * √(2 * Real.log (1 / δ) / (n : ℝ))} := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨_, hrad_le, hprob⟩ :=
    generalization_gap_adversarial P hε hK hφ hφ₀ hsep hmeas hn hδ hδ1
  refine hprob.trans (measureReal_mono fun x hx φ hφH ↦ ?_)
  have hx' : empiricalSupDiscrepancy P (advNormLossClass H φ₀ ε) x ≤
      2 * populationRademacherComplexity (Fin n) P (advNormLossClass H φ₀ ε) +
        advLossSupBound H φ₀ ε * √(Real.log (1 / δ) / (2 * (n : ℝ))) := hx
  have hint : ∀ g ∈ advNormLossClass H φ₀ ε, Integrable g P := by
    rintro _ ⟨ψ, hψH, rfl⟩
    exact Integrable.of_bound (hmeas ψ hψH).aestronglyMeasurable (2 * K)
      (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le
        (abs_advNormLoss_le_two_mul hε (hφ ψ hψH) hφ₀ z))
  have hosc : ∀ g ∈ advNormLossClass H φ₀ ε, ∀ a b, |g a - g b| ≤ 2 * K := by
    rintro _ ⟨ψ, hψH, rfl⟩ a b
    have ha := advNormLoss_bounds_of_mem hε hφ hφ₀ ψ hψH a
    have hb := advNormLoss_bounds_of_mem hε hφ hφ₀ ψ hψH b
    dsimp only
    exact abs_le.mpr ⟨by linarith [ha.1, (abs_le.mp hb.2).2],
      by linarith [hb.1, (abs_le.mp ha.2).2]⟩
  have hdev : |empiricalExpectation x (advNormLoss φ φ₀ ε) -
      ∫ z, advNormLoss φ φ₀ ε z ∂P| ≤
      2 * populationRademacherComplexity (Fin n) P (advNormLossClass H φ₀ ε) +
        advLossSupBound H φ₀ ε * √(Real.log (1 / δ) / (2 * (n : ℝ))) :=
    (abs_sub_le_empiricalSupDiscrepancy
      (bddAbove_empiricalSupDiscrepancy_of_osc P hint hosc x)
      ⟨φ, hφH, rfl⟩).trans hx'
  exact ⟨hdev, hdev.trans hrad_le⟩

/-- Monotonicity of population Rademacher complexity under restriction `H_ρ ⊆ H`. -/
theorem populationRademacherComplexity_advNormLossClass_mono
    {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (P : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure P] (n : ℕ)
    {H_ρ H : Set (EuclideanSpace ℝ (Fin k) → Y)} {φ₀ : EuclideanSpace ℝ (Fin k) → Y}
    {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) (hsub : H_ρ ⊆ H)
    (hφ : ∀ φ ∈ H, ∀ z, ‖φ z‖ ≤ K) (hφ₀ : ∀ z, ‖φ₀ z‖ ≤ K)
    (hsep_ρ : HasCountablePointwiseDense (advNormLossClass H_ρ φ₀ ε))
    (hsep : HasCountablePointwiseDense (advNormLossClass H φ₀ ε))
    (hmeas : ∀ φ ∈ H, Measurable (advNormLoss φ φ₀ ε)) :
    populationRademacherComplexity (Fin n) P (advNormLossClass H_ρ φ₀ ε) ≤
      populationRademacherComplexity (Fin n) P (advNormLossClass H φ₀ ε) := by
  let ℒ_ρ := advNormLossClass H_ρ φ₀ ε
  let ℒ := advNormLossClass H φ₀ ε
  obtain ⟨ℒ₀_ρ, hsub₀_ρ, hcnt_ρ, hlim_ρ⟩ := hsep_ρ
  obtain ⟨ℒ₀, hsub₀, hcnt, hlim⟩ := hsep
  have hbd : ∀ g ∈ ℒ, ∀ z, |g z| ≤ 2 * K := by
    rintro _ ⟨φ, hφH, rfl⟩ z; exact abs_advNormLoss_le_two_mul hε (hφ φ hφH) hφ₀ z
  have hbd_ρ : ∀ g ∈ ℒ_ρ, ∀ z, |g z| ≤ 2 * K :=
    fun g hg z ↦ hbd g (advNormLossClass_mono hsub φ₀ ε hg) z
  have hmeas' : ∀ g ∈ ℒ, Measurable g := by
    rintro _ ⟨φ, hφH, rfl⟩; exact hmeas φ hφH
  have hmeas_ρ : ∀ g ∈ ℒ_ρ, Measurable g :=
    fun g hg ↦ hmeas' g (advNormLossClass_mono hsub φ₀ ε hg)
  have hint_ρ : Integrable (empiricalRademacherComplexity (κ := Fin n) ℒ₀_ρ)
      (Measure.pi fun _ : Fin n ↦ P) :=
    integrable_empiricalRademacherComplexity_of_bdd P hcnt_ρ
      (fun g hg ↦ hmeas_ρ g (hsub₀_ρ hg)) (mul_nonneg zero_le_two hK)
      (fun g hg ↦ hbd_ρ g (hsub₀_ρ hg))
  have hint : Integrable (empiricalRademacherComplexity (κ := Fin n) ℒ₀)
      (Measure.pi fun _ : Fin n ↦ P) :=
    integrable_empiricalRademacherComplexity_of_bdd P hcnt
      (fun g hg ↦ hmeas' g (hsub₀ hg)) (mul_nonneg zero_le_two hK)
      (fun g hg ↦ hbd g (hsub₀ hg))
  rw [populationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub₀_ρ hbd_ρ hlim_ρ,
    populationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub₀ hbd hlim,
    populationRademacherComplexity_def, populationRademacherComplexity_def]
  refine integral_mono hint_ρ hint fun x ↦ ?_
  rw [← empiricalRademacherComplexity_eq_of_pointwiseDense hsub₀_ρ hbd_ρ hlim_ρ x,
    ← empiricalRademacherComplexity_eq_of_pointwiseDense hsub₀ hbd hlim x]
  exact empiricalRademacherComplexity_mono (advNormLossClass_mono hsub φ₀ ε)
    ⟨2 * K, fun g hg i ↦ hbd g hg (x i)⟩

/-- Concrete nontrivial witness on `EuclideanSpace ℝ (Fin 2)` (`Y = ℝ`) with an uncountable
continuous parametric class `H` on `[0, 1]`, positive perturbation radius `ε = 1`, and a
symmetric two-point probability measure `P`, jointly verifying all hypotheses and non-vacuous
positive bounds of `generalization_gap_adversarial`. -/
theorem exists_generalization_gap_witness :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 2)))
      (H : Set (EuclideanSpace ℝ (Fin 2) → ℝ))
      (φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ε K B δ : ℝ) (n : ℕ),
      IsProbabilityMeasure P ∧ 0 ≤ ε ∧ 0 ≤ K ∧ 0 < n ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < 1 - 2 * δ ∧
      (∀ φ ∈ H, ∀ z, ‖φ z‖ ≤ K) ∧ (∀ z, ‖φ₀ z‖ ≤ K) ∧
      HasCountablePointwiseDense (advNormLossClass H φ₀ ε) ∧
      (∀ φ ∈ H, Measurable (advNormLoss φ φ₀ ε)) ∧
      (∀ g ∈ advNormLossClass H φ₀ ε, ∀ z, g z ∈ Set.Icc 0 B) ∧
      0 < B ∧ B ≤ 2 * K ∧
      0 < empiricalSupDiscrepancy P (advNormLossClass H φ₀ ε) (fun _ : Fin n ↦ 0) ∧
      1 - 2 * δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
        {x : Fin n → EuclideanSpace ℝ (Fin 2) |
          empiricalSupDiscrepancy P (advNormLossClass H φ₀ ε) x ≤
            2 * populationRademacherComplexity (Fin n) P (advNormLossClass H φ₀ ε) +
              B * √(Real.log (1 / δ) / (2 * (n : ℝ)))} := by
  let xNeg : EuclideanSpace ℝ (Fin 2) := !₂[-2, 0]
  let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac xNeg
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  let bump : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hbump_bounds : ∀ t, 0 ≤ bump t ∧ bump t ≤ 1 := fun t ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
  have hbump_mono : Monotone bump := fun _ _ h ↦
    max_le_max le_rfl (min_le_min le_rfl h)
  have hbump_cont : Continuous bump := continuous_const.max (continuous_const.min continuous_id)
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun c x ↦ c * bump (x 0)
  let H : Set (EuclideanSpace ℝ (Fin 2) → ℝ) := φ '' Set.Icc (0 : ℝ) 1
  let φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  have hadv_eq : ∀ {c : ℝ}, 0 ≤ c → ∀ x : EuclideanSpace ℝ (Fin 2),
      advNormLoss (φ c) φ₀ 1 x = c * bump (x 0 + 1) := by
    intro c hc x
    rw [advNormLoss_def]
    refine le_antisymm ?_ ?_
    · refine pointwiseAdvLoss_le (lInfBall_nonempty 2 zero_le_one) (φ c) φ₀ x fun δ hδ ↦ ?_
      have hδ0 : δ 0 ≤ 1 := (le_abs_self (δ 0)).trans (mem_lInfBall_iff.mp hδ 0)
      have hbm : bump (x 0 + δ 0) ≤ bump (x 0 + 1) :=
        hbump_mono (add_le_add_right hδ0 (x 0))
      have hnn : 0 ≤ c * bump (x 0 + δ 0) := mul_nonneg hc (hbump_bounds _).1
      rw [show φ c (x + δ) - φ₀ x = c * bump (x 0 + δ 0) from by simp [φ, φ₀],
        Real.norm_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left hbm hc
    · let δ₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
      have hδ₀ : δ₀ ∈ lInfBall 2 1 := mem_lInfBall_iff.mpr fun i ↦ by fin_cases i <;> norm_num [δ₀]
      have hbdd : BddAbove ((fun δ ↦ ‖φ c (x + δ) - φ₀ x‖) '' lInfBall 2 1) :=
        ⟨c * bump (x 0 + 1), by
          rintro _ ⟨δ, hδ, rfl⟩
          dsimp only
          have hbm : bump (x 0 + δ 0) ≤ bump (x 0 + 1) :=
            hbump_mono (add_le_add_right ((le_abs_self _).trans (mem_lInfBall_iff.mp hδ 0)) (x 0))
          have hnn : 0 ≤ c * bump (x 0 + δ 0) := mul_nonneg hc (hbump_bounds _).1
          rw [show φ c (x + δ) - φ₀ x = c * bump (x 0 + δ 0) from by simp [φ, φ₀],
            Real.norm_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left hbm hc⟩
      have hle := le_pointwiseAdvLoss (d := fun u v : ℝ ↦ ‖u - v‖) hbdd hδ₀
      have hval : ‖φ c (x + δ₀) - φ₀ x‖ = c * bump (x 0 + 1) := by
        have hnn : 0 ≤ c * bump (x 0 + 1) := mul_nonneg hc (hbump_bounds _).1
        have h0 : (x + δ₀) 0 = x 0 + 1 := by simp [δ₀]
        rw [show φ c (x + δ₀) - φ₀ x = c * bump (x 0 + 1) from by simp [φ, φ₀, h0],
          Real.norm_of_nonneg hnn]
      exact hval ▸ hle
  let Φ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun c x ↦ c * bump (x 0 + 1)
  have hclass : advNormLossClass H φ₀ 1 = Φ '' Set.Icc (0 : ℝ) 1 := by
    ext g
    simp only [mem_advNormLossClass_iff, mem_image, H, Φ]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨c, hc, (funext fun x ↦ hadv_eq hc.1 x).symm⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨φ c, ⟨c, hc, rfl⟩, funext fun x ↦ hadv_eq hc.1 x⟩
  have hsep : HasCountablePointwiseDense (advNormLossClass H φ₀ 1) := by
    rw [hclass]
    exact hasCountablePointwiseDense_image_of_continuous (Set.Icc (0 : ℝ) 1) Φ
      fun x ↦ continuous_id.mul continuous_const
  have hmeas : ∀ ψ ∈ H, Measurable (advNormLoss ψ φ₀ 1) := by
    rintro _ ⟨c, hc, rfl⟩
    rw [show advNormLoss (φ c) φ₀ 1 = Φ c from funext fun x ↦ hadv_eq hc.1 x]
    have hx0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    exact (continuous_const.mul (hbump_cont.comp (hx0.add continuous_const))).measurable
  have hφ_bd : ∀ ψ ∈ H, ∀ z, ‖ψ z‖ ≤ 1 := by
    rintro _ ⟨c, hc, rfl⟩ z
    have hnn : 0 ≤ c * bump (z 0) := mul_nonneg hc.1 (hbump_bounds _).1
    rw [show φ c z = c * bump (z 0) from rfl, Real.norm_of_nonneg hnn]
    exact (mul_le_mul hc.2 (hbump_bounds _).2 (hbump_bounds _).1 zero_le_one).trans_eq
      (one_mul 1)
  have hφ₀_bd : ∀ z, ‖φ₀ z‖ ≤ 1 := fun z ↦ by simp [φ₀]
  have hB_mem : ∀ g ∈ advNormLossClass H φ₀ 1, ∀ z, g z ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hclass]
    rintro _ ⟨c, hc, rfl⟩ z
    exact ⟨mul_nonneg hc.1 (hbump_bounds _).1,
      (mul_le_mul hc.2 (hbump_bounds _).2 (hbump_bounds _).1 zero_le_one).trans_eq (one_mul 1)⟩
  have hdisc_pos :
      0 < empiricalSupDiscrepancy P (advNormLossClass H φ₀ 1) (fun _ : Fin 2 ↦ 0) := by
    have hbdd_disc : BddAbove ((fun g ↦ |empiricalExpectation (fun _ : Fin 2 ↦ (0 :
        EuclideanSpace ℝ (Fin 2))) g - ∫ z, g z ∂P|) '' advNormLossClass H φ₀ 1) :=
      bddAbove_empiricalSupDiscrepancy_of_osc (B := 1) P
        (fun g hg ↦ by
          obtain ⟨ψ, hψ, rfl⟩ := (mem_advNormLossClass_iff).mp hg
          exact Integrable.of_bound (hmeas ψ hψ).aestronglyMeasurable 1
            (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le
              (abs_le.mpr ⟨by linarith [(hB_mem _ hg z).1], (hB_mem _ hg z).2⟩)))
        (fun g hg a b ↦ abs_le.mpr ⟨by linarith [(hB_mem g hg a).1, (hB_mem g hg b).2],
          by linarith [(hB_mem g hg a).2, (hB_mem g hg b).1]⟩)
        _
    have hmem1 : Φ 1 ∈ advNormLossClass H φ₀ 1 := by
      rw [hclass]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have hle := abs_sub_le_empiricalSupDiscrepancy hbdd_disc hmem1
    have hemp1 : empiricalExpectation (fun _ : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 2))) (Φ 1) =
        1 := by
      rw [empiricalExpectation_const_sample]
      simp [Φ, bump]
    have hint1 : ∫ z, Φ 1 z ∂P = 2⁻¹ := by
      have hint_d0 : Integrable (Φ 1) (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) :=
        integrable_dirac (by norm_num [Φ, bump])
      have hint_dx : Integrable (Φ 1) (Measure.dirac xNeg) :=
        integrable_dirac (by norm_num [Φ, bump, xNeg])
      have hfin : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := by simp
      rw [integral_add_measure (hint_d0.smul_measure hfin) (hint_dx.smul_measure hfin),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      have h0 : Φ 1 (0 : EuclideanSpace ℝ (Fin 2)) = 1 := by simp [Φ, bump]
      have hneg : Φ 1 xNeg = 0 := by simp [Φ, bump, xNeg]
      rw [h0, hneg]
      norm_num
    rw [hemp1, hint1] at hle
    linarith [hle, show (0 : ℝ) < |1 - (2 : ℝ)⁻¹| by norm_num]
  have hprob := measureReal_empiricalSupDiscrepancy_le_two_mul_rad_ge P
    (n := 2) (by decide) hsep (by rintro _ ⟨ψ, hψ, rfl⟩; exact hmeas ψ hψ)
    zero_le_one hB_mem (δ := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)
  exact ⟨P, H, φ₀, 1, 1, 1, 4⁻¹, 2, hP, zero_le_one, zero_le_one, by decide, by norm_num,
    by norm_num, by norm_num, hφ_bd, hφ₀_bd, hsep, hmeas, hB_mem, zero_lt_one, by norm_num,
    hdisc_pos, hprob⟩

end AppendixE

/-! ### 4. Cosine Similarity Deviation Bound and Sharpness Witness (Appendix F) -/
section CosineSimilarity

/-- Cosine similarity $S_C(u, v) = \cos(\angle(u, v))$ in a real inner product space. -/
def cosSim {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) : ℝ :=
  Real.cos (InnerProductGeometry.angle u v)

/-- Definitional expansion of `cosSim`. -/
lemma cosSim_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    cosSim u v = Real.cos (InnerProductGeometry.angle u v) := by rfl

/-- Inner-product ratio formula `cosSim u v = ⟪u, v⟫ / (‖u‖ * ‖v‖)`. -/
theorem cosSim_eq_inner_div {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) :
    cosSim u v = ⟪u, v⟫ / (‖u‖ * ‖v‖) :=
  InnerProductGeometry.cos_angle u v

/-- Symmetry of cosine similarity. -/
theorem cosSim_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    cosSim u v = cosSim v u := by
  simp only [cosSim_def, InnerProductGeometry.angle_comm]

/-- Cosine similarity has absolute value at most `1`. -/
theorem abs_cosSim_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : |cosSim u v| ≤ 1 :=
  Real.abs_cos_le_one _

/-- Helper norm-difference bound between normalized vectors:
$\|u / \|u\| - \hat u / \|\hat u\|\| \le 2 \|u - \hat u\| / \|u\|$. -/
theorem norm_inv_smul_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u u_hat : E} (hu : u ≠ 0) (hu_hat : u_hat ≠ 0) :
    ‖‖u‖⁻¹ • u - ‖u_hat‖⁻¹ • u_hat‖ ≤ 2 * ‖u - u_hat‖ / ‖u‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hu_hat_pos : 0 < ‖u_hat‖ := norm_pos_iff.mpr hu_hat
  have hdecomp : ‖u‖⁻¹ • u - ‖u_hat‖⁻¹ • u_hat =
      ‖u‖⁻¹ • (u - u_hat) + (‖u‖⁻¹ - ‖u_hat‖⁻¹) • u_hat := by
    rw [smul_sub, sub_smul]; abel
  have h1 : ‖‖u‖⁻¹ • (u - u_hat)‖ = ‖u - u_hat‖ / ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_eq_div]
  have h2 : ‖(‖u‖⁻¹ - ‖u_hat‖⁻¹) • u_hat‖ ≤ ‖u - u_hat‖ / ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hinv : |‖u‖⁻¹ - ‖u_hat‖⁻¹| * ‖u_hat‖ = |‖u_hat‖ - ‖u‖| / ‖u‖ := by
      rw [inv_sub_inv hu_pos.ne' hu_hat_pos.ne', abs_div,
        abs_of_pos (mul_pos hu_pos hu_hat_pos)]
      field_simp [hu_pos.ne', hu_hat_pos.ne']
    rw [hinv]
    exact div_le_div_of_nonneg_right
      ((abs_norm_sub_norm_le u_hat u).trans_eq (norm_sub_rev u_hat u)) hu_pos.le
  calc ‖‖u‖⁻¹ • u - ‖u_hat‖⁻¹ • u_hat‖
      = ‖‖u‖⁻¹ • (u - u_hat) + (‖u‖⁻¹ - ‖u_hat‖⁻¹) • u_hat‖ := by rw [hdecomp]
    _ ≤ ‖‖u‖⁻¹ • (u - u_hat)‖ + ‖(‖u‖⁻¹ - ‖u_hat‖⁻¹) • u_hat‖ := norm_add_le _ _
    _ ≤ ‖u - u_hat‖ / ‖u‖ + ‖u - u_hat‖ / ‖u‖ := add_le_add (h1.le) h2
    _ = 2 * ‖u - u_hat‖ / ‖u‖ := by ring

/-- Appendix F key inequality: for nonzero `u`, `u_hat`, `v`,
$|S_C(u, v) - S_C(\hat u, v)| \le 2 \|u - \hat u\| / \|u\|$. -/
theorem abs_cosSim_sub_le_two_mul_norm_div {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u u_hat v : E} (hu : u ≠ 0) (hu_hat : u_hat ≠ 0) (hv : v ≠ 0) :
    |cosSim u v - cosSim u_hat v| ≤ 2 * ‖u - u_hat‖ / ‖u‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv_unit : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne']
  have hinner : cosSim u v - cosSim u_hat v =
      ⟪‖v‖⁻¹ • v, ‖u‖⁻¹ • u - ‖u_hat‖⁻¹ • u_hat⟫ := by
    rw [cosSim_eq_inner_div, cosSim_eq_inner_div, inner_sub_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_smul_right, real_inner_comm v u,
      real_inner_comm v u_hat]
    simp only [starRingEnd_apply, star_trivial]
    field_simp [hv_pos.ne', (norm_pos_iff.mpr hu).ne', (norm_pos_iff.mpr hu_hat).ne']
  calc |cosSim u v - cosSim u_hat v|
      = |⟪‖v‖⁻¹ • v, ‖u‖⁻¹ • u - ‖u_hat‖⁻¹ • u_hat⟫| := by rw [hinner]
    _ ≤ ‖‖v‖⁻¹ • v‖ * ‖‖u‖⁻¹ • u - ‖u_hat‖⁻¹ • u_hat‖ := abs_real_inner_le_norm _ _
    _ = ‖‖u‖⁻¹ • u - ‖u_hat‖⁻¹ • u_hat‖ := by rw [hv_unit, one_mul]
    _ ≤ 2 * ‖u - u_hat‖ / ‖u‖ := norm_inv_smul_sub_le hu hu_hat

/-- Proposition F.2 (Appendix F): if $\|\hat u - u\|^2 \le \rho \|u\|^2$ for some $\rho \in [0, 1)$
with $u \ne 0$ and $v \ne 0$, then $\hat u \ne 0$ and
$|S_C(u, v) - S_C(\hat u, v)| \le 2 \sqrt{\rho}$. -/
theorem cosine_similarity_deviation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u u_hat v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hball : ‖u_hat - u‖ ^ 2 ≤ ρ * ‖u‖ ^ 2) :
    u_hat ≠ 0 ∧ |cosSim u v - cosSim u_hat v| ≤ 2 * √ρ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hu_hat : u_hat ≠ 0 := by
    intro hzero
    rw [hzero, zero_sub, norm_neg] at hball
    have h1 : 1 ≤ ρ := (le_mul_iff_one_le_left (sq_pos_of_pos hu_pos)).mp hball
    linarith
  have hnorm_le : ‖u - u_hat‖ ≤ √ρ * ‖u‖ := by
    have hsq : ‖u - u_hat‖ ^ 2 ≤ ρ * ‖u‖ ^ 2 := by simpa only [norm_sub_rev] using hball
    calc ‖u - u_hat‖ = √(‖u - u_hat‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(ρ * ‖u‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = √ρ * ‖u‖ := by rw [Real.sqrt_mul hρ₀, Real.sqrt_sq hu_pos.le]
  have hdiv_le : 2 * ‖u - u_hat‖ / ‖u‖ ≤ 2 * √ρ := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hu_pos).mpr hnorm_le) zero_le_two
  exact ⟨hu_hat, (abs_cosSim_sub_le_two_mul_norm_div hu hu_hat hv).trans hdiv_le⟩

/-- Encoder specialization of `cosine_similarity_deviation` under LORE's pointwise squared-$\ell_2$
fidelity constraint `sqL2Dist (φ x) (φ₀ x) ≤ ρ * sqL2Margin φ₀ x`. -/
theorem cosine_similarity_deviation_encoder {X E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ φ₀ : X → E} {x : X} {v : E} {ρ : ℝ}
    (hφ₀ : φ₀ x ≠ 0) (hv : v ≠ 0) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hfid : sqL2Dist (φ x) (φ₀ x) ≤ ρ * sqL2Margin φ₀ x) :
    φ x ≠ 0 ∧ |cosSim (φ₀ x) v - cosSim (φ x) v| ≤ 2 * √ρ :=
  cosine_similarity_deviation hφ₀ hv hρ₀ hρ₁ (by simpa [sqL2Dist_def, sqL2Margin_def] using hfid)

/-- Almost-everywhere corollary for encoders in
`fidelityClass μ sqL2Dist φ₀ (sqL2Margin φ₀) ρ H`. -/
theorem cosine_similarity_deviation_of_mem_fidelityClass {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}
    {φ φ₀ : X → E} {H : Set (X → E)} {v : E} {ρ : ℝ}
    (hv : v ≠ 0) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hmem : φ ∈ fidelityClass μ sqL2Dist φ₀ (sqL2Margin φ₀) ρ H) :
    ∀ᵐ x ∂μ, φ₀ x ≠ 0 → φ x ≠ 0 ∧ |cosSim (φ₀ x) v - cosSim (φ x) v| ≤ 2 * √ρ :=
  (mem_fidelityClass_iff.mp hmem).2.mono fun _ hx hφ₀ ↦
    cosine_similarity_deviation_encoder hφ₀ hv hρ₀ hρ₁ hx

/-- Concrete sharpness and non-vacuity witness in `EuclideanSpace ℝ (Fin 2)`:
for any `ρ ∈ (0, 1)`, `u = (1, 0)`, `v = (0, 1)`, and `u_hat = (1 - ρ, √(ρ * (1 - ρ)))`
satisfy `‖u_hat - u‖ ^ 2 = ρ * ‖u‖ ^ 2` and `|cosSim u v - cosSim u_hat v| = √ρ > 0`. -/
theorem exists_cosine_similarity_witness {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ u u_hat v : EuclideanSpace ℝ (Fin 2),
      u ≠ 0 ∧ u_hat ≠ 0 ∧ v ≠ 0 ∧
      ‖u_hat - u‖ ^ 2 = ρ * ‖u‖ ^ 2 ∧
      |cosSim u v - cosSim u_hat v| = √ρ ∧
      0 < |cosSim u v - cosSim u_hat v| := by
  have hρ₀ : 0 < ρ := hρ.1
  have hρ₁ : ρ < 1 := hρ.2
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  let u : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let v : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let u_hat : EuclideanSpace ℝ (Fin 2) := !₂[1 - ρ, √(ρ * (1 - ρ))]
  have hu_sq : ‖u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [u]
  have hu_norm : ‖u‖ = 1 := by
    refine (sq_eq_one_iff.mp hu_sq).resolve_right ?_
    linarith [norm_nonneg u]
  have hu_ne : u ≠ 0 := by intro h; simp [h] at hu_norm
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [v]
  have hv_norm : ‖v‖ = 1 := by
    refine (sq_eq_one_iff.mp hv_sq).resolve_right ?_
    linarith [norm_nonneg v]
  have hv_ne : v ≠ 0 := by intro h; simp [h] at hv_norm
  have hu_hat_sq : ‖u_hat‖ ^ 2 = 1 - ρ := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [u_hat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Real.sq_sqrt (mul_nonneg hρ₀.le h1mρ.le)]
    ring
  have hu_hat_norm : ‖u_hat‖ = √(1 - ρ) := by
    rw [← Real.sqrt_sq (norm_nonneg u_hat), hu_hat_sq]
  have hu_hat_ne : u_hat ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow two_ne_zero] at hu_hat_sq
    linarith
  have hdiff_sq : ‖u_hat - u‖ ^ 2 = ρ * ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hu_sq, mul_one]
    simp only [PiLp.sub_apply, u_hat, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_zero]
    rw [Real.sq_sqrt (mul_nonneg hρ₀.le h1mρ.le)]
    ring
  have hcos_uv : cosSim u v = 0 := by
    rw [cosSim_eq_inner_div, PiLp.inner_apply, Fin.sum_univ_two]
    simp [u, v]
  have hcos_uhat_v : cosSim u_hat v = √ρ := by
    rw [cosSim_eq_inner_div, PiLp.inner_apply, Fin.sum_univ_two, hu_hat_norm, hv_norm, mul_one]
    simp only [u_hat, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial, zero_mul, one_mul, zero_add]
    rw [Real.sqrt_mul hρ₀.le, mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr h1mρ)]
  have hdev : |cosSim u v - cosSim u_hat v| = √ρ := by
    rw [hcos_uv, hcos_uhat_v, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg ρ)]
  exact ⟨u, u_hat, v, hu_ne, hu_hat_ne, hv_ne, hdiff_sq, hdev,
    hdev ▸ Real.sqrt_pos.mpr hρ₀⟩

end CosineSimilarity

end Papers.arxiv_2505_18884
