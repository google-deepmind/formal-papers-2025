module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Casals, Kenton Ke, "Boundedness
   criteria for real quivers of rank 3", arXiv:2505.16955 (v3),
   https://arxiv.org/abs/2505.16955, DOI: https://doi.org/10.5802/alco.481. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16955.GeodesicReflectionOrbit
public import Papers.arxiv_2505_16955.MutationCyclicRealization

/-!
# Geodesic Reflection Realizations (`[FT2017, Theorem 4.4 and Lemma 5.4]`)

Proves from first principles under standard Lean axioms the spherical, Euclidean, and hyperbolic
geodesic reflection realizations and their quiver-level boundedness/unboundedness consequences in
Section 3 (`main.tex` lines 668--722) of `arXiv:2505.16955v3`, without importing the analytical
`MainCriteria` module:

1. **Spherical, Euclidean, and hyperbolic realizations (`[FT2017, Theorem 4.4]`)**:
   - Case 1 ($S^2$, `markovConstant B < 4`):
     `exists_spherical_realization_of_markovConstant_lt_four` and
     `isMutationBounded_of_markovConstant_lt_four_geometric` (`B.mutationClassNorm ≤ 2`).
   - Case 2 ($\mathbb{E}^2$, `markovConstant B = 4`):
     `exists_euclidean_realization_of_markovConstant_eq_four` and
     `isMutationBounded_of_markovConstant_eq_four_geometric` (`B.mutationClassNorm ≤ 2`).
   - Case 3 ($\mathbb{H}^2$, `4 < markovConstant B`):
     `exists_hyperbolic_geodesic_realization_of_four_lt_markovConstant`, realizing `B` by three
     linearly independent spacelike unit normals in `ℝ × EuclideanSpace ℝ (Fin 2)`.
2. **Steps 3(a), 3(b), Case 3 geometric unboundedness, and `[FT2017, Lemma 5.4]`**:
   - `not_isMutationBounded_of_ultraparallel_realization`: Step 3(a) disjoint-geodesic realization
     implies `¬ B.IsMutationBounded`.
   - `not_isMutationBounded_of_irrational_angle_realization`: Step 3(b) irrational-angle triangle
     realization reduces to Step 3(a) and implies `¬ B.IsMutationBounded`.
   - `not_isMutationBounded_of_four_lt_markovConstant_geometric`: Case 3 complete geometric
     unboundedness (`4 < markovConstant B → ¬ B.IsMutationBounded`) via orbit reachability of an
     ultraparallel geodesic pair and Step 3(a).
   - `not_isMutationFinite_of_four_lt_markovConstant`: `[FT2017, Lemma 5.4]` deduced from
     Case 3 unboundedness via `IsMutationFinite.isMutationBounded`.

## Main declarations

- `Papers.arxiv_2505_16955.exists_spherical_realization_of_markovConstant_lt_four`,
  `Papers.arxiv_2505_16955.isMutationBounded_of_markovConstant_lt_four_geometric`
- `Papers.arxiv_2505_16955.exists_euclidean_realization_of_markovConstant_eq_four`,
  `Papers.arxiv_2505_16955.isMutationBounded_of_markovConstant_eq_four_geometric`
- `Papers.arxiv_2505_16955.exists_hyperbolic_geodesic_realization_of_four_lt_markovConstant`
- `Papers.arxiv_2505_16955.not_isMutationBounded_of_ultraparallel_realization`,
  `Papers.arxiv_2505_16955.not_isMutationBounded_of_irrational_angle_realization`,
  `Papers.arxiv_2505_16955.not_isMutationBounded_of_four_lt_markovConstant_geometric`,
  `Papers.arxiv_2505_16955.not_isMutationFinite_of_four_lt_markovConstant`

## Source correspondence

- `main.tex` lines 668--722 (`[FT2017, Theorem 4.4 and Lemma 5.4]`, Cases 1--3,
  Steps 3(a)--(c)).

## Formalization Notes

See `Papers/arxiv_2505_16955/GeometricRealization.lean`,
`Papers/arxiv_2505_16955/Step3cAndGeometricMain.lean`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_16955

open Filter Matrix Set TauCeti TauCeti.Hyperboloid
open scoped ENNReal RealInnerProductSpace Topology

private lemma norm_eq_one_of_inner_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (hu : ⟪u, u⟫ = 1) : ‖u‖ = 1 := by
  nlinarith [norm_nonneg u, real_inner_self_eq_norm_sq u]

private lemma exists_acyclic_normal_form_of_isMutationAcyclic
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hacyc : B.IsMutationAcyclic) :
    ∃ (B₀ : Matrix (Fin 3) (Fin 3) ℝ) (_ : B₀ ∈ B.orderedMutationClass) (σ : Fin 3 ≃ Fin 3)
      (p q r : ℝ), 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ B₀.submatrix σ σ = acyclicQuiverMatrix p q r ∧
      acyclicMarkov p q r = markovConstant B := by
  obtain ⟨B₀, hB₀_mem, hB₀_acyc⟩ := isMutationAcyclic_def B |>.mp hacyc
  have hB₀_skew : B₀ᵀ = -B₀ := skewSymm_of_mem_orderedMutationClass hB hB₀_mem
  obtain ⟨σ, p, q, r, hp, hq, hr, hsub⟩ :=
    exists_submatrix_eq_acyclicQuiverMatrix_of_isAcyclic hB₀_skew hB₀_acyc
  have hmc : acyclicMarkov p q r = markovConstant B := by
    rw [← markovConstant_of_mem_orderedMutationClass hB hB₀_mem,
      ← markovConstant_submatrix_equiv hB₀_skew σ, hsub,
      markovConstant_of_isAcyclic (isAcyclicWeightedQuiver_acyclicQuiverMatrix hp hr q),
      acyclicQuiverMatrix_zero_one, acyclicQuiverMatrix_one_two, acyclicQuiverMatrix_two_zero,
      abs_neg, abs_of_nonneg hp, abs_of_nonneg hq, abs_of_nonneg hr]
  exact ⟨B₀, hB₀_mem, σ, p, q, r, hp, hq, hr, hsub, hmc⟩

/-- `[FT2017, Theorem 4.4]` Case 1 ($S^2$, `main.tex` line 676): every mutation-acyclic
skew-symmetric `3 × 3` real quiver with `markovConstant B < 4` is realized by three linearly
independent unit normals on $S^2 \subset \mathbb{R}^3$, and every `B' ∈ B.orderedMutationClass` is
realized along `unitReflectAtWord`. -/
theorem exists_spherical_realization_of_markovConstant_lt_four
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hacyc : B.IsMutationAcyclic)
    (hC : markovConstant B < 4) :
    ∃ U : Fin 3 → EuclideanSpace ℝ (Fin 3),
      (∀ i, ‖U i‖ = 1) ∧ LinearIndependent ℝ U ∧ IsInnerQuiverRealization U B ∧
        ∀ B' ∈ B.orderedMutationClass, ∃ w : List (Fin 3 × Fin 3),
          IsInnerQuiverRealization (unitReflectAtWord U w) B' := by
  obtain ⟨B₀, hB₀_mem, σ, p, q, r, hp, hq, hr, hsub, hmc⟩ :=
    exists_acyclic_normal_form_of_isMutationAcyclic hB hacyc
  have hCpqr : acyclicMarkov p q r < 4 := hmc ▸ hC
  have hp_lt2 : p ^ 2 < 4 := by
    rw [acyclicMarkov_def] at hCpqr; nlinarith [mul_nonneg (mul_nonneg hp hq) hr]
  set s := Real.sqrt (1 - p ^ 2 / 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 - p ^ 2 / 4 := Real.sq_sqrt (by linarith)
  set y₂ := (-q / 2 - p * r / 4) / s
  have hz_pos : 0 < (4 - acyclicMarkov p q r) / (4 * s ^ 2) :=
    div_pos (by linarith) (by positivity)
  set z₂ := Real.sqrt ((4 - acyclicMarkov p q r) / (4 * s ^ 2))
  have hz_sq : z₂ ^ 2 = (4 - acyclicMarkov p q r) / (4 * s ^ 2) := Real.sq_sqrt hz_pos.le
  let u₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let u₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-p / 2, s, 0]
  let u₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-r / 2, y₂, z₂]
  let V₀ : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![u₀, u₁, u₂]
  have hu0 : ⟪u₀, u₀⟫ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [u₀]
  have hu1 : ⟪u₁, u₁⟫ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [u₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.inner_apply, conj_trivial]
    nlinarith [hs_sq]
  have hu2 : ⟪u₂, u₂⟫ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [u₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.inner_apply, conj_trivial]
    have hcalc : (-r / 2) * (-r / 2) + y₂ * y₂ + z₂ ^ 2 = 1 := by
      dsimp only [y₂]; rw [hz_sq]; field_simp [hs_pos.ne']; rw [hs_sq, acyclicMarkov_def]; ring
    nlinarith [hcalc]
  have hi01 : 2 * ⟪u₀, u₁⟫ = -p := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [u₀, u₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.inner_apply, conj_trivial]; ring
  have hi20 : 2 * ⟪u₂, u₀⟫ = -r := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [u₀, u₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.inner_apply, conj_trivial]; ring
  have hi12 : 2 * ⟪u₁, u₂⟫ = -q := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [u₁, u₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.inner_apply, conj_trivial]
    dsimp only [y₂]; field_simp [hs_pos.ne']; ring
  have hreal_A : IsInnerQuiverRealization V₀ (acyclicQuiverMatrix p q r) :=
    isInnerQuiverRealization_acyclicQuiverMatrix hp hq hr hu0 hu1 hu2 hi01 hi12 hi20
  have hli_V₀ : LinearIndependent ℝ V₀ := by
    refine (cyclicMarkov_two_inner_lt_four_iff_linearIndependent
      (norm_eq_one_of_inner_self hu0) (norm_eq_one_of_inner_self hu1)
      (norm_eq_one_of_inner_self hu2)).mp ?_
    rw [hi01, hi12, hi20, show cyclicMarkov (-p) (-q) (-r) = acyclicMarkov p q r by
      rw [cyclicMarkov_def, acyclicMarkov_def]; ring]
    exact hCpqr
  obtain ⟨w₀, hw₀_ne, hw₀_real, horb⟩ :=
    transport_inner_acyclic_realization hB hB₀_mem σ hsub hreal_A
  let U := unitReflectAtWord (V₀ ∘ σ.symm) w₀
  have hU_norm : ∀ i, ‖U i‖ = 1 := hw₀_real.norm_eq_one
  have hU_li : LinearIndependent ℝ U := by
    rw [show U = formReflectAtWord (fun x y ↦ ⟪x, y⟫) (V₀ ∘ σ.symm) w₀ from
      (formReflectAtWord_inner_eq _ _).symm]
    exact linearIndependent_formReflectAtWord _ (hli_V₀.comp _ σ.symm.injective) w₀ hw₀_ne
  exact ⟨U, hU_norm, hU_li, hw₀_real, horb⟩

/-- Case 1 geometric boundedness (`main.tex` line 676): via spherical unit-normal realization on
$S^2$, every mutation-acyclic skew-symmetric rank-3 real quiver with `markovConstant B < 4` has
`B.mutationClassNorm ≤ 2` and `B.IsMutationBounded`. -/
theorem isMutationBounded_of_markovConstant_lt_four_geometric
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hacyc : B.IsMutationAcyclic)
    (hC : markovConstant B < 4) :
    B.mutationClassNorm ≤ 2 ∧ B.IsMutationBounded := by
  obtain ⟨U, hU_norm, _, _, horb⟩ :=
    exists_spherical_realization_of_markovConstant_lt_four hB hacyc hC
  have hle : B.mutationClassNorm ≤ ENNReal.ofReal 2 :=
    (mutationClassNorm_le_ofReal_iff (by norm_num)).mpr fun B' hB' ↦ by
      obtain ⟨w, hw⟩ := horb B' hB'
      exact quiverNorm_le_two_of_isInnerQuiverRealization
        (skewSymm_of_mem_orderedMutationClass hB hB') hw.norm_eq_one hw
  have hle2 : B.mutationClassNorm ≤ 2 := by simpa using hle
  exact ⟨hle2, isMutationBounded_def B |>.mpr (lt_of_le_of_lt hle2 (by norm_num))⟩

/-- `[FT2017, Theorem 4.4]` Case 2 ($\mathbb{E}^2$, `main.tex` line 678): every mutation-acyclic
skew-symmetric `3 × 3` real quiver with `markovConstant B = 4` is realized by unit normals in
`EuclideanSpace ℝ (Fin 2)`, and every `B' ∈ B.orderedMutationClass` is realized along
`unitReflectAtWord`. -/
theorem exists_euclidean_realization_of_markovConstant_eq_four
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hacyc : B.IsMutationAcyclic)
    (hC : markovConstant B = 4) :
    ∃ U : Fin 3 → EuclideanSpace ℝ (Fin 2),
      (∀ i, ‖U i‖ = 1) ∧ IsInnerQuiverRealization U B ∧
        ∀ B' ∈ B.orderedMutationClass, ∃ w : List (Fin 3 × Fin 3),
          IsInnerQuiverRealization (unitReflectAtWord U w) B' := by
  obtain ⟨B₀, hB₀_mem, σ, p, q, r, hp, hq, hr, hsub, hmc⟩ :=
    exists_acyclic_normal_form_of_isMutationAcyclic hB hacyc
  have hCpqr : acyclicMarkov p q r = 4 := hmc.trans hC
  have hp_le2 : p ≤ 2 := by
    have hp_sq : p ^ 2 ≤ 4 := by
      rw [acyclicMarkov_def] at hCpqr; nlinarith [mul_nonneg (mul_nonneg hp hq) hr]
    nlinarith
  have hex_V₀ : ∃ V₀ : Fin 3 → EuclideanSpace ℝ (Fin 2),
      IsInnerQuiverRealization V₀ (acyclicQuiverMatrix p q r) := by
    rcases eq_or_lt_of_le hp_le2 with rfl | hp_lt2
    · have hq0 : q = 0 := by rw [acyclicMarkov_def] at hCpqr; nlinarith
      have hr0 : r = 0 := by rw [acyclicMarkov_def, hq0] at hCpqr; nlinarith
      subst hq0; subst hr0
      let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
      let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
      exact ⟨![u₀, u₁, u₂], isInnerQuiverRealization_acyclicQuiverMatrix hp hq hr
        (by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [u₀])
        (by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [u₁])
        (by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [u₂])
        (by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [u₀, u₁])
        (by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [u₁, u₂])
        (by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [u₂, u₀])⟩
    · set s := Real.sqrt (1 - p ^ 2 / 4)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
      have hs_sq : s ^ 2 = 1 - p ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
      set y₂ := (-q / 2 - p * r / 4) / s
      let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-p / 2, s]
      let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-r / 2, y₂]
      have hu0 : ⟪u₀, u₀⟫ = 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [u₀]
      have hu1 : ⟪u₁, u₁⟫ = 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [u₁, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
        nlinarith [hs_sq]
      have hu2 : ⟪u₂, u₂⟫ = 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [u₂, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
        dsimp only [y₂]; field_simp [hs_pos.ne']; rw [hs_sq]
        rw [acyclicMarkov_def] at hCpqr; linarith
      have hi01 : 2 * ⟪u₀, u₁⟫ = -p := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [u₀, u₁, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
          conj_trivial]; ring
      have hi20 : 2 * ⟪u₂, u₀⟫ = -r := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [u₀, u₂, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
          conj_trivial]; ring
      have hi12 : 2 * ⟪u₁, u₂⟫ = -q := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [u₁, u₂, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
          conj_trivial]
        dsimp only [y₂]; field_simp [hs_pos.ne']; ring
      exact ⟨![u₀, u₁, u₂],
        isInnerQuiverRealization_acyclicQuiverMatrix hp hq hr hu0 hu1 hu2 hi01 hi12 hi20⟩
  obtain ⟨V₀, hreal_A⟩ := hex_V₀
  obtain ⟨w₀, _, hw₀_real, horb⟩ :=
    transport_inner_acyclic_realization hB hB₀_mem σ hsub hreal_A
  exact ⟨unitReflectAtWord (V₀ ∘ σ.symm) w₀, hw₀_real.norm_eq_one, hw₀_real, horb⟩

/-- Case 2 geometric boundedness (`main.tex` line 678): via Euclidean unit-normal realization in
$\mathbb{E}^2$, every mutation-acyclic skew-symmetric rank-3 real quiver with
`markovConstant B = 4` has `B.mutationClassNorm ≤ 2` and `B.IsMutationBounded`. -/
theorem isMutationBounded_of_markovConstant_eq_four_geometric
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hacyc : B.IsMutationAcyclic)
    (hC : markovConstant B = 4) :
    B.mutationClassNorm ≤ 2 ∧ B.IsMutationBounded := by
  obtain ⟨_, _, _, horb⟩ := exists_euclidean_realization_of_markovConstant_eq_four hB hacyc hC
  have hle : B.mutationClassNorm ≤ ENNReal.ofReal 2 :=
    (mutationClassNorm_le_ofReal_iff (by norm_num)).mpr fun B' hB' ↦ by
      obtain ⟨_, hw⟩ := horb B' hB'
      exact quiverNorm_le_two_of_isInnerQuiverRealization
        (skewSymm_of_mem_orderedMutationClass hB hB') hw.norm_eq_one hw
  have hle2 : B.mutationClassNorm ≤ 2 := by simpa using hle
  exact ⟨hle2, isMutationBounded_def B |>.mpr (lt_of_le_of_lt hle2 (by norm_num))⟩

/-- `[FT2017, Theorem 4.4]` Case 3 ($\mathbb{H}^2$, `main.tex` line 680): every skew-symmetric
`3 × 3` real quiver with `4 < markovConstant B` is mutation-acyclic and is realized by three
linearly independent spacelike unit normals in `ℝ × EuclideanSpace ℝ (Fin 2)`, with full orbit
correspondence along `spacelikeReflectAtWord`. -/
theorem exists_hyperbolic_geodesic_realization_of_four_lt_markovConstant
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hC : 4 < markovConstant B) :
    B.IsMutationAcyclic ∧
      ∃ U : Fin 3 → ℝ × EuclideanSpace ℝ (Fin 2),
        (∀ i, IsSpacelikeUnit (U i)) ∧ LinearIndependent ℝ U ∧ IsLorentzQuiverRealization U B ∧
          ∀ B' ∈ B.orderedMutationClass, ∃ w : List (Fin 3 × Fin 3),
            IsLorentzQuiverRealization (spacelikeReflectAtWord U w) B' := by
  have hacyc : B.IsMutationAcyclic := by
    by_contra hn
    linarith [(markovConstant_le_four_and_two_le_minWeight_of_not_isMutationAcyclic hB hn).1]
  refine ⟨hacyc, ?_⟩
  obtain ⟨B₀, hB₀_mem, σ, p, q, r, hp, hq, hr, hsub, hmc⟩ :=
    exists_acyclic_normal_form_of_isMutationAcyclic hB hacyc
  have hCpqr : 4 < acyclicMarkov p q r := hmc.symm ▸ hC
  let u₀ : ℝ × EuclideanSpace ℝ (Fin 2) := (0, WithLp.toLp 2 ![1, 0])
  have hu0 : lorentzForm u₀ u₀ = 1 := by
    rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [u₀]
  have hex_pair : ∃ u₁ u₂ : ℝ × EuclideanSpace ℝ (Fin 2),
      lorentzForm u₁ u₁ = 1 ∧ lorentzForm u₂ u₂ = 1 ∧
        2 * lorentzForm u₀ u₁ = -p ∧ 2 * lorentzForm u₁ u₂ = -q ∧ 2 * lorentzForm u₂ u₀ = -r := by
    rcases lt_trichotomy p 2 with hp_lt | rfl | hp_gt
    · set s := Real.sqrt (1 - p ^ 2 / 4)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
      have hs_sq : s ^ 2 = 1 - p ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
      set y₂ := (-q / 2 - p * r / 4) / s
      have ht_pos : 0 < (acyclicMarkov p q r - 4) / (4 * s ^ 2) :=
        div_pos (by linarith) (by positivity)
      set t₂ := Real.sqrt ((acyclicMarkov p q r - 4) / (4 * s ^ 2))
      have ht_sq : t₂ ^ 2 = (acyclicMarkov p q r - 4) / (4 * s ^ 2) := Real.sq_sqrt ht_pos.le
      refine ⟨(0, WithLp.toLp 2 ![-p / 2, s]), (t₂, WithLp.toLp 2 ![-r / 2, y₂]), ?_, ?_, ?_, ?_,
        ?_⟩
      · rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
        nlinarith [hs_sq]
      · rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
        have hcalc : (-r / 2) * (-r / 2) + y₂ * y₂ - t₂ ^ 2 = 1 := by
          dsimp only [y₂]; rw [ht_sq]; field_simp [hs_pos.ne']; rw [hs_sq, acyclicMarkov_def]; ring
        nlinarith [hcalc]
      · rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [u₀, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
          conj_trivial]; ring
      · rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
        dsimp only [y₂]; field_simp [hs_pos.ne']; ring
      · rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [u₀, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
          conj_trivial]; ring
    · have hqr_pos : 0 < q + r := by rw [acyclicMarkov_def] at hCpqr; nlinarith
      set d := q + r
      set y₂ := (r ^ 2 / 2 - 2) / (2 * d) - d / 4
      set t₂ := (r ^ 2 / 2 - 2) / (2 * d) + d / 4
      refine ⟨(1, WithLp.toLp 2 ![-1, 1]), (t₂, WithLp.toLp 2 ![-r / 2, y₂]), ?_, ?_, ?_, ?_, ?_⟩
      · rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp
      · rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
        dsimp only [y₂, t₂]; field_simp [hqr_pos.ne']; ring
      · rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [u₀]
      · rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
        dsimp only [y₂, t₂, d]; ring
      · rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [u₀, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
          conj_trivial]; ring
    · set s := Real.sqrt (p ^ 2 / 4 - 1)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
      have hs_sq : s ^ 2 = p ^ 2 / 4 - 1 := Real.sq_sqrt (by nlinarith)
      set t₂ := (q / 2 + p * r / 4) / s
      have hy_pos : 0 < (acyclicMarkov p q r - 4) / (4 * s ^ 2) :=
        div_pos (by linarith) (by positivity)
      set y₂ := Real.sqrt ((acyclicMarkov p q r - 4) / (4 * s ^ 2))
      have hy_sq : y₂ ^ 2 = (acyclicMarkov p q r - 4) / (4 * s ^ 2) := Real.sq_sqrt hy_pos.le
      refine ⟨(s, WithLp.toLp 2 ![-p / 2, 0]), (t₂, WithLp.toLp 2 ![-r / 2, y₂]), ?_, ?_, ?_, ?_,
        ?_⟩
      · rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
        nlinarith [hs_sq]
      · rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
        have hcalc : (-r / 2) * (-r / 2) + y₂ ^ 2 - t₂ * t₂ = 1 := by
          dsimp only [t₂]; rw [hy_sq]; field_simp [hs_pos.ne']; rw [hs_sq, acyclicMarkov_def]; ring
        nlinarith [hcalc]
      · rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [u₀, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
          conj_trivial]; ring
      · rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
        dsimp only [t₂]; field_simp [hs_pos.ne']; ring
      · rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [u₀, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
          conj_trivial]; ring
  obtain ⟨u₁, u₂, hu1, hu2, hi01, hi12, hi20⟩ := hex_pair
  let V₀ : Fin 3 → ℝ × EuclideanSpace ℝ (Fin 2) := ![u₀, u₁, u₂]
  have hreal_A : IsLorentzQuiverRealization V₀ (acyclicQuiverMatrix p q r) :=
    isLorentzQuiverRealization_acyclicQuiverMatrix hp hq hr hu0 hu1 hu2 hi01 hi12 hi20
  have hli_V₀ : LinearIndependent ℝ V₀ := by
    refine (four_lt_markov_lorentz_iff_linearIndependent (isSpacelikeUnit_iff.mpr hu0)
      (isSpacelikeUnit_iff.mpr hu1) (isSpacelikeUnit_iff.mpr hu2)).2.2.mp ?_
    have e01 : -2 * lorentzForm u₀ u₁ = p := by linarith
    have e12 : -2 * lorentzForm u₁ u₂ = q := by linarith
    have e20 : -2 * lorentzForm u₂ u₀ = r := by linarith
    rwa [e01, e12, e20]
  obtain ⟨w₀, hw₀_ne, hw₀_real, horb⟩ :=
    transport_lorentz_acyclic_realization hB hB₀_mem σ hsub hreal_A
  let U := spacelikeReflectAtWord (V₀ ∘ σ.symm) w₀
  have hU_li : LinearIndependent ℝ U := by
    rw [show U = formReflectAtWord (fun u v ↦ lorentzForm u v) (V₀ ∘ σ.symm) w₀ from
      spacelikeReflectAtWord_def _ _]
    exact linearIndependent_formReflectAtWord _ (hli_V₀.comp _ σ.symm.injective) w₀ hw₀_ne
  exact ⟨U, hw₀_real.isSpacelikeUnit, hU_li, hw₀_real, horb⟩

private def altReflectWord (j k : Fin 3) : ℕ → List (Fin 3 × Fin 3)
  | 0 => []
  | m + 1 => (j, k) :: altReflectWord k j m

private lemma altReflectWord_ne {j k : Fin 3} (hjk : j ≠ k) (m : ℕ) :
    ∀ p ∈ altReflectWord j k m, p.1 ≠ p.2 := by
  induction m generalizing j k with
  | zero => simp [altReflectWord]
  | succ m ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hjk
    · exact ih hjk.symm p hp'

private lemma spacelikeAltSeq_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : ℝ × E) (m : ℕ) :
    spacelikeAltSeq b (spacelikeReflect b a) m = spacelikeAltSeq a b (m + 1) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp
    · rw [spacelikeAltSeq_one, show 0 + 1 + 1 = 0 + 2 from rfl, spacelikeAltSeq_add_two,
        spacelikeAltSeq_one, spacelikeAltSeq_zero]
    · change spacelikeAltSeq b (spacelikeReflect b a) (k + 2) = spacelikeAltSeq a b (k + 1 + 2)
      rw [spacelikeAltSeq_add_two b (spacelikeReflect b a) k, ih (k + 1) (by omega),
        ih k (by omega), ← spacelikeAltSeq_add_two a b (k + 1)]

private lemma spacelikeReflectAtWord_altReflectWord {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Fin 3 → ℝ × E) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (m : ℕ) :
    spacelikeReflectAtWord U (altReflectWord j k m) i = U i ∧
      ∃ s : Fin 3, (s = j ∨ s = k) ∧
        spacelikeReflectAtWord U (altReflectWord j k m) s = spacelikeAltSeq (U j) (U k) m := by
  induction m generalizing U j k with
  | zero => exact ⟨by simp [altReflectWord], j, Or.inl rfl, by simp [altReflectWord]⟩
  | succ m ih =>
    let U' := Function.update U j (spacelikeReflect (U k) (U j))
    have hrefl_eq : spacelikeReflectAtWord U (altReflectWord j k (m + 1)) =
        spacelikeReflectAtWord U' (altReflectWord k j m) := by
      simp [altReflectWord, U']
    obtain ⟨hi_eq, s, hs_or, hs_eq⟩ := ih U' hik hij hjk.symm
    have hU'i : U' i = U i := by simp [U', hij]
    have hU'k : U' k = U k := by simp [U', hjk.symm]
    have hU'j : U' j = spacelikeReflect (U k) (U j) := by simp [U']
    rw [hrefl_eq, hi_eq, hU'i]
    refine ⟨rfl, s, hs_or.symm, ?_⟩
    rw [hs_eq, hU'k, hU'j, spacelikeAltSeq_shift]

/-- Step 3(a) quiver-level unboundedness (`main.tex` lines 683--685, Figure 4): if any quiver
`B₁ ∈ B.orderedMutationClass` of a connected skew-symmetric `3 × 3` real quiver `B` has a Lorentz
geodesic realization `U` with a pair of ultraparallel (disjoint) geodesics
`1 < |lorentzForm (U j) (U k)|`, then `¬ B.IsMutationBounded`. -/
theorem not_isMutationBounded_of_ultraparallel_realization {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B B₁ : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B)
    (hconn : B.IsConnectedWeightedQuiver) (hB₁ : B₁ ∈ B.orderedMutationClass)
    {U : Fin 3 → ℝ × E} (hreal : IsLorentzQuiverRealization U B₁)
    {j k : Fin 3} (hjk : j ≠ k) (h_ultra : 1 < |lorentzForm (U j) (U k)|) :
    ¬ B.IsMutationBounded := by
  have hB₁_skew : B₁ᵀ = -B₁ := skewSymm_of_mem_orderedMutationClass hB hB₁
  have hB₁_conn : B₁.IsConnectedWeightedQuiver :=
    isConnectedWeightedQuiver_of_mem_orderedMutationClass hconn hB₁
  have hex_i : ∃ i : Fin 3, i ≠ j ∧ i ≠ k := by
    fin_cases j <;> fin_cases k <;> dsimp at hjk ⊢
    · exact absurd rfl hjk
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact absurd rfl hjk
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact absurd rfl hjk
  obtain ⟨i, hij, hik⟩ := hex_i
  have hB₁_edge : B₁ j i ≠ 0 ∨ B₁ k i ≠ 0 := by
    have htwo : ¬ (B₁ 0 1 = 0 ∧ B₁ 1 2 = 0) ∧ ¬ (B₁ 0 1 = 0 ∧ B₁ 2 0 = 0) ∧
        ¬ (B₁ 1 2 = 0 ∧ B₁ 2 0 = 0) := by
      have hm := (isConnectedWeightedQuiver_fin_three_iff hB₁_skew).mp hB₁_conn
      refine ⟨fun ⟨a, b⟩ ↦ by simp [midWeight_def, maxWeight_def, minWeight_def, a, b] at hm,
        fun ⟨a, c⟩ ↦ by simp [midWeight_def, maxWeight_def, minWeight_def, a, c] at hm,
        fun ⟨b, c⟩ ↦ by simp [midWeight_def, maxWeight_def, minWeight_def, b, c] at hm⟩
    have s10 : B₁ 1 0 = -B₁ 0 1 := congr_fun (congr_fun hB₁_skew 0) 1
    have s21 : B₁ 2 1 = -B₁ 1 2 := congr_fun (congr_fun hB₁_skew 1) 2
    have s02 : B₁ 0 2 = -B₁ 2 0 := congr_fun (congr_fun hB₁_skew 2) 0
    fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp at hij hik hjk ⊢ <;>
      first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk |
        (simp only [s10, s21, s02, neg_ne_zero]; tauto)
  have hpair_ne : lorentzForm (U j) (U i) ≠ 0 ∨ lorentzForm (U k) (U i) ≠ 0 := by
    refine hB₁_edge.imp (fun hne hz ↦ hne ?_) (fun hne hz ↦ hne ?_)
    · have := hreal.abs_apply_eq hB₁_skew hij.symm
      rw [spacelikeNormalWeight_def, hz, mul_zero, abs_zero] at this
      exact abs_eq_zero.mp this
    · have := hreal.abs_apply_eq hB₁_skew hik.symm
      rw [spacelikeNormalWeight_def, hz, mul_zero, abs_zero] at this
      exact abs_eq_zero.mp this
  have hj : IsSpacelikeUnit (U j) := hreal.isSpacelikeUnit j
  have hk : IsSpacelikeUnit (U k) := hreal.isSpacelikeUnit k
  have blowup (a b : Fin 3) (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b)
      (ht : Tendsto (fun m ↦ spacelikeNormalWeight (spacelikeAltSeq (U a) (U b) m) (U i))
        atTop atTop) : ¬ B.IsMutationBounded := by
    rw [not_isMutationBounded_iff]
    intro M
    obtain ⟨m, hm⟩ := (ht.eventually_gt_atTop M).exists
    obtain ⟨hi_eq, s, hs_or, hs_eq⟩ := spacelikeReflectAtWord_altReflectWord U hia hib hab m
    obtain ⟨B', hB'_mem, hB'_real⟩ := exists_mem_orderedMutationClass_of_spacelikeReflectAtWord
      hB₁_skew hreal (altReflectWord a b m) (altReflectWord_ne hab m)
    rw [orderedMutationClass_eq_of_mem hB₁] at hB'_mem
    have hsi : s ≠ i := by rcases hs_or with rfl | rfl <;> [exact hia.symm; exact hib.symm]
    have habs_eq := hB'_real.abs_apply_eq (skewSymm_of_mem_orderedMutationClass hB hB'_mem) hsi
    rw [hs_eq, hi_eq] at habs_eq
    exact ⟨B', hB'_mem, lt_of_lt_of_le hm (habs_eq ▸ abs_apply_le_quiverNorm B' s i)⟩
  rcases tendsto_spacelikeNormalWeight_spacelikeAltSeq_or_swap hj hk h_ultra hpair_ne with ht | ht
  · exact blowup j k hij hik hjk ht
  · exact blowup k j hik hij hjk.symm ht

/-- Step 3(b) quiver-level unboundedness (`main.tex` line 695, Figure 5): if a connected
skew-symmetric `3 × 3` real quiver `B` has a quiver `B₁ ∈ B.orderedMutationClass` realized by three
linearly independent spacelike unit normals `U` in `ℝ × EuclideanSpace ℝ (Fin 2)` such that two
geodesics `U j, U k` meet on `hyperboloid ℝ²` at an irrational multiple of `π`, then
`¬ B.IsMutationBounded`. -/
theorem not_isMutationBounded_of_irrational_angle_realization
    {B B₁ : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hconn : B.IsConnectedWeightedQuiver)
    (hB₁ : B₁ ∈ B.orderedMutationClass)
    {U : Fin 3 → ℝ × EuclideanSpace ℝ (Fin 2)} (hreal : IsLorentzQuiverRealization U B₁)
    (hli : LinearIndependent ℝ U)
    {x : hyperboloid (EuclideanSpace ℝ (Fin 2))} {i j k : Fin 3} {θ : ℝ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hxj : x ∈ hyperboloidGeodesic (U j)) (hxk : x ∈ hyperboloidGeodesic (U k))
    (hθ₀ : 0 < θ) (hθπ : θ < Real.pi) (hcos : lorentzForm (U j) (U k) = Real.cos θ)
    (hirr : Irrational (θ / Real.pi)) :
    ¬ B.IsMutationBounded := by
  have hB₁_skew : B₁ᵀ = -B₁ := skewSymm_of_mem_orderedMutationClass hB hB₁
  have hxi : x ∉ hyperboloidGeodesic (U i) := by
    intro hxi_mem
    have hall : ∀ m : Fin 3, lorentzForm (x : ℝ × EuclideanSpace ℝ (Fin 2)) (U m) = 0 := fun m ↦ by
      have hi0 := mem_hyperboloidGeodesic.mp hxi_mem
      have hj0 := mem_hyperboloidGeodesic.mp hxj
      have hk0 := mem_hyperboloidGeodesic.mp hxk
      fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp at hij hik hjk hi0 hj0 hk0 <;>
        first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk |
          (fin_cases m <;> dsimp <;> assumption)
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun m n ↦
      match n with
      | 0 => (U m).1
      | 1 => (U m).2 0
      | 2 => (U m).2 1
    let v : Fin 3 → ℝ :=
      ![-(x : ℝ × EuclideanSpace ℝ (Fin 2)).1, (x : ℝ × EuclideanSpace ℝ (Fin 2)).2 0,
        (x : ℝ × EuclideanSpace ℝ (Fin 2)).2 1]
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hx0 : (x : ℝ × EuclideanSpace ℝ (Fin 2)).1 = 0 := by
        simpa [v] using congr_fun hv0 0
      have hx1 : (x : ℝ × EuclideanSpace ℝ (Fin 2)).2 0 = 0 := by
        simpa [v] using congr_fun hv0 1
      have hx2 : (x : ℝ × EuclideanSpace ℝ (Fin 2)).2 1 = 0 := by
        simpa [v] using congr_fun hv0 2
      have hxx := lorentzForm_self_eq_neg_one x
      rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two] at hxx
      simp [hx0, hx1, hx2] at hxx
    have hMv : M.mulVec v = 0 := by
      ext m
      have hm0 := hall m
      rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two] at hm0
      simp only [RCLike.inner_apply, conj_trivial] at hm0
      simp only [M, v, mulVec, dotProduct, Fin.sum_univ_three, of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
      linarith
    have hdet0 : Mᵀ.det = 0 := by
      rw [det_transpose]; exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hMv⟩
    obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hsum : ∑ m : Fin 3, c m • U m = 0 := by
      have e0 : (∑ m : Fin 3, c m • U m).1 = 0 := by
        simpa [M, mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using congr_fun hMc 0
      have e1 : (∑ m : Fin 3, c m • U m).2 0 = 0 := by
        simpa [M, mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using congr_fun hMc 1
      have e2 : (∑ m : Fin 3, c m • U m).2 1 = 0 := by
        simpa [M, mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using congr_fun hMc 2
      refine Prod.ext e0 ?_; ext n; fin_cases n
      · exact e1
      · exact e2
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp hli c hsum))
  have hj : IsSpacelikeUnit (U j) := hreal.isSpacelikeUnit j
  have hk : IsSpacelikeUnit (U k) := hreal.isSpacelikeUnit k
  have hi : IsSpacelikeUnit (U i) := hreal.isSpacelikeUnit i
  obtain ⟨m, ⟨h_ultra, _⟩ | ⟨h_ultra, _⟩⟩ :=
    exists_ultraparallel_spacelikeAltSeq_of_irrational_angle hj hk hi hxj hxk hxi hθ₀ hθπ hcos hirr
  · obtain ⟨hi_eq, s, hs_or, hs_eq⟩ := spacelikeReflectAtWord_altReflectWord U hij hik hjk m
    obtain ⟨B₂, hB₂_mem, hB₂_real⟩ := exists_mem_orderedMutationClass_of_spacelikeReflectAtWord
      hB₁_skew hreal (altReflectWord j k m) (altReflectWord_ne hjk m)
    rw [orderedMutationClass_eq_of_mem hB₁] at hB₂_mem
    have hsi : s ≠ i := by rcases hs_or with rfl | rfl <;> [exact hij.symm; exact hik.symm]
    exact not_isMutationBounded_of_ultraparallel_realization hB hconn hB₂_mem hB₂_real hsi
      (by rwa [hs_eq, hi_eq])
  · obtain ⟨hi_eq, s, hs_or, hs_eq⟩ := spacelikeReflectAtWord_altReflectWord U hik hij hjk.symm m
    obtain ⟨B₂, hB₂_mem, hB₂_real⟩ := exists_mem_orderedMutationClass_of_spacelikeReflectAtWord
      hB₁_skew hreal (altReflectWord k j m) (altReflectWord_ne hjk.symm m)
    rw [orderedMutationClass_eq_of_mem hB₁] at hB₂_mem
    have hsi : s ≠ i := by rcases hs_or with rfl | rfl <;> [exact hik.symm; exact hij.symm]
    exact not_isMutationBounded_of_ultraparallel_realization hB hconn hB₂_mem hB₂_real hsi
      (by rwa [hs_eq, hi_eq])

private lemma cyclic_oppMin_growth_step {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = -A)
    (hcyc : A.IsCyclicWeightedQuiver) (hnorm : A.quiverNorm ≤ 2) (hC : 4 < markovConstant A) :
    ∃ A' ∈ A.orderedMutationClass, A'.IsCyclicWeightedQuiver ∧
      markovConstant A / 4 * midWeight A < maxWeight A * midWeight A - minWeight A ∧
      midWeight A < maxWeight A * midWeight A - minWeight A ∧
      maxWeight A' = max (maxWeight A) (maxWeight A * midWeight A - minWeight A) ∧
      midWeight A' = min (maxWeight A) (maxWeight A * midWeight A - minWeight A) ∧
      minWeight A' = midWeight A := by
  have hmax : maxWeight A ≤ 2 := by rwa [maxWeight_eq_quiverNorm hA]
  have hgrow : markovConstant A / 4 * midWeight A < maxWeight A * midWeight A - minWeight A :=
    markov_quarter_mul_midWeight_lt_of_isCyclic hcyc hA hmax hC
  have hr0 : 0 < minWeight A := minWeight_pos_of_isCyclic hA hcyc
  have hq0 : 0 < midWeight A := hr0.trans_le (minWeight_le_midWeight A)
  have hqp : midWeight A ≤ maxWeight A := midWeight_le_maxWeight A
  have hp0 : 0 < maxWeight A := hq0.trans_le hqp
  set w := maxWeight A * midWeight A - minWeight A
  have hqw : midWeight A < w := by nlinarith
  obtain ⟨σ, s, hsub⟩ := exists_submatrix_eq_cyclicQuiverMatrix_of_isCyclic hA hcyc
  let M := (cyclicQuiverMatrix (maxWeight A) (midWeight A) (minWeight A)).orderedMatrixMutation 1
  have hMeq : M = signedQuiverMatrix (-maxWeight A) (-midWeight A) w :=
    orderedMatrixMutation_cyclicQuiverMatrix_one hp0.le hq0.le
  have hM_skew : Mᵀ = -M :=
    skewSymm_orderedMatrixMutation (skewSymm_cyclicQuiverMatrix _ _ _) 1
  have hM_cyc : M.IsCyclicWeightedQuiver := by
    rw [hMeq, isCyclicWeightedQuiver_fin_three_iff (skewSymm_signedQuiverMatrix _ _ _)]
    simp only [signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two,
      signedQuiverMatrix_two_zero]
    exact Or.inr ⟨by linarith, by linarith, by linarith⟩
  let A' := A.orderedMatrixMutation (σ 1)
  have hA'_sub : (if s then -A' else A').submatrix σ σ = M := by
    cases s with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hsub ⊢
      simp only [A']
      rw [← orderedMatrixMutation_submatrix_equiv σ A 1, hsub]
    | true =>
      simp only [↓reduceIte] at hsub ⊢
      simp only [A']
      rw [← orderedMatrixMutation_neg, ← orderedMatrixMutation_submatrix_equiv σ (-A) 1, hsub]
  have hA'_skew : A'ᵀ = -A' := skewSymm_orderedMatrixMutation hA (σ 1)
  have hA'_cyc : A'.IsCyclicWeightedQuiver := by
    have h1 := hM_cyc
    rw [← hA'_sub, isCyclicWeightedQuiver_submatrix_equiv_iff] at h1
    cases s with
    | false => exact h1
    | true => exact (isCyclicWeightedQuiver_neg_iff hA'_skew).mp h1
  have hsort_eq : maxWeight A' = maxWeight M ∧ midWeight A' = midWeight M ∧
      minWeight A' = minWeight M := by
    obtain ⟨e1, e2, e3⟩ := sortedWeights_submatrix_equiv
      (show (if s then -A' else A')ᵀ = -(if s then -A' else A') by
        cases s <;> simp [hA'_skew]) σ
    rw [hA'_sub] at e1 e2 e3
    cases s with
    | false => exact ⟨e1.symm, e2.symm, e3.symm⟩
    | true =>
      simp only [↓reduceIte, maxWeight_neg, midWeight_neg, minWeight_neg] at e1 e2 e3
      exact ⟨e1.symm, e2.symm, e3.symm⟩
  have ha1 : |M 0 1| = maxWeight A := by
    rw [hMeq, signedQuiverMatrix_zero_one, abs_neg, abs_of_pos hp0]
  have ha2 : |M 1 2| = midWeight A := by
    rw [hMeq, signedQuiverMatrix_one_two, abs_neg, abs_of_pos hq0]
  have ha3 : |M 2 0| = w := by
    rw [hMeq, signedQuiverMatrix_two_zero, abs_neg, abs_of_pos (hq0.trans hqw)]
  have hM_max : maxWeight M = max (maxWeight A) w := by
    rw [maxWeight_def, ha1, ha2, ha3, max_comm (midWeight A) w, max_left_comm,
      max_eq_left hqp, max_comm]
  have hM_min : minWeight M = midWeight A := by
    rw [minWeight_def, ha1, ha2, ha3, min_comm (midWeight A) w, min_left_comm,
      min_eq_right hqp, min_comm, min_eq_left hqw.le]
  have hM_mid : midWeight M = min (maxWeight A) w := by
    rw [midWeight_def, ha1, ha2, ha3, hM_max, hM_min]
    linarith [max_add_min (maxWeight A) w]
  exact ⟨A', A.orderedMatrixMutation_mem_orderedMutationClass (σ 1), hA'_cyc, hgrow, hqw,
    hsort_eq.1.trans hM_max, hsort_eq.2.1.trans hM_mid, hsort_eq.2.2.trans hM_min⟩

private lemma exists_cyclic_two_lt_quiverNorm_of_four_lt_markovConstant
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hconn : B.IsConnectedWeightedQuiver)
    (hC : 4 < markovConstant B) :
    ∃ B₁ ∈ B.orderedMutationClass, B₁.IsCyclicWeightedQuiver ∧ 2 < B₁.quiverNorm := by
  by_contra hnone
  push Not at hnone
  obtain ⟨B₀, hB₀_mem, hB₀_cyc⟩ := exists_isCyclicWeightedQuiver_of_isConnected hB hconn
  have hB₀_skew : B₀ᵀ = -B₀ := skewSymm_of_mem_orderedMutationClass hB hB₀_mem
  have hq₀ : 0 < midWeight B₀ :=
    (minWeight_pos_of_isCyclic hB₀_skew hB₀_cyc).trans_le (minWeight_le_midWeight B₀)
  have hstep : ∀ n : ℕ, ∃ A ∈ B.orderedMutationClass,
      A.IsCyclicWeightedQuiver ∧ (markovConstant B / 4) ^ n * midWeight B₀ ≤ midWeight A := by
    intro n
    induction n with
    | zero => exact ⟨B₀, hB₀_mem, hB₀_cyc, by simp⟩
    | succ n ih =>
      obtain ⟨A, hA_mem, hA_cyc, hA_ge⟩ := ih
      have hA_skew : Aᵀ = -A := skewSymm_of_mem_orderedMutationClass hB hA_mem
      have hA_norm : A.quiverNorm ≤ 2 := hnone A hA_mem hA_cyc
      have hA_C : 4 < markovConstant A := by
        rwa [markovConstant_of_mem_orderedMutationClass hB hA_mem]
      obtain ⟨A₁, hA₁_sub, hA₁_cyc, hgrow₁, hqw₁, hmax₁, hmid₁, _⟩ :=
        cyclic_oppMin_growth_step hA_skew hA_cyc hA_norm hA_C
      have hA₁_mem : A₁ ∈ B.orderedMutationClass := by
        rwa [orderedMutationClass_eq_of_mem hA_mem] at hA₁_sub
      have hA₁_skew : A₁ᵀ = -A₁ := skewSymm_of_mem_orderedMutationClass hB hA₁_mem
      have hA₁_norm : A₁.quiverNorm ≤ 2 := hnone A₁ hA₁_mem hA₁_cyc
      have hA₁_C : 4 < markovConstant A₁ := by
        rwa [markovConstant_of_mem_orderedMutationClass hB hA₁_mem]
      obtain ⟨A₂, hA₂_sub, hA₂_cyc, hgrow₂, _, _, hmid₂, _⟩ :=
        cyclic_oppMin_growth_step hA₁_skew hA₁_cyc hA₁_norm hA₁_C
      have hA₂_mem : A₂ ∈ B.orderedMutationClass := by
        rwa [orderedMutationClass_eq_of_mem hA₁_mem] at hA₂_sub
      have hC_A : markovConstant A = markovConstant B :=
        markovConstant_of_mem_orderedMutationClass hB hA_mem
      have hC_A₁ : markovConstant A₁ = markovConstant B :=
        markovConstant_of_mem_orderedMutationClass hB hA₁_mem
      have hmidA_le_A₁ : midWeight A ≤ midWeight A₁ := by
        rw [hmid₁]; exact le_min (midWeight_le_maxWeight A) hqw₁.le
      have hw₁_ge : markovConstant B / 4 * midWeight A ≤ maxWeight A₁ := by
        rw [hmax₁]; exact (hC_A ▸ hgrow₁).le.trans (le_max_right _ _)
      have hw₂_ge : markovConstant B / 4 * midWeight A ≤
          maxWeight A₁ * midWeight A₁ - minWeight A₁ := by
        have hm := (hC_A₁ ▸ hgrow₂).le
        have hmul := mul_le_mul_of_nonneg_left hmidA_le_A₁ (by linarith : 0 ≤ markovConstant B / 4)
        exact hmul.trans hm
      have hmid₂_ge : markovConstant B / 4 * midWeight A ≤ midWeight A₂ := by
        rw [hmid₂]; exact le_min hw₁_ge hw₂_ge
      refine ⟨A₂, hA₂_mem, hA₂_cyc, ?_⟩
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left hA_ge (by linarith : 0 ≤ markovConstant B / 4)).trans
        hmid₂_ge
  have htend : Tendsto (fun n : ℕ ↦ (markovConstant B / 4) ^ n * midWeight B₀) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < markovConstant B / 4)).atTop_mul_const
      hq₀
  obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop 2).exists
  obtain ⟨A, hA_mem, hA_cyc, hA_ge⟩ := hstep n
  have hA_skew : Aᵀ = -A := skewSymm_of_mem_orderedMutationClass hB hA_mem
  have hA_le : midWeight A ≤ 2 := by
    have := hnone A hA_mem hA_cyc
    rw [← maxWeight_eq_quiverNorm hA_skew] at this
    exact (midWeight_le_maxWeight A).trans this
  linarith

/-- Case 3 geometric unboundedness (`main.tex` lines 680--722): every connected skew-symmetric
`3 × 3` real quiver with `4 < markovConstant B` reaches an ultraparallel geodesic pair along its
hyperbolic geodesic realization orbit and therefore satisfies `¬ B.IsMutationBounded` via
Step 3(a) (`not_isMutationBounded_of_ultraparallel_realization`). -/
theorem not_isMutationBounded_of_four_lt_markovConstant_geometric
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hconn : B.IsConnectedWeightedQuiver)
    (hC : 4 < markovConstant B) :
    ¬ B.IsMutationBounded := by
  obtain ⟨_, U, _, _, _, horb⟩ :=
    exists_hyperbolic_geodesic_realization_of_four_lt_markovConstant hB hC
  obtain ⟨B₁, hB₁_mem, _, hB₁_gt2⟩ :=
    exists_cyclic_two_lt_quiverNorm_of_four_lt_markovConstant hB hconn hC
  obtain ⟨w, hU₁_real⟩ := horb B₁ hB₁_mem
  obtain ⟨j, k, hjk_gt2⟩ := (lt_quiverNorm_iff (B := B₁)).mp hB₁_gt2
  have hjk : j ≠ k := by
    rintro rfl
    rw [diag_eq_zero_of_skewSymm (skewSymm_of_mem_orderedMutationClass hB hB₁_mem) j,
      abs_zero] at hjk_gt2
    linarith
  have hB₁_skew : B₁ᵀ = -B₁ := skewSymm_of_mem_orderedMutationClass hB hB₁_mem
  have h_abs := hU₁_real.abs_apply_eq hB₁_skew hjk
  rw [spacelikeNormalWeight_def, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h_abs
  have h_ultra :
      1 < |lorentzForm (spacelikeReflectAtWord U w j) (spacelikeReflectAtWord U w k)| := by
    linarith
  exact not_isMutationBounded_of_ultraparallel_realization hB hconn hB₁_mem hU₁_real hjk h_ultra

/-- `[FT2017, Lemma 5.4]` (`main.tex` line 718): every connected skew-symmetric `3 × 3` real quiver
with `4 < markovConstant B` (equivalently, with a non-degenerate hyperbolic geodesic realization in
$\mathbb{H}^2$) has an infinite mutation class (`¬ B.IsMutationFinite`). -/
theorem not_isMutationFinite_of_four_lt_markovConstant
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hconn : B.IsConnectedWeightedQuiver)
    (hC : 4 < markovConstant B) :
    ¬ B.IsMutationFinite := fun hfin ↦
  not_isMutationBounded_of_four_lt_markovConstant_geometric hB hconn hC hfin.isMutationBounded

end Papers.arxiv_2505_16955
