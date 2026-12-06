module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gavin Robertson, "Spectral Properties of the
Gramian of Finite Ultrametric Spaces", arXiv:2504.14840 (v1), https://arxiv.org/abs/2504.14840v1.
Original paper copyright (c) 2025 Gavin Robertson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2504_14840.CoterieSubspace
public import Papers.arxiv_2504_14840.MinEigenvalue

/-!
# Eigenspace of the Minimum Eigenvalue of the $p$-Gramian

Formalizes the eigenspace identification, dimension formulas, and concrete seven-point ultrametric
example from Sections 5 and 6 of Gavin Robertson, *Spectral Properties Of The Gramian Of Finite
Ultrametric Spaces* (`arXiv:2504.14840v1`).

For a finite ultrametric space $X$ on $n + 1$ points with nondegenerate labelling
`x : Fin (n + 1) ≃ X` and exponent $p > 0$, we prove that the eigenspace $E$ of the $p$-Gramian
$G_p(X)$ corresponding to its minimum eigenvalue $\lambda_{\min}(G_p(X)) = \alpha_1^p / 2$ coincides
with the projected coterie-balanced subspace $\pi(F)$ (`coterieProjSubspace x`). Combining
this identification with the basis and dimension theory of $F$ yields the explicit dimension
formulas $\dim E = \sum_{B} |B| - r$ when $x_0 \in X_0$ and $\dim E = \sum_{B} |B| - r - 1$ when
$x_0 \in \bigcup_{B} B$. Finally, we instantiate all results on the seven-point ultrametric space
`RobertsonExample`, establishing $\lambda_{\min}(G_p) = 1 / 2$ for all $p \ge 0$, the
explicit three-vector basis of $E$ for all $p > 0$, and the $p = 0$ boundary discrepancy where $E$
has dimension $5$ rather than $3$.

## Main declarations

- **Eigenspace identification**: `eigenspace_gramian_minEigenvalue_eq`,
  `eigenspace_gramian_eq_coterieProjSubspace`,
  `eigenspace_gramian_eq_map_coterieZeroSubspace`.
- **Canonical basis and dimension formulas**: `eigenspaceGramianBasis`,
  `eigenspaceGramianBasis_def`, `coe_eigenspaceGramianBasis`,
  `finrank_eigenspace_gramian_of_mem_nonCoterieSet`,
  `finrank_eigenspace_gramian_minEigenvalue_of_mem_nonCoterieSet`,
  `finrank_eigenspace_gramian_of_mem_biUnion_coteries`,
  `finrank_eigenspace_gramian_minEigenvalue_of_mem_biUnion_coteries`,
  `finrank_eigenspace_gramian_pos`.
- **Seven-point example and $p = 0$ sharpness**:
  `minEigenvalue_gramian_robertsonLabelling`,
  `eigenspace_gramian_robertsonLabelling_eq`,
  `robertsonEigenspaceBasis`, `robertsonEigenspaceBasis_def`,
  `coe_robertsonEigenspaceBasis`, `span_robertsonBasisVec_eq_eigenspace`,
  `finrank_eigenspace_gramian_robertsonLabelling`,
  `robertsonZeroCounterexample_mem_eigenspace`,
  `robertsonZeroCounterexample_not_mem_span_basis`,
  `eigenspace_gramian_robertsonLabelling_zero_ne`,
  `finrank_eigenspace_gramian_robertsonLabelling_zero`.

## Source correspondence

- `main.tex` (`arXiv:2504.14840v1`):
  - Section 5:
    - Theorem 5.2 (lines 273–292): `eigenspace_gramian_minEigenvalue_eq`,
      `eigenspace_gramian_eq_coterieProjSubspace`,
      `eigenspace_gramian_eq_map_coterieZeroSubspace`.
    - Corollary 5.3 (lines 294–302):
      `eigenspaceGramianBasis`,
      `finrank_eigenspace_gramian_of_mem_nonCoterieSet`,
      `finrank_eigenspace_gramian_minEigenvalue_of_mem_nonCoterieSet`,
      `finrank_eigenspace_gramian_of_mem_biUnion_coteries`,
      `finrank_eigenspace_gramian_minEigenvalue_of_mem_biUnion_coteries`.
  - Section 6 (lines 304–314):
    `minEigenvalue_gramian_robertsonLabelling`,
    `eigenspace_gramian_robertsonLabelling_eq`,
    `robertsonEigenspaceBasis`, `coe_robertsonEigenspaceBasis`,
    `span_robertsonBasisVec_eq_eigenspace`,
    `finrank_eigenspace_gramian_robertsonLabelling`,
    `robertsonZeroCounterexample_mem_eigenspace`,
    `robertsonZeroCounterexample_not_mem_span_basis`,
    `eigenspace_gramian_robertsonLabelling_zero_ne`,
    `finrank_eigenspace_gramian_robertsonLabelling_zero`.

## Formalization Notes

- In `arXiv:2504.14840v1`, Theorem 5.2 and Corollary 5.3 (lines 273–302) omit
  an explicit $p > 0$ hypothesis, and Section 6 (lines 311–313) states $\lambda_{\min}(G_p) = 1 / 2$
  for all $p \ge 0$ before asserting without restricting to $p > 0$ that
  $\{(-1, 1, 0, 0, 0, 0)^T, (0, 0, -1, 1, 0, 0)^T, (0, 0, 0, 0, -1, 1)^T\}$ forms a basis of the
  $1 / 2$-eigenspace $E$ of $G_p$. While $\lambda_{\min}(G_p) = 1 / 2$ does hold for all $p \ge 0$
  (`minEigenvalue_gramian_robertsonLabelling`), at $p = 0$ the $1 / 2$-eigenspace of $G_0$ on
  the seven-point space has dimension $5$
  (`finrank_eigenspace_gramian_robertsonLabelling_zero`) and contains $(1, 0, -1, 0, 0, 0)^T$
  (`robertsonZeroCounterexample_mem_eigenspace`), which lies outside $\pi(F)$ and the span of
  those three vectors (`robertsonZeroCounterexample_not_mem_span_basis`,
  `eigenspace_gramian_robertsonLabelling_zero_ne`). All eigenspace identification, basis, and
  dimension statements hold sharply for $p > 0$.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2504_14840

/-! ### 1. Eigenspace Identification -/

section EigenspaceIdentification

private lemma dotProduct_self_pos_of_ne_zero {n : ℕ} {η : Fin n → ℝ} (hη : η ≠ 0) :
    0 < η ⬝ᵥ η := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hη
  simp only [dotProduct]
  exact lt_of_lt_of_le (mul_self_pos.mpr hi₀)
    (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (η i)) (Finset.mem_univ i₀))

private lemma smul_posNegWeight_eq_zero_iff {n : ℕ} {r : ℝ} (hr : 0 < r)
    (ξ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (r • posNegWeight ξ).1 i = 0 ∧ (r • posNegWeight ξ).2 i = 0 ↔ ξ i = 0 := by
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, posNegWeight_fst_apply,
    posNegWeight_snd_apply, mul_eq_zero, hr.ne', false_or]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hle : ξ i ≤ 0 := by
    by_contra hpos
    linarith [max_eq_left (le_of_not_ge hpos)]
  have hge : 0 ≤ ξ i := by
    by_contra hneg
    have hpos' : 0 < -ξ i := neg_pos.mpr (lt_of_not_ge hneg)
    linarith [max_eq_left hpos'.le]
  exact le_antisymm hle hge

private lemma sum_smul_posNegWeight_eq_iff {n : ℕ} {r : ℝ} (hr : 0 < r)
    (ξ : Fin (n + 1) → ℝ) (s : Finset (Fin (n + 1))) :
    ∑ i ∈ s, (r • posNegWeight ξ).1 i = ∑ i ∈ s, (r • posNegWeight ξ).2 i ↔
      ∑ i ∈ s, ξ i = 0 := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hsub :
      (∑ i ∈ s, ((r • posNegWeight ξ).1 i - (r • posNegWeight ξ).2 i)) =
        r * ∑ i ∈ s, ξ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← mul_sub,
      posNegWeight_sub]
  rw [hsub, mul_eq_zero]
  simp only [hr.ne', false_or]

section MainIdentification

variable {X : Type*} [Fintype X] [MetricSpace X] [IsUltrametricDist X] [Nontrivial X]

/-- For a nondegenerate labelling `x : Fin (n + 1) ≃ X` of a finite ultrametric space and any
exponent `0 < p`, the eigenspace of `(gramian x p).mulVecLin` at `minPosDist X ^ p / 2` equals the
projected coterie-balanced subspace `coterieProjSubspace x`. -/
theorem eigenspace_gramian_minEigenvalue_eq {n : ℕ} {x : Fin (n + 1) ≃ X}
    (hnd : IsNondegenerate x) {p : ℝ} (hp : 0 < p) :
    Module.End.eigenspace (gramian x p).mulVecLin (minPosDist X ^ p / 2) =
      coterieProjSubspace x := by
  ext η
  by_cases hη : η = 0
  · subst hη
    simp only [Submodule.zero_mem]
  · rw [← minEigenvalue_gramian_eq hnd hp,
      mem_eigenspace_minEigenvalue_iff (isHermitian_gramian x p),
      minEigenvalue_gramian_eq hnd hp]
    have hnorm_pos : 0 < η ⬝ᵥ η := dotProduct_self_pos_of_ne_zero hη
    let ξ : zeroSumHyperplane n := (zeroSumProjEquiv n).symm η
    have hsq_eq : ∑ i : Fin n, ξ.1 i.succ ^ 2 = η ⬝ᵥ η :=
      sum_sq_succ_zeroSumProjEquiv_symm η
    have hsq_ne : (∑ i : Fin n, ξ.1 i.succ ^ 2) ≠ 0 :=
      (hsq_eq.symm ▸ hnorm_pos).ne'
    let r : ℝ := (Real.sqrt (η ⬝ᵥ η))⁻¹
    have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hnorm_pos)
    let w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) := r • posNegWeight ξ.1
    have hw : w ∈ gramianAllowableSet n := by
      dsimp only [w, r]
      rw [← hsq_eq]
      exact smul_posNegWeight_mem_gramianAllowableSet (zeroSumHyperplane_sum_eq_zero ξ) hsq_ne
    have hgamma_mul : gamma x w p * (η ⬝ᵥ η) = 2 * (η ⬝ᵥ (gramian x p *ᵥ η)) := by
      have hgamma : gamma x w p = r ^ 2 * (2 * (η ⬝ᵥ (gramian x p *ᵥ η))) := by
        dsimp only [w, ξ]
        rw [gamma_smul, zeroSumProjEquiv_symm_coe, gamma_posNegWeight_cons]
      have hr2 : r ^ 2 * (η ⬝ᵥ η) = 1 := by
        dsimp only [r]
        rw [inv_pow, Real.sq_sqrt hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
      calc
        gamma x w p * (η ⬝ᵥ η)
          = (r ^ 2 * (η ⬝ᵥ η)) * (2 * (η ⬝ᵥ (gramian x p *ᵥ η))) := by
              rw [hgamma]
              ring
        _ = 2 * (η ⬝ᵥ (gramian x p *ᵥ η)) := by rw [hr2, one_mul]
    have hrayleigh_iff :
        η ⬝ᵥ (gramian x p *ᵥ η) = minPosDist X ^ p / 2 * (η ⬝ᵥ η) ↔
          gamma x w p = minPosDist X ^ p := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · apply mul_right_cancel₀ hnorm_pos.ne'
        linarith
      · rw [h] at hgamma_mul
        linarith
    rw [hrayleigh_iff, gamma_eq_minPosDist_rpow_iff x hw hp,
      forall_gammaCoeff_pos_eq_zero_iff x hw, mem_coterieProjSubspace_iff,
      mem_coterieZeroSubspace_iff]
    change
      ((∀ i ∈ indexSet x (nonCoterieSet X), w.1 i = 0 ∧ w.2 i = 0) ∧
          ∀ B ∈ coteries X, ∑ i ∈ indexSet x B, w.1 i = ∑ i ∈ indexSet x B, w.2 i) ∧
        w.1 0 = 0 ∧ w.2 0 = 0 ↔
      ((ξ.1 0 = 0 ∧ ∀ i ∈ indexSet x (nonCoterieSet X), ξ.1 i = 0) ∧
        ∀ B ∈ coteries X, ∑ i ∈ indexSet x B, ξ.1 i = 0)
    have hw0_iff : w.1 0 = 0 ∧ w.2 0 = 0 ↔ ξ.1 0 = 0 :=
      smul_posNegWeight_eq_zero_iff hr_pos ξ.1 0
    have hnon_iff :
        (∀ i ∈ indexSet x (nonCoterieSet X), w.1 i = 0 ∧ w.2 i = 0) ↔
          ∀ i ∈ indexSet x (nonCoterieSet X), ξ.1 i = 0 :=
      forall₂_congr fun i _ ↦ smul_posNegWeight_eq_zero_iff hr_pos ξ.1 i
    have hcot_iff :
        (∀ B ∈ coteries X, ∑ i ∈ indexSet x B, w.1 i = ∑ i ∈ indexSet x B, w.2 i) ↔
          ∀ B ∈ coteries X, ∑ i ∈ indexSet x B, ξ.1 i = 0 :=
      forall₂_congr fun B _ ↦ sum_smul_posNegWeight_eq_iff hr_pos ξ.1 (indexSet x B)
    rw [hw0_iff, hnon_iff, hcot_iff]
    tauto

/-- Variant of `eigenspace_gramian_minEigenvalue_eq` written in terms of
`(gramian x p).minEigenvalue`. -/
theorem eigenspace_gramian_eq_coterieProjSubspace {n : ℕ} {x : Fin (n + 1) ≃ X}
    (hnd : IsNondegenerate x) {p : ℝ} (hp : 0 < p) :
    Module.End.eigenspace (gramian x p).mulVecLin (gramian x p).minEigenvalue =
      coterieProjSubspace x := by
  rw [minEigenvalue_gramian_eq hnd hp, eigenspace_gramian_minEigenvalue_eq hnd hp]

/-- For a nondegenerate labelling `x : Fin (n + 1) ≃ X` of a finite ultrametric space and any
exponent `0 < p`, the minimum-eigenvalue eigenspace of `(gramian x p).mulVecLin` equals the image
`(coterieZeroSubspace x).map (zeroSumProjEquiv n).toLinearMap` of the coterie-balanced subspace
under coordinate projection. -/
theorem eigenspace_gramian_eq_map_coterieZeroSubspace {n : ℕ} {x : Fin (n + 1) ≃ X}
    (hnd : IsNondegenerate x) {p : ℝ} (hp : 0 < p) :
    Module.End.eigenspace (gramian x p).mulVecLin (gramian x p).minEigenvalue =
      (coterieZeroSubspace x).map (zeroSumProjEquiv n).toLinearMap := by
  rw [eigenspace_gramian_eq_coterieProjSubspace hnd hp, coterieProjSubspace_def]

end MainIdentification

end EigenspaceIdentification

/-! ### 2. Canonical Basis and Dimension Formulas -/

section EigenspaceDimension

variable {X : Type*} [Fintype X] [MetricSpace X] [IsUltrametricDist X] [Nontrivial X]

/-- Canonical `ℝ`-basis of the `minPosDist X ^ p / 2`-eigenspace of `(gramian x p).mulVecLin`
for a nondegenerate labelling `x` and `0 < p`, transported from `coterieProjBasis x`. -/
noncomputable def eigenspaceGramianBasis {n : ℕ} {x : Fin (n + 1) ≃ X}
    (hnd : IsNondegenerate x) {p : ℝ} (hp : 0 < p) :
    Module.Basis (CoterieBasisIndex x) ℝ
      (Module.End.eigenspace (gramian x p).mulVecLin (minPosDist X ^ p / 2)) :=
  (coterieProjBasis x).map
    (LinearEquiv.ofEq (coterieProjSubspace x)
      (Module.End.eigenspace (gramian x p).mulVecLin (minPosDist X ^ p / 2))
      (eigenspace_gramian_minEigenvalue_eq hnd hp).symm)

/-- Explicit unfolding of `eigenspaceGramianBasis`. -/
theorem eigenspaceGramianBasis_def {n : ℕ} {x : Fin (n + 1) ≃ X}
    (hnd : IsNondegenerate x) {p : ℝ} (hp : 0 < p) :
    eigenspaceGramianBasis hnd hp =
      (coterieProjBasis x).map
        (LinearEquiv.ofEq (coterieProjSubspace x)
          (Module.End.eigenspace (gramian x p).mulVecLin (minPosDist X ^ p / 2))
          (eigenspace_gramian_minEigenvalue_eq hnd hp).symm) := by
  rfl

@[simp, grind =]
theorem coe_eigenspaceGramianBasis {n : ℕ} {x : Fin (n + 1) ≃ X}
    (hnd : IsNondegenerate x) {p : ℝ} (hp : 0 < p) (q : CoterieBasisIndex x) :
    ((eigenspaceGramianBasis hnd hp q :
        Module.End.eigenspace (gramian x p).mulVecLin (minPosDist X ^ p / 2)) : Fin n → ℝ) =
      zeroSumProjEquiv n (coterieZeroBasisVec x q).1 := by
  simp [eigenspaceGramianBasis]

/-- When `x 0 ∈ nonCoterieSet X` and `0 < p`, the `minPosDist X ^ p / 2`-eigenspace of
`(gramian x p).mulVecLin` has dimension `(∑ B ∈ coteries X, B.ncard) - (coteries X).card`. -/
theorem finrank_eigenspace_gramian_of_mem_nonCoterieSet {n : ℕ} {x : Fin (n + 1) ≃ X}
    {p : ℝ} (hp : 0 < p) (h0 : x 0 ∈ nonCoterieSet X) :
    Module.finrank ℝ
        (Module.End.eigenspace (gramian x p).mulVecLin (minPosDist X ^ p / 2)) =
      (∑ B ∈ coteries X, B.ncard) - (coteries X).card := by
  rw [eigenspace_gramian_minEigenvalue_eq (isNondegenerate_of_mem_nonCoterieSet h0) hp,
    finrank_coterieProjSubspace_of_mem_nonCoterieSet h0]

/-- When `x 0 ∈ nonCoterieSet X` and `0 < p`, the minimum-eigenvalue eigenspace of
`(gramian x p).mulVecLin` has dimension `(∑ B ∈ coteries X, B.ncard) - (coteries X).card`. -/
theorem finrank_eigenspace_gramian_minEigenvalue_of_mem_nonCoterieSet {n : ℕ}
    {x : Fin (n + 1) ≃ X} {p : ℝ} (hp : 0 < p) (h0 : x 0 ∈ nonCoterieSet X) :
    Module.finrank ℝ
        (Module.End.eigenspace (gramian x p).mulVecLin (gramian x p).minEigenvalue) =
      (∑ B ∈ coteries X, B.ncard) - (coteries X).card := by
  rw [minEigenvalue_gramian_eq (isNondegenerate_of_mem_nonCoterieSet h0) hp,
    finrank_eigenspace_gramian_of_mem_nonCoterieSet hp h0]

/-- When `x` is nondegenerate, `x 0 ∈ ⋃ B ∈ coteries X, B`, and `0 < p`, the
`minPosDist X ^ p / 2`-eigenspace of `(gramian x p).mulVecLin` has dimension
`(∑ B ∈ coteries X, B.ncard) - (coteries X).card - 1`. -/
theorem finrank_eigenspace_gramian_of_mem_biUnion_coteries {n : ℕ} {x : Fin (n + 1) ≃ X}
    (hnd : IsNondegenerate x) {p : ℝ} (hp : 0 < p) (h0 : x 0 ∈ ⋃ B ∈ coteries X, B) :
    Module.finrank ℝ
        (Module.End.eigenspace (gramian x p).mulVecLin (minPosDist X ^ p / 2)) =
      (∑ B ∈ coteries X, B.ncard) - (coteries X).card - 1 := by
  rw [eigenspace_gramian_minEigenvalue_eq hnd hp,
    finrank_coterieProjSubspace_of_mem_biUnion_coteries h0]

/-- When `x` is nondegenerate, `x 0 ∈ ⋃ B ∈ coteries X, B`, and `0 < p`, the minimum-eigenvalue
eigenspace of `(gramian x p).mulVecLin` has dimension
`(∑ B ∈ coteries X, B.ncard) - (coteries X).card - 1`. -/
theorem finrank_eigenspace_gramian_minEigenvalue_of_mem_biUnion_coteries {n : ℕ}
    {x : Fin (n + 1) ≃ X} (hnd : IsNondegenerate x) {p : ℝ} (hp : 0 < p)
    (h0 : x 0 ∈ ⋃ B ∈ coteries X, B) :
    Module.finrank ℝ
        (Module.End.eigenspace (gramian x p).mulVecLin (gramian x p).minEigenvalue) =
      (∑ B ∈ coteries X, B.ncard) - (coteries X).card - 1 := by
  rw [minEigenvalue_gramian_eq hnd hp,
    finrank_eigenspace_gramian_of_mem_biUnion_coteries hnd hp h0]

/-- Under a nondegenerate labelling `x` and `0 < p`, the `minPosDist X ^ p / 2`-eigenspace of
`(gramian x p).mulVecLin` has strictly positive dimension. -/
theorem finrank_eigenspace_gramian_pos {n : ℕ} {x : Fin (n + 1) ≃ X}
    (hnd : IsNondegenerate x) {p : ℝ} (hp : 0 < p) :
    0 < Module.finrank ℝ
      (Module.End.eigenspace (gramian x p).mulVecLin (minPosDist X ^ p / 2)) := by
  rw [eigenspace_gramian_minEigenvalue_eq hnd hp]
  exact finrank_coterieProjSubspace_pos hnd

end EigenspaceDimension

/-! ### 3. Seven-Point Ultrametric Example and `p = 0` Boundary Sharpness -/

section RobertsonExampleEigenspace

/-- On the seven-point ultrametric space `RobertsonExample`, the minimum eigenvalue of
`gramian robertsonLabelling p` equals `1 / 2` for every nonnegative exponent `0 ≤ p`. -/
theorem minEigenvalue_gramian_robertsonLabelling {p : ℝ} (hp : 0 ≤ p) :
    (gramian robertsonLabelling p).minEigenvalue = 1 / 2 := by
  rw [minEigenvalue_gramian_eq_of_nonneg isNondegenerate_robertsonLabelling hp,
    minPosDist_robertsonExample, Real.one_rpow]

/-- For every `0 < p`, the `1 / 2`-eigenspace of `(gramian robertsonLabelling p).mulVecLin`
coincides with `coterieProjSubspace robertsonLabelling`. -/
theorem eigenspace_gramian_robertsonLabelling_eq {p : ℝ} (hp : 0 < p) :
    Module.End.eigenspace (gramian robertsonLabelling p).mulVecLin (1 / 2) =
      coterieProjSubspace robertsonLabelling := by
  have hhalf : (1 / 2 : ℝ) = minPosDist RobertsonExample ^ p / 2 := by
    rw [minPosDist_robertsonExample, Real.one_rpow]
  rw [hhalf]
  exact eigenspace_gramian_minEigenvalue_eq isNondegenerate_robertsonLabelling hp

/-- Explicit three-element `ℝ`-basis `(-1, 1, 0, 0, 0, 0)`, `(0, 0, -1, 1, 0, 0)`,
`(0, 0, 0, 0, -1, 1)` of the `1 / 2`-eigenspace of `(gramian robertsonLabelling p).mulVecLin`
for `0 < p`. -/
noncomputable def robertsonEigenspaceBasis {p : ℝ} (hp : 0 < p) :
    Module.Basis (Fin 3) ℝ
      (Module.End.eigenspace (gramian robertsonLabelling p).mulVecLin (1 / 2)) :=
  robertsonProjBasis.map
    (LinearEquiv.ofEq (coterieProjSubspace robertsonLabelling)
      (Module.End.eigenspace (gramian robertsonLabelling p).mulVecLin (1 / 2))
      (eigenspace_gramian_robertsonLabelling_eq hp).symm)

/-- Explicit unfolding of `robertsonEigenspaceBasis`. -/
theorem robertsonEigenspaceBasis_def {p : ℝ} (hp : 0 < p) :
    robertsonEigenspaceBasis hp =
      robertsonProjBasis.map
        (LinearEquiv.ofEq (coterieProjSubspace robertsonLabelling)
          (Module.End.eigenspace (gramian robertsonLabelling p).mulVecLin (1 / 2))
          (eigenspace_gramian_robertsonLabelling_eq hp).symm) := by
  rfl

@[simp, grind =]
theorem coe_robertsonEigenspaceBasis {p : ℝ} (hp : 0 < p) (k : Fin 3) :
    ((robertsonEigenspaceBasis hp k :
        Module.End.eigenspace (gramian robertsonLabelling p).mulVecLin (1 / 2)) : Fin 6 → ℝ) =
      robertsonBasisVec k := by
  simp [robertsonEigenspaceBasis]

/-- For every `0 < p`, the `ℝ`-span of `Set.range robertsonBasisVec` equals the `1 / 2`-eigenspace
of `(gramian robertsonLabelling p).mulVecLin`. -/
theorem span_robertsonBasisVec_eq_eigenspace {p : ℝ} (hp : 0 < p) :
    Submodule.span ℝ (Set.range robertsonBasisVec) =
      Module.End.eigenspace (gramian robertsonLabelling p).mulVecLin (1 / 2) := by
  have hrange :
      Set.range robertsonBasisVec =
        Set.range
          (⇑(Module.End.eigenspace (gramian robertsonLabelling p).mulVecLin (1 / 2)).subtype ∘
            ⇑(robertsonEigenspaceBasis hp)) := by
    ext v
    simp only [Set.mem_range, Function.comp_apply, Submodule.coe_subtype,
      coe_robertsonEigenspaceBasis]
  rw [hrange, Set.range_comp, ← Submodule.map_span, (robertsonEigenspaceBasis hp).span_eq,
    Submodule.map_subtype_top]

/-- For every `0 < p`, the `1 / 2`-eigenspace of `(gramian robertsonLabelling p).mulVecLin` has
dimension `3`. -/
theorem finrank_eigenspace_gramian_robertsonLabelling {p : ℝ} (hp : 0 < p) :
    Module.finrank ℝ
      (Module.End.eigenspace (gramian robertsonLabelling p).mulVecLin (1 / 2)) = 3 := by
  rw [eigenspace_gramian_robertsonLabelling_eq hp,
    finrank_coterieProjSubspace_robertsonLabelling]

/-- At `p = 0`, the vector `(1, 0, -1, 0, 0, 0)` belongs to the `1 / 2`-eigenspace of
`(gramian robertsonLabelling 0).mulVecLin`. -/
theorem robertsonZeroCounterexample_mem_eigenspace :
    (![1, 0, -1, 0, 0, 0] : Fin 6 → ℝ) ∈
      Module.End.eigenspace (gramian robertsonLabelling 0).mulVecLin (1 / 2) := by
  rw [mem_eigenspace_gramian_zero_iff]
  simp [Fin.sum_univ_six]

/-- The `p = 0` eigenvector `(1, 0, -1, 0, 0, 0)` does not lie in the `ℝ`-span of the three vectors
`robertsonBasisVec 0`, `robertsonBasisVec 1`, and `robertsonBasisVec 2`. -/
theorem robertsonZeroCounterexample_not_mem_span_basis :
    (![1, 0, -1, 0, 0, 0] : Fin 6 → ℝ) ∉
      Submodule.span ℝ (Set.range robertsonBasisVec) := by
  intro hmem
  exact robertsonZeroCounterexample_not_mem
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr robertsonBasisVec_mem) hmem)

/-- At `p = 0`, the `1 / 2`-eigenspace of `(gramian robertsonLabelling 0).mulVecLin` is strictly
larger than `coterieProjSubspace robertsonLabelling`, showing that `0 < p` is essential for the
eigenspace identification even on a nondegenerate 7-point ultrametric space. -/
theorem eigenspace_gramian_robertsonLabelling_zero_ne :
    Module.End.eigenspace (gramian robertsonLabelling 0).mulVecLin (1 / 2) ≠
      coterieProjSubspace robertsonLabelling := by
  intro heq
  exact robertsonZeroCounterexample_not_mem
    (heq ▸ robertsonZeroCounterexample_mem_eigenspace)

/-- At `p = 0`, the `1 / 2`-eigenspace of `(gramian robertsonLabelling 0).mulVecLin` has dimension
`5` rather than `(∑ B ∈ coteries RobertsonExample, B.ncard) - (coteries RobertsonExample).card = 3`.
-/
theorem finrank_eigenspace_gramian_robertsonLabelling_zero :
    Module.finrank ℝ
      (Module.End.eigenspace (gramian robertsonLabelling 0).mulVecLin (1 / 2)) = 5 := by
  simpa using finrank_eigenspace_gramian_zero robertsonLabelling (by decide : 1 ≤ 6)

end RobertsonExampleEigenspace

end Papers.arxiv_2504_14840
