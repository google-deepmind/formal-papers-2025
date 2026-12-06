module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lloyd N. Trefethen,
   "Rational Approximation", arXiv:2501.00902, https://arxiv.org/abs/2501.00902.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0);
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BarycentricRational
public import PaperLib.Analysis.Complex.RationalMinimax.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic

/-!
# Minimax Setting, Barycentric AAA Representation, and Vandermonde-with-Arnoldi

This module formalizes the foundational rational approximation setting, AAA barycentric
representation and Loewner sample-set bounds, and Vandermonde-with-Arnoldi polynomial evaluation
identities discussed in the opening sections of Lloyd N. Trefethen's survey
*Rational Approximation* (`arXiv:2501.00902`):

1. **Minimax setting and basic ordering**:
   `Papers.arxiv_2501_00902.minimax_setting_bounds` bundles the ordering
   `0 ≤ E_{n,n} ≤ E_n ≤ ‖f‖_K`, degree antitonicity, positive homogeneity under scalar
   multiplication, and subadditivity at combined degree `m + n` on compact sets `K ⊆ ℂ` for
   continuous functions.
2. **AAA barycentric representation, poles, and minimax upper bound**:
   `Papers.arxiv_2501_00902.barycentric_aaa_representation` collects interpolation at support nodes
   with nonzero weights, degree bounds `≤ n` for numerator and denominator polynomials, equality
   with the polynomial quotient away from zeros of `barycentricDenPoly`, and the arrowhead
   generalized eigenvalue characterization of poles off the support set;
   `Papers.arxiv_2501_00902.ratBestError_le_of_barycentric` derives the type-`(n, n)` minimax
   upper bound from a pole-free barycentric approximant.
3. **Loewner least-squares residuals, sample-set $\varepsilon$-nets, and concrete witness**:
   `Papers.arxiv_2501_00902.norm_sub_barycentricEval_le_of_loewner` bounds pointwise approximation
   error in terms of the Loewner matrix residual and denominator lower bound;
   `Papers.arxiv_2501_00902.exists_exact_barycentric_on_sampleSet` exhibits exact unit-norm Loewner
   nullvectors when `m ≤ n`; `Papers.arxiv_2501_00902.ratBestError_le_of_sample_net` lifts
   sample-set error bounds and Lipschitz continuity on an `ε`-net to a uniform `ratBestError`
   bound; `Papers.arxiv_2501_00902.barycentric_loewner_two_support_witness` gives an explicit
   2-support-point witness for $z \mapsto (z - 2)^{-1}$.
4. **Vandermonde-with-Arnoldi**:
   `Papers.arxiv_2501_00902.vandermonde_arnoldi_eval_and_orthonormal` establishes column
   orthonormality, Euclidean norm preservation, polynomial evaluation exactness for $\deg p < k$,
   and projected inner-product recovery for diagonal node matrices;
   `Papers.arxiv_2501_00902.vandermonde_arnoldi_diagonal_witness` constructs a nontrivial 2-node
   witness on `Fin 2`.

## Main declarations

* `Papers.arxiv_2501_00902.minimax_setting_bounds`: minimax error ordering, antitonicity, scaling,
  and combined-degree subadditivity for polynomial and type-`(n, n)` rational approximation.
* `Papers.arxiv_2501_00902.barycentric_aaa_representation`: interpolation, degree bounds,
  polynomial quotient identity, and arrowhead pole characterization for barycentric rational
  functions.
* `Papers.arxiv_2501_00902.ratBestError_le_of_barycentric`: `ratBestError` upper bound from a
  pole-free barycentric approximant on `K`.
* `Papers.arxiv_2501_00902.norm_sub_barycentricEval_le_of_loewner`: pointwise residual bound from
  the Loewner matrix residual and barycentric denominator lower bound.
* `Papers.arxiv_2501_00902.exists_exact_barycentric_on_sampleSet`: existence of a unit-norm Loewner
  nullvector and exact sample-set interpolation away from poles when `m ≤ n`.
* `Papers.arxiv_2501_00902.ratBestError_le_of_sample_net`: `ratBestError` bound from a sample-set
  `ε`-net and a Lipschitz estimate on `K`.
* `Papers.arxiv_2501_00902.barycentric_loewner_two_support_witness`: concrete 2-support-point AAA
  Loewner witness for $z \mapsto (z - 2)^{-1}$.
* `Papers.arxiv_2501_00902.vandermonde_arnoldi_eval_and_orthonormal`: Vandermonde-with-Arnoldi
  orthonormality, polynomial exactness, Galerkin projection, and $L^2$ norm identity for diagonal
  matrices.
* `Papers.arxiv_2501_00902.vandermonde_arnoldi_diagonal_witness`: concrete nontrivial 1-step
  Arnoldi witness on `Fin 2` with nodes `![1, -1]`.

## Source correspondence

* `p.tex` (lines 16–73): minimax definitions $E_n$ and $E_{n,n}$
  (lines 36–44), AAA barycentric representation, interpolation, support points, poles, and sample
  sets (lines 16–21, 58–73), and Vandermonde-with-Arnoldi polynomial approximation (lines 21–27,
  56).

## Formalization Notes

None.
-/

public section

open Complex Matrix Metric Polynomial Set
open scoped Matrix

namespace Papers.arxiv_2501_00902

/-! ### 1. Minimax Setting and Basic Ordering -/

section MinimaxSetting

/-- Bundled minimax setting bounds for continuous functions `f, g` on a compact set `K ⊆ ℂ`:
nonnegativity and ordering `0 ≤ E_{n,n}(f, K) ≤ E_n(f, K) ≤ ‖f‖_K`, degree antitonicity,
positive homogeneity under scalar multiplication, and subadditivity at combined degree `m + n`. -/
theorem minimax_setting_bounds {K : Set ℂ} (hK : IsCompact K) {m n : ℕ}
    {f g : ℂ → ℂ} (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    (0 ≤ ratBestError K n f ∧
      ratBestError K n f ≤ polyBestError K n f ∧
      polyBestError K n f ≤ supNormOn K f) ∧
    (∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ →
      ratBestError K k₂ f ≤ ratBestError K k₁ f ∧
      polyBestError K k₂ f ≤ polyBestError K k₁ f) ∧
    (∀ c : ℂ,
      ratBestError K n (c • f) = ‖c‖ * ratBestError K n f ∧
      polyBestError K n (c • f) = ‖c‖ * polyBestError K n f) ∧
    (ratBestError K (m + n) (f + g) ≤ ratBestError K m f + ratBestError K n g ∧
      polyBestError K (m + n) (f + g) ≤ polyBestError K m f + polyBestError K n g) := by
  refine ⟨⟨ratBestError_nonneg K n f, ratBestError_le_polyBestError K n f,
      polyBestError_le_supNormOn K n f⟩,
    fun hkm ↦ ⟨ratBestError_anti hkm, polyBestError_anti hkm⟩,
    fun c ↦ ⟨ratBestError_smul K n c f, polyBestError_smul K n c f⟩,
    ⟨ratBestError_add_le hK hf hg, polyBestError_add_le hK hf hg⟩⟩

end MinimaxSetting

/-! ### 2. AAA Barycentric Representation and Poles -/

section BarycentricAAA

/-- Core AAA barycentric representation for injective support points `t : Fin (n + 1) → ℂ`,
target function `f : ℂ → ℂ`, and everywhere-nonzero weights `β`:
1. exact interpolation at every support node `t k`;
2. polynomial numerator and denominator degree bounds `≤ n`;
3. exact agreement of `barycentricEval t (f ∘ t) β z` with the quotient
   `barycentricNumPoly t (f ∘ t) β / barycentricDenPoly t β` wherever the denominator polynomial
   does not vanish;
4. characterization of poles off `Set.range t` as generalized eigenvalues of the arrowhead pencil
   `(arrowheadMatrix t β, arrowheadMassMatrix n)`. -/
theorem barycentric_aaa_representation {n : ℕ} {t : Fin (n + 1) → ℂ} (ht : Function.Injective t)
    (f : ℂ → ℂ) {β : Fin (n + 1) → ℂ} (hβ : ∀ k, β k ≠ 0) :
    let r := barycentricEval t (f ∘ t) β
    (∀ k, r (t k) = f (t k)) ∧
      ((barycentricNumPoly t (f ∘ t) β).natDegree ≤ n ∧
        (barycentricDenPoly t β).natDegree ≤ n) ∧
      (∀ z, (barycentricDenPoly t β).eval z ≠ 0 →
        r z = (barycentricNumPoly t (f ∘ t) β).eval z / (barycentricDenPoly t β).eval z) ∧
      (∀ μ, μ ∉ Set.range t →
        (barycentricDen t β μ = 0 ↔
          (arrowheadMatrix t β - μ • arrowheadMassMatrix n).det = 0)) := by
  refine ⟨fun k ↦ barycentricEval_support ht (hβ k),
    ⟨natDegree_barycentricNumPoly_le t (f ∘ t) β, natDegree_barycentricDenPoly_le t β⟩,
    fun z hden ↦ barycentricEval_eq_poly_div_of_denPoly_ne_zero ht hden,
    fun μ hμ ↦ (det_arrowheadMatrix_sub_smul_eq_zero_iff hμ).symm⟩

/-- Any barycentric rational approximant with injective support nodes `t`, nonzero denominator
polynomial `barycentricDenPoly t β ≠ 0`, and no zeros of `barycentricDenPoly t β` on `K` bounds
the type-`(n, n)` minimax error `ratBestError K n f` by its uniform error on `K`. -/
theorem ratBestError_le_of_barycentric {K : Set ℂ} {n : ℕ} {t : Fin (n + 1) → ℂ}
    (ht : Function.Injective t) (f : ℂ → ℂ) {β : Fin (n + 1) → ℂ}
    (hden_ne : barycentricDenPoly t β ≠ 0)
    (hdenK : ∀ z ∈ K, (barycentricDenPoly t β).eval z ≠ 0) :
    ratBestError K n f ≤ supNormOn K (fun z ↦ f z - barycentricEval t (f ∘ t) β z) := by
  have hrat := ratBestError_le_of_rat (K := K) (n := n) (f := f)
    (barycentricNumPoly t (f ∘ t) β) (barycentricDenPoly t β)
    (natDegree_barycentricNumPoly_le t (f ∘ t) β)
    (natDegree_barycentricDenPoly_le t β)
    hden_ne hdenK
  have hcongr :
      supNormOn K (fun z ↦ f z - (barycentricNumPoly t (f ∘ t) β).eval z /
        (barycentricDenPoly t β).eval z) =
      supNormOn K (fun z ↦ f z - barycentricEval t (f ∘ t) β z) := by
    refine supNormOn_congr fun z hz ↦ ?_
    rw [barycentricEval_eq_poly_div_of_denPoly_ne_zero ht (hdenK z hz)]
  rwa [hcongr] at hrat

end BarycentricAAA

/-! ### 3. Loewner Residual, Sample-Set Density, and Two-Support Witness -/

section LoewnerSampleNet

/-- Pointwise AAA error bound at a sample node `s i ∉ Set.range t`: if the `i`-th row of the
Loewner residual has norm at most `δ` and `0 < η ≤ ‖barycentricDen t β (s i)‖`, then
`‖f (s i) - barycentricEval t (f ∘ t) β (s i)‖ ≤ δ / η`. -/
theorem norm_sub_barycentricEval_le_of_loewner {m n : ℕ} {s : Fin m → ℂ} {t : Fin (n + 1) → ℂ}
    {f : ℂ → ℂ} {β : Fin (n + 1) → ℂ} {i : Fin m} {δ η : ℝ}
    (hs : s i ∉ Set.range t)
    (hloew : ‖(loewnerMatrix s (f ∘ s) t (f ∘ t)).mulVec β i‖ ≤ δ)
    (hη_pos : 0 < η) (hη : η ≤ ‖barycentricDen t β (s i)‖) :
    ‖f (s i) - barycentricEval t (f ∘ t) β (s i)‖ ≤ δ / η := by
  have hden_pos : 0 < ‖barycentricDen t β (s i)‖ := hη_pos.trans_le hη
  have hden_ne : barycentricDen t β (s i) ≠ 0 := norm_pos_iff.mp hden_pos
  have hne : ∀ k : Fin (n + 1), s i ≠ t k := fun k hk ↦ hs ⟨k, hk.symm⟩
  rw [barycentricEval_of_forall_ne hne]
  have hdiff :
      f (s i) - barycentricNum t (f ∘ t) β (s i) / barycentricDen t β (s i) =
        (loewnerMatrix s (f ∘ s) t (f ∘ t)).mulVec β i / barycentricDen t β (s i) := by
    rw [loewnerMatrix_mulVec_eq]
    change f (s i) - barycentricNum t (f ∘ t) β (s i) / barycentricDen t β (s i) =
      (f (s i) * barycentricDen t β (s i) - barycentricNum t (f ∘ t) β (s i)) /
        barycentricDen t β (s i)
    field_simp [hden_ne]
  rw [hdiff, norm_div]
  have h1 :
      ‖(loewnerMatrix s (f ∘ s) t (f ∘ t)).mulVec β i‖ / ‖barycentricDen t β (s i)‖ ≤
        δ / ‖barycentricDen t β (s i)‖ :=
    div_le_div_of_nonneg_right hloew hden_pos.le
  have hδ_nonneg : 0 ≤ δ := (norm_nonneg _).trans hloew
  have h2 : δ / ‖barycentricDen t β (s i)‖ ≤ δ / η :=
    div_le_div_of_nonneg_left hδ_nonneg hη_pos hη
  exact h1.trans h2

/-- When `m ≤ n`, the `m × (n + 1)` Loewner matrix has a unit-norm nullvector `β` yielding exact
interpolation at every sample node `s i ∉ Set.range t` where `barycentricDen t β (s i) ≠ 0`. -/
theorem exists_exact_barycentric_on_sampleSet {m n : ℕ} (hmn : m ≤ n)
    (s : Fin m → ℂ) (t : Fin (n + 1) → ℂ) (f : ℂ → ℂ) :
    ∃ β : Fin (n + 1) → ℂ,
      (∑ j, ‖β j‖ ^ 2 = 1) ∧
      (loewnerMatrix s (f ∘ s) t (f ∘ t)).mulVec β = 0 ∧
      (∀ i : Fin m, s i ∉ Set.range t → barycentricDen t β (s i) ≠ 0 →
        barycentricEval t (f ∘ t) β (s i) = f (s i)) := by
  obtain ⟨β, hnorm, hker⟩ :=
    exists_unit_loewnerMatrix_mulVec_zero (Nat.lt_succ_of_le hmn) s (f ∘ s) t (f ∘ t)
  exact ⟨β, hnorm, hker,
    fun i hi hden ↦ barycentricEval_eq_of_loewnerMatrix_mulVec_zero hker hi hden⟩

/-- Minimax upper bound from a sample-set `ε`-net on `K`: if a pole-free barycentric approximant
`r := barycentricEval t (f ∘ t) β` satisfies `‖f (s i) - r (s i)‖ ≤ δ` on an `ε`-net
`s : Fin m → ℂ` inside `K` and `f - r` is `L`-Lipschitz on `K`, then
`ratBestError K n f ≤ δ + L * ε`. -/
theorem ratBestError_le_of_sample_net {K : Set ℂ} {m n : ℕ} {t : Fin (n + 1) → ℂ}
    (ht : Function.Injective t) (f : ℂ → ℂ) {β : Fin (n + 1) → ℂ}
    (hden_ne : barycentricDenPoly t β ≠ 0)
    (hdenK : ∀ z ∈ K, (barycentricDenPoly t β).eval z ≠ 0)
    {L ε δ : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hLip : ∀ z ∈ K, ∀ w ∈ K,
      ‖(f z - barycentricEval t (f ∘ t) β z) -
        (f w - barycentricEval t (f ∘ t) β w)‖ ≤ L * dist z w)
    {s : Fin m → ℂ} (hs_mem : ∀ i, s i ∈ K) (hs_net : ∀ z ∈ K, ∃ i, dist z (s i) ≤ ε)
    (hs_err : ∀ i, ‖f (s i) - barycentricEval t (f ∘ t) β (s i)‖ ≤ δ) :
    ratBestError K n f ≤ δ + L * ε := by
  by_cases hK : K = ∅
  · rw [hK, ratBestError_empty]
    positivity
  · refine (ratBestError_le_of_barycentric ht f hden_ne hdenK).trans ?_
    refine supNormOn_le (fun z hz ↦ ?_) (by positivity)
    obtain ⟨i, hi⟩ := hs_net z hz
    let r := barycentricEval t (f ∘ t) β
    calc
      ‖f z - r z‖ = ‖(f z - r z) - (f (s i) - r (s i)) + (f (s i) - r (s i))‖ := by
        ring_nf
      _ ≤ ‖(f z - r z) - (f (s i) - r (s i))‖ + ‖f (s i) - r (s i)‖ := norm_add_le _ _
      _ ≤ L * dist z (s i) + δ := add_le_add (hLip z hz (s i) (hs_mem i)) (hs_err i)
      _ ≤ L * ε + δ := add_le_add (mul_le_mul_of_nonneg_left hi hL) le_rfl
      _ = δ + L * ε := add_comm _ _

/-- Concrete 2-support-point AAA Loewner witness for `f z = (z - 2)⁻¹` on `t = ![0, 1]` and
`s = ![(-1 : ℂ)]` with explicit nonzero weights `β = ![2, -1]` in `ker L`, verifying
interpolation at all support and sample nodes, exact polynomial representation `1 / (z - 2)`, the
unique arrowhead pole at `μ = 2`, and `ratBestError (closedBall 0 1) 1 f = 0`. -/
theorem barycentric_loewner_two_support_witness :
    let f : ℂ → ℂ := fun z ↦ (z - 2)⁻¹
    let t : Fin 2 → ℂ := ![0, 1]
    let s : Fin 1 → ℂ := ![(-1 : ℂ)]
    let β : Fin 2 → ℂ := ![2, -1]
    Function.Injective t ∧
      (∀ k, β k ≠ 0) ∧
      (loewnerMatrix s (f ∘ s) t (f ∘ t)).mulVec β = 0 ∧
      (∀ k, barycentricEval t (f ∘ t) β (t k) = f (t k)) ∧
      (∀ i, barycentricEval t (f ∘ t) β (s i) = f (s i)) ∧
      barycentricNumPoly t (f ∘ t) β = 1 ∧
      barycentricDenPoly t β = X - C 2 ∧
      (∀ z : ℂ, z ≠ 2 → barycentricEval t (f ∘ t) β z = f z) ∧
      (∀ μ ∉ Set.range t, (arrowheadMatrix t β - μ • arrowheadMassMatrix 1).det = 0 ↔ μ = 2) ∧
      ratBestError (closedBall 0 1) 1 f = 0 := by
  intro f t s β
  have ht : Function.Injective t := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [t] at hab ⊢
  have hβ : ∀ k, β k ≠ 0 := by
    intro k
    fin_cases k <;> norm_num [β]
  have hker : (loewnerMatrix s (f ∘ s) t (f ∘ t)).mulVec β = 0 := by
    ext i
    fin_cases i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, loewnerMatrix_apply,
      Function.comp_apply, Pi.zero_apply, f, s, t, β, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hnum_poly : barycentricNumPoly t (f ∘ t) β = 1 := by
    rw [barycentricNumPoly_def, Fin.sum_univ_two]
    have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by
      ext j
      fin_cases j <;> simp
    have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by
      ext j
      fin_cases j <;> simp
    rw [he0, he1]
    simp only [Finset.prod_singleton, Function.comp_apply, f, t, β, Matrix.cons_val_zero,
      Matrix.cons_val_one, C_0, sub_zero]
    have hc0 : (2 : ℂ) * ((0 : ℂ) - 2)⁻¹ = -1 := by norm_num
    have hc1 : (-1 : ℂ) * ((1 : ℂ) - 2)⁻¹ = 1 := by norm_num
    rw [hc0, hc1, C_neg, C_1]
    ring
  have hden_poly : barycentricDenPoly t β = X - C 2 := by
    rw [barycentricDenPoly_def, Fin.sum_univ_two]
    have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by
      ext j
      fin_cases j <;> simp
    have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by
      ext j
      fin_cases j <;> simp
    rw [he0, he1]
    simp only [Finset.prod_singleton, t, β, Matrix.cons_val_zero, Matrix.cons_val_one, C_0,
      sub_zero, C_1, C_neg, map_ofNat]
    ring
  have hexact : ∀ z : ℂ, z ≠ 2 → barycentricEval t (f ∘ t) β z = f z := by
    intro z hz
    have hden_eval : (barycentricDenPoly t β).eval z ≠ 0 := by
      rw [hden_poly, eval_sub, eval_X, eval_C]
      exact sub_ne_zero.mpr hz
    rw [barycentricEval_eq_poly_div_of_denPoly_ne_zero ht hden_eval, hnum_poly, hden_poly]
    simp only [eval_one, eval_sub, eval_X, eval_C, one_div, f]
  have hs_interp : ∀ i, barycentricEval t (f ∘ t) β (s i) = f (s i) := by
    intro i
    fin_cases i
    refine hexact (-1) (by norm_num)
  have hpole : ∀ μ ∉ Set.range t,
      (arrowheadMatrix t β - μ • arrowheadMassMatrix 1).det = 0 ↔ μ = 2 := by
    intro μ hμ
    rw [det_arrowheadMatrix_sub_smul_eq_zero_iff hμ,
      ← mul_eq_zero_iff_left (show (∏ j, (μ - t j)) ≠ 0 from
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr fun h ↦ hμ ⟨j, h.symm⟩),
      ← eval_barycentricDenPoly_eq t β hμ, hden_poly, eval_sub, eval_X, eval_C, sub_eq_zero]
  have hrat0 : ratBestError (closedBall 0 1) 1 f = 0 := by
    refine le_antisymm ?_ (ratBestError_nonneg _ _ _)
    have hden_ne : barycentricDenPoly t β ≠ 0 := by
      rw [hden_poly]
      exact X_sub_C_ne_zero 2
    have hdenK : ∀ z ∈ closedBall (0 : ℂ) 1, (barycentricDenPoly t β).eval z ≠ 0 := by
      intro z hz
      rw [hden_poly, eval_sub, eval_X, eval_C, sub_ne_zero]
      intro hz2
      have hle : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
      rw [hz2] at hle
      norm_num at hle
    calc
      ratBestError (closedBall 0 1) 1 f
          ≤ supNormOn (closedBall 0 1) (fun z ↦ f z - barycentricEval t (f ∘ t) β z) :=
        ratBestError_le_of_barycentric ht f hden_ne hdenK
      _ = supNormOn (closedBall 0 1) 0 := by
        refine supNormOn_congr fun z hz ↦ ?_
        have hz2 : z ≠ 2 := by
          intro h
          have hle : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
          rw [h] at hle
          norm_num at hle
        simp [hexact z hz2]
      _ = 0 := supNormOn_zero _
  exact ⟨ht, hβ, hker, fun k ↦ barycentricEval_support ht (hβ k), hs_interp, hnum_poly,
    hden_poly, hexact, hpole, hrat0⟩

end LoewnerSampleNet

/-! ### 4. Vandermonde-with-Arnoldi -/

section VandermondeArnoldi

/-- Vandermonde-with-Arnoldi evaluation and orthonormality theorem for a diagonal sample-node
matrix `A = Matrix.diagonal z` (`z : Fin M → ℂ`) and a `k`-step Arnoldi decomposition `hA` with
`1 ≤ k`:
1. `Q` has orthonormal columns (`Qᴴ * Q = 1` and Euclidean $L^2$ norm preservation
   `∑ i, ‖(Q *ᵥ v) i‖ ^ 2 = ∑ j, ‖v j‖ ^ 2`);
2. for every polynomial `p : ℂ[X]` with `p.natDegree < k`, pointwise polynomial evaluation on the
   weighted starting vector `Q *ᵥ e₀` equals `Q *ᵥ ((aeval H p) *ᵥ e₀)`;
3. projecting by `Qᴴ` recovers `(aeval H p) *ᵥ e₀`;
4. the $L^2$ norm on the sample grid `z` equals the coefficient $L^2$ norm of `(aeval H p) *ᵥ e₀`.
-/
theorem vandermonde_arnoldi_eval_and_orthonormal {M k : ℕ} (hk : 1 ≤ k) (z : Fin M → ℂ)
    {Q : Matrix (Fin M) (Fin k) ℂ} {H : Matrix (Fin k) (Fin k) ℂ} {h_sub : ℂ}
    {q_next : EuclideanSpace ℂ (Fin M)}
    (hA : (Matrix.diagonal z).IsArnoldiDecomp Q H h_sub q_next) :
    (Qᴴ * Q = 1 ∧
      ∀ v : Fin k → ℂ, ∑ i : Fin M, ‖(Q *ᵥ v) i‖ ^ 2 = ∑ j : Fin k, ‖v j‖ ^ 2) ∧
      (∀ p : ℂ[X], p.natDegree < k →
        (fun i ↦ p.eval (z i) * (Q *ᵥ Pi.single ⟨0, hk⟩ 1) i) =
          Q *ᵥ ((aeval H p) *ᵥ Pi.single ⟨0, hk⟩ 1)) ∧
      (∀ p : ℂ[X], p.natDegree < k →
        Qᴴ *ᵥ (fun i ↦ p.eval (z i) * (Q *ᵥ Pi.single ⟨0, hk⟩ 1) i) =
          (aeval H p) *ᵥ Pi.single ⟨0, hk⟩ 1) ∧
      (∀ p : ℂ[X], p.natDegree < k →
        ∑ i : Fin M, ‖p.eval (z i) * (Q *ᵥ Pi.single ⟨0, hk⟩ 1) i‖ ^ 2 =
          ∑ j : Fin k, ‖((aeval H p) *ᵥ Pi.single ⟨0, hk⟩ 1) j‖ ^ 2) := by
  have hQ : Qᴴ * Q = 1 := (Matrix.isArnoldiDecomp_iff.mp hA).1
  have hnorm : ∀ v : Fin k → ℂ,
      ∑ i : Fin M, ‖(Q *ᵥ v) i‖ ^ 2 = ∑ j : Fin k, ‖v j‖ ^ 2 := by
    intro v
    have hC : ((∑ i : Fin M, ‖(Q *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) =
        ((∑ j : Fin k, ‖v j‖ ^ 2 : ℝ) : ℂ) := by
      have hmul_conj : ∀ w : ℂ, (‖w‖ : ℂ) ^ 2 = star w * w := fun w ↦ by
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
        rfl
      calc
        ((∑ i : Fin M, ‖(Q *ᵥ v) i‖ ^ 2 : ℝ) : ℂ)
            = ∑ i : Fin M, star ((Q *ᵥ v) i) * (Q *ᵥ v) i := by
              push_cast
              refine Finset.sum_congr rfl fun i _ ↦ hmul_conj _
        _ = star (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) := rfl
        _ = (star v ᵥ* Qᴴ) ⬝ᵥ (Q *ᵥ v) := by rw [Matrix.star_mulVec]
        _ = star v ⬝ᵥ (Qᴴ *ᵥ (Q *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star v ⬝ᵥ ((Qᴴ * Q) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = star v ⬝ᵥ v := by rw [hQ, Matrix.one_mulVec]
        _ = ∑ j : Fin k, star (v j) * v j := rfl
        _ = ((∑ j : Fin k, ‖v j‖ ^ 2 : ℝ) : ℂ) := by
              push_cast
              refine Finset.sum_congr rfl fun j _ ↦ (hmul_conj _).symm
    exact Complex.ofReal_injective hC
  have hne : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have heval : ∀ p : ℂ[X], p.natDegree < k →
      (fun i ↦ p.eval (z i) * (Q *ᵥ Pi.single ⟨0, hk⟩ 1) i) =
        Q *ᵥ ((aeval H p) *ᵥ Pi.single ⟨0, hk⟩ 1) := by
    intro p hp
    have hp_lt : p ∈ Polynomial.degreeLT ℂ k := by
      rw [Polynomial.mem_degreeLT]
      by_cases hp0 : p = 0
      · subst hp0
        simp
      · rw [Polynomial.degree_eq_natDegree hp0]
        exact WithBot.coe_lt_coe.mpr hp
    have hdiag : aeval (Matrix.diagonal z) p = Matrix.diagonal (fun i ↦ p.eval (z i)) := by
      have h1 : Matrix.diagonal z =
          (1 : Matrix (Fin M) (Fin M) ℂ) * Matrix.diagonal z * 1⁻¹ := by simp
      simpa using Matrix.aeval_conj_diagonal
        (V := (1 : Matrix (Fin M) (Fin M) ℂ)) isUnit_one z h1 p
    have hmul := @Matrix.IsArnoldiDecomp.aeval_mulVec_single_zero
      (Fin M) ℂ _ _ _ (Matrix.diagonal z) k hne Q H h_sub q_next hA p hp_lt
    ext i
    have hmul_i := congr_fun hmul i
    rw [hdiag, Matrix.mulVec_diagonal] at hmul_i
    exact hmul_i
  refine ⟨⟨hQ, hnorm⟩, heval, ?_, ?_⟩
  · intro p hp
    rw [heval p hp, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  · intro p hp
    calc
      ∑ i : Fin M, ‖p.eval (z i) * (Q *ᵥ Pi.single ⟨0, hk⟩ 1) i‖ ^ 2
          = ∑ i : Fin M, ‖(Q *ᵥ ((aeval H p) *ᵥ Pi.single ⟨0, hk⟩ 1)) i‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [congr_fun (heval p hp) i]
      _ = ∑ j : Fin k, ‖((aeval H p) *ᵥ Pi.single ⟨0, hk⟩ 1) j‖ ^ 2 := hnorm _

/-- Concrete nontrivial Vandermonde-with-Arnoldi witness on `Fin 2` with sample nodes
`z = ![(1 : ℂ), -1]`, Krylov dimension `k = 1`, normalized constant column `Q = ![c, c]`
(`c = (Real.sqrt 2)⁻¹`), zero Hessenberg matrix `H = 0`, subdiagonal `h_sub = 1`, and orthogonal
unit residual vector `q_next = ![c, -c]`. -/
theorem vandermonde_arnoldi_diagonal_witness :
    let z : Fin 2 → ℂ := ![1, -1]
    let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    let Q : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ c
    let H : Matrix (Fin 1) (Fin 1) ℂ := 0
    let h_sub : ℂ := 1
    let q_next : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then c else -c)
    (Matrix.diagonal z).IsArnoldiDecomp Q H h_sub q_next ∧
      Qᴴ * Q = 1 ∧
      (∀ p : ℂ[X], p.natDegree < 1 →
        (fun i ↦ p.eval (z i) * (Q *ᵥ Pi.single ⟨0, Nat.one_pos⟩ 1) i) =
          Q *ᵥ ((aeval H p) *ᵥ Pi.single ⟨0, Nat.one_pos⟩ 1)) ∧
      (∀ p : ℂ[X], p.natDegree < 1 →
        ∑ i : Fin 2, ‖p.eval (z i) * (Q *ᵥ Pi.single ⟨0, Nat.one_pos⟩ 1) i‖ ^ 2 =
          ∑ j : Fin 1, ‖((aeval H p) *ᵥ Pi.single ⟨0, Nat.one_pos⟩ 1) j‖ ^ 2) := by
  intro z c Q H h_sub q_next
  have hc_conj : star c = c := by
    change star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hc_sq : c * c = (2⁻¹ : ℂ) := by
    change ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2⁻¹ : ℂ)
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hQ_ortho : Qᴴ * Q = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq, Q, hc_conj, hc_sq]
    norm_num
  have hq_ortho : Qᴴ.toEuclideanLin q_next = 0 := by
    apply WithLp.ofLp_injective 2
    ext j
    fin_cases j
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      Matrix.of_apply, Fin.sum_univ_two, Q, q_next, hc_conj]
    simp
  have hq_norm : ‖q_next‖ = 1 := by
    have hnorm_sq : ‖q_next‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, q_next]
      have h0 : ‖(c : ℂ)‖ ^ 2 = 2⁻¹ := by
        rw [show c = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) from rfl, ← Complex.ofReal_inv, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, h10, norm_neg, h0]
      norm_num
    nlinarith [norm_nonneg q_next]
  have hH : H.IsUpperHessenberg := by
    rw [Matrix.isUpperHessenberg_fin_iff]
    intro i j hij
    fin_cases i
    fin_cases j
    omega
  have hAQ : Matrix.diagonal z * Q = Q * H + Matrix.of fun i (j : Fin 1) ↦
      if (j : ℕ) + 1 = 1 then h_sub * q_next.ofLp i else 0 := by
    ext i j
    fin_cases j
    fin_cases i <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply, z, Q, H, h_sub, q_next]
  have hA : (Matrix.diagonal z).IsArnoldiDecomp Q H h_sub q_next := by
    rw [Matrix.isArnoldiDecomp_iff]
    exact ⟨hQ_ortho, hq_ortho, Or.inr hq_norm, hH, hAQ⟩
  have hmain := vandermonde_arnoldi_eval_and_orthonormal (hk := le_rfl) z hA
  exact ⟨hA, hmain.1.1, hmain.2.1, hmain.2.2.2⟩

end VandermondeArnoldi

end Papers.arxiv_2501_00902
