module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liding Xu, Ye-Chao Liu, Sebastian Pokutta,
   "Convex semidefinite tensor optimization and quantum entanglement", arXiv:2511.05258,
   https://arxiv.org/abs/2511.05258v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05258.Defs

import PaperLib.AlgebraicGeometry.Real.ConicCaratheodory
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Matrix.Spectrum

/-!
# PSD Tensor Cones, Compact Factorizations, Smooth Lifts, and Separable States

Geometry of the real and complex positive-semidefinite (PSD) tensor cones
$\mathrm{PSDT}_{\mathbb{F}}(\mathbf{d})$, compact factorization sizes, smooth lifting maps
$\Psi$, separable quantum states $\mathrm{Sep}(\mathbf{d})$, and the unipartite reduction to
matrix PSD cones for *Convex semidefinite tensor optimization and quantum entanglement*
(`arXiv:2511.05258v1`).

## Main declarations

- **Identity tensors and product-tensor scaling**: `Papers.arxiv_2511_05258.realId`,
  `Papers.arxiv_2511_05258.hermId`, `Papers.arxiv_2511_05258.realProdTensor_zero`,
  `Papers.arxiv_2511_05258.hermProdTensor_zero`,
  `Papers.arxiv_2511_05258.realProdTensor_update_smul`,
  `Papers.arxiv_2511_05258.hermProdTensor_update_smul`.
- **PSD tensor cones and separable states**: `Papers.arxiv_2511_05258.realPsdtCone`,
  `Papers.arxiv_2511_05258.hermPsdtCone`, `Papers.arxiv_2511_05258.realPsdtCone_le_psdCone`,
  `Papers.arxiv_2511_05258.hermPsdtCone_le_hermPsdCone`,
  `Papers.arxiv_2511_05258.isSalient_realPsdtCone`,
  `Papers.arxiv_2511_05258.isSalient_hermPsdtCone`, `Papers.arxiv_2511_05258.separableStates`,
  `Papers.arxiv_2511_05258.convex_separableStates`,
  `Papers.arxiv_2511_05258.isCompact_separableStates`,
  `Papers.arxiv_2511_05258.separableStates_eq_convexHull_pure`,
  `Papers.arxiv_2511_05258.maximallyMixedState_mem_separableStates`,
  `Papers.arxiv_2511_05258.hermDensityProd_mem_separableStates`.
- **Compact factorization and smooth lifts**:
  `Papers.arxiv_2511_05258.IsCompactFactorizationSizeReal`,
  `Papers.arxiv_2511_05258.IsCompactFactorizationSizeHerm`,
  `Papers.arxiv_2511_05258.isCompactFactorizationSizeReal_finrank`,
  `Papers.arxiv_2511_05258.isCompactFactorizationSizeHerm_finrank`,
  `Papers.arxiv_2511_05258.exists_compactFactorizationSize_real`,
  `Papers.arxiv_2511_05258.exists_compactFactorizationSize_herm`,
  `Papers.arxiv_2511_05258.realLiftMap`, `Papers.arxiv_2511_05258.hermLiftMap`,
  `Papers.arxiv_2511_05258.contDiff_realLiftMap`,
  `Papers.arxiv_2511_05258.contDiff_hermLiftMap`,
  `Papers.arxiv_2511_05258.range_realLiftMap_eq_realPsdtCone`,
  `Papers.arxiv_2511_05258.range_hermLiftMap_eq_hermPsdtCone`.
- **Unipartite equivalence**: `Papers.arxiv_2511_05258.unipartiteSymmEquiv`,
  `Papers.arxiv_2511_05258.unipartiteHermEquiv`,
  `Papers.arxiv_2511_05258.mem_realPsdtCone_unipartite_iff`,
  `Papers.arxiv_2511_05258.mem_hermPsdtCone_unipartite_iff`,
  `Papers.arxiv_2511_05258.mem_separableStates_unipartite_iff`.

## Source correspondence

Corresponds to `paperv2.tex` (`arXiv:2511.05258v1`):
- Eq. (1), Eq. (2): `Papers.arxiv_2511_05258.realPsdtCone`,
  `Papers.arxiv_2511_05258.hermPsdtCone`, `Papers.arxiv_2511_05258.separableStates`,
  `Papers.arxiv_2511_05258.separableStates_eq_convexHull_pure`.
- Section 1 (`m = 1` unipartite reduction): `Papers.arxiv_2511_05258.unipartiteSymmEquiv`,
  `Papers.arxiv_2511_05258.unipartiteHermEquiv`,
  `Papers.arxiv_2511_05258.mem_realPsdtCone_unipartite_iff`,
  `Papers.arxiv_2511_05258.mem_hermPsdtCone_unipartite_iff`,
  `Papers.arxiv_2511_05258.mem_separableStates_unipartite_iff`.
- Proposition 1: `Papers.arxiv_2511_05258.IsCompactFactorizationSizeReal`,
  `Papers.arxiv_2511_05258.IsCompactFactorizationSizeHerm`,
  `Papers.arxiv_2511_05258.isCompactFactorizationSizeReal_finrank`,
  `Papers.arxiv_2511_05258.isCompactFactorizationSizeHerm_finrank`,
  `Papers.arxiv_2511_05258.exists_compactFactorizationSize_real`,
  `Papers.arxiv_2511_05258.exists_compactFactorizationSize_herm`.
- Eq. (3), Remark 2:
  `Papers.arxiv_2511_05258.RealLiftSpace`, `Papers.arxiv_2511_05258.HermLiftSpace`,
  `Papers.arxiv_2511_05258.realLiftMap`, `Papers.arxiv_2511_05258.hermLiftMap`,
  `Papers.arxiv_2511_05258.contDiff_realLiftMap`,
  `Papers.arxiv_2511_05258.contDiff_hermLiftMap`,
  `Papers.arxiv_2511_05258.range_realLiftMap_eq_realPsdtCone`,
  `Papers.arxiv_2511_05258.range_hermLiftMap_eq_hermPsdtCone`.

## Formalization Notes

None.
-/

public section

open scoped ComplexOrder Kronecker

namespace Papers.arxiv_2511_05258

/-! ### Identity tensors and trace identities -/

/-- Real identity matrix in `RealTensorSpace d`. -/
def realId {m : ℕ} (d : Fin m → ℕ) : RealTensorSpace d :=
  Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one

/-- Underlying matrix of `Papers.arxiv_2511_05258.realId d`. -/
@[simp, grind =] lemma toMatrix_realId {m : ℕ} (d : Fin m → ℕ) :
    (realId d).toMatrix = (1 : Matrix (TensorIdx d) (TensorIdx d) ℝ) := by rfl

/-- Complex Hermitian identity matrix in `HermTensorSpace d`. -/
def hermId {m : ℕ} (d : Fin m → ℕ) : HermTensorSpace d :=
  Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one

/-- Underlying matrix of `Papers.arxiv_2511_05258.hermId d`. -/
@[simp, grind =] lemma toMatrix_hermId {m : ℕ} (d : Fin m → ℕ) :
    (hermId d).toMatrix = (1 : Matrix (TensorIdx d) (TensorIdx d) ℂ) := by rfl

/-- Real Frobenius inner product with `realId d` extracts the matrix trace. -/
@[simp] theorem inner_realId_left {m : ℕ} {d : Fin m → ℕ} (w : RealTensorSpace d) :
    inner ℝ (realId d) w = w.toMatrix.trace := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, toMatrix_realId, Matrix.one_mul]

/-- Real Frobenius inner product with `hermId d` extracts `(w.toMatrix.trace).re`. -/
@[simp] theorem inner_hermId_left {m : ℕ} {d : Fin m → ℕ} (w : HermTensorSpace d) :
    inner ℝ (hermId d) w = (w.toMatrix.trace).re := by
  rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, toMatrix_hermId, Matrix.one_mul]

/-- Expresses `maximallyMixedState d` in terms of `hermId d`. -/
theorem maximallyMixedState_eq_smul_hermId {m : ℕ} (d : Fin m → ℕ) :
    maximallyMixedState d = ((ambientDim d : ℝ)⁻¹) • hermId d := by rfl

/-! ### Product-tensor zero, scaling, and norm-reduction lemmas -/

/-- Setting all modes of a nonempty (`0 < m`) real product vector tuple to `0` produces `0`. -/
theorem realProdTensor_zero {m : ℕ} {d : Fin m → ℕ} (hm : 0 < m) :
    realProdTensor (0 : ∀ k, EuclideanSpace ℝ (Fin (d k))) = 0 := by
  ext σ τ
  simp only [toMatrix_realProdTensor_apply, Pi.zero_apply, WithLp.ofLp_zero, mul_zero,
    map_zero, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) rfl

/-- Setting all modes of a nonempty (`0 < m`) complex product vector tuple to `0` produces `0`. -/
theorem hermProdTensor_zero {m : ℕ} {d : Fin m → ℕ} (hm : 0 < m) :
    hermProdTensor (0 : ∀ k, EuclideanSpace ℂ (Fin (d k))) = 0 := by
  ext σ τ
  simp only [toMatrix_hermProdTensor_apply, Pi.zero_apply, WithLp.ofLp_zero, star_zero,
    mul_zero, map_zero, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) rfl

/-- Scaling mode `k₀` of `realProdTensor` by `c : ℝ` scales the tensor by `c ^ 2`. -/
theorem realProdTensor_update_smul {m : ℕ} {d : Fin m → ℕ}
    (x : ∀ k, EuclideanSpace ℝ (Fin (d k))) (k₀ : Fin m) (c : ℝ) :
    realProdTensor (Function.update x k₀ (c • x k₀)) = (c ^ 2) • realProdTensor x := by
  classical
  ext σ τ
  simp only [toMatrix_realProdTensor_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
  have hrest :
      (∏ j ∈ Finset.univ.erase k₀,
          (Function.update x k₀ (c • x k₀) j).ofLp (σ j) *
            (Function.update x k₀ (c • x k₀) j).ofLp (τ j)) =
        ∏ j ∈ Finset.univ.erase k₀, (x j).ofLp (σ j) * (x j).ofLp (τ j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Scaling mode `k₀` of `hermProdTensor` by `c : ℝ` scales the tensor by `c ^ 2`. -/
theorem hermProdTensor_update_smul {m : ℕ} {d : Fin m → ℕ}
    (x : ∀ k, EuclideanSpace ℂ (Fin (d k))) (k₀ : Fin m) (c : ℝ) :
    hermProdTensor (Function.update x k₀ (c • x k₀)) = (c ^ 2) • hermProdTensor x := by
  classical
  ext σ τ
  simp only [toMatrix_hermProdTensor_apply, map_smul, Matrix.smul_apply, Complex.real_smul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
  have hrest :
      (∏ j ∈ Finset.univ.erase k₀,
          (Function.update x k₀ (c • x k₀) j).ofLp (σ j) *
            star ((Function.update x k₀ (c • x k₀) j).ofLp (τ j))) =
        ∏ j ∈ Finset.univ.erase k₀, (x j).ofLp (σ j) * star ((x j).ofLp (τ j)) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul, star_mul, RCLike.star_def,
    Complex.conj_ofReal]
  push_cast
  ring

/-- Either some mode vanishes (so `realProdTensor x = 0`) or `realProdTensor x` is a nonnegative
multiple of a unit-norm real product tensor. -/
theorem realProdTensor_eq_norm_smul {m : ℕ} {d : Fin m → ℕ}
    (x : ∀ k, EuclideanSpace ℝ (Fin (d k))) :
    (∃ k, x k = 0) ∧ realProdTensor x = 0 ∨
      ∃ y : ∀ k, EuclideanSpace ℝ (Fin (d k)),
        (∀ k, ‖y k‖ = 1) ∧ realProdTensor x = (∏ k : Fin m, ‖x k‖ ^ 2) • realProdTensor y := by
  by_cases hx : ∀ k, x k ≠ 0
  · right
    refine ⟨fun k ↦ ‖x k‖⁻¹ • x k, fun k ↦ ?_, ?_⟩
    · have hk : ‖x k‖ ≠ 0 := norm_ne_zero_iff.mpr (hx k)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hk]
    · ext σ τ
      simp only [toMatrix_realProdTensor_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        map_smul, Matrix.smul_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hk : ‖x k‖ ≠ 0 := norm_ne_zero_iff.mpr (hx k)
      field_simp [hk]
  · push Not at hx
    rcases hx with ⟨k₀, hk₀⟩
    refine .inl ⟨⟨k₀, hk₀⟩, ?_⟩
    ext σ τ
    simp only [toMatrix_realProdTensor_apply, map_zero, Matrix.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])

/-- Either some mode vanishes (so `hermProdTensor x = 0`) or `hermProdTensor x` is a nonnegative
multiple of a unit-norm complex product tensor. -/
theorem hermProdTensor_eq_norm_smul {m : ℕ} {d : Fin m → ℕ}
    (x : ∀ k, EuclideanSpace ℂ (Fin (d k))) :
    (∃ k, x k = 0) ∧ hermProdTensor x = 0 ∨
      ∃ y : ∀ k, EuclideanSpace ℂ (Fin (d k)),
        (∀ k, ‖y k‖ = 1) ∧ hermProdTensor x = (∏ k : Fin m, ‖x k‖ ^ 2) • hermProdTensor y := by
  by_cases hx : ∀ k, x k ≠ 0
  · right
    refine ⟨fun k ↦ (‖x k‖⁻¹ : ℝ) • x k, fun k ↦ ?_, ?_⟩
    · have hk : ‖x k‖ ≠ 0 := norm_ne_zero_iff.mpr (hx k)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hk]
    · ext σ τ
      simp only [toMatrix_hermProdTensor_apply, WithLp.ofLp_smul, Pi.smul_apply, map_smul,
        Matrix.smul_apply, Complex.real_smul]
      rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hk : (‖x k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hx k))
      simp only [star_mul, RCLike.star_def, map_inv₀, Complex.conj_ofReal, Complex.ofReal_inv,
        Complex.ofReal_pow]
      field_simp [hk]
  · push Not at hx
    rcases hx with ⟨k₀, hk₀⟩
    refine .inl ⟨⟨k₀, hk₀⟩, ?_⟩
    ext σ τ
    simp only [toMatrix_hermProdTensor_apply, map_zero, Matrix.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])

/-! ### Closedness of conic hulls over compact normalized bases -/

private lemma isClosed_conicHull_of_compact_sphere {P E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : P → E} (hf : Continuous f) {S : Set P} (hS_ne : S.Nonempty) (hS_comp : IsCompact S)
    (trMap : E →L[ℝ] ℝ) (htr_S : ∀ y ∈ S, trMap (f y) = 1)
    (hscale : ∀ x : P, f x = 0 ∨ ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ S, f x = t • f y) :
    IsClosed (PointedCone.hull ℝ (Set.range f) : Set E) := by
  let B : Set E := convexHull ℝ (f '' S)
  have hB_comp : IsCompact B := IsCompact.convexHull (hS_comp.image hf)
  have hB_ne : B.Nonempty := (hS_ne.image f).convexHull
  have hB_tr : ∀ b ∈ B, trMap b = 1 := fun b hb ↦ by
    have hsub : B ⊆ {w : E | trMap w = 1} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩; exact htr_S y hy
      · intro x hx y hy a b _ _ hab
        change trMap (a • x + b • y) = 1
        rw [map_add, map_smul, map_smul, hx, hy, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]
    exact hsub hb
  let Kset : Set E := {w | ∃ t : ℝ, 0 ≤ t ∧ ∃ b ∈ B, w = t • b}
  have hK_eq : (PointedCone.hull ℝ (Set.range f) : Set E) = Kset := by
    refine Set.Subset.antisymm ?_ ?_
    · have hB_conv : Convex ℝ B := convex_convexHull ℝ _
      let C : PointedCone ℝ E :=
        { carrier := Kset
          zero_mem' := let ⟨b₀, hb₀⟩ := hB_ne; ⟨0, le_rfl, b₀, hb₀, (zero_smul ℝ b₀).symm⟩
          add_mem' := by
            rintro _ _ ⟨t₁, ht₁, b₁, hb₁, rfl⟩ ⟨t₂, ht₂, b₂, hb₂, rfl⟩
            rcases eq_or_lt_of_le (add_nonneg ht₁ ht₂) with h0 | hpos
            · have h1 : t₁ = 0 := by linarith
              have h2 : t₂ = 0 := by linarith
              subst h1; subst h2
              exact ⟨0, le_rfl, b₁, hb₁, by simp⟩
            · refine ⟨t₁ + t₂, hpos.le,
                (t₁ / (t₁ + t₂)) • b₁ + (t₂ / (t₁ + t₂)) • b₂,
                hB_conv hb₁ hb₂ (div_nonneg ht₁ hpos.le) (div_nonneg ht₂ hpos.le) ?_, ?_⟩
              · rw [← add_div, div_self hpos.ne']
              · rw [smul_add, smul_smul, smul_smul,
                  mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']
          smul_mem' := by
            rintro r _ ⟨t, ht, b, hb, rfl⟩
            exact ⟨r.1 * t, mul_nonneg r.2 ht, b, hb, by rw [← smul_smul]; rfl⟩ }
      refine (Submodule.span_le.mpr ?_ : PointedCone.hull ℝ (Set.range f) ≤ C)
      rintro _ ⟨x, rfl⟩
      rcases hscale x with h0 | ⟨t, ht, y, hy, hxy⟩
      · rw [h0]; exact C.zero_mem
      · exact ⟨t, ht, f y, subset_convexHull ℝ _ ⟨y, hy, rfl⟩, hxy⟩
    · rintro _ ⟨t, ht, b, hb, rfl⟩
      have hB_sub : B ⊆ (PointedCone.hull ℝ (Set.range f) : Set E) :=
        convexHull_min (fun _ ⟨y, _, hy⟩ ↦ hy ▸ PointedCone.subset_hull ⟨y, rfl⟩)
          (PointedCone.hull ℝ _).convex
      exact (PointedCone.hull ℝ _).smul_mem ht (hB_sub hb)
  rw [hK_eq, ← isSeqClosed_iff_isClosed]
  intro seq w hseq hlim
  choose t ht b hb heq using hseq
  have htr_lim : Filter.Tendsto (fun n ↦ trMap (seq n)) Filter.atTop (nhds (trMap w)) :=
    (trMap.continuous.tendsto w).comp hlim
  have ht_eq : ∀ n, trMap (seq n) = t n := fun n ↦ by
    rw [heq n, map_smul, hB_tr _ (hb n), smul_eq_mul, mul_one]
  simp_rw [ht_eq] at htr_lim
  have ht_nn : 0 ≤ trMap w := ge_of_tendsto htr_lim (Filter.Eventually.of_forall ht)
  obtain ⟨b_star, hb_star, φ, hφ_mono, hφ_lim⟩ := hB_comp.tendsto_subseq hb
  have hseq_sub : Filter.Tendsto (fun n ↦ seq (φ n)) Filter.atTop (nhds w) :=
    hlim.comp hφ_mono.tendsto_atTop
  have htb_lim :
      Filter.Tendsto (fun n ↦ t (φ n) • b (φ n)) Filter.atTop (nhds (trMap w • b_star)) :=
    (htr_lim.comp hφ_mono.tendsto_atTop).smul hφ_lim
  have htb_eq : (fun n ↦ t (φ n) • b (φ n)) = fun n ↦ seq (φ n) :=
    funext fun n ↦ (heq (φ n)).symm
  rw [htb_eq] at htb_lim
  exact ⟨trMap w, ht_nn, b_star, hb_star, tendsto_nhds_unique hseq_sub htb_lim⟩

/-- Closedness of the conic hull of rank-one real product tensors in `RealTensorSpace d`. -/
theorem isClosed_hull_range_realProdTensor {m : ℕ} (d : Fin m → ℕ) :
    IsClosed
      (PointedCone.hull ℝ (Set.range (realProdTensor (d := d))) : Set (RealTensorSpace d)) := by
  by_cases hd : ∀ k, 0 < d k
  · let S : Set (∀ k, EuclideanSpace ℝ (Fin (d k))) :=
      Set.univ.pi fun k ↦ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d k))) 1
    refine isClosed_conicHull_of_compact_sphere continuous_realProdTensor
      ⟨fun k ↦ EuclideanSpace.single ⟨0, hd k⟩ 1, fun k _ ↦ by simp⟩
      (isCompact_univ_pi fun k ↦ isCompact_sphere 0 1)
      (innerSL ℝ (realId d))
      (fun y hy ↦ by
        rw [innerSL_apply_apply, inner_realId_left, trace_toMatrix_realProdTensor]
        exact Finset.prod_eq_one fun k _ ↦ by
          have hnk : ‖y k‖ = 1 := by simpa [S] using hy k (Set.mem_univ k)
          simp [hnk])
      fun x ↦ by
        rcases realProdTensor_eq_norm_smul x with ⟨_, h0⟩ | ⟨y, hy, hxy⟩
        · exact .inl h0
        · exact .inr ⟨∏ k, ‖x k‖ ^ 2, Finset.prod_nonneg fun k _ ↦ sq_nonneg _,
            y, fun k _ ↦ by simpa [S] using hy k, hxy⟩
  · push Not at hd
    rcases hd with ⟨k₀, hk₀⟩
    have : IsEmpty (Fin (d k₀)) := ⟨fun x ↦ absurd x.isLt (by omega)⟩
    have : IsEmpty (TensorIdx d) := ⟨fun σ ↦ IsEmpty.false (σ k₀)⟩
    have : Finite (RealTensorSpace d) := Finite.of_subsingleton
    exact (Set.toFinite _).isClosed

/-- Closedness of the conic hull of rank-one complex Hermitian product tensors in
`HermTensorSpace d`. -/
theorem isClosed_hull_range_hermProdTensor {m : ℕ} (d : Fin m → ℕ) :
    IsClosed
      (PointedCone.hull ℝ (Set.range (hermProdTensor (d := d))) : Set (HermTensorSpace d)) := by
  by_cases hd : ∀ k, 0 < d k
  · let S : Set (∀ k, EuclideanSpace ℂ (Fin (d k))) :=
      Set.univ.pi fun k ↦ Metric.sphere (0 : EuclideanSpace ℂ (Fin (d k))) 1
    refine isClosed_conicHull_of_compact_sphere continuous_hermProdTensor
      ⟨fun k ↦ EuclideanSpace.single ⟨0, hd k⟩ 1, fun k _ ↦ by simp⟩
      (isCompact_univ_pi fun k ↦ isCompact_sphere 0 1)
      (innerSL ℝ (hermId d))
      (fun y hy ↦ by
        rw [innerSL_apply_apply, inner_hermId_left, trace_toMatrix_hermProdTensor,
          ← Complex.ofReal_prod, Complex.ofReal_re]
        exact Finset.prod_eq_one fun k _ ↦ by
          have hnk : ‖y k‖ = 1 := by simpa [S] using hy k (Set.mem_univ k)
          simp [hnk])
      fun x ↦ by
        rcases hermProdTensor_eq_norm_smul x with ⟨_, h0⟩ | ⟨y, hy, hxy⟩
        · exact .inl h0
        · exact .inr ⟨∏ k, ‖x k‖ ^ 2, Finset.prod_nonneg fun k _ ↦ sq_nonneg _,
            y, fun k _ ↦ by simpa [S] using hy k, hxy⟩
  · push Not at hd
    rcases hd with ⟨k₀, hk₀⟩
    have : IsEmpty (Fin (d k₀)) := ⟨fun x ↦ absurd x.isLt (by omega)⟩
    have : IsEmpty (TensorIdx d) := ⟨fun σ ↦ IsEmpty.false (σ k₀)⟩
    have : Finite (HermTensorSpace d) := Finite.of_subsingleton
    exact (Set.toFinite _).isClosed

/-! ### Real and complex PSD tensor cones and separable states -/

/-- Real positive-semidefinite tensor cone
$\mathrm{PSDT}_{\mathbb{R}}(\mathbf{d}) = \mathrm{cone}\{ \bigotimes_k x_k x_k^\top \}$. -/
@[expose] noncomputable def realPsdtCone {m : ℕ} (d : Fin m → ℕ) :
    ProperCone ℝ (RealTensorSpace d) where
  toSubmodule := PointedCone.hull ℝ (Set.range (realProdTensor (d := d)))
  isClosed' := isClosed_hull_range_realProdTensor d

/-- Definitional carrier formula for `Papers.arxiv_2511_05258.realPsdtCone`. -/
lemma realPsdtCone_def {m : ℕ} (d : Fin m → ℕ) :
    (realPsdtCone d : Set (RealTensorSpace d)) =
      (PointedCone.hull ℝ (Set.range (realProdTensor (d := d))) : Set (RealTensorSpace d)) :=
  by rfl

/-- Membership in `realPsdtCone d` means membership in `PointedCone.hull ℝ (Set.range
realProdTensor)`. -/
@[simp, grind =] lemma mem_realPsdtCone_iff {m : ℕ} {d : Fin m → ℕ} {w : RealTensorSpace d} :
    w ∈ realPsdtCone d ↔ w ∈ PointedCone.hull ℝ (Set.range (realProdTensor (d := d))) :=
  by exact .rfl

/-- Complex Hermitian positive-semidefinite tensor cone
$\mathrm{PSDT}_{\mathbb{C}}(\mathbf{d}) = \mathrm{cone}\{ \bigotimes_k x_k x_k^\dagger \}$. -/
@[expose] noncomputable def hermPsdtCone {m : ℕ} (d : Fin m → ℕ) :
    ProperCone ℝ (HermTensorSpace d) where
  toSubmodule := PointedCone.hull ℝ (Set.range (hermProdTensor (d := d)))
  isClosed' := isClosed_hull_range_hermProdTensor d

/-- Definitional carrier formula for `Papers.arxiv_2511_05258.hermPsdtCone`. -/
lemma hermPsdtCone_def {m : ℕ} (d : Fin m → ℕ) :
    (hermPsdtCone d : Set (HermTensorSpace d)) =
      (PointedCone.hull ℝ (Set.range (hermProdTensor (d := d))) : Set (HermTensorSpace d)) :=
  by rfl

/-- Membership in `hermPsdtCone d` means membership in `PointedCone.hull ℝ (Set.range
hermProdTensor)`. -/
@[simp, grind =] lemma mem_hermPsdtCone_iff {m : ℕ} {d : Fin m → ℕ} {w : HermTensorSpace d} :
    w ∈ hermPsdtCone d ↔ w ∈ PointedCone.hull ℝ (Set.range (hermProdTensor (d := d))) :=
  by exact .rfl

/-- Every rank-one real product tensor lies in `realPsdtCone d`. -/
theorem realProdTensor_mem_realPsdtCone {m : ℕ} {d : Fin m → ℕ}
    (x : ∀ k, EuclideanSpace ℝ (Fin (d k))) : realProdTensor x ∈ realPsdtCone d :=
  PointedCone.subset_hull ⟨x, rfl⟩

/-- Every rank-one complex product tensor lies in `hermPsdtCone d`. -/
theorem hermProdTensor_mem_hermPsdtCone {m : ℕ} {d : Fin m → ℕ}
    (x : ∀ k, EuclideanSpace ℂ (Fin (d k))) : hermProdTensor x ∈ hermPsdtCone d :=
  PointedCone.subset_hull ⟨x, rfl⟩

/-- Every real PSD tensor reshapes to a positive-semidefinite symmetric matrix. -/
theorem realPsdtCone_le_psdCone {m : ℕ} (d : Fin m → ℕ) :
    realPsdtCone d ≤ ProperCone.psdCone (TensorIdx d) := by
  intro w hw
  change w ∈ (ProperCone.psdCone (TensorIdx d) : Set (RealTensorSpace d))
  rw [mem_realPsdtCone_iff] at hw
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨x, rfl⟩
    exact posSemidef_toMatrix_realProdTensor x
  · exact (ProperCone.psdCone _).zero_mem
  · intro _ _ _ _ hx hy
    exact (ProperCone.psdCone _).add_mem hx hy
  · intro r _ _ hx
    exact (ProperCone.psdCone _).smul_mem hx r.2

/-- Every complex Hermitian PSD tensor reshapes to a positive-semidefinite Hermitian matrix. -/
theorem hermPsdtCone_le_hermPsdCone {m : ℕ} (d : Fin m → ℕ) :
    hermPsdtCone d ≤ ProperCone.hermPsdCone (TensorIdx d) := by
  intro w hw
  change w ∈ (ProperCone.hermPsdCone (TensorIdx d) : Set (HermTensorSpace d))
  rw [mem_hermPsdtCone_iff] at hw
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨x, rfl⟩
    exact posSemidef_toMatrix_hermProdTensor x
  · exact (ProperCone.hermPsdCone _).zero_mem
  · intro _ _ _ _ hx hy
    exact (ProperCone.hermPsdCone _).add_mem hx hy
  · intro r _ _ hx
    exact (ProperCone.hermPsdCone _).smul_mem hx r.2

/-- `realPsdtCone d` is salient (pointed). -/
theorem isSalient_realPsdtCone {m : ℕ} (d : Fin m → ℕ) : (realPsdtCone d).IsSalient :=
  (ProperCone.isSalient_psdCone (TensorIdx d)).anti (realPsdtCone_le_psdCone d)

/-- `hermPsdtCone d` is salient (pointed). -/
theorem isSalient_hermPsdtCone {m : ℕ} (d : Fin m → ℕ) : (hermPsdtCone d).IsSalient :=
  (ProperCone.isSalient_hermPsdCone (TensorIdx d)).anti (hermPsdtCone_le_hermPsdCone d)

/-- Set of separable quantum states $\mathrm{Sep}(\mathbf{d}) = \{ \mathbf{y} \in
\mathrm{PSDT}_{\mathbb{C}}(\mathbf{d}) \mid \mathrm{tr}(\mathbf{y}) = 1 \}$. -/
@[expose] def separableStates {m : ℕ} (d : Fin m → ℕ) : Set (HermTensorSpace d) :=
  {y ∈ (hermPsdtCone d : Set (HermTensorSpace d)) | y.toMatrix.trace = 1}

/-- Definitional formula for `Papers.arxiv_2511_05258.separableStates`. -/
lemma separableStates_def {m : ℕ} (d : Fin m → ℕ) :
    separableStates d = {y ∈ (hermPsdtCone d : Set (HermTensorSpace d)) | y.toMatrix.trace = 1} :=
  by rfl

/-- Membership in `separableStates d` means membership in `hermPsdtCone d` and unit trace. -/
@[simp, grind =] lemma mem_separableStates_iff {m : ℕ} {d : Fin m → ℕ} {y : HermTensorSpace d} :
    y ∈ separableStates d ↔ y ∈ hermPsdtCone d ∧ y.toMatrix.trace = 1 :=
  by exact .rfl

/-- Every separable state is a density matrix (`separableStates d ⊆ densitySet`). -/
theorem separableStates_subset_densitySet {m : ℕ} (d : Fin m → ℕ) :
    separableStates d ⊆ densitySet (TensorIdx d) := fun _ hy ↦
  ⟨hermPsdtCone_le_hermPsdCone d hy.1, hy.2⟩

/-- `separableStates d` is convex. -/
theorem convex_separableStates {m : ℕ} (d : Fin m → ℕ) : Convex ℝ (separableStates d) := by
  rintro y₁ ⟨hy₁K, hy₁tr⟩ y₂ ⟨hy₂K, hy₂tr⟩ a b ha hb hab
  refine ⟨(hermPsdtCone d).convex hy₁K hy₂K ha hb hab, ?_⟩
  simp only [map_add, map_smul, Matrix.trace_add, Matrix.trace_smul, hy₁tr, hy₂tr,
    Complex.real_smul, mul_one]
  exact_mod_cast hab

/-- `separableStates d` is closed. -/
theorem isClosed_separableStates {m : ℕ} (d : Fin m → ℕ) : IsClosed (separableStates d) := by
  have htr : Continuous fun y : HermTensorSpace d ↦ y.toMatrix.trace :=
    (continuous_finsetSum Finset.univ fun i _ ↦ continuous_id.matrix_elem i i).comp
      Matrix.HermFrobenius.continuous_toMatrix
  exact (hermPsdtCone d).isClosed.inter (isClosed_singleton.preimage htr)

/-- `separableStates d` is compact. -/
theorem isCompact_separableStates {m : ℕ} (d : Fin m → ℕ) : IsCompact (separableStates d) :=
  (isCompact_densitySet (TensorIdx d)).of_isClosed_subset (isClosed_separableStates d)
    (separableStates_subset_densitySet d)

/-- Separable states equal the convex hull of pure separable product states when all subsystem
dimensions are positive. -/
theorem separableStates_eq_convexHull_pure {m : ℕ} {d : Fin m → ℕ} (hd : ∀ k, 0 < d k) :
    separableStates d =
      convexHull ℝ {y | ∃ x : ∀ k, EuclideanSpace ℂ (Fin (d k)),
        (∀ k, ‖x k‖ = 1) ∧ y = hermProdTensor x} := by
  classical
  let P : Set (HermTensorSpace d) :=
    {y | ∃ x : ∀ k, EuclideanSpace ℂ (Fin (d k)), (∀ k, ‖x k‖ = 1) ∧ y = hermProdTensor x}
  refine Set.Subset.antisymm ?_ ?_
  · intro y ⟨hyK, hytr⟩
    change y ∈ hermPsdtCone d at hyK
    rw [mem_hermPsdtCone_iff, PointedCone.mem_hull_set] at hyK
    rcases hyK with ⟨f, hf_sub, hf_nn, rfl⟩
    have hcoeff : ∀ g ∈ f.support, ∃ w ≥ (0 : ℝ), ∃ p ∈ P, w • p = f g • g ∧
        (g.toMatrix.trace).re * f g = w := by
      intro g hg
      obtain ⟨x, rfl⟩ := hf_sub hg
      have hfnn := hf_nn (hermProdTensor x)
      rcases hermProdTensor_eq_norm_smul x with ⟨_, h0⟩ | ⟨u, hu, hxu⟩
      · refine ⟨0, le_rfl, hermProdTensor (fun k ↦ EuclideanSpace.single ⟨0, hd k⟩ 1),
          ⟨_, fun k ↦ by simp, rfl⟩, ?_, ?_⟩
        · simp [h0]
        · simp [h0]
      · refine ⟨f (hermProdTensor x) * ∏ k, ‖x k‖ ^ 2,
          mul_nonneg hfnn (Finset.prod_nonneg fun k _ ↦ sq_nonneg _),
          hermProdTensor u, ⟨u, hu, rfl⟩, ?_, ?_⟩
        · rw [hxu, smul_smul, mul_comm]
        · rw [trace_toMatrix_hermProdTensor, ← Complex.ofReal_prod, Complex.ofReal_re]
          ring
    choose w hw_nn p hp_mem hwp htr_w using hcoeff
    let wfun : HermTensorSpace d → ℝ := fun g ↦ if hg : g ∈ f.support then w g hg else 0
    let pfun : HermTensorSpace d → HermTensorSpace d := fun g ↦
      if hg : g ∈ f.support then p g hg else
        hermProdTensor (fun k ↦ EuclideanSpace.single ⟨0, hd k⟩ 1)
    have hwf : ∀ g (hg : g ∈ f.support), wfun g = w g hg := fun g hg ↦ by
      dsimp [wfun]; split_ifs; rfl
    have hpf : ∀ g (hg : g ∈ f.support), pfun g = p g hg := fun g hg ↦ by
      dsimp [pfun]; split_ifs; rfl
    have hsum_eq : ∑ g ∈ f.support, wfun g • pfun g = f.sum fun x r ↦ r • x := by
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      rw [hwf g hg, hpf g hg, hwp g hg]
    have hsum_w : ∑ g ∈ f.support, wfun g = 1 := by
      have hre : ((∑ g ∈ f.support, f g • g).toMatrix.trace).re = 1 := by
        simpa [Finsupp.sum] using congrArg Complex.re hytr
      rw [map_sum, Matrix.trace_sum, Complex.re_sum] at hre
      have hterm : ∑ g ∈ f.support, ((f g • g).toMatrix.trace).re = ∑ g ∈ f.support, wfun g := by
        refine Finset.sum_congr rfl fun g hg ↦ ?_
        rw [hwf g hg]
        simp only [map_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [mul_comm, htr_w g hg]
      linarith
    rw [← hsum_eq]
    exact (convex_convexHull ℝ P).sum_mem
      (fun g hg ↦ by rw [hwf g hg]; exact hw_nn g hg)
      (by simp [hsum_w])
      (fun g hg ↦ subset_convexHull ℝ P (by rw [hpf g hg]; exact hp_mem g hg))
  · refine convexHull_min ?_ (convex_separableStates d)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hermProdTensor_mem_hermPsdtCone x, (hermProdTensor_mem_densitySet hx).2⟩

/-- When all local dimensions are positive, `maximallyMixedState d` is separable. -/
theorem maximallyMixedState_mem_separableStates {m : ℕ} {d : Fin m → ℕ} (hd : ∀ k, 0 < d k) :
    maximallyMixedState d ∈ separableStates d := by
  have h1 : hermId d =
      ∑ σ : TensorIdx d, hermProdTensor (fun k ↦ EuclideanSpace.single (σ k) 1) := by
    ext α β
    simp only [toMatrix_hermId, Matrix.one_apply, map_sum, Matrix.sum_apply,
      toMatrix_hermProdTensor_apply]
    have hterm : ∀ σ : TensorIdx d,
        (∏ k : Fin m, (EuclideanSpace.single (σ k) (1 : ℂ)).ofLp (α k) *
          star ((EuclideanSpace.single (σ k) (1 : ℂ)).ofLp (β k))) =
          if σ = α ∧ α = β then 1 else 0 := by
      intro σ
      by_cases hσab : σ = α ∧ α = β
      · rcases hσab with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        exact Finset.prod_eq_one fun k _ ↦ by simp
      · have hex : ∃ k, σ k ≠ α k ∨ α k ≠ β k := by
          by_contra! hall
          exact hσab ⟨funext fun k ↦ (hall k).1, funext fun k ↦ (hall k).2⟩
        simp only [hσab, ↓reduceIte]
        rcases hex with ⟨k, hsk | hab⟩
        · exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Ne.symm hsk])
        · by_cases hsk' : σ k = α k
          · exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hsk', Ne.symm hab])
          · exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Ne.symm hsk'])
    simp_rw [hterm]
    by_cases hab : α = β
    · subst hab; simp
    · simp [hab]
  refine ⟨?_, (maximallyMixedState_mem_densitySet hd).2⟩
  rw [maximallyMixedState_eq_smul_hermId, h1]
  refine (hermPsdtCone d).smul_mem (Submodule.sum_mem (PointedCone.hull ℝ _) fun σ _ ↦
    hermProdTensor_mem_hermPsdtCone _) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-! ### Spectral outer-product decompositions and separable product states -/

private lemma exists_sum_vecMulVec_of_posSemidef {𝕜 n : Type*} [RCLike 𝕜] [Finite n]
    {B : Matrix n n 𝕜} (hB : B.PosSemidef) :
    ∃ (r : ℕ) (u : Fin r → EuclideanSpace 𝕜 n),
      B = ∑ i : Fin r, Matrix.vecMulVec (u i).ofLp (star (u i).ofLp) := by
  classical
  let _ := Fintype.ofFinite n
  let e := Fintype.equivFin n
  let hHerm := hB.isHermitian
  let U : Matrix n n 𝕜 := hHerm.eigenvectorUnitary
  let u : n → EuclideanSpace 𝕜 n := fun k ↦
    WithLp.toLp 2 fun i ↦ ((Real.sqrt (hHerm.eigenvalues k) : ℝ) : 𝕜) * U i k
  refine ⟨Fintype.card n, u ∘ e.symm, ?_⟩
  ext i j
  rw [Matrix.sum_apply]
  conv_lhs => rw [hHerm.apply_eq_sum_eigenvalues i j]
  rw [← Equiv.sum_comp e.symm fun k ↦ (hHerm.eigenvalues k : 𝕜) * U i k * star (U j k)]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  simp only [Function.comp_apply, Matrix.vecMulVec_apply, Pi.star_apply, u, star_mul,
    RCLike.star_def, RCLike.conj_ofReal]
  have hnn : 0 ≤ hHerm.eigenvalues (e.symm idx) := hB.eigenvalues_nonneg _
  calc ((hHerm.eigenvalues (e.symm idx) : ℝ) : 𝕜) * U i (e.symm idx) *
        star (U j (e.symm idx))
      = ((Real.sqrt (hHerm.eigenvalues (e.symm idx)) *
          Real.sqrt (hHerm.eigenvalues (e.symm idx)) : ℝ) : 𝕜) *
          U i (e.symm idx) * star (U j (e.symm idx)) := by
        rw [Real.mul_self_sqrt hnn]
    _ = ((Real.sqrt (hHerm.eigenvalues (e.symm idx)) : ℝ) : 𝕜) * U i (e.symm idx) *
          (star (U j (e.symm idx)) *
            ((Real.sqrt (hHerm.eigenvalues (e.symm idx)) : ℝ) : 𝕜)) := by
        push_cast; ring

/-- Every real PSD matrix decomposes as a finite sum of rank-one outer products `outerSelf (u i)`.
-/
theorem exists_sum_outerSelf_of_posSemidef_symm {n : Type*} [Finite n]
    {B : Matrix.SymmFrobenius n} (hB : B.toMatrix.PosSemidef) :
    ∃ (r : ℕ) (u : Fin r → EuclideanSpace ℝ n),
      B = ∑ i : Fin r, Matrix.SymmFrobenius.outerSelf (u i) := by
  let _ := Fintype.ofFinite n
  obtain ⟨r, u, hu⟩ := exists_sum_vecMulVec_of_posSemidef hB
  refine ⟨r, u, Matrix.SymmFrobenius.toMatrix_injective ?_⟩
  simpa [map_sum, Matrix.SymmFrobenius.toMatrix_outerSelf] using hu

/-- Every complex Hermitian PSD matrix decomposes as a finite sum of rank-one outer products
`outerSelf (u i)`. -/
theorem exists_sum_outerSelf_of_posSemidef_herm {n : Type*} [Finite n]
    {B : Matrix.HermFrobenius n} (hB : B.toMatrix.PosSemidef) :
    ∃ (r : ℕ) (u : Fin r → EuclideanSpace ℂ n),
      B = ∑ i : Fin r, Matrix.HermFrobenius.outerSelf (u i) := by
  let _ := Fintype.ofFinite n
  obtain ⟨r, u, hu⟩ := exists_sum_vecMulVec_of_posSemidef hB
  refine ⟨r, u, Matrix.HermFrobenius.toMatrix_injective ?_⟩
  simpa [map_sum, Matrix.HermFrobenius.toMatrix_outerSelf] using hu

/-- Multilinearity of `hermDensityProd`: fixing all coordinates except `k₀` yields an `ℝ`-linear
map in mode `k₀`. -/
theorem hermDensityProd_update_linear {m : ℕ} {d : Fin m → ℕ}
    (M : ∀ k, Matrix.HermFrobenius (Fin (d k))) (k₀ : Fin m) :
    ∃ f : Matrix.HermFrobenius (Fin (d k₀)) →ₗ[ℝ] HermTensorSpace d,
      ∀ X, f X = hermDensityProd (Function.update M k₀ X) := by
  classical
  refine ⟨{
    toFun X := hermDensityProd (Function.update M k₀ X)
    map_add' X₁ X₂ := by
      ext σ τ
      simp only [toMatrix_hermDensityProd_apply, map_add, Matrix.add_apply]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
      have hcongr : ∀ Z,
          (∏ j ∈ Finset.univ.erase k₀, (Function.update M k₀ Z j).toMatrix (σ j) (τ j)) =
            ∏ j ∈ Finset.univ.erase k₀, (M j).toMatrix (σ j) (τ j) := fun Z ↦
        Finset.prod_congr rfl fun j hj ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hcongr (X₁ + X₂), hcongr X₁, hcongr X₂, Function.update_self, Function.update_self,
        Function.update_self]
      simp only [map_add, Matrix.add_apply]
      ring
    map_smul' c X := by
      ext σ τ
      simp only [toMatrix_hermDensityProd_apply, map_smul, Matrix.smul_apply, Complex.real_smul,
        RingHom.id_apply]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
      have hcongr : ∀ Z,
          (∏ j ∈ Finset.univ.erase k₀, (Function.update M k₀ Z j).toMatrix (σ j) (τ j)) =
            ∏ j ∈ Finset.univ.erase k₀, (M j).toMatrix (σ j) (τ j) := fun Z ↦
        Finset.prod_congr rfl fun j hj ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hcongr (c • X), hcongr X, Function.update_self, Function.update_self]
      simp only [map_smul, Matrix.smul_apply, Complex.real_smul]
      ring
  }, fun _ ↦ rfl⟩

/-- Any tensor product $\bigotimes_{k=1}^m M_k$ of positive-semidefinite Hermitian matrices belongs
to `hermPsdtCone d`. -/
theorem hermDensityProd_mem_hermPsdtCone {m : ℕ} {d : Fin m → ℕ}
    (M : ∀ k, Matrix.HermFrobenius (Fin (d k))) (hM : ∀ k, (M k).toMatrix.PosSemidef) :
    hermDensityProd M ∈ hermPsdtCone d := by
  classical
  have hrec : ∀ (n : ℕ) (s : Finset (Fin m)), s.card = n →
      ∀ (N : ∀ k, Matrix.HermFrobenius (Fin (d k))),
        (∀ k, (N k).toMatrix.PosSemidef) →
        (∀ k ∉ s, ∃ v : EuclideanSpace ℂ (Fin (d k)), N k = Matrix.HermFrobenius.outerSelf v) →
        hermDensityProd N ∈ hermPsdtCone d := by
    intro n
    induction n with
    | zero =>
      intro s hs N _ hout
      rw [Finset.card_eq_zero] at hs; subst hs
      have hv : ∀ k, ∃ v, N k = Matrix.HermFrobenius.outerSelf v :=
        fun k ↦ hout k (Finset.notMem_empty k)
      choose v hv using hv
      have hEq : hermDensityProd N = hermProdTensor v := by
        ext σ τ
        simp [toMatrix_hermDensityProd_apply, toMatrix_hermProdTensor_apply, hv,
          Matrix.vecMulVec_apply]
      exact hEq ▸ hermProdTensor_mem_hermPsdtCone v
    | succ n ih =>
      intro s hs N hN hout
      obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      obtain ⟨r, u, hr⟩ := exists_sum_outerSelf_of_posSemidef_herm (hN k₀)
      obtain ⟨f, hf⟩ := hermDensityProd_update_linear N k₀
      have hEq : hermDensityProd N = ∑ i : Fin r, f (Matrix.HermFrobenius.outerSelf (u i)) := by
        calc hermDensityProd N = hermDensityProd (Function.update N k₀ (N k₀)) := by
              rw [Function.update_eq_self]
          _ = f (N k₀) := (hf (N k₀)).symm
          _ = ∑ i : Fin r, f (Matrix.HermFrobenius.outerSelf (u i)) := by rw [hr, map_sum]
      rw [hEq]
      refine Submodule.sum_mem (hermPsdtCone d).toPointedCone fun i _ ↦ ?_
      rw [hf]
      refine ih (s.erase k₀) (Finset.card_erase_of_mem hk₀ ▸ hs ▸ rfl) _
        (fun k ↦ by
          by_cases hkk : k = k₀
          · subst hkk
            simpa [Function.update_self] using
              Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf (u i)
          · rw [Function.update_of_ne hkk]; exact hN k)
        (fun k hk ↦ by
          by_cases hkk : k = k₀
          · subst hkk; exact ⟨u i, Function.update_self _ _ _⟩
          · rw [Function.update_of_ne hkk]
            exact hout k fun hks ↦ hk (Finset.mem_erase.mpr ⟨hkk, hks⟩))
  exact hrec Finset.univ.card Finset.univ rfl M hM fun k hk ↦ False.elim (hk (Finset.mem_univ k))

/-- Any tensor product $\bigotimes_{k=1}^m X_k$ of subsystem density matrices lies in
`separableStates d`. -/
theorem hermDensityProd_mem_separableStates {m : ℕ} {d : Fin m → ℕ}
    {X : ∀ k, Matrix.HermFrobenius (Fin (d k))} (hX : ∀ k, X k ∈ densitySet (Fin (d k))) :
    hermDensityProd X ∈ separableStates d :=
  ⟨hermDensityProd_mem_hermPsdtCone X fun k ↦ (hX k).1, (hermDensityProd_mem_densitySet hX).2⟩

/-! ### Compact factorization sizes and smooth lifting maps -/

/-- A natural number `r` is a *compact factorization size* for `realPsdtCone d` if every element
of `realPsdtCone d` admits a decomposition as a sum of at most `r` rank-one real product tensors. -/
@[expose] def IsCompactFactorizationSizeReal {m : ℕ} (d : Fin m → ℕ) (r : ℕ) : Prop :=
  ∀ w ∈ realPsdtCone d, ∃ x : Fin r → ∀ k, EuclideanSpace ℝ (Fin (d k)),
    w = ∑ i : Fin r, realProdTensor (x i)

/-- Definitional formula for `Papers.arxiv_2511_05258.IsCompactFactorizationSizeReal`. -/
lemma isCompactFactorizationSizeReal_def {m : ℕ} (d : Fin m → ℕ) (r : ℕ) :
    IsCompactFactorizationSizeReal d r =
      (∀ w ∈ realPsdtCone d, ∃ x : Fin r → ∀ k, EuclideanSpace ℝ (Fin (d k)),
        w = ∑ i : Fin r, realProdTensor (x i)) :=
  by rfl

/-- A natural number `r` is a *compact factorization size* for `hermPsdtCone d` if every element
of `hermPsdtCone d` admits a decomposition as a sum of at most `r` rank-one complex product
tensors. -/
@[expose] def IsCompactFactorizationSizeHerm {m : ℕ} (d : Fin m → ℕ) (r : ℕ) : Prop :=
  ∀ w ∈ hermPsdtCone d, ∃ x : Fin r → ∀ k, EuclideanSpace ℂ (Fin (d k)),
    w = ∑ i : Fin r, hermProdTensor (x i)

/-- Definitional formula for `Papers.arxiv_2511_05258.IsCompactFactorizationSizeHerm`. -/
lemma isCompactFactorizationSizeHerm_def {m : ℕ} (d : Fin m → ℕ) (r : ℕ) :
    IsCompactFactorizationSizeHerm d r =
      (∀ w ∈ hermPsdtCone d, ∃ x : Fin r → ∀ k, EuclideanSpace ℂ (Fin (d k)),
        w = ∑ i : Fin r, hermProdTensor (x i)) :=
  by rfl

private lemma mem_hull_subtype_of_mem_hull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ E) {S : Set E} (hSW : S ⊆ (W : Set E)) {w : E}
    (hw : w ∈ PointedCone.hull ℝ S) :
    (⟨w, (Submodule.span_le.mpr hSW) ((PointedCone.hull_le_span ℝ S) hw)⟩ : W) ∈
      PointedCone.hull ℝ (W.subtype ⁻¹' S) := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact PointedCone.subset_hull hx
  | zero => exact (PointedCone.hull ℝ _).zero_mem
  | add x y hx hy hx' hy' => exact (PointedCone.hull ℝ _).add_mem hx' hy'
  | smul r x hx hx' => exact (PointedCone.hull ℝ _).smul_mem r.2 hx'

/-- Increasing `r` preserves `IsCompactFactorizationSizeReal d` when `0 < m`. -/
theorem IsCompactFactorizationSizeReal.mono {m : ℕ} (hm : 0 < m) {d : Fin m → ℕ} {r₁ r₂ : ℕ}
    (hr : IsCompactFactorizationSizeReal d r₁) (hle : r₁ ≤ r₂) :
    IsCompactFactorizationSizeReal d r₂ := by
  intro w hw
  obtain ⟨x, rfl⟩ := hr w hw
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨Fin.append x fun _ ↦ 0, ?_⟩
  rw [Fin.sum_univ_add]
  have h1 : (∑ i : Fin r₁, realProdTensor (Fin.append x (fun _ ↦ 0) (Fin.castAdd k i))) =
      ∑ i : Fin r₁, realProdTensor (x i) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Fin.append_left]
  have h2 : (∑ j : Fin k, realProdTensor (Fin.append x (fun _ ↦ 0) (Fin.natAdd r₁ j))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [Fin.append_right, realProdTensor_zero hm]
  rw [h1, h2, add_zero]

/-- Increasing `r` preserves `IsCompactFactorizationSizeHerm d` when `0 < m`. -/
theorem IsCompactFactorizationSizeHerm.mono {m : ℕ} (hm : 0 < m) {d : Fin m → ℕ} {r₁ r₂ : ℕ}
    (hr : IsCompactFactorizationSizeHerm d r₁) (hle : r₁ ≤ r₂) :
    IsCompactFactorizationSizeHerm d r₂ := by
  intro w hw
  obtain ⟨x, rfl⟩ := hr w hw
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨Fin.append x fun _ ↦ 0, ?_⟩
  rw [Fin.sum_univ_add]
  have h1 : (∑ i : Fin r₁, hermProdTensor (Fin.append x (fun _ ↦ 0) (Fin.castAdd k i))) =
      ∑ i : Fin r₁, hermProdTensor (x i) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Fin.append_left]
  have h2 : (∑ j : Fin k, hermProdTensor (Fin.append x (fun _ ↦ 0) (Fin.natAdd r₁ j))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [Fin.append_right, hermProdTensor_zero hm]
  rw [h1, h2, add_zero]

/-- Sharp Carathéodory bound: `r = Module.finrank ℝ (Submodule.span ℝ (realPsdtCone d : Set _))`
is a compact factorization size for `realPsdtCone d` whenever `0 < m`. -/
theorem isCompactFactorizationSizeReal_finrank {m : ℕ} (hm : 0 < m) (d : Fin m → ℕ) :
    IsCompactFactorizationSizeReal d
      (Module.finrank ℝ (Submodule.span ℝ (realPsdtCone d : Set (RealTensorSpace d)))) := by
  intro w hw
  let W : Submodule ℝ (RealTensorSpace d) :=
    Submodule.span ℝ (realPsdtCone d : Set (RealTensorSpace d))
  have hsubW : Set.range (realProdTensor (d := d)) ⊆ (W : Set (RealTensorSpace d)) :=
    Set.range_subset_iff.mpr fun x ↦ Submodule.subset_span (realProdTensor_mem_realPsdtCone x)
  have hwW : (⟨w, Submodule.subset_span hw⟩ : W) ∈
      PointedCone.hull ℝ (W.subtype ⁻¹' Set.range (realProdTensor (d := d))) :=
    mem_hull_subtype_of_mem_hull W hsubW hw
  obtain ⟨k, hk, c, z, hc_pos, hz_mem, _, hsum⟩ :=
    PointedCone.exists_linearIndependent_pos_sum_of_mem_hull hwW
  choose v hv using hz_mem
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hk
  let k₀ : Fin m := ⟨0, hm⟩
  let u : Fin (k + p) → ∀ j, EuclideanSpace ℝ (Fin (d j)) :=
    Fin.append (fun i ↦ Function.update (v i) k₀ (Real.sqrt (c i) • v i k₀)) (fun _ ↦ 0)
  refine ⟨u ∘ Fin.cast hp, ?_⟩
  have hcast : ∑ j : Fin (Module.finrank ℝ W), realProdTensor ((u ∘ Fin.cast hp) j) =
      ∑ j : Fin (k + p), realProdTensor (u j) :=
    Equiv.sum_comp (Fin.castOrderIso hp).toEquiv fun j ↦ realProdTensor (u j)
  have hzero : (∑ j : Fin p, realProdTensor (u (Fin.natAdd k j))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [u, Fin.append_right, realProdTensor_zero hm]
  rw [hcast, Fin.sum_univ_add, hzero, add_zero]
  have hval : w = ∑ i : Fin k, W.subtype (c i • z i) := by
    have hsub := congrArg W.subtype hsum
    rw [map_sum] at hsub
    exact hsub.symm
  rw [hval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hzi : (z i : RealTensorSpace d) = realProdTensor (v i) := (hv i).symm
  dsimp [u]
  rw [Fin.append_left, realProdTensor_update_smul, Real.sq_sqrt (hc_pos i).le, hzi]

/-- Sharp Carathéodory bound: `r = Module.finrank ℝ (Submodule.span ℝ (hermPsdtCone d : Set _))`
is a compact factorization size for `hermPsdtCone d` whenever `0 < m`. -/
theorem isCompactFactorizationSizeHerm_finrank {m : ℕ} (hm : 0 < m) (d : Fin m → ℕ) :
    IsCompactFactorizationSizeHerm d
      (Module.finrank ℝ (Submodule.span ℝ (hermPsdtCone d : Set (HermTensorSpace d)))) := by
  intro w hw
  let W : Submodule ℝ (HermTensorSpace d) :=
    Submodule.span ℝ (hermPsdtCone d : Set (HermTensorSpace d))
  have hsubW : Set.range (hermProdTensor (d := d)) ⊆ (W : Set (HermTensorSpace d)) :=
    Set.range_subset_iff.mpr fun x ↦ Submodule.subset_span (hermProdTensor_mem_hermPsdtCone x)
  have hwW : (⟨w, Submodule.subset_span hw⟩ : W) ∈
      PointedCone.hull ℝ (W.subtype ⁻¹' Set.range (hermProdTensor (d := d))) :=
    mem_hull_subtype_of_mem_hull W hsubW hw
  obtain ⟨k, hk, c, z, hc_pos, hz_mem, _, hsum⟩ :=
    PointedCone.exists_linearIndependent_pos_sum_of_mem_hull hwW
  choose v hv using hz_mem
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hk
  let k₀ : Fin m := ⟨0, hm⟩
  let u : Fin (k + p) → ∀ j, EuclideanSpace ℂ (Fin (d j)) :=
    Fin.append (fun i ↦ Function.update (v i) k₀ (Real.sqrt (c i) • v i k₀)) (fun _ ↦ 0)
  refine ⟨u ∘ Fin.cast hp, ?_⟩
  have hcast : ∑ j : Fin (Module.finrank ℝ W), hermProdTensor ((u ∘ Fin.cast hp) j) =
      ∑ j : Fin (k + p), hermProdTensor (u j) :=
    Equiv.sum_comp (Fin.castOrderIso hp).toEquiv fun j ↦ hermProdTensor (u j)
  have hzero : (∑ j : Fin p, hermProdTensor (u (Fin.natAdd k j))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [u, Fin.append_right, hermProdTensor_zero hm]
  rw [hcast, Fin.sum_univ_add, hzero, add_zero]
  have hval : w = ∑ i : Fin k, W.subtype (c i • z i) := by
    have hsub := congrArg W.subtype hsum
    rw [map_sum] at hsub
    exact hsub.symm
  rw [hval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hzi : (z i : HermTensorSpace d) = hermProdTensor (v i) := (hv i).symm
  dsimp [u]
  rw [Fin.append_left, hermProdTensor_update_smul, Real.sq_sqrt (hc_pos i).le, hzi]

/-- Existence of a compact factorization size `r ≤ 2 * D + 1` for `realPsdtCone d` when
`D = dim(span ℝ realPsdtCone d)` and `0 < m`. -/
theorem exists_compactFactorizationSize_real {m : ℕ} (hm : 0 < m) (d : Fin m → ℕ) {D : ℕ}
    (hD : Module.finrank ℝ (Submodule.span ℝ (realPsdtCone d : Set (RealTensorSpace d))) = D) :
    ∃ r ≤ 2 * D + 1, IsCompactFactorizationSizeReal d r :=
  ⟨D, by omega, hD ▸ isCompactFactorizationSizeReal_finrank hm d⟩

/-- Existence of a compact factorization size `r ≤ 2 * D + 1` for `hermPsdtCone d` when
`D = dim(span ℝ hermPsdtCone d)` and `0 < m`. -/
theorem exists_compactFactorizationSize_herm {m : ℕ} (hm : 0 < m) (d : Fin m → ℕ) {D : ℕ}
    (hD : Module.finrank ℝ (Submodule.span ℝ (hermPsdtCone d : Set (HermTensorSpace d))) = D) :
    ∃ r ≤ 2 * D + 1, IsCompactFactorizationSizeHerm d r :=
  ⟨D, by omega, hD ▸ isCompactFactorizationSizeHerm_finrank hm d⟩

/-- Boundary check: `r = 0` is never a compact factorization size for `realPsdtCone d` when every
subsystem has positive dimension. -/
theorem not_isCompactFactorizationSizeReal_zero {m : ℕ} {d : Fin m → ℕ} (hd : ∀ k, 0 < d k) :
    ¬ IsCompactFactorizationSizeReal d 0 := by
  intro h0
  let v : ∀ k, EuclideanSpace ℝ (Fin (d k)) := fun k ↦ EuclideanSpace.single ⟨0, hd k⟩ 1
  obtain ⟨x, hx⟩ := h0 (realProdTensor v) (realProdTensor_mem_realPsdtCone v)
  rw [Fin.sum_univ_zero] at hx
  have h00 := congrArg (fun M : RealTensorSpace d ↦ M.toMatrix (fun k ↦ ⟨0, hd k⟩)
    (fun k ↦ ⟨0, hd k⟩)) hx
  simp [v] at h00

/-- Boundary check: `r = 0` is never a compact factorization size for `hermPsdtCone d` when every
subsystem has positive dimension. -/
theorem not_isCompactFactorizationSizeHerm_zero {m : ℕ} {d : Fin m → ℕ} (hd : ∀ k, 0 < d k) :
    ¬ IsCompactFactorizationSizeHerm d 0 := by
  intro h0
  let v : ∀ k, EuclideanSpace ℂ (Fin (d k)) := fun k ↦ EuclideanSpace.single ⟨0, hd k⟩ 1
  obtain ⟨x, hx⟩ := h0 (hermProdTensor v) (hermProdTensor_mem_hermPsdtCone v)
  rw [Fin.sum_univ_zero] at hx
  have h00 := congrArg (fun M : HermTensorSpace d ↦ M.toMatrix (fun k ↦ ⟨0, hd k⟩)
    (fun k ↦ ⟨0, hd k⟩)) hx
  simp [v] at h00

/-- Ambient Euclidean lifted factorization space for `realPsdtCone d` with `r` components. -/
abbrev RealLiftSpace {m : ℕ} (d : Fin m → ℕ) (r : ℕ) : Type :=
  PiLp 2 fun _ : Fin r ↦ PiLp 2 fun k : Fin m ↦ EuclideanSpace ℝ (Fin (d k))

/-- Ambient complex Hermitian lifted factorization space for `hermPsdtCone d` with `r` components.
-/
abbrev HermLiftSpace {m : ℕ} (d : Fin m → ℕ) (r : ℕ) : Type :=
  PiLp 2 fun _ : Fin r ↦ PiLp 2 fun k : Fin m ↦ EuclideanSpace ℂ (Fin (d k))

/-- Real smooth lifting map $\Psi(\mathbf{x}) = \sum_{i=1}^r \bigotimes_{k=1}^m x_{ik} x_{ik}^\top$
mapping `RealLiftSpace d r` into `RealTensorSpace d`. -/
noncomputable def realLiftMap {m : ℕ} (d : Fin m → ℕ) (r : ℕ) :
    RealLiftSpace d r → RealTensorSpace d :=
  fun x ↦ ∑ i : Fin r, realProdTensor (fun k ↦ x i k)

/-- Definitional formula for `Papers.arxiv_2511_05258.realLiftMap`. -/
lemma realLiftMap_def {m : ℕ} (d : Fin m → ℕ) (r : ℕ) (x : RealLiftSpace d r) :
    realLiftMap d r x = ∑ i : Fin r, realProdTensor (fun k ↦ x i k) := by rfl

/-- Complex smooth lifting map
$\Psi(\mathbf{x}) = \sum_{i=1}^r \bigotimes_{k=1}^m x_{ik} x_{ik}^\dagger$ mapping
`HermLiftSpace d r` into `HermTensorSpace d`. -/
noncomputable def hermLiftMap {m : ℕ} (d : Fin m → ℕ) (r : ℕ) :
    HermLiftSpace d r → HermTensorSpace d :=
  fun x ↦ ∑ i : Fin r, hermProdTensor (fun k ↦ x i k)

/-- Definitional formula for `Papers.arxiv_2511_05258.hermLiftMap`. -/
lemma hermLiftMap_def {m : ℕ} (d : Fin m → ℕ) (r : ℕ) (x : HermLiftSpace d r) :
    hermLiftMap d r x = ∑ i : Fin r, hermProdTensor (fun k ↦ x i k) := by rfl

private noncomputable def symmetrizeCLM (n : Type*) [Fintype n] :
    Matrix n n ℝ →L[ℝ] Matrix.SymmFrobenius n :=
  LinearMap.toContinuousLinearMap
    { toFun A := Matrix.SymmFrobenius.ofIsSymm ((1 / 2 : ℝ) • (A + A.transpose)) <| by
        ext i j; simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
          smul_eq_mul]; ring
      map_add' A B := by
        ext i j
        change ((1 / 2 : ℝ) • ((A + B) + (A + B).transpose)) i j =
          ((1 / 2 : ℝ) • (A + A.transpose)) i j + ((1 / 2 : ℝ) • (B + B.transpose)) i j
        simp [smul_eq_mul]; ring
      map_smul' c A := by
        ext i j
        change ((1 / 2 : ℝ) • ((c • A) + (c • A).transpose)) i j =
          (c • ((1 / 2 : ℝ) • (A + A.transpose))) i j
        simp [smul_eq_mul]; ring }

private noncomputable def hermitianizeCLM (n : Type*) [Fintype n] :
    Matrix n n ℂ →L[ℝ] Matrix.HermFrobenius n :=
  LinearMap.toContinuousLinearMap
    { toFun A := Matrix.HermFrobenius.ofIsHermitian ((1 / 2 : ℝ) • (A + A.conjTranspose)) <| by
        ext i j; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
          Complex.real_smul, star_add, star_mul, RCLike.star_def, Complex.conj_ofReal,
          Complex.conj_conj]; ring
      map_add' A B := by
        ext i j
        change ((1 / 2 : ℝ) • ((A + B) + (A + B).conjTranspose)) i j =
          ((1 / 2 : ℝ) • (A + A.conjTranspose)) i j +
            ((1 / 2 : ℝ) • (B + B.conjTranspose)) i j
        simp [Complex.real_smul]; ring
      map_smul' c A := by
        ext i j
        change ((1 / 2 : ℝ) • ((c • A) + (c • A).conjTranspose)) i j =
          (c • ((1 / 2 : ℝ) • (A + A.conjTranspose))) i j
        simp [Complex.real_smul]; ring }

/-- `realLiftMap d r` is `C^∞` smooth as a map between real Banach spaces. -/
theorem contDiff_realLiftMap {m : ℕ} (d : Fin m → ℕ) (r : ℕ) :
    ContDiff ℝ ⊤ (realLiftMap d r) := by
  let M : RealLiftSpace d r → Matrix (TensorIdx d) (TensorIdx d) ℝ :=
    fun x σ τ ↦ ∑ i : Fin r, ∏ k : Fin m, (x i k).ofLp (σ k) * (x i k).ofLp (τ k)
  have hEq : realLiftMap d r = symmetrizeCLM (TensorIdx d) ∘ M := by
    ext x σ τ
    change (realLiftMap d r x).toMatrix σ τ = ((1 / 2 : ℝ) • (M x + (M x).transpose)) σ τ
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply]
    simp only [M, realLiftMap_def, map_sum, Matrix.sum_apply, toMatrix_realProdTensor_apply,
      smul_eq_mul]
    have hsym : (∑ i : Fin r, ∏ k : Fin m, (x i k).ofLp (τ k) * (x i k).ofLp (σ k)) =
        ∑ i : Fin r, ∏ k : Fin m, (x i k).ofLp (σ k) * (x i k).ofLp (τ k) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.prod_congr rfl fun k _ ↦ mul_comm _ _
    rw [hsym]; ring
  let hcoord : ∀ (i : Fin r) (k : Fin m) (idx : Fin (d k)),
      ContDiff ℝ ⊤ (fun x : RealLiftSpace d r ↦ (x i k).ofLp idx) := fun i k idx ↦ by
    let p1 : RealLiftSpace d r →L[ℝ]
        (PiLp 2 fun j : Fin m ↦ EuclideanSpace ℝ (Fin (d j))) := PiLp.proj 2 _ i
    let p2 : (PiLp 2 fun j : Fin m ↦ EuclideanSpace ℝ (Fin (d j))) →L[ℝ]
        EuclideanSpace ℝ (Fin (d k)) := PiLp.proj 2 _ k
    let p3 : EuclideanSpace ℝ (Fin (d k)) →L[ℝ] ℝ := PiLp.proj 2 _ idx
    exact (p3.comp (p2.comp p1)).contDiff
  have hprod : ∀ (σ τ : TensorIdx d) (i : Fin r),
      ContDiff ℝ ⊤
        (fun x : RealLiftSpace d r ↦ ∏ k : Fin m, (x i k).ofLp (σ k) * (x i k).ofLp (τ k)) :=
    fun σ τ i ↦ contDiff_prod fun k _ ↦ (hcoord i k (σ k)).mul (hcoord i k (τ k))
  rw [hEq]
  exact (symmetrizeCLM (TensorIdx d)).contDiff.comp (contDiff_pi.mpr fun σ ↦
    contDiff_pi.mpr fun τ ↦ ContDiff.sum fun i _ ↦ hprod σ τ i)

/-- `hermLiftMap d r` is `C^∞` smooth as a real-differentiable map into `HermTensorSpace d`. -/
theorem contDiff_hermLiftMap {m : ℕ} (d : Fin m → ℕ) (r : ℕ) :
    ContDiff ℝ ⊤ (hermLiftMap d r) := by
  let M : HermLiftSpace d r → Matrix (TensorIdx d) (TensorIdx d) ℂ :=
    fun x σ τ ↦ ∑ i : Fin r, ∏ k : Fin m, (x i k).ofLp (σ k) * star ((x i k).ofLp (τ k))
  have hEq : hermLiftMap d r = hermitianizeCLM (TensorIdx d) ∘ M := by
    ext x σ τ
    change (hermLiftMap d r x).toMatrix σ τ = ((1 / 2 : ℝ) • (M x + (M x).conjTranspose)) σ τ
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply]
    simp only [M, hermLiftMap_def, map_sum, Matrix.sum_apply, toMatrix_hermProdTensor_apply,
      Complex.real_smul]
    have hherm :
        star (∑ i : Fin r, ∏ k : Fin m, (x i k).ofLp (τ k) * star ((x i k).ofLp (σ k))) =
          ∑ i : Fin r, ∏ k : Fin m, (x i k).ofLp (σ k) * star ((x i k).ofLp (τ k)) := by
      simp only [star_sum, star_prod, star_mul, star_star]
    rw [hherm]
    push_cast; ring
  have hcoord : ∀ (i : Fin r) (k : Fin m) (idx : Fin (d k)),
      ContDiff ℝ ⊤ (fun x : HermLiftSpace d r ↦ (x i k).ofLp idx) := fun i k idx ↦ by
    let p1 : HermLiftSpace d r →L[ℂ]
        (PiLp 2 fun j : Fin m ↦ EuclideanSpace ℂ (Fin (d j))) := PiLp.proj 2 _ i
    let p2 : (PiLp 2 fun j : Fin m ↦ EuclideanSpace ℂ (Fin (d j))) →L[ℂ]
        EuclideanSpace ℂ (Fin (d k)) := PiLp.proj 2 _ k
    let p3 : EuclideanSpace ℂ (Fin (d k)) →L[ℂ] ℂ := PiLp.proj 2 _ idx
    exact (((p3.comp (p2.comp p1)).restrictScalars ℝ)).contDiff
  have hprod : ∀ (σ τ : TensorIdx d) (i : Fin r),
      ContDiff ℝ ⊤ (fun x : HermLiftSpace d r ↦
        ∏ k : Fin m, (x i k).ofLp (σ k) * star ((x i k).ofLp (τ k))) :=
    fun σ τ i ↦ contDiff_prod fun k _ ↦
      (hcoord i k (σ k)).mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (hcoord i k (τ k)))
  rw [hEq]
  exact (hermitianizeCLM (TensorIdx d)).contDiff.comp (contDiff_pi.mpr fun σ ↦
    contDiff_pi.mpr fun τ ↦ ContDiff.sum fun i _ ↦ hprod σ τ i)

/-- Every value of `realLiftMap d r` belongs to `realPsdtCone d`. -/
theorem realLiftMap_mem_realPsdtCone {m : ℕ} (d : Fin m → ℕ) (r : ℕ) (x : RealLiftSpace d r) :
    realLiftMap d r x ∈ realPsdtCone d :=
  Submodule.sum_mem (realPsdtCone d).toPointedCone fun i _ ↦
    realProdTensor_mem_realPsdtCone fun k ↦ x i k

/-- Every value of `hermLiftMap d r` belongs to `hermPsdtCone d`. -/
theorem hermLiftMap_mem_hermPsdtCone {m : ℕ} (d : Fin m → ℕ) (r : ℕ) (x : HermLiftSpace d r) :
    hermLiftMap d r x ∈ hermPsdtCone d :=
  Submodule.sum_mem (hermPsdtCone d).toPointedCone fun i _ ↦
    hermProdTensor_mem_hermPsdtCone fun k ↦ x i k

/-- Surjectivity of `realLiftMap d r` onto `realPsdtCone d` whenever `r` is a compact factorization
size. -/
theorem range_realLiftMap_eq_realPsdtCone {m : ℕ} {d : Fin m → ℕ} {r : ℕ}
    (hr : IsCompactFactorizationSizeReal d r) :
    Set.range (realLiftMap d r) = (realPsdtCone d : Set (RealTensorSpace d)) := by
  ext w
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨x, rfl⟩; exact realLiftMap_mem_realPsdtCone d r x
  · obtain ⟨x, rfl⟩ := hr w hw
    exact ⟨WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (x i), rfl⟩

/-- Surjectivity of `hermLiftMap d r` onto `hermPsdtCone d` whenever `r` is a compact factorization
size. -/
theorem range_hermLiftMap_eq_hermPsdtCone {m : ℕ} {d : Fin m → ℕ} {r : ℕ}
    (hr : IsCompactFactorizationSizeHerm d r) :
    Set.range (hermLiftMap d r) = (hermPsdtCone d : Set (HermTensorSpace d)) := by
  ext w
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨x, rfl⟩; exact hermLiftMap_mem_hermPsdtCone d r x
  · obtain ⟨x, rfl⟩ := hr w hw
    exact ⟨WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (x i), rfl⟩

/-! ### Unipartite reduction (`m = 1`) to matrix PSD cones and density matrices -/

/-- Canonical index equivalence identifying `TensorIdx d` for `d : Fin 1 → ℕ` with `Fin (d 0)`. -/
@[expose] def unipartiteIdxEquiv (d : Fin 1 → ℕ) : TensorIdx d ≃ Fin (d 0) where
  toFun σ := σ 0
  invFun i k := Fin.cast (congrArg d (Fin.eq_zero k).symm) i
  left_inv σ := funext fun k ↦ by
    obtain rfl : k = 0 := Fin.eq_zero k
    rfl
  right_inv _ := rfl

@[simp] lemma unipartiteIdxEquiv_apply (d : Fin 1 → ℕ) (σ : TensorIdx d) :
    unipartiteIdxEquiv d σ = σ 0 := by rfl

@[simp] lemma unipartiteIdxEquiv_symm_apply_zero (d : Fin 1 → ℕ) (i : Fin (d 0)) :
    (unipartiteIdxEquiv d).symm i 0 = i := by rfl

lemma unipartiteIdxEquiv_symm_apply_val (d : Fin 1 → ℕ) (i : Fin (d 0)) (k : Fin 1) :
    ((unipartiteIdxEquiv d).symm i k).1 = i.1 := by
  simp [unipartiteIdxEquiv]

/-- Linear isometric equivalence identifying `RealTensorSpace d` (`m = 1`) with
`Matrix.SymmFrobenius (Fin (d 0))`. -/
@[expose] noncomputable def unipartiteSymmEquiv (d : Fin 1 → ℕ) :
    RealTensorSpace d ≃ₗᵢ[ℝ] Matrix.SymmFrobenius (Fin (d 0)) where
  toFun X := Matrix.SymmFrobenius.ofIsSymm
    (X.toMatrix.submatrix (unipartiteIdxEquiv d).symm (unipartiteIdxEquiv d).symm)
    (Matrix.isHermitian_iff_isSymm.mp
      (X.isHermitian_toMatrix.submatrix (unipartiteIdxEquiv d).symm))
  invFun Y := Matrix.SymmFrobenius.ofIsSymm
    (Y.toMatrix.submatrix (unipartiteIdxEquiv d) (unipartiteIdxEquiv d))
    (Matrix.isHermitian_iff_isSymm.mp (Y.isHermitian_toMatrix.submatrix (unipartiteIdxEquiv d)))
  left_inv X := by
    ext σ τ
    change X.toMatrix ((unipartiteIdxEquiv d).symm (unipartiteIdxEquiv d σ))
      ((unipartiteIdxEquiv d).symm (unipartiteIdxEquiv d τ)) = X.toMatrix σ τ
    rw [(unipartiteIdxEquiv d).symm_apply_apply, (unipartiteIdxEquiv d).symm_apply_apply]
  right_inv Y := by
    ext i j
    change Y.toMatrix (unipartiteIdxEquiv d ((unipartiteIdxEquiv d).symm i))
      (unipartiteIdxEquiv d ((unipartiteIdxEquiv d).symm j)) = Y.toMatrix i j
    rw [(unipartiteIdxEquiv d).apply_symm_apply, (unipartiteIdxEquiv d).apply_symm_apply]
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl
  norm_map' X := by
    have hsq : ‖Matrix.SymmFrobenius.ofIsSymm
        (X.toMatrix.submatrix (unipartiteIdxEquiv d).symm (unipartiteIdxEquiv d).symm)
        (Matrix.isHermitian_iff_isSymm.mp
          (X.isHermitian_toMatrix.submatrix (unipartiteIdxEquiv d).symm))‖ ^ 2 =
        ‖X‖ ^ 2 := by
      rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
      simp only [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.submatrix_apply]
      rw [Equiv.sum_comp (unipartiteIdxEquiv d).symm fun σ ↦
        ∑ j : Fin (d 0), (X.toMatrix σ ((unipartiteIdxEquiv d).symm j)) ^ 2]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      exact Equiv.sum_comp (unipartiteIdxEquiv d).symm fun τ ↦ (X.toMatrix σ τ) ^ 2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Linear isometric equivalence identifying `HermTensorSpace d` (`m = 1`) with
`Matrix.HermFrobenius (Fin (d 0))`. -/
@[expose] noncomputable def unipartiteHermEquiv (d : Fin 1 → ℕ) :
    HermTensorSpace d ≃ₗᵢ[ℝ] Matrix.HermFrobenius (Fin (d 0)) where
  toFun X := Matrix.HermFrobenius.ofIsHermitian
    (X.toMatrix.submatrix (unipartiteIdxEquiv d).symm (unipartiteIdxEquiv d).symm)
    (X.isHermitian_toMatrix.submatrix (unipartiteIdxEquiv d).symm)
  invFun Y := Matrix.HermFrobenius.ofIsHermitian
    (Y.toMatrix.submatrix (unipartiteIdxEquiv d) (unipartiteIdxEquiv d))
    (Y.isHermitian_toMatrix.submatrix (unipartiteIdxEquiv d))
  left_inv X := by
    ext σ τ
    change X.toMatrix ((unipartiteIdxEquiv d).symm (unipartiteIdxEquiv d σ))
      ((unipartiteIdxEquiv d).symm (unipartiteIdxEquiv d τ)) = X.toMatrix σ τ
    rw [(unipartiteIdxEquiv d).symm_apply_apply, (unipartiteIdxEquiv d).symm_apply_apply]
  right_inv Y := by
    ext i j
    change Y.toMatrix (unipartiteIdxEquiv d ((unipartiteIdxEquiv d).symm i))
      (unipartiteIdxEquiv d ((unipartiteIdxEquiv d).symm j)) = Y.toMatrix i j
    rw [(unipartiteIdxEquiv d).apply_symm_apply, (unipartiteIdxEquiv d).apply_symm_apply]
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl
  norm_map' X := by
    have hsq : ‖Matrix.HermFrobenius.ofIsHermitian
        (X.toMatrix.submatrix (unipartiteIdxEquiv d).symm (unipartiteIdxEquiv d).symm)
        (X.isHermitian_toMatrix.submatrix (unipartiteIdxEquiv d).symm)‖ ^ 2 =
        ‖X‖ ^ 2 := by
      rw [Matrix.HermFrobenius.norm_sq_eq_sum_normSq, Matrix.HermFrobenius.norm_sq_eq_sum_normSq]
      simp only [Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.submatrix_apply]
      rw [Equiv.sum_comp (unipartiteIdxEquiv d).symm fun σ ↦
        ∑ j : Fin (d 0), Complex.normSq (X.toMatrix σ ((unipartiteIdxEquiv d).symm j))]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      exact Equiv.sum_comp (unipartiteIdxEquiv d).symm fun τ ↦ Complex.normSq (X.toMatrix σ τ)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For unipartite systems (`m = 1`), `realPsdtCone d` is isometrically equivalent to the matrix
PSD cone `ProperCone.psdCone (Fin (d 0))`. -/
theorem mem_realPsdtCone_unipartite_iff (d : Fin 1 → ℕ) (w : RealTensorSpace d) :
    w ∈ realPsdtCone d ↔ unipartiteSymmEquiv d w ∈ ProperCone.psdCone (Fin (d 0)) := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · have hpsd := realPsdtCone_le_psdCone d hw
    change ((unipartiteSymmEquiv d w).toMatrix).PosSemidef
    exact (Matrix.posSemidef_submatrix_equiv (unipartiteIdxEquiv d).symm).mpr hpsd
  · change ((unipartiteSymmEquiv d w).toMatrix).PosSemidef at hw
    obtain ⟨r, u, hu⟩ := exists_sum_outerSelf_of_posSemidef_symm
      (B := unipartiteSymmEquiv d w) hw
    let v : Fin r → ∀ k : Fin 1, EuclideanSpace ℝ (Fin (d k)) := fun i k ↦
      WithLp.toLp 2 fun a ↦ (u i).ofLp (Fin.cast (congrArg d (Fin.eq_zero k)) a)
    have hw_eq : w = ∑ i : Fin r, realProdTensor (v i) := by
      apply (unipartiteSymmEquiv d).injective
      rw [map_sum, hu]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ext a b
      change (Matrix.SymmFrobenius.outerSelf (u i)).toMatrix a b =
        (realProdTensor (v i)).toMatrix ((unipartiteIdxEquiv d).symm a)
          ((unipartiteIdxEquiv d).symm b)
      rw [toMatrix_realProdTensor_apply, Fin.prod_univ_one]
      simp [v, unipartiteIdxEquiv_symm_apply_zero, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
    rw [hw_eq]
    exact Submodule.sum_mem (realPsdtCone d).toPointedCone fun i _ ↦
      realProdTensor_mem_realPsdtCone (v i)

/-- For unipartite systems (`m = 1`), `hermPsdtCone d` is isometrically equivalent to the matrix
PSD cone `ProperCone.hermPsdCone (Fin (d 0))`. -/
theorem mem_hermPsdtCone_unipartite_iff (d : Fin 1 → ℕ) (w : HermTensorSpace d) :
    w ∈ hermPsdtCone d ↔ unipartiteHermEquiv d w ∈ ProperCone.hermPsdCone (Fin (d 0)) := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · have hpsd := hermPsdtCone_le_hermPsdCone d hw
    change ((unipartiteHermEquiv d w).toMatrix).PosSemidef
    exact (Matrix.posSemidef_submatrix_equiv (unipartiteIdxEquiv d).symm).mpr hpsd
  · obtain ⟨r, u, hu⟩ := exists_sum_outerSelf_of_posSemidef_herm
      (B := unipartiteHermEquiv d w) hw
    let v : Fin r → ∀ k : Fin 1, EuclideanSpace ℂ (Fin (d k)) := fun i k ↦
      WithLp.toLp 2 fun a ↦ (u i).ofLp (Fin.cast (congrArg d (Fin.eq_zero k)) a)
    have hw_eq : w = ∑ i : Fin r, hermProdTensor (v i) := by
      apply (unipartiteHermEquiv d).injective
      rw [map_sum, hu]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ext a b
      change (Matrix.HermFrobenius.outerSelf (u i)).toMatrix a b =
        (hermProdTensor (v i)).toMatrix ((unipartiteIdxEquiv d).symm a)
          ((unipartiteIdxEquiv d).symm b)
      rw [toMatrix_hermProdTensor_apply, Fin.prod_univ_one]
      simp [v, unipartiteIdxEquiv_symm_apply_zero, Matrix.HermFrobenius.toMatrix_outerSelf,
        Matrix.vecMulVec_apply]
    rw [hw_eq]
    exact Submodule.sum_mem (hermPsdtCone d).toPointedCone fun i _ ↦
      hermProdTensor_mem_hermPsdtCone (v i)

/-- For unipartite systems (`m = 1`), the set of separable states coincides with the set of all
density matrices. -/
theorem mem_separableStates_unipartite_iff (d : Fin 1 → ℕ) (ρ : HermTensorSpace d) :
    ρ ∈ separableStates d ↔ ρ ∈ densitySet (TensorIdx d) := by
  refine ⟨fun h ↦ separableStates_subset_densitySet d h, fun ⟨hpsd, htr⟩ ↦ ⟨?_, htr⟩⟩
  change ρ ∈ hermPsdtCone d
  rw [mem_hermPsdtCone_unipartite_iff]
  change (Matrix.HermFrobenius.toMatrix (unipartiteHermEquiv d ρ)).PosSemidef
  exact (Matrix.posSemidef_submatrix_equiv (unipartiteIdxEquiv d).symm).mpr hpsd

attribute [nolint defsWithUnderscore]
  realId hermId realPsdtCone hermPsdtCone separableStates IsCompactFactorizationSizeReal
  IsCompactFactorizationSizeHerm RealLiftSpace HermLiftSpace realLiftMap hermLiftMap
  unipartiteIdxEquiv unipartiteSymmEquiv unipartiteHermEquiv

end Papers.arxiv_2511_05258
