module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, "Convergence of Ray- and
   Pixel-Driven Discretization Frameworks in the Strong Operator Topology", arXiv:2503.03069,
   https://arxiv.org/abs/2503.03069v1, DOI: https://doi.org/10.3934/ipi.2026007. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03069.ContinuousOperators
public import Papers.arxiv_2503_03069.IntersectionLength
public import Papers.arxiv_2503_03069.PixelWeights

/-!
# Discretized Radon and Backprojection Operators, Adjointness, and Uniform Operator Norm Bounds

This module promotes the convolutional discretized Radon and backprojection maps (`convRadonFn`,
`convBackprojFn`, `sparseConvRadonFn`, `sparseConvBackprojFn`, and their ray-driven and pixel-driven
specializations) to bounded continuous linear operators between the canonical $L^2$ Hilbert spaces,
proves their finite-rank range and Hilbert-space adjointness, and establishes the uniform operator
norm bounds of Lemma 3.8 across full-angle, limited-angle, and sparse-angle grids.

All results in this module are proved under standard Lean axioms.

## Main declarations

- **$L^2$ basis embeddings and discretized bounded linear operators**:
  `pixelBasisL2`, `sinogramBasisL2`, `sparseSinogramBasisL2`, `convRadonCLM`, `convBackprojCLM`,
  `rayRadonCLM`, `rayBackprojCLM`, `pixelRadonCLM`, `pixelBackprojCLM`, `sparseConvRadonCLM`,
  `sparseConvBackprojCLM`, `sparseRayRadonCLM`, `sparseRayBackprojCLM`, `sparsePixelRadonCLM`,
  `sparsePixelBackprojCLM`.
- **Finite-rank range and Hilbert-space adjointness**:
  `finiteDimensional_range_convRadonCLM`, `finiteDimensional_range_convBackprojCLM`,
  `adjoint_convRadonCLM`, `adjoint_rayRadonCLM`, `adjoint_pixelRadonCLM`,
  `adjoint_sparseConvRadonCLM`, `adjoint_sparseRayRadonCLM`, `adjoint_sparsePixelRadonCLM`,
  `norm_sparseConvRadonCLM_eq`.
- **Uniform operator norm bounds (Lemma 3.8)**:
  `norm_convRadonCLM_le_of_row_col_bounds`, `norm_rayRadonCLM_le`, `norm_rayBackprojCLM_le`,
  `norm_pixelRadonCLM_le`, `norm_pixelBackprojCLM_le`, `nonempty_rayBoundedGrids`,
  `bddAbove_norm_rayRadonCLM`, `csSup_norm_rayRadonCLM_le`, `csSup_norm_rayBackprojCLM_le`,
  `nonempty_pixelBoundedGrids`, `bddAbove_norm_pixelRadonCLM`, `csSup_norm_pixelRadonCLM_le`,
  `csSup_norm_pixelBackprojCLM_le`.

## Source correspondence

From `balanced_resolutions.tex`:
- `\label{equ_def_convolutional_radon}` and `\label{equ_def_convolutional_backproj_discrete}`
  (Definition 2.7): continuity, finite-dimensional range, and Hilbert-space adjointness of
  $\mathcal{R}_\delta^\omega$ and $\mathcal{R}_\delta^{\omega*}$.
- `\label{Lemma_bounded_operators}`, `\label{equ_lemma_bounded_rd}`, `\label{equ_lemma_bounded_pd}`
  (Lemma 3.8): uniform $L^2$ operator norm bounds for ray- and pixel-driven operators.
- `\label{thm_convergence_sparse_angle}` (Corollary 3.4 proof): equality of operator norms between
  sparse-angle and full-angle sinogram discretizations.
-/

public section

namespace Papers.arxiv_2503_03069

open MeasureTheory InnerProductSpace Real Function
open scoped ENNReal NNReal

section BasisEmbeddingsAndCLM

/-- `MemLp` membership of the spatial pixel basis function $u_{ij}$ in $L^2(\Omega)$. -/
theorem memLp_pixelBasis (nx : ℕ) (i j : Fin nx) :
    MemLp (pixelBasis nx i j) 2 (volume.restrict radonSpatialDomain) := by
  refine MemLp.of_bound (measurable_pixelBasis nx i j).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, pixelBasis_apply]
  by_cases hx : x ∈ pixelSquare nx i j
  · by_cases hf : x ∈ frontier (pixelSquare nx i j)
    · simp [hx, hf]; norm_num
    · simp [hx, hf]
  · have hf : x ∉ frontier (pixelSquare nx i j) := fun h ↦
      hx ((isClosed_pixelSquare nx i j).closure_eq ▸ frontier_subset_closure h)
    simp [hx, hf]

/-- Embedding of the spatial pixel basis function $u_{ij}$ into `ImageL2`. -/
noncomputable def pixelBasisL2 (nx : ℕ) (i j : Fin nx) : ImageL2 :=
  (memLp_pixelBasis nx i j).toLp (pixelBasis nx i j)

/-- Definitional unfolding of `pixelBasisL2`. -/
lemma pixelBasisL2_def (nx : ℕ) (i j : Fin nx) :
    pixelBasisL2 nx i j = (memLp_pixelBasis nx i j).toLp (pixelBasis nx i j) := by rfl

/-- Almost-everywhere evaluation of `pixelBasisL2`. -/
theorem coeFn_pixelBasisL2 (nx : ℕ) (i j : Fin nx) :
    pixelBasisL2 nx i j =ᵐ[volume.restrict radonSpatialDomain] pixelBasis nx i j :=
  (memLp_pixelBasis nx i j).coeFn_toLp

/-- Inner product of `pixelBasisL2` with $f \in L^2(\Omega)$ equals $\int_{X_{ij}} \chi_\Omega f$.
-/
theorem inner_pixelBasisL2_eq {nx : ℕ} (hnx : 0 < nx) (i j : Fin nx) (f : ImageL2) :
    ⟪pixelBasisL2 nx i j, f⟫_ℝ =
      ∫ x in pixelSquare nx i j, Set.indicator radonSpatialDomain f x := by
  rw [L2.inner_def]
  have hae : (fun x ↦ ⟪pixelBasisL2 nx i j x, f x⟫_ℝ) =ᵐ[volume.restrict radonSpatialDomain]
      fun x ↦ Set.indicator (pixelSquare nx i j) (fun _ ↦ (1 : ℝ)) x * f x := by
    filter_upwards [coeFn_pixelBasisL2 nx i j,
      ae_restrict_of_ae (pixelBasis_ae_eq_indicator hnx i j)] with x hx1 hx2
    rw [RCLike.inner_apply, conj_trivial, mul_comm, hx1, hx2]; rfl
  rw [integral_congr_ae hae, ← integral_indicator measurableSet_radonSpatialDomain,
    ← integral_indicator (measurableSet_pixelSquare nx i j)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx1 : x ∈ radonSpatialDomain <;> by_cases hx2 : x ∈ pixelSquare nx i j <;>
    simp [hx1, hx2]

/-- `MemLp` membership of the sinogram cell indicator $v_{qp}$ in $L^2(\mathcal{S}_{\mathcal{A}})$.
-/
theorem memLp_sinogramBasis {a b : ℝ} (G : LimitedAngleGrid a b)
    (q : Fin G.nphi) (p : Fin G.ns) :
    MemLp (G.sinogramBasis q p) 2 (volume.restrict (limitedSinogramDomain a b)) := by
  have hm : Measurable (G.sinogramBasis q p) := by
    rw [LimitedAngleGrid.sinogramBasis_def]
    exact measurable_const.indicator (G.measurableSet_sinogramCell q p)
  refine MemLp.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ps ↦ ?_)
  rw [Real.norm_eq_abs, LimitedAngleGrid.sinogramBasis_apply]
  by_cases hps : ps ∈ G.sinogramCell q p <;> simp [hps]

/-- Embedding of the sinogram cell indicator $v_{qp}$ into `LimitedSinogramL2 a b`. -/
noncomputable def sinogramBasisL2 {a b : ℝ} (G : LimitedAngleGrid a b)
    (q : Fin G.nphi) (p : Fin G.ns) : LimitedSinogramL2 a b :=
  (memLp_sinogramBasis G q p).toLp (G.sinogramBasis q p)

/-- Definitional unfolding of `sinogramBasisL2`. -/
lemma sinogramBasisL2_def {a b : ℝ} (G : LimitedAngleGrid a b)
    (q : Fin G.nphi) (p : Fin G.ns) :
    sinogramBasisL2 G q p = (memLp_sinogramBasis G q p).toLp (G.sinogramBasis q p) := by rfl

/-- Almost-everywhere evaluation of `sinogramBasisL2`. -/
theorem coeFn_sinogramBasisL2 {a b : ℝ} (G : LimitedAngleGrid a b)
    (q : Fin G.nphi) (p : Fin G.ns) :
    sinogramBasisL2 G q p =ᵐ[volume.restrict (limitedSinogramDomain a b)]
      G.sinogramBasis q p :=
  (memLp_sinogramBasis G q p).coeFn_toLp

/-- Inner product of `sinogramBasisL2` with $g \in L^2(\mathcal{S}_{\mathcal{A}})$ equals
$\int_{\Phi_q \times S_p} g$. -/
theorem inner_sinogramBasisL2_eq {a b : ℝ} (G : LimitedAngleGrid a b)
    (q : Fin G.nphi) (p : Fin G.ns) (g : LimitedSinogramL2 a b) :
    ⟪sinogramBasisL2 G q p, g⟫_ℝ = ∫ ps in G.sinogramCell q p, g ps := by
  rw [L2.inner_def, setIntegral_sinogramCell_eq_restrict G q p g,
    ← integral_indicator (G.measurableSet_sinogramCell q p)]
  refine integral_congr_ae ((coeFn_sinogramBasisL2 G q p).mono fun ps hps ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm, hps, LimitedAngleGrid.sinogramBasis_apply]
  by_cases hm : ps ∈ G.sinogramCell q p <;> simp [hm]

/-- Indicator function of the $(q, p)$-th sparse sinogram detector bin
$\{\phi_q\} \times (S_p \cap (-1, 1))$. -/
noncomputable def sparseSinogramBasis {F : SparseAngleSet} (G : SparseAngleGrid F)
    (q : Fin F.nphi) (p : Fin G.ns) : ℝ × ℝ → ℝ :=
  Set.indicator ({F.phi q} ×ˢ (G.toSinogramGrid.detectorCell p ∩ Set.Ioo (-1) 1)) 1

/-- Definitional unfolding of `sparseSinogramBasis`. -/
lemma sparseSinogramBasis_def {F : SparseAngleSet} (G : SparseAngleGrid F)
    (q : Fin F.nphi) (p : Fin G.ns) :
    sparseSinogramBasis G q p =
      Set.indicator ({F.phi q} ×ˢ (G.toSinogramGrid.detectorCell p ∩ Set.Ioo (-1) 1)) 1 := by rfl

/-- Pointwise evaluation of `sparseSinogramBasis`. -/
@[simp, grind =]
theorem sparseSinogramBasis_apply {F : SparseAngleSet} (G : SparseAngleGrid F)
    (q : Fin F.nphi) (p : Fin G.ns) (ps : ℝ × ℝ) :
    sparseSinogramBasis G q p ps =
      Set.indicator ({F.phi q} ×ˢ (G.toSinogramGrid.detectorCell p ∩ Set.Ioo (-1) 1)) 1 ps := by
  rfl

/-- `MemLp` membership of `sparseSinogramBasis` in $L^2(\mathcal{S}_{\mathbb{F}})$. -/
theorem memLp_sparseSinogramBasis {F : SparseAngleSet} (G : SparseAngleGrid F)
    (q : Fin F.nphi) (p : Fin G.ns) :
    MemLp (sparseSinogramBasis G q p) 2 (sparseSinogramMeasure F) := by
  have hm : Measurable (sparseSinogramBasis G q p) := by
    rw [sparseSinogramBasis_def]
    exact measurable_const.indicator
      ((measurableSet_singleton _).prod
        ((G.toSinogramGrid.measurableSet_detectorCell p).inter measurableSet_Ioo))
  refine MemLp.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ps ↦ ?_)
  rw [Real.norm_eq_abs, sparseSinogramBasis_apply]
  by_cases hps : ps ∈ {F.phi q} ×ˢ (G.toSinogramGrid.detectorCell p ∩ Set.Ioo (-1) 1) <;>
    simp [hps]

/-- Embedding of `sparseSinogramBasis G q p` into `SparseSinogramL2 F`. -/
noncomputable def sparseSinogramBasisL2 {F : SparseAngleSet} (G : SparseAngleGrid F)
    (q : Fin F.nphi) (p : Fin G.ns) : SparseSinogramL2 F :=
  (memLp_sparseSinogramBasis G q p).toLp (sparseSinogramBasis G q p)

/-- Definitional unfolding of `sparseSinogramBasisL2`. -/
lemma sparseSinogramBasisL2_def {F : SparseAngleSet} (G : SparseAngleGrid F)
    (q : Fin F.nphi) (p : Fin G.ns) :
    sparseSinogramBasisL2 G q p =
      (memLp_sparseSinogramBasis G q p).toLp (sparseSinogramBasis G q p) := by rfl

/-- Almost-everywhere evaluation of `sparseSinogramBasisL2`. -/
theorem coeFn_sparseSinogramBasisL2 {F : SparseAngleSet} (G : SparseAngleGrid F)
    (q : Fin F.nphi) (p : Fin G.ns) :
    sparseSinogramBasisL2 G q p =ᵐ[sparseSinogramMeasure F] sparseSinogramBasis G q p :=
  (memLp_sparseSinogramBasis G q p).coeFn_toLp

/-- Inner product of `sparseSinogramBasisL2` with $g \in L^2(\mathcal{S}_{\mathbb{F}})$ equals
$|\Phi_q| \int_{S_p \cap (-1, 1)} g(\phi_q, s)\,ds$. -/
theorem inner_sparseSinogramBasisL2_eq {F : SparseAngleSet} (G : SparseAngleGrid F)
    (q : Fin F.nphi) (p : Fin G.ns) (g : SparseSinogramL2 F) :
    ⟪sparseSinogramBasisL2 G q p, g⟫_ℝ =
      F.angleCellLength q *
        ∫ s in G.toSinogramGrid.detectorCell p ∩ Set.Ioo (-1) 1, g (F.phi q, s) := by
  have hint : Integrable (fun ps ↦ sparseSinogramBasis G q p ps * g ps)
      (sparseSinogramMeasure F) :=
    (memLp_sparseSinogramBasis G q p).integrable_mul (Lp.memLp g)
  have hlhs : ⟪sparseSinogramBasisL2 G q p, g⟫_ℝ =
      ∫ ps, sparseSinogramBasis G q p ps * g ps ∂(sparseSinogramMeasure F) := by
    rw [L2.inner_def]
    exact integral_congr_ae ((coeFn_sparseSinogramBasisL2 G q p).mono fun ps hps ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm, hps])
  rw [hlhs, integral_sparseSinogramMeasure F hint]
  simp only [smul_eq_mul]
  rw [Finset.sum_eq_single q]
  · congr 1
    let p₀ : Fin G.toSinogramGrid.ns := p
    change ∫ s in Set.Ioo (-1 : ℝ) 1, sparseSinogramBasis G q p (F.phi q, s) * g (F.phi q, s) =
      ∫ s in G.toSinogramGrid.detectorCell p₀ ∩ Set.Ioo (-1 : ℝ) 1, g (F.phi q, s)
    rw [Set.inter_comm (G.toSinogramGrid.detectorCell p₀) (Set.Ioo (-1 : ℝ) 1)]
    refine (integral_congr_ae ?_).trans
      (setIntegral_indicator (G.toSinogramGrid.measurableSet_detectorCell p₀))
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (-1 : ℝ) 1))] with s hs
    change sparseSinogramBasis G q p (F.phi q, s) * g (F.phi q, s) =
      Set.indicator (G.toSinogramGrid.detectorCell p₀) (fun s ↦ g (F.phi q, s)) s
    rw [sparseSinogramBasis_apply]
    change Set.indicator ({F.phi q} ×ˢ (G.toSinogramGrid.detectorCell p₀ ∩ Set.Ioo (-1) 1)) 1
        (F.phi q, s) * g (F.phi q, s) =
      Set.indicator (G.toSinogramGrid.detectorCell p₀) (fun s ↦ g (F.phi q, s)) s
    by_cases hp : s ∈ G.toSinogramGrid.detectorCell p₀
    · have hm2 : (F.phi q, s) ∈
          ({F.phi q} : Set ℝ) ×ˢ (G.toSinogramGrid.detectorCell p₀ ∩ Set.Ioo (-1) 1) :=
        ⟨rfl, hp, hs⟩
      rw [Set.indicator_of_mem hm2, Set.indicator_of_mem hp, Pi.one_apply, one_mul]
    · have hm2 : (F.phi q, s) ∉
          ({F.phi q} : Set ℝ) ×ˢ (G.toSinogramGrid.detectorCell p₀ ∩ Set.Ioo (-1) 1) :=
        fun h ↦ hp h.2.1
      rw [Set.indicator_of_notMem hm2, Set.indicator_of_notMem hp, zero_mul]
  · intro q' _ hne
    suffices ∫ s in Set.Ioo (-1 : ℝ) 1, sparseSinogramBasis G q p (F.phi q', s) *
        g (F.phi q', s) = 0 by rw [this, mul_zero]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
    have hnot : (F.phi q', s) ∉
        ({F.phi q} : Set ℝ) ×ˢ (G.toSinogramGrid.detectorCell p ∩ Set.Ioo (-1) 1) :=
      fun hm ↦ hne (F.phi_strictMono.injective hm.1)
    simp [sparseSinogramBasis_apply, Set.indicator_of_notMem hnot]
  · intro hq; exact absurd (Finset.mem_univ q) hq

private lemma coeFn_finset_sum_lp {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (F : ι → Lp ℝ 2 μ) :
    (∑ i ∈ s, F i : Lp ℝ 2 μ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    simpa using hx
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum]

/-- Bounded linear convolutional Radon operator
$\mathcal{R}_\delta^\omega : L^2(\Omega) \to L^2([a, b) \times (-1, 1))$. -/
noncomputable def convRadonCLM {a b : ℝ} (G : LimitedAngleGrid a b) (ω : ℝ → ℝ → ℝ) :
    ImageL2 →L[ℝ] LimitedSinogramL2 a b :=
  ∑ q : Fin G.nphi, ∑ p : Fin G.ns, ∑ i : Fin G.nx, ∑ j : Fin G.nx,
    ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) •
      InnerProductSpace.rankOne ℝ (sinogramBasisL2 G q p) (pixelBasisL2 G.nx i j)

/-- Definitional unfolding of `convRadonCLM`. -/
lemma convRadonCLM_def {a b : ℝ} (G : LimitedAngleGrid a b) (ω : ℝ → ℝ → ℝ) :
    convRadonCLM G ω =
      ∑ q : Fin G.nphi, ∑ p : Fin G.ns, ∑ i : Fin G.nx, ∑ j : Fin G.nx,
        ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) •
          InnerProductSpace.rankOne ℝ (sinogramBasisL2 G q p) (pixelBasisL2 G.nx i j) := by rfl

/-- Bounded linear convolutional backprojection operator
$\mathcal{R}_\delta^{\omega*} : L^2([a, b) \times (-1, 1)) \to L^2(\Omega)$. -/
noncomputable def convBackprojCLM {a b : ℝ} (G : LimitedAngleGrid a b) (ω : ℝ → ℝ → ℝ) :
    LimitedSinogramL2 a b →L[ℝ] ImageL2 :=
  ∑ i : Fin G.nx, ∑ j : Fin G.nx, ∑ q : Fin G.nphi, ∑ p : Fin G.ns,
    ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) •
      InnerProductSpace.rankOne ℝ (pixelBasisL2 G.nx i j) (sinogramBasisL2 G q p)

/-- Definitional unfolding of `convBackprojCLM`. -/
lemma convBackprojCLM_def {a b : ℝ} (G : LimitedAngleGrid a b) (ω : ℝ → ℝ → ℝ) :
    convBackprojCLM G ω =
      ∑ i : Fin G.nx, ∑ j : Fin G.nx, ∑ q : Fin G.nphi, ∑ p : Fin G.ns,
        ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) •
          InnerProductSpace.rankOne ℝ (pixelBasisL2 G.nx i j) (sinogramBasisL2 G q p) := by rfl

/-- Ray-driven forward operator $\mathcal{R}_\delta^{\mathrm{rd}}$ on `LimitedAngleGrid a b`. -/
noncomputable def rayRadonCLM {a b : ℝ} (G : LimitedAngleGrid a b) :
    ImageL2 →L[ℝ] LimitedSinogramL2 a b :=
  convRadonCLM G (rayWeight G.deltaX)

/-- Definitional unfolding of `rayRadonCLM`. -/
lemma rayRadonCLM_def {a b : ℝ} (G : LimitedAngleGrid a b) :
    rayRadonCLM G = convRadonCLM G (rayWeight G.deltaX) := by rfl

/-- Ray-driven backprojection operator $\mathcal{R}_\delta^{\mathrm{rd}*}$ on
`LimitedAngleGrid a b`. -/
noncomputable def rayBackprojCLM {a b : ℝ} (G : LimitedAngleGrid a b) :
    LimitedSinogramL2 a b →L[ℝ] ImageL2 :=
  convBackprojCLM G (rayWeight G.deltaX)

/-- Definitional unfolding of `rayBackprojCLM`. -/
lemma rayBackprojCLM_def {a b : ℝ} (G : LimitedAngleGrid a b) :
    rayBackprojCLM G = convBackprojCLM G (rayWeight G.deltaX) := by rfl

/-- Pixel-driven forward operator $\mathcal{R}_\delta^{\mathrm{pd}}$ on `LimitedAngleGrid a b`. -/
noncomputable def pixelRadonCLM {a b : ℝ} (G : LimitedAngleGrid a b) :
    ImageL2 →L[ℝ] LimitedSinogramL2 a b :=
  convRadonCLM G (fun _ t ↦ pixelWeight G.deltaS t)

/-- Definitional unfolding of `pixelRadonCLM`. -/
lemma pixelRadonCLM_def {a b : ℝ} (G : LimitedAngleGrid a b) :
    pixelRadonCLM G = convRadonCLM G (fun _ t ↦ pixelWeight G.deltaS t) := by rfl

/-- Pixel-driven backprojection operator $\mathcal{R}_\delta^{\mathrm{pd}*}$ on
`LimitedAngleGrid a b`. -/
noncomputable def pixelBackprojCLM {a b : ℝ} (G : LimitedAngleGrid a b) :
    LimitedSinogramL2 a b →L[ℝ] ImageL2 :=
  convBackprojCLM G (fun _ t ↦ pixelWeight G.deltaS t)

/-- Definitional unfolding of `pixelBackprojCLM`. -/
lemma pixelBackprojCLM_def {a b : ℝ} (G : LimitedAngleGrid a b) :
    pixelBackprojCLM G = convBackprojCLM G (fun _ t ↦ pixelWeight G.deltaS t) := by rfl

/-- Sparse-angle bounded linear convolutional Radon operator
$\mathcal{R}_{\delta, \mathbb{F}}^\omega : L^2(\Omega) \to L^2(\mathcal{S}_{\mathbb{F}})$. -/
noncomputable def sparseConvRadonCLM {F : SparseAngleSet} (G : SparseAngleGrid F)
    (ω : ℝ → ℝ → ℝ) : ImageL2 →L[ℝ] SparseSinogramL2 F :=
  ∑ q : Fin F.nphi, ∑ p : Fin G.ns, ∑ i : Fin G.nx, ∑ j : Fin G.nx,
    ω (F.phi q) (⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ -
        G.toSinogramGrid.detectorCenter p) •
      InnerProductSpace.rankOne ℝ (sparseSinogramBasisL2 G q p) (pixelBasisL2 G.nx i j)

/-- Definitional unfolding of `sparseConvRadonCLM`. -/
lemma sparseConvRadonCLM_def {F : SparseAngleSet} (G : SparseAngleGrid F) (ω : ℝ → ℝ → ℝ) :
    sparseConvRadonCLM G ω =
      ∑ q : Fin F.nphi, ∑ p : Fin G.ns, ∑ i : Fin G.nx, ∑ j : Fin G.nx,
        ω (F.phi q) (⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ -
            G.toSinogramGrid.detectorCenter p) •
          InnerProductSpace.rankOne ℝ (sparseSinogramBasisL2 G q p) (pixelBasisL2 G.nx i j) := by
  rfl

/-- Sparse-angle bounded linear convolutional backprojection operator
$\mathcal{R}_{\delta, \mathbb{F}}^{\omega*} : L^2(\mathcal{S}_{\mathbb{F}}) \to L^2(\Omega)$. -/
noncomputable def sparseConvBackprojCLM {F : SparseAngleSet} (G : SparseAngleGrid F)
    (ω : ℝ → ℝ → ℝ) : SparseSinogramL2 F →L[ℝ] ImageL2 :=
  ∑ i : Fin G.nx, ∑ j : Fin G.nx, ∑ q : Fin F.nphi, ∑ p : Fin G.ns,
    ω (F.phi q) (⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ -
        G.toSinogramGrid.detectorCenter p) •
      InnerProductSpace.rankOne ℝ (pixelBasisL2 G.nx i j) (sparseSinogramBasisL2 G q p)

/-- Definitional unfolding of `sparseConvBackprojCLM`. -/
lemma sparseConvBackprojCLM_def {F : SparseAngleSet} (G : SparseAngleGrid F) (ω : ℝ → ℝ → ℝ) :
    sparseConvBackprojCLM G ω =
      ∑ i : Fin G.nx, ∑ j : Fin G.nx, ∑ q : Fin F.nphi, ∑ p : Fin G.ns,
        ω (F.phi q) (⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ -
            G.toSinogramGrid.detectorCenter p) •
          InnerProductSpace.rankOne ℝ (pixelBasisL2 G.nx i j) (sparseSinogramBasisL2 G q p) := by
  rfl

/-- Sparse-angle ray-driven forward operator $\mathcal{R}_{\delta, \mathbb{F}}^{\mathrm{rd}}$. -/
noncomputable def sparseRayRadonCLM {F : SparseAngleSet} (G : SparseAngleGrid F) :
    ImageL2 →L[ℝ] SparseSinogramL2 F :=
  sparseConvRadonCLM G (rayWeight G.toSinogramGrid.deltaX)

/-- Definitional unfolding of `sparseRayRadonCLM`. -/
lemma sparseRayRadonCLM_def {F : SparseAngleSet} (G : SparseAngleGrid F) :
    sparseRayRadonCLM G = sparseConvRadonCLM G (rayWeight G.toSinogramGrid.deltaX) := by rfl

/-- Sparse-angle ray-driven backprojection operator
$\mathcal{R}_{\delta, \mathbb{F}}^{\mathrm{rd}*}$. -/
noncomputable def sparseRayBackprojCLM {F : SparseAngleSet} (G : SparseAngleGrid F) :
    SparseSinogramL2 F →L[ℝ] ImageL2 :=
  sparseConvBackprojCLM G (rayWeight G.toSinogramGrid.deltaX)

/-- Definitional unfolding of `sparseRayBackprojCLM`. -/
lemma sparseRayBackprojCLM_def {F : SparseAngleSet} (G : SparseAngleGrid F) :
    sparseRayBackprojCLM G = sparseConvBackprojCLM G (rayWeight G.toSinogramGrid.deltaX) := by rfl

/-- Sparse-angle pixel-driven forward operator $\mathcal{R}_{\delta, \mathbb{F}}^{\mathrm{pd}}$. -/
noncomputable def sparsePixelRadonCLM {F : SparseAngleSet} (G : SparseAngleGrid F) :
    ImageL2 →L[ℝ] SparseSinogramL2 F :=
  sparseConvRadonCLM G (fun _ t ↦ pixelWeight G.toSinogramGrid.deltaS t)

/-- Definitional unfolding of `sparsePixelRadonCLM`. -/
lemma sparsePixelRadonCLM_def {F : SparseAngleSet} (G : SparseAngleGrid F) :
    sparsePixelRadonCLM G =
      sparseConvRadonCLM G (fun _ t ↦ pixelWeight G.toSinogramGrid.deltaS t) := by rfl

/-- Sparse-angle pixel-driven backprojection operator
$\mathcal{R}_{\delta, \mathbb{F}}^{\mathrm{pd}*}$. -/
noncomputable def sparsePixelBackprojCLM {F : SparseAngleSet} (G : SparseAngleGrid F) :
    SparseSinogramL2 F →L[ℝ] ImageL2 :=
  sparseConvBackprojCLM G (fun _ t ↦ pixelWeight G.toSinogramGrid.deltaS t)

/-- Definitional unfolding of `sparsePixelBackprojCLM`. -/
lemma sparsePixelBackprojCLM_def {F : SparseAngleSet} (G : SparseAngleGrid F) :
    sparsePixelBackprojCLM G =
      sparseConvBackprojCLM G (fun _ t ↦ pixelWeight G.toSinogramGrid.deltaS t) := by rfl

/-- Expansion of `convRadonCLM G ω f` in the $L^2$ sinogram basis `sinogramBasisL2`. -/
theorem convRadonCLM_apply_eq_sum {a b : ℝ} (G : LimitedAngleGrid a b) (ω : ℝ → ℝ → ℝ)
    (f : ImageL2) :
    convRadonCLM G ω f =
      ∑ q : Fin G.nphi, ∑ p : Fin G.ns,
        (∑ i : Fin G.nx, ∑ j : Fin G.nx,
          ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) *
            ∫ x in pixelSquare G.nx i j, Set.indicator radonSpatialDomain f x) •
          sinogramBasisL2 G q p := by
  rw [convRadonCLM_def]
  simp only [sum_apply, smul_apply,
    InnerProductSpace.rankOne_apply, inner_pixelBasisL2_eq G.nx_pos, smul_smul, Finset.sum_smul]

/-- Almost-everywhere evaluation of `convRadonCLM` as `convRadonFn`. -/
theorem coeFn_convRadonCLM {a b : ℝ} (G : LimitedAngleGrid a b) (ω : ℝ → ℝ → ℝ) (f : ImageL2) :
    convRadonCLM G ω f =ᵐ[volume.restrict (limitedSinogramDomain a b)] convRadonFn G ω f := by
  rw [convRadonCLM_apply_eq_sum]
  set c : Fin G.nphi → Fin G.ns → ℝ := fun q p ↦ ∑ i : Fin G.nx, ∑ j : Fin G.nx,
    ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) *
      ∫ x in pixelSquare G.nx i j, Set.indicator radonSpatialDomain f x
  have h1 := coeFn_finset_sum_lp Finset.univ
    (fun q : Fin G.nphi ↦ ∑ p : Fin G.ns, c q p • sinogramBasisL2 G q p)
  have h2 : ∀ q : Fin G.nphi,
      (∑ p : Fin G.ns, c q p • sinogramBasisL2 G q p : LimitedSinogramL2 a b)
        =ᵐ[volume.restrict (limitedSinogramDomain a b)]
        fun ps ↦ ∑ p : Fin G.ns, G.sinogramBasis q p ps * c q p := fun q ↦ by
    filter_upwards [coeFn_finset_sum_lp Finset.univ (fun p : Fin G.ns ↦
      c q p • sinogramBasisL2 G q p),
      ae_all_iff.mpr fun p : Fin G.ns ↦ Lp.coeFn_smul (c q p) (sinogramBasisL2 G q p),
      ae_all_iff.mpr fun p : Fin G.ns ↦ coeFn_sinogramBasisL2 G q p] with ps hsum hsmul hb
    rw [hsum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [hsmul p, Pi.smul_apply, smul_eq_mul, hb p, mul_comm]
  filter_upwards [h1, ae_all_iff.mpr h2] with ps hsum1 hsum2
  rw [hsum1, convRadonFn_apply, convRadonCubeFn_apply]
  exact Finset.sum_congr rfl fun q _ ↦ hsum2 q

/-- Almost-everywhere evaluation of `rayRadonCLM` as `rayRadonFn`. -/
theorem coeFn_rayRadonCLM {a b : ℝ} (G : LimitedAngleGrid a b) (f : ImageL2) :
    rayRadonCLM G f =ᵐ[volume.restrict (limitedSinogramDomain a b)] rayRadonFn G f := by
  rw [rayRadonCLM_def, rayRadonFn_def]; exact coeFn_convRadonCLM G _ f

/-- Almost-everywhere evaluation of `pixelRadonCLM` as `pixelRadonFn`. -/
theorem coeFn_pixelRadonCLM {a b : ℝ} (G : LimitedAngleGrid a b) (f : ImageL2) :
    pixelRadonCLM G f =ᵐ[volume.restrict (limitedSinogramDomain a b)] pixelRadonFn G f := by
  rw [pixelRadonCLM_def, pixelRadonFn_def]; exact coeFn_convRadonCLM G _ f

/-- Expansion of `convBackprojCLM G ω g` in the $L^2$ pixel basis `pixelBasisL2`. -/
theorem convBackprojCLM_apply_eq_sum {a b : ℝ} (G : LimitedAngleGrid a b) (ω : ℝ → ℝ → ℝ)
    (g : LimitedSinogramL2 a b) :
    convBackprojCLM G ω g =
      ∑ i : Fin G.nx, ∑ j : Fin G.nx,
        (∑ q : Fin G.nphi, ∑ p : Fin G.ns,
          ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) *
            ∫ ps in G.sinogramCell q p, g ps) •
          pixelBasisL2 G.nx i j := by
  rw [convBackprojCLM_def]
  simp only [sum_apply, smul_apply,
    InnerProductSpace.rankOne_apply, inner_sinogramBasisL2_eq G, smul_smul, Finset.sum_smul]

/-- Almost-everywhere evaluation of `convBackprojCLM` as `convBackprojFn`. -/
theorem coeFn_convBackprojCLM {a b : ℝ} (G : LimitedAngleGrid a b) (ω : ℝ → ℝ → ℝ)
    (g : LimitedSinogramL2 a b) :
    convBackprojCLM G ω g =ᵐ[volume.restrict radonSpatialDomain] convBackprojFn G ω g := by
  rw [convBackprojCLM_apply_eq_sum]
  set d : Fin G.nx → Fin G.nx → ℝ := fun i j ↦ ∑ q : Fin G.nphi, ∑ p : Fin G.ns,
    ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) *
      ∫ ps in G.sinogramCell q p, g ps
  have h1 := coeFn_finset_sum_lp Finset.univ
    (fun i : Fin G.nx ↦ ∑ j : Fin G.nx, d i j • pixelBasisL2 G.nx i j)
  have h2 : ∀ i : Fin G.nx,
      (∑ j : Fin G.nx, d i j • pixelBasisL2 G.nx i j : ImageL2)
        =ᵐ[volume.restrict radonSpatialDomain]
        fun x ↦ ∑ j : Fin G.nx, pixelBasis G.nx i j x * d i j := fun i ↦ by
    filter_upwards [coeFn_finset_sum_lp Finset.univ (fun j : Fin G.nx ↦
      d i j • pixelBasisL2 G.nx i j),
      ae_all_iff.mpr fun j : Fin G.nx ↦ Lp.coeFn_smul (d i j) (pixelBasisL2 G.nx i j),
      ae_all_iff.mpr fun j : Fin G.nx ↦ coeFn_pixelBasisL2 G.nx i j] with x hsum hsmul hb
    rw [hsum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hsmul j, Pi.smul_apply, smul_eq_mul, hb j, mul_comm]
  filter_upwards [h1, ae_all_iff.mpr h2] with x hsum1 hsum2
  rw [hsum1, convBackprojFn_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hsum2 i

/-- Almost-everywhere evaluation of `rayBackprojCLM` as `rayBackprojFn`. -/
theorem coeFn_rayBackprojCLM {a b : ℝ} (G : LimitedAngleGrid a b) (g : LimitedSinogramL2 a b) :
    rayBackprojCLM G g =ᵐ[volume.restrict radonSpatialDomain] rayBackprojFn G g := by
  rw [rayBackprojCLM_def, rayBackprojFn_def]; exact coeFn_convBackprojCLM G _ g

/-- Almost-everywhere evaluation of `pixelBackprojCLM` as `pixelBackprojFn`. -/
theorem coeFn_pixelBackprojCLM {a b : ℝ} (G : LimitedAngleGrid a b) (g : LimitedSinogramL2 a b) :
    pixelBackprojCLM G g =ᵐ[volume.restrict radonSpatialDomain] pixelBackprojFn G g := by
  rw [pixelBackprojCLM_def, pixelBackprojFn_def]; exact coeFn_convBackprojCLM G _ g

/-- Expansion of `sparseConvRadonCLM G ω f` in `sparseSinogramBasisL2`. -/
theorem sparseConvRadonCLM_apply_eq_sum {F : SparseAngleSet} (G : SparseAngleGrid F)
    (ω : ℝ → ℝ → ℝ) (f : ImageL2) :
    sparseConvRadonCLM G ω f =
      ∑ q : Fin F.nphi, ∑ p : Fin G.ns,
        (∑ i : Fin G.nx, ∑ j : Fin G.nx,
          ω (F.phi q) (⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ -
              G.toSinogramGrid.detectorCenter p) *
            ∫ x in pixelSquare G.nx i j, Set.indicator radonSpatialDomain f x) •
          sparseSinogramBasisL2 G q p := by
  rw [sparseConvRadonCLM_def]
  simp only [sum_apply, smul_apply,
    InnerProductSpace.rankOne_apply, inner_pixelBasisL2_eq G.nx_pos, smul_smul, Finset.sum_smul]

/-- Almost-everywhere evaluation of `sparseConvRadonCLM` as `sparseConvRadonFn`. -/
theorem coeFn_sparseConvRadonCLM {F : SparseAngleSet} (G : SparseAngleGrid F) (ω : ℝ → ℝ → ℝ)
    (f : ImageL2) :
    sparseConvRadonCLM G ω f =ᵐ[sparseSinogramMeasure F] sparseConvRadonFn G ω f := by
  rw [sparseConvRadonCLM_apply_eq_sum]
  set c : Fin F.nphi → Fin G.ns → ℝ := fun q p ↦ ∑ i : Fin G.nx, ∑ j : Fin G.nx,
    ω (F.phi q) (⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ -
        G.toSinogramGrid.detectorCenter p) *
      ∫ x in pixelSquare G.nx i j, Set.indicator radonSpatialDomain f x
  have h1 := coeFn_finset_sum_lp Finset.univ
    (fun q : Fin F.nphi ↦ ∑ p : Fin G.ns, c q p • sparseSinogramBasisL2 G q p)
  have h2 : ∀ q : Fin F.nphi,
      (∑ p : Fin G.ns, c q p • sparseSinogramBasisL2 G q p : SparseSinogramL2 F)
        =ᵐ[sparseSinogramMeasure F]
        fun ps ↦ ∑ p : Fin G.ns, sparseSinogramBasis G q p ps * c q p := fun q ↦ by
    filter_upwards [coeFn_finset_sum_lp Finset.univ (fun p : Fin G.ns ↦
      c q p • sparseSinogramBasisL2 G q p),
      ae_all_iff.mpr fun p : Fin G.ns ↦ Lp.coeFn_smul (c q p) (sparseSinogramBasisL2 G q p),
      ae_all_iff.mpr fun p : Fin G.ns ↦ coeFn_sparseSinogramBasisL2 G q p] with ps hsum hsmul hb
    rw [hsum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [hsmul p, Pi.smul_apply, smul_eq_mul, hb p, mul_comm]
  filter_upwards [h1, ae_all_iff.mpr h2] with ps hsum1 hsum2
  rw [hsum1, sparseConvRadonFn_apply]
  exact Finset.sum_congr rfl fun q _ ↦ hsum2 q

/-- Almost-everywhere evaluation of `sparseRayRadonCLM` as `sparseRayRadonFn`. -/
theorem coeFn_sparseRayRadonCLM {F : SparseAngleSet} (G : SparseAngleGrid F) (f : ImageL2) :
    sparseRayRadonCLM G f =ᵐ[sparseSinogramMeasure F] sparseRayRadonFn G f := by
  rw [sparseRayRadonCLM_def, sparseRayRadonFn_def]; exact coeFn_sparseConvRadonCLM G _ f

/-- Almost-everywhere evaluation of `sparsePixelRadonCLM` as `sparsePixelRadonFn`. -/
theorem coeFn_sparsePixelRadonCLM {F : SparseAngleSet} (G : SparseAngleGrid F) (f : ImageL2) :
    sparsePixelRadonCLM G f =ᵐ[sparseSinogramMeasure F] sparsePixelRadonFn G f := by
  rw [sparsePixelRadonCLM_def, sparsePixelRadonFn_def]; exact coeFn_sparseConvRadonCLM G _ f

/-- Expansion of `sparseConvBackprojCLM G ω g` in `pixelBasisL2`. -/
theorem sparseConvBackprojCLM_apply_eq_sum {F : SparseAngleSet} (G : SparseAngleGrid F)
    (ω : ℝ → ℝ → ℝ) (g : SparseSinogramL2 F) :
    sparseConvBackprojCLM G ω g =
      ∑ i : Fin G.nx, ∑ j : Fin G.nx,
        (∑ q : Fin F.nphi, ∑ p : Fin G.ns,
          ω (F.phi q) (⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ -
              G.toSinogramGrid.detectorCenter p) *
            (F.angleCellLength q *
              ∫ s in G.toSinogramGrid.detectorCell p ∩ Set.Ioo (-1) 1, g (F.phi q, s))) •
          pixelBasisL2 G.nx i j := by
  rw [sparseConvBackprojCLM_def]
  simp only [sum_apply, smul_apply,
    InnerProductSpace.rankOne_apply, inner_sparseSinogramBasisL2_eq G, smul_smul, Finset.sum_smul]

/-- Almost-everywhere evaluation of `sparseConvBackprojCLM` as `sparseConvBackprojFn`. -/
theorem coeFn_sparseConvBackprojCLM {F : SparseAngleSet} (G : SparseAngleGrid F) (ω : ℝ → ℝ → ℝ)
    (g : SparseSinogramL2 F) :
    sparseConvBackprojCLM G ω g =ᵐ[volume.restrict radonSpatialDomain]
      sparseConvBackprojFn G ω g := by
  rw [sparseConvBackprojCLM_apply_eq_sum]
  set d : Fin G.nx → Fin G.nx → ℝ := fun i j ↦ ∑ q : Fin F.nphi, ∑ p : Fin G.ns,
    ω (F.phi q) (⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ -
        G.toSinogramGrid.detectorCenter p) *
      (F.angleCellLength q *
        ∫ s in G.toSinogramGrid.detectorCell p ∩ Set.Ioo (-1) 1, g (F.phi q, s))
  have h1 := coeFn_finset_sum_lp Finset.univ
    (fun i : Fin G.nx ↦ ∑ j : Fin G.nx, d i j • pixelBasisL2 G.nx i j)
  have h2 : ∀ i : Fin G.nx,
      (∑ j : Fin G.nx, d i j • pixelBasisL2 G.nx i j : ImageL2)
        =ᵐ[volume.restrict radonSpatialDomain]
        fun x ↦ ∑ j : Fin G.nx, pixelBasis G.nx i j x * d i j := fun i ↦ by
    filter_upwards [coeFn_finset_sum_lp Finset.univ (fun j : Fin G.nx ↦
      d i j • pixelBasisL2 G.nx i j),
      ae_all_iff.mpr fun j : Fin G.nx ↦ Lp.coeFn_smul (d i j) (pixelBasisL2 G.nx i j),
      ae_all_iff.mpr fun j : Fin G.nx ↦ coeFn_pixelBasisL2 G.nx i j] with x hsum hsmul hb
    rw [hsum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hsmul j, Pi.smul_apply, smul_eq_mul, hb j, mul_comm]
  filter_upwards [h1, ae_all_iff.mpr h2] with x hsum1 hsum2
  rw [hsum1, sparseConvBackprojFn_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hsum2 i

/-- Almost-everywhere evaluation of `sparseRayBackprojCLM` as `sparseRayBackprojFn`. -/
theorem coeFn_sparseRayBackprojCLM {F : SparseAngleSet} (G : SparseAngleGrid F)
    (g : SparseSinogramL2 F) :
    sparseRayBackprojCLM G g =ᵐ[volume.restrict radonSpatialDomain] sparseRayBackprojFn G g := by
  rw [sparseRayBackprojCLM_def, sparseRayBackprojFn_def]; exact coeFn_sparseConvBackprojCLM G _ g

/-- Almost-everywhere evaluation of `sparsePixelBackprojCLM` as `sparsePixelBackprojFn`. -/
theorem coeFn_sparsePixelBackprojCLM {F : SparseAngleSet} (G : SparseAngleGrid F)
    (g : SparseSinogramL2 F) :
    sparsePixelBackprojCLM G g =ᵐ[volume.restrict radonSpatialDomain]
      sparsePixelBackprojFn G g := by
  rw [sparsePixelBackprojCLM_def, sparsePixelBackprojFn_def]
  exact coeFn_sparseConvBackprojCLM G _ g

end BasisEmbeddingsAndCLM

section AdjointnessAndFiniteRank

/-- The range of `convRadonCLM G ω` is finite-dimensional. -/
theorem finiteDimensional_range_convRadonCLM {a b : ℝ} (G : LimitedAngleGrid a b)
    (ω : ℝ → ℝ → ℝ) :
    FiniteDimensional ℝ (LinearMap.range (convRadonCLM G ω :
      ImageL2 →ₗ[ℝ] LimitedSinogramL2 a b)) := by
  let S : Set (LimitedSinogramL2 a b) :=
    Set.range (fun qp : Fin G.nphi × Fin G.ns ↦ sinogramBasisL2 G qp.1 qp.2)
  have hfin : FiniteDimensional ℝ (Submodule.span ℝ S) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range _)
  have hle : LinearMap.range (convRadonCLM G ω : ImageL2 →ₗ[ℝ] LimitedSinogramL2 a b) ≤
      Submodule.span ℝ S := by
    rintro _ ⟨f, rfl⟩
    change convRadonCLM G ω f ∈ Submodule.span ℝ S
    rw [convRadonCLM_apply_eq_sum]
    refine Submodule.sum_mem _ fun q _ ↦ Submodule.sum_mem _ fun p _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(q, p), rfl⟩)
  exact Submodule.finiteDimensional_of_le hle

/-- The range of `convBackprojCLM G ω` is finite-dimensional. -/
theorem finiteDimensional_range_convBackprojCLM {a b : ℝ} (G : LimitedAngleGrid a b)
    (ω : ℝ → ℝ → ℝ) :
    FiniteDimensional ℝ (LinearMap.range (convBackprojCLM G ω :
      LimitedSinogramL2 a b →ₗ[ℝ] ImageL2)) := by
  let S : Set ImageL2 :=
    Set.range (fun ij : Fin G.nx × Fin G.nx ↦ pixelBasisL2 G.nx ij.1 ij.2)
  have hfin : FiniteDimensional ℝ (Submodule.span ℝ S) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range _)
  have hle : LinearMap.range (convBackprojCLM G ω : LimitedSinogramL2 a b →ₗ[ℝ] ImageL2) ≤
      Submodule.span ℝ S := by
    rintro _ ⟨g, rfl⟩
    change convBackprojCLM G ω g ∈ Submodule.span ℝ S
    rw [convBackprojCLM_apply_eq_sum]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  exact Submodule.finiteDimensional_of_le hle

private lemma sum4_swap {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (F : α → β → γ → δ → M) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, F a b c d) =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, F a b c d := by
  have h1 : ∀ a : α, (∑ b : β, ∑ c : γ, ∑ d : δ, F a b c d) =
      ∑ c : γ, ∑ b : β, ∑ d : δ, F a b c d := fun _ ↦ Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h2 : ∀ a : α, (∑ b : β, ∑ d : δ, F a b c d) =
      ∑ d : δ, ∑ b : β, F a b c d := fun _ ↦ Finset.sum_comm
  simp_rw [h2]
  exact Finset.sum_comm

/-- Hilbert-space adjointness $(\mathcal{R}_\delta^\omega)^\dagger = \mathcal{R}_\delta^{\omega*}$.
-/
theorem adjoint_convRadonCLM {a b : ℝ} (G : LimitedAngleGrid a b) (ω : ℝ → ℝ → ℝ) :
    ContinuousLinearMap.adjoint (convRadonCLM G ω) = convBackprojCLM G ω := by
  rw [convRadonCLM_def, convBackprojCLM_def]
  simp only [map_sum, map_smulₛₗ, RCLike.conj_to_real, InnerProductSpace.adjoint_rankOne]
  exact sum4_swap _

/-- Inner product duality $\langle \mathcal{R}_\delta^\omega f, g \rangle =
\langle f, \mathcal{R}_\delta^{\omega*} g \rangle$. -/
theorem inner_convRadonCLM_eq {a b : ℝ} (G : LimitedAngleGrid a b) (ω : ℝ → ℝ → ℝ)
    (f : ImageL2) (g : LimitedSinogramL2 a b) :
    ⟪convRadonCLM G ω f, g⟫_ℝ = ⟪f, convBackprojCLM G ω g⟫_ℝ := by
  rw [← adjoint_convRadonCLM G ω, ContinuousLinearMap.adjoint_inner_right]

/-- Operator norm equality $\|\mathcal{R}_\delta^{\omega*}\| = \|\mathcal{R}_\delta^\omega\|$. -/
theorem norm_convBackprojCLM_eq {a b : ℝ} (G : LimitedAngleGrid a b) (ω : ℝ → ℝ → ℝ) :
    ‖convBackprojCLM G ω‖ = ‖convRadonCLM G ω‖ := by
  rw [← adjoint_convRadonCLM G ω, LinearIsometryEquiv.norm_map]

/-- Hilbert-space adjointness $(\mathcal{R}_\delta^{\mathrm{rd}})^\dagger =
\mathcal{R}_\delta^{\mathrm{rd}*}$. -/
theorem adjoint_rayRadonCLM {a b : ℝ} (G : LimitedAngleGrid a b) :
    ContinuousLinearMap.adjoint (rayRadonCLM G) = rayBackprojCLM G :=
  adjoint_convRadonCLM G _

/-- Hilbert-space adjointness $(\mathcal{R}_\delta^{\mathrm{pd}})^\dagger =
\mathcal{R}_\delta^{\mathrm{pd}*}$. -/
theorem adjoint_pixelRadonCLM {a b : ℝ} (G : LimitedAngleGrid a b) :
    ContinuousLinearMap.adjoint (pixelRadonCLM G) = pixelBackprojCLM G :=
  adjoint_convRadonCLM G _

/-- Sparse-angle Hilbert-space adjointness
$(\mathcal{R}_{\delta, \mathbb{F}}^\omega)^\dagger = \mathcal{R}_{\delta, \mathbb{F}}^{\omega*}$. -/
theorem adjoint_sparseConvRadonCLM {F : SparseAngleSet} (G : SparseAngleGrid F)
    (ω : ℝ → ℝ → ℝ) :
    ContinuousLinearMap.adjoint (sparseConvRadonCLM G ω) = sparseConvBackprojCLM G ω := by
  rw [sparseConvRadonCLM_def, sparseConvBackprojCLM_def]
  simp only [map_sum, map_smulₛₗ, RCLike.conj_to_real, InnerProductSpace.adjoint_rankOne]
  exact sum4_swap _

/-- Sparse-angle inner product duality
$\langle \mathcal{R}_{\delta, \mathbb{F}}^\omega f, g \rangle =
\langle f, \mathcal{R}_{\delta, \mathbb{F}}^{\omega*} g \rangle$. -/
theorem inner_sparseConvRadonCLM_eq {F : SparseAngleSet} (G : SparseAngleGrid F)
    (ω : ℝ → ℝ → ℝ) (f : ImageL2) (g : SparseSinogramL2 F) :
    ⟪sparseConvRadonCLM G ω f, g⟫_ℝ = ⟪f, sparseConvBackprojCLM G ω g⟫_ℝ := by
  rw [← adjoint_sparseConvRadonCLM G ω, ContinuousLinearMap.adjoint_inner_right]

/-- Operator norm equality $\|\mathcal{R}_{\delta, \mathbb{F}}^{\omega*}\| =
\|\mathcal{R}_{\delta, \mathbb{F}}^\omega\|$. -/
theorem norm_sparseConvBackprojCLM_eq {F : SparseAngleSet} (G : SparseAngleGrid F)
    (ω : ℝ → ℝ → ℝ) :
    ‖sparseConvBackprojCLM G ω‖ = ‖sparseConvRadonCLM G ω‖ := by
  rw [← adjoint_sparseConvRadonCLM G ω, LinearIsometryEquiv.norm_map]

/-- Sparse-angle ray-driven adjointness. -/
theorem adjoint_sparseRayRadonCLM {F : SparseAngleSet} (G : SparseAngleGrid F) :
    ContinuousLinearMap.adjoint (sparseRayRadonCLM G) = sparseRayBackprojCLM G :=
  adjoint_sparseConvRadonCLM G _

/-- Sparse-angle pixel-driven adjointness. -/
theorem adjoint_sparsePixelRadonCLM {F : SparseAngleSet} (G : SparseAngleGrid F) :
    ContinuousLinearMap.adjoint (sparsePixelRadonCLM G) = sparsePixelBackprojCLM G :=
  adjoint_sparseConvRadonCLM G _

end AdjointnessAndFiniteRank

section OperatorNormBounds

/-- Squared $L^2$ norm expansion of `convRadonCLM G ω f` across sinogram cells. -/
theorem norm_convRadonCLM_apply_sq {a b : ℝ} (G : LimitedAngleGrid a b) (ω : ℝ → ℝ → ℝ)
    (f : ImageL2) :
    ‖convRadonCLM G ω f‖ ^ 2 =
      ∑ q : Fin G.nphi, ∑ p : Fin G.ns,
        (G.angleCellLength q * G.deltaS) *
          (∑ i : Fin G.nx, ∑ j : Fin G.nx,
            ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) *
              ∫ x in pixelSquare G.nx i j, Set.indicator radonSpatialDomain f x) ^ 2 := by
  set c : Fin G.nphi → Fin G.ns → ℝ := fun q p ↦ ∑ i : Fin G.nx, ∑ j : Fin G.nx,
    ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) *
      ∫ x in pixelSquare G.nx i j, Set.indicator radonSpatialDomain f x
  have hae_sq : (fun ps ↦ (convRadonCLM G ω f ps) ^ 2)
      =ᵐ[volume.restrict (limitedSinogramDomain a b)]
      fun ps ↦ (convRadonFn G ω f ps) ^ 2 :=
    (coeFn_convRadonCLM G ω f).mono fun ps hps ↦ by dsimp only; rw [hps]
  rw [norm_sq_eq_integral_sq, integral_congr_ae hae_sq,
    ← setIntegral_congr_set G.iUnion_sinogramCell_ae_eq]
  let cell : Fin G.nphi × Fin G.ns → Set (ℝ × ℝ) := fun qp ↦ G.sinogramCell qp.1 qp.2
  have hU : (⋃ (q : Fin G.nphi) (p : Fin G.ns), G.sinogramCell q p) =
      ⋃ qp : Fin G.nphi × Fin G.ns, cell qp := by
    ext ps; simp [cell, Prod.exists]
  have hcell_eq : ∀ (qp : Fin G.nphi × Fin G.ns),
      ∀ ps ∈ cell qp, (convRadonFn G ω f ps) ^ 2 = (c qp.1 qp.2) ^ 2 := by
    rintro ⟨q, p⟩ ps hps
    rw [convRadonFn_apply, convRadonCubeFn_apply, Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single p]
      · rw [LimitedAngleGrid.sinogramBasis_apply, Set.indicator_of_mem hps, Pi.one_apply, one_mul]
      · intro p' _ hp'
        have hne_qp : (q, p) ≠ (q, p') := fun h ↦ hp' (Prod.ext_iff.mp h).2.symm
        have hnot : ps ∉ G.sinogramCell q p' :=
          Set.disjoint_left.mp (G.pairwise_disjoint_sinogramCell hne_qp) hps
        rw [LimitedAngleGrid.sinogramBasis_apply, Set.indicator_of_notMem hnot, zero_mul]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    · intro q' _ hq'
      refine Finset.sum_eq_zero fun p' _ ↦ ?_
      have hne_qp : (q, p) ≠ (q', p') := fun h ↦ hq' (Prod.ext_iff.mp h).1.symm
      have hnot : ps ∉ G.sinogramCell q' p' :=
        Set.disjoint_left.mp (G.pairwise_disjoint_sinogramCell hne_qp) hps
      rw [LimitedAngleGrid.sinogramBasis_apply, Set.indicator_of_notMem hnot, zero_mul]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  have hmeas_cell : ∀ qp : Fin G.nphi × Fin G.ns, MeasurableSet (cell qp) :=
    fun qp ↦ G.measurableSet_sinogramCell qp.1 qp.2
  have hdisj_cell : Pairwise (Disjoint on cell) := G.pairwise_disjoint_sinogramCell
  have hint_cell : ∀ qp : Fin G.nphi × Fin G.ns,
      IntegrableOn (fun ps ↦ (convRadonFn G ω f ps) ^ 2) (cell qp) volume :=
    fun qp ↦ IntegrableOn.congr_fun
      (integrableOn_const (hs := by
        dsimp only [cell]; rw [G.volume_sinogramCell]; exact ENNReal.ofReal_lt_top.ne))
      (fun ps hps ↦ (hcell_eq qp ps hps).symm) (hmeas_cell qp)
  rw [hU, integral_iUnion hmeas_cell hdisj_cell
    (integrableOn_iUnion_of_summable_integral_norm hint_cell (hasSum_fintype _).summable),
    tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [setIntegral_congr_fun (G.measurableSet_sinogramCell q p) (hcell_eq (q, p)),
    setIntegral_const, smul_eq_mul, Measure.real_def, G.volume_sinogramCell,
    ENNReal.toReal_ofReal (mul_nonneg (G.angleCellLength_pos q).le G.deltaS_pos.le)]

/-- Pointwise $L^2$ norm equality $\|\mathcal{R}_{\delta, \mathbb{F}}^\omega f\| =
\|\mathcal{R}_\delta^\omega f\|$ between `SparseAngleGrid F` and `G.toSinogramGrid`. -/
theorem norm_sparseConvRadonCLM_apply_eq {F : SparseAngleSet} (G : SparseAngleGrid F)
    (ω : ℝ → ℝ → ℝ) (f : ImageL2) :
    ‖sparseConvRadonCLM G ω f‖ = ‖convRadonCLM G.toSinogramGrid ω f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_convRadonCLM_apply_sq, norm_sq_eq_integral_sq]
  have hint : Integrable (fun ps ↦ (sparseConvRadonCLM G ω f ps) ^ 2) (sparseSinogramMeasure F) :=
    (memLp_two_iff_integrable_sq (Lp.memLp (sparseConvRadonCLM G ω f)).aestronglyMeasurable).mp
      (Lp.memLp (sparseConvRadonCLM G ω f))
  have hae_sq : (fun ps ↦ (sparseConvRadonCLM G ω f ps) ^ 2) =ᵐ[sparseSinogramMeasure F]
      fun ps ↦ (sparseConvRadonFn G ω f ps) ^ 2 :=
    (coeFn_sparseConvRadonCLM G ω f).mono fun ps hps ↦ by dsimp only; rw [hps]
  have hint_fn : Integrable (fun ps ↦ (sparseConvRadonFn G ω f ps) ^ 2)
      (sparseSinogramMeasure F) := hint.congr hae_sq
  rw [integral_congr_ae hae_sq, integral_sparseSinogramMeasure F hint_fn]
  simp only [smul_eq_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let G₀ := G.toSinogramGrid
  set c : Fin G₀.ns → ℝ := fun p ↦ ∑ i : Fin G.nx, ∑ j : Fin G.nx,
    ω (F.phi q) (⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ - G₀.detectorCenter p) *
      ∫ x in pixelSquare G.nx i j, Set.indicator radonSpatialDomain f x
  have hae_Ioo : (Set.Ioo (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] Set.Ico (-1 : ℝ) 1 := Ioo_ae_eq_Ico
  have hcell_val : ∀ (p : Fin G₀.ns) {s : ℝ},
      s ∈ G₀.detectorCell p ∩ Set.Ioo (-1 : ℝ) 1 →
      (sparseConvRadonFn G ω f (F.phi q, s)) ^ 2 = (c p) ^ 2 := by
    intro p s hs
    refine congrArg (· ^ 2) ?_
    rw [sparseConvRadonFn_apply]
    refine (Finset.sum_eq_single q ?_ ?_).trans ?_
    · intro q' _ hq'
      refine Finset.sum_eq_zero fun p' _ ↦ ?_
      let p₀' : Fin G₀.ns := p'
      have hnot : (F.phi q, s) ∉
          ({F.phi q'} : Set ℝ) ×ˢ (G₀.detectorCell p₀' ∩ Set.Ioo (-1) 1) :=
        fun hm ↦ hq' (F.phi_strictMono.injective hm.1.symm)
      change Set.indicator ({F.phi q'} ×ˢ (G₀.detectorCell p₀' ∩ Set.Ioo (-1) 1)) 1
        (F.phi q, s) * _ = 0
      rw [Set.indicator_of_notMem hnot, zero_mul]
    · intro hq; exact absurd (Finset.mem_univ q) hq
    · refine (Finset.sum_eq_single (p : Fin G.ns) ?_ ?_).trans ?_
      · intro p' _ hp'
        let p₀' : Fin G₀.ns := p'
        have hp_ne : p ≠ p₀' := hp'.symm
        have hnot : (F.phi q, s) ∉
            ({F.phi q} : Set ℝ) ×ˢ (G₀.detectorCell p₀' ∩ Set.Ioo (-1) 1) :=
          fun hm ↦ Set.disjoint_left.mp (G₀.pairwise_disjoint_detectorCell hp_ne) hs.1 hm.2.1
        change Set.indicator ({F.phi q} ×ˢ (G₀.detectorCell p₀' ∩ Set.Ioo (-1) 1)) 1
          (F.phi q, s) * _ = 0
        rw [Set.indicator_of_notMem hnot, zero_mul]
      · intro hp; exact absurd (Finset.mem_univ _) hp
      · have hm : (F.phi q, s) ∈
            ({F.phi q} : Set ℝ) ×ˢ (G₀.detectorCell p ∩ Set.Ioo (-1) 1) :=
          ⟨rfl, hs⟩
        change Set.indicator ({F.phi q} ×ˢ (G₀.detectorCell p ∩ Set.Ioo (-1) 1)) 1
          (F.phi q, s) * c p = c p
        rw [Set.indicator_of_mem hm, Pi.one_apply, one_mul]
  let dcell : Fin G₀.ns → Set ℝ := fun p ↦ G₀.detectorCell p ∩ Set.Ioo (-1 : ℝ) 1
  have hpart : (⋃ p : Fin G₀.ns, dcell p) = Set.Ioo (-1 : ℝ) 1 := by
    dsimp only [dcell]
    rw [← Set.iUnion_inter, G₀.iUnion_detectorCell,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ico_self]
  have hdisj : Pairwise (Disjoint on dcell) :=
    fun p₁ p₂ hne ↦ (G₀.pairwise_disjoint_detectorCell hne).mono
      Set.inter_subset_left Set.inter_subset_left
  have hmeas_p : ∀ p : Fin G₀.ns, MeasurableSet (dcell p) :=
    fun p ↦ (G₀.measurableSet_detectorCell p).inter measurableSet_Ioo
  have hint_p : ∀ p : Fin G₀.ns,
      IntegrableOn (fun s ↦ (sparseConvRadonFn G ω f (F.phi q, s)) ^ 2)
        (dcell p) volume := fun p ↦
    IntegrableOn.congr_fun
      (integrableOn_const (hs := by
        refine ((measure_mono (Set.inter_subset_left : dcell p ⊆ G₀.detectorCell p)).trans_lt ?_).ne
        rw [G₀.volume_detectorCell]; exact ENNReal.ofReal_lt_top))
      (fun s hs ↦ (hcell_val p hs).symm) (hmeas_p p)
  rw [← hpart, integral_iUnion hmeas_p hdisj
    (integrableOn_iUnion_of_summable_integral_norm hint_p (hasSum_fintype _).summable),
    tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hvol_inter : volume (dcell p) = ENNReal.ofReal G₀.deltaS := by
    have hae_inter : dcell p =ᵐ[volume] G₀.detectorCell p := by
      have hsub : G₀.detectorCell p ⊆ Set.Ico (-1 : ℝ) 1 :=
        G₀.iUnion_detectorCell ▸ Set.subset_iUnion _ p
      filter_upwards [hae_Ioo] with s hs
      dsimp only [dcell]
      rw [Set.mem_inter_iff, hs]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsub h⟩⟩
    rw [measure_congr hae_inter, G₀.volume_detectorCell]
  rw [setIntegral_congr_fun (hmeas_p p) (fun s hs ↦ hcell_val p hs), setIntegral_const,
    smul_eq_mul, Measure.real_def, hvol_inter,
    ENNReal.toReal_ofReal G₀.deltaS_pos.le,
    SparseAngleSet.angleCellLength_eq_toSinogramGrid G q, mul_assoc]
  rfl

/-- Operator norm equality $\|\mathcal{R}_{\delta, \mathbb{F}}^\omega\| =
\|\mathcal{R}_\delta^\omega\|$ (used in the proof of Corollary 3.4). -/
theorem norm_sparseConvRadonCLM_eq {F : SparseAngleSet} (G : SparseAngleGrid F)
    (ω : ℝ → ℝ → ℝ) :
    ‖sparseConvRadonCLM G ω‖ = ‖convRadonCLM G.toSinogramGrid ω‖ := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ by
      rw [norm_sparseConvRadonCLM_apply_eq]; exact ContinuousLinearMap.le_opNorm _ f)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ by
      rw [← norm_sparseConvRadonCLM_apply_eq]; exact ContinuousLinearMap.le_opNorm _ f)

/-- Schur-type operator norm bound for `convRadonCLM G ω` from nonnegative row and column weight
sums. -/
theorem norm_convRadonCLM_le_of_row_col_bounds {a b : ℝ} (G : LimitedAngleGrid a b)
    (ω : ℝ → ℝ → ℝ) {Mij Mp : ℝ} (hMij : 0 ≤ Mij) (hMp : 0 ≤ Mp)
    (hω_nn : ∀ q t, 0 ≤ ω (G.phi q) t)
    (hrow : ∀ q p, (∑ i : Fin G.nx, ∑ j : Fin G.nx,
      ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p)) ≤ Mij)
    (hcol : ∀ i j q, (∑ p : Fin G.ns,
      ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p)) ≤ Mp) :
    ‖convRadonCLM G ω‖ ≤
      Real.sqrt (G.deltaX ^ 2 * G.deltaS * (b - a) * Mij * Mp) := by
  have hhab : 0 ≤ b - a := sub_nonneg.mpr G.hab.le
  have hδs : 0 < G.deltaS := G.deltaS_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), norm_convRadonCLM_apply_sq]
  simp_rw [← liftToPlane_apply f]
  let f₀ := liftToPlane f
  have hf₀_sq : Integrable (fun x ↦ (f₀ x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (memLp_liftToPlane f).aestronglyMeasurable).mp
      (memLp_liftToPlane f)
  have hf₀_int : Integrable f₀ volume := integrable_liftToPlane f
  set I : Fin G.nx × Fin G.nx → ℝ := fun ij ↦ ∫ x in pixelSquare G.nx ij.1 ij.2, f₀ x
  set J : Fin G.nx × Fin G.nx → ℝ := fun ij ↦ ∫ x in pixelSquare G.nx ij.1 ij.2, (f₀ x) ^ 2
  have hJ_nn : ∀ ij, 0 ≤ J ij := fun ij ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hI_sq : ∀ ij : Fin G.nx × Fin G.nx, (I ij) ^ 2 ≤ G.deltaX ^ 2 * J ij := by
    intro ⟨i, j⟩
    let sqS := pixelSquare G.nx i j
    have hvol_lt : volume sqS < ⊤ := by
      rw [volume_pixelSquare G.nx_pos]; exact ENNReal.ofReal_lt_top
    have hc_ne : G.deltaX ^ 2 ≠ 0 := (sq_pos_of_pos G.deltaX_pos).ne'
    set m := I (i, j) / G.deltaX ^ 2
    have h12 : IntegrableOn (fun x ↦ (f₀ x) ^ 2 - (2 * m) * f₀ x) sqS volume :=
      hf₀_sq.integrableOn.sub (hf₀_int.integrableOn.const_mul (2 * m))
    have hnn : 0 ≤ ∫ x in sqS, (((f₀ x) ^ 2 - (2 * m) * f₀ x) + m ^ 2) :=
      integral_nonneg fun x ↦ by
        rw [show (f₀ x) ^ 2 - (2 * m) * f₀ x + m ^ 2 = (f₀ x - m) ^ 2 by ring]
        exact sq_nonneg _
    rw [integral_add h12 (integrableOn_const (hs := hvol_lt.ne)),
      integral_sub hf₀_sq.integrableOn (hf₀_int.integrableOn.const_mul (2 * m)),
      integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def,
      volume_pixelSquare G.nx_pos, ENNReal.toReal_ofReal (sq_nonneg _),
      ← LimitedAngleGrid.deltaX_def] at hnn
    have hmul := mul_nonneg (sq_nonneg G.deltaX) hnn
    have hident : G.deltaX ^ 2 * (J (i, j) - (2 * m) * I (i, j) + G.deltaX ^ 2 * m ^ 2) =
        G.deltaX ^ 2 * J (i, j) - (I (i, j)) ^ 2 := by
      have hx_ne : G.deltaX ≠ 0 := G.deltaX_pos.ne'
      dsimp only [m]; field_simp; ring
    linarith
  set W : Fin G.nphi → Fin G.ns → Fin G.nx × Fin G.nx → ℝ := fun q p ij ↦
    ω (G.phi q) (⟪pixelCenter G.nx ij.1 ij.2, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p)
  have hqp_le : ∀ q p,
      (∑ i : Fin G.nx, ∑ j : Fin G.nx, W q p (i, j) * I (i, j)) ^ 2 ≤
        Mij * G.deltaX ^ 2 * ∑ ij : Fin G.nx × Fin G.nx, W q p ij * J ij := by
    intro q p
    have hprod_sum : (∑ i : Fin G.nx, ∑ j : Fin G.nx, W q p (i, j) * I (i, j)) =
        ∑ ij : Fin G.nx × Fin G.nx, W q p ij * I ij :=
      (Fintype.sum_prod_type (fun ij : Fin G.nx × Fin G.nx ↦ W q p ij * I ij)).symm
    rw [hprod_sum]
    have hsplit : (∑ ij : Fin G.nx × Fin G.nx, W q p ij * I ij) =
        ∑ ij : Fin G.nx × Fin G.nx, Real.sqrt (W q p ij) * (Real.sqrt (W q p ij) * I ij) :=
      Finset.sum_congr rfl fun ij _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (show 0 ≤ W q p ij from hω_nn q _)]
    rw [hsplit]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans ?_
    have hs1 : (∑ ij : Fin G.nx × Fin G.nx, Real.sqrt (W q p ij) ^ 2) ≤ Mij := by
      have hsq : ∀ ij : Fin G.nx × Fin G.nx, Real.sqrt (W q p ij) ^ 2 = W q p ij :=
        fun ij ↦ Real.sq_sqrt (show 0 ≤ W q p ij from hω_nn q _)
      simp_rw [hsq]
      rw [Fintype.sum_prod_type]; exact hrow q p
    have hs2 : (∑ ij : Fin G.nx × Fin G.nx, (Real.sqrt (W q p ij) * I ij) ^ 2) ≤
        G.deltaX ^ 2 * ∑ ij : Fin G.nx × Fin G.nx, W q p ij * J ij := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ij _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (show 0 ≤ W q p ij from hω_nn q _)]
      nlinarith [hI_sq ij, hω_nn q (⟪pixelCenter G.nx ij.1 ij.2, radonDir (G.phi q)⟫_ℝ -
        G.detectorCenter p)]
    exact (mul_le_mul hs1 hs2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hMij).trans_eq (by ring)
  have hsum_J : (∑ ij : Fin G.nx × Fin G.nx, J ij) = ‖f‖ ^ 2 := by
    have hU : (⋃ ij : Fin G.nx × Fin G.nx, pixelSquare G.nx ij.1 ij.2) = radonUnitCube := by
      rw [← iUnion_pixelSquare G.nx_pos]; ext x; simp [Prod.exists]
    have hsupp : ∀ x ∉ radonUnitCube, (f₀ x) ^ 2 = 0 := fun x hx ↦ by
      have hx' : x ∉ radonSpatialDomain := fun h ↦ hx (radonSpatialDomain_subset_unitCube h)
      change (liftToPlane f x) ^ 2 = 0
      rw [liftToPlane_of_notMem f hx', zero_pow two_ne_zero]
    symm
    dsimp only [J]
    rw [← norm_liftToPlane_sq f,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, ← hU,
      integral_iUnion_ae (s := fun ij : Fin G.nx × Fin G.nx ↦ pixelSquare G.nx ij.1 ij.2)
        (fun ij ↦ (measurableSet_pixelSquare G.nx ij.1 ij.2).nullMeasurableSet)
        (fun ij₁ ij₂ hne ↦ aeDisjoint_pixelSquare G.nx_pos hne)
        (by rw [hU]; exact hf₀_sq.integrableOn),
      tsum_fintype]
  calc
    (∑ q : Fin G.nphi, ∑ p : Fin G.ns, (G.angleCellLength q * G.deltaS) *
        (∑ i : Fin G.nx, ∑ j : Fin G.nx, W q p (i, j) * I (i, j)) ^ 2)
      ≤ ∑ q : Fin G.nphi, ∑ p : Fin G.ns, (G.angleCellLength q * G.deltaS) *
          (Mij * G.deltaX ^ 2 * ∑ ij : Fin G.nx × Fin G.nx, W q p ij * J ij) :=
        Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun p _ ↦
          mul_le_mul_of_nonneg_left (hqp_le q p)
            (mul_nonneg (G.angleCellLength_pos q).le G.deltaS_pos.le)
    _ = G.deltaX ^ 2 * G.deltaS * Mij *
          ∑ ij : Fin G.nx × Fin G.nx, J ij *
            ∑ q : Fin G.nphi, G.angleCellLength q * ∑ p : Fin G.ns, W q p ij := by
        have hstep1 : ∀ q : Fin G.nphi,
            (∑ p : Fin G.ns, (G.angleCellLength q * G.deltaS) *
              (Mij * G.deltaX ^ 2 * ∑ ij : Fin G.nx × Fin G.nx, W q p ij * J ij)) =
              (G.deltaX ^ 2 * G.deltaS * Mij) *
                ∑ ij : Fin G.nx × Fin G.nx, J ij *
                  (G.angleCellLength q * ∑ p : Fin G.ns, W q p ij) := fun q ↦ by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ij _ ↦ ?_
          exact Finset.sum_congr rfl fun p _ ↦ by ring
        simp_rw [hstep1, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ij _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ G.deltaX ^ 2 * G.deltaS * Mij *
          ∑ ij : Fin G.nx × Fin G.nx, J ij * ((b - a) * Mp) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ij _ ↦
          mul_le_mul_of_nonneg_left ?_ (hJ_nn ij)) (by positivity)
        calc
          (∑ q : Fin G.nphi, G.angleCellLength q * ∑ p : Fin G.ns, W q p ij)
            ≤ ∑ q : Fin G.nphi, G.angleCellLength q * Mp :=
              Finset.sum_le_sum fun q _ ↦
                mul_le_mul_of_nonneg_left (hcol ij.1 ij.2 q) (G.angleCellLength_pos q).le
          _ = (b - a) * Mp := by rw [← Finset.sum_mul, G.sum_angleCellLength]
    _ = G.deltaX ^ 2 * G.deltaS * (b - a) * Mij * Mp * ‖f‖ ^ 2 := by
        rw [← Finset.sum_mul, hsum_J]; ring

/-- Operator norm bound for `rayRadonCLM G` on `LimitedAngleGrid a b` when
$\delta_s / \delta_x \le c$. -/
theorem norm_rayRadonCLM_le {a b : ℝ} (G : LimitedAngleGrid a b) {c : ℝ}
    (hc : G.deltaS / G.deltaX ≤ c) :
    ‖rayRadonCLM G‖ ≤ Real.sqrt (Real.sqrt 8 * (b - a) * (1 + Real.sqrt 8 * c)) := by
  have hδx : 0 < G.deltaX := G.deltaX_pos
  have hδs : 0 < G.deltaS := G.deltaS_pos
  have hc_nn : 0 ≤ c := (div_nonneg hδs.le hδx.le).trans hc
  have hhab : 0 ≤ b - a := sub_nonneg.mpr G.hab.le
  rw [rayRadonCLM_def]
  refine (norm_convRadonCLM_le_of_row_col_bounds G (rayWeight G.deltaX)
    (Mij := Real.sqrt 8 / G.deltaX ^ 2) (Mp := 1 / G.deltaS + Real.sqrt 8 / G.deltaX)
    (by positivity) (by positivity) (fun q t ↦ rayWeight_nonneg hδx (G.phi q) t)
    (sum_rayWeight_pixelCenter_le G)
    (fun i j q ↦ (sum_rayWeight_detectorCenter_mem_Icc_general G i j q).2)).trans ?_
  refine Real.sqrt_le_sqrt ?_
  have hident : G.deltaX ^ 2 * G.deltaS * (b - a) * (Real.sqrt 8 / G.deltaX ^ 2) *
      (1 / G.deltaS + Real.sqrt 8 / G.deltaX) =
      Real.sqrt 8 * (b - a) * (1 + Real.sqrt 8 * (G.deltaS / G.deltaX)) := by
    have hx_ne : G.deltaX ≠ 0 := hδx.ne'
    have hs_ne : G.deltaS ≠ 0 := hδs.ne'
    field_simp
  rw [hident]
  exact mul_le_mul_of_nonneg_left (by nlinarith [Real.sqrt_nonneg 8]) (by positivity)

/-- Operator norm bound for `rayBackprojCLM G` when $\delta_s / \delta_x \le c$. -/
theorem norm_rayBackprojCLM_le {a b : ℝ} (G : LimitedAngleGrid a b) {c : ℝ}
    (hc : G.deltaS / G.deltaX ≤ c) :
    ‖rayBackprojCLM G‖ ≤ Real.sqrt (Real.sqrt 8 * (b - a) * (1 + Real.sqrt 8 * c)) := by
  rw [rayBackprojCLM_def, norm_convBackprojCLM_eq, ← rayRadonCLM_def]
  exact norm_rayRadonCLM_le G hc

/-- Operator norm bound for `pixelRadonCLM G` on `LimitedAngleGrid a b` when
$\delta_x / \delta_s \le c$. -/
theorem norm_pixelRadonCLM_le {a b : ℝ} (G : LimitedAngleGrid a b) {c : ℝ}
    (hc : G.deltaX / G.deltaS ≤ c) :
    ‖pixelRadonCLM G‖ ≤ Real.sqrt (4 * Real.sqrt 2 * (b - a) * (c + 1)) := by
  have hδx : 0 < G.deltaX := G.deltaX_pos
  have hδs : 0 < G.deltaS := G.deltaS_pos
  have hc_nn : 0 ≤ c := (div_nonneg hδx.le hδs.le).trans hc
  have hhab : 0 ≤ b - a := sub_nonneg.mpr G.hab.le
  rw [pixelRadonCLM_def]
  refine (norm_convRadonCLM_le_of_row_col_bounds G (fun _ t ↦ pixelWeight G.deltaS t)
    (Mij := (Nat.ceil (G.deltaS / G.deltaX) : ℝ) * (4 * Real.sqrt 2 / (G.deltaX * G.deltaS)))
    (Mp := 1 / G.deltaS)
    (by positivity) (by positivity) (fun _ t ↦ pixelWeight_nonneg G.deltaS t)
    (sum_pixelWeight_pixelCenter_le G)
    (fun i j q ↦ sum_pixelWeight_detectorCenter_le_inv G _)).trans ?_
  refine Real.sqrt_le_sqrt ?_
  have hceil : (Nat.ceil (G.deltaS / G.deltaX) : ℝ) ≤ G.deltaS / G.deltaX + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hprod : (G.deltaX / G.deltaS) * (Nat.ceil (G.deltaS / G.deltaX) : ℝ) ≤ c + 1 := by
    calc
      (G.deltaX / G.deltaS) * (Nat.ceil (G.deltaS / G.deltaX) : ℝ)
        ≤ (G.deltaX / G.deltaS) * (G.deltaS / G.deltaX + 1) :=
          mul_le_mul_of_nonneg_left hceil (by positivity)
      _ = 1 + G.deltaX / G.deltaS := by
          have hx_ne : G.deltaX ≠ 0 := hδx.ne'
          have hs_ne : G.deltaS ≠ 0 := hδs.ne'
          field_simp
      _ ≤ c + 1 := by linarith
  have hident : G.deltaX ^ 2 * G.deltaS * (b - a) *
      ((Nat.ceil (G.deltaS / G.deltaX) : ℝ) * (4 * Real.sqrt 2 / (G.deltaX * G.deltaS))) *
      (1 / G.deltaS) =
      4 * Real.sqrt 2 * (b - a) *
        ((G.deltaX / G.deltaS) * (Nat.ceil (G.deltaS / G.deltaX) : ℝ)) := by
    have hx_ne : G.deltaX ≠ 0 := hδx.ne'
    have hs_ne : G.deltaS ≠ 0 := hδs.ne'
    field_simp
  rw [hident]
  exact mul_le_mul_of_nonneg_left hprod (by positivity)

/-- Operator norm bound for `pixelBackprojCLM G` when $\delta_x / \delta_s \le c$. -/
theorem norm_pixelBackprojCLM_le {a b : ℝ} (G : LimitedAngleGrid a b) {c : ℝ}
    (hc : G.deltaX / G.deltaS ≤ c) :
    ‖pixelBackprojCLM G‖ ≤ Real.sqrt (4 * Real.sqrt 2 * (b - a) * (c + 1)) := by
  rw [pixelBackprojCLM_def, norm_convBackprojCLM_eq, ← pixelRadonCLM_def]
  exact norm_pixelRadonCLM_le G hc

/-- Canonical uniform `SinogramGrid` with given spatial, angular, and detector counts. -/
@[expose]
noncomputable def uniformSinogramGrid (nx nphi ns : ℕ) (hnx : 0 < nx) (hnphi : 0 < nphi)
    (hns : 0 < ns) : SinogramGrid where
  nx := nx
  nphi := nphi
  ns := ns
  nx_pos := hnx
  nphi_pos := hnphi
  ns_pos := hns
  ha := le_rfl
  hab := Real.pi_pos
  hb := le_rfl
  phi := fun q ↦ (q.1 : ℝ) * (Real.pi / nphi)
  phi_strictMono := fun q₁ q₂ hlt ↦ mul_lt_mul_of_pos_right (by exact_mod_cast hlt)
    (div_pos Real.pi_pos (Nat.cast_pos.mpr hnphi))
  phi_mem := fun q ↦ ⟨by positivity, by
    have hq : (q.1 : ℝ) < nphi := by exact_mod_cast q.2
    have hn_pos : (0 : ℝ) < nphi := Nat.cast_pos.mpr hnphi
    exact (mul_lt_mul_of_pos_right hq (div_pos Real.pi_pos hn_pos)).trans_eq
      (mul_div_cancel₀ Real.pi hn_pos.ne')⟩

/-- Set of full-angle sinogram grids satisfying $\delta_s / \delta_x \le c$. -/
def rayBoundedGrids (c : ℝ) : Set SinogramGrid :=
  {G : SinogramGrid | G.deltaS / G.deltaX ≤ c}

/-- Definitional unfolding of `rayBoundedGrids`. -/
lemma rayBoundedGrids_def (c : ℝ) :
    rayBoundedGrids c = {G : SinogramGrid | G.deltaS / G.deltaX ≤ c} := by rfl

/-- Nonemptiness of `rayBoundedGrids c` for $0 < c$ (supremum guard for Lemma 3.8). -/
theorem nonempty_rayBoundedGrids {c : ℝ} (hc : 0 < c) : (rayBoundedGrids c).Nonempty := by
  obtain ⟨ns, hns_gt⟩ := exists_nat_gt (1 / c)
  have hns : 0 < ns := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; norm_num at hns_gt; linarith [div_pos zero_lt_one hc]
  let G := uniformSinogramGrid 1 1 ns zero_lt_one zero_lt_one hns
  refine ⟨G, ?_⟩
  change G.deltaS / G.deltaX ≤ c
  have hx : G.deltaX = 2 := by
    simp [G, uniformSinogramGrid, LimitedAngleGrid.deltaX_def, gridStep_def]
  have hs : G.deltaS = 2 / ns := by
    simp [G, uniformSinogramGrid, LimitedAngleGrid.deltaS_def, gridStep_def]
  rw [hx, hs, show 2 / (ns : ℝ) / 2 = 1 / (ns : ℝ) by ring]
  have hlt := (div_lt_iff₀ hc).mp hns_gt
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr hns)).mpr (by linarith)).le

/-- `BddAbove` guard for $\{\|\mathcal{R}_\delta^{\mathrm{rd}}\| \mid \delta_s / \delta_x \le c\}$.
-/
theorem bddAbove_norm_rayRadonCLM (c : ℝ) :
    BddAbove ((fun G : SinogramGrid ↦ ‖rayRadonCLM G‖) '' rayBoundedGrids c) := by
  refine ⟨Real.sqrt (Real.sqrt 8 * Real.pi * (1 + Real.sqrt 8 * max c 0)), ?_⟩
  rintro _ ⟨G, hG, rfl⟩
  have hle : G.deltaS / G.deltaX ≤ max c 0 := le_trans hG (le_max_left c 0)
  simpa [sub_zero] using norm_rayRadonCLM_le G hle

/-- Lemma 3.8 (`BD^rd`, Eq. (19)): supremum bound on $\|\mathcal{R}_\delta^{\mathrm{rd}}\|$ over
all grids with $\delta_s / \delta_x \le c$ ($c > 0$). -/
theorem csSup_norm_rayRadonCLM_le {c : ℝ} (hc : 0 < c) :
    sSup ((fun G : SinogramGrid ↦ ‖rayRadonCLM G‖) '' rayBoundedGrids c) ≤
      Real.sqrt (Real.sqrt 8 * Real.pi * (1 + Real.sqrt 8 * c)) := by
  refine csSup_le ((nonempty_rayBoundedGrids hc).image _) ?_
  rintro _ ⟨G, hG, rfl⟩
  simpa [sub_zero] using norm_rayRadonCLM_le G hG

/-- Lemma 3.8 (`BD^rd`, Eq. (19)): supremum bound on $\|\mathcal{R}_\delta^{\mathrm{rd}*}\|$ over
all grids with $\delta_s / \delta_x \le c$ ($c > 0$). -/
theorem csSup_norm_rayBackprojCLM_le {c : ℝ} (hc : 0 < c) :
    sSup ((fun G : SinogramGrid ↦ ‖rayBackprojCLM G‖) '' rayBoundedGrids c) ≤
      Real.sqrt (Real.sqrt 8 * Real.pi * (1 + Real.sqrt 8 * c)) := by
  have heq : (fun G : SinogramGrid ↦ ‖rayBackprojCLM G‖) =
      fun G : SinogramGrid ↦ ‖rayRadonCLM G‖ := by
    ext G; rw [rayBackprojCLM_def, norm_convBackprojCLM_eq, ← rayRadonCLM_def]
  rw [heq]; exact csSup_norm_rayRadonCLM_le hc

/-- Set of full-angle sinogram grids satisfying $\delta_x / \delta_s \le c$. -/
def pixelBoundedGrids (c : ℝ) : Set SinogramGrid :=
  {G : SinogramGrid | G.deltaX / G.deltaS ≤ c}

/-- Definitional unfolding of `pixelBoundedGrids`. -/
lemma pixelBoundedGrids_def (c : ℝ) :
    pixelBoundedGrids c = {G : SinogramGrid | G.deltaX / G.deltaS ≤ c} := by rfl

/-- Nonemptiness of `pixelBoundedGrids c` for $0 < c$ (supremum guard for Lemma 3.8). -/
theorem nonempty_pixelBoundedGrids {c : ℝ} (hc : 0 < c) : (pixelBoundedGrids c).Nonempty := by
  obtain ⟨nx, hnx_gt⟩ := exists_nat_gt (1 / c)
  have hnx : 0 < nx := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; norm_num at hnx_gt; linarith [div_pos zero_lt_one hc]
  let G := uniformSinogramGrid nx 1 1 hnx zero_lt_one zero_lt_one
  refine ⟨G, ?_⟩
  change G.deltaX / G.deltaS ≤ c
  have hx : G.deltaX = 2 / nx := by
    simp [G, uniformSinogramGrid, LimitedAngleGrid.deltaX_def, gridStep_def]
  have hs : G.deltaS = 2 := by
    simp [G, uniformSinogramGrid, LimitedAngleGrid.deltaS_def, gridStep_def]
  rw [hx, hs, show 2 / (nx : ℝ) / 2 = 1 / (nx : ℝ) by ring]
  have hlt := (div_lt_iff₀ hc).mp hnx_gt
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr hnx)).mpr (by linarith)).le

/-- `BddAbove` guard for
$\{\|\mathcal{R}_\delta^{\mathrm{pd}}\| \mid \delta_x / \delta_s \le c\}$. -/
theorem bddAbove_norm_pixelRadonCLM (c : ℝ) :
    BddAbove ((fun G : SinogramGrid ↦ ‖pixelRadonCLM G‖) '' pixelBoundedGrids c) := by
  refine ⟨Real.sqrt (4 * Real.sqrt 2 * Real.pi * (max c 0 + 1)), ?_⟩
  rintro _ ⟨G, hG, rfl⟩
  have hle : G.deltaX / G.deltaS ≤ max c 0 := le_trans hG (le_max_left c 0)
  simpa [sub_zero] using norm_pixelRadonCLM_le G hle

/-- Lemma 3.8 (`BD^pd`, Eq. (20)): supremum bound on $\|\mathcal{R}_\delta^{\mathrm{pd}}\|$ over
all grids with $\delta_x / \delta_s \le c$ ($c > 0$). -/
theorem csSup_norm_pixelRadonCLM_le {c : ℝ} (hc : 0 < c) :
    sSup ((fun G : SinogramGrid ↦ ‖pixelRadonCLM G‖) '' pixelBoundedGrids c) ≤
      Real.sqrt (4 * Real.sqrt 2 * Real.pi * (c + 1)) := by
  refine csSup_le ((nonempty_pixelBoundedGrids hc).image _) ?_
  rintro _ ⟨G, hG, rfl⟩
  simpa [sub_zero] using norm_pixelRadonCLM_le G hG

/-- Lemma 3.8 (`BD^pd`, Eq. (20)): supremum bound on $\|\mathcal{R}_\delta^{\mathrm{pd}*}\|$ over
all grids with $\delta_x / \delta_s \le c$ ($c > 0$). -/
theorem csSup_norm_pixelBackprojCLM_le {c : ℝ} (hc : 0 < c) :
    sSup ((fun G : SinogramGrid ↦ ‖pixelBackprojCLM G‖) '' pixelBoundedGrids c) ≤
      Real.sqrt (4 * Real.sqrt 2 * Real.pi * (c + 1)) := by
  have heq : (fun G : SinogramGrid ↦ ‖pixelBackprojCLM G‖) =
      fun G : SinogramGrid ↦ ‖pixelRadonCLM G‖ := by
    ext G; rw [pixelBackprojCLM_def, norm_convBackprojCLM_eq, ← pixelRadonCLM_def]
  rw [heq]; exact csSup_norm_pixelRadonCLM_le hc

end OperatorNormBounds

end Papers.arxiv_2503_03069
