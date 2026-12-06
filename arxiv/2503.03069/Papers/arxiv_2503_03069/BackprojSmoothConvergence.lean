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

public import Papers.arxiv_2503_03069.ForwardSmoothConvergence

/-!
# Quantitative Smooth-Input Approximation Bounds for Backprojection Discretizations

This module proves quantitative pointwise and $L^2(\Omega)$ approximation estimates for the
ray-driven and pixel-driven backprojection discretizations on smooth compactly supported sinograms
in limited-angle, full-angle, and sparse-angle geometries under standard Lean axioms.

## Main declarations

- **Almost-everywhere pullback and interior pixel helpers**:
  `sparseSinogram_slice_ae_eq`, `limitedBackprojectionFn_congr_ae`,
  `ae_exists_mem_interior_pixelSquare`,
  `convBackprojFn_eq_on_interior_pixelSquare`,
  `sparseConvBackprojFn_eq_on_interior_pixelSquare`.
- **Limited/full-angle smooth backprojection bounds**:
  `norm_limitedBackprojectionCLM_sub_rayBackprojCLM_le`,
  `norm_limitedBackprojectionCLM_sub_pixelBackprojCLM_le`.
- **Sparse-angle smooth backprojection bounds**:
  `norm_sparseBackprojectionCLM_sub_sparseRayBackprojCLM_le`,
  `norm_sparseBackprojectionCLM_sub_sparsePixelBackprojCLM_le`.

## Source correspondence

From `balanced_resolutions.tex`:
- Proof of Theorem 3.1 (`conv^rd*`, `conv^pd*`):
  `\label{equ_proof_thm_backprojection_pixel_driven_split}`,
  `\label{equ_proof_thm_backprojection_pixel_driven_part_1}`,
  `\label{equ_proof_thm_backprojection_pixel_driven_part_2}` (Eqs. (22)--(26)).
- Proof of Corollary 3.4 (`thm_convergence_sparse_angle`): fixed sparse angle backprojection
  estimates without $\delta_\phi \to 0$.
-/

public section

namespace Papers.arxiv_2503_03069

open MeasureTheory InnerProductSpace Real Function
open scoped ENNReal NNReal

section PullbackCongruenceAndInteriorHelpers

private lemma sparseSinogram_ae_iff (F : SparseAngleSet) {p : ℝ × ℝ → Prop}
    (hp : MeasurableSet {x | p x}) :
    (∀ᵐ x ∂(sparseSinogramMeasure F), p x) ↔
      ∀ q : Fin F.nphi, ∀ᵐ s ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), p (F.phi q, s) := by
  have hc : Measurable ({x : ℝ × ℝ | p x}ᶜ.indicator (1 : ℝ × ℝ → ℝ≥0∞)) :=
    measurable_const.indicator hp.compl
  rw [ae_iff, show {x : ℝ × ℝ | ¬ p x} = {x | p x}ᶜ from rfl,
    ← lintegral_indicator_one hp.compl, lintegral_sparseSinogramMeasure F _ hc,
    Finset.sum_eq_zero_iff]
  refine ⟨fun h q ↦ ?_, fun h q _ ↦ ?_⟩
  · have h0 := (mul_eq_zero.mp (h q (Finset.mem_univ q))).resolve_left
      (ENNReal.ofReal_pos.mpr (F.angleCellLength_pos q)).ne'
    filter_upwards [(lintegral_eq_zero_iff (hc.comp (measurable_const.prodMk measurable_id))).mp h0]
      with s hs
    by_contra hn
    have hmem : (F.phi q, s) ∈ {x : ℝ × ℝ | p x}ᶜ := hn
    simp [Set.indicator_of_mem hmem] at hs
  · suffices ∫⁻ s in Set.Ioo (-1 : ℝ) 1, ({x : ℝ × ℝ | p x}ᶜ.indicator 1) (F.phi q, s) = 0 by
      rw [this, mul_zero]
    refine (lintegral_eq_zero_iff (hc.comp (measurable_const.prodMk measurable_id))).mpr ?_
    filter_upwards [h q] with s hs
    simp [Set.indicator_of_notMem (show (F.phi q, s) ∉ {x : ℝ × ℝ | p x}ᶜ from fun hc' ↦ hc' hs)]

/-- Almost-everywhere agreement under `sparseSinogramMeasure F` implies slicewise a.e. agreement on
$(-1, 1)$ at every sparse angle $\phi_q$. -/
theorem sparseSinogram_slice_ae_eq {F : SparseAngleSet} {h₁ h₂ : ℝ × ℝ → ℝ}
    (hh : h₁ =ᵐ[sparseSinogramMeasure F] h₂) (q : Fin F.nphi) :
    (fun s ↦ h₁ (F.phi q, s)) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun s ↦ h₂ (F.phi q, s) := by
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hh
  have hN_ae : ∀ᵐ x ∂(sparseSinogramMeasure F), x ∉ N := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hN_zero
  filter_upwards [((sparseSinogram_ae_iff F hN_meas.compl).mp hN_ae) q] with _ hs
  by_contra hne; exact hs (hN_sub hne)

private lemma setLIntegral_radonSpatialDomain_comp_inner_le {F : ℝ × ℝ → ℝ≥0∞}
    (hF : Measurable F) (φ : ℝ) :
    (∫⁻ x in radonSpatialDomain, F (φ, ⟪x, radonDir φ⟫_ℝ)) ≤
      2 * ∫⁻ s in Set.Ioo (-1 : ℝ) 1, F (φ, s) := by
  have hframe_apply : ∀ p : ℝ × ℝ,
      planarFrameEquiv (unitCircleMap φ) p = p.1 • radonDir φ + p.2 • radonPerp φ := fun p ↦ by
    rw [radonDir_def, radonPerp_def, radonDir_def]; rfl
  have hframe_inner : ∀ p : ℝ × ℝ,
      ⟪planarFrameEquiv (unitCircleMap φ) p, radonDir φ⟫_ℝ = p.1 := fun p ↦ by
    rw [hframe_apply, inner_add_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_radonDir,
      one_pow, mul_one, inner_radonPerp_radonDir, mul_zero, add_zero]
  rw [← lintegral_indicator measurableSet_radonSpatialDomain,
    ← (measurePreserving_planarFrameEquiv (unitCircleMap φ)).lintegral_comp_emb
      (planarFrameEquiv (unitCircleMap φ)).measurableEmbedding
      (radonSpatialDomain.indicator fun x ↦ F (φ, ⟪x, radonDir φ⟫_ℝ))]
  refine (lintegral_mono fun p : ℝ × ℝ ↦ show _ ≤
      (Set.Ioo (-1 : ℝ) 1).indicator (fun s ↦ F (φ, s)) p.1 *
        (Set.Ioo (-1 : ℝ) 1).indicator 1 p.2 from ?_).trans_eq ?_
  · by_cases hp : planarFrameEquiv (unitCircleMap φ) p ∈ radonSpatialDomain
    · have hp' := hp
      rw [hframe_apply, mem_radonSpatialDomain_iff, ← sq_lt_one_iff₀ (norm_nonneg _),
        ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right] at hp'
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, norm_radonDir, norm_radonPerp, inner_radonDir_radonPerp,
        inner_radonPerp_radonDir] at hp'
      have hs : p.1 ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp
        ((sq_lt_one_iff₀ (abs_nonneg p.1)).mp (by rw [sq_abs]; nlinarith [sq_nonneg p.2]))
      have ht : p.2 ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp
        ((sq_lt_one_iff₀ (abs_nonneg p.2)).mp (by rw [sq_abs]; nlinarith [sq_nonneg p.1]))
      rw [Set.indicator_of_mem hp, hframe_inner, Set.indicator_of_mem hs,
        Set.indicator_of_mem ht, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hp]; exact zero_le
  · have hf1 : Measurable ((Set.Ioo (-1 : ℝ) 1).indicator (fun s : ℝ ↦ F (φ, s))) :=
      (hF.comp (measurable_const.prodMk measurable_id)).indicator measurableSet_Ioo
    have hf2 : Measurable ((Set.Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞)) :=
      measurable_const.indicator measurableSet_Ioo
    rw [lintegral_prod_mul hf1.aemeasurable hf2.aemeasurable,
      lintegral_indicator measurableSet_Ioo, lintegral_indicator_one measurableSet_Ioo,
      Real.volume_Ioo, mul_comm]; norm_num

private lemma quasiMeasurePreserving_bpMap (a b : ℝ) :
    QuasiMeasurePreserving (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (q.2, ⟪q.1, radonDir q.2⟫_ℝ))
      ((volume.restrict radonSpatialDomain).prod (volume.restrict (Set.Ico a b))) volume := by
  have hcont_dir : Continuous radonDir := by
    rw [show radonDir = fun φ ↦ (unitCircleMap φ).1 from funext radonDir_def]
    exact continuous_subtype_val.comp continuous_unitCircleMap
  have hmap : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (q.2, ⟪q.1, radonDir q.2⟫_ℝ)) :=
    measurable_snd.prodMk ((continuous_fst.inner (hcont_dir.comp continuous_snd)).measurable)
  refine ⟨hmap.aemeasurable, Measure.AbsolutelyContinuous.mk fun N hN hN0 ↦ ?_⟩
  let indN : ℝ × ℝ → ℝ≥0∞ := N.indicator 1
  have hindN : Measurable indN := measurable_const.indicator hN
  have hcomp_meas : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      indN (q.2, ⟪q.1, radonDir q.2⟫_ℝ)) := hindN.comp hmap
  rw [Measure.map_apply hmap hN, ← lintegral_indicator_one (hmap hN),
    show ((fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (q.2, ⟪q.1, radonDir q.2⟫_ℝ)) ⁻¹' N).indicator
      (1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ≥0∞) =
      fun q ↦ indN (q.2, ⟪q.1, radonDir q.2⟫_ℝ)
      from funext fun q ↦ by by_cases hq : (q.2, ⟪q.1, radonDir q.2⟫_ℝ) ∈ N <;> simp [indN, hq],
    lintegral_prod_symm _ hcomp_meas.aemeasurable]
  refine le_antisymm ((setLIntegral_le_lintegral _ _).trans <| (lintegral_mono fun φ ↦
    (setLIntegral_radonSpatialDomain_comp_inner_le hindN φ).trans
      (mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le)).trans_eq ?_)
    zero_le
  rw [lintegral_const_mul _ hindN.lintegral_prod_right',
    ← lintegral_prod _ hindN.aemeasurable, ← Measure.volume_eq_prod,
    lintegral_indicator_one hN, hN0, mul_zero]

private lemma quasiMeasurePreserving_inner_radonDir (φ : ℝ) :
    QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, radonDir φ⟫_ℝ)
      (volume.restrict radonSpatialDomain) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, radonDir φ⟫_ℝ) :=
    (continuous_id.inner continuous_const).measurable
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun N hN hN0 ↦ ?_⟩
  rw [Measure.map_apply hm hN, Measure.restrict_apply (hm hN), Set.inter_comm]
  refine measure_mono_null
    (t := radonSpatialDomain ∩ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, radonDir φ⟫_ℝ) ⁻¹'
      (Set.Ioo (-1 : ℝ) 1 ∩ N))
    (fun x ⟨hx1, hx2⟩ ↦ ⟨hx1, ?_, hx2⟩) ?_
  · rw [mem_radonSpatialDomain_iff] at hx1
    exact abs_lt.mp ((abs_real_inner_le_norm x (radonDir φ)).trans_lt (by simpa using hx1))
  · let ind1 : ℝ → ℝ≥0∞ := (Set.Ioo (-1 : ℝ) 1 ∩ N).indicator 1
    have hind1 : Measurable ind1 := measurable_const.indicator (measurableSet_Ioo.inter hN)
    let indN : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ind1 p.2
    rw [Set.inter_comm, ← Measure.restrict_apply (hm (measurableSet_Ioo.inter hN)),
      ← lintegral_indicator_one (hm (measurableSet_Ioo.inter hN)),
      show ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, radonDir φ⟫_ℝ) ⁻¹'
        (Set.Ioo (-1 : ℝ) 1 ∩ N)).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) =
        fun x ↦ indN (φ, ⟪x, radonDir φ⟫_ℝ) from
        funext fun x ↦ by
          by_cases hx : ⟪x, radonDir φ⟫_ℝ ∈ Set.Ioo (-1 : ℝ) 1 ∩ N
          · have hx' : x ∈ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, radonDir φ⟫_ℝ) ⁻¹'
                (Set.Ioo (-1 : ℝ) 1 ∩ N) := hx
            rw [Set.indicator_of_mem hx', Pi.one_apply]
            dsimp only [indN, ind1]; rw [Set.indicator_of_mem hx, Pi.one_apply]
          · have hx' : x ∉ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, radonDir φ⟫_ℝ) ⁻¹'
                (Set.Ioo (-1 : ℝ) 1 ∩ N) := hx
            rw [Set.indicator_of_notMem hx']
            dsimp only [indN, ind1]; rw [Set.indicator_of_notMem hx]]
    refine le_antisymm ((setLIntegral_radonSpatialDomain_comp_inner_le
      (hind1.comp measurable_snd) φ).trans ?_) zero_le
    dsimp only [Function.comp_apply, ind1]
    rw [lintegral_indicator_one (measurableSet_Ioo.inter hN)]
    have hnull : (volume.restrict (Set.Ioo (-1 : ℝ) 1)) (Set.Ioo (-1 : ℝ) 1 ∩ N) = 0 :=
      measure_mono_null Set.inter_subset_right hN0
    rw [hnull, mul_zero]

/-- Almost-everywhere congruence of `limitedBackprojectionFn a b` on `radonSpatialDomain`. -/
theorem limitedBackprojectionFn_congr_ae (a b : ℝ) {h₁ h₂ : ℝ × ℝ → ℝ}
    (hh : h₁ =ᵐ[volume] h₂) :
    limitedBackprojectionFn a b h₁ =ᵐ[volume.restrict radonSpatialDomain]
      limitedBackprojectionFn a b h₂ := by
  have hp : ∀ᵐ q : EuclideanSpace ℝ (Fin 2) × ℝ ∂(volume.restrict radonSpatialDomain).prod
      (volume.restrict (Set.Ico a b)),
      h₁ (q.2, ⟪q.1, radonDir q.2⟫_ℝ) = h₂ (q.2, ⟪q.1, radonDir q.2⟫_ℝ) :=
    (quasiMeasurePreserving_bpMap a b).ae_eq_comp hh
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with _ hx
  rw [limitedBackprojectionFn_apply, limitedBackprojectionFn_apply]
  exact integral_congr_ae hx

/-- Almost every point of `radonSpatialDomain` belongs to the topological interior of some pixel
square $X_{ij}$. -/
theorem ae_exists_mem_interior_pixelSquare {nx : ℕ} (hnx : 0 < nx) :
    ∀ᵐ x ∂(volume.restrict radonSpatialDomain),
      x ∈ radonSpatialDomain ∧ ∃ i j : Fin nx, x ∈ interior (pixelSquare nx i j) := by
  have hnull_fr : volume (⋃ (i : Fin nx) (j : Fin nx), frontier (pixelSquare nx i j)) = 0 :=
    measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ volume_frontier_pixelSquare hnx i j
  have hae_not_fr : ∀ᵐ x ∂volume,
      x ∉ ⋃ (i : Fin nx) (j : Fin nx), frontier (pixelSquare nx i j) := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hnull_fr
  filter_upwards [ae_restrict_mem measurableSet_radonSpatialDomain,
    ae_restrict_of_ae hae_not_fr] with x hx_dom hx_nfr
  refine ⟨hx_dom, ?_⟩
  have hx_cube : x ∈ ⋃ (i : Fin nx) (j : Fin nx), pixelSquare nx i j :=
    (iUnion_pixelSquare hnx).symm ▸ radonSpatialDomain_subset_unitCube hx_dom
  rcases Set.mem_iUnion.mp hx_cube with ⟨i, hx_j⟩
  rcases Set.mem_iUnion.mp hx_j with ⟨j, hx_sq⟩
  refine ⟨i, j, ?_⟩
  by_contra hni
  have hfr : x ∈ frontier (pixelSquare nx i j) :=
    ⟨(isClosed_pixelSquare nx i j).closure_eq.symm ▸ hx_sq, hni⟩
  exact hx_nfr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hfr⟩⟩)

/-- Pointwise evaluation of `convBackprojFn G ω g` on `interior (pixelSquare G.nx i j)`. -/
theorem convBackprojFn_eq_on_interior_pixelSquare {a b : ℝ} (G : LimitedAngleGrid a b)
    (ω : ℝ → ℝ → ℝ) (g : ℝ × ℝ → ℝ) (i j : Fin G.nx) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior (pixelSquare G.nx i j)) :
    convBackprojFn G ω g x =
      ∑ q : Fin G.nphi, ∑ p : Fin G.ns,
        ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) *
          ∫ ps in G.sinogramCell q p, g ps := by
  rw [convBackprojFn_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [pixelBasis_of_mem_interior G.nx i j hx, one_mul]
    · intro j' _ hj'
      have hnot : x ∉ pixelSquare G.nx i j' := fun hm ↦ by
        rcases (mem_pixelSquare_iff G.nx i j' x).mp hm with ⟨_, h1'⟩
        rw [interior_pixelSquare, Set.mem_ofPred_eq] at hx
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj') with hlt | hgt
        · linarith [gridCenter_add_half j', gridCenter_sub_half j,
            mul_le_mul_of_nonneg_right (show (j'.1 : ℝ) + 1 ≤ j.1 by exact_mod_cast hlt)
              (gridStep_pos G.nx_pos).le,
            h1'.2, hx.2.1]
        · linarith [gridCenter_add_half j, gridCenter_sub_half j',
            mul_le_mul_of_nonneg_right (show (j.1 : ℝ) + 1 ≤ j'.1 by exact_mod_cast hgt)
              (gridStep_pos G.nx_pos).le,
            hx.2.2, h1'.1]
      rw [pixelBasis_of_notMem G.nx i j' hnot, zero_mul]
    · intro hj0; exact absurd (Finset.mem_univ j) hj0
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    have hnot : x ∉ pixelSquare G.nx i' j' := fun hm ↦ by
      rcases (mem_pixelSquare_iff G.nx i' j' x).mp hm with ⟨h0', _⟩
      rw [interior_pixelSquare, Set.mem_ofPred_eq] at hx
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi') with hlt | hgt
      · linarith [gridCenter_add_half i', gridCenter_sub_half i,
          mul_le_mul_of_nonneg_right (show (i'.1 : ℝ) + 1 ≤ i.1 by exact_mod_cast hlt)
            (gridStep_pos G.nx_pos).le,
          h0'.2, hx.1.1]
      · linarith [gridCenter_add_half i, gridCenter_sub_half i',
          mul_le_mul_of_nonneg_right (show (i.1 : ℝ) + 1 ≤ i'.1 by exact_mod_cast hgt)
            (gridStep_pos G.nx_pos).le,
          hx.1.2, h0'.1]
    rw [pixelBasis_of_notMem G.nx i' j' hnot, zero_mul]
  · intro hi0; exact absurd (Finset.mem_univ i) hi0

/-- Pointwise evaluation of `sparseConvBackprojFn G ω g` on `interior (pixelSquare G.nx i j)`. -/
theorem sparseConvBackprojFn_eq_on_interior_pixelSquare {F : SparseAngleSet}
    (G : SparseAngleGrid F) (ω : ℝ → ℝ → ℝ) (g : ℝ × ℝ → ℝ) (i j : Fin G.nx)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ interior (pixelSquare G.nx i j)) :
    sparseConvBackprojFn G ω g x =
      ∑ q : Fin F.nphi, ∑ p : Fin G.ns,
        ω (F.phi q) (⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ -
            G.toSinogramGrid.detectorCenter p) *
          (F.angleCellLength q *
            ∫ s in G.toSinogramGrid.detectorCell p ∩ Set.Ioo (-1) 1, g (F.phi q, s)) := by
  rw [sparseConvBackprojFn_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [pixelBasis_of_mem_interior G.nx i j hx, one_mul]
    · intro j' _ hj'
      have hnot : x ∉ pixelSquare G.nx i j' := fun hm ↦ by
        rcases (mem_pixelSquare_iff G.nx i j' x).mp hm with ⟨_, h1'⟩
        rw [interior_pixelSquare, Set.mem_ofPred_eq] at hx
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj') with hlt | hgt
        · linarith [gridCenter_add_half j', gridCenter_sub_half j,
            mul_le_mul_of_nonneg_right (show (j'.1 : ℝ) + 1 ≤ j.1 by exact_mod_cast hlt)
              (gridStep_pos G.nx_pos).le,
            h1'.2, hx.2.1]
        · linarith [gridCenter_add_half j, gridCenter_sub_half j',
            mul_le_mul_of_nonneg_right (show (j.1 : ℝ) + 1 ≤ j'.1 by exact_mod_cast hgt)
              (gridStep_pos G.nx_pos).le,
            hx.2.2, h1'.1]
      rw [pixelBasis_of_notMem G.nx i j' hnot, zero_mul]
    · intro hj0; exact absurd (Finset.mem_univ j) hj0
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    have hnot : x ∉ pixelSquare G.nx i' j' := fun hm ↦ by
      rcases (mem_pixelSquare_iff G.nx i' j' x).mp hm with ⟨h0', _⟩
      rw [interior_pixelSquare, Set.mem_ofPred_eq] at hx
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi') with hlt | hgt
      · linarith [gridCenter_add_half i', gridCenter_sub_half i,
          mul_le_mul_of_nonneg_right (show (i'.1 : ℝ) + 1 ≤ i.1 by exact_mod_cast hlt)
            (gridStep_pos G.nx_pos).le,
          h0'.2, hx.1.1]
      · linarith [gridCenter_add_half i, gridCenter_sub_half i',
          mul_le_mul_of_nonneg_right (show (i.1 : ℝ) + 1 ≤ i'.1 by exact_mod_cast hgt)
            (gridStep_pos G.nx_pos).le,
          hx.1.2, h0'.1]
    rw [pixelBasis_of_notMem G.nx i' j' hnot, zero_mul]
  · intro hi0; exact absurd (Finset.mem_univ i) hi0

private lemma norm_prod_sub_le_add_abs (p₁ p₂ : ℝ × ℝ) :
    ‖p₁ - p₂‖ ≤ |p₁.1 - p₂.1| + |p₁.2 - p₂.2| := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

private lemma abs_limitedBackprojectionFn_sub_convBackprojFn_le_of_kernel {a b : ℝ}
    (G : LimitedAngleGrid a b) (ω : ℝ → ℝ → ℝ)
    {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g) (hg_comp : HasCompactSupport g)
    {L M c R Fmax Epart : ℝ} (hL : 0 ≤ L) (hM_nn : 0 ≤ M) (hR : 0 ≤ R)
    (hEpart : 0 ≤ Epart)
    (hM : ∀ ps, |g ps| ≤ M)
    (hLip : ∀ ps₁ ps₂, |g ps₁ - g ps₂| ≤ L * ‖ps₁ - ps₂‖)
    (hc_supp : ∀ φ s, c ≤ |s| → g (φ, s) = 0)
    (hω_nn : ∀ q t, 0 ≤ ω (G.phi q) t)
    (hω_supp : ∀ q t, R < |t| → ω (G.phi q) t = 0)
    {i j : Fin G.nx}
    (hω_sum_le : ∀ q : Fin G.nphi,
      G.deltaS * (∑ p : Fin G.ns,
        ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p)) ≤ Fmax)
    (hω_part : ∀ q : Fin G.nphi,
      |⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ| ≤ c →
      |1 - G.deltaS * (∑ p : Fin G.ns,
        ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p))| ≤ Epart)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx_dom : x ∈ radonSpatialDomain) (hx_int : x ∈ interior (pixelSquare G.nx i j)) :
    |limitedBackprojectionFn a b g x - convBackprojFn G ω g x| ≤
      (b - a) * (L * (2 * G.deltaPhi + G.deltaX / Real.sqrt 2) + M * Epart +
        Fmax * L * (G.deltaPhi + R + G.deltaS / 2)) := by
  have hx_norm : ‖x‖ < 1 := (mem_radonSpatialDomain_iff x).mp hx_dom
  have hx_pc : ‖x - pixelCenter G.nx i j‖ ≤ G.deltaX / Real.sqrt 2 := by
    rw [LimitedAngleGrid.deltaX_def]
    exact norm_sub_pixelCenter_le G.nx_pos i j (interior_subset hx_int)
  have hg_int_2d : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_comp
  have hg_pull_cont : Continuous (fun φ : ℝ ↦ g (φ, ⟪x, radonDir φ⟫_ℝ)) :=
    hg_cont.comp (continuous_id.prodMk
      (continuous_const.inner (by
        rw [show radonDir = fun φ ↦ (unitCircleMap φ).1 from funext radonDir_def]
        exact continuous_subtype_val.comp continuous_unitCircleMap)))
  have hg_pull_int : IntegrableOn (fun φ : ℝ ↦ g (φ, ⟪x, radonDir φ⟫_ℝ))
      (Set.Ico a b) volume :=
    (hg_pull_cont.continuousOn.integrableOn_compact (isCompact_Icc (a := a) (b := b))).mono_set
      Set.Ico_subset_Icc_self
  rw [limitedBackprojectionFn_apply, ← G.iUnion_angleCell,
    integral_iUnion G.measurableSet_angleCell G.pairwise_disjoint_angleCell
      (by rw [G.iUnion_angleCell]; exact hg_pull_int),
    tsum_fintype, convBackprojFn_eq_on_interior_pixelSquare G ω g i j hx_int,
    ← Finset.sum_sub_distrib]
  let Bq := L * (2 * G.deltaPhi + G.deltaX / Real.sqrt 2) + M * Epart +
    Fmax * L * (G.deltaPhi + R + G.deltaS / 2)
  have hterm_q : ∀ q : Fin G.nphi,
      |(∫ φ in G.angleCell q, g (φ, ⟪x, radonDir φ⟫_ℝ)) -
        ∑ p : Fin G.ns,
          ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) *
            ∫ ps in G.sinogramCell q p, g ps| ≤ G.angleCellLength q * Bq := fun q ↦ by
    let dq := ⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ
    let Fq := G.deltaS * ∑ p : Fin G.ns, ω (G.phi q) (dq - G.detectorCenter p)
    have hcell_fin : volume (G.angleCell q) ≠ ⊤ := by
      rw [G.volume_angleCell]; exact ENNReal.ofReal_lt_top.ne
    have hsino_fin : ∀ p : Fin G.ns, volume (G.sinogramCell q p) ≠ ⊤ := fun p ↦ by
      rw [G.volume_sinogramCell]; exact ENNReal.ofReal_lt_top.ne
    let E1 := (∫ φ in G.angleCell q, g (φ, ⟪x, radonDir φ⟫_ℝ)) -
      G.angleCellLength q * g (G.phi q, dq)
    let E2 := (1 - Fq) * G.angleCellLength q * g (G.phi q, dq)
    let E3 := Fq * G.angleCellLength q * g (G.phi q, dq) -
      ∑ p : Fin G.ns, ω (G.phi q) (dq - G.detectorCenter p) * ∫ ps in G.sinogramCell q p, g ps
    have hsplit : (∫ φ in G.angleCell q, g (φ, ⟪x, radonDir φ⟫_ℝ)) -
        (∑ p : Fin G.ns, ω (G.phi q) (dq - G.detectorCenter p) *
          ∫ ps in G.sinogramCell q p, g ps) = E1 + E2 + E3 := by
      dsimp [E1, E2, E3]; ring
    have hE1 : |E1| ≤ G.angleCellLength q * (L * (2 * G.deltaPhi + G.deltaX / Real.sqrt 2)) := by
      have hc_eq : G.angleCellLength q * g (G.phi q, dq) =
          ∫ _φ in G.angleCell q, g (G.phi q, dq) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, G.volume_angleCell,
          ENNReal.toReal_ofReal (G.angleCellLength_pos q).le]
      dsimp only [E1]
      rw [hc_eq, ← integral_sub (hg_pull_int.mono_set (G.iUnion_angleCell ▸ Set.subset_iUnion _ q))
        (integrableOn_const (hs := hcell_fin)), ← Real.norm_eq_abs]
      have hpt1 : ∀ φ ∈ G.angleCell q,
          ‖g (φ, ⟪x, radonDir φ⟫_ℝ) - g (G.phi q, dq)‖ ≤
            L * (2 * G.deltaPhi + G.deltaX / Real.sqrt 2) := fun φ hφ ↦ by
        rw [Real.norm_eq_abs]
        have hφ_le : |φ - G.phi q| ≤ G.deltaPhi :=
          (G.abs_sub_phi_le_angleCellLength hφ).trans (G.angleCellLength_le_deltaPhi q)
        have hinner_diff : ⟪x, radonDir φ⟫_ℝ - dq =
            ⟪x, radonDir φ - radonDir (G.phi q)⟫_ℝ +
              ⟪x - pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ := by
          dsimp [dq]; rw [inner_sub_right, inner_sub_left]; ring
        have hd1 : |⟪x, radonDir φ - radonDir (G.phi q)⟫_ℝ| ≤ G.deltaPhi :=
          (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul hx_norm.le (norm_radonDir_sub_le φ (G.phi q))
              (norm_nonneg _) zero_le_one).trans (by rw [one_mul]; exact hφ_le))
        have hd2 : |⟪x - pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ| ≤
            G.deltaX / Real.sqrt 2 :=
          (abs_real_inner_le_norm _ _).trans (by rw [norm_radonDir, mul_one]; exact hx_pc)
        have hs_diff : |⟪x, radonDir φ⟫_ℝ - dq| ≤ G.deltaPhi + G.deltaX / Real.sqrt 2 := by
          rw [hinner_diff]; exact (abs_add_le _ _).trans (add_le_add hd1 hd2)
        have hp_n := (norm_prod_sub_le_add_abs (φ, ⟪x, radonDir φ⟫_ℝ) (G.phi q, dq)).trans
          (add_le_add hφ_le hs_diff)
        exact (hLip _ _).trans ((mul_le_mul_of_nonneg_left hp_n hL).trans_eq (by ring))
      refine (norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_on
          ((hg_pull_int.mono_set (G.iUnion_angleCell ▸ Set.subset_iUnion _ q)).sub
            (integrableOn_const (hs := hcell_fin))).norm
          (integrableOn_const (hs := hcell_fin)) (G.measurableSet_angleCell q) hpt1).trans_eq ?_)
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, G.volume_angleCell,
        ENNReal.toReal_ofReal (G.angleCellLength_pos q).le]
    have hE2 : |E2| ≤ G.angleCellLength q * (M * Epart) := by
      dsimp only [E2]
      by_cases hdq : |dq| ≤ c
      · rw [abs_mul, abs_mul, abs_of_pos (G.angleCellLength_pos q)]
        have h12 : |1 - Fq| * |g (G.phi q, dq)| ≤ Epart * M :=
          mul_le_mul (hω_part q hdq) (hM (G.phi q, dq)) (abs_nonneg _) hEpart
        calc
          |1 - Fq| * G.angleCellLength q * |g (G.phi q, dq)|
            = G.angleCellLength q * (|1 - Fq| * |g (G.phi q, dq)|) := by ring
          _ ≤ G.angleCellLength q * (Epart * M) :=
              mul_le_mul_of_nonneg_left h12 (G.angleCellLength_pos q).le
          _ = G.angleCellLength q * (M * Epart) := by ring
      · rw [hc_supp (G.phi q) dq (le_of_not_ge hdq), mul_zero, abs_zero]
        exact mul_nonneg (G.angleCellLength_pos q).le (mul_nonneg hM_nn hEpart)
    have hE3 : |E3| ≤ G.angleCellLength q * (Fmax * L * (G.deltaPhi + R + G.deltaS / 2)) := by
      have hE3_eq : E3 = ∑ p : Fin G.ns, ω (G.phi q) (dq - G.detectorCenter p) *
          ∫ ps in G.sinogramCell q p, (g (G.phi q, dq) - g ps) := by
        dsimp only [E3, Fq]
        rw [show (G.deltaS * ∑ p : Fin G.ns, ω (G.phi q) (dq - G.detectorCenter p)) *
            G.angleCellLength q * g (G.phi q, dq) =
          ∑ p : Fin G.ns, ω (G.phi q) (dq - G.detectorCenter p) *
            ((G.angleCellLength q * G.deltaS) * g (G.phi q, dq)) by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ ↦ by ring]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← mul_sub]; congr 1
        have hc_p : (G.angleCellLength q * G.deltaS) * g (G.phi q, dq) =
            ∫ _ps in G.sinogramCell q p, g (G.phi q, dq) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, G.volume_sinogramCell,
            ENNReal.toReal_ofReal (mul_nonneg (G.angleCellLength_pos q).le G.deltaS_pos.le)]
        rw [hc_p, ← integral_sub (integrableOn_const (hs := hsino_fin p)) hg_int_2d.integrableOn]
      rw [hE3_eq]
      have hp_le : ∀ p : Fin G.ns,
          |ω (G.phi q) (dq - G.detectorCenter p) *
            ∫ ps in G.sinogramCell q p, (g (G.phi q, dq) - g ps)| ≤
            ω (G.phi q) (dq - G.detectorCenter p) *
              ((G.angleCellLength q * G.deltaS) *
                (L * (G.deltaPhi + R + G.deltaS / 2))) := fun p ↦ by
        by_cases hgt : R < |dq - G.detectorCenter p|
        · rw [hω_supp q _ hgt, zero_mul, zero_mul, abs_zero]
        · have hle_R : |dq - G.detectorCenter p| ≤ R := not_lt.mp hgt
          rw [abs_mul, abs_of_nonneg (hω_nn q _), ← Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (hω_nn q _)
          have hpt_p : ∀ ps ∈ G.sinogramCell q p,
              ‖g (G.phi q, dq) - g ps‖ ≤ L * (G.deltaPhi + R + G.deltaS / 2) := fun ps hps ↦ by
            rw [Real.norm_eq_abs]
            rcases (G.mem_sinogramCell_iff q p ps).mp hps with ⟨hφ_p, hs_p⟩
            have h1 : |G.phi q - ps.1| ≤ G.deltaPhi := by
              rw [abs_sub_comm]
              exact (G.abs_sub_phi_le_angleCellLength hφ_p).trans (G.angleCellLength_le_deltaPhi q)
            have h2 : |dq - ps.2| ≤ R + G.deltaS / 2 := by
              have hs_c : |G.detectorCenter p - ps.2| ≤ G.deltaS / 2 := by
                rw [abs_sub_comm]; exact G.abs_sub_detectorCenter_le hs_p
              have htri := abs_add_le (dq - G.detectorCenter p) (G.detectorCenter p - ps.2)
              rw [sub_add_sub_cancel] at htri
              linarith
            have hpn := (norm_prod_sub_le_add_abs (G.phi q, dq) ps).trans (add_le_add h1 h2)
            exact (hLip _ _).trans ((mul_le_mul_of_nonneg_left hpn hL).trans_eq (by ring))
          refine (norm_integral_le_integral_norm _).trans
            ((setIntegral_mono_on
              ((integrableOn_const (hs := hsino_fin p)).sub hg_int_2d.integrableOn).norm
              (integrableOn_const (hs := hsino_fin p))
              (G.measurableSet_sinogramCell q p) hpt_p).trans_eq ?_)
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, G.volume_sinogramCell,
            ENNReal.toReal_ofReal (mul_nonneg (G.angleCellLength_pos q).le G.deltaS_pos.le)]
      calc
        |∑ p : Fin G.ns, ω (G.phi q) (dq - G.detectorCenter p) *
            ∫ ps in G.sinogramCell q p, (g (G.phi q, dq) - g ps)|
          ≤ ∑ p : Fin G.ns, |ω (G.phi q) (dq - G.detectorCenter p) *
              ∫ ps in G.sinogramCell q p, (g (G.phi q, dq) - g ps)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p : Fin G.ns, ω (G.phi q) (dq - G.detectorCenter p) *
              ((G.angleCellLength q * G.deltaS) * (L * (G.deltaPhi + R + G.deltaS / 2))) :=
            Finset.sum_le_sum fun p _ ↦ hp_le p
        _ = G.angleCellLength q * Fq * (L * (G.deltaPhi + R + G.deltaS / 2)) := by
            dsimp only [Fq]
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun p _ ↦ by ring
        _ ≤ G.angleCellLength q * (Fmax * L * (G.deltaPhi + R + G.deltaS / 2)) := by
            have hFq_le : Fq ≤ Fmax := hω_sum_le q
            have hfac_nn : 0 ≤ L * (G.deltaPhi + R + G.deltaS / 2) :=
              mul_nonneg hL (by linarith [G.deltaPhi_pos, G.deltaS_pos])
            have hm1 := mul_le_mul_of_nonneg_left hFq_le (G.angleCellLength_pos q).le
            exact (mul_le_mul_of_nonneg_right hm1 hfac_nn).trans_eq (by ring)
    rw [hsplit]
    have htri3 := (abs_add_le (E1 + E2) E3).trans (add_le_add_left (abs_add_le E1 E2) _)
    dsimp [Bq]; linarith
  calc
    |∑ q : Fin G.nphi, ((∫ φ in G.angleCell q, g (φ, ⟪x, radonDir φ⟫_ℝ)) -
        ∑ p : Fin G.ns,
          ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) *
            ∫ ps in G.sinogramCell q p, g ps)|
      ≤ ∑ q : Fin G.nphi, |(∫ φ in G.angleCell q, g (φ, ⟪x, radonDir φ⟫_ℝ)) -
          ∑ p : Fin G.ns,
            ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) *
              ∫ ps in G.sinogramCell q p, g ps| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q : Fin G.nphi, G.angleCellLength q * Bq :=
        Finset.sum_le_sum fun q _ ↦ hterm_q q
    _ = (b - a) * Bq := by rw [← Finset.sum_mul, G.sum_angleCellLength]

private lemma abs_sparseBackprojectionFn_sub_sparseConvBackprojFn_le_of_kernel
    {F : SparseAngleSet} (G : SparseAngleGrid F) (ω : ℝ → ℝ → ℝ)
    {g : ℝ × ℝ → ℝ}
    (hg_cont : ∀ q : Fin F.nphi, Continuous (fun s ↦ g (F.phi q, s)))
    (hg_comp : ∀ q : Fin F.nphi, HasCompactSupport (fun s ↦ g (F.phi q, s)))
    {L M c R Fmax Epart : ℝ} (hL : 0 ≤ L) (hM_nn : 0 ≤ M) (hR : 0 ≤ R)
    (hEpart : 0 ≤ Epart)
    (hM : ∀ q : Fin F.nphi, ∀ s, |g (F.phi q, s)| ≤ M)
    (hLip : ∀ q : Fin F.nphi, ∀ s₁ s₂, |g (F.phi q, s₁) - g (F.phi q, s₂)| ≤ L * |s₁ - s₂|)
    (hc_supp : ∀ q : Fin F.nphi, ∀ s, c ≤ |s| → g (F.phi q, s) = 0)
    (hω_nn : ∀ q : Fin F.nphi, ∀ t, 0 ≤ ω (F.phi q) t)
    (hω_supp : ∀ q : Fin F.nphi, ∀ t, R < |t| → ω (F.phi q) t = 0)
    {i j : Fin G.nx}
    (hω_sum_le : ∀ q : Fin F.nphi,
      G.toSinogramGrid.deltaS *
        (∑ p : Fin G.toSinogramGrid.ns,
          ω (F.phi q) (⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ -
            G.toSinogramGrid.detectorCenter p)) ≤ Fmax)
    (hω_part : ∀ q : Fin F.nphi,
      |⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ| ≤ c →
      |1 - G.toSinogramGrid.deltaS *
        (∑ p : Fin G.toSinogramGrid.ns,
          ω (F.phi q) (⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ -
            G.toSinogramGrid.detectorCenter p))| ≤ Epart)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx_int : x ∈ interior (pixelSquare G.nx i j)) :
    |sparseBackprojectionFn F g x - sparseConvBackprojFn G ω g x| ≤
      Real.pi * (L * (G.toSinogramGrid.deltaX / Real.sqrt 2) + M * Epart +
        Fmax * L * (R + G.toSinogramGrid.deltaS / 2)) := by
  let G₀ := G.toSinogramGrid
  have hx_pc : ‖x - pixelCenter G.nx i j‖ ≤ G₀.deltaX / Real.sqrt 2 := by
    rw [LimitedAngleGrid.deltaX_def]
    exact norm_sub_pixelCenter_le G.nx_pos i j (interior_subset hx_int)
  rw [sparseBackprojectionFn_apply,
    sparseConvBackprojFn_eq_on_interior_pixelSquare G ω g i j hx_int,
    ← Finset.sum_sub_distrib]
  let Bq := L * (G₀.deltaX / Real.sqrt 2) + M * Epart + Fmax * L * (R + G₀.deltaS / 2)
  have hae_Ioo : (Set.Ioo (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] Set.Ico (-1 : ℝ) 1 := Ioo_ae_eq_Ico
  have hterm_q : ∀ q : Fin F.nphi,
      |F.angleCellLength q * g (F.phi q, ⟪x, radonDir (F.phi q)⟫_ℝ) -
        ∑ p : Fin G.ns,
          ω (F.phi q) (⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ - G₀.detectorCenter p) *
            (F.angleCellLength q *
              ∫ s in G₀.detectorCell p ∩ Set.Ioo (-1) 1, g (F.phi q, s))| ≤
        F.angleCellLength q * Bq := fun q ↦ by
    let dq := ⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ
    let Fq := G₀.deltaS * ∑ p : Fin G₀.ns, ω (F.phi q) (dq - G₀.detectorCenter p)
    have hg_q_int : Integrable (fun s ↦ g (F.phi q, s)) volume :=
      (hg_cont q).integrable_of_hasCompactSupport (hg_comp q)
    have hdcell_ae : ∀ p : Fin G₀.ns,
        (G₀.detectorCell p ∩ Set.Ioo (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] G₀.detectorCell p :=
      fun p ↦ by
        have hsub : G₀.detectorCell p ⊆ Set.Ico (-1 : ℝ) 1 :=
          G₀.iUnion_detectorCell ▸ Set.subset_iUnion _ p
        filter_upwards [hae_Ioo] with s hs
        rw [Set.mem_inter_iff, hs]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsub h⟩⟩
    have hsum_p_eq : (∑ p : Fin G.ns,
          ω (F.phi q) (dq - G₀.detectorCenter p) *
            (F.angleCellLength q *
              ∫ s in G₀.detectorCell p ∩ Set.Ioo (-1) 1, g (F.phi q, s))) =
        F.angleCellLength q * ∑ p : Fin G₀.ns,
          ω (F.phi q) (dq - G₀.detectorCenter p) * ∫ s in G₀.detectorCell p, g (F.phi q, s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      let p₀ : Fin G₀.ns := p
      change ω (F.phi q) (dq - G₀.detectorCenter p₀) *
          (F.angleCellLength q * ∫ s in G₀.detectorCell p₀ ∩ Set.Ioo (-1) 1, g (F.phi q, s)) =
        F.angleCellLength q *
          (ω (F.phi q) (dq - G₀.detectorCenter p₀) * ∫ s in G₀.detectorCell p₀, g (F.phi q, s))
      rw [setIntegral_congr_set (hdcell_ae p₀)]; ring
    rw [hsum_p_eq, ← mul_sub, abs_mul, abs_of_pos (F.angleCellLength_pos q)]
    refine mul_le_mul_of_nonneg_left ?_ (F.angleCellLength_pos q).le
    let E1 := g (F.phi q, ⟪x, radonDir (F.phi q)⟫_ℝ) - g (F.phi q, dq)
    let E2 := (1 - Fq) * g (F.phi q, dq)
    let E3 := Fq * g (F.phi q, dq) -
      ∑ p : Fin G₀.ns, ω (F.phi q) (dq - G₀.detectorCenter p) *
        ∫ s in G₀.detectorCell p, g (F.phi q, s)
    have hsplit : g (F.phi q, ⟪x, radonDir (F.phi q)⟫_ℝ) -
        (∑ p : Fin G₀.ns, ω (F.phi q) (dq - G₀.detectorCenter p) *
          ∫ s in G₀.detectorCell p, g (F.phi q, s)) = E1 + E2 + E3 := by
      dsimp [E1, E2, E3]; ring
    have hE1 : |E1| ≤ L * (G₀.deltaX / Real.sqrt 2) := by
      dsimp only [E1]
      have hd : |⟪x, radonDir (F.phi q)⟫_ℝ - dq| ≤ G₀.deltaX / Real.sqrt 2 := by
        dsimp [dq]; rw [← inner_sub_left]
        exact (abs_real_inner_le_norm _ _).trans (by rw [norm_radonDir, mul_one]; exact hx_pc)
      exact (hLip q _ _).trans (mul_le_mul_of_nonneg_left hd hL)
    have hE2 : |E2| ≤ M * Epart := by
      dsimp only [E2]
      by_cases hdq : |dq| ≤ c
      · rw [abs_mul]
        have h1 : |1 - Fq| ≤ Epart := hω_part q hdq
        nlinarith [h1, hM q dq, abs_nonneg (1 - Fq), abs_nonneg (g (F.phi q, dq))]
      · rw [hc_supp q dq (le_of_not_ge hdq), mul_zero, abs_zero]
        exact mul_nonneg hM_nn hEpart
    have hE3 : |E3| ≤ Fmax * L * (R + G₀.deltaS / 2) := by
      have hE3_eq : E3 = ∑ p : Fin G₀.ns, ω (F.phi q) (dq - G₀.detectorCenter p) *
          ∫ s in G₀.detectorCell p, (g (F.phi q, dq) - g (F.phi q, s)) := by
        dsimp only [E3, Fq]
        rw [show (G₀.deltaS * ∑ p : Fin G₀.ns, ω (F.phi q) (dq - G₀.detectorCenter p)) *
            g (F.phi q, dq) =
          ∑ p : Fin G₀.ns, ω (F.phi q) (dq - G₀.detectorCenter p) *
            (G₀.deltaS * g (F.phi q, dq)) by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ ↦ by ring]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← mul_sub]; congr 1
        have hfin_p : volume (G₀.detectorCell p) ≠ ⊤ := by
          rw [G₀.volume_detectorCell]; exact ENNReal.ofReal_lt_top.ne
        have hc_p : G₀.deltaS * g (F.phi q, dq) =
            ∫ _s in G₀.detectorCell p, g (F.phi q, dq) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, G₀.volume_detectorCell,
            ENNReal.toReal_ofReal G₀.deltaS_pos.le]
        rw [hc_p, ← integral_sub (integrableOn_const (hs := hfin_p)) hg_q_int.integrableOn]
      rw [hE3_eq]
      have hp_le : ∀ p : Fin G₀.ns,
          |ω (F.phi q) (dq - G₀.detectorCenter p) *
            ∫ s in G₀.detectorCell p, (g (F.phi q, dq) - g (F.phi q, s))| ≤
            ω (F.phi q) (dq - G₀.detectorCenter p) *
              (G₀.deltaS * (L * (R + G₀.deltaS / 2))) := fun p ↦ by
        by_cases hgt : R < |dq - G₀.detectorCenter p|
        · rw [hω_supp q _ hgt, zero_mul, zero_mul, abs_zero]
        · have hle_R : |dq - G₀.detectorCenter p| ≤ R := not_lt.mp hgt
          have hfin_p : volume (G₀.detectorCell p) ≠ ⊤ := by
            rw [G₀.volume_detectorCell]; exact ENNReal.ofReal_lt_top.ne
          rw [abs_mul, abs_of_nonneg (hω_nn q _), ← Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (hω_nn q _)
          have hpt_s : ∀ s ∈ G₀.detectorCell p,
              ‖g (F.phi q, dq) - g (F.phi q, s)‖ ≤ L * (R + G₀.deltaS / 2) := fun s hs ↦ by
            rw [Real.norm_eq_abs]
            have hs_c : |G₀.detectorCenter p - s| ≤ G₀.deltaS / 2 := by
              rw [abs_sub_comm]; exact G₀.abs_sub_detectorCenter_le hs
            have htri := abs_add_le (dq - G₀.detectorCenter p) (G₀.detectorCenter p - s)
            rw [sub_add_sub_cancel] at htri
            exact (hLip q dq s).trans (mul_le_mul_of_nonneg_left (by linarith) hL)
          refine (norm_integral_le_integral_norm _).trans
            ((setIntegral_mono_on
              ((integrableOn_const (hs := hfin_p)).sub hg_q_int.integrableOn).norm
              (integrableOn_const (hs := hfin_p))
              (G₀.measurableSet_detectorCell p) hpt_s).trans_eq ?_)
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, G₀.volume_detectorCell,
            ENNReal.toReal_ofReal G₀.deltaS_pos.le]
      calc
        |∑ p : Fin G₀.ns, ω (F.phi q) (dq - G₀.detectorCenter p) *
            ∫ s in G₀.detectorCell p, (g (F.phi q, dq) - g (F.phi q, s))|
          ≤ ∑ p : Fin G₀.ns, |ω (F.phi q) (dq - G₀.detectorCenter p) *
              ∫ s in G₀.detectorCell p, (g (F.phi q, dq) - g (F.phi q, s))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p : Fin G₀.ns, ω (F.phi q) (dq - G₀.detectorCenter p) *
              (G₀.deltaS * (L * (R + G₀.deltaS / 2))) :=
            Finset.sum_le_sum fun p _ ↦ hp_le p
        _ = Fq * (L * (R + G₀.deltaS / 2)) := by
            dsimp only [Fq]
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun p _ ↦ by ring
        _ ≤ Fmax * L * (R + G₀.deltaS / 2) := by
            have hfac_nn : 0 ≤ L * (R + G₀.deltaS / 2) :=
              mul_nonneg hL (by linarith [G₀.deltaS_pos])
            exact (mul_le_mul_of_nonneg_right (hω_sum_le q) hfac_nn).trans_eq (by ring)
    rw [hsplit]
    have htri3 := (abs_add_le (E1 + E2) E3).trans (add_le_add_left (abs_add_le E1 E2) _)
    dsimp [Bq]; linarith
  calc
    |∑ q : Fin F.nphi, (F.angleCellLength q * g (F.phi q, ⟪x, radonDir (F.phi q)⟫_ℝ) -
        ∑ p : Fin G.ns,
          ω (F.phi q) (⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ - G₀.detectorCenter p) *
            (F.angleCellLength q *
              ∫ s in G₀.detectorCell p ∩ Set.Ioo (-1) 1, g (F.phi q, s)))|
      ≤ ∑ q : Fin F.nphi, |F.angleCellLength q * g (F.phi q, ⟪x, radonDir (F.phi q)⟫_ℝ) -
          ∑ p : Fin G.ns,
            ω (F.phi q) (⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ - G₀.detectorCenter p) *
              (F.angleCellLength q *
                ∫ s in G₀.detectorCell p ∩ Set.Ioo (-1) 1, g (F.phi q, s))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q : Fin F.nphi, F.angleCellLength q * Bq :=
        Finset.sum_le_sum fun q _ ↦ hterm_q q
    _ = Real.pi * Bq := by rw [← Finset.sum_mul, F.sum_angleCellLength]

end PullbackCongruenceAndInteriorHelpers

section SmoothBackprojectionL2Bounds

private lemma indicator_limitedSinogramDomain_eq_self {a b : ℝ} {g : ℝ × ℝ → ℝ}
    (hsupp : tsupport g ⊆ Set.Ioo a b ×ˢ Set.Ioo (-1) 1) :
    Set.indicator (limitedSinogramDomain a b) g = g := by
  ext ps
  by_cases hps : ps ∈ limitedSinogramDomain a b
  · rw [Set.indicator_of_mem hps]
  · rw [Set.indicator_of_notMem hps]
    symm
    refine image_eq_zero_of_notMem_tsupport fun hm ↦ hps ?_
    rw [limitedSinogramDomain_def]
    exact Set.prod_mono Set.Ioo_subset_Ico_self le_rfl (hsupp hm)

private lemma convBackprojFn_toLp_eq {a b : ℝ} (G : LimitedAngleGrid a b) (ω : ℝ → ℝ → ℝ)
    {g : ℝ × ℝ → ℝ} (hg_mem : MemLp g 2 (volume.restrict (limitedSinogramDomain a b))) :
    convBackprojFn G ω (hg_mem.toLp g) = convBackprojFn G ω g := by
  ext x
  rw [convBackprojFn_apply, convBackprojFn_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  have hsub_dom : G.sinogramCell q p =ᵐ[volume]
      G.sinogramCell q p ∩ limitedSinogramDomain a b := by
    filter_upwards [G.iUnion_sinogramCell_ae_eq] with ps hps
    rw [Set.mem_inter_iff]
    exact ⟨fun hm ↦ ⟨hm, hps.mp (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨p, hm⟩⟩)⟩,
      fun h ↦ h.1⟩
  rw [setIntegral_congr_set hsub_dom, setIntegral_congr_set hsub_dom]
  have hdom_ae : ∀ᵐ ps ∂volume,
      ps ∈ limitedSinogramDomain a b → (hg_mem.toLp g : ℝ × ℝ → ℝ) ps = g ps :=
    (ae_restrict_iff' (measurableSet_limitedSinogramDomain a b)).mp hg_mem.coeFn_toLp
  have hae_cell : (hg_mem.toLp g : ℝ × ℝ → ℝ) =ᵐ[volume.restrict
      (G.sinogramCell q p ∩ limitedSinogramDomain a b)] g := by
    filter_upwards [ae_restrict_of_ae hdom_ae,
      ae_restrict_mem ((G.measurableSet_sinogramCell q p).inter
        (measurableSet_limitedSinogramDomain a b))] with ps hps hmem
    exact hps hmem.2
  exact integral_congr_ae hae_cell

private lemma sparseConvBackprojFn_toLp_eq {F : SparseAngleSet} (G : SparseAngleGrid F)
    (ω : ℝ → ℝ → ℝ) {g : ℝ × ℝ → ℝ} (hg_mem : MemLp g 2 (sparseSinogramMeasure F)) :
    sparseConvBackprojFn G ω (hg_mem.toLp g) = sparseConvBackprojFn G ω g := by
  ext x
  rw [sparseConvBackprojFn_apply, sparseConvBackprojFn_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  congr 2
  have hae_q := sparseSinogram_slice_ae_eq hg_mem.coeFn_toLp q
  let p₀ : Fin G.toSinogramGrid.ns := p
  change ∫ s in G.toSinogramGrid.detectorCell p₀ ∩ Set.Ioo (-1) 1,
      (hg_mem.toLp g : SparseSinogramL2 F) (F.phi q, s) =
    ∫ s in G.toSinogramGrid.detectorCell p₀ ∩ Set.Ioo (-1) 1, g (F.phi q, s)
  have hIoo_ae : ∀ᵐ s ∂volume, s ∈ Set.Ioo (-1 : ℝ) 1 →
      (hg_mem.toLp g : SparseSinogramL2 F) (F.phi q, s) = g (F.phi q, s) :=
    (ae_restrict_iff' measurableSet_Ioo).mp hae_q
  have hae_sub : (fun s ↦ (hg_mem.toLp g : SparseSinogramL2 F) (F.phi q, s))
      =ᵐ[volume.restrict (G.toSinogramGrid.detectorCell p₀ ∩ Set.Ioo (-1) 1)]
      fun s ↦ g (F.phi q, s) := by
    filter_upwards [ae_restrict_of_ae hIoo_ae,
      ae_restrict_mem ((G.toSinogramGrid.measurableSet_detectorCell p₀).inter measurableSet_Ioo)]
      with s hs hmem
    exact hs hmem.2
  exact integral_congr_ae hae_sub

private lemma sparseBackprojectionFn_toLp_ae_eq {F : SparseAngleSet}
    {g : ℝ × ℝ → ℝ} (hg_mem : MemLp g 2 (sparseSinogramMeasure F)) :
    sparseBackprojectionFn F (hg_mem.toLp g) =ᵐ[volume.restrict radonSpatialDomain]
      sparseBackprojectionFn F g := by
  filter_upwards [ae_all_iff.mpr fun q : Fin F.nphi ↦
    (quasiMeasurePreserving_inner_radonDir (F.phi q)).ae_eq_comp
      (sparseSinogram_slice_ae_eq hg_mem.coeFn_toLp q)] with x hx
  rw [sparseBackprojectionFn_apply, sparseBackprojectionFn_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  exact hx q

/-- Quantitative $L^2(\Omega)$ smooth approximation bound for `rayBackprojCLM` when
$c \le 1 - \delta_x / \sqrt{2}$. -/
theorem norm_limitedBackprojectionCLM_sub_rayBackprojCLM_le {a b : ℝ} (G : LimitedAngleGrid a b)
    {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g) (hg_comp : HasCompactSupport g)
    (hg_supp : tsupport g ⊆ Set.Ioo a b ×ˢ Set.Ioo (-1) 1)
    (hg_mem : MemLp g 2 (volume.restrict (limitedSinogramDomain a b)))
    {L M c : ℝ} (hL : 0 ≤ L) (hM_nn : 0 ≤ M)
    (hM : ∀ ps, |g ps| ≤ M) (hLip : ∀ ps₁ ps₂, |g ps₁ - g ps₂| ≤ L * ‖ps₁ - ps₂‖)
    (hc_supp : ∀ φ s, c ≤ |s| → g (φ, s) = 0)
    (hc_margin : c ≤ 1 - G.deltaX / Real.sqrt 2) :
    ‖limitedBackprojectionCLM a b G.hab.le (hg_mem.toLp g) -
      rayBackprojCLM G (hg_mem.toLp g)‖ ≤
      2 * ((b - a) * (L * (2 * G.deltaPhi + G.deltaX / Real.sqrt 2) +
        M * (Real.sqrt 8 * (G.deltaS / G.deltaX)) +
        (1 + Real.sqrt 8 * (G.deltaS / G.deltaX)) * L *
          (G.deltaPhi + G.deltaX / Real.sqrt 2 + G.deltaS / 2))) := by
  let v := hg_mem.toLp g
  have hhab : 0 ≤ b - a := sub_nonneg.mpr G.hab.le
  have hδx : 0 < G.deltaX := G.deltaX_pos
  have hδs : 0 < G.deltaS := G.deltaS_pos
  have hδφ : 0 < G.deltaPhi := G.deltaPhi_pos
  let B := (b - a) * (L * (2 * G.deltaPhi + G.deltaX / Real.sqrt 2) +
    M * (Real.sqrt 8 * (G.deltaS / G.deltaX)) +
    (1 + Real.sqrt 8 * (G.deltaS / G.deltaX)) * L *
      (G.deltaPhi + G.deltaX / Real.sqrt 2 + G.deltaS / 2))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hind_v : Set.indicator (limitedSinogramDomain a b) (v : ℝ × ℝ → ℝ) =ᵐ[volume] g :=
    ((ae_eq_restrict_iff_indicator_ae_eq (measurableSet_limitedSinogramDomain a b)).mp
      hg_mem.coeFn_toLp).trans
      (Filter.Eventually.of_forall (congrFun (indicator_limitedSinogramDomain_eq_self hg_supp)))
  refine norm_imageL2_le_two_mul_of_ae_bound hB ?_
  filter_upwards [Lp.coeFn_sub (limitedBackprojectionCLM a b G.hab.le v) (rayBackprojCLM G v),
    coeFn_limitedBackprojectionCLM a b G.hab.le v, limitedBackprojectionFn_congr_ae a b hind_v,
    coeFn_rayBackprojCLM G v, ae_exists_mem_interior_pixelSquare G.nx_pos]
    with x hsub hc1 hbp hc2 ⟨hx_dom, i, j, hx_int⟩
  rw [hsub, Pi.sub_apply, hc1, hbp, hc2, rayBackprojFn_apply,
    convBackprojFn_toLp_eq G _ hg_mem]
  refine abs_limitedBackprojectionFn_sub_convBackprojFn_le_of_kernel G (rayWeight G.deltaX)
    hg_cont hg_comp hL hM_nn (by positivity) (by positivity) hM hLip hc_supp
    (fun q t ↦ rayWeight_nonneg hδx (G.phi q) t)
    (fun q t ht ↦ rayWeight_eq_zero_of_gt_div_sqrt_two hδx (G.phi q) t ht)
    (fun q ↦ ?_) (fun q hdq ↦ ?_) hx_dom hx_int
  · have hgen := (sum_rayWeight_detectorCenter_mem_Icc_general G i j q).2
    have hm := mul_le_mul_of_nonneg_left hgen hδs.le
    have hs_ne : G.deltaS ≠ 0 := hδs.ne'
    have hx_ne : G.deltaX ≠ 0 := hδx.ne'
    linarith [show G.deltaS * (1 / G.deltaS + Real.sqrt 8 / G.deltaX) =
      1 + Real.sqrt 8 * (G.deltaS / G.deltaX) by field_simp]
  · rcases sum_rayWeight_detectorCenter_mem_Icc G i j q (hdq.trans hc_margin) with ⟨hl, hr⟩
    have hm1 := mul_le_mul_of_nonneg_left hl hδs.le
    have hm2 := mul_le_mul_of_nonneg_left hr hδs.le
    have hs_ne : G.deltaS ≠ 0 := hδs.ne'
    have hx_ne : G.deltaX ≠ 0 := hδx.ne'
    have e1 : G.deltaS * (1 / G.deltaS - Real.sqrt 8 / G.deltaX) =
        1 - Real.sqrt 8 * (G.deltaS / G.deltaX) := by field_simp
    have e2 : G.deltaS * (1 / G.deltaS + Real.sqrt 8 / G.deltaX) =
        1 + Real.sqrt 8 * (G.deltaS / G.deltaX) := by field_simp
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Quantitative $L^2(\Omega)$ smooth approximation bound for `pixelBackprojCLM` when
$c \le 1 - \delta_s / 2$. -/
theorem norm_limitedBackprojectionCLM_sub_pixelBackprojCLM_le {a b : ℝ} (G : LimitedAngleGrid a b)
    {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g) (hg_comp : HasCompactSupport g)
    (hg_supp : tsupport g ⊆ Set.Ioo a b ×ˢ Set.Ioo (-1) 1)
    (hg_mem : MemLp g 2 (volume.restrict (limitedSinogramDomain a b)))
    {L M c : ℝ} (hL : 0 ≤ L) (hM_nn : 0 ≤ M)
    (hM : ∀ ps, |g ps| ≤ M) (hLip : ∀ ps₁ ps₂, |g ps₁ - g ps₂| ≤ L * ‖ps₁ - ps₂‖)
    (hc_supp : ∀ φ s, c ≤ |s| → g (φ, s) = 0)
    (hc_margin : c ≤ 1 - G.deltaS / 2) :
    ‖limitedBackprojectionCLM a b G.hab.le (hg_mem.toLp g) -
      pixelBackprojCLM G (hg_mem.toLp g)‖ ≤
      2 * ((b - a) * L * (3 * G.deltaPhi + G.deltaX / Real.sqrt 2 + 3 * G.deltaS / 2)) := by
  let v := hg_mem.toLp g
  have hhab : 0 ≤ b - a := sub_nonneg.mpr G.hab.le
  have hδx : 0 < G.deltaX := G.deltaX_pos
  have hδs : 0 < G.deltaS := G.deltaS_pos
  have hδφ : 0 < G.deltaPhi := G.deltaPhi_pos
  let B := (b - a) * L * (3 * G.deltaPhi + G.deltaX / Real.sqrt 2 + 3 * G.deltaS / 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hind_v : Set.indicator (limitedSinogramDomain a b) (v : ℝ × ℝ → ℝ) =ᵐ[volume] g :=
    ((ae_eq_restrict_iff_indicator_ae_eq (measurableSet_limitedSinogramDomain a b)).mp
      hg_mem.coeFn_toLp).trans
      (Filter.Eventually.of_forall (congrFun (indicator_limitedSinogramDomain_eq_self hg_supp)))
  refine norm_imageL2_le_two_mul_of_ae_bound hB ?_
  filter_upwards [Lp.coeFn_sub (limitedBackprojectionCLM a b G.hab.le v) (pixelBackprojCLM G v),
    coeFn_limitedBackprojectionCLM a b G.hab.le v, limitedBackprojectionFn_congr_ae a b hind_v,
    coeFn_pixelBackprojCLM G v, ae_exists_mem_interior_pixelSquare G.nx_pos]
    with x hsub hc1 hbp hc2 ⟨hx_dom, i, j, hx_int⟩
  rw [hsub, Pi.sub_apply, hc1, hbp, hc2, pixelBackprojFn_apply,
    convBackprojFn_toLp_eq G _ hg_mem]
  have hk := abs_limitedBackprojectionFn_sub_convBackprojFn_le_of_kernel G
    (fun _ t ↦ pixelWeight G.deltaS t) hg_cont hg_comp hL hM_nn hδs.le le_rfl hM hLip hc_supp
    (fun _ t ↦ pixelWeight_nonneg G.deltaS t)
    (fun _ t ht ↦ (pixelWeight_eq_zero_iff hδs t).mpr ht.le)
    (Fmax := 1)
    (fun q ↦ by
      have h1 := mul_le_mul_of_nonneg_left
        (sum_pixelWeight_detectorCenter_le_inv G ⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ)
        hδs.le
      rwa [mul_one_div_cancel hδs.ne'] at h1)
    (fun q hdq ↦ by
      have hm_cc : ⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ ∈
          Set.Icc (-1 + G.deltaS / 2) (1 - G.deltaS / 2) := by
        rcases abs_le.mp (hdq.trans hc_margin) with ⟨hl, hr⟩
        exact ⟨by linarith, hr⟩
      rw [sum_pixelWeight_detectorCenter_eq_inv G hm_cc, mul_one_div_cancel hδs.ne',
        sub_self, abs_zero])
    hx_dom hx_int
  exact hk.trans_eq (by ring)

/-- Quantitative $L^2(\Omega)$ smooth approximation bound for `sparseRayBackprojCLM` when
$c \le 1 - \delta_x / \sqrt{2}$ (no $\delta_\phi$ dependence). -/
theorem norm_sparseBackprojectionCLM_sub_sparseRayBackprojCLM_le
    {F : SparseAngleSet} (G : SparseAngleGrid F)
    {g : ℝ × ℝ → ℝ}
    (hg_cont : ∀ q : Fin F.nphi, Continuous (fun s ↦ g (F.phi q, s)))
    (hg_comp : ∀ q : Fin F.nphi, HasCompactSupport (fun s ↦ g (F.phi q, s)))
    (hg_mem : MemLp g 2 (sparseSinogramMeasure F))
    {L M c : ℝ} (hL : 0 ≤ L) (hM_nn : 0 ≤ M)
    (hM : ∀ q : Fin F.nphi, ∀ s, |g (F.phi q, s)| ≤ M)
    (hLip : ∀ q : Fin F.nphi, ∀ s₁ s₂, |g (F.phi q, s₁) - g (F.phi q, s₂)| ≤ L * |s₁ - s₂|)
    (hc_supp : ∀ q : Fin F.nphi, ∀ s, c ≤ |s| → g (F.phi q, s) = 0)
    (hc_margin : c ≤ 1 - G.toSinogramGrid.deltaX / Real.sqrt 2) :
    ‖sparseBackprojectionCLM F (hg_mem.toLp g) -
      sparseRayBackprojCLM G (hg_mem.toLp g)‖ ≤
      2 * (Real.pi * (L * (G.toSinogramGrid.deltaX / Real.sqrt 2) +
        M * (Real.sqrt 8 * (G.toSinogramGrid.deltaS / G.toSinogramGrid.deltaX)) +
        (1 + Real.sqrt 8 * (G.toSinogramGrid.deltaS / G.toSinogramGrid.deltaX)) * L *
          (G.toSinogramGrid.deltaX / Real.sqrt 2 + G.toSinogramGrid.deltaS / 2))) := by
  let v := hg_mem.toLp g
  let G₀ := G.toSinogramGrid
  have hδx : 0 < G₀.deltaX := G₀.deltaX_pos
  have hδs : 0 < G₀.deltaS := G₀.deltaS_pos
  let B := Real.pi * (L * (G₀.deltaX / Real.sqrt 2) +
    M * (Real.sqrt 8 * (G₀.deltaS / G₀.deltaX)) +
    (1 + Real.sqrt 8 * (G₀.deltaS / G₀.deltaX)) * L *
      (G₀.deltaX / Real.sqrt 2 + G₀.deltaS / 2))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine norm_imageL2_le_two_mul_of_ae_bound hB ?_
  filter_upwards [Lp.coeFn_sub (sparseBackprojectionCLM F v) (sparseRayBackprojCLM G v),
    coeFn_sparseBackprojectionCLM F v, sparseBackprojectionFn_toLp_ae_eq hg_mem,
    coeFn_sparseRayBackprojCLM G v, ae_exists_mem_interior_pixelSquare G.nx_pos]
    with x hsub hc1 hbp hc2 ⟨_, i, j, hx_int⟩
  rw [hsub, Pi.sub_apply, hc1, hbp, hc2, sparseRayBackprojFn_apply,
    sparseConvBackprojFn_toLp_eq G _ hg_mem]
  let i₀ : Fin G₀.nx := i; let j₀ : Fin G₀.nx := j
  refine abs_sparseBackprojectionFn_sub_sparseConvBackprojFn_le_of_kernel G
    (rayWeight G₀.deltaX) hg_cont hg_comp hL hM_nn (by positivity) (by positivity)
    hM hLip hc_supp
    (fun q t ↦ rayWeight_nonneg hδx (F.phi q) t)
    (fun q t ht ↦ rayWeight_eq_zero_of_gt_div_sqrt_two hδx (F.phi q) t ht)
    (fun q ↦ ?_) (fun q hdq ↦ ?_) hx_int
  · let q₀ : Fin G₀.nphi := q
    have hgen := (sum_rayWeight_detectorCenter_mem_Icc_general G₀ i₀ j₀ q₀).2
    have hm := mul_le_mul_of_nonneg_left hgen hδs.le
    have hs_ne : G₀.deltaS ≠ 0 := hδs.ne'
    have hx_ne : G₀.deltaX ≠ 0 := hδx.ne'
    have heq_f : G₀.deltaS * (1 / G₀.deltaS + Real.sqrt 8 / G₀.deltaX) =
        1 + Real.sqrt 8 * (G₀.deltaS / G₀.deltaX) := by field_simp
    exact hm.trans_eq heq_f
  · let q₀ : Fin G₀.nphi := q
    have hdq0 : |⟪pixelCenter G₀.nx i₀ j₀, radonDir (G₀.phi q₀)⟫_ℝ| ≤
        1 - G₀.deltaX / Real.sqrt 2 := hdq.trans hc_margin
    rcases sum_rayWeight_detectorCenter_mem_Icc G₀ i₀ j₀ q₀ hdq0 with ⟨hl, hr⟩
    have hm1 := mul_le_mul_of_nonneg_left hl hδs.le
    have hm2 := mul_le_mul_of_nonneg_left hr hδs.le
    have hs_ne : G₀.deltaS ≠ 0 := hδs.ne'
    have hx_ne : G₀.deltaX ≠ 0 := hδx.ne'
    have e1 : G₀.deltaS * (1 / G₀.deltaS - Real.sqrt 8 / G₀.deltaX) =
        1 - Real.sqrt 8 * (G₀.deltaS / G₀.deltaX) := by field_simp
    have e2 : G₀.deltaS * (1 / G₀.deltaS + Real.sqrt 8 / G₀.deltaX) =
        1 + Real.sqrt 8 * (G₀.deltaS / G₀.deltaX) := by field_simp
    change |1 - G₀.deltaS * ∑ p : Fin G₀.ns,
      rayWeight G₀.deltaX (G₀.phi q₀)
        (⟪pixelCenter G₀.nx i₀ j₀, radonDir (G₀.phi q₀)⟫_ℝ - G₀.detectorCenter p)| ≤
      Real.sqrt 8 * (G₀.deltaS / G₀.deltaX)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Quantitative $L^2(\Omega)$ smooth approximation bound for `sparsePixelBackprojCLM` when
$c \le 1 - \delta_s / 2$ (no $\delta_\phi$ dependence). -/
theorem norm_sparseBackprojectionCLM_sub_sparsePixelBackprojCLM_le
    {F : SparseAngleSet} (G : SparseAngleGrid F)
    {g : ℝ × ℝ → ℝ}
    (hg_cont : ∀ q : Fin F.nphi, Continuous (fun s ↦ g (F.phi q, s)))
    (hg_comp : ∀ q : Fin F.nphi, HasCompactSupport (fun s ↦ g (F.phi q, s)))
    (hg_mem : MemLp g 2 (sparseSinogramMeasure F))
    {L M c : ℝ} (hL : 0 ≤ L) (hM_nn : 0 ≤ M)
    (hM : ∀ q : Fin F.nphi, ∀ s, |g (F.phi q, s)| ≤ M)
    (hLip : ∀ q : Fin F.nphi, ∀ s₁ s₂, |g (F.phi q, s₁) - g (F.phi q, s₂)| ≤ L * |s₁ - s₂|)
    (hc_supp : ∀ q : Fin F.nphi, ∀ s, c ≤ |s| → g (F.phi q, s) = 0)
    (hc_margin : c ≤ 1 - G.toSinogramGrid.deltaS / 2) :
    ‖sparseBackprojectionCLM F (hg_mem.toLp g) -
      sparsePixelBackprojCLM G (hg_mem.toLp g)‖ ≤
      2 * (Real.pi * L *
        (G.toSinogramGrid.deltaX / Real.sqrt 2 + 3 * G.toSinogramGrid.deltaS / 2)) := by
  let v := hg_mem.toLp g
  let G₀ := G.toSinogramGrid
  have hδx : 0 < G₀.deltaX := G₀.deltaX_pos
  have hδs : 0 < G₀.deltaS := G₀.deltaS_pos
  let B := Real.pi * L * (G₀.deltaX / Real.sqrt 2 + 3 * G₀.deltaS / 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine norm_imageL2_le_two_mul_of_ae_bound hB ?_
  filter_upwards [Lp.coeFn_sub (sparseBackprojectionCLM F v) (sparsePixelBackprojCLM G v),
    coeFn_sparseBackprojectionCLM F v, sparseBackprojectionFn_toLp_ae_eq hg_mem,
    coeFn_sparsePixelBackprojCLM G v, ae_exists_mem_interior_pixelSquare G.nx_pos]
    with x hsub hc1 hbp hc2 ⟨_, i, j, hx_int⟩
  rw [hsub, Pi.sub_apply, hc1, hbp, hc2, sparsePixelBackprojFn_apply,
    sparseConvBackprojFn_toLp_eq G _ hg_mem]
  have hk := abs_sparseBackprojectionFn_sub_sparseConvBackprojFn_le_of_kernel G
    (fun _ t ↦ pixelWeight G₀.deltaS t) hg_cont hg_comp hL hM_nn hδs.le le_rfl
    hM hLip hc_supp
    (fun _ t ↦ pixelWeight_nonneg G₀.deltaS t)
    (fun _ t ht ↦ (pixelWeight_eq_zero_iff hδs t).mpr ht.le)
    (Fmax := 1)
    (fun q ↦ by
      have h1 := mul_le_mul_of_nonneg_left
        (sum_pixelWeight_detectorCenter_le_inv G₀ ⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ)
        hδs.le
      rwa [mul_one_div_cancel hδs.ne'] at h1)
    (fun q hdq ↦ by
      have hm_cc : ⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ ∈
          Set.Icc (-1 + G₀.deltaS / 2) (1 - G₀.deltaS / 2) := by
        rcases abs_le.mp (hdq.trans hc_margin) with ⟨hl, hr⟩
        exact ⟨by linarith, hr⟩
      rw [sum_pixelWeight_detectorCenter_eq_inv G₀ hm_cc, mul_one_div_cancel hδs.ne',
        sub_self, abs_zero])
    hx_int
  exact hk.trans_eq (by ring)

end SmoothBackprojectionL2Bounds

end Papers.arxiv_2503_03069
