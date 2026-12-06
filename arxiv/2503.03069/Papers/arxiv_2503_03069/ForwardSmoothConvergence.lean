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

public import Papers.arxiv_2503_03069.DiscreteOperators
public import Papers.arxiv_2503_03069.PixelForwardEstimate

/-!
# Quantitative Smooth-Input Approximation Bounds for Forward Radon Discretizations

This module establishes quantitative $L^2$ approximation estimates for the ray-driven and
pixel-driven forward Radon discretizations on smooth compactly supported test functions (in
limited-angle, full-angle, and sparse-angle geometries) under standard Lean axioms.

## Main declarations

- **Lipschitz and volume bounds**:
  `exists_lipschitz_and_bound_of_contDiff_hasCompactSupport`,
  `volume_radonSpatialDomain_le_four`, `norm_imageL2_le_two_mul_of_ae_bound`.
- **Ray-driven forward smooth error**:
  `abs_radonFn_sub_rayRadonFn_le_on_sinogramCell`,
  `abs_radonFn_sub_sparseRayRadonFn_le`,
  `norm_limitedRadonCLM_sub_rayRadonCLM_le`,
  `norm_sparseRadonCLM_sub_sparseRayRadonCLM_le`.
- **Pixel-driven forward smooth error**:
  `sliceModulus_radonFn_le`,
  `pixelRadon_smooth_slice_l2_error_le`,
  `norm_limitedRadonCLM_sub_pixelRadonCLM_le`,
  `norm_sparseRadonCLM_sub_sparsePixelRadonCLM_le`.

## Source correspondence

From `balanced_resolutions.tex`:
- Proof of Theorem 3.1 (`conv^rd`): `\label{equ_proof_anglewise_convergence}` (Eq. (20)).
- Proof of Theorem 3.1 (`conv^pd`):
  `\label{equ_proof_thm_pixel_driven_radon_estimate_on_smooth}`,
  `\label{equ_proof_thm_pixel_driven_radon_final_estimate}` (Eqs. (28)--(30)).
- Proof of Corollary 3.4 (`thm_convergence_sparse_angle`): fixed sparse angle forward estimates
  without $\delta_\phi \to 0$.
-/

public section

namespace Papers.arxiv_2503_03069

open MeasureTheory InnerProductSpace Real Function
open scoped ENNReal NNReal

section SmoothLipschitzAndFrame

private lemma exists_bound_of_continuous_of_support_subset {E : Type*} [TopologicalSpace E]
    {g : E → ℝ} (hg : Continuous g) {K : Set E} (hK : IsCompact K)
    (hsupp : ∀ x ∉ K, g x = 0) :
    ∃ M ≥ 0, ∀ x, |g x| ≤ M := by
  by_cases hne : K.Nonempty
  · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne (continuous_abs.comp hg).continuousOn
    refine ⟨|g x₀|, abs_nonneg _, fun x ↦ ?_⟩
    by_cases hx : x ∈ K
    · exact isMaxOn_iff.mp hx₀ x hx
    · rw [hsupp x hx, abs_zero]; exact abs_nonneg _
  · refine ⟨0, le_rfl, fun x ↦ ?_⟩
    have hx : x ∉ K := fun hm ↦ hne ⟨x, hm⟩
    rw [hsupp x hx, abs_zero]

/-- Any smooth compactly supported real-valued function on a normed space is globally bounded and
globally Lipschitz. -/
theorem exists_lipschitz_and_bound_of_contDiff_hasCompactSupport {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    ∃ (L M : ℝ), 0 ≤ L ∧ 0 ≤ M ∧ (∀ x, |f x| ≤ M) ∧
      (∀ x y, |f x - f y| ≤ L * ‖x - y‖) := by
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_of_continuous_of_support_subset hf.continuous hc
    fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hf_diff : Differentiable ℝ f := hf.differentiable (by simp)
  have hf_fderiv_cont : Continuous (fun x ↦ ‖fderiv ℝ f x‖) :=
    continuous_norm.comp (hf.continuous_fderiv (by simp))
  have hfderiv_zero : ∀ x ∉ tsupport f, ‖fderiv ℝ f x‖ = 0 := fun x hx ↦ by
    have hev : f =ᶠ[nhds x] (0 : E → ℝ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨(tsupport f)ᶜ,
        (isClosed_tsupport f).isOpen_compl.mem_nhds hx,
        fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
    have h0 : HasFDerivAt f (0 : E →L[ℝ] ℝ) x :=
      (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
    rw [h0.fderiv, norm_zero]
  obtain ⟨L, hL_nn, hL⟩ := exists_bound_of_continuous_of_support_subset hf_fderiv_cont hc
    hfderiv_zero
  refine ⟨L, M, hL_nn, hM_nn, hM, fun x y ↦ ?_⟩
  let γ : ℝ → E := fun t ↦ y + t • (x - y)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x - y) t := fun t ↦ by
    dsimp [γ]
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (x - y)).const_add y
  have hcomp_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ f (γ t)) ((fderiv ℝ f (γ t)) (x - y)) t :=
    fun t _ ↦ (hf_diff (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hcont_d : Continuous (fun t : ℝ ↦ (fderiv ℝ f (γ t)) (x - y)) :=
    (((hf.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv
    (hcont_d.intervalIntegrable 0 1)
  have hγ1 : γ 1 = x := by simp [γ]
  have hγ0 : γ 0 = y := by simp [γ]
  rw [hγ1, hγ0] at hftc
  rw [← hftc, ← Real.norm_eq_abs]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖(fderiv ℝ f (γ t)) (x - y)‖ ≤ L * ‖x - y‖ := fun t _ ↦ by
    have h1 := (fderiv ℝ f (γ t)).le_opNorm (x - y)
    have h2 : ‖fderiv ℝ f (γ t)‖ ≤ L := by simpa only [abs_norm] using hL (γ t)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  simpa only [sub_zero, abs_one, one_smul, smul_eq_mul, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) hbound

/-- The $2$-dimensional Lebesgue volume of `radonSpatialDomain` does not exceed $4$. -/
theorem volume_radonSpatialDomain_le_four :
    volume radonSpatialDomain ≤ ENNReal.ofReal 4 := by
  have hcube : volume radonUnitCube = ENNReal.ofReal 4 := by
    rw [← iUnion_pixelSquare zero_lt_one]
    have hu : (⋃ (i : Fin 1) (j : Fin 1), pixelSquare 1 i j) = pixelSquare 1 0 0 := by
      ext x; simp
    rw [hu, volume_pixelSquare zero_lt_one 0 0, gridStep_def]; norm_num
  exact (measure_mono radonSpatialDomain_subset_unitCube).trans_eq hcube

/-- Pointwise a.e. bound $|u(x)| \le B$ on $\Omega$ implies $\|u\|_{L^2(\Omega)} \le 2 B$. -/
theorem norm_imageL2_le_two_mul_of_ae_bound {u : ImageL2} {B : ℝ} (hB : 0 ≤ B)
    (hae : ∀ᵐ x ∂(volume.restrict radonSpatialDomain), |u x| ≤ B) :
    ‖u‖ ≤ 2 * B := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_eq_integral_sq]
  have hint_u : Integrable (fun x ↦ (u x) ^ 2) (volume.restrict radonSpatialDomain) :=
    (memLp_two_iff_integrable_sq (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
  have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ B ^ 2)
      radonSpatialDomain volume :=
    integrableOn_const (hs := by
      exact (volume_radonSpatialDomain_le_four.trans_lt ENNReal.ofReal_lt_top).ne)
  have hae_sq : (fun x ↦ (u x) ^ 2) ≤ᵐ[volume.restrict radonSpatialDomain]
      fun _ ↦ B ^ 2 :=
    hae.mono fun x hx ↦ by
      dsimp only; rw [← sq_abs (u x)]; exact sq_le_sq₀ (abs_nonneg _) hB |>.mpr hx
  refine (integral_mono_ae hint_u hint_c hae_sq).trans ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real_def]
  have hvol : (volume radonSpatialDomain).toReal ≤ 4 := by
    rw [← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top volume_radonSpatialDomain_le_four
  nlinarith [sq_nonneg B]

end SmoothLipschitzAndFrame

section RayForwardSmoothError

private noncomputable def box1DOpen (nx : ℕ) (k : Fin nx) (v : ℝ) : ℝ :=
  if v ∈ Set.Ioo (gridCenter nx k - gridStep nx / 2) (gridCenter nx k + gridStep nx / 2) then 1
  else if v ∈ Set.Icc (gridCenter nx k - gridStep nx / 2) (gridCenter nx k + gridStep nx / 2)
    then 1 / 2 else 0

private noncomputable def gridNodesSet (nx : ℕ) : Set ℝ :=
  Set.range fun m : Fin (nx + 1) ↦ (m.1 : ℝ) * gridStep nx - 1

private lemma pixelBasis_eq_box1DOpen_mul {nx : ℕ} (i j : Fin nx) {x : EuclideanSpace ℝ (Fin 2)}
    (hnc : ¬ (x.ofLp 0 ∈ gridNodesSet nx ∧ x.ofLp 1 ∈ gridNodesSet nx)) :
    pixelBasis nx i j x = box1DOpen nx i (x.ofLp 0) * box1DOpen nx j (x.ofLp 1) := by
  have hend : ∀ (k : Fin nx) {v : ℝ},
      v ∈ Set.Icc (gridCenter nx k - gridStep nx / 2) (gridCenter nx k + gridStep nx / 2) →
      v ∉ Set.Ioo (gridCenter nx k - gridStep nx / 2) (gridCenter nx k + gridStep nx / 2) →
      v ∈ gridNodesSet nx := fun k {v} hcc hoo ↦ by
    rcases eq_or_lt_of_le hcc.1 with heq | hlt
    · exact ⟨⟨k.1, by omega⟩, by dsimp; linarith [gridCenter_sub_half k]⟩
    · have heq : v = gridCenter nx k + gridStep nx / 2 :=
        le_antisymm hcc.2 (not_lt.mp fun hlt2 ↦ hoo ⟨hlt, hlt2⟩)
      exact ⟨⟨k.1 + 1, by omega⟩, by dsimp; push_cast; linarith [gridCenter_add_half k]⟩
  by_cases hmem : x ∈ pixelSquare nx i j
  · rcases (mem_pixelSquare_iff nx i j x).mp hmem with ⟨h0, h1⟩
    by_cases hint : x ∈ interior (pixelSquare nx i j)
    · rw [pixelBasis_of_mem_interior nx i j hint, interior_pixelSquare, Set.mem_ofPred_eq] at *
      dsimp [box1DOpen]
      rw [ite_eq_left hint.1, ite_eq_left hint.2, mul_one]
    · have hfr : x ∈ frontier (pixelSquare nx i j) :=
        ⟨(isClosed_pixelSquare nx i j).closure_eq.symm ▸ hmem, hint⟩
      rw [pixelBasis_of_mem_frontier nx i j hfr]
      rw [interior_pixelSquare, Set.mem_ofPred_eq, not_and_or] at hint
      dsimp [box1DOpen]
      by_cases hi0 : x.ofLp 0 ∈ Set.Ioo (gridCenter nx i - gridStep nx / 2)
          (gridCenter nx i + gridStep nx / 2)
      · have hi1 : x.ofLp 1 ∉ Set.Ioo (gridCenter nx j - gridStep nx / 2)
            (gridCenter nx j + gridStep nx / 2) := hint.resolve_left (not_not.mpr hi0)
        rw [ite_eq_left hi0, ite_eq_right hi1, ite_eq_left h1, one_mul]
      · have hi1 : x.ofLp 1 ∈ Set.Ioo (gridCenter nx j - gridStep nx / 2)
            (gridCenter nx j + gridStep nx / 2) :=
          by_contra fun hi1 ↦ hnc ⟨hend i h0 hi0, hend j h1 hi1⟩
        rw [ite_eq_right hi0, ite_eq_left h0, ite_eq_left hi1, mul_one]
  · rw [pixelBasis_of_notMem nx i j hmem]
    rw [mem_pixelSquare_iff, not_and_or] at hmem
    rcases hmem with h0 | h1
    · dsimp [box1DOpen]
      rw [ite_eq_right (fun h ↦ h0 (Set.Ioo_subset_Icc_self h)), ite_eq_right h0, zero_mul]
    · dsimp [box1DOpen]
      have h1_oo : x.ofLp 1 ∉ Set.Ioo (gridCenter nx j - gridStep nx / 2)
          (gridCenter nx j + gridStep nx / 2) :=
        fun h ↦ h1 (Set.Ioo_subset_Ico_self.trans Set.Ico_subset_Icc_self h)
      rw [ite_eq_right h1_oo, ite_eq_right h1, mul_zero]

private lemma sum_box1DOpen_eq_one_of_mem_Ioo {nx : ℕ} (hnx : 0 < nx) {v : ℝ}
    (hv : v ∈ Set.Ioo (-1 : ℝ) 1) :
    ∑ k : Fin nx, box1DOpen nx k v = 1 := by
  have hδ : 0 < gridStep nx := gridStep_pos hnx
  have hnx_pos : (0 : ℝ) < nx := Nat.cast_pos.mpr hnx
  have hmul : (nx : ℝ) * gridStep nx = 2 := by rw [gridStep_def, mul_div_cancel₀ _ hnx_pos.ne']
  have hsep : ∀ {k₁ k₂ : Fin nx}, k₁ < k₂ →
      gridCenter nx k₁ + gridStep nx / 2 ≤ gridCenter nx k₂ - gridStep nx / 2 := by
    intro k₁ k₂ hlt; rw [gridCenter_add_half, gridCenter_sub_half]
    nlinarith [show (k₁.1 : ℝ) + 1 ≤ k₂.1 by exact_mod_cast hlt]
  let pt : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![v, 0]
  have hpt_cube : pt ∈ radonUnitCube := by
    rw [mem_radonUnitCube_iff]
    refine ⟨Set.Ioo_subset_Icc_self hv, ?_⟩
    change (0 : ℝ) ∈ Set.Icc (-1) 1; norm_num
  rcases Set.mem_iUnion.mp ((iUnion_pixelSquare hnx).symm ▸ hpt_cube) with ⟨k₀, hk₀'⟩
  rcases Set.mem_iUnion.mp hk₀' with ⟨_, hk₀_sq⟩
  have hk₀ : v ∈ Set.Icc (gridCenter nx k₀ - gridStep nx / 2)
      (gridCenter nx k₀ + gridStep nx / 2) := ((mem_pixelSquare_iff nx k₀ _ pt).mp hk₀_sq).1
  by_cases hex : ∃ k : Fin nx,
      v ∈ Set.Ioo (gridCenter nx k - gridStep nx / 2) (gridCenter nx k + gridStep nx / 2)
  · rcases hex with ⟨k, hk⟩
    rw [Finset.sum_eq_single k (fun k' _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k) h)]
    · dsimp [box1DOpen]; rw [ite_eq_left hk]
    · have hnot : v ∉ Set.Icc (gridCenter nx k' - gridStep nx / 2)
          (gridCenter nx k' + gridStep nx / 2) := fun hm ↦ by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [hsep hlt, hm.2, hk.1]
        · linarith [hsep hgt, hk.2, hm.1]
      dsimp [box1DOpen]
      rw [ite_eq_right (fun h ↦ hnot (Set.Ioo_subset_Icc_self h)), ite_eq_right hnot]
  · push Not at hex
    have hrew : ∀ k : Fin nx, box1DOpen nx k v =
        if v ∈ Set.Icc (gridCenter nx k - gridStep nx / 2) (gridCenter nx k + gridStep nx / 2)
          then (1 / 2 : ℝ) else 0 := fun k ↦ by
      dsimp [box1DOpen]; exact ite_eq_right (hex k)
    simp_rw [hrew]
    rcases eq_or_lt_of_le hk₀.1 with hv_left | hv_gt
    · have hk₀_pos : 0 < k₀.1 := by
        by_contra h0
        have hk0_eq : k₀.1 = 0 := by omega
        have hl := gridCenter_sub_half (n := nx) k₀
        rw [hk0_eq, Nat.cast_zero, zero_mul, zero_sub] at hl
        linarith [hv.1, hv_left]
      let k₁ : Fin nx := ⟨k₀.1 - 1, by omega⟩
      have hv_right1 : v = gridCenter nx k₁ + gridStep nx / 2 := by
        rw [gridCenter_add_half, hv_left.symm, gridCenter_sub_half]
        change _ = (((k₀.1 - 1 : ℕ) : ℝ) + 1) * gridStep nx - 1
        rw [Nat.cast_sub hk₀_pos, Nat.cast_one]; ring
      have hk₁_cc : v ∈ Set.Icc (gridCenter nx k₁ - gridStep nx / 2)
          (gridCenter nx k₁ + gridStep nx / 2) := ⟨by linarith, hv_right1.le⟩
      have hne10 : k₁ ≠ k₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [k₁] at this; omega
      have hpair : (Finset.univ.filter fun k : Fin nx ↦
          v ∈ Set.Icc (gridCenter nx k - gridStep nx / 2)
            (gridCenter nx k + gridStep nx / 2)) = {k₁, k₀} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hk
          by_contra hnot; push Not at hnot
          rcases lt_or_gt_of_ne hnot.1 with hlt1 | hgt1
          · linarith [hsep hlt1, hk.2, hk₁_cc.1]
          · have hgt0 : k₀ < k := by
              change k₀.1 < k.1
              have : k₁.1 < k.1 := hgt1
              have : k.1 ≠ k₀.1 := Fin.val_ne_of_ne hnot.2
              dsimp [k₁] at *; omega
            have hlt_k0 : v < gridCenter nx k₀ + gridStep nx / 2 := by linarith [hv_left]
            linarith [hsep hgt0, hlt_k0, hk.1]
        · rintro (rfl | rfl); exacts [hk₁_cc, hk₀]
      rw [← Finset.sum_filter, hpair, Finset.sum_pair hne10]; norm_num
    · have hv_right : v = gridCenter nx k₀ + gridStep nx / 2 :=
        le_antisymm hk₀.2 (not_lt.mp fun hlt2 ↦ hex k₀ ⟨hv_gt, hlt2⟩)
      have hk₀_lt : k₀.1 + 1 < nx := by
        by_contra hge
        have heq_nx : k₀.1 + 1 = nx := by omega
        have hr := gridCenter_add_half k₀
        have hv1 : v = 1 := by
          have hk_eq : ((k₀.1 : ℝ) + 1) = nx := by exact_mod_cast heq_nx
          rw [hv_right, hr, hk_eq, hmul]; ring
        linarith [hv.2, hv1]
      let k₂ : Fin nx := ⟨k₀.1 + 1, hk₀_lt⟩
      have hv_left2 : v = gridCenter nx k₂ - gridStep nx / 2 := by
        rw [gridCenter_sub_half, hv_right, gridCenter_add_half]
        change _ = ((k₀.1 + 1 : ℕ) : ℝ) * gridStep nx - 1
        push_cast; ring
      have hk₂_cc : v ∈ Set.Icc (gridCenter nx k₂ - gridStep nx / 2)
          (gridCenter nx k₂ + gridStep nx / 2) := ⟨hv_left2.ge, by linarith⟩
      have hne02 : k₀ ≠ k₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [k₂] at this; omega
      have hpair : (Finset.univ.filter fun k : Fin nx ↦
          v ∈ Set.Icc (gridCenter nx k - gridStep nx / 2)
            (gridCenter nx k + gridStep nx / 2)) = {k₀, k₂} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hk
          by_contra hnot; push Not at hnot
          rcases lt_or_gt_of_ne hnot.1 with hlt0 | hgt0
          · linarith [hsep hlt0, hk.2, hv_gt]
          · have hgt2 : k₂ < k := by
              change k₂.1 < k.1
              have : k₀.1 < k.1 := hgt0
              have : k.1 ≠ k₂.1 := Fin.val_ne_of_ne hnot.2
              dsimp [k₂] at *; omega
            have hlt_k2 : v < gridCenter nx k₂ + gridStep nx / 2 := by linarith [hv_left2]
            linarith [hsep hgt2, hlt_k2, hk.1]
        · rintro (rfl | rfl); exacts [hk₀, hk₂_cc]
      rw [← Finset.sum_filter, hpair, Finset.sum_pair hne02]; norm_num

private lemma indicator_radonSpatialDomain_eq_self {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsupp : tsupport f ⊆ radonSpatialDomain) :
    Set.indicator radonSpatialDomain f = f := by
  ext x
  by_cases hx : x ∈ radonSpatialDomain
  · simp [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx,
      image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hsupp hm))]

private lemma radonFn_eq_setIntegral_Ioo {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsupp : tsupport f ⊆ radonSpatialDomain) (α u : ℝ) :
    radonFn f α u = ∫ t in Set.Ioo (-1 : ℝ) 1, f (u • radonDir α + t • radonPerp α) := by
  have hf_zero : ∀ x ∉ radonSpatialDomain, f x = 0 :=
    fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hsupp hm))
  rw [radonFn_eq_integral_lineParam, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 1
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht]
    refine hf_zero _ fun hdom ↦ ht ?_
    rw [mem_radonSpatialDomain_iff, ← sq_lt_one_iff₀ (norm_nonneg _),
      ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right] at hdom
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, norm_radonDir, norm_radonPerp, inner_radonDir_radonPerp,
      inner_radonPerp_radonDir] at hdom
    exact abs_lt.mp ((sq_lt_one_iff₀ (abs_nonneg t)).mp
      (by rw [sq_abs]; nlinarith [sq_nonneg u]))

private lemma abs_radonFn_slice_sub_le {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcont : Continuous f) (hsupp : tsupport f ⊆ radonSpatialDomain)
    {L : ℝ} (hLip : ∀ x y, |f x - f y| ≤ L * ‖x - y‖)
    (α u v : ℝ) :
    |radonFn f α u - radonFn f α v| ≤ 2 * L * |u - v| := by
  have hint_t : ∀ w : ℝ, IntegrableOn (fun t : ℝ ↦ f (w • radonDir α + t • radonPerp α))
      (Set.Ioo (-1 : ℝ) 1) volume := fun w ↦
    ((hcont.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
      |>.integrableOn_compact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).mono_set
      Set.Ioo_subset_Icc_self
  rw [radonFn_eq_setIntegral_Ioo hsupp α u, radonFn_eq_setIntegral_Ioo hsupp α v,
    ← integral_sub (hint_t u) (hint_t v), ← Real.norm_eq_abs]
  have hpt_t : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      ‖f (u • radonDir α + t • radonPerp α) - f (v • radonDir α + t • radonPerp α)‖ ≤
        L * |u - v| := fun t _ ↦ by
    rw [Real.norm_eq_abs]
    have hvec : (u • radonDir α + t • radonPerp α) - (v • radonDir α + t • radonPerp α) =
        (u - v) • radonDir α := by module
    have hnv : ‖(u • radonDir α + t • radonPerp α) - (v • radonDir α + t • radonPerp α)‖ =
        |u - v| := by
      rw [hvec, norm_smul, Real.norm_eq_abs, norm_radonDir, mul_one]
    exact (hLip _ _).trans_eq (by rw [hnv])
  refine (norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_on ((hint_t u).sub (hint_t v)).norm
      (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
      measurableSet_Ioo hpt_t).trans_eq ?_)
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - -1)]; ring

private lemma abs_radonFn_sub_radonFn_le {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcont : Continuous f) (hsupp : tsupport f ⊆ radonSpatialDomain)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, |f x - f y| ≤ L * ‖x - y‖)
    (φ φ' s s' : ℝ) (hs' : |s'| ≤ 1) :
    |radonFn f φ s - radonFn f φ' s'| ≤ 4 * (|φ - φ'| + |s - s'|) * L := by
  have hslice_eq : ∀ α u : ℝ,
      radonFn f α u = ∫ t in Set.Ioo (-1 : ℝ) 1, f (u • radonDir α + t • radonPerp α) :=
    radonFn_eq_setIntegral_Ioo hsupp
  have hint : ∀ α u : ℝ,
      IntegrableOn (fun t : ℝ ↦ f (u • radonDir α + t • radonPerp α))
        (Set.Ioo (-1 : ℝ) 1) volume := fun α u ↦
    ((hcont.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
      |>.integrableOn_compact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).mono_set
      Set.Ioo_subset_Icc_self
  rw [hslice_eq φ s, hslice_eq φ' s', ← integral_sub (hint φ s) (hint φ' s'),
    ← Real.norm_eq_abs]
  have hpt : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      ‖f (s • radonDir φ + t • radonPerp φ) - f (s' • radonDir φ' + t • radonPerp φ')‖ ≤
        2 * (|φ - φ'| + |s - s'|) * L := fun t ht ↦ by
    rw [Real.norm_eq_abs]
    have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    have hsplit_vec : (s • radonDir φ + t • radonPerp φ) -
        (s' • radonDir φ' + t • radonPerp φ') =
        (s - s') • radonDir φ + s' • (radonDir φ - radonDir φ') +
          t • (radonPerp φ - radonPerp φ') := by module
    have hnorm_vec : ‖(s • radonDir φ + t • radonPerp φ) -
        (s' • radonDir φ' + t • radonPerp φ')‖ ≤ 2 * (|φ - φ'| + |s - s'|) := by
      rw [hsplit_vec]
      have h1 : ‖(s - s') • radonDir φ‖ = |s - s'| := by
        rw [norm_smul, Real.norm_eq_abs, norm_radonDir, mul_one]
      have h2 : ‖s' • (radonDir φ - radonDir φ')‖ ≤ |φ - φ'| := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul hs' (norm_radonDir_sub_le φ φ') (norm_nonneg _)
          zero_le_one).trans_eq (one_mul _)
      have h3 : ‖t • (radonPerp φ - radonPerp φ')‖ ≤ |φ - φ'| := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul ht_abs (norm_radonPerp_sub_le φ φ') (norm_nonneg _)
          zero_le_one).trans_eq (one_mul _)
      have htri := (norm_add_le ((s - s') • radonDir φ + s' • (radonDir φ - radonDir φ'))
        (t • (radonPerp φ - radonPerp φ'))).trans
        (add_le_add_left (norm_add_le _ _) _)
      linarith [abs_nonneg (s - s')]
    exact (hLip _ _).trans ((mul_le_mul_of_nonneg_left hnorm_vec hL).trans_eq (by ring))
  have hint_c : IntegrableOn (fun _ : ℝ ↦ 2 * (|φ - φ'| + |s - s'|) * L)
      (Set.Ioo (-1 : ℝ) 1) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  refine (norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_on (hint φ s |>.sub (hint φ' s')).norm hint_c
      measurableSet_Ioo hpt).trans_eq ?_)
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - -1)]; ring

private lemma abs_radonFn_sub_radonFn_pixelProjection_le {a b : ℝ} (G : LimitedAngleGrid a b)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hcont : Continuous f) (hc : HasCompactSupport f)
    (hsupp : tsupport f ⊆ radonSpatialDomain)
    {L M : ℝ} (hL : 0 ≤ L) (hM : ∀ x, |f x| ≤ M) (hLip : ∀ x y, |f x - f y| ≤ L * ‖x - y‖)
    (q : Fin G.nphi) (p : Fin G.ns) :
    |radonFn f (G.phi q) (G.detectorCenter p) -
      radonFn (pixelProjection G.nx f) (G.phi q) (G.detectorCenter p)| ≤
      4 * G.deltaX * L := by
  let φ := G.phi q; let s := G.detectorCenter p
  let μ := (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (radonLine φ s)
  have hδx : 0 < G.deltaX := G.deltaX_pos
  have hf_zero : ∀ x ∉ radonSpatialDomain, f x = 0 :=
    fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hsupp hm))
  have hf_int : Integrable f volume := hcont.integrable_of_hasCompactSupport hc
  let avg : Fin G.nx → Fin G.nx → ℝ :=
    fun i j ↦ (1 / gridStep G.nx ^ 2) * ∫ y in pixelSquare G.nx i j, f y
  have havg_diff : ∀ (i j : Fin G.nx) {x : EuclideanSpace ℝ (Fin 2)},
      x ∈ pixelSquare G.nx i j → |f x - avg i j| ≤ Real.sqrt 2 * G.deltaX * L := by
    intro i j x hx
    have hvol_pos : 0 < gridStep G.nx ^ 2 := sq_pos_of_pos (gridStep_pos G.nx_pos)
    have hne1 : gridStep G.nx ≠ 0 := (gridStep_pos G.nx_pos).ne'
    have hvol_lt : volume (pixelSquare G.nx i j) < ⊤ := by
      rw [volume_pixelSquare G.nx_pos]; exact ENNReal.ofReal_lt_top
    have hfx_eq : f x = (1 / gridStep G.nx ^ 2) *
        ∫ _y in pixelSquare G.nx i j, f x := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_pixelSquare G.nx_pos,
        ENNReal.toReal_ofReal hvol_pos.le]
      field_simp
    dsimp only [avg]
    rw [hfx_eq, ← mul_sub, ← integral_sub (integrableOn_const (hs := hvol_lt.ne))
      hf_int.integrableOn, abs_mul, abs_of_pos (by positivity : 0 < 1 / gridStep G.nx ^ 2),
      ← Real.norm_eq_abs]
    have hpt_sq : ∀ y ∈ pixelSquare G.nx i j,
        ‖f x - f y‖ ≤ Real.sqrt 2 * G.deltaX * L := fun y hy ↦ by
      rw [Real.norm_eq_abs]
      have hx_c : ‖x - pixelCenter G.nx i j‖ ≤ G.deltaX / Real.sqrt 2 := by
        rw [LimitedAngleGrid.deltaX_def]; exact norm_sub_pixelCenter_le G.nx_pos i j hx
      have hy_c : ‖pixelCenter G.nx i j - y‖ ≤ G.deltaX / Real.sqrt 2 := by
        rw [norm_sub_rev, LimitedAngleGrid.deltaX_def]
        exact norm_sub_pixelCenter_le G.nx_pos i j hy
      have hxy : ‖x - y‖ ≤ Real.sqrt 2 * G.deltaX := by
        have htri := norm_sub_le_norm_sub_add_norm_sub x (pixelCenter G.nx i j) y
        have hsum_d : G.deltaX / Real.sqrt 2 + G.deltaX / Real.sqrt 2 =
            Real.sqrt 2 * G.deltaX := by
          have hs2 : Real.sqrt 2 ≠ 0 := by positivity
          field_simp; rw [Real.sq_sqrt zero_le_two]; ring
        linarith
      exact (hLip x y).trans ((mul_le_mul_of_nonneg_left hxy hL).trans_eq (by ring))
    have hint_diff : IntegrableOn (fun y ↦ f x - f y) (pixelSquare G.nx i j) volume :=
      (integrableOn_const (hs := hvol_lt.ne)).sub hf_int.integrableOn
    have hint_bnd : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦
        Real.sqrt 2 * G.deltaX * L) (pixelSquare G.nx i j) volume :=
      integrableOn_const (hs := hvol_lt.ne)
    refine (mul_le_mul_of_nonneg_left
      ((norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on hint_diff.norm hint_bnd (measurableSet_pixelSquare G.nx i j) hpt_sq))
      (by positivity)).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_pixelSquare G.nx_pos,
      ENNReal.toReal_ofReal hvol_pos.le]
    field_simp
  let C : Set (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹'
      {v : Fin 2 → ℝ | v 0 ∈ gridNodesSet G.nx ∧ v 1 ∈ gridNodesSet G.nx}
  have hgn_fin : (gridNodesSet G.nx).Finite := Set.finite_range _
  have hC_fin : C.Finite := by
    let e2 : (Fin 2 → ℝ) ≃ ℝ × ℝ := MeasurableEquiv.finTwoArrow.toEquiv
    have hsub : {v : Fin 2 → ℝ | v 0 ∈ gridNodesSet G.nx ∧ v 1 ∈ gridNodesSet G.nx} =
        e2 ⁻¹' (gridNodesSet G.nx ×ˢ gridNodesSet G.nx) := by
      ext v; rfl
    dsimp only [C]; rw [hsub]
    exact ((hgn_fin.prod hgn_fin).preimage e2.injective.injOn).preimage
      (EuclideanSpace.equiv (Fin 2) ℝ).injective.injOn
  have hae_notC : ∀ᵐ x ∂μ, x ∉ C := by
    rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq]
    rw [Measure.restrict_apply hC_fin.measurableSet, Set.inter_comm,
      hausdorffMeasure_radonLine_inter]
    exact (hC_fin.preimage (isometry_radonLineParam φ s).injective.injOn).measure_zero volume
  have hint_fu : ∀ i j : Fin G.nx, Integrable (fun x ↦ f x * pixelBasis G.nx i j x) μ :=
    fun i j ↦ by
      have hmul_comm : (fun x ↦ f x * pixelBasis G.nx i j x) =
          fun x ↦ f x * pixelBasis G.nx i j x := rfl
      exact (integrableOn_pixelBasis_radonLine G.nx_pos i j φ s).integrable.bdd_mul (c := M)
        hcont.measurable.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)
  have hint_au : ∀ i j : Fin G.nx, Integrable (fun x ↦ avg i j * pixelBasis G.nx i j x) μ :=
    fun i j ↦ (integrableOn_pixelBasis_radonLine G.nx_pos i j φ s).integrable.const_mul _
  have hae_f_sum : f =ᵐ[μ]
      fun x ↦ ∑ i : Fin G.nx, ∑ j : Fin G.nx, f x * pixelBasis G.nx i j x := by
    filter_upwards [hae_notC] with x hxC
    by_cases hx_dom : x ∈ radonSpatialDomain
    · have hlt1 : ‖x‖ < 1 := (mem_radonSpatialDomain_iff x).mp hx_dom
      have hx0 : x.ofLp 0 ∈ Set.Ioo (-1 : ℝ) 1 := by
        refine abs_lt.mp ?_
        rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le x 0).trans_lt hlt1
      have hx1 : x.ofLp 1 ∈ Set.Ioo (-1 : ℝ) 1 := by
        refine abs_lt.mp ?_
        rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le x 1).trans_lt hlt1
      have hnc : ¬ (x.ofLp 0 ∈ gridNodesSet G.nx ∧ x.ofLp 1 ∈ gridNodesSet G.nx) := hxC
      simp_rw [← Finset.mul_sum, pixelBasis_eq_box1DOpen_mul _ _ hnc, ← Finset.sum_mul_sum]
      rw [sum_box1DOpen_eq_one_of_mem_Ioo G.nx_pos hx0,
        sum_box1DOpen_eq_one_of_mem_Ioo G.nx_pos hx1, mul_one, mul_one]
    · simp [hf_zero x hx_dom]
  have hradon_f : radonFn f φ s =
      ∑ i : Fin G.nx, ∑ j : Fin G.nx, ∫ x, f x * pixelBasis G.nx i j x ∂μ := by
    rw [radonFn_apply, integral_congr_ae hae_f_sum,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_fu i j]
    exact Finset.sum_congr rfl fun i _ ↦
      integral_finsetSum _ fun j _ ↦ hint_fu i j
  have hradon_proj : radonFn (pixelProjection G.nx f) φ s =
      ∑ i : Fin G.nx, ∑ j : Fin G.nx, ∫ x, avg i j * pixelBasis G.nx i j x ∂μ := by
    rw [radonFn_apply]
    simp only [pixelProjection_apply]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_au i j]
    exact Finset.sum_congr rfl fun i _ ↦
      integral_finsetSum _ fun j _ ↦ hint_au i j
  rw [hradon_f, hradon_proj, ← Finset.sum_sub_distrib]
  have hinner_sub : ∀ i : Fin G.nx,
      (∑ j : Fin G.nx, ∫ x, f x * pixelBasis G.nx i j x ∂μ) -
        (∑ j : Fin G.nx, ∫ x, avg i j * pixelBasis G.nx i j x ∂μ) =
        ∑ j : Fin G.nx, ∫ x, (f x - avg i j) * pixelBasis G.nx i j x ∂μ := fun i ↦ by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_sub (hint_fu i j) (hint_au i j)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
  simp_rw [hinner_sub]
  have hterm_le : ∀ i j : Fin G.nx,
      |∫ x, (f x - avg i j) * pixelBasis G.nx i j x ∂μ| ≤
        (Real.sqrt 2 * G.deltaX * L) *
          (G.deltaX ^ 2 * rayWeight G.deltaX φ (⟪pixelCenter G.nx i j, radonDir φ⟫_ℝ - s)) := by
    intro i j
    have hu_nn : ∀ x, 0 ≤ pixelBasis G.nx i j x := fun x ↦ by
      by_cases hx : x ∈ pixelSquare G.nx i j
      · by_cases hf : x ∈ frontier (pixelSquare G.nx i j)
        · rw [pixelBasis_of_mem_frontier G.nx i j hf]; norm_num
        · have hx_int : x ∈ interior (pixelSquare G.nx i j) := by
            by_contra hni
            exact hf ⟨(isClosed_pixelSquare G.nx i j).closure_eq.symm ▸ hx, hni⟩
          rw [pixelBasis_of_mem_interior G.nx i j hx_int]
          norm_num
      · rw [pixelBasis_of_notMem G.nx i j hx]
    have hpt : ∀ x, ‖(f x - avg i j) * pixelBasis G.nx i j x‖ ≤
        (Real.sqrt 2 * G.deltaX * L) * pixelBasis G.nx i j x := fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu_nn x)]
      by_cases hx : x ∈ pixelSquare G.nx i j
      · exact mul_le_mul_of_nonneg_right (havg_diff i j hx) (hu_nn x)
      · rw [pixelBasis_of_notMem G.nx i j hx, mul_zero, mul_zero]
    have hint_diff_ij : Integrable (fun x ↦ (f x - avg i j) * pixelBasis G.nx i j x) μ := by
      have heq : (fun x ↦ (f x - avg i j) * pixelBasis G.nx i j x) =
          fun x ↦ f x * pixelBasis G.nx i j x - avg i j * pixelBasis G.nx i j x := by
        ext x; ring
      rw [heq]; exact (hint_fu i j).sub (hint_au i j)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono hint_diff_ij.norm
        ((integrableOn_pixelBasis_radonLine G.nx_pos i j φ s).integrable.const_mul _) hpt).trans_eq
        ?_)
    rw [integral_const_mul, ← radonFn_apply, radonFn_pixelBasis_eq G.nx_pos i j φ s,
      ← LimitedAngleGrid.deltaX_def]
  calc
    |∑ i : Fin G.nx, ∑ j : Fin G.nx, ∫ x, (f x - avg i j) * pixelBasis G.nx i j x ∂μ|
      ≤ ∑ i : Fin G.nx, ∑ j : Fin G.nx,
          |∫ x, (f x - avg i j) * pixelBasis G.nx i j x ∂μ| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin G.nx, ∑ j : Fin G.nx,
          (Real.sqrt 2 * G.deltaX * L) *
            (G.deltaX ^ 2 * rayWeight G.deltaX φ (⟪pixelCenter G.nx i j, radonDir φ⟫_ℝ - s)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le i j
    _ = (Real.sqrt 2 * G.deltaX * L * G.deltaX ^ 2) *
          ∑ i : Fin G.nx, ∑ j : Fin G.nx,
            rayWeight G.deltaX φ (⟪pixelCenter G.nx i j, radonDir φ⟫_ℝ - s) := by
        simp_rw [← Finset.mul_sum]; ring
    _ ≤ (Real.sqrt 2 * G.deltaX * L * G.deltaX ^ 2) * (Real.sqrt 8 / G.deltaX ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_rayWeight_pixelCenter_le G q p) (by positivity)
    _ = 4 * G.deltaX * L := by
        have hs8 : Real.sqrt 2 * Real.sqrt 8 = 4 := by
          rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]
          calc
            Real.sqrt 2 * (2 * Real.sqrt 2) = 2 * (Real.sqrt 2 * Real.sqrt 2) := by ring
            _ = 4 := by rw [Real.mul_self_sqrt zero_le_two]; norm_num
        calc
          (Real.sqrt 2 * G.deltaX * L * G.deltaX ^ 2) * (Real.sqrt 8 / G.deltaX ^ 2)
            = (Real.sqrt 2 * Real.sqrt 8) * G.deltaX * L * (G.deltaX ^ 2 / G.deltaX ^ 2) := by ring
          _ = 4 * G.deltaX * L := by rw [hs8, div_self (sq_pos_of_pos hδx).ne', mul_one]

/-- Pointwise smooth forward error bound for the ray-driven Radon transform on any sinogram cell
$\Phi_q \times S_p$ (Eq. (20)):
$|R f(\phi, s) - (\mathcal{R}_\delta^{\mathrm{rd}} f)(\phi, s)| \le 4 (\delta_x + \delta_\phi +
\delta_s) L$. -/
theorem abs_radonFn_sub_rayRadonFn_le_on_sinogramCell {a b : ℝ} (G : LimitedAngleGrid a b)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hcont : Continuous f) (hc : HasCompactSupport f)
    (hsupp : tsupport f ⊆ radonSpatialDomain)
    {L M : ℝ} (hL : 0 ≤ L) (hM : ∀ x, |f x| ≤ M) (hLip : ∀ x y, |f x - f y| ≤ L * ‖x - y‖)
    {q : Fin G.nphi} {p : Fin G.ns} {φ s : ℝ} (hmem : (φ, s) ∈ G.sinogramCell q p) :
    |radonFn f φ s - rayRadonFn G f (φ, s)| ≤
      4 * (G.deltaX + G.deltaPhi + G.deltaS) * L := by
  rcases (G.mem_sinogramCell_iff q p (φ, s)).mp hmem with ⟨hφ_cell, hs_cell⟩
  have hind : Set.indicator radonSpatialDomain f = f := indicator_radonSpatialDomain_eq_self hsupp
  rw [rayRadonFn_eq_radonFn_pixelProjection G f hmem, hind]
  have hs_p : |G.detectorCenter p| ≤ 1 := by
    rw [LimitedAngleGrid.detectorCenter_def]
    rcases gridCenter_mem_Icc G.ns_pos p with ⟨hl, hr⟩
    exact abs_le.mpr ⟨hl, hr⟩
  have h1 := abs_radonFn_sub_radonFn_le hcont hsupp hL hLip φ (G.phi q) s (G.detectorCenter p) hs_p
  have h2 := abs_radonFn_sub_radonFn_pixelProjection_le G hcont hc hsupp hL hM hLip q p
  have hφ_le : |φ - G.phi q| ≤ G.deltaPhi :=
    (G.abs_sub_phi_le_angleCellLength hφ_cell).trans (G.angleCellLength_le_deltaPhi q)
  have hs_le : |s - G.detectorCenter p| ≤ G.deltaS :=
    (G.abs_sub_detectorCenter_le hs_cell).trans (by linarith [G.deltaS_pos])
  have htri : |radonFn f φ s - radonFn (pixelProjection G.nx f) (G.phi q) (G.detectorCenter p)| ≤
      |radonFn f φ s - radonFn f (G.phi q) (G.detectorCenter p)| +
        |radonFn f (G.phi q) (G.detectorCenter p) -
          radonFn (pixelProjection G.nx f) (G.phi q) (G.detectorCenter p)| := by
    simpa only [sub_add_sub_cancel] using
      abs_add_le (radonFn f φ s - radonFn f (G.phi q) (G.detectorCenter p))
        (radonFn f (G.phi q) (G.detectorCenter p) -
          radonFn (pixelProjection G.nx f) (G.phi q) (G.detectorCenter p))
  nlinarith

/-- Pointwise smooth forward error bound for the sparse-angle ray-driven Radon transform on
$S_p \cap (-1, 1)$ (no $\delta_\phi$ dependence):
$|R f(\phi_q, s) - (\mathcal{R}_{\delta, \mathbb{F}}^{\mathrm{rd}} f)(\phi_q, s)| \le
4 (\delta_x + \delta_s) L$. -/
theorem abs_radonFn_sub_sparseRayRadonFn_le {F : SparseAngleSet} (G : SparseAngleGrid F)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hcont : Continuous f) (hc : HasCompactSupport f)
    (hsupp : tsupport f ⊆ radonSpatialDomain)
    {L M : ℝ} (hL : 0 ≤ L) (hM : ∀ x, |f x| ≤ M) (hLip : ∀ x y, |f x - f y| ≤ L * ‖x - y‖)
    (q : Fin F.nphi) {p : Fin G.toSinogramGrid.ns} {s : ℝ}
    (hs : s ∈ G.toSinogramGrid.detectorCell p ∩ Set.Ioo (-1) 1) :
    |radonFn f (F.phi q) s - sparseRayRadonFn G f (F.phi q, s)| ≤
      4 * (G.toSinogramGrid.deltaX + G.toSinogramGrid.deltaS) * L := by
  let G₀ := G.toSinogramGrid
  have hind : Set.indicator radonSpatialDomain f = f := indicator_radonSpatialDomain_eq_self hsupp
  have hex := sparseRayRadonFn_eq_radonFn_pixelProjection G f q (p := p) hs
  rw [hex, hind]
  have hs_p : |G₀.detectorCenter p| ≤ 1 := by
    rw [LimitedAngleGrid.detectorCenter_def]
    rcases gridCenter_mem_Icc G₀.ns_pos p with ⟨hl, hr⟩
    exact abs_le.mpr ⟨hl, hr⟩
  have h1 := abs_radonFn_sub_radonFn_le hcont hsupp hL hLip (F.phi q) (F.phi q) s
    (G₀.detectorCenter p) hs_p
  rw [sub_self, abs_zero, zero_add] at h1
  have h2 := abs_radonFn_sub_radonFn_pixelProjection_le G₀ hcont hc hsupp hL hM hLip q p
  have hs_le : |s - G₀.detectorCenter p| ≤ G₀.deltaS :=
    (G₀.abs_sub_detectorCenter_le hs.1).trans (by linarith [G₀.deltaS_pos])
  have htri := abs_add_le
    (radonFn f (F.phi q) s - radonFn f (F.phi q) (G₀.detectorCenter p))
    (radonFn f (F.phi q) (G₀.detectorCenter p) -
      radonFn (pixelProjection G.nx f) (F.phi q) (G₀.detectorCenter p))
  rw [sub_add_sub_cancel] at htri
  change |radonFn f (F.phi q) (G₀.detectorCenter p) -
    radonFn (pixelProjection G.nx f) (F.phi q) (G₀.detectorCenter p)| ≤ 4 * G₀.deltaX * L at h2
  nlinarith

private lemma convRadonCubeFn_sinogramCell_eval {a b : ℝ} (G : LimitedAngleGrid a b)
    (ω : ℝ → ℝ → ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) {q : Fin G.nphi} {p : Fin G.ns}
    {ps : ℝ × ℝ} (hps : ps ∈ G.sinogramCell q p) :
    convRadonCubeFn G ω f ps =
      ∑ i : Fin G.nx, ∑ j : Fin G.nx,
        ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) *
          ∫ x in pixelSquare G.nx i j, f x := by
  rw [convRadonCubeFn_apply, Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single p]
    · rw [LimitedAngleGrid.sinogramBasis_apply, Set.indicator_of_mem hps, Pi.one_apply, one_mul]
    · intro p' _ hp'
      have hnot : ps ∉ G.sinogramCell q p' := fun h ↦
        Set.disjoint_left.mp (G.pairwise_disjoint_detectorCell hp'.symm)
          ((G.mem_sinogramCell_iff q p ps).mp hps).2
          ((G.mem_sinogramCell_iff q p' ps).mp h).2
      rw [LimitedAngleGrid.sinogramBasis_apply, Set.indicator_of_notMem hnot, zero_mul]
    · intro hp0; exact absurd (Finset.mem_univ p) hp0
  · intro q' _ hq'
    refine Finset.sum_eq_zero fun p' _ ↦ ?_
    have hnot : ps ∉ G.sinogramCell q' p' := fun h ↦
      Set.disjoint_left.mp (G.pairwise_disjoint_angleCell hq'.symm)
        ((G.mem_sinogramCell_iff q p ps).mp hps).1
        ((G.mem_sinogramCell_iff q' p' ps).mp h).1
    rw [LimitedAngleGrid.sinogramBasis_apply, Set.indicator_of_notMem hnot, zero_mul]
  · intro hq0; exact absurd (Finset.mem_univ q) hq0

private lemma integral_limitedRadonCLM_sub_sq_eq {a b : ℝ} (hab : a ≤ b)
    {u : ImageL2} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hind_u : Set.indicator radonSpatialDomain (u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume] f)
    {T : LimitedSinogramL2 a b} {discFn : ℝ × ℝ → ℝ}
    (hT : (T : ℝ × ℝ → ℝ) =ᵐ[volume.restrict (limitedSinogramDomain a b)] discFn) :
    ‖limitedRadonCLM a b hab u - T‖ ^ 2 =
      ∫ φ in Set.Ico a b, ∫ s in Set.Ioo (-1 : ℝ) 1,
        (radonFn f φ s - discFn (φ, s)) ^ 2 ∧
    Integrable (fun φ ↦ ∫ s in Set.Ioo (-1 : ℝ) 1, (radonFn f φ s - discFn (φ, s)) ^ 2)
      (volume.restrict (Set.Ico a b)) := by
  let W := limitedRadonCLM a b hab u - T
  have hm_eq : volume.restrict (limitedSinogramDomain a b) =
      (volume.restrict (Set.Ico a b)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
    rw [limitedSinogramDomain_def, Measure.volume_eq_prod, Measure.prod_restrict]
  have hint_W : Integrable (fun ps : ℝ × ℝ ↦ (W ps) ^ 2)
      ((volume.restrict (Set.Ico a b)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 1))) := by
    rw [← hm_eq]
    exact (memLp_two_iff_integrable_sq (Lp.memLp W).aestronglyMeasurable).mp (Lp.memLp W)
  have hae_prod : (fun ps : ℝ × ℝ ↦ (W ps) ^ 2)
      =ᵐ[(volume.restrict (Set.Ico a b)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 1))]
      fun ps ↦ (radonFn (Set.indicator radonSpatialDomain u) ps.1 ps.2 - discFn ps) ^ 2 := by
    rw [← hm_eq]
    filter_upwards [Lp.coeFn_sub (limitedRadonCLM a b hab u) T,
      coeFn_limitedRadonCLM a b hab u, hT] with ps hsub hc1 hc2
    rw [hsub, Pi.sub_apply, hc1, hc2]
  have hae_slice : (fun φ ↦ ∫ s in Set.Ioo (-1 : ℝ) 1, (W (φ, s)) ^ 2)
      =ᵐ[volume.restrict (Set.Ico a b)]
      fun φ ↦ ∫ s in Set.Ioo (-1 : ℝ) 1, (radonFn f φ s - discFn (φ, s)) ^ 2 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hae_prod] with φ hφ
    have hae_s : (fun s ↦ (W (φ, s)) ^ 2) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        fun s ↦ (radonFn f φ s - discFn (φ, s)) ^ 2 := by
      filter_upwards [hφ, ae_restrict_of_ae (radonFn_congr_ae hind_u φ)] with s hs1 hs2
      exact hs1.trans (by rw [hs2])
    exact integral_congr_ae hae_s
  let wf : ℝ × ℝ → ℝ := fun ps ↦ (W ps) ^ 2
  have hnorm_W : ‖W‖ ^ 2 = ∫ ps, wf ps ∂(volume.restrict (limitedSinogramDomain a b)) :=
    norm_sq_eq_integral_sq W
  refine ⟨?_, hint_W.integral_prod_left.congr hae_slice⟩
  change ‖W‖ ^ 2 = _
  rw [hnorm_W, hm_eq, integral_prod wf hint_W]
  exact integral_congr_ae hae_slice

private lemma indicator_toLp_ae_eq_of_tsupport_subset {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsupp : tsupport f ⊆ radonSpatialDomain)
    (hf_mem : MemLp f 2 (volume.restrict radonSpatialDomain)) :
    Set.indicator radonSpatialDomain (hf_mem.toLp f : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume] Set.indicator radonSpatialDomain f ∧
    Set.indicator radonSpatialDomain (hf_mem.toLp f : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume] f := by
  have hind_f : Set.indicator radonSpatialDomain f = f :=
    indicator_radonSpatialDomain_eq_self hsupp
  have hind_u_ind :
      Set.indicator radonSpatialDomain (hf_mem.toLp f : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume] Set.indicator radonSpatialDomain f :=
    (ae_eq_restrict_iff_indicator_ae_eq measurableSet_radonSpatialDomain).mp hf_mem.coeFn_toLp
  exact ⟨hind_u_ind, hind_u_ind.trans (Filter.Eventually.of_forall (congrFun hind_f))⟩

/-- Quantitative $L^2(\mathcal{S}_{\mathcal{A}})$ error bound for `rayRadonCLM` on smooth compactly
supported inputs in $C_c^\infty(\Omega)$. -/
theorem norm_limitedRadonCLM_sub_rayRadonCLM_le {a b : ℝ} (G : LimitedAngleGrid a b)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hcont : Continuous f) (hc : HasCompactSupport f)
    (hsupp : tsupport f ⊆ radonSpatialDomain)
    (hf_mem : MemLp f 2 (volume.restrict radonSpatialDomain))
    {L M : ℝ} (hL : 0 ≤ L) (hM : ∀ x, |f x| ≤ M) (hLip : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) :
    ‖limitedRadonCLM a b G.hab.le (hf_mem.toLp f) - rayRadonCLM G (hf_mem.toLp f)‖ ≤
      Real.sqrt (2 * (b - a)) * (4 * (G.deltaX + G.deltaPhi + G.deltaS) * L) := by
  let u := hf_mem.toLp f
  have hδx : 0 < G.deltaX := G.deltaX_pos
  have hδs : 0 < G.deltaS := G.deltaS_pos
  have hδφ : 0 < G.deltaPhi := G.deltaPhi_pos
  have hhab : 0 ≤ b - a := sub_nonneg.mpr G.hab.le
  let B := 4 * (G.deltaX + G.deltaPhi + G.deltaS) * L
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rcases indicator_toLp_ae_eq_of_tsupport_subset hsupp hf_mem with ⟨hind_u_ind, hind_u⟩
  have hray_eq : rayRadonFn G u = rayRadonFn G f := by
    ext ps
    rw [rayRadonFn_apply, rayRadonFn_apply, convRadonFn_apply, convRadonFn_apply,
      convRadonCubeFn_apply, convRadonCubeFn_apply]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; exact integral_congr_ae (ae_restrict_of_ae hind_u_ind)
  have hT_ae : (rayRadonCLM G u : ℝ × ℝ → ℝ)
      =ᵐ[volume.restrict (limitedSinogramDomain a b)] rayRadonFn G f :=
    hray_eq ▸ coeFn_rayRadonCLM G u
  rcases integral_limitedRadonCLM_sub_sq_eq G.hab.le hind_u hT_ae with ⟨hsq_eq, hint_phi⟩
  rw [hsq_eq]
  have hae_phi_le : (fun φ ↦ ∫ s in Set.Ioo (-1 : ℝ) 1, (radonFn f φ s - rayRadonFn G f (φ, s)) ^ 2)
      ≤ᵐ[volume.restrict (Set.Ico a b)] fun _ ↦ 2 * B ^ 2 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ico : MeasurableSet (Set.Ico a b))]
      with φ hφIco
    by_cases hint_s : IntegrableOn (fun s ↦ (radonFn f φ s - rayRadonFn G f (φ, s)) ^ 2)
        (Set.Ioo (-1 : ℝ) 1) volume
    · rcases Set.mem_iUnion.mp (G.iUnion_angleCell.symm ▸ hφIco) with ⟨q, hq⟩
      have hpt_s : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
          (radonFn f φ s - rayRadonFn G f (φ, s)) ^ 2 ≤ B ^ 2 := fun s hsIoo ↦ by
        rcases Set.mem_iUnion.mp (G.iUnion_detectorCell.symm ▸ Set.Ioo_subset_Ico_self hsIoo)
          with ⟨p, hp⟩
        have hm : (φ, s) ∈ G.sinogramCell q p := (G.mem_sinogramCell_iff q p _).mpr ⟨hq, hp⟩
        rw [← sq_abs]
        exact sq_le_sq₀ (abs_nonneg _) hB |>.mpr
          (abs_radonFn_sub_rayRadonFn_le_on_sinogramCell G hcont hc hsupp hL hM hLip hm)
      refine (setIntegral_mono_on hint_s
        (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
        measurableSet_Ioo hpt_s).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - -1)]; ring
    · rw [integral_undef hint_s]; positivity
  refine (integral_mono_ae hint_phi
    (integrableOn_const (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne))
    hae_phi_le).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ico,
    ENNReal.toReal_ofReal hhab]
  have hsq2 : Real.sqrt (2 * (b - a)) ^ 2 = 2 * (b - a) := Real.sq_sqrt (by positivity)
  change (b - a) * (2 * B ^ 2) = (Real.sqrt (2 * (b - a)) * B) ^ 2
  rw [mul_pow (Real.sqrt (2 * (b - a))) B, hsq2]; ring

/-- Quantitative $L^2(\mathcal{S}_{\mathbb{F}})$ error bound for `sparseRayRadonCLM` on smooth
compactly supported inputs in $C_c^\infty(\Omega)$ (no $\delta_\phi$ dependence). -/
theorem norm_sparseRadonCLM_sub_sparseRayRadonCLM_le {F : SparseAngleSet} (G : SparseAngleGrid F)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hcont : Continuous f) (hc : HasCompactSupport f)
    (hsupp : tsupport f ⊆ radonSpatialDomain)
    (hf_mem : MemLp f 2 (volume.restrict radonSpatialDomain))
    {L M : ℝ} (hL : 0 ≤ L) (hM : ∀ x, |f x| ≤ M) (hLip : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) :
    ‖sparseRadonCLM F (hf_mem.toLp f) - sparseRayRadonCLM G (hf_mem.toLp f)‖ ≤
      Real.sqrt (2 * Real.pi) *
        (4 * (G.toSinogramGrid.deltaX + G.toSinogramGrid.deltaS) * L) := by
  let u := hf_mem.toLp f
  let G₀ := G.toSinogramGrid
  have hδx : 0 < G₀.deltaX := G₀.deltaX_pos
  have hδs : 0 < G₀.deltaS := G₀.deltaS_pos
  let B := 4 * (G₀.deltaX + G₀.deltaS) * L
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_eq_integral_sq]
  rcases indicator_toLp_ae_eq_of_tsupport_subset hsupp hf_mem with ⟨hind_u_ind, hind_u⟩
  have hray_eq : sparseRayRadonFn G u = sparseRayRadonFn G f := by
    ext ps
    rw [sparseRayRadonFn_apply, sparseRayRadonFn_apply, sparseConvRadonFn_apply,
      sparseConvRadonFn_apply]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; exact integral_congr_ae (ae_restrict_of_ae hind_u_ind)
  have hint_lhs : Integrable (fun ps ↦
      ((sparseRadonCLM F u - sparseRayRadonCLM G u : SparseSinogramL2 F) ps) ^ 2)
      (sparseSinogramMeasure F) :=
    (memLp_two_iff_integrable_sq (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
  have hae_fn : (fun ps ↦
      ((sparseRadonCLM F u - sparseRayRadonCLM G u : SparseSinogramL2 F) ps) ^ 2)
      =ᵐ[sparseSinogramMeasure F]
      fun ps ↦ (sparseRadonFn F u ps - sparseRayRadonFn G f ps) ^ 2 := by
    filter_upwards [Lp.coeFn_sub (sparseRadonCLM F u) (sparseRayRadonCLM G u),
      coeFn_sparseRadonCLM F u, coeFn_sparseRayRadonCLM G u] with ps hsub hc1 hc2
    rw [hsub, Pi.sub_apply, hc1, hc2, hray_eq]
  have hint_fn : Integrable (fun ps ↦ (sparseRadonFn F u ps - sparseRayRadonFn G f ps) ^ 2)
      (sparseSinogramMeasure F) := hint_lhs.congr hae_fn
  rw [integral_congr_ae hae_fn, integral_sparseSinogramMeasure F hint_fn]
  simp only [smul_eq_mul]
  have hslice_le : ∀ q : Fin F.nphi,
      ∫ s in Set.Ioo (-1 : ℝ) 1,
        (sparseRadonFn F u (F.phi q, s) - sparseRayRadonFn G f (F.phi q, s)) ^ 2 ≤
      2 * B ^ 2 := fun q ↦ by
    by_cases hint_q : IntegrableOn (fun s ↦
        (sparseRadonFn F u (F.phi q, s) - sparseRayRadonFn G f (F.phi q, s)) ^ 2)
        (Set.Ioo (-1 : ℝ) 1) volume
    · have hrad_q : (fun s ↦ radonFn (Set.indicator radonSpatialDomain u) (F.phi q) s)
          =ᵐ[volume] fun s ↦ radonFn f (F.phi q) s :=
        radonFn_congr_ae hind_u (F.phi q)
      have hae_q : (fun s ↦
          (sparseRadonFn F u (F.phi q, s) - sparseRayRadonFn G f (F.phi q, s)) ^ 2)
          ≤ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] fun _ ↦ B ^ 2 := by
        filter_upwards [ae_restrict_of_ae hrad_q,
          ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo (-1 : ℝ) 1))]
          with s hrad hsIoo
        rw [sparseRadonFn_phi_eq F u q hsIoo, hrad, ← sq_abs]
        have hs_u : s ∈ ⋃ p : Fin G₀.ns, G₀.detectorCell p :=
          G₀.iUnion_detectorCell.symm ▸ Set.Ioo_subset_Ico_self hsIoo
        rcases Set.mem_iUnion.mp hs_u with ⟨p, hp⟩
        exact sq_le_sq₀ (abs_nonneg _) hB |>.mpr
          (abs_radonFn_sub_sparseRayRadonFn_le G hcont hc hsupp hL hM hLip q ⟨hp, hsIoo⟩)
      refine (integral_mono_ae hint_q
        (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
        hae_q).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - -1)]; ring
    · rw [integral_undef hint_q]; positivity
  calc
    (∑ q : Fin F.nphi, F.angleCellLength q *
        ∫ s in Set.Ioo (-1 : ℝ) 1,
          (sparseRadonFn F u (F.phi q, s) - sparseRayRadonFn G f (F.phi q, s)) ^ 2)
      ≤ ∑ q : Fin F.nphi, F.angleCellLength q * (2 * B ^ 2) :=
        Finset.sum_le_sum fun q _ ↦
          mul_le_mul_of_nonneg_left (hslice_le q) (F.angleCellLength_pos q).le
    _ = (Real.sqrt (2 * Real.pi) * B) ^ 2 := by
        rw [← Finset.sum_mul, F.sum_angleCellLength]
        have hsq2 : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
        change Real.pi * (2 * B ^ 2) = (Real.sqrt (2 * Real.pi) * B) ^ 2
        rw [mul_pow (Real.sqrt (2 * Real.pi)) B, hsq2]; ring

end RayForwardSmoothError

section PixelForwardSmoothError

/-- Lipschitz bound on the $L^2((-1, 1))$ slice modulus of continuity of $R f(\phi, \cdot)$ for
smooth $f$ supported in $\Omega$ (Eq. (28)):
$M_{R f(\phi, \cdot)}(z) \le \sqrt{8} L |z|$. -/
theorem sliceModulus_radonFn_le {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcont : Continuous f) (hsupp : tsupport f ⊆ radonSpatialDomain)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, |f x - f y| ≤ L * ‖x - y‖)
    (φ z : ℝ) :
    sliceModulus (radonFn f φ) z ≤ Real.sqrt 8 * L * |z| := by
  have hpt_s : ∀ s : ℝ, |radonFn f φ (s + z) - radonFn f φ s| ≤ 2 * L * |z| := fun s ↦ by
    simpa only [add_sub_cancel_left] using
      abs_radonFn_slice_sub_le hcont hsupp hLip φ (s + z) s
  rw [sliceModulus_apply]
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
  rw [Real.sq_sqrt (sliceModulusSq_nonneg _ _), sliceModulusSq_apply]
  by_cases hint_s : IntegrableOn (fun s ↦ (radonFn f φ (s + z) - radonFn f φ s) ^ 2)
      (Set.Ioo (-1 : ℝ) 1) volume
  · refine (setIntegral_mono_on hint_s
      (integrableOn_const (C := (2 * L * |z|) ^ 2)
        (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
      measurableSet_Ioo fun s _ ↦ ?_).trans_eq ?_
    · rw [← sq_abs]
      exact sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr (hpt_s s)
    · rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - -1)]
      have hs8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
      calc
        (1 - -1) * (2 * L * |z|) ^ 2 = 8 * L ^ 2 * |z| ^ 2 := by ring
        _ = Real.sqrt 8 ^ 2 * L ^ 2 * |z| ^ 2 := by rw [hs8]
        _ = (Real.sqrt 8 * L * |z|) ^ 2 := by ring
  · rw [integral_undef hint_s]; positivity

/-- Smooth fixed-angle slice $L^2((-1, 1))$ error bound for `pixelRadonFn` (Eq. (29)). -/
theorem pixelRadon_smooth_slice_l2_error_le {a b : ℝ} (G : LimitedAngleGrid a b)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hcont : Continuous f) (hc : HasCompactSupport f)
    (hsupp : tsupport f ⊆ radonSpatialDomain)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, |f x - f y| ≤ L * ‖x - y‖)
    (q : Fin G.nphi) :
    Real.sqrt (∫ s in Set.Ioo (-1 : ℝ) 1,
      (radonFn f (G.phi q) s - pixelRadonFn G f (G.phi q, s)) ^ 2) ≤
      4 * (3 * Real.sqrt 2 * L * G.deltaS +
        Real.sqrt (1 + G.deltaX / G.deltaS) * (G.deltaX / G.deltaS) *
          Real.sqrt (∫ x in radonSpatialDomain, (f x) ^ 2)) := by
  have hind : Set.indicator radonSpatialDomain f = f := indicator_radonSpatialDomain_eq_self hsupp
  have hf_mem : MemLp (Set.indicator radonSpatialDomain f) 2 volume := by
    rw [hind]; exact hcont.memLp_of_hasCompactSupport hc
  have hgen := pixelRadon_slice_l2_error_le G hf_mem q
  dsimp only at hgen
  rw [hind] at hgen
  refine hgen.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by norm_num))
  let I := Set.Icc (-(3 / 2 * G.deltaS)) (3 / 2 * G.deltaS)
  have hne : (sliceModulus (radonFn f (G.phi q)) '' I).Nonempty :=
    ⟨sliceModulus (radonFn f (G.phi q)) 0, 0,
      ⟨by linarith [G.deltaS_pos], by linarith [G.deltaS_pos]⟩, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz_abs : |z| ≤ 3 / 2 * G.deltaS := abs_le.mpr hz
  have hs8 : Real.sqrt 8 * L * (3 / 2 * G.deltaS) = 3 * Real.sqrt 2 * L * G.deltaS := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    ring
  exact (sliceModulus_radonFn_le hcont hsupp hL hLip (G.phi q) z).trans
    ((mul_le_mul_of_nonneg_left hz_abs (by positivity)).trans_eq hs8)

/-- Quantitative $L^2(\mathcal{S}_{\mathcal{A}})$ error bound for `pixelRadonCLM` on smooth
compactly supported inputs in $C_c^\infty(\Omega)$ (Eq. (30)). -/
theorem norm_limitedRadonCLM_sub_pixelRadonCLM_le {a b : ℝ} (G : LimitedAngleGrid a b)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hcont : Continuous f) (hc : HasCompactSupport f)
    (hsupp : tsupport f ⊆ radonSpatialDomain)
    (hf_mem : MemLp f 2 (volume.restrict radonSpatialDomain))
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) :
    ‖limitedRadonCLM a b G.hab.le (hf_mem.toLp f) - pixelRadonCLM G (hf_mem.toLp f)‖ ≤
      Real.sqrt (b - a) *
        (8 * L * G.deltaPhi +
          Real.sqrt 2 * 4 * (3 * Real.sqrt 2 * L * G.deltaS +
            Real.sqrt (1 + G.deltaX / G.deltaS) * (G.deltaX / G.deltaS) * ‖hf_mem.toLp f‖)) := by
  let u := hf_mem.toLp f
  have hhab : 0 ≤ b - a := sub_nonneg.mpr G.hab.le
  have hδx : 0 < G.deltaX := G.deltaX_pos
  have hδs : 0 < G.deltaS := G.deltaS_pos
  have hδφ : 0 < G.deltaPhi := G.deltaPhi_pos
  let E_ang := 8 * L * G.deltaPhi
  let E_sl := 4 * (3 * Real.sqrt 2 * L * G.deltaS +
    Real.sqrt (1 + G.deltaX / G.deltaS) * (G.deltaX / G.deltaS) * ‖u‖)
  have hEa_nn : 0 ≤ E_ang := by dsimp [E_ang]; positivity
  have hEsl_nn : 0 ≤ E_sl := by dsimp [E_sl]; positivity
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rcases indicator_toLp_ae_eq_of_tsupport_subset hsupp hf_mem with ⟨hind_u_ind, hind_u⟩
  have hpix_eq : pixelRadonFn G u = pixelRadonFn G f := by
    ext ps
    rw [pixelRadonFn_apply, pixelRadonFn_apply, convRadonFn_apply, convRadonFn_apply,
      convRadonCubeFn_apply, convRadonCubeFn_apply]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; exact integral_congr_ae (ae_restrict_of_ae hind_u_ind)
  have hT_ae : (pixelRadonCLM G u : ℝ × ℝ → ℝ)
      =ᵐ[volume.restrict (limitedSinogramDomain a b)] pixelRadonFn G f :=
    hpix_eq ▸ coeFn_pixelRadonCLM G u
  rcases integral_limitedRadonCLM_sub_sq_eq G.hab.le hind_u hT_ae with ⟨hsq_eq, hint_phi⟩
  rw [hsq_eq, ← G.iUnion_angleCell,
    integral_iUnion G.measurableSet_angleCell G.pairwise_disjoint_angleCell
      (by rw [G.iUnion_angleCell]; exact hint_phi),
    tsum_fintype]
  have hnorm_u_eq : Real.sqrt (∫ x in radonSpatialDomain, (f x) ^ 2) = ‖u‖ := by
    rw [← Real.sqrt_sq (norm_nonneg u), norm_sq_eq_integral_sq u]
    congr 1
    have hae_u2 : (fun x ↦ (f x) ^ 2) =ᵐ[volume.restrict radonSpatialDomain]
        fun x ↦ (u x) ^ 2 :=
      hf_mem.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only; rw [hx]
    exact integral_congr_ae hae_u2
  have hphi_bound : ∀ (q : Fin G.nphi), ∀ φ ∈ G.angleCell q,
      ∫ s in Set.Ioo (-1 : ℝ) 1, (radonFn f φ s - pixelRadonFn G f (φ, s)) ^ 2 ≤
        E_ang ^ 2 + 2 * E_sl ^ 2 := by
    intro q φ hφ
    by_cases hint_φ : IntegrableOn (fun s ↦ (radonFn f φ s - pixelRadonFn G f (φ, s)) ^ 2)
        (Set.Ioo (-1 : ℝ) 1) volume
    · have hpix_φ : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
          pixelRadonFn G f (φ, s) = pixelRadonFn G f (G.phi q, s) := by
        intro s hs
        rcases Set.mem_iUnion.mp (G.iUnion_detectorCell.symm ▸ Set.Ioo_subset_Ico_self hs)
          with ⟨p, hp⟩
        have hm1 : (φ, s) ∈ G.sinogramCell q p := (G.mem_sinogramCell_iff q p _).mpr ⟨hφ, hp⟩
        have hm2 : (G.phi q, s) ∈ G.sinogramCell q p :=
          (G.mem_sinogramCell_iff q p _).mpr ⟨G.phi_mem_angleCell q, hp⟩
        rw [pixelRadonFn_apply, pixelRadonFn_apply, convRadonFn_apply, convRadonFn_apply,
          convRadonCubeFn_sinogramCell_eval G _ _ hm1,
          convRadonCubeFn_sinogramCell_eval G _ _ hm2]
      have hsl_q := pixelRadon_smooth_slice_l2_error_le G hcont hc hsupp hL hLip q
      rw [hnorm_u_eq] at hsl_q
      have hsl_sq : ∫ s in Set.Ioo (-1 : ℝ) 1,
          (radonFn f (G.phi q) s - pixelRadonFn G f (G.phi q, s)) ^ 2 ≤ E_sl ^ 2 := by
        have hnn_int : 0 ≤ ∫ s in Set.Ioo (-1 : ℝ) 1,
            (radonFn f (G.phi q) s - pixelRadonFn G f (G.phi q, s)) ^ 2 :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have hsq := sq_le_sq₀ (Real.sqrt_nonneg _) hEsl_nn |>.mpr hsl_q
        rwa [Real.sq_sqrt hnn_int] at hsq
      have hint_q_sl : IntegrableOn (fun s ↦
          (radonFn f (G.phi q) s - pixelRadonFn G f (G.phi q, s)) ^ 2)
          (Set.Ioo (-1 : ℝ) 1) volume := by
        have hcont_rad : ∀ α : ℝ, Continuous (radonFn f α) := fun α ↦ by
          rw [Metric.continuous_iff]
          intro s₀ ε hε
          refine ⟨ε / (2 * L + 1), div_pos hε (by positivity), fun s hs_d ↦ ?_⟩
          rw [Real.dist_eq] at hs_d ⊢
          have hlip_s := abs_radonFn_slice_sub_le hcont hsupp hLip α s s₀
          have hlt_mul := (lt_div_iff₀ (by positivity : 0 < 2 * L + 1)).mp hs_d
          nlinarith [abs_nonneg (s - s₀)]
        let step_q : ℝ → ℝ := fun s ↦ ∑ p : Fin G.ns, Set.indicator (G.detectorCell p)
          (fun _ ↦ ∑ i : Fin G.nx, ∑ j : Fin G.nx,
            pixelWeight G.deltaS (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ -
              G.detectorCenter p) *
              ∫ x in pixelSquare G.nx i j, Set.indicator radonSpatialDomain f x) s
        have hstep_eq : Set.EqOn (fun s ↦ pixelRadonFn G f (G.phi q, s)) step_q
            (Set.Ioo (-1 : ℝ) 1) := fun s hs ↦ by
          rcases Set.mem_iUnion.mp (G.iUnion_detectorCell.symm ▸ Set.Ioo_subset_Ico_self hs)
            with ⟨p, hp⟩
          have hm : (G.phi q, s) ∈ G.sinogramCell q p :=
            (G.mem_sinogramCell_iff q p _).mpr ⟨G.phi_mem_angleCell q, hp⟩
          dsimp only [step_q]
          rw [pixelRadonFn_apply, convRadonFn_apply,
            convRadonCubeFn_sinogramCell_eval G _ _ hm,
            Finset.sum_eq_single p (fun p' _ hne ↦ Set.indicator_of_notMem
              (Set.disjoint_left.mp (G.pairwise_disjoint_detectorCell hne.symm) hp) _)
              (fun hm0 ↦ absurd (Finset.mem_univ p) hm0),
            Set.indicator_of_mem hp]
        have hIoo_fin : (volume : Measure ℝ) (Set.Ioo (-1 : ℝ) 1) ≠ ⊤ := by
          rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne
        have hstep_meas : Measurable step_q :=
          Finset.measurable_sum Finset.univ fun p _ ↦
            measurable_const.indicator (G.measurableSet_detectorCell p)
        let C_rad := |radonFn f (G.phi q) 0| + 4 * L
        let C_step := ∑ p : Fin G.ns, |∑ i : Fin G.nx, ∑ j : Fin G.nx,
          pixelWeight G.deltaS (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ -
            G.detectorCenter p) *
            ∫ x in pixelSquare G.nx i j, Set.indicator radonSpatialDomain f x|
        have hdiff_sq_int : IntegrableOn (fun s ↦ (radonFn f (G.phi q) s - step_q s) ^ 2)
            (Set.Ioo (-1 : ℝ) 1) volume := by
          refine (integrableOn_const (hs := hIoo_fin)
            (C := (C_rad + C_step) ^ 2)).mono'
            ((((hcont_rad (G.phi q)).measurable.sub hstep_meas).pow_const 2).aestronglyMeasurable)
            ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
          change ‖(radonFn f (G.phi q) s - step_q s) ^ 2‖ ≤ (C_rad + C_step) ^ 2
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          refine sq_le_sq₀ (abs_nonneg _) (by
            dsimp [C_rad, C_step]
            exact add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) |>.mpr ?_
          have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
          have hr_le : |radonFn f (G.phi q) s| ≤ C_rad := by
            have hlip0 := abs_radonFn_sub_radonFn_le hcont hsupp hL hLip (G.phi q) (G.phi q) s 0
              (by norm_num)
            rw [sub_self, abs_zero, zero_add, sub_zero] at hlip0
            have htri := abs_add_le (radonFn f (G.phi q) s - radonFn f (G.phi q) 0)
              (radonFn f (G.phi q) 0)
            rw [sub_add_cancel] at htri
            dsimp [C_rad]
            nlinarith
          have hst_le : |step_q s| ≤ C_step := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
            by_cases hp : s ∈ G.detectorCell p
            · rw [Set.indicator_of_mem hp]
            · rw [Set.indicator_of_notMem hp, abs_zero]; exact abs_nonneg _
          exact (abs_sub _ _).trans (add_le_add hr_le hst_le)
        exact hdiff_sq_int.congr_fun
          (fun s hs ↦ by dsimp only; rw [← hstep_eq hs]) measurableSet_Ioo
      have hIoo_fin : (volume : Measure ℝ) (Set.Ioo (-1 : ℝ) 1) ≠ ⊤ := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne
      have hint_ang_sq : IntegrableOn (fun _ : ℝ ↦ 2 * (4 * G.deltaPhi * L) ^ 2)
          (Set.Ioo (-1 : ℝ) 1) volume := integrableOn_const (hs := hIoo_fin)
      have hint_dom : IntegrableOn (fun s ↦ 2 * (4 * G.deltaPhi * L) ^ 2 +
          2 * (radonFn f (G.phi q) s - pixelRadonFn G f (G.phi q, s)) ^ 2)
          (Set.Ioo (-1 : ℝ) 1) volume := hint_ang_sq.add (hint_q_sl.const_mul 2)
      have hpt_dom : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
          (radonFn f φ s - pixelRadonFn G f (φ, s)) ^ 2 ≤
            2 * (4 * G.deltaPhi * L) ^ 2 +
              2 * (radonFn f (G.phi q) s - pixelRadonFn G f (G.phi q, s)) ^ 2 := fun s hs ↦ by
        rw [hpix_φ s hs]
        let A := radonFn f φ s - radonFn f (G.phi q) s
        let B := radonFn f (G.phi q) s - pixelRadonFn G f (G.phi q, s)
        have hsum_ab : radonFn f φ s - pixelRadonFn G f (G.phi q, s) = A + B := by
          dsimp [A, B]; ring
        have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
        have hA_le : |A| ≤ 4 * G.deltaPhi * L := by
          have h1 := abs_radonFn_sub_radonFn_le hcont hsupp hL hLip φ (G.phi q) s s hs_abs
          rw [sub_self, abs_zero, add_zero] at h1
          have hφ_le : |φ - G.phi q| ≤ G.deltaPhi :=
            (G.abs_sub_phi_le_angleCellLength hφ).trans (G.angleCellLength_le_deltaPhi q)
          nlinarith
        have hA_sq : A ^ 2 ≤ (4 * G.deltaPhi * L) ^ 2 := by
          rw [← sq_abs A]
          exact sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr hA_le
        rw [hsum_ab]
        nlinarith [sq_nonneg (A - B)]
      refine (setIntegral_mono_on hint_φ hint_dom measurableSet_Ioo hpt_dom).trans ?_
      rw [integral_add hint_ang_sq (hint_q_sl.const_mul 2), setIntegral_const, integral_const_mul,
        smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - -1)]
      dsimp [E_ang]
      nlinarith
    · rw [integral_undef hint_φ]; positivity
  have hcell_int_le : ∀ q : Fin G.nphi,
      ∫ φ in G.angleCell q,
        (∫ s in Set.Ioo (-1 : ℝ) 1, (radonFn f φ s - pixelRadonFn G f (φ, s)) ^ 2) ≤
        G.angleCellLength q * (E_ang + Real.sqrt 2 * E_sl) ^ 2 := fun q ↦ by
    by_cases hint_c : IntegrableOn (fun φ ↦
        ∫ s in Set.Ioo (-1 : ℝ) 1, (radonFn f φ s - pixelRadonFn G f (φ, s)) ^ 2)
        (G.angleCell q) volume
    · have hc_fin : volume (G.angleCell q) ≠ ⊤ := by
        rw [G.volume_angleCell]; exact ENNReal.ofReal_lt_top.ne
      have hconst_le : E_ang ^ 2 + 2 * E_sl ^ 2 ≤ (E_ang + Real.sqrt 2 * E_sl) ^ 2 := by
        have hprod_nn : 0 ≤ 2 * E_ang * (Real.sqrt 2 * E_sl) := by positivity
        have hs2 : (Real.sqrt 2 * E_sl) ^ 2 = 2 * E_sl ^ 2 := by
          rw [mul_pow, Real.sq_sqrt zero_le_two]
        linarith [show (E_ang + Real.sqrt 2 * E_sl) ^ 2 =
          E_ang ^ 2 + 2 * E_ang * (Real.sqrt 2 * E_sl) + (Real.sqrt 2 * E_sl) ^ 2 by ring]
      refine (setIntegral_mono_on hint_c (integrableOn_const (hs := hc_fin))
        (G.measurableSet_angleCell q) fun φ hφ ↦ (hphi_bound q φ hφ).trans hconst_le).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, G.volume_angleCell,
        ENNReal.toReal_ofReal (G.angleCellLength_pos q).le]
    · rw [integral_undef hint_c]; exact mul_nonneg (G.angleCellLength_pos q).le (sq_nonneg _)
  have hsum_cells : (∑ q : Fin G.nphi, ∫ φ in G.angleCell q,
      ∫ s in Set.Ioo (-1 : ℝ) 1, (radonFn f φ s - pixelRadonFn G f (φ, s)) ^ 2) ≤
      (Real.sqrt (b - a) * (E_ang + Real.sqrt 2 * E_sl)) ^ 2 := by
    refine (Finset.sum_le_sum fun q _ ↦ hcell_int_le q).trans_eq ?_
    rw [← Finset.sum_mul, G.sum_angleCellLength]
    have hsq_b : Real.sqrt (b - a) ^ 2 = b - a := Real.sq_sqrt hhab
    rw [mul_pow, hsq_b]
  exact hsum_cells.trans_eq (by dsimp [E_ang, E_sl, u]; ring)

/-- Quantitative $L^2(\mathcal{S}_{\mathbb{F}})$ error bound for `sparsePixelRadonCLM` on smooth
compactly supported inputs in $C_c^\infty(\Omega)$ (no $\delta_\phi$ dependence). -/
theorem norm_sparseRadonCLM_sub_sparsePixelRadonCLM_le {F : SparseAngleSet} (G : SparseAngleGrid F)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hcont : Continuous f) (hc : HasCompactSupport f)
    (hsupp : tsupport f ⊆ radonSpatialDomain)
    (hf_mem : MemLp f 2 (volume.restrict radonSpatialDomain))
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) :
    ‖sparseRadonCLM F (hf_mem.toLp f) - sparsePixelRadonCLM G (hf_mem.toLp f)‖ ≤
      Real.sqrt Real.pi *
        (4 * (3 * Real.sqrt 2 * L * G.toSinogramGrid.deltaS +
          Real.sqrt (1 + G.toSinogramGrid.deltaX / G.toSinogramGrid.deltaS) *
            (G.toSinogramGrid.deltaX / G.toSinogramGrid.deltaS) * ‖hf_mem.toLp f‖)) := by
  let u := hf_mem.toLp f
  let G₀ := G.toSinogramGrid
  have hδx : 0 < G₀.deltaX := G₀.deltaX_pos
  have hδs : 0 < G₀.deltaS := G₀.deltaS_pos
  let E_sl := 4 * (3 * Real.sqrt 2 * L * G₀.deltaS +
    Real.sqrt (1 + G₀.deltaX / G₀.deltaS) * (G₀.deltaX / G₀.deltaS) * ‖u‖)
  have hEsl_nn : 0 ≤ E_sl := by dsimp [E_sl]; positivity
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_eq_integral_sq]
  rcases indicator_toLp_ae_eq_of_tsupport_subset hsupp hf_mem with ⟨hind_u_ind, hind_u⟩
  have hpix_eq : sparsePixelRadonFn G u = sparsePixelRadonFn G f := by
    ext ps
    rw [sparsePixelRadonFn_apply, sparsePixelRadonFn_apply, sparseConvRadonFn_apply,
      sparseConvRadonFn_apply]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; exact integral_congr_ae (ae_restrict_of_ae hind_u_ind)
  have hint_lhs : Integrable (fun ps ↦
      ((sparseRadonCLM F u - sparsePixelRadonCLM G u : SparseSinogramL2 F) ps) ^ 2)
      (sparseSinogramMeasure F) :=
    (memLp_two_iff_integrable_sq (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
  have hae_fn : (fun ps ↦
      ((sparseRadonCLM F u - sparsePixelRadonCLM G u : SparseSinogramL2 F) ps) ^ 2)
      =ᵐ[sparseSinogramMeasure F]
      fun ps ↦ (sparseRadonFn F u ps - sparsePixelRadonFn G f ps) ^ 2 := by
    filter_upwards [Lp.coeFn_sub (sparseRadonCLM F u) (sparsePixelRadonCLM G u),
      coeFn_sparseRadonCLM F u, coeFn_sparsePixelRadonCLM G u] with ps hsub hc1 hc2
    rw [hsub, Pi.sub_apply, hc1, hc2, hpix_eq]
  have hint_fn : Integrable (fun ps ↦ (sparseRadonFn F u ps - sparsePixelRadonFn G f ps) ^ 2)
      (sparseSinogramMeasure F) := hint_lhs.congr hae_fn
  rw [integral_congr_ae hae_fn, integral_sparseSinogramMeasure F hint_fn]
  simp only [smul_eq_mul]
  have hnorm_u_eq : Real.sqrt (∫ x in radonSpatialDomain, (f x) ^ 2) = ‖u‖ := by
    rw [← Real.sqrt_sq (norm_nonneg u), norm_sq_eq_integral_sq u]
    congr 1
    have hae_u2 : (fun x ↦ (f x) ^ 2) =ᵐ[volume.restrict radonSpatialDomain]
        fun x ↦ (u x) ^ 2 :=
      hf_mem.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only; rw [hx]
    exact integral_congr_ae hae_u2
  have hslice_le : ∀ q : Fin F.nphi,
      ∫ s in Set.Ioo (-1 : ℝ) 1,
        (sparseRadonFn F u (F.phi q, s) - sparsePixelRadonFn G f (F.phi q, s)) ^ 2 ≤
      E_sl ^ 2 := fun q ↦ by
    let q₀ : Fin G₀.nphi := q
    have hrad_q : (fun s ↦ radonFn (Set.indicator radonSpatialDomain u) (F.phi q) s)
        =ᵐ[volume] fun s ↦ radonFn f (F.phi q) s :=
      radonFn_congr_ae hind_u (F.phi q)
    have hsp_eq_full : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
        sparsePixelRadonFn G f (F.phi q, s) = pixelRadonFn G₀ f (G₀.phi q₀, s) := by
      intro s hs
      rcases Set.mem_iUnion.mp (G₀.iUnion_detectorCell.symm ▸ Set.Ioo_subset_Ico_self hs)
        with ⟨p, hp⟩
      have hm1 : (F.phi q, s) ∈
          ({F.phi q} : Set ℝ) ×ˢ (G₀.detectorCell p ∩ Set.Ioo (-1) 1) := ⟨rfl, hp, hs⟩
      have hm2 : (G₀.phi q₀, s) ∈ G₀.sinogramCell q₀ p :=
        (G₀.mem_sinogramCell_iff q₀ p _).mpr ⟨G₀.phi_mem_angleCell q₀, hp⟩
      rw [sparsePixelRadonFn_apply, sparseConvRadonFn_apply]
      refine (Finset.sum_eq_single q ?_ ?_).trans ?_
      · intro q' _ hq'
        refine Finset.sum_eq_zero fun p' _ ↦ ?_
        let p₀' : Fin G₀.ns := p'
        have hnot : (F.phi q, s) ∉
            ({F.phi q'} : Set ℝ) ×ˢ (G₀.detectorCell p₀' ∩ Set.Ioo (-1) 1) :=
          fun h ↦ hq' (F.phi_strictMono.injective h.1.symm)
        change Set.indicator ({F.phi q'} ×ˢ (G₀.detectorCell p₀' ∩ Set.Ioo (-1) 1)) 1
          (F.phi q, s) * _ = 0
        rw [Set.indicator_of_notMem hnot, zero_mul]
      · intro hq0; exact absurd (Finset.mem_univ q) hq0
      · refine (Finset.sum_eq_single (p : Fin G.ns) ?_ ?_).trans ?_
        · intro p' _ hp'
          let p₀' : Fin G₀.ns := p'
          have hp_ne : p ≠ p₀' := hp'.symm
          have hnot : (F.phi q, s) ∉
              ({F.phi q} : Set ℝ) ×ˢ (G₀.detectorCell p₀' ∩ Set.Ioo (-1) 1) :=
            fun h ↦ Set.disjoint_left.mp (G₀.pairwise_disjoint_detectorCell hp_ne) hp h.2.1
          change Set.indicator ({F.phi q} ×ˢ (G₀.detectorCell p₀' ∩ Set.Ioo (-1) 1)) 1
            (F.phi q, s) * _ = 0
          rw [Set.indicator_of_notMem hnot, zero_mul]
        · intro hp0; exact absurd (Finset.mem_univ _) hp0
        · symm
          rw [pixelRadonFn_apply, convRadonFn_apply,
            convRadonCubeFn_sinogramCell_eval G₀ _ _ hm2]
          change _ = Set.indicator ({F.phi q} ×ˢ (G₀.detectorCell p ∩ Set.Ioo (-1) 1)) 1
            (F.phi q, s) * _
          rw [Set.indicator_of_mem hm1, Pi.one_apply, one_mul]
          rfl
    have hae_q_eq : (fun s ↦
        (sparseRadonFn F u (F.phi q, s) - sparsePixelRadonFn G f (F.phi q, s)) ^ 2)
        =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        fun s ↦ (radonFn f (G₀.phi q₀) s - pixelRadonFn G₀ f (G₀.phi q₀, s)) ^ 2 := by
      filter_upwards [ae_restrict_of_ae hrad_q,
        ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo (-1 : ℝ) 1))]
        with s hrad hsIoo
      rw [sparseRadonFn_phi_eq F u q hsIoo, hrad, hsp_eq_full s hsIoo]
      rfl
    rw [integral_congr_ae hae_q_eq]
    have hsl_q := pixelRadon_smooth_slice_l2_error_le G₀ hcont hc hsupp hL hLip q₀
    rw [hnorm_u_eq] at hsl_q
    have hnn_int : 0 ≤ ∫ s in Set.Ioo (-1 : ℝ) 1,
        (radonFn f (G₀.phi q₀) s - pixelRadonFn G₀ f (G₀.phi q₀, s)) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hsq := sq_le_sq₀ (Real.sqrt_nonneg _) hEsl_nn |>.mpr hsl_q
    rwa [Real.sq_sqrt hnn_int] at hsq
  calc
    (∑ q : Fin F.nphi, F.angleCellLength q *
        ∫ s in Set.Ioo (-1 : ℝ) 1,
          (sparseRadonFn F u (F.phi q, s) - sparsePixelRadonFn G f (F.phi q, s)) ^ 2)
      ≤ ∑ q : Fin F.nphi, F.angleCellLength q * E_sl ^ 2 :=
        Finset.sum_le_sum fun q _ ↦
          mul_le_mul_of_nonneg_left (hslice_le q) (F.angleCellLength_pos q).le
    _ = (Real.sqrt Real.pi * E_sl) ^ 2 := by
        rw [← Finset.sum_mul, F.sum_angleCellLength]
        have hsq_pi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
        change Real.pi * E_sl ^ 2 = (Real.sqrt Real.pi * E_sl) ^ 2
        rw [mul_pow (Real.sqrt Real.pi) E_sl, hsq_pi]

end PixelForwardSmoothError

end Papers.arxiv_2503_03069
