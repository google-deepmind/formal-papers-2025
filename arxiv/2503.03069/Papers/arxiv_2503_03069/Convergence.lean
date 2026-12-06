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

public import Papers.arxiv_2503_03069.BackprojSmoothConvergence
public import Papers.arxiv_2503_03069.DiscreteConsistency

import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import Mathlib.Analysis.Convolution

/-!
# Convergence of Ray- and Pixel-Driven Discretizations in the Strong Operator Topology

This module completes the strong operator topology (SOT) convergence theory of Huber
(`arXiv:2503.03069`):
1. Smooth compactly supported $L^2$ density on $\Omega$, limited/full-angle sinogram domains
   $[a, b) \times (-1, 1)$, and sparse-angle sinogram domains $\mathbb{F} \times (-1, 1)$ via
   mollification.
2. The quantitative Banach--Steinhaus / $3\varepsilon$ diagonal convergence criterion (Eq. (21)).
3. **Corollary 3.3 (`Cor_limited_angle`)**: SOT convergence of limited-angle ray-driven and
   pixel-driven forward and backprojection operators.
4. **Theorem 3.1 (`Thm_approximation_ray_driven`)**: Full-angle SOT convergence
   ($\mathrm{conv}^{\mathrm{rd}}$, $\mathrm{conv}^{\mathrm{rd}*}$, $\mathrm{conv}^{\mathrm{pd}*}$,
   $\mathrm{conv}^{\mathrm{pd}}$).
5. **Corollary 3.4 (`thm_convergence_sparse_angle`)**: Sparse-angle SOT convergence without angular
   mesh refinement ($\delta_\phi \not\to 0$).
6. Concrete non-vacuity witnesses exhibiting explicit grid sequences and nonzero $L^2$ data in the
   balanced, ray-dominant, pixel-dominant, and sparse-angle regimes.

All results in this module are proved under standard Lean axioms.

## Main declarations

- **Smooth $L^2$ density**:
  `exists_contDiff_hasCompactSupport_imageL2_approx`,
  `exists_contDiff_hasCompactSupport_limitedSinogramL2_approx`,
  `exists_contDiff_hasCompactSupport_sparseSinogramL2_approx`.
- **SOT diagonal criterion**: `tendsto_clm_of_eventually_norm_le_of_dense`.
- **Corollary 3.3 (limited-angle SOT convergence)**:
  `tendsto_rayRadonCLM`, `tendsto_rayBackprojCLM`,
  `tendsto_pixelBackprojCLM`, `tendsto_pixelRadonCLM`.
- **Theorem 3.1 (full-angle SOT convergence)**:
  `tendsto_full_rayRadonCLM`, `tendsto_full_rayBackprojCLM`,
  `tendsto_full_pixelBackprojCLM`, `tendsto_full_pixelRadonCLM`.
- **Corollary 3.4 (sparse-angle SOT convergence)**:
  `norm_sparseRayRadonCLM_le`, `norm_sparseRayBackprojCLM_le`,
  `norm_sparsePixelRadonCLM_le`, `norm_sparsePixelBackprojCLM_le`,
  `tendsto_sparseRayRadonCLM`, `tendsto_sparseRayBackprojCLM`,
  `tendsto_sparsePixelBackprojCLM`, `tendsto_sparsePixelRadonCLM`.
- **Concrete non-vacuity witnesses**:
  `exists_balanced_sot_convergence_witness`,
  `exists_unbalanced_sot_convergence_witness`,
  `exists_sparse_sot_convergence_witness`.

## Source correspondence

From `balanced_resolutions.tex`:
- `\label{Thm_approximation_ray_driven}` (Theorem 3.1): `\label{equ_thm_ray_radon}`,
  `\label{equ_thm_ray_estimate_backprojeciton}`, `\label{equ_thm_pixel_backprojection}`,
  `\label{equ_thm_pixel_radon}`, `\label{equ_proof_diagonal_argument}`.
- `\label{Cor_limited_angle}` (Corollary 3.3).
- `\label{thm_convergence_sparse_angle}` (Corollary 3.4).

## Formalization notes

Theorem 3.1, Corollary 3.3, and Corollary 3.4 hold as stated; see `DiscreteConsistency.lean` and
`README.md#formalization-notes` for Remark 3.7 and Section 4.2.2 prose notes.
-/

public section

namespace Papers.arxiv_2503_03069

open MeasureTheory InnerProductSpace Real Function Filter
open scoped Convolution ENNReal NNReal Topology

section SmoothDensity

private lemma exists_smooth_approx_of_exhaustion {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [HasContDiffBump E] [hhaar : (volume : Measure E).IsAddHaarMeasure] {D : Set E}
    (hD : MeasurableSet D)
    (K L : ℕ → Set E) (hK : ∀ n, MeasurableSet (K n)) (hL : ∀ n, IsCompact (L n))
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (hsum : ∀ n u v, ‖u‖ < δ n → v ∈ K n → u + v ∈ L n)
    (hexh : ∀ᵐ x ∂volume, x ∈ D → ∃ N, ∀ n ≥ N, x ∈ K n)
    (u : Lp ℝ 2 (volume.restrict D)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (φ : E → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ L n ∧
      MemLp φ 2 volume ∧ ∫ x in D, (u x - φ x) ^ 2 < ε ^ 2 := by
  let U := Set.indicator D u
  have hU : MemLp U 2 volume := (memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr (Lp.memLp u)
  have hconv : Tendsto (fun n ↦ ∫ x, (U x - Set.indicator (K n) U x) ^ 2) atTop (nhds 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence
        (F := fun n x ↦ (U x - Set.indicator (K n) U x) ^ 2)
        (f := fun _ : E ↦ (0 : ℝ)) (fun x ↦ (U x) ^ 2)
        (fun n ↦ (hU.aestronglyMeasurable.sub (hU.aestronglyMeasurable.indicator (hK n))).pow 2)
        ((memLp_two_iff_integrable_sq hU.aestronglyMeasurable).mp hU)
        (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          by_cases hx : x ∈ K n <;> simp [hx, sq_nonneg])
        (hexh.mono fun x hx ↦ by
          by_cases hxD : x ∈ D
          · rcases hx hxD with ⟨N, hN⟩
            exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ by
              simp [Set.indicator_of_mem (hN n hn)]⟩)
          · have h0 : ∀ n, (U x - Set.indicator (K n) U x) ^ 2 = 0 := fun n ↦ by
              by_cases hxK : x ∈ K n <;> simp [U, hxK, Set.indicator_of_notMem hxD]
            simp_rw [h0]; exact tendsto_const_nhds)
  obtain ⟨n, hn⟩ := (hconv.eventually (gt_mem_nhds (sq_pos_of_pos (half_pos hε)))).exists
  let f₀ := Set.indicator (K n) U
  have hf₀ : MemLp f₀ 2 volume :=
    (memLp_indicator_iff_restrict (hK n).nullMeasurableSet).mpr (hU.restrict (K n))
  have hδn : 0 < δ n := hδ n
  let bump : ℕ → ContDiffBump (0 : E) := fun k ↦
    { rIn := δ n / (2 * ((k : ℝ) + 1)), rOut := δ n / ((k : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := div_lt_div_of_pos_left hδn (by positivity) (by linarith) }
  have hrout : Tendsto (fun k : ℕ ↦ (bump k).rOut) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨k, hk⟩ := ((tendsto_iff_norm_sub_tendsto_zero.mp
    (TauCeti.tendsto_normedBumpLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hrout
      (hf₀.toLp f₀))).eventually (gt_mem_nhds (half_pos hε))).exists
  let φ : E → ℝ := (bump k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f₀
  have hae := TauCeti.normedBumpLp_ae_eq_convolution (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (bump k) hf₀
  have hφ_mem : MemLp φ 2 volume :=
    (Lp.memLp (TauCeti.normedBumpLp (by norm_num) (bump k) volume (hf₀.toLp f₀))).ae_eq hae
  have htsupp : tsupport φ ⊆ L n :=
    closure_minimal ((support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)).trans
      fun _ ⟨x, hx, y, hy, e⟩ ↦ by
        rw [(bump k).support_normed_eq, Metric.mem_ball, dist_zero_right] at hx
        exact e ▸ hsum n x y
          (hx.trans_le (div_le_self hδn.le (by linarith [Nat.cast_nonneg (α := ℝ) k])))
          (Set.support_indicator_subset hy)) (hL n).isClosed
  refine ⟨n, φ, (bump k).hasCompactSupport_normed.contDiff_convolution_left _
    (bump k).contDiff_normed (hf₀.locallyIntegrable one_le_two),
    (hL n).of_isClosed_subset isClosed_closure htsupp, htsupp, hφ_mem, ?_⟩
  let w₁ : Lp ℝ 2 volume := (hU.sub hf₀).toLp (U - f₀)
  let w₂ := hf₀.toLp f₀ - TauCeti.normedBumpLp (by norm_num) (bump k) volume (hf₀.toLp f₀)
  have hw1 : ‖w₁‖ < ε / 2 := (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
    (by rw [norm_toLp_sq]; exact hn)
  have hw2 : ‖w₂‖ < ε / 2 := by rwa [norm_sub_rev]
  have hsum_w : ‖w₁ + w₂‖ ^ 2 = ∫ x, (U x - φ x) ^ 2 := by
    rw [norm_sq_eq_integral_sq]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add w₁ w₂, (hU.sub hf₀).coeFn_toLp,
      Lp.coeFn_sub (hf₀.toLp f₀)
        (TauCeti.normedBumpLp (by norm_num) (bump k) volume (hf₀.toLp f₀)),
      hf₀.coeFn_toLp, hae] with x ha h1 hs h2 h3
    rw [ha, Pi.add_apply, h1, hs, Pi.sub_apply, Pi.sub_apply, h2, h3]; ring
  have hae_D : (fun x ↦ (u x - φ x) ^ 2) =ᵐ[volume.restrict D] fun x ↦ (U x - φ x) ^ 2 := by
    filter_upwards [ae_restrict_mem hD] with x hx
    simp [U, Set.indicator_of_mem hx]
  have hle : ∫ x in D, (u x - φ x) ^ 2 ≤ ‖w₁ + w₂‖ ^ 2 := by
    rw [hsum_w, integral_congr_ae hae_D]
    exact setIntegral_le_integral
      ((memLp_two_iff_integrable_sq (hU.sub hφ_mem).aestronglyMeasurable).mp (hU.sub hφ_mem))
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  exact hle.trans_lt (sq_lt_sq' (by linarith [norm_nonneg (w₁ + w₂)])
    ((norm_add_le w₁ w₂).trans_lt (by linarith)))

private lemma norm_sub_toLp_lt_of_setIntegral {α : Type*} [MeasureSpace α] {D : Set α}
    {u : Lp ℝ 2 (volume.restrict D)} {φ : α → ℝ} (hφ : MemLp φ 2 (volume.restrict D))
    {ε : ℝ} (hε : 0 < ε) (hlt : ∫ x in D, (u x - φ x) ^ 2 < ε ^ 2) :
    ‖u - hφ.toLp φ‖ < ε := by
  refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_
  have hae_sub : (fun x ↦ ((u - hφ.toLp φ : Lp ℝ 2 (volume.restrict D)) x) ^ 2)
      =ᵐ[volume.restrict D] fun x ↦ (u x - φ x) ^ 2 := by
    filter_upwards [Lp.coeFn_sub u (hφ.toLp φ), hφ.coeFn_toLp] with x hs hc
    rw [hs, Pi.sub_apply, hc]
  rw [norm_sq_eq_integral_sq, integral_congr_ae hae_sub]
  exact hlt

/-- Smooth compactly supported functions in $C_c^\infty(\Omega)$ are dense in `ImageL2`. -/
theorem exists_contDiff_hasCompactSupport_imageL2_approx (f : ImageL2) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ radonSpatialDomain ∧
        ∃ hφ : MemLp φ 2 (volume.restrict radonSpatialDomain), ‖f - hφ.toLp φ‖ < ε := by
  let rad : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  obtain ⟨n, φ, hs, hc, ht, hm, herr⟩ := exists_smooth_approx_of_exhaustion
    measurableSet_radonSpatialDomain
    (fun n ↦ Metric.closedBall 0 (rad n)) (fun n ↦ Metric.closedBall 0 ((1 + rad n) / 2))
    (fun _ ↦ measurableSet_closedBall) (fun _ ↦ isCompact_closedBall _ _)
    (fun n ↦ (1 - rad n) / 2)
    (fun n ↦ by
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have heq : (1 - rad n) / 2 = 1 / (2 * ((n : ℝ) + 2)) := by
        dsimp [rad]; field_simp; ring
      rw [heq]; positivity)
    (fun n u v hu hv ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
      exact (norm_add_le u v).trans (by linarith))
    (Filter.Eventually.of_forall fun x hx ↦ by
      rw [mem_radonSpatialDomain_iff] at hx
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - ‖x‖))
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]; dsimp [rad]
      have h1 : 1 / ((n : ℝ) + 2) < 1 - ‖x‖ := (div_lt_iff₀ (by positivity)).mpr <| by
        nlinarith [(div_lt_iff₀ (sub_pos.mpr hx)).mp hN, show (N : ℝ) ≤ n by exact_mod_cast hn,
          sub_pos.mpr hx]
      linarith) f hε
  have hr1 : rad n < 1 := sub_lt_self 1 (by positivity)
  exact ⟨φ, hs, hc, ht.trans fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx; rw [mem_radonSpatialDomain_iff]; linarith,
    hm.restrict _, norm_sub_toLp_lt_of_setIntegral (hm.restrict _) hε herr⟩

/-- Smooth compactly supported sinograms in $C_c^\infty((a, b) \times (-1, 1))$ are dense in
`LimitedSinogramL2 a b` when $a < b$. -/
theorem exists_contDiff_hasCompactSupport_limitedSinogramL2_approx {a b : ℝ} (hab : a < b)
    (g : LimitedSinogramL2 a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℝ × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
        tsupport ψ ⊆ Set.Ioo a b ×ˢ Set.Ioo (-1) 1 ∧
        (∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ φ s, c ≤ |s| → ψ (φ, s) = 0) ∧
        ∃ hψ : MemLp ψ 2 (volume.restrict (limitedSinogramDomain a b)), ‖g - hψ.toLp ψ‖ < ε := by
  let η₀ := min ((b - a) / 4) (1 / 4)
  have hη₀ : 0 < η₀ := lt_min (by linarith) (by norm_num)
  let st : ℕ → ℝ := fun n ↦ η₀ / ((n : ℝ) + 1)
  have hnull : ∀ᵐ ps : ℝ × ℝ ∂volume, ps ∉ ({a} : Set ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1 := by
    rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  obtain ⟨n, ψ, hs, hc, ht, hm, herr⟩ := exists_smooth_approx_of_exhaustion
    (hhaar := by rw [Measure.volume_eq_prod]; infer_instance)
    (measurableSet_limitedSinogramDomain a b)
    (fun n ↦ Set.Icc (a + st n) (b - st n) ×ˢ Set.Icc (-1 + st n) (1 - st n))
    (fun n ↦ Set.Icc (a + st n / 2) (b - st n / 2) ×ˢ Set.Icc (-1 + st n / 2) (1 - st n / 2))
    (fun _ ↦ measurableSet_Icc.prod measurableSet_Icc) (fun _ ↦ isCompact_Icc.prod isCompact_Icc)
    (fun n ↦ st n / 2) (fun _ ↦ div_pos (div_pos hη₀ (by positivity)) zero_lt_two)
    (fun n u v hu hv ↦ by
      rw [Prod.norm_def] at hu
      rcases abs_lt.mp ((le_max_left _ _).trans_lt hu) with ⟨h1l, h1r⟩
      rcases abs_lt.mp ((le_max_right _ _).trans_lt hu) with ⟨h2l, h2r⟩
      simp only [Set.mem_prod, Set.mem_Icc, Prod.fst_add, Prod.snd_add]
      exact ⟨⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩,
        ⟨by linarith [hv.2.1], by linarith [hv.2.2]⟩⟩)
    (hnull.mono fun ps hps hmem ↦ by
      rcases (mem_limitedSinogramDomain_iff a b ps).mp hmem with ⟨hφ, hs'⟩
      have hφ_gt : a < ps.1 := lt_of_le_of_ne hφ.1 fun heq ↦ hps ⟨heq.symm, hs'⟩
      let m := min (min (ps.1 - a) (b - ps.1)) (min (ps.2 + 1) (1 - ps.2))
      have hm' : 0 < m := lt_min (lt_min (sub_pos.mpr hφ_gt) (sub_pos.mpr hφ.2))
        (lt_min (by linarith [hs'.1]) (by linarith [hs'.2]))
      obtain ⟨N, hN⟩ := exists_nat_gt (η₀ / m)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hst : st n < m := (div_lt_iff₀ (by positivity)).mpr <| by
        nlinarith [(div_lt_iff₀ hm').mp hN, show (N : ℝ) ≤ n by exact_mod_cast hn, hm']
      exact ⟨⟨by linarith [show m ≤ ps.1 - a from (min_le_left _ _).trans (min_le_left _ _)],
        by linarith [show m ≤ b - ps.1 from (min_le_left _ _).trans (min_le_right _ _)]⟩,
        ⟨by linarith [show m ≤ ps.2 + 1 from (min_le_right _ _).trans (min_le_left _ _)],
        by linarith [show m ≤ 1 - ps.2 from (min_le_right _ _).trans (min_le_right _ _)]⟩⟩) g hε
  have hst_pos : 0 < st n := div_pos hη₀ (by positivity)
  have hst_14 : st n ≤ 1 / 4 := (div_le_self hη₀.le
    (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans (min_le_right _ _)
  refine ⟨ψ, hs, hc, ht.trans fun p hp ↦ ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
    ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩,
    ⟨1 - st n / 4, ⟨by linarith, by linarith⟩, fun φ s habs ↦ by_contra fun hne ↦ by
      have hp := ht (subset_tsupport ψ (Function.mem_support.mpr hne))
      linarith [abs_le.mpr ⟨by linarith [hp.2.1], hp.2.2⟩]⟩,
    hm.restrict _, norm_sub_toLp_lt_of_setIntegral (hm.restrict _) hε herr⟩

/-- Slicewise smooth compactly supported sinograms are dense in `SparseSinogramL2 F`. -/
theorem exists_contDiff_hasCompactSupport_sparseSinogramL2_approx (F : SparseAngleSet)
    (g : SparseSinogramL2 F) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℝ × ℝ → ℝ,
      (∀ q : Fin F.nphi,
        ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ ψ (F.phi q, s)) ∧
          HasCompactSupport (fun s ↦ ψ (F.phi q, s)) ∧
          tsupport (fun s ↦ ψ (F.phi q, s)) ⊆ Set.Ioo (-1) 1) ∧
        (∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ q : Fin F.nphi, ∀ s, c ≤ |s| → ψ (F.phi q, s) = 0) ∧
        ∃ hψ : MemLp ψ 2 (sparseSinogramMeasure F), ‖g - hψ.toLp ψ‖ < ε := by
  rcases memLp_sparseSinogram_slice F g with ⟨hslice, _⟩
  let δ_err := ε / Real.sqrt (2 * Real.pi)
  have hδ_err : 0 < δ_err := div_pos hε (by positivity)
  let st : ℕ → ℝ := fun n ↦ (1 / 4 : ℝ) / ((n : ℝ) + 1)
  have hex_q : ∀ q : Fin F.nphi, ∃ (u : ℝ → ℝ) (c : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ Set.Ioo (-1) 1 ∧
      c ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ s, c ≤ |s| → u s = 0) ∧ MemLp u 2 volume ∧
      ∫ s in Set.Ioo (-1 : ℝ) 1, (g (F.phi q, s) - u s) ^ 2 < δ_err ^ 2 := fun q ↦ by
    obtain ⟨n, u, hs, hc, ht, hm, herr⟩ := exists_smooth_approx_of_exhaustion measurableSet_Ioo
      (fun n ↦ Set.Icc (-1 + st n) (1 - st n)) (fun n ↦ Set.Icc (-1 + st n / 2) (1 - st n / 2))
      (fun _ ↦ measurableSet_Icc) (fun _ ↦ isCompact_Icc) (fun n ↦ st n / 2)
      (fun _ ↦ by dsimp [st]; positivity)
      (fun n x y hx hy ↦ by
        rcases abs_lt.mp (by simpa [Real.norm_eq_abs] using hx : |x| < st n / 2) with ⟨hl, hr⟩
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      (Filter.Eventually.of_forall fun s hs' ↦ by
        let m := min (s + 1) (1 - s)
        have hm' : 0 < m := lt_min (by linarith [hs'.1]) (by linarith [hs'.2])
        obtain ⟨N, hN⟩ := exists_nat_gt ((1 / 4) / m)
        refine ⟨N, fun n hn ↦ ?_⟩
        have hst : st n < m := (div_lt_iff₀ (by positivity)).mpr <| by
          nlinarith [(div_lt_iff₀ hm').mp hN, show (N : ℝ) ≤ n by exact_mod_cast hn, hm']
        exact ⟨by linarith [min_le_left (s + 1) (1 - s)],
          by linarith [min_le_right (s + 1) (1 - s)]⟩)
      ((hslice q).toLp (fun s ↦ g (F.phi q, s))) hδ_err
    have hst_pos : 0 < st n := by dsimp [st]; positivity
    have hst_le : st n ≤ 1 / 4 :=
      div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hae_u : (fun s ↦ (((hslice q).toLp (fun s ↦ g (F.phi q, s)) :
        Lp ℝ 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) s - u s) ^ 2)
        =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        fun s ↦ (g (F.phi q, s) - u s) ^ 2 := by
      filter_upwards [(hslice q).coeFn_toLp] with s hs0
      rw [hs0]
    have herr' : ∫ s in Set.Ioo (-1 : ℝ) 1, (g (F.phi q, s) - u s) ^ 2 < δ_err ^ 2 := by
      rwa [integral_congr_ae hae_u] at herr
    exact ⟨u, 1 - st n / 4, hs, hc,
      ht.trans fun s hs0 ↦ ⟨by linarith [hs0.1], by linarith [hs0.2]⟩,
      ⟨by linarith, by linarith⟩, fun s habs ↦ by_contra fun hne ↦ by
        have hp := ht (subset_tsupport u (Function.mem_support.mpr hne))
        linarith [abs_le.mpr ⟨by linarith [hp.1], hp.2⟩], hm, herr'⟩
  choose u c hu_s hu_c hu_t hc_m hc_v hu_m hu_e using hex_q
  let ψ : ℝ × ℝ → ℝ := fun ps ↦ ∑ q : Fin F.nphi,
    Set.indicator ({F.phi q} ×ˢ Set.univ) (fun p ↦ u q p.2) ps
  have hψ_eq : ∀ q : Fin F.nphi, ∀ s : ℝ, ψ (F.phi q, s) = u q s := fun q s ↦ by
    dsimp [ψ]; rw [Finset.sum_eq_single q]
    · simp
    · intro q' _ hne
      have hnot : (F.phi q, s) ∉ ({F.phi q'} : Set ℝ) ×ˢ (Set.univ : Set ℝ) :=
        fun he ↦ hne (F.phi_strictMono.injective (Set.mem_singleton_iff.mp he.1).symm)
      exact Set.indicator_of_notMem hnot _
    · exact fun hm ↦ absurd (Finset.mem_univ q) hm
  have hψ_meas : Measurable ψ := Finset.measurable_sum _ fun q _ ↦
    ((hu_s q).continuous.measurable.comp measurable_snd).indicator
      ((measurableSet_singleton _).prod MeasurableSet.univ)
  have hψ_mem : MemLp ψ 2 (sparseSinogramMeasure F) := by
    refine (memLp_two_iff_integrable_sq hψ_meas.aestronglyMeasurable).mpr
      ⟨(hψ_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    change ∫⁻ ps, ‖(ψ ps) ^ 2‖ₑ ∂(sparseSinogramMeasure F) < ⊤
    rw [lintegral_sparseSinogramMeasure F _ ((hψ_meas.pow_const 2).eNorm)]
    refine ENNReal.sum_lt_top.mpr fun q _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    simp_rw [hψ_eq q]
    exact ((memLp_two_iff_integrable_sq (hu_m q).aestronglyMeasurable).mp (hu_m q)).integrableOn.2
  let cmax := Finset.univ.sup' ⟨⟨0, F.nphi_pos⟩, Finset.mem_univ _⟩ c
  have hcmax : cmax ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨(hc_m ⟨0, F.nphi_pos⟩).1.trans_le (Finset.le_sup' c (Finset.mem_univ _)),
      (Finset.sup'_lt_iff _).mpr fun q _ ↦ (hc_m q).2⟩
  refine ⟨ψ, fun q ↦ by simp_rw [hψ_eq q]; exact ⟨hu_s q, hu_c q, hu_t q⟩,
    ⟨cmax, hcmax, fun q s hs ↦ by
      rw [hψ_eq q]; exact hc_v q s ((Finset.le_sup' c (Finset.mem_univ q)).trans hs)⟩,
    hψ_mem, (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_⟩
  have hdiff_int :=
    ((memLp_two_iff_integrable_sq (Lp.memLp (g - hψ_mem.toLp ψ)).aestronglyMeasurable).mp
      (Lp.memLp (g - hψ_mem.toLp ψ)))
  rw [norm_sq_eq_integral_sq, integral_sparseSinogramMeasure F hdiff_int]
  simp only [smul_eq_mul]
  have hsum_le : (∑ q : Fin F.nphi, F.angleCellLength q *
      ∫ s in Set.Ioo (-1 : ℝ) 1, ((g - hψ_mem.toLp ψ : SparseSinogramL2 F) (F.phi q, s)) ^ 2) ≤
      ∑ q : Fin F.nphi, F.angleCellLength q * δ_err ^ 2 := by
    refine Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left ?_ (F.angleCellLength_pos q).le
    have hae_sl : (fun s ↦ ((g - hψ_mem.toLp ψ : SparseSinogramL2 F) (F.phi q, s)) ^ 2)
        =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        fun s ↦ (g (F.phi q, s) - u q s) ^ 2 := by
      filter_upwards [sparseSinogram_slice_ae_eq (Lp.coeFn_sub g (hψ_mem.toLp ψ)) q,
        sparseSinogram_slice_ae_eq hψ_mem.coeFn_toLp q] with s hsub hcoe
      rw [hsub, Pi.sub_apply, hcoe, hψ_eq q]
    rw [integral_congr_ae hae_sl]
    exact (hu_e q).le
  refine hsum_le.trans_lt ?_
  rw [← Finset.sum_mul, F.sum_angleCellLength]; dsimp [δ_err]
  rw [div_pow, Real.sq_sqrt (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hhalf : Real.pi * (ε ^ 2 / (2 * Real.pi)) = ε ^ 2 / 2 := by field_simp
  rw [hhalf]; linarith [sq_pos_of_pos hε]

private lemma exists_sparse_slice_lipschitz_and_bound (F : SparseAngleSet) {ψ : ℝ × ℝ → ℝ}
    (hreg : ∀ q : Fin F.nphi, ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ ψ (F.phi q, s)) ∧
      HasCompactSupport (fun s ↦ ψ (F.phi q, s)) ∧
      tsupport (fun s ↦ ψ (F.phi q, s)) ⊆ Set.Ioo (-1) 1) :
    ∃ (L M : ℝ), 0 ≤ L ∧ 0 ≤ M ∧
      (∀ q : Fin F.nphi, ∀ s, |ψ (F.phi q, s)| ≤ M) ∧
      (∀ q : Fin F.nphi, ∀ s₁ s₂, |ψ (F.phi q, s₁) - ψ (F.phi q, s₂)| ≤ L * |s₁ - s₂|) := by
  have hex : ∀ q : Fin F.nphi, ∃ (Lq Mq : ℝ), 0 ≤ Lq ∧ 0 ≤ Mq ∧
      (∀ s, |ψ (F.phi q, s)| ≤ Mq) ∧
      (∀ s₁ s₂, |ψ (F.phi q, s₁) - ψ (F.phi q, s₂)| ≤ Lq * |s₁ - s₂|) := fun q ↦ by
    obtain ⟨Lq, Mq, hL, hM, hb, hlip⟩ :=
      exists_lipschitz_and_bound_of_contDiff_hasCompactSupport (hreg q).1 (hreg q).2.1
    refine ⟨Lq, Mq, hL, hM, hb, fun s₁ s₂ ↦ ?_⟩
    simpa only [Real.norm_eq_abs] using hlip s₁ s₂
  choose Lq Mq hLq hMq hb_q hlip_q using hex
  let hne : (Finset.univ : Finset (Fin F.nphi)).Nonempty := ⟨⟨0, F.nphi_pos⟩, Finset.mem_univ _⟩
  let L := Finset.univ.sup' hne Lq
  let M := Finset.univ.sup' hne Mq
  exact ⟨L, M, (hLq ⟨0, F.nphi_pos⟩).trans (Finset.le_sup' Lq (Finset.mem_univ _)),
    (hMq ⟨0, F.nphi_pos⟩).trans (Finset.le_sup' Mq (Finset.mem_univ _)),
    fun q s ↦ (hb_q q s).trans (Finset.le_sup' Mq (Finset.mem_univ q)),
    fun q s₁ s₂ ↦ (hlip_q q s₁ s₂).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' Lq (Finset.mem_univ q)) (abs_nonneg _))⟩

end SmoothDensity

section DiagonalSOTArgument

/-- Quantitative Banach--Steinhaus / $3\varepsilon$ diagonal convergence criterion in the strong
operator topology (Eq. (21)): if $\|T_n\|$ is eventually bounded and $T_n y \to T_0 y$ for vectors
$y$ arbitrarily close to $x$, then $T_n x \to T_0 x$. -/
theorem tendsto_clm_of_eventually_norm_le_of_dense {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : ℕ → X →L[ℝ] Y) (T₀ : X →L[ℝ] Y) (x : X)
    (hbdd : ∃ M : ℝ, ∀ᶠ n in atTop, ‖T n‖ ≤ M)
    (hdense : ∀ δ > 0, ∃ y : X, ‖x - y‖ < δ ∧
      Tendsto (fun n ↦ T n y) atTop (nhds (T₀ y))) :
    Tendsto (fun n ↦ T n x) atTop (nhds (T₀ x)) := by
  rcases hbdd with ⟨M, hM⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := max M 0 + ‖T₀‖ + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  obtain ⟨y, hxy, hy_conv⟩ := hdense (ε / (2 * C)) (div_pos hε (by positivity))
  have hev_y :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hy_conv).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hM, hev_y] with n hn_M hn_y
  rw [dist_eq_norm]
  have hdecomp : T n x - T₀ x = T n (x - y) + (T n y - T₀ y) - T₀ (x - y) := by
    simp only [map_sub]; abel
  have h1 : ‖T n (x - y)‖ ≤ max M 0 * ‖x - y‖ :=
    ((T n).le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_right (hn_M.trans (le_max_left M 0)) (norm_nonneg _))
  have h2 : ‖T₀ (x - y)‖ ≤ ‖T₀‖ * ‖x - y‖ := T₀.le_opNorm (x - y)
  have htri : ‖T n x - T₀ x‖ ≤ ‖T n (x - y)‖ + ‖T n y - T₀ y‖ + ‖T₀ (x - y)‖ := by
    rw [hdecomp]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hprod_lt : (max M 0 + ‖T₀‖) * ‖x - y‖ < ε / 2 := by
    have hle_C : max M 0 + ‖T₀‖ ≤ C := by dsimp [C]; linarith
    calc
      (max M 0 + ‖T₀‖) * ‖x - y‖ ≤ C * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right hle_C (norm_nonneg _)
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hxy hC_pos
      _ = ε / 2 := by
        have hC_ne : C ≠ 0 := hC_pos.ne'
        field_simp
  linarith

private lemma tendsto_of_norm_sub_le_eventually {Y : Type*} [SeminormedAddCommGroup Y]
    {u : ℕ → Y} {y₀ : Y} {b : ℕ → ℝ}
    (hle : ∀ᶠ n in atTop, ‖y₀ - u n‖ ≤ b n)
    (hb : Tendsto b atTop (nhds 0)) :
    Tendsto u atTop (nhds y₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hle, hb.eventually (gt_mem_nhds hε)] with n hn1 hn2
  rw [dist_eq_norm, norm_sub_rev]
  exact hn1.trans_lt hn2

private lemma tendsto_const_mul_zero (c : ℝ) {u : ℕ → ℝ} (hu : Tendsto u atTop (nhds 0)) :
    Tendsto (fun n ↦ c * u n) atTop (nhds 0) := by
  simpa only [mul_zero] using tendsto_const_nhds.mul hu

private lemma tendsto_mul_const_zero (c : ℝ) {u : ℕ → ℝ} (hu : Tendsto u atTop (nhds 0)) :
    Tendsto (fun n ↦ u n * c) atTop (nhds 0) := by
  simpa only [zero_mul] using hu.mul tendsto_const_nhds

private lemma tendsto_add_zero {u v : ℕ → ℝ} (hu : Tendsto u atTop (nhds 0))
    (hv : Tendsto v atTop (nhds 0)) :
    Tendsto (fun n ↦ u n + v n) atTop (nhds 0) := by
  simpa only [add_zero] using hu.add hv

private lemma tendsto_div_const_zero (c : ℝ) {u : ℕ → ℝ} (hu : Tendsto u atTop (nhds 0)) :
    Tendsto (fun n ↦ u n / c) atTop (nhds 0) := by
  simpa only [zero_div] using hu.div_const c

private lemma eventually_margin_le {c k : ℝ} (hc : c < 1) (hk : 0 < k) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (nhds 0)) :
    ∀ᶠ n in atTop, c ≤ 1 - d n / k := by
  filter_upwards [hd.eventually (gt_mem_nhds (mul_pos (sub_pos.mpr hc) hk))] with n hn
  have hdiv : d n / k < 1 - c := (div_lt_iff₀ hk).mpr hn
  linarith

end DiagonalSOTArgument

section LimitedAngleSOTConvergence

/-- Strong operator topology convergence of the limited-angle ray-driven forward operator
$\mathcal{R}_{\delta^n, \mathcal{A}}^{\mathrm{rd}} \to \mathcal{R}_{\mathcal{A}}$ when
$\delta^n \to 0$ and $\delta_s^n / \delta_x^n \le c$. -/
theorem tendsto_rayRadonCLM {a b : ℝ} (hab : a ≤ b) (G : ℕ → LimitedAngleGrid a b)
    (hδx : Tendsto (fun n ↦ (G n).deltaX) atTop (nhds 0))
    (hδφ : Tendsto (fun n ↦ (G n).deltaPhi) atTop (nhds 0))
    (hδs : Tendsto (fun n ↦ (G n).deltaS) atTop (nhds 0))
    {c : ℝ} (hc : ∀ n, (G n).deltaS / (G n).deltaX ≤ c) (f : ImageL2) :
    Tendsto (fun n ↦ rayRadonCLM (G n) f) atTop (nhds (limitedRadonCLM a b hab f)) := by
  refine tendsto_clm_of_eventually_norm_le_of_dense
    (fun n ↦ rayRadonCLM (G n)) (limitedRadonCLM a b hab) f
    ⟨Real.sqrt (Real.sqrt 8 * (b - a) * (1 + Real.sqrt 8 * c)),
      Filter.Eventually.of_forall fun n ↦ norm_rayRadonCLM_le (G n) (hc n)⟩
    fun δ hδ ↦ ?_
  obtain ⟨φ, hφ_smooth, hφ_comp, hφ_supp, hφ_mem, hφ_dist⟩ :=
    exists_contDiff_hasCompactSupport_imageL2_approx f hδ
  obtain ⟨L, M, hL, _, hM, hLip⟩ :=
    exists_lipschitz_and_bound_of_contDiff_hasCompactSupport hφ_smooth hφ_comp
  refine ⟨hφ_mem.toLp φ, hφ_dist, tendsto_of_norm_sub_le_eventually
    (Filter.Eventually.of_forall fun n ↦
      norm_limitedRadonCLM_sub_rayRadonCLM_le (G n) hφ_smooth.continuous hφ_comp hφ_supp hφ_mem
        hL hM hLip) ?_⟩
  exact tendsto_const_mul_zero _
    (tendsto_mul_const_zero L
      (tendsto_const_mul_zero 4 (tendsto_add_zero (tendsto_add_zero hδx hδφ) hδs)))

/-- Strong operator topology convergence of the limited-angle ray-driven backprojection
$\mathcal{R}_{\delta^n, \mathcal{A}}^{\mathrm{rd}*} \to \mathcal{R}_{\mathcal{A}}^*$ when
$\delta^n \to 0$ and $\delta_s^n / \delta_x^n \to 0$. -/
theorem tendsto_rayBackprojCLM {a b : ℝ} (hab : a ≤ b) (G : ℕ → LimitedAngleGrid a b)
    (hδx : Tendsto (fun n ↦ (G n).deltaX) atTop (nhds 0))
    (hδφ : Tendsto (fun n ↦ (G n).deltaPhi) atTop (nhds 0))
    (hδs : Tendsto (fun n ↦ (G n).deltaS) atTop (nhds 0))
    (hratio : Tendsto (fun n ↦ (G n).deltaS / (G n).deltaX) atTop (nhds 0))
    (g : LimitedSinogramL2 a b) :
    Tendsto (fun n ↦ rayBackprojCLM (G n) g) atTop (nhds (limitedBackprojectionCLM a b hab g)) := by
  have hev_rat : ∀ᶠ n in atTop, (G n).deltaS / (G n).deltaX ≤ 1 :=
    (hratio.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  refine tendsto_clm_of_eventually_norm_le_of_dense
    (fun n ↦ rayBackprojCLM (G n)) (limitedBackprojectionCLM a b hab) g
    ⟨Real.sqrt (Real.sqrt 8 * (b - a) * (1 + Real.sqrt 8 * 1)),
      hev_rat.mono fun n hn ↦ norm_rayBackprojCLM_le (G n) hn⟩
    fun δ hδ ↦ ?_
  obtain ⟨ψ, hψ_smooth, hψ_comp, hψ_supp, ⟨c, hc_Ioo, hc_van⟩, hψ_mem, hψ_dist⟩ :=
    exists_contDiff_hasCompactSupport_limitedSinogramL2_approx (G 0).hab g hδ
  obtain ⟨L, M, hL, hM_nn, hM, hLip⟩ :=
    exists_lipschitz_and_bound_of_contDiff_hasCompactSupport hψ_smooth hψ_comp
  have hev_marg : ∀ᶠ n in atTop, c ≤ 1 - (G n).deltaX / Real.sqrt 2 :=
    eventually_margin_le hc_Ioo.2 (Real.sqrt_pos.mpr zero_lt_two) hδx
  refine ⟨hψ_mem.toLp ψ, hψ_dist, tendsto_of_norm_sub_le_eventually
    (b := fun n ↦ 2 * ((b - a) * (L * (2 * (G n).deltaPhi + (G n).deltaX / Real.sqrt 2) +
      M * (Real.sqrt 8 * ((G n).deltaS / (G n).deltaX)) +
      ((1 + Real.sqrt 8) * L) *
        ((G n).deltaPhi + (G n).deltaX / Real.sqrt 2 + (G n).deltaS / 2))))
    ?_ ?_⟩
  · filter_upwards [hev_rat, hev_marg] with n hrat hmarg
    have h1 := norm_limitedBackprojectionCLM_sub_rayBackprojCLM_le (G n) hψ_smooth.continuous
      hψ_comp hψ_supp hψ_mem hL hM_nn hM hLip hc_van hmarg
    have hhab : 0 ≤ b - a := sub_nonneg.mpr hab
    have hfac_le : (1 + Real.sqrt 8 * ((G n).deltaS / (G n).deltaX)) * L ≤
        (1 + Real.sqrt 8) * L :=
      mul_le_mul_of_nonneg_right (by nlinarith [Real.sqrt_nonneg 8]) hL
    have hstep_nn : 0 ≤ (G n).deltaPhi + (G n).deltaX / Real.sqrt 2 + (G n).deltaS / 2 := by
      have hx := (G n).deltaX_pos; have hs := (G n).deltaS_pos; have hp := (G n).deltaPhi_pos
      positivity
    have hterm_le := mul_le_mul_of_nonneg_right hfac_le hstep_nn
    refine h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ hhab) zero_le_two)
    linarith
  · exact tendsto_const_mul_zero 2 <| tendsto_const_mul_zero (b - a) <|
      tendsto_add_zero
        (tendsto_add_zero
          (tendsto_const_mul_zero L
            (tendsto_add_zero (tendsto_const_mul_zero 2 hδφ)
              (tendsto_div_const_zero (Real.sqrt 2) hδx)))
          (tendsto_const_mul_zero M (tendsto_const_mul_zero (Real.sqrt 8) hratio)))
        (tendsto_const_mul_zero ((1 + Real.sqrt 8) * L)
          (tendsto_add_zero
            (tendsto_add_zero hδφ (tendsto_div_const_zero (Real.sqrt 2) hδx))
            (tendsto_div_const_zero 2 hδs)))

/-- Strong operator topology convergence of the limited-angle pixel-driven backprojection
$\mathcal{R}_{\delta^n, \mathcal{A}}^{\mathrm{pd}*} \to \mathcal{R}_{\mathcal{A}}^*$ when
$\delta^n \to 0$ and $\delta_x^n / \delta_s^n \le c$. -/
theorem tendsto_pixelBackprojCLM {a b : ℝ} (hab : a ≤ b) (G : ℕ → LimitedAngleGrid a b)
    (hδx : Tendsto (fun n ↦ (G n).deltaX) atTop (nhds 0))
    (hδφ : Tendsto (fun n ↦ (G n).deltaPhi) atTop (nhds 0))
    (hδs : Tendsto (fun n ↦ (G n).deltaS) atTop (nhds 0))
    {c : ℝ} (hc : ∀ n, (G n).deltaX / (G n).deltaS ≤ c)
    (g : LimitedSinogramL2 a b) :
    Tendsto (fun n ↦ pixelBackprojCLM (G n) g) atTop
      (nhds (limitedBackprojectionCLM a b hab g)) := by
  refine tendsto_clm_of_eventually_norm_le_of_dense
    (fun n ↦ pixelBackprojCLM (G n)) (limitedBackprojectionCLM a b hab) g
    ⟨Real.sqrt (4 * Real.sqrt 2 * (b - a) * (c + 1)),
      Filter.Eventually.of_forall fun n ↦ norm_pixelBackprojCLM_le (G n) (hc n)⟩
    fun δ hδ ↦ ?_
  obtain ⟨ψ, hψ_smooth, hψ_comp, hψ_supp, ⟨c₀, hc₀_Ioo, hc₀_van⟩, hψ_mem, hψ_dist⟩ :=
    exists_contDiff_hasCompactSupport_limitedSinogramL2_approx (G 0).hab g hδ
  obtain ⟨L, M, hL, hM_nn, hM, hLip⟩ :=
    exists_lipschitz_and_bound_of_contDiff_hasCompactSupport hψ_smooth hψ_comp
  have hev_marg : ∀ᶠ n in atTop, c₀ ≤ 1 - (G n).deltaS / 2 :=
    eventually_margin_le hc₀_Ioo.2 zero_lt_two hδs
  refine ⟨hψ_mem.toLp ψ, hψ_dist, tendsto_of_norm_sub_le_eventually
    (hev_marg.mono fun n hmarg ↦
      norm_limitedBackprojectionCLM_sub_pixelBackprojCLM_le (G n) hψ_smooth.continuous
        hψ_comp hψ_supp hψ_mem hL hM_nn hM hLip hc₀_van hmarg) ?_⟩
  exact tendsto_const_mul_zero 2 <| tendsto_const_mul_zero ((b - a) * L) <|
    tendsto_add_zero
      (tendsto_add_zero (tendsto_const_mul_zero 3 hδφ)
        (tendsto_div_const_zero (Real.sqrt 2) hδx))
      (tendsto_div_const_zero 2 (tendsto_const_mul_zero 3 hδs))

/-- Strong operator topology convergence of the limited-angle pixel-driven forward operator
$\mathcal{R}_{\delta^n, \mathcal{A}}^{\mathrm{pd}} \to \mathcal{R}_{\mathcal{A}}$ when
$\delta_\phi^n, \delta_s^n \to 0$ and $\delta_x^n / \delta_s^n \to 0$ (which automatically implies
$\delta_x^n \to 0$). -/
theorem tendsto_pixelRadonCLM {a b : ℝ} (hab : a ≤ b) (G : ℕ → LimitedAngleGrid a b)
    (hδφ : Tendsto (fun n ↦ (G n).deltaPhi) atTop (nhds 0))
    (hδs : Tendsto (fun n ↦ (G n).deltaS) atTop (nhds 0))
    (hratio : Tendsto (fun n ↦ (G n).deltaX / (G n).deltaS) atTop (nhds 0))
    (f : ImageL2) :
    Tendsto (fun n ↦ pixelRadonCLM (G n) f) atTop (nhds (limitedRadonCLM a b hab f)) := by
  have hev_rat : ∀ᶠ n in atTop, (G n).deltaX / (G n).deltaS ≤ 1 :=
    (hratio.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  refine tendsto_clm_of_eventually_norm_le_of_dense
    (fun n ↦ pixelRadonCLM (G n)) (limitedRadonCLM a b hab) f
    ⟨Real.sqrt (4 * Real.sqrt 2 * (b - a) * (1 + 1)),
      hev_rat.mono fun n hn ↦ norm_pixelRadonCLM_le (G n) hn⟩
    fun δ hδ ↦ ?_
  obtain ⟨φ, hφ_smooth, hφ_comp, hφ_supp, hφ_mem, hφ_dist⟩ :=
    exists_contDiff_hasCompactSupport_imageL2_approx f hδ
  obtain ⟨L, _, hL, _, _, hLip⟩ :=
    exists_lipschitz_and_bound_of_contDiff_hasCompactSupport hφ_smooth hφ_comp
  let u := hφ_mem.toLp φ
  refine ⟨u, hφ_dist, tendsto_of_norm_sub_le_eventually
    (b := fun n ↦ Real.sqrt (b - a) * (8 * L * (G n).deltaPhi +
      Real.sqrt 2 * (4 * (3 * Real.sqrt 2 * L * (G n).deltaS +
        (Real.sqrt 2 * ‖u‖) * ((G n).deltaX / (G n).deltaS)))))
    ?_ ?_⟩
  · filter_upwards [hev_rat] with n hrat
    have h1 := norm_limitedRadonCLM_sub_pixelRadonCLM_le (G n) hφ_smooth.continuous hφ_comp
      hφ_supp hφ_mem hL hLip
    have hhab : 0 ≤ b - a := sub_nonneg.mpr hab
    have hr_nn : 0 ≤ (G n).deltaX / (G n).deltaS :=
      div_nonneg (G n).deltaX_pos.le (G n).deltaS_pos.le
    have hsq_le : Real.sqrt (1 + (G n).deltaX / (G n).deltaS) ≤ Real.sqrt 2 :=
      Real.sqrt_le_sqrt (by linarith)
    have hterm_le :
        Real.sqrt (1 + (G n).deltaX / (G n).deltaS) * ((G n).deltaX / (G n).deltaS) * ‖u‖ ≤
          (Real.sqrt 2 * ‖u‖) * ((G n).deltaX / (G n).deltaS) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsq_le hr_nn) (norm_nonneg u)
      exact hm.trans_eq (by ring)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    nlinarith [Real.sqrt_nonneg 2]
  · exact tendsto_const_mul_zero (Real.sqrt (b - a)) <|
      tendsto_add_zero
        (tendsto_const_mul_zero (8 * L) hδφ)
        (tendsto_const_mul_zero (Real.sqrt 2) <|
          tendsto_const_mul_zero 4 <|
            tendsto_add_zero
              (tendsto_const_mul_zero (3 * Real.sqrt 2 * L) hδs)
              (tendsto_const_mul_zero (Real.sqrt 2 * ‖u‖) hratio))

end LimitedAngleSOTConvergence

section FullAngleSOTConvergence

/-- Full-angle strong operator topology convergence
$\lim_{n \to \infty} \|\mathcal{R} f - \mathcal{R}_{\delta^n}^{\mathrm{rd}} f\|_{L^2(\mathcal{S})} =
0$ when $\delta^n \to 0$ and $\delta_s^n / \delta_x^n \le c$. -/
theorem tendsto_full_rayRadonCLM (G : ℕ → SinogramGrid)
    (hδx : Tendsto (fun n ↦ (G n).deltaX) atTop (nhds 0))
    (hδφ : Tendsto (fun n ↦ (G n).deltaPhi) atTop (nhds 0))
    (hδs : Tendsto (fun n ↦ (G n).deltaS) atTop (nhds 0))
    {c : ℝ} (hc : ∀ n, (G n).deltaS / (G n).deltaX ≤ c) (f : ImageL2) :
    Tendsto (fun n ↦ rayRadonCLM (G n) f) atTop (nhds (radonCLM f)) := by
  rw [radonCLM_def]
  exact tendsto_rayRadonCLM Real.pi_pos.le G hδx hδφ hδs hc f

/-- Full-angle strong operator topology convergence
$\lim_{n \to \infty} \|\mathcal{R}^* g -
\mathcal{R}_{\delta^n}^{\mathrm{rd}*} g\|_{L^2(\Omega)} = 0$ when $\delta^n \to 0$ and
$\delta_s^n / \delta_x^n \to 0$. -/
theorem tendsto_full_rayBackprojCLM (G : ℕ → SinogramGrid)
    (hδx : Tendsto (fun n ↦ (G n).deltaX) atTop (nhds 0))
    (hδφ : Tendsto (fun n ↦ (G n).deltaPhi) atTop (nhds 0))
    (hδs : Tendsto (fun n ↦ (G n).deltaS) atTop (nhds 0))
    (hratio : Tendsto (fun n ↦ (G n).deltaS / (G n).deltaX) atTop (nhds 0))
    (g : SinogramL2) :
    Tendsto (fun n ↦ rayBackprojCLM (G n) g) atTop (nhds (backprojectionCLM g)) := by
  rw [backprojectionCLM_def]
  exact tendsto_rayBackprojCLM Real.pi_pos.le G hδx hδφ hδs hratio g

/-- Full-angle strong operator topology convergence
$\lim_{n \to \infty} \|\mathcal{R}^* g -
\mathcal{R}_{\delta^n}^{\mathrm{pd}*} g\|_{L^2(\Omega)} = 0$ when $\delta^n \to 0$ and
$\delta_x^n / \delta_s^n \le c$. -/
theorem tendsto_full_pixelBackprojCLM (G : ℕ → SinogramGrid)
    (hδx : Tendsto (fun n ↦ (G n).deltaX) atTop (nhds 0))
    (hδφ : Tendsto (fun n ↦ (G n).deltaPhi) atTop (nhds 0))
    (hδs : Tendsto (fun n ↦ (G n).deltaS) atTop (nhds 0))
    {c : ℝ} (hc : ∀ n, (G n).deltaX / (G n).deltaS ≤ c) (g : SinogramL2) :
    Tendsto (fun n ↦ pixelBackprojCLM (G n) g) atTop (nhds (backprojectionCLM g)) := by
  rw [backprojectionCLM_def]
  exact tendsto_pixelBackprojCLM Real.pi_pos.le G hδx hδφ hδs hc g

/-- Full-angle strong operator topology convergence
$\lim_{n \to \infty} \|\mathcal{R} f -
\mathcal{R}_{\delta^n}^{\mathrm{pd}} f\|_{L^2(\mathcal{S})} = 0$ when
$\delta_\phi^n, \delta_s^n \to 0$ and $\delta_x^n / \delta_s^n \to 0$ (which implies
$\delta_x^n \to 0$). -/
theorem tendsto_full_pixelRadonCLM (G : ℕ → SinogramGrid)
    (hδφ : Tendsto (fun n ↦ (G n).deltaPhi) atTop (nhds 0))
    (hδs : Tendsto (fun n ↦ (G n).deltaS) atTop (nhds 0))
    (hratio : Tendsto (fun n ↦ (G n).deltaX / (G n).deltaS) atTop (nhds 0))
    (f : ImageL2) :
    Tendsto (fun n ↦ pixelRadonCLM (G n) f) atTop (nhds (radonCLM f)) := by
  rw [radonCLM_def]
  exact tendsto_pixelRadonCLM Real.pi_pos.le G hδφ hδs hratio f

end FullAngleSOTConvergence

section SparseAngleSOTConvergence

/-- Operator norm bound for `sparseRayRadonCLM G` when $\delta_s / \delta_x \le c$. -/
theorem norm_sparseRayRadonCLM_le {F : SparseAngleSet} (G : SparseAngleGrid F) {c : ℝ}
    (hc : G.toSinogramGrid.deltaS / G.toSinogramGrid.deltaX ≤ c) :
    ‖sparseRayRadonCLM G‖ ≤ Real.sqrt (Real.sqrt 8 * Real.pi * (1 + Real.sqrt 8 * c)) := by
  rw [sparseRayRadonCLM_def, norm_sparseConvRadonCLM_eq, ← rayRadonCLM_def]
  simpa only [sub_zero] using norm_rayRadonCLM_le G.toSinogramGrid hc

/-- Operator norm bound for `sparseRayBackprojCLM G` when $\delta_s / \delta_x \le c$. -/
theorem norm_sparseRayBackprojCLM_le {F : SparseAngleSet} (G : SparseAngleGrid F) {c : ℝ}
    (hc : G.toSinogramGrid.deltaS / G.toSinogramGrid.deltaX ≤ c) :
    ‖sparseRayBackprojCLM G‖ ≤ Real.sqrt (Real.sqrt 8 * Real.pi * (1 + Real.sqrt 8 * c)) := by
  rw [sparseRayBackprojCLM_def, norm_sparseConvBackprojCLM_eq, ← sparseRayRadonCLM_def]
  exact norm_sparseRayRadonCLM_le G hc

/-- Operator norm bound for `sparsePixelRadonCLM G` when $\delta_x / \delta_s \le c$. -/
theorem norm_sparsePixelRadonCLM_le {F : SparseAngleSet} (G : SparseAngleGrid F) {c : ℝ}
    (hc : G.toSinogramGrid.deltaX / G.toSinogramGrid.deltaS ≤ c) :
    ‖sparsePixelRadonCLM G‖ ≤ Real.sqrt (4 * Real.sqrt 2 * Real.pi * (c + 1)) := by
  rw [sparsePixelRadonCLM_def, norm_sparseConvRadonCLM_eq, ← pixelRadonCLM_def]
  simpa only [sub_zero] using norm_pixelRadonCLM_le G.toSinogramGrid hc

/-- Operator norm bound for `sparsePixelBackprojCLM G` when $\delta_x / \delta_s \le c$. -/
theorem norm_sparsePixelBackprojCLM_le {F : SparseAngleSet} (G : SparseAngleGrid F) {c : ℝ}
    (hc : G.toSinogramGrid.deltaX / G.toSinogramGrid.deltaS ≤ c) :
    ‖sparsePixelBackprojCLM G‖ ≤ Real.sqrt (4 * Real.sqrt 2 * Real.pi * (c + 1)) := by
  rw [sparsePixelBackprojCLM_def, norm_sparseConvBackprojCLM_eq, ← sparsePixelRadonCLM_def]
  exact norm_sparsePixelRadonCLM_le G hc

/-- Sparse-angle strong operator topology convergence
$\mathcal{R}_{\delta^n, \mathbb{F}}^{\mathrm{rd}} \to \mathcal{R}_{\mathbb{F}}$ on
$L^2(\mathcal{S}_{\mathbb{F}})$ when $\delta_x^n, \delta_s^n \to 0$ and
$\delta_s^n / \delta_x^n \le c$ for a fixed angle set $\mathbb{F}$. -/
theorem tendsto_sparseRayRadonCLM {F : SparseAngleSet} (G : ℕ → SparseAngleGrid F)
    (hδx : Tendsto (fun n ↦ (G n).toSinogramGrid.deltaX) atTop (nhds 0))
    (hδs : Tendsto (fun n ↦ (G n).toSinogramGrid.deltaS) atTop (nhds 0))
    {c : ℝ} (hc : ∀ n, (G n).toSinogramGrid.deltaS / (G n).toSinogramGrid.deltaX ≤ c)
    (f : ImageL2) :
    Tendsto (fun n ↦ sparseRayRadonCLM (G n) f) atTop (nhds (sparseRadonCLM F f)) := by
  refine tendsto_clm_of_eventually_norm_le_of_dense
    (fun n ↦ sparseRayRadonCLM (G n)) (sparseRadonCLM F) f
    ⟨Real.sqrt (Real.sqrt 8 * Real.pi * (1 + Real.sqrt 8 * c)),
      Filter.Eventually.of_forall fun n ↦ norm_sparseRayRadonCLM_le (G n) (hc n)⟩
    fun δ hδ ↦ ?_
  obtain ⟨φ, hφ_smooth, hφ_comp, hφ_supp, hφ_mem, hφ_dist⟩ :=
    exists_contDiff_hasCompactSupport_imageL2_approx f hδ
  obtain ⟨L, M, hL, _, hM, hLip⟩ :=
    exists_lipschitz_and_bound_of_contDiff_hasCompactSupport hφ_smooth hφ_comp
  refine ⟨hφ_mem.toLp φ, hφ_dist, tendsto_of_norm_sub_le_eventually
    (Filter.Eventually.of_forall fun n ↦
      norm_sparseRadonCLM_sub_sparseRayRadonCLM_le (G n) hφ_smooth.continuous hφ_comp hφ_supp
        hφ_mem hL hM hLip) ?_⟩
  exact tendsto_const_mul_zero (Real.sqrt (2 * Real.pi)) <|
    tendsto_mul_const_zero L <|
      tendsto_const_mul_zero 4 (tendsto_add_zero hδx hδs)

/-- Sparse-angle strong operator topology convergence
$\mathcal{R}_{\delta^n, \mathbb{F}}^{\mathrm{rd}*} \to \mathcal{R}_{\mathbb{F}}^*$ on
$L^2(\Omega)$ when $\delta_x^n, \delta_s^n \to 0$ and $\delta_s^n / \delta_x^n \to 0$ for a fixed
angle set $\mathbb{F}$. -/
theorem tendsto_sparseRayBackprojCLM {F : SparseAngleSet} (G : ℕ → SparseAngleGrid F)
    (hδx : Tendsto (fun n ↦ (G n).toSinogramGrid.deltaX) atTop (nhds 0))
    (hδs : Tendsto (fun n ↦ (G n).toSinogramGrid.deltaS) atTop (nhds 0))
    (hratio : Tendsto
      (fun n ↦ (G n).toSinogramGrid.deltaS / (G n).toSinogramGrid.deltaX) atTop (nhds 0))
    (g : SparseSinogramL2 F) :
    Tendsto (fun n ↦ sparseRayBackprojCLM (G n) g) atTop
      (nhds (sparseBackprojectionCLM F g)) := by
  have hev_rat : ∀ᶠ n in atTop, (G n).toSinogramGrid.deltaS / (G n).toSinogramGrid.deltaX ≤ 1 :=
    (hratio.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  refine tendsto_clm_of_eventually_norm_le_of_dense
    (fun n ↦ sparseRayBackprojCLM (G n)) (sparseBackprojectionCLM F) g
    ⟨Real.sqrt (Real.sqrt 8 * Real.pi * (1 + Real.sqrt 8 * 1)),
      hev_rat.mono fun n hn ↦ norm_sparseRayBackprojCLM_le (G n) hn⟩
    fun δ hδ ↦ ?_
  obtain ⟨ψ, hψ_reg, ⟨c, hc_Ioo, hc_van⟩, hψ_mem, hψ_dist⟩ :=
    exists_contDiff_hasCompactSupport_sparseSinogramL2_approx F g hδ
  obtain ⟨L, M, hL, hM_nn, hM, hLip⟩ := exists_sparse_slice_lipschitz_and_bound F hψ_reg
  have hev_marg : ∀ᶠ n in atTop, c ≤ 1 - (G n).toSinogramGrid.deltaX / Real.sqrt 2 :=
    eventually_margin_le hc_Ioo.2 (Real.sqrt_pos.mpr zero_lt_two) hδx
  refine ⟨hψ_mem.toLp ψ, hψ_dist, tendsto_of_norm_sub_le_eventually
    (b := fun n ↦ 2 * (Real.pi * (L * ((G n).toSinogramGrid.deltaX / Real.sqrt 2) +
      M * (Real.sqrt 8 * ((G n).toSinogramGrid.deltaS / (G n).toSinogramGrid.deltaX)) +
      ((1 + Real.sqrt 8) * L) *
        ((G n).toSinogramGrid.deltaX / Real.sqrt 2 + (G n).toSinogramGrid.deltaS / 2))))
    ?_ ?_⟩
  · filter_upwards [hev_rat, hev_marg] with n hrat hmarg
    have h1 := norm_sparseBackprojectionCLM_sub_sparseRayBackprojCLM_le (G n)
      (fun q ↦ (hψ_reg q).1.continuous) (fun q ↦ (hψ_reg q).2.1) hψ_mem hL hM_nn hM hLip hc_van
      hmarg
    let G₀ := (G n).toSinogramGrid
    have hrat0 : G₀.deltaS / G₀.deltaX ≤ 1 := hrat
    have hfac_le : (1 + Real.sqrt 8 * (G₀.deltaS / G₀.deltaX)) * L ≤ (1 + Real.sqrt 8) * L :=
      mul_le_mul_of_nonneg_right (by nlinarith [Real.sqrt_nonneg 8]) hL
    have hstep_nn : 0 ≤ G₀.deltaX / Real.sqrt 2 + G₀.deltaS / 2 := by
      have hx := G₀.deltaX_pos; have hs := G₀.deltaS_pos
      positivity
    have hterm_le := mul_le_mul_of_nonneg_right hfac_le hstep_nn
    refine h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le) zero_le_two)
    change L * (G₀.deltaX / Real.sqrt 2) + M * (Real.sqrt 8 * (G₀.deltaS / G₀.deltaX)) +
        (1 + Real.sqrt 8 * (G₀.deltaS / G₀.deltaX)) * L *
          (G₀.deltaX / Real.sqrt 2 + G₀.deltaS / 2) ≤
      L * (G₀.deltaX / Real.sqrt 2) + M * (Real.sqrt 8 * (G₀.deltaS / G₀.deltaX)) +
        (1 + Real.sqrt 8) * L * (G₀.deltaX / Real.sqrt 2 + G₀.deltaS / 2)
    linarith
  · exact tendsto_const_mul_zero 2 <| tendsto_const_mul_zero Real.pi <|
      tendsto_add_zero
        (tendsto_add_zero
          (tendsto_const_mul_zero L (tendsto_div_const_zero (Real.sqrt 2) hδx))
          (tendsto_const_mul_zero M (tendsto_const_mul_zero (Real.sqrt 8) hratio)))
        (tendsto_const_mul_zero ((1 + Real.sqrt 8) * L)
          (tendsto_add_zero (tendsto_div_const_zero (Real.sqrt 2) hδx)
            (tendsto_div_const_zero 2 hδs)))

/-- Sparse-angle strong operator topology convergence
$\mathcal{R}_{\delta^n, \mathbb{F}}^{\mathrm{pd}*} \to \mathcal{R}_{\mathbb{F}}^*$ on
$L^2(\Omega)$ when $\delta_x^n, \delta_s^n \to 0$ and $\delta_x^n / \delta_s^n \le c$ for a fixed
angle set $\mathbb{F}$. -/
theorem tendsto_sparsePixelBackprojCLM {F : SparseAngleSet} (G : ℕ → SparseAngleGrid F)
    (hδx : Tendsto (fun n ↦ (G n).toSinogramGrid.deltaX) atTop (nhds 0))
    (hδs : Tendsto (fun n ↦ (G n).toSinogramGrid.deltaS) atTop (nhds 0))
    {c : ℝ} (hc : ∀ n, (G n).toSinogramGrid.deltaX / (G n).toSinogramGrid.deltaS ≤ c)
    (g : SparseSinogramL2 F) :
    Tendsto (fun n ↦ sparsePixelBackprojCLM (G n) g) atTop
      (nhds (sparseBackprojectionCLM F g)) := by
  refine tendsto_clm_of_eventually_norm_le_of_dense
    (fun n ↦ sparsePixelBackprojCLM (G n)) (sparseBackprojectionCLM F) g
    ⟨Real.sqrt (4 * Real.sqrt 2 * Real.pi * (c + 1)),
      Filter.Eventually.of_forall fun n ↦ norm_sparsePixelBackprojCLM_le (G n) (hc n)⟩
    fun δ hδ ↦ ?_
  obtain ⟨ψ, hψ_reg, ⟨c₀, hc₀_Ioo, hc₀_van⟩, hψ_mem, hψ_dist⟩ :=
    exists_contDiff_hasCompactSupport_sparseSinogramL2_approx F g hδ
  obtain ⟨L, M, hL, hM_nn, hM, hLip⟩ := exists_sparse_slice_lipschitz_and_bound F hψ_reg
  have hev_marg : ∀ᶠ n in atTop, c₀ ≤ 1 - (G n).toSinogramGrid.deltaS / 2 :=
    eventually_margin_le hc₀_Ioo.2 zero_lt_two hδs
  refine ⟨hψ_mem.toLp ψ, hψ_dist, tendsto_of_norm_sub_le_eventually
    (hev_marg.mono fun n hmarg ↦
      norm_sparseBackprojectionCLM_sub_sparsePixelBackprojCLM_le (G n)
        (fun q ↦ (hψ_reg q).1.continuous) (fun q ↦ (hψ_reg q).2.1) hψ_mem hL hM_nn hM hLip
        hc₀_van hmarg) ?_⟩
  exact tendsto_const_mul_zero 2 <| tendsto_const_mul_zero (Real.pi * L) <|
    tendsto_add_zero (tendsto_div_const_zero (Real.sqrt 2) hδx)
      (tendsto_div_const_zero 2 (tendsto_const_mul_zero 3 hδs))

/-- Sparse-angle strong operator topology convergence
$\mathcal{R}_{\delta^n, \mathbb{F}}^{\mathrm{pd}} \to \mathcal{R}_{\mathbb{F}}$ on
$L^2(\mathcal{S}_{\mathbb{F}})$ when $\delta_s^n \to 0$ and $\delta_x^n / \delta_s^n \to 0$
(which implies $\delta_x^n \to 0$) for a fixed angle set $\mathbb{F}$. -/
theorem tendsto_sparsePixelRadonCLM {F : SparseAngleSet} (G : ℕ → SparseAngleGrid F)
    (hδs : Tendsto (fun n ↦ (G n).toSinogramGrid.deltaS) atTop (nhds 0))
    (hratio : Tendsto
      (fun n ↦ (G n).toSinogramGrid.deltaX / (G n).toSinogramGrid.deltaS) atTop (nhds 0))
    (f : ImageL2) :
    Tendsto (fun n ↦ sparsePixelRadonCLM (G n) f) atTop (nhds (sparseRadonCLM F f)) := by
  have hev_rat : ∀ᶠ n in atTop, (G n).toSinogramGrid.deltaX / (G n).toSinogramGrid.deltaS ≤ 1 :=
    (hratio.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  refine tendsto_clm_of_eventually_norm_le_of_dense
    (fun n ↦ sparsePixelRadonCLM (G n)) (sparseRadonCLM F) f
    ⟨Real.sqrt (4 * Real.sqrt 2 * Real.pi * (1 + 1)),
      hev_rat.mono fun n hn ↦ norm_sparsePixelRadonCLM_le (G n) hn⟩
    fun δ hδ ↦ ?_
  obtain ⟨φ, hφ_smooth, hφ_comp, hφ_supp, hφ_mem, hφ_dist⟩ :=
    exists_contDiff_hasCompactSupport_imageL2_approx f hδ
  obtain ⟨L, _, hL, _, _, hLip⟩ :=
    exists_lipschitz_and_bound_of_contDiff_hasCompactSupport hφ_smooth hφ_comp
  let u := hφ_mem.toLp φ
  refine ⟨u, hφ_dist, tendsto_of_norm_sub_le_eventually
    (b := fun n ↦ Real.sqrt Real.pi *
      (4 * (3 * Real.sqrt 2 * L * (G n).toSinogramGrid.deltaS +
        (Real.sqrt 2 * ‖u‖) *
          ((G n).toSinogramGrid.deltaX / (G n).toSinogramGrid.deltaS))))
    ?_ ?_⟩
  · filter_upwards [hev_rat] with n hrat
    have h1 := norm_sparseRadonCLM_sub_sparsePixelRadonCLM_le (G n) hφ_smooth.continuous hφ_comp
      hφ_supp hφ_mem hL hLip
    let G₀ := (G n).toSinogramGrid
    have hr_nn : 0 ≤ G₀.deltaX / G₀.deltaS := div_nonneg G₀.deltaX_pos.le G₀.deltaS_pos.le
    have hsq_le : Real.sqrt (1 + G₀.deltaX / G₀.deltaS) ≤ Real.sqrt 2 :=
      Real.sqrt_le_sqrt (by change G₀.deltaX / G₀.deltaS ≤ 1 at hrat; linarith)
    have hterm_le :
        Real.sqrt (1 + G₀.deltaX / G₀.deltaS) * (G₀.deltaX / G₀.deltaS) * ‖u‖ ≤
          (Real.sqrt 2 * ‖u‖) * (G₀.deltaX / G₀.deltaS) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsq_le hr_nn) (norm_nonneg u)
      exact hm.trans_eq (by ring)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    change 4 * (3 * Real.sqrt 2 * L * G₀.deltaS +
        Real.sqrt (1 + G₀.deltaX / G₀.deltaS) * (G₀.deltaX / G₀.deltaS) * ‖u‖) ≤
      4 * (3 * Real.sqrt 2 * L * G₀.deltaS +
        Real.sqrt 2 * ‖u‖ * (G₀.deltaX / G₀.deltaS))
    linarith
  · exact tendsto_const_mul_zero (Real.sqrt Real.pi) <|
      tendsto_const_mul_zero 4 <|
        tendsto_add_zero
          (tendsto_const_mul_zero (3 * Real.sqrt 2 * L) hδs)
          (tendsto_const_mul_zero (Real.sqrt 2 * ‖u‖) hratio)

end SparseAngleSOTConvergence

section ConcreteNonVacuityWitnesses

/-- Spatial step formula `(uniformSinogramGrid nx nphi ns ...).deltaX = 2 / nx`. -/
theorem uniformSinogramGrid_deltaX (nx nphi ns : ℕ) (hnx : 0 < nx) (hnphi : 0 < nphi)
    (hns : 0 < ns) :
    (uniformSinogramGrid nx nphi ns hnx hnphi hns).deltaX = 2 / (nx : ℝ) := by
  rw [LimitedAngleGrid.deltaX_def, gridStep_def]; rfl

/-- Detector step formula `(uniformSinogramGrid nx nphi ns ...).deltaS = 2 / ns`. -/
theorem uniformSinogramGrid_deltaS (nx nphi ns : ℕ) (hnx : 0 < nx) (hnphi : 0 < nphi)
    (hns : 0 < ns) :
    (uniformSinogramGrid nx nphi ns hnx hnphi hns).deltaS = 2 / (ns : ℝ) := by
  rw [LimitedAngleGrid.deltaS_def, gridStep_def]; rfl

/-- Angular mesh bound `(uniformSinogramGrid nx nphi ns ...).deltaPhi ≤ 2 * π / nphi`. -/
theorem uniformSinogramGrid_deltaPhi_le (nx nphi ns : ℕ) (hnx : 0 < nx) (hnphi : 0 < nphi)
    (hns : 0 < ns) :
    (uniformSinogramGrid nx nphi ns hnx hnphi hns).deltaPhi ≤ 2 * Real.pi / (nphi : ℝ) := by
  let G := uniformSinogramGrid nx nphi ns hnx hnphi hns
  let h := Real.pi / (nphi : ℝ)
  have hh_pos : 0 < h := div_pos Real.pi_pos (Nat.cast_pos.mpr hnphi)
  rw [LimitedAngleGrid.deltaPhi_def]
  refine (Finset.sup'_le_iff _ _).mpr fun q _ ↦ ?_
  change G.angleCellLength q ≤ 2 * Real.pi / (nphi : ℝ)
  rw [LimitedAngleGrid.angleCellLength_def, LimitedAngleGrid.angleCellUpper_def,
    LimitedAngleGrid.angleCellLower_def]
  have hphi_val : ∀ r : Fin G.nphi, G.phi r = (r.1 : ℝ) * h := fun _ ↦ rfl
  have hpi_eq : Real.pi = (nphi : ℝ) * h :=
    (mul_div_cancel₀ Real.pi (Nat.cast_pos.mpr hnphi).ne').symm
  have hrhs : 2 * Real.pi / (nphi : ℝ) = 2 * h := by dsimp [h]; ring
  rw [hrhs]
  split_ifs with hlast hzero hzero'
  · change Real.pi - 0 ≤ 2 * h
    have hn1 : nphi = 1 := by change q.1 = 0 at hzero; change q.1 + 1 = nphi at hlast; omega
    subst hn1
    dsimp [h]; norm_num; linarith [Real.pi_pos]
  · rw [hphi_val, hphi_val]
    have hge1 : 1 ≤ q.1 := Nat.pos_of_ne_zero hzero
    have hpred : (((q.1 - 1 : ℕ) : ℝ)) = (q.1 : ℝ) - 1 := by
      rw [Nat.cast_sub hge1, Nat.cast_one]
    have hn_eq : (nphi : ℝ) = (q.1 : ℝ) + 1 := by exact_mod_cast hlast.symm
    change Real.pi - (((q.1 - 1 : ℕ) : ℝ) * h + (q.1 : ℝ) * h) / 2 ≤ 2 * h
    rw [hpred]; nlinarith [hpi_eq, hn_eq]
  · rw [hphi_val, hphi_val]
    have hq0 : (q.1 : ℝ) = 0 := by exact_mod_cast hzero'
    change ((q.1 : ℝ) * h + (((q.1 + 1 : ℕ) : ℝ)) * h) / 2 - 0 ≤ 2 * h
    push_cast; rw [hq0]; linarith
  · rw [hphi_val, hphi_val, hphi_val]
    have hge1 : 1 ≤ q.1 := Nat.pos_of_ne_zero hzero'
    have hpred : (((q.1 - 1 : ℕ) : ℝ)) = (q.1 : ℝ) - 1 := by
      rw [Nat.cast_sub hge1, Nat.cast_one]
    change ((q.1 : ℝ) * h + (((q.1 + 1 : ℕ) : ℝ)) * h) / 2 -
        ((((q.1 - 1 : ℕ) : ℝ)) * h + (q.1 : ℝ) * h) / 2 ≤ 2 * h
    push_cast; rw [hpred]; linarith

private lemma tendsto_const_div_succ_atTop (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 1)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma exists_nonzero_imageL2_and_sinogramL2 :
    (∃ f : ImageL2, f ≠ 0) ∧ (∃ g : SinogramL2, g ≠ 0) := by
  refine ⟨⟨(memLp_const (1 : ℝ)).toLp (fun _ ↦ 1), fun h0 ↦ ?_⟩,
    ⟨(memLp_const (1 : ℝ)).toLp (fun _ ↦ 1), fun h0 ↦ ?_⟩⟩
  · have hsq : ‖((memLp_const (1 : ℝ)).toLp (fun _ ↦ 1) : ImageL2)‖ ^ 2 = 0 := by
      rw [h0, norm_zero]; norm_num
    rw [norm_toLp_sq] at hsq
    simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at hsq
    have hpos : 0 < (volume radonSpatialDomain).toReal := ENNReal.toReal_pos
      (by rw [radonSpatialDomain_def]
          exact (Metric.measure_ball_pos volume 0 zero_lt_one).ne')
      (volume_radonSpatialDomain_le_four.trans_lt ENNReal.ofReal_lt_top).ne
    linarith
  · have hsq : ‖((memLp_const (1 : ℝ)).toLp (fun _ ↦ 1) : SinogramL2)‖ ^ 2 = 0 := by
      rw [h0, norm_zero]; norm_num
    rw [norm_toLp_sq] at hsq
    simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at hsq
    have hvol : volume (limitedSinogramDomain 0 Real.pi) =
        ENNReal.ofReal Real.pi * ENNReal.ofReal 2 := by
      rw [limitedSinogramDomain_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
        Real.volume_Ioo, sub_zero, show (1 : ℝ) - -1 = 2 by norm_num]
    have hpos : 0 < (volume (limitedSinogramDomain 0 Real.pi)).toReal := by
      rw [hvol, ← ENNReal.ofReal_mul Real.pi_pos.le,
        ENNReal.toReal_ofReal (by positivity)]
      positivity
    linarith

/-- Concrete non-vacuity witness for the balanced resolution regime ($\delta_x^n = \delta_s^n$):
exhibits an explicit sequence of uniform full-angle grids $G_n$ ($N_x = N_\phi = N_s = n + 1$) and
nonzero $f \in L^2(\Omega)$, $g \in L^2(\mathcal{S})$ satisfying all hypotheses and conclusions of
full-angle ray-driven forward and pixel-driven backprojection SOT convergence. -/
theorem exists_balanced_sot_convergence_witness :
    ∃ (G : ℕ → SinogramGrid) (f : ImageL2) (g : SinogramL2),
      f ≠ 0 ∧ g ≠ 0 ∧
      Tendsto (fun n ↦ (G n).deltaX) atTop (nhds 0) ∧
      Tendsto (fun n ↦ (G n).deltaPhi) atTop (nhds 0) ∧
      Tendsto (fun n ↦ (G n).deltaS) atTop (nhds 0) ∧
      (∀ n, (G n).deltaS / (G n).deltaX ≤ 1) ∧
      (∀ n, (G n).deltaX / (G n).deltaS ≤ 1) ∧
      Tendsto (fun n ↦ rayRadonCLM (G n) f) atTop (nhds (radonCLM f)) ∧
      Tendsto (fun n ↦ pixelBackprojCLM (G n) g) atTop (nhds (backprojectionCLM g)) := by
  rcases exists_nonzero_imageL2_and_sinogramL2 with ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
  let G : ℕ → SinogramGrid := fun n ↦
    uniformSinogramGrid (n + 1) (n + 1) (n + 1) (Nat.succ_pos n) (Nat.succ_pos n) (Nat.succ_pos n)
  have hδx : Tendsto (fun n ↦ (G n).deltaX) atTop (nhds 0) := by
    have heq : (fun n ↦ (G n).deltaX) = fun n : ℕ ↦ 2 / ((n : ℝ) + 1) := by
      ext n; rw [uniformSinogramGrid_deltaX]; push_cast; rfl
    rw [heq]; exact tendsto_const_div_succ_atTop 2
  have hδs : Tendsto (fun n ↦ (G n).deltaS) atTop (nhds 0) := by
    have heq : (fun n ↦ (G n).deltaS) = fun n : ℕ ↦ 2 / ((n : ℝ) + 1) := by
      ext n; rw [uniformSinogramGrid_deltaS]; push_cast; rfl
    rw [heq]; exact tendsto_const_div_succ_atTop 2
  have hδφ : Tendsto (fun n ↦ (G n).deltaPhi) atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(tendsto_const_div_succ_atTop (2 * Real.pi)).eventually (gt_mem_nhds hε)]
      with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (G n).deltaPhi_pos]
    have hle := uniformSinogramGrid_deltaPhi_le (n + 1) (n + 1) (n + 1) (Nat.succ_pos n)
      (Nat.succ_pos n) (Nat.succ_pos n)
    push_cast at hle
    exact hle.trans_lt hn
  have hrat1 : ∀ n, (G n).deltaS / (G n).deltaX ≤ 1 := fun n ↦ by
    rw [uniformSinogramGrid_deltaS, uniformSinogramGrid_deltaX,
      div_self (div_pos zero_lt_two (Nat.cast_pos.mpr (Nat.succ_pos n))).ne']
  have hrat2 : ∀ n, (G n).deltaX / (G n).deltaS ≤ 1 := fun n ↦ by
    rw [uniformSinogramGrid_deltaX, uniformSinogramGrid_deltaS,
      div_self (div_pos zero_lt_two (Nat.cast_pos.mpr (Nat.succ_pos n))).ne']
  exact ⟨G, f, g, hf, hg, hδx, hδφ, hδs, hrat1, hrat2,
    tendsto_full_rayRadonCLM G hδx hδφ hδs hrat1 f,
    tendsto_full_pixelBackprojCLM G hδx hδφ hδs hrat2 g⟩

/-- Concrete non-vacuity witness for both unbalanced resolution regimes
($\delta_s^n / \delta_x^n \to 0$ via $N_s = (n+1)^2, N_x = n+1$, and
$\delta_x^n / \delta_s^n \to 0$ via $N_x = (n+1)^2, N_s = n+1$), instantiating full-angle
ray-driven backprojection and pixel-driven forward SOT convergence on nonzero inputs. -/
theorem exists_unbalanced_sot_convergence_witness :
    ∃ (G_ray G_pix : ℕ → SinogramGrid) (f : ImageL2) (g : SinogramL2),
      f ≠ 0 ∧ g ≠ 0 ∧
      Tendsto (fun n ↦ (G_ray n).deltaS / (G_ray n).deltaX) atTop (nhds 0) ∧
      Tendsto (fun n ↦ (G_pix n).deltaX / (G_pix n).deltaS) atTop (nhds 0) ∧
      Tendsto (fun n ↦ rayBackprojCLM (G_ray n) g) atTop (nhds (backprojectionCLM g)) ∧
      Tendsto (fun n ↦ pixelRadonCLM (G_pix n) f) atTop (nhds (radonCLM f)) := by
  rcases exists_nonzero_imageL2_and_sinogramL2 with ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
  let G_ray : ℕ → SinogramGrid := fun n ↦
    uniformSinogramGrid (n + 1) (n + 1) ((n + 1) ^ 2)
      (Nat.succ_pos n) (Nat.succ_pos n) (Nat.pow_pos (Nat.succ_pos n))
  let G_pix : ℕ → SinogramGrid := fun n ↦
    uniformSinogramGrid ((n + 1) ^ 2) (n + 1) (n + 1)
      (Nat.pow_pos (Nat.succ_pos n)) (Nat.succ_pos n) (Nat.succ_pos n)
  have h1_conv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_div_succ_atTop 1
  have h2_conv : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_div_succ_atTop 2
  have hsq_le : ∀ n : ℕ, 2 / (((n + 1) ^ 2 : ℕ) : ℝ) ≤ 2 / ((n : ℝ) + 1) := fun n ↦ by
    refine div_le_div_of_nonneg_left zero_le_two (by positivity) ?_
    push_cast; nlinarith
  have hray_x : Tendsto (fun n ↦ (G_ray n).deltaX) atTop (nhds 0) := by
    have heq : (fun n ↦ (G_ray n).deltaX) = fun n : ℕ ↦ 2 / ((n : ℝ) + 1) := by
      ext n; rw [uniformSinogramGrid_deltaX]; push_cast; rfl
    rw [heq]; exact h2_conv
  have hray_s : Tendsto (fun n ↦ (G_ray n).deltaS) atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [h2_conv.eventually (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (G_ray n).deltaS_pos, uniformSinogramGrid_deltaS]
    exact (hsq_le n).trans_lt hn
  have hray_φ : Tendsto (fun n ↦ (G_ray n).deltaPhi) atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(tendsto_const_div_succ_atTop (2 * Real.pi)).eventually (gt_mem_nhds hε)]
      with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (G_ray n).deltaPhi_pos]
    have hle := uniformSinogramGrid_deltaPhi_le (n + 1) (n + 1) ((n + 1) ^ 2)
      (Nat.succ_pos n) (Nat.succ_pos n) (Nat.pow_pos (Nat.succ_pos n))
    push_cast at hle; exact hle.trans_lt hn
  have hray_rat : Tendsto (fun n ↦ (G_ray n).deltaS / (G_ray n).deltaX) atTop (nhds 0) := by
    have heq : (fun n ↦ (G_ray n).deltaS / (G_ray n).deltaX) =
        fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
      ext n; rw [uniformSinogramGrid_deltaS, uniformSinogramGrid_deltaX]
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp
    rw [heq]; exact h1_conv
  have hpix_s : Tendsto (fun n ↦ (G_pix n).deltaS) atTop (nhds 0) := by
    have heq : (fun n ↦ (G_pix n).deltaS) = fun n : ℕ ↦ 2 / ((n : ℝ) + 1) := by
      ext n; rw [uniformSinogramGrid_deltaS]; push_cast; rfl
    rw [heq]; exact h2_conv
  have hpix_φ : Tendsto (fun n ↦ (G_pix n).deltaPhi) atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(tendsto_const_div_succ_atTop (2 * Real.pi)).eventually (gt_mem_nhds hε)]
      with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (G_pix n).deltaPhi_pos]
    have hle := uniformSinogramGrid_deltaPhi_le ((n + 1) ^ 2) (n + 1) (n + 1)
      (Nat.pow_pos (Nat.succ_pos n)) (Nat.succ_pos n) (Nat.succ_pos n)
    push_cast at hle; exact hle.trans_lt hn
  have hpix_rat : Tendsto (fun n ↦ (G_pix n).deltaX / (G_pix n).deltaS) atTop (nhds 0) := by
    have heq : (fun n ↦ (G_pix n).deltaX / (G_pix n).deltaS) =
        fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
      ext n; rw [uniformSinogramGrid_deltaX, uniformSinogramGrid_deltaS]
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp
    rw [heq]; exact h1_conv
  exact ⟨G_ray, G_pix, f, g, hf, hg, hray_rat, hpix_rat,
    tendsto_full_rayBackprojCLM G_ray hray_x hray_φ hray_s hray_rat g,
    tendsto_full_pixelRadonCLM G_pix hpix_φ hpix_s hpix_rat f⟩

/-- Concrete non-vacuity witness for sparse-angle SOT convergence on a fixed single-angle set
$\mathbb{F} = \{0\}$ without angular mesh refinement. -/
theorem exists_sparse_sot_convergence_witness :
    ∃ (F : SparseAngleSet) (G : ℕ → SparseAngleGrid F) (f : ImageL2) (g : SparseSinogramL2 F),
      f ≠ 0 ∧ g ≠ 0 ∧
      Tendsto (fun n ↦ sparseRayRadonCLM (G n) f) atTop (nhds (sparseRadonCLM F f)) ∧
      Tendsto (fun n ↦ sparsePixelBackprojCLM (G n) g) atTop
        (nhds (sparseBackprojectionCLM F g)) := by
  rcases exists_nonzero_imageL2_and_sinogramL2 with ⟨⟨f, hf⟩, _⟩
  let F : SparseAngleSet :=
    { nphi := 1
      nphi_pos := zero_lt_one
      phi := fun _ ↦ 0
      phi_strictMono := fun a b hab ↦ absurd (Subsingleton.elim a b) hab.ne
      phi_mem := fun _ ↦ ⟨le_rfl, Real.pi_pos⟩ }
  let G : ℕ → SparseAngleGrid F := fun n ↦
    { nx := n + 1, ns := n + 1, nx_pos := Nat.succ_pos n, ns_pos := Nat.succ_pos n }
  let g : SparseSinogramL2 F := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hg : g ≠ 0 := fun h0 ↦ by
    have hsq : ‖g‖ ^ 2 = 0 := by rw [h0, norm_zero]; norm_num
    rw [norm_toLp_sq] at hsq
    simp only [one_pow] at hsq
    rw [integral_sparseSinogramMeasure F (integrable_const (1 : ℝ))] at hsq
    simp only [smul_eq_mul, setIntegral_const, mul_one, Measure.real_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - -1),
      ← Finset.sum_mul, F.sum_angleCellLength] at hsq
    linarith [Real.pi_pos]
  have hδx : Tendsto (fun n ↦ (G n).toSinogramGrid.deltaX) atTop (nhds 0) := by
    have heq : (fun n ↦ (G n).toSinogramGrid.deltaX) = fun n : ℕ ↦ 2 / ((n : ℝ) + 1) := by
      ext n
      rw [LimitedAngleGrid.deltaX_def, SparseAngleGrid.toSinogramGrid_nx, gridStep_def]
      dsimp [G]; push_cast; rfl
    rw [heq]; exact tendsto_const_div_succ_atTop 2
  have hδs : Tendsto (fun n ↦ (G n).toSinogramGrid.deltaS) atTop (nhds 0) := by
    have heq : (fun n ↦ (G n).toSinogramGrid.deltaS) = fun n : ℕ ↦ 2 / ((n : ℝ) + 1) := by
      ext n
      rw [LimitedAngleGrid.deltaS_def, SparseAngleGrid.toSinogramGrid_ns, gridStep_def]
      dsimp [G]; push_cast; rfl
    rw [heq]; exact tendsto_const_div_succ_atTop 2
  have hrat1 : ∀ n, (G n).toSinogramGrid.deltaS / (G n).toSinogramGrid.deltaX ≤ 1 := fun n ↦ by
    have heq : (G n).toSinogramGrid.deltaS = (G n).toSinogramGrid.deltaX := by
      rw [LimitedAngleGrid.deltaS_def, LimitedAngleGrid.deltaX_def]; rfl
    rw [heq, div_self (G n).toSinogramGrid.deltaX_pos.ne']
  have hrat2 : ∀ n, (G n).toSinogramGrid.deltaX / (G n).toSinogramGrid.deltaS ≤ 1 := fun n ↦ by
    have heq : (G n).toSinogramGrid.deltaX = (G n).toSinogramGrid.deltaS := by
      rw [LimitedAngleGrid.deltaX_def, LimitedAngleGrid.deltaS_def]; rfl
    rw [heq, div_self (G n).toSinogramGrid.deltaS_pos.ne']
  exact ⟨F, G, f, g, hf, hg,
    tendsto_sparseRayRadonCLM G hδx hδs hrat1 f,
    tendsto_sparsePixelBackprojCLM G hδx hδs hrat2 g⟩

end ConcreteNonVacuityWitnesses

end Papers.arxiv_2503_03069
