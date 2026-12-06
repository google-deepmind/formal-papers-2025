module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, "A Novel Interpretation of
   the Radon Transform's Ray- and Pixel-Driven Discretizations under Balanced Resolutions",
   arXiv:2501.11451 (v1), https://arxiv.org/abs/2501.11451, DOI:
   https://doi.org/10.1007/978-3-031-92366-1_11. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11451.Defs
public import Papers.arxiv_2501_11451.GridGeometry
public import Papers.arxiv_2501_11451.WeightsAndLemma1
public import Papers.arxiv_2501_11451.ContinuousOperators
public import Papers.arxiv_2501_11451.ConvolutionalOperators

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Theorem 1: Strong Operator Convergence of Ray- and Pixel-Driven Discretizations

Formalizes Theorem 1 (`Thm_approximation_ray_driven`, tags `(\mathrm{conv}^{\mathrm{rd}})`,
`(\mathrm{conv}^{\mathrm{rd*}})`, `(\mathrm{conv}^{\mathrm{pd*}})`) of Richard Huber's
*A Novel Interpretation of the Radon Transform's Ray- and Pixel-Driven Discretizations under
Balanced Resolutions* (`arXiv:2501.11451v1`) and its joint non-vacuity witness, using only
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2501_11451

open MeasureTheory Set Filter
open scoped Real ENNReal InnerProductSpace BigOperators Topology

/-! ### Common $L^2$, uniform-continuity, and geometry helpers -/

private lemma l2_norm_sq_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ ↦ by
    dsimp only; rw [RCLike.inner_apply, RCLike.conj_to_real, sq])

private lemma norm_sub_le_of_ae_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {u v : Lp ℝ 2 μ} {M : ℝ} (hM : 0 ≤ M)
    (hae : ∀ᵐ x ∂μ, |u x - v x| ≤ M) : ‖u - v‖ ≤ Real.sqrt (μ.real univ) * M := by
  have hsq : ‖u - v‖ ^ 2 ≤ μ.real univ * M ^ 2 := by
    rw [l2_norm_sq_eq, ← smul_eq_mul, ← integral_const]
    refine integral_mono_ae (Lp.memLp (u - v)).integrable_sq (integrable_const (M ^ 2)) ?_
    filter_upwards [Lp.coeFn_sub u v, hae] with x hx1 hx2
    rw [hx1, Pi.sub_apply]
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hx2 2)
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul measureReal_nonneg, Real.sqrt_sq hM])

private lemma norm_unitPerp_sub_le (φ₁ φ₂ : ℝ) : ‖unitPerp φ₁ - unitPerp φ₂‖ ≤ |φ₁ - φ₂| := by
  have hsq : ‖unitPerp φ₁ - unitPerp φ₂‖ ^ 2 = ‖unitDir φ₁ - unitDir φ₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, unitPerp_ofLp_zero, unitPerp_ofLp_one, unitDir_ofLp_zero,
      unitDir_ofLp_one, Real.norm_eq_abs, sq_abs]; ring
  exact (by nlinarith [norm_nonneg (unitPerp φ₁ - unitPerp φ₂),
    norm_nonneg (unitDir φ₁ - unitDir φ₂)] :
    ‖unitPerp φ₁ - unitPerp φ₂‖ ≤ ‖unitDir φ₁ - unitDir φ₂‖).trans (norm_unitDir_sub_le φ₁ φ₂)

private lemma norm_sq_planarFrame (φ s t : ℝ) :
    ‖s • unitDir φ + t • unitPerp φ‖ ^ 2 = s ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitDir_ofLp_zero, unitDir_ofLp_one,
    unitPerp_ofLp_zero, unitPerp_ofLp_one, Real.norm_eq_abs, sq_abs]
  linear_combination (s ^ 2 + t ^ 2) * Real.cos_sq_add_sin_sq φ

private lemma continuous_vanish_props {X : Type*} [PseudoMetricSpace X] {f : X → ℝ}
    {S K : Set X} (hf : Continuous f) (hK : IsCompact K) (hS : ∀ x, x ∉ S → f x = 0)
    (hthick : ∀ x ∈ S, ∀ y, dist x y < 1 → y ∈ K) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x y, dist x y < δ → |f x - f y| ≤ ε) := by
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    refine ⟨max C 0, le_max_right C 0, fun x ↦ ?_⟩
    by_cases hx : x ∈ S
    · rw [← Real.norm_eq_abs]; exact (hC x (hthick x hx x (by simp))).trans (le_max_left C 0)
    · rw [hS x hx, abs_zero]; exact le_max_right C 0
  · obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous hf.continuousOn) ε hε
    refine ⟨min δ 1, lt_min hδ one_pos, fun x y hxy ↦ ?_⟩
    have h1 := hxy.trans_le (min_le_right _ _); have hδ' := hxy.trans_le (min_le_left _ _)
    by_cases hx : x ∈ S
    · exact (Real.dist_eq _ _ ▸ huc x (hthick x hx x (by simp)) y (hthick x hx y h1) hδ').le
    · by_cases hy : y ∈ S
      · exact (Real.dist_eq _ _ ▸ huc x (hthick y hy x (by rwa [dist_comm]))
          y (hthick y hy y (by simp)) hδ').le
      · rw [hS x hx, hS y hy, sub_self, abs_zero]; exact hε.le

private lemma ae_mem_iUnion_pixelOpenSquare (d : Discretization) :
    ∀ᵐ x ∂diskMeasure, ∃ i j : Fin d.Nx, x ∈ d.pixelOpenSquare i j := by
  have hsub : (⋃ ij : Fin d.Nx × Fin d.Nx, d.pixelOpenSquare ij.1 ij.2)ᶜ ∩ unitDiskSet ⊆
      ⋃ ij : Fin d.Nx × Fin d.Nx, frontier (d.pixelSquare ij.1 ij.2) := by
    rintro x ⟨hxnot, hxdisk⟩
    obtain ⟨i, j, hij⟩ := by simpa only [mem_iUnion] using
      d.unitDiskSet_subset_iUnion_pixelSquare hxdisk
    exact mem_iUnion.mpr ⟨(i, j), (d.frontier_pixelSquare_eq_diff i j).symm ▸
      ⟨hij, fun ho ↦ hxnot (mem_iUnion.mpr ⟨(i, j), ho⟩)⟩⟩
  have hnull : diskMeasure (⋃ ij : Fin d.Nx × Fin d.Nx, d.pixelOpenSquare ij.1 ij.2)ᶜ = 0 := by
    rw [unitDiskSet_def] at hsub; rw [diskMeasure_def, Measure.restrict_apply' measurableSet_ball,
      ← le_zero_iff]
    exact (measure_mono hsub).trans_eq
      (measure_iUnion_null fun ij ↦ d.volume_frontier_pixelSquare ij.1 ij.2)
  refine Filter.Eventually.mono (compl_mem_ae_iff.mpr hnull) fun x hx ↦ ?_
  have hx' : x ∈ ⋃ ij : Fin d.Nx × Fin d.Nx, d.pixelOpenSquare ij.1 ij.2 := by_contra fun h ↦ hx h
  obtain ⟨⟨i, j⟩, hij⟩ := mem_iUnion.mp hx'; exact ⟨i, j, hij⟩

private lemma notMem_pixelSquare_of_mem_pixelOpenSquare (d : Discretization)
    {i j i' j' : Fin d.Nx} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ d.pixelOpenSquare i j) (hne : (i', j') ≠ (i, j)) : x ∉ d.pixelSquare i' j' := by
  intro hm
  rw [d.mem_pixelOpenSquare_iff, d.pixelCenter_ofLp_zero, d.pixelCenter_ofLp_one] at hx
  rw [d.mem_pixelSquare_iff, d.pixelCenter_ofLp_zero, d.pixelCenter_ofLp_one] at hm
  have hc : ∀ (a b : Fin d.Nx) (u : ℝ), |u - (((a : ℝ) + 1 / 2) * d.δx - 1)| < d.δx / 2 →
      |u - (((b : ℝ) + 1 / 2) * d.δx - 1)| ≤ d.δx / 2 → b = a := fun a b u hlt hle ↦ by
    rw [abs_lt] at hlt; rw [abs_le] at hle
    have h1 : (a : ℝ) < (b : ℝ) + 1 := (mul_lt_mul_iff_of_pos_right d.δx_pos).mp (by linarith)
    have h2 : (b : ℝ) < (a : ℝ) + 1 := (mul_lt_mul_iff_of_pos_right d.δx_pos).mp (by linarith)
    have h1' : a.1 < b.1 + 1 := by exact_mod_cast h1
    have h2' : b.1 < a.1 + 1 := by exact_mod_cast h2
    exact Fin.ext (by omega)
  exact hne (Prod.ext (hc i i' (x.ofLp 0) hx.1 hm.1) (hc j j' (x.ofLp 1) hx.2 hm.2))

private lemma pixelFunc_on_pixelOpenSquare (d : Discretization) (c : Fin d.Nx → Fin d.Nx → ℝ)
    {i j : Fin d.Nx} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ d.pixelOpenSquare i j) :
    d.pixelFunc c x = c i j := by
  have hsq : x ∈ d.pixelSquare i j := by
    rw [d.mem_pixelOpenSquare_iff] at hx; rw [d.mem_pixelSquare_iff]; exact ⟨hx.1.le, hx.2.le⟩
  have h0 : ∀ i' j' : Fin d.Nx, (i', j') ≠ (i, j) → d.pixelBasis i' j' x = 0 := fun i' j' h ↦ by
    have hnsq := notMem_pixelSquare_of_mem_pixelOpenSquare d hx h
    have hnop : x ∉ d.pixelOpenSquare i' j' := fun ho ↦ by
      rw [d.mem_pixelOpenSquare_iff] at ho
      exact hnsq ((d.mem_pixelSquare_iff i' j' x).mpr ⟨ho.1.le, ho.2.le⟩)
    rw [d.pixelBasis_eq_half_add, indicator_of_notMem hnsq, indicator_of_notMem hnop]; ring
  rw [d.pixelFunc_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [d.pixelBasis_eq_half_add, indicator_of_mem hsq, indicator_of_mem hx]; ring
    · intro j' _ hj'; rw [h0 i j' (fun h ↦ hj' (Prod.mk.inj h).2), mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ ↦ by
      rw [h0 i' j' (fun h ↦ hi' (Prod.mk.inj h).1), mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-! ### Part 1: Ray-driven forward convergence (`equ_thm_ray_radon`,
  tag `(\mathrm{conv}^{\mathrm{rd}})`) -/

private lemma radonFun_eq_setIntegral_Icc {f₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hzero : ∀ x, r ≤ ‖x‖ → f₀ x = 0) (φ s : ℝ) :
    radonFun f₀ (φ, s) = ∫ t in Icc (-1 : ℝ) 1, f₀ (s • unitDir φ + t • unitPerp φ) := by
  rw [radonFun_apply, radonDiskFun_apply, realRadonTransform_apply, ← unitDir_def, ← unitPerp_def]
  have hind : ∀ t : ℝ, (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator f₀
      (s • unitDir φ + t • unitPerp φ) = f₀ (s • unitDir φ + t • unitPerp φ) := fun t ↦ by
    by_cases hm : s • unitDir φ + t • unitPerp φ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    · exact indicator_of_mem hm _
    · rw [indicator_of_notMem hm]; rw [Metric.mem_ball, dist_zero_right, not_lt] at hm
      exact (hzero _ (hr.2.le.trans hm)).symm
  simp_rw [hind]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
  have h1 : 1 < t ^ 2 := by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht; rcases ht with h | h <;> nlinarith
  refine hzero _ ?_
  nlinarith [norm_sq_planarFrame φ s t, norm_nonneg (s • unitDir φ + t • unitPerp φ),
    sq_nonneg s, hr.2]

private lemma abs_radonFun_le {f₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {r M : ℝ}
    (hf₀ : Continuous f₀) (hr : r ∈ Ioo (0 : ℝ) 1) (hzero : ∀ x, r ≤ ‖x‖ → f₀ x = 0)
    (hbd : ∀ x, |f₀ x| ≤ M) (φ s : ℝ) : |radonFun f₀ (φ, s)| ≤ 2 * M := by
  rw [radonFun_eq_setIntegral_Icc hr hzero]
  have hc : Continuous (fun t : ℝ ↦ f₀ (s • unitDir φ + t • unitPerp φ)) :=
    hf₀.comp (continuous_const.add (continuous_id.smul continuous_const))
  exact abs_integral_le_integral_abs.trans ((setIntegral_mono_on hc.abs.integrableOn_Icc
    continuous_const.integrableOn_Icc measurableSet_Icc fun _ _ ↦ hbd _).trans_eq
    (by rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]; ring))

private lemma abs_radonFun_sub_le {f₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {r ε δ : ℝ}
    (hf₀ : Continuous f₀) (hr : r ∈ Ioo (0 : ℝ) 1) (hzero : ∀ x, r ≤ ‖x‖ → f₀ x = 0)
    (huc : ∀ x y, dist x y < δ → |f₀ x - f₀ y| ≤ ε)
    {φ₁ φ₂ s₁ s₂ : ℝ} (hs₂ : |s₂| ≤ 1) (hclose : |s₁ - s₂| + 2 * |φ₁ - φ₂| < δ) :
    |radonFun f₀ (φ₁, s₁) - radonFun f₀ (φ₂, s₂)| ≤ 2 * ε := by
  rw [radonFun_eq_setIntegral_Icc hr hzero φ₁ s₁, radonFun_eq_setIntegral_Icc hr hzero φ₂ s₂]
  have hc1 : Continuous (fun t : ℝ ↦ f₀ (s₁ • unitDir φ₁ + t • unitPerp φ₁)) :=
    hf₀.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hc2 : Continuous (fun t : ℝ ↦ f₀ (s₂ • unitDir φ₂ + t • unitPerp φ₂)) :=
    hf₀.comp (continuous_const.add (continuous_id.smul continuous_const))
  rw [← integral_sub hc1.integrableOn_Icc hc2.integrableOn_Icc]
  refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on (hc1.sub hc2).abs.integrableOn_Icc
    continuous_const.integrableOn_Icc measurableSet_Icc fun t ht ↦ huc _ _ ?_).trans_eq
    (by rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]; ring))
  rw [dist_eq_norm]
  have hdec : (s₁ • unitDir φ₁ + t • unitPerp φ₁) - (s₂ • unitDir φ₂ + t • unitPerp φ₂) =
      ((s₁ - s₂) • unitDir φ₁ + s₂ • (unitDir φ₁ - unitDir φ₂)) +
        t • (unitPerp φ₁ - unitPerp φ₂) := by rw [sub_smul, smul_sub, smul_sub]; abel
  have h1 := mul_le_mul hs₂ (norm_unitDir_sub_le φ₁ φ₂) (norm_nonneg _) zero_le_one
  have h2 := mul_le_mul (abs_le.mpr ht) (norm_unitPerp_sub_le φ₁ φ₂) (norm_nonneg _) zero_le_one
  have h3 : ‖(s₁ • unitDir φ₁ + t • unitPerp φ₁) - (s₂ • unitDir φ₂ + t • unitPerp φ₂)‖ ≤
      ‖(s₁ - s₂) • unitDir φ₁‖ + ‖s₂ • (unitDir φ₁ - unitDir φ₂)‖ +
        ‖t • (unitPerp φ₁ - unitPerp φ₂)‖ := by
    rw [hdec]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  simp only [norm_smul, Real.norm_eq_abs, norm_unitDir, mul_one] at h3; linarith

private lemma abs_radonFun_sub_pixelFunc_le_of_oblique (d : Discretization)
    {f₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {r ε δ : ℝ}
    (hf₀ : Continuous f₀) (hr : r ∈ Ioo (0 : ℝ) 1) (hzero : ∀ x, r ≤ ‖x‖ → f₀ x = 0)
    (huc : ∀ x y, dist x y < δ → |f₀ x - f₀ y| ≤ ε) (hε : 0 ≤ ε)
    (hdx_lt : Real.sqrt 2 / 2 * d.δx < δ) {φ : ℝ} (hsin : Real.sin φ ≠ 0) (hcos : Real.cos φ ≠ 0)
    (s : ℝ) :
    |radonFun f₀ (φ, s) - radonFun (d.pixelFunc fun i j ↦ f₀ (d.pixelCenter i j)) (φ, s)| ≤
      2 * ε := by
  let c : Fin d.Nx → Fin d.Nx → ℝ := fun i j ↦ f₀ (d.pixelCenter i j)
  let L : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ s • unitDir φ + t • unitPerp φ
  have hbad_null : volume ((⋃ k : Fin (d.Nx + 1),
      {(((k : ℝ) * d.δx - 1) - s * Real.cos φ) / (-Real.sin φ)}) ∪
      (⋃ l : Fin (d.Nx + 1), {(((l : ℝ) * d.δx - 1) - s * Real.sin φ) / Real.cos φ})) = 0 :=
    ((Set.finite_iUnion fun _ ↦ Set.finite_singleton _).union
      (Set.finite_iUnion fun _ ↦ Set.finite_singleton _)).measure_zero volume
  have hpt : ∀ᵐ t ∂volume, |(Icc (-1 : ℝ) 1).indicator (fun t ↦ f₀ (L t)) t -
      (Metric.ball 0 1).indicator (d.pixelFunc c) (L t)| ≤
      (Icc (-1 : ℝ) 1).indicator (fun _ ↦ ε) t := by
    refine Filter.Eventually.mono (compl_mem_ae_iff.mpr hbad_null) fun t ht ↦ ?_
    by_cases hball : L t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    · have ht_Icc : t ∈ Icc (-1 : ℝ) 1 := abs_le.mp ((sq_le_one_iff_abs_le_one t).mp
        (by rw [Metric.mem_ball, dist_zero_right] at hball
            nlinarith [norm_sq_planarFrame φ s t, sq_nonneg s, norm_nonneg (L t)]))
      obtain ⟨i, j, hij⟩ := by simpa only [mem_iUnion] using
        d.unitDiskSet_subset_iUnion_pixelSquare (by simpa [unitDiskSet_def] using hball)
      have hc : ∀ (k : Fin d.Nx) (a b : ℝ) (hb : b ≠ 0),
          |a + t * b - (((k : ℝ) + 1 / 2) * d.δx - 1)| = d.δx / 2 →
          t ∈ ⋃ m : Fin (d.Nx + 1), {(((m : ℝ) * d.δx - 1) - a) / b} := fun k a b hb heq ↦ by
        rcases (abs_eq (by linarith [d.δx_pos])).mp heq with h | h
        · refine mem_iUnion.mpr ⟨⟨k.1 + 1, by omega⟩, mem_singleton_iff.mpr ?_⟩
          simp only [Nat.cast_add, Nat.cast_one]; field_simp [hb]; linarith
        · refine mem_iUnion.mpr ⟨⟨k.1, by omega⟩, mem_singleton_iff.mpr ?_⟩
          field_simp [hb]; linarith
      have hop : L t ∈ d.pixelOpenSquare i j := by
        rw [d.mem_pixelSquare_iff] at hij; rw [d.mem_pixelOpenSquare_iff]
        exact ⟨lt_of_le_of_ne hij.1 fun h ↦ ht (Or.inl <| hc i _ _ (neg_ne_zero.mpr hsin)
          (by simpa [L] using h)), lt_of_le_of_ne hij.2 fun h ↦ ht (Or.inr <| hc j _ _ hcos
          (by simpa [L] using h))⟩
      rw [indicator_of_mem ht_Icc, indicator_of_mem hball, indicator_of_mem ht_Icc,
        pixelFunc_on_pixelOpenSquare d c hop]
      exact huc _ _ (by rw [dist_eq_norm]; exact (d.norm_sub_pixelCenter_le hij).trans_lt hdx_lt)
    · rw [indicator_of_notMem hball, sub_zero]; rw [Metric.mem_ball, dist_zero_right,
      not_lt] at hball
      have h0 : (Icc (-1 : ℝ) 1).indicator (fun t ↦ f₀ (L t)) t = 0 := by
        by_cases hm : t ∈ Icc (-1 : ℝ) 1
        · rw [indicator_of_mem hm, hzero _ (hr.2.le.trans hball)]
        · exact indicator_of_notMem hm _
      rw [h0, abs_zero]; exact indicator_nonneg (fun _ _ ↦ hε) _
  have hint_f₀ : Integrable ((Icc (-1 : ℝ) 1).indicator (fun t ↦ f₀ (L t))) volume :=
    (hf₀.comp (continuous_const.add
      (continuous_id.smul continuous_const))).integrableOn_Icc.integrable_indicator
      measurableSet_Icc
  have hint_fn : Integrable (fun t : ℝ ↦ (Metric.ball 0 1).indicator (d.pixelFunc c) (L t))
      volume := by
    have hfull : Integrable (fun t : ℝ ↦ d.pixelFunc c (L t)) volume := by
      simp_rw [d.pixelFunc_apply]
      exact MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
          (integrable_pixelBasis_line d i j φ s).const_mul (c i j)
    have hpre : MeasurableSet (L ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      measurableSet_ball.preimage
        (continuous_const.add (continuous_id.smul continuous_const)).measurable
    rw [show (fun t : ℝ ↦ (Metric.ball 0 1).indicator (d.pixelFunc c) (L t)) =
        (L ⁻¹' Metric.ball 0 1).indicator (fun t ↦ d.pixelFunc c (L t)) from funext fun t ↦ by
      by_cases h : L t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 <;> simp [h]]
    exact hfull.indicator hpre
  rw [radonFun_eq_setIntegral_Icc hr hzero, ← integral_indicator measurableSet_Icc,
    radonFun_apply, radonDiskFun_apply, realRadonTransform_apply, ← unitDir_def, ← unitPerp_def,
    ← integral_sub hint_f₀ hint_fn]
  exact abs_integral_le_integral_abs.trans ((integral_mono_ae (hint_f₀.sub hint_fn).abs
    (continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc) hpt).trans_eq
    (by rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; ring))

private lemma memLp_pixelFunc (d : Discretization) (c : Fin d.Nx → Fin d.Nx → ℝ) :
    MemLp (d.pixelFunc c) 2 diskMeasure := by
  have hb : ∀ i j : Fin d.Nx, MemLp (d.pixelBasis i j) 2 diskMeasure := fun i j ↦ by
    rw [show d.pixelBasis i j = fun x ↦ (1 / 2 : ℝ) *
      ((d.pixelSquare i j).indicator (fun _ ↦ (1 : ℝ)) x +
        (d.pixelOpenSquare i j).indicator (fun _ ↦ (1 : ℝ)) x) from
      funext (d.pixelBasis_eq_half_add i j)]
    exact (((memLp_const (1 : ℝ)).indicator (d.measurableSet_pixelSquare i j).nullMeasurableSet).add
      ((memLp_const (1 : ℝ)).indicator
        (d.measurableSet_pixelOpenSquare i j).nullMeasurableSet)).const_mul (1 / 2)
  have hsum : ∀ s : Finset (Fin d.Nx × Fin d.Nx),
      MemLp (fun x ↦ ∑ ij ∈ s, c ij.1 ij.2 * d.pixelBasis ij.1 ij.2 x) 2 diskMeasure := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [show (fun x ↦ ∑ ij ∈ insert a s, c ij.1 ij.2 * d.pixelBasis ij.1 ij.2 x) =
        fun x ↦ c a.1 a.2 * d.pixelBasis a.1 a.2 x +
          ∑ ij ∈ s, c ij.1 ij.2 * d.pixelBasis ij.1 ij.2 x from funext fun _ ↦ Finset.sum_insert ha]
      exact ((hb a.1 a.2).const_mul (c a.1 a.2)).add ih
  exact (hsum Finset.univ).ae_eq (.of_forall fun x ↦ by rw [d.pixelFunc_apply,
    Fintype.sum_prod_type])

private lemma rayRadonFun_on_sinoPixel (d : Discretization) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    {q : Fin d.Nphi} {p : Fin d.Ns} {ps : ℝ × ℝ} (hps : ps ∈ d.anglePixel q ×ˢ d.detPixel p) :
    rayRadonFun d f ps = ∑ i : Fin d.Nx, ∑ j : Fin d.Nx,
      rayWeight d (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) *
        ∫ y in d.pixelSquare i j, f y ∂diskMeasure := by
  rw [rayRadonFun_def, convRadonFun_apply, Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single p]
    · simp [hps]
    · intro p' _ hp'; simp [show ps ∉ d.anglePixel q ×ˢ d.detPixel p' from
        fun h ↦ Set.disjoint_left.mp (d.detPixel_pairwiseDisjoint hp') h.2 hps.2]
    · intro h; exact absurd (Finset.mem_univ p) h
  · intro q' _ hq'; exact Finset.sum_eq_zero fun p' _ ↦ by
      simp [show ps ∉ d.anglePixel q' ×ˢ d.detPixel p' from
        fun h ↦ Set.disjoint_left.mp (d.anglePixel_pairwiseDisjoint hq') h.1 hps.1]
  · intro h; exact absurd (Finset.mem_univ q) h

private lemma abs_rayRadonFun_pixelFunc_le (d : Discretization) (c : Fin d.Nx → Fin d.Nx → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hc : ∀ i j, |c i j| ≤ M) {q : Fin d.Nphi} {p : Fin d.Ns}
    {ps : ℝ × ℝ} (hps : ps ∈ d.anglePixel q ×ˢ d.detPixel p) :
    |rayRadonFun d (d.pixelFunc c) ps| ≤ 8 * Real.sqrt 2 * M := by
  have hint_le : ∀ i j : Fin d.Nx, |∫ y in d.pixelSquare i j, d.pixelFunc c y ∂diskMeasure| ≤
      d.δx ^ 2 * M := fun i j ↦ by
    have hnull : diskMeasure (d.pixelSquare i j \ d.pixelOpenSquare i j) = 0 := by
      rw [← d.frontier_pixelSquare_eq_diff, ← le_zero_iff]
      exact (diskMeasure_def ▸ Measure.restrict_apply_le _ _).trans_eq
        (d.volume_frontier_pixelSquare i j)
    have hae : ∀ᵐ y ∂diskMeasure, y ∈ d.pixelSquare i j → d.pixelFunc c y = c i j :=
      Filter.Eventually.mono (compl_mem_ae_iff.mpr hnull) fun y hy hsq ↦
        pixelFunc_on_pixelOpenSquare d c (by by_contra ho; exact hy ⟨hsq, ho⟩)
    rw [setIntegral_congr_ae (d.measurableSet_pixelSquare i j) hae, setIntegral_const, smul_eq_mul,
      abs_mul, abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul (by rw [Measure.real_def]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (d.diskMeasure_pixelSquare_le i j)).trans_eq (ENNReal.toReal_ofReal (by positivity)))
      (hc i j) (abs_nonneg _) (sq_nonneg _)
  rw [rayRadonFun_on_sinoPixel d _ hps]
  calc |∑ i, ∑ j, rayWeight d (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) *
          ∫ y in d.pixelSquare i j, d.pixelFunc c y ∂diskMeasure|
      ≤ ∑ i, ∑ j, rayWeight d (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) *
          (d.δx ^ 2 * M) :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (rayWeight_nonneg d _ _)]
            exact mul_le_mul_of_nonneg_left (hint_le i j) (rayWeight_nonneg d _ _)
    _ = (∑ i, ∑ j, d.δx ^ 2 *
          rayWeight d (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ -
            d.detCenter p)) * M := by
        simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 8 * Real.sqrt 2 * M := mul_le_mul_of_nonneg_right (rayWeight_row_sum_le d q p) hM

private lemma thm1_ray_radon_on_diskCcSet (d : ℕ → Discretization)
    (hdx : Tendsto (fun n ↦ (d n).δx) atTop (𝓝 0))
    (hdphi : Tendsto (fun n ↦ (d n).δphi) atTop (𝓝 0))
    (hds : Tendsto (fun n ↦ (d n).δs) atTop (𝓝 0))
    {M_op : ℝ} (hM_op_nn : 0 ≤ M_op) (hM_op : ∀ n, ‖rayRadonCLM (d n)‖ ≤ M_op)
    {u : Lp ℝ 2 diskMeasure} (hu : u ∈ diskCcSet) :
    Tendsto (fun n ↦ ‖radonCLM u - rayRadonCLM (d n) u‖) atTop (𝓝 0) := by
  rw [mem_diskCcSet_iff] at hu; rcases hu with ⟨f₀, r, hf₀_cont, hr, hf₀_zero, hu_eq⟩
  obtain ⟨⟨Mf, hMf_nn, hMf⟩, huc⟩ := continuous_vanish_props (S := Metric.ball 0 r)
    (K := Metric.closedBall 0 2) hf₀_cont (isCompact_closedBall 0 2)
    (fun x hx ↦ hf₀_zero x (not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hx)))
    (fun x hx y hxy ↦ by
      rw [Metric.mem_ball] at hx; rw [Metric.mem_closedBall]
      linarith [dist_triangle_left y 0 x, hr.2, dist_comm x y])
  rw [Metric.tendsto_nhds]; intro ε hε
  let K₁ : ℝ := Real.sqrt (32 * Real.pi) + M_op * Real.sqrt Real.pi + 1
  have hK₁_pos : 0 < K₁ := by positivity
  let ε₁ : ℝ := ε / (2 * K₁); have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := huc ε₁ hε₁_pos
  set Mw : ℝ := (2 + 8 * Real.sqrt 2) * Mf
  have hlim_x : Tendsto (fun n ↦ Real.sqrt 2 / 2 * (d n).δx) atTop (𝓝 0) := by
    simpa using hdx.const_mul (Real.sqrt 2 / 2)
  have hev_x : ∀ᶠ n in atTop, Real.sqrt 2 / 2 * (d n).δx < min (1 - r) δ :=
    hlim_x (gt_mem_nhds (lt_min (sub_pos.mpr hr.2) hδ_pos))
  have hlim_ps : Tendsto (fun n ↦ (d n).δs / 2 + 2 * (d n).δphi) atTop (𝓝 0) := by
    simpa using (hds.div_const 2).add (hdphi.const_mul 2)
  have hev_ps : ∀ᶠ n in atTop, (d n).δs / 2 + 2 * (d n).δphi < δ :=
    hlim_ps (gt_mem_nhds hδ_pos)
  have hlim_w : Tendsto (fun n ↦ (6 * Mw ^ 2 + 1) * (d n).δphi) atTop (𝓝 0) := by
    simpa using hdphi.const_mul (6 * Mw ^ 2 + 1)
  have hev_w : ∀ᶠ n in atTop, (6 * Mw ^ 2 + 1) * (d n).δphi < (ε / 4) ^ 2 :=
    hlim_w (gt_mem_nhds (by positivity))
  refine (hev_x.and (hev_ps.and hev_w)).mono fun n ⟨hnx, hnps, hnw⟩ ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  set dn := d n; let c : Fin dn.Nx → Fin dn.Nx → ℝ := fun i j ↦ f₀ (dn.pixelCenter i j)
  let fn := dn.pixelFunc c; let fnLp : Lp ℝ 2 diskMeasure := (memLp_pixelFunc dn c).toLp fn
  have hsupp : ∀ i j, c i j ≠ 0 → dn.pixelSquare i j ⊆ Metric.closedBall 0 1 := fun i j hc x hx ↦ by
    have hlt : ‖dn.pixelCenter i j‖ < r := by by_contra h; exact hc (hf₀_zero _ (not_lt.mp h))
    rw [Metric.mem_closedBall, dist_zero_right]
    have htr := norm_add_le (dn.pixelCenter i j) (x - dn.pixelCenter i j)
    rw [add_sub_cancel] at htr
    linarith [dn.norm_sub_pixelCenter_le hx, hnx.trans_le (min_le_left _ _)]
  have hfn_u : ‖fnLp - u‖ ≤ Real.sqrt Real.pi * ε₁ := by
    refine (norm_sub_le_of_ae_abs_le hε₁_pos.le ?_).trans_eq (by rw [diskMeasure_real_univ])
    filter_upwards [(memLp_pixelFunc dn c).coeFn_toLp, hu_eq,
      ae_mem_iUnion_pixelOpenSquare dn] with x hx1 hx2 ⟨i, j, hij⟩
    have hsq : x ∈ dn.pixelSquare i j := by
      rw [dn.mem_pixelOpenSquare_iff] at hij; rw [dn.mem_pixelSquare_iff]; exact ⟨hij.1.le,
        hij.2.le⟩
    rw [hx1, hx2, pixelFunc_on_pixelOpenSquare dn c hij, abs_sub_comm]
    exact hδ_uc x (dn.pixelCenter i j) (by
      rw [dist_eq_norm]
      exact (dn.norm_sub_pixelCenter_le hsq).trans_lt (hnx.trans_le (min_le_right _ _)))
  have hterm2 : ‖rayRadonCLM dn (fnLp - u)‖ ≤ M_op * (Real.sqrt Real.pi * ε₁) :=
    ((rayRadonCLM dn).le_opNorm _).trans (mul_le_mul (hM_op n) hfn_u (norm_nonneg _) hM_op_nn)
  have hterm1 : ‖radonCLM u - rayRadonCLM dn fnLp‖ ≤
      Real.sqrt (32 * Real.pi * ε₁ ^ 2 + 6 * Mw ^ 2 * dn.δphi) := by
    let Qcos : Finset (Fin dn.Nphi) := Finset.univ.filter fun q : Fin dn.Nphi ↦
      Real.cos (dn.phi q) = 0
    let Qw : Finset (Fin dn.Nphi) :=
      ({⟨0, dn.hNphi⟩, ⟨dn.Nphi - 1, Nat.sub_lt dn.hNphi Nat.one_pos⟩} : Finset _) ∪ Qcos
    have hcard_w : Qw.card ≤ 3 := (Finset.card_union_le _ _).trans <| Nat.add_le_add
      ((Finset.card_insert_le _ _).trans_eq (by simp))
      (Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦ dn.hphi_strictMono.injective <|
        Real.strictAntiOn_cos.injOn ⟨dn.hphi_nonneg q₁, (dn.hphi_lt_pi q₁).le⟩
          ⟨dn.hphi_nonneg q₂, (dn.hphi_lt_pi q₂).le⟩
          ((Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm))
    have hrad_c : (radonCLM u : ℝ × ℝ → ℝ) =ᵐ[sinoMeasure] radonFun f₀ :=
      (coeFn_radonCLM u).trans (ae_radonFun_congr hu_eq)
    have hray_c : (rayRadonCLM dn fnLp : ℝ × ℝ → ℝ) =ᵐ[sinoMeasure] rayRadonFun dn fn := by
      rw [rayRadonCLM_def]
      refine (coeFn_convRadonCLM dn (rayWeight dn) fnLp).trans (.of_forall fun _ ↦ ?_)
      rw [rayRadonFun_def, ae_convRadonFun_congr dn (rayWeight dn)
        ((Lp.memLp fnLp).integrable one_le_two) ((memLp_pixelFunc dn c).integrable one_le_two)
        (memLp_pixelFunc dn c).coeFn_toLp]
    have hint : Integrable (fun ps ↦ (radonFun f₀ ps - rayRadonFun dn fn ps) ^ 2) sinoMeasure :=
      (((Lp.memLp (radonCLM u)).ae_eq hrad_c).sub
        ((Lp.memLp (rayRadonCLM dn fnLp)).ae_eq hray_c)).integrable_sq
    rw [← Real.sqrt_sq (norm_nonneg _)]; refine Real.sqrt_le_sqrt ?_
    rw [l2_norm_sq_eq, integral_congr_ae (by
      filter_upwards [Lp.coeFn_sub (radonCLM u) (rayRadonCLM dn fnLp), hrad_c,
        hray_c] with _ h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3]),
      ← dn.sinoMeasure_sum_integral_prod hint]
    have hq_bd : ∀ q : Fin dn.Nphi, ∑ p : Fin dn.Ns, ∫ ps in dn.anglePixel q ×ˢ dn.detPixel p,
          (radonFun f₀ ps - rayRadonFun dn fn ps) ^ 2 ∂sinoMeasure ≤
        dn.angleWidth q * 2 * (if q ∈ Qw then Mw ^ 2 else (4 * ε₁) ^ 2) := fun q ↦ by
      let C : ℝ := if q ∈ Qw then Mw ^ 2 else (4 * ε₁) ^ 2
      refine (Finset.sum_le_sum fun p _ ↦ ?_).trans_eq <| by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          show (dn.Ns : ℝ) * (dn.angleWidth q * dn.δs * C) =
            dn.angleWidth q * ((dn.Ns : ℝ) * dn.δs) * C by ring, dn.Ns_mul_δs]
      have hreal : sinoMeasure.real (dn.anglePixel q ×ˢ dn.detPixel p) =
          dn.angleWidth q * dn.δs := by
        rw [Measure.real_def, dn.sinoMeasure_prod_anglePixel_detPixel q p,
          ENNReal.toReal_ofReal (mul_nonneg (dn.angleWidth_pos q).le dn.δs_pos.le)]
      refine (setIntegral_mono_on hint.integrableOn
        (integrableOn_const : IntegrableOn (fun _ : ℝ × ℝ ↦ C) _ sinoMeasure)
        ((dn.measurableSet_anglePixel q).prod (dn.measurableSet_detPixel p)) fun ps hps ↦
        ?_).trans_eq (by rw [setIntegral_const, smul_eq_mul, hreal])
      dsimp only [C]; split_ifs with hqw
      · have h1 := abs_radonFun_le hf₀_cont hr hf₀_zero hMf ps.1 ps.2
        have h2 := abs_rayRadonFun_pixelFunc_le dn c hMf_nn (fun _ _ ↦ hMf _) hps
        exact (sq_abs _).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2)
      · have hq0 : q.1 ≠ 0 := fun h ↦ hqw (Finset.mem_union_left _
          (Finset.mem_insert.mpr (Or.inl (Fin.ext h))))
        have hqN : q.1 + 1 < dn.Nphi := by
          have hne : q.1 ≠ dn.Nphi - 1 := fun h ↦ hqw (Finset.mem_union_left _
            (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h))))
          have := q.2; omega
        have hcos : Real.cos (dn.phi q) ≠ 0 := fun h ↦ hqw (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩))
        have hsin : Real.sin (dn.phi q) ≠ 0 :=
          (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_lt (dn.hphi_nonneg ⟨0, dn.hNphi⟩)
            (dn.hphi_strictMono (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hq0))))
            (dn.hphi_lt_pi q)).ne'
        have hleft_nonneg : 0 ≤ dn.angleLeft q := by
          rw [dn.angleLeft_def]
          split_ifs with h
          · exact absurd h hq0
          · linarith [dn.hphi_nonneg ⟨q.1 - 1, Nat.lt_trans (Nat.sub_lt
              (Nat.pos_of_ne_zero hq0) Nat.one_pos) q.2⟩, dn.hphi_nonneg q]
        have hright_le : dn.angleRight q ≤ Real.pi := by
          rw [dn.angleRight_def]
          split_ifs
          linarith [dn.hphi_lt_pi ⟨q.1 + 1, hqN⟩, dn.hphi_lt_pi q]
        have hraw : dn.anglePixel q = dn.rawAnglePixel q :=
          dn.anglePixel_eq_rawAnglePixel_of_subset hleft_nonneg hright_le
        have hφ_lt : |ps.1 - dn.phi q| < dn.δphi :=
          (dn.abs_sub_phi_lt_angleWidth_of_mem_rawAnglePixel (hraw ▸ hps.1)).trans_le
            (dn.angleWidth_le_δphi q)
        have hpt_center : (dn.phi q, dn.detCenter p) ∈ dn.anglePixel q ×ˢ dn.detPixel p :=
          ⟨dn.phi_mem_anglePixel q, dn.detCenter_mem_detPixel p⟩
        rw [(rayRadonFun_on_sinoPixel dn fn hps).trans (rayRadonFun_on_sinoPixel dn fn
          hpt_center).symm, ← lemma1_ray_exact_on_disk dn c hsupp q p]
        have hmod := abs_radonFun_sub_le hf₀_cont hr hf₀_zero hδ_uc
          (φ₁ := ps.1) (φ₂ := dn.phi q) (s₁ := ps.2) (s₂ := dn.detCenter p)
          (abs_lt.mpr (dn.detCenter_mem_Ioo p)).le
          (by linarith [dn.abs_sub_detCenter_le_of_mem_detPixel hps.2])
        have hpx := abs_radonFun_sub_pixelFunc_le_of_oblique dn hf₀_cont hr hf₀_zero hδ_uc
          hε₁_pos.le (hnx.trans_le (min_le_right _ _)) hsin hcos (dn.detCenter p)
        exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub_le (radonFun f₀ (ps.1, ps.2)) (radonFun f₀ (dn.phi q, dn.detCenter p))
            (radonFun fn (dn.phi q, dn.detCenter p))).trans (by linarith)) 2)
    calc ∑ q : Fin dn.Nphi, ∑ p : Fin dn.Ns, ∫ ps in dn.anglePixel q ×ˢ dn.detPixel p,
            (radonFun f₀ ps - rayRadonFun dn fn ps) ^ 2 ∂sinoMeasure
        ≤ ∑ q : Fin dn.Nphi, (dn.angleWidth q * 2 * (4 * ε₁) ^ 2 +
            if q ∈ Qw then dn.angleWidth q * 2 * Mw ^ 2 else 0) :=
          Finset.sum_le_sum fun q _ ↦ (hq_bd q).trans <| by
            split_ifs <;> nlinarith [dn.angleWidth_pos q, sq_nonneg (4 * ε₁), sq_nonneg Mw]
      _ = Real.pi * (2 * (4 * ε₁) ^ 2) + ∑ q ∈ Qw, dn.angleWidth q * 2 * Mw ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← dn.sum_angleWidth]
          congr 1; simp only [Finset.sum_mul, mul_assoc]
      _ ≤ 32 * Real.pi * ε₁ ^ 2 + 6 * Mw ^ 2 * dn.δphi := by
          have h1 : ∑ q ∈ Qw, dn.angleWidth q * 2 * Mw ^ 2 ≤
              (Qw.card : ℝ) * (dn.δphi * 2 * Mw ^ 2) :=
            (Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (dn.angleWidth_le_δphi q) zero_le_two)
              (sq_nonneg _)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
          have hc3 : (Qw.card : ℝ) ≤ 3 := by exact_mod_cast hcard_w
          nlinarith [mul_nonneg (mul_nonneg dn.δphi_pos.le zero_le_two) (sq_nonneg Mw)]
  have hsqrt : Real.sqrt (32 * Real.pi * ε₁ ^ 2 + 6 * Mw ^ 2 * dn.δphi) ≤
      Real.sqrt (32 * Real.pi) * ε₁ + ε / 4 := by
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
    have h1 := (mul_le_mul_of_nonneg_right (by linarith : 6 * Mw ^ 2 ≤ 6 * Mw ^ 2 + 1)
      dn.δphi_pos.le).trans hnw.le
    have hsq32 : (Real.sqrt (32 * Real.pi) * ε₁) ^ 2 = 32 * Real.pi * ε₁ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hcross : 0 ≤ 2 * (Real.sqrt (32 * Real.pi) * ε₁) * (ε / 4) := by positivity
    calc 32 * Real.pi * ε₁ ^ 2 + 6 * Mw ^ 2 * dn.δphi
        ≤ (Real.sqrt (32 * Real.pi) * ε₁) ^ 2 + (ε / 4) ^ 2 := by linarith
      _ ≤ (Real.sqrt (32 * Real.pi) * ε₁) ^ 2 + 2 * (Real.sqrt (32 * Real.pi) * ε₁) * (ε / 4) +
            (ε / 4) ^ 2 := by linarith
      _ = (Real.sqrt (32 * Real.pi) * ε₁ + ε / 4) ^ 2 := by ring
  have htri : ‖radonCLM u - rayRadonCLM dn u‖ ≤
      ‖radonCLM u - rayRadonCLM dn fnLp‖ + ‖rayRadonCLM dn (fnLp - u)‖ := by
    rw [show radonCLM u - rayRadonCLM dn u =
      (radonCLM u - rayRadonCLM dn fnLp) + rayRadonCLM dn (fnLp - u) by rw [map_sub]; abel]
    exact norm_add_le _ _
  have hK : K₁ * ε₁ = ε / 2 := by dsimp [ε₁]; field_simp [hK₁_pos.ne']
  have hK_le := mul_le_mul_of_nonneg_right (by dsimp [K₁]; linarith :
    Real.sqrt (32 * Real.pi) + M_op * Real.sqrt Real.pi ≤ K₁) hε₁_pos.le
  linarith

/-- Theorem 1, Part 1 (`\eqref{equ_thm_ray_radon}`, tag `(\mathrm{conv}^{\mathrm{rd}})`): under
componentwise vanishing resolution $\delta^n \to 0$ and the upper resolution balance
$\delta_s^n / \delta_x^n < c$, the ray-driven forward operators converge strongly to
$\mathcal{R}$ on $L^2(\Omega)$. -/
theorem thm1_ray_radon_tendsto
    (d : ℕ → Discretization)
    (hdx : Tendsto (fun n ↦ (d n).δx) atTop (𝓝 0))
    (hdphi : Tendsto (fun n ↦ (d n).δphi) atTop (𝓝 0))
    (hds : Tendsto (fun n ↦ (d n).δs) atTop (𝓝 0))
    {c : ℝ} (_hc : 0 < c) (hbal : ∀ n, (d n).δs / (d n).δx < c)
    (f : Lp ℝ 2 diskMeasure) :
    Tendsto (fun n ↦ ‖radonCLM f - rayRadonCLM (d n) f‖) atTop (𝓝 0) := by
  let M_op : ℝ := Real.sqrt (8 * Real.sqrt 2 * (Real.pi * (1 + Real.sqrt 2 * c)))
  have hM_op : ∀ n, ‖rayRadonCLM (d n)‖ ≤ M_op := fun n ↦
    (norm_rayRadonCLM_le (d n)).trans (Real.sqrt_le_sqrt <| by
      have h1 : 1 + Real.sqrt 2 * ((d n).δs / (d n).δx) ≤ 1 + Real.sqrt 2 * c := by
        nlinarith [hbal n, Real.sqrt_nonneg 2]
      nlinarith [mul_le_mul_of_nonneg_left h1 Real.pi_pos.le, Real.sqrt_nonneg 2])
  exact tendsto_norm_sub_of_uniform_bound_of_dense radonCLM (fun n ↦ rayRadonCLM (d n))
    (.of_forall hM_op) dense_diskCcSet
    (fun u hu ↦ thm1_ray_radon_on_diskCcSet d hdx hdphi hds (Real.sqrt_nonneg _) hM_op hu) f

/-! ### Parts 2 & 3: Unified convolutional backprojection convergence -/

private lemma backprojFun_eq_sum_anglePixel (d : Discretization) {g₀ : ℝ × ℝ → ℝ}
    (hg₀ : Continuous g₀) (x : EuclideanSpace ℝ (Fin 2)) :
    backprojFun g₀ x = ∑ q : Fin d.Nphi, ∫ φ in d.anglePixel q, g₀ (φ, ⟪x, unitDir φ⟫_ℝ) := by
  have hdir : Continuous unitDir := by
    rw [show unitDir = Subtype.val ∘ unitCircleMap from funext unitDir_def]
    exact continuous_subtype_val.comp continuous_unitCircleMap
  have hint : IntegrableOn (fun φ : ℝ ↦ g₀ (φ, ⟪x, unitDir φ⟫_ℝ)) (Ico 0 Real.pi) volume :=
    (hg₀.comp (continuous_id.prodMk (continuous_const.inner hdir))).integrableOn_Icc.mono_set
      Ico_subset_Icc_self
  rw [backprojFun_apply, ← d.iUnion_anglePixel, show (⋃ q : Fin d.Nphi, d.anglePixel q) =
    ⋃ q ∈ (Finset.univ : Finset (Fin d.Nphi)), d.anglePixel q from by ext φ; simp]
  exact integral_biUnion_finset Finset.univ (fun q _ ↦ d.measurableSet_anglePixel q)
    (fun _ _ _ _ hne ↦ d.anglePixel_pairwiseDisjoint hne)
    (fun q _ ↦ hint.mono_set (d.anglePixel_subset_Ico q))

private lemma convBackprojFun_on_pixelOpenSquare (d : Discretization) (ω : ℝ → ℝ → ℝ)
    (g : ℝ × ℝ → ℝ) {i j : Fin d.Nx} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ d.pixelOpenSquare i j) :
    convBackprojFun d ω g x = ∑ q : Fin d.Nphi, ∑ p : Fin d.Ns,
      ω (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) *
        ∫ ps in d.anglePixel q ×ˢ d.detPixel p, g ps ∂sinoMeasure := by
  have hsq : x ∈ d.pixelSquare i j := by
    rw [d.mem_pixelOpenSquare_iff] at hx; rw [d.mem_pixelSquare_iff]; exact ⟨hx.1.le, hx.2.le⟩
  rw [convBackprojFun_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [hsq]
    · intro j' _ hj'
      simp [notMem_pixelSquare_of_mem_pixelOpenSquare d hx fun h ↦ hj' (Prod.mk.inj h).2]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ ↦ by
      simp [notMem_pixelSquare_of_mem_pixelOpenSquare d hx fun h ↦ hi' (Prod.mk.inj h).1]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma tendsto_convBackproj_on_sinoCcSet
    (d : ℕ → Discretization) (ω : ℕ → ℝ → ℝ → ℝ)
    (hdx : Tendsto (fun n ↦ (d n).δx) atTop (𝓝 0))
    (hdphi : Tendsto (fun n ↦ (d n).δphi) atTop (𝓝 0))
    (hds : Tendsto (fun n ↦ (d n).δs) atTop (𝓝 0))
    (hω_nn : ∀ n (q : Fin (d n).Nphi) t, 0 ≤ ω n ((d n).phi q) t)
    {R : ℕ → ℝ} (hR_lim : Tendsto R atTop (𝓝 0))
    (hR_supp : ∀ n (q : Fin (d n).Nphi) t, R n < |t| → ω n ((d n).phi q) t = 0)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hB_sum : ∀ᶠ n in atTop, ∀ (q : Fin (d n).Nphi) (t : ℝ),
      ∑ p : Fin (d n).Ns, (d n).δs * ω n ((d n).phi q) (t - (d n).detCenter p) ≤ B)
    (hsum_one : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ n in atTop, ∀ (q : Fin (d n).Nphi) (t : ℝ),
      |t| ≤ r → |∑ p : Fin (d n).Ns, (d n).δs * ω n ((d n).phi q) (t - (d n).detCenter p) - 1| ≤ ε)
    {v : Lp ℝ 2 sinoMeasure} (hv : v ∈ sinoCcSet) :
    Tendsto (fun n ↦ ‖backprojCLM v - convBackprojCLM (d n) (ω n) v‖) atTop (𝓝 0) := by
  rw [mem_sinoCcSet_iff] at hv; rcases hv with ⟨g₀, η, r, hg₀_cont, hη, hr, hg₀_zero, hv_eq⟩
  obtain ⟨⟨Mg, hMg_nn, hMg⟩, huc⟩ := continuous_vanish_props
    (S := Icc η (Real.pi - η) ×ˢ Icc (-r) r) (K := Icc (-1) (Real.pi + 1) ×ˢ Icc (-2) 2)
    hg₀_cont (isCompact_Icc.prod isCompact_Icc) hg₀_zero (fun p hp q hpq ↦ by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hpq
      have h1 := abs_lt.mp hpq.1; have h2 := abs_lt.mp hpq.2
      exact ⟨⟨by linarith [hη.1, hp.1.1], by linarith [hη.1, hp.1.2]⟩,
        ⟨by linarith [hr.2, hp.2.1], by linarith [hr.2, hp.2.2]⟩⟩)
  rw [Metric.tendsto_nhds]; intro ε hε
  let K : ℝ := Real.sqrt Real.pi * Real.pi * (1 + Mg + B) + 1
  have hK_pos : 0 < K := by positivity
  let ε₀ : ℝ := ε / (2 * K); have hε₀_pos : 0 < ε₀ := by positivity
  obtain ⟨γ, hγ_pos, hγ_uc⟩ := huc ε₀ hε₀_pos
  have hev_phi : ∀ᶠ n in atTop, (d n).δphi < min η γ :=
    hdphi.eventually (gt_mem_nhds (lt_min hη.1 hγ_pos))
  have hlim_xphi : Tendsto (fun n ↦ (d n).δphi + Real.sqrt 2 / 2 * (d n).δx) atTop (𝓝 0) := by
    simpa using hdphi.add (hdx.const_mul (Real.sqrt 2 / 2))
  have hev_xphi : ∀ᶠ n in atTop, (d n).δphi + Real.sqrt 2 / 2 * (d n).δx < γ :=
    hlim_xphi.eventually (gt_mem_nhds hγ_pos)
  have hlim_sR : Tendsto (fun n ↦ (d n).δs / 2 + R n) atTop (𝓝 0) := by
    simpa using (hds.div_const 2).add hR_lim
  have hev_sR : ∀ᶠ n in atTop, (d n).δs / 2 + R n < γ :=
    hlim_sR.eventually (gt_mem_nhds hγ_pos)
  refine (hev_phi.and (hev_xphi.and (hev_sR.and (hB_sum.and (hsum_one r hr ε₀ hε₀_pos))))).mono
    fun n ⟨hnphi, hnxphi, hnsR, hnB, hnone⟩ ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  set dn := d n
  have hbp_c : (backprojCLM v : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskMeasure] backprojFun g₀ :=
    (coeFn_backprojCLM v).trans (ae_backprojFun_congr hv_eq)
  have hcb_c : (convBackprojCLM dn (ω n) v : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskMeasure]
      convBackprojFun dn (ω n) g₀ :=
    (coeFn_convBackprojCLM dn (ω n) v).trans (.of_forall fun _ ↦ by
      rw [ae_convBackprojFun_congr dn (ω n) ((Lp.memLp v).integrable one_le_two)
        (((Lp.memLp v).ae_eq hv_eq).integrable one_le_two) hv_eq])
  have hae_pt : ∀ᵐ x ∂diskMeasure, |(backprojCLM v : EuclideanSpace ℝ (Fin 2) → ℝ) x -
      (convBackprojCLM dn (ω n) v : EuclideanSpace ℝ (Fin 2) → ℝ) x| ≤
      Real.pi * (1 + Mg + B) * ε₀ := by
    filter_upwards [hbp_c, hcb_c, diskMeasure_def ▸ ae_restrict_mem measurableSet_ball,
      ae_mem_iUnion_pixelOpenSquare dn] with x h1 h2 hball ⟨i, j, hij⟩
    rw [h1, h2, backprojFun_eq_sum_anglePixel dn hg₀_cont x,
      convBackprojFun_on_pixelOpenSquare dn (ω n) g₀ hij, ← Finset.sum_sub_distrib]
    have hx_sq : x ∈ dn.pixelSquare i j := by
      rw [dn.mem_pixelOpenSquare_iff] at hij; rw [dn.mem_pixelSquare_iff]; exact ⟨hij.1.le,
        hij.2.le⟩
    have hx_norm : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hball
    have hcont_phi : Continuous (fun φ : ℝ ↦ g₀ (φ, ⟪x, unitDir φ⟫_ℝ)) := by
      have hdir : Continuous unitDir := by
        rw [show unitDir = Subtype.val ∘ unitCircleMap from funext unitDir_def]
        exact continuous_subtype_val.comp continuous_unitCircleMap
      exact hg₀_cont.comp (continuous_id.prodMk (continuous_const.inner hdir))
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)).trans_eq
      (by rw [← Finset.sum_mul, dn.sum_angleWidth, mul_assoc])
    set α := dn.angleWidth q; set φq := dn.phi q; set t₀ := ⟪dn.pixelCenter i j, unitDir φq⟫_ℝ
    set w := fun p : Fin dn.Ns ↦ ω n φq (t₀ - dn.detCenter p)
    by_cases hhit : ∃ θ ∈ dn.anglePixel q, θ ∈ Icc η (Real.pi - η)
    · have hraw := (dn.anglePixel_subset_Ioo_of_dist hη.1
          (hnphi.trans_le (min_le_left _ _)) hhit).2.2
      have hvφ : volume.real (dn.anglePixel q) = α := by
        rw [Measure.real_def, dn.volume_anglePixel q,
          ENNReal.toReal_ofReal (dn.angleWidth_pos q).le]
      have hvp : ∀ p : Fin dn.Ns, sinoMeasure.real (dn.anglePixel q ×ˢ dn.detPixel p) =
          α * dn.δs := fun p ↦ by
        rw [Measure.real_def, dn.sinoMeasure_prod_anglePixel_detPixel q p,
          ENNReal.toReal_ofReal (mul_nonneg (dn.angleWidth_pos q).le dn.δs_pos.le)]
      have hiφ : IntegrableOn (fun φ : ℝ ↦ g₀ (φ, ⟪x, unitDir φ⟫_ℝ)) (dn.anglePixel q) volume :=
        (hcont_phi.integrableOn_Icc.mono_set Ico_subset_Icc_self).mono_set
          (dn.anglePixel_subset_Ico q)
      have his : ∀ p : Fin dn.Ns,
          IntegrableOn g₀ (dn.anglePixel q ×ˢ dn.detPixel p) sinoMeasure :=
        fun _ ↦ (((Lp.memLp v).ae_eq hv_eq).integrable one_le_two).integrableOn
      have hconst_φ : IntegrableOn (fun _ : ℝ ↦ g₀ (φq, t₀)) (dn.anglePixel q) volume :=
        continuous_const.integrableOn_Icc.mono_set
          ((dn.anglePixel_subset_Ico q).trans Ico_subset_Icc_self)
      have hconst_φε₀ : IntegrableOn (fun _ : ℝ ↦ ε₀) (dn.anglePixel q) volume :=
        continuous_const.integrableOn_Icc.mono_set
          ((dn.anglePixel_subset_Ico q).trans Ico_subset_Icc_self)
      have hdecomp : (∫ φ in dn.anglePixel q, g₀ (φ, ⟪x, unitDir φ⟫_ℝ)) -
          ∑ p : Fin dn.Ns, w p * ∫ ps in dn.anglePixel q ×ˢ dn.detPixel p, g₀ ps ∂sinoMeasure =
          (∫ φ in dn.anglePixel q, (g₀ (φ, ⟪x, unitDir φ⟫_ℝ) - g₀ (φq, t₀))) +
          α * g₀ (φq, t₀) * (1 - ∑ p : Fin dn.Ns, dn.δs * w p) +
          ∑ p : Fin dn.Ns, w p *
            ∫ ps in dn.anglePixel q ×ˢ dn.detPixel p, (g₀ (φq, t₀) - g₀ ps) ∂sinoMeasure := by
        rw [integral_sub hiφ hconst_φ, setIntegral_const, smul_eq_mul, hvφ]
        have h3 : ∀ p : Fin dn.Ns, w p *
            ∫ ps in dn.anglePixel q ×ˢ dn.detPixel p, (g₀ (φq, t₀) - g₀ ps) ∂sinoMeasure =
            α * g₀ (φq, t₀) * (dn.δs * w p) -
            w p * ∫ ps in dn.anglePixel q ×ˢ dn.detPixel p, g₀ ps ∂sinoMeasure := fun p ↦ by
          rw [integral_sub integrableOn_const (his p), setIntegral_const, smul_eq_mul, hvp p]; ring
        simp_rw [h3, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
      have hT1 : |∫ φ in dn.anglePixel q, (g₀ (φ, ⟪x, unitDir φ⟫_ℝ) - g₀ (φq, t₀))| ≤ α * ε₀ := by
        refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on
          (hiφ.sub hconst_φ).abs hconst_φε₀ (dn.measurableSet_anglePixel q)
          fun φ hφ ↦ ?_).trans_eq (by rw [setIntegral_const, smul_eq_mul, hvφ]))
        have hφ_lt : |φ - φq| < dn.δphi :=
          (dn.abs_sub_phi_lt_angleWidth_of_mem_rawAnglePixel (hraw ▸ hφ)).trans_le
            (dn.angleWidth_le_δphi q)
        have h1 : |⟪x, unitDir φ - unitDir φq⟫_ℝ| ≤ dn.δphi := by
          simpa using (abs_real_inner_le_norm x (unitDir φ - unitDir φq)).trans
            (mul_le_mul hx_norm.le ((norm_unitDir_sub_le φ φq).trans hφ_lt.le)
              (norm_nonneg _) zero_le_one)
        have h2 : |⟪x - dn.pixelCenter i j, unitDir φq⟫_ℝ| ≤ Real.sqrt 2 / 2 * dn.δx := by
          have := (abs_real_inner_le_norm (x - dn.pixelCenter i j) (unitDir φq)).trans
            (mul_le_mul_of_nonneg_right (dn.norm_sub_pixelCenter_le hx_sq) (norm_nonneg _))
          simpa [norm_unitDir] using this
        have hs_lt : |⟪x, unitDir φ⟫_ℝ - t₀| < γ := by
          rw [show ⟪x, unitDir φ⟫_ℝ - t₀ =
            ⟪x, unitDir φ - unitDir φq⟫_ℝ + ⟪x - dn.pixelCenter i j, unitDir φq⟫_ℝ by
              rw [inner_sub_right, inner_sub_left]; ring]
          exact (abs_add_le _ _).trans_lt (by linarith)
        exact hγ_uc (φ, ⟪x, unitDir φ⟫_ℝ) (φq, t₀) (by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact max_lt (hφ_lt.trans (hnphi.trans_le (min_le_right _ _))) hs_lt)
      have hT2 : |α * g₀ (φq, t₀) * (1 - ∑ p : Fin dn.Ns, dn.δs * w p)| ≤ α * Mg * ε₀ := by
        by_cases ht : |t₀| ≤ r
        · rw [abs_mul, abs_mul, abs_of_pos (dn.angleWidth_pos q), abs_sub_comm]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hMg _) (dn.angleWidth_pos q).le)
            (hnone q t₀ ht) (abs_nonneg _) (mul_nonneg (dn.angleWidth_pos q).le hMg_nn)
        · rw [hg₀_zero (φq, t₀) fun hm ↦ ht (abs_le.mpr hm.2), mul_zero, zero_mul, abs_zero]
          exact mul_nonneg (mul_nonneg (dn.angleWidth_pos q).le hMg_nn) hε₀_pos.le
      have hT3 : |∑ p : Fin dn.Ns, w p *
            ∫ ps in dn.anglePixel q ×ˢ dn.detPixel p, (g₀ (φq, t₀) - g₀ ps) ∂sinoMeasure| ≤
          α * B * ε₀ := by
        calc _ ≤ ∑ p : Fin dn.Ns, w p * (α * dn.δs * ε₀) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
              change |w p * ∫ ps in dn.anglePixel q ×ˢ dn.detPixel p,
                (g₀ (φq, t₀) - g₀ ps) ∂sinoMeasure| ≤ w p * (α * dn.δs * ε₀)
              rw [abs_mul, abs_of_nonneg (hω_nn n q _)]
              by_cases hw0 : w p = 0
              · have hw0_eq : w p = 0 := hw0
                calc w p * |∫ ps in dn.anglePixel q ×ˢ dn.detPixel p,
                      (g₀ (φq, t₀) - g₀ ps) ∂sinoMeasure|
                    = 0 * |∫ ps in dn.anglePixel q ×ˢ dn.detPixel p,
                        (g₀ (φq, t₀) - g₀ ps) ∂sinoMeasure| := by rw [hw0_eq]
                  _ = 0 * (α * dn.δs * ε₀) := by simp
                  _ = w p * (α * dn.δs * ε₀) := by rw [hw0_eq]
                  _ ≤ w p * (α * dn.δs * ε₀) := le_rfl
              · refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans <|
                  (setIntegral_mono_on
                    ((integrableOn_const : IntegrableOn (fun _ : ℝ × ℝ ↦ g₀ (φq, t₀)) _
                      sinoMeasure).sub (his p)).abs
                    (integrableOn_const : IntegrableOn (fun _ : ℝ × ℝ ↦ ε₀) _ sinoMeasure)
                    ((dn.measurableSet_anglePixel q).prod (dn.measurableSet_detPixel p))
                    fun ps hps ↦ ?_).trans_eq
                    (by rw [setIntegral_const, smul_eq_mul, hvp p] :
                      ∫ _ in dn.anglePixel q ×ˢ dn.detPixel p, ε₀ ∂sinoMeasure = α * dn.δs * ε₀))
                  (hω_nn n q _)
                have ht_le : |t₀ - dn.detCenter p| ≤ R n := by
                  by_contra hgt; exact hw0 (hR_supp n q _ (not_le.mp hgt))
                have hφ_lt : |φq - ps.1| < γ := by
                  rw [abs_sub_comm]
                  exact ((dn.abs_sub_phi_lt_angleWidth_of_mem_rawAnglePixel
                    (hraw ▸ hps.1)).trans_le (dn.angleWidth_le_δphi q)).trans
                    (hnphi.trans_le (min_le_right _ _))
                have hs_lt : |t₀ - ps.2| < γ := by
                  have h1 : |dn.detCenter p - ps.2| ≤ dn.δs / 2 := by
                    rw [abs_sub_comm]; exact dn.abs_sub_detCenter_le_of_mem_detPixel hps.2
                  exact ((abs_sub_le t₀ (dn.detCenter p) ps.2).trans (add_le_add ht_le h1)).trans_lt
                    (by linarith)
                exact hγ_uc (φq, t₀) ps (by
                  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
                  exact max_lt hφ_lt hs_lt)
          _ = α * (∑ p : Fin dn.Ns, dn.δs * w p) * ε₀ := by
              rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ α * B * ε₀ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hnB q t₀) (dn.angleWidth_pos q).le) hε₀_pos.le
      have h12 : |(∫ φ in dn.anglePixel q, (g₀ (φ, ⟪x, unitDir φ⟫_ℝ) - g₀ (φq, t₀))) +
          α * g₀ (φq, t₀) * (1 - ∑ p : Fin dn.Ns, dn.δs * w p)| ≤ α * ε₀ + α * Mg * ε₀ :=
        (abs_add_le _ _).trans (add_le_add hT1 hT2)
      rw [hdecomp]
      exact (abs_add_le _ _).trans ((add_le_add h12 hT3).trans_eq (by ring))
    · push Not at hhit
      rw [setIntegral_eq_zero_of_forall_eq_zero (fun φ hφ ↦ hg₀_zero _ fun hm ↦ hhit φ hφ hm.1),
        Finset.sum_eq_zero fun p _ ↦ by
          rw [setIntegral_eq_zero_of_forall_eq_zero
            (fun ps (hps : ps ∈ dn.anglePixel q ×ˢ dn.detPixel p) ↦
              hg₀_zero ps fun hm ↦ hhit ps.1 hps.1 hm.1), mul_zero], sub_self, abs_zero]
      exact mul_nonneg (dn.angleWidth_pos q).le (mul_nonneg (by linarith) hε₀_pos.le)
  have hnorm := norm_sub_le_of_ae_abs_le (by positivity) hae_pt; rw [diskMeasure_real_univ] at hnorm
  have hK_eq : K * ε₀ = ε / 2 := by dsimp [ε₀]; field_simp [hK_pos.ne']
  have hK_le : Real.sqrt Real.pi * (Real.pi * (1 + Mg + B) * ε₀) ≤ K * ε₀ := by
    have : Real.sqrt Real.pi * Real.pi * (1 + Mg + B) ≤ K := by dsimp [K]; linarith
    nlinarith [hε₀_pos]
  linarith

/-- Theorem 1, Part 2 (`\eqref{equ_thm_ray_estimate_backprojeciton}`, tag
`(\mathrm{conv}^{\mathrm{rd*}})`): under componentwise vanishing resolution $\delta^n \to 0$ and
$\delta_s^n / \delta_x^n \to 0$, the ray-driven backprojections converge strongly to
$\mathcal{R}^*$ on $L^2(\mathcal{S})$. -/
theorem thm1_ray_backproj_tendsto
    (d : ℕ → Discretization)
    (hdx : Tendsto (fun n ↦ (d n).δx) atTop (𝓝 0))
    (hdphi : Tendsto (fun n ↦ (d n).δphi) atTop (𝓝 0))
    (hds : Tendsto (fun n ↦ (d n).δs) atTop (𝓝 0))
    (hbal_zero : Tendsto (fun n ↦ (d n).δs / (d n).δx) atTop (𝓝 0))
    (g : Lp ℝ 2 sinoMeasure) :
    Tendsto (fun n ↦ ‖backprojCLM g - rayBackprojCLM (d n) g‖) atTop (𝓝 0) := by
  have hev_le1 : ∀ᶠ n in atTop, (d n).δs / (d n).δx ≤ 1 :=
    (hbal_zero.eventually (gt_mem_nhds one_pos)).mono fun _ h ↦ h.le
  refine tendsto_norm_sub_of_uniform_bound_of_dense backprojCLM (fun n ↦ rayBackprojCLM (d n))
    (M := Real.sqrt (8 * Real.sqrt 2 * (Real.pi * (1 + Real.sqrt 2))))
    (hev_le1.mono fun n hn ↦ (norm_rayBackprojCLM_le (d n)).trans <| Real.sqrt_le_sqrt <| by
      have h1 : 1 + Real.sqrt 2 * ((d n).δs / (d n).δx) ≤ 1 + Real.sqrt 2 := by
        nlinarith [Real.sqrt_nonneg 2]
      nlinarith [mul_le_mul_of_nonneg_left h1 Real.pi_pos.le, Real.sqrt_nonneg 2])
    dense_sinoCcSet (fun v hv ↦ ?_) g
  simp_rw [rayBackprojCLM_def]
  have hlim_dom : Tendsto (fun n ↦ Real.sqrt 2 / 2 * (d n).δx + (d n).δs) atTop (𝓝 0) := by
    simpa using (hdx.const_mul (Real.sqrt 2 / 2)).add hds
  have hlim_err : Tendsto (fun n ↦ Real.sqrt 2 * ((d n).δs / (d n).δx)) atTop (𝓝 0) := by
    simpa using hbal_zero.const_mul (Real.sqrt 2)
  refine tendsto_convBackproj_on_sinoCcSet d (fun n ↦ rayWeight (d n)) hdx hdphi hds
    (fun n q t ↦ rayWeight_nonneg (d n) ((d n).phi q) t)
    (R := fun n ↦ Real.sqrt 2 / 2 * (d n).δx) (by simpa using hdx.const_mul (Real.sqrt 2 / 2))
    (fun n q t ht ↦ rayWeight_eq_zero_of_sBar_lt (d n) ((d n).phi q)
      ((sBar_le_sqrt_two_div_two (d n) _).trans_lt ht)) (B := 1 + Real.sqrt 2) (by positivity)
    (hev_le1.mono fun n hn q t ↦ by
      have hφ : (d n).phi q ∈ Ico 0 Real.pi := ⟨(d n).hphi_nonneg q, (d n).hphi_lt_pi q⟩
      have hle := unimodal_riemann_sum_le (rayWeight_neg (d n) ((d n).phi q))
        (rayWeight_nonneg (d n) ((d n).phi q)) (rayWeight_antitoneOn_Ici (d n) hφ)
        (rayWeight_le_sqrt_two_div (d n) ((d n).phi q)) (integrable_rayWeight (d n) hφ)
        (integral_rayWeight (d n) hφ) (d n) t
      rw [show (d n).δs * (Real.sqrt 2 / (d n).δx) = Real.sqrt 2 * ((d n).δs / (d n).δx) by ring]
        at hle; nlinarith [Real.sqrt_nonneg 2])
    (fun r hr ε hε ↦ ((hlim_dom.eventually (gt_mem_nhds (sub_pos.mpr hr.2))).and
      (hlim_err.eventually (gt_mem_nhds hε))).mono fun n ⟨hdom, herr⟩ q t ht ↦ by
      have hφ : (d n).phi q ∈ Ico 0 Real.pi := ⟨(d n).hphi_nonneg q, (d n).hphi_lt_pi q⟩
      have hrad_nn : 0 ≤ Real.sqrt 2 / 2 * (d n).δx :=
        mul_nonneg (by positivity) (d n).δx_pos.le
      exact (abs_unimodal_riemann_sum_sub_one_le (rayWeight_neg (d n) ((d n).phi q))
        (rayWeight_nonneg (d n) ((d n).phi q)) (rayWeight_antitoneOn_Ici (d n) hφ)
        (rayWeight_le_sqrt_two_div (d n) ((d n).phi q)) (integrable_rayWeight (d n) hφ)
        (integral_rayWeight (d n) hφ) hrad_nn
        (fun u hu ↦ rayWeight_eq_zero_of_sBar_lt (d n) ((d n).phi q)
          ((sBar_le_sqrt_two_div_two (d n) _).trans_lt hu)) (d n) t
        (by linarith : |t| + Real.sqrt 2 / 2 * (d n).δx + (d n).δs ≤ 1)).trans
        (by rw [show (d n).δs * (Real.sqrt 2 / (d n).δx) =
          Real.sqrt 2 * ((d n).δs / (d n).δx) by ring]; exact herr.le)) hv

/-- Theorem 1, Part 3 (`\eqref{equ_thm_pixel_backprojection}`, tag
`(\mathrm{conv}^{\mathrm{pd*}})`): under componentwise vanishing resolution $\delta^n \to 0$ and
the lower resolution balance $\delta_x^n / \delta_s^n \le c$, the pixel-driven backprojections
converge strongly to $\mathcal{R}^*$ on $L^2(\mathcal{S})$. -/
theorem thm1_pixel_backproj_tendsto
    (d : ℕ → Discretization)
    (hdx : Tendsto (fun n ↦ (d n).δx) atTop (𝓝 0))
    (hdphi : Tendsto (fun n ↦ (d n).δphi) atTop (𝓝 0))
    (hds : Tendsto (fun n ↦ (d n).δs) atTop (𝓝 0))
    {c : ℝ} (_hc : 0 < c) (hbal : ∀ n, (d n).δx / (d n).δs ≤ c)
    (g : Lp ℝ 2 sinoMeasure) :
    Tendsto (fun n ↦ ‖backprojCLM g - pixelBackprojCLM (d n) g‖) atTop (𝓝 0) := by
  refine tendsto_norm_sub_of_uniform_bound_of_dense backprojCLM (fun n ↦ pixelBackprojCLM (d n))
    (M := Real.sqrt ((4 * Real.sqrt 2 + 2 * c) * Real.pi))
    (.of_forall fun n ↦ (norm_pixelBackprojCLM_le (d n)).trans <| Real.sqrt_le_sqrt <|
      mul_le_mul_of_nonneg_right (by linarith [hbal n]) Real.pi_pos.le)
    dense_sinoCcSet (fun v hv ↦ ?_) g
  simp_rw [pixelBackprojCLM_def]
  have hlim_s2 : Tendsto (fun n ↦ (d n).δs / 2) atTop (𝓝 0) := by simpa using hds.div_const 2
  refine tendsto_convBackproj_on_sinoCcSet d (fun n _ t ↦ pixelWeight (d n) t) hdx hdphi hds
    (fun n _ t ↦ pixelWeight_nonneg (d n) t) (R := fun n ↦ (d n).δs) hds
    (fun n _ t ht ↦ pixelWeight_eq_zero_of_le_abs (d n) ht.le) (B := 1) zero_le_one
    (.of_forall fun n _ t ↦ by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (lemma1_pixel_sum_le (d n) t) (d n).δs_pos.le).trans_eq
        (mul_one_div_cancel (d n).δs_ne_zero))
    (fun r hr ε hε ↦ (hlim_s2.eventually (gt_mem_nhds (sub_pos.mpr hr.2))).mono fun n hn _ t ht ↦ by
      have hlo : (d n).detCenter ⟨0, (d n).hNs⟩ ≤ t := by
        rw [(d n).detCenter_zero]; linarith [(abs_le.mp ht).1]
      have hhi : t ≤ (d n).detCenter ⟨(d n).Ns - 1, Nat.sub_lt (d n).hNs Nat.one_pos⟩ := by
        rw [(d n).detCenter_last]; linarith [(abs_le.mp ht).2]
      rw [← Finset.mul_sum, lemma1_pixel_sum_eq (d n) hlo hhi, mul_one_div_cancel (d n).δs_ne_zero,
        sub_self, abs_zero]; exact hε.le) hv

/-! ### Bundled Theorem 1 and unconditional joint non-vacuity witness -/

/-- Theorem 1 (`Thm_approximation_ray_driven`, tags `(\mathrm{conv}^{\mathrm{rd}})`,
`(\mathrm{conv}^{\mathrm{rd*}})`, `(\mathrm{conv}^{\mathrm{pd*}})`): strong-operator
$L^2$-convergence of the ray-driven forward operator, ray-driven backprojection, and pixel-driven
backprojection under componentwise vanishing resolution parameters and the respective
resolution-balance hypotheses. -/
theorem Thm_approximation_ray_driven
    (d : ℕ → Discretization)
    (hdx : Tendsto (fun n ↦ (d n).δx) atTop (𝓝 0))
    (hdphi : Tendsto (fun n ↦ (d n).δphi) atTop (𝓝 0))
    (hds : Tendsto (fun n ↦ (d n).δs) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) :
    ((∀ n, (d n).δs / (d n).δx < c) →
      ∀ f : Lp ℝ 2 diskMeasure,
        Tendsto (fun n ↦ ‖radonCLM f - rayRadonCLM (d n) f‖) atTop (𝓝 0)) ∧
    (Tendsto (fun n ↦ (d n).δs / (d n).δx) atTop (𝓝 0) →
      ∀ g : Lp ℝ 2 sinoMeasure,
        Tendsto (fun n ↦ ‖backprojCLM g - rayBackprojCLM (d n) g‖) atTop (𝓝 0)) ∧
    ((∀ n, (d n).δx / (d n).δs ≤ c) →
      ∀ g : Lp ℝ 2 sinoMeasure,
        Tendsto (fun n ↦ ‖backprojCLM g - pixelBackprojCLM (d n) g‖) atTop (𝓝 0)) :=
  ⟨fun hbal f ↦ thm1_ray_radon_tendsto d hdx hdphi hds hc hbal f,
   fun hbal_zero g ↦ thm1_ray_backproj_tendsto d hdx hdphi hds hbal_zero g,
   fun hbal g ↦ thm1_pixel_backproj_tendsto d hdx hdphi hds hc hbal g⟩

private noncomputable def uniformGrid (Nx Ns Nphi : ℕ)
    (hNx : 0 < Nx) (hNs : 0 < Ns) (hNphi : 0 < Nphi) : Discretization where
  Nx := Nx; hNx := hNx; Ns := Ns; hNs := hNs; Nphi := Nphi; hNphi := hNphi
  phi := fun q ↦ Real.pi * (q : ℝ) / (Nphi : ℝ)
  hphi_strictMono := fun _ _ hab ↦ div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hab) Real.pi_pos) (Nat.cast_pos.mpr hNphi)
  hphi_nonneg := fun _ ↦ div_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)
  hphi_lt_pi := fun q ↦ (div_lt_iff₀ (Nat.cast_pos.mpr hNphi)).mpr
    (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr q.2) Real.pi_pos)

private lemma δphi_uniformGrid (Nx Ns Nphi : ℕ)
    (hNx : 0 < Nx) (hNs : 0 < Ns) (hNphi : 0 < Nphi) :
    (uniformGrid Nx Ns Nphi hNx hNs hNphi).δphi = Real.pi / (Nphi : ℝ) := by
  set d := uniformGrid Nx Ns Nphi hNx hNs hNphi
  have hN : (Nphi : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNphi.ne'
  have hphi : ∀ q : Fin d.Nphi, d.phi q = Real.pi * (q : ℝ) / (Nphi : ℝ) := fun _ ↦ rfl
  have hl : ∀ q : Fin d.Nphi, d.angleLeft q = Real.pi * ((q : ℝ) - 1 / 2) / (Nphi : ℝ) := fun q ↦ by
    rw [d.angleLeft_def]; split_ifs with h0
    · simp only [hphi, h0, Nat.cast_zero, show d.Nphi = Nphi from rfl,
        Nat.cast_sub (Nat.succ_le_of_lt hNphi), Nat.cast_one]; field_simp [hN]; ring
    · simp only [hphi, Nat.cast_sub (Nat.pos_of_ne_zero h0), Nat.cast_one]; field_simp [hN]; ring
  have hr : ∀ q : Fin d.Nphi, d.angleRight q = Real.pi * ((q : ℝ) + 1 / 2) / (Nphi : ℝ) :=
    fun q ↦ by
    rw [d.angleRight_def]; split_ifs with hlt
    · simp only [hphi, Nat.cast_add, Nat.cast_one]; field_simp [hN]; ring
    · have hNphi_eq : d.Nphi = Nphi := rfl
      have hlt' : q.1 < Nphi := hNphi_eq ▸ q.2
      have hcast : (q : ℝ) + 1 = (Nphi : ℝ) := by exact_mod_cast (by omega : q.1 + 1 = Nphi)
      simp only [hphi, Nat.cast_zero]; field_simp [hN]; linarith
  have hw : ∀ q : Fin d.Nphi, d.angleWidth q = Real.pi / (Nphi : ℝ) := fun q ↦ by
    rw [d.angleWidth_def, hr q, hl q]; field_simp [hN]; ring
  rw [d.δphi_def]
  exact le_antisymm (Finset.sup'_le _ _ fun q _ ↦ (hw q).le)
    ((hw ⟨0, d.hNphi⟩).symm.trans_le (Finset.le_sup' d.angleWidth (Finset.mem_univ _)))

/-- Unconditional joint non-vacuity witness for `Thm_approximation_ray_driven`: there exist
explicit sequences of discretizations and a positive balance constant $c > 0$ jointly satisfying
the componentwise convergence and resolution-balance hypotheses of all three parts of Theorem 1. -/
theorem nonvacuity_Thm_approximation_ray_driven :
    ∃ (c : ℝ) (d₁ d₂ : ℕ → Discretization), 0 < c ∧
      Tendsto (fun n ↦ (d₁ n).δx) atTop (𝓝 0) ∧ Tendsto (fun n ↦ (d₁ n).δphi) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (d₁ n).δs) atTop (𝓝 0) ∧ (∀ n, (d₁ n).δs / (d₁ n).δx < c) ∧
      (∀ n, (d₁ n).δx / (d₁ n).δs ≤ c) ∧ Tendsto (fun n ↦ (d₂ n).δx) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (d₂ n).δphi) atTop (𝓝 0) ∧ Tendsto (fun n ↦ (d₂ n).δs) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (d₂ n).δs / (d₂ n).δx) atTop (𝓝 0) := by
  let d₁ : ℕ → Discretization := fun n ↦
    uniformGrid (n + 1) (n + 1) (n + 1) (Nat.succ_pos n) (Nat.succ_pos n) (Nat.succ_pos n)
  let d₂ : ℕ → Discretization := fun n ↦
    uniformGrid (n + 1) ((n + 1) ^ 2) (n + 1)
      (Nat.succ_pos n) (pow_pos (Nat.succ_pos n) 2) (Nat.succ_pos n)
  have ht1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ht1.const_mul 2
  have htp : Tendsto (fun n : ℕ ↦ Real.pi / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ht1.const_mul Real.pi
  have htsq : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (((n : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (ht1.pow 2).const_mul 2
  refine ⟨2, d₁, d₂, by norm_num,
    ht2.congr fun n ↦ by simp [d₁, uniformGrid, Discretization.δx_def],
    htp.congr fun n ↦ by simpa [d₁] using (δphi_uniformGrid (n + 1) (n + 1) (n + 1)
      (Nat.succ_pos n) (Nat.succ_pos n) (Nat.succ_pos n)).symm,
    ht2.congr fun n ↦ by simp [d₁, uniformGrid, Discretization.δs_def],
    fun n ↦ by rw [show (d₁ n).δs = (d₁ n).δx by simp [d₁, uniformGrid, Discretization.δx_def,
      Discretization.δs_def], div_self (d₁ n).δx_ne_zero]; norm_num,
    fun n ↦ by rw [show (d₁ n).δx = (d₁ n).δs by simp [d₁, uniformGrid, Discretization.δx_def,
      Discretization.δs_def], div_self (d₁ n).δs_ne_zero]; norm_num,
    ht2.congr fun n ↦ by simp [d₂, uniformGrid, Discretization.δx_def],
    htp.congr fun n ↦ by simpa [d₂] using (δphi_uniformGrid (n + 1) ((n + 1) ^ 2) (n + 1)
      (Nat.succ_pos n) (pow_pos (Nat.succ_pos n) 2) (Nat.succ_pos n)).symm,
    htsq.congr fun n ↦ by simp [d₂, uniformGrid, Discretization.δs_def],
    ht1.congr fun n ↦ by
      have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
      simp only [d₂, uniformGrid, Discretization.δs_def, Discretization.δx_def, Nat.cast_pow,
        Nat.cast_add, Nat.cast_one]; field_simp [hpos]⟩

end Papers.arxiv_2501_11451
