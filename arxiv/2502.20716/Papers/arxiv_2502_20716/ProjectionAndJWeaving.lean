module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Animesh Bhandari, "Study
   of weaving frames in Krein spaces", arXiv:2502.20716v1, https://arxiv.org/abs/2502.20716, DOI:
   https://doi.org/10.4153/S0008439525101264. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.WeavingFrame

/-!
# Orthogonal Projections and Krein Weaving Characterization (Section 2, Part 2)

Formalization of closed index-subset spans (`closedSpanOn`) and Theorem 2.11 of Avinash Bhardwaj
and Animesh Bhandari, *Study of weaving frames in Krein spaces* (`arXiv:2502.20716v1`,
*Can. Math. Bull.* 69 (2026), 456–471), under standard Lean axioms (`J`-frames and `J`-weaving
frames from Definition 2.12 through Theorem 2.18 are formalized in
`Papers.arxiv_2502_20716.JWeaving`):

- **Theorem 2.11** (`theorem_2_11_forward`, `theorem_2_11_converse`,
  `theorem_2_11_converse_orth`, `theorem_2_11_counterexample_proj_restriction`,
  `theorem_2_11_counterexample_orth_proj_restriction`, `theorem_2_11_counterexample_converse`,
  `theorem_2_11_hZ_not_necessary`): orthogonal-projection characterization of Krein weaving frames
  onto `K_σ := kreinOrthogonal J (closedSpanOn 𝕜 z σ)` and `(closedSpanOn 𝕜 z σ)ᗮ`, sharp
  converse under uniform subspace frame bounds, finite counterexamples in `(ℂ², diag(1, -1))`
  showing `P (z' 1) ∉ closedSpanOn ℂ z' σᶜ`, an infinite-dimensional counterexample showing the
  literal converse `(2) ⇒ (1)` fails even when `Z_σᗮ ≤ Z_{σᶜ}`, and non-necessity of `hZ`.
-/

public section
noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2502_20716

/-! ### Series helpers -/
section Helpers

variable {ι : Type*}

private lemma summable_subtype_of_summable {f : ι → ℝ} (hf : Summable f) (S : Set ι) :
    Summable (fun i : ↑S ↦ f i) :=
  hf.subtype fun i ↦ i ∈ S

private lemma tsum_subtype_eq_of_eq_zero {f : ι → ℝ} (S : Set ι)
    (h0 : ∀ i ∉ S, f i = 0) : (∑' i : ↑S, f i) = ∑' i : ι, f i := by
  rw [tsum_subtype S f]
  refine tsum_congr fun i ↦ ?_
  by_cases hi : i ∈ S
  · simp [hi]
  · simp [hi, h0 i hi]

private lemma tsum_subtype_add_compl {f : ι → ℝ} (hf : Summable f) (S : Set ι) :
    (∑' i : ↑S, f i) + (∑' i : ↑Sᶜ, f i) = ∑' i : ι, f i := by
  rw [tsum_subtype S f, tsum_subtype Sᶜ f, ← (hf.indicator S).tsum_add (hf.indicator Sᶜ)]
  exact tsum_congr fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]

private lemma tsum_subtype_le_of_nonneg {f : ι → ℝ} (hf : Summable f)
    (hnn : ∀ i : ι, 0 ≤ f i) (S : Set ι) :
    (∑' i : ↑S, f i) ≤ ∑' i : ι, f i := by
  rw [tsum_subtype S f]
  refine (hf.indicator S).tsum_le_tsum (fun i ↦ ?_) hf
  by_cases hi : i ∈ S
  · simp [hi]
  · simp [hi, hnn i]

end Helpers

/-! ### Closed linear span on index subsets and Krein-orthogonal complements -/
section ClosedSpanHelpers

variable {𝕜 K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

variable (𝕜) in
/-- Topological closure of the `𝕜`-linear span of `{z i | i ∈ σ}` in `K`. -/
@[expose] def closedSpanOn (z : ι → K) (σ : Set ι) : Submodule 𝕜 K :=
  (Submodule.span 𝕜 (z '' σ)).topologicalClosure

theorem closedSpanOn_def (z : ι → K) (σ : Set ι) :
    closedSpanOn 𝕜 z σ = (Submodule.span 𝕜 (z '' σ)).topologicalClosure := rfl

theorem mem_closedSpanOn_of_mem {z : ι → K} {σ : Set ι} {i : ι} (hi : i ∈ σ) :
    z i ∈ closedSpanOn 𝕜 z σ :=
  (Submodule.span 𝕜 (z '' σ)).le_topologicalClosure (Submodule.subset_span ⟨i, hi, rfl⟩)

theorem isClosed_closedSpanOn (z : ι → K) (σ : Set ι) :
    IsClosed (closedSpanOn 𝕜 z σ : Set K) :=
  (Submodule.span 𝕜 (z '' σ)).isClosed_topologicalClosure
end ClosedSpanHelpers
section ClosedSpanComplete

variable {𝕜 K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

theorem kreinOrthogonal_eq_preimage_orthogonal {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (M : Submodule 𝕜 K) :
    (kreinOrthogonal J M : Set K) = (J : K → K) ⁻¹' (Mᗮ : Set K) := by
  ext x
  simp only [SetLike.mem_coe, mem_kreinOrthogonal_iff, Set.mem_preimage, Submodule.mem_orthogonal,
    kreinInner_apply]
  refine ⟨fun h y hyM ↦ ?_, fun h y hyM ↦ ?_⟩
  · rw [← hJ.inner_left]; exact h y hyM
  · rw [hJ.inner_left]; exact h y hyM

theorem isClosed_kreinOrthogonal {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (M : Submodule 𝕜 K) :
    IsClosed (kreinOrthogonal J M : Set K) := by
  rw [kreinOrthogonal_eq_preimage_orthogonal hJ M]
  exact M.isClosed_orthogonal.preimage J.continuous

theorem mem_kreinOrthogonal_closedSpanOn_iff {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (z : ι → K) (σ : Set ι) (x : K) :
    x ∈ kreinOrthogonal J (closedSpanOn 𝕜 z σ) ↔ ∀ i ∈ σ, kreinInner J x (z i) = 0 := by
  refine ⟨fun h i hi ↦ h (z i) (mem_closedSpanOn_of_mem hi), fun h y hy ↦ ?_⟩
  have hcl : closedSpanOn 𝕜 z σ ≤ kreinOrthogonal J (Submodule.span 𝕜 {x}) := by
    refine (Submodule.span 𝕜 (z '' σ)).topologicalClosure_minimal ?_
      (isClosed_kreinOrthogonal hJ _)
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩ w hw
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [kreinInner_smul_right, ← hJ.star_kreinInner, h i hi, star_zero, mul_zero]
  have hx_in : x ∈ Submodule.span 𝕜 {x} := Submodule.subset_span (Set.mem_singleton x)
  have hyx := hcl hy x hx_in
  rw [← hJ.star_kreinInner, hyx, star_zero]
end ClosedSpanComplete

/-! ### Theorem 2.11: Orthogonal projections and Krein weaving frames -/
section Theorem211

variable {𝕜 K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- **Theorem 2.11 (Forward direction)**: if `z` and `z'` are Krein weaving frames with universal
bounds `(α, β)`, then for every `σ : Set ι`, the projected families `{P_{K_σ} (J z'_i) | i ∈ σᶜ}`
on `K_σ := kreinOrthogonal J (closedSpanOn 𝕜 z σ)` and `{P_{Z_σᗮ} (z'_i) | i ∈ σᶜ}` on
`(closedSpanOn 𝕜 z σ)ᗮ` are `(α, β)`-Hilbert frames. -/
theorem theorem_2_11_forward {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {z z' : ι → K} {α β : ℝ}
    (hw : ∀ σ : Set ι, IsKreinFrame J (weaveFamily σ z z') α β) (σ : Set ι) :
    let Z_σ : Submodule 𝕜 K := closedSpanOn 𝕜 z σ
    let K_σ : Submodule 𝕜 K := kreinOrthogonal J Z_σ
    have : K_σ.HasOrthogonalProjection :=
      @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 _ _ _ _ K_σ
        (isClosed_kreinOrthogonal hJ Z_σ).completeSpace_coe
    have : Z_σᗮ.HasOrthogonalProjection :=
      @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 _ _ _ _ Z_σᗮ
        Z_σ.isClosed_orthogonal.completeSpace_coe
    IsHilbertFrame 𝕜 (fun i : ↑σᶜ ↦ K_σ.orthogonalProjectionOnto (J (z' i))) α β ∧
      IsHilbertFrame 𝕜 (fun i : ↑σᶜ ↦ Z_σᗮ.orthogonalProjectionOnto (z' i)) α β := by
  intro Z_σ K_σ
  have hK_cl : IsClosed (K_σ : Set K) := isClosed_kreinOrthogonal hJ Z_σ
  have : K_σ.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 _ _ _ _ K_σ hK_cl.completeSpace_coe
  have : Z_σᗮ.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 _ _ _ _ Z_σᗮ
      Z_σ.isClosed_orthogonal.completeSpace_coe
  obtain ⟨hα, hαβ, hwf⟩ := isKreinFrame_iff.mp (hw σ)
  refine ⟨?_, ?_⟩
  · rw [isHilbertFrame_iff]
    refine ⟨hα, hαβ, fun x ↦ ?_⟩
    have hx_orth : ∀ i ∈ σ, kreinInner J (x : K) (z i) = 0 :=
      (mem_kreinOrthogonal_closedSpanOn_iff hJ z σ x).mp x.2
    have hinner : ∀ i : ↑σᶜ,
        ⟪K_σ.orthogonalProjectionOnto (J (z' i)), x⟫_𝕜 =
          kreinInner J (x : K) (z' i) := fun i ↦ by
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, kreinInner_apply]
    let g : ι → ℝ := fun i ↦ ‖kreinInner J (x : K) (weaveFamily σ z z' i)‖ ^ 2
    have hg_sum : Summable g := (hwf (x : K)).1
    have hg_sub : ∀ i : ↑σᶜ,
        ‖⟪K_σ.orthogonalProjectionOnto (J (z' i)), x⟫_𝕜‖ ^ 2 = g i := fun i ↦ by
      simp only [g, hinner i, weaveFamily_apply_of_notMem z z' i.2]
    have hsum_sub : Summable
        (fun i : ↑σᶜ ↦ ‖⟪K_σ.orthogonalProjectionOnto (J (z' i)), x⟫_𝕜‖ ^ 2) := by
      simp_rw [hg_sub]; exact summable_subtype_of_summable hg_sum σᶜ
    have htsum_eq :
        (∑' i : ↑σᶜ, ‖⟪K_σ.orthogonalProjectionOnto (J (z' i)), x⟫_𝕜‖ ^ 2) =
          ∑' i : ι, g i := by
      simp_rw [hg_sub]
      refine tsum_subtype_eq_of_eq_zero σᶜ fun i hi ↦ ?_
      rw [Set.notMem_compl_iff] at hi
      dsimp only [g]
      rw [weaveFamily_apply_of_mem z z' hi, hx_orth i hi, norm_zero, sq, mul_zero]
    refine ⟨hsum_sub, ?_, ?_⟩
    · rw [htsum_eq]; exact (hwf (x : K)).2.1
    · rw [htsum_eq]; exact (hwf (x : K)).2.2
  · rw [isHilbertFrame_iff]
    have hhilb := isHilbertFrame_iff.mp
      ((hJ.isKreinFrame_iff_isHilbertFrame).mp (hw σ))
    refine ⟨hα, hαβ, fun x ↦ ?_⟩
    have hx_orth : ∀ i ∈ σ, ⟪z i, (x : K)⟫_𝕜 = 0 := fun i hi ↦
      (Submodule.mem_orthogonal Z_σ (x : K)).mp x.2 (z i) (mem_closedSpanOn_of_mem hi)
    have hinner : ∀ i : ↑σᶜ,
        ⟪Z_σᗮ.orthogonalProjectionOnto (z' i), x⟫_𝕜 = ⟪z' i, (x : K)⟫_𝕜 := fun i ↦
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right x (z' i)
    let g : ι → ℝ := fun i ↦ ‖⟪weaveFamily σ z z' i, (x : K)⟫_𝕜‖ ^ 2
    have hg_sum : Summable g := (hhilb.2.2 (x : K)).1
    have hg_sub : ∀ i : ↑σᶜ,
        ‖⟪Z_σᗮ.orthogonalProjectionOnto (z' i), x⟫_𝕜‖ ^ 2 = g i := fun i ↦ by
      simp only [g, hinner i, weaveFamily_apply_of_notMem z z' i.2]
    have hsum_sub : Summable
        (fun i : ↑σᶜ ↦ ‖⟪Z_σᗮ.orthogonalProjectionOnto (z' i), x⟫_𝕜‖ ^ 2) := by
      simp_rw [hg_sub]; exact summable_subtype_of_summable hg_sum σᶜ
    have htsum_eq :
        (∑' i : ↑σᶜ, ‖⟪Z_σᗮ.orthogonalProjectionOnto (z' i), x⟫_𝕜‖ ^ 2) =
          ∑' i : ι, g i := by
      simp_rw [hg_sub]
      refine tsum_subtype_eq_of_eq_zero σᶜ fun i hi ↦ ?_
      rw [Set.notMem_compl_iff] at hi
      simp [g, weaveFamily_apply_of_mem z z' hi, hx_orth i hi]
    refine ⟨hsum_sub, ?_, ?_⟩
    · rw [htsum_eq]; exact (hhilb.2.2 (x : K)).2.1
    · rw [htsum_eq]; exact (hhilb.2.2 (x : K)).2.2

private lemma kreinOrthogonal_orthogonal_eq_map_J {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (Z : Submodule 𝕜 K) (hZ : IsClosed (Z : Set K)) :
    (kreinOrthogonal J Z)ᗮ = Z.map (J : K →ₗ[𝕜] K) := by
  have hmap_cl : IsClosed ((Z.map (J : K →ₗ[𝕜] K) : Submodule 𝕜 K) : Set K) := by
    have heq :
        ((Z.map (J : K →ₗ[𝕜] K) : Submodule 𝕜 K) : Set K) = (J : K → K) ⁻¹' (Z : Set K) := by
      ext x
      simp only [SetLike.mem_coe, Submodule.mem_map, ContinuousLinearMap.coe_coe, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
          have hyx' : J y = x := hyx
          rw [← hyx', hJ.involutive]; exact hy,
        fun hx ↦ ⟨J x, hx, hJ.involutive x⟩⟩
    rw [heq]; exact hZ.preimage J.continuous
  have : (Z.map (J : K →ₗ[𝕜] K)).HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 _ _ _ _ _ hmap_cl.completeSpace_coe
  have hK : kreinOrthogonal J Z = (Z.map (J : K →ₗ[𝕜] K))ᗮ := by
    ext x; simp only [mem_kreinOrthogonal_iff, Submodule.mem_orthogonal, Submodule.mem_map,
      ContinuousLinearMap.coe_coe]
    exact ⟨fun h u ⟨y, hy, hyu⟩ ↦ hyu ▸ h y hy, fun h y hy ↦ h (J y) ⟨y, hy, rfl⟩⟩
  rw [hK, Submodule.orthogonal_orthogonal]

/-- **Theorem 2.11 (Sharp converse)**: if `z` and `z'` are Bessel families and there exist uniform
bounds `0 < α₁ ≤ β₁` and `0 < α₂ ≤ β₂` such that for every `σ : Set ι`, `{z_i | i ∈ σ}` is an
`(α₁, β₁)`-Hilbert frame for `Z_σ := closedSpanOn 𝕜 z σ` and `{P_{K_σ} (J z'_i) | i ∈ σᶜ}` is an
`(α₂, β₂)`-Hilbert frame for `K_σ := kreinOrthogonal J Z_σ`, then `z` and `z'` are Krein weaving
frames. -/
theorem theorem_2_11_converse {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {z z' : ι → K} {B₁ B₂ : ℝ}
    (hz : IsBesselFamily 𝕜 z B₁) (hz' : IsBesselFamily 𝕜 z' B₂)
    {α₁ β₁ α₂ β₂ : ℝ}
    (hZ : ∀ σ : Set ι,
      IsHilbertFrame 𝕜
        (fun i : ↑σ ↦ (⟨z i, mem_closedSpanOn_of_mem i.2⟩ : closedSpanOn 𝕜 z σ)) α₁ β₁)
    (hK : ∀ σ : Set ι,
      let Z_σ : Submodule 𝕜 K := closedSpanOn 𝕜 z σ
      let K_σ : Submodule 𝕜 K := kreinOrthogonal J Z_σ
      have : K_σ.HasOrthogonalProjection :=
        @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 _ _ _ _ K_σ
          (isClosed_kreinOrthogonal hJ Z_σ).completeSpace_coe
      IsHilbertFrame 𝕜 (fun i : ↑σᶜ ↦ K_σ.orthogonalProjectionOnto (J (z' i))) α₂ β₂) :
    AreKreinWeavingFrames J z z' := by
  obtain ⟨hα₁, _, _⟩ := isHilbertFrame_iff.mp (hZ ∅)
  obtain ⟨hα₂, _, _⟩ := isHilbertFrame_iff.mp (hK Set.univ)
  have hB₂ : 0 ≤ B₂ := hz'.nonneg
  let δ : ℝ := α₂ / (4 * (B₂ + 1))
  have hδ_pos : 0 < δ := by positivity
  let α_star : ℝ := min (α₁ * δ / (1 + δ)) (α₂ / (4 * (1 + δ)))
  have hα_star_pos : 0 < α_star := lt_min (by positivity) (by positivity)
  let β_star : ℝ := max (B₁ + B₂) α_star
  refine ⟨α_star, β_star, hα_star_pos, le_max_right _ _, fun σ ↦ ?_⟩
  let Z_σ : Submodule 𝕜 K := closedSpanOn 𝕜 z σ
  let K_σ : Submodule 𝕜 K := kreinOrthogonal J Z_σ
  have hK_cl : IsClosed (K_σ : Set K) := isClosed_kreinOrthogonal hJ Z_σ
  have : K_σ.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 _ _ _ _ K_σ hK_cl.completeSpace_coe
  have hZσ_frame := (isHilbertFrame_iff.mp (hZ σ)).2.2
  have hKσ_frame := (isHilbertFrame_iff.mp (hK σ)).2.2
  have hw_bessel := (hz.weaveFamily hz' σ).mono (le_max_left (B₁ + B₂) α_star)
  rw [isKreinFrame_iff]
  refine ⟨hα_star_pos, le_max_right _ _, fun k ↦ ?_⟩
  have hnorm_eq : ∀ i : ι,
      ‖kreinInner J k (weaveFamily σ z z' i)‖ ^ 2 =
        ‖⟪weaveFamily σ z z' i, J k⟫_𝕜‖ ^ 2 := fun i ↦ by
    rw [kreinInner_apply, hJ.inner_left]
  have hsum_k : Summable (fun i : ι ↦ ‖kreinInner J k (weaveFamily σ z z' i)‖ ^ 2) := by
    simp_rw [hnorm_eq]; exact hw_bessel.summable (J k)
  have hup_k : (∑' i : ι, ‖kreinInner J k (weaveFamily σ z z' i)‖ ^ 2) ≤ β_star * ‖k‖ ^ 2 := by
    simp_rw [hnorm_eq]; exact (hw_bessel.tsum_le (J k)).trans_eq (by rw [hJ.norm_map])
  refine ⟨hsum_k, ?_, hup_k⟩
  obtain ⟨u, huK, v, hvKorth, huv_eq⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K_σ) k
  have hk_pyth : ‖k‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v (hvKorth u huK)
    rw [← huv_eq] at hp; simpa only [sq] using hp
  have hv_map : v ∈ Z_σ.map (J : K →ₗ[𝕜] K) := by
    rw [← kreinOrthogonal_orthogonal_eq_map_J hJ Z_σ (isClosed_closedSpanOn z σ)]
    exact hvKorth
  obtain ⟨w₀, hw₀Z, hw₀_eq⟩ := Submodule.mem_map.mp hv_map
  have hw₀J : J w₀ = v := hw₀_eq
  have hw₀_norm : ‖w₀‖ = ‖v‖ := by rw [← hw₀J, hJ.norm_map]
  let w : Z_σ := ⟨w₀, hw₀Z⟩
  let u₀ : K_σ := ⟨u, huK⟩
  have hsplit :
      (∑' i : ι, ‖kreinInner J k (weaveFamily σ z z' i)‖ ^ 2) =
        (∑' i : ↑σ, ‖kreinInner J k (z i)‖ ^ 2) +
          (∑' i : ↑σᶜ, ‖kreinInner J k (z' i)‖ ^ 2) := by
    rw [← tsum_subtype_add_compl hsum_k σ]
    congr 1
    · exact tsum_congr fun i ↦ by rw [weaveFamily_apply_of_mem z z' i.2]
    · exact tsum_congr fun i ↦ by rw [weaveFamily_apply_of_notMem z z' i.2]
  have hsigma_low : α₁ * ‖v‖ ^ 2 ≤ ∑' i : ↑σ, ‖kreinInner J k (z i)‖ ^ 2 := by
    have hu_orth : ∀ i ∈ σ, kreinInner J u (z i) = 0 :=
      (mem_kreinOrthogonal_closedSpanOn_iff hJ z σ u).mp huK
    have hterm : ∀ i : ↑σ,
        ‖kreinInner J k (z i)‖ ^ 2 =
          ‖⟪(⟨z i, mem_closedSpanOn_of_mem i.2⟩ : Z_σ), w⟫_𝕜‖ ^ 2 := fun i ↦ by
      rw [huv_eq, kreinInner_add_left, hu_orth i i.2, zero_add, ← hw₀J, hJ.kreinInner_J_left]
      rfl
    simp_rw [hterm]
    simpa [w, hw₀_norm] using (hZσ_frame w).2.1
  by_cases hcase : δ * ‖u‖ ^ 2 ≤ ‖v‖ ^ 2
  · have hk_le : ‖k‖ ^ 2 ≤ ((1 + δ) / δ) * ‖v‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]
      nlinarith [hk_pyth, hcase]
    have hlow1 : (α₁ * δ / (1 + δ)) * ‖k‖ ^ 2 ≤ ∑' i : ↑σ, ‖kreinInner J k (z i)‖ ^ 2 := by
      calc (α₁ * δ / (1 + δ)) * ‖k‖ ^ 2
          ≤ (α₁ * δ / (1 + δ)) * (((1 + δ) / δ) * ‖v‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hk_le (by positivity)
        _ = α₁ * ‖v‖ ^ 2 := by field_simp
        _ ≤ ∑' i : ↑σ, ‖kreinInner J k (z i)‖ ^ 2 := hsigma_low
    have hnonneg_c : 0 ≤ ∑' i : ↑σᶜ, ‖kreinInner J k (z' i)‖ ^ 2 :=
      tsum_nonneg fun _ ↦ sq_nonneg _
    rw [hsplit]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (hlow1.trans (le_add_of_nonneg_right hnonneg_c))
  · push Not at hcase
    have hu_sum_low : α₂ * ‖u‖ ^ 2 ≤ ∑' i : ↑σᶜ, ‖kreinInner J u (z' i)‖ ^ 2 := by
      have hterm : ∀ i : ↑σᶜ,
          ‖kreinInner J u (z' i)‖ ^ 2 =
            ‖⟪K_σ.orthogonalProjectionOnto (J (z' i)), u₀⟫_𝕜‖ ^ 2 := fun i ↦ by
        rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, kreinInner_apply]
      simp_rw [hterm]
      simpa [u₀] using (hKσ_frame u₀).2.1
    have hv_sum_all : Summable (fun i : ι ↦ ‖kreinInner J v (z' i)‖ ^ 2) := by
      have h1 : ∀ i : ι, ‖kreinInner J v (z' i)‖ ^ 2 = ‖⟪z' i, J v⟫_𝕜‖ ^ 2 := fun i ↦ by
        rw [kreinInner_apply, hJ.inner_left]
      simp_rw [h1]; exact hz'.summable (J v)
    have hv_sum_up : (∑' i : ↑σᶜ, ‖kreinInner J v (z' i)‖ ^ 2) ≤ B₂ * ‖v‖ ^ 2 := by
      have h1 : ∀ i : ι, ‖kreinInner J v (z' i)‖ ^ 2 = ‖⟪z' i, J v⟫_𝕜‖ ^ 2 := fun i ↦ by
        rw [kreinInner_apply, hJ.inner_left]
      calc (∑' i : ↑σᶜ, ‖kreinInner J v (z' i)‖ ^ 2)
          ≤ ∑' i : ι, ‖kreinInner J v (z' i)‖ ^ 2 :=
              tsum_subtype_le_of_nonneg hv_sum_all (fun _ ↦ sq_nonneg _) σᶜ
        _ = ∑' i : ι, ‖⟪z' i, J v⟫_𝕜‖ ^ 2 := tsum_congr h1
        _ ≤ B₂ * ‖J v‖ ^ 2 := hz'.tsum_le (J v)
        _ = B₂ * ‖v‖ ^ 2 := by rw [hJ.norm_map]
    have hu_sum_sub : Summable (fun i : ↑σᶜ ↦ ‖kreinInner J u (z' i)‖ ^ 2) := by
      have h1 : ∀ i : ι, ‖kreinInner J u (z' i)‖ ^ 2 = ‖⟪z' i, J u⟫_𝕜‖ ^ 2 := fun i ↦ by
        rw [kreinInner_apply, hJ.inner_left]
      have hs : Summable (fun i : ι ↦ ‖kreinInner J u (z' i)‖ ^ 2) := by
        simp_rw [h1]; exact hz'.summable (J u)
      exact summable_subtype_of_summable hs σᶜ
    have hv_sum_sub : Summable (fun i : ↑σᶜ ↦ ‖kreinInner J v (z' i)‖ ^ 2) :=
      summable_subtype_of_summable hv_sum_all σᶜ
    have hk_sum_sub : Summable (fun i : ↑σᶜ ↦ ‖kreinInner J k (z' i)‖ ^ 2) := by
      have hs := summable_subtype_of_summable hsum_k σᶜ
      exact hs.congr fun i ↦ by rw [weaveFamily_apply_of_notMem z z' i.2]
    have hpt_mink : ∀ i : ↑σᶜ,
        ‖kreinInner J u (z' i)‖ ^ 2 ≤
          2 * ‖kreinInner J k (z' i)‖ ^ 2 + 2 * ‖kreinInner J v (z' i)‖ ^ 2 := fun i ↦ by
      have heq : kreinInner J u (z' i) = kreinInner J k (z' i) - kreinInner J v (z' i) := by
        rw [huv_eq, kreinInner_add_left]; ring
      rw [heq]
      have hn : ‖kreinInner J k (z' i) - kreinInner J v (z' i)‖ ≤
          ‖kreinInner J k (z' i)‖ + ‖kreinInner J v (z' i)‖ := norm_sub_le _ _
      nlinarith [sq_nonneg (‖kreinInner J k (z' i)‖ - ‖kreinInner J v (z' i)‖),
        norm_nonneg (kreinInner J k (z' i) - kreinInner J v (z' i))]
    have htsum_mink :
        (∑' i : ↑σᶜ, ‖kreinInner J u (z' i)‖ ^ 2) ≤
          2 * (∑' i : ↑σᶜ, ‖kreinInner J k (z' i)‖ ^ 2) +
            2 * (∑' i : ↑σᶜ, ‖kreinInner J v (z' i)‖ ^ 2) := by
      have h1 := hu_sum_sub.tsum_le_tsum hpt_mink
        ((hk_sum_sub.mul_left 2).add (hv_sum_sub.mul_left 2))
      rwa [(hk_sum_sub.mul_left 2).tsum_add (hv_sum_sub.mul_left 2),
        tsum_mul_left, tsum_mul_left] at h1
    have hB₂v : B₂ * ‖v‖ ^ 2 ≤ (α₂ / 4) * ‖u‖ ^ 2 := by
      have h1 : B₂ * ‖v‖ ^ 2 ≤ B₂ * (δ * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hcase.le hB₂
      have h2 : B₂ * δ ≤ α₂ / 4 := by
        simp only [δ]
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hα₂, hB₂]
      nlinarith [sq_nonneg ‖u‖]
    have hcomp_low : (α₂ / 4) * ‖u‖ ^ 2 ≤ ∑' i : ↑σᶜ, ‖kreinInner J k (z' i)‖ ^ 2 := by
      linarith [hu_sum_low, hv_sum_up, htsum_mink, hB₂v]
    have hk_le_u : ‖k‖ ^ 2 ≤ (1 + δ) * ‖u‖ ^ 2 := by nlinarith [hk_pyth, hcase]
    have hlow2 : (α₂ / (4 * (1 + δ))) * ‖k‖ ^ 2 ≤ ∑' i : ↑σᶜ, ‖kreinInner J k (z' i)‖ ^ 2 := by
      calc (α₂ / (4 * (1 + δ))) * ‖k‖ ^ 2
          ≤ (α₂ / (4 * (1 + δ))) * ((1 + δ) * ‖u‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hk_le_u (by positivity)
        _ = (α₂ / 4) * ‖u‖ ^ 2 := by field_simp
        _ ≤ ∑' i : ↑σᶜ, ‖kreinInner J k (z' i)‖ ^ 2 := hcomp_low
    have hnonneg_s : 0 ≤ ∑' i : ↑σ, ‖kreinInner J k (z i)‖ ^ 2 :=
      tsum_nonneg fun _ ↦ sq_nonneg _
    rw [hsplit]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (hlow2.trans (le_add_of_nonneg_left hnonneg_s))

/-- **Theorem 2.11 (Sharp converse via `Z_σᗮ`)**: equivalent form of `theorem_2_11_converse`
stated directly in terms of the orthogonal projection onto `Z_σᗮ := (closedSpanOn 𝕜 z σ)ᗮ`. -/
theorem theorem_2_11_converse_orth {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {z z' : ι → K} {B₁ B₂ : ℝ}
    (hz : IsBesselFamily 𝕜 z B₁) (hz' : IsBesselFamily 𝕜 z' B₂)
    {α₁ β₁ α₂ β₂ : ℝ}
    (hZ : ∀ σ : Set ι,
      IsHilbertFrame 𝕜
        (fun i : ↑σ ↦ (⟨z i, mem_closedSpanOn_of_mem i.2⟩ : closedSpanOn 𝕜 z σ)) α₁ β₁)
    (hZ_orth : ∀ σ : Set ι,
      let Z_σ : Submodule 𝕜 K := closedSpanOn 𝕜 z σ
      have : Z_σᗮ.HasOrthogonalProjection :=
        @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 _ _ _ _ Z_σᗮ
          Z_σ.isClosed_orthogonal.completeSpace_coe
      IsHilbertFrame 𝕜 (fun i : ↑σᶜ ↦ Z_σᗮ.orthogonalProjectionOnto (z' i)) α₂ β₂) :
    AreKreinWeavingFrames J z z' := by
  refine theorem_2_11_converse (α₂ := α₂) (β₂ := β₂) hJ hz hz' hZ fun σ ↦ ?_
  dsimp only
  let Z_σ : Submodule 𝕜 K := closedSpanOn 𝕜 z σ
  let K_σ : Submodule 𝕜 K := kreinOrthogonal J Z_σ
  have : Z_σᗮ.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 _ _ _ _ Z_σᗮ
      Z_σ.isClosed_orthogonal.completeSpace_coe
  have : K_σ.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 _ _ _ _ K_σ
      (isClosed_kreinOrthogonal hJ Z_σ).completeSpace_coe
  obtain ⟨hα₂, hαβ₂, hframe⟩ := isHilbertFrame_iff.mp (hZ_orth σ)
  rw [isHilbertFrame_iff]
  refine ⟨hα₂, hαβ₂, fun u ↦ ?_⟩
  have hJu : J (u : K) ∈ Z_σᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    have hu_orth : kreinInner J (u : K) y = 0 := u.2 y hy
    rw [kreinInner_apply, hJ.inner_left] at hu_orth
    exact hu_orth
  let v : Z_σᗮ := ⟨J (u : K), hJu⟩
  have hv_norm : ‖v‖ = ‖u‖ := hJ.norm_map (u : K)
  have hframe_v := hframe v
  simp_rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, hv_norm] at hframe_v
  simp_rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, hJ.inner_left]
  exact hframe_v

/-- First family `[(1, 0), (0, 1)]` in `EuclideanSpace ℂ (Fin 2)` for the Theorem 2.11
projection-restriction counterexample. -/
def thm211CounterZ : Fin 2 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]

/-- Second family `[(1, 0), (1, 1)]` in `EuclideanSpace ℂ (Fin 2)` for the Theorem 2.11
projection-restriction counterexample. -/
def thm211CounterZ' : Fin 2 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![1, 1]

/-- **Theorem 2.11 (Counterexample to `P|_{Z_{σᶜ}}` projection claim)**: on
`EuclideanSpace ℂ (Fin 2)` with `kreinDiagFinTwoComplex`, `thm211CounterZ = [(1, 0), (0, 1)]` and
`thm211CounterZ' = [(1, 0), (1, 1)]` form Krein weaving frames, yet at `σ = {0}`,
`P (z' 1) = (0, 1) ∉ closedSpanOn ℂ thm211CounterZ' σᶜ = span{(1, 1)}`. -/
theorem theorem_2_11_counterexample_proj_restriction :
    AreKreinWeavingFrames kreinDiagFinTwoComplex thm211CounterZ thm211CounterZ' ∧
      let σ : Set (Fin 2) := {0}
      let Z_σ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := closedSpanOn ℂ thm211CounterZ σ
      let K_σ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
        kreinOrthogonal kreinDiagFinTwoComplex Z_σ
      have : K_σ.HasOrthogonalProjection :=
        @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ _ _ _ _ K_σ
          (isClosed_kreinOrthogonal isFundamentalSymmetry_kreinDiagFinTwoComplex
            Z_σ).completeSpace_coe
      (K_σ.orthogonalProjectionOnto (thm211CounterZ' 1) : EuclideanSpace ℂ (Fin 2)) ∉
        closedSpanOn ℂ thm211CounterZ' σᶜ := by
  refine ⟨?_, ?_⟩
  · rw [IsFundamentalSymmetry.areKreinWeavingFrames_iff_areHilbertWeavingFrames
      isFundamentalSymmetry_kreinDiagFinTwoComplex]
    refine ⟨1 / 3, 3, by norm_num, by norm_num, fun σ ↦ ?_⟩
    rw [isHilbertFrame_iff]
    refine ⟨by norm_num, by norm_num, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
    rw [tsum_fintype, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : ⟪weaveFamily σ thm211CounterZ thm211CounterZ' 0, x⟫_ℂ = x 0 := by
      by_cases h : (0 : Fin 2) ∈ σ <;>
        simp [h, thm211CounterZ, thm211CounterZ', PiLp.inner_apply, Fin.sum_univ_two]
    rw [h0]
    by_cases h1 : (1 : Fin 2) ∈ σ
    · have hw1 : ⟪weaveFamily σ thm211CounterZ thm211CounterZ' 1, x⟫_ℂ = x 1 := by
        simp [h1, thm211CounterZ, PiLp.inner_apply, Fin.sum_univ_two]
      rw [hw1]
      constructor <;> nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
    · have hw1 : ⟪weaveFamily σ thm211CounterZ thm211CounterZ' 1, x⟫_ℂ = x 0 + x 1 := by
        simp [h1, thm211CounterZ', PiLp.inner_apply, Fin.sum_univ_two]
      rw [hw1]
      have htri1 : ‖x 0 + x 1‖ ^ 2 ≤ 2 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
        have hn := norm_add_le (x 0) (x 1)
        nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖), norm_nonneg (x 0 + x 1)]
      have htri2 : ‖x 1‖ ^ 2 ≤ 2 * (‖x 0 + x 1‖ ^ 2 + ‖x 0‖ ^ 2) := by
        have hn : ‖x 1‖ ≤ ‖x 0 + x 1‖ + ‖x 0‖ := by
          simpa using norm_sub_le (x 0 + x 1) (x 0)
        nlinarith [sq_nonneg (‖x 0 + x 1‖ - ‖x 0‖), norm_nonneg (x 1)]
      change (1 / 3 : ℝ) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) ≤ ‖x 0‖ ^ 2 + ‖x 0 + x 1‖ ^ 2 ∧
        ‖x 0‖ ^ 2 + ‖x 0 + x 1‖ ^ 2 ≤ 3 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)
      constructor <;> linarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖, sq_nonneg ‖x 0 + x 1‖]
  · intro σ Z_σ K_σ _ hmem
    let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have he₁_in : e₁ ∈ K_σ := by
      change e₁ ∈ kreinOrthogonal kreinDiagFinTwoComplex (closedSpanOn ℂ thm211CounterZ σ)
      rw [mem_kreinOrthogonal_closedSpanOn_iff isFundamentalSymmetry_kreinDiagFinTwoComplex]
      intro i hi
      have hi0 : i = 0 := by simpa [σ] using hi
      subst hi0
      simp [e₁, thm211CounterZ, kreinInner_apply, PiLp.inner_apply]
    have hdiff_orth : thm211CounterZ' 1 - e₁ ∈ K_σᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u huK
      have hu0 : u 0 = 0 := by
        have horth := (mem_kreinOrthogonal_closedSpanOn_iff
          isFundamentalSymmetry_kreinDiagFinTwoComplex thm211CounterZ σ u).mp huK 0
          (by simp [σ])
        simpa [thm211CounterZ, kreinInner_apply, PiLp.inner_apply, Fin.sum_univ_two] using horth
      simp [e₁, thm211CounterZ', PiLp.inner_apply, Fin.sum_univ_two, hu0]
    have hproj :
        (K_σ.orthogonalProjectionOnto (thm211CounterZ' 1) : EuclideanSpace ℂ (Fin 2)) = e₁ := by
      have hdecomp : thm211CounterZ' 1 = e₁ + (thm211CounterZ' 1 - e₁) := (add_sub_cancel _ _).symm
      have h1 : K_σ.orthogonalProjectionOnto (thm211CounterZ' 1) = ⟨e₁, he₁_in⟩ := by
        rw [hdecomp, map_add, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hdiff_orth,
          add_zero]
        exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨e₁, he₁_in⟩
      exact congrArg Subtype.val h1
    rw [hproj] at hmem
    have hcl_eq : closedSpanOn ℂ thm211CounterZ' σᶜ = Submodule.span ℂ {thm211CounterZ' 1} := by
      have himg : thm211CounterZ' '' σᶜ = {thm211CounterZ' 1} := by
        ext y; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, σ]
        exact ⟨fun ⟨i, hi, hy⟩ ↦ by fin_cases i <;> simp_all,
          fun hy ↦ ⟨1, by simp, hy.symm⟩⟩
      simp only [closedSpanOn, himg]
      exact (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq
    rw [hcl_eq, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc0 : c * 1 = 0 := by
      simpa [e₁, thm211CounterZ'] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hc
    have hc1 : c * 1 = 1 := by
      simpa [e₁, thm211CounterZ'] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hc
    rw [mul_one] at hc0 hc1
    exact one_ne_zero (hc1.symm.trans hc0)

/-- **Theorem 2.11 (Literal `Z_σᗮ` counterexample to `P|_{Z_{σᶜ}}` projection claim)**:
for the same Krein weaving pair `thm211CounterZ`, `thm211CounterZ'` and `σ = {0}`,
the literal orthogonal projection `P = Z_σᗮ.orthogonalProjectionOnto` satisfies
`P (z' 1) ∉ Z_{σᶜ}` and `¬ (Z_σᗮ ≤ Z_{σᶜ})`. -/
theorem theorem_2_11_counterexample_orth_proj_restriction :
    AreKreinWeavingFrames kreinDiagFinTwoComplex thm211CounterZ thm211CounterZ' ∧
      let σ : Set (Fin 2) := {0}
      let Z_σ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := closedSpanOn ℂ thm211CounterZ σ
      have : Z_σᗮ.HasOrthogonalProjection :=
        @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ _ _ _ _ Z_σᗮ
          Z_σ.isClosed_orthogonal.completeSpace_coe
      (Z_σᗮ.orthogonalProjectionOnto (thm211CounterZ' 1) : EuclideanSpace ℂ (Fin 2)) ∉
          closedSpanOn ℂ thm211CounterZ' σᶜ ∧
        ¬ (Z_σᗮ ≤ closedSpanOn ℂ thm211CounterZ' σᶜ) := by
  refine ⟨theorem_2_11_counterexample_proj_restriction.1, ?_⟩
  intro σ Z_σ _
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he₁_orth : e₁ ∈ Z_σᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    have hcl_eq : Z_σ = Submodule.span ℂ {thm211CounterZ 0} := by
      have himg : thm211CounterZ '' σ = {thm211CounterZ 0} := by
        ext v; simp [σ]
      simp only [Z_σ, closedSpanOn, himg]
      exact (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq
    rw [hcl_eq, Submodule.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    simp [e₁, thm211CounterZ, PiLp.inner_apply, Fin.sum_univ_two]
  have hdiff_orth : thm211CounterZ' 1 - e₁ ∈ Z_σᗮᗮ := by
    rw [Submodule.orthogonal_orthogonal]
    have he0_mem : thm211CounterZ 0 ∈ Z_σ := mem_closedSpanOn_of_mem (by simp [σ])
    have heq : thm211CounterZ' 1 - e₁ = thm211CounterZ 0 := by
      ext i; fin_cases i <;> simp [e₁, thm211CounterZ, thm211CounterZ']
    rwa [heq]
  have hproj :
      (Z_σᗮ.orthogonalProjectionOnto (thm211CounterZ' 1) : EuclideanSpace ℂ (Fin 2)) = e₁ := by
    have hdecomp : thm211CounterZ' 1 = e₁ + (thm211CounterZ' 1 - e₁) := (add_sub_cancel _ _).symm
    have h1 : Z_σᗮ.orthogonalProjectionOnto (thm211CounterZ' 1) = ⟨e₁, he₁_orth⟩ := by
      rw [hdecomp, map_add, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hdiff_orth,
        add_zero]
      exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨e₁, he₁_orth⟩
    exact congrArg Subtype.val h1
  have he₁_notMem : e₁ ∉ closedSpanOn ℂ thm211CounterZ' σᶜ := by
    intro hmem
    have hcl_eq : closedSpanOn ℂ thm211CounterZ' σᶜ = Submodule.span ℂ {thm211CounterZ' 1} := by
      have himg : thm211CounterZ' '' σᶜ = {thm211CounterZ' 1} := by
        ext y; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, σ]
        exact ⟨fun ⟨i, hi, hy⟩ ↦ by fin_cases i <;> simp_all,
          fun hy ↦ ⟨1, by simp, hy.symm⟩⟩
      simp only [closedSpanOn, himg]
      exact (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq
    rw [hcl_eq, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc0 : c * 1 = 0 := by
      simpa [e₁, thm211CounterZ'] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hc
    have hc1 : c * 1 = 1 := by
      simpa [e₁, thm211CounterZ'] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hc
    rw [mul_one] at hc0 hc1
    exact one_ne_zero (hc1.symm.trans hc0)
  refine ⟨?_, fun hle ↦ he₁_notMem (hle he₁_orth)⟩
  rwa [hproj]

/-- Complex `ℓ²(ℕ, ℂ)` space for the infinite-dimensional Theorem 2.11 counterexamples. -/
abbrev EllTwoComplex211 := lp (fun _ : ℕ ↦ ℂ) 2

/-- Alternating-sign fundamental symmetry `diag(-1, 1, -1, ...)` on `EllTwoComplex211`. -/
def thm211InfJ : EllTwoComplex211 →L[ℂ] EllTwoComplex211 :=
  have hmem : ∀ x : EllTwoComplex211,
      Memℓp (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * (x : ℕ → ℂ) n) 2 := fun x ↦ by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    refine memℓp_gen ?_; rw [h2]; simp_rw [Real.rpow_two, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul]
    simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
  let f : EllTwoComplex211 →ₗ[ℂ] EllTwoComplex211 :=
    { toFun := fun x ↦ ⟨fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * (x : ℕ → ℂ) n, hmem x⟩
      map_add' := fun x y ↦ by
        ext n
        change (-1 : ℂ) ^ (n + 1) * ((x : ℕ → ℂ) n + (y : ℕ → ℂ) n) =
          (-1 : ℂ) ^ (n + 1) * (x : ℕ → ℂ) n + (-1 : ℂ) ^ (n + 1) * (y : ℕ → ℂ) n
        ring
      map_smul' := fun c x ↦ by
        ext n
        change (-1 : ℂ) ^ (n + 1) * (c * (x : ℕ → ℂ) n) =
          c * ((-1 : ℂ) ^ (n + 1) * (x : ℕ → ℂ) n)
        ring }
  f.mkContinuous 1 fun x ↦ by
    rw [one_mul]; refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg x) ?_
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    rw [h2]; simp_rw [Real.rpow_two]
    have htsum : (∑' n : ℕ, ‖(x : ℕ → ℂ) n‖ ^ 2) = ‖x‖ ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
      rw [h2] at hn; simpa [Real.rpow_two] using hn.symm
    rw [← htsum]
    refine le_of_eq (tsum_congr fun n ↦ ?_)
    change ‖(-1 : ℂ) ^ (n + 1) * (x : ℕ → ℂ) n‖ ^ 2 = ‖(x : ℕ → ℂ) n‖ ^ 2
    simp

private lemma isFundamentalSymmetry_thm211InfJ : IsFundamentalSymmetry thm211InfJ := by
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    change (y : ℕ → ℂ) n * starRingEnd ℂ ((-1 : ℂ) ^ (n + 1) * (x : ℕ → ℂ) n) =
      ((-1 : ℂ) ^ (n + 1) * (y : ℕ → ℂ) n) * starRingEnd ℂ ((x : ℕ → ℂ) n)
    simp only [map_mul, map_pow, map_neg, map_one]; ring
  · ext x n
    change (-1 : ℂ) ^ (n + 1) * ((-1 : ℂ) ^ (n + 1) * (x : ℕ → ℂ) n) = (x : ℕ → ℂ) n
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num

/-- First frame `z` for the infinite-dimensional Theorem 2.11 counterexample: `z_{2k} = e_k` and
`z_{2k+1} = (k + 1)⁻¹ e_k`. -/
def thm211InfZ (n : ℕ) : EllTwoComplex211 :=
  if Even n then lp.single 2 (n / 2) 1
  else ((((n / 2 : ℕ) : ℝ) + 1)⁻¹ : ℂ) • lp.single 2 (n / 2) 1

/-- Second frame `z'` for the infinite-dimensional Theorem 2.11 counterexample: `z'_{2k} = 0` and
`z'_{2k+1} = e_k`. -/
def thm211InfZ' (n : ℕ) : EllTwoComplex211 :=
  if Even n then 0 else lp.single 2 (n / 2) 1

private lemma thm211InfZ_even (k : ℕ) : thm211InfZ (2 * k) = lp.single 2 k 1 := by
  simp [thm211InfZ]

private lemma thm211InfZ_odd (k : ℕ) :
    thm211InfZ (2 * k + 1) = ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) • lp.single 2 k 1 := by
  have hodd : ¬ Even (2 * k + 1) := by simp
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [thm211InfZ, hodd, hdiv]

private lemma thm211InfZ'_even (k : ℕ) : thm211InfZ' (2 * k) = 0 := by
  simp [thm211InfZ']

private lemma thm211InfZ'_odd (k : ℕ) : thm211InfZ' (2 * k + 1) = lp.single 2 k 1 := by
  have hodd : ¬ Even (2 * k + 1) := by simp
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [thm211InfZ', hodd, hdiv]

private lemma lp_single_inner_211 (k : ℕ) (x : EllTwoComplex211) :
    ⟪lp.single 2 k (1 : ℂ), x⟫_ℂ = (x : ℕ → ℂ) k := by
  rw [lp.inner_single_left]; simp

private lemma lp_tsum_norm_sq_211 (x : EllTwoComplex211) :
    Summable (fun k : ℕ ↦ ‖(x : ℕ → ℂ) k‖ ^ 2) ∧ (∑' k : ℕ, ‖(x : ℕ → ℂ) k‖ ^ 2) = ‖x‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum : Summable (fun k : ℕ ↦ ‖(x : ℕ → ℂ) k‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
  have htsum := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
  rw [h2] at htsum
  exact ⟨hsum, by simpa [Real.rpow_two] using htsum.symm⟩

private lemma summable_even_odd_211 {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hp : Summable (fun k : ℕ ↦ f (2 * k) + f (2 * k + 1))) :
    Summable f ∧ (∑' n : ℕ, f n) = ∑' k : ℕ, (f (2 * k) + f (2 * k + 1)) := by
  have he : Summable (fun k ↦ f (2 * k)) :=
    Summable.of_nonneg_of_le (fun k ↦ hf (2 * k)) (fun k ↦ le_add_of_nonneg_right (hf _)) hp
  have ho : Summable (fun k ↦ f (2 * k + 1)) :=
    Summable.of_nonneg_of_le (fun k ↦ hf (2 * k + 1)) (fun k ↦ le_add_of_nonneg_left (hf _)) hp
  have hs := Summable.even_add_odd he ho
  exact ⟨hs, (tsum_even_add_odd he ho).symm.trans (he.tsum_add ho).symm⟩

/-- **Theorem 2.11 (Counterexample to the converse `(2) ⇒ (1)` in infinite dimensions)**:
on `(ℓ²(ℕ, ℂ), thm211InfJ)`, `thm211InfZ` and `thm211InfZ'` are Krein frames satisfying every
condition of Theorem 2.11(2) for every `σ : Set ℕ`—including `Z_σᗮ ≤ Z_{σᶜ}` (so `P|_{Z_{σᶜ}}`
is the orthogonal projection onto `Z_σᗮ`) and `{P z'_n | n ∈ σᶜ}` being a `(1, 1)`-frame for
`Z_σᗮ`—yet `thm211InfZ` and `thm211InfZ'` fail to be Krein weaving frames. -/
theorem theorem_2_11_counterexample_converse :
    IsKreinFrame thm211InfJ thm211InfZ 1 2 ∧
      IsKreinFrame thm211InfJ thm211InfZ' 1 1 ∧
      (∀ σ : Set ℕ,
        let Z_σ : Submodule ℂ EllTwoComplex211 := closedSpanOn ℂ thm211InfZ σ
        have : Z_σᗮ.HasOrthogonalProjection :=
          @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ _ _ _ _ Z_σᗮ
            Z_σ.isClosed_orthogonal.completeSpace_coe
        Z_σᗮ ≤ closedSpanOn ℂ thm211InfZ' σᶜ ∧
          IsHilbertFrame ℂ (fun i : ↑σᶜ ↦ Z_σᗮ.orthogonalProjectionOnto (thm211InfZ' i)) 1 1) ∧
      ¬ AreKreinWeavingFrames thm211InfJ thm211InfZ thm211InfZ' := by
  have hz_frame : IsKreinFrame thm211InfJ thm211InfZ 1 2 := by
    rw [isFundamentalSymmetry_thm211InfJ.isKreinFrame_iff_isHilbertFrame, isHilbertFrame_iff]
    refine ⟨zero_lt_one, by norm_num, fun x ↦ ?_⟩
    obtain ⟨hx_sum, hx_tsum⟩ := lp_tsum_norm_sq_211 x
    let g : ℕ → ℝ := fun n ↦ ‖⟪thm211InfZ n, x⟫_ℂ‖ ^ 2
    have hpair : ∀ k : ℕ,
        ‖(x : ℕ → ℂ) k‖ ^ 2 ≤ g (2 * k) + g (2 * k + 1) ∧
          g (2 * k) + g (2 * k + 1) ≤ 2 * ‖(x : ℕ → ℂ) k‖ ^ 2 := fun k ↦ by
      have he : g (2 * k) = ‖(x : ℕ → ℂ) k‖ ^ 2 := by
        dsimp [g]; rw [thm211InfZ_even, lp_single_inner_211]
      have ho : g (2 * k + 1) = ((k : ℝ) + 1)⁻¹ ^ 2 * ‖(x : ℕ → ℂ) k‖ ^ 2 := by
        dsimp [g]; rw [thm211InfZ_odd, inner_smul_left, lp_single_inner_211]
        rw [norm_mul, Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), mul_pow]
      have hinv : ((k : ℝ) + 1)⁻¹ ^ 2 ≤ 1 := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
        have hinv1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
        nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
      rw [he, ho]
      exact ⟨by nlinarith [sq_nonneg ((k : ℝ) + 1)⁻¹, sq_nonneg ‖(x : ℕ → ℂ) k‖],
        by nlinarith [sq_nonneg ‖(x : ℕ → ℂ) k‖]⟩
    have hpair_sum : Summable (fun k : ℕ ↦ g (2 * k) + g (2 * k + 1)) :=
      Summable.of_nonneg_of_le (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
        (fun k ↦ (hpair k).2) (by simpa only [smul_eq_mul] using hx_sum.const_smul (2 : ℝ))
    obtain ⟨hg_sum, hg_tsum⟩ := summable_even_odd_211 (f := g) (fun _ ↦ sq_nonneg _) hpair_sum
    refine ⟨hg_sum, ?_, ?_⟩
    · rw [hg_tsum, one_mul, ← hx_tsum]
      exact Summable.tsum_le_tsum (fun k ↦ (hpair k).1) hx_sum hpair_sum
    · rw [hg_tsum, ← hx_tsum, ← tsum_mul_left]
      exact Summable.tsum_le_tsum (fun k ↦ (hpair k).2) hpair_sum
        (by simpa only [smul_eq_mul] using hx_sum.const_smul (2 : ℝ))
  have hz'_frame : IsKreinFrame thm211InfJ thm211InfZ' 1 1 := by
    rw [isFundamentalSymmetry_thm211InfJ.isKreinFrame_iff_isHilbertFrame, isHilbertFrame_iff]
    refine ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩
    obtain ⟨hx_sum, hx_tsum⟩ := lp_tsum_norm_sq_211 x
    let g : ℕ → ℝ := fun n ↦ ‖⟪thm211InfZ' n, x⟫_ℂ‖ ^ 2
    have hpair : ∀ k : ℕ, g (2 * k) + g (2 * k + 1) = ‖(x : ℕ → ℂ) k‖ ^ 2 := fun k ↦ by
      dsimp [g]
      rw [thm211InfZ'_even, thm211InfZ'_odd, inner_zero_left, norm_zero, zero_pow two_ne_zero,
        zero_add, lp_single_inner_211]
    have hpair_eq : (fun k : ℕ ↦ g (2 * k) + g (2 * k + 1)) = fun k ↦ ‖(x : ℕ → ℂ) k‖ ^ 2 :=
      funext hpair
    have hpair_sum : Summable (fun k : ℕ ↦ g (2 * k) + g (2 * k + 1)) := by
      rw [hpair_eq]; exact hx_sum
    obtain ⟨hg_sum, hg_tsum⟩ := summable_even_odd_211 (f := g) (fun _ ↦ sq_nonneg _) hpair_sum
    refine ⟨hg_sum, ?_, ?_⟩
    · rw [hg_tsum, hpair_eq, one_mul, hx_tsum]
    · rw [hg_tsum, hpair_eq, one_mul, hx_tsum]
  have hcond2 : ∀ σ : Set ℕ,
      let Z_σ : Submodule ℂ EllTwoComplex211 := closedSpanOn ℂ thm211InfZ σ
      have : Z_σᗮ.HasOrthogonalProjection :=
        @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ _ _ _ _ Z_σᗮ
          Z_σ.isClosed_orthogonal.completeSpace_coe
      Z_σᗮ ≤ closedSpanOn ℂ thm211InfZ' σᶜ ∧
        IsHilbertFrame ℂ (fun i : ↑σᶜ ↦ Z_σᗮ.orthogonalProjectionOnto (thm211InfZ' i)) 1 1 := by
    intro σ Z_σ _
    classical
    have hy_zero : ∀ y ∈ Z_σᗮ, ∀ k : ℕ, (2 * k ∈ σ ∨ 2 * k + 1 ∈ σ) → (y : ℕ → ℂ) k = 0 := by
      intro y hy k hk
      have hsingle : lp.single 2 k (1 : ℂ) ∈ Z_σ := by
        rcases hk with h2k | h2k1
        · rw [← thm211InfZ_even k]; exact mem_closedSpanOn_of_mem h2k
        · have hmem : thm211InfZ (2 * k + 1) ∈ Z_σ := mem_closedSpanOn_of_mem h2k1
          have heq : (((k : ℝ) + 1 : ℝ) : ℂ) • thm211InfZ (2 * k + 1) = lp.single 2 k 1 := by
            rw [thm211InfZ_odd, smul_smul]
            rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one,
              one_smul]
          rw [← heq]
          exact Z_σ.smul_mem _ hmem
      rw [← lp_single_inner_211 k y]
      exact (Submodule.mem_orthogonal Z_σ y).mp hy _ hsingle
    refine ⟨?_, ?_⟩
    · intro y hy
      have hZc_cl : IsClosed (closedSpanOn ℂ thm211InfZ' σᶜ : Set EllTwoComplex211) :=
        isClosed_closedSpanOn thm211InfZ' σᶜ
      have : (closedSpanOn ℂ thm211InfZ' σᶜ).HasOrthogonalProjection :=
        @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ _ _ _ _ _ hZc_cl.completeSpace_coe
      rw [← Submodule.orthogonal_orthogonal (closedSpanOn ℂ thm211InfZ' σᶜ)]
      rw [Submodule.mem_orthogonal]
      intro x hx
      rw [lp.inner_eq_tsum]
      have hterm0 : ∀ k : ℕ, ⟪(x : ℕ → ℂ) k, (y : ℕ → ℂ) k⟫_ℂ = 0 := fun k ↦ by
        by_cases hk : 2 * k ∈ σ ∨ 2 * k + 1 ∈ σ
        · rw [hy_zero y hy k hk, inner_zero_right]
        · push Not at hk
          have hmem' : lp.single 2 k (1 : ℂ) ∈ closedSpanOn ℂ thm211InfZ' σᶜ := by
            rw [← thm211InfZ'_odd k]; exact mem_closedSpanOn_of_mem hk.2
          have hx0 : (x : ℕ → ℂ) k = 0 := by
            rw [← lp_single_inner_211 k x]
            exact (Submodule.mem_orthogonal _ x).mp hx _ hmem'
          rw [hx0, inner_zero_left]
      simp_rw [hterm0, tsum_zero]
    · rw [isHilbertFrame_iff]
      refine ⟨zero_lt_one, le_rfl, fun y ↦ ?_⟩
      obtain ⟨hy_sum, hy_tsum⟩ := lp_tsum_norm_sq_211 (y : EllTwoComplex211)
      let f : ℕ → ℝ := fun n ↦
        if n ∈ σᶜ then ‖⟪Z_σᗮ.orthogonalProjectionOnto (thm211InfZ' n), y⟫_ℂ‖ ^ 2 else 0
      have hpair : ∀ k : ℕ, f (2 * k) + f (2 * k + 1) = ‖((y : EllTwoComplex211) : ℕ → ℂ) k‖ ^ 2 :=
        fun k ↦ by
          have he : f (2 * k) = 0 := by
            dsimp only [f]; split_ifs with hc
            · rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, thm211InfZ'_even,
                inner_zero_left, norm_zero, zero_pow two_ne_zero]
            · rfl
          have ho : f (2 * k + 1) = ‖((y : EllTwoComplex211) : ℕ → ℂ) k‖ ^ 2 := by
            dsimp only [f]; split_ifs with hc
            · rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, thm211InfZ'_odd,
                lp_single_inner_211]
            · have hk_in : 2 * k + 1 ∈ σ := by simpa using hc
              rw [hy_zero (y : EllTwoComplex211) y.2 k (Or.inr hk_in), norm_zero,
                zero_pow two_ne_zero]
          rw [he, ho, zero_add]
      have hpair_eq : (fun k : ℕ ↦ f (2 * k) + f (2 * k + 1)) =
          fun k ↦ ‖((y : EllTwoComplex211) : ℕ → ℂ) k‖ ^ 2 := funext hpair
      have hpair_sum : Summable (fun k : ℕ ↦ f (2 * k) + f (2 * k + 1)) := by
        rw [hpair_eq]; exact hy_sum
      obtain ⟨hf_sum, hf_tsum⟩ := summable_even_odd_211 (f := f) (fun n ↦ by
        dsimp only [f]; split_ifs <;> [exact sq_nonneg _; exact le_rfl]) hpair_sum
      have hsub_eq :
          (fun i : ↑σᶜ ↦ ‖⟪Z_σᗮ.orthogonalProjectionOnto (thm211InfZ' i), y⟫_ℂ‖ ^ 2) =
            fun i : ↑σᶜ ↦ f i := by
        ext i; dsimp only [f]; simp [i.2]
      have hsub_sum : Summable
          (fun i : ↑σᶜ ↦ ‖⟪Z_σᗮ.orthogonalProjectionOnto (thm211InfZ' i), y⟫_ℂ‖ ^ 2) := by
        rw [hsub_eq]; exact summable_subtype_of_summable hf_sum σᶜ
      have hsub_tsum :
          (∑' i : ↑σᶜ, ‖⟪Z_σᗮ.orthogonalProjectionOnto (thm211InfZ' i), y⟫_ℂ‖ ^ 2) =
            ‖y‖ ^ 2 := by
        rw [hsub_eq, tsum_subtype_eq_of_eq_zero σᶜ (fun n hn ↦ by dsimp only [f]; simp [hn]),
          hf_tsum, hpair_eq]
        exact hy_tsum
      exact ⟨hsub_sum, by rw [hsub_tsum, one_mul], by rw [hsub_tsum, one_mul]⟩
  refine ⟨hz_frame, hz'_frame, hcond2, ?_⟩
  intro hw
  rw [isFundamentalSymmetry_thm211InfJ.areKreinWeavingFrames_iff_areHilbertWeavingFrames,
    areHilbertWeavingFrames_iff] at hw
  obtain ⟨α, β, hα, _, hσ⟩ := hw
  let σ : Set ℕ := {n : ℕ | Odd n}
  have hframe := (isHilbertFrame_iff.mp (hσ σ)).2.2
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hα
  let x : EllTwoComplex211 := lp.single 2 k (1 : ℂ)
  have hx_norm : ‖x‖ = 1 := by
    simp [x, lp.norm_single]
  have hlow := (hframe x).2.1
  have htsum_x :
      (∑' n : ℕ, ‖⟪weaveFamily σ thm211InfZ thm211InfZ' n, x⟫_ℂ‖ ^ 2) =
        ((k : ℝ) + 1)⁻¹ ^ 2 := by
    let g : ℕ → ℝ := fun n ↦ ‖⟪weaveFamily σ thm211InfZ thm211InfZ' n, x⟫_ℂ‖ ^ 2
    have hsingle : ∀ n : ℕ, n ≠ 2 * k + 1 → g n = 0 := fun n hn ↦ by
      dsimp [g]
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hne : n ∉ σ := by
          simp only [σ, Set.mem_ofPred_eq, Nat.not_odd_iff_even]; exact ⟨m, hm⟩
        rw [weaveFamily_apply_of_notMem _ _ hne, hm, ← two_mul, thm211InfZ'_even,
          inner_zero_left, norm_zero, zero_pow two_ne_zero]
      · have hin : n ∈ σ := ⟨m, hm⟩
        have hm_ne : m ≠ k := fun hmk ↦ hn (by omega)
        rw [weaveFamily_apply_of_mem _ _ hin, hm, thm211InfZ_odd, inner_smul_left,
          lp.inner_single_left]
        simp [x, hm_ne]
    rw [tsum_eq_single (2 * k + 1) hsingle]
    dsimp [g]
    have hin : 2 * k + 1 ∈ σ := ⟨k, rfl⟩
    rw [weaveFamily_apply_of_mem _ _ hin, thm211InfZ_odd, inner_smul_left, lp_single_inner_211]
    simp only [x, lp.single_apply, Pi.single_eq_same, mul_one, Complex.conj_ofReal,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹)]
  rw [htsum_x, hx_norm, one_pow, mul_one] at hlow
  have hlt1 : ((k : ℝ) + 1)⁻¹ ^ 2 ≤ ((k : ℝ) + 1)⁻¹ := by
    have h1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  linarith [show (1 : ℝ) / ((k : ℝ) + 1) = ((k : ℝ) + 1)⁻¹ from one_div _]

/-- **Theorem 2.11 (Non-necessity of `hZ` in `theorem_2_11_converse`)**:
`thm211InfZ` weaves with itself as Krein weaving frames, yet fails the uniform subspace frame
bound hypothesis `hZ` of `theorem_2_11_converse` (already failing to be a Hilbert frame on
`Z_σ` at `σ = {n : ℕ | Odd n}`). -/
theorem theorem_2_11_hZ_not_necessary :
    AreKreinWeavingFrames thm211InfJ thm211InfZ thm211InfZ ∧
      ¬ (∃ α₁ β₁ : ℝ, ∀ σ : Set ℕ,
        IsHilbertFrame ℂ
          (fun i : ↑σ ↦ (⟨thm211InfZ i, mem_closedSpanOn_of_mem i.2⟩ : closedSpanOn ℂ thm211InfZ σ))
          α₁ β₁) := by
  refine ⟨theorem_2_11_counterexample_converse.1.areKreinWeavingFrames_self, ?_⟩
  rintro ⟨α₁, β₁, hZ⟩
  let σ : Set ℕ := {n : ℕ | Odd n}
  obtain ⟨hα₁, _, hframe⟩ := isHilbertFrame_iff.mp (hZ σ)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hα₁
  have hmem_k : lp.single 2 k (1 : ℂ) ∈ closedSpanOn ℂ thm211InfZ σ := by
    have h2k1 : 2 * k + 1 ∈ σ := ⟨k, rfl⟩
    have heq : (((k : ℝ) + 1 : ℝ) : ℂ) • thm211InfZ (2 * k + 1) = lp.single 2 k 1 := by
      rw [thm211InfZ_odd, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity),
        Complex.ofReal_one, one_smul]
    rw [← heq]
    exact (closedSpanOn ℂ thm211InfZ σ).smul_mem _ (mem_closedSpanOn_of_mem h2k1)
  let x : closedSpanOn ℂ thm211InfZ σ := ⟨lp.single 2 k (1 : ℂ), hmem_k⟩
  have hx_norm : ‖x‖ = 1 := by
    change ‖(lp.single 2 k (1 : ℂ) : EllTwoComplex211)‖ = 1
    simp [lp.norm_single]
  have hlow := (hframe x).2.1
  have htsum_x :
      (∑' i : ↑σ,
        ‖⟪(⟨thm211InfZ i, mem_closedSpanOn_of_mem i.2⟩ : closedSpanOn ℂ thm211InfZ σ), x⟫_ℂ‖ ^ 2) =
        ((k : ℝ) + 1)⁻¹ ^ 2 := by
    let idx : ↑σ := ⟨2 * k + 1, ⟨k, rfl⟩⟩
    have hsingle : ∀ i : ↑σ, i ≠ idx →
        ‖⟪(⟨thm211InfZ i, mem_closedSpanOn_of_mem i.2⟩ : closedSpanOn ℂ thm211InfZ σ), x⟫_ℂ‖ ^ 2 =
          0 := fun i hi ↦ by
      obtain ⟨m, hm⟩ := i.2
      have hm_ne : m ≠ k := fun hmk ↦ hi (Subtype.ext (by change (i : ℕ) = 2 * k + 1; omega))
      change ‖⟪thm211InfZ i.1, lp.single 2 k (1 : ℂ)⟫_ℂ‖ ^ 2 = 0
      rw [hm, thm211InfZ_odd, inner_smul_left, lp_single_inner_211]
      simp [hm_ne]
    rw [tsum_eq_single idx hsingle]
    change ‖⟪thm211InfZ (2 * k + 1), lp.single 2 k (1 : ℂ)⟫_ℂ‖ ^ 2 = ((k : ℝ) + 1)⁻¹ ^ 2
    rw [thm211InfZ_odd, inner_smul_left, lp_single_inner_211]
    simp only [lp.single_apply, Pi.single_eq_same, mul_one, Complex.conj_ofReal,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹)]
  rw [htsum_x, hx_norm, one_pow, mul_one] at hlow
  have hlt1 : ((k : ℝ) + 1)⁻¹ ^ 2 ≤ ((k : ℝ) + 1)⁻¹ := by
    have h1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  linarith [show (1 : ℝ) / ((k : ℝ) + 1) = ((k : ℝ) + 1)⁻¹ from one_div _]
end Theorem211
end Papers.arxiv_2502_20716

