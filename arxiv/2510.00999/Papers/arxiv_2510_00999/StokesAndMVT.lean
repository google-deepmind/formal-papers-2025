module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel Fadel, Henrique N. Sá Earp, Tomás S. R. Silva, "The exterior derivative and the mean value
equality in \mathbb{R}^n", arXiv:2510.00999v3 (dated 2026-03-24), https://arxiv.org/abs/2510.00999.
Original paper copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_00999.TrisectionAndFlux
public import Papers.arxiv_2510_00999.FluxCompatibility

import Papers.arxiv_2510_00999.NullDiscontinuities

/-!
# Mean Value Equality, Divergence Theorem, Stokes' Theorem without $C^1$, and Green's Theorem

This module formalizes the Mean Value Theorem in equality form for differential forms, the
divergence theorem and generalized Stokes' theorem for the flux exterior derivative $\mathrm{D}$,
the nilpotency identity $\mathrm{D}^2 = 0$, Stokes' theorem for $\mathrm{d}$ without $C^1$
regularity on singular blocks and chains, and Green's theorem without $C^1$ regularity on rotated
and translated rectangles in $\mathbb{R}^2$.

## Main declarations

- `hasFluxExtDerivAt_mean_value_theorem_forms`, `mean_value_theorem_forms`,
  `mean_value_theorem_forms_continuous`: Mean Value Theorem for differential forms
  (Theorem 1 and Theorem 5).
- `divergence_theorem_flux_of_hasFluxExtDerivAt`, `divergence_theorem_flux`: divergence theorem
  for $\mathrm{D}$ on $(k + 1)$-boxes.
- `stokes_flux`, `fluxExtDeriv_fluxExtDeriv`: Stokes' theorem for $\mathrm{D}$ and $\mathrm{D}^2
  = 0$.
- `stokes_without_c1_block`, `stokes_without_c1_chain`: Stokes' theorem without $C^1$ regularity
  (Theorem 2).
- `planarRigidMotion`, `rectangleBlock`, `planarOneForm`, `planarTwoForm`,
  `singularBlockIntegral_rectangleBlock_planarTwoForm`, `greens_theorem_rectangle`,
  `greens_theorem_box`: Green's theorem without $C^1$ on rectangles.
- `discontinuous_oneForm_mvt_stokes_witness`: discontinuous flux-continuous derivable $1$-form on
  $[-1, 1]^2$ jointly inhabiting `mean_value_theorem_forms`, `divergence_theorem_flux`, and
  `stokes_flux` with strictly positive boundary flux.

## Source correspondence

- `sections/introduction.tex`:
  - Theorem 1 (`sections/introduction.tex:61–71`): `mean_value_theorem_forms_continuous`.
  - Theorem 2 (`sections/introduction.tex:75–81`): `stokes_without_c1_block`,
    `stokes_without_c1_chain`.
- `sections/exterior-derivative.tex`:
  - Theorem 5 (`sections/exterior-derivative.tex:232–242`):
    `hasFluxExtDerivAt_mean_value_theorem_forms`, `mean_value_theorem_forms`.
  - Proposition 12 (`sections/exterior-derivative.tex:277–285`):
    `divergence_theorem_flux_of_hasFluxExtDerivAt`, `divergence_theorem_flux`.
  - Theorem 6 (`sections/exterior-derivative.tex:316–325`): `stokes_flux`.
  - Theorem 7 (`sections/exterior-derivative.tex:348–354`): `fluxExtDeriv_fluxExtDeriv`.
- `sections/applications.tex`:
  - Theorem 2 (`sections/applications.tex:9–13`): `stokes_without_c1_block`,
    `stokes_without_c1_chain`.
  - Theorem 9 (`sections/applications.tex:17–20`): `planarRigidMotion`, `rectangleBlock`,
    `planarOneForm`, `planarTwoForm`, `greens_theorem_rectangle`, `greens_theorem_box`.

## Formalization Notes

In `sections/exterior-derivative.tex`, Theorem 6 (line 318) writes "$c : B \subset \mathbb{R}^k
\to U$ a $k$-singular block of class $C^1$" for a $k$-form $\omega$; as its proof (lines 327–330)
pulls back $\omega$ along $c$ and applies Proposition 12
(`sections/exterior-derivative.tex:277–285`), the block dimension must be $k + 1$ (matching
Theorem 2). `stokes_flux` formalizes the intended $(k + 1)$-singular block statement
`c : SingularBlock U (k + 1)` for a `k`-form `ω`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Finset
open scoped NNReal ENNReal Topology BoxIntegral

namespace Papers.arxiv_2510_00999

/-! ### Mean Value Theorem for Differential Forms -/

section MeanValueTheorem

private lemma boxIooEuc_mono {k : ℕ} {B₁ B₂ : BoxIntegral.Box (Fin k)} (h : B₁ ≤ B₂) :
    boxIooEuc B₁ ⊆ boxIooEuc B₂ := fun _ hx ↦ by
  have hb := BoxIntegral.Box.le_iff_bounds.mp h; rw [mem_boxIooEuc] at hx ⊢
  exact fun i ↦ ⟨(hb.1 i).trans_lt (hx i).1, (hx i).2.trans_le (hb.2 i)⟩

private lemma boxMaxSide_of_scale {k : ℕ} {B J : BoxIntegral.Box (Fin (k + 1))} {c : ℝ}
    (hc : 0 < c) (hside : ∀ i, J.upper i - J.lower i = (B.upper i - B.lower i) / c) :
    boxMaxSide J = boxMaxSide B / c :=
  le_antisymm
    (by rw [boxMaxSide_def J]; exact Finset.sup'_le _ _ fun i _ ↦
      (hside i).le.trans (div_le_div_of_nonneg_right (sub_le_boxMaxSide B i) hc.le))
    (by rw [div_le_iff₀ hc, boxMaxSide_def B]; exact Finset.sup'_le _ _ fun i _ ↦
      (div_le_iff₀ hc).mp (hside i ▸ sub_le_boxMaxSide J i))

private lemma boxMinSide_of_scale {k : ℕ} {B J : BoxIntegral.Box (Fin (k + 1))} {c : ℝ}
    (hc : 0 < c) (hside : ∀ i, J.upper i - J.lower i = (B.upper i - B.lower i) / c) :
    boxMinSide J = boxMinSide B / c :=
  le_antisymm
    (by rw [le_div_iff₀ hc, boxMinSide_def B]; exact Finset.le_inf' _ _ fun i _ ↦
      (le_div_iff₀ hc).mp (hside i ▸ boxMinSide_le_sub J i))
    (by rw [boxMinSide_def J]; exact Finset.le_inf' _ _ fun i _ ↦
      (div_le_div_of_nonneg_right (boxMinSide_le_sub B i) hc.le).trans_eq (hside i).symm)

/-- **Mean Value Theorem for differential forms (`HasFluxExtDerivAt` form)**: if `ω` is
flux-continuous on `B` and has flux exterior derivative `L x` on `boxIooEuc B`, then there exists
`ξ ∈ boxIooEuc B` with `L ξ (e₁, ..., e_{k+1}) = (boxVolume B)⁻¹ * boundaryBlockIntegral B ω`. -/
theorem hasFluxExtDerivAt_mean_value_theorem_forms {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    {ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    {L : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hω : IsFluxContinuousOn B ω)
    (hL : ∀ x ∈ boxIooEuc B, HasFluxExtDerivAt (boxIooEuc B) ω (L x) x) :
    ∃ ξ ∈ boxIooEuc B, L ξ (EuclideanSpace.basisFun (Fin (k + 1)) ℝ) =
      (boxVolume B)⁻¹ * boundaryBlockIntegral B ω := by
  classical
  let SubBox := { J : BoxIntegral.Box (Fin (k + 1)) // J ≤ B }
  let step : SubBox → SubBox := fun s ↦
    let hex := trisection_lemma_flux s.1 (hω.mono s.2)
    ⟨hex.choose, (boxIccEuc_le_iff.mp
      (hex.choose_spec.1.trans (boxIooEuc_subset_boxIccEuc s.1))).trans s.2⟩
  let seq : ℕ → SubBox := Nat.rec ⟨B, le_rfl⟩ (fun _ s ↦ step s)
  have hstep (m : ℕ) := (trisection_lemma_flux (seq m).1 (hω.mono (seq m).2)).choose_spec
  have hside (m : ℕ) (i : Fin (k + 1)) :
      (seq m).1.upper i - (seq m).1.lower i = (B.upper i - B.lower i) / (3 : ℝ) ^ m := by
    induction m with | zero => simp [seq] | succ m ih => rw [(hstep m).2.1 i, ih, div_div, pow_succ]
  have hflux (m : ℕ) : (boxVolume (seq m).1)⁻¹ * boundaryBlockIntegral (seq m).1 ω =
      (boxVolume B)⁻¹ * boundaryBlockIntegral B ω := by
    induction m with | zero => rfl | succ m ih => rw [(hstep m).2.2, ih]
  have hnested (m : ℕ) : boxIccEuc (seq (m + 2)).1 ⊆ boxIccEuc (seq (m + 1)).1 :=
    (hstep (m + 1)).1.trans (boxIooEuc_subset_boxIccEuc (seq (m + 1)).1)
  have hanti : Antitone (fun m ↦ boxIccEuc (seq (m + 1)).1) := antitone_nat_of_succ_le hnested
  have hsub_ioo (m : ℕ) : boxIccEuc (seq (m + 1)).1 ⊆ boxIooEuc B :=
    (hanti (Nat.zero_le m)).trans (hstep 0).1
  obtain ⟨ξ, hξ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun m ↦ boxIccEuc (seq (m + 1)).1) hnested (fun m ↦ nonempty_boxIccEuc (seq (m + 1)).1)
    (isCompact_boxIccEuc (seq 1).1) (fun m ↦ isClosed_boxIccEuc (seq (m + 1)).1)
  have hξ_mem (m : ℕ) : ξ ∈ boxIccEuc (seq (m + 1)).1 := mem_iInter.mp hξ m
  have hξ_ioo : ξ ∈ boxIooEuc B := hsub_ioo 0 (hξ_mem 0)
  refine ⟨ξ, hξ_ioo, eq_of_forall_dist_le fun ε hε ↦ ?_⟩
  let K : ℝ := boxMaxSide B / boxMinSide B + 1
  have hK : 1 < K := by linarith [div_pos (boxMaxSide_pos B) (boxMinSide_pos B)]
  obtain ⟨δ, hδ_pos, hδ⟩ := ((hasFluxExtDerivAt_iff _ _ _ _).mp (hL ξ hξ_ioo)).2
    (EuclideanSpace.basisFun (Fin (k + 1)) ℝ) (boxIooEuc B) (isOpen_boxIooEuc B) id contDiffOn_id
    (mapsTo_id _) ξ hξ_ioo rfl (fun i ↦ by rw [fderiv_id, ContinuousLinearMap.id_apply]) ε hε K hK
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos (boxMaxSide_pos B))
    (by norm_num : (1 / 3 : ℝ) < 1)
  let J : BoxIntegral.Box (Fin (k + 1)) := (seq (m + 1)).1
  have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ (m + 1) := by positivity
  have hJ_max := boxMaxSide_of_scale hpow_pos (hside (m + 1))
  have hJ_min := boxMinSide_of_scale hpow_pos (hside (m + 1))
  have hJ_lt_δ : boxMaxSide J < δ := by
    rw [hJ_max, div_lt_iff₀ hpow_pos]
    have h3m : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    have hbm := boxMaxSide_pos B
    have h := mul_lt_mul_of_pos_right hm (mul_pos hbm h3m)
    rw [one_div, inv_pow] at h; field_simp at h; rw [pow_succ]; nlinarith
  have hJ_ratio : boxMaxSide J / boxMinSide J < K := by
    rw [hJ_max, hJ_min, div_div_div_cancel_right₀ hpow_pos.ne']; dsimp only [K]; linarith
  have hpb_eq : EqOn (formPullbackWithin (boxIooEuc B) id ω) ω (boxIccEuc J) := fun y hy ↦ by
    ext v; simp only [formPullbackWithin_apply, id_eq,
      fderivWithin_of_isOpen (isOpen_boxIooEuc B) (hsub_ioo m hy), fderiv_id,
      ContinuousLinearMap.id_apply]
  have hbound := hδ J (hsub_ioo m) (hξ_mem m) hJ_lt_δ hJ_ratio
  rw [(boundaryBlockIntegral_congr hpb_eq).2, hflux (m + 1)] at hbound
  rw [Real.dist_eq, abs_sub_comm]; exact hbound.le

/-- **Mean Value Theorem for differential forms**: if `ω` is flux-continuous on `B` and derivable
on `boxIooEuc B`, then there exists `ξ ∈ boxIooEuc B` with
`fluxExtDeriv (boxIooEuc B) ω ξ (e₁, ..., e_{k+1}) = (boxVolume B)⁻¹ * boundaryBlockIntegral B ω`.
-/
theorem mean_value_theorem_forms {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    {ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (hω : IsFluxContinuousOn B ω) (hd : ∀ x ∈ boxIooEuc B, IsDerivableAt (boxIooEuc B) ω x) :
    ∃ ξ ∈ boxIooEuc B, fluxExtDeriv (boxIooEuc B) ω ξ (EuclideanSpace.basisFun (Fin (k + 1)) ℝ) =
      (boxVolume B)⁻¹ * boundaryBlockIntegral B ω :=
  hasFluxExtDerivAt_mean_value_theorem_forms B hω fun x hx ↦ (hd x hx).hasFluxExtDerivAt

/-- **Mean Value Theorem for continuous differential forms**: specialization of
`mean_value_theorem_forms` for `ω` continuous on `boxIccEuc B`. -/
theorem mean_value_theorem_forms_continuous {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    {ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (hω : ContinuousOn ω (boxIccEuc B))
    (hd : ∀ x ∈ boxIooEuc B, IsDerivableAt (boxIooEuc B) ω x) :
    ∃ ξ ∈ boxIooEuc B, fluxExtDeriv (boxIooEuc B) ω ξ (EuclideanSpace.basisFun (Fin (k + 1)) ℝ) =
      (boxVolume B)⁻¹ * boundaryBlockIntegral B ω :=
  mean_value_theorem_forms B (isFluxContinuousOn_of_continuousOn hω) hd

end MeanValueTheorem

/-! ### Divergence Theorem for the Flux Exterior Derivative -/

section DivergenceTheorem

/-- **Divergence theorem (`HasFluxExtDerivAt` form)**: if `ω` is flux-continuous on `B`, has flux
exterior derivative `L x` at every `x ∈ boxIooEuc B`, and `L` is Riemann integrable on `B`, then
`boundaryBlockIntegral B ω = blockFormIntegral B L`. -/
theorem divergence_theorem_flux_of_hasFluxExtDerivAt {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    {ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    {L : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hω : IsFluxContinuousOn B ω)
    (hL : ∀ x ∈ boxIooEuc B, HasFluxExtDerivAt (boxIooEuc B) ω (L x) x)
    (hint : BlockFormIntegrable B L) :
    boundaryBlockIntegral B ω = blockFormIntegral B L := by
  classical
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨r, hr_cond, hr⟩ :=
    BoxIntegral.hasIntegral_iff.mp ((blockFormIntegrable_def B L).mp hint).hasIntegral ε hε
  set δ : ℝ := (r 0 0 : ℝ)
  have hr₀_eq (x : Fin (k + 1) → ℝ) : (r 0 x : ℝ) = δ := congr_arg Subtype.val (hr_cond 0 rfl x)
  obtain ⟨π₀, hπ₀_base, hπ₀p⟩ :=
    BoxIntegral.IntegrationParams.Riemann.exists_memBaseSet_isPartition B (le_refl B.distortion)
      (fun _ ↦ ⟨δ / 2, half_pos (r 0 0).2⟩)
  have hMVT (J : BoxIntegral.Box (Fin (k + 1))) (hJB : J ≤ B) :=
    hasFluxExtDerivAt_mean_value_theorem_forms J (hω.mono hJB) fun x hx ↦
      (hL x (boxIooEuc_mono hJB hx)).mono (boxIooEuc_mono hJB)
  let tTag : BoxIntegral.Box (Fin (k + 1)) → (Fin (k + 1) → ℝ) := fun J ↦
    if hJ : J ∈ π₀ then WithLp.ofLp (hMVT J (π₀.le_of_mem' J hJ)).choose else B.upper
  have htTag_hen : ∀ J ∈ π₀, tTag J ∈ BoxIntegral.Box.Icc J := fun J hJ ↦ by
    simp only [tTag, dite_eq_left hJ]
    have hmem := boxIooEuc_subset_boxIccEuc J (hMVT J (π₀.le_of_mem' J hJ)).choose_spec.1
    exact toLp_mem_boxIccEuc_iff.mp (by simpa only [WithLp.toLp_ofLp] using hmem)
  have htTag_mem (J : BoxIntegral.Box (Fin (k + 1))) : tTag J ∈ BoxIntegral.Box.Icc B := by
    by_cases hJ : J ∈ π₀
    · exact BoxIntegral.Box.le_iff_Icc.mp (π₀.le_of_mem' J hJ) (htTag_hen J hJ)
    · simp only [tTag, dite_eq_right hJ]; exact B.upper_mem_Icc
  let π : BoxIntegral.TaggedPrepartition B := ⟨π₀.toPrepartition, tTag, htTag_mem⟩
  have hBase : BoxIntegral.IntegrationParams.Riemann.MemBaseSet B 0 (r 0) π := by
    refine ⟨fun J hJ x hx ↦ ?_, fun _ J hJ ↦ htTag_hen J hJ,
      fun hD ↦ Bool.noConfusion hD, fun hD ↦ Bool.noConfusion hD⟩
    rw [Metric.mem_closedBall, hr₀_eq]
    have h1 := Metric.mem_closedBall.mp (hπ₀_base.isSubordinate J hJ hx)
    have h2 := Metric.mem_closedBall.mp (hπ₀_base.isSubordinate J hJ (htTag_hen J hJ))
    linarith [dist_triangle_right x (tTag J) (π₀.tag J)]
  have hSum : BoxIntegral.integralSum (eucTopFormCoeff L) BoxIntegral.BoxAdditiveMap.volume π =
      boundaryBlockIntegral B ω := by
    calc BoxIntegral.integralSum (eucTopFormCoeff L) BoxIntegral.BoxAdditiveMap.volume π
        = ∑ J ∈ π₀.boxes, boundaryBlockIntegral J ω := Finset.sum_congr rfl fun J hJ ↦ by
            have hmem : J ∈ π₀ := hJ
            have hspec := (hMVT J (π₀.le_of_mem' J hmem)).choose_spec.2
            have hvol : (volume : Measure (Fin (k + 1) → ℝ)).real (J : Set (Fin (k + 1) → ℝ)) =
                boxVolume J := by rw [measureReal_def, J.volume_apply', ← boxVolume_def]
            simp only [π, BoxIntegral.BoxAdditiveMap.volume,
              BoxIntegral.BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply, smul_eq_mul,
              hvol, eucTopFormCoeff_apply, tTag, dite_eq_left hmem, WithLp.toLp_ofLp, hspec]
            exact mul_inv_cancel_left₀ (boxVolume_pos J).ne' _
      _ = boundaryBlockIntegral B ω :=
            (boundaryBlockIntegral_boxAdditive
              (fun J hJ ↦ hω.boundaryBlockIntegrable_of_le hJ) hπ₀p).symm
  have hdist := hr 0 π hBase hπ₀p
  rwa [hSum, ← blockFormIntegral_def] at hdist

/-- **Divergence theorem**: if `ω` is flux-continuous on `B`, derivable on `boxIooEuc B`, and
`fluxExtDeriv (boxIooEuc B) ω` is Riemann integrable on `B`, then
`boundaryBlockIntegral B ω = blockFormIntegral B (fluxExtDeriv (boxIooEuc B) ω)`. -/
theorem divergence_theorem_flux {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    {ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (hω : IsFluxContinuousOn B ω) (hd : ∀ x ∈ boxIooEuc B, IsDerivableAt (boxIooEuc B) ω x)
    (hint : BlockFormIntegrable B (fluxExtDeriv (boxIooEuc B) ω)) :
    boundaryBlockIntegral B ω = blockFormIntegral B (fluxExtDeriv (boxIooEuc B) ω) :=
  divergence_theorem_flux_of_hasFluxExtDerivAt B hω (fun x hx ↦ (hd x hx).hasFluxExtDerivAt) hint

end DivergenceTheorem

/-! ### Stokes' Theorem for `D` and Nilpotency `D^2 = 0` -/

section StokesAndNilpotency

private lemma formPullbackWithin_boxIooEuc_eqOn_boxIccEuc {n k r : ℕ}
    (B : BoxIntegral.Box (Fin k)) (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin r]→L[ℝ] ℝ) :
    EqOn (formPullbackWithin (boxIooEuc B) f ω)
      (formPullbackWithin (boxIccEuc B) f ω) (boxIooEuc B) := fun t ht ↦ by
  have hioo : boxIooEuc B ∈ 𝓝 t := (isOpen_boxIooEuc B).mem_nhds ht
  rw [formPullbackWithin_eq_formPullback_of_mem_nhds hioo,
    formPullbackWithin_eq_formPullback_of_mem_nhds
      (Filter.mem_of_superset hioo (boxIooEuc_subset_boxIccEuc B))]

private lemma stokes_block_of_pullback_hasFluxExtDerivAt {n k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (c : SingularBlock U (k + 1))
    (hfc : IsFluxContinuousOn c.box (formPullbackWithin (boxIccEuc c.box) c.toFun ω))
    (hpb : ∀ t ∈ boxIooEuc c.box, HasFluxExtDerivAt (boxIooEuc c.box)
      (formPullbackWithin (boxIooEuc c.box) c.toFun ω)
      ((η (c.toFun t)).compContinuousLinearMap (fderiv ℝ c.toFun t)) t)
    (hint : SingularBlockIntegrable c η) :
    ChainIntegrable (blockBoundary c) ω ∧
      chainIntegral (blockBoundary c) ω = singularBlockIntegral c η := by
  have hL : ∀ t ∈ boxIooEuc c.box,
      HasFluxExtDerivAt (boxIooEuc c.box) (formPullbackWithin (boxIccEuc c.box) c.toFun ω)
        (formPullbackWithin (boxIccEuc c.box) c.toFun η t) t := fun t ht ↦ by
    have hnhds : boxIccEuc c.box ∈ 𝓝 t := Filter.mem_of_superset
      ((isOpen_boxIooEuc c.box).mem_nhds ht) (boxIooEuc_subset_boxIccEuc c.box)
    have hLt : (η (c.toFun t)).compContinuousLinearMap (fderiv ℝ c.toFun t) =
        formPullbackWithin (boxIccEuc c.box) c.toFun η t := by
      rw [formPullbackWithin_eq_formPullback_of_mem_nhds hnhds, formPullback_def]
    exact hLt ▸ (hpb t ht).congr (formPullbackWithin_boxIooEuc_eqOn_boxIccEuc c.box c.toFun ω)
  have hdiv := divergence_theorem_flux_of_hasFluxExtDerivAt c.box hfc hL
    ((singularBlockIntegrable_def c η).mp hint)
  have hcb := chainIntegral_boundary_eq_boundaryBlockIntegral c ω hfc.boundaryBlockIntegrable
  exact ⟨hcb.1, hcb.2.trans (hdiv.trans (singularBlockIntegral_def c η).symm)⟩

/-- **Stokes' theorem for the flux exterior derivative**: for a `C^1` singular `(k + 1)`-block `c`
in `U ⊆ ℝⁿ` and a `k`-form `ω`, if `c^* ω` is flux-continuous on `c.box`, `ω` is derivable on
`c.toFun '' boxIooEuc c.box`, and `fluxExtDeriv U ω` is integrable over `c`, then
`ChainIntegrable (blockBoundary c) ω` and
`chainIntegral (blockBoundary c) ω = singularBlockIntegral c (fluxExtDeriv U ω)`. -/
theorem stokes_flux {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    (c : SingularBlock U (k + 1))
    (hfc : IsFluxContinuousOn c.box (formPullbackWithin (boxIccEuc c.box) c.toFun ω))
    (hd : ∀ x ∈ c.toFun '' boxIooEuc c.box, IsDerivableAt U ω x)
    (hint : SingularBlockIntegrable c (fluxExtDeriv U ω)) :
    ChainIntegrable (blockBoundary c) ω ∧
      chainIntegral (blockBoundary c) ω = singularBlockIntegral c (fluxExtDeriv U ω) :=
  stokes_block_of_pullback_hasFluxExtDerivAt c hfc
    (fun _ ht ↦ hasFluxExtDerivAt_pullback (isOpen_boxIooEuc c.box)
      (fun _ hs ↦ (c.isC1'.contDiffWithinAt (boxIooEuc_subset_boxIccEuc c.box hs)).mono
        (boxIooEuc_subset_boxIccEuc c.box))
      (c.mapsTo'.mono_left (boxIooEuc_subset_boxIccEuc c.box))
      (hd _ (mem_image_of_mem c.toFun ht)).hasFluxExtDerivAt) hint

private lemma formPullbackWithin_face_eqOn {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (c : SingularBlock U (k + 1)) (i : Fin (k + 1)) (j : Fin 2)
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :
    EqOn (formPullbackWithin (boxIccEuc (c.box.face i)) (c.face i j).toFun ω)
      (formPullback (faceInsertionMap c.box i j)
        (formPullbackWithin (boxIccEuc c.box) c.toFun ω)) (boxIccEuc (c.box.face i)) :=
  fun t ht ↦ by
    have hdiff_c := c.isC1'.differentiableWithinAt le_rfl (mapsTo_faceInsertionMap c.box i j ht)
    have hdiff_f := (hasFDerivAt_faceInsertionMap c.box i j t).differentiableAt
    have hcomp := formPullbackWithin_comp hdiff_c hdiff_f.differentiableWithinAt
      (mapsTo_faceInsertionMap c.box i j) (uniqueDiffOn_boxIccEuc (c.box.face i) t ht) ω
    rw [SingularBlock.face_toFun, hcomp, formPullbackWithin_def, formPullback_def,
      hdiff_f.fderivWithin (uniqueDiffOn_boxIccEuc (c.box.face i) t ht)]

/-- **Nilpotency of the flux exterior derivative**: if `ω` is continuous and derivable on open
`U ⊆ ℝⁿ` and `fluxExtDeriv U ω` is integrable over every `C^1` singular `(k + 1)`-chain in `U`,
then `fluxExtDeriv U ω` is derivable on `U` with `fluxExtDeriv U (fluxExtDeriv U ω) x = 0`. -/
theorem fluxExtDeriv_fluxExtDeriv {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    (hω_cont : ContinuousOn ω U) (hω_der : ∀ x ∈ U, IsDerivableAt U ω x)
    (hint : ∀ c : SingularChain U (k + 1), ChainIntegrable c (fluxExtDeriv U ω)) :
    ∀ x ∈ U, HasFluxExtDerivAt U (fluxExtDeriv U ω) 0 x ∧
      IsDerivableAt U (fluxExtDeriv U ω) x ∧ fluxExtDeriv U (fluxExtDeriv U ω) x = 0 := by
  have hvanish : ∀ (A : Set (EuclideanSpace ℝ (Fin (k + 2)))) (_ : IsOpen A)
      (φ : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin n))
      (_ : ContDiffOn ℝ 1 φ A) (_ : MapsTo φ A U)
      (B : BoxIntegral.Box (Fin (k + 2))) (_ : boxIccEuc B ⊆ A),
      boundaryBlockIntegrable B (formPullbackWithin A φ (fluxExtDeriv U ω)) ∧
      boundaryBlockIntegral B (formPullbackWithin A φ (fluxExtDeriv U ω)) = 0 := by
    intro A hA φ hφ hφU B hBA
    let c : SingularBlock U (k + 2) :=
      ⟨B, φ, hφU.mono_left hBA, IsClassCOn.of_contDiffOn hφ hA hBA⟩
    have hEq_pb : EqOn (formPullbackWithin A φ (fluxExtDeriv U ω))
        (formPullbackWithin (boxIccEuc c.box) c.toFun (fluxExtDeriv U ω)) (boxIccEuc B) :=
      fun t ht ↦ by
        have hdiff := (hφ.differentiableOn one_ne_zero t (hBA ht)).differentiableAt
          (hA.mem_nhds (hBA ht))
        simp only [formPullbackWithin_def, c, fderivWithin_of_isOpen hA (hBA ht),
          hdiff.fderivWithin (uniqueDiffOn_boxIccEuc B t ht)]
    have hface_int (i : Fin (k + 2)) (j : Fin 2) :
        SingularBlockIntegrable (c.face i j) (fluxExtDeriv U ω) :=
      (chainIntegrable_def _ _).mp (hint (Finsupp.single (c.face i j) 1)) (c.face i j) (by simp)
    have hbi_c : boundaryBlockIntegrable c.box
        (formPullbackWithin (boxIccEuc c.box) c.toFun (fluxExtDeriv U ω)) := by
      rw [boundaryBlockIntegrable_def]; intro i j
      have hfi := (singularBlockIntegrable_def (c.face i j) (fluxExtDeriv U ω)).mp (hface_int i j)
      rw [SingularBlock.face_box] at hfi
      exact (blockFormIntegral_congr (formPullbackWithin_face_eqOn c i j _)).1.mp hfi
    have hst_face (i : Fin (k + 2)) (j : Fin 2) :
        chainIntegral (blockBoundary (c.face i j)) ω =
          singularBlockIntegral (c.face i j) (fluxExtDeriv U ω) :=
      (stokes_flux (c.face i j) (isFluxContinuousOn_of_continuousOn
        (continuousOn_formPullbackWithin hω_cont (c.face i j).mapsTo'
          (c.face i j).isC1'.continuousOn
          ((c.face i j).isC1'.continuousOn_fderivWithin (uniqueDiffOn_boxIccEuc _))))
        (fun _ ⟨_, ht, hy⟩ ↦ hy ▸ hω_der _ ((c.face i j).mapsTo' (boxIooEuc_subset_boxIccEuc _ ht)))
        (hface_int i j)).2
    have hzero_c : boundaryBlockIntegral c.box
        (formPullbackWithin (boxIccEuc c.box) c.toFun (fluxExtDeriv U ω)) = 0 := by
      rw [← (chainIntegral_boundary_eq_boundaryBlockIntegral c (fluxExtDeriv U ω) hbi_c).2,
        blockBoundary_succ c, chainIntegral_sum]
      have hrew : (∑ i : Fin (k + 2), chainIntegral
            (∑ j : Fin 2, ((-1 : ℤ) ^ (i.val + 1 + j.val)) •
              Finsupp.single (c.face i j) 1) (fluxExtDeriv U ω)) =
          chainIntegral (chainBoundary (blockBoundary c)) ω := by
        rw [blockBoundary_succ c, map_sum, chainIntegral_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [chainIntegral_sum, map_sum, chainIntegral_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [chainIntegral_zsmul, chainIntegral_single, map_zsmul, chainBoundary_single,
          one_zsmul, chainIntegral_zsmul, hst_face i j]; simp
      have hbd2 : chainBoundary (blockBoundary c) = 0 := by
        simpa only [chainBoundary_single, one_zsmul] using
          chainBoundary_chainBoundary (Finsupp.single c (1 : ℤ))
      rw [hrew, hbd2, chainIntegral_zero]
    have hcongr := boundaryBlockIntegral_congr hEq_pb
    exact ⟨hcongr.1.mpr hbi_c, hcongr.2.trans hzero_c⟩
  intro x hx
  have hhas : HasFluxExtDerivAt U (fluxExtDeriv U ω) 0 x := by
    rw [hasFluxExtDerivAt_iff]
    refine ⟨(isFluxIntegrableAt_iff _ _ _).mpr fun A hA φ hφ hφU _ _ _ B hBA _ ↦
        (hvanish A hA φ hφ hφU B hBA).1,
      fun _ A hA φ hφ hφU _ _ _ _ ε hε _ _ ↦ ⟨1, zero_lt_one, fun B hBA _ _ _ ↦ by
        rw [(hvanish A hA φ hφ hφU B hBA).2]; simpa using hε⟩⟩
  exact ⟨hhas, (isDerivableAt_iff _ _ _).mpr ⟨0, hhas⟩, hhas.fluxExtDeriv_eq hU hx⟩

end StokesAndNilpotency

/-! ### Stokes' Theorem without $C^1$ Regularity -/

section StokesWithoutC1

private lemma stokes_without_c1_block_of_eqOn {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (c : SingularBlock U (k + 1)) (hω_cont : ContinuousOn ω (c.toFun '' boxIccEuc c.box))
    (hω_diff : ∀ x ∈ c.toFun '' boxIooEuc c.box, DifferentiableAt ℝ ω x)
    (hη_eq : EqOn (extDeriv ω) η (c.toFun '' boxIooEuc c.box))
    (hint : SingularBlockIntegrable c η) :
    ChainIntegrable (blockBoundary c) ω ∧
      chainIntegral (blockBoundary c) ω = singularBlockIntegral c η :=
  stokes_block_of_pullback_hasFluxExtDerivAt c
    (isFluxContinuousOn_of_continuousOn <| continuousOn_formPullbackWithin hω_cont
      (mapsTo_image c.toFun (boxIccEuc c.box)) c.isC1'.continuousOn
      (c.isC1'.continuousOn_fderivWithin (uniqueDiffOn_boxIccEuc c.box)))
    (fun t ht ↦ by
      have ht_img : c.toFun t ∈ c.toFun '' boxIooEuc c.box := mem_image_of_mem c.toFun ht
      rw [← hη_eq ht_img]
      exact hasFluxExtDerivAt_pullback_of_continuousOn_of_differentiableAt (isOpen_boxIooEuc c.box)
        (fun _ hs ↦ (c.isC1'.contDiffWithinAt (boxIooEuc_subset_boxIccEuc c.box hs)).mono
          (boxIooEuc_subset_boxIccEuc c.box))
        (hω_cont.mono (image_mono (boxIooEuc_subset_boxIccEuc c.box))) (hω_diff _ ht_img)) hint

/-- **Stokes' theorem without `C^1` on a singular block**: if `ω` is continuous on
`c.toFun '' boxIccEuc c.box`, differentiable on `c.toFun '' boxIooEuc c.box`, and `extDeriv ω` is
integrable over `c`, then `ChainIntegrable (blockBoundary c) ω` and
`chainIntegral (blockBoundary c) ω = singularBlockIntegral c (extDeriv ω)`. -/
theorem stokes_without_c1_block {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    (c : SingularBlock U (k + 1)) (hω_cont : ContinuousOn ω (c.toFun '' boxIccEuc c.box))
    (hω_diff : ∀ x ∈ c.toFun '' boxIooEuc c.box, DifferentiableAt ℝ ω x)
    (hint : SingularBlockIntegrable c (extDeriv ω)) :
    ChainIntegrable (blockBoundary c) ω ∧
      chainIntegral (blockBoundary c) ω = singularBlockIntegral c (extDeriv ω) :=
  stokes_without_c1_block_of_eqOn c hω_cont hω_diff (eqOn_refl _ _) hint

/-- **Stokes' theorem without `C^1` on a singular chain**: generalization of
`stokes_without_c1_block` to a `C^1` singular `(k + 1)`-chain `c`. -/
theorem stokes_without_c1_chain {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    (c : SingularChain U (k + 1))
    (hω_cont : ∀ b ∈ c.support, ContinuousOn ω (b.toFun '' boxIccEuc b.box))
    (hω_diff : ∀ b ∈ c.support, ∀ x ∈ b.toFun '' boxIooEuc b.box, DifferentiableAt ℝ ω x)
    (hint : ChainIntegrable c (extDeriv ω)) :
    ChainIntegrable (chainBoundary c) ω ∧
      chainIntegral (chainBoundary c) ω = chainIntegral c (extDeriv ω) := by
  have hblock (b : SingularBlock U (k + 1)) (hb : b ∈ c.support) :=
    stokes_without_c1_block b (hω_cont b hb) (hω_diff b hb)
      ((chainIntegrable_def c (extDeriv ω)).mp hint b hb)
  have hcb : chainBoundary c = ∑ b ∈ c.support, (c b) • blockBoundary b := by
    conv_lhs => rw [← Finsupp.sum_single c]
    simp only [Finsupp.sum, map_sum, chainBoundary_single]
  refine ⟨(chainIntegrable_def _ _).mpr fun f hf ↦ ?_, ?_⟩
  · have hne : (Finsupp.applyAddHom f) (chainBoundary c) ≠ 0 := Finsupp.mem_support_iff.mp hf
    rw [hcb, map_sum] at hne
    obtain ⟨b, hb, hbf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hf_supp : f ∈ (blockBoundary b).support := Finsupp.mem_support_iff.mpr fun h0 ↦ by
      simp only [Finsupp.applyAddHom_apply, Finsupp.coe_smul, Pi.smul_apply, h0, smul_zero] at hbf
      exact hbf rfl
    exact (chainIntegrable_def _ _).mp (hblock b hb).1 f hf_supp
  · rw [hcb, chainIntegral_sum, chainIntegral_def, Finsupp.sum]
    exact Finset.sum_congr rfl fun b hb ↦ by rw [chainIntegral_zsmul, (hblock b hb).2]

end StokesWithoutC1

/-! ### Green's Theorem without $C^1$ on Rotated and Translated Rectangles -/

section GreensTheorem

private def planarRotationCLM (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2
        ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Orientation-preserving planar rigid motion: rotation by `θ` followed by translation by `a`. -/
def planarRigidMotion (θ : ℝ) (a x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  a + WithLp.toLp 2
    ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]

/-- Unfolding formula for `planarRigidMotion`. -/
theorem planarRigidMotion_def (θ : ℝ) (a x : EuclideanSpace ℝ (Fin 2)) :
    planarRigidMotion θ a x = a + WithLp.toLp 2
      ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1] := by rfl

/-- The trivial planar rigid motion (`θ = 0`, `a = 0`) is the identity map. -/
@[simp] theorem planarRigidMotion_zero_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarRigidMotion 0 0 x = x := by ext i; fin_cases i <;> simp [planarRigidMotion_def]

private lemma hasFDerivAt_planarRigidMotion (θ : ℝ) (a x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (planarRigidMotion θ a) (planarRotationCLM θ) x :=
  (planarRotationCLM θ).hasFDerivAt.const_add a

/-- Every planar rigid motion is `C^r` for every regularity `r`. -/
theorem contDiff_planarRigidMotion {r : WithTop ℕ∞} (θ : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ r (planarRigidMotion θ a) := contDiff_const.add (planarRotationCLM θ).contDiff

/-- Pointwise Fréchet derivative of `planarRigidMotion θ a`. -/
theorem fderiv_planarRigidMotion_apply (θ : ℝ) (a x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (planarRigidMotion θ a) x v = WithLp.toLp 2
      ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1] := by
  rw [(hasFDerivAt_planarRigidMotion θ a x).fderiv]; rfl

/-- The `C^1` singular `2`-block parametrizing the rotated and translated rectangle
`planarRigidMotion θ a '' boxIccEuc B` in `ℝ²`. -/
def rectangleBlock (B : BoxIntegral.Box (Fin 2)) (θ : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    SingularBlock (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 2 :=
  ⟨B, planarRigidMotion θ a, mapsTo_univ _ _,
    IsClassCOn.of_contDiff (contDiff_planarRigidMotion θ a) (boxIccEuc B)⟩

/-- Domain box of `rectangleBlock B θ a`. -/
@[simp] theorem rectangleBlock_box (B : BoxIntegral.Box (Fin 2)) (θ : ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) : (rectangleBlock B θ a).box = B := by rfl

/-- Parametrization map of `rectangleBlock B θ a`. -/
@[simp] theorem rectangleBlock_toFun (B : BoxIntegral.Box (Fin 2)) (θ : ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) :
    (rectangleBlock B θ a).toFun = planarRigidMotion θ a := by rfl

private def embX : Fin 1 ↪o Fin 2 := Fin.castLEOrderEmb (by omega : 1 ≤ 2)
private def embY : Fin 1 ↪o Fin 2 :=
  ⟨⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
    fun {a b} ↦ by simp [Fin.eq_zero a, Fin.eq_zero b]⟩

/-- The planar differential `1`-form `P dx + Q dy` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarOneForm (P Q : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
  P p • coordWedgeForm embX + Q p • coordWedgeForm embY

/-- Pointwise evaluation formula for `planarOneForm P Q`. -/
@[simp] theorem planarOneForm_apply (P Q : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    planarOneForm P Q p v = P p * v 0 0 + Q p * v 0 1 := by
  have hY : embY 0 = 1 := rfl; simp [planarOneForm, embX, hY]

/-- The planar differential `2`-form `f dx ∧ dy` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarTwoForm (f : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ :=
  f p • coordWedgeForm (Fin.castLEOrderEmb (le_refl 2))

/-- Pointwise evaluation formula for `planarTwoForm f`. -/
@[simp] theorem planarTwoForm_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    planarTwoForm f p v = f p * (v 0 0 * v 1 1 - v 0 1 * v 1 0) := by
  simp [planarTwoForm, Matrix.det_fin_two]

/-- Exterior derivative of `planarOneForm P Q` at a point where `P` and `Q` are differentiable:
`d(P dx + Q dy) = (∂Q/∂x - ∂P/∂y) dx ∧ dy`. -/
theorem extDeriv_planarOneForm {P Q : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hP : DifferentiableAt ℝ P p) (hQ : DifferentiableAt ℝ Q p) :
    extDeriv (planarOneForm P Q) p =
      planarTwoForm (fun q ↦ fderiv ℝ Q q (EuclideanSpace.basisFun (Fin 2) ℝ 0) -
        fderiv ℝ P q (EuclideanSpace.basisFun (Fin 2) ℝ 1)) p := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hω : DifferentiableAt ℝ (planarOneForm P Q) p :=
    (hP.smul_const (coordWedgeForm embX)).add (hQ.smul_const (coordWedgeForm embY))
  have hfd_lin (u w : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ (fun y ↦ P y * w 0 + Q y * w 1) p u =
        fderiv ℝ P p u * w 0 + fderiv ℝ Q p u * w 1 := by
    rw [((hP.hasFDerivAt.mul_const (w 0)).fun_add (hQ.hasFDerivAt.mul_const (w 1))).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hbasis_exp (F : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
      F u = u 0 * F (e 0) + u 1 * F (e 1) := by
    have hu : u = u 0 • e 0 + u 1 • e 1 := by
      have hsum := (e.sum_repr u).symm; rw [Fin.sum_univ_two] at hsum
      simpa only [e, EuclideanSpace.basisFun_repr] using hsum
    conv_lhs => rw [hu]; simp only [map_add, map_smul, smul_eq_mul]
  ext v; rw [extDeriv_apply hω v, planarTwoForm_apply, Fin.sum_univ_two]
  have hv0 : (0 : Fin 2).removeNth v 0 = v 1 := rfl
  have hv1 : (1 : Fin 2).removeNth v 0 = v 0 := rfl
  have h0 : (fun y ↦ planarOneForm P Q y ((0 : Fin 2).removeNth v)) =
      fun y ↦ P y * v 1 0 + Q y * v 1 1 := funext fun y ↦ by rw [planarOneForm_apply, hv0]
  have h1 : (fun y ↦ planarOneForm P Q y ((1 : Fin 2).removeNth v)) =
      fun y ↦ P y * v 0 0 + Q y * v 0 1 := funext fun y ↦ by rw [planarOneForm_apply, hv1]
  rw [h0, h1, hfd_lin (v 0) (v 1), hfd_lin (v 1) (v 0),
    hbasis_exp (fderiv ℝ P p) (v 0), hbasis_exp (fderiv ℝ P p) (v 1),
    hbasis_exp (fderiv ℝ Q p) (v 0), hbasis_exp (fderiv ℝ Q p) (v 1)]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, neg_smul, one_smul]; ring

private lemma hasIntegral_rectangleBlock_planarTwoForm_iff
    (B : BoxIntegral.Box (Fin 2)) (θ : ℝ) (a : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (y : ℝ) :
    BoxIntegral.HasIntegral B BoxIntegral.IntegrationParams.Riemann
        (eucTopFormCoeff (formPullbackWithin (boxIccEuc B) (planarRigidMotion θ a)
          (planarTwoForm f))) BoxIntegral.BoxAdditiveMap.volume y ↔
      BoxIntegral.HasIntegral B BoxIntegral.IntegrationParams.Riemann
        (fun t ↦ f (planarRigidMotion θ a (WithLp.toLp 2 t)))
        BoxIntegral.BoxAdditiveMap.volume y := by
  refine BoxIntegral.hasIntegral_congr B BoxIntegral.IntegrationParams.Riemann
    (fun t ht ↦ ?_) (fun _ _ ↦ rfl) y
  have hfd_eq := (hasFDerivAt_planarRigidMotion θ a (WithLp.toLp 2 t)).differentiableAt.fderivWithin
    (uniqueDiffOn_boxIccEuc B _ (toLp_mem_boxIccEuc_iff.mpr ht))
  rw [eucTopFormCoeff_apply, formPullbackWithin_apply, hfd_eq, planarTwoForm_apply]
  simp only [fderiv_planarRigidMotion_apply, EuclideanSpace.basisFun_apply, PiLp.toLp_apply,
    PiLp.single_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, zero_ne_one,
    one_ne_zero, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub, zero_add, add_zero]
  have htrig : Real.cos θ * Real.cos θ - Real.sin θ * -Real.sin θ = 1 := by
    nlinarith [Real.cos_sq_add_sin_sq θ]
  rw [htrig, mul_one]

/-- Integrability of `planarTwoForm f` over `rectangleBlock B θ a` is equivalent to Riemann
integrability of `t ↦ f (planarRigidMotion θ a (WithLp.toLp 2 t))` over `B`. -/
theorem singularBlockIntegrable_rectangleBlock_planarTwoForm_iff
    (B : BoxIntegral.Box (Fin 2)) (θ : ℝ) (a : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    SingularBlockIntegrable (rectangleBlock B θ a) (planarTwoForm f) ↔
      BoxIntegral.Integrable B BoxIntegral.IntegrationParams.Riemann
        (fun t ↦ f (planarRigidMotion θ a (WithLp.toLp 2 t)))
        BoxIntegral.BoxAdditiveMap.volume := by
  rw [singularBlockIntegrable_def, rectangleBlock_box, rectangleBlock_toFun,
    blockFormIntegrable_def]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, (hasIntegral_rectangleBlock_planarTwoForm_iff B θ a f y).mp hy⟩,
    fun ⟨y, hy⟩ ↦ ⟨y, (hasIntegral_rectangleBlock_planarTwoForm_iff B θ a f y).mpr hy⟩⟩

/-- Because `det D(planarRigidMotion θ a) = cos²θ + sin²θ = 1`, the singular block integral of
`planarTwoForm f` over `rectangleBlock B θ a` equals the Riemann box integral of
`t ↦ f (planarRigidMotion θ a (WithLp.toLp 2 t))` over `B`. -/
theorem singularBlockIntegral_rectangleBlock_planarTwoForm
    (B : BoxIntegral.Box (Fin 2)) (θ : ℝ) (a : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    singularBlockIntegral (rectangleBlock B θ a) (planarTwoForm f) =
      BoxIntegral.integral B BoxIntegral.IntegrationParams.Riemann
        (fun t ↦ f (planarRigidMotion θ a (WithLp.toLp 2 t)))
        BoxIntegral.BoxAdditiveMap.volume := by
  rw [singularBlockIntegral_def, rectangleBlock_box, rectangleBlock_toFun, blockFormIntegral_def]
  by_cases h₁ : BoxIntegral.Integrable B BoxIntegral.IntegrationParams.Riemann
      (eucTopFormCoeff (formPullbackWithin (boxIccEuc B) (planarRigidMotion θ a)
        (planarTwoForm f))) BoxIntegral.BoxAdditiveMap.volume
  · exact h₁.hasIntegral.integral_eq.trans
      ((hasIntegral_rectangleBlock_planarTwoForm_iff B θ a f _).mp h₁.hasIntegral).integral_eq.symm
  · have h₂ : ¬ BoxIntegral.Integrable B BoxIntegral.IntegrationParams.Riemann
        (fun t ↦ f (planarRigidMotion θ a (WithLp.toLp 2 t))) BoxIntegral.BoxAdditiveMap.volume :=
      fun ⟨y, hy⟩ ↦ h₁ ⟨y, (hasIntegral_rectangleBlock_planarTwoForm_iff B θ a f y).mpr hy⟩
    simp only [BoxIntegral.integral, dite_eq_right h₁, dite_eq_right h₂]

/-- **Green's Theorem without `C^1` on rotated and translated rectangles**:
for `c := rectangleBlock B θ a`, if `P, Q` are continuous on `c.toFun '' boxIccEuc B` and
differentiable on `c.toFun '' boxIooEuc B`, and `(∂Q/∂x - ∂P/∂y) dx ∧ dy` is integrable over `c`,
then `ChainIntegrable (blockBoundary c) (planarOneForm P Q)` and
`∫_{∂c} (P dx + Q dy) = ∫_c (∂Q/∂x - ∂P/∂y) dx ∧ dy`. -/
theorem greens_theorem_rectangle (B : BoxIntegral.Box (Fin 2)) (θ : ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) {P Q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hP_cont : ContinuousOn P ((rectangleBlock B θ a).toFun '' boxIccEuc B))
    (hQ_cont : ContinuousOn Q ((rectangleBlock B θ a).toFun '' boxIccEuc B))
    (hPQ_diff : ∀ p ∈ (rectangleBlock B θ a).toFun '' boxIooEuc B,
      DifferentiableAt ℝ P p ∧ DifferentiableAt ℝ Q p)
    (hint : SingularBlockIntegrable (rectangleBlock B θ a)
      (planarTwoForm fun p ↦
        fderiv ℝ Q p (EuclideanSpace.basisFun (Fin 2) ℝ 0) -
          fderiv ℝ P p (EuclideanSpace.basisFun (Fin 2) ℝ 1))) :
    ChainIntegrable (blockBoundary (rectangleBlock B θ a)) (planarOneForm P Q) ∧
      chainIntegral (blockBoundary (rectangleBlock B θ a)) (planarOneForm P Q) =
        singularBlockIntegral (rectangleBlock B θ a)
          (planarTwoForm fun p ↦
            fderiv ℝ Q p (EuclideanSpace.basisFun (Fin 2) ℝ 0) -
              fderiv ℝ P p (EuclideanSpace.basisFun (Fin 2) ℝ 1)) :=
  stokes_without_c1_block_of_eqOn (rectangleBlock B θ a)
    ((hP_cont.smul continuousOn_const).add (hQ_cont.smul continuousOn_const))
    (fun p hp ↦ ((hPQ_diff p hp).1.smul_const _).add ((hPQ_diff p hp).2.smul_const _))
    (fun p hp ↦ extDeriv_planarOneForm (hPQ_diff p hp).1 (hPQ_diff p hp).2) hint

/-- **Green's Theorem without `C^1` on an axis-aligned `2`-box**: specialization of
`greens_theorem_rectangle` to `θ = 0` and `a = 0`. -/
theorem greens_theorem_box (B : BoxIntegral.Box (Fin 2)) {P Q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hP_cont : ContinuousOn P (boxIccEuc B)) (hQ_cont : ContinuousOn Q (boxIccEuc B))
    (hPQ_diff : ∀ p ∈ boxIooEuc B, DifferentiableAt ℝ P p ∧ DifferentiableAt ℝ Q p)
    (hint : BoxIntegral.Integrable B BoxIntegral.IntegrationParams.Riemann
      (fun t ↦ fderiv ℝ Q (WithLp.toLp 2 t) (EuclideanSpace.basisFun (Fin 2) ℝ 0) -
        fderiv ℝ P (WithLp.toLp 2 t) (EuclideanSpace.basisFun (Fin 2) ℝ 1))
      BoxIntegral.BoxAdditiveMap.volume) :
    boundaryBlockIntegrable B (planarOneForm P Q) ∧
      boundaryBlockIntegral B (planarOneForm P Q) =
        BoxIntegral.integral B BoxIntegral.IntegrationParams.Riemann
          (fun t ↦ fderiv ℝ Q (WithLp.toLp 2 t) (EuclideanSpace.basisFun (Fin 2) ℝ 0) -
            fderiv ℝ P (WithLp.toLp 2 t) (EuclideanSpace.basisFun (Fin 2) ℝ 1))
          BoxIntegral.BoxAdditiveMap.volume := by
  have hid : (rectangleBlock B 0 0).toFun = id := funext fun x ↦ planarRigidMotion_zero_zero x
  have hgr := greens_theorem_rectangle B 0 0 (by simpa only [hid, image_id] using hP_cont)
    (by simpa only [hid, image_id] using hQ_cont) (by simpa only [hid, image_id] using hPQ_diff)
    ((singularBlockIntegrable_rectangleBlock_planarTwoForm_iff B 0 0 _).mpr
      (by simpa only [planarRigidMotion_zero_zero] using hint))
  have hEq_pb : EqOn (formPullbackWithin (boxIccEuc B) (rectangleBlock B 0 0).toFun
      (planarOneForm P Q)) (planarOneForm P Q) (boxIccEuc B) := fun x hx ↦ by
    ext v; simp only [formPullbackWithin_apply, hid, id_eq,
      fderivWithin_id (uniqueDiffOn_boxIccEuc B x hx), ContinuousLinearMap.id_apply]
  have hbi_id : boundaryBlockIntegrable B (planarOneForm P Q) :=
    boundaryBlockIntegrable_of_continuousOn
      ((hP_cont.smul continuousOn_const).add (hQ_cont.smul continuousOn_const))
  have hcongr := boundaryBlockIntegral_congr hEq_pb
  have hcb := chainIntegral_boundary_eq_boundaryBlockIntegral (rectangleBlock B 0 0)
    (planarOneForm P Q) (hcongr.1.mpr hbi_id)
  rw [rectangleBlock_box] at hcb
  refine ⟨hbi_id, ?_⟩
  rw [← hcongr.2, ← hcb.2, hgr.2, singularBlockIntegral_rectangleBlock_planarTwoForm]
  simp only [planarRigidMotion_zero_zero]

/-- The canonical centered square `[-1, 1]²` as a `2`-box. -/
def unitSquareBox : BoxIntegral.Box (Fin 2) :=
  ⟨fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ by norm_num⟩

/-- The discontinuous planar `1`-form `1_{p = 0} dx + p₀ dy` on `EuclideanSpace ℝ (Fin 2)`. -/
def pointJumpPlanarOneForm :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ := by
  classical exact planarOneForm (fun p ↦ if p = 0 then 1 else 0) (fun p ↦ p 0)

/-- Concrete discontinuous flux-continuous derivable `1`-form on `unitSquareBox = [-1, 1]²`:
`pointJumpPlanarOneForm` (`1_{p = 0} dx + p₀ dy`) is discontinuous at the interior point
`0 ∈ boxIooEuc unitSquareBox` (hence not continuous on `boxIccEuc unitSquareBox`), yet is
flux-continuous on `unitSquareBox` and derivable everywhere on `ℝ²` with non-zero constant flux
exterior derivative `dx ∧ dy`, jointly satisfying `mean_value_theorem_forms` and `stokes_flux`
with strictly positive boundary flux. -/
theorem discontinuous_oneForm_mvt_stokes_witness :
    let dxdy : EuclideanSpace ℝ (Fin 2) [⋀^Fin (1 + 1)]→L[ℝ] ℝ :=
      coordWedgeForm (Fin.castLEOrderEmb (le_refl (1 + 1)))
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ boxIooEuc unitSquareBox ∧
      ¬ ContinuousAt pointJumpPlanarOneForm 0 ∧
      ¬ ContinuousOn pointJumpPlanarOneForm (boxIccEuc unitSquareBox) ∧
      IsFluxContinuousOn unitSquareBox pointJumpPlanarOneForm ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), IsDerivableAt Set.univ pointJumpPlanarOneForm x ∧
        fluxExtDeriv Set.univ pointJumpPlanarOneForm x = dxdy) ∧
      (∀ x ∈ boxIooEuc unitSquareBox,
        IsDerivableAt (boxIooEuc unitSquareBox) pointJumpPlanarOneForm x ∧
        fluxExtDeriv (boxIooEuc unitSquareBox) pointJumpPlanarOneForm x = dxdy) ∧
      0 < boundaryBlockIntegral unitSquareBox pointJumpPlanarOneForm ∧
      (∃ ξ ∈ boxIooEuc unitSquareBox,
        fluxExtDeriv (boxIooEuc unitSquareBox) pointJumpPlanarOneForm ξ
            (EuclideanSpace.basisFun (Fin (1 + 1)) ℝ) =
          (boxVolume unitSquareBox)⁻¹ *
            boundaryBlockIntegral unitSquareBox pointJumpPlanarOneForm) ∧
      chainIntegral (blockBoundary (rectangleBlock unitSquareBox 0 0)) pointJumpPlanarOneForm =
        singularBlockIntegral (rectangleBlock unitSquareBox 0 0)
          (fluxExtDeriv Set.univ pointJumpPlanarOneForm) := by
  intro dxdy
  classical
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let ω_sm : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
    planarOneForm (fun _ ↦ 0) π₀
  let ω_pt : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
    fun p ↦ (if p = 0 then (1 : ℝ) else 0) • coordWedgeForm embX
  have hω_eq : pointJumpPlanarOneForm = ω_sm + ω_pt := by
    funext p; ext v
    rw [pointJumpPlanarOneForm]
    simp only [planarOneForm_apply, Pi.add_apply, ContinuousAlternatingMap.add_apply]
    dsimp only [ω_sm, ω_pt, π₀]
    rw [planarOneForm_apply]
    by_cases hp : p = 0 <;> simp [hp, embX, add_comm]
  have h0_ioo : (0 : EuclideanSpace ℝ (Fin 2)) ∈ boxIooEuc unitSquareBox :=
    mem_boxIooEuc.mpr fun _ ↦
      ⟨by dsimp [unitSquareBox]; norm_num, by dsimp [unitSquareBox]; norm_num⟩
  have hω_sm_cont : Continuous ω_sm :=
    ((continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)).smul
      continuous_const).add (π₀.continuous.smul continuous_const)
  have hembX : embX = ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      by intro a b; simp [Subsingleton.elim a b]⟩ :=
    RelEmbedding.ext fun a ↦ by rw [Fin.eq_zero a]; rfl
  have hnot_cont0 : ¬ ContinuousAt pointJumpPlanarOneForm 0 := fun hc ↦ by
    have hpt_cont : ContinuousAt ω_pt 0 := by
      simpa only [hω_eq, Pi.add_apply, add_sub_cancel_left] using hc.sub hω_sm_cont.continuousAt
    exact point_discontinuity_oneForm_derivable.1 (by simpa only [ω_pt, hembX] using hpt_cont)
  have hnot_contOn : ¬ ContinuousOn pointJumpPlanarOneForm (boxIccEuc unitSquareBox) := fun hc ↦
    hnot_cont0 (hc.continuousAt (Filter.mem_of_superset
      ((isOpen_boxIooEuc unitSquareBox).mem_nhds h0_ioo)
      (boxIooEuc_subset_boxIccEuc unitSquareBox)))
  have hnull : IsDimNull 1
      ({(0 : EuclideanSpace ℝ (Fin 2))} : Set (EuclideanSpace ℝ (Fin 2))) :=
    isDimNull_iff.mpr fun ε hε ↦
      ⟨fun _ ↦ 0, fun i ↦ (ε / 4) * (1 / 2) ^ i, fun _ ↦ by positivity,
        fun y hy ↦ by
          rw [mem_singleton_iff.mp hy]
          exact mem_iUnion.mpr ⟨0, Metric.mem_ball_self (by positivity)⟩,
        by simpa only [pow_one] using summable_geometric_two.mul_left (ε / 4),
        by simp only [pow_one, tsum_mul_left, tsum_geometric_two]; linarith⟩
  have hbdd_pt : IsLocallyBoundedOn Set.univ ω_pt :=
    isLocallyBoundedOn_iff.mpr fun _ _ ↦
      ⟨1, zero_lt_one, ‖coordWedgeForm embX‖, fun _ _ ↦ by dsimp only [ω_pt]; split_ifs <;> simp⟩
  have hconst_pt : ∃ ω₀, ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) \ {0}, ω_pt z = ω₀ :=
    ⟨0, fun z hz ↦ by simp [ω_pt, show z ≠ 0 from hz.2]⟩
  have hbnd_pt (J : BoxIntegral.Box (Fin 2)) :
      boundaryBlockIntegrable J ω_pt ∧ boundaryBlockIntegral J ω_pt = 0 :=
    boundaryBlockIntegral_eq_zero_of_almostConstant_isDimNull one_pos isOpen_univ
      (isOpen_univ.sdiff isClosed_singleton) hnull hbdd_pt hconst_pt (Set.subset_univ _)
  have hfc : IsFluxContinuousOn unitSquareBox pointJumpPlanarOneForm :=
    (isFluxContinuousOn_def unitSquareBox pointJumpPlanarOneForm).mpr fun h hh ↦ by
      obtain ⟨hi_sm, hc_sm⟩ := (isFluxContinuousOn_def unitSquareBox ω_sm).mp
        (isFluxContinuousOn_of_continuousOn hω_sm_cont.continuousOn) h hh
      refine ⟨fun y hy ↦ ?_, hc_sm.congr fun y hy ↦ ?_⟩
      · rw [hω_eq]; exact boundaryBlockIntegrable_add (hi_sm y hy) (hbnd_pt _).1
      · rw [hω_eq, boundaryBlockIntegral_add (hi_sm y hy) (hbnd_pt _).1, (hbnd_pt _).2, add_zero]
  have hdω_sm (x : EuclideanSpace ℝ (Fin 2)) : extDeriv ω_sm x = dxdy := by
    have hω : DifferentiableAt ℝ ω_sm x :=
      ((differentiableAt_const (0 : ℝ)).smul_const _).add (π₀.differentiableAt.smul_const _)
    ext v
    rw [extDeriv_apply hω v, Fin.sum_univ_two]
    have hv0 : (0 : Fin 2).removeNth v 0 = v 1 := rfl
    have hv1 : (1 : Fin 2).removeNth v 0 = v 0 := rfl
    have h0 : (fun y ↦ ω_sm y ((0 : Fin 2).removeNth v)) = fun y ↦ π₀ y * v 1 1 :=
      funext fun y ↦ by dsimp only [ω_sm]; rw [planarOneForm_apply, hv0]; ring
    have h1 : (fun y ↦ ω_sm y ((1 : Fin 2).removeNth v)) = fun y ↦ π₀ y * v 0 1 :=
      funext fun y ↦ by dsimp only [ω_sm]; rw [planarOneForm_apply, hv1]; ring
    rw [h0, h1, (π₀.hasFDerivAt.mul_const (v 1 1)).fderiv,
      (π₀.hasFDerivAt.mul_const (v 0 1)).fderiv]
    dsimp only [dxdy]
    rw [coordWedgeForm_apply, Matrix.det_fin_two]
    simp [π₀]
    ring
  have hhas_univ (x : EuclideanSpace ℝ (Fin 2)) :
      HasFluxExtDerivAt Set.univ pointJumpPlanarOneForm dxdy x := by
    have h1 : HasFluxExtDerivAt Set.univ ω_sm dxdy x := by
      rw [← hdω_sm x]
      exact hasFluxExtDerivAt_of_continuousOn_of_differentiableAt hω_sm_cont.continuousOn
        (((differentiableAt_const (0 : ℝ)).smul_const _).add (π₀.differentiableAt.smul_const _))
    have h2 : HasFluxExtDerivAt Set.univ ω_pt 0 x :=
      (hasFluxExtDerivAt_zero_of_almostConstant_isClosed_isDimNull one_pos isOpen_univ
        isClosed_singleton hnull hbdd_pt hconst_pt x (mem_univ x)).1
    have h12 := h1.add h2
    rwa [← hω_eq, add_zero] at h12
  have hder_univ (x : EuclideanSpace ℝ (Fin 2)) :
      IsDerivableAt Set.univ pointJumpPlanarOneForm x ∧
        fluxExtDeriv Set.univ pointJumpPlanarOneForm x = dxdy :=
    ⟨(isDerivableAt_iff _ _ _).mpr ⟨dxdy, hhas_univ x⟩,
      (hhas_univ x).fluxExtDeriv_eq isOpen_univ (mem_univ x)⟩
  have hder_ioo (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ boxIooEuc unitSquareBox) :
      IsDerivableAt (boxIooEuc unitSquareBox) pointJumpPlanarOneForm x ∧
        fluxExtDeriv (boxIooEuc unitSquareBox) pointJumpPlanarOneForm x = dxdy :=
    ⟨(isDerivableAt_iff _ _ _).mpr ⟨dxdy, (hhas_univ x).mono (Set.subset_univ _)⟩,
      ((hhas_univ x).mono (Set.subset_univ _)).fluxExtDeriv_eq
        (isOpen_boxIooEuc unitSquareBox) hx⟩
  have hmvt := mean_value_theorem_forms unitSquareBox hfc fun x hx ↦ (hder_ioo x hx).1
  have hpos : 0 < boundaryBlockIntegral unitSquareBox pointJumpPlanarOneForm := by
    obtain ⟨ξ, hξ, hξ_eq⟩ := hmvt
    have hξ_val : fluxExtDeriv (boxIooEuc unitSquareBox) pointJumpPlanarOneForm ξ
        (EuclideanSpace.basisFun (Fin (1 + 1)) ℝ) = 1 := by
      rw [(hder_ioo ξ hξ).2]
      exact coordWedgeForm_basisFun_self (Fin.castLEOrderEmb (le_refl (1 + 1)))
    have hξ_pos :
        0 < (boxVolume unitSquareBox)⁻¹ *
          boundaryBlockIntegral unitSquareBox pointJumpPlanarOneForm := by
      rw [← hξ_eq, hξ_val]; exact zero_lt_one
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr (boxVolume_pos unitSquareBox))).mp hξ_pos
  have hc_id : (rectangleBlock unitSquareBox 0 0).toFun = id := funext planarRigidMotion_zero_zero
  let rect := rectangleBlock unitSquareBox 0 0
  have hfc_rect : IsFluxContinuousOn rect.box
      (formPullbackWithin (boxIccEuc rect.box) rect.toFun pointJumpPlanarOneForm) := by
    rw [rectangleBlock_box, isFluxContinuousOn_def]
    have hEq : EqOn (formPullbackWithin (boxIccEuc unitSquareBox) rect.toFun pointJumpPlanarOneForm)
        pointJumpPlanarOneForm (boxIccEuc unitSquareBox) := fun y hy ↦ by
      ext v
      dsimp only [rect]
      simp only [formPullbackWithin_apply, hc_id, id_eq,
        fderivWithin_id (uniqueDiffOn_boxIccEuc unitSquareBox y hy), ContinuousLinearMap.id_apply]
    intro h hh
    obtain ⟨hi, hc⟩ := (isFluxContinuousOn_def unitSquareBox pointJumpPlanarOneForm).mp hfc h hh
    refine ⟨fun y hy ↦ ?_, hc.congr fun y hy ↦ ?_⟩
    · have hle := (translatedBox_le_iff fun i ↦ (hh i).1).mpr
        fun i ↦ ⟨((mem_boxIccEuc.mp hy.1) i).1, hy.2 i⟩
      exact (boundaryBlockIntegral_congr (hEq.mono (boxIccEuc_le_iff.mpr hle))).1.mpr (hi y hy)
    · have hle := (translatedBox_le_iff fun i ↦ (hh i).1).mpr
        fun i ↦ ⟨((mem_boxIccEuc.mp hy.1) i).1, hy.2 i⟩
      exact (boundaryBlockIntegral_congr (hEq.mono (boxIccEuc_le_iff.mpr hle))).2
  have hη_int : SingularBlockIntegrable rect (fluxExtDeriv Set.univ pointJumpPlanarOneForm) := by
    rw [singularBlockIntegrable_def]
    have hfeq : fluxExtDeriv Set.univ pointJumpPlanarOneForm = fun _ ↦ dxdy :=
      funext fun x ↦ (hder_univ x).2
    rw [hfeq]
    exact blockFormIntegrable_of_continuousOn
      (continuousOn_formPullbackWithin continuousOn_const rect.mapsTo' rect.isC1'.continuousOn
        (rect.isC1'.continuousOn_fderivWithin (uniqueDiffOn_boxIccEuc rect.box)))
  have hst := (stokes_flux rect hfc_rect (fun x _ ↦ (hder_univ x).1) hη_int).2
  exact ⟨h0_ioo, hnot_cont0, hnot_contOn, hfc, hder_univ, hder_ioo, hpos, hmvt, hst⟩

end GreensTheorem

end Papers.arxiv_2510_00999

end
