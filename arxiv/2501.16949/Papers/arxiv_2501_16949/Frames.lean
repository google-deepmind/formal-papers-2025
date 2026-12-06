module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruchi and Lalit Kumar Vashisht, "Frames for source recovery from non-uniform dynamical samples",
arXiv:2501.16949v1 (2025), https://arxiv.org/abs/2501.16949, DOI 10.1142/S0219691325500456.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.SeipSamplingInterpolation.FrameSynthesis

/-!
# Hilbert Frame and Bessel Helpers

Hilbert-space frame and Bessel-sequence preliminaries for non-uniform dynamical sampling:

1. Optimal Bessel bounds (`IsOptimalBesselBound`) and sharp operator norms of analysis/synthesis
   operators (`‖hv.isBesselFamily.analysisCLM‖ = √β`, `‖hv.isBesselFamily.synthesisCLM‖ = √β`).
2. Dual frames (`IsDualFrame`), symmetry (`IsDualFrame.symm`), and canonical dual frames
   (`isDualFrame_dualFamily`).
3. Minimal `ℓ²`-norm identity for Hilbert frame expansions (`norm_sq_tsum_eq_dual_add_sub`,
   `tsum_norm_sq_eq_dual_add_sub_of_summable`, `tsum_enorm_sq_eq_dual_add_sub`), corresponding to
   Lemma 2.1.
4. Adjoint composition `adjoint_comp_isBesselFamily` and closed-subspace inclusion-adjoint
   projection identity `coe_subtypeL_adjoint_apply`.

## Main declarations

- `Papers.arxiv_2501_16949.IsOptimalBesselBound`,
  `Papers.arxiv_2501_16949.IsOptimalBesselBound.opNorm_analysisCLM_eq_sqrt`,
  `Papers.arxiv_2501_16949.IsOptimalBesselBound.opNorm_synthesisCLM_eq_sqrt`.
- `Papers.arxiv_2501_16949.IsDualFrame`, `Papers.arxiv_2501_16949.isDualFrame_dualFamily`,
  `Papers.arxiv_2501_16949.IsDualFrame.symm`.
- `Papers.arxiv_2501_16949.norm_sq_tsum_eq_dual_add_sub`,
  `Papers.arxiv_2501_16949.tsum_norm_sq_eq_dual_add_sub_of_summable`,
  `Papers.arxiv_2501_16949.tsum_enorm_sq_eq_dual_add_sub`.
- `Papers.arxiv_2501_16949.adjoint_comp_isBesselFamily`,
  `Papers.arxiv_2501_16949.coe_subtypeL_adjoint_apply`.

## Source correspondence

From `main.tex` (`arXiv:2501.16949v1`, Section 2.1, ll. 90–130):

- Eq. (2.1): `InnerProductSpace.IsHilbertFrame`, `InnerProductSpace.IsTightFrame`,
  `InnerProductSpace.IsParsevalFrame`, `InnerProductSpace.IsBesselFamily`,
  `Papers.arxiv_2501_16949.IsOptimalBesselBound`.
- Lemma 2.1 (ll. 114–119): `tsum_enorm_sq_eq_dual_add_sub` (extended-real
  `ℝ≥0∞` identity with no summability hypothesis on `c`), `norm_sq_tsum_eq_dual_add_sub`,
  `tsum_norm_sq_eq_dual_add_sub_of_summable` (with explicit `ℓ²`-summability of coefficients).
- Eq. (2.2) (ll. 121–127): `IsDualFrame`, `isDualFrame_dualFamily`, `IsDualFrame.symm`.

## Formalization Notes

None.
-/

public noncomputable section

open InnerProductSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_16949

private lemma tsum_norm_sq_eq_norm_sq_lp {𝕜 ι : Type*} [RCLike 𝕜]
    (c : lp (fun _ : ι ↦ 𝕜) 2) : (∑' k, ‖c k‖ ^ 2) = ‖c‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) c
  rw [h2] at h
  simpa [Real.rpow_two] using h.symm

private lemma norm_add_sq_le_two_mul {E : Type*} [SeminormedAddGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
  calc ‖x + y‖ ^ 2
      ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
    _ ≤ (‖x‖ + ‖y‖) ^ 2 + (‖x‖ - ‖y‖) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by ring

private lemma tsum_enorm_sq_of_summable {𝕜 ι : Type*} [RCLike 𝕜] {u : ι → 𝕜}
    (hu : Summable (fun k ↦ ‖u k‖ ^ 2)) :
    (∑' k : ι, ‖u k‖ₑ ^ 2) = ENNReal.ofReal (∑' k : ι, ‖u k‖ ^ 2) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hu]
  refine tsum_congr fun k ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]

private lemma tsum_enorm_sq_of_not_summable {𝕜 ι : Type*} [RCLike 𝕜] {u : ι → 𝕜}
    (hu : ¬ Summable (fun k ↦ ‖u k‖ ^ 2)) :
    (∑' k : ι, ‖u k‖ₑ ^ 2) = ⊤ := by
  have hnn : ¬ Summable (fun k ↦ ‖u k‖₊ ^ 2) := by
    rw [← NNReal.summable_coe]
    simpa [NNReal.coe_pow, coe_nnNorm] using hu
  have hterm : ∀ k : ι, ‖u k‖ₑ ^ 2 = ((‖u k‖₊ ^ 2 : NNReal) : ℝ≥0∞) := fun k ↦ by
    rw [eNorm_eq_nnNorm, ENNReal.coe_pow]
  simp_rw [hterm]
  exact not_ne_iff.mp (mt ENNReal.tsum_coe_ne_top_iff_summable.mp hnn)

section FrameHelpers

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- `v : ι → H` has optimal Bessel bound `β` over `𝕜` if `v` is a `β`-Bessel family and
`β ≤ β'` for every Bessel bound `β'` of `v`. -/
@[expose, nolint defsWithUnderscore] def IsOptimalBesselBound (v : ι → H) (β : ℝ) : Prop :=
  IsBesselFamily 𝕜 v β ∧ ∀ β', IsBesselFamily 𝕜 v β' → β ≤ β'

variable (𝕜) in
/-- Definitional equation for `IsOptimalBesselBound`. -/
theorem isOptimalBesselBound_def (v : ι → H) (β : ℝ) :
    IsOptimalBesselBound 𝕜 v β =
      (IsBesselFamily 𝕜 v β ∧ ∀ β', IsBesselFamily 𝕜 v β' → β ≤ β') := rfl

/-- Characterization of `IsOptimalBesselBound`. -/
@[grind =] theorem isOptimalBesselBound_iff {v : ι → H} {β : ℝ} :
    IsOptimalBesselBound 𝕜 v β ↔
      IsBesselFamily 𝕜 v β ∧ ∀ β', IsBesselFamily 𝕜 v β' → β ≤ β' := Iff.rfl

/-- Extract the underlying `IsBesselFamily` witness from `IsOptimalBesselBound`. -/
theorem IsOptimalBesselBound.isBesselFamily {v : ι → H} {β : ℝ}
    (hv : IsOptimalBesselBound 𝕜 v β) : IsBesselFamily 𝕜 v β := hv.1

/-- Nonnegativity of an optimal Bessel bound. -/
theorem IsOptimalBesselBound.nonneg {v : ι → H} {β : ℝ}
    (hv : IsOptimalBesselBound 𝕜 v β) : 0 ≤ β := hv.1.nonneg

/-- Minimality of an optimal Bessel bound among all Bessel bounds of `v`. -/
theorem IsOptimalBesselBound.le_of_isBesselFamily {v : ι → H} {β β' : ℝ}
    (hv : IsOptimalBesselBound 𝕜 v β) (hβ' : IsBesselFamily 𝕜 v β') : β ≤ β' := hv.2 β' hβ'

/-- If `v` has optimal Bessel bound `β`, then its analysis operator has operator norm `√β`. -/
theorem IsOptimalBesselBound.opNorm_analysisCLM_eq_sqrt {v : ι → H} {β : ℝ}
    (hv : IsOptimalBesselBound 𝕜 v β) :
    ‖hv.isBesselFamily.analysisCLM‖ = √β := by
  refine le_antisymm hv.isBesselFamily.norm_analysisCLM_le ?_
  have hb : IsBesselFamily 𝕜 v (‖hv.isBesselFamily.analysisCLM‖ ^ 2) := by
    refine isBesselFamily_iff.mpr ⟨sq_nonneg _, fun x ↦ ⟨hv.isBesselFamily.summable x, ?_⟩⟩
    rw [← hv.isBesselFamily.norm_analysisCLM_apply_sq x, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hv.isBesselFamily.analysisCLM.le_opNorm x) 2
  have hle : β ≤ ‖hv.isBesselFamily.analysisCLM‖ ^ 2 := hv.le_of_isBesselFamily hb
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hle

/-- If `v` has optimal Bessel bound `β` in a complete Hilbert space, then its synthesis operator
has operator norm `√β`. -/
theorem IsOptimalBesselBound.opNorm_synthesisCLM_eq_sqrt [CompleteSpace H] {v : ι → H} {β : ℝ}
    (hv : IsOptimalBesselBound 𝕜 v β) :
    ‖hv.isBesselFamily.synthesisCLM‖ = √β := by
  rw [hv.isBesselFamily.synthesisCLM_def, LinearIsometryEquiv.norm_map,
    hv.opNorm_analysisCLM_eq_sqrt]

variable (𝕜) in
/-- `g : ι → H` is a dual frame of `v : ι → H` over `𝕜` if both `v` and `g` are Hilbert frames
for `H` and every `f : H` admits the unconditional reconstruction
`HasSum (fun k ↦ ⟪g k, f⟫_𝕜 • v k) f`. -/
@[expose, nolint defsWithUnderscore] def IsDualFrame (v g : ι → H) : Prop :=
  (∃ A B, IsHilbertFrame 𝕜 v A B) ∧ (∃ A' B', IsHilbertFrame 𝕜 g A' B') ∧
    ∀ f : H, HasSum (fun k ↦ ⟪g k, f⟫_𝕜 • v k) f

variable (𝕜) in
/-- Definitional equation for `IsDualFrame`. -/
theorem isDualFrame_def (v g : ι → H) :
    IsDualFrame 𝕜 v g =
      ((∃ A B, IsHilbertFrame 𝕜 v A B) ∧ (∃ A' B', IsHilbertFrame 𝕜 g A' B') ∧
        ∀ f : H, HasSum (fun k ↦ ⟪g k, f⟫_𝕜 • v k) f) := rfl

/-- Characterization of `IsDualFrame`. -/
@[grind =] theorem isDualFrame_iff {v g : ι → H} :
    IsDualFrame 𝕜 v g ↔
      (∃ A B, IsHilbertFrame 𝕜 v A B) ∧ (∃ A' B', IsHilbertFrame 𝕜 g A' B') ∧
        ∀ f : H, HasSum (fun k ↦ ⟪g k, f⟫_𝕜 • v k) f := Iff.rfl

/-- First frame witness from `IsDualFrame 𝕜 v g`. -/
theorem IsDualFrame.isHilbertFrame_left {v g : ι → H} (hd : IsDualFrame 𝕜 v g) :
    ∃ A B, IsHilbertFrame 𝕜 v A B := hd.1

/-- Second frame witness from `IsDualFrame 𝕜 v g`. -/
theorem IsDualFrame.isHilbertFrame_right {v g : ι → H} (hd : IsDualFrame 𝕜 v g) :
    ∃ A' B', IsHilbertFrame 𝕜 g A' B' := hd.2.1

/-- Unconditional dual-frame reconstruction identity `HasSum (fun k ↦ ⟪g k, f⟫_𝕜 • v k) f`. -/
theorem IsDualFrame.hasSum {v g : ι → H} (hd : IsDualFrame 𝕜 v g) (f : H) :
    HasSum (fun k ↦ ⟪g k, f⟫_𝕜 • v k) f := hd.2.2 f

/-- The canonical dual family `hf.dualFamily` is a dual frame of `v`. -/
theorem isDualFrame_dualFamily [CompleteSpace H] {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) :
    IsDualFrame 𝕜 v hf.dualFamily :=
  ⟨⟨A, B, hf⟩, ⟨B⁻¹, A⁻¹, hf.isHilbertFrame_dualFamily⟩, hf.hasSum_inner_dualFamily_smul⟩

/-- Dual frames are symmetric in a complete Hilbert space: if `g` is a dual frame of `v`, then
`v` is a dual frame of `g`. -/
theorem IsDualFrame.symm [CompleteSpace H] {v g : ι → H} (hd : IsDualFrame 𝕜 v g) :
    IsDualFrame 𝕜 g v := by
  obtain ⟨⟨_, _, hv⟩, ⟨_, _, hg⟩, hrec⟩ := hd
  refine ⟨⟨_, _, hg⟩, ⟨_, _, hv⟩, fun f ↦ ?_⟩
  have hcomp : hv.isBesselFamily.synthesisCLM.comp hg.isBesselFamily.analysisCLM =
      ContinuousLinearMap.id 𝕜 H := by
    ext x
    exact (hv.isBesselFamily.hasSum_synthesisCLM (hg.isBesselFamily.analysisCLM x)).unique
      (by simpa [IsBesselFamily.analysisCLM_apply] using hrec x)
  have hadj := congrArg ContinuousLinearMap.adjoint hcomp
  rw [ContinuousLinearMap.adjoint_comp, hv.isBesselFamily.adjoint_synthesisCLM,
    ← hg.isBesselFamily.synthesisCLM_def, ContinuousLinearMap.adjoint_id] at hadj
  have hfx : hg.isBesselFamily.synthesisCLM (hv.isBesselFamily.analysisCLM f) = f :=
    DFunLike.congr_fun hadj f
  simpa [IsBesselFamily.analysisCLM_apply, hfx] using
    hg.isBesselFamily.hasSum_synthesisCLM (hv.isBesselFamily.analysisCLM f)

/-- Minimal `ℓ²`-norm identity for frame expansions: if `hf : IsHilbertFrame 𝕜 v A B`
and `c : ℓ²(ι, 𝕜)` satisfies `HasSum (fun k ↦ c k • v k) f`, then
`∑' k, ‖c k‖ ^ 2 = ∑' k, ‖⟪hf.dualFamily k, f⟫_𝕜‖ ^ 2 +`
`∑' k, ‖c k - ⟪hf.dualFamily k, f⟫_𝕜‖ ^ 2`. -/
theorem norm_sq_tsum_eq_dual_add_sub [CompleteSpace H] {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) {f : H} {c : lp (fun _ : ι ↦ 𝕜) 2}
    (hc : HasSum (fun k ↦ c k • v k) f) :
    (∑' k, ‖c k‖ ^ 2) = (∑' k, ‖⟪hf.dualFamily k, f⟫_𝕜‖ ^ 2) +
      (∑' k, ‖c k - ⟪hf.dualFamily k, f⟫_𝕜‖ ^ 2) := by
  have hsyn : hf.isBesselFamily.synthesisCLM c = f :=
    (hf.isBesselFamily.hasSum_synthesisCLM c).unique hc
  have hpyth := hf.norm_sq_eq_add_norm_sub_dual_sq hsyn
  let d := hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM f
  have hd : ∀ k, d k = ⟪hf.dualFamily k, f⟫_𝕜 := fun k ↦
    hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM_apply f k
  rw [tsum_norm_sq_eq_norm_sq_lp c, hpyth, ← tsum_norm_sq_eq_norm_sq_lp d,
    ← tsum_norm_sq_eq_norm_sq_lp (c - d)]
  congr 1
  · exact tsum_congr fun k ↦ by rw [hd k]
  · exact tsum_congr fun k ↦ by simp [hd k]

/-- Minimal `ℓ²`-norm identity for frame expansions given an `ℓ²`-summable coefficient family
`c : ι → 𝕜`. -/
theorem tsum_norm_sq_eq_dual_add_sub_of_summable [CompleteSpace H] {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) {f : H} {c : ι → 𝕜}
    (hsum : Summable (fun k ↦ ‖c k‖ ^ 2)) (hc : HasSum (fun k ↦ c k • v k) f) :
    (∑' k, ‖c k‖ ^ 2) = (∑' k, ‖⟪hf.dualFamily k, f⟫_𝕜‖ ^ 2) +
      (∑' k, ‖c k - ⟪hf.dualFamily k, f⟫_𝕜‖ ^ 2) := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hmem : Memℓp c 2 := memℓp_gen (by simpa [h2, Real.rpow_two] using hsum)
  exact norm_sq_tsum_eq_dual_add_sub hf (c := ⟨c, hmem⟩) hc

/-- Extended-real (`ℝ≥0∞`) minimal `ℓ²`-norm identity for frame expansions, requiring no
summability hypothesis on the coefficient family `c : ι → 𝕜`. -/
theorem tsum_enorm_sq_eq_dual_add_sub [CompleteSpace H] {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) {f : H} {c : ι → 𝕜}
    (hc : HasSum (fun k ↦ c k • v k) f) :
    (∑' k : ι, ‖c k‖ₑ ^ 2) = (∑' k : ι, ‖⟪hf.dualFamily k, f⟫_𝕜‖ₑ ^ 2) +
      (∑' k : ι, ‖c k - ⟪hf.dualFamily k, f⟫_𝕜‖ₑ ^ 2) := by
  let d : ι → 𝕜 := fun k ↦ ⟪hf.dualFamily k, f⟫_𝕜
  have hd_sum : Summable (fun k ↦ ‖d k‖ ^ 2) :=
    hf.isHilbertFrame_dualFamily.isBesselFamily.summable f
  by_cases hsum : Summable (fun k ↦ ‖c k‖ ^ 2)
  · have hsub_sum : Summable (fun k ↦ ‖c k - d k‖ ^ 2) :=
      ((hsum.add hd_sum).mul_left 2).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ by
        simpa [sub_eq_add_neg, norm_neg] using norm_add_sq_le_two_mul (c k) (-d k)
    rw [tsum_enorm_sq_of_summable hsum, tsum_enorm_sq_of_summable hd_sum,
      tsum_enorm_sq_of_summable hsub_sum,
      ← ENNReal.ofReal_add (tsum_nonneg fun _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _),
      tsum_norm_sq_eq_dual_add_sub_of_summable hf hsum hc]
  · have hsub_not : ¬ Summable (fun k ↦ ‖c k - d k‖ ^ 2) := fun hsub ↦ hsum <|
      ((hsub.add hd_sum).mul_left 2).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ by
        simpa [sub_add_cancel] using norm_add_sq_le_two_mul (c k - d k) (d k)
    rw [tsum_enorm_sq_of_not_summable hsum, tsum_enorm_sq_of_not_summable hsub_not, add_top]

/-- Composing a `β`-Bessel family `g : ι → H` with `T.adjoint` (for `T : E →L[𝕜] H`) yields a
`(β * ‖T‖ ^ 2)`-Bessel family in `E`. -/
theorem adjoint_comp_isBesselFamily
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] [CompleteSpace H]
    {g : ι → H} {β : ℝ} (hg : IsBesselFamily 𝕜 g β) (T : E →L[𝕜] H) :
    IsBesselFamily 𝕜 (fun i ↦ T.adjoint (g i)) (β * ‖T‖ ^ 2) := by
  refine isBesselFamily_iff.mpr ⟨mul_nonneg hg.nonneg (sq_nonneg _), fun x ↦ ?_⟩
  have hinner : ∀ i : ι, ⟪T.adjoint (g i), x⟫_𝕜 = ⟪g i, T x⟫_𝕜 := fun i ↦
    T.adjoint_inner_left x (g i)
  simp_rw [hinner]
  refine ⟨hg.summable (T x), (hg.tsum_le (T x)).trans ?_⟩
  have hnorm : ‖T x‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x) 2
  calc β * ‖T x‖ ^ 2 ≤ β * (‖T‖ ^ 2 * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm hg.nonneg
    _ = β * ‖T‖ ^ 2 * ‖x‖ ^ 2 := by ring

/-- Coercion of `(W.subtypeL).adjoint x : W` to `H` equals `W.starProjection x`. -/
theorem coe_subtypeL_adjoint_apply [CompleteSpace H] (W : Submodule 𝕜 H) [CompleteSpace W]
    (x : H) : ((W.subtypeL).adjoint x : H) = W.starProjection x := by
  rw [W.adjoint_subtypeL, Submodule.coe_orthogonalProjectionOnto_apply]

end FrameHelpers

end Papers.arxiv_2501_16949
