module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Deepshikha and Aniruddha Samanta, "On spectrally optimal duals for r-erasures of frames generated
by graphs", arXiv:2507.20347v1, https://arxiv.org/abs/2507.20347. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.DualFrameErasure.DualFrame
public import PaperLib.Analysis.InnerProductSpace.ErasureOperator

/-!
# Dual Frames, Erasure Error Operators, and Spectrally Optimal Duals

Foundational finite-frame theory on complex Hilbert spaces for spectrally optimal dual frames
under `r`-erasures: general dual frames and their affine parameterization around the canonical dual,
unitary equivalence of frames and its preservation of frame operators and canonical duals, erasure
error operators, operator spectral radius, minimax erasure spectral radius, recursive
spectrally optimal dual (`SOD^r`) frames, the closed-form 1-erasure spectral radius formula, and
invariance under unitary equivalence.

## Main declarations

* `Papers.arxiv_2507_20347.canonicalDual_eq_ringInverse_frameOp`: pointwise formula
  `S_Φ⁻¹ (Φ i)` for the canonical dual of a frame.
* `Papers.arxiv_2507_20347.IsDualFrame`, `Papers.arxiv_2507_20347.dualFrameSet`,
  `Papers.arxiv_2507_20347.isDualFrame_of_forall_sum_eq`,
  `Papers.arxiv_2507_20347.IsFrame.isDualFrame_canonicalDual`,
  `Papers.arxiv_2507_20347.IsFrame.isDualFrame_iff_exists_sum_eq`: dual frames and affine
  characterization.
* `Papers.arxiv_2507_20347.UnitaryEquiv`, `Papers.arxiv_2507_20347.UnitaryEquiv.frameOp_eq`,
  `Papers.arxiv_2507_20347.UnitaryEquiv.canonicalDual_apply`: unitary equivalence of families and
  canonical dual equivariance.
* `Papers.arxiv_2507_20347.erasureOp`, `Papers.arxiv_2507_20347.clmSpectralRadius`,
  `Papers.arxiv_2507_20347.erasureSpectralRadius`,
  `Papers.arxiv_2507_20347.minErasureSpectralRadius`: erasure error operators and worst-case /
  minimax spectral radii.
* `Papers.arxiv_2507_20347.IsSODFrame`: recursive definition of spectrally optimal dual frames for
  `r`-erasures.
* `Papers.arxiv_2507_20347.clmSpectralRadius_smulRight`,
  `Papers.arxiv_2507_20347.erasureSpectralRadius_one_eq`,
  `Papers.arxiv_2507_20347.erasureSpectralRadius_one_eq_sSup`: rank-one spectral radius and
  1-erasure formula.
* `Papers.arxiv_2507_20347.UnitaryEquiv.erasureOp_canonicalDual_eq`,
  `Papers.arxiv_2507_20347.UnitaryEquiv.erasureSpectralRadius_canonicalDual_eq`,
  `Papers.arxiv_2507_20347.UnitaryEquiv.isDualFrame_comp_iff`,
  `Papers.arxiv_2507_20347.UnitaryEquiv.erasureSpectralRadius_comp_eq`,
  `Papers.arxiv_2507_20347.UnitaryEquiv.minErasureSpectralRadius_eq`,
  `Papers.arxiv_2507_20347.UnitaryEquiv.isSODFrame_comp_iff`: unitary invariance of erasure
  spectral radii and optimal duals.

## Source correspondence

Formalizes the preliminaries (Remark 2.1, `main.tex:55-73`) and unitary-invariance theorem
(Theorem 3.1, `main.tex:154-179`) of `arXiv:2507.20347v1`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2507_20347

open FiniteFrame

/-! ### Canonical Dual Inverse Formula -/

section CanonicalDualInverse

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Fintype ι]

/-- For a finite frame `Φ`, the canonical dual frame vectors equal `(Ring.inverse (frameOp ℂ Φ))`
applied to `Φ i`. -/
theorem canonicalDual_eq_ringInverse_frameOp {Φ : ι → E} (hΦ : IsFrame ℂ Φ) (i : ι) :
    canonicalDual ℂ Φ i = (Ring.inverse (frameOp ℂ Φ)) (Φ i) := by
  have hsp : IsStrictlyPositive (frameOp ℂ Φ) :=
    isFrame_iff_isStrictlyPositive_frameOp.mp hΦ
  rw [canonicalDual_apply, ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv hsp]

end CanonicalDualInverse

/-! ### Dual Frames and Affine Parameterization -/

section DualFrames

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]

/-- A finite family `Ψ : ι → E` is a dual frame of `Φ : ι → E` if both mixed reconstruction
identities `∑ i, ⟪Φ i, f⟫_ℂ • Ψ i = f` and `∑ i, ⟪Ψ i, f⟫_ℂ • Φ i = f` hold for all `f : E`
(which automatically implies `Ψ` is a frame via `PaperLib.FiniteFrame.IsDual.isFrame_right`). -/
abbrev IsDualFrame (Φ Ψ : ι → E) : Prop :=
  PaperLib.FiniteFrame.IsDual ℂ Φ Ψ

/-- Definitional equation for `IsDualFrame`. -/
theorem isDualFrame_def (Φ Ψ : ι → E) :
    IsDualFrame Φ Ψ =
      ((∀ f : E, ∑ i, ⟪Φ i, f⟫_ℂ • Ψ i = f) ∧
        (∀ f : E, ∑ i, ⟪Ψ i, f⟫_ℂ • Φ i = f)) := rfl

/-- Equivalent characterization of `IsDualFrame`. -/
@[grind =]
theorem isDualFrame_iff {Φ Ψ : ι → E} :
    IsDualFrame Φ Ψ ↔
      (∀ f : E, ∑ i, ⟪Φ i, f⟫_ℂ • Ψ i = f) ∧
        (∀ f : E, ∑ i, ⟪Ψ i, f⟫_ℂ • Φ i = f) := Iff.rfl

/-- A dual frame `Ψ` of `Φ` is a finite frame. -/
theorem IsDualFrame.isFrame {Φ Ψ : ι → E} (h : IsDualFrame Φ Ψ) : IsFrame ℂ Ψ :=
  PaperLib.FiniteFrame.IsDual.isFrame_right h

/-- First mixed reconstruction formula `∑ i, ⟪Φ i, f⟫_ℂ • Ψ i = f` for a dual pair `(Φ, Ψ)`. -/
theorem IsDualFrame.sum_inner_smul {Φ Ψ : ι → E} (h : IsDualFrame Φ Ψ) (f : E) :
    ∑ i, ⟪Φ i, f⟫_ℂ • Ψ i = f := h.sum_inner_smul_right f

/-- Second mixed reconstruction formula `∑ i, ⟪Ψ i, f⟫_ℂ • Φ i = f` for a dual pair `(Φ, Ψ)`. -/
theorem IsDualFrame.sum_dual_inner_smul {Φ Ψ : ι → E} (h : IsDualFrame Φ Ψ) (f : E) :
    ∑ i, ⟪Ψ i, f⟫_ℂ • Φ i = f := h.sum_inner_smul_left f

/-- If `Φ` is a finite frame and `∑ i, ⟪Ψ i, f⟫_ℂ • Φ i = f` holds for all `f : E`, then `Ψ` is
automatically a dual frame of `Φ`. -/
theorem isDualFrame_of_forall_sum_eq {Φ Ψ : ι → E} (_hΦ : IsFrame ℂ Φ)
    (hsum : ∀ f : E, ∑ i, ⟪Ψ i, f⟫_ℂ • Φ i = f) : IsDualFrame Φ Ψ :=
  PaperLib.FiniteFrame.isDual_iff_forall_sum_inner_smul_left.mpr hsum

/-- Duality of frames is symmetric: if `Ψ` is a dual frame of `Φ`, then `Φ` is a dual frame of
`Ψ`. -/
theorem IsDualFrame.symm {Φ Ψ : ι → E} (h : IsDualFrame Φ Ψ) : IsDualFrame Ψ Φ :=
  PaperLib.FiniteFrame.IsDual.symm h

/-- The set of all dual frames of a finite family `Φ : ι → E`. -/
def dualFrameSet (Φ : ι → E) : Set (ι → E) := {Ψ | IsDualFrame Φ Ψ}

/-- Definitional equation for `dualFrameSet`. -/
theorem dualFrameSet_def (Φ : ι → E) : dualFrameSet Φ = {Ψ | IsDualFrame Φ Ψ} := by
  unfold dualFrameSet; rfl

/-- Membership in `dualFrameSet Φ` is equivalent to `IsDualFrame Φ Ψ`. -/
@[simp, grind =]
theorem mem_dualFrameSet_iff {Φ Ψ : ι → E} : Ψ ∈ dualFrameSet Φ ↔ IsDualFrame Φ Ψ := by
  unfold dualFrameSet; exact Iff.rfl

section CompleteDualFrames

variable [CompleteSpace E]

/-- The canonical dual frame of a finite frame `Φ` is a dual frame of `Φ`. -/
theorem IsFrame.isDualFrame_canonicalDual {Φ : ι → E} (hΦ : IsFrame ℂ Φ) :
    IsDualFrame Φ (canonicalDual ℂ Φ) :=
  PaperLib.FiniteFrame.IsFrame.isDual_canonicalDual hΦ

/-- Adding a perturbation `μ` satisfying `∑ i, ⟪μ i, f⟫_ℂ • Φ i = 0` for all `f : E` to the
canonical dual of a frame `Φ` yields a dual frame of `Φ`. -/
theorem IsFrame.isDualFrame_of_add {Φ μ : ι → E} (hΦ : IsFrame ℂ Φ)
    (hμ : ∀ f : E, ∑ i, ⟪μ i, f⟫_ℂ • Φ i = 0) :
    IsDualFrame Φ (fun i ↦ canonicalDual ℂ Φ i + μ i) :=
  (PaperLib.FiniteFrame.IsFrame.isDual_canonicalDual_add_iff_left hΦ).mpr hμ

/-- For any dual frame `Ψ` of `Φ`, the difference `μ i = Ψ i - canonicalDual ℂ Φ i` satisfies
`∑ i, ⟪μ i, f⟫_ℂ • Φ i = 0` for all `f : E`. -/
theorem IsDualFrame.sum_sub_canonicalDual_eq_zero {Φ Ψ : ι → E} (h : IsDualFrame Φ Ψ) (f : E) :
    ∑ i, ⟪Ψ i - canonicalDual ℂ Φ i, f⟫_ℂ • Φ i = 0 :=
  ((PaperLib.FiniteFrame.IsFrame.isDual_iff_sub_canonicalDual_left h.symm.isFrame).mp h) f

/-- Characterization of all dual frames of a finite frame `Φ`: `Ψ` is a dual frame of `Φ` if and
only if `Ψ = canonicalDual ℂ Φ + μ` for some `μ : ι → E` satisfying
`∀ f : E, ∑ i, ⟪μ i, f⟫_ℂ • Φ i = 0`. -/
theorem IsFrame.isDualFrame_iff_exists_sum_eq {Φ Ψ : ι → E} (hΦ : IsFrame ℂ Φ) :
    IsDualFrame Φ Ψ ↔
      ∃ μ : ι → E, (∀ i, Ψ i = canonicalDual ℂ Φ i + μ i) ∧
        (∀ f : E, ∑ i, ⟪μ i, f⟫_ℂ • Φ i = 0) := by
  refine ⟨fun h ↦ ⟨fun i ↦ Ψ i - canonicalDual ℂ Φ i, fun i ↦ ?_, ?_⟩,
    fun ⟨μ, hΨ, hμ⟩ ↦ ?_⟩
  · exact (add_sub_cancel _ _).symm
  · exact h.sum_sub_canonicalDual_eq_zero
  · have heq : Ψ = fun i ↦ canonicalDual ℂ Φ i + μ i := funext hΨ
    rw [heq]
    exact IsFrame.isDualFrame_of_add hΦ hμ

end CompleteDualFrames

end DualFrames

/-! ### Unitary Equivalence of Frames -/

section UnitaryEquiv

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Two finite families `Φ, Ψ : ι → E` are unitarily equivalent if there exists a unitary operator
`U : unitary (E →L[ℂ] E)` mapping `Φ i` to `Ψ i` for all `i : ι`. -/
def UnitaryEquiv (Φ Ψ : ι → E) : Prop :=
  ∃ U : unitary (E →L[ℂ] E), ∀ i : ι, (U : E →L[ℂ] E) (Φ i) = Ψ i

/-- Definitional equation for `UnitaryEquiv`. -/
theorem unitaryEquiv_def (Φ Ψ : ι → E) :
    UnitaryEquiv Φ Ψ = (∃ U : unitary (E →L[ℂ] E), ∀ i : ι, (U : E →L[ℂ] E) (Φ i) = Ψ i) := by
  unfold UnitaryEquiv; rfl

/-- Equivalent characterization of `UnitaryEquiv`. -/
@[simp, grind =]
theorem unitaryEquiv_iff {Φ Ψ : ι → E} :
    UnitaryEquiv Φ Ψ ↔ ∃ U : unitary (E →L[ℂ] E), ∀ i : ι, (U : E →L[ℂ] E) (Φ i) = Ψ i := by
  unfold UnitaryEquiv; exact Iff.rfl

/-- Unitary equivalence is reflexive. -/
theorem UnitaryEquiv.refl (Φ : ι → E) : UnitaryEquiv Φ Φ :=
  ⟨1, fun _ ↦ rfl⟩

/-- Unitary equivalence is symmetric. -/
theorem UnitaryEquiv.symm {Φ Ψ : ι → E} (h : UnitaryEquiv Φ Ψ) : UnitaryEquiv Ψ Φ := by
  obtain ⟨U, hU⟩ := h
  refine ⟨star U, fun i ↦ ?_⟩
  rw [← hU i]
  have hmul : ((star U : unitary (E →L[ℂ] E)) : E →L[ℂ] E) * (U : E →L[ℂ] E) = 1 :=
    Unitary.coe_star_mul_self U
  exact DFunLike.congr_fun hmul (Φ i)

/-- Unitary equivalence is transitive. -/
theorem UnitaryEquiv.trans {Φ Ψ Θ : ι → E} (h₁ : UnitaryEquiv Φ Ψ) (h₂ : UnitaryEquiv Ψ Θ) :
    UnitaryEquiv Φ Θ := by
  obtain ⟨U, hU⟩ := h₁
  obtain ⟨V, hV⟩ := h₂
  refine ⟨V * U, fun i ↦ ?_⟩
  change (V : E →L[ℂ] E) ((U : E →L[ℂ] E) (Φ i)) = Θ i
  rw [hU i, hV i]

section FintypeUnitary

variable [Fintype ι]

private lemma isFrame_of_unitaryEquiv {Φ Ψ : ι → E} (h : UnitaryEquiv Φ Ψ) (hΦ : IsFrame ℂ Φ) :
    IsFrame ℂ Ψ := by
  obtain ⟨U, hU⟩ := h
  obtain ⟨A, B, hAB⟩ := hΦ
  refine ⟨A, B, hAB.pos_lower, hAB.lower_le_upper, fun x ↦ ?_⟩
  have hsum : ∑ i, ‖⟪Ψ i, x⟫_ℂ‖ ^ 2 =
      ∑ i, ‖⟪Φ i, ((star U : unitary (E →L[ℂ] E)) : E →L[ℂ] E) x⟫_ℂ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hux : (U : E →L[ℂ] E) (((star U : unitary (E →L[ℂ] E)) : E →L[ℂ] E) x) = x :=
      DFunLike.congr_fun (Unitary.coe_mul_star_self U) x
    rw [← hU i]
    conv_lhs => rw [← hux]
    rw [Unitary.inner_map_map U (Φ i)]
  have hnorm : ‖((star U : unitary (E →L[ℂ] E)) : E →L[ℂ] E) x‖ = ‖x‖ :=
    Unitary.norm_map (star U) x
  rw [hsum, ← hnorm]
  exact hAB.2.2 _

/-- Unitarily equivalent families share the finite frame property. -/
theorem UnitaryEquiv.isFrame_iff {Φ Ψ : ι → E} (h : UnitaryEquiv Φ Ψ) :
    IsFrame ℂ Φ ↔ IsFrame ℂ Ψ :=
  ⟨isFrame_of_unitaryEquiv h, isFrame_of_unitaryEquiv h.symm⟩

/-- Transformation of the frame operator under a unitary equivalence:
`frameOp ℂ Ψ = U ∘L frameOp ℂ Φ ∘L U†`. -/
theorem UnitaryEquiv.frameOp_eq {Φ Ψ : ι → E} (U : unitary (E →L[ℂ] E))
    (hU : ∀ i : ι, (U : E →L[ℂ] E) (Φ i) = Ψ i) :
    frameOp ℂ Ψ = (U : E →L[ℂ] E) ∘L frameOp ℂ Φ ∘L (U : E →L[ℂ] E).adjoint := by
  have hΨ : Ψ = fun i ↦ (U : E →L[ℂ] E) (Φ i) := (funext hU).symm
  rw [hΨ, frameOp_map_clm]

/-- Equivariance of the canonical dual frame under a unitary operator:
`canonicalDual ℂ Ψ i = U (canonicalDual ℂ Φ i)`. -/
theorem UnitaryEquiv.canonicalDual_apply {Φ Ψ : ι → E} (hΦ : IsFrame ℂ Φ)
    (U : unitary (E →L[ℂ] E)) (hU : ∀ i : ι, (U : E →L[ℂ] E) (Φ i) = Ψ i) (i : ι) :
    canonicalDual ℂ Ψ i = (U : E →L[ℂ] E) (canonicalDual ℂ Φ i) := by
  have hΨ : IsFrame ℂ Ψ := (UnitaryEquiv.isFrame_iff ⟨U, hU⟩).mp hΦ
  have hspΦ : IsStrictlyPositive (frameOp ℂ Φ) := isFrame_iff_isStrictlyPositive_frameOp.mp hΦ
  have hspΨ : IsStrictlyPositive (frameOp ℂ Ψ) := isFrame_iff_isStrictlyPositive_frameOp.mp hΨ
  let u : E →L[ℂ] E := (U : E →L[ℂ] E)
  have hu_star : u.adjoint * u = 1 := by
    simpa [u, ContinuousLinearMap.star_eq_adjoint] using Unitary.coe_star_mul_self U
  have hu_mul : u * u.adjoint = 1 := by
    simpa [u, ContinuousLinearMap.star_eq_adjoint] using Unitary.coe_mul_star_self U
  let R : E →L[ℂ] E := u ∘L (frameOp ℂ Φ).invSqrt ∘L u.adjoint
  have hR_nonneg : 0 ≤ R := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨(ContinuousLinearMap.isSelfAdjoint_invSqrt (frameOp ℂ Φ)).conj_adjoint u, fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (ContinuousLinearMap.invSqrt_nonneg (frameOp ℂ Φ))).re_inner_nonneg_left (u.adjoint x)
  have hR_eq : R ∘L frameOp ℂ Ψ ∘L R = 1 := by
    have hSΨ : frameOp ℂ Ψ = u ∘L frameOp ℂ Φ ∘L u.adjoint := UnitaryEquiv.frameOp_eq U hU
    calc R ∘L frameOp ℂ Ψ ∘L R
        = (u ∘L (frameOp ℂ Φ).invSqrt ∘L u.adjoint) ∘L (u ∘L frameOp ℂ Φ ∘L u.adjoint) ∘L
            (u ∘L (frameOp ℂ Φ).invSqrt ∘L u.adjoint) := by rw [hSΨ]
      _ = u * ((frameOp ℂ Φ).invSqrt * (u.adjoint * u) * frameOp ℂ Φ * (u.adjoint * u) *
            (frameOp ℂ Φ).invSqrt) * u.adjoint := by
          simp only [← ContinuousLinearMap.mul_def, mul_assoc]
      _ = u * ((frameOp ℂ Φ).invSqrt ∘L frameOp ℂ Φ ∘L (frameOp ℂ Φ).invSqrt) * u.adjoint := by
          simp only [hu_star, mul_one, ← ContinuousLinearMap.mul_def, mul_assoc]
      _ = u * 1 * u.adjoint := by
          rw [ContinuousLinearMap.invSqrt_comp_self_comp_invSqrt hspΦ]
      _ = 1 := by rw [mul_one, hu_mul]
  have hinv : (frameOp ℂ Ψ).invSqrt = R :=
    ((ContinuousLinearMap.eq_invSqrt_iff hspΨ).mpr ⟨hR_nonneg, hR_eq⟩).symm
  calc canonicalDual ℂ Ψ i
      = (R * R) (u (Φ i)) := by rw [FiniteFrame.canonicalDual_apply, ← ContinuousLinearMap.mul_def,
          hinv, hU i]
    _ = u (((frameOp ℂ Φ).invSqrt * (u.adjoint * u) * (frameOp ℂ Φ).invSqrt)
          ((u.adjoint * u) (Φ i))) := by
        simp only [R, ← ContinuousLinearMap.mul_def, mul_assoc, mul_apply_eq_comp]
    _ = (U : E →L[ℂ] E) (canonicalDual ℂ Φ i) := by
        rw [hu_star, mul_one, one_apply_eq_self, ContinuousLinearMap.mul_def,
          ← FiniteFrame.canonicalDual_apply]

end FintypeUnitary

end UnitaryEquiv

/-! ### Erasure Error Operators and Spectral Radii -/

section ErasureOperators

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]

/-- The erasure error operator `E_{Φ, Ψ, Λ} f = ∑ i ∈ Λ, ⟪Φ i, f⟫_ℂ • Ψ i` for an erasure index
subset `Λ : Finset ι`. -/
abbrev erasureOp (Φ Ψ : ι → E) (Λ : Finset ι) : E →L[ℂ] E :=
  ContinuousLinearMap.erasureErrorOp ℂ Φ Ψ Λ

/-- Definitional equation for `erasureOp`. -/
theorem erasureOp_def (Φ Ψ : ι → E) (Λ : Finset ι) :
    erasureOp Φ Ψ Λ = ContinuousLinearMap.erasureErrorOp ℂ Φ Ψ Λ := rfl

/-- Pointwise evaluation of `erasureOp`. -/
@[grind =]
theorem erasureOp_apply (Φ Ψ : ι → E) (Λ : Finset ι) (f : E) :
    erasureOp Φ Ψ Λ f = ∑ i ∈ Λ, ⟪Φ i, f⟫_ℂ • Ψ i :=
  ContinuousLinearMap.erasureErrorOp_apply Φ Ψ Λ f

/-- The erasure operator over the empty index set is `0`. -/
theorem erasureOp_empty (Φ Ψ : ι → E) : erasureOp Φ Ψ ∅ = 0 :=
  ContinuousLinearMap.erasureErrorOp_empty Φ Ψ

/-- The erasure operator over a singleton `{i}` is `(innerSL ℂ (Φ i)).smulRight (Ψ i)`. -/
theorem erasureOp_singleton (Φ Ψ : ι → E) (i : ι) :
    erasureOp Φ Ψ {i} = (innerSL ℂ (Φ i)).smulRight (Ψ i) := by
  ext f; simp

/-- For a dual frame pair `(Φ, Ψ)`, the erasure operator over all indices `Finset.univ` equals `1`.
-/
theorem erasureOp_univ_of_isDualFrame {Φ Ψ : ι → E} (h : IsDualFrame Φ Ψ) :
    erasureOp Φ Ψ Finset.univ = 1 := by
  ext f
  simp [h.sum_inner_smul f]

private lemma erasureOp_comp [CompleteSpace E] (U : unitary (E →L[ℂ] E)) (Φ Ψ : ι → E)
    (Λ : Finset ι) :
    erasureOp (fun i ↦ (U : E →L[ℂ] E) (Φ i)) (fun i ↦ (U : E →L[ℂ] E) (Ψ i)) Λ =
      (U : E →L[ℂ] E) ∘L erasureOp Φ Ψ Λ ∘L (U : E →L[ℂ] E).adjoint := by
  ext f
  simp [map_sum, map_smul, ContinuousLinearMap.adjoint_inner_right]

end ErasureOperators

section SpectralRadius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Real-valued spectral radius `(spectralRadius ℂ T).toReal` of a bounded linear operator
`T : E →L[ℂ] E` on a complex inner product space. -/
def clmSpectralRadius (T : E →L[ℂ] E) : ℝ :=
  (spectralRadius ℂ T).toReal

/-- Definitional equation for `clmSpectralRadius`. -/
theorem clmSpectralRadius_def (T : E →L[ℂ] E) :
    clmSpectralRadius T = (spectralRadius ℂ T).toReal := by
  unfold clmSpectralRadius; rfl

/-- The spectral radius `clmSpectralRadius T` is always nonnegative. -/
theorem clmSpectralRadius_nonneg (T : E →L[ℂ] E) : 0 ≤ clmSpectralRadius T :=
  ENNReal.toReal_nonneg

/-- The spectral radius of the zero operator is `0`. -/
@[simp]
theorem clmSpectralRadius_zero : clmSpectralRadius (0 : E →L[ℂ] E) = 0 := by
  rw [clmSpectralRadius_def, spectrum.spectralRadius_zero, ENNReal.toReal_zero]

/-- On a subsingleton inner product space, every bounded operator has spectral radius `0`. -/
@[simp]
theorem clmSpectralRadius_of_subsingleton [Subsingleton E] (T : E →L[ℂ] E) :
    clmSpectralRadius T = 0 := by
  have : Subsingleton (E →L[ℂ] E) := inferInstance
  rw [clmSpectralRadius_def, spectrum.SpectralRadius.of_subsingleton, ENNReal.toReal_zero]

section CompleteSpectralRadius

variable [CompleteSpace E]

/-- Coercing `clmSpectralRadius T` back to `ℝ≥0∞` recovers `spectralRadius ℂ T` on a complete
Hilbert space. -/
theorem ofReal_clmSpectralRadius_eq (T : E →L[ℂ] E) :
    ENNReal.ofReal (clmSpectralRadius T) = spectralRadius ℂ T := by
  have hne : spectralRadius ℂ T ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm T)
  exact ENNReal.ofReal_toReal hne

/-- Every element `μ` in the spectrum of `T` has norm at most `clmSpectralRadius T`. -/
theorem le_clmSpectralRadius_of_mem_spectrum {T : E →L[ℂ] E} {μ : ℂ} (hμ : μ ∈ spectrum ℂ T) :
    ‖μ‖ ≤ clmSpectralRadius T := by
  have hle : (‖μ‖₊ : ENNReal) ≤ spectralRadius ℂ T := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup_of_le μ (le_iSup_of_le hμ le_rfl)
  have hne : spectralRadius ℂ T ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm T)
  simpa [clmSpectralRadius_def] using ENNReal.toReal_mono hne hle

/-- The spectral radius `clmSpectralRadius T` is bounded above by the operator norm `‖T‖`. -/
theorem clmSpectralRadius_le_opNorm (T : E →L[ℂ] E) : clmSpectralRadius T ≤ ‖T‖ := by
  simpa [clmSpectralRadius_def] using ENNReal.toReal_mono ENNReal.coe_ne_top
    (spectralRadius_le_nnNorm T)

/-- Conjugation by a unitary operator preserves `clmSpectralRadius`. -/
theorem clmSpectralRadius_conj_unitary (T : E →L[ℂ] E) (U : unitary (E →L[ℂ] E)) :
    clmSpectralRadius ((U : E →L[ℂ] E) ∘L T ∘L (U : E →L[ℂ] E).adjoint) =
      clmSpectralRadius T := by
  have hspec : spectrum ℂ ((U : E →L[ℂ] E) ∘L T ∘L (U : E →L[ℂ] E).adjoint) = spectrum ℂ T := by
    let u : (E →L[ℂ] E)ˣ := Unitary.toUnits U
    have hu_inv : ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = (U : E →L[ℂ] E).adjoint := rfl
    have hconj : (U : E →L[ℂ] E) ∘L T ∘L (U : E →L[ℂ] E).adjoint =
        (u : E →L[ℂ] E) * T * ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) := by
      rw [hu_inv]
      rfl
    rw [hconj]
    exact spectrum.units_conjugate
  simp only [clmSpectralRadius_def, spectralRadius_eq_of_unital, hspec]

end CompleteSpectralRadius

end SpectralRadius

section ErasureSpectralRadius

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]

/-- Maximum spectral radius `ρ^(r)_{Φ, Ψ}` of the erasure operator over all `r`-element subsets
`Λ : Finset ι` (returning `0` when no `r`-element subset exists). -/
def erasureSpectralRadius (Φ Ψ : ι → E) (r : ℕ) : ℝ :=
  sSup ((fun Λ ↦ clmSpectralRadius (erasureOp Φ Ψ Λ)) '' {Λ : Finset ι | Λ.card = r})

/-- Definitional equation for `erasureSpectralRadius`. -/
theorem erasureSpectralRadius_def (Φ Ψ : ι → E) (r : ℕ) :
    erasureSpectralRadius Φ Ψ r =
      sSup ((fun Λ ↦ clmSpectralRadius (erasureOp Φ Ψ Λ)) '' {Λ : Finset ι | Λ.card = r}) := by
  unfold erasureSpectralRadius; rfl

/-- `erasureSpectralRadius Φ Ψ r` is always nonnegative. -/
theorem erasureSpectralRadius_nonneg (Φ Ψ : ι → E) (r : ℕ) :
    0 ≤ erasureSpectralRadius Φ Ψ r :=
  Real.sSup_nonneg fun _ ⟨_, _, hΛ⟩ ↦ hΛ ▸ clmSpectralRadius_nonneg _

/-- Upper bound criterion for `erasureSpectralRadius Φ Ψ r` given a nonnegative bound `c` on all
`r`-element erasure operators. -/
theorem erasureSpectralRadius_le_of_forall_card_eq (Φ Ψ : ι → E) {r : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ Λ : Finset ι, Λ.card = r → clmSpectralRadius (erasureOp Φ Ψ Λ) ≤ c) :
    erasureSpectralRadius Φ Ψ r ≤ c := by
  refine Real.sSup_le ?_ hc
  rintro _ ⟨Λ, hΛ, rfl⟩
  exact h Λ hΛ

/-- The spectral radius of any `r`-element erasure operator on a finite index type is bounded above
by `erasureSpectralRadius Φ Ψ r`. -/
theorem le_erasureSpectralRadius_of_card_eq (Φ Ψ : ι → E) {r : ℕ} {Λ : Finset ι}
    (hΛ : Λ.card = r) :
    clmSpectralRadius (erasureOp Φ Ψ Λ) ≤ erasureSpectralRadius Φ Ψ r := by
  have hbdd :
      BddAbove ((fun Λ ↦ clmSpectralRadius (erasureOp Φ Ψ Λ)) ''
        {Λ : Finset ι | Λ.card = r}) :=
    ((Set.toFinite _).image _).bddAbove
  exact le_csSup hbdd ⟨Λ, hΛ, rfl⟩

/-- When `Fintype.card ι < r`, there are no `r`-element subsets, so `erasureSpectralRadius Φ Ψ r`
equals `0`. -/
theorem erasureSpectralRadius_of_card_lt (Φ Ψ : ι → E) {r : ℕ} (hr : Fintype.card ι < r) :
    erasureSpectralRadius Φ Ψ r = 0 := by
  have hempty : {Λ : Finset ι | Λ.card = r} = ∅ := by
    ext Λ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hcard
    exact hr.not_ge (hcard ▸ Finset.card_le_univ Λ)
  rw [erasureSpectralRadius_def, hempty, Set.image_empty, Real.sSup_empty]

/-- For `r ≤ Fintype.card ι`, `erasureSpectralRadius Φ Ψ r` equals the finite supremum `Finset.sup'`
over `Finset.univ.powersetCard r`. -/
theorem erasureSpectralRadius_eq_sup'_powersetCard (Φ Ψ : ι → E) {r : ℕ}
    (hr : r ≤ Fintype.card ι) :
    erasureSpectralRadius Φ Ψ r =
      (Finset.univ.powersetCard r).sup' (Finset.powersetCard_nonempty.mpr hr)
        (fun Λ ↦ clmSpectralRadius (erasureOp Φ Ψ Λ)) := by
  have hne : (Finset.univ.powersetCard r).Nonempty := Finset.powersetCard_nonempty.mpr hr
  have hset : {Λ : Finset ι | Λ.card = r} =
      ((Finset.univ.powersetCard r : Finset (Finset ι)) : Set (Finset ι)) := by
    ext Λ
    simp
  have himg_ne :
      ((fun Λ ↦ clmSpectralRadius (erasureOp Φ Ψ Λ)) ''
        {Λ : Finset ι | Λ.card = r}).Nonempty := by
    obtain ⟨Λ, hΛ⟩ := hne
    exact ⟨_, Λ, (hset ▸ hΛ), rfl⟩
  have hbdd :
      BddAbove ((fun Λ ↦ clmSpectralRadius (erasureOp Φ Ψ Λ)) ''
        {Λ : Finset ι | Λ.card = r}) :=
    ((Set.toFinite _).image _).bddAbove
  refine le_antisymm ?_ ?_
  · refine csSup_le himg_ne ?_
    rintro _ ⟨Λ, hΛ, rfl⟩
    rw [hset] at hΛ
    exact Finset.le_sup' (fun Λ ↦ clmSpectralRadius (erasureOp Φ Ψ Λ)) hΛ
  · refine Finset.sup'_le hne _ fun Λ hΛ ↦ ?_
    refine le_csSup hbdd ⟨Λ, ?_, rfl⟩
    rwa [hset]

/-- Infimum `ρ^(r)_Φ` of `erasureSpectralRadius Φ Ψ r` over all dual frames `Ψ ∈ dualFrameSet Φ`.
-/
def minErasureSpectralRadius (Φ : ι → E) (r : ℕ) : ℝ :=
  sInf ((fun Ψ ↦ erasureSpectralRadius Φ Ψ r) '' dualFrameSet Φ)

/-- Definitional equation for `minErasureSpectralRadius`. -/
theorem minErasureSpectralRadius_def (Φ : ι → E) (r : ℕ) :
    minErasureSpectralRadius Φ r =
      sInf ((fun Ψ ↦ erasureSpectralRadius Φ Ψ r) '' dualFrameSet Φ) := by
  unfold minErasureSpectralRadius; rfl

/-- `minErasureSpectralRadius Φ r` is always nonnegative. -/
theorem minErasureSpectralRadius_nonneg (Φ : ι → E) (r : ℕ) :
    0 ≤ minErasureSpectralRadius Φ r :=
  Real.sInf_nonneg fun _ ⟨Ψ, _, hΨ⟩ ↦ hΨ ▸ erasureSpectralRadius_nonneg Φ Ψ r

/-- For any dual frame `Ψ` of `Φ`, `minErasureSpectralRadius Φ r ≤ erasureSpectralRadius Φ Ψ r`.
-/
theorem minErasureSpectralRadius_le {Φ Ψ : ι → E} (r : ℕ) (hΨ : IsDualFrame Φ Ψ) :
    minErasureSpectralRadius Φ r ≤ erasureSpectralRadius Φ Ψ r := by
  have hbdd : BddBelow ((fun Θ ↦ erasureSpectralRadius Φ Θ r) '' dualFrameSet Φ) :=
    ⟨0, fun _ ⟨Θ, _, hΘ⟩ ↦ hΘ ▸ erasureSpectralRadius_nonneg Φ Θ r⟩
  exact csInf_le hbdd ⟨Ψ, hΨ, rfl⟩

/-- Lower bound criterion for `minErasureSpectralRadius Φ r` when `dualFrameSet Φ` is nonempty. -/
theorem le_minErasureSpectralRadius {Φ : ι → E} {r : ℕ} {c : ℝ}
    (hne : (dualFrameSet Φ).Nonempty)
    (hc : ∀ Ψ, IsDualFrame Φ Ψ → c ≤ erasureSpectralRadius Φ Ψ r) :
    c ≤ minErasureSpectralRadius Φ r :=
  le_csInf (hne.image _) fun _ ⟨Ψ, hΨ, h_eq⟩ ↦ h_eq ▸ hc Ψ hΨ

end ErasureSpectralRadius

/-! ### Spectrally Optimal Dual Frames (`SOD^r_Φ`) -/

section SODFrames

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]

/-- Recursive predicate `IsSODFrame r Φ Ψ` expressing that `Ψ` is a spectrally optimal dual frame
(`SOD^r_Φ`) of `Φ` for `r`-erasures (`1 ≤ r < Fintype.card ι`). -/
def IsSODFrame : ℕ → (ι → E) → (ι → E) → Prop
  | 0, _, _ => False
  | 1, Φ, Ψ => 1 < Fintype.card ι ∧ IsDualFrame Φ Ψ ∧
      erasureSpectralRadius Φ Ψ 1 = minErasureSpectralRadius Φ 1
  | r + 2, Φ, Ψ => r + 2 < Fintype.card ι ∧ IsSODFrame (r + 1) Φ Ψ ∧
      erasureSpectralRadius Φ Ψ (r + 2) = minErasureSpectralRadius Φ (r + 2)

/-- No family is a spectrally optimal dual frame for `0`-erasures. -/
@[simp]
theorem isSODFrame_zero (Φ Ψ : ι → E) : ¬ IsSODFrame 0 Φ Ψ := not_false

/-- Equivalent characterization of `IsSODFrame 1 Φ Ψ`. -/
@[grind =]
theorem isSODFrame_one_iff (Φ Ψ : ι → E) :
    IsSODFrame 1 Φ Ψ ↔
      1 < Fintype.card ι ∧ IsDualFrame Φ Ψ ∧
        erasureSpectralRadius Φ Ψ 1 = minErasureSpectralRadius Φ 1 := by
  unfold IsSODFrame; exact Iff.rfl

/-- Equivalent characterization of `IsSODFrame (r + 2) Φ Ψ`. -/
@[grind =]
theorem isSODFrame_add_two_iff (r : ℕ) (Φ Ψ : ι → E) :
    IsSODFrame (r + 2) Φ Ψ ↔
      r + 2 < Fintype.card ι ∧ IsSODFrame (r + 1) Φ Ψ ∧
        erasureSpectralRadius Φ Ψ (r + 2) = minErasureSpectralRadius Φ (r + 2) := by
  conv_lhs => unfold IsSODFrame

/-- Every spectrally optimal dual frame `Ψ` of `Φ` is a dual frame of `Φ`. -/
theorem IsSODFrame.isDualFrame {r : ℕ} {Φ Ψ : ι → E} (h : IsSODFrame r Φ Ψ) :
    IsDualFrame Φ Ψ := by
  induction r with
  | zero => exact h.elim
  | succ k ih =>
    cases k with
    | zero => exact h.2.1
    | succ m => exact ih h.2.1

/-- An `r`-erasure spectrally optimal dual frame requires `r < Fintype.card ι`. -/
theorem IsSODFrame.card_lt {r : ℕ} {Φ Ψ : ι → E} (h : IsSODFrame r Φ Ψ) :
    r < Fintype.card ι := by
  cases r with
  | zero => exact h.elim
  | succ k =>
    cases k with
    | zero => exact h.1
    | succ m => exact h.1

/-- An `r`-erasure spectrally optimal dual frame requires `0 < r`. -/
theorem IsSODFrame.pos {r : ℕ} {Φ Ψ : ι → E} (h : IsSODFrame r Φ Ψ) : 0 < r := by
  cases r with
  | zero => exact h.elim
  | succ k => exact Nat.succ_pos k

/-- For `1 < r`, an `r`-erasure spectrally optimal dual frame is also `(r - 1)`-erasure spectrally
optimal. -/
theorem IsSODFrame.mono_pred {r : ℕ} {Φ Ψ : ι → E} (hr : 1 < r) (h : IsSODFrame r Φ Ψ) :
    IsSODFrame (r - 1) Φ Ψ := by
  rcases r with _ | _ | k
  · exact h.elim
  · exact absurd hr (by omega)
  · exact h.2.1

/-- A spectrally optimal dual frame for `r`-erasures achieves `minErasureSpectralRadius Φ r`. -/
theorem IsSODFrame.erasureSpectralRadius_eq {r : ℕ} {Φ Ψ : ι → E} (h : IsSODFrame r Φ Ψ) :
    erasureSpectralRadius Φ Ψ r = minErasureSpectralRadius Φ r := by
  rcases r with _ | _ | k
  · exact h.elim
  · exact h.2.2
  · exact h.2.2

/-- A spectrally optimal dual frame for `r`-erasures minimizes `erasureSpectralRadius Φ Θ r` over
all dual frames `Θ` of `Φ`. -/
theorem IsSODFrame.erasureSpectralRadius_le {r : ℕ} {Φ Ψ Θ : ι → E} (h : IsSODFrame r Φ Ψ)
    (hΘ : IsDualFrame Φ Θ) :
    erasureSpectralRadius Φ Ψ r ≤ erasureSpectralRadius Φ Θ r :=
  h.erasureSpectralRadius_eq.trans_le (minErasureSpectralRadius_le r hΘ)

/-- Variational characterization of `1`-erasure spectrally optimal dual frames. -/
theorem isSODFrame_one_iff_forall_le {Φ Ψ : ι → E} :
    IsSODFrame 1 Φ Ψ ↔
      1 < Fintype.card ι ∧ IsDualFrame Φ Ψ ∧
        ∀ Θ : ι → E, IsDualFrame Φ Θ →
          erasureSpectralRadius Φ Ψ 1 ≤ erasureSpectralRadius Φ Θ 1 := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun _ hΘ ↦ h.erasureSpectralRadius_le hΘ⟩,
    fun ⟨hcard, hΨ, hle⟩ ↦ ⟨hcard, hΨ, le_antisymm ?_ (minErasureSpectralRadius_le 1 hΨ)⟩⟩
  exact le_minErasureSpectralRadius ⟨Ψ, hΨ⟩ hle

/-- Variational characterization of `(r + 2)`-erasure spectrally optimal dual frames. -/
theorem isSODFrame_add_two_iff_forall_le (r : ℕ) {Φ Ψ : ι → E} :
    IsSODFrame (r + 2) Φ Ψ ↔
      r + 2 < Fintype.card ι ∧ IsSODFrame (r + 1) Φ Ψ ∧
        ∀ Θ : ι → E, IsDualFrame Φ Θ →
          erasureSpectralRadius Φ Ψ (r + 2) ≤ erasureSpectralRadius Φ Θ (r + 2) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun _ hΘ ↦ h.erasureSpectralRadius_le hΘ⟩,
    fun ⟨hcard, hprev, hle⟩ ↦ ⟨hcard, hprev,
      le_antisymm ?_ (minErasureSpectralRadius_le (r + 2) hprev.isDualFrame)⟩⟩
  exact le_minErasureSpectralRadius ⟨Ψ, hprev.isDualFrame⟩ hle

end SODFrames

/-! ### Rank-One Spectral Radius and the 1-Erasure Formula -/

section OneErasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- On any complex Hilbert space, the rank-one operator `(innerSL ℂ u).smulRight v` has spectral
radius `‖⟪u, v⟫_ℂ‖`. -/
theorem clmSpectralRadius_smulRight (u v : E) :
    clmSpectralRadius ((innerSL ℂ u).smulRight v) = ‖⟪u, v⟫_ℂ‖ := by
  let T : E →L[ℂ] E := (innerSL ℂ u).smulRight v
  let α : ℂ := ⟪u, v⟫_ℂ
  have hle : clmSpectralRadius T ≤ ‖α‖ := by
    have hsub : spectrum ℂ T ⊆ ({0, α} : Set ℂ) := by
      intro μ hμ
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      obtain ⟨hμ0, hμα⟩ := hnot
      have hsub0 : μ - α ≠ 0 := sub_ne_zero.mpr hμα
      let invOp : E →L[ℂ] E := μ⁻¹ • (1 : E →L[ℂ] E) + (μ * (μ - α))⁻¹ • T
      have hright : (algebraMap ℂ (E →L[ℂ] E) μ - T) * invOp = 1 := by
        ext x
        have hcoeff : μ * (μ * (μ - α))⁻¹ - μ⁻¹ - (μ * (μ - α))⁻¹ * α = 0 := by
          field_simp [hμ0, hsub0]
          ring
        calc ((algebraMap ℂ (E →L[ℂ] E) μ - T) * invOp) x
            = (μ • (1 : E →L[ℂ] E) - T)
                (μ⁻¹ • x + (μ * (μ - α))⁻¹ • (⟪u, x⟫_ℂ • v)) := by
              simp only [invOp, mul_apply_eq_comp, add_apply, smul_apply, one_apply_eq_self,
                Algebra.algebraMap_eq_smul_one, T, ContinuousLinearMap.smulRight_apply,
                innerSL_apply_apply]
          _ = (μ * μ⁻¹) • x + (μ * (μ * (μ - α))⁻¹ * ⟪u, x⟫_ℂ) • v -
                ((μ⁻¹ * ⟪u, x⟫_ℂ) • v + ((μ * (μ - α))⁻¹ * ⟪u, x⟫_ℂ * α) • v) := by
              simp only [sub_apply, smul_apply, one_apply_eq_self, T,
                ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_add,
                inner_add_right, inner_smul_right, smul_smul, α]
              module
          _ = x + ((μ * (μ * (μ - α))⁻¹ - μ⁻¹ - (μ * (μ - α))⁻¹ * α) * ⟪u, x⟫_ℂ) • v := by
              rw [mul_inv_cancel₀ hμ0, one_smul]
              module
          _ = (1 : E →L[ℂ] E) x := by
              rw [hcoeff, zero_mul, zero_smul, add_zero, one_apply_eq_self]
      have hleft : invOp * (algebraMap ℂ (E →L[ℂ] E) μ - T) = 1 := by
        ext x
        have hcoeff : (μ * (μ - α))⁻¹ * μ - μ⁻¹ - (μ * (μ - α))⁻¹ * α = 0 := by
          field_simp [hμ0, hsub0]
          ring
        calc (invOp * (algebraMap ℂ (E →L[ℂ] E) μ - T)) x
            = invOp (μ • x - ⟪u, x⟫_ℂ • v) := by
              simp only [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self,
                Algebra.algebraMap_eq_smul_one, T, ContinuousLinearMap.smulRight_apply,
                innerSL_apply_apply]
          _ = (μ⁻¹ * μ) • x - (μ⁻¹ * ⟪u, x⟫_ℂ) • v +
                (((μ * (μ - α))⁻¹ * μ * ⟪u, x⟫_ℂ) • v -
                  ((μ * (μ - α))⁻¹ * ⟪u, x⟫_ℂ * α) • v) := by
              simp only [invOp, add_apply, smul_apply, one_apply_eq_self, T,
                ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_sub_right,
                inner_smul_right, sub_smul, smul_sub, smul_smul, α]
              module
          _ = x + (((μ * (μ - α))⁻¹ * μ - μ⁻¹ - (μ * (μ - α))⁻¹ * α) * ⟪u, x⟫_ℂ) • v := by
              rw [inv_mul_cancel₀ hμ0, one_smul]
              module
          _ = (1 : E →L[ℂ] E) x := by
              rw [hcoeff, zero_mul, zero_smul, add_zero, one_apply_eq_self]
      have hunit : IsUnit (algebraMap ℂ (E →L[ℂ] E) μ - T) :=
        ⟨⟨algebraMap ℂ (E →L[ℂ] E) μ - T, invOp, hright, hleft⟩, rfl⟩
      exact hμ hunit
    have hsr : spectralRadius ℂ T ≤ (‖α‖₊ : ENNReal) := by
      rw [spectralRadius_eq_of_unital]
      refine iSup₂_le fun μ hμ ↦ ?_
      rcases hsub hμ with rfl | rfl
      · simp
      · exact le_rfl
    simpa [clmSpectralRadius_def] using ENNReal.toReal_mono ENNReal.coe_ne_top hsr
  have hge : ‖α‖ ≤ clmSpectralRadius T := by
    by_cases hα : α = 0
    · simpa [hα] using clmSpectralRadius_nonneg T
    · have hv : v ≠ 0 := fun hv0 ↦ hα (by simp [α, hv0])
      have hmem : α ∈ spectrum ℂ T := by
        intro hunit
        have hker : (algebraMap ℂ (E →L[ℂ] E) α - T) v = 0 := by
          simp [Algebra.algebraMap_eq_smul_one, T, α]
        have hinj : Function.Injective (algebraMap ℂ (E →L[ℂ] E) α - T) :=
          (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).1
        exact hv (hinj (hker.trans (map_zero _).symm))
      exact le_clmSpectralRadius_of_mem_spectrum hmem
  exact le_antisymm hle hge

/-- For `1`-erasures on a nonempty finite index type, `erasureSpectralRadius Φ Ψ 1` equals the
maximum of `‖⟪Ψ i, Φ i⟫_ℂ‖` over `i : ι`. -/
theorem erasureSpectralRadius_one_eq {ι : Type*} [Fintype ι] [Nonempty ι] (Φ Ψ : ι → E) :
    erasureSpectralRadius Φ Ψ 1 =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖⟪Ψ i, Φ i⟫_ℂ‖ := by
  rw [erasureSpectralRadius_eq_sup'_powersetCard Φ Ψ Fintype.card_pos]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le (Finset.powersetCard_nonempty.mpr Fintype.card_pos) _ fun Λ hΛ ↦ ?_
    rw [Finset.mem_powersetCard_univ] at hΛ
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hΛ
    rw [erasureOp_singleton, clmSpectralRadius_smulRight, norm_inner_symm]
    exact Finset.le_sup' (fun j ↦ ‖⟪Ψ j, Φ j⟫_ℂ‖) (Finset.mem_univ i)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have hi : ({i} : Finset ι) ∈ Finset.univ.powersetCard 1 := by simp
    calc ‖⟪Ψ i, Φ i⟫_ℂ‖
        = clmSpectralRadius (erasureOp Φ Ψ {i}) := by
          rw [erasureOp_singleton, clmSpectralRadius_smulRight, norm_inner_symm]
      _ ≤ (Finset.univ.powersetCard 1).sup'
            (Finset.powersetCard_nonempty.mpr Fintype.card_pos)
            (fun Λ ↦ clmSpectralRadius (erasureOp Φ Ψ Λ)) :=
          Finset.le_sup' (fun Λ ↦ clmSpectralRadius (erasureOp Φ Ψ Λ)) hi

/-- For `1`-erasures on any finite index type, `erasureSpectralRadius Φ Ψ 1` equals
`sSup (Set.range fun i : ι ↦ ‖⟪Ψ i, Φ i⟫_ℂ‖)`. -/
theorem erasureSpectralRadius_one_eq_sSup {ι : Type*} [Fintype ι] (Φ Ψ : ι → E) :
    erasureSpectralRadius Φ Ψ 1 = sSup (Set.range fun i : ι ↦ ‖⟪Ψ i, Φ i⟫_ℂ‖) := by
  by_cases hι : Nonempty ι
  · have : Nonempty ι := hι
    rw [erasureSpectralRadius_one_eq]
    have hbdd : BddAbove (Set.range fun i : ι ↦ ‖⟪Ψ i, Φ i⟫_ℂ‖) :=
      (Set.finite_range _).bddAbove
    obtain ⟨i₀⟩ := hι
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      exact le_csSup hbdd ⟨i, rfl⟩
    · refine Real.sSup_le ?_ ((norm_nonneg _).trans
          (Finset.le_sup' (fun j ↦ ‖⟪Ψ j, Φ j⟫_ℂ‖) (Finset.mem_univ i₀)))
      rintro _ ⟨i, rfl⟩
      exact Finset.le_sup' (fun j ↦ ‖⟪Ψ j, Φ j⟫_ℂ‖) (Finset.mem_univ i)
  · have hempty_set : {Λ : Finset ι | Λ.card = 1} = ∅ := by
      ext Λ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hcard
      obtain ⟨i, _⟩ := Finset.card_eq_one.mp hcard
      exact hι ⟨i⟩
    have hempty_range : (Set.range fun i : ι ↦ ‖⟪Ψ i, Φ i⟫_ℂ‖) = ∅ := by
      ext x
      simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
      rintro ⟨i, _⟩
      exact hι ⟨i⟩
    rw [erasureSpectralRadius_def, hempty_set, Set.image_empty, Real.sSup_empty, hempty_range,
      Real.sSup_empty]

end OneErasure

/-! ### Unitary Invariance of Canonical Dual Erasure Spectral Radii -/

section UnitaryInvariance

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

section FintypeUnitaryInvariance

variable [Fintype ι]

/-- The erasure spectral radius is invariant under simultaneous action of a unitary operator `U`.
-/
theorem UnitaryEquiv.erasureSpectralRadius_comp_eq (U : unitary (E →L[ℂ] E)) (Φ Θ : ι → E)
    (r : ℕ) :
    erasureSpectralRadius (fun i ↦ (U : E →L[ℂ] E) (Φ i)) (fun i ↦ (U : E →L[ℂ] E) (Θ i)) r =
      erasureSpectralRadius Φ Θ r := by
  have himg :
      (fun Λ ↦ clmSpectralRadius
        (erasureOp (fun i ↦ (U : E →L[ℂ] E) (Φ i)) (fun i ↦ (U : E →L[ℂ] E) (Θ i)) Λ)) ''
        {Λ : Finset ι | Λ.card = r} =
      (fun Λ ↦ clmSpectralRadius (erasureOp Φ Θ Λ)) '' {Λ : Finset ι | Λ.card = r} := by
    refine Set.image_congr fun Λ _ ↦ ?_
    rw [erasureOp_comp U Φ Θ Λ, clmSpectralRadius_conj_unitary]
  rw [erasureSpectralRadius_def, erasureSpectralRadius_def, himg]

/-- Under a unitary equivalence `(U : unitary (E →L[ℂ] E))` carrying `Φ` to `Ψ`, the canonical
dual erasure operator of `Ψ` is the unitary conjugate of that of `Φ`. -/
theorem UnitaryEquiv.erasureOp_canonicalDual_eq {Φ Ψ : ι → E} (hΦ : IsFrame ℂ Φ)
    (U : unitary (E →L[ℂ] E)) (hU : ∀ i : ι, (U : E →L[ℂ] E) (Φ i) = Ψ i) (Λ : Finset ι) :
    erasureOp Ψ (canonicalDual ℂ Ψ) Λ =
      (U : E →L[ℂ] E) ∘L erasureOp Φ (canonicalDual ℂ Φ) Λ ∘L (U : E →L[ℂ] E).adjoint := by
  have hΨ : Ψ = fun i ↦ (U : E →L[ℂ] E) (Φ i) := (funext hU).symm
  have hcd : canonicalDual ℂ Ψ = fun i ↦ (U : E →L[ℂ] E) (canonicalDual ℂ Φ i) :=
    funext (UnitaryEquiv.canonicalDual_apply hΦ U hU)
  rw [hcd, hΨ]
  exact erasureOp_comp U Φ (canonicalDual ℂ Φ) Λ

/-- Unitarily equivalent finite frames have identical erasure spectral radii with respect to their
canonical dual frames for every erasure cardinality `r : ℕ`. -/
theorem UnitaryEquiv.erasureSpectralRadius_canonicalDual_eq {Φ Ψ : ι → E} (hΦ : IsFrame ℂ Φ)
    (h : UnitaryEquiv Φ Ψ) (r : ℕ) :
    erasureSpectralRadius Φ (canonicalDual ℂ Φ) r =
      erasureSpectralRadius Ψ (canonicalDual ℂ Ψ) r := by
  obtain ⟨U, hU⟩ := h
  have himg :
      (fun Λ ↦ clmSpectralRadius (erasureOp Φ (canonicalDual ℂ Φ) Λ)) ''
        {Λ : Finset ι | Λ.card = r} =
      (fun Λ ↦ clmSpectralRadius (erasureOp Ψ (canonicalDual ℂ Ψ) Λ)) ''
        {Λ : Finset ι | Λ.card = r} := by
    refine Set.image_congr fun Λ _ ↦ ?_
    rw [UnitaryEquiv.erasureOp_canonicalDual_eq hΦ U hU Λ, clmSpectralRadius_conj_unitary]
  rw [erasureSpectralRadius_def, erasureSpectralRadius_def, himg]

/-- Dual frame pairing is preserved under simultaneous action of a unitary operator `U`. -/
theorem UnitaryEquiv.isDualFrame_comp_iff (U : unitary (E →L[ℂ] E)) (Φ Θ : ι → E) :
    IsDualFrame (fun i ↦ (U : E →L[ℂ] E) (Φ i)) (fun i ↦ (U : E →L[ℂ] E) (Θ i)) ↔
      IsDualFrame Φ Θ :=
  PaperLib.FiniteFrame.isDual_comp_unitary_iff U Φ Θ

/-- Unitarily equivalent families have the same minimax erasure spectral radius
`minErasureSpectralRadius` for every erasure cardinality `r : ℕ`. -/
theorem UnitaryEquiv.minErasureSpectralRadius_eq {Φ Ψ : ι → E} (h : UnitaryEquiv Φ Ψ) (r : ℕ) :
    minErasureSpectralRadius Φ r = minErasureSpectralRadius Ψ r := by
  obtain ⟨U, hU⟩ := h
  have hΨ : Ψ = fun i ↦ (U : E →L[ℂ] E) (Φ i) := (funext hU).symm
  have hΦ : Φ = fun i ↦ ((star U : unitary (E →L[ℂ] E)) : E →L[ℂ] E) (Ψ i) := by
    funext i
    rw [← hU i]
    exact (DFunLike.congr_fun (Unitary.coe_star_mul_self U) (Φ i)).symm
  have himg :
      (fun Θ ↦ erasureSpectralRadius Φ Θ r) '' dualFrameSet Φ =
      (fun Θ' ↦ erasureSpectralRadius Ψ Θ' r) '' dualFrameSet Ψ := by
    ext x
    constructor
    · rintro ⟨Θ, hΘ, rfl⟩
      refine ⟨fun i ↦ (U : E →L[ℂ] E) (Θ i), ?_, ?_⟩
      · rw [mem_dualFrameSet_iff, hΨ]
        exact (UnitaryEquiv.isDualFrame_comp_iff U Φ Θ).mpr hΘ
      · dsimp only
        rw [hΨ, UnitaryEquiv.erasureSpectralRadius_comp_eq]
    · rintro ⟨Θ', hΘ', rfl⟩
      refine ⟨fun i ↦ ((star U : unitary (E →L[ℂ] E)) : E →L[ℂ] E) (Θ' i), ?_, ?_⟩
      · rw [mem_dualFrameSet_iff, hΦ]
        exact (UnitaryEquiv.isDualFrame_comp_iff (star U) Ψ Θ').mpr hΘ'
      · dsimp only
        rw [hΦ, UnitaryEquiv.erasureSpectralRadius_comp_eq]
  rw [minErasureSpectralRadius_def, minErasureSpectralRadius_def, himg]

/-- Spectrally optimal dual frame status is preserved under simultaneous action of a unitary
operator `U`. -/
theorem UnitaryEquiv.isSODFrame_comp_iff (r : ℕ) (U : unitary (E →L[ℂ] E)) (Φ Θ : ι → E) :
    IsSODFrame r (fun i ↦ (U : E →L[ℂ] E) (Φ i)) (fun i ↦ (U : E →L[ℂ] E) (Θ i)) ↔
      IsSODFrame r Φ Θ := by
  have hmin : ∀ k : ℕ,
      minErasureSpectralRadius (fun i ↦ (U : E →L[ℂ] E) (Φ i)) k =
        minErasureSpectralRadius Φ k :=
    fun k ↦ (UnitaryEquiv.minErasureSpectralRadius_eq ⟨U, fun _ ↦ rfl⟩ k).symm
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [isSODFrame_one_iff, UnitaryEquiv.isDualFrame_comp_iff,
      UnitaryEquiv.erasureSpectralRadius_comp_eq, hmin]
  | more k _ ih =>
    simp only [isSODFrame_add_two_iff, ih, UnitaryEquiv.erasureSpectralRadius_comp_eq, hmin]

end FintypeUnitaryInvariance

end UnitaryInvariance

end Papers.arxiv_2507_20347

