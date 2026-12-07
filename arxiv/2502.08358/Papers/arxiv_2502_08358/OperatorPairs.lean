module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Faulhuber, "Operator-isomorphism
   pairs and Zak transform methods for the study of Gabor systems", arXiv:2502.08358 (v2),
   https://arxiv.org/abs/2502.08358. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.Basic
public import PaperLib.Analysis.Gabor.FractionalFourier
public import PaperLib.Analysis.Gabor.GaussianWindow
public import PaperLib.Analysis.LinearCanonicalTransform.OneDim
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

/-!
# Operator-Isomorphism Pairs and Intertwining of Time-Frequency Shifts

Formalization of Sections 1–3 of Markus Faulhuber, *"Operator-isomorphism pairs and Zak
transform methods for the study of Gabor systems"*, `arXiv:2502.08358v2` (2025).

## Main declarations

- Time-frequency shifts & Heisenberg law: `L2R`, `translateOp`, `modulateOp`, `tfShift`,
  `translateOp_modulateOp_comm`, `tfShift_comp_tfShift`, `phase_tfShift_comp`.
- Single-window and multi-window Gabor systems: `gaborFamily`, `multiGaborFamily`,
  `IsGaborSystemFrame`, `IsSingleGaborFrame`, `multiGaborFrameOp`, `singleGaborFrameOp`,
  `hasSum_multiGaborFrameOp`, `hasSum_singleGaborFrameOp`, `multiGaborFrameOp_fin_sum`.
- Valid operator-isomorphism pairs: `IsOperatorIsoPair`,
  `IsOperatorIsoPair.isBesselFamily_iff`, `IsOperatorIsoPair.frameOp_intertwine`,
  `IsOperatorIsoPair.isGaborSystemFrame_iff`, `IsOperatorIsoPair.isSingleGaborFrame_iff`,
  `IsOperatorIsoPair.refl`, `IsOperatorIsoPair.symm`, `IsOperatorIsoPair.comp`.
- Concrete metaplectic pairs, FrFT, Iwasawa decomposition & shift invariance:
  `dilateOp`, `dilatePlane`, `isOperatorIsoPair_dilate`, `chirpOp`, `chirpPlane`,
  `isOperatorIsoPair_chirp`, `frftOp`, `rotPlaneClockwise`, `frftOp_zero`,
  `frftOp_pi_div_two`, `frftOp_pi`, `frftOp_three_pi_div_two`, `frftOp_add`,
  `frftOp_translateOp`, `frftOp_modulateOp`, `isOperatorIsoPair_frft`,
  `frftOp_frameOp_intertwine`, `exists_iwasawa_sl2`, `isSingleGaborFrame_tfShift_iff`,
  `singleGaborFrameOp_tfShift_eq`.

## Source correspondence

From `Zak_SampTA_Faulhuber.tex` (`arXiv:2502.08358v2`):
- Section 1 (`lines 64–76`): `L2R`, `translateOp`, `modulateOp`, `tfShift`,
  `translateOp_modulateOp_comm` (`eq:CR`), `gaborFamily`.
- Section 2 (`lines 97–123`): `multiGaborFamily`, `IsGaborSystemFrame`, `IsSingleGaborFrame`,
  `multiGaborFrameOp`, `hasSum_multiGaborFrameOp`, `IsOperatorIsoPair` (`eq:UTF`),
  `IsOperatorIsoPair.frameOp_intertwine`, `IsOperatorIsoPair.isGaborSystemFrame_iff`,
  `IsOperatorIsoPair.isSingleGaborFrame_iff`.
- Section 3 (`lines 126–206`): `multiGaborFrameOp_fin_sum`, `dilateOp`, `dilatePlane`,
  `isOperatorIsoPair_dilate`, `chirpOp`, `chirpPlane`, `isOperatorIsoPair_chirp`, `frftOp`,
  `rotPlaneClockwise`, `frftOp_zero`, `frftOp_pi_div_two`, `frftOp_pi`,
  `frftOp_three_pi_div_two`, `frftOp_add`, `frftOp_translateOp` (`eq:TxFrFT`),
  `frftOp_modulateOp` (`eq:MwFrFT`), `isOperatorIsoPair_frft` (`eq:TFshift_FrFT`),
  `frftOp_frameOp_intertwine`, `IsOperatorIsoPair.refl`, `IsOperatorIsoPair.symm`,
  `IsOperatorIsoPair.comp`, `exists_iwasawa_sl2` (`eq:200`), `phase_tfShift_comp`,
  `isSingleGaborFrame_tfShift_iff`, `singleGaborFrameOp_tfShift_eq` (`eq:205`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate MatrixGroups

namespace Papers.arxiv_2502_08358

/-! ### 1. Time-Frequency Shifts and the Heisenberg Group Law -/

/-- The Hilbert space `L²(ℝ, ℂ)` with respect to Lebesgue measure. -/
abbrev L2R := Lp ℂ 2 (volume : Measure ℝ)

/-- Unitary translation operator `(𝒯_x f)(t) = f(t - x)` on `L²(ℝ, ℂ)`. -/
def translateOp (x : ℝ) : L2R ≃ₗᵢ[ℂ] L2R := Gabor.translateLp x

/-- Definitional unfolding of `translateOp`. -/
theorem translateOp_def (x : ℝ) : translateOp x = Gabor.translateLp x := by rfl

/-- Pointwise evaluation of `translateOp`. -/
@[simp]
theorem translateOp_apply (x : ℝ) (f : L2R) : translateOp x f = Gabor.translateLp x f := by rfl

/-- Translation by `0` acts as the identity on `L²(ℝ, ℂ)`. -/
theorem translateOp_zero (f : L2R) : translateOp 0 f = f := Gabor.translateLp_zero f

/-- Additive group law `𝒯_{x₁ + x₂} = 𝒯_{x₁} ∘ 𝒯_{x₂}`. -/
theorem translateOp_add (x₁ x₂ : ℝ) (f : L2R) :
    translateOp (x₁ + x₂) f = translateOp x₁ (translateOp x₂ f) :=
  Gabor.translateLp_add x₁ x₂ f

/-- Inverse of `translateOp x` is `translateOp (-x)`. -/
@[simp]
theorem translateOp_symm (x : ℝ) : (translateOp x).symm = translateOp (-x) :=
  Gabor.translateLp_symm x

/-- Unitary modulation operator `(ℳ_ω f)(t) = exp(2π i ω t) f(t)` on `L²(ℝ, ℂ)`. -/
def modulateOp (ω : ℝ) : L2R ≃ₗᵢ[ℂ] L2R := Gabor.modulateLp ω

/-- Definitional unfolding of `modulateOp`. -/
theorem modulateOp_def (ω : ℝ) : modulateOp ω = Gabor.modulateLp ω := by rfl

/-- Pointwise evaluation of `modulateOp`. -/
@[simp]
theorem modulateOp_apply (ω : ℝ) (f : L2R) : modulateOp ω f = Gabor.modulateLp ω f := by rfl

/-- Modulation by `0` acts as the identity on `L²(ℝ, ℂ)`. -/
theorem modulateOp_zero (f : L2R) : modulateOp 0 f = f := Gabor.modulateLp_zero f

/-- Additive group law `ℳ_{ω₁ + ω₂} = ℳ_{ω₁} ∘ ℳ_{ω₂}`. -/
theorem modulateOp_add (ω₁ ω₂ : ℝ) (f : L2R) :
    modulateOp (ω₁ + ω₂) f = modulateOp ω₁ (modulateOp ω₂ f) :=
  Gabor.modulateLp_add ω₁ ω₂ f

/-- Inverse of `modulateOp ω` is `modulateOp (-ω)`. -/
@[simp]
theorem modulateOp_symm (ω : ℝ) : (modulateOp ω).symm = modulateOp (-ω) :=
  Gabor.modulateLp_symm ω

/-- Unitary time-frequency shift `π(x, ω) = ℳ_ω 𝒯_x` on `L²(ℝ, ℂ)`. -/
def tfShift (z : ℝ × ℝ) : L2R ≃ₗᵢ[ℂ] L2R := Gabor.timeFreqShiftLp z.1 z.2

/-- Definitional unfolding of `tfShift`. -/
theorem tfShift_def (z : ℝ × ℝ) : tfShift z = Gabor.timeFreqShiftLp z.1 z.2 := by rfl

/-- Pointwise evaluation `π(x, ω) f = ℳ_ω (𝒯_x f)`. -/
@[simp]
theorem tfShift_apply (z : ℝ × ℝ) (f : L2R) :
    tfShift z f = modulateOp z.2 (translateOp z.1 f) :=
  Gabor.timeFreqShiftLp_apply z.1 z.2 f

/-- Time-frequency shift by `(0, 0)` acts as the identity on `L²(ℝ, ℂ)`. -/
theorem tfShift_zero (f : L2R) : tfShift 0 f = f :=
  Gabor.timeFreqShiftLp_zero_zero f

/-- Weyl commutation relation `𝒯_x ℳ_ω = exp(-2π i x ω) ℳ_ω 𝒯_x` on `L²(ℝ, ℂ)`. -/
theorem translateOp_modulateOp_comm (x ω : ℝ) (f : L2R) :
    translateOp x (modulateOp ω f) =
      Complex.exp (-2 * Real.pi * Complex.I * x * ω) • tfShift (x, ω) f :=
  Gabor.translateLp_modulateLp_comm x ω f

/-- Projective composition law for time-frequency shifts:
`π(z₁) (π(z₂) f) = exp(-2π i z₁.1 z₂.2) • π(z₁ + z₂) f`. -/
theorem tfShift_comp_tfShift (z₁ z₂ : ℝ × ℝ) (f : L2R) :
    tfShift z₁ (tfShift z₂ f) =
      Complex.exp (-2 * Real.pi * Complex.I * z₁.1 * z₂.2) • tfShift (z₁ + z₂) f := by
  rw [tfShift_apply, tfShift_apply, translateOp_modulateOp_comm, map_smul, tfShift_apply,
    ← modulateOp_add, ← translateOp_add, tfShift_apply, Prod.fst_add, Prod.snd_add]

private lemma norm_exp_two_pi_mul_I (r : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) = ((-2 * Real.pi * r : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Non-commutative projective Heisenberg group law for phase-weighted time-frequency shifts:
given `‖c₁‖ = 1` and `‖c₂‖ = 1`, there exists `c` with `‖c‖ = 1` such that
`(c₁ • π(z₁)) ((c₂ • π(z₂)) f) = c • π(z₁ + z₂) f`. -/
theorem phase_tfShift_comp {c₁ c₂ : ℂ} (hc₁ : ‖c₁‖ = 1) (hc₂ : ‖c₂‖ = 1) (z₁ z₂ : ℝ × ℝ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f : L2R,
      c₁ • tfShift z₁ (c₂ • tfShift z₂ f) = c • tfShift (z₁ + z₂) f := by
  refine ⟨c₁ * c₂ * Complex.exp (-2 * Real.pi * Complex.I * z₁.1 * z₂.2), ?_, fun f ↦ ?_⟩
  · rw [norm_mul, norm_mul, hc₁, hc₂, one_mul, one_mul,
      mul_assoc (-2 * (Real.pi : ℂ) * Complex.I), ← Complex.ofReal_mul]
    exact norm_exp_two_pi_mul_I (z₁.1 * z₂.2)
  · rw [map_smul, smul_smul, tfShift_comp_tfShift, smul_smul, mul_assoc]

/-! ### 2. Single-Window and Multi-Window Gabor Systems and Frame Operators -/

/-- Single-window Gabor system `𝒢(g, Λ) = {π(λ) g : λ ∈ Λ}` in `L²(ℝ, ℂ)`. -/
def gaborFamily (g : L2R) (Λ : Set (ℝ × ℝ)) : Λ → L2R := fun lam ↦ tfShift lam.1 g

/-- Definitional unfolding of `gaborFamily`. -/
theorem gaborFamily_def (g : L2R) (Λ : Set (ℝ × ℝ)) :
    gaborFamily g Λ = fun lam ↦ tfShift lam.1 g := by rfl

/-- Pointwise evaluation of `gaborFamily`. -/
@[simp]
theorem gaborFamily_apply (g : L2R) (Λ : Set (ℝ × ℝ)) (lam : Λ) :
    gaborFamily g Λ lam = tfShift lam.1 g := by rfl

/-- Multi-window Gabor system `𝔊(g, Λ) = ⋃_{m ∈ ι} 𝒢(g_m, Λ)` indexed by `ι × Λ`. -/
def multiGaborFamily {ι : Type*} (g : ι → L2R) (Λ : Set (ℝ × ℝ)) : ι × Λ → L2R :=
  fun p ↦ tfShift p.2.1 (g p.1)

/-- Definitional unfolding of `multiGaborFamily`. -/
theorem multiGaborFamily_def {ι : Type*} (g : ι → L2R) (Λ : Set (ℝ × ℝ)) :
    multiGaborFamily g Λ = fun p ↦ tfShift p.2.1 (g p.1) := by rfl

/-- Pointwise evaluation of `multiGaborFamily`. -/
@[simp]
theorem multiGaborFamily_apply {ι : Type*} (g : ι → L2R) (Λ : Set (ℝ × ℝ)) (p : ι × Λ) :
    multiGaborFamily g Λ p = tfShift p.2.1 (g p.1) := by rfl

/-- Predicate that the multi-window Gabor system `multiGaborFamily g Λ` forms a Hilbert frame
of `L²(ℝ, ℂ)` with frame bounds `0 < A ≤ B`. -/
def IsGaborSystemFrame {ι : Type*} (g : ι → L2R) (Λ : Set (ℝ × ℝ)) (A B : ℝ) : Prop :=
  InnerProductSpace.IsHilbertFrame ℂ (multiGaborFamily g Λ) A B

/-- Definitional unfolding of `IsGaborSystemFrame`. -/
theorem isGaborSystemFrame_def {ι : Type*} (g : ι → L2R) (Λ : Set (ℝ × ℝ)) (A B : ℝ) :
    IsGaborSystemFrame g Λ A B =
      InnerProductSpace.IsHilbertFrame ℂ (multiGaborFamily g Λ) A B := by rfl

/-- Characterization of `IsGaborSystemFrame`. -/
@[simp]
theorem isGaborSystemFrame_iff {ι : Type*} {g : ι → L2R} {Λ : Set (ℝ × ℝ)} {A B : ℝ} :
    IsGaborSystemFrame g Λ A B ↔
      InnerProductSpace.IsHilbertFrame ℂ (multiGaborFamily g Λ) A B := by rfl

/-- Predicate that the single-window Gabor system `gaborFamily g Λ` forms a Hilbert frame
of `L²(ℝ, ℂ)` with frame bounds `0 < A ≤ B`. -/
def IsSingleGaborFrame (g : L2R) (Λ : Set (ℝ × ℝ)) (A B : ℝ) : Prop :=
  InnerProductSpace.IsHilbertFrame ℂ (gaborFamily g Λ) A B

/-- Definitional unfolding of `IsSingleGaborFrame`. -/
theorem isSingleGaborFrame_def (g : L2R) (Λ : Set (ℝ × ℝ)) (A B : ℝ) :
    IsSingleGaborFrame g Λ A B = InnerProductSpace.IsHilbertFrame ℂ (gaborFamily g Λ) A B := by rfl

/-- Characterization of `IsSingleGaborFrame`. -/
@[simp]
theorem isSingleGaborFrame_iff {g : L2R} {Λ : Set (ℝ × ℝ)} {A B : ℝ} :
    IsSingleGaborFrame g Λ A B ↔ InnerProductSpace.IsHilbertFrame ℂ (gaborFamily g Λ) A B := by rfl

/-- Bounded linear frame operator `S_{𝔊}` of a multi-window Bessel Gabor system. -/
def multiGaborFrameOp {ι : Type*} {g : ι → L2R} {Λ : Set (ℝ × ℝ)} {B : ℝ}
    (hb : InnerProductSpace.IsBesselFamily ℂ (multiGaborFamily g Λ) B) : L2R →L[ℂ] L2R :=
  hb.frameCLM

/-- Definitional unfolding of `multiGaborFrameOp`. -/
theorem multiGaborFrameOp_def {ι : Type*} {g : ι → L2R} {Λ : Set (ℝ × ℝ)} {B : ℝ}
    (hb : InnerProductSpace.IsBesselFamily ℂ (multiGaborFamily g Λ) B) :
    multiGaborFrameOp hb = hb.frameCLM := by rfl

/-- Bounded linear frame operator `S_{g, Λ}` of a single-window Bessel Gabor system. -/
def singleGaborFrameOp {g : L2R} {Λ : Set (ℝ × ℝ)} {B : ℝ}
    (hb : InnerProductSpace.IsBesselFamily ℂ (gaborFamily g Λ) B) : L2R →L[ℂ] L2R :=
  hb.frameCLM

/-- Definitional unfolding of `singleGaborFrameOp`. -/
theorem singleGaborFrameOp_def {g : L2R} {Λ : Set (ℝ × ℝ)} {B : ℝ}
    (hb : InnerProductSpace.IsBesselFamily ℂ (gaborFamily g Λ) B) :
    singleGaborFrameOp hb = hb.frameCLM := by rfl

/-- Unconditional norm-convergent series expansion of the multi-window Gabor frame operator:
`S_{𝔊} f = ∑'_{m, λ} ⟪π(λ) g_m, f⟫ • π(λ) g_m`. -/
theorem hasSum_multiGaborFrameOp {ι : Type*} {g : ι → L2R} {Λ : Set (ℝ × ℝ)} {B : ℝ}
    (hb : InnerProductSpace.IsBesselFamily ℂ (multiGaborFamily g Λ) B) (f : L2R) :
    HasSum (fun p : ι × Λ ↦ ⟪multiGaborFamily g Λ p, f⟫_ℂ • multiGaborFamily g Λ p)
      (multiGaborFrameOp hb f) := by
  simpa only [multiGaborFrameOp_def, InnerProductSpace.IsBesselFamily.frameCLM_apply,
    InnerProductSpace.IsBesselFamily.analysisCLM_apply] using
    hb.hasSum_synthesisCLM (hb.analysisCLM f)

/-- Unconditional norm-convergent series expansion of the single-window Gabor frame operator:
`S_{g, Λ} f = ∑'_{λ} ⟪π(λ) g, f⟫ • π(λ) g`. -/
theorem hasSum_singleGaborFrameOp {g : L2R} {Λ : Set (ℝ × ℝ)} {B : ℝ}
    (hb : InnerProductSpace.IsBesselFamily ℂ (gaborFamily g Λ) B) (f : L2R) :
    HasSum (fun lam : Λ ↦ ⟪gaborFamily g Λ lam, f⟫_ℂ • gaborFamily g Λ lam)
      (singleGaborFrameOp hb f) := by
  simpa only [singleGaborFrameOp_def, InnerProductSpace.IsBesselFamily.frameCLM_apply,
    InnerProductSpace.IsBesselFamily.analysisCLM_apply] using
    hb.hasSum_synthesisCLM (hb.analysisCLM f)

/-- For a finite `M`-window Bessel Gabor system, the multi-window frame operator splits as the
finite sum `S_{𝔊_M} = ∑ m : Fin M, S_{g_m, Λ}` of the individual single-window frame operators. -/
theorem multiGaborFrameOp_fin_sum {M : ℕ} {g : Fin M → L2R} {Λ : Set (ℝ × ℝ)} {B : ℝ}
    {Bm : Fin M → ℝ}
    (hb : InnerProductSpace.IsBesselFamily ℂ (multiGaborFamily g Λ) B)
    (hbm : ∀ m : Fin M, InnerProductSpace.IsBesselFamily ℂ (gaborFamily (g m) Λ) (Bm m)) :
    multiGaborFrameOp hb = ∑ m : Fin M, singleGaborFrameOp (hbm m) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [sum_apply]
  have hmulti := hasSum_multiGaborFrameOp hb f
  rw [← hmulti.tsum_eq, hmulti.summable.tsum_prod, tsum_fintype]
  exact Finset.sum_congr rfl fun m _ ↦ (hasSum_singleGaborFrameOp (hbm m) f).tsum_eq

/-! ### 3. Operator-Isomorphism Pairs and Unitary Equivalence -/

/-- A pair `(𝒰, U)` consisting of a unitary operator `𝒰 : L2R ≃ₗᵢ[ℂ] L2R` and a bijection
`U : ℝ × ℝ ≃ ℝ × ℝ` is a valid operator-isomorphism pair if `𝒰` intertwines time-frequency
shifts up to a unimodular phase factor:
`𝒰 (π(z) (𝒰⁻¹ f)) = c(z) • π(U z) f` with `‖c(z)‖ = 1` for every `z ∈ ℝ × ℝ`. -/
def IsOperatorIsoPair (𝒰 : L2R ≃ₗᵢ[ℂ] L2R) (U : ℝ × ℝ ≃ ℝ × ℝ) : Prop :=
  ∀ z : ℝ × ℝ, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f : L2R, 𝒰 (tfShift z (𝒰.symm f)) = c • tfShift (U z) f

/-- Definitional unfolding of `IsOperatorIsoPair`. -/
theorem isOperatorIsoPair_def (𝒰 : L2R ≃ₗᵢ[ℂ] L2R) (U : ℝ × ℝ ≃ ℝ × ℝ) :
    IsOperatorIsoPair 𝒰 U =
      ∀ z : ℝ × ℝ, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f : L2R, 𝒰 (tfShift z (𝒰.symm f)) = c • tfShift (U z) f :=
  by rfl

/-- Characterization of `IsOperatorIsoPair`. -/
@[simp]
theorem isOperatorIsoPair_iff {𝒰 : L2R ≃ₗᵢ[ℂ] L2R} {U : ℝ × ℝ ≃ ℝ × ℝ} :
    IsOperatorIsoPair 𝒰 U ↔
      ∀ z : ℝ × ℝ, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f : L2R, 𝒰 (tfShift z (𝒰.symm f)) = c • tfShift (U z) f :=
  by rfl

private lemma isBesselFamily_unit_smul_iff {ι : Type*} {v : ι → L2R} {u : ι → ℂ}
    (hu : ∀ i, ‖u i‖ = 1) {B : ℝ} :
    InnerProductSpace.IsBesselFamily ℂ (fun i ↦ u i • v i) B ↔
      InnerProductSpace.IsBesselFamily ℂ v B := by
  simp only [InnerProductSpace.isBesselFamily_iff]
  simp_rw [fun (x : L2R) (i : ι) ↦ show ‖⟪u i • v i, x⟫_ℂ‖ ^ 2 = ‖⟪v i, x⟫_ℂ‖ ^ 2 by
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, hu i, one_mul]]

private lemma isHilbertFrame_unit_smul_iff {ι : Type*} {v : ι → L2R} {u : ι → ℂ}
    (hu : ∀ i, ‖u i‖ = 1) {A B : ℝ} :
    InnerProductSpace.IsHilbertFrame ℂ (fun i ↦ u i • v i) A B ↔
      InnerProductSpace.IsHilbertFrame ℂ v A B := by
  simp only [InnerProductSpace.isHilbertFrame_iff]
  simp_rw [fun (x : L2R) (i : ι) ↦ show ‖⟪u i • v i, x⟫_ℂ‖ ^ 2 = ‖⟪v i, x⟫_ℂ‖ ^ 2 by
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, hu i, one_mul]]

private lemma star_mul_self_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) : starRingEnd ℂ c * c = 1 := by
  rw [RCLike.conj_mul, hc]
  norm_num

/-- A valid operator-isomorphism pair `(𝒰, U)` preserves and reflects the Bessel property for
multi-window Gabor systems. -/
theorem IsOperatorIsoPair.isBesselFamily_iff {𝒰 : L2R ≃ₗᵢ[ℂ] L2R} {U : ℝ × ℝ ≃ ℝ × ℝ}
    (hU : IsOperatorIsoPair 𝒰 U) {ι : Type*} (g : ι → L2R) (Λ : Set (ℝ × ℝ)) (B : ℝ) :
    InnerProductSpace.IsBesselFamily ℂ (multiGaborFamily (fun m ↦ 𝒰 (g m)) (U '' Λ)) B ↔
      InnerProductSpace.IsBesselFamily ℂ (multiGaborFamily g Λ) B := by
  choose c hc1 hc using hU
  let σ : ι × Λ ≃ ι × (U '' Λ) :=
    Equiv.prodCongr (Equiv.refl ι) (Equiv.Set.image U Λ U.injective)
  have hcomp : multiGaborFamily (fun m ↦ 𝒰 (g m)) (U '' Λ) ∘ σ =
      fun p : ι × Λ ↦ (c p.2.1)⁻¹ • 𝒰 (multiGaborFamily g Λ p) := by
    funext ⟨m, lam⟩
    have hrel := hc lam.1 (𝒰 (g m))
    rw [𝒰.symm_apply_apply] at hrel
    simp only [Function.comp_apply, multiGaborFamily_apply, σ, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_apply, Equiv.Set.image_apply]
    rw [hrel, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hc1]; exact one_ne_zero)),
      one_smul]
  rw [← InnerProductSpace.isBesselFamily_comp_equiv_iff σ, hcomp,
    isBesselFamily_unit_smul_iff (fun p ↦ by rw [norm_inv, hc1, inv_one]),
    InnerProductSpace.isBesselFamily_map_linearIsometryEquiv_iff 𝒰]

/-- Unitary intertwining of multi-window Gabor frame operators under a valid
operator-isomorphism pair:
`𝒰 (S_{𝔊(g, Λ)} (𝒰⁻¹ f)) = S_{𝔊(𝒰 g, U '' Λ)} f`. -/
theorem IsOperatorIsoPair.frameOp_intertwine {𝒰 : L2R ≃ₗᵢ[ℂ] L2R} {U : ℝ × ℝ ≃ ℝ × ℝ}
    (hU : IsOperatorIsoPair 𝒰 U) {ι : Type*} {g : ι → L2R} {Λ : Set (ℝ × ℝ)} {B : ℝ}
    (hb : InnerProductSpace.IsBesselFamily ℂ (multiGaborFamily g Λ) B)
    (hb' : InnerProductSpace.IsBesselFamily ℂ
      (multiGaborFamily (fun m ↦ 𝒰 (g m)) (U '' Λ)) B) (f : L2R) :
    𝒰 (multiGaborFrameOp hb (𝒰.symm f)) = multiGaborFrameOp hb' f := by
  choose c hc1 hc using hU
  let σ : ι × Λ ≃ ι × (U '' Λ) :=
    Equiv.prodCongr (Equiv.refl ι) (Equiv.Set.image U Λ U.injective)
  have hmap : HasSum (fun p : ι × Λ ↦
      ⟪multiGaborFamily g Λ p, 𝒰.symm f⟫_ℂ • 𝒰 (multiGaborFamily g Λ p))
      (𝒰 (multiGaborFrameOp hb (𝒰.symm f))) := by
    simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      map_smul] using
      (𝒰.toContinuousLinearEquiv.toContinuousLinearMap).hasSum
        (hasSum_multiGaborFrameOp hb (𝒰.symm f))
  have hterm : (fun p : ι × Λ ↦ ⟪multiGaborFamily g Λ p, 𝒰.symm f⟫_ℂ • 𝒰 (multiGaborFamily g Λ p)) =
      (fun q : ι × (U '' Λ) ↦
        ⟪multiGaborFamily (fun m ↦ 𝒰 (g m)) (U '' Λ) q, f⟫_ℂ •
          multiGaborFamily (fun m ↦ 𝒰 (g m)) (U '' Λ) q) ∘ σ := by
    funext ⟨m, lam⟩
    have hrel := hc lam.1 (𝒰 (g m))
    rw [𝒰.symm_apply_apply] at hrel
    have hinner : ⟪tfShift lam.1 (g m), 𝒰.symm f⟫_ℂ =
        starRingEnd ℂ (c lam.1) * ⟪tfShift (U lam.1) (𝒰 (g m)), f⟫_ℂ := by
      rw [← 𝒰.inner_map_map, 𝒰.apply_symm_apply, hrel, inner_smul_left]
    simp only [Function.comp_apply, multiGaborFamily_apply, σ, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_apply, Equiv.Set.image_apply]
    rw [hinner, hrel, smul_smul, mul_right_comm,
      star_mul_self_of_norm_eq_one (hc1 lam.1), one_mul]
  rw [hterm, σ.hasSum_iff] at hmap
  exact hmap.unique (hasSum_multiGaborFrameOp hb' f)

/-- A valid operator-isomorphism pair `(𝒰, U)` preserves and reflects multi-window Gabor frames
together with their exact frame bounds `A, B`. -/
theorem IsOperatorIsoPair.isGaborSystemFrame_iff {𝒰 : L2R ≃ₗᵢ[ℂ] L2R} {U : ℝ × ℝ ≃ ℝ × ℝ}
    (hU : IsOperatorIsoPair 𝒰 U) {ι : Type*} (g : ι → L2R) (Λ : Set (ℝ × ℝ)) (A B : ℝ) :
    IsGaborSystemFrame (fun m ↦ 𝒰 (g m)) (U '' Λ) A B ↔ IsGaborSystemFrame g Λ A B := by
  choose c hc1 hc using hU
  let σ : ι × Λ ≃ ι × (U '' Λ) :=
    Equiv.prodCongr (Equiv.refl ι) (Equiv.Set.image U Λ U.injective)
  have hcomp : multiGaborFamily (fun m ↦ 𝒰 (g m)) (U '' Λ) ∘ σ =
      fun p : ι × Λ ↦ (c p.2.1)⁻¹ • 𝒰 (multiGaborFamily g Λ p) := by
    funext ⟨m, lam⟩
    have hrel := hc lam.1 (𝒰 (g m))
    rw [𝒰.symm_apply_apply] at hrel
    simp only [Function.comp_apply, multiGaborFamily_apply, σ, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_apply, Equiv.Set.image_apply]
    rw [hrel, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hc1]; exact one_ne_zero)),
      one_smul]
  rw [isGaborSystemFrame_def, isGaborSystemFrame_def,
    ← InnerProductSpace.isHilbertFrame_comp_equiv_iff σ, hcomp,
    isHilbertFrame_unit_smul_iff (fun p ↦ by rw [norm_inv, hc1, inv_one]),
    InnerProductSpace.isHilbertFrame_map_linearIsometryEquiv_iff 𝒰]

/-- A valid operator-isomorphism pair `(𝒰, U)` preserves and reflects single-window Gabor frames
together with their exact frame bounds `A, B`. -/
theorem IsOperatorIsoPair.isSingleGaborFrame_iff {𝒰 : L2R ≃ₗᵢ[ℂ] L2R} {U : ℝ × ℝ ≃ ℝ × ℝ}
    (hU : IsOperatorIsoPair 𝒰 U) (g : L2R) (Λ : Set (ℝ × ℝ)) (A B : ℝ) :
    IsSingleGaborFrame (𝒰 g) (U '' Λ) A B ↔ IsSingleGaborFrame g Λ A B := by
  have huniv : ∀ (h : L2R) (Γ : Set (ℝ × ℝ)),
      IsSingleGaborFrame h Γ A B ↔ IsGaborSystemFrame (fun _ : Unit ↦ h) Γ A B := fun h Γ ↦ by
    rw [isSingleGaborFrame_def, isGaborSystemFrame_def]
    exact (InnerProductSpace.isHilbertFrame_comp_equiv_iff (Equiv.punitProd Γ)).symm
  rw [huniv, huniv]
  exact hU.isGaborSystemFrame_iff (fun _ : Unit ↦ g) Λ A B

/-- The identity pair `(id, id)` is a valid operator-isomorphism pair. -/
theorem IsOperatorIsoPair.refl :
    IsOperatorIsoPair (LinearIsometryEquiv.refl ℂ L2R) (Equiv.refl (ℝ × ℝ)) :=
  fun _ ↦ ⟨1, norm_one, fun f ↦ (one_smul ℂ (tfShift _ f)).symm⟩

/-- The inverse pair `(𝒰⁻¹, U⁻¹)` of a valid operator-isomorphism pair `(𝒰, U)` is a valid
operator-isomorphism pair. -/
theorem IsOperatorIsoPair.symm {𝒰 : L2R ≃ₗᵢ[ℂ] L2R} {U : ℝ × ℝ ≃ ℝ × ℝ}
    (hU : IsOperatorIsoPair 𝒰 U) : IsOperatorIsoPair 𝒰.symm U.symm := by
  intro z
  obtain ⟨c, hc1, hc⟩ := hU (U.symm z)
  refine ⟨c⁻¹, by rw [norm_inv, hc1, inv_one], fun f ↦ ?_⟩
  have h1 := hc (𝒰 f)
  rw [𝒰.symm_apply_apply, U.apply_symm_apply] at h1
  have h2 := congrArg 𝒰.symm h1
  rw [𝒰.symm_apply_apply, map_smul] at h2
  rw [LinearIsometryEquiv.symm_symm, h2, smul_smul,
    inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hc1]; exact one_ne_zero)), one_smul]

/-- Composition of valid operator-isomorphism pairs yields a valid operator-isomorphism pair. -/
theorem IsOperatorIsoPair.comp {𝒰₁ 𝒰₂ : L2R ≃ₗᵢ[ℂ] L2R} {U₁ U₂ : ℝ × ℝ ≃ ℝ × ℝ}
    (h₁ : IsOperatorIsoPair 𝒰₁ U₁) (h₂ : IsOperatorIsoPair 𝒰₂ U₂) :
    IsOperatorIsoPair (𝒰₂.trans 𝒰₁) (U₂.trans U₁) := by
  intro z
  obtain ⟨c₂, hc₂1, hc₂⟩ := h₂ z
  obtain ⟨c₁, hc₁1, hc₁⟩ := h₁ (U₂ z)
  refine ⟨c₂ * c₁, by rw [norm_mul, hc₂1, hc₁1, mul_one], fun f ↦ ?_⟩
  have hsymm : (𝒰₂.trans 𝒰₁).symm f = 𝒰₂.symm (𝒰₁.symm f) := rfl
  simp only [LinearIsometryEquiv.trans_apply, Equiv.trans_apply]
  rw [hsymm, hc₂ (𝒰₁.symm f), map_smul, hc₁ f, smul_smul]

/-! ### 4. Concrete Metaplectic Pairs, Fractional Fourier Transform, Iwasawa, and Shifts -/

/-- Unitary positive-scale dilation `(𝒟_a f)(t) = a^{-1/2} f(t / a)` for `0 < a`. -/
def dilateOp {a : ℝ} (ha : 0 < a) : L2R ≃ₗᵢ[ℂ] L2R := Gabor.dilateLp a ha

/-- Definitional unfolding of `dilateOp`. -/
theorem dilateOp_def {a : ℝ} (ha : 0 < a) : dilateOp ha = Gabor.dilateLp a ha := by rfl

/-- Pointwise evaluation of `dilateOp`. -/
@[simp]
theorem dilateOp_apply {a : ℝ} (ha : 0 < a) (f : L2R) :
    dilateOp ha f = Gabor.dilateLp a ha f := by rfl

/-- Inverse of `dilateOp ha` is `dilateOp (inv_pos.mpr ha)`. -/
@[simp]
theorem dilateOp_symm {a : ℝ} (ha : 0 < a) :
    (dilateOp ha).symm = dilateOp (inv_pos.mpr ha) :=
  Gabor.dilateLp_symm ha

/-- Symplectic dilation matrix `D_a = diag(a, a⁻¹)` acting on `ℝ × ℝ` for `0 < a`. -/
def dilatePlane {a : ℝ} (ha : 0 < a) : ℝ × ℝ ≃ ℝ × ℝ where
  toFun z := (a * z.1, a⁻¹ * z.2)
  invFun z := (a⁻¹ * z.1, a * z.2)
  left_inv z := by ext <;> simp [inv_mul_cancel_left₀ ha.ne', mul_inv_cancel_left₀ ha.ne']
  right_inv z := by ext <;> simp [mul_inv_cancel_left₀ ha.ne', inv_mul_cancel_left₀ ha.ne']

/-- Definitional unfolding of `dilatePlane`. -/
theorem dilatePlane_def {a : ℝ} (ha : 0 < a) (z : ℝ × ℝ) :
    dilatePlane ha z = (a * z.1, a⁻¹ * z.2) := by rfl

/-- Pointwise evaluation of `dilatePlane`. -/
@[simp]
theorem dilatePlane_apply {a : ℝ} (ha : 0 < a) (z : ℝ × ℝ) :
    dilatePlane ha z = (a * z.1, a⁻¹ * z.2) := by rfl

/-- Pointwise inverse evaluation of `dilatePlane`. -/
@[simp]
theorem dilatePlane_symm_apply {a : ℝ} (ha : 0 < a) (z : ℝ × ℝ) :
    (dilatePlane ha).symm z = (a⁻¹ * z.1, a * z.2) := by rfl

/-- `(𝒟_a, D_a)` is a valid operator-isomorphism pair for every `a > 0`. -/
theorem isOperatorIsoPair_dilate {a : ℝ} (ha : 0 < a) :
    IsOperatorIsoPair (dilateOp ha) (dilatePlane ha) := by
  intro z
  refine ⟨1, norm_one, fun f ↦ ?_⟩
  rw [one_smul, dilateOp_apply, Gabor.dilateLp_def, tfShift_def,
    Gabor.dilateLinearIsometryEquiv_timeFreqShiftLp (inv_ne_zero ha.ne'),
    ← Gabor.dilateLp_def a ha, ← dilateOp_apply, LinearIsometryEquiv.apply_symm_apply,
    div_inv_eq_mul, mul_comm z.1 a]
  rfl

/-- Unitary chirp multiplication `(𝒱_q f)(t) = exp(π i q t²) f(t)` on `L²(ℝ, ℂ)`. -/
def chirpOp (q : ℝ) : L2R ≃ₗᵢ[ℂ] L2R := MeasureTheory.chirpMulLIE (2 * Real.pi * q)

/-- Definitional unfolding of `chirpOp`. -/
theorem chirpOp_def (q : ℝ) : chirpOp q = MeasureTheory.chirpMulLIE (2 * Real.pi * q) := by rfl

/-- Pointwise evaluation of `chirpOp`. -/
@[simp]
theorem chirpOp_apply (q : ℝ) (f : L2R) :
    chirpOp q f = MeasureTheory.chirpMulLIE (2 * Real.pi * q) f := by rfl

/-- Inverse of `chirpOp q` is `chirpOp (-q)`. -/
@[simp]
theorem chirpOp_symm (q : ℝ) : (chirpOp q).symm = chirpOp (-q) := by
  rw [chirpOp_def, chirpOp_def, MeasureTheory.chirpMulLIE_symm]
  congr 1; ring

/-- Symplectic lower-triangular shear `V_q = [[1, 0], [q, 1]]` acting on `ℝ × ℝ`. -/
def chirpPlane (q : ℝ) : ℝ × ℝ ≃ ℝ × ℝ where
  toFun z := (z.1, q * z.1 + z.2)
  invFun z := (z.1, -q * z.1 + z.2)
  left_inv z := by ext <;> ring
  right_inv z := by ext <;> ring

/-- Definitional unfolding of `chirpPlane`. -/
theorem chirpPlane_def (q : ℝ) (z : ℝ × ℝ) : chirpPlane q z = (z.1, q * z.1 + z.2) := by rfl

/-- Pointwise evaluation of `chirpPlane`. -/
@[simp]
theorem chirpPlane_apply (q : ℝ) (z : ℝ × ℝ) :
    chirpPlane q z = (z.1, q * z.1 + z.2) := by rfl

/-- Pointwise inverse evaluation of `chirpPlane`. -/
@[simp]
theorem chirpPlane_symm_apply (q : ℝ) (z : ℝ × ℝ) :
    (chirpPlane q).symm z = (z.1, -q * z.1 + z.2) := by rfl

/-- `(𝒱_q, V_q)` is a valid operator-isomorphism pair for every `q : ℝ`. -/
theorem isOperatorIsoPair_chirp (q : ℝ) :
    IsOperatorIsoPair (chirpOp q) (chirpPlane q) := by
  intro z
  let c : ℂ := Complex.exp (-Real.pi * Complex.I * (q : ℂ) * (z.1 : ℂ) ^ 2)
  have hc : ‖c‖ = 1 := by
    dsimp only [c]
    rw [show -Real.pi * Complex.I * (q : ℂ) * (z.1 : ℂ) ^ 2 =
        ((-Real.pi * q * z.1 ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  refine ⟨c, hc, fun f ↦ Lp.ext ?_⟩
  have hqmp := (measurePreserving_sub_right (volume : Measure ℝ) z.1).quasiMeasurePreserving
  filter_upwards
    [MeasureTheory.coeFn_chirpMulLIE (2 * Real.pi * q) (tfShift z ((chirpOp q).symm f)),
    Gabor.coeFn_timeFreqShiftLp z.1 z.2 ((chirpOp q).symm f),
    hqmp.ae_eq_comp (MeasureTheory.coeFn_chirpMulLIE (2 * Real.pi * (-q)) f),
    Lp.coeFn_smul c (tfShift (chirpPlane q z) f),
    Gabor.coeFn_timeFreqShiftLp z.1 (q * z.1 + z.2) f] with t h1 h2 h3 h4 h5
  simp only [chirpOp_apply, chirpOp_symm, tfShift_def, Function.comp_apply,
    Gabor.timeFreqShiftFun_apply, Pi.smul_apply, smul_eq_mul, chirpPlane_apply]
    at h1 h2 h3 h4 h5 ⊢
  rw [h1, h2, h3, h4, h5, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add,
    ← mul_assoc c, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Unitary fractional Fourier transform `ℱ_r : L²(ℝ, ℂ) ≃ₗᵢ[ℂ] L²(ℝ, ℂ)` of order `r : ℝ`. -/
def frftOp (r : ℝ) : L2R ≃ₗᵢ[ℂ] L2R := Gabor.fractionalFourier r

/-- Definitional unfolding of `frftOp`. -/
theorem frftOp_def (r : ℝ) : frftOp r = Gabor.fractionalFourier r := by rfl

/-- Pointwise evaluation of `frftOp`. -/
@[simp]
theorem frftOp_apply (r : ℝ) (f : L2R) : frftOp r f = Gabor.fractionalFourier r f := by rfl

/-- Inverse of `frftOp r` is `frftOp (-r)`. -/
@[simp]
theorem frftOp_symm (r : ℝ) : (frftOp r).symm = frftOp (-r) := Gabor.fractionalFourier_symm r

/-- Clockwise planar rotation `R_r(x, ω) = (x cos r + ω sin r, -x sin r + ω cos r)` on `ℝ × ℝ`. -/
def rotPlaneClockwise (r : ℝ) : ℝ × ℝ ≃ ℝ × ℝ := Gabor.rotPlaneEquiv (-r)

/-- Definitional unfolding of `rotPlaneClockwise`. -/
theorem rotPlaneClockwise_def (r : ℝ) : rotPlaneClockwise r = Gabor.rotPlaneEquiv (-r) := by rfl

/-- Pointwise evaluation of `rotPlaneClockwise`. -/
@[simp]
theorem rotPlaneClockwise_apply (r : ℝ) (z : ℝ × ℝ) :
    rotPlaneClockwise r z =
      (z.1 * Real.cos r + z.2 * Real.sin r, -z.1 * Real.sin r + z.2 * Real.cos r) := by
  simp only [rotPlaneClockwise_def, Gabor.rotPlaneEquiv_apply, Gabor.rotPlane_apply, Real.cos_neg,
    Real.sin_neg]
  ext <;> dsimp only <;> ring

/-- Pointwise inverse evaluation of `rotPlaneClockwise`. -/
@[simp]
theorem rotPlaneClockwise_symm_apply (r : ℝ) (z : ℝ × ℝ) :
    (rotPlaneClockwise r).symm z = rotPlaneClockwise (-r) z := by
  simp [rotPlaneClockwise_def]

/-- At order `r = 0`, `ℱ_0` is the identity on `L²(ℝ, ℂ)`. -/
theorem frftOp_zero (f : L2R) : frftOp 0 f = f := Gabor.fractionalFourier_zero_apply f

/-- At order `r = π / 2`, `ℱ_{π/2}` is the `L²` Fourier transform. -/
theorem frftOp_pi_div_two : frftOp (Real.pi / 2) = Lp.fourierTransformₗᵢ ℝ ℂ :=
  Gabor.fractionalFourier_pi_div_two

/-- At order `r = π`, `ℱ_π` is spatial reflection `f ↦ f(-·)`. -/
theorem frftOp_pi : frftOp Real.pi = Gabor.reflectLp := Gabor.fractionalFourier_pi

/-- At order `r = 3π / 2`, `ℱ_{3π/2}` is spatial reflection composed with the Fourier transform. -/
theorem frftOp_three_pi_div_two (f : L2R) :
    frftOp (3 * Real.pi / 2) f = Gabor.reflectLp (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
  rw [show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring, frftOp_apply,
    Gabor.fractionalFourier_add, Gabor.fractionalFourier_pi, Gabor.fractionalFourier_pi_div_two]

/-- Additive semigroup law `ℱ_{r₁ + r₂} = ℱ_{r₁} ∘ ℱ_{r₂}`. -/
theorem frftOp_add (r₁ r₂ : ℝ) (f : L2R) : frftOp (r₁ + r₂) f = frftOp r₁ (frftOp r₂ f) :=
  Gabor.fractionalFourier_add r₁ r₂ f

private lemma frftOp_tfShift_rot (r : ℝ) (z : ℝ × ℝ) (f : L2R) :
    frftOp r (tfShift z f) =
      Complex.exp (Real.pi * Complex.I *
        (z.1 * z.2 - (rotPlaneClockwise r z).1 * (rotPlaneClockwise r z).2)) •
        tfShift (rotPlaneClockwise r z) (frftOp r f) := by
  have hrot : Gabor.rotPlane r (rotPlaneClockwise r z) = z := by
    rw [rotPlaneClockwise_def, Gabor.rotPlaneEquiv_apply, ← Gabor.rotPlane_add, add_neg_cancel,
      Gabor.rotPlane_zero]
  have h := Gabor.fractionalFourier_timeFreqShiftLp_rot r
    (rotPlaneClockwise r z).1 (rotPlaneClockwise r z).2 f
  rw [hrot] at h
  exact h

/-- Intertwining of the fractional Fourier transform with translations:
`ℱ_r (𝒯_x f) = exp(π i x² sin r cos r) • ℳ_{-x sin r} (𝒯_{x cos r} (ℱ_r f))`. -/
theorem frftOp_translateOp (r x : ℝ) (f : L2R) :
    frftOp r (translateOp x f) =
      Complex.exp (Real.pi * Complex.I * x ^ 2 * Real.sin r * Real.cos r) •
        modulateOp (-x * Real.sin r) (translateOp (x * Real.cos r) (frftOp r f)) := by
  have h := frftOp_tfShift_rot r (x, 0) f
  simp only [tfShift_apply, modulateOp_zero, rotPlaneClockwise_apply, zero_mul, add_zero] at h
  rw [h]
  congr 2
  push_cast
  ring

/-- Intertwining of the fractional Fourier transform with modulations:
`ℱ_r (ℳ_ω f) = exp(-π i ω² sin r cos r) • ℳ_{ω cos r} (𝒯_{ω sin r} (ℱ_r f))`. -/
theorem frftOp_modulateOp (r ω : ℝ) (f : L2R) :
    frftOp r (modulateOp ω f) =
      Complex.exp (-Real.pi * Complex.I * ω ^ 2 * Real.sin r * Real.cos r) •
        modulateOp (ω * Real.cos r) (translateOp (ω * Real.sin r) (frftOp r f)) := by
  have h := frftOp_tfShift_rot r (0, ω) f
  simp only [tfShift_apply, translateOp_zero, rotPlaneClockwise_apply, zero_mul, zero_add,
    neg_zero] at h
  rw [h]
  congr 2
  push_cast
  ring

/-- `(ℱ_r, R_r)` is a valid operator-isomorphism pair for every `r : ℝ`. -/
theorem isOperatorIsoPair_frft (r : ℝ) :
    IsOperatorIsoPair (frftOp r) (rotPlaneClockwise r) := by
  intro z
  let c : ℂ := Complex.exp (Real.pi * Complex.I *
    (z.1 * z.2 - (rotPlaneClockwise r z).1 * (rotPlaneClockwise r z).2))
  have hc : ‖c‖ = 1 := by
    dsimp only [c]
    rw [show Real.pi * Complex.I *
          (z.1 * z.2 - (rotPlaneClockwise r z).1 * (rotPlaneClockwise r z).2) =
        ((Real.pi * (z.1 * z.2 - (rotPlaneClockwise r z).1 * (rotPlaneClockwise r z).2) : ℝ) :
          ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  refine ⟨c, hc, fun f ↦ ?_⟩
  rw [frftOp_tfShift_rot, LinearIsometryEquiv.apply_symm_apply]

/-- Unitary intertwining of single-window Gabor frame operators under the fractional Fourier
transform: `ℱ_r (S_{g, Λ} (ℱ_r⁻¹ f)) = S_{ℱ_r g, R_r '' Λ} f`. -/
theorem frftOp_frameOp_intertwine (r : ℝ) {g : L2R} {Λ : Set (ℝ × ℝ)} {B : ℝ}
    (hb : InnerProductSpace.IsBesselFamily ℂ (gaborFamily g Λ) B)
    (hb' : InnerProductSpace.IsBesselFamily ℂ
      (gaborFamily (frftOp r g) (rotPlaneClockwise r '' Λ)) B) (f : L2R) :
    frftOp r (singleGaborFrameOp hb ((frftOp r).symm f)) = singleGaborFrameOp hb' f := by
  let σ : Unit × Λ ≃ Λ := Equiv.punitProd Λ
  let σ' : Unit × (rotPlaneClockwise r '' Λ) ≃ (rotPlaneClockwise r '' Λ) :=
    Equiv.punitProd (rotPlaneClockwise r '' Λ)
  have hbm : InnerProductSpace.IsBesselFamily ℂ (multiGaborFamily (fun _ : Unit ↦ g) Λ) B :=
    (InnerProductSpace.isBesselFamily_comp_equiv_iff σ.symm).mp hb
  have hbm' : InnerProductSpace.IsBesselFamily ℂ
      (multiGaborFamily (fun _ : Unit ↦ frftOp r g) (rotPlaneClockwise r '' Λ)) B :=
    (InnerProductSpace.isBesselFamily_comp_equiv_iff σ'.symm).mp hb'
  have h1 : singleGaborFrameOp hb ((frftOp r).symm f) =
      multiGaborFrameOp hbm ((frftOp r).symm f) := by
    refine (hasSum_singleGaborFrameOp hb ((frftOp r).symm f)).unique ?_
    exact (σ.hasSum_iff.mp (hasSum_multiGaborFrameOp hbm ((frftOp r).symm f)))
  have h2 : singleGaborFrameOp hb' f = multiGaborFrameOp hbm' f := by
    refine (hasSum_singleGaborFrameOp hb' f).unique ?_
    exact (σ'.hasSum_iff.mp (hasSum_multiGaborFrameOp hbm' f))
  rw [h1, h2]
  exact (isOperatorIsoPair_frft r).frameOp_intertwine hbm hbm' f

/-- Iwasawa decomposition of `SL(2, ℝ)`: every `A : SL(2, ℝ)` factors on `ℝ × ℝ` as
`R_r ∘ V_q ∘ D_a` for some `r, q : ℝ` and `a > 0`. -/
theorem exists_iwasawa_sl2 (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    ∃ (r q a : ℝ) (ha : 0 < a), ∀ x ω : ℝ,
      rotPlaneClockwise r (chirpPlane q (dilatePlane ha (x, ω))) =
        (A 0 0 * x + A 0 1 * ω, A 1 0 * x + A 1 1 * ω) := by
  let α : ℝ := A 0 0
  let β : ℝ := A 0 1
  let γ : ℝ := A 1 0
  let δ : ℝ := A 1 1
  have hdet : α * δ - β * γ = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe A
    rw [Matrix.det_fin_two] at h
    exact h
  let w : ℂ := (δ : ℂ) + (β : ℂ) * Complex.I
  have hnorm_sq : ‖w‖ ^ 2 = β ^ 2 + δ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [w, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0, norm_zero] at hnorm_sq
    have hβ0 : β = 0 := by nlinarith [sq_nonneg β, sq_nonneg δ]
    have hδ0 : δ = 0 := by nlinarith [sq_nonneg β, sq_nonneg δ]
    rw [hβ0, hδ0] at hdet
    norm_num at hdet
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let a : ℝ := ‖w‖⁻¹
  have ha : 0 < a := inv_pos.mpr hnorm_pos
  let r : ℝ := Complex.arg w
  let q : ℝ := α * β + γ * δ
  have hcos : Real.cos r = a * δ := by
    have h := Complex.cos_arg hw_ne
    have hre : w.re = δ := by simp [w]
    rw [hre, div_eq_inv_mul] at h
    exact h
  have hsin : Real.sin r = a * β := by
    have h := Complex.sin_arg w
    have him : w.im = β := by simp [w]
    rw [him, div_eq_inv_mul] at h
    exact h
  have ha_sq : a ^ 2 * (β ^ 2 + δ ^ 2) = 1 := by
    dsimp only [a]
    rw [inv_pow, ← hnorm_sq, inv_mul_cancel₀ (pow_ne_zero 2 hnorm_pos.ne')]
  refine ⟨r, q, a, ha, fun x ω ↦ ?_⟩
  simp only [dilatePlane_apply, chirpPlane_apply, rotPlaneClockwise_apply, hcos, hsin]
  ext <;> dsimp only
  · have hcol1 : a * x * (a * δ) + (q * (a * x) + a⁻¹ * ω) * (a * β) =
        α * x + β * ω := by
      have h1 : a * (a * δ + q * (a * β)) = α := by
        dsimp only [q]
        linear_combination α * ha_sq - (a ^ 2 * δ) * hdet
      have h2 : a⁻¹ * (a * β) = β := inv_mul_cancel_left₀ ha.ne' β
      linear_combination x * h1 + ω * h2
    exact hcol1
  · have hcol2 : -(a * x) * (a * β) + (q * (a * x) + a⁻¹ * ω) * (a * δ) =
        γ * x + δ * ω := by
      have h1 : a * (-(a * β) + q * (a * δ)) = γ := by
        dsimp only [q]
        linear_combination γ * ha_sq + (a ^ 2 * β) * hdet
      have h2 : a⁻¹ * (a * δ) = δ := inv_mul_cancel_left₀ ha.ne' δ
      linear_combination x * h1 + ω * h2
    exact hcol2

/-- Shift invariance of single-window Gabor frames: `𝒢(π(z) g, Λ)` is an `(A, B)`-frame if and
only if `𝒢(g, Λ + z)` is an `(A, B)`-frame. -/
theorem isSingleGaborFrame_tfShift_iff (z : ℝ × ℝ) (g : L2R) (Λ : Set (ℝ × ℝ)) (A B : ℝ) :
    IsSingleGaborFrame (tfShift z g) Λ A B ↔ IsSingleGaborFrame g ((· + z) '' Λ) A B := by
  let σ : Λ ≃ ((· + z) '' Λ) := Equiv.Set.image (· + z) Λ (add_left_injective z)
  let u : Λ → ℂ := fun lam ↦ Complex.exp (-2 * Real.pi * Complex.I * lam.1.1 * z.2)
  have hu : ∀ lam : Λ, ‖u lam‖ = 1 := fun lam ↦ by
    dsimp only [u]
    rw [mul_assoc (-2 * (Real.pi : ℂ) * Complex.I), ← Complex.ofReal_mul]
    exact norm_exp_two_pi_mul_I (lam.1.1 * z.2)
  have hcomp : gaborFamily (tfShift z g) Λ =
      fun lam : Λ ↦ u lam • (gaborFamily g ((· + z) '' Λ) ∘ σ) lam := by
    funext lam
    simp only [gaborFamily_apply, Function.comp_apply, σ, Equiv.Set.image_apply, u]
    exact tfShift_comp_tfShift lam.1 z g
  simp only [isSingleGaborFrame_iff]
  rw [hcomp, isHilbertFrame_unit_smul_iff hu, InnerProductSpace.isHilbertFrame_comp_equiv_iff σ]

/-- Equality of single-window Gabor frame operators under time-frequency shift of the window:
`S_{π(z) g, Λ} = S_{g, Λ + z}`. -/
theorem singleGaborFrameOp_tfShift_eq {z : ℝ × ℝ} {g : L2R} {Λ : Set (ℝ × ℝ)} {B : ℝ}
    (hb : InnerProductSpace.IsBesselFamily ℂ (gaborFamily (tfShift z g) Λ) B)
    (hb' : InnerProductSpace.IsBesselFamily ℂ (gaborFamily g ((· + z) '' Λ)) B) :
    singleGaborFrameOp hb = singleGaborFrameOp hb' := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  let σ : Λ ≃ ((· + z) '' Λ) := Equiv.Set.image (· + z) Λ (add_left_injective z)
  let u : Λ → ℂ := fun lam ↦ Complex.exp (-2 * Real.pi * Complex.I * lam.1.1 * z.2)
  have hu : ∀ lam : Λ, ‖u lam‖ = 1 := fun lam ↦ by
    dsimp only [u]
    rw [mul_assoc (-2 * (Real.pi : ℂ) * Complex.I), ← Complex.ofReal_mul]
    exact norm_exp_two_pi_mul_I (lam.1.1 * z.2)
  have hsum := hasSum_singleGaborFrameOp hb f
  have hterm :
      (fun lam : Λ ↦ ⟪gaborFamily (tfShift z g) Λ lam, f⟫_ℂ • gaborFamily (tfShift z g) Λ lam) =
      (fun μ : ((· + z) '' Λ) ↦ ⟪gaborFamily g ((· + z) '' Λ) μ, f⟫_ℂ •
        gaborFamily g ((· + z) '' Λ) μ) ∘ σ := by
    funext lam
    have hrel : gaborFamily (tfShift z g) Λ lam =
        u lam • gaborFamily g ((· + z) '' Λ) (σ lam) := by
      simp only [gaborFamily_apply, σ, Equiv.Set.image_apply, u]
      exact tfShift_comp_tfShift lam.1 z g
    simp only [Function.comp_apply]
    rw [hrel, inner_smul_left, smul_smul, mul_right_comm,
      star_mul_self_of_norm_eq_one (hu lam), one_mul]
  rw [hterm, σ.hasSum_iff] at hsum
  exact hsum.unique (hasSum_singleGaborFrameOp hb' f)

end Papers.arxiv_2502_08358
