module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyun Xu, Ming Xu, "Left invariant complex
   Finsler metrics on a complex Lie group", arXiv:2512.19353v2, https://arxiv.org/abs/2512.19353v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_19353.Defs
public import PaperLib.Geometry.Finsler.Complex.Metric
public import PaperLib.Geometry.Manifold.HolomorphicCompleteLift
public import PaperLib.Geometry.Manifold.HolomorphicVectorField
public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Lie.Basic
public import TauCeti.Geometry.Lie.RightInvariantVectorField

import PaperLib.Geometry.Manifold.RealCompleteLift
import PaperLib.Geometry.Manifold.TangentAlmostComplex
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Complex.Pseudoconvex
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Lie.InvariantVectorField.Commutation
import TauCeti.Geometry.Lie.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Left-Invariant Complex Finsler Metrics and Invariant Frames for `arXiv:2512.19353`

Section 3.1 (Lemmas 3.1–3.3) and Section 3.2 (invariant frames, Lemma 3.4(1)–(3)) of
`arXiv:2512.19353` in `namespace Papers.arxiv_2512_19353`, under standard Lean axioms.
-/

public section

open Bundle Complex Filter Function Manifold Matrix Set TauCeti Topology VectorField
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace Papers.arxiv_2512_19353

section Section31

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]

private lemma real_mfderiv_of_eq {f : G → G} {g : G}
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) f 1) (hfg : f 1 = g)
    (v : GroupLieAlgebra 𝓘(ℂ, E) G) :
    (tangentSpaceCastModel 𝓘(ℝ, E) g).symm
        (tangentSpaceCastModel 𝓘(ℂ, E) g (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f 1 v)) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f 1
        ((tangentSpaceCastModel 𝓘(ℝ, E) 1).symm (tangentSpaceCastModel 𝓘(ℂ, E) 1 v)) := by
  subst hfg; simpa only [TauCeti.tangentSpaceRestrictScalarsSelfLinearEquiv_apply,
    AddEquiv.apply_symm_apply] using hf.mfderiv_restrictScalarsSelf_apply ℝ
    ((RestrictScalars.addEquiv ℝ ℂ (TangentSpace 𝓘(ℂ, E) (1 : G))).symm v)

private lemma realVectorField_mulInvariantVectorField [LieGroup 𝓘(ℂ, E) ∞ G]
    (v : GroupLieAlgebra 𝓘(ℂ, E) G) :
    Manifold.realVectorField (mulInvariantVectorField (I := 𝓘(ℂ, E)) (G := G) v) =
      mulInvariantVectorField (I := 𝓘(ℝ, E)) (G := G)
        ((tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).symm
          (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G) v)) := funext fun g ↦ by
  rw [Manifold.realVectorField_apply, GroupLieAlgebra.mulInvariantVectorField_apply,
    GroupLieAlgebra.mulInvariantVectorField_apply]
  exact real_mfderiv_of_eq ((contMDiff_mul_left (I := 𝓘(ℂ, E)) (n := ∞) (a := g)).mdifferentiable
    (by simp) 1) (mul_one g) v

private lemma realVectorField_mulRightInvariantVectorField [LieGroup 𝓘(ℂ, E) ∞ G]
    (v : GroupLieAlgebra 𝓘(ℂ, E) G) :
    Manifold.realVectorField (mulRightInvariantVectorField (I := 𝓘(ℂ, E)) (G := G) v) =
      mulRightInvariantVectorField (I := 𝓘(ℝ, E)) (G := G)
        ((tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).symm
          (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G) v)) := funext fun g ↦ by
  rw [Manifold.realVectorField_apply, mulRightInvariantVectorField_apply,
    mulRightInvariantVectorField_apply]
  exact real_mfderiv_of_eq ((contMDiff_mul_right (I := 𝓘(ℂ, E)) (n := ∞) (a := g)).mdifferentiable
    (by simp) 1) (one_mul g) v

/-- Every canonical left-invariant vector field `mulInvariantVectorField v` is left invariant. -/
theorem isLeftInvariantVectorField_mulInvariantVectorField [LieGroup 𝓘(ℂ, E) ∞ G]
    (v : GroupLieAlgebra 𝓘(ℂ, E) G) :
    IsLeftInvariantVectorField (mulInvariantVectorField (I := 𝓘(ℂ, E)) (G := G) v) := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := LieGroup.restrictScalars_self ℝ (𝕜 := ℂ)
  let _ : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  exact (isLeftInvariantVectorField_iff _).mpr fun g ↦ by
    rw [realVectorField_mulInvariantVectorField]; exact mpullback_mulInvariantVectorField g _

/-- A $(1,0)$-field $V$ is left invariant iff it equals `mulInvariantVectorField (V 1)`. -/
theorem isLeftInvariantVectorField_iff_eq_mulInvariant [LieGroup 𝓘(ℂ, E) ∞ G]
    (V : ∀ g : G, TangentSpace 𝓘(ℂ, E) g) :
    IsLeftInvariantVectorField V ↔
      V = mulInvariantVectorField (I := 𝓘(ℂ, E)) (G := G) (V 1) := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := LieGroup.restrictScalars_self ℝ (𝕜 := ℂ)
  let _ : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  refine ⟨fun hV ↦ ?_, fun hV ↦ hV ▸ isLeftInvariantVectorField_mulInvariantVectorField (V 1)⟩
  have hreal : Manifold.realVectorField V =
      Manifold.realVectorField (mulInvariantVectorField (I := 𝓘(ℂ, E)) (G := G) (V 1)) :=
    funext fun g ↦ by
      rw [realVectorField_mulInvariantVectorField, ← Manifold.realVectorField_apply,
        mulInvariantVectorField_eq_mpullback (I := 𝓘(ℝ, E)) g (Manifold.realVectorField V),
        congrFun ((isLeftInvariantVectorField_iff V).mp hV g⁻¹) g]
  simpa using congrArg Manifold.ofRealVectorField hreal

/-- Every canonical right-invariant field `mulRightInvariantVectorField v` is right invariant. -/
theorem isRightInvariantVectorField_mulRightInvariantVectorField [LieGroup 𝓘(ℂ, E) ∞ G]
    (v : GroupLieAlgebra 𝓘(ℂ, E) G) :
    IsRightInvariantVectorField (mulRightInvariantVectorField (I := 𝓘(ℂ, E)) (G := G) v) := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := LieGroup.restrictScalars_self ℝ (𝕜 := ℂ)
  let _ : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  exact (isRightInvariantVectorField_iff _).mpr fun g ↦ by
    rw [realVectorField_mulRightInvariantVectorField]
    exact mpullback_mulRightInvariantVectorField g _

/-- A $(1,0)$-field $V$ is right invariant iff it equals `mulRightInvariantVectorField (V 1)`. -/
theorem isRightInvariantVectorField_iff_eq_mulRightInvariant [LieGroup 𝓘(ℂ, E) ∞ G]
    (V : ∀ g : G, TangentSpace 𝓘(ℂ, E) g) :
    IsRightInvariantVectorField V ↔
      V = mulRightInvariantVectorField (I := 𝓘(ℂ, E)) (G := G) (V 1) := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := LieGroup.restrictScalars_self ℝ (𝕜 := ℂ)
  let _ : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  refine ⟨fun hV ↦ ?_,
    fun hV ↦ hV ▸ isRightInvariantVectorField_mulRightInvariantVectorField (V 1)⟩
  have hreal : Manifold.realVectorField V = Manifold.realVectorField
      (mulRightInvariantVectorField (I := 𝓘(ℂ, E)) (G := G) (V 1)) := funext fun g ↦ by
    rw [realVectorField_mulRightInvariantVectorField, ← Manifold.realVectorField_apply,
      mulRightInvariantVectorField_eq_mpullback (I := 𝓘(ℝ, E)) g (Manifold.realVectorField V),
      congrFun ((isRightInvariantVectorField_iff V).mp hV g⁻¹) g]
  simpa using congrArg Manifold.ofRealVectorField hreal

/-- **Lemma 3.1** (left case): every left-invariant complex vector field is holomorphic. -/
theorem contMDiff_of_isLeftInvariantVectorField [LieGroup 𝓘(ℂ, E) ∞ G]
    {V : ∀ g : G, TangentSpace 𝓘(ℂ, E) g} (hV : IsLeftInvariantVectorField V) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞ (fun g ↦ (⟨g, V g⟩ : TangentBundle 𝓘(ℂ, E) G)) := by
  rw [(isLeftInvariantVectorField_iff_eq_mulInvariant V).mp hV]
  exact contMDiff_mulInvariantVectorField_infty (V 1)

/-- **Lemma 3.1** (right case): every right-invariant complex vector field is holomorphic. -/
theorem contMDiff_of_isRightInvariantVectorField [LieGroup 𝓘(ℂ, E) ∞ G]
    {V : ∀ g : G, TangentSpace 𝓘(ℂ, E) g} (hV : IsRightInvariantVectorField V) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞ (fun g ↦ (⟨g, V g⟩ : TangentBundle 𝓘(ℂ, E) G)) := by
  rw [(isRightInvariantVectorField_iff_eq_mulRightInvariant V).mp hV]
  exact contMDiff_mulRightInvariantVectorField_infty (V 1)

/-- **Lemma 3.2** (left case): if $V$ is left invariant, so is $\sqrt{-1} V$. -/
theorem IsLeftInvariantVectorField.smul_I [LieGroup 𝓘(ℂ, E) ∞ G]
    {V : ∀ g : G, TangentSpace 𝓘(ℂ, E) g} (hV : IsLeftInvariantVectorField V) :
    IsLeftInvariantVectorField (Complex.I • V) := by
  rw [show Complex.I • V = mulInvariantVectorField (I := 𝓘(ℂ, E)) (G := G) (Complex.I • V 1) by
    rw [mulInvariantVectorField_smul, ← (isLeftInvariantVectorField_iff_eq_mulInvariant V).mp hV]]
  exact isLeftInvariantVectorField_mulInvariantVectorField _

/-- **Lemma 3.2** (right case): if $V$ is right invariant, so is $\sqrt{-1} V$. -/
theorem IsRightInvariantVectorField.smul_I [LieGroup 𝓘(ℂ, E) ∞ G]
    {V : ∀ g : G, TangentSpace 𝓘(ℂ, E) g} (hV : IsRightInvariantVectorField V) :
    IsRightInvariantVectorField (Complex.I • V) := by
  rw [show Complex.I • V =
      mulRightInvariantVectorField (I := 𝓘(ℂ, E)) (G := G) (Complex.I • V 1) by
    rw [mulRightInvariantVectorField_smul,
      ← (isRightInvariantVectorField_iff_eq_mulRightInvariant V).mp hV]]
  exact isRightInvariantVectorField_mulRightInvariantVectorField _

private lemma ofReal_complexStructure_eq_I_smul [LieGroup 𝓘(ℂ, E) ∞ G]
    (V : ∀ g : G, TangentSpace 𝓘(ℂ, E) g) :
    Manifold.ofRealVectorField (fun x ↦ TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
      E G x (Manifold.realVectorField V x)) = Complex.I • V := by
  rw [show (fun x ↦ TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G x
      (Manifold.realVectorField V x)) = Manifold.realVectorField (Complex.I • V) from
    funext fun x ↦ (Manifold.realVectorField_I_smul V x).symm,
    Manifold.ofRealVectorField_realVectorField]

/-- **Lemma 3.2** ($J$-form, left): $J(V^\circ) = (\sqrt{-1} V)^\circ$ is left invariant. -/
theorem isLeftInvariantVectorField_ofReal_complexStructure [LieGroup 𝓘(ℂ, E) ∞ G]
    {V : ∀ g : G, TangentSpace 𝓘(ℂ, E) g} (hV : IsLeftInvariantVectorField V) :
    IsLeftInvariantVectorField (Manifold.ofRealVectorField (fun x ↦
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G x
        (Manifold.realVectorField V x))) :=
  (ofReal_complexStructure_eq_I_smul V).symm ▸ hV.smul_I

/-- **Lemma 3.2** ($J$-form, right): $J(V^\circ) = (\sqrt{-1} V)^\circ$ is right invariant. -/
theorem isRightInvariantVectorField_ofReal_complexStructure [LieGroup 𝓘(ℂ, E) ∞ G]
    {V : ∀ g : G, TangentSpace 𝓘(ℂ, E) g} (hV : IsRightInvariantVectorField V) :
    IsRightInvariantVectorField (Manifold.ofRealVectorField (fun x ↦
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G x
        (Manifold.realVectorField V x))) :=
  (ofReal_complexStructure_eq_I_smul V).symm ▸ hV.smul_I

/-- A complex Minkowski norm on $E \cong \mathfrak{g}$ induces a complex Finsler metric on $G$. -/
theorem isComplexFinslerMetric_leftInvariantComplexFinsler [LieGroup 𝓘(ℂ, E) ∞ G]
    {F₀ : E → ℝ} (hF₀ : ComplexFinsler.IsComplexMinkowskiNorm F₀) :
    ComplexFinsler.IsComplexFinslerMetric (leftInvariantComplexFinsler (G := G)
      (fun v ↦ F₀ (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G) v))) := by
  rw [ComplexFinsler.isComplexFinslerMetric_iff]
  let cM := tangentSpaceCastModel (M := G) 𝓘(ℂ, E)
  let ψ : TangentBundle 𝓘(ℂ, E) G → E := fun p ↦
    cM (1 : G) (TauCeti.leftTrivializationInvMap 𝓘(ℂ, E) G p).2
  have hψ_smooth : ContMDiff 𝓘(ℂ, E).tangent 𝓘(ℂ, E) ∞ ψ :=
    contMDiff_snd.comp (TauCeti.contMDiff_leftTrivializationInvMap_modelSpace
      (I := 𝓘(ℂ, E)) (G := G) (m := ∞) (n := ∞) (by simp))
  have hψ_ne {p : TangentBundle 𝓘(ℂ, E) G} (hp : p.2 ≠ 0) : ψ p ≠ 0 := fun h0 ↦ by
    have h2 := (cM (1 : G)).injective (by simpa [ψ] using h0)
    rw [TauCeti.leftTrivializationInvMap_def] at h2
    exact hp ((TauCeti.mfderiv_inv_mul_injective p.1).eq_iff' (map_zero _) |>.mp h2)
  have hdef : leftInvariantComplexFinsler (G := G)
      (fun v ↦ F₀ (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G) v)) = F₀ ∘ ψ :=
    funext fun p ↦ leftInvariantComplexFinsler_apply _ p
  have hψ_R : ContMDiff (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, E) ∞ ψ := by
    simpa only [modelWithCornersSelf_restrictScalars] using hψ_smooth.restrictScalars ℝ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hdef, Function.comp_apply] using fun p ↦ hF₀.nonneg (ψ p)
  · simpa only [hdef] using hF₀.continuous.comp hψ_smooth.continuous
  · simpa only [hdef] using
      (contMDiffOn_iff_contDiffOn.mpr hF₀.contDiffOn).comp hψ_R.contMDiffOn (fun _ hp ↦ hψ_ne hp)
  · exact fun p hp ↦ by rw [leftInvariantComplexFinsler_apply]; exact hF₀.pos (hψ_ne hp)
  · intro z w c
    simp only [leftInvariantComplexFinsler_apply, TauCeti.leftTrivializationInvMap_apply, map_smul]
    exact hF₀.homog c _
  · intro z w hw
    let L : E →L[ℂ] E := (cM (1 : G)).toContinuousLinearMap.comp
      ((mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (z⁻¹ * ·) z).comp (cM z).symm.toContinuousLinearMap)
    have hL_inj : Injective (fderiv ℂ L (cM z w)) := by
      rw [L.fderiv]; exact (cM (1 : G)).injective.comp
        ((TauCeti.mfderiv_inv_mul_injective z).comp (cM z).symm.injective)
    have hw0 : L (cM z w) ≠ 0 := fun h0 ↦
      hw ((cM z).injective ((L.fderiv ▸ hL_inj).eq_iff' (map_zero L) |>.mp h0))
    have hF₀_cd : ContDiffAt ℝ 2 (fun u : E ↦ (F₀ u) ^ 2) (L (cM z w)) :=
      ((hF₀.contDiffOn.contDiffAt (isOpen_ne.mem_nhds hw0)).of_le (by simp)).pow 2
    rw [show (fun u : E ↦ (leftInvariantComplexFinsler (G := G) (fun v ↦ F₀ (cM (1 : G) v))
        ⟨z, (cM z).symm u⟩) ^ 2) = (fun u : E ↦ (F₀ u) ^ 2) ∘ L from funext fun u ↦ by
      simp only [Function.comp_def, leftInvariantComplexFinsler_apply,
        TauCeti.leftTrivializationInvMap_apply]; rfl]
    exact (hF₀.strictlyPlurisubharmonicAt hw0).comp hF₀_cd L.contDiff.contDiffAt hL_inj

/-- A complex Minkowski norm on $E$ defines a left-invariant complex Finsler metric on $G$. -/
theorem isLeftInvariantComplexFinsler_leftInvariantComplexFinsler [LieGroup 𝓘(ℂ, E) ∞ G]
    {F₀ : E → ℝ} (hF₀ : ComplexFinsler.IsComplexMinkowskiNorm F₀) :
    IsLeftInvariantComplexFinsler (leftInvariantComplexFinsler (G := G)
      (fun v ↦ F₀ (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G) v))) :=
  (isLeftInvariantComplexFinsler_iff _).mpr ⟨isComplexFinslerMetric_leftInvariantComplexFinsler hF₀,
    leftInvariantComplexFinsler_tangentMap_mul_left _⟩

/-- Any left-invariant complex Finsler metric on $G$ is determined by its fiber at $1$. -/
theorem leftInvariantComplexFinsler_eq_of_isLeftInvariant [LieGroup 𝓘(ℂ, E) ∞ G]
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F)
    (p : TangentBundle 𝓘(ℂ, E) G) :
    F p = leftInvariantComplexFinsler (fun v ↦ F ⟨1, v⟩) p := by
  let v := (TauCeti.leftTrivializationInvMap 𝓘(ℂ, E) G p).2
  have hp : p = tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) (p.1 * ·) ⟨1, v⟩ := by
    have h1 := TauCeti.tangentMap_mul_left_leftTrivializationMap 𝓘(ℂ, E) G p.1 1 v
    rw [TauCeti.leftTrivializationMap_one, mul_one] at h1
    exact (TauCeti.leftTrivializationMap_leftTrivializationInvMap 𝓘(ℂ, E) G p).symm.trans h1.symm
  rw [leftInvariantComplexFinsler_apply]; conv_lhs => rw [hp]
  exact ((isLeftInvariantComplexFinsler_iff F).mp hF).2 p.1 ⟨1, v⟩

/-- The fiber restriction at $1$ of a left-invariant complex Finsler metric is Minkowski. -/
theorem isComplexMinkowskiNorm_one_of_isLeftInvariant [LieGroup 𝓘(ℂ, E) ∞ G]
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F) :
    ComplexFinsler.IsComplexMinkowskiNorm
      (fun u : E ↦ F ⟨1, (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm u⟩) :=
  ((isLeftInvariantComplexFinsler_iff F).mp hF).1.isComplexMinkowskiNorm_fiber (1 : G)

private lemma mvfderiv_eq_of_curveVelocity_eq {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] {F' : M' → ℂ} {γ : ℝ → M'} {q : M'} {v : TangentSpace I' q}
    (h0 : γ 0 = q) (hF' : MDifferentiableAt I' 𝓘(ℝ, ℂ) F' q) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I' γ 0)
    (hc : F' ∘ γ = fun _ ↦ F' q) (hv : tangentSpaceCastModel I' (γ 0)
      (TauCeti.Manifold.curveVelocity I' γ 0) = tangentSpaceCastModel I' q v) :
    mvfderiv I' F' q v = 0 := by
  subst h0
  have h1 :=
    TauCeti.Manifold.hasDerivAt_comp_curve hF' (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ)
  rw [(tangentSpaceCastModel I' (γ 0)).injective hv] at h1
  exact h1.unique (hc.symm ▸ hasDerivAt_const 0 (F' (γ 0)))

private lemma completeLiftReal_curve_deriv [CompleteSpace E] [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G]
    {WR : ∀ x : G, TangentSpace 𝓘(ℝ, E) x} (hWR_inf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun y ↦ (⟨y, WR y⟩ : TangentBundle 𝓘(ℝ, E) G)))
    (hWR_eq : WR = mulRightInvariantVectorField (I := 𝓘(ℝ, E)) (G := G) (WR 1))
    (q : TangentBundle 𝓘(ℝ, E) G) :
    ∃ γR : ℝ → TangentBundle 𝓘(ℝ, E) G, γR 0 = q ∧ MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E).tangent γR 0 ∧
      (∀ u : ℝ, ∃ g : G, γR u = tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) q) ∧ tangentSpaceCastModel
        𝓘(ℝ, E).tangent (γR 0) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, E).tangent γR 0) =
        Manifold.completeLiftReal WR q := by
  have _ : ContinuousMul G := ⟨(contMDiff_mul 𝓘(ℝ, E) ∞).continuous⟩
  obtain ⟨c, hc0, hc_smooth, hc_vel⟩ := TauCeti.Manifold.exists_contMDiffAt_curveVelocity_eq
    (I := 𝓘(ℝ, E)) (n := ∞) (by simp) (1 : G) (WR 1) 0
  let γR : ℝ → TangentBundle 𝓘(ℝ, E) G := fun u ↦ tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (c u * ·) q
  have hγR_smooth : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E).tangent ∞ γR 0 :=
    ((contMDiff_tangentMap_mul_prod (I := 𝓘(ℝ, E)) (G := G) (m := ∞) (n := ∞)
      (by simp)).contMDiffAt.comp 0 (((contMDiff_tangentBundle_mk_zero (I := 𝓘(ℝ, E)) (M := G)
        (n := ∞) contMDiff_id).contMDiffAt.comp 0 hc_smooth).prodMk
        (contMDiffAt_const (c := q)))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦
          by simp only [Function.comp_def, tangentMap_mul_prod_apply, map_zero, zero_add, γR]; rfl)
  let x₀ : G := q.1; let v₀ : E := q.2; let e := extChartAt 𝓘(ℝ, E) x₀
  let eT := extChartAt 𝓘(ℝ, E).tangent q; let Ψ : ℝ × E → E := fun tz ↦ e (c tz.1 * e.symm tz.2)
  have hes : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm (e x₀) :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).contMDiffAt
      (extChartAt_target_mem_nhds x₀)
  have hΨ_cd : ContDiffAt ℝ (minSmoothness ℝ 2) Ψ ((0 : ℝ), e x₀) := by
    have hmul := (contMDiff_mul 𝓘(ℝ, E) ∞).contMDiffAt.comp ((0 : ℝ), e x₀)
      ((hc_smooth.comp ((0 : ℝ), e x₀) contMDiffAt_fst).prodMk
        (hes.comp ((0 : ℝ), e x₀) contMDiffAt_snd))
    have he_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e (c 0 * e.symm (e x₀)) := by
      rw [hc0, extChartAt_to_inv, one_mul]; exact contMDiffAt_extChartAt
    have hid : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ id ((0 : ℝ), e x₀) :=
      (contDiffAt_fst : ContDiffAt ℝ ∞ Prod.fst ((0 : ℝ), e x₀)).contMDiffAt.prodMk
        (contDiffAt_snd : ContDiffAt ℝ ∞ Prod.snd ((0 : ℝ), e x₀)).contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp (ContMDiffAt.comp (g := Ψ) (f := id) ((0 : ℝ), e x₀)
      (he_at.comp ((0 : ℝ), e x₀) hmul) hid)).of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have hvel : ∀ᶠ z in 𝓝 (e x₀),
      HasDerivAt (fun u ↦ Ψ (u, z)) (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm WR z) 0 := by
    let vel := TauCeti.Manifold.curveVelocity 𝓘(ℝ, E) c 0
    have hc_mf : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 ((1 : ℝ →L[ℝ] ℝ).smulRight vel) :=
      TauCeti.Manifold.hasMFDerivAt_curveVelocity (hc_smooth.mdifferentiableAt (by simp))
    have hvel_mf : ∀ᶠ x in 𝓝 x₀, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun u ↦ c u * x) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (WR (c 0 * x))) := Filter.Eventually.of_forall fun x ↦ by
      have hRx := ((contMDiff_mul_right (I := 𝓘(ℝ, E)) (n := ∞) (a := x)).mdifferentiable
        (by simp) (c 0)).hasMFDerivAt
      have hWRx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * x) (c 0) vel = WR (c 0 * x) := by
        rw [hc0, one_mul]; dsimp only [vel]; rw [hc_vel]
        conv_rhs => rw [hWR_eq, mulRightInvariantVectorField_apply]
        rfl
      have hcomp : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * x) (c 0)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight vel) =
          (1 : ℝ →L[ℝ] ℝ).smulRight (WR (c 0 * x)) :=
        ContinuousLinearMap.ext fun _ ↦ by simp [hWRx]
      exact (hRx.comp 0 hc_mf).congr_mfderiv hcomp
    simpa only [ModelWithCorners.range_eq_univ, VectorField.mpullbackWithin_univ] using
      TauCeti.eventually_hasDerivAt_extChartAt_family (I := 𝓘(ℝ, E))
        (Filter.Eventually.of_forall fun x ↦ by simp [hc0]) hvel_mf
  have heT_ev : (eT ∘ γR) =ᶠ[𝓝 (0 : ℝ)]
      fun u ↦ (Ψ (u, e x₀), fderiv ℝ (fun z ↦ Ψ (u, z)) (e x₀) v₀) := by
    have hmem : ∀ᶠ u in 𝓝 (0 : ℝ), c u * x₀ ∈ (chartAt E x₀).source :=
      (hc_smooth.continuousAt.mul continuousAt_const).eventually
        ((chartAt E x₀).open_source.mem_nhds
          (by dsimp; rw [hc0, one_mul]; exact mem_chart_source E x₀))
    filter_upwards [hmem] with u hu
    refine Prod.ext (by simp [eT, γR, Ψ, e, x₀, tangentMap_proj]) ?_
    change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ (γR u)).2 = _
    rw [TangentBundle.trivializationAt_apply_tangentCoordChange]
    have hmul_u : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (c u * ·) x₀ :=
      (contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞) (a := c u)).mdifferentiableAt (by simp)
    have hΨ_diff : DifferentiableAt ℝ (fun z ↦ Ψ (u, z)) (e x₀) :=
      ((by rw [extChartAt_to_inv]; exact mdifferentiableAt_extChartAt hu :
        MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e (c u * e.symm (e x₀))).comp (e x₀)
          (hmul_u.comp_of_eq (e x₀) (hes.mdifferentiableAt (by simp))
            (extChartAt_to_inv x₀))).differentiableAt
    have he_nhds : e.source ∈ 𝓝 x₀ :=
      (isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀)
    have hev_u : (e ∘ (c u * ·)) =ᶠ[𝓝 x₀] (fun z ↦ Ψ (u, z)) ∘ e := by
      filter_upwards [he_nhds] with y hy; simp [Ψ, e.left_inv hy]
    change (tangentCoordChange 𝓘(ℝ, E) (γR u).1 x₀ (γR u).1 (γR u).2 : E) = _
    rw [show (γR u).1 = c u * x₀ from rfl, ← mfderiv_chartAt_eq_tangentCoordChange hu]
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (c u * x₀) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c u * ·) x₀ q.2) : E) = _
    rw [← ContinuousLinearMap.comp_apply,
      ← mfderiv_comp x₀ (mdifferentiableAt_extChartAt hu) hmul_u, hev_u.mfderiv_eq,
      mfderiv_comp x₀ hΨ_diff.mdifferentiableAt
        (mdifferentiableAt_extChartAt (mem_chart_source E x₀)), ContinuousLinearMap.comp_apply,
      TauCeti.mfderiv_extChartAt_eq_id x₀]
    simp [mfderiv_eq_fderiv]; rfl
  have hprod : HasDerivAt (eT ∘ γR) (Manifold.completeLiftReal WR q : E × E) 0 := by
    have hslice := (hΨ_cd.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt hvel).clm_apply
      (hasDerivAt_const 0 v₀)
    simp only [map_zero, add_zero] at hslice
    have hW0 : (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm WR (e x₀) : E) = WR x₀ := by
      simpa only [ModelWithCorners.range_eq_univ, VectorField.mpullbackWithin_univ] using
        VectorField.mpullbackWithin_extChartAt_symm_self (I := 𝓘(ℝ, E)) WR x₀
    rw [Manifold.completeLiftReal_apply (hWR_inf.of_le (by simp)) q, ← hW0]
    exact HasDerivAt.congr_of_eventuallyEq (hvel.self_of_nhds.prodMk hslice) heT_ev
  have hγR_0 : γR 0 = q := by
    dsimp only [γR]
    rw [show ((c 0) * · : G → G) = id from funext fun x ↦ by simp [hc0], tangentMap_id]; rfl
  refine ⟨γR, hγR_0, hγR_smooth.mdifferentiableAt (by simp), fun u ↦ ⟨c u, rfl⟩, ?_⟩
  have hmd := TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hγR_smooth.mdifferentiableAt (by simp)))
  rw [show extChartAt 𝓘(ℝ, E).tangent (γR 0) ∘ γR = eT ∘ γR from by dsimp [eT]; rw [hγR_0]] at hmd
  exact hmd.unique hprod

private lemma mvfderiv_completeLift_sqNorm_eq_zero_of_isRightInvariant [FiniteDimensional ℂ E]
    [LieGroup 𝓘(ℂ, E) ∞ G] {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F)
    {W : ∀ x : G, TangentSpace 𝓘(ℂ, E) x} (hW : IsRightInvariantVectorField W)
    {p : TangentBundle 𝓘(ℂ, E) G} (hp : p.2 ≠ 0) :
    mvfderiv (𝓘(ℂ, E).tangent.restrictScalars ℝ) (fun q ↦ ((F q) ^ 2 : ℂ)) p
      ((tangentSpaceCastModel (𝓘(ℂ, E).tangent.restrictScalars ℝ) p).symm
        (tangentSpaceCastModel 𝓘(ℂ, E).tangent p (Manifold.completeLift W p))) = 0 := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := LieGroup.restrictScalars_self ℝ (𝕜 := ℂ)
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let _ : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := 𝓘(ℂ, E)) ∞
  let WR := Manifold.realVectorField W
  have hWR_eq : WR = mulRightInvariantVectorField (I := 𝓘(ℝ, E)) (G := G) (WR 1) := by
    dsimp only [WR]; rw [(isRightInvariantVectorField_iff_eq_mulRightInvariant W).mp hW,
      Manifold.realVectorField_apply, mulRightInvariantVectorField_one]
    exact realVectorField_mulRightInvariantVectorField (W 1)
  let Φ := TangentBundle.restrictScalarsHomeomorph ℝ (𝕜' := ℂ) (E := E) G
  let q : TangentBundle 𝓘(ℝ, E) G := Φ p
  obtain ⟨γR, hγR_0, hγR_md, hγR_left, hvel_γR⟩ := completeLiftReal_curve_deriv
    (Manifold.contMDiff_realVectorField (contMDiff_of_isRightInvariantVectorField hW)) hWR_eq q
  let F_R : TangentBundle 𝓘(ℝ, E) G → ℂ := fun r ↦ ((F (Φ.symm r)) ^ 2 : ℂ)
  have hF_slit : ContMDiffAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ) ∞
      (fun r ↦ ((F r) ^ 2 : ℂ)) p :=
    ((Complex.ofRealCLM.contDiff).pow 2).contDiffAt.contMDiffAt.comp p
      (((isLeftInvariantComplexFinsler_iff F).mp hF).1.contMDiffOn.contMDiffAt
        ((ComplexFinsler.slitTangentOpens E G).isOpen.mem_nhds hp))
  have hΦ_d : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, E).tangent Φ p := by
    simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
      (TangentBundle.contMDiff_restrictScalarsHomeomorph ℝ (𝕜' := ℂ) (E := E) G ∞).mdifferentiable
        (by simp) p
  have hΦs_d : MDifferentiableAt 𝓘(ℝ, E).tangent (𝓘(ℂ, E).tangent.restrictScalars ℝ) Φ.symm q := by
    simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
      (TangentBundle.contMDiff_restrictScalarsHomeomorph_symm ℝ (𝕜' := ℂ) (E := E) G ∞
        ).mdifferentiable (by simp) q
  have hFR_md : MDifferentiableAt 𝓘(ℝ, E).tangent 𝓘(ℝ, ℂ) F_R q :=
    (hF_slit.mdifferentiableAt (by simp)).comp_of_eq q hΦs_d (Φ.symm_apply_apply p)
  have hconst_R : F_R ∘ γR = fun _ ↦ F_R q := funext fun u ↦ by
    obtain ⟨g, hg⟩ := hγR_left u
    have htm := TangentBundle.restrictScalarsHomeomorph_tangentMap ℝ p
      ((contMDiff_mul_left (I := 𝓘(ℂ, E)) (n := ∞) (a := g)).mdifferentiable (by simp) p.1)
    dsimp only [Function.comp_apply, F_R, q]
    rw [hg, ← htm, Φ.symm_apply_apply, Φ.symm_apply_apply,
      ((isLeftInvariantComplexFinsler_iff F).mp hF).2 g p]
  have hd_FR := mvfderiv_eq_of_curveVelocity_eq hγR_0 hFR_md hγR_md hconst_R hvel_γR
  rw [show (fun r ↦ ((F r) ^ 2 : ℂ)) = F_R ∘ Φ from funext fun r ↦ by simp [F_R],
    mvfderiv_comp p (by simpa only [q] using hFR_md) hΦ_d, ContinuousLinearMap.comp_apply]
  have hev_chart : (extChartAt 𝓘(ℝ, E).tangent q ∘ Φ ∘
      (extChartAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) p).symm) =ᶠ[𝓝 (extChartAt
        (𝓘(ℂ, E).tangent.restrictScalars ℝ) p p)] id := by
    rw [ModelWithCorners.extChartAt_restrictScalars ℝ 𝓘(ℂ, E).tangent p]
    let eC := extChartAt 𝓘(ℂ, E).tangent p
    have ht : eC.target ∈ 𝓝 (eC p) := extChartAt_target_mem_nhds p
    filter_upwards [ht] with a ha
    have hr1 : (eC.symm a).1 ∈ (chartAt E p.1).source := by
      rw [← TangentBundle.mem_chart_source_iff, ← extChartAt_source (I := 𝓘(ℂ, E).tangent)]
      exact eC.map_target ha
    refine Prod.ext ?_ ?_
    · change extChartAt 𝓘(ℝ, E) q.1 (Φ (eC.symm a)).1 = a.1; dsimp only [q]
      rw [TangentBundle.restrictScalarsHomeomorph_proj,
        TangentBundle.restrictScalarsHomeomorph_proj]
      exact congrArg Prod.fst (eC.right_inv ha)
    · change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) q.1 (Φ (eC.symm a))).2 = a.2; dsimp only [q]
      rw [TangentBundle.restrictScalarsHomeomorph_proj,
        TangentBundle.trivializationAt_restrictScalarsHomeomorph ℝ G p.1 (eC.symm a) hr1]
      exact congrArg Prod.snd (eC.right_inv ha)
  have hmf_Φ : (mfderiv (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, E).tangent Φ p : E × E → E × E) =
      id := by
    have h := hΦ_d.mfderiv
    simp only [writtenInExtChartAt, ModelWithCorners.range_eq_univ, fderivWithin_univ] at h
    change mfderiv _ _ Φ p = fderiv ℝ (extChartAt 𝓘(ℝ, E).tangent (Φ p) ∘ Φ ∘
      (extChartAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) p).symm) _ at h
    rw [h, hev_chart.fderiv_eq, fderiv_id]; rfl
  have hvec : mfderiv (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, E).tangent Φ p
      ((tangentSpaceCastModel (𝓘(ℂ, E).tangent.restrictScalars ℝ) p).symm
        (tangentSpaceCastModel 𝓘(ℂ, E).tangent p (Manifold.completeLift W p))) =
      Manifold.completeLiftReal WR q := by
    change @Eq (E × E) _ _
    rw [show (mfderiv (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, E).tangent Φ p
        ((tangentSpaceCastModel (𝓘(ℂ, E).tangent.restrictScalars ℝ) p).symm
          (tangentSpaceCastModel 𝓘(ℂ, E).tangent p (Manifold.completeLift W p))) : E × E) =
        (Manifold.completeLift W p : E × E) from by rw [hmf_Φ]; rfl]
    exact Manifold.completeLift_eq_completeLiftReal W p
  rw [hvec]; exact hd_FR

/-- **Lemma 3.3**: for right-invariant $V$ and left-invariant $F$, $\widetilde{V}(F^2) \equiv 0$. -/
theorem holoDirDeriv_completeLift_sqNorm_eq_zero_of_isRightInvariant
    [FiniteDimensional ℂ E] [LieGroup 𝓘(ℂ, E) ∞ G]
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F)
    {V : ∀ g : G, TangentSpace 𝓘(ℂ, E) g} (hV : IsRightInvariantVectorField V)
    {p : TangentBundle 𝓘(ℂ, E) G} (hp : p.2 ≠ 0) :
    holoDirDeriv (Manifold.completeLift V) (fun q ↦ ((F q) ^ 2 : ℂ)) p = 0 := by
  let _ : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := 𝓘(ℂ, E)) ∞
  have hsm :=
    (Manifold.completeLift_smul Complex.I (contMDiff_of_isRightInvariantVectorField hV) p).symm
  rw [holoDirDeriv_apply, mvfderiv_completeLift_sqNorm_eq_zero_of_isRightInvariant hF hV hp, hsm,
    mvfderiv_completeLift_sqNorm_eq_zero_of_isRightInvariant hF hV.smul_I hp, mul_zero, sub_self,
    mul_zero]

end Section31

section Section32

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))

private lemma md_mul_right (a x : G) : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (· * a) x :=
  (contMDiff_mul_right (I := 𝓘(ℂ, E)) (n := ∞) (a := a)).mdifferentiable (by simp) x

private def rightTrivLinearEquiv (g : G) :
    GroupLieAlgebra 𝓘(ℂ, E) G ≃ₗ[ℂ] TangentSpace 𝓘(ℂ, E) g where
  toFun v := mulRightInvariantVectorField (I := 𝓘(ℂ, E)) (G := G) v g
  invFun w := (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm
    (tangentSpaceCastModel 𝓘(ℂ, E) (g * g⁻¹) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * g⁻¹) g w))
  left_inv v := by
    dsimp only
    have h1 := mfderiv_comp_apply_of_eq 1 (md_mul_right g⁻¹ g) (md_mul_right g 1) (one_mul g) v
    rw [show (· * g⁻¹) ∘ (· * g) = id from funext (mul_inv_cancel_right · g), mfderiv_id,
      ContinuousLinearMap.id_apply] at h1
    apply (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, mulRightInvariantVectorField_apply, ← h1,
      mul_inv_cancel]
  right_inv w := by
    dsimp only
    have hcast : ((tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm (tangentSpaceCastModel 𝓘(ℂ, E)
        (g * g⁻¹) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * g⁻¹) g w)) :
        TangentSpace 𝓘(ℂ, E) (1 : G)) = mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * g⁻¹) g w := rfl
    rw [mulRightInvariantVectorField_apply, hcast,
      ← mfderiv_comp_apply_of_eq g (md_mul_right g 1) (md_mul_right g⁻¹ g) (mul_inv_cancel g),
      show (· * g) ∘ (· * g⁻¹) = id from funext (inv_mul_cancel_right · g), mfderiv_id,
      ContinuousLinearMap.id_apply]
  map_add' v w := congrFun (mulRightInvariantVectorField_add v w) g
  map_smul' c v := congrFun (mulRightInvariantVectorField_smul c v) g

private lemma rightTrivLinearEquiv_apply (g : G) (v : GroupLieAlgebra 𝓘(ℂ, E) G) :
    rightTrivLinearEquiv (E := E) g v = mulRightInvariantVectorField v g := rfl

private def coordCLM [FiniteDimensional ℂ E] (i : Fin n) : E →L[ℂ] ℂ :=
  ((b.coord i).comp
    (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm.toLinearMap).toContinuousLinearMap

/-- Each left-invariant frame vector field $U_i$ is holomorphic. -/
theorem leftFrameVec_contMDiff (i : Fin n) : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
    (fun g ↦ (⟨g, leftFrameVec b i g⟩ : TangentBundle 𝓘(ℂ, E) G)) := by
  rw [leftFrameVec_def]; exact contMDiff_mulInvariantVectorField_infty (b i)

/-- Each right-invariant frame vector field $V_i$ is holomorphic. -/
theorem rightFrameVec_contMDiff (i : Fin n) : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
    (fun g ↦ (⟨g, rightFrameVec b i g⟩ : TangentBundle 𝓘(ℂ, E) G)) := by
  rw [rightFrameVec_def]; exact contMDiff_mulRightInvariantVectorField_infty (b i)

/-- Each left-invariant fiber coordinate $u^i : T^{1,0}G \to \mathbb{C}$ is holomorphic. -/
theorem leftFrameCoord_contMDiff [FiniteDimensional ℂ E] (i : Fin n) :
    ContMDiff 𝓘(ℂ, E).tangent 𝓘(ℂ, ℂ) ∞ (leftFrameCoord b i) := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  exact ((coordCLM b i).contDiff.contMDiff.comp (contMDiff_snd.comp
    (TauCeti.contMDiff_leftTrivializationInvMap_modelSpace (I := 𝓘(ℂ, E)) (G := G) (m := ∞)
      (n := ∞) (by simp)))).congr fun p ↦ by rw [leftFrameCoord_apply]; rfl

/-- Each adjoint transition matrix entry $\phi^i_j : G \to \mathbb{C}$ is holomorphic. -/
theorem adMat_contMDiff [FiniteDimensional ℂ E] (i j : Fin n) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ (fun g ↦ adMat b g i j) := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let Ad := TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℂ, E)) (G := G)
  let F : G → TangentBundle 𝓘(ℂ, E) G := fun g ↦ TotalSpace.mk' E (1 : G) (Ad g (b j))
  have hF : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞ F := by
    refine (contMDiff_tangentMap_mul_prod_comp (I := 𝓘(ℂ, E)) (G := G) (m := ∞) (n := ∞)
      (by simp) _ _ (contMDiff_mulInvariantVectorField_infty (b j))
      (contMDiff_tangentBundle_mk_zero (contMDiff_inv 𝓘(ℂ, E) ∞))).congr fun g ↦ ?_
    simp only [tangentMap_mul_prod_apply, map_zero, add_zero,
      TauCeti.Lie.mfderiv_mul_right_mulInvariantVectorField, inv_inv]
    exact (show TotalSpace.mk' E (g * g⁻¹) (mulInvariantVectorField (Ad g (b j)) (g * g⁻¹)) = F g
      by rw [mul_inv_cancel, mulInvariantVectorField_one]).symm
  have hvec : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞
      (fun g ↦ (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G) (Ad g (b j)) : E)) := fun g₀ ↦ by
    refine (Bundle.contMDiffAt_totalSpace_iff.mp (hF g₀)).2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun g ↦ ?_)
    have htriv := Trivialization.continuousLinearMapAt_apply_of_mem ℂ (trivializationAt E
      (TangentSpace 𝓘(ℂ, E)) (1 : G)) (mem_baseSet_trivializationAt E _ (1 : G)) (Ad g (b j))
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
      (mem_chart_source E (1 : G))] at htriv
    exact ((tangentBundleCore 𝓘(ℂ, E) G).coordChange_self _ _
      (mem_chart_source E (1 : G)) _).symm.trans htriv
  exact ((coordCLM b i).contDiff.contMDiff.comp hvec).congr fun g ↦ by rw [adMat_apply]; rfl

/-- Each inverse adjoint transition matrix entry $\psi^i_j : G \to \mathbb{C}$ is holomorphic. -/
theorem adInvMat_contMDiff [FiniteDimensional ℂ E] (i j : Fin n) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ (fun g ↦ adInvMat b g i j) :=
  ((adMat_contMDiff b i j).comp (contMDiff_inv 𝓘(ℂ, E) ∞)).congr fun g ↦ by
    simpa only [Function.comp_apply] using adInvMat_eq_adMat_inv b g i j

omit [LieGroup 𝓘(ℂ, E) ∞ G] in
private lemma repr_sum {ι : Type*} (s : Finset ι) (f : ι → GroupLieAlgebra 𝓘(ℂ, E) G)
    (i : Fin n) : b.repr (∑ j ∈ s, f j) i = ∑ j ∈ s, b.repr (f j) i := by
  rw [← b.coord_apply, map_sum]; simp only [Module.Basis.coord_apply]

private lemma leftFrame_sum (g : G) (c : Fin n → ℂ) :
    TauCeti.leftTrivializationFiberLinearEquiv 𝓘(ℂ, E) G g (∑ i : Fin n, c i • b i) =
      ∑ i : Fin n, c i • leftFrameVec b i g := by
  simp only [map_sum, map_smul, leftFrameVec_apply,
    TauCeti.leftTrivializationFiberLinearEquiv_apply]

private lemma rightFrame_sum (g : G) (c : Fin n → ℂ) :
    rightTrivLinearEquiv (E := E) g (∑ i : Fin n, c i • b i) =
      ∑ i : Fin n, c i • rightFrameVec b i g := by
  simp only [map_sum, map_smul, rightFrameVec_apply, rightTrivLinearEquiv_apply]

private lemma ad_cancel (g : G) (v : GroupLieAlgebra 𝓘(ℂ, E) G) :
    TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℂ, E)) g
      (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℂ, E)) g⁻¹ v) = v := by
  rw [← ContinuousLinearMap.comp_apply, ← TauCeti.Lie.adjointContinuousLinearMap_mul,
    mul_inv_cancel, TauCeti.Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply]

private lemma adMat_basis_sum (g : G) (j : Fin n) :
    TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℂ, E)) g (b j) =
      ∑ i : Fin n, adMat b g i j • b i := by
  simpa only [adMat_apply] using
    (b.sum_repr (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℂ, E)) g (b j))).symm

/-- Matrix identity $\sum_j \phi^i_j(g) \psi^j_k(g) = \delta^i_k$. -/
theorem adMat_mul_adInvMat (g : G) (i k : Fin n) :
    ∑ j : Fin n, adMat b g i j * adInvMat b g j k = if i = k then 1 else 0 := by
  have h1 : b.repr (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℂ, E)) g
      (∑ j : Fin n, adInvMat b g j k • b j)) i = b.repr (b k) i := by
    rw [← show _ = ∑ j, adInvMat b g j k • b j from by
      simpa only [adInvMat_eq_adMat_inv] using adMat_basis_sum b g⁻¹ k, ad_cancel]
  rw [map_sum, repr_sum] at h1
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, ← adMat_apply b g i, b.repr_self,
    Finsupp.single_apply, eq_comm, mul_comm (adInvMat b g _ k)] at h1
  exact h1.symm

/-- Matrix identity $\sum_j \psi^i_j(g) \phi^j_k(g) = \delta^i_k$. -/
theorem adInvMat_mul_adMat (g : G) (i k : Fin n) :
    ∑ j : Fin n, adInvMat b g i j * adMat b g j k = if i = k then 1 else 0 := by
  simpa only [adInvMat_eq_adMat_inv, inv_inv] using adMat_mul_adInvMat b g⁻¹ i k

/-- Reconstruction of $p.2$ in the left-invariant frame: $p.2 = \sum_i u^i(p) U_i(p.1)$. -/
theorem sum_leftFrameCoord_smul_leftFrameVec (p : TangentBundle 𝓘(ℂ, E) G) :
    ∑ i : Fin n, leftFrameCoord b i p • leftFrameVec b i p.1 = p.2 := by
  rw [← leftFrame_sum b p.1 (fun i ↦ leftFrameCoord b i p)]; simp only [leftFrameCoord_apply]
  rw [b.sum_repr, TauCeti.leftTrivializationFiberLinearEquiv_apply,
    TauCeti.leftTrivializationInvMap_def]
  exact TauCeti.mulInvariantVectorField_mfderiv_inv_mul p.2

/-- Reconstruction of $p.2$ in the right-invariant frame: $p.2 = \sum_i v^i(p) V_i(p.1)$. -/
theorem sum_rightFrameCoord_smul_rightFrameVec (p : TangentBundle 𝓘(ℂ, E) G) :
    ∑ i : Fin n, rightFrameCoord b i p • rightFrameVec b i p.1 = p.2 := by
  rw [← rightFrame_sum b p.1 (fun i ↦ rightFrameCoord b i p)]; simp only [rightFrameCoord_apply]
  change rightTrivLinearEquiv (E := E) p.1
    (∑ i, b.repr ((rightTrivLinearEquiv (E := E) p.1).symm p.2) i • b i) = p.2
  rw [b.sum_repr, LinearEquiv.apply_symm_apply]

/-- **Lemma 3.4(1)**: $U_j = \sum_i \phi^i_j V_i$. -/
theorem leftFrameVec_eq_sum_rightFrameVec (j : Fin n) (g : G) :
    leftFrameVec b j g = ∑ i : Fin n, adMat b g i j • rightFrameVec b i g := by
  rw [← rightFrame_sum b g (fun i ↦ adMat b g i j), ← adMat_basis_sum, rightTrivLinearEquiv_apply,
    mulRightInvariantVectorField_apply]
  have hmr := TauCeti.Lie.mfderiv_mul_right_mulInvariantVectorField (I := 𝓘(ℂ, E)) g 1
    (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℂ, E)) g (b j))
  rw [mulInvariantVectorField_one, one_mul, ← ContinuousLinearMap.comp_apply,
    ← TauCeti.Lie.adjointContinuousLinearMap_mul, inv_mul_cancel,
    TauCeti.Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply] at hmr
  exact (leftFrameVec_apply b j g).trans hmr.symm

/-- **Lemma 3.4(1)**: $V_j = \sum_i \psi^i_j U_i$. -/
theorem rightFrameVec_eq_sum_leftFrameVec (j : Fin n) (g : G) :
    rightFrameVec b j g = ∑ i : Fin n, adInvMat b g i j • leftFrameVec b i g := by
  simp_rw [leftFrameVec_eq_sum_rightFrameVec, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, mul_comm (adInvMat b g _ j), adMat_mul_adInvMat, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Lemma 3.4(1)**: $u^i = \sum_j \psi^i_j v^j$. -/
theorem leftFrameCoord_eq_sum_rightFrameCoord (i : Fin n) (p : TangentBundle 𝓘(ℂ, E) G) :
    leftFrameCoord b i p = ∑ j : Fin n, adInvMat b p.1 i j * rightFrameCoord b j p := by
  let ΦL := (TauCeti.leftTrivializationFiberLinearEquiv 𝓘(ℂ, E) G p.1).symm
  have hp : p.2 = ∑ j : Fin n, rightFrameCoord b j p •
      (∑ k : Fin n, adInvMat b p.1 k j • leftFrameVec b k p.1) := by
    conv_lhs => rw [← sum_rightFrameCoord_smul_rightFrameVec b p]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [rightFrameVec_eq_sum_leftFrameVec]
  have hL (k : Fin n) : ΦL (leftFrameVec b k p.1) = b k := by
    rw [leftFrameVec_apply]; exact TauCeti.mfderiv_inv_mul_mulInvariantVectorField (b k) p.1
  rw [leftFrameCoord_apply]; change b.repr (ΦL p.2) i = _; rw [hp, map_sum, repr_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, Finsupp.smul_apply, map_sum, repr_sum, smul_eq_mul, Finset.mul_sum]
  simp only [map_smul, hL, Finsupp.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rw [mul_comm]

/-- **Lemma 3.4(1)**: $v^i = \sum_j \phi^i_j u^j$. -/
theorem rightFrameCoord_eq_sum_leftFrameCoord (i : Fin n) (p : TangentBundle 𝓘(ℂ, E) G) :
    rightFrameCoord b i p = ∑ j : Fin n, adMat b p.1 i j * leftFrameCoord b j p := by
  simp_rw [leftFrameCoord_eq_sum_rightFrameCoord, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, adMat_mul_adInvMat, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Each right-invariant fiber coordinate $v^i : T^{1,0}G \to \mathbb{C}$ is holomorphic. -/
theorem rightFrameCoord_contMDiff [FiniteDimensional ℂ E] (i : Fin n) :
    ContMDiff 𝓘(ℂ, E).tangent 𝓘(ℂ, ℂ) ∞ (rightFrameCoord b i) := by
  rw [show rightFrameCoord b i = fun p ↦ ∑ j : Fin n, adMat b p.1 i j * leftFrameCoord b j p from
    funext (rightFrameCoord_eq_sum_leftFrameCoord b i)]
  exact ContMDiff.sum fun j _ ↦ ((adMat_contMDiff b i j).comp
    (contMDiff_proj (TangentSpace 𝓘(ℂ, E)))).mul (leftFrameCoord_contMDiff b j)

private lemma verticalLift_eq_sum_smul (p : TangentBundle 𝓘(ℂ, E) G)
    {W₀ : ∀ g : G, TangentSpace 𝓘(ℂ, E) g} (c : Fin n → ℂ)
    (W : Fin n → ∀ g : G, TangentSpace 𝓘(ℂ, E) g) (h : W₀ p.1 = ∑ i : Fin n, c i • W i p.1) :
    Manifold.verticalLiftComplex W₀ p =
      ∑ i : Fin n, c i • Manifold.verticalLiftComplex (W i) p := by
  simp only [Manifold.verticalLiftComplex_apply]
  refine Prod.ext
    (by change (0 : E) = (∑ i, c i • ((0 : E), (W i p.1 : E))).1; simp [Prod.fst_sum])
    (by rw [h]; change ∑ i, c i • W i p.1 = (∑ i, c i • ((0 : E), W i p.1)).2
        simp only [Prod.snd_sum, Prod.smul_snd])

/-- **Lemma 3.4(1)**: $\partial_{u^j} = \sum_i \phi^i_j \partial_{v^i}$. -/
theorem leftFrameVert_eq_sum_rightFrameVert (j : Fin n) (p : TangentBundle 𝓘(ℂ, E) G) :
    leftFrameVert b j p = ∑ i : Fin n, adMat b p.1 i j • rightFrameVert b i p := by
  simp only [leftFrameVert_apply, rightFrameVert_apply]
  exact verticalLift_eq_sum_smul p _ (rightFrameVec b) (leftFrameVec_eq_sum_rightFrameVec b j p.1)

/-- **Lemma 3.4(1)**: $\partial_{v^j} = \sum_i \psi^i_j \partial_{u^i}$. -/
theorem rightFrameVert_eq_sum_leftFrameVert (j : Fin n) (p : TangentBundle 𝓘(ℂ, E) G) :
    rightFrameVert b j p = ∑ i : Fin n, adInvMat b p.1 i j • leftFrameVert b i p := by
  simp only [leftFrameVert_apply, rightFrameVert_apply]
  exact verticalLift_eq_sum_smul p _ (leftFrameVec b) (rightFrameVec_eq_sum_leftFrameVec b j p.1)

/-- **Lemma 3.4(2)**: $[U_i, U_j] = \sum_k c^k_{ij} U_k$. -/
theorem mlieBracket_leftFrameVec [FiniteDimensional ℂ E] (i j : Fin n) :
    VectorField.mlieBracket 𝓘(ℂ, E) (leftFrameVec b i) (leftFrameVec b j) =
      fun g ↦ ∑ k : Fin n, bracketCoeff b i j k • leftFrameVec b k g := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le (n := ∞) (by simp)
  funext g; rw [leftFrameVec_def, leftFrameVec_def, ← mulInvariantVector_mlieBracket,
    ← GroupLieAlgebra.bracket_def, ← sum_bracketCoeff_smul b i j]
  exact leftFrame_sum b g (bracketCoeff b i j)

/-- **Lemma 3.4(2)**: $[V_i, V_j] = - \sum_k c^k_{ij} V_k$. -/
theorem mlieBracket_rightFrameVec [FiniteDimensional ℂ E] (i j : Fin n) :
    VectorField.mlieBracket 𝓘(ℂ, E) (rightFrameVec b i) (rightFrameVec b j) =
      fun g ↦ - ∑ k : Fin n, bracketCoeff b i j k • rightFrameVec b k g := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le (n := ∞) (by simp)
  funext g; rw [rightFrameVec_def, rightFrameVec_def,
    GroupLieAlgebra.mlieBracket_mulRightInvariantVectorField, Pi.neg_apply,
    ← sum_bracketCoeff_smul b i j, ← rightFrame_sum b g (bracketCoeff b i j)]; rfl

/-- **Lemma 3.4(2)**: $[U_i, V_j] = 0$. -/
theorem mlieBracket_leftFrameVec_rightFrameVec [FiniteDimensional ℂ E] (i j : Fin n) :
    VectorField.mlieBracket 𝓘(ℂ, E) (leftFrameVec b i) (rightFrameVec b j) = 0 := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := LieGroup.restrictScalars_self ℝ (𝕜 := ℂ)
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have _ : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E
  have hreal := Manifold.realVectorField_mlieBracket
    ((leftFrameVec_contMDiff b i).mdifferentiable (by simp))
    ((rightFrameVec_contMDiff b j).mdifferentiable (by simp))
  rw [leftFrameVec_def, rightFrameVec_def, realVectorField_mulInvariantVectorField,
    realVectorField_mulRightInvariantVectorField,
    TauCeti.Lie.mlieBracket_mulInvariantVectorField_mulRightInvariantVectorField] at hreal
  have h := congrArg Manifold.ofRealVectorField hreal
  rw [Manifold.ofRealVectorField_realVectorField, ← leftFrameVec_def, ← rightFrameVec_def] at h
  funext g; simp [congrFun h g]

/-- **Lemma 3.4(2)**: $[\widetilde{U}_i, \widetilde{V}_j] = 0$. -/
theorem mlieBracket_completeLift_left_right [FiniteDimensional ℂ E] (i j : Fin n) :
    VectorField.mlieBracket 𝓘(ℂ, E).tangent (Manifold.completeLift (leftFrameVec b i))
      (Manifold.completeLift (rightFrameVec b j)) = 0 := by
  let _ : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := 𝓘(ℂ, E)) ∞
  rw [Manifold.mlieBracket_completeLift (leftFrameVec_contMDiff b i) (rightFrameVec_contMDiff b j),
    mlieBracket_leftFrameVec_rightFrameVec]
  funext p; rw [show (0 : ∀ y : G, TangentSpace 𝓘(ℂ, E) y) = (0 : ℂ) • leftFrameVec b i from
    funext fun _ ↦ by simp, Manifold.completeLift_smul (0 : ℂ) (leftFrameVec_contMDiff b i) p,
    zero_smul]; rfl

/-- **Lemma 3.4(2)**: $[\widetilde{U}_i, \widetilde{U}_j] = \sum_k c^k_{ij} \widetilde{U}_k$. -/
theorem mlieBracket_completeLift_left [FiniteDimensional ℂ E] (i j : Fin n) :
    VectorField.mlieBracket 𝓘(ℂ, E).tangent (Manifold.completeLift (leftFrameVec b i))
      (Manifold.completeLift (leftFrameVec b j)) =
      fun p ↦ ∑ k : Fin n, bracketCoeff b i j k • Manifold.completeLift (leftFrameVec b k) p := by
  let _ : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := 𝓘(ℂ, E)) ∞
  rw [Manifold.mlieBracket_completeLift (leftFrameVec_contMDiff b i) (leftFrameVec_contMDiff b j),
    mlieBracket_leftFrameVec]
  funext p; simpa only [mfderiv_const, zero_apply, map_zero, zero_smul, add_zero] using
    Manifold.completeLift_sum_smul Finset.univ (fun k _ ↦ bracketCoeff b i j k)
      (fun _ _ ↦ contMDiff_const) (leftFrameVec b) (fun k _ ↦ leftFrameVec_contMDiff b k) p

/-- **Lemma 3.4(2)**:
$[\widetilde{V}_i, \widetilde{V}_j] = - \sum_k c^k_{ij} \widetilde{V}_k$. -/
theorem mlieBracket_completeLift_right [FiniteDimensional ℂ E] (i j : Fin n) :
    VectorField.mlieBracket 𝓘(ℂ, E).tangent (Manifold.completeLift (rightFrameVec b i))
      (Manifold.completeLift (rightFrameVec b j)) = fun p ↦ - ∑ k : Fin n,
        bracketCoeff b i j k • Manifold.completeLift (rightFrameVec b k) p := by
  let _ : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := 𝓘(ℂ, E)) ∞
  rw [Manifold.mlieBracket_completeLift (rightFrameVec_contMDiff b i)
    (rightFrameVec_contMDiff b j), mlieBracket_rightFrameVec]
  funext p
  have hsum_cd : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞ (fun g ↦ (⟨g,
      ∑ k : Fin n, bracketCoeff b i j k • rightFrameVec b k g⟩ : TangentBundle 𝓘(ℂ, E) G)) :=
    ContMDiff.sum_section fun k _ ↦
      (contMDiff_const (c := bracketCoeff b i j k)).smul_section (rightFrameVec_contMDiff b k)
  have hsum := Manifold.completeLift_sum_smul Finset.univ (fun k _ ↦ bracketCoeff b i j k)
    (fun _ _ ↦ contMDiff_const) (rightFrameVec b) (fun k _ ↦ rightFrameVec_contMDiff b k) p
  simp only [mfderiv_const, zero_apply, map_zero, zero_smul, add_zero] at hsum
  rw [show (fun g ↦ - ∑ k : Fin n, bracketCoeff b i j k • rightFrameVec b k g) =
      (-1 : ℂ) • (fun g ↦ ∑ k : Fin n, bracketCoeff b i j k • rightFrameVec b k g) from
    funext fun _ ↦ by simp, Manifold.completeLift_smul (-1 : ℂ) hsum_cd p, hsum, neg_one_smul]

private lemma mlieBracket_sum_right [CompleteSpace E] {ι : Type*} (s : Finset ι)
    (U : ∀ x : G, TangentSpace 𝓘(ℂ, E) x) (W : ι → ∀ x : G, TangentSpace 𝓘(ℂ, E) x) (x : G)
    (hW : ∀ i ∈ s, MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E).tangent
      (fun y ↦ (⟨y, W i y⟩ : TangentBundle 𝓘(ℂ, E) G)) x) :
    VectorField.mlieBracket 𝓘(ℂ, E) U (fun y ↦ ∑ i ∈ s, W i y) x =
      ∑ i ∈ s, VectorField.mlieBracket 𝓘(ℂ, E) U (W i) x := by
  induction s using Finset.cons_induction_on with
  | empty => simp only [Finset.sum_empty]; exact congrFun VectorField.mlieBracket_zero_right x
  | cons a s ha ih =>
    rw [show (fun y ↦ ∑ i ∈ Finset.cons a s ha, W i y) = W a + (fun y ↦ ∑ i ∈ s, W i y) from
      funext fun _ ↦ Finset.sum_cons ha, VectorField.mlieBracket_add_right
        (hW a (Finset.mem_cons_self a s)) (MDifferentiableAt.sum_section fun i hi ↦
          hW i (Finset.mem_cons_of_mem hi)), ih fun i hi ↦ hW i (Finset.mem_cons_of_mem hi),
      Finset.sum_cons]

private lemma holoDirDeriv_frame_coeff [FiniteDimensional ℂ E] (U : ∀ x : G, TangentSpace 𝓘(ℂ, E) x)
    (F : Fin n → ∀ x : G, TangentSpace 𝓘(ℂ, E) x) (c : Fin n → G → ℂ) (d : Fin n → Fin n → ℂ)
    (g : G) (Φ : TangentSpace 𝓘(ℂ, E) g ≃ₗ[ℂ] GroupLieAlgebra 𝓘(ℂ, E) G)
    (hΦ : ∀ l, Φ (F l g) = b l) (hF : ∀ l, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun h ↦ (⟨h, F l h⟩ : TangentBundle 𝓘(ℂ, E) G)))
    (hc : ∀ l, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ (c l))
    (hzero : VectorField.mlieBracket 𝓘(ℂ, E) U (fun h ↦ ∑ l : Fin n, c l h • F l h) g = 0)
    (hbr : ∀ l, VectorField.mlieBracket 𝓘(ℂ, E) U (F l) g = ∑ m : Fin n, d l m • F m g)
    (k : Fin n) : holoDirDeriv U (c k) g = - ∑ l : Fin n, c l g * d l k := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hcd (l : Fin n) := (hc l).mdifferentiable (by simp) g
  have hFd (l : Fin n) := (hF l).mdifferentiable (by simp) g
  rw [mlieBracket_sum_right Finset.univ U (fun l h ↦ c l h • F l h) g fun l _ ↦
    (hcd l).smul_section (hFd l)] at hzero
  have hL := congrArg (fun v ↦ b.repr (Φ v) k) <| (show ∑ l : Fin n, (mvfderiv 𝓘(ℂ, E) (c l) g
      (U g) • F l g + c l g • VectorField.mlieBracket 𝓘(ℂ, E) U (F l) g) = 0 from by
    rw [← hzero]; exact Finset.sum_congr rfl fun l _ ↦
      (VectorField.mlieBracket_smul_right (I := 𝓘(ℂ, E)) (hcd l) (hFd l)).symm)
  rw [map_zero, map_zero, Finsupp.zero_apply, map_sum, repr_sum] at hL
  have h1 (l : Fin n) : b.repr (Φ (F l g)) k = if l = k then 1 else 0 := by
    rw [hΦ l, b.repr_self, Finsupp.single_apply]
  have hterm (l : Fin n) : b.repr (Φ (mvfderiv 𝓘(ℂ, E) (c l) g (U g) • F l g +
      c l g • VectorField.mlieBracket 𝓘(ℂ, E) U (F l) g)) k =
      (if l = k then holoDirDeriv U (c k) g else 0) + c l g * d l k := by
    have h2 : b.repr (Φ (VectorField.mlieBracket 𝓘(ℂ, E) U (F l) g)) k = d l k := by
      rw [hbr l, map_sum, repr_sum]; simp [map_smul, h1]
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, h1, h2,
      ← holoDirDeriv_eq_mvfderiv (hcd l)]
    by_cases hlk : l = k <;> simp [hlk]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hL
  exact eq_neg_of_add_eq_zero_left hL

private lemma ad_lie_coord [FiniteDimensional ℂ E] (g : G) (i j k : Fin n) :
    ∑ l : Fin n, adMat b g l j * bracketCoeff b i l k =
      ∑ l : Fin n, ∑ p : Fin n, adMat b g k p * adMat b g⁻¹ l i * bracketCoeff b l j p := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le (n := ∞) (by simp)
  let Ad := TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℂ, E)) (G := G)
  have hlie : ⁅b i, Ad g (b j)⁆ = Ad g ⁅Ad g⁻¹ (b i), b j⁆ := by
    conv_lhs => rw [← ad_cancel g (b i)]
    exact (TauCeti.Lie.adjointContinuousLinearMap_lie g _ (b j)).symm
  have hL : b.repr ⁅b i, Ad g (b j)⁆ k = ∑ l : Fin n, adMat b g l j * bracketCoeff b i l k := by
    rw [adMat_basis_sum b g j, lie_sum, repr_sum]
    simp only [lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, bracketCoeff_apply]
  have hR : b.repr (Ad g ⁅Ad g⁻¹ (b i), b j⁆) k =
      ∑ l : Fin n, ∑ p : Fin n, adMat b g k p * adMat b g⁻¹ l i * bracketCoeff b l j p := by
    rw [adMat_basis_sum b g⁻¹ i, sum_lie, map_sum, repr_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_lie, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
      ← sum_bracketCoeff_smul b l j, map_sum, repr_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, ← adMat_apply b g k p]; ring
  rw [← hL, ← hR]; exact congrArg (fun v ↦ b.repr v k) hlie

/-- **Lemma 3.4(3)**: $U_i(\psi^k_j) = \sum_l \psi^l_j c^k_{li}$. -/
theorem holoDirDeriv_leftFrameVec_adInvMat_eq₁ [FiniteDimensional ℂ E] (i j k : Fin n) (g : G) :
    holoDirDeriv (leftFrameVec b i) (fun h ↦ adInvMat b h k j) g =
      ∑ l : Fin n, adInvMat b g l j * bracketCoeff b l i k := by
  have hres := holoDirDeriv_frame_coeff b (leftFrameVec b i) (leftFrameVec b)
    (fun l h ↦ adInvMat b h l j) (fun l m ↦ bracketCoeff b i l m) g
    (TauCeti.leftTrivializationFiberLinearEquiv 𝓘(ℂ, E) G g).symm
    (fun l ↦ by rw [leftFrameVec_apply]; exact TauCeti.mfderiv_inv_mul_mulInvariantVectorField _ g)
    (leftFrameVec_contMDiff b) (fun l ↦ adInvMat_contMDiff b l j)
    (by rw [show (fun h ↦ ∑ l, adInvMat b h l j • leftFrameVec b l h) = rightFrameVec b j from
          funext fun h ↦ (rightFrameVec_eq_sum_leftFrameVec b j h).symm,
          mlieBracket_leftFrameVec_rightFrameVec, Pi.zero_apply])
    (fun l ↦ by rw [mlieBracket_leftFrameVec]) k
  rw [hres, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [bracketCoeff_antisymm b l i k, mul_neg, neg_neg]

/-- **Lemma 3.4(3)**: $U_i(\psi^k_j) = \sum_{l,p} \phi^l_i \psi^k_p c^p_{jl}$. -/
theorem holoDirDeriv_leftFrameVec_adInvMat_eq₂ [FiniteDimensional ℂ E] (i j k : Fin n) (g : G) :
    holoDirDeriv (leftFrameVec b i) (fun h ↦ adInvMat b h k j) g =
      ∑ l : Fin n, ∑ p : Fin n, adMat b g l i * adInvMat b g k p * bracketCoeff b j l p := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le (n := ∞) (by simp)
  rw [holoDirDeriv_leftFrameVec_adInvMat_eq₁, show ∑ l : Fin n, adInvMat b g l j *
      bracketCoeff b l i k = - ∑ l : Fin n, adMat b g⁻¹ l j * bracketCoeff b i l k from by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by
      rw [adInvMat_eq_adMat_inv, bracketCoeff_antisymm b l i k, mul_neg, neg_neg],
    ad_lie_coord b g⁻¹ i j k, inv_inv, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [adInvMat_eq_adMat_inv, bracketCoeff_antisymm b l j p]; ring

/-- **Lemma 3.4(3)**: $V_i(\phi^k_j) = \sum_l \phi^l_j c^k_{il}$. -/
theorem holoDirDeriv_rightFrameVec_adMat_eq₁ [FiniteDimensional ℂ E] (i j k : Fin n) (g : G) :
    holoDirDeriv (rightFrameVec b i) (fun h ↦ adMat b h k j) g =
      ∑ l : Fin n, adMat b g l j * bracketCoeff b i l k := by
  have hres := holoDirDeriv_frame_coeff b (rightFrameVec b i) (rightFrameVec b)
    (fun l h ↦ adMat b h l j) (fun l m ↦ -bracketCoeff b i l m) g
    (rightTrivLinearEquiv (E := E) g).symm (fun l ↦ by
      rw [rightFrameVec_apply]; exact (rightTrivLinearEquiv (E := E) g).symm_apply_apply _)
    (rightFrameVec_contMDiff b) (fun l ↦ adMat_contMDiff b l j)
    (by rw [show (fun h ↦ ∑ l, adMat b h l j • rightFrameVec b l h) = leftFrameVec b j from
          funext fun h ↦ (leftFrameVec_eq_sum_rightFrameVec b j h).symm,
          VectorField.mlieBracket_swap, mlieBracket_leftFrameVec_rightFrameVec, neg_zero,
          Pi.zero_apply])
    (fun l ↦ by rw [mlieBracket_rightFrameVec]; simp only [Finset.sum_neg_distrib, neg_smul]) k
  simpa only [mul_neg, Finset.sum_neg_distrib, neg_neg] using hres

/-- **Lemma 3.4(3)**: $V_i(\phi^k_j) = \sum_{l,p} \phi^k_p \psi^l_i c^p_{lj}$. -/
theorem holoDirDeriv_rightFrameVec_adMat_eq₂ [FiniteDimensional ℂ E] (i j k : Fin n) (g : G) :
    holoDirDeriv (rightFrameVec b i) (fun h ↦ adMat b h k j) g =
      ∑ l : Fin n, ∑ p : Fin n, adMat b g k p * adInvMat b g l i * bracketCoeff b l j p := by
  simpa only [adInvMat_eq_adMat_inv] using
    (holoDirDeriv_rightFrameVec_adMat_eq₁ b i j k g).trans (ad_lie_coord b g i j k)

end Section32

end Papers.arxiv_2512_19353

end
