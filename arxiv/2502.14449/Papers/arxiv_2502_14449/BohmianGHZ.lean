module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert C. Helling, "Bohmian Mechanics fails
   to compute multi-time correlations", arXiv:2502.14449 (v2), https://arxiv.org/abs/2502.14449v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import PaperLib.Analysis.LocallyCompactQuantumGroups.FubiniTensor.Threefold
public import Papers.arxiv_2502_14449.StageAndQubitGHZ
public import Papers.arxiv_2502_14449.BoxSystem
public import Papers.arxiv_2502_14449.BoxObservables

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Three-Particle Box GHZ System, 3D PDE, and Correlations

Section 3 (`GHZbohm.tex`, L382–490, `arXiv:2502.14449v2`) three-particle box GHZ state, Fubini
$L^2([-\pi/2, \pi/2]^3)$ realization, 3D time-dependent Schrödinger solution, non-stationarity,
non-local guiding velocity, multi-time Heisenberg triple correlations, and equal-time `boxCube`
integral agreement, proved under standard Lean axioms. Equal-time Bohmian flow equivariance, the
multi-time Mermin no-go theorem, and Erratum #4 live in `BohmianNoGo.lean`.

## Main declarations

* `ThreeBoxTensor`, `threeBoxMeasure`, `ThreeBoxL2`, `threeBoxFubini`, `boxCube`, `openBoxCube`,
  `boxCube_diff_openBoxCube_volume_zero`: three-particle tensor Hilbert space, product box measure,
  threefold Fubini unitary, and 3D box cube.
* `boxGHZState`, `norm_boxGHZState`, `boxGHZWavefunCoord`, `boxGHZWavefun3D`,
  `threeBoxFubini_boxGHZState_ae`: normalized box GHZ state.
* `boxGHZWavefunTimeWith`, `boxGHZWavefunTime`,
  `isClassicalSchrodingerSolution_boxGHZWavefunTimeWith`, `boxGHZWavefunTime_nonstationary`,
  `boxGHZWavefunTime_guiding_nonlocal`: 3D time-dependent wavefunction, PDE solution,
  non-stationary density, and non-local guiding velocity.
* `threeBoxOp`, `inner_boxGHZState_sigmaAtWith_triple`, `inner_boxGHZState_sigmaOp_triple`,
  `inner_boxGHZState_sigmaAtWith_xyy`, `inner_boxGHZState_single_and_two_body_zero`: exact
  multi-time quantum correlations.
* `integral_boxCube_sign_bohmDensity_eq`, `integral_boxCube_sign_bohmDensity`: equal-time spatial
  probability agreement (`Fig. 4`, `L474–490`).

## Source correspondence

* `GHZbohm.tex` (`arXiv:2502.14449v2`, L382–490, Figs. 2–4): `\label{ghzstate}`, and
  `\label{eq:xyycorrelation}`.

## Formalization Notes

None (Errata #1 and #4 are formalized in `WaysOut.lean`, `FrauchingerRenner.lean`, and
`BohmianNoGo.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_14449

open MeasureTheory PaperLib.Analysis.PDE TauCeti.PDE
open scoped InnerProductSpace ENNReal lp

/-! ### 1. Three-particle tensor space, Fubini unitary, and 3D box cube -/

/-- Three-particle completed Hilbert tensor space `BoxHilbert ⊗̂ BoxHilbert ⊗̂ BoxHilbert`. -/
abbrev ThreeBoxTensor : Type :=
  HilbertTensor ℂ BoxHilbert (HilbertTensor ℂ BoxHilbert BoxHilbert)

/-- Product Lebesgue measure on `ℝ × (ℝ × ℝ)` restricted to `[-π/2, π/2]³`. -/
@[expose] def threeBoxMeasure : Measure (ℝ × (ℝ × ℝ)) :=
  boxMeasure.prod (boxMeasure.prod boxMeasure)

/-- Definitional expansion of `threeBoxMeasure`. -/
theorem threeBoxMeasure_def : threeBoxMeasure = boxMeasure.prod (boxMeasure.prod boxMeasure) := by
  rfl

/-- `threeBoxMeasure` is a finite measure. -/
instance instIsFiniteMeasureThreeBoxMeasure : IsFiniteMeasure threeBoxMeasure := by
  rw [threeBoxMeasure_def]; infer_instance

/-- `threeBoxMeasure` is σ-finite. -/
instance instSigmaFiniteThreeBoxMeasure : SigmaFinite threeBoxMeasure := inferInstance

/-- Three-particle spatial Hilbert space `L²(threeBoxMeasure, ℂ)`. -/
abbrev ThreeBoxL2 : Type := Lp ℂ 2 threeBoxMeasure

/-- Threefold Fubini unitary identifying `ThreeBoxTensor` with `ThreeBoxL2`. -/
def threeBoxFubini : ThreeBoxTensor ≃ₗᵢ[ℂ] ThreeBoxL2 :=
  HilbertTensor.fubiniThreeIsometry ℂ boxMeasure boxMeasure boxMeasure

/-- Definitional expansion of `threeBoxFubini`. -/
theorem threeBoxFubini_def :
    threeBoxFubini = HilbertTensor.fubiniThreeIsometry ℂ boxMeasure boxMeasure boxMeasure := by
  rfl

/-- The three-dimensional spatial box `[-π/2, π/2]³` inside `EuclideanSpace ℝ (Fin 3)`. -/
def boxCube : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∀ i, x i ∈ boxSet}

/-- Definitional expansion of `boxCube`. -/
theorem boxCube_def : boxCube = {x : EuclideanSpace ℝ (Fin 3) | ∀ i, x i ∈ boxSet} := by rfl

/-- Membership characterization for `boxCube`. -/
@[simp] theorem mem_boxCube_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ boxCube ↔ ∀ i, x i ∈ boxSet := Iff.rfl

/-- `boxCube` is measurable in `EuclideanSpace ℝ (Fin 3)`. -/
theorem measurableSet_boxCube : MeasurableSet boxCube := by
  rw [show boxCube = ⋂ i : Fin 3, (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) ⁻¹' boxSet by
    ext x; simp [boxCube_def]]
  exact MeasurableSet.iInter fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable measurableSet_boxSet

/-- Open interior box `(-π/2, π/2)³` inside `EuclideanSpace ℝ (Fin 3)`. -/
def openBoxCube : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋂ i : Fin 3, (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) ⁻¹' Set.Ioo (-Real.pi / 2) (Real.pi / 2)

/-- Definitional expansion of `openBoxCube`. -/
theorem openBoxCube_def : openBoxCube =
    ⋂ i : Fin 3, (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) ⁻¹'
      Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by rfl

/-- Membership characterization for `openBoxCube`. -/
@[simp] theorem mem_openBoxCube_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ openBoxCube ↔ ∀ i, x i ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
  simp [openBoxCube_def]

/-- `openBoxCube` is open in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_openBoxCube : IsOpen openBoxCube :=
  isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- `openBoxCube` is contained in `boxCube`. -/
theorem openBoxCube_subset_boxCube : openBoxCube ⊆ boxCube := fun _ hx i ↦ by
  have hi := Set.mem_iInter.mp hx i
  rw [boxSet_def, Set.mem_Icc]
  exact ⟨hi.1.le, hi.2.le⟩

/-- `openBoxCube` is contained in `interior boxCube`. -/
theorem openBoxCube_subset_interior : openBoxCube ⊆ interior boxCube :=
  interior_maximal openBoxCube_subset_boxCube isOpen_openBoxCube

private def boxCubeEquiv : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (@MeasurableEquiv.finTwoArrow ℝ _)))

private lemma boxCubeEquiv_apply (x : EuclideanSpace ℝ (Fin 3)) :
    boxCubeEquiv x = (x 0, (x 1, x 2)) := rfl

private lemma boxCubeEquiv_symm_coord (p : ℝ × (ℝ × ℝ)) :
    (boxCubeEquiv.symm p) 0 = p.1 ∧ (boxCubeEquiv.symm p) 1 = p.2.1 ∧
      (boxCubeEquiv.symm p) 2 = p.2.2 := ⟨rfl, rfl, rfl⟩

private lemma measurePreserving_boxCubeEquiv_volume :
    MeasurePreserving boxCubeEquiv volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)
      volume volume := volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (@MeasurableEquiv.finTwoArrow ℝ _))
      volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  exact (h1.trans h2).trans h3

private lemma measurePreserving_boxCubeEquiv_restrict :
    MeasurePreserving boxCubeEquiv (volume.restrict boxCube) threeBoxMeasure := by
  have hprod : MeasurableSet (boxSet ×ˢ (boxSet ×ˢ boxSet)) :=
    measurableSet_boxSet.prod (measurableSet_boxSet.prod measurableSet_boxSet)
  have hpre : boxCubeEquiv ⁻¹' (boxSet ×ˢ (boxSet ×ˢ boxSet)) = boxCube := by
    ext x; simp only [Set.mem_preimage, Set.mem_prod, mem_boxCube_iff]; change _ ↔ ∀ i, x i ∈ boxSet
    exact ⟨fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1, h 2⟩⟩
  have hmp := measurePreserving_boxCubeEquiv_volume.restrict_preimage hprod
  rw [hpre] at hmp
  have hm : (volume : Measure (ℝ × (ℝ × ℝ))).restrict (boxSet ×ˢ (boxSet ×ˢ boxSet)) =
      threeBoxMeasure := by
    rw [threeBoxMeasure_def, boxMeasure_def, Measure.prod_restrict, Measure.prod_restrict]; rfl
  rwa [hm] at hmp

/-- The boundary `boxCube \ openBoxCube` has Lebesgue measure zero. -/
theorem boxCube_diff_openBoxCube_volume_zero : volume (boxCube \ openBoxCube) = 0 := by
  let B : Set ℝ := {-Real.pi / 2, Real.pi / 2}
  have hsub : boxCube \ openBoxCube ⊆ boxCubeEquiv ⁻¹'
      ((B ×ˢ Set.univ) ∪ ((Set.univ ×ˢ (B ×ˢ Set.univ)) ∪ (Set.univ ×ˢ (Set.univ ×ˢ B)))) := by
    intro x hx
    have hxb : ∀ i, x i ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) := fun i ↦ by
      simpa [boxSet_def] using hx.1 i
    have hxn : ¬ x ∈ openBoxCube := hx.2
    simp only [openBoxCube, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioo, not_forall,
      not_and_or, not_lt] at hxn
    obtain ⟨i, hi⟩ := hxn
    have heq : x i ∈ B := by
      rcases hi with h | h
      · exact Or.inl (le_antisymm h (hxb i).1)
      · exact Or.inr (le_antisymm (hxb i).2 h)
    simp only [Set.mem_preimage, boxCubeEquiv_apply, Set.mem_union, Set.mem_prod, Set.mem_univ,
      and_true, true_and]
    fin_cases i
    · exact Or.inl heq
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr heq)
  have hB : (volume : Measure ℝ) B = 0 := by
    rw [show B = {-Real.pi / 2} ∪ {Real.pi / 2} by rfl]
    exact measure_union_null Real.volume_singleton Real.volume_singleton
  have h01 : volume (B ×ˢ (Set.univ : Set (ℝ × ℝ))) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hB, zero_mul]
  have h02 : volume ((Set.univ : Set ℝ) ×ˢ (B ×ˢ (Set.univ : Set ℝ))) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod,
      show volume (B ×ˢ (Set.univ : Set ℝ)) = 0 by
        rw [Measure.volume_eq_prod, Measure.prod_prod, hB, zero_mul], mul_zero]
  have h03 : volume ((Set.univ : Set ℝ) ×ˢ ((Set.univ : Set ℝ) ×ˢ B)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod,
      show volume ((Set.univ : Set ℝ) ×ˢ B) = 0 by
        rw [Measure.volume_eq_prod, Measure.prod_prod, hB, mul_zero], mul_zero]
  exact measure_mono_null hsub (measurePreserving_boxCubeEquiv_volume.preimage_null
    (measure_union_null h01 (measure_union_null h02 h03)))

/-- The boundary `boxCube \ interior boxCube` has Lebesgue measure zero. -/
theorem boxCube_diff_interior_volume_zero : volume (boxCube \ interior boxCube) = 0 :=
  measure_mono_null (Set.sdiff_subset_sdiff_right openBoxCube_subset_interior)
    boxCube_diff_openBoxCube_volume_zero

/-! ### 2. The Box GHZ state and its spatial wavefunction -/

/-- Three-particle spatial GHZ state:
`\Psi_{GHZ} = \frac{1}{\sqrt{2}}(g \otimes g \otimes g - e \otimes e \otimes e)`. -/
def boxGHZState : ThreeBoxTensor :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    (HilbertTensor.tmul ℂ groundState (HilbertTensor.tmul ℂ groundState groundState) -
      HilbertTensor.tmul ℂ excitedState (HilbertTensor.tmul ℂ excitedState excitedState))

/-- Definitional expansion of `boxGHZState`. -/
theorem boxGHZState_def :
    boxGHZState = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      (HilbertTensor.tmul ℂ groundState (HilbertTensor.tmul ℂ groundState groundState) -
        HilbertTensor.tmul ℂ excitedState (HilbertTensor.tmul ℂ excitedState excitedState)) := by
  rfl

/-- The box GHZ state `boxGHZState` is normalized: `‖boxGHZState‖ = 1`. -/
theorem norm_boxGHZState : ‖boxGHZState‖ = 1 := by
  have hg1 : ⟪groundState, groundState⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_groundState]; simp
  have he1 : ⟪excitedState, excitedState⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_excitedState]; simp
  have hge : ⟪groundState, excitedState⟫_ℂ = 0 := inner_groundState_excitedState
  have heg : ⟪excitedState, groundState⟫_ℂ = 0 := by rw [← inner_conj_symm, hge, map_zero]
  have hinner : ⟪boxGHZState, boxGHZState⟫_ℂ = 1 := by
    rw [boxGHZState_def, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      inner_sub_right]
    simp only [HilbertTensor.inner_tmul, hg1, he1, hge, heg, mul_zero, mul_one, sub_zero,
      zero_sub, sub_neg_eq_add, Complex.conj_ofReal]
    rw [show (1 + 1 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (by
      rw [← mul_assoc, one_div_mul_one_div, mul_comm, mul_div_assoc', mul_one, ← sq,
        Real.sq_sqrt (by norm_num)]; norm_num)
  have hsq : ‖boxGHZState‖ ^ 2 = 1 :=
    Complex.ofReal_inj.mp (by simpa [inner_self_eq_norm_sq_to_K] using hinner)
  nlinarith [norm_nonneg boxGHZState]

/-- Coordinate form of the box GHZ wavefunction:
`\Psi_{GHZ}(x,y,z) = \frac{1}{\sqrt{2}}(g(x)g(y)g(z) - e(x)e(y)e(z))`. -/
def boxGHZWavefunCoord (x y z : ℝ) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    (groundWavefun x * groundWavefun y * groundWavefun z -
      excitedWavefun x * excitedWavefun y * excitedWavefun z)

/-- Definitional expansion of `boxGHZWavefunCoord`. -/
theorem boxGHZWavefunCoord_def :
    boxGHZWavefunCoord = fun x y z : ℝ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (groundWavefun x * groundWavefun y * groundWavefun z -
        excitedWavefun x * excitedWavefun y * excitedWavefun z) := by rfl

/-- Pointwise evaluation of `boxGHZWavefunCoord`. -/
@[simp] theorem boxGHZWavefunCoord_apply (x y z : ℝ) :
    boxGHZWavefunCoord x y z = ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (groundWavefun x * groundWavefun y * groundWavefun z -
        excitedWavefun x * excitedWavefun y * excitedWavefun z) := by rfl

/-- Three-dimensional Euclidean representation of the box GHZ wavefunction. -/
def boxGHZWavefun3D (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  boxGHZWavefunCoord (x 0) (x 1) (x 2)

/-- Definitional expansion of `boxGHZWavefun3D`. -/
theorem boxGHZWavefun3D_def :
    boxGHZWavefun3D = fun x : EuclideanSpace ℝ (Fin 3) ↦
      boxGHZWavefunCoord (x 0) (x 1) (x 2) := by rfl

/-- Pointwise evaluation of `boxGHZWavefun3D`. -/
@[simp] theorem boxGHZWavefun3D_apply (x : EuclideanSpace ℝ (Fin 3)) :
    boxGHZWavefun3D x = boxGHZWavefunCoord (x 0) (x 1) (x 2) := by rfl

private lemma ae_threeBox_fst {f g : ℝ → ℂ} (h : f =ᵐ[boxMeasure] g) :
    (fun p : ℝ × (ℝ × ℝ) ↦ f p.1) =ᵐ[threeBoxMeasure] fun p ↦ g p.1 := by
  rw [threeBoxMeasure_def]
  exact (Measure.quasiMeasurePreserving_fst (μ := boxMeasure)
    (ν := boxMeasure.prod boxMeasure)).ae_eq_comp h

private lemma ae_threeBox_snd_fst {f g : ℝ → ℂ} (h : f =ᵐ[boxMeasure] g) :
    (fun p : ℝ × (ℝ × ℝ) ↦ f p.2.1) =ᵐ[threeBoxMeasure] fun p ↦ g p.2.1 := by
  rw [threeBoxMeasure_def]
  exact ((Measure.quasiMeasurePreserving_fst (μ := boxMeasure) (ν := boxMeasure)).comp
    (Measure.quasiMeasurePreserving_snd (μ := boxMeasure)
      (ν := boxMeasure.prod boxMeasure))).ae_eq_comp h

private lemma ae_threeBox_snd_snd {f g : ℝ → ℂ} (h : f =ᵐ[boxMeasure] g) :
    (fun p : ℝ × (ℝ × ℝ) ↦ f p.2.2) =ᵐ[threeBoxMeasure] fun p ↦ g p.2.2 := by
  rw [threeBoxMeasure_def]
  exact ((Measure.quasiMeasurePreserving_snd (μ := boxMeasure) (ν := boxMeasure)).comp
    (Measure.quasiMeasurePreserving_snd (μ := boxMeasure)
      (ν := boxMeasure.prod boxMeasure))).ae_eq_comp h

private lemma threeBoxFubini_sub_tmul_ae (c₁ c₂ : ℂ) {u₁ v₁ w₁ u₂ v₂ w₂ : BoxHilbert}
    {f₁ g₁ h₁ f₂ g₂ h₂ : ℝ → ℂ}
    (hu₁ : ⇑u₁ =ᵐ[boxMeasure] f₁) (hv₁ : ⇑v₁ =ᵐ[boxMeasure] g₁) (hw₁ : ⇑w₁ =ᵐ[boxMeasure] h₁)
    (hu₂ : ⇑u₂ =ᵐ[boxMeasure] f₂) (hv₂ : ⇑v₂ =ᵐ[boxMeasure] g₂) (hw₂ : ⇑w₂ =ᵐ[boxMeasure] h₂) :
    ⇑(threeBoxFubini (c₁ • HilbertTensor.tmul ℂ u₁ (HilbertTensor.tmul ℂ v₁ w₁) -
      c₂ • HilbertTensor.tmul ℂ u₂ (HilbertTensor.tmul ℂ v₂ w₂))) =ᵐ[threeBoxMeasure]
      fun p ↦ c₁ * (f₁ p.1 * g₁ p.2.1 * h₁ p.2.2) -
        c₂ * (f₂ p.1 * g₂ p.2.1 * h₂ p.2.2) := by
  let t₁ := HilbertTensor.tmul ℂ u₁ (HilbertTensor.tmul ℂ v₁ w₁)
  let t₂ := HilbertTensor.tmul ℂ u₂ (HilbertTensor.tmul ℂ v₂ w₂)
  have ht1 : ⇑(threeBoxFubini t₁) =ᵐ[threeBoxMeasure]
      fun p ↦ u₁ p.1 * (v₁ p.2.1 * w₁ p.2.2) := by
    change ⇑(HilbertTensor.fubiniThreeIsometry ℂ boxMeasure boxMeasure boxMeasure t₁) =ᵐ[
      boxMeasure.prod (boxMeasure.prod boxMeasure)] _
    exact HilbertTensor.coeFn_fubiniThreeIsometry_tmul (𝕜 := ℂ) u₁ v₁ w₁
  have ht2 : ⇑(threeBoxFubini t₂) =ᵐ[threeBoxMeasure]
      fun p ↦ u₂ p.1 * (v₂ p.2.1 * w₂ p.2.2) := by
    change ⇑(HilbertTensor.fubiniThreeIsometry ℂ boxMeasure boxMeasure boxMeasure t₂) =ᵐ[
      boxMeasure.prod (boxMeasure.prod boxMeasure)] _
    exact HilbertTensor.coeFn_fubiniThreeIsometry_tmul (𝕜 := ℂ) u₂ v₂ w₂
  rw [map_sub, map_smul, map_smul]
  filter_upwards [Lp.coeFn_sub (c₁ • threeBoxFubini t₁) (c₂ • threeBoxFubini t₂),
    Lp.coeFn_smul c₁ (threeBoxFubini t₁), Lp.coeFn_smul c₂ (threeBoxFubini t₂),
    ht1, ht2, ae_threeBox_fst hu₁, ae_threeBox_snd_fst hv₁, ae_threeBox_snd_snd hw₁,
    ae_threeBox_fst hu₂, ae_threeBox_snd_fst hv₂, ae_threeBox_snd_snd hw₂]
    with p hsub hs1 hs2 hp1 hp2 ha1 hb1 hc1 ha2 hb2 hc2
  change (c₁ • threeBoxFubini t₁ - c₂ • threeBoxFubini t₂) p = _ at hsub
  rw [hsub, Pi.sub_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    hp1, hp2, ha1, hb1, hc1, ha2, hb2, hc2]
  ring

/-- Almost-everywhere spatial representative of `threeBoxFubini boxGHZState` in `ThreeBoxL2`. -/
theorem threeBoxFubini_boxGHZState_ae :
    ⇑(threeBoxFubini boxGHZState) =ᵐ[threeBoxMeasure]
      fun p ↦ boxGHZWavefunCoord p.1 p.2.1 p.2.2 := by
  have hlin : boxGHZState =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) •
          HilbertTensor.tmul ℂ groundState (HilbertTensor.tmul ℂ groundState groundState) -
        ((1 / Real.sqrt 2 : ℝ) : ℂ) •
          HilbertTensor.tmul ℂ excitedState (HilbertTensor.tmul ℂ excitedState excitedState) := by
    rw [boxGHZState_def, smul_sub]
  rw [hlin]
  filter_upwards [threeBoxFubini_sub_tmul_ae _ _ groundState_ae groundState_ae groundState_ae
    excitedState_ae excitedState_ae excitedState_ae] with p hp
  rw [hp, boxGHZWavefunCoord_apply]; ring

/-! ### 3. Time-dependent 3D GHZ wavefunction, PDE, non-stationarity, and non-locality -/

/-- Time-dependent 3D two-level box GHZ wavefunction for equal particle masses `m`. -/
def boxGHZWavefunTimeWith (m t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    (Complex.exp (-Complex.I * ((3 * dirichletEnergy m 1 * t : ℝ) : ℂ)) *
        groundWavefun (x 0) * groundWavefun (x 1) * groundWavefun (x 2) -
      Complex.exp (-Complex.I * ((3 * dirichletEnergy m 2 * t : ℝ) : ℂ)) *
        excitedWavefun (x 0) * excitedWavefun (x 1) * excitedWavefun (x 2))

/-- Definitional expansion of `boxGHZWavefunTimeWith`. -/
theorem boxGHZWavefunTimeWith_def (m t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    boxGHZWavefunTimeWith m t x = ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (Complex.exp (-Complex.I * ((3 * dirichletEnergy m 1 * t : ℝ) : ℂ)) *
          groundWavefun (x 0) * groundWavefun (x 1) * groundWavefun (x 2) -
        Complex.exp (-Complex.I * ((3 * dirichletEnergy m 2 * t : ℝ) : ℂ)) *
          excitedWavefun (x 0) * excitedWavefun (x 1) * excitedWavefun (x 2)) := by rfl

/-- Pointwise evaluation of `boxGHZWavefunTimeWith`. -/
@[simp] theorem boxGHZWavefunTimeWith_apply (m t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    boxGHZWavefunTimeWith m t x = ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (Complex.exp (-Complex.I * ((3 * dirichletEnergy m 1 * t : ℝ) : ℂ)) *
          groundWavefun (x 0) * groundWavefun (x 1) * groundWavefun (x 2) -
        Complex.exp (-Complex.I * ((3 * dirichletEnergy m 2 * t : ℝ) : ℂ)) *
          excitedWavefun (x 0) * excitedWavefun (x 1) * excitedWavefun (x 2)) := by rfl

/-- Time-dependent 3D box GHZ wavefunction at mass `m = 1/2`. -/
def boxGHZWavefunTime (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  boxGHZWavefunTimeWith (1 / 2) t x

/-- Definitional expansion of `boxGHZWavefunTime`. -/
theorem boxGHZWavefunTime_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    boxGHZWavefunTime t x = boxGHZWavefunTimeWith (1 / 2) t x := by rfl

/-- Pointwise evaluation of `boxGHZWavefunTime`. -/
@[simp] theorem boxGHZWavefunTime_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    boxGHZWavefunTime t x = boxGHZWavefunTimeWith (1 / 2) t x := by rfl

/-- At `t = 0`, `boxGHZWavefunTimeWith m 0` coincides with `boxGHZWavefun3D`. -/
theorem boxGHZWavefunTimeWith_zero (m : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    boxGHZWavefunTimeWith m 0 x = boxGHZWavefun3D x := by simp

/-- At `t = 0`, `boxGHZWavefunTime 0` coincides with `boxGHZWavefun3D`. -/
theorem boxGHZWavefunTime_zero (x : EuclideanSpace ℝ (Fin 3)) :
    boxGHZWavefunTime 0 x = boxGHZWavefun3D x := by simp

/-- Dirichlet boundary condition on all six faces `x_i = ±π/2` of `boxCube`. -/
theorem boxGHZWavefunTimeWith_boundary (m t : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ∃ i : Fin 3, x i = Real.pi / 2 ∨ x i = -Real.pi / 2) :
    boxGHZWavefunTimeWith m t x = 0 := by
  obtain ⟨i, hi⟩ := hx
  rw [boxGHZWavefunTimeWith_apply]
  have hpi : ∀ r : ℝ, r = Real.pi / 2 ∨ r = -Real.pi / 2 →
      groundWavefun r = 0 ∧ excitedWavefun r = 0 := fun r hr ↦ by
    rcases hr with rfl | rfl
    · exact ⟨groundWavefun_pi_div_two, excitedWavefun_pi_div_two⟩
    · exact ⟨groundWavefun_neg_pi_div_two, excitedWavefun_neg_pi_div_two⟩
  fin_cases i
  · obtain ⟨hg, he⟩ := hpi (x 0) hi; rw [hg, he]; simp
  · obtain ⟨hg, he⟩ := hpi (x 1) hi; rw [hg, he]; simp
  · obtain ⟨hg, he⟩ := hpi (x 2) hi; rw [hg, he]; simp

private lemma partialDeriv_fin3_prod (c : ℂ) (f₀ f₁ f₂ : ℝ → ℂ)
    (hf₀ : Differentiable ℝ f₀) (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (x : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv 0 (fun y ↦ c * (f₀ (y 0) * f₁ (y 1) * f₂ (y 2))) x =
        c * (deriv f₀ (x 0) * f₁ (x 1) * f₂ (x 2)) ∧
      partialDeriv 1 (fun y ↦ c * (f₀ (y 0) * f₁ (y 1) * f₂ (y 2))) x =
        c * (f₀ (x 0) * deriv f₁ (x 1) * f₂ (x 2)) ∧
      partialDeriv 2 (fun y ↦ c * (f₀ (y 0) * f₁ (y 1) * f₂ (y 2))) x =
        c * (f₀ (x 0) * f₁ (x 1) * deriv f₂ (x 2)) := by
  have hd : ∀ (j i : Fin 3) (f : ℝ → ℂ),
      ((fderiv ℝ f (x j)).comp (EuclideanSpace.proj (𝕜 := ℝ) j).toContinuousLinearMap)
        (EuclideanSpace.single i (1 : ℝ)) = if i = j then deriv f (x j) else 0 := fun j i f ↦ by
    rw [ContinuousLinearMap.comp_apply]
    change fderiv ℝ f (x j) (EuclideanSpace.single i (1 : ℝ) j) = _
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hp : ∀ (j : Fin 3) (f : ℝ → ℂ), DifferentiableAt ℝ f (x j) →
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ f (y j))
        ((fderiv ℝ f (x j)).comp (EuclideanSpace.proj (𝕜 := ℝ) j).toContinuousLinearMap) x :=
    fun j _ h ↦ h.hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have h012 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ c * (f₀ (y 0) * f₁ (y 1) * f₂ (y 2))) _ x :=
    (((hp 0 f₀ (hf₀ (x 0))).mul (hp 1 f₁ (hf₁ (x 1)))).mul
      (hp 2 f₂ (hf₂ (x 2)))).const_mul c
  refine ⟨?_, ?_, ?_⟩
  · rw [partialDeriv_apply, h012.fderiv]; simp [-mul_eq_mul_left_iff, hd]; ring
  · rw [partialDeriv_apply, h012.fderiv]; simp [-mul_eq_mul_left_iff, hd]; ring
  · rw [partialDeriv_apply, h012.fderiv]; simp [-mul_eq_mul_left_iff, hd]

private lemma partialDeriv2_fin3_prod (c : ℂ) (f₀ f₁ f₂ : ℝ → ℂ)
    (hf₀ : ContDiff ℝ 2 f₀) (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (x : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv 0 (partialDeriv 0 (fun y ↦ c * (f₀ (y 0) * f₁ (y 1) * f₂ (y 2)))) x =
        c * (deriv^[2] f₀ (x 0) * f₁ (x 1) * f₂ (x 2)) ∧
      partialDeriv 1 (partialDeriv 1 (fun y ↦ c * (f₀ (y 0) * f₁ (y 1) * f₂ (y 2)))) x =
        c * (f₀ (x 0) * deriv^[2] f₁ (x 1) * f₂ (x 2)) ∧
      partialDeriv 2 (partialDeriv 2 (fun y ↦ c * (f₀ (y 0) * f₁ (y 1) * f₂ (y 2)))) x =
        c * (f₀ (x 0) * f₁ (x 1) * deriv^[2] f₂ (x 2)) := by
  have d0 := hf₀.differentiable (by norm_num)
  have d1 := hf₁.differentiable (by norm_num)
  have d2 := hf₂.differentiable (by norm_num)
  have d0' := ((contDiff_succ_iff_deriv (n := 1)).mp hf₀).2.2.differentiable (by norm_num)
  have d1' := ((contDiff_succ_iff_deriv (n := 1)).mp hf₁).2.2.differentiable (by norm_num)
  have d2' := ((contDiff_succ_iff_deriv (n := 1)).mp hf₂).2.2.differentiable (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [show partialDeriv 0 (fun y ↦ c * (f₀ (y 0) * f₁ (y 1) * f₂ (y 2))) =
        fun y ↦ c * (deriv f₀ (y 0) * f₁ (y 1) * f₂ (y 2)) from
      funext fun y ↦ (partialDeriv_fin3_prod c f₀ f₁ f₂ d0 d1 d2 y).1]
    exact (partialDeriv_fin3_prod c (deriv f₀) f₁ f₂ d0' d1 d2 x).1
  · rw [show partialDeriv 1 (fun y ↦ c * (f₀ (y 0) * f₁ (y 1) * f₂ (y 2))) =
        fun y ↦ c * (f₀ (y 0) * deriv f₁ (y 1) * f₂ (y 2)) from
      funext fun y ↦ (partialDeriv_fin3_prod c f₀ f₁ f₂ d0 d1 d2 y).2.1]
    exact (partialDeriv_fin3_prod c f₀ (deriv f₁) f₂ d0 d1' d2 x).2.1
  · rw [show partialDeriv 2 (fun y ↦ c * (f₀ (y 0) * f₁ (y 1) * f₂ (y 2))) =
        fun y ↦ c * (f₀ (y 0) * f₁ (y 1) * deriv f₂ (y 2)) from
      funext fun y ↦ (partialDeriv_fin3_prod c f₀ f₁ f₂ d0 d1 d2 y).2.2]
    exact (partialDeriv_fin3_prod c f₀ f₁ (deriv f₂) d0 d1 d2' x).2.2

private lemma contDiff_groundWavefun : ContDiff ℝ 2 groundWavefun :=
  dirichletWavefun_one ▸ contDiff_dirichletWavefun 1

private lemma contDiff_excitedWavefun : ContDiff ℝ 2 excitedWavefun :=
  dirichletWavefun_two ▸ contDiff_dirichletWavefun 2

private lemma contDiff_fin3_prod {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (c : ℂ) :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ c * (f (y 0) * f (y 1) * f (y 2))) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact contDiff_const.mul (((hf.comp (hp 0)).mul (hf.comp (hp 1))).mul (hf.comp (hp 2)))

/-- `boxGHZWavefunTimeWith m` solves the 3D free Schrödinger equation for equal masses `m ≠ 0`. -/
theorem isClassicalSchrodingerSolution_boxGHZWavefunTimeWith {m : ℝ} (hm : m ≠ 0) :
    IsClassicalSchrodingerSolution (fun _ ↦ m) (fun _ ↦ 0) Set.univ Set.univ
      (boxGHZWavefunTimeWith m) := by
  rw [isClassicalSchrodingerSolution_iff]
  intro t _ x _
  let α : ℕ+ → ℝ → ℂ := fun n s ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((3 * dirichletEnergy m n * s : ℝ) : ℂ))
  have hα : ∀ n : ℕ+,
      HasDerivAt (α n) ((-Complex.I * ((3 * dirichletEnergy m n : ℝ) : ℂ)) * α n t) t := fun n ↦ by
    have hr : HasDerivAt (fun s : ℝ ↦ ((3 * dirichletEnergy m n * s : ℝ) : ℂ))
        ((3 * dirichletEnergy m n : ℝ) : ℂ) t := by
      simpa using ((hasDerivAt_id t).const_mul (3 * dirichletEnergy m n)).ofReal_comp
    have hc := (hr.const_mul (-Complex.I)).cexp.const_mul ((1 / Real.sqrt 2 : ℝ) : ℂ)
    simpa only [α, Function.comp_def, mul_comm (α n t)] using (hc.congr_deriv (by ring))
  let G : EuclideanSpace ℝ (Fin 3) → ℂ := fun y ↦
    α 1 t * (groundWavefun (y 0) * groundWavefun (y 1) * groundWavefun (y 2))
  let E : EuclideanSpace ℝ (Fin 3) → ℂ := fun y ↦
    α 2 t * (excitedWavefun (y 0) * excitedWavefun (y 1) * excitedWavefun (y 2))
  have hG_cd : ContDiff ℝ 2 G := contDiff_fin3_prod contDiff_groundWavefun (α 1 t)
  have hE_cd : ContDiff ℝ 2 E := contDiff_fin3_prod contDiff_excitedWavefun (α 2 t)
  have hfun : boxGHZWavefunTimeWith m t = fun y ↦ G y - E y := by
    ext y; simp [boxGHZWavefunTimeWith_apply, G, E, α]; ring
  refine ⟨?_, (hfun ▸ hG_cd.sub hE_cd).contDiffAt⟩
  have hdt : HasDerivWithinAt (fun s ↦ boxGHZWavefunTimeWith m s x)
      (((-Complex.I * ((3 * dirichletEnergy m 1 : ℝ) : ℂ)) * α 1 t) *
          (groundWavefun (x 0) * groundWavefun (x 1) * groundWavefun (x 2)) -
        ((-Complex.I * ((3 * dirichletEnergy m 2 : ℝ) : ℂ)) * α 2 t) *
          (excitedWavefun (x 0) * excitedWavefun (x 1) * excitedWavefun (x 2)))
      Set.univ t := by
    have hsub := ((hα 1).mul_const
        (groundWavefun (x 0) * groundWavefun (x 1) * groundWavefun (x 2))).sub
      ((hα 2).mul_const (excitedWavefun (x 0) * excitedWavefun (x 1) * excitedWavefun (x 2)))
    refine hsub.hasDerivWithinAt.congr (fun s _ ↦ ?_) ?_ <;>
      · simp [boxGHZWavefunTimeWith_apply, α]; ring
  have hpd2 : ∀ i : Fin 3,
      partialDeriv i (partialDeriv i (boxGHZWavefunTimeWith m t)) x =
        α 1 t * (-(groundWavefun (x 0) * groundWavefun (x 1) * groundWavefun (x 2))) -
          α 2 t * (-((4 : ℂ) * (excitedWavefun (x 0) * excitedWavefun (x 1) *
            excitedWavefun (x 2)))) := fun i ↦ by
    have hpd1_fn : partialDeriv i (boxGHZWavefunTimeWith m t) =
        fun y ↦ partialDeriv i G y - partialDeriv i E y := funext fun y ↦ by
      rw [hfun]
      exact partialDeriv_sub i (hG_cd.differentiable (by norm_num) y)
        (hE_cd.differentiable (by norm_num) y)
    rw [hpd1_fn, partialDeriv_sub i
      (((hG_cd.partialDeriv (m := 1) (by norm_num) i).differentiable (by norm_num)) x)
      (((hE_cd.partialDeriv (m := 1) (by norm_num) i).differentiable (by norm_num)) x)]
    have hg := partialDeriv2_fin3_prod (α 1 t) groundWavefun groundWavefun groundWavefun
      contDiff_groundWavefun contDiff_groundWavefun contDiff_groundWavefun x
    have he := partialDeriv2_fin3_prod (α 2 t) excitedWavefun excitedWavefun excitedWavefun
      contDiff_excitedWavefun contDiff_excitedWavefun contDiff_excitedWavefun x
    have hg2 : ∀ r : ℝ, deriv^[2] groundWavefun r = -groundWavefun r := fun r ↦ by
      rw [← neg_neg (deriv^[2] groundWavefun r), second_deriv_groundWavefun r]
    have he2 : ∀ r : ℝ, deriv^[2] excitedWavefun r = -((4 : ℂ) * excitedWavefun r) := fun r ↦ by
      rw [← neg_neg (deriv^[2] excitedWavefun r), second_deriv_excitedWavefun r]
    fin_cases i
    · change partialDeriv 0 (partialDeriv 0 G) x - partialDeriv 0 (partialDeriv 0 E) x = _
      rw [hg.1, he.1, hg2, he2]; ring
    · change partialDeriv 1 (partialDeriv 1 G) x - partialDeriv 1 (partialDeriv 1 E) x = _
      rw [hg.2.1, he.2.1, hg2, he2]; ring
    · change partialDeriv 2 (partialDeriv 2 G) x - partialDeriv 2 (partialDeriv 2 E) x = _
      rw [hg.2.2, he.2.2, hg2, he2]; ring
  have hrhs : (-Complex.I) * (-∑ i : Fin 3, ((1 / (2 * m) : ℝ) : ℂ) *
        partialDeriv i (partialDeriv i (boxGHZWavefunTimeWith m t)) x +
      ((0 : ℝ) : ℂ) * boxGHZWavefunTimeWith m t x) =
      ((-Complex.I * ((3 * dirichletEnergy m 1 : ℝ) : ℂ)) * α 1 t) *
          (groundWavefun (x 0) * groundWavefun (x 1) * groundWavefun (x 2)) -
        ((-Complex.I * ((3 * dirichletEnergy m 2 : ℝ) : ℂ)) * α 2 t) *
          (excitedWavefun (x 0) * excitedWavefun (x 1) * excitedWavefun (x 2)) := by
    simp only [hpd2, Fin.sum_univ_three, Complex.ofReal_zero, zero_mul, add_zero,
      dirichletEnergy_apply, PNat.val_ofNat, Nat.cast_ofNat]
    push_cast; field_simp [hm]; ring
  rwa [hrhs]

/-- `boxGHZWavefunTime` solves the 3D free Schrödinger equation at mass `m = 1/2`. -/
theorem isClassicalSchrodingerSolution_boxGHZWavefunTime :
    IsClassicalSchrodingerSolution (fun _ ↦ 1 / 2) (fun _ ↦ 0) Set.univ Set.univ
      boxGHZWavefunTime :=
  isClassicalSchrodingerSolution_boxGHZWavefunTimeWith (by norm_num)

/-- `boxGHZWavefunTime` is non-stationary (`L402–403`): `|Ψ_{GHZ}(0, x)|² ≠ |Ψ_{GHZ}(π/9, x)|²`
at the interior point `(π/4, π/4, π/4) ∈ boxCube`. -/
theorem boxGHZWavefunTime_nonstationary :
    ∃ x ∈ boxCube,
      bohmDensity boxGHZWavefunTime 0 x ≠ bohmDensity boxGHZWavefunTime (Real.pi / 9) x := by
  let x : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun _ ↦ Real.pi / 4)
  have hx_mem : x ∈ boxCube := fun _ ↦ by
    rw [boxSet_def, Set.mem_Icc]
    change -Real.pi / 2 ≤ Real.pi / 4 ∧ Real.pi / 4 ≤ Real.pi / 2
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  let g0 : ℝ := Real.sqrt (2 / Real.pi) * Real.cos (Real.pi / 4)
  let e0 : ℝ := Real.sqrt (2 / Real.pi) * Real.sin (2 * (Real.pi / 4))
  have hg_pos : 0 < g0 := mul_pos (Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have he_pos : 0 < e0 := by
    dsimp only [e0]; rw [show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two,
      mul_one]; exact Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)
  let G : ℝ := g0 ^ 3
  let E : ℝ := e0 ^ 3
  have hG_pos : 0 < G := pow_pos hg_pos 3
  have hE_pos : 0 < E := pow_pos he_pos 3
  have hx0 : x 0 = Real.pi / 4 ∧ x 1 = Real.pi / 4 ∧ x 2 = Real.pi / 4 := ⟨rfl, rfl, rfl⟩
  have hg_val : groundWavefun (Real.pi / 4) = (g0 : ℂ) := groundWavefun_apply _
  have he_val : excitedWavefun (Real.pi / 4) = (e0 : ℂ) := excitedWavefun_apply _
  have h0 : bohmDensity boxGHZWavefunTime 0 x = (1 / 2) * (G - E) ^ 2 := by
    rw [bohmDensity_apply, boxGHZWavefunTime_zero, boxGHZWavefun3D_apply, boxGHZWavefunCoord_apply,
      hx0.1, hx0.2.1, hx0.2.2, hg_val, he_val]
    have hrew : ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((g0 : ℂ) * (g0 : ℂ) * (g0 : ℂ) - (e0 : ℂ) * (e0 : ℂ) * (e0 : ℂ)) =
        (((1 / Real.sqrt 2) * (G - E) : ℝ) : ℂ) := by push_cast [G, E]; ring
    rw [hrew, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, one_div_pow,
      Real.sq_sqrt (by norm_num)]
  have hpi9 : bohmDensity boxGHZWavefunTime (Real.pi / 9) x = (1 / 2) * (G + E) ^ 2 := by
    rw [bohmDensity_apply, boxGHZWavefunTime_apply, boxGHZWavefunTimeWith_apply,
      dirichletEnergy_half_one, dirichletEnergy_half_two, hx0.1, hx0.2.1, hx0.2.2, hg_val, he_val]
    have ha1 : -Complex.I * ((3 * 1 * (Real.pi / 9) : ℝ) : ℂ) =
        (-Complex.I) * ((Real.pi / 3 : ℝ) : ℂ) := by push_cast; ring
    have hexp2 : Complex.exp (-Complex.I * ((3 * 4 * (Real.pi / 9) : ℝ) : ℂ)) =
        -Complex.exp (-Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) := by
      rw [show -Complex.I * ((3 * 4 * (Real.pi / 9) : ℝ) : ℂ) =
          (-Complex.I) * ((Real.pi / 3 : ℝ) : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
        Complex.exp_add, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.cos_pi, Real.sin_neg,
        Real.sin_pi]
      simp
    have hfac : ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * ((3 * 1 * (Real.pi / 9) : ℝ) : ℂ)) *
            (g0 : ℂ) * (g0 : ℂ) * (g0 : ℂ) -
          Complex.exp (-Complex.I * ((3 * 4 * (Real.pi / 9) : ℝ) : ℂ)) *
            (e0 : ℂ) * (e0 : ℂ) * (e0 : ℂ)) =
        Complex.exp (((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I) *
          (((1 / Real.sqrt 2) * (G + E) : ℝ) : ℂ) := by
      rw [ha1, hexp2]; push_cast [G, E]; ring_nf
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, mul_pow, one_div_pow, Real.sq_sqrt (by norm_num)]
  refine ⟨x, hx_mem, fun heq ↦ ?_⟩
  rw [h0, hpi9] at heq
  linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hG_pos) hE_pos]

/-- Explicit non-locality of the Bohmian guiding velocity (`L158–168`, `L513–514`): at `t = π/18`,
two interior points `x, x' ∈ boxCube` with identical first coordinate `x 0 = x' 0 = 0` and
nonvanishing wavefunction have strictly different first-particle velocities `v_0`. -/
theorem boxGHZWavefunTime_guiding_nonlocal :
    ∃ x x' : EuclideanSpace ℝ (Fin 3),
      x ∈ interior boxCube ∧ x' ∈ interior boxCube ∧
      x ∈ boxCube ∧ x' ∈ boxCube ∧ x 0 = x' 0 ∧
      boxGHZWavefunTime (Real.pi / 18) x ≠ 0 ∧
      boxGHZWavefunTime (Real.pi / 18) x' ≠ 0 ∧
      bohmVelocity (fun _ ↦ 1 / 2) boxGHZWavefunTime (Real.pi / 18) x 0 ≠
        bohmVelocity (fun _ ↦ 1 / 2) boxGHZWavefunTime (Real.pi / 18) x' 0 := by
  let x : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun _ ↦ 0)
  let x' : EuclideanSpace ℝ (Fin 3) :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, Real.pi / 4, Real.pi / 4]
  have hpi_oo : (0 : ℝ) ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      Real.pi / 4 ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
     ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  have hx_U : x ∈ openBoxCube := Set.mem_iInter.mpr fun _ ↦ hpi_oo.1
  have hx'_U : x' ∈ openBoxCube := Set.mem_iInter.mpr fun i ↦ by
    fin_cases i <;> [exact hpi_oo.1; exact hpi_oo.2; exact hpi_oo.2]
  let s : ℂ := (Real.sqrt (2 / Real.pi) : ℂ)
  let c : ℂ := (Real.cos (Real.pi / 4) : ℂ)
  let t : ℝ := Real.pi / 18
  let ph : ℂ := Complex.exp (-Complex.I * ((3 * dirichletEnergy (1 / 2) 1 * t : ℝ) : ℂ))
  have hg0 : groundWavefun 0 = s := by simp [groundWavefun_apply, s]
  have he0 : excitedWavefun 0 = 0 := by simp [excitedWavefun_apply]
  have hdg0 : deriv groundWavefun 0 = 0 :=
    (by simpa [groundWavefun_def] using
      ((Real.hasDerivAt_cos 0).const_mul (Real.sqrt (2 / Real.pi))).ofReal_comp :
      HasDerivAt groundWavefun 0 0).deriv
  have hde0 : deriv excitedWavefun 0 = 2 * s := by
    have h2 : HasDerivAt (fun y : ℝ ↦ (2 : ℝ) * y) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    have hr : HasDerivAt (fun y : ℝ ↦ Real.sqrt (2 / Real.pi) * Real.sin (2 * y))
        (2 * Real.sqrt (2 / Real.pi)) 0 := by
      simpa [Function.comp_def, mul_comm] using
        ((Real.hasDerivAt_sin (2 * 0)).comp (0 : ℝ) h2).const_mul (Real.sqrt (2 / Real.pi))
    have hc : HasDerivAt excitedWavefun (2 * s) 0 := by
      simpa [excitedWavefun_def, s] using hr.ofReal_comp
    exact hc.deriv
  have hs_ne : s ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)).ne'
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  have hh_ne : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Real.sqrt_ne_zero'.mpr two_pos))
  have hph_ne : ph ≠ 0 := Complex.exp_ne_zero _
  have hexp_ratio : Complex.exp (-Complex.I * ((3 * dirichletEnergy (1 / 2) 2 * t : ℝ) : ℂ)) =
      (-Complex.I) * ph := by
    dsimp only [ph, t]
    rw [dirichletEnergy_half_one, dirichletEnergy_half_two]
    have harg : -Complex.I * ((3 * 4 * (Real.pi / 18) : ℝ) : ℂ) =
        (-(Real.pi / 2) : ℝ) * Complex.I + (-Complex.I * ((3 * 1 * (Real.pi / 18) : ℝ) : ℂ)) := by
      push_cast; ring
    have hexp_pi2 : Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) = -Complex.I := by
      rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg,
        Real.sin_pi_div_two]; simp
    rw [harg, Complex.exp_add, hexp_pi2]
  have hdg : Differentiable ℝ groundWavefun := contDiff_groundWavefun.differentiable (by norm_num)
  have hde : Differentiable ℝ excitedWavefun := contDiff_excitedWavefun.differentiable (by norm_num)
  have hpd0 : ∀ y : EuclideanSpace ℝ (Fin 3), partialDeriv 0 (boxGHZWavefunTimeWith (1 / 2) t) y =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (ph * (deriv groundWavefun (y 0) * groundWavefun (y 1) * groundWavefun (y 2)) -
          (-Complex.I * ph) *
            (deriv excitedWavefun (y 0) * excitedWavefun (y 1) * excitedWavefun (y 2))) := by
    intro y
    let c1 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) * ph
    let c2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I * ph)
    have hfun : boxGHZWavefunTimeWith (1 / 2) t = fun z ↦
        c1 * (groundWavefun (z 0) * groundWavefun (z 1) * groundWavefun (z 2)) -
          c2 * (excitedWavefun (z 0) * excitedWavefun (z 1) * excitedWavefun (z 2)) := by
      ext z; rw [boxGHZWavefunTimeWith_apply, hexp_ratio]; dsimp only [c1, c2]; ring
    rw [hfun, partialDeriv_sub 0
      ((contDiff_fin3_prod contDiff_groundWavefun c1).differentiable (by norm_num) y)
      ((contDiff_fin3_prod contDiff_excitedWavefun c2).differentiable (by norm_num) y),
      (partialDeriv_fin3_prod c1 groundWavefun groundWavefun groundWavefun hdg hdg hdg y).1,
      (partialDeriv_fin3_prod c2 excitedWavefun excitedWavefun excitedWavefun hde hde hde y).1]
    dsimp only [c1, c2]; ring
  have hx_c : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := ⟨rfl, rfl, rfl⟩
  have hx'_c : x' 0 = 0 ∧ x' 1 = Real.pi / 4 ∧ x' 2 = Real.pi / 4 := ⟨rfl, rfl, rfl⟩
  have hg_pi4 : groundWavefun (Real.pi / 4) = s * c := by
    simp only [groundWavefun_apply, s, c, Complex.ofReal_mul]
  have he_pi4 : excitedWavefun (Real.pi / 4) = s := by
    simp [excitedWavefun_apply, s, show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring,
      Real.sin_pi_div_two]
  have hψx : boxGHZWavefunTime t x ≠ 0 := by
    rw [boxGHZWavefunTime_apply, boxGHZWavefunTimeWith_apply, hx_c.1, hx_c.2.1, hx_c.2.2, hg0, he0]
    simp only [mul_zero, sub_zero]
    exact mul_ne_zero hh_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero hph_ne hs_ne) hs_ne) hs_ne)
  have hψx' : boxGHZWavefunTime t x' ≠ 0 := by
    rw [boxGHZWavefunTime_apply, boxGHZWavefunTimeWith_apply, hx'_c.1, hx'_c.2.1, hx'_c.2.2, hg0,
      he0, hg_pi4, he_pi4]
    simp only [mul_zero, zero_mul, sub_zero]
    exact mul_ne_zero hh_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero hph_ne hs_ne)
      (mul_ne_zero hs_ne hc_ne)) (mul_ne_zero hs_ne hc_ne))
  have hvx : bohmVelocity (fun _ ↦ 1 / 2) boxGHZWavefunTime t x 0 = 0 := by
    rw [bohmVelocity_apply, show boxGHZWavefunTime t = boxGHZWavefunTimeWith (1 / 2) t from rfl,
      hpd0, hx_c.1, hx_c.2.1, hx_c.2.2, hdg0, he0]
    simp
  have hvx' : bohmVelocity (fun _ ↦ 1 / 2) boxGHZWavefunTime t x' 0 = 8 := by
    rw [bohmVelocity_apply, show boxGHZWavefunTime t = boxGHZWavefunTimeWith (1 / 2) t from rfl,
      hpd0, boxGHZWavefunTimeWith_apply, hx'_c.1, hx'_c.2.1, hx'_c.2.2, hg0, he0, hdg0, hde0,
      hg_pi4, he_pi4]
    have hc_sq : c ^ 2 = (1 / 2 : ℂ) := by
      have hr : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
        rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      dsimp only [c]; rw [← Complex.ofReal_pow, hr]; norm_num
    have hquot : ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (ph * (0 * (s * c) * (s * c)) - (-Complex.I * ph) * (2 * s * s * s)) /
        (((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (ph * s * (s * c) * (s * c) -
            Complex.exp (-Complex.I * ((3 * dirichletEnergy (1 / 2) 2 * t : ℝ) : ℂ)) *
              0 * s * s)) = (4 : ℂ) * Complex.I := by
      calc _ = (Complex.I * (2 : ℂ)) / c ^ 2 := by field_simp [hh_ne, hph_ne, hs_ne, hc_ne]; ring
        _ = (Complex.I * (2 : ℂ)) / (1 / 2 : ℂ) := by rw [hc_sq]
        _ = (4 : ℂ) * Complex.I := by ring
    rw [hquot]; norm_num
  refine ⟨x, x', openBoxCube_subset_interior hx_U, openBoxCube_subset_interior hx'_U,
    openBoxCube_subset_boxCube hx_U, openBoxCube_subset_boxCube hx'_U, rfl, hψx, hψx', ?_⟩
  rw [hvx, hvx']; norm_num

/-! ### 4. Three-particle operators and multi-time quantum correlations -/

/-- Three-particle tensor product operator `A ⊗̂ B ⊗̂ C` on `ThreeBoxTensor`. -/
def threeBoxOp (A B C : BoxHilbert →L[ℂ] BoxHilbert) : ThreeBoxTensor →L[ℂ] ThreeBoxTensor :=
  HilbertTensor.mapL A (HilbertTensor.mapL B C)

/-- Definitional expansion of `threeBoxOp`. -/
theorem threeBoxOp_def (A B C : BoxHilbert →L[ℂ] BoxHilbert) :
    threeBoxOp A B C = HilbertTensor.mapL A (HilbertTensor.mapL B C) := by rfl

/-- Action of `threeBoxOp A B C` on completed pure tensors. -/
@[simp] theorem threeBoxOp_tmul (A B C : BoxHilbert →L[ℂ] BoxHilbert) (u v w : BoxHilbert) :
    threeBoxOp A B C (HilbertTensor.tmul ℂ u (HilbertTensor.tmul ℂ v w)) =
      HilbertTensor.tmul ℂ (A u) (HilbertTensor.tmul ℂ (B v) (C w)) := by
  simp [threeBoxOp_def]

/-- Functorial composition law for `threeBoxOp`. -/
theorem threeBoxOp_comp (A₁ A₂ B₁ B₂ C₁ C₂ : BoxHilbert →L[ℂ] BoxHilbert) :
    threeBoxOp (A₁ ∘L A₂) (B₁ ∘L B₂) (C₁ ∘L C₂) =
      threeBoxOp A₁ B₁ C₁ ∘L threeBoxOp A₂ B₂ C₂ := by
  rw [threeBoxOp_def, threeBoxOp_def, threeBoxOp_def, HilbertTensor.mapL_comp,
    HilbertTensor.mapL_comp]

/-- `threeBoxOp A B C` is self-adjoint when `A`, `B`, `C` are self-adjoint. -/
theorem isSelfAdjoint_threeBoxOp {A B C : BoxHilbert →L[ℂ] BoxHilbert}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hC : IsSelfAdjoint C) :
    IsSelfAdjoint (threeBoxOp A B C) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', threeBoxOp_def, HilbertTensor.adjoint_mapL,
    HilbertTensor.adjoint_mapL, ContinuousLinearMap.isSelfAdjoint_iff'.mp hA,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp hB, ContinuousLinearMap.isSelfAdjoint_iff'.mp hC]

/-- Operator-norm bound `‖threeBoxOp A B C‖ ≤ ‖A‖ * (‖B‖ * ‖C‖)`. -/
theorem norm_threeBoxOp_le (A B C : BoxHilbert →L[ℂ] BoxHilbert) :
    ‖threeBoxOp A B C‖ ≤ ‖A‖ * (‖B‖ * ‖C‖) := by
  rw [threeBoxOp_def]
  exact (HilbertTensor.norm_mapL_le _ _).trans
    (mul_le_mul_of_nonneg_left (HilbertTensor.norm_mapL_le _ _) (norm_nonneg _))

/-- Exact expectation formula for `threeBoxOp A B C` in `boxGHZState`. -/
theorem inner_boxGHZState_threeBoxOp (A B C : BoxHilbert →L[ℂ] BoxHilbert) :
    ⟪boxGHZState, threeBoxOp A B C boxGHZState⟫_ℂ = ((1 / 2 : ℝ) : ℂ) *
      (⟪groundState, A groundState⟫_ℂ * ⟪groundState, B groundState⟫_ℂ *
          ⟪groundState, C groundState⟫_ℂ -
        ⟪groundState, A excitedState⟫_ℂ * ⟪groundState, B excitedState⟫_ℂ *
          ⟪groundState, C excitedState⟫_ℂ -
        ⟪excitedState, A groundState⟫_ℂ * ⟪excitedState, B groundState⟫_ℂ *
          ⟪excitedState, C groundState⟫_ℂ +
        ⟪excitedState, A excitedState⟫_ℂ * ⟪excitedState, B excitedState⟫_ℂ *
          ⟪excitedState, C excitedState⟫_ℂ) := by
  have hα : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (by rw [one_div_mul_one_div, ← sq, Real.sq_sqrt (by norm_num)])
  rw [boxGHZState_def, map_smul, map_sub, threeBoxOp_tmul, threeBoxOp_tmul, inner_smul_left,
    inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [HilbertTensor.inner_tmul, Complex.conj_ofReal]
  rw [← mul_assoc, hα]; ring

/-- Symmetry of `boxGHZState` expectations under swapping the first two particles. -/
theorem inner_boxGHZState_threeBoxOp_swap12 (A B C : BoxHilbert →L[ℂ] BoxHilbert) :
    ⟪boxGHZState, threeBoxOp A B C boxGHZState⟫_ℂ =
      ⟪boxGHZState, threeBoxOp B A C boxGHZState⟫_ℂ := by
  rw [inner_boxGHZState_threeBoxOp, inner_boxGHZState_threeBoxOp]; ring

/-- Symmetry of `boxGHZState` expectations under swapping the last two particles. -/
theorem inner_boxGHZState_threeBoxOp_swap23 (A B C : BoxHilbert →L[ℂ] BoxHilbert) :
    ⟪boxGHZState, threeBoxOp A B C boxGHZState⟫_ℂ =
      ⟪boxGHZState, threeBoxOp A C B boxGHZState⟫_ℂ := by
  rw [inner_boxGHZState_threeBoxOp, inner_boxGHZState_threeBoxOp]; ring

/-- Exact multi-time quantum correlation for equal masses `m`:
`⟨Ψ_{GHZ} | σ_s ⊗ σ_t ⊗ σ_u | Ψ_{GHZ}⟩ = -cos((3 / (2m)) (s + t + u)) (8 / (3π))³`. -/
theorem inner_boxGHZState_sigmaAtWith_triple {m : ℝ} (hm : m ≠ 0) (s t u : ℝ) :
    ⟪boxGHZState, threeBoxOp (sigmaAtWith m s) (sigmaAtWith m t) (sigmaAtWith m u) boxGHZState⟫_ℂ =
      -((Real.cos ((3 / (2 * m)) * (s + t + u)) * (8 / (3 * Real.pi)) ^ 3 : ℝ) : ℂ) := by
  rw [inner_boxGHZState_threeBoxOp]
  simp only [inner_groundState_sigmaAtWith_groundState,
    inner_excitedState_sigmaAtWith_excitedState, inner_groundState_sigmaAtWith_excitedState hm,
    inner_excitedState_sigmaAtWith_groundState hm, mul_zero, zero_sub, add_zero]
  have hcos : Complex.exp (Complex.I * ((3 / (2 * m)) * s : ℂ)) *
        Complex.exp (Complex.I * ((3 / (2 * m)) * t : ℂ)) *
        Complex.exp (Complex.I * ((3 / (2 * m)) * u : ℂ)) +
      Complex.exp (-Complex.I * ((3 / (2 * m)) * s : ℂ)) *
        Complex.exp (-Complex.I * ((3 / (2 * m)) * t : ℂ)) *
        Complex.exp (-Complex.I * ((3 / (2 * m)) * u : ℂ)) =
      2 * (Real.cos ((3 / (2 * m)) * (s + t + u)) : ℂ) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      show Complex.I * ((3 / (2 * m)) * s : ℂ) + Complex.I * ((3 / (2 * m)) * t : ℂ) +
          Complex.I * ((3 / (2 * m)) * u : ℂ) =
        (((3 / (2 * m)) * (s + t + u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -Complex.I * ((3 / (2 * m)) * s : ℂ) + -Complex.I * ((3 / (2 * m)) * t : ℂ) +
          -Complex.I * ((3 / (2 * m)) * u : ℂ) =
        (((-(3 / (2 * m)) * (s + t + u)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, show -(3 / (2 * m)) * (s + t + u) =
        -((3 / (2 * m)) * (s + t + u)) by ring, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hrew : ∀ α b c d e f g h : ℂ,
      α * (-(b * c * (b * d) * (b * e)) - b * f * (b * g) * (b * h)) =
        -(α * (b ^ 3 * (c * d * e + f * g * h))) := fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [hrew, hcos]; push_cast; ring

/-- Mass `1/2` specialization of `inner_boxGHZState_sigmaAtWith_triple`:
`⟨Ψ_{GHZ} | σ_s ⊗ σ_t ⊗ σ_u | Ψ_{GHZ}⟩ = -cos(3 (s + t + u)) (8 / (3π))³`. -/
theorem inner_boxGHZState_sigmaAt_triple (s t u : ℝ) :
    ⟪boxGHZState, threeBoxOp (sigmaAt s) (sigmaAt t) (sigmaAt u) boxGHZState⟫_ℂ =
      -((Real.cos (3 * (s + t + u)) * (8 / (3 * Real.pi)) ^ 3 : ℝ) : ℂ) := by
  simp only [sigmaAt_def]
  rw [inner_boxGHZState_sigmaAtWith_triple (m := (1 / 2 : ℝ)) (by norm_num)]
  norm_num

/-- Initial-time triple correlation:
`⟨Ψ_{GHZ} | σ ⊗ σ ⊗ σ | Ψ_{GHZ}⟩ = -(8 / (3π))³`. -/
theorem inner_boxGHZState_sigmaOp_triple :
    ⟪boxGHZState, threeBoxOp sigmaOp sigmaOp sigmaOp boxGHZState⟫_ℂ =
      -(((8 / (3 * Real.pi)) ^ 3 : ℝ) : ℂ) := by
  simpa [sigmaAt_zero] using inner_boxGHZState_sigmaAt_triple 0 0 0

/-- All three `XYY` multi-time correlations at `t_x = 0` and
`t_y = π m / 3` (`m ≠ 0`) equal `+(8 / (3π))³`. -/
theorem inner_boxGHZState_sigmaAtWith_xyy {m : ℝ} (hm : m ≠ 0) :
    ⟪boxGHZState, threeBoxOp (sigmaAtWith m 0) (sigmaAtWith m (Real.pi * m / 3))
        (sigmaAtWith m (Real.pi * m / 3)) boxGHZState⟫_ℂ = (((8 / (3 * Real.pi)) ^ 3 : ℝ) : ℂ) ∧
    ⟪boxGHZState, threeBoxOp (sigmaAtWith m (Real.pi * m / 3)) (sigmaAtWith m 0)
        (sigmaAtWith m (Real.pi * m / 3)) boxGHZState⟫_ℂ = (((8 / (3 * Real.pi)) ^ 3 : ℝ) : ℂ) ∧
    ⟪boxGHZState, threeBoxOp (sigmaAtWith m (Real.pi * m / 3))
        (sigmaAtWith m (Real.pi * m / 3)) (sigmaAtWith m 0) boxGHZState⟫_ℂ =
      (((8 / (3 * Real.pi)) ^ 3 : ℝ) : ℂ) := by
  have h1 : ⟪boxGHZState, threeBoxOp (sigmaAtWith m 0) (sigmaAtWith m (Real.pi * m / 3))
      (sigmaAtWith m (Real.pi * m / 3)) boxGHZState⟫_ℂ =
      (((8 / (3 * Real.pi)) ^ 3 : ℝ) : ℂ) := by
    rw [inner_boxGHZState_sigmaAtWith_triple hm,
      show (3 / (2 * m)) * (0 + Real.pi * m / 3 + Real.pi * m / 3) = Real.pi by
        field_simp [hm]; ring,
      Real.cos_pi]
    push_cast; ring
  refine ⟨h1, ?_, ?_⟩
  · rwa [← inner_boxGHZState_threeBoxOp_swap12]
  · rw [← inner_boxGHZState_threeBoxOp_swap23, ← inner_boxGHZState_threeBoxOp_swap12]; exact h1

/-- Mass `1/2` specialization of `inner_boxGHZState_sigmaAtWith_xyy`.
-/
theorem inner_boxGHZState_sigmaAt_xyy :
    ⟪boxGHZState, threeBoxOp (sigmaAt 0) (sigmaAt (Real.pi / 6))
        (sigmaAt (Real.pi / 6)) boxGHZState⟫_ℂ = (((8 / (3 * Real.pi)) ^ 3 : ℝ) : ℂ) ∧
    ⟪boxGHZState, threeBoxOp (sigmaAt (Real.pi / 6)) (sigmaAt 0)
        (sigmaAt (Real.pi / 6)) boxGHZState⟫_ℂ = (((8 / (3 * Real.pi)) ^ 3 : ℝ) : ℂ) ∧
    ⟪boxGHZState, threeBoxOp (sigmaAt (Real.pi / 6)) (sigmaAt (Real.pi / 6))
        (sigmaAt 0) boxGHZState⟫_ℂ = (((8 / (3 * Real.pi)) ^ 3 : ℝ) : ℂ) := by
  have h := inner_boxGHZState_sigmaAtWith_xyy (m := (1 / 2 : ℝ)) (by norm_num)
  simpa only [sigmaAt_def, show Real.pi * (1 / 2 : ℝ) / 3 = Real.pi / 6 by ring] using h

/-- All single-particle and two-particle expectations of `sigmaAtWith` vanish in `boxGHZState`. -/
theorem inner_boxGHZState_single_and_two_body_zero (m s t : ℝ) :
    ⟪boxGHZState, threeBoxOp (sigmaAtWith m s) (.id ℂ BoxHilbert) (.id ℂ BoxHilbert)
        boxGHZState⟫_ℂ = 0 ∧
    ⟪boxGHZState, threeBoxOp (.id ℂ BoxHilbert) (sigmaAtWith m s) (.id ℂ BoxHilbert)
        boxGHZState⟫_ℂ = 0 ∧
    ⟪boxGHZState, threeBoxOp (.id ℂ BoxHilbert) (.id ℂ BoxHilbert) (sigmaAtWith m s)
        boxGHZState⟫_ℂ = 0 ∧
    ⟪boxGHZState, threeBoxOp (sigmaAtWith m s) (sigmaAtWith m t) (.id ℂ BoxHilbert)
        boxGHZState⟫_ℂ = 0 ∧
    ⟪boxGHZState, threeBoxOp (sigmaAtWith m s) (.id ℂ BoxHilbert) (sigmaAtWith m t)
        boxGHZState⟫_ℂ = 0 ∧
    ⟪boxGHZState, threeBoxOp (.id ℂ BoxHilbert) (sigmaAtWith m s) (sigmaAtWith m t)
        boxGHZState⟫_ℂ = 0 := by
  have hge : ⟪groundState, excitedState⟫_ℂ = 0 := inner_groundState_excitedState
  have heg : ⟪excitedState, groundState⟫_ℂ = 0 := by rw [← inner_conj_symm, hge, map_zero]
  have h1 : ⟪boxGHZState, threeBoxOp (sigmaAtWith m s) (.id ℂ BoxHilbert) (.id ℂ BoxHilbert)
      boxGHZState⟫_ℂ = 0 := by
    rw [inner_boxGHZState_threeBoxOp]
    simp only [inner_groundState_sigmaAtWith_groundState,
      inner_excitedState_sigmaAtWith_excitedState, ContinuousLinearMap.id_apply, hge, heg,
      mul_zero, zero_mul, sub_zero, add_zero]
  have h2 : ⟪boxGHZState, threeBoxOp (sigmaAtWith m s) (sigmaAtWith m t) (.id ℂ BoxHilbert)
      boxGHZState⟫_ℂ = 0 := by
    rw [inner_boxGHZState_threeBoxOp]
    simp only [inner_groundState_sigmaAtWith_groundState,
      inner_excitedState_sigmaAtWith_excitedState, ContinuousLinearMap.id_apply, hge, heg,
      mul_zero, zero_mul, sub_zero, add_zero]
  refine ⟨h1, ?_, ?_, h2, ?_, ?_⟩
  · rwa [← inner_boxGHZState_threeBoxOp_swap12]
  · rw [← inner_boxGHZState_threeBoxOp_swap23, ← inner_boxGHZState_threeBoxOp_swap12]; exact h1
  · rwa [← inner_boxGHZState_threeBoxOp_swap23]
  · rw [← inner_boxGHZState_threeBoxOp_swap12, ← inner_boxGHZState_threeBoxOp_swap23]; exact h2

/-! ### 5. Equal-time Bohmian agreement (Fig. 4) and Multi-time Mermin No-Go Theorem -/

/-- Exact spatial integral agreement (Fig. 4, `L474–490`): the equal-time spatial integral of
`sgn(x₀) sgn(x₁) sgn(x₂) |Ψ_{GHZ}(t, x)|²` over `boxCube` equals the quantum expectation value
`⟨Ψ_{GHZ} | σ_t ⊗ σ_t ⊗ σ_t | Ψ_{GHZ}⟩`. -/
theorem integral_boxCube_sign_bohmDensity_eq (t : ℝ) :
    ((∫ x in boxCube, (Real.sign (x 0) * Real.sign (x 1) * Real.sign (x 2)) *
        bohmDensity boxGHZWavefunTime t x : ℝ) : ℂ) =
      ⟪boxGHZState, threeBoxOp (sigmaAt t) (sigmaAt t) (sigmaAt t) boxGHZState⟫_ℂ := by
  let U : BoxHilbert →L[ℂ] BoxHilbert := (boxEvolution (-t)).toLinearIsometry.toContinuousLinearMap
  let ψ_t : ThreeBoxTensor := threeBoxOp U U U boxGHZState
  let α₁ : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((3 * t : ℝ) : ℂ))
  let α₂ : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((12 * t : ℝ) : ℂ))
  have hUg : U groundState = Complex.exp (-Complex.I * (t : ℂ)) • groundState := by
    change boxEvolution (-t) groundState = _; rw [boxEvolution_groundState]; simp [mul_neg]
  have hUe : U excitedState = Complex.exp (-Complex.I * ((4 : ℝ) * t : ℂ)) • excitedState := by
    change boxEvolution (-t) excitedState = _; rw [boxEvolution_excitedState]; simp [mul_neg]
  have hψt_eq : ψ_t =
      α₁ • HilbertTensor.tmul ℂ groundState (HilbertTensor.tmul ℂ groundState groundState) -
      α₂ • HilbertTensor.tmul ℂ excitedState (HilbertTensor.tmul ℂ excitedState excitedState) := by
    simp only [ψ_t, boxGHZState_def, map_smul, map_sub, threeBoxOp_tmul, hUg, hUe,
      HilbertTensor.tmul_smul, HilbertTensor.smul_tmul', smul_sub, smul_smul, α₁, α₂]
    have h1 : Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * (t : ℂ)) *
        Complex.exp (-Complex.I * (t : ℂ)) = Complex.exp (-Complex.I * ((3 * t : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (-Complex.I * ((4 : ℝ) * t : ℂ)) *
        Complex.exp (-Complex.I * ((4 : ℝ) * t : ℂ)) *
        Complex.exp (-Complex.I * ((4 : ℝ) * t : ℂ)) =
        Complex.exp (-Complex.I * ((12 * t : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, h2]
  have hwf : ∀ p : ℝ × (ℝ × ℝ),
      α₁ * (groundWavefun p.1 * groundWavefun p.2.1 * groundWavefun p.2.2) -
        α₂ * (excitedWavefun p.1 * excitedWavefun p.2.1 * excitedWavefun p.2.2) =
      boxGHZWavefunTime t (boxCubeEquiv.symm p) := fun p ↦ by
    obtain ⟨h0, h1, h2⟩ := boxCubeEquiv_symm_coord p
    rw [boxGHZWavefunTime_apply, boxGHZWavefunTimeWith_apply, h0, h1, h2,
      dirichletEnergy_half_one, dirichletEnergy_half_two]
    simp only [α₁, α₂, mul_one, show (3 : ℝ) * 4 * t = 12 * t by ring]; ring
  have hF_ae : ⇑(threeBoxFubini ψ_t) =ᵐ[threeBoxMeasure]
      fun p ↦ boxGHZWavefunTime t (boxCubeEquiv.symm p) := by
    rw [hψt_eq]
    filter_upwards [threeBoxFubini_sub_tmul_ae α₁ α₂ groundState_ae groundState_ae groundState_ae
      excitedState_ae excitedState_ae excitedState_ae] with p hp
    rw [hp, hwf]
  have hσg_ae : ⇑(sigmaOp groundState) =ᵐ[boxMeasure] fun x ↦ sigmaFun x * groundWavefun x := by
    filter_upwards [sigmaOp_apply_ae groundState, groundState_ae] with x h1 h2; rw [h1, h2]
  have hσe_ae : ⇑(sigmaOp excitedState) =ᵐ[boxMeasure] fun x ↦ sigmaFun x * excitedWavefun x := by
    filter_upwards [sigmaOp_apply_ae excitedState, excitedState_ae] with x h1 h2; rw [h1, h2]
  have hσF_ae : ⇑(threeBoxFubini (threeBoxOp sigmaOp sigmaOp sigmaOp ψ_t)) =ᵐ[threeBoxMeasure]
      fun p ↦ (sigmaFun p.1 * sigmaFun p.2.1 * sigmaFun p.2.2) *
        boxGHZWavefunTime t (boxCubeEquiv.symm p) := by
    rw [hψt_eq, map_sub, map_smul, map_smul, threeBoxOp_tmul, threeBoxOp_tmul]
    filter_upwards [threeBoxFubini_sub_tmul_ae α₁ α₂ hσg_ae hσg_ae hσg_ae hσe_ae hσe_ae hσe_ae]
      with p hp
    rw [hp, ← hwf p]; ring
  have hinner_L2 : ⟪ψ_t, threeBoxOp sigmaOp sigmaOp sigmaOp ψ_t⟫_ℂ =
      ((∫ p, (Real.sign p.1 * Real.sign p.2.1 * Real.sign p.2.2) *
          bohmDensity boxGHZWavefunTime t (boxCubeEquiv.symm p) ∂threeBoxMeasure : ℝ) : ℂ) := by
    rw [← threeBoxFubini.inner_map_map ψ_t _, L2.inner_def]
    have hcongr : (∫ p, ⟪(threeBoxFubini ψ_t) p,
          (threeBoxFubini (threeBoxOp sigmaOp sigmaOp sigmaOp ψ_t)) p⟫_ℂ ∂threeBoxMeasure) =
        ∫ p, (((Real.sign p.1 * Real.sign p.2.1 * Real.sign p.2.2) *
          bohmDensity boxGHZWavefunTime t (boxCubeEquiv.symm p) : ℝ) : ℂ) ∂threeBoxMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [hF_ae, hσF_ae] with p hp1 hp2
      rw [hp1, hp2, RCLike.inner_apply', bohmDensity_apply, sigmaFun_apply, sigmaFun_apply,
        sigmaFun_apply]
      have hconj : starRingEnd ℂ (boxGHZWavefunTime t (boxCubeEquiv.symm p)) *
          boxGHZWavefunTime t (boxCubeEquiv.symm p) =
          ((‖boxGHZWavefunTime t (boxCubeEquiv.symm p)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      calc starRingEnd ℂ (boxGHZWavefunTime t (boxCubeEquiv.symm p)) *
            (((Real.sign p.1 : ℝ) : ℂ) * ((Real.sign p.2.1 : ℝ) : ℂ) *
              ((Real.sign p.2.2 : ℝ) : ℂ) * boxGHZWavefunTime t (boxCubeEquiv.symm p))
          = ((Real.sign p.1 : ℝ) : ℂ) * ((Real.sign p.2.1 : ℝ) : ℂ) *
              ((Real.sign p.2.2 : ℝ) : ℂ) *
              (starRingEnd ℂ (boxGHZWavefunTime t (boxCubeEquiv.symm p)) *
                boxGHZWavefunTime t (boxCubeEquiv.symm p)) := by ring
        _ = _ := by rw [hconj]; push_cast; ring
    rw [hcongr, integral_complex_ofReal]
  have hint_cube : ∫ p, (Real.sign p.1 * Real.sign p.2.1 * Real.sign p.2.2) *
        bohmDensity boxGHZWavefunTime t (boxCubeEquiv.symm p) ∂threeBoxMeasure =
      ∫ x in boxCube, (Real.sign (x 0) * Real.sign (x 1) * Real.sign (x 2)) *
        bohmDensity boxGHZWavefunTime t x := by
    have heq := (measurePreserving_boxCubeEquiv_restrict.symm boxCubeEquiv).integral_comp'
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (Real.sign (x 0) * Real.sign (x 1) * Real.sign (x 2)) * bohmDensity boxGHZWavefunTime t x)
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)) heq
    obtain ⟨h0, h1, h2⟩ := boxCubeEquiv_symm_coord p
    rw [h0, h1, h2]
  have hU_adj : U.adjoint = (boxEvolution t).toLinearIsometry.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun φ ↦ ext_inner_right ℂ fun ψ ↦ ?_
    change ⟪U.adjoint φ, ψ⟫_ℂ = ⟪boxEvolution t φ, ψ⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪φ, boxEvolution (-t) ψ⟫_ℂ = _
    rw [← (boxEvolution t).inner_map_map φ (boxEvolution (-t) ψ),
      ← boxEvolution_symm, LinearIsometryEquiv.apply_symm_apply]
  have hcomp : ((threeBoxOp U U U).adjoint ∘L threeBoxOp sigmaOp sigmaOp sigmaOp) ∘L
        threeBoxOp U U U =
      threeBoxOp (sigmaAt (-t)) (sigmaAt (-t)) (sigmaAt (-t)) := by
    rw [ContinuousLinearMap.comp_assoc, threeBoxOp_def, HilbertTensor.adjoint_mapL,
      HilbertTensor.adjoint_mapL, hU_adj, ← threeBoxOp_def, ← threeBoxOp_def,
      ← threeBoxOp_comp, ← threeBoxOp_comp]
    congr 1 <;> ext φ <;> simp [sigmaAt_apply, U]
  have hinner_H : ⟪ψ_t, threeBoxOp sigmaOp sigmaOp sigmaOp ψ_t⟫_ℂ =
      ⟪boxGHZState, threeBoxOp (sigmaAt t) (sigmaAt t) (sigmaAt t) boxGHZState⟫_ℂ := by
    change ⟪threeBoxOp U U U boxGHZState, _⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply, hcomp, inner_boxGHZState_sigmaAt_triple,
      inner_boxGHZState_sigmaAt_triple,
      show 3 * (-t + -t + -t) = -(3 * (t + t + t)) by ring, Real.cos_neg]
  rw [← hint_cube, ← hinner_L2, hinner_H]

/-- Closed-form spatial integral over `boxCube` of `sgn(x₀) sgn(x₁) sgn(x₂) |Ψ_{GHZ}(t, x)|²`
(`Fig. 4`, `L474–490`). -/
theorem integral_boxCube_sign_bohmDensity (t : ℝ) :
    ∫ x in boxCube, (Real.sign (x 0) * Real.sign (x 1) * Real.sign (x 2)) *
        bohmDensity boxGHZWavefunTime t x =
      -Real.cos (9 * t) * (8 / (3 * Real.pi)) ^ 3 := by
  have heq := integral_boxCube_sign_bohmDensity_eq t
  rw [inner_boxGHZState_sigmaAt_triple, ← Complex.ofReal_neg] at heq
  simpa [show 3 * (t + t + t) = 9 * t by ring, neg_mul] using Complex.ofReal_inj.mp heq

end Papers.arxiv_2502_14449
end
end
