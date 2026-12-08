module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. E. Egwe, "Invariant Differential
   Operators on the Heisenberg Group", arXiv:2512.11806, https://arxiv.org/abs/2512.11806.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11806.Distributions
public import Papers.arxiv_2512_11806.Representations
public import PaperLib.Analysis.HomogeneousGroup.RocklandSpectral

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic

/-!
# Split Coordinates, Group Involution, and Integrated Schrödinger Operators

This module establishes the measure-preserving coordinate splitting `hnSplitEquiv` on
`CRHeisenberg n`, the inversion involution `flipHn` and convolution conjugation `flipHn_haarConv`,
and the integrated Schrödinger operator `integratedSchrodinger`, including its convolution
multiplicativity, infinitesimal intertwining with `transposePDO`, vertical-derivative multiplier
identity, and factorization through `invLaplacianPowOp`.

## Main declarations

- `hnSplitEquiv`, `measurePreserving_hnSplitEquiv`, `hnSplitToEuclidCLE`:
  measure-preserving splitting `CRHeisenberg n ≃ₜ EuclidRn n × EuclidRn n × ℝ`.
- `flipHn`, `starFlipHn`, `measurePreserving_inv_haarMeasure`, `flipHn_haarConv`:
  group-inversion involution, inversion-invariance of Haar measure, and convolution conjugation
  on `CRHeisenberg n`.
- `integratedSchrodinger`, `integratedSchrodinger_apply`, `adjoint_integratedSchrodinger`,
  `integratedSchrodinger_haarConv`, `integratedSchrodinger_transposePDO_apply`,
  `integratedSchrodinger_pdoT_pow`, `integratedSchrodinger_eq_comp_invLaplacianPowOp`:
  integrated Schrödinger operator $\Pi_\lambda(f) = \int f(g)\pi_\lambda(g)\,dg$,
  multiplicativity on convolution, infinitesimal intertwining, and Laplacian-power factorization.

## Source correspondence

- `Invariant_DOP_Hn.tex` §3 (`arXiv:2512.11806`, L200–L225).
-/

noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Real Topology ComplexConjugate SchwartzMap
open scoped Distributions ContDiff

public section

namespace Papers.arxiv_2512_11806

/-! ### 1. Coordinate Split, Group-Inversion Involution, and Convolution Conjugation -/

section CoordinateSplitAndFlip

private lemma continuous_horizRe_local (n : ℕ) : Continuous (horizRe (n := n)) := by
  have heq : horizRe (n := n) = (EuclideanSpace.equiv (Fin n) ℝ).symm ∘
      fun p j ↦ (p.horiz j).re := funext fun p ↦ by ext j; simp [horizRe_apply]
  rw [heq]
  exact (ContinuousLinearEquiv.continuous (EuclideanSpace.equiv (Fin n) ℝ).symm).comp
    (continuous_pi fun j ↦ Complex.continuous_re.comp
      ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp CRHeisenberg.continuous_horiz))

private lemma continuous_horizIm_local (n : ℕ) : Continuous (horizIm (n := n)) := by
  have heq : horizIm (n := n) = (EuclideanSpace.equiv (Fin n) ℝ).symm ∘
      fun p j ↦ (p.horiz j).im := funext fun p ↦ by ext j; simp [horizIm_apply]
  rw [heq]
  exact (ContinuousLinearEquiv.continuous (EuclideanSpace.equiv (Fin n) ℝ).symm).comp
    (continuous_pi fun j ↦ Complex.continuous_im.comp
      ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp CRHeisenberg.continuous_horiz))

/-- Homeomorphism `CRHeisenberg n ≃ₜ EuclidRn n × EuclidRn n × ℝ` splitting coordinates into
`(x, y, t)`. -/
def hnSplitEquiv (n : ℕ) : CRHeisenberg n ≃ₜ EuclidRn n × EuclidRn n × ℝ where
  toFun p := (horizRe p, horizIm p, p.vert)
  invFun xyz := ⟨WithLp.toLp 2 (fun j ↦ ⟨xyz.1 j, xyz.2.1 j⟩), xyz.2.2⟩
  left_inv p := by ext j <;> simp [horizRe_apply, horizIm_apply]
  right_inv xyz := by
    rcases xyz with ⟨x, y, t⟩
    ext j <;> simp [horizRe_apply, horizIm_apply]
  continuous_toFun :=
    (continuous_horizRe_local n).prodMk
      ((continuous_horizIm_local n).prodMk CRHeisenberg.continuous_vert)
  continuous_invFun := by
    have hcomp :
        (fun xyz : EuclidRn n × EuclidRn n × ℝ ↦
          (⟨WithLp.toLp 2 (fun j ↦ (⟨xyz.1 j, xyz.2.1 j⟩ : ℂ)), xyz.2.2⟩ : CRHeisenberg n)) =
          (CRHeisenberg.homeomorphProd n).symm ∘ fun xyz ↦
            (WithLp.toLp 2 (fun j ↦ Complex.equivRealProdCLM.symm (xyz.1 j, xyz.2.1 j)),
              xyz.2.2) := rfl
    rw [hcomp]
    refine (CRHeisenberg.homeomorphProd n).symm.continuous.comp ?_
    refine Continuous.prodMk ?_ continuous_snd.snd
    refine (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℂ).comp (continuous_pi fun j ↦ ?_)
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp continuous_fst |>.prodMk
        (((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp continuous_snd.fst))

private lemma hnSplitEquiv_apply_aux {n : ℕ} (p : CRHeisenberg n) :
    hnSplitEquiv n p = (horizRe p, horizIm p, p.vert) := rfl

private lemma hnSplitEquiv_symm_apply_aux {n : ℕ} (xyz : EuclidRn n × EuclidRn n × ℝ) :
    (hnSplitEquiv n).symm xyz =
      ⟨WithLp.toLp 2 (fun j ↦ ⟨xyz.1 j, xyz.2.1 j⟩), xyz.2.2⟩ := rfl

@[simp] theorem hnSplitEquiv_apply {n : ℕ} (p : CRHeisenberg n) :
    hnSplitEquiv n p = (horizRe p, horizIm p, p.vert) :=
  hnSplitEquiv_apply_aux p

@[simp] theorem hnSplitEquiv_symm_apply {n : ℕ} (xyz : EuclidRn n × EuclidRn n × ℝ) :
    (hnSplitEquiv n).symm xyz =
      ⟨WithLp.toLp 2 (fun j ↦ ⟨xyz.1 j, xyz.2.1 j⟩), xyz.2.2⟩ :=
  hnSplitEquiv_symm_apply_aux xyz

private def euclidSplitMeasEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) ≃ᵐ EuclidRn n × EuclidRn n × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin (2 * n + 1) → ℝ)).symm.trans <|
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (CRHeisenberg.coordIdxEquiv n)).symm.trans <|
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin n ⊕ Fin n) ⊕ Unit ↦ ℝ)).trans <|
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ ℝ)).prodCongr
          (MeasurableEquiv.piUnique (fun _ : Unit ↦ ℝ))).trans <|
          (MeasurableEquiv.prodAssoc).trans <|
            (MeasurableEquiv.toLp 2 (Fin n → ℝ)).prodCongr
              ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).prodCongr (MeasurableEquiv.refl ℝ))

private lemma measurePreserving_euclidSplitMeasEquiv (n : ℕ) :
    MeasurePreserving (euclidSplitMeasEquiv n)
      (volume : Measure (EuclideanSpace ℝ (Fin (2 * n + 1)))) volume := by
  refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (2 * n + 1))).trans ?_
  refine (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ)
    (CRHeisenberg.coordIdxEquiv n)).symm.trans ?_
  refine (volume_measurePreserving_sumPiEquivProdPi
    (fun _ : (Fin n ⊕ Fin n) ⊕ Unit ↦ ℝ)).trans ?_
  have h1 : MeasurePreserving
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ ℝ)).prodCongr
        (MeasurableEquiv.piUnique (fun _ : Unit ↦ ℝ)))
      volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (volume_measurePreserving_sumPiEquivProdPi
      (fun _ : Fin n ⊕ Fin n ↦ ℝ)).prod
      (volume_preserving_piUnique (fun _ : Unit ↦ ℝ))
  have h2 : MeasurePreserving
      (MeasurableEquiv.prodAssoc (α := Fin n → ℝ) (β := Fin n → ℝ) (γ := ℝ))
      volume volume := by
    rw [Measure.volume_eq_prod (α := (Fin n → ℝ) × (Fin n → ℝ)) (β := ℝ),
      Measure.volume_eq_prod (α := Fin n → ℝ) (β := Fin n → ℝ),
      Measure.volume_eq_prod (α := Fin n → ℝ) (β := (Fin n → ℝ) × ℝ),
      Measure.volume_eq_prod (α := Fin n → ℝ) (β := ℝ)]
    exact measurePreserving_prodAssoc volume volume volume
  have h3 : MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).prodCongr
        ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).prodCongr (MeasurableEquiv.refl ℝ)))
      volume volume := by
    rw [Measure.volume_eq_prod (α := Fin n → ℝ), Measure.volume_eq_prod (α := Fin n → ℝ),
      Measure.volume_eq_prod (α := EuclidRn n), Measure.volume_eq_prod (α := EuclidRn n)]
    exact (PiLp.volume_preserving_toLp (ι := Fin n)).prod
      ((PiLp.volume_preserving_toLp (ι := Fin n)).prod (MeasurePreserving.id volume))
  exact h1.trans (h2.trans h3)

private lemma euclidSplitMeasEquiv_comp_euclidCoords (n : ℕ) (p : CRHeisenberg n) :
    euclidSplitMeasEquiv n (CRHeisenberg.euclidCoords n p) = hnSplitEquiv n p := by
  rw [hnSplitEquiv_apply]
  have hx_idx : ∀ j : Fin n, xIdx j = CRHeisenberg.coordIdxEquiv n (Sum.inl (Sum.inl j)) :=
    fun _ ↦ rfl
  have hy_idx : ∀ j : Fin n, yIdx j = CRHeisenberg.coordIdxEquiv n (Sum.inl (Sum.inr j)) :=
    fun _ ↦ rfl
  have ht_idx : tIdx n = CRHeisenberg.coordIdxEquiv n (Sum.inr ()) := rfl
  have hx : (euclidSplitMeasEquiv n (CRHeisenberg.euclidCoords n p)).1 = horizRe p := by
    ext j
    change CRHeisenberg.coords n p (xIdx j) = horizRe p j
    rw [hx_idx, CRHeisenberg.coords_re, horizRe_apply]
  have hy : (euclidSplitMeasEquiv n (CRHeisenberg.euclidCoords n p)).2.1 = horizIm p := by
    ext j
    change CRHeisenberg.coords n p (yIdx j) = horizIm p j
    rw [hy_idx, CRHeisenberg.coords_im, horizIm_apply]
  have ht : (euclidSplitMeasEquiv n (CRHeisenberg.euclidCoords n p)).2.2 = p.vert := by
    change CRHeisenberg.coords n p (tIdx n) = p.vert
    rw [ht_idx, CRHeisenberg.coords_vert]
  exact Prod.ext hx (Prod.ext hy ht)

/-- `hnSplitEquiv n` pushes forward `HomogeneousGroup.haarMeasure (CRHeisenberg n)` to Lebesgue
volume on `EuclidRn n × EuclidRn n × ℝ`. -/
theorem measurePreserving_hnSplitEquiv (n : ℕ) :
    MeasurePreserving (hnSplitEquiv n) (HomogeneousGroup.haarMeasure (CRHeisenberg n)) volume := by
  have hmp_symm : MeasurePreserving (CRHeisenberg.euclidCoords n).symm
      (volume : Measure (EuclideanSpace ℝ (Fin (2 * n + 1))))
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
    ⟨(CRHeisenberg.euclidCoords n).symm.continuous.measurable,
      CRHeisenberg.map_euclidCoords_symm_volume n⟩
  have hmp_fwd : MeasurePreserving (CRHeisenberg.euclidCoords n)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) volume := by
    let e : EuclideanSpace ℝ (Fin (2 * n + 1)) ≃ᵐ CRHeisenberg n :=
      (CRHeisenberg.euclidCoords n).symm.toMeasurableEquiv
    exact MeasurePreserving.symm e hmp_symm
  have hcomp : ⇑(hnSplitEquiv n) = euclidSplitMeasEquiv n ∘ CRHeisenberg.euclidCoords n :=
    funext fun p ↦ (euclidSplitMeasEquiv_comp_euclidCoords n p).symm
  rw [hcomp]
  exact (measurePreserving_euclidSplitMeasEquiv n).comp hmp_fwd

/-- Linear equivalence relating split coordinates `(x, y, t)` to
`EuclideanSpace ℝ (Fin (2 * n + 1))`. -/
def hnSplitToEuclidCLE (n : ℕ) :
    (EuclidRn n × EuclidRn n × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) where
  toFun xyz := CRHeisenberg.euclidCoords n ((hnSplitEquiv n).symm xyz)
  invFun w := hnSplitEquiv n ((CRHeisenberg.euclidCoords n).symm w)
  left_inv xyz := by
    dsimp only
    rw [hnSplitEquiv_apply, hnSplitEquiv_symm_apply]
    refine Prod.ext (by ext j; simp [horizRe_apply])
      (Prod.ext (by ext j; simp [horizIm_apply]) (by simp))
  right_inv w := by
    change CRHeisenberg.euclidCoords n ((hnSplitEquiv n).symm
      (hnSplitEquiv n ((CRHeisenberg.euclidCoords n).symm w))) = w
    rw [hnSplitEquiv_apply, hnSplitEquiv_symm_apply]
    have hx_idx : ∀ j : Fin n, xIdx j = CRHeisenberg.coordIdxEquiv n (Sum.inl (Sum.inl j)) :=
      fun _ ↦ rfl
    have hy_idx : ∀ j : Fin n, yIdx j = CRHeisenberg.coordIdxEquiv n (Sum.inl (Sum.inr j)) :=
      fun _ ↦ rfl
    have ht_idx : tIdx n = CRHeisenberg.coordIdxEquiv n (Sum.inr ()) := rfl
    ext i
    rw [CRHeisenberg.euclidCoords_apply]
    generalize h : (CRHeisenberg.coordIdxEquiv n).symm i = idx
    have hi := (Equiv.symm_apply_eq _).mp h; subst hi
    rcases idx with (j | j) | ⟨⟩
    · change CRHeisenberg.coords n _ (xIdx j) = w (xIdx j)
      rw [hx_idx, CRHeisenberg.coords_re]
      simp [horizRe_apply, CRHeisenberg.euclidCoords_symm_apply]
    · change CRHeisenberg.coords n _ (yIdx j) = w (yIdx j)
      rw [hy_idx, CRHeisenberg.coords_im]
      simp [horizIm_apply, CRHeisenberg.euclidCoords_symm_apply]
    · change CRHeisenberg.coords n _ (tIdx n) = w (tIdx n)
      rw [ht_idx, CRHeisenberg.coords_vert]
      simp [CRHeisenberg.euclidCoords_symm_apply]
  map_add' a b := by
    ext i
    rw [CRHeisenberg.euclidCoords_apply, PiLp.add_apply, CRHeisenberg.euclidCoords_apply,
      CRHeisenberg.euclidCoords_apply, hnSplitEquiv_symm_apply, hnSplitEquiv_symm_apply,
      hnSplitEquiv_symm_apply]
    generalize h : (CRHeisenberg.coordIdxEquiv n).symm i = idx
    have hi := (Equiv.symm_apply_eq _).mp h; subst hi
    rcases idx with (j | j) | ⟨⟩
    · simp [CRHeisenberg.coords_re]
    · simp [CRHeisenberg.coords_im]
    · change CRHeisenberg.coords n _ (CRHeisenberg.coordIdxEquiv n (Sum.inr ())) =
        CRHeisenberg.coords n _ (CRHeisenberg.coordIdxEquiv n (Sum.inr ())) +
        CRHeisenberg.coords n _ (CRHeisenberg.coordIdxEquiv n (Sum.inr ()))
      simp [CRHeisenberg.coords_vert]
  map_smul' r a := by
    ext i
    rw [CRHeisenberg.euclidCoords_apply, PiLp.smul_apply, CRHeisenberg.euclidCoords_apply,
      hnSplitEquiv_symm_apply, hnSplitEquiv_symm_apply]
    generalize h : (CRHeisenberg.coordIdxEquiv n).symm i = idx
    have hi := (Equiv.symm_apply_eq _).mp h; subst hi
    rcases idx with (j | j) | ⟨⟩
    · simp [CRHeisenberg.coords_re]
    · simp [CRHeisenberg.coords_im]
    · change CRHeisenberg.coords n _ (CRHeisenberg.coordIdxEquiv n (Sum.inr ())) =
        r * CRHeisenberg.coords n _ (CRHeisenberg.coordIdxEquiv n (Sum.inr ()))
      simp [CRHeisenberg.coords_vert]
  continuous_toFun :=
    (CRHeisenberg.euclidCoords n).continuous.comp (hnSplitEquiv n).symm.continuous
  continuous_invFun :=
    (hnSplitEquiv n).continuous.comp (CRHeisenberg.euclidCoords n).symm.continuous

private lemma hnSplitToEuclidCLE_apply {n : ℕ} (xyz : EuclidRn n × EuclidRn n × ℝ) :
    hnSplitToEuclidCLE n xyz = CRHeisenberg.euclidCoords n ((hnSplitEquiv n).symm xyz) := rfl

private lemma hnSplitToEuclidCLE_symm_apply {n : ℕ}
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    (hnSplitToEuclidCLE n).symm w = hnSplitEquiv n ((CRHeisenberg.euclidCoords n).symm w) := rfl

theorem isSmoothHn_iff_hnSplit {n : ℕ} (f : CRHeisenberg n → ℂ) :
    IsSmoothHn n f ↔ ContDiff ℝ (⊤ : ℕ∞) (f ∘ (hnSplitEquiv n).symm) := by
  rw [isSmoothHn_iff]
  have h1 : f ∘ (hnSplitEquiv n).symm =
      (f ∘ (CRHeisenberg.euclidCoords n).symm) ∘ (hnSplitToEuclidCLE n) := by
    ext xyz
    simp [hnSplitToEuclidCLE_apply]
  have h2 : f ∘ (CRHeisenberg.euclidCoords n).symm =
      (f ∘ (hnSplitEquiv n).symm) ∘ (hnSplitToEuclidCLE n).symm := by
    ext w
    dsimp only [Function.comp_apply]
    rw [hnSplitToEuclidCLE_symm_apply, hnSplitEquiv_apply, hnSplitEquiv_symm_apply]
    congr 1
    rw [CRHeisenberg.euclidCoords_symm_apply]
    ext j
    · apply Complex.ext <;> simp [horizRe_apply, horizIm_apply]
    · simp
  constructor
  · intro hf
    rw [h1]
    exact hf.comp ((hnSplitToEuclidCLE n).toContinuousLinearMap.contDiff.of_le
      (by exact_mod_cast le_top))
  · intro hf
    rw [h2]
    exact hf.comp ((hnSplitToEuclidCLE n).symm.toContinuousLinearMap.contDiff.of_le
      (by exact_mod_cast le_top))

theorem integral_hnSplit {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : CRHeisenberg n → E) :
    ∫ p : CRHeisenberg n, F p ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      ∫ xyz : EuclidRn n × EuclidRn n × ℝ, F ((hnSplitEquiv n).symm xyz) := by
  have hmp := measurePreserving_hnSplitEquiv n
  let e : CRHeisenberg n ≃ᵐ EuclidRn n × EuclidRn n × ℝ := (hnSplitEquiv n).toMeasurableEquiv
  have heq : F = (fun xyz ↦ F ((hnSplitEquiv n).symm xyz)) ∘ e := by
    ext p; simp [e]
  conv_lhs => rw [heq]
  exact hmp.integral_comp' (f := e) (fun xyz ↦ F ((hnSplitEquiv n).symm xyz))

theorem integrable_hnSplit_iff {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (F : CRHeisenberg n → E) :
    Integrable F (HomogeneousGroup.haarMeasure (CRHeisenberg n)) ↔
      Integrable (fun xyz : EuclidRn n × EuclidRn n × ℝ ↦ F ((hnSplitEquiv n).symm xyz))
        volume := by
  have hmp := measurePreserving_hnSplitEquiv n
  have heq : F = (fun xyz ↦ F ((hnSplitEquiv n).symm xyz)) ∘ hnSplitEquiv n := by
    ext p; simp
  conv_lhs => rw [heq]
  exact hmp.integrable_comp_emb (hnSplitEquiv n).toMeasurableEquiv.measurableEmbedding

/-- Haar measure on `CRHeisenberg n` is inversion-invariant. -/
theorem measurePreserving_inv_haarMeasure (n : ℕ) :
    MeasurePreserving (Inv.inv : CRHeisenberg n → CRHeisenberg n)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n))
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
  Measure.measurePreserving_inv (HomogeneousGroup.haarMeasure (CRHeisenberg n))

/-- Group-inversion involution `\tilde f(g) = f(g⁻¹)` on `CRHeisenberg n`. -/
def flipHn {n : ℕ} (f : CRHeisenberg n → ℂ) (g : CRHeisenberg n) : ℂ := f g⁻¹

/-- Hilbert-space involution `f^*(g) = \overline{f(g⁻¹)}` on `CRHeisenberg n`. -/
def starFlipHn {n : ℕ} (f : CRHeisenberg n → ℂ) (g : CRHeisenberg n) : ℂ :=
  starRingEnd ℂ (f g⁻¹)

private lemma flipHn_apply_aux {n : ℕ} (f : CRHeisenberg n → ℂ) (g : CRHeisenberg n) :
    flipHn f g = f g⁻¹ := rfl

private lemma starFlipHn_apply_aux {n : ℕ} (f : CRHeisenberg n → ℂ) (g : CRHeisenberg n) :
    starFlipHn f g = starRingEnd ℂ (f g⁻¹) := rfl

@[simp] theorem flipHn_apply {n : ℕ} (f : CRHeisenberg n → ℂ) (g : CRHeisenberg n) :
    flipHn f g = f g⁻¹ :=
  flipHn_apply_aux f g

@[simp] theorem starFlipHn_apply {n : ℕ} (f : CRHeisenberg n → ℂ) (g : CRHeisenberg n) :
    starFlipHn f g = starRingEnd ℂ (f g⁻¹) :=
  starFlipHn_apply_aux f g

@[simp] theorem flipHn_flipHn {n : ℕ} (f : CRHeisenberg n → ℂ) : flipHn (flipHn f) = f := by
  ext g; simp

theorem isSmoothHn_flipHn {n : ℕ} {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    IsSmoothHn n (flipHn f) := by
  rw [isSmoothHn_iff_hnSplit] at hf ⊢
  have hcomp : flipHn f ∘ (hnSplitEquiv n).symm = (f ∘ (hnSplitEquiv n).symm) ∘ Neg.neg := by
    ext ⟨x, y, t⟩
    have hinv : ((hnSplitEquiv n).symm (x, y, t))⁻¹ = (hnSplitEquiv n).symm (-x, -y, -t) := by
      rw [hnSplitEquiv_symm_apply, hnSplitEquiv_symm_apply]
      ext j
      · apply Complex.ext <;> simp [CRHeisenberg.inv_horiz]
      · simp [CRHeisenberg.inv_vert]
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, flipHn_apply, hinv]; rfl
  rw [hcomp]
  exact hf.comp contDiff_neg

theorem isSmoothHn_starFlipHn {n : ℕ} {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    IsSmoothHn n (starFlipHn f) :=
  (isSmoothHn_flipHn hf).conj

theorem hasCompactSupport_flipHn {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf : HasCompactSupport f) : HasCompactSupport (flipHn f) := by
  refine HasCompactSupport.intro (hf.image continuous_inv) fun g hg ↦ ?_
  have hg' : g⁻¹ ∉ tsupport f := fun hmem ↦ hg ⟨g⁻¹, hmem, inv_inv g⟩
  rw [flipHn_apply]
  exact image_eq_zero_of_notMem_tsupport hg'

theorem hasCompactSupport_starFlipHn {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf : HasCompactSupport f) : HasCompactSupport (starFlipHn f) := by
  refine HasCompactSupport.intro (hasCompactSupport_flipHn hf) fun g hg ↦ ?_
  rw [starFlipHn_apply, ← flipHn_apply f g, image_eq_zero_of_notMem_tsupport hg, map_zero]

theorem integrable_flipHn {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    Integrable (flipHn f) (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  have hcomp : flipHn f = f ∘ Inv.inv := funext fun g ↦ flipHn_apply f g
  rw [hcomp]
  exact ((measurePreserving_inv_haarMeasure n).integrable_comp_emb
    (Homeomorph.inv (CRHeisenberg n)).toMeasurableEquiv.measurableEmbedding).mpr hf

theorem integrable_starFlipHn {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    Integrable (starFlipHn f) (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  have hcomp : starFlipHn f = fun g ↦ Complex.conjCLE (flipHn f g) :=
    funext fun g ↦ starFlipHn_apply f g
  rw [hcomp]
  exact Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_flipHn hf)

theorem integrable_of_isSmoothHn_hasCompactSupport {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
  hf.continuous.integrable_of_hasCompactSupport hsupp

/-- Group-inversion anti-homomorphism for Haar convolution:
`\widetilde{f * g} = \tilde g * \tilde f`. -/
theorem flipHn_haarConv {n : ℕ} (f g : CRHeisenberg n → ℂ) :
    flipHn (HomogeneousGroup.haarConv f g) =
      HomogeneousGroup.haarConv (flipHn g) (flipHn f) := by
  ext x
  rw [flipHn_apply, HomogeneousGroup.haarConv_def, HomogeneousGroup.haarConv_def]
  have hR : (∫ y : CRHeisenberg n, flipHn g y • flipHn f (y⁻¹ * x)
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
      ∫ y : CRHeisenberg n, flipHn g (x * y) • flipHn f ((x * y)⁻¹ * x)
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) :=
    (integral_mul_left_eq_self (fun z ↦ flipHn g z • flipHn f (z⁻¹ * x)) x).symm
  rw [hR]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have h1 : flipHn g (x * y) = g (y⁻¹ * x⁻¹) := by simp [flipHn_apply, mul_inv_rev]
  have h2 : flipHn f ((x * y)⁻¹ * x) = f y := by simp [flipHn_apply, mul_assoc]
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, h1, h2, mul_comm]

end CoordinateSplitAndFlip

/-! ### 2. Integrated Schrödinger Operator, Convolution, and Infinitesimal Duality -/

section IntegratedSchrodinger

/-- Integrated Schrödinger operator $\Pi_\lambda(f) = \int_{\mathbb{H}_n} f(g)\,\pi_\lambda(g)\,dg$
realized as `HomogeneousGroup.groupFourierTransform (schrodingerRep n lam) (flipHn f)`. -/
def integratedSchrodinger (n : ℕ) (lam : ℝ) (f : CRHeisenberg n → ℂ) :
    SchrodingerHilbert n →L[ℂ] SchrodingerHilbert n :=
  HomogeneousGroup.groupFourierTransform (schrodingerRep n lam) (flipHn f)

private lemma integratedSchrodinger_def_aux (n : ℕ) (lam : ℝ) (f : CRHeisenberg n → ℂ) :
    integratedSchrodinger n lam f =
      HomogeneousGroup.groupFourierTransform (schrodingerRep n lam) (flipHn f) := rfl

theorem integratedSchrodinger_apply {n : ℕ} (lam : ℝ) {f : CRHeisenberg n → ℂ}
    (hf : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (v : SchrodingerHilbert n) :
    integratedSchrodinger n lam f v =
      ∫ g : CRHeisenberg n, f g • schrodingerRep n lam g v
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  rw [integratedSchrodinger_def_aux, HomogeneousGroup.groupFourierTransform_apply
    (isStronglyContinuousUnitary_schrodingerRep n lam) (integrable_flipHn hf)]
  let e : CRHeisenberg n ≃ᵐ CRHeisenberg n :=
    (Homeomorph.inv (CRHeisenberg n)).toMeasurableEquiv
  have hcomp : (fun x : CRHeisenberg n ↦ flipHn f x • schrodingerRep n lam x⁻¹ v) =
      (fun g : CRHeisenberg n ↦ f g • schrodingerRep n lam g v) ∘ e :=
    funext fun x ↦ by simp [e, flipHn_apply]
  rw [hcomp]
  exact (measurePreserving_inv_haarMeasure n).integral_comp' (f := e)
    (fun g : CRHeisenberg n ↦ f g • schrodingerRep n lam g v)

theorem opNorm_integratedSchrodinger_le {n : ℕ} (lam : ℝ) {f : CRHeisenberg n → ℂ}
    (_hf : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    ‖integratedSchrodinger n lam f‖ ≤
      ∫ g : CRHeisenberg n, ‖f g‖ ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  rw [integratedSchrodinger_def_aux]
  refine (HomogeneousGroup.opNorm_groupFourierTransform_le _ _).trans_eq ?_
  let e : CRHeisenberg n ≃ᵐ CRHeisenberg n :=
    (Homeomorph.inv (CRHeisenberg n)).toMeasurableEquiv
  have hcomp : (fun g : CRHeisenberg n ↦ ‖flipHn f g‖) = (fun g ↦ ‖f g‖) ∘ e :=
    funext fun g ↦ by simp [e, flipHn_apply]
  rw [hcomp]
  exact (measurePreserving_inv_haarMeasure n).integral_comp' (f := e)
    (fun g : CRHeisenberg n ↦ ‖f g‖)

theorem integratedSchrodinger_add {n : ℕ} (lam : ℝ) {f g : CRHeisenberg n → ℂ}
    (hf : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hg : Integrable g (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    integratedSchrodinger n lam (fun p ↦ f p + g p) =
      integratedSchrodinger n lam f + integratedSchrodinger n lam g := by
  have hadd : (fun p ↦ flipHn f p + flipHn g p) = flipHn (fun p ↦ f p + g p) := rfl
  rw [integratedSchrodinger_def_aux, integratedSchrodinger_def_aux,
    integratedSchrodinger_def_aux, ← hadd]
  exact HomogeneousGroup.groupFourierTransform_add
    (isStronglyContinuousUnitary_schrodingerRep n lam) (integrable_flipHn hf) (integrable_flipHn hg)

theorem integratedSchrodinger_smul {n : ℕ} (lam : ℝ) (c : ℂ) {f : CRHeisenberg n → ℂ}
    (hf : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    integratedSchrodinger n lam (fun p ↦ c * f p) = c • integratedSchrodinger n lam f := by
  have hsm : (fun p ↦ c * flipHn f p) = flipHn (fun p ↦ c * f p) := rfl
  rw [integratedSchrodinger_def_aux, integratedSchrodinger_def_aux, ← hsm]
  exact HomogeneousGroup.groupFourierTransform_smul
    (isStronglyContinuousUnitary_schrodingerRep n lam) c (integrable_flipHn hf)

theorem adjoint_integratedSchrodinger {n : ℕ} (lam : ℝ) {f : CRHeisenberg n → ℂ}
    (hf : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    ContinuousLinearMap.adjoint (integratedSchrodinger n lam f) =
      integratedSchrodinger n lam (starFlipHn f) := by
  rw [integratedSchrodinger_def_aux, integratedSchrodinger_def_aux,
    HomogeneousGroup.adjoint_groupFourierTransform
      (isStronglyContinuousUnitary_schrodingerRep n lam) (integrable_flipHn hf)]
  congr 1

/-- Convolution multiplicativity: `\Pi_\lambda(f * g) = \Pi_\lambda(f) \circ \Pi_\lambda(g)`. -/
theorem integratedSchrodinger_haarConv {n : ℕ} (lam : ℝ) {f g : CRHeisenberg n → ℂ}
    (hf : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hg : Integrable g (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    integratedSchrodinger n lam (HomogeneousGroup.haarConv f g) =
      (integratedSchrodinger n lam f).comp (integratedSchrodinger n lam g) := by
  rw [integratedSchrodinger_def_aux, integratedSchrodinger_def_aux,
    integratedSchrodinger_def_aux, flipHn_haarConv]
  exact HomogeneousGroup.groupFourierTransform_haarConv
    (isStronglyContinuousUnitary_schrodingerRep n lam) (integrable_flipHn hg) (integrable_flipHn hf)

theorem hasCompactSupport_coordPull {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf : HasCompactSupport f) : HasCompactSupport (coordPull f) := by
  refine HasCompactSupport.intro (hf.image (CRHeisenberg.euclidCoords n).continuous) fun w hw ↦ ?_
  have hw' : (CRHeisenberg.euclidCoords n).symm w ∉ tsupport f := fun hmem ↦
    hw ⟨(CRHeisenberg.euclidCoords n).symm w, hmem,
      (CRHeisenberg.euclidCoords n).apply_symm_apply w⟩
  rw [coordPull_apply]
  exact image_eq_zero_of_notMem_tsupport hw'

theorem pdoExpr_eval_congr {n : ℕ} (e : PDOExpr n) {f g : CRHeisenberg n → ℂ}
    (h : ∀ p, f p = g p) : e.eval f = e.eval g := by
  have hfg : f = g := funext h
  subst hfg; rfl

private def toTopTestFun {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))), ℂ) :=
  ⟨coordPull f, hf, hasCompactSupport_coordPull hsupp, fun _ _ ↦ trivial⟩

/-- Applying a left-invariant differential operator preserves compact support on $C_c^\infty$. -/
theorem hasCompactSupport_apply_pdo {n : ℕ} (P : LeftInvariantPDO n) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    HasCompactSupport (P.apply f) := by
  induction P using Quotient.inductionOn with
  | h e =>
    change HasCompactSupport ((toPDO e).apply f)
    rw [LeftInvariantPDO.apply_toPDO e hf]
    let t := testPDOExpr ⊤ e (toTopTestFun hf hsupp)
    have htest : e.eval f ∘ (CRHeisenberg.euclidCoords n).symm = t := by
      ext w
      rw [Function.comp_apply, testPDOExpr_apply_eq_eval]
      exact congrFun (pdoExpr_eval_congr e fun p ↦ (coordPull_euclidCoords f p).symm)
        ((CRHeisenberg.euclidCoords n).symm w)
    refine HasCompactSupport.intro
      (t.hasCompactSupport.image (CRHeisenberg.euclidCoords n).symm.continuous)
      fun p hp ↦ ?_
    have hw : CRHeisenberg.euclidCoords n p ∉ tsupport t := fun hmem ↦
      hp ⟨CRHeisenberg.euclidCoords n p, hmem, (CRHeisenberg.euclidCoords n).symm_apply_apply p⟩
    have h0 := image_eq_zero_of_notMem_tsupport hw
    have hpeq : e.eval f p = t (CRHeisenberg.euclidCoords n p) := by
      have h' := congrFun htest (CRHeisenberg.euclidCoords n p)
      simpa using h'
    rw [hpeq, h0]

private lemma inner_schrodingerRep_toLp {n : ℕ} (lam : ℝ) (v : SchrodingerHilbert n)
    (p : CRHeisenberg n) (φ : 𝓢(EuclidRn n, ℂ)) :
    ⟪v, schrodingerRep n lam p (φ.toLp 2)⟫_ℂ =
      ∫ w : EuclidRn n, starRingEnd ℂ ((v : EuclidRn n → ℂ) w) *
        schrodingerRepFun n lam p (φ : EuclidRn n → ℂ) w := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  have hshift_ae := (measurePreserving_add_right (volume : Measure (EuclidRn n))
    ((2 * Real.sqrt |lam|) • horizRe p)).quasiMeasurePreserving.ae_eq_comp
    (φ.coeFn_toLp 2 (volume : Measure (EuclidRn n)))
  filter_upwards [coeFn_schrodingerRep n lam p (φ.toLp 2), hshift_ae] with w hw1 hw2
  rw [RCLike.inner_apply, hw1, schrodingerRepFun_def, schrodingerRepFun_def]
  have hw2' : (φ.toLp 2 : EuclidRn n → ℂ) (w + (2 * Real.sqrt |lam|) • horizRe p) =
      φ (w + (2 * Real.sqrt |lam|) • horizRe p) := hw2
  rw [hw2']
  ring

private lemma integrable_schrodinger_pairing_prod {n : ℕ} (lam : ℝ) {g : CRHeisenberg n → ℂ}
    (hg : IsSmoothHn n g) (hsupp : HasCompactSupport g) (φ : 𝓢(EuclidRn n, ℂ))
    (v : SchrodingerHilbert n) :
    Integrable
      (fun p : CRHeisenberg n × EuclidRn n ↦
        g p.1 * starRingEnd ℂ ((v : EuclidRn n → ℂ) p.2) *
          schrodingerRepFun n lam p.1 (φ : EuclidRn n → ℂ) p.2)
      ((HomogeneousGroup.haarMeasure (CRHeisenberg n)).prod (volume : Measure (EuclidRn n))) := by
  have hφ_cont : Continuous (fun p : CRHeisenberg n × EuclidRn n ↦
      schrodingerRepFun n lam p.1 (φ : EuclidRn n → ℂ) p.2) := by
    simp_rw [schrodingerRepFun_def]
    have hphase : Continuous (fun p : CRHeisenberg n × EuclidRn n ↦
        Complex.exp (Complex.I * ((lam * p.1.vert -
          2 * Real.sign lam * Real.sqrt |lam| * inner ℝ p.2 (horizIm p.1) -
          2 * lam * inner ℝ (horizRe p.1) (horizIm p.1) : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (((continuous_const.mul (CRHeisenberg.continuous_vert.comp continuous_fst)).sub
          (continuous_const.mul (continuous_snd.inner
            ((continuous_horizIm_local n).comp continuous_fst)))).sub
          (continuous_const.mul (((continuous_horizRe_local n).comp continuous_fst).inner
            ((continuous_horizIm_local n).comp continuous_fst))))))
    exact hphase.mul (φ.continuous.comp (continuous_snd.add
      ((continuous_const (y := 2 * Real.sqrt |lam|)).smul
        ((continuous_horizRe_local n).comp continuous_fst))))
  have hm : AEStronglyMeasurable
      (fun p : CRHeisenberg n × EuclidRn n ↦
        g p.1 * starRingEnd ℂ ((v : EuclidRn n → ℂ) p.2) *
          schrodingerRepFun n lam p.1 (φ : EuclidRn n → ℂ) p.2)
      ((HomogeneousGroup.haarMeasure (CRHeisenberg n)).prod volume) :=
    ((hg.continuous.comp continuous_fst).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable v).star.comp_snd)).mul hφ_cont.aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm]
  have hnorm_phase : ∀ (q : CRHeisenberg n) (w : EuclidRn n),
      ‖Complex.exp (Complex.I * ((lam * q.vert -
        2 * Real.sign lam * Real.sqrt |lam| * inner ℝ w (horizIm q) -
        2 * lam * inner ℝ (horizRe q) (horizIm q) : ℝ) : ℂ))‖ₑ = 1 := fun q w ↦ by
    rw [← ofReal_norm, mul_comm, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one]
  have hrow : ∀ q : CRHeisenberg n,
      ∫⁻ w : EuclidRn n,
        ‖g q * starRingEnd ℂ ((v : EuclidRn n → ℂ) w) *
          schrodingerRepFun n lam q (φ : EuclidRn n → ℂ) w‖ₑ ∂volume ≤
        ‖g q‖ₑ * (eLpNorm (v : EuclidRn n → ℂ) 2 volume *
          eLpNorm (φ : EuclidRn n → ℂ) 2 volume) := fun q ↦ by
    have hshift_eLp :
        eLpNorm (fun w : EuclidRn n ↦ (φ : EuclidRn n → ℂ) (w + (2 * Real.sqrt |lam|) • horizRe q))
          2 volume = eLpNorm (φ : EuclidRn n → ℂ) 2 volume :=
      eLpNorm_comp_measurePreserving φ.continuous.aestronglyMeasurable
        (measurePreserving_add_right volume ((2 * Real.sqrt |lam|) • horizRe q))
    calc ∫⁻ w : EuclidRn n,
          ‖g q * starRingEnd ℂ ((v : EuclidRn n → ℂ) w) *
            schrodingerRepFun n lam q (φ : EuclidRn n → ℂ) w‖ₑ ∂volume
        = ‖g q‖ₑ * ∫⁻ w : EuclidRn n,
            ‖(v : EuclidRn n → ℂ) w‖ₑ *
              ‖(φ : EuclidRn n → ℂ) (w + (2 * Real.sqrt |lam|) • horizRe q)‖ₑ ∂volume := by
          rw [← lintegral_const_mul' ‖g q‖ₑ _ eNorm_ne_top]
          refine lintegral_congr fun w ↦ ?_
          rw [schrodingerRepFun_def, eNorm_mul, eNorm_mul, eNorm_mul, RCLike.eNorm_conj,
            hnorm_phase q w, one_mul, mul_assoc]
      _ ≤ ‖g q‖ₑ * (eLpNorm (v : EuclidRn n → ℂ) 2 volume *
            eLpNorm (fun w ↦ (φ : EuclidRn n → ℂ) (w + (2 * Real.sqrt |lam|) • horizRe q))
              2 volume) := by
          gcongr
          have hs := eLpNorm_smul_le_mul_eLpNorm_of_pos
            (μ := (volume : Measure (EuclidRn n))) (p := 2) (q := 2)
            (φ := fun w ↦ ‖(v : EuclidRn n → ℂ) w‖)
            (f := fun w ↦ (φ : EuclidRn n → ℂ) (w + (2 * Real.sqrt |lam|) • horizRe q))
            zero_lt_one
          have h1 : (∫⁻ w : EuclidRn n, ‖(v : EuclidRn n → ℂ) w‖ₑ *
                ‖(φ : EuclidRn n → ℂ) (w + (2 * Real.sqrt |lam|) • horizRe q)‖ₑ ∂volume) ≤
              eLpNorm (fun w ↦ ‖(v : EuclidRn n → ℂ) w‖ •
                (φ : EuclidRn n → ℂ) (w + (2 * Real.sqrt |lam|) • horizRe q)) 1 volume := by
            refine (lintegral_mono fun w ↦ ?_).trans lintegral_eNorm_le_eLpNorm_one
            rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _), ofReal_norm]
          refine h1.trans (hs.trans_eq ?_)
          congr 1
          exact eLpNorm_congr_eNorm_ae
            (Lp.aestronglyMeasurable v).norm (Lp.aestronglyMeasurable v)
            (.of_forall fun _ ↦ eNorm_norm _)
      _ = ‖g q‖ₑ * (eLpNorm (v : EuclidRn n → ℂ) 2 volume *
            eLpNorm (φ : EuclidRn n → ℂ) 2 volume) := by rw [hshift_eLp]
  have hg_int := integrable_of_isSmoothHn_hasCompactSupport hg hsupp
  have hφ_mem : MemLp (φ : EuclidRn n → ℂ) 2 volume := φ.memLp 2 volume
  calc ∫⁻ q : CRHeisenberg n, ∫⁻ w : EuclidRn n,
        ‖g q * starRingEnd ℂ ((v : EuclidRn n → ℂ) w) *
          schrodingerRepFun n lam q (φ : EuclidRn n → ℂ) w‖ₑ ∂volume
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)
      ≤ ∫⁻ q : CRHeisenberg n,
          ‖g q‖ₑ * (eLpNorm (v : EuclidRn n → ℂ) 2 volume *
            eLpNorm (φ : EuclidRn n → ℂ) 2 volume)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := lintegral_mono hrow
    _ = (∫⁻ q : CRHeisenberg n, ‖g q‖ₑ ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) *
          (eLpNorm (v : EuclidRn n → ℂ) 2 volume * eLpNorm (φ : EuclidRn n → ℂ) 2 volume) :=
        lintegral_mul_const' _ _ (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top v) hφ_mem.eLpNorm_ne_top)
    _ < (⊤ : ℝ≥0∞) := ENNReal.mul_lt_top hg_int.2
        (ENNReal.mul_lt_top (Lp.eLpNorm_lt_top v) hφ_mem.eLpNorm_lt_top)

theorem inner_integratedSchrodinger_toLp {n : ℕ} (lam : ℝ) {g : CRHeisenberg n → ℂ}
    (hg : IsSmoothHn n g) (hsupp : HasCompactSupport g) (φ : 𝓢(EuclidRn n, ℂ))
    (v : SchrodingerHilbert n) :
    ⟪v, integratedSchrodinger n lam g (φ.toLp 2)⟫_ℂ =
      ∫ w : EuclidRn n, starRingEnd ℂ ((v : EuclidRn n → ℂ) w) *
        ∫ p : CRHeisenberg n, g p * schrodingerRepFun n lam p (φ : EuclidRn n → ℂ) w
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  have hg_int := integrable_of_isSmoothHn_hasCompactSupport hg hsupp
  have hint_fn : Integrable (fun p : CRHeisenberg n ↦
      g p • schrodingerRep n lam p (φ.toLp 2))
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
    have hcont : Continuous (fun p : CRHeisenberg n ↦
        g p • schrodingerRep n lam p (φ.toLp 2)) :=
      hg.continuous.smul ((isStronglyContinuousUnitary_schrodingerRep n lam).continuous_apply _)
    exact hcont.integrable_of_hasCompactSupport hsupp.smul_right
  rw [integratedSchrodinger_apply lam hg_int]
  change (innerSL ℂ v) (∫ p : CRHeisenberg n, g p • schrodingerRep n lam p (φ.toLp 2)
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) = _
  rw [← ContinuousLinearMap.integral_comp_comm (innerSL ℂ v) hint_fn]
  have h1 : (∫ p : CRHeisenberg n, innerSL ℂ v (g p • schrodingerRep n lam p (φ.toLp 2))
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
      ∫ p : CRHeisenberg n, ∫ w : EuclidRn n,
        g p * starRingEnd ℂ ((v : EuclidRn n → ℂ) w) *
          schrodingerRepFun n lam p (φ : EuclidRn n → ℂ) w ∂volume
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp only [innerSL_apply_apply, inner_smul_right, inner_schrodingerRep_toLp,
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by ring)
  rw [h1, integral_integral_swap (integrable_schrodinger_pairing_prod lam hg hsupp φ v)]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun p ↦ by ring)

/-- Infinitesimal intertwining for `integratedSchrodinger`:
`\Pi_\lambda(P^\tau f)\varphi = \Pi_\lambda(f)(\pi_\lambda(P)\varphi)` for all
`f \in C_c^\infty(\mathbb{H}_n)` and `\varphi \in \mathcal{S}(\mathbb{R}^n)`. -/
theorem integratedSchrodinger_transposePDO_apply {n : ℕ} (lam : ℝ)
    (P : LeftInvariantPDO n) {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f)
    (hsupp : HasCompactSupport f) (φ : 𝓢(EuclidRn n, ℂ)) :
    integratedSchrodinger n lam ((transposePDO P).apply f) (φ.toLp 2) =
      integratedSchrodinger n lam f ((schrodingerSchwartzOp n lam P φ).toLp 2) := by
  induction P using Quotient.inductionOn with
  | h e =>
    change integratedSchrodinger n lam ((transposePDO (toPDO e)).apply f) (φ.toLp 2) =
      integratedSchrodinger n lam f ((schrodingerSchwartzOp n lam (toPDO e) φ).toLp 2)
    refine ext_inner_left ℂ fun v ↦ ?_
    have hPf_sm : IsSmoothHn n ((transposePDO (toPDO e)).apply f) :=
      LeftInvariantPDO.isSmoothHn_apply _ hf
    have hPf_supp : HasCompactSupport ((transposePDO (toPDO e)).apply f) :=
      hasCompactSupport_apply_pdo _ hf hsupp
    rw [inner_integratedSchrodinger_toLp lam hPf_sm hPf_supp φ v,
      inner_integratedSchrodinger_toLp lam hf hsupp (schrodingerSchwartzOp n lam (toPDO e) φ) v]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    congr 1
    rw [transposePDO_toPDO, LeftInvariantPDO.apply_toPDO e.transpose hf,
      schrodingerSchwartzOp_toPDO]
    let e_m : EuclideanSpace ℝ (Fin (2 * n + 1)) ≃ᵐ CRHeisenberg n :=
      (CRHeisenberg.euclidCoords n).symm.toMeasurableEquiv
    have hmp : MeasurePreserving e_m
        (volume : Measure (EuclideanSpace ℝ (Fin (2 * n + 1))))
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
      ⟨(CRHeisenberg.euclidCoords n).symm.continuous.measurable,
        CRHeisenberg.map_euclidCoords_symm_volume n⟩
    have he_m : ∀ z, e_m z = (CRHeisenberg.euclidCoords n).symm z := fun _ ↦ rfl
    have hL : (∫ p : CRHeisenberg n,
          e.transpose.eval f p * schrodingerRepFun n lam p (φ : EuclidRn n → ℂ) w
            ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
        ∫ z : EuclideanSpace ℝ (Fin (2 * n + 1)),
          testPDOExpr ⊤ e.transpose (toTopTestFun hf hsupp) z *
            coordPull (fun q ↦ schrodingerRepFun n lam q (φ : EuclidRn n → ℂ) w) z := by
      rw [← hmp.integral_comp' (fun p ↦ e.transpose.eval f p *
        schrodingerRepFun n lam p (φ : EuclidRn n → ℂ) w)]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [he_m, testPDOExpr_apply_eq_eval]
      have hev := congrFun (pdoExpr_eval_congr e.transpose fun p ↦
        (coordPull_euclidCoords f p).symm) ((CRHeisenberg.euclidCoords n).symm z)
      rw [hev]
      rfl
    have hR : (∫ p : CRHeisenberg n,
          f p * schrodingerRepFun n lam p (schrodingerExprOp n lam e φ : EuclidRn n → ℂ) w
            ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
        ∫ z : EuclideanSpace ℝ (Fin (2 * n + 1)),
          (toTopTestFun hf hsupp) z *
            coordPull (e.transpose.transpose.eval
              (fun q ↦ schrodingerRepFun n lam q (φ : EuclidRn n → ℂ) w)) z := by
      rw [← hmp.integral_comp' (fun p ↦ f p *
        schrodingerRepFun n lam p (schrodingerExprOp n lam e φ : EuclidRn n → ℂ) w)]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only [Function.comp_apply, toTopTestFun, coordPull_apply]
      rw [he_m]
      have htt := congrFun (PDOExpr.transpose_transpose e (isSmoothHn_schrodingerRepFun n lam φ w))
        ((CRHeisenberg.euclidCoords n).symm z)
      rw [htt, eval_schrodingerRepFun]
      rfl
    rw [hL, hR, ← integral_mul_eval_transpose e.transpose (toTopTestFun hf hsupp)
      (isSmoothHn_schrodingerRepFun n lam φ w)]

/-- Vertical-derivative multiplier identity:
`\Pi_\lambda((-T)^k f) = (i\lambda)^k \Pi_\lambda(f)` for all `k : ℕ`. -/
theorem integratedSchrodinger_pdoT_pow {n : ℕ} (lam : ℝ) (k : ℕ) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    integratedSchrodinger n lam (((-pdoT n) ^ k).apply f) =
      ((Complex.I * lam : ℂ) ^ k) • integratedSchrodinger n lam f := by
  induction k generalizing f with
  | zero =>
    rw [pow_zero, pow_zero, one_smul]
    congr 1
    exact LeftInvariantPDO.apply_one hf
  | succ k ih =>
    rw [pow_succ', pow_succ', LeftInvariantPDO.apply_mul _ _ hf]
    have hfk_sm : IsSmoothHn n (((-pdoT n) ^ k).apply f) :=
      LeftInvariantPDO.isSmoothHn_apply _ hf
    have hfk_supp : HasCompactSupport (((-pdoT n) ^ k).apply f) :=
      hasCompactSupport_apply_pdo _ hf hsupp
    have h1 : integratedSchrodinger n lam ((-pdoT n).apply (((-pdoT n) ^ k).apply f)) =
        (Complex.I * lam : ℂ) • integratedSchrodinger n lam (((-pdoT n) ^ k).apply f) := by
      refine HilbertBasis.ext_inner_apply (hermitePiBasis n) (hermitePiBasis n) fun a b ↦ ?_
      have htr : -pdoT n = transposePDO (pdoT n) := (transposePDO_pdoT n).symm
      rw [hermitePiBasis_eq_toLp n b]
      nth_rw 1 [htr]
      rw [integratedSchrodinger_transposePDO_apply lam (pdoT n) hfk_sm hfk_supp,
        schrodingerSchwartzOp_pdoT, smul_apply, ContinuousLinearMap.id_apply]
      have hto : ((Complex.I * (lam : ℂ)) • hermitePiSchwartz n b).toLp 2
          (volume : Measure (EuclidRn n)) =
          (Complex.I * (lam : ℂ)) • (hermitePiSchwartz n b).toLp 2 volume := by
        simpa only [SchwartzMap.toLpCLM_apply] using
          map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclidRn n)))
            (Complex.I * (lam : ℂ)) (hermitePiSchwartz n b)
      rw [hto, map_smul, smul_apply]
    rw [h1, ih hf hsupp, smul_smul]

private theorem transposePDO_neg_heisenbergLaplacian (n : ℕ) :
    transposePDO (-heisenbergLaplacian n) = -heisenbergLaplacian n := by
  rw [transposePDO_neg, heisenbergLaplacian_def]
  congr 1
  have hsum : ∀ s : Finset (Fin n),
      transposePDO (∑ j ∈ s, (pdoX j ^ 2 + pdoY j ^ 2)) =
        ∑ j ∈ s, (pdoX j ^ 2 + pdoY j ^ 2) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert (f := fun j ↦ pdoX j ^ 2 + pdoY j ^ 2) ha,
        transposePDO_add, ih, transposePDO_add, sq, sq, transposePDO_mul, transposePDO_mul,
        transposePDO_pdoX, transposePDO_pdoY, neg_mul_neg, neg_mul_neg]
  exact hsum Finset.univ

private theorem transposePDO_pow {n : ℕ} {P : LeftInvariantPDO n}
    (hP : transposePDO P = P) (k : ℕ) : transposePDO (P ^ k) = P ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [pow_succ, transposePDO_mul, hP, ih, ← pow_succ']

private lemma isHomogeneous_neg_laplacian_pow (n k : ℕ) :
    IsHomogeneous ((-heisenbergLaplacian n) ^ k) (2 * k) := by
  have hL2 : IsHomogeneous (-heisenbergLaplacian n) 2 := (isHomogeneous_heisenbergLaplacian n).neg
  induction k with
  | zero =>
    rw [pow_zero, mul_zero]
    intro r _ g hg; ext p
    rw [LeftInvariantPDO.apply_one (hg.comp_dilation r), LeftInvariantPDO.apply_one hg,
      pow_zero, one_mul]
  | succ k ih =>
    rw [pow_succ', Nat.mul_succ, add_comm (2 * k) 2]
    exact hL2.mul ih

private lemma schrodingerSchwartzOp_pow_lap_hermite (n : ℕ) {s : ℝ}
    (hs : s ∈ ({1, -1} : Set ℝ)) (m : ℕ) (j : Fin n → ℕ) :
    schrodingerSchwartzOp n s ((-heisenbergLaplacian n) ^ m) (hermitePiSchwartz n j) =
      (((8 * (∑ k : Fin n, j k) + 4 * n : ℕ) : ℂ) ^ m) • hermitePiSchwartz n j := by
  rw [map_pow]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul,
      schrodingerSchwartzOp_neg_heisenbergLaplacian_hermite n hs j, smul_smul, ← pow_succ]

/-- Factorization of `\Pi_\lambda(f)` through `invLaplacianPowOp` when `n ≥ 1` and `n < N'`. -/
theorem integratedSchrodinger_eq_comp_invLaplacianPowOp (n : ℕ) [NeZero n] {lam : ℝ}
    (hlam : lam ≠ 0) {N' : ℕ} (hn : n < N') {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f)
    (hsupp : HasCompactSupport f) :
    integratedSchrodinger n lam f =
      (integratedSchrodinger n lam (((-heisenbergLaplacian n) ^ N').apply f)).comp
        ((((|lam| ^ N' : ℝ)⁻¹ : ℝ) : ℂ) • invLaplacianPowOp n (Real.sign lam) N') := by
  refine HilbertBasis.ext_inner_apply (hermitePiBasis n) (hermitePiBasis n) fun i j ↦ ?_
  congr 1
  set Q : LeftInvariantPDO n := (-heisenbergLaplacian n) ^ N'
  have hQ_tr : Q = transposePDO Q :=
    (transposePDO_pow (transposePDO_neg_heisenbergLaplacian n) N').symm
  have hQ_hom : IsHomogeneous Q (2 * N') := isHomogeneous_neg_laplacian_pow n N'
  have hhs : Real.sign lam ∈ ({1, -1} : Set ℝ) := by
    rcases lt_or_gt_of_ne hlam with h | h
    · rw [Real.sign_of_neg h]; simp
    · rw [Real.sign_of_pos h]; simp
  have hscale := schrodingerSchwartzOp_of_isHomogeneous n hlam hQ_hom
  have hsq_pow : ((Real.sqrt |lam| : ℝ) : ℂ) ^ (2 * N') = ((|lam| ^ N' : ℝ) : ℂ) := by
    rw [pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg lam), Complex.ofReal_pow]
  rw [hsq_pow] at hscale
  have heig : schrodingerSchwartzOp n (Real.sign lam) Q (hermitePiSchwartz n j) =
      (((8 * (∑ k : Fin n, j k) + 4 * n : ℕ) : ℂ) ^ N') • hermitePiSchwartz n j :=
    schrodingerSchwartzOp_pow_lap_hermite n hhs N' j
  have hQ_app :
      integratedSchrodinger n lam (Q.apply f) (hermitePiBasis n j) =
        (((|lam| ^ N' : ℝ) * (((8 * (∑ k : Fin n, j k) + 4 * n : ℕ) : ℝ) ^ N')) : ℂ) •
          integratedSchrodinger n lam f (hermitePiBasis n j) := by
    rw [hermitePiBasis_eq_toLp n j, hQ_tr,
      integratedSchrodinger_transposePDO_apply lam Q hf hsupp,
      hscale, smul_apply, heig, smul_smul]
    have hto :
        ((((|lam| ^ N' : ℝ) : ℂ) *
          ((8 * (∑ k : Fin n, j k) + 4 * n : ℕ) : ℂ) ^ N') • hermitePiSchwartz n j).toLp 2
            (volume : Measure (EuclidRn n)) =
          (((|lam| ^ N' : ℝ) *
            (((8 * (∑ k : Fin n, j k) + 4 * n : ℕ) : ℝ) ^ N')) : ℂ) •
            (hermitePiSchwartz n j).toLp 2 volume := by
      have hm := map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclidRn n)))
        ((((|lam| ^ N' : ℝ) * (((8 * (∑ k : Fin n, j k) + 4 * n : ℕ) : ℝ) ^ N')) : ℝ) : ℂ)
        (hermitePiSchwartz n j)
      simpa only [SchwartzMap.toLpCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_natCast] using hm
    push_cast at hto ⊢
    rw [hto, map_smul]
  rw [ContinuousLinearMap.comp_apply, smul_apply, invLaplacianPowOp_hermitePiBasis n _ hn j,
    map_smul, map_smul, hQ_app, smul_smul, smul_smul]
  have h1c : (((|lam| : ℝ) : ℂ) ^ N') ≠ 0 :=
    pow_ne_zero N' (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hlam))
  have h2c : (((8 * ∑ k : Fin n, (j k : ℂ) + 4 * (n : ℂ)) ^ N') : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < ((8 * (∑ k : Fin n, j k) + 4 * n : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by have := NeZero.pos n; omega)
    have hcast : ((8 * ∑ k : Fin n, (j k : ℂ) + 4 * (n : ℂ)) : ℂ) =
        (((8 * (∑ k : Fin n, j k) + 4 * n : ℕ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast]
    exact pow_ne_zero N' (Complex.ofReal_ne_zero.mpr hpos.ne')
  have hprod :
      (((((|lam| ^ N' : ℝ)⁻¹ : ℝ) : ℂ) *
        ((((((8 * (∑ k : Fin n, j k) + 4 * n : ℕ) : ℝ) ^ N')⁻¹ : ℝ) : ℂ))) *
        (((|lam| ^ N' : ℝ) * (((8 * (∑ k : Fin n, j k) + 4 * n : ℕ) : ℝ) ^ N')) : ℂ)) = 1 := by
    push_cast
    field_simp [h1c, h2c]
  rw [hprod, one_smul]

end IntegratedSchrodinger

end Papers.arxiv_2512_11806

end
