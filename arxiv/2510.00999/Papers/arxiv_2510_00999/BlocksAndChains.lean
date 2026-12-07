module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel Fadel, Henrique N. Sá Earp, Tomás S. R. Silva, "The exterior derivative and the mean value
equality in \mathbb{R}^n", arXiv:2510.00999v3 (dated 2026-03-24), https://arxiv.org/abs/2510.00999.
Original paper copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.BoxIntegral.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.LinearAlgebra.Multilinear.Basis

/-!
# Singular $k$-Blocks, Chains, and Pullbacks on Euclidean Boxes

This module formalizes rectangular boxes in Euclidean space, face insertion maps, class $C^l$
regularity on arbitrary subsets with compactly supported global $C^1$ extension, differential form
pullbacks, $C^1$ singular blocks and chains, and the identity $\partial^2 = 0$.

## Main declarations

- `boxIccEuc`, `boxIooEuc`, `boxVolume`, `boxMaxSide`, `boxMinSide`, `faceInsertionMap`,
  `faceInsertionDeriv`: Euclidean box liftings, volume, side extrema, and face insertion maps.
- `IsClassCOn`, `exists_contDiff_hasCompactSupport_eqOn_of_isClassCOn_one`: $C^l$ regularity on
  arbitrary subsets and compactly supported global $C^1$ extension.
- `formPullback`, `formPullbackWithin`, `eucTopFormCoeff`, `continuousAt_iff_basisFun`: pullbacks
  and top-degree Euclidean coordinate coefficients.
- `SingularBlock`, `SingularChain`, `blockBoundary`, `chainBoundary`,
  `chainBoundary_chainBoundary`: $C^1$ singular blocks, chains, and $\partial^2 = 0$.

## Source correspondence

Corresponds to `sections/repercussions-of-trisection-lemma.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Finset
open scoped NNReal ENNReal Topology BoxIntegral

namespace Papers.arxiv_2510_00999

/-! ### Euclidean Box Lifting and Geometry -/

section BoxGeometry

/-- Closed rectangular box in `EuclideanSpace ℝ (Fin k)` lifted from `BoxIntegral.Box (Fin k)`. -/
def boxIccEuc {k : ℕ} (B : BoxIntegral.Box (Fin k)) : Set (EuclideanSpace ℝ (Fin k)) :=
  WithLp.ofLp ⁻¹' BoxIntegral.Box.Icc B

/-- Open interior box in `EuclideanSpace ℝ (Fin k)` lifted from `BoxIntegral.Box (Fin k)`. -/
def boxIooEuc {k : ℕ} (B : BoxIntegral.Box (Fin k)) : Set (EuclideanSpace ℝ (Fin k)) :=
  WithLp.ofLp ⁻¹' BoxIntegral.Box.Ioo B

/-- Unfolding formula for `boxIccEuc`. -/
theorem boxIccEuc_def {k : ℕ} (B : BoxIntegral.Box (Fin k)) :
    boxIccEuc B = WithLp.ofLp ⁻¹' BoxIntegral.Box.Icc B := by rfl

/-- Unfolding formula for `boxIooEuc`. -/
theorem boxIooEuc_def {k : ℕ} (B : BoxIntegral.Box (Fin k)) :
    boxIooEuc B = WithLp.ofLp ⁻¹' BoxIntegral.Box.Ioo B := by rfl

@[simp, grind =] theorem mem_boxIccEuc {k : ℕ} {B : BoxIntegral.Box (Fin k)}
    {x : EuclideanSpace ℝ (Fin k)} : x ∈ boxIccEuc B ↔ ∀ i, B.lower i ≤ x i ∧ x i ≤ B.upper i := by
  simp [boxIccEuc, BoxIntegral.Box.Icc_def, Pi.le_def, forall_and]

@[simp, grind =] theorem mem_boxIooEuc {k : ℕ} {B : BoxIntegral.Box (Fin k)}
    {x : EuclideanSpace ℝ (Fin k)} : x ∈ boxIooEuc B ↔ ∀ i, B.lower i < x i ∧ x i < B.upper i := by
  change (WithLp.ofLp x ∈ Set.pi univ fun i ↦ Ioo (B.lower i) (B.upper i)) ↔ _; simp

/-- `WithLp.toLp 2 x ∈ boxIccEuc B` iff `x ∈ Box.Icc B`. -/
theorem toLp_mem_boxIccEuc_iff {k : ℕ} {B : BoxIntegral.Box (Fin k)} {x : Fin k → ℝ} :
    WithLp.toLp 2 x ∈ boxIccEuc B ↔ x ∈ BoxIntegral.Box.Icc B := by
  rw [boxIccEuc_def]; rfl

/-- `WithLp.toLp 2 x ∈ boxIooEuc B` iff `x ∈ Box.Ioo B`. -/
theorem toLp_mem_boxIooEuc_iff {k : ℕ} {B : BoxIntegral.Box (Fin k)} {x : Fin k → ℝ} :
    WithLp.toLp 2 x ∈ boxIooEuc B ↔ x ∈ BoxIntegral.Box.Ioo B := by
  rw [boxIooEuc_def]; rfl

/-- `boxIooEuc B` is contained in `boxIccEuc B`. -/
theorem boxIooEuc_subset_boxIccEuc {k : ℕ} (B : BoxIntegral.Box (Fin k)) :
    boxIooEuc B ⊆ boxIccEuc B := fun _ hx ↦ B.Ioo_subset_Icc hx

/-- `boxIccEuc B` is compact. -/
theorem isCompact_boxIccEuc {k : ℕ} (B : BoxIntegral.Box (Fin k)) : IsCompact (boxIccEuc B) :=
  (EuclideanSpace.equiv (Fin k) ℝ).toHomeomorph.isCompact_preimage.mpr B.isCompact_Icc

/-- `boxIccEuc B` is closed. -/
theorem isClosed_boxIccEuc {k : ℕ} (B : BoxIntegral.Box (Fin k)) : IsClosed (boxIccEuc B) :=
  (isCompact_boxIccEuc B).isClosed

/-- `boxIooEuc B` is open. -/
theorem isOpen_boxIooEuc {k : ℕ} (B : BoxIntegral.Box (Fin k)) : IsOpen (boxIooEuc B) :=
  (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (EuclideanSpace.equiv (Fin k) ℝ).continuous

/-- `boxIccEuc B` is convex. -/
theorem convex_boxIccEuc {k : ℕ} (B : BoxIntegral.Box (Fin k)) : Convex ℝ (boxIccEuc B) :=
  (convex_Icc B.lower B.upper).linear_preimage (EuclideanSpace.equiv (Fin k) ℝ).toLinearMap

/-- Every `boxIccEuc B` is nonempty. -/
theorem nonempty_boxIccEuc {k : ℕ} (B : BoxIntegral.Box (Fin k)) : (boxIccEuc B).Nonempty :=
  ⟨WithLp.toLp 2 B.upper, mem_boxIccEuc.mpr fun i ↦ ⟨(B.lower_lt_upper i).le, le_rfl⟩⟩

/-- Every `boxIooEuc B` is nonempty. -/
theorem nonempty_boxIooEuc {k : ℕ} (B : BoxIntegral.Box (Fin k)) : (boxIooEuc B).Nonempty :=
  ⟨WithLp.toLp 2 fun i ↦ (B.lower i + B.upper i) / 2,
    mem_boxIooEuc.mpr fun i ↦ ⟨by linarith [B.lower_lt_upper i], by linarith [B.lower_lt_upper i]⟩⟩

/-- Every `boxIccEuc B` has unique derivatives. -/
theorem uniqueDiffOn_boxIccEuc {k : ℕ} (B : BoxIntegral.Box (Fin k)) :
    UniqueDiffOn ℝ (boxIccEuc B) := uniqueDiffOn_convex (convex_boxIccEuc B)
  ((nonempty_boxIooEuc B).mono (interior_maximal (boxIooEuc_subset_boxIccEuc B)
    (isOpen_boxIooEuc B)))

/-- Inclusion of lifted closed boxes is equivalent to the box partial order. -/
theorem boxIccEuc_le_iff {k : ℕ} {B₁ B₂ : BoxIntegral.Box (Fin k)} :
    boxIccEuc B₁ ⊆ boxIccEuc B₂ ↔ B₁ ≤ B₂ :=
  ⟨fun h ↦ BoxIntegral.Box.le_iff_Icc.mpr fun y hy ↦ h (a := WithLp.toLp 2 y) hy,
    fun h _ hx ↦ BoxIntegral.Box.le_iff_Icc.mp h hx⟩

/-- The Euclidean volume of a box `B : BoxIntegral.Box (Fin k)`. -/
def boxVolume {k : ℕ} (B : BoxIntegral.Box (Fin k)) : ℝ := ∏ i : Fin k, (B.upper i - B.lower i)

/-- Unfolding formula for `boxVolume`. -/
theorem boxVolume_def {k : ℕ} (B : BoxIntegral.Box (Fin k)) :
    boxVolume B = ∏ i : Fin k, (B.upper i - B.lower i) := by rfl

/-- Every box has strictly positive volume. -/
theorem boxVolume_pos {k : ℕ} (B : BoxIntegral.Box (Fin k)) : 0 < boxVolume B :=
  Finset.prod_pos fun i _ ↦ sub_pos.mpr (B.lower_lt_upper i)

/-- The box volume equals the real Lebesgue measure of `boxIccEuc B`. -/
theorem boxVolume_eq_volume_real {k : ℕ} (B : BoxIntegral.Box (Fin k)) :
    boxVolume B = (volume : Measure (EuclideanSpace ℝ (Fin k))).real (boxIccEuc B) := by
  rw [boxVolume_def, ← B.volume_apply', measureReal_def, boxIccEuc_def,
    (PiLp.volume_preserving_ofLp (Fin k)).measure_preimage B.measurableSet_Icc.nullMeasurableSet,
    ← measure_congr B.coe_ae_eq_Icc]

/-- Multiplying the face volume by the omitted side length gives the box volume. -/
theorem boxVolume_face_mul {k : ℕ} (i : Fin (k + 1)) (B : BoxIntegral.Box (Fin (k + 1))) :
    boxVolume (B.face i) * (B.upper i - B.lower i) = boxVolume B := B.volume_face_mul i

/-- The maximal side length of a `(k + 1)`-dimensional box `B`. -/
def boxMaxSide {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1))) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ B.upper i - B.lower i

/-- The minimal side length of a `(k + 1)`-dimensional box `B`. -/
def boxMinSide {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1))) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ B.upper i - B.lower i

/-- Unfolding formula for `boxMaxSide`. -/
theorem boxMaxSide_def {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1))) :
    boxMaxSide B = Finset.univ.sup' Finset.univ_nonempty fun i ↦ B.upper i - B.lower i := by rfl

/-- Unfolding formula for `boxMinSide`. -/
theorem boxMinSide_def {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1))) :
    boxMinSide B = Finset.univ.inf' Finset.univ_nonempty fun i ↦ B.upper i - B.lower i := by rfl

/-- Positivity of `boxMaxSide B`. -/
theorem boxMaxSide_pos {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1))) : 0 < boxMaxSide B :=
  (Finset.lt_sup'_iff Finset.univ_nonempty).mpr
    ⟨0, Finset.mem_univ _, sub_pos.mpr (B.lower_lt_upper 0)⟩

/-- Positivity of `boxMinSide B`. -/
theorem boxMinSide_pos {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1))) : 0 < boxMinSide B :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ sub_pos.mpr (B.lower_lt_upper i)

/-- Each side length of `B` is bounded above by `boxMaxSide B`. -/
theorem sub_le_boxMaxSide {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1))) (i : Fin (k + 1)) :
    B.upper i - B.lower i ≤ boxMaxSide B :=
  Finset.le_sup' (fun i ↦ B.upper i - B.lower i) (Finset.mem_univ i)

/-- `boxMinSide B` bounds each side length of `B` from below. -/
theorem boxMinSide_le_sub {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1))) (i : Fin (k + 1)) :
    boxMinSide B ≤ B.upper i - B.lower i :=
  Finset.inf'_le (fun i ↦ B.upper i - B.lower i) (Finset.mem_univ i)

/-- The `(k + 1)`-st power of `boxMinSide B` is at most `boxVolume B`. -/
theorem boxMinSide_pow_le_boxVolume {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1))) :
    boxMinSide B ^ (k + 1) ≤ boxVolume B := by
  calc boxMinSide B ^ (k + 1) = ∏ _i : Fin (k + 1), boxMinSide B := by simp
    _ ≤ ∏ i : Fin (k + 1), (B.upper i - B.lower i) := by
        gcongr with i
        · exact fun _ _ ↦ (boxMinSide_pos B).le
        · exact boxMinSide_le_sub B i
    _ = boxVolume B := (boxVolume_def B).symm

/-- Euclidean diameter bound on a box in terms of its maximal side length. -/
theorem norm_sub_le_sqrt_mul_boxMaxSide {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    {x y : EuclideanSpace ℝ (Fin (k + 1))} (hx : x ∈ boxIccEuc B) (hy : y ∈ boxIccEuc B) :
    ‖x - y‖ ≤ Real.sqrt (k + 1) * boxMaxSide B := by
  rw [mem_boxIccEuc] at hx hy; refine (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (boxMaxSide_pos B).le) two_ne_zero).mp ?_
  calc ‖x - y‖ ^ 2 = ∑ i : Fin (k + 1), ‖(x - y) i‖ ^ 2 := EuclideanSpace.norm_sq_eq (x - y)
    _ ≤ ∑ _i : Fin (k + 1), boxMaxSide B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [PiLp.sub_apply, Real.norm_eq_abs]; exact sq_le_sq'
          (by linarith [abs_nonneg (x i - y i), hx i, hy i, sub_le_boxMaxSide B i])
          (abs_le.mpr ⟨by linarith [hx i, hy i, sub_le_boxMaxSide B i],
            by linarith [hx i, hy i, sub_le_boxMaxSide B i]⟩)
    _ = (Real.sqrt (k + 1) * boxMaxSide B) ^ 2 := by
        simp [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ k + 1)]

/-- Affine insertion map parameterizing the `(i, j)`-th face of a `(k + 1)`-box `B`. -/
def faceInsertionMap {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1))) (i : Fin (k + 1)) (j : Fin 2)
    (t : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (i.insertNth (if j = 0 then B.lower i else B.upper i) (WithLp.ofLp t))

/-- Unfolding formula for `faceInsertionMap`. -/
theorem faceInsertionMap_def {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1))) (i : Fin (k + 1))
    (j : Fin 2) (t : EuclideanSpace ℝ (Fin k)) : faceInsertionMap B i j t = WithLp.toLp 2
      (i.insertNth (if j = 0 then B.lower i else B.upper i) (WithLp.ofLp t)) := by rfl

/-- Linear isometric derivative of `faceInsertionMap`, inserting `0` at coordinate `i`. -/
def faceInsertionDeriv {k : ℕ} (i : Fin (k + 1)) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  LinearMap.mkContinuous
    { toFun := fun t ↦ WithLp.toLp 2 (i.insertNth (0 : ℝ) (WithLp.ofLp t))
      map_add' := fun _ _ ↦ by ext m; induction m using i.succAboveCases <;> simp
      map_smul' := fun _ _ ↦ by ext m; induction m using i.succAboveCases <;> simp }
    1 fun t ↦ by rw [one_mul]; exact le_of_sq_le_sq (by rw [EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ i]; simp) (norm_nonneg _)

@[simp] theorem faceInsertionDeriv_apply {k : ℕ} (i : Fin (k + 1)) (t : EuclideanSpace ℝ (Fin k)) :
    faceInsertionDeriv i t = WithLp.toLp 2 (i.insertNth (0 : ℝ) (WithLp.ofLp t)) := by rfl

private lemma faceInsertionMap_eq_const_add {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    (i : Fin (k + 1)) (j : Fin 2) : faceInsertionMap B i j = fun s ↦ WithLp.toLp 2
      (i.insertNth (if j = 0 then B.lower i else B.upper i) 0) + faceInsertionDeriv i s := by
  ext s m; induction m using i.succAboveCases <;> simp [faceInsertionMap_def]

/-- The Fréchet derivative of `faceInsertionMap B i j` at every point is `faceInsertionDeriv i`. -/
theorem hasFDerivAt_faceInsertionMap {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    (i : Fin (k + 1)) (j : Fin 2) (t : EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt (faceInsertionMap B i j) (faceInsertionDeriv i) t := by
  rw [faceInsertionMap_eq_const_add]; exact (faceInsertionDeriv i).hasFDerivAt.const_add _

/-- `faceInsertionMap B i j` is `C^r` for every regularity `r`. -/
theorem contDiff_faceInsertionMap {k : ℕ} {r : WithTop ℕ∞} (B : BoxIntegral.Box (Fin (k + 1)))
    (i : Fin (k + 1)) (j : Fin 2) : ContDiff ℝ r (faceInsertionMap B i j) := by
  rw [faceInsertionMap_eq_const_add]; exact contDiff_const.add (faceInsertionDeriv i).contDiff

/-- `faceInsertionMap B i j` maps `boxIccEuc (B.face i)` into `boxIccEuc B`. -/
theorem mapsTo_faceInsertionMap {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1))) (i : Fin (k + 1))
    (j : Fin 2) : MapsTo (faceInsertionMap B i j) (boxIccEuc (B.face i)) (boxIccEuc B) :=
  fun _ ht ↦ B.mapsTo_insertNth_face_Icc (by
    split_ifs <;> [exact left_mem_Icc.mpr (B.lower_le_upper i);
      exact right_mem_Icc.mpr (B.lower_le_upper i)]) ht

/-- Operator norm bound `‖faceInsertionDeriv i‖ ≤ 1`. -/
theorem faceInsertionDeriv_norm_le {k : ℕ} (i : Fin (k + 1)) : ‖faceInsertionDeriv i‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `faceInsertionDeriv i` maps `basisFun r` to `basisFun (i.succAbove r)`. -/
theorem faceInsertionDeriv_basisFun {k : ℕ} (i : Fin (k + 1)) (r : Fin k) :
    faceInsertionDeriv i (EuclideanSpace.basisFun (Fin k) ℝ r) =
      EuclideanSpace.basisFun (Fin (k + 1)) ℝ (i.succAbove r) := by
  ext m; rw [faceInsertionDeriv_apply, PiLp.toLp_apply]
  induction m using i.succAboveCases with
  | x => simp [EuclideanSpace.basisFun_apply, (Fin.succAbove_ne i r).symm]
  | p s => simp [EuclideanSpace.basisFun_apply, Pi.single_apply,
      (Fin.strictMono_succAbove i).injective.eq_iff]

end BoxGeometry

/-! ### Local $C^l$ Regularity on Arbitrary Subsets and Compact $C^1$ Extension -/

section IsClassCOn

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A function `f : E → F` is of class `C^l` on `s ⊆ E` if every point of `s` has an open
neighborhood `U` on which `f` agrees on `U ∩ s` with a `ContDiffOn ℝ l` map `F'`. -/
def IsClassCOn (l : ℕ∞) (f : E → F) (s : Set E) : Prop :=
  ∀ x ∈ s, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ F' : E → F, ContDiffOn ℝ l F' U ∧ EqOn f F' (U ∩ s)

/-- Unfolding equivalence for `IsClassCOn`. -/
theorem isClassCOn_iff {l : ℕ∞} {f : E → F} {s : Set E} :
    IsClassCOn l f s ↔ ∀ x ∈ s, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ F' : E → F, ContDiffOn ℝ l F' U ∧ EqOn f F' (U ∩ s) := Iff.rfl

/-- A `ContDiffOn ℝ l` function on an open set `U ⊇ s` is of class `C^l` on `s`. -/
theorem IsClassCOn.of_contDiffOn {l : ℕ∞} {f : E → F} {U s : Set E} (hf : ContDiffOn ℝ l f U)
    (hU : IsOpen U) (hsU : s ⊆ U) : IsClassCOn l f s :=
  fun _ hx ↦ ⟨U, hU, hsU hx, f, hf, fun _ _ ↦ rfl⟩

/-- Every globally `ContDiff ℝ l` function is of class `C^l` on every set. -/
theorem IsClassCOn.of_contDiff {l : ℕ∞} {f : E → F} (hf : ContDiff ℝ l f) (s : Set E) :
    IsClassCOn l f s := fun _ _ ↦ ⟨univ, isOpen_univ, mem_univ _, f, hf.contDiffOn, fun _ _ ↦ rfl⟩

/-- `IsClassCOn` is monotone under shrinking the domain set. -/
theorem IsClassCOn.mono {l : ℕ∞} {f : E → F} {s t : Set E} (hf : IsClassCOn l f s)
    (hts : t ⊆ s) : IsClassCOn l f t := fun x hx ↦ let ⟨U, hU, hxU, F', hF', hEq⟩ := hf x (hts hx)
  ⟨U, hU, hxU, F', hF', hEq.mono (inter_subset_inter_right U hts)⟩

/-- `IsClassCOn` is antitone in the regularity order. -/
theorem IsClassCOn.of_le {l m : ℕ∞} {f : E → F} {s : Set E} (hf : IsClassCOn l f s)
    (hml : m ≤ l) : IsClassCOn m f s := fun x hx ↦ let ⟨U, hU, hxU, F', hF', hEq⟩ := hf x hx
  ⟨U, hU, hxU, F', hF'.of_le (by exact_mod_cast hml), hEq⟩

/-- Every function of class `C^l` on `s` is continuous on `s`. -/
theorem IsClassCOn.continuousOn {l : ℕ∞} {f : E → F} {s : Set E} (hf : IsClassCOn l f s) :
    ContinuousOn f s := fun x hx ↦ by
  obtain ⟨U, hU, hxU, F', hF', hEq⟩ := hf x hx
  exact (hF'.continuousOn.continuousAt (hU.mem_nhds hxU)).continuousWithinAt.congr_of_eventuallyEq
    (Eventually.mono (inter_comm s U ▸ inter_mem_nhdsWithin s (hU.mem_nhds hxU))
      fun _ hy ↦ hEq hy) (hEq ⟨hxU, hx⟩)

/-- A function of class `C^l` on `s` is `ContDiffWithinAt ℝ l f s x` at each `x ∈ s`. -/
theorem IsClassCOn.contDiffWithinAt {l : ℕ∞} {f : E → F} {s : Set E} (hf : IsClassCOn l f s)
    {x : E} (hx : x ∈ s) : ContDiffWithinAt ℝ l f s x := by
  obtain ⟨U, hU, hxU, F', hF', hEq⟩ := hf x hx
  exact (hF'.contDiffAt (hU.mem_nhds hxU)).contDiffWithinAt.congr_of_eventuallyEq
    (Eventually.mono (inter_comm s U ▸ inter_mem_nhdsWithin s (hU.mem_nhds hxU))
      fun _ hy ↦ hEq hy) (hEq ⟨hxU, hx⟩)

/-- A function of class `C^l` with `1 ≤ l` is differentiable within `s` at each `x ∈ s`. -/
theorem IsClassCOn.differentiableWithinAt {l : ℕ∞} {f : E → F} {s : Set E} (hf : IsClassCOn l f s)
    (hl : 1 ≤ l) {x : E} (hx : x ∈ s) : DifferentiableWithinAt ℝ f s x :=
  (hf.contDiffWithinAt hx).differentiableWithinAt (by exact_mod_cast (zero_lt_one.trans_le hl).ne')

/-- Composition preserves `IsClassCOn`. -/
theorem IsClassCOn.comp {l : ℕ∞} {g : F → G} {f : E → F} {s : Set E} {t : Set F}
    (hg : IsClassCOn l g t) (hf : IsClassCOn l f s) (hst : MapsTo f s t) :
    IsClassCOn l (g ∘ f) s := fun x hx ↦ by
  obtain ⟨U, hU, hxU, F', hF', hEqF⟩ := hf x hx
  obtain ⟨V, hV, hfxV, G', hG', hEqG⟩ := hg (f x) (hst hx)
  refine ⟨U ∩ F' ⁻¹' V, hF'.continuousOn.isOpen_inter_preimage hU hV,
    ⟨hxU, show F' x ∈ V from hEqF ⟨hxU, hx⟩ ▸ hfxV⟩, G' ∘ F',
    hG'.comp (hF'.mono inter_subset_left) fun _ hy ↦ hy.2, fun y hy ↦ ?_⟩
  have hfy : F' y = f y := (hEqF ⟨hy.1.1, hy.2⟩).symm
  simp only [Function.comp_apply, hfy]; exact hEqG ⟨hfy ▸ hy.1.2, hst hy.2⟩

/-- A map of class `C^1` on a compact `UniqueDiffOn` subset `K` of a finite-dimensional real normed
space extends to a globally `C^1`, compactly supported map with matching `fderivWithin` on `K`. -/
theorem exists_contDiff_hasCompactSupport_eqOn_of_isClassCOn_one [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) (hKu : UniqueDiffOn ℝ K) {f : E → F} (hf : IsClassCOn 1 f K) :
    ∃ g : E → F, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ EqOn g f K ∧
      ∀ x ∈ K, fderiv ℝ g x = fderivWithin ℝ f K x := by
  classical
  rcases eq_empty_or_nonempty K with rfl | _
  · exact ⟨0, contDiff_const, HasCompactSupport.zero, eqOn_empty _ _, fun _ hx ↦ hx.elim⟩
  have hcov : ∀ x ∈ K, ∃ (U : Set E) (F' : E → F) (ψ : E → ℝ),
      IsOpen U ∧ ContDiffOn ℝ 1 F' U ∧ EqOn f F' (U ∩ K) ∧ tsupport ψ ⊆ U ∧
      HasCompactSupport ψ ∧ ContDiff ℝ (⊤ : ℕ∞) ψ ∧ range ψ ⊆ Icc 0 1 ∧ ψ x = 1 := fun x hx ↦
    let ⟨U, hU, hxU, F', hF', hEq⟩ := hf x hx
    let ⟨ψ, h1, h2, h3, h4, h5⟩ :=
      exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hU.mem_nhds hxU)
    ⟨U, F', ψ, hU, hF', hEq, h1, h2, h3, h4, h5⟩
  choose! Ux Fx ψx hUx_o hFx_c hFx_e hψ_t hψ_cs hψ_c hψ_r hψ_1 using hcov
  obtain ⟨s, hsK, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
    (fun x hx ↦ (hψ_c x hx).continuous.isOpen_support)
    fun x hx ↦ mem_biUnion hx (by simp [Function.mem_support, hψ_1 x hx])
  let fs : Finset E := hs_fin.toFinset
  have hfsK {x : E} (hx : x ∈ fs) : x ∈ K := hsK (hs_fin.mem_toFinset.mp hx)
  obtain ⟨φ₀, hφ₀_s, hφ₀_c, hφ₀_r⟩ := hK.isClosed.isOpen_compl.exists_contDiff_support_eq (n := 1)
  have hφ₀_nn (y : E) : 0 ≤ φ₀ y := (hφ₀_r (mem_range_self y)).1
  have hψ_nn {x : E} (hx : x ∈ fs) (y : E) : 0 ≤ ψx x y := (hψ_r x (hfsK hx) (mem_range_self y)).1
  let D : E → ℝ := fun y ↦ φ₀ y + ∑ x ∈ fs, ψx x y
  have hD_pos (y : E) : 0 < D y := by
    by_cases hy : y ∈ K
    · obtain ⟨x, hxs, hxy⟩ := mem_iUnion₂.mp (hs_cov hy)
      have hxs' : x ∈ fs := hs_fin.mem_toFinset.mpr hxs
      linarith [hφ₀_nn y, Finset.sum_pos' (fun _ hx' ↦ hψ_nn hx' y)
        ⟨x, hxs', lt_of_le_of_ne (hψ_nn hxs' y) (Ne.symm (Function.mem_support.mp hxy))⟩]
    · have hφ₀pos : 0 < φ₀ y := lt_of_le_of_ne (hφ₀_nn y)
        (Ne.symm (Function.mem_support.mp (by simpa [hφ₀_s] using hy)))
      linarith [Finset.sum_nonneg fun _ hx' ↦ hψ_nn hx' y]
  let term : E → E → F := fun x y ↦ ψx x y • Fx x y
  have hterm_cd {x : E} (hx : x ∈ fs) : ContDiff ℝ 1 (term x) := by
    rw [← contDiffOn_univ]
    exact TauCeti.contDiffOn_smul_of_eventuallyEq_zero (hUx_o x (hfsK hx))
      (fun _ _ ↦ ((hψ_c x (hfsK hx)).of_le (mod_cast le_top)).contDiffAt) (hFx_c x (hfsK hx))
      fun _ _ hzU ↦ notMem_tsupport_iff_eventuallyEq.mp fun hz ↦ hzU (hψ_t x (hfsK hx) hz)
  have hsum_cs : HasCompactSupport (fun y ↦ ∑ x ∈ fs, term x y) := by
    have hgen : ∀ t : Finset E, (∀ x ∈ t, x ∈ fs) →
        HasCompactSupport (fun y ↦ ∑ x ∈ t, term x y) := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => intro _; simp only [Finset.sum_empty]; exact HasCompactSupport.zero
      | insert a t ha ih =>
        intro ht; rw [show (fun y ↦ ∑ x ∈ insert a t, term x y) =
          term a + fun y ↦ ∑ x ∈ t, term x y from funext fun y ↦ Finset.sum_insert ha]
        exact (hψ_cs a (hfsK (ht a (Finset.mem_insert_self a t)))).smul_right.add
          (ih fun x hx ↦ ht x (Finset.mem_insert_of_mem hx))
    exact hgen fs fun _ hx ↦ hx
  let g : E → F := fun y ↦ (D y)⁻¹ • ∑ x ∈ fs, term x y
  have hg_cd : ContDiff ℝ 1 g := ((hφ₀_c.add (ContDiff.sum fun x hx ↦
    (hψ_c x (hfsK hx)).of_le (mod_cast le_top))).inv fun y ↦ (hD_pos y).ne').smul
      (ContDiff.sum fun _ hx ↦ hterm_cd hx)
  have hg_eq : EqOn g f K := fun y hy ↦ by
    have hφ₀y : φ₀ y = 0 := by_contra fun hne ↦ (hφ₀_s ▸ Function.mem_support.mpr hne) hy
    have hsum_eq : ∑ x ∈ fs, term x y = (∑ x ∈ fs, ψx x y) • f y := by
      rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun x hx ↦ ?_; dsimp only [term]
      by_cases hyU : y ∈ Ux x
      · rw [hFx_e x (hfsK hx) ⟨hyU, hy⟩]
      · simp [image_eq_zero_of_notMem_tsupport fun hts ↦ hyU (hψ_t x (hfsK hx) hts)]
    have hDy : D y = ∑ x ∈ fs, ψx x y := by simp [D, hφ₀y]
    dsimp only [g]; rw [hsum_eq, hDy, smul_smul, inv_mul_cancel₀ (hDy ▸ (hD_pos y).ne'), one_smul]
  refine ⟨g, hg_cd, hsum_cs.smul_left, hg_eq, fun y hy ↦ ?_⟩
  rw [← (hg_cd.differentiable one_ne_zero y).fderivWithin (hKu y hy)]
  exact fderivWithin_congr hg_eq (hg_eq hy)

end IsClassCOn

/-! ### Pullbacks, Standard Form Components, Singular Blocks, and Chains -/

section PullbacksAndForms

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Pullback of a differential `k`-form `ω` on `F` along `f : E → F` using `fderiv`. -/
def formPullback {k : ℕ} (f : E → F) (ω : F → F [⋀^Fin k]→L[ℝ] G) (x : E) :
    E [⋀^Fin k]→L[ℝ] G := (ω (f x)).compContinuousLinearMap (fderiv ℝ f x)

/-- Pullback of a differential `k`-form `ω` on `F` along `f : E → F` within `s ⊆ E`. -/
def formPullbackWithin {k : ℕ} (s : Set E) (f : E → F) (ω : F → F [⋀^Fin k]→L[ℝ] G) (x : E) :
    E [⋀^Fin k]→L[ℝ] G := (ω (f x)).compContinuousLinearMap (fderivWithin ℝ f s x)

/-- Unfolding formula for `formPullback`. -/
theorem formPullback_def {k : ℕ} (f : E → F) (ω : F → F [⋀^Fin k]→L[ℝ] G) (x : E) :
    formPullback f ω x = (ω (f x)).compContinuousLinearMap (fderiv ℝ f x) := by rfl

/-- Unfolding formula for `formPullbackWithin`. -/
theorem formPullbackWithin_def {k : ℕ} (s : Set E) (f : E → F) (ω : F → F [⋀^Fin k]→L[ℝ] G)
    (x : E) : formPullbackWithin s f ω x =
      (ω (f x)).compContinuousLinearMap (fderivWithin ℝ f s x) := by rfl

@[simp] theorem formPullback_apply {k : ℕ} (f : E → F) (ω : F → F [⋀^Fin k]→L[ℝ] G) (x : E)
    (v : Fin k → E) : formPullback f ω x v = ω (f x) (fun i ↦ fderiv ℝ f x (v i)) := by rfl

@[simp] theorem formPullbackWithin_apply {k : ℕ} (s : Set E) (f : E → F)
    (ω : F → F [⋀^Fin k]→L[ℝ] G) (x : E) (v : Fin k → E) :
    formPullbackWithin s f ω x v = ω (f x) (fun i ↦ fderivWithin ℝ f s x (v i)) := by rfl

/-- When `s` is a neighborhood of `x`, `formPullbackWithin s` agrees with `formPullback`. -/
theorem formPullbackWithin_eq_formPullback_of_mem_nhds {k : ℕ} {s : Set E} {x : E} (hs : s ∈ 𝓝 x)
    (f : E → F) (ω : F → F [⋀^Fin k]→L[ℝ] G) : formPullbackWithin s f ω x = formPullback f ω x := by
  rw [formPullbackWithin_def, formPullback_def, fderivWithin_of_mem_nhds hs]

/-- `formPullback` preserves addition of forms. -/
theorem formPullback_add {k : ℕ} (f : E → F) (ω₁ ω₂ : F → F [⋀^Fin k]→L[ℝ] G) (x : E) :
    formPullback f (ω₁ + ω₂) x = formPullback f ω₁ x + formPullback f ω₂ x := by ext v; simp

/-- `formPullback` preserves subtraction of forms. -/
theorem formPullback_sub {k : ℕ} (f : E → F) (ω₁ ω₂ : F → F [⋀^Fin k]→L[ℝ] G) (x : E) :
    formPullback f (ω₁ - ω₂) x = formPullback f ω₁ x - formPullback f ω₂ x := by ext v; simp

/-- `formPullback` preserves scalar multiplication of forms. -/
theorem formPullback_smul {k : ℕ} (f : E → F) (c : ℝ) (ω : F → F [⋀^Fin k]→L[ℝ] G) (x : E) :
    formPullback f (c • ω) x = c • formPullback f ω x := by ext v; simp

/-- `formPullbackWithin` preserves addition of forms. -/
theorem formPullbackWithin_add {k : ℕ} (s : Set E) (f : E → F) (ω₁ ω₂ : F → F [⋀^Fin k]→L[ℝ] G)
    (x : E) : formPullbackWithin s f (ω₁ + ω₂) x =
      formPullbackWithin s f ω₁ x + formPullbackWithin s f ω₂ x := by ext v; simp

/-- `formPullbackWithin` preserves subtraction of forms. -/
theorem formPullbackWithin_sub {k : ℕ} (s : Set E) (f : E → F) (ω₁ ω₂ : F → F [⋀^Fin k]→L[ℝ] G)
    (x : E) : formPullbackWithin s f (ω₁ - ω₂) x =
      formPullbackWithin s f ω₁ x - formPullbackWithin s f ω₂ x := by ext v; simp

/-- `formPullbackWithin` preserves scalar multiplication of forms. -/
theorem formPullbackWithin_smul {k : ℕ} (s : Set E) (f : E → F) (c : ℝ)
    (ω : F → F [⋀^Fin k]→L[ℝ] G) (x : E) :
    formPullbackWithin s f (c • ω) x = c • formPullbackWithin s f ω x := by ext v; simp

/-- Functoriality of `formPullbackWithin` under composition of differentiable maps. -/
theorem formPullbackWithin_comp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {k : ℕ}
    {s : Set E} {t : Set F} {g : F → G} {f : E → F} {x : E}
    (hg : DifferentiableWithinAt ℝ g t (f x)) (hf : DifferentiableWithinAt ℝ f s x)
    (hst : MapsTo f s t) (hs : UniqueDiffWithinAt ℝ s x) (ω : G → G [⋀^Fin k]→L[ℝ] H) :
    formPullbackWithin s (g ∘ f) ω x = formPullbackWithin s f (formPullbackWithin t g ω) x := by
  ext v; simp only [formPullbackWithin_apply, Function.comp_apply,
    fderivWithin_comp x hg hf hst hs, ContinuousLinearMap.comp_apply]

/-- Continuity on `s` of `formPullbackWithin s f ω`. -/
theorem continuousOn_formPullbackWithin {k : ℕ} {s : Set E} {t : Set F} {f : E → F}
    {ω : F → F [⋀^Fin k]→L[ℝ] G} (hω : ContinuousOn ω t) (hst : MapsTo f s t)
    (hf : ContinuousOn f s) (hdf : ContinuousOn (fderivWithin ℝ f s) s) :
    ContinuousOn (formPullbackWithin s f ω) s :=
  (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp_continuousOn
    hdf).clm_apply (hω.comp hf hst)

/-- Continuity on `s` of `formPullback f ω`. -/
theorem continuousOn_formPullback {k : ℕ} {s : Set E} {t : Set F} {f : E → F}
    {ω : F → F [⋀^Fin k]→L[ℝ] G} (hω : ContinuousOn ω t) (hst : MapsTo f s t)
    (hf : ContinuousOn f s) (hdf : ContinuousOn (fderiv ℝ f) s) :
    ContinuousOn (formPullback f ω) s :=
  (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp_continuousOn
    hdf).clm_apply (hω.comp hf hst)

/-- For a `C^1` map `f` on a `UniqueDiffOn` set `s`, `fderivWithin ℝ f s` is continuous on `s`. -/
theorem IsClassCOn.continuousOn_fderivWithin {f : E → F} {s : Set E} (hf : IsClassCOn 1 f s)
    (hs : UniqueDiffOn ℝ s) : ContinuousOn (fderivWithin ℝ f s) s := fun x hx ↦ by
  obtain ⟨U, hU, hxU, F', hF', hEq⟩ := hf x hx
  have hEq_der : EqOn (fderivWithin ℝ f s) (fderiv ℝ F') (U ∩ s) := fun y hy ↦ by
    have hmem : U ∩ s ∈ 𝓝[s] y := inter_comm s U ▸ inter_mem_nhdsWithin s (hU.mem_nhds hy.1)
    rw [Filter.EventuallyEq.fderivWithin_eq (Eventually.mono hmem fun _ hz ↦ hEq hz) (hEq hy)]
    exact ((hF'.differentiableOn one_ne_zero y hy.1).differentiableAt
      (hU.mem_nhds hy.1)).fderivWithin (hs y hy.2)
  have hmem : U ∩ s ∈ 𝓝[s] x := inter_comm s U ▸ inter_mem_nhdsWithin s (hU.mem_nhds hxU)
  exact ((hF'.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt
    (hU.mem_nhds hxU)).continuousWithinAt.congr_of_eventuallyEq
      (Eventually.mono hmem fun _ hy ↦ hEq_der hy) (hEq_der ⟨hxU, hx⟩)

/-- Canonical scalar coefficient `x ↦ ω (toLp 2 x) (e₁, ..., eₖ)` of a top-degree form. -/
def eucTopFormCoeff {k : ℕ}
    (ω : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ)
    (x : Fin k → ℝ) : ℝ := ω (WithLp.toLp 2 x) (EuclideanSpace.basisFun (Fin k) ℝ)

/-- Unfolding formula for `eucTopFormCoeff`. -/
theorem eucTopFormCoeff_def {k : ℕ}
    (ω : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ) (x : Fin k → ℝ) :
    eucTopFormCoeff ω x = ω (WithLp.toLp 2 x) (EuclideanSpace.basisFun (Fin k) ℝ) := by rfl

@[simp] theorem eucTopFormCoeff_apply {k : ℕ}
    (ω : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ) (x : Fin k → ℝ) :
    eucTopFormCoeff ω x = ω (WithLp.toLp 2 x) (EuclideanSpace.basisFun (Fin k) ℝ) := by rfl

/-- Function-level unfolding of `formPullback`. -/
theorem formPullback_fun_def {k : ℕ} (f : E → F) (ω : F → F [⋀^Fin k]→L[ℝ] G) :
    formPullback f ω = fun x ↦ (ω (f x)).compContinuousLinearMap (fderiv ℝ f x) := by rfl

/-- Linearity of `eucTopFormCoeff` under addition. -/
theorem eucTopFormCoeff_add {k : ℕ}
    (ω₁ ω₂ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ) :
    eucTopFormCoeff (ω₁ + ω₂) = eucTopFormCoeff ω₁ + eucTopFormCoeff ω₂ := by
  funext x; simp [eucTopFormCoeff_apply]

/-- Linearity of `eucTopFormCoeff` under subtraction. -/
theorem eucTopFormCoeff_sub {k : ℕ}
    (ω₁ ω₂ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ) :
    eucTopFormCoeff (ω₁ - ω₂) = eucTopFormCoeff ω₁ - eucTopFormCoeff ω₂ := by
  funext x; simp [eucTopFormCoeff_apply]

/-- Linearity of `eucTopFormCoeff` under scalar multiplication. -/
theorem eucTopFormCoeff_smul {k : ℕ} (c : ℝ)
    (ω : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ) :
    eucTopFormCoeff (c • ω) = c • eucTopFormCoeff ω := by
  funext x; simp [eucTopFormCoeff_apply]

/-- Continuity of `eucTopFormCoeff ω` on `s` from continuity of `ω` on `WithLp.ofLp ⁻¹' s`. -/
theorem continuousOn_eucTopFormCoeff {k : ℕ}
    {ω : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ}
    {s : Set (Fin k → ℝ)} (hω : ContinuousOn ω (WithLp.ofLp ⁻¹' s)) :
    ContinuousOn (eucTopFormCoeff ω) s :=
  (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin k)) ℝ
    (EuclideanSpace.basisFun (Fin k) ℝ)).continuous.comp_continuousOn
      (hω.comp (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.continuousOn fun _ hx ↦ hx)

/-- Continuity of a `k`-form on `EuclideanSpace ℝ (Fin n)` at a point is equivalent to continuity
of all its standard basis component functions at that point. -/
theorem continuousAt_iff_basisFun {n k : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} : ContinuousAt ω x ↔ ∀ q : Fin k → Fin n,
      ContinuousAt (fun y ↦ ω y (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (q r))) x := by
  refine ⟨fun hω q ↦ (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
      (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (q r))).continuous.continuousAt.comp hω,
    fun hq ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_⟩; classical
  let N : ℕ := Fintype.card (Fin k → Fin n); let M : ℝ := (N : ℝ) + 1
  have hM : 0 < M := by positivity
  obtain ⟨δ, hδ, hy_ball⟩ := Metric.eventually_nhds_iff.mp
    (Filter.eventually_all.mpr fun q ↦ (Metric.tendsto_nhds.mp (hq q)) (ε / M) (div_pos hε hM))
  refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩; rw [dist_eq_norm]
  have hbound : ‖ω y - ω x‖ ≤ ∑ q : Fin k → Fin n, ‖ω y (fun r ↦
      EuclideanSpace.basisFun (Fin n) ℝ (q r)) -
      ω x (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (q r))‖ := by
    refine ContinuousAlternatingMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      fun v ↦ ?_
    have hexp : (ω y - ω x) v = ∑ q : Fin k → Fin n, (∏ r : Fin k, v r (q r)) * (ω y (fun r ↦
        EuclideanSpace.basisFun (Fin n) ℝ (q r)) -
        ω x (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (q r))) := by
      let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      have hml := (ω y - ω x).toMultilinearMap.apply_eq_sum_prod_repr_smul (fun _ : Fin k ↦ b) v
      change (ω y - ω x).toMultilinearMap v = _; rw [hml]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
        OrthonormalBasis.coe_toBasis, smul_eq_mul]; rfl
    rw [hexp, Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_prod, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    gcongr with r; simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (v r) (q r)
  calc ‖ω y - ω x‖ ≤ ∑ q : Fin k → Fin n, ‖ω y (fun r ↦
        EuclideanSpace.basisFun (Fin n) ℝ (q r)) -
        ω x (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (q r))‖ := hbound
    _ ≤ ∑ _q : Fin k → Fin n, (ε / M) := Finset.sum_le_sum fun q _ ↦ by
        rw [← dist_eq_norm]; exact (hy_ball hy q).le
    _ = (N : ℝ) * (ε / M) := by simp [N]
    _ < M * (ε / M) := mul_lt_mul_of_pos_right (by dsimp [M]; linarith) (div_pos hε hM)
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- A singular `k`-block of class `C^1` in `U ⊆ EuclideanSpace ℝ (Fin n)`. -/
@[ext] structure SingularBlock {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) where
  /-- Domain rectangular `k`-box. -/
  box : BoxIntegral.Box (Fin k)
  /-- Parametrization map from `EuclideanSpace ℝ (Fin k)` to `EuclideanSpace ℝ (Fin n)`. -/
  toFun : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)
  /-- The closed box maps into `U`. -/
  mapsTo' : MapsTo toFun (boxIccEuc box) U
  /-- Class `C^1` regularity on the closed box. -/
  isC1' : IsClassCOn 1 toFun (boxIccEuc box)

namespace SingularBlock

/-- Inclusion of a `k`-box `B` with `boxIccEuc B ⊆ U` as a singular `k`-block in `U`. -/
def inclusion {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin k))} (B : BoxIntegral.Box (Fin k))
    (hBU : boxIccEuc B ⊆ U) : SingularBlock U k where
  box := B; toFun := id; mapsTo' := hBU; isC1' := IsClassCOn.of_contDiff contDiff_id (boxIccEuc B)

@[simp] theorem inclusion_box {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin k))}
    (B : BoxIntegral.Box (Fin k)) (hBU : boxIccEuc B ⊆ U) : (inclusion B hBU).box = B := by rfl

@[simp] theorem inclusion_toFun {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin k))}
    (B : BoxIntegral.Box (Fin k)) (hBU : boxIccEuc B ⊆ U) :
    (inclusion B hBU).toFun = id := by rfl

/-- The `(i, j)`-th boundary face of a singular `(k + 1)`-block `c`, as a singular `k`-block. -/
def face {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (c : SingularBlock U (k + 1))
    (i : Fin (k + 1)) (j : Fin 2) : SingularBlock U k where
  box := c.box.face i; toFun := c.toFun ∘ faceInsertionMap c.box i j
  mapsTo' := c.mapsTo'.comp (mapsTo_faceInsertionMap c.box i j)
  isC1' := c.isC1'.comp (IsClassCOn.of_contDiff (contDiff_faceInsertionMap c.box i j) _)
    (mapsTo_faceInsertionMap c.box i j)

@[simp] theorem face_box {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (c : SingularBlock U (k + 1)) (i : Fin (k + 1)) (j : Fin 2) :
    (c.face i j).box = c.box.face i := by rfl

@[simp] theorem face_toFun {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (c : SingularBlock U (k + 1)) (i : Fin (k + 1)) (j : Fin 2) :
    (c.face i j).toFun = c.toFun ∘ faceInsertionMap c.box i j := by rfl

/-- A singular `0`-block in `U` determined by a single point `x ∈ U`. -/
def point {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ U) : SingularBlock U 0 where
  box := ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0⟩
  toFun := fun _ ↦ x
  mapsTo' := fun _ _ ↦ hx
  isC1' := IsClassCOn.of_contDiff contDiff_const _

end SingularBlock

/-- Singular `k`-chains of class `C^1` in `U`: integer linear combinations of `k`-blocks. -/
abbrev SingularChain {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) : Type :=
  SingularBlock U k →₀ ℤ

/-- Boundary `(k - 1)`-chain of a singular `k`-block `c`. -/
def blockBoundary {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (c : SingularBlock U k) :
    SingularChain U (k - 1) := match k with
  | 0 => 0
  | m + 1 => ∑ i : Fin (m + 1), ∑ j : Fin 2,
      ((-1 : ℤ) ^ (i.val + 1 + j.val)) • Finsupp.single (c.face i j) 1

@[simp] theorem blockBoundary_zero {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (c : SingularBlock U 0) : blockBoundary c = 0 := by rfl

/-- Alternating face-sum formula for `blockBoundary` of a singular `(m + 1)`-block. -/
theorem blockBoundary_succ {n m : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (c : SingularBlock U (m + 1)) : blockBoundary c = ∑ i : Fin (m + 1), ∑ j : Fin 2,
      ((-1 : ℤ) ^ (i.val + 1 + j.val)) • Finsupp.single (c.face i j) 1 := by rfl

/-- Linear boundary operator on singular `k`-chains. -/
def chainBoundary {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} :
    SingularChain U k →+ SingularChain U (k - 1) := Finsupp.liftAddHom fun c ↦
  { toFun := fun m ↦ m • blockBoundary c
    map_zero' := zero_smul ℤ _, map_add' := fun _ _ ↦ add_zsmul _ _ _ }

@[simp] theorem chainBoundary_single {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (c : SingularBlock U k) (m : ℤ) : chainBoundary (Finsupp.single c m) = m • blockBoundary c :=
  Finsupp.liftAddHom_apply_single _ c m

private lemma succAbove_comp_succAbove_swap {m : ℕ} (i₁ : Fin (m + 2)) (i₂ : Fin (m + 1))
    (h : i₁.val ≤ i₂.val) : let i'₁ : Fin (m + 2) := i₂.succ
    let i'₂ : Fin (m + 1) := ⟨i₁.val, Nat.lt_of_le_of_lt h i₂.isLt⟩
    i₁.succAbove i₂ = i'₁ ∧ i'₁.succAbove i'₂ = i₁ ∧
      ∀ r : Fin m, i₁.succAbove (i₂.succAbove r) = i'₁.succAbove (i'₂.succAbove r) := by
  intro i'₁ i'₂; refine ⟨?_, ?_, fun r ↦ ?_⟩
  · ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, i'₁]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ]; omega
  · ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, i'₁, i'₂]
    split_ifs; · simp only [Fin.val_castSucc]
    · simp only [Fin.val_succ]; omega
  · ext; dsimp only [i'₁, i'₂]
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

private lemma face_face_swap {n m : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (c : SingularBlock U (m + 2)) (i₁ : Fin (m + 2)) (i₂ : Fin (m + 1)) (j₁ j₂ : Fin 2)
    (h : i₁.val ≤ i₂.val) : let i'₁ : Fin (m + 2) := i₂.succ
    let i'₂ : Fin (m + 1) := ⟨i₁.val, Nat.lt_of_le_of_lt h i₂.isLt⟩
    (c.face i₁ j₁).face i₂ j₂ = (c.face i'₁ j₂).face i'₂ j₁ := by
  intro i'₁ i'₂; obtain ⟨h₁, h₂, hcomp⟩ := succAbove_comp_succAbove_swap i₁ i₂ h; ext1
  · refine BoxIntegral.Box.ext fun x ↦ ?_; dsimp only [i'₁, i'₂]
    simp only [BoxIntegral.Box.mem_def, SingularBlock.face, BoxIntegral.Box.face_lower,
      BoxIntegral.Box.face_upper, hcomp]
  · funext t; simp only [SingularBlock.face, Function.comp_apply]; congr 1; ext q
    simp only [faceInsertionMap, PiLp.toLp_apply, WithLp.ofLp_toLp]
    induction q using i₁.succAboveCases with
    | x =>
      rw [Fin.insertNth_apply_same, ← h₂, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
      dsimp only [i'₁, i'₂] at h₂ ⊢
      simp only [BoxIntegral.Box.face_lower, BoxIntegral.Box.face_upper, h₂]
    | p p =>
      rw [Fin.insertNth_apply_succAbove]; induction p using i₂.succAboveCases with
      | x =>
        rw [Fin.insertNth_apply_same]; dsimp only [i'₁, i'₂] at h₁ ⊢
        rw [← h₁, Fin.insertNth_apply_same]
        simp only [BoxIntegral.Box.face_lower, BoxIntegral.Box.face_upper, h₁]
      | p r => rw [Fin.insertNth_apply_succAbove, hcomp r, Fin.insertNth_apply_succAbove,
          Fin.insertNth_apply_succAbove]

private lemma sum_prod4 {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α × β × γ × δ → M) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f (a, b, c, d)) = ∑ x : α × β × γ × δ, f x := by
  simp only [Fintype.sum_prod_type]

private lemma chainBoundary_blockBoundary_eq_zero {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (c : SingularBlock U k) : chainBoundary (blockBoundary c) = 0 := by
  cases k with
  | zero => simp
  | succ m =>
    cases m with
    | zero =>
      rw [blockBoundary_succ]; simp only [map_sum, map_zsmul, chainBoundary_single]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      change _ • (1 • (0 : SingularChain U 0)) = 0; simp
    | succ m =>
      rw [blockBoundary_succ]; simp only [map_sum, map_zsmul, chainBoundary_single,
        blockBoundary_succ, smul_sum, smul_smul, one_mul]
      let ι := Fin (m + 2) × Fin 2 × Fin (m + 1) × Fin 2
      let term : ι → SingularChain U m := fun x ↦
        ((-1 : ℤ) ^ (x.1.val + 1 + x.2.1.val) * (-1 : ℤ) ^ (x.2.2.1.val + 1 + x.2.2.2.val)) •
          Finsupp.single ((c.face x.1 x.2.1).face x.2.2.1 x.2.2.2) 1
      let rev : ι → ι := fun x ↦ if h : x.1.val ≤ x.2.2.1.val then
          (x.2.2.1.succ, x.2.2.2, ⟨x.1.val, Nat.lt_of_le_of_lt h x.2.2.1.isLt⟩, x.2.1)
        else (x.2.2.1.castSucc, x.2.2.2, ⟨x.1.val - 1, by omega⟩, x.2.1)
      have hrev_inv (x : ι) : rev (rev x) = x := by
        dsimp only [rev]; by_cases h₁ : x.1.val ≤ x.2.2.1.val
        · simp only [h₁, ↓reduceDIte]; by_cases h₂ : x.2.2.1.succ.val ≤ x.1.val
          · exfalso; simp only [Fin.val_succ] at h₂; omega
          · simp only [h₂, ↓reduceDIte]; ext <;> simp
        · simp only [h₁, ↓reduceDIte]; by_cases h₂ : x.2.2.1.castSucc.val ≤ x.1.val - 1
          · simp only [h₂, ↓reduceDIte]; ext <;> simp; omega
          · exfalso; simp only [Fin.val_castSucc] at h₂; omega
      have hpair_le (x : ι) (h : x.1.val ≤ x.2.2.1.val) : term x + term (rev x) = 0 := by
        have hface := face_face_swap c x.1 x.2.2.1 x.2.1 x.2.2.2 h
        dsimp only [term, rev]; simp only [h, ↓reduceDIte, ← hface]
        have hexp_val : x.2.2.1.succ.val + 1 + x.2.2.2.val + (x.1.val + 1 + x.2.1.val) =
            x.1.val + 1 + x.2.1.val + (x.2.2.1.val + 1 + x.2.2.2.val) + 1 := by
          simp only [Fin.val_succ]; omega
        have hexp : (-1 : ℤ) ^ (x.2.2.1.succ.val + 1 + x.2.2.2.val) *
              (-1 : ℤ) ^ (x.1.val + 1 + x.2.1.val) = -((-1 : ℤ) ^ (x.1.val + 1 + x.2.1.val) *
              (-1 : ℤ) ^ (x.2.2.1.val + 1 + x.2.2.2.val)) := by
          rw [← pow_add, ← pow_add, hexp_val, pow_succ]; ring
        rw [hexp, neg_smul, add_neg_cancel]
      rw [sum_prod4 term]; refine Finset.sum_involution (fun x _ ↦ rev x) ?_ ?_
        (fun _ _ ↦ Finset.mem_univ _) (fun x _ ↦ hrev_inv x)
      · intro x _; by_cases h : x.1.val ≤ x.2.2.1.val
        · exact hpair_le x h
        · have hle : (rev x).1.val ≤ (rev x).2.2.1.val := by
            simp only [rev, h, ↓reduceDIte, Fin.val_castSucc]; omega
          have hp := hpair_le (rev x) hle; rw [hrev_inv x, add_comm] at hp; exact hp
      · intro x _ _ heq; by_cases h : x.1.val ≤ x.2.2.1.val
        · have h1 := congrArg (fun z : ι ↦ z.1.val) heq
          simp only [rev, h, ↓reduceDIte, Fin.val_succ] at h1; omega
        · have h1 := congrArg (fun z : ι ↦ z.1.val) heq
          simp only [rev, h, ↓reduceDIte, Fin.val_castSucc] at h1; omega

/-- The boundary of the boundary of every singular `k`-chain vanishes: $\partial^2 = 0$. -/
theorem chainBoundary_chainBoundary {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (c : SingularChain U k) : chainBoundary (chainBoundary c) = 0 := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add b _ _ _ _ ih =>
    simp only [map_add, map_zsmul, chainBoundary_single, ih, add_zero, smul_eq_zero]
    exact Or.inr (chainBoundary_blockBoundary_eq_zero b)

end PullbacksAndForms

end Papers.arxiv_2510_00999

end
