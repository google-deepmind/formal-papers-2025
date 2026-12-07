module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel Fadel, Henrique N. Sá Earp, Tomás S. R. Silva, "The exterior derivative and the mean value
equality in \mathbb{R}^n", arXiv:2510.00999v3 (dated 2026-03-24), https://arxiv.org/abs/2510.00999.
Original paper copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_00999.BlocksAndChains

import PaperLib.Analysis.BoxIntegral.Hierarchy
import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity

/-!
# Riemann Integration on Blocks and Chains and Classical $C^1$ Stokes Pullback

This module formalizes Riemann integration of differential forms on Euclidean boxes, singular
$k$-blocks, and singular $k$-chains, boundary integrals and their box-additivity, stability of the
Riemann box integral under boundary modifications, and the classical $C^1$ Stokes theorem for
singular block pullbacks.

## Main declarations

- `BlockFormIntegrable`, `blockFormIntegral`, `SingularBlockIntegrable`, `singularBlockIntegral`,
  `ChainIntegrable`, `chainIntegral`, `boundaryBlockIntegrable`, `boundaryBlockIntegral`: Riemann
  integration on blocks, boundaries, and singular chains.
- `chainIntegral_boundary_eq_boundaryBlockIntegral`: identity
  $\int_{\partial c} \omega = \int_{\partial B} c^* \omega$.
- `hasIntegral_riemann_of_eqOn_Ioo`, `hasIntegral_riemann_split`,
  `boundaryBlockIntegral_boxAdditive`: boundary-modification invariance, hyperplane splitting, and
  box-additivity of boundary integrals.
- `stokes_c1_open_pullback_riemann`, `stokes_c1_pullback_riemann`: classical $C^1$ Stokes theorem
  for open $C^1$ maps and $C^1$ singular blocks.

## Source correspondence

Corresponds to `sections/repercussions-of-trisection-lemma.tex`
(Definition 5, lines 114–122, and Remark 3, lines 123–128)
and `sections/exterior-derivative.tex` (classical $C^1$ Stokes pullback).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Finset
open scoped NNReal ENNReal Topology BoxIntegral Convolution

namespace Papers.arxiv_2510_00999

/-! ### Riemann Block, Boundary, and Chain Integration and Classical $C^1$ Stokes -/

section RiemannIntegration

/-- A top-degree form `ω` is Riemann integrable on `B` if `eucTopFormCoeff ω` is integrable. -/
def BlockFormIntegrable {k : ℕ} (B : BoxIntegral.Box (Fin k))
    (ω : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ) : Prop :=
  BoxIntegral.Integrable B BoxIntegral.IntegrationParams.Riemann
    (eucTopFormCoeff ω) BoxIntegral.BoxAdditiveMap.volume

/-- The Riemann integral of a top-degree form `ω` over a Euclidean `k`-box `B`. -/
def blockFormIntegral {k : ℕ} (B : BoxIntegral.Box (Fin k))
    (ω : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ) : ℝ :=
  BoxIntegral.integral B BoxIntegral.IntegrationParams.Riemann
    (eucTopFormCoeff ω) BoxIntegral.BoxAdditiveMap.volume

/-- Unfolding formula for `BlockFormIntegrable`. -/
theorem blockFormIntegrable_def {k : ℕ} (B : BoxIntegral.Box (Fin k))
    (ω : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ) :
    BlockFormIntegrable B ω ↔ BoxIntegral.Integrable B BoxIntegral.IntegrationParams.Riemann
      (eucTopFormCoeff ω) BoxIntegral.BoxAdditiveMap.volume := Iff.rfl

/-- Unfolding formula for `blockFormIntegral`. -/
theorem blockFormIntegral_def {k : ℕ} (B : BoxIntegral.Box (Fin k))
    (ω : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ) :
    blockFormIntegral B ω = BoxIntegral.integral B BoxIntegral.IntegrationParams.Riemann
      (eucTopFormCoeff ω) BoxIntegral.BoxAdditiveMap.volume := by rfl

/-- A continuous top-degree form on `boxIccEuc B` is Riemann integrable on `B`. -/
theorem blockFormIntegrable_of_continuousOn {k : ℕ} {B : BoxIntegral.Box (Fin k)}
    {ω : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ}
    (hω : ContinuousOn ω (boxIccEuc B)) : BlockFormIntegrable B ω :=
  BoxIntegral.integrable_of_continuousOn BoxIntegral.IntegrationParams.Riemann
    (continuousOn_eucTopFormCoeff (boxIccEuc_def B ▸ hω)) volume

/-- Congruence of `BlockFormIntegrable` and `blockFormIntegral` on `boxIccEuc B`. -/
theorem blockFormIntegral_congr {k : ℕ} {B : BoxIntegral.Box (Fin k)}
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ}
    (hEq : EqOn ω₁ ω₂ (boxIccEuc B)) : (BlockFormIntegrable B ω₁ ↔ BlockFormIntegrable B ω₂) ∧
      blockFormIntegral B ω₁ = blockFormIntegral B ω₂ := by
  have hc : EqOn (eucTopFormCoeff ω₁) (eucTopFormCoeff ω₂) (BoxIntegral.Box.Icc B) :=
    fun x hx ↦ by
      simp only [eucTopFormCoeff_apply, hEq (x := WithLp.toLp 2 x) (toLp_mem_boxIccEuc_iff.mpr hx)]
  have hi (y : ℝ) : BoxIntegral.HasIntegral B BoxIntegral.IntegrationParams.Riemann
      (eucTopFormCoeff ω₁) BoxIntegral.BoxAdditiveMap.volume y ↔
      BoxIntegral.HasIntegral B BoxIntegral.IntegrationParams.Riemann
        (eucTopFormCoeff ω₂) BoxIntegral.BoxAdditiveMap.volume y :=
    BoxIntegral.hasIntegral_congr B BoxIntegral.IntegrationParams.Riemann hc (fun _ _ ↦ rfl) y
  refine ⟨⟨fun ⟨y, hy⟩ ↦ ⟨y, (hi y).mp hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, (hi y).mpr hy⟩⟩, ?_⟩
  by_cases h₁ : BlockFormIntegrable B ω₁
  · exact h₁.hasIntegral.integral_eq.trans ((hi _).mp h₁.hasIntegral).integral_eq.symm
  · have h₂ : ¬ BlockFormIntegrable B ω₂ := fun ⟨y, hy⟩ ↦ h₁ ⟨y, (hi y).mpr hy⟩
    unfold BlockFormIntegrable at h₁ h₂
    simp only [blockFormIntegral, BoxIntegral.integral, dite_eq_right h₁, dite_eq_right h₂]

/-- A `k`-form `ω` is Riemann integrable over `c` if its within-box pullback is integrable. -/
def SingularBlockIntegrable {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (c : SingularBlock U k)
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) : Prop :=
  BlockFormIntegrable c.box (formPullbackWithin (boxIccEuc c.box) c.toFun ω)

/-- The Riemann integral of a `k`-form `ω` over a singular `k`-block `c`. -/
def singularBlockIntegral {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (c : SingularBlock U k)
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) : ℝ :=
  blockFormIntegral c.box (formPullbackWithin (boxIccEuc c.box) c.toFun ω)

/-- A `k`-form `ω` is Riemann integrable over `c` if it is integrable over every block in `c`. -/
def ChainIntegrable {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (c : SingularChain U k)
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) : Prop :=
  ∀ b ∈ c.support, SingularBlockIntegrable b ω

/-- The Riemann integral of a `k`-form `ω` over a singular `k`-chain `c`. -/
def chainIntegral {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (c : SingularChain U k)
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) : ℝ :=
  c.sum fun b m ↦ (m : ℝ) * singularBlockIntegral b ω

@[simp] theorem chainIntegral_zero {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :
    chainIntegral (0 : SingularChain U k) ω = 0 := by simp [chainIntegral]

@[simp] theorem chainIntegral_single {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (b : SingularBlock U k) (m : ℤ)
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :
    chainIntegral (Finsupp.single b m) ω = (m : ℝ) * singularBlockIntegral b ω := by
  classical
  exact Finsupp.sum_single_index (a := b) (b := m)
    (h := fun b' (m' : ℤ) ↦ (m' : ℝ) * singularBlockIntegral b' ω) (by simp)

/-- Additivity of `chainIntegral` in the singular chain argument. -/
theorem chainIntegral_add {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (c₁ c₂ : SingularChain U k)
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :
    chainIntegral (c₁ + c₂) ω = chainIntegral c₁ ω + chainIntegral c₂ ω := by
  classical simp only [chainIntegral]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])

/-- Integer-linear homogeneity of `chainIntegral` in the singular chain argument. -/
theorem chainIntegral_zsmul {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (a : ℤ)
    (c : SingularChain U k)
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :
    chainIntegral (a • c) ω = (a : ℝ) * chainIntegral c ω := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add _ _ _ _ _ ih =>
    rw [smul_add, chainIntegral_add, chainIntegral_add, Finsupp.smul_single, smul_eq_mul,
      chainIntegral_single, chainIntegral_single, ih]; push_cast; ring

/-- Finite-sum linearity of `chainIntegral` in the singular chain argument. -/
theorem chainIntegral_sum {α : Type*} {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (s : Finset α) (f : α → SingularChain U k)
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :
    chainIntegral (∑ i ∈ s, f i) ω = ∑ i ∈ s, chainIntegral (f i) ω := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, chainIntegral_add, ih]

/-- A `k`-form `ω` is boundary-integrable on `B` if its pullback to every face is integrable. -/
def boundaryBlockIntegrable {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    (ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ) :
    Prop := ∀ (i : Fin (k + 1)) (j : Fin 2),
  BlockFormIntegrable (B.face i) (formPullback (faceInsertionMap B i j) ω)

/-- The signed boundary integral of a `k`-form `ω` over the faces of a `(k + 1)`-box `B`. -/
def boundaryBlockIntegral {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    (ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ) :
    ℝ := ∑ i : Fin (k + 1), ∑ j : Fin 2, ((-1 : ℝ) ^ (i.val + 1 + j.val)) *
  blockFormIntegral (B.face i) (formPullback (faceInsertionMap B i j) ω)

/-- A `k`-form continuous on `boxIccEuc B` is boundary-integrable on `B`. -/
theorem boundaryBlockIntegrable_of_continuousOn {k : ℕ} {B : BoxIntegral.Box (Fin (k + 1))}
    {ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (hω : ContinuousOn ω (boxIccEuc B)) : boundaryBlockIntegrable B ω := fun i j ↦
  blockFormIntegrable_of_continuousOn <| continuousOn_formPullback hω
    (mapsTo_faceInsertionMap B i j)
    (contDiff_faceInsertionMap (r := 1) B i j).continuous.continuousOn
    ((contDiff_faceInsertionMap (r := 1) B i j).continuous_fderiv one_ne_zero).continuousOn

/-- Congruence of `boundaryBlockIntegrable` and `boundaryBlockIntegral` on `boxIccEuc B`. -/
theorem boundaryBlockIntegral_congr {k : ℕ} {B : BoxIntegral.Box (Fin (k + 1))}
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (hEq : EqOn ω₁ ω₂ (boxIccEuc B)) : (boundaryBlockIntegrable B ω₁ ↔
      boundaryBlockIntegrable B ω₂) ∧ boundaryBlockIntegral B ω₁ = boundaryBlockIntegral B ω₂ := by
  have hface (i : Fin (k + 1)) (j : Fin 2) : EqOn (formPullback (faceInsertionMap B i j) ω₁)
      (formPullback (faceInsertionMap B i j) ω₂) (boxIccEuc (B.face i)) :=
    fun _ ht ↦ by simp only [formPullback_def, hEq (mapsTo_faceInsertionMap B i j ht)]
  refine ⟨forall₂_congr fun i j ↦ (blockFormIntegral_congr (hface i j)).1,
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_⟩
  rw [(blockFormIntegral_congr (hface i j)).2]

private lemma formPullbackWithin_face_eq {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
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

/-- The Riemann integral of `ω` over `blockBoundary c` equals `boundaryBlockIntegral` of the
within-box pullback `formPullbackWithin (boxIccEuc c.box) c.toFun ω`. -/
theorem chainIntegral_boundary_eq_boundaryBlockIntegral {n k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (c : SingularBlock U (k + 1))
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (h : boundaryBlockIntegrable c.box (formPullbackWithin (boxIccEuc c.box) c.toFun ω)) :
    ChainIntegrable (blockBoundary c) ω ∧ chainIntegral (blockBoundary c) ω =
      boundaryBlockIntegral c.box (formPullbackWithin (boxIccEuc c.box) c.toFun ω) := by
  classical
  have hface_int (i : Fin (k + 1)) (j : Fin 2) : SingularBlockIntegrable (c.face i j) ω ∧
      singularBlockIntegral (c.face i j) ω = blockFormIntegral (c.box.face i)
        (formPullback (faceInsertionMap c.box i j)
          (formPullbackWithin (boxIccEuc c.box) c.toFun ω)) := by
    have hc := blockFormIntegral_congr (formPullbackWithin_face_eq c i j ω)
    exact ⟨by rw [SingularBlockIntegrable, SingularBlock.face_box]; exact hc.1.mpr (h i j),
      by rw [singularBlockIntegral, SingularBlock.face_box]; exact hc.2⟩
  refine ⟨fun b hb ↦ ?_, ?_⟩
  · have hne : (Finsupp.applyAddHom b) (blockBoundary c) ≠ 0 := Finsupp.mem_support_iff.mp hb
    rw [blockBoundary_succ, map_sum] at hne
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne; rw [map_sum] at hi
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    have heq : b = c.face i j := by
      by_contra hne'
      simp only [Finsupp.applyAddHom_apply, Finsupp.smul_single, smul_eq_mul, mul_one] at hj
      exact absurd (Finsupp.single_eq_of_ne hne') hj
    exact heq ▸ (hface_int i j).1
  · rw [blockBoundary_succ, chainIntegral_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [chainIntegral_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [chainIntegral_zsmul, chainIntegral_single, (hface_int i j).2]; simp

/-- Modifying a Riemann-integrable function on `Box.Icc B \ Box.Ioo B` while keeping it bounded
on `Box.Icc B` preserves its Riemann box integral. -/
theorem hasIntegral_riemann_of_eqOn_Ioo {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B : BoxIntegral.Box ι} {f g : (ι → ℝ) → E} {Y : E}
    (hf : BoxIntegral.HasIntegral B BoxIntegral.IntegrationParams.Riemann f
      BoxIntegral.BoxAdditiveMap.volume Y) (hfg : EqOn f g (BoxIntegral.Box.Ioo B))
    (hgb : ∃ C : ℝ, ∀ x ∈ BoxIntegral.Box.Icc B, ‖g x‖ ≤ C) :
    BoxIntegral.HasIntegral B BoxIntegral.IntegrationParams.Riemann g
      BoxIntegral.BoxAdditiveMap.volume Y := by
  classical
  obtain ⟨Cf, hCf0, hCf⟩ := hf.integrable.bddAbove_norm_Icc_of_riemann
  obtain ⟨Cg, hCg⟩ := hgb
  let M : ℝ := Cf + max Cg 0 + 1; have hM : 0 < M := by positivity
  have hbound : ∀ x ∈ BoxIntegral.Box.Icc B, ‖(g - f) x‖ ≤ M := fun x hx ↦
    (norm_sub_le _ _).trans (add_le_add ((hCg x hx).trans (le_max_left _ _)) (hCf x hx) |>.trans
      (by dsimp [M]; linarith))
  have hzero : BoxIntegral.HasIntegral B BoxIntegral.IntegrationParams.Riemann (g - f)
      BoxIntegral.BoxAdditiveMap.volume 0 := by
    rw [BoxIntegral.hasIntegral_iff]; intro ε hε
    let D : Set (ι → ℝ) := BoxIntegral.Box.Icc B \ BoxIntegral.Box.Ioo B
    have hD_null : (volume : Measure (ι → ℝ)) D = 0 := (ae_eq_set.mp B.Ioo_ae_eq_Icc).2
    let η : ℝ := ε / M; have hη : 0 < η := div_pos hε hM
    obtain ⟨U, hDU, hU_open, hU_vol⟩ := D.exists_isOpen_lt_add (μ := (volume : Measure (ι → ℝ)))
      (by simp [hD_null]) (ENNReal.ofReal_pos.mpr hη).ne'
    rw [hD_null, zero_add] at hU_vol
    obtain ⟨δ, hδ, hthick⟩ := (B.isCompact_Icc.diff
      (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo)).exists_thickening_subset_open hU_open hDU
    refine ⟨fun _ _ ↦ ⟨δ / 2, half_pos hδ⟩, fun _ _ _ ↦ rfl, fun c π hπ _ ↦ ?_⟩
    rw [dist_zero_right]; let S := π.boxes.filter fun J ↦ π.tag J ∉ BoxIntegral.Box.Ioo B
    have hsum_eq : BoxIntegral.integralSum (g - f) BoxIntegral.BoxAdditiveMap.volume π =
        ∑ J ∈ S, (volume : Measure (ι → ℝ)).real (J : Set (ι → ℝ)) • (g - f) (π.tag J) := by
      rw [BoxIntegral.integralSum, ← Finset.sum_filter_add_sum_filter_not π.boxes
        (fun J ↦ π.tag J ∉ BoxIntegral.Box.Ioo B)]
      have hvan : (∑ J ∈ π.boxes.filter (fun J ↦ ¬ π.tag J ∉ BoxIntegral.Box.Ioo B),
          BoxIntegral.BoxAdditiveMap.volume J ((g - f) (π.tag J))) = 0 :=
        Finset.sum_eq_zero fun J hJ ↦ by
          have hmem : π.tag J ∈ BoxIntegral.Box.Ioo B := by simpa using (Finset.mem_filter.mp hJ).2
          simp [Pi.sub_apply, (hfg hmem).symm]
      rw [hvan, add_zero]; rfl
    have hsub_U : ⋃ J ∈ S, (J : Set (ι → ℝ)) ⊆ U := fun y hy ↦ by
      obtain ⟨J, hJS, hyJ⟩ := mem_iUnion₂.mp hy
      exact hthick (Metric.mem_thickening_iff.mpr ⟨π.tag J, ⟨π.tag_mem_Icc J,
        (Finset.mem_filter.mp hJS).2⟩, (hπ.isSubordinate J (Finset.filter_subset _ _ hJS)
          (BoxIntegral.Box.coe_subset_Icc hyJ)).trans_lt (half_lt_self hδ)⟩)
    have hvol_le : (∑ J ∈ S, (volume : Measure (ι → ℝ)).real (J : Set (ι → ℝ))) ≤ η := by
      have hdisj : Set.Pairwise (S : Set (BoxIntegral.Box ι))
          fun J₁ J₂ ↦ Disjoint (J₁ : Set (ι → ℝ)) J₂ := fun J₁ h₁ J₂ h₂ hne ↦
        π.pairwiseDisjoint (Finset.filter_subset _ _ h₁) (Finset.filter_subset _ _ h₂) hne
      have hsum_toReal : (∑ J ∈ S, (volume : Measure (ι → ℝ)).real (J : Set (ι → ℝ))) =
          (volume : Measure (ι → ℝ)).real (⋃ J ∈ S, (J : Set (ι → ℝ))) := by
        simp only [measureReal_def, measure_biUnion_finset hdisj fun J _ ↦ J.measurableSet_coe]
        exact (ENNReal.toReal_sum fun J _ ↦
          ((BoxIntegral.Box.measure_coe_lt_top _ _).trans_le le_top).ne).symm
      rw [hsum_toReal]
      exact (measureReal_mono hsub_U (hU_vol.trans ENNReal.ofReal_lt_top).ne).trans
        (by rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hη.le hU_vol.le)
    rw [hsum_eq]
    calc ‖∑ J ∈ S, (volume : Measure (ι → ℝ)).real (J : Set (ι → ℝ)) • (g - f) (π.tag J)‖
        ≤ ∑ J ∈ S, (volume : Measure (ι → ℝ)).real (J : Set (ι → ℝ)) * M :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg measureReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hbound _ (π.tag_mem_Icc J)) measureReal_nonneg)
      _ = (∑ J ∈ S, (volume : Measure (ι → ℝ)).real (J : Set (ι → ℝ))) * M :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ η * M := mul_le_mul_of_nonneg_right hvol_le hM.le
      _ = ε := div_mul_cancel₀ ε hM.ne'
  simpa only [add_sub_cancel, add_zero] using hf.add hzero

private def splitBoxL {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1))) (i : Fin (k + 1)) {x : ℝ}
    (hx : x ∈ Set.Ioo (B.lower i) (B.upper i)) : BoxIntegral.Box (Fin (k + 1)) :=
  ⟨B.lower, Function.update B.upper i x, (Function.forall_update_iff B.upper fun _ y ↦
    B.lower _ < y).2 ⟨hx.1, fun _ _ ↦ B.lower_lt_upper _⟩⟩

private def splitBoxU {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1))) (i : Fin (k + 1)) {x : ℝ}
    (hx : x ∈ Set.Ioo (B.lower i) (B.upper i)) : BoxIntegral.Box (Fin (k + 1)) :=
  ⟨Function.update B.lower i x, B.upper, (Function.forall_update_iff B.lower fun _ y ↦
    y < B.upper _).2 ⟨hx.2, fun _ _ ↦ B.lower_lt_upper _⟩⟩

/-- Splitting a Riemann-integrable box integral along an interior hyperplane `y i = x`. -/
theorem hasIntegral_riemann_split {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {B : BoxIntegral.Box (Fin (k + 1))} {f : (Fin (k + 1) → ℝ) → E} {Y : E}
    (hf : BoxIntegral.HasIntegral B BoxIntegral.IntegrationParams.Riemann f
      BoxIntegral.BoxAdditiveMap.volume Y)
    (i : Fin (k + 1)) {x : ℝ} (hx : x ∈ Set.Ioo (B.lower i) (B.upper i)) :
    ∃ (B₁ B₂ : BoxIntegral.Box (Fin (k + 1))),
      (B₁ : WithBot (BoxIntegral.Box (Fin (k + 1)))) = B.splitLower i x ∧
      (B₂ : WithBot (BoxIntegral.Box (Fin (k + 1)))) = B.splitUpper i x ∧
      BoxIntegral.Integrable B₁ BoxIntegral.IntegrationParams.Riemann f
        BoxIntegral.BoxAdditiveMap.volume ∧
      BoxIntegral.Integrable B₂ BoxIntegral.IntegrationParams.Riemann f
        BoxIntegral.BoxAdditiveMap.volume ∧
      BoxIntegral.integral B₁ BoxIntegral.IntegrationParams.Riemann f
          BoxIntegral.BoxAdditiveMap.volume +
        BoxIntegral.integral B₂ BoxIntegral.IntegrationParams.Riemann f
          BoxIntegral.BoxAdditiveMap.volume = Y := by
  let B₁ := splitBoxL B i hx; let B₂ := splitBoxU B i hx
  have hB₁ : (B₁ : WithBot (BoxIntegral.Box (Fin (k + 1)))) = B.splitLower i x :=
    (BoxIntegral.Box.splitLower_def hx _).symm
  have hB₂ : (B₂ : WithBot (BoxIntegral.Box (Fin (k + 1)))) = B.splitUpper i x :=
    (BoxIntegral.Box.splitUpper_def hx _).symm
  have hle₁ : B₁ ≤ B := BoxIntegral.Box.le_iff_bounds.mpr
    ⟨le_rfl, fun j ↦ by by_cases hj : j = i <;> simp [B₁, splitBoxL, hj, hx.2.le]⟩
  have hle₂ : B₂ ≤ B := BoxIntegral.Box.le_iff_bounds.mpr
    ⟨fun j ↦ by by_cases hj : j = i <;> simp [B₂, splitBoxU, hj, hx.1.le], le_rfl⟩
  have hsplit := hf.integrable.toBoxAdditive.map_split_add le_rfl i x
  simp only [BoxIntegral.Integrable.toBoxAdditive_apply, ← hB₁, ← hB₂, Option.elim',
    hf.integral_eq] at hsplit
  exact ⟨B₁, B₂, hB₁, hB₂, hf.integrable.to_subbox hle₁, hf.integrable.to_subbox hle₂, hsplit⟩

private lemma boundaryBlockIntegral_split_add {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    (i : Fin (k + 1)) {x : ℝ} (hx : x ∈ Set.Ioo (B.lower i) (B.upper i))
    {ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (hω : boundaryBlockIntegrable B ω) :
    (B.splitLower i x).elim' 0 (fun J ↦ boundaryBlockIntegral J ω) +
      (B.splitUpper i x).elim' 0 (fun J ↦ boundaryBlockIntegral J ω) =
        boundaryBlockIntegral B ω := by
  let B₁ := splitBoxL B i hx; let B₂ := splitBoxU B i hx
  rw [BoxIntegral.Box.splitLower_def hx _, BoxIntegral.Box.splitUpper_def hx _]
  change boundaryBlockIntegral B₁ ω + boundaryBlockIntegral B₂ ω = boundaryBlockIntegral B ω
  simp only [boundaryBlockIntegral]; simp_rw [Fin.sum_univ_succAbove _ i]
  have hmid : (∑ j : Fin 2, (-1 : ℝ) ^ (i.val + 1 + j.val) *
        blockFormIntegral (B₁.face i) (formPullback (faceInsertionMap B₁ i j) ω) +
      ∑ j : Fin 2, (-1 : ℝ) ^ (i.val + 1 + j.val) *
        blockFormIntegral (B₂.face i) (formPullback (faceInsertionMap B₂ i j) ω)) =
      ∑ j : Fin 2, (-1 : ℝ) ^ (i.val + 1 + j.val) *
        blockFormIntegral (B.face i) (formPullback (faceInsertionMap B i j) ω) := by
    have hf₁ : B₁.face i = B.face i := by ext y; simp [B₁, splitBoxL, BoxIntegral.Box.face]
    have hf₂ : B₂.face i = B.face i := by ext y; simp [B₂, splitBoxU, BoxIntegral.Box.face]
    have hm12 : faceInsertionMap B₁ i 1 = faceInsertionMap B₂ i 0 := by
      ext t m; simp [faceInsertionMap_def, B₁, B₂, splitBoxL, splitBoxU]
    have hm10 : faceInsertionMap B₁ i 0 = faceInsertionMap B i 0 := by
      ext t m; simp [faceInsertionMap_def, B₁, splitBoxL]
    have hm21 : faceInsertionMap B₂ i 1 = faceInsertionMap B i 1 := by
      ext t m; simp [faceInsertionMap_def, B₂, splitBoxU]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero, hf₁, hf₂, hm10, hm21, hm12]
    have hsign : (-1 : ℝ) ^ (i.val + 1 + 1) + (-1 : ℝ) ^ (i.val + 1) = 0 := by rw [pow_succ]; ring
    linear_combination hsign *
      blockFormIntegral (B.face i) (formPullback (faceInsertionMap B₂ i 0) ω)
  have hrest : (∑ r : Fin k, (∑ j : Fin 2, (-1 : ℝ) ^ ((i.succAbove r).val + 1 + j.val) *
        blockFormIntegral (B₁.face (i.succAbove r))
          (formPullback (faceInsertionMap B₁ (i.succAbove r) j) ω) +
      ∑ j : Fin 2, (-1 : ℝ) ^ ((i.succAbove r).val + 1 + j.val) *
        blockFormIntegral (B₂.face (i.succAbove r))
          (formPullback (faceInsertionMap B₂ (i.succAbove r) j) ω))) =
      ∑ r : Fin k, ∑ j : Fin 2, (-1 : ℝ) ^ ((i.succAbove r).val + 1 + j.val) *
        blockFormIntegral (B.face (i.succAbove r))
          (formPullback (faceInsertionMap B (i.succAbove r) j) ω) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_; cases k with
    | zero => exact r.elim0
    | succ k' =>
      let m := i.succAbove r; have hne : m ≠ i := Fin.succAbove_ne i r
      obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hne.symm
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfi : ∀ (B' : BoxIntegral.Box (Fin (k' + 2))), B'.lower m = B.lower m →
          B'.upper m = B.upper m → faceInsertionMap B' m j = faceInsertionMap B m j :=
        fun B' hlo hup ↦ by ext t q; simp [faceInsertionMap_def, hlo, hup]
      have hm1 := hfi B₁ rfl (by simp [B₁, splitBoxL, hne])
      have hm2 := hfi B₂ (by simp [B₂, splitBoxU, hne]) rfl
      have hxs : x ∈ Set.Ioo ((B.face m).lower s) ((B.face m).upper s) := by
        simpa [BoxIntegral.Box.face, hs] using hx
      obtain ⟨F₁, F₂, hF₁, hF₂, _, _, hsplit⟩ :=
        hasIntegral_riemann_split (hω m j).hasIntegral s hxs
      have hF₁_eq : B₁.face m = F₁ := by
        rw [← WithBot.coe_inj, hF₁, BoxIntegral.Box.splitLower_def hxs]
        exact congrArg WithBot.some (BoxIntegral.Box.ext fun y ↦ by simp [B₁, splitBoxL,
          BoxIntegral.Box.face, Function.update_comp_eq_of_injective _
            (Fin.strictMono_succAbove m).injective s x, ← hs])
      have hF₂_eq : B₂.face m = F₂ := by
        rw [← WithBot.coe_inj, hF₂, BoxIntegral.Box.splitUpper_def hxs]
        exact congrArg WithBot.some (BoxIntegral.Box.ext fun y ↦ by simp [B₂, splitBoxU,
          BoxIntegral.Box.face, Function.update_comp_eq_of_injective _
            (Fin.strictMono_succAbove m).injective s x, ← hs])
      simp only [← blockFormIntegral_def] at hsplit
      rw [hm1, hm2, hF₁_eq, hF₂_eq, ← mul_add, hsplit]
  rw [add_add_add_comm]; congr 1; rw [← Finset.sum_add_distrib]; exact hrest

/-- The bundled box-additive map extending `J ↦ boundaryBlockIntegral J ω` on `J ≤ I₀`. -/
def boundaryBlockAdditive {k : ℕ} {I₀ : BoxIntegral.Box (Fin (k + 1))}
    {ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (hω : ∀ J ≤ I₀, boundaryBlockIntegrable J ω) : Fin (k + 1) →ᵇᵃ[I₀] ℝ :=
  BoxIntegral.BoxAdditiveMap.ofMapSplitAdd (fun J ↦ boundaryBlockIntegral J ω) I₀
    fun J hJ _ _ hx ↦ boundaryBlockIntegral_split_add J _ hx (hω J (WithTop.coe_le_coe.mp hJ))

@[simp] theorem boundaryBlockAdditive_apply {k : ℕ} {I₀ : BoxIntegral.Box (Fin (k + 1))}
    {ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (hω : ∀ J ≤ I₀, boundaryBlockIntegrable J ω) (J : BoxIntegral.Box (Fin (k + 1))) :
    boundaryBlockAdditive hω J = boundaryBlockIntegral J ω := by rfl

/-- Box-additivity of `boundaryBlockIntegral` over any partition `π` of `I₀`. -/
theorem boundaryBlockIntegral_boxAdditive {k : ℕ} {I₀ : BoxIntegral.Box (Fin (k + 1))}
    {ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (hω : ∀ J ≤ I₀, boundaryBlockIntegrable J ω) {π : BoxIntegral.Prepartition I₀}
    (hπ : π.IsPartition) : boundaryBlockIntegral I₀ ω = ∑ J ∈ π.boxes, boundaryBlockIntegral J ω :=
  ((boundaryBlockAdditive hω).sum_partition_boxes le_rfl hπ).symm

private lemma stokes_c1_box_riemann {k : ℕ} {V : Set (EuclideanSpace ℝ (Fin (k + 1)))}
    (hV : IsOpen V) {B : BoxIntegral.Box (Fin (k + 1))} (hBV : boxIccEuc B ⊆ V)
    {η : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (hη : ContDiffOn ℝ 1 η V) : BlockFormIntegrable B (extDeriv η) ∧ boundaryBlockIntegrable B η ∧
      boundaryBlockIntegral B η = blockFormIntegral B (extDeriv η) := by
  have hdη_cont : ContinuousOn (extDeriv η) (boxIccEuc B) := fun z hz ↦
    ((TauCeti.contDiffAt_extDeriv (hη.contDiffAt (hV.mem_nhds (hBV hz))) (r := 0)
      (by simp)).continuousAt).continuousWithinAt
  have hB_int := blockFormIntegrable_of_continuousOn hdη_cont
  have hface_int := boundaryBlockIntegrable_of_continuousOn (hη.continuousOn.mono hBV)
  refine ⟨hB_int, hface_int, ?_⟩
  let e := EuclideanSpace.basisFun (Fin (k + 1)) ℝ
  let F : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ := fun x i ↦
    (-1 : ℝ) ^ i.val * η (WithLp.toLp 2 x) (i.removeNth e)
  let eqE := (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm.toContinuousLinearMap
  let F' : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) := fun x ↦
    ContinuousLinearMap.pi fun (i : Fin (k + 1)) ↦ ((-1 : ℝ) ^ i.val) •
      ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin (k + 1))) ℝ
        (i.removeNth e)).comp ((fderiv ℝ η (WithLp.toLp 2 x)).comp eqE))
  have hF_deriv : ∀ x ∈ BoxIntegral.Box.Icc B,
      HasFDerivWithinAt F (F' x) (BoxIntegral.Box.Icc B) x := fun x hx ↦ by
    have hxB : WithLp.toLp 2 x ∈ boxIccEuc B := toLp_mem_boxIccEuc_iff.mpr hx
    have hη_diff :=
      (hη.differentiableOn one_ne_zero _ (hBV hxB)).differentiableAt (hV.mem_nhds (hBV hxB))
    exact (hasFDerivAt_pi.mpr fun (i : Fin (k + 1)) ↦ (((ContinuousAlternatingMap.apply ℝ
      (EuclideanSpace ℝ (Fin (k + 1))) ℝ (i.removeNth e)).hasFDerivAt.comp x
        (hη_diff.hasFDerivAt.comp x eqE.hasFDerivAt)).const_smul
          ((-1 : ℝ) ^ i.val))).hasFDerivWithinAt
  have hdiv := BoxIntegral.hasIntegral_GP_divergence_of_forall_hasDerivWithinAt B F F' ∅
    countable_empty (fun _ hx ↦ False.elim hx) fun x hx ↦ hF_deriv x hx.1
  have hdiv_eq : EqOn (fun x ↦ ∑ i, F' x (Pi.single i 1) i) (eucTopFormCoeff (extDeriv η))
      (BoxIntegral.Box.Icc B) := fun x hx ↦ by
    have hxB : WithLp.toLp 2 x ∈ boxIccEuc B := toLp_mem_boxIccEuc_iff.mpr hx
    have hη_diff :=
      (hη.differentiableOn one_ne_zero _ (hBV hxB)).differentiableAt (hV.mem_nhds (hBV hxB))
    have heq_single (i : Fin (k + 1)) : eqE (Pi.single i 1) = e i := by
      ext m; simp [eqE, e, EuclideanSpace.basisFun_apply]
    simp only [F', ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousAlternatingMap.apply_apply, heq_single, smul_eq_mul]
    rw [eucTopFormCoeff_apply, extDeriv_apply hη_diff e]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_continuousAlternatingMap_apply_const_apply hη_diff, zsmul_eq_mul]; push_cast; rfl
  have hvol_eq := (hB_int.hasIntegral.mono BoxIntegral.IntegrationParams.gp_le).unique
    ((BoxIntegral.hasIntegral_congr B BoxIntegral.IntegrationParams.GP hdiv_eq (fun _ _ ↦ rfl) _).mp
      hdiv)
  rw [blockFormIntegral_def, hvol_eq, boundaryBlockIntegral]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hface_eq (j : Fin 2) : EqOn (fun y ↦ F (i.insertNth (if j = 0 then B.lower i else B.upper i)
      y) i) (fun y ↦ (-1 : ℝ) ^ i.val * eucTopFormCoeff (formPullback (faceInsertionMap B i j) η)
        y) (BoxIntegral.Box.Icc (B.face i)) := fun y _ ↦ by
    simp only [F, eucTopFormCoeff_apply, formPullback_apply, faceInsertionMap_def]; congr 2; ext r
    rw [(hasFDerivAt_faceInsertionMap B i j (WithLp.toLp 2 y)).fderiv, faceInsertionDeriv_basisFun]
    rfl
  have hF_gp (j : Fin 2) : BoxIntegral.integral (B.face i) BoxIntegral.IntegrationParams.GP
        (fun y ↦ F (i.insertNth (if j = 0 then B.lower i else B.upper i) y) i)
        BoxIntegral.BoxAdditiveMap.volume =
      (-1 : ℝ) ^ i.val * blockFormIntegral (B.face i) (formPullback (faceInsertionMap B i j) η) :=
    by
    have hri := ((hface_int i j).hasIntegral.smul ((-1 : ℝ) ^ i.val)).mono
      BoxIntegral.IntegrationParams.gp_le
    simpa [blockFormIntegral_def, smul_eq_mul] using ((BoxIntegral.hasIntegral_congr (B.face i)
      BoxIntegral.IntegrationParams.GP (hface_eq j) (fun _ _ ↦ rfl) _).mpr hri).integral_eq
  have h1 := hF_gp 1; have h0 := hF_gp 0; simp only [one_ne_zero, ↓reduceIte] at h1 h0
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero]
  rw [h1, h0, show (-1 : ℝ) ^ (i.val + 1) = -((-1 : ℝ) ^ i.val) by rw [pow_succ]; ring,
    show (-1 : ℝ) ^ (i.val + 1 + 1) = (-1 : ℝ) ^ i.val by rw [pow_succ, pow_succ]; ring]; ring

private lemma exists_smooth_approx_c1 {d n : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hg : ContDiff ℝ 1 g)
    (hg_cs : HasCompactSupport g) (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) :
    ∃ gSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n),
      (∀ m, ContDiff ℝ (⊤ : ℕ∞) (gSeq m)) ∧ TendstoUniformlyOn gSeq g atTop K ∧
      TendstoUniformlyOn (fun m ↦ fderiv ℝ (gSeq m)) (fderiv ℝ g) atTop K := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
  let ψ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun m ↦
    { rIn := 1 / (2 * ((m : ℝ) + 1)), rOut := 1 / ((m : ℝ) + 1), rIn_pos := by positivity
      rIn_lt_rOut := by gcongr; linarith [show (0 : ℝ) < (m : ℝ) + 1 by positivity] }
  let gSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) :=
    fun m ↦ (ψ m).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g
  have hpre : (ContinuousLinearMap.lsmul ℝ ℝ :
        ℝ →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
          (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n))) =
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)).precompR (EuclideanSpace ℝ (Fin d)) := by ext c A v; rfl
  have hconv_unif {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
      {h : EuclideanSpace ℝ (Fin d) → H} (hh : Continuous h) : TendstoUniformlyOn
        (fun m ↦ (ψ m).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] h) h atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨δ, hδ, hδ_u⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.cthickening.uniformContinuousOn_of_continuous hh.continuousOn) (ε / 2) (half_pos hε)
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (lt_min one_pos hδ)
    refine Filter.eventually_atTop.mpr ⟨M, fun m hm x hx ↦ ?_⟩
    have hm_rOut : (ψ m).rOut < min 1 δ :=
      (by gcongr : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1)).trans_lt hM
    have hdist := (ψ m).dist_normed_convolution_le (μ := μ) hh.aestronglyMeasurable fun y hy ↦
      (hδ_u y (mem_cthickening_of_dist_le _ x _ _ hx ((Metric.mem_ball.mp hy).trans hm_rOut
        |>.trans_le (min_le_left _ _)).le) x (self_subset_cthickening _ hx)
        ((Metric.mem_ball.mp hy).trans hm_rOut |>.trans_le (min_le_right _ _))).le
    rw [dist_comm]; exact hdist.trans_lt (half_lt_self hε)
  refine ⟨gSeq, fun m ↦ (ψ m).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ψ m).contDiff_normed hg.continuous.locallyIntegrable,
    hconv_unif hg.continuous, ?_⟩
  convert hconv_unif (hg.continuous_fderiv one_ne_zero) using 1; funext m x
  have hfd := (hg_cs.hasFDerivAt_convolution_right (μ := μ) (ContinuousLinearMap.lsmul ℝ ℝ)
    ((ψ m).continuous_normed (μ := μ)).locallyIntegrable hg x).fderiv
  rwa [← hpre] at hfd

private lemma norm_compContinuousLinearMap_sub_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}
    (A : F [⋀^Fin r]→L[ℝ] ℝ) (L₁ L₂ : E →L[ℝ] F) :
    ‖A.compContinuousLinearMap L₁ - A.compContinuousLinearMap L₂‖ ≤
      ‖A‖ * r * (max ‖L₁‖ ‖L₂‖) ^ (r - 1) * ‖L₁ - L₂‖ := by
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  refine (A.toAlternatingMap.norm_image_sub_le_of_bound' (norm_nonneg A)
    (fun m ↦ A.le_opNorm m) (fun i ↦ L₁ (v i)) (fun i ↦ L₂ (v i))).trans ?_
  have hterm (i : Fin r) : (∏ j : Fin r, if j = i then ‖L₁ (v i) - L₂ (v i)‖ else
      max ‖L₁ (v j)‖ ‖L₂ (v j)‖) ≤ ((max ‖L₁‖ ‖L₂‖) ^ (r - 1) * ‖L₁ - L₂‖) * ∏ j, ‖v j‖ := by
    have hprod_le : (∏ j : Fin r, if j = i then ‖L₁ (v i) - L₂ (v i)‖ else
        max ‖L₁ (v j)‖ ‖L₂ (v j)‖) ≤
        ∏ j : Fin r, (if j = i then ‖L₁ - L₂‖ * ‖v j‖ else max ‖L₁‖ ‖L₂‖ * ‖v j‖) := by
      gcongr with j; split_ifs with hj
      · subst hj; simpa [sub_apply] using (L₁ - L₂).le_opNorm (v j)
      · exact max_le ((L₁.le_opNorm (v j)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (norm_nonneg _))) ((L₂.le_opNorm (v j)).trans (mul_le_mul_of_nonneg_right
            (le_max_right _ _) (norm_nonneg _)))
    refine hprod_le.trans_eq ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.prod_congr rfl fun j hj ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ ‖v j‖) (Finset.mem_univ i)]; ring
  calc ‖A‖ * ∑ i : Fin r, ∏ j : Fin r,
        (if j = i then ‖L₁ (v i) - L₂ (v i)‖ else max ‖L₁ (v j)‖ ‖L₂ (v j)‖)
      ≤ ‖A‖ * ∑ _i : Fin r, (((max ‖L₁‖ ‖L₂‖) ^ (r - 1) * ‖L₁ - L₂‖) * ∏ j : Fin r, ‖v j‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (norm_nonneg A)
    _ = (‖A‖ * r * (max ‖L₁‖ ‖L₂‖) ^ (r - 1) * ‖L₁ - L₂‖) * ∏ j : Fin r, ‖v j‖ := by simp; ring

private lemma tendstoUniformlyOn_formPullback {k n r : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {K : Set (EuclideanSpace ℝ (Fin k))} (hK : IsCompact K)
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin r]→L[ℝ] ℝ}
    (hη : ContinuousOn η U) {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    (hgK : MapsTo g K U) (hg_cont : ContinuousOn g K) (hgC : ContinuousOn (fderiv ℝ g) K)
    {gSeq : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    (hg_unif : TendstoUniformlyOn gSeq g atTop K)
    (hdg_unif : TendstoUniformlyOn (fun m ↦ fderiv ℝ (gSeq m)) (fderiv ℝ g) atTop K) :
    TendstoUniformlyOn (fun m ↦ formPullback (gSeq m) η) (formPullback g η) atTop K := by
  have hS_comp : IsCompact (g '' K) := hK.image_of_continuousOn hg_cont
  obtain ⟨δ₀, hδ₀, hthick⟩ := hS_comp.exists_thickening_subset_open hU hgK.image_subset
  let KU := cthickening (δ₀ / 2) (g '' K); have hKU_comp : IsCompact KU := hS_comp.cthickening
  have hKU_U : KU ⊆ U :=
    (cthickening_subset_thickening' hδ₀ (half_lt_self hδ₀) (g '' K)).trans hthick
  obtain ⟨Cη, hCη⟩ := hKU_comp.exists_bound_of_continuousOn (hη.mono hKU_U)
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hgC
  let Cη' := max Cη 0 + 1; let R' := max R 0 + 1
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let M_L : ℝ := R' ^ r + 1; let M_R : ℝ := Cη' * (r : ℝ) * R' ^ (r - 1) + 1
  have hM_L : 0 < M_L := by positivity
  have hM_R : 0 < M_R := by positivity
  obtain ⟨γ, hγ, hγ_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (hKU_comp.uniformContinuousOn_of_continuous (hη.mono hKU_U)) (ε / (2 * M_L)) (by positivity)
  have hmem_KU : ∀ᶠ m in atTop, ∀ x ∈ K, gSeq m x ∈ KU :=
    (Metric.tendstoUniformlyOn_iff.mp hg_unif (δ₀ / 2) (half_pos hδ₀)).mono fun m hm x hx ↦
      mem_cthickening_of_dist_le _ (g x) _ _ (mem_image_of_mem g hx)
        (by rw [dist_comm]; exact (hm x hx).le)
  have hmem_KL : ∀ᶠ m in atTop, ∀ x ∈ K, ‖fderiv ℝ (gSeq m) x‖ ≤ R' :=
    (Metric.tendstoUniformlyOn_iff.mp hdg_unif 1 one_pos).mono fun m hm x hx ↦ by
      have h1 : ‖fderiv ℝ (gSeq m) x - fderiv ℝ g x‖ ≤ 1 := by
        simpa only [dist_eq_norm, norm_sub_rev] using (hm x hx).le
      calc ‖fderiv ℝ (gSeq m) x‖ = ‖fderiv ℝ g x + (fderiv ℝ (gSeq m) x - fderiv ℝ g x)‖ := by
            abel_nf
        _ ≤ ‖fderiv ℝ g x‖ + ‖fderiv ℝ (gSeq m) x - fderiv ℝ g x‖ := norm_add_le _ _
        _ ≤ R' := add_le_add ((hR x hx).trans (le_max_left _ _)) h1
  filter_upwards [hmem_KU, hmem_KL, Metric.tendstoUniformlyOn_iff.mp hg_unif γ hγ,
    Metric.tendstoUniformlyOn_iff.mp hdg_unif (ε / (2 * M_R)) (by positivity)]
    with m hmKU hmKL hcg hcd x hx
  have hgx_KU : g x ∈ KU := self_subset_cthickening _ (mem_image_of_mem g hx)
  have hRgx : ‖fderiv ℝ g x‖ ≤ R' := (hR x hx).trans (by dsimp [R']; linarith [le_max_left R 0])
  have h1 : ‖(η (gSeq m x) - η (g x)).compContinuousLinearMap (fderiv ℝ (gSeq m) x)‖ < ε / 2 := by
    refine ((η (gSeq m x) - η (g x)).norm_compContinuousLinearMap_le _).trans_lt ?_
    have hpow : ‖fderiv ℝ (gSeq m) x‖ ^ r ≤ R' ^ r := pow_le_pow_left₀ (norm_nonneg _) (hmKL x hx) r
    have hη_lt : ‖η (gSeq m x) - η (g x)‖ < ε / (2 * M_L) := by
      rw [← dist_eq_norm, dist_comm]; exact hγ_unif (g x) hgx_KU (gSeq m x) (hmKU x hx) (hcg x hx)
    calc ‖η (gSeq m x) - η (g x)‖ * ‖fderiv ℝ (gSeq m) x‖ ^ Fintype.card (Fin r)
        ≤ ‖η (gSeq m x) - η (g x)‖ * M_L := by
          simpa only [Fintype.card_fin] using
            mul_le_mul_of_nonneg_left (hpow.trans (by dsimp [M_L]; linarith)) (norm_nonneg _)
      _ < (ε / (2 * M_L)) * M_L := mul_lt_mul_of_pos_right hη_lt hM_L
      _ = ε / 2 := by field_simp
  have h2 : ‖(η (g x)).compContinuousLinearMap (fderiv ℝ (gSeq m) x) -
      (η (g x)).compContinuousLinearMap (fderiv ℝ g x)‖ < ε / 2 := by
    refine (norm_compContinuousLinearMap_sub_le (η (g x)) _ _).trans_lt ?_
    have hC_le : ‖η (g x)‖ ≤ Cη' :=
      (hCη (g x) hgx_KU).trans (by dsimp [Cη']; linarith [le_max_left Cη 0])
    have hmax_le : max ‖fderiv ℝ (gSeq m) x‖ ‖fderiv ℝ g x‖ ≤ R' := max_le (hmKL x hx) hRgx
    have hd_lt : ‖fderiv ℝ (gSeq m) x - fderiv ℝ g x‖ < ε / (2 * M_R) := by
      rw [← dist_eq_norm, dist_comm]; exact hcd x hx
    calc ‖η (g x)‖ * r * (max ‖fderiv ℝ (gSeq m) x‖ ‖fderiv ℝ g x‖) ^ (r - 1) *
          ‖fderiv ℝ (gSeq m) x - fderiv ℝ g x‖
        ≤ M_R * ‖fderiv ℝ (gSeq m) x - fderiv ℝ g x‖ :=
          mul_le_mul_of_nonneg_right ((by gcongr : ‖η (g x)‖ * r *
            (max ‖fderiv ℝ (gSeq m) x‖ ‖fderiv ℝ g x‖) ^ (r - 1) ≤ Cη' * r * R' ^ (r - 1)).trans
              (by dsimp [M_R]; linarith)) (norm_nonneg _)
      _ < M_R * (ε / (2 * M_R)) := mul_lt_mul_of_pos_left hd_lt hM_R
      _ = ε / 2 := by field_simp
  rw [dist_eq_norm, norm_sub_rev]
  have hsplit : formPullback (gSeq m) η x - formPullback g η x =
      (η (gSeq m x) - η (g x)).compContinuousLinearMap (fderiv ℝ (gSeq m) x) +
        ((η (g x)).compContinuousLinearMap (fderiv ℝ (gSeq m) x) -
          (η (g x)).compContinuousLinearMap (fderiv ℝ g x)) := by
    ext v; simp [formPullback_apply, Function.comp_def]
  rw [hsplit]; exact (norm_add_le _ _).trans_lt (add_lt_add h1 h2 |>.trans_eq (add_halves ε))

private lemma tendsto_blockFormIntegral_of_tendstoUniformlyOn {k : ℕ} {B : BoxIntegral.Box (Fin k)}
    {ηSeq : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ}
    {η : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ}
    (hηSeq : ∀ᶠ m in atTop, BlockFormIntegrable B (ηSeq m)) (hη : BlockFormIntegrable B η)
    (hunif : TendstoUniformlyOn ηSeq η atTop (boxIccEuc B)) :
    Tendsto (fun m ↦ blockFormIntegral B (ηSeq m)) atTop (𝓝 (blockFormIntegral B η)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ := ε / (boxVolume B + 1); have hδ : 0 < δ := div_pos hε (by linarith [boxVolume_pos B])
  filter_upwards [hηSeq, Metric.tendstoUniformlyOn_iff.mp hunif δ hδ] with m hm_int hm
  rw [Real.dist_eq, blockFormIntegral_def, blockFormIntegral_def,
    ← BoxIntegral.integral_sub hm_int hη, ← Real.norm_eq_abs]
  have hle : ∀ x ∈ BoxIntegral.Box.Icc B, ‖(eucTopFormCoeff (ηSeq m) - eucTopFormCoeff η) x‖ ≤ δ :=
    fun x hx ↦ by
      rw [Pi.sub_apply, Real.norm_eq_abs, eucTopFormCoeff_apply, eucTopFormCoeff_apply,
        ← ContinuousAlternatingMap.sub_apply]
      refine ((ηSeq m (WithLp.toLp 2 x) - η (WithLp.toLp 2 x)).le_opNorm
        (EuclideanSpace.basisFun (Fin k) ℝ)).trans ?_
      rw [Finset.prod_eq_one fun i _ ↦ (EuclideanSpace.basisFun (Fin k) ℝ).orthonormal.1 i,
        mul_one, ← dist_eq_norm, dist_comm]
      exact (hm (WithLp.toLp 2 x) (toLp_mem_boxIccEuc_iff.mpr hx)).le
  have hnorm := BoxIntegral.norm_integral_le_of_le_const
    (l := BoxIntegral.IntegrationParams.Riemann) hle volume
  rw [measureReal_def, B.volume_apply', ← boxVolume_def] at hnorm
  exact hnorm.trans_lt ((mul_lt_mul_of_pos_right (by linarith) hδ).trans_eq
    (mul_div_cancel₀ ε (by linarith [boxVolume_pos B])))

private lemma tendsto_sum_finset {α : Type*} (s : Finset α) {f : α → ℕ → ℝ} {a : α → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Classical $C^1$ Stokes theorem for an open $C^1$ parametrization: if `φ` is `ContDiffOn ℝ 1`
on an open set `A ⊇ boxIccEuc B` mapping into open `U`, and `ω` is `ContDiffOn ℝ 1` on `U`, then
both pullbacks are Riemann integrable and `boundaryBlockIntegral B (formPullbackWithin A φ ω) =
blockFormIntegral B (formPullbackWithin A φ (extDeriv ω))`. -/
theorem stokes_c1_open_pullback_riemann {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {A : Set (EuclideanSpace ℝ (Fin (k + 1)))} (hA : IsOpen A)
    {B : BoxIntegral.Box (Fin (k + 1))} (hBA : boxIccEuc B ⊆ A)
    {φ : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiffOn ℝ 1 φ A)
    (hφU : MapsTo φ A U) {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    (hω : ContDiffOn ℝ 1 ω U) : BlockFormIntegrable B (formPullbackWithin A φ (extDeriv ω)) ∧
      boundaryBlockIntegrable B (formPullbackWithin A φ ω) ∧ boundaryBlockIntegral B
        (formPullbackWithin A φ ω) = blockFormIntegral B (formPullbackWithin A φ (extDeriv ω)) := by
  obtain ⟨g, hg_cd, hg_cs, hg_eq, hg_der⟩ :=
    exists_contDiff_hasCompactSupport_eqOn_of_isClassCOn_one (isCompact_boxIccEuc B)
      (uniqueDiffOn_boxIccEuc B) (IsClassCOn.of_contDiffOn hφ hA hBA)
  have hgU : MapsTo g (boxIccEuc B) U := fun _ hx ↦ hg_eq hx ▸ hφU (hBA hx)
  have hEq_der : EqOn (fderiv ℝ g) (fderivWithin ℝ φ A) (boxIccEuc B) := fun x hx ↦ by
    have hdiff :=
      (hφ.differentiableOn one_ne_zero x (hBA hx)).differentiableAt (hA.mem_nhds (hBA hx))
    rw [hg_der x hx, hdiff.fderivWithin (uniqueDiffOn_boxIccEuc B x hx),
      hdiff.fderivWithin (hA.uniqueDiffOn x (hBA hx))]
  have hpb_dω : EqOn (formPullback g (extDeriv ω)) (formPullbackWithin A φ (extDeriv ω))
      (boxIccEuc B) :=
    fun x hx ↦ by simp [formPullback_def, formPullbackWithin_def, hg_eq hx, hEq_der hx]
  have hpb_ω : EqOn (formPullback g ω) (formPullbackWithin A φ ω) (boxIccEuc B) :=
    fun x hx ↦ by simp [formPullback_def, formPullbackWithin_def, hg_eq hx, hEq_der hx]
  have hdω_cont : ContinuousOn (extDeriv ω) U := fun y hy ↦ ((TauCeti.contDiffAt_extDeriv
    (hω.contDiffAt (hU.mem_nhds hy)) (r := 0) (by simp)).continuousAt).continuousWithinAt
  have hg_c : ContinuousOn g (boxIccEuc B) := hg_cd.continuous.continuousOn
  have hg_dc : ContinuousOn (fderiv ℝ g) (boxIccEuc B) :=
    (hg_cd.continuous_fderiv one_ne_zero).continuousOn
  have hg_dω_int :=
    blockFormIntegrable_of_continuousOn (continuousOn_formPullback hdω_cont hgU hg_c hg_dc)
  have hg_ω_int := boundaryBlockIntegrable_of_continuousOn
    (continuousOn_formPullback hω.continuousOn hgU hg_c hg_dc)
  obtain ⟨gSeq, hgSeq_cd, hg_unif, hdg_unif⟩ :=
    exists_smooth_approx_c1 hg_cd hg_cs (boxIccEuc B) (isCompact_boxIccEuc B)
  obtain ⟨δ₀, hδ₀, hthick⟩ := ((isCompact_boxIccEuc B).image_of_continuousOn
    hg_c).exists_thickening_subset_open hU hgU.image_subset
  have hm_maps : ∀ᶠ m in atTop, MapsTo (gSeq m) (boxIccEuc B) U :=
    (Metric.tendstoUniformlyOn_iff.mp hg_unif δ₀ hδ₀).mono fun m hm x hx ↦ hthick
      (Metric.mem_thickening_iff.mpr ⟨g x, mem_image_of_mem g hx, by rw [dist_comm]; exact hm x hx⟩)
  have hm_stokes : ∀ᶠ m in atTop, boundaryBlockIntegral B (formPullback (gSeq m) ω) =
      blockFormIntegral B (formPullback (gSeq m) (extDeriv ω)) := hm_maps.mono fun m hm ↦ by
    have hgm_cd2 (x) : ContDiffAt ℝ 2 (gSeq m) x :=
      (hgSeq_cd m).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    have hηm_stokes := (stokes_c1_box_riemann (hU.preimage (hgSeq_cd m).continuous) hm
      (η := formPullback (gSeq m) ω) fun x hx ↦ by
        rw [formPullback_fun_def]
        exact ((hgm_cd2 x).differentialForm_pullback
          (hω.contDiffAt (hU.mem_nhds hx))).contDiffWithinAt).2.2
    have hpb_nat : EqOn (extDeriv (formPullback (gSeq m) ω)) (formPullback (gSeq m) (extDeriv ω))
        (boxIccEuc B) := fun x hx ↦ by
      rw [formPullback_fun_def, formPullback_def]
      exact extDeriv_pullback ((hω.differentiableOn one_ne_zero _
        (hm hx)).differentiableAt (hU.mem_nhds (hm hx))) (hgm_cd2 x) (by simp)
    exact hηm_stokes.trans (blockFormIntegral_congr hpb_nat).2
  have hunif_dω := tendstoUniformlyOn_formPullback hU (isCompact_boxIccEuc B) hdω_cont hgU
    hg_c hg_dc hg_unif hdg_unif
  have hunif_ω := tendstoUniformlyOn_formPullback hU (isCompact_boxIccEuc B) hω.continuousOn hgU
    hg_c hg_dc hg_unif hdg_unif
  have hgm_c (m : ℕ) : ContinuousOn (gSeq m) (boxIccEuc B) := (hgSeq_cd m).continuous.continuousOn
  have hgm_d (m : ℕ) : ContinuousOn (fderiv ℝ (gSeq m)) (boxIccEuc B) :=
    (((hgSeq_cd m).of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).continuous_fderiv
      one_ne_zero).continuousOn
  have htend_rhs := tendsto_blockFormIntegral_of_tendstoUniformlyOn (hm_maps.mono fun m hm ↦
    blockFormIntegrable_of_continuousOn (continuousOn_formPullback hdω_cont hm (hgm_c m) (hgm_d m)))
      hg_dω_int hunif_dω
  have htend_lhs : Tendsto (fun m ↦ boundaryBlockIntegral B (formPullback (gSeq m) ω))
      atTop (𝓝 (boundaryBlockIntegral B (formPullback g ω))) := by
    refine tendsto_sum_finset _ fun i _ ↦ tendsto_sum_finset _ fun j _ ↦ tendsto_const_nhds.mul ?_
    have hm_face_int := hm_maps.mono fun m hm ↦ boundaryBlockIntegrable_of_continuousOn
      (continuousOn_formPullback hω.continuousOn hm (hgm_c m) (hgm_d m)) i j
    have hunif_face : TendstoUniformlyOn (fun m ↦ formPullback (faceInsertionMap B i j)
        (formPullback (gSeq m) ω)) (formPullback (faceInsertionMap B i j) (formPullback g ω)) atTop
        (boxIccEuc (B.face i)) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_ω ε hε] with m hm t ht
      have hsub : formPullback (faceInsertionMap B i j) (formPullback (gSeq m) ω) t -
          formPullback (faceInsertionMap B i j) (formPullback g ω) t =
          (formPullback (gSeq m) ω (faceInsertionMap B i j t) -
            formPullback g ω (faceInsertionMap B i j t)).compContinuousLinearMap
              (faceInsertionDeriv i) := by
        ext v; simp [formPullback_apply, (hasFDerivAt_faceInsertionMap B i j t).fderiv]
      rw [dist_eq_norm, norm_sub_rev, hsub]
      refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _
        (faceInsertionDeriv i)).trans_lt ?_
      have hpow : ‖faceInsertionDeriv i‖ ^ Fintype.card (Fin k) ≤ 1 := by
        simpa using pow_le_one₀ (norm_nonneg _) (faceInsertionDeriv_norm_le i)
      calc ‖formPullback (gSeq m) ω (faceInsertionMap B i j t) - formPullback g ω
              (faceInsertionMap B i j t)‖ * ‖faceInsertionDeriv i‖ ^ Fintype.card (Fin k)
          ≤ ‖formPullback (gSeq m) ω (faceInsertionMap B i j t) -
              formPullback g ω (faceInsertionMap B i j t)‖ * 1 :=
            mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ < ε := by
          rw [mul_one, ← dist_eq_norm, dist_comm]; exact hm _ (mapsTo_faceInsertionMap B i j ht)
    exact tendsto_blockFormIntegral_of_tendstoUniformlyOn hm_face_int (hg_ω_int i j) hunif_face
  have hg_stokes := tendsto_nhds_unique (htend_lhs.congr' (hm_stokes.mono fun _ h ↦ h)) htend_rhs
  have hc1 := blockFormIntegral_congr hpb_dω; have hc2 := boundaryBlockIntegral_congr hpb_ω
  exact ⟨hc1.1.mp hg_dω_int, hc2.1.mp hg_ω_int, hc2.2.symm.trans (hg_stokes.trans hc1.2)⟩

/-- Classical $C^1$ Stokes theorem for a $C^1$ singular `(k + 1)`-block `c` in open `U` and a
`ContDiffOn ℝ 1` `k`-form `ω` on `U`. -/
theorem stokes_c1_pullback_riemann {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (c : SingularBlock U (k + 1))
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    (hω : ContDiffOn ℝ 1 ω U) : BlockFormIntegrable c.box
      (formPullbackWithin (boxIccEuc c.box) c.toFun (extDeriv ω)) ∧ boundaryBlockIntegrable c.box
        (formPullbackWithin (boxIccEuc c.box) c.toFun ω) ∧ boundaryBlockIntegral c.box
          (formPullbackWithin (boxIccEuc c.box) c.toFun ω) = blockFormIntegral c.box
            (formPullbackWithin (boxIccEuc c.box) c.toFun (extDeriv ω)) := by
  obtain ⟨g, hg_cd, _, hg_eq, hg_der⟩ := exists_contDiff_hasCompactSupport_eqOn_of_isClassCOn_one
    (isCompact_boxIccEuc c.box) (uniqueDiffOn_boxIccEuc c.box) c.isC1'
  let A : Set (EuclideanSpace ℝ (Fin (k + 1))) := g ⁻¹' U
  have hA : IsOpen A := hU.preimage hg_cd.continuous
  have hBA : boxIccEuc c.box ⊆ A := fun x hx ↦ by change g x ∈ U; rw [hg_eq hx]; exact c.mapsTo' hx
  have hst := stokes_c1_open_pullback_riemann hU hA hBA hg_cd.contDiffOn (mapsTo_preimage g U) hω
  have hEq_der : EqOn (fderivWithin ℝ g A) (fderivWithin ℝ c.toFun (boxIccEuc c.box))
      (boxIccEuc c.box) := fun x hx ↦ by rw [fderivWithin_of_isOpen hA (hBA hx), hg_der x hx]
  have hpb_dω : EqOn (formPullbackWithin A g (extDeriv ω)) (formPullbackWithin (boxIccEuc c.box)
      c.toFun (extDeriv ω)) (boxIccEuc c.box) :=
    fun x hx ↦ by simp only [formPullbackWithin_def, hg_eq hx, hEq_der hx]
  have hpb_ω : EqOn (formPullbackWithin A g ω) (formPullbackWithin (boxIccEuc c.box) c.toFun ω)
      (boxIccEuc c.box) := fun x hx ↦ by simp only [formPullbackWithin_def, hg_eq hx, hEq_der hx]
  have hc1 := blockFormIntegral_congr hpb_dω; have hc2 := boundaryBlockIntegral_congr hpb_ω
  exact ⟨hc1.1.mp hst.1, hc2.1.mp hst.2.1, hc2.2.symm.trans (hst.2.2.trans hc1.2)⟩

end RiemannIntegration

section BoundaryLinearity

/-- Unfolding formula for `SingularBlockIntegrable`. -/
theorem singularBlockIntegrable_def {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (c : SingularBlock U k)
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :
    SingularBlockIntegrable c ω ↔
      BlockFormIntegrable c.box (formPullbackWithin (boxIccEuc c.box) c.toFun ω) := by rfl

/-- Unfolding formula for `singularBlockIntegral`. -/
theorem singularBlockIntegral_def {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (c : SingularBlock U k)
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :
    singularBlockIntegral c ω =
      blockFormIntegral c.box (formPullbackWithin (boxIccEuc c.box) c.toFun ω) := by rfl

/-- Unfolding formula for `ChainIntegrable`. -/
theorem chainIntegrable_def {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (c : SingularChain U k)
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :
    ChainIntegrable c ω ↔ ∀ b ∈ c.support, SingularBlockIntegrable b ω := Iff.rfl

/-- Unfolding formula for `chainIntegral`. -/
theorem chainIntegral_def {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (c : SingularChain U k)
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :
    chainIntegral c ω = c.sum fun b m ↦ (m : ℝ) * singularBlockIntegral b ω := by rfl

/-- Unfolding formula for `boundaryBlockIntegrable`. -/
theorem boundaryBlockIntegrable_def {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    (ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ) :
    boundaryBlockIntegrable B ω ↔ ∀ (i : Fin (k + 1)) (j : Fin 2),
      BlockFormIntegrable (B.face i) (formPullback (faceInsertionMap B i j) ω) := Iff.rfl

/-- Unfolding formula for `boundaryBlockIntegral`. -/
theorem boundaryBlockIntegral_def {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    (ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ) :
    boundaryBlockIntegral B ω = ∑ i : Fin (k + 1), ∑ j : Fin 2, ((-1 : ℝ) ^ (i.val + 1 + j.val)) *
      blockFormIntegral (B.face i) (formPullback (faceInsertionMap B i j) ω) := by rfl

/-- On a box `B` contained in an open set `A`, `formPullbackWithin A` agrees with `formPullback`. -/
theorem formPullbackWithin_eqOn_formPullback {k n r : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : IsOpen A) {B : BoxIntegral.Box (Fin k)}
    (hBA : boxIccEuc B ⊆ A) (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin r]→L[ℝ] ℝ) :
    EqOn (formPullbackWithin A φ ω) (formPullback φ ω) (boxIccEuc B) :=
  fun _ hx ↦ formPullbackWithin_eq_formPullback_of_mem_nhds (hA.mem_nhds (hBA hx)) φ ω

/-- Face coordinate coefficient of a form pulled back along `faceInsertionMap B i j`. -/
theorem eucTopFormCoeff_formPullback_face {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    (i : Fin (k + 1)) (j : Fin 2)
    (ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ)
    (t : Fin k → ℝ) : eucTopFormCoeff (formPullback (faceInsertionMap B i j) ω) t =
      ω (faceInsertionMap B i j (WithLp.toLp 2 t))
        (fun r ↦ EuclideanSpace.basisFun (Fin (k + 1)) ℝ (i.succAbove r)) := by
  rw [eucTopFormCoeff_apply, formPullback_apply]; congr 1; ext r
  rw [(hasFDerivAt_faceInsertionMap B i j (WithLp.toLp 2 t)).fderiv, faceInsertionDeriv_basisFun]

/-- Sum of two Riemann-integrable top-degree forms is Riemann integrable on `B`. -/
theorem BlockFormIntegrable.add {k : ℕ} {B : BoxIntegral.Box (Fin k)}
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ}
    (h₁ : BlockFormIntegrable B ω₁) (h₂ : BlockFormIntegrable B ω₂) :
    BlockFormIntegrable B (ω₁ + ω₂) := by
  rw [blockFormIntegrable_def, eucTopFormCoeff_add]
  exact BoxIntegral.Integrable.add h₁ h₂

/-- Difference of two Riemann-integrable top-degree forms is Riemann integrable on `B`. -/
theorem BlockFormIntegrable.sub {k : ℕ} {B : BoxIntegral.Box (Fin k)}
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ}
    (h₁ : BlockFormIntegrable B ω₁) (h₂ : BlockFormIntegrable B ω₂) :
    BlockFormIntegrable B (ω₁ - ω₂) := by
  rw [blockFormIntegrable_def, eucTopFormCoeff_sub]
  exact BoxIntegral.Integrable.sub h₁ h₂

/-- Scalar multiple of a Riemann-integrable top-degree form is Riemann integrable on `B`. -/
theorem BlockFormIntegrable.smul {k : ℕ} {B : BoxIntegral.Box (Fin k)} (c : ℝ)
    {ω : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ}
    (h : BlockFormIntegrable B ω) : BlockFormIntegrable B (c • ω) := by
  rw [blockFormIntegrable_def, eucTopFormCoeff_smul]
  exact BoxIntegral.Integrable.smul h c

/-- Additivity of `blockFormIntegral`. -/
theorem blockFormIntegral_add {k : ℕ} {B : BoxIntegral.Box (Fin k)}
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ}
    (h₁ : BlockFormIntegrable B ω₁) (h₂ : BlockFormIntegrable B ω₂) :
    blockFormIntegral B (ω₁ + ω₂) = blockFormIntegral B ω₁ + blockFormIntegral B ω₂ := by
  rw [blockFormIntegral_def, blockFormIntegral_def, blockFormIntegral_def, eucTopFormCoeff_add]
  exact BoxIntegral.integral_add h₁ h₂

/-- Subtractivity of `blockFormIntegral`. -/
theorem blockFormIntegral_sub {k : ℕ} {B : BoxIntegral.Box (Fin k)}
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ}
    (h₁ : BlockFormIntegrable B ω₁) (h₂ : BlockFormIntegrable B ω₂) :
    blockFormIntegral B (ω₁ - ω₂) = blockFormIntegral B ω₁ - blockFormIntegral B ω₂ := by
  rw [blockFormIntegral_def, blockFormIntegral_def, blockFormIntegral_def, eucTopFormCoeff_sub]
  exact BoxIntegral.integral_sub h₁ h₂

/-- Scalar homogeneity of `blockFormIntegral`. -/
theorem blockFormIntegral_smul {k : ℕ} {B : BoxIntegral.Box (Fin k)} (c : ℝ)
    {ω : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ} :
    blockFormIntegral B (c • ω) = c * blockFormIntegral B ω := by
  rw [blockFormIntegral_def, blockFormIntegral_def, eucTopFormCoeff_smul]
  exact BoxIntegral.integral_smul c

/-- Sum of boundary-integrable forms is boundary-integrable on `B`. -/
theorem boundaryBlockIntegrable_add {k : ℕ} {B : BoxIntegral.Box (Fin (k + 1))}
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (h₁ : boundaryBlockIntegrable B ω₁) (h₂ : boundaryBlockIntegrable B ω₂) :
    boundaryBlockIntegrable B (ω₁ + ω₂) := fun i j ↦ by
  have heq : formPullback (faceInsertionMap B i j) (ω₁ + ω₂) =
      formPullback (faceInsertionMap B i j) ω₁ + formPullback (faceInsertionMap B i j) ω₂ :=
    funext fun x ↦ formPullback_add _ _ _ x
  rw [heq]; exact (h₁ i j).add (h₂ i j)

/-- Difference of boundary-integrable forms is boundary-integrable on `B`. -/
theorem boundaryBlockIntegrable_sub {k : ℕ} {B : BoxIntegral.Box (Fin (k + 1))}
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (h₁ : boundaryBlockIntegrable B ω₁) (h₂ : boundaryBlockIntegrable B ω₂) :
    boundaryBlockIntegrable B (ω₁ - ω₂) := fun i j ↦ by
  have heq : formPullback (faceInsertionMap B i j) (ω₁ - ω₂) =
      formPullback (faceInsertionMap B i j) ω₁ - formPullback (faceInsertionMap B i j) ω₂ :=
    funext fun x ↦ formPullback_sub _ _ _ x
  rw [heq]; exact (h₁ i j).sub (h₂ i j)

/-- Scalar multiple of a boundary-integrable form is boundary-integrable on `B`. -/
theorem boundaryBlockIntegrable_smul {k : ℕ} {B : BoxIntegral.Box (Fin (k + 1))} (c : ℝ)
    {ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (h : boundaryBlockIntegrable B ω) : boundaryBlockIntegrable B (c • ω) := fun i j ↦ by
  have heq : formPullback (faceInsertionMap B i j) (c • ω) =
      c • formPullback (faceInsertionMap B i j) ω :=
    funext fun x ↦ formPullback_smul _ _ _ x
  rw [heq]; exact (h i j).smul c

/-- Additivity of `boundaryBlockIntegral`. -/
theorem boundaryBlockIntegral_add {k : ℕ} {B : BoxIntegral.Box (Fin (k + 1))}
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (h₁ : boundaryBlockIntegrable B ω₁) (h₂ : boundaryBlockIntegrable B ω₂) :
    boundaryBlockIntegral B (ω₁ + ω₂) =
      boundaryBlockIntegral B ω₁ + boundaryBlockIntegral B ω₂ := by
  simp only [boundaryBlockIntegral_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : formPullback (faceInsertionMap B i j) (ω₁ + ω₂) =
      formPullback (faceInsertionMap B i j) ω₁ + formPullback (faceInsertionMap B i j) ω₂ :=
    funext fun x ↦ formPullback_add _ _ _ x
  rw [heq, blockFormIntegral_add (h₁ i j) (h₂ i j), mul_add]

/-- Subtractivity of `boundaryBlockIntegral`. -/
theorem boundaryBlockIntegral_sub {k : ℕ} {B : BoxIntegral.Box (Fin (k + 1))}
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (h₁ : boundaryBlockIntegrable B ω₁) (h₂ : boundaryBlockIntegrable B ω₂) :
    boundaryBlockIntegral B (ω₁ - ω₂) =
      boundaryBlockIntegral B ω₁ - boundaryBlockIntegral B ω₂ := by
  simp only [boundaryBlockIntegral_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : formPullback (faceInsertionMap B i j) (ω₁ - ω₂) =
      formPullback (faceInsertionMap B i j) ω₁ - formPullback (faceInsertionMap B i j) ω₂ :=
    funext fun x ↦ formPullback_sub _ _ _ x
  rw [heq, blockFormIntegral_sub (h₁ i j) (h₂ i j), mul_sub]

/-- Scalar homogeneity of `boundaryBlockIntegral`. -/
theorem boundaryBlockIntegral_smul {k : ℕ} {B : BoxIntegral.Box (Fin (k + 1))} (c : ℝ)
    {ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ} :
    boundaryBlockIntegral B (c • ω) = c * boundaryBlockIntegral B ω := by
  simp only [boundaryBlockIntegral_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : formPullback (faceInsertionMap B i j) (c • ω) =
      c • formPullback (faceInsertionMap B i j) ω :=
    funext fun x ↦ formPullback_smul _ _ _ x
  rw [heq, blockFormIntegral_smul]; ring

end BoundaryLinearity

end Papers.arxiv_2510_00999

end
