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

public import PaperLib.Analysis.CStarAlgebra.PureState
public import Mathlib.Algebra.Order.Star.Pi
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2502_14449.BohmianGHZ
public import Papers.arxiv_2502_14449.FrauchingerRenner

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Papers.arxiv_2502_14449.BohmianNoGo

/-!
# Ways Out, Wavefunction Collapse, and Single-Time Gelfand–Riesz Representation

Section 4 (`GHZbohm.tex`, L516–662, `arXiv:2502.14449v2`) and Fig. 4–5 comparisons (`L474–500`),
proved under standard Lean axioms.

## Main declarations

* `projHalfOp`, `collapseFirstOp`, `collapsedBoxGHZ`, `norm_collapsedBoxGHZ`,
  `inner_collapsedBoxGHZ_sigmaAtWith`, `weighted_collapsedBoxGHZ_reproduces_twoTime`,
  `threeBoxTimeEvolution`, `collapsedBoxGHZ_schrodinger_evolved_correlation`: first-particle
  half-interval collapse and exact reproduction of the Fig. 5 two-time correlation curve.
* `distinct_trajectories_guided_by_same_schrodinger_wavefun`, `charFlow_injective_of_cocycle`,
  `boxGHZWavefunTime_two_trajectories_same_wavefun`, `boxGHZWavefunTimeWith_ne_zero_near_zero`,
  `isClassicalContinuityEquation_boxGHZWavefunTime`,
  `erratum_1_boxGHZ_m_half_vs_one_at_pi_div_three`: non-feedback of Bohmian positions onto the
  wavefunction, 3D continuity equation, and Fig. 4–5 mass-parameter check.
* `stateSpace_exists_probabilityMeasure_on_characterSpace`, `stateSpace_probabilityMeasure_unique`:
  general Gelfand–Riesz Borel probability measure representation for unital commutative
  $C^*$-algebras.
* `projAtWith`, `octantProjWith`, `singleTimeOctantHomWith`, `singleTimeStateWith`,
  `boxGHZState_negative_parity_octants_prob_gt_half`, `singleTimeState_exists_probabilityMeasure`,
  `boxGHZState_singleTime_probabilityMeasure`, `threeBoxOp_sigmaAtWith_zero_not_commute`,
  `no_commutative_subalgebra_contains_multiTime`: initial octant concentration (`L430–433`),
  injective single-time octant `⋆`-algebra homomorphism, and multi-time non-commutativity
  obstruction.

## Source correspondence

* `GHZbohm.tex` (`arXiv:2502.14449v2`, Section 4, L516–662, and Figs. 4–5, L474–500): collapse
  `P Ψ_GHZ / ‖P Ψ_GHZ‖` (`L608`), two-time curve (`L566–572`, `L614–619`), non-feedback
  (`L579–588`), and single-time Gelfand probability representation (`L648–653`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_14449

open MeasureTheory QuantumInformation HilbertTensor WeakDual TauCeti TauCeti.PDE
open scoped InnerProductSpace ENNReal ComplexOrder CompactlySupported

/-! ### 1. First-particle half-interval collapse and reproduction of Fig. 5 -/

/-- Half-interval projection operator `P_b = (I + (±1) σ_0) / 2` on `BoxHilbert` at `t = 0`, where
`b = false` projects onto the right half `x > 0` (`+1`) and `b = true` onto `x < 0` (`-1`)
(`L606–612`). -/
def projHalfOp (b : Bool) : BoxHilbert →L[ℂ] BoxHilbert :=
  if b then halfProjNegWith (1 / 2) 0 else halfProjPosWith (1 / 2) 0

/-- Definitional expansion of `projHalfOp`. -/
theorem projHalfOp_def (b : Bool) :
    projHalfOp b = if b then halfProjNegWith (1 / 2) 0 else halfProjPosWith (1 / 2) 0 := by rfl

/-- `projHalfOp false` is the `+1` eigenspace projector `(I + σ_0) / 2`. -/
theorem projHalfOp_false : projHalfOp false = halfProjPosWith (1 / 2) 0 := by rfl

/-- `projHalfOp true` is the `-1` eigenspace projector `(I - σ_0) / 2`. -/
theorem projHalfOp_true : projHalfOp true = halfProjNegWith (1 / 2) 0 := by rfl

/-- Explicit expression `projHalfOp b = (1 / 2 : ℂ) • (.id ℂ BoxHilbert + (±1) • sigmaOp)`. -/
theorem projHalfOp_eq (b : Bool) :
    projHalfOp b = (1 / 2 : ℂ) • (.id ℂ BoxHilbert + (if b then (-1 : ℂ) else 1) • sigmaOp) := by
  cases b
  · rw [projHalfOp_false, halfProjPosWith_def, sigmaAtWith_zero]; simp
  · rw [projHalfOp_true, halfProjNegWith_def, sigmaAtWith_zero]
    simp [sub_eq_add_neg, neg_smul]

/-- `projHalfOp` matches `halfProjPosWith m 0` / `halfProjNegWith m 0` for any mass `m`. -/
theorem projHalfOp_eq_with (m : ℝ) (b : Bool) :
    projHalfOp b = if b then halfProjNegWith m 0 else halfProjPosWith m 0 := by
  cases b
  · simp [projHalfOp_false, halfProjPosWith_def, sigmaAtWith_zero]
  · simp [projHalfOp_true, halfProjNegWith_def, sigmaAtWith_zero]

/-- `projHalfOp b` is self-adjoint on `BoxHilbert`. -/
theorem isSelfAdjoint_projHalfOp (b : Bool) : IsSelfAdjoint (projHalfOp b) := by
  cases b
  · exact isSelfAdjoint_halfProjPosWith (1 / 2) 0
  · exact isSelfAdjoint_halfProjNegWith (1 / 2) 0

/-- Idempotence `(projHalfOp b)² = projHalfOp b`. -/
@[simp] theorem projHalfOp_comp_self (b : Bool) : projHalfOp b ∘L projHalfOp b = projHalfOp b := by
  cases b
  · exact halfProjPosWith_comp_self (1 / 2) 0
  · exact halfProjNegWith_comp_self (1 / 2) 0

/-- Resolution of the identity `projHalfOp false + projHalfOp true = I`. -/
theorem projHalfOp_false_add_true :
    projHalfOp false + projHalfOp true = .id ℂ BoxHilbert :=
  halfProjPosWith_add_halfProjNegWith (1 / 2) 0

/-- Difference identity `projHalfOp false - projHalfOp true = sigmaOp`. -/
theorem projHalfOp_false_sub_true : projHalfOp false - projHalfOp true = sigmaOp := by
  rw [projHalfOp_false, projHalfOp_true, halfProjPosWith_sub_halfProjNegWith, sigmaAtWith_zero]

/-- Mutual orthogonality `projHalfOp false ∘L projHalfOp true = 0`. -/
@[simp] theorem projHalfOp_false_comp_true : projHalfOp false ∘L projHalfOp true = 0 :=
  halfProjPosWith_comp_halfProjNegWith (1 / 2) 0

/-- Mutual orthogonality `projHalfOp true ∘L projHalfOp false = 0`. -/
@[simp] theorem projHalfOp_true_comp_false : projHalfOp true ∘L projHalfOp false = 0 :=
  halfProjNegWith_comp_halfProjPosWith (1 / 2) 0

private lemma boxMeasure_singleton_zero : boxMeasure ({0} : Set ℝ) = 0 := by
  rw [boxMeasure_def, Measure.restrict_apply (MeasurableSet.singleton 0)]
  exact measure_mono_null Set.inter_subset_left Real.volume_singleton

private lemma boxMeasure_ae_ne_zero : ∀ᵐ x ∂boxMeasure, x ≠ (0 : ℝ) := by
  rw [ae_iff]; convert boxMeasure_singleton_zero using 2; ext x; simp

/-- Almost-everywhere spatial action of `projHalfOp false` as projection onto `{x > 0}`. -/
theorem projHalfOp_false_ae (ψ : BoxHilbert) :
    ⇑(projHalfOp false ψ) =ᵐ[boxMeasure] Set.indicator (Set.Ioi 0) ψ := by
  have hcoe : (projHalfOp false ψ : BoxHilbert) =
      ((1 / 2 : ℂ) • (ψ + sigmaOp ψ) : BoxHilbert) := by
    rw [projHalfOp_eq]; simp
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℂ) (ψ + sigmaOp ψ), Lp.coeFn_add ψ (sigmaOp ψ),
    sigmaOp_apply_ae ψ, boxMeasure_ae_ne_zero] with x hsmul hadd hsig hx0
  rw [hcoe, hsmul, Pi.smul_apply, smul_eq_mul, hadd, Pi.add_apply, hsig, sigmaFun_apply]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, Set.indicator_of_notMem (not_lt.mpr hx.le)]
    push_cast; ring
  · exact absurd rfl hx0
  · rw [Real.sign_of_pos hx, Set.indicator_of_mem hx]
    push_cast; ring

/-- Almost-everywhere spatial action of `projHalfOp true` as projection onto `{x < 0}`. -/
theorem projHalfOp_true_ae (ψ : BoxHilbert) :
    ⇑(projHalfOp true ψ) =ᵐ[boxMeasure] Set.indicator (Set.Iio 0) ψ := by
  have hcoe : (projHalfOp true ψ : BoxHilbert) =
      ((1 / 2 : ℂ) • (ψ - sigmaOp ψ) : BoxHilbert) := by
    rw [projHalfOp_true, halfProjNegWith_apply, sigmaAtWith_zero]
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℂ) (ψ - sigmaOp ψ), Lp.coeFn_sub ψ (sigmaOp ψ),
    sigmaOp_apply_ae ψ, boxMeasure_ae_ne_zero] with x hsmul hsub hsig hx0
  rw [hcoe, hsmul, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, hsig, sigmaFun_apply]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, Set.indicator_of_mem hx]
    push_cast; ring
  · exact absurd rfl hx0
  · rw [Real.sign_of_pos hx, Set.indicator_of_notMem (not_lt.mpr hx.le)]
    push_cast; ring

/-- First-particle half-interval collapse projector `P_b ⊗ I ⊗ I` on `ThreeBoxTensor` (`L608–611`).
-/
def collapseFirstOp (b : Bool) : ThreeBoxTensor →L[ℂ] ThreeBoxTensor :=
  threeBoxOp (projHalfOp b) (.id ℂ BoxHilbert) (.id ℂ BoxHilbert)

/-- Definitional expansion of `collapseFirstOp`. -/
theorem collapseFirstOp_def (b : Bool) :
    collapseFirstOp b = threeBoxOp (projHalfOp b) (.id ℂ BoxHilbert) (.id ℂ BoxHilbert) := by rfl

/-- Action of `collapseFirstOp b` on completed pure tensors. -/
@[simp] theorem collapseFirstOp_tmul (b : Bool) (u v w : BoxHilbert) :
    collapseFirstOp b (tmul ℂ u (tmul ℂ v w)) = tmul ℂ (projHalfOp b u) (tmul ℂ v w) := by
  simp [collapseFirstOp_def]

/-- `collapseFirstOp b` is self-adjoint on `ThreeBoxTensor`. -/
theorem isSelfAdjoint_collapseFirstOp (b : Bool) : IsSelfAdjoint (collapseFirstOp b) :=
  isSelfAdjoint_threeBoxOp (isSelfAdjoint_projHalfOp b)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ rfl)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ rfl)

/-- Idempotence `(collapseFirstOp b)² = collapseFirstOp b`. -/
@[simp] theorem collapseFirstOp_comp_self (b : Bool) :
    collapseFirstOp b ∘L collapseFirstOp b = collapseFirstOp b := by
  rw [collapseFirstOp_def, ← threeBoxOp_comp, projHalfOp_comp_self, ContinuousLinearMap.comp_id]

private lemma threeBoxOp_add_left (A₁ A₂ B C : BoxHilbert →L[ℂ] BoxHilbert) :
    threeBoxOp (A₁ + A₂) B C = threeBoxOp A₁ B C + threeBoxOp A₂ B C := by
  rw [threeBoxOp_def, HilbertTensor.mapL_add_left, ← threeBoxOp_def, ← threeBoxOp_def]

private lemma threeBoxOp_smul_left (c : ℂ) (A B C : BoxHilbert →L[ℂ] BoxHilbert) :
    threeBoxOp (c • A) B C = c • threeBoxOp A B C := by
  rw [threeBoxOp_def, HilbertTensor.mapL_smul_left, ← threeBoxOp_def]

private lemma threeBoxOp_id_id_id :
    threeBoxOp (.id ℂ BoxHilbert) (.id ℂ BoxHilbert) (.id ℂ BoxHilbert) = .id ℂ ThreeBoxTensor := by
  rw [threeBoxOp_def, HilbertTensor.mapL_id_id, HilbertTensor.mapL_id_id]

/-- Resolution of the identity `collapseFirstOp false + collapseFirstOp true = I`. -/
theorem collapseFirstOp_false_add_true :
    collapseFirstOp false + collapseFirstOp true = .id ℂ ThreeBoxTensor := by
  rw [collapseFirstOp_def, collapseFirstOp_def, ← threeBoxOp_add_left, projHalfOp_false_add_true,
    threeBoxOp_id_id_id]

/-- Difference identity `collapseFirstOp false - collapseFirstOp true = sigmaOp ⊗ I ⊗ I`. -/
theorem collapseFirstOp_false_sub_true :
    collapseFirstOp false - collapseFirstOp true =
      threeBoxOp sigmaOp (.id ℂ BoxHilbert) (.id ℂ BoxHilbert) := by
  rw [collapseFirstOp_def, collapseFirstOp_def, sub_eq_add_neg,
    ← neg_one_smul ℂ (threeBoxOp (projHalfOp true) (.id ℂ BoxHilbert) (.id ℂ BoxHilbert)),
    ← threeBoxOp_smul_left, ← threeBoxOp_add_left, neg_smul, one_smul, ← sub_eq_add_neg,
    projHalfOp_false_sub_true]

/-- Mutual orthogonality `collapseFirstOp false ∘L collapseFirstOp true = 0`. -/
@[simp] theorem collapseFirstOp_false_comp_true :
    collapseFirstOp false ∘L collapseFirstOp true = 0 := by
  rw [collapseFirstOp_def, collapseFirstOp_def, ← threeBoxOp_comp, projHalfOp_false_comp_true,
    threeBoxOp_def, HilbertTensor.mapL_zero_left]

/-- Mutual orthogonality `collapseFirstOp true ∘L collapseFirstOp false = 0`. -/
@[simp] theorem collapseFirstOp_true_comp_false :
    collapseFirstOp true ∘L collapseFirstOp false = 0 := by
  rw [collapseFirstOp_def, collapseFirstOp_def, ← threeBoxOp_comp, projHalfOp_true_comp_false,
    threeBoxOp_def, HilbertTensor.mapL_zero_left]

/-- Collapsed normalized three-particle box GHZ state `P_b Ψ_GHZ / ‖P_b Ψ_GHZ‖` (`L608`). -/
def collapsedBoxGHZ (b : Bool) : ThreeBoxTensor :=
  ((‖collapseFirstOp b boxGHZState‖⁻¹ : ℝ) : ℂ) • collapseFirstOp b boxGHZState

/-- Definitional expansion of `collapsedBoxGHZ`. -/
theorem collapsedBoxGHZ_def (b : Bool) :
    collapsedBoxGHZ b =
      ((‖collapseFirstOp b boxGHZState‖⁻¹ : ℝ) : ℂ) • collapseFirstOp b boxGHZState := by rfl

private lemma collapseFirstOp_split (b : Bool) (B C : BoxHilbert →L[ℂ] BoxHilbert) :
    threeBoxOp (projHalfOp b) B C =
      (1 / 2 : ℂ) • threeBoxOp (.id ℂ BoxHilbert) B C +
        ((1 / 2 : ℂ) * (if b then (-1 : ℂ) else 1)) • threeBoxOp sigmaOp B C := by
  rw [projHalfOp_eq, smul_add, smul_smul, threeBoxOp_add_left, threeBoxOp_smul_left,
    threeBoxOp_smul_left]

/-- Born norm squared of the unnormalized collapsed state: `‖P_b Ψ_GHZ‖² = 1/2`. -/
theorem norm_sq_collapseFirstOp_boxGHZState (b : Bool) :
    ‖collapseFirstOp b boxGHZState‖ ^ 2 = 1 / 2 := by
  have hinner : ⟪collapseFirstOp b boxGHZState, collapseFirstOp b boxGHZState⟫_ℂ = (1 / 2 : ℂ) := by
    have hadj : (collapseFirstOp b).adjoint = collapseFirstOp b :=
      (isSelfAdjoint_collapseFirstOp b).adjoint_eq
    calc ⟪collapseFirstOp b boxGHZState, collapseFirstOp b boxGHZState⟫_ℂ
        = ⟪boxGHZState, ((collapseFirstOp b).adjoint ∘L collapseFirstOp b) boxGHZState⟫_ℂ := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪boxGHZState, collapseFirstOp b boxGHZState⟫_ℂ := by
          rw [hadj, collapseFirstOp_comp_self]
      _ = (1 / 2 : ℂ) * ⟪boxGHZState, boxGHZState⟫_ℂ +
            ((1 / 2 : ℂ) * (if b then (-1 : ℂ) else 1)) *
              ⟪boxGHZState, threeBoxOp sigmaOp (.id ℂ BoxHilbert) (.id ℂ BoxHilbert)
                boxGHZState⟫_ℂ := by
          rw [collapseFirstOp_def, collapseFirstOp_split, add_apply,
            smul_apply, smul_apply, threeBoxOp_id_id_id,
            ContinuousLinearMap.id_apply, inner_add_right, inner_smul_right, inner_smul_right]
      _ = 1 / 2 := by
          have hnorm1 : ⟪boxGHZState, boxGHZState⟫_ℂ = 1 := by
            rw [inner_self_eq_norm_sq_to_K, norm_boxGHZState]; simp
          have hzero := (inner_boxGHZState_single_and_two_body_zero (1 / 2) 0 0).1
          rw [sigmaAtWith_zero] at hzero
          rw [hnorm1, hzero, mul_one, mul_zero, add_zero]
  have hn : ‖collapseFirstOp b boxGHZState‖ = Real.sqrt (1 / 2) := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner]; congr 1
    change Complex.re (1 / 2) = 1 / 2; norm_num
  rw [hn, Real.sq_sqrt (by norm_num)]

/-- Exact norm of the collapsed vector: `‖collapseFirstOp b boxGHZState‖ = 1 / √2`. -/
theorem norm_collapseFirstOp_boxGHZState (b : Bool) :
    ‖collapseFirstOp b boxGHZState‖ = 1 / Real.sqrt 2 :=
  (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <|
    (norm_sq_collapseFirstOp_boxGHZState b).trans <| by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

/-- The collapsed state `collapseFirstOp b boxGHZState` is nonzero. -/
theorem collapseFirstOp_boxGHZState_ne_zero (b : Bool) : collapseFirstOp b boxGHZState ≠ 0 := by
  intro h
  have h0 : ‖collapseFirstOp b boxGHZState‖ = 0 := by rw [h, norm_zero]
  have hsq := norm_sq_collapseFirstOp_boxGHZState b
  rw [h0] at hsq; norm_num at hsq

/-- `collapsedBoxGHZ b` is a unit vector: `‖collapsedBoxGHZ b‖ = 1`. -/
@[simp] theorem norm_collapsedBoxGHZ (b : Bool) : ‖collapsedBoxGHZ b‖ = 1 := by
  rw [collapsedBoxGHZ_def, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (collapseFirstOp_boxGHZState_ne_zero b))]

/-- Exact conditional two-particle expectation in the collapsed state `collapsedBoxGHZ b`
(`L553–572`, `L607–619`): for mass `m ≠ 0` and time `s`,
`⟨collapsedBoxGHZ b | I ⊗ σ_s ⊗ σ_s | collapsedBoxGHZ b⟩ = ± (-cos((3/(2m)) (2s)) (8/(3π))³)`. -/
theorem inner_collapsedBoxGHZ_sigmaAtWith (b : Bool) {m : ℝ} (hm : m ≠ 0) (s : ℝ) :
    ⟪collapsedBoxGHZ b,
        threeBoxOp (.id ℂ BoxHilbert) (sigmaAtWith m s) (sigmaAtWith m s)
          (collapsedBoxGHZ b)⟫_ℂ =
      (if b then (-1 : ℂ) else 1) *
        (-((Real.cos ((3 / (2 * m)) * (2 * s)) * (8 / (3 * Real.pi)) ^ 3 : ℝ) : ℂ)) := by
  have hscale : ((‖collapseFirstOp b boxGHZState‖⁻¹ : ℝ) : ℂ) *
      ((‖collapseFirstOp b boxGHZState‖⁻¹ : ℝ) : ℂ) = (2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, ← sq, norm_sq_collapseFirstOp_boxGHZState]
    norm_num
  have hcomp :
      collapseFirstOp b ∘L threeBoxOp (.id ℂ BoxHilbert) (sigmaAtWith m s) (sigmaAtWith m s) ∘L
        collapseFirstOp b =
      threeBoxOp (projHalfOp b) (sigmaAtWith m s) (sigmaAtWith m s) := by
    have hidL : ContinuousLinearMap.id ℂ BoxHilbert ∘L sigmaAtWith m s = sigmaAtWith m s :=
      ContinuousLinearMap.id_comp _
    have hidR : sigmaAtWith m s ∘L ContinuousLinearMap.id ℂ BoxHilbert = sigmaAtWith m s :=
      ContinuousLinearMap.comp_id _
    have hid : ContinuousLinearMap.id ℂ BoxHilbert ∘L projHalfOp b = projHalfOp b :=
      ContinuousLinearMap.id_comp _
    rw [collapseFirstOp_def, ← threeBoxOp_comp, ← threeBoxOp_comp, hidR, hidL, hid,
      projHalfOp_comp_self]
  have heq :
      ⟪collapseFirstOp b boxGHZState,
          threeBoxOp (.id ℂ BoxHilbert) (sigmaAtWith m s) (sigmaAtWith m s)
            (collapseFirstOp b boxGHZState)⟫_ℂ =
        ((1 / 2 : ℂ) * (if b then (-1 : ℂ) else 1)) *
          (-((Real.cos ((3 / (2 * m)) * (2 * s)) * (8 / (3 * Real.pi)) ^ 3 : ℝ) : ℂ)) := by
    have hadj : (collapseFirstOp b).adjoint = collapseFirstOp b :=
      (isSelfAdjoint_collapseFirstOp b).adjoint_eq
    calc ⟪collapseFirstOp b boxGHZState,
            threeBoxOp (.id ℂ BoxHilbert) (sigmaAtWith m s) (sigmaAtWith m s)
              (collapseFirstOp b boxGHZState)⟫_ℂ
        = ⟪boxGHZState, ((collapseFirstOp b).adjoint ∘L
            (threeBoxOp (.id ℂ BoxHilbert) (sigmaAtWith m s) (sigmaAtWith m s) ∘L
              collapseFirstOp b)) boxGHZState⟫_ℂ := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪boxGHZState, threeBoxOp (projHalfOp b) (sigmaAtWith m s) (sigmaAtWith m s)
            boxGHZState⟫_ℂ := by rw [hadj, hcomp]
      _ = (1 / 2 : ℂ) * ⟪boxGHZState,
              threeBoxOp (.id ℂ BoxHilbert) (sigmaAtWith m s) (sigmaAtWith m s) boxGHZState⟫_ℂ +
            ((1 / 2 : ℂ) * (if b then (-1 : ℂ) else 1)) *
              ⟪boxGHZState, threeBoxOp (sigmaAtWith m 0) (sigmaAtWith m s) (sigmaAtWith m s)
                boxGHZState⟫_ℂ := by
          rw [collapseFirstOp_split, add_apply, smul_apply, smul_apply, sigmaAtWith_zero,
            inner_add_right, inner_smul_right, inner_smul_right]
      _ = _ := by
          have h0 := (inner_boxGHZState_single_and_two_body_zero m s s).2.2.2.2.2
          have ht := inner_boxGHZState_sigmaAtWith_triple hm 0 s s
          rw [zero_add, ← two_mul] at ht
          rw [h0, ht, mul_zero, zero_add]
  rw [collapsedBoxGHZ_def, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, hscale, heq]
  ring

/-- Mass `1/2` specialization of `inner_collapsedBoxGHZ_sigmaAtWith`:
`⟨collapsedBoxGHZ b | I ⊗ σ_s ⊗ σ_s | collapsedBoxGHZ b⟩ = ± (-cos(6s) (8/(3π))³)`. -/
theorem inner_collapsedBoxGHZ_sigmaAt (b : Bool) (s : ℝ) :
    ⟪collapsedBoxGHZ b,
        threeBoxOp (.id ℂ BoxHilbert) (sigmaAt s) (sigmaAt s) (collapsedBoxGHZ b)⟫_ℂ =
      (if b then (-1 : ℂ) else 1) *
        (-((Real.cos (6 * s) * (8 / (3 * Real.pi)) ^ 3 : ℝ) : ℂ)) := by
  simpa only [sigmaAt_def, show (3 : ℝ) / (2 * (1 / 2 : ℝ)) * (2 * s) = 6 * s by ring] using
    inner_collapsedBoxGHZ_sigmaAtWith b (m := (1 / 2 : ℝ)) (by norm_num) s

/-- **Reproduction of Fig. 5's blue two-time curve via collapse (`L566–572`, `L607–619`)**:
averaging the collapsed two-particle expectation weighted by Born probabilities `1/2` and outcome
signs `±1` equals `⟨Ψ_GHZ | σ_0 ⊗ σ_s ⊗ σ_s | Ψ_GHZ⟩ = -cos((3/(2m)) (2s)) (8/(3π))³`. -/
theorem weighted_collapsedBoxGHZ_reproduces_twoTime {m : ℝ} (hm : m ≠ 0) (s : ℝ) :
    (1 / 2 : ℂ) * (1 : ℂ) *
        ⟪collapsedBoxGHZ false,
          threeBoxOp (.id ℂ BoxHilbert) (sigmaAtWith m s) (sigmaAtWith m s)
            (collapsedBoxGHZ false)⟫_ℂ +
      (1 / 2 : ℂ) * (-1 : ℂ) *
        ⟪collapsedBoxGHZ true,
          threeBoxOp (.id ℂ BoxHilbert) (sigmaAtWith m s) (sigmaAtWith m s)
            (collapsedBoxGHZ true)⟫_ℂ =
      ⟪boxGHZState, threeBoxOp (sigmaAtWith m 0) (sigmaAtWith m s) (sigmaAtWith m s)
        boxGHZState⟫_ℂ ∧
    ⟪boxGHZState, threeBoxOp (sigmaAtWith m 0) (sigmaAtWith m s) (sigmaAtWith m s)
        boxGHZState⟫_ℂ =
      -((Real.cos ((3 / (2 * m)) * (2 * s)) * (8 / (3 * Real.pi)) ^ 3 : ℝ) : ℂ) := by
  have htriple := inner_boxGHZState_sigmaAtWith_triple hm 0 s s
  rw [zero_add, ← two_mul] at htriple
  refine ⟨?_, htriple⟩
  rw [inner_collapsedBoxGHZ_sigmaAtWith false hm s,
    inner_collapsedBoxGHZ_sigmaAtWith true hm s, htriple]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- Three-particle unitary Schrödinger evolution operator `U_m(-s) ⊗̂ U_m(-s) ⊗̂ U_m(-s)` on
`ThreeBoxTensor`. -/
def threeBoxTimeEvolution (m s : ℝ) : ThreeBoxTensor ≃ₗᵢ[ℂ] ThreeBoxTensor :=
  HilbertTensor.congrIsometry (dirichletEvolution m (-s))
    (HilbertTensor.congrIsometry (dirichletEvolution m (-s)) (dirichletEvolution m (-s)))

/-- Definitional expansion of `threeBoxTimeEvolution`. -/
theorem threeBoxTimeEvolution_def (m s : ℝ) :
    threeBoxTimeEvolution m s = HilbertTensor.congrIsometry (dirichletEvolution m (-s))
      (HilbertTensor.congrIsometry (dirichletEvolution m (-s)) (dirichletEvolution m (-s))) := by
  rfl

private lemma threeBoxTimeEvolution_coe (m s : ℝ) :
    ((threeBoxTimeEvolution m s).toLinearIsometry.toContinuousLinearMap :
        ThreeBoxTensor →L[ℂ] ThreeBoxTensor) =
      threeBoxOp (dirichletEvolution m (-s)).toLinearIsometry.toContinuousLinearMap
        (dirichletEvolution m (-s)).toLinearIsometry.toContinuousLinearMap
        (dirichletEvolution m (-s)).toLinearIsometry.toContinuousLinearMap := by
  refine HilbertTensor.hom_ext_threefold fun u v w ↦ ?_
  change threeBoxTimeEvolution m s (tmul ℂ u (tmul ℂ v w)) = _
  rw [threeBoxTimeEvolution_def, HilbertTensor.congrIsometry_tmul, HilbertTensor.congrIsometry_tmul,
    threeBoxOp_tmul]
  rfl

/-- Evolving the collapsed state `collapsedBoxGHZ b` forward by time `s` and measuring equal-time
`I ⊗ σ_0 ⊗ σ_0` reproduces the collapsed two-time correlation `(±1)(-cos(2 ΔE s)(8/(3π))³)`,
whereas evolving the uncollapsed `boxGHZState` gives zero two-particle expectation. -/
theorem collapsedBoxGHZ_schrodinger_evolved_correlation (b : Bool) {m : ℝ} (hm : m ≠ 0) (s : ℝ) :
    ⟪threeBoxTimeEvolution m s (collapsedBoxGHZ b),
        threeBoxOp (.id ℂ BoxHilbert) sigmaOp sigmaOp
          (threeBoxTimeEvolution m s (collapsedBoxGHZ b))⟫_ℂ =
      (if b then (-1 : ℂ) else 1) *
        (-((Real.cos ((3 / (2 * m)) * (2 * s)) * (8 / (3 * Real.pi)) ^ 3 : ℝ) : ℂ)) ∧
    ⟪threeBoxTimeEvolution m s boxGHZState,
        threeBoxOp (.id ℂ BoxHilbert) sigmaOp sigmaOp
          (threeBoxTimeEvolution m s boxGHZState)⟫_ℂ = 0 := by
  let U : BoxHilbert →L[ℂ] BoxHilbert :=
    (dirichletEvolution m (-s)).toLinearIsometry.toContinuousLinearMap
  have hU_adj : U.adjoint = (dirichletEvolution m s).toLinearIsometry.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun φ ↦ ext_inner_right ℂ fun ψ ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [U, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    rw [← (dirichletEvolution m s).inner_map_map φ (dirichletEvolution m (-s) ψ),
      ← dirichletEvolution_symm, LinearIsometryEquiv.apply_symm_apply]
  have hconj_op :
      ((threeBoxOp U U U).adjoint ∘L threeBoxOp (.id ℂ BoxHilbert) sigmaOp sigmaOp) ∘L
          threeBoxOp U U U =
        threeBoxOp (.id ℂ BoxHilbert) (sigmaAtWith m (-s)) (sigmaAtWith m (-s)) := by
    rw [ContinuousLinearMap.comp_assoc, threeBoxOp_def, HilbertTensor.adjoint_mapL,
      HilbertTensor.adjoint_mapL, hU_adj, ← threeBoxOp_def, ← threeBoxOp_def, ← threeBoxOp_comp,
      ← threeBoxOp_comp]
    have hUU : (dirichletEvolution m s).toLinearIsometry.toContinuousLinearMap ∘L
        (.id ℂ BoxHilbert ∘L U) = .id ℂ BoxHilbert := by
      refine ContinuousLinearMap.ext fun φ ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, U,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
      rw [← dirichletEvolution_symm, LinearIsometryEquiv.apply_symm_apply]
    have hUsig :
        (dirichletEvolution m s).toLinearIsometry.toContinuousLinearMap ∘L (sigmaOp ∘L U) =
          sigmaAtWith m (-s) := by
      refine ContinuousLinearMap.ext fun φ ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, sigmaAtWith_apply, U,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        neg_neg]
    rw [hUU, hUsig]
  have hre : ∀ ψ : ThreeBoxTensor,
      ⟪threeBoxTimeEvolution m s ψ,
          threeBoxOp (.id ℂ BoxHilbert) sigmaOp sigmaOp (threeBoxTimeEvolution m s ψ)⟫_ℂ =
        ⟪ψ, threeBoxOp (.id ℂ BoxHilbert) (sigmaAtWith m (-s)) (sigmaAtWith m (-s)) ψ⟫_ℂ := by
    intro ψ
    have hmove : (threeBoxTimeEvolution m s ψ) = threeBoxOp U U U ψ := by
      simpa [U] using DFunLike.congr_fun (threeBoxTimeEvolution_coe m s) ψ
    rw [hmove, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply, hconj_op]
  refine ⟨?_, ?_⟩
  · rw [hre, inner_collapsedBoxGHZ_sigmaAtWith b hm (-s),
      show (3 / (2 * m)) * (2 * -s) = -((3 / (2 * m)) * (2 * s)) by ring, Real.cos_neg]
  · rw [hre]; exact (inner_boxGHZState_single_and_two_body_zero m (-s) (-s)).2.2.2.2.2

/-! ### 2. Schrödinger PDE independence from Bohmian particle positions (`L579–588`) -/

/-- Any cocycle characteristic flow on `I × U` separates distinct initial positions `x₁ ≠ x₂` at
every time `t ∈ I`, while both particles follow the same velocity field `v`. -/
theorem charFlow_injective_of_cocycle {d : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hξ : IsCharFlowOn v I U ξ)
    (hcocycle : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ∀ x ∈ U, ξ b (ξ a x b) c = ξ a x c)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U) (hne : x₁ ≠ x₂) :
    ξ t₀ x₁ t ≠ ξ t₀ x₂ t := by
  intro heq
  apply hne
  calc x₁ = ξ t₀ x₁ t₀ := (hξ.init ht₀ hx₁).symm
    _ = ξ t (ξ t₀ x₁ t) t₀ := (hcocycle t₀ ht₀ t ht t₀ ht₀ x₁ hx₁).symm
    _ = ξ t (ξ t₀ x₂ t) t₀ := by rw [heq]
    _ = ξ t₀ x₂ t₀ := hcocycle t₀ ht₀ t ht t₀ ht₀ x₂ hx₂
    _ = x₂ := hξ.init ht₀ hx₂

/-- **Non-feedback of Bohmian trajectories onto the Schrödinger wavefunction (`L579–588`)**:
given a nonvanishing Schrödinger PDE solution `ψ` on `I × U` and its guiding characteristic flow
`ξ`, two distinct initial configurations `x₁ ≠ x₂` in `U` evolve along trajectories `ξ t₀ x₁`,
`ξ t₀ x₂` that remain strictly separated for all `t ∈ I`, both solve the identical guiding ODE
sourced by `bohmVelocity m ψ`, and `bohmDensity ψ` satisfies the single continuity equation for
`bohmVelocity m ψ` independently of the particle positions. -/
theorem distinct_trajectories_guided_by_same_schrodinger_wavefun {d : ℕ}
    {m : Fin d → ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hU : IsOpen U) (hm : ∀ i, m i ≠ 0)
    (hsol : IsClassicalSchrodingerSolution m V I U ψ)
    (hψ_ne : ∀ t ∈ I, ∀ x ∈ U, ψ t x ≠ 0)
    (hξ : IsCharFlowOn (bohmVelocity m ψ) I U ξ)
    (hcocycle : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ∀ x ∈ U, ξ b (ξ a x b) c = ξ a x c)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U) (hne : x₁ ≠ x₂) :
    IsClassicalContinuityEquation (bohmVelocity m ψ) I U (bohmDensity ψ) ∧
      (∀ t ∈ I, HasDerivWithinAt (fun s ↦ ξ t₀ x₁ s) (bohmVelocity m ψ t (ξ t₀ x₁ t)) I t) ∧
      (∀ t ∈ I, HasDerivWithinAt (fun s ↦ ξ t₀ x₂ s) (bohmVelocity m ψ t (ξ t₀ x₂ t)) I t) ∧
      (∀ t ∈ I, ξ t₀ x₁ t ≠ ξ t₀ x₂ t) :=
  ⟨isClassicalContinuityEquation_bohmDensity hU hm hsol hψ_ne,
    fun _ ht ↦ hξ.hasDerivWithinAt ht₀ hx₁ ht,
    fun _ ht ↦ hξ.hasDerivWithinAt ht₀ hx₂ ht,
    fun _ ht ↦ charFlow_injective_of_cocycle hξ hcocycle ht₀ ht hx₁ hx₂ hne⟩

/-- On the open core cube `U₀ = {x | ∀ i, |x i| < π / 12} ⊆ interior boxCube`, the time-dependent
box GHZ wavefunction `boxGHZWavefunTimeWith m t x` is nowhere vanishing for every `m` and `t`. -/
theorem boxGHZWavefunTimeWith_ne_zero_near_zero (m t : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ i : Fin 3, |x i| < Real.pi / 12) :
    boxGHZWavefunTimeWith m t x ≠ 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs_pos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (div_pos two_pos hpi)
  have hg_lb : ∀ r : ℝ, |r| < Real.pi / 12 →
      Real.sqrt (2 / Real.pi) * (Real.sqrt 2 / 2) ≤ ‖groundWavefun r‖ := fun r hr ↦ by
    have hmem1 : |r| ∈ Set.Icc (0 : ℝ) Real.pi := ⟨abs_nonneg r, by linarith⟩
    have hmem2 : Real.pi / 4 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
    have hcos : Real.cos (Real.pi / 4) ≤ Real.cos r := by
      rw [← Real.cos_abs r]
      exact Real.strictAntiOn_cos.antitoneOn hmem1 hmem2 (by linarith)
    rw [Real.cos_pi_div_four] at hcos
    rw [groundWavefun_apply, Complex.norm_real, Real.norm_eq_abs]
    exact le_trans (mul_le_mul_of_nonneg_left hcos hs_pos.le)
      (le_abs_self (Real.sqrt (2 / Real.pi) * Real.cos r))
  have he_ub : ∀ r : ℝ, |r| < Real.pi / 12 →
      ‖excitedWavefun r‖ ≤ Real.sqrt (2 / Real.pi) * (1 / 2) := fun r hr ↦ by
    have hr' := abs_lt.mp hr
    have hmem : 2 * r ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
    have hsin_le : Real.sin (2 * r) ≤ 1 / 2 := by
      rw [← Real.sin_pi_div_six]
      exact Real.strictMonoOn_sin.monotoneOn hmem ⟨by linarith, by linarith⟩ (by linarith)
    have hsin_ge : -(1 / 2 : ℝ) ≤ Real.sin (2 * r) := by
      have hle : Real.sin (-(Real.pi / 6)) ≤ Real.sin (2 * r) :=
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ hmem (by linarith)
      rwa [Real.sin_neg, Real.sin_pi_div_six] at hle
    rw [excitedWavefun_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hs_pos.le]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, hsin_le⟩) hs_pos.le
  have hexp_norm : ∀ θ : ℝ, ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := fun θ ↦ by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have h1_norm : Real.sqrt (2 / Real.pi) ^ 3 * (Real.sqrt 2 / 2) ^ 3 ≤
      ‖Complex.exp (-Complex.I * ((3 * dirichletEnergy m 1 * t : ℝ) : ℂ)) *
        groundWavefun (x 0) * groundWavefun (x 1) * groundWavefun (x 2)‖ := by
    simp only [norm_mul, hexp_norm, one_mul]
    have hr0 : 0 ≤ Real.sqrt (2 / Real.pi) * (Real.sqrt 2 / 2) := by positivity
    calc Real.sqrt (2 / Real.pi) ^ 3 * (Real.sqrt 2 / 2) ^ 3
        = (Real.sqrt (2 / Real.pi) * (Real.sqrt 2 / 2)) *
            (Real.sqrt (2 / Real.pi) * (Real.sqrt 2 / 2)) *
            (Real.sqrt (2 / Real.pi) * (Real.sqrt 2 / 2)) := by ring
      _ ≤ ‖groundWavefun (x 0)‖ * ‖groundWavefun (x 1)‖ * ‖groundWavefun (x 2)‖ :=
          mul_le_mul (mul_le_mul (hg_lb (x 0) (hx 0)) (hg_lb (x 1) (hx 1)) hr0 (norm_nonneg _))
            (hg_lb (x 2) (hx 2)) hr0 (by positivity)
  have h2_norm : ‖Complex.exp (-Complex.I * ((3 * dirichletEnergy m 2 * t : ℝ) : ℂ)) *
        excitedWavefun (x 0) * excitedWavefun (x 1) * excitedWavefun (x 2)‖ ≤
      Real.sqrt (2 / Real.pi) ^ 3 * (1 / 2) ^ 3 := by
    simp only [norm_mul, hexp_norm, one_mul]
    calc ‖excitedWavefun (x 0)‖ * ‖excitedWavefun (x 1)‖ * ‖excitedWavefun (x 2)‖
        ≤ (Real.sqrt (2 / Real.pi) * (1 / 2)) * (Real.sqrt (2 / Real.pi) * (1 / 2)) *
            (Real.sqrt (2 / Real.pi) * (1 / 2)) :=
          mul_le_mul (mul_le_mul (he_ub (x 0) (hx 0)) (he_ub (x 1) (hx 1))
            (norm_nonneg _) (by positivity)) (he_ub (x 2) (hx 2)) (norm_nonneg _) (by positivity)
      _ = Real.sqrt (2 / Real.pi) ^ 3 * (1 / 2) ^ 3 := by ring
  have hsqrt2 : (1 : ℝ) / 2 < Real.sqrt 2 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hpow : (1 / 2 : ℝ) ^ 3 < (Real.sqrt 2 / 2) ^ 3 := by gcongr
  have hgap :
      ‖Complex.exp (-Complex.I * ((3 * dirichletEnergy m 2 * t : ℝ) : ℂ)) *
          excitedWavefun (x 0) * excitedWavefun (x 1) * excitedWavefun (x 2)‖ <
        ‖Complex.exp (-Complex.I * ((3 * dirichletEnergy m 1 * t : ℝ) : ℂ)) *
          groundWavefun (x 0) * groundWavefun (x 1) * groundWavefun (x 2)‖ := by
    have hs3 : 0 < Real.sqrt (2 / Real.pi) ^ 3 := pow_pos hs_pos 3
    nlinarith
  intro hzero
  rw [boxGHZWavefunTimeWith_apply] at hzero
  have hh0 : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Real.sqrt_ne_zero'.mpr two_pos))
  rcases mul_eq_zero.mp hzero with hc | hsub
  · exact hh0 hc
  · have heq := sub_eq_zero.mp hsub; rw [heq] at hgap; exact lt_irrefl _ hgap

/-- On any open set `U` where `boxGHZWavefunTime` does not vanish (and in particular on the core
cube `|x i| < π / 12`), `bohmDensity boxGHZWavefunTime` solves the 3D continuity equation for
`bohmVelocity (fun _ ↦ 1 / 2) boxGHZWavefunTime`. -/
theorem isClassicalContinuityEquation_boxGHZWavefunTime
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hψ_ne : ∀ t : ℝ, ∀ x ∈ U, boxGHZWavefunTime t x ≠ 0) :
    IsClassicalContinuityEquation (bohmVelocity (fun _ ↦ 1 / 2) boxGHZWavefunTime)
      Set.univ U (bohmDensity boxGHZWavefunTime) :=
  isClassicalContinuityEquation_bohmDensity hU (fun _ ↦ by norm_num)
    ((isClassicalSchrodingerSolution_iff _ _ _ _ _).mpr fun t ht x _ ↦
      (isClassicalSchrodingerSolution_iff _ _ _ _ _).mp
        isClassicalSchrodingerSolution_boxGHZWavefunTime t ht x (Set.mem_univ x))
    (fun t _ x hx ↦ hψ_ne t x hx)

/-- Concrete open-domain continuity witness: `boxGHZWavefunTime` solves the 3D Schrödinger
continuity equation on the nonempty open core cube `{x | ∀ i, |x i| < π / 12} ⊆ boxCube`. -/
theorem isClassicalContinuityEquation_boxGHZWavefunTime_core :
    let U₀ : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∀ i : Fin 3, |x i| < Real.pi / 12}
    IsOpen U₀ ∧ U₀.Nonempty ∧ U₀ ⊆ boxCube ∧
      IsClassicalContinuityEquation (bohmVelocity (fun _ ↦ 1 / 2) boxGHZWavefunTime)
        Set.univ U₀ (bohmDensity boxGHZWavefunTime) := by
  let U₀ : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∀ i : Fin 3, |x i| < Real.pi / 12}
  have hU₀_eq : U₀ = ⋂ i : Fin 3, (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) ⁻¹'
      Set.Ioo (-Real.pi / 12) (Real.pi / 12) := by
    ext x
    simp only [U₀, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioo, abs_lt]
    constructor <;> intro h i <;> [exact ⟨by linarith [h i], (h i).2⟩;
      exact ⟨by linarith [(h i).1], (h i).2⟩]
  have hU₀_open : IsOpen U₀ := by
    rw [hU₀_eq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ U₀ := fun _ ↦ by
    simp only [PiLp.zero_apply, abs_zero]
    exact div_pos Real.pi_pos (by norm_num)
  have hU₀_sub : U₀ ⊆ boxCube := fun x hx ↦ by
    rw [mem_boxCube_iff]
    intro i
    have hi := abs_lt.mp (hx i)
    rw [boxSet_def, Set.mem_Icc]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact ⟨hU₀_open, ⟨0, h0_mem⟩, hU₀_sub,
    isClassicalContinuityEquation_boxGHZWavefunTime hU₀_open fun t x hx ↦ by
      rw [boxGHZWavefunTime_def]
      exact boxGHZWavefunTimeWith_ne_zero_near_zero (1 / 2) t hx⟩

/-- Concrete box-GHZ witness (`L579–588`): on `I = [π / 36, π / 12] ⊂ (0, π / 9)`, two
distinct integral trajectories `q₁, q₂ : ℝ → EuclideanSpace ℝ (Fin 3)` generated by `boxGHZFlow`
from `(0, ±π / 4, π / 4)` at `t₀ = π / 18` remain in `openBoxCube ⊆ interior boxCube`, satisfy
the guiding ODE `qᵢ' = v(t, qᵢ)` for `boxGHZWavefunTime`, solve the continuity equation, and have
nonzero distinct velocities at `t₀ = π / 18`. -/
theorem boxGHZWavefunTime_two_trajectories_same_wavefun :
    let I : Set ℝ := Set.Icc (Real.pi / 36) (Real.pi / 12)
    ∃ q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ t ∈ I, q₁ t ∈ openBoxCube ∧ q₂ t ∈ openBoxCube) ∧
      (∀ t ∈ I, q₁ t ∈ interior boxCube ∧ q₂ t ∈ interior boxCube) ∧
      (∀ t ∈ I, boxGHZWavefunTime t (q₁ t) ≠ 0 ∧ boxGHZWavefunTime t (q₂ t) ≠ 0) ∧
      (∀ t ∈ I, q₁ t ≠ q₂ t) ∧
      IsClassicalSchrodingerSolution (fun _ ↦ 1 / 2) (fun _ ↦ 0) Set.univ Set.univ
        boxGHZWavefunTime ∧
      IsClassicalContinuityEquation (bohmVelocity (fun _ ↦ 1 / 2) boxGHZWavefunTime)
        I openBoxCube (bohmDensity boxGHZWavefunTime) ∧
      (∀ t ∈ I, HasDerivWithinAt q₁
        (bohmVelocity (fun _ ↦ 1 / 2) boxGHZWavefunTime t (q₁ t)) I t) ∧
      (∀ t ∈ I, HasDerivWithinAt q₂
        (bohmVelocity (fun _ ↦ 1 / 2) boxGHZWavefunTime t (q₂ t)) I t) ∧
      (∀ t ∈ Set.Ioo (Real.pi / 36) (Real.pi / 12), HasDerivAt q₁
        (bohmVelocity (fun _ ↦ 1 / 2) boxGHZWavefunTime t (q₁ t)) t) ∧
      (∀ t ∈ Set.Ioo (Real.pi / 36) (Real.pi / 12), HasDerivAt q₂
        (bohmVelocity (fun _ ↦ 1 / 2) boxGHZWavefunTime t (q₂ t)) t) ∧
      bohmVelocity (fun _ ↦ 1 / 2) boxGHZWavefunTime (Real.pi / 18) (q₁ (Real.pi / 18)) ≠
        bohmVelocity (fun _ ↦ 1 / 2) boxGHZWavefunTime (Real.pi / 18) (q₂ (Real.pi / 18)) ∧
      bohmVelocity (fun _ ↦ 1 / 2) boxGHZWavefunTime (Real.pi / 18) (q₁ (Real.pi / 18)) ≠ 0 ∧
      bohmVelocity (fun _ ↦ 1 / 2) boxGHZWavefunTime (Real.pi / 18) (q₂ (Real.pi / 18)) ≠ 0 := by
  intro I
  let a : ℝ := Real.pi / 36
  let b : ℝ := Real.pi / 12
  let t₀ : ℝ := Real.pi / 18
  let x₁ : EuclideanSpace ℝ (Fin 3) :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, Real.pi / 4, Real.pi / 4]
  let x₂ : EuclideanSpace ℝ (Fin 3) :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, -(Real.pi / 4), Real.pi / 4]
  let q₁ : ℝ → EuclideanSpace ℝ (Fin 3) := boxGHZFlow a b t₀ x₁
  let q₂ : ℝ → EuclideanSpace ℝ (Fin 3) := boxGHZFlow a b t₀ x₂
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hb : b < Real.pi / 9 := by dsimp [b]; linarith
  have ht₀ : t₀ ∈ I := ⟨by dsimp [a, t₀]; linarith, by dsimp [b, t₀]; linarith⟩
  have ht₀_oo : t₀ ∈ Set.Ioo 0 (Real.pi / 9) := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have hI_oo : I ⊆ Set.Ioo 0 (Real.pi / 9) := fun _ ht ↦
    ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
  have hx₁ : x₁ ∈ openBoxCube := mem_openBoxCube_iff.mpr fun i ↦ by
    fin_cases i <;> dsimp [x₁] <;> exact ⟨by linarith, by linarith⟩
  have hx₂ : x₂ ∈ openBoxCube := mem_openBoxCube_iff.mpr fun i ↦ by
    fin_cases i <;> dsimp [x₂] <;> exact ⟨by linarith, by linarith⟩
  have hne : x₁ ≠ x₂ := fun h ↦ by
    have h1 : x₁ 1 = x₂ 1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h
    change Real.pi / 4 = -(Real.pi / 4) at h1
    linarith
  have hq₁_mem : ∀ t ∈ I, q₁ t ∈ openBoxCube := fun _ ht ↦
    boxGHZFlow_mem_openBoxCube ha hab hb ht₀ ht hx₁
  have hq₂_mem : ∀ t ∈ I, q₂ t ∈ openBoxCube := fun _ ht ↦
    boxGHZFlow_mem_openBoxCube ha hab hb ht₀ ht hx₂
  have hsolI : IsClassicalSchrodingerSolution (fun _ ↦ 1 / 2) (fun _ ↦ 0)
      I openBoxCube boxGHZWavefunTime := by
    rw [isClassicalSchrodingerSolution_iff]
    intro t _ x _
    have hs := (isClassicalSchrodingerSolution_iff _ _ _ _ _).mp
      isClassicalSchrodingerSolution_boxGHZWavefunTime t (Set.mem_univ t) x (Set.mem_univ x)
    exact ⟨hs.1.mono (Set.subset_univ _), hs.2⟩
  obtain ⟨hcont, hd₁, hd₂, hsep⟩ := distinct_trajectories_guided_by_same_schrodinger_wavefun
    isOpen_openBoxCube (fun _ ↦ by norm_num) hsolI
    (fun t ht _ hx ↦ boxGHZWavefunTime_ne_zero_of_mem (hI_oo ht) hx)
    (isCharFlowOn_boxGHZFlow ha hab hb)
    (fun _ hs₁ _ hs₂ _ hs₃ x _ ↦ boxGHZFlow_cocycle ha hab hb hs₁ hs₂ hs₃ x) ht₀ hx₁ hx₂ hne
  have hden : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 = 0 → boxGHZDenom t₀ x = 1 := fun x hx0 ↦ by
    rw [boxGHZDenom_apply, hx0, Real.sin_zero]; ring
  have hv₁ : bohmVelocity (fun _ ↦ 1 / 2) boxGHZWavefunTime t₀ (q₁ t₀) 0 = 8 := by
    have hx_c : x₁ 0 = 0 ∧ x₁ 1 = Real.pi / 4 ∧ x₁ 2 = Real.pi / 4 := ⟨rfl, rfl, rfl⟩
    rw [show q₁ t₀ = x₁ from boxGHZFlow_init a b ht₀ x₁,
      bohmVelocity_boxGHZWavefunTime_eq ht₀_oo hx₁, boxGHZGuideField_apply, hden x₁ rfl,
      show 9 * t₀ = Real.pi / 2 by dsimp [t₀]; ring, hx_c.1, hx_c.2.1, hx_c.2.2,
      Real.sin_pi_div_two, Real.cos_zero, Real.sin_pi_div_four]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hv₂ : bohmVelocity (fun _ ↦ 1 / 2) boxGHZWavefunTime t₀ (q₂ t₀) 0 = -8 := by
    have hx_c : x₂ 0 = 0 ∧ x₂ 1 = -(Real.pi / 4) ∧ x₂ 2 = Real.pi / 4 := ⟨rfl, rfl, rfl⟩
    rw [show q₂ t₀ = x₂ from boxGHZFlow_init a b ht₀ x₂,
      bohmVelocity_boxGHZWavefunTime_eq ht₀_oo hx₂, boxGHZGuideField_apply, hden x₂ rfl,
      show 9 * t₀ = Real.pi / 2 by dsimp [t₀]; ring, hx_c.1, hx_c.2.1, hx_c.2.2,
      Real.sin_pi_div_two, Real.cos_zero, Real.sin_neg, Real.sin_pi_div_four]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨q₁, q₂, fun t ht ↦ ⟨hq₁_mem t ht, hq₂_mem t ht⟩,
    fun t ht ↦ ⟨openBoxCube_subset_interior (hq₁_mem t ht),
      openBoxCube_subset_interior (hq₂_mem t ht)⟩,
    fun t ht ↦ ⟨boxGHZWavefunTime_ne_zero_of_mem (hI_oo ht) (hq₁_mem t ht),
      boxGHZWavefunTime_ne_zero_of_mem (hI_oo ht) (hq₂_mem t ht)⟩,
    hsep, isClassicalSchrodingerSolution_boxGHZWavefunTime, hcont, hd₁, hd₂,
    fun t ht ↦ (hd₁ t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2),
    fun t ht ↦ (hd₂ t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2),
    fun h ↦ by have h0 := congrArg (fun v ↦ v 0) h; linarith [hv₁, hv₂],
    fun h ↦ by have h0 := congrArg (fun v ↦ v 0) h; rw [hv₁] at h0; norm_num at h0,
    fun h ↦ by have h0 := congrArg (fun v ↦ v 0) h; rw [hv₂] at h0; norm_num at h0⟩

/-- **Erratum #1 (Figs. 4–5, `L474–500`)**: the plotted `t ∈ [0, π/3]` curves in Fig. 4
(equal times `s = t = u`) and Fig. 5 (`t = 0`, `s = u`) evaluate `σ_{m=1}(t)` (`ΔE = 3/2`, giving
zeros at `π/9` and `π/3` and peak `+(8/(3π))³` at `2π/9` in Fig. 4, and zero at `π/6` with peak
`+(8/(3π))³` at `π/3` in Fig. 5), whereas `m = 1/2` (`ΔE = 3`, `L329`) oscillates at twice the
frequency. -/
theorem erratum_1_boxGHZ_m_half_vs_one_at_pi_div_three :
    let c : ℂ := (((8 / (3 * Real.pi)) ^ 3 : ℝ) : ℂ)
    (⟪boxGHZState, threeBoxOp (sigmaAtWith 1 (Real.pi / 9)) (sigmaAtWith 1 (Real.pi / 9))
        (sigmaAtWith 1 (Real.pi / 9)) boxGHZState⟫_ℂ = 0 ∧
      ⟪boxGHZState, threeBoxOp (sigmaAtWith 1 (2 * Real.pi / 9))
        (sigmaAtWith 1 (2 * Real.pi / 9)) (sigmaAtWith 1 (2 * Real.pi / 9))
        boxGHZState⟫_ℂ = c ∧
      ⟪boxGHZState, threeBoxOp (sigmaAtWith 1 (Real.pi / 3)) (sigmaAtWith 1 (Real.pi / 3))
        (sigmaAtWith 1 (Real.pi / 3)) boxGHZState⟫_ℂ = 0 ∧
      ⟪boxGHZState, threeBoxOp (sigmaAt (Real.pi / 9)) (sigmaAt (Real.pi / 9))
        (sigmaAt (Real.pi / 9)) boxGHZState⟫_ℂ = c ∧
      ⟪boxGHZState, threeBoxOp (sigmaAt (2 * Real.pi / 9)) (sigmaAt (2 * Real.pi / 9))
        (sigmaAt (2 * Real.pi / 9)) boxGHZState⟫_ℂ = -c ∧
      ⟪boxGHZState, threeBoxOp (sigmaAt (Real.pi / 3)) (sigmaAt (Real.pi / 3))
        (sigmaAt (Real.pi / 3)) boxGHZState⟫_ℂ = c) ∧
    (⟪boxGHZState, threeBoxOp (sigmaAtWith 1 0) (sigmaAtWith 1 (Real.pi / 6))
        (sigmaAtWith 1 (Real.pi / 6)) boxGHZState⟫_ℂ = 0 ∧
      ⟪boxGHZState, threeBoxOp (sigmaAtWith 1 0) (sigmaAtWith 1 (Real.pi / 3))
        (sigmaAtWith 1 (Real.pi / 3)) boxGHZState⟫_ℂ = c ∧
      ⟪boxGHZState, threeBoxOp (sigmaAt 0) (sigmaAt (Real.pi / 6))
        (sigmaAt (Real.pi / 6)) boxGHZState⟫_ℂ = c ∧
      ⟪boxGHZState, threeBoxOp (sigmaAt 0) (sigmaAt (Real.pi / 3))
        (sigmaAt (Real.pi / 3)) boxGHZState⟫_ℂ = -c) ∧
    (c ≠ 0 ∧ -c ≠ c) := by
  have hc_pos : 0 < (8 / (3 * Real.pi)) ^ 3 := by positivity
  have hc_ne0 : (((8 / (3 * Real.pi)) ^ 3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hneg_ne : -(((8 / (3 * Real.pi)) ^ 3 : ℝ) : ℂ) ≠ (((8 / (3 * Real.pi)) ^ 3 : ℝ) : ℂ) := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.ofReal_re] at hr
    linarith
  have hm1 : ∀ s t u : ℝ, ⟪boxGHZState,
      threeBoxOp (sigmaAtWith 1 s) (sigmaAtWith 1 t) (sigmaAtWith 1 u) boxGHZState⟫_ℂ =
      -((Real.cos (3 / 2 * (s + t + u)) * (8 / (3 * Real.pi)) ^ 3 : ℝ) : ℂ) := fun s t u ↦ by
    simpa [show (3 : ℝ) / (2 * 1) = 3 / 2 by norm_num] using
      inner_boxGHZState_sigmaAtWith_triple one_ne_zero s t u
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, hc_ne0, hneg_ne⟩
  · rw [hm1, show (3 : ℝ) / 2 * (Real.pi / 9 + Real.pi / 9 + Real.pi / 9) = Real.pi / 2 by ring,
      Real.cos_pi_div_two]; simp
  · rw [hm1, show (3 : ℝ) / 2 * (2 * Real.pi / 9 + 2 * Real.pi / 9 + 2 * Real.pi / 9) =
      Real.pi by ring, Real.cos_pi]; push_cast; ring
  · rw [hm1, show (3 : ℝ) / 2 * (Real.pi / 3 + Real.pi / 3 + Real.pi / 3) =
      Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two]; simp
  · rw [inner_boxGHZState_sigmaAt_triple, show 3 * (Real.pi / 9 + Real.pi / 9 + Real.pi / 9) =
      Real.pi by ring, Real.cos_pi]; push_cast; ring
  · rw [inner_boxGHZState_sigmaAt_triple,
      show 3 * (2 * Real.pi / 9 + 2 * Real.pi / 9 + 2 * Real.pi / 9) = 2 * Real.pi by ring,
      Real.cos_two_pi]; push_cast; ring
  · rw [inner_boxGHZState_sigmaAt_triple, show 3 * (Real.pi / 3 + Real.pi / 3 + Real.pi / 3) =
      Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]; push_cast; ring
  · rw [hm1, show (3 : ℝ) / 2 * (0 + Real.pi / 6 + Real.pi / 6) = Real.pi / 2 by ring,
      Real.cos_pi_div_two]; simp
  · rw [hm1, show (3 : ℝ) / 2 * (0 + Real.pi / 3 + Real.pi / 3) = Real.pi by ring,
      Real.cos_pi]; push_cast; ring
  · rw [inner_boxGHZState_sigmaAt_triple, show 3 * (0 + Real.pi / 6 + Real.pi / 6) =
      Real.pi by ring, Real.cos_pi]; push_cast; ring
  · rw [inner_boxGHZState_sigmaAt_triple, show 3 * (0 + Real.pi / 3 + Real.pi / 3) =
      2 * Real.pi by ring, Real.cos_two_pi]; push_cast; ring

/-! ### 3. Single-time commutative C\*-subalgebras and Gelfand–Riesz representation (`L648–653`) -/

private noncomputable def liftRealCMap {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) :
    C(X, ℂ) where
  toFun χ := (f χ : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp f.continuous

private lemma liftRealCMap_add {X : Type*} [TopologicalSpace X] (f g : C(X, ℝ)) :
    liftRealCMap (f + g) = liftRealCMap f + liftRealCMap g := by
  ext χ; simp [liftRealCMap]

private lemma liftRealCMap_smul {X : Type*} [TopologicalSpace X] (r : ℝ) (f : C(X, ℝ)) :
    liftRealCMap (r • f) = (r : ℂ) • liftRealCMap f := by
  ext χ; simp [liftRealCMap]

private lemma liftRealCMap_one {X : Type*} [TopologicalSpace X] :
    liftRealCMap (1 : C(X, ℝ)) = 1 := by
  ext χ; simp [liftRealCMap]

private lemma liftRealCMap_star {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) :
    star (liftRealCMap f) = liftRealCMap f := by
  ext χ; simp [liftRealCMap]

private lemma isSelfAdjoint_gelfand_lift {A : Type*} [CommCStarAlgebra A]
    (h : C(characterSpace ℂ A, ℝ)) :
    IsSelfAdjoint ((gelfandStarTransform A).symm (liftRealCMap h)) := by
  change star ((gelfandStarTransform A).symm (liftRealCMap h)) =
    (gelfandStarTransform A).symm (liftRealCMap h)
  rw [← map_star, liftRealCMap_star]

/-- **Gelfand–Riesz probability representation for commutative unital $C^*$-algebras (`L648–653`)**:
every state `φ ∈ TauCeti.stateSpace A` on a unital commutative complex $C^*$-algebra `A` is
represented by a regular Borel probability measure `μ` on `WeakDual.characterSpace ℂ A` via the
Gelfand transform `gelfandStarTransform A`. -/
theorem stateSpace_exists_probabilityMeasure_on_characterSpace
    (A : Type*) [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [MeasurableSpace (WeakDual.characterSpace ℂ A)] [BorelSpace (WeakDual.characterSpace ℂ A)]
    (φ : WeakDual ℂ A) (hφ : φ ∈ TauCeti.stateSpace A) :
    ∃ μ : Measure (WeakDual.characterSpace ℂ A),
      IsProbabilityMeasure μ ∧ μ.Regular ∧
      (∀ a : A, φ a = ∫ χ : WeakDual.characterSpace ℂ A, gelfandStarTransform A a χ ∂μ) ∧
      (∀ a : A, IsSelfAdjoint a →
        (φ a).im = 0 ∧
        (φ a).re = ∫ χ : WeakDual.characterSpace ℂ A, (gelfandStarTransform A a χ).re ∂μ) := by
  let X := WeakDual.characterSpace ℂ A
  let G := gelfandStarTransform A
  let L : C_c(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ (φ (G.symm (liftRealCMap f.toContinuousMap))).re
      map_add' := fun f g ↦ by
        change (φ (G.symm (liftRealCMap (f.toContinuousMap + g.toContinuousMap)))).re = _
        rw [liftRealCMap_add, map_add, map_add, Complex.add_re]
      map_smul' := fun r f ↦ by
        change (φ (G.symm (liftRealCMap (r • f.toContinuousMap)))).re = _
        rw [liftRealCMap_smul, map_smul, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
        rfl }
  have hL_nonneg : ∀ f : C_c(X, ℝ), 0 ≤ f → 0 ≤ L f := by
    intro f hf
    let s : C(X, ℂ) := ⟨fun χ ↦ ((Real.sqrt (f χ) : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp f.continuous)⟩
    let b : A := G.symm s
    have hprod : star s * s = liftRealCMap f.toContinuousMap := by
      ext χ
      have hfx : 0 ≤ f χ := hf χ
      simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, liftRealCMap,
        ContinuousMap.coe_mk, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, s]
      exact congrArg Complex.ofReal (Real.mul_self_sqrt hfx)
    have hb_sq : star b * b = G.symm (liftRealCMap f.toContinuousMap) := by
      rw [show b = G.symm s from rfl, ← map_star, ← map_mul, hprod]
    have hpos_φ : 0 ≤ φ (G.symm (liftRealCMap f.toContinuousMap)) := by
      rw [← hb_sq]
      exact TauCeti.map_nonneg_of_mem_stateSpace hφ (star_mul_self_nonneg b)
    exact (Complex.nonneg_iff.mp hpos_φ).1
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ L hL_nonneg
  let μ : Measure X := RealRMK.rieszMeasure Λ
  have hμ_reg : μ.Regular := RealRMK.regular_rieszMeasure Λ
  have hμ_fin : IsFiniteMeasure μ := inferInstance
  have h_one_int : ∫ χ : X, (1 : ℝ) ∂μ = 1 := by
    let o : C_c(X, ℝ) := CompactlySupportedContinuousMap.continuousMapEquiv (1 : C(X, ℝ))
    have hI := RealRMK.integral_rieszMeasure Λ o
    change ∫ χ : X, (1 : ℝ) ∂μ = _ at hI
    rw [hI]
    change (φ (G.symm (liftRealCMap (1 : C(X, ℝ))))).re = 1
    rw [liftRealCMap_one, map_one, TauCeti.map_one_of_mem_stateSpace hφ, Complex.one_re]
  have h_univ : μ Set.univ = 1 := by
    have hr : μ.real Set.univ = 1 := by simpa [integral_const] using h_one_int
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ), ← measureReal_def, hr,
      ENNReal.ofReal_one]
  have hμ_prob : IsProbabilityMeasure μ := ⟨h_univ⟩
  have h_real : ∀ h : C(X, ℝ),
      φ (G.symm (liftRealCMap h)) = ((∫ χ : X, h χ ∂μ : ℝ) : ℂ) := fun h ↦ by
    let b : A := G.symm (liftRealCMap h)
    have him : (φ b).im = 0 :=
      (TauCeti.isSelfAdjoint_iff_forall_stateSpace_im_eq_zero.mp (isSelfAdjoint_gelfand_lift h))
        φ hφ
    have hre : (φ b).re = ∫ χ : X, h χ ∂μ := (RealRMK.integral_rieszMeasure Λ
      (CompactlySupportedContinuousMap.continuousMapEquiv h)).symm
    exact Complex.ext hre him
  have h_all : ∀ a : A, φ a = ∫ χ : X, G a χ ∂μ := fun a ↦ by
    let f : C(X, ℂ) := G a
    let fRe : C(X, ℝ) := ⟨fun χ ↦ (f χ).re, Complex.continuous_re.comp f.continuous⟩
    let fIm : C(X, ℝ) := ⟨fun χ ↦ (f χ).im, Complex.continuous_im.comp f.continuous⟩
    have hf_decomp : f = liftRealCMap fRe + Complex.I • liftRealCMap fIm := by
      ext χ
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, liftRealCMap,
        ContinuousMap.coe_mk, fRe, fIm]
      rw [mul_comm Complex.I, Complex.re_add_im]
    have ha_decomp : a = G.symm (liftRealCMap fRe) + Complex.I • G.symm (liftRealCMap fIm) := by
      rw [← map_smul, ← map_add, ← hf_decomp]; exact (G.symm_apply_apply a).symm
    have h_int_re : Integrable fRe μ :=
      fRe.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h_int_im : Integrable fIm μ :=
      fIm.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc φ a
        = φ (G.symm (liftRealCMap fRe)) + Complex.I * φ (G.symm (liftRealCMap fIm)) := by
          conv_lhs => rw [ha_decomp]
          rw [map_add, map_smul, smul_eq_mul]
      _ = ((∫ χ : X, fRe χ ∂μ : ℝ) : ℂ) + Complex.I * ((∫ χ : X, fIm χ ∂μ : ℝ) : ℂ) := by
          rw [h_real fRe, h_real fIm]
      _ = (∫ χ : X, (fRe χ : ℂ) ∂μ) + (∫ χ : X, Complex.I * (fIm χ : ℂ) ∂μ) := by
          rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul]
      _ = ∫ χ : X, ((fRe χ : ℂ) + Complex.I * (fIm χ : ℂ)) ∂μ :=
          (integral_add h_int_re.ofReal (h_int_im.ofReal.const_mul Complex.I)).symm
      _ = ∫ χ : X, G a χ ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun χ ↦ ?_)
          simp only [fRe, fIm, f, ContinuousMap.coe_mk]; rw [mul_comm Complex.I, Complex.re_add_im]
  refine ⟨μ, hμ_prob, hμ_reg, h_all, fun a ha ↦ ?_⟩
  have him : (φ a).im = 0 :=
    (TauCeti.isSelfAdjoint_iff_forall_stateSpace_im_eq_zero.mp ha) φ hφ
  have h_sa : ∀ χ : WeakDual.characterSpace ℂ A, (gelfandStarTransform A a χ).im = 0 := fun χ ↦ by
    have heq : star ((χ : A → ℂ) a) = (χ : A → ℂ) a := by rw [← map_star χ a, ha.star_eq]
    exact Complex.conj_eq_iff_im.mp heq
  have h_eq : ∫ χ : WeakDual.characterSpace ℂ A, gelfandStarTransform A a χ ∂μ =
      ((∫ χ : WeakDual.characterSpace ℂ A, (gelfandStarTransform A a χ).re ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun χ ↦
      Complex.ext rfl ((h_sa χ).trans (Complex.ofReal_im _).symm))
  exact ⟨him, by simpa using congrArg Complex.re ((h_all a).trans h_eq)⟩

/-- Uniqueness of the regular Borel probability measure on `WeakDual.characterSpace ℂ A`
representing a state `φ ∈ TauCeti.stateSpace A`. -/
theorem stateSpace_probabilityMeasure_unique
    (A : Type*) [CommCStarAlgebra A]
    [MeasurableSpace (WeakDual.characterSpace ℂ A)] [BorelSpace (WeakDual.characterSpace ℂ A)]
    (φ : WeakDual ℂ A) {μ₁ μ₂ : Measure (WeakDual.characterSpace ℂ A)}
    [μ₁.Regular] [μ₂.Regular]
    (h₁ : ∀ a : A, φ a = ∫ χ : WeakDual.characterSpace ℂ A, gelfandStarTransform A a χ ∂μ₁)
    (h₂ : ∀ a : A, φ a = ∫ χ : WeakDual.characterSpace ℂ A, gelfandStarTransform A a χ ∂μ₂) :
    μ₁ = μ₂ := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  let a : A := (gelfandStarTransform A).symm (liftRealCMap f.toContinuousMap)
  have hval : ∫ χ, gelfandStarTransform A a χ ∂μ₁ = ∫ χ, gelfandStarTransform A a χ ∂μ₂ :=
    (h₁ a).symm.trans (h₂ a)
  have heq : ∀ μ : Measure (WeakDual.characterSpace ℂ A),
      ((∫ χ, f χ ∂μ : ℝ) : ℂ) = ∫ χ, gelfandStarTransform A a χ ∂μ := fun μ ↦ by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun χ ↦ ?_)
    rw [(gelfandStarTransform A).apply_symm_apply _]; rfl
  exact Complex.ofReal_inj.mp ((heq μ₁).trans (hval.trans (heq μ₂).symm))

/-- Single-time half-interval projector `projAtWith m t b` onto the `+1` (`b = false`) or `-1`
(`b = true`) eigenspace of `sigmaAtWith m t`. -/
def projAtWith (m t : ℝ) (b : Bool) : BoxHilbert →L[ℂ] BoxHilbert :=
  if b then halfProjNegWith m t else halfProjPosWith m t

/-- Definitional expansion of `projAtWith`. -/
theorem projAtWith_def (m t : ℝ) (b : Bool) :
    projAtWith m t b = if b then halfProjNegWith m t else halfProjPosWith m t := by rfl

/-- Mass `1/2` specialization of `projAtWith`. -/
def projAt (t : ℝ) (b : Bool) : BoxHilbert →L[ℂ] BoxHilbert := projAtWith (1 / 2) t b

/-- Definitional expansion of `projAt`. -/
theorem projAt_def (t : ℝ) (b : Bool) : projAt t b = projAtWith (1 / 2) t b := by rfl

/-- `projAtWith m t b` is self-adjoint. -/
theorem isSelfAdjoint_projAtWith (m t : ℝ) (b : Bool) : IsSelfAdjoint (projAtWith m t b) := by
  cases b
  · exact isSelfAdjoint_halfProjPosWith m t
  · exact isSelfAdjoint_halfProjNegWith m t

/-- Orthogonality/idempotence multiplication law for `projAtWith m t`. -/
theorem projAtWith_comp (m t : ℝ) (b₁ b₂ : Bool) :
    projAtWith m t b₁ ∘L projAtWith m t b₂ = if b₁ = b₂ then projAtWith m t b₁ else 0 := by
  cases b₁ <;> cases b₂ <;> simp [projAtWith_def]

/-- Resolution of the identity `projAtWith m t false + projAtWith m t true = I`. -/
theorem projAtWith_false_add_true (m t : ℝ) :
    projAtWith m t false + projAtWith m t true = .id ℂ BoxHilbert :=
  halfProjPosWith_add_halfProjNegWith m t

/-- Difference identity `projAtWith m t false - projAtWith m t true = sigmaAtWith m t`. -/
theorem projAtWith_false_sub_true (m t : ℝ) :
    projAtWith m t false - projAtWith m t true = sigmaAtWith m t :=
  halfProjPosWith_sub_halfProjNegWith m t

/-- Linear combination form of `sigmaAtWith m t` in the spectral projectors `projAtWith m t`. -/
theorem sum_bitSpin_smul_projAtWith (m t : ℝ) :
    ∑ b : Bool, (bitSpin b : ℂ) • projAtWith m t b = sigmaAtWith m t := by
  simp only [Fintype.sum_bool, bitSpin_true, bitSpin_false, Complex.ofReal_neg, Complex.ofReal_one,
    neg_smul, one_smul, add_comm, ← sub_eq_add_neg, projAtWith_false_sub_true]

/-- Single-time octant spectral projector `P_{b₀}(t) ⊗ P_{b₁}(t) ⊗ P_{b₂}(t)` on `ThreeBoxTensor`.
-/
def octantProjWith (m t : ℝ) (b : Fin 3 → Bool) : ThreeBoxTensor →L[ℂ] ThreeBoxTensor :=
  threeBoxOp (projAtWith m t (b 0)) (projAtWith m t (b 1)) (projAtWith m t (b 2))

/-- Definitional expansion of `octantProjWith`. -/
theorem octantProjWith_def (m t : ℝ) (b : Fin 3 → Bool) :
    octantProjWith m t b =
      threeBoxOp (projAtWith m t (b 0)) (projAtWith m t (b 1)) (projAtWith m t (b 2)) := by rfl

/-- Mass `1/2` single-time octant spectral projector. -/
def octantProj (t : ℝ) (b : Fin 3 → Bool) : ThreeBoxTensor →L[ℂ] ThreeBoxTensor :=
  octantProjWith (1 / 2) t b

/-- Definitional expansion of `octantProj`. -/
theorem octantProj_def (t : ℝ) (b : Fin 3 → Bool) :
    octantProj t b = octantProjWith (1 / 2) t b := by rfl

/-- `octantProjWith m t b` is self-adjoint. -/
theorem isSelfAdjoint_octantProjWith (m t : ℝ) (b : Fin 3 → Bool) :
    IsSelfAdjoint (octantProjWith m t b) :=
  isSelfAdjoint_threeBoxOp (isSelfAdjoint_projAtWith m t (b 0))
    (isSelfAdjoint_projAtWith m t (b 1)) (isSelfAdjoint_projAtWith m t (b 2))

private lemma threeBoxOp_zero_left (B C : BoxHilbert →L[ℂ] BoxHilbert) :
    threeBoxOp (0 : BoxHilbert →L[ℂ] BoxHilbert) B C = 0 := by
  rw [threeBoxOp_def, HilbertTensor.mapL_zero_left]

private lemma threeBoxOp_zero_mid (A C : BoxHilbert →L[ℂ] BoxHilbert) :
    threeBoxOp A (0 : BoxHilbert →L[ℂ] BoxHilbert) C = 0 := by
  rw [threeBoxOp_def, HilbertTensor.mapL_zero_left, HilbertTensor.mapL_zero_right]

private lemma threeBoxOp_zero_right (A B : BoxHilbert →L[ℂ] BoxHilbert) :
    threeBoxOp A B (0 : BoxHilbert →L[ℂ] BoxHilbert) = 0 := by
  rw [threeBoxOp_def, HilbertTensor.mapL_zero_right, HilbertTensor.mapL_zero_right]

private lemma threeBoxOp_add_mid (A B₁ B₂ C : BoxHilbert →L[ℂ] BoxHilbert) :
    threeBoxOp A (B₁ + B₂) C = threeBoxOp A B₁ C + threeBoxOp A B₂ C := by
  rw [threeBoxOp_def, HilbertTensor.mapL_add_left, HilbertTensor.mapL_add_right,
    ← threeBoxOp_def, ← threeBoxOp_def]

private lemma threeBoxOp_add_right (A B C₁ C₂ : BoxHilbert →L[ℂ] BoxHilbert) :
    threeBoxOp A B (C₁ + C₂) = threeBoxOp A B C₁ + threeBoxOp A B C₂ := by
  rw [threeBoxOp_def, HilbertTensor.mapL_add_right, HilbertTensor.mapL_add_right,
    ← threeBoxOp_def, ← threeBoxOp_def]

private lemma threeBoxOp_sum_left {ι : Type*} [Fintype ι]
    (A : ι → BoxHilbert →L[ℂ] BoxHilbert) (B C : BoxHilbert →L[ℂ] BoxHilbert) :
    threeBoxOp (∑ i, A i) B C = ∑ i, threeBoxOp (A i) B C := by
  classical
  refine Finset.induction_on Finset.univ (by simp [threeBoxOp_zero_left]) fun i s his ih ↦ by
    rw [Finset.sum_insert his, threeBoxOp_add_left, ih, Finset.sum_insert his]

private lemma threeBoxOp_sum_mid {ι : Type*} [Fintype ι] (A : BoxHilbert →L[ℂ] BoxHilbert)
    (B : ι → BoxHilbert →L[ℂ] BoxHilbert) (C : BoxHilbert →L[ℂ] BoxHilbert) :
    threeBoxOp A (∑ i, B i) C = ∑ i, threeBoxOp A (B i) C := by
  classical
  refine Finset.induction_on Finset.univ (by simp [threeBoxOp_zero_mid]) fun i s his ih ↦ by
    rw [Finset.sum_insert his, threeBoxOp_add_mid, ih, Finset.sum_insert his]

private lemma threeBoxOp_sum_right {ι : Type*} [Fintype ι]
    (A B : BoxHilbert →L[ℂ] BoxHilbert) (C : ι → BoxHilbert →L[ℂ] BoxHilbert) :
    threeBoxOp A B (∑ i, C i) = ∑ i, threeBoxOp A B (C i) := by
  classical
  refine Finset.induction_on Finset.univ (by simp [threeBoxOp_zero_right]) fun i s his ih ↦ by
    rw [Finset.sum_insert his, threeBoxOp_add_right, ih, Finset.sum_insert his]

private lemma clm_sum_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Finset ι) (f : ι → E →L[ℂ] E) (g : E →L[ℂ] E) :
    (∑ i ∈ s, f i) ∘L g = ∑ i ∈ s, f i ∘L g := ContinuousLinearMap.ext fun x ↦ by simp

private lemma clm_comp_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Finset ι) (f : E →L[ℂ] E) (g : ι → E →L[ℂ] E) :
    f ∘L (∑ i ∈ s, g i) = ∑ i ∈ s, f ∘L g i :=
  ContinuousLinearMap.ext fun x ↦ by simp [map_sum]

private def finThreeBoolEquiv : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun b := (b 0, b 1, b 2)
  invFun p i := match i with
    | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
  left_inv b := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b, c⟩; rfl

private lemma sum_fin3_bool {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Bool) → M) :
    ∑ b : Fin 3 → Bool, f b =
      ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
        f (fun i ↦ match i with | 0 => b₀ | 1 => b₁ | 2 => b₂) := by
  rw [← Equiv.sum_comp finThreeBoolEquiv.symm f]
  simp [Fintype.sum_prod_type, finThreeBoolEquiv]

/-- Orthogonality and idempotence law for `octantProjWith m t`. -/
theorem octantProjWith_comp (m t : ℝ) (b₁ b₂ : Fin 3 → Bool) :
    octantProjWith m t b₁ ∘L octantProjWith m t b₂ =
      if b₁ = b₂ then octantProjWith m t b₁ else 0 := by
  rw [octantProjWith_def, octantProjWith_def, ← threeBoxOp_comp,
    projAtWith_comp m t (b₁ 0) (b₂ 0), projAtWith_comp m t (b₁ 1) (b₂ 1),
    projAtWith_comp m t (b₁ 2) (b₂ 2)]
  by_cases h0 : b₁ 0 = b₂ 0 <;> by_cases h1 : b₁ 1 = b₂ 1 <;> by_cases h2 : b₁ 2 = b₂ 2
  · have heq : b₁ = b₂ := by ext i; fin_cases i <;> assumption
    simp [heq]
  all_goals
    have hne : b₁ ≠ b₂ := fun h ↦ by subst h; contradiction
    simp only [hne, ↓reduceIte]
    simp_all [threeBoxOp_zero_left, threeBoxOp_zero_mid, threeBoxOp_zero_right]

/-- Resolution of the identity `∑ b : Fin 3 → Bool, octantProjWith m t b = .id ℂ ThreeBoxTensor`.
-/
theorem sum_octantProjWith (m t : ℝ) :
    ∑ b : Fin 3 → Bool, octantProjWith m t b = .id ℂ ThreeBoxTensor := by
  rw [sum_fin3_bool]
  have h1 : ∀ b₀ b₁ : Bool,
      ∑ b₂ : Bool, octantProjWith m t (fun i ↦ match i with | 0 => b₀ | 1 => b₁ | 2 => b₂) =
        threeBoxOp (projAtWith m t b₀) (projAtWith m t b₁) (.id ℂ BoxHilbert) := fun b₀ b₁ ↦ by
    simp only [octantProjWith_def]
    rw [← threeBoxOp_sum_right, Fintype.sum_bool, add_comm, projAtWith_false_add_true]
  simp_rw [h1]
  have h2 : ∀ b₀ : Bool,
      ∑ b₁ : Bool, threeBoxOp (projAtWith m t b₀) (projAtWith m t b₁) (.id ℂ BoxHilbert) =
        threeBoxOp (projAtWith m t b₀) (.id ℂ BoxHilbert) (.id ℂ BoxHilbert) := fun b₀ ↦ by
    rw [← threeBoxOp_sum_mid, Fintype.sum_bool, add_comm, projAtWith_false_add_true]
  simp_rw [h2, ← threeBoxOp_sum_left, Fintype.sum_bool, add_comm, projAtWith_false_add_true,
    threeBoxOp_id_id_id]

/-- Nonvanishing inner product of `octantProjWith m t b` on `|g⟩ ⊗ |g⟩ ⊗ |g⟩`, equal to `1/8`. -/
theorem inner_groundCube_octantProjWith (m t : ℝ) (b : Fin 3 → Bool) :
    ⟪tmul ℂ groundState (tmul ℂ groundState groundState),
        octantProjWith m t b (tmul ℂ groundState (tmul ℂ groundState groundState))⟫_ℂ =
      (1 / 8 : ℂ) := by
  have hg1 : ⟪groundState, groundState⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_groundState]; simp
  have hproj : ∀ c : Bool, ⟪groundState, projAtWith m t c groundState⟫_ℂ = (1 / 2 : ℂ) := by
    intro c; cases c
    · simp only [projAtWith_def, Bool.false_eq_true, ↓reduceIte, halfProjPosWith_apply,
        inner_smul_right, inner_add_right, hg1, inner_groundState_sigmaAtWith_groundState,
        add_zero, mul_one]
    · simp only [projAtWith_def, ↓reduceIte, halfProjNegWith_apply, inner_smul_right,
        inner_sub_right, hg1, inner_groundState_sigmaAtWith_groundState, sub_zero, mul_one]
  rw [octantProjWith_def, threeBoxOp_tmul, HilbertTensor.inner_tmul, HilbertTensor.inner_tmul,
    hproj, hproj, hproj]
  norm_num

/-- Every octant projector `octantProjWith m t b` is nonzero. -/
theorem octantProjWith_ne_zero (m t : ℝ) (b : Fin 3 → Bool) : octantProjWith m t b ≠ 0 := by
  intro h0
  have h := inner_groundCube_octantProjWith m t b
  rw [h0, zero_apply, inner_zero_right] at h
  norm_num at h

/-- Unital `⋆`-algebra embedding `((Fin 3 → Bool) → ℂ) →⋆ₐ[ℂ] (ThreeBoxTensor →L[ℂ] ThreeBoxTensor)`
realizing the commutative $C^*$-algebra of single-time position-sign observables at time `t`
(`L648–653`). -/
def singleTimeOctantHomWith (m t : ℝ) :
    ((Fin 3 → Bool) → ℂ) →⋆ₐ[ℂ] (ThreeBoxTensor →L[ℂ] ThreeBoxTensor) where
  toFun f := ∑ b : Fin 3 → Bool, f b • octantProjWith m t b
  map_one' := by simp [sum_octantProjWith]; rfl
  map_mul' f g := by
    change ∑ b : Fin 3 → Bool, (f b * g b) • octantProjWith m t b =
      (∑ b₁ : Fin 3 → Bool, f b₁ • octantProjWith m t b₁) ∘L
        (∑ b₂ : Fin 3 → Bool, g b₂ • octantProjWith m t b₂)
    rw [clm_sum_comp]
    simp_rw [clm_comp_sum, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      smul_smul, octantProjWith_comp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    simp [Finset.sum_ite_eq']
  map_zero' := by simp
  map_add' f g := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  commutes' c := by
    change ∑ b : Fin 3 → Bool, c • octantProjWith m t b = c • (.id ℂ ThreeBoxTensor)
    rw [← Finset.smul_sum, sum_octantProjWith]
  map_star' f := by
    rw [ContinuousLinearMap.star_eq_adjoint, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Pi.star_apply, ← ContinuousLinearMap.star_eq_adjoint, star_smul,
      ContinuousLinearMap.star_eq_adjoint, (isSelfAdjoint_octantProjWith m t b).adjoint_eq]

/-- Definitional expansion of `singleTimeOctantHomWith`. -/
theorem singleTimeOctantHomWith_def (m t : ℝ) (f : (Fin 3 → Bool) → ℂ) :
    singleTimeOctantHomWith m t f = ∑ b : Fin 3 → Bool, f b • octantProjWith m t b := by rfl

/-- Mass `1/2` single-time octant `⋆`-algebra homomorphism (`L648–653`). -/
def singleTimeOctantHom (t : ℝ) :
    ((Fin 3 → Bool) → ℂ) →⋆ₐ[ℂ] (ThreeBoxTensor →L[ℂ] ThreeBoxTensor) :=
  singleTimeOctantHomWith (1 / 2) t

/-- Definitional expansion of `singleTimeOctantHom`. -/
theorem singleTimeOctantHom_def (t : ℝ) :
    singleTimeOctantHom t = singleTimeOctantHomWith (1 / 2) t := by rfl

/-- `singleTimeOctantHomWith m t` is injective (`StarAlgHom` embedding of `(Fin 3 → Bool) → ℂ`). -/
theorem injective_singleTimeOctantHomWith (m t : ℝ) :
    Function.Injective (singleTimeOctantHomWith m t) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  refine funext fun b₀ ↦ ?_
  have hcomp : singleTimeOctantHomWith m t f ∘L octantProjWith m t b₀ = 0 := by
    rw [hf, ContinuousLinearMap.zero_comp]
  rw [singleTimeOctantHomWith_def, clm_sum_comp] at hcomp
  have hterm : ∑ b : Fin 3 → Bool, (f b • octantProjWith m t b) ∘L octantProjWith m t b₀ =
      f b₀ • octantProjWith m t b₀ := by
    simp_rw [ContinuousLinearMap.smul_comp, octantProjWith_comp]
    simp
  rw [hterm] at hcomp
  rcases smul_eq_zero.mp hcomp with hc | hop
  · exact hc
  · exact absurd hop (octantProjWith_ne_zero m t b₀)

/-- `singleTimeOctantHom t` is injective. -/
theorem injective_singleTimeOctantHom (t : ℝ) :
    Function.Injective (singleTimeOctantHom t) :=
  injective_singleTimeOctantHomWith (1 / 2) t

/-- All single-particle and triple single-time `sigmaAtWith m t` operators belong to the range of
`singleTimeOctantHomWith m t`. -/
theorem singleTimeOctantHomWith_range_observables (m t : ℝ) :
    singleTimeOctantHomWith m t (fun b ↦ (bitSpin (b 0) : ℂ)) =
        threeBoxOp (sigmaAtWith m t) (.id ℂ BoxHilbert) (.id ℂ BoxHilbert) ∧
      singleTimeOctantHomWith m t (fun b ↦ (bitSpin (b 1) : ℂ)) =
        threeBoxOp (.id ℂ BoxHilbert) (sigmaAtWith m t) (.id ℂ BoxHilbert) ∧
      singleTimeOctantHomWith m t (fun b ↦ (bitSpin (b 2) : ℂ)) =
        threeBoxOp (.id ℂ BoxHilbert) (.id ℂ BoxHilbert) (sigmaAtWith m t) ∧
      singleTimeOctantHomWith m t (fun b ↦ (bitSpin (b 0) : ℂ) * (bitSpin (b 1) : ℂ) *
          (bitSpin (b 2) : ℂ)) =
        threeBoxOp (sigmaAtWith m t) (sigmaAtWith m t) (sigmaAtWith m t) := by
  have hsum : ∀ (g₀ g₁ g₂ : Bool → ℂ),
      singleTimeOctantHomWith m t (fun b ↦ g₀ (b 0) * g₁ (b 1) * g₂ (b 2)) =
        threeBoxOp (∑ b₀ : Bool, g₀ b₀ • projAtWith m t b₀)
          (∑ b₁ : Bool, g₁ b₁ • projAtWith m t b₁)
          (∑ b₂ : Bool, g₂ b₂ • projAtWith m t b₂) := fun g₀ g₁ g₂ ↦ by
    refine HilbertTensor.hom_ext_threefold fun u v w ↦ ?_
    rw [singleTimeOctantHomWith_def, sum_apply, sum_fin3_bool]
    simp only [Fintype.sum_bool, add_apply, smul_apply, octantProjWith_def, threeBoxOp_tmul,
      HilbertTensor.add_tmul, HilbertTensor.tmul_add, HilbertTensor.smul_tmul',
      HilbertTensor.tmul_smul, smul_add, smul_smul, mul_assoc]
    module
  have hid : ∑ b : Bool, (1 : ℂ) • projAtWith m t b = .id ℂ BoxHilbert := by
    simp_rw [one_smul, Fintype.sum_bool, add_comm, projAtWith_false_add_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hsum (fun b ↦ (bitSpin b : ℂ)) (fun _ ↦ 1) (fun _ ↦ 1)
    simp only [mul_one] at h; rwa [sum_bitSpin_smul_projAtWith, hid] at h
  · have h := hsum (fun _ ↦ 1) (fun b ↦ (bitSpin b : ℂ)) (fun _ ↦ 1)
    simp only [one_mul, mul_one] at h; rwa [sum_bitSpin_smul_projAtWith, hid] at h
  · have h := hsum (fun _ ↦ 1) (fun _ ↦ 1) (fun b ↦ (bitSpin b : ℂ))
    simp only [one_mul] at h; rwa [sum_bitSpin_smul_projAtWith, hid] at h
  · have h := hsum (fun b ↦ (bitSpin b : ℂ)) (fun b ↦ (bitSpin b : ℂ))
      (fun b ↦ (bitSpin b : ℂ))
    rwa [sum_bitSpin_smul_projAtWith] at h

/-- **Initial octant-concentration corollary (`GHZbohm.tex:430–433`)**: at `t = 0`, four out of
the eight octants (those with negative parity `bitSpin (b 0) * bitSpin (b 1) * bitSpin (b 2) = -1`)
carry probability `1 / 2 + (8 / (3π))³ / 2 > 1 / 2` in `boxGHZState`. -/
theorem boxGHZState_negative_parity_octants_prob_gt_half :
    let negOctants : Finset (Fin 3 → Bool) :=
      Finset.univ.filter fun b ↦ xor (xor (b 0) (b 1)) (b 2)
    (∀ b : Fin 3 → Bool,
      b ∈ negOctants ↔ bitSpin (b 0) * bitSpin (b 1) * bitSpin (b 2) = -1) ∧
    negOctants.card = 4 ∧
    Fintype.card (Fin 3 → Bool) = 8 ∧
    ∑ b ∈ negOctants, (⟪boxGHZState, octantProj 0 b boxGHZState⟫_ℂ).re =
      1 / 2 + (8 / (3 * Real.pi)) ^ 3 / 2 ∧
    (1 / 2 : ℝ) < ∑ b ∈ negOctants, (⟪boxGHZState, octantProj 0 b boxGHZState⟫_ℂ).re := by
  intro negOctants
  have hchar : ∀ b : Fin 3 → Bool,
      b ∈ negOctants ↔ bitSpin (b 0) * bitSpin (b 1) * bitSpin (b 2) = -1 := fun b ↦ by
    cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
      simp [negOctants, h0, h1, h2] <;> norm_num
  have hcard4 : negOctants.card = 4 := by decide
  have hcard8 : Fintype.card (Fin 3 → Bool) = 8 := by simp
  let p : (Fin 3 → Bool) → ℝ := fun b ↦ (⟪boxGHZState, octantProj 0 b boxGHZState⟫_ℂ).re
  have hsum_all : ∑ b : Fin 3 → Bool, p b = 1 := by
    have hsum_op : ∑ b : Fin 3 → Bool, octantProj 0 b = .id ℂ ThreeBoxTensor :=
      sum_octantProjWith (1 / 2) 0
    have hev := congrArg (fun T : ThreeBoxTensor →L[ℂ] ThreeBoxTensor ↦
      ⟪boxGHZState, T boxGHZState⟫_ℂ) hsum_op
    simp only [sum_apply, inner_sum, ContinuousLinearMap.id_apply,
      inner_self_eq_norm_sq_to_K, norm_boxGHZState] at hev
    simpa [p, Complex.re_sum] using congrArg Complex.re hev
  have hsum_sign : ∑ b : Fin 3 → Bool,
      (bitSpin (b 0) * bitSpin (b 1) * bitSpin (b 2)) * p b = -((8 / (3 * Real.pi)) ^ 3) := by
    have hrange := (singleTimeOctantHomWith_range_observables (1 / 2) 0).2.2.2
    rw [sigmaAtWith_zero] at hrange
    have hev := congrArg (fun T : ThreeBoxTensor →L[ℂ] ThreeBoxTensor ↦
      ⟪boxGHZState, T boxGHZState⟫_ℂ) hrange
    rw [singleTimeOctantHomWith_def] at hev
    simp only [sum_apply, smul_apply, inner_sum, inner_smul_right,
      inner_boxGHZState_sigmaOp_triple] at hev
    have hr := congrArg Complex.re hev
    rw [Complex.re_sum, Complex.neg_re, Complex.ofReal_re] at hr
    simp only [← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_assoc] at hr
    simpa only [p, octantProj_def, one_div, mul_assoc] using hr
  have hdiff : ∑ b : Fin 3 → Bool,
      (1 - bitSpin (b 0) * bitSpin (b 1) * bitSpin (b 2)) * p b =
      1 + (8 / (3 * Real.pi)) ^ 3 := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]; linarith [hsum_all, hsum_sign]
  have hneg_eq : ∑ b : Fin 3 → Bool,
      (1 - bitSpin (b 0) * bitSpin (b 1) * bitSpin (b 2)) * p b =
      2 * ∑ b ∈ negOctants, p b := by
    have hfil : ∑ b ∈ negOctants, 2 * p b =
        ∑ b : Fin 3 → Bool, if b ∈ negOctants then 2 * p b else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.mul_sum, hfil]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : b ∈ negOctants
    · simp only [hb, ↓reduceIte, (hchar b).mp hb]; ring
    · have hs : bitSpin (b 0) * bitSpin (b 1) * bitSpin (b 2) = 1 := by
        cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
          simp [negOctants, h0, h1, h2] at hb <;> simp
      simp only [hb, ↓reduceIte, hs]; ring
  have hpos : 0 < (8 / (3 * Real.pi)) ^ 3 / 2 := by positivity
  exact ⟨hchar, hcard4, hcard8, by linarith, by linarith⟩

/-- Single-time pullback quantum state on `(Fin 3 → Bool) → ℂ` induced by a state `ψ` (`L648–653`).
-/
def singleTimeStateWith (m t : ℝ) (ψ : ThreeBoxTensor) :
    WeakDual ℂ ((Fin 3 → Bool) → ℂ) :=
  let L : ((Fin 3 → Bool) → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ ⟪ψ, singleTimeOctantHomWith m t f ψ⟫_ℂ
      map_add' := fun f g ↦ by simp only [map_add, add_apply, inner_add_right]
      map_smul' := fun c f ↦ by simp only [map_smul, smul_apply, inner_smul_right]; rfl }
  StrongDual.toWeakDual
    { toLinearMap := L
      cont := L.continuous_of_finiteDimensional }

/-- Evaluation formula for `singleTimeStateWith`. -/
@[simp] theorem singleTimeStateWith_apply (m t : ℝ) (ψ : ThreeBoxTensor)
    (f : (Fin 3 → Bool) → ℂ) :
    singleTimeStateWith m t ψ f = ⟪ψ, singleTimeOctantHomWith m t f ψ⟫_ℂ := by
  simp [singleTimeStateWith]

/-- For any normalized state `‖ψ‖ = 1`, `singleTimeStateWith m t ψ` belongs to
`TauCeti.stateSpace ((Fin 3 → Bool) → ℂ)`. -/
theorem singleTimeStateWith_mem_stateSpace (m t : ℝ) {ψ : ThreeBoxTensor} (hψ : ‖ψ‖ = 1) :
    singleTimeStateWith m t ψ ∈ TauCeti.stateSpace ((Fin 3 → Bool) → ℂ) := by
  rw [TauCeti.mem_stateSpace_iff_map_one]
  refine ⟨fun f hf ↦ ?_, ?_⟩
  · let r : (Fin 3 → Bool) → ℂ := fun b ↦ ((Real.sqrt (f b).re : ℝ) : ℂ)
    have hfr : star r * r = f := by
      ext b
      have hfb : 0 ≤ f b := hf b
      have hre : 0 ≤ (f b).re := (Complex.nonneg_iff.mp hfb).1
      have him : (f b).im = 0 := (Complex.nonneg_iff.mp hfb).2.symm
      simp only [Pi.mul_apply, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hre, r]
      exact Complex.ext rfl (by simp [him])
    have hT : singleTimeOctantHomWith m t f =
        (singleTimeOctantHomWith m t r).adjoint ∘L singleTimeOctantHomWith m t r := by
      rw [← hfr, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]; rfl
    rw [singleTimeStateWith_apply, hT, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    have hre : ⟪singleTimeOctantHomWith m t r ψ, singleTimeOctantHomWith m t r ψ⟫_ℂ =
        ((‖singleTimeOctantHomWith m t r ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [hre]
    exact Complex.zero_le_real.mpr (sq_nonneg _)
  · rw [singleTimeStateWith_apply, map_one]
    change ⟪ψ, (ContinuousLinearMap.id ℂ ThreeBoxTensor) ψ⟫_ℂ = 1
    rw [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K, hψ]
    simp

/-- Scoped Borel measurable space structure on the character space of `(Fin 3 → Bool) → ℂ`. -/
scoped instance instMeasurableSpaceCharacterSpaceFin3Bool :
    MeasurableSpace (WeakDual.characterSpace ℂ ((Fin 3 → Bool) → ℂ)) := borel _

/-- Scoped `BorelSpace` compatibility instance for `instMeasurableSpaceCharacterSpaceFin3Bool`. -/
scoped instance instBorelSpaceCharacterSpaceFin3Bool :
    BorelSpace (WeakDual.characterSpace ℂ ((Fin 3 → Bool) → ℂ)) := ⟨rfl⟩

/-- Instantiation of `stateSpace_exists_probabilityMeasure_on_characterSpace` for the single-time
commutative subalgebra of `ThreeBoxTensor`: any normalized state `ψ` induces a regular Borel
probability measure on `WeakDual.characterSpace ℂ ((Fin 3 → Bool) → ℂ)` reproducing all
single-time observables (`L648–653`). -/
theorem singleTimeState_exists_probabilityMeasure
    (m t : ℝ) {ψ : ThreeBoxTensor} (hψ : ‖ψ‖ = 1) :
    ∃ μ : Measure (WeakDual.characterSpace ℂ ((Fin 3 → Bool) → ℂ)),
      IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ f : (Fin 3 → Bool) → ℂ,
        ⟪ψ, singleTimeOctantHomWith m t f ψ⟫_ℂ =
          ∫ χ : WeakDual.characterSpace ℂ ((Fin 3 → Bool) → ℂ),
            gelfandStarTransform ((Fin 3 → Bool) → ℂ) f χ ∂μ := by
  obtain ⟨μ, hprob, hreg, hall, -⟩ :=
    stateSpace_exists_probabilityMeasure_on_characterSpace ((Fin 3 → Bool) → ℂ)
      (singleTimeStateWith m t ψ) (singleTimeStateWith_mem_stateSpace m t hψ)
  exact ⟨μ, hprob, hreg, fun f ↦ hall f⟩

/-- Instantiation on `boxGHZState`: at any single time `t` and mass `m ≠ 0`, a classical
probability measure on `WeakDual.characterSpace ℂ ((Fin 3 → Bool) → ℂ)` reproduces the triple
correlation `-cos((3/(2m)) (3t)) (8/(3π))³` and vanishing single-particle expectations
(`L648–653`). -/
theorem boxGHZState_singleTime_probabilityMeasure {m : ℝ} (hm : m ≠ 0) (t : ℝ) :
    ∃ μ : Measure (WeakDual.characterSpace ℂ ((Fin 3 → Bool) → ℂ)),
      IsProbabilityMeasure μ ∧ μ.Regular ∧
      (∀ f : (Fin 3 → Bool) → ℂ,
        ⟪boxGHZState, singleTimeOctantHomWith m t f boxGHZState⟫_ℂ =
          ∫ χ : WeakDual.characterSpace ℂ ((Fin 3 → Bool) → ℂ),
            gelfandStarTransform ((Fin 3 → Bool) → ℂ) f χ ∂μ) ∧
      (∫ χ : WeakDual.characterSpace ℂ ((Fin 3 → Bool) → ℂ),
          gelfandStarTransform ((Fin 3 → Bool) → ℂ) (fun b ↦ (bitSpin (b 0) : ℂ)) χ ∂μ = 0) ∧
      (∫ χ : WeakDual.characterSpace ℂ ((Fin 3 → Bool) → ℂ),
          gelfandStarTransform ((Fin 3 → Bool) → ℂ)
            (fun b ↦ (bitSpin (b 0) : ℂ) * (bitSpin (b 1) : ℂ) * (bitSpin (b 2) : ℂ)) χ ∂μ =
        -((Real.cos ((3 / (2 * m)) * (3 * t)) * (8 / (3 * Real.pi)) ^ 3 : ℝ) : ℂ)) := by
  obtain ⟨μ, hprob, hreg, hall⟩ :=
    singleTimeState_exists_probabilityMeasure m t norm_boxGHZState
  have hobs := singleTimeOctantHomWith_range_observables m t
  refine ⟨μ, hprob, hreg, hall, ?_, ?_⟩
  · rw [← hall _, hobs.1]
    exact (inner_boxGHZState_single_and_two_body_zero m t t).1
  · rw [← hall _, hobs.2.2.2, inner_boxGHZState_sigmaAtWith_triple hm,
      show t + t + t = 3 * t by ring]

/-- **Multi-time non-commutativity on `ThreeBoxTensor` (`L50–51`, `L648–653`)**: for `m ≠ 0`,
`σ_0 ⊗ I ⊗ I` and `σ_{π m / 3} ⊗ I ⊗ I` do not commute in `ThreeBoxTensor →L[ℂ] ThreeBoxTensor`. -/
theorem threeBoxOp_sigmaAtWith_zero_not_commute {m : ℝ} (hm : m ≠ 0) :
    threeBoxOp (sigmaAtWith m 0) (.id ℂ BoxHilbert) (.id ℂ BoxHilbert) ∘L
        threeBoxOp (sigmaAtWith m (Real.pi * m / 3)) (.id ℂ BoxHilbert) (.id ℂ BoxHilbert) ≠
      threeBoxOp (sigmaAtWith m (Real.pi * m / 3)) (.id ℂ BoxHilbert) (.id ℂ BoxHilbert) ∘L
        threeBoxOp (sigmaAtWith m 0) (.id ℂ BoxHilbert) (.id ℂ BoxHilbert) := by
  intro hcomm
  apply sigmaAtWith_zero_not_commute hm
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  have hg_ne : ‖HilbertTensor.tmul ℂ groundState groundState‖ = 1 := by
    rw [HilbertTensor.norm_tmul, norm_groundState, mul_one]
  have heval := congrArg (fun T : ThreeBoxTensor →L[ℂ] ThreeBoxTensor ↦
    T (HilbertTensor.tmul ℂ φ (HilbertTensor.tmul ℂ groundState groundState))) hcomm
  simp only [ContinuousLinearMap.comp_apply, threeBoxOp_tmul,
    ContinuousLinearMap.id_apply] at heval
  have hdiff : HilbertTensor.tmul ℂ (sigmaAtWith m 0 (sigmaAtWith m (Real.pi * m / 3) φ) -
      sigmaAtWith m (Real.pi * m / 3) (sigmaAtWith m 0 φ))
      (HilbertTensor.tmul ℂ groundState groundState) = 0 := by
    rw [sub_eq_add_neg, HilbertTensor.add_tmul, HilbertTensor.neg_tmul, ← sub_eq_add_neg,
      sub_eq_zero.mpr heval]
  have h0 := congrArg norm hdiff
  rw [norm_zero, HilbertTensor.norm_tmul, hg_ne, mul_one, norm_eq_zero, sub_eq_zero] at h0
  exact h0

/-- No commutative subalgebra of `ThreeBoxTensor →L[ℂ] ThreeBoxTensor` (and in particular no
commutative $C^*$-subalgebra) can contain both `σ_0 ⊗ I ⊗ I` and `σ_{π m / 3} ⊗ I ⊗ I` when
`m ≠ 0` (`L50–51`, `L648–653`). -/
theorem no_commutative_subalgebra_contains_multiTime {m : ℝ} (hm : m ≠ 0)
    (S : Subalgebra ℂ (ThreeBoxTensor →L[ℂ] ThreeBoxTensor))
    (hcomm : ∀ A B : S, A * B = B * A) :
    ¬ (threeBoxOp (sigmaAtWith m 0) (.id ℂ BoxHilbert) (.id ℂ BoxHilbert) ∈ S ∧
      threeBoxOp (sigmaAtWith m (Real.pi * m / 3)) (.id ℂ BoxHilbert) (.id ℂ BoxHilbert) ∈ S) := by
  rintro ⟨h0, ht⟩
  exact threeBoxOp_sigmaAtWith_zero_not_commute hm (congrArg Subtype.val (hcomm ⟨_, h0⟩ ⟨_, ht⟩))

/-- Mass `1/2` specialization of `threeBoxOp_sigmaAtWith_zero_not_commute`. -/
theorem threeBoxOp_sigmaAt_zero_not_commute_pi_div_six :
    threeBoxOp (sigmaAt 0) (.id ℂ BoxHilbert) (.id ℂ BoxHilbert) ∘L
        threeBoxOp (sigmaAt (Real.pi / 6)) (.id ℂ BoxHilbert) (.id ℂ BoxHilbert) ≠
      threeBoxOp (sigmaAt (Real.pi / 6)) (.id ℂ BoxHilbert) (.id ℂ BoxHilbert) ∘L
        threeBoxOp (sigmaAt 0) (.id ℂ BoxHilbert) (.id ℂ BoxHilbert) := by
  simpa only [sigmaAt_def, show Real.pi * (1 / 2 : ℝ) / 3 = Real.pi / 6 by ring] using
    threeBoxOp_sigmaAtWith_zero_not_commute (m := (1 / 2 : ℝ)) (by norm_num)

/-- Mass `1/2` specialization of `no_commutative_subalgebra_contains_multiTime`. -/
theorem no_commutative_subalgebra_contains_multiTime_half
    (S : Subalgebra ℂ (ThreeBoxTensor →L[ℂ] ThreeBoxTensor))
    (hcomm : ∀ A B : S, A * B = B * A) :
    ¬ (threeBoxOp (sigmaAt 0) (.id ℂ BoxHilbert) (.id ℂ BoxHilbert) ∈ S ∧
      threeBoxOp (sigmaAt (Real.pi / 6)) (.id ℂ BoxHilbert) (.id ℂ BoxHilbert) ∈ S) := by
  simpa only [sigmaAt_def, show Real.pi * (1 / 2 : ℝ) / 3 = Real.pi / 6 by ring] using
    no_commutative_subalgebra_contains_multiTime (m := (1 / 2 : ℝ)) (by norm_num) S hcomm

end Papers.arxiv_2502_14449

end

end
