module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younghun Hong, Stephen Pankavich, "The
   non-relativistic limit of scattering states for the Vlasov equation with short-range
   interaction potentials", arXiv:2509.08072, https://arxiv.org/abs/2509.08072. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08072.Defs

import PaperLib.Analysis.KineticTransport.KernelInterpolation
import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Characteristic Flow, Liouville Theorem, and Perturbed Momentum Bounds (`arXiv:2509.08072v1`)

Global existence, groupoid laws, spatial and joint $C^1$ regularity, variational ODE,
Liouville determinant identity, volume preservation, equivalence with classical Vlasov solutions,
and perturbed-momentum bounds `(2.13)`--`(2.17)` for the relativistic and non-relativistic
Vlasov characteristic flow under compact-time bounded $C^1_b$ and dispersively decaying force
fields.

## Main declarations

- `IsCompactBoundedForceField`, `IsClassicalVlasovSol.isCompactBoundedForceField`,
  `IsDecayingForceField.isCompactBoundedForceField`: compact-time uniform $C^1_b$ force-field
  hypotheses and bridges from classical solutions and decaying fields.
- `lipschitzOn_charVecField`, `charFlow_eq_nonautFlow`, `charFlow_comp`, `charFlow_inv`,
  `hasDerivAt_charFlow`, `hasDerivAt_charX`, `hasDerivAt_charP`, `charX_eq_integral`,
  `charP_eq_integral`: Picard identification, cocycle laws, characteristic ODE, and `(2.13)`.
- `contDiff_charFlow`, `hasDerivAt_charFlow_initTime`, `contDiff_charFlow_joint`,
  `contDiffOn_charFlow_joint`: spatial and joint $C^1$ regularity and initial-time derivative.
- `hasDerivAt_fderiv_charFlow`, `trace_fderiv_charVecField`, `det_fderiv_charFlow`,
  `measurePreserving_charFlow`: variational ODE, Liouville determinant theorem ($\det = 1$), and
  phase-space Lebesgue measure preservation.
- `eq_charFlow_of_isClassicalVlasovSol`, `isClassicalVlasovSol_of_selfForceField`,
  `isClassicalVlasovSol_of_isSmallInitialData`: equivalence between classical Vlasov solutions
  and transport along characteristics.
- `norm_charP_sub_le`, `abs_lorentzFactor_charP_sub_le`,
  `norm_relativisticJacobian_charP_sub_le`, `norm_relativisticJacobian_charP_le`,
  `japaneseBracket_charP_le`, `japaneseBracket_le_japaneseBracket_charP`,
  `inv_japaneseBracket_charP_le`, `charFlow_autonomous_shift`,
  `integrableOn_autonomous_waveOp_shift`: `(2.14)`--`(2.17)`, Peetre bounds, and autonomous shift.

## Source correspondence

Specification file `relativistic_Vlasov_equation.tex`:
- Section 2.3 (`(2.12)`--`(2.13)`): characteristic flow theory,
  Liouville measure preservation, and Vlasov representation.
- Lemma 2.6 (`(2.14)`--`(2.17)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_08072

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Matrix.Norms.Operator NNReal RealInnerProductSpace

/-! ### 1. Compact-Time Bounded $C^1_b$ Force Fields -/

section CompactBoundedForceField

variable (E : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))

/-- Compact-time uniform $C^1_b$ regularity for a force field
$E : \mathbb{R} \times \mathbb{R}^3 \to \mathbb{R}^3$ on $[0, \infty) \times \mathbb{R}^3$:
joint continuity of $E$ and $D_x E$ on $[0, \infty) \times \mathbb{R}^3$, spatial $C^1$ regularity
for $t \ge 0$, and uniform spatial $L^\infty$ bounds on $E(t)$ and $D_x E(t)$ on every compact
interval $[0, T]$. -/
@[expose, nolint defsWithUnderscore] def IsCompactBoundedForceField : Prop :=
  ContinuousOn (Function.uncurry E) (Set.Ici 0 ×ˢ Set.univ) ∧
    (∀ t : ℝ, 0 ≤ t → ContDiff ℝ 1 (E t)) ∧
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (E q.1) q.2)
      (Set.Ici 0 ×ˢ Set.univ) ∧
    ∀ T : ℝ, 0 ≤ T → ∃ M L : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖E t x‖ ≤ M ∧ ‖fderiv ℝ (E t) x‖ ≤ L

lemma IsCompactBoundedForceField_def : IsCompactBoundedForceField E =
    (ContinuousOn (Function.uncurry E) (Set.Ici 0 ×ˢ Set.univ) ∧
      (∀ t : ℝ, 0 ≤ t → ContDiff ℝ 1 (E t)) ∧
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (E q.1) q.2)
        (Set.Ici 0 ×ˢ Set.univ) ∧
      ∀ T : ℝ, 0 ≤ T → ∃ M L : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin 3),
        ‖E t x‖ ≤ M ∧ ‖fderiv ℝ (E t) x‖ ≤ L) := rfl

@[grind =] lemma IsCompactBoundedForceField_iff :
    IsCompactBoundedForceField E ↔
      ContinuousOn (Function.uncurry E) (Set.Ici 0 ×ˢ Set.univ) ∧
      (∀ t : ℝ, 0 ≤ t → ContDiff ℝ 1 (E t)) ∧
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (E q.1) q.2)
        (Set.Ici 0 ×ˢ Set.univ) ∧
      ∀ T : ℝ, 0 ≤ T → ∃ M L : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin 3),
        ‖E t x‖ ≤ M ∧ ‖fderiv ℝ (E t) x‖ ≤ L := Iff.rfl

variable {E}

lemma IsCompactBoundedForceField.continuousOn (hE : IsCompactBoundedForceField E) :
    ContinuousOn (Function.uncurry E) (Set.Ici 0 ×ˢ Set.univ) := hE.1

lemma IsCompactBoundedForceField.contDiff (hE : IsCompactBoundedForceField E)
    {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ 1 (E t) := hE.2.1 t ht

lemma IsCompactBoundedForceField.continuousOn_fderiv (hE : IsCompactBoundedForceField E) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (E q.1) q.2)
      (Set.Ici 0 ×ˢ Set.univ) := hE.2.2.1

lemma IsCompactBoundedForceField.continuous_clamp (hE : IsCompactBoundedForceField E) :
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ E (max q.1 0) q.2) :=
  hE.continuousOn.comp_continuous ((continuous_fst.max continuous_const).prodMk continuous_snd)
    fun q ↦ ⟨le_max_right q.1 0, Set.mem_univ _⟩

lemma IsCompactBoundedForceField.continuous_fderiv_clamp (hE : IsCompactBoundedForceField E) :
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (E (max q.1 0)) q.2) :=
  hE.continuousOn_fderiv.comp_continuous
    ((continuous_fst.max continuous_const).prodMk continuous_snd)
    fun q ↦ ⟨le_max_right q.1 0, Set.mem_univ _⟩

lemma IsCompactBoundedForceField.exists_bounds (hE : IsCompactBoundedForceField E)
    {T : ℝ} (hT : 0 ≤ T) : ∃ M L : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖E t x‖ ≤ M ∧ ‖fderiv ℝ (E t) x‖ ≤ L := hE.2.2.2 T hT

/-- Non-vacuity witness: the zero force field satisfies `IsCompactBoundedForceField`. -/
lemma isCompactBoundedForceField_zero :
    IsCompactBoundedForceField (fun _ _ ↦ 0) :=
  ⟨continuousOn_const, fun _ _ ↦ contDiff_const,
    by simpa [fderiv_const] using (continuousOn_const : ContinuousOn (fun _ : ℝ ×
      EuclideanSpace ℝ (Fin 3) ↦ (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
      (Set.Ici 0 ×ˢ Set.univ)),
    fun _ _ ↦ ⟨0, 0, fun _ _ _ ↦ ⟨by simp, by simp⟩⟩⟩

/-- Every classical Vlasov solution has a compact-time bounded $C^1_b$ self-consistent field. -/
lemma IsClassicalVlasovSol.isCompactBoundedForceField
    {c : WithTop ℝ} {β : ℝ} {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    {f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IsClassicalVlasovSol c β w f₀ f) :
    IsCompactBoundedForceField (selfForceField β w f) :=
  ⟨hf.continuousOn_forceField, fun _ ht ↦ hf.contDiff_forceField ht,
    hf.continuousOn_fderiv_forceField, fun _ hT ↦ hf.exists_forceField_bounds hT⟩

/-- Every dispersively decaying force field is compact-time bounded $C^1_b$. -/
theorem IsDecayingForceField.isCompactBoundedForceField {α η₀ : ℝ}
    (hE : IsDecayingForceField α η₀ E) : IsCompactBoundedForceField E := by
  refine ⟨hE.continuous.continuousOn, fun t _ ↦ hE.contDiff t,
    hE.continuous_fderiv.continuousOn, fun T hT ↦ ?_⟩
  refine ⟨η₀ * max 1 ((1 + T) ^ (-(α + 1))), η₀ * max 1 ((1 + T) ^ (-(α + 2))), fun t ht x ↦ ?_⟩
  have h1t : 1 ≤ 1 + t := by linarith [ht.1]
  have htT : 1 + t ≤ 1 + T := by linarith [ht.2]
  have hpow (e : ℝ) : (1 + t) ^ e ≤ max 1 ((1 + T) ^ e) := by
    rcases le_total e 0 with he | he
    · exact (Real.rpow_le_one_of_one_le_of_nonpos h1t he).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow (by positivity) htT he).trans (le_max_right _ _)
  exact ⟨(hE.norm_le ht.1 x).trans (mul_le_mul_of_nonneg_left (hpow _) hE.nonneg),
    (hE.norm_fderiv_le ht.1 x).trans (mul_le_mul_of_nonneg_left (hpow _) hE.nonneg)⟩

end CompactBoundedForceField

/-! ### 2. Characteristic Vector Field Lipschitz Bounds and Flow Groupoid Laws -/

section FlowLaws

variable {E : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

private lemma exists_charVecField_bounds (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (a b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc a b,
      ∀ z₁ z₂ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        ‖charVecField c E t z₁ - charVecField c E t z₂‖ ≤ K * ‖z₁ - z₂‖ := by
  obtain ⟨M, L, hML⟩ := hE.exists_bounds (le_max_right b 0)
  have hL0 : 0 ≤ L := (norm_nonneg (fderiv ℝ (E 0) 0)).trans (hML 0 ⟨le_rfl, le_max_right b 0⟩ 0).2
  refine ⟨max 2 L, by positivity, fun t ht z₁ z₂ ↦ ?_⟩
  have ht' : max t 0 ∈ Set.Icc 0 (max b 0) :=
    ⟨le_max_right t 0, max_le_max ht.2 le_rfl⟩
  have hv : ‖KineticTransport.relativisticVelocity c z₁.2 -
      KineticTransport.relativisticVelocity c z₂.2‖ ≤ 2 * ‖z₁.2 - z₂.2‖ := by
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun p _ ↦ (KineticTransport.contDiff_relativisticVelocity c).differentiable
        (by simp) p)
      (fun p _ ↦ ?_) (mem_univ z₂.2) (mem_univ z₁.2)
    rw [(KineticTransport.hasFDerivAt_relativisticVelocity c p).fderiv]
    exact (KineticTransport.norm_relativisticJacobian_le c p).trans
      (mul_le_of_le_one_right zero_le_two
        (inv_le_one_of_one_le₀ (KineticTransport.one_le_lorentzFactor c p)))
  have hE_lip : ‖E (max t 0) z₁.1 - E (max t 0) z₂.1‖ ≤ L * ‖z₁.1 - z₂.1‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ (hE.contDiff (le_max_right t 0)).differentiable one_ne_zero x)
      (fun x _ ↦ (hML (max t 0) ht' x).2) (mem_univ z₂.1) (mem_univ z₁.1)
  rw [charVecField_apply, charVecField_apply, Prod.mk_sub_mk, Prod.norm_def, Prod.norm_def]
  exact max_le
    (hv.trans (mul_le_mul (le_max_left 2 L) (le_max_right _ _) (norm_nonneg _) (by positivity)))
    (hE_lip.trans (mul_le_mul (le_max_right 2 L) (le_max_left _ _) (norm_nonneg _) (by positivity)))

/-- Uniform spatial Lipschitz bound for `charVecField c E` on `Icc (-1) T ×ˢ univ`. -/
theorem lipschitzOn_charVecField (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc (-1) T,
      ∀ z₁ z₂ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        ‖charVecField c E t z₁ - charVecField c E t z₂‖ ≤ K * ‖z₁ - z₂‖ := by
  have _ := hT
  exact exists_charVecField_bounds hE c (-1) T

private lemma hasFDerivAt_charVecField (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (s : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (charVecField c E s)
      (((KineticTransport.relativisticJacobian c z.2).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))).prod
        ((fderiv ℝ (E (max s 0)) z.1).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
            (EuclideanSpace ℝ (Fin 3))))) z := by
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      KineticTransport.relativisticVelocity c w.2)
      ((KineticTransport.relativisticJacobian c z.2).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))) z :=
    (KineticTransport.hasFDerivAt_relativisticVelocity c z.2).comp z
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).hasFDerivAt
  have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      E (max s 0) w.1)
      ((fderiv ℝ (E (max s 0)) z.1).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))) z :=
    ((hE.contDiff (le_max_right s 0)).differentiable one_ne_zero z.1).hasFDerivAt.comp z
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).hasFDerivAt
  simpa only [charVecField_def] using h1.prodMk h2

private lemma continuous_fderiv_charVecField (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) :
    Continuous (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
      fderiv ℝ (charVecField c E q.1) q.2) := by
  let Z := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  have heq : (fun q : ℝ × Z ↦ fderiv ℝ (charVecField c E q.1) q.2) = fun q ↦
      ((KineticTransport.relativisticJacobian c q.2.2).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))).prod
        ((fderiv ℝ (E (max q.1 0)) q.2.1).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))) := by
    ext1 q; exact (hasFDerivAt_charVecField hE c q.1 q.2).fderiv
  rw [heq]
  have hJ : Continuous (fun q : ℝ × Z ↦ KineticTransport.relativisticJacobian c q.2.2) :=
    (KineticTransport.contDiff_relativisticJacobian c).continuous.comp continuous_snd.snd
  have hDE : Continuous (fun q : ℝ × Z ↦ fderiv ℝ (E (max q.1 0)) q.2.1) :=
    hE.continuous_fderiv_clamp.comp (continuous_fst.prodMk continuous_snd.fst)
  let compSnd := (ContinuousLinearMap.compL ℝ Z (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))).flip
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
  let compFst := (ContinuousLinearMap.compL ℝ Z (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))).flip
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
  exact (ContinuousLinearMap.prodL (S := ℝ)).continuous.comp
    ((compSnd.continuous.comp hJ).prodMk (compFst.continuous.comp hDE))

private lemma charFlow_eq_nonautFlow_on (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    {a b s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (x p : EuclideanSpace ℝ (Fin 3)) :
    charFlow c E s t x p = ODE.nonautFlow (charVecField c E) a b t (x, p) s := by
  obtain ⟨K, _, hK⟩ := exists_charVecField_bounds hE c a b
  rw [charFlow_apply]
  exact ODE.nonautFlowGlobal_eq_nonautFlow ht hs
    (continuous_uncurry_charVecField c hE.continuousOn).continuousOn hK (x, p)

/-- Agreement of `charFlow` with `ODE.nonautFlow` on any compact interval `[-1, T]`. -/
theorem charFlow_eq_nonautFlow (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    {T s t : ℝ} (hs : s ∈ Set.Icc (-1) T) (ht : t ∈ Set.Icc (-1) T)
    (x p : EuclideanSpace ℝ (Fin 3)) :
    charFlow c E s t x p = ODE.nonautFlow (charVecField c E) (-1) T t (x, p) s :=
  charFlow_eq_nonautFlow_on hE c hs ht x p

/-- Flow cocycle (groupoid) law for `charFlow`. -/
theorem charFlow_comp (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (s u t : ℝ) (x p : EuclideanSpace ℝ (Fin 3)) :
    charFlow c E s u (charX c E u t x p) (charP c E u t x p) = charFlow c E s t x p := by
  let a := min s (min u t) - 1
  let b := max s (max u t) + 1
  have hs : s ∈ Set.Icc a b := ⟨by linarith [min_le_left s (min u t)],
    by linarith [le_max_left s (max u t)]⟩
  have hu : u ∈ Set.Icc a b := ⟨by linarith [min_le_right s (min u t), min_le_left u t],
    by linarith [le_max_right s (max u t), le_max_left u t]⟩
  have ht : t ∈ Set.Icc a b := ⟨by linarith [min_le_right s (min u t), min_le_right u t],
    by linarith [le_max_right s (max u t), le_max_right u t]⟩
  obtain ⟨K, _, hK⟩ := exists_charVecField_bounds hE c a b
  rw [charX_apply, charP_apply, charFlow_eq_nonautFlow_on hE c hs hu,
    charFlow_eq_nonautFlow_on hE c hu ht, charFlow_eq_nonautFlow_on hE c hs ht]
  simpa only [Prod.mk.eta] using ODE.nonautFlow_comp ht hu hs
    (continuous_uncurry_charVecField c hE.continuousOn).continuousOn hK (x, p)

/-- Spatial component of the cocycle law. -/
theorem charX_comp (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (s u t : ℝ) (x p : EuclideanSpace ℝ (Fin 3)) :
    charX c E s u (charX c E u t x p) (charP c E u t x p) = charX c E s t x p :=
  congrArg Prod.fst (charFlow_comp hE c s u t x p)

/-- Momentum component of the cocycle law. -/
theorem charP_comp (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (s u t : ℝ) (x p : EuclideanSpace ℝ (Fin 3)) :
    charP c E s u (charX c E u t x p) (charP c E u t x p) = charP c E s t x p :=
  congrArg Prod.snd (charFlow_comp hE c s u t x p)

/-- Two-sided inverse law for `charFlow`. -/
theorem charFlow_inv (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (s t : ℝ) (x p : EuclideanSpace ℝ (Fin 3)) :
    charFlow c E s t (charX c E t s x p) (charP c E t s x p) = (x, p) := by
  rw [charFlow_comp hE c s t s x p, charFlow_init]

/-- Spatial component of the inverse law. -/
theorem charX_inv (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (s t : ℝ) (x p : EuclideanSpace ℝ (Fin 3)) :
    charX c E s t (charX c E t s x p) (charP c E t s x p) = x :=
  congrArg Prod.fst (charFlow_inv hE c s t x p)

/-- Momentum component of the inverse law. -/
theorem charP_inv (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (s t : ℝ) (x p : EuclideanSpace ℝ (Fin 3)) :
    charP c E s t (charX c E t s x p) (charP c E t s x p) = p :=
  congrArg Prod.snd (charFlow_inv hE c s t x p)

/-- Characteristic ODE satisfaction for `charFlow c E · t x p` at every `s : ℝ`. -/
theorem hasDerivAt_charFlow (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (s t : ℝ) (x p : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun r ↦ charFlow c E r t x p) (charVecField c E s (charFlow c E s t x p)) s := by
  let a := min s t - 1
  let b := max s t + 1
  have hs : s ∈ Set.Ioo a b := ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
  have ht : t ∈ Set.Icc a b := ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩
  obtain ⟨K, _, hK⟩ := exists_charVecField_bounds hE c a b
  have hcont : ContinuousOn (uncurry (charVecField c E)) (Set.Icc a b ×ˢ Set.univ) :=
    (continuous_uncurry_charVecField c hE.continuousOn).continuousOn
  rw [charFlow_eq_nonautFlow_on hE c (Ioo_subset_Icc_self hs) ht]
  refine (ODE.hasDerivAt_nonautFlow ht hcont hK (x, p) hs).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
  exact charFlow_eq_nonautFlow_on hE c hr ht x p

/-- Spatial characteristic ODE `∂_s X_c(s) = v_c(P_c(s))` at every `s : ℝ`. -/
theorem hasDerivAt_charX (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (s t : ℝ) (x p : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun r ↦ charX c E r t x p)
      (KineticTransport.relativisticVelocity c (charP c E s t x p)) s := by
  have hd := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_charFlow hE c s t x p)
  simpa only [charX_def, ContinuousLinearMap.coe_fst', Function.comp_def, charVecField_apply,
    charP_apply] using hd

/-- Momentum characteristic ODE `∂_s P_c(s) = E(max s 0, X_c(s))` at every `s : ℝ`. -/
theorem hasDerivAt_charP (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (s t : ℝ) (x p : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun r ↦ charP c E r t x p) (E (max s 0) (charX c E s t x p)) s := by
  have hd := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_charFlow hE c s t x p)
  simpa only [charP_def, ContinuousLinearMap.coe_snd', Function.comp_def, charVecField_apply,
    charX_apply] using hd

/-- Momentum characteristic ODE `∂_s P_c(s) = E(s, X_c(s))` for `s ≥ 0`. -/
theorem hasDerivAt_charP_of_nonneg (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (x p : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun r ↦ charP c E r t x p) (E s (charX c E s t x p)) s := by
  simpa only [max_eq_left hs] using hasDerivAt_charP hE c s t x p

/-- Integral representation of `charFlow` on `t..s`. -/
theorem charFlow_eq_integral (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (s t : ℝ) (x p : EuclideanSpace ℝ (Fin 3)) :
    charFlow c E s t x p =
      (x, p) + ∫ τ in t..s, charVecField c E τ (charFlow c E τ t x p) := by
  have hflow_cont : Continuous (fun τ ↦ charFlow c E τ t x p) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_charFlow hE c τ t x p).continuousAt
  have hvec_cont : Continuous (fun τ ↦ charVecField c E τ (charFlow c E τ t x p)) := by
    change Continuous (Function.uncurry (charVecField c E) ∘ fun τ ↦ (τ, charFlow c E τ t x p))
    exact (continuous_uncurry_charVecField c hE.continuousOn).comp (continuous_id.prodMk hflow_cont)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_charFlow hE c τ t x p) (hvec_cont.intervalIntegrable t s)
  rw [charFlow_init] at hint
  rw [hint, add_sub_cancel]

/-- Backward integral equation for the spatial characteristic `charX`. -/
theorem charX_eq_integral (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    {s t : ℝ} (x p : EuclideanSpace ℝ (Fin 3)) :
    charX c E s t x p =
      x - ∫ τ in s..t, KineticTransport.relativisticVelocity c (charP c E τ t x p) := by
  have hP_cont : Continuous (fun τ ↦ charP c E τ t x p) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_charP hE c τ t x p).continuousAt
  have hv_cont : Continuous (fun τ ↦
      KineticTransport.relativisticVelocity c (charP c E τ t x p)) :=
    (KineticTransport.contDiff_relativisticVelocity c).continuous.comp hP_cont
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_charX hE c τ t x p) (hv_cont.intervalIntegrable s t)
  rw [charX_init] at hint
  rw [hint, sub_sub_cancel]

/-- Backward integral equation for the momentum characteristic `charP` on `s, t ≥ 0`. -/
theorem charP_eq_integral (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x p : EuclideanSpace ℝ (Fin 3)) :
    charP c E s t x p = p - ∫ τ in s..t, E τ (charX c E τ t x p) := by
  have hX_cont : Continuous (fun τ ↦ charX c E τ t x p) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_charX hE c τ t x p).continuousAt
  have hF_cont : Continuous (fun τ ↦ E (max τ 0) (charX c E τ t x p)) :=
    hE.continuous_clamp.comp (continuous_id.prodMk hX_cont)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_charP hE c τ t x p) (hF_cont.intervalIntegrable s t)
  rw [charP_init] at hint
  have hcongr : ∫ τ in s..t, E (max τ 0) (charX c E τ t x p) =
      ∫ τ in s..t, E τ (charX c E τ t x p) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      have hτ_nn : 0 ≤ τ := by
        rcases mem_uIcc.mp hτ with h | h <;> linarith [h.1]
      rw [max_eq_left hτ_nn]
  rw [← hcongr, hint, sub_sub_cancel]

end FlowLaws

/-! ### 3. Spatial and Joint $C^1$ Regularity and Initial-Time Derivative -/

section Smoothness

variable {E : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

private lemma continuousOn_iteratedFDeriv_charVecField (hE : IsCompactBoundedForceField E)
    (c : WithTop ℝ) (a b : ℝ) {k : ℕ} (hk : (k : ℕ∞) ≤ (0 : ℕ∞) + 1) :
    ContinuousOn
      (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
        iteratedFDeriv ℝ k (charVecField c E q.1) q.2)
      (Set.Icc a b ×ˢ Set.univ) := by
  have hk1 : k ≤ 1 := by exact_mod_cast hk
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
  · have hf0 : (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
        iteratedFDeriv ℝ 0 (charVecField c E q.1) q.2) =
        (continuousMultilinearCurryFin0 ℝ
          (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))).symm ∘
          uncurry (charVecField c E) := by
      funext q; apply ContinuousMultilinearMap.ext; intro v
      simp [continuousMultilinearCurryFin0_symm_apply, uncurry]
    rw [hf0]
    exact ((continuousMultilinearCurryFin0 ℝ _ _).symm.continuous.comp
      (continuous_uncurry_charVecField c hE.continuousOn)).continuousOn
  · have hf1 : (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
        iteratedFDeriv ℝ 1 (charVecField c E q.1) q.2) =
        (continuousMultilinearCurryFin1 ℝ
          (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))).symm ∘
          (fun q ↦ fderiv ℝ (charVecField c E q.1) q.2) := by
      funext q; apply ContinuousMultilinearMap.ext; intro v
      simp [continuousMultilinearCurryFin1_symm_apply]
    rw [hf1]
    exact ((continuousMultilinearCurryFin1 ℝ _ _).symm.continuous.comp
      (continuous_fderiv_charVecField hE c)).continuousOn

/-- Spatial $C^1$ regularity of the characteristic flow `z ↦ charFlow c E s t z.1 z.2` for all
`s, t : ℝ`. -/
theorem contDiff_charFlow (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) (s t : ℝ) :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      charFlow c E s t z.1 z.2) := by
  let a := min s t - 1
  let b := max s t + 1
  have hs : s ∈ Set.Icc a b := ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
  have ht : t ∈ Set.Icc a b := ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩
  obtain ⟨K, _, hK⟩ := exists_charVecField_bounds hE c a b
  have heq : (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      charFlow c E s t z.1 z.2) =
      fun z ↦ ODE.nonautFlow (charVecField c E) a b t z s :=
    funext fun z ↦ charFlow_eq_nonautFlow_on hE c hs ht z.1 z.2
  rw [heq]
  exact ODE.contDiff_nonautFlow (n := (0 : ℕ∞)) ht hs
    (fun τ _ ↦ contDiff_charVecField c (fun _ hτ ↦ hE.contDiff hτ) τ)
    (fun _ hk ↦ continuousOn_iteratedFDeriv_charVecField hE c a b hk) hK

/-- Derivative of `charFlow` with respect to initial time `t` (backward transport identity). -/
theorem hasDerivAt_charFlow_initTime (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (s t : ℝ) (x p : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun u : ℝ ↦ charFlow c E s u x p)
      (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        charFlow c E s t w.1 w.2) (x, p) (-charVecField c E t (x, p))) t := by
  let a := min s t - 1
  let b := max s t + 1
  have hs : s ∈ Set.Icc a b := ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
  have ht : t ∈ Set.Ioo a b := ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩
  obtain ⟨K, _, hK⟩ := exists_charVecField_bounds hE c a b
  have hcont : ContinuousOn (uncurry (charVecField c E)) (Set.Icc a b ×ˢ Set.univ) :=
    (continuous_uncurry_charVecField c hE.continuousOn).continuousOn
  have hdiff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ODE.nonautFlow (charVecField c E) a b t y s) (x, p) := by
    have heq : (fun y : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        ODE.nonautFlow (charVecField c E) a b t y s) =
        fun y ↦ charFlow c E s t y.1 y.2 :=
      funext fun y ↦ (charFlow_eq_nonautFlow_on hE c hs (Ioo_subset_Icc_self ht) y.1 y.2).symm
    rw [heq]
    exact (contDiff_charFlow hE c s t).differentiable one_ne_zero (x, p)
  have hwithin := ODE.hasDerivWithinAt_nonautFlow_initTime (Ioo_subset_Icc_self ht) hs hcont hK
    hdiff
  have hfderiv : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ODE.nonautFlow (charVecField c E) a b t y s) (x, p) =
      fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        charFlow c E s t w.1 w.2) (x, p) := by
    congr 1; ext1 y
    exact (charFlow_eq_nonautFlow_on hE c hs (Ioo_subset_Icc_self ht) y.1 y.2).symm
  rw [hfderiv] at hwithin
  refine (hwithin.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
  exact charFlow_eq_nonautFlow_on hE c hs hu x p

private lemma continuous_clm_of_basis_apply {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {X : Type*} [TopologicalSpace X] {T : X → (Z →L[ℝ] Z)}
    (b : Module.Basis (Fin (Module.finrank ℝ Z)) ℝ Z)
    (hT : ∀ i, Continuous fun x ↦ T x (b i)) : Continuous T := by
  have heq : T = fun x ↦ ∑ i, (b.coord i).toContinuousLinearMap.smulRight (T x (b i)) := by
    ext x v
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    conv_lhs => rw [← b.sum_repr v, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
  rw [heq]
  suffices hsum : ∀ s : Finset (Fin (Module.finrank ℝ Z)), Continuous fun x ↦
      ∑ i ∈ s, (b.coord i).toContinuousLinearMap.smulRight (T x (b i)) from
    hsum Finset.univ
  intro s
  refine Finset.induction_on s (by simpa using continuous_const) fun a s ha ih ↦ ?_
  have hterm : Continuous fun x ↦
      (b.coord a).toContinuousLinearMap.smulRight (T x (b a)) :=
    ((ContinuousLinearMap.smulRightL ℝ Z Z) (b.coord a).toContinuousLinearMap).continuous.comp
      (hT a)
  have hadd : Continuous fun x ↦
      (b.coord a).toContinuousLinearMap.smulRight (T x (b a)) +
        ∑ i ∈ s, (b.coord i).toContinuousLinearMap.smulRight (T x (b i)) :=
    hterm.add ih
  simpa only [Finset.sum_insert ha] using hadd

private lemma continuous_fderiv_charFlow_fwd (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (t₀ : ℝ) :
    Continuous (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
      fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        charFlow c E q.1 t₀ w.1 w.2) q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s₀, z₀⟩
  let a := min s₀ t₀ - 1
  let b := max s₀ t₀ + 1
  have hab : a ≤ b := by linarith [min_le_right s₀ t₀, le_max_right s₀ t₀]
  have hs₀ : s₀ ∈ Set.Ioo a b := ⟨by linarith [min_le_left s₀ t₀], by linarith [le_max_left s₀ t₀]⟩
  have ht₀ : t₀ ∈ Set.Icc a b := ⟨by linarith [min_le_right s₀ t₀],
    by linarith [le_max_right s₀ t₀]⟩
  obtain ⟨K, _, hK⟩ := exists_charVecField_bounds hE c a b
  have hF_cont : ContinuousOn (uncurry (charVecField c E)) (Set.Icc a b ×ˢ Set.univ) :=
    (continuous_uncurry_charVecField c hE.continuousOn).continuousOn
  have hpath := ODE.contDiff_nonautFlow_path (n := (0 : ℕ∞)) ht₀ hF_cont
    (fun τ _ ↦ contDiff_charVecField c (fun _ hτ ↦ hE.contDiff hτ) τ)
    (fun _ hk ↦ continuousOn_iteratedFDeriv_charVecField hE c a b hk) hK
  let Φ : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →
      C(Set.Icc a b, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) := fun w ↦
    ⟨fun s : Set.Icc a b ↦ ODE.nonautFlow (charVecField c E) a b t₀ w s,
      (ODE.continuousOn_nonautFlow ht₀ hF_cont hK w).comp_continuous continuous_subtype_val
        fun s ↦ s.2⟩
  let bz := Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
  let T : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →
      ((EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →L[ℝ]
        (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) := fun q ↦
    (ContinuousMap.evalCLM (R := ℝ) (projIcc a b hab q.1)).comp (fderiv ℝ Φ q.2)
  have hT_cont : Continuous T := by
    refine continuous_clm_of_basis_apply bz fun i ↦ ?_
    have h1 : Continuous fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
        fderiv ℝ Φ q.2 (bz i) :=
      ((ContinuousLinearMap.apply ℝ _ (bz i)).continuous.comp
        ((hpath.continuous_fderiv one_ne_zero).comp continuous_snd))
    have h2 : Continuous fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
        projIcc a b hab q.1 :=
      continuous_projIcc.comp continuous_fst
    exact h1.eval h2
  refine hT_cont.continuousAt.congr ?_
  filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs₀, mem_univ z₀⟩] with q hq
  have hq_mem : q.1 ∈ Set.Icc a b := Ioo_subset_Icc_self hq.1
  have hcomp : (fun w ↦ charFlow c E q.1 t₀ w.1 w.2) =
      (ContinuousMap.evalCLM (R := ℝ) ⟨q.1, hq_mem⟩) ∘ Φ := by
    ext1 w; exact charFlow_eq_nonautFlow_on hE c hq_mem ht₀ w.1 w.2
  have hf_eq := ((ContinuousMap.evalCLM (R := ℝ) ⟨q.1, hq_mem⟩).hasFDerivAt.comp q.2
    ((hpath.differentiable one_ne_zero q.2).hasFDerivAt)).fderiv
  rw [← hcomp] at hf_eq
  dsimp only [T]
  rw [projIcc_of_mem hab hq_mem, ← hf_eq]

private lemma continuous_fderiv_charFlow_bwd (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) :
    Continuous (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
      fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        charFlow c E 0 q.1 w.1 w.2) q.2) := by
  let Z := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let Φbwd : ℝ × Z → Z := fun q ↦ charFlow c E 0 q.1 q.2.1 q.2.2
  have hΦbwd_cont : Continuous Φbwd := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, z₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    let a := min 0 t₀ - 1
    let b := max 0 t₀ + 1
    obtain ⟨K, hK0, hK⟩ := exists_charVecField_bounds hE c a b
    have hF_cont : ContinuousOn (uncurry (charVecField c E)) (Set.Icc a b ×ˢ Set.univ) :=
      (continuous_uncurry_charVecField c hE.continuousOn).continuousOn
    have h0 : (0 : ℝ) ∈ Set.Icc a b := ⟨by linarith [min_le_left 0 t₀],
      by linarith [le_max_left 0 t₀]⟩
    let C : ℝ := Real.exp (K * (b - a))
    have hC_pos : 0 < C := Real.exp_pos _
    have ht_cont : ContinuousAt (fun t ↦ Φbwd (t, z₀)) t₀ :=
      (hasDerivAt_charFlow_initTime hE c 0 t₀ z₀.1 z₀.2).continuousAt
    obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := Metric.continuousAt_iff.mp ht_cont (ε / 2) (half_pos hε)
    let δ := min (min δ₁ 1) (ε / (2 * C))
    have hδ : 0 < δ := lt_min (lt_min hδ₁ zero_lt_one) (by positivity)
    refine ⟨δ, hδ, fun q hq ↦ ?_⟩
    rw [Prod.dist_eq] at hq
    have hqt : dist q.1 t₀ < min δ₁ 1 := (lt_of_le_of_lt (le_max_left _ _) hq).trans_le
      (min_le_left _ _)
    have hqz : dist q.2 z₀ < ε / (2 * C) := (lt_of_le_of_lt (le_max_right _ _) hq).trans_le
      (min_le_right _ _)
    have hq1_mem : q.1 ∈ Set.Icc a b := by
      have hqt1 : |q.1 - t₀| < 1 := by
        rw [← Real.dist_eq]; exact hqt.trans_le (min_le_right _ _)
      rw [abs_lt] at hqt1
      exact ⟨by linarith [min_le_right (0 : ℝ) t₀, hqt1.1],
        by linarith [le_max_right (0 : ℝ) t₀, hqt1.2]⟩
    have hdist1 : dist (Φbwd q) (Φbwd (q.1, z₀)) ≤ C * dist q.2 z₀ := by
      dsimp only [Φbwd]
      rw [charFlow_eq_nonautFlow_on hE c h0 hq1_mem, charFlow_eq_nonautFlow_on hE c h0 hq1_mem]
      refine (ODE.dist_nonautFlow_self_le hq1_mem h0 hF_cont hK q.2 z₀).trans ?_
      rw [mul_comm C]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) dist_nonneg
      have habs : |0 - q.1| ≤ b - a := by
        rw [abs_le]; constructor <;> linarith [h0.1, h0.2, hq1_mem.1, hq1_mem.2]
      exact mul_le_mul_of_nonneg_left habs hK0
    have hdist2 : dist (Φbwd (q.1, z₀)) (Φbwd (t₀, z₀)) < ε / 2 :=
      hδ₁_bound (lt_of_lt_of_le hqt (min_le_left _ _))
    calc dist (Φbwd q) (Φbwd (t₀, z₀))
        ≤ dist (Φbwd q) (Φbwd (q.1, z₀)) + dist (Φbwd (q.1, z₀)) (Φbwd (t₀, z₀)) :=
          dist_triangle _ _ _
      _ < C * (ε / (2 * C)) + ε / 2 :=
          add_lt_add_of_le_of_lt (hdist1.trans (mul_le_mul_of_nonneg_left hqz.le hC_pos.le)) hdist2
      _ = ε := by
          have hC0 : C ≠ 0 := hC_pos.ne'
          calc C * (ε / (2 * C)) + ε / 2 = ε / 2 + ε / 2 := by
                congr 1; field_simp [hC0]
            _ = ε := add_halves ε
  let A : ℝ × Z → (Z →L[ℝ] Z) := fun q ↦
    fderiv ℝ (fun w : Z ↦ charFlow c E q.1 0 w.1 w.2) (Φbwd q)
  let B : ℝ × Z → (Z →L[ℝ] Z) := fun q ↦
    fderiv ℝ (fun w : Z ↦ charFlow c E 0 q.1 w.1 w.2) q.2
  have hu : ∀ q : ℝ × Z, { u : (Z →L[ℝ] Z)ˣ // (u : Z →L[ℝ] Z) = A q ∧ (↑u⁻¹ : Z →L[ℝ] Z) = B q } :=
      fun q ↦ by
    have h1 : (fun w : Z ↦ charFlow c E q.1 0 (charX c E 0 q.1 w.1 w.2)
        (charP c E 0 q.1 w.1 w.2)) = id := funext fun w ↦ charFlow_inv hE c q.1 0 w.1 w.2
    have h2 : (fun w : Z ↦ charFlow c E 0 q.1 (charX c E q.1 0 w.1 w.2)
        (charP c E q.1 0 w.1 w.2)) = id := funext fun w ↦ charFlow_inv hE c 0 q.1 w.1 w.2
    have hd1 : HasFDerivAt (fun w : Z ↦ charFlow c E q.1 0 w.1 w.2) (A q) (Φbwd q) :=
      ((contDiff_charFlow hE c q.1 0).differentiable one_ne_zero (Φbwd q)).hasFDerivAt
    have hd2 : HasFDerivAt (fun w : Z ↦ charFlow c E 0 q.1 w.1 w.2) (B q) q.2 :=
      ((contDiff_charFlow hE c 0 q.1).differentiable one_ne_zero q.2).hasFDerivAt
    have hΦ_inv : charFlow c E q.1 0 (Φbwd q).1 (Φbwd q).2 = q.2 :=
      charFlow_inv hE c q.1 0 q.2.1 q.2.2
    have hd1' : HasFDerivAt (fun w : Z ↦ charFlow c E 0 q.1 w.1 w.2) (B q)
        (charFlow c E q.1 0 (Φbwd q).1 (Φbwd q).2) := by
      rw [hΦ_inv]; exact hd2
    have hcomp1 : A q * B q = 1 := by
      have hc := hd1.comp q.2 hd2
      change HasFDerivAt (fun w : Z ↦ charFlow c E q.1 0 (charX c E 0 q.1 w.1 w.2)
        (charP c E 0 q.1 w.1 w.2)) (A q * B q) q.2 at hc
      rw [h1] at hc
      simpa only [ContinuousLinearMap.one_def] using hc.unique (hasFDerivAt_id q.2)
    have hcomp2 : B q * A q = 1 := by
      have hc := hd1'.comp (Φbwd q) hd1
      change HasFDerivAt (fun w : Z ↦ charFlow c E 0 q.1 (charX c E q.1 0 w.1 w.2)
        (charP c E q.1 0 w.1 w.2)) (B q * A q) (Φbwd q) at hc
      rw [h2] at hc
      simpa only [ContinuousLinearMap.one_def] using hc.unique (hasFDerivAt_id (Φbwd q))
    exact ⟨⟨A q, B q, hcomp1, hcomp2⟩, rfl, rfl⟩
  have hinv_eq : B = fun q ↦ Ring.inverse (A q) := by
    ext1 q
    obtain ⟨u, huA, huB⟩ := hu q
    rw [← huA, ← huB, Ring.inverse_unit]
  change Continuous B
  rw [hinv_eq, continuous_iff_continuousAt]
  intro q
  have hA_cont : ContinuousAt A q :=
    ((continuous_fderiv_charFlow_fwd hE c 0).comp (continuous_fst.prodMk hΦbwd_cont)).continuousAt
  obtain ⟨u, huA, _⟩ := hu q
  have hinv_cont : ContinuousAt Ring.inverse (A q) := by
    rw [← huA]
    exact (hasFDerivAt_ringInverse (𝕜 := ℝ) u).continuousAt
  exact hinv_cont.comp hA_cont

private lemma hasFDerivAt_of_continuous_partials_prod {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {f : ℝ × Z → Z} {Lt : ℝ × Z → Z} {Lz : ℝ × Z → (Z →L[ℝ] Z)}
    (hLt_cont : Continuous Lt) (hLz_cont : Continuous Lz)
    (hft : ∀ p : ℝ × Z, HasDerivAt (fun t ↦ f (t, p.2)) (Lt p) p.1)
    (hfz : ∀ p : ℝ × Z, HasFDerivAt (fun z ↦ f (p.1, z)) (Lz p) p.2) (p : ℝ × Z) :
    HasFDerivAt f
      ((ContinuousLinearMap.fst ℝ ℝ Z).smulRight (Lt p) +
        (Lz p).comp (ContinuousLinearMap.snd ℝ ℝ Z)) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have h1 : ∀ᶠ q in 𝓝 p, ‖Lt q - Lt p‖ ≤ c / 2 :=
    (Metric.continuousAt_iff'.mp hLt_cont.continuousAt (c / 2) (by positivity)).mono fun q hq ↦ by
      rw [dist_eq_norm] at hq; exact hq.le
  have h2 : ∀ᶠ q in 𝓝 p, ‖Lz q - Lz p‖ ≤ c / 2 :=
    (Metric.continuousAt_iff'.mp hLz_cont.continuousAt (c / 2) (by positivity)).mono fun q hq ↦ by
      rw [dist_eq_norm] at hq; exact hq.le
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (h1.and h2)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × Z) hδ] with h hh
  have hh_norm : ‖h‖ < δ := by simpa [mem_ball, dist_zero_right] using hh
  let φ₁ : ℝ → Z := fun θ ↦ f (p.1 + θ * h.1, p.2 + h.2) - θ • (h.1 • Lt p)
  have hφ₁_d : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt φ₁ (h.1 • (Lt (p.1 + θ * h.1, p.2 + h.2) - Lt p)) (Set.Icc 0 1) θ := by
    intro θ hθ
    have hl : HasDerivAt (fun r : ℝ ↦ p.1 + r * h.1) h.1 θ := by
      simpa using ((hasDerivAt_id θ).mul_const h.1).const_add p.1
    have hd := (hft (p.1 + θ * h.1, p.2 + h.2)).scomp θ hl
    have hsub := hd.sub ((hasDerivAt_id θ).smul_const (h.1 • Lt p))
    exact hsub.congr_deriv (by simp only [one_smul, smul_sub]) |>.hasDerivWithinAt
  have hφ₁_bound : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖h.1 • (Lt (p.1 + θ * h.1, p.2 + h.2) - Lt p)‖ ≤ (c / 2) * ‖h‖ := by
    intro θ hθ
    have hmem : (p.1 + θ * h.1, p.2 + h.2) ∈ Metric.ball p δ := by
      rw [Metric.mem_ball, dist_eq_norm, Prod.mk_sub_mk, add_sub_cancel_left, add_sub_cancel_left,
        Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg hθ.1]
      have hθ1 : θ * |h.1| ≤ ‖h‖ :=
        (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans
          (by simpa [Real.norm_eq_abs] using norm_fst_le h)
      exact max_lt (hθ1.trans_lt hh_norm) ((norm_snd_le h).trans_lt hh_norm)
    rw [norm_smul, Real.norm_eq_abs]
    calc |h.1| * ‖Lt (p.1 + θ * h.1, p.2 + h.2) - Lt p‖
        ≤ ‖h‖ * (c / 2) := mul_le_mul (by simpa [Real.norm_eq_abs] using norm_fst_le h)
          (hball hmem).1 (norm_nonneg _) (norm_nonneg _)
      _ = (c / 2) * ‖h‖ := mul_comm _ _
  have hest₁ : ‖f (p.1 + h.1, p.2 + h.2) - f (p.1, p.2 + h.2) - h.1 • Lt p‖ ≤
      (c / 2) * ‖h‖ := by
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hφ₁_d
      hφ₁_bound (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    rw [sub_right_comm] at hmv
    simpa [φ₁] using hmv
  let φ₂ : ℝ → Z := fun θ ↦ f (p.1, p.2 + θ • h.2) - θ • Lz p h.2
  have hφ₂_d : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt φ₂ ((Lz (p.1, p.2 + θ • h.2) - Lz p) h.2) (Set.Icc 0 1) θ := by
    intro θ hθ
    have hl : HasDerivAt (fun r : ℝ ↦ p.2 + r • h.2) h.2 θ := by
      simpa using ((hasDerivAt_id θ).smul_const h.2).const_add p.2
    have hd := (hfz (p.1, p.2 + θ • h.2)).comp_hasDerivAt θ hl
    have hsub := hd.sub ((hasDerivAt_id θ).smul_const (Lz p h.2))
    exact hsub.congr_deriv (by simp) |>.hasDerivWithinAt
  have hφ₂_bound : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖(Lz (p.1, p.2 + θ • h.2) - Lz p) h.2‖ ≤ (c / 2) * ‖h‖ := by
    intro θ hθ
    have hmem : (p.1, p.2 + θ • h.2) ∈ Metric.ball p δ := by
      rw [Metric.mem_ball, dist_eq_norm, Prod.mk_sub_mk, sub_self, add_sub_cancel_left,
        Prod.norm_def, norm_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
      exact max_lt hδ (((mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans
        (norm_snd_le h)).trans_lt hh_norm)
    calc ‖(Lz (p.1, p.2 + θ • h.2) - Lz p) h.2‖
        ≤ ‖Lz (p.1, p.2 + θ • h.2) - Lz p‖ * ‖h.2‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (c / 2) * ‖h‖ := mul_le_mul (hball hmem).2 (norm_snd_le h) (norm_nonneg _) (by positivity)
  have hest₂ : ‖f (p.1, p.2 + h.2) - f p - Lz p h.2‖ ≤ (c / 2) * ‖h‖ := by
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hφ₂_d
      hφ₂_bound (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    rw [sub_right_comm] at hmv
    simpa [φ₂] using hmv
  have hdecomp : f (p + h) - f p -
      ((ContinuousLinearMap.fst ℝ ℝ Z).smulRight (Lt p) +
        (Lz p).comp (ContinuousLinearMap.snd ℝ ℝ Z)) h =
      (f (p.1 + h.1, p.2 + h.2) - f (p.1, p.2 + h.2) - h.1 • Lt p) +
        (f (p.1, p.2 + h.2) - f p - Lz p h.2) := by
    conv_lhs => rw [← Prod.mk.eta (p := p + h), ← Prod.mk.eta (p := p)]
    simp only [Prod.fst_add, Prod.snd_add, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']
    abel
  rw [hdecomp]
  exact (norm_add_le _ _).trans (by linarith)

/-- Joint $C^1$ regularity of `(t, z) ↦ charFlow c E 0 t z.1 z.2` on `ℝ × (E3 × E3)`. -/
theorem contDiff_charFlow_joint (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) :
    ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      charFlow c E 0 q.1 q.2.1 q.2.2) := by
  let Z := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let f : ℝ × Z → Z := fun q ↦ charFlow c E 0 q.1 q.2.1 q.2.2
  let Lz : ℝ × Z → (Z →L[ℝ] Z) := fun q ↦
    fderiv ℝ (fun w : Z ↦ charFlow c E 0 q.1 w.1 w.2) q.2
  let Lt : ℝ × Z → Z := fun q ↦ Lz q (-charVecField c E q.1 q.2)
  have hLz_cont : Continuous Lz := continuous_fderiv_charFlow_bwd hE c
  have hLt_cont : Continuous Lt :=
    hLz_cont.clm_apply (continuous_uncurry_charVecField c hE.continuousOn).neg
  let Df : ℝ × Z → (ℝ × Z →L[ℝ] Z) := fun p ↦
    (ContinuousLinearMap.fst ℝ ℝ Z).smulRight (Lt p) +
      (Lz p).comp (ContinuousLinearMap.snd ℝ ℝ Z)
  have hDf_cont : Continuous Df := by
    have h1 : Continuous fun p ↦ (ContinuousLinearMap.fst ℝ ℝ Z).smulRight (Lt p) :=
      ((ContinuousLinearMap.smulRightL ℝ (ℝ × Z) Z)
        (ContinuousLinearMap.fst ℝ ℝ Z)).continuous.comp hLt_cont
    have h2 : Continuous fun p ↦ (Lz p).comp (ContinuousLinearMap.snd ℝ ℝ Z) :=
      ((ContinuousLinearMap.compL ℝ (ℝ × Z) Z Z).flip
        (ContinuousLinearMap.snd ℝ ℝ Z)).continuous.comp hLz_cont
    exact h1.add h2
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨Df, hDf_cont, fun p ↦ hasFDerivAt_of_continuous_partials_prod hLt_cont hLz_cont
    (fun q ↦ hasDerivAt_charFlow_initTime hE c 0 q.1 q.2.1 q.2.2)
    (fun q ↦ ((contDiff_charFlow hE c 0 q.1).differentiable one_ne_zero q.2).hasFDerivAt) p⟩

/-- Joint $C^1$ regularity on `(-1, T) ×ˢ univ` (and hence on `[0, ∞) ×ˢ univ`). -/
theorem contDiffOn_charFlow_joint (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (S : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) :
    ContDiffOn ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      charFlow c E 0 q.1 q.2.1 q.2.2) S :=
  (contDiff_charFlow_joint hE c).contDiffOn

/-- Joint differentiability at every `(t, x, p)` (including `t = 0`). -/
theorem differentiableAt_charFlow_joint (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (t : ℝ) (x p : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      charFlow c E 0 q.1 q.2.1 q.2.2) (t, x, p) :=
  (contDiff_charFlow_joint hE c).differentiable one_ne_zero (t, x, p)

end Smoothness

/-! ### 4. Variational ODE, Liouville Determinant Theorem, and Volume Preservation -/

section Liouville

variable {E : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- Variational ODE for the spatial Jacobian of the characteristic flow:
`∂_τ D_z(charFlow c E τ t₀ ·)(z) = D_z(charVecField c E τ)(charFlow c E τ t₀ z) ∘L
D_z(charFlow c E τ t₀ ·)(z)`. -/
theorem hasDerivAt_fderiv_charFlow (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (t₀ τ : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt
      (fun r ↦ fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        charFlow c E r t₀ w.1 w.2) z)
      ((fderiv ℝ (charVecField c E τ) (charFlow c E τ t₀ z.1 z.2)).comp
        (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          charFlow c E τ t₀ w.1 w.2) z)) τ := by
  let Z := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let Φ : ℝ → Z → Z := fun r w ↦ charFlow c E r t₀ w.1 w.2
  let DΦ : ℝ → Z →L[ℝ] Z := fun r ↦ fderiv ℝ (Φ r) z
  let DF : ℝ → Z →L[ℝ] Z := fun r ↦
    (fderiv ℝ (charVecField c E r) (Φ r z)).comp (DΦ r)
  have hΦ_cont : Continuous (fun r ↦ Φ r z) :=
    continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_charFlow hE c r t₀ z.1 z.2).continuousAt
  have hDF_cont : Continuous DF :=
    ((continuous_fderiv_charVecField hE c).comp (continuous_id.prodMk hΦ_cont)).clm_comp
      ((continuous_fderiv_charFlow_fwd hE c t₀).comp (continuous_id.prodMk continuous_const))
  have hrep : ∀ r : ℝ, DΦ r =
      ContinuousLinearMap.id ℝ Z + ∫ u in t₀..r, DF u := fun r ↦ by
    let a := min t₀ r - 1
    let b := max t₀ r + 1
    obtain ⟨K, hK0, hK⟩ := exists_charVecField_bounds hE c a b
    have hF_cont : ContinuousOn (uncurry (charVecField c E)) (Set.Icc a b ×ˢ Set.univ) :=
      (continuous_uncurry_charVecField c hE.continuousOn).continuousOn
    let C : ℝ := K * Real.exp (K * (b - a))
    let G : Z → ℝ → Z := fun w u ↦ charVecField c E u (Φ u w)
    have hG_meas : ∀ w : Z, Continuous (G w) := fun w ↦ by
      have hw_cont : Continuous (fun u ↦ Φ u w) :=
        continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_charFlow hE c u t₀ w.1 w.2).continuousAt
      change Continuous (Function.uncurry (charVecField c E) ∘ fun u ↦ (u, Φ u w))
      exact (continuous_uncurry_charVecField c hE.continuousOn).comp (continuous_id.prodMk hw_cont)
    have hG_lip : ∀ᵐ u ∂volume.restrict (Set.uIoc t₀ r),
        LipschitzOnWith (Real.nnabs C) (G · u) (Metric.ball z 1) := by
      refine (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun u hu ↦ ?_)
      have hu_mem : u ∈ Set.Icc a b := by
        rcases mem_uIcc.mp (uIoc_subset_uIcc hu) with h | h <;>
          exact ⟨by linarith [min_le_left t₀ r, min_le_right t₀ r, h.1],
                 by linarith [le_max_left t₀ r, le_max_right t₀ r, h.2]⟩
      have ht₀_mem : t₀ ∈ Set.Icc a b :=
        ⟨by linarith [min_le_left t₀ r], by linarith [le_max_left t₀ r]⟩
      refine LipschitzOnWith.of_dist_le_mul fun w₁ _ w₂ _ ↦ ?_
      rw [Real.coe_nnabs, abs_of_nonneg (by positivity), dist_eq_norm, dist_eq_norm]
      have hlip_flow : ‖Φ u w₁ - Φ u w₂‖ ≤ Real.exp (K * (b - a)) * ‖w₁ - w₂‖ := by
        dsimp only [Φ]
        rw [charFlow_eq_nonautFlow_on hE c hu_mem ht₀_mem,
          charFlow_eq_nonautFlow_on hE c hu_mem ht₀_mem]
        have hd := ODE.dist_nonautFlow_self_le ht₀_mem hu_mem hF_cont hK w₁ w₂
        rw [dist_eq_norm, dist_eq_norm, mul_comm] at hd
        refine hd.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
        have habs : |u - t₀| ≤ b - a := by
          rw [abs_le]; constructor <;> linarith [hu_mem.1, hu_mem.2, ht₀_mem.1, ht₀_mem.2]
        exact mul_le_mul_of_nonneg_left habs hK0
      calc ‖charVecField c E u (Φ u w₁) - charVecField c E u (Φ u w₂)‖
          ≤ K * ‖Φ u w₁ - Φ u w₂‖ := hK u hu_mem _ _
        _ ≤ K * (Real.exp (K * (b - a)) * ‖w₁ - w₂‖) := mul_le_mul_of_nonneg_left hlip_flow hK0
        _ = C * ‖w₁ - w₂‖ := by simp only [C, mul_assoc]
    have hG_diff : ∀ᵐ u ∂volume.restrict (Set.uIoc t₀ r), HasFDerivAt (G · u) (DF u) z :=
      ae_of_all _ fun u ↦ by
        have hd_vec : HasFDerivAt (charVecField c E u)
            (fderiv ℝ (charVecField c E u) (Φ u z)) (Φ u z) :=
          (hasFDerivAt_charVecField hE c u (Φ u z)).differentiableAt.hasFDerivAt
        have hd_flow : HasFDerivAt (Φ u) (DΦ u) z :=
          ((contDiff_charFlow hE c u t₀).differentiable one_ne_zero z).hasFDerivAt
        exact hd_vec.comp z hd_flow
    have hint := hasFDerivAt_integral_of_dominated_loc_of_lip_interval
      (Metric.ball_mem_nhds z one_pos)
      (Eventually.of_forall fun w ↦ (hG_meas w).aestronglyMeasurable.restrict)
      ((hG_meas z).intervalIntegrable t₀ r) hDF_cont.aestronglyMeasurable.restrict hG_lip
      intervalIntegrable_const hG_diff
    have hadd : HasFDerivAt (fun w : Z ↦ w + ∫ u in t₀..r, G w u)
        (ContinuousLinearMap.id ℝ Z + ∫ u in t₀..r, DF u) z :=
      (hasFDerivAt_id z).fun_add hint.2
    have hfun : (fun w : Z ↦ w + ∫ u in t₀..r, G w u) = Φ r := by
      ext1 w
      exact (charFlow_eq_integral hE c r t₀ w.1 w.2).symm
    rw [hfun] at hadd
    exact hadd.fderiv
  have hprim := ((hDF_cont.integral_hasStrictDerivAt t₀ τ).hasDerivAt).const_add
    (ContinuousLinearMap.id ℝ Z)
  exact hprim.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ hrep r)

/-- The characteristic vector field is divergence-free: `trace (D_z charVecField) = 0`. -/
theorem trace_fderiv_charVecField (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (τ : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      ((fderiv ℝ (charVecField c E τ) z :
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) = 0 := by
  let bE := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let bZ := bE.prod bE
  rw [LinearMap.trace_eq_matrix_trace ℝ bZ]
  have hf := (hasFDerivAt_charVecField hE c τ z).fderiv
  have hdiag : ∀ k : Fin 3 ⊕ Fin 3,
      LinearMap.toMatrix bZ bZ ((fderiv ℝ (charVecField c E τ) z :
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) k k = 0 := by
    intro k
    rw [LinearMap.toMatrix_apply, hf]
    rcases k with i | j <;> simp [bZ, bE]
  simp [Matrix.trace, hdiag]

/-- **Liouville's theorem**: the phase-space Jacobian determinant of `charFlow` equals `1`
everywhere for all `s, t : ℝ`. -/
theorem det_fderiv_charFlow (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (s t : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    LinearMap.det ((fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      charFlow c E s t w.1 w.2) z :
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) = 1 := by
  let Z := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let bE := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let bZ := bE.prod bE
  let coeL : (Z →L[ℝ] Z) →ₗ[ℝ] (Z →ₗ[ℝ] Z) :=
    { toFun := fun L ↦ L.toLinearMap, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let toMat : (Z →L[ℝ] Z) →ₗ[ℝ] Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
    (LinearMap.toMatrix bZ bZ).comp coeL
  let toMatC : (Z →L[ℝ] Z) →L[ℝ] Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
    toMat.toContinuousLinearMap
  let X : ℝ → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := fun τ ↦
    toMatC (fderiv ℝ (fun w : Z ↦ charFlow c E τ t w.1 w.2) z)
  let A : ℝ → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := fun τ ↦
    toMatC (fderiv ℝ (charVecField c E τ) (charFlow c E τ t z.1 z.2))
  have hΦ_cont : Continuous (fun τ ↦ charFlow c E τ t z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_charFlow hE c τ t z.1 z.2).continuousAt
  have hA_cont : Continuous A :=
    toMatC.continuous.comp ((continuous_fderiv_charVecField hE c).comp
      (continuous_id.prodMk hΦ_cont))
  have hX_deriv : ∀ τ : ℝ, HasDerivWithinAt X (A τ * X τ) Set.univ τ := fun τ ↦ by
    have hd := toMatC.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_fderiv_charFlow hE c t τ z)
    refine hd.congr_deriv ?_ |>.hasDerivWithinAt
    change LinearMap.toMatrix bZ bZ ((fderiv ℝ (charVecField c E τ) (charFlow c E τ t z.1 z.2)).comp
      (fderiv ℝ (fun w : Z ↦ charFlow c E τ t w.1 w.2) z)).toLinearMap = A τ * X τ
    exact LinearMap.toMatrix_comp bZ bZ bZ _ _
  have hdet := Matrix.det_eq_exp_integral_trace_mul ordConnected_univ hA_cont.continuousOn
    (fun τ _ ↦ hX_deriv τ) (mem_univ t) (mem_univ s)
  have hAtr : ∀ τ : ℝ, (A τ).trace = 0 := fun τ ↦ by
    let Lτ : Z →ₗ[ℝ] Z :=
      ((fderiv ℝ (charVecField c E τ) (charFlow c E τ t z.1 z.2) : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z)
    have htr := LinearMap.trace_eq_matrix_trace ℝ bZ Lτ
    change ((LinearMap.toMatrix bZ bZ) Lτ).trace = 0
    rw [← htr]
    exact trace_fderiv_charVecField hE c τ (charFlow c E τ t z.1 z.2)
  have hXt : X t = 1 := by
    have heq : (fun w : Z ↦ charFlow c E t t w.1 w.2) = id :=
      funext fun w ↦ charFlow_init c E t w.1 w.2
    have hfd : fderiv ℝ (fun w : Z ↦ charFlow c E t t w.1 w.2) z = ContinuousLinearMap.id ℝ Z := by
      rw [heq]; exact fderiv_id
    change LinearMap.toMatrix bZ bZ
      (fderiv ℝ (fun w : Z ↦ charFlow c E t t w.1 w.2) z).toLinearMap = 1
    rw [hfd]
    exact LinearMap.toMatrix_id bZ
  simp only [hAtr, intervalIntegral.integral_zero, Real.exp_zero, one_mul, hXt,
    Matrix.det_one] at hdet
  rw [← LinearMap.det_toMatrix bZ]
  exact hdet

/-- Volume preservation (Liouville property) of the characteristic flow `charFlow c E s t` on
phase space $\mathbb{R}^3 \times \mathbb{R}^3$. -/
theorem measurePreserving_charFlow (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (s t : ℝ) :
    MeasurePreserving (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      charFlow c E s t z.1 z.2) volume volume := by
  let Z := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let Φ : Z → Z := fun z ↦ charFlow c E s t z.1 z.2
  have hΦ_cont : Continuous Φ := (contDiff_charFlow hE c s t).continuous
  refine ⟨hΦ_cont.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply hΦ_cont.measurable hA]
  have hpre_meas : MeasurableSet (Φ ⁻¹' A) := hA.preimage hΦ_cont.measurable
  have hΦ_inj : Function.Injective Φ := fun z₁ z₂ hz ↦ by
    have h1 := charFlow_inv hE c t s z₁.1 z₁.2
    have h2 := charFlow_inv hE c t s z₂.1 z₂.2
    rw [charX_apply, charP_apply, Prod.mk.eta] at h1 h2
    rw [← h1, ← h2]
    exact congrArg (fun w : Z ↦ charFlow c E t s w.1 w.2) hz
  have hΦ_surj : Function.Surjective Φ := fun w ↦
    ⟨charFlow c E t s w.1 w.2, charFlow_inv hE c s t w.1 w.2⟩
  have := Measure.prod.instIsAddHaarMeasure
    (volume : Measure (EuclideanSpace ℝ (Fin 3))) (volume : Measure (EuclideanSpace ℝ (Fin 3)))
  have hcov := lintegral_abs_det_fderiv_eq_addHaar_image (μ := (volume : Measure Z)) hpre_meas
    (fun z _ ↦ ((contDiff_charFlow hE c s t).differentiable one_ne_zero z).hasFDerivAt
      |>.hasFDerivWithinAt) hΦ_inj.injOn
  rw [hΦ_surj.image_preimage A] at hcov
  rw [← hcov, ← setLIntegral_one (Φ ⁻¹' A)]
  refine setLIntegral_congr_fun hpre_meas fun z _ ↦ ?_
  have hdet1 := det_fderiv_charFlow hE c s t z
  have h1 : ENNReal.ofReal |LinearMap.det ((fderiv ℝ Φ z : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z)| = 1 := by
    rw [hdet1]; simp
  exact h1.symm

end Liouville

/-! ### 5. Equivalence with Classical Solutions of the Relativistic Vlasov Equation -/

section VlasovEquivalence

/-- Every classical Vlasov solution `g` is constant along characteristics:
$g(t, x, p) = f^0(\mathcal{X}_c(0, t, x, p), \mathcal{P}_c(0, t, x, p))$ for $t \ge 0$. -/
theorem eq_charFlow_of_isClassicalVlasovSol {c : WithTop ℝ} {β : ℝ}
    {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    {f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : IsClassicalVlasovSol c β w f₀ g) {t : ℝ} (ht : 0 ≤ t)
    (x p : EuclideanSpace ℝ (Fin 3)) :
    g t x p = f₀ (charX c (selfForceField β w g) 0 t x p)
      (charP c (selfForceField β w g) 0 t x p) := by
  let E := selfForceField β w g
  have hE : IsCompactBoundedForceField E := hg.isCompactBoundedForceField
  let X : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ charX c E s t x p
  let P : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ charP c E s t x p
  let γ : ℝ → ℝ := fun s ↦ g s (X s) (P s)
  have hγ_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt γ 0 (Set.Ici 0) s := by
    intro s hs
    have hs0 : (0 : ℝ) ≤ s := hs
    let G : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun q ↦ g q.1 q.2.1 q.2.2
    have hG_diff : HasFDerivWithinAt G
        (fderivWithin ℝ G (Set.Ici 0 ×ˢ Set.univ) (s, X s, P s))
        (Set.Ici 0 ×ˢ Set.univ) (s, X s, P s) :=
      (hg.differentiableWithinAt hs0 (X s) (P s)).hasFDerivWithinAt
    have hd_curve : HasDerivWithinAt (fun r ↦ (r, X r, P r))
        (1, KineticTransport.relativisticVelocity c (P s), E s (X s)) (Set.Ici 0) s :=
      (hasDerivAt_id s).hasDerivWithinAt.prodMk
        ((hasDerivAt_charX hE c s t x p).hasDerivWithinAt.prodMk
          (hasDerivAt_charP_of_nonneg hE c hs0 t x p).hasDerivWithinAt)
    have hcomp := hG_diff.comp_hasDerivWithinAt s hd_curve
      fun r hr ↦ Set.mem_prod.mpr ⟨hr, Set.mem_univ _⟩
    have hdt : derivWithin (fun τ ↦ g τ (X s) (P s)) (Set.Ici 0) s =
        fderivWithin ℝ G (Set.Ici 0 ×ˢ Set.univ) (s, X s, P s) (1, 0, 0) := by
      have hd_t : HasDerivWithinAt (fun τ : ℝ ↦ (τ, X s, P s)) (1, (0, 0)) (Set.Ici 0) s :=
        (hasDerivAt_id s).hasDerivWithinAt.prodMk (hasDerivAt_const s (X s, P s)).hasDerivWithinAt
      have hc := hG_diff.comp_hasDerivWithinAt s hd_t
        fun r hr ↦ Set.mem_prod.mpr ⟨hr, Set.mem_univ _⟩
      exact hc.derivWithin (uniqueDiffOn_Ici 0 s hs)
    have hdx :
        fderiv ℝ (fun y ↦ g s y (P s)) (X s) (KineticTransport.relativisticVelocity c (P s)) =
          fderivWithin ℝ G (Set.Ici 0 ×ˢ Set.univ) (s, X s, P s)
            (0, KineticTransport.relativisticVelocity c (P s), 0) := by
      have hc := hG_diff.comp_hasFDerivAt (X s)
        ((hasFDerivAt_const s (X s)).prodMk (hasFDerivAt_prodMk_left (𝕜 := ℝ) (X s) (P s)))
        (Eventually.of_forall fun _ ↦ Set.mem_prod.mpr ⟨hs, Set.mem_univ _⟩)
      have hcomp_eq : (fun y ↦ g s y (P s)) = G ∘ fun y ↦ (s, y, P s) := rfl
      rw [hcomp_eq, hc.fderiv]; rfl
    have hdp : fderiv ℝ (fun u ↦ g s (X s) u) (P s) (E s (X s)) =
        fderivWithin ℝ G (Set.Ici 0 ×ˢ Set.univ) (s, X s, P s) (0, 0, E s (X s)) := by
      have hc := hG_diff.comp_hasFDerivAt (P s)
        ((hasFDerivAt_const s (P s)).prodMk (hasFDerivAt_prodMk_right (𝕜 := ℝ) (X s) (P s)))
        (Eventually.of_forall fun _ ↦ Set.mem_prod.mpr ⟨hs, Set.mem_univ _⟩)
      have hcomp_eq : (fun u ↦ g s (X s) u) = G ∘ fun u ↦ (s, X s, u) := rfl
      rw [hcomp_eq, hc.fderiv]; rfl
    refine hcomp.congr_deriv ?_
    have hvlasov := hg.vlasov_eq hs0 (X s) (P s)
    rw [hdt, hdx, hdp] at hvlasov
    have hlin : (1, KineticTransport.relativisticVelocity c (P s), E s (X s)) =
        ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)), (0 : EuclideanSpace ℝ (Fin 3))) +
          (0, KineticTransport.relativisticVelocity c (P s), 0) + (0, 0, E s (X s)) := by
      ext <;> simp
    change fderivWithin ℝ G (Set.Ici 0 ×ˢ Set.univ) (s, X s, P s)
      (1, KineticTransport.relativisticVelocity c (P s), E s (X s)) = 0
    rw [hlin, map_add, map_add, hvlasov]
  have hmv := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hγ_deriv
    (fun _ _ ↦ by simp) ht le_rfl
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmv
  have hres : f₀ (charX c E 0 t x p) (charP c E 0 t x p) = g t x p := by
    simpa only [γ, X, P, charX_init, charP_init, hg.init_eq] using hmv
  exact hres.symm

/-- Conversely, pulling back initial data $f^0$ along a compact-time bounded $C^1_b$
self-consistent characteristic flow yields a classical Vlasov solution. -/
theorem isClassicalVlasovSol_of_selfForceField {c : WithTop ℝ} {β : ℝ}
    {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    {f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {E : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsCompactBoundedForceField E) (hf₀_cd : ContDiff ℝ 1 (Function.uncurry f₀))
    (hf₀_nn : ∀ x p : EuclideanSpace ℝ (Fin 3), 0 ≤ f₀ x p)
    (hf₀_int : Integrable (Function.uncurry f₀))
    (hf_mom : ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin 3),
      Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
        f₀ (charX c E 0 t x p) (charP c E 0 t x p)))
    (hE_eq : E = selfForceField β w
      (fun t x p ↦ f₀ (charX c E 0 t x p) (charP c E 0 t x p))) :
    IsClassicalVlasovSol c β w f₀
      (fun t x p ↦ f₀ (charX c E 0 t x p) (charP c E 0 t x p)) := by
  let Z := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun t x p ↦ f₀ (charX c E 0 t x p) (charP c E 0 t x p)
  have hf_joint : ContDiff ℝ 1 (fun q : ℝ × Z ↦ f q.1 q.2.1 q.2.2) := by
    have heq : (fun q : ℝ × Z ↦ f q.1 q.2.1 q.2.2) =
        (Function.uncurry f₀) ∘ (fun q : ℝ × Z ↦ charFlow c E 0 q.1 q.2.1 q.2.2) := by
      ext q; rfl
    rw [heq]
    exact hf₀_cd.comp (contDiff_charFlow_joint hE c)
  refine ⟨fun x p ↦ by dsimp only [f]; rw [charX_init, charP_init], fun _ _ x p ↦ hf₀_nn _ _,
    hf_joint.contDiffOn, fun t _ ↦ ?_, hf_mom, hE_eq ▸ hE.continuousOn,
    fun t ht ↦ hE_eq ▸ hE.contDiff ht, hE_eq ▸ hE.continuousOn_fderiv,
    fun T hT ↦ hE_eq ▸ hE.exists_bounds hT, fun t ht x p ↦ ?_⟩
  · have hcomp : Function.uncurry (f t) =
        (Function.uncurry f₀) ∘ (fun z : Z ↦ charFlow c E 0 t z.1 z.2) := by
      ext z; rfl
    rw [hcomp]
    exact (measurePreserving_charFlow hE c 0 t).integrable_comp_of_integrable hf₀_int
  · let Φ : ℝ × Z → Z := fun q ↦ charFlow c E 0 q.1 q.2.1 q.2.2
    let L := fderiv ℝ (fun z : Z ↦ charFlow c E 0 t z.1 z.2) (x, p)
    have hf₀_diff := (hf₀_cd.differentiable one_ne_zero (Φ (t, x, p))).hasFDerivAt
    have hdt : derivWithin (fun τ ↦ f τ x p) (Set.Ici 0) t =
        fderiv ℝ (Function.uncurry f₀) (Φ (t, x, p))
          (L (-charVecField c E t (x, p))) := by
      have hc := (hf₀_diff.comp_hasDerivAt t
        (hasDerivAt_charFlow_initTime hE c 0 t x p)).hasDerivWithinAt (s := Set.Ici 0)
      change HasDerivWithinAt (fun τ ↦ f τ x p) _ (Set.Ici 0) t at hc
      exact hc.derivWithin (uniqueDiffOn_Ici 0 t ht)
    have hdx : fderiv ℝ (fun y ↦ f t y p) x (KineticTransport.relativisticVelocity c p) =
        fderiv ℝ (Function.uncurry f₀) (Φ (t, x, p))
          (L (KineticTransport.relativisticVelocity c p, 0)) := by
      have hd_z := ((contDiff_charFlow hE c 0 t).differentiable one_ne_zero (x, p)).hasFDerivAt
      have hc := (hf₀_diff.comp (x, p) hd_z).comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x p)
      change HasFDerivAt (fun y ↦ f t y p) _ x at hc
      dsimp only [L]; rw [hc.fderiv]; rfl
    have hdp : fderiv ℝ (fun u ↦ f t x u) p (selfForceField β w f t x) =
        fderiv ℝ (Function.uncurry f₀) (Φ (t, x, p)) (L (0, selfForceField β w f t x)) := by
      have hd_z := ((contDiff_charFlow hE c 0 t).differentiable one_ne_zero (x, p)).hasFDerivAt
      have hc := (hf₀_diff.comp (x, p) hd_z).comp p (hasFDerivAt_prodMk_right (𝕜 := ℝ) x p)
      change HasFDerivAt (fun u ↦ f t x u) _ p at hc
      dsimp only [L]; rw [hc.fderiv]; rfl
    rw [hdt, hdx, hdp, ← hE_eq]
    have hsum : -charVecField c E t (x, p) +
        (KineticTransport.relativisticVelocity c p, 0) + (0, E t x) = 0 := by
      ext <;> simp [charVecField_apply, max_eq_left ht]
    rw [← map_add, ← map_add, ← map_add, ← map_add, hsum, map_zero, map_zero]

/-- Specialization of `isClassicalVlasovSol_of_selfForceField` under `IsSmallInitialData`
with spatial decay rate `s > 3`. -/
theorem isClassicalVlasovSol_of_isSmallInitialData {c : WithTop ℝ} {β s η : ℝ}
    {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    {f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {E : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hs : 3 < s) (hf₀ : IsSmallInitialData s η f₀) (hE : IsCompactBoundedForceField E)
    (hE_eq : E = selfForceField β w
      (fun t x p ↦ f₀ (charX c E 0 t x p) (charP c E 0 t x p))) :
    IsClassicalVlasovSol c β w f₀
      (fun t x p ↦ f₀ (charX c E 0 t x p) (charP c E 0 t x p)) := by
  have hx_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      TauCeti.PDE.japaneseBracket x ^ (-s)) volume :=
    KineticTransport.integrable_japaneseBracket_neg_rpow
      (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hs)
  have hp_int : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ)) volume :=
    KineticTransport.integrable_japaneseBracket_neg_rpow
      (by rw [finrank_euclideanSpace_fin]; norm_num)
  have hf₀_int : Integrable (Function.uncurry f₀) := by
    have hprod : Integrable (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        η * (TauCeti.PDE.japaneseBracket q.1 ^ (-s) *
          TauCeti.PDE.japaneseBracket q.2 ^ (-8 : ℝ))) volume := by
      rw [Measure.volume_eq_prod]
      exact (hx_int.mul_prod hp_int).const_mul η
    refine hprod.mono' hf₀.contDiff.continuous.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    simpa [Function.uncurry, Real.norm_eq_abs, mul_assoc] using hf₀.abs_le q.1 q.2
  refine isClassicalVlasovSol_of_selfForceField hE hf₀.contDiff hf₀.init_nonneg hf₀_int ?_ hE_eq
  intro t ht x
  obtain ⟨M, _, hML⟩ := hE.exists_bounds ht
  have hM0 : 0 ≤ M := (norm_nonneg (E 0 0)).trans (hML 0 ⟨le_rfl, ht⟩ 0).1
  have hdrift : ∀ p : EuclideanSpace ℝ (Fin 3), ‖charP c E 0 t x p - p‖ ≤ t * M := fun p ↦ by
    rw [charP_eq_integral hE c le_rfl ht x p, sub_sub_cancel_left, norm_neg]
    calc ‖∫ τ in (0 : ℝ)..t, E τ (charX c E τ t x p)‖
        ≤ M * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
          rw [uIoc_of_le ht] at hτ
          exact (hML τ ⟨hτ.1.le, hτ.2⟩ _).1
      _ = t * M := by rw [sub_zero, abs_of_nonneg ht, mul_comm]
  let C : ℝ := Real.sqrt 2 * (t * M + 1)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hf_cont : Continuous (fun p ↦ f₀ (charX c E 0 t x p) (charP c E 0 t x p)) :=
    hf₀.contDiff.continuous.comp ((contDiff_charFlow hE c 0 t).continuous.comp
      (continuous_const.prodMk continuous_id))
  refine ((hp_int.const_mul (η * C ^ (8 : ℝ))).mono' hf_cont.aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_))
  rw [Real.norm_eq_abs]
  have hs0 : 0 ≤ s := by linarith
  have hjb_x : TauCeti.PDE.japaneseBracket (charX c E 0 t x p) ^ (-s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (TauCeti.PDE.one_le_japaneseBracket _) (by linarith)
  have hjb_p : TauCeti.PDE.japaneseBracket p ≤
      C * TauCeti.PDE.japaneseBracket (charP c E 0 t x p) := by
    have hpeetre := TauCeti.PDE.japaneseBracket_le_mul_sub p (charP c E 0 t x p)
    have hsub_le : TauCeti.PDE.japaneseBracket (p - charP c E 0 t x p) ≤ t * M + 1 := by
      rw [TauCeti.PDE.japaneseBracket_apply, Real.sqrt_le_left (by positivity)]
      have hn : ‖p - charP c E 0 t x p‖ ≤ t * M := by rw [norm_sub_rev]; exact hdrift p
      nlinarith [sq_nonneg (t * M), norm_nonneg (p - charP c E 0 t x p)]
    calc TauCeti.PDE.japaneseBracket p
        ≤ Real.sqrt 2 * TauCeti.PDE.japaneseBracket (charP c E 0 t x p) *
            TauCeti.PDE.japaneseBracket (p - charP c E 0 t x p) := hpeetre
      _ ≤ Real.sqrt 2 * TauCeti.PDE.japaneseBracket (charP c E 0 t x p) * (t * M + 1) :=
          mul_le_mul_of_nonneg_left hsub_le
            (mul_nonneg (Real.sqrt_nonneg _) (TauCeti.PDE.japaneseBracket_nonneg _))
      _ = C * TauCeti.PDE.japaneseBracket (charP c E 0 t x p) := by dsimp [C]; ring
  have hinv_p : TauCeti.PDE.japaneseBracket (charP c E 0 t x p) ^ (-8 : ℝ) ≤
      C ^ (8 : ℝ) * TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ) := by
    rw [Real.rpow_neg (TauCeti.PDE.japaneseBracket_nonneg _),
      Real.rpow_neg (TauCeti.PDE.japaneseBracket_nonneg _)]
    norm_cast
    have hp_pos := TauCeti.PDE.japaneseBracket_pos p
    have hP_pos := TauCeti.PDE.japaneseBracket_pos (charP c E 0 t x p)
    rw [← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (pow_pos hP_pos 8) (pow_pos hp_pos 8), one_mul]
    calc (TauCeti.PDE.japaneseBracket p) ^ 8
        ≤ (C * TauCeti.PDE.japaneseBracket (charP c E 0 t x p)) ^ 8 :=
          pow_le_pow_left₀ hp_pos.le hjb_p 8
      _ = C ^ 8 * TauCeti.PDE.japaneseBracket (charP c E 0 t x p) ^ 8 := mul_pow _ _ _
  have _ := hf₀.nonneg
  calc |f₀ (charX c E 0 t x p) (charP c E 0 t x p)|
      ≤ η * TauCeti.PDE.japaneseBracket (charX c E 0 t x p) ^ (-s) *
          TauCeti.PDE.japaneseBracket (charP c E 0 t x p) ^ (-8 : ℝ) := hf₀.abs_le _ _
    _ ≤ η * 1 * (C ^ (8 : ℝ) * TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ)) := by
        gcongr; exact Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg _) _
    _ = η * C ^ (8 : ℝ) * TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ) := by ring

end VlasovEquivalence

/-! ### 6. Perturbed Momentum Estimates (`(2.14)`--`(2.17)`) and Peetre Bounds -/

section PerturbedMomentum

variable {α η₀ : ℝ} {E : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- Perturbed momentum estimate: under `IsDecayingForceField α η₀ E` with `1 < α`,
`‖charP c E s t x p - p‖ ≤ η₀ / α` for all `s, t ≥ 0`. -/
theorem norm_charP_sub_le (hα : 1 < α) (hE : IsDecayingForceField α η₀ E)
    (c : WithTop ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x p : EuclideanSpace ℝ (Fin 3)) :
    ‖charP c E s t x p - p‖ ≤ η₀ / α := by
  have hE_cb := hE.isCompactBoundedForceField
  rw [charP_eq_integral hE_cb c hs ht x p, sub_sub_cancel_left, norm_neg]
  have hα0 : 0 < α := by linarith
  have hpow_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ∫ τ in a..b, (1 + τ) ^ (-(α + 1)) ≤ 1 / α := fun a b ha hab ↦ by
    have hcont : ContinuousOn (fun τ : ℝ ↦ (1 + τ) ^ (-(α + 1))) (Set.Icc a b) :=
      (continuousOn_const.add continuousOn_id).rpow_const fun τ hτ ↦
        Or.inl (by dsimp; linarith [hτ.1])
    have hderiv : ∀ τ ∈ Set.Icc a b,
        HasDerivAt (fun r : ℝ ↦ -((1 + r) ^ (-α) / α)) ((1 + τ) ^ (-(α + 1))) τ := fun τ hτ ↦ by
      have h1τ : 0 < 1 + τ := by linarith [hτ.1]
      have hd := (Real.hasDerivAt_rpow_const (p := -α) (Or.inl h1τ.ne')).comp τ
        ((hasDerivAt_id τ).const_add 1)
      refine ((hd.div_const α).neg).congr_deriv ?_
      simp only [mul_one, show -α - 1 = -(α + 1) by ring]
      field_simp [hα0.ne']
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ hderiv τ (uIcc_of_le hab ▸ hτ)) (hcont.intervalIntegrable_of_Icc hab)
    rw [heval]
    have h1a : 1 ≤ 1 + a := by linarith
    have h1b : 0 ≤ (1 + b) ^ (-α) / α :=
      div_nonneg (Real.rpow_nonneg (by linarith) _) hα0.le
    have hle1 : (1 + a) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1a (by linarith)
    linarith [div_le_div_of_nonneg_right hle1 hα0.le]
  have hbound : ∀ lo hi : ℝ, 0 ≤ lo → lo ≤ hi →
      ‖∫ τ in lo..hi, E τ (charX c E τ t x p)‖ ≤ η₀ / α := fun lo hi hlo hle ↦ by
    have hint_E : IntervalIntegrable (fun τ ↦ E τ (charX c E τ t x p)) volume lo hi :=
      (hE.continuous.comp (continuous_id.prodMk (continuous_iff_continuousAt.mpr fun τ ↦
        (hasDerivAt_charX hE_cb c τ t x p).continuousAt))).intervalIntegrable lo hi
    have hint_rhs : IntervalIntegrable (fun τ : ℝ ↦ η₀ * (1 + τ) ^ (-(α + 1))) volume lo hi :=
      ((continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const fun τ hτ ↦
        Or.inl (by dsimp; linarith [hτ.1]))).intervalIntegrable_of_Icc hle)
    calc ‖∫ τ in lo..hi, E τ (charX c E τ t x p)‖
        ≤ ∫ τ in lo..hi, η₀ * (1 + τ) ^ (-(α + 1)) :=
          intervalIntegral.norm_integral_le_of_norm_le hle (Eventually.of_forall fun τ hτ ↦
            hE.norm_le (hlo.trans hτ.1.le) _) hint_rhs
      _ = η₀ * ∫ τ in lo..hi, (1 + τ) ^ (-(α + 1)) := intervalIntegral.integral_const_mul _ _
      _ ≤ η₀ * (1 / α) := mul_le_mul_of_nonneg_left (hpow_int lo hi hlo hle) hE.nonneg
      _ = η₀ / α := by ring
  rcases le_total s t with hst | hts
  · exact hbound s t hs hst
  · rw [intervalIntegral.integral_symm, norm_neg]
    exact hbound t s ht hts

/-- Lorentz factor perturbation estimate:
`|\gamma_c(\mathcal{P}_c(s, t, x, p)) - \gamma_c(p)| \le c^{-1} (\eta_0 / \alpha)`. -/
theorem abs_lorentzFactor_charP_sub_le (hα : 1 < α) (hE : IsDecayingForceField α η₀ E)
    (c : WithTop ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x p : EuclideanSpace ℝ (Fin 3)) :
    |KineticTransport.lorentzFactor c (charP c E s t x p) -
        KineticTransport.lorentzFactor c p| ≤
      Real.sqrt (KineticTransport.invSpeedSq c) * (η₀ / α) :=
  (KineticTransport.abs_lorentzFactor_sub_le c (charP c E s t x p) p).trans
    (mul_le_mul_of_nonneg_left (norm_charP_sub_le hα hE c hs ht x p) (Real.sqrt_nonneg _))

/-- Jacobian difference estimate: for $1 \le c$ and $\eta_0 \le \alpha$,
$\|\mathbb{A}_c(\mathcal{P}_c(s, t, x, p)) - \mathbb{A}_c(p)\| \le
24 c^{-1} \gamma_c(p)^{-2} (\eta_0 / \alpha)$. -/
theorem norm_relativisticJacobian_charP_sub_le {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    (hα : 1 < α) (hη : η₀ ≤ α) (hE : IsDecayingForceField α η₀ E)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x p : EuclideanSpace ℝ (Fin 3)) :
    ‖KineticTransport.relativisticJacobian c (charP c E s t x p) -
        KineticTransport.relativisticJacobian c p‖ ≤
      24 * Real.sqrt (KineticTransport.invSpeedSq c) *
        (KineticTransport.lorentzFactor c p)⁻¹ ^ 2 * (η₀ / α) := by
  have h1 : ‖charP c E s t x p - p‖ ≤ 1 :=
    (norm_charP_sub_le hα hE c hs ht x p).trans ((div_le_one (by linarith)).mpr hη)
  refine (KineticTransport.norm_relativisticJacobian_sub_le hc h1).trans ?_
  gcongr; exact norm_charP_sub_le hα hE c hs ht x p

/-- Uniform Jacobian upper bound: for $1 \le c$ and $\eta_0 \le \alpha$,
$\|\mathbb{A}_c(\mathcal{P}_c(s, t, x, p))\| \le 4 \gamma_c(p)^{-1}$ for all $s, t \ge 0$. -/
theorem norm_relativisticJacobian_charP_le {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    (hα : 1 < α) (hη : η₀ ≤ α) (hE : IsDecayingForceField α η₀ E)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x p : EuclideanSpace ℝ (Fin 3)) :
    ‖KineticTransport.relativisticJacobian c (charP c E s t x p)‖ ≤
      4 * (KineticTransport.lorentzFactor c p)⁻¹ := by
  set P := charP c E s t x p
  have hdiff : KineticTransport.lorentzFactor c p - KineticTransport.lorentzFactor c P ≤ 1 := by
    calc KineticTransport.lorentzFactor c p - KineticTransport.lorentzFactor c P
        ≤ |KineticTransport.lorentzFactor c P - KineticTransport.lorentzFactor c p| := by
          rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ Real.sqrt (KineticTransport.invSpeedSq c) * (η₀ / α) :=
          abs_lorentzFactor_charP_sub_le hα hE c hs ht x p
      _ ≤ 1 * 1 := mul_le_mul (Real.sqrt_le_one.mpr (KineticTransport.invSpeedSq_le_one hc))
          ((div_le_one (by linarith)).mpr hη) (div_nonneg hE.nonneg (by linarith)) zero_le_one
      _ = 1 := one_mul 1
  have hγP := KineticTransport.lorentzFactor_pos c P
  have hγp := KineticTransport.lorentzFactor_pos c p
  have hinv_le : (KineticTransport.lorentzFactor c P)⁻¹ ≤
      2 * (KineticTransport.lorentzFactor c p)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hγP hγp]
    linarith [KineticTransport.one_le_lorentzFactor c P]
  calc ‖KineticTransport.relativisticJacobian c P‖
      ≤ 2 * (KineticTransport.lorentzFactor c P)⁻¹ :=
        KineticTransport.norm_relativisticJacobian_le c P
    _ ≤ 2 * (2 * (KineticTransport.lorentzFactor c p)⁻¹) := by gcongr
    _ = 4 * (KineticTransport.lorentzFactor c p)⁻¹ := by ring

private lemma japaneseBracket_le_one_add_norm_sub_mul (q p : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.japaneseBracket q ≤ (1 + ‖q - p‖) * TauCeti.PDE.japaneseBracket p := by
  have hq_nn := TauCeti.PDE.japaneseBracket_nonneg q
  have hp_nn := TauCeti.PDE.japaneseBracket_nonneg p
  rw [TauCeti.PDE.japaneseBracket_apply, Real.sqrt_le_left (by positivity)]
  have hnorm : ‖q‖ ≤ ‖p‖ + ‖q - p‖ := by
    simpa only [add_sub_cancel] using norm_add_le p (q - p)
  have hsq : ‖q‖ ^ 2 ≤ (‖p‖ + ‖q - p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow, TauCeti.PDE.japaneseBracket_sq]
  have hp0 := norm_nonneg p; have hd0 := norm_nonneg (q - p)
  nlinarith [sq_nonneg (‖p‖ - 1), sq_nonneg ‖q - p‖, sq_nonneg (‖q - p‖ * ‖p‖)]

/-- Peetre's inequality along momentum characteristics:
$\langle \mathcal{P}_c(s, t, x, p) \rangle \le (1 + \eta_0 / \alpha) \langle p \rangle$. -/
theorem japaneseBracket_charP_le (hα : 1 < α) (hE : IsDecayingForceField α η₀ E)
    (c : WithTop ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x p : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.japaneseBracket (charP c E s t x p) ≤
      (1 + η₀ / α) * TauCeti.PDE.japaneseBracket p := by
  refine (japaneseBracket_le_one_add_norm_sub_mul (charP c E s t x p) p).trans ?_
  have hnorm := norm_charP_sub_le hα hE c hs ht x p
  have hp_nn := TauCeti.PDE.japaneseBracket_nonneg p
  gcongr

/-- Reverse Peetre's inequality along momentum characteristics:
$\langle p \rangle \le (1 + \eta_0 / \alpha) \langle \mathcal{P}_c(s, t, x, p) \rangle$. -/
theorem japaneseBracket_le_japaneseBracket_charP (hα : 1 < α) (hE : IsDecayingForceField α η₀ E)
    (c : WithTop ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x p : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.japaneseBracket p ≤
      (1 + η₀ / α) * TauCeti.PDE.japaneseBracket (charP c E s t x p) := by
  refine (japaneseBracket_le_one_add_norm_sub_mul p (charP c E s t x p)).trans ?_
  have hnorm : ‖p - charP c E s t x p‖ ≤ η₀ / α := by
    rw [norm_sub_rev]; exact norm_charP_sub_le hα hE c hs ht x p
  have hP_nn := TauCeti.PDE.japaneseBracket_nonneg (charP c E s t x p)
  gcongr

/-- Reciprocal Peetre bound along momentum characteristics:
$\langle \mathcal{P}_c(s, t, x, p) \rangle^{-1} \le
(1 + \eta_0 / \alpha) \langle p \rangle^{-1}$. -/
theorem inv_japaneseBracket_charP_le (hα : 1 < α) (hE : IsDecayingForceField α η₀ E)
    (c : WithTop ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x p : EuclideanSpace ℝ (Fin 3)) :
    (TauCeti.PDE.japaneseBracket (charP c E s t x p))⁻¹ ≤
      (1 + η₀ / α) * (TauCeti.PDE.japaneseBracket p)⁻¹ := by
  have hp_pos := TauCeti.PDE.japaneseBracket_pos p
  have hP_pos := TauCeti.PDE.japaneseBracket_pos (charP c E s t x p)
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hP_pos hp_pos, one_mul]
  exact japaneseBracket_le_japaneseBracket_charP hα hE c hs ht x p

end PerturbedMomentum

/-- Time-translation invariance of `charFlow` for autonomous (time-independent) $C^1_b$ force
fields: when $E(s, x) = E(\tau, x)$ for all $s, \tau, x$, $\Xi_c(r + t, t, z) = \Xi_c(r, 0, z)$. -/
theorem charFlow_autonomous_shift {E : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsCompactBoundedForceField E) (haut : ∀ s τ : ℝ, ∀ x, E s x = E τ x)
    (c : WithTop ℝ) (t r : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    charFlow c E (r + t) t z.1 z.2 = charFlow c E r 0 z.1 z.2 := by
  have hE0 : ∀ s : ℝ, E s = E 0 := fun s ↦ funext fun x ↦ haut s 0 x
  obtain ⟨_, L, hML⟩ := hE.exists_bounds zero_le_one
  have hE_lip : ∀ s : ℝ, LipschitzWith (max 2 L).toNNReal (E s) := fun s ↦
    lipschitzWith_of_nnNorm_fderiv_le
      (fun x ↦ by rw [hE0 s]; exact (hE.contDiff le_rfl).differentiable one_ne_zero x) fun x ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity), hE0 s]
        exact (hML 0 ⟨le_rfl, zero_le_one⟩ x).2.trans (le_max_right 2 L)
  have hvf_lip : ∀ s w₁ w₂, ‖charVecField c E s w₁ - charVecField c E s w₂‖ ≤
      (max 2 L) * ‖w₁ - w₂‖ := fun s w₁ w₂ ↦ by
    have hmax : max (1 : ℝ) ((max 2 L).toNNReal : ℝ) = max 2 L := by
      rw [Real.coe_toNNReal _ (by positivity),
        max_eq_right (by linarith [le_max_left (2 : ℝ) L] : (1 : ℝ) ≤ max 2 L)]
    simpa [dist_eq_norm, hmax] using
      (lipschitzWith_charVecField c (hE := fun _ _ ↦ hE_lip _) s).dist_le_mul w₁ w₂
  rw [charFlow_apply]
  exact ODE.eq_nonautFlowGlobal_of_hasDerivAt (γ := fun s ↦ charFlow c E (s + t) t z.1 z.2)
    (continuous_uncurry_charVecField c hE.continuousOn) hvf_lip
    (by simp only [zero_add, charFlow_init]) (fun s ↦ ((hasDerivAt_charFlow hE c (s + t) t
      z.1 z.2).scomp s ((hasDerivAt_id s).add_const t)).congr_deriv (by
        rw [one_smul]; ext <;> simp [charVecField_apply, hE0])) r

/-- Shifting wave-operator integrability forward along an autonomous characteristic trajectory. -/
theorem integrableOn_autonomous_waveOp_shift
    {E : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsCompactBoundedForceField E) (haut : ∀ s τ : ℝ, ∀ x, E s x = E τ x)
    (c : WithTop ℝ) {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (hint1 : IntegrableOn (fun τ : ℝ ↦ τ • KineticTransport.relativisticJacobian c
      (charP c E τ 0 z.1 z.2) (E τ (charX c E τ 0 z.1 z.2))) (Set.Ioi 0) volume)
    (hint2 : IntegrableOn (fun τ : ℝ ↦ E τ (charX c E τ 0 z.1 z.2)) (Set.Ioi 0) volume) :
    let z' := charFlow c E t 0 z.1 z.2
    IntegrableOn (fun τ : ℝ ↦ τ • KineticTransport.relativisticJacobian c
      (charP c E τ 0 z'.1 z'.2) (E τ (charX c E τ 0 z'.1 z'.2))) (Set.Ioi 0) volume ∧
    IntegrableOn (fun τ : ℝ ↦ E τ (charX c E τ 0 z'.1 z'.2)) (Set.Ioi 0) volume := by
  intro z'
  have hshift : ∀ r, charFlow c E r 0 z'.1 z'.2 = charFlow c E (r + t) 0 z.1 z.2 := fun r ↦ by
    rw [← charFlow_autonomous_shift hE haut c t r z']; exact charFlow_comp hE c (r + t) t 0 z.1 z.2
  have hmp : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F),
      IntegrableOn g (Set.Ioi 0) volume → IntegrableOn (fun r ↦ g (r + t)) (Set.Ioi 0) volume :=
    fun g hg ↦ by
      rw [show Set.Ioi (0 : ℝ) = (fun r : ℝ ↦ r + t) ⁻¹' Set.Ioi t by ext r; simp]
      simpa only [Function.comp_def] using
        ((measurePreserving_add_right volume t).integrableOn_comp_preimage
          (measurableEmbedding_addRight t)).mpr (hg.mono_set (Set.Ioi_subset_Ioi ht))
  have hint2' : IntegrableOn (fun r ↦ E r (charX c E r 0 z'.1 z'.2)) (Set.Ioi 0) volume := by
    refine (hmp _ hint2).congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    dsimp only [charX_apply]; rw [haut (r + t) r, congrArg Prod.fst (hshift r)]
  have ht_int : IntegrableOn (fun r ↦ t • KineticTransport.relativisticJacobian c
      (charP c E r 0 z'.1 z'.2) (E r (charX c E r 0 z'.1 z'.2))) (Set.Ioi 0) volume := by
    have hX' : Continuous (fun r ↦ charX c E r 0 z'.1 z'.2) := continuous_iff_continuousAt.mpr
      fun r ↦ (hasDerivAt_charX hE c r 0 z'.1 z'.2).continuousAt
    have hP' : Continuous (fun r ↦ charP c E r 0 z'.1 z'.2) := continuous_iff_continuousAt.mpr
      fun r ↦ (hasDerivAt_charP hE c r 0 z'.1 z'.2).continuousAt
    have hcont : Continuous (fun r : ℝ ↦ t • KineticTransport.relativisticJacobian c
        (charP c E r 0 z'.1 z'.2) (E (max r 0) (charX c E r 0 z'.1 z'.2))) :=
      (continuous_const : Continuous (fun _ : ℝ ↦ t)).smul
        (((KineticTransport.contDiff_relativisticJacobian c).continuous.comp hP').clm_apply
          (hE.continuous_clamp.comp (continuous_id.prodMk hX')))
    refine (hint2'.norm.const_mul (2 * |t|)).mono'
      (hcont.aestronglyMeasurable.restrict.congr ((ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun r hr ↦ by dsimp only; rw [max_eq_left (Set.mem_Ioi.mp hr).le])))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r _ ↦ ?_))
    have hJ : ‖KineticTransport.relativisticJacobian c (charP c E r 0 z'.1 z'.2)‖ ≤ 2 :=
      (KineticTransport.norm_relativisticJacobian_le c _).trans (mul_le_of_le_one_right
        zero_le_two (inv_le_one_of_one_le₀ (KineticTransport.one_le_lorentzFactor c _)))
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))) (abs_nonneg t)).trans_eq (by ring)
  refine ⟨(hmp _ hint1).sub ht_int |>.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi, hint2'⟩
  dsimp only [Pi.sub_apply, charX_apply, charP_apply]
  rw [← hshift r, haut (r + t) r, ← sub_smul, add_sub_cancel_right]
end Papers.arxiv_2509_08072
