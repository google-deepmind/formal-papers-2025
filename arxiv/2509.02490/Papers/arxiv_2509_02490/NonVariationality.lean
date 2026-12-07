module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian L. von Blanckenburg, Domenico
   Giulini, Philip K. Schwartz, "The trace-free Einstein tensor is not variational for the
   metric as field variable", arXiv:2509.02490 (v2), https://arxiv.org/abs/2509.02490v2, DOI:
   https://doi.org/10.1088/1361-6382/ae4709. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2509_02490.CoordinateJets
public import Papers.arxiv_2509_02490.IntrinsicTensors
public import Papers.arxiv_2509_02490.JetCalculus
public import Papers.arxiv_2509_02490.ManifoldJetBridge
public import Papers.arxiv_2509_02490.ScalingWitness
public import Papers.arxiv_2509_02490.SymmetricMatrix
public import Papers.arxiv_2509_02490.VariationalCompletion
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Non-Variationality of the Trace-Free Einstein Tensor

Completes the variational completion proof of Theorem 1 and the
contravariant metric-variable counterpart from von Blanckenburg, Giulini, and Schwartz
(`arXiv:2509.02490v2`), together with the manifold chart corollary and the counterexample to the
contravariant scaling factor printed at lines 385--386.

## Main declarations

* `densitisedTraceFreeEinsteinInvOp`, `contravariantDensitisedTraceFreeEinsteinOp`: smooth
  second-order `LocalDiffOp` operators for the covariant and contravariant densitised
  trace-free Einstein tensors in inverse-metric and metric field variables.
* `orientedIntegral_posInf_rpow_eq`, `orientedIntegral_zero_rpow_eq`: evaluation of the
  Vainberg--Tonti scaling integrals `∫_∞^1 |u|^{-n/2} du` and `∫_0^1 |u|^{n/2 - 2} du`.
* `vainbergTontiLagrangian_densitisedTraceFreeEinsteinInvOp_eq_zero`,
  `vainbergTontiLagrangian_contravariantDensitisedTraceFreeEinsteinOp_eq_zero`: exact vanishing
  of the extended Vainberg--Tonti Lagrangians from scaling and trace-freeness.
* `hasVainbergTontiData_densitisedTraceFreeEinsteinInvOp`,
  `hasVainbergTontiData_contravariantDensitisedTraceFreeEinsteinOp`: verification of all
  Vainberg--Tonti convergence and dominated differentiation hypotheses.
* `densitisedTraceFreeEinstein_not_variational_of_cone`,
  `densitisedTraceFreeEinstein_not_variational_of_nonempty`: main non-variationality theorem for
  `n ≥ 3` in the inverse-metric variable.
* `contravariantTraceFreeEinstein_not_variational_of_cone`,
  `contravariantTraceFreeEinstein_not_variational_of_nonempty`: non-variationality of the
  contravariant densitised trace-free Einstein tensor in the metric variable.
* `densitisedTraceFreeEinstein_not_variational_of_manifold_witness`,
  `contravariant_not_variational_of_manifold_witness`: chart corollaries from any smooth
  pseudo-Riemannian manifold `(M, g)` of dimension `n ≥ 3` with nonvanishing trace-free
  Einstein tensor.
* `contravariant_scaling_paper_formula_false`: Lean counterexample refuting the `|u|^{n/2}`
  scaling factor written at `arXiv:2509.02490v2`, lines 385--386.

## Source correspondence

* `arXiv:2509.02490v2`, `trace-free_Einstein_not_variational.tex`, lines 194--206 and 324--389:
  Theorem 1, proof via canonical variational completion, and contravariant
  metric-variable remark.

## Formalization Notes

* `contravariant_scaling_paper_formula_false`: refutes the `|u|^{n/2}` scaling factor written at
  `trace-free_Einstein_not_variational.tex` (`arXiv:2509.02490v2`), lines 385--386, on the 3D
  Lorentzian witness metric `lorentzianWitnessMetric 3 (by decide)` at `u = 2`, comparing against
  the exact `|u|^{n/2 - 2}` scaling law.
-/

public section

namespace Papers.arxiv_2509_02490

open Bundle Filter Manifold MeasureTheory Set TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Interval Manifold

noncomputable section

section DifferentialOperators

private def jetToTupleCLM (n : ℕ) :
    JetFiber (EuclideanSpace ℝ (Fin n)) (SymMatrix n) 2 →L[ℝ]
      SymMatrix n × (EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) ×
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) :=
  let p0 := jetZeroProj (EuclideanSpace ℝ (Fin n)) (SymMatrix n) 2
  let p1 := (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n))
    (SymMatrix n)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : Fin 3 ↦
      EuclideanSpace ℝ (Fin n) [×j.1]→L[ℝ] SymMatrix n) 1)
  let p2 := (TauCeti.continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin n))
    (SymMatrix n)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : Fin 3 ↦
      EuclideanSpace ℝ (Fin n) [×j.1]→L[ℝ] SymMatrix n) 2)
  p0.prod (p1.prod p2)

private lemma jetToTupleCLM_jetProlong {n : ℕ} (H : EuclideanSpace ℝ (Fin n) → SymMatrix n)
    (x : EuclideanSpace ℝ (Fin n)) :
    jetToTupleCLM n (jetProlong (EuclideanSpace ℝ (Fin n)) (SymMatrix n) 2 H x) =
      (H x, fderiv ℝ H x, fderiv ℝ (fderiv ℝ H) x) := by
  refine Prod.ext (jetZeroProj_jetProlong _ _ 2 H x) (Prod.ext ?_ ?_)
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [jetToTupleCLM, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, continuousMultilinearCurryFin1_apply, jetProlong_apply]
    change iteratedFDeriv ℝ 1 H x (Fin.snoc 0 v) = fderiv ℝ H x v
    rw [iteratedFDeriv_one_apply]
    simp
  · dsimp only [jetToTupleCLM, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe]
    rw [jetProlong_apply]
    change TauCeti.continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin n)) (SymMatrix n)
        (iteratedFDeriv ℝ 2 H x) = fderiv ℝ (fderiv ℝ H) x
    exact TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two H x

/-- The second-order local differential operator representing the densitised trace-free Einstein
tensor `\tilde{G}^{tf}[H]` as a function of the inverse metric field `H` on `Ω ×ˢ jetDomain W`. -/
def densitisedTraceFreeEinsteinInvOp {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {W : Set (SymMatrix n)} (hW : W ⊆ invertibleSymMatrixSet n) :
    LocalDiffOp (EuclideanSpace ℝ (Fin n)) (SymMatrix n) Ω W 2 where
  toFun p :=
    let q := jetToTupleCLM n p.2
    densitisedTraceFreeEinsteinInvJet q.1 q.2.1 q.2.2
  contDiffOn := by
    have hcd : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) ×
        JetFiber (EuclideanSpace ℝ (Fin n)) (SymMatrix n) 2 ↦ jetToTupleCLM n p.2) :=
      (jetToTupleCLM n).contDiff.comp contDiff_snd
    refine (contDiffOn_densitisedTraceFreeEinsteinInvJet n).comp hcd.contDiffOn ?_
    rintro ⟨x, v⟩ ⟨_, hv⟩
    exact ⟨hW (by simpa [mem_jetDomain_iff, jetToTupleCLM] using hv), trivial, trivial⟩

/-- The second-order local differential operator representing the contravariant densitised
trace-free Einstein tensor `\tilde{G}^{tf,contra}[G]` as a function of the metric field `G`. -/
def contravariantDensitisedTraceFreeEinsteinOp {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {W : Set (SymMatrix n)} (hW : W ⊆ invertibleSymMatrixSet n) :
    LocalDiffOp (EuclideanSpace ℝ (Fin n)) (SymMatrix n) Ω W 2 where
  toFun p :=
    let q := jetToTupleCLM n p.2
    contravariantDensitisedTraceFreeEinsteinJet q.1 q.2.1 q.2.2
  contDiffOn := by
    have hcd : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) ×
        JetFiber (EuclideanSpace ℝ (Fin n)) (SymMatrix n) 2 ↦ jetToTupleCLM n p.2) :=
      (jetToTupleCLM n).contDiff.comp contDiff_snd
    refine (contDiffOn_contravariantDensitisedTraceFreeEinsteinJet n).comp hcd.contDiffOn ?_
    rintro ⟨x, v⟩ ⟨_, hv⟩
    exact ⟨hW (by simpa [mem_jetDomain_iff, jetToTupleCLM] using hv), trivial, trivial⟩

theorem densitisedTraceFreeEinsteinInvOp_eval_eq {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) {W : Set (SymMatrix n)}
    (hW : W ⊆ invertibleSymMatrixSet n) (H : EuclideanSpace ℝ (Fin n) → SymMatrix n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (densitisedTraceFreeEinsteinInvOp Ω hW).eval H x =
      densitisedTraceFreeEinsteinInvJet (H x) (fderiv ℝ H x) (fderiv ℝ (fderiv ℝ H) x) := by
  simp [LocalDiffOp.eval_apply, densitisedTraceFreeEinsteinInvOp, jetToTupleCLM_jetProlong]

theorem contravariantDensitisedTraceFreeEinsteinOp_eval_eq {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) {W : Set (SymMatrix n)}
    (hW : W ⊆ invertibleSymMatrixSet n) (G : EuclideanSpace ℝ (Fin n) → SymMatrix n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (contravariantDensitisedTraceFreeEinsteinOp Ω hW).eval G x =
      contravariantDensitisedTraceFreeEinsteinJet (G x) (fderiv ℝ G x)
        (fderiv ℝ (fderiv ℝ G) x) := by
  simp [LocalDiffOp.eval_apply, contravariantDensitisedTraceFreeEinsteinOp,
    jetToTupleCLM_jetProlong]

private lemma fderiv_const_smul_and_second {n : ℕ} (u : ℝ)
    {F : EuclideanSpace ℝ (Fin n) → SymMatrix n} {x : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 F x) :
    fderiv ℝ (fun z ↦ u • F z) x = u • fderiv ℝ F x ∧
      fderiv ℝ (fderiv ℝ (fun z ↦ u • F z)) x = u • fderiv ℝ (fderiv ℝ F) x := by
  have h1 (w : EuclideanSpace ℝ (Fin n)) (hw : DifferentiableAt ℝ F w) :
      fderiv ℝ (fun z ↦ u • F z) w = u • fderiv ℝ F w :=
    (hw.hasFDerivAt.const_smul u).fderiv
  refine ⟨h1 x (hF.differentiableAt (by norm_num)), ?_⟩
  have hev : fderiv ℝ (fun z ↦ u • F z) =ᶠ[𝓝 x] fun z ↦ u • fderiv ℝ F z := by
    filter_upwards [(hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by norm_num)] with w hw
    exact h1 w (hw.differentiableAt one_ne_zero)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt one_ne_zero
  rw [hev.fderiv_eq]
  exact (hd2.hasFDerivAt.const_smul u).fderiv

theorem densitisedTraceFreeEinsteinInvOp_eval_smul {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {W : Set (SymMatrix n)}
    (hW : W ⊆ invertibleSymMatrixSet n) {u : ℝ} (hu : u ≠ 0)
    {H : EuclideanSpace ℝ (Fin n) → SymMatrix n} {x : EuclideanSpace ℝ (Fin n)}
    (hH : ContDiffAt ℝ 2 H x) :
    (densitisedTraceFreeEinsteinInvOp Ω hW).eval (fun z ↦ u • H z) x =
      |u| ^ (-(n : ℝ) / 2) • (densitisedTraceFreeEinsteinInvOp Ω hW).eval H x := by
  obtain ⟨hfd1, hfd2⟩ := fderiv_const_smul_and_second u hH
  rw [densitisedTraceFreeEinsteinInvOp_eval_eq, densitisedTraceFreeEinsteinInvOp_eval_eq,
    hfd1, hfd2, densitisedTraceFreeEinsteinInvJet_smul hu]

theorem contravariantDensitisedTraceFreeEinsteinOp_eval_smul {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {W : Set (SymMatrix n)}
    (hW : W ⊆ invertibleSymMatrixSet n) {u : ℝ} (hu : u ≠ 0)
    {G : EuclideanSpace ℝ (Fin n) → SymMatrix n} {x : EuclideanSpace ℝ (Fin n)}
    (hG : ContDiffAt ℝ 2 G x) :
    (contravariantDensitisedTraceFreeEinsteinOp Ω hW).eval (fun z ↦ u • G z) x =
      |u| ^ ((n : ℝ) / 2 - 2) •
        (contravariantDensitisedTraceFreeEinsteinOp Ω hW).eval G x := by
  obtain ⟨hfd1, hfd2⟩ := fderiv_const_smul_and_second u hG
  rw [contravariantDensitisedTraceFreeEinsteinOp_eval_eq,
    contravariantDensitisedTraceFreeEinsteinOp_eval_eq,
    hfd1, hfd2, contravariantDensitisedTraceFreeEinsteinJet_smul hu]

private lemma linearize_smul_of_eval_smul {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {W : Set (SymMatrix n)} (hW : IsOpen W)
    (P : LocalDiffOp (EuclideanSpace ℝ (Fin n)) (SymMatrix n) Ω W 2) (α : ℝ)
    (heval_smul : ∀ {u : ℝ} (_ : u ≠ 0) {F : EuclideanSpace ℝ (Fin n) → SymMatrix n}
      {x : EuclideanSpace ℝ (Fin n)}, ContDiffAt ℝ 2 F x →
      P.eval (fun z ↦ u • F z) x = |u| ^ α • P.eval F x)
    {u : ℝ} (hu : u ≠ 0) {y η : EuclideanSpace ℝ (Fin n) → SymMatrix n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (hy : ContDiffAt ℝ 2 y x) (hη : ContDiffAt ℝ 2 η x)
    (hyW : y x ∈ W) (huyW : u • y x ∈ W) :
    P.linearize (fun z ↦ u • y z) (fun z ↦ u • η z) x = |u| ^ α • P.linearize y η x := by
  rw [P.linearize_eq_deriv_smul hΩ hW hx (hy.const_smul u) (hη.const_smul u) huyW]
  have hd : HasDerivAt (fun t : ℝ ↦ P.eval (fun z ↦ y z + t • η z) x) (P.linearize y η x) 0 := by
    simpa using P.hasDerivAt_eval_add_smul hΩ hW hx hy hη (ε₀ := 0) (by simpa using hyW)
  refine ((hd.const_smul (|u| ^ α)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).deriv
  have hcomb : (fun z ↦ u • y z + t • (u • η z)) = fun z ↦ u • (y z + t • η z) := by
    ext z; simp [smul_add, smul_smul, mul_comm]
  change P.eval (fun z ↦ u • y z + t • (u • η z)) x =
    |u| ^ α • P.eval (fun z ↦ y z + t • η z) x
  rw [hcomb, heval_smul hu (hy.add (hη.const_smul t))]

end DifferentialOperators

section ScalingIntegrals

/-- `∫_∞^1 |u|^{-n/2} du = -2 / (n - 2)` for `n ≥ 3`. -/
theorem orientedIntegral_posInf_rpow_eq {n : ℕ} (hn : 3 ≤ n) :
    ScalingRay.posInf.orientedIntegral (fun u : ℝ ↦ |u| ^ (-(n : ℝ) / 2)) =
      -2 / ((n : ℝ) - 2) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have ha : -(n : ℝ) / 2 < -1 := by linarith
  have hne : (n : ℝ) - 2 ≠ 0 := by linarith
  have hne2 : (2 - (n : ℝ)) ≠ 0 := by linarith
  have hIoi : ∫ u in Ici (1 : ℝ), |u| ^ (-(n : ℝ) / 2) = ∫ u in Ioi (1 : ℝ), u ^ (-(n : ℝ) / 2) :=
    (setIntegral_congr_set Ioi_ae_eq_Ici.symm).trans
      (setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [abs_of_pos (zero_lt_one.trans hu)])
  rw [ScalingRay.orientedIntegral_posInf, hIoi, integral_Ioi_rpow_of_lt ha zero_lt_one,
    Real.one_rpow, show -(n : ℝ) / 2 + 1 = (2 - (n : ℝ)) / 2 by ring]
  field_simp [hne, hne2]; ring

/-- `∫_0^1 |u|^{n/2 - 2} du = 2 / (n - 2)` for `n ≥ 3`. -/
theorem orientedIntegral_zero_rpow_eq {n : ℕ} (hn : 3 ≤ n) :
    ScalingRay.zero.orientedIntegral (fun u : ℝ ↦ |u| ^ ((n : ℝ) / 2 - 2)) =
      2 / ((n : ℝ) - 2) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have ha : -1 < (n : ℝ) / 2 - 2 := by linarith
  have hne : (n : ℝ) / 2 - 2 + 1 ≠ 0 := by linarith
  have hne2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hIoc : ∫ u in Ioc (0 : ℝ) 1, |u| ^ ((n : ℝ) / 2 - 2) =
      ∫ u in (0 : ℝ)..1, u ^ ((n : ℝ) / 2 - 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [abs_of_pos hu.1]
  rw [ScalingRay.orientedIntegral_zero, hIoc, integral_rpow (Or.inl ha), Real.one_rpow,
    Real.zero_rpow hne, show (n : ℝ) / 2 - 2 + 1 = ((n : ℝ) - 2) / 2 by ring]
  field_simp [hne2]; ring

private lemma integrableOn_posInf_abs_rpow {n : ℕ} (hn : 3 ≤ n) (C : ℝ) :
    IntegrableOn (fun u : ℝ ↦ C * |u| ^ (-(n : ℝ) / 2)) ScalingRay.posInf.interval := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  rw [ScalingRay.interval_posInf, integrableOn_Ici_iff_integrableOn_Ioi]
  have hint : IntegrableOn (fun u : ℝ ↦ C * u ^ (-(n : ℝ) / 2)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (a := -(n : ℝ) / 2) (by linarith) zero_lt_one).const_mul C
  exact hint.congr_fun (fun u hu ↦ by rw [abs_of_pos (zero_lt_one.trans hu)]) measurableSet_Ioi

private lemma integrableOn_zero_abs_rpow {n : ℕ} (hn : 3 ≤ n) (C : ℝ) :
    IntegrableOn (fun u : ℝ ↦ C * |u| ^ ((n : ℝ) / 2 - 2)) ScalingRay.zero.interval := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  rw [ScalingRay.interval_zero]
  have hint0 : IntegrableOn (fun u : ℝ ↦ u ^ ((n : ℝ) / 2 - 2)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (by linarith : -1 < (n : ℝ) / 2 - 2))
  exact IntegrableOn.congr_fun (hint0.const_mul C)
    (fun u hu ↦ by rw [abs_of_pos hu.1]) measurableSet_Ioc

end ScalingIntegrals

section VainbergTontiVerification

/-- Exact vanishing of the extended Vainberg--Tonti Lagrangian of
`densitisedTraceFreeEinsteinInvOp` (`arXiv:2509.02490v2`, lines 353--370). -/
theorem vainbergTontiLagrangian_densitisedTraceFreeEinsteinInvOp_eq_zero {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {W : Set (SymMatrix n)}
    (hW : W ⊆ invertibleSymMatrixSet n) {H : EuclideanSpace ℝ (Fin n) → SymMatrix n}
    {x : EuclideanSpace ℝ (Fin n)} (hH : ContDiffAt ℝ 2 H x)
    (hx_inv : H x ∈ invertibleSymMatrixSet n) :
    vainbergTontiLagrangian Ω W ScalingRay.posInf
        (densitisedTraceFreeEinsteinInvOp Ω hW) H x = 0 := by
  rw [vainbergTontiLagrangian_apply, ScalingRay.orientedIntegral_posInf]
  have hIci : ∫ u in Ici (1 : ℝ),
      (densitisedTraceFreeEinsteinInvOp Ω hW).eval (fun z ↦ u • H z) x =
      (∫ u in Ici (1 : ℝ), |u| ^ (-(n : ℝ) / 2)) •
        (densitisedTraceFreeEinsteinInvOp Ω hW).eval H x := by
    rw [← integral_smul_const]
    refine setIntegral_congr_fun measurableSet_Ici fun u hu ↦ ?_
    exact densitisedTraceFreeEinsteinInvOp_eval_smul hW (zero_lt_one.trans_le hu).ne' hH
  rw [hIci, inner_neg_right, real_inner_smul_right,
    densitisedTraceFreeEinsteinInvOp_eval_eq,
    inner_inv_densitisedTraceFreeEinsteinOfJet_eq_zero (by omega) hx_inv, mul_zero, neg_zero]

/-- Exact vanishing of the extended Vainberg--Tonti Lagrangian of
`contravariantDensitisedTraceFreeEinsteinOp` (`arXiv:2509.02490v2`, lines 385--389). -/
theorem vainbergTontiLagrangian_contravariantDensitisedTraceFreeEinsteinOp_eq_zero {n : ℕ}
    (hn : 3 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} {W : Set (SymMatrix n)}
    (hW : W ⊆ invertibleSymMatrixSet n) {G : EuclideanSpace ℝ (Fin n) → SymMatrix n}
    {x : EuclideanSpace ℝ (Fin n)} (hG : ContDiffAt ℝ 2 G x)
    (hx_inv : G x ∈ invertibleSymMatrixSet n) :
    vainbergTontiLagrangian Ω W ScalingRay.zero
        (contravariantDensitisedTraceFreeEinsteinOp Ω hW) G x = 0 := by
  rw [vainbergTontiLagrangian_apply, ScalingRay.orientedIntegral_zero]
  have hIoc : ∫ u in Ioc (0 : ℝ) 1,
      (contravariantDensitisedTraceFreeEinsteinOp Ω hW).eval (fun z ↦ u • G z) x =
      (∫ u in Ioc (0 : ℝ) 1, |u| ^ ((n : ℝ) / 2 - 2)) •
        (contravariantDensitisedTraceFreeEinsteinOp Ω hW).eval G x := by
    rw [← integral_smul_const]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    exact contravariantDensitisedTraceFreeEinsteinOp_eval_smul hW hu.1.ne' hG
  rw [hIoc, real_inner_smul_right, contravariantDensitisedTraceFreeEinsteinOp_eval_eq,
    inner_contravariantDensitisedTraceFreeEinsteinJet_eq_zero (by omega) hx_inv, mul_zero]

private lemma exists_dominated_bound_along_ray {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {W : Set (SymMatrix n)} (hW : IsOpen W)
    (a : ScalingRay) (hpos : ∀ u ∈ a.interval, 0 < u)
    (P : LocalDiffOp (EuclideanSpace ℝ (Fin n)) (SymMatrix n) Ω W 2)
    (α : ℝ)
    (heval_smul : ∀ {u : ℝ} (_ : u ≠ 0) {F : EuclideanSpace ℝ (Fin n) → SymMatrix n}
      {x : EuclideanSpace ℝ (Fin n)}, ContDiffAt ℝ 2 F x →
      P.eval (fun z ↦ u • F z) x = |u| ^ α • P.eval F x)
    (hcone : ∀ u ∈ a.interval, ∀ H ∈ W, u • H ∈ W)
    {y η : EuclideanSpace ℝ (Fin n) → SymMatrix n}
    (hy : IsSmoothFieldOn Ω W y) (hη : IsCompactSupportVariation Ω η)
    (hint_rpow : ∀ C : ℝ, IntegrableOn (fun u : ℝ ↦ C * |u| ^ α) a.interval) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ g₁ g₂ : ℝ → ℝ,
      IntegrableOn g₁ a.interval ∧ IntegrableOn g₂ a.interval ∧
      ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ∀ x ∈ tsupport η, ∀ u ∈ a.interval,
        u • (y x + ε • η x) ∈ W ∧
        ‖P.eval (fun z ↦ u • (y z + ε • η z)) x‖ ≤ g₁ u ∧
        ‖P.linearize (fun z ↦ u • (y z + ε • η z)) (fun z ↦ u • η z) x‖ ≤ g₂ u := by
  obtain ⟨ε₁, hε₁, hε₁_sm⟩ := hy.add_variation hΩ hW hη
  let ε₀ : ℝ := ε₁ / 2
  have hε₀ : 0 < ε₀ := half_pos hε₁
  have hball_sub : Metric.closedBall (0 : ℝ) ε₀ ⊆ Metric.ball (0 : ℝ) ε₁ := by
    intro ε hε
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    dsimp [ε₀] at hε
    linarith
  by_cases hη_ne : (tsupport η).Nonempty
  · let K : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Metric.closedBall (0 : ℝ) ε₀ ×ˢ tsupport η
    have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℝ) ε₀).prod hη.hasCompactSupport
    have hK_ne : K.Nonempty := ⟨(0, hη_ne.some), Metric.mem_closedBall_self hε₀.le,
      hη_ne.some_mem⟩
    have hK_W : ∀ p ∈ K, y p.2 + p.1 • η p.2 ∈ W := fun p hp ↦
      (hε₁_sm p.1 (hball_sub hp.1)).mem (hη.tsupport_subset hp.2)
    have hjp_y : ContDiffOn ℝ ∞ (jetProlong (EuclideanSpace ℝ (Fin n)) (SymMatrix n) 2 y) Ω :=
      contDiffOn_jetProlong_infty hΩ hy.contDiffOn
    have hjp_η : ContDiffOn ℝ ∞ (jetProlong (EuclideanSpace ℝ (Fin n)) (SymMatrix n) 2 η) univ :=
      contDiffOn_jetProlong_infty isOpen_univ hη.contDiff.contDiffOn
    have hjp_yK : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          jetProlong (EuclideanSpace ℝ (Fin n)) (SymMatrix n) 2 y p.2) K :=
      hjp_y.continuousOn.comp continuousOn_snd fun _ hp ↦ hη.tsupport_subset hp.2
    have hjp_ηK : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          jetProlong (EuclideanSpace ℝ (Fin n)) (SymMatrix n) 2 η p.2) K :=
      hjp_η.continuousOn.comp continuousOn_snd fun _ _ ↦ trivial
    have hjp_sum : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        jetProlong (EuclideanSpace ℝ (Fin n)) (SymMatrix n) 2 (fun z ↦ y z + p.1 • η z) p.2)
        K := by
      refine (hjp_yK.add (continuousOn_fst.smul hjp_ηK)).congr fun p hp ↦ ?_
      have hyx : ContDiffAt ℝ 2 y p.2 :=
        (hy.contDiffOn.contDiffAt (hΩ.mem_nhds (hη.tsupport_subset hp.2))).of_le (by simp)
      have hηx : ContDiffAt ℝ 2 η p.2 := hη.contDiff.contDiffAt.of_le (by simp)
      change jetProlong (EuclideanSpace ℝ (Fin n)) (SymMatrix n) 2
          (fun z ↦ y z + p.1 • η z) p.2 =
        jetProlong (EuclideanSpace ℝ (Fin n)) (SymMatrix n) 2 y p.2 +
          p.1 • jetProlong (EuclideanSpace ℝ (Fin n)) (SymMatrix n) 2 η p.2
      rw [jetProlong_add hyx (hηx.const_smul p.1), jetProlong_const_smul_fun p.1 hηx]
    let f₁ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
      fun p ↦ ‖P.eval (fun z ↦ y z + p.1 • η z) p.2‖
    let f₂ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
      fun p ↦ ‖P.linearize (fun z ↦ y z + p.1 • η z) η p.2‖
    have hcont_eval : ContinuousOn f₁ K := by
      refine ContinuousOn.norm ((P.contDiffOn.continuousOn.comp
        (continuousOn_snd.prodMk hjp_sum) fun p hp ↦
          ⟨hη.tsupport_subset hp.2, by simpa [mem_jetDomain_iff] using hK_W p hp⟩).congr
        fun p _ ↦ by simp [LocalDiffOp.eval_apply])
    have hcont_lin : ContinuousOn f₂ K :=
      ContinuousOn.norm (P.continuousOn_linearize_uncurry hΩ hW continuousOn_snd
        (fun _ hp ↦ hη.tsupport_subset hp.2) hjp_sum hjp_ηK hK_W)
    obtain ⟨p₁, _, hp₁max⟩ := hK_comp.exists_isMaxOn hK_ne hcont_eval
    obtain ⟨p₂, _, hp₂max⟩ := hK_comp.exists_isMaxOn hK_ne hcont_lin
    let C₁ : ℝ := f₁ p₁
    let C₂ : ℝ := f₂ p₂
    refine ⟨ε₀, hε₀, fun u ↦ C₁ * |u| ^ α, fun u ↦ C₂ * |u| ^ α, hint_rpow C₁, hint_rpow C₂,
      fun ε hε x hx u hu ↦ ?_⟩
    have hpK : (ε, x) ∈ K := ⟨Metric.ball_subset_closedBall hε, hx⟩
    have hu_pos : 0 < u := hpos u hu
    have hyε_sm := hε₁_sm ε (hball_sub hpK.1)
    have hyε_at : ContDiffAt ℝ 2 (fun z ↦ y z + ε • η z) x :=
      (hyε_sm.contDiffOn.contDiffAt (hΩ.mem_nhds (hη.tsupport_subset hx))).of_le (by simp)
    have hη_at : ContDiffAt ℝ 2 η x := hη.contDiff.contDiffAt.of_le (by simp)
    have huW : u • (y x + ε • η x) ∈ W := hcone u hu _ (hyε_sm.mem (hη.tsupport_subset hx))
    have hpow_nn : 0 ≤ |u| ^ α := Real.rpow_nonneg (abs_nonneg u) α
    have hnorm_pow : ‖|u| ^ α‖ = |u| ^ α := Real.norm_of_nonneg hpow_nn
    refine ⟨huW, ?_, ?_⟩
    · have hev := heval_smul hu_pos.ne' hyε_at
      have hns := norm_smul (|u| ^ α) (P.eval (fun z ↦ y z + ε • η z) x)
      have hmax₁ : ‖P.eval (fun z ↦ y z + ε • η z) x‖ ≤ C₁ := by
        change f₁ (ε, x) ≤ f₁ p₁
        exact hp₁max hpK
      rw [hev, hns, hnorm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right hmax₁ hpow_nn
    · have hlin := linearize_smul_of_eval_smul hΩ hW P α heval_smul hu_pos.ne'
        (hη.tsupport_subset hx) hyε_at hη_at (hyε_sm.mem (hη.tsupport_subset hx)) huW
      have hns := norm_smul (|u| ^ α) (P.linearize (fun z ↦ y z + ε • η z) η x)
      have hmax₂ : ‖P.linearize (fun z ↦ y z + ε • η z) η x‖ ≤ C₂ := by
        change f₂ (ε, x) ≤ f₂ p₂
        exact hp₂max hpK
      rw [hlin, hns, hnorm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right hmax₂ hpow_nn
  · have h_empty : tsupport η = ∅ := Set.not_nonempty_iff_eq_empty.mp hη_ne
    refine ⟨ε₀, hε₀, 0, 0, integrableOn_zero, integrableOn_zero, fun _ _ _ hx ↦ ?_⟩
    rw [h_empty] at hx; exact False.elim hx

/-- Verification of `HasVainbergTontiData` for `densitisedTraceFreeEinsteinInvOp` along
`ScalingRay.posInf` for any smooth inverse-metric field `H` taking values in a `u ≥ 1`-closed
open subset `W ⊆ invertibleSymMatrixSet n` with `n ≥ 3`. -/
theorem hasVainbergTontiData_densitisedTraceFreeEinsteinInvOp {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {W : Set (SymMatrix n)} (hW : IsOpen W) (hW_sub : W ⊆ invertibleSymMatrixSet n)
    (hcone : ∀ u ∈ ScalingRay.posInf.interval, ∀ H ∈ W, u • H ∈ W)
    {H : EuclideanSpace ℝ (Fin n) → SymMatrix n} (hH : IsSmoothFieldOn Ω W H) :
    HasVainbergTontiData Ω W ScalingRay.posInf (densitisedTraceFreeEinsteinInvOp Ω hW_sub) H := by
  refine HasVainbergTontiData.mk hH (fun u hu x hx ↦ hcone u hu _ (hH.mem hx))
    (fun x hx ↦ ?_) (fun η hη ↦ exists_dominated_bound_along_ray hΩ hW ScalingRay.posInf
      (fun _ hu ↦ ScalingRay.pos_of_mem_posInf hu)
      (densitisedTraceFreeEinsteinInvOp Ω hW_sub) (-(n : ℝ) / 2)
      (fun {_} hu {_ _} hF ↦ densitisedTraceFreeEinsteinInvOp_eval_smul hW_sub hu hF)
      hcone hH hη (integrableOn_posInf_abs_rpow hn))
  rw [ScalingRay.tendstoFilter_posInf]
  have hH_at : ContDiffAt ℝ 2 H x := (hH.contDiffOn.contDiffAt (hΩ.mem_nhds hx)).of_le (by simp)
  have hlim := tendsto_smul_densitisedTraceFreeEinsteinInvJet_atTop hn (H x)
    (fderiv ℝ H x) (fderiv ℝ (fderiv ℝ H) x)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  obtain ⟨hfd1, hfd2⟩ := fderiv_const_smul_and_second u hH_at
  rw [densitisedTraceFreeEinsteinInvOp_eval_eq, hfd1, hfd2]

/-- Verification of `HasVainbergTontiData` for `contravariantDensitisedTraceFreeEinsteinOp` along
`ScalingRay.zero` for any smooth metric field `G` taking values in a `(0, 1]`-closed open subset
`W ⊆ invertibleSymMatrixSet n` with `n ≥ 3`. -/
theorem hasVainbergTontiData_contravariantDensitisedTraceFreeEinsteinOp {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {W : Set (SymMatrix n)} (hW : IsOpen W) (hW_sub : W ⊆ invertibleSymMatrixSet n)
    (hcone : ∀ u ∈ ScalingRay.zero.interval, ∀ G ∈ W, u • G ∈ W)
    {G : EuclideanSpace ℝ (Fin n) → SymMatrix n} (hG : IsSmoothFieldOn Ω W G) :
    HasVainbergTontiData Ω W ScalingRay.zero
      (contravariantDensitisedTraceFreeEinsteinOp Ω hW_sub) G := by
  refine HasVainbergTontiData.mk hG (fun u hu x hx ↦ hcone u hu _ (hG.mem hx))
    (fun x hx ↦ ?_) (fun η hη ↦ exists_dominated_bound_along_ray hΩ hW ScalingRay.zero
      (fun _ hu ↦ ScalingRay.pos_of_mem_zero hu)
      (contravariantDensitisedTraceFreeEinsteinOp Ω hW_sub) ((n : ℝ) / 2 - 2)
      (fun {_} hu {_ _} hF ↦ contravariantDensitisedTraceFreeEinsteinOp_eval_smul hW_sub hu hF)
      hcone hG hη (integrableOn_zero_abs_rpow hn))
  rw [ScalingRay.tendstoFilter_zero]
  have hG_at : ContDiffAt ℝ 2 G x := (hG.contDiffOn.contDiffAt (hΩ.mem_nhds hx)).of_le (by simp)
  have hlim := tendsto_smul_contravariantDensitisedTraceFreeEinsteinJet_nhdsWithin_zero hn (G x)
    (fderiv ℝ G x) (fderiv ℝ (fderiv ℝ G) x)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  obtain ⟨hfd1, hfd2⟩ := fderiv_const_smul_and_second u hG_at
  rw [contravariantDensitisedTraceFreeEinsteinOp_eval_eq, hfd1, hfd2]

end VainbergTontiVerification

section MainNonVariationality

/-- General ray-localized and domain-wide non-variationality of `densitisedTraceFreeEinsteinInvOp`
on any open `Ω` and `u ≥ 1`-closed open domain `W ⊆ invertibleSymMatrixSet n` (`n ≥ 3`)
admitting a smooth nonvanishing witness `H₀`. -/
theorem densitisedTraceFreeEinstein_not_variational_of_cone {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {W : Set (SymMatrix n)} (hW : IsOpen W) (hW_sub : W ⊆ invertibleSymMatrixSet n)
    (hcone : ∀ u ∈ ScalingRay.posInf.interval, ∀ H ∈ W, u • H ∈ W)
    {H₀ : EuclideanSpace ℝ (Fin n) → SymMatrix n} (hH₀ : IsSmoothFieldOn Ω W H₀)
    (hne : ∃ x₀ ∈ Ω, (densitisedTraceFreeEinsteinInvOp Ω hW_sub).eval H₀ x₀ ≠ 0) :
    ¬ IsLocallyVariationalAlongRay Ω W ScalingRay.posInf
        (densitisedTraceFreeEinsteinInvOp Ω hW_sub) H₀ ∧
      ¬ IsLocallyVariationalOn Ω W (densitisedTraceFreeEinsteinInvOp Ω hW_sub) := by
  have hVT := hasVainbergTontiData_densitisedTraceFreeEinsteinInvOp hn hΩ hW hW_sub hcone hH₀
  have hzero : ∀ η : EuclideanSpace ℝ (Fin n) → SymMatrix n, IsCompactSupportVariation Ω η →
      ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ Ω, vainbergTontiLagrangian Ω W ScalingRay.posInf
        (densitisedTraceFreeEinsteinInvOp Ω hW_sub) (fun z ↦ H₀ z + ε • η z) x = 0 := by
    intro η hη
    obtain ⟨ε₀, hε₀, hball⟩ := hH₀.add_variation hΩ hW hη
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε₀] with ε hε x hx
    have hsm := hball ε hε
    exact vainbergTontiLagrangian_densitisedTraceFreeEinsteinInvOp_eq_zero hn hW_sub
      ((hsm.contDiffOn.contDiffAt (hΩ.mem_nhds hx)).of_le (by simp)) (hW_sub (hsm.mem hx))
  exact ⟨not_isLocallyVariationalAlongRay_of_vainbergTonti_zero hΩ hW ScalingRay.posInf
      (densitisedTraceFreeEinsteinInvOp Ω hW_sub) hVT hzero hne,
    not_isLocallyVariationalOn_of_vainbergTonti_zero hΩ hW ScalingRay.posInf
      (densitisedTraceFreeEinsteinInvOp Ω hW_sub) hVT hzero hne⟩

/-- General ray-localized and domain-wide non-variationality of
`contravariantDensitisedTraceFreeEinsteinOp` on any open `Ω` and `(0, 1]`-closed open domain
`W ⊆ invertibleSymMatrixSet n` (`n ≥ 3`) admitting a smooth nonvanishing witness `G₀`. -/
theorem contravariantTraceFreeEinstein_not_variational_of_cone {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {W : Set (SymMatrix n)} (hW : IsOpen W) (hW_sub : W ⊆ invertibleSymMatrixSet n)
    (hcone : ∀ u ∈ ScalingRay.zero.interval, ∀ G ∈ W, u • G ∈ W)
    {G₀ : EuclideanSpace ℝ (Fin n) → SymMatrix n} (hG₀ : IsSmoothFieldOn Ω W G₀)
    (hne : ∃ x₀ ∈ Ω, (contravariantDensitisedTraceFreeEinsteinOp Ω hW_sub).eval G₀ x₀ ≠ 0) :
    ¬ IsLocallyVariationalAlongRay Ω W ScalingRay.zero
        (contravariantDensitisedTraceFreeEinsteinOp Ω hW_sub) G₀ ∧
      ¬ IsLocallyVariationalOn Ω W (contravariantDensitisedTraceFreeEinsteinOp Ω hW_sub) := by
  have hVT :=
    hasVainbergTontiData_contravariantDensitisedTraceFreeEinsteinOp hn hΩ hW hW_sub hcone hG₀
  have hzero : ∀ η : EuclideanSpace ℝ (Fin n) → SymMatrix n, IsCompactSupportVariation Ω η →
      ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ Ω, vainbergTontiLagrangian Ω W ScalingRay.zero
        (contravariantDensitisedTraceFreeEinsteinOp Ω hW_sub) (fun z ↦ G₀ z + ε • η z) x = 0 := by
    intro η hη
    obtain ⟨ε₀, hε₀, hball⟩ := hG₀.add_variation hΩ hW hη
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε₀] with ε hε x hx
    have hsm := hball ε hε
    exact vainbergTontiLagrangian_contravariantDensitisedTraceFreeEinsteinOp_eq_zero hn hW_sub
      ((hsm.contDiffOn.contDiffAt (hΩ.mem_nhds hx)).of_le (by simp)) (hW_sub (hsm.mem hx))
  exact ⟨not_isLocallyVariationalAlongRay_of_vainbergTonti_zero hΩ hW ScalingRay.zero
      (contravariantDensitisedTraceFreeEinsteinOp Ω hW_sub) hVT hzero hne,
    not_isLocallyVariationalOn_of_vainbergTonti_zero hΩ hW ScalingRay.zero
      (contravariantDensitisedTraceFreeEinsteinOp Ω hW_sub) hVT hzero hne⟩

private lemma chartGfun_smooth_on_chart_target {n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x₀ : M)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_sub : Ω ⊆ (extChartAt I x₀).target) :
    let e₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let Gfun : EuclideanSpace ℝ (Fin n) → SymMatrix n := fun z ↦
      ofMatrix (symmetrizeMatrix (Matrix.of fun i j ↦ g.chartMetric x₀ z (e₀ i) (e₀ j)))
        (isSymm_symmetrizeMatrix _)
    IsSmoothFieldOn Ω (invertibleSymMatrixSet n) Gfun := by
  intro e₀ Gfun
  have hcm (i j : Fin n) := ((g.contDiffOn_chartMetric x₀).clm_apply
    (contDiffOn_const (c := e₀ i))).clm_apply (contDiffOn_const (c := e₀ j))
  refine isSmoothFieldOn_iff.mpr ⟨(contDiffOn_ofMatrix_entries (fun _ ↦ isSymm_symmetrizeMatrix _)
    fun i j ↦ by
      simp_rw [symmetrizeMatrix_apply, Matrix.of_apply]
      exact contDiffOn_const.mul ((hcm i j).add (hcm j i))).mono hΩ_sub, fun z hz ↦ ?_⟩
  rw [mem_invertibleSymMatrixSet_iff]
  have hsym : (Matrix.of fun i j ↦ g.chartMetric x₀ z (e₀ i) (e₀ j)).IsSymm := by
    ext i j; exact (g.isSymm_chartMetric (hΩ_sub hz)).eq (e₀ j) (e₀ i)
  have hGeq : toMatrix (Gfun z) = LinearMap.toMatrix₂ e₀ e₀ (g.chartMetric x₀ z).toBilinForm := by
    ext i j; dsimp only [Gfun]
    rw [toMatrix_ofMatrix, symmetrizeMatrix_eq_self hsym, Matrix.of_apply,
      LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply]
  rw [hGeq]
  exact (LinearMap.nondegenerate_iff_det_ne_zero e₀).1 (g.nondegenerate_chartMetric (hΩ_sub hz))

private lemma chart_invJet_ne_zero_of_tensor_ne_zero {n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x₀ y : M}
    (hy : y ∈ (extChartAt I x₀).source) (hint : extChartAt I x₀ y ∈ interior (range I))
    (htf : traceFreeEinsteinTensor g y ≠ 0) :
    let e₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let Gfun : EuclideanSpace ℝ (Fin n) → SymMatrix n := fun z ↦
      ofMatrix (symmetrizeMatrix (Matrix.of fun i j ↦ g.chartMetric x₀ z (e₀ i) (e₀ j)))
        (isSymm_symmetrizeMatrix _)
    let Hfun : EuclideanSpace ℝ (Fin n) → SymMatrix n := fun z ↦ invSymMatrix (Gfun z)
    let z := extChartAt I x₀ y
    densitisedTraceFreeEinsteinInvJet (Hfun z) (fderiv ℝ Hfun z)
      (fderiv ℝ (fderiv ℝ Hfun) z) ≠ 0 := by
  intro e₀ Gfun Hfun z hjet
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) x₀
  have hbase : y ∈ e.baseSet := by simpa [e] using hy
  let B := e.basisAt e₀ hbase
  have hbridge := densitisedTraceFreeEinstein_chart_eq_invJet g hy hint
  dsimp only at hbridge
  rw [hjet, smul_zero] at hbridge
  have hvol_pos : g.chartVolumeDensity x₀ y ≠ 0 := (g.chartVolumeDensity_pos x₀ hbase).ne'
  have hbasis (j k : Fin n) : traceFreeEinsteinTensor g y (B j) (B k) = 0 := by
    have hent : densitisedTraceFreeEinsteinTensor g x₀ y (B j) (B k) = 0 := by
      have h0 := congrArg (fun M : SymMatrix n ↦ toMatrix M j k) hbridge
      simp only [toMatrix_ofMatrix, Matrix.of_apply, toMatrix_zero, Matrix.zero_apply] at h0
      exact h0
    rw [densitisedTraceFreeEinsteinTensor_apply, mul_eq_zero] at hent
    exact hent.resolve_left hvol_pos
  refine htf ?_; ext u v
  rw [zero_apply, zero_apply, ← B.sum_repr u, ← B.sum_repr v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hbasis, mul_zero,
    Finset.sum_const_zero]

private lemma chart_contraJet_ne_zero_of_tensor_ne_zero {n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x₀ y : M}
    (hy : y ∈ (extChartAt I x₀).source) (hint : extChartAt I x₀ y ∈ interior (range I))
    (htf : contravariantTraceFreeEinsteinTensor g y ≠ 0) :
    let e₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let Gfun : EuclideanSpace ℝ (Fin n) → SymMatrix n := fun z ↦
      ofMatrix (symmetrizeMatrix (Matrix.of fun i j ↦ g.chartMetric x₀ z (e₀ i) (e₀ j)))
        (isSymm_symmetrizeMatrix _)
    let z := extChartAt I x₀ y
    contravariantDensitisedTraceFreeEinsteinJet (Gfun z) (fderiv ℝ Gfun z)
      (fderiv ℝ (fderiv ℝ Gfun) z) ≠ 0 := by
  intro e₀ Gfun z hjet
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) x₀
  have hbase : y ∈ e.baseSet := by simpa [e] using hy
  let B := e.basisAt e₀ hbase
  let Bstar : Fin n → StrongDual ℝ (TangentSpace I y) :=
    fun i ↦ (B.dualBasis i).toContinuousLinearMap
  have hbridge := contravariantDensitisedTraceFreeEinstein_chart_eq_jet g hy hint
  dsimp only at hbridge
  rw [hjet, smul_zero] at hbridge
  have hvol_pos : g.chartVolumeDensity x₀ y ≠ 0 := (g.chartVolumeDensity_pos x₀ hbase).ne'
  have hspan (α : StrongDual ℝ (TangentSpace I y)) :
      α = ∑ i, (B.dualBasis.repr α.toLinearMap i) • Bstar i := by
    ext w
    have hr := B.dualBasis.sum_repr α.toLinearMap
    simpa [Bstar] using congrArg (fun L : Module.Dual ℝ (TangentSpace I y) ↦ L w) hr.symm
  have hbasis (μ ν : Fin n) :
      contravariantTraceFreeEinsteinTensor g y (Bstar μ) (Bstar ν) = 0 := by
    have hent : contravariantDensitisedTraceFreeEinsteinTensor g x₀ y (Bstar μ) (Bstar ν) = 0 := by
      have h0 := congrArg (fun M : SymMatrix n ↦ toMatrix M μ ν) hbridge
      simp only [toMatrix_ofMatrix, Matrix.of_apply, toMatrix_zero, Matrix.zero_apply] at h0
      exact h0
    rw [contravariantDensitisedTraceFreeEinsteinTensor_apply, mul_eq_zero] at hent
    exact hent.resolve_left hvol_pos
  refine htf ?_; ext α β
  rw [zero_apply, zero_apply, hspan α, hspan β]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hbasis, mul_zero,
    Finset.sum_const_zero]

/-- **Manifold Chart Non-Variationality (Inverse-Metric Variable)**: given any smooth
pseudo-Riemannian manifold `(M, g)` of dimension `n ≥ 3` with `traceFreeEinsteinTensor g y ≠ 0` at
some chart interior point `y`, `densitisedTraceFreeEinsteinInvOp` is not locally variational on any
open subset `Ω ⊆ (extChartAt I x₀).target` containing `extChartAt I x₀ y` (nor along the scaling
ray `ScalingRay.posInf` from the chart inverse metric of `g`). -/
theorem densitisedTraceFreeEinstein_not_variational_of_manifold_witness {n : ℕ} (hn : 3 ≤ n)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x₀ y : M}
    (hy : y ∈ (extChartAt I x₀).source) (hint : extChartAt I x₀ y ∈ interior (range I))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hΩ_sub : Ω ⊆ (extChartAt I x₀).target) (hzΩ : extChartAt I x₀ y ∈ Ω)
    (htf : traceFreeEinsteinTensor g y ≠ 0) :
    let e₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let Gfun : EuclideanSpace ℝ (Fin n) → SymMatrix n := fun z ↦
      ofMatrix (symmetrizeMatrix (Matrix.of fun i j ↦ g.chartMetric x₀ z (e₀ i) (e₀ j)))
        (isSymm_symmetrizeMatrix _)
    let Hfun : EuclideanSpace ℝ (Fin n) → SymMatrix n := fun z ↦ invSymMatrix (Gfun z)
    ¬ IsLocallyVariationalAlongRay Ω (invertibleSymMatrixSet n) ScalingRay.posInf
        (densitisedTraceFreeEinsteinInvOp Ω (Subset.refl _)) Hfun ∧
      ¬ IsLocallyVariationalOn Ω (invertibleSymMatrixSet n)
        (densitisedTraceFreeEinsteinInvOp Ω (Subset.refl _)) := by
  intro e₀ Gfun Hfun
  have hG := chartGfun_smooth_on_chart_target g x₀ hΩ_sub
  have hH : IsSmoothFieldOn Ω (invertibleSymMatrixSet n) Hfun := isSmoothFieldOn_iff.mpr
    ⟨(contDiffOn_invSymMatrix n).comp hG.contDiffOn fun _ hz ↦ hG.mem hz,
      fun _ hz ↦ invSymMatrix_mem_invertibleSymMatrixSet (hG.mem hz)⟩
  have hne : (densitisedTraceFreeEinsteinInvOp Ω (Subset.refl _)).eval Hfun
      (extChartAt I x₀ y) ≠ 0 := by
    rw [densitisedTraceFreeEinsteinInvOp_eval_eq]
    exact chart_invJet_ne_zero_of_tensor_ne_zero g hy hint htf
  exact densitisedTraceFreeEinstein_not_variational_of_cone hn hΩ (isOpen_invertibleSymMatrixSet n)
    (Subset.refl _) (fun _ hu _ hmem ↦ smul_mem_invertibleSymMatrixSet
      (ScalingRay.pos_of_mem_posInf hu).ne' hmem)
    hH ⟨extChartAt I x₀ y, hzΩ, hne⟩

/-- **Manifold Chart Non-Variationality (Metric Variable)**: given any smooth pseudo-Riemannian
manifold `(M, g)` of dimension `n ≥ 3` with `contravariantTraceFreeEinsteinTensor g y ≠ 0` at some
chart interior point `y`, `contravariantDensitisedTraceFreeEinsteinOp` is not locally variational on
any open subset `Ω ⊆ (extChartAt I x₀).target` containing `extChartAt I x₀ y`. -/
theorem contravariant_not_variational_of_manifold_witness {n : ℕ} (hn : 3 ≤ n)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x₀ y : M}
    (hy : y ∈ (extChartAt I x₀).source) (hint : extChartAt I x₀ y ∈ interior (range I))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hΩ_sub : Ω ⊆ (extChartAt I x₀).target) (hzΩ : extChartAt I x₀ y ∈ Ω)
    (htf : contravariantTraceFreeEinsteinTensor g y ≠ 0) :
    let e₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let Gfun : EuclideanSpace ℝ (Fin n) → SymMatrix n := fun z ↦
      ofMatrix (symmetrizeMatrix (Matrix.of fun i j ↦ g.chartMetric x₀ z (e₀ i) (e₀ j)))
        (isSymm_symmetrizeMatrix _)
    ¬ IsLocallyVariationalAlongRay Ω (invertibleSymMatrixSet n) ScalingRay.zero
        (contravariantDensitisedTraceFreeEinsteinOp Ω (Subset.refl _)) Gfun ∧
      ¬ IsLocallyVariationalOn Ω (invertibleSymMatrixSet n)
        (contravariantDensitisedTraceFreeEinsteinOp Ω (Subset.refl _)) := by
  intro e₀ Gfun
  have hG := chartGfun_smooth_on_chart_target g x₀ hΩ_sub
  have hne : (contravariantDensitisedTraceFreeEinsteinOp Ω (Subset.refl _)).eval Gfun
      (extChartAt I x₀ y) ≠ 0 := by
    rw [contravariantDensitisedTraceFreeEinsteinOp_eval_eq]
    exact chart_contraJet_ne_zero_of_tensor_ne_zero g hy hint htf
  exact contravariantTraceFreeEinstein_not_variational_of_cone hn hΩ
    (isOpen_invertibleSymMatrixSet n) (Subset.refl _)
    (fun _ hu _ hmem ↦ smul_mem_invertibleSymMatrixSet
      (ScalingRay.pos_of_mem_zero hu).ne' hmem)
    hG ⟨extChartAt I x₀ y, hzΩ, hne⟩

/-- **Main Theorem (`\label{thm:non-var}`, `arXiv:2509.02490v2`, lines 194--206 and 324--376)**:
For `n ≥ 3` and any nonempty open coordinate domain `Ω ⊆ EuclideanSpace ℝ (Fin n)`, the
densitised trace-free Einstein tensor `\tilde{G}^{tf}_{μν}` cannot arise as the variational
derivative of any local Lagrangian with respect to the inverse metric. -/
theorem densitisedTraceFreeEinstein_not_variational_of_nonempty {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    ¬ IsLocallyVariationalOn Ω (invertibleSymMatrixSet n)
      (densitisedTraceFreeEinsteinInvOp Ω (Subset.refl _)) := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  let g := lorentzianWitnessMetricAt n hn x₀
  let e2 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x₀ :=
    EuclideanSpace.basisFun (Fin n) ℝ ⟨2, by omega⟩
  have hwit := densitisedTraceFreeEinsteinTensor_lorentzianWitnessMetricAt_ne_zero n hn x₀
  have htf_ne : traceFreeEinsteinTensor g x₀ ≠ 0 := by
    intro h0
    have hval : traceFreeEinsteinTensor g x₀ e2 e2 = -(2 : ℝ) / n := hwit.1
    rw [h0] at hval
    change (0 : ℝ) = -(2 : ℝ) / n at hval
    exact div_ne_zero (by norm_num) (by positivity) hval.symm
  exact (densitisedTraceFreeEinstein_not_variational_of_manifold_witness hn g
    (mem_extChartAt_source x₀) (by simp) hΩ (by simp) (by simpa using hx₀) htf_ne).2

/-- **Contravariant Metric-Variable Non-Variationality (`arXiv:2509.02490v2`, lines 378--389)**:
For `n ≥ 3` and any nonempty open coordinate domain `Ω ⊆ EuclideanSpace ℝ (Fin n)`, the
contravariant densitised trace-free Einstein tensor `\tilde{G}^{tf μν}` cannot arise as the
variational derivative of any local Lagrangian with respect to the metric. -/
theorem contravariantTraceFreeEinstein_not_variational_of_nonempty {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    ¬ IsLocallyVariationalOn Ω (invertibleSymMatrixSet n)
      (contravariantDensitisedTraceFreeEinsteinOp Ω (Subset.refl _)) := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  let g := lorentzianWitnessMetricAt n hn x₀
  let e2star : StrongDual ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x₀) :=
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.dualBasis ⟨2, by omega⟩).toContinuousLinearMap
  have hwit := densitisedTraceFreeEinsteinTensor_lorentzianWitnessMetricAt_ne_zero n hn x₀
  have htf_ne : contravariantTraceFreeEinsteinTensor g x₀ ≠ 0 := by
    intro h0
    have hval : contravariantTraceFreeEinsteinTensor g x₀ e2star e2star = -(2 : ℝ) / n :=
      hwit.2.2.1
    rw [h0] at hval
    change (0 : ℝ) = -(2 : ℝ) / n at hval
    exact div_ne_zero (by norm_num) (by positivity) hval.symm
  exact (contravariant_not_variational_of_manifold_witness hn g
    (mem_extChartAt_source x₀) (by simp) hΩ (by simp) (by simpa using hx₀) htf_ne).2

end MainNonVariationality

section ErrataCounterexample

/-- **Counterexample to `arXiv:2509.02490v2`, lines 385--386**:
On the 3-dimensional Lorentzian witness metric `lorentzianWitnessMetric 3 (by decide)` at the
origin `0` and scaling factor `u = 2`, the contravariant densitised trace-free Einstein tensor
scales by `|2|^{3/2 - 2}` (which equals `2⁻¹/²`), strictly disagreeing with the `|u|^{n/2}` factor
(`|2|^{3/2}`) stated in `trace-free_Einstein_not_variational.tex` (`arXiv:2509.02490v2`),
lines 385--386. -/
theorem contravariant_scaling_paper_formula_false :
    let g := lorentzianWitnessMetric 3 (by decide)
    let x0 : EuclideanSpace ℝ (Fin 3) := 0
    let e2star : StrongDual ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x0) :=
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.dualBasis ⟨2, by omega⟩).toContinuousLinearMap
    contravariantDensitisedTraceFreeEinsteinTensor (smulMetric 2 (by norm_num) g) x0 x0
        e2star e2star ≠
      |(2 : ℝ)| ^ ((3 : ℝ) / 2) *
        contravariantDensitisedTraceFreeEinsteinTensor g x0 x0 e2star e2star := by
  intro g x0 e2star
  have hwit := densitisedTraceFreeEinsteinTensor_lorentzianWitnessMetric_ne_zero 3 (by decide)
  dsimp only at hwit
  have hcomp_ne : contravariantDensitisedTraceFreeEinsteinTensor g x0 x0 e2star e2star ≠ 0 := by
    rw [contravariantDensitisedTraceFreeEinsteinTensor_apply, hwit.2.2.1]
    exact mul_ne_zero (g.chartVolumeDensity_pos x0 (mem_baseSet_trivializationAt _ _ _)).ne'
      (by norm_num)
  rw [contravariantDensitisedTraceFreeEinsteinTensor_smul (u := (2 : ℝ)) (by norm_num) g x0 x0]
  simp only [smul_apply, smul_eq_mul, finrank_euclideanSpace_fin, Nat.cast_ofNat]
  intro heq
  have hpow_eq : |(2 : ℝ)| ^ ((3 : ℝ) / 2 - 2) = |(2 : ℝ)| ^ ((3 : ℝ) / 2) :=
    mul_right_cancel₀ hcomp_ne heq
  have hlt : |(2 : ℝ)| ^ ((3 : ℝ) / 2 - 2) < |(2 : ℝ)| ^ ((3 : ℝ) / 2) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  exact hlt.ne hpow_eq

end ErrataCounterexample

end

end Papers.arxiv_2509_02490
