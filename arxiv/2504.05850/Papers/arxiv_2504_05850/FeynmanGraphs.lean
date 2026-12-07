module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.Propagators
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spin Feynman Graphs and Position-Space Feynman Integrals

Section 3 of `arXiv:2504.05850v2` (`gft2.tex`): numerator and differential propagators
`edgePropagator`, oriented graphs `SpinFeynmanGraph`, scaling weight $N_G$ (`\label{NGdef}`),
Feynman integrals $A_G^\alpha$ (`\label{Adef}`), spin-zero domination (`gft2.tex:419--420`),
translation/parity/scaling/orthogonal symmetries, and disjoint-union Fubini factorization.

## Main declarations

* `PropagatorKind`, `edgePropagator`, `edgePropagator_{swap,add_right,neg,sub_left,smul}`,
  `measurable_edgePropagator`, `edgePropagator_linearIsometryEquiv`.
* `SpinEdge`, `SpinFeynmanGraph`, `edgeSpinIndices`, `scalingWeight`, `feynmanIntegrand`,
  `feynmanIntegral`, `scalarFeynmanIntegrand`, `abs_feynmanIntegrand_le_scalar`,
  `integrable_feynmanIntegrand_of_scalar`.
* `feynmanIntegral_{translate,neg,sub_left,smul,comp_linearIsometryEquiv}`,
  `disjointUnionGraph`, `scalingWeight_disjointUnionGraph`,
  `feynmanIntegrand_disjointUnionGraph`, `feynmanIntegral_disjointUnionGraph`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 3
(`\label{Adef}`, `\label{NGdef}`, lines 404--421) and `\label{sectproduct}` (lines 908--914).

## Formalization notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2504_05850
open MeasureTheory Set
open scoped RealInnerProductSpace Topology

/-! ### Edge propagators and symmetry / measurability lemmas -/

/-- Propagator representation: numerator $Q^\alpha_\nu$ or differential $Q_{\nu;\alpha}$. -/
inductive PropagatorKind where
  /-- Numerator-form propagator $Q^\alpha_\nu(x, y)$. -/ | numerator
  /-- Differential-form propagator $Q_{\nu; \alpha}(x, y)$. -/ | differential
  deriving DecidableEq, Repr

/-- Edge propagator evaluation in either numerator or differential form. -/
def edgePropagator (kind : PropagatorKind) (D : ℕ) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    (x y : EuclideanSpace ℝ (Fin D)) : ℝ := match kind with
  | .numerator => numPropagator D ν α x y | .differential => diffPropagator D ν α x y
theorem edgePropagator_def (kind : PropagatorKind) (D : ℕ) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    (x y : EuclideanSpace ℝ (Fin D)) : edgePropagator kind D ν α x y = match kind with
      | .numerator => numPropagator D ν α x y | .differential => diffPropagator D ν α x y := by
  unfold edgePropagator; rfl
@[simp] theorem edgePropagator_numerator (D : ℕ) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    (x y : EuclideanSpace ℝ (Fin D)) : edgePropagator .numerator D ν α x y =
      numPropagator D ν α x y := by rw [edgePropagator_def]
@[simp] theorem edgePropagator_differential (D : ℕ) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    (x y : EuclideanSpace ℝ (Fin D)) : edgePropagator .differential D ν α x y =
      diffPropagator D ν α x y := by rw [edgePropagator_def]
@[simp] theorem edgePropagator_self (kind : PropagatorKind) (D : ℕ) (ν : ℝ) {k : ℕ}
    (α : Fin k → Fin D) (x : EuclideanSpace ℝ (Fin D)) : edgePropagator kind D ν α x x = 0 := by
  cases kind <;> simp

/-- Endpoint swap antisymmetry for either propagator representation. -/
theorem edgePropagator_swap (kind : PropagatorKind) (D : ℕ) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    (x y : EuclideanSpace ℝ (Fin D)) : edgePropagator kind D ν α y x =
      (-1 : ℝ) ^ k * edgePropagator kind D ν α x y := by
  cases kind <;> [exact numPropagator_swap D ν α x y; exact diffPropagator_swap D ν α x y]

/-- Translation invariance for either propagator representation. -/
theorem edgePropagator_add_right (kind : PropagatorKind) (D : ℕ) (ν : ℝ) {k : ℕ}
    (α : Fin k → Fin D) (x y a : EuclideanSpace ℝ (Fin D)) :
    edgePropagator kind D ν α (x + a) (y + a) = edgePropagator kind D ν α x y := by
  rcases eq_or_ne x y with rfl | hxy; · simp
  have hxya : x + a ≠ y + a := fun h ↦ hxy (add_right_cancel h)
  cases kind
  · simp only [edgePropagator_numerator, numPropagator_of_ne D ν α hxya,
      numPropagator_of_ne D ν α hxy, add_sub_add_right_eq_sub, PiLp.add_apply]
  · simp only [edgePropagator_differential, diffPropagator_of_ne D ν α hxya,
      diffPropagator_of_ne D ν α hxy]
    set f : EuclideanSpace ℝ (Fin D) → ℝ := fun u ↦ ‖u‖ ^ (-(2 * lambdaDim D * ν - (k : ℝ)))
    change iteratedFDeriv ℝ k (fun u ↦ f (u - (x + a))) (y + a) _ =
      iteratedFDeriv ℝ k (fun u ↦ f (u - x)) y _
    rw [iteratedFDeriv_comp_sub, iteratedFDeriv_comp_sub, add_sub_add_right_eq_sub]

/-- Simultaneous coordinate negation for either propagator representation. -/
theorem edgePropagator_neg (kind : PropagatorKind) (D : ℕ) (ν : ℝ) {k : ℕ}
    (α : Fin k → Fin D) (x y : EuclideanSpace ℝ (Fin D)) :
    edgePropagator kind D ν α (-x) (-y) = (-1 : ℝ) ^ k * edgePropagator kind D ν α x y := by
  have htr := edgePropagator_add_right kind D ν α (-x) (-y) (x + y)
  rw [show -x + (x + y) = y by abel, show -y + (x + y) = x by abel] at htr
  rw [← htr, edgePropagator_swap]

/-- Shift-and-reflect identity $Q(a - x, a - y) = (-1)^k Q(x, y)$. -/
theorem edgePropagator_sub_left (kind : PropagatorKind) (D : ℕ) (ν : ℝ) {k : ℕ}
    (α : Fin k → Fin D) (a x y : EuclideanSpace ℝ (Fin D)) :
    edgePropagator kind D ν α (a - x) (a - y) = (-1 : ℝ) ^ k * edgePropagator kind D ν α x y := by
  rw [show a - x = -x + a by abel, show a - y = -y + a by abel,
    edgePropagator_add_right, edgePropagator_neg]

private lemma iteratedFDeriv_comp_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) {c : ℝ} (hc : c ≠ 0) (f : E → F) (x : E) :
    iteratedFDeriv ℝ n (fun u ↦ f (c • u)) x = c ^ n • iteratedFDeriv ℝ n f (c • x) := by
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (M₁ := E) (Units.mk0 c hc)
  have h1 := e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (Set.mem_univ (e x)) n
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h1
  ext m; change (iteratedFDeriv ℝ n (f ∘ e) x) m = c ^ n • (iteratedFDeriv ℝ n f (c • x)) m
  rw [h1, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change (iteratedFDeriv ℝ n f (c • x)) (fun i ↦ c • m i) = _
  rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin]

/-- Homogeneous scaling identity for either propagator representation ($t > 0$). -/
theorem edgePropagator_smul (kind : PropagatorKind) (D : ℕ) (ν : ℝ) {k : ℕ}
    (α : Fin k → Fin D) {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin D)) :
    edgePropagator kind D ν α (t • x) (t • y) =
      t ^ (-(2 * lambdaDim D * ν)) * edgePropagator kind D ν α x y := by
  rcases eq_or_ne x y with rfl | hxy; · simp
  have htxy : t • x ≠ t • y := fun h ↦ hxy ((smul_right_inj ht.ne').mp h)
  cases kind
  · simp only [edgePropagator_numerator, numPropagator_of_ne D ν α htxy,
      numPropagator_of_ne D ν α hxy]
    have hprod : (∏ i : Fin k, ((t • y) (α i) - (t • x) (α i))) =
        t ^ k * ∏ i : Fin k, (y (α i) - x (α i)) := by
      simp_rw [PiLp.smul_apply, smul_eq_mul, ← mul_sub, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_fin]
    rw [← smul_sub t y x, norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg _),
      hprod]
    have hexp : t ^ k * t ^ (-(2 * lambdaDim D * ν + (k : ℝ))) = t ^ (-(2 * lambdaDim D * ν)) := by
      rw [← Real.rpow_natCast t k, ← Real.rpow_add ht]; congr 1; ring
    linear_combination (∏ i : Fin k, (y (α i) - x (α i))) *
      ‖y - x‖ ^ (-(2 * lambdaDim D * ν + (k : ℝ))) * hexp
  · simp only [edgePropagator_differential, diffPropagator_of_ne D ν α htxy,
      diffPropagator_of_ne D ν α hxy]
    set p : ℝ := -(2 * lambdaDim D * ν - (k : ℝ))
    set g : EuclideanSpace ℝ (Fin D) → ℝ := fun w ↦ ‖w - x‖ ^ p
    have hrewrite : (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u - t • x‖ ^ p) =
        (t ^ p) • fun u ↦ g (t⁻¹ • u) := by
      ext u; have hu : u - t • x = t • (t⁻¹ • u - x) := by rw [smul_sub, smul_inv_smul₀ ht.ne']
      simp only [Pi.smul_apply, smul_eq_mul, g]
      rw [hu, norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg _)]
    have hsm : ContDiffAt ℝ k (fun u ↦ g (t⁻¹ • u)) (t • y) := by
      have hne : t⁻¹ • (t • y) - x ≠ 0 := by
        rw [inv_smul_smul₀ ht.ne']; exact sub_ne_zero.mpr hxy.symm
      exact (((contDiffAt_id.sub contDiffAt_const).norm ℝ hne).rpow_const_of_ne
        (norm_ne_zero_iff.mpr hne)).comp (t • y) (contDiffAt_id.const_smul t⁻¹)
    rw [hrewrite, iteratedFDeriv_const_smul_apply hsm,
      iteratedFDeriv_comp_smul k (inv_ne_zero ht.ne'), inv_smul_smul₀ ht.ne', smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    congr 1; rw [inv_pow, ← Real.rpow_natCast t k, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
    congr 1; simp only [p]; ring

/-- Scalar numerator propagators are everywhere nonnegative. -/
theorem numPropagator_zero_nonneg (D : ℕ) (ν : ℝ) (α : Fin 0 → Fin D)
    (x y : EuclideanSpace ℝ (Fin D)) : 0 ≤ numPropagator D ν α x y := by
  rcases eq_or_ne x y with rfl | hxy; · simp
  rw [numPropagator_of_ne D ν α hxy, Fin.prod_univ_zero, one_mul]
  exact Real.rpow_nonneg (norm_nonneg _) _

/-- Spin-$k$ numerator propagators are bounded in absolute value by the scalar propagator
(`gft2.tex:419--420`). -/
theorem abs_numPropagator_le_scalar (D : ℕ) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    (x y : EuclideanSpace ℝ (Fin D)) :
    |numPropagator D ν α x y| ≤ numPropagator D ν Fin.elim0 x y := by
  rcases eq_or_ne x y with rfl | hxy; · simp
  rw [numPropagator_of_ne D ν α hxy, numPropagator_of_ne D ν Fin.elim0 hxy,
    Fin.prod_univ_zero, one_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hr : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hxy.symm
  have hprod : |∏ i : Fin k, (y (α i) - x (α i))| ≤ ‖y - x‖ ^ k := by
    rw [Finset.abs_prod]
    calc (∏ i : Fin k, |y (α i) - x (α i)|) ≤ ∏ _i : Fin k, ‖y - x‖ := by
          gcongr with i; simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y - x) (α i)
      _ = ‖y - x‖ ^ k := by rw [Finset.prod_const, Finset.card_fin]
  calc |∏ i : Fin k, (y (α i) - x (α i))| * ‖y - x‖ ^ (-(2 * lambdaDim D * ν + (k : ℝ)))
      ≤ ‖y - x‖ ^ k * ‖y - x‖ ^ (-(2 * lambdaDim D * ν + (k : ℝ))) :=
        mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hr.le _)
    _ = ‖y - x‖ ^ (-(2 * lambdaDim D * ν + ((0 : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast ‖y - x‖ k, ← Real.rpow_add hr]; congr 1; simp

private lemma measurable_edgePropagator_zero (kind : PropagatorKind) (D : ℕ) (ν : ℝ) {k : ℕ}
    (α : Fin k → Fin D) :
    Measurable (fun d : EuclideanSpace ℝ (Fin D) ↦ edgePropagator kind D ν α 0 d) := by
  classical
  let g : EuclideanSpace ℝ (Fin D) → ℝ := fun d ↦ edgePropagator kind D ν α 0 d
  have hcont : ContinuousOn g ({0}ᶜ : Set (EuclideanSpace ℝ (Fin D))) := fun d hd ↦ by
    have hd0 : (0 : EuclideanSpace ℝ (Fin D)) ≠ d := Ne.symm (Set.mem_compl_singleton_iff.mp hd)
    refine ContinuousAt.continuousWithinAt ?_
    cases kind
    · have hnhds : g =ᶠ[𝓝 d] fun u : EuclideanSpace ℝ (Fin D) ↦
          (∏ i : Fin k, u (α i)) * ‖u‖ ^ (-(2 * lambdaDim D * ν + (k : ℝ))) := by
        filter_upwards [isOpen_ne.mem_nhds hd0.symm] with u hu
        simp [g, numPropagator_of_ne D ν α (Ne.symm hu)]
      have hc1 : ContinuousAt (fun u : EuclideanSpace ℝ (Fin D) ↦ ∏ i : Fin k, u (α i)) d :=
        (continuous_finsetProd Finset.univ fun i _ ↦
          (EuclideanSpace.proj (𝕜 := ℝ) (α i)).continuous).continuousAt
      exact (hc1.mul (continuous_norm.continuousAt.rpow_const
        (Or.inl (norm_ne_zero_iff.mpr hd0.symm)))).congr hnhds.symm
    · set p : ℝ := -(2 * lambdaDim D * ν - (k : ℝ))
      set v : Fin k → EuclideanSpace ℝ (Fin D) := fun i ↦ EuclideanSpace.single (α i) (1 : ℝ)
      have hnhds : g =ᶠ[𝓝 d] fun u : EuclideanSpace ℝ (Fin D) ↦
          iteratedFDeriv ℝ k (fun w : EuclideanSpace ℝ (Fin D) ↦ ‖w‖ ^ p) u v := by
        filter_upwards [isOpen_ne.mem_nhds hd0.symm] with u hu
        simp [g, p, v, diffPropagator_of_ne D ν α (Ne.symm hu)]
      have hcd : ContDiffAt ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin D) ↦ ‖w‖ ^ p) d :=
        (contDiffAt_id.norm ℝ hd0.symm).rpow_const_of_ne (norm_ne_zero_iff.mpr hd0.symm)
      have hceval : Continuous (fun φ : EuclideanSpace ℝ (Fin D) [×k]→L[ℝ] ℝ ↦ φ v) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D)) ℝ v).continuous
      exact (hceval.continuousAt.comp ((hcd.iteratedFDeriv_right
        (i := k) (m := (0 : WithTop ℕ∞)) le_top).continuousAt)).congr hnhds.symm
  have hpw : ({0} : Set (EuclideanSpace ℝ (Fin D))).piecewise (fun _ ↦ (0 : ℝ)) g = g := by
    ext d; by_cases hd : d = 0 <;> simp [Set.piecewise, g, hd]
  change Measurable g; rw [← hpw]
  exact ContinuousOn.measurable_piecewise continuousOn_const hcont (measurableSet_singleton 0)

/-- Every numerator or differential propagator is jointly Borel measurable. -/
theorem measurable_edgePropagator (kind : PropagatorKind) (D : ℕ) (ν : ℝ) {k : ℕ}
    (α : Fin k → Fin D) : Measurable (fun p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦
      edgePropagator kind D ν α p.1 p.2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦
      edgePropagator kind D ν α p.1 p.2) = (fun d ↦ edgePropagator kind D ν α 0 d) ∘
      fun p ↦ p.2 - p.1 := by
    ext ⟨x, y⟩; have htr := edgePropagator_add_right kind D ν α 0 (y - x) x
    rwa [zero_add, sub_add_cancel] at htr
  rw [heq]; exact (measurable_edgePropagator_zero kind D ν α).comp
    (continuous_snd.sub continuous_fst).measurable

private lemma euclidean_eq_sum_single {D : ℕ} (w : EuclideanSpace ℝ (Fin D)) :
    w = ∑ μ : Fin D, w μ • EuclideanSpace.single μ (1 : ℝ) := by
  ext ν; rw [show (∑ μ : Fin D, w μ • EuclideanSpace.single μ (1 : ℝ)) ν =
      ∑ μ : Fin D, (w μ • EuclideanSpace.single μ (1 : ℝ)) ν from
    map_sum (EuclideanSpace.proj (𝕜 := ℝ) ν) _ _]; simp [PiLp.single_apply]

/-- Orthogonal transformation covariance under any linear isometry equivalence $U \in O(D)$. -/
theorem edgePropagator_linearIsometryEquiv (kind : PropagatorKind) {D : ℕ}
    (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)) (ν : ℝ) {k : ℕ}
    (α : Fin k → Fin D) (x y : EuclideanSpace ℝ (Fin D)) :
    edgePropagator kind D ν α (U x) (U y) = ∑ β : Fin k → Fin D,
      (∏ i : Fin k, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
        edgePropagator kind D ν β x y := by
  rcases eq_or_ne x y with rfl | hxy; · simp
  have hUxy : U x ≠ U y := fun h ↦ hxy (U.injective h)
  cases kind
  · simp only [edgePropagator_numerator, numPropagator_of_ne D ν α hUxy]
    have hnorm : ‖U y - U x‖ = ‖y - x‖ := by rw [← map_sub, U.norm_map]
    have hcoord : ∀ i : Fin k, (U y) (α i) - (U x) (α i) =
        ∑ μ : Fin D, U (EuclideanSpace.single μ (1 : ℝ)) (α i) * (y μ - x μ) := fun i ↦ by
      have hw := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (α i))
        ((congrArg U (euclidean_eq_sum_single (y - x))).trans (map_sum U _ _))
      rw [map_sum] at hw
      have hlhs : (U y) (α i) - (U x) (α i) =
          (EuclideanSpace.proj (𝕜 := ℝ) (α i)) (U (y - x)) := by simp [U.map_sub]
      rw [hlhs, hw]; refine Finset.sum_congr rfl fun μ _ ↦ ?_; simp [U.map_smul, mul_comm]
    simp_rw [hcoord, hnorm]; rw [Fintype.prod_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [numPropagator_of_ne D ν β hxy, Finset.prod_mul_distrib]; ring
  · simp only [edgePropagator_differential, diffPropagator_of_ne D ν α hUxy]
    set p : ℝ := -(2 * lambdaDim D * ν - (k : ℝ))
    set g : EuclideanSpace ℝ (Fin D) → ℝ := fun w ↦ ‖w - x‖ ^ p
    let e : EuclideanSpace ℝ (Fin D) ≃L[ℝ] EuclideanSpace ℝ (Fin D) :=
      U.symm.toContinuousLinearEquiv
    have hcomp : (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u - U x‖ ^ p) = g ∘ e := by
      ext u; change ‖u - U x‖ ^ p = ‖U.symm u - x‖ ^ p
      rw [show U.symm u - x = U.symm (u - U x) by simp [map_sub], U.symm.norm_map]
    have h1 := e.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ (Set.mem_univ (e (U y))) k
    rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, ← hcomp] at h1
    rw [show (iteratedFDeriv ℝ k (fun u ↦ ‖u - U x‖ ^ p) (U y)) =
        (iteratedFDeriv ℝ k g (e (U y))).compContinuousLinearMap fun _ ↦ (e : _ →L[ℝ] _) from h1,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      show e (U y) = y from U.symm_apply_apply y]
    have hbasis : ∀ i : Fin k, (e : EuclideanSpace ℝ (Fin D) →L[ℝ] _)
        (EuclideanSpace.single (α i) (1 : ℝ)) = ∑ μ : Fin D,
          U (EuclideanSpace.single μ (1 : ℝ)) (α i) • EuclideanSpace.single μ (1 : ℝ) := fun i ↦ by
      refine (euclidean_eq_sum_single (U.symm (EuclideanSpace.single (α i) (1 : ℝ)))).trans
        (Finset.sum_congr rfl fun μ _ ↦ ?_); congr 1
      have hin1 : ⟪EuclideanSpace.single μ (1 : ℝ), U.symm (EuclideanSpace.single (α i) (1 : ℝ))⟫ =
          U.symm (EuclideanSpace.single (α i) (1 : ℝ)) μ := by
        rw [EuclideanSpace.inner_single_left]; simp
      have hin2 : ⟪U (EuclideanSpace.single μ (1 : ℝ)), EuclideanSpace.single (α i) (1 : ℝ)⟫ =
          U (EuclideanSpace.single μ (1 : ℝ)) (α i) := by
        rw [EuclideanSpace.inner_single_right]; simp
      have hiso := U.symm.inner_map_map (U (EuclideanSpace.single μ (1 : ℝ)))
        (EuclideanSpace.single (α i) (1 : ℝ))
      rw [U.symm_apply_apply] at hiso; exact hin1.symm.trans (hiso.trans hin2)
    simp_rw [hbasis]; let M := iteratedFDeriv ℝ k g y
    change M (fun i ↦ ∑ μ ∈ Finset.univ,
      U (EuclideanSpace.single μ (1 : ℝ)) (α i) • EuclideanSpace.single μ (1 : ℝ)) = _
    rw [ContinuousMultilinearMap.map_sum_finset, show Fintype.piFinset
      (fun _ : Fin k ↦ (Finset.univ : Finset (Fin D))) = Finset.univ from by ext β; simp]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [ContinuousMultilinearMap.map_smul_univ, diffPropagator_of_ne D ν β hxy]; rfl

/-! ### Section 3: Oriented spin Feynman graphs and position-space integrals -/

/-- Directed spin-weighted edge on a vertex set `V` (`gft2.tex:405--411`). -/
structure SpinEdge (V : Type*) where
  /-- Initial vertex $x$ of the oriented edge $xy$. -/ src : V
  /-- Terminal vertex $y$ of the oriented edge $xy$. -/ dst : V
  /-- Propagator weight $\nu_e \in \mathbb{R}$. -/ weight : ℝ
  /-- Propagator form ($Q^\alpha_\nu$ or $Q_{\nu;\alpha}$). -/ kind : PropagatorKind
  /-- Spin arity $|\alpha_e| \in \mathbb{N}$. -/ spin : ℕ

/-- Oriented spin Feynman graph with external vertices `Vext`, internal vertices `Vint`, edges `E`,
uncontracted spin indices `I`, and contracted spin index pairs `C` (`gft2.tex:319, 405--413`). -/
structure SpinFeynmanGraph (Vext Vint E I C : Type*) where
  /-- Directed spin-weighted edge assignment on `Vext ⊕ Vint`. -/
  edge : E → SpinEdge (Vext ⊕ Vint)
  /-- Bijection wiring every edge spin slot to `I` or pair endpoint in `C`. -/
  wiring : (Σ e : E, Fin (edge e).spin) ≃ I ⊕ (C × Bool)

/-- Spin multi-index assigned to edge `e` under free indices `α` and contracted indices `γ`. -/
def edgeSpinIndices {Vext Vint E I C : Type*} {D : ℕ} (G : SpinFeynmanGraph Vext Vint E I C)
    (α : I → Fin D) (γ : C → Fin D) (e : E) (j : Fin (G.edge e).spin) : Fin D :=
  match G.wiring ⟨e, j⟩ with | Sum.inl i => α i | Sum.inr (c, _) => γ c

theorem edgeSpinIndices_def {Vext Vint E I C : Type*} {D : ℕ}
    (G : SpinFeynmanGraph Vext Vint E I C) (α : I → Fin D) (γ : C → Fin D) (e : E)
    (j : Fin (G.edge e).spin) : edgeSpinIndices G α γ e j =
      match G.wiring ⟨e, j⟩ with | Sum.inl i => α i | Sum.inr (c, _) => γ c := by
  unfold edgeSpinIndices; rfl

/-- Superficial scaling weight
$N_G = \sum_{e \in E_G} \nu_e - \frac{\lambda + 1}{\lambda} |V_G^{\mathrm{int}}|$
(`gft2.tex:417`, `\label{NGdef}`). -/
def scalingWeight {Vext Vint E I C : Type*} (D : ℕ) [Fintype Vint] [Fintype E]
    (G : SpinFeynmanGraph Vext Vint E I C) : ℝ :=
  (∑ e : E, (G.edge e).weight) - ((lambdaDim D + 1) / lambdaDim D) * (Fintype.card Vint : ℝ)

theorem scalingWeight_def {Vext Vint E I C : Type*} (D : ℕ) [Fintype Vint] [Fintype E]
    (G : SpinFeynmanGraph Vext Vint E I C) : scalingWeight D G = (∑ e : E, (G.edge e).weight) -
      ((lambdaDim D + 1) / lambdaDim D) * (Fintype.card Vint : ℝ) := by unfold scalingWeight; rfl

/-- For $D \neq 2$, $2\lambda N_G = 2\lambda \sum_e \nu_e - D |V_G^{\mathrm{int}}|$. -/
theorem two_mul_lambdaDim_mul_scalingWeight {Vext Vint E I C : Type*} {D : ℕ} (hD : D ≠ 2)
    [Fintype Vint] [Fintype E] (G : SpinFeynmanGraph Vext Vint E I C) :
    2 * lambdaDim D * scalingWeight D G =
      2 * lambdaDim D * (∑ e : E, (G.edge e).weight) - (D : ℝ) * (Fintype.card Vint : ℝ) := by
  have hlam := lambdaDim_ne_zero hD
  have hDlam : 2 * (lambdaDim D + 1) = (D : ℝ) := by linarith [two_mul_lambdaDim_add_two D]
  rw [scalingWeight_def, mul_sub, show 2 * lambdaDim D *
      (((lambdaDim D + 1) / lambdaDim D) * (Fintype.card Vint : ℝ)) =
      (2 * (lambdaDim D * ((lambdaDim D + 1) / lambdaDim D))) * (Fintype.card Vint : ℝ) by ring,
    mul_div_cancel₀ _ hlam, hDlam]

/-- Contracted product of edge propagators integrated in (`\label{Adef}`, `gft2.tex:409`). -/
def feynmanIntegrand {Vext Vint E I C : Type*} (D : ℕ) [Fintype E] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph Vext Vint E I C) (z : Vext → EuclideanSpace ℝ (Fin D))
    (α : I → Fin D) (x : Vint → EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ γ : C → Fin D, ∏ e : E, edgePropagator (G.edge e).kind D (G.edge e).weight
    (edgeSpinIndices G α γ e) (Sum.elim z x (G.edge e).src) (Sum.elim z x (G.edge e).dst)

theorem feynmanIntegrand_def {Vext Vint E I C : Type*} (D : ℕ) [Fintype E] [Fintype C]
    [DecidableEq C] (G : SpinFeynmanGraph Vext Vint E I C) (z : Vext → EuclideanSpace ℝ (Fin D))
    (α : I → Fin D) (x : Vint → EuclideanSpace ℝ (Fin D)) :
    feynmanIntegrand D G z α x = ∑ γ : C → Fin D, ∏ e : E, edgePropagator (G.edge e).kind D
      (G.edge e).weight (edgeSpinIndices G α γ e) (Sum.elim z x (G.edge e).src)
      (Sum.elim z x (G.edge e).dst) := by unfold feynmanIntegrand; rfl

/-- Position-space spin Feynman integral (`\label{Adef}`, `gft2.tex:409`). -/
def feynmanIntegral {Vext Vint E I C : Type*} (D : ℕ) [Fintype Vint] [Fintype E] [Fintype C]
    [DecidableEq C] (G : SpinFeynmanGraph Vext Vint E I C) (z : Vext → EuclideanSpace ℝ (Fin D))
    (α : I → Fin D) : ℝ := (Real.pi : ℝ) ^ (-(D : ℝ) / 2 * (Fintype.card Vint : ℝ)) *
  ∫ x : Vint → EuclideanSpace ℝ (Fin D), feynmanIntegrand D G z α x

theorem feynmanIntegral_def {Vext Vint E I C : Type*} (D : ℕ) [Fintype Vint] [Fintype E]
    [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph Vext Vint E I C)
    (z : Vext → EuclideanSpace ℝ (Fin D)) (α : I → Fin D) :
    feynmanIntegral D G z α = (Real.pi : ℝ) ^ (-(D : ℝ) / 2 * (Fintype.card Vint : ℝ)) *
      ∫ x : Vint → EuclideanSpace ℝ (Fin D), feynmanIntegrand D G z α x := by
  unfold feynmanIntegral; rfl

/-- Scalar (spin-zero) edge-product integrand sharing edge weights (`gft2.tex:419--420`). -/
def scalarFeynmanIntegrand {Vext Vint E I C : Type*} (D : ℕ) [Fintype E]
    (G : SpinFeynmanGraph Vext Vint E I C) (z : Vext → EuclideanSpace ℝ (Fin D))
    (x : Vint → EuclideanSpace ℝ (Fin D)) : ℝ := ∏ e : E,
  numPropagator D (G.edge e).weight Fin.elim0 (Sum.elim z x (G.edge e).src)
    (Sum.elim z x (G.edge e).dst)

theorem scalarFeynmanIntegrand_def {Vext Vint E I C : Type*} (D : ℕ) [Fintype E]
    (G : SpinFeynmanGraph Vext Vint E I C) (z : Vext → EuclideanSpace ℝ (Fin D))
    (x : Vint → EuclideanSpace ℝ (Fin D)) : scalarFeynmanIntegrand D G z x = ∏ e : E,
      numPropagator D (G.edge e).weight Fin.elim0 (Sum.elim z x (G.edge e).src)
        (Sum.elim z x (G.edge e).dst) := by unfold scalarFeynmanIntegrand; rfl

/-- Joint Borel measurability of `feynmanIntegrand` wrt `(z, x)`. -/
theorem measurable_feynmanIntegrand {Vext Vint E I C : Type*} (D : ℕ) [Fintype E] [Fintype C]
    [DecidableEq C] (G : SpinFeynmanGraph Vext Vint E I C) (α : I → Fin D) :
    Measurable (fun p : (Vext → EuclideanSpace ℝ (Fin D)) × (Vint → EuclideanSpace ℝ (Fin D)) ↦
      feynmanIntegrand D G p.1 α p.2) := by
  refine Finset.measurable_sum Finset.univ fun γ _ ↦ Finset.measurable_prod Finset.univ fun e _ ↦ ?_
  have hm_v : ∀ u : Vext ⊕ Vint, Measurable
      (fun p : (Vext → EuclideanSpace ℝ (Fin D)) × (Vint → EuclideanSpace ℝ (Fin D)) ↦
        Sum.elim p.1 p.2 u) := by
    rintro (v | w) <;>
      [exact (measurable_pi_apply v).comp measurable_fst;
       exact (measurable_pi_apply w).comp measurable_snd]
  exact (measurable_edgePropagator (G.edge e).kind D (G.edge e).weight
    (edgeSpinIndices G α γ e)).comp ((hm_v (G.edge e).src).prodMk (hm_v (G.edge e).dst))

/-- When `IsEmpty C` and all edges are numerator form,
`|feynmanIntegrand| ≤ scalarFeynmanIntegrand`. -/
theorem abs_feynmanIntegrand_le_scalar {Vext Vint E I C : Type*} (D : ℕ) [Fintype E]
    [Fintype C] [DecidableEq C] [IsEmpty C] (G : SpinFeynmanGraph Vext Vint E I C)
    (hnum : ∀ e : E, (G.edge e).kind = .numerator) (z : Vext → EuclideanSpace ℝ (Fin D))
    (α : I → Fin D) (x : Vint → EuclideanSpace ℝ (Fin D)) :
    |feynmanIntegrand D G z α x| ≤ scalarFeynmanIntegrand D G z x := by
  rw [feynmanIntegrand_def, scalarFeynmanIntegrand_def, Fintype.sum_unique, Finset.abs_prod]
  gcongr with e; rw [hnum e, edgePropagator_numerator]
  exact abs_numPropagator_le_scalar D (G.edge e).weight _ _ _

/-- Spin-zero integrability domination (`gft2.tex:419--420`). -/
theorem integrable_feynmanIntegrand_of_scalar {Vext Vint E I C : Type*} (D : ℕ) [Fintype Vint]
    [Fintype E] [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph Vext Vint E I C)
    (hnum : ∀ e : E, (G.edge e).kind = .numerator) (z : Vext → EuclideanSpace ℝ (Fin D))
    (α : I → Fin D) (hscal : Integrable (scalarFeynmanIntegrand D G z)) :
    Integrable (feynmanIntegrand D G z α) := by
  have hmeas : Measurable (feynmanIntegrand D G z α) := by
    refine Finset.measurable_sum Finset.univ fun γ _ ↦
      Finset.measurable_prod Finset.univ fun e _ ↦ ?_
    have hm_v : ∀ u : Vext ⊕ Vint,
        Measurable (fun x : Vint → EuclideanSpace ℝ (Fin D) ↦ Sum.elim z x u) := by
      rintro (v | w) <;> [exact measurable_const; exact measurable_pi_apply w]
    exact (measurable_edgePropagator (G.edge e).kind D (G.edge e).weight
      (edgeSpinIndices G α γ e)).comp ((hm_v (G.edge e).src).prodMk (hm_v (G.edge e).dst))
  refine (hscal.const_mul ((D ^ Fintype.card C : ℕ) : ℝ)).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, feynmanIntegrand_def]
  calc |∑ γ : C → Fin D, ∏ e : E, edgePropagator (G.edge e).kind D (G.edge e).weight
          (edgeSpinIndices G α γ e) (Sum.elim z x (G.edge e).src) (Sum.elim z x (G.edge e).dst)|
      ≤ ∑ γ : C → Fin D, |∏ e : E, edgePropagator (G.edge e).kind D (G.edge e).weight
          (edgeSpinIndices G α γ e) (Sum.elim z x (G.edge e).src) (Sum.elim z x (G.edge e).dst)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _γ : C → Fin D, scalarFeynmanIntegrand D G z x := by
        gcongr with γ; rw [Finset.abs_prod, scalarFeynmanIntegrand_def]; gcongr with e
        rw [hnum e, edgePropagator_numerator]; exact abs_numPropagator_le_scalar D _ _ _ _
    _ = ((D ^ Fintype.card C : ℕ) : ℝ) * scalarFeynmanIntegrand D G z x := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]

/-- Simultaneous translation invariance of position-space Feynman integrals. -/
theorem feynmanIntegral_translate {Vext Vint E I C : Type*} (D : ℕ) [Fintype Vint] [Fintype E]
    [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph Vext Vint E I C)
    (z : Vext → EuclideanSpace ℝ (Fin D)) (a : EuclideanSpace ℝ (Fin D)) (α : I → Fin D) :
    feynmanIntegral D G (fun v ↦ z v + a) α = feynmanIntegral D G z α := by
  rw [feynmanIntegral_def, feynmanIntegral_def]; congr 1
  rw [← integral_add_right_eq_self (μ := (volume : Measure (Vint → EuclideanSpace ℝ (Fin D))))
    (fun x ↦ feynmanIntegrand D G (fun v ↦ z v + a) α x) (fun _ ↦ a)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [feynmanIntegrand_def, feynmanIntegrand_def]
  refine Finset.sum_congr rfl fun γ _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
  have hpos : ∀ u : Vext ⊕ Vint,
      Sum.elim (fun v ↦ z v + a) (x + fun _ ↦ a) u = Sum.elim z x u + a := by rintro (v | w) <;> rfl
  rw [hpos (G.edge e).src, hpos (G.edge e).dst, edgePropagator_add_right]

/-- Total edge spin arity equals `Fintype.card I + 2 * Fintype.card C`. -/
theorem sum_edge_spin_eq_card {Vext Vint E I C : Type*} [Fintype E] [Fintype I] [Fintype C]
    (G : SpinFeynmanGraph Vext Vint E I C) :
    (∑ e : E, (G.edge e).spin) = Fintype.card I + 2 * Fintype.card C := by
  have hcard := Fintype.card_congr G.wiring
  simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool] at hcard; omega

/-- Reflection parity: $A_G^\alpha(-z) = (-1)^{|I|} A_G^\alpha(z)$ (`gft2.tex:464`). -/
theorem feynmanIntegral_neg {Vext Vint E I C : Type*} (D : ℕ) [Fintype Vint] [Fintype E]
    [Fintype I] [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph Vext Vint E I C)
    (z : Vext → EuclideanSpace ℝ (Fin D)) (α : I → Fin D) :
    feynmanIntegral D G (fun v ↦ -z v) α = (-1 : ℝ) ^ Fintype.card I * feynmanIntegral D G z α := by
  rw [feynmanIntegral_def, feynmanIntegral_def]
  have hcomp := Measure.integral_comp_smul
    (μ := (volume : Measure (Vint → EuclideanSpace ℝ (Fin D))))
    (fun x ↦ feynmanIntegrand D G (fun v ↦ -z v) α x) (-1 : ℝ)
  rw [abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one, one_smul] at hcomp
  simp_rw [neg_one_smul ℝ] at hcomp; rw [← hcomp]
  have hpt : ∀ x : Vint → EuclideanSpace ℝ (Fin D), feynmanIntegrand D G (fun v ↦ -z v) α (-x) =
      (-1 : ℝ) ^ Fintype.card I * feynmanIntegrand D G z α x := fun x ↦ by
    rw [feynmanIntegrand_def, feynmanIntegrand_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hpos : ∀ u : Vext ⊕ Vint, Sum.elim (fun v ↦ -z v) (-x) u = -Sum.elim z x u := by
      rintro (v | w) <;> rfl
    have hedge : ∀ e : E, edgePropagator (G.edge e).kind D (G.edge e).weight
          (edgeSpinIndices G α γ e) (Sum.elim (fun v ↦ -z v) (-x) (G.edge e).src)
          (Sum.elim (fun v ↦ -z v) (-x) (G.edge e).dst) = (-1 : ℝ) ^ (G.edge e).spin *
        edgePropagator (G.edge e).kind D (G.edge e).weight (edgeSpinIndices G α γ e)
          (Sum.elim z x (G.edge e).src) (Sum.elim z x (G.edge e).dst) :=
      fun e ↦ by rw [hpos, hpos, edgePropagator_neg]
    simp_rw [hedge, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_edge_spin_eq_card G,
      pow_add, pow_mul]; norm_num
  simp_rw [hpt, integral_const_mul]; ring

/-- Shift-and-reflect identity $A_G^\alpha(a - z) = (-1)^{|I|} A_G^\alpha(z)$ (`gft2.tex:467`). -/
theorem feynmanIntegral_sub_left {Vext Vint E I C : Type*} (D : ℕ) [Fintype Vint] [Fintype E]
    [Fintype I] [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph Vext Vint E I C)
    (a : EuclideanSpace ℝ (Fin D)) (z : Vext → EuclideanSpace ℝ (Fin D)) (α : I → Fin D) :
    feynmanIntegral D G (fun v ↦ a - z v) α =
      (-1 : ℝ) ^ Fintype.card I * feynmanIntegral D G z α := by
  rw [show (fun v ↦ a - z v) = fun v ↦ -z v + a by ext v; abel_nf,
    feynmanIntegral_translate, feynmanIntegral_neg]

private lemma feynmanIntegrand_comp_smul_aux {Vext Vint E I C : Type*} (D : ℕ) [Fintype E]
    [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph Vext Vint E I C)
    (z : Vext → EuclideanSpace ℝ (Fin D)) {t : ℝ} (ht : 0 < t) (α : I → Fin D)
    (x : Vint → EuclideanSpace ℝ (Fin D)) :
    feynmanIntegrand D G (fun v ↦ t • z v) α (t • x) =
      t ^ (-(2 * lambdaDim D * ∑ e : E, (G.edge e).weight)) * feynmanIntegrand D G z α x := by
  rw [feynmanIntegrand_def, feynmanIntegrand_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hpos : ∀ u : Vext ⊕ Vint, Sum.elim (fun v ↦ t • z v) (t • x) u = t • Sum.elim z x u := by
    rintro (v | w) <;> rfl
  have hedge : ∀ e : E, edgePropagator (G.edge e).kind D (G.edge e).weight
        (edgeSpinIndices G α γ e) (Sum.elim (fun v ↦ t • z v) (t • x) (G.edge e).src)
        (Sum.elim (fun v ↦ t • z v) (t • x) (G.edge e).dst) =
      t ^ (-(2 * lambdaDim D * (G.edge e).weight)) * edgePropagator (G.edge e).kind D
        (G.edge e).weight (edgeSpinIndices G α γ e) (Sum.elim z x (G.edge e).src)
        (Sum.elim z x (G.edge e).dst) := fun e ↦ by
    rw [hpos, hpos, edgePropagator_smul _ D _ _ ht]
  simp_rw [hedge, Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos ht, Finset.sum_neg_distrib,
    ← Finset.mul_sum]

/-- Homogeneous scaling ($t > 0$, $D \neq 2$):
$A_G^\alpha(t \cdot z) = t^{-2\lambda N_G} A_G^\alpha(z)$ (`gft2.tex:454, 561, 692`). -/
theorem feynmanIntegral_smul {Vext Vint E I C : Type*} {D : ℕ} (hD : D ≠ 2) [Fintype Vint]
    [Fintype E] [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph Vext Vint E I C) {t : ℝ}
    (ht : 0 < t) (z : Vext → EuclideanSpace ℝ (Fin D)) (α : I → Fin D) :
    feynmanIntegral D G (fun v ↦ t • z v) α =
      t ^ (-(2 * lambdaDim D * scalingWeight D G)) * feynmanIntegral D G z α := by
  rw [feynmanIntegral_def, feynmanIntegral_def]
  have hfinrank : Module.finrank ℝ (Vint → EuclideanSpace ℝ (Fin D)) = Fintype.card Vint * D := by
    rw [Module.finrank_pi_fintype ℝ]; simp
  have hcomp := Measure.integral_comp_smul
    (μ := (volume : Measure (Vint → EuclideanSpace ℝ (Fin D))))
    (fun x : Vint → EuclideanSpace ℝ (Fin D) ↦ feynmanIntegrand D G (fun v ↦ t • z v) α x) t
  rw [hfinrank, smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos ht _))] at hcomp
  have hint_eq : (∫ x, feynmanIntegrand D G (fun v ↦ t • z v) α x) =
      t ^ (Fintype.card Vint * D) *
        ∫ x, feynmanIntegrand D G (fun v ↦ t • z v) α (t • x) := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht.ne'), one_mul]
  rw [hint_eq]; simp_rw [feynmanIntegrand_comp_smul_aux D G z ht, integral_const_mul]
  have hexp : t ^ (Fintype.card Vint * D) * t ^ (-(2 * lambdaDim D * ∑ e : E, (G.edge e).weight)) =
      t ^ (-(2 * lambdaDim D * scalingWeight D G)) := by
    rw [← Real.rpow_natCast t (Fintype.card Vint * D), ← Real.rpow_add ht,
      two_mul_lambdaDim_mul_scalingWeight hD G]; congr 1; push_cast; ring
  linear_combination ((Real.pi : ℝ) ^ (-(D : ℝ) / 2 * (Fintype.card Vint : ℝ)) *
    ∫ x, feynmanIntegrand D G z α x) * hexp

/-- Orthogonal transformation covariance of `feynmanIntegrand` under any $U \in O(D)$. -/
theorem feynmanIntegrand_comp_linearIsometryEquiv {Vext Vint E I C : Type*} {D : ℕ}
    [Fintype E] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
    (G : SpinFeynmanGraph Vext Vint E I C) (z : Vext → EuclideanSpace ℝ (Fin D))
    (α : I → Fin D) (x : Vint → EuclideanSpace ℝ (Fin D)) :
    feynmanIntegrand D G (fun v ↦ U (z v)) α (fun w ↦ U (x w)) = ∑ β : I → Fin D,
      (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) * feynmanIntegrand D G z β x := by
  classical
  set O : Fin D → Fin D → ℝ := fun a b ↦ U (EuclideanSpace.single b (1 : ℝ)) a
  have horth : ∀ b₁ b₂ : Fin D, (∑ a : Fin D, O a b₁ * O a b₂) = if b₁ = b₂ then 1 else 0 :=
    fun b₁ b₂ ↦ by
      have h1 : ⟪U (EuclideanSpace.single b₁ (1 : ℝ)), U (EuclideanSpace.single b₂ (1 : ℝ))⟫ =
          ∑ a : Fin D, O a b₁ * O a b₂ := by
        rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_; simp [O, mul_comm]
      rw [← h1, U.inner_map_map, EuclideanSpace.inner_single_left]; simp [PiLp.single_apply]
  simp only [feynmanIntegrand_def]
  have hpos : ∀ u : Vext ⊕ Vint,
      Sum.elim (fun v ↦ U (z v)) (fun w ↦ U (x w)) u = U (Sum.elim z x u) := by
    rintro (v | w) <;> rfl
  have hedge : ∀ (γ : C → Fin D) (e : E), edgePropagator (G.edge e).kind D (G.edge e).weight
        (edgeSpinIndices G α γ e) (Sum.elim (fun v ↦ U (z v)) (fun w ↦ U (x w)) (G.edge e).src)
        (Sum.elim (fun v ↦ U (z v)) (fun w ↦ U (x w)) (G.edge e).dst) =
      ∑ βe : Fin (G.edge e).spin → Fin D,
        (∏ j : Fin (G.edge e).spin, O (edgeSpinIndices G α γ e j) (βe j)) *
          edgePropagator (G.edge e).kind D (G.edge e).weight βe
            (Sum.elim z x (G.edge e).src) (Sum.elim z x (G.edge e).dst) := fun γ e ↦ by
    rw [hpos, hpos, edgePropagator_linearIsometryEquiv _ U]
  simp_rw [hedge, Fintype.prod_sum]; rw [Finset.sum_comm]
  let slotEquiv : ((e : E) → Fin (G.edge e).spin → Fin D) ≃
      (I → Fin D) × (C → Fin D) × (C → Fin D) :=
    { toFun := fun B ↦
        (fun i ↦ B (G.wiring.symm (Sum.inl i)).1 (G.wiring.symm (Sum.inl i)).2,
         fun c ↦ B (G.wiring.symm (Sum.inr (c, false))).1 (G.wiring.symm (Sum.inr (c, false))).2,
         fun c ↦ B (G.wiring.symm (Sum.inr (c, true))).1 (G.wiring.symm (Sum.inr (c, true))).2)
      invFun := fun ⟨β, γ₁, γ₂⟩ e j ↦ match G.wiring ⟨e, j⟩ with
        | Sum.inl i => β i | Sum.inr (c, false) => γ₁ c | Sum.inr (c, true) => γ₂ c
      left_inv := fun B ↦ by
        funext e j; dsimp only; rcases h : G.wiring ⟨e, j⟩ with i | ⟨c, (_ | _)⟩ <;>
          exact congrArg (fun s : Σ e : E, Fin (G.edge e).spin ↦ B s.1 s.2)
            (G.wiring.symm_apply_eq.mpr h.symm)
      right_inv := fun ⟨β, γ₁, γ₂⟩ ↦ by ext <;> simp }
  rw [← slotEquiv.symm.sum_comp]; simp only [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ₁ _ ↦ ?_
  have hinner : ∀ γ₂ : C → Fin D, (∑ γ : C → Fin D, ∏ e : E,
      (∏ j : Fin (G.edge e).spin, O (edgeSpinIndices G α γ e j) (slotEquiv.symm (β, γ₁, γ₂) e j)) *
        edgePropagator (G.edge e).kind D (G.edge e).weight (slotEquiv.symm (β, γ₁, γ₂) e)
          (Sum.elim z x (G.edge e).src) (Sum.elim z x (G.edge e).dst)) =
      (if γ₁ = γ₂ then 1 else 0) * ((∏ i : I, O (α i) (β i)) * ∏ e : E,
        edgePropagator (G.edge e).kind D (G.edge e).weight (edgeSpinIndices G β γ₁ e)
          (Sum.elim z x (G.edge e).src) (Sum.elim z x (G.edge e).dst)) := fun γ₂ ↦ by
    simp_rw [Finset.prod_mul_distrib, ← Finset.sum_mul]
    have hO_prod : ∀ γ : C → Fin D, (∏ e : E, ∏ j : Fin (G.edge e).spin,
          O (edgeSpinIndices G α γ e j) (slotEquiv.symm (β, γ₁, γ₂) e j)) =
        (∏ i : I, O (α i) (β i)) * ∏ c : C, (O (γ c) (γ₁ c) * O (γ c) (γ₂ c)) := fun γ ↦ by
      rw [← Fintype.prod_sigma (fun s : Σ e : E, Fin (G.edge e).spin ↦
          O (edgeSpinIndices G α γ s.1 s.2) (slotEquiv.symm (β, γ₁, γ₂) s.1 s.2)),
        ← G.wiring.symm.prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type]; congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [edgeSpinIndices_def, slotEquiv, G.wiring.apply_symm_apply]
      · refine Finset.prod_congr rfl fun c _ ↦ ?_; rw [Fintype.prod_bool]
        simp [edgeSpinIndices_def, slotEquiv, G.wiring.apply_symm_apply, mul_comm]
    have hC_sum : (∑ γ : C → Fin D, ∏ c : C, (O (γ c) (γ₁ c) * O (γ c) (γ₂ c))) =
        ∏ c : C, (if γ₁ c = γ₂ c then (1 : ℝ) else 0) := by
      rw [← Fintype.prod_sum (fun (c : C) (a : Fin D) ↦ O a (γ₁ c) * O a (γ₂ c))]; simp_rw [horth]
    simp_rw [hO_prod, ← Finset.mul_sum, hC_sum]
    by_cases h12 : γ₁ = γ₂
    · subst h12
      have hslot : ∀ e : E, slotEquiv.symm (β, γ₁, γ₁) e = edgeSpinIndices G β γ₁ e := fun e ↦ by
        funext j; dsimp only [slotEquiv, Equiv.coe_fn_symm_mk]; rw [edgeSpinIndices_def]
        rcases h : G.wiring ⟨e, j⟩ with i | ⟨c, (_ | _)⟩ <;> rfl
      simp [hslot]
    · obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp h12
      rw [Finset.prod_eq_zero (Finset.mem_univ c₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hc₀),
        ite_eq_right_iff.mpr fun h ↦ absurd h h12, mul_zero, zero_mul, zero_mul]
  simp_rw [hinner]; rw [Finset.sum_eq_single γ₁]
  · simp [O]
  · intro γ₂ _ hne; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, zero_mul]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))

/-- Orthogonal transformation covariance of `feynmanIntegral` under any $U \in O(D)$. -/
theorem feynmanIntegral_comp_linearIsometryEquiv {Vext Vint E I C : Type*} {D : ℕ}
    [Fintype Vint] [Fintype E] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
    (G : SpinFeynmanGraph Vext Vint E I C) (z : Vext → EuclideanSpace ℝ (Fin D))
    (hint : ∀ β : I → Fin D, Integrable (feynmanIntegrand D G z β)) (α : I → Fin D) :
    feynmanIntegral D G (fun v ↦ U (z v)) α = ∑ β : I → Fin D,
      (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) * feynmanIntegral D G z β := by
  rw [feynmanIntegral_def]
  let ePi := MeasurableEquiv.piCongrRight fun _ : Vint ↦ U.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving ePi volume volume := volume_preserving_pi fun _ ↦ U.measurePreserving
  rw [← hmp.integral_comp', show (fun x : Vint → EuclideanSpace ℝ (Fin D) ↦
      feynmanIntegrand D G (fun v ↦ U (z v)) α (ePi x)) =
      fun x ↦ ∑ β : I → Fin D, (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
        feynmanIntegrand D G z β x from funext fun x ↦
      feynmanIntegrand_comp_linearIsometryEquiv U G z α x,
    MeasureTheory.integral_finsetSum Finset.univ (fun β _ ↦ (hint β).const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [integral_const_mul, feynmanIntegral_def]; ring

/-! ### Disjoint-union Fubini product factorization (`\label{sectproduct}`) -/

private def disjointUnionEdge {Vext Vint₁ Vint₂ E₁ E₂ : Type*}
    (edge₁ : E₁ → SpinEdge (Vext ⊕ Vint₁)) (edge₂ : E₂ → SpinEdge (Vext ⊕ Vint₂)) :
    E₁ ⊕ E₂ → SpinEdge (Vext ⊕ (Vint₁ ⊕ Vint₂)) := Sum.elim
  (fun e₁ ↦ let ed := edge₁ e₁; let m := Sum.elim Sum.inl (fun v ↦ Sum.inr (Sum.inl v))
    ⟨m ed.src, m ed.dst, ed.weight, ed.kind, ed.spin⟩)
  (fun e₂ ↦ let ed := edge₂ e₂; let m := Sum.elim Sum.inl (fun v ↦ Sum.inr (Sum.inr v))
    ⟨m ed.src, m ed.dst, ed.weight, ed.kind, ed.spin⟩)

private def disjointUnionWiring {Vext Vint₁ Vint₂ E₁ E₂ I₁ I₂ C₁ C₂ : Type*}
    (G₁ : SpinFeynmanGraph Vext Vint₁ E₁ I₁ C₁) (G₂ : SpinFeynmanGraph Vext Vint₂ E₂ I₂ C₂) :
    (Σ e : E₁ ⊕ E₂, Fin (disjointUnionEdge G₁.edge G₂.edge e).spin) ≃
      (I₁ ⊕ I₂) ⊕ ((C₁ ⊕ C₂) × Bool) where
  toFun := fun ⟨e, j⟩ ↦ match e with
    | Sum.inl e₁ => match G₁.wiring ⟨e₁, j⟩ with
      | Sum.inl i => Sum.inl (Sum.inl i) | Sum.inr (c, b) => Sum.inr (Sum.inl c, b)
    | Sum.inr e₂ => match G₂.wiring ⟨e₂, j⟩ with
      | Sum.inl i => Sum.inl (Sum.inr i) | Sum.inr (c, b) => Sum.inr (Sum.inr c, b)
  invFun := fun s ↦ match s with
    | Sum.inl (Sum.inl i) => let p := G₁.wiring.symm (Sum.inl i); ⟨Sum.inl p.1, p.2⟩
    | Sum.inl (Sum.inr i) => let p := G₂.wiring.symm (Sum.inl i); ⟨Sum.inr p.1, p.2⟩
    | Sum.inr (Sum.inl c, b) => let p := G₁.wiring.symm (Sum.inr (c, b)); ⟨Sum.inl p.1, p.2⟩
    | Sum.inr (Sum.inr c, b) => let p := G₂.wiring.symm (Sum.inr (c, b)); ⟨Sum.inr p.1, p.2⟩
  left_inv := fun ⟨e, j⟩ ↦ by
    rcases e with e₁ | e₂
    · rcases h : G₁.wiring ⟨e₁, j⟩ with i | ⟨c, b⟩ <;>
        · dsimp only; rw [h]; dsimp only
          have hp := G₁.wiring.symm_apply_eq.mpr h.symm
          rcases p : G₁.wiring.symm _ with ⟨e', j'⟩; rw [p] at hp; cases hp; rfl
    · rcases h : G₂.wiring ⟨e₂, j⟩ with i | ⟨c, b⟩ <;>
        · dsimp only; rw [h]; dsimp only
          have hp := G₂.wiring.symm_apply_eq.mpr h.symm
          rcases p : G₂.wiring.symm _ with ⟨e', j'⟩; rw [p] at hp; cases hp; rfl
  right_inv := by rintro ((i | i) | ⟨c | c, b⟩) <;> simp

/-- Disjoint union of two spin Feynman graphs `G₁` and `G₂` sharing `Vext` (`gft2.tex:908--914`). -/
def disjointUnionGraph {Vext Vint₁ Vint₂ E₁ E₂ I₁ I₂ C₁ C₂ : Type*}
    (G₁ : SpinFeynmanGraph Vext Vint₁ E₁ I₁ C₁) (G₂ : SpinFeynmanGraph Vext Vint₂ E₂ I₂ C₂) :
    SpinFeynmanGraph Vext (Vint₁ ⊕ Vint₂) (E₁ ⊕ E₂) (I₁ ⊕ I₂) (C₁ ⊕ C₂) :=
  ⟨disjointUnionEdge G₁.edge G₂.edge, disjointUnionWiring G₁ G₂⟩

@[simp] theorem disjointUnionGraph_edge_inl {Vext Vint₁ Vint₂ E₁ E₂ I₁ I₂ C₁ C₂ : Type*}
    (G₁ : SpinFeynmanGraph Vext Vint₁ E₁ I₁ C₁) (G₂ : SpinFeynmanGraph Vext Vint₂ E₂ I₂ C₂)
    (e₁ : E₁) : (disjointUnionGraph G₁ G₂).edge (Sum.inl e₁) =
      ⟨Sum.elim Sum.inl (fun v ↦ Sum.inr (Sum.inl v)) (G₁.edge e₁).src,
       Sum.elim Sum.inl (fun v ↦ Sum.inr (Sum.inl v)) (G₁.edge e₁).dst,
       (G₁.edge e₁).weight, (G₁.edge e₁).kind, (G₁.edge e₁).spin⟩ := by
  unfold disjointUnionGraph disjointUnionEdge; rfl
@[simp] theorem disjointUnionGraph_edge_inr {Vext Vint₁ Vint₂ E₁ E₂ I₁ I₂ C₁ C₂ : Type*}
    (G₁ : SpinFeynmanGraph Vext Vint₁ E₁ I₁ C₁) (G₂ : SpinFeynmanGraph Vext Vint₂ E₂ I₂ C₂)
    (e₂ : E₂) : (disjointUnionGraph G₁ G₂).edge (Sum.inr e₂) =
      ⟨Sum.elim Sum.inl (fun v ↦ Sum.inr (Sum.inr v)) (G₂.edge e₂).src,
       Sum.elim Sum.inl (fun v ↦ Sum.inr (Sum.inr v)) (G₂.edge e₂).dst,
       (G₂.edge e₂).weight, (G₂.edge e₂).kind, (G₂.edge e₂).spin⟩ := by
  unfold disjointUnionGraph disjointUnionEdge; rfl

theorem disjointUnionGraph_spin_inl {Vext Vint₁ Vint₂ E₁ E₂ I₁ I₂ C₁ C₂ : Type*}
    (G₁ : SpinFeynmanGraph Vext Vint₁ E₁ I₁ C₁) (G₂ : SpinFeynmanGraph Vext Vint₂ E₂ I₂ C₂)
    (e₁ : E₁) : ((disjointUnionGraph G₁ G₂).edge (Sum.inl e₁)).spin = (G₁.edge e₁).spin := by
  rw [disjointUnionGraph_edge_inl]

theorem disjointUnionGraph_spin_inr {Vext Vint₁ Vint₂ E₁ E₂ I₁ I₂ C₁ C₂ : Type*}
    (G₁ : SpinFeynmanGraph Vext Vint₁ E₁ I₁ C₁) (G₂ : SpinFeynmanGraph Vext Vint₂ E₂ I₂ C₂)
    (e₂ : E₂) : ((disjointUnionGraph G₁ G₂).edge (Sum.inr e₂)).spin = (G₂.edge e₂).spin := by
  rw [disjointUnionGraph_edge_inr]

theorem disjointUnionGraph_wiring_inl {Vext Vint₁ Vint₂ E₁ E₂ I₁ I₂ C₁ C₂ : Type*}
    (G₁ : SpinFeynmanGraph Vext Vint₁ E₁ I₁ C₁) (G₂ : SpinFeynmanGraph Vext Vint₂ E₂ I₂ C₂)
    (e₁ : E₁) (j : Fin ((disjointUnionGraph G₁ G₂).edge (Sum.inl e₁)).spin) :
    (disjointUnionGraph G₁ G₂).wiring ⟨Sum.inl e₁, j⟩ =
      match G₁.wiring ⟨e₁, j.cast (disjointUnionGraph_spin_inl G₁ G₂ e₁)⟩ with
      | Sum.inl i => Sum.inl (Sum.inl i)
      | Sum.inr (c, b) => Sum.inr (Sum.inl c, b) := by
  unfold disjointUnionGraph disjointUnionWiring; rfl

theorem disjointUnionGraph_wiring_inr {Vext Vint₁ Vint₂ E₁ E₂ I₁ I₂ C₁ C₂ : Type*}
    (G₁ : SpinFeynmanGraph Vext Vint₁ E₁ I₁ C₁) (G₂ : SpinFeynmanGraph Vext Vint₂ E₂ I₂ C₂)
    (e₂ : E₂) (j : Fin ((disjointUnionGraph G₁ G₂).edge (Sum.inr e₂)).spin) :
    (disjointUnionGraph G₁ G₂).wiring ⟨Sum.inr e₂, j⟩ =
      match G₂.wiring ⟨e₂, j.cast (disjointUnionGraph_spin_inr G₁ G₂ e₂)⟩ with
      | Sum.inl i => Sum.inl (Sum.inr i)
      | Sum.inr (c, b) => Sum.inr (Sum.inr c, b) := by
  unfold disjointUnionGraph disjointUnionWiring; rfl

/-- Additivity of superficial scaling weight under disjoint union. -/
theorem scalingWeight_disjointUnionGraph {Vext Vint₁ Vint₂ E₁ E₂ I₁ I₂ C₁ C₂ : Type*}
    (D : ℕ) [Fintype Vint₁] [Fintype Vint₂] [Fintype E₁] [Fintype E₂]
    (G₁ : SpinFeynmanGraph Vext Vint₁ E₁ I₁ C₁) (G₂ : SpinFeynmanGraph Vext Vint₂ E₂ I₂ C₂) :
    scalingWeight D (disjointUnionGraph G₁ G₂) = scalingWeight D G₁ + scalingWeight D G₂ := by
  simp only [scalingWeight_def, Fintype.sum_sum_type, Fintype.card_sum, Nat.cast_add,
    disjointUnionGraph_edge_inl, disjointUnionGraph_edge_inr]; ring

/-- Pointwise integrand factorization under disjoint union (`gft2.tex:908--914`). -/
theorem feynmanIntegrand_disjointUnionGraph {Vext Vint₁ Vint₂ E₁ E₂ I₁ I₂ C₁ C₂ : Type*}
    (D : ℕ) [Fintype E₁] [Fintype E₂] [Fintype C₁] [DecidableEq C₁]
    [Fintype C₂] [DecidableEq C₂] (G₁ : SpinFeynmanGraph Vext Vint₁ E₁ I₁ C₁)
    (G₂ : SpinFeynmanGraph Vext Vint₂ E₂ I₂ C₂) (z : Vext → EuclideanSpace ℝ (Fin D))
    (α₁ : I₁ → Fin D) (α₂ : I₂ → Fin D) (x : Vint₁ ⊕ Vint₂ → EuclideanSpace ℝ (Fin D)) :
    feynmanIntegrand D (disjointUnionGraph G₁ G₂) z (Sum.elim α₁ α₂) x =
      feynmanIntegrand D G₁ z α₁ (fun v ↦ x (Sum.inl v)) *
        feynmanIntegrand D G₂ z α₂ (fun v ↦ x (Sum.inr v)) := by
  classical
  let eC := Equiv.sumArrowEquivProdArrow C₁ C₂ (Fin D)
  rw [feynmanIntegrand_def, feynmanIntegrand_def, feynmanIntegrand_def, Finset.sum_mul_sum,
    ← eC.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun γ₁ _ ↦ Finset.sum_congr rfl fun γ₂ _ ↦ ?_
  have heC : eC.symm (γ₁, γ₂) = Sum.elim γ₁ γ₂ := rfl
  rw [heC, Fintype.prod_sum_type]; congr 1 <;> refine Finset.prod_congr rfl fun e _ ↦ ?_
  · have hpos : ∀ u : Vext ⊕ Vint₁, Sum.elim z x
        (Sum.elim Sum.inl (fun v ↦ Sum.inr (Sum.inl v)) u) =
          Sum.elim z (fun v ↦ x (Sum.inl v)) u := by rintro (v | w) <;> rfl
    have hsp : edgeSpinIndices (disjointUnionGraph G₁ G₂) (Sum.elim α₁ α₂) (Sum.elim γ₁ γ₂)
        (Sum.inl e) = edgeSpinIndices G₁ α₁ γ₁ e := by
      funext j; dsimp only [edgeSpinIndices, disjointUnionGraph, disjointUnionWiring]
      rcases h : G₁.wiring ⟨e, j⟩ with i | ⟨c, b⟩ <;> simp [h]
    change edgePropagator (G₁.edge e).kind D (G₁.edge e).weight
      (edgeSpinIndices (disjointUnionGraph G₁ G₂) (Sum.elim α₁ α₂) (Sum.elim γ₁ γ₂) (Sum.inl e))
      (Sum.elim z x (Sum.elim Sum.inl (fun v ↦ Sum.inr (Sum.inl v)) (G₁.edge e).src))
      (Sum.elim z x (Sum.elim Sum.inl (fun v ↦ Sum.inr (Sum.inl v)) (G₁.edge e).dst)) = _
    rw [hpos, hpos, hsp]; rfl
  · have hpos : ∀ u : Vext ⊕ Vint₂, Sum.elim z x
        (Sum.elim Sum.inl (fun v ↦ Sum.inr (Sum.inr v)) u) =
          Sum.elim z (fun v ↦ x (Sum.inr v)) u := by rintro (v | w) <;> rfl
    have hsp : edgeSpinIndices (disjointUnionGraph G₁ G₂) (Sum.elim α₁ α₂) (Sum.elim γ₁ γ₂)
        (Sum.inr e) = edgeSpinIndices G₂ α₂ γ₂ e := by
      funext j; dsimp only [edgeSpinIndices, disjointUnionGraph, disjointUnionWiring]
      rcases h : G₂.wiring ⟨e, j⟩ with i | ⟨c, b⟩ <;> simp [h]
    change edgePropagator (G₂.edge e).kind D (G₂.edge e).weight
      (edgeSpinIndices (disjointUnionGraph G₁ G₂) (Sum.elim α₁ α₂) (Sum.elim γ₁ γ₂) (Sum.inr e))
      (Sum.elim z x (Sum.elim Sum.inl (fun v ↦ Sum.inr (Sum.inr v)) (G₂.edge e).src))
      (Sum.elim z x (Sum.elim Sum.inl (fun v ↦ Sum.inr (Sum.inr v)) (G₂.edge e).dst)) = _
    rw [hpos, hpos, hsp]; rfl

/-- Fubini factorization (`gft2.tex:908--914`): `A_{disjointUnionGraph G₁ G₂} = A_{G₁} * A_{G₂}`. -/
theorem feynmanIntegral_disjointUnionGraph {Vext Vint₁ Vint₂ E₁ E₂ I₁ I₂ C₁ C₂ : Type*}
    (D : ℕ) [Fintype Vint₁] [Fintype Vint₂] [Fintype E₁] [Fintype E₂]
    [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]
    (G₁ : SpinFeynmanGraph Vext Vint₁ E₁ I₁ C₁) (G₂ : SpinFeynmanGraph Vext Vint₂ E₂ I₂ C₂)
    (z : Vext → EuclideanSpace ℝ (Fin D)) (α₁ : I₁ → Fin D) (α₂ : I₂ → Fin D) :
    feynmanIntegral D (disjointUnionGraph G₁ G₂) z (Sum.elim α₁ α₂) =
      feynmanIntegral D G₁ z α₁ * feynmanIntegral D G₂ z α₂ := by
  rw [feynmanIntegral_def, feynmanIntegral_def, feynmanIntegral_def]
  have hpi : (Real.pi : ℝ) ^ (-(D : ℝ) / 2 * (Fintype.card (Vint₁ ⊕ Vint₂) : ℝ)) =
      (Real.pi : ℝ) ^ (-(D : ℝ) / 2 * (Fintype.card Vint₁ : ℝ)) *
        (Real.pi : ℝ) ^ (-(D : ℝ) / 2 * (Fintype.card Vint₂ : ℝ)) := by
    rw [Fintype.card_sum, Nat.cast_add, mul_add, Real.rpow_add Real.pi_pos]
  let eSum := MeasurableEquiv.sumPiEquivProdPi (fun _ : Vint₁ ⊕ Vint₂ ↦ EuclideanSpace ℝ (Fin D))
  have hmp : MeasurePreserving eSum volume volume := by
    simpa [Measure.volume_eq_prod] using
      volume_measurePreserving_sumPiEquivProdPi (fun _ : Vint₁ ⊕ Vint₂ ↦ EuclideanSpace ℝ (Fin D))
  have hint_eq : (∫ x : Vint₁ ⊕ Vint₂ → EuclideanSpace ℝ (Fin D),
        feynmanIntegrand D (disjointUnionGraph G₁ G₂) z (Sum.elim α₁ α₂) x) =
      (∫ x₁ : Vint₁ → EuclideanSpace ℝ (Fin D), feynmanIntegrand D G₁ z α₁ x₁) *
        (∫ x₂ : Vint₂ → EuclideanSpace ℝ (Fin D), feynmanIntegrand D G₂ z α₂ x₂) := by
    rw [← hmp.symm.integral_comp', show (fun p : (Vint₁ → EuclideanSpace ℝ (Fin D)) ×
        (Vint₂ → EuclideanSpace ℝ (Fin D)) ↦ feynmanIntegrand D (disjointUnionGraph G₁ G₂) z
        (Sum.elim α₁ α₂) (eSum.symm p)) = fun p ↦ feynmanIntegrand D G₁ z α₁ p.1 *
        feynmanIntegrand D G₂ z α₂ p.2 from by
          ext ⟨x₁, x₂⟩; rw [feynmanIntegrand_disjointUnionGraph]; rfl]
    exact MeasureTheory.integral_prod_mul (feynmanIntegrand D G₁ z α₁) (feynmanIntegrand D G₂ z α₂)
  rw [hpi, hint_eq]; ring
end Papers.arxiv_2504_05850
end
