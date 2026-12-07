module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Övgün, Mohsen Fathi, "Shedding Light on
   Gravity: Black Hole Shadows and Lensing Signatures in Lorentz Gauge Theory", arXiv:2504.04331
   (v2), https://arxiv.org/abs/2504.04331, DOI: https://doi.org/10.1016/j.nuclphysb.2025.117063.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import Papers.arxiv_2504_04331.DiagMetric
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Signature, Curvature Tensor, Scalar Curvature, and Kretschmann Invariant for Diagonal Metrics

Inertia signature classification (`IsLorentzianMetric 3`), coordinate Riemann tensor `diagRiem`,
Ricci tensor, scalar curvature (including `WithMetric`), and the basis-free Kretschmann scalar
`kretschmannScalar` for smooth diagonal metrics on `Opens (EuclideanSpace ℝ (Fin n))`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti TauCeti.Manifold
open TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Topology InnerProductSpace

noncomputable section

namespace Papers.arxiv_2504_04331

section SignatureAndLorentzian

variable {n : ℕ}

/-- Pointwise inertia signature `(sigPos, sigNeg)` of a smooth nondegenerate diagonal metric. -/
theorem diagMetric_signature (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U) (hnz : ∀ i, ∀ x ∈ U, d i x ≠ 0) (x : U) :
    (diagMetric U d hd hnz).signature x =
      (Fintype.card {i : Fin n // 0 < d i x.1}, Fintype.card {i : Fin n // d i x.1 < 0}) := by
  let g := diagMetric U d hd hnz
  let B := (g x).toBilinForm
  let Q := B.toQuadraticMap
  have hortho_pos : B.iIsOrtho (fun p : {i : Fin n // 0 < d i x.1} ↦ coordVec U p.1 x) := by
    rw [LinearMap.BilinForm.iIsOrtho_def]
    intro a b hab
    change g x (coordVec U a.1 x) (coordVec U b.1 x) = 0
    rw [diagMetric_coordVec, ite_eq_right_iff.mpr (fun h ↦ absurd (Subtype.ext h) hab)]
  have hortho_neg : B.iIsOrtho (fun p : {i : Fin n // d i x.1 < 0} ↦ coordVec U p.1 x) := by
    rw [LinearMap.BilinForm.iIsOrtho_def]
    intro a b hab
    change g x (coordVec U a.1 x) (coordVec U b.1 x) = 0
    rw [diagMetric_coordVec, ite_eq_right_iff.mpr (fun h ↦ absurd (Subtype.ext h) hab)]
  have hpos_le : Fintype.card {i : Fin n // 0 < d i x.1} ≤ sigPos Q := by
    refine LinearMap.BilinForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho B hortho_pos ?_
    intro p
    change 0 < B (coordVec U p.1 x) (coordVec U p.1 x)
    rw [ContinuousLinearMap.toBilinForm_apply]
    change 0 < g x (coordVec U p.1 x) (coordVec U p.1 x)
    rw [diagMetric_coordVec, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact p.2
  have hneg_le : Fintype.card {i : Fin n // d i x.1 < 0} ≤ sigNeg Q := by
    refine LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho B hortho_neg ?_
    intro p
    change B (coordVec U p.1 x) (coordVec U p.1 x) < 0
    rw [ContinuousLinearMap.toBilinForm_apply]
    change g x (coordVec U p.1 x) (coordVec U p.1 x) < 0
    rw [diagMetric_coordVec, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact p.2
  have hsum_card : Fintype.card {i : Fin n // 0 < d i x.1} +
      Fintype.card {i : Fin n // d i x.1 < 0} = n := by
    classical
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ 0 < d i x.1)
        (Finset.univ.filter fun i : Fin n ↦ d i x.1 < 0) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      linarith
    have hunion : (Finset.univ.filter fun i : Fin n ↦ 0 < d i x.1) ∪
        (Finset.univ.filter fun i : Fin n ↦ d i x.1 < 0) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_gt_of_ne (hnz i x.1 x.2).symm
    rw [Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_union_of_disjoint hdisj,
      hunion, Finset.card_univ, Fintype.card_fin]
  have hndQ : Q.Nondegenerate :=
    (g.nondegenerate x).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (g.symm x))
  have hsum_sig := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hndQ
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) = n := by
    rw [(openTangentEquiv x).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  rw [hdim] at hsum_sig
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst]
    change sigPos Q = _
    omega
  · rw [ContMDiffNondegenerateMetric.signature_snd]
    change sigNeg Q = _
    omega

/-- A 4D diagonal metric with `d 0 < 0` and `0 < d 1, d 2, d 3` is a Lorentzian metric of
signature `(3, 1)`. -/
theorem diagMetric_isLorentzianMetric (U : Opens (EuclideanSpace ℝ (Fin 4)))
    (d : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U)
    (hd0 : ∀ x ∈ U, d 0 x < 0) (hdi : ∀ i : Fin 4, i ≠ 0 → ∀ x ∈ U, 0 < d i x) :
    TauCeti.Manifold.IsLorentzianMetric 3
      (diagMetric U d hd fun i x hx ↦ by
        rcases eq_or_ne i 0 with rfl | hi
        · exact (hd0 x hx).ne
        · exact (hdi i hi x hx).ne') := by
  rw [TauCeti.Manifold.isLorentzianMetric_iff]
  intro x
  rw [diagMetric_signature]
  have hpos_eq : {i : Fin 4 // 0 < d i x.1} ≃ Fin 3 :=
    { toFun := fun i ↦ ⟨i.1.1 - 1, by
        have h0 : i.1 ≠ 0 := fun h ↦ by linarith [hd0 x.1 x.2, h ▸ i.2]
        omega⟩
      invFun := fun j ↦ ⟨j.succ, hdi j.succ (Fin.succ_ne_zero j) x.1 x.2⟩
      left_inv := fun i ↦ Subtype.ext <| by
        ext
        have h0 : i.1 ≠ 0 := fun h ↦ by linarith [hd0 x.1 x.2, h ▸ i.2]
        have : (i.1 : ℕ) ≠ 0 := fun h ↦ h0 (Fin.ext h)
        simp only [Fin.val_succ]
        omega
      right_inv := fun j ↦ by
        ext
        simp }
  have hneg_eq : {i : Fin 4 // d i x.1 < 0} ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨0, hd0 x.1 x.2⟩
      left_inv := fun i ↦ Subtype.ext <| by
        by_contra h0
        linarith [hdi i.1 (Ne.symm h0) x.1 x.2, i.2]
      right_inv := fun j ↦ by fin_cases j; rfl }
  rw [Fintype.card_congr hpos_eq, Fintype.card_congr hneg_eq, Fintype.card_fin, Fintype.card_fin]

end SignatureAndLorentzian

section CurvatureAndScalar

variable {n : ℕ}

/-- Coordinate Riemann tensor components `R^m_{c a b}` corresponding to the `(1, 3)` tensor
`(R(∂_a, ∂_b) ∂_c)^m` in the convention `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_{[X, Y]} Z`. -/
def diagRiem (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (m c a b : Fin n) : ℝ :=
  fderiv ℝ (fun y ↦ diagChristoffel d y m c b) x (coordBasis n a) -
    fderiv ℝ (fun y ↦ diagChristoffel d y m c a) x (coordBasis n b) +
    ∑ l : Fin n, (diagChristoffel d x l c b * diagChristoffel d x m l a -
      diagChristoffel d x l c a * diagChristoffel d x m l b)

theorem diagRiem_def (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (m c a b : Fin n) :
    diagRiem d x m c a b =
      fderiv ℝ (fun y ↦ diagChristoffel d y m c b) x (coordBasis n a) -
        fderiv ℝ (fun y ↦ diagChristoffel d y m c a) x (coordBasis n b) +
        ∑ l : Fin n, (diagChristoffel d x l c b * diagChristoffel d x m l a -
          diagChristoffel d x l c a * diagChristoffel d x m l b) := by rfl

private lemma contDiffOn_diagChristoffel {U : Opens (EuclideanSpace ℝ (Fin n))}
    {d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U) (hnz : ∀ i, ∀ x ∈ U, d i x ≠ 0)
    (k i j : Fin n) :
    ContDiffOn ℝ ∞ (fun y ↦ diagChristoffel d y k i j) U := by
  have hfderiv (p q : Fin n) :
      ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ (d p) y (coordBasis n q)) U :=
    (((contDiffOn_infty_iff_fderiv_of_isOpen U.isOpen).1 (hd p)).2).clm_apply contDiffOn_const
  have hterm1 : ContDiffOn ℝ ∞ (fun y ↦ if j = k then fderiv ℝ (d k) y (coordBasis n i) else 0)
      U := by
    by_cases hjk : j = k
    · exact (hfderiv k i).congr fun y _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hjk h
    · exact contDiffOn_const.congr fun y _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hjk
  have hterm2 : ContDiffOn ℝ ∞ (fun y ↦ if i = k then fderiv ℝ (d k) y (coordBasis n j) else 0)
      U := by
    by_cases hik : i = k
    · exact (hfderiv k j).congr fun y _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hik h
    · exact contDiffOn_const.congr fun y _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hik
  have hterm3 : ContDiffOn ℝ ∞ (fun y ↦ if i = j then fderiv ℝ (d i) y (coordBasis n k) else 0)
      U := by
    by_cases hij : i = j
    · exact (hfderiv i k).congr fun y _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hij h
    · exact contDiffOn_const.congr fun y _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hij
  simp_rw [diagChristoffel_def]
  exact ((hterm1.add hterm2).sub hterm3).div (contDiffOn_const.mul (hd k))
    fun y hy ↦ mul_ne_zero two_ne_zero (hnz k y hy)

private lemma diagMetric_cov_cov_coordVec (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U) (hnz : ∀ i, ∀ x ∈ U, d i x ≠ 0)
    {cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      (fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)}
    (hcov : (diagMetric U d hd hnz).IsLeviCivitaConnection cov)
    (x : U) (p q r : Fin n) :
    cov (fun y : U ↦ cov (coordVec U p) y (coordVec U q y)) x (coordVec U r x) =
      ∑ m : Fin n, (fderiv ℝ (fun y ↦ diagChristoffel d y m p q) x.1 (coordBasis n r) +
        ∑ l : Fin n, diagChristoffel d x.1 l p q * diagChristoffel d x.1 m l r) •
        coordVec U m x := by
  let g := diagMetric U d hd hnz
  have huniq (a b : Fin n) (y : U) :
      cov (coordVec U a) y (coordVec U b y) =
        ∑ l : Fin n, diagChristoffel d y.1 l a b • coordVec U l y := by
    rw [hcov.uniqueness g.isLeviCivitaConnection_leviCivitaConnection
      ((coordVec_contMDiff U a).mdifferentiable (by simp) y), diagMetric_leviCivita_coordVec]
    simp_rw [diagChristoffel_symm]
  have heq : (fun y : U ↦ cov (coordVec U p) y (coordVec U q y)) =
      ∑ l : Fin n, (fun y : U ↦ diagChristoffel d y.1 l p q) • coordVec U l := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply', huniq p q y]
  have hΓ_cmd (l : Fin n) :
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞
        (fun y : U ↦ diagChristoffel d y.1 l p q) := fun y₀ ↦
    ((contDiffOn_diagChristoffel hd hnz l p q).contDiffAt (U.isOpen.mem_nhds y₀.2)).contMDiffAt
      |>.comp y₀ contMDiff_subtype_val.contMDiffAt
  have hsum_der :
      cov (∑ l : Fin n, (fun y : U ↦ diagChristoffel d y.1 l p q) • coordVec U l) x =
        ∑ l : Fin n, cov ((fun y : U ↦ diagChristoffel d y.1 l p q) • coordVec U l) x :=
    TauCeti.Manifold.covariantDerivative_sum cov.isCovariantDerivativeOnUniv (mem_univ x)
      fun l _ ↦ ((hΓ_cmd l).smul_section (coordVec_contMDiff U l)).mdifferentiable (by simp) x
  rw [heq, hsum_der, sum_apply]
  have hsingle (l : Fin n) :
      cov ((fun y : U ↦ diagChristoffel d y.1 l p q) • coordVec U l) x (coordVec U r x) =
        fderiv ℝ (fun y ↦ diagChristoffel d y l p q) x.1 (coordBasis n r) • coordVec U l x +
          diagChristoffel d x.1 l p q •
            ∑ m : Fin n, diagChristoffel d x.1 m l r • coordVec U m x := by
    rw [cov.isCovariantDerivativeOnUniv.leibniz
      ((coordVec_contMDiff U l).mdifferentiable (by simp) x)
      ((hΓ_cmd l).mdifferentiable (by simp) x),
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, huniq l r x]
    have hd_Γ : DifferentiableAt ℝ (fun y ↦ diagChristoffel d y l p q) x.1 :=
      ((contDiffOn_diagChristoffel hd hnz l p q).contDiffAt (U.isOpen.mem_nhds x.2))
        |>.differentiableAt (by simp)
    rw [mvfderiv_comp_subtypeVal hd_Γ, openTangentEquiv_coordVec, add_comm]
  simp_rw [hsingle, Finset.sum_add_distrib]
  have hswap : (∑ l : Fin n, diagChristoffel d x.1 l p q •
      ∑ m : Fin n, diagChristoffel d x.1 m l r • coordVec U m x) =
      ∑ m : Fin n, (∑ l : Fin n, diagChristoffel d x.1 l p q * diagChristoffel d x.1 m l r) •
        coordVec U m x := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [add_smul]

/-- Coordinate formula for the `(1, 3)` curvature tensor of a diagonal metric. -/
theorem diagMetric_curvatureTensor_coordVec (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U) (hnz : ∀ i, ∀ x ∈ U, d i x ≠ 0)
    {cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      (fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : (diagMetric U d hd hnz).IsLeviCivitaConnection cov)
    (x : U) (a b c : Fin n) :
    cov.curvatureTensor x (coordVec U a x) (coordVec U b x) (coordVec U c x) =
      ∑ m : Fin n, diagRiem d x.1 m c a b • coordVec U m x := by
  rw [cov.curvatureTensor_apply x (coordVec_contMDiff U a) (coordVec_contMDiff U b)
      (coordVec_contMDiff U c),
    cov.curvatureOperator_apply, mlieBracket_coordVec, map_zero, sub_zero,
    diagMetric_cov_cov_coordVec U d hd hnz hcov x c b a,
    diagMetric_cov_cov_coordVec U d hd hnz hcov x c a b,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← sub_smul, diagRiem_def]
  congr 1
  simp_rw [Finset.sum_sub_distrib]
  ring

/-- Coordinate formula for the Ricci tensor of a diagonal metric:
`Ric(∂_b, ∂_c) = ∑ a, R^a_{c a b}`. -/
theorem diagMetric_ricciTensor_coordVec (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U) (hnz : ∀ i, ∀ x ∈ U, d i x ≠ 0)
    {cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      (fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : (diagMetric U d hd hnz).IsLeviCivitaConnection cov)
    (x : U) (b c : Fin n) :
    cov.ricciTensor x (coordVec U b x) (coordVec U c x) =
      ∑ a : Fin n, diagRiem d x.1 a c a b := by
  rw [cov.ricciTensor_eq_sum x (openCoordBasis x)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [openCoordBasis_apply, diagMetric_curvatureTensor_coordVec U d hd hnz hcov x a b c,
    openCoordBasis_repr_apply, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [map_smul, PiLp.smul_apply, smul_eq_mul, openTangentEquiv_coordVec, coordBasis_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Coordinate formula for the scalar curvature of a diagonal metric:
`R = ∑ b, (d b x)⁻¹ * ∑ a, R^a_{b a b}`. -/
theorem diagMetric_scalarCurvature (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U) (hnz : ∀ i, ∀ x ∈ U, d i x ≠ 0)
    {cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      (fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : (diagMetric U d hd hnz).IsLeviCivitaConnection cov) (x : U) :
    (diagMetric U d hd hnz).scalarCurvature cov x =
      ∑ b : Fin n, (d b x.1)⁻¹ * ∑ a : Fin n, diagRiem d x.1 a b a b := by
  let g := diagMetric U d hd hnz
  rw [g.scalarCurvature_def,
    LinearMap.BilinForm.metricTrace_eq_sum_of_dual (g.symm x) (g.nondegenerate x)
      (cov.ricciTensor x) (openCoordBasis x) (fun i ↦ (d i x.1)⁻¹ • coordVec U i x) ?_]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [openCoordBasis_apply, map_smul, smul_eq_mul,
      diagMetric_ricciTensor_coordVec U d hd hnz hcov x b b]
  · intro i j
    rw [openCoordBasis_apply, map_smul, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply, diagMetric_coordVec]
    by_cases hij : i = j
    · subst hij; simp [hnz i x.1 x.2]
    · simp [hij]

/-- The Riemannian scalar curvature of `diagRiemannianMetric` agrees with
`diagMetric_scalarCurvature`. -/
theorem diagRiemannianMetric_scalarCurvature (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U) (hpos : ∀ i, ∀ x ∈ U, 0 < d i x) (x : U) :
    (diagRiemannianMetric U d hd hpos).scalarCurvature x =
      ∑ b : Fin n, (d b x.1)⁻¹ * ∑ a : Fin n, diagRiem d x.1 a b a b := by
  let gm := diagRiemannianMetric U d hd hpos
  let g := diagMetric U d hd (fun i y hy ↦ (hpos i y hy).ne')
  let _ : RiemannianBundle (fun y : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y) :=
    ⟨gm.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (EuclideanSpace ℝ (Fin n))
      (fun y : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y) :=
    Bundle.instIsContMDiffRiemannianBundle gm
  let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) U
  have hg_inner : ∀ y (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y),
      g y u v = inner ℝ u v := fun y u v ↦ by
    change diagMetric U d hd _ y u v = gm.inner y u v
    rw [← Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
      diagRiemannianMetric_toNondegenerateMetric]
  have hcov : g.IsLeviCivitaConnection cov :=
    (TauCeti.Manifold.ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner
      hg_inner).mpr (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection _)
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)
  have hb_inner : ∀ i j, g x (b i) (b j) = if i = j then (1 : ℝ) else 0 := fun i j ↦ by
    rw [hg_inner]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), real_inner_self_eq_norm_sq,
        b.orthonormal.1 i, one_pow]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), b.orthonormal.2 hij]
  have hsum : cov.scalarCurvature x =
      ∑ i, (1 : ℝ) * cov.ricciTensor x (b.toBasis i) (b.toBasis i) := by
    rw [cov.scalarCurvature_eq_sum x b]
    simp [one_mul]
  rw [Bundle.ContMDiffRiemannianMetric.scalarCurvature_def]
  change cov.scalarCurvature x = _
  rw [hsum, ← g.scalarCurvature_eq_sum_pseudoOrthonormal cov x b.toBasis (fun _ ↦ 1)
    (fun _ ↦ by norm_num) hb_inner]
  exact diagMetric_scalarCurvature U d hd _ hcov x

/-- On `TauCeti.WithMetric (diagRiemannianMetric ...)`, the installed Riemannian scalar curvature
agrees with the coordinate formula. -/
theorem withMetric_diagRiemannianMetric_scalarCurvature (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U) (hpos : ∀ i, ∀ x ∈ U, 0 < d i x)
    [T2Space (TauCeti.WithMetric (diagRiemannianMetric U d hd hpos))]
    (y : TauCeti.WithMetric (diagRiemannianMetric U d hd hpos)) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (TauCeti.WithMetric (diagRiemannianMetric U d hd hpos))).scalarCurvature y =
      ∑ b : Fin n, (d b y.ofWithMetric.1)⁻¹ * ∑ a : Fin n, diagRiem d y.ofWithMetric.1 a b a b := by
  let gm := diagRiemannianMetric U d hd hpos
  let _ : RiemannianBundle (fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
    ⟨gm.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (EuclideanSpace ℝ (Fin n))
      (fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
    Bundle.instIsContMDiffRiemannianBundle gm
  have hiso : IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (WithMetric.ofWithMetric : WithMetric gm → U) :=
    { contMDiff := WithMetric.contMDiff_ofWithMetric
      isInvertible_mfderiv := fun z ↦ by
        rw [WithMetric.mfderiv_ofWithMetric]
        exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
      inner_mfderiv := fun z u v ↦ (WithMetric.inner_def z u v).symm }
  rw [← hiso.scalarCurvature_map y,
    ← Bundle.ContMDiffRiemannianMetric.scalarCurvature_eq_scalarCurvature_leviCivitaConnection
      gm rfl y.ofWithMetric]
  exact diagRiemannianMetric_scalarCurvature U d hd hpos y.ofWithMetric

end CurvatureAndScalar

section KretschmannScalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Inner-most bilinear form `(c, c') ↦ g(R(a, b)c, R(a', b')c')` used to contract the
Kretschmann scalar. -/
def kretschmannB3 (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) (a a' b b' : TangentSpace I x) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ
    (fun c c' ↦ g x (cov.curvatureTensor x a b c) (cov.curvatureTensor x a' b' c'))
    (fun c₁ c₂ c' ↦ by simp only [map_add, add_apply])
    (fun s c c' ↦ by simp only [map_smul, smul_apply])
    (fun c c₁' c₂' ↦ by simp only [map_add])
    (fun s c c' ↦ by simp only [map_smul])

@[simp]
theorem kretschmannB3_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) (a a' b b' c c' : TangentSpace I x) :
    kretschmannB3 g cov x a a' b b' c c' =
      g x (cov.curvatureTensor x a b c) (cov.curvatureTensor x a' b' c') := by rfl

/-- Middle bilinear form tracing `(c, c')` in `kretschmannB3`. -/
def kretschmannB2 (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) (a a' : TangentSpace I x) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ
    (fun b b' ↦ (g x).toBilinForm.metricTrace (g.nondegenerate x) (kretschmannB3 g cov x a a' b b'))
    (fun b₁ b₂ b' ↦ by
      have h : kretschmannB3 g cov x a a' (b₁ + b₂) b' =
          kretschmannB3 g cov x a a' b₁ b' + kretschmannB3 g cov x a a' b₂ b' := by
        ext c c'
        simp [kretschmannB3_apply]
      rw [h, LinearMap.BilinForm.metricTrace_add])
    (fun s b b' ↦ by
      have h : kretschmannB3 g cov x a a' (s • b) b' =
          s • kretschmannB3 g cov x a a' b b' := by
        ext c c'
        simp [kretschmannB3_apply]
      rw [h, LinearMap.BilinForm.metricTrace_smul, smul_eq_mul])
    (fun b b₁' b₂' ↦ by
      have h : kretschmannB3 g cov x a a' b (b₁' + b₂') =
          kretschmannB3 g cov x a a' b b₁' + kretschmannB3 g cov x a a' b b₂' := by
        ext c c'
        simp [kretschmannB3_apply]
      rw [h, LinearMap.BilinForm.metricTrace_add])
    (fun s b b' ↦ by
      have h : kretschmannB3 g cov x a a' b (s • b') =
          s • kretschmannB3 g cov x a a' b b' := by
        ext c c'
        simp [kretschmannB3_apply]
      rw [h, LinearMap.BilinForm.metricTrace_smul, smul_eq_mul])

@[simp]
theorem kretschmannB2_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) (a a' b b' : TangentSpace I x) :
    kretschmannB2 g cov x a a' b b' =
      (g x).toBilinForm.metricTrace (g.nondegenerate x) (kretschmannB3 g cov x a a' b b') := by
  rfl

/-- Outer bilinear form tracing `(b, b')` in `kretschmannB2`. -/
def kretschmannB1 (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ
    (fun a a' ↦ (g x).toBilinForm.metricTrace (g.nondegenerate x) (kretschmannB2 g cov x a a'))
    (fun a₁ a₂ a' ↦ by
      have h : kretschmannB2 g cov x (a₁ + a₂) a' =
          kretschmannB2 g cov x a₁ a' + kretschmannB2 g cov x a₂ a' := by
        ext b b'
        have h3 : kretschmannB3 g cov x (a₁ + a₂) a' b b' =
            kretschmannB3 g cov x a₁ a' b b' + kretschmannB3 g cov x a₂ a' b b' := by
          ext c c'
          simp [kretschmannB3_apply]
        simp [kretschmannB2_apply, h3]
      rw [h, LinearMap.BilinForm.metricTrace_add])
    (fun s a a' ↦ by
      have h : kretschmannB2 g cov x (s • a) a' = s • kretschmannB2 g cov x a a' := by
        ext b b'
        have h3 : kretschmannB3 g cov x (s • a) a' b b' = s • kretschmannB3 g cov x a a' b b' := by
          ext c c'
          simp [kretschmannB3_apply]
        simp [kretschmannB2_apply, h3]
      rw [h, LinearMap.BilinForm.metricTrace_smul, smul_eq_mul])
    (fun a a₁' a₂' ↦ by
      have h : kretschmannB2 g cov x a (a₁' + a₂') =
          kretschmannB2 g cov x a a₁' + kretschmannB2 g cov x a a₂' := by
        ext b b'
        have h3 : kretschmannB3 g cov x a (a₁' + a₂') b b' =
            kretschmannB3 g cov x a a₁' b b' + kretschmannB3 g cov x a a₂' b b' := by
          ext c c'
          simp [kretschmannB3_apply]
        simp [kretschmannB2_apply, h3]
      rw [h, LinearMap.BilinForm.metricTrace_add])
    (fun s a a' ↦ by
      have h : kretschmannB2 g cov x a (s • a') = s • kretschmannB2 g cov x a a' := by
        ext b b'
        have h3 : kretschmannB3 g cov x a (s • a') b b' = s • kretschmannB3 g cov x a a' b b' := by
          ext c c'
          simp [kretschmannB3_apply]
        simp [kretschmannB2_apply, h3]
      rw [h, LinearMap.BilinForm.metricTrace_smul, smul_eq_mul])

@[simp]
theorem kretschmannB1_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) (a a' : TangentSpace I x) :
    kretschmannB1 g cov x a a' =
      (g x).toBilinForm.metricTrace (g.nondegenerate x) (kretschmannB2 g cov x a a') := by
  rfl

/-- Basis-free **Kretschmann scalar** `K = R_{abcd} R^{abcd}` of a smooth connection `cov` and
nondegenerate metric `g`, defined as the triple `metricTrace` contraction of
`g(R(a, b)c, R(a', b')c')`. -/
def kretschmannScalar (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) : ℝ :=
  (g x).toBilinForm.metricTrace (g.nondegenerate x) (kretschmannB1 g cov x)

theorem kretschmannScalar_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) :
    kretschmannScalar g cov x =
      (g x).toBilinForm.metricTrace (g.nondegenerate x) (kretschmannB1 g cov x) := by rfl

/-- Coordinate formula for the Kretschmann scalar of a diagonal metric:
`K = ∑ a b c m, (d a x)⁻¹ * (d b x)⁻¹ * (d c x)⁻¹ * d m x * (R^m_{c a b})^2`. -/
theorem diagMetric_kretschmannScalar {n : ℕ} (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U) (hnz : ∀ i, ∀ x ∈ U, d i x ≠ 0)
    {cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      (fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : (diagMetric U d hd hnz).IsLeviCivitaConnection cov) (x : U) :
    kretschmannScalar (diagMetric U d hd hnz) cov x =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ m : Fin n,
        (d a x.1)⁻¹ * (d b x.1)⁻¹ * (d c x.1)⁻¹ * d m x.1 * (diagRiem d x.1 m c a b) ^ 2 := by
  let g := diagMetric U d hd hnz
  let dual (i : Fin n) := (d i x.1)⁻¹ • coordVec U i x
  have hdual : ∀ i j, (g x).toBilinForm (openCoordBasis x i) (dual j) =
      if i = j then 1 else 0 := by
    intro i j
    rw [openCoordBasis_apply, ContinuousLinearMap.toBilinForm_apply, map_smul, smul_eq_mul,
      diagMetric_coordVec]
    by_cases hij : i = j
    · subst hij; simp [hnz i x.1 x.2]
    · simp [hij]
  rw [kretschmannScalar_def,
    LinearMap.BilinForm.metricTrace_eq_sum_of_dual (g.symm x) (g.nondegenerate x) _
      (openCoordBasis x) dual hdual]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [kretschmannB1_apply,
    LinearMap.BilinForm.metricTrace_eq_sum_of_dual (g.symm x) (g.nondegenerate x) _
      (openCoordBasis x) dual hdual]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [kretschmannB2_apply,
    LinearMap.BilinForm.metricTrace_eq_sum_of_dual (g.symm x) (g.nondegenerate x) _
      (openCoordBasis x) dual hdual]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [kretschmannB3_apply]
  simp only [openCoordBasis_apply, dual, map_smul, LinearMap.smul_apply, smul_eq_mul,
    diagMetric_curvatureTensor_coordVec U d hd hnz hcov x a b c, map_sum, sum_apply, smul_apply,
    diagMetric_coordVec]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

end KretschmannScalar

end Papers.arxiv_2504_04331
