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
public import Papers.arxiv_2509_02490.SymmetricMatrix
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Coordinate Jet Operators, Smoothness, and Algebraic Trace-Freeness

Defines the coordinate-jet Ricci, trace-free Einstein, and densitised trace-free Einstein
expressions in both inverse-metric and metric variables, establishes smoothness on the
invertible symmetric matrix jet domain, and proves algebraic trace-freeness.

## Main declarations

* `ricciOfJet`, `traceFreeEinsteinOfJet`, `densitisedTraceFreeEinsteinOfJet`: coordinate-jet
  Ricci, trace-free Einstein, and densitised trace-free Einstein components.
* `invJetDMetric`, `invJetDDMetric`: first and second derivatives of `g = H⁻¹` recovered from
  the inverse-metric 2-jet `(H, dH, ddH)`.
* `densitisedTraceFreeEinsteinInvJet`, `contravariantDensitisedTraceFreeEinsteinJet`: 2-jet
  operators valued in `SymMatrix n`.
* `contDiffOn_densitisedTraceFreeEinsteinInvJet`,
  `contDiffOn_contravariantDensitisedTraceFreeEinsteinJet`: `C^∞` smoothness on
  `invertibleSymMatrixSet n ×ˢ univ ×ˢ univ`.
* `inner_inv_densitisedTraceFreeEinsteinOfJet_eq_zero`,
  `inner_contravariantDensitisedTraceFreeEinsteinJet_eq_zero`: algebraic Frobenius-inner-product
  vanishing expressing trace-freeness.

## Source correspondence

* `arXiv:2509.02490v2`, `trace-free_Einstein_not_variational.tex`, lines 196--211, 325--346,
  368--389: coordinate-jet operators and trace-freeness `g^{μν} \tilde{G}^{tf}_{μν} = 0` and
  `g_{μν} \tilde{G}^{tf μν} = 0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_02490

open Filter Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Matrix Topology

noncomputable section

section GenericJet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **Ricci tensor of a coordinate jet** `(G, dG, ddG)`. -/
def ricciOfJet (G : Matrix ι ι ℝ) (dG : ι → ι → ι → ℝ) (ddG : ι → ι → ι → ι → ℝ)
    (j k : ι) : ℝ :=
  ∑ i, riemannOfJet G dG ddG i j k i

theorem ricciOfJet_def (G : Matrix ι ι ℝ) (dG : ι → ι → ι → ℝ) (ddG : ι → ι → ι → ι → ℝ)
    (j k : ι) : ricciOfJet G dG ddG j k = ∑ i, riemannOfJet G dG ddG i j k i := by rfl

/-- The **trace-free Einstein tensor of a coordinate jet** `(G, dG, ddG)`. -/
def traceFreeEinsteinOfJet (G : Matrix ι ι ℝ) (dG : ι → ι → ι → ℝ)
    (ddG : ι → ι → ι → ι → ℝ) (j k : ι) : ℝ :=
  ricciOfJet G dG ddG j k - (scalarCurvatureOfJet G dG ddG / (Fintype.card ι : ℝ)) * G j k

theorem traceFreeEinsteinOfJet_def (G : Matrix ι ι ℝ) (dG : ι → ι → ι → ℝ)
    (ddG : ι → ι → ι → ι → ℝ) (j k : ι) :
    traceFreeEinsteinOfJet G dG ddG j k = ricciOfJet G dG ddG j k -
      (scalarCurvatureOfJet G dG ddG / (Fintype.card ι : ℝ)) * G j k := by rfl

/-- The **densitised trace-free Einstein tensor of a coordinate jet** `(G, dG, ddG)`. -/
def densitisedTraceFreeEinsteinOfJet (G : Matrix ι ι ℝ) (dG : ι → ι → ι → ℝ)
    (ddG : ι → ι → ι → ι → ℝ) (j k : ι) : ℝ :=
  Real.sqrt |G.det| * traceFreeEinsteinOfJet G dG ddG j k

theorem densitisedTraceFreeEinsteinOfJet_def (G : Matrix ι ι ℝ) (dG : ι → ι → ι → ℝ)
    (ddG : ι → ι → ι → ι → ℝ) (j k : ι) :
    densitisedTraceFreeEinsteinOfJet G dG ddG j k =
      Real.sqrt |G.det| * traceFreeEinsteinOfJet G dG ddG j k := by rfl

end GenericJet

private theorem contDiffOn_traceFreeEinsteinOfJet {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X} {G : X → Matrix (Fin n) (Fin n) ℝ}
    {dg : X → Fin n → Fin n → Fin n → ℝ} {ddg : X → Fin n → Fin n → Fin n → Fin n → ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) s) (hdet : ∀ x ∈ s, (G x).det ≠ 0)
    (hdg : ∀ k i j, ContDiffOn ℝ ∞ (fun x ↦ dg x k i j) s)
    (hddg : ∀ m k i j, ContDiffOn ℝ ∞ (fun x ↦ ddg x m k i j) s) (j k : Fin n) :
    ContDiffOn ℝ ∞ (fun x ↦ traceFreeEinsteinOfJet (G x) (dg x) (ddg x) j k) s := by
  have hGinv := contDiffOn_matrix_inv_entries hG hdet
  have hΓ (i j k : Fin n) : ContDiffOn ℝ ∞ (fun x ↦ christoffelOfJet (G x) (dg x) i j k) s := by
    simp only [christoffelOfJet_def]
    exact contDiffOn_const.mul <| ContDiffOn.sum fun l _ ↦
      (hGinv k l).mul (((hdg i j l).add (hdg j i l)).sub (hdg l i j))
  have hdΓ (m i j k : Fin n) :
      ContDiffOn ℝ ∞ (fun x ↦ christoffelDerivOfJet (G x) (dg x) (ddg x) m i j k) s := by
    simp only [christoffelDerivOfJet_def]
    exact ContDiffOn.sum fun l _ ↦ (hGinv k l).mul <|
      (contDiffOn_const.mul (((hddg m i j l).add (hddg m j i l)).sub (hddg m l i j))).sub
        (ContDiffOn.sum fun q _ ↦ (hdg m q l).mul (hΓ i j q))
  have hRic (a b : Fin n) : ContDiffOn ℝ ∞ (fun x ↦ ricciOfJet (G x) (dg x) (ddg x) a b) s := by
    simp only [ricciOfJet_def, riemannOfJet_def]
    exact ContDiffOn.sum fun i _ ↦ ((hdΓ i a b i).sub (hdΓ a i b i)).add <| ContDiffOn.sum
      fun m _ ↦ ((hΓ a b m).mul (hΓ i m i)).sub ((hΓ i b m).mul (hΓ a m i))
  simp only [traceFreeEinsteinOfJet_def, scalarCurvatureOfJet_def, Fintype.card_fin]
  exact (hRic j k).sub (((ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦
    (hGinv a b).mul (hRic a b)).div_const (n : ℝ)).mul (hG j k))

/-- First-order metric jet `∂ₖ gᵢⱼ = -(H⁻¹ (∂ₖ H) H⁻¹)ᵢⱼ` recovered from `(H, dH)`. -/
def invJetDMetric {n : ℕ} (H : SymMatrix n) (dH : EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n)
    (k i j : Fin n) : ℝ :=
  let G := toMatrix (invSymMatrix H)
  let Hk := toMatrix (dH (EuclideanSpace.basisFun (Fin n) ℝ k))
  0 - (G * Hk * G) i j

theorem invJetDMetric_def {n : ℕ} (H : SymMatrix n)
    (dH : EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) (k i j : Fin n) :
    invJetDMetric H dH k i j =
      0 - (toMatrix (invSymMatrix H) * toMatrix (dH (EuclideanSpace.basisFun (Fin n) ℝ k)) *
        toMatrix (invSymMatrix H)) i j := by rfl

/-- Second-order metric jet `∂ₘ ∂ₖ gᵢⱼ` recovered from `(H, dH, ddH)`. -/
def invJetDDMetric {n : ℕ} (H : SymMatrix n) (dH : EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n)
    (ddH : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n)
    (m k i j : Fin n) : ℝ :=
  let G := toMatrix (invSymMatrix H)
  let Hm := toMatrix (dH (EuclideanSpace.basisFun (Fin n) ℝ m))
  let Hk := toMatrix (dH (EuclideanSpace.basisFun (Fin n) ℝ k))
  let Hmk := toMatrix (ddH (EuclideanSpace.basisFun (Fin n) ℝ m)
    (EuclideanSpace.basisFun (Fin n) ℝ k))
  (G * Hm * G * Hk * G - G * Hmk * G + G * Hk * G * Hm * G) i j

theorem invJetDDMetric_def {n : ℕ} (H : SymMatrix n)
    (dH : EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n)
    (ddH : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n)
    (m k i j : Fin n) :
    invJetDDMetric H dH ddH m k i j =
      let G := toMatrix (invSymMatrix H)
      let Hm := toMatrix (dH (EuclideanSpace.basisFun (Fin n) ℝ m))
      let Hk := toMatrix (dH (EuclideanSpace.basisFun (Fin n) ℝ k))
      let Hmk := toMatrix (ddH (EuclideanSpace.basisFun (Fin n) ℝ m)
        (EuclideanSpace.basisFun (Fin n) ℝ k))
      (G * Hm * G * Hk * G - G * Hmk * G + G * Hk * G * Hm * G) i j := by rfl

/-- The **densitised trace-free Einstein operator** as a function of `(H, dH, ddH)`. -/
def densitisedTraceFreeEinsteinInvJet {n : ℕ} (H : SymMatrix n)
    (dH : EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n)
    (ddH : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) :
    SymMatrix n :=
  let G := toMatrix (invSymMatrix H)
  let M := Matrix.of fun j k ↦
    densitisedTraceFreeEinsteinOfJet G (invJetDMetric H dH) (invJetDDMetric H dH ddH) j k
  ofMatrix (symmetrizeMatrix M) (isSymm_symmetrizeMatrix M)

theorem densitisedTraceFreeEinsteinInvJet_def {n : ℕ} (H : SymMatrix n)
    (dH : EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n)
    (ddH : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) :
    let G := toMatrix (invSymMatrix H)
    let M := Matrix.of fun j k ↦
      densitisedTraceFreeEinsteinOfJet G (invJetDMetric H dH) (invJetDDMetric H dH ddH) j k
    densitisedTraceFreeEinsteinInvJet H dH ddH =
      ofMatrix (symmetrizeMatrix M) (isSymm_symmetrizeMatrix M) := by rfl

/-- The **contravariant densitised trace-free Einstein operator** on `(G, dG, ddG)`. -/
def contravariantDensitisedTraceFreeEinsteinJet {n : ℕ} (G : SymMatrix n)
    (dG : EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n)
    (ddG : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) :
    SymMatrix n :=
  let Gmat := toMatrix G; let Ginv := toMatrix (invSymMatrix G)
  let dG' (k i j) := toMatrix (dG (EuclideanSpace.basisFun (Fin n) ℝ k)) i j
  let ddG' (m k i j) :=
    toMatrix (ddG (EuclideanSpace.basisFun (Fin n) ℝ m) (EuclideanSpace.basisFun (Fin n) ℝ k)) i j
  let tf := traceFreeEinsteinOfJet Gmat dG' ddG'
  let M := Matrix.of fun μ ν ↦ Real.sqrt |Gmat.det| * ∑ α, ∑ β, Ginv μ α * Ginv ν β * tf α β
  ofMatrix (symmetrizeMatrix M) (isSymm_symmetrizeMatrix M)

theorem contravariantDensitisedTraceFreeEinsteinJet_def {n : ℕ} (G : SymMatrix n)
    (dG : EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n)
    (ddG : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) :
    let Gmat := toMatrix G; let Ginv := toMatrix (invSymMatrix G)
    let dG' (k i j) := toMatrix (dG (EuclideanSpace.basisFun (Fin n) ℝ k)) i j
    let ddG' (m k i j) :=
      toMatrix (ddG (EuclideanSpace.basisFun (Fin n) ℝ m) (EuclideanSpace.basisFun (Fin n) ℝ k)) i j
    let tf := traceFreeEinsteinOfJet Gmat dG' ddG'
    let M := Matrix.of fun μ ν ↦ Real.sqrt |Gmat.det| * ∑ α, ∑ β, Ginv μ α * Ginv ν β * tf α β
    contravariantDensitisedTraceFreeEinsteinJet G dG ddG =
      ofMatrix (symmetrizeMatrix M) (isSymm_symmetrizeMatrix M) := by rfl

private theorem contDiffOn_sqrt_abs_of_ne_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → ℝ} {s : Set X} (hf : ContDiffOn ℝ ∞ f s) (hne : ∀ x ∈ s, f x ≠ 0) :
    ContDiffOn ℝ ∞ (fun x ↦ Real.sqrt |f x|) s := fun x hx ↦ by
  rcases lt_or_gt_of_ne (hne x hx) with hneg | hpos
  · have hneg' : -f x ≠ 0 := by linarith
    refine (((Real.contDiffAt_sqrt hneg').comp (f x) contDiffAt_id.neg).comp_contDiffWithinAt
      x (hf x hx)).congr_of_eventuallyEq ?_ (by rw [abs_of_neg hneg]; rfl)
    filter_upwards [(hf x hx).continuousWithinAt.eventually (Iio_mem_nhds hneg)] with y hy
    simp [abs_of_neg hy]
  · refine ((Real.contDiffAt_sqrt hpos.ne').comp_contDiffWithinAt x
      (hf x hx)).congr_of_eventuallyEq ?_ (by rw [abs_of_pos hpos]; rfl)
    filter_upwards [(hf x hx).continuousWithinAt.eventually (Ioi_mem_nhds hpos)] with y hy
    simp [abs_of_pos hy]

private theorem contDiffOn_matrix_mul_entries {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {s : Set X} {A B : X → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ B x i j) s) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x ↦ (A x * B x) i j) s := by
  simpa only [Matrix.mul_apply] using ContDiffOn.sum fun l _ ↦ (hA i l).mul (hB l j)

section JetSmoothness

/-- Local normed group instance for first-derivative jet operators. -/
local instance instNormedAddCommGroupJetL1 (n : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- Local normed space instance for first-derivative jet operators. -/
local instance instNormedSpaceJetL1 (n : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) :=
  ContinuousLinearMap.toNormedSpace

/-- Local normed group instance for second-derivative jet operators. -/
local instance instNormedAddCommGroupJetL2 (n : ℕ) :
    NormedAddCommGroup
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- Local normed space instance for second-derivative jet operators. -/
local instance instNormedSpaceJetL2 (n : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) :=
  ContinuousLinearMap.toNormedSpace

private abbrev JetTuple (n : ℕ) : Type :=
  SymMatrix n × (EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) ×
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n)

private theorem contDiffOn_jet_components (n : ℕ) (s : Set (JetTuple n)) :
    (∀ i j, ContDiffOn ℝ ∞ (fun q : JetTuple n ↦ toMatrix q.1 i j) s) ∧
    (∀ u i j, ContDiffOn ℝ ∞ (fun q : JetTuple n ↦ toMatrix (q.2.1 u) i j) s) ∧
    (∀ u v i j, ContDiffOn ℝ ∞ (fun q : JetTuple n ↦ toMatrix (q.2.2 u v) i j) s) := by
  simp only [← symMatrixEntryCLM_apply]
  exact ⟨fun i j ↦ (symMatrixEntryCLM i j).contDiff.comp_contDiffOn contDiff_fst.contDiffOn,
    fun _ i j ↦ (symMatrixEntryCLM i j).contDiff.comp_contDiffOn
      ((contDiff_fst.comp contDiff_snd).contDiffOn.clm_apply contDiffOn_const),
    fun _ _ i j ↦ (symMatrixEntryCLM i j).contDiff.comp_contDiffOn
      (((contDiff_snd.comp contDiff_snd).contDiffOn.clm_apply contDiffOn_const).clm_apply
        contDiffOn_const)⟩

/-- Smoothness of `densitisedTraceFreeEinsteinInvJet` on
`invertibleSymMatrixSet n ×ˢ univ ×ˢ univ`. -/
theorem contDiffOn_densitisedTraceFreeEinsteinInvJet (n : ℕ) :
    ContDiffOn ℝ ∞
      (fun q : SymMatrix n × (EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) ×
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) ↦
        densitisedTraceFreeEinsteinInvJet q.1 q.2.1 q.2.2)
      (invertibleSymMatrixSet n ×ˢ univ ×ˢ univ) := by
  let s : Set (JetTuple n) := invertibleSymMatrixSet n ×ˢ univ ×ˢ univ
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨_, hH1, hH2⟩ := contDiffOn_jet_components n s
  have hG (i j : Fin n) :
      ContDiffOn ℝ ∞ (fun q : JetTuple n ↦ toMatrix (invSymMatrix q.1) i j) s := by
    simp only [← symMatrixEntryCLM_apply]
    exact (symMatrixEntryCLM i j).contDiff.comp_contDiffOn
      ((contDiffOn_invSymMatrix n).comp contDiff_fst.contDiffOn fun q (hq : q ∈ s) ↦ hq.1)
  have hdG (k i j) : ContDiffOn ℝ ∞ (fun q : JetTuple n ↦ invJetDMetric q.1 q.2.1 k i j) s := by
    simp only [invJetDMetric_def]
    exact contDiffOn_const.sub
      (contDiffOn_matrix_mul_entries (contDiffOn_matrix_mul_entries hG (hH1 (e k))) hG i j)
  have hddG (m k i j) :
      ContDiffOn ℝ ∞ (fun q : JetTuple n ↦ invJetDDMetric q.1 q.2.1 q.2.2 m k i j) s := by
    simp only [invJetDDMetric_def]
    exact (((contDiffOn_matrix_mul_entries (contDiffOn_matrix_mul_entries
        (contDiffOn_matrix_mul_entries (contDiffOn_matrix_mul_entries hG (hH1 (e m))) hG)
        (hH1 (e k))) hG i j).sub
      (contDiffOn_matrix_mul_entries (contDiffOn_matrix_mul_entries hG (hH2 (e m) (e k)))
        hG i j)).add
      (contDiffOn_matrix_mul_entries (contDiffOn_matrix_mul_entries
        (contDiffOn_matrix_mul_entries (contDiffOn_matrix_mul_entries hG (hH1 (e k))) hG)
        (hH1 (e m))) hG i j))
  have htf := contDiffOn_traceFreeEinsteinOfJet hG
    (fun q (hq : q ∈ s) ↦
      (mem_invertibleSymMatrixSet_iff _).mp (invSymMatrix_mem_invertibleSymMatrixSet hq.1))
    hdG hddG
  have hsqrt := contDiffOn_sqrt_abs_of_ne_zero (contDiffOn_matrix_det_entries hG)
    fun q (hq : q ∈ s) ↦
      (mem_invertibleSymMatrixSet_iff _).mp (invSymMatrix_mem_invertibleSymMatrixSet hq.1)
  refine contDiffOn_ofMatrix_entries (fun _ ↦ isSymm_symmetrizeMatrix _) fun i j ↦ ?_
  simp only [symmetrizeMatrix_apply, Matrix.of_apply, densitisedTraceFreeEinsteinOfJet_def]
  exact contDiffOn_const.mul ((hsqrt.mul (htf i j)).add (hsqrt.mul (htf j i)))

/-- Smoothness of `contravariantDensitisedTraceFreeEinsteinJet` on
`invertibleSymMatrixSet n ×ˢ univ ×ˢ univ`. -/
theorem contDiffOn_contravariantDensitisedTraceFreeEinsteinJet (n : ℕ) :
    ContDiffOn ℝ ∞
      (fun q : SymMatrix n × (EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) ×
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) ↦
        contravariantDensitisedTraceFreeEinsteinJet q.1 q.2.1 q.2.2)
      (invertibleSymMatrixSet n ×ˢ univ ×ˢ univ) := by
  let s : Set (JetTuple n) := invertibleSymMatrixSet n ×ˢ univ ×ˢ univ
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨hG, hdG, hddG⟩ := contDiffOn_jet_components n s
  have hGinv (i j : Fin n) :
      ContDiffOn ℝ ∞ (fun q : JetTuple n ↦ toMatrix (invSymMatrix q.1) i j) s := by
    simp only [← symMatrixEntryCLM_apply]
    exact (symMatrixEntryCLM i j).contDiff.comp_contDiffOn
      ((contDiffOn_invSymMatrix n).comp contDiff_fst.contDiffOn fun q (hq : q ∈ s) ↦ hq.1)
  have htf := contDiffOn_traceFreeEinsteinOfJet hG
    (fun q (hq : q ∈ s) ↦ (mem_invertibleSymMatrixSet_iff _).mp hq.1)
    (fun k ↦ hdG (e k)) (fun m k ↦ hddG (e m) (e k))
  have hsqrt := contDiffOn_sqrt_abs_of_ne_zero (contDiffOn_matrix_det_entries hG)
    fun q (hq : q ∈ s) ↦ (mem_invertibleSymMatrixSet_iff _).mp hq.1
  have hM (μ ν) := hsqrt.mul <|
    ContDiffOn.sum (s := Finset.univ) fun α _ ↦ ContDiffOn.sum (s := Finset.univ) fun β _ ↦
      ((hGinv μ α).mul (hGinv ν β)).mul (htf α β)
  refine contDiffOn_ofMatrix_entries (fun _ ↦ isSymm_symmetrizeMatrix _) fun μ ν ↦ ?_
  simp only [symmetrizeMatrix_apply, Matrix.of_apply]
  exact contDiffOn_const.mul ((hM μ ν).add (hM ν μ))

end JetSmoothness

section AlgebraicTraceFree

private theorem trace_inv_mul_traceFreeEinsteinOfJet {n : ℕ} (hn : 0 < n)
    {G : Matrix (Fin n) (Fin n) ℝ} (hGs : G.IsSymm) (hGdet : G.det ≠ 0)
    (dG : Fin n → Fin n → Fin n → ℝ) (ddG : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, G⁻¹ i j * traceFreeEinsteinOfJet G dG ddG i j = 0 := by
  simp only [traceFreeEinsteinOfJet_def, mul_sub, Finset.sum_sub_distrib, Fintype.card_fin]
  have htr : ∑ i, ∑ j, G⁻¹ i j * ((scalarCurvatureOfJet G dG ddG / (n : ℝ)) * G i j) =
      scalarCurvatureOfJet G dG ddG := by
    simp_rw [show ∀ i j, G⁻¹ i j * ((scalarCurvatureOfJet G dG ddG / (n : ℝ)) * G i j) =
        (scalarCurvatureOfJet G dG ddG / (n : ℝ)) * (G⁻¹ i j * G j i) from
      fun i j ↦ by rw [hGs.apply i j]; ring, ← Finset.mul_sum]
    have hid : ∑ i, ∑ j, G⁻¹ i j * G j i = (n : ℝ) := by
      simpa [Matrix.trace, Matrix.mul_apply] using
        congrArg Matrix.trace (Matrix.nonsing_inv_mul G (Ne.isUnit hGdet))
    rw [hid, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  rw [show ∑ i, ∑ j, G⁻¹ i j * ricciOfJet G dG ddG i j = scalarCurvatureOfJet G dG ddG from by
    simp only [scalarCurvatureOfJet_def, ricciOfJet_def], htr, sub_self]

/-- The inverse metric `H` pairs to zero with `densitisedTraceFreeEinsteinInvJet H dH ddH`. -/
theorem inner_inv_densitisedTraceFreeEinsteinOfJet_eq_zero {n : ℕ} (hn : 0 < n)
    {H : SymMatrix n} (hH : H ∈ invertibleSymMatrixSet n)
    (dH : EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n)
    (ddH : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) :
    ⟪H, densitisedTraceFreeEinsteinInvJet H dH ddH⟫_ℝ = 0 := by
  rw [inner_eq_trace_mul, densitisedTraceFreeEinsteinInvJet_def, toMatrix_ofMatrix]
  set G := toMatrix (invSymMatrix H); set dG := invJetDMetric H dH
  set ddG := invJetDDMetric H dH ddH
  have hH_eq : toMatrix H = G⁻¹ := by
    have hHdet : (toMatrix H).det ≠ 0 := (mem_invertibleSymMatrixSet_iff _).mp hH
    simp [G, Matrix.nonsing_inv_nonsing_inv _ (Ne.isUnit hHdet)]
  have hGinv_sym : (G⁻¹).IsSymm := hH_eq ▸ toMatrix_symm H
  rw [hH_eq]
  let M := Matrix.of fun j k ↦ densitisedTraceFreeEinsteinOfJet G dG ddG j k
  calc (G⁻¹ * symmetrizeMatrix M).trace
      = ∑ i, ∑ j, (2⁻¹ * (Real.sqrt |G.det| * (G⁻¹ j i * traceFreeEinsteinOfJet G dG ddG j i)) +
          2⁻¹ * (Real.sqrt |G.det| * (G⁻¹ i j * traceFreeEinsteinOfJet G dG ddG i j))) := by
        simp only [M, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, symmetrizeMatrix_apply,
          Matrix.of_apply, densitisedTraceFreeEinsteinOfJet_def]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hGinv_sym.apply i j]; ring
    _ = 0 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_comm (f := fun i j ↦ G⁻¹ j i * traceFreeEinsteinOfJet G dG ddG j i),
          trace_inv_mul_traceFreeEinsteinOfJet hn (toMatrix_symm _)
            ((mem_invertibleSymMatrixSet_iff _).mp (invSymMatrix_mem_invertibleSymMatrixSet hH))
            dG ddG]; ring

private theorem sum_G_mul_Ginv_Ginv {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hGs : G.IsSymm) (hG : G.det ≠ 0) (tf : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, G i j * ∑ α, ∑ β, G⁻¹ i α * G⁻¹ j β * tf α β =
      ∑ α, ∑ β, G⁻¹ α β * tf α β := by
  have hcol (j α : Fin n) : ∑ i, G i j * G⁻¹ i α = if j = α then 1 else 0 := by
    rw [show ∑ i, G i j * G⁻¹ i α = (G * G⁻¹) j α from by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hGs.apply j i],
      Matrix.mul_nonsing_inv _ (Ne.isUnit hG), Matrix.one_apply]
  have h1 : (∑ i, ∑ j, G i j * ∑ α, ∑ β, G⁻¹ i α * G⁻¹ j β * tf α β) =
      ∑ i, ∑ α, ∑ β, ∑ j, (G i j * G⁻¹ i α) * G⁻¹ j β * tf α β :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show (∑ j, G i j * ∑ α, ∑ β, G⁻¹ i α * G⁻¹ j β * tf α β) =
        ∑ j, ∑ α, ∑ β, (G i j * G⁻¹ i α) * G⁻¹ j β * tf α β from
        Finset.sum_congr rfl fun j _ ↦ by
          simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring,
        Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hcol]; simp

/-- The metric `G` pairs to zero with `contravariantDensitisedTraceFreeEinsteinJet G dG ddG`. -/
theorem inner_contravariantDensitisedTraceFreeEinsteinJet_eq_zero {n : ℕ} (hn : 0 < n)
    {G : SymMatrix n} (hG : G ∈ invertibleSymMatrixSet n)
    (dG : EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n)
    (ddG : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) :
    ⟪G, contravariantDensitisedTraceFreeEinsteinJet G dG ddG⟫_ℝ = 0 := by
  rw [inner_eq_trace_mul, contravariantDensitisedTraceFreeEinsteinJet_def, toMatrix_ofMatrix]
  set Gmat := toMatrix G
  let dG' (k i j) := toMatrix (dG (EuclideanSpace.basisFun (Fin n) ℝ k)) i j
  let ddG' (m k i j) :=
    toMatrix (ddG (EuclideanSpace.basisFun (Fin n) ℝ m) (EuclideanSpace.basisFun (Fin n) ℝ k)) i j
  have hGs : Gmat.IsSymm := toMatrix_symm G
  have hGdet : Gmat.det ≠ 0 := (mem_invertibleSymMatrixSet_iff _).mp hG
  calc (Gmat * symmetrizeMatrix (Matrix.of fun μ ν ↦ Real.sqrt |Gmat.det| *
          ∑ α, ∑ β, toMatrix (invSymMatrix G) μ α * toMatrix (invSymMatrix G) ν β *
            traceFreeEinsteinOfJet Gmat dG' ddG' α β)).trace
      = ∑ i, ∑ j, (2⁻¹ * Real.sqrt |Gmat.det| * (Gmat j i * ∑ α, ∑ β, Gmat⁻¹ j α * Gmat⁻¹ i β *
            traceFreeEinsteinOfJet Gmat dG' ddG' α β) +
          2⁻¹ * Real.sqrt |Gmat.det| * (Gmat i j * ∑ α, ∑ β, Gmat⁻¹ i α * Gmat⁻¹ j β *
            traceFreeEinsteinOfJet Gmat dG' ddG' α β)) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, symmetrizeMatrix_apply,
          Matrix.of_apply, toMatrix_invSymMatrix]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hGs.apply j i]; ring
    _ = 0 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_comm (f := fun i j ↦ Gmat j i *
            ∑ α, ∑ β, Gmat⁻¹ j α * Gmat⁻¹ i β * traceFreeEinsteinOfJet Gmat dG' ddG' α β),
          sum_G_mul_Ginv_Ginv hGs hGdet,
          trace_inv_mul_traceFreeEinsteinOfJet hn hGs hGdet dG' ddG']
        ring

end AlgebraicTraceFree

end

end Papers.arxiv_2509_02490
