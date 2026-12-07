module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, Alessandro Scagliotti,
   "Approximation of diffeomorphisms for quantum state transfers", arXiv:2503.14450,
   https://arxiv.org/abs/2503.14450. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import PaperLib.Geometry.Diffeomorphism.Isotopy
public import TauCeti.Analysis.Calculus.Deriv.AddCircle
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.AddCircle
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Lift
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Circle Diffeomorphisms, Half-Density Action, and Moser's Theorem on $\mathbb{T}$

This module develops under standard Lean axioms the circle diffeomorphism group
$\mathrm{Diff}^0(\mathbb{T})$, its unitary half-density Koopman action on
$L^2(\mathbb{T}, \mathbb{C})$, $C^1 \to L^2$ strong continuity, and Moser's smooth and
$L^2$-density radial state-transfer theorems on $\mathbb{T}$.

## Main declarations

* `Papers.«arxiv-2503.14450».Torus1`, `Papers.«arxiv-2503.14450».TorusD`,
  `Papers.«arxiv-2503.14450».DiffZero`: the standard circle
  $\mathbb{T} = \mathbb{R}/2\pi\mathbb{Z}$, the $d$-torus $\mathbb{T}^d$, and the
  identity-isotopy diffeomorphism group $\mathrm{Diff}^0(\mathbb{T})$.
* `Papers.«arxiv-2503.14450».mem_diffZero_iff_exists_lift`,
  `Papers.«arxiv-2503.14450».diffZeroOfLift`,
  `Papers.«arxiv-2503.14450».jacobianDiffZero`: characterization and construction of elements of
  $\mathrm{Diff}^0(\mathbb{T})$ via smooth degree-$1$ lifts $F \colon \mathbb{R} \to \mathbb{R}$
  with $F' > 0$, together with the canonical positive smooth Jacobian
  $|DP| \in C(\mathbb{T}, \mathbb{R})$ and its chain rule.
* `Papers.«arxiv-2503.14450».halfDensityFun`,
  `Papers.«arxiv-2503.14450».halfDensityHaarEquiv`,
  `Papers.«arxiv-2503.14450».halfDensityVolEquiv`,
  `Papers.«arxiv-2503.14450».haarToVolL2Equiv`,
  `Papers.«arxiv-2503.14450».tendsto_halfDensityHaarEquiv_of_c1`,
  `Papers.«arxiv-2503.14450».tendsto_halfDensityVolEquiv_of_c1`: the unitary half-density Koopman
  action $|DP|^{1/2}(\psi_0 \circ P)$ on $L^2(\mathbb{T}, \mathbb{C})$ (with respect to both
  normalized Haar measure and circle volume), measure-scaling intertwiner, and $C^1 \to L^2$
  strong continuity.
* `Papers.«arxiv-2503.14450».exists_diffZero_smooth_moser_vol`,
  `Papers.«arxiv-2503.14450».exists_diffZero_smooth_moser_haar`,
  `Papers.«arxiv-2503.14450».exists_diffZero_l2_approx_vol`,
  `Papers.«arxiv-2503.14450».exists_diffZero_l2_approx_haar`: Moser's theorem on $\mathbb{T}$ for
  smooth positive radial profiles and $L^2(\mathbb{T}, [0, \infty))$ norm-sphere approximation.

## Source correspondence

* `main.tex`, Section 1.2 (Eq. (1.3)), Section 2
  (lines 201, 244–262), and Remark 1 (lines 295–297).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace Papers.arxiv_2503_14450

/-! ### 1. Circle Carrier, $\mathrm{Diff}^0(\mathbb{T})$, Degree-1 Lifts, and Positive Jacobian -/

private lemma contDiff_deriv_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

/-- The standard one-dimensional torus (circle) $\mathbb{T} = \mathbb{R} / 2\pi\mathbb{Z}$. -/
abbrev Torus1 : Type := AddCircle (2 * Real.pi)

/-- Positivity of the period $2\pi > 0$ as a scoped `Fact` instance for `Torus1`. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The $d$-dimensional torus $\mathbb{T}^d = (\mathbb{R} / 2\pi\mathbb{Z})^d$. -/
abbrev TorusD (d : ℕ) : Type := Fin d → Torus1

/-- The identity-isotopy subgroup $\mathrm{Diff}^0(\mathbb{T}) \le \mathrm{Diff}^\infty(\mathbb{T})$
of smooth circle self-diffeomorphisms smoothly diffeotopic to the identity. -/
abbrev DiffZero : Subgroup (Torus1 ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ Torus1) :=
  Diffeomorph.diffeotopicOneSubgroup 𝓘(ℝ) Torus1 ∞

/-- Predicate stating that `F : ℝ → ℝ` is a smooth degree-$1$ orientation-preserving lift on
$\mathbb{T} = \mathbb{R}/2\pi\mathbb{Z}$. -/
@[expose] def IsSmoothPosLift (F : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ (∀ x : ℝ, F (x + 2 * Real.pi) = F x + 2 * Real.pi) ∧ ∀ x : ℝ, 0 < deriv F x

/-- Explicit definition of `IsSmoothPosLift`. -/
theorem isSmoothPosLift_def (F : ℝ → ℝ) :
    IsSmoothPosLift F =
      (ContDiff ℝ ∞ F ∧ (∀ x : ℝ, F (x + 2 * Real.pi) = F x + 2 * Real.pi) ∧
        ∀ x : ℝ, 0 < deriv F x) := rfl

/-- Characterization of `IsSmoothPosLift`. -/
@[simp, grind =]
theorem isSmoothPosLift_iff {F : ℝ → ℝ} :
    IsSmoothPosLift F ↔
      ContDiff ℝ ∞ F ∧ (∀ x : ℝ, F (x + 2 * Real.pi) = F x + 2 * Real.pi) ∧
        ∀ x : ℝ, 0 < deriv F x := Iff.rfl

/-- Construct a smooth circle self-diffeomorphism in $\mathrm{Diff}^0(\mathbb{T})$ from a smooth
degree-$1$ lift `F : ℝ → ℝ` with strictly positive derivative everywhere. -/
@[expose] def diffZeroOfLift (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hper : ∀ x : ℝ, F (x + 2 * Real.pi) = F x + 2 * Real.pi)
    (hpos : ∀ x : ℝ, 0 < deriv F x) : DiffZero :=
  ⟨(AddCircle.diffeotopyOfLift (T := 2 * Real.pi) (n := ∞) hF (by simp) hper hpos).final,
    TauCeti.Diffeotopy.final_mem_diffeotopicOneSubgroup _⟩

/-- Underlying diffeomorphism of `diffZeroOfLift`. -/
theorem diffZeroOfLift_def (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hper : ∀ x : ℝ, F (x + 2 * Real.pi) = F x + 2 * Real.pi)
    (hpos : ∀ x : ℝ, 0 < deriv F x) :
    (diffZeroOfLift F hF hper hpos : Torus1 ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ Torus1) =
      (AddCircle.diffeotopyOfLift (T := 2 * Real.pi) (n := ∞) hF (by simp) hper hpos).final := rfl

/-- Evaluating `diffZeroOfLift` on a lifted angle `(x : Torus1)` yields `(F x : Torus1)`. -/
@[simp, grind =]
theorem diffZeroOfLift_apply_coe (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hper : ∀ x : ℝ, F (x + 2 * Real.pi) = F x + 2 * Real.pi)
    (hpos : ∀ x : ℝ, 0 < deriv F x) (x : ℝ) :
    (diffZeroOfLift F hF hper hpos).1 (x : Torus1) = (F x : Torus1) :=
  AddCircle.diffeotopyOfLift_final_apply_coe hF (by simp) hper hpos x

private lemma deriv_eq_of_lifts {φ : Torus1 → Torus1} {F₁ F₂ : ℝ → ℝ}
    (h₁ : Differentiable ℝ F₁) (h₂ : Differentiable ℝ F₂)
    (hφ₁ : ∀ x : ℝ, φ x = F₁ x) (hφ₂ : ∀ x : ℝ, φ x = F₂ x) (x : ℝ) :
    deriv F₁ x = deriv F₂ x := by
  obtain ⟨c, hc⟩ := AddCircle.exists_forall_eq_add_of_lift (T := 2 * Real.pi)
    h₁.continuous h₂.continuous fun y ↦ (hφ₁ y).symm.trans (hφ₂ y)
  have hfun : F₁ = fun y ↦ F₂ y + c := funext hc
  rw [hfun, deriv_add_const]

/-- A smooth circle diffeomorphism `P` belongs to $\mathrm{Diff}^0(\mathbb{T})$ if and only if `P`
admits a smooth degree-$1$ lift `F : ℝ → ℝ` with `∀ x, P x = F x`,
`∀ x, F (x + 2π) = F x + 2π`, and `∀ x, 0 < deriv F x`. -/
theorem mem_diffZero_iff_exists_lift {P : Torus1 ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ Torus1} :
    P ∈ DiffZero ↔
      ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ x : ℝ, P x = (F x : Torus1)) ∧
        (∀ x : ℝ, F (x + 2 * Real.pi) = F x + 2 * Real.pi) ∧ ∀ x : ℝ, 0 < deriv F x := by
  constructor
  · intro hP
    have hor : P ∈ Diffeomorph.orientationPreservingSubgroup
        (by simp : (∞ : ℕ∞ω) ≠ 0) (AddCircle.orientation (2 * Real.pi)) := by
      rwa [← Diffeomorph.diffeotopicOneSubgroup_addCircle_eq_orientationPreservingSubgroup
        (2 * Real.pi) (by simp)]
    obtain ⟨F, hF, hP_coe, ⟨hper, hpos⟩ | ⟨hper, hneg⟩⟩ := P.exists_addCircle_lift (by simp)
    · exact ⟨F, hF, hP_coe, hper, hpos⟩
    · exfalso
      have hfderiv : HasFDerivAt F (deriv F 0 • ContinuousLinearMap.id ℝ ℝ) 0 := by
        refine ((hF.differentiable (by simp) 0).hasDerivAt.hasFDerivAt).congr_fderiv ?_
        ext
        simp [mul_comm]
      have hmf : mfderiv 𝓘(ℝ) 𝓘(ℝ) P (0 : ℝ) =
          deriv F 0 • ContinuousLinearMap.id ℝ ℝ :=
        (AddCircle.hasMFDerivAt_of_comp_coe_eq (funext hP_coe) hfderiv).mfderiv
      have hrev : TauCeti.Manifold.Orientation.IsOrientationReversingAt
          (AddCircle.orientation (2 * Real.pi)) (AddCircle.orientation (2 * Real.pi)) P (0 : ℝ) :=
        AddCircle.isOrientationReversingAt_of_mfderiv_eq_smul (hneg 0) hmf
      exact TauCeti.Manifold.Orientation.not_isOrientationPreservingAt_and_isOrientationReversingAt
        (AddCircle.orientation (2 * Real.pi)) (AddCircle.orientation (2 * Real.pi)) P (0 : ℝ)
        ⟨Diffeomorph.mem_orientationPreservingSubgroup_iff.mp hor (0 : ℝ), hrev⟩
  · rintro ⟨F, hF, hP_coe, hper, hpos⟩
    refine ⟨AddCircle.diffeotopyOfLift (T := 2 * Real.pi) (n := ∞) hF (by simp) hper hpos, ?_⟩
    ext θ
    induction θ using QuotientAddGroup.induction_on with
    | H x =>
      exact (AddCircle.diffeotopyOfLift_final_apply_coe hF (by simp) hper hpos x).trans
        (hP_coe x).symm

/-- Every `P : DiffZero` admits a smooth degree-$1$ lift with strictly positive derivative. -/
theorem exists_lift_of_diffZero (P : DiffZero) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ x : ℝ, P.1 x = (F x : Torus1)) ∧
      (∀ x : ℝ, F (x + 2 * Real.pi) = F x + 2 * Real.pi) ∧ ∀ x : ℝ, 0 < deriv F x :=
  mem_diffZero_iff_exists_lift.mp P.2

/-- Any continuous lift `F` of `P : DiffZero` is `C^∞`, $2\pi$-equivariant of degree $1$, and has
strictly positive derivative everywhere. -/
theorem contDiff_and_pos_of_lift_diffZero (P : DiffZero) {F : ℝ → ℝ}
    (hFc : Continuous F) (hF_coe : ∀ x : ℝ, P.1 x = (F x : Torus1)) :
    ContDiff ℝ ∞ F ∧ (∀ x : ℝ, F (x + 2 * Real.pi) = F x + 2 * Real.pi) ∧
      ∀ x : ℝ, 0 < deriv F x := by
  have hFs : ContDiff ℝ ∞ F :=
    AddCircle.contDiff_of_comp_coe_eq (funext hF_coe) hFc P.1.contMDiff
  obtain ⟨F₀, hF₀, hF₀_coe, hper₀, hpos₀⟩ := exists_lift_of_diffZero P
  obtain ⟨c, hc⟩ := AddCircle.exists_forall_eq_add_of_lift (T := 2 * Real.pi)
    hFc hF₀.continuous fun x ↦ (hF_coe x).symm.trans (hF₀_coe x)
  have hderiv_eq (x : ℝ) : deriv F x = deriv F₀ x :=
    deriv_eq_of_lifts (hFs.differentiable (by simp)) (hF₀.differentiable (by simp))
      hF_coe hF₀_coe x
  refine ⟨hFs, fun x ↦ ?_, fun x ↦ (hderiv_eq x).symm ▸ hpos₀ x⟩
  rw [hc (x + 2 * Real.pi), hper₀ x, hc x]
  ring

/-- Canonical positive Jacobian $|DP| \in C(\mathbb{T}, \mathbb{R})$ of an orientation-preserving
smooth circle diffeomorphism $P \in \mathrm{Diff}^0(\mathbb{T})$. -/
def jacobianDiffZero (P : DiffZero) : C(Torus1, ℝ) :=
  let h := exists_lift_of_diffZero P
  let F := Classical.choose h
  have hspec := Classical.choose_spec h
  have hper' : Function.Periodic (deriv F) (2 * Real.pi) :=
    AddCircle.periodic_deriv_of_lift
      (fun x ↦ (hspec.1.differentiable (by simp) x).hasDerivAt) hspec.2.2.1
  ⟨hper'.lift, (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2
    (contDiff_deriv_infty hspec.1).continuous⟩

/-- Evaluating `jacobianDiffZero P` on `(x : Torus1)` equals `deriv F x` for any differentiable
lift `F : ℝ → ℝ` of `P`. -/
theorem jacobianDiffZero_coe_of_lift (P : DiffZero) {F : ℝ → ℝ}
    (hF : Differentiable ℝ F) (hP_coe : ∀ y : ℝ, P.1 y = (F y : Torus1)) (x : ℝ) :
    jacobianDiffZero P (x : Torus1) = deriv F x := by
  let h := exists_lift_of_diffZero P
  have hspec := Classical.choose_spec h
  change (AddCircle.periodic_deriv_of_lift
    (fun y ↦ (hspec.1.differentiable (by simp) y).hasDerivAt) hspec.2.2.1).lift (x : Torus1) =
    deriv F x
  rw [Function.Periodic.lift_coe]
  exact deriv_eq_of_lifts (hspec.1.differentiable (by simp)) hF hspec.2.1 hP_coe x

/-- Evaluating `jacobianDiffZero P` on `(x : Torus1)` for a continuous lift `F` of `P`. -/
theorem jacobianDiffZero_coe (P : DiffZero) {F : ℝ → ℝ}
    (hFc : Continuous F) (hP_coe : ∀ y : ℝ, P.1 y = (F y : Torus1)) (x : ℝ) :
    jacobianDiffZero P (x : Torus1) = deriv F x :=
  jacobianDiffZero_coe_of_lift P
    ((contDiff_and_pos_of_lift_diffZero P hFc hP_coe).1.differentiable (by simp)) hP_coe x

/-- Simp evaluation of `jacobianDiffZero` on `diffZeroOfLift`. -/
@[simp, grind =]
theorem jacobianDiffZero_diffZeroOfLift_coe (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hper : ∀ x : ℝ, F (x + 2 * Real.pi) = F x + 2 * Real.pi)
    (hpos : ∀ x : ℝ, 0 < deriv F x) (x : ℝ) :
    jacobianDiffZero (diffZeroOfLift F hF hper hpos) (x : Torus1) = deriv F x :=
  jacobianDiffZero_coe_of_lift _ (hF.differentiable (by simp))
    (diffZeroOfLift_apply_coe F hF hper hpos) x

/-- The Jacobian `jacobianDiffZero P` is strictly positive everywhere on $\mathbb{T}$. -/
theorem jacobianDiffZero_pos (P : DiffZero) (x : Torus1) : 0 < jacobianDiffZero P x := by
  obtain ⟨F, hF, hP_coe, -, hpos⟩ := exists_lift_of_diffZero P
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [jacobianDiffZero_coe_of_lift P (hF.differentiable (by simp)) hP_coe t]
  exact hpos t

/-- Nonnegativity of `jacobianDiffZero P`. -/
theorem jacobianDiffZero_nonneg (P : DiffZero) (x : Torus1) : 0 ≤ jacobianDiffZero P x :=
  (jacobianDiffZero_pos P x).le

/-- Uniform positive lower and upper bounds on `jacobianDiffZero P`. -/
theorem exists_pos_le_jacobianDiffZero_le (P : DiffZero) :
    ∃ c M : ℝ, 0 < c ∧ (∀ x : Torus1, c ≤ jacobianDiffZero P x) ∧
      ∀ x : Torus1, jacobianDiffZero P x ≤ M := by
  obtain ⟨F, hF, hP_coe, hper, hpos⟩ := exists_lift_of_diffZero P
  obtain ⟨c, M, hc, hcF, hMF⟩ := AddCircle.exists_pos_le_deriv_le_of_lift
    (fun x ↦ (hF.differentiable (by simp) x).hasDerivAt) hper
    (contDiff_deriv_infty hF).continuous hpos
  refine ⟨c, M, hc, fun θ ↦ ?_, fun θ ↦ ?_⟩ <;>
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [jacobianDiffZero_coe_of_lift P (hF.differentiable (by simp)) hP_coe x]
    solve_by_elim

/-- The Jacobian `jacobianDiffZero P` is $C^\infty$-smooth as a map $\mathbb{T} \to \mathbb{R}$. -/
theorem contMDiff_jacobianDiffZero (P : DiffZero) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (jacobianDiffZero P) := by
  obtain ⟨F, hF, hP_coe, -, -⟩ := exists_lift_of_diffZero P
  rw [← (AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) ∞).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl]
  have hcomp : (jacobianDiffZero P ∘ ((↑) : ℝ → Torus1)) = deriv F :=
    funext fun x ↦ jacobianDiffZero_coe_of_lift P (hF.differentiable (by simp)) hP_coe x
  rw [hcomp]
  exact (contDiff_deriv_infty hF).contMDiff

/-- The Jacobian of the identity diffeomorphism is identically $1$. -/
@[simp, grind =]
theorem jacobianDiffZero_one : jacobianDiffZero 1 = 1 := by
  ext θ
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [ContinuousMap.one_apply,
    jacobianDiffZero_coe_of_lift 1 differentiable_id (fun _ ↦ rfl) x, deriv_id]

/-- Chain rule for `jacobianDiffZero` on $\mathrm{Diff}^0(\mathbb{T})$:
$|D(P \circ Q)(x)| = |DP(Q(x))| \cdot |DQ(x)|$. -/
@[simp, grind =]
theorem jacobianDiffZero_mul (P Q : DiffZero) (x : Torus1) :
    jacobianDiffZero (P * Q) x = jacobianDiffZero P (Q.1 x) * jacobianDiffZero Q x := by
  obtain ⟨FP, hFP, hP_coe, -, -⟩ := exists_lift_of_diffZero P
  obtain ⟨FQ, hFQ, hQ_coe, -, -⟩ := exists_lift_of_diffZero Q
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hPQ_coe : ∀ y : ℝ, (P * Q).1 y = ((FP ∘ FQ) y : Torus1) := fun y ↦ by
    change P.1 (Q.1 y) = (FP (FQ y) : Torus1)
    rw [hQ_coe y, hP_coe (FQ y)]
  rw [jacobianDiffZero_coe_of_lift (P * Q)
      ((hFP.differentiable (by simp)).comp (hFQ.differentiable (by simp))) hPQ_coe t,
    hQ_coe t,
    jacobianDiffZero_coe_of_lift P (hFP.differentiable (by simp)) hP_coe (FQ t),
    jacobianDiffZero_coe_of_lift Q (hFQ.differentiable (by simp)) hQ_coe t,
    deriv_comp t (hFP.differentiable (by simp) (FQ t)) (hFQ.differentiable (by simp) t)]

/-- Inverse Jacobian identity: $|DP^{-1}(P(x))| \cdot |DP(x)| = 1$. -/
theorem jacobianDiffZero_inv_apply (P : DiffZero) (x : Torus1) :
    jacobianDiffZero P⁻¹ (P.1 x) * jacobianDiffZero P x = 1 := by
  have h := jacobianDiffZero_mul P⁻¹ P x
  rw [inv_mul_cancel, jacobianDiffZero_one, ContinuousMap.one_apply] at h
  exact h.symm

/-! ### 2. Half-Density Koopman Action $|DP|^{1/2}(\psi_0 \circ P)$ and $C^1 \to L^2$ Continuity -/

/-- Pointwise half-density Koopman action $(U_P \psi)(x) = |DP(x)|^{1/2} \psi(P(x))$ of a smooth
orientation-preserving circle diffeomorphism $P \in \mathrm{Diff}^0(\mathbb{T})$. -/
@[expose] def halfDensityFun (P : DiffZero) (ψ : Torus1 → ℂ) (x : Torus1) : ℂ :=
  ((jacobianDiffZero P x).sqrt : ℂ) * ψ (P.1 x)

/-- Explicit formula for `halfDensityFun`. -/
theorem halfDensityFun_def (P : DiffZero) (ψ : Torus1 → ℂ) (x : Torus1) :
    halfDensityFun P ψ x = ((jacobianDiffZero P x).sqrt : ℂ) * ψ (P.1 x) := rfl

/-- Pointwise evaluation of `halfDensityFun`. -/
@[simp, grind =]
theorem halfDensityFun_apply (P : DiffZero) (ψ : Torus1 → ℂ) (x : Torus1) :
    halfDensityFun P ψ x = ((jacobianDiffZero P x).sqrt : ℂ) * ψ (P.1 x) := rfl

/-- Action of the identity diffeomorphism on functions via `halfDensityFun`. -/
@[simp]
theorem halfDensityFun_one (ψ : Torus1 → ℂ) : halfDensityFun 1 ψ = ψ := by
  ext x
  simp [halfDensityFun]

/-- Contravariant composition law for `halfDensityFun`:
`halfDensityFun (P * Q) ψ = halfDensityFun Q (halfDensityFun P ψ)`. -/
theorem halfDensityFun_mul (P Q : DiffZero) (ψ : Torus1 → ℂ) :
    halfDensityFun (P * Q) ψ = halfDensityFun Q (halfDensityFun P ψ) := by
  ext x
  simp only [halfDensityFun_apply, jacobianDiffZero_mul,
    Real.sqrt_mul (jacobianDiffZero_nonneg P (Q.1 x)), Complex.ofReal_mul]
  change (((jacobianDiffZero P (Q.1 x)).sqrt : ℂ) * ((jacobianDiffZero Q x).sqrt : ℂ)) *
      ψ (P.1 (Q.1 x)) =
    ((jacobianDiffZero Q x).sqrt : ℂ) *
      (((jacobianDiffZero P (Q.1 x)).sqrt : ℂ) * ψ (P.1 (Q.1 x)))
  ring

/-- Left-right inverse cancellation for `halfDensityFun P⁻¹` and `halfDensityFun P`. -/
theorem halfDensityFun_inv_comp (P : DiffZero) (ψ : Torus1 → ℂ) :
    halfDensityFun P⁻¹ (halfDensityFun P ψ) = ψ := by
  rw [← halfDensityFun_mul, mul_inv_cancel, halfDensityFun_one]

/-- Right-left inverse cancellation for `halfDensityFun P` and `halfDensityFun P⁻¹`. -/
theorem halfDensityFun_comp_inv (P : DiffZero) (ψ : Torus1 → ℂ) :
    halfDensityFun P (halfDensityFun P⁻¹ ψ) = ψ := by
  rw [← halfDensityFun_mul, inv_mul_cancel, halfDensityFun_one]

private lemma norm_sq_halfDensityFun (P : DiffZero) (ψ : Torus1 → ℂ) (x : Torus1) :
    ‖halfDensityFun P ψ x‖ ^ 2 = jacobianDiffZero P x * ‖ψ (P.1 x)‖ ^ 2 := by
  rw [halfDensityFun_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (jacobianDiffZero_nonneg P x)]

private lemma qmp_haar_diffZero (P : DiffZero) :
    QuasiMeasurePreserving P.1
      (AddCircle.haarAddCircle : Measure Torus1) (AddCircle.haarAddCircle : Measure Torus1) := by
  obtain ⟨F, hF, hP_coe, hper, hpos⟩ := exists_lift_of_diffZero P
  obtain ⟨c, -, hc, hcF, -⟩ := AddCircle.exists_pos_le_deriv_le_of_lift
    (fun x ↦ (hF.differentiable (by simp) x).hasDerivAt) hper
    (contDiff_deriv_infty hF).continuous hpos
  exact QuasiMeasurePreserving.of_map_le_smul P.1.continuous.measurable
    (AddCircle.map_haarAddCircle_le_of_lift
      (fun x ↦ (hF.differentiable (by simp) x).hasDerivAt) hper hP_coe hc hcF)

private lemma qmp_vol_diffZero (P : DiffZero) :
    QuasiMeasurePreserving P.1 (volume : Measure Torus1) (volume : Measure Torus1) := by
  obtain ⟨F, hF, hP_coe, hper, hpos⟩ := exists_lift_of_diffZero P
  obtain ⟨c, -, hc, hcF, -⟩ := AddCircle.exists_pos_le_deriv_le_of_lift
    (fun x ↦ (hF.differentiable (by simp) x).hasDerivAt) hper
    (contDiff_deriv_infty hF).continuous hpos
  exact QuasiMeasurePreserving.of_map_le_smul P.1.continuous.measurable
    (AddCircle.map_volume_le_of_lift
      (fun x ↦ (hF.differentiable (by simp) x).hasDerivAt) hper hP_coe hc hcF)

private lemma norm_sq_L2_eq_integral {μ : Measure Torus1} (φ : Lp ℂ 2 μ) :
    ‖φ‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 ∂μ := by
  have h := congrArg RCLike.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x := φ))
  rw [L2.inner_def, ← integral_re (L2.integrable_inner φ φ)] at h
  have hre : RCLike.re ((RCLike.ofReal ‖φ‖ : ℂ) ^ 2) = ‖φ‖ ^ 2 := by
    rw [← map_pow, RCLike.ofReal_re]
  refine hre.symm.trans (h.symm.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)))
  change RCLike.re ⟪φ x, φ x⟫_ℂ = ‖φ x‖ ^ 2
  rw [inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re]

private lemma memLp_haar_to_vol (ψ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) :
    MemLp (fun x : Torus1 ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * ψ x)
      2 (volume : Measure Torus1) :=
  ((memLp_haarAddCircle_iff (T := 2 * Real.pi)).mp (Lp.memLp ψ)).const_mul _

private lemma memLp_vol_to_haar (ψ : Lp ℂ 2 (volume : Measure Torus1)) :
    MemLp (fun x : Torus1 ↦ ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ψ x)
      2 (AddCircle.haarAddCircle : Measure Torus1) :=
  ((memLp_haarAddCircle_iff (T := 2 * Real.pi)).mpr (Lp.memLp ψ)).const_mul _

/-- Canonical measure-rescaling $\mathbb{C}$-linear isometric equivalence
$L^2(\mathbb{T}, \mathrm{haar}) \simeq_{\mathrm{li}} L^2(\mathbb{T}, \mathrm{vol})$ multiplying by
$(2\pi)^{-1/2}$, reflecting $\mathrm{vol} = 2\pi \cdot \mathrm{haar}$. -/
def haarToVolL2Equiv :
    Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Torus1) where
  toFun ψ := (memLp_haar_to_vol ψ).toLp _
  invFun φ := (memLp_vol_to_haar φ).toLp _
  map_add' ψ₁ ψ₂ := by
    refine Lp.ext ?_
    have hvol_ac : (volume : Measure Torus1) ≪ AddCircle.haarAddCircle := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]
      exact Measure.absolutelyContinuous_of_le_smul le_rfl
    filter_upwards [(memLp_haar_to_vol (ψ₁ + ψ₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_haar_to_vol ψ₁).toLp _) ((memLp_haar_to_vol ψ₂).toLp _),
      (memLp_haar_to_vol ψ₁).coeFn_toLp, (memLp_haar_to_vol ψ₂).coeFn_toLp,
      hvol_ac.ae_eq (Lp.coeFn_add ψ₁ ψ₂)] with x h12 hadd h1 h2 hsum
    rw [h12, hadd, Pi.add_apply, h1, h2, hsum, Pi.add_apply, mul_add]
  map_smul' c ψ := by
    refine Lp.ext ?_
    have hvol_ac : (volume : Measure Torus1) ≪ AddCircle.haarAddCircle := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]
      exact Measure.absolutelyContinuous_of_le_smul le_rfl
    filter_upwards [(memLp_haar_to_vol (c • ψ)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_haar_to_vol ψ).toLp _),
      (memLp_haar_to_vol ψ).coeFn_toLp,
      hvol_ac.ae_eq (Lp.coeFn_smul c ψ)] with x hc hsmul h1 hcs
    rw [RingHom.id_apply, hc, hsmul, Pi.smul_apply, h1]
    change (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * (c • ψ) x =
      c * ((((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * ψ x)
    have hcs' : (c • ψ) x = c * ψ x := hcs
    rw [hcs']
    ring
  left_inv ψ := by
    refine Lp.ext ?_
    have hhaar_ac : (AddCircle.haarAddCircle : Measure Torus1) ≪ volume := by
      rw [AddCircle.haarAddCircle_eq_smul_volume]
      exact Measure.absolutelyContinuous_of_le_smul le_rfl
    filter_upwards [(memLp_vol_to_haar ((memLp_haar_to_vol ψ).toLp _)).coeFn_toLp,
      hhaar_ac.ae_eq (memLp_haar_to_vol ψ).coeFn_toLp] with x h1 h2
    rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr Real.two_pi_pos).ne', Complex.ofReal_one, one_mul]
  right_inv φ := by
    refine Lp.ext ?_
    have hvol_ac : (volume : Measure Torus1) ≪ AddCircle.haarAddCircle := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]
      exact Measure.absolutelyContinuous_of_le_smul le_rfl
    filter_upwards [(memLp_haar_to_vol ((memLp_vol_to_haar φ).toLp _)).coeFn_toLp,
      hvol_ac.ae_eq (memLp_vol_to_haar φ).coeFn_toLp] with x h1 h2
    rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.two_pi_pos).ne', Complex.ofReal_one, one_mul]
  norm_map' ψ := by
    have hsq_lhs : ‖(memLp_haar_to_vol ψ).toLp
        (fun x : Torus1 ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * ψ x)‖ ^ 2 =
        ∫ x, ‖(((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * ψ x‖ ^ 2 ∂(volume : Measure Torus1) := by
      rw [norm_sq_L2_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_haar_to_vol ψ).coeFn_toLp] with x hx
      rw [hx]
    have heq : ‖(memLp_haar_to_vol ψ).toLp
        (fun x : Torus1 ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * ψ x)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [hsq_lhs, norm_sq_L2_eq_integral, AddCircle.volume_eq_smul_haarAddCircle,
        integral_smul_measure, ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]
      have hint : ∫ x, ‖(((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * ψ x‖ ^ 2
          ∂(AddCircle.haarAddCircle : Measure Torus1) =
          (2 * Real.pi)⁻¹ * ∫ x, ‖ψ x‖ ^ 2 ∂(AddCircle.haarAddCircle : Measure Torus1) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        change ‖(((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * ψ x‖ ^ 2 = (2 * Real.pi)⁻¹ * ‖ψ x‖ ^ 2
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.two_pi_pos)),
          mul_pow, inv_pow, Real.sq_sqrt Real.two_pi_pos.le]
      rw [hint, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp heq

/-- Almost-everywhere evaluation of `haarToVolL2Equiv`. -/
theorem haarToVolL2Equiv_coeFn (ψ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) :
    ∀ᵐ x ∂(volume : Measure Torus1),
      haarToVolL2Equiv ψ x = (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * ψ x :=
  (memLp_haar_to_vol ψ).coeFn_toLp

/-- Almost-everywhere evaluation of `haarToVolL2Equiv.symm`. -/
theorem haarToVolL2Equiv_symm_coeFn (φ : Lp ℂ 2 (volume : Measure Torus1)) :
    ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure Torus1),
      haarToVolL2Equiv.symm φ x = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * φ x :=
  (memLp_vol_to_haar φ).coeFn_toLp

private lemma memLp_halfDensityFun_haar (P : DiffZero)
    (ψ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) :
    MemLp (halfDensityFun P ψ) 2 (AddCircle.haarAddCircle : Measure Torus1) := by
  obtain ⟨F, hF, hP_coe, hper, hpos⟩ := exists_lift_of_diffZero P
  obtain ⟨c, -, hc, hcF, -⟩ := AddCircle.exists_pos_le_deriv_le_of_lift
    (fun x ↦ (hF.differentiable (by simp) x).hasDerivAt) hper
    (contDiff_deriv_infty hF).continuous hpos
  obtain ⟨_, Mj, -, -, hMj⟩ := exists_pos_le_jacobianDiffZero_le P
  have hmap := AddCircle.map_haarAddCircle_le_of_lift
    (fun x ↦ (hF.differentiable (by simp) x).hasDerivAt) hper hP_coe hc hcF
  let ψcomp := Lp.compOfMapLeSmul ℂ P.1.continuous.measurable
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne') hmap ψ
  have hcomp_aesm : AEStronglyMeasurable (ψ ∘ P.1)
      (AddCircle.haarAddCircle : Measure Torus1) :=
    (Lp.aestronglyMeasurable ψ).comp_quasiMeasurePreserving (qmp_haar_diffZero P)
  have hcomp_mem : MemLp (ψ ∘ P.1) 2 (AddCircle.haarAddCircle : Measure Torus1) :=
    (Lp.memLp ψcomp).congr_norm hcomp_aesm
      ((Lp.coeFn_compOfMapLeSmul _ _ _ ψ).mono fun _ hx ↦ congrArg norm hx)
  have hw_cont : Continuous (fun x : Torus1 ↦ ((jacobianDiffZero P x).sqrt : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (jacobianDiffZero P).continuous)
  exact MemLp.of_le_mul hcomp_mem (c := Real.sqrt Mj)
    (hw_cont.aestronglyMeasurable.mul hcomp_aesm)
    (Eventually.of_forall fun x ↦ by
      rw [halfDensityFun_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Function.comp_apply]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hMj x)) (norm_nonneg _))

private lemma norm_toLp_halfDensityFun_haar (P : DiffZero)
    (ψ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) :
    ‖(memLp_halfDensityFun_haar P ψ).toLp (halfDensityFun P ψ)‖ = ‖ψ‖ := by
  obtain ⟨F, hF, hP_coe, hper, hpos⟩ := exists_lift_of_diffZero P
  have hchg := AddCircle.integral_haarAddCircle_deriv_smul_comp_of_lift
    (fun x ↦ (hF.differentiable (by simp) x).hasDerivAt) hper hP_coe
    (fun x ↦ (hpos x).le)
    (jacobianDiffZero_coe_of_lift P (hF.differentiable (by simp)) hP_coe)
    (fun y : Torus1 ↦ ‖ψ y‖ ^ 2)
  have heq : ‖(memLp_halfDensityFun_haar P ψ).toLp (halfDensityFun P ψ)‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_L2_eq_integral, norm_sq_L2_eq_integral, ← hchg]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_halfDensityFun_haar P ψ).coeFn_toLp] with x hx
    rw [hx, norm_sq_halfDensityFun, smul_eq_mul]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp heq

private def halfDensityHaarLinear (P : DiffZero) :
    Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1) →ₗ[ℂ]
      Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1) where
  toFun ψ := (memLp_halfDensityFun_haar P ψ).toLp (halfDensityFun P ψ)
  map_add' ψ₁ ψ₂ := by
    refine Lp.ext ?_
    filter_upwards [(memLp_halfDensityFun_haar P (ψ₁ + ψ₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_halfDensityFun_haar P ψ₁).toLp _)
        ((memLp_halfDensityFun_haar P ψ₂).toLp _),
      (memLp_halfDensityFun_haar P ψ₁).coeFn_toLp,
      (memLp_halfDensityFun_haar P ψ₂).coeFn_toLp,
      (qmp_haar_diffZero P).ae_eq_comp (Lp.coeFn_add ψ₁ ψ₂)] with x h12 hadd h1 h2 hcomp
    rw [h12, hadd, Pi.add_apply, h1, h2, halfDensityFun_apply, halfDensityFun_apply,
      halfDensityFun_apply]
    have hc' : (ψ₁ + ψ₂) (P.1 x) = ψ₁ (P.1 x) + ψ₂ (P.1 x) := hcomp
    rw [hc', mul_add]
  map_smul' c ψ := by
    refine Lp.ext ?_
    filter_upwards [(memLp_halfDensityFun_haar P (c • ψ)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_halfDensityFun_haar P ψ).toLp _),
      (memLp_halfDensityFun_haar P ψ).coeFn_toLp,
      (qmp_haar_diffZero P).ae_eq_comp (Lp.coeFn_smul c ψ)] with x hc hsmul h1 hcomp
    rw [RingHom.id_apply, hsmul, Pi.smul_apply, hc, h1, halfDensityFun_apply, halfDensityFun_apply]
    change ((jacobianDiffZero P x).sqrt : ℂ) * (c • ψ) (P.1 x) =
      c * (((jacobianDiffZero P x).sqrt : ℂ) * ψ (P.1 x))
    have hc' : (c • ψ) (P.1 x) = c * ψ (P.1 x) := hcomp
    rw [hc']
    ring

private lemma halfDensityHaarLinear_coeFn (P : DiffZero)
    (ψ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) :
    ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure Torus1),
      halfDensityHaarLinear P ψ x = halfDensityFun P ψ x :=
  (memLp_halfDensityFun_haar P ψ).coeFn_toLp

/-- Unitary ($\mathbb{C}$-linear isometric equivalence) half-density Koopman operator
$\psi_0 \mapsto |DP|^{1/2}(\psi_0 \circ P)$ on $L^2(\mathbb{T}, \mathbb{C})$ with respect to
normalized Haar measure `AddCircle.haarAddCircle`. -/
def halfDensityHaarEquiv (P : DiffZero) :
    Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1) where
  toLinearMap := halfDensityHaarLinear P
  invFun := halfDensityHaarLinear P⁻¹
  left_inv ψ := by
    change halfDensityHaarLinear P⁻¹ (halfDensityHaarLinear P ψ) = ψ
    refine Lp.ext ?_
    filter_upwards [halfDensityHaarLinear_coeFn P⁻¹ (halfDensityHaarLinear P ψ),
      (qmp_haar_diffZero P⁻¹).ae_eq_comp (halfDensityHaarLinear_coeFn P ψ)] with x h1 h2
    have h2' : halfDensityHaarLinear P ψ (P⁻¹.1 x) = halfDensityFun P ψ (P⁻¹.1 x) := h2
    rw [h1, halfDensityFun_apply, h2', ← halfDensityFun_apply P⁻¹ (halfDensityFun P ψ) x,
      halfDensityFun_inv_comp]
  right_inv ψ := by
    change halfDensityHaarLinear P (halfDensityHaarLinear P⁻¹ ψ) = ψ
    refine Lp.ext ?_
    filter_upwards [halfDensityHaarLinear_coeFn P (halfDensityHaarLinear P⁻¹ ψ),
      (qmp_haar_diffZero P).ae_eq_comp (halfDensityHaarLinear_coeFn P⁻¹ ψ)] with x h1 h2
    have h2' : halfDensityHaarLinear P⁻¹ ψ (P.1 x) = halfDensityFun P⁻¹ ψ (P.1 x) := h2
    rw [h1, halfDensityFun_apply, h2', ← halfDensityFun_apply P (halfDensityFun P⁻¹ ψ) x,
      halfDensityFun_comp_inv]
  norm_map' := norm_toLp_halfDensityFun_haar P

/-- Unitary ($\mathbb{C}$-linear isometric equivalence) half-density Koopman operator
$\psi_0 \mapsto |DP|^{1/2}(\psi_0 \circ P)$ on $L^2(\mathbb{T}, \mathbb{C})$ with respect to
circle Lebesgue volume `volume`. -/
def halfDensityVolEquiv (P : DiffZero) :
    Lp ℂ 2 (volume : Measure Torus1) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Torus1) :=
  haarToVolL2Equiv.symm.trans ((halfDensityHaarEquiv P).trans haarToVolL2Equiv)

/-- `haarToVolL2Equiv` intertwines `halfDensityHaarEquiv P` and `halfDensityVolEquiv P`. -/
theorem haarToVolL2Equiv_halfDensityHaarEquiv (P : DiffZero)
    (ψ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) :
    haarToVolL2Equiv (halfDensityHaarEquiv P ψ) =
      halfDensityVolEquiv P (haarToVolL2Equiv ψ) := by
  simp [halfDensityVolEquiv]

/-- Almost-everywhere evaluation of `halfDensityHaarEquiv`. -/
theorem halfDensityHaarEquiv_coeFn (P : DiffZero)
    (ψ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) :
    ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure Torus1),
      halfDensityHaarEquiv P ψ x = ((jacobianDiffZero P x).sqrt : ℂ) * ψ (P.1 x) :=
  (memLp_halfDensityFun_haar P ψ).coeFn_toLp

/-- Almost-everywhere evaluation of `halfDensityVolEquiv`. -/
theorem halfDensityVolEquiv_coeFn (P : DiffZero) (ψ : Lp ℂ 2 (volume : Measure Torus1)) :
    ∀ᵐ x ∂(volume : Measure Torus1),
      halfDensityVolEquiv P ψ x = ((jacobianDiffZero P x).sqrt : ℂ) * ψ (P.1 x) := by
  have hvol_ac : (volume : Measure Torus1) ≪ AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.absolutelyContinuous_of_le_smul le_rfl
  filter_upwards [haarToVolL2Equiv_coeFn (halfDensityHaarEquiv P (haarToVolL2Equiv.symm ψ)),
    hvol_ac.ae_eq (halfDensityHaarEquiv_coeFn P (haarToVolL2Equiv.symm ψ)),
    hvol_ac.ae_eq ((qmp_haar_diffZero P).ae_eq_comp (haarToVolL2Equiv_symm_coeFn ψ))]
    with x h1 h2 h3
  have h3' : haarToVolL2Equiv.symm ψ (P.1 x) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ψ (P.1 x) := h3
  change haarToVolL2Equiv (halfDensityHaarEquiv P (haarToVolL2Equiv.symm ψ)) x = _
  rw [h1, h2, h3']
  have hcancel : (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
      1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.two_pi_pos).ne',
      Complex.ofReal_one]
  linear_combination ((jacobianDiffZero P x).sqrt : ℂ) * ψ (P.1 x) * hcancel

/-- Continuous half-density Koopman action on `C(Torus1, ℂ)`. -/
@[expose] def halfDensityCMap (P : DiffZero) (g : C(Torus1, ℂ)) : C(Torus1, ℂ) where
  toFun := halfDensityFun P g
  continuous_toFun :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (jacobianDiffZero P).continuous)).mul
      (g.continuous.comp P.1.continuous)

@[simp]
theorem halfDensityCMap_apply (P : DiffZero) (g : C(Torus1, ℂ)) (x : Torus1) :
    halfDensityCMap P g x = halfDensityFun P g x := rfl

/-- Evaluation of `halfDensityHaarEquiv` on embedded continuous functions `C(Torus1, ℂ)`. -/
theorem halfDensityHaarEquiv_toLp (P : DiffZero) (g : C(Torus1, ℂ)) :
    halfDensityHaarEquiv P (ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ g) =
      ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ (halfDensityCMap P g) := by
  refine Lp.ext ?_
  filter_upwards [halfDensityHaarEquiv_coeFn P _,
    (qmp_haar_diffZero P).ae_eq_comp
      (ContinuousMap.coeFn_toLp (p := 2) (μ := (AddCircle.haarAddCircle : Measure Torus1))
        (𝕜 := ℂ) g),
    ContinuousMap.coeFn_toLp (p := 2) (μ := (AddCircle.haarAddCircle : Measure Torus1)) (𝕜 := ℂ)
      (halfDensityCMap P g)] with x h1 h2 h3
  have h2' : (ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ g) (P.1 x) =
      g (P.1 x) := h2
  rw [h1, h2', h3, halfDensityCMap_apply, halfDensityFun_apply]

/-- Evaluation of `halfDensityVolEquiv` on embedded continuous functions `C(Torus1, ℂ)`. -/
theorem halfDensityVolEquiv_toLp (P : DiffZero) (g : C(Torus1, ℂ)) :
    halfDensityVolEquiv P (ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ g) =
      ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ (halfDensityCMap P g) := by
  refine Lp.ext ?_
  filter_upwards [halfDensityVolEquiv_coeFn P _,
    (qmp_vol_diffZero P).ae_eq_comp
      (ContinuousMap.coeFn_toLp (p := 2) (μ := (volume : Measure Torus1)) (𝕜 := ℂ) g),
    ContinuousMap.coeFn_toLp (p := 2) (μ := (volume : Measure Torus1)) (𝕜 := ℂ)
      (halfDensityCMap P g)] with x h1 h2 h3
  have h2' : (ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ g) (P.1 x) = g (P.1 x) := h2
  rw [h1, h2', h3, halfDensityCMap_apply, halfDensityFun_apply]

/-- `halfDensityHaarEquiv` maps `1` to the identity linear isometry. -/
@[simp]
theorem halfDensityHaarEquiv_one :
    halfDensityHaarEquiv 1 = LinearIsometryEquiv.refl ℂ _ := by
  ext ψ : 1
  refine Lp.ext ?_
  filter_upwards [halfDensityHaarEquiv_coeFn 1 ψ] with x hx
  simp [hx]

/-- `halfDensityVolEquiv` maps `1` to the identity linear isometry. -/
@[simp]
theorem halfDensityVolEquiv_one :
    halfDensityVolEquiv 1 = LinearIsometryEquiv.refl ℂ _ := by
  ext ψ : 1
  simp [halfDensityVolEquiv]

/-- Contravariant group action law for `halfDensityHaarEquiv`:
`halfDensityHaarEquiv (P * Q) = (halfDensityHaarEquiv P).trans (halfDensityHaarEquiv Q)`. -/
theorem halfDensityHaarEquiv_mul (P Q : DiffZero) :
    halfDensityHaarEquiv (P * Q) = (halfDensityHaarEquiv P).trans (halfDensityHaarEquiv Q) := by
  ext ψ : 1
  refine Lp.ext ?_
  filter_upwards [halfDensityHaarEquiv_coeFn (P * Q) ψ,
    halfDensityHaarEquiv_coeFn Q (halfDensityHaarEquiv P ψ),
    (qmp_haar_diffZero Q).ae_eq_comp (halfDensityHaarEquiv_coeFn P ψ)] with x hPQ hQ hP
  rw [LinearIsometryEquiv.trans_apply, hPQ, hQ]
  have hP' : halfDensityHaarEquiv P ψ (Q.1 x) =
      ((jacobianDiffZero P (Q.1 x)).sqrt : ℂ) * ψ (P.1 (Q.1 x)) := hP
  rw [hP', jacobianDiffZero_mul, Real.sqrt_mul (jacobianDiffZero_nonneg P (Q.1 x)),
    Complex.ofReal_mul]
  change (((jacobianDiffZero P (Q.1 x)).sqrt : ℂ) * ((jacobianDiffZero Q x).sqrt : ℂ)) *
      ψ (P.1 (Q.1 x)) =
    ((jacobianDiffZero Q x).sqrt : ℂ) *
      (((jacobianDiffZero P (Q.1 x)).sqrt : ℂ) * ψ (P.1 (Q.1 x)))
  ring

/-- Contravariant group action law for `halfDensityVolEquiv`:
`halfDensityVolEquiv (P * Q) = (halfDensityVolEquiv P).trans (halfDensityVolEquiv Q)`. -/
theorem halfDensityVolEquiv_mul (P Q : DiffZero) :
    halfDensityVolEquiv (P * Q) = (halfDensityVolEquiv P).trans (halfDensityVolEquiv Q) := by
  ext ψ : 1
  simp [halfDensityVolEquiv, halfDensityHaarEquiv_mul]

/-- Inverse law for `halfDensityHaarEquiv`. -/
@[simp]
theorem halfDensityHaarEquiv_symm (P : DiffZero) :
    (halfDensityHaarEquiv P).symm = halfDensityHaarEquiv P⁻¹ := by
  ext ψ : 1
  refine (halfDensityHaarEquiv P).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.trans_apply,
    ← halfDensityHaarEquiv_mul, inv_mul_cancel, halfDensityHaarEquiv_one]
  rfl

/-- Inverse law for `halfDensityVolEquiv`. -/
@[simp]
theorem halfDensityVolEquiv_symm (P : DiffZero) :
    (halfDensityVolEquiv P).symm = halfDensityVolEquiv P⁻¹ := by
  ext ψ : 1
  simp [halfDensityVolEquiv]

private lemma tendsto_halfDensityCMap_of_c1
    {P_seq : ℕ → DiffZero} {P : DiffZero} {F_seq : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hFn_coe : ∀ n : ℕ, ∀ x : ℝ, (P_seq n).1 (x : Torus1) = (F_seq n x : Torus1))
    (hF_coe : ∀ x : ℝ, P.1 (x : Torus1) = (F x : Torus1))
    (hFn_cont : ∀ n, Continuous (F_seq n))
    (hF_cont : Continuous F)
    (hC0 : TendstoUniformlyOn F_seq F atTop (Icc 0 (2 * Real.pi)))
    (hC1 : TendstoUniformlyOn (fun n ↦ deriv (F_seq n)) (deriv F) atTop (Icc 0 (2 * Real.pi)))
    (g : C(Torus1, ℂ)) :
    Tendsto (fun n ↦ halfDensityCMap (P_seq n) g) atTop (𝓝 (halfDensityCMap P g)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, M, -, -, hMJ⟩ := exists_pos_le_jacobianDiffZero_le P
  have hsqrt_uc : UniformContinuousOn Real.sqrt (Icc 0 (M + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_sqrt.continuousOn
  have hg_uc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
  have hMg_pos : 0 < ‖g‖ + 1 := by positivity
  have hMs_pos : 0 < Real.sqrt (M + 1) + 1 := by positivity
  rw [Metric.uniformContinuousOn_iff] at hsqrt_uc
  obtain ⟨δ₁, hδ₁, hsqrt_est⟩ := hsqrt_uc (ε / (2 * (‖g‖ + 1))) (by positivity)
  rw [Metric.uniformContinuous_iff] at hg_uc
  obtain ⟨δ₂, hδ₂, hg_est⟩ := hg_uc (ε / (2 * (Real.sqrt (M + 1) + 1))) (by positivity)
  rw [Metric.tendstoUniformlyOn_iff] at hC0 hC1
  filter_upwards [hC0 δ₂ hδ₂, hC1 (min δ₁ 1) (lt_min hδ₁ one_pos)] with n hn0 hn1
  rw [ContinuousMap.dist_lt_iff hε]
  intro θ
  have hrep : ∃ x ∈ Icc 0 (2 * Real.pi), (x : Torus1) = θ := by
    refine ⟨(AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ), ?_, AddCircle.coe_equivIco⟩
    have hmem := (AddCircle.equivIco (2 * Real.pi) 0 θ).2
    exact ⟨hmem.1, by linarith [hmem.2]⟩
  obtain ⟨x, hx, rfl⟩ := hrep
  have hJn := jacobianDiffZero_coe (P_seq n) (hFn_cont n) (hFn_coe n) x
  have hJ := jacobianDiffZero_coe P hF_cont hF_coe x
  have h1x : dist (deriv F x) (deriv (F_seq n) x) < min δ₁ 1 := hn1 x hx
  have h0x : dist (F x) (F_seq n x) < δ₂ := hn0 x hx
  have hJM : deriv F x ∈ Icc 0 (M + 1) := by
    rw [← hJ]
    exact ⟨jacobianDiffZero_nonneg P x, (hMJ x).trans (by linarith)⟩
  have hJnM : deriv (F_seq n) x ∈ Icc 0 (M + 1) := by
    rw [← hJn]
    refine ⟨jacobianDiffZero_nonneg (P_seq n) x, ?_⟩
    have hlt1 : |deriv F x - deriv (F_seq n) x| < 1 := by
      simpa only [Real.dist_eq] using h1x.trans_le (min_le_right _ _)
    rw [← hJ, ← hJn] at hlt1
    linarith [hMJ x, abs_lt.mp hlt1]
  have hsqrt_diff : |(deriv (F_seq n) x).sqrt - (deriv F x).sqrt| < ε / (2 * (‖g‖ + 1)) := by
    have hd : dist (deriv (F_seq n) x) (deriv F x) < δ₁ := by
      rw [dist_comm]
      exact h1x.trans_le (min_le_left _ _)
    simpa only [Real.dist_eq] using hsqrt_est _ hJnM _ hJM hd
  have hP_dist : dist ((P_seq n).1 x) (P.1 x) < δ₂ := by
    rw [hFn_coe n x, hF_coe x, dist_eq_norm, ← AddCircle.coe_sub]
    refine QuotientAddGroup.norm_mk_le_norm.trans_lt ?_
    simpa only [dist_eq_norm, norm_sub_rev] using h0x
  have hg_diff : ‖g ((P_seq n).1 x) - g (P.1 x)‖ < ε / (2 * (Real.sqrt (M + 1) + 1)) := by
    simpa only [dist_eq_norm] using hg_est hP_dist
  rw [dist_eq_norm, halfDensityCMap_apply, halfDensityCMap_apply, halfDensityFun_apply,
    halfDensityFun_apply, hJn, hJ]
  have hsplit : ((deriv (F_seq n) x).sqrt : ℂ) * g ((P_seq n).1 x) -
      ((deriv F x).sqrt : ℂ) * g (P.1 x) =
      ((deriv (F_seq n) x).sqrt : ℂ) * (g ((P_seq n).1 x) - g (P.1 x)) +
        (((deriv (F_seq n) x).sqrt - (deriv F x).sqrt : ℝ) : ℂ) * g (P.1 x) := by
    push_cast
    ring
  rw [hsplit]
  have hterm1 : ‖((deriv (F_seq n) x).sqrt : ℂ) * (g ((P_seq n).1 x) - g (P.1 x))‖ < ε / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hs_le : (deriv (F_seq n) x).sqrt ≤ Real.sqrt (M + 1) + 1 :=
      (Real.sqrt_le_sqrt hJnM.2).trans (by linarith)
    calc (deriv (F_seq n) x).sqrt * ‖g ((P_seq n).1 x) - g (P.1 x)‖
      _ ≤ (Real.sqrt (M + 1) + 1) * ‖g ((P_seq n).1 x) - g (P.1 x)‖ :=
          mul_le_mul_of_nonneg_right hs_le (norm_nonneg _)
      _ < (Real.sqrt (M + 1) + 1) * (ε / (2 * (Real.sqrt (M + 1) + 1))) :=
          mul_lt_mul_of_pos_left hg_diff hMs_pos
      _ = ε / 2 := by field_simp
  have hterm2 : ‖(((deriv (F_seq n) x).sqrt - (deriv F x).sqrt : ℝ) : ℂ) * g (P.1 x)‖ < ε / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hg_le : ‖g (P.1 x)‖ ≤ ‖g‖ + 1 := (g.norm_coe_le_norm (P.1 x)).trans (by linarith)
    calc |(deriv (F_seq n) x).sqrt - (deriv F x).sqrt| * ‖g (P.1 x)‖
      _ ≤ |(deriv (F_seq n) x).sqrt - (deriv F x).sqrt| * (‖g‖ + 1) :=
          mul_le_mul_of_nonneg_left hg_le (abs_nonneg _)
      _ < (ε / (2 * (‖g‖ + 1))) * (‖g‖ + 1) :=
          mul_lt_mul_of_pos_right hsqrt_diff hMg_pos
      _ = ε / 2 := by field_simp
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **$C^1$-to-$L^2$ strong continuity (`haarAddCircle`)**: if continuous lifts `F_seq n` of
`P_seq n` converge uniformly together with their first derivatives on `[0, 2π]` to a continuous
lift `F` of `P`, then `halfDensityHaarEquiv (P_seq n) ψ₀` converges to `halfDensityHaarEquiv P ψ₀`
in $L^2$ norm for every `ψ₀`. -/
theorem tendsto_halfDensityHaarEquiv_of_c1
    {P_seq : ℕ → DiffZero} {P : DiffZero} {F_seq : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hFn_cont : ∀ n, Continuous (F_seq n)) (hF_cont : Continuous F)
    (hFn_coe : ∀ n : ℕ, ∀ x : ℝ, (P_seq n).1 (x : Torus1) = (F_seq n x : Torus1))
    (hF_coe : ∀ x : ℝ, P.1 (x : Torus1) = (F x : Torus1))
    (hC0 : TendstoUniformlyOn F_seq F atTop (Icc 0 (2 * Real.pi)))
    (hC1 : TendstoUniformlyOn (fun n ↦ deriv (F_seq n)) (deriv F) atTop (Icc 0 (2 * Real.pi)))
    (ψ₀ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) :
    Tendsto (fun n ↦ halfDensityHaarEquiv (P_seq n) ψ₀) atTop
      (𝓝 (halfDensityHaarEquiv P ψ₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd : DenseRange
      (ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ :
        C(Torus1, ℂ) → Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) :=
    ContinuousMap.toLp_denseRange ℂ (AddCircle.haarAddCircle : Measure Torus1) ℂ (by simp)
  rw [Metric.denseRange_iff] at hd
  obtain ⟨g, hg⟩ := hd ψ₀ (ε / 3) (by positivity)
  rw [dist_eq_norm] at hg
  have hcont_g :=
    ((ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ).continuous.tendsto _).comp
      (tendsto_halfDensityCMap_of_c1 hFn_coe hF_coe hFn_cont hF_cont hC0 hC1 g)
  rw [Metric.tendsto_nhds] at hcont_g
  filter_upwards [hcont_g (ε / 3) (by positivity)] with n hn
  change dist (ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ
      (halfDensityCMap (P_seq n) g))
    (ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ
      (halfDensityCMap P g)) < ε / 3 at hn
  rw [← halfDensityHaarEquiv_toLp (P_seq n) g, ← halfDensityHaarEquiv_toLp P g, dist_eq_norm] at hn
  rw [dist_eq_norm]
  set gLp := ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ g
  have hsplit : halfDensityHaarEquiv (P_seq n) ψ₀ - halfDensityHaarEquiv P ψ₀ =
      halfDensityHaarEquiv (P_seq n) (ψ₀ - gLp) +
        (halfDensityHaarEquiv (P_seq n) gLp - halfDensityHaarEquiv P gLp) +
        halfDensityHaarEquiv P (gLp - ψ₀) := by
    simp only [map_sub]
    abel
  rw [hsplit]
  have h1 : ‖halfDensityHaarEquiv (P_seq n) (ψ₀ - gLp)‖ < ε / 3 := by
    rw [LinearIsometryEquiv.norm_map]
    exact hg
  have h3 : ‖halfDensityHaarEquiv P (gLp - ψ₀)‖ < ε / 3 := by
    rw [LinearIsometryEquiv.norm_map, norm_sub_rev]
    exact hg
  calc ‖halfDensityHaarEquiv (P_seq n) (ψ₀ - gLp) +
          (halfDensityHaarEquiv (P_seq n) gLp - halfDensityHaarEquiv P gLp) +
          halfDensityHaarEquiv P (gLp - ψ₀)‖
    _ ≤ ‖halfDensityHaarEquiv (P_seq n) (ψ₀ - gLp)‖ +
          ‖halfDensityHaarEquiv (P_seq n) gLp - halfDensityHaarEquiv P gLp‖ +
          ‖halfDensityHaarEquiv P (gLp - ψ₀)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- **$C^1$-to-$L^2$ strong continuity (`volume`)**: deduced from
`tendsto_halfDensityHaarEquiv_of_c1` via the measure-rescaling isometric equivalence
`haarToVolL2Equiv`. -/
theorem tendsto_halfDensityVolEquiv_of_c1
    {P_seq : ℕ → DiffZero} {P : DiffZero} {F_seq : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hFn_cont : ∀ n, Continuous (F_seq n)) (hF_cont : Continuous F)
    (hFn_coe : ∀ n : ℕ, ∀ x : ℝ, (P_seq n).1 (x : Torus1) = (F_seq n x : Torus1))
    (hF_coe : ∀ x : ℝ, P.1 (x : Torus1) = (F x : Torus1))
    (hC0 : TendstoUniformlyOn F_seq F atTop (Icc 0 (2 * Real.pi)))
    (hC1 : TendstoUniformlyOn (fun n ↦ deriv (F_seq n)) (deriv F) atTop (Icc 0 (2 * Real.pi)))
    (ψ₀ : Lp ℂ 2 (volume : Measure Torus1)) :
    Tendsto (fun n ↦ halfDensityVolEquiv (P_seq n) ψ₀) atTop
      (𝓝 (halfDensityVolEquiv P ψ₀)) := by
  have hhaar := tendsto_halfDensityHaarEquiv_of_c1 hFn_cont hF_cont hFn_coe hF_coe hC0 hC1
    (haarToVolL2Equiv.symm ψ₀)
  have himg := (haarToVolL2Equiv.continuous.tendsto _).comp hhaar
  simpa only [Function.comp_def, haarToVolL2Equiv_halfDensityHaarEquiv,
    LinearIsometryEquiv.apply_symm_apply] using himg

/-! ### 3. Moser's Theorem on $\mathbb{T}$ and $L^2(\mathbb{T}, [0, \infty))$ Approximation -/

private lemma contDiff_primitive_lift {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    (hper : Function.Periodic r (2 * Real.pi)) (hpos : ∀ x, 0 < r x) :
    let I := ∫ t in (0 : ℝ)..2 * Real.pi, r t
    let A := fun x : ℝ ↦ (2 * Real.pi / I) * ∫ t in (0 : ℝ)..x, r t
    0 < I ∧ ContDiff ℝ ∞ A ∧ (∀ x, A (x + 2 * Real.pi) = A x + 2 * Real.pi) ∧
      ∀ x, HasDerivAt A ((2 * Real.pi / I) * r x) x := by
  intro I A
  have hI_pos : 0 < I := by
    by_contra hle
    have hzero : I = 0 := le_antisymm (not_lt.mp hle)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun t _ ↦ (hpos t).le)
    have heq0 := hper.eqOn_zero_of_intervalIntegral_eq_zero hr.continuous (a := 0)
      (fun t _ ↦ (hpos t).le) hzero ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
    exact (hpos Real.pi).ne' heq0
  have hderiv (x : ℝ) : HasDerivAt A ((2 * Real.pi / I) * r x) x :=
    ((hr.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt).const_mul (2 * Real.pi / I)
  have hsmooth : ContDiff ℝ ∞ A := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x ↦ (hderiv x).differentiableAt, ?_⟩
    rw [show deriv A = fun x ↦ (2 * Real.pi / I) * r x from funext fun x ↦ (hderiv x).deriv]
    exact contDiff_const.mul hr
  have hperA (x : ℝ) : A (x + 2 * Real.pi) = A x + 2 * Real.pi := by
    change (2 * Real.pi / I) * ∫ t in (0 : ℝ)..(x + 2 * Real.pi), r t =
      (2 * Real.pi / I) * (∫ t in (0 : ℝ)..x, r t) + 2 * Real.pi
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hr.continuous.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      (hr.continuous.intervalIntegrable (μ := volume) (2 * Real.pi) (x + 2 * Real.pi))
    have hshift : ∫ t in (2 * Real.pi)..(x + 2 * Real.pi), r t = ∫ t in (0 : ℝ)..x, r t := by
      have hc := intervalIntegral.integral_comp_add_right r (2 * Real.pi) (a := 0) (b := x)
      rw [zero_add] at hc
      exact hc.symm.trans (intervalIntegral.integral_congr fun t _ ↦ hper t)
    rw [← hsplit, hshift]
    have hI_ne : I ≠ 0 := hI_pos.ne'
    change (2 * Real.pi / I) * (I + ∫ t in (0 : ℝ)..x, r t) =
      (2 * Real.pi / I) * (∫ t in (0 : ℝ)..x, r t) + 2 * Real.pi
    field_simp
    ring
  exact ⟨hI_pos, hsmooth, hperA, hderiv⟩

/-- **Moser's theorem on $\mathbb{T}$ (`volume`)**: for any two $C^\infty$-smooth, strictly
positive profiles $\psi_0, \psi_1 \colon \mathbb{T} \to \mathbb{R}$ satisfying
$\int_{\mathbb{T}} \psi_0^2 = \int_{\mathbb{T}} \psi_1^2$, there exists
$P \in \mathrm{Diff}^0(\mathbb{T})$ such that $|DP(x)|^{1/2} \psi_0(P(x)) = \psi_1(x)$ for every
$x \in \mathbb{T}$. -/
theorem exists_diffZero_smooth_moser_vol {ψ₀ ψ₁ : Torus1 → ℝ}
    (hψ₀_smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ ψ₀) (hψ₁_smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ ψ₁)
    (hψ₀_pos : ∀ x : Torus1, 0 < ψ₀ x) (hψ₁_pos : ∀ x : Torus1, 0 < ψ₁ x)
    (hnorm : ∫ x : Torus1, (ψ₀ x) ^ 2 = ∫ x : Torus1, (ψ₁ x) ^ 2) :
    ∃ P : DiffZero, ∀ x : Torus1, (jacobianDiffZero P x).sqrt * ψ₀ (P.1 x) = ψ₁ x := by
  let r₀ : ℝ → ℝ := fun y ↦ (ψ₀ (y : Torus1)) ^ 2
  let r₁ : ℝ → ℝ := fun y ↦ (ψ₁ (y : Torus1)) ^ 2
  have hr₀_smooth : ContDiff ℝ ∞ r₀ := by
    have h0 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (ψ₀ ∘ ((↑) : ℝ → Torus1)) :=
      hψ₀_smooth.comp (AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) ∞).contMDiff
    exact h0.contDiff.pow 2
  have hr₁_smooth : ContDiff ℝ ∞ r₁ := by
    have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (ψ₁ ∘ ((↑) : ℝ → Torus1)) :=
      hψ₁_smooth.comp (AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) ∞).contMDiff
    exact h1.contDiff.pow 2
  have hr₀_per : Function.Periodic r₀ (2 * Real.pi) := fun y ↦ by
    simp only [r₀, AddCircle.coe_add_period]
  have hr₁_per : Function.Periodic r₁ (2 * Real.pi) := fun y ↦ by
    simp only [r₁, AddCircle.coe_add_period]
  have hr₀_pos (y : ℝ) : 0 < r₀ y := sq_pos_of_pos (hψ₀_pos y)
  have hr₁_pos (y : ℝ) : 0 < r₁ y := sq_pos_of_pos (hψ₁_pos y)
  obtain ⟨hI₀_pos, hA₀_smooth, hA₀_per, hA₀_deriv⟩ :=
    contDiff_primitive_lift hr₀_smooth hr₀_per hr₀_pos
  obtain ⟨_, hA₁_smooth, hA₁_per, hA₁_deriv⟩ :=
    contDiff_primitive_lift hr₁_smooth hr₁_per hr₁_pos
  set I₀ := ∫ t in (0 : ℝ)..2 * Real.pi, r₀ t
  set I₁ := ∫ t in (0 : ℝ)..2 * Real.pi, r₁ t
  have hI_eq : I₀ = I₁ := by
    have hp₀ := AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 (fun z : Torus1 ↦ (ψ₀ z) ^ 2)
    have hp₁ := AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 (fun z : Torus1 ↦ (ψ₁ z) ^ 2)
    rw [zero_add] at hp₀ hp₁
    exact hp₀.trans (hnorm.trans hp₁.symm)
  set A₀ : ℝ → ℝ := fun x ↦ (2 * Real.pi / I₀) * ∫ t in (0 : ℝ)..x, r₀ t
  set A₁ : ℝ → ℝ := fun x ↦ (2 * Real.pi / I₁) * ∫ t in (0 : ℝ)..x, r₁ t
  have hA₀_pos (x : ℝ) : 0 < (2 * Real.pi / I₀) * r₀ x :=
    mul_pos (div_pos Real.two_pi_pos hI₀_pos) (hr₀_pos x)
  obtain ⟨G₀, hG₀A₀, hA₀G₀, hG₀_per, hG₀_deriv⟩ :=
    AddCircle.exists_lift_inverse (T := 2 * Real.pi) hA₀_deriv hA₀_per hA₀_pos
  have hA₀_mono : StrictMono A₀ := strictMono_of_hasDerivAt_pos hA₀_deriv hA₀_pos
  let e₀ : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective A₀ hA₀_mono (fun y ↦ ⟨G₀ y, hA₀G₀ y⟩)
  have he₀_symm : (e₀.toHomeomorph.symm : ℝ → ℝ) = G₀ := by
    ext y
    apply hA₀_mono.injective
    have h1 : A₀ (e₀.toHomeomorph.symm y) = y := e₀.apply_symm_apply y
    rw [h1, hA₀G₀ y]
  have hG₀_smooth : ContDiff ℝ ∞ G₀ := by
    rw [← he₀_symm]
    exact e₀.toHomeomorph.contDiff_symm_deriv (fun x ↦ (hA₀_pos x).ne') hA₀_deriv hA₀_smooth
  let F : ℝ → ℝ := G₀ ∘ A₁
  have hF_smooth : ContDiff ℝ ∞ F := hG₀_smooth.comp hA₁_smooth
  have hF_per (x : ℝ) : F (x + 2 * Real.pi) = F x + 2 * Real.pi := by
    change G₀ (A₁ (x + 2 * Real.pi)) = G₀ (A₁ x) + 2 * Real.pi
    rw [hA₁_per x, hG₀_per (A₁ x)]
  have hF_hasDeriv (x : ℝ) : HasDerivAt F (r₁ x / r₀ (F x)) x := by
    have hc := (hG₀_deriv (A₁ x)).comp x (hA₁_deriv x)
    refine hc.congr_deriv ?_
    change ((2 * Real.pi / I₀) * r₀ (F x))⁻¹ * ((2 * Real.pi / I₁) * r₁ x) = r₁ x / r₀ (F x)
    rw [← hI_eq]
    have hc0 : 2 * Real.pi / I₀ ≠ 0 := (div_pos Real.two_pi_pos hI₀_pos).ne'
    have hr0_ne : r₀ (F x) ≠ 0 := (hr₀_pos (F x)).ne'
    field_simp
  have hF_pos (x : ℝ) : 0 < deriv F x := by
    rw [(hF_hasDeriv x).deriv]
    exact div_pos (hr₁_pos x) (hr₀_pos (F x))
  refine ⟨diffZeroOfLift F hF_smooth hF_per hF_pos, fun θ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [jacobianDiffZero_diffZeroOfLift_coe, diffZeroOfLift_apply_coe, (hF_hasDeriv x).deriv]
  change ((ψ₁ (x : Torus1)) ^ 2 / (ψ₀ (F x : Torus1)) ^ 2).sqrt * ψ₀ (F x : Torus1) =
    ψ₁ (x : Torus1)
  rw [← div_pow, Real.sqrt_sq (div_pos (hψ₁_pos x) (hψ₀_pos (F x))).le,
    div_mul_cancel₀ _ (hψ₀_pos (F x)).ne']

/-- **Moser's theorem on $\mathbb{T}$ (`haarAddCircle`)**: smooth strictly positive radial profiles
with equal `haarAddCircle` $L^2$ norm are intertwined by an element of
$\mathrm{Diff}^0(\mathbb{T})$. -/
theorem exists_diffZero_smooth_moser_haar {ψ₀ ψ₁ : Torus1 → ℝ}
    (hψ₀_smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ ψ₀) (hψ₁_smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ ψ₁)
    (hψ₀_pos : ∀ x : Torus1, 0 < ψ₀ x) (hψ₁_pos : ∀ x : Torus1, 0 < ψ₁ x)
    (hnorm : ∫ x : Torus1, (ψ₀ x) ^ 2 ∂AddCircle.haarAddCircle =
      ∫ x : Torus1, (ψ₁ x) ^ 2 ∂AddCircle.haarAddCircle) :
    ∃ P : DiffZero, ∀ x : Torus1, (jacobianDiffZero P x).sqrt * ψ₀ (P.1 x) = ψ₁ x := by
  refine exists_diffZero_smooth_moser_vol hψ₀_smooth hψ₁_smooth hψ₀_pos hψ₁_pos ?_
  rw [AddCircle.integral_haarAddCircle, AddCircle.integral_haarAddCircle, smul_eq_mul,
    smul_eq_mul] at hnorm
  exact mul_left_cancel₀ (inv_ne_zero Real.two_pi_pos.ne') hnorm

private lemma contMDiff_re_fourier (n : ℤ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x : Torus1 ↦ Complex.re (fourier n x)) := by
  rw [← (AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) ∞).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl]
  have hcomp : ((fun x : Torus1 ↦ Complex.re (fourier n x)) ∘ QuotientAddGroup.mk) =
      fun y : ℝ ↦
        Complex.re (Complex.exp (2 * Real.pi * Complex.I * n * y / ((2 * Real.pi : ℝ) : ℂ))) :=
    funext fun y ↦ congrArg Complex.re (fourier_coe_apply (T := 2 * Real.pi))
  rw [hcomp]
  have hlin : ContDiff ℝ ∞ (fun y : ℝ ↦
      (2 * Real.pi * Complex.I * n * (y : ℂ) / ((2 * Real.pi : ℝ) : ℂ))) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _
  exact (Complex.reCLM.contDiff.comp (Complex.contDiff_exp.comp hlin)).contMDiff

private lemma contMDiff_im_fourier (n : ℤ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x : Torus1 ↦ Complex.im (fourier n x)) := by
  rw [← (AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) ∞).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl]
  have hcomp : ((fun x : Torus1 ↦ Complex.im (fourier n x)) ∘ QuotientAddGroup.mk) =
      fun y : ℝ ↦
        Complex.im (Complex.exp (2 * Real.pi * Complex.I * n * y / ((2 * Real.pi : ℝ) : ℂ))) :=
    funext fun y ↦ congrArg Complex.im (fourier_coe_apply (T := 2 * Real.pi))
  rw [hcomp]
  have hlin : ContDiff ℝ ∞ (fun y : ℝ ↦
      (2 * Real.pi * Complex.I * n * (y : ℂ) / ((2 * Real.pi : ℝ) : ℂ))) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _
  exact (Complex.imCLM.contDiff.comp (Complex.contDiff_exp.comp hlin)).contMDiff

private lemma contMDiff_re_fourier_span {g : C(Torus1, ℂ)}
    (hg : g ∈ Submodule.span ℂ (Set.range (fourier (T := 2 * Real.pi)))) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x : Torus1 ↦ Complex.re (g x)) := by
  have hboth : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x : Torus1 ↦ Complex.re (g x)) ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x : Torus1 ↦ Complex.im (g x)) := by
    induction hg using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨n, rfl⟩ := hf
      exact ⟨contMDiff_re_fourier n, contMDiff_im_fourier n⟩
    | zero =>
      exact ⟨by simpa using contMDiff_const, by simpa using contMDiff_const⟩
    | add f₁ f₂ _ _ h₁ h₂ =>
      exact ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩
    | smul c f _ hf =>
      have hre : (fun x : Torus1 ↦ Complex.re ((c • f) x)) =
          fun x ↦ c.re * Complex.re (f x) - c.im * Complex.im (f x) := by
        ext x
        simp [Complex.mul_re]
      have him : (fun x : Torus1 ↦ Complex.im ((c • f) x)) =
          fun x ↦ c.re * Complex.im (f x) + c.im * Complex.re (f x) := by
        ext x
        simp [Complex.mul_im]
      rw [hre, him]
      exact ⟨(contMDiff_const.mul hf.1).sub (contMDiff_const.mul hf.2),
        (contMDiff_const.mul hf.2).add (contMDiff_const.mul hf.1)⟩
  exact hboth.1

private def realToLpHaar (u : Torus1 → ℝ) (hu : Continuous u) :
    Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1) :=
  ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ
    ⟨fun x ↦ (u x : ℂ), Complex.continuous_ofReal.comp hu⟩

private lemma realToLpHaar_coeFn (u : Torus1 → ℝ) (hu : Continuous u) :
    ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure Torus1),
      realToLpHaar u hu x = (u x : ℂ) :=
  ContinuousMap.coeFn_toLp (p := 2) (μ := (AddCircle.haarAddCircle : Measure Torus1)) (𝕜 := ℂ)
    ⟨fun x ↦ (u x : ℂ), Complex.continuous_ofReal.comp hu⟩

private lemma norm_realToLpHaar_sq (u : Torus1 → ℝ) (hu : Continuous u) :
    ‖realToLpHaar u hu‖ ^ 2 = ∫ x, (u x) ^ 2 ∂(AddCircle.haarAddCircle : Measure Torus1) := by
  rw [norm_sq_L2_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [realToLpHaar_coeFn u hu] with x hx
  rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma exists_smooth_pos_approx_haar
    (ψ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1))
    (hψ_real : ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure Torus1),
      (ψ x).im = 0 ∧ 0 ≤ (ψ x).re)
    (hψ_pos : 0 < ‖ψ‖) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : Torus1 → ℝ, ∃ hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ u, (∀ x, 0 < u x) ∧
      (∫ x, (u x) ^ 2 ∂(AddCircle.haarAddCircle : Measure Torus1) = ‖ψ‖ ^ 2) ∧
      ‖realToLpHaar u hu.continuous - ψ‖ < δ := by
  set η := min (δ / 4) (‖ψ‖ / 2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hd_lp : DenseRange
      (ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ :
        C(Torus1, ℂ) → Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) :=
    ContinuousMap.toLp_denseRange ℂ (AddCircle.haarAddCircle : Measure Torus1) ℂ (by simp)
  have hd_trig := hd_lp.topologicalClosure_map_submodule
    (span_fourier_closure_eq_top (T := 2 * Real.pi))
  let S := Submodule.map
    (ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ).toLinearMap
    (Submodule.span ℂ (Set.range (fourier (T := 2 * Real.pi))))
  have hmem_cl : ψ ∈ closure (S : Set (Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1))) := by
    change ψ ∈ S.topologicalClosure
    rw [hd_trig]
    trivial
  rw [Metric.mem_closure_iff] at hmem_cl
  obtain ⟨_, ⟨p, hp_span, rfl⟩, hp_dist⟩ := hmem_cl (η / 2) (by positivity)
  set pLp := ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ p
  have hp_norm : ‖pLp - ψ‖ < η / 2 := by
    rw [dist_comm, dist_eq_norm] at hp_dist
    exact hp_dist
  have hp_re_smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x : Torus1 ↦ Complex.re (p x)) :=
    contMDiff_re_fourier_span hp_span
  let a : Torus1 → ℝ := fun x ↦ |Complex.re (p x)|
  have ha_cont : Continuous a := continuous_abs.comp hp_re_smooth.continuous
  let v : Torus1 → ℝ := fun x ↦ Real.sqrt ((Complex.re (p x)) ^ 2 + (η / 2) ^ 2)
  have hv_pos (x : Torus1) : 0 < v x :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (half_pos hη)))
  have hv_smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ v := by
    rw [← (AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) ∞).contMDiff_comp_iff
      QuotientAddGroup.mk_surjective le_rfl]
    have hpre : ContDiff ℝ ∞ (fun y : ℝ ↦ (Complex.re (p (y : Torus1))) ^ 2 + (η / 2) ^ 2) := by
      have h0 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun y : ℝ ↦ Complex.re (p (y : Torus1))) :=
        hp_re_smooth.comp (AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) ∞).contMDiff
      exact (h0.contDiff.pow 2).add contDiff_const
    have hcomp_v : ContDiff ℝ ∞ (fun y : ℝ ↦ Real.sqrt ((Complex.re (p (y : Torus1))) ^ 2 +
        (η / 2) ^ 2)) := contDiff_iff_contDiffAt.mpr fun y ↦
      (Real.contDiffAt_sqrt (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_pos (half_pos hη))).ne').comp y hpre.contDiffAt
    exact hcomp_v.contMDiff
  have hv_a_le : ‖realToLpHaar v hv_smooth.continuous - realToLpHaar a ha_cont‖ ≤ η / 2 := by
    have hsq : ‖realToLpHaar v hv_smooth.continuous - realToLpHaar a ha_cont‖ ^ 2 ≤
        (η / 2) ^ 2 := by
      rw [norm_sq_L2_eq_integral]
      have hae : ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure Torus1),
          ‖(realToLpHaar v hv_smooth.continuous - realToLpHaar a ha_cont) x‖ ^ 2 ≤
            (η / 2) ^ 2 := by
        filter_upwards [Lp.coeFn_sub (realToLpHaar v hv_smooth.continuous) (realToLpHaar a ha_cont),
          realToLpHaar_coeFn v hv_smooth.continuous, realToLpHaar_coeFn a ha_cont]
          with x hsub hv_coe ha_coe
        rw [hsub, Pi.sub_apply, hv_coe, ha_coe, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
        have hlo : a x ≤ v x := by
          change |Complex.re (p x)| ≤ _
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
        have hhi : v x ≤ a x + η / 2 := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          have h1 : 0 ≤ 2 * a x * (η / 2) := by positivity
          calc (Complex.re (p x)) ^ 2 + (η / 2) ^ 2
            _ = (a x) ^ 2 + (η / 2) ^ 2 := by simp [a, sq_abs]
            _ ≤ (a x) ^ 2 + 2 * a x * (η / 2) + (η / 2) ^ 2 := by linarith
            _ = (a x + η / 2) ^ 2 := by ring
        exact pow_le_pow_left₀ (sub_nonneg.mpr hlo) (by linarith) 2
      calc ∫ x, ‖(realToLpHaar v hv_smooth.continuous - realToLpHaar a ha_cont) x‖ ^ 2
            ∂(AddCircle.haarAddCircle : Measure Torus1)
        _ ≤ ∫ _, (η / 2) ^ 2 ∂(AddCircle.haarAddCircle : Measure Torus1) :=
            integral_mono_ae
              (Lp.memLp _).norm.integrable_sq (integrable_const _) hae
        _ = (η / 2) ^ 2 := by simp
    exact le_of_sq_le_sq hsq (by positivity)
  have ha_ψ_le : ‖realToLpHaar a ha_cont - ψ‖ ≤ ‖pLp - ψ‖ := by
    have hsq : ‖realToLpHaar a ha_cont - ψ‖ ^ 2 ≤ ‖pLp - ψ‖ ^ 2 := by
      rw [norm_sq_L2_eq_integral, norm_sq_L2_eq_integral]
      refine integral_mono_ae (Lp.memLp _).norm.integrable_sq (Lp.memLp _).norm.integrable_sq ?_
      filter_upwards [hψ_real, Lp.coeFn_sub (realToLpHaar a ha_cont) ψ, Lp.coeFn_sub pLp ψ,
        realToLpHaar_coeFn a ha_cont,
        ContinuousMap.coeFn_toLp (p := 2) (μ := (AddCircle.haarAddCircle : Measure Torus1))
          (𝕜 := ℂ) p] with x ⟨him, hre_nn⟩ hsub_a hsub_p ha_coe hp_coe
      have hp_coe' : pLp x = p x := hp_coe
      rw [hsub_a, Pi.sub_apply, ha_coe, hsub_p, Pi.sub_apply, hp_coe']
      have hsub_eq : (a x : ℂ) - ψ x = ((a x - (ψ x).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [him]
      rw [hsub_eq, Complex.norm_real, Real.norm_eq_abs]
      have habs : abs (a x - (ψ x).re) ≤ ‖p x - ψ x‖ := by
        have h1 : abs (a x - (ψ x).re) = abs (abs (Complex.re (p x)) - abs (ψ x).re) := by
          rw [abs_of_nonneg hre_nn]
        have h2 : abs (abs (Complex.re (p x)) - abs (ψ x).re) ≤
            abs (Complex.re (p x) - (ψ x).re) :=
          abs_abs_sub_abs_le_abs_sub (Complex.re (p x)) (ψ x).re
        exact (h1.trans_le h2).trans (by simpa using Complex.abs_re_le_norm (p x - ψ x))
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hv_dist : ‖realToLpHaar v hv_smooth.continuous - ψ‖ < η := by
    calc ‖realToLpHaar v hv_smooth.continuous - ψ‖
      _ = ‖(realToLpHaar v hv_smooth.continuous - realToLpHaar a ha_cont) +
            (realToLpHaar a ha_cont - ψ)‖ := by abel_nf
      _ ≤ ‖realToLpHaar v hv_smooth.continuous - realToLpHaar a ha_cont‖ +
            ‖realToLpHaar a ha_cont - ψ‖ := norm_add_le _ _
      _ ≤ η / 2 + ‖pLp - ψ‖ := add_le_add hv_a_le ha_ψ_le
      _ < η / 2 + η / 2 := add_lt_add_right hp_norm _
      _ = η := add_halves η
  set vLp := realToLpHaar v hv_smooth.continuous
  have hv_norm_pos : 0 < ‖vLp‖ := by
    have htri := norm_sub_norm_le ψ vLp
    rw [norm_sub_rev] at htri
    have hη_le : η ≤ ‖ψ‖ / 2 := min_le_right _ _
    linarith
  let c : ℝ := ‖ψ‖ / ‖vLp‖
  have hc_pos : 0 < c := div_pos hψ_pos hv_norm_pos
  let u : Torus1 → ℝ := fun x ↦ c * v x
  have hu_smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ u := contMDiff_const.mul hv_smooth
  have hu_pos (x : Torus1) : 0 < u x := mul_pos hc_pos (hv_pos x)
  have hu_Lp_eq : realToLpHaar u hu_smooth.continuous = (c : ℂ) • vLp := by
    refine Lp.ext ?_
    filter_upwards [realToLpHaar_coeFn u hu_smooth.continuous, Lp.coeFn_smul (c : ℂ) vLp,
      realToLpHaar_coeFn v hv_smooth.continuous] with x hu_coe hsmul hv_coe
    have hv_coe' : vLp x = (v x : ℂ) := hv_coe
    rw [hu_coe, hsmul, Pi.smul_apply, hv_coe']
    simp [u]
  have hu_norm_sq : ∫ x, (u x) ^ 2 ∂(AddCircle.haarAddCircle : Measure Torus1) = ‖ψ‖ ^ 2 := by
    rw [← norm_realToLpHaar_sq u hu_smooth.continuous, hu_Lp_eq, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hc_pos, div_mul_cancel₀ _ hv_norm_pos.ne']
  refine ⟨u, hu_smooth, hu_pos, hu_norm_sq, ?_⟩
  have hscale_dist : ‖realToLpHaar u hu_smooth.continuous - vLp‖ = |‖ψ‖ - ‖vLp‖| := by
    rw [hu_Lp_eq, show (c : ℂ) • vLp - vLp = ((c - 1 : ℝ) : ℂ) • vLp by push_cast; module,
      norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hrew : (c - 1) * ‖vLp‖ = ‖ψ‖ - ‖vLp‖ := by
      dsimp [c]
      field_simp [hv_norm_pos.ne']
    calc |c - 1| * ‖vLp‖ = |c - 1| * |‖vLp‖| := by rw [abs_of_pos hv_norm_pos]
      _ = |(c - 1) * ‖vLp‖| := (abs_mul _ _).symm
      _ = |‖ψ‖ - ‖vLp‖| := by rw [hrew]
  have hnorm_diff : |‖ψ‖ - ‖vLp‖| < η := by
    rw [abs_sub_comm]
    exact (abs_norm_sub_norm_le vLp ψ).trans_lt hv_dist
  have hη_δ : η ≤ δ / 4 := min_le_left _ _
  calc ‖realToLpHaar u hu_smooth.continuous - ψ‖
    _ = ‖(realToLpHaar u hu_smooth.continuous - vLp) + (vLp - ψ)‖ := by abel_nf
    _ ≤ ‖realToLpHaar u hu_smooth.continuous - vLp‖ + ‖vLp - ψ‖ := norm_add_le _ _
    _ = |‖ψ‖ - ‖vLp‖| + ‖vLp - ψ‖ := by rw [hscale_dist]
    _ < η + η := add_lt_add hnorm_diff hv_dist
    _ < δ := by linarith

/-- **Moser $L^2$-density approximation on $\mathbb{T}$ (`haarAddCircle`)**: for any two
nonnegative-real-valued states $\psi_0, \psi_1 \in L^2(\mathbb{T}, [0, \infty))$ satisfying
$\|\psi_0\|_{L^2} = \|\psi_1\|_{L^2}$ and any $\varepsilon > 0$, there exists
$P \in \mathrm{Diff}^0(\mathbb{T})$ such that
$\||DP|^{1/2}(\psi_0 \circ P) - \psi_1\|_{L^2} < \varepsilon$. -/
theorem exists_diffZero_l2_approx_haar
    (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1))
    (hψ₀_real : ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure Torus1),
      (ψ₀ x).im = 0 ∧ 0 ≤ (ψ₀ x).re)
    (hψ₁_real : ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure Torus1),
      (ψ₁ x).im = 0 ∧ 0 ≤ (ψ₁ x).re)
    (hnorm : ‖ψ₀‖ = ‖ψ₁‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : DiffZero, ‖halfDensityHaarEquiv P ψ₀ - ψ₁‖ < ε := by
  rcases eq_or_lt_of_le (norm_nonneg ψ₀) with hzero | hpos₀
  · have h0 : ψ₀ = 0 := norm_eq_zero.mp hzero.symm
    have h1 : ψ₁ = 0 := norm_eq_zero.mp (hnorm.symm.trans hzero.symm)
    refine ⟨1, ?_⟩
    simp [h0, h1, hε]
  · have hpos₁ : 0 < ‖ψ₁‖ := hnorm ▸ hpos₀
    obtain ⟨u₀, hu₀, hu₀_pos, hu₀_sq, hu₀_dist⟩ :=
      exists_smooth_pos_approx_haar ψ₀ hψ₀_real hpos₀ (half_pos hε)
    obtain ⟨u₁, hu₁, hu₁_pos, hu₁_sq, hu₁_dist⟩ :=
      exists_smooth_pos_approx_haar ψ₁ hψ₁_real hpos₁ (half_pos hε)
    obtain ⟨P, hP⟩ := exists_diffZero_smooth_moser_haar hu₀ hu₁ hu₀_pos hu₁_pos
      (hu₀_sq.trans (by rw [hnorm, hu₁_sq]))
    refine ⟨P, ?_⟩
    have hP_u : halfDensityHaarEquiv P (realToLpHaar u₀ hu₀.continuous) =
        realToLpHaar u₁ hu₁.continuous := by
      rw [realToLpHaar, realToLpHaar, halfDensityHaarEquiv_toLp]
      congr 1
      ext x
      simp only [halfDensityCMap_apply, halfDensityFun_apply, ContinuousMap.coe_mk]
      rw [← Complex.ofReal_mul, hP x]
    have hsplit : halfDensityHaarEquiv P ψ₀ - ψ₁ =
        halfDensityHaarEquiv P (ψ₀ - realToLpHaar u₀ hu₀.continuous) +
          (realToLpHaar u₁ hu₁.continuous - ψ₁) := by
      rw [map_sub, hP_u]
      abel
    rw [hsplit]
    have hterm1 : ‖halfDensityHaarEquiv P (ψ₀ - realToLpHaar u₀ hu₀.continuous)‖ < ε / 2 := by
      rw [LinearIsometryEquiv.norm_map, norm_sub_rev]
      exact hu₀_dist
    calc ‖halfDensityHaarEquiv P (ψ₀ - realToLpHaar u₀ hu₀.continuous) +
            (realToLpHaar u₁ hu₁.continuous - ψ₁)‖
      _ ≤ ‖halfDensityHaarEquiv P (ψ₀ - realToLpHaar u₀ hu₀.continuous)‖ +
            ‖realToLpHaar u₁ hu₁.continuous - ψ₁‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hterm1 hu₁_dist
      _ = ε := add_halves ε

/-- **Moser $L^2$-density approximation on $\mathbb{T}$ (`volume`)**: for any two
nonnegative-real-valued states $\psi_0, \psi_1 \in L^2(\mathbb{T}, [0, \infty))$ satisfying
$\|\psi_0\|_{L^2} = \|\psi_1\|_{L^2}$ and any $\varepsilon > 0$, there exists
$P \in \mathrm{Diff}^0(\mathbb{T})$ such that
$\||DP|^{1/2}(\psi_0 \circ P) - \psi_1\|_{L^2} < \varepsilon$. -/
theorem exists_diffZero_l2_approx_vol
    (ψ₀ ψ₁ : Lp ℂ 2 (volume : Measure Torus1))
    (hψ₀_real : ∀ᵐ x ∂(volume : Measure Torus1), (ψ₀ x).im = 0 ∧ 0 ≤ (ψ₀ x).re)
    (hψ₁_real : ∀ᵐ x ∂(volume : Measure Torus1), (ψ₁ x).im = 0 ∧ 0 ≤ (ψ₁ x).re)
    (hnorm : ‖ψ₀‖ = ‖ψ₁‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : DiffZero, ‖halfDensityVolEquiv P ψ₀ - ψ₁‖ < ε := by
  have hhaar_ac : (AddCircle.haarAddCircle : Measure Torus1) ≪ volume := by
    rw [AddCircle.haarAddCircle_eq_smul_volume]
    exact Measure.absolutelyContinuous_of_le_smul le_rfl
  have h0_haar : ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure Torus1),
      (haarToVolL2Equiv.symm ψ₀ x).im = 0 ∧ 0 ≤ (haarToVolL2Equiv.symm ψ₀ x).re := by
    filter_upwards [haarToVolL2Equiv_symm_coeFn ψ₀, hhaar_ac hψ₀_real] with x hx ⟨him, hre⟩
    rw [hx]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him, mul_zero, zero_mul,
      add_zero, Complex.mul_re, sub_zero, true_and]
    exact mul_nonneg (Real.sqrt_nonneg _) hre
  have h1_haar : ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure Torus1),
      (haarToVolL2Equiv.symm ψ₁ x).im = 0 ∧ 0 ≤ (haarToVolL2Equiv.symm ψ₁ x).re := by
    filter_upwards [haarToVolL2Equiv_symm_coeFn ψ₁, hhaar_ac hψ₁_real] with x hx ⟨him, hre⟩
    rw [hx]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him, mul_zero, zero_mul,
      add_zero, Complex.mul_re, sub_zero, true_and]
    exact mul_nonneg (Real.sqrt_nonneg _) hre
  have hnorm_haar : ‖haarToVolL2Equiv.symm ψ₀‖ = ‖haarToVolL2Equiv.symm ψ₁‖ := by
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hnorm]
  obtain ⟨P, hP⟩ := exists_diffZero_l2_approx_haar _ _ h0_haar h1_haar hnorm_haar hε
  refine ⟨P, ?_⟩
  have heq : halfDensityVolEquiv P ψ₀ - ψ₁ =
      haarToVolL2Equiv (halfDensityHaarEquiv P (haarToVolL2Equiv.symm ψ₀) -
        haarToVolL2Equiv.symm ψ₁) := by
    rw [map_sub, haarToVolL2Equiv_halfDensityHaarEquiv, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
  rw [heq, LinearIsometryEquiv.norm_map]
  exact hP

end Papers.arxiv_2503_14450
