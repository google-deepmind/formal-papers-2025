module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo Gacsi, Max H. Cohen, Tamas G.
   Molnar, "Activated Backstepping with Control Barrier Functions for the Safe Navigation of
   Automated Vehicles", arXiv:2508.20822 (v1), https://arxiv.org/abs/2508.20822, DOI:
   https://doi.org/10.1109/LCSYS.2025.3577096. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20822.ControlBarrier
public import PaperLib.Analysis.Approximation.BarronRidge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# High-Relative-Degree Safety Constraints, ReCBF, and Backstepping CBF

Formalizes Section II.B of Gacsi, Cohen, and Molnar (`arXiv:2508.20822v1`):

1. **Constraint set and relative-degree-two assumption** (`constraintSet`, `dotY`, `dotPsi`,
   `decouplingMap`, `decouplingMatrix`, `HasRelDegTwoAssumption`):
   output-defined constraint set `C` (`Eq. (11)`), first time derivatives (`dotY`,
   `dotPsi`), Assumption 1 together with full-rank ↔ surjectivity ↔ trivial
   left-nullspace equivalences and the SISO bridge to `Dynamics.HasNonlinearRelativeDegreeOn`.
2. **High-order CBF (HOCBF)** (`hocbf`, `hocbf_traj_mem_constraintSet`,
   `isSafeOn_hocbf_inter_constraintSet`):
   candidate CBF (`Eq. (14)`) and invariance of `S ∩ C` along safe trajectories.
3. **Rectified CBF (ReCBF)** (`recbf`, `recbf_safeSet_subset_constraintSet`,
   `isControlBarrierFunctionWith_recbf`):
   ReLU-rectified candidate CBF (`Eq. (15)`) using `Real.relu` and validity under
   (`Eq. (16)`).
4. **Single-integrator assumption and Backstepping CBF** (`HasSingleIntAssumption`,
   `hasSingleIntAssumption_iff_singleInt_cbf`, `backsteppingCBF`,
   `isControlBarrierFunctionWith_backsteppingCBF`):
   Assumption 2, single-integrator CBF characterization, backstepping CBF
   (`Eq. (18)`), and validity under (`Eq. (19)`).

## Main declarations

* `Papers.arxiv_2508_20822.constraintSet`, `Papers.arxiv_2508_20822.dotY`,
  `Papers.arxiv_2508_20822.dotPsi`, `Papers.arxiv_2508_20822.decouplingMap`,
  `Papers.arxiv_2508_20822.decouplingMatrix`, `Papers.arxiv_2508_20822.HasRelDegTwoAssumption`
* `Papers.arxiv_2508_20822.decouplingMatrix_rank_eq_iff_surjective`,
  `Papers.arxiv_2508_20822.surjective_iff_left_nullspace_trivial`,
  `Papers.arxiv_2508_20822.hasRelDegTwoAssumption_iff_hasNonlinearRelativeDegreeOn`
* `Papers.arxiv_2508_20822.hocbf`, `Papers.arxiv_2508_20822.hocbf_traj_mem_constraintSet`,
  `Papers.arxiv_2508_20822.isSafeOn_hocbf_inter_constraintSet`
* `Papers.arxiv_2508_20822.recbf`, `Papers.arxiv_2508_20822.recbf_safeSet_subset_constraintSet`,
  `Papers.arxiv_2508_20822.isControlBarrierFunctionWith_recbf`
* `Papers.arxiv_2508_20822.HasSingleIntAssumption`,
  `Papers.arxiv_2508_20822.hasSingleIntAssumption_iff_singleInt_cbf`,
  `Papers.arxiv_2508_20822.backsteppingCBF`,
  `Papers.arxiv_2508_20822.isControlBarrierFunctionWith_backsteppingCBF`

## Source correspondence

* `lcss_cdc_2025.tex` (`arXiv:2508.20822v1`, Section II.B):
  - `Eq. (11)`: `constraintSet`.
  - Assumption 1 (`lcss_cdc_2025.tex:321`): `HasRelDegTwoAssumption`, `decouplingMap`,
    `decouplingMatrix`.
  - `Eq. (14)`: `hocbf`, `hocbf_traj_mem_constraintSet`,
    `isSafeOn_hocbf_inter_constraintSet`.
  - `Eq. (15)`–`Eq. (16)`: `recbf`,
    `isControlBarrierFunctionWith_recbf`.
  - Assumption 2 (`lcss_cdc_2025.tex:385`): `HasSingleIntAssumption`,
    `hasSingleIntAssumption_iff_singleInt_cbf`.
  - `Eq. (18)`–`Eq. (19)`: `backsteppingCBF`,
    `isControlBarrierFunctionWith_backsteppingCBF`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2508_20822

/-! ### Constraint Set, Time Derivatives, and Assumption 1 -/

section ConstraintSet

variable {E : Type*}

/-- Output-defined constraint set `C = {x | 0 ≤ ψ (y x)}` (`Eq. (11)`). -/
@[nolint defsWithUnderscore]
def constraintSet {p : ℕ} (y : E → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p) → ℝ) : Set E :=
  {x : E | 0 ≤ ψ (y x)}

theorem constraintSet_def {p : ℕ} (y : E → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p) → ℝ) :
    constraintSet y ψ = {x : E | 0 ≤ ψ (y x)} := by rfl

@[simp, grind =]
theorem mem_constraintSet_iff {p : ℕ} (y : E → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p) → ℝ) (x : E) :
    x ∈ constraintSet y ψ ↔ 0 ≤ ψ (y x) := by rfl

/-- `constraintSet y ψ` coincides with `Dynamics.safeSet (fun x ↦ ψ (y x))`. -/
theorem constraintSet_eq_safeSet {p : ℕ} (y : E → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p) → ℝ) :
    constraintSet y ψ = Dynamics.safeSet (fun x ↦ ψ (y x)) := by rfl

end ConstraintSet

section RelDegTwo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First Lie derivative of output `y` along drift `f`: `dotY f y x = L_f y(x)`. -/
@[nolint defsWithUnderscore]
noncomputable def dotY {p : ℕ} (f : E → E) (y : E → EuclideanSpace ℝ (Fin p)) (x : E) :
    EuclideanSpace ℝ (Fin p) :=
  Dynamics.lieDeriv f y x

theorem dotY_def {p : ℕ} (f : E → E) (y : E → EuclideanSpace ℝ (Fin p)) (x : E) :
    dotY f y x = Dynamics.lieDeriv f y x := by rfl

/-- Directional derivative of `ψ` along velocity `dy` at output `yVal`: `(Dψ(yVal)) dy`. -/
@[nolint defsWithUnderscore]
noncomputable def dotPsi {p : ℕ} (ψ : EuclideanSpace ℝ (Fin p) → ℝ)
    (yVal dy : EuclideanSpace ℝ (Fin p)) : ℝ :=
  fderiv ℝ ψ yVal dy

theorem dotPsi_def {p : ℕ} (ψ : EuclideanSpace ℝ (Fin p) → ℝ)
    (yVal dy : EuclideanSpace ℝ (Fin p)) :
    dotPsi ψ yVal dy = fderiv ℝ ψ yVal dy := by rfl

/-- `dotPsi ψ yVal` is linear in its second argument. -/
theorem dotPsi_sub {p : ℕ} (ψ : EuclideanSpace ℝ (Fin p) → ℝ)
    (yVal dy₁ dy₂ : EuclideanSpace ℝ (Fin p)) :
    dotPsi ψ yVal (dy₁ - dy₂) = dotPsi ψ yVal dy₁ - dotPsi ψ yVal dy₂ := by
  simp [dotPsi_def]

/-- Chain rule for `Dynamics.lieDeriv f (fun z ↦ ψ (y z)) x`. -/
theorem lieDeriv_comp_y {p : ℕ} {f : E → E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {x : E}
    (hy : DifferentiableAt ℝ y x) (hψ : DifferentiableAt ℝ ψ (y x)) :
    Dynamics.lieDeriv f (fun z ↦ ψ (y z)) x = dotPsi ψ (y x) (dotY f y x) := by
  rw [Dynamics.lieDeriv_def, show (fun z ↦ ψ (y z)) = ψ ∘ y from rfl, fderiv_comp x hψ hy,
    ContinuousLinearMap.comp_apply, dotPsi_def, dotY_def, Dynamics.lieDeriv_def]

/-- Chain rule for `(fderiv ℝ (fun z ↦ ψ (y z)) x).comp (g x)`. -/
private lemma fderiv_comp_y_comp_g {m p : ℕ} {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E}
    {y : E → EuclideanSpace ℝ (Fin p)} {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {x : E}
    (hy : DifferentiableAt ℝ y x) (hψ : DifferentiableAt ℝ ψ (y x)) :
    (fderiv ℝ (fun z ↦ ψ (y z)) x).comp (g x) =
      (fderiv ℝ ψ (y x)).comp ((fderiv ℝ y x).comp (g x)) := by
  rw [show (fun z ↦ ψ (y z)) = ψ ∘ y from rfl, fderiv_comp x hψ hy, ContinuousLinearMap.comp_assoc]

/-- Decoupling linear map `L_g L_f y(x) : ℝ^m →L[ℝ] ℝ^p` (Assumption 1). -/
@[nolint defsWithUnderscore]
noncomputable def decouplingMap {m p : ℕ} (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (y : E → EuclideanSpace ℝ (Fin p)) (x : E) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  (fderiv ℝ (dotY f y) x).comp (g x)

theorem decouplingMap_def {m p : ℕ} (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (y : E → EuclideanSpace ℝ (Fin p)) (x : E) :
    decouplingMap f g y x = (fderiv ℝ (dotY f y) x).comp (g x) := by rfl

/-- Decoupling matrix `L_g L_f y(x) ∈ ℝ^{p × m}` in the standard Euclidean bases
(Assumption 1). -/
@[nolint defsWithUnderscore]
noncomputable def decouplingMatrix {m p : ℕ} (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (y : E → EuclideanSpace ℝ (Fin p)) (x : E) :
    Matrix (Fin p) (Fin m) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin p) ℝ).toBasis (decouplingMap f g y x).toLinearMap

theorem decouplingMatrix_def {m p : ℕ} (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (y : E → EuclideanSpace ℝ (Fin p)) (x : E) :
    decouplingMatrix f g y x =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin p) ℝ).toBasis (decouplingMap f g y x).toLinearMap := by
  rfl

/-- **Assumption 1**: `L_g y(x) = 0` and `rank (L_g L_f y(x)) = p` for all
`x ∈ E_dom`. -/
@[nolint defsWithUnderscore]
def HasRelDegTwoAssumption {m p : ℕ} (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (y : E → EuclideanSpace ℝ (Fin p))
    (E_dom : Set E) : Prop :=
  ∀ x ∈ E_dom, (fderiv ℝ y x).comp (g x) = 0 ∧ (decouplingMatrix f g y x).rank = p

theorem hasRelDegTwoAssumption_def {m p : ℕ} (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (y : E → EuclideanSpace ℝ (Fin p))
    (E_dom : Set E) :
    HasRelDegTwoAssumption f g y E_dom =
      (∀ x ∈ E_dom, (fderiv ℝ y x).comp (g x) = 0 ∧ (decouplingMatrix f g y x).rank = p) := by
  rfl

@[simp, grind =]
theorem hasRelDegTwoAssumption_iff {m p : ℕ} (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (y : E → EuclideanSpace ℝ (Fin p))
    (E_dom : Set E) :
    HasRelDegTwoAssumption f g y E_dom ↔
      ∀ x ∈ E_dom, (fderiv ℝ y x).comp (g x) = 0 ∧ (decouplingMatrix f g y x).rank = p := by
  rfl

/-- Full row rank `(decouplingMatrix f g y x).rank = p` holds iff `decouplingMap f g y x` is
surjective. -/
theorem decouplingMatrix_rank_eq_iff_surjective {m p : ℕ} (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (y : E → EuclideanSpace ℝ (Fin p)) (x : E) :
    (decouplingMatrix f g y x).rank = p ↔ Function.Surjective (decouplingMap f g y x) := by
  let bm := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let bp := (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
  have hrank : (decouplingMatrix f g y x).rank =
      Module.finrank ℝ (LinearMap.range (decouplingMap f g y x).toLinearMap) := by
    rw [decouplingMatrix_def]
    change (LinearMap.toMatrix bm bp (decouplingMap f g y x).toLinearMap).rank = _
    rw [Matrix.rank_eq_finrank_range_toLin _ bp bm, Matrix.toLin_toMatrix]
  have hfinp : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = p := finrank_euclideanSpace_fin
  rw [hrank, show Function.Surjective (decouplingMap f g y x) ↔
    LinearMap.range (decouplingMap f g y x).toLinearMap = ⊤ from LinearMap.range_eq_top.symm]
  change Module.finrank ℝ (LinearMap.range (decouplingMap f g y x).toLinearMap) = p ↔ _
  constructor
  · intro h
    exact Submodule.eq_top_of_finrank_eq (h.trans hfinp.symm)
  · intro h
    rw [h, finrank_top, hfinp]

/-- A continuous linear map `L : ℝ^m →L[ℝ] ℝ^p` is surjective iff its left nullspace is trivial. -/
theorem surjective_iff_left_nullspace_trivial {m p : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
    Function.Surjective L ↔
      ∀ η : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ, η.comp L = 0 → η = 0 := by
  constructor
  · intro hsurj η hcomp
    refine ContinuousLinearMap.ext fun w ↦ ?_
    obtain ⟨u, rfl⟩ := hsurj w
    simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hcomp u
  · intro hnull
    by_contra hnot
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin p)) := LinearMap.range L.toLinearMap
    have hS_ne : S ≠ ⊤ := fun htop ↦ hnot (LinearMap.range_eq_top.mp htop)
    have hS_perp : Sᗮ ≠ ⊥ := S.orthogonal_eq_bot_iff.not.mpr hS_ne
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_perp
    have hη0 : (innerSL ℝ v).comp L = 0 := by
      refine ContinuousLinearMap.ext fun u ↦ ?_
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply]
      exact (Submodule.mem_orthogonal' S v).mp hv_mem (L u) ⟨u, rfl⟩
    have hη_eq0 := hnull (innerSL ℝ v) hη0
    have hnorm : inner ℝ v v = 0 := by
      simpa only [innerSL_apply_apply, zero_apply] using DFunLike.congr_fun hη_eq0 v
    rw [real_inner_self_eq_norm_sq] at hnorm
    exact hv_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- Under Assumption 1, the left nullspace of `decouplingMap f g y x` is `{0}`. -/
theorem HasRelDegTwoAssumption.left_nullspace_trivial {m p : ℕ} {f : E → E}
    {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E} {y : E → EuclideanSpace ℝ (Fin p)}
    {E_dom : Set E} (h : HasRelDegTwoAssumption f g y E_dom) {x : E} (hx : x ∈ E_dom)
    {η : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ} (hcomp : η.comp (decouplingMap f g y x) = 0) :
    η = 0 :=
  (surjective_iff_left_nullspace_trivial _).mp
    ((decouplingMatrix_rank_eq_iff_surjective f g y x).mp (h x hx).2) η hcomp

/-- SISO (`p = 1, m = 1`) equivalence between `HasRelDegTwoAssumption` and
`Dynamics.HasNonlinearRelativeDegreeOn ... 2` on an open set `E_dom`. -/
theorem hasRelDegTwoAssumption_iff_hasNonlinearRelativeDegreeOn {f : E → E}
    {g : E → EuclideanSpace ℝ (Fin 1) →L[ℝ] E} {y : E → EuclideanSpace ℝ (Fin 1)}
    {E_dom : Set E} (hE : IsOpen E_dom) (hy : ∀ x ∈ E_dom, DifferentiableAt ℝ y x) :
    HasRelDegTwoAssumption f g y E_dom ↔
      Dynamics.HasNonlinearRelativeDegreeOn f
        (fun x ↦ g x (EuclideanSpace.single 0 1)) (fun x ↦ y x 0) E_dom 2 := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    PiLp.proj (2 : ENNReal) (fun _ : Fin 1 ↦ ℝ) 0
  have hproj0 : ∀ v : EuclideanSpace ℝ (Fin 1), proj0 v = v 0 := fun _ ↦ rfl
  have heq_y0 : ∀ x ∈ E_dom,
      Dynamics.lieDeriv (fun z ↦ g z (EuclideanSpace.single 0 1)) (fun z ↦ y z 0) x =
        ((fderiv ℝ y x).comp (g x) (EuclideanSpace.single 0 1)) 0 := by
    intro x hx
    rw [Dynamics.lieDeriv_def]
    change fderiv ℝ (fun z ↦ proj0 (y z)) x (g x (EuclideanSpace.single 0 1)) = _
    rw [show (fun z ↦ proj0 (y z)) = proj0 ∘ y from rfl,
      fderiv_comp x proj0.differentiableAt (hy x hx), ContinuousLinearMap.comp_apply,
      proj0.fderiv, ContinuousLinearMap.comp_apply, hproj0]
  have heq_dotY0 : EqOn (fun z ↦ dotY f y z 0)
      (Dynamics.iteratedLieDeriv f 1 (fun z ↦ y z 0)) E_dom := by
    intro z hz
    dsimp only
    rw [Dynamics.iteratedLieDeriv_one, Dynamics.lieDeriv_def, dotY_def, Dynamics.lieDeriv_def]
    change fderiv ℝ y z (f z) 0 = fderiv ℝ (fun w ↦ proj0 (y w)) z (f z)
    rw [show (fun w ↦ proj0 (y w)) = proj0 ∘ y from rfl,
      fderiv_comp z proj0.differentiableAt (hy z hz), ContinuousLinearMap.comp_apply,
      proj0.fderiv, hproj0]
  have hlg_iff : ∀ x ∈ E_dom,
      (fderiv ℝ y x).comp (g x) = 0 ↔
        Dynamics.lieDeriv (fun z ↦ g z (EuclideanSpace.single 0 1))
          (Dynamics.iteratedLieDeriv f 0 (fun z ↦ y z 0)) x = 0 := by
    intro x hx
    rw [Dynamics.iteratedLieDeriv_zero, heq_y0 x hx]
    constructor
    · intro h0
      simp [h0]
    · intro h0
      refine ContinuousLinearMap.ext fun u ↦ ?_
      have hu : u = (u 0) • EuclideanSpace.single 0 (1 : ℝ) := by
        ext i
        fin_cases i
        simp
      rw [hu, map_smul]
      ext i
      fin_cases i
      change u 0 * ((fderiv ℝ y x).comp (g x) (EuclideanSpace.single 0 1)) 0 = 0
      rw [h0, mul_zero]
  have hdec_iff : ∀ x ∈ E_dom,
      (decouplingMatrix f g y x).rank = 1 ↔
        Dynamics.lieDeriv (fun z ↦ g z (EuclideanSpace.single 0 1))
          (Dynamics.iteratedLieDeriv f 1 (fun z ↦ y z 0)) x ≠ 0 := by
    intro x hx
    rw [decouplingMatrix_rank_eq_iff_surjective]
    have hfderiv_eq : fderiv ℝ (Dynamics.iteratedLieDeriv f 1 (fun z ↦ y z 0)) x =
        fderiv ℝ (fun z ↦ dotY f y z 0) x :=
      (heq_dotY0.eventuallyEq_of_mem (hE.mem_nhds hx)).symm.fderiv_eq
    have hval : Dynamics.lieDeriv (fun z ↦ g z (EuclideanSpace.single 0 1))
        (Dynamics.iteratedLieDeriv f 1 (fun z ↦ y z 0)) x =
        (decouplingMap f g y x (EuclideanSpace.single 0 1)) 0 := by
      let proj0Equiv : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
        { toLinearEquiv :=
            { toFun := fun v ↦ v 0
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl
              invFun := fun s ↦ s • EuclideanSpace.single 0 1
              left_inv := fun v ↦ by
                ext i
                fin_cases i
                simp
              right_inv := fun s ↦ by simp }
          continuous_toFun := proj0.continuous
          continuous_invFun := continuous_id.smul continuous_const }
      rw [Dynamics.lieDeriv_def, hfderiv_eq,
        show (fun z ↦ dotY f y z 0) = proj0Equiv ∘ dotY f y from rfl,
        proj0Equiv.comp_fderiv (f := dotY f y) (x := x),
        ContinuousLinearMap.comp_apply,
        decouplingMap_def, ContinuousLinearMap.comp_apply]
      rfl
    rw [hval]
    constructor
    · intro hsurj h0
      obtain ⟨u, hu⟩ := hsurj (EuclideanSpace.single 0 1)
      have hu_eq : u = (u 0) • EuclideanSpace.single 0 (1 : ℝ) := by
        ext i; fin_cases i; simp
      rw [hu_eq, map_smul] at hu
      have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hu
      simp only [PiLp.smul_apply, smul_eq_mul, h0, mul_zero, PiLp.ofLp_single] at hcoord
      have hsingle0 : (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) 0 = 1 := Pi.single_eq_same 0 1
      linarith
    · intro hne w
      refine ⟨(w 0 / (decouplingMap f g y x (EuclideanSpace.single 0 1)) 0) •
        EuclideanSpace.single 0 1, ?_⟩
      rw [map_smul]
      ext i
      fin_cases i
      simp [div_mul_cancel₀ _ hne]
  rw [hasRelDegTwoAssumption_iff, Dynamics.hasNonlinearRelativeDegreeOn_iff]
  constructor
  · intro h
    refine ⟨by norm_num, fun k hk x hx ↦ ?_, fun x hx ↦ (hdec_iff x hx).mp (h x hx).2⟩
    have hk0 : k = 0 := by omega
    subst hk0
    exact (hlg_iff x hx).mp (h x hx).1
  · rintro ⟨_, h0, h1⟩ x hx
    exact ⟨(hlg_iff x hx).mpr (h0 0 (by omega) x hx), (hdec_iff x hx).mpr (h1 x hx)⟩

end RelDegTwo

/-! ### High-Order CBF (HOCBF) -/

section HOCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- High-order CBF (`Eq. (14)`): `h(x) = dotPsi ψ (y x) (dotY f y x) + α (ψ (y x))`. -/
@[nolint defsWithUnderscore]
noncomputable def hocbf {p : ℕ} (f : E → E) (y : E → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p) → ℝ) (α : ℝ → ℝ) (x : E) : ℝ :=
  dotPsi ψ (y x) (dotY f y x) + α (ψ (y x))

theorem hocbf_def {p : ℕ} (f : E → E) (y : E → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p) → ℝ) (α : ℝ → ℝ) (x : E) :
    hocbf f y ψ α x = dotPsi ψ (y x) (dotY f y x) + α (ψ (y x)) := by rfl

/-- Along any local forward trajectory of `closedLoopField f g k` staying in `Dynamics.safeSet
(hocbf f y ψ α)` and `E_dom` where `L_g y = 0`, if `x 0 ∈ constraintSet y ψ` then
`x t ∈ constraintSet y ψ` for all `t ∈ [0, T]` (`Eq. (14)` safety on `S ∩ C`). -/
theorem hocbf_traj_mem_constraintSet {m p : ℕ} {f : E → E}
    {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {α : ℝ → ℝ} {E_dom : Set E}
    {k : E → EuclideanSpace ℝ (Fin m)}
    (hα : Dynamics.IsExtendedClassK α)
    (hy : ∀ x ∈ E_dom, DifferentiableAt ℝ y x)
    (hψ : ∀ z, DifferentiableAt ℝ ψ z)
    (hlg : ∀ x ∈ E_dom, (fderiv ℝ y x).comp (g x) = 0)
    {x₀ : E} (hx₀C : x₀ ∈ constraintSet y ψ) {T : ℝ} (hT : 0 ≤ T) {x : ℝ → E}
    (hx : ODE.IsLocalForwardODESol (closedLoopField f g k) E_dom x₀ T x)
    (hxS : ∀ t ∈ Icc 0 T, x t ∈ Dynamics.safeSet (hocbf f y ψ α)) :
    ∀ t ∈ Icc 0 T, x t ∈ constraintSet y ψ := by
  have hg_cont : ContinuousOn (fun t ↦ ψ (y (x t))) (Icc 0 T) := fun t ht ↦
    ((hψ (y (x t))).continuousAt.comp
      ((hy (x t) (hx.mem_domain ht)).continuousAt)).continuousWithinAt.comp
      (hx.continuousOn t ht) (fun _ _ ↦ mem_univ _)
  have hga : 0 ≤ ψ (y (x 0)) := by
    rw [hx.apply_zero]
    exact (mem_constraintSet_iff y ψ x₀).mp hx₀C
  have hderiv : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ ψ (y (x s))) (dotPsi ψ (y (x t)) (dotY f y (x t))) t := by
    intro t ht
    have htIcc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hxE : x t ∈ E_dom := hx.mem_domain htIcc
    have hcomp : HasDerivAt (fun s ↦ ψ (y (x s)))
        (fderiv ℝ (fun z ↦ ψ (y z)) (x t) (closedLoopField f g k (x t))) t := by
      have hf : DifferentiableAt ℝ (fun z ↦ ψ (y z)) (x t) :=
        (hψ (y (x t))).comp (x t) (hy (x t) hxE)
      simpa only [Function.comp_def] using
        hf.hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt ht)
    refine hcomp.congr_deriv ?_
    rw [closedLoopField_apply, map_add, ← Dynamics.lieDeriv_def,
      lieDeriv_comp_y (hy (x t) hxE) (hψ (y (x t)))]
    have hcomp_g := congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ ↦ L (k (x t)))
      (fderiv_comp_y_comp_g (g := g) (hy (x t) hxE) (hψ (y (x t))))
    rw [hlg (x t) hxE, ContinuousLinearMap.comp_zero, zero_apply,
      ContinuousLinearMap.comp_apply] at hcomp_g
    rw [hcomp_g, add_zero]
  have hge : ∀ t ∈ Ioo 0 T, -α (ψ (y (x t))) ≤ dotPsi ψ (y (x t)) (dotY f y (x t)) := by
    intro t ht
    have hnonneg := (Dynamics.mem_safeSet_iff _ _).mp (hxS t (Ioo_subset_Icc_self ht))
    rw [hocbf_def] at hnonneg
    linarith
  exact Dynamics.nonneg_of_hasDerivAt_ge_neg_classK hT hα hg_cont hga hderiv hge

/-- **HOCBF safety theorem** (`Eq. (14)`): if `hocbf f y ψ α` is a valid CBF witnessed by
`(α_h, E_dom)` and `k` satisfies the CBF condition, then `Dynamics.safeSet (hocbf f y ψ α) ∩
constraintSet y ψ` is safe under the closed-loop flow. -/
theorem isSafeOn_hocbf_inter_constraintSet [ProperSpace E] {m p : ℕ} {f : E → E}
    {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {α α_h : ℝ → ℝ} {E_dom : Set E}
    {k : E → EuclideanSpace ℝ (Fin m)}
    (hcbf : IsControlBarrierFunctionWith f g (hocbf f y ψ α) α_h E_dom)
    (hh : ContDiffOn ℝ 1 (hocbf f y ψ α) E_dom)
    (hf : LocallyLipschitzOn E_dom f)
    (hg : LocallyLipschitzOn E_dom g)
    (hk : LocallyLipschitzOn E_dom k)
    (hα : Dynamics.IsExtendedClassK α)
    (hy : ∀ x ∈ E_dom, DifferentiableAt ℝ y x)
    (hψ : ∀ z, DifferentiableAt ℝ ψ z)
    (hlg : ∀ x ∈ E_dom, (fderiv ℝ y x).comp (g x) = 0)
    (hsafe : ∀ x ∈ Dynamics.safeSet (hocbf f y ψ α),
      -α_h (hocbf f y ψ α x) ≤ dotH f g (hocbf f y ψ α) x (k x)) :
    IsSafeOn (closedLoopField f g k) E_dom
      (Dynamics.safeSet (hocbf f y ψ α) ∩ constraintSet y ψ) := by
  have hS := isSafeOn_of_cbf hcbf hh hf hg hk hsafe
  rw [isSafeOn_iff] at hS ⊢
  intro x₀ hx₀ T hT x hx t ht
  have hxS : ∀ τ ∈ Icc 0 T, x τ ∈ Dynamics.safeSet (hocbf f y ψ α) :=
    hS x₀ hx₀.1 T hT x hx
  exact ⟨hxS t ht, hocbf_traj_mem_constraintSet hα hy hψ hlg hx₀.2 hT hx hxS t ht⟩

end HOCBF

/-! ### Rectified CBF (ReCBF) -/

section ReCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Helper: derivative and `C^1` regularity of `s ↦ Real.relu (-γ s)` for smooth extended
class-`K` `γ` with `deriv γ s = 0 ↔ s = 0`. -/
private lemma hasDerivAt_relu_neg_classK {γ : ℝ → ℝ} (hγ : Dynamics.IsExtendedClassK γ)
    (hγ_c1 : ContDiff ℝ 1 γ) (hγ0 : ∀ s, deriv γ s = 0 ↔ s = 0) (s : ℝ) :
    HasDerivAt (fun t ↦ Real.relu (-γ t)) (if 0 ≤ s then 0 else -deriv γ s) s := by
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · split_ifs with h
    · exact absurd hs_neg (not_lt.mpr h)
    · have hev : (fun t ↦ Real.relu (-γ t)) =ᶠ[𝓝 s] fun t ↦ -γ t := by
        filter_upwards [Iio_mem_nhds hs_neg] with t ht
        exact Real.relu_of_nonneg (neg_nonneg.mpr (hγ.nonpos_of_nonpos (le_of_lt ht)))
      have hdiff : HasDerivAt (fun t ↦ -γ t) (-deriv γ s) s :=
        ((hγ_c1.differentiable one_ne_zero s).hasDerivAt).neg
      exact hdiff.congr_of_eventuallyEq hev
  · split_ifs with h
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have h0 : deriv γ 0 = 0 := (hγ0 0).mpr rfl
      have hslope_γ : Tendsto (fun t : ℝ ↦ t⁻¹ * (γ t - γ 0)) (𝓝[≠] 0) (𝓝 0) := by
        simpa only [zero_add, h0, smul_eq_mul] using
          hasDerivAt_iff_tendsto_slope_zero.mp
            (((hγ_c1.differentiable one_ne_zero 0).hasDerivAt).congr_deriv h0)
      refine squeeze_zero_norm ?_ (by simpa only [norm_zero] using hslope_γ.norm)
      intro t
      rw [zero_add, Real.relu_of_nonpos (x := -γ 0) (by rw [hγ.map_zero, neg_zero]), sub_zero,
        smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rcases le_total 0 t with ht | ht
      · rw [Real.relu_of_nonpos (x := -γ t) (neg_nonpos.mpr (hγ.nonneg_of_nonneg ht)), abs_zero]
        exact abs_nonneg _
      · rw [Real.relu_of_nonneg (x := -γ t) (neg_nonneg.mpr (hγ.nonpos_of_nonpos ht)),
          hγ.map_zero, sub_zero, abs_neg]
    · exact absurd le_rfl h
  · split_ifs with h
    · have hev : (fun t ↦ Real.relu (-γ t)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hs_pos] with t ht
        exact Real.relu_of_nonpos (neg_nonpos.mpr (hγ.nonneg_of_nonneg (le_of_lt ht)))
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    · exact absurd hs_pos.le h

private lemma contDiff_relu_neg_classK {γ : ℝ → ℝ} (hγ : Dynamics.IsExtendedClassK γ)
    (hγ_c1 : ContDiff ℝ 1 γ) (hγ0 : ∀ s, deriv γ s = 0 ↔ s = 0) :
    ContDiff ℝ 1 (fun s ↦ Real.relu (-γ s)) := by
  rw [contDiff_one_iff_deriv]
  have hderiv : ∀ s, deriv (fun t ↦ Real.relu (-γ t)) s = if 0 ≤ s then 0 else -deriv γ s :=
    fun s ↦ (hasDerivAt_relu_neg_classK hγ hγ_c1 hγ0 s).deriv
  refine ⟨fun s ↦ (hasDerivAt_relu_neg_classK hγ hγ_c1 hγ0 s).differentiableAt, ?_⟩
  rw [show deriv (fun t ↦ Real.relu (-γ t)) = fun s ↦ if 0 ≤ s then 0 else -deriv γ s from
    funext hderiv]
  refine Continuous.if_le continuous_const ((hγ_c1.continuous_deriv le_rfl).neg)
    continuous_const continuous_id fun s hs ↦ ?_
  have hs0 : s = 0 := by linarith
  subst hs0
  simp [(hγ0 0).mpr rfl]

/-- Rectified CBF (`Eq. (15)`): `h(x) = ψ(y(x)) - ReLU(-γ(r(x) - ε))` where `r = hocbf f y ψ α`. -/
@[nolint defsWithUnderscore]
noncomputable def recbf {p : ℕ} (f : E → E) (y : E → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p) → ℝ) (α γ : ℝ → ℝ) (ε : ℝ) (x : E) : ℝ :=
  ψ (y x) - Real.relu (-γ (hocbf f y ψ α x - ε))

theorem recbf_def {p : ℕ} (f : E → E) (y : E → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p) → ℝ) (α γ : ℝ → ℝ) (ε : ℝ) (x : E) :
    recbf f y ψ α γ ε x = ψ (y x) - Real.relu (-γ (hocbf f y ψ α x - ε)) := by rfl

/-- `recbf` never exceeds `ψ ∘ y`. -/
theorem recbf_le_psi_comp_y {p : ℕ} (f : E → E) (y : E → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p) → ℝ) (α γ : ℝ → ℝ) (ε : ℝ) (x : E) :
    recbf f y ψ α γ ε x ≤ ψ (y x) := by
  rw [recbf_def]
  linarith [Real.relu_nonneg (-γ (hocbf f y ψ α x - ε))]

/-- Safe set of `recbf` is contained in `constraintSet y ψ` (`S ⊂ C`). -/
theorem recbf_safeSet_subset_constraintSet {p : ℕ} (f : E → E) (y : E → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p) → ℝ) (α γ : ℝ → ℝ) (ε : ℝ) :
    Dynamics.safeSet (recbf f y ψ α γ ε) ⊆ constraintSet y ψ := fun x hx ↦
  (mem_constraintSet_iff y ψ x).mpr
    (((Dynamics.mem_safeSet_iff _ x).mp hx).trans (recbf_le_psi_comp_y f y ψ α γ ε x))

/-- Regularity (`C^1` on `E_dom`) of `recbf` (`Eq. (15)`). -/
theorem contDiffOn_recbf {p : ℕ} {f : E → E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {α γ : ℝ → ℝ} {ε : ℝ} {E_dom : Set E}
    (hy : ContDiffOn ℝ 1 y E_dom) (hdy : ContDiffOn ℝ 1 (dotY f y) E_dom)
    (hψ : ContDiff ℝ 2 ψ) (hα : ContDiff ℝ 1 α)
    (hγ_K : Dynamics.IsExtendedClassK γ) (hγ_c1 : ContDiff ℝ 1 γ)
    (hγ0 : ∀ s, deriv γ s = 0 ↔ s = 0) :
    ContDiffOn ℝ 1 (recbf f y ψ α γ ε) E_dom := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hψ_comp : ContDiffOn ℝ 1 (fun x ↦ ψ (y x)) E_dom := hψ1.comp_contDiffOn hy
  have hfψ : ContDiff ℝ 1 (fderiv ℝ ψ) :=
    hψ.fderiv_right (m := 1) (by norm_num)
  have hdot : ContDiffOn ℝ 1 (fun x ↦ dotPsi ψ (y x) (dotY f y x)) E_dom :=
    (hfψ.comp_contDiffOn hy).clm_apply hdy
  have hhocbf : ContDiffOn ℝ 1 (hocbf f y ψ α) E_dom :=
    hdot.add (hα.comp_contDiffOn hψ_comp)
  have hsub : ContDiffOn ℝ 1 (fun x ↦ hocbf f y ψ α x - ε) E_dom := hhocbf.sub contDiffOn_const
  exact hψ_comp.sub ((contDiff_relu_neg_classK hγ_K hγ_c1 hγ0).comp_contDiffOn hsub)

/-- **ReCBF validity theorem (`Eq. (15)`–`Eq. (16)`)**: under (`Eq. (16)`)
and `0 < ε`, `recbf` is a valid CBF on `Dynamics.safeSet (recbf ...) ⊆ E_dom`. -/
theorem isControlBarrierFunctionWith_recbf {m p : ℕ} {f : E → E}
    {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {α γ : ℝ → ℝ} {ε : ℝ} {E_dom : Set E}
    (hE_open : IsOpen E_dom)
    (hSE : Dynamics.safeSet (recbf f y ψ α γ ε) ⊆ E_dom)
    (hε : 0 < ε)
    (hα_K : Dynamics.IsExtendedClassK α) (hα_c1 : ContDiff ℝ 1 α)
    (hγ_K : Dynamics.IsExtendedClassK γ) (hγ_c1 : ContDiff ℝ 1 γ)
    (hγ0 : ∀ s, deriv γ s = 0 ↔ s = 0)
    (hy : ContDiffOn ℝ 1 y E_dom) (hdy : ContDiffOn ℝ 1 (dotY f y) E_dom)
    (hψ : ContDiff ℝ 2 ψ)
    (hlg : ∀ x ∈ E_dom, (fderiv ℝ y x).comp (g x) = 0)
    (hcond : ∀ x ∈ E_dom,
      (fderiv ℝ (fun z ↦ dotPsi ψ (y z) (dotY f y z)) x).comp (g x) = 0 →
        ε ≤ hocbf f y ψ α x) :
    IsControlBarrierFunctionWith f g (recbf f y ψ α γ ε) α E_dom := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hψ_comp : ContDiffOn ℝ 1 (fun x ↦ ψ (y x)) E_dom := hψ1.comp_contDiffOn hy
  have hfψ : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (m := 1) (by norm_num)
  have hdot : ContDiffOn ℝ 1 (fun x ↦ dotPsi ψ (y x) (dotY f y x)) E_dom :=
    (hfψ.comp_contDiffOn hy).clm_apply hdy
  have hhocbf : ContDiffOn ℝ 1 (hocbf f y ψ α) E_dom :=
    hdot.add (hα_c1.comp_contDiffOn hψ_comp)
  let Φ : ℝ → ℝ := fun s ↦ Real.relu (-γ s)
  have hΦ_deriv : ∀ s, HasDerivAt Φ (if 0 ≤ s then 0 else -deriv γ s) s :=
    hasDerivAt_relu_neg_classK hγ_K hγ_c1 hγ0
  refine cbf_lemma_with.mpr ⟨hE_open, hSE,
    ⟨⊤, ⊤, EReal.zero_lt_top, EReal.zero_lt_top,
      isExtendedClassKOn_extendedClassKInterval_top hα_c1.continuous hα_K,
      fun _ _ ↦ by rw [extendedClassKInterval_top]; trivial⟩,
    fun x hx ↦ ?_⟩
  have hdot_diff : DifferentiableAt ℝ (fun z ↦ dotPsi ψ (y z) (dotY f y z)) x :=
    (hdot.contDiffAt (hE_open.mem_nhds hx)).differentiableAt one_ne_zero
  have hψ_comp_diff : DifferentiableAt ℝ (fun z ↦ ψ (y z)) x :=
    (hψ_comp.contDiffAt (hE_open.mem_nhds hx)).differentiableAt one_ne_zero
  have hr_diff : DifferentiableAt ℝ (hocbf f y ψ α) x :=
    (hhocbf.contDiffAt (hE_open.mem_nhds hx)).differentiableAt one_ne_zero
  have hy_diff : DifferentiableAt ℝ y x :=
    (hy.contDiffAt (hE_open.mem_nhds hx)).differentiableAt one_ne_zero
  have hψ_diff : DifferentiableAt ℝ ψ (y x) :=
    (hψ1.differentiable one_ne_zero) (y x)
  have hΦ_at : HasDerivAt Φ (if 0 ≤ hocbf f y ψ α x - ε then 0 else
      -deriv γ (hocbf f y ψ α x - ε)) (hocbf f y ψ α x - ε) := hΦ_deriv _
  have hsub_at : HasFDerivAt (fun z ↦ hocbf f y ψ α z - ε) (fderiv ℝ (hocbf f y ψ α) x) x :=
    hr_diff.hasFDerivAt.sub_const ε
  have hΦ_comp : HasFDerivAt (fun z ↦ Φ (hocbf f y ψ α z - ε))
      ((if 0 ≤ hocbf f y ψ α x - ε then (0 : ℝ) else
        -deriv γ (hocbf f y ψ α x - ε)) • fderiv ℝ (hocbf f y ψ α) x) x := by
    simpa only [Function.comp_def] using hΦ_at.comp_hasFDerivAt x hsub_at
  have hrec_fderiv : fderiv ℝ (recbf f y ψ α γ ε) x =
      fderiv ℝ (fun z ↦ ψ (y z)) x -
        ((if 0 ≤ hocbf f y ψ α x - ε then (0 : ℝ) else
          -deriv γ (hocbf f y ψ α x - ε)) • fderiv ℝ (hocbf f y ψ α) x) :=
    (hψ_comp_diff.hasFDerivAt.sub hΦ_comp).fderiv
  have hr_fderiv : fderiv ℝ (hocbf f y ψ α) x =
      fderiv ℝ (fun z ↦ dotPsi ψ (y z) (dotY f y z)) x +
        deriv α (ψ (y x)) • fderiv ℝ (fun z ↦ ψ (y z)) x := by
    have hα_comp : HasFDerivAt (fun z ↦ α (ψ (y z)))
        (deriv α (ψ (y x)) • fderiv ℝ (fun z ↦ ψ (y z)) x) x := by
      have ha := (hα_c1.differentiable one_ne_zero (ψ (y x))).hasDerivAt
      simpa only [Function.comp_def] using ha.comp_hasFDerivAt x hψ_comp_diff.hasFDerivAt
    exact (hdot_diff.hasFDerivAt.add hα_comp).fderiv
  have hψ_g : (fderiv ℝ (fun z ↦ ψ (y z)) x).comp (g x) = 0 := by
    rw [fderiv_comp_y_comp_g hy_diff hψ_diff, hlg x hx, ContinuousLinearMap.comp_zero]
  intro hrec_g
  have hge_ε : ε ≤ hocbf f y ψ α x := by
    by_cases hsign : 0 ≤ hocbf f y ψ α x - ε
    · linarith
    · have hcoef_ne : (if 0 ≤ hocbf f y ψ α x - ε then (0 : ℝ) else
          -deriv γ (hocbf f y ψ α x - ε)) ≠ 0 := by
        split_ifs
        rw [neg_ne_zero, ne_eq, hγ0]
        exact sub_ne_zero.mpr (ne_of_lt (by linarith))
      have hcomp_prod : (-(if 0 ≤ hocbf f y ψ α x - ε then (0 : ℝ) else
            -deriv γ (hocbf f y ψ α x - ε))) •
          ((fderiv ℝ (fun z ↦ dotPsi ψ (y z) (dotY f y z)) x).comp (g x)) = 0 := by
        ext u
        have hu := DFunLike.congr_fun hrec_g u
        rw [hrec_fderiv, ContinuousLinearMap.sub_comp, hψ_g, zero_sub, hr_fderiv,
          ContinuousLinearMap.smul_comp, ContinuousLinearMap.add_comp,
          ContinuousLinearMap.smul_comp, hψ_g, smul_zero, add_zero, ← neg_smul] at hu
        exact hu
      have hdot_g : (fderiv ℝ (fun z ↦ dotPsi ψ (y z) (dotY f y z)) x).comp (g x) = 0 :=
        smul_eq_zero.mp hcomp_prod |>.resolve_left (neg_ne_zero.mpr hcoef_ne)
      exact hcond x hx hdot_g
  have hsub_nonneg : 0 ≤ hocbf f y ψ α x - ε := sub_nonneg.mpr hge_ε
  have hΦ_zero : Φ (hocbf f y ψ α x - ε) = 0 :=
    Real.relu_of_nonpos (neg_nonpos.mpr (hγ_K.nonneg_of_nonneg hsub_nonneg))
  have hrec_eq : recbf f y ψ α γ ε x = ψ (y x) := by
    rw [recbf_def]
    change ψ (y x) - Φ (hocbf f y ψ α x - ε) = ψ (y x)
    rw [hΦ_zero, sub_zero]
  have hlie_rec : Dynamics.lieDeriv f (recbf f y ψ α γ ε) x =
      dotPsi ψ (y x) (dotY f y x) := by
    rw [Dynamics.lieDeriv_def, hrec_fderiv, sub_apply, smul_apply]
    split_ifs
    rw [zero_smul, sub_zero, ← Dynamics.lieDeriv_def, lieDeriv_comp_y hy_diff hψ_diff]
  rw [hrec_eq, hlie_rec]
  have hr_pos : 0 < hocbf f y ψ α x := lt_of_lt_of_le hε hge_ε
  rw [hocbf_def] at hr_pos
  linarith

end ReCBF

/-! ### Single-Integrator Assumption and Backstepping CBF -/

section SingleIntAssumption

variable {E : Type*}

/-- **Assumption 2**: `∂ψ/∂y(y x) = 0 → ψ(y x) > 0` for all `x ∈ E_dom`. -/
@[nolint defsWithUnderscore]
def HasSingleIntAssumption {p : ℕ} (y : E → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p) → ℝ) (E_dom : Set E) : Prop :=
  ∀ x ∈ E_dom, fderiv ℝ ψ (y x) = 0 → 0 < ψ (y x)

theorem hasSingleIntAssumption_def {p : ℕ} (y : E → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p) → ℝ) (E_dom : Set E) :
    HasSingleIntAssumption y ψ E_dom =
      (∀ x ∈ E_dom, fderiv ℝ ψ (y x) = 0 → 0 < ψ (y x)) := by rfl

@[simp, grind =]
theorem hasSingleIntAssumption_iff {p : ℕ} (y : E → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p) → ℝ) (E_dom : Set E) :
    HasSingleIntAssumption y ψ E_dom ↔
      ∀ x ∈ E_dom, fderiv ℝ ψ (y x) = 0 → 0 < ψ (y x) := by rfl

end SingleIntAssumption

section Backstepping

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single-integrator CBF characterization (Assumption 2): `ψ` satisfies the single-integrator
CBF condition on `Y_dom` iff `∂ψ/∂y(z) = 0 → ψ(z) > 0` on `Y_dom`. -/
theorem hasSingleIntAssumption_iff_singleInt_cbf {p : ℕ}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {α : ℝ → ℝ} {Y_dom : Set (EuclideanSpace ℝ (Fin p))}
    (hY_open : IsOpen Y_dom) (hSY : Dynamics.safeSet ψ ⊆ Y_dom)
    (hα_cont : Continuous α) (hα_K : Dynamics.IsExtendedClassK α) :
    HasSingleIntAssumption (fun z : EuclideanSpace ℝ (Fin p) ↦ z) ψ Y_dom ↔
      IsControlBarrierFunctionWith (0 : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
        (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))) ψ α Y_dom := by
  rw [cbf_lemma_with, hasSingleIntAssumption_iff]
  have hI : ∃ b a : EReal, 0 < b ∧ 0 < a ∧
      IsExtendedClassKOn α (extendedClassKInterval b a) ∧
      ∀ z ∈ Y_dom, ψ z ∈ extendedClassKInterval b a :=
    ⟨⊤, ⊤, EReal.zero_lt_top, EReal.zero_lt_top,
      isExtendedClassKOn_extendedClassKInterval_top hα_cont hα_K,
      fun _ _ ↦ by rw [extendedClassKInterval_top]; trivial⟩
  simp only [hY_open, hSY, hI, true_and, ContinuousLinearMap.comp_id,
    Dynamics.lieDeriv_zero_field]
  refine forall₂_congr fun z _ ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · intro hz
    linarith [hα_K.pos_of_pos hz]
  · intro hlt
    by_contra hnot
    have hnonpos : α (ψ z) ≤ 0 := hα_K.nonpos_of_nonpos (not_lt.mp hnot)
    linarith

/-- Backstepping CBF (`Eq. (18)`):
`h(x) = ψ(y(x)) - (1 / (2 * μ)) * ‖dotY f y x - κ(y(x))‖ ^ 2`. -/
@[nolint defsWithUnderscore]
noncomputable def backsteppingCBF {p : ℕ} (f : E → E) (y : E → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p) → ℝ) (κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (μ : ℝ) (x : E) : ℝ :=
  ψ (y x) - (1 / (2 * μ)) * ‖dotY f y x - κ (y x)‖ ^ 2

theorem backsteppingCBF_def {p : ℕ} (f : E → E) (y : E → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p) → ℝ) (κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (μ : ℝ) (x : E) :
    backsteppingCBF f y ψ κ μ x = ψ (y x) - (1 / (2 * μ)) * ‖dotY f y x - κ (y x)‖ ^ 2 := by rfl

/-- `backsteppingCBF` never exceeds `ψ ∘ y` for `0 < μ`. -/
theorem backsteppingCBF_le_psi_comp_y {p : ℕ} (f : E → E) (y : E → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p) → ℝ) (κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    {μ : ℝ} (hμ : 0 < μ) (x : E) :
    backsteppingCBF f y ψ κ μ x ≤ ψ (y x) := by
  rw [backsteppingCBF_def]
  have hnonneg : 0 ≤ (1 / (2 * μ)) * ‖dotY f y x - κ (y x)‖ ^ 2 := by positivity
  linarith

/-- Safe set of `backsteppingCBF` is contained in `constraintSet y ψ` (`S ⊂ C`). -/
theorem backsteppingCBF_safeSet_subset_constraintSet {p : ℕ} (f : E → E)
    (y : E → EuclideanSpace ℝ (Fin p)) (ψ : EuclideanSpace ℝ (Fin p) → ℝ)
    (κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) {μ : ℝ} (hμ : 0 < μ) :
    Dynamics.safeSet (backsteppingCBF f y ψ κ μ) ⊆ constraintSet y ψ := fun x hx ↦
  (mem_constraintSet_iff y ψ x).mpr
    (((Dynamics.mem_safeSet_iff _ x).mp hx).trans (backsteppingCBF_le_psi_comp_y f y ψ κ hμ x))

/-- Regularity (`C^1` on `E_dom`) of `backsteppingCBF` (`Eq. (18)`). -/
theorem contDiffOn_backsteppingCBF {p : ℕ} {f : E → E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {μ : ℝ} {E_dom : Set E}
    (hy : ContDiffOn ℝ 1 y E_dom) (hdy : ContDiffOn ℝ 1 (dotY f y) E_dom)
    (hψ : ContDiff ℝ 1 ψ) (hκ : ContDiff ℝ 1 κ) :
    ContDiffOn ℝ 1 (backsteppingCBF f y ψ κ μ) E_dom := by
  have hψ_comp : ContDiffOn ℝ 1 (fun x ↦ ψ (y x)) E_dom := hψ.comp_contDiffOn hy
  have hκ_comp : ContDiffOn ℝ 1 (fun x ↦ κ (y x)) E_dom := hκ.comp_contDiffOn hy
  have hsq : ContDiffOn ℝ 1 (fun x ↦ ‖dotY f y x - κ (y x)‖ ^ 2) E_dom :=
    (hdy.sub hκ_comp).norm_sq ℝ
  exact hψ_comp.sub (contDiffOn_const.mul hsq)

/-- **Backstepping CBF validity theorem (`Eq. (18)`–`Eq. (19)`)**: under Assumption 1 and
top-dynamics virtual controller condition (`Eq. (19)`), `backsteppingCBF` is a valid CBF on
`E_dom`. -/
theorem isControlBarrierFunctionWith_backsteppingCBF {m p : ℕ} {f : E → E}
    {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {α : ℝ → ℝ} {μ : ℝ} {E_dom : Set E}
    (hE_open : IsOpen E_dom)
    (hSE : Dynamics.safeSet (backsteppingCBF f y ψ κ μ) ⊆ E_dom)
    (hμ : 0 < μ)
    (hα_cont : Continuous α) (hα_K : Dynamics.IsExtendedClassK α)
    (hy : ContDiffOn ℝ 1 y E_dom) (hdy : ContDiffOn ℝ 1 (dotY f y) E_dom)
    (hψ : ContDiff ℝ 1 ψ) (hκ : ContDiff ℝ 1 κ)
    (hreldeg : HasRelDegTwoAssumption f g y E_dom)
    (htop : ∀ x ∈ E_dom, -α (ψ (y x)) < dotPsi ψ (y x) (κ (y x))) :
    IsControlBarrierFunctionWith f g (backsteppingCBF f y ψ κ μ) α E_dom := by
  refine cbf_lemma_with.mpr ⟨hE_open, hSE,
    ⟨⊤, ⊤, EReal.zero_lt_top, EReal.zero_lt_top,
      isExtendedClassKOn_extendedClassKInterval_top hα_cont hα_K,
      fun _ _ ↦ by rw [extendedClassKInterval_top]; trivial⟩,
    fun x hx ↦ ?_⟩
  have hy_diff : DifferentiableAt ℝ y x :=
    (hy.contDiffAt (hE_open.mem_nhds hx)).differentiableAt one_ne_zero
  have hdy_diff : DifferentiableAt ℝ (dotY f y) x :=
    (hdy.contDiffAt (hE_open.mem_nhds hx)).differentiableAt one_ne_zero
  have hψ_diff : DifferentiableAt ℝ ψ (y x) := hψ.differentiable one_ne_zero (y x)
  have hκ_diff : DifferentiableAt ℝ κ (y x) := hκ.differentiable one_ne_zero (y x)
  have hψ_comp_diff : DifferentiableAt ℝ (fun z ↦ ψ (y z)) x := hψ_diff.comp x hy_diff
  have hκ_comp_diff : DifferentiableAt ℝ (fun z ↦ κ (y z)) x := hκ_diff.comp x hy_diff
  let err : E → EuclideanSpace ℝ (Fin p) := fun z ↦ dotY f y z - κ (y z)
  have herr_diff : DifferentiableAt ℝ err x := hdy_diff.sub hκ_comp_diff
  have hsq_at : HasFDerivAt (fun z ↦ ‖err z‖ ^ 2)
      (2 • (innerSL ℝ (err x)).comp (fderiv ℝ err x)) x :=
    herr_diff.hasFDerivAt.norm_sq
  have hscaled_at : HasFDerivAt (fun z ↦ (1 / (2 * μ)) * ‖err z‖ ^ 2)
      ((1 / (2 * μ)) • (2 • (innerSL ℝ (err x)).comp (fderiv ℝ err x))) x :=
    hsq_at.const_mul (1 / (2 * μ))
  have hback_fderiv : fderiv ℝ (backsteppingCBF f y ψ κ μ) x =
      fderiv ℝ (fun z ↦ ψ (y z)) x -
        (1 / (2 * μ)) • (2 • (innerSL ℝ (err x)).comp (fderiv ℝ err x)) :=
    (hψ_comp_diff.hasFDerivAt.sub hscaled_at).fderiv
  have hlg0 : (fderiv ℝ y x).comp (g x) = 0 := (hreldeg x hx).1
  have hψ_g : (fderiv ℝ (fun z ↦ ψ (y z)) x).comp (g x) = 0 := by
    rw [fderiv_comp_y_comp_g hy_diff hψ_diff, hlg0, ContinuousLinearMap.comp_zero]
  have hκ_g : (fderiv ℝ (fun z ↦ κ (y z)) x).comp (g x) = 0 := by
    rw [show (fun z ↦ κ (y z)) = κ ∘ y from rfl, fderiv_comp x hκ_diff hy_diff,
      ContinuousLinearMap.comp_assoc, hlg0, ContinuousLinearMap.comp_zero]
  have herr_g : (fderiv ℝ err x).comp (g x) = decouplingMap f g y x := by
    have herr_fd : fderiv ℝ err x = fderiv ℝ (dotY f y) x - fderiv ℝ (fun z ↦ κ (y z)) x :=
      fderiv_sub hdy_diff hκ_comp_diff
    rw [herr_fd, ContinuousLinearMap.sub_comp, hκ_g, sub_zero, decouplingMap_def]
  intro hback_g
  have hsurj : Function.Surjective (decouplingMap f g y x) :=
    (decouplingMatrix_rank_eq_iff_surjective f g y x).mp (hreldeg x hx).2
  have herr0 : err x = 0 := by
    by_contra hne
    obtain ⟨u, hu⟩ := hsurj (err x)
    have hval := DFunLike.congr_fun hback_g u
    rw [ContinuousLinearMap.comp_apply, hback_fderiv, sub_apply,
      show (fderiv ℝ (fun z ↦ ψ (y z)) x) (g x u) = 0 from
        DFunLike.congr_fun hψ_g u,
      zero_sub, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
      show (fderiv ℝ err x) (g x u) = decouplingMap f g y x u from
        DFunLike.congr_fun herr_g u,
      hu, innerSL_apply_apply, real_inner_self_eq_norm_sq, zero_apply] at hval
    have hnorm_pos : 0 < ‖err x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hsimp : -((1 / (2 * μ)) • ((2 : ℕ) • ‖err x‖ ^ 2)) = -(‖err x‖ ^ 2 / μ) := by
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      field_simp [hμ_ne]
    rw [hsimp, neg_eq_zero, div_eq_zero_iff] at hval
    rcases hval with h0 | h0
    · exact hnorm_pos.ne' h0
    · exact hμ_ne h0
  have hdy_eq : dotY f y x = κ (y x) := sub_eq_zero.mp herr0
  have hback_eq : backsteppingCBF f y ψ κ μ x = ψ (y x) := by
    rw [backsteppingCBF_def]
    change ψ (y x) - (1 / (2 * μ)) * ‖err x‖ ^ 2 = ψ (y x)
    rw [herr0, norm_zero, sq, mul_zero, mul_zero, sub_zero]
  have hlie_back : Dynamics.lieDeriv f (backsteppingCBF f y ψ κ μ) x =
      dotPsi ψ (y x) (κ (y x)) := by
    rw [Dynamics.lieDeriv_def, hback_fderiv, sub_apply, smul_apply, smul_apply,
      ContinuousLinearMap.comp_apply, herr0, innerSL_apply_apply, inner_zero_left,
      smul_zero, smul_zero, sub_zero, ← Dynamics.lieDeriv_def, lieDeriv_comp_y hy_diff hψ_diff,
      hdy_eq]
  rw [hback_eq, hlie_back]
  exact htop x hx

end Backstepping

end Papers.arxiv_2508_20822
