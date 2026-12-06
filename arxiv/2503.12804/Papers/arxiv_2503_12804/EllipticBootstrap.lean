module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyou Wang, "A remark on isolated
   removable singularity of harmonic maps in dimension two", arXiv:2503.12804,
   https://arxiv.org/abs/2503.12804. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.L2Space
import Papers.arxiv_2503_12804.PlanarPotential
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Holder.Localization
import TauCeti.Analysis.Holder.Product
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic

/-!
# Interior Elliptic Bootstrap Across an Isolated Subcritical Puncture

This module establishes the interior elliptic regularity bootstrap across an isolated puncture in
dimension two for smooth maps `U : B_R(0) \ {0} → ℝ^L` with a continuous extension across the
origin, solving a semilinear quadratic-gradient Poisson system

`Δ U + ∑ᵢ B(U)(∂ᵢ U, ∂ᵢ U) = 0` on `B_R(0) \ {0}`

under a subcritical pointwise gradient bound `‖D U(x)‖ ≤ C₁ ‖x‖^{-1/6}` near `0`.

## Main declarations

* `Papers.«arxiv-2503.12804».contDiffOn_of_subcritical_puncturedBall_semilinear_poisson`: any
  continuous extension across `0` of a smooth punctured-disc solution of a smooth quadratic-gradient
  semilinear Poisson system with `O(‖x‖^{-1/6})` gradient near `0` is smooth (`C^∞`) on `B_R(0)`.

## Source correspondence

* Supports the final regularity upgrade at the end of the proof of Theorem 1.2 in `main.tex`
  (`arXiv:2503.12804v1`), passing from Hölder continuity and quantitative punctured gradient decay
  to `C^∞` smoothness across the isolated singularity under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2503_12804

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal NNReal RealInnerProductSpace

/-! ### Step 4: Full interior elliptic bootstrap across the puncture -/

private theorem contDiffOn_compl_singleton_cutoff_mul {R_c : ℝ} {χ h : ℂ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ ball (0 : ℂ) R_c)
    (hh : ContDiffOn ℝ ∞ h (ball (0 : ℂ) R_c \ {0})) :
    ContDiffOn ℝ ∞ (fun z ↦ χ z * h z) ({0}ᶜ) := fun z hz ↦ by
  by_cases hzb : z ∈ ball (0 : ℂ) R_c
  · exact (hχ.contDiffAt.mul
      (hh.contDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hzb, hz⟩))).contDiffWithinAt
  · exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      ((notMem_tsupport_iff_eventuallyEq.mp fun hs ↦ hzb (hχ_supp hs)).mono
        fun _ hw ↦ by simp [hw])).contDiffWithinAt

private noncomputable def ckHolderOfContDiffSucc {F_B : Type} [NormedAddCommGroup F_B]
    [NormedSpace ℝ F_B] {k : ℕ} {β : ℂ → F_B} (hβ : ContDiff ℝ (k + 1 : ℕ) β)
    (hβc : HasCompactSupport β) : TauCeti.CkHolderSpace k (1 / 2) ℂ F_B :=
  TauCeti.CkHolderSpace.ofContDiff β (hβ.of_le (by exact_mod_cast Nat.le_succ k))
    (fun j hj ↦
      ((hβ.continuous_iteratedFDeriv (by exact_mod_cast hj.trans (Nat.le_succ k))).norm
        |>.bddAbove_range_of_hasCompactSupport
          (hβc.iteratedFDeriv j).norm).imp fun _ h x ↦ h ⟨x, rfl⟩)
    (by obtain ⟨_, hC, -⟩ := (hβ.iteratedFDeriv_right (by norm_cast; omega) :
          ContDiff ℝ 1 (iteratedFDeriv ℝ k β)).exists_holderWith_and_norm_le_of_hasCompactSupport
          (α := 1 / 2) (hβc.iteratedFDeriv k) (by norm_num); exact hC.memHolder)

private theorem holderOnWith_iteratedFDeriv_of_contDiffOn_infty
    {r_t r_h : ℝ} (hrt : 0 < r_t) (hrh : r_t < r_h) {H_fn : ℂ → ℝ}
    (hH : ContDiffOn ℝ ∞ H_fn (ball (0 : ℂ) r_h)) (m : ℕ) :
    ∃ C_H : ℝ≥0, HolderOnWith C_H (1 / 2) (iteratedFDeriv ℝ m H_fn) (closedBall (0 : ℂ) r_t) := by
  let χ_H : ContDiffBump (0 : ℂ) :=
    ⟨(2 * r_t + r_h) / 3, (r_t + 2 * r_h) / 3, by linarith, by linarith⟩
  have hcut_cd : ContDiff ℝ ∞ (fun z ↦ (χ_H : ℂ → ℝ) z * H_fn z) :=
    hH.contDiff_smul_of_tsupport_subset isOpen_ball χ_H.contDiff.contDiffOn
      (χ_H.tsupport_eq.symm ▸ closedBall_subset_ball (by dsimp [χ_H]; linarith))
  obtain ⟨C_H, hC_H, -⟩ := (hcut_cd.iteratedFDeriv_right (by simp) :
      ContDiff ℝ 1 (iteratedFDeriv ℝ m (fun z ↦ (χ_H : ℂ → ℝ) z * H_fn z)))
        |>.exists_holderWith_and_norm_le_of_hasCompactSupport
          (α := 1 / 2) (χ_H.hasCompactSupport.mul_right.iteratedFDeriv m) (by norm_num)
  refine ⟨C_H, fun x hx y hy ↦ ?_⟩
  have heq : ∀ z ∈ closedBall (0 : ℂ) r_t,
      iteratedFDeriv ℝ m (fun w ↦ (χ_H : ℂ → ℝ) w * H_fn w) z =
        iteratedFDeriv ℝ m H_fn z := fun z hz ↦ by
    have hz_in : z ∈ ball (0 : ℂ) χ_H.rIn := mem_ball_zero_iff.mpr
      (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by dsimp [χ_H]; linarith))
    have hev : (fun w ↦ (χ_H : ℂ → ℝ) w * H_fn w) =ᶠ[𝓝 z] H_fn :=
      Eventually.mono (isOpen_ball.mem_nhds hz_in) fun w hw ↦ by
        dsimp only; rw [χ_H.one_of_mem_closedBall (ball_subset_closedBall hw), one_mul]
    exact (hev.iteratedFDeriv ℝ m).eq_of_nhds
  rw [← heq x hx, ← heq y hy]; exact hC_H x y

private theorem contDiffOn_and_holder_of_coords {L m : ℕ} {ρ : ℝ}
    {u : ℂ → EuclideanSpace ℝ (Fin L)}
    (hu_cd : ∀ ℓ : Fin L, ContDiffOn ℝ (m : ℕ) (fun z ↦ u z ℓ) (ball (0 : ℂ) ρ))
    (hu_hol : ∀ ℓ : Fin L, ∃ H : ℝ≥0,
      HolderOnWith H (1 / 2) (iteratedFDeriv ℝ m (fun z ↦ u z ℓ)) (ball (0 : ℂ) ρ)) :
    ContDiffOn ℝ (m : ℕ) u (ball (0 : ℂ) ρ) ∧
    ∃ H_u : ℝ≥0, HolderOnWith H_u (1 / 2) (iteratedFDeriv ℝ m u) (ball (0 : ℂ) ρ) := by
  let ι : Fin L → (ℝ →L[ℝ] EuclideanSpace ℝ (Fin L)) :=
    fun ℓ ↦ ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single ℓ 1)
  have hu_sum : u = fun z ↦ ∑ ℓ : Fin L, ι ℓ (u z ℓ) := funext fun z ↦ by
    simpa [ι, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin L) ℝ).sum_repr (u z)).symm
  have hcd_all : ContDiffOn ℝ (m : ℕ) u (ball (0 : ℂ) ρ) :=
    hu_sum ▸ ContDiffOn.sum fun ℓ _ ↦ (ι ℓ).contDiff.comp_contDiffOn (hu_cd ℓ)
  choose H hH using hu_hol
  have hiter_sum : ∀ (S : Finset (Fin L)) (z : ℂ), z ∈ ball (0 : ℂ) ρ →
      iteratedFDeriv ℝ m (fun w ↦ ∑ ℓ ∈ S, ι ℓ (u w ℓ)) z =
        ∑ ℓ ∈ S, (ι ℓ).compContinuousMultilinearMap
          (iteratedFDeriv ℝ m (fun w ↦ u w ℓ) z) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro z _; simp [show (fun _ : ℂ ↦ (0 : EuclideanSpace ℝ (Fin L))) = 0 from rfl]
    | insert a S ha ih =>
      intro z hz
      simp_rw [Finset.sum_insert ha]
      have ha_cd : ContDiffAt ℝ (m : ℕ) (fun w ↦ ι a (u w a)) z :=
        (ι a).contDiff.contDiffAt.comp z ((hu_cd a).contDiffAt (isOpen_ball.mem_nhds hz))
      have hS_cd : ContDiffAt ℝ (m : ℕ) (fun w ↦ ∑ ℓ ∈ S, ι ℓ (u w ℓ)) z :=
        ContDiffAt.sum fun ℓ _ ↦
          (ι ℓ).contDiff.contDiffAt.comp z ((hu_cd ℓ).contDiffAt (isOpen_ball.mem_nhds hz))
      have hadd := iteratedFDeriv_add_apply ha_cd hS_cd
      change iteratedFDeriv ℝ m (fun w ↦ ι a (u w a) + ∑ ℓ ∈ S, ι ℓ (u w ℓ)) z = _ at hadd
      rw [hadd, ih z hz, show (fun w ↦ ι a (u w a)) = ⇑(ι a) ∘ fun w ↦ u w a from rfl,
        (ι a).iteratedFDeriv_comp_left ((hu_cd a).contDiffAt (isOpen_ball.mem_nhds hz)) le_rfl]
  refine ⟨hcd_all, ∑ ℓ : Fin L, ‖ι ℓ‖₊ * H ℓ, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  rw [hu_sum, dist_eq_norm, hiter_sum Finset.univ x hx, hiter_sum Finset.univ y hy,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [NNReal.coe_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  have hsub : (ι ℓ).compContinuousMultilinearMap (iteratedFDeriv ℝ m (fun w ↦ u w ℓ) x) -
      (ι ℓ).compContinuousMultilinearMap (iteratedFDeriv ℝ m (fun w ↦ u w ℓ) y) =
      (ι ℓ).compContinuousMultilinearMap
        (iteratedFDeriv ℝ m (fun w ↦ u w ℓ) x - iteratedFDeriv ℝ m (fun w ↦ u w ℓ) y) := by
    ext; simp
  rw [hsub]
  refine ((ι ℓ).norm_compContinuousMultilinearMap_le _).trans ?_
  rw [← dist_eq_norm, NNReal.coe_mul, coe_nnNorm, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hH ℓ).dist_le hx hy) (norm_nonneg _)

private theorem exists_nnreal_uniform_bound {α : Type*} (m : ℕ) {f : ℕ → α → ℝ}
    {P : α → Prop} (h : ∀ j ≤ m, ∃ B : ℝ, ∀ x, P x → f j x ≤ B) :
    ∃ M : ℝ≥0, ∀ j ≤ m, ∀ x, P x → f j x ≤ M := by
  choose B hB using h
  let g : ℕ → ℝ≥0 := fun j ↦ if h : j ≤ m then (max (B j h) 0).toNNReal else 0
  refine ⟨∑ j ∈ Finset.range (m + 1), g j, fun j hj x hx ↦ ?_⟩
  refine (hB j hj x hx).trans ((le_max_left _ 0).trans ?_)
  rw [← Real.coe_toNNReal _ (le_max_right _ 0)]
  have hle : g j ≤ ∑ i ∈ Finset.range (m + 1), g i :=
    Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  simpa [g, hj] using NNReal.coe_le_coe.mpr hle

private theorem sub_potential_contDiffOn_holderOnWith {k : ℕ} {r_t r_h : ℝ}
    (hrt : 0 < r_t) (hrh : r_t < r_h) {w H P : ℂ → ℝ} (hw : w = H - P)
    (hH : ContDiffOn ℝ ∞ H (ball (0 : ℂ) r_h))
    (hP_cd : ContDiffOn ℝ (k : ℕ) P (ball (0 : ℂ) r_t))
    {H_P : ℝ≥0} (hP_hol : HolderOnWith H_P (1 / 2) (iteratedFDeriv ℝ k P) (ball (0 : ℂ) r_t)) :
    ContDiffOn ℝ (k : ℕ) w (ball (0 : ℂ) r_t) ∧
    ∃ H_w : ℝ≥0, HolderOnWith H_w (1 / 2) (iteratedFDeriv ℝ k w) (ball (0 : ℂ) r_t) := by
  obtain ⟨C_H, hH_hol⟩ := holderOnWith_iteratedFDeriv_of_contDiffOn_infty hrt hrh hH k
  have hH_t : ContDiffOn ℝ (k : ℕ) H (ball (0 : ℂ) r_t) :=
    (hH.of_le (by simp)).mono (ball_subset_ball hrh.le)
  refine ⟨hw ▸ hH_t.sub hP_cd, C_H + H_P, fun x hx y hy ↦ ?_⟩
  have heq : ∀ z ∈ ball (0 : ℂ) r_t,
      iteratedFDeriv ℝ k w z = iteratedFDeriv ℝ k H z - iteratedFDeriv ℝ k P z := fun z hz ↦ by
    rw [hw]
    exact iteratedFDeriv_sub_apply (hH_t.contDiffAt (isOpen_ball.mem_nhds hz))
      (hP_cd.contDiffAt (isOpen_ball.mem_nhds hz))
  rw [heq x hx, heq y hy]
  exact ((hH_hol.mono ball_subset_closedBall).sub hP_hol) x hx y hy

/-- **Interior elliptic regularity bootstrap across a subcritical isolated puncture**:
let `U : B_R(0) → ℝ^L` be continuous on the open disk `B_R(0) ⊆ ℝ²`, `C^∞` on the punctured disk
`B_R(0) \ {0}`, taking values in a set `W ⊆ ℝ^L` on which a smooth bilinear bundle `B` is
defined, solving the semilinear quadratic-gradient Poisson system
`Δ U_ℓ + (∑ᵢ B(U)(∂ᵢ U, ∂ᵢ U))_ℓ = 0` on `B_R(0) \ {0}` with subcritical gradient bound
`‖D U(x)‖ ≤ C₁ ‖x‖^{-1/6}` on `B_δ(0) \ {0}`. Then `U` is `C^∞` across the origin on `B_R(0)`. -/
theorem contDiffOn_of_subcritical_puncturedBall_semilinear_poisson
    {L : ℕ} {R δ C₁ : ℝ} (hR : 0 < R) (hδ : 0 < δ) {W : Set (EuclideanSpace ℝ (Fin L))}
    {B : EuclideanSpace ℝ (Fin L) →
      (EuclideanSpace ℝ (Fin L) →L[ℝ] EuclideanSpace ℝ (Fin L) →L[ℝ] EuclideanSpace ℝ (Fin L))}
    (hB : ContDiffOn ℝ ∞ B W) {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)}
    (hU_cont : ContinuousOn U (Metric.ball 0 R))
    (hU_smooth : ContDiffOn ℝ ∞ U (Metric.ball 0 R \ {0}))
    (hU_mem : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, U x ∈ W)
    (hU_pde : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ {0}, ∀ ℓ : Fin L,
      Δ (fun y ↦ U y ℓ) x +
        (∑ i : Fin 2, B (U x) (fderiv ℝ U x (EuclideanSpace.single i 1))
          (fderiv ℝ U x (EuclideanSpace.single i 1))) ℓ = 0)
    (hU_grad : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ \ {0},
      ‖fderiv ℝ U x‖ ≤ C₁ * ‖x‖ ^ (-(1 / 6 : ℝ))) :
    ContDiffOn ℝ ∞ U (Metric.ball 0 R) := by
  let b := Complex.orthonormalBasisOneI
  let e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := b.repr
  let V := EuclideanSpace ℝ (Fin L)
  let u : ℂ → V := U ∘ e
  have he_ball : ∀ (r : ℝ) (z : ℂ), z ∈ ball (0 : ℂ) r ↔ e z ∈ ball 0 r :=
    fun r z ↦ by simp [e.norm_map]
  have he_zero : ∀ z : ℂ, z = 0 ↔ e z = 0 :=
    fun z ↦ ⟨fun h ↦ by simp [h], fun h ↦ e.injective (by simpa using h)⟩
  have hu_cont : ContinuousOn u (ball (0 : ℂ) R) :=
    hU_cont.comp e.continuous.continuousOn fun z hz ↦ (he_ball R z).mp hz
  have hu_smooth : ContDiffOn ℝ ∞ u (ball (0 : ℂ) R \ {0}) :=
    hU_smooth.comp e.contDiff.contDiffOn
      fun z ⟨hz, hz0⟩ ↦ ⟨(he_ball R z).mp hz, fun h ↦ hz0 ((he_zero z).mpr h)⟩
  have hu_mem : ∀ z ∈ ball (0 : ℂ) R, u z ∈ W := fun z hz ↦ hU_mem (e z) ((he_ball R z).mp hz)
  have hu_fd : ∀ z ∈ ball (0 : ℂ) R \ {0},
      fderiv ℝ u z = (fderiv ℝ U (e z)).comp (e : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    fun z ⟨hz, hz0⟩ ↦ by
      have hdiff : DifferentiableAt ℝ U (e z) :=
        (hU_smooth.differentiableOn (by simp)).differentiableAt
          ((isOpen_ball.sdiff isClosed_singleton).mem_nhds
            ⟨(he_ball R z).mp hz, fun h ↦ hz0 ((he_zero z).mpr h)⟩)
      rw [show u = U ∘ e from rfl, fderiv_comp z hdiff e.differentiableAt, e.fderiv]
  let r₀ : ℝ := min δ (R / 2)
  have hr₀ : 0 < r₀ := lt_min hδ (half_pos hR)
  have hr₀_δ : r₀ ≤ δ := min_le_left _ _
  have hr₀_R : r₀ < R := (min_le_right δ (R / 2)).trans_lt (half_lt_self hR)
  obtain ⟨C_B, hCB⟩ := ((isCompact_closedBall (0 : ℂ) r₀).image_of_continuousOn
    (hu_cont.mono (closedBall_subset_ball hr₀_R))).exists_bound_of_continuousOn
      (hB.continuousOn.mono fun _ ⟨z, hz, hzu⟩ ↦ hzu ▸ hu_mem z (closedBall_subset_ball hr₀_R hz))
  let M_B : ℝ := max C_B 0
  have hMB_le : ∀ z ∈ closedBall (0 : ℂ) r₀, ‖B (u z)‖ ≤ M_B := fun z hz ↦
    (hCB (u z) ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  let M₁' : ℝ := max C₁ 0
  have hu_grad : ∀ z ∈ ball (0 : ℂ) r₀ \ {0}, ‖fderiv ℝ u z‖ ≤ M₁' * ‖z‖ ^ (-(1 / 6 : ℝ)) :=
    fun z ⟨hz, hz0⟩ ↦ by
      have hzR : z ∈ ball (0 : ℂ) R \ {0} := ⟨ball_subset_ball hr₀_R.le hz, hz0⟩
      have hez_δ : e z ∈ ball 0 δ \ {0} :=
        ⟨(he_ball δ z).mp (ball_subset_ball hr₀_δ hz), fun h ↦ hz0 ((he_zero z).mpr h)⟩
      calc ‖fderiv ℝ u z‖ ≤ ‖fderiv ℝ U (e z)‖ * ‖(e : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ := by
            rw [hu_fd z hzR]; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ U (e z)‖ * 1 :=
            mul_le_mul_of_nonneg_left e.toLinearIsometry.norm_toContinuousLinearMap_le
              (norm_nonneg _)
        _ ≤ C₁ * ‖e z‖ ^ (-(1 / 6 : ℝ)) := by rw [mul_one]; exact hU_grad (e z) hez_δ
        _ ≤ M₁' * ‖z‖ ^ (-(1 / 6 : ℝ)) := by
            rw [e.norm_map]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg z) _)
  let g_raw : Fin L → ℂ → ℝ :=
    fun ℓ z ↦ -(∑ i : Fin 2, B (u z) (fderiv ℝ u z (b i)) (fderiv ℝ u z (b i))) ℓ
  let g : Fin L → ℂ → ℝ := fun ℓ z ↦ if z = 0 then 0 else g_raw ℓ z
  have hg_raw_smooth : ∀ ℓ : Fin L, ContDiffOn ℝ ∞ (g_raw ℓ) (ball (0 : ℂ) R \ {0}) := fun ℓ ↦ by
    have hdu : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z ↦ fderiv ℝ u z (b i)) (ball (0 : ℂ) R \ {0}) :=
      fun i ↦ (hu_smooth.fderiv_of_isOpen (isOpen_ball.sdiff isClosed_singleton)
        (m := ∞) (by simp)).clm_apply contDiffOn_const
    have hBu : ContDiffOn ℝ ∞ (fun z ↦ B (u z)) (ball (0 : ℂ) R \ {0}) :=
      hB.comp hu_smooth fun z hz ↦ hu_mem z hz.1
    exact ((EuclideanSpace.proj ℓ).contDiff.comp_contDiffOn
      (ContDiffOn.sum (s := Finset.univ) fun i _ ↦
        (hBu.clm_apply (hdu i)).clm_apply (hdu i))).neg.congr fun _ _ ↦ rfl
  have hg_smooth : ∀ ℓ : Fin L, ContDiffOn ℝ ∞ (g ℓ) (ball (0 : ℂ) R \ {0}) := fun ℓ ↦
    (hg_raw_smooth ℓ).congr fun z hz ↦ ite_eq_right_iff.mpr fun h ↦ (hz.2 h).elim
  have hg_le_grad : ∀ (ℓ : Fin L) (z : ℂ), z ∈ closedBall (0 : ℂ) r₀ → z ≠ 0 →
      |g ℓ z| ≤ 2 * M_B * ‖fderiv ℝ u z‖ ^ 2 := fun ℓ z hzb hz0 ↦ by
    dsimp only [g, g_raw]; rw [ite_eq_right_iff.mpr fun h ↦ (hz0 h).elim, abs_neg]
    refine ((Real.norm_eq_abs _).symm.trans_le
      (PiLp.norm_apply_le _ ℓ)).trans ((norm_sum_le _ _).trans ?_)
    calc ∑ i : Fin 2, ‖B (u z) (fderiv ℝ u z (b i)) (fderiv ℝ u z (b i))‖
        ≤ ∑ _i : Fin 2, M_B * ‖fderiv ℝ u z‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hbi : ‖fderiv ℝ u z (b i)‖ ≤ ‖fderiv ℝ u z‖ := by
            simpa [b.norm_eq_one i] using ContinuousLinearMap.le_opNorm (fderiv ℝ u z) (b i)
          refine (ContinuousLinearMap.le_opNorm₂ (B (u z)) _ _).trans ?_
          calc ‖B (u z)‖ * ‖fderiv ℝ u z (b i)‖ * ‖fderiv ℝ u z (b i)‖
              ≤ M_B * ‖fderiv ℝ u z‖ * ‖fderiv ℝ u z‖ :=
                mul_le_mul (mul_le_mul (hMB_le z hzb) hbi (norm_nonneg _) (by positivity))
                  hbi (norm_nonneg _) (by positivity)
            _ = M_B * ‖fderiv ℝ u z‖ ^ 2 := by ring
      _ = 2 * M_B * ‖fderiv ℝ u z‖ ^ 2 := by simp; ring
  let C₂ : ℝ := 2 * M_B * M₁' ^ 2
  have hg_rpow : ∀ (ℓ : Fin L) (z : ℂ), z ∈ ball (0 : ℂ) r₀ \ {0} →
      |g ℓ z| ≤ C₂ * ‖z‖ ^ (-(1 / 3 : ℝ)) := fun ℓ z hz ↦ by
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (mem_compl_singleton_iff.mp hz.2)
    refine (hg_le_grad ℓ z (ball_subset_closedBall hz.1) hz.2).trans ?_
    calc 2 * M_B * ‖fderiv ℝ u z‖ ^ 2 ≤ 2 * M_B * (M₁' * ‖z‖ ^ (-(1 / 6 : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hu_grad z hz) 2)
            (by positivity)
      _ = C₂ * (‖z‖ ^ (-(1 / 6 : ℝ)) * ‖z‖ ^ (-(1 / 6 : ℝ))) := by dsimp [C₂]; ring
      _ = C₂ * ‖z‖ ^ (-(1 / 3 : ℝ)) := by rw [← Real.rpow_add hz_pos]; norm_num
  have hweak_u : ∀ (ℓ : Fin L) (φ : 𝓓(⟨ball (0 : ℂ) r₀, isOpen_ball⟩, ℝ)),
      ∫ z, Δ (φ : ℂ → ℝ) z * u z ℓ = ∫ z, φ z * g ℓ z := fun ℓ φ ↦ by
    refine integral_laplacian_mul_eq_across_puncture (C₁ := M₁') hr₀
      (((EuclideanSpace.proj ℓ).continuous.comp_continuousOn hu_cont).mono
        (ball_subset_ball hr₀_R.le))
      ((((EuclideanSpace.proj ℓ).contDiff.comp_contDiffOn hu_smooth).of_le (by simp)).mono
        (sdiff_subset_sdiff_left (ball_subset_ball hr₀_R.le)))
      (fun z hz ↦ ?_) (fun z hz ↦ ?_) (hg_rpow ℓ) φ
    · have hzR : z ∈ ball (0 : ℂ) R \ {0} := ⟨ball_subset_ball hr₀_R.le hz.1, hz.2⟩
      have hd : DifferentiableAt ℝ u z := (hu_smooth.differentiableOn (by simp)).differentiableAt
        ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hzR)
      rw [fderiv_comp z (EuclideanSpace.proj (𝕜 := ℝ) ℓ).differentiableAt hd,
        (EuclideanSpace.proj (𝕜 := ℝ) ℓ).fderiv]
      have hp1 : ‖EuclideanSpace.proj (𝕜 := ℝ) ℓ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _
        zero_le_one fun y ↦ by simpa using PiLp.norm_apply_le y ℓ
      exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hp1)).trans (hu_grad z hz)
    · have hzR : z ∈ ball (0 : ℂ) R \ {0} := ⟨ball_subset_ball hr₀_R.le hz.1, hz.2⟩
      have hez : e z ∈ ball 0 R \ {0} :=
        ⟨(he_ball R z).mp hzR.1, fun h ↦ hz.2 ((he_zero z).mpr h)⟩
      have hlap : Δ (⇑(EuclideanSpace.proj (𝕜 := ℝ) ℓ) ∘ u) z = Δ (fun y ↦ U y ℓ) (e z) :=
        congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right e (fun y ↦ U y ℓ)) z
      rw [hlap, eq_neg_of_add_eq_zero_left (hU_pde (e z) hez ℓ)]
      dsimp only [g, g_raw]; split_ifs with h0
      · exact (hz.2 h0).elim
      · congr 1
        refine congrArg (fun v : V ↦ v ℓ) (Finset.sum_congr rfl fun i _ ↦ ?_)
        have hbi : fderiv ℝ u z (b i) = fderiv ℝ U (e z) (EuclideanSpace.single i 1) := by
          rw [hu_fd z hzR, ContinuousLinearMap.comp_apply]; simp [e, b.repr_self i]
        rw [hbi]; rfl
  -- Stage A: uniform gradient bound on `ball 0 (r₀ / 4) \ {0}`
  let χ₁ : ContDiffBump (0 : ℂ) := ⟨r₀ / 3, r₀ / 2, by positivity, by linarith⟩
  let q₁ : Fin L → ℂ → ℝ := fun ℓ z ↦ (χ₁ : ℂ → ℝ) z * g ℓ z
  have hq₁_supp : ∀ ℓ, Function.support (q₁ ℓ) ⊆ closedBall (0 : ℂ) (r₀ / 2) := fun ℓ ↦
    (Function.support_mul_subset_left _ _).trans (subset_tsupport _ |>.trans χ₁.tsupport_eq.le)
  have hq₁_smooth : ∀ ℓ, ContDiffOn ℝ ∞ (q₁ ℓ) ({0}ᶜ) := fun ℓ ↦
    contDiffOn_compl_singleton_cutoff_mul χ₁.contDiff
      (χ₁.tsupport_eq.symm ▸ closedBall_subset_ball (by dsimp [χ₁]; linarith)) (hg_smooth ℓ)
  have hq₁_bound : ∀ ℓ z, |q₁ ℓ z| ≤ C₂ * ‖z‖ ^ (-(1 / 3 : ℝ)) := fun ℓ z ↦ by
    by_cases hqz : q₁ ℓ z = 0
    · rw [hqz, abs_zero]; positivity
    · have hz0 : z ≠ 0 := fun h ↦ hqz (by simp [q₁, g, h])
      rw [abs_mul, abs_of_nonneg (χ₁.nonneg' z)]
      exact (mul_le_of_le_one_left (abs_nonneg _) χ₁.le_one).trans
        (hg_rpow ℓ z ⟨closedBall_subset_ball (half_lt_self hr₀) (hq₁_supp ℓ hqz), hz0⟩)
  have hq₁_lp2 : ∀ ℓ, MemLp (q₁ ℓ) 2 volume := fun ℓ ↦ by
    have hm : AEStronglyMeasurable (q₁ ℓ) volume := by
      have hc : AEStronglyMeasurable (q₁ ℓ) (volume.restrict ({0}ᶜ)) :=
        (hq₁_smooth ℓ).continuousOn.aestronglyMeasurable isOpen_compl_singleton.measurableSet
      have hae : ({0}ᶜ : Set ℂ) =ᵐ[volume] Set.univ := by simp [compl_eq_univ_sdiff]
      rwa [Measure.restrict_congr_set hae, Measure.restrict_univ] at hc
    refine (memLp_two_iff_integrable_sq hm).mpr ?_
    have hi_on : IntegrableOn (fun z ↦ q₁ ℓ z ^ 2) (ball (0 : ℂ) r₀) volume :=
      integrableOn_of_punctured_rpow_bound (C := C₂ ^ 2) (s := -(2 / 3 : ℝ)) (by norm_num)
        (((hq₁_smooth ℓ).continuousOn.pow 2).mono fun _ hz ↦ hz.2) fun z ⟨_, hz0⟩ ↦ by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          refine (pow_le_pow_left₀ (abs_nonneg _) (hq₁_bound ℓ z) 2).trans_eq ?_
          rw [mul_pow, ← Real.rpow_natCast (‖z‖ ^ _), ← Real.rpow_mul (norm_nonneg z)]; norm_num
    exact hi_on.integrable_of_forall_notMem_eq_zero fun z hz ↦ by
      rw [Function.notMem_support.mp fun h ↦
        hz (closedBall_subset_ball (half_lt_self hr₀) (hq₁_supp ℓ h)), sq, zero_mul]
  have h_u_grad_bdd :
      ∃ M_grad ≥ 0, ∀ z ∈ ball (0 : ℂ) (r₀ / 4) \ {0}, ‖fderiv ℝ u z‖ ≤ M_grad := by
    have hcoord : ∀ ℓ : Fin L, ∃ B_ℓ ≥ 0,
        ∀ z ∈ ball (0 : ℂ) (r₀ / 4) \ {0}, ‖fderiv ℝ (fun w ↦ u w ℓ) z‖ ≤ B_ℓ := fun ℓ ↦ by
      have hH₁ : ContDiffOn ℝ ∞ ((fun w ↦ u w ℓ) + TauCeti.planarNewtonianKernel ⋆ q₁ ℓ)
          (ball (0 : ℂ) (r₀ / 3)) :=
        contDiffOn_infty_add_planarPotential_on_ball (by linarith) (half_lt_self hr₀)
          (((EuclideanSpace.proj ℓ).continuous.comp_continuousOn hu_cont).mono
            (ball_subset_ball hr₀_R.le))
          (hweak_u ℓ) (hq₁_supp ℓ) (hq₁_lp2 ℓ) fun z hz ↦ by
            dsimp only [q₁]; rw [χ₁.one_of_mem_closedBall (ball_subset_closedBall hz.1), one_mul]
      obtain ⟨B_H, hBH⟩ := (isCompact_closedBall (0 : ℂ) (r₀ / 4)).exists_bound_of_continuousOn
        ((hH₁.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono
          (closedBall_subset_ball (by linarith)))
      obtain ⟨M_P, hMP0, hP_off⟩ := fderiv_planarPotential_off_origin_and_bound (half_pos hr₀)
        (by positivity) (hq₁_supp ℓ) ((hq₁_smooth ℓ).of_le (by simp)) (hq₁_bound ℓ)
      refine ⟨max B_H 0 + M_P, by positivity, fun z ⟨hz, hz0⟩ ↦ ?_⟩
      have hH_diff :
          DifferentiableAt ℝ ((fun w ↦ u w ℓ) + TauCeti.planarNewtonianKernel ⋆ q₁ ℓ) z :=
        (hH₁.differentiableOn (by simp)).differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz))
      have hP_z := hP_off z ⟨ball_subset_ball (by linarith) hz, hz0⟩
      rw [show (fun w ↦ u w ℓ) = ((fun w ↦ u w ℓ) + TauCeti.planarNewtonianKernel ⋆ q₁ ℓ) -
            TauCeti.planarNewtonianKernel ⋆ q₁ ℓ from by funext w; simp, fderiv_sub hH_diff hP_z.1]
      exact (norm_sub_le _ _).trans
        (add_le_add ((hBH z (ball_subset_closedBall hz)).trans (le_max_left _ _)) hP_z.2.2.2)
    choose B_c hBc0 hBc using hcoord
    let ι : Fin L → (ℝ →L[ℝ] V) :=
      fun ℓ ↦ ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single ℓ 1)
    refine ⟨∑ ℓ : Fin L, ‖ι ℓ‖ * B_c ℓ,
      Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (norm_nonneg _) (hBc0 ℓ), fun z hz ↦ ?_⟩
    have hd_u : DifferentiableAt ℝ u z := (hu_smooth.differentiableOn (by simp)).differentiableAt
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩)
    have hu_sum : u = fun w ↦ ∑ ℓ : Fin L, ι ℓ (u w ℓ) := funext fun w ↦ by
      simpa [ι, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
        ((EuclideanSpace.basisFun (Fin L) ℝ).sum_repr (u w)).symm
    have hfd_sum : fderiv ℝ u z = ∑ ℓ : Fin L, (ι ℓ).comp (fderiv ℝ (fun w ↦ u w ℓ) z) := by
      have hd_proj : ∀ ℓ : Fin L, DifferentiableAt ℝ (fun w ↦ u w ℓ) z := fun ℓ ↦
        (EuclideanSpace.proj (𝕜 := ℝ) ℓ).differentiableAt.comp z hd_u
      have hsum_has : HasFDerivAt (fun w ↦ ∑ ℓ : Fin L, ι ℓ (u w ℓ))
          (∑ ℓ : Fin L, (ι ℓ).comp (fderiv ℝ (fun w ↦ u w ℓ) z)) z :=
        HasFDerivAt.fun_sum fun ℓ _ ↦ (ι ℓ).hasFDerivAt.comp z (hd_proj ℓ).hasFDerivAt
      rw [← hu_sum] at hsum_has
      exact hsum_has.fderiv
    rw [hfd_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ ↦
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (hBc ℓ z hz) (norm_nonneg _)))
  obtain ⟨M_grad, hM_grad0, hM_grad⟩ := h_u_grad_bdd
  -- Stage B: `C^{1, 1/2}` regularity across `0` on `ball 0 (r₀ / 12)`
  have h_base : ContDiffOn ℝ (0 + 1 : ℕ) u (ball (0 : ℂ) (r₀ / 12)) ∧
      ∃ H₀ : ℝ≥0,
        HolderOnWith H₀ (1 / 2) (iteratedFDeriv ℝ (0 + 1) u) (ball (0 : ℂ) (r₀ / 12)) := by
    let χ₂ : ContDiffBump (0 : ℂ) := ⟨r₀ / 8, r₀ / 6, by positivity, by linarith⟩
    let q₂ : Fin L → ℂ → ℝ := fun ℓ z ↦ (χ₂ : ℂ → ℝ) z * g ℓ z
    have hcoord0 : ∀ ℓ : Fin L, ContDiffOn ℝ (1 : ℕ) (fun w ↦ u w ℓ) (ball (0 : ℂ) (r₀ / 12)) ∧
        ∃ H_ℓ : ℝ≥0, HolderOnWith H_ℓ (1 / 2)
          (iteratedFDeriv ℝ 1 (fun w ↦ u w ℓ)) (ball (0 : ℂ) (r₀ / 12)) := fun ℓ ↦ by
      have hq₂_supp : Function.support (q₂ ℓ) ⊆ closedBall (0 : ℂ) (r₀ / 6) :=
        (Function.support_mul_subset_left _ _).trans (subset_tsupport _ |>.trans χ₂.tsupport_eq.le)
      have hq₂_sm : ContDiffOn ℝ ∞ (q₂ ℓ) ({0}ᶜ) := contDiffOn_compl_singleton_cutoff_mul
        χ₂.contDiff (χ₂.tsupport_eq.symm ▸ closedBall_subset_ball (by dsimp [χ₂]; linarith))
        (hg_smooth ℓ)
      have hq₂_bdd : ∀ z, |q₂ ℓ z| ≤ 2 * M_B * M_grad ^ 2 := fun z ↦ by
        by_cases hqz : q₂ ℓ z = 0
        · rw [hqz, abs_zero]; positivity
        · have hz0 : z ≠ 0 := fun h ↦ hqz (by simp [q₂, g, h])
          rw [abs_mul, abs_of_nonneg (χ₂.nonneg' z)]
          refine ((mul_le_of_le_one_left (abs_nonneg _) χ₂.le_one).trans
            (hg_le_grad ℓ z
              (closedBall_subset_closedBall (by linarith) (hq₂_supp hqz)) hz0)).trans ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
            (hM_grad z ⟨closedBall_subset_ball (by linarith) (hq₂_supp hqz), hz0⟩) 2)
            (by positivity)
      obtain ⟨hP_c1, -, H_P, hP_hol⟩ := c1_half_holder_planarPotential_of_bounded (by positivity)
        (by positivity) (by simp [q₂, g]) hq₂_supp (hq₂_sm.of_le (by simp)) hq₂_bdd
      have hH₂_sm := contDiffOn_infty_add_planarPotential_on_ball (r_in := r₀ / 8) (r_cut := r₀ / 6)
        (by linarith) (by linarith)
        (((EuclideanSpace.proj ℓ).continuous.comp_continuousOn hu_cont).mono
          (ball_subset_ball hr₀_R.le))
        (hweak_u ℓ) hq₂_supp
        (memLp_two_of_contDiffOn_compl_singleton_bounded hq₂_supp hq₂_sm.continuousOn hq₂_bdd)
        fun z hz ↦ by
          dsimp only [q₂]
          rw [χ₂.one_of_mem_closedBall (ball_subset_closedBall hz.1), one_mul]
      have hP_iter_hol : HolderOnWith H_P (1 / 2)
          (iteratedFDeriv ℝ 1 (TauCeti.planarNewtonianKernel ⋆ q₂ ℓ)) (ball (0 : ℂ) (r₀ / 12)) := by
        have h1 : iteratedFDeriv ℝ 1 (TauCeti.planarNewtonianKernel ⋆ q₂ ℓ) =
            (continuousMultilinearCurryRightEquiv' ℝ 0 ℂ ℝ).symm ∘
              (continuousMultilinearCurryFin0 ℝ ℂ (ℂ →L[ℝ] ℝ)).symm ∘
                fderiv ℝ (TauCeti.planarNewtonianKernel ⋆ q₂ ℓ) := funext fun x ↦ by
          rw [iteratedFDeriv_succ_eq_comp_right (n := 0), Function.comp_apply,
            iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply,
            Function.comp_apply]
        rw [h1]
        exact (LinearIsometryEquiv.isometry _).comp_holderOnWith
          ((LinearIsometryEquiv.isometry _).comp_holderOnWith
            (hP_hol.mono (ball_subset_ball (by linarith))))
      exact sub_potential_contDiffOn_holderOnWith (by positivity) (by linarith : r₀ / 12 < r₀ / 8)
        (by funext w; simp) hH₂_sm (hP_c1.mono (ball_subset_ball (by linarith))) hP_iter_hol
    exact contDiffOn_and_holder_of_coords (fun ℓ ↦ (hcoord0 ℓ).1) (fun ℓ ↦ (hcoord0 ℓ).2)
  -- Stage C: Inductive `C^{k+1, 1/2} → C^{k+2, 1/2}` Schauder bootstrap across `0`
  have h_ind : ∀ k : ℕ, ∃ ρ > 0, ρ ≤ r₀ / 12 ∧ ContDiffOn ℝ (k + 1 : ℕ) u (ball (0 : ℂ) ρ) ∧
      ∃ H_k : ℝ≥0, HolderOnWith H_k (1 / 2) (iteratedFDeriv ℝ (k + 1) u) (ball (0 : ℂ) ρ) := by
    intro k; induction k with
    | zero => exact ⟨r₀ / 12, by positivity, le_rfl, h_base.1, h_base.2⟩
    | succ k ih =>
      obtain ⟨ρ, hρ, hρ_le, hu_ck1, H_k, hu_hol⟩ := ih
      set s := ball (0 : ℂ) (ρ / 2)
      let χ_d : ContDiffBump (0 : ℂ) := ⟨ρ / 3, 5 * ρ / 12, by positivity, by linarith⟩
      have hχs : tsupport (χ_d : ℂ → ℝ) ⊆ s :=
        χ_d.tsupport_eq.symm ▸ closedBall_subset_ball (by dsimp [χ_d]; linarith)
      obtain ⟨N_χ, hχb⟩ := exists_nnreal_uniform_bound (k + 1) (P := fun (_ : ℂ) ↦ True)
        (f := fun j x ↦ ‖iteratedFDeriv ℝ j (χ_d : ℂ → ℝ) x‖) fun j hj ↦ by
          obtain ⟨B, hB⟩ := ((χ_d.contDiff (n := (k + 1 : ℕ))).continuous_iteratedFDeriv
            (by exact_mod_cast hj)).norm.bddAbove_range_of_hasCompactSupport
            (χ_d.hasCompactSupport.iteratedFDeriv j).norm
          exact ⟨B, fun x _ ↦ hB ⟨x, rfl⟩⟩
      let d : Fin 2 → ℂ → V := fun i z ↦ fderiv ℝ u z (b i)
      have hd_cd : ∀ i, ContDiffOn ℝ (k : ℕ) (d i) (ball (0 : ℂ) ρ) := fun i ↦
        (hu_ck1.fderiv_of_isOpen isOpen_ball (m := (k : ℕ)) (by exact_mod_cast le_rfl)).clm_apply
          contDiffOn_const
      have hd_hol : ∀ i, HolderOnWith H_k (1 / 2) (iteratedFDeriv ℝ k (d i)) s := fun i ↦ by
        refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
        have heq_z : ∀ z ∈ ball (0 : ℂ) ρ, iteratedFDeriv ℝ k (d i) z =
            (ContinuousLinearMap.apply ℝ V (b i)).compContinuousMultilinearMap
              (continuousMultilinearCurryRightEquiv' ℝ k ℂ V
                (iteratedFDeriv ℝ (k + 1) u z)) := fun z hz ↦ by
          have hfu_at : ContDiffAt ℝ (k : ℕ) (fderiv ℝ u) z :=
            (hu_ck1.fderiv_of_isOpen isOpen_ball (m := (k : ℕ))
              (by exact_mod_cast le_rfl)).contDiffAt (isOpen_ball.mem_nhds hz)
          rw [show d i = (ContinuousLinearMap.apply ℝ V (b i)) ∘ fderiv ℝ u from rfl,
            (ContinuousLinearMap.apply ℝ V (b i)).iteratedFDeriv_comp_left hfu_at le_rfl,
            iteratedFDeriv_succ_eq_comp_right (n := k), Function.comp_apply,
            LinearIsometryEquiv.apply_symm_apply]
        have hsub : ∀ A B : ℂ [×k]→L[ℝ] (ℂ →L[ℝ] V),
            (ContinuousLinearMap.apply ℝ V (b i)).compContinuousMultilinearMap A -
              (ContinuousLinearMap.apply ℝ V (b i)).compContinuousMultilinearMap B =
            (ContinuousLinearMap.apply ℝ V (b i)).compContinuousMultilinearMap (A - B) :=
          fun _ _ ↦ by ext; simp
        rw [dist_eq_norm, heq_z x (ball_subset_ball (half_le_self hρ.le) hx),
          heq_z y (ball_subset_ball (half_le_self hρ.le) hy), hsub, ← map_sub]
        have hop : ‖ContinuousLinearMap.apply ℝ V (b i)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
            simpa [b.norm_eq_one i] using ContinuousLinearMap.le_opNorm L (b i)
        refine
          ((ContinuousLinearMap.apply ℝ V (b i)).norm_compContinuousMultilinearMap_le _).trans ?_
        rw [LinearIsometryEquiv.norm_map, ← dist_eq_norm]
        exact (mul_le_of_le_one_left dist_nonneg hop).trans
          (hu_hol.dist_le (ball_subset_ball (half_le_self hρ.le) hx)
            (ball_subset_ball (half_le_self hρ.le) hy))
      have hd_loc : ∀ i : Fin 2, ∃ D_i : TauCeti.CkHolderSpace k (1 / 2) ℂ V,
          ∀ z, D_i z = (χ_d : ℂ → ℝ) z • d i z := fun i ↦ by
        obtain ⟨M_d, hfb⟩ := exists_nnreal_uniform_bound k (P := (· ∈ s))
          (f := fun j x ↦ ‖iteratedFDeriv ℝ j (d i) x‖) fun j hj ↦ by
            obtain ⟨M_j, hM_j⟩ :=
              (isCompact_closedBall (0 : ℂ) (ρ / 2)).exists_bound_of_continuousOn
                ((ContinuousOn.continuousOn_iteratedFDeriv (hd_cd i) isOpen_ball
                  (by exact_mod_cast hj)).mono (closedBall_subset_ball (half_lt_self hρ)))
            exact ⟨M_j, fun x hx ↦ by simpa using hM_j x (ball_subset_closedBall hx)⟩
        exact ⟨TauCeti.CkHolderSpace.cutoff ((hd_cd i).mono (ball_subset_ball (half_le_self hρ.le)))
          (χ_d.contDiff (n := (k + 1 : ℕ))) isOpen_ball (convex_ball _ _) hχs (by norm_num)
          hfb (fun j hj x ↦ hχb j hj x trivial) (hd_hol i),
          TauCeti.CkHolderSpace.cutoff_apply _ _ _ _ _ _ _ _ _⟩
      choose D hD_apply using hd_loc
      have hcoord_step :
          ∀ ℓ : Fin L, ContDiffOn ℝ (k + 2 : ℕ) (fun w ↦ u w ℓ) (ball (0 : ℂ) (ρ / 5)) ∧
            ∃ H_ℓ : ℝ≥0, HolderOnWith H_ℓ (1 / 2)
              (iteratedFDeriv ℝ (k + 2) (fun w ↦ u w ℓ)) (ball (0 : ℂ) (ρ / 5)) := fun ℓ ↦ by
        let proj_B : (V →L[ℝ] V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) :=
          ContinuousLinearMap.compL ℝ V (V →L[ℝ] V) (V →L[ℝ] ℝ)
            (ContinuousLinearMap.compL ℝ V V ℝ (EuclideanSpace.proj ℓ))
        have hBu_cd : ContDiffOn ℝ (k + 1 : ℕ) (fun z ↦ proj_B (B (u z))) s :=
          proj_B.contDiff.comp_contDiffOn ((hB.of_le (by simp)).comp
            (hu_ck1.mono (ball_subset_ball (half_le_self hρ.le)))
            fun z hz ↦ hu_mem z (ball_subset_ball (by linarith) hz))
        let β_hol := ckHolderOfContDiffSucc
          (hBu_cd.contDiff_smul_of_tsupport_subset isOpen_ball
            (χ_d.contDiff (n := (k + 1 : ℕ))).contDiffOn hχs) χ_d.hasCompactSupport.smul_right
        let Q : TauCeti.CkHolderSpace k (1 / 2) ℂ ℝ :=
          -∑ i : Fin 2, (ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)).compCkHolder₂ (by norm_num)
            ((ContinuousLinearMap.id ℝ (V →L[ℝ] V →L[ℝ] ℝ)).compCkHolder₂
              (by norm_num) β_hol (D i)) (D i)
        have hQ_val : ∀ z : ℂ, (Q : ℂ → ℝ) z = ((χ_d : ℂ → ℝ) z) ^ 3 * g_raw ℓ z := fun z ↦ by
          have hsum_app :
              ∀ (S : Finset (Fin 2)) (F_i : Fin 2 → TauCeti.CkHolderSpace k (1 / 2) ℂ ℝ),
                (∑ i ∈ S, F_i i : TauCeti.CkHolderSpace k (1 / 2) ℂ ℝ) z =
                  ∑ i ∈ S, F_i i z :=
            fun S F_i ↦ by
              induction S using Finset.induction_on with
              | empty => simp [TauCeti.CkHolderSpace.coe_zero]
              | insert a S ha ih =>
                rw [Finset.sum_insert ha, TauCeti.CkHolderSpace.coe_add, Pi.add_apply,
                  Finset.sum_insert ha, ih]
          have hneg_app : ∀ F_0 : TauCeti.CkHolderSpace k (1 / 2) ℂ ℝ, (-F_0) z = -(F_0 z) :=
            fun F_0 ↦ by
              rw [show -F_0 = (-1 : ℝ) • F_0 by module, TauCeti.CkHolderSpace.coe_smul,
                Pi.smul_apply, smul_eq_mul, neg_one_mul]
          dsimp only [Q]; rw [hneg_app, hsum_app]
          simp only [ContinuousLinearMap.compCkHolder₂_apply, ContinuousLinearMap.id_apply,
            β_hol, ckHolderOfContDiffSucc, TauCeti.CkHolderSpace.coe_ofContDiff, hD_apply,
            proj_B, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
            map_smul, smul_apply, smul_eq_mul, g_raw, Fin.sum_univ_two, PiLp.add_apply]
          have hp0 : (EuclideanSpace.proj (𝕜 := ℝ) ℓ) (B (u z) (d 0 z) (d 0 z)) =
              (B (u z) (fderiv ℝ u z (b 0)) (fderiv ℝ u z (b 0))) ℓ := rfl
          have hp1 : (EuclideanSpace.proj (𝕜 := ℝ) ℓ) (B (u z) (d 1 z) (d 1 z)) =
              (B (u z) (fderiv ℝ u z (b 1)) (fderiv ℝ u z (b 1))) ℓ := rfl
          rw [hp0, hp1]; ring
        have hQ_supp : Function.support (Q : ℂ → ℝ) ⊆ closedBall (0 : ℂ) (5 * ρ / 12) :=
          fun z hz ↦ by
            rw [Function.mem_support, hQ_val] at hz
            exact χ_d.tsupport_eq ▸ subset_tsupport _ fun h ↦ hz (by simp [h])
        have hQ_sm : ContDiffOn ℝ ∞ (Q : ℂ → ℝ) ({0}ᶜ) := by
          rw [funext hQ_val]
          exact contDiffOn_compl_singleton_cutoff_mul (χ_d.contDiff.pow 3)
            ((closure_mono fun z hz ↦ by
              rw [Function.mem_support] at hz ⊢; exact fun h0 ↦ hz (by simp [h0])).trans
                (hχs.trans (ball_subset_ball (by linarith)))) (hg_raw_smooth ℓ)
        obtain ⟨hP_ck2, H_P, hP_hol⟩ := planarPotential_gain_two_of_ckHolder
          (R_in := 5 * ρ / 12) (R_out := ρ / 5) (by positivity) (by positivity) Q hQ_supp
          (hQ_sm.of_le (by simp))
        have hQ_lp2 : MemLp (Q : ℂ → ℝ) 2 volume :=
          memLp_two_of_contDiffOn_compl_singleton_bounded hQ_supp Q.contDiff.continuous.continuousOn
            fun z ↦ (Real.norm_eq_abs _).symm.trans_le (Q.norm_apply_le z)
        have hH_sm := contDiffOn_infty_add_planarPotential_on_ball
          (r_in := ρ / 3) (r_cut := 5 * ρ / 12) (by linarith) (by linarith)
          (((EuclideanSpace.proj ℓ).continuous.comp_continuousOn hu_cont).mono
            (ball_subset_ball hr₀_R.le))
          (hweak_u ℓ) hQ_supp hQ_lp2 fun z hz ↦ by
            rw [hQ_val z, χ_d.one_of_mem_closedBall (ball_subset_closedBall hz.1), one_pow, one_mul]
            exact (ite_eq_right_iff.mpr fun h ↦ (hz.2 h).elim).symm
        exact sub_potential_contDiffOn_holderOnWith (by positivity) (by linarith : ρ / 5 < ρ / 3)
          (by funext w; simp) hH_sm (hP_ck2.mono (ball_subset_ball (by linarith)))
          (hP_hol.mono ball_subset_closedBall)
      obtain ⟨hu_next, H_next, hhol_next⟩ := contDiffOn_and_holder_of_coords
        (fun ℓ ↦ (hcoord_step ℓ).1) (fun ℓ ↦ (hcoord_step ℓ).2)
      exact ⟨ρ / 5, by positivity, by linarith, hu_next, H_next, hhol_next⟩
  have hu_at0 : ContDiffAt ℝ ∞ u 0 := contDiffAt_infty.mpr fun n ↦ by
    obtain ⟨ρ, hρ, -, hu_n1, -⟩ := h_ind n
    exact (hu_n1.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).of_le
      (by exact_mod_cast Nat.le_succ n)
  have hu_all : ContDiffOn ℝ ∞ u (ball (0 : ℂ) R) := fun z hz ↦ by
    rcases eq_or_ne z 0 with rfl | hz0
    · exact hu_at0.contDiffWithinAt
    · exact (hu_smooth.contDiffAt
        ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz, hz0⟩)).contDiffWithinAt
  rw [show U = u ∘ e.symm by funext x; simp [u]]
  exact hu_all.comp e.symm.contDiff.contDiffOn
    fun x hx ↦ by simpa [mem_ball_zero_iff, e.symm.norm_map] using hx

end Papers.arxiv_2503_12804
