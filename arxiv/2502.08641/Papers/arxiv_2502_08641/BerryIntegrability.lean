module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, "Constructing optimal Wannier
   functions via potential theory: isolated single band for matrix models", arXiv:2502.08641
   (v3), https://arxiv.org/abs/2502.08641v3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08641.BerryCurve

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.UnitInterval

/-!
# Local-to-Global Integrability of Berry Parallel Transport (Section 5.2)

This file formalizes the local-to-global integrability theorem (`thm:intecond`, `eq:comp2`) and
its curvature-compatibility converse from Section 5.2 of Hanwen Zhang, *"Constructing optimal
Wannier functions via potential theory: isolated single band for matrix models"*
(`arXiv:2502.08641v3`):

* `eqOn_smul_of_hasBerryTransport`: uniqueness up to a constant scalar multiple on connected open
  domains.
* `hasBerryTransport_exists_unique`: existence and uniqueness of a global `C^2` solution to
  `HasBerryTransport M A u U` on a simply connected open domain `U` when `A` is `C^1` and
  `curl2D A = berryCurvatureXY M`.
* `hasBerryTransport_exists_unique_analytic`: analytic regularity corollary producing a global
  real-analytic solution when `A` is real-analytic.
* `curl2D_eq_berryCurvatureXY_of_hasBerryTransport`: necessity of the curvature compatibility
  condition `curl2D A = berryCurvatureXY M` for any `C^2` solution.
-/

public section

noncomputable section

open Complex Filter Fourier Matrix MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Elementwise Real RealInnerProductSpace

namespace Papers.arxiv_2502_08641

section Integrability

@[ext]
private structure BerryPoint {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)
    (U : Set (EuclideanSpace ℝ (Fin 2))) where
  k : U
  v : n → ℂ
  eig : M.H k.1 *ᵥ v = (M.E k.1 : ℂ) • v

private def IsBerrySol {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)
    (U : Set (EuclideanSpace ℝ (Fin 2)))
    (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (w : EuclideanSpace ℝ (Fin 2) → n → ℂ) : Prop :=
  0 < r ∧ Metric.ball c r ⊆ U ∧ ContDiffOn ℝ 2 w (Metric.ball c r) ∧
    HasBerryTransport M A w (Metric.ball c r) ∧
    ∀ y ∈ Metric.ball c r, M.H y *ᵥ w y = (M.E y : ℂ) • w y

private theorem berrySol_pos {L : Lattice2D} {n : Type*} [Fintype n] {M : BlochBandModel L n}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {w : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    (hsol : IsBerrySol M U A c r w) : 0 < r := hsol.1

private theorem berrySol_ball_sub {L : Lattice2D} {n : Type*} [Fintype n]
    {M : BlochBandModel L n} {U : Set (EuclideanSpace ℝ (Fin 2))}
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {c : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} {w : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hsol : IsBerrySol M U A c r w) :
    Metric.ball c r ⊆ U := hsol.2.1

private theorem berrySol_cd {L : Lattice2D} {n : Type*} [Fintype n] {M : BlochBandModel L n}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {w : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    (hsol : IsBerrySol M U A c r w) : ContDiffOn ℝ 2 w (Metric.ball c r) := hsol.2.2.1

private theorem berrySol_diff {L : Lattice2D} {n : Type*} [Fintype n] {M : BlochBandModel L n}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {w : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    (hsol : IsBerrySol M U A c r w) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ Metric.ball c r) :
    DifferentiableAt ℝ w y :=
  ((berrySol_cd hsol).contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num)

private theorem berrySol_bt {L : Lattice2D} {n : Type*} [Fintype n] {M : BlochBandModel L n}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {w : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    (hsol : IsBerrySol M U A c r w) : HasBerryTransport M A w (Metric.ball c r) := hsol.2.2.2.1

private theorem berrySol_eig {L : Lattice2D} {n : Type*} [Fintype n] {M : BlochBandModel L n}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {w : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    (hsol : IsBerrySol M U A c r w) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ Metric.ball c r) :
    M.H y *ᵥ w y = (M.E y : ℂ) • w y := hsol.2.2.2.2 y hy

variable {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)

private theorem hasBerryTransport_smul {V : Set (EuclideanSpace ℝ (Fin 2))}
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    (hv_diff : ∀ k ∈ V, DifferentiableAt ℝ v k)
    (hbt : HasBerryTransport M A v V) (c : ℂ) :
    HasBerryTransport M A (fun k ↦ c • v k) V := by
  rw [hasBerryTransport_iff] at hbt ⊢
  intro k hk
  obtain ⟨_, hx, hy⟩ := hbt k hk
  have hsmul : ∀ dir : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fun x ↦ c • v x) k dir = c • fderiv ℝ v k dir := fun dir ↦ by
    let smCLM : (n → ℂ) →L[ℝ] (n → ℂ) := c • ContinuousLinearMap.id ℝ (n → ℂ)
    have hfd := (smCLM.hasFDerivAt.comp k (hv_diff k hk).hasFDerivAt).fderiv
    change (fderiv ℝ (⇑smCLM ∘ v) k) dir = _
    rw [hfd]; rfl
  exact ⟨(hv_diff k hk).const_smul c,
    by rw [kDerivX_def, hsmul, ← kDerivX_def, hx, smul_sub, Matrix.mulVec_smul, smul_comm],
    by rw [kDerivY_def, hsmul, ← kDerivY_def, hy, smul_sub, Matrix.mulVec_smul, smul_comm]⟩

private theorem hasBerryTransport_sub {V : Set (EuclideanSpace ℝ (Fin 2))}
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    (hv₁_diff : ∀ k ∈ V, DifferentiableAt ℝ v₁ k)
    (hv₂_diff : ∀ k ∈ V, DifferentiableAt ℝ v₂ k)
    (hbt₁ : HasBerryTransport M A v₁ V) (hbt₂ : HasBerryTransport M A v₂ V) :
    HasBerryTransport M A (fun k ↦ v₁ k - v₂ k) V := by
  rw [hasBerryTransport_iff] at hbt₁ hbt₂ ⊢
  intro k hk
  obtain ⟨_, hx₁, hy₁⟩ := hbt₁ k hk
  obtain ⟨_, hx₂, hy₂⟩ := hbt₂ k hk
  have hsub := fderiv_sub (hv₁_diff k hk) (hv₂_diff k hk)
  refine ⟨(hv₁_diff k hk).sub (hv₂_diff k hk), ?_, ?_⟩
  · rw [kDerivX_def]
    change (fderiv ℝ (v₁ - v₂) k) (EuclideanSpace.single 0 1) = _
    rw [hsub, FunLike.coe_sub, Pi.sub_apply, ← kDerivX_def, ← kDerivX_def, hx₁, hx₂,
      Matrix.mulVec_sub]
    ext i; simp; ring
  · rw [kDerivY_def]
    change (fderiv ℝ (v₁ - v₂) k) (EuclideanSpace.single 1 1) = _
    rw [hsub, FunLike.coe_sub, Pi.sub_apply, ← kDerivY_def, ← kDerivY_def, hy₁, hy₂,
      Matrix.mulVec_sub]
    ext i; simp; ring

/-- Uniqueness up to a constant scalar multiple on connected open domains for solutions of
`HasBerryTransport M A` (`thm:intecond`). -/
theorem eqOn_smul_of_hasBerryTransport {V : Set (EuclideanSpace ℝ (Fin 2))}
    (hV_open : IsOpen V) (hV_conn : IsPreconnected V) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ V)
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hA : ContinuousOn A V)
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    (hv₁_diff : ∀ k ∈ V, DifferentiableAt ℝ v₁ k)
    (hv₂_diff : ∀ k ∈ V, DifferentiableAt ℝ v₂ k)
    (hbt₁ : HasBerryTransport M A v₁ V) (hbt₂ : HasBerryTransport M A v₂ V)
    (c : ℂ) (hp_eq : v₁ p = c • v₂ p) :
    Set.EqOn v₁ (fun k ↦ c • v₂ k) V := by
  let w : EuclideanSpace ℝ (Fin 2) → n → ℂ := fun k ↦ v₁ k - c • v₂ k
  have hw_diff : ∀ k ∈ V, DifferentiableAt ℝ w k := fun k hk ↦
    (hv₁_diff k hk).sub ((hv₂_diff k hk).const_smul c)
  have hw_bt : HasBerryTransport M A w V :=
    hasBerryTransport_sub M hv₁_diff (fun k hk ↦ (hv₂_diff k hk).const_smul c) hbt₁
      (hasBerryTransport_smul M hv₂_diff hbt₂ c)
  have hw_p : w p = 0 := sub_eq_zero.mpr hp_eq
  have hpres := eigenvector_and_norm_preserved_of_hasBerryTransport M hV_open hV_conn hp hA
    hw_diff hw_bt (by simp [hw_p])
  intro k hk
  have hnorm0 : star (w k) ⬝ᵥ w k = 0 := by simpa [hw_p] using (hpres k hk).2
  have hre0 : (∑ i : n, ‖w k i‖ ^ 2) = 0 := by
    have hre : (star (w k) ⬝ᵥ w k).re = 0 := by rw [hnorm0, Complex.zero_re]
    rw [dotProduct, Complex.re_sum] at hre
    have hsum_eq : (∑ i : n, (star (w k) i * w k i).re) = ∑ i : n, ‖w k i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]; simp
    rwa [hsum_eq] at hre
  exact sub_eq_zero.mp (funext fun i ↦ norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hre0 i (Finset.mem_univ i))

private def spaceProdEquiv : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let e : (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
      invFun := fun k ↦ (k 0, k 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun k ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  e.toContinuousLinearEquiv

private theorem spaceProdEquiv_fst_unit :
    spaceProdEquiv (1, 0) = (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) := by
  ext i; fin_cases i <;> simp [spaceProdEquiv]

private theorem spaceProdEquiv_snd_unit :
    spaceProdEquiv (0, 1) = (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) := by
  ext i; fin_cases i <;> simp [spaceProdEquiv]

private theorem exists_unit_eigenvector_local (k : EuclideanSpace ℝ (Fin 2)) :
    ∃ u : n → ℂ, star u ⬝ᵥ u = 1 ∧ M.H k *ᵥ u = (M.E k : ℂ) • u := by
  obtain ⟨v, hv_ne, hv_eig⟩ := (M.E_simple k).1
  have hsum : (star v ⬝ᵥ v).re = ∑ i : n, ‖v i‖ ^ 2 := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]; simp
  have him : (star v ⬝ᵥ v).im = 0 := by
    simp only [dotProduct, Complex.im_sum, Complex.mul_im]
    exact Finset.sum_eq_zero fun i _ ↦ by simp; ring
  have hre_pos : 0 < (star v ⬝ᵥ v).re := by
    rw [hsum]; obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  let c : ℝ := Real.sqrt (star v ⬝ᵥ v).re
  refine ⟨(c⁻¹ : ℂ) • v, ?_, by rw [Matrix.mulVec_smul, hv_eig, smul_comm]⟩
  have hnorm_re : (star v ⬝ᵥ v : ℂ) = ((star v ⬝ᵥ v).re : ℂ) := Complex.ext rfl him
  calc star ((c⁻¹ : ℂ) • v) ⬝ᵥ ((c⁻¹ : ℂ) • v)
      = ((c ^ 2)⁻¹ : ℂ) * (star v ⬝ᵥ v) := by
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
          Finset.mul_sum, star_inv₀, Complex.star_def, Complex.conj_ofReal]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 1 := by
        rw [hnorm_re]
        norm_cast
        rw [Real.sq_sqrt hre_pos.le, inv_mul_cancel₀ hre_pos.ne']

private theorem analyticOnNhd_berryConnection {S : Set (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hw : AnalyticOnNhd ℝ w S) :
    AnalyticOnNhd ℝ (berryConnection w) S := fun k hk ↦ by
  have hcomp : ∀ v : EuclideanSpace ℝ (Fin 2),
      AnalyticAt ℝ (fun y ↦ (Complex.I * (star (w y) ⬝ᵥ fderiv ℝ w y v)).re) k := fun v ↦ by
    have hfd_v : AnalyticAt ℝ (fun y ↦ fderiv ℝ w y v) k :=
      ((ContinuousLinearMap.apply ℝ (n → ℂ) v).analyticAt _).comp (hw k hk).fderiv
    have hsum : (fun y ↦ star (w y) ⬝ᵥ fderiv ℝ w y v) =
        fun y ↦ ∑ i : n, Complex.conjCLE (w y i) * fderiv ℝ w y v i := by
      ext y; simp [dotProduct]
    have hdot : AnalyticAt ℝ (fun y ↦ star (w y) ⬝ᵥ fderiv ℝ w y v) k := by
      rw [hsum]
      exact Finset.analyticAt_fun_sum Finset.univ fun i _ ↦
        ((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).analyticAt _).comp
            (hw k hk))).mul
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).analyticAt _).comp hfd_v)
    exact (Complex.reCLM.analyticAt _).comp (analyticAt_const.mul hdot)
  have heq_vec : berryConnection w =
      fun y ↦ berryConnectionX w y • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) +
        berryConnectionY w y • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) := by
    ext y i; fin_cases i <;> simp [berryConnection_def]
  rw [heq_vec]
  exact (((hcomp _).congr (Eventually.of_forall fun y ↦
      by rw [berryConnectionX_def, kDerivX_def])).smul analyticAt_const).add
    (((hcomp _).congr (Eventually.of_forall fun y ↦
      by rw [berryConnectionY_def, kDerivY_def])).smul analyticAt_const)

private def scalarI1x1CLM : ℝ →L[ℝ] Matrix (Fin 1) (Fin 1) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun r ↦ Matrix.of fun _ _ ↦ Complex.I * (r : ℂ)
      map_add' := fun a b ↦ by ext i j; simp [mul_add]
      map_smul' := fun r a ↦ by ext i j; simp [Complex.real_smul]; ring }

private theorem exists_local_blochFrame_square
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) :
    let I₁ := Set.Ioo (c 0 - r / 2) (c 0 + r / 2)
    let I₂ := Set.Ioo (c 1 - r / 2) (c 1 + r / 2)
    let S := spaceProdEquiv '' (I₁ ×ˢ I₂)
    S ⊆ Metric.ball c r ∧ IsOpen S ∧ IsPreconnected S ∧
      Metric.ball c (r / 2) ⊆ S ∧
      ∃ w : EuclideanSpace ℝ (Fin 2) → n → ℂ,
        AnalyticOnNhd ℝ w S ∧ IsBlochFrame M w S := by
  intro I₁ I₂ S
  have hS_sub : S ⊆ Metric.ball c r := by
    rintro _ ⟨p, ⟨hp₁, hp₂⟩, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have h0 : |p.1 - c 0| < r / 2 := abs_lt.mpr ⟨by linarith [hp₁.1], by linarith [hp₁.2]⟩
    have h1 : |p.2 - c 1| < r / 2 := abs_lt.mpr ⟨by linarith [hp₂.1], by linarith [hp₂.2]⟩
    have hsq : ‖spaceProdEquiv p - c‖ ^ 2 < r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have ha0 : (spaceProdEquiv p - c) 0 = p.1 - c 0 := rfl
      have ha1 : (spaceProdEquiv p - c) 1 = p.2 - c 1 := rfl
      simp only [Real.norm_eq_abs, sq_abs, ha0, ha1]
      nlinarith [sq_abs (p.1 - c 0), sq_abs (p.2 - c 1),
        sq_lt_sq' (by linarith [abs_nonneg (p.1 - c 0)]) h0,
        sq_lt_sq' (by linarith [abs_nonneg (p.2 - c 1)]) h1]
    exact lt_of_pow_lt_pow_left₀ 2 hr.le hsq
  have hS_open : IsOpen S :=
    spaceProdEquiv.toHomeomorph.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)
  have hS_preconn : IsPreconnected S :=
    ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.image _
      spaceProdEquiv.continuous.continuousOn
  have hball2_sub : Metric.ball c (r / 2) ⊆ S := fun y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h0 : |y 0 - c 0| < r / 2 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (y - c) 0).trans_lt hy
    have h1 : |y 1 - c 1| < r / 2 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (y - c) 1).trans_lt hy
    refine ⟨(y 0, y 1), ⟨⟨by linarith [(abs_lt.mp h0).1], by linarith [(abs_lt.mp h0).2]⟩,
      ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩⟩,
      by ext i; fin_cases i <;> rfl⟩
  obtain ⟨w₀, hw₀_norm, hw₀_eig⟩ := exists_unit_eigenvector_local M c
  let γ₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ spaceProdEquiv (x, c 1)
  have hγ₁_ana : AnalyticOnNhd ℝ γ₁ I₁ := fun x _ ↦
    (spaceProdEquiv.analyticAt _).comp (analyticAt_id.prod analyticAt_const)
  have hc0_I₁ : c 0 ∈ I₁ := ⟨by linarith, by linarith⟩
  have hc1_I₂ : c 1 ∈ I₂ := ⟨by linarith, by linarith⟩
  have hγ₁_c0 : γ₁ (c 0) = c := by ext i; fin_cases i <;> rfl
  obtain ⟨v₁, hv₁_c0, hv₁_ana, hv₁_eig, _, _, hv₁_norm, -⟩ :=
    exists_unique_kato_curve M isOpen_Ioo (convex_Ioo _ _) hc0_I₁ hγ₁_ana (by rwa [hγ₁_c0])
  let M_ode : ℝ × ℝ → Matrix n n ℂ := fun p ↦ kDerivY M.projector (spaceProdEquiv (p.2, p.1))
  have hM_ode_ana : AnalyticOnNhd ℝ M_ode (I₂ ×ˢ I₁) := fun p _ ↦
    (analyticOnNhd_kDerivY M.projector_analyticOnNhd _ trivial).comp
      ((spaceProdEquiv.analyticAt _).comp
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt p |>.prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt p)))
  obtain ⟨v₂, hv₂_ana, hv₂_init, hv₂_ode, -⟩ :=
    ODE.exists_unique_parametric_linearODE_analytic isOpen_Ioo (convex_Ioo _ _) isOpen_Ioo
      hc1_I₂ hM_ode_ana hv₁_ana
  let w : EuclideanSpace ℝ (Fin 2) → n → ℂ := fun k ↦ v₂ (k 1, k 0)
  have hw_ana : AnalyticOnNhd ℝ w S := by
    rintro k ⟨⟨x, y⟩, hxy, rfl⟩
    have hproj : AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1, z 0))
        (spaceProdEquiv (x, y)) :=
      ((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).analyticAt _).prod
        ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).analyticAt _)
    exact (hv₂_ana (y, x) ⟨hxy.2, hxy.1⟩).comp_of_eq hproj rfl
  have hw_frame : IsBlochFrame M w S := by
    rw [isBlochFrame_iff]
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    let γₓ : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ spaceProdEquiv (x, τ)
    have hγₓ_ana : AnalyticOnNhd ℝ γₓ I₂ := fun τ _ ↦
      (spaceProdEquiv.analyticAt _).comp (analyticAt_const.prod analyticAt_id)
    obtain ⟨η, _, _, η_eig, _, _, η_norm, η_uniq⟩ :=
      exists_unique_kato_curve M isOpen_Ioo (convex_Ioo _ _) hc1_I₂ hγₓ_ana (hv₁_eig x hx)
    have hderP : ∀ τ : ℝ, deriv (M.projector ∘ γₓ) τ = kDerivY M.projector (γₓ τ) := fun τ ↦ by
      have hline : HasDerivAt γₓ (EuclideanSpace.single 1 1) τ := by
        rw [← spaceProdEquiv_snd_unit]
        exact spaceProdEquiv.hasFDerivAt.comp_hasDerivAt τ
          ((hasDerivAt_const τ x).prodMk (hasDerivAt_id τ))
      have hP_comp :=
        ((M.projector_analyticOnNhd (γₓ τ) trivial).differentiableAt.hasFDerivAt).comp_hasDerivAt
          τ hline
      exact hP_comp.deriv.trans (kDerivY_def _ _).symm
    have hv₂_eq : Set.EqOn (fun τ ↦ v₂ (τ, x)) η I₂ :=
      η_uniq (fun τ ↦ v₂ (τ, x)) (hv₂_init x hx) fun τ hτ ↦ by
        rw [hderP τ]; exact hv₂_ode τ hτ x hx
    have hwk : w (spaceProdEquiv (x, y)) = η y := hv₂_eq hy
    rw [hwk]
    exact ⟨η_eig y hy, (η_norm y hy).trans ((hv₁_norm x hx).trans hw₀_norm)⟩
  exact ⟨hS_sub, hS_open, hS_preconn, hball2_sub, w, hw_ana, hw_frame⟩

private theorem exists_local_hasBerryTransport_ball_analytic
    {U : Set (EuclideanSpace ℝ (Fin 2))}
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hA : AnalyticOnNhd ℝ A U)
    (hcomp : ∀ k ∈ U, curl2D A k = berryCurvatureXY M k)
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ U) :
    ∃ u : EuclideanSpace ℝ (Fin 2) → n → ℂ,
      AnalyticOnNhd ℝ u (Metric.ball c (r / 2)) ∧
      IsBlochFrame M u (Metric.ball c (r / 2)) ∧
      HasBerryTransport M A u (Metric.ball c (r / 2)) := by
  obtain ⟨hS_sub, hS_open, hS_preconn, hball2_sub, w, hw_ana, hw_frame⟩ :=
    exists_local_blochFrame_square M hr
  let I₁ := Set.Ioo (c 0 - r / 2) (c 0 + r / 2)
  let I₂ := Set.Ioo (c 1 - r / 2) (c 1 + r / 2)
  let S := spaceProdEquiv '' (I₁ ×ˢ I₂)
  let B := berryConnection w
  have hB_ana : AnalyticOnNhd ℝ B S := analyticOnNhd_berryConnection hw_ana
  have hS_U : S ⊆ U := hS_sub.trans hball
  let M₁ : ℝ × ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun p ↦
    scalarI1x1CLM (B (spaceProdEquiv p) 0 - A (spaceProdEquiv p) 0)
  let M₂ : ℝ × ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun p ↦
    scalarI1x1CLM (B (spaceProdEquiv p) 1 - A (spaceProdEquiv p) 1)
  have hcomp_ana : ∀ i : Fin 2, AnalyticOnNhd ℝ
      (fun p : ℝ × ℝ ↦ B (spaceProdEquiv p) i - A (spaceProdEquiv p) i) (I₁ ×ˢ I₂) :=
    fun i p hp ↦ by
      have hpS : spaceProdEquiv p ∈ S := ⟨p, hp, rfl⟩
      exact (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).analyticAt _).comp
        ((hB_ana _ hpS).comp (spaceProdEquiv.analyticAt p))).sub
        (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).analyticAt _).comp
          ((hA _ (hS_U hpS)).comp (spaceProdEquiv.analyticAt p)))
  have hM₁_ana : AnalyticOnNhd ℝ M₁ (I₁ ×ˢ I₂) := fun p hp ↦
    (scalarI1x1CLM.analyticAt _).comp (hcomp_ana 0 p hp)
  have hM₂_ana : AnalyticOnNhd ℝ M₂ (I₁ ×ˢ I₂) := fun p hp ↦
    (scalarI1x1CLM.analyticAt _).comp (hcomp_ana 1 p hp)
  have hpfaff_int : ODE.IsPfaffianIntegrableOn M₁ M₂ (I₁ ×ˢ I₂) := by
    rw [ODE.isPfaffianIntegrableOn_iff]
    intro p hp
    have hpS : spaceProdEquiv p ∈ S := ⟨p, hp, rfl⟩
    let k := spaceProdEquiv p
    have hcurl_B : curl2D B k = berryCurvatureXY M k :=
      berryCurvatureXY_eq_curl2D_berryConnection M hS_open (hw_ana.contDiffOn hS_open.uniqueDiffOn)
        hw_frame hpS
    have hB_diff := (hB_ana k hpS).differentiableAt
    have hA_diff := (hA k (hS_U hpS)).differentiableAt
    have hderiv_comp : ∀ (i : Fin 2) (dir2 : ℝ × ℝ) (dir : EuclideanSpace ℝ (Fin 2)),
        spaceProdEquiv dir2 = dir →
        fderiv ℝ (fun q ↦ scalarI1x1CLM (B (spaceProdEquiv q) i - A (spaceProdEquiv q) i)) p dir2 =
          scalarI1x1CLM (fderiv ℝ (fun y ↦ B y i) k dir - fderiv ℝ (fun y ↦ A y i) k dir) := by
      intro i dir2 dir hdir
      have hBi : DifferentiableAt ℝ (fun y ↦ B y i) k :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.comp k hB_diff
      have hAi : DifferentiableAt ℝ (fun y ↦ A y i) k :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.comp k hA_diff
      have hcd := (scalarI1x1CLM.hasFDerivAt.comp p
        ((hBi.sub hAi).hasFDerivAt.comp p spaceProdEquiv.hasFDerivAt)).fderiv
      change (fderiv ℝ (⇑scalarI1x1CLM ∘ ((fun y ↦ B y i) - (fun y ↦ A y i)) ∘ ⇑spaceProdEquiv) p)
        dir2 = _
      rw [hcd]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hdir]
      congr 1; rw [fderiv_sub hBi hAi]; rfl
    have hf1 := hderiv_comp 0 (0, 1) _ spaceProdEquiv_snd_unit
    have hf2 := hderiv_comp 1 (1, 0) _ spaceProdEquiv_fst_unit
    have hcomm : M₁ p * M₂ p - M₂ p * M₁ p = 0 := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; ring
    rw [ODE.pfaffianCurvature_apply, hcomm, add_zero, hf1, hf2, ← map_sub]
    have hdiff_zero : (kDerivY (fun y ↦ B y 0) k - kDerivY (fun y ↦ A y 0) k) -
        (kDerivX (fun y ↦ B y 1) k - kDerivX (fun y ↦ A y 1) k) = 0 := by
      have heq : curl2D A k - curl2D B k = 0 := by rw [hcomp k (hS_U hpS), hcurl_B, sub_self]
      rw [curl2D_def, curl2D_def] at heq; linarith
    rw [← kDerivY_def, ← kDerivY_def, ← kDerivX_def, ← kDerivX_def, hdiff_zero, map_zero]
  have hc_rect : (c 0, c 1) ∈ I₁ ×ˢ I₂ := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨αVec, hα_ana, hα_init, hα_sol, -⟩ :=
    ODE.exists_unique_pfaffian_rectangle_analytic isOpen_Ioo (convex_Ioo _ _) isOpen_Ioo
      (convex_Ioo _ _) hc_rect hM₁_ana hM₂_ana hpfaff_int (fun _ ↦ 1)
  let α : EuclideanSpace ℝ (Fin 2) → ℂ := fun k ↦ αVec (k 0, k 1) 0
  let u : EuclideanSpace ℝ (Fin 2) → n → ℂ := fun k ↦ α k • w k
  have hα_ana_S : AnalyticOnNhd ℝ α S := by
    rintro k ⟨p, hp, rfl⟩
    have hproj : AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0, z 1))
        (spaceProdEquiv p) :=
      ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).analyticAt _).prod
        ((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).analyticAt _)
    have hp_eq : (spaceProdEquiv p 0, spaceProdEquiv p 1) = p := by cases p; rfl
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0 :
      (Fin 1 → ℂ) →L[ℝ] ℂ).analyticAt _).comp ((hα_ana p hp).comp_of_eq hproj hp_eq)
  have hu_ana_S : AnalyticOnNhd ℝ u S := fun k hk ↦ (hα_ana_S k hk).smul (hw_ana k hk)
  have hu_diff_S : ∀ k ∈ S, DifferentiableAt ℝ u k := fun k hk ↦ (hu_ana_S k hk).differentiableAt
  have hw_diff_S : ∀ k ∈ S, DifferentiableAt ℝ w k := fun k hk ↦ (hw_ana k hk).differentiableAt
  have hw_bt := hasBerryTransport_of_isBlochFrame M hS_open hw_diff_S hw_frame
  have hu_bt_S : HasBerryTransport M A u S := by
    rw [hasBerryTransport_iff] at hw_bt ⊢
    rintro _ ⟨p, hp, rfl⟩
    have hα_der := (ODE.isPfaffianSolutionOn_iff M₁ M₂ αVec (I₁ ×ˢ I₂)).mp hα_sol p hp
    have hα_diff_k := (hα_ana_S (spaceProdEquiv p) ⟨p, hp, rfl⟩).differentiableAt
    have hw_diff_k := hw_diff_S (spaceProdEquiv p) ⟨p, hp, rfl⟩
    have hα_eq : α (spaceProdEquiv p) = αVec p 0 := by dsimp [α]; cases p; rfl
    have hkX_α : kDerivX α (spaceProdEquiv p) =
        Complex.I * ((B (spaceProdEquiv p) 0 - A (spaceProdEquiv p) 0 : ℝ) : ℂ) *
          α (spaceProdEquiv p) := by
      have hline : HasDerivAt (fun t ↦ spaceProdEquiv (t, p.2))
          (EuclideanSpace.single 0 1) p.1 := by
        rw [← spaceProdEquiv_fst_unit]
        exact spaceProdEquiv.hasFDerivAt.comp_hasDerivAt p.1
          ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
      have hd1 : HasDerivAt (fun t ↦ αVec (t, p.2) 0) (kDerivX α (spaceProdEquiv p)) p.1 := by
        have hsp : spaceProdEquiv (p.1, p.2) = spaceProdEquiv p := rfl
        rw [kDerivX_def, ← hsp]
        exact (hα_diff_k.hasFDerivAt.comp_hasDerivAt p.1 hline).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hu := hd1.unique (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ)
        (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt p.1 hα_der.1))
      rw [hα_eq]; simpa [M₁, scalarI1x1CLM, Matrix.mulVec, dotProduct] using hu
    have hkY_α : kDerivY α (spaceProdEquiv p) =
        Complex.I * ((B (spaceProdEquiv p) 1 - A (spaceProdEquiv p) 1 : ℝ) : ℂ) *
          α (spaceProdEquiv p) := by
      have hline : HasDerivAt (fun s ↦ spaceProdEquiv (p.1, s))
          (EuclideanSpace.single 1 1) p.2 := by
        rw [← spaceProdEquiv_snd_unit]
        exact spaceProdEquiv.hasFDerivAt.comp_hasDerivAt p.2
          ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
      have hd1 : HasDerivAt (fun s ↦ αVec (p.1, s) 0) (kDerivY α (spaceProdEquiv p)) p.2 := by
        have hsp : spaceProdEquiv (p.1, p.2) = spaceProdEquiv p := rfl
        rw [kDerivY_def, ← hsp]
        exact (hα_diff_k.hasFDerivAt.comp_hasDerivAt p.2 hline).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hu := hd1.unique (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ)
        (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt p.2 hα_der.2))
      rw [hα_eq]; simpa [M₂, scalarI1x1CLM, Matrix.mulVec, dotProduct] using hu
    obtain ⟨_, hwX, hwY⟩ := hw_bt (spaceProdEquiv p) ⟨p, hp, rfl⟩
    have hsmul_der : ∀ dir : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ u (spaceProdEquiv p) dir =
          fderiv ℝ α (spaceProdEquiv p) dir • w (spaceProdEquiv p) +
            α (spaceProdEquiv p) • fderiv ℝ w (spaceProdEquiv p) dir := fun dir ↦ by
      have hf := (hα_diff_k.hasFDerivAt.smul hw_diff_k.hasFDerivAt).fderiv
      change (fderiv ℝ (α • w) (spaceProdEquiv p)) dir = _
      rw [hf]; simp [ContinuousLinearMap.smulRight_apply, add_comm]
    refine ⟨hu_diff_S (spaceProdEquiv p) ⟨p, hp, rfl⟩, ?_, ?_⟩
    · rw [kDerivX_def, hsmul_der, ← kDerivX_def, ← kDerivX_def, hkX_α, hwX]
      ext i
      simp only [u, B, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_sub]
      ring
    · rw [kDerivY_def, hsmul_der, ← kDerivY_def, ← kDerivY_def, hkY_α, hwY]
      ext i
      simp only [u, B, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_sub]
      ring
  have hc_S : c ∈ S := hball2_sub (Metric.mem_ball_self (half_pos hr))
  have hc_eq_c : u c = w c := by have hαc : α c = 1 := congrFun hα_init 0; simp [u, hαc]
  have hwc_frame := (isBlochFrame_iff M w S).mp hw_frame c hc_S
  have hpres := eigenvector_and_norm_preserved_of_hasBerryTransport M hS_open hS_preconn hc_S
    (hA.continuousOn.mono hS_U) hu_diff_S hu_bt_S (by rw [hc_eq_c]; exact hwc_frame.1)
  have hu_frame_S : IsBlochFrame M u S := (isBlochFrame_iff M u S).mpr fun k hk ↦
    ⟨(hpres k hk).1, (hpres k hk).2.trans (by rw [hc_eq_c]; exact hwc_frame.2)⟩
  refine ⟨u, hu_ana_S.mono hball2_sub,
    (isBlochFrame_iff M u _).mpr fun k hk ↦
      (isBlochFrame_iff M u S).mp hu_frame_S k (hball2_sub hk),
    (hasBerryTransport_iff M A u _).mpr fun k hk ↦
      (hasBerryTransport_iff M A u S).mp hu_bt_S k (hball2_sub hk)⟩

private theorem poincare_potential_hasFDerivAt {I₁ I₂ : Set ℝ}
    (hI₁ : IsOpen I₁) (hI₁_conv : Convex ℝ I₁) (hI₂ : IsOpen I₂) (hI₂_conv : Convex ℝ I₂)
    {c₀ c₁ : ℝ} (hc₀ : c₀ ∈ I₁) (hc₁ : c₁ ∈ I₂) {F₀ F₁ : ℝ × ℝ → ℝ}
    (hF₀ : ContDiffOn ℝ 1 F₀ (I₁ ×ˢ I₂)) (hF₁ : ContDiffOn ℝ 1 F₁ (I₁ ×ˢ I₂))
    (hcurl : ∀ p ∈ I₁ ×ˢ I₂, fderiv ℝ F₁ p (1, 0) = fderiv ℝ F₀ p (0, 1)) :
    let φ : ℝ × ℝ → ℝ := fun p ↦ (∫ s in c₀..p.1, F₀ (s, c₁)) + ∫ t in c₁..p.2, F₁ (p.1, t)
    ∀ p ∈ I₁ ×ˢ I₂, HasFDerivAt φ
      (F₀ p • ContinuousLinearMap.fst ℝ ℝ ℝ + F₁ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  intro φ ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩
  have hRect_open : IsOpen (I₁ ×ˢ I₂) := hI₁.prod hI₂
  have hF₀_diff : ∀ p ∈ I₁ ×ˢ I₂, DifferentiableAt ℝ F₀ p := fun p hp ↦
    (hF₀.contDiffAt (hRect_open.mem_nhds hp)).differentiableAt (by norm_num)
  have hF₁_diff : ∀ p ∈ I₁ ×ˢ I₂, DifferentiableAt ℝ F₁ p := fun p hp ↦
    (hF₁.contDiffAt (hRect_open.mem_nhds hp)).differentiableAt (by norm_num)
  let g₁ : ℝ × ℝ → ℝ := fun p ↦ ∫ s in c₀..p.1, F₀ (s, c₁)
  let g₂ : ℝ × ℝ → ℝ := fun p ↦ ∫ t in c₁..y₀, F₁ (p.1, t)
  let g₃ : ℝ × ℝ → ℝ := fun p ↦ ∫ t in y₀..p.2, F₁ (p.1, t)
  have hF₀_c1_cont : ContinuousOn (fun s ↦ F₀ (s, c₁)) I₁ :=
    hF₀.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨hs, hc₁⟩
  have hg₁_x : HasDerivAt (fun x ↦ ∫ s in c₀..x, F₀ (s, c₁)) (F₀ (x₀, c₁)) x₀ :=
    intervalIntegral.integral_hasDerivAt_right
      ((hF₀_c1_cont.mono (hI₁_conv.ordConnected.uIcc_subset hc₀ hx₀)).intervalIntegrable)
      ⟨I₁, hI₁.mem_nhds hx₀, hF₀_c1_cont.aestronglyMeasurable hI₁.measurableSet⟩
      (hF₀_c1_cont.continuousAt (hI₁.mem_nhds hx₀))
  have hg₁ : HasFDerivAt g₁ (F₀ (x₀, c₁) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x₀, y₀) := by
    refine (hg₁_x.hasFDerivAt.comp (x₀, y₀)
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv ?_
    ext <;> simp [mul_comm]
  have hI₂_sub : uIcc c₁ y₀ ⊆ I₂ := hI₂_conv.ordConnected.uIcc_subset hc₁ hy₀
  have hg₂_x : HasFDerivAt (fun x ↦ ∫ t in c₁..y₀, F₁ (x, t))
      (∫ t in c₁..y₀, fderiv ℝ (fun x ↦ F₁ (x, t)) x₀) x₀ :=
    intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (hI₁.mem_nhds hx₀)
      (hF₁.mono (Set.prod_mono Subset.rfl hI₂_sub))
  have hF₁_der_cont : ContinuousOn (fun t ↦ fderiv ℝ (fun x ↦ F₁ (x, t)) x₀) (uIcc c₁ y₀) := by
    have hfd_cont : ContinuousOn (fderiv ℝ F₁) (I₁ ×ˢ I₂) :=
      hF₁.continuousOn_fderiv_of_isOpen hRect_open le_rfl
    have hcomp_cont : ContinuousOn
        (fun t ↦ (fderiv ℝ F₁ (x₀, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) (uIcc c₁ y₀) :=
      (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ |>.flip (ContinuousLinearMap.inl ℝ ℝ ℝ)
        |>.continuous.comp_continuousOn)
        (hfd_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun t ht ↦ ⟨hx₀, hI₂_sub ht⟩)
    refine hcomp_cont.congr fun t ht ↦ ?_
    have hline : HasDerivAt (fun x ↦ (x, t)) (1, 0) x₀ :=
      (hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ t)
    have hf := ((hF₁_diff (x₀, t) ⟨hx₀, hI₂_sub ht⟩).hasFDerivAt.comp x₀ hline.hasFDerivAt).fderiv
    change fderiv ℝ (fun x ↦ F₁ (x, t)) x₀ = _ at hf
    ext
    simp [hf]
  have hF₀_der_cont : ContinuousOn (fun t ↦ fderiv ℝ F₀ (x₀, t) (0, 1)) (uIcc c₁ y₀) :=
    (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp_continuousOn
      ((hF₀.continuousOn_fderiv_of_isOpen hRect_open le_rfl).comp
        (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hx₀, hI₂_sub ht⟩)
  have hL₂_eval : (∫ t in c₁..y₀, fderiv ℝ (fun x ↦ F₁ (x, t)) x₀) 1 =
      F₀ (x₀, y₀) - F₀ (x₀, c₁) := by
    rw [ContinuousLinearMap.intervalIntegral_apply hF₁_der_cont.intervalIntegrable]
    have hint_eq : ∫ t in c₁..y₀, fderiv ℝ (fun x ↦ F₁ (x, t)) x₀ 1 =
        ∫ t in c₁..y₀, fderiv ℝ F₀ (x₀, t) (0, 1) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have ht_I₂ : t ∈ I₂ := hI₂_sub ht
      have hline : HasDerivAt (fun x ↦ (x, t)) (1, 0) x₀ :=
        (hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ t)
      have hf := ((hF₁_diff (x₀, t) ⟨hx₀, ht_I₂⟩).hasFDerivAt.comp x₀ hline.hasFDerivAt).fderiv
      change fderiv ℝ (fun x ↦ F₁ (x, t)) x₀ = _ at hf
      rw [hf]
      simpa using hcurl (x₀, t) ⟨hx₀, ht_I₂⟩
    rw [hint_eq]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ ↦ F₀ (x₀, τ))
      (fun t ht ↦ (hF₀_diff (x₀, t) ⟨hx₀, hI₂_sub ht⟩).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t x₀).prodMk (hasDerivAt_id t)))
      hF₀_der_cont.intervalIntegrable
  have hg₂ : HasFDerivAt g₂ ((F₀ (x₀, y₀) - F₀ (x₀, c₁)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (x₀, y₀) := by
    refine (hg₂_x.comp (x₀, y₀) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv ?_
    ext
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.inl_apply, smul_apply, smul_eq_mul, hL₂_eval, mul_one]
    · simp
  have hg₃ : HasFDerivAt g₃ (F₁ (x₀, y₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have hF₁_cont : ContinuousAt F₁ (x₀, y₀) :=
      hF₁.continuousOn.continuousAt (hRect_open.mem_nhds ⟨hx₀, hy₀⟩)
    obtain ⟨δ₁, hδ₁, hball_sub⟩ := Metric.isOpen_iff.mp hRect_open (x₀, y₀) ⟨hx₀, hy₀⟩
    obtain ⟨δ₂, hδ₂, hball_ε⟩ := Metric.continuousAt_iff.mp hF₁_cont ε hε
    have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
    refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 hδ) fun h hh ↦ ?_
    change ‖g₃ ((x₀, y₀) + h) - g₃ (x₀, y₀) -
      (F₁ (x₀, y₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) h‖ ≤ ε * ‖h‖
    rw [mem_ball_zero_iff] at hh
    have h_dist1 : dist ((x₀, y₀) + h) (x₀, y₀) < δ₁ := by
      simpa [dist_eq_norm] using hh.trans_le (min_le_left _ _)
    have hh_mem : (x₀, y₀) + h ∈ I₁ ×ˢ I₂ := hball_sub h_dist1
    have h_sub_bound : ∀ t ∈ uIoc y₀ (y₀ + h.2), ‖F₁ (x₀ + h.1, t) - F₁ (x₀, y₀)‖ ≤ ε := by
      intro t ht
      have ht_uIcc : t ∈ uIcc y₀ (y₀ + h.2) := uIoc_subset_uIcc ht
      have ht_dist : |t - y₀| ≤ |h.2| := by
        rcases le_total y₀ (y₀ + h.2) with hle | hle
        · rw [uIcc_of_le hle] at ht_uIcc
          rw [abs_le]
          constructor <;> linarith [ht_uIcc.1, ht_uIcc.2, neg_abs_le h.2, le_abs_self h.2]
        · rw [uIcc_of_ge hle] at ht_uIcc
          rw [abs_le]
          constructor <;> linarith [ht_uIcc.1, ht_uIcc.2, neg_abs_le h.2, le_abs_self h.2]
      have hpt_dist : dist (x₀ + h.1, t) (x₀, y₀) < δ₂ := by
        have h1 : ‖(x₀ + h.1, t) - (x₀, y₀)‖ ≤ ‖h‖ := by
          rw [Prod.norm_def, Prod.norm_def]
          simp only [Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left, Real.norm_eq_abs]
          exact max_le (le_max_left _ _) (ht_dist.trans (le_max_right _ _))
        rw [dist_eq_norm]
        exact h1.trans_lt (hh.trans_le (min_le_right _ _))
      exact (hball_ε hpt_dist).le
    have h_int_F₁ : IntervalIntegrable (fun t ↦ F₁ (x₀ + h.1, t)) volume y₀ (y₀ + h.2) := by
      have hI₂_sub' : uIcc y₀ (y₀ + h.2) ⊆ I₂ :=
        hI₂_conv.ordConnected.uIcc_subset hy₀ hh_mem.2
      exact (hF₁.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨hh_mem.1, hI₂_sub' ht⟩).intervalIntegrable
    have hg₃_p₀ : g₃ (x₀, y₀) = 0 := by simp [g₃]
    have hdiff_eq : g₃ ((x₀, y₀) + h) - g₃ (x₀, y₀) -
        (F₁ (x₀, y₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) h =
        ∫ t in y₀..(y₀ + h.2), (F₁ (x₀ + h.1, t) - F₁ (x₀, y₀)) := by
      rw [hg₃_p₀, sub_zero]
      have hc_eq : (F₁ (x₀, y₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) h =
          ∫ _ in y₀..(y₀ + h.2), F₁ (x₀, y₀) := by
        simp [intervalIntegral.integral_const, mul_comm]
      rw [hc_eq]
      dsimp only [g₃, Prod.fst_add, Prod.snd_add]
      rw [← intervalIntegral.integral_sub h_int_F₁ intervalIntegrable_const]
    rw [hdiff_eq]
    calc ‖∫ t in y₀..(y₀ + h.2), (F₁ (x₀ + h.1, t) - F₁ (x₀, y₀))‖
        ≤ ε * |(y₀ + h.2) - y₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const h_sub_bound
      _ = ε * ‖h.2‖ := by simp [Real.norm_eq_abs]
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_left (norm_snd_le h) hε.le
  have hφ_ev : φ =ᶠ[𝓝 (x₀, y₀)] fun p ↦ g₁ p + g₂ p + g₃ p := by
    filter_upwards [hRect_open.mem_nhds ⟨hx₀, hy₀⟩] with p hp
    have hF₁_p_cont : ContinuousOn (fun t ↦ F₁ (p.1, t)) I₂ :=
      hF₁.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨hp.1, ht⟩
    have h12 : IntervalIntegrable (fun t ↦ F₁ (p.1, t)) volume c₁ y₀ :=
      (hF₁_p_cont.mono (hI₂_conv.ordConnected.uIcc_subset hc₁ hy₀)).intervalIntegrable
    have h23 : IntervalIntegrable (fun t ↦ F₁ (p.1, t)) volume y₀ p.2 :=
      (hF₁_p_cont.mono (hI₂_conv.ordConnected.uIcc_subset hy₀ hp.2)).intervalIntegrable
    dsimp only [φ, g₁, g₂, g₃]
    rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals h12 h23]
  have hsum := (hg₁.add hg₂).add hg₃
  have hsum_L : (F₀ (x₀, c₁) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (F₀ (x₀, y₀) - F₀ (x₀, c₁)) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        F₁ (x₀, y₀) • ContinuousLinearMap.snd ℝ ℝ ℝ =
      F₀ (x₀, y₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        F₁ (x₀, y₀) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    ext <;> simp
  rw [hsum_L] at hsum
  exact hsum.congr_of_eventuallyEq hφ_ev

private theorem poincare_potential_contDiffOn {I₁ I₂ : Set ℝ}
    (hI₁ : IsOpen I₁) (hI₁_conv : Convex ℝ I₁) (hI₂ : IsOpen I₂) (hI₂_conv : Convex ℝ I₂)
    {c₀ c₁ : ℝ} (hc₀ : c₀ ∈ I₁) (hc₁ : c₁ ∈ I₂) {F₀ F₁ : ℝ × ℝ → ℝ}
    (hF₀ : ContDiffOn ℝ 1 F₀ (I₁ ×ˢ I₂)) (hF₁ : ContDiffOn ℝ 1 F₁ (I₁ ×ˢ I₂))
    (hcurl : ∀ p ∈ I₁ ×ˢ I₂, fderiv ℝ F₁ p (1, 0) = fderiv ℝ F₀ p (0, 1)) :
    let φ : ℝ × ℝ → ℝ := fun p ↦ (∫ s in c₀..p.1, F₀ (s, c₁)) + ∫ t in c₁..p.2, F₁ (p.1, t)
    ContDiffOn ℝ 2 φ (I₁ ×ˢ I₂) := by
  intro φ
  have hφ_fd := poincare_potential_hasFDerivAt hI₁ hI₁_conv hI₂ hI₂_conv hc₀ hc₁ hF₀ hF₁ hcurl
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := rfl
  rw [h2, contDiffOn_succ_iff_fderiv_of_isOpen (hI₁.prod hI₂)]
  refine ⟨fun p hp ↦ (hφ_fd p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have hfd_eq : Set.EqOn (fderiv ℝ φ)
      (fun p ↦ F₀ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        F₁ p • ContinuousLinearMap.snd ℝ ℝ ℝ) (I₁ ×ˢ I₂) :=
    fun p hp ↦ (hφ_fd p hp).fderiv
  exact ((hF₀.smul contDiffOn_const).add (hF₁.smul contDiffOn_const)).congr hfd_eq

private theorem exists_local_hasBerryTransport_ball {U : Set (EuclideanSpace ℝ (Fin 2))}
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hA : ContDiffOn ℝ 1 A U)
    (hcomp : ∀ k ∈ U, curl2D A k = berryCurvatureXY M k)
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ U) :
    ∃ u : EuclideanSpace ℝ (Fin 2) → n → ℂ,
      ContDiffOn ℝ 2 u (Metric.ball c (r / 2)) ∧
      IsBlochFrame M u (Metric.ball c (r / 2)) ∧
      HasBerryTransport M A u (Metric.ball c (r / 2)) := by
  obtain ⟨hS_sub, hS_open, _, hball2_sub, w, hw_ana, hw_frame⟩ :=
    exists_local_blochFrame_square M hr
  let I₁ := Set.Ioo (c 0 - r / 2) (c 0 + r / 2)
  let I₂ := Set.Ioo (c 1 - r / 2) (c 1 + r / 2)
  let S := spaceProdEquiv '' (I₁ ×ˢ I₂)
  let B := berryConnection w
  have hB_ana : AnalyticOnNhd ℝ B S := analyticOnNhd_berryConnection hw_ana
  have hB_cd1 : ContDiffOn ℝ 1 B S := hB_ana.contDiffOn hS_open.uniqueDiffOn
  have hS_U : S ⊆ U := hS_sub.trans hball
  have hA_cd1 : ContDiffOn ℝ 1 A S := hA.mono hS_U
  let F : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ B (spaceProdEquiv p) - A (spaceProdEquiv p)
  let F₀ : ℝ × ℝ → ℝ := fun p ↦ F p 0
  let F₁ : ℝ × ℝ → ℝ := fun p ↦ F p 1
  have hF_cd1 : ContDiffOn ℝ 1 F (I₁ ×ˢ I₂) :=
    (hB_cd1.sub hA_cd1).comp spaceProdEquiv.contDiff.contDiffOn fun p hp ↦ ⟨p, hp, rfl⟩
  have hF₀_cd1 : ContDiffOn ℝ 1 F₀ (I₁ ×ˢ I₂) :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp_contDiffOn hF_cd1
  have hF₁_cd1 : ContDiffOn ℝ 1 F₁ (I₁ ×ˢ I₂) :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp_contDiffOn hF_cd1
  have hcurl_rect : ∀ p ∈ I₁ ×ˢ I₂, fderiv ℝ F₁ p (1, 0) = fderiv ℝ F₀ p (0, 1) := by
    intro p hp
    have hpS : spaceProdEquiv p ∈ S := ⟨p, hp, rfl⟩
    let k := spaceProdEquiv p
    have hcurl_B : curl2D B k = berryCurvatureXY M k :=
      berryCurvatureXY_eq_curl2D_berryConnection M hS_open
        (hw_ana.contDiffOn hS_open.uniqueDiffOn) hw_frame hpS
    have hB_diff : DifferentiableAt ℝ B k := (hB_ana k hpS).differentiableAt
    have hA_diff : DifferentiableAt ℝ A k :=
      (hA_cd1.contDiffAt (hS_open.mem_nhds hpS)).differentiableAt (by norm_num)
    have hderiv_comp : ∀ (i : Fin 2) (dir2 : ℝ × ℝ) (dir : EuclideanSpace ℝ (Fin 2)),
        spaceProdEquiv dir2 = dir →
        fderiv ℝ (fun q ↦ F q i) p dir2 =
          fderiv ℝ (fun y ↦ B y i) k dir - fderiv ℝ (fun y ↦ A y i) k dir := by
      intro i dir2 dir hdir
      have hBi : DifferentiableAt ℝ (fun y ↦ B y i) k :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.comp k hB_diff
      have hAi : DifferentiableAt ℝ (fun y ↦ A y i) k :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.comp k hA_diff
      have hcd := ((hBi.sub hAi).hasFDerivAt.comp p spaceProdEquiv.hasFDerivAt).fderiv
      change (fderiv ℝ (((fun y ↦ B y i) - (fun y ↦ A y i)) ∘ ⇑spaceProdEquiv) p) dir2 = _
      rw [hcd]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hdir]
      rw [fderiv_sub hBi hAi]; rfl
    have hf0 := hderiv_comp 0 (0, 1) _ spaceProdEquiv_snd_unit
    have hf1 := hderiv_comp 1 (1, 0) _ spaceProdEquiv_fst_unit
    have heq : curl2D A k - curl2D B k = 0 := by rw [hcomp k (hS_U hpS), hcurl_B, sub_self]
    rw [curl2D_def, curl2D_def] at heq
    change fderiv ℝ (fun q ↦ F q 1) p (1, 0) = fderiv ℝ (fun q ↦ F q 0) p (0, 1)
    rw [hf1, hf0, ← kDerivX_def, ← kDerivX_def, ← kDerivY_def, ← kDerivY_def]
    linarith
  have hc0_I₁ : c 0 ∈ I₁ := ⟨by linarith, by linarith⟩
  have hc1_I₂ : c 1 ∈ I₂ := ⟨by linarith, by linarith⟩
  let φ : ℝ × ℝ → ℝ := fun p ↦ (∫ s in (c 0)..p.1, F₀ (s, c 1)) + ∫ t in (c 1)..p.2, F₁ (p.1, t)
  have hφ_fderiv := poincare_potential_hasFDerivAt isOpen_Ioo (convex_Ioo _ _) isOpen_Ioo
    (convex_Ioo _ _) hc0_I₁ hc1_I₂ hF₀_cd1 hF₁_cd1 hcurl_rect
  have hφ_cd2 : ContDiffOn ℝ 2 φ (I₁ ×ˢ I₂) :=
    poincare_potential_contDiffOn isOpen_Ioo (convex_Ioo _ _) isOpen_Ioo (convex_Ioo _ _)
      hc0_I₁ hc1_I₂ hF₀_cd1 hF₁_cd1 hcurl_rect
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦ φ (k 0, k 1)
  have hS_pre : ∀ k ∈ S, (k 0, k 1) ∈ I₁ ×ˢ I₂ := by
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩; exact hxy
  have hψ_cd2 : ContDiffOn ℝ 2 ψ S :=
    hφ_cd2.comp (spaceProdEquiv.symm.contDiff.contDiffOn) hS_pre
  let α : EuclideanSpace ℝ (Fin 2) → ℂ := fun k ↦ Complex.exp (Complex.I * (ψ k : ℂ))
  have hα_cd2 : ContDiffOn ℝ 2 α S :=
    (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hψ_cd2)).cexp
  let u : EuclideanSpace ℝ (Fin 2) → n → ℂ := fun k ↦ α k • w k
  have hw_cd2 : ContDiffOn ℝ 2 w S := hw_ana.contDiffOn hS_open.uniqueDiffOn
  have hu_cd2 : ContDiffOn ℝ 2 u S := hα_cd2.smul hw_cd2
  have hu_diff_S : ∀ k ∈ S, DifferentiableAt ℝ u k := fun k hk ↦
    (hu_cd2.contDiffAt (hS_open.mem_nhds hk)).differentiableAt (by norm_num)
  have hw_diff_S : ∀ k ∈ S, DifferentiableAt ℝ w k := fun k hk ↦ (hw_ana k hk).differentiableAt
  have hw_bt := hasBerryTransport_of_isBlochFrame M hS_open hw_diff_S hw_frame
  have hu_bt_S : HasBerryTransport M A u S := by
    rw [hasBerryTransport_iff] at hw_bt ⊢
    rintro _ ⟨p, hp, rfl⟩
    let k := spaceProdEquiv p
    have hkS : k ∈ S := ⟨p, hp, rfl⟩
    have hψ_fd : HasFDerivAt ψ
        ((F₀ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
          F₁ p • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          spaceProdEquiv.symm.toContinuousLinearMap) k := by
      have hp_eq : spaceProdEquiv.symm k = p := spaceProdEquiv.symm_apply_apply p
      have hφ' : HasFDerivAt φ
          (F₀ p • ContinuousLinearMap.fst ℝ ℝ ℝ + F₁ p • ContinuousLinearMap.snd ℝ ℝ ℝ)
          (spaceProdEquiv.symm k) := by
        rw [hp_eq]
        exact hφ_fderiv p hp
      exact hφ'.comp k spaceProdEquiv.symm.hasFDerivAt
    have hα_fd : HasFDerivAt α
        ((Complex.I * α k) •
          (Complex.ofRealCLM.comp
            ((F₀ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
              F₁ p • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
              spaceProdEquiv.symm.toContinuousLinearMap))) k := by
      have h1 : HasFDerivAt (fun y ↦ Complex.I * (ψ y : ℂ))
          (Complex.I • (Complex.ofRealCLM.comp
            ((F₀ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
              F₁ p • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
              spaceProdEquiv.symm.toContinuousLinearMap))) k :=
        (Complex.ofRealCLM.hasFDerivAt.comp k hψ_fd).const_mul Complex.I
      refine h1.cexp.congr_fderiv ?_
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
      ring
    have hα_diff_k : DifferentiableAt ℝ α k := hα_fd.differentiableAt
    have hw_diff_k : DifferentiableAt ℝ w k := hw_diff_S k hkS
    have hkX_α : kDerivX α k = Complex.I * ((B k 0 - A k 0 : ℝ) : ℂ) * α k := by
      rw [kDerivX_def, hα_fd.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      have hs0 : (spaceProdEquiv.symm (EuclideanSpace.single 0 1)) = (1, 0) := by
        rw [← spaceProdEquiv_fst_unit, spaceProdEquiv.symm_apply_apply]
      rw [hs0]
      simp only [F₀, F₁, F, PiLp.sub_apply, mul_one, mul_zero, add_zero, Complex.ofRealCLM_apply]
      have hsp : spaceProdEquiv p = k := rfl
      rw [hsp]; ring
    have hkY_α : kDerivY α k = Complex.I * ((B k 1 - A k 1 : ℝ) : ℂ) * α k := by
      rw [kDerivY_def, hα_fd.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      have hs1 : (spaceProdEquiv.symm (EuclideanSpace.single 1 1)) = (0, 1) := by
        rw [← spaceProdEquiv_snd_unit, spaceProdEquiv.symm_apply_apply]
      rw [hs1]
      simp only [F₀, F₁, F, PiLp.sub_apply, mul_zero, zero_add, mul_one, Complex.ofRealCLM_apply]
      have hsp : spaceProdEquiv p = k := rfl
      rw [hsp]; ring
    obtain ⟨_, hwX, hwY⟩ := hw_bt k hkS
    have hsmul_der : ∀ dir : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ u k dir = fderiv ℝ α k dir • w k + α k • fderiv ℝ w k dir := fun dir ↦ by
      have hf := (hα_diff_k.hasFDerivAt.smul hw_diff_k.hasFDerivAt).fderiv
      change (fderiv ℝ (α • w) k) dir = _
      rw [hf]; simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, add_comm]
    refine ⟨hu_diff_S k hkS, ?_, ?_⟩
    · rw [kDerivX_def, hsmul_der, ← kDerivX_def, ← kDerivX_def, hkX_α, hwX]
      ext i
      simp only [u, B, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_sub]
      ring
    · rw [kDerivY_def, hsmul_der, ← kDerivY_def, ← kDerivY_def, hkY_α, hwY]
      ext i
      simp only [u, B, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_sub]
      ring
  have hw_frame' := (isBlochFrame_iff M w S).mp hw_frame
  have hu_frame_S : IsBlochFrame M u S := (isBlochFrame_iff M u S).mpr fun k hk ↦ by
    refine ⟨?_, ?_⟩
    · dsimp only [u]
      rw [Matrix.mulVec_smul, (hw_frame' k hk).1, smul_comm]
    · have hnorm_α : star (α k) * α k = 1 := by
        have hst : star (α k) = Complex.exp (-Complex.I * (ψ k : ℂ)) := by
          dsimp only [α]
          rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
        rw [hst, ← Complex.exp_add]
        simp only [neg_mul, neg_add_cancel, Complex.exp_zero]
      calc star (α k • w k) ⬝ᵥ (α k • w k)
          = (star (α k) * α k) * (star (w k) ⬝ᵥ w k) := by
            simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 1 := by rw [hnorm_α, (hw_frame' k hk).2, one_mul]
  refine ⟨u, hu_cd2.mono hball2_sub,
    (isBlochFrame_iff M u _).mpr fun k hk ↦
      (isBlochFrame_iff M u S).mp hu_frame_S k (hball2_sub hk),
    (hasBerryTransport_iff M A u _).mpr fun k hk ↦
      (hasBerryTransport_iff M A u S).mp hu_bt_S k (hball2_sub hk)⟩

private theorem isBerrySol_mono {U : Set (EuclideanSpace ℝ (Fin 2))}
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {c c' : EuclideanSpace ℝ (Fin 2)}
    {r r' : ℝ} {w : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hsol : IsBerrySol M U A c r w)
    (hr' : 0 < r') (hsub : Metric.ball c' r' ⊆ Metric.ball c r) :
    IsBerrySol M U A c' r' w :=
  ⟨hr', hsub.trans (berrySol_ball_sub hsol), (berrySol_cd hsol).mono hsub,
    (hasBerryTransport_iff M A w _).mpr fun y hy ↦
      (hasBerryTransport_iff M A w _).mp (berrySol_bt hsol) y (hsub hy),
    fun _ hy ↦ berrySol_eig hsol (hsub hy)⟩

private theorem isBerrySol_smul {U : Set (EuclideanSpace ℝ (Fin 2))}
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {c : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} {w : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hsol : IsBerrySol M U A c r w) (a : ℂ) :
    IsBerrySol M U A c r (fun y ↦ a • w y) :=
  ⟨berrySol_pos hsol, berrySol_ball_sub hsol,
    (berrySol_cd hsol).const_smul a,
    hasBerryTransport_smul M (fun _ hy ↦ berrySol_diff hsol hy) (berrySol_bt hsol) a,
    fun y hy ↦ by rw [Matrix.mulVec_smul, berrySol_eig hsol hy, smul_comm]⟩

private theorem exists_local_berryFrame {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hA : ContDiffOn ℝ 1 A U)
    (hcomp : ∀ k ∈ U, curl2D A k = berryCurvatureXY M k)
    {c : EuclideanSpace ℝ (Fin 2)} (hc : c ∈ U) :
    ∃ (r : ℝ) (w : EuclideanSpace ℝ (Fin 2) → n → ℂ),
      IsBerrySol M U A c r w ∧ star (w c) ⬝ᵥ w c = 1 := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hU c hc
  obtain ⟨w, hw_cd, hw_frame, hw_bt⟩ :=
    exists_local_hasBerryTransport_ball M hA hcomp hr₀ hball₀
  have hwf := (isBlochFrame_iff M w (Metric.ball c (r₀ / 2))).mp hw_frame
  exact ⟨r₀ / 2, w, ⟨half_pos hr₀,
    (Metric.ball_subset_ball (half_le_self hr₀.le)).trans hball₀, hw_cd, hw_bt,
    fun y hy ↦ (hwf y hy).1⟩, (hwf c (Metric.mem_ball_self (half_pos hr₀))).2⟩

private theorem exists_local_berrySol {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hA : ContDiffOn ℝ 1 A U)
    (hcomp : ∀ k ∈ U, curl2D A k = berryCurvatureXY M k) (e : BerryPoint M U) :
    ∃ r w, IsBerrySol M U A e.k.1 r w ∧ w e.k.1 = e.v := by
  obtain ⟨r, w₀, hsol₀, hw₀_norm⟩ := exists_local_berryFrame M hU hA hcomp e.k.2
  have hw₀_ne : w₀ e.k.1 ≠ 0 := fun h0 ↦ by
    have : (1 : ℂ) = 0 := by simpa [h0] using hw₀_norm.symm
    norm_num at this
  obtain ⟨a, ha⟩ := (M.E_simple e.k.1).2 (w₀ e.k.1) e.v
    (berrySol_eig hsol₀ (Metric.mem_ball_self (berrySol_pos hsol₀))) e.eig hw₀_ne
  exact ⟨r, fun y ↦ a • w₀ y, isBerrySol_smul M hsol₀ a, ha.symm⟩

@[instance_reducible]
private def berryTopology {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hA : ContDiffOn ℝ 1 A U)
    (hcomp : ∀ k ∈ U, curl2D A k = berryCurvatureXY M k) :
    TopologicalSpace (BerryPoint M U) where
  IsOpen O := ∀ e ∈ O, ∃ r w, ∃ hsol : IsBerrySol M U A e.k.1 r w, w e.k.1 = e.v ∧
    ∀ (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ Metric.ball e.k.1 r),
      (⟨⟨y, berrySol_ball_sub hsol hy⟩, w y, berrySol_eig hsol hy⟩ : BerryPoint M U) ∈ O
  isOpen_univ := fun e _ ↦ by
    obtain ⟨r, w, hsol, hwe⟩ := exists_local_berrySol M hU hA hcomp e
    exact ⟨r, w, hsol, hwe, fun _ _ ↦ trivial⟩
  isOpen_inter O₁ O₂ h₁ h₂ := fun e ⟨he₁, he₂⟩ ↦ by
    obtain ⟨r₁, w₁, hsol₁, hw₁e, hO₁⟩ := h₁ e he₁
    obtain ⟨r₂, w₂, hsol₂, hw₂e, hO₂⟩ := h₂ e he₂
    have hr : 0 < min r₁ r₂ := lt_min (berrySol_pos hsol₁) (berrySol_pos hsol₂)
    have hb₁ : Metric.ball e.k.1 (min r₁ r₂) ⊆ Metric.ball e.k.1 r₁ :=
      Metric.ball_subset_ball (min_le_left _ _)
    have hb₂ : Metric.ball e.k.1 (min r₁ r₂) ⊆ Metric.ball e.k.1 r₂ :=
      Metric.ball_subset_ball (min_le_right _ _)
    have hsol := isBerrySol_mono M hsol₁ hr hb₁
    have heq : Set.EqOn w₁ w₂ (Metric.ball e.k.1 (min r₁ r₂)) := by
      simpa using eqOn_smul_of_hasBerryTransport M Metric.isOpen_ball
        (convex_ball _ _).isPreconnected (Metric.mem_ball_self hr)
        (hA.continuousOn.mono (berrySol_ball_sub hsol))
        (fun y hy ↦ berrySol_diff hsol hy)
        (fun y hy ↦ berrySol_diff hsol₂ (hb₂ hy)) (berrySol_bt hsol)
        ((hasBerryTransport_iff M A w₂ _).mpr fun y hy ↦
          (hasBerryTransport_iff M A w₂ _).mp (berrySol_bt hsol₂) y (hb₂ hy))
        1 (by simp [hw₁e, hw₂e])
    refine ⟨min r₁ r₂, w₁, hsol, hw₁e, fun y hy ↦ ⟨hO₁ y (hb₁ hy), ?_⟩⟩
    have hpt : (⟨⟨y, berrySol_ball_sub hsol hy⟩, w₁ y, berrySol_eig hsol hy⟩ : BerryPoint M U) =
        ⟨⟨y, berrySol_ball_sub hsol₂ (hb₂ hy)⟩, w₂ y, berrySol_eig hsol₂ (hb₂ hy)⟩ :=
      BerryPoint.ext rfl (heq hy)
    rw [hpt]; exact hO₂ y (hb₂ hy)
  isOpen_sUnion S hS := fun e ⟨O, hOS, heO⟩ ↦ by
    obtain ⟨r, w, hsol, hwe, hmem⟩ := hS O hOS e heO
    exact ⟨r, w, hsol, hwe, fun y hy ↦ ⟨O, hOS, hmem y hy⟩⟩

private lemma isOpen_berryTopology_iff {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hA : ContDiffOn ℝ 1 A U)
    (hcomp : ∀ k ∈ U, curl2D A k = berryCurvatureXY M k)
    [t : TopologicalSpace (BerryPoint M U)] (ht : t = berryTopology M hU hA hcomp)
    (O : Set (BerryPoint M U)) :
    IsOpen O ↔ ∀ e ∈ O, ∃ r w, ∃ hsol : IsBerrySol M U A e.k.1 r w, w e.k.1 = e.v ∧
      ∀ (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ Metric.ball e.k.1 r),
        (⟨⟨y, berrySol_ball_sub hsol hy⟩, w y, berrySol_eig hsol hy⟩ : BerryPoint M U) ∈ O := by
  subst ht
  change (berryTopology M hU hA hcomp).IsOpen O ↔ _
  exact Iff.rfl

private def berryChart {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hA : ContDiffOn ℝ 1 A U)
    (hcomp : ∀ k ∈ U, curl2D A k = berryCurvatureXY M k)
    [t : TopologicalSpace (BerryPoint M U)] (ht : t = berryTopology M hU hA hcomp)
    (hcont : Continuous (BerryPoint.k : BerryPoint M U → U))
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {w : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    (hsol : IsBerrySol M U A c r w) :
    OpenPartialHomeomorph (BerryPoint M U) U := by
  classical
  exact
    { toFun := BerryPoint.k
      invFun := fun y ↦ ⟨y, if hy : y.1 ∈ Metric.ball c r then w y.1 else 0, by
        split_ifs with hy
        · exact berrySol_eig hsol hy
        · simp⟩
      source := { e : BerryPoint M U | e.k.1 ∈ Metric.ball c r ∧ e.v = w e.k.1 }
      target := { y : U | y.1 ∈ Metric.ball c r }
      map_source' := fun _ he ↦ he.1
      map_target' := fun y hy ↦ by
        refine ⟨hy, ?_⟩
        change (if h : y.1 ∈ Metric.ball c r then w y.1 else 0) = w y.1
        split_ifs with h
        · rfl
        · exact False.elim (h hy)
      left_inv' := fun e he ↦ by
        refine BerryPoint.ext rfl ?_
        change (if h : e.k.1 ∈ Metric.ball c r then w e.k.1 else 0) = e.v
        split_ifs with h
        · exact he.2.symm
        · exact False.elim (h he.1)
      right_inv' := fun _ _ ↦ rfl
      open_source := (isOpen_berryTopology_iff M hU hA hcomp ht _).mpr fun e he ↦ by
        obtain ⟨δ, hδ, hballδ⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball e.k.1 he.1
        exact ⟨δ, w, isBerrySol_mono M hsol hδ hballδ, he.2.symm, fun y hy ↦ ⟨hballδ hy, rfl⟩⟩
      open_target := Metric.isOpen_ball.preimage continuous_subtype_val
      continuousOn_toFun := hcont.continuousOn
      continuousOn_invFun := fun y hy ↦ by
        refine (continuousWithinAt_iff_continuousAt
          ((Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds hy)).mpr ?_
        rw [ContinuousAt, _root_.tendsto_nhds]
        intro O hO hmem
        obtain ⟨r', w', hsol', hw'e, hw'O⟩ :=
          (isOpen_berryTopology_iff M hU hA hcomp ht O).mp hO _ hmem
        have hy_eq : w' y.1 = w y.1 := by
          change w' y.1 = (if hy' : y.1 ∈ Metric.ball c r then w y.1 else 0) at hw'e
          split_ifs at hw'e with hy'
          · exact hw'e
          · exact False.elim (hy' hy)
        obtain ⟨δ, hδ, hballδ⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y.1 hy
        let δ' := min δ r'
        have hδ' : 0 < δ' := lt_min hδ (berrySol_pos hsol')
        have hb₁ : Metric.ball y.1 δ' ⊆ Metric.ball c r :=
          (Metric.ball_subset_ball (min_le_left _ _)).trans hballδ
        have hb₂ : Metric.ball y.1 δ' ⊆ Metric.ball y.1 r' :=
          Metric.ball_subset_ball (min_le_right _ _)
        have hsol_loc := isBerrySol_mono M hsol hδ' hb₁
        have heq : Set.EqOn w w' (Metric.ball y.1 δ') := by
          simpa using eqOn_smul_of_hasBerryTransport M Metric.isOpen_ball
            (convex_ball _ _).isPreconnected (Metric.mem_ball_self hδ')
            (hA.continuousOn.mono (berrySol_ball_sub hsol_loc))
            (fun z hz ↦ berrySol_diff hsol_loc hz)
            (fun z hz ↦ berrySol_diff hsol' (hb₂ hz))
            (berrySol_bt hsol_loc)
            ((hasBerryTransport_iff M A w' _).mpr fun z hz ↦
              (hasBerryTransport_iff M A w' _).mp (berrySol_bt hsol') z (hb₂ hz))
            1 (by simp [hy_eq])
        refine Filter.mem_of_superset
          ((Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds
            (Metric.mem_ball_self hδ')) fun z hz ↦ ?_
        have hzc : z.1 ∈ Metric.ball c r := hb₁ hz
        have hzr' : z.1 ∈ Metric.ball y.1 r' := hb₂ hz
        have hpt : (⟨z, if hz' : z.1 ∈ Metric.ball c r then w z.1 else 0, by
              rw [dite_eq_left_iff.mpr fun hn ↦ False.elim (hn hzc)]
              exact berrySol_eig hsol hzc⟩ : BerryPoint M U) =
            ⟨⟨z.1, berrySol_ball_sub hsol' hzr'⟩, w' z.1, berrySol_eig hsol' hzr'⟩ := by
          refine BerryPoint.ext rfl ?_
          change (if hz' : z.1 ∈ Metric.ball c r then w z.1 else 0) = w' z.1
          rw [dite_eq_left_iff.mpr fun hn ↦ False.elim (hn hzc)]
          exact heq hz
        change (⟨z, if hz' : z.1 ∈ Metric.ball c r then w z.1 else 0, _⟩ : BerryPoint M U) ∈ O
        rw [hpt]; exact hw'O z.1 hzr' }

private theorem continuous_berryProj {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hA : ContDiffOn ℝ 1 A U)
    (hcomp : ∀ k ∈ U, curl2D A k = berryCurvatureXY M k)
    [t : TopologicalSpace (BerryPoint M U)] (ht : t = berryTopology M hU hA hcomp) :
    Continuous (BerryPoint.k : BerryPoint M U → U) := by
  refine continuous_def.mpr fun W hW ↦
    (isOpen_berryTopology_iff M hU hA hcomp ht _).mpr fun e he ↦ ?_
  obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hW
  obtain ⟨r₀, w, hsol₀, hwe⟩ := exists_local_berrySol M hU hA hcomp e
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hV_open e.k.1 he
  have hr : 0 < min r₀ r₁ := lt_min (berrySol_pos hsol₀) hr₁
  refine ⟨min r₀ r₁, w, isBerrySol_mono M hsol₀ hr (Metric.ball_subset_ball (min_le_left _ _)),
    hwe, fun y hy ↦ hball₁ (Metric.ball_subset_ball (min_le_right _ _) hy)⟩

private theorem exists_path_lifts_berry {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hA : ContDiffOn ℝ 1 A U)
    (hcomp : ∀ k ∈ U, curl2D A k = berryCurvatureXY M k)
    [t : TopologicalSpace (BerryPoint M U)] (ht : t = berryTopology M hU hA hcomp)
    (hcont : Continuous (BerryPoint.k : BerryPoint M U → U))
    (e₀ : BerryPoint M U) (γ : C(unitInterval, U)) (hγ0 : γ 0 = e₀.k) :
    ∃ Γ : C(unitInterval, BerryPoint M U), Γ 0 = e₀ ∧ BerryPoint.k ∘ Γ = γ := by
  classical
  choose r w hsol hw_norm using fun c : U ↦ exists_local_berryFrame M hU hA hcomp c.2
  obtain ⟨tpts, t_0, t_mono, ⟨n_max, h_max⟩, t_sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun c : U ↦ (Metric.isOpen_ball.preimage continuous_subtype_val).preimage γ.continuous)
      fun s _ ↦ Set.mem_iUnion.mpr ⟨γ s, Metric.mem_ball_self (berrySol_pos (hsol (γ s)))⟩
  suffices ∀ m, ∃ Γ : unitInterval → BerryPoint M U, ContinuousOn Γ (Set.Icc 0 (tpts m)) ∧
      Set.EqOn (BerryPoint.k ∘ Γ) γ (Set.Icc 0 (tpts m)) ∧ Γ 0 = e₀ by
    obtain ⟨Γ, hcontΓ, heqOn, hΓ0⟩ := this n_max
    rw [h_max _ le_rfl] at hcontΓ heqOn
    have huniv : Set.Icc (0 : unitInterval) 1 = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun s ↦ ⟨bot_le, le_top⟩
    rw [huniv] at hcontΓ heqOn
    exact ⟨⟨Γ, continuousOn_univ.mp hcontΓ⟩, hΓ0, funext fun s ↦ heqOn (Set.mem_univ s)⟩
  intro m
  induction m with
  | zero =>
    refine ⟨fun _ ↦ e₀, continuous_const.continuousOn, fun s hs ↦ ?_, rfl⟩
    rw [t_0, Set.Icc_self, Set.mem_singleton_iff] at hs; subst hs; exact hγ0.symm
  | succ m ih =>
    obtain ⟨Γ, hcontΓ, heqOn, hΓ0⟩ := ih
    obtain ⟨c, hc_sub⟩ := t_sub m
    have htn_mem : tpts m ∈ Set.Icc (tpts m) (tpts (m + 1)) := ⟨le_rfl, t_mono m.le_succ⟩
    have htn_ball : (γ (tpts m)).1 ∈ Metric.ball c.1 (r c) := hc_sub htn_mem
    have hΓtn_k : (Γ (tpts m)).k = γ (tpts m) := heqOn ⟨t_0 ▸ t_mono m.zero_le, le_rfl⟩
    have hw_ne : w c (γ (tpts m)).1 ≠ 0 := fun h0 ↦ by
      have h1 : star (w c (γ (tpts m)).1) ⬝ᵥ w c (γ (tpts m)).1 = 1 :=
        (eigenvector_and_norm_preserved_of_hasBerryTransport M Metric.isOpen_ball
          (convex_ball _ _).isPreconnected (Metric.mem_ball_self (berrySol_pos (hsol c)))
          (hA.continuousOn.mono (berrySol_ball_sub (hsol c)))
          (fun y hy ↦ berrySol_diff (hsol c) hy)
          (berrySol_bt (hsol c))
          (berrySol_eig (hsol c) (Metric.mem_ball_self (berrySol_pos (hsol c))))
          (γ (tpts m)).1 htn_ball).2.trans (hw_norm c)
      have : (1 : ℂ) = 0 := by simpa [h0] using h1.symm
      norm_num at this
    have hΓtn_eig : M.H (γ (tpts m)).1 *ᵥ (Γ (tpts m)).v =
        (M.E (γ (tpts m)).1 : ℂ) • (Γ (tpts m)).v := by
      simpa [hΓtn_k] using (Γ (tpts m)).eig
    obtain ⟨a, ha⟩ := (M.E_simple (γ (tpts m)).1).2 (w c (γ (tpts m)).1) (Γ (tpts m)).v
      (berrySol_eig (hsol c) htn_ball) hΓtn_eig hw_ne
    let ch := berryChart M hU hA hcomp ht hcont (isBerrySol_smul M (hsol c) a)
    refine ⟨fun s ↦ if s ≤ tpts m then Γ s else ch.symm (γ s),
      .if (fun s hs ↦ ?_) (hcontΓ.mono fun _ h ↦ ?_) ?_, fun s hs ↦ ?_, ?_⟩
    · cases frontier_Iic_subset _ hs.2
      have hsrc : Γ (tpts m) ∈ ch.source := ⟨by rwa [hΓtn_k], by rw [hΓtn_k]; exact ha⟩
      calc Γ (tpts m) = ch.symm (ch (Γ (tpts m))) := (ch.left_inv hsrc).symm
        _ = ch.symm (γ (tpts m)) := congrArg ch.symm hΓtn_k
    · rw [closure_le_eq continuous_id' continuous_const] at h; exact ⟨h.1.1, h.2⟩
    · refine ch.continuousOn_invFun.comp γ.continuous.continuousOn fun s hs ↦ ?_
      exact hc_sub ⟨closure_lt_subset_le continuous_const continuous_subtype_val
        (by simpa [not_le] using hs.2), hs.1.2⟩
    · dsimp only [Function.comp_apply]
      split_ifs with h
      · exact heqOn ⟨hs.1, h⟩
      · exact ch.right_inv (hc_sub ⟨le_of_not_ge h, hs.2⟩)
    · dsimp only; rwa [ite_eq_left (t_0 ▸ t_mono m.zero_le)]

private theorem hasBerryTransport_exists_uniqueAux {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) {k₀ : EuclideanSpace ℝ (Fin 2)} (hk₀ : k₀ ∈ U)
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hA : ContDiffOn ℝ 1 A U)
    (hcomp : ∀ k ∈ U, curl2D A k = berryCurvatureXY M k)
    {u₀ : n → ℂ} (hu₀ : M.H k₀ *ᵥ u₀ = (M.E k₀ : ℂ) • u₀)
    [t : TopologicalSpace (BerryPoint M U)] (ht : t = berryTopology M hU hA hcomp)
    [PathConnectedSpace U] [LocallyPathConnectedSpace U] [SimplyConnectedSpace U] :
    ∃ u : EuclideanSpace ℝ (Fin 2) → n → ℂ,
      ContDiffOn ℝ 2 u U ∧ u k₀ = u₀ ∧ HasBerryTransport M A u U := by
  classical
  have hcont : Continuous (BerryPoint.k : BerryPoint M U → U) :=
    continuous_berryProj M hU hA hcomp ht
  have hloc : IsLocalHomeomorph (BerryPoint.k : BerryPoint M U → U) :=
    IsLocalHomeomorph.mk _ fun e ↦ by
      obtain ⟨r, w, hsol, hwe⟩ := exists_local_berrySol M hU hA hcomp e
      exact ⟨berryChart M hU hA hcomp ht hcont hsol,
        ⟨Metric.mem_ball_self (berrySol_pos hsol), hwe.symm⟩, fun _ _ ↦ rfl⟩
  have hsep : IsSeparatedMap (BerryPoint.k : BerryPoint M U → U) := by
    intro e₁ e₂ hpk hne
    obtain ⟨r₁, w₁, hsol₁, hw₁e⟩ := exists_local_berrySol M hU hA hcomp e₁
    obtain ⟨r₂, w₂, hsol₂, hw₂e⟩ := exists_local_berrySol M hU hA hcomp e₂
    have hr : 0 < min r₁ r₂ := lt_min (berrySol_pos hsol₁) (berrySol_pos hsol₂)
    have hsub₁ : Metric.ball e₁.k.1 (min r₁ r₂) ⊆ Metric.ball e₁.k.1 r₁ :=
      Metric.ball_subset_ball (min_le_left _ _)
    have hsub₂ : Metric.ball e₁.k.1 (min r₁ r₂) ⊆ Metric.ball e₂.k.1 r₂ :=
      hpk ▸ Metric.ball_subset_ball (min_le_right _ _)
    let ch₁ := berryChart M hU hA hcomp ht hcont (isBerrySol_mono M hsol₁ hr hsub₁)
    let ch₂ := berryChart M hU hA hcomp ht hcont (isBerrySol_mono M hsol₂ hr hsub₂)
    refine ⟨ch₁.source, ch₂.source, ch₁.open_source, ch₂.open_source,
      ⟨Metric.mem_ball_self hr, hw₁e.symm⟩,
      ⟨by rw [← hpk]; exact Metric.mem_ball_self hr, hw₂e.symm⟩,
      Set.disjoint_left.mpr fun e he₁ he₂ ↦ ?_⟩
    have heq : Set.EqOn w₁ w₂ (Metric.ball e₁.k.1 (min r₁ r₂)) := by
      simpa using eqOn_smul_of_hasBerryTransport M Metric.isOpen_ball
        (convex_ball _ _).isPreconnected he₁.1
        (hA.continuousOn.mono (hsub₁.trans (berrySol_ball_sub hsol₁)))
        (fun y hy ↦ berrySol_diff hsol₁ (hsub₁ hy))
        (fun y hy ↦ berrySol_diff hsol₂ (hsub₂ hy))
        ((hasBerryTransport_iff M A w₁ _).mpr fun y hy ↦
          (hasBerryTransport_iff M A w₁ _).mp (berrySol_bt hsol₁) y (hsub₁ hy))
        ((hasBerryTransport_iff M A w₂ _).mpr fun y hy ↦
          (hasBerryTransport_iff M A w₂ _).mp (berrySol_bt hsol₂) y (hsub₂ hy))
        1 (by simp [← he₁.2, he₂.2])
    exact hne (BerryPoint.ext hpk (by rw [← hw₁e, heq (Metric.mem_ball_self hr), hpk, hw₂e]))
  let a₀ : U := ⟨k₀, hk₀⟩
  let e₀ : BerryPoint M U := ⟨a₀, u₀, hu₀⟩
  have ex := fun γ hγ ↦ exists_path_lifts_berry M hU hA hcomp ht hcont e₀ γ hγ
  obtain ⟨F, ⟨hFa₀, hFp⟩, -⟩ :=
    hloc.existsUnique_continuousMap_lifts (ContinuousMap.id U) a₀ e₀ rfl ex
      fun γ γ' Γ Γ' hγ0 hγ'0 hΓ0 hΓ'0 hΓl hΓ'l hend ↦ by
        obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic
          (⟨γ, hγ0, rfl⟩ : Path a₀ (γ 1)) ⟨γ', hγ'0, hend.symm⟩
        choose Γ_t hΓ_t0 hΓ_tl using fun s : unitInterval ↦
          ex (H.eval s).toContinuousMap (H.eval s).source
        have hmono := hloc.monodromy_theorem hsep H Γ_t
          (fun s τ ↦ congr_fun (hΓ_tl s) τ)
          (fun s ↦ (hΓ_t0 s).trans (hΓ_t0 0).symm) 1
        have h0 : Γ = Γ_t 0 := DFunLike.coe_injective (hsep.eq_of_comp_eq hloc.isLocallyInjective
          Γ.continuous (Γ_t 0).continuous
          (funext fun t ↦ (congr_fun hΓl t).trans <| by
            have hl := congr_fun (hΓ_tl 0) t
            have hz : (H.eval 0) t = γ t := H.apply_zero t
            simpa [hz] using hl.symm)
          0 (hΓ0.trans (hΓ_t0 0).symm))
        have h1 : Γ' = Γ_t 1 := DFunLike.coe_injective (hsep.eq_of_comp_eq hloc.isLocallyInjective
          Γ'.continuous (Γ_t 1).continuous
          (funext fun t ↦ (congr_fun hΓ'l t).trans <| by
            have hl := congr_fun (hΓ_tl 1) t
            have ho : (H.eval 1) t = γ' t := H.apply_one t
            simpa [ho] using hl.symm)
          0 (hΓ'0.trans (hΓ_t0 1).symm))
        rw [h0, h1, hmono]
  let u : EuclideanSpace ℝ (Fin 2) → n → ℂ := fun k ↦ if hk : k ∈ U then (F ⟨k, hk⟩).v else 0
  have hu_loc : ∀ k ∈ U, ∃ r w, 0 < r ∧ Metric.ball k r ⊆ U ∧
      ContDiffOn ℝ 2 w (Metric.ball k r) ∧ HasBerryTransport M A w (Metric.ball k r) ∧
      u =ᶠ[𝓝 k] w := by
    intro k hk
    obtain ⟨r, w, hsol, hwe⟩ := exists_local_berrySol M hU hA hcomp (F ⟨k, hk⟩)
    have hFk : (F ⟨k, hk⟩).k = ⟨k, hk⟩ := congr_fun hFp ⟨k, hk⟩
    have hFk_val : (F ⟨k, hk⟩).k.1 = k := congrArg Subtype.val hFk
    let ch := berryChart M hU hA hcomp ht hcont hsol
    have hmem : F ⟨k, hk⟩ ∈ ch.source :=
      ⟨by rw [hFk]; exact Metric.mem_ball_self (berrySol_pos hsol), hwe.symm⟩
    have hnhds : F ⁻¹' ch.source ∈ 𝓝 (⟨k, hk⟩ : U) :=
      (ch.open_source.preimage F.continuous).mem_nhds hmem
    rw [nhds_subtype, Filter.mem_comap] at hnhds
    obtain ⟨S, hS_nhds, hSF⟩ := hnhds
    refine ⟨r, w, berrySol_pos hsol, hFk_val ▸ berrySol_ball_sub hsol,
      hFk_val ▸ berrySol_cd hsol, hFk_val ▸ berrySol_bt hsol, ?_⟩
    filter_upwards [hS_nhds, hU.mem_nhds hk] with y hyS hyU
    have hyF : F ⟨y, hyU⟩ ∈ ch.source := hSF hyS
    have hFy_k : (F ⟨y, hyU⟩).k = ⟨y, hyU⟩ := congr_fun hFp ⟨y, hyU⟩
    have hyv : (F ⟨y, hyU⟩).v = w y := by simpa [hFy_k] using hyF.2
    dsimp only [u]
    split_ifs
    exact hyv
  have hu_cd : ContDiffOn ℝ 2 u U := fun k hk ↦ by
    obtain ⟨r, w, hr, _, hw_cd, _, hu_eq⟩ := hu_loc k hk
    have hw_at : ContDiffAt ℝ 2 w k :=
      hw_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    exact (hw_at.congr_of_eventuallyEq hu_eq).contDiffWithinAt
  have hu_k₀ : u k₀ = u₀ := by
    dsimp only [u]
    split_ifs
    exact congrArg BerryPoint.v hFa₀
  have hu_bt : HasBerryTransport M A u U := by
    rw [hasBerryTransport_iff]
    intro k hk
    obtain ⟨r, w, hr, _, _, hw_bt, hu_eq⟩ := hu_loc k hk
    obtain ⟨hw_diff, hx, hy⟩ := (hasBerryTransport_iff M A w _).mp hw_bt k (Metric.mem_ball_self hr)
    have hu_k : u k = w k := hu_eq.eq_of_nhds
    have hfd : fderiv ℝ u k = fderiv ℝ w k := hu_eq.fderiv_eq
    exact ⟨hw_diff.congr_of_eventuallyEq hu_eq,
      by rw [kDerivX_def, hfd, ← kDerivX_def, hx, hu_k],
      by rw [kDerivY_def, hfd, ← kDerivY_def, hy, hu_k]⟩
  exact ⟨u, hu_cd, hu_k₀, hu_bt⟩

/-- Local-to-global integrability theorem (`thm:intecond`, `eq:comp2`): on a simply connected
open set `U ⊆ ℝ²`, if `A` is `C^1` and `curl2D A = berryCurvatureXY M` on `U`, then the Berry
parallel-transport Pfaffian system `HasBerryTransport M A u U` admits a unique `C^2` solution
satisfying `u k₀ = u₀` for any eigenvector `u₀` at `k₀ ∈ U`. -/
theorem hasBerryTransport_exists_unique {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hU_sc : IsSimplyConnected U) {k₀ : EuclideanSpace ℝ (Fin 2)} (hk₀ : k₀ ∈ U)
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hA : ContDiffOn ℝ 1 A U)
    (hcomp : ∀ k ∈ U, curl2D A k = berryCurvatureXY M k)
    {u₀ : n → ℂ} (hu₀ : M.H k₀ *ᵥ u₀ = (M.E k₀ : ℂ) • u₀) :
    ∃ u : EuclideanSpace ℝ (Fin 2) → n → ℂ,
      ContDiffOn ℝ 2 u U ∧ u k₀ = u₀ ∧ HasBerryTransport M A u U ∧
      (∀ k ∈ U, M.H k *ᵥ u k = (M.E k : ℂ) • u k ∧ star (u k) ⬝ᵥ u k = star u₀ ⬝ᵥ u₀) ∧
      ∀ w : EuclideanSpace ℝ (Fin 2) → n → ℂ,
        (∀ k ∈ U, DifferentiableAt ℝ w k) → HasBerryTransport M A w U → w k₀ = u₀ →
        Set.EqOn w u U := by
  obtain ⟨u, hu_cd, hu_k₀, hu_bt⟩ :=
    @hasBerryTransport_exists_uniqueAux L n _ M U hU k₀ hk₀ A hA hcomp u₀ hu₀
      (berryTopology M hU hA hcomp) rfl
      (isPathConnected_iff_pathConnectedSpace.mp hU_sc.isPathConnected)
      hU.locallyPathConnectedSpace hU_sc.simplyConnectedSpace
  have hu_diff : ∀ k ∈ U, DifferentiableAt ℝ u k := fun k hk ↦
    (hu_cd.contDiffAt (hU.mem_nhds hk)).differentiableAt (by norm_num)
  refine ⟨u, hu_cd, hu_k₀, hu_bt, ?_, fun w hw_diff hw_bt hw_k₀ ↦ ?_⟩
  · have hpres := eigenvector_and_norm_preserved_of_hasBerryTransport M hU
      hU_sc.isPathConnected.isConnected.isPreconnected hk₀ hA.continuousOn hu_diff hu_bt
      (by rwa [hu_k₀])
    exact fun k hk ↦ ⟨(hpres k hk).1, (hpres k hk).2.trans (by rw [hu_k₀])⟩
  · simpa using eqOn_smul_of_hasBerryTransport M hU
      hU_sc.isPathConnected.isConnected.isPreconnected hk₀
      hA.continuousOn hw_diff hu_diff hw_bt hu_bt 1 (by simp [hu_k₀, hw_k₀])

/-- Real-analytic regularity corollary of `hasBerryTransport_exists_unique`: when `A` is
real-analytic on `U` and `curl2D A = berryCurvatureXY M`, the global solution of
`HasBerryTransport M A u U` is also real-analytic on `U`. -/
theorem hasBerryTransport_exists_unique_analytic {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hU_sc : IsSimplyConnected U) {k₀ : EuclideanSpace ℝ (Fin 2)} (hk₀ : k₀ ∈ U)
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hA : AnalyticOnNhd ℝ A U)
    (hcomp : ∀ k ∈ U, curl2D A k = berryCurvatureXY M k)
    {u₀ : n → ℂ} (hu₀ : M.H k₀ *ᵥ u₀ = (M.E k₀ : ℂ) • u₀) :
    ∃ u : EuclideanSpace ℝ (Fin 2) → n → ℂ,
      AnalyticOnNhd ℝ u U ∧ u k₀ = u₀ ∧ HasBerryTransport M A u U ∧
      (∀ k ∈ U, M.H k *ᵥ u k = (M.E k : ℂ) • u k ∧ star (u k) ⬝ᵥ u k = star u₀ ⬝ᵥ u₀) ∧
      ∀ w : EuclideanSpace ℝ (Fin 2) → n → ℂ,
        (∀ k ∈ U, DifferentiableAt ℝ w k) → HasBerryTransport M A w U → w k₀ = u₀ →
        Set.EqOn w u U := by
  obtain ⟨u, hu_cd, hu_k₀, hu_bt, hu_pres, hu_uniq⟩ :=
    hasBerryTransport_exists_unique M hU hU_sc hk₀ (hA.contDiffOn hU.uniqueDiffOn) hcomp hu₀
  have hu_ana : AnalyticOnNhd ℝ u U := fun k hk ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU k hk
    obtain ⟨w, hw_ana, hw_frame, hw_bt⟩ :=
      exists_local_hasBerryTransport_ball_analytic M hA hcomp hr hball
    have hr2 : 0 < r / 2 := half_pos hr
    have hk_ball : k ∈ Metric.ball k (r / 2) := Metric.mem_ball_self hr2
    have hball_sub : Metric.ball k (r / 2) ⊆ U :=
      (Metric.ball_subset_ball (half_le_self hr.le)).trans hball
    have hwf := (isBlochFrame_iff M w (Metric.ball k (r / 2))).mp hw_frame k hk_ball
    have hw_ne : w k ≠ 0 := fun h0 ↦ by
      have : (1 : ℂ) = 0 := by simpa [h0] using hwf.2.symm
      norm_num at this
    obtain ⟨a, ha⟩ := (M.E_simple k).2 (w k) (u k) hwf.1 (hu_pres k hk).1 hw_ne
    have heq : Set.EqOn u (fun y ↦ a • w y) (Metric.ball k (r / 2)) :=
      eqOn_smul_of_hasBerryTransport M Metric.isOpen_ball (convex_ball _ _).isPreconnected
        hk_ball (hA.continuousOn.mono hball_sub)
        (fun y hy ↦ (hu_cd.contDiffAt (hU.mem_nhds (hball_sub hy))).differentiableAt (by norm_num))
        (fun y hy ↦ (hw_ana y hy).differentiableAt)
        ((hasBerryTransport_iff M A u _).mpr fun y hy ↦
          (hasBerryTransport_iff M A u U).mp hu_bt y (hball_sub hy))
        hw_bt a ha
    have hev : u =ᶠ[𝓝 k] fun y ↦ a • w y :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hk_ball) heq
    exact ((analyticAt_const (v := a)).smul (hw_ana k hk_ball)).congr hev.symm
  exact ⟨u, hu_ana, hu_k₀, hu_bt, hu_pres, hu_uniq⟩

/-- Necessity of the curvature compatibility condition (`eq:comp2`): if a `C^2` Bloch frame `u`
solves `HasBerryTransport M A u U` on an open set `U`, then `curl2D A = berryCurvatureXY M` on `U`.
-/
theorem curl2D_eq_berryCurvatureXY_of_hasBerryTransport {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_cd : ContDiffOn ℝ 2 u U)
    (hu_frame : IsBlochFrame M u U) (hbt : HasBerryTransport M A u U)
    {k : EuclideanSpace ℝ (Fin 2)} (hk : k ∈ U) :
    curl2D A k = berryCurvatureXY M k := by
  have hu_frame' := (isBlochFrame_iff M u U).mp hu_frame
  have hEq : A =ᶠ[𝓝 k] berryConnection u := by
    filter_upwards [hU.mem_nhds hk] with y hy
    exact (berryConnection_eq_of_hasBerryTransport M hbt hy (hu_frame' y hy).1
      (hu_frame' y hy).2).symm
  have h1 : kDerivX (fun x ↦ A x 1) k = kDerivX (fun x ↦ berryConnection u x 1) k := by
    rw [kDerivX_def, kDerivX_def]
    exact congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ T (EuclideanSpace.single 0 1))
      (hEq.fun_comp (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)).fderiv_eq
  have h0 : kDerivY (fun x ↦ A x 0) k = kDerivY (fun x ↦ berryConnection u x 0) k := by
    rw [kDerivY_def, kDerivY_def]
    exact congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ T (EuclideanSpace.single 1 1))
      (hEq.fun_comp (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)).fderiv_eq
  rw [curl2D_def, h1, h0, ← curl2D_def]
  exact berryCurvatureXY_eq_curl2D_berryConnection M hU hu_cd hu_frame hk

end Integrability

end Papers.arxiv_2502_08641
