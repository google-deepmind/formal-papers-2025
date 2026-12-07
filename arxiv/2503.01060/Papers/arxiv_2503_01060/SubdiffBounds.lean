module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen El Bourkhissi, Ion Necoara,
   "Convergence rates for an inexact linearized ADMM for nonsmooth nonconvex optimization with
   nonlinear equality constraints", arXiv:2503.01060v1, https://arxiv.org/abs/2503.01060v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2503_01060.AsymptoticConvergence
public import Papers.arxiv_2503_01060.SmoothMajorization

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Subdifferential Decomposition and Bounds on `∂L_ρ` for iL-ADMM (`arXiv:2503.01060v1`)

Exact block-product decomposition of the limiting subdifferential `∂L_ρ`, stepwise norm bounds
`‖v_{k+1}‖ ≤ c ‖z_{k+1} - z_k‖` for `v_{k+1} ∈ ∂L_ρ(z_{k+1})`, and Lipschitz continuity of
`∇_x ψ_ρ` on compact primal-dual sets under `SatisfiesSmoothAssump`.

## Main declarations

- `Papers.arxiv_2503_01060.ConstrainedOptProblem.mem_innerLimitingSubdiff_augLag_iff`:
  exact block-product decomposition of `∂L_ρ(x, y, λ)`.
- `Papers.arxiv_2503_01060.ConstrainedOptProblem.exists_gradXPsiRho_lip_on_compact`:
  Lipschitz bound for `∇_x ψ_ρ` on compact primal sets `Sx`, `Sy` and dual balls.
- `Papers.arxiv_2503_01060.ConstrainedOptProblem.subdiff_augLag_bound`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.subdiff_augLag_bound_components`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.subdiff_augLag_bound_of_compact`:
  stepwise norm bound `‖v_{k+1}‖ ≤ c ‖z_{k+1} - z_k‖` on `∂L_ρ(z_{k+1})`.

## Source correspondence

Formalizes Section 4.1 (`bounded_gradient`) and local Lipschitz estimates of `∇_x ψ_ρ` of
`arXiv:2503.01060v1` (`revision1.tex`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2503_01060

open Filter Set
open scoped Topology RealInnerProductSpace

public section

/-! ### Private Product-Space and Quadratic Derivative Helpers -/

private noncomputable def pdProdEquiv {n p m : ℕ} : PrimalDualSpace n p m ≃L[ℝ]
    (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m))) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
    (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)))).trans
    ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).prodCongr
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin p))
        (EuclideanSpace ℝ (Fin m))))

private noncomputable def pdXCLM {n p m : ℕ} :
    PrimalDualSpace n p m →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.fst ℝ _ _).comp pdProdEquiv.toContinuousLinearMap

private noncomputable def pdYCLM {n p m : ℕ} :
    PrimalDualSpace n p m →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) _).comp
      pdProdEquiv.toContinuousLinearMap)

private noncomputable def pdLamCLM {n p m : ℕ} :
    PrimalDualSpace n p m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) _).comp
      pdProdEquiv.toContinuousLinearMap)

private lemma hasFDerivAt_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (y₀ y : E) :
    HasFDerivAt (fun y' : E ↦ c / 2 * ‖y' - y₀‖ ^ 2) (innerSL ℝ (c • (y - y₀))) y := by
  have h1 : HasFDerivAt (fun y' : E ↦ ‖y' - y₀‖ ^ 2) ((2 : ℕ) • innerSL ℝ (y - y₀)) y := by
    simpa [Function.comp_def] using (hasStrictFDerivAt_norm_sq (y - y₀)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const y₀)
  convert h1.const_mul (c / 2) using 1; ext v; simp [Nat.cast_ofNat]; ring

namespace ConstrainedOptProblem

variable {n p m : ℕ} (P : ConstrainedOptProblem n p m)

/-! ### Subdifferential Decomposition and Bounds on `∂L_ρ` -/

private lemma contDiffAt_augLag_smooth (ρ : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin p)} (lam : EuclideanSpace ℝ (Fin m))
    (hf : ContDiffAt ℝ 1 P.f x) (hh : ContDiffAt ℝ 1 P.h y) (hF : ContDiffAt ℝ 1 P.F x) :
    ContDiffAt ℝ 1 (fun z : PrimalDualSpace n p m ↦
        P.h (pdY z) + P.psiRho ρ (pdX z) (pdY z) (pdLam z)) (pdMk x y lam) ∧
      fderiv ℝ (fun z : PrimalDualSpace n p m ↦
          P.h (pdY z) + P.psiRho ρ (pdX z) (pdY z) (pdLam z)) (pdMk x y lam) =
        innerSL ℝ (pdMk (P.gradXPsiRho ρ x y lam)
          (gradient P.h y + P.gradYPsiRho ρ x y lam) (P.residual x y)) := by
  let z₀ := pdMk x y lam
  have hx_c : ContDiffAt ℝ 1 (pdX (n := n) (p := p) (m := m)) z₀ := pdXCLM.contDiff.contDiffAt
  have hy_c : ContDiffAt ℝ 1 (pdY (n := n) (p := p) (m := m)) z₀ := pdYCLM.contDiff.contDiffAt
  have hl_c : ContDiffAt ℝ 1 (pdLam (n := n) (p := p) (m := m)) z₀ :=
    pdLamCLM.contDiff.contDiffAt
  have hr_comp :
      ContDiffAt ℝ 1 (fun z : PrimalDualSpace n p m ↦ P.residual (pdX z) (pdY z)) z₀ := by
    simp_rw [residual_def]
    exact (hF.comp z₀ hx_c).add ((matrixCLM P.G).contDiff.contDiffAt.comp z₀ hy_c)
  have hpsi_c1 : ContDiffAt ℝ 1
      (fun z : PrimalDualSpace n p m ↦ P.psiRho ρ (pdX z) (pdY z) (pdLam z)) z₀ := by
    simp_rw [psiRho_def]
    exact ((hf.comp z₀ hx_c).add (hl_c.inner ℝ hr_comp)).add
      ((contDiffAt_const (c := ρ / 2)).mul (hr_comp.norm_sq ℝ))
  have hh_fd : HasFDerivAt (fun z : PrimalDualSpace n p m ↦ P.h (pdY z))
      (innerSL ℝ (pdMk (0 : EuclideanSpace ℝ (Fin n)) (gradient P.h y)
        (0 : EuclideanSpace ℝ (Fin m)))) z₀ := by
    have hh_d := (hh.differentiableAt one_ne_zero).hasGradientAt.hasFDerivAt
    rw [show InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) (gradient P.h y) =
      innerSL ℝ (gradient P.h y) from rfl] at hh_d
    refine (hh_d.comp z₀ (pdYCLM (n := n) (p := p) (m := m)).hasFDerivAt).congr_fderiv ?_
    ext dz; rw [← pdMk_eta dz]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_pdMk, inner_zero_left,
      zero_add, add_zero]; rfl
  have hpsi_fd := P.hasFDerivAt_psiRho ρ (x := x) (y := y) (lam := lam)
    (hf.differentiableAt one_ne_zero) (hF.differentiableAt one_ne_zero)
  refine ⟨(hh.comp z₀ hy_c).add hpsi_c1, ?_⟩
  rw [(hh_fd.fun_add hpsi_fd).fderiv]; ext dz; rw [← pdMk_eta dz]
  simp only [add_apply, innerSL_apply_apply, inner_pdMk, inner_zero_left, zero_add, add_zero,
    inner_add_left]; ring

private lemma frechetSubdiff_split_pd {u d : PrimalDualSpace n p m}
    (hd : d ∈ VariationalAnalysis.innerFrechetSubdiff (fun z : PrimalDualSpace n p m ↦
      P.g (pdX z) + VariationalAnalysis.charIndicator P.Y (pdY z)) u) :
    pdY u ∈ P.Y ∧ pdX d ∈ VariationalAnalysis.innerFrechetSubdiff P.g (pdX u) ∧
      pdY d ∈ VariationalAnalysis.innerFrechetNormalCone P.Y (pdY u) ∧ pdLam d = 0 := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos] at hd
  rcases hd with ⟨hbot, htop, hball⟩
  have hy : pdY u ∈ P.Y := by_contra fun hny ↦ by
    have hst : P.g (pdX u) + VariationalAnalysis.charIndicator P.Y (pdY u) = ⊤ ∨
        P.g (pdX u) + VariationalAnalysis.charIndicator P.Y (pdY u) = ⊥ := by
      rw [VariationalAnalysis.charIndicator_of_notMem hny]; cases P.g (pdX u) <;> simp
    rcases hst with h | h <;> [exact htop h; exact hbot h]
  have hgbot : P.g (pdX u) ≠ ⊥ := fun h ↦ hbot (by simp [h])
  have hgtop : P.g (pdX u) ≠ ⊤ :=
    fun h ↦ htop (by simp [h, VariationalAnalysis.charIndicator_of_mem hy])
  have hgx : P.g (pdX u) = ((P.g (pdX u)).toReal : EReal) := (EReal.coe_toReal hgtop hgbot).symm
  refine ⟨hy, ?_, ?_, ?_⟩
  · rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
    refine ⟨hgbot, hgtop, fun ε hε ↦ ?_⟩; obtain ⟨δ, hδ, hδ_ball⟩ := hball ε hε
    refine ⟨δ, hδ, fun x' hx' ↦ ?_⟩
    let z' := pdMk x' (pdY u) (pdLam u)
    have hsub : z' - u = pdMk (x' - pdX u) 0 0 :=
      pd_ext (by simp [z']) (by simp [z']) (by simp [z'])
    have hnorm : ‖z' - u‖ = ‖x' - pdX u‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [hsub, norm_pdMk_sq]; simp)
    have hinn : ⟪d, z' - u⟫ = ⟪pdX d, x' - pdX u⟫ := by
      rw [hsub]; nth_rw 1 [← pdMk_eta d]; rw [inner_pdMk]; simp
    simpa only [z', pdX_pdMk, pdY_pdMk, hnorm, hinn, VariationalAnalysis.charIndicator_of_mem hy,
      add_zero] using hδ_ball z' (hnorm.symm ▸ hx')
  · rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
    refine ⟨hy, fun ε hε ↦ ?_⟩; obtain ⟨δ, hδ, hδ_ball⟩ := hball ε hε
    refine ⟨δ, hδ, fun y' hy' hnormy ↦ ?_⟩
    let z' := pdMk (pdX u) y' (pdLam u)
    have hsub : z' - u = pdMk 0 (y' - pdY u) 0 :=
      pd_ext (by simp [z']) (by simp [z']) (by simp [z'])
    have hnorm : ‖z' - u‖ = ‖y' - pdY u‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [hsub, norm_pdMk_sq]; simp)
    have hineq := hδ_ball z' (hnorm.symm ▸ hnormy)
    have hinn : ⟪d, z' - u⟫ = ⟪pdY d, y' - pdY u⟫ := by
      rw [hsub]; nth_rw 1 [← pdMk_eta d]; rw [inner_pdMk]; simp
    simp only [z', pdX_pdMk, pdY_pdMk, hnorm, hinn, VariationalAnalysis.charIndicator_of_mem hy,
      VariationalAnalysis.charIndicator_of_mem hy', add_zero] at hineq
    conv_rhs at hineq => rw [hgx]
    rw [EReal.coe_le_coe_iff] at hineq; linarith
  · by_contra hne
    have hpos : 0 < ‖pdLam d‖ := norm_pos_iff.2 hne
    obtain ⟨δ, hδ, hδ_ball⟩ := hball (‖pdLam d‖ / 2) (half_pos hpos)
    let t := δ / (2 * ‖pdLam d‖); have ht_pos : 0 < t := by positivity
    let z' := pdMk (pdX u) (pdY u) (pdLam u + t • pdLam d)
    have hsub : z' - u = pdMk 0 0 (t • pdLam d) :=
      pd_ext (by simp [z']) (by simp [z']) (by simp [z'])
    have hnorm : ‖z' - u‖ = δ / 2 := by
      have h1 : ‖z' - u‖ = ‖t • pdLam d‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [hsub, norm_pdMk_sq]; simp)
      rw [h1, norm_smul, Real.norm_of_nonneg ht_pos.le]; simp only [t]; field_simp [hpos.ne']
    have hineq := hδ_ball z' (by linarith)
    have hinn : ⟪d, z' - u⟫ = (δ / 2) * ‖pdLam d‖ := by
      rw [hsub]; nth_rw 1 [← pdMk_eta d]
      rw [inner_pdMk, inner_zero_right, inner_zero_right, zero_add, zero_add,
        inner_smul_right, real_inner_self_eq_norm_sq]; simp only [t]; field_simp [hpos.ne']
    simp only [z', pdX_pdMk, pdY_pdMk, hnorm, hinn, VariationalAnalysis.charIndicator_of_mem hy,
      add_zero] at hineq
    conv_rhs at hineq => rw [hgx]
    rw [EReal.coe_le_coe_iff] at hineq; nlinarith [half_pos hδ]

/-- Exact product characterization of the limiting subdifferential of the augmented Lagrangian
`P.augLag ρ` at `(x, y, lam) ∈ dom g × Y × ℝ^m` when `f, F` are `C¹` at `x` and `h` is `C¹`
at `y`. -/
theorem mem_innerLimitingSubdiff_augLag_iff (ρ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin p)}
    {lam : EuclideanSpace ℝ (Fin m)} {vx : EuclideanSpace ℝ (Fin n)}
    {vy : EuclideanSpace ℝ (Fin p)} {vlam : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Convex.effectiveDomain P.g) (hy : y ∈ P.Y)
    (hf : ContDiffAt ℝ 1 P.f x) (hh : ContDiffAt ℝ 1 P.h y) (hF : ContDiffAt ℝ 1 P.F x) :
    pdMk vx vy vlam ∈ VariationalAnalysis.innerLimitingSubdiff (P.augLag ρ) (pdMk x y lam) ↔
      vx - P.gradXPsiRho ρ x y lam ∈ VariationalAnalysis.innerLimitingSubdiff P.g x ∧
      vy - (gradient P.h y + P.gradYPsiRho ρ x y lam) ∈
        VariationalAnalysis.innerLimitingNormalCone P.Y y ∧
      vlam = P.residual x y := by
  obtain ⟨hsmooth_c1, hsmooth_fd⟩ := P.contDiffAt_augLag_smooth ρ lam hf hh hF
  have haug_eq : P.augLag ρ = fun z : PrimalDualSpace n p m ↦
      (P.g (pdX z) + VariationalAnalysis.charIndicator P.Y (pdY z)) +
        ((P.h (pdY z) + P.psiRho ρ (pdX z) (pdY z) (pdLam z) : ℝ) : EReal) := by
    ext z; simp_rw [augLag_def]
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, haug_eq,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hsmooth_c1, hsmooth_fd,
    ← map_sub, pdMk_sub_pdMk]
  set gx := vx - P.gradXPsiRho ρ x y lam
  set gy := vy - (gradient P.h y + P.gradYPsiRho ρ x y lam); set gl := vlam - P.residual x y
  constructor
  · intro hmem
    change pdMk gx gy gl ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun z ↦ P.g (pdX z) + VariationalAnalysis.charIndicator P.Y (pdY z)) (pdMk x y lam) at hmem
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq] at hmem
    rcases hmem with ⟨_, _, u, d, hmem_d, hu, hval, hd⟩
    have hsplit : ∀ k, pdY (u k) ∈ P.Y ∧
        pdX (d k) ∈ VariationalAnalysis.innerFrechetSubdiff P.g (pdX (u k)) ∧
        pdY (d k) ∈ VariationalAnalysis.innerFrechetNormalCone P.Y (pdY (u k)) ∧
        pdLam (d k) = 0 := fun k ↦ P.frechetSubdiff_split_pd (hmem_d k)
    have hval_g : Tendsto (fun k ↦ (P.g (pdX (u k))).toReal) atTop (𝓝 (P.g x).toReal) := by
      simpa only [pdX_pdMk, pdY_pdMk, VariationalAnalysis.charIndicator_of_mem hy, add_zero] using
        hval.congr fun k ↦ by simp [VariationalAnalysis.charIndicator_of_mem (hsplit k).1]
    refine ⟨(VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq).2
        ⟨(Convex.mem_effectiveDomain_iff.1 hx).1, (Convex.mem_effectiveDomain_iff.1 hx).2,
          fun k ↦ pdX (u k), fun k ↦ pdX (d k), fun k ↦ (hsplit k).2.1,
          (pdXCLM.continuous.tendsto _).comp hu, hval_g, (pdXCLM.continuous.tendsto _).comp hd⟩,
      (VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq).2
        ⟨fun k ↦ pdY (u k), fun k ↦ pdY (d k), fun k ↦ (hsplit k).1,
          (pdYCLM.continuous.tendsto _).comp hu, (pdYCLM.continuous.tendsto _).comp hd,
          fun k ↦ (hsplit k).2.2.1⟩,
      sub_eq_zero.1 (tendsto_nhds_unique ((pdLamCLM.continuous.tendsto _).comp hd)
        (tendsto_const_nhds.congr fun k ↦ ((hsplit k).2.2.2).symm))⟩
  · rintro ⟨hgx_mem, hgy_mem, hres_eq⟩
    rw [show gl = 0 from sub_eq_zero.2 hres_eq]
    have hgx' := (VariationalAnalysis.mem_innerLimitingSubdiff_iff).1 hgx_mem
    have hgy' := (VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone
      hy).2 ((VariationalAnalysis.mem_innerLimitingNormalCone_iff).1 hgy_mem)
    have h0' : (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
        (fun _ : EuclideanSpace ℝ (Fin m) ↦ ((0 : ℝ) : EReal)) lam := by
      rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt contDiffAt_const]
      simp
    have hcomp := (VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv
      (pdProdEquiv (n := n) (p := p) (m := m))).2
      (show _ ∈ VariationalAnalysis.limitingSubdiff _
          (pdProdEquiv (n := n) (p := p) (m := m) (pdMk x y lam)) from
        VariationalAnalysis.mem_limitingSubdiff_add_prod hgx'
          (VariationalAnalysis.mem_limitingSubdiff_add_prod hgy' h0'))
    have hfun_eq : (fun p : EuclideanSpace ℝ (Fin n) ×
          (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) ↦
          P.g p.1 + (VariationalAnalysis.charIndicator P.Y p.2.1 + ((0 : ℝ) : EReal))) ∘
          (pdProdEquiv (n := n) (p := p) (m := m)) =
        fun z : PrimalDualSpace n p m ↦
          P.g (pdX z) + VariationalAnalysis.charIndicator P.Y (pdY z) := by
      ext z; simp only [Function.comp_apply, EReal.coe_zero, add_zero]; rw [← pdMk_eta z]; rfl
    have hlin_eq : ((innerSL ℝ gx).comp (.fst ℝ _ _) +
        ((innerSL ℝ gy).comp (.fst ℝ _ _) + (0 : _ →L[ℝ] ℝ).comp (.snd ℝ _ _)).comp
          (.snd ℝ _ _)).comp (pdProdEquiv (n := n) (p := p) (m := m)).toContinuousLinearMap =
        innerSL ℝ (pdMk gx gy 0) := by ext dz; simp [pdProdEquiv, pdMk_def]
    rwa [hfun_eq, hlin_eq] at hcomp

private lemma hasGradientAt_step4_smooth
    (ρ βval : ℝ) (xk : EuclideanSpace ℝ (Fin n)) (yk : EuclideanSpace ℝ (Fin p))
    (lamk : EuclideanSpace ℝ (Fin m)) (x1 : EuclideanSpace ℝ (Fin n)) :
    ContDiffAt ℝ 1 (fun x' : EuclideanSpace ℝ (Fin n) ↦
        linearizeScalar P.f x' xk + linearizeScalar P.h yk yk +
          ⟪lamk, linearizeMap P.F x' xk + matrixCLM P.G yk⟫ +
          ρ / 2 * ‖linearizeMap P.F x' xk + matrixCLM P.G yk‖ ^ 2 +
          βval / 2 * ‖x' - xk‖ ^ 2) x1 ∧
      fderiv ℝ (fun x' : EuclideanSpace ℝ (Fin n) ↦
          linearizeScalar P.f x' xk + linearizeScalar P.h yk yk +
            ⟪lamk, linearizeMap P.F x' xk + matrixCLM P.G yk⟫ +
            ρ / 2 * ‖linearizeMap P.F x' xk + matrixCLM P.G yk‖ ^ 2 +
            βval / 2 * ‖x' - xk‖ ^ 2) x1 =
        innerSL ℝ (P.gradXPsiRho ρ xk yk lamk + βval • (x1 - xk) +
          ρ • ContinuousLinearMap.adjoint (fderiv ℝ P.F xk) (fderiv ℝ P.F xk (x1 - xk))) := by
  let A := fun x' : EuclideanSpace ℝ (Fin n) ↦ linearizeMap P.F x' xk + matrixCLM P.G yk
  have hA_eq : A = fun x' ↦ P.residual xk yk + fderiv ℝ P.F xk (x' - xk) := by
    ext x'; simp only [A, linearizeMap_def, residual_def]; rw [add_right_comm]
  have hA_c1 : ContDiff ℝ 1 A := by
    rw [hA_eq]
    exact contDiff_const.add ((fderiv ℝ P.F xk).contDiff.comp (contDiff_id.sub contDiff_const))
  have hlin_f : ContDiff ℝ 1 (fun x' ↦ linearizeScalar P.f x' xk) := by
    simp_rw [linearizeScalar_def]
    exact contDiff_const.add (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const))
  have hc1 : ContDiffAt ℝ 1 (fun x' : EuclideanSpace ℝ (Fin n) ↦
      linearizeScalar P.f x' xk + linearizeScalar P.h yk yk +
        ⟪lamk, A x'⟫ + ρ / 2 * ‖A x'‖ ^ 2 + βval / 2 * ‖x' - xk‖ ^ 2) x1 :=
    ((((hlin_f.add contDiff_const).add (contDiff_const.inner ℝ hA_c1)).add
      (contDiff_const.mul (hA_c1.norm_sq ℝ))).add
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))).contDiffAt
  have hA_fd : HasFDerivAt A (fderiv ℝ P.F xk) x1 := by
    rw [hA_eq]; refine ((hasFDerivAt_const (P.residual xk yk) x1).fun_add
      ((fderiv ℝ P.F xk).hasFDerivAt.comp x1 ((hasFDerivAt_id x1).sub_const xk))).congr_fderiv
      (by ext v; simp)
  have hf_fd :
      HasFDerivAt (fun x' ↦ linearizeScalar P.f x' xk) (innerSL ℝ (gradient P.f xk)) x1 := by
    have h1 := (hasFDerivAt_const (P.f xk) x1).fun_add
      ((innerSL ℝ (gradient P.f xk)).hasFDerivAt.comp x1 ((hasFDerivAt_id x1).sub_const xk))
    convert h1 using 1 <;> [ext x'; ext v] <;> simp [linearizeScalar_def]
  have htot' : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin n) ↦
      linearizeScalar P.f x' xk + linearizeScalar P.h yk yk +
        ⟪lamk, linearizeMap P.F x' xk + matrixCLM P.G yk⟫ +
        ρ / 2 * ‖linearizeMap P.F x' xk + matrixCLM P.G yk‖ ^ 2 +
        βval / 2 * ‖x' - xk‖ ^ 2) _ x1 :=
    (((hf_fd.fun_add (hasFDerivAt_const (linearizeScalar P.h yk yk) x1)).fun_add
      ((innerSL ℝ lamk).hasFDerivAt.comp x1 hA_fd)).fun_add
      (((hasStrictFDerivAt_norm_sq (A x1)).hasFDerivAt.comp x1 hA_fd).const_mul (ρ / 2))).fun_add
      (hasFDerivAt_half_norm_sq_sub βval xk x1)
  refine ⟨hc1, ?_⟩; rw [htot'.fderiv]; ext v
  simp only [add_apply, zero_apply, ContinuousLinearMap.comp_apply, smul_apply, nsmul_eq_mul,
    Nat.cast_ofNat, innerSL_apply_apply, smul_eq_mul, gradXPsiRho_def, inner_add_left,
    inner_smul_left, conj_trivial, ContinuousLinearMap.adjoint_inner_left]
  rw [show A x1 = P.residual xk yk + fderiv ℝ P.F xk (x1 - xk) by rw [hA_eq], inner_add_left]
  ring

/-- Stepwise norm bound `‖v_{k+1}‖ ≤ c ‖z_{k+1} - z_k‖` for some limiting subgradient
`v_{k+1} ∈ ∂L_ρ(z_{k+1})`. -/
theorem subdiff_augLag_bound {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF MF Lψ : ℝ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ}
    (hseq : P.IsILADMMSeq ρ β₀ θ₀ βMax θMax α x y lam β θ)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF) (hyS : ∀ k, y k ∈ Sy)
    (hf_diff : ∀ k, ContDiffAt ℝ 1 P.f (x k)) (hh_diff : ∀ k, ContDiffAt ℝ 1 P.h (y k))
    (hF_diff : ∀ k, ContDiffAt ℝ 1 P.F (x k)) (hMF : ∀ k, ‖fderiv ℝ P.F (x k)‖ ≤ MF)
    (hψ_lip : ∀ k, ‖P.gradXPsiRho ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) -
        P.gradXPsiRho ρ (x k) (y k) (lam k)‖ ≤
      Lψ * ‖pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1)) - pdMk (x k) (y k) (lam k)‖)
    (k : ℕ) :
    ∃ v ∈ VariationalAnalysis.innerLimitingSubdiff (P.augLag ρ)
        (pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1))),
      ‖v‖ ≤ P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax *
        ‖pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1)) - pdMk (x k) (y k) (lam k)‖ := by
  set dz := pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1)) - pdMk (x k) (y k) (lam k)
  set dx := x (k + 1) - x k; set dy := y (k + 1) - y k; set dlam := lam (k + 1) - lam k
  have hdx_le := norm_pdX_le dz; have hdy_le := norm_pdY_le dz; have hdl_le := norm_pdLam_le dz
  obtain ⟨s, hs_mem, hs_bd⟩ := hseq.step4_inexact k
  obtain ⟨hc1_4, hfd_4⟩ :=
    P.hasGradientAt_step4_smooth ρ (β (k + 1)) (x k) (y k) (lam k) (x (k + 1))
  have hfun4 : (fun x' : EuclideanSpace ℝ (Fin n) ↦
      P.linAugLag ρ x' (y k) (lam k) (x k) (y k) +
        ((β (k + 1) / 2 * ‖x' - x k‖ ^ 2 : ℝ) : EReal)) =
      fun x' ↦ P.g x' + ((linearizeScalar P.f x' (x k) + linearizeScalar P.h (y k) (y k) +
        ⟪lam k, linearizeMap P.F x' (x k) + matrixCLM P.G (y k)⟫ +
        ρ / 2 * ‖linearizeMap P.F x' (x k) + matrixCLM P.G (y k)‖ ^ 2 +
        β (k + 1) / 2 * ‖x' - x k‖ ^ 2 : ℝ) : EReal) := by
    ext x'; simp only [linAugLag_def, add_assoc, ← EReal.coe_add]
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, hfun4,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hc1_4, hfd_4,
    ← map_sub, ← VariationalAnalysis.mem_innerLimitingSubdiff_iff] at hs_mem
  set corr := P.gradXPsiRho ρ (x k) (y k) (lam k) + β (k + 1) • dx +
    ρ • ContinuousLinearMap.adjoint (fderiv ℝ P.F (x k)) (fderiv ℝ P.F (x k) dx)
  set vx := (s - corr) + P.gradXPsiRho ρ (x (k + 1)) (y (k + 1)) (lam (k + 1))
  set vy := (gradient P.h (y (k + 1)) - gradient P.h (y k)) +
    matrixCLM P.G.transpose dlam - θ (k + 1) • dy
  set vlam := P.residual (x (k + 1)) (y (k + 1))
  have hdual_diff : dlam = ρ • vlam := by
    dsimp [dlam, vlam]; rw [hseq.step6_dual k, add_sub_cancel_left]
  have hvx_mem : vx - P.gradXPsiRho ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) ∈
      VariationalAnalysis.innerLimitingSubdiff P.g (x (k + 1)) := by
    dsimp only [vx]; rwa [add_sub_cancel_right]
  have hvy_mem : vy - (gradient P.h (y (k + 1)) +
      P.gradYPsiRho ρ (x (k + 1)) (y (k + 1)) (lam (k + 1))) ∈
      VariationalAnalysis.innerLimitingNormalCone P.Y (y (k + 1)) := by
    rw [show vy - (gradient P.h (y (k + 1)) +
        P.gradYPsiRho ρ (x (k + 1)) (y (k + 1)) (lam (k + 1))) =
        -gradient P.h (y k) - matrixCLM P.G.transpose (lam (k + 1)) - θ (k + 1) • dy by
      dsimp only [vy]; rw [gradYPsiRho_def, ← hdual_diff, map_add]; abel]
    exact P.step5_firstOrder_opt hseq k
  have hv_mem : pdMk vx vy vlam ∈ VariationalAnalysis.innerLimitingSubdiff (P.augLag ρ)
      (pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1))) :=
    (P.mem_innerLimitingSubdiff_augLag_iff ρ (hseq.mem_dom (k + 1)) (hseq.mem_Y (k + 1))
      (hf_diff (k + 1)) (hh_diff (k + 1)) (hF_diff (k + 1))).2 ⟨hvx_mem, hvy_mem, rfl⟩
  have hMF_nn : 0 ≤ MF := (norm_nonneg _).trans (hMF k)
  have hβ_nn : 0 ≤ β (k + 1) := hseq.beta0_pos.le.trans (hseq.beta_bounds k).1
  have hθ_nn : 0 ≤ θ (k + 1) := hseq.theta0_pos.le.trans (hseq.theta_bounds k).1
  have hvx_bd : ‖vx‖ ≤ (Lψ + βMax + α + ρ * MF ^ 2) * ‖dz‖ := by
    set gdiff := P.gradXPsiRho ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) -
      P.gradXPsiRho ρ (x k) (y k) (lam k)
    set Fdx := ρ • ContinuousLinearMap.adjoint (fderiv ℝ P.F (x k)) (fderiv ℝ P.F (x k) dx)
    have hs' := hs_bd.trans (mul_le_mul_of_nonneg_left hdx_le hseq.alpha_pos.le)
    have hβ' : ‖β (k + 1) • dx‖ ≤ βMax * ‖dz‖ := by
      rw [norm_smul, Real.norm_of_nonneg hβ_nn]
      exact mul_le_mul (hseq.beta_bounds k).2 hdx_le (norm_nonneg _)
        (hβ_nn.trans (hseq.beta_bounds k).2)
    have hF' : ‖Fdx‖ ≤ ρ * MF ^ 2 * ‖dz‖ := by
      have ha : ‖ContinuousLinearMap.adjoint (fderiv ℝ P.F (x k)) (fderiv ℝ P.F (x k) dx)‖ ≤
          MF ^ 2 * ‖dz‖ := by
        have hno := (ContinuousLinearMap.adjoint (fderiv ℝ P.F (x k))).le_opNorm
          (fderiv ℝ P.F (x k) dx)
        rw [ContinuousLinearMap.adjoint.norm_map] at hno
        exact (hno.trans (mul_le_mul (hMF k) (((fderiv ℝ P.F (x k)).le_opNorm dx).trans
          (mul_le_mul (hMF k) hdx_le (norm_nonneg _) hMF_nn)) (norm_nonneg _) hMF_nn)).trans_eq
          (by ring)
      rw [show Fdx = ρ • _ from rfl, norm_smul, Real.norm_of_nonneg hseq.rho_pos.le]
      exact (mul_le_mul_of_nonneg_left ha hseq.rho_pos.le).trans_eq (by ring)
    have htri1 := norm_sub_le (s + gdiff - β (k + 1) • dx) Fdx
    have htri2 := norm_sub_le (s + gdiff) (β (k + 1) • dx)
    have htri3 := norm_add_le s gdiff
    rw [show vx = s + gdiff - β (k + 1) • dx - Fdx by dsimp only [vx, corr, gdiff, Fdx]; abel]
    linarith [hψ_lip k]
  have hvy_bd : ‖vy‖ ≤ (Lh + θMax + ‖matrixCLM P.G‖) * ‖dz‖ := by
    have hh' := (hsmooth.lip_grad_h (y (k + 1)) (hyS (k + 1)) (y k) (hyS k)).trans
      (mul_le_mul_of_nonneg_left hdy_le hsmooth.Lh_pos.le)
    have hG' : ‖matrixCLM P.G.transpose dlam‖ ≤ ‖matrixCLM P.G‖ * ‖dz‖ := by
      have hno : ‖matrixCLM P.G.transpose‖ = ‖matrixCLM P.G‖ := by
        rw [← adjoint_matrixCLM, ContinuousLinearMap.adjoint.norm_map]
      exact ((matrixCLM P.G.transpose).le_opNorm dlam).trans
        (by rw [hno]; exact mul_le_mul_of_nonneg_left hdl_le (norm_nonneg _))
    have hθ' : ‖θ (k + 1) • dy‖ ≤ θMax * ‖dz‖ := by
      rw [norm_smul, Real.norm_of_nonneg hθ_nn]; exact mul_le_mul (hseq.theta_bounds k).2 hdy_le
        (norm_nonneg _) (hθ_nn.trans (hseq.theta_bounds k).2)
    have htri1 := norm_sub_le ((gradient P.h (y (k + 1)) - gradient P.h (y k)) +
      matrixCLM P.G.transpose dlam) (θ (k + 1) • dy)
    have htri2 := norm_add_le (gradient P.h (y (k + 1)) - gradient P.h (y k))
      (matrixCLM P.G.transpose dlam)
    dsimp only [vy]; linarith
  have hvlam_bd : ‖vlam‖ ≤ ρ⁻¹ * ‖dz‖ := by
    rw [show vlam = ρ⁻¹ • dlam by
        rw [hdual_diff, smul_smul, inv_mul_cancel₀ hseq.rho_pos.ne', one_smul],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hseq.rho_pos.le)]
    exact mul_le_mul_of_nonneg_left hdl_le (inv_nonneg.2 hseq.rho_pos.le)
  refine ⟨pdMk vx vy vlam, hv_mem, (norm_pdMk_le_add vx vy vlam).trans ?_⟩
  rw [subdiffBoundConst_def]; linarith

/-- Componentwise stepwise bound on a limiting subgradient `(vx, vy, vlam) ∈ ∂L_ρ(z_{k+1})`
tracking `‖Δx_{k+1}‖`, `‖Δy_{k+1}‖`, and `‖Δλ_{k+1}‖` separately under Remark 1's `MF`, `Mw`
hypotheses. -/
theorem subdiff_augLag_bound_components {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF MF Mw : ℝ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ}
    (hseq : P.IsILADMMSeq ρ β₀ θ₀ βMax θMax α x y lam β θ)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF)
    (hxS : ∀ k, x k ∈ Sx) (hyS : ∀ k, y k ∈ Sy)
    (hf_diff : ∀ k, ContDiffAt ℝ 1 P.f (x k)) (hh_diff : ∀ k, ContDiffAt ℝ 1 P.h (y k))
    (hF_diff : ∀ k, ContDiffAt ℝ 1 P.F (x k)) (hMF : ∀ k, ‖fderiv ℝ P.F (x k)‖ ≤ MF)
    (hF_lip : ∀ k, ‖P.F (x (k + 1)) - P.F (x k)‖ ≤ MF * ‖x (k + 1) - x k‖)
    (hMw : ∀ k, ‖lam k + ρ • P.residual (x k) (y k)‖ ≤ Mw) (k : ℕ) :
    ∃ vx vy vlam,
      pdMk vx vy vlam ∈ VariationalAnalysis.innerLimitingSubdiff (P.augLag ρ)
        (pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1))) ∧
      ‖vx‖ ≤ (Lf + LF * Mw + 2 * ρ * MF ^ 2 + βMax + α) * ‖x (k + 1) - x k‖ +
        ρ * MF * ‖matrixCLM P.G‖ * ‖y (k + 1) - y k‖ + MF * ‖lam (k + 1) - lam k‖ ∧
      ‖vy‖ ≤ (Lh + θMax) * ‖y (k + 1) - y k‖ + ‖matrixCLM P.G‖ * ‖lam (k + 1) - lam k‖ ∧
      ‖vy + (θ (k + 1) / 4) • (y (k + 1) - y k)‖ ≤
        (Lh + θMax + θMax / 4) * ‖y (k + 1) - y k‖ + ‖matrixCLM P.G‖ * ‖lam (k + 1) - lam k‖ ∧
      ‖vlam‖ = ρ⁻¹ * ‖lam (k + 1) - lam k‖ := by
  set dx := x (k + 1) - x k; set dy := y (k + 1) - y k; set dlam := lam (k + 1) - lam k
  obtain ⟨s, hs_mem, hs_bd⟩ := hseq.step4_inexact k
  obtain ⟨hc1_4, hfd_4⟩ :=
    P.hasGradientAt_step4_smooth ρ (β (k + 1)) (x k) (y k) (lam k) (x (k + 1))
  have hfun4 : (fun x' : EuclideanSpace ℝ (Fin n) ↦
      P.linAugLag ρ x' (y k) (lam k) (x k) (y k) +
        ((β (k + 1) / 2 * ‖x' - x k‖ ^ 2 : ℝ) : EReal)) =
      fun x' ↦ P.g x' + ((linearizeScalar P.f x' (x k) + linearizeScalar P.h (y k) (y k) +
        ⟪lam k, linearizeMap P.F x' (x k) + matrixCLM P.G (y k)⟫ +
        ρ / 2 * ‖linearizeMap P.F x' (x k) + matrixCLM P.G (y k)‖ ^ 2 +
        β (k + 1) / 2 * ‖x' - x k‖ ^ 2 : ℝ) : EReal) := by
    ext x'; simp only [linAugLag_def, add_assoc, ← EReal.coe_add]
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, hfun4,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hc1_4, hfd_4,
    ← map_sub, ← VariationalAnalysis.mem_innerLimitingSubdiff_iff] at hs_mem
  set corr := P.gradXPsiRho ρ (x k) (y k) (lam k) + β (k + 1) • dx +
    ρ • ContinuousLinearMap.adjoint (fderiv ℝ P.F (x k)) (fderiv ℝ P.F (x k) dx)
  set vx := (s - corr) + P.gradXPsiRho ρ (x (k + 1)) (y (k + 1)) (lam (k + 1))
  set vy := (gradient P.h (y (k + 1)) - gradient P.h (y k)) +
    matrixCLM P.G.transpose dlam - θ (k + 1) • dy
  set vlam := P.residual (x (k + 1)) (y (k + 1))
  have hdual_diff : dlam = ρ • vlam := by
    dsimp [dlam, vlam]; rw [hseq.step6_dual k, add_sub_cancel_left]
  have hvx_mem : vx - P.gradXPsiRho ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) ∈
      VariationalAnalysis.innerLimitingSubdiff P.g (x (k + 1)) := by
    dsimp only [vx]; rwa [add_sub_cancel_right]
  have hvy_mem : vy - (gradient P.h (y (k + 1)) +
      P.gradYPsiRho ρ (x (k + 1)) (y (k + 1)) (lam (k + 1))) ∈
      VariationalAnalysis.innerLimitingNormalCone P.Y (y (k + 1)) := by
    rw [show vy - (gradient P.h (y (k + 1)) +
        P.gradYPsiRho ρ (x (k + 1)) (y (k + 1)) (lam (k + 1))) =
        -gradient P.h (y k) - matrixCLM P.G.transpose (lam (k + 1)) - θ (k + 1) • dy by
      dsimp only [vy]; rw [gradYPsiRho_def, ← hdual_diff, map_add]; abel]
    exact P.step5_firstOrder_opt hseq k
  have hv_mem : pdMk vx vy vlam ∈ VariationalAnalysis.innerLimitingSubdiff (P.augLag ρ)
      (pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1))) :=
    (P.mem_innerLimitingSubdiff_augLag_iff ρ (hseq.mem_dom (k + 1)) (hseq.mem_Y (k + 1))
      (hf_diff (k + 1)) (hh_diff (k + 1)) (hF_diff (k + 1))).2 ⟨hvx_mem, hvy_mem, rfl⟩
  have hMF_nn : 0 ≤ MF := (norm_nonneg _).trans (hMF k)
  have hβ_nn : 0 ≤ β (k + 1) := hseq.beta0_pos.le.trans (hseq.beta_bounds k).1
  have hθ_nn : 0 ≤ θ (k + 1) := hseq.theta0_pos.le.trans (hseq.theta_bounds k).1
  let w1 := lam (k + 1) + ρ • P.residual (x (k + 1)) (y (k + 1))
  let w0 := lam k + ρ • P.residual (x k) (y k)
  have hw_mid : ‖(1 / 2 : ℝ) • (w1 + w0)‖ ≤ Mw := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_add_le w1 w0, hMw (k + 1), hMw k]
  have hw_diff : ‖w1 - w0‖ ≤ ‖dlam‖ + ρ * (MF * ‖dx‖ + ‖matrixCLM P.G‖ * ‖dy‖) := by
    have hres_split : P.residual (x (k + 1)) (y (k + 1)) - P.residual (x k) (y k) =
        (P.F (x (k + 1)) - P.F (x k)) + matrixCLM P.G dy := by
      simp [residual_def, dy, map_sub]; abel
    have hres_bd : ‖P.residual (x (k + 1)) (y (k + 1)) - P.residual (x k) (y k)‖ ≤
        MF * ‖dx‖ + ‖matrixCLM P.G‖ * ‖dy‖ := by
      rw [hres_split]
      exact (norm_add_le _ _).trans (add_le_add (hF_lip k) ((matrixCLM P.G).le_opNorm dy))
    have hsplit : w1 - w0 = dlam + ρ • (P.residual (x (k + 1)) (y (k + 1)) -
        P.residual (x k) (y k)) := by
      dsimp only [w1, w0, dlam]; rw [smul_sub]; abel
    rw [hsplit]
    calc ‖dlam + ρ • (P.residual (x (k + 1)) (y (k + 1)) - P.residual (x k) (y k))‖
        ≤ ‖dlam‖ + ‖ρ • (P.residual (x (k + 1)) (y (k + 1)) - P.residual (x k) (y k))‖ :=
          norm_add_le _ _
      _ = ‖dlam‖ + ρ * ‖P.residual (x (k + 1)) (y (k + 1)) - P.residual (x k) (y k)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hseq.rho_pos.le]
      _ ≤ ‖dlam‖ + ρ * (MF * ‖dx‖ + ‖matrixCLM P.G‖ * ‖dy‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hres_bd hseq.rho_pos.le)
  have hgrad_diff :
      ‖P.gradXPsiRho ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) -
          P.gradXPsiRho ρ (x k) (y k) (lam k)‖ ≤
        (Lf + LF * Mw + ρ * MF ^ 2) * ‖dx‖ +
          ρ * MF * ‖matrixCLM P.G‖ * ‖dy‖ + MF * ‖dlam‖ := by
    have hsplit : P.gradXPsiRho ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) -
          P.gradXPsiRho ρ (x k) (y k) (lam k) =
        (gradient P.f (x (k + 1)) - gradient P.f (x k)) +
        ContinuousLinearMap.adjoint (fderiv ℝ P.F (x (k + 1)) - fderiv ℝ P.F (x k))
          ((1 / 2 : ℝ) • (w1 + w0)) +
        ContinuousLinearMap.adjoint ((1 / 2 : ℝ) • (fderiv ℝ P.F (x (k + 1)) + fderiv ℝ P.F (x k)))
          (w1 - w0) := by
      dsimp [w1, w0]
      simp only [gradXPsiRho_def, map_sub, map_add, map_smul, smul_apply, add_apply, sub_apply,
        smul_add, smul_sub]
      module
    rw [hsplit]
    have h1 : ‖gradient P.f (x (k + 1)) - gradient P.f (x k)‖ ≤ Lf * ‖dx‖ :=
      hsmooth.lip_grad_f (x (k + 1)) (hxS (k + 1)) (x k) (hxS k)
    have h2 : ‖ContinuousLinearMap.adjoint (fderiv ℝ P.F (x (k + 1)) - fderiv ℝ P.F (x k))
        ((1 / 2 : ℝ) • (w1 + w0))‖ ≤ LF * Mw * ‖dx‖ := by
      calc _ ≤ ‖ContinuousLinearMap.adjoint (fderiv ℝ P.F (x (k + 1)) - fderiv ℝ P.F (x k))‖ *
            ‖(1 / 2 : ℝ) • (w1 + w0)‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ P.F (x (k + 1)) - fderiv ℝ P.F (x k)‖ * ‖(1 / 2 : ℝ) • (w1 + w0)‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ (LF * ‖dx‖) * Mw := mul_le_mul
            (hsmooth.lip_fderiv_F (x (k + 1)) (hxS (k + 1)) (x k) (hxS k)) hw_mid
            (norm_nonneg _) (mul_nonneg hsmooth.LF_pos.le (norm_nonneg _))
        _ = LF * Mw * ‖dx‖ := by ring
    have hF_mid : ‖(1 / 2 : ℝ) • (fderiv ℝ P.F (x (k + 1)) + fderiv ℝ P.F (x k))‖ ≤ MF := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [norm_add_le (fderiv ℝ P.F (x (k + 1))) (fderiv ℝ P.F (x k)), hMF (k + 1), hMF k]
    have h3 : ‖ContinuousLinearMap.adjoint
        ((1 / 2 : ℝ) • (fderiv ℝ P.F (x (k + 1)) + fderiv ℝ P.F (x k))) (w1 - w0)‖ ≤
        MF * (‖dlam‖ + ρ * (MF * ‖dx‖ + ‖matrixCLM P.G‖ * ‖dy‖)) := by
      calc _ ≤ ‖ContinuousLinearMap.adjoint
              ((1 / 2 : ℝ) • (fderiv ℝ P.F (x (k + 1)) + fderiv ℝ P.F (x k)))‖ *
            ‖w1 - w0‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖(1 / 2 : ℝ) • (fderiv ℝ P.F (x (k + 1)) + fderiv ℝ P.F (x k))‖ * ‖w1 - w0‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ MF * (‖dlam‖ + ρ * (MF * ‖dx‖ + ‖matrixCLM P.G‖ * ‖dy‖)) :=
            mul_le_mul hF_mid hw_diff (norm_nonneg _) hMF_nn
    have htri1 := norm_add_le ((gradient P.f (x (k + 1)) - gradient P.f (x k)) +
      ContinuousLinearMap.adjoint (fderiv ℝ P.F (x (k + 1)) - fderiv ℝ P.F (x k))
        ((1 / 2 : ℝ) • (w1 + w0)))
      (ContinuousLinearMap.adjoint
        ((1 / 2 : ℝ) • (fderiv ℝ P.F (x (k + 1)) + fderiv ℝ P.F (x k))) (w1 - w0))
    have htri2 := norm_add_le (gradient P.f (x (k + 1)) - gradient P.f (x k))
      (ContinuousLinearMap.adjoint (fderiv ℝ P.F (x (k + 1)) - fderiv ℝ P.F (x k))
        ((1 / 2 : ℝ) • (w1 + w0)))
    linarith
  have hvx_bd : ‖vx‖ ≤ (Lf + LF * Mw + 2 * ρ * MF ^ 2 + βMax + α) * ‖dx‖ +
      ρ * MF * ‖matrixCLM P.G‖ * ‖dy‖ + MF * ‖dlam‖ := by
    set Fdx := ρ • ContinuousLinearMap.adjoint (fderiv ℝ P.F (x k)) (fderiv ℝ P.F (x k) dx)
    have hF' : ‖Fdx‖ ≤ ρ * MF ^ 2 * ‖dx‖ := by
      have ha : ‖ContinuousLinearMap.adjoint (fderiv ℝ P.F (x k))
          (fderiv ℝ P.F (x k) dx)‖ ≤ MF ^ 2 * ‖dx‖ := by
        have hno := (ContinuousLinearMap.adjoint (fderiv ℝ P.F (x k))).le_opNorm
          (fderiv ℝ P.F (x k) dx)
        rw [ContinuousLinearMap.adjoint.norm_map] at hno
        have hFdx := ((fderiv ℝ P.F (x k)).le_opNorm dx).trans
          (mul_le_mul_of_nonneg_right (hMF k) (norm_nonneg _))
        exact (hno.trans (mul_le_mul (hMF k) hFdx (norm_nonneg _) hMF_nn)).trans_eq (by ring)
      rw [show Fdx = ρ • _ from rfl, norm_smul, Real.norm_of_nonneg hseq.rho_pos.le]
      exact (mul_le_mul_of_nonneg_left ha hseq.rho_pos.le).trans_eq (by ring)
    have hβ' : ‖β (k + 1) • dx‖ ≤ βMax * ‖dx‖ := by
      rw [norm_smul, Real.norm_of_nonneg hβ_nn]
      exact mul_le_mul_of_nonneg_right (hseq.beta_bounds k).2 (norm_nonneg _)
    have htri1 := norm_sub_le (s + (P.gradXPsiRho ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) -
      P.gradXPsiRho ρ (x k) (y k) (lam k)) - β (k + 1) • dx) Fdx
    have htri2 := norm_sub_le (s + (P.gradXPsiRho ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) -
      P.gradXPsiRho ρ (x k) (y k) (lam k))) (β (k + 1) • dx)
    have htri3 := norm_add_le s (P.gradXPsiRho ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) -
      P.gradXPsiRho ρ (x k) (y k) (lam k))
    rw [show vx = s + (P.gradXPsiRho ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) -
      P.gradXPsiRho ρ (x k) (y k) (lam k)) - β (k + 1) • dx - Fdx by
        dsimp only [vx, corr, Fdx]; abel]
    linarith [hs_bd]
  have hh' := hsmooth.lip_grad_h (y (k + 1)) (hyS (k + 1)) (y k) (hyS k)
  have hG' : ‖matrixCLM P.G.transpose dlam‖ ≤ ‖matrixCLM P.G‖ * ‖dlam‖ := by
    have hno : ‖matrixCLM P.G.transpose‖ = ‖matrixCLM P.G‖ := by
      rw [← adjoint_matrixCLM, ContinuousLinearMap.adjoint.norm_map]
    simpa only [hno] using (matrixCLM P.G.transpose).le_opNorm dlam
  have hvy_bd : ‖vy‖ ≤ (Lh + θMax) * ‖dy‖ + ‖matrixCLM P.G‖ * ‖dlam‖ := by
    have hθ' : ‖θ (k + 1) • dy‖ ≤ θMax * ‖dy‖ := by
      rw [norm_smul, Real.norm_of_nonneg hθ_nn]
      exact mul_le_mul_of_nonneg_right (hseq.theta_bounds k).2 (norm_nonneg _)
    have htri1 := norm_sub_le ((gradient P.h (y (k + 1)) - gradient P.h (y k)) +
      matrixCLM P.G.transpose dlam) (θ (k + 1) • dy)
    have htri2 := norm_add_le (gradient P.h (y (k + 1)) - gradient P.h (y k))
      (matrixCLM P.G.transpose dlam)
    dsimp only [vy]; linarith
  have hvy_shift_bd : ‖vy + (θ (k + 1) / 4) • dy‖ ≤
      (Lh + θMax + θMax / 4) * ‖dy‖ + ‖matrixCLM P.G‖ * ‖dlam‖ := by
    have hθ' : ‖(θ (k + 1) - θ (k + 1) / 4) • dy‖ ≤ (θMax + θMax / 4) * ‖dy‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_right (by linarith [(hseq.theta_bounds k).2]) (norm_nonneg _)
    have hsplit : vy + (θ (k + 1) / 4) • dy =
        (gradient P.h (y (k + 1)) - gradient P.h (y k)) + matrixCLM P.G.transpose dlam -
        (θ (k + 1) - θ (k + 1) / 4) • dy := by
      dsimp only [vy]; rw [sub_smul]; abel
    rw [hsplit]
    have htri1 := norm_sub_le
      ((gradient P.h (y (k + 1)) - gradient P.h (y k)) + matrixCLM P.G.transpose dlam)
      ((θ (k + 1) - θ (k + 1) / 4) • dy)
    have htri2 := norm_add_le (gradient P.h (y (k + 1)) - gradient P.h (y k))
      (matrixCLM P.G.transpose dlam)
    linarith
  have hvlam_bd : ‖vlam‖ = ρ⁻¹ * ‖dlam‖ := by
    rw [show vlam = ρ⁻¹ • dlam by
        rw [hdual_diff, smul_smul, inv_mul_cancel₀ hseq.rho_pos.ne', one_smul],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hseq.rho_pos.le)]
  exact ⟨vx, vy, vlam, hv_mem, hvx_bd, hvy_bd, hvy_shift_bd, hvlam_bd⟩

private lemma exists_mw_bound_on_compact (ρ : ℝ) (hρ : 0 ≤ ρ)
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    (hSx : IsCompact Sx) (hSy : IsCompact Sy) (hF_cont : ContinuousOn P.F Sx)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ Mw ≥ (0 : ℝ), ∀ x ∈ Sx, ∀ y ∈ Sy,
      ∀ lam ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) B,
        ‖lam + ρ • P.residual x y‖ ≤ Mw := by
  have hF_bd : ∃ MF0 ≥ (0 : ℝ), ∀ x ∈ Sx, ‖P.F x‖ ≤ MF0 := by
    rcases Sx.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, fun _ h ↦ False.elim h⟩
    · obtain ⟨x0, _, hx0_max⟩ := hSx.exists_isMaxOn hne hF_cont.norm
      exact ⟨‖P.F x0‖, norm_nonneg _, fun x hx ↦ hx0_max hx⟩
  obtain ⟨R, hR⟩ := hSy.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin p))
  obtain ⟨MF0, hMF0_nn, hF_le⟩ := hF_bd
  refine ⟨B + ρ * (MF0 + ‖matrixCLM P.G‖ * max R 0), by positivity, fun x hx y hy lam hlam ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hlam
  have hy_le : ‖y‖ ≤ max R 0 := by
    have hm := Metric.mem_closedBall.1 (hR hy); rw [dist_zero_right] at hm
    exact hm.trans (le_max_left _ _)
  have hr : ‖P.residual x y‖ ≤ MF0 + ‖matrixCLM P.G‖ * max R 0 := by
    rw [residual_def]; exact (norm_add_le _ _).trans (add_le_add (hF_le x hx)
      (((matrixCLM P.G).le_opNorm _).trans (mul_le_mul_of_nonneg_left hy_le (norm_nonneg _))))
  have hsm : ‖ρ • P.residual x y‖ ≤ ρ * (MF0 + ‖matrixCLM P.G‖ * max R 0) := by
    rw [norm_smul, Real.norm_of_nonneg hρ]; exact mul_le_mul_of_nonneg_left hr hρ
  linarith [norm_add_le lam (ρ • P.residual x y)]

private lemma exists_lipschitz_F_on_compact {Sx : Set (EuclideanSpace ℝ (Fin n))}
    (hSx : IsCompact Sx) (hF_diff : ∀ x ∈ Sx, ContDiffAt ℝ 1 P.F x) :
    ∃ LF_lip ≥ (0 : ℝ), ∀ x ∈ Sx, ∀ x' ∈ Sx, ‖P.F x - P.F x'‖ ≤ LF_lip * ‖x - x'‖ := by
  classical
  rcases Sx.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ h ↦ False.elim h⟩
  obtain ⟨x_max, _, hx_max⟩ := hSx.exists_isMaxOn hne
    (ContinuousOn.norm fun x hx ↦ (hF_diff x hx).continuousAt.continuousWithinAt)
  have hloc : ∀ x : Sx, ∃ r > (0 : ℝ), ∃ M ≥ (0 : ℝ),
      ∀ y ∈ Metric.ball x.1 r, DifferentiableAt ℝ P.F y ∧ ‖fderiv ℝ P.F y‖ ≤ M := fun ⟨x, hx⟩ ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      (((hF_diff x hx).eventually (by decide)).and
        (((hF_diff x hx).continuousAt_fderiv one_ne_zero).norm.eventually
          (Iio_mem_nhds (lt_add_one ‖fderiv ℝ P.F x‖)) |>.mono fun _ hy ↦ hy.le))
    exact ⟨r, hr, ‖fderiv ℝ P.F x‖ + 1, by positivity, fun y hy ↦
      ⟨(hball hy).1.differentiableAt one_ne_zero, (hball hy).2⟩⟩
  choose r hr M hM_nn hball using hloc
  obtain ⟨s, hs⟩ := hSx.elim_finite_subcover (fun x : Sx ↦ Metric.ball x.1 (r x / 2))
    (fun _ ↦ Metric.isOpen_ball) fun x hx ↦
      Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr ⟨x, hx⟩))⟩
  have hs_ne : s.Nonempty :=
    let ⟨x0, hx0⟩ := hne; let ⟨u, hu, _⟩ := Set.mem_iUnion₂.1 (hs hx0); ⟨u, hu⟩
  let δ := s.inf' hs_ne fun u ↦ r u / 2; let M₀ := s.sup' hs_ne M
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hs_ne).2 fun u _ ↦ half_pos (hr u)
  have hM₀_nn : 0 ≤ M₀ := (hM_nn hs_ne.choose).trans (Finset.le_sup' M hs_ne.choose_spec)
  refine ⟨max M₀ (2 * ‖P.F x_max‖ / δ), le_max_of_le_left hM₀_nn, fun x hx x' hx' ↦ ?_⟩
  by_cases hlt : ‖x - x'‖ < δ
  · obtain ⟨u, hu, hxu⟩ := Set.mem_iUnion₂.1 (hs hx)
    have hδ_le : δ ≤ r u / 2 := Finset.inf'_le (fun v ↦ r v / 2) hu
    have hx'_in : x' ∈ Metric.ball u.1 (r u) := by
      rw [Metric.mem_ball, dist_eq_norm] at hxu ⊢
      have htri := norm_sub_le_norm_sub_add_norm_sub x' x u.1
      rw [norm_sub_rev x' x] at htri; linarith
    exact ((convex_ball u.1 (r u)).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦ (hball u y hy).1) (fun y hy ↦ (hball u y hy).2) hx'_in
      (Metric.ball_subset_ball (half_le_self (hr u).le) hxu)).trans
      (mul_le_mul_of_nonneg_right ((Finset.le_sup' M hu).trans (le_max_left _ _)) (norm_nonneg _))
  · push Not at hlt
    have hfx : ‖P.F x‖ ≤ ‖P.F x_max‖ := hx_max hx
    have hfx' : ‖P.F x'‖ ≤ ‖P.F x_max‖ := hx_max hx'
    have h1 : ‖P.F x - P.F x'‖ ≤ 2 * ‖P.F x_max‖ := (norm_sub_le _ _).trans (by linarith)
    have h2 : 2 * ‖P.F x_max‖ ≤ (2 * ‖P.F x_max‖ / δ) * ‖x - x'‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]
      exact mul_le_mul_of_nonneg_left hlt (by positivity)
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Global Lipschitz constant for `gradXPsiRho ρ` on compact sets `Sx × Sy × closedBall 0 B`
when `F` is `C¹` on `Sx` and `SatisfiesSmoothAssump` holds (without convexity of `Sx`). -/
theorem exists_gradXPsiRho_lip_on_compact (ρ : ℝ) (hρ : 0 ≤ ρ)
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {σ Lf Lh LF MF : ℝ} (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF)
    (hF_diff : ∀ x ∈ Sx, ContDiffAt ℝ 1 P.F x) (hMF : ∀ x ∈ Sx, ‖fderiv ℝ P.F x‖ ≤ MF)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ Lψ ≥ (0 : ℝ), ∀ x ∈ Sx, ∀ x' ∈ Sx, ∀ y ∈ Sy, ∀ y' ∈ Sy,
      ∀ lam ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) B,
      ∀ lam' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) B,
        ‖P.gradXPsiRho ρ x y lam - P.gradXPsiRho ρ x' y' lam'‖ ≤
          Lψ * ‖pdMk x y lam - pdMk x' y' lam'‖ := by
  obtain ⟨LF_lip, hLF_lip_nn, hF_lip⟩ :=
    P.exists_lipschitz_F_on_compact hsmooth.compact_Sx hF_diff
  obtain ⟨Mw, hMw_nn, hMw⟩ := P.exists_mw_bound_on_compact ρ hρ hsmooth.compact_Sx
    hsmooth.compact_Sy (fun x hx ↦ (hF_diff x hx).continuousAt.continuousWithinAt) B hB
  rcases Sx.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · exact ⟨0, le_rfl, fun _ h ↦ False.elim h⟩
  have hMF_nn : 0 ≤ MF := (norm_nonneg _).trans (hMF x0 hx0)
  refine ⟨Lf + LF * Mw + MF * (1 + ρ * (LF_lip + ‖matrixCLM P.G‖)),
    by have := hsmooth.Lf_pos; have := hsmooth.LF_pos; positivity,
    fun x hx x' hx' y hy y' hy' lam hlam lam' hlam' ↦ ?_⟩
  let dz : PrimalDualSpace n p m := pdMk x y lam - pdMk x' y' lam'
  have hdx : ‖x - x'‖ ≤ ‖dz‖ := by simpa [dz, pdMk_sub_pdMk] using norm_pdX_le dz
  have hdy : ‖y - y'‖ ≤ ‖dz‖ := by simpa [dz, pdMk_sub_pdMk] using norm_pdY_le dz
  have hres_diff : ‖P.residual x y - P.residual x' y'‖ ≤ (LF_lip + ‖matrixCLM P.G‖) * ‖dz‖ := by
    rw [show P.residual x y - P.residual x' y' = (P.F x - P.F x') + matrixCLM P.G (y - y') by
      simp [residual_def, map_sub]; abel]
    exact (norm_add_le _ _).trans (by
      linarith [hF_lip x hx x' hx', (matrixCLM P.G).le_opNorm (y - y'),
        mul_le_mul_of_nonneg_left hdx hLF_lip_nn,
        mul_le_mul_of_nonneg_left hdy (norm_nonneg (matrixCLM P.G))])
  let w := lam + ρ • P.residual x y; let w' := lam' + ρ • P.residual x' y'
  have hw_mid : ‖(1 / 2 : ℝ) • (w + w')‖ ≤ Mw := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_add_le w w', hMw x hx y hy lam hlam, hMw x' hx' y' hy' lam' hlam']
  have hw_diff : ‖w - w'‖ ≤ (1 + ρ * (LF_lip + ‖matrixCLM P.G‖)) * ‖dz‖ := by
    have hdlam : ‖lam - lam'‖ ≤ ‖dz‖ := by simpa [dz, pdMk_sub_pdMk] using norm_pdLam_le dz
    rw [show w - w' = (lam - lam') + ρ • (P.residual x y - P.residual x' y') by
      dsimp [w, w']; rw [smul_sub]; abel]
    have hsm : ‖ρ • (P.residual x y - P.residual x' y')‖ ≤
        ρ * ((LF_lip + ‖matrixCLM P.G‖) * ‖dz‖) := by
      rw [norm_smul, Real.norm_of_nonneg hρ]; exact mul_le_mul_of_nonneg_left hres_diff hρ
    linarith [norm_add_le (lam - lam') (ρ • (P.residual x y - P.residual x' y'))]
  let dF := fderiv ℝ P.F x - fderiv ℝ P.F x'
  let mF := (1 / 2 : ℝ) • (fderiv ℝ P.F x + fderiv ℝ P.F x')
  rw [show P.gradXPsiRho ρ x y lam - P.gradXPsiRho ρ x' y' lam' =
      (gradient P.f x - gradient P.f x') +
        ContinuousLinearMap.adjoint dF ((1 / 2 : ℝ) • (w + w')) +
        ContinuousLinearMap.adjoint mF (w - w') by
    dsimp [w, w', dF, mF]; simp only [gradXPsiRho_def, map_sub, map_add, map_smul, smul_apply,
      add_apply, sub_apply, smul_add, smul_sub]; module]
  have h1 : ‖gradient P.f x - gradient P.f x'‖ ≤ Lf * ‖dz‖ :=
    (hsmooth.lip_grad_f x hx x' hx').trans (mul_le_mul_of_nonneg_left hdx hsmooth.Lf_pos.le)
  have h2 : ‖ContinuousLinearMap.adjoint dF ((1 / 2 : ℝ) • (w + w'))‖ ≤ LF * Mw * ‖dz‖ := by
    have hno := (ContinuousLinearMap.adjoint dF).le_opNorm ((1 / 2 : ℝ) • (w + w'))
    rw [ContinuousLinearMap.adjoint.norm_map] at hno
    exact (hno.trans (mul_le_mul ((hsmooth.lip_fderiv_F x hx x' hx').trans
      (mul_le_mul_of_nonneg_left hdx hsmooth.LF_pos.le)) hw_mid (norm_nonneg _)
      (mul_nonneg hsmooth.LF_pos.le (norm_nonneg _)))).trans_eq (by ring)
  have hF_mid : ‖mF‖ ≤ MF := by
    rw [show mF = (1 / 2 : ℝ) • (fderiv ℝ P.F x + fderiv ℝ P.F x') from rfl,
      norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_add_le (fderiv ℝ P.F x) (fderiv ℝ P.F x'), hMF x hx, hMF x' hx']
  have h3 : ‖ContinuousLinearMap.adjoint mF (w - w')‖ ≤
      MF * ((1 + ρ * (LF_lip + ‖matrixCLM P.G‖)) * ‖dz‖) := by
    have hno := (ContinuousLinearMap.adjoint mF).le_opNorm (w - w')
    rw [ContinuousLinearMap.adjoint.norm_map] at hno
    exact hno.trans (mul_le_mul hF_mid hw_diff (norm_nonneg _) hMF_nn)
  have h12 := norm_add_le (gradient P.f x - gradient P.f x')
    (ContinuousLinearMap.adjoint dF ((1 / 2 : ℝ) • (w + w')))
  have h123 := norm_add_le ((gradient P.f x - gradient P.f x') +
    ContinuousLinearMap.adjoint dF ((1 / 2 : ℝ) • (w + w')))
    (ContinuousLinearMap.adjoint mF (w - w'))
  linarith

/-- Specialization of `subdiff_augLag_bound` on compact primal sets `Sx`, `Sy` and a bounded
dual sequence, deriving `MF > 0` and a uniform Lipschitz constant `Lψ ≥ 0` internally without
convexity of `Sx`. -/
theorem subdiff_augLag_bound_of_compact {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF : ℝ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ}
    (hseq : P.IsILADMMSeq ρ β₀ θ₀ βMax θMax α x y lam β θ)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF)
    (hxS : ∀ k, x k ∈ Sx) (hyS : ∀ k, y k ∈ Sy)
    (hlam_bdd : ∃ B, ∀ k, ‖lam k‖ ≤ B)
    (hf_diff : ∀ x' ∈ Sx, ContDiffAt ℝ 1 P.f x') (hh_diff : ∀ y' ∈ Sy, ContDiffAt ℝ 1 P.h y')
    (hF_diff : ∀ x' ∈ Sx, ContDiffAt ℝ 1 P.F x') :
    ∃ MF > (0 : ℝ), ∃ Lψ ≥ (0 : ℝ), ∀ k,
      ∃ v ∈ VariationalAnalysis.innerLimitingSubdiff (P.augLag ρ)
          (pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1))),
        ‖v‖ ≤ P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax *
          ‖pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1)) - pdMk (x k) (y k) (lam k)‖ := by
  obtain ⟨_, _, MF, hMF_pos, _, hMF_bd⟩ := P.exists_grad_bounds_of_smoothAssump hsmooth
  obtain ⟨B, hB⟩ := hlam_bdd
  obtain ⟨Lψ, hLψ_nn, hψ_lip⟩ := P.exists_gradXPsiRho_lip_on_compact ρ hseq.rho_pos.le hsmooth
    hF_diff hMF_bd ((norm_nonneg (lam 0)).trans (hB 0))
  refine ⟨MF, hMF_pos, Lψ, hLψ_nn, fun k ↦ P.subdiff_augLag_bound hseq hsmooth hyS
    (fun j ↦ hf_diff (x j) (hxS j)) (fun j ↦ hh_diff (y j) (hyS j))
    (fun j ↦ hF_diff (x j) (hxS j)) (fun j ↦ hMF_bd (x j) (hxS j)) (fun j ↦ ?_) k⟩
  exact hψ_lip (x (j + 1)) (hxS (j + 1)) (x j) (hxS j) (y (j + 1)) (hyS (j + 1)) (y j) (hyS j)
    (lam (j + 1)) (by simpa [Metric.mem_closedBall, dist_zero_right] using hB (j + 1))
    (lam j) (by simpa [Metric.mem_closedBall, dist_zero_right] using hB j)

end ConstrainedOptProblem

end

end Papers.arxiv_2503_01060
