module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayesha Javed, Koondanibha Mitra, Iuliu
   Sorin Pop, "Robust, fast, and adaptive splitting schemes for nonlinear doubly-degenerate
   diffusion equations", arXiv:2508.07420 (v1), https://arxiv.org/abs/2508.07420v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07420.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Order.Hom.Set
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.MeasureTheory.Function.UnifTight

/-!
# Frozen-Advection Auxiliary Elliptic Problem (`arXiv:2508.07420`, Appendix A)

This module formalizes weighted Lax-Milgram solvability on $H^1_0(\Omega)$, bounded-weight $L^2$
multiplication operators, $L^2(\Omega)$ homeomorphism properties of linearly coercive splitting
functions $B$, and existence, uniqueness, and contraction estimates for the frozen-advection
nonlinear elliptic subproblem (`eq:fixed-point-argument`) from Appendix A of Javed, Mitra, and Pop
(`arXiv:2508.07420v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_07420.existsUnique_h10_weighted_elliptic`, `continuous_liftL2Scalar`,
  `norm_liftL2Vec_sub_le`, `continuous_liftL2Vec`, `eq_of_liftL2Scalar_B_eq`,
  `tendsto_of_tendsto_liftL2Scalar_B`.
* `Papers.arxiv_2508_07420.IsFrozenAdvectionSolution`, `existsUnique_frozenAdvectionSolution`,
  `norm_liftL2Vec_comp_b_sub_sq_le`, `frozenAdvection_contraction_ineq`,
  `frozenAdvection_contraction_half`.

## Source correspondence

* `main.tex:2342-2358` in
  `arXiv:2508.07420v1`: frozen-advection weak system and contraction estimate.

## Formalization Notes

* For general $f \in H^{-1}(\Omega)$ and arbitrary sign-changing $L^2(\Omega)$ data in
  `arXiv:2508.07420v1`, existence of weak solutions in $\mathcal{Z}$ uses linear coercivity
  (`IsLinearlyCoercive B`) of $B$ on $\mathbb{R}$ (which holds for `decompCapB` via its `arctan`
  negative-argument extension), while uniqueness in $\mathcal{Z}$ holds on every `IsSplittingPair`
  without assuming global strict monotonicity `StrictMono B`; see `WellPosedness` and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_07420

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- Inner-product decomposition on $H^1_0(\Omega)$ into $L^2$ values and weak gradients. -/
theorem inner_h10_eq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (w₁ w₂ : H10Space Ω) :
    ⟪w₁, w₂⟫_ℝ = ⟪h10Value w₁, h10Value w₂⟫_ℝ + ⟪h10Grad w₁, h10Grad w₂⟫_ℝ := by
  have h0 : ‖w₁ + w₂‖ ^ 2 = ‖h10Value w₁ + h10Value w₂‖ ^ 2 + ‖h10Grad w₁ + h10Grad w₂‖ ^ 2 := by
    rw [← h10Value_add, ← h10Grad_add]
    exact norm_h10_sq_eq (w₁ + w₂)
  have h1 := norm_add_sq_real w₁ w₂
  have h2 := norm_add_sq_real (h10Value w₁) (h10Value w₂)
  have h3 := norm_add_sq_real (h10Grad w₁) (h10Grad w₂)
  have h4 : ‖w₁‖ ^ 2 = ‖h10Value w₁‖ ^ 2 + ‖h10Grad w₁‖ ^ 2 := norm_h10_sq_eq w₁
  have h5 : ‖w₂‖ ^ 2 = ‖h10Value w₂‖ ^ 2 + ‖h10Grad w₂‖ ^ 2 := norm_h10_sq_eq w₂
  linarith

/-- Any norm-bounded sequence in a real Hilbert space has a weakly convergent subsequence. -/
theorem exists_weakly_convergent_subseq_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (x : ℕ → H) {R : ℝ} (hx : ∀ k, ‖x k‖ ≤ R) :
    ∃ (x₀ : H) (ns : ℕ → ℕ), StrictMono ns ∧
      ∀ y : H, Tendsto (fun j ↦ ⟪x (ns j), y⟫_ℝ) atTop (nhds ⟪x₀, y⟫_ℝ) := by
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range x)
  have hS_sep : TopologicalSpace.IsSeparable (S : Set H) :=
    (Set.countable_range x).isSeparable.span
  let V := S.topologicalClosure
  have hV_sep : SeparableSpace V := hS_sep.closure.separableSpace
  have hV_complete : CompleteSpace V := S.isClosed_topologicalClosure.completeSpace_coe
  let xV : ℕ → V := fun k ↦ ⟨x k, S.le_topologicalClosure (Submodule.subset_span ⟨k, rfl⟩)⟩
  let toW : V → WeakDual ℝ V := fun v ↦ StrongDual.toWeakDual (InnerProductSpace.toDual ℝ V v)
  have hball : ∀ k, toW (xV k) ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ V) R := fun k ↦ by
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    change ‖InnerProductSpace.toDual ℝ V (xV k)‖ ≤ R
    rw [LinearIsometryEquiv.norm_map]
    exact hx k
  obtain ⟨φ₀, -, ns, hns, hφ₀⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ V (0 : StrongDual ℝ V) R) hball
  let v₀ : V := (InnerProductSpace.toDual ℝ V).symm (WeakDual.toStrongDual φ₀)
  refine ⟨(v₀ : H), ns, hns, fun y ↦ ?_⟩
  let py : V := ⟨V.starProjection y, Submodule.starProjection_apply_mem V y⟩
  have h_orth : ∀ k, ⟪x (ns k), y - (py : H)⟫_ℝ = 0 := fun k ↦ by
    change ⟪x (ns k), y - V.starProjection y⟫_ℝ = 0
    exact Submodule.sub_starProjection_mem_orthogonal y (x (ns k)) (xV (ns k)).property
  have h_orth0 : ⟪(v₀ : H), y - (py : H)⟫_ℝ = 0 := by
    change ⟪(v₀ : H), y - V.starProjection y⟫_ℝ = 0
    exact Submodule.sub_starProjection_mem_orthogonal y (v₀ : H) v₀.property
  have hmain :
      Tendsto (fun j ↦ ⟪x (ns j), (py : H)⟫_ℝ) atTop (nhds ⟪(v₀ : H), (py : H)⟫_ℝ) := by
    have heval := (WeakDual.eval_continuous py).continuousAt.tendsto.comp hφ₀
    have h1 : ∀ j, (toW (xV (ns j))) py = ⟪x (ns j), (py : H)⟫_ℝ := fun j ↦ rfl
    have h2 : φ₀ py = ⟪(v₀ : H), (py : H)⟫_ℝ := by
      have happ := congrArg (fun f : StrongDual ℝ V ↦ f py)
        ((InnerProductSpace.toDual ℝ V).apply_symm_apply (WeakDual.toStrongDual φ₀))
      exact happ.symm
    simpa [h2] using heval.congr fun j ↦ h1 j
  have heq : ∀ j, ⟪x (ns j), y⟫_ℝ = ⟪x (ns j), (py : H)⟫_ℝ := fun j ↦ by
    have := inner_add_right (𝕜 := ℝ) (x (ns j)) (py : H) (y - (py : H))
    rw [add_sub_cancel, h_orth j, add_zero] at this; exact this
  have heq0 : ⟪(v₀ : H), y⟫_ℝ = ⟪(v₀ : H), (py : H)⟫_ℝ := by
    have := inner_add_right (𝕜 := ℝ) (v₀ : H) (py : H) (y - (py : H))
    rw [add_sub_cancel, h_orth0, add_zero] at this; exact this
  simpa [heq0] using hmain.congr fun j ↦ (heq j).symm

/-- Minty identification for maximal monotone $(b, B)$: if $\langle u_0 - b(r), w_0 - B(r) \rangle
\ge 0$ for all $r \in L^2(\Omega)$, then $u_0 = b(s_0)$ and $w_0 = B(s_0)$ for
$s_0 = (b + B)^{-1}(u_0 + w_0)$. -/
theorem exists_sLim_of_monotone_pairs {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B) {u₀ w₀ : L2Space Ω}
    (hminty : ∀ r : L2Space Ω, 0 ≤ ⟪u₀ - liftL2Scalar b r, w₀ - liftL2Scalar B r⟫_ℝ) :
    ∃ s₀ : L2Space Ω, u₀ = liftL2Scalar b s₀ ∧ w₀ = liftL2Scalar B s₀ := by
  let σ : ℝ → ℝ := fun r ↦ b r + B r
  have hσ_sub_ge : ∀ r₁ r₂ : ℝ, r₂ ≤ r₁ → r₁ - r₂ ≤ σ r₁ - σ r₂ := fun r₁ r₂ hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hlt
    · simp
    · have hq := hsplit.one_le_diffQuot_b_add_diffQuot_B r₁ r₂
      rw [diffQuot_of_ne b hlt.ne', diffQuot_of_ne B hlt.ne'] at hq
      have hdiv : (σ r₁ - σ r₂) / (r₁ - r₂) =
          (b r₁ - b r₂) / (r₁ - r₂) + (B r₁ - B r₂) / (r₁ - r₂) := by
        dsimp [σ]; ring
      rw [← hdiv, le_div_iff₀ (sub_pos.mpr hlt)] at hq
      linarith
  have hσ_surj : Function.Surjective σ := fun y ↦ by
    let R : ℝ := |y|
    have hBR : y ≤ σ R := by
      have h1 := hσ_sub_ge R 0 (abs_nonneg y)
      dsimp [σ] at h1 ⊢; rw [hsplit.b_zero, hsplit.B_zero] at h1
      linarith [le_abs_self y]
    have hBnR : σ (-R) ≤ y := by
      have h1 := hσ_sub_ge 0 (-R) (by linarith [abs_nonneg y])
      dsimp [σ] at h1 ⊢; rw [hsplit.b_zero, hsplit.B_zero] at h1
      linarith [neg_abs_le y]
    exact Exists.imp (fun _ hr ↦ hr.2) (intermediate_value_Icc (by linarith [abs_nonneg y] : -R ≤ R)
      (hsplit.contDiff_b.continuous.add hsplit.contDiff_B.continuous).continuousOn ⟨hBnR, hBR⟩)
  let eσ : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective σ hsplit.strictMono_add hσ_surj
  have heσ_zero : eσ.symm 0 = 0 := eσ.injective (by
    rw [eσ.apply_symm_apply]; simp [eσ, σ, hsplit.b_zero, hsplit.B_zero])
  have heσ_lip : LipschitzWith 1 eσ.symm := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    rcases le_total (eσ.symm z₂) (eσ.symm z₁) with h | h
    · have hsub := hσ_sub_ge (eσ.symm z₁) (eσ.symm z₂) h
      rw [show σ (eσ.symm z₁) = z₁ from eσ.apply_symm_apply z₁,
        show σ (eσ.symm z₂) = z₂ from eσ.apply_symm_apply z₂] at hsub
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact hsub.trans (le_abs_self _)
    · have hsub := hσ_sub_ge (eσ.symm z₂) (eσ.symm z₁) h
      rw [show σ (eσ.symm z₂) = z₂ from eσ.apply_symm_apply z₂,
        show σ (eσ.symm z₁) = z₁ from eσ.apply_symm_apply z₁] at hsub
      rw [abs_sub_comm (eσ.symm z₁), abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm z₁ z₂]
      exact hsub.trans (le_abs_self _)
  let s₀ : L2Space Ω := liftL2Scalar eσ.symm (u₀ + w₀)
  have hsum_eq : u₀ - liftL2Scalar b s₀ = -(w₀ - liftL2Scalar B s₀) := by
    ext1
    filter_upwards [Lp.coeFn_sub u₀ (liftL2Scalar b s₀),
      Lp.coeFn_neg (w₀ - liftL2Scalar B s₀),
      Lp.coeFn_sub w₀ (liftL2Scalar B s₀),
      Lp.coeFn_add u₀ w₀,
      coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero s₀,
      coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero s₀,
      coeFn_liftL2Scalar_of_lipschitz_zero heσ_lip heσ_zero (u₀ + w₀)]
      with x h1 h2 h3 h4 hb hB hs
    have hσ_app : b (s₀ x) + B (s₀ x) = u₀ x + w₀ x := by
      rw [hs, h4, Pi.add_apply]
      exact eσ.apply_symm_apply (u₀ x + w₀ x)
    rw [h1, Pi.sub_apply, hb, h2, Pi.neg_apply, h3, Pi.sub_apply, hB]
    linarith
  have hnorm_sq : ‖w₀ - liftL2Scalar B s₀‖ ^ 2 ≤ 0 := by
    have hm := hminty s₀
    rw [hsum_eq, inner_neg_left, real_inner_self_eq_norm_sq] at hm
    linarith
  have hw_eq : w₀ = liftL2Scalar B s₀ :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _))))
  have hu_eq : u₀ = liftL2Scalar b s₀ := by
    rw [hw_eq, sub_self, neg_zero, sub_eq_zero] at hsum_eq
    exact hsum_eq
  exact ⟨s₀, hu_eq, hw_eq⟩

section WeightedElliptic

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Lax-Milgram existence and uniqueness for weighted reaction-diffusion variational equations on
$H^1_0(\Omega)$. -/
theorem existsUnique_h10_weighted_elliptic (wtL : L2Space Ω →L[ℝ] L2Space Ω)
    {c : ℝ} (hc : 0 < c) (hwt : ∀ x : L2Space Ω, c * ‖x‖ ^ 2 ≤ ⟪wtL x, x⟫_ℝ)
    (uRhs : L2Space Ω) (FRhs : L2VecSpace Ω) (f : HMinusOneSpace Ω) :
    ∃! u : H10Space Ω, ∀ v : H10Space Ω,
      ⟪wtL (h10Value u), h10Value v⟫_ℝ + ⟪h10Grad u, h10Grad v⟫_ℝ =
        ⟪uRhs, h10Value v⟫_ℝ + ⟪FRhs, h10Grad v⟫_ℝ + f v := by
  let Bform : H10Space Ω →L[ℝ] H10Space Ω →L[ℝ] ℝ := LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪wtL (h10Value u), h10Value v⟫_ℝ + ⟪h10Grad u, h10Grad v⟫_ℝ
          map_add' := fun v₁ v₂ ↦ by simp only [h10Value_add, h10Grad_add, inner_add_right]; ring
          map_smul' := fun r v ↦ by
            simp only [h10Value_smul, h10Grad_smul, inner_smul_right, RingHom.id_apply]; ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v; dsimp; simp only [h10Value_add, h10Grad_add, map_add, inner_add_left]; ring
      map_smul' := fun r u ↦ by
        ext v; dsimp
        simp only [h10Value_smul, h10Grad_smul, map_smul, inner_smul_left, conj_trivial]; ring }
    (‖wtL‖ + 1)
    (fun u v ↦ by
      change |⟪wtL (h10Value u), h10Value v⟫_ℝ + ⟪h10Grad u, h10Grad v⟫_ℝ| ≤
        (‖wtL‖ + 1) * ‖u‖ * ‖v‖
      have h1 : |⟪wtL (h10Value u), h10Value v⟫_ℝ| ≤ (‖wtL‖ * ‖u‖) * ‖v‖ :=
        calc |⟪wtL (h10Value u), h10Value v⟫_ℝ|
            ≤ ‖wtL (h10Value u)‖ * ‖h10Value v‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖wtL‖ * ‖h10Value u‖) * ‖h10Value v‖ :=
              mul_le_mul_of_nonneg_right (wtL.le_opNorm _) (norm_nonneg _)
          _ ≤ (‖wtL‖ * ‖u‖) * ‖v‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_left (norm_h10Value_le u) (norm_nonneg _))
                (norm_h10Value_le v) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have h2 : |⟪h10Grad u, h10Grad v⟫_ℝ| ≤ ‖u‖ * ‖v‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (norm_h10Grad_le u) (norm_h10Grad_le v) (norm_nonneg _) (norm_nonneg _))
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring)))
  have hCoerc : IsCoercive Bform := by
    refine ⟨min c 1, lt_min hc one_pos, fun u ↦ ?_⟩
    change min c 1 * ‖u‖ * ‖u‖ ≤ ⟪wtL (h10Value u), h10Value u⟫_ℝ + ⟪h10Grad u, h10Grad u⟫_ℝ
    rw [real_inner_self_eq_norm_sq, mul_assoc, ← sq, norm_h10_sq_eq]
    have h1 := (mul_le_mul_of_nonneg_right (min_le_left c 1) (sq_nonneg ‖h10Value u‖)).trans
      (hwt (h10Value u))
    have h2 : min c 1 * ‖h10Grad u‖ ^ 2 ≤ ‖h10Grad u‖ ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right (min_le_right c 1) (sq_nonneg ‖h10Grad u‖)
    linarith
  let rhs : HMinusOneSpace Ω := LinearMap.mkContinuous
    { toFun := fun v ↦ ⟪uRhs, h10Value v⟫_ℝ + ⟪FRhs, h10Grad v⟫_ℝ + f v
      map_add' := fun v₁ v₂ ↦ by
        simp only [h10Value_add, h10Grad_add, map_add, inner_add_right]; ring
      map_smul' := fun r v ↦ by
        simp only [h10Value_smul, h10Grad_smul, map_smul, inner_smul_right, RingHom.id_apply]
        ring }
    (‖uRhs‖ + ‖FRhs‖ + ‖f‖)
    (fun v ↦ by
      change |⟪uRhs, h10Value v⟫_ℝ + ⟪FRhs, h10Grad v⟫_ℝ + f v| ≤ (‖uRhs‖ + ‖FRhs‖ + ‖f‖) * ‖v‖
      have h1 : |⟪uRhs, h10Value v⟫_ℝ| ≤ ‖uRhs‖ * ‖v‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (norm_h10Value_le v) (norm_nonneg _))
      have h2 : |⟪FRhs, h10Grad v⟫_ℝ| ≤ ‖FRhs‖ * ‖v‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (norm_h10Grad_le v) (norm_nonneg _))
      exact ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans
        ((add_le_add (add_le_add h1 h2) (f.le_opNorm v)).trans_eq (by ring)))
  exact hCoerc.existsUnique_forall_eq rhs

theorem tendsto_h10Value {ι : Type*} {l : Filter ι} {seq : ι → H10Space Ω} {w : H10Space Ω}
    (h : Tendsto seq l (𝓝 w)) : Tendsto (fun i ↦ h10Value (seq i)) l (𝓝 (h10Value w)) := by
  have h1 := ((h10ValueL (Ω := Ω)).continuous.tendsto w).comp h
  rw [h10ValueL_apply] at h1; exact h1.congr fun i ↦ h10ValueL_apply (seq i)

theorem tendsto_h10Grad {ι : Type*} {l : Filter ι} {seq : ι → H10Space Ω} {w : H10Space Ω}
    (h : Tendsto seq l (𝓝 w)) : Tendsto (fun i ↦ h10Grad (seq i)) l (𝓝 (h10Grad w)) := by
  have h1 := ((h10GradL (Ω := Ω)).continuous.tendsto w).comp h
  rw [h10GradL_apply] at h1; exact h1.congr fun i ↦ h10GradL_apply (seq i)

theorem inner_l2_nonneg_of_ae {u v : L2Space Ω}
    (h : ∀ᵐ x ∂DomainMeasure Ω, 0 ≤ u x * v x) : 0 ≤ ⟪u, v⟫_ℝ := by
  rw [L2.inner_def]; exact integral_nonneg_of_ae (h.mono fun _ hx ↦ by simpa [mul_comm] using hx)

theorem IsPosBoundedWeight.inv {c M : ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : IsPosBoundedWeight Ω c M L) : IsPosBoundedWeight Ω M⁻¹ c⁻¹ (fun x ↦ (L x)⁻¹) where
  c_pos := inv_pos.mpr (hL.c_pos.trans_le hL.c_le_M)
  c_le_M := inv_anti₀ hL.c_pos hL.c_le_M
  aestronglyMeasurable := by
    have hc : Continuous (fun t : ℝ ↦ (max t c)⁻¹) :=
      (continuous_id.max continuous_const).inv₀ fun t ↦ (hL.c_pos.trans_le (le_max_right t c)).ne'
    refine (hc.comp_aestronglyMeasurable hL.aestronglyMeasurable).congr ?_
    filter_upwards [hL.ae_mem_Icc] with x hx; rw [max_eq_left hx.1]
  ae_mem_Icc := hL.ae_mem_Icc.mono fun _ hx ↦
    ⟨inv_anti₀ (hL.c_pos.trans_le hx.1) hx.2, inv_anti₀ hL.c_pos hx.1⟩

theorem IsPosBoundedWeight.mul {c₁ M₁ c₂ M₂ : ℝ} {L₁ L₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsPosBoundedWeight Ω c₁ M₁ L₁) (h₂ : IsPosBoundedWeight Ω c₂ M₂ L₂) :
    IsPosBoundedWeight Ω (c₁ * c₂) (M₁ * M₂) (fun x ↦ L₁ x * L₂ x) where
  c_pos := mul_pos h₁.c_pos h₂.c_pos
  c_le_M := mul_le_mul h₁.c_le_M h₂.c_le_M h₂.c_pos.le (h₁.c_pos.le.trans h₁.c_le_M)
  aestronglyMeasurable := h₁.aestronglyMeasurable.mul h₂.aestronglyMeasurable
  ae_mem_Icc := by
    filter_upwards [h₁.ae_mem_Icc, h₂.ae_mem_Icc] with x hx₁ hx₂
    exact ⟨mul_le_mul hx₁.1 hx₂.1 h₂.c_pos.le (h₁.c_pos.le.trans hx₁.1),
      mul_le_mul hx₁.2 hx₂.2 (h₂.c_pos.le.trans hx₂.1) (h₁.c_pos.le.trans h₁.c_le_M)⟩

theorem mulWeightL2_add {c M : ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : IsPosBoundedWeight Ω c M L) (s₁ s₂ : L2Space Ω) :
    mulWeightL2 L (s₁ + s₂) = mulWeightL2 L s₁ + mulWeightL2 L s₂ := by
  ext1; filter_upwards [coeFn_mulWeightL2 hL (s₁ + s₂), Lp.coeFn_add s₁ s₂,
    coeFn_mulWeightL2 hL s₁, coeFn_mulWeightL2 hL s₂,
    Lp.coeFn_add (mulWeightL2 L s₁) (mulWeightL2 L s₂)] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h5, Pi.add_apply, h3, h4]; ring

theorem mulWeightL2_smul {c M : ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : IsPosBoundedWeight Ω c M L) (r : ℝ) (s : L2Space Ω) :
    mulWeightL2 L (r • s) = r • mulWeightL2 L s := by
  ext1; filter_upwards [coeFn_mulWeightL2 hL (r • s), Lp.coeFn_smul r s,
    coeFn_mulWeightL2 hL s, Lp.coeFn_smul r (mulWeightL2 L s)] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h4, Pi.smul_apply, h3, smul_eq_mul, smul_eq_mul]; ring

/-- Continuous linear $L^2(\Omega)$ multiplication operator induced by a bounded positive weight. -/
noncomputable def mulWeightL2CLM {c M : ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : IsPosBoundedWeight Ω c M L) : L2Space Ω →L[ℝ] L2Space Ω :=
  LinearMap.mkContinuous
    { toFun := mulWeightL2 L, map_add' := mulWeightL2_add hL,
      map_smul' := fun r s ↦ by simpa using mulWeightL2_smul hL r s }
    M (fun s ↦ by simpa [abs_of_pos (hL.c_pos.trans_le hL.c_le_M)] using norm_mulWeightL2_le hL s)

@[simp]
theorem mulWeightL2CLM_apply {c M : ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : IsPosBoundedWeight Ω c M L) (s : L2Space Ω) :
    mulWeightL2CLM hL s = mulWeightL2 L s := by rfl

theorem inner_mulWeightL2_self_ge {c M : ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : IsPosBoundedWeight Ω c M L) (s : L2Space Ω) :
    c * ‖s‖ ^ 2 ≤ ⟪mulWeightL2 L s, s⟫_ℝ := by
  have h0 : 0 ≤ ⟪mulWeightL2 L s - c • s, s⟫_ℝ := by
    apply inner_l2_nonneg_of_ae
    filter_upwards [Lp.coeFn_sub (mulWeightL2 L s) (c • s), coeFn_mulWeightL2 hL s,
      Lp.coeFn_smul c s, hL.ae_mem_Icc] with x hsub hm hsm hx
    rw [hsub, Pi.sub_apply, hm, hsm, Pi.smul_apply, smul_eq_mul,
      show (L x * s x - c * s x) * s x = (L x - c) * s x ^ 2 by ring]
    exact mul_nonneg (sub_nonneg.mpr hx.1) (sq_nonneg _)
  rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq] at h0
  simp only [conj_trivial] at h0; linarith

theorem mulWeightL2_mul {c₁ M₁ c₂ M₂ : ℝ} {L₁ L₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsPosBoundedWeight Ω c₁ M₁ L₁) (h₂ : IsPosBoundedWeight Ω c₂ M₂ L₂) (s : L2Space Ω) :
    mulWeightL2 (fun x ↦ L₁ x * L₂ x) s = mulWeightL2 L₁ (mulWeightL2 L₂ s) := by
  ext1; filter_upwards [coeFn_mulWeightL2 (h₁.mul h₂) s,
    coeFn_mulWeightL2 h₁ (mulWeightL2 L₂ s), coeFn_mulWeightL2 h₂ s] with x h12 h1 h2
  rw [h12, h1, h2, mul_assoc]

theorem mulWeightL2_inv_cancel {c M : ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : IsPosBoundedWeight Ω c M L) (s : L2Space Ω) :
    mulWeightL2 (fun x ↦ (L x)⁻¹) (mulWeightL2 L s) = s := by
  ext1; filter_upwards [coeFn_mulWeightL2 hL.inv (mulWeightL2 L s),
    coeFn_mulWeightL2 hL s, hL.ae_mem_Icc] with x h1 h2 hx
  rw [h1, h2, inv_mul_cancel_left₀ (hL.c_pos.trans_le hx.1).ne']

theorem mulWeightL2_cancel_inv {c M : ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : IsPosBoundedWeight Ω c M L) (s : L2Space Ω) :
    mulWeightL2 L (mulWeightL2 (fun x ↦ (L x)⁻¹) s) = s := by
  ext1; filter_upwards [coeFn_mulWeightL2 hL (mulWeightL2 (fun x ↦ (L x)⁻¹) s),
    coeFn_mulWeightL2 hL.inv s, hL.ae_mem_Icc] with x h1 h2 hx
  rw [h1, h2, mul_inv_cancel_left₀ (hL.c_pos.trans_le hx.1).ne']

end WeightedElliptic

section CoerciveInverse

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private theorem lipschitzWith_of_abs_sub_le {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y, |g x - g y| ≤ C * |x - y|) : LipschitzWith (Real.toNNReal C) g :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal C hC, Real.dist_eq, Real.dist_eq]; exact h x y

private theorem lipschitzWith_of_mono_le {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y, y ≤ x → 0 ≤ g x - g y ∧ g x - g y ≤ C * (x - y)) :
    LipschitzWith (Real.toNNReal C) g :=
  lipschitzWith_of_abs_sub_le hC fun x y ↦ by
    rcases le_total y x with hxy | hxy
    · obtain ⟨h0, hle⟩ := h x y hxy; rwa [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hxy)]
    · obtain ⟨h0, hle⟩ := h y x hxy
      rwa [← abs_neg (g x - g y), neg_sub, abs_of_nonneg h0,
        ← abs_neg (x - y), neg_sub, abs_of_nonneg (sub_nonneg.mpr hxy)]

private theorem lipschitzWith_add_linear {g : ℝ → ℝ} (hg : LipschitzWith 1 g)
    {δ : ℝ} (hδ : 0 ≤ δ) : LipschitzWith (Real.toNNReal (1 + δ)) (fun r ↦ g r + δ * r) :=
  lipschitzWith_of_abs_sub_le (by linarith) fun r₁ r₂ ↦ by
    have h1 := hg.dist_le_mul r₁ r₂
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h1
    calc |(g r₁ + δ * r₁) - (g r₂ + δ * r₂)| = |(g r₁ - g r₂) + δ * (r₁ - r₂)| := by ring_nf
      _ ≤ |g r₁ - g r₂| + |δ * (r₁ - r₂)| := abs_add_le _ _
      _ = |g r₁ - g r₂| + δ * |r₁ - r₂| := by rw [abs_mul, abs_of_nonneg hδ]
      _ ≤ (1 + δ) * |r₁ - r₂| := by linarith

/-- Continuity of the scalar Nemytskii operator `liftL2Scalar g` for Lipschitz $g$ with $g(0)=0$. -/
theorem continuous_liftL2Scalar {g : ℝ → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (hg0 : g 0 = 0) : Continuous (liftL2Scalar (Ω := Ω) g) :=
  (LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
    simpa only [dist_eq_norm] using norm_liftL2Scalar_sub_le hg hg0 s₁ s₂).continuous

/-- Vector Nemytskii composition with a $K$-Lipschitz map is $K$-Lipschitz on $L^2(\Omega)$ over
any bounded domain $\Omega$. -/
theorem norm_liftL2Vec_sub_le {G : ℝ → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hG : LipschitzWith K G) (s₁ s₂ : L2Space Ω) :
    ‖liftL2Vec G s₁ - liftL2Vec G s₂‖ ≤ (K : ℝ) * ‖s₁ - s₂‖ := by
  have hsub : ((liftL2Vec G s₁ - liftL2Vec G s₂ : L2VecSpace Ω) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[DomainMeasure Ω]
      fun x ↦ G (s₁ x) - G (s₂ x) := by
    filter_upwards [Lp.coeFn_sub (liftL2Vec G s₁) (liftL2Vec G s₂),
      coeFn_liftL2Vec_of_lipschitz_bdd hΩ_bdd hG s₁,
      coeFn_liftL2Vec_of_lipschitz_bdd hΩ_bdd hG s₂] with x hx ha hb
    rw [hx, Pi.sub_apply, ha, hb]
  have hdom : ∀ᵐ x ∂DomainMeasure Ω,
      ‖G (s₁ x) - G (s₂ x)‖₊ ≤ K * ‖((s₁ - s₂ : L2Space Ω) : _ → ℝ) x‖₊ := by
    filter_upwards [Lp.coeFn_sub s₁ s₂] with x hx
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mul, coe_nnNorm]
    change ‖G (s₁ x) - G (s₂ x)‖ ≤ (K : ℝ) * ‖((s₁ - s₂ : L2Space Ω) : _ → ℝ) x‖
    rw [hx, Pi.sub_apply, Real.norm_eq_abs, ← dist_eq_norm, ← Real.dist_eq]
    exact hG.dist_le_mul (s₁ x) (s₂ x)
  have hmeas : AEStronglyMeasurable (fun x ↦ G (s₁ x) - G (s₂ x)) (DomainMeasure Ω) :=
    (hG.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable s₁)).sub
      (hG.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable s₂))
  have heLp : eLpNorm (liftL2Vec G s₁ - liftL2Vec G s₂) 2 (DomainMeasure Ω) ≤
      K • eLpNorm (s₁ - s₂) 2 (DomainMeasure Ω) :=
    eLpNorm_congr_ae hsub ▸ eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hmeas hdom 2
  rw [Lp.norm_def, Lp.norm_def]; rw [ENNReal.smul_def, smul_eq_mul] at heLp
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _))
    heLp).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.coe_toReal])

/-- Continuity of the vector Nemytskii operator `liftL2Vec G` on bounded domains for Lipschitz
$G$. -/
theorem continuous_liftL2Vec {G : ℝ → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hG : LipschitzWith K G) :
    Continuous (liftL2Vec (Ω := Ω) G) :=
  (LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
    simpa only [dist_eq_norm] using norm_liftL2Vec_sub_le hΩ_bdd hG s₁ s₂).continuous

/-- Strict monotonicity of $B$ makes the scalar Nemytskii lift $s \mapsto B \circ s$ injective on
$L^2(\Omega)$. -/
theorem eq_of_liftL2Scalar_B_eq {ω : EReal} {Φ b B : ℝ → ℝ}
    (hsplit : IsSplittingPair ω Φ b B) (hB_mono : StrictMono B) {s₁ s₂ : L2Space Ω}
    (hEq : liftL2Scalar B s₁ = liftL2Scalar B s₂) : s₁ = s₂ := by
  ext1; have h12 : (liftL2Scalar B s₁ : _ → ℝ) =ᵐ[DomainMeasure Ω] liftL2Scalar B s₂ := by rw [hEq]
  filter_upwards [coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero s₁,
    coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero s₂, h12]
    with x hx1 hx2 hx12
  exact hB_mono.injective (hx1.symm.trans (hx12.trans hx2))

private theorem abs_B_le_abs_BPert {ω : EReal} {Φ b B : ℝ → ℝ}
    (hsplit : IsSplittingPair ω Φ b B) {δ : ℝ} (hδ : 0 ≤ δ) (r : ℝ) : |B r| ≤ |B r + δ * r| := by
  rcases le_or_gt 0 r with hr | hr
  · have hBr : 0 ≤ B r := hsplit.B_zero ▸ hsplit.monotone_B hr
    rw [abs_of_nonneg hBr, abs_of_nonneg (add_nonneg hBr (mul_nonneg hδ hr))]
    linarith [mul_nonneg hδ hr]
  · have hBr : B r ≤ 0 := hsplit.B_zero ▸ hsplit.monotone_B hr.le
    rw [abs_of_nonpos hBr, abs_of_nonpos (add_nonpos hBr (mul_nonpos_of_nonneg_of_nonpos hδ hr.le))]
    linarith [mul_nonpos_of_nonneg_of_nonpos hδ hr.le]

private theorem surjective_BPert {ω : EReal} {Φ b B : ℝ → ℝ}
    (hsplit : IsSplittingPair ω Φ b B) (hcoerc : IsLinearlyCoercive B)
    {δ : ℝ} (hδ : 0 ≤ δ) : Function.Surjective (fun r ↦ B r + δ * r) := fun y ↦ by
  obtain ⟨c_B, hc_B, C_B, hC_B, hB_lb⟩ := (isLinearlyCoercive_iff B).mp hcoerc
  let R : ℝ := (|y| + C_B + 1) / c_B
  have hR_pos : 0 < R := div_pos (by positivity) hc_B
  have hcR : c_B * R - C_B = |y| + 1 := by dsimp [R]; field_simp; ring
  have hBR_ge : y ≤ B R + δ * R := by
    have h1 := hB_lb R
    rw [abs_of_pos hR_pos, abs_of_nonneg (hsplit.B_zero ▸ hsplit.monotone_B hR_pos.le), hcR] at h1
    linarith [le_abs_self y, mul_nonneg hδ hR_pos.le]
  have hBnR_le : B (-R) + δ * (-R) ≤ y := by
    have h1 := hB_lb (-R)
    rw [abs_neg, abs_of_pos hR_pos,
      abs_of_nonpos (hsplit.B_zero ▸ hsplit.monotone_B (by linarith)), hcR] at h1
    linarith [neg_abs_le y, mul_nonpos_of_nonneg_of_nonpos hδ (by linarith : -R ≤ 0)]
  exact Exists.imp (fun _ hr ↦ hr.2) (intermediate_value_Icc (by linarith : -R ≤ R)
    (hsplit.contDiff_B.continuous.add (continuous_const.mul continuous_id)).continuousOn
    ⟨hBnR_le, hBR_ge⟩)

private theorem strictMono_BPert_of_strictMono {B : ℝ → ℝ} (hB_mono : StrictMono B)
    {δ : ℝ} (hδ : 0 ≤ δ) : StrictMono (fun r ↦ B r + δ * r) :=
  fun _ _ hr ↦ by linarith [hB_mono hr, mul_le_mul_of_nonneg_left hr.le hδ]

private theorem strictMono_BPert_of_pos {ω : EReal} {Φ b B : ℝ → ℝ}
    (hsplit : IsSplittingPair ω Φ b B) {δ : ℝ} (hδ : 0 < δ) :
    StrictMono (fun r ↦ B r + δ * r) :=
  fun _ _ hr ↦ by linarith [hsplit.monotone_B hr.le, mul_lt_mul_of_pos_left hr hδ]

private noncomputable def bPertOrderIso {ω : EReal} {Φ b B : ℝ → ℝ}
    (hsplit : IsSplittingPair ω Φ b B) (hcoerc : IsLinearlyCoercive B)
    {δ : ℝ} (hδ : 0 ≤ δ) (hmono : StrictMono (fun r ↦ B r + δ * r)) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun r ↦ B r + δ * r) hmono (surjective_BPert hsplit hcoerc hδ)

private theorem bPertOrderIso_apply {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    (hcoerc : IsLinearlyCoercive B) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmono : StrictMono (fun r ↦ B r + δ * r)) (r : ℝ) :
    bPertOrderIso hsplit hcoerc hδ hmono r = B r + δ * r := rfl

private theorem continuous_bPertOrderIso_symm {ω : EReal} {Φ b B : ℝ → ℝ}
    (hsplit : IsSplittingPair ω Φ b B) (hcoerc : IsLinearlyCoercive B)
    {δ : ℝ} (hδ : 0 ≤ δ) (hmono : StrictMono (fun r ↦ B r + δ * r)) :
    Continuous (bPertOrderIso hsplit hcoerc hδ hmono).symm :=
  (bPertOrderIso hsplit hcoerc hδ hmono).toHomeomorph.symm.continuous

private theorem abs_bPertOrderIso_symm_le {ω : EReal} {Φ b B : ℝ → ℝ}
    (hsplit : IsSplittingPair ω Φ b B) {c_B C_B : ℝ} (hc_B : 0 < c_B)
    (hB_lb : ∀ r : ℝ, c_B * |r| - C_B ≤ |B r|) (hcoerc : IsLinearlyCoercive B)
    {δ : ℝ} (hδ : 0 ≤ δ) (hmono : StrictMono (fun r ↦ B r + δ * r)) (y : ℝ) :
    |(bPertOrderIso hsplit hcoerc hδ hmono).symm y| ≤ (|y| + C_B) / c_B := by
  let r := (bPertOrderIso hsplit hcoerc hδ hmono).symm y
  have hy : B r + δ * r = y := (bPertOrderIso hsplit hcoerc hδ hmono).apply_symm_apply y
  have h1 := (hB_lb r).trans ((abs_B_le_abs_BPert hsplit hδ r).trans_eq (by rw [hy]))
  rw [le_div_iff₀ hc_B]; linarith

private theorem memLp_bPertOrderIso_symm {ω : EReal} {Φ b B : ℝ → ℝ}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsplit : IsSplittingPair ω Φ b B) (hcoerc : IsLinearlyCoercive B)
    {δ : ℝ} (hδ : 0 ≤ δ) (hmono : StrictMono (fun r ↦ B r + δ * r)) (y : L2Space Ω) :
    MemLp (fun x ↦ (bPertOrderIso hsplit hcoerc hδ hmono).symm (y x)) 2 (DomainMeasure Ω) := by
  have : IsFiniteMeasure (DomainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_bdd
  obtain ⟨c_B, hc_B, C_B, _, hB_lb⟩ := (isLinearlyCoercive_iff B).mp hcoerc
  have hdom : MemLp (fun x ↦ (|y x| + C_B) / c_B) 2 (DomainMeasure Ω) := by
    refine (((Lp.memLp y).norm.const_mul c_B⁻¹).add (memLp_const (C_B / c_B))).congr_norm
      ((((continuous_abs.comp continuous_id).add continuous_const).div_const c_B)
        |>.comp_aestronglyMeasurable (Lp.aestronglyMeasurable y)) ?_
    filter_upwards with x; simp only [Pi.add_apply, Real.norm_eq_abs]; congr 1; ring
  refine MemLp.of_le_mul hdom
    ((continuous_bPertOrderIso_symm hsplit hcoerc hδ hmono).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable y)) (c := 1) ?_
  filter_upwards with x; rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (abs_bPertOrderIso_symm_le hsplit hc_B hB_lb hcoerc hδ hmono (y x)).trans (le_abs_self _)

private theorem tendsto_liftL2Scalar_bPertOrderIso_symm {ω : EReal} {Φ b B : ℝ → ℝ}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsplit : IsSplittingPair ω Φ b B) (hB_mono : StrictMono B) (hcoerc : IsLinearlyCoercive B)
    {δ : ℕ → ℝ} (hδ : ∀ k, 0 ≤ δ k) (hδ0 : Tendsto δ atTop (𝓝 0))
    {y : ℕ → L2Space Ω} {y₀ : L2Space Ω} (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun k ↦ liftL2Scalar
        (bPertOrderIso hsplit hcoerc (hδ k) (strictMono_BPert_of_strictMono hB_mono (hδ k))).symm
        (y k)) atTop
      (𝓝 (liftL2Scalar
        (bPertOrderIso hsplit hcoerc le_rfl (strictMono_BPert_of_strictMono hB_mono le_rfl)).symm
        y₀)) := by
  have : IsFiniteMeasure (DomainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_bdd
  obtain ⟨c_B, hc_B, C_B, _, hB_lb⟩ := (isLinearlyCoercive_iff B).mp hcoerc
  let hmono := fun k ↦ strictMono_BPert_of_strictMono hB_mono (hδ k)
  let hmono0 := strictMono_BPert_of_strictMono hB_mono le_rfl
  let sSeq : ℕ → L2Space Ω :=
    fun k ↦ liftL2Scalar (bPertOrderIso hsplit hcoerc (hδ k) (hmono k)).symm (y k)
  let s₀ : L2Space Ω := liftL2Scalar (bPertOrderIso hsplit hcoerc le_rfl hmono0).symm y₀
  let G0 : ℝ → ℝ := fun t ↦ c_B⁻¹ * |t|
  have hG0_lip : LipschitzWith (Real.toNNReal c_B⁻¹) G0 :=
    lipschitzWith_of_abs_sub_le (inv_nonneg.mpr hc_B.le) fun t₁ t₂ ↦ by
      rw [show G0 t₁ - G0 t₂ = c_B⁻¹ * (|t₁| - |t₂|) by dsimp [G0]; ring,
        abs_mul, abs_of_pos (inv_pos.mpr hc_B)]
      exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub t₁ t₂) (inv_nonneg.mpr hc_B.le)
  have hG0_zero : G0 0 = 0 := by simp [G0]
  let gLp : L2Space Ω → L2Space Ω :=
    fun v ↦ liftL2Scalar G0 v + Lp.const 2 (DomainMeasure Ω) (C_B / c_B)
  have hgLp_tendsto : Tendsto (fun k ↦ gLp (y k)) atTop (𝓝 (gLp y₀)) :=
    (((continuous_liftL2Scalar hG0_lip hG0_zero).tendsto y₀).comp hy).add tendsto_const_nhds
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, hms, hae⟩ := (tendstoInMeasure_of_tendsto_Lp (hy.comp hns)).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  let idx : ℕ → ℕ := fun n ↦ ns (ms n)
  have hidx : Tendsto idx atTop atTop := hns.comp hms.tendsto_atTop
  have hvitali := (tendstoInMeasure_iff_tendsto_Lp one_le_two ENNReal.ofNat_ne_top
    (fun n ↦ Lp.memLp (gLp (y (idx n)))) (Lp.memLp (gLp y₀))).mpr
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp (hgLp_tendsto.comp hidx))
  have hs_ae (k : ℕ) := coeFn_liftL2Scalar_of_memLp
    (memLp_bPertOrderIso_symm hΩ_bdd hsplit hcoerc (hδ k) (hmono k) (y k))
  have hs0_ae := coeFn_liftL2Scalar_of_memLp
    (memLp_bPertOrderIso_symm hΩ_bdd hsplit hcoerc le_rfl hmono0 y₀)
  have hg_ae (v : L2Space Ω) : (gLp v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
      fun x ↦ (|v x| + C_B) / c_B := by
    filter_upwards [Lp.coeFn_add (liftL2Scalar G0 v) (Lp.const 2 (DomainMeasure Ω) (C_B / c_B)),
      coeFn_liftL2Scalar_of_lipschitz_zero hG0_lip hG0_zero v,
      Lp.coeFn_const 2 (DomainMeasure Ω) (C_B / c_B)] with x hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2]; dsimp [G0]; ring
  have hdom_enn (n : ℕ) : (fun x ↦ ‖sSeq (idx n) x‖ₑ) ≤ᵐ[DomainMeasure Ω]
      fun x ↦ ‖gLp (y (idx n)) x‖ₑ := by
    filter_upwards [hs_ae (idx n), hg_ae (y (idx n))] with x hsx hgx
    rw [← ofReal_norm, ← ofReal_norm]; apply ENNReal.ofReal_le_ofReal
    rw [hsx, hgx, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (abs_bPertOrderIso_symm_le hsplit hc_B hB_lb hcoerc (hδ (idx n)) (hmono (idx n))
      (y (idx n) x)).trans (le_abs_self _)
  have hui := hvitali.2.1.ae_mono (fun n ↦ (Lp.memLp (sSeq (idx n))).aestronglyMeasurable) hdom_enn
  have hut := hvitali.2.2.ae_mono (fun n ↦ (Lp.memLp (sSeq (idx n))).aestronglyMeasurable) hdom_enn
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  apply tendsto_Lp_of_tendsto_ae one_le_two ENNReal.ofNat_ne_top
    (fun n ↦ (Lp.memLp (sSeq (idx n))).aestronglyMeasurable) (Lp.memLp s₀) hui hut
  filter_upwards [hae, ae_all_iff.mpr (fun n ↦ hs_ae (idx n)), hs0_ae] with x hyx hsx hs0x
  rw [hs0x]
  let r : ℕ → ℝ :=
    fun n ↦ (bPertOrderIso hsplit hcoerc (hδ (idx n)) (hmono (idx n))).symm (y (idx n) x)
  have hδr : Tendsto (fun n ↦ δ (idx n) * r n) atTop (𝓝 0) := by
    have hcontG : Continuous (fun t : ℝ ↦ (|t| + C_B) / c_B) :=
      (continuous_abs.add continuous_const).div_const c_B
    have hmaj := (hδ0.comp hidx).mul ((hcontG.tendsto (y₀ x)).comp hyx)
    rw [zero_mul] at hmaj
    refine squeeze_zero_norm (fun n ↦ ?_) hmaj
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hδ (idx n))]
    exact mul_le_mul_of_nonneg_left
      (abs_bPertOrderIso_symm_le hsplit hc_B hB_lb hcoerc (hδ (idx n)) (hmono (idx n))
        (y (idx n) x))
      (hδ (idx n))
  have hBr : Tendsto (fun n ↦ B (r n)) atTop (𝓝 (y₀ x)) := by
    have hEq (n : ℕ) : B (r n) = y (idx n) x - δ (idx n) * r n := by
      have h :=
        (bPertOrderIso hsplit hcoerc (hδ (idx n)) (hmono (idx n))).apply_symm_apply (y (idx n) x)
      rw [bPertOrderIso_apply] at h; linarith
    simpa [sub_zero, hEq] using hyx.sub hδr
  refine (((continuous_bPertOrderIso_symm hsplit hcoerc le_rfl hmono0).tendsto
    (y₀ x)).comp hBr).congr fun n ↦ ?_
  have h := (bPertOrderIso hsplit hcoerc le_rfl hmono0).symm_apply_apply (r n)
  rw [bPertOrderIso_apply, zero_mul, add_zero] at h; exact h.trans (hsx n).symm

private theorem liftL2Scalar_B_bPertOrderIso_symm {ω : EReal} {Φ b B : ℝ → ℝ}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsplit : IsSplittingPair ω Φ b B) (hB_mono : StrictMono B) (hcoerc : IsLinearlyCoercive B)
    (w : L2Space Ω) :
    liftL2Scalar B (liftL2Scalar
      (bPertOrderIso hsplit hcoerc le_rfl (strictMono_BPert_of_strictMono hB_mono le_rfl)).symm w) =
      w := by
  let hmono0 := strictMono_BPert_of_strictMono hB_mono le_rfl
  ext1; filter_upwards [coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero _,
    coeFn_liftL2Scalar_of_memLp
      (memLp_bPertOrderIso_symm hΩ_bdd hsplit hcoerc le_rfl hmono0 w)] with x hx1 hx2
  have h := (bPertOrderIso hsplit hcoerc le_rfl hmono0).apply_symm_apply (w x)
  rw [bPertOrderIso_apply, zero_mul, add_zero] at h; rw [hx1, hx2, h]

private theorem liftL2Scalar_bPertOrderIso_symm_BPert {ω : EReal} {Φ b B : ℝ → ℝ}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsplit : IsSplittingPair ω Φ b B) (hB_mono : StrictMono B) (hcoerc : IsLinearlyCoercive B)
    {δ : ℝ} (hδ : 0 ≤ δ) (s : L2Space Ω) :
    liftL2Scalar
      (bPertOrderIso hsplit hcoerc hδ (strictMono_BPert_of_strictMono hB_mono hδ)).symm
      (liftL2Scalar (fun r ↦ B r + δ * r) s) = s := by
  let hmono := strictMono_BPert_of_strictMono hB_mono hδ
  ext1; filter_upwards [coeFn_liftL2Scalar_of_memLp
      (memLp_bPertOrderIso_symm hΩ_bdd hsplit hcoerc hδ hmono _),
    coeFn_liftL2Scalar_of_lipschitz_zero (lipschitzWith_add_linear hsplit.lipschitzWith_B hδ)
      (by simp [hsplit.B_zero]) s] with x hx1 hx2
  rw [hx1, hx2]; exact (bPertOrderIso hsplit hcoerc hδ hmono).symm_apply_apply (s x)

/-- Under linear coercivity and strict monotonicity of $B$, if $B \circ s_k \to w$ strongly in
$L^2(\Omega)$ over a bounded domain $\Omega$, then $s_k$ converges strongly in $L^2(\Omega)$ to a
preimage $s_{\lim}$ satisfying $B \circ s_{\lim} = w$. -/
theorem tendsto_of_tendsto_liftL2Scalar_B {ω : EReal} {Φ b B : ℝ → ℝ}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsplit : IsSplittingPair ω Φ b B) (hB_mono : StrictMono B) (hcoerc : IsLinearlyCoercive B)
    {sSeq : ℕ → L2Space Ω} {w : L2Space Ω}
    (hw : Tendsto (fun k ↦ liftL2Scalar B (sSeq k)) atTop (𝓝 w)) :
    ∃ sLim : L2Space Ω, liftL2Scalar B sLim = w ∧ Tendsto sSeq atTop (𝓝 sLim) := by
  refine ⟨liftL2Scalar
    (bPertOrderIso hsplit hcoerc le_rfl (strictMono_BPert_of_strictMono hB_mono le_rfl)).symm w,
    liftL2Scalar_B_bPertOrderIso_symm hΩ_bdd hsplit hB_mono hcoerc w, ?_⟩
  refine (tendsto_liftL2Scalar_bPertOrderIso_symm hΩ_bdd hsplit hB_mono hcoerc
    (δ := fun _ ↦ 0) (fun _ ↦ le_rfl) tendsto_const_nhds hw).congr fun k ↦ ?_
  simpa [zero_mul, add_zero] using
    liftL2Scalar_bPertOrderIso_symm_BPert hΩ_bdd hsplit hB_mono hcoerc le_rfl (sSeq k)

end CoerciveInverse

section FrozenAdvection

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Weak formulation of the frozen-advection subproblem** (`eq:fixed-point-argument`,
`main.tex:2343-2348`). -/
def IsFrozenAdvectionSolution (b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (f : HMinusOneSpace Ω) (uPrev : L2Space Ω) (τ : ℝ) (s : L2Space Ω) (z : ZSpace Ω) : Prop :=
  (∀ φ : H10Space Ω,
    ⟪(1 / τ : ℝ) • (zU z - uPrev), h10Value φ⟫_ℝ + ⟪h10Grad (zW z), h10Grad φ⟫_ℝ =
      ⟪liftL2Vec (fun r ↦ F (b r)) s, h10Grad φ⟫_ℝ + f φ) ∧
  (∀ ϕ : L2Space Ω, ⟪zU z, ϕ⟫_ℝ = ⟪liftL2Scalar b (zS z), ϕ⟫_ℝ) ∧
  (∀ ψ : L2Space Ω, ⟪h10Value (zW z), ψ⟫_ℝ = ⟪liftL2Scalar B (zS z), ψ⟫_ℝ)

theorem isFrozenAdvectionSolution_iff (b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (f : HMinusOneSpace Ω) (uPrev : L2Space Ω) (τ : ℝ) (s : L2Space Ω) (z : ZSpace Ω) :
    IsFrozenAdvectionSolution b B F f uPrev τ s z ↔
      (∀ φ : H10Space Ω,
        ⟪(1 / τ : ℝ) • (zU z - uPrev), h10Value φ⟫_ℝ + ⟪h10Grad (zW z), h10Grad φ⟫_ℝ =
          ⟪liftL2Vec (fun r ↦ F (b r)) s, h10Grad φ⟫_ℝ + f φ) ∧
      (∀ ϕ : L2Space Ω, ⟪zU z, ϕ⟫_ℝ = ⟪liftL2Scalar b (zS z), ϕ⟫_ℝ) ∧
      (∀ ψ : L2Space Ω, ⟪h10Value (zW z), ψ⟫_ℝ = ⟪liftL2Scalar B (zS z), ψ⟫_ℝ) := by
  unfold IsFrozenAdvectionSolution; rfl

/-- Fixed-point characterization: $z \in \mathcal{Z}$ solves `prob:time-disc` iff $z$ solves the
frozen-advection subproblem at $s = z_S$. -/
theorem isTimeDiscreteWeakSolution_iff_isFrozenAdvectionSolution
    (b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (f : HMinusOneSpace Ω) (uPrev : L2Space Ω) (τ : ℝ) (z : ZSpace Ω) :
    IsTimeDiscreteWeakSolution b B F f uPrev τ z ↔
      IsFrozenAdvectionSolution b B F f uPrev τ (zS z) z := by
  rw [isTimeDiscreteWeakSolution_iff, isFrozenAdvectionSolution_iff]

theorem IsFrozenAdvectionSolution.zU_eq {b B : ℝ → ℝ} {F : ℝ → EuclideanSpace ℝ (Fin d)}
    {f : HMinusOneSpace Ω} {uPrev : L2Space Ω} {τ : ℝ} {s : L2Space Ω} {z : ZSpace Ω}
    (hz : IsFrozenAdvectionSolution b B F f uPrev τ s z) : zU z = liftL2Scalar b (zS z) :=
  ext_inner_right ℝ hz.2.1

theorem IsFrozenAdvectionSolution.zW_value_eq {b B : ℝ → ℝ} {F : ℝ → EuclideanSpace ℝ (Fin d)}
    {f : HMinusOneSpace Ω} {uPrev : L2Space Ω} {τ : ℝ} {s : L2Space Ω} {z : ZSpace Ω}
    (hz : IsFrozenAdvectionSolution b B F f uPrev τ s z) :
    h10Value (zW z) = liftL2Scalar B (zS z) :=
  ext_inner_right ℝ hz.2.2

/-- First variational identity of `IsFrozenAdvectionSolution` multiplied through by $\tau \ne 0$,
matching `eq:fixed-point-argument` (`main.tex:2345`). -/
theorem IsFrozenAdvectionSolution.first_eq_mul_tau {b B : ℝ → ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {f : HMinusOneSpace Ω} {uPrev : L2Space Ω}
    {τ : ℝ} (hτ : τ ≠ 0) {s : L2Space Ω} {z : ZSpace Ω}
    (hz : IsFrozenAdvectionSolution b B F f uPrev τ s z) (φ : H10Space Ω) :
    ⟪zU z - uPrev, h10Value φ⟫_ℝ + τ * ⟪h10Grad (zW z), h10Grad φ⟫_ℝ =
      τ * ⟪liftL2Vec (fun r ↦ F (b r)) s, h10Grad φ⟫_ℝ + τ * f φ := by
  have h1 := congrArg (τ * ·) (hz.1 φ)
  change τ * (⟪(1 / τ : ℝ) • (zU z - uPrev), h10Value φ⟫_ℝ + ⟪h10Grad (zW z), h10Grad φ⟫_ℝ) =
    τ * (⟪liftL2Vec (fun r ↦ F (b r)) s, h10Grad φ⟫_ℝ + f φ) at h1
  rw [inner_smul_left] at h1; simp only [conj_trivial] at h1
  calc ⟪zU z - uPrev, h10Value φ⟫_ℝ + τ * ⟪h10Grad (zW z), h10Grad φ⟫_ℝ
      = τ * ((1 / τ) * ⟪zU z - uPrev, h10Value φ⟫_ℝ + ⟪h10Grad (zW z), h10Grad φ⟫_ℝ) := by
          rw [mul_add, ← mul_assoc, mul_one_div_cancel hτ, one_mul]
    _ = τ * ⟪liftL2Vec (fun r ↦ F (b r)) s, h10Grad φ⟫_ℝ + τ * f φ := by rw [h1, mul_add]

theorem sub_mul_sub_nonneg_of_monotone {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Monotone g₁) (hg₂ : Monotone g₂) (r₁ r₂ : ℝ) :
    0 ≤ (g₁ r₁ - g₁ r₂) * (g₂ r₁ - g₂ r₂) := by
  rcases le_total r₂ r₁ with h | h
  · exact mul_nonneg (sub_nonneg.mpr (hg₁ h)) (sub_nonneg.mpr (hg₂ h))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hg₁ h)) (sub_nonpos.mpr (hg₂ h))

/-- Monotonicity of $(b, B)$ makes $\langle b(s_1) - b(s_2), B(s_1) - B(s_2) \rangle \ge 0$ in
$L^2(\Omega)$. -/
theorem inner_liftL2Scalar_sub_nonneg {ω : EReal} {Φ b B : ℝ → ℝ}
    (hsplit : IsSplittingPair ω Φ b B) (s₁ s₂ : L2Space Ω) :
    0 ≤ ⟪liftL2Scalar b s₁ - liftL2Scalar b s₂, liftL2Scalar B s₁ - liftL2Scalar B s₂⟫_ℝ := by
  apply inner_l2_nonneg_of_ae
  filter_upwards [Lp.coeFn_sub (liftL2Scalar b s₁) (liftL2Scalar b s₂),
    Lp.coeFn_sub (liftL2Scalar B s₁) (liftL2Scalar B s₂),
    coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero s₁,
    coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero s₂,
    coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero s₁,
    coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero s₂]
    with x hsub_b hsub_B hb1 hb2 hB1 hB2
  rw [hsub_b, hsub_B, Pi.sub_apply, Pi.sub_apply, hb1, hb2, hB1, hB2]
  exact sub_mul_sub_nonneg_of_monotone hsplit.monotone_b hsplit.monotone_B (s₁ x) (s₂ x)

/-- $L^2(\Omega)$ coupling bound $\|\bm{F}(b(s_1)) - \bm{F}(b(s_2))\|_{L^2}^2 \le L_F \langle
b(s_1) - b(s_2), B(s_1) - B(s_2) \rangle$ (`main.tex:2353`). -/
theorem norm_liftL2Vec_comp_b_sub_sq_le
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {L_F : ℝ} (hF : IsAdvectionFlux ω Φ b B F L_F)
    (s₁ s₂ : L2Space Ω) :
    ‖liftL2Vec (fun r ↦ F (b r)) s₁ - liftL2Vec (fun r ↦ F (b r)) s₂‖ ^ 2 ≤
      L_F * ⟪liftL2Scalar b s₁ - liftL2Scalar b s₂, liftL2Scalar B s₁ - liftL2Scalar B s₂⟫_ℝ := by
  let ΔF := liftL2Vec (fun r ↦ F (b r)) s₁ - liftL2Vec (fun r ↦ F (b r)) s₂
  let Δb := liftL2Scalar b s₁ - liftL2Scalar b s₂
  let ΔB := liftL2Scalar B s₁ - liftL2Scalar B s₂
  have hlipF := hF.lipschitzWith_comp_b hsplit
  have hmr : L_F * ⟪Δb, ΔB⟫_ℝ = ⟪L_F • Δb, ΔB⟫_ℝ := by rw [inner_smul_left]; simp
  change ‖ΔF‖ ^ 2 ≤ L_F * ⟪Δb, ΔB⟫_ℝ
  rw [← real_inner_self_eq_norm_sq, hmr, L2.inner_def, L2.inner_def]
  refine integral_mono_ae (L2.integrable_inner ΔF ΔF) (L2.integrable_inner (L_F • Δb) ΔB) ?_
  filter_upwards [Lp.coeFn_sub (liftL2Vec (fun r ↦ F (b r)) s₁) (liftL2Vec (fun r ↦ F (b r)) s₂),
    coeFn_liftL2Vec_of_lipschitz_bdd hΩ_bdd hlipF s₁,
    coeFn_liftL2Vec_of_lipschitz_bdd hΩ_bdd hlipF s₂,
    Lp.coeFn_smul L_F Δb, Lp.coeFn_sub (liftL2Scalar b s₁) (liftL2Scalar b s₂),
    Lp.coeFn_sub (liftL2Scalar B s₁) (liftL2Scalar B s₂),
    coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero s₁,
    coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero s₂,
    coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero s₁,
    coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero s₂]
    with x hsubF hF1 hF2 hsm hsub_b hsub_B hb1 hb2 hB1 hB2
  rw [real_inner_self_eq_norm_sq, hsubF, Pi.sub_apply, hF1, hF2]
  change ‖F (b (s₁ x)) - F (b (s₂ x))‖ ^ 2 ≤ ΔB x * (L_F • Δb) x
  rw [hsm, Pi.smul_apply, smul_eq_mul, hsub_b, hsub_B, Pi.sub_apply, Pi.sub_apply,
    hb1, hb2, hB1, hB2]
  have hprod := sub_mul_sub_nonneg_of_monotone hsplit.monotone_b hsplit.monotone_B (s₁ x) (s₂ x)
  exact (hF.norm_comp_b_sub_sq_le (s₁ x) (s₂ x)).trans_eq
    (by rw [mul_assoc, ← abs_mul, abs_of_nonneg hprod]; ring)

/-- Contraction estimate for two frozen-advection solutions on $\Omega$. -/
theorem frozenAdvection_contraction_ineq
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {L_F : ℝ} (hF : IsAdvectionFlux ω Φ b B F L_F)
    {f : HMinusOneSpace Ω} {uPrev : L2Space Ω} {τ : ℝ} (hτ : 0 < τ)
    {s₁ s₂ : L2Space Ω} {z₁ z₂ : ZSpace Ω}
    (hz₁ : IsFrozenAdvectionSolution b B F f uPrev τ s₁ z₁)
    (hz₂ : IsFrozenAdvectionSolution b B F f uPrev τ s₂ z₂) :
    ⟪liftL2Scalar b (zS z₁) - liftL2Scalar b (zS z₂),
        liftL2Scalar B (zS z₁) - liftL2Scalar B (zS z₂)⟫_ℝ +
        (τ / 2) * ‖h10Grad (zW z₁ - zW z₂)‖ ^ 2 ≤
      (τ * L_F / 2) * ⟪liftL2Scalar b s₁ - liftL2Scalar b s₂,
        liftL2Scalar B s₁ - liftL2Scalar B s₂⟫_ℝ := by
  let φ := zW z₁ - zW z₂
  let ΔF := liftL2Vec (fun r ↦ F (b r)) s₁ - liftL2Vec (fun r ↦ F (b r)) s₂
  have heq1 := hz₁.first_eq_mul_tau hτ.ne' φ; have heq2 := hz₂.first_eq_mul_tau hτ.ne' φ
  have hdiff : ⟪zU z₁ - zU z₂, h10Value φ⟫_ℝ + τ * ‖h10Grad φ‖ ^ 2 = τ * ⟪ΔF, h10Grad φ⟫_ℝ := by
    have h1 : ⟪zU z₁ - uPrev, h10Value φ⟫_ℝ - ⟪zU z₂ - uPrev, h10Value φ⟫_ℝ =
        ⟪zU z₁ - zU z₂, h10Value φ⟫_ℝ := by rw [← inner_sub_left, sub_sub_sub_cancel_right]
    have h2 : ⟪h10Grad (zW z₁), h10Grad φ⟫_ℝ - ⟪h10Grad (zW z₂), h10Grad φ⟫_ℝ =
        ‖h10Grad φ‖ ^ 2 := by rw [← inner_sub_left, ← h10Grad_sub, real_inner_self_eq_norm_sq]
    have h3 : ⟪liftL2Vec (fun r ↦ F (b r)) s₁, h10Grad φ⟫_ℝ -
        ⟪liftL2Vec (fun r ↦ F (b r)) s₂, h10Grad φ⟫_ℝ = ⟪ΔF, h10Grad φ⟫_ℝ :=
      (inner_sub_left _ _ _).symm
    nlinarith
  have hyoung : ⟪ΔF, h10Grad φ⟫_ℝ ≤ (1 / 2) * ‖ΔF‖ ^ 2 + (1 / 2) * ‖h10Grad φ‖ ^ 2 := by
    linarith [real_inner_le_norm ΔF (h10Grad φ), sq_nonneg (‖ΔF‖ - ‖h10Grad φ‖)]
  have htau_young := mul_le_mul_of_nonneg_left hyoung hτ.le
  have htau_F := mul_le_mul_of_nonneg_left (norm_liftL2Vec_comp_b_sub_sq_le hΩ_bdd hsplit hF s₁ s₂)
    (by positivity : (0 : ℝ) ≤ τ / 2)
  rw [hz₁.zU_eq, hz₂.zU_eq, show h10Value φ = liftL2Scalar B (zS z₁) - liftL2Scalar B (zS z₂) by
    rw [h10Value_sub, hz₁.zW_value_eq, hz₂.zW_value_eq]] at hdiff
  linarith

/-- Half-factor contraction (`main.tex:2358`) when $\tau L_F \le 1$. -/
theorem frozenAdvection_contraction_half
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {L_F : ℝ} (hF : IsAdvectionFlux ω Φ b B F L_F)
    {f : HMinusOneSpace Ω} {uPrev : L2Space Ω} {τ : ℝ} (hτ : 0 < τ) (hτ_le : τ * L_F ≤ 1)
    {s₁ s₂ : L2Space Ω} {z₁ z₂ : ZSpace Ω}
    (hz₁ : IsFrozenAdvectionSolution b B F f uPrev τ s₁ z₁)
    (hz₂ : IsFrozenAdvectionSolution b B F f uPrev τ s₂ z₂) :
    ⟪liftL2Scalar b (zS z₁) - liftL2Scalar b (zS z₂),
        liftL2Scalar B (zS z₁) - liftL2Scalar B (zS z₂)⟫_ℝ +
        (τ / 2) * ‖h10Grad (zW z₁ - zW z₂)‖ ^ 2 ≤
      (1 / 2) * ⟪liftL2Scalar b s₁ - liftL2Scalar b s₂,
        liftL2Scalar B s₁ - liftL2Scalar B s₂⟫_ℝ :=
  (frozenAdvection_contraction_ineq hΩ_bdd hsplit hF hτ hz₁ hz₂).trans
    (mul_le_mul_of_nonneg_right (by linarith) (inner_liftL2Scalar_sub_nonneg hsplit s₁ s₂))

/-- Uniqueness for the frozen-advection subproblem (`eq:fixed-point-argument`). -/
theorem frozenAdvectionSolution_unique [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {f : HMinusOneSpace Ω} {uPrev : L2Space Ω}
    {τ : ℝ} (hτ : 0 < τ) {s : L2Space Ω} {z₁ z₂ : ZSpace Ω}
    (hz₁ : IsFrozenAdvectionSolution b B F f uPrev τ s z₁)
    (hz₂ : IsFrozenAdvectionSolution b B F f uPrev τ s z₂) : z₁ = z₂ := by
  let φ := zW z₁ - zW z₂
  have heq1 := hz₁.first_eq_mul_tau hτ.ne' φ; have heq2 := hz₂.first_eq_mul_tau hτ.ne' φ
  have hdiff : ⟪zU z₁ - zU z₂, h10Value φ⟫_ℝ + τ * ‖h10Grad φ‖ ^ 2 = 0 := by
    have h1 : ⟪zU z₁ - uPrev, h10Value φ⟫_ℝ - ⟪zU z₂ - uPrev, h10Value φ⟫_ℝ =
        ⟪zU z₁ - zU z₂, h10Value φ⟫_ℝ := by rw [← inner_sub_left, sub_sub_sub_cancel_right]
    have h2 : ⟪h10Grad (zW z₁), h10Grad φ⟫_ℝ - ⟪h10Grad (zW z₂), h10Grad φ⟫_ℝ =
        ‖h10Grad φ‖ ^ 2 := by rw [← inner_sub_left, ← h10Grad_sub, real_inner_self_eq_norm_sq]
    nlinarith
  have hnonneg : 0 ≤ ⟪zU z₁ - zU z₂, h10Value φ⟫_ℝ := by
    rw [hz₁.zU_eq, hz₂.zU_eq, h10Value_sub, hz₁.zW_value_eq, hz₂.zW_value_eq]
    exact inner_liftL2Scalar_sub_nonneg hsplit (zS z₁) (zS z₂)
  have hgrad_eq : h10Grad φ = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
  have hw_eq : zW z₁ = zW z₂ := sub_eq_zero.mp (eq_zero_of_h10Grad_eq_zero hΩ_bdd hgrad_eq)
  have hu_eq : zU z₁ = zU z₂ := by
    refine sub_eq_zero.mp (eq_zero_of_forall_inner_h10Value_eq_zero fun ψ ↦ ?_)
    have hψ1 := hz₁.first_eq_mul_tau hτ.ne' ψ
    have hψ2 := hz₂.first_eq_mul_tau hτ.ne' ψ
    have hsub : ⟪zU z₁ - uPrev, h10Value ψ⟫_ℝ - ⟪zU z₂ - uPrev, h10Value ψ⟫_ℝ =
        ⟪zU z₁ - zU z₂, h10Value ψ⟫_ℝ := by rw [← inner_sub_left, sub_sub_sub_cancel_right]
    rw [hw_eq] at hψ1
    linarith
  have hs_eq : zS z₁ = zS z₂ := by
    ext1
    have hb_eq : liftL2Scalar b (zS z₁) = liftL2Scalar b (zS z₂) := by
      rw [← hz₁.zU_eq, ← hz₂.zU_eq, hu_eq]
    have hB_eq : liftL2Scalar B (zS z₁) = liftL2Scalar B (zS z₂) := by
      rw [← hz₁.zW_value_eq, ← hz₂.zW_value_eq, hw_eq]
    have hb_ae : (liftL2Scalar b (zS z₁) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
        liftL2Scalar b (zS z₂) := by rw [hb_eq]
    have hB_ae : (liftL2Scalar B (zS z₁) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
        liftL2Scalar B (zS z₂) := by rw [hB_eq]
    filter_upwards
      [coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero (zS z₁),
        coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero (zS z₂),
        coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero (zS z₁),
        coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero (zS z₂),
        hb_ae, hB_ae] with x hb1 hb2 hB1 hB2 hbeq hBeq
    exact hsplit.eq_of_b_eq_of_B_eq (by rw [← hb1, ← hb2, hbeq]) (by rw [← hB1, ← hB2, hBeq])
  exact ext_zSpace hs_eq hu_eq hw_eq

private theorem exists_viscous_frozenAdvectionSolution
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    (hcoerc : IsLinearlyCoercive B) (F : ℝ → EuclideanSpace ℝ (Fin d)) (f : HMinusOneSpace Ω)
    (uPrev : L2Space Ω) {τ : ℝ} (hτ : 0 < τ) (s : L2Space Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (sδ : L2Space Ω) (wδ : H10Space Ω),
      h10Value wδ = liftL2Scalar (fun r ↦ B r + δ * r) sδ ∧
      ∀ φ : H10Space Ω,
        ⟪(1 / τ : ℝ) • (liftL2Scalar (fun r ↦ b r + δ * r) sδ - uPrev), h10Value φ⟫_ℝ +
            ⟪h10Grad wδ, h10Grad φ⟫_ℝ =
          ⟪liftL2Vec (fun r ↦ F (b r)) s, h10Grad φ⟫_ℝ + f φ := by
  let hmono := strictMono_BPert_of_pos hsplit hδ
  let eδ := bPertOrderIso hsplit hcoerc hδ.le hmono
  let gδ : ℝ → ℝ := fun y ↦ b (eδ.symm y) + δ * eδ.symm y
  let α : ℝ := δ / (1 + δ); let M : ℝ := (1 + δ) / δ
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hM_pos : 0 < M := div_pos h1δ_pos hδ
  have hα_lt_M : α < M :=
    ((div_lt_one h1δ_pos).mpr (by linarith)).trans ((one_lt_div hδ).mpr (by linarith))
  let hδFun : ℝ → ℝ := fun y ↦ M * y - gδ y
  have heδ_zero : eδ.symm 0 = 0 := eδ.injective (by
    rw [eδ.apply_symm_apply, bPertOrderIso_apply, hsplit.B_zero, mul_zero, add_zero])
  have hhδ_zero : hδFun 0 = 0 := by simp [hδFun, gδ, heδ_zero, hsplit.b_zero]
  have hhδ_lip : LipschitzWith (Real.toNNReal (M - α)) hδFun :=
    lipschitzWith_of_mono_le (by linarith) fun y₁ y₂ hy ↦ by
      let r₁ := eδ.symm y₁; let r₂ := eδ.symm y₂; have hr : r₂ ≤ r₁ := eδ.symm.monotone hy
      have hy1 : B r₁ + δ * r₁ = y₁ := eδ.apply_symm_apply y₁
      have hy2 : B r₂ + δ * r₂ = y₂ := eδ.apply_symm_apply y₂
      have hB_le : B r₁ - B r₂ ≤ r₁ - r₂ := by
        simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hsplit.monotone_B hr)),
          abs_of_nonneg (sub_nonneg.mpr hr)] using hsplit.lipschitzWith_B.dist_le_mul r₁ r₂
      have hb_le : b r₁ - b r₂ ≤ r₁ - r₂ := by
        simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hsplit.monotone_b hr)),
          abs_of_nonneg (sub_nonneg.mpr hr)] using hsplit.lipschitzWith_b.dist_le_mul r₁ r₂
      have hg_ge : α * (y₁ - y₂) ≤ gδ y₁ - gδ y₂ := by
        have h1 : α * (y₁ - y₂) ≤ δ * (r₁ - r₂) := by
          dsimp [α]; rw [div_mul_eq_mul_div, div_le_iff₀ h1δ_pos]
          nlinarith [sub_nonneg.mpr (hsplit.monotone_B hr)]
        change α * (y₁ - y₂) ≤ (b r₁ + δ * r₁) - (b r₂ + δ * r₂)
        linarith [sub_nonneg.mpr (hsplit.monotone_b hr)]
      have hg_le : gδ y₁ - gδ y₂ ≤ M * (y₁ - y₂) := by
        have h1 : (1 + δ) * (r₁ - r₂) ≤ M * (y₁ - y₂) := by
          dsimp [M]; rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
          nlinarith [sub_nonneg.mpr (hsplit.monotone_B hr)]
        change (b r₁ + δ * r₁) - (b r₂ + δ * r₂) ≤ M * (y₁ - y₂); linarith
      rw [show hδFun y₁ - hδFun y₂ = M * (y₁ - y₂) - (gδ y₁ - gδ y₂) by dsimp [hδFun]; ring]
      exact ⟨by linarith, by linarith⟩
  let wtL : L2Space Ω →L[ℝ] L2Space Ω := (M / τ) • ContinuousLinearMap.id ℝ (L2Space Ω)
  have hsol_ex (v : L2Space Ω) := existsUnique_h10_weighted_elliptic wtL (div_pos hM_pos hτ)
    (fun x ↦ by simp [wtL, inner_smul_left])
    ((1 / τ : ℝ) • (liftL2Scalar hδFun v + uPrev)) (liftL2Vec (fun r ↦ F (b r)) s) f
  choose solH10 hsolH10 using fun v ↦ (hsol_ex v).exists
  let T : L2Space Ω → L2Space Ω := fun v ↦ h10Value (solH10 v)
  let K : ℝ≥0 := Real.toNNReal ((M - α) / M)
  have hK_lt : K < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one,
      Real.coe_toNNReal _ (div_nonneg (by linarith) hM_pos.le)]
    exact (div_lt_one hM_pos).mpr (by linarith [div_pos hδ h1δ_pos])
  have hT_contract : ContractingWith K T := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (div_nonneg (by linarith) hM_pos.le)]
    let d : H10Space Ω := solH10 v₁ - solH10 v₂
    have hvar1 := hsolH10 v₁ d; have hvar2 := hsolH10 v₂ d
    simp only [wtL, smul_apply, ContinuousLinearMap.id_apply] at hvar1 hvar2
    have hsub_eq : (M / τ) * ‖h10Value d‖ ^ 2 + ‖h10Grad d‖ ^ 2 =
        (1 / τ) * ⟪liftL2Scalar hδFun v₁ - liftL2Scalar hδFun v₂, h10Value d⟫_ℝ := by
      have h1 : ⟪(M / τ) • h10Value (solH10 v₁), h10Value d⟫_ℝ -
          ⟪(M / τ) • h10Value (solH10 v₂), h10Value d⟫_ℝ = (M / τ) * ‖h10Value d‖ ^ 2 := by
        rw [← inner_sub_left, ← smul_sub, ← h10Value_sub, inner_smul_left,
          real_inner_self_eq_norm_sq]; simp only [conj_trivial]; rfl
      have h2 : ⟪h10Grad (solH10 v₁), h10Grad d⟫_ℝ - ⟪h10Grad (solH10 v₂), h10Grad d⟫_ℝ =
          ‖h10Grad d‖ ^ 2 := by rw [← inner_sub_left, ← h10Grad_sub, real_inner_self_eq_norm_sq]
      have h3 : ⟪(1 / τ : ℝ) • (liftL2Scalar hδFun v₁ + uPrev), h10Value d⟫_ℝ -
          ⟪(1 / τ : ℝ) • (liftL2Scalar hδFun v₂ + uPrev), h10Value d⟫_ℝ =
          (1 / τ) * ⟪liftL2Scalar hδFun v₁ - liftL2Scalar hδFun v₂, h10Value d⟫_ℝ := by
        rw [← inner_sub_left, ← smul_sub, add_sub_add_right_eq_sub, inner_smul_left]; simp
      linarith
    have hlip := norm_liftL2Scalar_sub_le hhδ_lip hhδ_zero v₁ v₂
    rw [Real.coe_toNNReal _ (by linarith)] at hlip
    have hmul := (real_inner_le_norm (liftL2Scalar hδFun v₁ - liftL2Scalar hδFun v₂)
      (h10Value d)).trans (mul_le_mul_of_nonneg_right hlip (norm_nonneg (h10Value d)))
    have hM_sq : M * ‖h10Value d‖ ^ 2 ≤ (M - α) * ‖v₁ - v₂‖ * ‖h10Value d‖ := by
      have htau := mul_le_mul_of_nonneg_left hmul hτ.le
      have htau_lhs : τ * ((M / τ) * ‖h10Value d‖ ^ 2 + ‖h10Grad d‖ ^ 2) =
          M * ‖h10Value d‖ ^ 2 + τ * ‖h10Grad d‖ ^ 2 := by field_simp
      have htau_rhs : τ * ((1 / τ) * ⟪liftL2Scalar hδFun v₁ - liftL2Scalar hδFun v₂, h10Value d⟫_ℝ)
          = ⟪liftL2Scalar hδFun v₁ - liftL2Scalar hδFun v₂, h10Value d⟫_ℝ := by field_simp
      nlinarith [sq_nonneg ‖h10Grad d‖]
    rw [← h10Value_sub (solH10 v₁) (solH10 v₂)]; change ‖h10Value d‖ ≤ _
    rw [div_mul_eq_mul_div, le_div_iff₀ hM_pos]
    by_cases hd0 : ‖h10Value d‖ = 0
    · rw [hd0, zero_mul]; exact mul_nonneg (by linarith) (norm_nonneg _)
    · exact le_of_mul_le_mul_right (by nlinarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0))
  let vStar : L2Space Ω := hT_contract.fixedPoint T
  have hvStar : h10Value (solH10 vStar) = vStar := hT_contract.fixedPoint_isFixedPt
  let wδ : H10Space Ω := solH10 vStar; let sδ : L2Space Ω := liftL2Scalar eδ.symm vStar
  have hBPert_lip := lipschitzWith_add_linear hsplit.lipschitzWith_B hδ.le
  have hbPert_lip := lipschitzWith_add_linear hsplit.lipschitzWith_b hδ.le
  have hwδ_val : h10Value wδ = liftL2Scalar (fun r ↦ B r + δ * r) sδ := by
    rw [show h10Value wδ = vStar from hvStar]; ext1
    filter_upwards [coeFn_liftL2Scalar_of_lipschitz_zero hBPert_lip (by simp [hsplit.B_zero]) sδ,
      coeFn_liftL2Scalar_of_memLp
        (memLp_bPertOrderIso_symm hΩ_bdd hsplit hcoerc hδ.le hmono vStar)] with x hx1 hx2
    rw [hx1, hx2]; exact (eδ.apply_symm_apply (vStar x)).symm
  have hdecomp : (M / τ : ℝ) • vStar - (1 / τ : ℝ) • (liftL2Scalar hδFun vStar + uPrev) =
      (1 / τ : ℝ) • (liftL2Scalar (fun r ↦ b r + δ * r) sδ - uPrev) := by
    ext1; filter_upwards [Lp.coeFn_sub ((M / τ : ℝ) • vStar)
        ((1 / τ : ℝ) • (liftL2Scalar hδFun vStar + uPrev)),
      Lp.coeFn_smul (M / τ : ℝ) vStar,
      Lp.coeFn_smul (1 / τ : ℝ) (liftL2Scalar hδFun vStar + uPrev),
      Lp.coeFn_add (liftL2Scalar hδFun vStar) uPrev,
      Lp.coeFn_smul (1 / τ : ℝ) (liftL2Scalar (fun r ↦ b r + δ * r) sδ - uPrev),
      Lp.coeFn_sub (liftL2Scalar (fun r ↦ b r + δ * r) sδ) uPrev,
      coeFn_liftL2Scalar_of_lipschitz_zero hhδ_lip hhδ_zero vStar,
      coeFn_liftL2Scalar_of_lipschitz_zero hbPert_lip (by simp [hsplit.b_zero]) sδ,
      coeFn_liftL2Scalar_of_memLp
        (memLp_bPertOrderIso_symm hΩ_bdd hsplit hcoerc hδ.le hmono vStar)]
      with x h1 h2 h3 h4 h5 h6 hhx hbx hsx
    rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, Pi.add_apply,
      h5, Pi.smul_apply, h6, Pi.sub_apply, hhx, hbx, hsx]; dsimp [hδFun, gδ]; ring
  refine ⟨sδ, wδ, hwδ_val, fun φ ↦ ?_⟩
  have hvar := hsolH10 vStar φ
  simp only [wtL, smul_apply, ContinuousLinearMap.id_apply,
    show h10Value (solH10 vStar) = vStar from hvStar] at hvar
  rw [← hdecomp, inner_sub_left]; linarith

/-- **Existence and uniqueness for the frozen-advection subproblem** (`eq:fixed-point-argument`,
`main.tex:2343-2349`). -/
theorem existsUnique_frozenAdvectionSolution [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    (hcoerc : IsLinearlyCoercive B) (F : ℝ → EuclideanSpace ℝ (Fin d)) (f : HMinusOneSpace Ω)
    (uPrev : L2Space Ω) {τ : ℝ} (hτ : 0 < τ) (s : L2Space Ω) :
    ∃! z : ZSpace Ω, IsFrozenAdvectionSolution b B F f uPrev τ s z := by
  have : IsFiniteMeasure (DomainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_bdd
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hδ_nonneg (k : ℕ) : 0 ≤ δ k := (hδ_pos k).le
  have hδ_le_one (k : ℕ) : δ k ≤ 1 := by
    dsimp [δ]; exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose sSeq wSeq hwSeq_val hwSeq_var using fun k ↦
    exists_viscous_frozenAdvectionSolution hΩ_bdd hsplit hcoerc F f uPrev hτ s (hδ_pos k)
  let uSeq : ℕ → L2Space Ω := fun k ↦ liftL2Scalar (fun r ↦ b r + δ k * r) (sSeq k)
  let Fvec : L2VecSpace Ω := liftL2Vec (fun r ↦ F (b r)) s
  have hu_eq_add (k : ℕ) : uSeq k = liftL2Scalar b (sSeq k) + δ k • sSeq k := by
    ext1; filter_upwards [coeFn_liftL2Scalar_of_lipschitz_zero
        (lipschitzWith_add_linear hsplit.lipschitzWith_b (hδ_nonneg k))
        (by simp [hsplit.b_zero]) (sSeq k),
      Lp.coeFn_add (liftL2Scalar b (sSeq k)) (δ k • sSeq k),
      coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero (sSeq k),
      Lp.coeFn_smul (δ k) (sSeq k)] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, smul_eq_mul]
  let C_rhs : ℝ := (1 / τ) * ‖uPrev‖ + ‖Fvec‖ + ‖f‖
  let C_W : ℝ := (domainDiam Ω ^ 2 + 1) * C_rhs
  have hwSeq_bdd (k : ℕ) : ‖wSeq k‖ ≤ C_W := by
    have huw_nonneg : 0 ≤ ⟪uSeq k, h10Value (wSeq k)⟫_ℝ := by
      rw [hwSeq_val k]; apply inner_l2_nonneg_of_ae
      filter_upwards [coeFn_liftL2Scalar_of_lipschitz_zero
          (lipschitzWith_add_linear hsplit.lipschitzWith_b (hδ_nonneg k))
          (by simp [hsplit.b_zero]) (sSeq k),
        coeFn_liftL2Scalar_of_lipschitz_zero
          (lipschitzWith_add_linear hsplit.lipschitzWith_B (hδ_nonneg k))
          (by simp [hsplit.B_zero]) (sSeq k)] with x hb hB
      rw [hb, hB]; simpa [hsplit.b_zero, hsplit.B_zero] using sub_mul_sub_nonneg_of_monotone
        (hsplit.monotone_b.add (monotone_id.const_mul (hδ_nonneg k)))
        (hsplit.monotone_B.add (monotone_id.const_mul (hδ_nonneg k))) (sSeq k x) 0
    have hvar := hwSeq_var k (wSeq k)
    rw [smul_sub, inner_sub_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq] at hvar; simp only [conj_trivial] at hvar
    have hgrad_sq : ‖h10Grad (wSeq k)‖ ^ 2 ≤ C_rhs * ‖wSeq k‖ := by
      have h1 := mul_le_mul_of_nonneg_left ((real_inner_le_norm uPrev (h10Value (wSeq k))).trans
        (mul_le_mul_of_nonneg_left (norm_h10Value_le _) (norm_nonneg _)))
        (by positivity : (0 : ℝ) ≤ 1 / τ)
      have h2 := (real_inner_le_norm Fvec (h10Grad (wSeq k))).trans
        (mul_le_mul_of_nonneg_left (norm_h10Grad_le _) (norm_nonneg _))
      have h3 : f (wSeq k) ≤ ‖f‖ * ‖wSeq k‖ := (le_abs_self _).trans (f.le_opNorm _)
      have hCrhs_eq : C_rhs * ‖wSeq k‖ =
          (1 / τ) * (‖uPrev‖ * ‖wSeq k‖) + ‖Fvec‖ * ‖wSeq k‖ + ‖f‖ * ‖wSeq k‖ := by
        rw [show C_rhs = (1 / τ) * ‖uPrev‖ + ‖Fvec‖ + ‖f‖ from rfl]; ring
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / τ) huw_nonneg]
    have hpoin_sq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_h10Value_le_domainDiam_mul_norm_h10Grad hΩ_bdd (wSeq k)) 2
    have hw_sq_le : ‖wSeq k‖ * ‖wSeq k‖ ≤ C_W * ‖wSeq k‖ := by
      have hw_sq : ‖wSeq k‖ ^ 2 ≤ (domainDiam Ω ^ 2 + 1) * ‖h10Grad (wSeq k)‖ ^ 2 := by
        rw [norm_h10_sq_eq]; nlinarith
      have hCW_eq : C_W * ‖wSeq k‖ = (domainDiam Ω ^ 2 + 1) * (C_rhs * ‖wSeq k‖) := by
        rw [show C_W = (domainDiam Ω ^ 2 + 1) * C_rhs from rfl]; ring
      nlinarith [sq_nonneg (domainDiam Ω)]
    by_cases hw0 : ‖wSeq k‖ = 0
    · rw [hw0]; exact mul_nonneg (by positivity) (by positivity)
    · exact le_of_mul_le_mul_right hw_sq_le (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0))
  obtain ⟨c_B, hc_B, C_B, hCB_nonneg, hB_lb⟩ := (isLinearlyCoercive_iff B).mp hcoerc
  let cConstLp : L2Space Ω := Lp.const 2 (DomainMeasure Ω) C_B
  let C_S : ℝ := c_B⁻¹ * (C_W + ‖cConstLp‖)
  have hCW_nonneg : 0 ≤ C_W := (norm_nonneg (wSeq 0)).trans (hwSeq_bdd 0)
  have hCS_nonneg : 0 ≤ C_S := by dsimp [C_S]; positivity
  have hsSeq_bdd (k : ℕ) : ‖sSeq k‖ ≤ C_S := by
    let gAbs := liftL2Scalar abs (h10Value (wSeq k))
    have hlip_abs : LipschitzWith 1 (abs : ℝ → ℝ) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub a b
    have h_ae : ∀ᵐ x ∂DomainMeasure Ω,
        ‖(c_B • sSeq k : L2Space Ω) x‖ ≤ ‖(gAbs + cConstLp : L2Space Ω) x‖ := by
      filter_upwards [coeFn_liftL2Scalar_of_lipschitz_zero
          (lipschitzWith_add_linear hsplit.lipschitzWith_B (hδ_nonneg k))
          (by simp [hsplit.B_zero]) (sSeq k),
        Lp.coeFn_smul c_B (sSeq k),
        Lp.coeFn_add gAbs cConstLp,
        coeFn_liftL2Scalar_of_lipschitz_zero hlip_abs abs_zero (h10Value (wSeq k)),
        Lp.coeFn_const 2 (DomainMeasure Ω) C_B] with x hxB hsmul hadd hga hc
      have h1 := (hB_lb (sSeq k x)).trans
        ((abs_B_le_abs_BPert hsplit (hδ_nonneg k) (sSeq k x)).trans_eq (by
          rw [← hxB, ← hwSeq_val k]))
      rw [hsmul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hc_B]
      have h2 : c_B * |sSeq k x| ≤ (gAbs + cConstLp : L2Space Ω) x := by
        rw [hadd, Pi.add_apply, hga, hc, Function.const_apply]; linarith
      exact h2.trans (le_abs_self _)
    have hel : eLpNorm (c_B • sSeq k : L2Space Ω) 2 (DomainMeasure Ω) ≤
        eLpNorm (gAbs + cConstLp : L2Space Ω) 2 (DomainMeasure Ω) :=
      eLpNorm_mono_ae (Lp.aestronglyMeasurable _) h_ae
    have hnorm_le : ‖c_B • sSeq k‖ ≤ ‖gAbs + cConstLp‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hel
    have hgAbs_le : ‖gAbs‖ ≤ ‖h10Value (wSeq k)‖ := by
      have hz0 : liftL2Scalar (Ω := Ω) abs 0 = 0 := by
        ext1
        filter_upwards [coeFn_liftL2Scalar_of_lipschitz_zero hlip_abs abs_zero (0 : L2Space Ω),
          Lp.coeFn_zero ℝ 2 (DomainMeasure Ω)] with x h1 h2
        rw [h1, h2, Pi.zero_apply, abs_zero]
      have h0 := norm_liftL2Scalar_sub_le hlip_abs abs_zero (h10Value (wSeq k)) 0
      simpa [gAbs, hz0] using h0
    have hcw : c_B * ‖sSeq k‖ ≤ C_W + ‖cConstLp‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_B] at hnorm_le
      exact hnorm_le.trans ((norm_add_le _ _).trans (add_le_add
        (hgAbs_le.trans ((norm_h10Value_le _).trans (hwSeq_bdd k))) le_rfl))
    rw [show C_S = c_B⁻¹ * (C_W + ‖cConstLp‖) from rfl]
    calc ‖sSeq k‖ = c_B⁻¹ * (c_B * ‖sSeq k‖) := by field_simp
      _ ≤ c_B⁻¹ * (C_W + ‖cConstLp‖) := mul_le_mul_of_nonneg_left hcw (inv_nonneg.mpr hc_B.le)
  have hb0_lift : liftL2Scalar (Ω := Ω) b 0 = 0 := by
    ext1
    filter_upwards [coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero
        (0 : L2Space Ω), Lp.coeFn_zero ℝ 2 (DomainMeasure Ω)] with x h1 h2
    rw [h1, h2, Pi.zero_apply, hsplit.b_zero]
  have huSeq_bdd (k : ℕ) : ‖uSeq k‖ ≤ 2 * C_S := by
    rw [hu_eq_add k]
    have hb_le : ‖liftL2Scalar b (sSeq k)‖ ≤ C_S := by
      have h0 := norm_liftL2Scalar_sub_le hsplit.lipschitzWith_b hsplit.b_zero (sSeq k) 0
      rw [hb0_lift, sub_zero, sub_zero, NNReal.coe_one, one_mul] at h0
      exact h0.trans (hsSeq_bdd k)
    have hδs_le : ‖δ k • sSeq k‖ ≤ C_S := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hδ_nonneg k)]
      exact (mul_le_mul (hδ_le_one k) (hsSeq_bdd k) (norm_nonneg _) zero_le_one).trans (by linarith)
    exact (norm_add_le _ _).trans (by linarith)
  have hcomp_op :
      IsCompactOperator (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap :=
    W1p0.isCompactOperator_valueL ENNReal.ofNat_ne_top hΩ_bdd
  have hrange_bdd : IsBounded (Set.range wSeq) :=
    isBounded_iff_forall_norm_le.mpr ⟨C_W, by rintro _ ⟨k, rfl⟩; exact hwSeq_bdd k⟩
  obtain ⟨w0L2, -, ns₁, hns₁, hw0L2_raw⟩ :=
    (hcomp_op.isCompact_closure_image_of_bounded (𝕜₂ := ℝ) hrange_bdd).tendsto_subseq
      fun k ↦ subset_closure ⟨wSeq k, ⟨k, rfl⟩, rfl⟩
  obtain ⟨u₀, ns₂, hns₂, hu_weak_sub⟩ :=
    exists_weakly_convergent_subseq_hilbert (fun j ↦ uSeq (ns₁ j)) (fun j ↦ huSeq_bdd (ns₁ j))
  obtain ⟨w₀, ns₃, hns₃, hw_weak_sub⟩ :=
    exists_weakly_convergent_subseq_hilbert (fun j ↦ wSeq (ns₁ (ns₂ j)))
      (fun j ↦ hwSeq_bdd (ns₁ (ns₂ j)))
  let ns : ℕ → ℕ := fun j ↦ ns₁ (ns₂ (ns₃ j))
  have hns : StrictMono ns := hns₁.comp (hns₂.comp hns₃)
  have hw0L2_conv : Tendsto (fun j ↦ h10Value (wSeq (ns j))) atTop (𝓝 w0L2) :=
    (hw0L2_raw.comp (hns₂.comp hns₃).tendsto_atTop).congr fun j ↦ by
      change W1p0.valueL (wSeq (ns j)) = h10Value (wSeq (ns j))
      rw [W1p0.valueL_apply, ← h10Value_def]
  have hu_weak : ∀ ϕ : L2Space Ω, Tendsto (fun j ↦ ⟪uSeq (ns j), ϕ⟫_ℝ) atTop (𝓝 ⟪u₀, ϕ⟫_ℝ) :=
    fun ϕ ↦ (hu_weak_sub ϕ).comp hns₃.tendsto_atTop
  have hw_weak : ∀ φ : H10Space Ω, Tendsto (fun j ↦ ⟪wSeq (ns j), φ⟫_ℝ) atTop (𝓝 ⟪w₀, φ⟫_ℝ) :=
    hw_weak_sub
  have hw0_val : h10Value w₀ = w0L2 := by
    refine ext_inner_right ℝ fun ϕ ↦ ?_
    let ℓ : H10Space Ω →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ (L2Space Ω) ϕ).comp h10ValueL
    let φ_ϕ : H10Space Ω := (InnerProductSpace.toDual ℝ (H10Space Ω)).symm ℓ
    have hpair (w : H10Space Ω) : ⟪w, φ_ϕ⟫_ℝ = ⟪h10Value w, ϕ⟫_ℝ := by
      rw [real_inner_comm]
      have happ := congrArg (fun f : StrongDual ℝ (H10Space Ω) ↦ f w)
        ((InnerProductSpace.toDual ℝ (H10Space Ω)).apply_symm_apply ℓ)
      change (InnerProductSpace.toDual ℝ (H10Space Ω) φ_ϕ) w = ⟪h10Value w, ϕ⟫_ℝ
      rw [happ]
      dsimp [ℓ]
      rw [h10ValueL_apply]
      exact real_inner_comm _ _
    have h1 : Tendsto (fun j ↦ ⟪h10Value (wSeq (ns j)), ϕ⟫_ℝ) atTop (𝓝 ⟪w0L2, ϕ⟫_ℝ) :=
      hw0L2_conv.inner tendsto_const_nhds
    have h2 : Tendsto (fun j ↦ ⟪h10Value (wSeq (ns j)), ϕ⟫_ℝ) atTop (𝓝 ⟪h10Value w₀, ϕ⟫_ℝ) := by
      simpa only [hpair] using hw_weak φ_ϕ
    exact tendsto_nhds_unique h2 h1
  have hw_val_conv : Tendsto (fun j ↦ h10Value (wSeq (ns j))) atTop (𝓝 (h10Value w₀)) :=
    hw0_val ▸ hw0L2_conv
  have hg_weak (φ : H10Space Ω) :
      Tendsto (fun j ↦ ⟪h10Grad (wSeq (ns j)), h10Grad φ⟫_ℝ) atTop
        (𝓝 ⟪h10Grad w₀, h10Grad φ⟫_ℝ) := by
    have hval := hw_val_conv.inner (𝕜 := ℝ) (tendsto_const_nhds (x := h10Value φ))
    have hsub := (hw_weak φ).sub hval
    refine hsub.congr' (Eventually.of_forall fun j ↦ ?_) |>.trans ?_
    · rw [inner_h10_eq (wSeq (ns j)) φ]; ring
    · rw [inner_h10_eq w₀ φ]; simp only [add_sub_cancel_left]; exact le_rfl
  have hδs_tendsto : Tendsto (fun j ↦ δ (ns j) • sSeq (ns j)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (by simpa [zero_mul] using (hδ_tendsto.comp hns.tendsto_atTop).mul_const C_S)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hδ_nonneg (ns j))]
    exact mul_le_mul_of_nonneg_left (hsSeq_bdd (ns j)) (hδ_nonneg (ns j))
  have hminty : ∀ r : L2Space Ω, 0 ≤ ⟪u₀ - liftL2Scalar b r, h10Value w₀ - liftL2Scalar B r⟫_ℝ := by
    intro r
    let aSeq : ℕ → L2Space Ω := fun j ↦ liftL2Scalar b (sSeq (ns j)) - liftL2Scalar b r
    let bSeq : ℕ → L2Space Ω := fun j ↦ liftL2Scalar B (sSeq (ns j)) - liftL2Scalar B r
    let b₀ : L2Space Ω := h10Value w₀ - liftL2Scalar B r
    have ha_bdd (j : ℕ) : ‖aSeq j‖ ≤ C_S + ‖liftL2Scalar b r‖ := by
      have h0 := norm_liftL2Scalar_sub_le hsplit.lipschitzWith_b hsplit.b_zero (sSeq (ns j)) 0
      rw [hb0_lift, sub_zero, sub_zero, NNReal.coe_one, one_mul] at h0
      exact (norm_sub_le _ _).trans (add_le_add (h0.trans (hsSeq_bdd (ns j))) le_rfl)
    have ha_weak : ∀ ψ : L2Space Ω,
        Tendsto (fun j ↦ ⟪aSeq j, ψ⟫_ℝ) atTop (𝓝 ⟪u₀ - liftL2Scalar b r, ψ⟫_ℝ) := fun ψ ↦ by
      have hlim := ((hu_weak ψ).sub (hδs_tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := ψ)))).sub
        (tendsto_const_nhds (x := ⟪liftL2Scalar b r, ψ⟫_ℝ))
      refine hlim.congr' (Eventually.of_forall fun j ↦ ?_) |>.trans ?_
      · have hsub : liftL2Scalar b (sSeq (ns j)) = uSeq (ns j) - δ (ns j) • sSeq (ns j) := by
          rw [hu_eq_add (ns j), add_sub_cancel_right]
        dsimp [aSeq]; rw [hsub, inner_sub_left, inner_sub_left]
      · simp [inner_zero_left, sub_zero, inner_sub_left]
    have hb_strong : Tendsto bSeq atTop (𝓝 b₀) := by
      have hB_eq (j : ℕ) : liftL2Scalar B (sSeq (ns j)) =
          h10Value (wSeq (ns j)) - δ (ns j) • sSeq (ns j) := by
        ext1
        filter_upwards [coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero
            (sSeq (ns j)),
          Lp.coeFn_sub (h10Value (wSeq (ns j))) (δ (ns j) • sSeq (ns j)),
          coeFn_liftL2Scalar_of_lipschitz_zero
            (lipschitzWith_add_linear hsplit.lipschitzWith_B (hδ_nonneg (ns j)))
            (by simp [hsplit.B_zero]) (sSeq (ns j)),
          Lp.coeFn_smul (δ (ns j)) (sSeq (ns j))] with x hB hsub hw hsm
        rw [hB, hsub, Pi.sub_apply, hwSeq_val (ns j), hw, hsm, Pi.smul_apply, smul_eq_mul]; ring
      have hlim := (hw_val_conv.sub hδs_tendsto).sub (tendsto_const_nhds (x := liftL2Scalar B r))
      simpa [bSeq, b₀, hB_eq, sub_zero] using hlim
    have hinner_conv :
        Tendsto (fun j ↦ ⟪aSeq j, bSeq j⟫_ℝ) atTop (𝓝 ⟪u₀ - liftL2Scalar b r, b₀⟫_ℝ) := by
      have herr : Tendsto (fun j ↦ ⟪aSeq j, bSeq j - b₀⟫_ℝ) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hmaj :=
          (((hb_strong.sub (tendsto_const_nhds (x := b₀))).norm).const_mul
            (C_S + ‖liftL2Scalar b r‖))
        simp only [sub_self, norm_zero, mul_zero] at hmaj
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hmaj
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (ha_bdd j) (norm_nonneg _))
      have htot := herr.add (ha_weak b₀)
      refine htot.congr' (Eventually.of_forall fun j ↦ ?_) |>.trans ?_
      · rw [inner_sub_right]; ring
      · rw [zero_add]
    exact ge_of_tendsto hinner_conv (Eventually.of_forall fun j ↦
      inner_liftL2Scalar_sub_nonneg hsplit (sSeq (ns j)) r)
  obtain ⟨s₀, hu₀_eq, hw₀_eq⟩ := exists_sLim_of_monotone_pairs hsplit hminty
  let z₀ : ZSpace Ω := mkZ s₀ u₀ w₀
  have hz₀ : IsFrozenAdvectionSolution b B F f uPrev τ s z₀ := by
    rw [isFrozenAdvectionSolution_iff]
    refine ⟨fun φ ↦ ?_, fun ϕ ↦ by rw [zU_mkZ, zS_mkZ, hu₀_eq],
      fun ψ ↦ by rw [zW_mkZ, zS_mkZ, hw₀_eq]⟩
    have hlhs : Tendsto (fun j ↦
          ⟪(1 / τ : ℝ) • (uSeq (ns j) - uPrev), h10Value φ⟫_ℝ +
            ⟪h10Grad (wSeq (ns j)), h10Grad φ⟫_ℝ) atTop
          (𝓝 (⟪(1 / τ : ℝ) • (u₀ - uPrev), h10Value φ⟫_ℝ + ⟪h10Grad w₀, h10Grad φ⟫_ℝ)) := by
      have hu_diff := (hu_weak (h10Value φ)).sub (tendsto_const_nhds (x := ⟪uPrev, h10Value φ⟫_ℝ))
      have hu_term := (tendsto_const_nhds (x := (1 / τ : ℝ))).mul hu_diff
      have hu_lim : Tendsto (fun j ↦ ⟪(1 / τ : ℝ) • (uSeq (ns j) - uPrev), h10Value φ⟫_ℝ)
          atTop (𝓝 ⟪(1 / τ : ℝ) • (u₀ - uPrev), h10Value φ⟫_ℝ) := by
        refine hu_term.congr' (Eventually.of_forall fun j ↦ ?_) |>.trans ?_
        · rw [inner_smul_left, inner_sub_left]; simp
        · rw [inner_smul_left, inner_sub_left]; simp
      exact hu_lim.add (hg_weak φ)
    exact tendsto_nhds_unique hlhs (tendsto_const_nhds.congr fun j ↦ (hwSeq_var (ns j) φ).symm)
  exact ⟨z₀, hz₀, fun z hz ↦ frozenAdvectionSolution_unique hΩ_bdd hsplit hτ hz hz₀⟩

end FrozenAdvection

end Papers.arxiv_2508_07420
