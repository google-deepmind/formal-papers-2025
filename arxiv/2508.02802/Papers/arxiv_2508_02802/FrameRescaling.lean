module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Tselishchev, "Rescaling of
   unconditional Schauder frames in Hilbert spaces and completely bounded maps",
   arXiv:2508.02802v1, https://arxiv.org/abs/2508.02802. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.PaulsenDilation
public import PaperLib.Analysis.SchauderFrame.Basic
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Papers.arxiv_2508_02802.RankOneCompletelyBounded

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Sequences

/-!
# Rescaling of Unconditional Schauder Frames in Hilbert Spaces

This module formalizes Section 4, Section 2.5,
and Section 1 of Anton Tselishchev, *Rescaling of
unconditional Schauder frames in Hilbert spaces and completely bounded maps*
(`arXiv:2508.02802v1`):

1. **Paulsen--Stinespring representation** (`lem_stinespring`): every
   completely bounded map $\Psi : A \to B(H)$ with $\|\Psi\|_{\mathrm{cb}} = 1$ on a unital
   C⋆-algebra $A$ has the form $\Psi(a) = V_1^* \pi(a) V_2$ for isometries $V_1, V_2 : H \to K$
   and a unital $\star$-representation $\pi : A \to B(K)$.
2. **Finite-dimensional rescaling** (`thm_main_2_nonzero_of_cb_bound`, `thm_main_2_nonzero`,
   `thm_main_2`): if $\{x_k\}_{k=1}^n$ and $\{y_k\}_{k=1}^n$ in a
   finite-dimensional complex Hilbert space $H$ satisfy
   $\|\sum_{k=1}^n \varepsilon_k \langle y_k, u\rangle x_k\| \le C \|u\|$ for all $u \in H$ and
   $|\varepsilon_k| \le 1$, then any complete-boundedness bound
   $\|\Phi\|_{\mathrm{cb}} \le K\|\Phi\|$ yields nonzero scalars $\alpha_k \in \mathbb{C}$ such
   that $\{\alpha_k x_k\}_{k=1}^n$ and $\{\overline{\alpha}_k^{-1} y_k\}_{k=1}^n$ are $CK$-Bessel
   when $x_k, y_k \ne 0$ (`thm_main_2_nonzero_of_cb_bound`, giving $2C$-Bessel in
   `thm_main_2_nonzero`; and $3C$-Bessel in general when $C > 0$ in `thm_main_2`).
3. **Infinite-dimensional Bessel rescaling** (`thm_main_1`): if
   $\sum_{k=0}^\infty \langle y_k, u\rangle x_k$ converges unconditionally in a complex Hilbert
   space $H$ for every $u \in H$, then there exist nonzero scalars $\{\alpha_k\}_{k=0}^\infty$
   such that both $\{\alpha_k x_k\}$ and $\{\overline{\alpha}_k^{-1} y_k\}$ are Bessel sequences.
4. **Rescaling of unconditional Schauder frames** (`thm_main`,
   `thm_main_isUnconditionalSchauderFrame`, `thm_main_strongDual`): if
   $u = \sum_{k=0}^\infty \langle y_k, u\rangle x_k$ unconditionally for every $u \in H$, then
   there exist nonzero scalars $\{\alpha_k\}_{k=0}^\infty$ such that both $\{\alpha_k x_k\}$ and
   $\{\overline{\alpha}_k^{-1} y_k\}$ are Hilbert frames.

## Main declarations

- `Papers.arxiv_2508_02802.lem_stinespring`: Paulsen--Stinespring representation
  $\Psi(a) = V_1^* \pi(a) V_2$ for unit-norm completely bounded maps.
- `Papers.arxiv_2508_02802.thm_main_2_nonzero_of_cb_bound`: finite-dimensional $CK$-Bessel
  rescaling for nonzero vectors from any complete-boundedness constant $K \ge 0$ (Section 2.5).
- `Papers.arxiv_2508_02802.thm_main_2_nonzero`, `Papers.arxiv_2508_02802.thm_main_2`:
  finite-dimensional $2C$-Bessel rescaling for nonzero vectors and $3C$-Bessel rescaling in general.
- `Papers.arxiv_2508_02802.thm_main_1`: infinite-dimensional Bessel rescaling for
  unconditionally convergent series.
- `Papers.arxiv_2508_02802.thm_main`,
  `Papers.arxiv_2508_02802.thm_main_isUnconditionalSchauderFrame`,
  `Papers.arxiv_2508_02802.thm_main_strongDual`: rescaling of unconditional Schauder frames into
  Hilbert frames, including formulations for
  `NormedSpace.IsUnconditionalSchauderFrame` and `StrongDual ℂ H`.

## Source correspondence

- `unc_frames_rescaling_v8.tex`:
  - `\label{lem:Stinespring}`: `lem_stinespring`.
  - Section 2.5 (`unc_frames_rescaling_v8.tex:267`) & `\label{thm:main_2}`:
    `thm_main_2_nonzero_of_cb_bound`, `thm_main_2_nonzero`, `thm_main_2`.
  - `\label{thm:main_1}`: `thm_main_1`.
  - `\label{thm:main}`: `thm_main`, `thm_main_isUnconditionalSchauderFrame`,
    `thm_main_strongDual`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_02802

open Filter Finset Topology
open scoped BigOperators CStarAlgebra ComplexOrder ENNReal InnerProductSpace NNReal

section Stinespring

universe u v

/-- Paulsen--Stinespring dilation for unit-norm completely bounded maps: let $A$ be a unital
C⋆-algebra and let $\Psi : A \to B(H)$ be a completely bounded map with
$\|\Psi\|_{\mathrm{cb}} = 1$. Then there exist a complex Hilbert space $\mathcal{K}$, a unital
$\star$-homomorphism $\pi : A \to B(\mathcal{K})$, and linear isometries
$V_1, V_2 : H \to \mathcal{K}$ such that $\Psi(a) = V_1^* \pi(a) V_2$ for all $a \in A$. -/
theorem lem_stinespring {A : Type u} {H : Type v} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [OperatorSpace ℂ A] [CStarAlgebra.IsCStarOperatorSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ψ : CompletelyBoundedMap ℂ A (H →L[ℂ] H)) (hΨ : ‖Ψ‖ = 1) :
    ∃ (K : Type (max u v)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V₁ V₂ : H →L[ℂ] K),
      Isometry V₁ ∧ Isometry V₂ ∧ ∀ a : A, Ψ a = V₁.adjoint.comp ((π a).comp V₂) := by
  have : Nontrivial A := by
    refine not_subsingleton_iff_nontrivial.mp fun hSub ↦ ?_
    have hΨ0 : Ψ = 0 := CompletelyBoundedMap.ext fun a ↦ by
      rw [Subsingleton.elim a 0, map_zero, CompletelyBoundedMap.zero_apply]
    simp [hΨ0] at hΨ
  obtain ⟨D⟩ := Ψ.exists_paulsenDilation_of_norm_eq_one hΨ
  exact ⟨D.Space, D.instNormedAddCommGroup, D.instInnerProductSpace, D.instCompleteSpace,
    D.rep, D.op₁, D.op₂, D.isometry_op₁, D.isometry_op₂, fun a ↦ (D.compress_eq a).symm⟩

end Stinespring

section FiniteDimRescaling

private lemma opNorm_rankOneSumCLM_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (x y : Fin n → H) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ (u : H) (ε : Fin n → ℂ), (∀ k : Fin n, ‖ε k‖ ≤ 1) →
      ‖∑ k : Fin n, ε k • (⟪y k, u⟫_ℂ • x k)‖ ≤ C * ‖u‖) :
    ‖rankOneSumCLM x y‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun a ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg a)) fun u ↦ ?_
  by_cases ha0 : a = 0
  · simp [ha0]
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    let ε : Fin n → ℂ := fun k ↦ (‖a‖⁻¹ : ℂ) * a k
    have hε : ∀ k : Fin n, ‖ε k‖ ≤ 1 := fun k ↦ by
      dsimp [ε]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha_pos.le,
        inv_mul_le_iff₀ ha_pos, mul_one]
      exact norm_le_pi_norm a k
    have hscale : rankOneSumCLM x y a u =
        (‖a‖ : ℂ) • ∑ k : Fin n, ε k • (⟪y k, u⟫_ℂ • x k) := by
      rw [rankOneSumCLM_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [ε]
      calc a k • (⟪y k, u⟫_ℂ • x k)
          = (a k * ⟪y k, u⟫_ℂ) • x k := smul_smul _ _ _
        _ = (((‖a‖ : ℂ) * ((‖a‖⁻¹ : ℂ) * a k)) * ⟪y k, u⟫_ℂ) • x k := by
            congr 1
            rw [← mul_assoc,
              show (‖a‖ : ℂ) * (‖a‖⁻¹ : ℂ) = 1 by exact_mod_cast mul_inv_cancel₀ ha_pos.ne',
              one_mul]
        _ = (‖a‖ : ℂ) • (((‖a‖⁻¹ : ℂ) * a k) • (⟪y k, u⟫_ℂ • x k)) := by
            simp only [smul_smul, mul_assoc]
    rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
    calc ‖a‖ * ‖∑ k : Fin n, ε k • (⟪y k, u⟫_ℂ • x k)‖
        ≤ ‖a‖ * (C * ‖u‖) := mul_le_mul_of_nonneg_left (hBound u ε hε) ha_pos.le
      _ = C * ‖a‖ * ‖u‖ := by ring

/-- Finite-dimensional Bessel rescaling for nonzero vectors from any complete-boundedness bound
(Section 2.5, `unc_frames_rescaling_v8.tex:267`): if $\{x_k\}_{k=1}^n$ and $\{y_k\}_{k=1}^n$ are
nonzero vectors in a finite-dimensional complex Hilbert space $H$ satisfying
$\|\sum_{k=1}^n \varepsilon_k \langle y_k, u\rangle x_k\| \le C \|u\|$ for all $u \in H$ and
$|\varepsilon_k| \le 1$, and $\Phi_{x,y} : \ell^\infty_n \to B(H)$ satisfies
$\|\Phi_{x,y}\|_{\mathrm{cb}} \le K \|\Phi_{x,y}\|$ for some $K \ge 0$, then there exist nonzero
scalars $\alpha_k \in \mathbb{C}$ such that $\{\alpha_k x_k\}_{k=1}^n$ and
$\{\overline{\alpha}_k^{-1} y_k\}_{k=1}^n$ are $CK$-Bessel. -/
theorem thm_main_2_nonzero_of_cb_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H] {n : ℕ}
    (x y : Fin n → H) (hx : ∀ k : Fin n, x k ≠ 0) (hy : ∀ k : Fin n, y k ≠ 0)
    {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hBound : ∀ (u : H) (ε : Fin n → ℂ), (∀ k : Fin n, ‖ε k‖ ≤ 1) →
      ‖∑ k : Fin n, ε k • (⟪y k, u⟫_ℂ • x k)‖ ≤ C * ‖u‖)
    (hCB : ∃ Ψ : CompletelyBoundedMap ℂ (Fin n → ℂ) (H →L[ℂ] H),
      Ψ.toContinuousLinearMap = rankOneSumCLM x y ∧ ‖Ψ‖ ≤ K * ‖rankOneSumCLM x y‖) :
    ∃ α : Fin n → ℂ, (∀ k : Fin n, α k ≠ 0) ∧
      InnerProductSpace.IsBesselFamily ℂ (fun k ↦ α k • x k) (C * K) ∧
      InnerProductSpace.IsBesselFamily ℂ (fun k ↦ (star (α k))⁻¹ • y k) (C * K) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, ?_, ?_⟩ <;>
      rw [InnerProductSpace.isBesselFamily_iff] <;>
      exact ⟨by positivity, fun u ↦ ⟨(hasSum_fintype _).summable, by rw [tsum_empty]; positivity⟩⟩
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let Φ : (Fin n → ℂ) →L[ℂ] (H →L[ℂ] H) := rankOneSumCLM x y
  have hΦ_norm : ‖Φ‖ ≤ C := opNorm_rankOneSumCLM_le x y hC hBound
  obtain ⟨Ψ₀, hΨ₀_eq, hΨ₀_norm⟩ := hCB
  set M : ℝ := ‖Ψ₀‖
  have hM_le : M ≤ C * K := by
    calc M = ‖Ψ₀‖ := rfl
      _ ≤ K * ‖Φ‖ := hΨ₀_norm
      _ ≤ K * C := mul_le_mul_of_nonneg_left hΦ_norm hK
      _ = C * K := mul_comm K C
  have hM_pos : 0 < M := by
    let k₀ : Fin n := ⟨0, hn⟩
    have hval : Φ (Pi.single k₀ 1) (y k₀) = ⟪y k₀, y k₀⟫_ℂ • x k₀ :=
      rankOneSumCLM_single_one x y k₀ (y k₀)
    have hne : Φ (Pi.single k₀ 1) (y k₀) ≠ 0 := by
      rw [hval]
      exact smul_ne_zero (inner_self_ne_zero.mpr (hy k₀)) (hx k₀)
    have hΦ_ne : Φ ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hnorm_le : ‖Φ‖ ≤ M := (congrArg norm hΨ₀_eq).symm.le.trans Ψ₀.norm_coe_le_norm
    exact lt_of_lt_of_le (norm_pos_iff.mpr hΦ_ne) hnorm_le
  let Ψ : CompletelyBoundedMap ℂ (Fin n → ℂ) (H →L[ℂ] H) := (M⁻¹ : ℂ) • Ψ₀
  have hΨ_norm : ‖Ψ‖ = 1 := by
    dsimp [Ψ]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_pos.le,
      inv_mul_cancel₀ hM_pos.ne']
  obtain ⟨Hdil, _, _, _, π, V₁, V₂, hV₁, hV₂, hdil⟩ := lem_stinespring Ψ hΨ_norm
  have hΦ_dil : ∀ (a : Fin n → ℂ) (u : H),
      Φ a u = (M : ℂ) • V₁.adjoint (π a (V₂ u)) := by
    intro a u
    have h2 : (M⁻¹ : ℂ) • Φ a u = V₁.adjoint (π a (V₂ u)) := by
      have hhd := DFunLike.congr_fun (hdil a) u
      change (M⁻¹ : ℂ) • (Ψ₀.toContinuousLinearMap a u) = V₁.adjoint (π a (V₂ u)) at hhd
      rwa [hΨ₀_eq] at hhd
    calc Φ a u = ((M : ℂ) * (M⁻¹ : ℂ)) • Φ a u := by
          rw [show (M : ℂ) * (M⁻¹ : ℂ) = 1 by exact_mod_cast mul_inv_cancel₀ hM_pos.ne', one_smul]
      _ = (M : ℂ) • ((M⁻¹ : ℂ) • Φ a u) := by rw [smul_smul]
      _ = (M : ℂ) • V₁.adjoint (π a (V₂ u)) := by rw [h2]
  let P : Fin n → Hdil →L[ℂ] Hdil := fun k ↦ π (Pi.single k 1)
  have hP_idemp : ∀ (k : Fin n) (w : Hdil), P k (P k w) = P k w := fun k w ↦ by
    have h0 : (Pi.single k 1 : Fin n → ℂ) * Pi.single k 1 = Pi.single k 1 := by
      ext j; by_cases hjk : j = k <;> simp [hjk]
    have h1 : (P k * P k) w = P k w := by dsimp [P]; rw [← map_mul, h0]
    exact h1
  have hP_adj : ∀ k : Fin n, (P k).adjoint = P k := fun k ↦ by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    dsimp [P]
    rw [← map_star]
    congr 1
    ext j; by_cases hjk : j = k <;> simp [hjk]
  have hP_ortho : ∀ (k l : Fin n), k ≠ l → ∀ w : Hdil, P k (P l w) = 0 := fun k l hkl w ↦ by
    have h0 : (Pi.single k 1 : Fin n → ℂ) * Pi.single l 1 = 0 := by
      ext j
      by_cases hjk : j = k
      · subst hjk; simp [Ne.symm hkl]
      · simp [hjk]
    have h1 : (P k * P l) w = 0 := by
      dsimp [P]; rw [← map_mul, h0, map_zero, zero_apply]
    exact h1
  have hstep : ∀ k : Fin n, ∃ (ξ : Hdil) (αk : ℂ),
      ‖ξ‖ = 1 ∧ P k ξ = ξ ∧ αk ≠ 0 ∧
      αk • x k = (√M : ℂ) • V₁.adjoint ξ ∧
      (star αk)⁻¹ • y k = (√M : ℂ) • V₂.adjoint ξ := by
    intro k
    let Lk : Submodule ℂ Hdil := LinearMap.range ((P k).comp V₂).toLinearMap
    have hLk_fd : FiniteDimensional ℂ Lk :=
      LinearMap.finiteDimensional_range ((P k).comp V₂).toLinearMap
    have : CompleteSpace Lk := FiniteDimensional.completeSpace ℂ Lk
    let pk : Hdil := (Lk.orthogonalProjectionOnto (V₁ (x k)) : Hdil)
    have hpk_mem : pk ∈ Lk := (Lk.orthogonalProjectionOnto (V₁ (x k))).2
    have hpk_ortho : ∀ w ∈ Lk, ⟪pk, w⟫_ℂ = ⟪V₁ (x k), w⟫_ℂ := fun w hw ↦ by
      have hmem_orth : V₁ (x k) - pk ∈ Lkᗮ := Lk.sub_starProjection_mem_orthogonal (V₁ (x k))
      have h0 : ⟪V₁ (x k) - pk, w⟫_ℂ = 0 := (Lk.mem_orthogonal' _).mp hmem_orth w hw
      rw [inner_sub_left, sub_eq_zero] at h0
      exact h0.symm
    have hpk_ne : pk ≠ 0 := by
      intro hpk0
      have hmem_yk : P k (V₂ (y k)) ∈ Lk := ⟨y k, rfl⟩
      have hinner0 : ⟪V₁ (x k), P k (V₂ (y k))⟫_ℂ = 0 := by
        rw [← hpk_ortho _ hmem_yk, hpk0, inner_zero_left]
      have hcontra : ⟪y k, y k⟫_ℂ * ⟪x k, x k⟫_ℂ = 0 := by
        calc ⟪y k, y k⟫_ℂ * ⟪x k, x k⟫_ℂ
            = ⟪x k, ⟪y k, y k⟫_ℂ • x k⟫_ℂ := by rw [inner_smul_right, mul_comm]
          _ = ⟪x k, Φ (Pi.single k 1) (y k)⟫_ℂ := by rw [rankOneSumCLM_single_one]
          _ = ⟪x k, (M : ℂ) • V₁.adjoint (P k (V₂ (y k)))⟫_ℂ := by rw [hΦ_dil]
          _ = (M : ℂ) * ⟪x k, V₁.adjoint (P k (V₂ (y k)))⟫_ℂ := inner_smul_right _ _ _
          _ = (M : ℂ) * ⟪V₁ (x k), P k (V₂ (y k))⟫_ℂ := by
                rw [ContinuousLinearMap.adjoint_inner_right]
          _ = 0 := by rw [hinner0, mul_zero]
      rcases mul_eq_zero.mp hcontra with hy0 | hx0
      · exact hy k (inner_self_eq_zero.mp hy0)
      · exact hx k (inner_self_eq_zero.mp hx0)
    let ξ : Hdil := (‖pk‖⁻¹ : ℂ) • pk
    have hξ_mem : ξ ∈ Lk := Lk.smul_mem _ hpk_mem
    have hξ_norm : ‖ξ‖ = 1 := by
      dsimp [ξ]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg pk),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hpk_ne)]
    obtain ⟨u₀, hu₀ : P k (V₂ u₀) = ξ⟩ := hξ_mem
    have hPξ : P k ξ = ξ := by
      rw [← hu₀]
      exact hP_idemp k (V₂ u₀)
    have hξ_perp : ∀ w ∈ Lk, ⟪ξ, w⟫_ℂ = 0 → ⟪V₁ (x k), w⟫_ℂ = 0 := by
      intro w hw hξw
      have h1 : (‖pk‖⁻¹ : ℂ) * ⟪pk, w⟫_ℂ = 0 := by
        have := hξw
        dsimp [ξ] at this
        rwa [inner_smul_left, map_inv₀, Complex.conj_ofReal] at this
      have h2 : ⟪pk, w⟫_ℂ = 0 := by
        rcases mul_eq_zero.mp h1 with hinv | hpk_w
        · exact absurd (inv_eq_zero.mp hinv)
            (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hpk_ne))
        · exact hpk_w
      rwa [← hpk_ortho w hw]
    have hV₁ξ : (M : ℂ) • V₁.adjoint ξ = ⟪y k, u₀⟫_ℂ • x k := by
      calc (M : ℂ) • V₁.adjoint ξ
          = (M : ℂ) • V₁.adjoint (P k (V₂ u₀)) := by rw [← hu₀]
        _ = Φ (Pi.single k 1) u₀ := (hΦ_dil (Pi.single k 1) u₀).symm
        _ = ⟪y k, u₀⟫_ℂ • x k := rankOneSumCLM_single_one x y k u₀
    let dk : ℂ := ⟪y k, u₀⟫_ℂ
    have hdk_inner : (M : ℂ) * ⟪x k, V₁.adjoint ξ⟫_ℂ = dk * ⟪x k, x k⟫_ℂ := by
      calc (M : ℂ) * ⟪x k, V₁.adjoint ξ⟫_ℂ
          = ⟪x k, (M : ℂ) • V₁.adjoint ξ⟫_ℂ := (inner_smul_right _ _ _).symm
        _ = ⟪x k, dk • x k⟫_ℂ := by rw [hV₁ξ]
        _ = dk * ⟪x k, x k⟫_ℂ := by rw [inner_smul_right, mul_comm]
    have hy_eq : y k = star dk • V₂.adjoint ξ := by
      refine ext_inner_right ℂ fun u ↦ ?_
      let wu : Hdil := P k (V₂ u) - ⟪ξ, P k (V₂ u)⟫_ℂ • ξ
      have hwu_mem : wu ∈ Lk := Lk.sub_mem ⟨u, rfl⟩ (Lk.smul_mem _ (Lk.smul_mem _ hpk_mem))
      have hwu_ortho : ⟪ξ, wu⟫_ℂ = 0 := by
        dsimp [wu]
        rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hξ_norm]
        simp
      have hx_wu : ⟪x k, V₁.adjoint wu⟫_ℂ = 0 := by
        rw [ContinuousLinearMap.adjoint_inner_right]
        exact hξ_perp wu hwu_mem hwu_ortho
      have hdecomp : P k (V₂ u) = ⟪ξ, V₂ u⟫_ℂ • ξ + wu := by
        have hP_inner : ⟪ξ, P k (V₂ u)⟫_ℂ = ⟪ξ, V₂ u⟫_ℂ := by
          calc ⟪ξ, P k (V₂ u)⟫_ℂ = ⟪(P k).adjoint ξ, V₂ u⟫_ℂ :=
                (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
            _ = ⟪P k ξ, V₂ u⟫_ℂ := by rw [hP_adj]
            _ = ⟪ξ, V₂ u⟫_ℂ := by rw [hPξ]
        dsimp [wu]
        rw [hP_inner, add_sub_cancel]
      have hPhi_u : ⟪y k, u⟫_ℂ • x k =
          ⟪ξ, V₂ u⟫_ℂ • ((M : ℂ) • V₁.adjoint ξ) + (M : ℂ) • V₁.adjoint wu := by
        calc ⟪y k, u⟫_ℂ • x k = Φ (Pi.single k 1) u := (rankOneSumCLM_single_one x y k u).symm
          _ = (M : ℂ) • V₁.adjoint (P k (V₂ u)) := hΦ_dil (Pi.single k 1) u
          _ = (M : ℂ) • V₁.adjoint (⟪ξ, V₂ u⟫_ℂ • ξ + wu) := by rw [hdecomp]
          _ = ⟪ξ, V₂ u⟫_ℂ • ((M : ℂ) • V₁.adjoint ξ) + (M : ℂ) • V₁.adjoint wu := by
                rw [map_add, map_smul, smul_add, smul_comm]
      have hinner_both : ⟪y k, u⟫_ℂ * ⟪x k, x k⟫_ℂ =
          (dk * ⟪V₂.adjoint ξ, u⟫_ℂ) * ⟪x k, x k⟫_ℂ := by
        have h1 := congrArg (fun z ↦ ⟪x k, z⟫_ℂ) hPhi_u
        rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, hx_wu, mul_zero, add_zero] at h1
        calc ⟪y k, u⟫_ℂ * ⟪x k, x k⟫_ℂ
            = ⟪ξ, V₂ u⟫_ℂ * ((M : ℂ) * ⟪x k, V₁.adjoint ξ⟫_ℂ) := h1
          _ = (dk * ⟪V₂.adjoint ξ, u⟫_ℂ) * ⟪x k, x k⟫_ℂ := by
              rw [hdk_inner, ContinuousLinearMap.adjoint_inner_left]
              ring
      have hxx_ne : ⟪x k, x k⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr (hx k)
      have hscal : ⟪y k, u⟫_ℂ = dk * ⟪V₂.adjoint ξ, u⟫_ℂ :=
        mul_right_cancel₀ hxx_ne hinner_both
      rw [hscal, inner_smul_left, starRingEnd_apply, star_star]
    have hdk_ne : dk ≠ 0 := by
      intro hdk0
      apply hy k
      rw [hy_eq, hdk0]
      simp
    have hsqrtM_ne : (√M : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hM_pos).ne'
    have hsqrtM_sq : (√M : ℂ) * (√M : ℂ) = (M : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hM_pos.le
    let αk : ℂ := dk / (√M : ℂ)
    have hαk_ne : αk ≠ 0 := div_ne_zero hdk_ne hsqrtM_ne
    refine ⟨ξ, αk, hξ_norm, hPξ, hαk_ne, ?_, ?_⟩
    · calc αk • x k = ((√M : ℂ)⁻¹) • (dk • x k) := by
            dsimp [αk]; rw [div_eq_inv_mul, smul_smul]
        _ = ((√M : ℂ)⁻¹) • ((M : ℂ) • V₁.adjoint ξ) := by rw [← hV₁ξ]
        _ = (((√M : ℂ)⁻¹) * (M : ℂ)) • V₁.adjoint ξ := by rw [smul_smul]
        _ = (√M : ℂ) • V₁.adjoint ξ := by
            congr 1
            rw [← hsqrtM_sq, ← mul_assoc, inv_mul_cancel₀ hsqrtM_ne, one_mul]
    · have hstar_inv : (star αk)⁻¹ = (√M : ℂ) / star dk := by
        dsimp [αk]
        rw [map_div₀, inv_div, Complex.conj_ofReal]
      calc (star αk)⁻¹ • y k = ((√M : ℂ) / star dk) • (star dk • V₂.adjoint ξ) := by
            rw [hstar_inv, hy_eq]
        _ = (((√M : ℂ) / star dk) * star dk) • V₂.adjoint ξ := by rw [smul_smul]
        _ = (√M : ℂ) • V₂.adjoint ξ := by
            congr 1
            exact div_mul_cancel₀ _ (star_ne_zero.mpr hdk_ne)
  choose ξ α hξ_norm hPξ hα_ne hαx hαy using hstep
  have hortho_ξ : Orthonormal ℂ ξ := by
    refine ⟨hξ_norm, fun k l hkl ↦ ?_⟩
    calc ⟪ξ k, ξ l⟫_ℂ = ⟪P k (ξ k), P l (ξ l)⟫_ℂ := by rw [hPξ k, hPξ l]
      _ = ⟪ξ k, (P k).adjoint (P l (ξ l))⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪ξ k, P k (P l (ξ l))⟫_ℂ := by rw [hP_adj k]
      _ = 0 := by rw [hP_ortho k l hkl, inner_zero_right]
  refine ⟨α, hα_ne, ?_, ?_⟩
  · rw [InnerProductSpace.isBesselFamily_iff]
    refine ⟨by positivity, fun u ↦ ⟨(hasSum_fintype _).summable, ?_⟩⟩
    rw [(hasSum_fintype _).tsum_eq]
    calc ∑ k : Fin n, ‖⟪α k • x k, u⟫_ℂ‖ ^ 2
        = ∑ k : Fin n, ‖⟪(√M : ℂ) • V₁.adjoint (ξ k), u⟫_ℂ‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [hαx k]
      _ = M * ∑ k : Fin n, ‖⟪ξ k, V₁ u⟫_ℂ‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [inner_smul_left, Complex.conj_ofReal,
              ContinuousLinearMap.adjoint_inner_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg M), mul_pow, Real.sq_sqrt hM_pos.le]
      _ ≤ M * ‖V₁ u‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (hortho_ξ.sum_inner_products_le (V₁ u)) hM_pos.le
      _ = M * ‖u‖ ^ 2 := by rw [hV₁.norm_map_of_map_zero (map_zero V₁)]
      _ ≤ (C * K) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hM_le (sq_nonneg _)
  · rw [InnerProductSpace.isBesselFamily_iff]
    refine ⟨by positivity, fun u ↦ ⟨(hasSum_fintype _).summable, ?_⟩⟩
    rw [(hasSum_fintype _).tsum_eq]
    calc ∑ k : Fin n, ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ ^ 2
        = ∑ k : Fin n, ‖⟪(√M : ℂ) • V₂.adjoint (ξ k), u⟫_ℂ‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [hαy k]
      _ = M * ∑ k : Fin n, ‖⟪ξ k, V₂ u⟫_ℂ‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [inner_smul_left, Complex.conj_ofReal,
              ContinuousLinearMap.adjoint_inner_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg M), mul_pow, Real.sq_sqrt hM_pos.le]
      _ ≤ M * ‖V₂ u‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (hortho_ξ.sum_inner_products_le (V₂ u)) hM_pos.le
      _ = M * ‖u‖ ^ 2 := by rw [hV₂.norm_map_of_map_zero (map_zero V₂)]
      _ ≤ (C * K) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hM_le (sq_nonneg _)

/-- Finite-dimensional Bessel rescaling for nonzero vectors (explicit constant $K = 2$):
if $\{x_k\}_{k=1}^n$ and $\{y_k\}_{k=1}^n$ are finite sequences of nonzero vectors in a
finite-dimensional complex Hilbert space $H$ satisfying
$\|\sum_{k=1}^n \varepsilon_k \langle y_k, u\rangle x_k\| \le C \|u\|$ for all $u \in H$ and
$|\varepsilon_k| \le 1$, then there exist nonzero scalars $\alpha_k \in \mathbb{C}$ such that
both $\{\alpha_k x_k\}_{k=1}^n$ and $\{\overline{\alpha}_k^{-1} y_k\}_{k=1}^n$ are
$2C$-Bessel. -/
theorem thm_main_2_nonzero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] {n : ℕ} (x y : Fin n → H)
    (hx : ∀ k : Fin n, x k ≠ 0) (hy : ∀ k : Fin n, y k ≠ 0) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ (u : H) (ε : Fin n → ℂ), (∀ k : Fin n, ‖ε k‖ ≤ 1) →
      ‖∑ k : Fin n, ε k • (⟪y k, u⟫_ℂ • x k)‖ ≤ C * ‖u‖) :
    ∃ α : Fin n → ℂ, (∀ k : Fin n, α k ≠ 0) ∧
      InnerProductSpace.IsBesselFamily ℂ (fun k ↦ α k • x k) (2 * C) ∧
      InnerProductSpace.IsBesselFamily ℂ (fun k ↦ (star (α k))⁻¹ • y k) (2 * C) := by
  rw [mul_comm 2 C]
  exact thm_main_2_nonzero_of_cb_bound x y hx hy hC zero_le_two hBound
    (thm_main_cb_two (rankOneSumCLM x y) (rankOneSumCLM_single_one_finrank hx hy)).2

private lemma sum_geom_quarter_fin_le (n : ℕ) :
    ∑ k : Fin n, ((1 / 4 : ℝ) ^ (k.1 : ℕ)) ≤ 2 := by
  have h1 : ∀ k : ℕ,
      ∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i + (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ k = 4 / 3 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  calc ∑ k : Fin n, ((1 / 4 : ℝ) ^ (k.1 : ℕ))
      = ∑ i ∈ Finset.range n, (1 / 4 : ℝ) ^ i := by
        rw [Fin.sum_univ_eq_sum_range]
    _ ≤ 4 / 3 := by
        linarith [h1 n, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) n]
    _ ≤ 2 := by norm_num

/-- Quantitative finite-dimensional Bessel rescaling: there exists an absolute constant $K > 0$
such that for every finite-dimensional complex Hilbert space $H$, every $n \in \mathbb{N}$, and all
finite sequences $\{x_k\}_{k=1}^n, \{y_k\}_{k=1}^n \subset H$ satisfying
$\|\sum_{k=1}^n \varepsilon_k \langle y_k, u\rangle x_k\| \le C \|u\|$ for all $u \in H$ and
$|\varepsilon_k| \le 1$ with $C > 0$, there exist nonzero scalars $\{\alpha_k\}_{k=1}^n$ such
that both $\{\alpha_k x_k\}_{k=1}^n$ and $\{\overline{\alpha}_k^{-1} y_k\}_{k=1}^n$ are
$CK$-Bessel. -/
theorem thm_main_2 :
    ∃ K : ℝ, 0 < K ∧ ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] [CompleteSpace H] (n : ℕ) (x y : Fin n → H) {C : ℝ},
      0 < C →
      (∀ (u : H) (ε : Fin n → ℂ), (∀ k : Fin n, ‖ε k‖ ≤ 1) →
        ‖∑ k : Fin n, ε k • (⟪y k, u⟫_ℂ • x k)‖ ≤ C * ‖u‖) →
      ∃ α : Fin n → ℂ, (∀ k : Fin n, α k ≠ 0) ∧
        InnerProductSpace.IsBesselFamily ℂ (fun k ↦ α k • x k) (C * K) ∧
        InnerProductSpace.IsBesselFamily ℂ (fun k ↦ (star (α k))⁻¹ • y k) (C * K) := by
  classical
  refine ⟨3, by norm_num, fun H _ _ _ _ n x y C hC hBound ↦ ?_⟩
  let S : Finset (Fin n) := Finset.univ.filter fun k ↦ x k ≠ 0 ∧ y k ≠ 0
  let e : Fin S.card ≃ S := (Finset.equivFin S).symm
  let x' : Fin S.card → H := fun i ↦ x (e i).1
  let y' : Fin S.card → H := fun i ↦ y (e i).1
  have hx' : ∀ i : Fin S.card, x' i ≠ 0 := fun i ↦ (Finset.mem_filter.mp (e i).2).2.1
  have hy' : ∀ i : Fin S.card, y' i ≠ 0 := fun i ↦ (Finset.mem_filter.mp (e i).2).2.2
  have hBound' : ∀ (u : H) (ε' : Fin S.card → ℂ), (∀ i : Fin S.card, ‖ε' i‖ ≤ 1) →
      ‖∑ i : Fin S.card, ε' i • (⟪y' i, u⟫_ℂ • x' i)‖ ≤ C * ‖u‖ := by
    intro u ε' hε'
    let ε : Fin n → ℂ := fun k ↦ if hk : k ∈ S then ε' (e.symm ⟨k, hk⟩) else 0
    have hε : ∀ k : Fin n, ‖ε k‖ ≤ 1 := fun k ↦ by
      dsimp [ε]
      split_ifs with hk
      · exact hε' _
      · simp
    have hsum_eq : ∑ k : Fin n, ε k • (⟪y k, u⟫_ℂ • x k) =
        ∑ i : Fin S.card, ε' i • (⟪y' i, u⟫_ℂ • x' i) := by
      calc ∑ k : Fin n, ε k • (⟪y k, u⟫_ℂ • x k)
          = ∑ k ∈ S, ε k • (⟪y k, u⟫_ℂ • x k) := by
              rw [← Finset.sum_subset (Finset.subset_univ S)]
              intro k _ hkS
              simp [ε, hkS]
        _ = ∑ s : S, ε s.1 • (⟪y s.1, u⟫_ℂ • x s.1) :=
              (Finset.sum_coe_sort S fun k ↦ ε k • (⟪y k, u⟫_ℂ • x k)).symm
        _ = ∑ i : Fin S.card, ε' i • (⟪y' i, u⟫_ℂ • x' i) := by
              refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).symm
              simp [ε, x', y']
    rw [← hsum_eq]
    exact hBound u ε hε
  obtain ⟨α', hα'_ne, hx'_bessel, hy'_bessel⟩ :=
    thm_main_2_nonzero x' y' hx' hy' hC.le hBound'
  let sC : ℝ := Real.sqrt (C / 2)
  have hsC_pos : 0 < sC := Real.sqrt_pos.mpr (by linarith)
  let α : Fin n → ℂ := fun k ↦
    if hk : k ∈ S then α' (e.symm ⟨k, hk⟩)
    else if x k = 0 then (((2 : ℝ) ^ (k.1 : ℕ) * (‖y k‖ + 1) / sC : ℝ) : ℂ)
    else ((sC / ((2 : ℝ) ^ (k.1 : ℕ) * (‖x k‖ + 1)) : ℝ) : ℂ)
  have hα_ne : ∀ k : Fin n, α k ≠ 0 := fun k ↦ by
    dsimp [α]
    split_ifs with hk hx0
    · exact hα'_ne _
    · exact Complex.ofReal_ne_zero.mpr (by positivity)
    · exact Complex.ofReal_ne_zero.mpr (by positivity)
  have htail_x : ∀ k ∉ S, ‖α k • x k‖ ≤ sC * (1 / 2 : ℝ) ^ (k.1 : ℕ) := by
    intro k hkS
    dsimp [α]
    split_ifs
    · simp_all
    · have hpos : 0 < (2 : ℝ) ^ (k.1 : ℕ) * (‖x k‖ + 1) := by positivity
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc sC / ((2 : ℝ) ^ (k.1 : ℕ) * (‖x k‖ + 1)) * ‖x k‖
          ≤ sC / ((2 : ℝ) ^ (k.1 : ℕ) * (‖x k‖ + 1)) * (‖x k‖ + 1) := by
            gcongr; linarith
        _ = sC * (1 / 2 : ℝ) ^ (k.1 : ℕ) := by
            rw [one_div, inv_pow]
            field_simp [hpos.ne']
  have htail_y : ∀ k ∉ S, ‖(star (α k))⁻¹ • y k‖ ≤ sC * (1 / 2 : ℝ) ^ (k.1 : ℕ) := by
    intro k hkS
    have hy0_of_hx : x k ≠ 0 → y k = 0 := by
      intro hxne
      by_contra hyne
      exact hkS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxne, hyne⟩)
    dsimp [α]
    split_ifs with hx0
    · have hpos : 0 < (2 : ℝ) ^ (k.1 : ℕ) * (‖y k‖ + 1) := by positivity
      simp only [Complex.conj_ofReal, norm_smul, norm_inv, Complex.norm_real]
      rw [Real.norm_of_nonneg (by positivity)]
      calc ((2 : ℝ) ^ (k.1 : ℕ) * (‖y k‖ + 1) / sC)⁻¹ * ‖y k‖
          ≤ ((2 : ℝ) ^ (k.1 : ℕ) * (‖y k‖ + 1) / sC)⁻¹ * (‖y k‖ + 1) := by
            gcongr; linarith
        _ = sC * (1 / 2 : ℝ) ^ (k.1 : ℕ) := by
            rw [one_div, inv_pow]
            field_simp [hpos.ne', hsC_pos.ne']
    · rw [hy0_of_hx hx0, smul_zero, norm_zero]
      positivity
  refine ⟨α, hα_ne, ?_, ?_⟩
  · rw [InnerProductSpace.isBesselFamily_iff]
    refine ⟨by positivity, fun u ↦ ⟨(hasSum_fintype _).summable, ?_⟩⟩
    rw [(hasSum_fintype _).tsum_eq,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ k ∈ S)]
    have hS_sum : ∑ k ∈ Finset.univ.filter (fun k ↦ k ∈ S), ‖⟪α k • x k, u⟫_ℂ‖ ^ 2 ≤
        (2 * C) * ‖u‖ ^ 2 := by
      have hfilt : Finset.univ.filter (fun k ↦ k ∈ S) = S := by ext k; simp
      rw [hfilt, ← Finset.sum_coe_sort S (fun k ↦ ‖⟪α k • x k, u⟫_ℂ‖ ^ 2)]
      have heq : ∑ s : S, ‖⟪α s.1 • x s.1, u⟫_ℂ‖ ^ 2 =
          ∑ i : Fin S.card, ‖⟪α' i • x' i, u⟫_ℂ‖ ^ 2 := by
        refine Fintype.sum_equiv e.symm _ _ fun s ↦ ?_
        simp [α, s.2, x']
      rw [heq, ← (hasSum_fintype _).tsum_eq]
      exact hx'_bessel.tsum_le u
    have hSc_sum : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬k ∈ S), ‖⟪α k • x k, u⟫_ℂ‖ ^ 2 ≤
        C * ‖u‖ ^ 2 := by
      calc ∑ k ∈ Finset.univ.filter (fun k ↦ ¬k ∈ S), ‖⟪α k • x k, u⟫_ℂ‖ ^ 2
          ≤ ∑ k ∈ Finset.univ.filter (fun k ↦ ¬k ∈ S),
              (sC * (1 / 2 : ℝ) ^ (k.1 : ℕ) * ‖u‖) ^ 2 := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkS : k ∉ S := (Finset.mem_filter.mp hk).2
            gcongr
            exact (norm_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (htail_x k hkS) (norm_nonneg u))
        _ ≤ ∑ k : Fin n, (sC * (1 / 2 : ℝ) ^ (k.1 : ℕ) * ‖u‖) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ sq_nonneg _)
        _ = (C / 2 * ‖u‖ ^ 2) * ∑ k : Fin n, ((1 / 4 : ℝ) ^ (k.1 : ℕ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hsq : sC ^ 2 = C / 2 := Real.sq_sqrt (by linarith)
            have hq : ((1 / 2 : ℝ) ^ (k.1 : ℕ)) ^ 2 = (1 / 4 : ℝ) ^ (k.1 : ℕ) := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            calc (sC * (1 / 2 : ℝ) ^ (k.1 : ℕ) * ‖u‖) ^ 2
                = sC ^ 2 * (((1 / 2 : ℝ) ^ (k.1 : ℕ)) ^ 2) * ‖u‖ ^ 2 := by ring
              _ = C / 2 * ‖u‖ ^ 2 * (1 / 4 : ℝ) ^ (k.1 : ℕ) := by rw [hsq, hq]; ring
        _ ≤ (C / 2 * ‖u‖ ^ 2) * 2 :=
            mul_le_mul_of_nonneg_left (sum_geom_quarter_fin_le n) (by positivity)
        _ = C * ‖u‖ ^ 2 := by ring
    linarith
  · rw [InnerProductSpace.isBesselFamily_iff]
    refine ⟨by positivity, fun u ↦ ⟨(hasSum_fintype _).summable, ?_⟩⟩
    rw [(hasSum_fintype _).tsum_eq,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ k ∈ S)]
    have hS_sum : ∑ k ∈ Finset.univ.filter (fun k ↦ k ∈ S),
        ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ ^ 2 ≤ (2 * C) * ‖u‖ ^ 2 := by
      have hfilt : Finset.univ.filter (fun k ↦ k ∈ S) = S := by ext k; simp
      rw [hfilt, ← Finset.sum_coe_sort S (fun k ↦ ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ ^ 2)]
      have heq : ∑ s : S, ‖⟪(star (α s.1))⁻¹ • y s.1, u⟫_ℂ‖ ^ 2 =
          ∑ i : Fin S.card, ‖⟪(star (α' i))⁻¹ • y' i, u⟫_ℂ‖ ^ 2 := by
        refine Fintype.sum_equiv e.symm _ _ fun s ↦ ?_
        simp [α, s.2, y']
      rw [heq, ← (hasSum_fintype _).tsum_eq]
      exact hy'_bessel.tsum_le u
    have hSc_sum : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬k ∈ S),
        ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ ^ 2 ≤ C * ‖u‖ ^ 2 := by
      calc ∑ k ∈ Finset.univ.filter (fun k ↦ ¬k ∈ S), ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ ^ 2
          ≤ ∑ k ∈ Finset.univ.filter (fun k ↦ ¬k ∈ S),
              (sC * (1 / 2 : ℝ) ^ (k.1 : ℕ) * ‖u‖) ^ 2 := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkS : k ∉ S := (Finset.mem_filter.mp hk).2
            gcongr
            exact (norm_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (htail_y k hkS) (norm_nonneg u))
        _ ≤ ∑ k : Fin n, (sC * (1 / 2 : ℝ) ^ (k.1 : ℕ) * ‖u‖) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ sq_nonneg _)
        _ = (C / 2 * ‖u‖ ^ 2) * ∑ k : Fin n, ((1 / 4 : ℝ) ^ (k.1 : ℕ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hsq : sC ^ 2 = C / 2 := Real.sq_sqrt (by linarith)
            have hq : ((1 / 2 : ℝ) ^ (k.1 : ℕ)) ^ 2 = (1 / 4 : ℝ) ^ (k.1 : ℕ) := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            calc (sC * (1 / 2 : ℝ) ^ (k.1 : ℕ) * ‖u‖) ^ 2
                = sC ^ 2 * (((1 / 2 : ℝ) ^ (k.1 : ℕ)) ^ 2) * ‖u‖ ^ 2 := by ring
              _ = C / 2 * ‖u‖ ^ 2 * (1 / 4 : ℝ) ^ (k.1 : ℕ) := by rw [hsq, hq]; ring
        _ ≤ (C / 2 * ‖u‖ ^ 2) * 2 :=
            mul_le_mul_of_nonneg_left (sum_geom_quarter_fin_le n) (by positivity)
        _ = C * ‖u‖ ^ 2 := by ring
    linarith

end FiniteDimRescaling

section InfiniteDimRescaling

private lemma tendsto_sum_range {f : ℕ → ℕ → ℝ} {l : ℕ → ℝ} :
    ∀ M : ℕ, (∀ k ∈ Finset.range M, Tendsto (fun m ↦ f m k) atTop (𝓝 (l k))) →
      Tendsto (fun m ↦ ∑ k ∈ Finset.range M, f m k) atTop (𝓝 (∑ k ∈ Finset.range M, l k))
  | 0, _ => by simp
  | M + 1, h => by
    simp_rw [Finset.sum_range_succ]
    exact (tendsto_sum_range M fun k hk ↦ h k (Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))).add
      (h M (Finset.mem_range.mpr (Nat.lt_succ_self M)))

private lemma exists_uniform_finset_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (x y : ℕ → H)
    (hConv : ∀ u : H, Summable (fun k : ℕ ↦ ⟪y k, u⟫_ℂ • x k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Finset ℕ) (ε : ℕ → ℂ), (∀ k : ℕ, ‖ε k‖ ≤ 1) →
      ∀ u : H, ‖∑ k ∈ F, ε k • (⟪y k, u⟫_ℂ • x k)‖ ≤ C * ‖u‖ := by
  let Idx := {p : Finset ℕ × (ℕ → ℂ) // ∀ k : ℕ, ‖p.2 k‖ ≤ 1}
  let T : Idx → H →L[ℂ] H := fun q ↦ ∑ k ∈ q.1.1,
    q.1.2 k • (ContinuousLinearMap.smulRight (InnerProductSpace.toDual ℂ H (y k)) (x k))
  have hT_apply : ∀ (q : Idx) (u : H),
      T q u = ∑ k ∈ q.1.1, q.1.2 k • (⟪y k, u⟫_ℂ • x k) := by
    intro q u
    dsimp [T]
    simp only [sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply]
  have hpt : ∀ u : H, ∃ Cu : ℝ, ∀ q : Idx, ‖T q u‖ ≤ Cu := by
    intro u
    let g : Idx → H →L[ℂ] ℂ := fun q ↦ InnerProductSpace.toDual ℂ H (T q u)
    have hg_pt : ∀ v : H, ∃ Cuv : ℝ, ∀ q : Idx, ‖g q v‖ ≤ Cuv := by
      intro v
      have hsum_v : Summable (fun k : ℕ ↦ ⟪v, ⟪y k, u⟫_ℂ • x k⟫_ℂ) :=
        (InnerProductSpace.toDual ℂ H v).summable (hConv u)
      have hsum_norm : Summable (fun k : ℕ ↦ ‖⟪v, ⟪y k, u⟫_ℂ • x k⟫_ℂ‖) :=
        summable_norm_iff.mpr hsum_v
      refine ⟨∑' k : ℕ, ‖⟪v, ⟪y k, u⟫_ℂ • x k⟫_ℂ‖, fun q ↦ ?_⟩
      have hgv : ‖g q v‖ = ‖⟪v, T q u⟫_ℂ‖ := by
        dsimp [g]
        rw [← inner_conj_symm, RCLike.norm_conj]
      rw [hgv, hT_apply, inner_sum]
      calc ‖∑ k ∈ q.1.1, ⟪v, q.1.2 k • (⟪y k, u⟫_ℂ • x k)⟫_ℂ‖
          ≤ ∑ k ∈ q.1.1, ‖⟪v, q.1.2 k • (⟪y k, u⟫_ℂ • x k)⟫_ℂ‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ q.1.1, ‖⟪v, ⟪y k, u⟫_ℂ • x k⟫_ℂ‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [inner_smul_right, norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (q.2 k)
        _ ≤ ∑' k : ℕ, ‖⟪v, ⟪y k, u⟫_ℂ • x k⟫_ℂ‖ :=
            hsum_norm.sum_le_tsum q.1.1 (fun _ _ ↦ norm_nonneg _)
    obtain ⟨Cu, hCu⟩ := banach_steinhaus hg_pt
    refine ⟨Cu, fun q ↦ ?_⟩
    have hnorm_eq : ‖T q u‖ = ‖g q‖ := by
      dsimp [g]
      exact ((InnerProductSpace.toDual ℂ H).norm_map (T q u)).symm
    rw [hnorm_eq]
    exact hCu q
  obtain ⟨C₀, hC₀⟩ := banach_steinhaus hpt
  refine ⟨max C₀ 1, by positivity, fun F ε hε u ↦ ?_⟩
  let q : Idx := ⟨(F, ε), hε⟩
  rw [← hT_apply q u]
  exact ((T q).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right ((hC₀ q).trans (le_max_left C₀ 1)) (norm_nonneg u))

/-- Unconditional series Bessel rescaling: suppose $\{x_k\}_{k=0}^\infty$ and
$\{y_k\}_{k=0}^\infty$ are sequences in a complex Hilbert space $H$ such that for every $u \in H$
the series $\sum_{k=0}^\infty \langle y_k, u\rangle x_k$ converges unconditionally. Then there
exists a sequence of nonzero complex numbers $\{\alpha_k\}_{k=0}^\infty$ such that both
$\{\alpha_k x_k\}_{k=0}^\infty$ and $\{\overline{\alpha}_k^{-1} y_k\}_{k=0}^\infty$ are Bessel
sequences. -/
theorem thm_main_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x y : ℕ → H) (hConv : ∀ u : H, Summable (fun k : ℕ ↦ ⟪y k, u⟫_ℂ • x k)) :
    ∃ α : ℕ → ℂ, (∀ k : ℕ, α k ≠ 0) ∧
      ∃ B : ℝ, 0 < B ∧
        InnerProductSpace.IsBesselFamily ℂ (fun k ↦ α k • x k) B ∧
        InnerProductSpace.IsBesselFamily ℂ (fun k ↦ (star (α k))⁻¹ • y k) B := by
  classical
  obtain ⟨C, hC_pos, hUnif⟩ := exists_uniform_finset_bound x y hConv
  obtain ⟨K, hK_pos, hFin⟩ := thm_main_2
  have hStepN : ∀ N : ℕ, ∃ αN : Fin N → ℂ, (∀ k : Fin N, αN k ≠ 0) ∧
      (∀ u : H, ∑ k : Fin N, ‖⟪αN k • x k.1, u⟫_ℂ‖ ^ 2 ≤ (C * K) * ‖u‖ ^ 2) ∧
      (∀ u : H, ∑ k : Fin N, ‖⟪(star (αN k))⁻¹ • y k.1, u⟫_ℂ‖ ^ 2 ≤ (C * K) * ‖u‖ ^ 2) := by
    intro N
    let gen : Fin (2 * N) → H := fun i ↦ if h : i.1 < N then x i.1 else y (i.1 - N)
    let HN : Submodule ℂ H := Submodule.span ℂ (Set.range gen)
    have hHN_fd : FiniteDimensional ℂ HN :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range gen)
    have : CompleteSpace HN := FiniteDimensional.completeSpace ℂ HN
    have hx_mem : ∀ k : Fin N, x k.1 ∈ HN := fun k ↦ by
      refine Submodule.subset_span ⟨⟨k.1, by omega⟩, ?_⟩
      simp [gen, k.2]
    have hy_mem : ∀ k : Fin N, y k.1 ∈ HN := fun k ↦ by
      refine Submodule.subset_span ⟨⟨N + k.1, by omega⟩, ?_⟩
      simp [gen, show ¬(N + k.1 < N) by omega]
    let xN : Fin N → HN := fun k ↦ ⟨x k.1, hx_mem k⟩
    let yN : Fin N → HN := fun k ↦ ⟨y k.1, hy_mem k⟩
    have hBoundN : ∀ (w : HN) (ε : Fin N → ℂ), (∀ k : Fin N, ‖ε k‖ ≤ 1) →
        ‖∑ k : Fin N, ε k • (⟪yN k, w⟫_ℂ • xN k)‖ ≤ C * ‖w‖ := by
      intro w ε hε
      let ε' : ℕ → ℂ := fun m ↦ if hm : m < N then ε ⟨m, hm⟩ else 0
      have hε' : ∀ m : ℕ, ‖ε' m‖ ≤ 1 := fun m ↦ by
        dsimp [ε']; split_ifs with hm
        · exact hε _
        · simp
      have hcoe : ((∑ k : Fin N, ε k • (⟪yN k, w⟫_ℂ • xN k) : HN) : H) =
          ∑ m ∈ Finset.range N, ε' m • (⟪y m, (w : H)⟫_ℂ • x m) := by
        rw [Submodule.coe_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [ε', k.2, xN, yN]
      change ‖((∑ k : Fin N, ε k • (⟪yN k, w⟫_ℂ • xN k) : HN) : H)‖ ≤ C * ‖(w : H)‖
      rw [hcoe]
      exact hUnif (Finset.range N) ε' hε' (w : H)
    obtain ⟨αN, hαN_ne, hxN_b, hyN_b⟩ := hFin HN N xN yN hC_pos hBoundN
    refine ⟨αN, hαN_ne, fun u ↦ ?_, fun u ↦ ?_⟩
    · let pu : HN := HN.orthogonalProjectionOnto u
      have hpu_norm : ‖pu‖ ≤ ‖u‖ :=
        (HN.orthogonalProjectionOnto.le_opNorm u).trans
          (mul_le_of_le_one_left (norm_nonneg u) HN.orthogonalProjectionOnto_norm_le)
      have hmem_orth : u - (pu : H) ∈ HNᗮ := HN.sub_starProjection_mem_orthogonal u
      have hinner_eq : ∀ k : Fin N, ⟪αN k • x k.1, u⟫_ℂ = ⟪αN k • xN k, pu⟫_ℂ := fun k ↦ by
        have h0 : ⟪((αN k • xN k : HN) : H), u - (pu : H)⟫_ℂ = 0 :=
          inner_eq_zero_symm.mp ((HN.mem_orthogonal' (u - (pu : H))).mp hmem_orth _
            (αN k • xN k).2)
        rw [inner_sub_right, sub_eq_zero] at h0
        exact h0
      calc ∑ k : Fin N, ‖⟪αN k • x k.1, u⟫_ℂ‖ ^ 2
          = ∑ k : Fin N, ‖⟪αN k • xN k, pu⟫_ℂ‖ ^ 2 :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hinner_eq k]
        _ ≤ (C * K) * ‖pu‖ ^ 2 := by rw [← (hasSum_fintype _).tsum_eq]; exact hxN_b.tsum_le pu
        _ ≤ (C * K) * ‖u‖ ^ 2 :=
            mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hpu_norm)
              (by positivity)
    · let pu : HN := HN.orthogonalProjectionOnto u
      have hpu_norm : ‖pu‖ ≤ ‖u‖ :=
        (HN.orthogonalProjectionOnto.le_opNorm u).trans
          (mul_le_of_le_one_left (norm_nonneg u) HN.orthogonalProjectionOnto_norm_le)
      have hmem_orth : u - (pu : H) ∈ HNᗮ := HN.sub_starProjection_mem_orthogonal u
      have hinner_eq : ∀ k : Fin N, ⟪(star (αN k))⁻¹ • y k.1, u⟫_ℂ =
          ⟪(star (αN k))⁻¹ • yN k, pu⟫_ℂ := fun k ↦ by
        have h0 : ⟪(((star (αN k))⁻¹ • yN k : HN) : H), u - (pu : H)⟫_ℂ = 0 :=
          inner_eq_zero_symm.mp ((HN.mem_orthogonal' (u - (pu : H))).mp hmem_orth _
            ((star (αN k))⁻¹ • yN k).2)
        rw [inner_sub_right, sub_eq_zero] at h0
        exact h0
      calc ∑ k : Fin N, ‖⟪(star (αN k))⁻¹ • y k.1, u⟫_ℂ‖ ^ 2
          = ∑ k : Fin N, ‖⟪(star (αN k))⁻¹ • yN k, pu⟫_ℂ‖ ^ 2 :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hinner_eq k]
        _ ≤ (C * K) * ‖pu‖ ^ 2 := by rw [← (hasSum_fintype _).tsum_eq]; exact hyN_b.tsum_le pu
        _ ≤ (C * K) * ‖u‖ ^ 2 :=
            mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hpu_norm)
              (by positivity)
  choose αN hαN_ne hαN_x hαN_y using hStepN
  let sCK : ℝ := Real.sqrt (C * K)
  have hsCK_pos : 0 < sCK := Real.sqrt_pos.mpr (mul_pos hC_pos hK_pos)
  let αTail : ℕ → ℂ := fun k ↦
    if x k = 0 then (((2 : ℝ) ^ k * (‖y k‖ + 1) / sCK : ℝ) : ℂ)
    else if y k = 0 then ((sCK / ((2 : ℝ) ^ k * (‖x k‖ + 1)) : ℝ) : ℂ)
    else 1
  let αSeq : ℕ → ℕ → ℂ := fun N k ↦
    if x k = 0 ∨ y k = 0 then αTail k
    else if hk : k < N then αN N ⟨k, hk⟩ else 1
  let a : ℕ → ℝ := fun k ↦
    if x k = 0 ∨ y k = 0 then ‖αTail k‖ else min (‖y k‖ / sCK) 1
  let b : ℕ → ℝ := fun k ↦
    if x k = 0 ∨ y k = 0 then ‖αTail k‖ else max (sCK / ‖x k‖) 1
  have hαTail_pos : ∀ k : ℕ, 0 < ‖αTail k‖ := fun k ↦ by
    dsimp [αTail]
    split_ifs with hx0 hy0
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; positivity
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; positivity
    · simp
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ by
    dsimp [a]; split_ifs with h0
    · exact hαTail_pos k
    · push Not at h0
      exact lt_min (div_pos (norm_pos_iff.mpr h0.2) hsCK_pos) zero_lt_one
  have hab_le : ∀ k : ℕ, a k ≤ b k := fun k ↦ by
    dsimp [a, b]; split_ifs with h0
    · exact le_rfl
    · exact (min_le_right _ 1).trans (le_max_right _ 1)
  have hMod_mem : ∀ N k : ℕ, ‖αSeq N k‖ ∈ Set.Icc (a k) (b k) := by
    intro N k
    dsimp [αSeq, a, b]
    split_ifs with h0 hk
    · exact ⟨le_rfl, le_rfl⟩
    · push Not at h0
      have hx_pos : 0 < ‖x k‖ := norm_pos_iff.mpr h0.1
      have hy_pos : 0 < ‖y k‖ := norm_pos_iff.mpr h0.2
      have h1 : ‖⟪αN N ⟨k, hk⟩ • x k, x k⟫_ℂ‖ ^ 2 ≤ (C * K) * ‖x k‖ ^ 2 :=
        (Finset.single_le_sum
          (f := fun j : Fin N ↦ ‖⟪αN N j • x j.1, x k⟫_ℂ‖ ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ (⟨k, hk⟩ : Fin N))).trans
          (hαN_x N (x k))
      have h1' : ‖αN N ⟨k, hk⟩‖ * ‖x k‖ ≤ sCK := by
        have hLHS : ‖⟪αN N ⟨k, hk⟩ • x k, x k⟫_ℂ‖ = ‖αN N ⟨k, hk⟩‖ * ‖x k‖ ^ 2 := by
          rw [inner_smul_left, norm_mul, Complex.norm_conj, inner_self_eq_norm_sq_to_K,
            norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
        rw [hLHS] at h1
        have hsq : (‖αN N ⟨k, hk⟩‖ * ‖x k‖) ^ 2 * ‖x k‖ ^ 2 ≤ sCK ^ 2 * ‖x k‖ ^ 2 := by
          calc (‖αN N ⟨k, hk⟩‖ * ‖x k‖) ^ 2 * ‖x k‖ ^ 2
              = (‖αN N ⟨k, hk⟩‖ * ‖x k‖ ^ 2) ^ 2 := by ring
            _ ≤ (C * K) * ‖x k‖ ^ 2 := h1
            _ = sCK ^ 2 * ‖x k‖ ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        have hsq' : (‖αN N ⟨k, hk⟩‖ * ‖x k‖) ^ 2 ≤ sCK ^ 2 :=
          le_of_mul_le_mul_right hsq (sq_pos_of_pos hx_pos)
        exact (sq_le_sq₀ (by positivity) hsCK_pos.le).mp hsq'
      have h2 : ‖⟪(star (αN N ⟨k, hk⟩))⁻¹ • y k, y k⟫_ℂ‖ ^ 2 ≤ (C * K) * ‖y k‖ ^ 2 :=
        (Finset.single_le_sum
          (f := fun j : Fin N ↦ ‖⟪(star (αN N j))⁻¹ • y j.1, y k⟫_ℂ‖ ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ (⟨k, hk⟩ : Fin N))).trans
          (hαN_y N (y k))
      have h2' : ‖αN N ⟨k, hk⟩‖⁻¹ * ‖y k‖ ≤ sCK := by
        have hLHS : ‖⟪(star (αN N ⟨k, hk⟩))⁻¹ • y k, y k⟫_ℂ‖ =
            ‖αN N ⟨k, hk⟩‖⁻¹ * ‖y k‖ ^ 2 := by
          rw [inner_smul_left, norm_mul, Complex.norm_conj, norm_inv, RCLike.star_def,
            Complex.norm_conj, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
            abs_of_nonneg (norm_nonneg _)]
        rw [hLHS] at h2
        have hsq : (‖αN N ⟨k, hk⟩‖⁻¹ * ‖y k‖) ^ 2 * ‖y k‖ ^ 2 ≤ sCK ^ 2 * ‖y k‖ ^ 2 := by
          calc (‖αN N ⟨k, hk⟩‖⁻¹ * ‖y k‖) ^ 2 * ‖y k‖ ^ 2
              = (‖αN N ⟨k, hk⟩‖⁻¹ * ‖y k‖ ^ 2) ^ 2 := by ring
            _ ≤ (C * K) * ‖y k‖ ^ 2 := h2
            _ = sCK ^ 2 * ‖y k‖ ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        have hsq' : (‖αN N ⟨k, hk⟩‖⁻¹ * ‖y k‖) ^ 2 ≤ sCK ^ 2 :=
          le_of_mul_le_mul_right hsq (sq_pos_of_pos hy_pos)
        exact (sq_le_sq₀ (by positivity) hsCK_pos.le).mp hsq'
      refine ⟨(min_le_left (‖y k‖ / sCK) 1).trans ?_,
        (le_max_left (sCK / ‖x k‖) 1).trans' ?_⟩
      · rw [div_le_iff₀ hsCK_pos]
        calc ‖y k‖ = ‖αN N ⟨k, hk⟩‖ * (‖αN N ⟨k, hk⟩‖⁻¹ * ‖y k‖) := by
              rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hαN_ne N ⟨k, hk⟩)), one_mul]
          _ ≤ ‖αN N ⟨k, hk⟩‖ * sCK := mul_le_mul_of_nonneg_left h2' (norm_nonneg _)
      · exact (le_div_iff₀ hx_pos).mpr h1'
    · simp only [norm_one]
      exact ⟨min_le_right _ 1, le_max_right _ 1⟩
  have hTail_x : ∀ k : ℕ, x k = 0 ∨ y k = 0 →
      ‖αTail k • x k‖ ≤ sCK * (1 / 2 : ℝ) ^ k := by
    intro k h0
    dsimp [αTail]
    split_ifs with hx0 hy0
    · rw [hx0, smul_zero, norm_zero]; positivity
    · have hpos : 0 < (2 : ℝ) ^ k * (‖x k‖ + 1) := by positivity
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc sCK / ((2 : ℝ) ^ k * (‖x k‖ + 1)) * ‖x k‖
          ≤ sCK / ((2 : ℝ) ^ k * (‖x k‖ + 1)) * (‖x k‖ + 1) := by gcongr; linarith
        _ = sCK * (1 / 2 : ℝ) ^ k := by rw [one_div, inv_pow]; field_simp [hpos.ne']
    · exfalso; rcases h0 with h | h <;> contradiction
  have hTail_y : ∀ k : ℕ, x k = 0 ∨ y k = 0 →
      ‖(star (αTail k))⁻¹ • y k‖ ≤ sCK * (1 / 2 : ℝ) ^ k := by
    intro k h0
    dsimp [αTail]
    split_ifs with hx0 hy0
    · have hpos : 0 < (2 : ℝ) ^ k * (‖y k‖ + 1) := by positivity
      simp only [Complex.conj_ofReal, norm_smul, norm_inv, Complex.norm_real]
      rw [Real.norm_of_nonneg (by positivity)]
      calc ((2 : ℝ) ^ k * (‖y k‖ + 1) / sCK)⁻¹ * ‖y k‖
          ≤ ((2 : ℝ) ^ k * (‖y k‖ + 1) / sCK)⁻¹ * (‖y k‖ + 1) := by gcongr; linarith
        _ = sCK * (1 / 2 : ℝ) ^ k := by
            rw [one_div, inv_pow]; field_simp [hpos.ne', hsCK_pos.ne']
    · rw [hy0, smul_zero, norm_zero]; positivity
    · exfalso; rcases h0 with h | h <;> contradiction
  let rSeq : ℕ → ∀ k : ℕ, Set.Icc (a k) (b k) := fun N k ↦ ⟨‖αSeq N k‖, hMod_mem N k⟩
  obtain ⟨r, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq rSeq
  let α : ℕ → ℂ := fun k ↦ ((r k).1 : ℂ)
  have hα_ne : ∀ k : ℕ, α k ≠ 0 := fun k ↦
    Complex.ofReal_ne_zero.mpr ((ha_pos k).trans_le (r k).2.1).ne'
  have hLim_mod : ∀ k : ℕ, Tendsto (fun m ↦ ‖αSeq (φ m) k‖) atTop (𝓝 (r k).1) := fun k ↦
    tendsto_subtype_rng.mp ((tendsto_pi_nhds.mp hφ_lim) k)
  refine ⟨α, hα_ne, 3 * (C * K), by positivity, ?_, ?_⟩
  · rw [InnerProductSpace.isBesselFamily_iff]
    refine ⟨by positivity, fun u ↦ ?_⟩
    have hrange_le : ∀ M : ℕ,
        ∑ k ∈ Finset.range M, ‖⟪α k • x k, u⟫_ℂ‖ ^ 2 ≤ (3 * (C * K)) * ‖u‖ ^ 2 := by
      intro M
      have htend : Tendsto
          (fun m ↦ ∑ k ∈ Finset.range M, ‖⟪αSeq (φ m) k • x k, u⟫_ℂ‖ ^ 2)
          atTop (𝓝 (∑ k ∈ Finset.range M, ‖⟪α k • x k, u⟫_ℂ‖ ^ 2)) := by
        refine tendsto_sum_range M fun k _ ↦ ?_
        have heq_m : ∀ m : ℕ,
            ‖⟪αSeq (φ m) k • x k, u⟫_ℂ‖ ^ 2 = ‖αSeq (φ m) k‖ ^ 2 * ‖⟪x k, u⟫_ℂ‖ ^ 2 := fun m ↦ by
          simp only [inner_smul_left, norm_mul, Complex.norm_conj, mul_pow]
        have heq_lim :
            ‖⟪α k • x k, u⟫_ℂ‖ ^ 2 = (r k).1 ^ 2 * ‖⟪x k, u⟫_ℂ‖ ^ 2 := by
          simp only [α, inner_smul_left, Complex.conj_ofReal, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg ((ha_pos k).trans_le (r k).2.1).le, mul_pow]
        simp_rw [heq_m, heq_lim]
        exact ((hLim_mod k).pow 2).mul_const _
      refine le_of_tendsto htend ?_
      filter_upwards [Filter.eventually_atTop.mpr ⟨M, fun _ h ↦ h⟩] with m hm
      have hMφ : M ≤ φ m := hm.trans (hφ_mono.id_le m)
      have hsub : ∑ k ∈ Finset.range M, ‖⟪αSeq (φ m) k • x k, u⟫_ℂ‖ ^ 2 ≤
          ∑ k ∈ Finset.range (φ m), ‖⟪αSeq (φ m) k • x k, u⟫_ℂ‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMφ) (fun _ _ _ ↦ sq_nonneg _)
      have hsplit : ∑ k ∈ Finset.range (φ m), ‖⟪αSeq (φ m) k • x k, u⟫_ℂ‖ ^ 2 =
          (∑ k ∈ (Finset.range (φ m)).filter (fun k ↦ ¬(x k = 0 ∨ y k = 0)),
            ‖⟪αSeq (φ m) k • x k, u⟫_ℂ‖ ^ 2) +
          (∑ k ∈ (Finset.range (φ m)).filter (fun k ↦ x k = 0 ∨ y k = 0),
            ‖⟪αSeq (φ m) k • x k, u⟫_ℂ‖ ^ 2) := by
        rw [add_comm]
        exact (Finset.sum_filter_add_sum_filter_not _ (fun k ↦ x k = 0 ∨ y k = 0) _).symm
      have hmain_part :
          ∑ k ∈ (Finset.range (φ m)).filter (fun k ↦ ¬(x k = 0 ∨ y k = 0)),
            ‖⟪αSeq (φ m) k • x k, u⟫_ℂ‖ ^ 2 ≤ (C * K) * ‖u‖ ^ 2 := by
        calc ∑ k ∈ (Finset.range (φ m)).filter (fun k ↦ ¬(x k = 0 ∨ y k = 0)),
              ‖⟪αSeq (φ m) k • x k, u⟫_ℂ‖ ^ 2
            = ∑ k ∈ Finset.range (φ m),
                if ¬(x k = 0 ∨ y k = 0) then ‖⟪αSeq (φ m) k • x k, u⟫_ℂ‖ ^ 2 else 0 :=
              Finset.sum_filter _ _
          _ = ∑ j : Fin (φ m),
                if ¬(x j.1 = 0 ∨ y j.1 = 0) then ‖⟪αSeq (φ m) j.1 • x j.1, u⟫_ℂ‖ ^ 2 else 0 :=
              (Fin.sum_univ_eq_sum_range _ (φ m)).symm
          _ ≤ ∑ j : Fin (φ m), ‖⟪αN (φ m) j • x j.1, u⟫_ℂ‖ ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              split_ifs with hp
              · exact sq_nonneg _
              · have hαeq : αSeq (φ m) j.1 = αN (φ m) j := by
                  dsimp [αSeq]; split_ifs
                  · rfl
                  · omega
                rw [hαeq]
          _ ≤ (C * K) * ‖u‖ ^ 2 := hαN_x (φ m) u
      have htail_part :
          ∑ k ∈ (Finset.range (φ m)).filter (fun k ↦ x k = 0 ∨ y k = 0),
            ‖⟪αSeq (φ m) k • x k, u⟫_ℂ‖ ^ 2 ≤ (2 * (C * K)) * ‖u‖ ^ 2 := by
        calc ∑ k ∈ (Finset.range (φ m)).filter (fun k ↦ x k = 0 ∨ y k = 0),
              ‖⟪αSeq (φ m) k • x k, u⟫_ℂ‖ ^ 2
            ≤ ∑ k ∈ (Finset.range (φ m)).filter (fun k ↦ x k = 0 ∨ y k = 0),
                (sCK * (1 / 2 : ℝ) ^ k * ‖u‖) ^ 2 := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk0 : x k = 0 ∨ y k = 0 := (Finset.mem_filter.mp hk).2
              have hαeq : αSeq (φ m) k = αTail k := by dsimp [αSeq]; split_ifs; rfl
              rw [hαeq]
              gcongr
              exact (norm_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right (hTail_x k hk0) (norm_nonneg u))
          _ ≤ ∑ k ∈ Finset.range (φ m), (sCK * (1 / 2 : ℝ) ^ k * ‖u‖) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ ↦ sq_nonneg _)
          _ = ((C * K) * ‖u‖ ^ 2) * ∑ j : Fin (φ m), ((1 / 4 : ℝ) ^ (j.1 : ℕ)) := by
              rw [Fin.sum_univ_eq_sum_range, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hsq : sCK ^ 2 = C * K := Real.sq_sqrt (by positivity)
              have hq : ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num
              calc (sCK * (1 / 2 : ℝ) ^ k * ‖u‖) ^ 2
                  = sCK ^ 2 * (((1 / 2 : ℝ) ^ k) ^ 2) * ‖u‖ ^ 2 := by ring
                _ = (C * K) * ‖u‖ ^ 2 * (1 / 4 : ℝ) ^ k := by rw [hsq, hq]; ring
          _ ≤ ((C * K) * ‖u‖ ^ 2) * 2 :=
              mul_le_mul_of_nonneg_left (sum_geom_quarter_fin_le (φ m)) (by positivity)
          _ = (2 * (C * K)) * ‖u‖ ^ 2 := by ring
      linarith
    have hsum : Summable (fun k : ℕ ↦ ‖⟪α k • x k, u⟫_ℂ‖ ^ 2) :=
      summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hrange_le
    exact ⟨hsum, hsum.tsum_le_of_sum_range_le hrange_le⟩
  · rw [InnerProductSpace.isBesselFamily_iff]
    refine ⟨by positivity, fun u ↦ ?_⟩
    have hrange_le : ∀ M : ℕ,
        ∑ k ∈ Finset.range M, ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ ^ 2 ≤ (3 * (C * K)) * ‖u‖ ^ 2 := by
      intro M
      have htend : Tendsto
          (fun m ↦ ∑ k ∈ Finset.range M, ‖⟪(star (αSeq (φ m) k))⁻¹ • y k, u⟫_ℂ‖ ^ 2)
          atTop (𝓝 (∑ k ∈ Finset.range M, ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ ^ 2)) := by
        refine tendsto_sum_range M fun k _ ↦ ?_
        have heq_m : ∀ m : ℕ,
            ‖⟪(star (αSeq (φ m) k))⁻¹ • y k, u⟫_ℂ‖ ^ 2 =
              (‖αSeq (φ m) k‖⁻¹) ^ 2 * ‖⟪y k, u⟫_ℂ‖ ^ 2 := fun m ↦ by
          simp only [inner_smul_left, norm_mul, Complex.norm_conj, norm_inv, RCLike.star_def,
            mul_pow]
        have heq_lim :
            ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ ^ 2 = ((r k).1⁻¹) ^ 2 * ‖⟪y k, u⟫_ℂ‖ ^ 2 := by
          simp only [α, inner_smul_left, RCLike.star_def, map_inv₀, Complex.conj_ofReal,
            norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg ((ha_pos k).trans_le (r k).2.1).le, mul_pow]
        simp_rw [heq_m, heq_lim]
        have hr_ne : (r k).1 ≠ 0 := ((ha_pos k).trans_le (r k).2.1).ne'
        exact (((hLim_mod k).inv₀ hr_ne).pow 2).mul_const _
      refine le_of_tendsto htend ?_
      filter_upwards [Filter.eventually_atTop.mpr ⟨M, fun _ h ↦ h⟩] with m hm
      have hMφ : M ≤ φ m := hm.trans (hφ_mono.id_le m)
      have hsub : ∑ k ∈ Finset.range M, ‖⟪(star (αSeq (φ m) k))⁻¹ • y k, u⟫_ℂ‖ ^ 2 ≤
          ∑ k ∈ Finset.range (φ m), ‖⟪(star (αSeq (φ m) k))⁻¹ • y k, u⟫_ℂ‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMφ) (fun _ _ _ ↦ sq_nonneg _)
      have hsplit : ∑ k ∈ Finset.range (φ m), ‖⟪(star (αSeq (φ m) k))⁻¹ • y k, u⟫_ℂ‖ ^ 2 =
          (∑ k ∈ (Finset.range (φ m)).filter (fun k ↦ ¬(x k = 0 ∨ y k = 0)),
            ‖⟪(star (αSeq (φ m) k))⁻¹ • y k, u⟫_ℂ‖ ^ 2) +
          (∑ k ∈ (Finset.range (φ m)).filter (fun k ↦ x k = 0 ∨ y k = 0),
            ‖⟪(star (αSeq (φ m) k))⁻¹ • y k, u⟫_ℂ‖ ^ 2) := by
        rw [add_comm]
        exact (Finset.sum_filter_add_sum_filter_not _ (fun k ↦ x k = 0 ∨ y k = 0) _).symm
      have hmain_part :
          ∑ k ∈ (Finset.range (φ m)).filter (fun k ↦ ¬(x k = 0 ∨ y k = 0)),
            ‖⟪(star (αSeq (φ m) k))⁻¹ • y k, u⟫_ℂ‖ ^ 2 ≤ (C * K) * ‖u‖ ^ 2 := by
        calc ∑ k ∈ (Finset.range (φ m)).filter (fun k ↦ ¬(x k = 0 ∨ y k = 0)),
              ‖⟪(star (αSeq (φ m) k))⁻¹ • y k, u⟫_ℂ‖ ^ 2
            = ∑ k ∈ Finset.range (φ m),
                if ¬(x k = 0 ∨ y k = 0) then ‖⟪(star (αSeq (φ m) k))⁻¹ • y k, u⟫_ℂ‖ ^ 2 else 0 :=
              Finset.sum_filter _ _
          _ = ∑ j : Fin (φ m),
                if ¬(x j.1 = 0 ∨ y j.1 = 0) then
                  ‖⟪(star (αSeq (φ m) j.1))⁻¹ • y j.1, u⟫_ℂ‖ ^ 2
                else 0 :=
              (Fin.sum_univ_eq_sum_range _ (φ m)).symm
          _ ≤ ∑ j : Fin (φ m), ‖⟪(star (αN (φ m) j))⁻¹ • y j.1, u⟫_ℂ‖ ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              split_ifs with hp
              · exact sq_nonneg _
              · have hαeq : αSeq (φ m) j.1 = αN (φ m) j := by
                  dsimp [αSeq]; split_ifs
                  · rfl
                  · omega
                rw [hαeq]
          _ ≤ (C * K) * ‖u‖ ^ 2 := hαN_y (φ m) u
      have htail_part :
          ∑ k ∈ (Finset.range (φ m)).filter (fun k ↦ x k = 0 ∨ y k = 0),
            ‖⟪(star (αSeq (φ m) k))⁻¹ • y k, u⟫_ℂ‖ ^ 2 ≤ (2 * (C * K)) * ‖u‖ ^ 2 := by
        calc ∑ k ∈ (Finset.range (φ m)).filter (fun k ↦ x k = 0 ∨ y k = 0),
              ‖⟪(star (αSeq (φ m) k))⁻¹ • y k, u⟫_ℂ‖ ^ 2
            ≤ ∑ k ∈ (Finset.range (φ m)).filter (fun k ↦ x k = 0 ∨ y k = 0),
                (sCK * (1 / 2 : ℝ) ^ k * ‖u‖) ^ 2 := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk0 : x k = 0 ∨ y k = 0 := (Finset.mem_filter.mp hk).2
              have hαeq : αSeq (φ m) k = αTail k := by dsimp [αSeq]; split_ifs; rfl
              rw [hαeq]
              gcongr
              exact (norm_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right (hTail_y k hk0) (norm_nonneg u))
          _ ≤ ∑ k ∈ Finset.range (φ m), (sCK * (1 / 2 : ℝ) ^ k * ‖u‖) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ ↦ sq_nonneg _)
          _ = ((C * K) * ‖u‖ ^ 2) * ∑ j : Fin (φ m), ((1 / 4 : ℝ) ^ (j.1 : ℕ)) := by
              rw [Fin.sum_univ_eq_sum_range, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hsq : sCK ^ 2 = C * K := Real.sq_sqrt (by positivity)
              have hq : ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num
              calc (sCK * (1 / 2 : ℝ) ^ k * ‖u‖) ^ 2
                  = sCK ^ 2 * (((1 / 2 : ℝ) ^ k) ^ 2) * ‖u‖ ^ 2 := by ring
                _ = (C * K) * ‖u‖ ^ 2 * (1 / 4 : ℝ) ^ k := by rw [hsq, hq]; ring
          _ ≤ ((C * K) * ‖u‖ ^ 2) * 2 :=
              mul_le_mul_of_nonneg_left (sum_geom_quarter_fin_le (φ m)) (by positivity)
          _ = (2 * (C * K)) * ‖u‖ ^ 2 := by ring
      linarith
    have hsum : Summable (fun k : ℕ ↦ ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ ^ 2) :=
      summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hrange_le
    exact ⟨hsum, hsum.tsum_le_of_sum_range_le hrange_le⟩

/-- Rescaling of unconditional Schauder frames: suppose $\{(x_k, y_k)\}_{k=0}^\infty$
is an unconditional Schauder frame in a complex Hilbert space $H$, i.e., every $u \in H$ admits
the unconditionally convergent expansion $u = \sum_{k=0}^\infty \langle y_k, u\rangle x_k$. Then
there exists a sequence of nonzero complex numbers $\{\alpha_k\}_{k=0}^\infty$ such that both
$\{\alpha_k x_k\}_{k=0}^\infty$ and $\{\overline{\alpha}_k^{-1} y_k\}_{k=0}^\infty$ are Hilbert
frames in $H$. -/
theorem thm_main {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x y : ℕ → H) (hFrame : ∀ u : H, HasSum (fun k : ℕ ↦ ⟪y k, u⟫_ℂ • x k) u) :
    ∃ (α : ℕ → ℂ) (A B : ℝ), (∀ k : ℕ, α k ≠ 0) ∧
      InnerProductSpace.IsHilbertFrame ℂ (fun k ↦ α k • x k) A B ∧
      InnerProductSpace.IsHilbertFrame ℂ (fun k ↦ (star (α k))⁻¹ • y k) A B := by
  obtain ⟨α, hα_ne, B₀, _, hx_b₀, hy_b₀⟩ := thm_main_1 x y (fun u ↦ (hFrame u).summable)
  let B : ℝ := max B₀ 1
  have hB_pos : 0 < B := by positivity
  have hB_ge_one : 1 ≤ B := le_max_right B₀ 1
  let A : ℝ := B⁻¹
  have hA_pos : 0 < A := inv_pos.mpr hB_pos
  have hAB : A ≤ B := (inv_le_one_of_one_le₀ hB_ge_one).trans hB_ge_one
  have hx_b : InnerProductSpace.IsBesselFamily ℂ (fun k ↦ α k • x k) B :=
    hx_b₀.mono (le_max_left B₀ 1)
  have hy_b : InnerProductSpace.IsBesselFamily ℂ (fun k ↦ (star (α k))⁻¹ • y k) B :=
    hy_b₀.mono (le_max_left B₀ 1)
  have hRescaledFrame : ∀ u : H,
      HasSum (fun k : ℕ ↦ ⟪(star (α k))⁻¹ • y k, u⟫_ℂ • (α k • x k)) u := by
    intro u
    have heq : (fun k : ℕ ↦ ⟪(star (α k))⁻¹ • y k, u⟫_ℂ • (α k • x k)) =
        (fun k : ℕ ↦ ⟪y k, u⟫_ℂ • x k) := by
      ext k
      rw [inner_smul_left, RCLike.star_def, map_inv₀, starRingEnd_self_apply,
        smul_smul, mul_comm ((α k)⁻¹), inv_mul_cancel_right₀ (hα_ne k)]
    rw [heq]
    exact hFrame u
  have hDualCS : ∀ u : H,
      (‖u‖ ^ 2) ^ 2 ≤
        (∑' k : ℕ, ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ ^ 2) *
          (∑' k : ℕ, ‖⟪α k • x k, u⟫_ℂ‖ ^ 2) := by
    intro u
    have hsum_inner : HasSum
        (fun k : ℕ ↦ ⟪(star (α k))⁻¹ • y k, u⟫_ℂ * ⟪u, α k • x k⟫_ℂ)
        ((‖u‖ : ℂ) ^ 2) := by
      have h1 := (InnerProductSpace.toDual ℂ H u).hasSum (hRescaledFrame u)
      simp only [InnerProductSpace.toDual_apply_apply, inner_smul_right,
        inner_self_eq_norm_sq_to_K] at h1
      have hfun : (fun k : ℕ ↦ ⟪(star (α k))⁻¹ • y k, u⟫_ℂ * ⟪u, α k • x k⟫_ℂ) =
          (fun k : ℕ ↦ ⟪(star (α k))⁻¹ • y k, u⟫_ℂ * (α k * ⟪u, x k⟫_ℂ)) := by
        ext k; rw [inner_smul_right]
      rw [hfun]
      exact h1
    have htend_norm : Tendsto
        (fun N : ℕ ↦ ‖∑ k ∈ Finset.range N, ⟪(star (α k))⁻¹ • y k, u⟫_ℂ * ⟪u, α k • x k⟫_ℂ‖ ^ 2)
        atTop (𝓝 ((‖u‖ ^ 2) ^ 2)) := by
      have h2 := hsum_inner.tendsto_sum_nat.norm.pow 2
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at h2
      exact h2
    have hcsN : ∀ N : ℕ,
        ‖∑ k ∈ Finset.range N, ⟪(star (α k))⁻¹ • y k, u⟫_ℂ * ⟪u, α k • x k⟫_ℂ‖ ^ 2 ≤
          (∑' k : ℕ, ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ ^ 2) *
            (∑' k : ℕ, ‖⟪α k • x k, u⟫_ℂ‖ ^ 2) := by
      intro N
      have htri : ‖∑ k ∈ Finset.range N, ⟪(star (α k))⁻¹ • y k, u⟫_ℂ * ⟪u, α k • x k⟫_ℂ‖ ≤
          ∑ k ∈ Finset.range N, ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ * ‖⟪α k • x k, u⟫_ℂ‖ := by
        calc ‖∑ k ∈ Finset.range N, ⟪(star (α k))⁻¹ • y k, u⟫_ℂ * ⟪u, α k • x k⟫_ℂ‖
            ≤ ∑ k ∈ Finset.range N, ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ * ⟪u, α k • x k⟫_ℂ‖ :=
              norm_sum_le _ _
          _ = ∑ k ∈ Finset.range N, ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ * ‖⟪α k • x k, u⟫_ℂ‖ := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [norm_mul, ← inner_conj_symm (α k • x k) u, RCLike.norm_conj]
      have hsq1 : ‖∑ k ∈ Finset.range N, ⟪(star (α k))⁻¹ • y k, u⟫_ℂ * ⟪u, α k • x k⟫_ℂ‖ ^ 2 ≤
          (∑ k ∈ Finset.range N, ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ * ‖⟪α k • x k, u⟫_ℂ‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ by positivity)).mpr htri
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
        (fun k ↦ ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖) (fun k ↦ ‖⟪α k • x k, u⟫_ℂ‖)
      have hyN : ∑ k ∈ Finset.range N, ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ ^ 2 ≤
          ∑' k : ℕ, ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ ^ 2 :=
        (hy_b.summable u).sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _)
      have hxN : ∑ k ∈ Finset.range N, ‖⟪α k • x k, u⟫_ℂ‖ ^ 2 ≤
          ∑' k : ℕ, ‖⟪α k • x k, u⟫_ℂ‖ ^ 2 :=
        (hx_b.summable u).sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _)
      calc ‖∑ k ∈ Finset.range N, ⟪(star (α k))⁻¹ • y k, u⟫_ℂ * ⟪u, α k • x k⟫_ℂ‖ ^ 2
          ≤ (∑ k ∈ Finset.range N, ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ * ‖⟪α k • x k, u⟫_ℂ‖) ^ 2 := hsq1
        _ ≤ (∑ k ∈ Finset.range N, ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ ^ 2) *
              (∑ k ∈ Finset.range N, ‖⟪α k • x k, u⟫_ℂ‖ ^ 2) := hcs
        _ ≤ (∑' k : ℕ, ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ ^ 2) *
              (∑' k : ℕ, ‖⟪α k • x k, u⟫_ℂ‖ ^ 2) :=
            mul_le_mul hyN hxN (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (tsum_nonneg fun _ ↦ sq_nonneg _)
    exact le_of_tendsto' htend_norm hcsN
  have hLower_x : ∀ u : H, A * ‖u‖ ^ 2 ≤ ∑' k : ℕ, ‖⟪α k • x k, u⟫_ℂ‖ ^ 2 := by
    intro u
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
      have h1 : (‖u‖ ^ 2) ^ 2 ≤ (B * ‖u‖ ^ 2) * (∑' k : ℕ, ‖⟪α k • x k, u⟫_ℂ‖ ^ 2) :=
        (hDualCS u).trans (mul_le_mul_of_nonneg_right (hy_b.tsum_le u)
          (tsum_nonneg fun _ ↦ sq_nonneg _))
      have hmul : ‖u‖ ^ 2 * ‖u‖ ^ 2 ≤ (B * (∑' k : ℕ, ‖⟪α k • x k, u⟫_ℂ‖ ^ 2)) * ‖u‖ ^ 2 := by
        linarith [show (‖u‖ ^ 2) ^ 2 = ‖u‖ ^ 2 * ‖u‖ ^ 2 by ring,
          show (B * ‖u‖ ^ 2) * (∑' k : ℕ, ‖⟪α k • x k, u⟫_ℂ‖ ^ 2) =
            (B * (∑' k : ℕ, ‖⟪α k • x k, u⟫_ℂ‖ ^ 2)) * ‖u‖ ^ 2 by ring]
      dsimp [A]
      rw [inv_mul_le_iff₀ hB_pos]
      exact le_of_mul_le_mul_right hmul hu_pos
  have hLower_y : ∀ u : H, A * ‖u‖ ^ 2 ≤ ∑' k : ℕ, ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ ^ 2 := by
    intro u
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
      have h1 : (‖u‖ ^ 2) ^ 2 ≤
          (∑' k : ℕ, ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ ^ 2) * (B * ‖u‖ ^ 2) :=
        (hDualCS u).trans (mul_le_mul_of_nonneg_left (hx_b.tsum_le u)
          (tsum_nonneg fun _ ↦ sq_nonneg _))
      have hmul : ‖u‖ ^ 2 * ‖u‖ ^ 2 ≤
          (B * (∑' k : ℕ, ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ ^ 2)) * ‖u‖ ^ 2 := by
        linarith [show (‖u‖ ^ 2) ^ 2 = ‖u‖ ^ 2 * ‖u‖ ^ 2 by ring,
          show (∑' k : ℕ, ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ ^ 2) * (B * ‖u‖ ^ 2) =
            (B * (∑' k : ℕ, ‖⟪(star (α k))⁻¹ • y k, u⟫_ℂ‖ ^ 2)) * ‖u‖ ^ 2 by ring]
      dsimp [A]
      rw [inv_mul_le_iff₀ hB_pos]
      exact le_of_mul_le_mul_right hmul hu_pos
  refine ⟨α, A, B, hα_ne,
    (InnerProductSpace.isHilbertFrame_iff).mpr ⟨hA_pos, hAB, fun u ↦
      ⟨hx_b.summable u, hLower_x u, hx_b.tsum_le u⟩⟩,
    (InnerProductSpace.isHilbertFrame_iff).mpr ⟨hA_pos, hAB, fun u ↦
      ⟨hy_b.summable u, hLower_y u, hy_b.tsum_le u⟩⟩⟩

/-- Canonical `NormedSpace.IsUnconditionalSchauderFrame` formulation of Theorem 1.1: if `(x, fun
k ↦ InnerProductSpace.toDual ℂ H (y k))` is an unconditional
Schauder frame of a complex Hilbert space $H$, then there exist nonzero scalars
$\{\alpha_k\}_{k=0}^\infty$ and frame bounds $0 < A \le B$ such that both $\{\alpha_k x_k\}$ and
$\{\overline{\alpha}_k^{-1} y_k\}$ are Hilbert frames in $H$. -/
theorem thm_main_isUnconditionalSchauderFrame {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (x y : ℕ → H)
    (hFrame : NormedSpace.IsUnconditionalSchauderFrame ℂ x
      (fun k ↦ InnerProductSpace.toDual ℂ H (y k))) :
    ∃ (α : ℕ → ℂ) (A B : ℝ), (∀ k : ℕ, α k ≠ 0) ∧
      InnerProductSpace.IsHilbertFrame ℂ (fun k ↦ α k • x k) A B ∧
      InnerProductSpace.IsHilbertFrame ℂ (fun k ↦ (star (α k))⁻¹ • y k) A B := by
  refine thm_main x y fun u ↦ ?_
  have hu := hFrame.hasSum u
  simp_rw [InnerProductSpace.toDual_apply_apply] at hu
  exact hu

/-- Canonical `StrongDual` formulation of Theorem 1.1: if `(x, yDual)` is an
unconditional Schauder frame of a complex Hilbert space $H$ with coefficient functionals
$y^{\ast}_k \in H^{\ast}$, then there exist nonzero scalars $\{\alpha_k\}_{k=0}^\infty$ and frame
bounds $0 < A \le B$ such that both $\{\alpha_k x_k\}$ and
$\{\overline{\alpha}_k^{-1} \Phi_H^{-1}(y^{\ast}_k)\}$ (via the Riesz representation isomorphism
$\Phi_H = \mathrm{toDual}$) are Hilbert frames in $H$. -/
theorem thm_main_strongDual {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (x : ℕ → H) (yDual : ℕ → StrongDual ℂ H)
    (hFrame : NormedSpace.IsUnconditionalSchauderFrame ℂ x yDual) :
    ∃ (α : ℕ → ℂ) (A B : ℝ), (∀ k : ℕ, α k ≠ 0) ∧
      InnerProductSpace.IsHilbertFrame ℂ (fun k ↦ α k • x k) A B ∧
      InnerProductSpace.IsHilbertFrame ℂ
        (fun k ↦ (star (α k))⁻¹ • (InnerProductSpace.toDual ℂ H).symm (yDual k)) A B := by
  have hEq :
      (fun k ↦ InnerProductSpace.toDual ℂ H ((InnerProductSpace.toDual ℂ H).symm (yDual k))) =
        yDual :=
    funext fun k ↦ (InnerProductSpace.toDual ℂ H).apply_symm_apply (yDual k)
  exact thm_main_isUnconditionalSchauderFrame x
    (fun k ↦ (InnerProductSpace.toDual ℂ H).symm (yDual k)) (hEq.symm ▸ hFrame)

end InfiniteDimRescaling

end Papers.arxiv_2508_02802

