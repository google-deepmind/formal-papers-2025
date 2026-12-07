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

public import PaperLib.Analysis.BanachLocalTheory.Kahane
public import PaperLib.Analysis.OperatorSpace.CompletelyBounded
public import Papers.arxiv_2508_02802.TraceNormRankOne

import PaperLib.Analysis.OperatorSpace.CStarAlgebra
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Complete Boundedness of Rank-One-Basis Maps on $\ell^\infty_n$

This module formalizes Sections 2.4--2.5 and Section 3 of Anton
Tselishchev, *Rescaling of unconditional Schauder frames in Hilbert spaces and completely bounded
maps* (`arXiv:2508.02802v1`): if $H$ is a finite-dimensional complex Hilbert space and
$\Phi : \ell^\infty_n \to B(H)$ is a bounded linear map such that $\Phi(e_k)$ has rank one for
every $1 \le k \le n$, then $\Phi$ is completely bounded with
$\|\Phi\|_{\mathrm{cb}} \le 2\|\Phi\|$.

## Main declarations

- `Papers.arxiv_2508_02802.rankOneSumCLM`: the bounded linear map
  $\Phi_{x,y} : (\mathrm{Fin}\, n \to \mathbb{C}) \to B(H)$ defined by
  $\Phi_{x,y}(a)u = \sum_{k} a(k)\langle y_k, u\rangle x_k$ (`\eqref{eq:2.4}`).
- `Papers.arxiv_2508_02802.rankOneSumCLM_single_one_finrank`: every basis image
  `rankOneSumCLM x y (Pi.single k 1)` has rank one when `x` and `y` are everywhere nonzero.
- `Papers.arxiv_2508_02802.exists_rankOne_basis_rep`,
  `Papers.arxiv_2508_02802.exists_rankOne_basis_rep_iff`: characterization of maps
  $\Phi : (\mathrm{Fin}\, n \to \mathbb{C}) \toL[ℂ] (H \toL[ℂ] H)$ whose basis images
  $\Phi(e_k)$ all have rank one as maps of the form `\eqref{eq:2.4}` with nonzero $x_k, y_k$.
- `Papers.arxiv_2508_02802.sum_norm_inner_mul_le_opNorm`: the unimodular-phase estimate
  $\sum_{k} |\langle y_k, u\rangle| |\langle v, x_k\rangle| \le \|\Phi\|\,\|u\|\,\|v\|$
  (`\eqref{eq:key_simple}`).
- `Papers.arxiv_2508_02802.sum_l2_inner_prod_le`: the Rademacher--Khintchine estimate
  $\sum_{k} \bigl(\sum_j |\langle y_k, u_j\rangle|^2\bigr)^{1/2}
  \bigl(\sum_i |\langle v_i, x_k\rangle|^2\bigr)^{1/2} \le 2\|\Phi\|\,
  \bigl(\sum_j \|u_j\|^2\bigr)^{1/2} \bigl(\sum_i \|v_i\|^2\bigr)^{1/2}$
  (`\eqref{eq:super_key_est}`).
- `Papers.arxiv_2508_02802.matrixNorm_pi_complex_entry_le`,
  `Papers.arxiv_2508_02802.matrixNorm_pi_complex_eq_iSup`: slice operator-norm identity
  $\|A\|_{M_m(\ell^\infty_n)} = \sup_{k} \|A_k\|_{\mathrm{op}}$ (`\eqref{eq:3.2}`).
- `Papers.arxiv_2508_02802.matrixNorm_map_rankOneSum_le`,
  `Papers.arxiv_2508_02802.norm_opAmplify_rankOneSum_le`,
  `Papers.arxiv_2508_02802.thm_main_cb_two`, `Papers.arxiv_2508_02802.thm_main_cb`:
  complete boundedness of $\Phi$ with $\|\Phi\|_{\mathrm{cb}} \le 2\|\Phi\|$.

## Source correspondence

- `unc_frames_rescaling_v8.tex`:
  - `\eqref{eq:2.4}`: `rankOneSumCLM`, `rankOneSumCLM_single_one_finrank`,
    `exists_rankOne_basis_rep`, `exists_rankOne_basis_rep_iff`.
  - `\eqref{eq:3.2}`: `matrixNorm_pi_complex_entry_le`, `matrixNorm_pi_complex_eq_iSup`.
  - `\eqref{eq:key_simple}`: `sum_norm_inner_mul_le_opNorm`.
  - `\eqref{eq:3.11}`--`\eqref{eq:super_key_est}`: `expect_norm_sum_units_sq`,
    `rademacherSecondMoment_hilbert`, `sum_l2_inner_prod_le`.
  - `\eqref{eq:key_to_prove}`, `\label{thm:main_cb}`: `matrixNorm_map_rankOneSum_le`,
    `norm_opAmplify_rankOneSum_le`, `thm_main_cb_two`, `thm_main_cb`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_02802

open Finset
open scoped BigOperators CStarAlgebra ENNReal InnerProductSpace Matrix NNReal

section Representation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Bounded linear map $\Phi_{x,y} : (\mathrm{Fin}\, n \to \mathbb{C}) \to B(H)$ defined by
$\Phi_{x,y}(a)u = \sum_{k} a(k)\langle y_k, u\rangle x_k$ (`\eqref{eq:2.4}`). -/
@[expose] def rankOneSumCLM {n : ℕ} (x y : Fin n → H) : (Fin n → ℂ) →L[ℂ] (H →L[ℂ] H) :=
  let vecCLM : (Fin n → ℂ) → H →L[ℂ] H := fun a ↦
    LinearMap.mkContinuous
      { toFun := fun u ↦ ∑ k : Fin n, a k • (⟪y k, u⟫_ℂ • x k)
        map_add' := fun u v ↦ by
          simp only [inner_add_right, add_smul, smul_add, Finset.sum_add_distrib]
        map_smul' := fun c u ↦ by
          simp only [inner_smul_right, RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_smul, ← mul_assoc, mul_comm (a k) c, ← smul_smul, ← smul_smul] }
      (∑ k : Fin n, ‖a k‖ * ‖y k‖ * ‖x k‖)
      (fun u ↦ by
        calc ‖∑ k : Fin n, a k • (⟪y k, u⟫_ℂ • x k)‖
            ≤ ∑ k : Fin n, ‖a k • (⟪y k, u⟫_ℂ • x k)‖ := norm_sum_le _ _
          _ ≤ ∑ k : Fin n, ‖a k‖ * ‖y k‖ * ‖x k‖ * ‖u‖ := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [norm_smul, norm_smul]
              calc ‖a k‖ * (‖⟪y k, u⟫_ℂ‖ * ‖x k‖)
                  ≤ ‖a k‖ * ((‖y k‖ * ‖u‖) * ‖x k‖) := by
                    gcongr
                    exact norm_inner_le_norm (y k) u
                _ = ‖a k‖ * ‖y k‖ * ‖x k‖ * ‖u‖ := by ring
          _ = (∑ k : Fin n, ‖a k‖ * ‖y k‖ * ‖x k‖) * ‖u‖ := by rw [← Finset.sum_mul])
  have hvec_apply : ∀ (a : Fin n → ℂ) (u : H),
      vecCLM a u = ∑ k : Fin n, a k • (⟪y k, u⟫_ℂ • x k) := fun _ _ ↦ rfl
  LinearMap.mkContinuous
    { toFun := vecCLM
      map_add' := fun a b ↦ by
        ext u
        simp [hvec_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        ext u
        simp [hvec_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
    (∑ k : Fin n, ‖y k‖ * ‖x k‖)
    (fun a ↦ by
      have h1 : ‖vecCLM a‖ ≤ ∑ k : Fin n, ‖a k‖ * ‖y k‖ * ‖x k‖ :=
        LinearMap.mkContinuous_norm_le _ (Finset.sum_nonneg fun _ _ ↦ by positivity) _
      calc ‖vecCLM a‖
          ≤ ∑ k : Fin n, ‖a k‖ * ‖y k‖ * ‖x k‖ := h1
        _ ≤ ∑ k : Fin n, ‖a‖ * ‖y k‖ * ‖x k‖ := by
            gcongr with k _
            exact norm_le_pi_norm a k
        _ = (∑ k : Fin n, ‖y k‖ * ‖x k‖) * ‖a‖ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring)

/-- Pointwise evaluation formula for `rankOneSumCLM`. -/
@[simp, grind =] theorem rankOneSumCLM_apply {n : ℕ} (x y : Fin n → H)
    (a : Fin n → ℂ) (u : H) :
    rankOneSumCLM x y a u = ∑ k : Fin n, a k • (⟪y k, u⟫_ℂ • x k) := rfl

/-- Evaluating `rankOneSumCLM x y` on the standard basis vector `Pi.single k 1`. -/
theorem rankOneSumCLM_single_one {n : ℕ} (x y : Fin n → H) (k : Fin n) (u : H) :
    rankOneSumCLM x y (Pi.single k 1) u = ⟪y k, u⟫_ℂ • x k := by
  rw [rankOneSumCLM_apply, Finset.sum_eq_single k
    (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp

/-- Any bounded linear map $\Phi : (\mathrm{Fin}\, n \to \mathbb{C}) \to B(H)$ into operators on a
complete complex inner product space $H$ such that $\Phi(e_k)$ has rank one for every $k$ has the
form $\Phi(a)u = \sum_k a(k)\langle y_k, u\rangle x_k$ with nonzero vectors $x_k, y_k \in H$. -/
theorem exists_rankOne_basis_rep [CompleteSpace H] {n : ℕ}
    (Φ : (Fin n → ℂ) →L[ℂ] (H →L[ℂ] H))
    (hRank : ∀ k : Fin n, Module.finrank ℂ (LinearMap.range (Φ (Pi.single k 1)).toLinearMap) = 1) :
    ∃ x y : Fin n → H,
      (∀ k : Fin n, x k ≠ 0) ∧
      (∀ k : Fin n, y k ≠ 0) ∧
      Φ = rankOneSumCLM x y := by
  have hsingle : ∀ k : Fin n, ∃ xk yk : H,
      xk ≠ 0 ∧ yk ≠ 0 ∧ ∀ u : H, Φ (Pi.single k 1) u = ⟪yk, u⟫_ℂ • xk := by
    intro k
    set Tk : H →L[ℂ] H := Φ (Pi.single k 1)
    have hfr : Module.finrank ℂ (LinearMap.range Tk.toLinearMap) = 1 := hRank k
    have : FiniteDimensional ℂ (LinearMap.range Tk.toLinearMap) :=
      Module.finite_of_finrank_pos (hfr ▸ zero_lt_one)
    have hnt : Nontrivial (LinearMap.range Tk.toLinearMap) :=
      Module.nontrivial_of_finrank_eq_succ hfr
    obtain ⟨w, hw⟩ := exists_ne (0 : LinearMap.range Tk.toLinearMap)
    set xk : H := w.1
    have hxk : xk ≠ 0 := fun h0 ↦ hw (Subtype.ext h0)
    have hle : Submodule.span ℂ ({xk} : Set H) ≤ LinearMap.range Tk.toLinearMap := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact w.2
    have hspan_eq : Submodule.span ℂ ({xk} : Set H) = LinearMap.range Tk.toLinearMap :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hxk, hfr])
    let φk : H →L[ℂ] ℂ :=
      ((⟪xk, xk⟫_ℂ)⁻¹) • ((InnerProductSpace.toDual ℂ H xk).comp Tk)
    obtain ⟨yk, hyk⟩ := (InnerProductSpace.toDual ℂ H).surjective φk
    have hTk_eq : ∀ u : H, Tk u = ⟪yk, u⟫_ℂ • xk := by
      intro u
      have hmem : Tk u ∈ Submodule.span ℂ ({xk} : Set H) := by
        rw [hspan_eq]; exact ⟨u, rfl⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have hinner : ⟪xk, Tk u⟫_ℂ = c * ⟪xk, xk⟫_ℂ := by
        rw [← hc, inner_smul_right, mul_comm]
      have hxx : ⟪xk, xk⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hxk
      have hc_eq : c = ⟪yk, u⟫_ℂ := by
        have h1 : ⟪yk, u⟫_ℂ = φk u := DFunLike.congr_fun hyk u
        rw [h1]
        simp only [φk, FunLike.coe_smul, ContinuousLinearMap.comp_apply,
          Pi.smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, hinner]
        field_simp [hxx]
      rw [← hc, hc_eq]
    have hyk_ne : yk ≠ 0 := by
      intro hy0
      have hTk0 : Tk = 0 := by
        ext u; rw [hTk_eq u, hy0]; simp
      have hlin0 : Tk.toLinearMap = 0 := by rw [hTk0]; rfl
      have hfr0 : Module.finrank ℂ (LinearMap.range Tk.toLinearMap) = 0 := by
        rw [hlin0, LinearMap.range_zero, finrank_bot]
      omega
    exact ⟨xk, yk, hxk, hyk_ne, hTk_eq⟩
  choose x y hx hy hxy using hsingle
  refine ⟨x, y, hx, hy, ?_⟩
  ext a u
  have ha : a = ∑ k : Fin n, a k • (Pi.single k 1 : Fin n → ℂ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc Φ a u = Φ (∑ k : Fin n, a k • (Pi.single k 1 : Fin n → ℂ)) u := by rw [← ha]
    _ = ∑ k : Fin n, a k • (Φ (Pi.single k 1) u) := by
        simp only [map_sum, map_smul, sum_apply, FunLike.coe_smul, Pi.smul_apply]
    _ = rankOneSumCLM x y a u := by
        rw [rankOneSumCLM_apply]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [hxy k u]

/-- For nonzero vectors `x` and `y`, every basis image `rankOneSumCLM x y (Pi.single k 1)` has
rank one. -/
theorem rankOneSumCLM_single_one_finrank {n : ℕ} {x y : Fin n → H}
    (hx : ∀ k : Fin n, x k ≠ 0) (hy : ∀ k : Fin n, y k ≠ 0) (k : Fin n) :
    Module.finrank ℂ (LinearMap.range (rankOneSumCLM x y (Pi.single k 1)).toLinearMap) = 1 := by
  have hrange : LinearMap.range (rankOneSumCLM x y (Pi.single k 1)).toLinearMap =
      Submodule.span ℂ ({x k} : Set H) := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      rw [ContinuousLinearMap.coe_coe, rankOneSumCLM_single_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      have hyy : ⟪y k, y k⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr (hy k)
      refine ⟨(⟪y k, y k⟫_ℂ)⁻¹ • y k, ?_⟩
      rw [ContinuousLinearMap.coe_coe, rankOneSumCLM_single_one, inner_smul_right,
        inv_mul_cancel₀ hyy, one_smul]
  rw [hrange, finrank_span_singleton (hx k)]

/-- A bounded linear map $\Phi : (\mathrm{Fin}\, n \to \mathbb{C}) \to B(H)$ into operators on a
complete complex inner product space $H$ maps every standard basis vector $e_k$ to a rank-one
operator if and only if $\Phi = \Phi_{x,y}$ for everywhere nonzero $x, y : \mathrm{Fin}\, n \to H$.
-/
theorem exists_rankOne_basis_rep_iff [CompleteSpace H] {n : ℕ}
    (Φ : (Fin n → ℂ) →L[ℂ] (H →L[ℂ] H)) :
    (∀ k : Fin n, Module.finrank ℂ (LinearMap.range (Φ (Pi.single k 1)).toLinearMap) = 1) ↔
      ∃ x y : Fin n → H,
        (∀ k : Fin n, x k ≠ 0) ∧ (∀ k : Fin n, y k ≠ 0) ∧ Φ = rankOneSumCLM x y := by
  refine ⟨exists_rankOne_basis_rep Φ, ?_⟩
  rintro ⟨x, y, hx, hy, rfl⟩ k
  exact rankOneSumCLM_single_one_finrank hx hy k

end Representation

section Estimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Unimodular-phase inequality** (`\eqref{eq:key_simple}`): if
$\Phi(a)u = \sum_k a(k)\langle y_k, u\rangle x_k$, then for all $u, v \in H$,
$\sum_{k=1}^n |\langle y_k, u\rangle| \cdot |\langle v, x_k\rangle| \le \|\Phi\|\,\|u\|\,\|v\|$.
-/
theorem sum_norm_inner_mul_le_opNorm {n : ℕ} (x y : Fin n → H)
    (Φ : (Fin n → ℂ) →L[ℂ] (H →L[ℂ] H)) (hΦ : Φ = rankOneSumCLM x y) (u v : H) :
    ∑ k : Fin n, ‖⟪y k, u⟫_ℂ‖ * ‖⟪v, x k⟫_ℂ‖ ≤ ‖Φ‖ * ‖u‖ * ‖v‖ := by
  let z : Fin n → ℂ := fun k ↦ ⟪y k, u⟫_ℂ * ⟪v, x k⟫_ℂ
  let a : Fin n → ℂ := fun k ↦
    if z k = 0 then 1 else star (z k) / (‖z k‖ : ℂ)
  have ha_norm : ‖a‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
    dsimp [a]
    split_ifs with hzk
    · simp
    · rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hzk)]
  have haz : ∀ k : Fin n, a k * z k = ((‖⟪y k, u⟫_ℂ‖ * ‖⟪v, x k⟫_ℂ‖ : ℝ) : ℂ) := by
    intro k
    dsimp [a]
    split_ifs with hzk
    · have hnorm0 : ‖z k‖ = 0 := norm_eq_zero.mpr hzk
      rw [norm_mul] at hnorm0
      rw [one_mul, hzk, hnorm0, Complex.ofReal_zero]
    · have hnz : (‖z k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hzk)
      calc (star (z k) / (‖z k‖ : ℂ)) * z k
          = (star (z k) * z k) / (‖z k‖ : ℂ) := div_mul_eq_mul_div _ _ _
        _ = ((‖z k‖ ^ 2 : ℝ) : ℂ) / (‖z k‖ : ℂ) := by
            rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
        _ = ((‖z k‖ : ℝ) : ℂ) := by
            rw [Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hnz]
        _ = ((‖⟪y k, u⟫_ℂ‖ * ‖⟪v, x k⟫_ℂ‖ : ℝ) : ℂ) := by
            rw [norm_mul, Complex.ofReal_mul]
  have hinner : ⟪v, Φ a u⟫_ℂ =
      ((∑ k : Fin n, ‖⟪y k, u⟫_ℂ‖ * ‖⟪v, x k⟫_ℂ‖ : ℝ) : ℂ) := by
    rw [hΦ, rankOneSumCLM_apply, inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, inner_smul_right, ← mul_assoc, ← haz k]
    dsimp [z]
    ring
  have hsum_nonneg : 0 ≤ ∑ k : Fin n, ‖⟪y k, u⟫_ℂ‖ * ‖⟪v, x k⟫_ℂ‖ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  calc ∑ k : Fin n, ‖⟪y k, u⟫_ℂ‖ * ‖⟪v, x k⟫_ℂ‖
      = ‖((∑ k : Fin n, ‖⟪y k, u⟫_ℂ‖ * ‖⟪v, x k⟫_ℂ‖ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hsum_nonneg]
    _ = ‖⟪v, Φ a u⟫_ℂ‖ := by rw [← hinner]
    _ ≤ ‖v‖ * ‖Φ a u‖ := norm_inner_le_norm v (Φ a u)
    _ ≤ ‖v‖ * (‖Φ a‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left ((Φ a).le_opNorm u) (norm_nonneg v)
    _ ≤ ‖v‖ * ((‖Φ‖ * ‖a‖) * ‖u‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Φ.le_opNorm a) (norm_nonneg u)) (norm_nonneg v)
    _ ≤ ‖v‖ * ((‖Φ‖ * 1) * ‖u‖) := by gcongr
    _ = ‖Φ‖ * ‖u‖ * ‖v‖ := by ring

/-- **Rademacher $L^2$ orthogonality in a Hilbert space**: for any finite family
$u_1, \dots, u_m \in H$, $\mathbb{E}_\varepsilon \|\sum_{j=1}^m \varepsilon_j u_j\|^2 =
\sum_{j=1}^m \|u_j\|^2$. -/
theorem expect_norm_sum_units_sq :
    ∀ {m : ℕ} (u : Fin m → H),
      (𝔼 ε : Fin m → ℤˣ, ‖∑ j : Fin m, ε j • u j‖ ^ 2) = ∑ j : Fin m, ‖u j‖ ^ 2
  | 0, u => by simp
  | m + 1, u => by
    let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    rw [TauCeti.expect_fin_succ_units u (fun w ↦ ‖w‖ ^ 2)]
    have hpar : ∀ ε : Fin m → ℤˣ,
        (‖∑ j : Fin m, ε j • u j.succ + u 0‖ ^ 2 +
          ‖∑ j : Fin m, ε j • u j.succ - u 0‖ ^ 2) / 2 =
        ‖∑ j : Fin m, ε j • u j.succ‖ ^ 2 + ‖u 0‖ ^ 2 := fun ε ↦ by
      have hp := parallelogram_law_with_norm ℝ (∑ j : Fin m, ε j • u j.succ) (u 0)
      linarith [sq (‖∑ j : Fin m, ε j • u j.succ + u 0‖),
        sq (‖∑ j : Fin m, ε j • u j.succ - u 0‖),
        sq (‖∑ j : Fin m, ε j • u j.succ‖), sq (‖u 0‖)]
    simp_rw [hpar]
    rw [Finset.expect_add_distrib,
      Finset.expect_const (Finset.univ_nonempty : (univ : Finset (Fin m → ℤˣ)).Nonempty),
      expect_norm_sum_units_sq (fun j : Fin m ↦ u j.succ), Fin.sum_univ_succ, add_comm]

/-- In a Hilbert space $H$, `TauCeti.rademacherSecondMoment u` equals
$\bigl(\sum_{j=1}^m \|u_j\|^2\bigr)^{1/2}$. -/
theorem rademacherSecondMoment_hilbert {m : ℕ} (u : Fin m → H) :
    TauCeti.rademacherSecondMoment u = (∑ j : Fin m, ‖u j‖ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [TauCeti.rademacherSecondMoment_def, expect_norm_sum_units_sq, Real.sqrt_eq_rpow]

private lemma expect_sum_fin {α : Type*} [Fintype α] {n : ℕ} (f : α → Fin n → ℝ) :
    (𝔼 a : α, ∑ k : Fin n, f a k) = ∑ k : Fin n, 𝔼 a : α, f a k := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_div]

/-- **Rademacher--Khintchine estimate** (`\eqref{eq:super_key_est}`): for all finite families
$\{u_j\}_{j=1}^m, \{v_i\}_{i=1}^m \subset H$,
$$
  \sum_{k=1}^n \Bigl(\sum_{j=1}^m |\langle y_k, u_j\rangle|^2\Bigr)^{1/2}
    \Bigl(\sum_{i=1}^m |\langle v_i, x_k\rangle|^2\Bigr)^{1/2}
  \le 2 \|\Phi\| \Bigl(\sum_{j=1}^m \|u_j\|^2\Bigr)^{1/2}
    \Bigl(\sum_{i=1}^m \|v_i\|^2\Bigr)^{1/2}.
$$ -/
theorem sum_l2_inner_prod_le {n m : ℕ} (x y : Fin n → H)
    (Φ : (Fin n → ℂ) →L[ℂ] (H →L[ℂ] H)) (hΦ : Φ = rankOneSumCLM x y)
    (u v : Fin m → H) :
    ∑ k : Fin n,
      (∑ j : Fin m, ‖⟪y k, u j⟫_ℂ‖ ^ 2) ^ (1 / 2 : ℝ) *
      (∑ i : Fin m, ‖⟪v i, x k⟫_ℂ‖ ^ 2) ^ (1 / 2 : ℝ) ≤
    2 * ‖Φ‖ *
      (∑ j : Fin m, ‖u j‖ ^ 2) ^ (1 / 2 : ℝ) *
      (∑ i : Fin m, ‖v i‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hpt : ∀ (ε δ : Fin m → ℤˣ),
      ∑ k : Fin n,
        ‖∑ j : Fin m, ε j • ⟪y k, u j⟫_ℂ‖ * ‖∑ i : Fin m, δ i • ⟪v i, x k⟫_ℂ‖ ≤
      ‖Φ‖ * ‖∑ j : Fin m, ε j • u j‖ * ‖∑ i : Fin m, δ i • v i‖ := by
    intro ε δ
    have hbase := sum_norm_inner_mul_le_opNorm x y Φ hΦ
      (∑ j : Fin m, ε j • u j) (∑ i : Fin m, δ i • v i)
    refine (le_of_eq ?_).trans hbase
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hy : ⟪y k, ∑ j : Fin m, ε j • u j⟫_ℂ = ∑ j : Fin m, ε j • ⟪y k, u j⟫_ℂ := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Units.smul_def, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ,
        inner_smul_right, zsmul_eq_mul]
    have hx : ⟪∑ i : Fin m, δ i • v i, x k⟫_ℂ = ∑ i : Fin m, δ i • ⟪v i, x k⟫_ℂ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Units.smul_def, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ,
        inner_smul_left, starRingEnd_apply, star_intCast, zsmul_eq_mul]
    rw [hy, hx]
  have hexp_δ : ∀ ε : Fin m → ℤˣ,
      ∑ k : Fin n,
        ‖∑ j : Fin m, ε j • ⟪y k, u j⟫_ℂ‖ *
          TauCeti.rademacherMomentKhintchine 1 (fun i ↦ ⟪v i, x k⟫_ℂ) ≤
      ‖Φ‖ * ‖∑ j : Fin m, ε j • u j‖ * TauCeti.rademacherMomentKhintchine 1 v := by
    intro ε
    have havg := Finset.expect_le_expect (s := (univ : Finset (Fin m → ℤˣ))) fun δ _ ↦ hpt ε δ
    have hlhs : (𝔼 δ : Fin m → ℤˣ, ∑ k : Fin n,
          ‖∑ j : Fin m, ε j • ⟪y k, u j⟫_ℂ‖ * ‖∑ i : Fin m, δ i • ⟪v i, x k⟫_ℂ‖) =
        ∑ k : Fin n, ‖∑ j : Fin m, ε j • ⟪y k, u j⟫_ℂ‖ *
          TauCeti.rademacherMomentKhintchine 1 (fun i ↦ ⟪v i, x k⟫_ℂ) := by
      rw [expect_sum_fin]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_expect, TauCeti.rademacherMoment_def_khintchine]
      simp
    have hrhs : (𝔼 δ : Fin m → ℤˣ,
          ‖Φ‖ * ‖∑ j : Fin m, ε j • u j‖ * ‖∑ i : Fin m, δ i • v i‖) =
        ‖Φ‖ * ‖∑ j : Fin m, ε j • u j‖ * TauCeti.rademacherMomentKhintchine 1 v := by
      rw [← Finset.mul_expect, TauCeti.rademacherMoment_def_khintchine]
      simp
    rwa [hlhs, hrhs] at havg
  have hexp_ε :
      ∑ k : Fin n,
        TauCeti.rademacherMomentKhintchine 1 (fun j ↦ ⟪y k, u j⟫_ℂ) *
          TauCeti.rademacherMomentKhintchine 1 (fun i ↦ ⟪v i, x k⟫_ℂ) ≤
      ‖Φ‖ * TauCeti.rademacherMomentKhintchine 1 u * TauCeti.rademacherMomentKhintchine 1 v := by
    have havg := Finset.expect_le_expect (s := (univ : Finset (Fin m → ℤˣ))) fun ε _ ↦ hexp_δ ε
    have hlhs : (𝔼 ε : Fin m → ℤˣ, ∑ k : Fin n,
          ‖∑ j : Fin m, ε j • ⟪y k, u j⟫_ℂ‖ *
            TauCeti.rademacherMomentKhintchine 1 (fun i ↦ ⟪v i, x k⟫_ℂ)) =
        ∑ k : Fin n, TauCeti.rademacherMomentKhintchine 1 (fun j ↦ ⟪y k, u j⟫_ℂ) *
          TauCeti.rademacherMomentKhintchine 1 (fun i ↦ ⟪v i, x k⟫_ℂ) := by
      rw [expect_sum_fin]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.expect_mul]
      congr 1
      rw [TauCeti.rademacherMoment_def_khintchine]
      simp
    have hrhs : (𝔼 ε : Fin m → ℤˣ,
          ‖Φ‖ * ‖∑ j : Fin m, ε j • u j‖ * TauCeti.rademacherMomentKhintchine 1 v) =
        ‖Φ‖ * TauCeti.rademacherMomentKhintchine 1 u * TauCeti.rademacherMomentKhintchine 1 v := by
      have h1 : ∀ ε : Fin m → ℤˣ,
          ‖Φ‖ * ‖∑ j : Fin m, ε j • u j‖ * TauCeti.rademacherMomentKhintchine 1 v =
            (‖Φ‖ * TauCeti.rademacherMomentKhintchine 1 v) * ‖∑ j : Fin m, ε j • u j‖ :=
        fun _ ↦ by ring
      simp_rw [h1]
      rw [← Finset.mul_expect, TauCeti.rademacherMoment_def_khintchine,
        TauCeti.rademacherMoment_def_khintchine]
      simp only [inv_one, Real.rpow_one]
      exact mul_right_comm _ _ _
    rwa [hlhs, hrhs] at havg
  have hkh_y : ∀ k : Fin n,
      (1 / √2) * (∑ j : Fin m, ‖⟪y k, u j⟫_ℂ‖ ^ 2) ^ (1 / 2 : ℝ) ≤
        TauCeti.rademacherMomentKhintchine 1 (fun j ↦ ⟪y k, u j⟫_ℂ) := fun k ↦ by
    have h :=
      PaperLib.BanachLocalTheory.one_div_sqrt_two_mul_norm_toLp_two_le_rademacherMoment_one
        (fun j : Fin m ↦ ⟪y k, u j⟫_ℂ)
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow (∑ j : Fin m, _)] at h
    simpa using h
  have hkh_x : ∀ k : Fin n,
      (1 / √2) * (∑ i : Fin m, ‖⟪v i, x k⟫_ℂ‖ ^ 2) ^ (1 / 2 : ℝ) ≤
        TauCeti.rademacherMomentKhintchine 1 (fun i ↦ ⟪v i, x k⟫_ℂ) := fun k ↦ by
    have h :=
      PaperLib.BanachLocalTheory.one_div_sqrt_two_mul_norm_toLp_two_le_rademacherMoment_one
        (fun i : Fin m ↦ ⟪v i, x k⟫_ℂ)
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow (∑ i : Fin m, _)] at h
    simpa using h
  have hlhs_lower :
      (1 / 2 : ℝ) * ∑ k : Fin n,
        (∑ j : Fin m, ‖⟪y k, u j⟫_ℂ‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∑ i : Fin m, ‖⟪v i, x k⟫_ℂ‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      ∑ k : Fin n,
        TauCeti.rademacherMomentKhintchine 1 (fun j ↦ ⟪y k, u j⟫_ℂ) *
          TauCeti.rademacherMomentKhintchine 1 (fun i ↦ ⟪v i, x k⟫_ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h1 := mul_le_mul (hkh_y k) (hkh_x k) (by positivity)
      (TauCeti.rademacherMoment_nonneg_khintchine 1 _)
    have hhalf : (1 / √2) * (1 / √2) = (1 / 2 : ℝ) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt zero_le_two]
    calc (1 / 2 : ℝ) * ((∑ j : Fin m, ‖⟪y k, u j⟫_ℂ‖ ^ 2) ^ (1 / 2 : ℝ) *
            (∑ i : Fin m, ‖⟪v i, x k⟫_ℂ‖ ^ 2) ^ (1 / 2 : ℝ))
        = ((1 / √2) * (∑ j : Fin m, ‖⟪y k, u j⟫_ℂ‖ ^ 2) ^ (1 / 2 : ℝ)) *
            ((1 / √2) * (∑ i : Fin m, ‖⟪v i, x k⟫_ℂ‖ ^ 2) ^ (1 / 2 : ℝ)) := by
            rw [← hhalf]; ring
      _ ≤ TauCeti.rademacherMomentKhintchine 1 (fun j ↦ ⟪y k, u j⟫_ℂ) *
            TauCeti.rademacherMomentKhintchine 1 (fun i ↦ ⟪v i, x k⟫_ℂ) := h1
  have hrhs_upper :
      ‖Φ‖ * TauCeti.rademacherMomentKhintchine 1 u * TauCeti.rademacherMomentKhintchine 1 v ≤
      ‖Φ‖ * (∑ j : Fin m, ‖u j‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∑ i : Fin m, ‖v i‖ ^ 2) ^ (1 / 2 : ℝ) := by
    have hu := TauCeti.rademacherMoment_one_le_rademacherSecondMoment u
    have hv := TauCeti.rademacherMoment_one_le_rademacherSecondMoment v
    rw [rademacherSecondMoment_hilbert] at hu hv
    have h1 : ‖Φ‖ * TauCeti.rademacherMomentKhintchine 1 u ≤
        ‖Φ‖ * (∑ j : Fin m, ‖u j‖ ^ 2) ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hu (norm_nonneg Φ)
    exact mul_le_mul h1 hv (TauCeti.rademacherMoment_nonneg_khintchine 1 v) (by positivity)
  linarith [hlhs_lower.trans (hexp_ε.trans hrhs_upper)]

/-- Coordinate slice operator norm bound (`\eqref{eq:3.2}`): for any matrix
$A \in M_m(\ell^\infty_n)$, $\|A_k\|_{\mathrm{op}} \le \|A\|_{M_m(\ell^\infty_n)}$. -/
theorem matrixNorm_pi_complex_entry_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) (Fin n → ℂ)) (k : Fin n) :
    Matrix.l2OpNorm (A.map fun f ↦ f k) ≤ OperatorSpace.matrixNorm ℂ m m A :=
  Pi.matrixNorm_proj_le (𝕜 := ℂ) (E := fun _ : Fin n ↦ ℂ) A k

/-- Coordinate slice operator norm identity (`\eqref{eq:3.2}`): for any matrix
$A \in M_m(\ell^\infty_n)$,
$\|A\|_{M_m(\ell^\infty_n)} = \sup_{1 \le k \le n} \|A_k\|_{\mathrm{op}}$. -/
theorem matrixNorm_pi_complex_eq_iSup {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) (Fin n → ℂ)) :
    OperatorSpace.matrixNorm ℂ m m A =
      ⨆ k : Fin n, Matrix.l2OpNorm (A.map fun f ↦ f k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [iSup, Set.range_eq_empty, Real.sSup_empty]
    exact le_antisymm
      ((Pi.matrixNorm_le_iff (𝕜 := ℂ) (E := fun _ : Fin 0 ↦ ℂ) A le_rfl).mpr
        fun k ↦ Fin.elim0 k)
      (OperatorSpace.matrixNorm_nonneg A)
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hbdd : BddAbove (Set.range fun k : Fin n ↦ Matrix.l2OpNorm (A.map fun f ↦ f k)) :=
      (Set.finite_range _).bddAbove
    have hr_nonneg : 0 ≤ ⨆ k : Fin n, Matrix.l2OpNorm (A.map fun f ↦ f k) :=
      le_ciSup_of_le hbdd ⟨0, hn⟩ (Matrix.l2OpNorm_nonneg _)
    refine le_antisymm ?_ (ciSup_le fun k ↦ matrixNorm_pi_complex_entry_le A k)
    refine (Pi.matrixNorm_le_iff (𝕜 := ℂ) (E := fun _ : Fin n ↦ ℂ) A hr_nonneg).mpr fun k ↦ ?_
    rw [OperatorSpace.matrixNorm_self]
    exact le_ciSup hbdd k

/-- Entrywise matrix norm bound (`\eqref{eq:key_to_prove}`): for any rank-one sum
$\Phi = \Phi_{x,y} : (\mathrm{Fin}\, n \to \mathbb{C}) \to B(H)$, every $m \in \mathbb{N}$, and
every $A \in M_m(\ell^\infty_n)$, $\|(\Phi(a_{ij}))\|_{M_m(B(H))} \le 2 \|\Phi\| \|A\|$. -/
theorem matrixNorm_map_rankOneSum_le {n : ℕ} (x y : Fin n → H)
    (Φ : (Fin n → ℂ) →L[ℂ] (H →L[ℂ] H)) (hΦ : Φ = rankOneSumCLM x y) (m : ℕ)
    (A : Matrix (Fin m) (Fin m) (Fin n → ℂ)) :
    OperatorSpace.matrixNorm ℂ m m (A.map Φ) ≤
      2 * ‖Φ‖ * OperatorSpace.matrixNorm ℂ m m A := by
  rw [ContinuousLinearMap.matrixNorm_apply m m (A.map Φ)]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by positivity) (OperatorSpace.matrixNorm_nonneg A)) fun u ↦ ?_
  let w : PiLp 2 (fun _ : Fin m ↦ H) := ContinuousLinearMap.blockCLM (A.map Φ) u
  have hinner_bound : ∀ v : PiLp 2 (fun _ : Fin m ↦ H),
      ‖⟪v, w⟫_ℂ‖ ≤ (2 * ‖Φ‖ * OperatorSpace.matrixNorm ℂ m m A * ‖u‖) * ‖v‖ := by
    intro v
    let Ak : Fin n → Matrix (Fin m) (Fin m) ℂ := fun k ↦ A.map fun f ↦ f k
    have hexpand : ⟪v, w⟫_ℂ = ∑ k : Fin n,
        Matrix.trace (Ak k *
          (rankOneMatrix (fun i : Fin m ↦ ⟪v i, x k⟫_ℂ) (fun j : Fin m ↦ ⟪y k, u j⟫_ℂ))ᵀ) := by
      rw [PiLp.inner_apply]
      have hwi : ∀ i : Fin m, ⟪v i, w i⟫_ℂ =
          ∑ j : Fin m, ∑ k : Fin n, A i j k * (⟪v i, x k⟫_ℂ * ⟪y k, u j⟫_ℂ) := fun i ↦ by
        have h1 : w i = ∑ j : Fin m, Φ (A i j) (u j) := by
          simp [w, ContinuousLinearMap.blockCLM_apply]
        rw [h1, inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hΦ, rankOneSumCLM_apply, inner_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [inner_smul_right, inner_smul_right]
        ring
      simp_rw [hwi]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        rankOneMatrix_apply, Ak, Matrix.map_apply]
      calc ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin n, A i j k * (⟪v i, x k⟫_ℂ * ⟪y k, u j⟫_ℂ)
          = ∑ j : Fin m, ∑ i : Fin m, ∑ k : Fin n, A i j k * (⟪v i, x k⟫_ℂ * ⟪y k, u j⟫_ℂ) :=
              Finset.sum_comm
        _ = ∑ j : Fin m, ∑ k : Fin n, ∑ i : Fin m, A i j k * (⟪v i, x k⟫_ℂ * ⟪y k, u j⟫_ℂ) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k : Fin n, ∑ j : Fin m, ∑ i : Fin m, A i j k * (⟪v i, x k⟫_ℂ * ⟪y k, u j⟫_ℂ) :=
              Finset.sum_comm
        _ = ∑ k : Fin n, ∑ i : Fin m, ∑ j : Fin m, A i j k * (⟪v i, x k⟫_ℂ * ⟪y k, u j⟫_ℂ) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hu_norm : (∑ j : Fin m, ‖u j‖ ^ 2) ^ (1 / 2 : ℝ) = ‖u‖ := by
      rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
    have hv_norm : (∑ i : Fin m, ‖v i‖ ^ 2) ^ (1 / 2 : ℝ) = ‖v‖ := by
      rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
    calc ‖⟪v, w⟫_ℂ‖
        ≤ ∑ k : Fin n, ‖Matrix.trace (Ak k *
            (rankOneMatrix (fun i : Fin m ↦ ⟪v i, x k⟫_ℂ)
              (fun j : Fin m ↦ ⟪y k, u j⟫_ℂ))ᵀ)‖ := by
            rw [hexpand]; exact norm_sum_le _ _
      _ ≤ ∑ k : Fin n, Matrix.l2OpNorm (Ak k) *
            ((∑ i : Fin m, ‖⟪v i, x k⟫_ℂ‖ ^ 2) ^ (1 / 2 : ℝ) *
              (∑ j : Fin m, ‖⟪y k, u j⟫_ℂ‖ ^ 2) ^ (1 / 2 : ℝ)) :=
            Finset.sum_le_sum fun k _ ↦
              norm_trace_mul_transpose_rankOneMatrix_le (Ak k) _ _
      _ ≤ ∑ k : Fin n, OperatorSpace.matrixNorm ℂ m m A *
            ((∑ j : Fin m, ‖⟪y k, u j⟫_ℂ‖ ^ 2) ^ (1 / 2 : ℝ) *
              (∑ i : Fin m, ‖⟪v i, x k⟫_ℂ‖ ^ 2) ^ (1 / 2 : ℝ)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [mul_comm ((∑ i : Fin m, ‖⟪v i, x k⟫_ℂ‖ ^ 2) ^ (1 / 2 : ℝ))]
            exact mul_le_mul_of_nonneg_right (matrixNorm_pi_complex_entry_le A k) (by positivity)
      _ = OperatorSpace.matrixNorm ℂ m m A *
            ∑ k : Fin n,
              (∑ j : Fin m, ‖⟪y k, u j⟫_ℂ‖ ^ 2) ^ (1 / 2 : ℝ) *
              (∑ i : Fin m, ‖⟪v i, x k⟫_ℂ‖ ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Finset.mul_sum]
      _ ≤ OperatorSpace.matrixNorm ℂ m m A *
            (2 * ‖Φ‖ * (∑ j : Fin m, ‖u j‖ ^ 2) ^ (1 / 2 : ℝ) *
              (∑ i : Fin m, ‖v i‖ ^ 2) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_l2_inner_prod_le x y Φ hΦ u v)
              (OperatorSpace.matrixNorm_nonneg A)
      _ = (2 * ‖Φ‖ * OperatorSpace.matrixNorm ℂ m m A * ‖u‖) * ‖v‖ := by
            rw [hu_norm, hv_norm]; ring
  by_cases hw0 : w = 0
  · change ‖w‖ ≤ 2 * ‖Φ‖ * OperatorSpace.matrixNorm ℂ m m A * ‖u‖
    rw [hw0, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (OperatorSpace.matrixNorm_nonneg A))
      (norm_nonneg u)
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hself := hinner_bound w
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _), sq] at hself
    exact le_of_mul_le_mul_right hself hw_pos

/-- Matrix amplification norm bound (`\eqref{eq:key_to_prove}`): for any rank-one sum
$\Phi = \Phi_{x,y} : (\mathrm{Fin}\, n \to \mathbb{C}) \to B(H)$ and every $m \ge 1$,
$\|\Phi_{(m)}\| \le 2 \|\Phi\|$. -/
theorem norm_opAmplify_rankOneSum_le {n : ℕ} (x y : Fin n → H)
    (Φ : (Fin n → ℂ) →L[ℂ] (H →L[ℂ] H)) (hΦ : Φ = rankOneSumCLM x y) (m : ℕ) :
    ‖Φ.opAmplify m m‖ ≤ 2 * ‖Φ‖ :=
  (ContinuousLinearMap.norm_opAmplify_le_iff Φ (by positivity)).mpr
    (matrixNorm_map_rankOneSum_le x y Φ hΦ m)

/-- Complete boundedness of rank-one-basis maps with explicit constant $K = 2$: if $H$ is a
complete complex inner product space and $\Phi : (\mathrm{Fin}\, n \to \mathbb{C}) \to B(H)$
is a bounded linear map such that $\Phi(e_k)$ has rank one for every $k \in \mathrm{Fin}\, n$,
then $\Phi$ is completely bounded with $\|\Phi\|_{\mathrm{cb}} \le 2\|\Phi\|$. -/
theorem thm_main_cb_two [CompleteSpace H] {n : ℕ}
    (Φ : (Fin n → ℂ) →L[ℂ] (H →L[ℂ] H))
    (hRank : ∀ k : Fin n, Module.finrank ℂ (LinearMap.range (Φ (Pi.single k 1)).toLinearMap) = 1) :
    Φ.IsCompletelyBounded ℂ ∧
      ∃ Ψ : CompletelyBoundedMap ℂ (Fin n → ℂ) (H →L[ℂ] H),
        Ψ.toContinuousLinearMap = Φ ∧ ‖Ψ‖ ≤ 2 * ‖Φ‖ := by
  obtain ⟨x, y, _, _, hΦ⟩ := exists_rankOne_basis_rep Φ hRank
  have hmat := matrixNorm_map_rankOneSum_le x y Φ hΦ
  have hcb : Φ.IsCompletelyBounded ℂ :=
    (ContinuousLinearMap.isCompletelyBounded_iff_exists_bound Φ).mpr ⟨2 * ‖Φ‖, by positivity, hmat⟩
  let Ψ : CompletelyBoundedMap ℂ (Fin n → ℂ) (H →L[ℂ] H) :=
    CompletelyBoundedMap.mkOfBound Φ (2 * ‖Φ‖) (by positivity) hmat
  refine ⟨hcb, Ψ, rfl, CompletelyBoundedMap.norm_mkOfBound_le Φ (2 * ‖Φ‖) (by positivity) _⟩

/-- Complete boundedness of rank-one-basis maps: there exists an absolute constant $K > 0$ such
that for every finite-dimensional complex Hilbert space $H$, every $n \in \mathbb{N}$, and every
bounded linear map $\Phi : (\mathrm{Fin}\, n \to \mathbb{C}) \to B(H)$ with rank-one basis
images $\Phi(e_k)$, $\Phi$ is completely bounded with $\|\Phi\|_{\mathrm{cb}} \le K \|\Phi\|$. -/
theorem thm_main_cb :
    ∃ K : ℝ, 0 < K ∧ ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] [CompleteSpace H] (n : ℕ)
      (Φ : (Fin n → ℂ) →L[ℂ] (H →L[ℂ] H)),
      (∀ k : Fin n, Module.finrank ℂ (LinearMap.range (Φ (Pi.single k 1)).toLinearMap) = 1) →
      Φ.IsCompletelyBounded ℂ ∧
        ∃ Ψ : CompletelyBoundedMap ℂ (Fin n → ℂ) (H →L[ℂ] H),
          Ψ.toContinuousLinearMap = Φ ∧ ‖Ψ‖ ≤ K * ‖Φ‖ :=
  ⟨2, zero_lt_two, fun _ _ _ _ _ _ Φ hRank ↦ thm_main_cb_two Φ hRank⟩

end Estimates

end Papers.arxiv_2508_02802
