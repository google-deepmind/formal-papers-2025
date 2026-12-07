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
public import Papers.arxiv_2508_02802.RankOneCompletelyBounded

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Finite-Rank Generalization and Clifford Spin-System Lower Bound

Formalization of Section 2.6, Remarks 2 and 3 of Anton Tselishchev, *Rescaling of unconditional
Schauder frames in Hilbert spaces and completely bounded maps* (`arXiv:2508.02802v1`):
- **Remark 2 (`thm_main_cb_rank_le`, `remark2_finite_rank_cb`)**: if
  $\mathrm{rank}\,\Phi(e_k) \le r$ for all $k$, then $\Phi$ is completely bounded with
  $\|\Phi\|_{\mathrm{cb}} \le 2\sqrt{r}\,\|\Phi\|$.
- **Remark 3 (`CliffordSpace`, `cliffordCLM`, `cliffordRealCLM`, `norm_opAmplify_cliffordCLM_ge`,
  `norm_opAmplify_cliffordCLM_real_ge`, `remark3_no_universal_cb_bound`)**: CAR / Clifford system
  on $\ell^2(\{0,1\}^n)$ with complex bound $\sqrt{n/2}\,\|\Phi_n\| \le \|(\Phi_n)_{(2^n)}\|$ and
  exact real-scalar bound $\sqrt{n}\,\|\Phi_n^{\mathbb{R}}\| \le \|(\Phi_n^{\mathbb{R}})_{(2^n)}\|$.

## Main declarations

- `Papers.arxiv_2508_02802.thm_main_cb_rank_le`,
  `Papers.arxiv_2508_02802.remark2_finite_rank_cb`: complete boundedness with
  $\|\Phi\|_{\mathrm{cb}} \le 2\sqrt{r}\,\|\Phi\|$ when $\mathrm{rank}\,\Phi(e_k) \le r$.
- `Papers.arxiv_2508_02802.CliffordSpace`, `Papers.arxiv_2508_02802.cliffordSign`,
  `Papers.arxiv_2508_02802.cliffordOp`, `Papers.arxiv_2508_02802.cliffordCLM`,
  `Papers.arxiv_2508_02802.norm_cliffordCLM_apply_le`,
  `Papers.arxiv_2508_02802.norm_cliffordCLM_le`,
  `Papers.arxiv_2508_02802.norm_cliffordCLM_real_le`,
  `Papers.arxiv_2508_02802.norm_cliffordCLM_real_apply_le`: $2^n$-dimensional complex Clifford /
  CAR spin representation with $\|\Phi_n\| \le \sqrt{2n}$ and $\|\Phi_n(b)\| \le \sqrt{n}\,\|b\|$.
- `Papers.arxiv_2508_02802.cliffordEquiv`, `Papers.arxiv_2508_02802.cliffordTestMatrix`,
  `Papers.arxiv_2508_02802.matrixNorm_cliffordTestMatrix_le`,
  `Papers.arxiv_2508_02802.matrixNorm_map_cliffordCLM_ge`,
  `Papers.arxiv_2508_02802.norm_opAmplify_cliffordCLM_ge`,
  `Papers.arxiv_2508_02802.remark3_no_universal_cb_bound`: complex Clifford amplification lower
  bound $\sqrt{n/2}\,\|\Phi_n\| \le \|(\Phi_n)_{(2^n)}\|$ and refutation of any universal
  complete-boundedness constant.
- `Papers.arxiv_2508_02802.cliffordRealCLM`,
  `Papers.arxiv_2508_02802.cliffordRealCLM_apply`,
  `Papers.arxiv_2508_02802.norm_cliffordRealCLM_apply_le`,
  `Papers.arxiv_2508_02802.norm_cliffordRealCLM_le`,
  `Papers.arxiv_2508_02802.cliffordRealTestMatrix`,
  `Papers.arxiv_2508_02802.cliffordRealTestMatrix_apply`,
  `Papers.arxiv_2508_02802.matrixNorm_cliffordRealTestMatrix_le`,
  `Papers.arxiv_2508_02802.matrixNorm_map_cliffordRealCLM_ge`,
  `Papers.arxiv_2508_02802.norm_opAmplify_cliffordCLM_real_ge`: real-scalar Clifford / CAR spin
  representation on $\ell^2(\{0,1\}^n, \mathbb{R})$ with $\|\Phi_n^{\mathbb{R}}\| \le \sqrt{n}$
  and exact lower bound $\sqrt{n}\,\|\Phi_n^{\mathbb{R}}\| \le \|(\Phi_n^{\mathbb{R}})_{(2^n)}\|$.

## Formalization notes

- Section 2.6 Remark 3 (`unc_frames_rescaling_v8.tex:275` of `arXiv:2508.02802v1`) states a
  $\sqrt{n}\,\|\Phi\|$ lower bound for maps $\Phi : \ell^\infty_n \to B(\mathbb{C}^{2^n})$.
  Over $\mathbb{C}$, every bounded $\mathbb{C}$-linear map on $\ell^\infty_2$ satisfies
  $\|\Phi\|_{\mathrm{cb}} = \|\Phi\|$ (formalized in `Remark3FinTwo.lean`), while complex
  Clifford spin systems satisfy $\sqrt{n/2}\,\|\Phi_n\| \le \|(\Phi_n)_{(2^n)}\|$
  (`norm_opAmplify_cliffordCLM_ge`) and real-scalar Clifford spin systems `cliffordRealCLM n`
  satisfy the exact $\sqrt{n}\,\|\Phi_n^{\mathbb{R}}\| \le \|(\Phi_n^{\mathbb{R}})_{(2^n)}\|$
  lower bound (`norm_opAmplify_cliffordCLM_real_ge`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_02802

open Finset
open scoped BigOperators CStarAlgebra ComplexConjugate ENNReal InnerProductSpace Matrix NNReal

private lemma ofLp_sum {ι α : Type*} [NormedAddCommGroup α] (s : Finset ι)
    (f : ι → WithLp 2 α) : (∑ i ∈ s, f i).ofLp = ∑ i ∈ s, (f i).ofLp := by
  let φ : WithLp 2 α →+ α :=
    { toFun := WithLp.ofLp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  exact map_sum φ f s

private lemma norm_le_of_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (w : E) {C : ℝ} (hC : 0 ≤ C) (h : ∀ v : E, ‖⟪v, w⟫_ℂ‖ ≤ C * ‖v‖) : ‖w‖ ≤ C := by
  by_cases hw0 : w = 0
  · simpa [hw0] using hC
  · have hself := h w
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _), sq] at hself
    exact le_of_mul_le_mul_right hself (norm_pos_iff.mpr hw0)

/-! ### Section 2.6, Remark 2: Finite-rank generalization (`rank Φ(e_k) ≤ r`) -/

section Remark2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma sum_norm_inner_basis_le {n : ℕ} (Φ : (Fin n → ℂ) →L[ℂ] (H →L[ℂ] H)) (u v : H) :
    ∑ k : Fin n, ‖⟪v, Φ (Pi.single k 1) u⟫_ℂ‖ ≤ ‖Φ‖ * ‖u‖ * ‖v‖ := by
  let z : Fin n → ℂ := fun k ↦ ⟪v, Φ (Pi.single k 1) u⟫_ℂ
  let a : Fin n → ℂ := fun k ↦ if z k = 0 then 1 else star (z k) / (‖z k‖ : ℂ)
  have ha_norm : ‖a‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
    dsimp [a]; split_ifs with hzk
    · simp
    · rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hzk)]
  have haz : ∀ k : Fin n, a k * z k = ((‖z k‖ : ℝ) : ℂ) := fun k ↦ by
    dsimp [a]; split_ifs with hzk
    · simp [hzk]
    · have hnz : (‖z k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hzk)
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hnz]
  have ha_decomp : a = ∑ k : Fin n, a k • (Pi.single k 1 : Fin n → ℂ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hinner : ⟪v, Φ a u⟫_ℂ = ((∑ k : Fin n, ‖z k‖ : ℝ) : ℂ) := by
    conv_lhs => rw [ha_decomp]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, inner_sum, inner_smul_right, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ ↦ haz k
  calc ∑ k : Fin n, ‖z k‖
      = ‖((∑ k : Fin n, ‖z k‖ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    _ = ‖⟪v, Φ a u⟫_ℂ‖ := by rw [← hinner]
    _ ≤ ‖v‖ * ‖Φ a u‖ := norm_inner_le_norm v (Φ a u)
    _ ≤ ‖v‖ * ((‖Φ‖ * ‖a‖) * ‖u‖) := mul_le_mul_of_nonneg_left ((Φ a).le_opNorm u |>.trans
        (mul_le_mul_of_nonneg_right (Φ.le_opNorm a) (norm_nonneg u))) (norm_nonneg v)
    _ ≤ ‖v‖ * ((‖Φ‖ * 1) * ‖u‖) := by gcongr
    _ = ‖Φ‖ * ‖u‖ * ‖v‖ := by ring

private lemma expect_sum_fin_real {α : Type*} [Fintype α] {n : ℕ} (f : α → Fin n → ℝ) :
    (𝔼 a : α, ∑ k : Fin n, f a k) = ∑ k : Fin n, 𝔼 a : α, f a k := by
  simp_rw [Fintype.expect_eq_sum_div_card]; rw [Finset.sum_comm]; simp_rw [Finset.sum_div]

private lemma rademacher_expect_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {m : ℕ} (v : Fin m → E) :
    (𝔼 ε : Fin m → ℤˣ, ‖∑ i : Fin m, ε i • v i‖) ≤ (∑ i : Fin m, ‖v i‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hv := TauCeti.rademacherMoment_one_le_rademacherSecondMoment v
  rw [TauCeti.rademacherMoment_def_khintchine, rademacherSecondMoment_hilbert] at hv
  simpa only [inv_one, Real.rpow_one] using hv

private lemma rademacher_l2_le_expect {m : ℕ} (w : Fin m → ℂ) :
    (1 / √2) * (∑ j : Fin m, ‖w j‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      𝔼 ε : Fin m → ℤˣ, ‖∑ j : Fin m, ε j • w j‖ := by
  have h := PaperLib.BanachLocalTheory.one_div_sqrt_two_mul_norm_toLp_two_le_rademacherMoment_one w
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow (∑ j : Fin m, _),
    TauCeti.rademacherMoment_def_khintchine] at h
  simpa using h

private lemma sum_frobenius_inner_basis_le {n m : ℕ}
    (Φ : (Fin n → ℂ) →L[ℂ] (H →L[ℂ] H)) (u v : Fin m → H) :
    ∑ k : Fin n, (∑ i : Fin m, ∑ j : Fin m, ‖⟪v i, Φ (Pi.single k 1) (u j)⟫_ℂ‖ ^ 2) ^
      (1 / 2 : ℝ) ≤
    2 * ‖Φ‖ * (∑ j : Fin m, ‖u j‖ ^ 2) ^ (1 / 2 : ℝ) *
      (∑ i : Fin m, ‖v i‖ ^ 2) ^ (1 / 2 : ℝ) := by
  let B : Fin n → Fin m → Fin m → ℂ := fun k i j ↦ ⟪v i, Φ (Pi.single k 1) (u j)⟫_ℂ
  have hpt : ∀ (ε δ : Fin m → ℤˣ),
      ∑ k : Fin n, ‖∑ j : Fin m, ε j • (∑ i : Fin m, δ i • B k i j)‖ ≤
      ‖Φ‖ * ‖∑ j : Fin m, ε j • u j‖ * ‖∑ i : Fin m, δ i • v i‖ := fun ε δ ↦ by
    refine (le_of_eq (Finset.sum_congr rfl fun k _ ↦ congrArg norm ?_)).trans
      (sum_norm_inner_basis_le Φ (∑ j : Fin m, ε j • u j) (∑ i : Fin m, δ i • v i))
    rw [sum_inner]; simp_rw [map_sum, inner_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
    rw [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_intCast,
      smul_eq_mul, smul_eq_mul]
    simp only [B]; ring
  have hexp_ε : ∀ δ : Fin m → ℤˣ,
      (1 / √2) * ∑ k : Fin n, (∑ j : Fin m, ‖∑ i : Fin m, δ i • B k i j‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      ‖Φ‖ * (∑ j : Fin m, ‖u j‖ ^ 2) ^ (1 / 2 : ℝ) * ‖∑ i : Fin m, δ i • v i‖ := fun δ ↦ by
    have havg := Finset.expect_le_expect (s := (univ : Finset (Fin m → ℤˣ))) fun ε _ ↦ hpt ε δ
    have hlhs : (1 / √2) *
          ∑ k : Fin n, (∑ j : Fin m, ‖∑ i : Fin m, δ i • B k i j‖ ^ 2) ^ (1 / 2 : ℝ) ≤
        𝔼 ε : Fin m → ℤˣ, ∑ k : Fin n, ‖∑ j : Fin m, ε j • (∑ i : Fin m, δ i • B k i j)‖ := by
      rw [expect_sum_fin_real, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ rademacher_l2_le_expect (fun j ↦ ∑ i, δ i • B k i j)
    have hrhs : (𝔼 ε : Fin m → ℤˣ,
          ‖Φ‖ * ‖∑ j : Fin m, ε j • u j‖ * ‖∑ i : Fin m, δ i • v i‖) ≤
        ‖Φ‖ * (∑ j : Fin m, ‖u j‖ ^ 2) ^ (1 / 2 : ℝ) * ‖∑ i : Fin m, δ i • v i‖ := by
      have h1 : ∀ ε : Fin m → ℤˣ,
          ‖Φ‖ * ‖∑ j : Fin m, ε j • u j‖ * ‖∑ i : Fin m, δ i • v i‖ =
          (‖Φ‖ * ‖∑ i : Fin m, δ i • v i‖) * ‖∑ j : Fin m, ε j • u j‖ := fun _ ↦ by ring
      simp_rw [h1, ← Finset.mul_expect]
      linarith [mul_le_mul_of_nonneg_left (rademacher_expect_norm_le u)
        (by positivity : 0 ≤ ‖Φ‖ * ‖∑ i : Fin m, δ i • v i‖)]
    exact hlhs.trans (havg.trans hrhs)
  have havg_δ := Finset.expect_le_expect (s := (univ : Finset (Fin m → ℤˣ))) fun δ _ ↦ hexp_ε δ
  have hlhs_δ : (1 / 2 : ℝ) *
        ∑ k : Fin n, (∑ i : Fin m, ∑ j : Fin m, ‖⟪v i, Φ (Pi.single k 1) (u j)⟫_ℂ‖ ^ 2) ^
          (1 / 2 : ℝ) ≤
      𝔼 δ : Fin m → ℤˣ, (1 / √2) *
        ∑ k : Fin n, (∑ j : Fin m, ‖∑ i : Fin m, δ i • B k i j‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Finset.mul_expect, expect_sum_fin_real, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    let w : Fin m → EuclideanSpace ℂ (Fin m) := fun i ↦ WithLp.toLp 2 (fun j ↦ B k i j)
    have hnorm_w : ∀ δ : Fin m → ℤˣ,
        (∑ j : Fin m, ‖∑ i : Fin m, δ i • B k i j‖ ^ 2) ^ (1 / 2 : ℝ) =
        ‖∑ i : Fin m, δ i • w i‖ := fun δ ↦ by
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow (∑ j : Fin m, _)]
      exact congrArg (· ^ (1 / 2 : ℝ)) (Finset.sum_congr rfl fun j _ ↦ by simp [w, Units.smul_def])
    simp_rw [hnorm_w]
    have hkh :=
      PaperLib.BanachLocalTheory.one_div_sqrt_two_mul_rademacherSecondMoment_le_rademacherMoment_one
        w
    rw [rademacherSecondMoment_hilbert, TauCeti.rademacherMoment_def_khintchine] at hkh
    simp only [inv_one, Real.rpow_one] at hkh
    have hsum_w : (∑ i : Fin m, ‖w i‖ ^ 2) ^ (1 / 2 : ℝ) =
        (∑ i : Fin m, ∑ j : Fin m, ‖⟪v i, Φ (Pi.single k 1) (u j)⟫_ℂ‖ ^ 2) ^ (1 / 2 : ℝ) :=
      congrArg (· ^ (1 / 2 : ℝ)) (Finset.sum_congr rfl fun i _ ↦ by
        simp [w, B, EuclideanSpace.norm_sq_eq])
    rw [hsum_w] at hkh
    have hhalf : (1 / 2 : ℝ) = (1 / √2) * (1 / √2) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt zero_le_two]
    nth_rw 1 [hhalf]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hkh (by positivity)
  have hrhs_δ : (𝔼 δ : Fin m → ℤˣ,
        ‖Φ‖ * (∑ j : Fin m, ‖u j‖ ^ 2) ^ (1 / 2 : ℝ) * ‖∑ i : Fin m, δ i • v i‖) ≤
      ‖Φ‖ * (∑ j : Fin m, ‖u j‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∑ i : Fin m, ‖v i‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Finset.mul_expect]
    exact mul_le_mul_of_nonneg_left (rademacher_expect_norm_le v) (by positivity)
  linarith [hlhs_δ.trans (havg_δ.trans hrhs_δ)]

private lemma norm_trace_mul_transpose_rank_le {m r : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (T : H →L[ℂ] H)
    (hRank : Module.rank ℂ (LinearMap.range T.toLinearMap) ≤ (r : Cardinal))
    (u v : Fin m → H) :
    let B : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j ↦ ⟪v i, T (u j)⟫_ℂ
    ‖Matrix.trace (A * Bᵀ)‖ ≤ √(r : ℝ) * Matrix.l2OpNorm A *
      (∑ i : Fin m, ∑ j : Fin m, ‖B i j‖ ^ 2) ^ (1 / 2 : ℝ) := by
  intro B
  have hfinT : Module.Finite ℂ (LinearMap.range T.toLinearMap) :=
    Module.rank_lt_aleph0_iff.mp (hRank.trans_lt (Cardinal.natCast_lt_aleph0 (n := r)))
  have hfrT : Module.finrank ℂ (LinearMap.range T.toLinearMap) ≤ r := by
    rw [← Nat.cast_le (α := Cardinal), Module.finrank_eq_rank]; exact hRank
  let TB := Matrix.toEuclideanRectCLM B
  let R : Submodule ℂ (EuclideanSpace ℂ (Fin m)) := LinearMap.range TB.toLinearMap
  let L : LinearMap.range T.toLinearMap →ₗ[ℂ] EuclideanSpace ℂ (Fin m) :=
    { toFun := fun z ↦ WithLp.toLp 2 (fun i : Fin m ↦ ⟪v i, (z : H)⟫_ℂ)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have hRle : R ≤ LinearMap.range L := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨T (∑ j : Fin m, x.ofLp j • u j), ⟨_, rfl⟩⟩, ?_⟩; ext i
    change (WithLp.toLp 2 (fun i ↦ ⟪v i, T (∑ j : Fin m, x.ofLp j • u j)⟫_ℂ)).ofLp i =
      (TB x).ofLp i
    simp only [map_sum, map_smul, inner_sum, inner_smul_right]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  set d : ℕ := Module.finrank ℂ R
  have hd_le : d ≤ r :=
    (Submodule.finrank_mono hRle).trans ((LinearMap.finrank_range_le L).trans hfrT)
  let b := stdOrthonormalBasis ℂ R
  let e : Fin m → EuclideanSpace ℂ (Fin m) := fun j ↦ EuclideanSpace.single j (1 : ℂ)
  have hTBe : ∀ i j : Fin m, (TB (e j)).ofLp i = B i j := fun i j ↦ by
    change ∑ j' : Fin m, B i j' * (e j).ofLp j' = B i j
    rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [e, hj'])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp [e]
  let y : Fin m → R := fun j ↦ ⟨TB (e j), ⟨e j, rfl⟩⟩
  let q : Fin d → EuclideanSpace ℂ (Fin m) := fun s ↦ (b s : EuclideanSpace ℂ (Fin m))
  let w : Fin d → Fin m → ℂ := fun s j ↦ ⟪b s, y j⟫_ℂ
  have hB_decomp : B = ∑ s : Fin d, rankOneMatrix (fun i ↦ (q s).ofLp i) (fun j ↦ w s j) := by
    ext i j; rw [← hTBe i j]
    change (y j : EuclideanSpace ℂ (Fin m)).ofLp i =
      (∑ s : Fin d, rankOneMatrix (fun i ↦ (q s).ofLp i) (fun j ↦ w s j)) i j
    have hrep_coe : (∑ s : Fin d, w s j • q s : EuclideanSpace ℂ (Fin m)) = y j := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg (Subtype.val : R → EuclideanSpace ℂ (Fin m)) (b.sum_repr' (y j))
    rw [← hrep_coe, ofLp_sum, Finset.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul, rankOneMatrix_apply]; exact mul_comm _ _
  have hq_norm : ∀ s : Fin d, (∑ i : Fin m, ‖(q s).ofLp i‖ ^ 2) ^ (1 / 2 : ℝ) = 1 := fun s ↦ by
    rw [← EuclideanSpace.norm_sq_eq (q s),
      (Submodule.norm_coe (b s)).trans (b.orthonormal.norm_eq_one s)]; simp
  have hw_sum : ∑ s : Fin d, ∑ j : Fin m, ‖w s j‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin m, ‖B i j‖ ^ 2 := by
    have hj_sum : ∀ j : Fin m, ∑ s : Fin d, ‖w s j‖ ^ 2 = ∑ i : Fin m, ‖B i j‖ ^ 2 := fun j ↦ by
      have h1 : ∑ s : Fin d, ‖w s j‖ ^ 2 = ‖b.repr (y j)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [b.repr_apply_apply]
      rw [h1, b.repr.norm_map (y j), (Submodule.norm_coe (y j)).symm, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hTBe i j]
    rw [Finset.sum_comm]; simp_rw [hj_sum]; exact Finset.sum_comm
  have hcs : ∑ s : Fin d, (1 : ℝ) * (∑ j : Fin m, ‖w s j‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      √(d : ℝ) * (∑ i : Fin m, ∑ j : Fin m, ‖B i j‖ ^ 2) ^ (1 / 2 : ℝ) := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Fin d))
      (fun _ ↦ (1 : ℝ)) (fun s ↦ (∑ j : Fin m, ‖w s j‖ ^ 2) ^ (1 / 2 : ℝ))
    have hs2 : ∑ s : Fin d, ((∑ j : Fin m, ‖w s j‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, ‖B i j‖ ^ 2 := by
      rw [← hw_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; norm_num
    rw [show ∑ _ : Fin d, (1 : ℝ) ^ 2 = (d : ℝ) by simp, hs2] at h1
    simp_rw [Real.sqrt_eq_rpow] at h1 ⊢; exact h1
  calc ‖Matrix.trace (A * Bᵀ)‖
      = ‖∑ s : Fin d,
          Matrix.trace (A * (rankOneMatrix (fun i ↦ (q s).ofLp i) (fun j ↦ w s j))ᵀ)‖ := by
          rw [hB_decomp, Matrix.transpose_sum, Matrix.mul_sum, Matrix.trace_sum]
    _ ≤ ∑ s : Fin d, ‖Matrix.trace
          (A * (rankOneMatrix (fun i ↦ (q s).ofLp i) (fun j ↦ w s j))ᵀ)‖ := norm_sum_le _ _
    _ ≤ ∑ s : Fin d, Matrix.l2OpNorm A *
          ((∑ i : Fin m, ‖(q s).ofLp i‖ ^ 2) ^ (1 / 2 : ℝ) *
            (∑ j : Fin m, ‖w s j‖ ^ 2) ^ (1 / 2 : ℝ)) :=
          Finset.sum_le_sum fun s _ ↦ norm_trace_mul_transpose_rankOneMatrix_le A _ _
    _ = Matrix.l2OpNorm A * ∑ s : Fin d, (1 : ℝ) * (∑ j : Fin m, ‖w s j‖ ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Finset.mul_sum]
          exact congrArg (Matrix.l2OpNorm A * ·) (Finset.sum_congr rfl fun s _ ↦ by rw [hq_norm s])
    _ ≤ Matrix.l2OpNorm A *
          (√(d : ℝ) * (∑ i : Fin m, ∑ j : Fin m, ‖B i j‖ ^ 2) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hcs (Matrix.l2OpNorm_nonneg A)
    _ ≤ Matrix.l2OpNorm A *
          (√(r : ℝ) * (∑ i : Fin m, ∑ j : Fin m, ‖B i j‖ ^ 2) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.sqrt_le_sqrt (Nat.cast_le.mpr hd_le)) (by positivity)) (Matrix.l2OpNorm_nonneg A)
    _ = √(r : ℝ) * Matrix.l2OpNorm A *
          (∑ i : Fin m, ∑ j : Fin m, ‖B i j‖ ^ 2) ^ (1 / 2 : ℝ) := by ring

private lemma matrixNorm_map_rank_le {n r : ℕ}
    (Φ : (Fin n → ℂ) →L[ℂ] (H →L[ℂ] H))
    (hRank : ∀ k : Fin n,
      Module.rank ℂ (LinearMap.range (Φ (Pi.single k 1)).toLinearMap) ≤ (r : Cardinal))
    (m : ℕ) (A : Matrix (Fin m) (Fin m) (Fin n → ℂ)) :
    OperatorSpace.matrixNorm ℂ m m (A.map Φ) ≤
      (2 * √(r : ℝ)) * ‖Φ‖ * OperatorSpace.matrixNorm ℂ m m A := by
  rw [ContinuousLinearMap.matrixNorm_apply m m (A.map Φ)]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by positivity) (OperatorSpace.matrixNorm_nonneg A)) fun u ↦ ?_
  refine norm_le_of_inner_le _
    (mul_nonneg (mul_nonneg (by positivity) (OperatorSpace.matrixNorm_nonneg A)) (norm_nonneg u))
    fun v ↦ ?_
  let Ak : Fin n → Matrix (Fin m) (Fin m) ℂ := fun k ↦ A.map fun f ↦ f k
  let Bk : Fin n → Matrix (Fin m) (Fin m) ℂ :=
    fun k ↦ Matrix.of fun i j ↦ ⟪v i, Φ (Pi.single k 1) (u j)⟫_ℂ
  have hexpand : ⟪v, ContinuousLinearMap.blockCLM (A.map Φ) u⟫_ℂ =
      ∑ k : Fin n, Matrix.trace (Ak k * (Bk k)ᵀ) := by
    rw [PiLp.inner_apply]
    have hwi : ∀ i : Fin m, ⟪v i, ContinuousLinearMap.blockCLM (A.map Φ) u i⟫_ℂ =
        ∑ j : Fin m, ∑ k : Fin n, A i j k * ⟪v i, Φ (Pi.single k 1) (u j)⟫_ℂ := fun i ↦ by
      rw [ContinuousLinearMap.blockCLM_apply, inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : A i j = ∑ k : Fin n, A i j k • (Pi.single k 1 : Fin n → ℂ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [Matrix.map_apply, hij]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, inner_sum, inner_smul_right]
    have hswap : ∀ i : Fin m,
        (∑ j : Fin m, ∑ k : Fin n, A i j k * ⟪v i, Φ (Pi.single k 1) (u j)⟫_ℂ) =
        ∑ k : Fin n, ∑ j : Fin m, A i j k * ⟪v i, Φ (Pi.single k 1) (u j)⟫_ℂ :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hwi, hswap]; rw [Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Ak, Bk, Matrix.map_apply, Matrix.of_apply]
  have hu_norm : (∑ j : Fin m, ‖u j‖ ^ 2) ^ (1 / 2 : ℝ) = ‖u‖ := by
    rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
  have hv_norm : (∑ i : Fin m, ‖v i‖ ^ 2) ^ (1 / 2 : ℝ) = ‖v‖ := by
    rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
  calc ‖⟪v, ContinuousLinearMap.blockCLM (A.map Φ) u⟫_ℂ‖
      ≤ ∑ k : Fin n, ‖Matrix.trace (Ak k * (Bk k)ᵀ)‖ := by rw [hexpand]; exact norm_sum_le _ _
    _ ≤ ∑ k : Fin n, √(r : ℝ) * Matrix.l2OpNorm (Ak k) *
          (∑ i : Fin m, ∑ j : Fin m, ‖Bk k i j‖ ^ 2) ^ (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦
            norm_trace_mul_transpose_rank_le (Ak k) (Φ (Pi.single k 1)) (hRank k) u v
    _ ≤ ∑ k : Fin n, √(r : ℝ) * OperatorSpace.matrixNorm ℂ m m A *
          (∑ i : Fin m, ∑ j : Fin m, ‖Bk k i j‖ ^ 2) ^ (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk := matrixNorm_pi_complex_entry_le A k; gcongr
    _ = √(r : ℝ) * OperatorSpace.matrixNorm ℂ m m A *
          ∑ k : Fin n, (∑ i : Fin m, ∑ j : Fin m, ‖Bk k i j‖ ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Finset.mul_sum]
    _ ≤ √(r : ℝ) * OperatorSpace.matrixNorm ℂ m m A *
          (2 * ‖Φ‖ * (∑ j : Fin m, ‖u j‖ ^ 2) ^ (1 / 2 : ℝ) *
            (∑ i : Fin m, ‖v i‖ ^ 2) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_frobenius_inner_basis_le Φ u v)
            (mul_nonneg (Real.sqrt_nonneg _) (OperatorSpace.matrixNorm_nonneg A))
    _ = ((2 * √(r : ℝ)) * ‖Φ‖ * OperatorSpace.matrixNorm ℂ m m A * ‖u‖) * ‖v‖ := by
          rw [hu_norm, hv_norm]; ring

/-- **Finite-rank generalization of Theorem 2.2** (Section 2.6, Remark 2): if
$\Phi : (\mathrm{Fin}\, n \to \mathbb{C}) \to B(H)$ satisfies $\mathrm{rank}\,\Phi(e_k) \le r$
for every $k$, then $\Phi$ is completely bounded and admits a `CompletelyBoundedMap`
representative $\Psi$ with $\|\Psi\|_{\mathrm{cb}} \le 2\sqrt{r}\,\|\Phi\|$. -/
theorem thm_main_cb_rank_le {n r : ℕ}
    (Φ : (Fin n → ℂ) →L[ℂ] (H →L[ℂ] H))
    (hRank : ∀ k : Fin n,
      Module.rank ℂ (LinearMap.range (Φ (Pi.single k 1)).toLinearMap) ≤ (r : Cardinal)) :
    Φ.IsCompletelyBounded ℂ ∧
      ∃ Ψ : CompletelyBoundedMap ℂ (Fin n → ℂ) (H →L[ℂ] H),
        Ψ.toContinuousLinearMap = Φ ∧ ‖Ψ‖ ≤ (2 * √(r : ℝ)) * ‖Φ‖ := by
  have hmat := matrixNorm_map_rank_le Φ hRank
  have hcb : Φ.IsCompletelyBounded ℂ :=
    (ContinuousLinearMap.isCompletelyBounded_iff_exists_bound Φ).mpr
      ⟨(2 * √(r : ℝ)) * ‖Φ‖, by positivity, hmat⟩
  let Ψ : CompletelyBoundedMap ℂ (Fin n → ℂ) (H →L[ℂ] H) :=
    CompletelyBoundedMap.mkOfBound Φ ((2 * √(r : ℝ)) * ‖Φ‖) (by positivity) hmat
  exact ⟨hcb, Ψ, rfl,
    CompletelyBoundedMap.norm_mkOfBound_le Φ ((2 * √(r : ℝ)) * ‖Φ‖) (by positivity) _⟩

/-- **Section 2.6, Remark 2**: for every $r \in \mathbb{N}$ there exists $K(r) > 0$ such that
for every finite-dimensional complex Hilbert space $H$ and every bounded linear map
$\Phi : (\mathrm{Fin}\, n \to \mathbb{C}) \to B(H)$ with $\dim \mathrm{ran}\,\Phi(e_k) \le r$
for all $k$, $\Phi$ is completely bounded with $\|\Phi\|_{\mathrm{cb}} \le K(r)\,\|\Phi\|$. -/
theorem remark2_finite_rank_cb (r : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] [CompleteSpace H] (n : ℕ)
      (Φ : (Fin n → ℂ) →L[ℂ] (H →L[ℂ] H)),
      (∀ k : Fin n,
        Module.finrank ℂ (LinearMap.range (Φ (Pi.single k 1)).toLinearMap) ≤ r) →
      Φ.IsCompletelyBounded ℂ ∧
        ∃ Ψ : CompletelyBoundedMap ℂ (Fin n → ℂ) (H →L[ℂ] H),
          Ψ.toContinuousLinearMap = Φ ∧ ‖Ψ‖ ≤ K * ‖Φ‖ := by
  refine ⟨max (2 * √(r : ℝ)) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro H _ _ _ _ n Φ hFin
  have hRank : ∀ k : Fin n,
      Module.rank ℂ (LinearMap.range (Φ (Pi.single k 1)).toLinearMap) ≤ (r : Cardinal) :=
    fun k ↦ by rw [← Module.finrank_eq_rank]; exact Nat.cast_le.mpr (hFin k)
  obtain ⟨hcb, Ψ, hΨeq, hΨnorm⟩ := thm_main_cb_rank_le Φ hRank
  exact ⟨hcb, Ψ, hΨeq, hΨnorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg Φ))⟩

end Remark2

/-! ### Section 2.6, Remark 3: Clifford / CAR spin-system lower bound -/

section Remark3

/-- The $2^n$-dimensional complex Hilbert space $\ell^2(\{0,1\}^n)$ carrying the Clifford / CAR
spin representation. -/
abbrev CliffordSpace (n : ℕ) : Type := EuclideanSpace ℂ (Fin n → Bool)

private def flipBit {n : ℕ} (s : Fin n → Bool) (k : Fin n) : Fin n → Bool :=
  Function.update s k (!s k)

private lemma flipBit_self {n : ℕ} (s : Fin n → Bool) (k : Fin n) :
    flipBit (flipBit s k) k = s := by
  ext j; by_cases hj : j = k <;> simp [flipBit, hj]

private lemma flipBit_comm {n : ℕ} (s : Fin n → Bool) {j k : Fin n} (hjk : j ≠ k) :
    flipBit (flipBit s k) j = flipBit (flipBit s j) k := by
  ext m; by_cases hmj : m = j <;> by_cases hmk : m = k <;> simp [flipBit, hmj, hmk, hjk, hjk.symm]

private def flipBitEquiv (n : ℕ) (k : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  ⟨fun s ↦ flipBit s k, fun s ↦ flipBit s k, fun s ↦ flipBit_self s k, fun s ↦ flipBit_self s k⟩

@[simp] private lemma flipBitEquiv_apply (n : ℕ) (k : Fin n) (s : Fin n → Bool) :
    flipBitEquiv n k s = flipBit s k := by rfl

/-- Jordan--Wigner sign factor $\prod_{j < k} (-1)^{s_j}$ on $\{0,1\}^n$. -/
def cliffordSign (n : ℕ) (k : Fin n) (s : Fin n → Bool) : ℂ :=
  ∏ j : Fin n with j < k, if s j then (-1 : ℂ) else 1

/-- Definitional formula for `cliffordSign`. -/
theorem cliffordSign_def (n : ℕ) (k : Fin n) :
    cliffordSign n k = fun s ↦ ∏ j : Fin n with j < k, if s j then (-1 : ℂ) else 1 := by rfl

/-- Pointwise evaluation formula for `cliffordSign`. -/
theorem cliffordSign_apply (n : ℕ) (k : Fin n) (s : Fin n → Bool) :
    cliffordSign n k s = ∏ j : Fin n with j < k, if s j then (-1 : ℂ) else 1 := by rfl

private lemma cliffordSign_mul_self (n : ℕ) (k : Fin n) (s : Fin n → Bool) :
    cliffordSign n k s * cliffordSign n k s = 1 := by
  rw [cliffordSign_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ ↦ by cases s j <;> norm_num

private lemma star_cliffordSign (n : ℕ) (k : Fin n) (s : Fin n → Bool) :
    star (cliffordSign n k s) = cliffordSign n k s := by
  rw [cliffordSign_apply, star_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by cases s j <;> norm_num

private lemma cliffordSign_flipBit_self (n : ℕ) (k : Fin n) (s : Fin n → Bool) :
    cliffordSign n k (flipBit s k) = cliffordSign n k s := by
  rw [cliffordSign_apply, cliffordSign_apply]
  exact Finset.prod_congr rfl fun j hj ↦ by
    simp [flipBit, ne_of_lt (Finset.mem_filter.mp hj).2]

private lemma cliffordSign_flipBit_of_lt (n : ℕ) {j k : Fin n} (hjk : j < k) (s : Fin n → Bool) :
    cliffordSign n k (flipBit s j) = -cliffordSign n k s := by
  let S : Finset (Fin n) := Finset.univ.filter (fun m ↦ m < k)
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩
  rw [cliffordSign_apply, cliffordSign_apply]
  change (∏ m ∈ S, if flipBit s j m then (-1 : ℂ) else 1) =
    -(∏ m ∈ S, if s m then (-1 : ℂ) else 1)
  rw [← Finset.mul_prod_erase S _ hjS, ← Finset.mul_prod_erase S _ hjS]
  have hhead : (if flipBit s j j then (-1 : ℂ) else 1) = -(if s j then (-1 : ℂ) else 1) := by
    simp only [flipBit, Function.update_self]; cases s j <;> norm_num
  have htail : (∏ m ∈ S.erase j, if flipBit s j m then (-1 : ℂ) else 1) =
      ∏ m ∈ S.erase j, if s m then (-1 : ℂ) else 1 :=
    Finset.prod_congr rfl fun m hm ↦ by simp [flipBit, (Finset.mem_erase.mp hm).1]
  rw [hhead, htail, neg_mul]

private lemma cliffordSign_flipBit_of_gt (n : ℕ) {j k : Fin n} (hkj : k < j) (s : Fin n → Bool) :
    cliffordSign n k (flipBit s j) = cliffordSign n k s := by
  rw [cliffordSign_apply, cliffordSign_apply]
  exact Finset.prod_congr rfl fun m hm ↦ by
    simp [flipBit, ne_of_lt ((Finset.mem_filter.mp hm).2.trans hkj)]

/-- The $k$-th Clifford / CAR spin operator on `CliffordSpace n`. -/
def cliffordOp (n : ℕ) (k : Fin n) : CliffordSpace n →L[ℂ] CliffordSpace n :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ WithLp.toLp 2 (fun s ↦ cliffordSign n k s * f.ofLp (flipBit s k))
      map_add' := fun _ _ ↦ by ext; simp [mul_add]
      map_smul' := fun _ _ ↦ by
        ext
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    1
    (fun f ↦ by
      rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hterm : ∀ s : Fin n → Bool,
          ‖cliffordSign n k s * f.ofLp (flipBit s k)‖ ^ 2 = ‖f.ofLp (flipBit s k)‖ ^ 2 := fun s ↦ by
        have h1 : ‖cliffordSign n k s‖ ^ 2 = 1 := by
          rw [← Complex.normSq_eq_norm_sq]; apply Complex.ofReal_injective
          rw [← Complex.mul_conj, starRingEnd_apply, star_cliffordSign, cliffordSign_mul_self,
            Complex.ofReal_one]
        rw [norm_mul, mul_pow, h1, one_mul]
      change ∑ s : Fin n → Bool, ‖cliffordSign n k s * f.ofLp (flipBit s k)‖ ^ 2 ≤
        ∑ s : Fin n → Bool, ‖f.ofLp s‖ ^ 2
      simp_rw [hterm]; exact le_of_eq (Equiv.sum_comp (flipBitEquiv n k) fun s ↦ ‖f.ofLp s‖ ^ 2))

/-- Pointwise evaluation formula for `cliffordOp`. -/
@[simp] theorem cliffordOp_apply (n : ℕ) (k : Fin n) (f : CliffordSpace n) (s : Fin n → Bool) :
    (cliffordOp n k f).ofLp s = cliffordSign n k s * f.ofLp (Function.update s k (!s k)) := by rfl

/-- Each Clifford operator squares to the identity: `cliffordOp n k ∘ cliffordOp n k = id`. -/
@[simp] theorem cliffordOp_comp_self (n : ℕ) (k : Fin n) :
    (cliffordOp n k).comp (cliffordOp n k) = ContinuousLinearMap.id ℂ (CliffordSpace n) := by
  ext f s
  change cliffordSign n k s * (cliffordSign n k (flipBit s k) * f.ofLp (flipBit (flipBit s k) k)) =
    f.ofLp s
  rw [cliffordSign_flipBit_self, flipBit_self, ← mul_assoc, cliffordSign_mul_self, one_mul]

/-- Distinct Clifford operators anticommute for `j ≠ k`. -/
theorem cliffordOp_anticomm (n : ℕ) {j k : Fin n} (hjk : j ≠ k) :
    (cliffordOp n j).comp (cliffordOp n k) + (cliffordOp n k).comp (cliffordOp n j) = 0 := by
  ext f s
  change cliffordSign n j s * (cliffordSign n k (flipBit s j) * f.ofLp (flipBit (flipBit s j) k)) +
      cliffordSign n k s * (cliffordSign n j (flipBit s k) * f.ofLp (flipBit (flipBit s k) j)) = 0
  rw [flipBit_comm s hjk]
  have hcoeff : cliffordSign n j s * cliffordSign n k (flipBit s j) +
      cliffordSign n k s * cliffordSign n j (flipBit s k) = 0 := by
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · rw [cliffordSign_flipBit_of_lt n hlt, cliffordSign_flipBit_of_gt n hlt]; ring
    · rw [cliffordSign_flipBit_of_gt n hgt, cliffordSign_flipBit_of_lt n hgt]; ring
  calc cliffordSign n j s * (cliffordSign n k (flipBit s j) * f.ofLp (flipBit (flipBit s j) k)) +
        cliffordSign n k s * (cliffordSign n j (flipBit s k) * f.ofLp (flipBit (flipBit s j) k))
      = (cliffordSign n j s * cliffordSign n k (flipBit s j) +
          cliffordSign n k s * cliffordSign n j (flipBit s k)) *
        f.ofLp (flipBit (flipBit s j) k) := by ring
    _ = 0 := by rw [hcoeff, zero_mul]

/-- Each Clifford operator is self-adjoint: `(cliffordOp n k).adjoint = cliffordOp n k`. -/
@[simp] theorem cliffordOp_adjoint (n : ℕ) (k : Fin n) :
    (cliffordOp n k).adjoint = cliffordOp n k := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro f g
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Equiv.sum_comp (flipBitEquiv n k)
    fun s ↦ ⟪(cliffordOp n k f).ofLp s, g.ofLp s⟫_ℂ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [flipBitEquiv_apply, RCLike.inner_apply, RCLike.inner_apply, cliffordOp_apply,
    cliffordOp_apply]
  change g.ofLp (flipBit s k) *
      star (cliffordSign n k (flipBit s k) * f.ofLp (flipBit (flipBit s k) k)) =
    cliffordSign n k s * g.ofLp (flipBit s k) * star (f.ofLp s)
  rw [cliffordSign_flipBit_self, flipBit_self, star_mul, star_cliffordSign]; ring

/-- Each Clifford operator is an isometry on `CliffordSpace n`. -/
theorem cliffordOp_isometry (n : ℕ) (k : Fin n) : Isometry (cliffordOp n k) := by
  refine AddMonoidHomClass.isometry_of_norm (cliffordOp n k) fun f ↦ ?_
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h1 : (RCLike.ofReal ‖cliffordOp n k f‖ : ℂ) ^ 2 = (RCLike.ofReal ‖f‖ : ℂ) ^ 2 := by
    rw [← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
      ← ContinuousLinearMap.adjoint_inner_right, cliffordOp_adjoint]
    change ⟪f, ((cliffordOp n k).comp (cliffordOp n k)) f⟫_ℂ = ⟪f, f⟫_ℂ
    rw [cliffordOp_comp_self]; rfl
  exact Complex.ofReal_injective (by simpa using h1)

/-- The Clifford linear map
$\Phi_n : (\mathrm{Fin}\, n \to \mathbb{C}) \to B(\mathrm{CliffordSpace}\, n)$ sending
$a \mapsto \sum_{k=0}^{n-1} a_k \gamma_k$. -/
def cliffordCLM (n : ℕ) : (Fin n → ℂ) →L[ℂ] (CliffordSpace n →L[ℂ] CliffordSpace n) :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ∑ k : Fin n, a k • cliffordOp n k
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
    (n : ℝ)
    (fun a ↦ (norm_sum_le _ _).trans <| by
      calc ∑ k : Fin n, ‖a k • cliffordOp n k‖
          ≤ ∑ _ : Fin n, ‖a‖ := Finset.sum_le_sum fun k _ ↦ by
            rw [norm_smul]
            exact (mul_le_mul (norm_le_pi_norm a k)
              (LinearMap.mkContinuous_norm_le _ zero_le_one _)
              (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
        _ = (n : ℝ) * ‖a‖ := by simp)

/-- Pointwise evaluation formula for `cliffordCLM`. -/
@[simp] theorem cliffordCLM_apply (n : ℕ) (a : Fin n → ℂ) :
    cliffordCLM n a = ∑ k : Fin n, a k • cliffordOp n k := by rfl

/-- Operator norm bound for `cliffordCLM n` on real-valued vectors:
$\|\Phi_n(b)\| \le \bigl(\sum_{k=0}^{n-1} b_k^2\bigr)^{1/2}$ for all $b \in \mathbb{R}^n$. -/
theorem norm_cliffordCLM_real_le (n : ℕ) (b : Fin n → ℝ) :
    ‖cliffordCLM n (fun k ↦ (b k : ℂ))‖ ≤ √(∑ k : Fin n, b k ^ 2) := by
  set T : CliffordSpace n →L[ℂ] CliffordSpace n := cliffordCLM n (fun k ↦ (b k : ℂ))
  have hT_adj : T.adjoint = T := by
    symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro u v
    have hu : T u = ∑ k : Fin n, (b k : ℂ) • cliffordOp n k u := by simp [T]
    have hv : T v = ∑ k : Fin n, (b k : ℂ) • cliffordOp n k v := by simp [T]
    rw [hu, hv, sum_inner, inner_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, Complex.star_def,
      Complex.conj_ofReal, ← ContinuousLinearMap.adjoint_inner_right, cliffordOp_adjoint]
  have hTT : T.comp T = ((∑ k : Fin n, b k ^ 2 : ℝ) : ℂ) •
      ContinuousLinearMap.id ℂ (CliffordSpace n) := by
    let S : CliffordSpace n →L[ℂ] CliffordSpace n :=
      ∑ j : Fin n, ∑ k : Fin n, ((b j * b k : ℝ) : ℂ) • ((cliffordOp n j).comp (cliffordOp n k))
    have hTS : T.comp T = S := by
      change (∑ j : Fin n, (b j : ℂ) • cliffordOp n j) *
        (∑ k : Fin n, (b k : ℂ) • cliffordOp n k) = S
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.ofReal_mul]; rfl
    have hSS : S + S =
        ∑ k : Fin n, ((b k * b k : ℝ) : ℂ) • (2 • ContinuousLinearMap.id ℂ (CliffordSpace n)) := by
      have hswap : S = ∑ j : Fin n, ∑ k : Fin n,
          ((b j * b k : ℝ) : ℂ) • ((cliffordOp n k).comp (cliffordOp n j)) := by
        dsimp [S]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          rw [mul_comm (b k) (b j)]
      have hsum_add : S + S = ∑ j : Fin n, ∑ k : Fin n,
          ((b j * b k : ℝ) : ℂ) • ((cliffordOp n j).comp (cliffordOp n k) +
            (cliffordOp n k).comp (cliffordOp n j)) := by
        conv_lhs => lhs; dsimp [S]
        conv_lhs => rhs; rw [hswap]
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ (smul_add _ _ _).symm
      rw [hsum_add]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by rw [cliffordOp_anticomm n hkj.symm, smul_zero])
        (fun hj ↦ absurd (Finset.mem_univ j) hj), cliffordOp_comp_self, two_smul]
    have hhalf : S = ((1 / 2 : ℝ) : ℂ) • (S + S) := by rw [← two_smul ℂ S, smul_smul]; norm_num
    rw [hTS, hhalf, hSS, Finset.smul_sum, Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Nat.cast_smul_eq_nsmul ℂ 2 (ContinuousLinearMap.id ℂ (CliffordSpace n)),
      smul_smul, smul_smul]; congr 1; push_cast; ring
  refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun u ↦ ?_
  have hu_sq : ‖T u‖ ^ 2 = (∑ k : Fin n, b k ^ 2) * ‖u‖ ^ 2 := by
    have h1 : (RCLike.ofReal ‖T u‖ : ℂ) ^ 2 =
        ((∑ k : Fin n, b k ^ 2 : ℝ) : ℂ) * (RCLike.ofReal ‖u‖ : ℂ) ^ 2 := by
      rw [← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
        ← ContinuousLinearMap.adjoint_inner_right, hT_adj]
      change ⟪u, (T.comp T) u⟫_ℂ = ((∑ k : Fin n, b k ^ 2 : ℝ) : ℂ) * ⟪u, u⟫_ℂ
      rw [hTT, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
    exact Complex.ofReal_injective (by simpa using h1)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hu_sq]

/-- Operator norm bound for `cliffordCLM n` on real-valued vectors in terms of $\|b\|_\infty$:
$\|\Phi_n(b)\| \le \sqrt{n}\,\|b\|_\infty$ for all $b \in \mathbb{R}^n$. -/
theorem norm_cliffordCLM_real_apply_le (n : ℕ) (b : Fin n → ℝ) :
    ‖cliffordCLM n (fun k ↦ (b k : ℂ))‖ ≤ √(n : ℝ) * ‖b‖ := by
  have hsum : ∑ k : Fin n, b k ^ 2 ≤ (n : ℝ) * ‖b‖ ^ 2 := by
    calc ∑ k : Fin n, b k ^ 2
        ≤ ∑ _ : Fin n, ‖b‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            simpa only [Real.norm_eq_abs, sq_abs] using
              (sq_le_sq₀ (norm_nonneg (b k)) (norm_nonneg b)).mpr (norm_le_pi_norm b k)
      _ = (n : ℝ) * ‖b‖ ^ 2 := by simp
  calc ‖cliffordCLM n (fun k ↦ (b k : ℂ))‖
      ≤ √(∑ k : Fin n, b k ^ 2) := norm_cliffordCLM_real_le n b
    _ ≤ √((n : ℝ) * ‖b‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √(n : ℝ) * ‖b‖ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg b)]

/-- Operator norm bound for `cliffordCLM n a`:
$\|\Phi_n(a)\| \le \sqrt{2n}\,\|a\|_\infty$ for all $a \in \mathbb{C}^n$. -/
theorem norm_cliffordCLM_apply_le (n : ℕ) (a : Fin n → ℂ) :
    ‖cliffordCLM n a‖ ≤ √(2 * (n : ℝ)) * ‖a‖ := by
  let b : Fin n → ℝ := fun k ↦ (a k).re; let c : Fin n → ℝ := fun k ↦ (a k).im
  have ha_split : cliffordCLM n a =
      cliffordCLM n (fun k ↦ (b k : ℂ)) + Complex.I • cliffordCLM n (fun k ↦ (c k : ℂ)) := by
    rw [← map_smul, ← map_add]
    exact congrArg (cliffordCLM n) (funext fun k ↦ by
      simp [b, c, mul_comm Complex.I, Complex.re_add_im])
  set X : ℝ := ∑ k : Fin n, b k ^ 2; set Y : ℝ := ∑ k : Fin n, c k ^ 2
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsqrt_sum : √X + √Y ≤ √(2 * (X + Y)) := by
    refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg (√X -
      √Y), Real.sq_sqrt hX, Real.sq_sqrt hY]
  have hXY_le : X + Y ≤ (n : ℝ) * ‖a‖ ^ 2 := by
    have hsum : X + Y = ∑ k : Fin n, ‖a k‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    rw [hsum]
    calc ∑ k : Fin n, ‖a k‖ ^ 2
        ≤ ∑ _ : Fin n, ‖a‖ ^ 2 := Finset.sum_le_sum fun k _ ↦
            (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_le_pi_norm a k)
      _ = (n : ℝ) * ‖a‖ ^ 2 := by simp
  have htri : ‖cliffordCLM n a‖ ≤ √X + √Y := by
    have h1 := norm_add_le (cliffordCLM n (fun k ↦ (b k : ℂ)))
      (Complex.I • cliffordCLM n (fun k ↦ (c k : ℂ)))
    rw [← ha_split, norm_smul, Complex.norm_I, one_mul] at h1
    exact h1.trans (add_le_add (norm_cliffordCLM_real_le n b) (norm_cliffordCLM_real_le n c))
  calc ‖cliffordCLM n a‖
      ≤ √(2 * (X + Y)) := htri.trans hsqrt_sum
    _ ≤ √(2 * ((n : ℝ) * ‖a‖ ^ 2)) := Real.sqrt_le_sqrt (by linarith)
    _ = √(2 * (n : ℝ)) * ‖a‖ := by
          rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg a)]

/-- Operator norm bound for `cliffordCLM n`: $\|\Phi_n\| \le \sqrt{2n}$. -/
theorem norm_cliffordCLM_le (n : ℕ) : ‖cliffordCLM n‖ ≤ √(2 * (n : ℝ)) :=
  (cliffordCLM n).opNorm_le_bound (Real.sqrt_nonneg _) (norm_cliffordCLM_apply_le n)

/-- Canonical bijection $\{0,1\}^n \simeq \mathrm{Fin}\,(2^n)$. -/
def cliffordEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp)

/-- Definitional formula for `cliffordEquiv`. -/
theorem cliffordEquiv_def (n : ℕ) :
    cliffordEquiv n = Fintype.equivFinOfCardEq (by simp) := by rfl

/-- The $2^n \times 2^n$ matrix over $\ell^\infty_n$ whose $k$-th slice is the matrix of
`cliffordOp n k` in the standard basis of `CliffordSpace n`. -/
def cliffordTestMatrix (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (Fin n → ℂ) :=
  Matrix.of fun i j k ↦
    if (cliffordEquiv n).symm j =
        Function.update ((cliffordEquiv n).symm i) k (!((cliffordEquiv n).symm i k)) then
      cliffordSign n k ((cliffordEquiv n).symm i)
    else 0

/-- Entrywise evaluation formula for `cliffordTestMatrix`. -/
@[simp] theorem cliffordTestMatrix_apply (n : ℕ) (i j : Fin (2 ^ n)) (k : Fin n) :
    cliffordTestMatrix n i j k =
      if (cliffordEquiv n).symm j =
          Function.update ((cliffordEquiv n).symm i) k (!((cliffordEquiv n).symm i k)) then
        cliffordSign n k ((cliffordEquiv n).symm i)
      else 0 := by simp only [cliffordTestMatrix, Matrix.of_apply]

/-- Every coordinate slice of `cliffordTestMatrix n` is unitary, so
$\|\mathrm{cliffordTestMatrix}(n)\|_{M_{2^n}(\ell^\infty_n)} \le 1$. -/
theorem matrixNorm_cliffordTestMatrix_le (n : ℕ) :
    OperatorSpace.matrixNorm ℂ (2 ^ n) (2 ^ n) (cliffordTestMatrix n) ≤ 1 := by
  rw [Pi.matrixNorm_apply, ← NNReal.coe_one, NNReal.coe_le_coe]
  refine Finset.sup_le fun k _ ↦ ?_
  rw [← NNReal.coe_le_coe, OperatorSpace.coe_nnMatrixNorm, NNReal.coe_one,
    OperatorSpace.matrixNorm_self]
  refine Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self ?_
  ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
    cliffordTestMatrix_apply, Matrix.one_apply]
  let e := cliffordEquiv n
  have hsum : (∑ l : Fin (2 ^ n),
      star (if e.symm i = flipBit (e.symm l) k then cliffordSign n k (e.symm l) else 0) *
      (if e.symm j = flipBit (e.symm l) k then cliffordSign n k (e.symm l) else 0)) =
      ∑ s : Fin n → Bool,
      star (if e.symm i = flipBit (flipBit s k) k then cliffordSign n k (flipBit s k) else 0) *
      (if e.symm j = flipBit (flipBit s k) k then cliffordSign n k (flipBit s k) else 0) :=
    (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).trans
      (Equiv.sum_comp (flipBitEquiv n k) (fun t ↦
        star (if e.symm i = flipBit t k then cliffordSign n k t else 0) *
        (if e.symm j = flipBit t k then cliffordSign n k t else 0))).symm
  change (∑ l : Fin (2 ^ n),
      star (if e.symm i = flipBit (e.symm l) k then cliffordSign n k (e.symm l) else 0) *
      (if e.symm j = flipBit (e.symm l) k then cliffordSign n k (e.symm l) else 0)) =
    if i = j then 1 else 0
  rw [hsum]; simp_rw [flipBit_self, cliffordSign_flipBit_self]
  rw [Finset.sum_eq_single (e.symm i) (fun s _ hsi ↦ by simp [hsi.symm])
    (fun hi ↦ absurd (Finset.mem_univ (e.symm i)) hi)]
  by_cases hij : i = j
  · subst hij; simp [star_cliffordSign, cliffordSign_mul_self]
  · simp [hij, eq_comm]

/-- Applying `cliffordCLM n` entrywise to `cliffordTestMatrix n` yields matrix norm at least $n$. -/
theorem matrixNorm_map_cliffordCLM_ge (n : ℕ) :
    (n : ℝ) ≤
      OperatorSpace.matrixNorm ℂ (2 ^ n) (2 ^ n) ((cliffordTestMatrix n).map (cliffordCLM n)) := by
  rw [ContinuousLinearMap.matrixNorm_apply]; let e := cliffordEquiv n
  let u : PiLp 2 (fun _ : Fin (2 ^ n) ↦ CliffordSpace n) :=
    WithLp.toLp 2 (fun j : Fin (2 ^ n) ↦ EuclideanSpace.single (e.symm j) (1 : ℂ))
  have hu_pos : 0 < ‖u‖ := by
    have hu_sq : ‖u‖ ^ 2 = (2 ^ n : ℝ) := by
      rw [PiLp.norm_sq_eq_of_L2]
      have h1 : ∀ j : Fin (2 ^ n), ‖u j‖ ^ 2 = 1 := fun j ↦ by
        have hunit := (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).norm_eq_one (e.symm j)
        change ‖EuclideanSpace.single (e.symm j) (1 : ℂ)‖ ^ 2 = 1; rw [hunit, one_pow]
      simp [h1]
    exact lt_of_le_of_ne (norm_nonneg u) (sq_pos_iff.mp (by rw [hu_sq]; positivity)).symm
  have heigen : ContinuousLinearMap.blockCLM ((cliffordTestMatrix n).map (cliffordCLM n)) u =
      (n : ℂ) • u := by
    ext i s
    have hlhs :
        (ContinuousLinearMap.blockCLM ((cliffordTestMatrix n).map (cliffordCLM n)) u i).ofLp s =
        ∑ j : Fin (2 ^ n), ∑ k : Fin n, cliffordTestMatrix n i j k *
          (cliffordSign n k s * (EuclideanSpace.single (e.symm j) (1 : ℂ)).ofLp (flipBit s k)) := by
      rw [ContinuousLinearMap.blockCLM_apply, ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.map_apply, cliffordCLM_apply, FunLike.coe_sum, Finset.sum_apply, ofLp_sum,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change cliffordTestMatrix n i j k * (cliffordOp n k (u j)).ofLp s = _
      rw [cliffordOp_apply]; rfl
    have hrhs : (((n : ℂ) • u) i).ofLp s =
        (n : ℂ) * (EuclideanSpace.single (e.symm i) (1 : ℂ)).ofLp s := rfl
    rw [hlhs, hrhs, Finset.sum_comm]
    by_cases hs : s = e.symm i
    · subst hs
      have hterm : ∀ k : Fin n,
          (∑ j : Fin (2 ^ n), cliffordTestMatrix n i j k *
            (cliffordSign n k (e.symm i) *
              (EuclideanSpace.single (e.symm j) (1 : ℂ)).ofLp (flipBit (e.symm i) k))) = 1 :=
        fun k ↦ by
          rw [Finset.sum_eq_single (e (flipBit (e.symm i) k))
            (fun j _ hj ↦ by
              have hne : e.symm j ≠ Function.update (e.symm i) k (!(e.symm i k)) := fun h ↦
                hj (e.symm.injective (by simpa [e, flipBit] using h))
              rw [cliffordTestMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul])
            (fun hk ↦ absurd (Finset.mem_univ _) hk)]
          have heq : e.symm (e (flipBit (e.symm i) k)) =
              Function.update (e.symm i) k (!(e.symm i k)) := e.symm_apply_apply _
          rw [cliffordTestMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd heq h),
            PiLp.ofLp_single, heq]
          dsimp [flipBit]; rw [Pi.single_eq_same, mul_one, cliffordSign_mul_self]
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k]; simp [e]
    · have hzero : ∀ (k : Fin n) (j : Fin (2 ^ n)),
          cliffordTestMatrix n i j k *
            (cliffordSign n k s *
              (EuclideanSpace.single (e.symm j) (1 : ℂ)).ofLp (flipBit s k)) = 0 := fun k j ↦ by
        by_cases h1 : e.symm j = Function.update (e.symm i) k (!(e.symm i k))
        · have h2 : flipBit s k ≠ e.symm j := fun heq ↦ hs <| by
            simpa [flipBit_self] using
              congrArg (fun t ↦ flipBit t k) (heq.trans h1 : flipBit s k = flipBit (e.symm i) k)
          rw [PiLp.ofLp_single, Pi.single_eq_of_ne h2, mul_zero, mul_zero]
        · rw [cliffordTestMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]
      simp_rw [hzero]; rw [PiLp.ofLp_single, Pi.single_eq_of_ne hs]; simp
  have hle :=
    (ContinuousLinearMap.blockCLM ((cliffordTestMatrix n).map (cliffordCLM n))).le_opNorm u
  rw [heigen, norm_smul, Complex.norm_natCast] at hle; exact le_of_mul_le_mul_right hle hu_pos

/-- Amplification lower bound for `cliffordCLM n`:
$\sqrt{n / 2}\,\|\Phi_n\| \le \|(\Phi_n)_{(2^n)}\|$ for all $n \ge 1$. -/
theorem norm_opAmplify_cliffordCLM_ge (n : ℕ) (hn : 1 ≤ n) :
    √((n : ℝ) / 2) * ‖cliffordCLM n‖ ≤ ‖(cliffordCLM n).opAmplify (2 ^ n) (2 ^ n)‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprod : √((n : ℝ) / 2) * √(2 * (n : ℝ)) = (n : ℝ) := by
    rw [← Real.sqrt_mul (by positivity),
      show ((n : ℝ) / 2) * (2 * (n : ℝ)) = (n : ℝ) ^ 2 by ring, Real.sqrt_sq hn_pos.le]
  calc √((n : ℝ) / 2) * ‖cliffordCLM n‖
      ≤ √((n : ℝ) / 2) * √(2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (norm_cliffordCLM_le n) (Real.sqrt_nonneg _)
    _ = (n : ℝ) := hprod
    _ ≤ OperatorSpace.matrixNorm ℂ (2 ^ n) (2 ^ n) ((cliffordTestMatrix n).map (cliffordCLM n)) :=
          matrixNorm_map_cliffordCLM_ge n
    _ ≤ ‖(cliffordCLM n).opAmplify (2 ^ n) (2 ^ n)‖ *
          OperatorSpace.matrixNorm ℂ (2 ^ n) (2 ^ n) (cliffordTestMatrix n) :=
          ContinuousLinearMap.matrixNorm_map_le_opAmplify (2 ^ n) (2 ^ n) (cliffordCLM n)
            (cliffordTestMatrix n)
    _ ≤ ‖(cliffordCLM n).opAmplify (2 ^ n) (2 ^ n)‖ * 1 :=
          mul_le_mul_of_nonneg_left (matrixNorm_cliffordTestMatrix_le n) (norm_nonneg _)
    _ = ‖(cliffordCLM n).opAmplify (2 ^ n) (2 ^ n)‖ := mul_one _

/-- **Section 2.6, Remark 3**: Theorem 2.2 fails for general bounded linear maps
$\Phi : (\mathrm{Fin}\, n \to \mathbb{C}) \to B(H)$ without the finite-rank assumption: there is
no universal constant $K$ bounding $\|\Phi_{(m)}\| \le K \|\Phi\|$ across all finite-dimensional
complex Hilbert spaces $H$ and dimensions $n, m$. -/
theorem remark3_no_universal_cb_bound :
    ¬ ∃ K : ℝ, ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] [CompleteSpace H] (n : ℕ)
      (Φ : (Fin n → ℂ) →L[ℂ] (H →L[ℂ] H)) (m : ℕ),
      ‖Φ.opAmplify m m‖ ≤ K * ‖Φ‖ := by
  rintro ⟨K, hK⟩
  have hbound : ∀ n : ℕ, 1 ≤ n → √((n : ℝ) / 2) ≤ K := fun n hn ↦ by
    have hpos : 0 < ‖cliffordCLM n‖ := by
      let k₀ : Fin n := ⟨0, hn⟩; let a : Fin n → ℂ := Pi.single k₀ (1 : ℂ)
      let f₀ : CliffordSpace n := EuclideanSpace.single (fun _ ↦ false) (1 : ℂ)
      have ha_norm : ‖a‖ = 1 := le_antisymm
        ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by by_cases hk : k =
          k₀ <;> simp [a, hk])
        (by simpa [a] using norm_le_pi_norm a k₀)
      have h1 : (1 : ℝ) ≤ ‖cliffordCLM n a‖ := by
        have hop : cliffordCLM n a = cliffordOp n k₀ := by
          rw [cliffordCLM_apply, Finset.sum_eq_single k₀
            (fun k _ hk ↦ by simp [a, Pi.single_eq_of_ne hk])
            (fun hk ↦ absurd (Finset.mem_univ k₀) hk)]; simp [a]
        have hle := (cliffordOp n k₀).le_opNorm f₀
        rw [(cliffordOp_isometry n k₀).norm_map_of_map_zero (map_zero _),
          (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).norm_eq_one (fun _ ↦ false), mul_one] at hle
        exact hop ▸ hle
      linarith [(cliffordCLM n).le_opNorm a |>.trans_eq (by rw [ha_norm, mul_one])]
    exact le_of_mul_le_mul_right
      ((norm_opAmplify_cliffordCLM_ge n hn).trans (hK (CliffordSpace n) n (cliffordCLM n) (2 ^ n)))
      hpos
  let M : ℝ := max K 0 + 1; let N : ℕ := Nat.ceil (2 * M ^ 2) + 1
  have hNK := hbound N (by omega)
  have hN_large : 2 * M ^ 2 < (N : ℝ) := by
    have hceil : 2 * M ^ 2 ≤ (Nat.ceil (2 * M ^ 2) : ℝ) := Nat.le_ceil _
    have hcast : (N : ℝ) = (Nat.ceil (2 * M ^ 2) : ℝ) + 1 := by push_cast [N]; rfl
    linarith
  have hsqrt_gt : M < √((N : ℝ) / 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ M)]; exact Real.sqrt_lt_sqrt (sq_nonneg M) (by linarith)
  linarith [le_max_left K 0]

private lemma ofReal_re_cliffordSign (n : ℕ) (k : Fin n) (s : Fin n → Bool) :
    ((cliffordSign n k s).re : ℂ) = cliffordSign n k s := by
  have h : cliffordSign n k s =
      ((∏ j : Fin n with j < k, if s j then (-1 : ℝ) else 1 : ℝ) : ℂ) := by
    rw [cliffordSign_apply, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by cases s j <;> simp
  rw [h, Complex.ofReal_re]

private lemma re_cliffordSign_mul_self (n : ℕ) (k : Fin n) (s : Fin n → Bool) :
    (cliffordSign n k s).re * (cliffordSign n k s).re = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ofReal_re_cliffordSign, cliffordSign_mul_self, Complex.ofReal_one]

private lemma re_cliffordSign_flipBit_self (n : ℕ) (k : Fin n) (s : Fin n → Bool) :
    (cliffordSign n k (flipBit s k)).re = (cliffordSign n k s).re := by
  rw [cliffordSign_flipBit_self]

private def cliffordRealLinearMap (n : ℕ) (b : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n → Bool) →ₗ[ℝ] EuclideanSpace ℝ (Fin n → Bool) where
  toFun f := WithLp.toLp 2
    (fun s ↦ ∑ k : Fin n, b k * (cliffordSign n k s).re * f.ofLp (flipBit s k))
  map_add' f g := by
    ext s
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext s
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

private lemma cliffordRealLinearMap_apply (n : ℕ) (b : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n → Bool)) (s : Fin n → Bool) :
    (cliffordRealLinearMap n b f).ofLp s =
      ∑ k : Fin n, b k * (cliffordSign n k s).re * f.ofLp (flipBit s k) := rfl

private lemma cliffordRealLinearMap_norm_le (n : ℕ) (b : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n → Bool)) :
    ‖cliffordRealLinearMap n b f‖ ≤ (√(n : ℝ) * ‖b‖) * ‖f‖ := by
  let fC : CliffordSpace n := WithLp.toLp 2 (fun s ↦ (f.ofLp s : ℂ))
  have hfC_norm : ‖fC‖ = ‖f‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [fC]
  have hout_norm : ‖cliffordRealLinearMap n b f‖ =
      ‖cliffordCLM n (fun k ↦ (b k : ℂ)) fC‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs : ((cliffordRealLinearMap n b f).ofLp s : ℂ) =
        (cliffordCLM n (fun k ↦ (b k : ℂ)) fC).ofLp s := by
      rw [cliffordCLM_apply, FunLike.coe_sum, Finset.sum_apply, ofLp_sum, Finset.sum_apply,
        cliffordRealLinearMap_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_apply, PiLp.smul_apply, cliffordOp_apply, smul_eq_mul]
      simp only [fC, Complex.ofReal_mul, ofReal_re_cliffordSign, mul_assoc, flipBit]
    have hns : ‖((cliffordRealLinearMap n b f).ofLp s : ℂ)‖ =
        ‖(cliffordCLM n (fun k ↦ (b k : ℂ)) fC).ofLp s‖ := congrArg norm hs
    rw [Complex.norm_real] at hns
    rw [hns]
  rw [hout_norm, ← hfC_norm]
  exact (cliffordCLM n (fun k ↦ (b k : ℂ))).le_opNorm fC |>.trans
    (mul_le_mul_of_nonneg_right (norm_cliffordCLM_real_apply_le n b) (norm_nonneg fC))

/-- The real Clifford / CAR spin-system map
$\Phi_n^{\mathbb{R}} : (\mathrm{Fin}\, n \to \mathbb{R}) \to
B(\ell^2(\{0,1\}^n, \mathbb{R}))$ sending $b \mapsto \sum_{k=0}^{n-1} b_k \gamma_k$. -/
def cliffordRealCLM (n : ℕ) :
    (Fin n → ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n → Bool) →L[ℝ] EuclideanSpace ℝ (Fin n → Bool)) :=
  LinearMap.mkContinuous
    { toFun := fun b ↦
        LinearMap.mkContinuous (cliffordRealLinearMap n b) (√(n : ℝ) * ‖b‖)
          (cliffordRealLinearMap_norm_le n b)
      map_add' := fun b₁ b₂ ↦ by
        ext f s
        simp only [add_apply, PiLp.add_apply, LinearMap.mkContinuous_apply,
          cliffordRealLinearMap_apply, Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      map_smul' := fun c b ↦ by
        ext f s
        simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
          LinearMap.mkContinuous_apply, cliffordRealLinearMap_apply, Pi.smul_apply]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring }
    (√(n : ℝ))
    (fun b ↦ LinearMap.mkContinuous_norm_le (cliffordRealLinearMap n b)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg b)) (cliffordRealLinearMap_norm_le n b))

/-- Pointwise evaluation formula for `cliffordRealCLM`. -/
@[simp] theorem cliffordRealCLM_apply (n : ℕ) (b : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n → Bool)) (s : Fin n → Bool) :
    (cliffordRealCLM n b f).ofLp s =
      ∑ k : Fin n, b k * (cliffordSign n k s).re * f.ofLp (Function.update s k (!s k)) := by
  dsimp [cliffordRealCLM, cliffordRealLinearMap, flipBit]
  rfl

/-- Operator norm bound for `cliffordRealCLM n b`:
$\|\Phi_n^{\mathbb{R}}(b)\| \le \sqrt{n}\,\|b\|_\infty$ for all $b \in \mathbb{R}^n$. -/
theorem norm_cliffordRealCLM_apply_le (n : ℕ) (b : Fin n → ℝ) :
    ‖cliffordRealCLM n b‖ ≤ √(n : ℝ) * ‖b‖ :=
  LinearMap.mkContinuous_norm_le (cliffordRealLinearMap n b)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg b)) (cliffordRealLinearMap_norm_le n b)

/-- Operator norm bound for `cliffordRealCLM n`: $\|\Phi_n^{\mathbb{R}}\| \le \sqrt{n}$. -/
theorem norm_cliffordRealCLM_le (n : ℕ) : ‖cliffordRealCLM n‖ ≤ √(n : ℝ) :=
  (cliffordRealCLM n).opNorm_le_bound (Real.sqrt_nonneg _) (norm_cliffordRealCLM_apply_le n)

/-- The $2^n \times 2^n$ real matrix over $\ell^\infty_n(\mathbb{R})$ whose $k$-th slice is
the matrix of the $k$-th real Clifford operator in the standard basis of
$\ell^2(\{0,1\}^n, \mathbb{R})$. -/
def cliffordRealTestMatrix (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (Fin n → ℝ) :=
  Matrix.of fun i j k ↦
    if (cliffordEquiv n).symm j =
        Function.update ((cliffordEquiv n).symm i) k (!((cliffordEquiv n).symm i k)) then
      (cliffordSign n k ((cliffordEquiv n).symm i)).re
    else 0

/-- Entrywise evaluation formula for `cliffordRealTestMatrix`. -/
@[simp] theorem cliffordRealTestMatrix_apply (n : ℕ) (i j : Fin (2 ^ n)) (k : Fin n) :
    cliffordRealTestMatrix n i j k =
      if (cliffordEquiv n).symm j =
          Function.update ((cliffordEquiv n).symm i) k (!((cliffordEquiv n).symm i k)) then
        (cliffordSign n k ((cliffordEquiv n).symm i)).re
      else 0 := by simp only [cliffordRealTestMatrix, Matrix.of_apply]

/-- Every coordinate slice of `cliffordRealTestMatrix n` is orthogonal, so
$\|\mathrm{cliffordRealTestMatrix}(n)\|_{M_{2^n}(\ell^\infty_n(\mathbb{R}))} \le 1$. -/
theorem matrixNorm_cliffordRealTestMatrix_le (n : ℕ) :
    OperatorSpace.matrixNorm ℝ (2 ^ n) (2 ^ n) (cliffordRealTestMatrix n) ≤ 1 := by
  rw [Pi.matrixNorm_apply, ← NNReal.coe_one, NNReal.coe_le_coe]
  refine Finset.sup_le fun k _ ↦ ?_
  rw [← NNReal.coe_le_coe, OperatorSpace.coe_nnMatrixNorm, NNReal.coe_one,
    OperatorSpace.matrixNorm_self]
  refine Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self ?_
  ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
    cliffordRealTestMatrix_apply, Matrix.one_apply, star_trivial]
  let e := cliffordEquiv n
  have hsum : (∑ l : Fin (2 ^ n),
      (if e.symm i = flipBit (e.symm l) k then (cliffordSign n k (e.symm l)).re else 0) *
      (if e.symm j = flipBit (e.symm l) k then (cliffordSign n k (e.symm l)).re else 0)) =
      ∑ s : Fin n → Bool,
      (if e.symm i = flipBit (flipBit s k) k then (cliffordSign n k (flipBit s k)).re else 0) *
      (if e.symm j = flipBit (flipBit s k) k then (cliffordSign n k (flipBit s k)).re else 0) :=
    (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).trans
      (Equiv.sum_comp (flipBitEquiv n k) (fun t ↦
        (if e.symm i = flipBit t k then (cliffordSign n k t).re else 0) *
        (if e.symm j = flipBit t k then (cliffordSign n k t).re else 0))).symm
  change (∑ l : Fin (2 ^ n),
      (if e.symm i = flipBit (e.symm l) k then (cliffordSign n k (e.symm l)).re else 0) *
      (if e.symm j = flipBit (e.symm l) k then (cliffordSign n k (e.symm l)).re else 0)) =
    if i = j then 1 else 0
  rw [hsum]; simp_rw [flipBit_self, re_cliffordSign_flipBit_self]
  rw [Finset.sum_eq_single (e.symm i) (fun s _ hsi ↦ by simp [hsi.symm])
    (fun hi ↦ absurd (Finset.mem_univ (e.symm i)) hi)]
  by_cases hij : i = j
  · subst hij; simp [re_cliffordSign_mul_self]
  · simp [hij, eq_comm]

/-- Applying `cliffordRealCLM n` entrywise to `cliffordRealTestMatrix n` yields matrix norm at
least $n$. -/
theorem matrixNorm_map_cliffordRealCLM_ge (n : ℕ) :
    (n : ℝ) ≤
      OperatorSpace.matrixNorm ℝ (2 ^ n) (2 ^ n)
        ((cliffordRealTestMatrix n).map (cliffordRealCLM n)) := by
  rw [ContinuousLinearMap.matrixNorm_apply]; let e := cliffordEquiv n
  let u : PiLp 2 (fun _ : Fin (2 ^ n) ↦ EuclideanSpace ℝ (Fin n → Bool)) :=
    WithLp.toLp 2 (fun j : Fin (2 ^ n) ↦ EuclideanSpace.single (e.symm j) (1 : ℝ))
  have hu_pos : 0 < ‖u‖ := by
    have hu_sq : ‖u‖ ^ 2 = (2 ^ n : ℝ) := by
      rw [PiLp.norm_sq_eq_of_L2]
      have h1 : ∀ j : Fin (2 ^ n), ‖u j‖ ^ 2 = 1 := fun j ↦ by
        have hunit := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).norm_eq_one (e.symm j)
        change ‖EuclideanSpace.single (e.symm j) (1 : ℝ)‖ ^ 2 = 1; rw [hunit, one_pow]
      simp [h1]
    exact lt_of_le_of_ne (norm_nonneg u) (sq_pos_iff.mp (by rw [hu_sq]; positivity)).symm
  have heigen :
      ContinuousLinearMap.blockCLM ((cliffordRealTestMatrix n).map (cliffordRealCLM n)) u =
      (n : ℝ) • u := by
    ext i s
    have hlhs :
        (ContinuousLinearMap.blockCLM
          ((cliffordRealTestMatrix n).map (cliffordRealCLM n)) u i).ofLp s =
        ∑ j : Fin (2 ^ n), ∑ k : Fin n, cliffordRealTestMatrix n i j k *
          ((cliffordSign n k s).re *
            (EuclideanSpace.single (e.symm j) (1 : ℝ)).ofLp (flipBit s k)) := by
      rw [ContinuousLinearMap.blockCLM_apply, ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.map_apply, cliffordRealCLM_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change cliffordRealTestMatrix n i j k * (cliffordSign n k s).re *
          (EuclideanSpace.single (e.symm j) (1 : ℝ)).ofLp (flipBit s k) = _
      rw [mul_assoc]
    have hrhs : (((n : ℝ) • u) i).ofLp s =
        (n : ℝ) * (EuclideanSpace.single (e.symm i) (1 : ℝ)).ofLp s := rfl
    rw [hlhs, hrhs, Finset.sum_comm]
    by_cases hs : s = e.symm i
    · subst hs
      have hterm : ∀ k : Fin n,
          (∑ j : Fin (2 ^ n), cliffordRealTestMatrix n i j k *
            ((cliffordSign n k (e.symm i)).re *
              (EuclideanSpace.single (e.symm j) (1 : ℝ)).ofLp (flipBit (e.symm i) k))) = 1 :=
        fun k ↦ by
          rw [Finset.sum_eq_single (e (flipBit (e.symm i) k))
            (fun j _ hj ↦ by
              have hne : e.symm j ≠ Function.update (e.symm i) k (!(e.symm i k)) := fun h ↦
                hj (e.symm.injective (by simpa [e, flipBit] using h))
              rw [cliffordRealTestMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
                zero_mul])
            (fun hk ↦ absurd (Finset.mem_univ _) hk)]
          have heq : e.symm (e (flipBit (e.symm i) k)) =
              Function.update (e.symm i) k (!(e.symm i k)) := e.symm_apply_apply _
          rw [cliffordRealTestMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd heq h),
            PiLp.ofLp_single, heq]
          dsimp [flipBit]; rw [Pi.single_eq_same, mul_one, re_cliffordSign_mul_self]
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k]; simp [e]
    · have hzero : ∀ (k : Fin n) (j : Fin (2 ^ n)),
          cliffordRealTestMatrix n i j k *
            ((cliffordSign n k s).re *
              (EuclideanSpace.single (e.symm j) (1 : ℝ)).ofLp (flipBit s k)) = 0 := fun k j ↦ by
        by_cases h1 : e.symm j = Function.update (e.symm i) k (!(e.symm i k))
        · have h2 : flipBit s k ≠ e.symm j := fun heq ↦ hs <| by
            simpa [flipBit_self] using
              congrArg (fun t ↦ flipBit t k) (heq.trans h1 : flipBit s k = flipBit (e.symm i) k)
          rw [PiLp.ofLp_single, Pi.single_eq_of_ne h2, mul_zero, mul_zero]
        · rw [cliffordRealTestMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]
      simp_rw [hzero]; rw [PiLp.ofLp_single, Pi.single_eq_of_ne hs]; simp
  have hle :=
    (ContinuousLinearMap.blockCLM ((cliffordRealTestMatrix n).map (cliffordRealCLM n))).le_opNorm u
  rw [heigen, norm_smul, Real.norm_natCast] at hle; exact le_of_mul_le_mul_right hle hu_pos

/-- Exact amplification lower bound for the real Clifford / CAR map `cliffordRealCLM n`:
$\sqrt{n}\,\|\Phi_n^{\mathbb{R}}\| \le \|(\Phi_n^{\mathbb{R}})_{(2^n)}\|$ for all
$n \in \mathbb{N}$. -/
theorem norm_opAmplify_cliffordCLM_real_ge (n : ℕ) :
    √(n : ℝ) * ‖cliffordRealCLM n‖ ≤ ‖(cliffordRealCLM n).opAmplify (2 ^ n) (2 ^ n)‖ := by
  calc √(n : ℝ) * ‖cliffordRealCLM n‖
      ≤ √(n : ℝ) * √(n : ℝ) :=
          mul_le_mul_of_nonneg_left (norm_cliffordRealCLM_le n) (Real.sqrt_nonneg _)
    _ = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    _ ≤ OperatorSpace.matrixNorm ℝ (2 ^ n) (2 ^ n)
          ((cliffordRealTestMatrix n).map (cliffordRealCLM n)) :=
          matrixNorm_map_cliffordRealCLM_ge n
    _ ≤ ‖(cliffordRealCLM n).opAmplify (2 ^ n) (2 ^ n)‖ *
          OperatorSpace.matrixNorm ℝ (2 ^ n) (2 ^ n) (cliffordRealTestMatrix n) :=
          ContinuousLinearMap.matrixNorm_map_le_opAmplify (2 ^ n) (2 ^ n) (cliffordRealCLM n)
            (cliffordRealTestMatrix n)
    _ ≤ ‖(cliffordRealCLM n).opAmplify (2 ^ n) (2 ^ n)‖ * 1 :=
          mul_le_mul_of_nonneg_left (matrixNorm_cliffordRealTestMatrix_le n) (norm_nonneg _)
    _ = ‖(cliffordRealCLM n).opAmplify (2 ^ n) (2 ^ n)‖ := mul_one _

end Remark3

end Papers.arxiv_2508_02802
