module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Roca-Jerat, Juan Román-Roche, "A
   genetic algorithm to generate maximally orthogonal frames in complex space", arXiv:2504.21084
   (v2), https://arxiv.org/abs/2504.21084v2, DOI: https://doi.org/10.1088/2632-2153/adf53d.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21084.Defs
public import Papers.arxiv_2504_21084.WelchAndDesigns
public import PaperLib.Analysis.InnerProductSpace.GrassmannianFrame.Welch
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Basic

/-!
# Asymptotic Coherence Limits and Classical Coherence Lower Bounds

This module formalizes the asymptotic limits relating frame coherence to the `p`-frame potential
and projective Riesz `s`-energy, together with the Welch–Rankin, orthoplex, and Levenstein
coherence lower bounds and their Grassmannian bound-saturation corollaries, all proved under
standard Lean axioms. (The Bukh–Cox lower bound lives in `BukhCoxPerron` and `BukhCoxBound`.)

## Source correspondence (`arXiv:2504.21084v2` / `main_v2.tex`)

- Section 2.2.5, Eq. (9)–(11) (`eq:mincoherence`, `eq:coherence`, `main_v2.tex:225-248`) &
  Section 3.2, Eq. (18) (`eq:smoothcoherence`, `main_v2.tex:331-334`):
  `tendsto_framePotential_rpow_coherence`, `tendsto_rieszEnergy_rpow_inv_chordal`.
- Section 2.2.5, Eq. (13) (`eq:welchrankin`, `main_v2.tex:258-260`): `welch_rankin_bound`,
  `welch_rankin_bound_eq_welchBound`, `welch_rankin_bound_of_isUnitNormFrame`,
  `welchBound_le_coherence_of_unitNorm` (bridging `FiniteFrame.welchBound` and
  `FiniteFrame.welchBound_le_coherence`).
- Section 2.2.5, Eq. (14) (`eq:orth`, `main_v2.tex:261-263`): `orthoplex_bound`.
- Section 2.2.5, Eq. (15) (`eq:leven`, `main_v2.tex:264-266`): `levenstein_bound`.
- Section 2.2.5 (`main_v2.tex:269`): `isGrassmannianFrame_of_coherence_eq_welch_rankin`,
  `isGrassmannianFrame_of_coherence_eq_orthoplex`,
  `isGrassmannianFrame_of_coherence_eq_levenstein`.
- Shared helper API for `BukhCoxPerron` and `BukhCoxBound`: `card_erase_real`,
  `sq_trace_le_rank_mul_trace_sq`, `d_pos_of_lt_unitNorm`.
-/

public section

namespace Papers.arxiv_2504_21084

open PaperLib
open scoped BigOperators InnerProductSpace RealInnerProductSpace ComplexOrder

/-! ### 1. Asymptotic Coherence Limits -/

section AsymptoticLimits

/-- Real cardinality of `Finset.univ.erase i` in `Fin n` when `1 ≤ n`. -/
theorem card_erase_real {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hn, Nat.cast_one]

private lemma tendsto_const_rpow_inv_mul_atTop {C : ℝ} (hC : 0 < C) (a : ℝ) :
    Filter.Tendsto (fun x : ℝ => C ^ (1 / (a * x))) Filter.atTop (nhds 1) := by
  have hexp : Filter.Tendsto (fun x : ℝ => 1 / (a * x)) Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun x : ℝ => a⁻¹ * x⁻¹) Filter.atTop (nhds (a⁻¹ * 0)) :=
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul a⁻¹
    rw [mul_zero] at hmul
    exact hmul.congr fun x => by rw [one_div, mul_inv_rev, mul_comm]
  have hcomp := (Real.continuous_const_rpow hC.ne').continuousAt.tendsto.comp hexp
  simpa only [Real.rpow_zero, Function.comp_def] using hcomp

private lemma tendsto_rpow_inv_offDiag_sum {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a)
    {M : ℝ} (hM : 0 ≤ M) {g : Fin n → Fin n → ℝ → ℝ}
    (hg_nonneg : ∀ i j x, 0 < x → i ≠ j → 0 ≤ g i j x)
    (hg_le : ∀ i j x, 0 < x → i ≠ j → g i j x ≤ M ^ (a * x))
    (h_att : ∃ i₀ j₀ : Fin n, i₀ ≠ j₀ ∧ ∀ x, 0 < x → M ^ (a * x) ≤ g i₀ j₀ x) :
    Filter.Tendsto
      (fun x : ℝ => (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j x) ^ (1 / (a * x)))
      Filter.atTop (nhds M) := by
  obtain ⟨i₀, j₀, hij₀, hmax⟩ := h_att
  have hcard_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hlo : ∀ᶠ x : ℝ in Filter.atTop,
      M ≤ (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j x) ^ (1 / (a * x)) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    have hax : 0 < a * x := mul_pos ha hx
    have hj₀ : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hij₀.symm, Finset.mem_univ _⟩
    have hinner : M ^ (a * x) ≤ ∑ j ∈ Finset.univ.erase i₀, g i₀ j x :=
      (hmax x hx).trans (Finset.single_le_sum
        (fun j hj => hg_nonneg i₀ j x hx (Finset.ne_of_mem_erase hj).symm) hj₀)
    have hle_sum : M ^ (a * x) ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j x :=
      hinner.trans (Finset.single_le_sum
        (fun i _ => Finset.sum_nonneg fun j hj =>
          hg_nonneg i j x hx (Finset.ne_of_mem_erase hj).symm)
        (Finset.mem_univ i₀))
    calc
      M = (M ^ (a * x)) ^ (1 / (a * x)) := by
        rw [one_div, Real.rpow_rpow_inv hM hax.ne']
      _ ≤ (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j x) ^ (1 / (a * x)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hM _) hle_sum (by positivity)
  have hhi : ∀ᶠ x : ℝ in Filter.atTop,
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j x) ^ (1 / (a * x)) ≤
        (((n : ℝ) * ((n : ℝ) - 1)) ^ (1 / (a * x))) * M := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    have hax : 0 < a * x := mul_pos ha hx
    have hsum_nn : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j x :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
        hg_nonneg i j x hx (Finset.ne_of_mem_erase hj).symm
    have hsum_le :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j x) ≤
          ((n : ℝ) * ((n : ℝ) - 1)) * M ^ (a * x) := by
      calc
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j x)
          ≤ ∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, M ^ (a * x) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
              hg_le i j x hx (Finset.ne_of_mem_erase hj).symm
        _ = ((n : ℝ) * ((n : ℝ) - 1)) * M ^ (a * x) := by
            simp only [Finset.sum_const, nsmul_eq_mul, card_erase_real (by omega : 1 ≤ n),
              Finset.card_univ, Fintype.card_fin]
            ring
    calc
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j x) ^ (1 / (a * x))
        ≤ (((n : ℝ) * ((n : ℝ) - 1)) * M ^ (a * x)) ^ (1 / (a * x)) :=
          Real.rpow_le_rpow hsum_nn hsum_le (by positivity)
      _ = (((n : ℝ) * ((n : ℝ) - 1)) ^ (1 / (a * x))) * ((M ^ (a * x)) ^ (1 / (a * x))) :=
          Real.mul_rpow hcard_pos.le (Real.rpow_nonneg hM _)
      _ = (((n : ℝ) * ((n : ℝ) - 1)) ^ (1 / (a * x))) * M := by
          rw [one_div, Real.rpow_rpow_inv hM hax.ne']
  have ht_hi : Filter.Tendsto
      (fun x : ℝ => (((n : ℝ) * ((n : ℝ) - 1)) ^ (1 / (a * x))) * M)
      Filter.atTop (nhds M) := by
    simpa [one_mul] using (tendsto_const_rpow_inv_mul_atTop hcard_pos a).mul_const M
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_hi hlo hhi

/-- Asymptotic limit recovering frame coherence from the `p`-frame potential:
`lim_{p → ∞} (FP_p(Φ))^{1 / (2p)} = μ(Φ)` for `2 ≤ n`. -/
theorem tendsto_framePotential_rpow_coherence {d n : ℕ} (hn : 2 ≤ n)
    (Φ : Fin n → ComplexSpace d) :
    Filter.Tendsto (fun p : ℝ => (framePotential p Φ) ^ (1 / (2 * p)))
      Filter.atTop (nhds (coherence Φ)) := by
  obtain ⟨i₀, j₀, hij₀, hmax⟩ := exists_pair_overlap_eq_coherence hn Φ
  simp_rw [framePotential_def]
  exact tendsto_rpow_inv_offDiag_sum hn 2 zero_lt_two (coherence_nonneg Φ)
    (fun i j p _ _ => Real.rpow_nonneg (overlap_nonneg _ _) _)
    (fun i j p hp hij =>
      Real.rpow_le_rpow (overlap_nonneg _ _) (overlap_le_coherence Φ hij) (by positivity))
    ⟨i₀, j₀, hij₀, fun p _ => by rw [hmax]⟩

private lemma chordalDistance_antitone_on_Icc {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    chordalDistance y ≤ chordalDistance x := by
  rw [chordalDistance_def, chordalDistance_def]
  have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
  have hy_sq : y ^ 2 ≤ 1 := by nlinarith
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)

/-- Asymptotic limit recovering inverse minimum chordal distance from projective Riesz `s`-energy:
`lim_{s → ∞} (RE_s(Φ))^{1 / s} = (D(μ(Φ)))⁻¹` for `2 ≤ n`, unit-norm `Φ`, and `μ(Φ) < 1`. -/
theorem tendsto_rieszEnergy_rpow_inv_chordal {d n : ℕ} (hn : 2 ≤ n)
    {Φ : Fin n → ComplexSpace d} (hΦ : IsUnitNormVectors Φ) (hcoh : coherence Φ < 1) :
    Filter.Tendsto (fun s : ℝ => (rieszEnergy s Φ) ^ (1 / s))
      Filter.atTop (nhds ((chordalDistance (coherence Φ))⁻¹)) := by
  obtain ⟨i₀, j₀, hij₀, hmax⟩ := exists_pair_overlap_eq_coherence hn Φ
  have hD_pos : 0 < chordalDistance (coherence Φ) :=
    chordalDistance_pos_of_lt_one (coherence_nonneg Φ) hcoh
  have hterm_eq : ∀ {x s : ℝ}, 0 < x → x ^ (-s) = (x⁻¹) ^ s := fun {x s} hx => by
    rw [Real.rpow_neg hx.le, Real.inv_rpow hx.le]
  have hmain := tendsto_rpow_inv_offDiag_sum hn 1 zero_lt_one (inv_nonneg.mpr hD_pos.le)
    (fun i j s _ _ => Real.rpow_nonneg (chordalDistance_nonneg _) _)
    (fun i j s hs hij => by
      simp only [one_mul]
      have hov_le : overlap (Φ i) (Φ j) ≤ coherence Φ := overlap_le_coherence Φ hij
      have hDq_pos : 0 < chordalDistance (overlap (Φ i) (Φ j)) :=
        chordalDistance_pos_of_lt_one (overlap_nonneg _ _) (lt_of_le_of_lt hov_le hcoh)
      have hinv_le : (chordalDistance (overlap (Φ i) (Φ j)))⁻¹ ≤
          (chordalDistance (coherence Φ))⁻¹ :=
        inv_anti₀ hD_pos
          (chordalDistance_antitone_on_Icc (overlap_nonneg _ _) hov_le (coherence_le_one hΦ))
      rw [hterm_eq hDq_pos]
      exact Real.rpow_le_rpow (inv_nonneg.mpr hDq_pos.le) hinv_le hs.le)
    ⟨i₀, j₀, hij₀, fun s _ => by simp only [one_mul, hmax, hterm_eq hD_pos, le_rfl]⟩
  simpa only [one_mul, rieszEnergy_def] using hmain

end AsymptoticLimits

/-! ### 2. Coherence Lower Bounds: Welch–Rankin, Orthoplex, and Levenstein -/

section CoherenceLowerBounds

/-- Trace–rank Cauchy–Schwarz inequality for a complex positive semidefinite matrix `A`:
`(Re tr A)^2 ≤ rank(A) * Re tr (A^2)`. -/
theorem sq_trace_le_rank_mul_trace_sq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosSemidef) :
    (A.trace).re ^ 2 ≤ (A.rank : ℝ) * ((A * A).trace).re := by
  have hH : A.IsHermitian := hA.isHermitian
  let S : Finset (Fin N) := Finset.univ.filter fun i => hH.eigenvalues i ≠ 0
  have hcard : S.card = A.rank := by rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have htr1 : (A.trace).re = ∑ i ∈ S, hH.eigenvalues i := by
    have h := congrArg Complex.re hH.trace_eq_sum_eigenvalues
    simp only [Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] at h
    rw [h, ← Finset.sum_subset (Finset.subset_univ S)]
    intro i _ hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi
  have hcs : (∑ i ∈ S, hH.eigenvalues i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, (hH.eigenvalues i) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) hH.eigenvalues
  have hsub : (∑ i ∈ S, (hH.eigenvalues i) ^ 2) ≤ ∑ i : Fin N, (hH.eigenvalues i) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
  have htr2 : ∑ i : Fin N, (hH.eigenvalues i) ^ 2 = ((A * A).trace).re := by
    let U := hH.eigenvectorUnitary
    let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))
    have hU_star : star U.1 * U.1 = 1 := Unitary.coe_star_mul_self U
    have hspec : A = U.1 * D * star U.1 := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
    have hsq : A * A = U.1 * (D * D) * star U.1 := by
      calc
        A * A = (U.1 * D * star U.1) * (U.1 * D * star U.1) := by rw [hspec]
        _ = U.1 * D * (star U.1 * U.1) * D * star U.1 := by simp only [Matrix.mul_assoc]
        _ = U.1 * (D * D) * star U.1 := by rw [hU_star]; simp [Matrix.mul_assoc]
    have htr_conj : (A * A).trace = (D * D).trace := by
      rw [hsq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_star, one_mul]
    have htr_D : (D * D).trace = ∑ i : Fin N, (((hH.eigenvalues i) ^ 2 : ℝ) : ℂ) := by
      dsimp [D]; rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      exact Finset.sum_congr rfl fun i _ => by rw [← Complex.ofReal_mul, sq]
    simpa only [Complex.re_sum, Complex.ofReal_re] using
      (congrArg Complex.re (htr_conj.trans htr_D)).symm
  rw [htr1, ← hcard, ← htr2]
  exact hcs.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))

/-- Rankin–Borsuk cardinality bound for a real positive semidefinite matrix `M` with
strictly negative off-diagonal entries: `n ≤ M.rank + 1`. -/
private lemma card_le_rank_add_one_of_pos_diag_neg_offDiag {n : ℕ}
    {g : Fin n → Fin n → ℝ} (hsym : ∀ i j, g i j = g j i)
    (hoff : ∀ i j, i ≠ j → g i j < 0)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM_entry : ∀ i j, M i j = (g i j : ℂ))
    (hM_psd : M.PosSemidef) : n ≤ M.rank + 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    let A_R : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => g i.succ j.succ
    let A_C : Matrix (Fin m) (Fin m) ℂ := M.submatrix Fin.succ Fin.succ
    have hA_R_pd : A_R.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (by ext i j; simp [A_R, hsym j.succ i.succ]) fun x hx => ?_
      let xC : Fin m → ℂ := fun i => (x i : ℂ)
      have hc : star xC ⬝ᵥ A_C.mulVec xC = ((x ⬝ᵥ A_R.mulVec x : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, xC, Complex.star_def, Complex.conj_ofReal,
          Matrix.mulVec, A_C, Matrix.submatrix_apply, hM_entry, A_R, Matrix.of_apply,
          Complex.ofReal_sum, Complex.ofReal_mul]
      by_contra hnot_pos
      have hnot_pos' : ¬0 < x ⬝ᵥ A_R.mulVec x := by simpa [star_trivial] using hnot_pos
      have hre_nn : 0 ≤ x ⬝ᵥ A_R.mulVec x := by
        have h0 := (hM_psd.submatrix Fin.succ).re_dotProduct_nonneg xC
        rwa [hc, ← RCLike.ofReal_eq_complex_ofReal, RCLike.ofReal_re] at h0
      have hzero : x ⬝ᵥ A_R.mulVec x = 0 := le_antisymm (not_lt.mp hnot_pos') hre_nn
      let y : Fin (m + 1) → ℝ := Fin.cases 0 (fun i => |x i|)
      let yC : Fin (m + 1) → ℂ := fun k => (y k : ℂ)
      have hy_quad_c : star yC ⬝ᵥ M.mulVec yC =
          ((∑ i : Fin m, ∑ j : Fin m, |x i| * g i.succ j.succ * |x j| : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, yC, Complex.star_def, Complex.conj_ofReal,
          Matrix.mulVec, hM_entry, Fin.sum_univ_succ, y, Fin.cases_zero, Complex.ofReal_zero,
          zero_mul, mul_zero, zero_add, Fin.cases_succ, Complex.ofReal_sum]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          push_cast; ring
      have hx_quad_eq : x ⬝ᵥ A_R.mulVec x =
          ∑ i : Fin m, ∑ j : Fin m, x i * g i.succ j.succ * x j := by
        simp only [dotProduct, Matrix.mulVec, A_R, Matrix.of_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hle_abs : (∑ i : Fin m, ∑ j : Fin m, |x i| * g i.succ j.succ * |x j|) ≤
          ∑ i : Fin m, ∑ j : Fin m, x i * g i.succ j.succ * x j := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · subst hij
          exact le_of_eq (by rw [mul_right_comm |x i|, ← sq, sq_abs]; ring)
        · have hg_neg := hoff i.succ j.succ ((Fin.succ_injective m).ne hij)
          have habs : x i * x j ≤ |x i| * |x j| := by rw [← abs_mul]; exact le_abs_self _
          nlinarith
      have hy_zero : (∑ i : Fin m, ∑ j : Fin m, |x i| * g i.succ j.succ * |x j|) = 0 := by
        have hnn := hM_psd.re_dotProduct_nonneg yC
        rw [hy_quad_c, ← RCLike.ofReal_eq_complex_ofReal, RCLike.ofReal_re] at hnn; linarith
      have hMy_zero : M.mulVec yC = 0 :=
        hM_psd.dotProduct_mulVec_zero_iff.mp (by rw [hy_quad_c, hy_zero, Complex.ofReal_zero])
      have hrow0_zero : ∑ j : Fin m, g 0 j.succ * |x j| = 0 := by
        have hc : M.mulVec yC 0 = ((∑ j : Fin m, g 0 j.succ * |x j| : ℝ) : ℂ) := by
          simp [Matrix.mulVec, dotProduct, hM_entry, yC, Fin.sum_univ_succ, y, Complex.ofReal_sum]
        have hre := congrArg Complex.re (hc.symm.trans (congrFun hMy_zero 0))
        simpa using hre
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, x j₀ ≠ 0 := Function.ne_iff.mp hx
      have hsum_neg : ∑ j : Fin m, g 0 j.succ * |x j| < 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        have h1 := mul_neg_of_neg_of_pos (hoff 0 j₀.succ (Fin.succ_ne_zero j₀).symm)
          (abs_pos.mpr hj₀)
        have h2 : ∑ j ∈ Finset.univ.erase j₀, g 0 j.succ * |x j| ≤ 0 :=
          Finset.sum_nonpos fun j _ =>
            mul_nonpos_of_nonpos_of_nonneg (hoff 0 j.succ (Fin.succ_ne_zero j).symm).le
              (abs_nonneg (x j))
        linarith
      exact hsum_neg.ne hrow0_zero
    have hdet_C_ne : A_C.det ≠ 0 := by
      have hmap : A_C = (algebraMap ℝ ℂ).mapMatrix A_R := by ext i j; simp [A_C, A_R, hM_entry]
      rw [hmap, ← RingHom.map_det, ← map_zero (algebraMap ℝ ℂ)]
      exact (algebraMap ℝ ℂ).injective.ne_iff.mpr hA_R_pd.det_pos.ne'
    have hrank_le : A_C.rank ≤ M.rank := Matrix.rank_submatrix_le M Fin.succ Fin.succ
    rw [Matrix.rank_of_det_ne_zero hdet_C_ne, Fintype.card_fin] at hrank_le; omega

/-- Any dimension `d` supporting a unit-norm family of size `n > d` satisfies `1 ≤ d`. -/
theorem d_pos_of_lt_unitNorm {d n : ℕ} (hdn : d < n) {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) : 1 ≤ d := by
  by_contra hd0; have hd_eq : d = 0 := by omega
  subst hd_eq; have h1 := hΦ.norm_eq_one ⟨0, by omega⟩
  rw [Subsingleton.elim (Φ ⟨0, by omega⟩) 0, norm_zero] at h1; exact zero_ne_one h1

private lemma inner_eq_sum_coords_local {d : ℕ} (u v : ComplexSpace d) :
    ⟪u, v⟫_ℂ = ∑ a : Fin d, star (u a) * v a := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun a _ => by rw [RCLike.inner_apply, ← Complex.star_def, mul_comm]

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.sq_norm]

private lemma framePotential_nat_le_coherence_pow {d n : ℕ} (p : ℕ)
    (Φ : Fin n → ComplexSpace d) :
    framePotential (p : ℝ) Φ ≤ (n : ℝ) * ((n : ℝ) - 1) * (coherence Φ) ^ (2 * p) := by
  rcases le_or_gt 2 n with hn | hn
  · rw [framePotential_nat]
    calc
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (overlap (Φ i) (Φ j)) ^ (2 * p))
        ≤ ∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, (coherence Φ) ^ (2 * p) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
            pow_le_pow_left₀ (overlap_nonneg _ _)
              (overlap_le_coherence Φ (Finset.ne_of_mem_erase hj).symm) (2 * p)
      _ = (n : ℝ) * ((n : ℝ) - 1) * (coherence Φ) ^ (2 * p) := by
          simp only [Finset.sum_const, nsmul_eq_mul, card_erase_real (by omega : 1 ≤ n),
            Finset.card_univ, Fintype.card_fin]; ring
  · interval_cases n <;> simp [framePotential_nat]

/-- Welch–Rankin coherence lower bound (Eq. (13)): for `d < n` and unit-norm vectors
`Φ : Fin n → ℂ^d`, `√((n - d) / (d (n - 1))) ≤ μ(Φ)`. -/
theorem welch_rankin_bound {d n : ℕ} (hdn : d < n) {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) :
    Real.sqrt (((n : ℝ) - (d : ℝ)) / ((d : ℝ) * ((n : ℝ) - 1))) ≤ coherence Φ := by
  have hd : 1 ≤ d := d_pos_of_lt_unitNorm hdn hΦ
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < n := by linarith
  have hfp := framePotential_nat_le_coherence_pow 1 Φ
  simp only [Nat.cast_one, Nat.mul_one] at hfp
  have hle := (welch_bound_one hd hΦ).trans hfp
  have hdiv : ((n : ℝ) - (d : ℝ)) / ((d : ℝ) * ((n : ℝ) - 1)) ≤ (coherence Φ) ^ 2 := by
    rw [div_le_iff₀ (mul_pos hd_pos hn1_pos)]
    have hmul := mul_le_mul_of_nonneg_left hle hd_pos.le
    have hsimp : (d : ℝ) * ((n : ℝ) ^ 2 / (d : ℝ) - (n : ℝ)) =
        (n : ℝ) ^ 2 - (n : ℝ) * (d : ℝ) := by field_simp
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨coherence_nonneg Φ, hdiv⟩

/-- Exact match between the Welch–Rankin formula and `FiniteFrame.welchBound n d` when
`1 ≤ d < n`. -/
theorem welch_rankin_bound_eq_welchBound {d n : ℕ} (hd : 1 ≤ d) (hdn : d < n) :
    Real.sqrt (((n : ℝ) - (d : ℝ)) / ((d : ℝ) * ((n : ℝ) - 1))) =
      FiniteFrame.welchBound n d :=
  (FiniteFrame.welchBound_eq_sqrt hd (by omega)).symm

/-- Direct `FiniteFrame.welchBound_le_coherence` bridge for unit-norm frames `Φ : Fin n → ℂ^d`
(`1 ≤ d < n`). -/
theorem welch_rankin_bound_of_isUnitNormFrame {d n : ℕ} (hd : 1 ≤ d) (hdn : d < n)
    {Φ : Fin n → ComplexSpace d} (hΦ : IsUnitNormFrame Φ) :
    Real.sqrt (((n : ℝ) - (d : ℝ)) / ((d : ℝ) * ((n : ℝ) - 1))) ≤ coherence Φ := by
  rw [welch_rankin_bound_eq_welchBound hd hdn, coherence_eq_finiteFrame]
  simpa [Fintype.card_fin, finrank_euclideanSpace_fin] using
    FiniteFrame.welchBound_le_coherence ((isUnitNormFrame_iff_finiteFrame hdn.le).mp hΦ)

/-- Equivalence between `FiniteFrame.welchBound n d ≤ coherence Φ` and the Welch–Rankin
inequality for unit-norm configurations `Φ : Fin n → ℂ^d` (`d < n`). -/
theorem welchBound_le_coherence_of_unitNorm {d n : ℕ} (hdn : d < n)
    {Φ : Fin n → ComplexSpace d} (hΦ : IsUnitNormVectors Φ) :
    FiniteFrame.welchBound n d ≤ coherence Φ := by
  have hd : 1 ≤ d := d_pos_of_lt_unitNorm hdn hΦ
  rw [← welch_rankin_bound_eq_welchBound hd hdn]
  exact welch_rankin_bound hdn hΦ

/-- Saturation of the Welch–Rankin lower bound (`main_v2.tex:269`): any unit-norm configuration
`Φ : Fin n → ℂ^d` with `d < n` whose coherence equals `√((n - d) / (d (n - 1)))` is a
Grassmannian frame. -/
theorem isGrassmannianFrame_of_coherence_eq_welch_rankin {d n : ℕ} (hdn : d < n)
    {Φ : Fin n → ComplexSpace d} (hΦ : IsUnitNormVectors Φ)
    (heq : coherence Φ = Real.sqrt (((n : ℝ) - (d : ℝ)) / ((d : ℝ) * ((n : ℝ) - 1)))) :
    IsGrassmannianFrame Φ :=
  isGrassmannianFrame_iff.mpr ⟨hΦ, fun _ hΨ => heq.le.trans (welch_rankin_bound hdn hΨ)⟩

private lemma exists_traceless_gram {d n : ℕ} (hd : 1 ≤ d) {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) :
    ∃ M : Matrix (Fin n) (Fin n) ℂ,
      (∀ i j, M i j = (((overlap (Φ i) (Φ j) ^ 2 - 1 / (d : ℝ) : ℝ)) : ℂ)) ∧
      M.PosSemidef ∧ M.rank ≤ d ^ 2 - 1 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  let e : Fin (d ^ 2) ≃ Fin d × Fin d :=
    (Equiv.cast (congrArg Fin (sq d))).trans finProdFinEquiv.symm
  let X : Matrix (Fin n) (Fin (d ^ 2)) ℂ := Matrix.of fun i r =>
    Φ i (e r).1 * star (Φ i (e r).2) -
      if (e r).1 = (e r).2 then (((1 : ℝ) / (d : ℝ) : ℝ) : ℂ) else 0
  let M : Matrix (Fin n) (Fin n) ℂ := X * X.conjTranspose
  refine ⟨M, ?_, Matrix.posSemidef_self_mul_conjTranspose X, ?_⟩
  · intro i j
    simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, X, Matrix.of_apply]
    rw [e.sum_comp (fun p : Fin d × Fin d =>
      (Φ i p.1 * star (Φ i p.2) - if p.1 = p.2 then (((1 : ℝ) / (d : ℝ) : ℝ) : ℂ) else 0) *
      star (Φ j p.1 * star (Φ j p.2) -
        if p.1 = p.2 then (((1 : ℝ) / (d : ℝ) : ℝ) : ℂ) else 0)), Fintype.sum_prod_type]
    have hnorm_sq : ∀ k : Fin n, (∑ a : Fin d, Φ k a * star (Φ k a)) = 1 := fun k => by
      have h1 : (∑ a : Fin d, Φ k a * star (Φ k a)) = ∑ a : Fin d, ((‖Φ k a‖ ^ 2 : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun a _ => by rw [mul_comm, star_mul_self_eq_norm_sq]
      rw [h1, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq, hΦ.norm_eq_one k, one_pow,
        Complex.ofReal_one]
    have hprod_sum :
        (∑ a : Fin d, ∑ b : Fin d, (Φ i a * star (Φ i b)) * (star (Φ j a) * Φ j b)) =
          ((overlap (Φ i) (Φ j) ^ 2 : ℝ) : ℂ) := by
      rw [overlap_def, ← star_mul_self_eq_norm_sq, inner_eq_sum_coords_local, star_sum,
        Finset.sum_mul]
      simp only [Finset.mul_sum, star_mul', star_star]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hexpand : ∀ a b : Fin d,
        (Φ i a * star (Φ i b) - if a = b then (((1 : ℝ) / (d : ℝ) : ℝ) : ℂ) else 0) *
        star (Φ j a * star (Φ j b) - if a = b then (((1 : ℝ) / (d : ℝ) : ℝ) : ℂ) else 0) =
        (Φ i a * star (Φ i b)) * (star (Φ j a) * Φ j b) -
          (if a = b then (((1 : ℝ) / (d : ℝ) : ℝ) : ℂ) * (Φ i a * star (Φ i b)) else 0) -
          (if a = b then (((1 : ℝ) / (d : ℝ) : ℝ) : ℂ) * (star (Φ j a) * Φ j b) else 0) +
          (if a = b then (((1 : ℝ) / (d : ℝ) : ℝ) : ℂ) ^ 2 else 0) := fun a b => by
      by_cases hab : a = b <;> simp [hab, star_mul']; ring
    have hj_sq : (∑ a : Fin d, star (Φ j a) * Φ j a) = 1 := by simpa [mul_comm] using hnorm_sq j
    simp only [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, hprod_sum,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hnorm_sq i, hj_sq, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp; ring
  · have hlt : M.rank < d ^ 2 := by
      rw [Matrix.rank_self_mul_conjTranspose, ← Matrix.rank_transpose,
        Matrix.rank_eq_finrank_span_cols]
      let w : Fin (d ^ 2) → ℂ := fun r => if (e r).1 = (e r).2 then 1 else 0
      let K_sub : Submodule ℂ (Fin (d ^ 2) → ℂ) :=
        { carrier := {v | ∑ r : Fin (d ^ 2), w r * v r = 0}
          add_mem' := fun {u v} hu hv => by
            rw [Set.mem_ofPred_eq] at hu hv
            change ∑ r : Fin (d ^ 2), w r * (u r + v r) = 0
            simp only [mul_add, Finset.sum_add_distrib, hu, hv, add_zero]
          zero_mem' := by simp
          smul_mem' := fun c {v} hv => by
            rw [Set.mem_ofPred_eq] at hv
            change ∑ r : Fin (d ^ 2), w r * (c * v r) = 0
            simp only [mul_left_comm (w _) c, ← Finset.mul_sum, hv, mul_zero] }
      have hS_le_K : Submodule.span ℂ (Set.range X.transpose.col) ≤ K_sub := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        change ∑ r : Fin (d ^ 2), w r * X.transpose.col i r = 0
        simp only [Matrix.col_apply, Matrix.transpose_apply, X, Matrix.of_apply, w]
        rw [e.sum_comp (fun p : Fin d × Fin d =>
          (if p.1 = p.2 then (1 : ℂ) else 0) * (Φ i p.1 * star (Φ i p.2) -
            if p.1 = p.2 then (((1 : ℝ) / (d : ℝ) : ℝ) : ℂ) else 0)), Fintype.sum_prod_type]
        have hrow : ∀ a : Fin d,
            (∑ b : Fin d, (if a = b then (1 : ℂ) else 0) * (Φ i a * star (Φ i b) -
              if a = b then (((1 : ℝ) / (d : ℝ) : ℝ) : ℂ) else 0)) =
            ((‖Φ i a‖ ^ 2 : ℝ) : ℂ) - (((1 : ℝ) / (d : ℝ) : ℝ) : ℂ) := fun a => by
          rw [Finset.sum_eq_single a]
          · simp only [↓reduceIte, one_mul]; rw [mul_comm (Φ i a), star_mul_self_eq_norm_sq]
          · intro b _ hba; simp [hba.symm]
          · intro ha; exact False.elim (ha (Finset.mem_univ a))
        simp only [hrow, Finset.sum_sub_distrib, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq,
          hΦ.norm_eq_one i, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; push_cast; field_simp; ring
      have hK_lt_top : K_sub < ⊤ := by
        rw [lt_top_iff_ne_top]; intro htop
        have hw_mem : star w ∈ K_sub := htop ▸ Submodule.mem_top
        change ∑ r : Fin (d ^ 2), w r * star (w r) = 0 at hw_mem
        let r0 : Fin (d ^ 2) := e.symm (⟨0, by omega⟩, ⟨0, by omega⟩)
        have hpos : 0 < ∑ r : Fin (d ^ 2), ‖w r‖ ^ 2 :=
          lt_of_lt_of_le (by simp [w, r0]) (Finset.single_le_sum (f := fun r => ‖w r‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ r0))
        have hc : (∑ r : Fin (d ^ 2), w r * star (w r)) =
            ((∑ r : Fin (d ^ 2), ‖w r‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun r _ => by rw [mul_comm, star_mul_self_eq_norm_sq]
        rw [hc] at hw_mem; exact hpos.ne' (Complex.ofReal_injective hw_mem)
      simpa [finrank_top, Module.finrank_pi, Fintype.card_fin] using
        (Submodule.finrank_mono hS_le_K).trans_lt (Submodule.finrank_lt_finrank_of_lt hK_lt_top)
    omega

/-- Orthoplex coherence lower bound: for `d^2 < n` and unit-norm vectors `Φ : Fin n → ℂ^d`,
`1 / √d ≤ μ(Φ)`. -/
theorem orthoplex_bound {d n : ℕ} (hdn : d ^ 2 < n) {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) :
    1 / Real.sqrt (d : ℝ) ≤ coherence Φ := by
  have hd_lt_n : d < n := by nlinarith [Nat.zero_le d]
  have hd : 1 ≤ d := d_pos_of_lt_unitNorm hd_lt_n hΦ
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨M, hentry, hM_psd, hrank⟩ := exists_traceless_gram hd hΦ
  by_contra hlt; push Not at hlt
  have hcoh_sq : (coherence Φ) ^ 2 < 1 / (d : ℝ) := by
    have h1 := pow_lt_pow_left₀ hlt (coherence_nonneg Φ) two_ne_zero
    rwa [div_pow, one_pow, Real.sq_sqrt hd_pos.le] at h1
  let g : Fin n → Fin n → ℝ := fun i j => overlap (Φ i) (Φ j) ^ 2 - 1 / (d : ℝ)
  have hoff : ∀ i j, i ≠ j → g i j < 0 := fun i j hij => by
    have hsq := pow_le_pow_left₀ (overlap_nonneg _ _) (overlap_le_coherence Φ hij) 2
    dsimp [g]; linarith
  by_cases hd1_eq : d = 1
  · subst hd1_eq
    let v : Fin n → ℂ := fun _ => 1
    have hquad_nn : 0 ≤ (star v ⬝ᵥ M.mulVec v).re := hM_psd.re_dotProduct_nonneg v
    have hc : star v ⬝ᵥ M.mulVec v = ((∑ i : Fin n, ∑ j : Fin n, g i j : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, v, star_one, one_mul, Matrix.mulVec, mul_one, hentry,
        g, Complex.ofReal_sum]
    rw [hc, Complex.ofReal_re] at hquad_nn
    let i0 : Fin n := ⟨0, by omega⟩; let j0 : Fin n := ⟨1, by omega⟩
    have hj0 : j0 ∈ Finset.univ.erase i0 :=
      Finset.mem_erase.mpr ⟨by simp [i0, j0, Fin.ext_iff], Finset.mem_univ _⟩
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, g i j) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j :=
      Finset.sum_congr rfl fun i _ => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp [g, overlap_self_of_norm_eq_one (hΦ.norm_eq_one i)]
    have hrow0 : (∑ j ∈ Finset.univ.erase i0, g i0 j) < 0 := by
      rw [← Finset.add_sum_erase _ _ hj0]
      linarith [hoff i0 j0 (Finset.ne_of_mem_erase hj0).symm,
        Finset.sum_nonpos (s := (Finset.univ.erase i0).erase j0) fun j hj =>
          (hoff i0 j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)).symm).le]
    have hall_neg : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j) < 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      linarith [Finset.sum_nonpos (s := Finset.univ.erase i0) fun i _ =>
        Finset.sum_nonpos (s := Finset.univ.erase i) fun j hj =>
          (hoff i j (Finset.ne_of_mem_erase hj).symm).le]
    linarith
  · have hd2_ge : 2 ≤ d := by omega
    have hn_le_rank := card_le_rank_add_one_of_pos_diag_neg_offDiag
      (fun i j => by simp only [g, overlap_comm (Φ i) (Φ j)]) hoff hentry hM_psd
    have hd2_ge1 : 1 ≤ d ^ 2 := by nlinarith
    omega

/-- Saturation of the orthoplex lower bound (`main_v2.tex:269`): any unit-norm configuration
`Φ : Fin n → ℂ^d` with `d^2 < n` whose coherence equals `1 / √d` is a Grassmannian frame. -/
theorem isGrassmannianFrame_of_coherence_eq_orthoplex {d n : ℕ} (hdn : d ^ 2 < n)
    {Φ : Fin n → ComplexSpace d} (hΦ : IsUnitNormVectors Φ)
    (heq : coherence Φ = 1 / Real.sqrt (d : ℝ)) :
    IsGrassmannianFrame Φ :=
  isGrassmannianFrame_iff.mpr ⟨hΦ, fun _ hΨ => heq.le.trans (orthoplex_bound hdn hΨ)⟩

/-- Levenstein coherence lower bound: for `d^2 < n` and unit-norm vectors `Φ : Fin n → ℂ^d`,
`√((2 n - d (d + 1)) / ((n - d) (d + 1))) ≤ μ(Φ)`. -/
theorem levenstein_bound {d n : ℕ} (hdn : d ^ 2 < n) {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) :
    Real.sqrt ((2 * (n : ℝ) - (d : ℝ) * ((d : ℝ) + 1)) /
      (((n : ℝ) - (d : ℝ)) * ((d : ℝ) + 1))) ≤ coherence Φ := by
  have hd_lt_n : d < n := by nlinarith [Nat.zero_le d]
  have hd : 1 ≤ d := d_pos_of_lt_unitNorm hd_lt_n hΦ
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hnd_pos : (0 : ℝ) < (n : ℝ) - (d : ℝ) := by
    have : (d : ℝ) < n := by exact_mod_cast hd_lt_n
    linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  by_cases hd_eq1 : d = 1
  · subst hd_eq1
    have horth := orthoplex_bound (d := 1) hdn hΦ
    simp only [Nat.cast_one, Real.sqrt_one, div_one] at horth ⊢
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have harg : (2 * (n : ℝ) - 1 * (1 + 1)) / (((n : ℝ) - 1) * (1 + 1)) = 1 := by
      field_simp; ring
    rw [harg, Real.sqrt_one]; exact horth
  · have hd2_ge : 2 ≤ d := by omega
    obtain ⟨M, hentry, hM_psd, hrank⟩ := exists_traceless_gram hd hΦ
    have htr1 : (M.trace).re = (n : ℝ) * (1 - 1 / (d : ℝ)) := by
      have hc : M.trace = (((n : ℝ) * (1 - 1 / (d : ℝ)) : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, hentry,
          overlap_self_of_norm_eq_one (hΦ.norm_eq_one _), one_pow, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.ofReal_mul,
          Complex.ofReal_natCast]
      rw [hc, Complex.ofReal_re]
    have hM2_c : (M * M).trace =
        ((∑ i : Fin n, ∑ j : Fin n,
          (overlap (Φ i) (Φ j) ^ 2 - 1 / (d : ℝ)) ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hentry, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [overlap_comm (Φ j) (Φ i), ← Complex.ofReal_mul]
        exact congrArg Complex.ofReal (sq _).symm
    have hfp1_sum : framePotential 1 Φ =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, overlap (Φ i) (Φ j) ^ 2 := by
      simpa using framePotential_nat 1 Φ
    have hfp2_sum : framePotential 2 Φ =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, overlap (Φ i) (Φ j) ^ 4 := by
      simpa [show (2 : ℕ) * 2 = 4 from rfl] using framePotential_nat 2 Φ
    have htr2 : ((M * M).trace).re =
        (n : ℝ) * (1 - 1 / (d : ℝ)) ^ 2 + framePotential 2 Φ -
          (2 / (d : ℝ)) * framePotential 1 Φ +
          (n : ℝ) * ((n : ℝ) - 1) / (d : ℝ) ^ 2 := by
      rw [hM2_c, Complex.ofReal_re]
      have hsplit : ∀ i : Fin n,
          (∑ j : Fin n, (overlap (Φ i) (Φ j) ^ 2 - 1 / (d : ℝ)) ^ 2) =
            (1 - 1 / (d : ℝ)) ^ 2 +
              (∑ j ∈ Finset.univ.erase i, overlap (Φ i) (Φ j) ^ 4) -
              (2 / (d : ℝ)) * (∑ j ∈ Finset.univ.erase i, overlap (Φ i) (Φ j) ^ 2) +
              ((n : ℝ) - 1) / (d : ℝ) ^ 2 := fun i => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          overlap_self_of_norm_eq_one (hΦ.norm_eq_one i), one_pow]
        have hexp : ∀ j ∈ Finset.univ.erase i,
            (overlap (Φ i) (Φ j) ^ 2 - 1 / (d : ℝ)) ^ 2 =
              overlap (Φ i) (Φ j) ^ 4 - (2 / (d : ℝ)) * overlap (Φ i) (Φ j) ^ 2 +
                1 / (d : ℝ) ^ 2 := fun _ _ => by ring
        rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
          card_erase_real (by omega : 1 ≤ n) i]
        ring
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hfp1_sum, hfp2_sum]; ring
    have htr2_nn : 0 ≤ ((M * M).trace).re := by
      rw [hM2_c, Complex.ofReal_re]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hrank_le : (M.rank : ℝ) ≤ (d : ℝ) ^ 2 - 1 := by
      have hcast : (M.rank : ℝ) ≤ ((d ^ 2 - 1 : ℕ) : ℝ) := by exact_mod_cast hrank
      rwa [Nat.cast_sub (by nlinarith : 1 ≤ d ^ 2), Nat.cast_pow, Nat.cast_one] at hcast
    have hbound1 : ((n : ℝ) * (1 - 1 / (d : ℝ))) ^ 2 ≤
        ((d : ℝ) ^ 2 - 1) * ((M * M).trace).re := by
      rw [← htr1]
      exact (sq_trace_le_rank_mul_trace_sq hM_psd).trans
        (mul_le_mul_of_nonneg_right hrank_le htr2_nn)
    set μ : ℝ := coherence Φ
    have hle_fp : framePotential 2 Φ ≤ μ ^ 2 * framePotential 1 Φ := by
      rw [hfp1_sum, hfp2_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hsq_le := pow_le_pow_left₀ (overlap_nonneg _ _)
        (overlap_le_coherence Φ (Finset.ne_of_mem_erase hj).symm) 2
      rw [show overlap (Φ i) (Φ j) ^ 4 =
        overlap (Φ i) (Φ j) ^ 2 * overlap (Φ i) (Φ j) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    have hd2_1_pos : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd2_ge
      nlinarith
    have hbound2 : ((n : ℝ) * (1 - 1 / (d : ℝ))) ^ 2 ≤
        ((d : ℝ) ^ 2 - 1) *
          ((n : ℝ) * (1 - 1 / (d : ℝ)) ^ 2 + (μ ^ 2 - 2 / (d : ℝ)) * framePotential 1 Φ +
            (n : ℝ) * ((n : ℝ) - 1) / (d : ℝ) ^ 2) := by
      rw [htr2] at hbound1
      exact hbound1.trans (mul_le_mul_of_nonneg_left (by linarith) hd2_1_pos.le)
    have hdiv_le :
        (2 * (n : ℝ) - (d : ℝ) * ((d : ℝ) + 1)) / (((n : ℝ) - (d : ℝ)) * ((d : ℝ) + 1)) ≤
          μ ^ 2 := by
      rw [div_le_iff₀ (mul_pos hnd_pos hd1_pos)]
      by_cases hμ_ge : 2 / (d : ℝ) ≤ μ ^ 2
      · have hd2_lt_n : (d : ℝ) ^ 2 < (n : ℝ) := by exact_mod_cast hdn
        have hsub : 2 * (n : ℝ) - (d : ℝ) * ((d : ℝ) + 1) ≤
            (2 / (d : ℝ)) * (((n : ℝ) - (d : ℝ)) * ((d : ℝ) + 1)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hd_pos]; nlinarith
        exact hsub.trans (mul_le_mul_of_nonneg_right hμ_ge (mul_pos hnd_pos hd1_pos).le)
      · push Not at hμ_ge
        have hfp1_rep : (μ ^ 2 - 2 / (d : ℝ)) * framePotential 1 Φ ≤
            (μ ^ 2 - 2 / (d : ℝ)) * ((n : ℝ) ^ 2 / (d : ℝ) - (n : ℝ)) :=
          mul_le_mul_of_nonpos_left (welch_bound_one hd hΦ) (by linarith)
        have hbound3 : ((n : ℝ) * (1 - 1 / (d : ℝ))) ^ 2 ≤
            ((d : ℝ) ^ 2 - 1) *
              ((n : ℝ) * (1 - 1 / (d : ℝ)) ^ 2 +
                (μ ^ 2 - 2 / (d : ℝ)) * ((n : ℝ) ^ 2 / (d : ℝ) - (n : ℝ)) +
                (n : ℝ) * ((n : ℝ) - 1) / (d : ℝ) ^ 2) :=
          hbound2.trans (mul_le_mul_of_nonneg_left (by linarith) hd2_1_pos.le)
        have hmul_d2 := mul_le_mul_of_nonneg_left hbound3 (sq_nonneg (d : ℝ))
        have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
        have hid : (d : ℝ) ^ 2 *
              (((d : ℝ) ^ 2 - 1) *
                ((n : ℝ) * (1 - 1 / (d : ℝ)) ^ 2 +
                  (μ ^ 2 - 2 / (d : ℝ)) * ((n : ℝ) ^ 2 / (d : ℝ) - (n : ℝ)) +
                  (n : ℝ) * ((n : ℝ) - 1) / (d : ℝ) ^ 2) -
                ((n : ℝ) * (1 - 1 / (d : ℝ))) ^ 2) =
            (d : ℝ) * (n : ℝ) * ((d : ℝ) - 1) *
              (μ ^ 2 * (((n : ℝ) - (d : ℝ)) * ((d : ℝ) + 1)) -
                (2 * (n : ℝ) - (d : ℝ) * ((d : ℝ) + 1))) := by field_simp; ring
        have hprod_pos : 0 < (d : ℝ) * (n : ℝ) * ((d : ℝ) - 1) := by
          have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast hd2_ge
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          exact mul_pos (mul_pos hd_pos hn_pos) (by linarith)
        nlinarith
    exact Real.sqrt_le_iff.mpr ⟨coherence_nonneg Φ, hdiv_le⟩

/-- Saturation of the Levenstein lower bound (`main_v2.tex:269`): any unit-norm configuration
`Φ : Fin n → ℂ^d` with `d^2 < n` whose coherence equals
`√((2 n - d (d + 1)) / ((n - d) (d + 1)))` is a Grassmannian frame. -/
theorem isGrassmannianFrame_of_coherence_eq_levenstein {d n : ℕ} (hdn : d ^ 2 < n)
    {Φ : Fin n → ComplexSpace d} (hΦ : IsUnitNormVectors Φ)
    (heq : coherence Φ =
      Real.sqrt ((2 * (n : ℝ) - (d : ℝ) * ((d : ℝ) + 1)) /
        (((n : ℝ) - (d : ℝ)) * ((d : ℝ) + 1)))) :
    IsGrassmannianFrame Φ :=
  isGrassmannianFrame_iff.mpr ⟨hΦ, fun _ hΨ => heq.le.trans (levenstein_bound hdn hΨ)⟩

end CoherenceLowerBounds

end Papers.arxiv_2504_21084
