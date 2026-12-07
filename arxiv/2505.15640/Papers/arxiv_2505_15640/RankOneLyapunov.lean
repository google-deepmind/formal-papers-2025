module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ninoslav Truhar, Krešimir Veselić,
   "Damping optimization of discrete mechanical systems -- rod/string model", arXiv:2505.15640v1,
   https://arxiv.org/abs/2505.15640. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability

import PaperLib.Analysis.Matrix.HurwitzLyapunov

/-!
# Rank-One Damped Oscillator Lyapunov Solution and Veselić Trace Formula

Hurwitz stability, explicit closed-form Lyapunov solution, Veselić trace decomposition, optimal
viscosity minimization, and spectral-truncation dimension dependence for rank-one damped
oscillators.

## Main declarations

- `Papers.arxiv_2505_15640.rankOneDampedMatrix`,
  `Papers.arxiv_2505_15640.isHurwitzStable_rankOneDampedMatrix`: rank-one damped oscillator
  matrix and Hurwitz stability.
- `Papers.arxiv_2505_15640.rankOneLyapX₁₂`, `Papers.arxiv_2505_15640.rankOneLyapS`,
  `Papers.arxiv_2505_15640.rankOneLyapX₂₂`, `Papers.arxiv_2505_15640.rankOneLyapX₁₁`,
  `Papers.arxiv_2505_15640.rankOneLyapSol`, `Papers.arxiv_2505_15640.isSymm_rankOneLyapSol`,
  `Papers.arxiv_2505_15640.rankOneLyapSol_lyapunov`,
  `Papers.arxiv_2505_15640.eq_rankOneLyapSol_of_lyapunov`: closed-form symmetric Lyapunov
  solution to `Aᵀ * X + X * A = -1` and uniqueness.
- `Papers.arxiv_2505_15640.rankOneLyapX₂₂_diag`,
  `Papers.arxiv_2505_15640.rankOneLyapX₁₁_diag`, `Papers.arxiv_2505_15640.veselicCoeffA`,
  `Papers.arxiv_2505_15640.veselicCoeffB`, `Papers.arxiv_2505_15640.veselicTopCoeffA`,
  `Papers.arxiv_2505_15640.veselicTopCoeffB`,
  `Papers.arxiv_2505_15640.trace_diag_mul_rankOneLyapSol`,
  `Papers.arxiv_2505_15640.trace_topDiag_mul_rankOneLyapSol`: diagonal formulas and Veselić
  `a / v + b * v` trace identities.
- `Papers.arxiv_2505_15640.isLeast_div_add_mul`,
  `Papers.arxiv_2505_15640.eq_sqrt_div_of_div_add_mul_eq`,
  `Papers.arxiv_2505_15640.isLeast_trace_diag_mul_rankOneLyapSol`,
  `Papers.arxiv_2505_15640.isLeast_trace_topDiag_mul_rankOneLyapSol`: unique optimal viscosity
  `v = √(a / b)` and minimal trace `2 * √(a * b)`.
- `Papers.arxiv_2505_15640.cutoffIndicator`,
  `Papers.arxiv_2505_15640.partialVeselicCoeffA`,
  `Papers.arxiv_2505_15640.partialVeselicCoeffB`,
  `Papers.arxiv_2505_15640.partialVeselicCoeffA_eq_of_le`,
  `Papers.arxiv_2505_15640.partialVeselicCoeffB_lt_succ_of_aligned`,
  `Papers.arxiv_2505_15640.partialVeselicCoeffB_one_lt_succ`,
  `Papers.arxiv_2505_15640.partialVeselicCoeffB_one_strictMono`,
  `Papers.arxiv_2505_15640.exists_fin_two_three_veselicCoeffB_lt`,
  `Papers.arxiv_2505_15640.exists_fin_two_three_veselicCoeffB_two_gt`: truncation constancy of
  `a` versus dimension dependence of `b`.

## Source correspondence

Corresponds to `OptDampPositMC2025.tex` (`arXiv:2505.15640v1`):
- Section 3.2, Eq. (34) (lines 838–843): `rankOneDampedMatrix`,
  `isHurwitzStable_rankOneDampedMatrix`.
- Section 3.2, Eq. (33) (lines 834–837): `rankOneLyapSol`, `isSymm_rankOneLyapSol`,
  `rankOneLyapSol_lyapunov`, `eq_rankOneLyapSol_of_lyapunov`.
- Section 3.2, Eqs. (35)–(38) (lines 845–861): `rankOneLyapX₂₂_diag`, `rankOneLyapX₁₁_diag`,
  `veselicCoeffA`, `veselicCoeffB`, `veselicTopCoeffA`, `veselicTopCoeffB`,
  `trace_diag_mul_rankOneLyapSol`, `trace_topDiag_mul_rankOneLyapSol`.
- Section 3.2, Eqs. (39)–(40) (lines 863–871):
  `isLeast_div_add_mul`, `eq_sqrt_div_of_div_add_mul_eq`,
  `isLeast_trace_diag_mul_rankOneLyapSol`, `isLeast_trace_topDiag_mul_rankOneLyapSol`.
- Section 3.4, Remark 1 (lines 1339–1365): `partialVeselicCoeffA_eq_of_le`,
  `partialVeselicCoeffB_lt_succ_of_aligned`, `partialVeselicCoeffB_one_lt_succ`,
  `partialVeselicCoeffB_one_strictMono`, `exists_fin_two_three_veselicCoeffB_lt`,
  `exists_fin_two_three_veselicCoeffB_two_gt`.
-/

public section

namespace Papers.arxiv_2505_15640

noncomputable section

open scoped Matrix

/-! ### 1. Rank-One Damped Oscillator Matrix and Hurwitz Stability -/

section Stability

variable {ι : Type*} [DecidableEq ι]

/-- Rank-one damped oscillator matrix `[[0, diag ω], [-diag ω, -v • (c ⊗ c)]]`. -/
@[expose] def rankOneDampedMatrix (v : ℝ) (ω c : ι → ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks 0 (Matrix.diagonal ω) (-Matrix.diagonal ω) (-(v • Matrix.vecMulVec c c))

@[simp]
theorem rankOneDampedMatrix_inl_inl (v : ℝ) (ω c : ι → ℝ) (i j : ι) :
    rankOneDampedMatrix v ω c (Sum.inl i) (Sum.inl j) = 0 := by rfl

@[simp]
theorem rankOneDampedMatrix_inl_inr (v : ℝ) (ω c : ι → ℝ) (i j : ι) :
    rankOneDampedMatrix v ω c (Sum.inl i) (Sum.inr j) = if i = j then ω i else 0 := by
  simp [rankOneDampedMatrix, Matrix.diagonal_apply]

@[simp]
theorem rankOneDampedMatrix_inr_inl (v : ℝ) (ω c : ι → ℝ) (i j : ι) :
    rankOneDampedMatrix v ω c (Sum.inr i) (Sum.inl j) = if i = j then -ω i else 0 := by
  simp [rankOneDampedMatrix, Matrix.diagonal_apply]

@[simp]
theorem rankOneDampedMatrix_inr_inr (v : ℝ) (ω c : ι → ℝ) (i j : ι) :
    rankOneDampedMatrix v ω c (Sum.inr i) (Sum.inr j) = -(v * (c i * c j)) := by rfl

variable [Fintype ι]

/-- **Hurwitz stability of the rank-one damped oscillator matrix**: if `0 < v`, `∀ i, 0 < ω i`,
`Function.Injective ω`, and `∀ i, c i ≠ 0`, then `rankOneDampedMatrix v ω c` is Hurwitz stable. -/
theorem isHurwitzStable_rankOneDampedMatrix {v : ℝ} {ω c : ι → ℝ}
    (hv : 0 < v) (hω : ∀ i, 0 < ω i) (hω_inj : Function.Injective ω) (hc : ∀ i, c i ≠ 0) :
    (rankOneDampedMatrix v ω c).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z u hu hAu
  let u₁ : ι → ℂ := fun i ↦ u (Sum.inl i)
  let u₂ : ι → ℂ := fun i ↦ u (Sum.inr i)
  let s : ℂ := ∑ i : ι, (c i : ℂ) * u₂ i
  have h1 : ∀ i, (ω i : ℂ) * u₂ i = z * u₁ i := fun i ↦ by
    have hr := congrFun hAu (Sum.inl i)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
      Complex.coe_algebraMap, rankOneDampedMatrix_inl_inl, Complex.ofReal_zero, zero_mul,
      Finset.sum_const_zero, zero_add, rankOneDampedMatrix_inl_inr, apply_ite Complex.ofReal,
      ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.smul_apply,
      smul_eq_mul] at hr
    exact hr
  have h2 : ∀ i, -(ω i : ℂ) * u₁ i - (v : ℂ) * (c i : ℂ) * s = z * u₂ i := fun i ↦ by
    have hr := congrFun hAu (Sum.inr i)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
      Complex.coe_algebraMap, rankOneDampedMatrix_inr_inl, apply_ite Complex.ofReal,
      Complex.ofReal_neg, ite_mul, rankOneDampedMatrix_inr_inr, Complex.ofReal_mul,
      Pi.smul_apply, smul_eq_mul] at hr
    have hsum :
        ∑ j : ι, -((v : ℂ) * ((c i : ℂ) * (c j : ℂ))) * u₂ j = -((v : ℂ) * (c i : ℂ) * s) := by
      dsimp only [s]; rw [Finset.mul_sum (s := Finset.univ), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum] at hr; simpa [sub_eq_add_neg] using hr
  have henergy :
      z.re * (∑ i, Complex.normSq (u₁ i) + ∑ i, Complex.normSq (u₂ i)) = -v * Complex.normSq s := by
    have hsumC :
        z * (∑ i, (Complex.normSq (u₁ i) : ℂ) + ∑ i, (Complex.normSq (u₂ i) : ℂ)) =
          ∑ i, (star (u₁ i) * ((ω i : ℂ) * u₂ i) + star (u₂ i) * (-(ω i : ℂ) * u₁ i)) -
            (v : ℂ) * (Complex.normSq s : ℂ) := by
      have hL :
          z * (∑ i, (Complex.normSq (u₁ i) : ℂ) + ∑ i, (Complex.normSq (u₂ i) : ℂ)) =
            ∑ i, star (u₁ i) * (z * u₁ i) + ∑ i, star (u₂ i) * (z * u₂ i) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by
          rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]; ring
      have hR1 : ∑ i, star (u₁ i) * (z * u₁ i) = ∑ i, star (u₁ i) * ((ω i : ℂ) * u₂ i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [h1 i]
      have hR2 : ∑ i, star (u₂ i) * (z * u₂ i) =
          ∑ i, star (u₂ i) * (-(ω i : ℂ) * u₁ i) - (v : ℂ) * (Complex.normSq s : ℂ) := by
        have hstep : ∑ i, star (u₂ i) * (z * u₂ i) =
            ∑ i, (star (u₂ i) * (-(ω i : ℂ) * u₁ i) -
              (v : ℂ) * (star ((c i : ℂ) * u₂ i) * s)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← h2 i]; simp; ring
        rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← star_sum]
        congr 2; rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
      rw [hL, hR1, hR2, Finset.sum_add_distrib]; ring
    have hre := congrArg Complex.re hsumC
    have hre_L :
        (z * (∑ i, (Complex.normSq (u₁ i) : ℂ) + ∑ i, (Complex.normSq (u₂ i) : ℂ))).re =
          z.re * (∑ i, Complex.normSq (u₁ i) + ∑ i, Complex.normSq (u₂ i)) := by
      have hcast :
          (∑ i, (Complex.normSq (u₁ i) : ℂ) + ∑ i, (Complex.normSq (u₂ i) : ℂ)) =
            ((∑ i, Complex.normSq (u₁ i) + ∑ i, Complex.normSq (u₂ i) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.re_mul_ofReal]
    have hre_R :
        (∑ i, (star (u₁ i) * ((ω i : ℂ) * u₂ i) + star (u₂ i) * (-(ω i : ℂ) * u₁ i)) -
          (v : ℂ) * (Complex.normSq s : ℂ)).re = -v * Complex.normSq s := by
      rw [Complex.sub_re, Complex.re_sum]
      have h0 : ∑ i, (star (u₁ i) * ((ω i : ℂ) * u₂ i) +
          star (u₂ i) * (-(ω i : ℂ) * u₁ i)).re = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [Complex.mul_re, Complex.mul_im]; ring
      have hnormS : ((Complex.normSq s : ℝ) : ℂ).re = Complex.normSq s := Complex.ofReal_re _
      rw [h0, zero_sub, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hnormS]; ring
    linarith [hre, hre_L, hre_R]
  have hnorm_pos : 0 < ∑ i, Complex.normSq (u₁ i) + ∑ i, Complex.normSq (u₂ i) := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hu
    rcases x with i | i
    · exact add_pos_of_pos_of_nonneg (Finset.sum_pos' (fun j _ ↦ Complex.normSq_nonneg _)
        ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hx⟩)
        (Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _)
        (Finset.sum_pos' (fun j _ ↦ Complex.normSq_nonneg _)
          ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hx⟩)
  have hns_nn : 0 ≤ Complex.normSq s := Complex.normSq_nonneg s
  have hzre_le : z.re ≤ 0 := by nlinarith
  refine lt_of_le_of_ne hzre_le fun hzre0 ↦ ?_
  rw [hzre0, zero_mul] at henergy
  have hns0 : Complex.normSq s = 0 := by nlinarith
  have hs0 : s = 0 := Complex.normSq_eq_zero.mp hns0
  have h2' : ∀ i, -(ω i : ℂ) * u₁ i = z * u₂ i := fun i ↦ by
    have hi := h2 i; rw [hs0, mul_zero, sub_zero] at hi; exact hi
  have hquad : ∀ i, ((ω i : ℂ) ^ 2 + z ^ 2) * u₂ i = 0 := fun i ↦ by
    calc ((ω i : ℂ) ^ 2 + z ^ 2) * u₂ i
        = (ω i : ℂ) * ((ω i : ℂ) * u₂ i) + z * (z * u₂ i) := by ring
      _ = (ω i : ℂ) * (z * u₁ i) + z * (-(ω i : ℂ) * u₁ i) := by rw [h1 i, h2' i]
      _ = 0 := by ring
  have hu₂0 : ∀ i, u₂ i = 0 := by
    by_contra hne; push Not at hne; obtain ⟨i₀, hi₀⟩ := hne
    have hroot : (ω i₀ : ℂ) ^ 2 + z ^ 2 = 0 := (mul_eq_zero.mp (hquad i₀)).resolve_right hi₀
    have hother : ∀ j, j ≠ i₀ → u₂ j = 0 := fun j hj ↦
      (mul_eq_zero.mp (hquad j)).resolve_left fun hrootj ↦ by
        have hsqC : (ω j : ℂ) ^ 2 = (ω i₀ : ℂ) ^ 2 := by linear_combination hrootj - hroot
        have hsqR : ω j ^ 2 = ω i₀ ^ 2 := by exact_mod_cast hsqC
        exact hj (hω_inj (by nlinarith [hω j, hω i₀, hsqR]))
    have hsum0 : s = (c i₀ : ℂ) * u₂ i₀ :=
      Finset.sum_eq_single i₀ (fun j _ hj ↦ by rw [hother j hj, mul_zero])
        fun hi ↦ absurd (Finset.mem_univ i₀) hi
    rw [hs0] at hsum0
    exact hi₀ ((mul_eq_zero.mp hsum0.symm).resolve_left (Complex.ofReal_ne_zero.mpr (hc i₀)))
  have hu₁0 : ∀ i, u₁ i = 0 := fun i ↦ by
    have hi := h2' i; rw [hu₂0 i, mul_zero] at hi
    exact (mul_eq_zero.mp hi).resolve_left (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hω i).ne'))
  apply hu; ext x; rcases x with i | i <;> [exact hu₁0 i; exact hu₂0 i]

end Stability

/-! ### 2. Explicit Closed-Form Symmetric Lyapunov Solution -/

section ExplicitSolution

variable {ι : Type*} [DecidableEq ι]

/-- `(1, 2)` block of `rankOneLyapSol`. -/
def rankOneLyapX₁₂ (ω c : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 / (2 * ω i)
    else ω i * (c i ^ 2 + c j ^ 2) / (c i * c j * (ω i ^ 2 - ω j ^ 2))

@[simp]
theorem rankOneLyapX₁₂_apply (ω c : ι → ℝ) (i j : ι) :
    rankOneLyapX₁₂ ω c i j =
      if i = j then 1 / (2 * ω i)
      else ω i * (c i ^ 2 + c j ^ 2) / (c i * c j * (ω i ^ 2 - ω j ^ 2)) := by rfl

variable [Fintype ι]

/-- Auxiliary row-weight sum `S i = ∑ l, X₁₂ i l * c l`. -/
def rankOneLyapS (ω c : ι → ℝ) (i : ι) : ℝ :=
  c i / (2 * ω i) +
    ∑ l ∈ Finset.univ.erase i, ω i * (c i ^ 2 + c l ^ 2) / (c i * (ω i ^ 2 - ω l ^ 2))

/-- `(2, 2)` block of `rankOneLyapSol`. -/
def rankOneLyapX₂₂ (v : ℝ) (ω c : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      1 / (v * c i ^ 2) -
        (1 / c i) * ∑ l ∈ Finset.univ.erase i,
          (v * (ω l * c i * rankOneLyapS ω c l - ω i * c l * rankOneLyapS ω c i) /
            (ω i ^ 2 - ω l ^ 2)) * c l
    else
      v * (ω j * c i * rankOneLyapS ω c j - ω i * c j * rankOneLyapS ω c i) /
        (ω i ^ 2 - ω j ^ 2)

/-- `(1, 1)` block of `rankOneLyapSol`. -/
def rankOneLyapX₁₁ (v : ℝ) (ω c : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (ω i * rankOneLyapX₂₂ v ω c i j + v * rankOneLyapS ω c i * c j) / ω j

/-- Explicit closed-form symmetric solution to `Aᵀ * X + X * A = -1` for
`A = rankOneDampedMatrix v ω c`. -/
def rankOneLyapSol (v : ℝ) (ω c : ι → ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (rankOneLyapX₁₁ v ω c) (rankOneLyapX₁₂ ω c)
    (rankOneLyapX₁₂ ω c)ᵀ (rankOneLyapX₂₂ v ω c)

@[simp]
theorem rankOneLyapX₂₂_apply (v : ℝ) (ω c : ι → ℝ) (i j : ι) :
    rankOneLyapX₂₂ v ω c i j =
      if i = j then
        1 / (v * c i ^ 2) -
          (1 / c i) * ∑ l ∈ Finset.univ.erase i,
            (v * (ω l * c i * rankOneLyapS ω c l - ω i * c l * rankOneLyapS ω c i) /
              (ω i ^ 2 - ω l ^ 2)) * c l
      else
        v * (ω j * c i * rankOneLyapS ω c j - ω i * c j * rankOneLyapS ω c i) /
          (ω i ^ 2 - ω j ^ 2) := by rfl

@[simp]
theorem rankOneLyapX₁₁_apply (v : ℝ) (ω c : ι → ℝ) (i j : ι) :
    rankOneLyapX₁₁ v ω c i j =
      (ω i * rankOneLyapX₂₂ v ω c i j + v * rankOneLyapS ω c i * c j) / ω j := by rfl

/-- Definitional expansion of `rankOneLyapSol`. -/
theorem rankOneLyapSol_def (v : ℝ) (ω c : ι → ℝ) :
    rankOneLyapSol v ω c =
      Matrix.fromBlocks (rankOneLyapX₁₁ v ω c) (rankOneLyapX₁₂ ω c)
        (rankOneLyapX₁₂ ω c)ᵀ (rankOneLyapX₂₂ v ω c) := by rfl

private lemma isSymm_rankOneLyapX₂₂ (v : ℝ) (ω c : ι → ℝ) :
    (rankOneLyapX₂₂ v ω c).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, rankOneLyapX₂₂_apply]
  by_cases h : j = i
  · subst h; simp
  · simp only [h, Ne.symm h, ↓reduceIte]
    rw [show ω j ^ 2 - ω i ^ 2 = -(ω i ^ 2 - ω j ^ 2) by ring, div_neg, ← neg_div]
    congr 1; ring

private lemma rankOneLyapX₁₁_of_ne {v : ℝ} {ω c : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) (hω_inj : Function.Injective (fun i ↦ ω i ^ 2)) {i j : ι} (hij : i ≠ j) :
    rankOneLyapX₁₁ v ω c i j =
      v * (ω i * c i * rankOneLyapS ω c j - ω j * c j * rankOneLyapS ω c i) /
        (ω i ^ 2 - ω j ^ 2) := by
  have hdiff : ω i ^ 2 - ω j ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (hω_inj h)
  have hωj : ω j ≠ 0 := hω j
  simp only [rankOneLyapX₁₁_apply, rankOneLyapX₂₂_apply, hij, ↓reduceIte]; field_simp; ring

private lemma isSymm_rankOneLyapX₁₁ {v : ℝ} {ω c : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) (hω_inj : Function.Injective (fun i ↦ ω i ^ 2)) :
    (rankOneLyapX₁₁ v ω c).IsSymm := by
  ext i j
  by_cases hij : j = i
  · subst hij; simp
  · rw [Matrix.transpose_apply, rankOneLyapX₁₁_of_ne hω hω_inj hij,
      rankOneLyapX₁₁_of_ne hω hω_inj (Ne.symm hij),
      show ω j ^ 2 - ω i ^ 2 = -(ω i ^ 2 - ω j ^ 2) by ring, div_neg, ← neg_div]
    congr 1; ring

/-- **Symmetry of `rankOneLyapSol`**: `rankOneLyapSol v ω c` is symmetric whenever `ω i ≠ 0` and
`i ↦ ω i ^ 2` is injective. -/
theorem isSymm_rankOneLyapSol (v : ℝ) {ω c : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) (hω_inj : Function.Injective (fun i ↦ ω i ^ 2)) :
    (rankOneLyapSol v ω c).IsSymm := by
  rw [Matrix.IsSymm, rankOneLyapSol_def, Matrix.fromBlocks_transpose, Matrix.transpose_transpose,
    (isSymm_rankOneLyapX₁₁ hω hω_inj).eq, (isSymm_rankOneLyapX₂₂ v ω c).eq]

private lemma sum_rankOneLyapX₁₂_mul_c {ω c : ι → ℝ} (hc : ∀ i, c i ≠ 0) (i : ι) :
    ∑ l : ι, rankOneLyapX₁₂ ω c i l * c l = rankOneLyapS ω c i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [rankOneLyapX₁₂_apply, ↓reduceIte, rankOneLyapS]
  rw [show 1 / (2 * ω i) * c i = c i / (2 * ω i) by ring]
  congr 1; refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hcl : c l ≠ 0 := hc l
  simp only [(Finset.ne_of_mem_erase hl).symm, ↓reduceIte]; field_simp

private lemma sum_rankOneLyapX₂₂_mul_c {v : ℝ} {ω c : ι → ℝ} (hc : ∀ i, c i ≠ 0) (i : ι) :
    ∑ l : ι, rankOneLyapX₂₂ v ω c i l * c l = 1 / (v * c i) := by
  have hrest :
      ∑ l ∈ Finset.univ.erase i,
          rankOneLyapX₂₂ v ω c i l * c l =
        ∑ l ∈ Finset.univ.erase i,
          (v * (ω l * c i * rankOneLyapS ω c l - ω i * c l * rankOneLyapS ω c i) /
            (ω i ^ 2 - ω l ^ 2)) * c l := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [rankOneLyapX₂₂_apply, (Finset.ne_of_mem_erase hl).symm, ↓reduceIte]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hrest]
  simp only [rankOneLyapX₂₂_apply, ↓reduceIte]
  have hci : c i ≠ 0 := hc i
  set S := ∑ x ∈ Finset.univ.erase i,
    (v * (ω x * c i * rankOneLyapS ω c x - ω i * c x * rankOneLyapS ω c i) /
      (ω i ^ 2 - ω x ^ 2)) * c x
  have h1 : (1 / c i) * S * c i = S := by field_simp
  have h2 : (1 / (v * c i ^ 2)) * c i = 1 / (v * c i) := by field_simp
  rw [sub_mul, h1, h2]; ring

private lemma diagonal_mul_entry (d : ι → ℝ) (M : Matrix ι ι ℝ) (i j : ι) :
    (Matrix.diagonal d * M) i j = d i * M i j := by
  simp [Matrix.mul_apply, Matrix.diagonal]

private lemma mul_diagonal_entry (M : Matrix ι ι ℝ) (d : ι → ℝ) (i j : ι) :
    (M * Matrix.diagonal d) i j = M i j * d j := by
  simp [Matrix.mul_apply, Matrix.diagonal]

/-- **Lyapunov equation for `rankOneLyapSol`**: under `v ≠ 0`, `∀ i, ω i ≠ 0`,
`Function.Injective (fun i ↦ ω i ^ 2)`, and `∀ i, c i ≠ 0`, `X = rankOneLyapSol v ω c` solves
`Aᵀ * X + X * A = -1`. -/
theorem rankOneLyapSol_lyapunov {v : ℝ} {ω c : ι → ℝ}
    (hv : v ≠ 0) (hω : ∀ i, ω i ≠ 0) (hω_inj : Function.Injective (fun i ↦ ω i ^ 2))
    (hc : ∀ i, c i ≠ 0) :
    (rankOneDampedMatrix v ω c)ᵀ * rankOneLyapSol v ω c +
      rankOneLyapSol v ω c * rankOneDampedMatrix v ω c = -1 := by
  have hAT : (rankOneDampedMatrix v ω c)ᵀ =
      Matrix.fromBlocks 0 (-Matrix.diagonal ω) (Matrix.diagonal ω)
        (-(v • Matrix.vecMulVec c c)) := by
    rw [rankOneDampedMatrix, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      Matrix.transpose_neg, Matrix.diagonal_transpose, Matrix.transpose_neg,
      Matrix.transpose_smul, Matrix.transpose_vecMulVec]
  rw [show (rankOneDampedMatrix v ω c)ᵀ * rankOneLyapSol v ω c +
        rankOneLyapSol v ω c * rankOneDampedMatrix v ω c =
      Matrix.fromBlocks
        (-Matrix.diagonal ω * (rankOneLyapX₁₂ ω c)ᵀ - rankOneLyapX₁₂ ω c * Matrix.diagonal ω)
        (-Matrix.diagonal ω * rankOneLyapX₂₂ v ω c + rankOneLyapX₁₁ v ω c * Matrix.diagonal ω -
          rankOneLyapX₁₂ ω c * (v • Matrix.vecMulVec c c))
        (Matrix.diagonal ω * rankOneLyapX₁₁ v ω c -
          (v • Matrix.vecMulVec c c) * (rankOneLyapX₁₂ ω c)ᵀ -
          rankOneLyapX₂₂ v ω c * Matrix.diagonal ω)
        (Matrix.diagonal ω * rankOneLyapX₁₂ ω c -
          (v • Matrix.vecMulVec c c) * rankOneLyapX₂₂ v ω c +
          (rankOneLyapX₁₂ ω c)ᵀ * Matrix.diagonal ω -
          rankOneLyapX₂₂ v ω c * (v • Matrix.vecMulVec c c)) from by
    rw [hAT, rankOneLyapSol_def, rankOneDampedMatrix]
    simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.fromBlocks_add]
    congr 1 <;> abel]
  rw [show (-1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) = Matrix.fromBlocks (-1) 0 0 (-1) from by
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg, neg_zero], Matrix.fromBlocks_inj]
  have h11 :
      -Matrix.diagonal ω * (rankOneLyapX₁₂ ω c)ᵀ - rankOneLyapX₁₂ ω c * Matrix.diagonal ω = -1 := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_mul, Matrix.neg_apply, diagonal_mul_entry,
      mul_diagonal_entry, Matrix.transpose_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; have hωi : ω i ≠ 0 := hω i
      simp only [rankOneLyapX₁₂_apply, ↓reduceIte]; field_simp; ring
    · have hji : j ≠ i := Ne.symm hij
      have hdiff : ω i ^ 2 - ω j ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (hω_inj h)
      have hdiff' : ω j ^ 2 - ω i ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hji (hω_inj h)
      have hci : c i ≠ 0 := hc i; have hcj : c j ≠ 0 := hc j
      simp only [hij, hji, ↓reduceIte, rankOneLyapX₁₂_apply, neg_zero]; field_simp; ring
  have h12 :
      -Matrix.diagonal ω * rankOneLyapX₂₂ v ω c + rankOneLyapX₁₁ v ω c * Matrix.diagonal ω -
        rankOneLyapX₁₂ ω c * (v • Matrix.vecMulVec c c) = 0 := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply,
      diagonal_mul_entry, mul_diagonal_entry, Matrix.zero_apply]
    have hsum : (rankOneLyapX₁₂ ω c * (v • Matrix.vecMulVec c c)) i j =
        v * rankOneLyapS ω c i * c j := by
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      calc ∑ l : ι, rankOneLyapX₁₂ ω c i l * (v * (c l * c j))
          = (v * c j) * ∑ l : ι, rankOneLyapX₁₂ ω c i l * c l := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
        _ = (v * c j) * rankOneLyapS ω c i := by rw [sum_rankOneLyapX₁₂_mul_c hc i]
        _ = v * rankOneLyapS ω c i * c j := by ring
    have hωj : ω j ≠ 0 := hω j
    rw [hsum, rankOneLyapX₁₁_apply]; field_simp; ring
  have h21 :
      Matrix.diagonal ω * rankOneLyapX₁₁ v ω c -
        (v • Matrix.vecMulVec c c) * (rankOneLyapX₁₂ ω c)ᵀ -
        rankOneLyapX₂₂ v ω c * Matrix.diagonal ω = 0 := by
    have ht : (Matrix.diagonal ω * rankOneLyapX₁₁ v ω c -
        (v • Matrix.vecMulVec c c) * (rankOneLyapX₁₂ ω c)ᵀ -
        rankOneLyapX₂₂ v ω c * Matrix.diagonal ω)ᵀ =
        -Matrix.diagonal ω * rankOneLyapX₂₂ v ω c + rankOneLyapX₁₁ v ω c * Matrix.diagonal ω -
          rankOneLyapX₁₂ ω c * (v • Matrix.vecMulVec c c) := by
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.diagonal_transpose,
        Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_vecMulVec,
        (isSymm_rankOneLyapX₁₁ hω hω_inj).eq, (isSymm_rankOneLyapX₂₂ v ω c).eq, Matrix.neg_mul]
      abel
    rw [← Matrix.transpose_transpose (Matrix.diagonal ω * _ - _ - _), ht, h12,
      Matrix.transpose_zero]
  have h22 :
      Matrix.diagonal ω * rankOneLyapX₁₂ ω c -
        (v • Matrix.vecMulVec c c) * rankOneLyapX₂₂ v ω c +
        (rankOneLyapX₁₂ ω c)ᵀ * Matrix.diagonal ω -
        rankOneLyapX₂₂ v ω c * (v • Matrix.vecMulVec c c) = -1 := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, diagonal_mul_entry,
      mul_diagonal_entry, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply]
    have hsym22 : ∀ a b : ι, rankOneLyapX₂₂ v ω c a b = rankOneLyapX₂₂ v ω c b a := fun a b ↦
      congrFun (congrFun (isSymm_rankOneLyapX₂₂ v ω c).eq b) a
    have hL : ((v • Matrix.vecMulVec c c) * rankOneLyapX₂₂ v ω c) i j = c i / c j := by
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      calc ∑ l : ι, v * (c i * c l) * rankOneLyapX₂₂ v ω c l j
          = (v * c i) * ∑ l : ι, rankOneLyapX₂₂ v ω c j l * c l := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hsym22 l j]; ring
        _ = (v * c i) * (1 / (v * c j)) := by rw [sum_rankOneLyapX₂₂_mul_c hc j]
        _ = c i / c j := by have hcj : c j ≠ 0 := hc j; field_simp
    have hR : (rankOneLyapX₂₂ v ω c * (v • Matrix.vecMulVec c c)) i j = c j / c i := by
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      calc ∑ l : ι, rankOneLyapX₂₂ v ω c i l * (v * (c l * c j))
          = (v * c j) * ∑ l : ι, rankOneLyapX₂₂ v ω c i l * c l := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
        _ = (v * c j) * (1 / (v * c i)) := by rw [sum_rankOneLyapX₂₂_mul_c hc i]
        _ = c j / c i := by have hci : c i ≠ 0 := hc i; field_simp
    rw [hL, hR]
    by_cases hij : i = j
    · subst hij; have hωi : ω i ≠ 0 := hω i; have hci : c i ≠ 0 := hc i
      simp only [rankOneLyapX₁₂_apply, ↓reduceIte]; field_simp; ring
    · have hji : j ≠ i := Ne.symm hij
      have hdiff : ω i ^ 2 - ω j ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (hω_inj h)
      have hdiff' : ω j ^ 2 - ω i ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hji (hω_inj h)
      have hci : c i ≠ 0 := hc i; have hcj : c j ≠ 0 := hc j
      simp only [hij, hji, ↓reduceIte, rankOneLyapX₁₂_apply]; field_simp; ring
  exact ⟨h11, h12, h21, h22⟩

/-- **Uniqueness of the rank-one Lyapunov solution**: under `0 < v`, `∀ i, 0 < ω i`,
`Function.Injective ω`, and `∀ i, c i ≠ 0`, any solution `X` to `Aᵀ * X + X * A = -1` coincides
with `rankOneLyapSol v ω c`. -/
theorem eq_rankOneLyapSol_of_lyapunov {v : ℝ} {ω c : ι → ℝ} {X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hv : 0 < v) (hω : ∀ i, 0 < ω i) (hω_inj : Function.Injective ω) (hc : ∀ i, c i ≠ 0)
    (hX : (rankOneDampedMatrix v ω c)ᵀ * X + X * rankOneDampedMatrix v ω c = -1) :
    X = rankOneLyapSol v ω c := by
  have hstab := isHurwitzStable_rankOneDampedMatrix hv hω hω_inj hc
  have hω_sq_inj : Function.Injective (fun i ↦ ω i ^ 2) := fun i j hij ↦
    hω_inj (by nlinarith [hω i, hω j, hij])
  have hsol := rankOneLyapSol_lyapunov hv.ne' (fun i ↦ (hω i).ne') hω_sq_inj hc
  have heq : (rankOneDampedMatrix v ω c)ᵀ * X + X * ((rankOneDampedMatrix v ω c)ᵀ)ᵀ =
      (rankOneDampedMatrix v ω c)ᵀ * rankOneLyapSol v ω c +
        rankOneLyapSol v ω c * ((rankOneDampedMatrix v ω c)ᵀ)ᵀ := by
    rw [Matrix.transpose_transpose, hX, hsol]
  exact hstab.transpose.eq_of_mul_add_mul_transpose_eq heq

end ExplicitSolution

/-! ### 3. Exact Diagonal Block Formulas and Veselić Trace Identities -/

section TraceIdentities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sum_erase_double_cancel {ω c : ι → ℝ}
    (hω_inj : Function.Injective (fun i ↦ ω i ^ 2)) (k : ι) :
    ∑ j ∈ Finset.univ.erase k, ∑ m ∈ (Finset.univ.erase k).erase j,
      (ω k ^ 2 * c j ^ 2 / ((ω k ^ 2 - ω j ^ 2) * (ω k ^ 2 - ω m ^ 2)) -
        ω j ^ 2 * (c j ^ 2 + c m ^ 2) / ((ω k ^ 2 - ω j ^ 2) * (ω j ^ 2 - ω m ^ 2))) = 0 := by
  let T : Finset ι := Finset.univ.erase k
  let f : ι → ι → ℝ := fun j m ↦
    if j = m then 0
    else ω k ^ 2 * c j ^ 2 / ((ω k ^ 2 - ω j ^ 2) * (ω k ^ 2 - ω m ^ 2)) -
      ω j ^ 2 * (c j ^ 2 + c m ^ 2) / ((ω k ^ 2 - ω j ^ 2) * (ω j ^ 2 - ω m ^ 2))
  have hrew :
      ∑ j ∈ T, ∑ m ∈ T.erase j,
          (ω k ^ 2 * c j ^ 2 / ((ω k ^ 2 - ω j ^ 2) * (ω k ^ 2 - ω m ^ 2)) -
            ω j ^ 2 * (c j ^ 2 + c m ^ 2) / ((ω k ^ 2 - ω j ^ 2) * (ω j ^ 2 - ω m ^ 2))) =
        ∑ j ∈ T, ∑ m ∈ T, f j m := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.add_sum_erase T (fun m ↦ f j m) hj,
      show f j j = 0 from ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, zero_add]
    exact Finset.sum_congr rfl fun m hm ↦
      (ite_eq_right_iff.mpr fun h ↦ ((Finset.ne_of_mem_erase hm).symm h).elim).symm
  rw [hrew]
  have hswap : ∑ j ∈ T, ∑ m ∈ T, f j m = ∑ j ∈ T, ∑ m ∈ T, f m j := Finset.sum_comm
  have hpair : ∀ j ∈ T, ∀ m ∈ T, f j m + f m j = 0 := fun j hj m hm ↦ by
    by_cases hjm : j = m
    · subst hjm; simp [f]
    · have hkj : ω k ^ 2 - ω j ^ 2 ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ Finset.ne_of_mem_erase hj (hω_inj h).symm
      have hkm : ω k ^ 2 - ω m ^ 2 ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ Finset.ne_of_mem_erase hm (hω_inj h).symm
      have hjm2 : ω j ^ 2 - ω m ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hjm (hω_inj h)
      have hmj2 : ω m ^ 2 - ω j ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hjm (hω_inj h).symm
      simp only [f, hjm, Ne.symm hjm, ↓reduceIte]; field_simp; ring
  have hsum2 : ∑ j ∈ T, ∑ m ∈ T, (f j m + f m j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun m hm ↦ hpair j hj m hm
  have hadd : ∑ j ∈ T, ∑ m ∈ T, f j m + ∑ j ∈ T, ∑ m ∈ T, f m j =
      ∑ j ∈ T, ∑ m ∈ T, (f j m + f m j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_add_distrib).symm
  linarith

/-- Exact closed-form diagonal entry `(k, k)` of the `(2, 2)` block `rankOneLyapX₂₂ v ω c`. -/
theorem rankOneLyapX₂₂_diag (v : ℝ) {ω c : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) (hω_inj : Function.Injective (fun i ↦ ω i ^ 2)) (hc : ∀ i, c i ≠ 0)
    (k : ι) :
    rankOneLyapX₂₂ v ω c k k =
      1 / (v * c k ^ 2) +
        v * (∑ j ∈ Finset.univ.erase k,
            (ω k ^ 2 * c j ^ 2 + ω j ^ 2 * c j ^ 2 + ω j ^ 2 * c k ^ 2) /
              (ω k ^ 2 - ω j ^ 2) ^ 2 +
          (ω k ^ 2 / c k ^ 2) *
            (∑ j ∈ Finset.univ.erase k, c j ^ 2 / (ω k ^ 2 - ω j ^ 2)) ^ 2) := by
  let T : Finset ι := Finset.univ.erase k
  let D : ℝ := ∑ j ∈ T, c j ^ 2 / (ω k ^ 2 - ω j ^ 2)
  have hck : c k ≠ 0 := hc k; have hωk : ω k ≠ 0 := hω k
  have hsplit :
      -(1 / c k) * ∑ j ∈ T,
          (v * (ω j * c k * rankOneLyapS ω c j - ω k * c j * rankOneLyapS ω c k) /
            (ω k ^ 2 - ω j ^ 2)) * c j =
        v * (∑ j ∈ T, ω k * c j ^ 2 * rankOneLyapS ω c k / (c k * (ω k ^ 2 - ω j ^ 2)) -
          ∑ j ∈ T, ω j * c j * rankOneLyapS ω c j / (ω k ^ 2 - ω j ^ 2)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [div_eq_mul_inv, mul_inv]; ring_nf
    rw [show -(c k * (c k)⁻¹ * v * ω j * rankOneLyapS ω c j * c j * (-ω j ^ 2 + ω k ^ 2)⁻¹) =
        -(v * ω j * rankOneLyapS ω c j * c j * (-ω j ^ 2 + ω k ^ 2)⁻¹) * (c k * (c k)⁻¹) by ring,
      mul_inv_cancel₀ hck]
    ring
  have hfirst :
      ∑ j ∈ T, ω k * c j ^ 2 * rankOneLyapS ω c k / (c k * (ω k ^ 2 - ω j ^ 2)) =
        (1 / 2) * D + (ω k ^ 2 / c k ^ 2) * D ^ 2 +
          ∑ j ∈ T, ∑ m ∈ T, ω k ^ 2 * c j ^ 2 / ((ω k ^ 2 - ω j ^ 2) * (ω k ^ 2 - ω m ^ 2)) := by
    have hfactor :
        ∑ j ∈ T, ω k * c j ^ 2 * rankOneLyapS ω c k / (c k * (ω k ^ 2 - ω j ^ 2)) =
          (ω k / c k * rankOneLyapS ω c k) * D := by
      dsimp only [D]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [div_eq_mul_inv, mul_inv]; ring
    have hterm :
        ∑ m ∈ T, ω k * (c k ^ 2 + c m ^ 2) / (c k * (ω k ^ 2 - ω m ^ 2)) =
          (ω k / c k) * D + (ω k * c k) * ∑ m ∈ T, 1 / (ω k ^ 2 - ω m ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [div_eq_mul_inv, mul_inv]; ring_nf
      rw [show ω k * c k ^ 2 * (c k)⁻¹ * (ω k ^ 2 - ω m ^ 2)⁻¹ =
          ω k * c k * (ω k ^ 2 - ω m ^ 2)⁻¹ * (c k * (c k)⁻¹) by ring,
        mul_inv_cancel₀ hck]
      ring
    have hS :
        ω k / c k * rankOneLyapS ω c k =
          1 / 2 + (ω k ^ 2 / c k ^ 2) * D + ∑ m ∈ T, ω k ^ 2 / (ω k ^ 2 - ω m ^ 2) := by
      have hmul_sum : ω k / c k * (ω k * c k * ∑ m ∈ T, 1 / (ω k ^ 2 - ω m ^ 2)) =
          ∑ m ∈ T, ω k ^ 2 / (ω k ^ 2 - ω m ^ 2) := by
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [div_eq_mul_inv]; ring_nf
        rw [show ω k ^ 2 * c k * (c k)⁻¹ * (ω k ^ 2 - ω m ^ 2)⁻¹ =
            ω k ^ 2 * (ω k ^ 2 - ω m ^ 2)⁻¹ * (c k * (c k)⁻¹) by ring,
          mul_inv_cancel₀ hck]
        ring
      rw [rankOneLyapS, hterm, mul_add, mul_add,
        show ω k / c k * (c k / (2 * ω k)) = 1 / 2 by field_simp,
        show ω k / c k * (ω k / c k * D) = ω k ^ 2 / c k ^ 2 * D by ring,
        hmul_sum]
      ring
    rw [hfactor, hS, add_mul, add_mul]
    have hprod : (∑ m ∈ T, ω k ^ 2 / (ω k ^ 2 - ω m ^ 2)) * D =
        ∑ j ∈ T, ∑ m ∈ T, ω k ^ 2 * c j ^ 2 / ((ω k ^ 2 - ω j ^ 2) * (ω k ^ 2 - ω m ^ 2)) := by
      dsimp only [D]; rw [Finset.mul_sum]
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [div_mul_div_comm]; congr 1; ring
    rw [hprod]; ring
  have hfirst_split :
      ∑ j ∈ T, ∑ m ∈ T, ω k ^ 2 * c j ^ 2 / ((ω k ^ 2 - ω j ^ 2) * (ω k ^ 2 - ω m ^ 2)) =
        ∑ j ∈ T, ω k ^ 2 * c j ^ 2 / (ω k ^ 2 - ω j ^ 2) ^ 2 +
          ∑ j ∈ T, ∑ m ∈ T.erase j,
            ω k ^ 2 * c j ^ 2 / ((ω k ^ 2 - ω j ^ 2) * (ω k ^ 2 - ω m ^ 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.add_sum_erase T _ hj]; congr 1; ring
  have hsecond :
      ∑ j ∈ T, ω j * c j * rankOneLyapS ω c j / (ω k ^ 2 - ω j ^ 2) =
        (1 / 2) * D - ∑ j ∈ T, (ω j ^ 2 * c j ^ 2 + ω j ^ 2 * c k ^ 2) / (ω k ^ 2 - ω j ^ 2) ^ 2 +
          ∑ j ∈ T, ∑ m ∈ T.erase j,
            ω j ^ 2 * (c j ^ 2 + c m ^ 2) / ((ω k ^ 2 - ω j ^ 2) * (ω j ^ 2 - ω m ^ 2)) := by
    have hterm : ∀ j ∈ T,
        ω j * c j * rankOneLyapS ω c j / (ω k ^ 2 - ω j ^ 2) =
          (1 / 2) * (c j ^ 2 / (ω k ^ 2 - ω j ^ 2)) -
            (ω j ^ 2 * c j ^ 2 + ω j ^ 2 * c k ^ 2) / (ω k ^ 2 - ω j ^ 2) ^ 2 +
            ∑ m ∈ T.erase j,
              ω j ^ 2 * (c j ^ 2 + c m ^ 2) / ((ω k ^ 2 - ω j ^ 2) * (ω j ^ 2 - ω m ^ 2)) := by
      intro j hj
      have hjk : j ≠ k := Finset.ne_of_mem_erase hj
      have hcj : c j ≠ 0 := hc j; have hωj : ω j ≠ 0 := hω j
      have hsplit_j :
          ∑ m ∈ Finset.univ.erase j, ω j * (c j ^ 2 + c m ^ 2) / (c j * (ω j ^ 2 - ω m ^ 2)) =
            ω j * (c j ^ 2 + c k ^ 2) / (c j * (ω j ^ 2 - ω k ^ 2)) +
              ∑ m ∈ T.erase j, ω j * (c j ^ 2 + c m ^ 2) / (c j * (ω j ^ 2 - ω m ^ 2)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
        congr 1; rw [show (Finset.univ.erase j).erase k = T.erase j by
          ext m; simp [T, Finset.mem_erase, and_comm]]
      have hdiff : ω k ^ 2 - ω j ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hjk (hω_inj h).symm
      have hdiff' : ω j ^ 2 - ω k ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hjk (hω_inj h)
      rw [rankOneLyapS, hsplit_j, mul_add, mul_add, add_div, add_div, Finset.mul_sum,
        Finset.sum_div]
      have h1 : ω j * c j * (c j / (2 * ω j)) / (ω k ^ 2 - ω j ^ 2) =
          (1 / 2) * (c j ^ 2 / (ω k ^ 2 - ω j ^ 2)) := by field_simp
      have h2 : ω j * c j * (ω j * (c j ^ 2 + c k ^ 2) / (c j * (ω j ^ 2 - ω k ^ 2))) /
          (ω k ^ 2 - ω j ^ 2) =
          -((ω j ^ 2 * c j ^ 2 + ω j ^ 2 * c k ^ 2) / (ω k ^ 2 - ω j ^ 2) ^ 2) := by
        field_simp; ring
      have h3 : ∑ m ∈ T.erase j,
            ω j * c j * (ω j * (c j ^ 2 + c m ^ 2) / (c j * (ω j ^ 2 - ω m ^ 2))) /
              (ω k ^ 2 - ω j ^ 2) =
          ∑ m ∈ T.erase j,
            ω j ^ 2 * (c j ^ 2 + c m ^ 2) / ((ω k ^ 2 - ω j ^ 2) * (ω j ^ 2 - ω m ^ 2)) :=
        Finset.sum_congr rfl fun m _ ↦ by field_simp
      rw [h1, h2, h3]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  have hdouble :
      ∑ j ∈ T, ∑ m ∈ T.erase j,
          ω k ^ 2 * c j ^ 2 / ((ω k ^ 2 - ω j ^ 2) * (ω k ^ 2 - ω m ^ 2)) -
        ∑ j ∈ T, ∑ m ∈ T.erase j,
          ω j ^ 2 * (c j ^ 2 + c m ^ 2) / ((ω k ^ 2 - ω j ^ 2) * (ω j ^ 2 - ω m ^ 2)) = 0 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    exact sum_erase_double_cancel hω_inj k
  have hcomb :
      ∑ j ∈ T, ω k ^ 2 * c j ^ 2 / (ω k ^ 2 - ω j ^ 2) ^ 2 +
        ∑ j ∈ T, (ω j ^ 2 * c j ^ 2 + ω j ^ 2 * c k ^ 2) / (ω k ^ 2 - ω j ^ 2) ^ 2 =
        ∑ j ∈ T, (ω k ^ 2 * c j ^ 2 + ω j ^ 2 * c j ^ 2 + ω j ^ 2 * c k ^ 2) /
          (ω k ^ 2 - ω j ^ 2) ^ 2 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hneg :
      1 / (v * c k ^ 2) -
        1 / c k *
          ∑ l ∈ T,
            v * (ω l * c k * rankOneLyapS ω c l - ω k * c l * rankOneLyapS ω c k) /
              (ω k ^ 2 - ω l ^ 2) * c l =
      1 / (v * c k ^ 2) +
        -(1 / c k) *
          ∑ l ∈ T,
            (v * (ω l * c k * rankOneLyapS ω c l - ω k * c l * rankOneLyapS ω c k) /
              (ω k ^ 2 - ω l ^ 2)) * c l := by
    ring
  simp only [rankOneLyapX₂₂_apply, ↓reduceIte]
  rw [hneg, hsplit, hfirst, hfirst_split, hsecond]
  congr 2; linear_combination hdouble + hcomb

/-- Exact closed-form diagonal entry `(k, k)` of the `(1, 1)` block `rankOneLyapX₁₁ v ω c`. -/
theorem rankOneLyapX₁₁_diag (v : ℝ) {ω c : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) (hω_inj : Function.Injective (fun i ↦ ω i ^ 2)) (hc : ∀ i, c i ≠ 0)
    (k : ι) :
    rankOneLyapX₁₁ v ω c k k =
      1 / (v * c k ^ 2) +
        v * (c k ^ 2 / (2 * ω k ^ 2) +
          ∑ j ∈ Finset.univ.erase k, (2 * ω k ^ 2 * c j ^ 2 + ω k ^ 2 * c k ^ 2) /
            (ω k ^ 2 - ω j ^ 2) ^ 2 +
          (ω k ^ 2 / c k ^ 2) *
            (∑ j ∈ Finset.univ.erase k, c j ^ 2 / (ω k ^ 2 - ω j ^ 2)) ^ 2) := by
  have hωk : ω k ≠ 0 := hω k; have hck : c k ≠ 0 := hc k
  have hS_term :
      (v * rankOneLyapS ω c k * c k) / ω k =
        v * (c k ^ 2 / (2 * ω k ^ 2) +
          ∑ j ∈ Finset.univ.erase k, (c k ^ 2 + c j ^ 2) / (ω k ^ 2 - ω j ^ 2)) := by
    have hsum :
        (∑ j ∈ Finset.univ.erase k,
            v * (ω k * (c k ^ 2 + c j ^ 2) / (c k * (ω k ^ 2 - ω j ^ 2)))) * c k / ω k =
          v * ∑ j ∈ Finset.univ.erase k, (c k ^ 2 + c j ^ 2) / (ω k ^ 2 - ω j ^ 2) := by
      rw [Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp
    rw [rankOneLyapS, mul_add, add_mul, add_div, Finset.mul_sum, hsum]; field_simp
  have hcomb :
      ∑ j ∈ Finset.univ.erase k,
          (ω k ^ 2 * c j ^ 2 + ω j ^ 2 * c j ^ 2 + ω j ^ 2 * c k ^ 2) / (ω k ^ 2 - ω j ^ 2) ^ 2 +
        ∑ j ∈ Finset.univ.erase k, (c k ^ 2 + c j ^ 2) / (ω k ^ 2 - ω j ^ 2) =
        ∑ j ∈ Finset.univ.erase k, (2 * ω k ^ 2 * c j ^ 2 + ω k ^ 2 * c k ^ 2) /
          (ω k ^ 2 - ω j ^ 2) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hdiff : ω k ^ 2 - ω j ^ 2 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ (Finset.ne_of_mem_erase hj).symm (hω_inj h)
    field_simp; ring
  have hhead :
      (ω k * rankOneLyapX₂₂ v ω c k k + v * rankOneLyapS ω c k * c k) / ω k =
        rankOneLyapX₂₂ v ω c k k + (v * rankOneLyapS ω c k * c k) / ω k := by field_simp
  rw [rankOneLyapX₁₁_apply, hhead, rankOneLyapX₂₂_diag v hω hω_inj hc k, hS_term]
  linear_combination v * hcomb

/-- First Veselić trace coefficient `a = ∑ k, 2 * z k / c k ^ 2` for `diag z ⊕ diag z`. -/
def veselicCoeffA (c z : ι → ℝ) : ℝ :=
  ∑ k : ι, 2 * z k / c k ^ 2

omit [DecidableEq ι] in
theorem veselicCoeffA_def (c z : ι → ℝ) :
    veselicCoeffA c z = ∑ k : ι, 2 * z k / c k ^ 2 := by rfl

/-- Second Veselić trace coefficient `b` for `diag z ⊕ diag z`. -/
def veselicCoeffB (ω c z : ι → ℝ) : ℝ :=
  ∑ k : ι,
    (z k * c k ^ 2 / (2 * ω k ^ 2) +
      z k *
        (∑ j ∈ Finset.univ.erase k,
            (3 * ω k ^ 2 * c j ^ 2 + ω k ^ 2 * c k ^ 2 + ω j ^ 2 * c j ^ 2 + ω j ^ 2 * c k ^ 2) /
              (ω k ^ 2 - ω j ^ 2) ^ 2 +
          2 * (ω k ^ 2 / c k ^ 2) *
            (∑ j ∈ Finset.univ.erase k, c j ^ 2 / (ω k ^ 2 - ω j ^ 2)) ^ 2))

theorem veselicCoeffB_def (ω c z : ι → ℝ) :
    veselicCoeffB ω c z =
      ∑ k : ι,
        (z k * c k ^ 2 / (2 * ω k ^ 2) +
          z k *
            (∑ j ∈ Finset.univ.erase k,
                (3 * ω k ^ 2 * c j ^ 2 + ω k ^ 2 * c k ^ 2 + ω j ^ 2 * c j ^ 2 +
                  ω j ^ 2 * c k ^ 2) / (ω k ^ 2 - ω j ^ 2) ^ 2 +
              2 * (ω k ^ 2 / c k ^ 2) *
                (∑ j ∈ Finset.univ.erase k, c j ^ 2 / (ω k ^ 2 - ω j ^ 2)) ^ 2)) := by rfl

/-- Upper-block Veselić trace coefficient `a_top = ∑ k, z k / c k ^ 2` for `diag z ⊕ 0`. -/
def veselicTopCoeffA (c z : ι → ℝ) : ℝ :=
  ∑ k : ι, z k / c k ^ 2

omit [DecidableEq ι] in
theorem veselicTopCoeffA_def (c z : ι → ℝ) :
    veselicTopCoeffA c z = ∑ k : ι, z k / c k ^ 2 := by rfl

/-- Upper-block Veselić trace coefficient `b_top` for `diag z ⊕ 0`. -/
def veselicTopCoeffB (ω c z : ι → ℝ) : ℝ :=
  ∑ k : ι,
    (z k * c k ^ 2 / (2 * ω k ^ 2) +
      z k *
        (∑ j ∈ Finset.univ.erase k,
            (2 * ω k ^ 2 * c j ^ 2 + ω k ^ 2 * c k ^ 2) / (ω k ^ 2 - ω j ^ 2) ^ 2 +
          (ω k ^ 2 / c k ^ 2) *
            (∑ j ∈ Finset.univ.erase k, c j ^ 2 / (ω k ^ 2 - ω j ^ 2)) ^ 2))

theorem veselicTopCoeffB_def (ω c z : ι → ℝ) :
    veselicTopCoeffB ω c z =
      ∑ k : ι,
        (z k * c k ^ 2 / (2 * ω k ^ 2) +
          z k *
            (∑ j ∈ Finset.univ.erase k,
                (2 * ω k ^ 2 * c j ^ 2 + ω k ^ 2 * c k ^ 2) / (ω k ^ 2 - ω j ^ 2) ^ 2 +
              (ω k ^ 2 / c k ^ 2) *
                (∑ j ∈ Finset.univ.erase k, c j ^ 2 / (ω k ^ 2 - ω j ^ 2)) ^ 2)) := by rfl

private lemma trace_diag_mul_fromBlocks (z : ι → ℝ) (X₁₁ X₁₂ X₂₁ X₂₂ : Matrix ι ι ℝ) :
    (Matrix.fromBlocks (Matrix.diagonal z) 0 0 (Matrix.diagonal z) *
        Matrix.fromBlocks X₁₁ X₁₂ X₂₁ X₂₂).trace =
      ∑ k : ι, z k * (X₁₁ k k + X₂₂ k k) := by
  simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, add_zero, zero_add, Matrix.trace,
    Matrix.diag_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
    Matrix.diagonal_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma trace_topDiag_mul_fromBlocks (z : ι → ℝ) (X₁₁ X₁₂ X₂₁ X₂₂ : Matrix ι ι ℝ) :
    (Matrix.fromBlocks (Matrix.diagonal z) 0 0 0 *
        Matrix.fromBlocks X₁₁ X₁₂ X₂₁ X₂₂).trace =
      ∑ k : ι, z k * X₁₁ k k := by
  simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, add_zero, Matrix.trace,
    Matrix.diag_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Finset.sum_const_zero, Matrix.diagonal_mul]

/-- **Veselić trace formula for symmetric block weights**:
`tr((diag z ⊕ diag z) * rankOneLyapSol v ω c) = veselicCoeffA c z / v + veselicCoeffB ω c z * v`. -/
theorem trace_diag_mul_rankOneLyapSol {v : ℝ} {ω c z : ι → ℝ}
    (hv : v ≠ 0) (hω : ∀ i, ω i ≠ 0) (hω_inj : Function.Injective (fun i ↦ ω i ^ 2))
    (hc : ∀ i, c i ≠ 0) :
    (Matrix.fromBlocks (Matrix.diagonal z) 0 0 (Matrix.diagonal z) *
        rankOneLyapSol v ω c).trace =
      veselicCoeffA c z / v + veselicCoeffB ω c z * v := by
  rw [rankOneLyapSol_def, trace_diag_mul_fromBlocks, veselicCoeffA, veselicCoeffB, Finset.sum_div,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [rankOneLyapX₁₁_diag v hω hω_inj hc k, rankOneLyapX₂₂_diag v hω hω_inj hc k]
  have hsum :
      ∑ j ∈ Finset.univ.erase k,
          (2 * ω k ^ 2 * c j ^ 2 + ω k ^ 2 * c k ^ 2) / (ω k ^ 2 - ω j ^ 2) ^ 2 +
        ∑ j ∈ Finset.univ.erase k,
          (ω k ^ 2 * c j ^ 2 + ω j ^ 2 * c j ^ 2 + ω j ^ 2 * c k ^ 2) /
            (ω k ^ 2 - ω j ^ 2) ^ 2 =
        ∑ j ∈ Finset.univ.erase k,
          (3 * ω k ^ 2 * c j ^ 2 + ω k ^ 2 * c k ^ 2 + ω j ^ 2 * c j ^ 2 + ω j ^ 2 * c k ^ 2) /
            (ω k ^ 2 - ω j ^ 2) ^ 2 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hck : c k ≠ 0 := hc k
  have h1 : 1 / (v * c k ^ 2) + 1 / (v * c k ^ 2) = 2 / c k ^ 2 / v := by field_simp; ring
  linear_combination z k * h1 + v * z k * hsum

/-- **Upper-block Veselić trace formula for displacement weights**:
`tr((diag z ⊕ 0) * rankOneLyapSol v ω c) = veselicTopCoeffA c z / v + veselicTopCoeffB ω c z * v`.
-/
theorem trace_topDiag_mul_rankOneLyapSol {v : ℝ} {ω c z : ι → ℝ}
    (hv : v ≠ 0) (hω : ∀ i, ω i ≠ 0) (hω_inj : Function.Injective (fun i ↦ ω i ^ 2))
    (hc : ∀ i, c i ≠ 0) :
    (Matrix.fromBlocks (Matrix.diagonal z) 0 0 0 * rankOneLyapSol v ω c).trace =
      veselicTopCoeffA c z / v + veselicTopCoeffB ω c z * v := by
  rw [rankOneLyapSol_def, trace_topDiag_mul_fromBlocks, veselicTopCoeffA, veselicTopCoeffB,
    Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [rankOneLyapX₁₁_diag v hω hω_inj hc k]
  have hck : c k ≠ 0 := hc k
  field_simp; ring

/-- **Veselić trace formula for any Lyapunov solution** `X` solving `Aᵀ * X + X * A = -1`. -/
theorem trace_diag_mul_eq_of_lyapunov {v : ℝ} {ω c z : ι → ℝ} {X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hv : 0 < v) (hω : ∀ i, 0 < ω i) (hω_inj : Function.Injective ω) (hc : ∀ i, c i ≠ 0)
    (hX : (rankOneDampedMatrix v ω c)ᵀ * X + X * rankOneDampedMatrix v ω c = -1) :
    (Matrix.fromBlocks (Matrix.diagonal z) 0 0 (Matrix.diagonal z) * X).trace =
      veselicCoeffA c z / v + veselicCoeffB ω c z * v := by
  rw [eq_rankOneLyapSol_of_lyapunov hv hω hω_inj hc hX]
  exact trace_diag_mul_rankOneLyapSol hv.ne' (fun i ↦ (hω i).ne')
    (fun i j hij ↦ hω_inj (by nlinarith [hω i, hω j, hij])) hc

/-- **Upper-block Veselić trace formula for any Lyapunov solution** `X` solving
`Aᵀ * X + X * A = -1`. -/
theorem trace_topDiag_mul_eq_of_lyapunov {v : ℝ} {ω c z : ι → ℝ} {X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hv : 0 < v) (hω : ∀ i, 0 < ω i) (hω_inj : Function.Injective ω) (hc : ∀ i, c i ≠ 0)
    (hX : (rankOneDampedMatrix v ω c)ᵀ * X + X * rankOneDampedMatrix v ω c = -1) :
    (Matrix.fromBlocks (Matrix.diagonal z) 0 0 0 * X).trace =
      veselicTopCoeffA c z / v + veselicTopCoeffB ω c z * v := by
  rw [eq_rankOneLyapSol_of_lyapunov hv hω hω_inj hc hX]
  exact trace_topDiag_mul_rankOneLyapSol hv.ne' (fun i ↦ (hω i).ne')
    (fun i j hij ↦ hω_inj (by nlinarith [hω i, hω j, hij])) hc

end TraceIdentities

/-! ### 4. Optimal Viscosity, Minimal Trace, and Spectral-Truncation Remark -/

section OptimalViscosity

/-- For `a > 0`, `b > 0`, and `v > 0`, `a / v + b * v = 2 * √(a * b)` forces `v = √(a / b)`. -/
theorem eq_sqrt_div_of_div_add_mul_eq {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (h : a / v + b * v = 2 * Real.sqrt (a * b)) : v = Real.sqrt (a / b) := by
  have hsq : (Real.sqrt a - Real.sqrt b * v) ^ 2 / v = a / v + b * v - 2 * Real.sqrt (a * b) := by
    have ha_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hb_sq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
    rw [Real.sqrt_mul ha.le b]; field_simp; linear_combination ha_sq + v ^ 2 * hb_sq
  have hzero : (Real.sqrt a - Real.sqrt b * v) ^ 2 / v = 0 := by linarith
  have hsq0 : Real.sqrt a - Real.sqrt b * v = 0 :=
    sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hzero).resolve_right hv.ne')
  rw [Real.sqrt_div ha.le b]
  exact eq_div_of_mul_eq (Real.sqrt_pos.mpr hb).ne' (by linarith)

/-- Characterization of the unique positive minimizer `v = √(a / b)` of `v ↦ a / v + b * v`. -/
theorem div_add_mul_eq_two_mul_sqrt_iff {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) :
    a / v + b * v = 2 * Real.sqrt (a * b) ↔ v = Real.sqrt (a / b) := by
  refine ⟨eq_sqrt_div_of_div_add_mul_eq ha hb hv, fun hv_eq ↦ ?_⟩
  rw [hv_eq, Real.sqrt_div ha.le b, Real.sqrt_mul ha.le b]
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have ha_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hb_sq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  calc a / (Real.sqrt a / Real.sqrt b) + b * (Real.sqrt a / Real.sqrt b)
      = (a * Real.sqrt b) / Real.sqrt a + (b * Real.sqrt a) / Real.sqrt b := by
          rw [div_div_eq_mul_div, mul_div_assoc']
    _ = ((Real.sqrt a ^ 2) * Real.sqrt b) / Real.sqrt a +
          ((Real.sqrt b ^ 2) * Real.sqrt a) / Real.sqrt b := by rw [ha_sq, hb_sq]
    _ = Real.sqrt a * Real.sqrt b + Real.sqrt b * Real.sqrt a := by
          congr 1 <;> field_simp
    _ = 2 * (Real.sqrt a * Real.sqrt b) := by ring

/-- **Optimal viscosity and minimal trace**: for `a > 0` and `b > 0`, `v ↦ a / v + b * v` on
`Set.Ioi 0` attains its minimum `2 * √(a * b)` at `v = √(a / b)`. -/
theorem isLeast_div_add_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsLeast ((fun v ↦ a / v + b * v) '' Set.Ioi 0) (2 * Real.sqrt (a * b)) := by
  refine ⟨⟨Real.sqrt (a / b), Real.sqrt_pos.mpr (div_pos ha hb),
    (div_add_mul_eq_two_mul_sqrt_iff ha hb (Real.sqrt_pos.mpr (div_pos ha hb))).mpr rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hv_pos : 0 < v := hv
  have hsq : (Real.sqrt a - Real.sqrt b * v) ^ 2 / v = a / v + b * v - 2 * Real.sqrt (a * b) := by
    have ha_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hb_sq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
    rw [Real.sqrt_mul ha.le b]; field_simp; linear_combination ha_sq + v ^ 2 * hb_sq
  have hnn : 0 ≤ (Real.sqrt a - Real.sqrt b * v) ^ 2 / v := div_nonneg (sq_nonneg _) hv_pos.le
  linarith

section VeselicPositivityA

variable {ι : Type*} [Fintype ι]

/-- Positivity of `veselicCoeffA c z` for nonzero `c`, nonnegative `z`, and some `z k > 0`. -/
theorem veselicCoeffA_pos {c z : ι → ℝ} (hc : ∀ i, c i ≠ 0) (hz : ∀ k, 0 ≤ z k)
    (hz_pos : ∃ k, 0 < z k) : 0 < veselicCoeffA c z := by
  obtain ⟨k₀, hk₀⟩ := hz_pos
  exact Finset.sum_pos' (fun k _ ↦ div_nonneg (mul_nonneg zero_le_two (hz k)) (sq_nonneg _))
    ⟨k₀, Finset.mem_univ k₀, div_pos (mul_pos zero_lt_two hk₀) (sq_pos_of_ne_zero (hc k₀))⟩

/-- Positivity of `veselicTopCoeffA c z` for nonzero `c`, nonnegative `z`, and some `z k > 0`. -/
theorem veselicTopCoeffA_pos {c z : ι → ℝ} (hc : ∀ i, c i ≠ 0) (hz : ∀ k, 0 ≤ z k)
    (hz_pos : ∃ k, 0 < z k) : 0 < veselicTopCoeffA c z := by
  obtain ⟨k₀, hk₀⟩ := hz_pos
  exact Finset.sum_pos' (fun k _ ↦ div_nonneg (hz k) (sq_nonneg _))
    ⟨k₀, Finset.mem_univ k₀, div_pos hk₀ (sq_pos_of_ne_zero (hc k₀))⟩

end VeselicPositivityA

section VeselicPositivityB

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positivity of `veselicCoeffB ω c z` for nonzero `ω`, `c`, nonnegative `z`, and some
`z k > 0`. -/
theorem veselicCoeffB_pos {ω c z : ι → ℝ} (hω : ∀ i, ω i ≠ 0) (hc : ∀ i, c i ≠ 0)
    (hz : ∀ k, 0 ≤ z k) (hz_pos : ∃ k, 0 < z k) : 0 < veselicCoeffB ω c z := by
  obtain ⟨k₀, hk₀⟩ := hz_pos
  refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · have h1 : 0 ≤ z k * c k ^ 2 / (2 * ω k ^ 2) :=
      div_nonneg (mul_nonneg (hz k) (sq_nonneg _)) (mul_nonneg zero_le_two (sq_nonneg _))
    have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase k,
        (3 * ω k ^ 2 * c j ^ 2 + ω k ^ 2 * c k ^ 2 + ω j ^ 2 * c j ^ 2 + ω j ^ 2 * c k ^ 2) /
          (ω k ^ 2 - ω j ^ 2) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ div_nonneg (by positivity) (sq_nonneg _)
    have h3 : 0 ≤ 2 * (ω k ^ 2 / c k ^ 2) *
        (∑ j ∈ Finset.univ.erase k, c j ^ 2 / (ω k ^ 2 - ω j ^ 2)) ^ 2 := by positivity
    exact add_nonneg h1 (mul_nonneg (hz k) (add_nonneg h2 h3))
  · have h1 : 0 < z k₀ * c k₀ ^ 2 / (2 * ω k₀ ^ 2) :=
      div_pos (mul_pos hk₀ (sq_pos_of_ne_zero (hc k₀)))
        (mul_pos zero_lt_two (sq_pos_of_ne_zero (hω k₀)))
    have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase k₀,
        (3 * ω k₀ ^ 2 * c j ^ 2 + ω k₀ ^ 2 * c k₀ ^ 2 + ω j ^ 2 * c j ^ 2 +
          ω j ^ 2 * c k₀ ^ 2) / (ω k₀ ^ 2 - ω j ^ 2) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ div_nonneg (by positivity) (sq_nonneg _)
    have h3 : 0 ≤ 2 * (ω k₀ ^ 2 / c k₀ ^ 2) *
        (∑ j ∈ Finset.univ.erase k₀, c j ^ 2 / (ω k₀ ^ 2 - ω j ^ 2)) ^ 2 := by positivity
    exact add_pos_of_pos_of_nonneg h1 (mul_nonneg hk₀.le (add_nonneg h2 h3))

/-- Positivity of `veselicTopCoeffB ω c z` for nonzero `ω`, `c`, nonnegative `z`, and some
`z k > 0`. -/
theorem veselicTopCoeffB_pos {ω c z : ι → ℝ} (hω : ∀ i, ω i ≠ 0) (hc : ∀ i, c i ≠ 0)
    (hz : ∀ k, 0 ≤ z k) (hz_pos : ∃ k, 0 < z k) : 0 < veselicTopCoeffB ω c z := by
  obtain ⟨k₀, hk₀⟩ := hz_pos
  refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · have h1 : 0 ≤ z k * c k ^ 2 / (2 * ω k ^ 2) :=
      div_nonneg (mul_nonneg (hz k) (sq_nonneg _)) (mul_nonneg zero_le_two (sq_nonneg _))
    have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase k,
        (2 * ω k ^ 2 * c j ^ 2 + ω k ^ 2 * c k ^ 2) / (ω k ^ 2 - ω j ^ 2) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ div_nonneg (by positivity) (sq_nonneg _)
    have h3 : 0 ≤ (ω k ^ 2 / c k ^ 2) *
        (∑ j ∈ Finset.univ.erase k, c j ^ 2 / (ω k ^ 2 - ω j ^ 2)) ^ 2 := by positivity
    exact add_nonneg h1 (mul_nonneg (hz k) (add_nonneg h2 h3))
  · have h1 : 0 < z k₀ * c k₀ ^ 2 / (2 * ω k₀ ^ 2) :=
      div_pos (mul_pos hk₀ (sq_pos_of_ne_zero (hc k₀)))
        (mul_pos zero_lt_two (sq_pos_of_ne_zero (hω k₀)))
    have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase k₀,
        (2 * ω k₀ ^ 2 * c j ^ 2 + ω k₀ ^ 2 * c k₀ ^ 2) / (ω k₀ ^ 2 - ω j ^ 2) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ div_nonneg (by positivity) (sq_nonneg _)
    have h3 : 0 ≤ (ω k₀ ^ 2 / c k₀ ^ 2) *
        (∑ j ∈ Finset.univ.erase k₀, c j ^ 2 / (ω k₀ ^ 2 - ω j ^ 2)) ^ 2 := by positivity
    exact add_pos_of_pos_of_nonneg h1 (mul_nonneg hk₀.le (add_nonneg h2 h3))

/-- Minimal total-energy trace `2 * √(a * b)` over `v ∈ Set.Ioi 0`, attained at
`v = √(a / b)`. -/
theorem isLeast_trace_diag_mul_rankOneLyapSol {ω c z : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) (hω_inj : Function.Injective (fun i ↦ ω i ^ 2)) (hc : ∀ i, c i ≠ 0)
    (hz : ∀ k, 0 ≤ z k) (hz_pos : ∃ k, 0 < z k) :
    IsLeast
      ((fun v ↦ (Matrix.fromBlocks (Matrix.diagonal z) 0 0 (Matrix.diagonal z) *
        rankOneLyapSol v ω c).trace) '' Set.Ioi 0)
      (2 * Real.sqrt (veselicCoeffA c z * veselicCoeffB ω c z)) := by
  have himg :
      (fun v ↦ (Matrix.fromBlocks (Matrix.diagonal z) 0 0 (Matrix.diagonal z) *
          rankOneLyapSol v ω c).trace) '' Set.Ioi 0 =
        (fun v ↦ veselicCoeffA c z / v + veselicCoeffB ω c z * v) '' Set.Ioi 0 :=
    Set.image_congr fun v (hv : 0 < v) ↦ trace_diag_mul_rankOneLyapSol hv.ne' hω hω_inj hc
  rw [himg]
  exact isLeast_div_add_mul (veselicCoeffA_pos hc hz hz_pos) (veselicCoeffB_pos hω hc hz hz_pos)

/-- Minimal upper-block displacement trace `2 * √(a_top * b_top)` over `v ∈ Set.Ioi 0`, attained
at `v = √(a_top / b_top)`. -/
theorem isLeast_trace_topDiag_mul_rankOneLyapSol {ω c z : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) (hω_inj : Function.Injective (fun i ↦ ω i ^ 2)) (hc : ∀ i, c i ≠ 0)
    (hz : ∀ k, 0 ≤ z k) (hz_pos : ∃ k, 0 < z k) :
    IsLeast
      ((fun v ↦ (Matrix.fromBlocks (Matrix.diagonal z) 0 0 0 *
        rankOneLyapSol v ω c).trace) '' Set.Ioi 0)
      (2 * Real.sqrt (veselicTopCoeffA c z * veselicTopCoeffB ω c z)) := by
  have himg :
      (fun v ↦ (Matrix.fromBlocks (Matrix.diagonal z) 0 0 0 *
          rankOneLyapSol v ω c).trace) '' Set.Ioi 0 =
        (fun v ↦ veselicTopCoeffA c z / v + veselicTopCoeffB ω c z * v) '' Set.Ioi 0 :=
    Set.image_congr fun v (hv : 0 < v) ↦ trace_topDiag_mul_rankOneLyapSol hv.ne' hω hω_inj hc
  rw [himg]
  exact isLeast_div_add_mul (veselicTopCoeffA_pos hc hz hz_pos)
    (veselicTopCoeffB_pos hω hc hz hz_pos)

end VeselicPositivityB

end OptimalViscosity

/-! ### 5. Spectral-Truncation Dimension Dependence -/

section RemarkOne

/-- Indicator weight keeping only the first `s` modes (`0, ..., s - 1`). -/
def cutoffIndicator (s k : ℕ) : ℝ :=
  if k < s then 1 else 0

theorem cutoffIndicator_def (s k : ℕ) :
    cutoffIndicator s k = if k < s then 1 else 0 := by rfl

@[simp] theorem cutoffIndicator_apply (s k : ℕ) :
    cutoffIndicator s k = if k < s then 1 else 0 := by rfl

/-- Partial `a`-coefficient over `Finset.range n` with `s`-mode cutoff weights. -/
def partialVeselicCoeffA (c : ℕ → ℝ) (s n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, 2 * cutoffIndicator s k / c k ^ 2

/-- Partial `b`-coefficient over `Finset.range n` with `s`-mode cutoff weights. -/
def partialVeselicCoeffB (ω c : ℕ → ℝ) (s n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n,
    (cutoffIndicator s k * c k ^ 2 / (2 * ω k ^ 2) +
      cutoffIndicator s k *
        (∑ j ∈ (Finset.range n).erase k,
            (3 * ω k ^ 2 * c j ^ 2 + ω k ^ 2 * c k ^ 2 + ω j ^ 2 * c j ^ 2 + ω j ^ 2 * c k ^ 2) /
              (ω k ^ 2 - ω j ^ 2) ^ 2 +
          2 * (ω k ^ 2 / c k ^ 2) *
            (∑ j ∈ (Finset.range n).erase k, c j ^ 2 / (ω k ^ 2 - ω j ^ 2)) ^ 2))

private lemma sum_fin_erase_eq_sum_range_erase (f : ℕ → ℝ) (n : ℕ) (k : Fin n) :
    ∑ j ∈ Finset.univ.erase k, f j = ∑ j ∈ (Finset.range n).erase k.1, f j := by
  have hk_mem : k.1 ∈ Finset.range n := Finset.mem_range.mpr k.isLt
  have h1 := Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ f j) (Finset.mem_univ k)
  have h2 := Finset.add_sum_erase (Finset.range n) f hk_mem
  have htot : ∑ j : Fin n, f j = ∑ j ∈ Finset.range n, f j := (Finset.sum_range f).symm
  linarith

/-- On `Fin n`, `veselicCoeffA` with `s`-mode cutoff equals `partialVeselicCoeffA`. -/
theorem veselicCoeffA_fin_cutoff (c : ℕ → ℝ) (s n : ℕ) :
    veselicCoeffA (fun i : Fin n ↦ c i) (fun i : Fin n ↦ cutoffIndicator s i) =
      partialVeselicCoeffA c s n := by
  rw [veselicCoeffA, partialVeselicCoeffA, Finset.sum_range]

/-- On `Fin n`, `veselicCoeffB` with `s`-mode cutoff equals `partialVeselicCoeffB`. -/
theorem veselicCoeffB_fin_cutoff (ω c : ℕ → ℝ) (s n : ℕ) :
    veselicCoeffB (fun i : Fin n ↦ ω i) (fun i : Fin n ↦ c i)
        (fun i : Fin n ↦ cutoffIndicator s i) =
      partialVeselicCoeffB ω c s n := by
  rw [veselicCoeffB, partialVeselicCoeffB, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_fin_erase_eq_sum_range_erase (fun j ↦
      (3 * ω k.1 ^ 2 * c j ^ 2 + ω k.1 ^ 2 * c k.1 ^ 2 + ω j ^ 2 * c j ^ 2 +
        ω j ^ 2 * c k.1 ^ 2) / (ω k.1 ^ 2 - ω j ^ 2) ^ 2) n k,
    sum_fin_erase_eq_sum_range_erase (fun j ↦ c j ^ 2 / (ω k.1 ^ 2 - ω j ^ 2)) n k]

/-- For fixed `s`, `partialVeselicCoeffA c s n` is independent of `n` for all `n ≥ s`. -/
theorem partialVeselicCoeffA_eq_of_le (c : ℕ → ℝ) {s n : ℕ} (hsn : s ≤ n) :
    partialVeselicCoeffA c s n = partialVeselicCoeffA c s s := by
  simp only [partialVeselicCoeffA]
  symm
  refine Finset.sum_subset (Finset.range_mono hsn) fun k _ hks ↦ ?_
  have hnot : ¬k < s := fun h ↦ hks (Finset.mem_range.mpr h)
  simp [cutoffIndicator, hnot]

private lemma partialVeselicCoeffB_eq_range_s (ω c : ℕ → ℝ) {s n : ℕ} (hsn : s ≤ n) :
    partialVeselicCoeffB ω c s n =
      ∑ k ∈ Finset.range s,
        (c k ^ 2 / (2 * ω k ^ 2) +
          (∑ j ∈ (Finset.range n).erase k,
              (3 * ω k ^ 2 * c j ^ 2 + ω k ^ 2 * c k ^ 2 + ω j ^ 2 * c j ^ 2 + ω j ^ 2 * c k ^ 2) /
                (ω k ^ 2 - ω j ^ 2) ^ 2 +
            2 * (ω k ^ 2 / c k ^ 2) *
              (∑ j ∈ (Finset.range n).erase k, c j ^ 2 / (ω k ^ 2 - ω j ^ 2)) ^ 2)) := by
  rw [partialVeselicCoeffB, ← Finset.sum_subset (Finset.range_mono hsn)]
  · exact Finset.sum_congr rfl fun k hk ↦ by simp [cutoffIndicator, Finset.mem_range.mp hk]
  · intro k _ hks
    have hnot : ¬k < s := fun h ↦ hks (Finset.mem_range.mpr h)
    simp [cutoffIndicator, hnot]

private lemma mode_term_le_succ {ω c : ℕ → ℝ} {k n : ℕ} (hkn : k < n)
    (halign :
      0 ≤ (∑ j ∈ (Finset.range n).erase k, c j ^ 2 / (ω k ^ 2 - ω j ^ 2)) /
        (ω k ^ 2 - ω n ^ 2)) :
    (c k ^ 2 / (2 * ω k ^ 2) +
      (∑ j ∈ (Finset.range n).erase k,
          (3 * ω k ^ 2 * c j ^ 2 + ω k ^ 2 * c k ^ 2 + ω j ^ 2 * c j ^ 2 + ω j ^ 2 * c k ^ 2) /
            (ω k ^ 2 - ω j ^ 2) ^ 2 +
        2 * (ω k ^ 2 / c k ^ 2) *
          (∑ j ∈ (Finset.range n).erase k, c j ^ 2 / (ω k ^ 2 - ω j ^ 2)) ^ 2)) ≤
      (c k ^ 2 / (2 * ω k ^ 2) +
        (∑ j ∈ (Finset.range (n + 1)).erase k,
            (3 * ω k ^ 2 * c j ^ 2 + ω k ^ 2 * c k ^ 2 + ω j ^ 2 * c j ^ 2 + ω j ^ 2 * c k ^ 2) /
              (ω k ^ 2 - ω j ^ 2) ^ 2 +
          2 * (ω k ^ 2 / c k ^ 2) *
            (∑ j ∈ (Finset.range (n + 1)).erase k, c j ^ 2 / (ω k ^ 2 - ω j ^ 2)) ^ 2)) := by
  have her : (Finset.range (n + 1)).erase k = insert n ((Finset.range n).erase k) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]; omega
  have hn_not : n ∉ (Finset.range n).erase k := fun h ↦
    (Nat.lt_irrefl n) (Finset.mem_range.mp (Finset.erase_subset _ _ h))
  rw [her, Finset.sum_insert hn_not, Finset.sum_insert hn_not]
  let D := ∑ j ∈ (Finset.range n).erase k, c j ^ 2 / (ω k ^ 2 - ω j ^ 2)
  let δ := c n ^ 2 / (ω k ^ 2 - ω n ^ 2)
  have h1 : 0 ≤ (3 * ω k ^ 2 * c n ^ 2 + ω k ^ 2 * c k ^ 2 + ω n ^ 2 * c n ^ 2 +
      ω n ^ 2 * c k ^ 2) / (ω k ^ 2 - ω n ^ 2) ^ 2 := by positivity
  have hDδ : 0 ≤ D * δ := by
    rw [show D * δ = c n ^ 2 * (D / (ω k ^ 2 - ω n ^ 2)) by dsimp only [δ]; ring]
    exact mul_nonneg (sq_nonneg _) halign
  have hsq : D ^ 2 ≤ (δ + D) ^ 2 := by nlinarith [sq_nonneg δ]
  have h2 : 2 * (ω k ^ 2 / c k ^ 2) * D ^ 2 ≤ 2 * (ω k ^ 2 / c k ^ 2) * (δ + D) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  linarith

/-- When `1 ≤ s ≤ n` and the cross-term `(∑_{j < n, j ≠ k} c_j^2 / (ω_k^2 - ω_j^2)) /
(ω_k^2 - ω_n^2)` is nonnegative for every `k < s`, adding mode `n` strictly increases
`partialVeselicCoeffB`. -/
theorem partialVeselicCoeffB_lt_succ_of_aligned {ω c : ℕ → ℝ} {s n : ℕ}
    (hs : 1 ≤ s) (hsn : s ≤ n) (hω : ∀ k < s, ω k ≠ 0) (hc : ∀ k < s, c k ≠ 0)
    (hω_ne : ∀ k < s, ω k ^ 2 ≠ ω n ^ 2)
    (halign : ∀ k < s,
      0 ≤ (∑ j ∈ (Finset.range n).erase k, c j ^ 2 / (ω k ^ 2 - ω j ^ 2)) /
        (ω k ^ 2 - ω n ^ 2)) :
    partialVeselicCoeffB ω c s n < partialVeselicCoeffB ω c s (n + 1) := by
  rw [partialVeselicCoeffB_eq_range_s ω c hsn,
    partialVeselicCoeffB_eq_range_s ω c (hsn.trans (Nat.le_succ n))]
  refine Finset.sum_lt_sum
    (fun k hk ↦ mode_term_le_succ (lt_of_lt_of_le (Finset.mem_range.mp hk) hsn)
      (halign k (Finset.mem_range.mp hk)))
    ⟨0, Finset.mem_range.mpr hs, ?_⟩
  have h0n : 0 < n := lt_of_lt_of_le hs hsn
  have her : (Finset.range (n + 1)).erase 0 = insert n ((Finset.range n).erase 0) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]; omega
  have hn_not : n ∉ (Finset.range n).erase 0 := fun h ↦
    (Nat.lt_irrefl n) (Finset.mem_range.mp (Finset.erase_subset _ _ h))
  rw [her, Finset.sum_insert hn_not, Finset.sum_insert hn_not]
  let D := ∑ j ∈ (Finset.range n).erase 0, c j ^ 2 / (ω 0 ^ 2 - ω j ^ 2)
  let δ := c n ^ 2 / (ω 0 ^ 2 - ω n ^ 2)
  have h1 : 0 < (3 * ω 0 ^ 2 * c n ^ 2 + ω 0 ^ 2 * c 0 ^ 2 + ω n ^ 2 * c n ^ 2 +
      ω n ^ 2 * c 0 ^ 2) / (ω 0 ^ 2 - ω n ^ 2) ^ 2 := by
    have hnum : 0 < ω 0 ^ 2 * c 0 ^ 2 :=
      mul_pos (sq_pos_of_ne_zero (hω 0 hs)) (sq_pos_of_ne_zero (hc 0 hs))
    exact div_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr (hω_ne 0 hs)))
  have hDδ : 0 ≤ D * δ := by
    rw [show D * δ = c n ^ 2 * (D / (ω 0 ^ 2 - ω n ^ 2)) by dsimp only [δ]; ring]
    exact mul_nonneg (sq_nonneg _) (halign 0 hs)
  have h2 : 2 * (ω 0 ^ 2 / c 0 ^ 2) * D ^ 2 ≤ 2 * (ω 0 ^ 2 / c 0 ^ 2) * (δ + D) ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg δ]) (by positivity)
  linarith

/-- For `s = 1`, `partialVeselicCoeffB ω c 1 n < partialVeselicCoeffB ω c 1 (n + 1)` whenever
`1 ≤ n`, `ω 0 ≠ 0`, `c 0 ≠ 0`, and `ω 0 ^ 2 < ω j ^ 2` for all `1 ≤ j ≤ n`. -/
theorem partialVeselicCoeffB_one_lt_succ {ω c : ℕ → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hω0 : ω 0 ≠ 0) (hc0 : c 0 ≠ 0)
    (hω_lt : ∀ j ∈ Finset.Ico 1 (n + 1), ω 0 ^ 2 < ω j ^ 2) :
    partialVeselicCoeffB ω c 1 n < partialVeselicCoeffB ω c 1 (n + 1) := by
  refine partialVeselicCoeffB_lt_succ_of_aligned (le_refl 1) hn (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact hω0
  · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact hc0
  · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    exact (hω_lt n (Finset.mem_Ico.mpr ⟨hn, Nat.lt_succ_self n⟩)).ne
  · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    have hneg_denom : ω 0 ^ 2 - ω n ^ 2 < 0 :=
      sub_neg.mpr (hω_lt n (Finset.mem_Ico.mpr ⟨hn, Nat.lt_succ_self n⟩))
    have hsum_nonpos : ∑ j ∈ (Finset.range n).erase 0, c j ^ 2 / (ω 0 ^ 2 - ω j ^ 2) ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ div_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (sub_neg.mpr (hω_lt j (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hj),
          (Finset.mem_range.mp (Finset.erase_subset _ _ hj)).trans (Nat.lt_succ_self n)⟩))).le
    exact div_nonneg_of_nonpos hsum_nonpos hneg_denom.le

/-- For `s = 1`, positive strictly monotone `ω` with `c 0 ≠ 0` yields strict monotonicity of
`partialVeselicCoeffB ω c 1` on `{n : ℕ | 1 ≤ n}`. -/
theorem partialVeselicCoeffB_one_strictMono {ω c : ℕ → ℝ}
    (hω_pos : ∀ j, 0 < ω j) (hω_mono : StrictMono ω) (hc0 : c 0 ≠ 0) :
    StrictMonoOn (partialVeselicCoeffB ω c 1) (Set.Ici 1) := by
  intro m hm n _ hmn
  have hstep : ∀ k : ℕ, 1 ≤ k →
      partialVeselicCoeffB ω c 1 k < partialVeselicCoeffB ω c 1 (k + 1) := fun k hk ↦
    partialVeselicCoeffB_one_lt_succ hk (hω_pos 0).ne' hc0 fun j hj ↦ by
      have hlt : ω 0 < ω j := hω_mono (Finset.mem_Ico.mp hj).1
      nlinarith [hω_pos 0, hω_pos j]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  induction d with
  | zero => exact hstep m hm
  | succ d ih =>
    have hm' : m + d + 1 ∈ Set.Ici 1 := by simp only [Set.mem_Ici]; omega
    exact (ih hm' (by omega)).trans (hstep (m + d + 1) (by omega))

/-- Concrete `Fin 2` vs `Fin 3` witness for `s = 1`: `a`-coefficients agree (`= 2`), while
`veselicCoeffB` and the rank-one Lyapunov trace strictly increase from `n = 2` (`37/18`) to
`n = 3` (`187/72`). -/
theorem exists_fin_two_three_veselicCoeffB_lt :
    let ω₂ : Fin 2 → ℝ := fun i ↦ (i : ℝ) + 1
    let ω₃ : Fin 3 → ℝ := fun i ↦ (i : ℝ) + 1
    let c₂ : Fin 2 → ℝ := fun _ ↦ 1
    let c₃ : Fin 3 → ℝ := fun _ ↦ 1
    let z₂ : Fin 2 → ℝ := fun i ↦ cutoffIndicator 1 i
    let z₃ : Fin 3 → ℝ := fun i ↦ cutoffIndicator 1 i
    veselicCoeffA c₂ z₂ = 2 ∧
      veselicCoeffA c₃ z₃ = 2 ∧
      veselicCoeffB ω₂ c₂ z₂ = 37 / 18 ∧
      veselicCoeffB ω₃ c₃ z₃ = 187 / 72 ∧
      veselicCoeffB ω₂ c₂ z₂ < veselicCoeffB ω₃ c₃ z₃ ∧
      (Matrix.fromBlocks (Matrix.diagonal z₂) 0 0 (Matrix.diagonal z₂) *
          rankOneLyapSol 1 ω₂ c₂).trace <
        (Matrix.fromBlocks (Matrix.diagonal z₃) 0 0 (Matrix.diagonal z₃) *
          rankOneLyapSol 1 ω₃ c₃).trace := by
  let ω₂ : Fin 2 → ℝ := fun i ↦ (i : ℝ) + 1
  let ω₃ : Fin 3 → ℝ := fun i ↦ (i : ℝ) + 1
  let c₂ : Fin 2 → ℝ := fun _ ↦ 1
  let c₃ : Fin 3 → ℝ := fun _ ↦ 1
  let z₂ : Fin 2 → ℝ := fun i ↦ cutoffIndicator 1 i
  let z₃ : Fin 3 → ℝ := fun i ↦ cutoffIndicator 1 i
  have ha2 : veselicCoeffA c₂ z₂ = 2 := by simp [veselicCoeffA, c₂, z₂, cutoffIndicator]
  have ha3 : veselicCoeffA c₃ z₃ = 2 := by simp [veselicCoeffA, c₃, z₃, cutoffIndicator]
  have hb2 : veselicCoeffB ω₂ c₂ z₂ = 37 / 18 := by
    simp [veselicCoeffB, ω₂, c₂, z₂, cutoffIndicator, Fin.sum_univ_two]; norm_num
  have hb3 : veselicCoeffB ω₃ c₃ z₃ = 187 / 72 := by
    simp [veselicCoeffB, ω₃, c₃, z₃, cutoffIndicator, Fin.sum_univ_three]; norm_num
  have hω2_inj : Function.Injective (fun i ↦ ω₂ i ^ 2) := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp [ω₂] at h ⊢ <;> norm_num at h
  have hω3_inj : Function.Injective (fun i ↦ ω₃ i ^ 2) := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp [ω₃] at h ⊢ <;> norm_num at h
  have htr2 :
      (Matrix.fromBlocks (Matrix.diagonal z₂) 0 0 (Matrix.diagonal z₂) *
          rankOneLyapSol 1 ω₂ c₂).trace = 2 + 37 / 18 := by
    rw [trace_diag_mul_rankOneLyapSol one_ne_zero (fun i ↦ by positivity) hω2_inj
      (fun _ ↦ one_ne_zero), ha2, hb2, div_one, mul_one]
  have htr3 :
      (Matrix.fromBlocks (Matrix.diagonal z₃) 0 0 (Matrix.diagonal z₃) *
          rankOneLyapSol 1 ω₃ c₃).trace = 2 + 187 / 72 := by
    rw [trace_diag_mul_rankOneLyapSol one_ne_zero (fun i ↦ by positivity) hω3_inj
      (fun _ ↦ one_ne_zero), ha3, hb3, div_one, mul_one]
  refine ⟨ha2, ha3, hb2, hb3, by linarith, by linarith⟩

/-- Concrete `Fin 2` vs `Fin 3` witness for `s = 2`: with `ω k = k + 1`, `c 0 = 5`, and
`c 1 = c 2 = 1`, `veselicCoeffB` strictly decreases from `n = 2` to `n = 3`. -/
theorem exists_fin_two_three_veselicCoeffB_two_gt :
    let ω₂ : Fin 2 → ℝ := fun i ↦ (i : ℝ) + 1
    let ω₃ : Fin 3 → ℝ := fun i ↦ (i : ℝ) + 1
    let c₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 else 1
    let c₃ : Fin 3 → ℝ := fun i ↦ if i = 0 then 5 else 1
    let z₂ : Fin 2 → ℝ := fun i ↦ cutoffIndicator 2 i
    let z₃ : Fin 3 → ℝ := fun i ↦ cutoffIndicator 2 i
    veselicCoeffB ω₃ c₃ z₃ < veselicCoeffB ω₂ c₂ z₂ := by
  simp [veselicCoeffB, cutoffIndicator, Fin.univ_succ, Finset.erase_insert_eq_erase]
  norm_num

end RemarkOne

end

end Papers.arxiv_2505_15640
