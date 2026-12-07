
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritwik Prabin Kalita, Anshul Prajapati,
   Punit Sharma, "On structured condition number of rational matrix functions",
   arXiv:2509.21101, https://arxiv.org/abs/2509.21101. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_21101.EqualAndSymmetric

/-!
# $T$-Palindromic Structured Condition Numbers (Theorem 3.10)

This module formalizes the $T$-palindromic analysis in Section 3.4 of Kalita, Prajapati, and
Sharma (*On structured condition number of rational matrix functions*, `arXiv:2509.21101`):

1. **Palindromic numerators & folding utilities**: `palB1`, `palB2`, `unstrWeightSum_le_palB2`,
   `l2OpNorm_transpose_le`, `l2OpNorm_conjTranspose_le`, `exists_signs_norm_sum_ge_half`,
   `sum_fin_pal_fold`, and `sum_fin_pal_fold_real`.
2. **Theorem 3.10**: equality characterization
   $\kappa^{\mathrm{pal}_T}(\lambda, G) = \kappa(\lambda, G)$ for $\lambda \neq 0$
   (`scond_tPal_eq_ucond_iff`) and $\lambda = 0$ (`scond_tPal_zero_eq`), plus the two-sided
   bounds $\frac{1}{2} \frac{B_1(\lambda)}{|y^* G'(\lambda) x|} \le
   \kappa^{\mathrm{pal}_T}(\lambda, G) \le \frac{B_1(\lambda)}{|y^* G'(\lambda) x|}$
   (`scond_tPal_bounds`).

## Source correspondence

- Theorem 3.10: `palB1`, `scond_tPal_eq_ucond_iff`, `scond_tPal_zero_eq`,
  `scond_tPal_bounds`.
-/

public section

namespace Papers.arxiv_2509_21101

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace
open Complex

section PalindromicUtilities

variable {d m n : ℕ}

/-- Numerator $B_1(\lambda)$ for $T$-palindromic RMFs (Equation `(3.31)`):
$B_1(\lambda) = \frac{1}{2} \sum_{k=0}^d \left(|\lambda^k + \lambda^{d-k}| +
c |\lambda^k - \lambda^{d-k}|\right) + \sum_{j=1}^m |w_j(\lambda)|$. -/
@[expose] noncomputable def palB1 (d m : ℕ) (G : RationalMatrixFunction d m n)
    (lam : ℂ) (c : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ k : Fin (d + 1),
    (‖lam ^ k.1 + lam ^ k.rev.1‖ + c * ‖lam ^ k.1 - lam ^ k.rev.1‖)) +
    ∑ j : Fin m, ‖G.weight j lam‖

/-- Definitional expansion of `palB1`. -/
theorem palB1_def (d m : ℕ) (G : RationalMatrixFunction d m n)
    (lam : ℂ) (c : ℝ) :
    palB1 d m G lam c =
      (1 / 2 : ℝ) * (∑ k : Fin (d + 1),
        (‖lam ^ k.1 + lam ^ k.rev.1‖ + c * ‖lam ^ k.1 - lam ^ k.rev.1‖)) +
        ∑ j : Fin m, ‖G.weight j lam‖ := rfl

/-- Numerator $B_2(\lambda)$ for $*$-palindromic RMFs (Equation `(3.37)`):
$B_2(\lambda) = \frac{1}{2} \sum_{k=0}^d \left(|\lambda^k + \lambda^{d-k}| +
|\lambda^k - \lambda^{d-k}|\right) + \sum_{j=1}^m |w_j(\lambda)|$. -/
@[expose] noncomputable def palB2 (d m : ℕ) (G : RationalMatrixFunction d m n) (lam : ℂ) : ℝ :=
  (1 / 2 : ℝ) * (∑ k : Fin (d + 1),
    (‖lam ^ k.1 + lam ^ k.rev.1‖ + ‖lam ^ k.1 - lam ^ k.rev.1‖)) +
    ∑ j : Fin m, ‖G.weight j lam‖

/-- Definitional expansion of `palB2`. -/
theorem palB2_def (d m : ℕ) (G : RationalMatrixFunction d m n) (lam : ℂ) :
    palB2 d m G lam =
      (1 / 2 : ℝ) * (∑ k : Fin (d + 1),
        (‖lam ^ k.1 + lam ^ k.rev.1‖ + ‖lam ^ k.1 - lam ^ k.rev.1‖)) +
        ∑ j : Fin m, ‖G.weight j lam‖ := rfl

theorem palB1_nonneg (G : RationalMatrixFunction d m n) (lam : ℂ) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ palB1 d m G lam c := by
  rw [palB1_def d m G]
  refine add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ ?_))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  exact add_nonneg (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))

theorem palB2_nonneg (G : RationalMatrixFunction d m n) (lam : ℂ) :
    0 ≤ palB2 d m G lam := by
  have h1 : palB2 d m G lam = palB1 d m G lam 1 := by rw [palB2_def, palB1_def]; simp
  rw [h1]
  exact palB1_nonneg G lam zero_le_one

/-- **Remark 3.12** (polynomial weight comparison):
$\sum_{k=0}^d |\lambda|^k + \sum_{j=1}^m |w_j(\lambda)| \le B_2(\lambda)$. -/
theorem unstrWeightSum_le_palB2 (G : RationalMatrixFunction d m n) (lam : ℂ) :
    unstrWeightSum G lam ≤ palB2 d m G lam := by
  rw [unstrWeightSum_def G, palB2_def d m G]
  refine add_le_add ?_ le_rfl
  have h2 : 2 * ∑ k : Fin (d + 1), ‖lam‖ ^ k.1 ≤
      ∑ k : Fin (d + 1), (‖lam ^ k.1 + lam ^ k.rev.1‖ + ‖lam ^ k.1 - lam ^ k.rev.1‖) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have htri : ‖(2 : ℂ) * lam ^ k.1‖ ≤
        ‖lam ^ k.1 + lam ^ k.rev.1‖ + ‖lam ^ k.1 - lam ^ k.rev.1‖ := by
      have hid : (2 : ℂ) * lam ^ k.1 =
          (lam ^ k.1 + lam ^ k.rev.1) + (lam ^ k.1 - lam ^ k.rev.1) := by
        ring
      rw [hid]
      exact norm_add_le _ _
    rw [norm_mul, norm_pow, Complex.norm_ofNat] at htri
    exact htri
  linarith

/-- Expansion of `⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ` into polynomial and rational sums. -/
theorem inner_evalAt_eq (dG : PerturbationTuple d m n) (G : RationalMatrixFunction d m n)
    (lam : ℂ) (x y : EuclideanSpace ℂ (Fin n)) :
    ⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ =
      (∑ k : Fin (d + 1), lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ) +
        ∑ j : Fin m, G.weight j lam * ⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ := by
  have hsplit : (dG.evalAt G lam).toEuclideanLin x =
      (∑ k : Fin (d + 1), (lam ^ k.1) • (dG.dPoly k).toEuclideanLin x) +
      (∑ j : Fin m, G.weight j lam • (dG.dRat j).toEuclideanLin x) := by
    apply WithLp.ofLp_injective 2
    ext i
    simp only [PerturbationTuple.evalAt_def, MatrixPolynomial.eval_def,
      Matrix.toLpLin_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.mulVec, dotProduct, PiLp.add_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsplit, inner_add_right, inner_sum (𝕜 := ℂ), inner_sum (𝕜 := ℂ)]
  simp only [inner_smul_right]

theorem l2OpNorm_transpose_le (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖Aᵀ‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_
  change ‖Aᵀ.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖
  by_cases hAv : Aᵀ.toEuclideanLin v = 0
  · rw [hAv, norm_zero]; exact mul_nonneg (norm_nonneg A) (norm_nonneg v)
  · have hpos : 0 < ‖Aᵀ.toEuclideanLin v‖ := norm_pos_iff.mpr hAv
    have hsq : ‖Aᵀ.toEuclideanLin v‖ ^ 2 ≤ (‖A‖ * ‖v‖) * ‖Aᵀ.toEuclideanLin v‖ := by
      have hinner : ((‖Aᵀ.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) =
          ⟪conjVec v, A.toEuclideanLin (conjVec (Aᵀ.toEuclideanLin v))⟫_ℂ := by
        have htr := inner_toEuclideanLin_transpose A v (Aᵀ.toEuclideanLin v)
        rw [← htr, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        simp
      have hnorm : ‖Aᵀ.toEuclideanLin v‖ ^ 2 =
          ‖⟪conjVec v, A.toEuclideanLin (conjVec (Aᵀ.toEuclideanLin v))⟫_ℂ‖ := by
        have h := congrArg norm hinner
        simpa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] using h
      rw [hnorm]
      have hcs := norm_inner_le_norm (𝕜 := ℂ) (conjVec v)
        (A.toEuclideanLin (conjVec (Aᵀ.toEuclideanLin v)))
      have hop := Matrix.l2_opNorm_mulVec A (conjVec (Aᵀ.toEuclideanLin v))
      change ‖A.toEuclideanLin (conjVec (Aᵀ.toEuclideanLin v))‖ ≤
        ‖A‖ * ‖conjVec (Aᵀ.toEuclideanLin v)‖ at hop
      rw [norm_conjVec] at hcs hop
      calc ‖⟪conjVec v, A.toEuclideanLin (conjVec (Aᵀ.toEuclideanLin v))⟫_ℂ‖
          ≤ ‖v‖ * ‖A.toEuclideanLin (conjVec (Aᵀ.toEuclideanLin v))‖ := hcs
        _ ≤ ‖v‖ * (‖A‖ * ‖Aᵀ.toEuclideanLin v‖) :=
            mul_le_mul_of_nonneg_left hop (norm_nonneg v)
        _ = (‖A‖ * ‖v‖) * ‖Aᵀ.toEuclideanLin v‖ := by ring
    nlinarith

theorem l2OpNorm_conjTranspose_le (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖Aᴴ‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_
  change ‖Aᴴ.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖
  by_cases hAv : Aᴴ.toEuclideanLin v = 0
  · rw [hAv, norm_zero]; exact mul_nonneg (norm_nonneg A) (norm_nonneg v)
  · have hpos : 0 < ‖Aᴴ.toEuclideanLin v‖ := norm_pos_iff.mpr hAv
    have hsq : ‖Aᴴ.toEuclideanLin v‖ ^ 2 ≤ (‖A‖ * ‖v‖) * ‖Aᴴ.toEuclideanLin v‖ := by
      have hinner : ((‖Aᴴ.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) =
          ⟪A.toEuclideanLin (Aᴴ.toEuclideanLin v), v⟫_ℂ := by
        have hct := inner_toEuclideanLin_conjTranspose A v (Aᴴ.toEuclideanLin v)
        rw [← inner_conj_symm, starRingEnd_apply, ← hct, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        simp
      have hnorm : ‖Aᴴ.toEuclideanLin v‖ ^ 2 =
          ‖⟪A.toEuclideanLin (Aᴴ.toEuclideanLin v), v⟫_ℂ‖ := by
        have h := congrArg norm hinner
        simpa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] using h
      rw [hnorm]
      have hcs := norm_inner_le_norm (𝕜 := ℂ) (A.toEuclideanLin (Aᴴ.toEuclideanLin v)) v
      have hop := Matrix.l2_opNorm_mulVec A (Aᴴ.toEuclideanLin v)
      change ‖A.toEuclideanLin (Aᴴ.toEuclideanLin v)‖ ≤ ‖A‖ * ‖Aᴴ.toEuclideanLin v‖ at hop
      calc ‖⟪A.toEuclideanLin (Aᴴ.toEuclideanLin v), v⟫_ℂ‖
          ≤ ‖A.toEuclideanLin (Aᴴ.toEuclideanLin v)‖ * ‖v‖ := hcs
        _ ≤ (‖A‖ * ‖Aᴴ.toEuclideanLin v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right hop (norm_nonneg v)
        _ = (‖A‖ * ‖v‖) * ‖Aᴴ.toEuclideanLin v‖ := by ring
    nlinarith

/-- Sign-choice lower bound: for any finite family of complex numbers $(z_i)_{i \in s}$, there
exists a choice of signs $\sigma_i \in \{\pm 1\}$ such that
$\frac{1}{2} \sum_{i \in s} |z_i| \le \left|\sum_{i \in s} \sigma_i z_i\right|$. -/
theorem exists_signs_norm_sum_ge_half {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ∃ σ : ι → ℝ, (∀ i, |σ i| = 1) ∧
      (1 / 2 : ℝ) * ∑ i ∈ s, ‖f i‖ ≤ ‖∑ i ∈ s, (σ i : ℂ) * f i‖ := by
  let σRe : ι → ℝ := fun i ↦ if 0 ≤ (f i).re then 1 else -1
  let σIm : ι → ℝ := fun i ↦ if 0 ≤ (f i).im then 1 else -1
  have hRe : ∑ i ∈ s, |(f i).re| ≤ ‖∑ i ∈ s, (σRe i : ℂ) * f i‖ := by
    have hval : (∑ i ∈ s, (σRe i : ℂ) * f i).re = ∑ i ∈ s, |(f i).re| := by
      change Complex.reAddGroupHom (∑ i ∈ s, (σRe i : ℂ) * f i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ((σRe i : ℂ) * f i).re = |(f i).re|
      rw [Complex.re_ofReal_mul]
      dsimp [σRe]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · push Not at h; rw [neg_one_mul, abs_of_neg h]
    calc ∑ i ∈ s, |(f i).re|
        ≤ |(∑ i ∈ s, (σRe i : ℂ) * f i).re| := by rw [hval]; exact le_abs_self _
      _ ≤ ‖∑ i ∈ s, (σRe i : ℂ) * f i‖ := Complex.abs_re_le_norm _
  have hIm : ∑ i ∈ s, |(f i).im| ≤ ‖∑ i ∈ s, (σIm i : ℂ) * f i‖ := by
    have hval : (∑ i ∈ s, (σIm i : ℂ) * f i).im = ∑ i ∈ s, |(f i).im| := by
      change Complex.imAddGroupHom (∑ i ∈ s, (σIm i : ℂ) * f i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ((σIm i : ℂ) * f i).im = |(f i).im|
      rw [Complex.im_ofReal_mul]
      dsimp [σIm]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · push Not at h; rw [neg_one_mul, abs_of_neg h]
    calc ∑ i ∈ s, |(f i).im|
        ≤ |(∑ i ∈ s, (σIm i : ℂ) * f i).im| := by rw [hval]; exact le_abs_self _
      _ ≤ ‖∑ i ∈ s, (σIm i : ℂ) * f i‖ := Complex.abs_im_le_norm _
  have hsum_le : ∑ i ∈ s, ‖f i‖ ≤ (∑ i ∈ s, |(f i).re|) + ∑ i ∈ s, |(f i).im| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ Complex.norm_le_abs_re_add_abs_im _
  by_cases hcmp : ∑ i ∈ s, |(f i).im| ≤ ∑ i ∈ s, |(f i).re|
  · refine ⟨σRe, fun i ↦ by dsimp [σRe]; split_ifs <;> norm_num, ?_⟩
    linarith
  · push Not at hcmp
    refine ⟨σIm, fun i ↦ by dsimp [σIm]; split_ifs <;> norm_num, ?_⟩
    linarith

/-- Folding a palindromic sum over `Fin (d + 1)` onto the lower half $\{k : k \le d - k\}$. -/
theorem sum_fin_pal_fold {d : ℕ} (g : Fin (d + 1) → ℂ)
    (hg : ∀ k : Fin (d + 1), g k.rev = g k) :
    (1 / 2 : ℂ) * ∑ k : Fin (d + 1), g k =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ k.1 ≤ k.rev.1),
        (if k.1 < k.rev.1 then 1 else (1 / 2 : ℂ)) * g k := by
  let L := Finset.univ.filter (fun k : Fin (d + 1) ↦ k.1 < k.rev.1)
  let M := Finset.univ.filter (fun k : Fin (d + 1) ↦ k.1 = k.rev.1)
  let U := Finset.univ.filter (fun k : Fin (d + 1) ↦ k.rev.1 < k.1)
  have hLM : Finset.univ.filter (fun k : Fin (d + 1) ↦ k.1 ≤ k.rev.1) = L ∪ M := by
    ext k
    simp only [L, M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fin.val_rev]
    omega
  have hdisjLM : Disjoint L M := by
    rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
  have hdisjLU_U : Disjoint (L ∪ M) U := by
    rw [Finset.disjoint_left]; intro k hk hU
    simp only [L, M, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_rev] at hk hU
    omega
  have huniv : (Finset.univ : Finset (Fin (d + 1))) = (L ∪ M) ∪ U := by
    rw [eq_comm, Finset.eq_univ_iff_forall]
    intro k
    simp only [L, M, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_trichotomy k.1 k.rev.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hU_eq : ∑ k ∈ U, g k = ∑ k ∈ L, g k := by
    refine Finset.sum_nbij Fin.rev (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.rev_injective h)
      (fun k hk ↦ ⟨k.rev, ?_, Fin.rev_rev k⟩) (fun k _ ↦ (hg k).symm)
    · dsimp only [U, L] at hk ⊢
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ _, by simpa [Fin.rev_rev] using hk.2⟩
    · dsimp only [U, L] at hk ⊢
      rw [Finset.mem_coe, Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ _, by simpa [Fin.rev_rev] using hk.2⟩
  rw [hLM, Finset.sum_union hdisjLM]
  conv_lhs => rw [huniv, Finset.sum_union hdisjLU_U, Finset.sum_union hdisjLM, hU_eq]
  have hL_sum : ∑ k ∈ L, (if k.1 < k.rev.1 then 1 else (1 / 2 : ℂ)) * g k = ∑ k ∈ L, g k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k.1 < k.rev.1 := (Finset.mem_filter.mp hk).2
    simp only [hk', ↓reduceIte, one_mul]
  have hM_sum : ∑ k ∈ M, (if k.1 < k.rev.1 then 1 else (1 / 2 : ℂ)) * g k =
      (1 / 2 : ℂ) * ∑ k ∈ M, g k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : ¬ k.1 < k.rev.1 := by
      have h := (Finset.mem_filter.mp hk).2; omega
    simp only [hk', ↓reduceIte]
  rw [hL_sum, hM_sum]
  ring

theorem sum_fin_pal_fold_real {d : ℕ} (g : Fin (d + 1) → ℝ)
    (hg : ∀ k : Fin (d + 1), g k.rev = g k) :
    (1 / 2 : ℝ) * ∑ k : Fin (d + 1), g k =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ k.1 ≤ k.rev.1),
        (if k.1 < k.rev.1 then 1 else (1 / 2 : ℝ)) * g k := by
  apply Complex.ofReal_injective
  have h := sum_fin_pal_fold (fun k ↦ (g k : ℂ)) (fun k ↦ by exact_mod_cast hg k)
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum]
  convert h using 2
  · norm_num
  · split_ifs <;> simp

/-- **Theorem 3.10** (equality characterization, $\lambda \neq 0$):
For a $T$-palindromic RMF $G$ of degree $d \ge 1$ and $\lambda \neq 0$,
$\kappa^{\mathrm{pal}_T}(\lambda, G) = \kappa(\lambda, G)$ if and only if $x^T y = 0$, or
$\lambda \in \mathbb{R}$ (when $d$ is even), or $\lambda \in \mathbb{R}_{>0}$ (when $d$ is odd). -/
theorem scond_tPal_eq_ucond_iff (G : RationalMatrixFunction d m n)
    (hd : 1 ≤ d) {lam : ℂ} (hlam : lam ≠ 0)
    (hassump : G.SatisfiesAssumption lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y) :
    scond (tPalSet d m n) G lam x y = ucond G lam x y ↔
      ⟪conjVec x, y⟫_ℂ = 0 ∨
        (if Even d then lam.im = 0 else lam.im = 0 ∧ 0 < lam.re) := by
  have ⟨_, hx1, hy1, _, _⟩ := htrip
  rw [scond_eq_ucond_iff tPalSet_isRealSubspace G hlam hassump htrip]
  constructor
  · rintro ⟨ω, dG, hω, hdGPal, hdGball, hpoly, hrat⟩
    by_cases hxy : ⟪conjVec x, y⟫_ℂ = 0
    · exact Or.inl hxy
    · right
      have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (hω.symm ▸ one_ne_zero)
      have hx_ne : x ≠ 0 := fun hx0 ↦ by simp [hx0] at hx1
      have hconj_smul : ∀ (a : ℂ), ⟪conjVec (a • y), x⟫_ℂ = a * ⟪conjVec y, x⟫_ℂ := fun a ↦ by
        simp only [inner_conjVec_left, PiLp.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hcs_eq : ∀ k : Fin (d + 1), csign (lam ^ k.1) = csign (lam ^ k.rev.1) := by
        intro k
        have hpair := (exists_mulVec_and_transpose_mulVec_eq_iff hx_ne
          ((ω * csign (lam ^ k.1)) • y) ((ω * csign (lam ^ k.rev.1)) • y)).mp
          ⟨dG.dPoly k, hpoly k, by rw [hdGPal.1 k]; exact hpoly k.rev⟩
        rw [inner_smul_right, hconj_smul, inner_conjVec_symm y x] at hpair
        have hcancel := mul_right_cancel₀ hxy hpair
        exact mul_left_cancel₀ hω_ne hcancel
      have hd_one : csign (lam ^ d) = 1 := by
        have h0 := hcs_eq 0
        simp only [Fin.val_zero, pow_zero, csign_one, Fin.rev_zero, Fin.val_last] at h0
        exact h0.symm
      split_ifs with hev
      · have hd2 : 2 ≤ d := by
          obtain ⟨q, hq⟩ := hev
          omega
        have h1 := hcs_eq ⟨1, Nat.lt_succ_of_le hd⟩
        simp only [pow_one, Fin.val_rev] at h1
        have hdsub : d + 1 - (1 + 1) = d - 1 := by omega
        rw [hdsub] at h1
        have hsq : csign lam ^ 2 = 1 := by
          have hmul : csign (lam * lam ^ (d - 1)) = csign lam * csign (lam ^ (d - 1)) :=
            csign_mul hlam (pow_ne_zero _ hlam)
          have hpowd : lam * lam ^ (d - 1) = lam ^ d := by
            rw [← pow_succ', Nat.sub_add_cancel hd]
          rw [hpowd, hd_one, ← h1] at hmul
          calc csign lam ^ 2 = csign lam * csign lam := sq _
            _ = 1 := hmul.symm
        rcases sq_eq_one_iff.mp hsq with hpos | hneg
        · exact ((csign_eq_one_iff lam).mp hpos).2
        · exact ((csign_eq_neg_one_iff lam).mp hneg).2
      · have hodd : Odd d := Nat.not_even_iff_odd.mp hev
        by_cases hd1 : d = 1
        · subst hd1
          rw [pow_one] at hd_one
          have h1 := (csign_eq_one_iff lam).mp hd_one
          exact ⟨h1.2, lt_of_le_of_ne h1.1 (fun hre0 ↦ hlam (Complex.ext hre0.symm h1.2))⟩
        · have hd3 : 3 ≤ d := by obtain ⟨q, hq⟩ := hodd; omega
          have h1 := hcs_eq ⟨1, Nat.lt_succ_of_le hd⟩
          simp only [pow_one, Fin.val_rev] at h1
          have hdsub : d + 1 - (1 + 1) = d - 1 := by omega
          rw [hdsub] at h1
          have hsq : csign lam ^ 2 = 1 := by
            have hmul : csign (lam * lam ^ (d - 1)) = csign lam * csign (lam ^ (d - 1)) :=
              csign_mul hlam (pow_ne_zero _ hlam)
            have hpowd : lam * lam ^ (d - 1) = lam ^ d := by
              rw [← pow_succ', Nat.sub_add_cancel hd]
            rw [hpowd, hd_one, ← h1] at hmul
            calc csign lam ^ 2 = csign lam * csign lam := sq _
              _ = 1 := hmul.symm
          rcases sq_eq_one_iff.mp hsq with hpos | hneg
          · have h1' := (csign_eq_one_iff lam).mp hpos
            exact ⟨h1'.2, lt_of_le_of_ne h1'.1 (fun hre0 ↦ hlam (Complex.ext hre0.symm h1'.2))⟩
          · have hpow_neg : csign (lam ^ d) = -1 := by
              rw [csign_pow hlam, hneg, hodd.neg_one_pow]
            rw [hd_one] at hpow_neg
            norm_num at hpow_neg
  · intro hcond
    have hratEx : ∀ j : Fin m,
        ∃ E : Matrix (Fin n) (Fin n) ℂ, E.IsSymm ∧ ‖E‖ ≤ 1 ∧
          E.toEuclideanLin x = csign (G.weight j lam) • y := fun j ↦
      exists_l2OpNorm_le_one_symm_mulVec_eq hx1
        (by rw [norm_smul, norm_csign, hy1, mul_one])
    rcases hcond with hxy0 | hlam_cond
    · have hpair : ∀ k : Fin (d + 1), k.1 < k.rev.1 →
          ∃ A : Matrix (Fin n) (Fin n) ℂ, ‖A‖ ≤ 1 ∧
            A.toEuclideanLin x = csign (lam ^ k.1) • y ∧
            Aᵀ.toEuclideanLin x = csign (lam ^ k.rev.1) • y := fun k _ ↦
        exists_l2OpNorm_le_one_palindromic_transpose hx1 hy1
          (norm_csign _) (norm_csign _) (by simp [inner_conjVec_symm y x, hxy0])
      have hmid : ∀ k : Fin (d + 1),
          ∃ B : Matrix (Fin n) (Fin n) ℂ, B.IsSymm ∧ ‖B‖ ≤ 1 ∧
            B.toEuclideanLin x = csign (lam ^ k.1) • y := fun k ↦
        exists_l2OpNorm_le_one_symm_mulVec_eq hx1
          (by rw [norm_smul, norm_csign, hy1, mul_one])
      let dPoly : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ := fun k ↦
        if hk1 : k.1 < k.rev.1 then (hpair k hk1).choose
        else if hk2 : k.rev.1 < k.1 then (hpair k.rev (by simpa using hk2)).chooseᵀ
        else (hmid k).choose
      refine ⟨1, ⟨dPoly, fun j ↦ (hratEx j).choose⟩, norm_one,
        ⟨fun k ↦ ?_, fun j ↦ (hratEx j).choose_spec.1⟩,
        ⟨fun k ↦ ?_, fun j ↦ (hratEx j).choose_spec.2.1⟩, fun k ↦ ?_, fun j ↦ ?_⟩
      · rcases lt_trichotomy k.1 k.rev.1 with hlt | heq | hgt
        · have hnot : ¬ k.rev.1 < k.rev.rev.1 := by rw [Fin.rev_rev]; omega
          simp only [dPoly, dite_eq_left hlt, dite_eq_right hnot, Fin.rev_rev]
        · have hnot1 : ¬ k.1 < k.rev.1 := by omega
          have hnot2 : ¬ k.rev.1 < k.1 := by omega
          have hkeq : k.rev = k := Fin.ext heq.symm
          have hk_val : dPoly k = (hmid k).choose := by
            simp only [dPoly, dite_eq_right hnot1, dite_eq_right hnot2]
          have hrev_val : dPoly k.rev = (hmid k).choose := by
            have hnot1' : ¬ k.rev.1 < k.rev.rev.1 := by rw [Fin.rev_rev]; omega
            have hnot2' : ¬ k.rev.rev.1 < k.rev.1 := by rw [Fin.rev_rev]; omega
            simp only [dPoly, dite_eq_right hnot1', dite_eq_right hnot2']
            rw [hkeq]
          dsimp only
          rw [hk_val, hrev_val]
          exact (hmid k).choose_spec.1.eq
        · have hnot1 : ¬ k.1 < k.rev.1 := by omega
          have hlt' : k.rev.1 < k.rev.rev.1 := by rw [Fin.rev_rev]; exact hgt
          simp only [dPoly, dite_eq_right hnot1, dite_eq_left hgt, dite_eq_left hlt',
            Matrix.transpose_transpose]
      · dsimp only [dPoly]
        split_ifs with hk1 hk2
        · exact (hpair k hk1).choose_spec.1
        · exact (l2OpNorm_transpose_le _).trans
            (hpair k.rev (by simpa using hk2)).choose_spec.1
        · exact (hmid k).choose_spec.2.1
      · rw [one_mul]
        rcases lt_trichotomy k.1 k.rev.1 with hlt | heq | hgt
        · simp only [dPoly, dite_eq_left hlt]
          exact (hpair k hlt).choose_spec.2.1
        · have hnot : ¬ k.1 < k.rev.1 := by omega
          have hnot2 : ¬ k.rev.1 < k.1 := by omega
          simp only [dPoly, dite_eq_right hnot, dite_eq_right hnot2]
          exact (hmid k).choose_spec.2.2
        · have hnot1 : ¬ k.1 < k.rev.1 := by omega
          simp only [dPoly, dite_eq_right hnot1, dite_eq_left hgt]
          have hrev_spec := (hpair k.rev (by rw [Fin.rev_rev]; exact hgt)).choose_spec.2.2
          simpa using hrev_spec
      · rw [one_mul]
        exact (hratEx j).choose_spec.2.2
    · have hcs_eq : ∀ k : Fin (d + 1), csign (lam ^ k.1) = csign (lam ^ k.rev.1) := by
        intro k
        have hk_sum : k.1 + k.rev.1 = d := by simp [Fin.val_rev]; omega
        split_ifs at hlam_cond with hev
        · have hlam_real : lam = (lam.re : ℂ) := Complex.ext rfl (by simp [hlam_cond])
          have hne_re : lam.re ≠ 0 := fun h0 ↦ hlam (by rw [hlam_real, h0, Complex.ofReal_zero])
          rcases lt_or_gt_of_ne hne_re with hneg | hpos
          · have hcs_neg : csign lam = -1 := (csign_eq_neg_one_iff lam).mpr ⟨hneg, hlam_cond⟩
            rw [csign_pow hlam, csign_pow hlam, hcs_neg]
            obtain ⟨q, hq⟩ := hev
            have hk_sum' : k.1 + k.rev.1 = q + q := hk_sum.trans hq
            have hpar : Even k.1 ↔ Even k.rev.1 := by
              constructor <;> intro ⟨r, hr⟩ <;> [refine ⟨q - r, by omega⟩; refine ⟨q - r, by omega⟩]
            by_cases hk_ev : Even k.1
            · rw [hk_ev.neg_one_pow, (hpar.mp hk_ev).neg_one_pow]
            · have hk_odd := Nat.not_even_iff_odd.mp hk_ev
              have hrev_odd := Nat.not_even_iff_odd.mp (fun h ↦ hk_ev (hpar.mpr h))
              rw [hk_odd.neg_one_pow, hrev_odd.neg_one_pow]
          · have hcs_pos : csign lam = 1 := (csign_eq_one_iff lam).mpr ⟨hpos.le, hlam_cond⟩
            rw [csign_pow hlam, csign_pow hlam, hcs_pos, one_pow, one_pow]
        · have hcs_pos : csign lam = 1 :=
            (csign_eq_one_iff lam).mpr ⟨hlam_cond.2.le, hlam_cond.1⟩
          rw [csign_pow hlam, csign_pow hlam, hcs_pos, one_pow, one_pow]
      have hsymmEx : ∀ k : Fin (d + 1),
          ∃ S : Matrix (Fin n) (Fin n) ℂ, S.IsSymm ∧ ‖S‖ ≤ 1 ∧
            S.toEuclideanLin x = csign (lam ^ k.1) • y := fun k ↦
        exists_l2OpNorm_le_one_symm_mulVec_eq hx1
          (by rw [norm_smul, norm_csign, hy1, mul_one])
      let dPoly : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ := fun k ↦
        if k.1 ≤ k.rev.1 then (hsymmEx k).choose else (hsymmEx k.rev).choose
      refine ⟨1, ⟨dPoly, fun j ↦ (hratEx j).choose⟩, norm_one,
        ⟨fun k ↦ ?_, fun j ↦ (hratEx j).choose_spec.1⟩,
        ⟨fun k ↦ ?_, fun j ↦ (hratEx j).choose_spec.2.1⟩, fun k ↦ ?_, fun j ↦ ?_⟩
      · rcases lt_trichotomy k.1 k.rev.1 with hlt | heq | hgt
        · have hnot : ¬ k.rev.1 ≤ k.rev.rev.1 := by rw [Fin.rev_rev]; omega
          simp only [dPoly, ite_eq_left hlt.le, ite_eq_right hnot, Fin.rev_rev]
          exact (hsymmEx k).choose_spec.1.eq
        · have hle : k.1 ≤ k.rev.1 := by omega
          have hkeq : k.rev = k := Fin.ext heq.symm
          simp only [dPoly, ite_eq_left hle, hkeq]
          exact (hsymmEx k).choose_spec.1.eq
        · have hnot : ¬ k.1 ≤ k.rev.1 := by omega
          have hle' : k.rev.1 ≤ k.rev.rev.1 := by rw [Fin.rev_rev]; exact hgt.le
          simp only [dPoly, ite_eq_right hnot, ite_eq_left hle']
          exact (hsymmEx k.rev).choose_spec.1.eq
      · dsimp only [dPoly]; split_ifs
        · exact (hsymmEx k).choose_spec.2.1
        · exact (hsymmEx k.rev).choose_spec.2.1
      · rw [one_mul]
        dsimp only [dPoly]; split_ifs
        · exact (hsymmEx k).choose_spec.2.2
        · rw [(hsymmEx k.rev).choose_spec.2.2, ← hcs_eq k]
      · rw [one_mul]
        exact (hratEx j).choose_spec.2.2

/-- **Theorem 3.10** (equality at $\lambda = 0$):
For a $T$-palindromic RMF $G$, $\kappa^{\mathrm{pal}_T}(0, G) = \kappa(0, G)$
unconditionally. -/
theorem scond_tPal_zero_eq (G : RationalMatrixFunction d m n)
    (hassump : G.SatisfiesAssumption 0) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet 0 x y) :
    scond (tPalSet d m n) G 0 x y = ucond G 0 x y := by
  have ⟨_, hx1, hy1, _, _⟩ := htrip
  rw [scond_zero_eq_ucond_iff tPalSet_isRealSubspace G hassump htrip]
  have hA0 : ∃ A : Matrix (Fin n) (Fin n) ℂ, A.IsSymm ∧ ‖A‖ ≤ 1 ∧
      A.toEuclideanLin x = (1 : ℂ) • y :=
    exists_l2OpNorm_le_one_symm_mulVec_eq hx1 (by rw [one_smul]; exact hy1)
  have hratEx : ∀ j : Fin m,
      ∃ E : Matrix (Fin n) (Fin n) ℂ, E.IsSymm ∧ ‖E‖ ≤ 1 ∧
        E.toEuclideanLin x = csign (G.weight j 0) • y := fun j ↦
    exists_l2OpNorm_le_one_symm_mulVec_eq hx1
      (by rw [norm_smul, norm_csign, hy1, mul_one])
  let dPoly : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ := fun k ↦
    if k = 0 ∨ k = Fin.last d then hA0.choose else 0
  refine ⟨1, ⟨dPoly, fun j ↦ (hratEx j).choose⟩, norm_one,
    ⟨fun k ↦ ?_, fun j ↦ (hratEx j).choose_spec.1⟩,
    ⟨fun k ↦ ?_, fun j ↦ (hratEx j).choose_spec.2.1⟩, ?_, fun j ↦ ?_⟩
  · have hrev_iff : k = 0 ∨ k = Fin.last d ↔ k.rev = 0 ∨ k.rev = Fin.last d := by
      constructor
      · rintro (rfl | rfl)
        · exact Or.inr (Fin.rev_zero d)
        · exact Or.inl (Fin.rev_last d)
      · rintro (h0 | hl)
        · right; simpa using congrArg Fin.rev h0
        · left; simpa using congrArg Fin.rev hl
    dsimp only [dPoly]
    by_cases hk : k = 0 ∨ k = Fin.last d
    · rw [ite_eq_left hk, ite_eq_left (hrev_iff.mp hk)]
      exact hA0.choose_spec.1.eq
    · rw [ite_eq_right hk, ite_eq_right (fun h ↦ hk (hrev_iff.mpr h)), Matrix.transpose_zero]
  · dsimp only [dPoly]; split_ifs
    · exact hA0.choose_spec.2.1
    · simp
  · dsimp only [dPoly]
    rw [ite_eq_left (Or.inl rfl)]
    exact hA0.choose_spec.2.2
  · rw [one_mul]
    exact (hratEx j).choose_spec.2.2

/-- **Theorem 3.10** (two-sided bounds):
For a $T$-palindromic RMF $G$,
$$\frac{1}{2} \frac{B_1(\lambda)}{|y^* G'(\lambda) x|} \le
\kappa^{\mathrm{pal}_T}(\lambda, G) \le \frac{B_1(\lambda)}{|y^* G'(\lambda) x|},$$
where $B_1(\lambda) = \mathrm{palB1}\;d\;m\;G\;\lambda\;c$ and $c = \sqrt{1 - |x^T y|^2}$. -/
theorem scond_tPal_bounds (G : RationalMatrixFunction d m n) (lam : ℂ)
    (hassump : G.SatisfiesAssumption lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y) :
    let c : ℝ := Real.sqrt (1 - ‖⟪conjVec x, y⟫_ℂ‖ ^ 2)
    (1 / 2 : ℝ) *
        (palB1 d m G lam c / ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖) ≤
      scond (tPalSet d m n) G lam x y ∧
    scond (tPalSet d m n) G lam x y ≤
      palB1 d m G lam c / ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ := by
  intro c
  have ⟨_, hx1, hy1, _, _⟩ := htrip
  let denom : ℝ := ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖
  have hdenom : 0 < denom :=
    norm_pos_iff.mpr (G.inner_derivEval_ne_zero_of_isSimpleEigenvalue hassump.1 htrip)
  have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
  rw [scond_eq_scondVar tPalSet_isRealSubspace.toIsRealCone G hassump.1 htrip, scondVar_def]
  constructor
  · have hS_ex : ∃ S : Matrix (Fin n) (Fin n) ℂ, S.IsSymm ∧ ‖S‖ ≤ 1 ∧ S.toEuclideanLin x = y :=
      exists_l2OpNorm_le_one_symm_mulVec_eq hx1 hy1
    have hR_ex : ∃ R : Matrix (Fin n) (Fin n) ℂ,
        IsSkewSymm R ∧ ‖R‖ ≤ 1 ∧ ⟪y, R.toEuclideanLin x⟫_ℂ = (c : ℂ) :=
      (mem_structuredBilinearImage_skewSymm_iff hx1 hy1 (c : ℂ)).mpr
        (by simp [c, inner_conjVec_symm y x, Real.norm_of_nonneg hc_nonneg])
    let S := hS_ex.choose
    let R := hR_ex.choose
    have hS_symm : S.IsSymm := hS_ex.choose_spec.1
    have hS_norm : ‖S‖ ≤ 1 := hS_ex.choose_spec.2.1
    have hS_yx : ⟪y, S.toEuclideanLin x⟫_ℂ = 1 := by
      rw [hS_ex.choose_spec.2.2, inner_self_eq_norm_sq_to_K, hy1]; norm_num
    have hR_skew : IsSkewSymm R := hR_ex.choose_spec.1
    have hR_norm : ‖R‖ ≤ 1 := hR_ex.choose_spec.2.1
    have hR_yx : ⟪y, R.toEuclideanLin x⟫_ℂ = (c : ℂ) := hR_ex.choose_spec.2.2
    let a₀ : Fin (d + 1) → ℂ := fun k ↦ csign (lam ^ k.1 + lam ^ k.rev.1)
    let a₁ : Fin (d + 1) → ℂ := fun k ↦ csign (lam ^ k.1 - lam ^ k.rev.1)
    let dPoly : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ := fun k ↦
      if k.1 < k.rev.1 then (1 / 2 : ℂ) • (a₀ k • S + a₁ k • R)
      else if k.rev.1 < k.1 then ((1 / 2 : ℂ) • (a₀ k.rev • S + a₁ k.rev • R))ᵀ
      else a₀ k • S
    let dG : PerturbationTuple d m n := ⟨dPoly, fun j ↦ csign (G.weight j lam) • S⟩
    have hdG_pal : dG ∈ tPalSet d m n := by
      refine ⟨fun k ↦ ?_, fun j ↦ hS_symm.smul _⟩
      rcases lt_trichotomy k.1 k.rev.1 with hlt | heq | hgt
      · have hnot1 : ¬ k.rev.1 < k.rev.rev.1 := by rw [Fin.rev_rev]; omega
        simp only [dG, dPoly, ite_eq_left hlt, ite_eq_right hnot1, Fin.rev_rev]
      · have hkeq : k.rev = k := Fin.ext heq.symm
        simp only [dG, dPoly, hkeq, lt_irrefl, ↓reduceIte, Matrix.transpose_smul, hS_symm.eq]
      · have hnot1 : ¬ k.1 < k.rev.1 := by omega
        have hlt' : k.rev.1 < k.rev.rev.1 := by rw [Fin.rev_rev]; exact hgt
        simp only [dG, dPoly, ite_eq_right hnot1, ite_eq_left hgt, ite_eq_left hlt',
          Matrix.transpose_transpose]
    have hdG_ball : dG.InUnitBall := by
      refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
      · have hhalf_bound : ∀ k' : Fin (d + 1),
            ‖(1 / 2 : ℂ) • (a₀ k' • S + a₁ k' • R)‖ ≤ 1 := fun k' ↦ by
          rw [norm_smul, Complex.norm_div, norm_one, Complex.norm_ofNat]
          have h1 : ‖a₀ k' • S‖ ≤ 1 := by rw [norm_smul, norm_csign, one_mul]; exact hS_norm
          have h2 : ‖a₁ k' • R‖ ≤ 1 := by rw [norm_smul, norm_csign, one_mul]; exact hR_norm
          linarith [norm_add_le (a₀ k' • S) (a₁ k' • R)]
        dsimp only [dG, dPoly]
        split_ifs
        · exact hhalf_bound k
        · exact (l2OpNorm_transpose_le _).trans (hhalf_bound k.rev)
        · rw [norm_smul, norm_csign, one_mul]; exact hS_norm
      · dsimp only [dG]; rw [norm_smul, norm_csign, one_mul]; exact hS_norm
    let rPoly : ℝ := ∑ k : Fin (d + 1),
      (if k.1 = k.rev.1 then (1 / 2 : ℝ) else 1 / 4) *
        (‖lam ^ k.1 + lam ^ k.rev.1‖ + c * ‖lam ^ k.1 - lam ^ k.rev.1‖)
    have hrPoly_nonneg : 0 ≤ rPoly := Finset.sum_nonneg fun k _ ↦
      mul_nonneg (by split_ifs <;> norm_num)
        (add_nonneg (norm_nonneg _) (mul_nonneg hc_nonneg (norm_nonneg _)))
    have hpoly_val : ∑ k : Fin (d + 1), lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ =
        (rPoly : ℂ) := by
      have hplain : ∀ u v : ℂ, ⟪y, ((1 / 2 : ℂ) • (u • S + v • R)).toEuclideanLin x⟫_ℂ =
          (1 / 2 : ℂ) * (u + v * (c : ℂ)) := fun u v ↦ by
        simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
          inner_smul_right, inner_add_right, hS_yx, hR_yx, mul_one]
      have htrans : ∀ u v : ℂ, ⟪y, (((1 / 2 : ℂ) • (u • S + v • R))ᵀ).toEuclideanLin x⟫_ℂ =
          (1 / 2 : ℂ) * (u - v * (c : ℂ)) := fun u v ↦ by
        have hT : (((1 / 2 : ℂ) • (u • S + v • R))ᵀ) = (1 / 2 : ℂ) • (u • S + (-v) • R) := by
          rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_smul,
            Matrix.transpose_smul, hS_symm.eq, hR_skew, smul_neg, neg_smul]
        rw [hT, hplain]; ring
      have hrev_sum : ∑ k : Fin (d + 1), lam ^ k.rev.1 * ⟪y, (dG.dPoly k.rev).toEuclideanLin x⟫_ℂ =
          ∑ k : Fin (d + 1), lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ :=
        Equiv.sum_comp Fin.revPerm (fun k ↦ lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ)
      have hterm : ∀ k : Fin (d + 1),
          lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ +
            lam ^ k.rev.1 * ⟪y, (dG.dPoly k.rev).toEuclideanLin x⟫_ℂ =
            (2 : ℂ) * ((if k.1 = k.rev.1 then (1 / 2 : ℝ) else 1 / 4 : ℝ) : ℂ) *
              ((‖lam ^ k.1 + lam ^ k.rev.1‖ + c * ‖lam ^ k.1 - lam ^ k.rev.1‖ : ℝ) : ℂ) := by
        intro k
        rcases lt_trichotomy k.1 k.rev.1 with hlt | heq | hgt
        · have hne : k.1 ≠ k.rev.1 := hlt.ne
          have hnot1 : ¬ k.rev.1 < k.rev.rev.1 := by rw [Fin.rev_rev]; omega
          simp only [dG, dPoly, ite_eq_left hlt, ite_eq_right hnot1,
            ite_eq_right hne, Fin.rev_rev, hplain, htrans]
          have h1 : (lam ^ k.1 + lam ^ k.rev.1) * a₀ k = (‖lam ^ k.1 + lam ^ k.rev.1‖ : ℂ) :=
            self_mul_csign _
          have h2 : (lam ^ k.1 - lam ^ k.rev.1) * a₁ k = (‖lam ^ k.1 - lam ^ k.rev.1‖ : ℂ) :=
            self_mul_csign _
          calc lam ^ k.1 * ((1 / 2 : ℂ) * (a₀ k + a₁ k * (c : ℂ))) +
                lam ^ k.rev.1 * ((1 / 2 : ℂ) * (a₀ k - a₁ k * (c : ℂ)))
              = (1 / 2 : ℂ) * ((lam ^ k.1 + lam ^ k.rev.1) * a₀ k +
                  (c : ℂ) * ((lam ^ k.1 - lam ^ k.rev.1) * a₁ k)) := by ring
            _ = (1 / 2 : ℂ) * ((‖lam ^ k.1 + lam ^ k.rev.1‖ : ℂ) +
                  (c : ℂ) * (‖lam ^ k.1 - lam ^ k.rev.1‖ : ℂ)) := by rw [h1, h2]
            _ = _ := by push_cast; ring
        · have hkeq : k.rev = k := Fin.ext heq.symm
          simp only [dG, dPoly, hkeq, lt_irrefl, ↓reduceIte, map_smul, LinearMap.smul_apply,
            inner_smul_right, hS_yx, mul_one, sub_self, norm_zero, mul_zero, add_zero]
          have h1 : (lam ^ k.1 + lam ^ k.1) * a₀ k = (‖lam ^ k.1 + lam ^ k.1‖ : ℂ) := by
            have hsum : lam ^ k.1 + lam ^ k.rev.1 = lam ^ k.1 + lam ^ k.1 := by rw [hkeq]
            change (lam ^ k.1 + lam ^ k.1) * csign (lam ^ k.1 + lam ^ k.rev.1) = _
            rw [hsum]; exact self_mul_csign _
          calc lam ^ k.1 * a₀ k + lam ^ k.1 * a₀ k
              = (lam ^ k.1 + lam ^ k.1) * a₀ k := by ring
            _ = (‖lam ^ k.1 + lam ^ k.1‖ : ℂ) := h1
            _ = _ := by push_cast; ring
        · have hne : k.1 ≠ k.rev.1 := hgt.ne'
          have hnot1 : ¬ k.1 < k.rev.1 := by omega
          have hlt' : k.rev.1 < k.rev.rev.1 := by rw [Fin.rev_rev]; exact hgt
          simp only [dG, dPoly, ite_eq_right hnot1, ite_eq_left hgt, ite_eq_left hlt',
            ite_eq_right hne, hplain, htrans]
          have h1 : (lam ^ k.rev.1 + lam ^ k.1) * a₀ k.rev =
              (‖lam ^ k.1 + lam ^ k.rev.1‖ : ℂ) := by
            change (lam ^ k.rev.1 + lam ^ k.1) * csign (lam ^ k.rev.1 + lam ^ k.rev.rev.1) = _
            rw [Fin.rev_rev, self_mul_csign, add_comm (lam ^ k.rev.1)]
          have h2 : (lam ^ k.rev.1 - lam ^ k.1) * a₁ k.rev =
              (‖lam ^ k.1 - lam ^ k.rev.1‖ : ℂ) := by
            change (lam ^ k.rev.1 - lam ^ k.1) * csign (lam ^ k.rev.1 - lam ^ k.rev.rev.1) = _
            rw [Fin.rev_rev, self_mul_csign, norm_sub_rev]
          calc lam ^ k.1 * ((1 / 2 : ℂ) * (a₀ k.rev - a₁ k.rev * (c : ℂ))) +
                lam ^ k.rev.1 * ((1 / 2 : ℂ) * (a₀ k.rev + a₁ k.rev * (c : ℂ)))
              = (1 / 2 : ℂ) * ((lam ^ k.rev.1 + lam ^ k.1) * a₀ k.rev +
                  (c : ℂ) * ((lam ^ k.rev.1 - lam ^ k.1) * a₁ k.rev)) := by ring
            _ = (1 / 2 : ℂ) * ((‖lam ^ k.1 + lam ^ k.rev.1‖ : ℂ) +
                  (c : ℂ) * (‖lam ^ k.1 - lam ^ k.rev.1‖ : ℂ)) := by rw [h1, h2]
            _ = _ := by push_cast; ring
      have h2sum : (2 : ℂ) * ∑ k : Fin (d + 1), lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ =
          (2 : ℂ) * (rPoly : ℂ) := by
        rw [two_mul]
        conv_lhs => rhs; rw [← hrev_sum]
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ ↦ hterm k]
        simp only [rPoly, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
      exact mul_left_cancel₀ two_ne_zero h2sum
    have hrat_val : ∑ j : Fin m, G.weight j lam * ⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ =
        ((∑ j : Fin m, ‖G.weight j lam‖ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [dG, map_smul, LinearMap.smul_apply, inner_smul_right, hS_yx, mul_one,
        self_mul_csign]
    have hnorm_ge : (1 / 2 : ℝ) * palB1 d m G lam c ≤
        ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖ := by
      have hev_real : ⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ =
          ((rPoly + ∑ j : Fin m, ‖G.weight j lam‖ : ℝ) : ℂ) := by
        rw [inner_evalAt_eq, hpoly_val, hrat_val, Complex.ofReal_add]
      have hval_nonneg : 0 ≤ rPoly + ∑ j : Fin m, ‖G.weight j lam‖ :=
        add_nonneg hrPoly_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      rw [hev_real, Complex.norm_real, Real.norm_of_nonneg hval_nonneg, palB1_def]
      have hpoly_le : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ k : Fin (d + 1),
          (‖lam ^ k.1 + lam ^ k.rev.1‖ + c * ‖lam ^ k.1 - lam ^ k.rev.1‖)) ≤ rPoly := by
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
          (by split_ifs <;> norm_num)
          (add_nonneg (norm_nonneg _) (mul_nonneg hc_nonneg (norm_nonneg _)))
      have hrat_le : (1 / 2 : ℝ) * ∑ j : Fin m, ‖G.weight j lam‖ ≤
          ∑ j : Fin m, ‖G.weight j lam‖ := by
        linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin m)))
          fun j _ ↦ norm_nonneg (G.weight j lam)]
      linarith
    have hle_sup : ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖ ≤
        sSup {r : ℝ | ∃ dG' ∈ tPalSet d m n, dG'.InUnitBall ∧
          r = ‖⟪y, (dG'.evalAt G lam).toEuclideanLin x⟫_ℂ‖} :=
      le_csSup (scond_set_nonempty_bddAbove tPalSet_isRealSubspace.zero_mem G lam hx1 hy1).2
        ⟨dG, hdG_pal, hdG_ball, rfl⟩
    calc (1 / 2 : ℝ) * (palB1 d m G lam c / denom)
        = ((1 / 2 : ℝ) * palB1 d m G lam c) / denom := by ring
      _ ≤ ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖ / denom :=
          div_le_div_of_nonneg_right hnorm_ge hdenom.le
      _ ≤ _ := div_le_div_of_nonneg_right hle_sup hdenom.le
  · refine div_le_div_of_nonneg_right ?_ hdenom.le
    refine Real.sSup_le ?_ (palB1_nonneg G lam hc_nonneg)
    rintro _ ⟨dG, hdG_pal, hdG_ball, rfl⟩
    rw [inner_evalAt_eq]
    let S : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ := fun k ↦
      (1 / 2 : ℂ) • (dG.dPoly k + (dG.dPoly k)ᵀ)
    let R : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ := fun k ↦
      (1 / 2 : ℂ) • (dG.dPoly k - (dG.dPoly k)ᵀ)
    have hS_rev : ∀ k : Fin (d + 1), S k.rev = S k := fun k ↦ by
      simp [S, hdG_pal.1 k, hdG_pal.1 k.rev, Fin.rev_rev, add_comm]
    have hR_rev : ∀ k : Fin (d + 1), R k.rev = -R k := fun k ↦ by
      simp only [R, hdG_pal.1 k, hdG_pal.1 k.rev, Fin.rev_rev, ← smul_neg]
      congr 1; abel
    have hS_norm : ∀ k : Fin (d + 1), ‖S k‖ ≤ 1 := fun k ↦ by
      dsimp only [S]
      rw [norm_smul, Complex.norm_div, norm_one, Complex.norm_ofNat]
      have h1 : ‖dG.dPoly k + (dG.dPoly k)ᵀ‖ ≤ 2 := by
        linarith [norm_add_le (dG.dPoly k) (dG.dPoly k)ᵀ,
          l2OpNorm_transpose_le (dG.dPoly k), hdG_ball.1 k]
      linarith
    have hR_skew : ∀ k : Fin (d + 1), IsSkewSymm (R k) := fun k ↦ by
      dsimp only [R]
      rw [isSkewSymm_def, Matrix.transpose_smul, Matrix.transpose_sub,
        Matrix.transpose_transpose, ← smul_neg]
      congr 1; abel
    have hR_norm : ∀ k : Fin (d + 1), ‖R k‖ ≤ 1 := fun k ↦ by
      dsimp only [R]
      rw [norm_smul, Complex.norm_div, norm_one, Complex.norm_ofNat]
      have h1 : ‖dG.dPoly k - (dG.dPoly k)ᵀ‖ ≤ 2 := by
        linarith [norm_sub_le (dG.dPoly k) (dG.dPoly k)ᵀ,
          l2OpNorm_transpose_le (dG.dPoly k), hdG_ball.1 k]
      linarith
    have hpoly_fold :
        ∑ k : Fin (d + 1), lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ =
          (1 / 2 : ℂ) * ∑ k : Fin (d + 1),
            ((lam ^ k.1 + lam ^ k.rev.1) * ⟪y, (S k).toEuclideanLin x⟫_ℂ +
              (lam ^ k.1 - lam ^ k.rev.1) * ⟪y, (R k).toEuclideanLin x⟫_ℂ) := by
      have hdecomp : ∀ k : Fin (d + 1), dG.dPoly k = S k + R k := fun k ↦ by
        simp only [S, R, ← smul_add]
        have hid : dG.dPoly k + (dG.dPoly k)ᵀ + (dG.dPoly k - (dG.dPoly k)ᵀ) =
            (2 : ℂ) • dG.dPoly k := by
          rw [two_smul]; abel
        rw [hid, smul_smul]; norm_num
      have h2 : (2 : ℂ) * ∑ k : Fin (d + 1), lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ =
          ∑ k : Fin (d + 1),
            ((lam ^ k.1 + lam ^ k.rev.1) * ⟪y, (S k).toEuclideanLin x⟫_ℂ +
              (lam ^ k.1 - lam ^ k.rev.1) * ⟪y, (R k).toEuclideanLin x⟫_ℂ) := by
        have hrev_sum :
            ∑ k : Fin (d + 1), lam ^ k.rev.1 * ⟪y, (dG.dPoly k.rev).toEuclideanLin x⟫_ℂ =
              ∑ k : Fin (d + 1), lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ :=
          Equiv.sum_comp Fin.revPerm (fun k : Fin (d + 1) ↦
            lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ)
        rw [two_mul]
        conv_lhs => rhs; rw [← hrev_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hdecomp k, hdecomp k.rev, hS_rev k, hR_rev k]
        simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
          inner_add_right, inner_neg_right]
        ring
      calc ∑ k : Fin (d + 1), lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ
          = (1 / 2 : ℂ) * ((2 : ℂ) *
              ∑ k : Fin (d + 1), lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ) := by ring
        _ = _ := by rw [h2]
    have hpoly_bound : ‖∑ k : Fin (d + 1), lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ‖ ≤
        (1 / 2 : ℝ) * ∑ k : Fin (d + 1),
          (‖lam ^ k.1 + lam ^ k.rev.1‖ + c * ‖lam ^ k.1 - lam ^ k.rev.1‖) := by
      rw [hpoly_fold, norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      have hS_inner : ‖⟪y, (S k).toEuclideanLin x⟫_ℂ‖ ≤ 1 := by
        have hcs := norm_inner_le_norm (𝕜 := ℂ) y ((S k).toEuclideanLin x)
        have hop := Matrix.l2_opNorm_mulVec (S k) x
        change ‖(S k).toEuclideanLin x‖ ≤ ‖S k‖ * ‖x‖ at hop
        rw [hy1, one_mul] at hcs
        rw [hx1, mul_one] at hop
        exact hcs.trans (hop.trans (hS_norm k))
      have hS_term : ‖(lam ^ k.1 + lam ^ k.rev.1) * ⟪y, (S k).toEuclideanLin x⟫_ℂ‖ ≤
          ‖lam ^ k.1 + lam ^ k.rev.1‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) hS_inner
      have hR_inner : ‖⟪y, (R k).toEuclideanLin x⟫_ℂ‖ ≤ c := by
        have h := (mem_structuredBilinearImage_skewSymm_iff hx1 hy1 _).mp
          ⟨R k, hR_skew k, hR_norm k, rfl⟩
        rwa [inner_conjVec_symm y x] at h
      have hR_term : ‖(lam ^ k.1 - lam ^ k.rev.1) * ⟪y, (R k).toEuclideanLin x⟫_ℂ‖ ≤
          c * ‖lam ^ k.1 - lam ^ k.rev.1‖ := by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hR_inner (norm_nonneg _)
      exact (norm_add_le _ _).trans (add_le_add hS_term hR_term)
    have hrat_bound : ‖∑ j : Fin m, G.weight j lam * ⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ‖ ≤
        ∑ j : Fin m, ‖G.weight j lam‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul]
      have hrat_inner : ‖⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ‖ ≤ 1 := by
        have hcs := norm_inner_le_norm (𝕜 := ℂ) y ((dG.dRat j).toEuclideanLin x)
        have hop := Matrix.l2_opNorm_mulVec (dG.dRat j) x
        change ‖(dG.dRat j).toEuclideanLin x‖ ≤ ‖dG.dRat j‖ * ‖x‖ at hop
        rw [hy1, one_mul] at hcs
        rw [hx1, mul_one] at hop
        exact hcs.trans (hop.trans (hdG_ball.2 j))
      exact mul_le_of_le_one_right (norm_nonneg _) hrat_inner
    rw [palB1_def]
    exact (norm_add_le _ _).trans (add_le_add hpoly_bound hrat_bound)

end PalindromicUtilities

end Papers.arxiv_2509_21101
