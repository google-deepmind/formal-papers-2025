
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
# $T$-Alternating ($T$-Even and $T$-Odd) Structured Condition Numbers

This module formalizes Section 3.3 of Kalita, Prajapati, and Sharma (*On structured condition
number of rational matrix functions*, `arXiv:2509.21101`):

1. **Theorem 3.8**: exact formula
   $\kappa^{\mathrm{even}_T}(\lambda, G) = \beta \cdot \kappa(\lambda, G)$ (`scond_tEven_eq`),
   split-parity numerator identity (`tEvenNum_eq_odd`, `tEvenNum_eq_even`), and equality
   characterizations for $\lambda \neq 0$ (`scond_tEven_eq_ucond_iff`) and $\lambda = 0$
   (`scond_tEven_zero_eq_ucond_iff`).
2. **Theorem 3.9**: exact formula
   $\kappa^{\mathrm{odd}_T}(\lambda, G) = \gamma \cdot \kappa(\lambda, G)$ (`scond_tOdd_eq`),
   split-parity numerator identity (`tOddNum_eq_odd`, `tOddNum_eq_even`), and equality
   characterization $\kappa^{\mathrm{odd}_T}(\lambda, G) = \kappa(\lambda, G) \iff x^T y = 0$
   (`scond_tOdd_eq_ucond_iff`).

## Source correspondence

- Theorem 3.8: `tEvenNum`, `scond_tEven_eq`, `scond_tEven_eq_ucond_iff`,
  `scond_tEven_zero_eq_ucond_iff`.
- Theorem 3.9: `tOddNum`, `scond_tOdd_eq`, `scond_tOdd_eq_ucond_iff`.
-/

public section

namespace Papers.arxiv_2509_21101

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace
open Complex

/-! ### Section 3.3: $T$-Even and $T$-Odd Structures (Theorems 3.8 and 3.9) -/

section TAlternating

variable {d m n : ℕ}

/-- Numerator of the $T$-even scaling factor $\beta$ in Theorem 3.8:
$\sum_{k \text{ even}} |\lambda|^k + c \sum_{k \text{ odd}} |\lambda|^k +
\sum_{j \in X_e} |w_j(\lambda)| + c \sum_{j \in X_o} |w_j(\lambda)|$. -/
@[expose] noncomputable def tEvenNum (d m : ℕ) (isEven : Fin m → Bool)
    (G : RationalMatrixFunction d m n) (lam : ℂ) (c : ℝ) : ℝ :=
  (∑ k : Fin (d + 1), (if Even k.1 then 1 else c) * ‖lam‖ ^ k.1) +
    ∑ j : Fin m, (if isEven j then 1 else c) * ‖G.weight j lam‖

/-- Definitional expansion of `tEvenNum`. -/
theorem tEvenNum_def (d m : ℕ) (isEven : Fin m → Bool)
    (G : RationalMatrixFunction d m n) (lam : ℂ) (c : ℝ) :
    tEvenNum d m isEven G lam c =
      (∑ k : Fin (d + 1), (if Even k.1 then 1 else c) * ‖lam‖ ^ k.1) +
        ∑ j : Fin m, (if isEven j then 1 else c) * ‖G.weight j lam‖ := rfl

/-- Numerator of the $T$-odd scaling factor $\gamma$ in Theorem 3.9:
$c \sum_{k \text{ even}} |\lambda|^k + \sum_{k \text{ odd}} |\lambda|^k +
c \sum_{j \in X_e} |w_j(\lambda)| + \sum_{j \in X_o} |w_j(\lambda)|$. -/
@[expose] noncomputable def tOddNum (d m : ℕ) (isEven : Fin m → Bool)
    (G : RationalMatrixFunction d m n) (lam : ℂ) (c : ℝ) : ℝ :=
  (∑ k : Fin (d + 1), (if Even k.1 then c else 1) * ‖lam‖ ^ k.1) +
    ∑ j : Fin m, (if isEven j then c else 1) * ‖G.weight j lam‖

/-- Definitional expansion of `tOddNum`. -/
theorem tOddNum_def (d m : ℕ) (isEven : Fin m → Bool)
    (G : RationalMatrixFunction d m n) (lam : ℂ) (c : ℝ) :
    tOddNum d m isEven G lam c =
      (∑ k : Fin (d + 1), (if Even k.1 then c else 1) * ‖lam‖ ^ k.1) +
        ∑ j : Fin m, (if isEven j then c else 1) * ‖G.weight j lam‖ := rfl

private theorem sum_fin_cast {a b : ℕ} (h : a = b) (f : ℕ → ℝ) :
    (∑ k : Fin a, f k.1) = ∑ k : Fin b, f k.1 := by
  subst h; rfl

/-- Split-parity form of `tEvenNum` for odd degree $d = 2q + 1$. -/
theorem tEvenNum_eq_odd (q m : ℕ) (isEven : Fin m → Bool)
    (G : RationalMatrixFunction (2 * q + 1) m n) (lam : ℂ) (c : ℝ) :
    tEvenNum (2 * q + 1) m isEven G lam c =
      (∑ k : Fin (q + 1), (‖lam‖ ^ (2 * k.1) + c * ‖lam‖ ^ (2 * k.1 + 1))) +
        ∑ j : Fin m, (if isEven j then 1 else c) * ‖G.weight j lam‖ := by
  rw [tEvenNum_def]
  congr 1
  clear G
  induction q with
  | zero =>
    rw [Fin.sum_univ_two, Fin.sum_univ_one]
    simp
  | succ q ih =>
    have hpenult : (2 * (q + 1) : ℕ) = 2 * q + 2 := by ring
    have hlast : (2 * (q + 1) + 1 : ℕ) = 2 * q + 3 := by ring
    have hev : Even (2 * q + 2) := ⟨q + 1, by ring⟩
    have hodd : ¬ Even (2 * q + 3) := by
      rintro ⟨r, hr⟩; omega
    conv_lhs =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, hpenult, hlast, hev, hodd, ↓reduceIte, one_mul]
    have h2 : 2 * (q + 1) = 2 * q + 1 + 1 := by omega
    rw [sum_fin_cast h2 (fun k ↦ (if Even k then 1 else c) * ‖lam‖ ^ k), ih]
    conv_rhs =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
    ring

/-- Split-parity form of `tEvenNum` for even degree $d = 2q$. -/
theorem tEvenNum_eq_even (q m : ℕ) (isEven : Fin m → Bool)
    (G : RationalMatrixFunction (2 * q) m n) (lam : ℂ) (c : ℝ) :
    tEvenNum (2 * q) m isEven G lam c =
      1 + (∑ k : Fin q, (‖lam‖ ^ (2 * (k.1 + 1)) + c * ‖lam‖ ^ (2 * (k.1 + 1) - 1))) +
        ∑ j : Fin m, (if isEven j then 1 else c) * ‖G.weight j lam‖ := by
  rw [tEvenNum_def]
  congr 1
  clear G
  induction q with
  | zero =>
    rw [Fin.sum_univ_one]
    simp
  | succ q ih =>
    have hev : Even (2 * (q + 1)) := ⟨q + 1, by ring⟩
    have hodd : ¬ Even (2 * q + 1) := by
      rintro ⟨r, hr⟩; omega
    have h2 : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
    have hsum_step :
        ∑ k : Fin (2 * (q + 1) + 1), (if Even k.1 then 1 else c) * ‖lam‖ ^ k.1 =
          (∑ k : Fin (2 * q + 1), (if Even k.1 then 1 else c) * ‖lam‖ ^ k.1) +
            c * ‖lam‖ ^ (2 * q + 1) + 1 * ‖lam‖ ^ (2 * (q + 1)) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, hev, ↓reduceIte]
      rw [sum_fin_cast h2 (fun k ↦ (if Even k then 1 else c) * ‖lam‖ ^ k),
        Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, hodd, ↓reduceIte]
    rw [hsum_step, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, one_mul]
    have hsub : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
    rw [hsub]
    ring

/-- Split-parity form of `tOddNum` for odd degree $d = 2q + 1$. -/
theorem tOddNum_eq_odd (q m : ℕ) (isEven : Fin m → Bool)
    (G : RationalMatrixFunction (2 * q + 1) m n) (lam : ℂ) (c : ℝ) :
    tOddNum (2 * q + 1) m isEven G lam c =
      (∑ k : Fin (q + 1), (c * ‖lam‖ ^ (2 * k.1) + ‖lam‖ ^ (2 * k.1 + 1))) +
        ∑ j : Fin m, (if isEven j then c else 1) * ‖G.weight j lam‖ := by
  rw [tOddNum_def]
  congr 1
  clear G
  induction q with
  | zero =>
    rw [Fin.sum_univ_two, Fin.sum_univ_one]
    simp
  | succ q ih =>
    have hpenult : (2 * (q + 1) : ℕ) = 2 * q + 2 := by ring
    have hlast : (2 * (q + 1) + 1 : ℕ) = 2 * q + 3 := by ring
    have hev : Even (2 * q + 2) := ⟨q + 1, by ring⟩
    have hodd : ¬ Even (2 * q + 3) := by
      rintro ⟨r, hr⟩; omega
    conv_lhs =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, hpenult, hlast, hev, hodd, ↓reduceIte, one_mul]
    have h2 : 2 * (q + 1) = 2 * q + 1 + 1 := by omega
    rw [sum_fin_cast h2 (fun k ↦ (if Even k then c else 1) * ‖lam‖ ^ k), ih]
    conv_rhs =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
    ring

/-- Split-parity form of `tOddNum` for even degree $d = 2q$. -/
theorem tOddNum_eq_even (q m : ℕ) (isEven : Fin m → Bool)
    (G : RationalMatrixFunction (2 * q) m n) (lam : ℂ) (c : ℝ) :
    tOddNum (2 * q) m isEven G lam c =
      c + (∑ k : Fin q, (c * ‖lam‖ ^ (2 * (k.1 + 1)) + ‖lam‖ ^ (2 * (k.1 + 1) - 1))) +
        ∑ j : Fin m, (if isEven j then c else 1) * ‖G.weight j lam‖ := by
  rw [tOddNum_def]
  congr 1
  clear G
  induction q with
  | zero =>
    rw [Fin.sum_univ_one]
    simp
  | succ q ih =>
    have hev : Even (2 * (q + 1)) := ⟨q + 1, by ring⟩
    have hodd : ¬ Even (2 * q + 1) := by
      rintro ⟨r, hr⟩; omega
    have h2 : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
    have hsum_step :
        ∑ k : Fin (2 * (q + 1) + 1), (if Even k.1 then c else 1) * ‖lam‖ ^ k.1 =
          (∑ k : Fin (2 * q + 1), (if Even k.1 then c else 1) * ‖lam‖ ^ k.1) +
            1 * ‖lam‖ ^ (2 * q + 1) + c * ‖lam‖ ^ (2 * (q + 1)) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, hev, ↓reduceIte]
      rw [sum_fin_cast h2 (fun k ↦ (if Even k then c else 1) * ‖lam‖ ^ k),
        Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, hodd, ↓reduceIte]
    rw [hsum_step, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, one_mul]
    have hsub : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
    rw [hsub]
    ring

private theorem inner_conjVec_eq_zero_of_sqrt_eq_one {n : ℕ}
    {x y : EuclideanSpace ℂ (Fin n)} (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1)
    (hc1 : Real.sqrt (1 - ‖⟪conjVec x, y⟫_ℂ‖ ^ 2) = 1) :
    ⟪conjVec x, y⟫_ℂ = 0 := by
  have hsub1 : 1 - ‖⟪conjVec x, y⟫_ℂ‖ ^ 2 = 1 := by
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) hc1
    have hnonneg : 0 ≤ 1 - ‖⟪conjVec x, y⟫_ℂ‖ ^ 2 := by
      have hcs := norm_inner_le_norm (𝕜 := ℂ) (conjVec x) y
      rw [norm_conjVec, hx1, hy1, mul_one] at hcs
      nlinarith [norm_nonneg ⟪conjVec x, y⟫_ℂ]
    rw [Real.sq_sqrt hnonneg, one_pow] at hsq
    exact hsq
  have hnorm0 : ‖⟪conjVec x, y⟫_ℂ‖ = 0 := by nlinarith [norm_nonneg ⟪conjVec x, y⟫_ℂ]
  exact norm_eq_zero.mp hnorm0

/-- **Theorem 3.8** (Section 3.3): For a $T$-even RMF $G$ and normalized
eigentriplet $(\lambda, x, y)$ at a simple eigenvalue $\lambda$,
$\kappa^{\mathrm{even}_T}(\lambda, G) = \beta \cdot \kappa(\lambda, G)$. -/
theorem scond_tEven_eq (G : RationalMatrixFunction d m n) (isEven : Fin m → Bool)
    {lam : ℂ} (hsimple : G.IsSimpleEigenvalue lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y) :
    scond (tEvenSet d m n isEven) G lam x y =
      (tEvenNum d m isEven G lam (Real.sqrt (1 - ‖⟪conjVec x, y⟫_ℂ‖ ^ 2)) /
        unstrWeightSum G lam) * ucond G lam x y := by
  have ⟨_, hx1, hy1, _, _⟩ := htrip
  let c : ℝ := Real.sqrt (1 - ‖⟪conjVec x, y⟫_ℂ‖ ^ 2)
  have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
  have hc_symm : Real.sqrt (1 - ‖⟪conjVec y, x⟫_ℂ‖ ^ 2) = c := by
    rw [inner_conjVec_symm y x]
  have hunstr_ne : unstrWeightSum G lam ≠ 0 := (unstrWeightSum_pos G lam).ne'
  rw [ucond_eq G hsimple htrip,
    scond_eq_scondVar (tEvenSet_isRealSubspace isEven).toIsRealCone G hsimple htrip,
    scondVar_def, div_mul_div_cancel₀ hunstr_ne]
  congr 1
  have ⟨hne, hbdd⟩ :=
    scond_set_nonempty_bddAbove (tEvenSet_isRealSubspace isEven).zero_mem G lam hx1 hy1
  refine le_antisymm (csSup_le hne ?_) (le_csSup hbdd ?_)
  · rintro r ⟨dG, hdGS, hdGball, rfl⟩
    have hpoly_k (k : Fin (d + 1)) :
        ‖⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ‖ ≤ if Even k.1 then 1 else c := by
      split_ifs with hev
      · have hcs := norm_inner_le_norm (𝕜 := ℂ) y ((dG.dPoly k).toEuclideanLin x)
        have hop := Matrix.l2_opNorm_mulVec (dG.dPoly k) x
        change ‖(dG.dPoly k).toEuclideanLin x‖ ≤ ‖dG.dPoly k‖ * ‖x‖ at hop
        rw [hy1, one_mul] at hcs
        rw [hx1, mul_one] at hop
        exact hcs.trans (hop.trans (hdGball.1 k))
      · have hsk : IsSkewSymm (dG.dPoly k) := by
          have hk := hdGS.1 k
          have hneg : ((-1 : ℂ) ^ k.1) = -1 := Odd.neg_one_pow (Nat.not_even_iff_odd.mp hev)
          rw [hneg, neg_one_smul] at hk
          exact hk
        rw [← hc_symm, ← mem_structuredBilinearImage_skewSymm_iff hx1 hy1]
        exact ⟨dG.dPoly k, hsk, hdGball.1 k, rfl⟩
    have hrat_j (j : Fin m) :
        ‖⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ‖ ≤ if isEven j then 1 else c := by
      have hrj := hdGS.2 j
      split_ifs at hrj ⊢
      · have hcs := norm_inner_le_norm (𝕜 := ℂ) y ((dG.dRat j).toEuclideanLin x)
        have hop := Matrix.l2_opNorm_mulVec (dG.dRat j) x
        change ‖(dG.dRat j).toEuclideanLin x‖ ≤ ‖dG.dRat j‖ * ‖x‖ at hop
        rw [hy1, one_mul] at hcs
        rw [hx1, mul_one] at hop
        exact hcs.trans (hop.trans (hdGball.2 j))
      · rw [← hc_symm, ← mem_structuredBilinearImage_skewSymm_iff hx1 hy1]
        exact ⟨dG.dRat j, hrj, hdGball.2 j, rfl⟩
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
    calc ‖(∑ k : Fin (d + 1), ⟪y, (lam ^ k.1) • (dG.dPoly k).toEuclideanLin x⟫_ℂ) +
            (∑ j : Fin m, ⟪y, G.weight j lam • (dG.dRat j).toEuclideanLin x⟫_ℂ)‖
        ≤ ‖∑ k : Fin (d + 1), ⟪y, (lam ^ k.1) • (dG.dPoly k).toEuclideanLin x⟫_ℂ‖ +
            ‖∑ j : Fin m, ⟪y, G.weight j lam • (dG.dRat j).toEuclideanLin x⟫_ℂ‖ :=
          norm_add_le _ _
      _ ≤ (∑ k : Fin (d + 1), ‖⟪y, (lam ^ k.1) • (dG.dPoly k).toEuclideanLin x⟫_ℂ‖) +
            (∑ j : Fin m, ‖⟪y, G.weight j lam • (dG.dRat j).toEuclideanLin x⟫_ℂ‖) :=
          add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
      _ ≤ tEvenNum d m isEven G lam c := by
          rw [tEvenNum_def]
          refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) (Finset.sum_le_sum fun j _ ↦ ?_)
          · rw [inner_smul_right, norm_mul, norm_pow]
            exact (mul_le_mul_of_nonneg_left (hpoly_k k)
              (pow_nonneg (norm_nonneg lam) _)).trans_eq (mul_comm _ _)
          · rw [inner_smul_right, norm_mul]
            exact (mul_le_mul_of_nonneg_left (hrat_j j) (norm_nonneg _)).trans_eq (mul_comm _ _)
  · obtain ⟨S, hS_symm, hS_norm, hSx⟩ := exists_l2OpNorm_le_one_symm_mulVec_eq hx1 hy1
    have hSy : ⟪y, S.toEuclideanLin x⟫_ℂ = 1 := by
      rw [hSx, inner_self_eq_norm_sq_to_K, hy1]; norm_num
    have hc_mem : (c : ℂ) ∈ structuredBilinearImage {A | IsSkewSymm A} x y := by
      rw [mem_structuredBilinearImage_skewSymm_iff hx1 hy1, hc_symm, Complex.norm_real,
        Real.norm_of_nonneg hc_nonneg]
    obtain ⟨R, hR_skew, hR_norm, hRx⟩ := hc_mem
    let dG : PerturbationTuple d m n :=
      ⟨fun k ↦ csign (lam ^ k.1) • (if Even k.1 then S else R),
       fun j ↦ csign (G.weight j lam) • (if isEven j then S else R)⟩
    refine ⟨dG, ⟨fun k ↦ ?_, fun j ↦ ?_⟩, ⟨fun k ↦ ?_, fun j ↦ ?_⟩, ?_⟩
    · dsimp only [dG]
      split_ifs with hev
      · rw [hev.neg_one_pow, one_smul, Matrix.transpose_smul, hS_symm.eq]
      · have hneg : ((-1 : ℂ) ^ k.1) = -1 := Odd.neg_one_pow (Nat.not_even_iff_odd.mp hev)
        rw [hneg, neg_one_smul, Matrix.transpose_smul, hR_skew, smul_neg]
    · dsimp only [dG]
      split_ifs
      · exact hS_symm.smul _
      · exact hR_skew.smul
    · dsimp only [dG]
      split_ifs <;> (rw [norm_smul, norm_csign, one_mul]; first | exact hS_norm | exact hR_norm)
    · dsimp only [dG]
      split_ifs <;> (rw [norm_smul, norm_csign, one_mul]; first | exact hS_norm | exact hR_norm)
    · have heval : (dG.evalAt G lam).toEuclideanLin x =
          (∑ k : Fin (d + 1), (lam ^ k.1 * csign (lam ^ k.1)) •
            (if Even k.1 then S else R).toEuclideanLin x) +
          (∑ j : Fin m, (G.weight j lam * csign (G.weight j lam)) •
            (if isEven j then S else R).toEuclideanLin x) := by
        simp only [PerturbationTuple.evalAt_def, MatrixPolynomial.eval_def, dG, map_add, map_sum,
          map_smul, mul_smul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [heval, inner_add_right, inner_sum (𝕜 := ℂ), inner_sum (𝕜 := ℂ)]
      simp only [inner_smul_right, self_mul_csign, norm_pow]
      have hsum_eq :
          (∑ k : Fin (d + 1), ((‖lam‖ ^ k.1 : ℝ) : ℂ) *
            ⟪y, (if Even k.1 then S else R).toEuclideanLin x⟫_ℂ) +
          (∑ j : Fin m, ((‖G.weight j lam‖ : ℝ) : ℂ) *
            ⟪y, (if isEven j then S else R).toEuclideanLin x⟫_ℂ) =
          ((tEvenNum d m isEven G lam c : ℝ) : ℂ) := by
        rw [tEvenNum_def, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sum]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs
          · rw [hSy, mul_one, Complex.ofReal_mul, Complex.ofReal_one, one_mul]
          · rw [hRx, Complex.ofReal_mul, mul_comm]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs
          · rw [hSy, mul_one, Complex.ofReal_mul, Complex.ofReal_one, one_mul]
          · rw [hRx, Complex.ofReal_mul, mul_comm]
      have ht_nonneg : 0 ≤ tEvenNum d m isEven G lam c := by
        rw [tEvenNum_def]
        refine add_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) (Finset.sum_nonneg fun j _ ↦ ?_)
        · split_ifs <;> positivity
        · split_ifs <;> positivity
      rw [hsum_eq, Complex.norm_real, Real.norm_of_nonneg ht_nonneg]

/-- **Theorem 3.8** (equality characterization, $\lambda \neq 0$): For a $T$-even RMF $G$ of
degree $d \ge 1$ and $\lambda \neq 0$, $\kappa^{\mathrm{even}_T}(\lambda, G) = \kappa(\lambda, G)$
if and only if $x^T y = 0$. -/
theorem scond_tEven_eq_ucond_iff (G : RationalMatrixFunction d m n) (isEven : Fin m → Bool)
    (hd : 1 ≤ d) {lam : ℂ} (hlam : lam ≠ 0)
    (hassump : G.SatisfiesAssumption lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y) :
    scond (tEvenSet d m n isEven) G lam x y = ucond G lam x y ↔ ⟪conjVec x, y⟫_ℂ = 0 := by
  rw [scond_tEven_eq G isEven hassump.1 htrip]
  have hu_pos : 0 < ucond G lam x y := ucond_pos G hassump.1 htrip
  have hunstr_pos : 0 < unstrWeightSum G lam := unstrWeightSum_pos G lam
  let c : ℝ := Real.sqrt (1 - ‖⟪conjVec x, y⟫_ℂ‖ ^ 2)
  have hc_le : c ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg ‖⟪conjVec x, y⟫_ℂ‖]⟩
  constructor
  · intro heq
    have hbeta : tEvenNum d m isEven G lam c / unstrWeightSum G lam = 1 :=
      mul_right_cancel₀ hu_pos.ne' (heq.trans (one_mul _).symm)
    have hnum_eq : tEvenNum d m isEven G lam c = unstrWeightSum G lam :=
      (div_eq_one_iff_eq hunstr_pos.ne').mp hbeta
    have hc1 : c = 1 := by
      by_contra hc_ne
      have hc_lt : c < 1 := lt_of_le_of_ne hc_le hc_ne
      have hstrict : tEvenNum d m isEven G lam c < unstrWeightSum G lam := by
        rw [tEvenNum_def, unstrWeightSum_def]
        refine add_lt_add_of_lt_of_le ?_ (Finset.sum_le_sum fun j _ ↦ ?_)
        · refine Finset.sum_lt_sum (fun k _ ↦ ?_)
            ⟨⟨1, Nat.lt_succ_of_le hd⟩, Finset.mem_univ _, ?_⟩
          · split_ifs
            · rw [one_mul]
            · exact mul_le_of_le_one_left (by positivity) hc_le
          · simp only [Nat.not_even_one, ↓reduceIte, pow_one]
            exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hlam) hc_lt
        · split_ifs
          · rw [one_mul]
          · exact mul_le_of_le_one_left (norm_nonneg _) hc_le
      linarith
    exact inner_conjVec_eq_zero_of_sqrt_eq_one htrip.2.1 htrip.2.2.1 hc1
  · intro horth
    have hc1 : c = 1 := by simp [c, horth]
    have hnum_eq : tEvenNum d m isEven G lam 1 = unstrWeightSum G lam := by
      rw [tEvenNum_def, unstrWeightSum_def]; simp
    change (tEvenNum d m isEven G lam c / unstrWeightSum G lam) * ucond G lam x y = ucond G lam x y
    rw [hc1, hnum_eq, div_self hunstr_pos.ne', one_mul]

/-- **Theorem 3.8** (equality characterization, $\lambda = 0$): For a $T$-even RMF $G$ at
$\lambda = 0$, $\kappa^{\mathrm{even}_T}(0, G) = \kappa(0, G)$ if and only if $x^T y = 0$ or
$X_o = \emptyset$ (`∀ j, isEven j = true`). -/
theorem scond_tEven_zero_eq_ucond_iff (G : RationalMatrixFunction d m n) (isEven : Fin m → Bool)
    (hassump : G.SatisfiesAssumption 0)
    {x y : EuclideanSpace ℂ (Fin n)} (htrip : G.IsEigenTriplet 0 x y) :
    scond (tEvenSet d m n isEven) G 0 x y = ucond G 0 x y ↔
      ⟪conjVec x, y⟫_ℂ = 0 ∨ ∀ j : Fin m, isEven j = true := by
  rw [scond_tEven_eq G isEven hassump.1 htrip]
  have hu_pos : 0 < ucond G 0 x y := ucond_pos G hassump.1 htrip
  have hunstr_pos : 0 < unstrWeightSum G 0 := unstrWeightSum_pos G 0
  let c : ℝ := Real.sqrt (1 - ‖⟪conjVec x, y⟫_ℂ‖ ^ 2)
  have hc_le : c ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg ‖⟪conjVec x, y⟫_ℂ‖]⟩
  have hpoly0 (r : ℝ) :
      (∑ k : Fin (d + 1), (if Even k.1 then 1 else r) * ‖(0 : ℂ)‖ ^ k.1) = 1 := by
    rw [Fin.sum_univ_succ]
    simp
  have hunstr0 : unstrWeightSum G 0 = 1 + ∑ j : Fin m, ‖G.weight j 0‖ := by
    rw [unstrWeightSum_def, Fin.sum_univ_succ]
    simp
  constructor
  · intro heq
    have hbeta : tEvenNum d m isEven G 0 c / unstrWeightSum G 0 = 1 :=
      mul_right_cancel₀ hu_pos.ne' (heq.trans (one_mul _).symm)
    have hnum_eq : tEvenNum d m isEven G 0 c = unstrWeightSum G 0 :=
      (div_eq_one_iff_eq hunstr_pos.ne').mp hbeta
    by_cases hodd_all : ∀ j : Fin m, isEven j = true
    · exact Or.inr hodd_all
    · left
      push Not at hodd_all
      obtain ⟨j₀, hj₀⟩ := hodd_all
      have hj₀_false : isEven j₀ = false := Bool.eq_false_iff.mpr hj₀
      have hc1 : c = 1 := by
        by_contra hc_ne
        have hc_lt : c < 1 := lt_of_le_of_ne hc_le hc_ne
        have hstrict : tEvenNum d m isEven G 0 c < unstrWeightSum G 0 := by
          rw [tEvenNum_def, hpoly0, hunstr0]
          refine add_lt_add_of_le_of_lt le_rfl ?_
          refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
          · split_ifs
            · rw [one_mul]
            · exact mul_le_of_le_one_left (norm_nonneg _) hc_le
          · simp only [hj₀_false, Bool.false_eq_true, ↓reduceIte]
            exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (hassump.2.1 j₀)) hc_lt
        linarith
      exact inner_conjVec_eq_zero_of_sqrt_eq_one htrip.2.1 htrip.2.2.1 hc1
  · rintro (horth | hall)
    · have hc1 : c = 1 := by simp [c, horth]
      have hnum_eq : tEvenNum d m isEven G 0 1 = unstrWeightSum G 0 := by
        rw [tEvenNum_def, unstrWeightSum_def]; simp
      change (tEvenNum d m isEven G 0 c / unstrWeightSum G 0) * ucond G 0 x y = ucond G 0 x y
      rw [hc1, hnum_eq, div_self hunstr_pos.ne', one_mul]
    · have hnum_eq : tEvenNum d m isEven G 0 c = unstrWeightSum G 0 := by
        rw [tEvenNum_def, hpoly0, hunstr0]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by simp [hall j]
      change (tEvenNum d m isEven G 0 c / unstrWeightSum G 0) * ucond G 0 x y = ucond G 0 x y
      rw [hnum_eq, div_self hunstr_pos.ne', one_mul]

/-- **Theorem 3.9** (Section 3.3): For a $T$-odd RMF $G$ and normalized
eigentriplet $(\lambda, x, y)$ at a simple eigenvalue $\lambda$,
$\kappa^{\mathrm{odd}_T}(\lambda, G) = \gamma \cdot \kappa(\lambda, G)$. -/
theorem scond_tOdd_eq (G : RationalMatrixFunction d m n) (isEven : Fin m → Bool)
    {lam : ℂ} (hsimple : G.IsSimpleEigenvalue lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y) :
    scond (tOddSet d m n isEven) G lam x y =
      (tOddNum d m isEven G lam (Real.sqrt (1 - ‖⟪conjVec x, y⟫_ℂ‖ ^ 2)) /
        unstrWeightSum G lam) * ucond G lam x y := by
  have ⟨_, hx1, hy1, _, _⟩ := htrip
  let c : ℝ := Real.sqrt (1 - ‖⟪conjVec x, y⟫_ℂ‖ ^ 2)
  have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
  have hc_symm : Real.sqrt (1 - ‖⟪conjVec y, x⟫_ℂ‖ ^ 2) = c := by
    rw [inner_conjVec_symm y x]
  have hunstr_ne : unstrWeightSum G lam ≠ 0 := (unstrWeightSum_pos G lam).ne'
  rw [ucond_eq G hsimple htrip,
    scond_eq_scondVar (tOddSet_isRealSubspace isEven).toIsRealCone G hsimple htrip,
    scondVar_def, div_mul_div_cancel₀ hunstr_ne]
  congr 1
  have ⟨hne, hbdd⟩ :=
    scond_set_nonempty_bddAbove (tOddSet_isRealSubspace isEven).zero_mem G lam hx1 hy1
  refine le_antisymm (csSup_le hne ?_) (le_csSup hbdd ?_)
  · rintro r ⟨dG, hdGS, hdGball, rfl⟩
    have hpoly_k (k : Fin (d + 1)) :
        ‖⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ‖ ≤ if Even k.1 then c else 1 := by
      split_ifs with hev
      · have hsk : IsSkewSymm (dG.dPoly k) := by
          have hk := hdGS.1 k
          have hpow : ((-1 : ℂ) ^ (k.1 + 1)) = -1 := by
            rw [pow_succ, hev.neg_one_pow]; ring
          rw [hpow, neg_one_smul] at hk
          exact hk
        rw [← hc_symm, ← mem_structuredBilinearImage_skewSymm_iff hx1 hy1]
        exact ⟨dG.dPoly k, hsk, hdGball.1 k, rfl⟩
      · have hcs := norm_inner_le_norm (𝕜 := ℂ) y ((dG.dPoly k).toEuclideanLin x)
        have hop := Matrix.l2_opNorm_mulVec (dG.dPoly k) x
        change ‖(dG.dPoly k).toEuclideanLin x‖ ≤ ‖dG.dPoly k‖ * ‖x‖ at hop
        rw [hy1, one_mul] at hcs
        rw [hx1, mul_one] at hop
        exact hcs.trans (hop.trans (hdGball.1 k))
    have hrat_j (j : Fin m) :
        ‖⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ‖ ≤ if isEven j then c else 1 := by
      have hrj := hdGS.2 j
      split_ifs at hrj ⊢
      · rw [← hc_symm, ← mem_structuredBilinearImage_skewSymm_iff hx1 hy1]
        exact ⟨dG.dRat j, hrj, hdGball.2 j, rfl⟩
      · have hcs := norm_inner_le_norm (𝕜 := ℂ) y ((dG.dRat j).toEuclideanLin x)
        have hop := Matrix.l2_opNorm_mulVec (dG.dRat j) x
        change ‖(dG.dRat j).toEuclideanLin x‖ ≤ ‖dG.dRat j‖ * ‖x‖ at hop
        rw [hy1, one_mul] at hcs
        rw [hx1, mul_one] at hop
        exact hcs.trans (hop.trans (hdGball.2 j))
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
    calc ‖(∑ k : Fin (d + 1), ⟪y, (lam ^ k.1) • (dG.dPoly k).toEuclideanLin x⟫_ℂ) +
            (∑ j : Fin m, ⟪y, G.weight j lam • (dG.dRat j).toEuclideanLin x⟫_ℂ)‖
        ≤ ‖∑ k : Fin (d + 1), ⟪y, (lam ^ k.1) • (dG.dPoly k).toEuclideanLin x⟫_ℂ‖ +
            ‖∑ j : Fin m, ⟪y, G.weight j lam • (dG.dRat j).toEuclideanLin x⟫_ℂ‖ :=
          norm_add_le _ _
      _ ≤ (∑ k : Fin (d + 1), ‖⟪y, (lam ^ k.1) • (dG.dPoly k).toEuclideanLin x⟫_ℂ‖) +
            (∑ j : Fin m, ‖⟪y, G.weight j lam • (dG.dRat j).toEuclideanLin x⟫_ℂ‖) :=
          add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
      _ ≤ tOddNum d m isEven G lam c := by
          rw [tOddNum_def]
          refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) (Finset.sum_le_sum fun j _ ↦ ?_)
          · rw [inner_smul_right, norm_mul, norm_pow]
            exact (mul_le_mul_of_nonneg_left (hpoly_k k)
              (pow_nonneg (norm_nonneg lam) _)).trans_eq (mul_comm _ _)
          · rw [inner_smul_right, norm_mul]
            exact (mul_le_mul_of_nonneg_left (hrat_j j) (norm_nonneg _)).trans_eq (mul_comm _ _)
  · obtain ⟨S, hS_symm, hS_norm, hSx⟩ := exists_l2OpNorm_le_one_symm_mulVec_eq hx1 hy1
    have hSy : ⟪y, S.toEuclideanLin x⟫_ℂ = 1 := by
      rw [hSx, inner_self_eq_norm_sq_to_K, hy1]; norm_num
    have hc_mem : (c : ℂ) ∈ structuredBilinearImage {A | IsSkewSymm A} x y := by
      rw [mem_structuredBilinearImage_skewSymm_iff hx1 hy1, hc_symm, Complex.norm_real,
        Real.norm_of_nonneg hc_nonneg]
    obtain ⟨R, hR_skew, hR_norm, hRx⟩ := hc_mem
    let dG : PerturbationTuple d m n :=
      ⟨fun k ↦ csign (lam ^ k.1) • (if Even k.1 then R else S),
       fun j ↦ csign (G.weight j lam) • (if isEven j then R else S)⟩
    refine ⟨dG, ⟨fun k ↦ ?_, fun j ↦ ?_⟩, ⟨fun k ↦ ?_, fun j ↦ ?_⟩, ?_⟩
    · dsimp only [dG]
      split_ifs with hev
      · have hpow : ((-1 : ℂ) ^ (k.1 + 1)) = -1 := by
          rw [pow_succ, hev.neg_one_pow]; ring
        rw [hpow, neg_one_smul, Matrix.transpose_smul, hR_skew, smul_neg]
      · have hpow : ((-1 : ℂ) ^ (k.1 + 1)) = 1 := by
          rw [pow_succ, Odd.neg_one_pow (Nat.not_even_iff_odd.mp hev)]; ring
        rw [hpow, one_smul, Matrix.transpose_smul, hS_symm.eq]
    · dsimp only [dG]
      split_ifs
      · exact hR_skew.smul
      · exact hS_symm.smul _
    · dsimp only [dG]
      split_ifs <;> (rw [norm_smul, norm_csign, one_mul]; first | exact hR_norm | exact hS_norm)
    · dsimp only [dG]
      split_ifs <;> (rw [norm_smul, norm_csign, one_mul]; first | exact hR_norm | exact hS_norm)
    · have heval : (dG.evalAt G lam).toEuclideanLin x =
          (∑ k : Fin (d + 1), (lam ^ k.1 * csign (lam ^ k.1)) •
            (if Even k.1 then R else S).toEuclideanLin x) +
          (∑ j : Fin m, (G.weight j lam * csign (G.weight j lam)) •
            (if isEven j then R else S).toEuclideanLin x) := by
        simp only [PerturbationTuple.evalAt_def, MatrixPolynomial.eval_def, dG, map_add, map_sum,
          map_smul, mul_smul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [heval, inner_add_right, inner_sum (𝕜 := ℂ), inner_sum (𝕜 := ℂ)]
      simp only [inner_smul_right, self_mul_csign, norm_pow]
      have hsum_eq :
          (∑ k : Fin (d + 1), ((‖lam‖ ^ k.1 : ℝ) : ℂ) *
            ⟪y, (if Even k.1 then R else S).toEuclideanLin x⟫_ℂ) +
          (∑ j : Fin m, ((‖G.weight j lam‖ : ℝ) : ℂ) *
            ⟪y, (if isEven j then R else S).toEuclideanLin x⟫_ℂ) =
          ((tOddNum d m isEven G lam c : ℝ) : ℂ) := by
        rw [tOddNum_def, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sum]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs
          · rw [hRx, Complex.ofReal_mul, mul_comm]
          · rw [hSy, mul_one, Complex.ofReal_mul, Complex.ofReal_one, one_mul]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs
          · rw [hRx, Complex.ofReal_mul, mul_comm]
          · rw [hSy, mul_one, Complex.ofReal_mul, Complex.ofReal_one, one_mul]
      have ht_nonneg : 0 ≤ tOddNum d m isEven G lam c := by
        rw [tOddNum_def]
        refine add_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) (Finset.sum_nonneg fun j _ ↦ ?_)
        · split_ifs <;> positivity
        · split_ifs <;> positivity
      rw [hsum_eq, Complex.norm_real, Real.norm_of_nonneg ht_nonneg]

/-- **Theorem 3.9** (equality characterization, all $\lambda \in \mathbb{C}$ including
$\lambda = 0$): For a $T$-odd RMF $G$, $\kappa^{\mathrm{odd}_T}(\lambda, G) = \kappa(\lambda, G)$
if and only if $x^T y = 0$. -/
theorem scond_tOdd_eq_ucond_iff (G : RationalMatrixFunction d m n) (isEven : Fin m → Bool)
    {lam : ℂ} (hassump : G.SatisfiesAssumption lam)
    {x y : EuclideanSpace ℂ (Fin n)} (htrip : G.IsEigenTriplet lam x y) :
    scond (tOddSet d m n isEven) G lam x y = ucond G lam x y ↔ ⟪conjVec x, y⟫_ℂ = 0 := by
  rw [scond_tOdd_eq G isEven hassump.1 htrip]
  have hu_pos : 0 < ucond G lam x y := ucond_pos G hassump.1 htrip
  have hunstr_pos : 0 < unstrWeightSum G lam := unstrWeightSum_pos G lam
  let c : ℝ := Real.sqrt (1 - ‖⟪conjVec x, y⟫_ℂ‖ ^ 2)
  have hc_le : c ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg ‖⟪conjVec x, y⟫_ℂ‖]⟩
  constructor
  · intro heq
    have hgamma : tOddNum d m isEven G lam c / unstrWeightSum G lam = 1 :=
      mul_right_cancel₀ hu_pos.ne' (heq.trans (one_mul _).symm)
    have hnum_eq : tOddNum d m isEven G lam c = unstrWeightSum G lam :=
      (div_eq_one_iff_eq hunstr_pos.ne').mp hgamma
    have hc1 : c = 1 := by
      by_contra hc_ne
      have hc_lt : c < 1 := lt_of_le_of_ne hc_le hc_ne
      have hstrict : tOddNum d m isEven G lam c < unstrWeightSum G lam := by
        rw [tOddNum_def, unstrWeightSum_def]
        refine add_lt_add_of_lt_of_le ?_ (Finset.sum_le_sum fun j _ ↦ ?_)
        · refine Finset.sum_lt_sum (fun k _ ↦ ?_)
            ⟨⟨0, Nat.zero_lt_succ d⟩, Finset.mem_univ _, ?_⟩
          · split_ifs
            · exact mul_le_of_le_one_left (by positivity) hc_le
            · rw [one_mul]
          · simp [hc_lt]
        · split_ifs
          · exact mul_le_of_le_one_left (norm_nonneg _) hc_le
          · rw [one_mul]
      linarith
    exact inner_conjVec_eq_zero_of_sqrt_eq_one htrip.2.1 htrip.2.2.1 hc1
  · intro horth
    have hc1 : c = 1 := by simp [c, horth]
    have hnum_eq : tOddNum d m isEven G lam 1 = unstrWeightSum G lam := by
      rw [tOddNum_def, unstrWeightSum_def]; simp
    change (tOddNum d m isEven G lam c / unstrWeightSum G lam) * ucond G lam x y = ucond G lam x y
    rw [hc1, hnum_eq, div_self hunstr_pos.ne', one_mul]

end TAlternating

end Papers.arxiv_2509_21101
