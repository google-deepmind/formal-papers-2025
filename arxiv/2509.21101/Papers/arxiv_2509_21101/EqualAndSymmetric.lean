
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

public import Papers.arxiv_2509_21101.StructuredMapping
public import Papers.arxiv_2509_21101.ImplicitReduction

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Equality Characterization (Lemma 3.1) and Symmetric/Skew-Symmetric Condition Numbers

This module formalizes the general equality characterization between structured and unstructured
eigenvalue condition numbers (Section 3, Lemma 3.1) together with the exact formulas for
symmetric and skew-symmetric rational matrix functions (Section 3.1, Theorems 3.3 and 3.4) from
Kalita, Prajapati, and Sharma (*On structured condition number of rational matrix functions*,
`arXiv:2509.21101`):

1. **Real-linear perturbation subspaces & attainment**: `IsRealSubspace`, subspace instances
   for all ten structure sets from Table 1, and compact-ball supremum attainment
   (`exists_scond_attained`).
2. **Complex triangle-inequality and Cauchy–Schwarz equality lemmas**:
   `eq_norm_mul_of_norm_add_eq`, `finset_sum_norm_eq_iff`, and `mulVec_eq_smul_of_inner_eq`.
3. **Optimal $\pm 1$ complex sign averaging (`2 / \pi`)**: `integral_abs_re_exp_neg_mul_I` and
   `exists_signs_norm_sum_ge_two_div_pi`.
4. **Lemma 3.1**: necessary and sufficient mapping conditions for
   $\kappa^{\mathbb{S}}(\lambda, G) = \kappa(\lambda, G)$ both for $\lambda \neq 0$
   (`scond_eq_ucond_iff`) and for $\lambda = 0$ (`scond_zero_eq_ucond_iff`).
5. **Theorem 3.3**: for a symmetric RMF $G$,
   $\kappa^{\mathrm{sym}}(\lambda, G) = \kappa(\lambda, G)$ (`scond_symm_eq`).
6. **Theorem 3.4**: for a skew-symmetric RMF $G$,
   $\kappa^{\mathrm{ssym}}(\lambda, G) = \sqrt{1 - |x^T y|^2}\,\kappa(\lambda, G)$
   (`scond_ssym_eq`) and $\kappa^{\mathrm{ssym}}(\lambda, G) = \kappa(\lambda, G) \iff x^T y = 0$
   (`scond_ssym_eq_ucond_iff`).

## Source correspondence

- Lemma 3.1: `scond_eq_ucond_iff`, `scond_zero_eq_ucond_iff`.
- Theorem 3.3 (Section 3.1): `scond_symm_eq`.
- Theorem 3.4: `scond_ssym_eq`, `scond_ssym_eq_ucond_iff`.
-/

public section

namespace Papers.arxiv_2509_21101

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace
open Complex

section RealSubspaceAndAttainment

variable {d m n : ℕ}

/-- Predicate stating that a set of perturbation tuples is an $\mathbb{R}$-linear subspace
(in particular nonempty, closed under addition and real scalar multiplication). -/
structure IsRealSubspace (S : Set (PerturbationTuple d m n)) : Prop where
  /-- The zero perturbation tuple belongs to `S`. -/
  zero_mem : (0 : PerturbationTuple d m n) ∈ S
  /-- `S` is closed under addition. -/
  add_mem : ∀ {P Q : PerturbationTuple d m n}, P ∈ S → Q ∈ S → P + Q ∈ S
  /-- `S` is closed under real scalar multiplication. -/
  smul_mem : ∀ (r : ℝ) {P : PerturbationTuple d m n}, P ∈ S → r • P ∈ S

theorem IsRealSubspace.toIsRealCone {S : Set (PerturbationTuple d m n)}
    (hS : IsRealSubspace S) : IsRealCone S where
  zero_mem := hS.zero_mem
  smul_pos_mem := fun _ _ hP ↦ hS.smul_mem _ hP

theorem symSet_isRealSubspace : IsRealSubspace (symSet d m n) where
  zero_mem := ⟨fun _ ↦ Matrix.isSymm_zero, fun _ ↦ Matrix.isSymm_zero⟩
  add_mem := fun {_ _} hP hQ ↦ ⟨fun k ↦ (hP.1 k).add (hQ.1 k), fun j ↦ (hP.2 j).add (hQ.2 j)⟩
  smul_mem := fun r {_} hP ↦ ⟨fun k ↦ (hP.1 k).smul (r : ℂ), fun j ↦ (hP.2 j).smul (r : ℂ)⟩

theorem ssymSet_isRealSubspace : IsRealSubspace (ssymSet d m n) where
  zero_mem := ⟨fun _ ↦ isSkewSymm_zero, fun _ ↦ isSkewSymm_zero⟩
  add_mem := fun {_ _} hP hQ ↦ ⟨fun k ↦ (hP.1 k).add (hQ.1 k), fun j ↦ (hP.2 j).add (hQ.2 j)⟩
  smul_mem := fun _ {_} hP ↦ ⟨fun k ↦ IsSkewSymm.smul (hP.1 k), fun j ↦ IsSkewSymm.smul (hP.2 j)⟩

private theorem isHermitian_smul_real {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  simpa [Matrix.IsHermitian, Complex.star_def, Complex.conj_ofReal] using
    congrArg ((r : ℂ) • ·) hA

theorem hermSet_isRealSubspace : IsRealSubspace (hermSet d m n) where
  zero_mem := ⟨fun _ ↦ Matrix.isHermitian_zero, fun _ ↦ Matrix.isHermitian_zero⟩
  add_mem := fun {_ _} hP hQ ↦ ⟨fun k ↦ (hP.1 k).add (hQ.1 k), fun j ↦ (hP.2 j).add (hQ.2 j)⟩
  smul_mem := fun _ {_} hP ↦
    ⟨fun k ↦ isHermitian_smul_real (hP.1 k), fun j ↦ isHermitian_smul_real (hP.2 j)⟩

theorem shermSet_isRealSubspace : IsRealSubspace (shermSet d m n) where
  zero_mem := ⟨fun _ ↦ isSkewHermitian_zero, fun _ ↦ isSkewHermitian_zero⟩
  add_mem := fun {_ _} hP hQ ↦ ⟨fun k ↦ (hP.1 k).add (hQ.1 k), fun j ↦ (hP.2 j).add (hQ.2 j)⟩
  smul_mem := fun _ {_} hP ↦
    ⟨fun k ↦ IsSkewHermitian.smul_real (hP.1 k), fun j ↦ IsSkewHermitian.smul_real (hP.2 j)⟩

theorem starEvenSet_isRealSubspace (isEvenWeight : Fin m → Bool) :
    IsRealSubspace (starEvenSet d m n isEvenWeight) where
  zero_mem := ⟨fun _ ↦ by change (0 : Matrix (Fin n) (Fin n) ℂ)ᴴ = _ • 0; simp,
    fun j ↦ by split_ifs <;> [exact Matrix.isHermitian_zero; exact isSkewHermitian_zero]⟩
  add_mem := fun {P Q} hP hQ ↦ ⟨fun k ↦ by
    change (P.dPoly k + Q.dPoly k)ᴴ = _ • (P.dPoly k + Q.dPoly k)
    rw [Matrix.conjTranspose_add, hP.1 k, hQ.1 k, smul_add],
    fun j ↦ by
      have hPj := hP.2 j
      have hQj := hQ.2 j
      split_ifs at hPj hQj ⊢
      · exact hPj.add hQj
      · exact hPj.add hQj⟩
  smul_mem := fun r {P} hP ↦ ⟨fun k ↦ by
    change ((r : ℂ) • P.dPoly k)ᴴ = _ • ((r : ℂ) • P.dPoly k)
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hP.1 k, smul_smul, mul_comm, ← smul_smul],
    fun j ↦ by
      have hPj := hP.2 j
      split_ifs at hPj ⊢
      · exact isHermitian_smul_real hPj
      · exact IsSkewHermitian.smul_real hPj⟩

theorem starOddSet_isRealSubspace (isOddWeight : Fin m → Bool) :
    IsRealSubspace (starOddSet d m n isOddWeight) where
  zero_mem := ⟨fun _ ↦ by change (0 : Matrix (Fin n) (Fin n) ℂ)ᴴ = _ • 0; simp,
    fun j ↦ by split_ifs <;> [exact Matrix.isHermitian_zero; exact isSkewHermitian_zero]⟩
  add_mem := fun {P Q} hP hQ ↦ ⟨fun k ↦ by
    change (P.dPoly k + Q.dPoly k)ᴴ = _ • (P.dPoly k + Q.dPoly k)
    rw [Matrix.conjTranspose_add, hP.1 k, hQ.1 k, smul_add],
    fun j ↦ by
      have hPj := hP.2 j
      have hQj := hQ.2 j
      split_ifs at hPj hQj ⊢
      · exact hPj.add hQj
      · exact hPj.add hQj⟩
  smul_mem := fun r {P} hP ↦ ⟨fun k ↦ by
    change ((r : ℂ) • P.dPoly k)ᴴ = _ • ((r : ℂ) • P.dPoly k)
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hP.1 k, smul_smul, mul_comm, ← smul_smul],
    fun j ↦ by
      have hPj := hP.2 j
      split_ifs at hPj ⊢
      · exact isHermitian_smul_real hPj
      · exact IsSkewHermitian.smul_real hPj⟩

theorem tEvenSet_isRealSubspace (isEven : Fin m → Bool) :
    IsRealSubspace (tEvenSet d m n isEven) where
  zero_mem := ⟨fun _ ↦ by change (0 : Matrix (Fin n) (Fin n) ℂ)ᵀ = _ • 0; simp,
    fun j ↦ by split_ifs <;> [exact Matrix.isSymm_zero; exact isSkewSymm_zero]⟩
  add_mem := fun {P Q} hP hQ ↦ ⟨fun k ↦ by
    change (P.dPoly k + Q.dPoly k)ᵀ = _ • (P.dPoly k + Q.dPoly k)
    rw [Matrix.transpose_add, hP.1 k, hQ.1 k, smul_add],
    fun j ↦ by
      have hPj := hP.2 j
      have hQj := hQ.2 j
      split_ifs at hPj hQj ⊢
      · exact hPj.add hQj
      · exact hPj.add hQj⟩
  smul_mem := fun r {P} hP ↦ ⟨fun k ↦ by
    change ((r : ℂ) • P.dPoly k)ᵀ = _ • ((r : ℂ) • P.dPoly k)
    rw [Matrix.transpose_smul, hP.1 k, smul_smul, mul_comm, ← smul_smul],
    fun j ↦ by
      have hPj := hP.2 j
      split_ifs at hPj ⊢
      · exact Matrix.IsSymm.smul hPj (r : ℂ)
      · exact IsSkewSymm.smul hPj⟩

theorem tOddSet_isRealSubspace (isEven : Fin m → Bool) :
    IsRealSubspace (tOddSet d m n isEven) where
  zero_mem := ⟨fun _ ↦ by change (0 : Matrix (Fin n) (Fin n) ℂ)ᵀ = _ • 0; simp,
    fun j ↦ by split_ifs <;> [exact isSkewSymm_zero; exact Matrix.isSymm_zero]⟩
  add_mem := fun {P Q} hP hQ ↦ ⟨fun k ↦ by
    change (P.dPoly k + Q.dPoly k)ᵀ = _ • (P.dPoly k + Q.dPoly k)
    rw [Matrix.transpose_add, hP.1 k, hQ.1 k, smul_add],
    fun j ↦ by
      have hPj := hP.2 j
      have hQj := hQ.2 j
      split_ifs at hPj hQj ⊢
      · exact hPj.add hQj
      · exact hPj.add hQj⟩
  smul_mem := fun r {P} hP ↦ ⟨fun k ↦ by
    change ((r : ℂ) • P.dPoly k)ᵀ = _ • ((r : ℂ) • P.dPoly k)
    rw [Matrix.transpose_smul, hP.1 k, smul_smul, mul_comm, ← smul_smul],
    fun j ↦ by
      have hPj := hP.2 j
      split_ifs at hPj ⊢
      · exact IsSkewSymm.smul hPj
      · exact Matrix.IsSymm.smul hPj (r : ℂ)⟩

theorem starPalSet_isRealSubspace : IsRealSubspace (starPalSet d m n) where
  zero_mem := ⟨fun _ ↦ by change (0 : Matrix (Fin n) (Fin n) ℂ)ᴴ = 0; simp,
    fun _ ↦ Matrix.isHermitian_zero⟩
  add_mem := fun {P Q} hP hQ ↦ ⟨fun k ↦ by
    change (P.dPoly k + Q.dPoly k)ᴴ = P.dPoly k.rev + Q.dPoly k.rev
    rw [Matrix.conjTranspose_add, hP.1 k, hQ.1 k],
    fun j ↦ (hP.2 j).add (hQ.2 j)⟩
  smul_mem := fun r {P} hP ↦ ⟨fun k ↦ by
    change ((r : ℂ) • P.dPoly k)ᴴ = (r : ℂ) • P.dPoly k.rev
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hP.1 k],
    fun _ ↦ isHermitian_smul_real (hP.2 _)⟩

theorem tPalSet_isRealSubspace : IsRealSubspace (tPalSet d m n) where
  zero_mem := ⟨fun _ ↦ by change (0 : Matrix (Fin n) (Fin n) ℂ)ᵀ = 0; simp,
    fun _ ↦ Matrix.isSymm_zero⟩
  add_mem := fun {P Q} hP hQ ↦ ⟨fun k ↦ by
    change (P.dPoly k + Q.dPoly k)ᵀ = P.dPoly k.rev + Q.dPoly k.rev
    rw [Matrix.transpose_add, hP.1 k, hQ.1 k],
    fun j ↦ (hP.2 j).add (hQ.2 j)⟩
  smul_mem := fun r {P} hP ↦ ⟨fun k ↦ by
    change ((r : ℂ) • P.dPoly k)ᵀ = (r : ℂ) • P.dPoly k.rev
    rw [Matrix.transpose_smul, hP.1 k],
    fun j ↦ Matrix.IsSymm.smul (hP.2 j) (r : ℂ)⟩

/-- Product carrier for `PerturbationTuple d m n` endowed with its canonical finite-dimensional
real normed space structure. -/
private abbrev TupleProd (d m n : ℕ) :=
  (Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ) × (Fin m → Matrix (Fin n) (Fin n) ℂ)

private def toTupleProd (dG : PerturbationTuple d m n) : TupleProd d m n :=
  (dG.dPoly, dG.dRat)

private def ofTupleProd (p : TupleProd d m n) : PerturbationTuple d m n :=
  ⟨p.1, p.2⟩

private theorem norm_le_one_iff_inUnitBall (p : TupleProd d m n) :
    ‖p‖ ≤ 1 ↔ (ofTupleProd p).InUnitBall := by
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg zero_le_one,
    pi_norm_le_iff_of_nonneg zero_le_one]
  rfl

/-- Supremum attainment on the unit ball of any $\mathbb{R}$-linear perturbation subspace `S`. -/
theorem exists_scond_attained {S : Set (PerturbationTuple d m n)} (hS : IsRealSubspace S)
    (G : RationalMatrixFunction d m n) (lam : ℂ) (x y : EuclideanSpace ℂ (Fin n)) :
    ∃ dG ∈ S, dG.InUnitBall ∧
      sSup {r : ℝ | ∃ dG' ∈ S, dG'.InUnitBall ∧
        r = ‖⟪y, (dG'.evalAt G lam).toEuclideanLin x⟫_ℂ‖} =
      ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖ := by
  let sub : Submodule ℝ (TupleProd d m n) :=
    { carrier := toTupleProd '' S
      zero_mem' := ⟨0, hS.zero_mem, rfl⟩
      add_mem' := by
        rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
        exact ⟨P + Q, hS.add_mem hP hQ, rfl⟩
      smul_mem' := by
        rintro r _ ⟨P, hP, rfl⟩
        exact ⟨r • P, hS.smul_mem r hP, rfl⟩ }
  have hclosed : IsClosed (sub : Set (TupleProd d m n)) :=
    Submodule.isClosed_of_finiteDimensional sub
  let K : Set (TupleProd d m n) := (sub : Set (TupleProd d m n)) ∩ Metric.closedBall 0 1
  have hK_compact : IsCompact K := (isCompact_closedBall 0 1).inter_left hclosed
  have hK_ne : K.Nonempty := ⟨0, sub.zero_mem, Metric.mem_closedBall_self zero_le_one⟩
  let φ : TupleProd d m n → ℝ := fun p ↦
    ‖⟪y, ((ofTupleProd p).evalAt G lam).toEuclideanLin x⟫_ℂ‖
  have hφ_cont : Continuous φ := by
    have hlin : Continuous fun p : TupleProd d m n ↦
        ((ofTupleProd p).evalAt G lam).toEuclideanLin x := by
      have hcoord : ∀ i : Fin n, Continuous fun p : TupleProd d m n ↦
          (((ofTupleProd p).evalAt G lam).toEuclideanLin x).ofLp i := by
        intro i
        simp only [ofTupleProd, PerturbationTuple.evalAt_def, MatrixPolynomial.eval_def,
          Matrix.toLpLin_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.mulVec, dotProduct, smul_eq_mul]
        fun_prop
      exact Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℂ)) (continuous_pi hcoord)
    exact (continuous_const.inner hlin).norm
  obtain ⟨p₀, hp₀K, hp₀_max⟩ := hK_compact.exists_isMaxOn hK_ne hφ_cont.continuousOn
  obtain ⟨⟨dG₀, hdG₀S, hdG₀_eq⟩, hp₀_ball⟩ := hp₀K
  have hdG₀_of : ofTupleProd p₀ = dG₀ := by
    rw [← hdG₀_eq]; rfl
  have hdG₀_ball : dG₀.InUnitBall := by
    rw [← hdG₀_of, ← norm_le_one_iff_inUnitBall]
    simpa [Metric.mem_closedBall, dist_zero_right] using hp₀_ball
  refine ⟨dG₀, hdG₀S, hdG₀_ball, ?_⟩
  have hset_eq :
      {r : ℝ | ∃ dG' ∈ S, dG'.InUnitBall ∧ r = ‖⟪y, (dG'.evalAt G lam).toEuclideanLin x⟫_ℂ‖} =
      φ '' K := by
    ext r
    constructor
    · rintro ⟨dG', hdG'S, hdG'ball, rfl⟩
      refine ⟨toTupleProd dG', ⟨⟨dG', hdG'S, rfl⟩, ?_⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_le_one_iff_inUnitBall]
      exact hdG'ball
    · rintro ⟨p, ⟨⟨dG', hdG'S, rfl⟩, hpball⟩, rfl⟩
      refine ⟨dG', hdG'S, ?_, rfl⟩
      have hof : ofTupleProd (toTupleProd dG') = dG' := rfl
      rw [← hof, ← norm_le_one_iff_inUnitBall]
      simpa [Metric.mem_closedBall, dist_zero_right] using hpball
  rw [hset_eq, ← hdG₀_of]
  refine le_antisymm (csSup_le (hK_ne.image φ) ?_)
    (le_csSup (hK_compact.bddAbove_image hφ_cont.continuousOn)
      ⟨p₀, ⟨⟨dG₀, hdG₀S, hdG₀_eq⟩, hp₀_ball⟩, rfl⟩)
  rintro r ⟨p, hpK, rfl⟩
  exact hp₀_max hpK

end RealSubspaceAndAttainment

/-! ### Complex Triangle-Inequality and Cauchy–Schwarz Equality Lemmas -/

section EqualityLemmas

/-- If $\|\omega\| = 1$ and $\|\omega + z\| = 1 + \|z\|$, then $z = \|z\| \cdot \omega$. -/
theorem eq_norm_mul_of_norm_add_eq {ω z : ℂ} (hω : ‖ω‖ = 1) (heq : ‖ω + z‖ = 1 + ‖z‖) :
    z = (‖z‖ : ℂ) * ω := by
  have hsq1 : ‖ω + z‖ ^ 2 = (1 + ‖z‖) ^ 2 := by rw [heq]
  have hsq2 : ‖ω + z‖ ^ 2 = ‖ω‖ ^ 2 + 2 * (ω * star z).re + ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, Complex.star_def]
    ring
  rw [hω, one_pow] at hsq2
  have hre : (star ω * z).re = ‖z‖ := by
    have hconj_re : (star ω * z).re = (ω * star z).re := by simp
    linarith
  have hnorm_prod : ‖star ω * z‖ = ‖z‖ := by rw [norm_mul, norm_star, hω, one_mul]
  have him : (star ω * z).im = 0 := by
    have hnsq : (star ω * z).re ^ 2 + (star ω * z).im ^ 2 = ‖star ω * z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hre, hnorm_prod] at hnsq
    nlinarith [sq_nonneg (star ω * z).im]
  have hprod : star ω * z = (‖z‖ : ℂ) := Complex.ext hre him
  have hω_star : ω * star ω = 1 := by
    rw [mul_comm]; exact star_mul_self_of_norm_one hω
  calc z = (ω * star ω) * z := by rw [hω_star, one_mul]
    _ = ω * (star ω * z) := by ring
    _ = (‖z‖ : ℂ) * ω := by rw [hprod]; ring

/-- If a finite sum of complex numbers attains its triangle-inequality upper bound and one term
$f(i_0)$ has norm $1$, then every term satisfies $f(i) = \|f(i)\| f(i_0)$. -/
theorem finset_sum_norm_eq_iff {ι : Type*} [Fintype ι] (f : ι → ℂ) (i₀ : ι)
    (hi₀ : ‖f i₀‖ = 1) (hsum : ‖∑ i : ι, f i‖ = ∑ i : ι, ‖f i‖) (i : ι) :
    f i = (‖f i‖ : ℂ) * f i₀ := by
  classical
  by_cases hi : i = i₀
  · subst hi; rw [hi₀, Complex.ofReal_one, one_mul]
  · have hsplit_sum : ∑ j : ι, f j = f i₀ + f i + ∑ j ∈ (Finset.univ.erase i₀).erase i, f j := by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀),
        ← Finset.add_sum_erase (Finset.univ.erase i₀) f
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩),
        add_assoc]
    have hsplit_norm :
        ∑ j : ι, ‖f j‖ = ‖f i₀‖ + ‖f i‖ + ∑ j ∈ (Finset.univ.erase i₀).erase i, ‖f j‖ := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ‖f j‖) (Finset.mem_univ i₀),
        ← Finset.add_sum_erase (Finset.univ.erase i₀) (fun j ↦ ‖f j‖)
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩),
        add_assoc]
    have h1 : ‖f i₀ + f i + ∑ j ∈ (Finset.univ.erase i₀).erase i, f j‖ ≤
        ‖f i₀ + f i‖ + ‖∑ j ∈ (Finset.univ.erase i₀).erase i, f j‖ := norm_add_le _ _
    have h2 : ‖f i₀ + f i‖ ≤ ‖f i₀‖ + ‖f i‖ := norm_add_le _ _
    have h3 : ‖∑ j ∈ (Finset.univ.erase i₀).erase i, f j‖ ≤
        ∑ j ∈ (Finset.univ.erase i₀).erase i, ‖f j‖ := norm_sum_le _ _
    rw [hsplit_sum, hsplit_norm] at hsum
    have hpair : ‖f i₀ + f i‖ = ‖f i₀‖ + ‖f i‖ := by linarith
    rw [hi₀] at hpair
    exact eq_norm_mul_of_norm_add_eq hi₀ hpair

/-- Equality case of the Cauchy–Schwarz inequality on `EuclideanSpace ℂ (Fin n)`:
if $\|x\|_2 = \|y\|_2 = 1$, $\|A\|_2 \le 1$, $\|\mu\| = 1$, and $y^* A x = \mu$, then
$A x = \mu y$. -/
theorem mulVec_eq_smul_of_inner_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {x y : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hAnorm : ‖A‖ ≤ 1) {μ : ℂ} (hμ : ‖μ‖ = 1) (hinner : ⟪y, A.toEuclideanLin x⟫_ℂ = μ) :
    A.toEuclideanLin x = μ • y := by
  have hcs := norm_inner_le_norm (𝕜 := ℂ) y (A.toEuclideanLin x)
  have hop := Matrix.l2_opNorm_mulVec A x
  change ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ at hop
  rw [hinner, hμ, hy, one_mul] at hcs
  rw [hx, mul_one] at hop
  have hAx1 : ‖A.toEuclideanLin x‖ = 1 := le_antisymm (hop.trans hAnorm) hcs
  have hμy1 : ‖μ • y‖ = 1 := by rw [norm_smul, hμ, hy, mul_one]
  have hcross : ⟪μ • y, A.toEuclideanLin x⟫_ℂ = 1 := by
    rw [inner_smul_left, hinner]
    exact star_mul_self_of_norm_one hμ
  have hdiff : ‖A.toEuclideanLin x - μ • y‖ ^ 2 = 0 := by
    have hsub := norm_sub_sq (𝕜 := ℂ) (A.toEuclideanLin x) (μ • y)
    have hsym : ⟪A.toEuclideanLin x, μ • y⟫_ℂ = 1 := by
      have hc := congrArg star hcross
      simpa using hc
    rw [hsym] at hsub
    change ‖A.toEuclideanLin x - μ • y‖ ^ 2 =
      ‖A.toEuclideanLin x‖ ^ 2 - 2 * (1 : ℂ).re + ‖μ • y‖ ^ 2 at hsub
    rw [hAx1, hμy1, Complex.one_re] at hsub
    linarith
  have hzero : ‖A.toEuclideanLin x - μ • y‖ = 0 := by
    nlinarith [norm_nonneg (A.toEuclideanLin x - μ • y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end EqualityLemmas

/-! ### Optimal $\pm 1$ Complex Sign Averaging ($2/\pi$ Bound) -/

section SignAveraging

/-- Exact circular integral identity:
$\int_0^{2\pi} |\mathrm{Re}(e^{-i\theta} z)|\, d\theta = 4|z|$. -/
private theorem integral_abs_re_exp_neg_mul_I (z : ℂ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |(Complex.exp (-(θ : ℂ) * Complex.I) * z).re| =
      4 * ‖z‖ := by
  by_cases hz : z = 0
  · subst hz; simp
  have hre : ∀ θ : ℝ,
      |(Complex.exp (-(θ : ℂ) * Complex.I) * z).re| = ‖z‖ * |Real.cos (θ - z.arg)| := by
    intro θ
    have hprod : Complex.exp (-(θ : ℂ) * Complex.I) * z =
        (‖z‖ : ℂ) * Complex.exp (((z.arg - θ : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rhs; rw [← Complex.norm_mul_exp_arg_mul_I z]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, ← Real.cos_neg (z.arg - θ),
      neg_sub, abs_mul, abs_of_nonneg (norm_nonneg z)]
  simp_rw [hre]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ |Real.cos u|) z.arg]
  have hper2pi : Function.Periodic (fun u : ℝ ↦ |Real.cos u|) (2 * Real.pi) := fun u ↦ by
    simp [Real.cos_add_two_pi]
  have hper_pi : Function.Periodic (fun u : ℝ ↦ |Real.cos u|) Real.pi := fun u ↦ by
    simp [Real.cos_add_pi]
  have hshift : ∫ u in (0 - z.arg)..(2 * Real.pi - z.arg), |Real.cos u| =
      ∫ u in (0 : ℝ)..(2 * Real.pi), |Real.cos u| := by
    simpa [sub_eq_add_neg, add_comm] using
      hper2pi.intervalIntegral_add_eq (0 - z.arg) 0
  have hint_pi : ∫ u in (0 : ℝ)..Real.pi, |Real.cos u| = 2 := by
    have hc : Continuous fun u : ℝ ↦ |Real.cos u| := Real.continuous_cos.abs
    have h1 : ∫ u in (0 : ℝ)..(Real.pi / 2), |Real.cos u| = 1 := by
      have hcon : ∫ u in (0 : ℝ)..(Real.pi / 2), |Real.cos u| =
          ∫ u in (0 : ℝ)..(Real.pi / 2), Real.cos u := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le (by positivity)] at hu
        exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩)
      rw [hcon, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
    have h2 : ∫ u in (Real.pi / 2)..Real.pi, |Real.cos u| = 1 := by
      have hcon : ∫ u in (Real.pi / 2)..Real.pi, |Real.cos u| =
          ∫ u in (Real.pi / 2)..Real.pi, -Real.cos u := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hu
        have hsin : 0 ≤ Real.sin (u - Real.pi / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.1]) (by linarith [hu.2, Real.pi_pos])
        have hcos : Real.cos u ≤ 0 := by
          have hs := Real.sin_sub_pi_div_two u
          linarith
        exact abs_of_nonpos hcos
      rw [hcon, intervalIntegral.integral_neg, integral_cos, Real.sin_pi, Real.sin_pi_div_two]
      norm_num
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), h1, h2]
    norm_num
  have h2pi_eq : ∫ u in (0 : ℝ)..(2 * Real.pi), |Real.cos u| = 4 := by
    have hc : Continuous fun u : ℝ ↦ |Real.cos u| := Real.continuous_cos.abs
    have hsplit : ∫ u in (0 : ℝ)..(2 * Real.pi), |Real.cos u| =
        (∫ u in (0 : ℝ)..Real.pi, |Real.cos u|) +
          ∫ u in Real.pi..(2 * Real.pi), |Real.cos u| :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 Real.pi) (hc.intervalIntegrable Real.pi (2 * Real.pi))).symm
    have hsecond : ∫ u in Real.pi..(2 * Real.pi), |Real.cos u| =
        ∫ u in (0 : ℝ)..Real.pi, |Real.cos u| := by
      simpa [two_mul, zero_add] using hper_pi.intervalIntegral_add_eq Real.pi 0
    linarith [hsplit, hsecond, hint_pi]
  rw [hshift, h2pi_eq]
  ring

/-- Sharp complex sign-averaging lower bound: for any finite family of complex numbers
$(z_i)_{i \in s}$, there exists a choice of signs $\sigma_i \in \{\pm 1\}$ such that
$\frac{2}{\pi} \sum_{i \in s} |z_i| \le \left|\sum_{i \in s} \sigma_i z_i\right|$. -/
theorem exists_signs_norm_sum_ge_two_div_pi {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ∃ σ : ι → ℝ, (∀ i, |σ i| = 1) ∧
      (2 / Real.pi : ℝ) * ∑ i ∈ s, ‖f i‖ ≤ ‖∑ i ∈ s, (σ i : ℂ) * f i‖ := by
  classical
  have hcont_i : ∀ i : ι,
      Continuous fun θ : ℝ ↦ |(Complex.exp (-(θ : ℂ) * Complex.I) * f i).re| := fun i ↦
    (Complex.continuous_re.comp
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.neg).mul continuous_const)).mul
        continuous_const)).abs
  have hsum_prop : ∀ t : Finset ι,
      Continuous (fun θ : ℝ ↦ ∑ i ∈ t, |(Complex.exp (-(θ : ℂ) * Complex.I) * f i).re|) ∧
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (∑ i ∈ t, |(Complex.exp (-(θ : ℂ) * Complex.I) * f i).re|) =
        4 * ∑ i ∈ t, ‖f i‖ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨by simp [continuous_const], ?_⟩
      simp
    | insert a t ha ih =>
      have hcont_add : Continuous
          (fun θ : ℝ ↦ ∑ i ∈ insert a t, |(Complex.exp (-(θ : ℂ) * Complex.I) * f i).re|) := by
        simp_rw [Finset.sum_insert ha]
        exact (hcont_i a).add ih.1
      refine ⟨hcont_add, ?_⟩
      simp only [Finset.sum_insert ha]
      rw [intervalIntegral.integral_add ((hcont_i a).intervalIntegrable _ _)
        (ih.1.intervalIntegrable _ _), integral_abs_re_exp_neg_mul_I, ih.2]
      ring
  let F : ℝ → ℝ := fun θ ↦ ∑ i ∈ s, |(Complex.exp (-(θ : ℂ) * Complex.I) * f i).re|
  have hF_cont : Continuous F := (hsum_prop s).1
  have hint_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ = 4 * ∑ i ∈ s, ‖f i‖ := (hsum_prop s).2
  have hI_ne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, by positivity⟩
  obtain ⟨θ₀, hθ₀_mem, hθ₀_max⟩ := isCompact_Icc.exists_isMaxOn hI_ne hF_cont.continuousOn
  have hle_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ ≤ (2 * Real.pi) * F θ₀ := by
    have hmono := intervalIntegral.integral_mono_on (by positivity)
      (hF_cont.intervalIntegrable 0 (2 * Real.pi))
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      fun θ hθ ↦ hθ₀_max hθ
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hF_ge : (2 / Real.pi : ℝ) * ∑ i ∈ s, ‖f i‖ ≤ F θ₀ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpi_pos]
    linarith [hle_int, hint_eq]
  let σ : ι → ℝ := fun i ↦
    if 0 ≤ (Complex.exp (-(θ₀ : ℂ) * Complex.I) * f i).re then 1 else -1
  refine ⟨σ, fun i ↦ by dsimp [σ]; split_ifs <;> norm_num, ?_⟩
  have hF_val : F θ₀ =
      (Complex.exp (-(θ₀ : ℂ) * Complex.I) * ∑ i ∈ s, (σ i : ℂ) * f i).re := by
    rw [Finset.mul_sum]
    change _ = Complex.reAddGroupHom
      (∑ i ∈ s, Complex.exp (-(θ₀ : ℂ) * Complex.I) * ((σ i : ℂ) * f i))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomm : Complex.exp (-(θ₀ : ℂ) * Complex.I) * ((σ i : ℂ) * f i) =
        (σ i : ℂ) * (Complex.exp (-(θ₀ : ℂ) * Complex.I) * f i) := by ring
    change |(Complex.exp (-(θ₀ : ℂ) * Complex.I) * f i).re| =
      (Complex.exp (-(θ₀ : ℂ) * Complex.I) * ((σ i : ℂ) * f i)).re
    rw [hcomm, Complex.re_ofReal_mul]
    dsimp [σ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h; rw [neg_one_mul, abs_of_neg h]
  have hre_le : F θ₀ ≤ ‖∑ i ∈ s, (σ i : ℂ) * f i‖ := by
    calc F θ₀
        = (Complex.exp (-(θ₀ : ℂ) * Complex.I) * ∑ i ∈ s, (σ i : ℂ) * f i).re := hF_val
      _ ≤ ‖Complex.exp (-(θ₀ : ℂ) * Complex.I) * ∑ i ∈ s, (σ i : ℂ) * f i‖ :=
          Complex.re_le_norm _
      _ = ‖Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I)‖ * ‖∑ i ∈ s, (σ i : ℂ) * f i‖ := by
          rw [norm_mul]; push_cast; rfl
      _ = ‖∑ i ∈ s, (σ i : ℂ) * f i‖ := by
          rw [Complex.norm_exp_ofReal_mul_I, one_mul]
  exact hF_ge.trans hre_le

end SignAveraging

/-! ### Lemma 3.1: Equality of Structured and Unstructured Condition Numbers -/

section Lemma31

variable {d m n : ℕ}

/-- **Lemma 3.1** ($\lambda \neq 0$): For an $\mathbb{R}$-linear
perturbation subspace $\mathbb{S}$ and a normalized eigentriplet $(\lambda, x, y)$ with
$\lambda \neq 0$ satisfying Assumption `(2.1)`,
$\kappa^{\mathbb{S}}(\lambda, G) = \kappa(\lambda, G)$ if and only if there exist
$\omega \in \mathbb{C}$ with $|\omega| = 1$ and $\Delta G \in \mathbb{S}$ with
$\|\Delta G\|_{2,\infty} \le 1$ such that
$\Delta_{A_k} x = \omega \, \mathrm{csign}(\lambda^k) y$ for all $k$ and
$\Delta_{E_j} x = \omega \, \mathrm{csign}(w_j(\lambda)) y$ for all $j$. -/
theorem scond_eq_ucond_iff {S : Set (PerturbationTuple d m n)} (hS : IsRealSubspace S)
    (G : RationalMatrixFunction d m n) {lam : ℂ} (hlam : lam ≠ 0)
    (hassump : G.SatisfiesAssumption lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y) :
    scond S G lam x y = ucond G lam x y ↔
      ∃ (ω : ℂ) (dG : PerturbationTuple d m n), ‖ω‖ = 1 ∧ dG ∈ S ∧ dG.InUnitBall ∧
        (∀ k : Fin (d + 1), (dG.dPoly k).toEuclideanLin x = (ω * csign (lam ^ k.1)) • y) ∧
        (∀ j : Fin m, (dG.dRat j).toEuclideanLin x = (ω * csign (G.weight j lam)) • y) := by
  have ⟨_, hx1, hy1, _, _⟩ := htrip
  have hden_ne : ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (G.inner_derivEval_ne_zero_of_isSimpleEigenvalue hassump.1 htrip)
  constructor
  · intro heq
    rw [ucond_eq G hassump.1 htrip, scond_eq_scondVar hS.toIsRealCone G hassump.1 htrip,
      scondVar_def] at heq
    have hsup_eq : sSup {r : ℝ | ∃ dG ∈ S, dG.InUnitBall ∧
        r = ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖} = unstrWeightSum G lam :=
      div_left_inj₀ hden_ne |>.mp heq
    obtain ⟨dG, hdGS, hdGball, hatt⟩ := exists_scond_attained hS G lam x y
    rw [hsup_eq] at hatt
    let f : Fin (d + 1) ⊕ Fin m → ℂ := fun idx ↦ match idx with
      | Sum.inl k => lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ
      | Sum.inr j => G.weight j lam * ⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ
    have hsum_f : ∑ idx : Fin (d + 1) ⊕ Fin m, f idx =
        ⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ := by
      rw [Fintype.sum_sum_type]
      have hpoly : (MatrixPolynomial.eval dG.dPoly lam).toEuclideanLin x =
          ∑ k : Fin (d + 1), (lam ^ k.1) • (dG.dPoly k).toEuclideanLin x := by
        apply WithLp.ofLp_injective 2; ext i; simp [MatrixPolynomial.eval_def, Matrix.toLpLin_apply]
      have hrat : (∑ j : Fin m, G.weight j lam • dG.dRat j).toEuclideanLin x =
          ∑ j : Fin m, G.weight j lam • (dG.dRat j).toEuclideanLin x := by
        apply WithLp.ofLp_injective 2; ext i; simp [Matrix.toLpLin_apply]
      have hsplit : (dG.evalAt G lam).toEuclideanLin x =
          (MatrixPolynomial.eval dG.dPoly lam).toEuclideanLin x +
            (∑ j : Fin m, G.weight j lam • dG.dRat j).toEuclideanLin x := by
        apply WithLp.ofLp_injective 2
        ext i
        simp [PerturbationTuple.evalAt_def, Matrix.toLpLin_apply]
      rw [hsplit, inner_add_right, hpoly, hrat, inner_sum (𝕜 := ℂ), inner_sum (𝕜 := ℂ)]
      simp only [f, inner_smul_right]
    have hbound_idx : ∀ idx : Fin (d + 1) ⊕ Fin m, ‖f idx‖ ≤
        match idx with
        | Sum.inl k => ‖lam‖ ^ k.1
        | Sum.inr j => ‖G.weight j lam‖ := by
      intro idx
      cases idx with
      | inl k =>
        simp only [f, norm_mul, norm_pow]
        have hcs := norm_inner_le_norm (𝕜 := ℂ) y ((dG.dPoly k).toEuclideanLin x)
        have hop := Matrix.l2_opNorm_mulVec (dG.dPoly k) x
        change ‖(dG.dPoly k).toEuclideanLin x‖ ≤ ‖dG.dPoly k‖ * ‖x‖ at hop
        rw [hy1, one_mul] at hcs
        rw [hx1, mul_one] at hop
        exact (mul_le_mul_of_nonneg_left (hcs.trans (hop.trans (hdGball.1 k)))
          (pow_nonneg (norm_nonneg lam) k.1)).trans_eq (mul_one _)
      | inr j =>
        simp only [f, norm_mul]
        have hcs := norm_inner_le_norm (𝕜 := ℂ) y ((dG.dRat j).toEuclideanLin x)
        have hop := Matrix.l2_opNorm_mulVec (dG.dRat j) x
        change ‖(dG.dRat j).toEuclideanLin x‖ ≤ ‖dG.dRat j‖ * ‖x‖ at hop
        rw [hy1, one_mul] at hcs
        rw [hx1, mul_one] at hop
        exact (mul_le_mul_of_nonneg_left (hcs.trans (hop.trans (hdGball.2 j)))
          (norm_nonneg (G.weight j lam))).trans_eq (mul_one _)
    have hnorm_sum : ‖∑ idx : Fin (d + 1) ⊕ Fin m, f idx‖ =
        ∑ idx : Fin (d + 1) ⊕ Fin m, ‖f idx‖ := by
      have hle : ∑ idx : Fin (d + 1) ⊕ Fin m, ‖f idx‖ ≤ unstrWeightSum G lam := by
        rw [Fintype.sum_sum_type, unstrWeightSum_def]
        exact add_le_add
          (Finset.sum_le_sum fun k _ ↦ hbound_idx (Sum.inl k))
          (Finset.sum_le_sum fun j _ ↦ hbound_idx (Sum.inr j))
      have hge : unstrWeightSum G lam ≤ ∑ idx : Fin (d + 1) ⊕ Fin m, ‖f idx‖ := by
        rw [hatt, ← hsum_f]
        exact norm_sum_le _ _
      rw [hsum_f, ← hatt]
      exact le_antisymm hge hle
    have h0_norm : ‖f (Sum.inl 0)‖ = 1 := by
      have hle0 := hbound_idx (Sum.inl 0)
      simp only [Fin.val_zero, pow_zero] at hle0
      by_contra hne0
      have hlt0 : ‖f (Sum.inl 0)‖ < 1 := lt_of_le_of_ne hle0 hne0
      have hstrict : ∑ idx : Fin (d + 1) ⊕ Fin m, ‖f idx‖ < unstrWeightSum G lam := by
        rw [Fintype.sum_sum_type, unstrWeightSum_def]
        have hpoly_lt : ∑ k : Fin (d + 1), ‖f (Sum.inl k)‖ < ∑ k : Fin (d + 1), ‖lam‖ ^ k.1 := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp only [Fin.val_zero, pow_zero]
          exact add_lt_add_of_lt_of_le hlt0
            (Finset.sum_le_sum fun k _ ↦ hbound_idx (Sum.inl k.succ))
        exact add_lt_add_of_lt_of_le hpoly_lt
          (Finset.sum_le_sum fun j _ ↦ hbound_idx (Sum.inr j))
      linarith [hsum_f ▸ hatt]
    let ω : ℂ := f (Sum.inl 0)
    refine ⟨ω, dG, h0_norm, hdGS, hdGball, ?_, ?_⟩
    · intro k
      have hfk := finset_sum_norm_eq_iff f (Sum.inl 0) h0_norm hnorm_sum (Sum.inl k)
      have hlamk : lam ^ k.1 ≠ 0 := pow_ne_zero k.1 hlam
      have hinner_norm : ‖⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ‖ = 1 := by
        have h1 : ‖lam‖ ^ k.1 * ‖⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ‖ = ‖lam‖ ^ k.1 := by
          have h2 : ‖f (Sum.inl k)‖ = ‖lam‖ ^ k.1 := by
            by_contra hne
            have hlt : ‖f (Sum.inl k)‖ < ‖lam‖ ^ k.1 :=
              lt_of_le_of_ne (hbound_idx (Sum.inl k)) hne
            have hstrict : ∑ idx : Fin (d + 1) ⊕ Fin m, ‖f idx‖ < unstrWeightSum G lam := by
              rw [Fintype.sum_sum_type, unstrWeightSum_def]
              exact add_lt_add_of_lt_of_le
                (Finset.sum_lt_sum (fun i _ ↦ hbound_idx (Sum.inl i)) ⟨k, Finset.mem_univ k, hlt⟩)
                (Finset.sum_le_sum fun j _ ↦ hbound_idx (Sum.inr j))
            linarith [hsum_f ▸ hatt]
          simpa [f, norm_mul, norm_pow] using h2
        exact mul_left_cancel₀ (pow_ne_zero k.1 (norm_ne_zero_iff.mpr hlam))
          (h1.trans (mul_one _).symm)
      have hinner_eq : ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ = ω * csign (lam ^ k.1) := by
        have h1 : lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ =
            ((‖lam ^ k.1‖ : ℝ) : ℂ) * ω := by
          simpa [f, ω, norm_mul, hinner_norm] using hfk
        have h2 := congrArg (fun z : ℂ ↦ csign (lam ^ k.1) * z) h1
        have hleft : csign (lam ^ k.1) * (lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ) =
            ((‖lam ^ k.1‖ : ℝ) : ℂ) * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ := by
          rw [← mul_assoc, csign_mul_self]
        rw [hleft] at h2
        have hnorm_ne : ((‖lam ^ k.1‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hlamk)
        apply mul_left_cancel₀ hnorm_ne
        calc ((‖lam ^ k.1‖ : ℝ) : ℂ) * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ
            = csign (lam ^ k.1) * (((‖lam ^ k.1‖ : ℝ) : ℂ) * ω) := h2
          _ = ((‖lam ^ k.1‖ : ℝ) : ℂ) * (ω * csign (lam ^ k.1)) := by ring
      refine mulVec_eq_smul_of_inner_eq hx1 hy1 (hdGball.1 k) ?_ hinner_eq
      rw [norm_mul, h0_norm, norm_csign, mul_one]
    · intro j
      have hfj := finset_sum_norm_eq_iff f (Sum.inl 0) h0_norm hnorm_sum (Sum.inr j)
      have hwj : G.weight j lam ≠ 0 := hassump.2.1 j
      have hinner_norm : ‖⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ‖ = 1 := by
        have h1 : ‖G.weight j lam‖ * ‖⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ‖ = ‖G.weight j lam‖ := by
          have h2 : ‖f (Sum.inr j)‖ = ‖G.weight j lam‖ := by
            by_contra hne
            have hlt : ‖f (Sum.inr j)‖ < ‖G.weight j lam‖ :=
              lt_of_le_of_ne (hbound_idx (Sum.inr j)) hne
            have hstrict : ∑ idx : Fin (d + 1) ⊕ Fin m, ‖f idx‖ < unstrWeightSum G lam := by
              rw [Fintype.sum_sum_type, unstrWeightSum_def]
              exact add_lt_add_of_le_of_lt
                (Finset.sum_le_sum fun k _ ↦ hbound_idx (Sum.inl k))
                (Finset.sum_lt_sum (fun i _ ↦ hbound_idx (Sum.inr i)) ⟨j, Finset.mem_univ j, hlt⟩)
            linarith [hsum_f ▸ hatt]
          simpa [f, norm_mul] using h2
        exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hwj) (h1.trans (mul_one _).symm)
      have hinner_eq : ⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ = ω * csign (G.weight j lam) := by
        have h1 : G.weight j lam * ⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ =
            ((‖G.weight j lam‖ : ℝ) : ℂ) * ω := by
          simpa [f, ω, norm_mul, hinner_norm] using hfj
        have h2 := congrArg (fun z : ℂ ↦ csign (G.weight j lam) * z) h1
        have hleft :
            csign (G.weight j lam) * (G.weight j lam * ⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ) =
              ((‖G.weight j lam‖ : ℝ) : ℂ) * ⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ := by
          rw [← mul_assoc, csign_mul_self]
        rw [hleft] at h2
        have hnorm_ne : ((‖G.weight j lam‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hwj)
        apply mul_left_cancel₀ hnorm_ne
        calc ((‖G.weight j lam‖ : ℝ) : ℂ) * ⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ
            = csign (G.weight j lam) * (((‖G.weight j lam‖ : ℝ) : ℂ) * ω) := h2
          _ = ((‖G.weight j lam‖ : ℝ) : ℂ) * (ω * csign (G.weight j lam)) := by ring
      refine mulVec_eq_smul_of_inner_eq hx1 hy1 (hdGball.2 j) ?_ hinner_eq
      rw [norm_mul, h0_norm, norm_csign, mul_one]
  · rintro ⟨ω, dG, hω, hdGS, hdGball, hpoly_eq, hrat_eq⟩
    refine le_antisymm (scond_le_ucond hS.toIsRealCone G hassump.1 htrip) ?_
    rw [ucond_eq G hassump.1 htrip, scond_eq_scondVar hS.toIsRealCone G hassump.1 htrip,
      scondVar_def]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    have ⟨_, hbdd⟩ := scond_set_nonempty_bddAbove hS.zero_mem G lam hx1 hy1
    refine le_csSup hbdd ⟨dG, hdGS, hdGball, ?_⟩
    have hynorm : ⟪y, y⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hy1]; norm_num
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
    have heval : (dG.evalAt G lam).toEuclideanLin x =
        (ω * ((unstrWeightSum G lam : ℝ) : ℂ)) • y := by
      rw [hsplit]
      simp only [hpoly_eq, hrat_eq, smul_smul, ← Finset.sum_smul, ← add_smul]
      congr 1
      rw [unstrWeightSum_def, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sum, mul_add,
        Finset.mul_sum, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        calc lam ^ k.1 * (ω * csign (lam ^ k.1))
            = ω * (lam ^ k.1 * csign (lam ^ k.1)) := by ring
          _ = ω * ((‖lam ^ k.1‖ : ℝ) : ℂ) := by rw [self_mul_csign]
          _ = ω * ((‖lam‖ ^ k.1 : ℝ) : ℂ) := by rw [norm_pow]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        calc G.weight j lam * (ω * csign (G.weight j lam))
            = ω * (G.weight j lam * csign (G.weight j lam)) := by ring
          _ = ω * ((‖G.weight j lam‖ : ℝ) : ℂ) := by rw [self_mul_csign]
    rw [heval, inner_smul_right, hynorm, mul_one, norm_mul, hω, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (unstrWeightSum_pos G lam).le]

/-- **Lemma 3.1** ($\lambda = 0$): For an $\mathbb{R}$-linear
perturbation subspace $\mathbb{S}$ and a normalized eigentriplet $(0, x, y)$ satisfying
Assumption `(2.1)`, $\kappa^{\mathbb{S}}(0, G) = \kappa(0, G)$ if and only if there exist
$\omega \in \mathbb{C}$ with $|\omega| = 1$ and $\Delta G \in \mathbb{S}$ with
$\|\Delta G\|_{2,\infty} \le 1$ such that $\Delta_{A_0} x = \omega y$ and
$\Delta_{E_j} x = \omega \, \mathrm{csign}(w_j(0)) y$ for all $j$. -/
theorem scond_zero_eq_ucond_iff {S : Set (PerturbationTuple d m n)} (hS : IsRealSubspace S)
    (G : RationalMatrixFunction d m n) (hassump : G.SatisfiesAssumption 0)
    {x y : EuclideanSpace ℂ (Fin n)} (htrip : G.IsEigenTriplet 0 x y) :
    scond S G 0 x y = ucond G 0 x y ↔
      ∃ (ω : ℂ) (dG : PerturbationTuple d m n), ‖ω‖ = 1 ∧ dG ∈ S ∧ dG.InUnitBall ∧
        (dG.dPoly 0).toEuclideanLin x = ω • y ∧
        (∀ j : Fin m, (dG.dRat j).toEuclideanLin x = (ω * csign (G.weight j 0)) • y) := by
  have ⟨_, hx1, hy1, _, _⟩ := htrip
  have hden_ne : ‖⟪y, (G.derivEval 0).toEuclideanLin x⟫_ℂ‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (G.inner_derivEval_ne_zero_of_isSimpleEigenvalue hassump.1 htrip)
  have hunstr0 : unstrWeightSum G 0 = 1 + ∑ j : Fin m, ‖G.weight j 0‖ := by
    rw [unstrWeightSum_def, Fin.sum_univ_succ]
    simp
  constructor
  · intro heq
    rw [ucond_eq G hassump.1 htrip, scond_eq_scondVar hS.toIsRealCone G hassump.1 htrip,
      scondVar_def] at heq
    have hsup_eq : sSup {r : ℝ | ∃ dG ∈ S, dG.InUnitBall ∧
        r = ‖⟪y, (dG.evalAt G 0).toEuclideanLin x⟫_ℂ‖} = unstrWeightSum G 0 :=
      div_left_inj₀ hden_ne |>.mp heq
    obtain ⟨dG, hdGS, hdGball, hatt⟩ := exists_scond_attained hS G 0 x y
    rw [hsup_eq] at hatt
    let f : Unit ⊕ Fin m → ℂ := fun idx ↦ match idx with
      | Sum.inl () => ⟪y, (dG.dPoly 0).toEuclideanLin x⟫_ℂ
      | Sum.inr j => G.weight j 0 * ⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ
    have hsum_f : ∑ idx : Unit ⊕ Fin m, f idx = ⟪y, (dG.evalAt G 0).toEuclideanLin x⟫_ℂ := by
      rw [Fintype.sum_sum_type]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, f]
      have hsplit : (dG.evalAt G 0).toEuclideanLin x =
          (dG.dPoly 0).toEuclideanLin x +
          ∑ j : Fin m, G.weight j 0 • (dG.dRat j).toEuclideanLin x := by
        apply WithLp.ofLp_injective 2
        ext i
        simp only [PerturbationTuple.evalAt_def, MatrixPolynomial.eval_def, Matrix.toLpLin_apply,
          Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.mulVec, dotProduct,
          PiLp.add_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
          pow_succ, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, add_mul,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hsplit, inner_add_right, inner_sum (𝕜 := ℂ)]
      simp only [inner_smul_right]
    have hbound_idx : ∀ idx : Unit ⊕ Fin m, ‖f idx‖ ≤
        match idx with
        | Sum.inl () => 1
        | Sum.inr j => ‖G.weight j 0‖ := by
      intro idx
      cases idx with
      | inl u =>
        simp only [f]
        have hcs := norm_inner_le_norm (𝕜 := ℂ) y ((dG.dPoly 0).toEuclideanLin x)
        have hop := Matrix.l2_opNorm_mulVec (dG.dPoly 0) x
        change ‖(dG.dPoly 0).toEuclideanLin x‖ ≤ ‖dG.dPoly 0‖ * ‖x‖ at hop
        rw [hy1, one_mul] at hcs
        rw [hx1, mul_one] at hop
        exact hcs.trans (hop.trans (hdGball.1 0))
      | inr j =>
        simp only [f, norm_mul]
        have hcs := norm_inner_le_norm (𝕜 := ℂ) y ((dG.dRat j).toEuclideanLin x)
        have hop := Matrix.l2_opNorm_mulVec (dG.dRat j) x
        change ‖(dG.dRat j).toEuclideanLin x‖ ≤ ‖dG.dRat j‖ * ‖x‖ at hop
        rw [hy1, one_mul] at hcs
        rw [hx1, mul_one] at hop
        exact (mul_le_mul_of_nonneg_left (hcs.trans (hop.trans (hdGball.2 j)))
          (norm_nonneg (G.weight j 0))).trans_eq (mul_one _)
    have hnorm_sum : ‖∑ idx : Unit ⊕ Fin m, f idx‖ = ∑ idx : Unit ⊕ Fin m, ‖f idx‖ := by
      have hle : ∑ idx : Unit ⊕ Fin m, ‖f idx‖ ≤ unstrWeightSum G 0 := by
        rw [Fintype.sum_sum_type, hunstr0]
        simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
        exact add_le_add (hbound_idx (Sum.inl ()))
          (Finset.sum_le_sum fun j _ ↦ hbound_idx (Sum.inr j))
      have hge : unstrWeightSum G 0 ≤ ∑ idx : Unit ⊕ Fin m, ‖f idx‖ := by
        rw [hatt, ← hsum_f]; exact norm_sum_le _ _
      rw [hsum_f, ← hatt]
      exact le_antisymm hge hle
    have h0_norm : ‖f (Sum.inl ())‖ = 1 := by
      by_contra hne0
      have hlt0 : ‖f (Sum.inl ())‖ < 1 := lt_of_le_of_ne (hbound_idx (Sum.inl ())) hne0
      have hstrict : ∑ idx : Unit ⊕ Fin m, ‖f idx‖ < unstrWeightSum G 0 := by
        rw [Fintype.sum_sum_type, hunstr0]
        simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
        exact add_lt_add_of_lt_of_le hlt0 (Finset.sum_le_sum fun j _ ↦ hbound_idx (Sum.inr j))
      linarith [hsum_f ▸ hatt]
    let ω : ℂ := f (Sum.inl ())
    refine ⟨ω, dG, h0_norm, hdGS, hdGball, ?_, ?_⟩
    · exact mulVec_eq_smul_of_inner_eq hx1 hy1 (hdGball.1 0) h0_norm rfl
    · intro j
      have hfj := finset_sum_norm_eq_iff f (Sum.inl ()) h0_norm hnorm_sum (Sum.inr j)
      have hwj : G.weight j 0 ≠ 0 := hassump.2.1 j
      have hinner_norm : ‖⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ‖ = 1 := by
        have h1 : ‖G.weight j 0‖ * ‖⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ‖ = ‖G.weight j 0‖ := by
          have h2 : ‖f (Sum.inr j)‖ = ‖G.weight j 0‖ := by
            by_contra hne
            have hlt : ‖f (Sum.inr j)‖ < ‖G.weight j 0‖ :=
              lt_of_le_of_ne (hbound_idx (Sum.inr j)) hne
            have hstrict : ∑ idx : Unit ⊕ Fin m, ‖f idx‖ < unstrWeightSum G 0 := by
              rw [Fintype.sum_sum_type, hunstr0]
              simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
              exact add_lt_add_of_le_of_lt (hbound_idx (Sum.inl ()))
                (Finset.sum_lt_sum (fun i _ ↦ hbound_idx (Sum.inr i)) ⟨j, Finset.mem_univ j, hlt⟩)
            linarith [hsum_f ▸ hatt]
          simpa [f, norm_mul] using h2
        exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hwj) (h1.trans (mul_one _).symm)
      have hinner_eq : ⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ = ω * csign (G.weight j 0) := by
        have h1 : G.weight j 0 * ⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ =
            ((‖G.weight j 0‖ : ℝ) : ℂ) * ω := by
          simpa [f, ω, norm_mul, hinner_norm] using hfj
        have h2 := congrArg (fun z : ℂ ↦ csign (G.weight j 0) * z) h1
        have hleft : csign (G.weight j 0) * (G.weight j 0 * ⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ) =
            ((‖G.weight j 0‖ : ℝ) : ℂ) * ⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ := by
          rw [← mul_assoc, csign_mul_self]
        rw [hleft] at h2
        have hnorm_ne : ((‖G.weight j 0‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hwj)
        apply mul_left_cancel₀ hnorm_ne
        calc ((‖G.weight j 0‖ : ℝ) : ℂ) * ⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ
            = csign (G.weight j 0) * (((‖G.weight j 0‖ : ℝ) : ℂ) * ω) := h2
          _ = ((‖G.weight j 0‖ : ℝ) : ℂ) * (ω * csign (G.weight j 0)) := by ring
      refine mulVec_eq_smul_of_inner_eq hx1 hy1 (hdGball.2 j) ?_ hinner_eq
      rw [norm_mul, h0_norm, norm_csign, mul_one]
  · rintro ⟨ω, dG, hω, hdGS, hdGball, hpoly0, hrat_eq⟩
    refine le_antisymm (scond_le_ucond hS.toIsRealCone G hassump.1 htrip) ?_
    rw [ucond_eq G hassump.1 htrip, scond_eq_scondVar hS.toIsRealCone G hassump.1 htrip,
      scondVar_def]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    have ⟨_, hbdd⟩ := scond_set_nonempty_bddAbove hS.zero_mem G 0 hx1 hy1
    refine le_csSup hbdd ⟨dG, hdGS, hdGball, ?_⟩
    have hynorm : ⟪y, y⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hy1]; norm_num
    have heval : (dG.evalAt G 0).toEuclideanLin x =
        (ω * ((unstrWeightSum G 0 : ℝ) : ℂ)) • y := by
      have hsplit : (dG.evalAt G 0).toEuclideanLin x =
          (dG.dPoly 0).toEuclideanLin x +
          ∑ j : Fin m, G.weight j 0 • (dG.dRat j).toEuclideanLin x := by
        apply WithLp.ofLp_injective 2
        ext i
        simp only [PerturbationTuple.evalAt_def, MatrixPolynomial.eval_def, Matrix.toLpLin_apply,
          Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.mulVec, dotProduct,
          PiLp.add_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
          pow_succ, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, add_mul,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hsplit, hpoly0]
      simp only [hrat_eq, smul_smul, ← Finset.sum_smul, ← add_smul]
      congr 1
      rw [hunstr0, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum, mul_add, mul_one,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc G.weight j 0 * (ω * csign (G.weight j 0))
          = ω * (G.weight j 0 * csign (G.weight j 0)) := by ring
        _ = ω * ((‖G.weight j 0‖ : ℝ) : ℂ) := by rw [self_mul_csign]
    rw [heval, inner_smul_right, hynorm, mul_one, norm_mul, hω, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (unstrWeightSum_pos G 0).le]

end Lemma31

/-! ### Section 3.1: Symmetric and Skew-Symmetric Structures (Theorems 3.3 and 3.4) -/

section SymmetricAndSkewSymmetric

variable {d m n : ℕ}

/-- **Theorem 3.3** (Section 3.1): For any rational matrix function $G(z)$ (in particular, a
symmetric RMF) and any normalized eigentriplet $(\lambda, x, y)$ satisfying Assumption `(2.1)`,
$$\kappa^{\mathrm{sym}}(\lambda, G) = \kappa(\lambda, G).$$ -/
theorem scond_symm_eq (G : RationalMatrixFunction d m n)
    {lam : ℂ} (hassump : G.SatisfiesAssumption lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y) :
    scond (symSet d m n) G lam x y = ucond G lam x y := by
  have ⟨_, hx1, hy1, _, _⟩ := htrip
  by_cases hlam : lam = 0
  · subst hlam
    rw [scond_zero_eq_ucond_iff symSet_isRealSubspace G hassump htrip]
    obtain ⟨A₀, hA₀_symm, hA₀_norm, hA₀x⟩ := exists_l2OpNorm_le_one_symm_mulVec_eq hx1 hy1
    have hE (j : Fin m) :=
      exists_l2OpNorm_le_one_symm_mulVec_eq hx1
        (show ‖(1 * csign (G.weight j 0)) • y‖ = 1 by
          rw [one_mul, norm_smul, norm_csign, hy1, mul_one])
    choose E hE_symm hE_norm hEx using hE
    refine ⟨1, ⟨fun _ ↦ A₀, E⟩, norm_one, ⟨fun _ ↦ hA₀_symm, hE_symm⟩,
      ⟨fun _ ↦ hA₀_norm, hE_norm⟩, ?_, hEx⟩
    simpa using hA₀x
  · rw [scond_eq_ucond_iff symSet_isRealSubspace G hlam hassump htrip]
    have hA (k : Fin (d + 1)) :=
      exists_l2OpNorm_le_one_symm_mulVec_eq hx1
        (show ‖(1 * csign (lam ^ k.1)) • y‖ = 1 by
          rw [one_mul, norm_smul, norm_csign, hy1, mul_one])
    have hE (j : Fin m) :=
      exists_l2OpNorm_le_one_symm_mulVec_eq hx1
        (show ‖(1 * csign (G.weight j lam)) • y‖ = 1 by
          rw [one_mul, norm_smul, norm_csign, hy1, mul_one])
    choose A hA_symm hA_norm hAx using hA
    choose E hE_symm hE_norm hEx using hE
    exact ⟨1, ⟨A, E⟩, norm_one, ⟨hA_symm, hE_symm⟩, ⟨hA_norm, hE_norm⟩, hAx, hEx⟩

/-- **Theorem 3.4** (Section 3.1): For any rational matrix function $G(z)$ (in
particular, a skew-symmetric RMF) and any normalized eigentriplet $(\lambda, x, y)$ at a simple
eigenvalue $\lambda$,
$$\kappa^{\mathrm{ssym}}(\lambda, G) = \sqrt{1 - |x^T y|^2}\,\kappa(\lambda, G).$$ -/
theorem scond_ssym_eq (G : RationalMatrixFunction d m n)
    {lam : ℂ} (hsimple : G.IsSimpleEigenvalue lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y) :
    scond (ssymSet d m n) G lam x y =
      Real.sqrt (1 - ‖⟪conjVec x, y⟫_ℂ‖ ^ 2) * ucond G lam x y := by
  have ⟨_, hx1, hy1, _, _⟩ := htrip
  let c : ℝ := Real.sqrt (1 - ‖⟪conjVec x, y⟫_ℂ‖ ^ 2)
  have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
  have hc_symm : Real.sqrt (1 - ‖⟪conjVec y, x⟫_ℂ‖ ^ 2) = c := by
    rw [inner_conjVec_symm y x]
  rw [ucond_eq G hsimple htrip,
    scond_eq_scondVar ssymSet_isRealSubspace.toIsRealCone G hsimple htrip,
    scondVar_def, mul_div_assoc']
  congr 1
  have ⟨hne, hbdd⟩ :=
    scond_set_nonempty_bddAbove ssymSet_isRealSubspace.zero_mem G lam hx1 hy1
  refine le_antisymm (csSup_le hne ?_) (le_csSup hbdd ?_)
  · rintro r ⟨dG, hdGS, hdGball, rfl⟩
    have hpoly_k (k : Fin (d + 1)) : ‖⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ‖ ≤ c := by
      rw [← hc_symm, ← mem_structuredBilinearImage_skewSymm_iff hx1 hy1]
      exact ⟨dG.dPoly k, hdGS.1 k, hdGball.1 k, rfl⟩
    have hrat_j (j : Fin m) : ‖⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ‖ ≤ c := by
      rw [← hc_symm, ← mem_structuredBilinearImage_skewSymm_iff hx1 hy1]
      exact ⟨dG.dRat j, hdGS.2 j, hdGball.2 j, rfl⟩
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
      _ ≤ (∑ k : Fin (d + 1), ‖lam‖ ^ k.1 * c) + (∑ j : Fin m, ‖G.weight j lam‖ * c) := by
          refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) (Finset.sum_le_sum fun j _ ↦ ?_)
          · rw [inner_smul_right, norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left (hpoly_k k) (by positivity)
          · rw [inner_smul_right, norm_mul]
            exact mul_le_mul_of_nonneg_left (hrat_j j) (norm_nonneg _)
      _ = c * unstrWeightSum G lam := by
          rw [unstrWeightSum_def, ← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, mul_comm]
  · have hc_mem : (c : ℂ) ∈ structuredBilinearImage {A | IsSkewSymm A} x y := by
      rw [mem_structuredBilinearImage_skewSymm_iff hx1 hy1, hc_symm, Complex.norm_real,
        Real.norm_of_nonneg hc_nonneg]
    obtain ⟨R, hR_skew, hR_norm, hRx⟩ := hc_mem
    let dG : PerturbationTuple d m n :=
      ⟨fun k ↦ csign (lam ^ k.1) • R, fun j ↦ csign (G.weight j lam) • R⟩
    refine ⟨dG, ⟨fun _ ↦ hR_skew.smul, fun _ ↦ hR_skew.smul⟩,
      ⟨fun k ↦ ?_, fun j ↦ ?_⟩, ?_⟩
    · rw [norm_smul, norm_csign, one_mul]; exact hR_norm
    · rw [norm_smul, norm_csign, one_mul]; exact hR_norm
    · have heval : (dG.evalAt G lam).toEuclideanLin x =
          (∑ k : Fin (d + 1), (lam ^ k.1 * csign (lam ^ k.1)) • R.toEuclideanLin x) +
          (∑ j : Fin m, (G.weight j lam * csign (G.weight j lam)) • R.toEuclideanLin x) := by
        apply WithLp.ofLp_injective 2
        ext i
        simp only [PerturbationTuple.evalAt_def, MatrixPolynomial.eval_def, dG,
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
      rw [heval, inner_add_right, inner_sum (𝕜 := ℂ), inner_sum (𝕜 := ℂ)]
      simp only [inner_smul_right, hRx, self_mul_csign, norm_pow]
      have hsum_eq :
          (∑ k : Fin (d + 1), ((‖lam‖ ^ k.1 : ℝ) : ℂ) * (c : ℂ)) +
          (∑ j : Fin m, ((‖G.weight j lam‖ : ℝ) : ℂ) * (c : ℂ)) =
          ((c * unstrWeightSum G lam : ℝ) : ℂ) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, mul_comm, unstrWeightSum_def]
        simp
      rw [hsum_eq, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hc_nonneg (unstrWeightSum_pos G lam).le)]

/-- **Theorem 3.4 (equality case)** (Section 3.1): Under Assumption `(2.1)`,
$\kappa^{\mathrm{ssym}}(\lambda, G) = \kappa(\lambda, G)$ if and only if $x^T y = 0$. -/
theorem scond_ssym_eq_ucond_iff (G : RationalMatrixFunction d m n)
    {lam : ℂ} (hassump : G.SatisfiesAssumption lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y) :
    scond (ssymSet d m n) G lam x y = ucond G lam x y ↔ ⟪conjVec x, y⟫_ℂ = 0 := by
  rw [scond_ssym_eq G hassump.1 htrip]
  have hu_pos : 0 < ucond G lam x y := ucond_pos G hassump.1 htrip
  constructor
  · intro heq
    have hc1 : Real.sqrt (1 - ‖⟪conjVec x, y⟫_ℂ‖ ^ 2) = 1 :=
      mul_right_cancel₀ hu_pos.ne' (heq.trans (one_mul _).symm)
    have hsub1 : 1 - ‖⟪conjVec x, y⟫_ℂ‖ ^ 2 = 1 := by
      have hsq := congrArg (fun r : ℝ ↦ r ^ 2) hc1
      have hnonneg : 0 ≤ 1 - ‖⟪conjVec x, y⟫_ℂ‖ ^ 2 := by
        have hcs := norm_inner_le_norm (𝕜 := ℂ) (conjVec x) y
        rw [norm_conjVec, htrip.2.1, htrip.2.2.1, mul_one] at hcs
        nlinarith [norm_nonneg ⟪conjVec x, y⟫_ℂ]
      rw [Real.sq_sqrt hnonneg, one_pow] at hsq
      exact hsq
    have hnorm0 : ‖⟪conjVec x, y⟫_ℂ‖ = 0 := by nlinarith [norm_nonneg ⟪conjVec x, y⟫_ℂ]
    exact norm_eq_zero.mp hnorm0
  · intro horth
    simp [horth]

end SymmetricAndSkewSymmetric

end Papers.arxiv_2509_21101
