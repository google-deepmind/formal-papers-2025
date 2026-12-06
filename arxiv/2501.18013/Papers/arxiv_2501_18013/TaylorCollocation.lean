module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Burcu Gürbüz, Aytül Gökçe, and Mahmut
   Modanlı, "A comprehensive numerical investigation of a coupled mathematical model of neuronal
   excitability", arXiv:2501.18013v1, https://arxiv.org/abs/2501.18013. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18013.Model
public import Mathlib.Analysis.Calculus.Taylor

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Taylor Polynomial Collocation Method and Convergence Analysis (Section 3)

Formalization of the truncated Taylor polynomial collocation method and convergence error analysis
from Section 3 (lines 304–483) of Burcu Gürbüz, Aytül Gökçe, and Mahmut
Modanlı, *A comprehensive numerical investigation of a coupled mathematical model of neuronal
excitability* (`arXiv:2501.18013v1`).

## Main declarations

- **Collocation grid, Taylor polynomial approximation, and operational matrix**:
  `Papers.arxiv_2501_18013.collocationNode`, `Papers.arxiv_2501_18013.taylorApproxPoly`,
  `Papers.arxiv_2501_18013.monomialRow`, `Papers.arxiv_2501_18013.diffShiftMatrix`,
  `Papers.arxiv_2501_18013.collocationMatrix`,
  `Papers.arxiv_2501_18013.monomialRow_mul_diffShiftMatrix`,
  `Papers.arxiv_2501_18013.taylorApproxPoly_deriv_eq`.
- **Algebraic nonlinear matrix representation, square collocation system, and benchmark witness**:
  `Papers.arxiv_2501_18013.polyMulCoeff`, `Papers.arxiv_2501_18013.IsTaylorCollocationSolution`,
  `Papers.arxiv_2501_18013.isTaylorCollocationSolution_iff_fhnField`,
  `Papers.arxiv_2501_18013.isTaylorCollocationSolution_iff_collocationMatrix`,
  `Papers.arxiv_2501_18013.benchmark_taylorCollocation_N1_existsUnique`.
- **Convergence theorem (Theorem 1, repaired) and Corollaries 2–3**:
  `Papers.arxiv_2501_18013.exactTaylorPoly`,
  `Papers.arxiv_2501_18013.taylorCollocation_error_bound`,
  `Papers.arxiv_2501_18013.taylorCollocation_exact_on_poly`,
  `Papers.arxiv_2501_18013.isTaylorCollocationSolution_of_poly_fhnField`,
  `Papers.arxiv_2501_18013.taylorCollocation_exactCoeff_eq_taylor`,
  `Papers.arxiv_2501_18013.taylorCollocation_error_bound_of_exactCoeff`,
  `Papers.arxiv_2501_18013.benchmark_taylorCollocation_N1_error_bound`.
- **Counterexamples (lines 371–372, 406–410, Eq. (19), and Corollary 3)**:
  `Papers.arxiv_2501_18013.fhnNonlin_paperLine371_counterexample`,
  `Papers.arxiv_2501_18013.taylorCollocation_paperEqC1_counterexample`,
  `Papers.arxiv_2501_18013.taylorCollocation_paperCorollary2_counterexample`.

## Source correspondence

- Eqs. (10)–(12) (lines 311–323): `collocationNode`, `taylorApproxPoly`.
- Eqs. (13)–(18) (lines 325–423): `monomialRow`, `diffShiftMatrix`,
  `collocationMatrix`, `monomialRow_mul_diffShiftMatrix`, `taylorApproxPoly_deriv_eq`,
  `polyMulCoeff`, `IsTaylorCollocationSolution`, `isTaylorCollocationSolution_iff_fhnField`,
  `isTaylorCollocationSolution_iff_collocationMatrix`,
  `benchmark_taylorCollocation_N1_existsUnique`, `fhnNonlin_paperLine371_counterexample`.
- Theorem 1 (Eq. (19), lines 428–475):
  `taylorCollocation_error_bound`, `taylorCollocation_paperEqC1_counterexample`,
  `benchmark_taylorCollocation_N1_error_bound`.
- Corollaries 2–3 (lines 476–482): `taylorCollocation_exact_on_poly`,
  `isTaylorCollocationSolution_of_poly_fhnField`, `taylorCollocation_exactCoeff_eq_taylor`,
  `taylorCollocation_error_bound_of_exactCoeff`,
  `taylorCollocation_paperCorollary2_counterexample`.
-/

public section

open Filter Matrix Set
open scoped BigOperators Nat

namespace Papers.arxiv_2501_18013

/-! ### 1. Collocation Grid, Truncated Taylor Polynomials, and Operational Matrix -/

section CollocationDefs

/-- Uniform collocation nodes `t_i = d + ((e - d) / N) * i` for `i : Fin (N + 1)`
(Eq. (12)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def collocationNode (d e : ℝ) (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  d + ((e - d) / (N : ℝ)) * (i : ℝ)

theorem collocationNode_def (d e : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    collocationNode d e N i = d + ((e - d) / (N : ℝ)) * (i : ℝ) := rfl

@[simp, grind =]
theorem collocationNode_zero (d e : ℝ) (N : ℕ) :
    collocationNode d e N 0 = d := by
  simp [collocationNode_def]

@[simp, grind =]
theorem collocationNode_last {d e : ℝ} {N : ℕ} (hN : 0 < N) :
    collocationNode d e N (Fin.last N) = e := by
  simp only [collocationNode_def, Fin.val_last]
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
  ring

/-- Endpoints and ordering of the collocation grid on `[d, e]` when `d ≤ e`. -/
theorem collocationNode_mem_Icc {d e : ℝ} (hde : d ≤ e) (N : ℕ) (i : Fin (N + 1)) :
    collocationNode d e N i ∈ Set.Icc d e := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Fin.eq_zero i, collocationNode_zero]
    exact Set.left_mem_Icc.mpr hde
  · rw [Set.mem_Icc, collocationNode_def]
    have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hi_le : (i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
    constructor
    · have h1 : 0 ≤ ((e - d) / (N : ℝ)) * (i : ℝ) := by positivity
      linarith
    · have h1 : ((e - d) / (N : ℝ)) * (i : ℝ) ≤ ((e - d) / (N : ℝ)) * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hi_le (div_nonneg (sub_nonneg.mpr hde) hpos.le)
      rw [div_mul_cancel₀ _ hpos.ne'] at h1
      linarith

/-- Strict monotonicity of the collocation grid `i ↦ collocationNode d e N i` when `d < e`. -/
theorem strictMono_collocationNode {d e : ℝ} (hde : d < e) (N : ℕ) :
    StrictMono (collocationNode d e N) := by
  intro i j hij
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · omega
  · have hpos : (0 : ℝ) < (e - d) / (N : ℝ) := div_pos (sub_pos.mpr hde) (Nat.cast_pos.mpr hN)
    simp only [collocationNode_def, add_lt_add_iff_left]
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) hpos

/-- Truncated degree-`N` polynomial centered at `c`, `u_N(t) = ∑ n : Fin (N + 1), a n * (t - c) ^ n`
(Eq. (10)). -/
@[expose, nolint defsWithUnderscore]
def taylorApproxPoly {N : ℕ} (a : Fin (N + 1) → ℝ) (c t : ℝ) : ℝ :=
  ∑ n : Fin (N + 1), a n * (t - c) ^ (n : ℕ)

theorem taylorApproxPoly_def {N : ℕ} (a : Fin (N + 1) → ℝ) (c t : ℝ) :
    taylorApproxPoly a c t = ∑ n : Fin (N + 1), a n * (t - c) ^ (n : ℕ) := rfl

@[simp, grind =]
theorem taylorApproxPoly_at_center {N : ℕ} (a : Fin (N + 1) → ℝ) (c : ℝ) :
    taylorApproxPoly a c c = a 0 := by
  rw [taylorApproxPoly_def, Fin.sum_univ_succ]
  simp

/-- Monomial basis row vector `T(t) = [1, t, t^2, ..., t^N]` (`T(t) : Fin (N + 1) → ℝ`). -/
@[expose, nolint defsWithUnderscore] def monomialRow (N : ℕ) (t : ℝ) : Fin (N + 1) → ℝ :=
  fun n ↦ t ^ (n : ℕ)

theorem monomialRow_def (N : ℕ) (t : ℝ) :
    monomialRow N t = fun n : Fin (N + 1) ↦ t ^ (n : ℕ) := rfl

@[simp, grind =]
theorem monomialRow_apply (N : ℕ) (t : ℝ) (n : Fin (N + 1)) :
    monomialRow N t n = t ^ (n : ℕ) := rfl

/-- Operational differentiation matrix `B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ` from
Eq. (13), with `B i j = j` if `i + 1 = j` and `0` otherwise. -/
@[expose, nolint defsWithUnderscore]
def diffShiftMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j : Fin (N + 1) ↦ if (i : ℕ) + 1 = (j : ℕ) then (j : ℝ) else 0

theorem diffShiftMatrix_def (N : ℕ) :
    diffShiftMatrix N =
      Matrix.of fun i j : Fin (N + 1) ↦ if (i : ℕ) + 1 = (j : ℕ) then (j : ℝ) else 0 := rfl

@[simp, grind =]
theorem diffShiftMatrix_apply (N : ℕ) (i j : Fin (N + 1)) :
    diffShiftMatrix N i j = if (i : ℕ) + 1 = (j : ℕ) then (j : ℝ) else 0 := rfl

/-- Collocation monomial matrix `T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ` whose `i`-th row is
`monomialRow N (collocationNode d e N i)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def collocationMatrix (d e : ℝ) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i ↦ monomialRow N (collocationNode d e N i)

theorem collocationMatrix_def (d e : ℝ) (N : ℕ) :
    collocationMatrix d e N = Matrix.of fun i ↦ monomialRow N (collocationNode d e N i) := rfl

@[simp, grind =]
theorem collocationMatrix_apply (d e : ℝ) (N : ℕ) (i j : Fin (N + 1)) :
    collocationMatrix d e N i j = (collocationNode d e N i) ^ (j : ℕ) := rfl

/-- Multiplying the collocation matrix `collocationMatrix d e N` by coefficient vector `a` evaluates
the degree-`N` polynomial `taylorApproxPoly a 0` at every collocation node `t_i`, and multiplying
by `collocationMatrix d e N * diffShiftMatrix N` evaluates its derivative at `t_i`. -/
theorem collocationMatrix_mulVec_eq (d e : ℝ) (N : ℕ) (a : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (collocationMatrix d e N *ᵥ a) i = taylorApproxPoly a 0 (collocationNode d e N i) ∧
    ((collocationMatrix d e N * diffShiftMatrix N) *ᵥ a) i =
      (monomialRow N (collocationNode d e N i) ᵥ* diffShiftMatrix N) ⬝ᵥ a := by
  constructor
  · simp only [Matrix.mulVec, dotProduct, collocationMatrix_apply, taylorApproxPoly_def, sub_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · rw [← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, monomialRow_apply, collocationMatrix_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Key operational differentiation identity (Eq. (13)):
`(T(t) * B)_j = j * t^(j - 1)` for `j > 0`, and `0` for `j = 0`. -/
theorem monomialRow_mul_diffShiftMatrix (N : ℕ) (t : ℝ) (j : Fin (N + 1)) :
    (monomialRow N t ᵥ* diffShiftMatrix N) j =
      if (j : ℕ) = 0 then 0 else (j : ℝ) * t ^ ((j : ℕ) - 1) := by
  rw [Matrix.vecMul_eq_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj_pos
  · simp only [hj0, ↓reduceIte, diffShiftMatrix_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp
  · have hj_ne : (j : ℕ) ≠ 0 := hj_pos.ne'
    have hidx : ((j : ℕ) - 1) < N + 1 := by omega
    let i0 : Fin (N + 1) := ⟨(j : ℕ) - 1, hidx⟩
    rw [Finset.sum_eq_single i0]
    · have hi0 : (i0 : ℕ) + 1 = (j : ℕ) := Nat.sub_add_cancel hj_pos
      simp only [i0, monomialRow_apply, diffShiftMatrix_apply, hi0, ↓reduceIte, hj_ne]
      rw [mul_comm]
    · intro i _ hi
      have hne : (i : ℕ) + 1 ≠ (j : ℕ) := by
        intro heq
        apply hi
        ext
        exact Nat.eq_sub_of_add_eq heq
      simp [diffShiftMatrix_apply, hne]
    · intro hmem
      exact (hmem (Finset.mem_univ i0)).elim

/-- Dot product with `monomialRow N (t - c)` recovers `taylorApproxPoly a c t`. -/
theorem taylorApproxPoly_eq_dotProduct {N : ℕ} (a : Fin (N + 1) → ℝ) (c t : ℝ) :
    taylorApproxPoly a c t = monomialRow N (t - c) ⬝ᵥ a := by
  simp only [taylorApproxPoly_def, dotProduct, monomialRow_apply, mul_comm]

@[simp, grind =]
theorem taylorApproxPoly_zero_eq_dotProduct {N : ℕ} (a : Fin (N + 1) → ℝ) (t : ℝ) :
    taylorApproxPoly a 0 t = monomialRow N t ⬝ᵥ a := by
  simpa only [sub_zero] using taylorApproxPoly_eq_dotProduct a 0 t

/-- Exact derivative of the truncated Taylor polynomial `t ↦ taylorApproxPoly a c t`, expressed via
`diffShiftMatrix N` (Eq. (13)). -/
theorem hasDerivAt_taylorApproxPoly {N : ℕ} (a : Fin (N + 1) → ℝ) (c t : ℝ) :
    HasDerivAt (taylorApproxPoly a c) ((monomialRow N (t - c) ᵥ* diffShiftMatrix N) ⬝ᵥ a) t := by
  have hterm : ∀ n : Fin (N + 1),
      HasDerivAt (fun s : ℝ ↦ a n * (s - c) ^ (n : ℕ))
        (a n * (if (n : ℕ) = 0 then 0 else (n : ℝ) * (t - c) ^ ((n : ℕ) - 1))) t := by
    intro n
    rcases Nat.eq_zero_or_pos (n : ℕ) with hn0 | hn_pos
    · simpa [hn0] using hasDerivAt_const t (a n)
    · have hd := (((hasDerivAt_id t).sub_const c).pow (n : ℕ)).const_mul (a n)
      refine hd.congr_deriv ?_
      simp [hn_pos.ne']
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun n _ ↦ hterm n)
  refine hsum.congr_deriv ?_
  simp only [dotProduct, monomialRow_mul_diffShiftMatrix]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_comm]

/-- Equational form of the derivative of `taylorApproxPoly a c` (Eq. (13)). -/
theorem taylorApproxPoly_deriv_eq {N : ℕ} (a : Fin (N + 1) → ℝ) (c t : ℝ) :
    deriv (taylorApproxPoly a c) t = (monomialRow N (t - c) ᵥ* diffShiftMatrix N) ⬝ᵥ a :=
  (hasDerivAt_taylorApproxPoly a c t).deriv

/-- Exact iterated derivative formula for `taylorApproxPoly a c` at its center `c`: for every
`n < N + 1`, `iteratedDeriv n (taylorApproxPoly a c) c = n ! * a ⟨n, hn⟩`. -/
theorem iteratedDeriv_taylorApproxPoly_center {N : ℕ} (a : Fin (N + 1) → ℝ) (c : ℝ)
    {n : ℕ} (hn : n < N + 1) :
    iteratedDeriv n (taylorApproxPoly a c) c = (n ! : ℝ) * a ⟨n, hn⟩ := by
  have hpoly : taylorApproxPoly a c =
      ∑ k : Fin (N + 1), fun t : ℝ ↦ a k * (t - c) ^ (k : ℕ) := by
    ext t
    simp only [taylorApproxPoly_def, Finset.sum_apply]
  rw [hpoly, iteratedDeriv_sum (fun k _ ↦ by fun_prop)]
  rw [Finset.sum_eq_single ⟨n, hn⟩]
  · have htr : (fun t : ℝ ↦ a ⟨n, hn⟩ * (t - c) ^ n) =
        fun t ↦ a ⟨n, hn⟩ * (fun y : ℝ ↦ y ^ n) (t - c) := rfl
    rw [htr, iteratedDeriv_const_mul_field]
    have hcomp : (iteratedDeriv n fun z : ℝ ↦ (fun y : ℝ ↦ y ^ n) (z - c)) =
        fun t ↦ iteratedDeriv n (fun y : ℝ ↦ y ^ n) (t - c) :=
      iteratedDeriv_comp_sub_const n (fun y : ℝ ↦ y ^ n) c
    rw [hcomp]
    dsimp only
    rw [sub_self, iteratedDeriv_fun_pow_zero]
    simp [mul_comm]
  · intro k _ hkne
    have hval : (k : ℕ) ≠ n := fun h ↦ hkne (Fin.ext h)
    have htr : (fun t : ℝ ↦ a k * (t - c) ^ (k : ℕ)) =
        fun t ↦ a k * (fun y : ℝ ↦ y ^ (k : ℕ)) (t - c) := rfl
    rw [htr, iteratedDeriv_const_mul_field]
    have hcomp : (iteratedDeriv n fun z : ℝ ↦ (fun y : ℝ ↦ y ^ (k : ℕ)) (z - c)) =
        fun t ↦ iteratedDeriv n (fun y : ℝ ↦ y ^ (k : ℕ)) (t - c) :=
      iteratedDeriv_comp_sub_const n (fun y : ℝ ↦ y ^ (k : ℕ)) c
    rw [hcomp]
    dsimp only
    rw [sub_self, iteratedDeriv_fun_pow_zero]
    simp [hval.symm]
  · intro hmem
    exact (hmem (Finset.mem_univ (⟨n, hn⟩ : Fin (N + 1)))).elim

end CollocationDefs

/-! ### 2. Nonlinear Collocation System and Polynomial Representation -/

section NonlinearSystem

/-- Exact coefficient of `t ^ m` in the product of two finite power sums of degree `≤ N`:
`(∑ i ≤ N, p_i t^i) * (∑ j ≤ N, q_j t^j) = ∑ m ≤ 2N, (∑_{i+j=m} p_i q_j) t^m`. -/
@[expose, nolint defsWithUnderscore]
def polyMulCoeff {N : ℕ} (p q : Fin (N + 1) → ℝ) (m : ℕ) : ℝ :=
  ∑ i : Fin (N + 1), if h : (i : ℕ) ≤ m ∧ m - (i : ℕ) < N + 1 then
    p i * q ⟨m - (i : ℕ), h.2⟩ else 0

theorem polyMulCoeff_def {N : ℕ} (p q : Fin (N + 1) → ℝ) (m : ℕ) :
    polyMulCoeff p q m =
      ∑ i : Fin (N + 1), if h : (i : ℕ) ≤ m ∧ m - (i : ℕ) < N + 1 then
        p i * q ⟨m - (i : ℕ), h.2⟩ else 0 := rfl

/-- Exact Cauchy product expansion verifying `polyMulCoeff` agrees with multiplying two
`taylorApproxPoly` functions. -/
theorem taylorApproxPoly_mul_eq_sum {N : ℕ} (p q : Fin (N + 1) → ℝ) (c t : ℝ) :
    taylorApproxPoly p c t * taylorApproxPoly q c t =
      ∑ m ∈ Finset.range (2 * N + 1), polyMulCoeff p q m * (t - c) ^ m := by
  simp only [taylorApproxPoly_def, polyMulCoeff_def, Finset.sum_mul, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit : ∑ m ∈ Finset.range (2 * N + 1),
      (if h : (i : ℕ) ≤ m ∧ m - (i : ℕ) < N + 1 then p i * q ⟨m - (i : ℕ), h.2⟩ else 0) *
        (t - c) ^ m =
      ∑ m ∈ Finset.image (fun j : Fin (N + 1) ↦ (i : ℕ) + (j : ℕ)) Finset.univ,
        (if h : (i : ℕ) ≤ m ∧ m - (i : ℕ) < N + 1 then p i * q ⟨m - (i : ℕ), h.2⟩ else 0) *
          (t - c) ^ m := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro m hm
      rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩
      have hi : (i : ℕ) < N + 1 := i.isLt
      have hj : (j : ℕ) < N + 1 := j.isLt
      exact Finset.mem_range.mpr (by omega)
    · intro m _ hm
      have hnot : ¬ ((i : ℕ) ≤ m ∧ m - (i : ℕ) < N + 1) := by
        rintro ⟨hi_le, hm_lt⟩
        apply hm
        refine Finset.mem_image.mpr ⟨⟨m - (i : ℕ), hm_lt⟩, Finset.mem_univ _, ?_⟩
        exact Nat.add_sub_of_le hi_le
      rw [dite_eq_right (fun h ↦ (hnot h).elim), zero_mul]
  rw [hsplit, Finset.sum_image (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_lt : (j : ℕ) < N + 1 := j.isLt
  have hcond : (i : ℕ) ≤ (i : ℕ) + (j : ℕ) ∧ (i : ℕ) + (j : ℕ) - (i : ℕ) < N + 1 :=
    ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; exact hj_lt⟩
  rw [dite_eq_left hcond]
  have hfin : (⟨(i : ℕ) + (j : ℕ) - (i : ℕ), hcond.2⟩ : Fin (N + 1)) = j := by
    ext; exact Nat.add_sub_cancel_left _ _
  rw [hfin, pow_add]
  ring

/-- Exact polynomial matrix representation of `f(v_N(t), a)` (corrected line 371 of `fhnbg.tex`,
restoring the missing `+ v_N(t) ^ 2` term), expressing `fhnNonlin paramA (taylorApproxPoly a₁ 0 t)`
as a finite linear combination of monomials `t ^ m` for `m ≤ 3 * N` via `polyMulCoeff` and
`monomialRow`. -/
theorem fhnNonlin_taylorApproxPoly_eq_sum {N : ℕ} (paramA : ℝ) (a₁ : Fin (N + 1) → ℝ) (t : ℝ) :
    fhnNonlin paramA (taylorApproxPoly a₁ 0 t) =
      -(∑ m ∈ Finset.range (2 * N + 1),
          (polyMulCoeff a₁ a₁ m * t ^ m) * taylorApproxPoly a₁ 0 t) +
        (1 + paramA) * ∑ m ∈ Finset.range (2 * N + 1), polyMulCoeff a₁ a₁ m * t ^ m -
          paramA * (monomialRow N t ⬝ᵥ a₁) := by
  have hsq : taylorApproxPoly a₁ 0 t ^ 2 =
      ∑ m ∈ Finset.range (2 * N + 1), polyMulCoeff a₁ a₁ m * t ^ m := by
    rw [sq, taylorApproxPoly_mul_eq_sum]
    simp only [sub_zero]
  have hcube : taylorApproxPoly a₁ 0 t ^ 3 =
      ∑ m ∈ Finset.range (2 * N + 1),
        (polyMulCoeff a₁ a₁ m * t ^ m) * taylorApproxPoly a₁ 0 t := by
    rw [pow_succ, hsq, Finset.sum_mul]
  rw [fhnNonlin_eq_poly, hcube, hsq, taylorApproxPoly_zero_eq_dotProduct]

/-- Square `(2 * N + 2)`-equation Taylor collocation residual system
(Eqs. (13)–(18), line 419): for `0 < N`, the last collocation row (`Fin.last N`)
in Eq. (16) is replaced by the initial conditions `(v_N(0), ω_N(0)) = (v₀, ω₀)`
(`a₁ 0 = v₀ ∧ a₂ 0 = ω₀`), leaving the `N` collocation nodes
`t_i = collocationNode d e N i.castSucc` (`i : Fin N`). -/
@[expose, nolint defsWithUnderscore]
def IsTaylorCollocationSolution (paramA μ γ I d e v₀ ω₀ : ℝ) (N : ℕ)
    (a₁ a₂ : Fin (N + 1) → ℝ) : Prop :=
  0 < N ∧ a₁ 0 = v₀ ∧ a₂ 0 = ω₀ ∧
  ∀ i : Fin N,
    let t := collocationNode d e N i.castSucc
    (monomialRow N t ᵥ* diffShiftMatrix N) ⬝ᵥ a₁ =
      (fhnNonlin paramA (monomialRow N t ⬝ᵥ a₁) - monomialRow N t ⬝ᵥ a₂ + I) / μ ∧
    (monomialRow N t ᵥ* diffShiftMatrix N) ⬝ᵥ a₂ =
      monomialRow N t ⬝ᵥ a₁ - γ * (monomialRow N t ⬝ᵥ a₂)

theorem isTaylorCollocationSolution_iff (paramA μ γ I d e v₀ ω₀ : ℝ) (N : ℕ)
    (a₁ a₂ : Fin (N + 1) → ℝ) :
    IsTaylorCollocationSolution paramA μ γ I d e v₀ ω₀ N a₁ a₂ ↔
      0 < N ∧ a₁ 0 = v₀ ∧ a₂ 0 = ω₀ ∧
      ∀ i : Fin N,
        let t := collocationNode d e N i.castSucc
        deriv (taylorApproxPoly a₁ 0) t =
          (fhnNonlin paramA (taylorApproxPoly a₁ 0 t) - taylorApproxPoly a₂ 0 t + I) / μ ∧
        deriv (taylorApproxPoly a₂ 0) t =
          taylorApproxPoly a₁ 0 t - γ * taylorApproxPoly a₂ 0 t := by
  simp only [IsTaylorCollocationSolution, taylorApproxPoly_deriv_eq, sub_zero,
    taylorApproxPoly_zero_eq_dotProduct]

/-- Exact equivalence between `IsTaylorCollocationSolution` and evaluating `fhnField` along the
polynomial pair `(v_N, ω_N)` at the `N` retained collocation nodes `t_i` (`i : Fin N`). -/
theorem isTaylorCollocationSolution_iff_fhnField {paramA μ γ I d e v₀ ω₀ : ℝ} {N : ℕ}
    (a₁ a₂ : Fin (N + 1) → ℝ) :
    IsTaylorCollocationSolution paramA μ γ I d e v₀ ω₀ N a₁ a₂ ↔
      0 < N ∧
      taylorApproxPoly a₁ 0 0 = v₀ ∧
      taylorApproxPoly a₂ 0 0 = ω₀ ∧
      ∀ i : Fin N,
        let t := collocationNode d e N i.castSucc
        (deriv (taylorApproxPoly a₁ 0) t, deriv (taylorApproxPoly a₂ 0) t) =
          fhnField paramA μ γ I (taylorApproxPoly a₁ 0 t, taylorApproxPoly a₂ 0 t) := by
  rw [isTaylorCollocationSolution_iff]
  simp only [taylorApproxPoly_at_center, fhnField_def, Prod.ext_iff]

/-- Matrix form of `IsTaylorCollocationSolution` via `collocationMatrix` and
`diffShiftMatrix` (Eqs. (15)–(17), line 419). -/
theorem isTaylorCollocationSolution_iff_collocationMatrix {paramA μ γ I d e v₀ ω₀ : ℝ} {N : ℕ}
    (a₁ a₂ : Fin (N + 1) → ℝ) :
    IsTaylorCollocationSolution paramA μ γ I d e v₀ ω₀ N a₁ a₂ ↔
      0 < N ∧
      a₁ 0 = v₀ ∧ a₂ 0 = ω₀ ∧
      ∀ i : Fin N,
        let idx := i.castSucc
        ((collocationMatrix d e N * diffShiftMatrix N) *ᵥ a₁) idx =
          (fhnNonlin paramA ((collocationMatrix d e N *ᵥ a₁) idx) -
            (collocationMatrix d e N *ᵥ a₂) idx + I) / μ ∧
        ((collocationMatrix d e N * diffShiftMatrix N) *ᵥ a₂) idx =
          (collocationMatrix d e N *ᵥ a₁) idx - γ * (collocationMatrix d e N *ᵥ a₂) idx := by
  simp only [IsTaylorCollocationSolution, collocationMatrix_mulVec_eq,
    taylorApproxPoly_zero_eq_dotProduct]

/-- Non-vacuous intended-domain witness for `IsTaylorCollocationSolution`: at `N = 1` on `[0, 1]`
under the paper's benchmark parameters `(a, μ, γ) = (0.22, 0.008, 1.18)`, `I = 0.6`, and initial
conditions `(v₀, ω₀) = (0, -0.2)`, there exists a unique collocation solution `(a₁, a₂)` with
`a₁ = ![0, 100]` and `a₂ = ![-1/5, 59/250]`. -/
theorem benchmark_taylorCollocation_N1_existsUnique :
    let a : ℝ := 22 / 100
    let μ : ℝ := 8 / 1000
    let γ : ℝ := 118 / 100
    let I : ℝ := 6 / 10
    ∃! p : (Fin 2 → ℝ) × (Fin 2 → ℝ),
      IsTaylorCollocationSolution a μ γ I 0 1 0 (-1 / 5) 1 p.1 p.2 := by
  intro a μ γ I
  let a₁₀ : Fin 2 → ℝ := ![0, 100]
  let a₂₀ : Fin 2 → ℝ := ![-1 / 5, 59 / 250]
  refine ⟨(a₁₀, a₂₀), ?_, ?_⟩
  · refine ⟨by decide, by simp [a₁₀], by simp [a₂₀], fun i ↦ ?_⟩
    fin_cases i
    simp only [collocationNode_def, Fin.val_castSucc, Fin.val_zero, Nat.cast_zero, mul_zero,
      add_zero, dotProduct, monomialRow_mul_diffShiftMatrix, monomialRow_apply, Fin.sum_univ_succ,
      Fin.isValue, Fin.val_succ, ↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Nat.cast_one, add_tsub_cancel_right, pow_zero, mul_one, fhnNonlin_def,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_mul]
    norm_num [a, μ, γ, I, a₁₀, a₂₀]
  · rintro ⟨b₁, b₂⟩ ⟨_, hb10, hb20, hcoll⟩
    have h0 := hcoll 0
    simp only [collocationNode_def, Fin.val_castSucc, Fin.val_zero, Nat.cast_zero, mul_zero,
      add_zero, dotProduct, monomialRow_mul_diffShiftMatrix, monomialRow_apply, Fin.sum_univ_succ,
      Fin.isValue, Fin.val_succ, ↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Nat.cast_one, add_tsub_cancel_right, pow_zero, pow_one, mul_one, zero_mul,
      fhnNonlin_def, Finset.univ_eq_empty, Finset.sum_empty, one_mul] at h0
    have hb10' : b₁ 0 = 0 := hb10
    have hb20' : b₂ 0 = -1 / 5 := hb20
    have hb11 : b₁ 1 = 100 := by
      have hfst := h0.1
      rw [hb10', hb20'] at hfst
      norm_num [a, μ, γ, I] at hfst
      exact hfst
    have hb21 : b₂ 1 = 59 / 250 := by
      have hsnd := h0.2
      rw [hb10', hb20'] at hsnd
      norm_num [a, μ, γ, I] at hsnd
      exact hsnd
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · fin_cases i <;> [exact hb10'; exact hb11]
    · fin_cases i <;> [exact hb20'; exact hb21]

/-- Explicit counterexample to the nonlinear matrix formula on lines 371–372 of `fhnbg.tex`,
where `-v ^ 3 + a * v ^ 2 - a * v` omits the `+ v ^ 2` term from line 367 (`f(v, a) = v(a-v)(v-1)`):
at `v = 1/2` and `a = 0.22`, `f(1/2, 0.22) = +0.07` whereas `-v^3 + a v^2 - a v = -0.18`. -/
theorem fhnNonlin_paperLine371_counterexample :
    let a : ℝ := 22 / 100
    let v : ℝ := 1 / 2
    let paperLine371 : ℝ := -v ^ 3 + a * v ^ 2 - a * v
    paperLine371 ≠ fhnNonlin a v ∧ paperLine371 < 0 ∧ 0 < fhnNonlin a v := by
  intro a v paperLine371
  rw [fhnNonlin_eq_poly]
  norm_num [a, v, paperLine371]

end NonlinearSystem

/-! ### 3. Repaired Convergence Theorem (Theorem 1), Corollaries, and Counterexample -/

section ConvergenceAnalysis

/-- Exact Taylor polynomial of `u` of degree `N` centered at `c`, matching `taylorWithinEval` on
`ℝ` (`T_n(t)` in Theorem 1). -/
@[expose, nolint defsWithUnderscore]
noncomputable def exactTaylorPoly (u : ℝ → ℝ) (N : ℕ) (c t : ℝ) : ℝ :=
  ∑ n : Fin (N + 1), (iteratedDeriv (n : ℕ) u c / ((n : ℕ)! : ℝ)) * (t - c) ^ (n : ℕ)

theorem exactTaylorPoly_def (u : ℝ → ℝ) (N : ℕ) (c t : ℝ) :
    exactTaylorPoly u N c t =
      ∑ n : Fin (N + 1), (iteratedDeriv (n : ℕ) u c / ((n : ℕ)! : ℝ)) * (t - c) ^ (n : ℕ) := rfl

/-- Identification of `exactTaylorPoly u N c t` with Mathlib's `taylorWithinEval u N Set.univ c t`.
-/
theorem exactTaylorPoly_eq_taylorWithinEval (u : ℝ → ℝ) (N : ℕ) (c t : ℝ) :
    exactTaylorPoly u N c t = taylorWithinEval u N Set.univ c t := by
  rw [exactTaylorPoly_def, taylor_within_apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [iteratedDerivWithin_univ, smul_eq_mul]
  ring

private lemma max_iteratedDeriv_on_Icc {u : ℝ → ℝ} {d e : ℝ} (N : ℕ) (hde : d ≤ e)
    (hu : ∀ s ∈ Set.Icc d e, ContDiffAt ℝ (N + 1) u s) :
    ∃ ξ ∈ Set.Icc d e, ∀ s ∈ Set.Icc d e,
      |iteratedDeriv (N + 1) u s| ≤ |iteratedDeriv (N + 1) u ξ| := by
  rcases eq_or_lt_of_le hde with rfl | hlt
  · refine ⟨d, Set.left_mem_Icc.mpr le_rfl, fun s hs ↦ ?_⟩
    have hsd : s = d := le_antisymm hs.2 hs.1
    rw [hsd]
  · have hcont : ContDiffOn ℝ ((N + 1 : ℕ) : WithTop ℕ∞) u (Set.Icc d e) := by
      intro s hs
      exact ((hu s hs).of_le (le_of_eq (by push_cast; rfl))).contDiffWithinAt
    have hcd : ContinuousOn (iteratedDerivWithin (N + 1) u (Set.Icc d e)) (Set.Icc d e) :=
      hcont.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hlt)
    have heq : Set.EqOn (iteratedDerivWithin (N + 1) u (Set.Icc d e))
        (iteratedDeriv (N + 1) u) (Set.Icc d e) := fun s hs ↦
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlt)
        ((hu s hs).of_le (le_of_eq (by push_cast; rfl))) hs
    have hcd2 : ContinuousOn (iteratedDeriv (N + 1) u) (Set.Icc d e) :=
      hcd.congr fun s hs ↦ (heq hs).symm
    obtain ⟨ξ, hξ_mem, hξ_max⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlt.le)
        (continuous_abs.comp_continuousOn hcd2)
    exact ⟨ξ, hξ_mem, fun s hs ↦ hξ_max hs⟩

/-- **Convergence Theorem (Theorem 1, uniform `L_∞([d, e])` repaired version)**:
if `u` is `C^{N+1}` at every point of `[d, e]` (`c ∈ [d, e]`) and `u_N(t) = taylorApproxPoly a c t`
with `a n = approxDeriv n / n !`, then there exists a uniform point `ξ ∈ [d, e]` (independent of
`t`) such that for every `t ∈ [d, e]`,
$$|u(t) - u_N(t)| \le \frac{M}{(N+1)!} |u^{(N+1)}(\xi)| +
  \left(\sum_{n=0}^N \frac{|t - c|^n}{n!}\right) \max_{0 \le n \le N} |e_n(c)|
  \le \frac{M}{(N+1)!} |u^{(N+1)}(\xi)| + (N + 1) L \max_{0 \le n \le N} |e_n(c)|,$$
where `M = max_{s ∈ [d, e]} |s - c|^(N + 1)`, `L = max_{n ≤ N} (max_{s ∈ [d, e]} |s - c|^n) / n!`,
and `e_n(c) = u^{(n)}(c) - approxDeriv n`. The uniform `ℓ¹` / `(N + 1) * L` weights repair
Eq. (19) / Eq. (21), which omitted the factor up to `N + 1` by writing `‖ℓ‖_∞`
instead of `‖ℓ‖_1`. -/
theorem taylorCollocation_error_bound {u : ℝ → ℝ} {d e c : ℝ} {N : ℕ}
    (hc : c ∈ Set.Icc d e)
    (hu : ∀ s ∈ Set.Icc d e, ContDiffAt ℝ (N + 1) u s)
    (approxDeriv : Fin (N + 1) → ℝ) :
    let a : Fin (N + 1) → ℝ := fun n ↦ approxDeriv n / ((n : ℕ)! : ℝ)
    let uN : ℝ → ℝ := taylorApproxPoly a c
    let M : ℝ := max (|d - c| ^ (N + 1)) (|e - c| ^ (N + 1))
    let errMax : ℝ := Finset.univ.sup' Finset.univ_nonempty
      fun n : Fin (N + 1) ↦ |iteratedDeriv (n : ℕ) u c - approxDeriv n|
    let ellLInfUniform : ℝ := Finset.univ.sup' Finset.univ_nonempty
      fun n : Fin (N + 1) ↦ max (|d - c| ^ (n : ℕ)) (|e - c| ^ (n : ℕ)) / ((n : ℕ)! : ℝ)
    ∃ ξ ∈ Set.Icc d e, ∀ t ∈ Set.Icc d e,
      let ellL1 : ℝ := ∑ n : Fin (N + 1), |t - c| ^ (n : ℕ) / ((n : ℕ)! : ℝ)
      |u t - uN t| ≤
        (M / ((N + 1)! : ℝ)) * |iteratedDeriv (N + 1) u ξ| + ellL1 * errMax ∧
      |u t - uN t| ≤
        (M / ((N + 1)! : ℝ)) * |iteratedDeriv (N + 1) u ξ| +
          ((N + 1 : ℝ) * ellLInfUniform) * errMax := by
  intro a uN M errMax ellLInfUniform
  have hde : d ≤ e := hc.1.trans hc.2
  obtain ⟨ξ, hξ_mem, hξ_max⟩ := max_iteratedDeriv_on_Icc N hde hu
  refine ⟨ξ, hξ_mem, fun t ht ↦ ?_⟩
  intro ellL1
  have htc_abs_le : |t - c| ≤ max |d - c| |e - c| := by
    rw [abs_le]
    constructor
    · have h1 : d - c ≤ t - c := sub_le_sub_right ht.1 c
      exact le_trans (neg_le_neg (le_max_of_le_left (neg_le_abs (d - c))))
        (by linarith [neg_le_abs (d - c)])
    · have h1 : t - c ≤ e - c := sub_le_sub_right ht.2 c
      exact h1.trans ((le_abs_self (e - c)).trans (le_max_right _ _))
  have hdiff_approx : |exactTaylorPoly u N c t - uN t| ≤ ellL1 * errMax := by
    have hsub : exactTaylorPoly u N c t - uN t =
        ∑ n : Fin (N + 1),
          (iteratedDeriv (n : ℕ) u c - approxDeriv n) * ((t - c) ^ (n : ℕ) / ((n : ℕ)! : ℝ)) := by
      simp only [exactTaylorPoly_def, uN, taylorApproxPoly_def, a, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [hsub]
    calc |∑ n : Fin (N + 1),
          (iteratedDeriv (n : ℕ) u c - approxDeriv n) * ((t - c) ^ (n : ℕ) / ((n : ℕ)! : ℝ))|
        ≤ ∑ n : Fin (N + 1),
            |(iteratedDeriv (n : ℕ) u c - approxDeriv n) *
              ((t - c) ^ (n : ℕ) / ((n : ℕ)! : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n : Fin (N + 1),
            |iteratedDeriv (n : ℕ) u c - approxDeriv n| *
              (|t - c| ^ (n : ℕ) / ((n : ℕ)! : ℝ)) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [abs_mul, abs_div, abs_pow, Nat.abs_cast]
      _ ≤ ∑ n : Fin (N + 1), errMax * (|t - c| ^ (n : ℕ) / ((n : ℕ)! : ℝ)) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Finset.le_sup'
            (f := fun k : Fin (N + 1) ↦ |iteratedDeriv (k : ℕ) u c - approxDeriv k|)
            (Finset.mem_univ n)
      _ = ellL1 * errMax := by rw [← Finset.mul_sum, mul_comm]
  have hL1_le : ellL1 ≤ (N + 1 : ℝ) * ellLInfUniform := by
    calc ellL1
        ≤ ∑ _n : Fin (N + 1), ellLInfUniform := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          have hpow_n : |t - c| ^ (n : ℕ) ≤ max (|d - c| ^ (n : ℕ)) (|e - c| ^ (n : ℕ)) := by
            rcases le_max_iff.mp htc_abs_le with hdl | hel
            · exact (pow_le_pow_left₀ (abs_nonneg _) hdl _).trans (le_max_left _ _)
            · exact (pow_le_pow_left₀ (abs_nonneg _) hel _).trans (le_max_right _ _)
          have hdiv_n :
              |t - c| ^ (n : ℕ) / ((n : ℕ)! : ℝ) ≤
                max (|d - c| ^ (n : ℕ)) (|e - c| ^ (n : ℕ)) / ((n : ℕ)! : ℝ) := by
            gcongr
          exact hdiv_n.trans (Finset.le_sup'
            (f := fun k : Fin (N + 1) ↦
              max (|d - c| ^ (k : ℕ)) (|e - c| ^ (k : ℕ)) / ((k : ℕ)! : ℝ))
            (Finset.mem_univ n))
      _ = (N + 1 : ℝ) * ellLInfUniform := by simp [Finset.sum_const, nsmul_eq_mul]
  have hrem_bound :
      |u t - exactTaylorPoly u N c t| ≤ (M / ((N + 1)! : ℝ)) * |iteratedDeriv (N + 1) u ξ| := by
    rcases eq_or_ne c t with rfl | hct
    · have heq : exactTaylorPoly u N c c = u c := by
        rw [exactTaylorPoly_eq_taylorWithinEval, taylorWithinEval_self]
      rw [heq, sub_self, abs_zero]
      positivity
    · have hcont : ContDiffOn ℝ (N + 1) u (Set.uIcc c t) := fun s hs ↦
        (hu s (Set.uIcc_subset_Icc hc ht hs)).contDiffWithinAt
      obtain ⟨η, hη_oo, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hct hcont
      have hη_mem : η ∈ Set.Icc d e :=
        Set.uIcc_subset_Icc hc ht (Set.uIoo_subset_uIcc_self hη_oo)
      have hpoly_eq : taylorWithinEval u N (Set.uIcc c t) c t = exactTaylorPoly u N c t := by
        rw [exactTaylorPoly_def, taylor_within_apply, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hct)
          ((hu c hc).of_le (by exact_mod_cast (Nat.le_of_lt_succ n.isLt).trans (Nat.le_succ N)))
          Set.left_mem_uIcc, smul_eq_mul]
        ring
      rw [hpoly_eq] at hlag
      have hpow_le : |t - c| ^ (N + 1) ≤ M := by
        rcases le_max_iff.mp htc_abs_le with hdl | hel
        · exact (pow_le_pow_left₀ (abs_nonneg _) hdl (N + 1)).trans (le_max_left _ _)
        · exact (pow_le_pow_left₀ (abs_nonneg _) hel (N + 1)).trans (le_max_right _ _)
      have hderiv_le : |iteratedDeriv (N + 1) u η| ≤ |iteratedDeriv (N + 1) u ξ| := hξ_max η hη_mem
      rw [hlag, abs_div, abs_mul, abs_pow, Nat.abs_cast]
      calc |iteratedDeriv (N + 1) u η| * |t - c| ^ (N + 1) / ((N + 1)! : ℝ)
          = (|t - c| ^ (N + 1) / ((N + 1)! : ℝ)) * |iteratedDeriv (N + 1) u η| := by ring
        _ ≤ (M / ((N + 1)! : ℝ)) * |iteratedDeriv (N + 1) u ξ| := by
            gcongr
  have htri : |u t - uN t| ≤ |u t - exactTaylorPoly u N c t| + |exactTaylorPoly u N c t - uN t| :=
    abs_sub_le _ _ _
  have herr_nonneg : 0 ≤ errMax :=
    le_trans (abs_nonneg _) (Finset.le_sup'
      (f := fun k : Fin (N + 1) ↦ |iteratedDeriv (k : ℕ) u c - approxDeriv k|)
      (Finset.mem_univ 0))
  exact ⟨htri.trans (add_le_add hrem_bound hdiff_approx),
    (htri.trans (add_le_add hrem_bound hdiff_approx)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right hL1_le herr_nonneg)
        (M / ((N + 1)! : ℝ) * |iteratedDeriv (N + 1) u ξ|))⟩

/-- Connecting `benchmark_taylorCollocation_N1_existsUnique` to `taylorCollocation_error_bound`:
for the unique `N = 1` collocation solution `a₁ = ![0, 100]`, `a₂ = ![-1/5, 59/250]` on `[0, 1]`
at `a = 0.22`, `μ = 0.008`, `γ = 1.18`, `I = 0.6`, `(v₀, ω₀) = (0, -0.2)`, the single retained
collocation node `t₀ = 0` enforces the exact ODE slope at `t = 0`. Consequently, any `C^2`
pair `(v, w)` on `[0, 1]` matching the initial conditions `(0, -0.2)` and the FHN ODE derivative
at `t = 0` (in particular, any `C^2` FHN ODE solution on `[0, 1]`) has zero coefficient error
`e_0(0) = e_1(0) = 0`, so `taylorCollocation_error_bound` yields the uniform Lagrange remainder
bounds `|v(t) - v_1(t)| ≤ (1 / 2) * |v''(ξ_v)|` and `|w(t) - ω_1(t)| ≤ (1 / 2) * |ω''(ξ_w)|`. -/
theorem benchmark_taylorCollocation_N1_error_bound :
    let a : ℝ := 22 / 100
    let μ : ℝ := 8 / 1000
    let γ : ℝ := 118 / 100
    let I : ℝ := 6 / 10
    let a₁ : Fin 2 → ℝ := ![0, 100]
    let a₂ : Fin 2 → ℝ := ![-1 / 5, 59 / 250]
    IsTaylorCollocationSolution a μ γ I 0 1 0 (-1 / 5) 1 a₁ a₂ ∧
    (∀ v w : ℝ → ℝ,
      v 0 = 0 → w 0 = -1 / 5 →
      HasDerivAt v ((fhnField a μ γ I (v 0, w 0)).1) 0 →
      HasDerivAt w ((fhnField a μ γ I (v 0, w 0)).2) 0 →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 v s ∧ ContDiffAt ℝ 2 w s) →
      (∃ ξv ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |v t - taylorApproxPoly a₁ 0 t| ≤ (1 / 2 : ℝ) * |iteratedDeriv 2 v ξv|) ∧
      (∃ ξw ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |w t - taylorApproxPoly a₂ 0 t| ≤ (1 / 2 : ℝ) * |iteratedDeriv 2 w ξw|)) := by
  intro a μ γ I a₁ a₂
  obtain ⟨⟨b₁, b₂⟩, _, hb_uniq⟩ := benchmark_taylorCollocation_N1_existsUnique
  have hcol : IsTaylorCollocationSolution a μ γ I 0 1 0 (-1 / 5) 1 a₁ a₂ := by
    refine ⟨by decide, by simp [a₁], by simp [a₂], fun i ↦ ?_⟩
    fin_cases i
    simp only [collocationNode_def, Fin.val_castSucc, Fin.val_zero, Nat.cast_zero, mul_zero,
      add_zero, dotProduct, monomialRow_mul_diffShiftMatrix, monomialRow_apply, Fin.sum_univ_succ,
      Fin.isValue, Fin.val_succ, ↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Nat.cast_one, add_tsub_cancel_right, pow_zero, mul_one, fhnNonlin_def,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_mul]
    norm_num [a, μ, γ, I, a₁, a₂]
  have _ : (a₁, a₂) = (b₁, b₂) := hb_uniq (a₁, a₂) hcol
  refine ⟨hcol, fun v w hv0 hw0 hdv0 hdw0 hcd ↦ ?_⟩
  let approx₁ : Fin 2 → ℝ := fun n ↦ ((n : ℕ)! : ℝ) * a₁ n
  let approx₂ : Fin 2 → ℝ := fun n ↦ ((n : ℕ)! : ℝ) * a₂ n
  have hcoeff₁ : ∀ n : Fin 2, iteratedDeriv (n : ℕ) v 0 = approx₁ n := by
    intro n
    fin_cases n
    · simp [approx₁, a₁, hv0]
    · simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, approx₁, a₁]
      rw [hdv0.deriv, fhnField_fst, hv0, hw0, fhnNonlin_zero]
      norm_num [a, μ, I]
  have hcoeff₂ : ∀ n : Fin 2, iteratedDeriv (n : ℕ) w 0 = approx₂ n := by
    intro n
    fin_cases n
    · simp [approx₂, a₂, hw0]
    · simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, approx₂, a₂]
      rw [hdw0.deriv, fhnField_snd, hv0, hw0]
      norm_num [γ]
  have ha₁_eq : taylorApproxPoly (fun n : Fin 2 ↦ approx₁ n / ((n : ℕ)! : ℝ)) 0 =
      taylorApproxPoly a₁ 0 := by
    ext t; simp only [taylorApproxPoly_def]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show approx₁ n / ((n : ℕ)! : ℝ) = a₁ n from
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  have ha₂_eq : taylorApproxPoly (fun n : Fin 2 ↦ approx₂ n / ((n : ℕ)! : ℝ)) 0 =
      taylorApproxPoly a₂ 0 := by
    ext t; simp only [taylorApproxPoly_def]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show approx₂ n / ((n : ℕ)! : ℝ) = a₂ n from
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  obtain ⟨ξv, hξv_mem, hξv⟩ := taylorCollocation_error_bound (u := v) (d := 0) (e := 1) (c := 0)
    (N := 1) ⟨le_rfl, zero_le_one⟩ (fun s hs ↦ (hcd s hs).1) approx₁
  obtain ⟨ξw, hξw_mem, hξw⟩ := taylorCollocation_error_bound (u := w) (d := 0) (e := 1) (c := 0)
    (N := 1) ⟨le_rfl, zero_le_one⟩ (fun s hs ↦ (hcd s hs).2) approx₂
  have herr₁ : (Finset.univ.sup' Finset.univ_nonempty
      fun n : Fin 2 ↦ |iteratedDeriv (n : ℕ) v 0 - approx₁ n|) = 0 := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun n _ ↦ ?_) ?_
    · rw [hcoeff₁ n, sub_self, abs_zero]
    · exact le_trans (abs_nonneg _)
        (Finset.le_sup' (f := fun k : Fin 2 ↦ |iteratedDeriv (k : ℕ) v 0 - approx₁ k|)
          (Finset.mem_univ 0))
  have herr₂ : (Finset.univ.sup' Finset.univ_nonempty
      fun n : Fin 2 ↦ |iteratedDeriv (n : ℕ) w 0 - approx₂ n|) = 0 := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun n _ ↦ ?_) ?_
    · rw [hcoeff₂ n, sub_self, abs_zero]
    · exact le_trans (abs_nonneg _)
        (Finset.le_sup' (f := fun k : Fin 2 ↦ |iteratedDeriv (k : ℕ) w 0 - approx₂ k|)
          (Finset.mem_univ 0))
  refine ⟨⟨ξv, hξv_mem, fun t ht ↦ ?_⟩, ⟨ξw, hξw_mem, fun t ht ↦ ?_⟩⟩
  · have hv1 := (hξv t ht).1
    rw [ha₁_eq, herr₁] at hv1
    norm_num only [Nat.reduceAdd, zero_sub, abs_neg, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, abs_one, one_pow, max_eq_right, zero_le_one, Nat.factorial_two,
      Nat.cast_ofNat, mul_zero, add_zero] at hv1
    exact hv1
  · have hw1 := (hξw t ht).1
    rw [ha₂_eq, herr₂] at hw1
    norm_num only [Nat.reduceAdd, zero_sub, abs_neg, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, abs_one, one_pow, max_eq_right, zero_le_one, Nat.factorial_two,
      Nat.cast_ofNat, mul_zero, add_zero] at hw1
    exact hw1

private example :
    let a : ℝ := 22 / 100
    let μ : ℝ := 8 / 1000
    let γ : ℝ := 118 / 100
    let I : ℝ := 6 / 10
    let a₁ : Fin 2 → ℝ := ![0, 100]
    let a₂ : Fin 2 → ℝ := ![-1 / 5, 59 / 250]
    let v : ℝ → ℝ := fun t ↦ 100 * t + t ^ 2
    let w : ℝ → ℝ := fun t ↦ -1 / 5 + (59 / 250) * t + t ^ 2
    v 0 = 0 ∧ w 0 = -1 / 5 ∧
    HasDerivAt v ((fhnField a μ γ I (v 0, w 0)).1) 0 ∧
    HasDerivAt w ((fhnField a μ γ I (v 0, w 0)).2) 0 ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 v s ∧ ContDiffAt ℝ 2 w s) ∧
    |v 1 - taylorApproxPoly a₁ 0 1| = 1 ∧
    |w 1 - taylorApproxPoly a₂ 0 1| = 1 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, fun s _ ↦ ⟨by fun_prop, by fun_prop⟩, ?_, ?_⟩
  · simpa [fhnField_fst, fhnNonlin_zero] using
      ((((hasDerivAt_id (0 : ℝ)).const_mul (100 : ℝ)).fun_add
        ((hasDerivAt_id (0 : ℝ)).fun_pow 2))).congr_deriv (by norm_num)
  · simpa [fhnField_snd] using
      ((((hasDerivAt_id (0 : ℝ)).const_mul (59 / 250 : ℝ)).const_add (-1 / 5 : ℝ)).fun_add
        ((hasDerivAt_id (0 : ℝ)).fun_pow 2)).congr_deriv (by norm_num)
  · simp [taylorApproxPoly_def, Fin.sum_univ_two]
  · simp [taylorApproxPoly_def, Fin.sum_univ_two]

/-- Counterexample to the literal inequality Eq. (19) / Eq. (21) in Theorem 1
(lines 433–436, 467): taking `N = 1`, `[d, e] = [0, 1]`, `c = 0`, `u(t) = 1 + t`
(which has `u'' ≡ 0`), and `u₁(t) = 0` (`approxDeriv = 0`) at `t = 1` gives
`|u(1) - u₁(1)| = 2`, whereas the literal RHS `(M / 2!) |u''(ξ)| + ‖\ell‖_∞ max_n |e_n(0)|`
equals `0 + 1 * 1 = 1 < 2`. -/
theorem taylorCollocation_paperEqC1_counterexample :
    let u : ℝ → ℝ := fun t ↦ 1 + t
    let d : ℝ := 0
    let e : ℝ := 1
    let c : ℝ := 0
    let t : ℝ := 1
    let N : ℕ := 1
    let approxDeriv : Fin (N + 1) → ℝ := fun _ ↦ 0
    let uN : ℝ → ℝ := taylorApproxPoly (fun n ↦ approxDeriv n / ((n : ℕ)! : ℝ)) c
    let errMax : ℝ := Finset.univ.sup' Finset.univ_nonempty
      fun n : Fin (N + 1) ↦ |iteratedDeriv (n : ℕ) u c - approxDeriv n|
    let ellLInf : ℝ := Finset.univ.sup' Finset.univ_nonempty
      fun n : Fin (N + 1) ↦ |t - c| ^ (n : ℕ) / ((n : ℕ)! : ℝ)
    ContDiff ℝ (N + 1) u ∧
    (∀ ξ : ℝ, (max (|d - c| ^ (N + 1)) (|e - c| ^ (N + 1)) / ((N + 1)! : ℝ)) *
      |iteratedDeriv (N + 1) u ξ| + ellLInf * errMax < |u t - uN t|) := by
  intro u d e c t N approxDeriv uN errMax ellLInf
  have hu_cd : ContDiff ℝ (N + 1) u := by fun_prop
  refine ⟨hu_cd, fun ξ ↦ ?_⟩
  have hid0 : iteratedDeriv 0 u c = 1 := by simp [u, c]
  have hid1 : iteratedDeriv 1 u c = 1 := by
    have hd : HasDerivAt u 1 c := by
      simpa using (hasDerivAt_id c).const_add 1
    simp [iteratedDeriv_one, hd.deriv]
  have hid2 : iteratedDeriv 2 u ξ = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd : deriv u = fun _ ↦ (1 : ℝ) := by
      ext s
      exact ((hasDerivAt_id s).const_add 1).deriv
    rw [hd]
    simp
  have herr : errMax = 1 := by
    dsimp [errMax]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
      change |iteratedDeriv (k : ℕ) u c - approxDeriv k| ≤ 1
      fin_cases k
      · simp [approxDeriv, hid0]
      · simp [approxDeriv, N, hid1]
    · have h0 : |iteratedDeriv 0 u c - approxDeriv 0| ≤
          Finset.univ.sup' Finset.univ_nonempty
            (fun k : Fin (N + 1) ↦ |iteratedDeriv (k : ℕ) u c - approxDeriv k|) :=
        Finset.le_sup'
          (f := fun k : Fin (N + 1) ↦ |iteratedDeriv (k : ℕ) u c - approxDeriv k|)
          (Finset.mem_univ (0 : Fin (N + 1)))
      simpa [approxDeriv, hid0] using h0
  have hell : ellLInf = 1 := by
    dsimp [ellLInf]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
      change |t - c| ^ (k : ℕ) / ((k : ℕ)! : ℝ) ≤ 1
      fin_cases k <;> norm_num [t, c]
    · have h0 : |t - c| ^ (0 : ℕ) / ((0 : ℕ)! : ℝ) ≤
          Finset.univ.sup' Finset.univ_nonempty
            (fun k : Fin (N + 1) ↦ |t - c| ^ (k : ℕ) / ((k : ℕ)! : ℝ)) :=
        Finset.le_sup'
          (f := fun k : Fin (N + 1) ↦ |t - c| ^ (k : ℕ) / ((k : ℕ)! : ℝ))
          (Finset.mem_univ (0 : Fin (N + 1)))
      simpa [t, c] using h0
  have huN : uN t = 0 := by
    simp [uN, taylorApproxPoly_def, approxDeriv]
  rw [hid2, herr, hell, huN]
  norm_num [u, t]

/-- **Corollary 2 (lines 477–479)**: if `u` is a polynomial of degree `≤ N` centered at `c`
(with `u(t) = taylorApproxPoly a c t`), then its Taylor coefficients at `c` reproduce `u(t)`
identically (`u_N(t) = u(t)`) for all `t : ℝ`. -/
theorem taylorCollocation_exact_on_poly {N : ℕ} (a : Fin (N + 1) → ℝ) (c : ℝ) :
    let u := taylorApproxPoly a c
    ∀ t : ℝ, taylorApproxPoly (fun n : Fin (N + 1) ↦
      iteratedDeriv (n : ℕ) u c / ((n : ℕ)! : ℝ)) c t = u t := by
  intro u t
  simp only [taylorApproxPoly_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show iteratedDeriv (n : ℕ) u c = ((n : ℕ)! : ℝ) * a n from
    iteratedDeriv_taylorApproxPoly_center a c n.isLt]
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Connection between Corollary 2 and `IsTaylorCollocationSolution` / `fhnField`: if `0 < N` and
a polynomial pair `(v, ω) = (taylorApproxPoly a₁ 0, taylorApproxPoly a₂ 0)` solves the FHN ODE on
all collocation nodes `t_i` (`i : Fin N`) with initial data `(v(0), ω(0)) = (v₀, ω₀)`, then
`(a₁, a₂)` solves `IsTaylorCollocationSolution` and the Taylor reconstruction from
`iteratedDeriv n _ 0` recovers `(v, ω)` identically. -/
theorem isTaylorCollocationSolution_of_poly_fhnField {paramA μ γ I d e v₀ ω₀ : ℝ} {N : ℕ}
    (hN : 0 < N) (a₁ a₂ : Fin (N + 1) → ℝ)
    (hv0 : taylorApproxPoly a₁ 0 0 = v₀) (hw0 : taylorApproxPoly a₂ 0 0 = ω₀)
    (hode : ∀ i : Fin N,
      let t := collocationNode d e N i.castSucc
      (deriv (taylorApproxPoly a₁ 0) t, deriv (taylorApproxPoly a₂ 0) t) =
        fhnField paramA μ γ I (taylorApproxPoly a₁ 0 t, taylorApproxPoly a₂ 0 t)) :
    IsTaylorCollocationSolution paramA μ γ I d e v₀ ω₀ N a₁ a₂ ∧
    (∀ t : ℝ,
      taylorApproxPoly (fun n : Fin (N + 1) ↦
        iteratedDeriv (n : ℕ) (taylorApproxPoly a₁ 0) 0 / ((n : ℕ)! : ℝ)) 0 t =
          taylorApproxPoly a₁ 0 t ∧
      taylorApproxPoly (fun n : Fin (N + 1) ↦
        iteratedDeriv (n : ℕ) (taylorApproxPoly a₂ 0) 0 / ((n : ℕ)! : ℝ)) 0 t =
          taylorApproxPoly a₂ 0 t) :=
  ⟨(isTaylorCollocationSolution_iff_fhnField a₁ a₂).mpr ⟨hN, hv0, hw0, hode⟩,
    fun t ↦ ⟨taylorCollocation_exact_on_poly a₁ 0 t, taylorCollocation_exact_on_poly a₂ 0 t⟩⟩

/-- **Corollary 3 (repaired, lines 480–482)**: if `(approxDeriv : Fin (N + 1) → ℝ)` matches the
exact derivatives of `u` at `c` (`approxDeriv n = iteratedDeriv n u c` for all `n ≤ N`, i.e.
`e_n(c) = 0`), then `u_N(t) = taylorApproxPoly (fun n ↦ approxDeriv n / n!) c t` equals
`exactTaylorPoly u N c t`; moreover, under the hypotheses of `taylorCollocation_error_bound`, the
Taylor error reduces solely to the remainder term. -/
theorem taylorCollocation_exactCoeff_eq_taylor (u : ℝ → ℝ) (N : ℕ) (c : ℝ)
    (approxDeriv : Fin (N + 1) → ℝ)
    (hcoeff : ∀ n : Fin (N + 1), approxDeriv n = iteratedDeriv (n : ℕ) u c) :
    ∀ t : ℝ, taylorApproxPoly (fun n ↦ approxDeriv n / ((n : ℕ)! : ℝ)) c t =
      exactTaylorPoly u N c t := by
  intro t
  simp only [taylorApproxPoly_def, exactTaylorPoly_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hcoeff n]

/-- Residual bound from `taylorCollocation_error_bound` when `approxDeriv n = iteratedDeriv n u c`
for all `n : Fin (N + 1)` (`errMax = 0`). -/
theorem taylorCollocation_error_bound_of_exactCoeff {u : ℝ → ℝ} {d e c : ℝ} {N : ℕ}
    (hc : c ∈ Set.Icc d e) (hu : ∀ s ∈ Set.Icc d e, ContDiffAt ℝ (N + 1) u s)
    (approxDeriv : Fin (N + 1) → ℝ)
    (hcoeff : ∀ n : Fin (N + 1), approxDeriv n = iteratedDeriv (n : ℕ) u c) :
    let uN : ℝ → ℝ := taylorApproxPoly (fun n ↦ approxDeriv n / ((n : ℕ)! : ℝ)) c
    let M : ℝ := max (|d - c| ^ (N + 1)) (|e - c| ^ (N + 1))
    ∃ ξ ∈ Set.Icc d e, ∀ t ∈ Set.Icc d e,
      |u t - uN t| ≤ (M / ((N + 1)! : ℝ)) * |iteratedDeriv (N + 1) u ξ| := by
  intro uN M
  obtain ⟨ξ, hξ_mem, hξ⟩ := taylorCollocation_error_bound hc hu approxDeriv
  have herr0 :
      (Finset.univ.sup' Finset.univ_nonempty
        fun n : Fin (N + 1) ↦ |iteratedDeriv (n : ℕ) u c - approxDeriv n|) = 0 := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun n _ ↦ ?_) ?_
    · rw [hcoeff n, sub_self, abs_zero]
    · exact le_trans (abs_nonneg _)
        (Finset.le_sup' (f := fun k : Fin (N + 1) ↦ |iteratedDeriv (k : ℕ) u c - approxDeriv k|)
          (Finset.mem_univ 0))
  refine ⟨ξ, hξ_mem, fun t ht ↦ ?_⟩
  have h1 := (hξ t ht).1
  simpa [herr0] using h1

/-- Counterexample refuting the literal Corollary 3 claim (`u_N(t) = T_n(t)`, `fhnbg.tex:480-482`)
for degree-`N` collocation approximations of `fhnField`: at the paper's benchmark parameters on
`[0, 1]` with `c = 0`, `N = 2`, `I = 0.6`, and `(v₀, ω₀) = (0, -0.2)`:
1. there genuinely exists a degree-2 collocation solution `(a₁, a₂)` solving
   `IsTaylorCollocationSolution`;
2. yet for *every* `C^2` solution `(v, ω)` of the FHN ODE on `[0, 1]` with `(v(0), ω(0)) =
   (0, -0.2)` and *every* degree-2 collocation solution `(a₁, a₂)`, the polynomial pair
   `(taylorApproxPoly a₁ 0, taylorApproxPoly a₂ 0)` cannot equal `(exactTaylorPoly v 2 0,
   exactTaylorPoly w 2 0)` — because `(exactTaylorPoly v 2 0, exactTaylorPoly w 2 0)` fails to
   satisfy the collocation residual at `t₁ = 1/2`. -/
theorem taylorCollocation_paperCorollary2_counterexample :
    let paramA : ℝ := 22 / 100
    let μ : ℝ := 8 / 1000
    let γ : ℝ := 118 / 100
    let I : ℝ := 6 / 10
    (∃ a₁ a₂ : Fin 3 → ℝ,
      IsTaylorCollocationSolution paramA μ γ I 0 1 0 (-1 / 5) 2 a₁ a₂) ∧
    (∀ (v w : ℝ → ℝ) (a₁ a₂ : Fin 3 → ℝ),
      v 0 = 0 → w 0 = -1 / 5 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt v ((fhnField paramA μ γ I (v t, w t)).1) t ∧
        HasDerivAt w ((fhnField paramA μ γ I (v t, w t)).2) t) →
      ContDiff ℝ 2 v → ContDiff ℝ 2 w →
      IsTaylorCollocationSolution paramA μ γ I 0 1 0 (-1 / 5) 2 a₁ a₂ →
      ¬ ((∀ t : ℝ, taylorApproxPoly a₁ 0 t = exactTaylorPoly v 2 0 t) ∧
         (∀ t : ℝ, taylorApproxPoly a₂ 0 t = exactTaylorPoly w 2 0 t))) := by
  intro paramA μ γ I
  constructor
  · let k : ℝ := (100 - γ * (59 / 250)) / 2
    let m : ℝ := 1 + γ / 4
    let a22Fn : ℝ → ℝ := fun x ↦ (k + x / 4) / m
    let res : ℝ → ℝ := fun x ↦
      (100 + x) -
        ((0 + 100 / 2 + x / 4) * (paramA - (0 + 100 / 2 + x / 4)) *
            ((0 + 100 / 2 + x / 4) - 1) -
          (-1 / 5 + (59 / 250) / 2 + a22Fn x / 4) + I) / μ
    have hcont : ContinuousOn res (Set.Icc (-200) (-150)) := by
      unfold res a22Fn
      fun_prop
    have hlo : res (-200) ≤ 0 := by
      dsimp [res, a22Fn, k, m, paramA, μ, γ, I]
      norm_num
    have hhi : 0 ≤ res (-150) := by
      dsimp [res, a22Fn, k, m, paramA, μ, γ, I]
      norm_num
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by norm_num : (-200 : ℝ) ≤ -150) hcont ⟨hlo, hhi⟩
    let a₁ : Fin 3 → ℝ := ![0, 100, x]
    let a₂ : Fin 3 → ℝ := ![-1 / 5, 59 / 250, a22Fn x]
    refine ⟨a₁, a₂, ⟨by decide, by simp [a₁], by simp [a₂], fun i ↦ ?_⟩⟩
    fin_cases i
    · simp only [collocationNode_def, Fin.val_castSucc, Fin.val_zero, Nat.cast_zero, mul_zero,
        add_zero, dotProduct, monomialRow_mul_diffShiftMatrix, monomialRow_apply, Fin.sum_univ_succ,
        Fin.isValue, Fin.val_succ, ↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.cast_one, add_tsub_cancel_right, pow_zero, mul_one, fhnNonlin_def,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_mul]
      norm_num [paramA, μ, γ, I, a₁, a₂]
    · simp only [collocationNode_def, Fin.val_castSucc, Nat.cast_one, sub_zero,
        mul_one, zero_add, Nat.cast_ofNat, dotProduct, monomialRow_mul_diffShiftMatrix,
        monomialRow_apply, Fin.sum_univ_succ, Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.val_succ,
        zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, add_tsub_cancel_right, pow_zero,
        fhnNonlin_def, Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_mul]
      constructor
      · have hres : res x = 0 := hx
        dsimp [res] at hres
        norm_num [a₁, a₂] at *
        linarith
      · have hm : m ≠ 0 := by dsimp [m, γ]; norm_num
        norm_num [a₁, a₂]
        dsimp [a22Fn, k, m, γ]
        field_simp
        ring
  · intro v w a₁ a₂ hv0 hw0 hode hcv hcw hcoll ⟨hv_eq, hw_eq⟩
    have hcoeff₁ : ∀ n : Fin 3, a₁ n = iteratedDeriv (n : ℕ) v 0 / ((n : ℕ)! : ℝ) := by
      intro n
      have hderiv := congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv (n : ℕ) f 0) (funext hv_eq)
      have hL : iteratedDeriv (n : ℕ) (taylorApproxPoly a₁ 0) 0 =
          ((n : ℕ)! : ℝ) * a₁ n := iteratedDeriv_taylorApproxPoly_center a₁ 0 n.isLt
      have hR : iteratedDeriv (n : ℕ) (exactTaylorPoly v 2 0) 0 =
          ((n : ℕ)! : ℝ) * (iteratedDeriv (n : ℕ) v 0 / ((n : ℕ)! : ℝ)) := by
        rw [show exactTaylorPoly v 2 0 =
            taylorApproxPoly (fun k : Fin 3 ↦ iteratedDeriv (k : ℕ) v 0 / ((k : ℕ)! : ℝ)) 0
            from rfl]
        exact iteratedDeriv_taylorApproxPoly_center _ 0 n.isLt
      rw [hL, hR] at hderiv
      have hfac : ((n : ℕ)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      exact mul_left_cancel₀ hfac hderiv
    have hcoeff₂ : ∀ n : Fin 3, a₂ n = iteratedDeriv (n : ℕ) w 0 / ((n : ℕ)! : ℝ) := by
      intro n
      have hderiv := congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv (n : ℕ) f 0) (funext hw_eq)
      have hL : iteratedDeriv (n : ℕ) (taylorApproxPoly a₂ 0) 0 =
          ((n : ℕ)! : ℝ) * a₂ n := iteratedDeriv_taylorApproxPoly_center a₂ 0 n.isLt
      have hR : iteratedDeriv (n : ℕ) (exactTaylorPoly w 2 0) 0 =
          ((n : ℕ)! : ℝ) * (iteratedDeriv (n : ℕ) w 0 / ((n : ℕ)! : ℝ)) := by
        rw [show exactTaylorPoly w 2 0 =
            taylorApproxPoly (fun k : Fin 3 ↦ iteratedDeriv (k : ℕ) w 0 / ((k : ℕ)! : ℝ)) 0
            from rfl]
        exact iteratedDeriv_taylorApproxPoly_center _ 0 n.isLt
      rw [hL, hR] at hderiv
      have hfac : ((n : ℕ)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      exact mul_left_cancel₀ hfac hderiv
    have hderiv_v_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        deriv v t = (fhnNonlin paramA (v t) - w t + I) / μ := fun t ht ↦
      (hode t ht).1.deriv
    have hderiv_w_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv w t = v t - γ * w t := fun t ht ↦
      (hode t ht).2.deriv
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hv1 : iteratedDeriv 1 v 0 = 100 := by
      rw [iteratedDeriv_one, hderiv_v_eq 0 h0mem, hv0, hw0, fhnNonlin_zero]
      norm_num [I, μ]
    have hw1 : iteratedDeriv 1 w 0 = 59 / 250 := by
      rw [iteratedDeriv_one, hderiv_w_eq 0 h0mem, hv0, hw0]
      norm_num [γ]
    have hv_eqOn : Set.EqOn (deriv v) (fun t ↦ (fhnNonlin paramA (v t) - w t + I) / μ)
        (Set.Icc 0 1) := fun t ht ↦ hderiv_v_eq t ht
    have hw_eqOn : Set.EqOn (deriv w) (fun t ↦ v t - γ * w t) (Set.Icc 0 1) :=
      fun t ht ↦ hderiv_w_eq t ht
    have hv_diff : DifferentiableAt ℝ v 0 := (hcv.differentiable (by decide)) 0
    have hw_diff : DifferentiableAt ℝ w 0 := (hcw.differentiable (by decide)) 0
    have hderiv_rhs_v :
        HasDerivAt (fun t ↦ (fhnNonlin paramA (v t) - w t + I) / μ)
          ((fhnNonlinDeriv paramA (v 0) * deriv v 0 - deriv w 0) / μ) 0 := by
      have hf := (hasDerivAt_fhnNonlin paramA (v 0)).comp 0 hv_diff.hasDerivAt
      have hw' := hw_diff.hasDerivAt
      have hnum := (hf.fun_sub hw').add_const I
      exact hnum.div_const μ
    have hderiv_rhs_w :
        HasDerivAt (fun t ↦ v t - γ * w t) (deriv v 0 - γ * deriv w 0) 0 :=
      hv_diff.hasDerivAt.fun_sub (hw_diff.hasDerivAt.const_mul γ)
    have hnhds : Set.Icc (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ici 0) :=
      Icc_mem_nhdsGE (by norm_num : (0 : ℝ) < 1)
    have hv_within :
        HasDerivWithinAt (deriv v)
          ((fhnNonlinDeriv paramA (v 0) * deriv v 0 - deriv w 0) / μ) (Set.Ici 0) 0 :=
      (hderiv_rhs_v.hasDerivWithinAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun t ht ↦ hv_eqOn ht) (hv_eqOn h0mem)
    have hw_within :
        HasDerivWithinAt (deriv w) (deriv v 0 - γ * deriv w 0) (Set.Ici 0) 0 :=
      (hderiv_rhs_w.hasDerivWithinAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun t ht ↦ hw_eqOn ht) (hw_eqOn h0mem)
    have hdv_diff : DifferentiableAt ℝ (deriv v) 0 :=
      (hcv.differentiable_deriv_two) 0
    have hdw_diff : DifferentiableAt ℝ (deriv w) 0 :=
      (hcw.differentiable_deriv_two) 0
    have hv2 : iteratedDeriv 2 v 0 = -5559 / 2 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd2 := UniqueDiffWithinAt.eq_deriv (Set.Ici (0 : ℝ)) (uniqueDiffWithinAt_Ici 0)
        hdv_diff.hasDerivAt.hasDerivWithinAt hv_within
      rw [hd2, hv0, fhnNonlinDeriv_zero, ← iteratedDeriv_one, hv1, ← iteratedDeriv_one, hw1]
      norm_num [paramA, μ]
    have hw2 : iteratedDeriv 2 w 0 = 1246519 / 12500 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd2 := UniqueDiffWithinAt.eq_deriv (Set.Ici (0 : ℝ)) (uniqueDiffWithinAt_Ici 0)
        hdw_diff.hasDerivAt.hasDerivWithinAt hw_within
      rw [hd2, ← iteratedDeriv_one, hv1, ← iteratedDeriv_one, hw1]
      norm_num [γ]
    have ha10 : a₁ 0 = 0 := by rw [hcoeff₁ 0]; simp [hv0]
    have ha11 : a₁ 1 = 100 := by rw [hcoeff₁ 1]; simpa using hv1
    have ha12 : a₁ 2 = -5559 / 4 := by
      have h := hcoeff₁ 2
      change a₁ 2 = iteratedDeriv 2 v 0 / ((2 : ℕ)! : ℝ) at h
      rw [h, hv2]; norm_num
    have ha20 : a₂ 0 = -1 / 5 := by rw [hcoeff₂ 0]; simp [hw0]
    have ha21 : a₂ 1 = 59 / 250 := by rw [hcoeff₂ 1]; simpa using hw1
    have ha22 : a₂ 2 = 1246519 / 25000 := by
      have h := hcoeff₂ 2
      change a₂ 2 = iteratedDeriv 2 w 0 / ((2 : ℕ)! : ℝ) at h
      rw [h, hw2]; norm_num
    have hnode1 := (hcoll.2.2.2 1).2
    simp only [collocationNode_def, Fin.val_castSucc, Fin.val_one, Nat.cast_one, sub_zero,
      mul_one, zero_add, Nat.cast_ofNat, dotProduct, monomialRow_mul_diffShiftMatrix,
      monomialRow_apply, Fin.sum_univ_succ, Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.val_succ,
      zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, add_tsub_cancel_right, pow_zero,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_mul] at hnode1
    norm_num [ha10, ha11, ha12, ha20, ha21, ha22, γ] at hnode1

end ConvergenceAnalysis

end Papers.arxiv_2501_18013

end
