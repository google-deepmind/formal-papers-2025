module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Mackey, "Revisiting products and
   powers of $(m,p)$ and $(m,\infty)$-isometries", arXiv:2503.09654,
   https://arxiv.org/abs/2503.09654v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max

import Mathlib.LinearAlgebra.Lagrange
import PaperLib.Algebra.Polynomial.DividedDifference
import TauCeti.Algebra.Group.ForwardDiff

/-!
# Core Definitions for $(m,p)$- and $(m,\infty)$-Isometries and Sequences

Foundational predicates and elementary characterization lemmas for $(m,p)$-isometries,
$m$-sequences, $(n,m)$-polynomial matrices, bivariate degree-bounded polynomials, and
$(m,\infty)$-isometries and sequences, following Sections 1–5 of Michael Mackey's
*Revisiting products and powers of $(m,p)$ and $(m,\infty)$-isometries* (`arXiv:2503.09654v2`).

## Main declarations

* `Papers.arxiv_2503_09654.IsMPSequence`, `Papers.arxiv_2503_09654.IsMPIsometry`:
  $m$-sequences and $(m,p)$-isometries on a normed space (`\eqref{eq:mp}`).
* `Papers.arxiv_2503_09654.BivariatePolyBounded`:
  bivariate polynomials $\mathcal{P}^{m,n}[y,x]$ with `natDegree` bounds `≤ m` in $y$ and `≤ n`
  in every $y$-coefficient (Section 3).
* `Papers.arxiv_2503_09654.IsPolynomialMatrix`,
  `Papers.arxiv_2503_09654.IsNatPolynomialMatrix`:
  1-indexed (`ℕ+ → ℕ+ → ℝ`) and 0-indexed (`ℕ → ℕ → ℝ`) $(n,m)$-polynomial matrices.
* `Papers.arxiv_2503_09654.evenWindowMax`, `Papers.arxiv_2503_09654.oddWindowMax`,
  `Papers.arxiv_2503_09654.IsMInftySeq`, `Papers.arxiv_2503_09654.IsMInftyIsometry`,
  `Papers.arxiv_2503_09654.IsZInftySeq`, `Papers.arxiv_2503_09654.IsFiniteMInftyWord`:
  $(m,\infty)$-sequences on `ℕ`, $(m,\infty)$-isometries (`\eqref{minf}`), two-sided
  `ℤ`-indexed $(m,\infty)$-sequences, and finite binary $(m,\infty)$-words.

## Source correspondence

* `main.tex`:
  - Section 1: `IsMPIsometry`, `isMPIsometry_iff`, `IsMPIsometry.inv`,
    `IsMPIsometry.succ`.
  - Section 2: `IsMPSequence`, `isMPSequence_iff_fwdDiff`,
    `isMPSequence_iff_exists_polynomial`.
  - Section 3 (`\P^{m,n}[y,x]`, Definition of $(n,m)$-polynomial matrix):
    `BivariatePolyBounded`, `IsPolynomialMatrix`, `IsNatPolynomialMatrix`.
  - Section 5: `evenWindowMax`, `oddWindowMax`,
    `IsMInftySeq`, `IsMInftyIsometry`, `isMInftyIsometry_iff_isMInftySeq`,
    `IsMInftyIsometry.inv`, `IsMInftyIsometry.succ`, `IsZInftySeq`, `IsFiniteMInftyWord`.

## Formalization Notes

See `README.md#formalization-notes` (and `Errata.lean`) for the remark on `$m$-sequences`
regarding shift invariance across all windows `n ∈ ℕ`.
-/

@[expose] public section

open scoped Polynomial Polynomial.Bivariate

namespace Papers.arxiv_2503_09654

/-! ### Section 1–2: $m$-sequences and $(m,p)$-isometries -/

section MPDefs

/-- A real sequence `a : ℕ → ℝ` is an `$m$-sequence` (`1 ≤ m`) when its `m`-th forward difference
vanishes at every starting index `n : ℕ`:
`∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * a (n + k) = 0`.
See `Errata.lean` for the necessity of quantifying over all `n : ℕ`. -/
def IsMPSequence (m : ℕ) (a : ℕ → ℝ) : Prop :=
  1 ≤ m ∧ ∀ n : ℕ,
    ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * a (n + k) = 0

/-- Definitional unfolding equation for `IsMPSequence`. -/
theorem isMPSequence_def :
    IsMPSequence = fun m a ↦
      1 ≤ m ∧ ∀ n : ℕ,
        ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * a (n + k) = 0 :=
  rfl

/-- Characterization of `IsMPSequence`. -/
@[simp, grind =]
theorem isMPSequence_iff {m : ℕ} {a : ℕ → ℝ} :
    IsMPSequence m a ↔
      1 ≤ m ∧ ∀ n : ℕ,
        ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * a (n + k) = 0 :=
  Iff.rfl

/-- Reformulation of `IsMPSequence m a` via iterated unit-step forward differences. -/
theorem isMPSequence_iff_fwdDiff {m : ℕ} {a : ℕ → ℝ} :
    IsMPSequence m a ↔ 1 ≤ m ∧ ∀ n : ℕ, (fwdDiff (1 : ℕ))^[m] a n = 0 := by
  refine and_congr_right fun _ ↦ forall_congr' fun n ↦ ?_
  have h : (-1 : ℝ) ^ m * (fwdDiff (1 : ℕ))^[m] a n =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * a (n + k) := by
    have h0 := TauCeti.neg_one_pow_mul_fwdDiff_iter_eq_alternating_sum m a 1 n
    simpa only [nsmul_eq_mul, mul_one, Nat.cast_id] using h0
  rw [← h, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero]
  norm_num

/-- A sequence `a : ℕ → ℝ` is an `$m$-sequence` (`1 ≤ m`) if and only if there exists a real
polynomial `q : ℝ[X]` of degree `≤ m - 1` interpolating `a` at every `n : ℕ`. -/
theorem isMPSequence_iff_exists_polynomial {m : ℕ} {a : ℕ → ℝ} (hm : 1 ≤ m) :
    IsMPSequence m a ↔
      ∃ q : ℝ[X], q.natDegree ≤ m - 1 ∧ ∀ n : ℕ, q.eval (n : ℝ) = a n := by
  rw [isMPSequence_iff_fwdDiff]
  constructor
  · rintro ⟨_, hfd⟩
    rcases m with _ | k
    · omega
    · simp only [Nat.add_sub_cancel]
      obtain ⟨q, hqdeg, hq⟩ :=
        Lagrange.exists_polynomial_eval_eq_of_fwdDiff_iter_eq_zero (N₀ := 0) fun n _ ↦ hfd n
      exact ⟨q, hqdeg, fun n ↦ hq n (Nat.zero_le n)⟩
  · rintro ⟨q, hdeg, hq⟩
    refine ⟨hm, fun n ↦ ?_⟩
    have hfun : a = fun r : ℕ ↦ q.eval (r : ℝ) := funext fun r ↦ (hq r).symm
    rw [hfun, Lagrange.fwdDiff_iter_comp_natCast q.eval m n,
      Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega), Pi.zero_apply]

/-- Shift closure of `IsMPSequence`: if `a` is an `$m$-sequence`, so is `k ↦ a (r + k)`. -/
theorem IsMPSequence.shift {m : ℕ} {a : ℕ → ℝ} (ha : IsMPSequence m a) (r : ℕ) :
    IsMPSequence m (fun k ↦ a (r + k)) := by
  rw [isMPSequence_iff] at ha ⊢
  refine ⟨ha.1, fun n ↦ ?_⟩
  simpa only [add_assoc] using ha.2 (r + n)

/-- Degree monotonicity of `IsMPSequence`: every `$m$-sequence` is an `(m + 1)`-sequence. -/
theorem IsMPSequence.succ {m : ℕ} {a : ℕ → ℝ} (ha : IsMPSequence m a) :
    IsMPSequence (m + 1) a := by
  have hm : 1 ≤ m := ha.1
  rw [isMPSequence_iff_exists_polynomial hm] at ha
  rw [isMPSequence_iff_exists_polynomial (by omega)]
  rcases ha with ⟨q, hdeg, hq⟩
  exact ⟨q, hdeg.trans (by omega), hq⟩

/-- Constant sequences are `1`-sequences (and hence `$m$-sequences` for all `1 ≤ m`). -/
theorem isMPSequence_const {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    IsMPSequence m (fun _ ↦ c) := by
  rw [isMPSequence_iff_exists_polynomial hm]
  exact ⟨Polynomial.C c, by simp, fun _ ↦ by simp⟩

/-- A bounded linear operator `T : X →L[𝕜] X` on a normed space `X` over a normed field `𝕜` is an
`$(m, p)$-isometry` (`1 ≤ m`) when for every `x : X`,
`∑ k ∈ Finset.range (m + 1), m.choose k * (-1 : ℝ) ^ k * ‖(T ^ k) x‖ ^ p = 0`. -/
def IsMPIsometry {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (m : ℕ) (p : ℝ) (T : X →L[𝕜] X) : Prop :=
  1 ≤ m ∧ ∀ x : X,
    ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (-1 : ℝ) ^ k * ‖(T ^ k) x‖ ^ p = 0

/-- Definitional unfolding equation for `IsMPIsometry`. -/
theorem isMPIsometry_def {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    IsMPIsometry (𝕜 := 𝕜) (X := X) = fun m p T ↦
      1 ≤ m ∧ ∀ x : X,
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (-1 : ℝ) ^ k * ‖(T ^ k) x‖ ^ p = 0 :=
  rfl

/-- Characterization of `IsMPIsometry`. -/
@[simp, grind =]
theorem isMPIsometry_iff {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m : ℕ} {p : ℝ} {T : X →L[𝕜] X} :
    IsMPIsometry m p T ↔
      1 ≤ m ∧ ∀ x : X,
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (-1 : ℝ) ^ k * ‖(T ^ k) x‖ ^ p = 0 :=
  Iff.rfl

/-- Operator-to-sequence bridge: `T` is an $(m,p)$-isometry if and only if every orbit norm-power
sequence `n ↦ ‖(T ^ n) x‖ ^ p` is an `$m$-sequence` (with `1 ≤ m`). -/
theorem isMPIsometry_iff_isMPSequence {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m : ℕ} {p : ℝ} {T : X →L[𝕜] X} :
    IsMPIsometry m p T ↔ ∀ x : X, 1 ≤ m ∧ IsMPSequence m (fun n ↦ ‖(T ^ n) x‖ ^ p) := by
  constructor
  · rintro ⟨hm, hT⟩ x
    refine ⟨hm, hm, fun n ↦ ?_⟩
    have hx := hT ((T ^ n) x)
    refine Eq.trans ?_ hx
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_apply_eq_comp, ← pow_add, Nat.add_comm k n]
    ring_nf
  · intro h
    by_cases hm : 1 ≤ m
    · refine ⟨hm, fun x ↦ ?_⟩
      have hx := (h x).2.2 0
      refine Eq.trans ?_ hx
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [mul_comm]
    · exact False.elim (hm (h 0).1)

private lemma mul_inv_pow_eq_pow_sub {R : Type*} [MonoidWithZero R]
    {T : R} (u : Rˣ) (hu : (u : R) = T) {m k : ℕ} (hk : k ≤ m) :
    T ^ k * ((u⁻¹ : Rˣ) : R) ^ m = ((u⁻¹ : Rˣ) : R) ^ (m - k) := by
  rw [← hu]
  have h1 : (u : R) ^ k * ((u⁻¹ : Rˣ) : R) ^ m = (((u ^ k * (u⁻¹) ^ m : Rˣ)) : R) := by
    simp
  have h2 : ((u⁻¹ : Rˣ) : R) ^ (m - k) = ((((u⁻¹) ^ (m - k) : Rˣ)) : R) := by
    simp
  rw [h1, h2]
  congr 1
  have hm : m = k + (m - k) := (Nat.add_sub_of_le hk).symm
  conv_lhs => rw [hm, pow_add]
  have hcancel : u ^ k * u⁻¹ ^ k = 1 := by
    clear hk h1 h2 hm
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc u u⁻¹ (u⁻¹ ^ k), mul_inv_cancel, one_mul,
        ih]
  rw [← mul_assoc, hcancel, one_mul]

/-- The inverse of an invertible $(m,p)$-isometry is an $(m,p)$-isometry. -/
theorem IsMPIsometry.inv {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m : ℕ} {p : ℝ} {T : X →L[𝕜] X}
    (hT : IsMPIsometry m p T) (u : (X →L[𝕜] X)ˣ) (hu : (u : X →L[𝕜] X) = T) :
    IsMPIsometry m p ((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) := by
  refine ⟨hT.1, fun x ↦ ?_⟩
  let S : X →L[𝕜] X := (u⁻¹ : (X →L[𝕜] X)ˣ)
  have h0 := hT.2 ((S ^ m) x)
  have hsum :
      (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (-1 : ℝ) ^ k * ‖(S ^ k) x‖ ^ p) =
        (-1 : ℝ) ^ m *
          ∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * (-1 : ℝ) ^ j * ‖(T ^ j) ((S ^ m) x)‖ ^ p := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.add_sub_cancel, Nat.choose_symm hk']
    have hpow : (T ^ k) ((S ^ m) x) = (S ^ (m - k)) x := by
      rw [← mul_apply_eq_comp, mul_inv_pow_eq_pow_sub u hu hk']
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ k = (-1 : ℝ) ^ (m - k) := by
      rw [← pow_add, show m + k = 2 * k + (m - k) by omega, pow_add, pow_mul]
      simp
    have hterm : (m.choose k : ℝ) * (-1 : ℝ) ^ (m - k) * ‖(S ^ (m - k)) x‖ ^ p =
        (-1 : ℝ) ^ m * ((m.choose k : ℝ) * (-1 : ℝ) ^ k * ‖(T ^ k) ((S ^ m) x)‖ ^ p) := by
      rw [hpow, ← hsign]
      ring
    exact hterm
  rw [hsum, h0, mul_zero]

/-- Monotonicity in `m`: every $(m,p)$-isometry is an $(m + 1,p)$-isometry. -/
theorem IsMPIsometry.succ {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m : ℕ} {p : ℝ} {T : X →L[𝕜] X} (hT : IsMPIsometry m p T) :
    IsMPIsometry (m + 1) p T := by
  rw [isMPIsometry_iff_isMPSequence] at hT ⊢
  intro x
  exact ⟨by omega, (hT x).2.succ⟩

/-- The identity operator `1 : X →L[𝕜] X` is a `(1, p)`-isometry for every `p : ℝ`. -/
theorem isMPIsometry_one {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (p : ℝ) :
    IsMPIsometry 1 p (1 : X →L[𝕜] X) := by
  rw [isMPIsometry_iff]
  refine ⟨le_rfl, fun x ↦ ?_⟩
  simp [Finset.sum_range_succ]

end MPDefs

/-! ### Section 3: Bivariate degree-bounded polynomials and polynomial matrices -/

section MatrixDefs

/-- Predicate expressing that `r : ℝ[X][Y]` belongs to $\mathcal{P}^{m,n}[y,x]$: degree at most
`m` in the outer variable ($y$) and degree at most `n` in the inner variable ($x$) for every
$y$-coefficient. -/
def BivariatePolyBounded (m n : ℕ) (r : ℝ[X][Y]) : Prop :=
  r.natDegree ≤ m ∧ ∀ k : ℕ, (r.coeff k).natDegree ≤ n

/-- Definitional unfolding equation for `BivariatePolyBounded`. -/
theorem bivariatePolyBounded_def :
    BivariatePolyBounded = fun m n (r : ℝ[X][Y]) ↦
      r.natDegree ≤ m ∧ ∀ k : ℕ, (r.coeff k).natDegree ≤ n :=
  rfl

/-- Characterization of `BivariatePolyBounded`. -/
@[simp, grind =]
theorem bivariatePolyBounded_iff {m n : ℕ} {r : ℝ[X][Y]} :
    BivariatePolyBounded m n r ↔ r.natDegree ≤ m ∧ ∀ k : ℕ, (r.coeff k).natDegree ≤ n :=
  Iff.rfl

/-- Fixing `x : ℝ` in `r ∈ \mathcal{P}^{m,n}[y,x]` yields a polynomial `r^x ∈ \mathcal{P}^m[y]`. -/
noncomputable def bivariateSliceX (r : ℝ[X][Y]) (x : ℝ) : ℝ[X] :=
  r.map (Polynomial.evalRingHom x)

/-- Evaluation of `bivariateSliceX r x` at `y` equals `r.evalEval x y`. -/
@[simp, grind =]
theorem bivariateSliceX_eval (r : ℝ[X][Y]) (x y : ℝ) :
    (bivariateSliceX r x).eval y = r.evalEval x y := by
  rw [bivariateSliceX, Polynomial.map_evalRingHom_eval]

/-- Fixing `x` preserves the `y`-degree bound `m` for `r ∈ BivariatePolyBounded m n`. -/
theorem bivariateSliceX_natDegree_le {m n : ℕ} {r : ℝ[X][Y]} (hr : BivariatePolyBounded m n r)
    (x : ℝ) :
    (bivariateSliceX r x).natDegree ≤ m :=
  (Polynomial.natDegree_map_le).trans hr.1

/-- Fixing `y : ℝ` in `r ∈ \mathcal{P}^{m,n}[y,x]` yields a polynomial `r_y ∈ \mathcal{P}^n[x]`. -/
noncomputable def bivariateSliceY (r : ℝ[X][Y]) (y : ℝ) : ℝ[X] :=
  r.eval (Polynomial.C y)

/-- Evaluation of `bivariateSliceY r y` at `x` equals `r.evalEval x y`. -/
@[simp, grind =]
theorem bivariateSliceY_eval (r : ℝ[X][Y]) (x y : ℝ) :
    (bivariateSliceY r y).eval x = r.evalEval x y :=
  rfl

/-- Fixing `y` preserves the `x`-degree bound `n` for `r ∈ BivariatePolyBounded m n`. -/
theorem bivariateSliceY_natDegree_le {m n : ℕ} {r : ℝ[X][Y]} (hr : BivariatePolyBounded m n r)
    (y : ℝ) :
    (bivariateSliceY r y).natDegree ≤ n := by
  rw [bivariateSliceY, Polynomial.eval_eq_sum_range]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun k _ ↦ ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : (r.coeff k).natDegree ≤ n := hr.2 k
  have h2 : ((Polynomial.C y) ^ k).natDegree = 0 := by
    rw [← Polynomial.C_pow]; exact Polynomial.natDegree_C _
  omega

/-- An infinite matrix `A : ℕ+ → ℕ+ → ℝ` is an `(n, m)`-polynomial matrix when every row is
interpolated on `ℕ+` by a real polynomial of degree `≤ n` and every column is interpolated on
`ℕ+` by a real polynomial of degree `≤ m`. -/
def IsPolynomialMatrix (n m : ℕ) (A : ℕ+ → ℕ+ → ℝ) : Prop :=
  (∀ i : ℕ+, ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ j : ℕ+, p.eval (j : ℝ) = A i j) ∧
  (∀ j : ℕ+, ∃ q : ℝ[X], q.natDegree ≤ m ∧ ∀ i : ℕ+, q.eval (i : ℝ) = A i j)

/-- Definitional unfolding equation for `IsPolynomialMatrix`. -/
theorem isPolynomialMatrix_def :
    IsPolynomialMatrix = fun n m (A : ℕ+ → ℕ+ → ℝ) ↦
      (∀ i : ℕ+, ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ j : ℕ+, p.eval (j : ℝ) = A i j) ∧
      (∀ j : ℕ+, ∃ q : ℝ[X], q.natDegree ≤ m ∧ ∀ i : ℕ+, q.eval (i : ℝ) = A i j) :=
  rfl

/-- Characterization of `IsPolynomialMatrix`. -/
@[simp, grind =]
theorem isPolynomialMatrix_iff {n m : ℕ} {A : ℕ+ → ℕ+ → ℝ} :
    IsPolynomialMatrix n m A ↔
      (∀ i : ℕ+, ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ j : ℕ+, p.eval (j : ℝ) = A i j) ∧
      (∀ j : ℕ+, ∃ q : ℝ[X], q.natDegree ≤ m ∧ ∀ i : ℕ+, q.eval (i : ℝ) = A i j) :=
  Iff.rfl

/-- A `0`-indexed infinite matrix `A : ℕ → ℕ → ℝ` is an `(n, m)`-polynomial matrix on `ℕ` when
every row is interpolated on `ℕ` by a polynomial of degree `≤ n` and every column is interpolated
on `ℕ` by a polynomial of degree `≤ m`. -/
def IsNatPolynomialMatrix (n m : ℕ) (A : ℕ → ℕ → ℝ) : Prop :=
  (∀ i : ℕ, ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ j : ℕ, p.eval (j : ℝ) = A i j) ∧
  (∀ j : ℕ, ∃ q : ℝ[X], q.natDegree ≤ m ∧ ∀ i : ℕ, q.eval (i : ℝ) = A i j)

/-- Definitional unfolding equation for `IsNatPolynomialMatrix`. -/
theorem isNatPolynomialMatrix_def :
    IsNatPolynomialMatrix = fun n m (A : ℕ → ℕ → ℝ) ↦
      (∀ i : ℕ, ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ j : ℕ, p.eval (j : ℝ) = A i j) ∧
      (∀ j : ℕ, ∃ q : ℝ[X], q.natDegree ≤ m ∧ ∀ i : ℕ, q.eval (i : ℝ) = A i j) :=
  rfl

/-- Characterization of `IsNatPolynomialMatrix`. -/
@[simp, grind =]
theorem isNatPolynomialMatrix_iff {n m : ℕ} {A : ℕ → ℕ → ℝ} :
    IsNatPolynomialMatrix n m A ↔
      (∀ i : ℕ, ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ j : ℕ, p.eval (j : ℝ) = A i j) ∧
      (∀ j : ℕ, ∃ q : ℝ[X], q.natDegree ≤ m ∧ ∀ i : ℕ, q.eval (i : ℝ) = A i j) :=
  Iff.rfl

/-- Shifting a `0`-indexed `(n, m)`-polynomial matrix by `(1, 1)` produces a `1`-indexed
`(n, m)`-polynomial matrix via polynomial shift `X - 1`. -/
theorem IsNatPolynomialMatrix.to_pnat {n m : ℕ} {A : ℕ → ℕ → ℝ}
    (hA : IsNatPolynomialMatrix n m A) :
    IsPolynomialMatrix n m (fun i j : ℕ+ ↦ A ((i : ℕ) - 1) ((j : ℕ) - 1)) := by
  rw [isPolynomialMatrix_iff]
  rw [isNatPolynomialMatrix_iff] at hA
  constructor
  · intro i
    obtain ⟨p, hpdeg, hp⟩ := hA.1 ((i : ℕ) - 1)
    refine ⟨p.comp (Polynomial.X - 1), ?_, fun j ↦ ?_⟩
    · refine (Polynomial.natDegree_comp_le).trans ?_
      rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C, mul_one]
      exact hpdeg
    · rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
      have hj : ((j : ℕ) : ℝ) - 1 = (((j : ℕ) - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub j.pos, Nat.cast_one]
      rw [hj]
      exact hp ((j : ℕ) - 1)
  · intro j
    obtain ⟨q, hqdeg, hq⟩ := hA.2 ((j : ℕ) - 1)
    refine ⟨q.comp (Polynomial.X - 1), ?_, fun i ↦ ?_⟩
    · refine (Polynomial.natDegree_comp_le).trans ?_
      rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C, mul_one]
      exact hqdeg
    · rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
      have hi : ((i : ℕ) : ℝ) - 1 = (((i : ℕ) - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub i.pos, Nat.cast_one]
      rw [hi]
      exact hq ((i : ℕ) - 1)

end MatrixDefs

/-! ### Section 5: $(m,\infty)$-isometries and $(m,\infty)$-sequences -/

section InftyDefs

/-- The subset of even indices in `[r, r + m]` is nonempty whenever `1 ≤ m`. -/
lemma even_filter_icc_nonempty (r m : ℕ) (hm : 1 ≤ m) :
    ((Finset.Icc r (r + m)).filter Even).Nonempty := by
  by_cases hr : Even r
  · exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right r m⟩, hr⟩⟩
  · refine ⟨r + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
    rw [Nat.not_even_iff_odd] at hr
    exact hr.add_odd odd_one

/-- The subset of odd indices in `[r, r + m]` is nonempty whenever `1 ≤ m`. -/
lemma odd_filter_icc_nonempty (r m : ℕ) (hm : 1 ≤ m) :
    ((Finset.Icc r (r + m)).filter Odd).Nonempty := by
  by_cases hr : Odd r
  · exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right r m⟩, hr⟩⟩
  · refine ⟨r + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
    rw [Nat.not_odd_iff_even] at hr
    exact hr.add_odd odd_one

/-- Maximum of `a k` over even indices `k ∈ [r, r + m]` (using `hm : 1 ≤ m`). -/
noncomputable def evenWindowMax (a : ℕ → ℝ) (r m : ℕ) (hm : 1 ≤ m) : ℝ :=
  ((Finset.Icc r (r + m)).filter Even).sup' (even_filter_icc_nonempty r m hm) a

/-- Maximum of `a k` over odd indices `k ∈ [r, r + m]` (using `hm : 1 ≤ m`). -/
noncomputable def oddWindowMax (a : ℕ → ℝ) (r m : ℕ) (hm : 1 ≤ m) : ℝ :=
  ((Finset.Icc r (r + m)).filter Odd).sup' (odd_filter_icc_nonempty r m hm) a

/-- Upper bound equivalence for `evenWindowMax`. -/
theorem evenWindowMax_le_iff {a : ℕ → ℝ} {r m : ℕ} (hm : 1 ≤ m) {M : ℝ} :
    evenWindowMax a r m hm ≤ M ↔ ∀ k ∈ Finset.Icc r (r + m), Even k → a k ≤ M := by
  rw [evenWindowMax, Finset.sup'_le_iff]
  simp only [Finset.mem_filter, and_imp]

/-- Upper bound equivalence for `oddWindowMax`. -/
theorem oddWindowMax_le_iff {a : ℕ → ℝ} {r m : ℕ} (hm : 1 ≤ m) {M : ℝ} :
    oddWindowMax a r m hm ≤ M ↔ ∀ k ∈ Finset.Icc r (r + m), Odd k → a k ≤ M := by
  rw [oddWindowMax, Finset.sup'_le_iff]
  simp only [Finset.mem_filter, and_imp]

/-- Each even-indexed term in `[r, r + m]` is bounded above by `evenWindowMax`. -/
theorem le_evenWindowMax (a : ℕ → ℝ) {r m : ℕ} (hm : 1 ≤ m) {k : ℕ}
    (hk : k ∈ Finset.Icc r (r + m)) (he : Even k) :
    a k ≤ evenWindowMax a r m hm :=
  Finset.le_sup' a (Finset.mem_filter.mpr ⟨hk, he⟩)

/-- Each odd-indexed term in `[r, r + m]` is bounded above by `oddWindowMax`. -/
theorem le_oddWindowMax (a : ℕ → ℝ) {r m : ℕ} (hm : 1 ≤ m) {k : ℕ}
    (hk : k ∈ Finset.Icc r (r + m)) (ho : Odd k) :
    a k ≤ oddWindowMax a r m hm :=
  Finset.le_sup' a (Finset.mem_filter.mpr ⟨hk, ho⟩)

/-- Existence of an even index in `[r, r + m]` attaining `evenWindowMax`. -/
theorem exists_eq_evenWindowMax (a : ℕ → ℝ) {r m : ℕ} (hm : 1 ≤ m) :
    ∃ k ∈ Finset.Icc r (r + m), Even k ∧ a k = evenWindowMax a r m hm := by
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' (even_filter_icc_nonempty r m hm) a
  rw [Finset.mem_filter] at hk
  exact ⟨k, hk.1, hk.2, hmax.symm⟩

/-- Existence of an odd index in `[r, r + m]` attaining `oddWindowMax`. -/
theorem exists_eq_oddWindowMax (a : ℕ → ℝ) {r m : ℕ} (hm : 1 ≤ m) :
    ∃ k ∈ Finset.Icc r (r + m), Odd k ∧ a k = oddWindowMax a r m hm := by
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' (odd_filter_icc_nonempty r m hm) a
  rw [Finset.mem_filter] at hk
  exact ⟨k, hk.1, hk.2, hmax.symm⟩

/-- A real sequence `a : ℕ → ℝ` is an `(m, ∞)`-sequence (`1 ≤ m`) when on every window
`[r, r + m]`, the maximum over even indices equals the maximum over odd indices. -/
def IsMInftySeq (m : ℕ) (a : ℕ → ℝ) : Prop :=
  ∃ hm : 1 ≤ m, ∀ r : ℕ, evenWindowMax a r m hm = oddWindowMax a r m hm

/-- Definitional unfolding equation for `IsMInftySeq`. -/
theorem isMInftySeq_def :
    IsMInftySeq = fun m a ↦
      ∃ hm : 1 ≤ m, ∀ r : ℕ, evenWindowMax a r m hm = oddWindowMax a r m hm :=
  rfl

/-- Explicit indexwise formulation of `IsMInftySeq`. -/
theorem isMInftySeq_iff {m : ℕ} {a : ℕ → ℝ} :
    IsMInftySeq m a ↔
      1 ≤ m ∧ ∀ r : ℕ,
        (∀ k ∈ Finset.Icc r (r + m), Even k → ∃ j ∈ Finset.Icc r (r + m), Odd j ∧ a k ≤ a j) ∧
        (∀ j ∈ Finset.Icc r (r + m), Odd j → ∃ k ∈ Finset.Icc r (r + m), Even k ∧ a j ≤ a k) := by
  constructor
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun r ↦ ⟨fun k hk hke ↦ ?_, fun j hj hjo ↦ ?_⟩⟩
    · obtain ⟨j₀, hj₀, hjo, hj₀eq⟩ := exists_eq_oddWindowMax a (r := r) hm
      refine ⟨j₀, hj₀, hjo, ?_⟩
      have h1 := le_evenWindowMax a hm hk hke
      rw [h r, ← hj₀eq] at h1
      exact h1
    · obtain ⟨k₀, hk₀, hke, hk₀eq⟩ := exists_eq_evenWindowMax a (r := r) hm
      refine ⟨k₀, hk₀, hke, ?_⟩
      have h1 := le_oddWindowMax a hm hj hjo
      rw [← h r, ← hk₀eq] at h1
      exact h1
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun r ↦ le_antisymm ?_ ?_⟩
    · rw [evenWindowMax_le_iff]
      intro k hk hke
      obtain ⟨j, hj, hjo, hle⟩ := (h r).1 k hk hke
      exact hle.trans (le_oddWindowMax a hm hj hjo)
    · rw [oddWindowMax_le_iff]
      intro j hj hjo
      obtain ⟨k, hk, hke, hle⟩ := (h r).2 j hj hjo
      exact hle.trans (le_evenWindowMax a hm hk hke)

/-- A bounded linear operator `T : X →L[𝕜] X` on a normed space `X` over a normed field `𝕜` is an
`(m, ∞)`-isometry (`1 ≤ m`) when for every `x : X`,
`evenWindowMax (fun k ↦ ‖(T ^ k) x‖) 0 m hm = oddWindowMax (fun k ↦ ‖(T ^ k) x‖) 0 m hm`. -/
def IsMInftyIsometry {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (m : ℕ) (T : X →L[𝕜] X) : Prop :=
  ∃ hm : 1 ≤ m, ∀ x : X,
    evenWindowMax (fun k ↦ ‖(T ^ k) x‖) 0 m hm = oddWindowMax (fun k ↦ ‖(T ^ k) x‖) 0 m hm

/-- Definitional unfolding equation for `IsMInftyIsometry`. -/
theorem isMInftyIsometry_def {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    IsMInftyIsometry (𝕜 := 𝕜) (X := X) = fun m T ↦
      ∃ hm : 1 ≤ m, ∀ x : X,
        evenWindowMax (fun k ↦ ‖(T ^ k) x‖) 0 m hm =
          oddWindowMax (fun k ↦ ‖(T ^ k) x‖) 0 m hm :=
  rfl

private lemma evenWindowMax_shift (a : ℕ → ℝ) (r m : ℕ) (hm : 1 ≤ m) :
    (if Even r then evenWindowMax a r m hm else oddWindowMax a r m hm) =
      evenWindowMax (fun k ↦ a (r + k)) 0 m hm := by
  by_cases hr : Even r
  · rw [ite_eq_left hr]
    apply le_antisymm
    · rw [evenWindowMax_le_iff]
      intro k hk hke
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Icc.mp hk).1
      have hte : Even t := (Nat.even_add.mp hke).mp hr
      have hmem : t ∈ Finset.Icc 0 (0 + m) := Finset.mem_Icc.mpr ⟨Nat.zero_le t, by
        have := (Finset.mem_Icc.mp hk).2; omega⟩
      exact le_evenWindowMax (fun k ↦ a (r + k)) hm hmem hte
    · rw [evenWindowMax_le_iff]
      intro t ht hte
      have hmem : r + t ∈ Finset.Icc r (r + m) := Finset.mem_Icc.mpr ⟨Nat.le_add_right r t, by
        have := (Finset.mem_Icc.mp ht).2; omega⟩
      exact le_evenWindowMax a hm hmem (hr.add hte)
  · rw [ite_eq_right hr]
    rw [Nat.not_even_iff_odd] at hr
    apply le_antisymm
    · rw [oddWindowMax_le_iff]
      intro k hk hko
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Icc.mp hk).1
      have hte : Even t := by
        rcases hr with ⟨a, rfl⟩
        rw [Nat.odd_iff] at hko
        exact ⟨t / 2, by omega⟩
      have hmem : t ∈ Finset.Icc 0 (0 + m) := Finset.mem_Icc.mpr ⟨Nat.zero_le t, by
        have := (Finset.mem_Icc.mp hk).2; omega⟩
      exact le_evenWindowMax (fun k ↦ a (r + k)) hm hmem hte
    · rw [evenWindowMax_le_iff]
      intro t ht hte
      have hmem : r + t ∈ Finset.Icc r (r + m) := Finset.mem_Icc.mpr ⟨Nat.le_add_right r t, by
        have := (Finset.mem_Icc.mp ht).2; omega⟩
      exact le_oddWindowMax a hm hmem (hr.add_even hte)

private lemma oddWindowMax_shift (a : ℕ → ℝ) (r m : ℕ) (hm : 1 ≤ m) :
    (if Even r then oddWindowMax a r m hm else evenWindowMax a r m hm) =
      oddWindowMax (fun k ↦ a (r + k)) 0 m hm := by
  by_cases hr : Even r
  · rw [ite_eq_left hr]
    apply le_antisymm
    · rw [oddWindowMax_le_iff]
      intro k hk hko
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Icc.mp hk).1
      have hto : Odd t := by
        rw [Nat.odd_add] at hko
        have hre : ¬ Odd r := Nat.not_odd_iff_even.mpr hr
        simpa [hre] using hko
      have hmem : t ∈ Finset.Icc 0 (0 + m) := Finset.mem_Icc.mpr ⟨Nat.zero_le t, by
        have := (Finset.mem_Icc.mp hk).2; omega⟩
      exact le_oddWindowMax (fun k ↦ a (r + k)) hm hmem hto
    · rw [oddWindowMax_le_iff]
      intro t ht hto
      have hmem : r + t ∈ Finset.Icc r (r + m) := Finset.mem_Icc.mpr ⟨Nat.le_add_right r t, by
        have := (Finset.mem_Icc.mp ht).2; omega⟩
      exact le_oddWindowMax a hm hmem (hr.add_odd hto)
  · rw [ite_eq_right hr]
    rw [Nat.not_even_iff_odd] at hr
    apply le_antisymm
    · rw [evenWindowMax_le_iff]
      intro k hk hke
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Icc.mp hk).1
      have hto : Odd t := by
        rw [Nat.even_add'] at hke
        simpa [hr] using hke
      have hmem : t ∈ Finset.Icc 0 (0 + m) := Finset.mem_Icc.mpr ⟨Nat.zero_le t, by
        have := (Finset.mem_Icc.mp hk).2; omega⟩
      exact le_oddWindowMax (fun k ↦ a (r + k)) hm hmem hto
    · rw [oddWindowMax_le_iff]
      intro t ht hto
      have hmem : r + t ∈ Finset.Icc r (r + m) := Finset.mem_Icc.mpr ⟨Nat.le_add_right r t, by
        have := (Finset.mem_Icc.mp ht).2; omega⟩
      exact le_evenWindowMax a hm hmem (hr.add_odd hto)

/-- Bridge between `(m, ∞)`-isometries and `(m, ∞)`-sequences via shifted windows: `T` is an
`(m, ∞)`-isometry iff for every `x : X`, the norm sequence `k ↦ ‖(T ^ k) x‖` is an
`(m, ∞)`-sequence. -/
theorem isMInftyIsometry_iff_isMInftySeq {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m : ℕ} {T : X →L[𝕜] X} :
    IsMInftyIsometry m T ↔ ∀ x : X, 1 ≤ m ∧ IsMInftySeq m (fun k ↦ ‖(T ^ k) x‖) := by
  constructor
  · rintro ⟨hm, hT⟩ x
    refine ⟨hm, hm, fun r ↦ ?_⟩
    have hstep := hT ((T ^ r) x)
    have hnorm : (fun k ↦ ‖(T ^ k) ((T ^ r) x)‖) = fun k ↦ ‖(T ^ (r + k)) x‖ := by
      ext k; rw [← mul_apply_eq_comp, ← pow_add, add_comm k r]
    rw [hnorm, ← evenWindowMax_shift (fun k ↦ ‖(T ^ k) x‖) r m hm,
      ← oddWindowMax_shift (fun k ↦ ‖(T ^ k) x‖) r m hm] at hstep
    by_cases hr : Even r
    · simp only [hr, ↓reduceIte] at hstep; exact hstep
    · simp only [hr, ↓reduceIte] at hstep; exact hstep.symm
  · intro h
    by_cases hm : 1 ≤ m
    · refine ⟨hm, fun x ↦ ?_⟩
      obtain ⟨_, hm', hseq⟩ := h x
      simpa using hseq 0
    · exact False.elim (hm (h 0).1)

/-- Explicit indexwise characterization of `IsMInftyIsometry`. -/
theorem isMInftyIsometry_iff {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m : ℕ} {T : X →L[𝕜] X} :
    IsMInftyIsometry m T ↔
      1 ≤ m ∧ ∀ x : X,
        (∀ k ∈ Finset.Icc 0 m, Even k →
          ∃ j ∈ Finset.Icc 0 m, Odd j ∧ ‖(T ^ k) x‖ ≤ ‖(T ^ j) x‖) ∧
        (∀ j ∈ Finset.Icc 0 m, Odd j →
          ∃ k ∈ Finset.Icc 0 m, Even k ∧ ‖(T ^ j) x‖ ≤ ‖(T ^ k) x‖) := by
  rw [isMInftyIsometry_iff_isMInftySeq]
  constructor
  · intro h
    have hm : 1 ≤ m := (h 0).1
    refine ⟨hm, fun x ↦ ?_⟩
    simpa only [zero_add] using ((isMInftySeq_iff).mp (h x).2).2 0
  · rintro ⟨hm, h⟩ x
    refine ⟨hm, hm, fun r ↦ ?_⟩
    have hx := h ((T ^ r) x)
    have hnorm : ∀ k, ‖(T ^ k) ((T ^ r) x)‖ = ‖(T ^ (r + k)) x‖ := fun k ↦ by
      rw [← mul_apply_eq_comp, ← pow_add, add_comm k r]
    have h0 : evenWindowMax (fun k ↦ ‖(T ^ (r + k)) x‖) 0 m hm =
        oddWindowMax (fun k ↦ ‖(T ^ (r + k)) x‖) 0 m hm := by
      apply le_antisymm
      · rw [evenWindowMax_le_iff]
        intro k hk hke
        obtain ⟨j, hj, hjo, hle⟩ := hx.1 k (by simpa only [zero_add] using hk) hke
        rw [hnorm, hnorm] at hle
        exact hle.trans (le_oddWindowMax (fun k ↦ ‖(T ^ (r + k)) x‖) hm
          (by simpa only [zero_add] using hj) hjo)
      · rw [oddWindowMax_le_iff]
        intro j hj hjo
        obtain ⟨k, hk, hke, hle⟩ := hx.2 j (by simpa only [zero_add] using hj) hjo
        rw [hnorm, hnorm] at hle
        exact hle.trans (le_evenWindowMax (fun k ↦ ‖(T ^ (r + k)) x‖) hm
          (by simpa only [zero_add] using hk) hke)
    rw [← evenWindowMax_shift (fun k ↦ ‖(T ^ k) x‖) r m hm,
      ← oddWindowMax_shift (fun k ↦ ‖(T ^ k) x‖) r m hm] at h0
    by_cases hr : Even r
    · simp only [hr, ↓reduceIte] at h0; exact h0
    · simp only [hr, ↓reduceIte] at h0; exact h0.symm

/-- Monotonicity in `m`: every `(m, ∞)`-sequence is an `(m + 1, ∞)`-sequence. -/
theorem IsMInftySeq.succ {m : ℕ} {a : ℕ → ℝ} (ha : IsMInftySeq m a) :
    IsMInftySeq (m + 1) a := by
  rw [isMInftySeq_iff] at ha ⊢
  refine ⟨by omega, fun r ↦ ⟨fun k hk hke ↦ ?_, fun j hj hjo ↦ ?_⟩⟩
  · have hkr : r ≤ k ∧ k ≤ r + (m + 1) := Finset.mem_Icc.mp hk
    by_cases hkm : k ≤ r + m
    · obtain ⟨j, hj, hjo, hle⟩ := (ha.2 r).1 k (Finset.mem_Icc.mpr ⟨hkr.1, hkm⟩) hke
      exact ⟨j, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
        have := (Finset.mem_Icc.mp hj).2; omega⟩, hjo, hle⟩
    · have hk_eq : k = r + (m + 1) := by omega
      have hkm1 : k ∈ Finset.Icc (r + 1) ((r + 1) + m) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      obtain ⟨j, hj, hjo, hle⟩ := (ha.2 (r + 1)).1 k hkm1 hke
      exact ⟨j, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
        by have := (Finset.mem_Icc.mp hj).2; omega⟩, hjo, hle⟩
  · have hjr : r ≤ j ∧ j ≤ r + (m + 1) := Finset.mem_Icc.mp hj
    by_cases hjm : j ≤ r + m
    · obtain ⟨k, hk, hke, hle⟩ := (ha.2 r).2 j (Finset.mem_Icc.mpr ⟨hjr.1, hjm⟩) hjo
      exact ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
        have := (Finset.mem_Icc.mp hk).2; omega⟩, hke, hle⟩
    · have hj_eq : j = r + (m + 1) := by omega
      have hjm1 : j ∈ Finset.Icc (r + 1) ((r + 1) + m) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      obtain ⟨k, hk, hke, hle⟩ := (ha.2 (r + 1)).2 j hjm1 hjo
      exact ⟨k, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
        by have := (Finset.mem_Icc.mp hk).2; omega⟩, hke, hle⟩

/-- Monotonicity in `m`: every `(m, ∞)`-isometry is an `(m + 1, ∞)`-isometry. -/
theorem IsMInftyIsometry.succ {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m : ℕ} {T : X →L[𝕜] X} (hT : IsMInftyIsometry m T) :
    IsMInftyIsometry (m + 1) T := by
  rw [isMInftyIsometry_iff_isMInftySeq] at hT ⊢
  intro x
  exact ⟨by omega, (hT x).2.succ⟩

/-- The inverse of an invertible `(m, ∞)`-isometry is an `(m, ∞)`-isometry. -/
theorem IsMInftyIsometry.inv {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m : ℕ} {T : X →L[𝕜] X}
    (hT : IsMInftyIsometry m T) (u : (X →L[𝕜] X)ˣ) (hu : (u : X →L[𝕜] X) = T) :
    IsMInftyIsometry m ((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) := by
  rw [isMInftyIsometry_iff] at hT ⊢
  refine ⟨hT.1, fun x ↦ ?_⟩
  let S : X →L[𝕜] X := (u⁻¹ : (X →L[𝕜] X)ˣ)
  have hx := hT.2 ((S ^ m) x)
  have hflip : ∀ k ∈ Finset.Icc 0 m, ‖(T ^ (m - k)) ((S ^ m) x)‖ = ‖(S ^ k) x‖ := fun k hk ↦ by
    have hk' : k ≤ m := (Finset.mem_Icc.mp hk).2
    rw [← mul_apply_eq_comp, mul_inv_pow_eq_pow_sub u hu (Nat.sub_le m k),
      Nat.sub_sub_self hk']
  by_cases hm_even : Even m
  · constructor
    · intro k hk hke
      have hmk_mem : m - k ∈ Finset.Icc 0 m := Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le m k⟩
      have hmk_even : Even (m - k) := by
        rcases hm_even with ⟨a, rfl⟩; rcases hke with ⟨b, rfl⟩
        have hk' := (Finset.mem_Icc.mp hk).2
        exact ⟨a - b, by omega⟩
      obtain ⟨j, hj, hjo, hle⟩ := hx.1 (m - k) hmk_mem hmk_even
      have hmj_mem : m - j ∈ Finset.Icc 0 m := Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le m j⟩
      have hmj_odd : Odd (m - j) := by
        have hj' := (Finset.mem_Icc.mp hj).2
        rw [Nat.odd_sub hj']
        simp [Nat.not_odd_iff_even.mpr hm_even, hjo]
      refine ⟨m - j, hmj_mem, hmj_odd, ?_⟩
      rw [← hflip k hk, ← hflip (m - j) hmj_mem, Nat.sub_sub_self (Finset.mem_Icc.mp hj).2]
      exact hle
    · intro j hj hjo
      have hmj_mem : m - j ∈ Finset.Icc 0 m := Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le m j⟩
      have hmj_odd : Odd (m - j) := by
        have hj' := (Finset.mem_Icc.mp hj).2
        rw [Nat.odd_sub hj']
        simp [Nat.not_odd_iff_even.mpr hm_even, hjo]
      obtain ⟨k, hk, hke, hle⟩ := hx.2 (m - j) hmj_mem hmj_odd
      have hmk_mem : m - k ∈ Finset.Icc 0 m := Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le m k⟩
      have hmk_even : Even (m - k) := by
        rcases hm_even with ⟨a, rfl⟩; rcases hke with ⟨b, rfl⟩
        have hk' := (Finset.mem_Icc.mp hk).2
        exact ⟨a - b, by omega⟩
      refine ⟨m - k, hmk_mem, hmk_even, ?_⟩
      rw [← hflip j hj, ← hflip (m - k) hmk_mem, Nat.sub_sub_self (Finset.mem_Icc.mp hk).2]
      exact hle
  · rw [Nat.not_even_iff_odd] at hm_even
    constructor
    · intro k hk hke
      have hmk_mem : m - k ∈ Finset.Icc 0 m := Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le m k⟩
      have hmk_odd : Odd (m - k) := by
        rcases hm_even with ⟨a, rfl⟩; rcases hke with ⟨b, rfl⟩
        have hk' := (Finset.mem_Icc.mp hk).2
        exact ⟨a - b, by omega⟩
      obtain ⟨j, hj, hje, hle⟩ := hx.2 (m - k) hmk_mem hmk_odd
      have hmj_mem : m - j ∈ Finset.Icc 0 m := Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le m j⟩
      have hmj_odd : Odd (m - j) := by
        rcases hm_even with ⟨a, rfl⟩; rcases hje with ⟨b, rfl⟩
        have hj' := (Finset.mem_Icc.mp hj).2
        exact ⟨a - b, by omega⟩
      refine ⟨m - j, hmj_mem, hmj_odd, ?_⟩
      rw [← hflip k hk, ← hflip (m - j) hmj_mem, Nat.sub_sub_self (Finset.mem_Icc.mp hj).2]
      exact hle
    · intro j hj hjo
      have hmj_mem : m - j ∈ Finset.Icc 0 m := Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le m j⟩
      have hmj_even : Even (m - j) := by
        rcases hm_even with ⟨a, rfl⟩; rcases hjo with ⟨b, rfl⟩
        have hj' := (Finset.mem_Icc.mp hj).2
        exact ⟨a - b, by omega⟩
      obtain ⟨k, hk, hko, hle⟩ := hx.1 (m - j) hmj_mem hmj_even
      have hmk_mem : m - k ∈ Finset.Icc 0 m := Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le m k⟩
      have hmk_even : Even (m - k) := by
        rcases hm_even with ⟨a, rfl⟩; rcases hko with ⟨b, rfl⟩
        have hk' := (Finset.mem_Icc.mp hk).2
        exact ⟨a - b, by omega⟩
      refine ⟨m - k, hmk_mem, hmk_even, ?_⟩
      rw [← hflip j hj, ← hflip (m - k) hmk_mem, Nat.sub_sub_self (Finset.mem_Icc.mp hk).2]
      exact hle

/-- Two-sided `ℤ`-indexed `(m, ∞)`-sequence (`1 ≤ m`). -/
def IsZInftySeq (m : ℕ) (a : ℤ → ℝ) : Prop :=
  1 ≤ m ∧ ∀ r : ℤ,
    (∀ k : ℤ, r ≤ k → k ≤ r + (m : ℤ) → Even k →
      ∃ j : ℤ, r ≤ j ∧ j ≤ r + (m : ℤ) ∧ Odd j ∧ a k ≤ a j) ∧
    (∀ j : ℤ, r ≤ j → j ≤ r + (m : ℤ) → Odd j →
      ∃ k : ℤ, r ≤ k ∧ k ≤ r + (m : ℤ) ∧ Even k ∧ a j ≤ a k)

/-- Definitional unfolding equation for `IsZInftySeq`. -/
theorem isZInftySeq_def :
    IsZInftySeq = fun (m : ℕ) (a : ℤ → ℝ) ↦
      1 ≤ m ∧ ∀ r : ℤ,
        (∀ k : ℤ, r ≤ k → k ≤ r + (m : ℤ) → Even k →
          ∃ j : ℤ, r ≤ j ∧ j ≤ r + (m : ℤ) ∧ Odd j ∧ a k ≤ a j) ∧
        (∀ j : ℤ, r ≤ j → j ≤ r + (m : ℤ) → Odd j →
          ∃ k : ℤ, r ≤ k ∧ k ≤ r + (m : ℤ) ∧ Even k ∧ a j ≤ a k) :=
  rfl

/-- Characterization of `IsZInftySeq`. -/
@[simp, grind =]
theorem isZInftySeq_iff {m : ℕ} {a : ℤ → ℝ} :
    IsZInftySeq m a ↔
      1 ≤ m ∧ ∀ r : ℤ,
        (∀ k : ℤ, r ≤ k → k ≤ r + (m : ℤ) → Even k →
          ∃ j : ℤ, r ≤ j ∧ j ≤ r + (m : ℤ) ∧ Odd j ∧ a k ≤ a j) ∧
        (∀ j : ℤ, r ≤ j → j ≤ r + (m : ℤ) → Odd j →
          ∃ k : ℤ, r ≤ k ∧ k ≤ r + (m : ℤ) ∧ Even k ∧ a j ≤ a k) :=
  Iff.rfl

/-- A finite binary word `w : List (Fin 2)` is a finite `(m, ∞)`-word (`1 ≤ m`) when every
contiguous window of length `m + 1` satisfies equality of even- and odd-indexed maxima (equivalently
every `1` at one parity is matched by a `1` at the opposite parity inside each window). -/
def IsFiniteMInftyWord (m : ℕ) (w : List (Fin 2)) : Prop :=
  1 ≤ m ∧ ∀ r : ℕ, r + m < w.length →
    (∀ k : ℕ, r ≤ k → k ≤ r + m → Even k → (hk : k < w.length) → w[k] = 1 →
      ∃ j : ℕ, r ≤ j ∧ j ≤ r + m ∧ Odd j ∧ ∃ hj : j < w.length, w[j] = 1) ∧
    (∀ j : ℕ, r ≤ j → j ≤ r + m → Odd j → (hj : j < w.length) → w[j] = 1 →
      ∃ k : ℕ, r ≤ k ∧ k ≤ r + m ∧ Even k ∧ ∃ hk : k < w.length, w[k] = 1)

/-- Definitional unfolding equation for `IsFiniteMInftyWord`. -/
theorem isFiniteMInftyWord_def :
    IsFiniteMInftyWord = fun m w ↦
      1 ≤ m ∧ ∀ r : ℕ, r + m < w.length →
        (∀ k : ℕ, r ≤ k → k ≤ r + m → Even k → (hk : k < w.length) → w[k] = 1 →
          ∃ j : ℕ, r ≤ j ∧ j ≤ r + m ∧ Odd j ∧ ∃ hj : j < w.length, w[j] = 1) ∧
        (∀ j : ℕ, r ≤ j → j ≤ r + m → Odd j → (hj : j < w.length) → w[j] = 1 →
          ∃ k : ℕ, r ≤ k ∧ k ≤ r + m ∧ Even k ∧ ∃ hk : k < w.length, w[k] = 1) :=
  rfl

/-- Characterization of `IsFiniteMInftyWord`. -/
@[simp, grind =]
theorem isFiniteMInftyWord_iff {m : ℕ} {w : List (Fin 2)} :
    IsFiniteMInftyWord m w ↔
      1 ≤ m ∧ ∀ r : ℕ, r + m < w.length →
        (∀ k : ℕ, r ≤ k → k ≤ r + m → Even k → (hk : k < w.length) → w[k] = 1 →
          ∃ j : ℕ, r ≤ j ∧ j ≤ r + m ∧ Odd j ∧ ∃ hj : j < w.length, w[j] = 1) ∧
        (∀ j : ℕ, r ≤ j → j ≤ r + m → Odd j → (hj : j < w.length) → w[j] = 1 →
          ∃ k : ℕ, r ≤ k ∧ k ≤ r + m ∧ Even k ∧ ∃ hk : k < w.length, w[k] = 1) :=
  Iff.rfl

end InftyDefs

end Papers.arxiv_2503_09654
