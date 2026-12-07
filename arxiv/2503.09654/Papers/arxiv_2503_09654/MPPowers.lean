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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2503_09654.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Int.GCD

/-!
# Powers, Invertible Reduction, and Root Extraction for $(m,p)$-Isometries

Formalization of Sections 1 and 2 of Michael Mackey's
*Revisiting products and powers of $(m,p)$ and $(m,\infty)$-isometries* (`arXiv:2503.09654v2`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2503_09654.isMPIsometry_iff_exists_polynomial`:
  polynomial interpolation characterization of $(m,p)$-isometries.
* `Papers.arxiv_2503_09654.IsMPSequence.regular_subseq`,
  `Papers.arxiv_2503_09654.IsMPIsometry.pow`:
  closure of $m$-sequences under regular subsequences and of $(m,p)$-isometries under powers
  `T ^ r` for general `r : ℕ` and `p : ℝ`.
* `Papers.arxiv_2503_09654.IsMPIsometry.eval_neg_nat_eq`,
  `Papers.arxiv_2503_09654.IsMPIsometry.eval_int_nonneg`,
  `Papers.arxiv_2503_09654.even_natDegree_of_forall_int_nonneg`,
  `Papers.arxiv_2503_09654.IsMPIsometry.pred_of_even_inv`,
  `Papers.arxiv_2503_09654.IsMPIsometry.of_two_mul_succ_inv`:
  negative-index extension for invertible $(m,p)$-isometries and reduction from even order
  `m` to `m - 1`.
* `Papers.arxiv_2503_09654.IsMPSequence.min_of_subseq`,
  `Papers.arxiv_2503_09654.IsMPIsometry.min_of_pow`:
  common-order minimization when `T ^ r` and `T ^ s` (`0 < r`, `0 < s`) are $(m,p)$- and
  $(n,p)$-isometries.
* `Papers.arxiv_2503_09654.alternatingScaleCLM`,
  `Papers.arxiv_2503_09654.alternatingScaleCLM_sq`,
  `Papers.arxiv_2503_09654.alternatingScaleCLM_sq_isMPIsometry`,
  `Papers.arxiv_2503_09654.alternatingScaleCLM_not_isMPIsometry`:
  counterexample $T(x,y) = (2y, x/2)$ on $\mathbb{C}^2$ showing roots of $(m,p)$-isometries
  need not be $(m,p)$-isometries.
* `Papers.arxiv_2503_09654.IsMPSequence.gcd_of_shifted_subseq`,
  `Papers.arxiv_2503_09654.IsMPIsometry.gcd_of_pow`,
  `Papers.arxiv_2503_09654.IsMPIsometry.gcd_of_pow_min`:
  GCD root extraction without invertibility of `T`.

## Source correspondence

* `main.tex`:
  - Section 1: `isMPIsometry_iff_exists_polynomial`.
  - Section 2: `IsMPIsometry.pow`.
  - Section 2 (Proposition, Bayart Prop 2.4(b)): `IsMPIsometry.eval_neg_nat_eq`,
    `IsMPIsometry.eval_int_nonneg`, `even_natDegree_of_forall_int_nonneg`,
    `IsMPIsometry.pred_of_even_inv`, `IsMPIsometry.of_two_mul_succ_inv`.
  - Section 2: `IsMPIsometry.min_of_pow`.
  - Section 2 (counterexample on $\mathbb{C}^2$): `alternatingScaleCLM`,
    `alternatingScaleCLM_sq`, `alternatingScaleCLM_sq_isMPIsometry`,
    `alternatingScaleCLM_not_isMPIsometry`.
  - Section 2: `IsMPIsometry.gcd_of_pow`, `IsMPIsometry.gcd_of_pow_min`.
  - Section 2: `IsMPSequence.regular_subseq`,
    `IsMPSequence.pred_of_even_int_shifts`, `IsMPSequence.min_of_subseq`,
    `IsMPSequence.gcd_of_shifted_subseq`, `IsMPSequence.gcd_of_subseq`,
    `IsMPSequence.gcd_of_shifted_subseq_min`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2503_09654

/-! ### Helper lemmas -/

private lemma poly_eq_of_inj_eval_eq {p q : ℝ[X]} {f : ℕ → ℝ} (hf : Function.Injective f)
    (h : ∀ n : ℕ, p.eval (f n) = q.eval (f n)) : p = q :=
  Polynomial.eq_of_infinite_eval_eq p q <|
    (Set.infinite_range_of_injective hf).mono <| by
      rintro _ ⟨n, rfl⟩
      exact h n

private lemma mul_inv_pow_eq_pow_sub_left {R : Type*} [MonoidWithZero R]
    {T : R} (u : Rˣ) (hu : (u : R) = T) {n d : ℕ} (hd : d ≤ n) :
    T ^ n * ((u⁻¹ : Rˣ) : R) ^ d = T ^ (n - d) := by
  rw [← hu]
  have h1 : (u : R) ^ n * ((u⁻¹ : Rˣ) : R) ^ d = (((u ^ n * (u⁻¹) ^ d : Rˣ)) : R) := by
    simp
  have h2 : (u : R) ^ (n - d) = (((u ^ (n - d) : Rˣ)) : R) := by
    simp
  rw [h1, h2]
  congr 1
  have hn : n = (n - d) + d := (Nat.sub_add_cancel hd).symm
  conv_lhs => rw [hn, pow_add, mul_assoc]
  have hcancel : u ^ d * u⁻¹ ^ d = 1 := by
    clear hd h1 h2 hn
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc u u⁻¹ (u⁻¹ ^ d), mul_inv_cancel, one_mul,
        ih]
  rw [hcancel, mul_one]

private lemma exists_bezout_pos_sub {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hc : Nat.Coprime r s) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a * r = 1 + b * s := by
  let A : ℤ := Nat.gcdA r s
  let B : ℤ := Nat.gcdB r s
  have hbez : (1 : ℤ) = (r : ℤ) * A + (s : ℤ) * B := by
    simpa [A, B, hc.gcd_eq_one] using (Nat.gcd_eq_gcd_ab r s)
  let M : ℕ := A.natAbs + B.natAbs + 1
  let aZ : ℤ := A + (M : ℤ) * (s : ℤ)
  let bZ : ℤ := -B + (M : ℤ) * (r : ℤ)
  have hr1 : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hs1 : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
  have hAabs : -(A.natAbs : ℤ) ≤ A := by
    rw [Int.natCast_natAbs]
    exact neg_abs_le A
  have hBabs : -(B.natAbs : ℤ) ≤ -B := by
    rw [Int.natCast_natAbs]
    linarith [le_abs_self B]
  have hMgeA : (A.natAbs : ℤ) + 1 ≤ (M : ℤ) := by
    simp only [M, Nat.cast_add, Nat.cast_one]
    linarith [Int.natCast_nonneg B.natAbs]
  have hMgeB : (B.natAbs : ℤ) + 1 ≤ (M : ℤ) := by
    simp only [M, Nat.cast_add, Nat.cast_one]
    linarith [Int.natCast_nonneg A.natAbs]
  have haZ_pos : 0 < aZ := by
    have hMs : (M : ℤ) ≤ (M : ℤ) * (s : ℤ) :=
      le_mul_of_one_le_right (Int.natCast_nonneg M) hs1
    dsimp only [aZ]
    linarith
  have hbZ_pos : 0 < bZ := by
    have hMr : (M : ℤ) ≤ (M : ℤ) * (r : ℤ) :=
      le_mul_of_one_le_right (Int.natCast_nonneg M) hr1
    dsimp only [bZ]
    linarith
  refine ⟨aZ.toNat, bZ.toNat, ?_, ?_, ?_⟩
  · exact Int.pos_iff_toNat_pos.mp haZ_pos
  · exact Int.pos_iff_toNat_pos.mp hbZ_pos
  · zify
    rw [Int.toNat_of_nonneg haZ_pos.le, Int.toNat_of_nonneg hbZ_pos.le]
    dsimp only [aZ, bZ]
    linarith

/-! ### Section 1: Polynomial characterization and basic properties -/

section PolyChar

/-- Every `$m$-sequence` satisfies `1 ≤ m`. -/
theorem IsMPSequence.one_le {m : ℕ} {a : ℕ → ℝ} (ha : IsMPSequence m a) : 1 ≤ m :=
  (isMPSequence_iff.mp ha).1

/-- Every `$(m, p)$-isometry` satisfies `1 ≤ m`. -/
theorem IsMPIsometry.one_le {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m : ℕ} {p : ℝ} {T : X →L[𝕜] X} (hT : IsMPIsometry m p T) : 1 ≤ m :=
  (isMPIsometry_iff.mp hT).1

/-- Order monotonicity for `$m$-sequences`: if `m ≤ n` then any `$m$-sequence` is an
`$n$-sequence`. -/
theorem IsMPSequence.mono {m n : ℕ} {a : ℕ → ℝ} (hmn : m ≤ n) (ha : IsMPSequence m a) :
    IsMPSequence n a := by
  induction n, hmn using Nat.le_induction with
  | base => exact ha
  | succ _ _ ih => exact ih.succ

/-- Order monotonicity for `$(m, p)$-isometries`: if `m ≤ n` then any `$(m, p)$-isometry` is an
`$(n, p)$-isometry`. -/
theorem IsMPIsometry.mono {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m n : ℕ} {p : ℝ} {T : X →L[𝕜] X} (hmn : m ≤ n)
    (hT : IsMPIsometry m p T) : IsMPIsometry n p T := by
  induction n, hmn using Nat.le_induction with
  | base => exact hT
  | succ _ _ ih => exact ih.succ

/-- Polynomial characterization of `$(m, p)$-isometries` (`1 ≤ m`): `T` is an `$(m, p)$-isometry`
if and only if for every `x : X` there exists a real polynomial `q` of degree `≤ m - 1`
interpolating `n ↦ ‖(T ^ n) x‖ ^ p`. -/
theorem isMPIsometry_iff_exists_polynomial {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m : ℕ} {p : ℝ} {T : X →L[𝕜] X} (hm : 1 ≤ m) :
    IsMPIsometry m p T ↔
      ∀ x : X, ∃ q : ℝ[X], q.natDegree ≤ m - 1 ∧ ∀ n : ℕ, ‖(T ^ n) x‖ ^ p = q.eval (n : ℝ) := by
  rw [isMPIsometry_iff_isMPSequence]
  constructor
  · intro h x
    obtain ⟨q, hdeg, hq⟩ := (isMPSequence_iff_exists_polynomial hm).mp (h x).2
    exact ⟨q, hdeg, fun n ↦ (hq n).symm⟩
  · intro h x
    refine ⟨hm, (isMPSequence_iff_exists_polynomial hm).mpr ?_⟩
    obtain ⟨q, hdeg, hq⟩ := h x
    exact ⟨q, hdeg, fun n ↦ (hq n).symm⟩

/-- Unconditional polynomial characterization of `$(m, p)$-isometries`, carrying `1 ≤ m` explicitly
on the right-hand side. -/
theorem isMPIsometry_iff_exists_polynomial' {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m : ℕ} {p : ℝ} {T : X →L[𝕜] X} :
    IsMPIsometry m p T ↔
      1 ≤ m ∧ ∀ x : X,
        ∃ q : ℝ[X], q.natDegree ≤ m - 1 ∧ ∀ n : ℕ, ‖(T ^ n) x‖ ^ p = q.eval (n : ℝ) := by
  constructor
  · intro hT
    exact ⟨hT.one_le, (isMPIsometry_iff_exists_polynomial hT.one_le).mp hT⟩
  · rintro ⟨hm, h⟩
    exact (isMPIsometry_iff_exists_polynomial hm).mpr h

end PolyChar

/-! ### Section 2: Powers, invertible degree reduction, minimization, counterexample, and GCD -/

section PowersAndSequences

/-- Any regular subsequence `n ↦ a (r * n)` (`r : ℕ`) of an `$m$-sequence` is again an
`$m$-sequence`. -/
theorem IsMPSequence.regular_subseq {m : ℕ} {a : ℕ → ℝ} (ha : IsMPSequence m a) (r : ℕ) :
    IsMPSequence m (fun n ↦ a (r * n)) := by
  have hm : 1 ≤ m := ha.one_le
  rw [isMPSequence_iff_exists_polynomial hm] at ha ⊢
  obtain ⟨q, hdeg, hq⟩ := ha
  refine ⟨q.comp (Polynomial.C (r : ℝ) * Polynomial.X), ?_, fun n ↦ ?_⟩
  · refine Polynomial.natDegree_comp_le.trans ?_
    have hlin : (Polynomial.C (r : ℝ) * Polynomial.X).natDegree ≤ 1 := by
      refine Polynomial.natDegree_mul_le.trans ?_
      simp
    exact (Nat.mul_le_mul_left q.natDegree hlin).trans (by simpa using hdeg)
  · simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [← Nat.cast_mul]
    exact hq (r * n)

/-- Every power `T ^ r` (`r : ℕ`) of an `$(m, p)$-isometry` is again an `$(m, p)$-isometry` (for
arbitrary `p : ℝ`). -/
theorem IsMPIsometry.pow {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m : ℕ} {p : ℝ} {T : X →L[𝕜] X} (hT : IsMPIsometry m p T) (r : ℕ) :
    IsMPIsometry m p (T ^ r) := by
  rw [isMPIsometry_iff_isMPSequence] at hT ⊢
  intro x
  refine ⟨(hT x).1, ?_⟩
  have hseq : (fun n : ℕ ↦ ‖((T ^ r) ^ n) x‖ ^ p) = fun n ↦ ‖(T ^ (r * n)) x‖ ^ p := by
    ext n
    rw [← pow_mul]
  rw [hseq]
  exact (hT x).2.regular_subseq r

/-- Negative-index polynomial extension for an invertible `$(m, p)$-isometry`: if `q` interpolates
`n ↦ ‖(T ^ n) x‖ ^ p` on `ℕ`, then `q (-d) = ‖(T⁻¹ ^ d) x‖ ^ p` for every `d : ℕ`. -/
theorem IsMPIsometry.eval_neg_nat_eq {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m : ℕ} {p : ℝ} {T : X →L[𝕜] X} (hT : IsMPIsometry m p T)
    (u : (X →L[𝕜] X)ˣ) (hu : (u : X →L[𝕜] X) = T) {x : X} {q : ℝ[X]}
    (hq : ∀ n : ℕ, ‖(T ^ n) x‖ ^ p = q.eval (n : ℝ)) (d : ℕ) :
    q.eval (-(d : ℝ)) = ‖(((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) ^ d) x‖ ^ p := by
  let S : X →L[𝕜] X := (u⁻¹ : (X →L[𝕜] X)ˣ)
  obtain ⟨q', _, hq'⟩ :=
    (isMPIsometry_iff_exists_polynomial hT.one_le).mp hT ((S ^ d) x)
  have hpoly : q.comp (Polynomial.X - Polynomial.C (d : ℝ)) = q' := by
    refine poly_eq_of_inj_eval_eq (f := fun k : ℕ ↦ ((d + k : ℕ) : ℝ))
      (Nat.cast_injective.comp (fun _ _ h ↦ add_left_cancel h)) fun k ↦ ?_
    simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hcast : ((d + k : ℕ) : ℝ) - (d : ℝ) = (k : ℝ) := by
      rw [Nat.cast_add, add_sub_cancel_left]
    rw [hcast, ← hq k, ← hq' (d + k)]
    have hpow : (T ^ (d + k)) ((S ^ d) x) = (T ^ k) x := by
      rw [← mul_apply_eq_comp, mul_inv_pow_eq_pow_sub_left u hu (Nat.le_add_right d k),
        Nat.add_sub_cancel_left]
    rw [hpow]
  have hev := congrArg (Polynomial.eval (0 : ℝ)) hpoly
  simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    zero_sub] at hev
  have h0 := hq' 0
  simp only [Nat.cast_zero, pow_zero, one_apply_eq_self] at h0
  rw [hev, ← h0]

/-- For an invertible `$(m, p)$-isometry`, any polynomial interpolating `n ↦ ‖(T ^ n) x‖ ^ p` on
`ℕ` is nonnegative on all integers `z : ℤ`. -/
theorem IsMPIsometry.eval_int_nonneg {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m : ℕ} {p : ℝ} {T : X →L[𝕜] X} (hT : IsMPIsometry m p T)
    (u : (X →L[𝕜] X)ˣ) (hu : (u : X →L[𝕜] X) = T) {x : X} {q : ℝ[X]}
    (hq : ∀ n : ℕ, ‖(T ^ n) x‖ ^ p = q.eval (n : ℝ)) (z : ℤ) :
    0 ≤ q.eval (z : ℝ) := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · simp only [Int.cast_natCast, ← hq n]
    exact Real.rpow_nonneg (norm_nonneg _) p
  · simp only [Int.cast_neg, Int.cast_natCast, hT.eval_neg_nat_eq u hu hq n]
    exact Real.rpow_nonneg (norm_nonneg _) p

/-- Any real polynomial that is nonnegative on every integer `z : ℤ` has even `natDegree`. -/
theorem even_natDegree_of_forall_int_nonneg {q : ℝ[X]} (hq : ∀ z : ℤ, 0 ≤ q.eval (z : ℝ)) :
    Even q.natDegree := by
  by_contra hneven
  have hodd : Odd q.natDegree := Nat.not_even_iff_odd.mp hneven
  have hdeg : 0 < q.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hodd.pos
  rcases le_or_gt q.leadingCoeff 0 with hlc | hlc
  · have htend :=
      (q.tendsto_atBot_of_leadingCoeff_nonpos hdeg hlc).comp tendsto_natCast_atTop_atTop
    obtain ⟨n, hn⟩ := (Filter.tendsto_atBot.mp htend (-1)).exists
    have hnonneg := hq (n : ℤ)
    simp only [Int.cast_natCast] at hnonneg
    dsimp only [Function.comp_def] at hn
    linarith
  · let q' : ℝ[X] := q.comp (-Polynomial.X)
    have hdeg' : 0 < q'.degree := by
      refine Polynomial.natDegree_pos_iff_degree_pos.mp ?_
      have hnd : q'.natDegree = q.natDegree := by
        simp [q', Polynomial.natDegree_comp]
      rw [hnd]
      exact hodd.pos
    have hlc' : q'.leadingCoeff ≤ 0 := by
      have h1 : q'.leadingCoeff = (-1 : ℝ) ^ q.natDegree * q.leadingCoeff := by
        simp [q', Polynomial.comp_neg_X_leadingCoeff_eq]
      rw [h1, hodd.neg_one_pow]
      linarith
    have htend :=
      (q'.tendsto_atBot_of_leadingCoeff_nonpos hdeg' hlc').comp tendsto_natCast_atTop_atTop
    obtain ⟨n, hn⟩ := (Filter.tendsto_atBot.mp htend (-1)).exists
    have hnonneg := hq (-(n : ℤ))
    simp only [Int.cast_neg, Int.cast_natCast] at hnonneg
    dsimp only [Function.comp_def, q'] at hn
    simp only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X] at hn
    linarith

/-- Sequence-level even-order reduction: if a nonnegative two-sided sequence `a : ℤ → ℝ`
satisfies `IsMPSequence m (fun n : ℕ ↦ a (n - d))` for every `d : ℕ` and `m` is even, then
`fun n : ℕ ↦ a n` is an `(m - 1)`-sequence. -/
theorem IsMPSequence.pred_of_even_int_shifts {m : ℕ} {a : ℤ → ℝ}
    (ha : IsMPSequence m (fun n : ℕ ↦ a n))
    (hshift : ∀ d : ℕ, IsMPSequence m (fun n : ℕ ↦ a ((n : ℤ) - d)))
    (hnonneg : ∀ z : ℤ, 0 ≤ a z) (hm : Even m) :
    IsMPSequence (m - 1) (fun n : ℕ ↦ a n) := by
  have hm1 : 1 ≤ m := ha.one_le
  have hm2 : 2 ≤ m := by
    rcases hm with ⟨k, rfl⟩
    omega
  obtain ⟨q, hqdeg, hq⟩ := (isMPSequence_iff_exists_polynomial hm1).mp ha
  have hq_int : ∀ z : ℤ, 0 ≤ q.eval (z : ℝ) := by
    intro z
    rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
    · simp only [Int.cast_natCast, hq n]
      exact hnonneg n
    · obtain ⟨q', _, hq'⟩ := (isMPSequence_iff_exists_polynomial hm1).mp (hshift n)
      have hpoly : q.comp (Polynomial.X - Polynomial.C (n : ℝ)) = q' := by
        refine poly_eq_of_inj_eval_eq (f := fun k : ℕ ↦ ((n + k : ℕ) : ℝ))
          (Nat.cast_injective.comp (fun _ _ h ↦ add_left_cancel h)) fun k ↦ ?_
        simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        have hcast : ((n + k : ℕ) : ℝ) - (n : ℝ) = (k : ℝ) := by
          rw [Nat.cast_add, add_sub_cancel_left]
        rw [hcast, hq k, hq' (n + k)]
        have hz : (((n + k : ℕ) : ℤ) - (n : ℤ)) = (k : ℤ) := by omega
        rw [hz]
      have hev := congrArg (Polynomial.eval (0 : ℝ)) hpoly
      simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        zero_sub] at hev
      have h0 := hq' 0
      simp only [Nat.cast_zero, zero_sub] at h0
      simp only [Int.cast_neg, Int.cast_natCast, hev, h0]
      exact hnonneg (-(n : ℤ))
  have hqeven : Even q.natDegree := even_natDegree_of_forall_int_nonneg hq_int
  have hmodd : Odd (m - 1) := by
    rcases hm with ⟨k, rfl⟩
    have hk : 1 ≤ k := by omega
    refine ⟨k - 1, ?_⟩
    omega
  have hne : q.natDegree ≠ m - 1 := by
    intro heq
    rw [heq] at hqeven
    exact (Nat.not_even_iff_odd.mpr hmodd) hqeven
  have hqdeg' : q.natDegree ≤ (m - 1) - 1 := by omega
  exact (isMPSequence_iff_exists_polynomial (by omega : 1 ≤ m - 1)).mpr ⟨q, hqdeg', hq⟩

/-- Every invertible `$(m, p)$-isometry` with `m` even is an `$(m - 1, p)$-isometry`. -/
theorem IsMPIsometry.pred_of_even_inv {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m : ℕ} {p : ℝ} {T : X →L[𝕜] X} (hT : IsMPIsometry m p T)
    (u : (X →L[𝕜] X)ˣ) (hu : (u : X →L[𝕜] X) = T) (hm : Even m) :
    IsMPIsometry (m - 1) p T := by
  have hm2 : 2 ≤ m := by
    have hm1 := hT.one_le
    rcases hm with ⟨k, rfl⟩
    omega
  refine (isMPIsometry_iff_exists_polynomial (by omega : 1 ≤ m - 1)).mpr fun x ↦ ?_
  obtain ⟨q, hqdeg, hq⟩ := (isMPIsometry_iff_exists_polynomial hT.one_le).mp hT x
  have hqeven : Even q.natDegree :=
    even_natDegree_of_forall_int_nonneg (hT.eval_int_nonneg u hu hq)
  have hmodd : Odd (m - 1) := by
    rcases hm with ⟨k, rfl⟩
    refine ⟨k - 1, ?_⟩
    omega
  have hne : q.natDegree ≠ m - 1 := by
    intro heq
    rw [heq] at hqeven
    exact (Nat.not_even_iff_odd.mpr hmodd) hqeven
  exact ⟨q, by omega, hq⟩

/-- Explicit odd-order corollary of even-order reduction for invertible operators: any invertible
`(2 * (k + 1), p)`-isometry is a `(2 * k + 1, p)`-isometry. -/
theorem IsMPIsometry.of_two_mul_succ_inv {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {k : ℕ} {p : ℝ} {T : X →L[𝕜] X}
    (hT : IsMPIsometry (2 * (k + 1)) p T) (u : (X →L[𝕜] X)ˣ) (hu : (u : X →L[𝕜] X) = T) :
    IsMPIsometry (2 * k + 1) p T := by
  have heq : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [← heq]
  exact hT.pred_of_even_inv u hu ⟨k + 1, by omega⟩

/-- Common-order minimization for regular subsequences (`0 < r`, `0 < s`): if `n ↦ a (r * n)` is
an `$m$-sequence` and `n ↦ a (s * n)` is an `$n$-sequence`, then both are `(min m n)`-sequences. -/
theorem IsMPSequence.min_of_subseq {m n r s : ℕ} {a : ℕ → ℝ} (hr : 0 < r) (hs : 0 < s)
    (har : IsMPSequence m (fun k ↦ a (r * k))) (has : IsMPSequence n (fun k ↦ a (s * k))) :
    IsMPSequence (min m n) (fun k ↦ a (r * k)) ∧ IsMPSequence (min m n) (fun k ↦ a (s * k)) := by
  have hm : 1 ≤ m := har.one_le
  have hn : 1 ≤ n := has.one_le
  have hmin : 1 ≤ min m n := le_min hm hn
  obtain ⟨qr, hqr_deg, hqr⟩ := (isMPSequence_iff_exists_polynomial hm).mp har
  obtain ⟨qs, hqs_deg, hqs⟩ := (isMPSequence_iff_exists_polynomial hn).mp has
  have hcomp :
      qr.comp (Polynomial.C (s : ℝ) * Polynomial.X) =
        qs.comp (Polynomial.C (r : ℝ) * Polynomial.X) := by
    refine poly_eq_of_inj_eval_eq (f := fun k : ℕ ↦ (k : ℝ)) Nat.cast_injective fun k ↦ ?_
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [← Nat.cast_mul, ← Nat.cast_mul, hqr (s * k), hqs (r * k), mul_left_comm]
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hdeg_eq : qr.natDegree = qs.natDegree := by
    have h1 := congrArg Polynomial.natDegree hcomp
    rwa [Polynomial.natDegree_comp, Polynomial.natDegree_comp, Polynomial.natDegree_C_mul hs0,
      Polynomial.natDegree_C_mul hr0, Polynomial.natDegree_X, mul_one, mul_one] at h1
  have hqr_min : qr.natDegree ≤ min m n - 1 := by omega
  have hqs_min : qs.natDegree ≤ min m n - 1 := by omega
  exact ⟨(isMPSequence_iff_exists_polynomial hmin).mpr ⟨qr, hqr_min, hqr⟩,
    (isMPSequence_iff_exists_polynomial hmin).mpr ⟨qs, hqs_min, hqs⟩⟩

/-- Common-order minimization for powers (`0 < r`, `0 < s`): if `T ^ r` is an `$(m, p)$-isometry`
and `T ^ s` is an `$(n, p)$-isometry`, then both are `(min m n, p)`-isometries. -/
theorem IsMPIsometry.min_of_pow {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m n r s : ℕ} {p : ℝ} {T : X →L[𝕜] X} (hr : 0 < r) (hs : 0 < s)
    (hTr : IsMPIsometry m p (T ^ r)) (hTs : IsMPIsometry n p (T ^ s)) :
    IsMPIsometry (min m n) p (T ^ r) ∧ IsMPIsometry (min m n) p (T ^ s) := by
  have hmin : 1 ≤ min m n := le_min hTr.one_le hTs.one_le
  rw [isMPIsometry_iff_isMPSequence] at hTr hTs
  have hpow : ∀ (x : X) (t : ℕ),
      (fun k : ℕ ↦ ‖((T ^ t) ^ k) x‖ ^ p) = fun k ↦ ‖(T ^ (t * k)) x‖ ^ p := by
    intro x t
    ext k
    rw [← pow_mul]
  have hres : ∀ x : X,
      IsMPSequence (min m n) (fun k ↦ ‖((T ^ r) ^ k) x‖ ^ p) ∧
        IsMPSequence (min m n) (fun k ↦ ‖((T ^ s) ^ k) x‖ ^ p) := by
    intro x
    have hr' := (hTr x).2
    have hs' := (hTs x).2
    rw [hpow x r] at hr' ⊢
    rw [hpow x s] at hs' ⊢
    exact IsMPSequence.min_of_subseq (a := fun k ↦ ‖(T ^ k) x‖ ^ p) hr hs hr' hs'
  exact ⟨isMPIsometry_iff_isMPSequence.mpr fun x ↦ ⟨hmin, (hres x).1⟩,
    isMPIsometry_iff_isMPSequence.mpr fun x ↦ ⟨hmin, (hres x).2⟩⟩

/-! ### Counterexample on $\mathbb{C}^2$: $T(x,y) = (2y, x/2)$ -/

/-- The bounded linear operator `T (x, y) = (2y, x / 2)` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def alternatingScaleCLM :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ((2 : ℂ) • EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 0 1) +
    ((2 : ℂ)⁻¹ • EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 1 1)

/-- Action formula for `alternatingScaleCLM` on `EuclideanSpace ℂ (Fin 2)`. -/
@[simp]
theorem alternatingScaleCLM_apply (x : EuclideanSpace ℂ (Fin 2)) :
    alternatingScaleCLM x =
      (2 * x 1) • EuclideanSpace.single 0 (1 : ℂ) +
        (x 0 / 2) • EuclideanSpace.single 1 (1 : ℂ) := by
  simp [alternatingScaleCLM, div_eq_mul_inv, mul_comm]

/-- Zeroth coordinate of `alternatingScaleCLM x` equals `2 * x 1`. -/
theorem alternatingScaleCLM_apply_zero (x : EuclideanSpace ℂ (Fin 2)) :
    alternatingScaleCLM x 0 = 2 * x 1 := by
  simp

/-- First coordinate of `alternatingScaleCLM x` equals `x 0 / 2`. -/
theorem alternatingScaleCLM_apply_one (x : EuclideanSpace ℂ (Fin 2)) :
    alternatingScaleCLM x 1 = x 0 / 2 := by
  simp

/-- `alternatingScaleCLM ^ 2 = 1` on `EuclideanSpace ℂ (Fin 2)`. -/
@[simp]
theorem alternatingScaleCLM_sq : alternatingScaleCLM ^ 2 = 1 := by
  ext x i
  rw [sq, mul_apply_eq_comp, one_apply_eq_self]
  fin_cases i
  · simp
    ring
  · simp

/-- `alternatingScaleCLM` packaged as a unit of `End (EuclideanSpace ℂ (Fin 2))`. -/
@[expose]
noncomputable def alternatingScaleCLM_unit :
    (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ where
  val := alternatingScaleCLM
  inv := alternatingScaleCLM
  val_inv := by rw [← sq, alternatingScaleCLM_sq]
  inv_val := by rw [← sq, alternatingScaleCLM_sq]

/-- Coercion of `alternatingScaleCLM_unit` to a continuous linear map equals `alternatingScaleCLM`.
-/
@[simp]
theorem alternatingScaleCLM_unit_coe :
    (alternatingScaleCLM_unit : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      alternatingScaleCLM :=
  rfl

/-- `alternatingScaleCLM ^ 2` is a linear isometry on `EuclideanSpace ℂ (Fin 2)`. -/
theorem alternatingScaleCLM_sq_isometry (x : EuclideanSpace ℂ (Fin 2)) :
    ‖(alternatingScaleCLM ^ 2) x‖ = ‖x‖ := by
  rw [alternatingScaleCLM_sq, one_apply_eq_self]

/-- `alternatingScaleCLM ^ 2` is a `(1, p)`-isometry for every `p : ℝ`. -/
theorem alternatingScaleCLM_sq_isMPIsometry (p : ℝ) :
    IsMPIsometry 1 p (alternatingScaleCLM ^ 2) := by
  rw [alternatingScaleCLM_sq]
  exact isMPIsometry_one p

/-- Even powers of `alternatingScaleCLM` fix `(0, 1)`, while odd powers map `(0, 1)` to
`(2, 0)`. -/
theorem alternatingScaleCLM_pow_single_one (k : ℕ) :
    (alternatingScaleCLM ^ (2 * k)) (EuclideanSpace.single 1 (1 : ℂ)) =
        EuclideanSpace.single 1 (1 : ℂ) ∧
      (alternatingScaleCLM ^ (2 * k + 1)) (EuclideanSpace.single 1 (1 : ℂ)) =
        EuclideanSpace.single 0 (2 : ℂ) := by
  have heven : (alternatingScaleCLM ^ (2 * k)) (EuclideanSpace.single 1 (1 : ℂ)) =
      EuclideanSpace.single 1 (1 : ℂ) := by
    rw [pow_mul, alternatingScaleCLM_sq, one_pow, one_apply_eq_self]
  refine ⟨heven, ?_⟩
  rw [pow_succ', mul_apply_eq_comp, heven]
  ext i
  fin_cases i <;> simp

/-- At `e₁ = (0, 1)`, `‖(T ^ (2 * k)) e₁‖ = 1` for all `k : ℕ`. -/
theorem norm_alternatingScaleCLM_pow_single_one_even (k : ℕ) :
    ‖(alternatingScaleCLM ^ (2 * k)) (EuclideanSpace.single 1 (1 : ℂ))‖ = 1 := by
  rw [(alternatingScaleCLM_pow_single_one k).1]
  simp

/-- At `e₁ = (0, 1)`, `‖(T ^ (2 * k + 1)) e₁‖ = 2` for all `k : ℕ`. -/
theorem norm_alternatingScaleCLM_pow_single_one_odd (k : ℕ) :
    ‖(alternatingScaleCLM ^ (2 * k + 1)) (EuclideanSpace.single 1 (1 : ℂ))‖ = 2 := by
  rw [(alternatingScaleCLM_pow_single_one k).2]
  simp

/-- `alternatingScaleCLM` is not an isometry on `EuclideanSpace ℂ (Fin 2)`. -/
theorem alternatingScaleCLM_not_isometry :
    ∃ x : EuclideanSpace ℂ (Fin 2), ‖alternatingScaleCLM x‖ ≠ ‖x‖ := by
  refine ⟨EuclideanSpace.single 1 (1 : ℂ), ?_⟩
  have h1 := norm_alternatingScaleCLM_pow_single_one_odd 0
  simp only [mul_zero, zero_add, pow_one] at h1
  rw [h1]
  simp

/-- No alternating sequence taking value `1` on even indices and `c ≠ 1` on odd indices can be
an `$m$-sequence`. -/
theorem not_isMPSequence_of_alt_const {m : ℕ} {a : ℕ → ℝ} {c : ℝ} (hc : c ≠ 1)
    (heven : ∀ k : ℕ, a (2 * k) = 1) (hodd : ∀ k : ℕ, a (2 * k + 1) = c) :
    ¬ IsMPSequence m a := by
  intro ha
  obtain ⟨q, _, hq⟩ := (isMPSequence_iff_exists_polynomial ha.one_le).mp ha
  have hconst : q = Polynomial.C 1 := by
    refine poly_eq_of_inj_eval_eq (f := fun k : ℕ ↦ ((2 * k : ℕ) : ℝ))
      (Nat.cast_injective.comp (fun _ _ h ↦ by omega)) fun k ↦ ?_
    rw [hq (2 * k), heven k, Polynomial.eval_C]
  have hev1 := hq 1
  rw [hconst, Polynomial.eval_C, show (1 : ℕ) = 2 * 0 + 1 by rfl, hodd 0] at hev1
  exact hc hev1.symm

/-- For every `m : ℕ` and `p ≠ 0`, `alternatingScaleCLM` is not an `$(m, p)$-isometry`, even
though `alternatingScaleCLM ^ 2 = 1` is a `(1, p)`-isometry. -/
theorem alternatingScaleCLM_not_isMPIsometry (m : ℕ) {p : ℝ} (hp : p ≠ 0) :
    ¬ IsMPIsometry m p alternatingScaleCLM := by
  intro hT
  have hseq := (isMPIsometry_iff_isMPSequence.mp hT (EuclideanSpace.single 1 (1 : ℂ))).2
  have hc : (2 : ℝ) ^ p ≠ 1 := by
    intro h
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_eq_one_iff,
      mul_eq_zero] at h
    rcases h with hlog | hp0
    · exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' hlog
    · exact hp hp0
  refine not_isMPSequence_of_alt_const hc ?_ ?_ hseq
  · intro k
    rw [norm_alternatingScaleCLM_pow_single_one_even k, Real.one_rpow]
  · intro k
    rw [norm_alternatingScaleCLM_pow_single_one_odd k]

/-! ### GCD root extraction without invertibility -/

/-- Coprime sequence-level root extraction: if `j ↦ a (r * j)` is an `$m$-sequence` and every
shifted subsequence `j ↦ a (k + s * j)` is an `$m$-sequence` (`0 < r`, `0 < s`, `Nat.Coprime r s`),
then `a` itself is an `$m$-sequence`. -/
theorem IsMPSequence.of_coprime_shifted_subseq {m r s : ℕ} {a : ℕ → ℝ} (hr : 0 < r) (hs : 0 < s)
    (hc : Nat.Coprime r s) (har : IsMPSequence m (fun j ↦ a (r * j)))
    (has : ∀ k : ℕ, IsMPSequence m (fun j ↦ a (k + s * j))) :
    IsMPSequence m a := by
  have hm : 1 ≤ m := har.one_le
  obtain ⟨qr, hqr_deg, hqr⟩ := (isMPSequence_iff_exists_polynomial hm).mp har
  obtain ⟨u, v, _, _, huv⟩ := exists_bezout_pos_sub hr hs hc
  refine (isMPSequence_iff_exists_polynomial hm).mpr
    ⟨qr.comp (Polynomial.C (r : ℝ)⁻¹ * Polynomial.X), ?_, fun k ↦ ?_⟩
  · refine Polynomial.natDegree_comp_le.trans ?_
    have hlin : (Polynomial.C (r : ℝ)⁻¹ * Polynomial.X).natDegree ≤ 1 := by
      refine Polynomial.natDegree_mul_le.trans ?_
      simp
    exact (Nat.mul_le_mul_left qr.natDegree hlin).trans (by simpa using hqr_deg)
  · obtain ⟨qs, _, hqs⟩ := (isMPSequence_iff_exists_polynomial hm).mp (has k)
    let p₁ : ℝ[X] :=
      qr.comp (Polynomial.C (k : ℝ) * (Polynomial.C (u : ℝ) + Polynomial.C (s : ℝ) * Polynomial.X))
    let p₂ : ℝ[X] :=
      qs.comp (Polynomial.C (k : ℝ) * (Polynomial.C (r : ℝ) * Polynomial.X + Polynomial.C (v : ℝ)))
    have hp : p₁ = p₂ := by
      refine poly_eq_of_inj_eval_eq (f := fun n : ℕ ↦ (n : ℝ)) Nat.cast_injective fun n ↦ ?_
      have hidx : r * (k * (u + s * n)) = k + s * (k * (r * n + v)) := by
        calc r * (k * (u + s * n)) = k * (u * r) + k * s * n * r := by ring
          _ = k * (1 + v * s) + k * s * n * r := by rw [huv]
          _ = k + s * (k * (r * n + v)) := by ring
      have hlhs : p₁.eval (n : ℝ) = a (r * (k * (u + s * n))) := by
        dsimp only [p₁]
        simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X]
        rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul, hqr]
      have hrhs : p₂.eval (n : ℝ) = a (k + s * (k * (r * n + v))) := by
        dsimp only [p₂]
        simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X]
        rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul, hqs]
      rw [hlhs, hrhs, hidx]
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    have hev := congrArg (Polynomial.eval (-(v : ℝ) / (r : ℝ))) hp
    have huvR : (u : ℝ) * (r : ℝ) = 1 + (v : ℝ) * (s : ℝ) := by exact_mod_cast huv
    have harg1 :
        (k : ℝ) * ((u : ℝ) + (s : ℝ) * (-(v : ℝ) / (r : ℝ))) = (r : ℝ)⁻¹ * (k : ℝ) := by
      calc (k : ℝ) * ((u : ℝ) + (s : ℝ) * (-(v : ℝ) / (r : ℝ)))
          = (k : ℝ) * ((u : ℝ) * (r : ℝ) - (v : ℝ) * (s : ℝ)) / (r : ℝ) := by
            field_simp [hr0]; ring
        _ = (r : ℝ)⁻¹ * (k : ℝ) := by rw [huvR]; ring
    have harg2 : (k : ℝ) * ((r : ℝ) * (-(v : ℝ) / (r : ℝ)) + (v : ℝ)) = 0 := by
      field_simp [hr0]
      ring
    dsimp only [p₁, p₂] at hev
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X] at hev ⊢
    rw [harg1, harg2] at hev
    have h0 := hqs 0
    simp only [Nat.cast_zero, mul_zero, add_zero] at h0
    rw [hev, h0]

/-- General GCD closure for shifted regular subsequences: if every shifted `r`-subsequence and
every shifted `s`-subsequence of `a` is an `$m$-sequence`, then every shifted `gcd r s`-subsequence
is an `$m$-sequence`. -/
theorem IsMPSequence.gcd_of_shifted_subseq {m r s : ℕ} {a : ℕ → ℝ}
    (har : ∀ k : ℕ, IsMPSequence m (fun j ↦ a (k + r * j)))
    (has : ∀ k : ℕ, IsMPSequence m (fun j ↦ a (k + s * j))) :
    ∀ k : ℕ, IsMPSequence m (fun j ↦ a (k + Nat.gcd r s * j)) := by
  by_cases hr0 : r = 0
  · subst hr0
    simpa using has
  by_cases hs0 : s = 0
  · subst hs0
    simpa using har
  have hr : 0 < r := Nat.pos_of_ne_zero hr0
  have hs : 0 < s := Nat.pos_of_ne_zero hs0
  let d : ℕ := Nat.gcd r s
  have hd : 0 < d := Nat.gcd_pos_of_pos_left s hr
  let r' : ℕ := r / d
  let s' : ℕ := s / d
  have hdr : d * r' = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r s)
  have hds : d * s' = s := Nat.mul_div_cancel' (Nat.gcd_dvd_right r s)
  have hr' : 0 < r' := Nat.div_pos (Nat.gcd_le_left s hr) hd
  have hs' : 0 < s' := Nat.div_pos (Nat.gcd_le_right r hs) hd
  have hcop : Nat.Coprime r' s' := Nat.coprime_div_gcd_div_gcd hd
  intro k
  refine IsMPSequence.of_coprime_shifted_subseq hr' hs' hcop ?_ ?_
  · have hfun : (fun j : ℕ ↦ a (k + d * (r' * j))) = fun j ↦ a (k + r * j) := by
      ext j
      rw [← mul_assoc, hdr]
    rw [hfun]
    exact har k
  · intro t
    have hfun : (fun j : ℕ ↦ a (k + d * (t + s' * j))) = fun j ↦ a ((k + d * t) + s * j) := by
      ext j
      rw [mul_add, ← mul_assoc, hds, add_assoc]
    rw [hfun]
    exact has (k + d * t)

/-- Unshifted specialization of `IsMPSequence.gcd_of_shifted_subseq` at `k = 0`. -/
theorem IsMPSequence.gcd_of_subseq {m r s : ℕ} {a : ℕ → ℝ}
    (har : ∀ k : ℕ, IsMPSequence m (fun j ↦ a (k + r * j)))
    (has : ∀ k : ℕ, IsMPSequence m (fun j ↦ a (k + s * j))) :
    IsMPSequence m (fun j ↦ a (Nat.gcd r s * j)) := by
  simpa using IsMPSequence.gcd_of_shifted_subseq har has 0

/-- Sequence-level GCD extraction with combined order `min m n` (`0 < r`, `0 < s`). -/
theorem IsMPSequence.gcd_of_shifted_subseq_min {m n r s : ℕ} {a : ℕ → ℝ} (hr : 0 < r)
    (hs : 0 < s) (har : ∀ k : ℕ, IsMPSequence m (fun j ↦ a (k + r * j)))
    (has : ∀ k : ℕ, IsMPSequence n (fun j ↦ a (k + s * j))) :
    ∀ k : ℕ, IsMPSequence (min m n) (fun j ↦ a (k + Nat.gcd r s * j)) := by
  have hmin_r : ∀ k : ℕ, IsMPSequence (min m n) (fun j ↦ a (k + r * j)) := fun k ↦
    (IsMPSequence.min_of_subseq (a := fun t ↦ a (k + t)) hr hs (har k) (has k)).1
  have hmin_s : ∀ k : ℕ, IsMPSequence (min m n) (fun j ↦ a (k + s * j)) := fun k ↦
    (IsMPSequence.min_of_subseq (a := fun t ↦ a (k + t)) hr hs (har k) (has k)).2
  exact IsMPSequence.gcd_of_shifted_subseq hmin_r hmin_s

/-- GCD root extraction for `$(m, p)$-isometries` without invertibility: if both `T ^ r` and
`T ^ s` are `$(m, p)$-isometries, then `T ^ Nat.gcd r s` is also an `$(m, p)$-isometry`. -/
theorem IsMPIsometry.gcd_of_pow {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m r s : ℕ} {p : ℝ} {T : X →L[𝕜] X}
    (hTr : IsMPIsometry m p (T ^ r)) (hTs : IsMPIsometry m p (T ^ s)) :
    IsMPIsometry m p (T ^ Nat.gcd r s) := by
  have hm : 1 ≤ m := hTr.one_le
  rw [isMPIsometry_iff_isMPSequence] at hTr hTs ⊢
  intro x
  refine ⟨hm, ?_⟩
  let a : ℕ → ℝ := fun n ↦ ‖(T ^ n) x‖ ^ p
  have hpow : ∀ (t k : ℕ),
      (fun j : ℕ ↦ a (k + t * j)) = fun j ↦ ‖((T ^ t) ^ j) ((T ^ k) x)‖ ^ p := by
    intro t k
    ext j
    dsimp only [a]
    rw [← pow_mul, ← mul_apply_eq_comp, ← pow_add, Nat.add_comm (t * j) k]
  have har : ∀ k : ℕ, IsMPSequence m (fun j ↦ a (k + r * j)) := fun k ↦ by
    rw [hpow r k]
    exact (hTr ((T ^ k) x)).2
  have has : ∀ k : ℕ, IsMPSequence m (fun j ↦ a (k + s * j)) := fun k ↦ by
    rw [hpow s k]
    exact (hTs ((T ^ k) x)).2
  have hgcd : (fun j : ℕ ↦ ‖((T ^ Nat.gcd r s) ^ j) x‖ ^ p) =
      fun j ↦ a (Nat.gcd r s * j) := by
    ext j
    dsimp only [a]
    rw [← pow_mul]
  rw [hgcd]
  exact IsMPSequence.gcd_of_subseq har has

/-- Combined GCD root extraction with order minimization (`0 < r`, `0 < s`): if `T ^ r` is an
`$(m, p)$-isometry` and `T ^ s` is an `$(n, p)$-isometry`, then `T ^ Nat.gcd r s` is a
`(min m n, p)`-isometry. -/
theorem IsMPIsometry.gcd_of_pow_min {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m n r s : ℕ} {p : ℝ} {T : X →L[𝕜] X} (hr : 0 < r) (hs : 0 < s)
    (hTr : IsMPIsometry m p (T ^ r)) (hTs : IsMPIsometry n p (T ^ s)) :
    IsMPIsometry (min m n) p (T ^ Nat.gcd r s) := by
  obtain ⟨hTr', hTs'⟩ := IsMPIsometry.min_of_pow hr hs hTr hTs
  exact hTr'.gcd_of_pow hTs'

end PowersAndSequences

end Papers.arxiv_2503_09654
