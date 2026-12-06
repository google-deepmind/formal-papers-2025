module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazim I. Mahmudov, "Explicit solution of
   second-order delayed discrete equations", arXiv:2502.19814, https://arxiv.org/abs/2502.19814.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2502_19814.ExplicitSolution

/-!
# Direct Verification & Theorem 2 for Second-Order Delayed Discrete Equations (`arXiv:2502.19814v1`)

This module formalizes the direct solution verification, Theorem 2 (Eq. (3.6), lines
1126–1140), and the initial-history sign counterexample from Section 3 of Nazim I. Mahmudov,
*Explicit solution of second-order delayed discrete equations* (`arXiv:2502.19814v1`,
`main.tex`):

1. **Direct IVP verification (`isDelayedDiscreteSol_explicitDelayedSol`)**: proves directly from
   Lemma 8 (`fwdDiffSq_delayedCos`, `fwdDiffSq_delayedSin`) that `explicitDelayedSol A B m φ f`
   solves the second-order delayed discrete initial-value problem for **arbitrary** forcing
   `f : ℕ → EuclideanSpace ℝ (Fin d)` without assuming exponential boundedness.
2. **Theorem 2 (Eq. (3.6), lines 1126–1140)**: `explicitDelayedSol_eq` (and
   `explicitDelayedSol_eq_of_two_le` on `t ≥ 2`) proves that any solution `y` of the IVP coincides
   with `explicitDelayedSol A B m φ f` on `ℤ_{-m}^∞` for arbitrary `f`.
3. **Source sign counterexample (`not_explicitDelayedSol_plus_paper`)**: exhibits an explicit
   instance (`d = 1, m = 1, A = 0, B = 1, φ(-1) = 1, φ(0) = φ(1) = 0, f = 0, t = 2`) showing why
   the initial-history sum `\sum_{i=-m}^{-1} \mathrm{Sin}^{A,B}(t - i - m - 1) B \varphi(i)` carries
   a minus sign (as derived on line 950 of the proof) rather than the plus sign printed in
   Eq. (3.1) and Eq. (3.6).

## Main declarations

- `Papers.arxiv_2502_19814.isDelayedDiscreteSol_explicitDelayedSol`.
- `Papers.arxiv_2502_19814.explicitDelayedSol_eq`,
  `Papers.arxiv_2502_19814.explicitDelayedSol_eq_of_two_le`.
- `Papers.arxiv_2502_19814.not_explicitDelayedSol_plus_paper`.

## Source correspondence

Anchored to compiled `main.tex`:
- Section 3 Theorem 2 (Eq. (3.6), lines 1126–1140): `isDelayedDiscreteSol_explicitDelayedSol`,
  `explicitDelayedSol_eq`, `explicitDelayedSol_eq_of_two_le`.

## Formalization Notes

- Section 3, Theorem 1 (Eq. (3.1), line 849) & Theorem 2 (Eq. (3.6), line 1131): the
  initial-history sum `\sum_{i=-m}^{-1} \mathrm{Sin}^{A,B}(t - i - m - 1) B \varphi(i)` is
  printed with a leading `+` sign instead of the `-` sign derived on line 950 of the proof (see
  `not_explicitDelayedSol_plus_paper`).
-/

public section

namespace Papers.arxiv_2502_19814

open scoped BigOperators Matrix.Norms.L2Operator

open Finset

section DirectVerification

variable {d : ℕ}

private lemma toEuclideanCLM_mul_apply (M N : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (M * N)) v =
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M)
        ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) N) v) := by
  rw [map_mul, mul_apply_eq_comp]

private lemma toEuclideanCLM_one_apply (v : EuclideanSpace ℝ (Fin d)) :
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 : Matrix (Fin d) (Fin d) ℝ)) v = v := by
  rw [map_one, one_apply_eq_self]

private lemma cos_term_rec (A B : Matrix (Fin d) (Fin d) ℝ) (m : ℕ)
    (v : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedCos A B m ((t + 2 : ℕ) : ℤ))) v -
      (2 : ℕ) •
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedCos A B m ((t + 1 : ℕ) : ℤ))) v +
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedCos A B m (t : ℤ))) v +
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A)
        ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedCos A B m (t : ℤ))) v) +
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
        ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedCos A B m ((t : ℤ) - m))) v) = 0 := by
  have hdiff := fwdDiffSq_delayedCos A B m (t := (t : ℤ)) (Nat.cast_nonneg t)
  rw [fwdDiffSq_eq_sub_two_smul_add,
    show (t : ℤ) + 2 = ((t + 2 : ℕ) : ℤ) by omega,
    show (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) by omega] at hdiff
  have hact := congrArg (fun M ↦
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M) v) hdiff
  simp only [map_add, map_sub, map_nsmul, map_neg, add_apply,
    sub_apply, smul_apply,
    neg_apply, ← toEuclideanCLM_mul_apply] at hact ⊢
  rw [hact]
  abel

private lemma sin_term_rec (A B : Matrix (Fin d) (Fin d) ℝ) (m : ℕ)
    (v : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedSin A B m ((t + 2 : ℕ) : ℤ))) v -
      (2 : ℕ) •
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedSin A B m ((t + 1 : ℕ) : ℤ))) v +
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedSin A B m (t : ℤ))) v +
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A)
        ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedSin A B m (t : ℤ))) v) +
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
        ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m ((t : ℤ) - m))) v) = 0 := by
  have hdiff := fwdDiffSq_delayedSin A B m (t := (t : ℤ)) (Nat.cast_nonneg t)
  rw [fwdDiffSq_eq_sub_two_smul_add,
    show (t : ℤ) + 2 = ((t + 2 : ℕ) : ℤ) by omega,
    show (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) by omega] at hdiff
  have hact := congrArg (fun M ↦
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M) v) hdiff
  simp only [map_add, map_sub, map_nsmul, map_neg, add_apply,
    sub_apply, smul_apply,
    neg_apply, ← toEuclideanCLM_mul_apply] at hact ⊢
  rw [hact]
  abel

private lemma history_sum_rec (A B : Matrix (Fin d) (Fin d) ℝ) {m : ℕ} (hm : 1 ≤ m)
    (φ : ℤ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let H : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦
      ∑ k ∈ Finset.range m,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))
    H (t + 2) - (2 : ℕ) • H (t + 1) + H t +
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (H t) +
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
        (if m ≤ t then H (t - m) else 0) =
      if t < m then
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (φ ((t : ℤ) - m))
      else 0 := by
  intro H
  have hdel : (if m ≤ t then H (t - m) else 0) =
      ∑ k ∈ Finset.range m,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m ((t : ℤ) - (k : ℤ) - 1 - m) * B)) (φ ((k : ℤ) - m)) := by
    by_cases hmt : m ≤ t
    · simp only [hmt, ↓reduceIte]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have harg : ((t - m : ℕ) : ℤ) - (k : ℤ) - 1 = (t : ℤ) - (k : ℤ) - 1 - (m : ℤ) := by omega
      rw [harg]
    · simp only [hmt, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.mp hk
      rw [delayedSin_of_nonpos A B m (by omega), zero_mul, map_zero, zero_apply]
  rw [hdel]
  have hA : (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (H t) =
      ∑ k ∈ Finset.range m,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          ((A * delayedSin A B m ((t : ℤ) - (k : ℤ) - 1)) * B)) (φ ((k : ℤ) - m)) := by
    simp only [H, map_sum, ← toEuclideanCLM_mul_apply, mul_assoc]
  have hB : (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
      (∑ k ∈ Finset.range m,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m ((t : ℤ) - (k : ℤ) - 1 - m) * B)) (φ ((k : ℤ) - m))) =
      ∑ k ∈ Finset.range m,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          ((B * delayedSin A B m ((t : ℤ) - (k : ℤ) - 1 - m)) * B)) (φ ((k : ℤ) - m)) := by
    simp only [map_sum, ← toEuclideanCLM_mul_apply, mul_assoc]
  rw [hA, hB]
  have hcomb : H (t + 2) - (2 : ℕ) • H (t + 1) + H t +
      (∑ k ∈ Finset.range m,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          ((A * delayedSin A B m ((t : ℤ) - (k : ℤ) - 1)) * B)) (φ ((k : ℤ) - m))) +
      (∑ k ∈ Finset.range m,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          ((B * delayedSin A B m ((t : ℤ) - (k : ℤ) - 1 - m)) * B)) (φ ((k : ℤ) - m))) =
      ∑ k ∈ Finset.range m,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          ((delayedSin A B m (((t + 2 : ℕ) : ℤ) - (k : ℤ) - 1) -
              (2 : ℕ) • delayedSin A B m (((t + 1 : ℕ) : ℤ) - (k : ℤ) - 1) +
              delayedSin A B m ((t : ℤ) - (k : ℤ) - 1) +
              A * delayedSin A B m ((t : ℤ) - (k : ℤ) - 1) +
              B * delayedSin A B m ((t : ℤ) - (k : ℤ) - 1 - m)) * B))
          (φ ((k : ℤ) - m)) := by
    simp only [H, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [add_mul, sub_mul, ← Nat.cast_smul_eq_nsmul ℝ 2, smul_mul_assoc,
      map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply]
  rw [hcomb]
  have hterm : ∀ k ∈ Finset.range m,
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        ((delayedSin A B m (((t + 2 : ℕ) : ℤ) - (k : ℤ) - 1) -
            (2 : ℕ) • delayedSin A B m (((t + 1 : ℕ) : ℤ) - (k : ℤ) - 1) +
            delayedSin A B m ((t : ℤ) - (k : ℤ) - 1) +
            A * delayedSin A B m ((t : ℤ) - (k : ℤ) - 1) +
            B * delayedSin A B m ((t : ℤ) - (k : ℤ) - 1 - m)) * B))
        (φ ((k : ℤ) - m)) =
      if k = t then
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (φ ((t : ℤ) - m))
      else 0 := by
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    by_cases hkt : k = t
    · subst hkt
      simp only [↓reduceIte]
      have ha2 : (((k + 2 : ℕ) : ℤ) - (k : ℤ) - 1) = 1 := by omega
      have ha1 : (((k + 1 : ℕ) : ℤ) - (k : ℤ) - 1) = 0 := by omega
      have ha0 : ((k : ℤ) - (k : ℤ) - 1) ≤ 0 := by omega
      have ham : ((k : ℤ) - (k : ℤ) - 1 - (m : ℤ)) ≤ 0 := by omega
      rw [ha2, ha1, delayedSin_one, delayedSin_of_nonpos A B m le_rfl,
        delayedSin_of_nonpos A B m ha0, delayedSin_of_nonpos A B m ham]
      simp
    · simp only [hkt, ↓reduceIte]
      by_cases hlt : t < k
      · have ha2 : (((t + 2 : ℕ) : ℤ) - (k : ℤ) - 1) ≤ 0 := by omega
        have ha1 : (((t + 1 : ℕ) : ℤ) - (k : ℤ) - 1) ≤ 0 := by omega
        have ha0 : ((t : ℤ) - (k : ℤ) - 1) ≤ 0 := by omega
        have ham : ((t : ℤ) - (k : ℤ) - 1 - (m : ℤ)) ≤ 0 := by omega
        rw [delayedSin_of_nonpos A B m ha2, delayedSin_of_nonpos A B m ha1,
          delayedSin_of_nonpos A B m ha0, delayedSin_of_nonpos A B m ham]
        simp
      · have hgt : k + 1 ≤ t := by omega
        let s : ℤ := (t : ℤ) - (k : ℤ) - 1
        have hs_nn : 0 ≤ s := by omega
        have hs2 : (((t + 2 : ℕ) : ℤ) - (k : ℤ) - 1) = s + 2 := by omega
        have hs1 : (((t + 1 : ℕ) : ℤ) - (k : ℤ) - 1) = s + 1 := by omega
        have hs0 : ((t : ℤ) - (k : ℤ) - 1) = s := rfl
        have hsm : ((t : ℤ) - (k : ℤ) - 1 - (m : ℤ)) = s - (m : ℤ) := rfl
        rw [hs2, hs1, hs0, hsm]
        have hdiff := fwdDiffSq_delayedSin A B m hs_nn
        rw [fwdDiffSq_eq_sub_two_smul_add] at hdiff
        have hzero : delayedSin A B m (s + 2) - (2 : ℕ) • delayedSin A B m (s + 1) +
            delayedSin A B m s + A * delayedSin A B m s + B * delayedSin A B m (s - m) = 0 := by
          rw [hdiff]; abel
        rw [hzero, zero_mul, map_zero, zero_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases htm : t < m <;> simp [htm]

private lemma forcing_sum_rec (A B : Matrix (Fin d) (Fin d) ℝ) (m : ℕ)
    (f : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let F : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦
      ∑ j ∈ Finset.range (n - 1),
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m ((n : ℤ) - (j : ℤ) - 1))) (f j)
    F (t + 2) - (2 : ℕ) • F (t + 1) + F t +
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (F t) +
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
        (if m ≤ t then F (t - m) else 0) = f t := by
  intro F
  have hFt2 : F (t + 2) =
      (∑ j ∈ Finset.range t,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m (((t + 2 : ℕ) : ℤ) - (j : ℤ) - 1))) (f j)) + f t := by
    simp only [F]
    have hsub2 : t + 2 - 1 = t + 1 := by omega
    rw [hsub2, Finset.sum_range_succ]
    have hlast : (((t + 2 : ℕ) : ℤ) - (t : ℤ) - 1) = 1 := by omega
    rw [hlast, delayedSin_one, toEuclideanCLM_one_apply]
  have hFt1 : F (t + 1) =
      ∑ j ∈ Finset.range t,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m (((t + 1 : ℕ) : ℤ) - (j : ℤ) - 1))) (f j) := by
    simp [F]
  have hFt0 : F t =
      ∑ j ∈ Finset.range t,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m ((t : ℤ) - (j : ℤ) - 1))) (f j) := by
    simp only [F]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hknot ↦ ?_
    have hjt : j < t := Finset.mem_range.mp hj
    have hj_ge : t - 1 ≤ j := Nat.not_lt.mp (by simpa [Finset.mem_range] using hknot)
    rw [delayedSin_of_nonpos A B m (by omega), map_zero, zero_apply]
  have hFtm : (if m ≤ t then F (t - m) else 0) =
      ∑ j ∈ Finset.range t,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m ((t : ℤ) - (j : ℤ) - 1 - m))) (f j) := by
    by_cases hmt : m ≤ t
    · simp only [hmt, ↓reduceIte, F]
      have hsub_le : t - m - 1 ≤ t := by omega
      have hcongr : (∑ j ∈ Finset.range (t - m - 1),
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
            (delayedSin A B m (((t - m : ℕ) : ℤ) - (j : ℤ) - 1))) (f j)) =
          ∑ j ∈ Finset.range (t - m - 1),
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              (delayedSin A B m ((t : ℤ) - (j : ℤ) - 1 - m))) (f j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have harg : ((t - m : ℕ) : ℤ) - (j : ℤ) - 1 = (t : ℤ) - (j : ℤ) - 1 - (m : ℤ) := by omega
        rw [harg]
      rw [hcongr]
      refine Finset.sum_subset (Finset.range_mono hsub_le) fun j _ hknot ↦ ?_
      have hj_ge : t - m - 1 ≤ j := Nat.not_lt.mp (by simpa [Finset.mem_range] using hknot)
      rw [delayedSin_of_nonpos A B m (by omega), map_zero, zero_apply]
    · simp only [hmt, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [delayedSin_of_nonpos A B m (by omega), map_zero, zero_apply]
  rw [hFt2, hFt1, hFt0, hFtm]
  have hA : (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A)
      (∑ j ∈ Finset.range t,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m ((t : ℤ) - (j : ℤ) - 1))) (f j)) =
      ∑ j ∈ Finset.range t,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (A * delayedSin A B m ((t : ℤ) - (j : ℤ) - 1))) (f j) := by
    simp only [map_sum, ← toEuclideanCLM_mul_apply]
  have hB : (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
      (∑ j ∈ Finset.range t,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m ((t : ℤ) - (j : ℤ) - 1 - m))) (f j)) =
      ∑ j ∈ Finset.range t,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (B * delayedSin A B m ((t : ℤ) - (j : ℤ) - 1 - m))) (f j) := by
    simp only [map_sum, ← toEuclideanCLM_mul_apply]
  rw [hA, hB]
  have hzero_sum : (∑ j ∈ Finset.range t,
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (delayedSin A B m (((t + 2 : ℕ) : ℤ) - (j : ℤ) - 1))) (f j)) + f t -
      (2 : ℕ) • ∑ j ∈ Finset.range t,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m (((t + 1 : ℕ) : ℤ) - (j : ℤ) - 1))) (f j) +
      (∑ j ∈ Finset.range t,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m ((t : ℤ) - (j : ℤ) - 1))) (f j)) +
      (∑ j ∈ Finset.range t,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (A * delayedSin A B m ((t : ℤ) - (j : ℤ) - 1))) (f j)) +
      (∑ j ∈ Finset.range t,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (B * delayedSin A B m ((t : ℤ) - (j : ℤ) - 1 - m))) (f j)) =
      (∑ j ∈ Finset.range t,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m (((t + 2 : ℕ) : ℤ) - (j : ℤ) - 1) -
            (2 : ℕ) • delayedSin A B m (((t + 1 : ℕ) : ℤ) - (j : ℤ) - 1) +
            delayedSin A B m ((t : ℤ) - (j : ℤ) - 1) +
            A * delayedSin A B m ((t : ℤ) - (j : ℤ) - 1) +
            B * delayedSin A B m ((t : ℤ) - (j : ℤ) - 1 - m))) (f j)) + f t := by
    simp only [Finset.smul_sum]
    have hterms : ∀ j ∈ Finset.range t,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m (((t + 2 : ℕ) : ℤ) - (j : ℤ) - 1))) (f j) -
        (2 : ℕ) • (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m (((t + 1 : ℕ) : ℤ) - (j : ℤ) - 1))) (f j) +
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m ((t : ℤ) - (j : ℤ) - 1))) (f j) +
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (A * delayedSin A B m ((t : ℤ) - (j : ℤ) - 1))) (f j) +
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (B * delayedSin A B m ((t : ℤ) - (j : ℤ) - 1 - m))) (f j) =
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m (((t + 2 : ℕ) : ℤ) - (j : ℤ) - 1) -
            (2 : ℕ) • delayedSin A B m (((t + 1 : ℕ) : ℤ) - (j : ℤ) - 1) +
            delayedSin A B m ((t : ℤ) - (j : ℤ) - 1) +
            A * delayedSin A B m ((t : ℤ) - (j : ℤ) - 1) +
            B * delayedSin A B m ((t : ℤ) - (j : ℤ) - 1 - m))) (f j) := by
      intro j _
      simp only [map_add, map_sub, map_nsmul, add_apply,
        sub_apply, smul_apply]
    have hsum_eq := Finset.sum_congr rfl hterms
    calc
      (∑ j ∈ Finset.range t,
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
            (delayedSin A B m (((t + 2 : ℕ) : ℤ) - (j : ℤ) - 1))) (f j)) + f t -
        (∑ j ∈ Finset.range t, (2 : ℕ) •
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
            (delayedSin A B m (((t + 1 : ℕ) : ℤ) - (j : ℤ) - 1))) (f j)) +
        (∑ j ∈ Finset.range t,
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
            (delayedSin A B m ((t : ℤ) - (j : ℤ) - 1))) (f j)) +
        (∑ j ∈ Finset.range t,
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
            (A * delayedSin A B m ((t : ℤ) - (j : ℤ) - 1))) (f j)) +
        (∑ j ∈ Finset.range t,
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
            (B * delayedSin A B m ((t : ℤ) - (j : ℤ) - 1 - m))) (f j))
          = (∑ j ∈ Finset.range t,
              ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                (delayedSin A B m (((t + 2 : ℕ) : ℤ) - (j : ℤ) - 1))) (f j) -
              (2 : ℕ) • (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                (delayedSin A B m (((t + 1 : ℕ) : ℤ) - (j : ℤ) - 1))) (f j) +
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                (delayedSin A B m ((t : ℤ) - (j : ℤ) - 1))) (f j) +
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                (A * delayedSin A B m ((t : ℤ) - (j : ℤ) - 1))) (f j) +
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                (B * delayedSin A B m ((t : ℤ) - (j : ℤ) - 1 - m))) (f j))) + f t := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            abel
      _ = (∑ j ∈ Finset.range t,
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              (delayedSin A B m (((t + 2 : ℕ) : ℤ) - (j : ℤ) - 1) -
                (2 : ℕ) • delayedSin A B m (((t + 1 : ℕ) : ℤ) - (j : ℤ) - 1) +
                delayedSin A B m ((t : ℤ) - (j : ℤ) - 1) +
                A * delayedSin A B m ((t : ℤ) - (j : ℤ) - 1) +
                B * delayedSin A B m ((t : ℤ) - (j : ℤ) - 1 - m))) (f j)) + f t := by
            rw [hsum_eq]
  rw [hzero_sum]
  have hvanish : (∑ j ∈ Finset.range t,
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (delayedSin A B m (((t + 2 : ℕ) : ℤ) - (j : ℤ) - 1) -
          (2 : ℕ) • delayedSin A B m (((t + 1 : ℕ) : ℤ) - (j : ℤ) - 1) +
          delayedSin A B m ((t : ℤ) - (j : ℤ) - 1) +
          A * delayedSin A B m ((t : ℤ) - (j : ℤ) - 1) +
          B * delayedSin A B m ((t : ℤ) - (j : ℤ) - 1 - m))) (f j)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjt : j < t := Finset.mem_range.mp hj
    let s : ℤ := (t : ℤ) - (j : ℤ) - 1
    have hs_nn : 0 ≤ s := by omega
    have hs2 : (((t + 2 : ℕ) : ℤ) - (j : ℤ) - 1) = s + 2 := by omega
    have hs1 : (((t + 1 : ℕ) : ℤ) - (j : ℤ) - 1) = s + 1 := by omega
    have hs0 : ((t : ℤ) - (j : ℤ) - 1) = s := rfl
    have hsm : ((t : ℤ) - (j : ℤ) - 1 - (m : ℤ)) = s - (m : ℤ) := rfl
    rw [hs2, hs1, hs0, hsm]
    have hdiff := fwdDiffSq_delayedSin A B m hs_nn
    rw [fwdDiffSq_eq_sub_two_smul_add] at hdiff
    have hzero : delayedSin A B m (s + 2) - (2 : ℕ) • delayedSin A B m (s + 1) +
        delayedSin A B m s + A * delayedSin A B m s + B * delayedSin A B m (s - m) = 0 := by
      rw [hdiff]; abel
    rw [hzero, map_zero, zero_apply]
  rw [hvanish, zero_add]

/-- Direct verification that `explicitDelayedSol A B m φ f` solves the second-order delayed
discrete IVP for arbitrary forcing `f : ℕ → EuclideanSpace ℝ (Fin d)` (Section 3, line 1123). -/
theorem isDelayedDiscreteSol_explicitDelayedSol (A B : Matrix (Fin d) (Fin d) ℝ) {m : ℕ}
    (hm : 1 ≤ m) (φ : ℤ → EuclideanSpace ℝ (Fin d)) (f : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsDelayedDiscreteSol A B m φ f (explicitDelayedSol A B m φ f) := by
  refine ⟨fun t ↦ ?_, fun t htm ht1 ↦ ?_⟩
  · let C : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedCos A B m (n : ℤ))) (φ 0)
    let S : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedSin A B m (n : ℤ))) (fwdDiff φ 0)
    let H : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦
      ∑ k ∈ Finset.range m,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))
    let F : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦
      ∑ j ∈ Finset.range (n - 1),
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m ((n : ℤ) - (j : ℤ) - 1))) (f j)
    have hnat : ∀ n : ℕ, explicitDelayedSol A B m φ f (n : ℤ) = C n + S n - H n + F n := by
      intro n
      have hnn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
      simp only [explicitDelayedSol_def, hnn, ↓reduceIte, Int.toNat_natCast, C, S, H, F]
    have hdel : explicitDelayedSol A B m φ f ((t : ℤ) - m) =
        (if m ≤ t then C (t - m) else
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
            (delayedCos A B m ((t : ℤ) - m))) (φ 0)) +
        (if m ≤ t then S (t - m) else
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
            (delayedSin A B m ((t : ℤ) - m))) (fwdDiff φ 0)) -
        (if m ≤ t then H (t - m) else 0) +
        (if m ≤ t then F (t - m) else 0) +
        (if t < m then φ ((t : ℤ) - m) else 0) := by
      by_cases hmt : m ≤ t
      · have htm : ¬ t < m := not_lt.mpr hmt
        have heq : (t : ℤ) - (m : ℤ) = ((t - m : ℕ) : ℤ) := by omega
        simp only [hmt, htm, ↓reduceIte, heq, hnat (t - m), add_zero]
      · have htm : t < m := not_le.mp hmt
        simp only [hmt, htm, ↓reduceIte]
        have hlt0 : ¬ 0 ≤ (t : ℤ) - (m : ℤ) := by omega
        have hge_m : -(m : ℤ) ≤ (t : ℤ) - (m : ℤ) := by omega
        have hcos0 : delayedCos A B m ((t : ℤ) - m) = 0 :=
          delayedCos_of_neg A B m (by omega)
        have hsin0 : delayedSin A B m ((t : ℤ) - m) = 0 :=
          delayedSin_of_nonpos A B m (by omega)
        simp only [explicitDelayedSol_def, hlt0, hge_m, ↓reduceIte, hcos0, hsin0, map_zero,
          zero_apply]
        abel
    rw [fwdDiffSq_eq_sub_two_smul_add,
      show (t : ℤ) + 2 = ((t + 2 : ℕ) : ℤ) by omega,
      show (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) by omega,
      hnat (t + 2), hnat (t + 1), hnat t, hdel]
    have hC := cos_term_rec A B m (φ 0) t
    have hS := sin_term_rec A B m (fwdDiff φ 0) t
    have hH := history_sum_rec A B hm φ t
    have hF := forcing_sum_rec A B m f t
    have hB_split : (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
        ((if m ≤ t then C (t - m) else
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              (delayedCos A B m ((t : ℤ) - m))) (φ 0)) +
          (if m ≤ t then S (t - m) else
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              (delayedSin A B m ((t : ℤ) - m))) (fwdDiff φ 0)) -
          (if m ≤ t then H (t - m) else 0) +
          (if m ≤ t then F (t - m) else 0) +
          (if t < m then φ ((t : ℤ) - m) else 0)) =
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
          (if m ≤ t then C (t - m) else
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              (delayedCos A B m ((t : ℤ) - m))) (φ 0)) +
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
          (if m ≤ t then S (t - m) else
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              (delayedSin A B m ((t : ℤ) - m))) (fwdDiff φ 0)) -
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
          (if m ≤ t then H (t - m) else 0) +
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
          (if m ≤ t then F (t - m) else 0) +
        (if t < m then
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (φ ((t : ℤ) - m))
        else 0) := by
      simp only [map_add, map_sub]
      congr 1
      by_cases htm : t < m <;> simp [htm]
    have hB_C : (if m ≤ t then C (t - m) else
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedCos A B m ((t : ℤ) - m))) (φ 0)) =
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedCos A B m ((t : ℤ) - m))) (φ 0) := by
      by_cases hmt : m ≤ t
      · have harg : ((t - m : ℕ) : ℤ) = (t : ℤ) - (m : ℤ) := by omega
        simp only [hmt, ↓reduceIte, C, harg]
      · simp only [hmt, ↓reduceIte]
    have hB_S : (if m ≤ t then S (t - m) else
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m ((t : ℤ) - m))) (fwdDiff φ 0)) =
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m ((t : ℤ) - m))) (fwdDiff φ 0) := by
      by_cases hmt : m ≤ t
      · have harg : ((t - m : ℕ) : ℤ) = (t : ℤ) - (m : ℤ) := by omega
        simp only [hmt, ↓reduceIte, S, harg]
      · simp only [hmt, ↓reduceIte]
    rw [hB_split, hB_C, hB_S]
    simp only [map_add, map_sub]
    calc
      (C (t + 2) + S (t + 2) - H (t + 2) + F (t + 2)) -
          (2 : ℕ) • (C (t + 1) + S (t + 1) - H (t + 1) + F (t + 1)) +
          (C t + S t - H t + F t) +
          ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (C t) +
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (S t) -
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (H t) +
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (F t)) +
          ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
              ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                (delayedCos A B m ((t : ℤ) - m))) (φ 0)) +
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
              ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                (delayedSin A B m ((t : ℤ) - m))) (fwdDiff φ 0)) -
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
              (if m ≤ t then H (t - m) else 0) +
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
              (if m ≤ t then F (t - m) else 0) +
            (if t < m then
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (φ ((t : ℤ) - m))
            else 0))
          = (C (t + 2) - (2 : ℕ) • C (t + 1) + C t +
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (C t) +
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
                ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                  (delayedCos A B m ((t : ℤ) - m))) (φ 0))) +
            (S (t + 2) - (2 : ℕ) • S (t + 1) + S t +
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (S t) +
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
                ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                  (delayedSin A B m ((t : ℤ) - m))) (fwdDiff φ 0))) -
            (H (t + 2) - (2 : ℕ) • H (t + 1) + H t +
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (H t) +
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
                (if m ≤ t then H (t - m) else 0)) +
            (F (t + 2) - (2 : ℕ) • F (t + 1) + F t +
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (F t) +
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
                (if m ≤ t then F (t - m) else 0)) +
            (if t < m then
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (φ ((t : ℤ) - m))
            else 0) := by
          simp only [nsmul_add, nsmul_sub]
          abel
      _ = 0 + 0 -
            (if t < m then
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (φ ((t : ℤ) - m))
            else 0) +
            f t +
            (if t < m then
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (φ ((t : ℤ) - m))
            else 0) := by
          rw [hC, hS, hH, hF]
      _ = f t := by abel
  · by_cases hneg : t < 0
    · simp [explicitDelayedSol_def, not_le.mpr hneg, htm]
    · have hnn : 0 ≤ t := not_lt.mp hneg
      have hle1 : t.toNat ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · have ht0 : t = 0 := by omega
        subst ht0
        simp [explicitDelayedSol_def, delayedCos_zero, delayedSin_of_nonpos]
      · have ht1' : t = 1 := by omega
        subst ht1'
        simp only [explicitDelayedSol_def, zero_le_one, ↓reduceIte, Int.toNat_one, Nat.cast_one,
          delayedCos_one, delayedSin_one, toEuclideanCLM_one_apply,
          tsub_self, Finset.sum_range_zero, add_zero]
        have hzero : (∑ k ∈ Finset.range m,
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              (delayedSin A B m (1 - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [delayedSin_of_nonpos A B m (by omega), zero_mul, map_zero,
            zero_apply]
        rw [hzero, sub_zero, fwdDiff_def, zero_add]
        abel

/-- **Theorem 2 (Eq. (3.6), lines 1126–1140)**: for `1 ≤ m` and **arbitrary** forcing
`f : ℕ → EuclideanSpace ℝ (Fin d)` (without exponential boundedness), any solution `y` of the
second-order delayed discrete IVP equals `explicitDelayedSol A B m φ f` on `ℤ_{-m}^∞`. -/
theorem explicitDelayedSol_eq {A B : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hm : 1 ≤ m) {φ : ℤ → EuclideanSpace ℝ (Fin d)} {f : ℕ → EuclideanSpace ℝ (Fin d)}
    {y : ℤ → EuclideanSpace ℝ (Fin d)} (hy : IsDelayedDiscreteSol A B m φ f y)
    {t : ℤ} (ht : -(m : ℤ) ≤ t) :
    y t = explicitDelayedSol A B m φ f t :=
  eq_of_isDelayedDiscreteSol hy (isDelayedDiscreteSol_explicitDelayedSol A B hm φ f) ht

/-- Specialization of Theorem 2 (Eq. (3.6), line 1131) to `t ≥ 2`. -/
theorem explicitDelayedSol_eq_of_two_le {A B : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hm : 1 ≤ m) {φ : ℤ → EuclideanSpace ℝ (Fin d)} {f : ℕ → EuclideanSpace ℝ (Fin d)}
    {y : ℤ → EuclideanSpace ℝ (Fin d)} (hy : IsDelayedDiscreteSol A B m φ f y)
    {t : ℤ} (ht : 2 ≤ t) :
    y t = explicitDelayedSol A B m φ f t :=
  explicitDelayedSol_eq hm hy (by omega)

/-- Counterexample to the `+` sign before `\sum_{i=-m}^{-1}` in Eq. (3.1) (line 849)
and Eq. (3.6) (line 1131): for `d = 1, m = 1, A = 0, B = 1, φ(-1) = 1, φ(0) = φ(1) = 0, f = 0`,
the IVP recurrence forces `y(2) = -1`, whereas the formula with `+` evaluates to `+1`. -/
theorem not_explicitDelayedSol_plus_paper :
    ∃ (A B : Matrix (Fin 1) (Fin 1) ℝ) (m : ℕ)
      (φ : ℤ → EuclideanSpace ℝ (Fin 1)) (f : ℕ → EuclideanSpace ℝ (Fin 1))
      (y : ℤ → EuclideanSpace ℝ (Fin 1)) (t : ℕ),
      1 ≤ m ∧ IsDelayedDiscreteSol A B m φ f y ∧
        y (t : ℤ) ≠
          (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) (delayedCos A B m (t : ℤ))) (φ 0) +
            (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)
              (delayedSin A B m (t : ℤ))) (fwdDiff φ 0) +
            ∑ i ∈ Finset.Ico (-(m : ℤ)) 0,
              (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)
                (delayedSin A B m ((t : ℤ) - i - m - 1) * B)) (φ i) +
            ∑ j ∈ Finset.range (t - 1),
              (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)
                (delayedSin A B m ((t : ℤ) - (j : ℤ) - 1))) (f j) := by
  let φ : ℤ → EuclideanSpace ℝ (Fin 1) := fun s ↦
    if s = -1 then EuclideanSpace.single 0 1 else 0
  let f : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let y := explicitDelayedSol (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 φ f
  refine ⟨0, 1, 1, φ, f, y, 2, le_rfl,
    isDelayedDiscreteSol_explicitDelayedSol (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 le_rfl φ f, ?_⟩
  have hcos2 : delayedCos (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 2 = 1 := by
    simp [delayedCos_def, Finset.sum_range_succ, determiningMatrix_zero_left, intChoose_def]
  have hsin2 : delayedSin (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 2 = 2 := by
    simp [delayedSin_def, Finset.sum_range_succ, determiningMatrix_zero_left, intChoose_def,
      Nat.choose_eq_zero_of_lt]
  have hy2 : y (2 : ℤ) = -EuclideanSpace.single 0 1 := by
    simp [y, explicitDelayedSol_def, hcos2, hsin2, delayedSin_one, fwdDiff_def, φ, f]
  have hrhs : (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)
      (delayedCos (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (2 : ℤ))) (φ 0) +
      (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)
        (delayedSin (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (2 : ℤ))) (fwdDiff φ 0) +
      ∑ i ∈ Finset.Ico (-(1 : ℤ)) 0,
        (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)
          (delayedSin (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 ((2 : ℤ) - i - 1 - 1) * 1)) (φ i) +
      ∑ j ∈ Finset.range (2 - 1),
        (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)
          (delayedSin (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 ((2 : ℤ) - (j : ℤ) - 1))) (f j) =
      EuclideanSpace.single 0 1 := by
    have hico : Finset.Ico (-(1 : ℤ)) 0 = {-1} := by decide
    rw [hico]
    simp [hcos2, hsin2, delayedSin_one, fwdDiff_def, φ, f]
  simp only [Nat.cast_ofNat, Nat.cast_one]
  rw [hy2, hrhs]
  intro h
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  simp at h0
  norm_num at h0

end DirectVerification

end Papers.arxiv_2502_19814
