module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nachiket Karve, Nathan Rose, David
   Campbell, "Diffusion as a Signature of Chaos", arXiv:2507.18617 (v2),
   https://arxiv.org/abs/2507.18617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18617.Defs

/-!
# Fluctuation-Dissipation Relation for Ergodic Systems

This module formalizes the discrete fluctuation-dissipation relation (Appendix C,
`\label{eq_flucDiss}` and Eq. `\label{eq_flucDissText}`) expressing the ensemble-averaged
observable drift variance $\langle \sigma_N^2 \rangle$ in terms of the autocorrelation function
$C_r(O, O)$ for an ergodic probability-preserving system.

## Main declarations

- `Papers.arxiv_2507_18617.fdrWeight`: lag weight $w_N(r)$ in the discrete
  fluctuation-dissipation relation.
- `Papers.arxiv_2507_18617.fdrWeight_def`, `Papers.arxiv_2507_18617.fdrWeight_neg`,
  `Papers.arxiv_2507_18617.fdrWeight_zero`, `Papers.arxiv_2507_18617.fdrWeight_self`:
  definitional unfolding and symmetry/boundary identities for `fdrWeight`.
- `Papers.arxiv_2507_18617.fluctuation_dissipation_relation`: exact identity expressing
  $\langle \sigma_N^2 \rangle$ as a weighted sum of autocorrelations $C_r(O, O)$.

## Source correspondence

- `main.tex`, Section 3 (`\label{eq_flucDissText}`, `main.tex:272`) and
  Appendix C (`\label{app_ergodic}`, `\label{eq_flucDiss}`, `main.tex:727`, proof
  `main.tex:732–758`).
-/

open Filter MeasureTheory

namespace Papers.arxiv_2507_18617

public section

/-- The discrete fluctuation-dissipation weight
$w_N(r) = \frac{(N - |r|)(N + 1 - |r|)(N + 2 - |r|)}{6(N + 1)^2}$ for integer lag $r$. -/
noncomputable def fdrWeight (N : ℕ) (r : ℤ) : ℝ :=
  (((N : ℝ) - |(r : ℝ)|) * ((N : ℝ) + 1 - |(r : ℝ)|) * ((N : ℝ) + 2 - |(r : ℝ)|)) /
    (6 * ((N : ℝ) + 1) ^ 2)

theorem fdrWeight_def (N : ℕ) (r : ℤ) :
    fdrWeight N r =
      (((N : ℝ) - |(r : ℝ)|) * ((N : ℝ) + 1 - |(r : ℝ)|) * ((N : ℝ) + 2 - |(r : ℝ)|)) /
        (6 * ((N : ℝ) + 1) ^ 2) := by
  rfl

@[simp]
theorem fdrWeight_neg (N : ℕ) (r : ℤ) : fdrWeight N (-r) = fdrWeight N r := by
  simp [fdrWeight]

@[simp]
theorem fdrWeight_zero (N : ℕ) :
    fdrWeight N 0 = ((N : ℝ) * ((N : ℝ) + 2)) / (6 * ((N : ℝ) + 1)) := by
  have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
  simp only [fdrWeight, Int.cast_zero, abs_zero, sub_zero]
  field_simp

/-- Boundary vanishing `fdrWeight N N = 0`. -/
@[simp]
theorem fdrWeight_self (N : ℕ) : fdrWeight N (N : ℤ) = 0 := by
  simp [fdrWeight, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]

private lemma abs_int_natCast (n : ℕ) : |((n : ℤ) : ℝ)| = (n : ℝ) := by
  simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

private lemma sum_Icc_int_split (g : ℤ → ℝ) (N : ℕ) :
    ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g r =
      g 0 + ∑ r ∈ Finset.Icc 1 N, (g (r : ℤ) + g (-(r : ℤ))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hset :
        Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert (-((N + 1 : ℕ) : ℤ))
            (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1 : (-((N + 1 : ℕ) : ℤ)) ∉
        insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have h2 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert h1, Finset.sum_insert h2, ih, Finset.sum_Icc_succ_top (by omega)]
    ring

private lemma sum_Icc_int_even (g : ℤ → ℝ) (hg : ∀ r : ℤ, g (-r) = g r) (N : ℕ) :
    ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g r =
      g 0 + 2 * ∑ r ∈ Finset.Icc 1 N, g (r : ℤ) := by
  rw [sum_Icc_int_split]
  simp only [hg, ← two_mul, Finset.mul_sum]

private lemma sum_Icc_neg_succ (g : ℤ → ℝ) (M : ℕ) :
    ∑ r ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ), g r =
      (∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g r) +
        g ((M + 1 : ℕ) : ℤ) + g (-((M + 1 : ℕ) : ℤ)) := by
  rw [sum_Icc_int_split g (M + 1), sum_Icc_int_split g M, Finset.sum_Icc_succ_top (by omega)]
  ring

private def lagDoubleSum (c : ℤ → ℝ) (n₁ n₂ : ℕ) : ℝ :=
  ∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1), c ((k₁ : ℤ) - (k₂ : ℤ))

private lemma lagDoubleSum_succ_right (c : ℤ → ℝ) (n₁ n₂ : ℕ) :
    lagDoubleSum c n₁ (n₂ + 1) =
      lagDoubleSum c n₁ n₂ + ∑ k₁ ∈ Finset.range (n₁ + 1), c ((k₁ : ℤ) - ((n₂ + 1 : ℕ) : ℤ)) := by
  simp only [lagDoubleSum, Finset.sum_range_succ, Finset.sum_add_distrib]

private lemma lagDoubleSum_succ_left (c : ℤ → ℝ) (hc : ∀ r, c (-r) = c r) (n₁ n₂ : ℕ) :
    lagDoubleSum c (n₁ + 1) n₂ =
      lagDoubleSum c n₁ n₂ + ∑ k₂ ∈ Finset.range (n₂ + 1), c ((k₂ : ℤ) - ((n₁ + 1 : ℕ) : ℤ)) := by
  unfold lagDoubleSum
  rw [Finset.sum_range_succ]
  congr 1
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  simpa [neg_sub] using (hc (((n₁ + 1 : ℕ) : ℤ) - (k₂ : ℤ))).symm

private lemma lagDoubleSum_diag_succ (c : ℤ → ℝ) (hc : ∀ r, c (-r) = c r) (M : ℕ) :
    lagDoubleSum c (M + 1) (M + 1) =
      lagDoubleSum c M M + c 0 +
        2 * ∑ k ∈ Finset.range (M + 1), c ((k : ℤ) - ((M + 1 : ℕ) : ℤ)) := by
  rw [lagDoubleSum_succ_left c hc, lagDoubleSum_succ_right, add_assoc]
  rw [Finset.sum_range_succ (fun k₂ ↦ c ((k₂ : ℤ) - ((M + 1 : ℕ) : ℤ))) (M + 1)]
  simp only [sub_self]
  ring

private lemma sum_range_sub_sum_range (c : ℤ → ℝ) (hc : ∀ r, c (-r) = c r) (M : ℕ) :
    ∑ n ∈ Finset.range M,
        ((∑ k ∈ Finset.range (M + 1), c ((k : ℤ) - ((M + 1 : ℕ) : ℤ))) -
          (∑ k ∈ Finset.range (n + 1), c ((k : ℤ) - ((M + 1 : ℕ) : ℤ)))) =
      ∑ r ∈ Finset.Icc 1 M, ((M + 1 - r : ℕ) : ℝ) * c (r : ℤ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ', Finset.sum_Icc_succ_top (by omega)]
    have hzero :
        (∑ k ∈ Finset.range (M + 2), c ((k : ℤ) - ((M + 2 : ℕ) : ℤ))) -
          (∑ k ∈ Finset.range 1, c ((k : ℤ) - ((M + 2 : ℕ) : ℤ))) =
        ∑ r ∈ Finset.Icc 1 (M + 1), c (r : ℤ) := by
      rw [Finset.sum_range_succ' _ (M + 1), Finset.sum_range_one]
      simp only [Nat.cast_zero, zero_sub, add_sub_cancel_right]
      refine Finset.sum_bij (fun k _ ↦ M + 1 - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
        (fun r hr ↦ ?_) (fun k hk ↦ ?_)
      · simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_range] at hk₁ hk₂; omega
      · simp only [Finset.mem_Icc] at hr
        exact ⟨M + 1 - r, by simp only [Finset.mem_range]; omega, by omega⟩
      · simp only [Finset.mem_range] at hk
        have heq : (((k + 1 : ℕ) : ℤ) - ((M + 2 : ℕ) : ℤ)) = -((M + 1 - k : ℕ) : ℤ) := by omega
        rw [heq, hc]
    have hshift :
        ∑ n ∈ Finset.range M,
            ((∑ k ∈ Finset.range (M + 2), c ((k : ℤ) - ((M + 2 : ℕ) : ℤ))) -
              (∑ k ∈ Finset.range (n + 2), c ((k : ℤ) - ((M + 2 : ℕ) : ℤ)))) =
          ∑ n ∈ Finset.range M,
              ((∑ k ∈ Finset.range (M + 1), c ((k : ℤ) - ((M + 1 : ℕ) : ℤ))) -
                (∑ k ∈ Finset.range (n + 1), c ((k : ℤ) - ((M + 1 : ℕ) : ℤ)))) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.sum_range_succ' _ (M + 1), Finset.sum_range_succ' _ (n + 1)]
      have hterm : ∀ k : ℕ,
          c (((k + 1 : ℕ) : ℤ) - ((M + 2 : ℕ) : ℤ)) = c ((k : ℤ) - ((M + 1 : ℕ) : ℤ)) :=
        fun k ↦ by congr 1; omega
      simp only [hterm, Nat.cast_zero, zero_sub]
      ring
    have hle1 : 1 ≤ M + 1 := Nat.le_add_left 1 M
    rw [hzero, hshift, ih, Finset.sum_Icc_succ_top hle1]
    have hlast : ((M + 1 + 1 - (M + 1) : ℕ) : ℝ) * c ((M + 1 : ℕ) : ℤ) = c ((M + 1 : ℕ) : ℤ) := by
      have : M + 1 + 1 - (M + 1) = 1 := by omega
      rw [this, Nat.cast_one, one_mul]
    rw [hlast]
    have hsum :
        (∑ r ∈ Finset.Icc 1 M, c (r : ℤ)) +
          ∑ r ∈ Finset.Icc 1 M, ((M + 1 - r : ℕ) : ℝ) * c (r : ℤ) =
        ∑ r ∈ Finset.Icc 1 M, ((M + 1 + 1 - r : ℕ) : ℝ) * c (r : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      simp only [Finset.mem_Icc] at hr
      have hsub : ((M + 1 + 1 - r : ℕ) : ℝ) = ((M + 1 - r : ℕ) : ℝ) + 1 := by
        have : M + 1 + 1 - r = (M + 1 - r) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
      rw [hsub]
      ring
    linarith

private def quadDiff (c : ℤ → ℝ) (M : ℕ) : ℝ :=
  ∑ n ∈ Finset.range M, lagDoubleSum c n n + (M : ℝ) * lagDoubleSum c M M -
    2 * ∑ n ∈ Finset.range M, lagDoubleSum c n M

private lemma quadDiff_eq_sum (c : ℤ → ℝ) (hc : ∀ r, c (-r) = c r) (M : ℕ) :
    quadDiff c M =
      ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (((M : ℝ) - |(r : ℝ)|) * ((M : ℝ) + 1 - |(r : ℝ)|)) / 2 * c r := by
  induction M with
  | zero => simp [quadDiff]
  | succ M ih =>
    have hstep :
        quadDiff c (M + 1) - quadDiff c M =
          ((M + 1 : ℕ) : ℝ) * c 0 +
            2 * ∑ r ∈ Finset.Icc 1 M, ((M + 1 - r : ℕ) : ℝ) * c (r : ℤ) := by
      have hdiag := lagDoubleSum_diag_succ c hc M
      have hsum_succ :
          ∑ n ∈ Finset.range (M + 1), lagDoubleSum c n (M + 1) =
            (∑ n ∈ Finset.range M, lagDoubleSum c n M) +
              (∑ n ∈ Finset.range M,
                ∑ k ∈ Finset.range (n + 1), c ((k : ℤ) - ((M + 1 : ℕ) : ℤ))) +
              lagDoubleSum c M M +
              ∑ k ∈ Finset.range (M + 1), c ((k : ℤ) - ((M + 1 : ℕ) : ℤ)) := by
        rw [Finset.sum_range_succ]
        simp_rw [lagDoubleSum_succ_right, Finset.sum_add_distrib]
        ring
      have hsub := sum_range_sub_sum_range c hc M
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsub
      unfold quadDiff
      rw [Finset.sum_range_succ, hdiag, hsum_succ]
      push_cast at hdiag hsum_succ hsub ⊢
      linear_combination 2 * hsub
    have hrhs_step :
        (∑ r ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ),
            ((((M + 1 : ℕ) : ℝ) - |(r : ℝ)|) * (((M + 1 : ℕ) : ℝ) + 1 - |(r : ℝ)|)) / 2 * c r) -
          (∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (((M : ℝ) - |(r : ℝ)|) * ((M : ℝ) + 1 - |(r : ℝ)|)) / 2 * c r) =
          ((M + 1 : ℕ) : ℝ) * c 0 +
            2 * ∑ r ∈ Finset.Icc 1 M, ((M + 1 - r : ℕ) : ℝ) * c (r : ℤ) := by
      rw [sum_Icc_int_even _ (fun r ↦ by simp [hc r]),
        sum_Icc_int_even _ (fun r ↦ by simp [hc r]), Finset.sum_Icc_succ_top (by omega)]
      simp only [Int.cast_zero, abs_zero, sub_zero, abs_int_natCast]
      have hself :
          ((((M + 1 : ℕ) : ℝ) - ((M + 1 : ℕ) : ℝ)) *
            (((M + 1 : ℕ) : ℝ) + 1 - ((M + 1 : ℕ) : ℝ))) / 2 * c ((M + 1 : ℕ) : ℤ) = 0 := by ring
      rw [hself, add_zero]
      have hdiff_sum :
          (∑ r ∈ Finset.Icc 1 M,
              ((((M + 1 : ℕ) : ℝ) - (r : ℝ)) * (((M + 1 : ℕ) : ℝ) + 1 - (r : ℝ))) / 2 *
                c (r : ℤ)) -
            (∑ r ∈ Finset.Icc 1 M,
              (((M : ℝ) - (r : ℝ)) * ((M : ℝ) + 1 - (r : ℝ))) / 2 * c (r : ℤ)) =
            ∑ r ∈ Finset.Icc 1 M, ((M + 1 - r : ℕ) : ℝ) * c (r : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        simp only [Finset.mem_Icc] at hr
        have hsub : ((M + 1 - r : ℕ) : ℝ) = (M : ℝ) + 1 - (r : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hsub]; push_cast; ring
      push_cast at hdiff_sum ⊢
      linarith
    linarith

private lemma fdr_comb_identity (c : ℤ → ℝ) (hc : ∀ r, c (-r) = c r) (N : ℕ) :
    ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), ∑ k₁ ∈ Finset.range (n + 1),
        ∑ k₂ ∈ Finset.range (n + 1), c ((k₁ : ℤ) - (k₂ : ℤ)) -
      (((N + 1 : ℕ) : ℝ)⁻¹) ^ 2 * ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1),
        ∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1), c ((k₁ : ℤ) - (k₂ : ℤ)) =
    ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fdrWeight N r * c r := by
  have hscaled :
      ((N + 1 : ℕ) : ℝ) * (∑ n ∈ Finset.range (N + 1), lagDoubleSum c n n) -
        (∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1), lagDoubleSum c n₁ n₂) =
      ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (((N : ℝ) - |(r : ℝ)|) * ((N : ℝ) + 1 - |(r : ℝ)|) * ((N : ℝ) + 2 - |(r : ℝ)|)) / 6 *
          c r := by
    induction N with
    | zero => simp [lagDoubleSum]
    | succ N ih =>
      have hsym : ∀ n₁ n₂, lagDoubleSum c n₁ n₂ = lagDoubleSum c n₂ n₁ := by
        intro n₁ n₂
        unfold lagDoubleSum
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
        simpa [neg_sub] using hc ((k₂ : ℤ) - (k₁ : ℤ))
      have hdouble_succ :
          ∑ n₁ ∈ Finset.range (N + 2), ∑ n₂ ∈ Finset.range (N + 2), lagDoubleSum c n₁ n₂ =
            (∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1), lagDoubleSum c n₁ n₂) +
              2 * (∑ n ∈ Finset.range (N + 1), lagDoubleSum c n (N + 1)) +
              lagDoubleSum c (N + 1) (N + 1) := by
        rw [Finset.sum_range_succ]
        simp only [Finset.sum_range_succ, Finset.sum_add_distrib, hsym (N + 1)]
        ring
      have hdiff_lhs :
          (((N + 2 : ℕ) : ℝ) * (∑ n ∈ Finset.range (N + 2), lagDoubleSum c n n) -
              (∑ n₁ ∈ Finset.range (N + 2), ∑ n₂ ∈ Finset.range (N + 2), lagDoubleSum c n₁ n₂)) -
            (((N + 1 : ℕ) : ℝ) * (∑ n ∈ Finset.range (N + 1), lagDoubleSum c n n) -
              (∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1), lagDoubleSum c n₁ n₂)) =
            quadDiff c (N + 1) := by
        rw [Finset.sum_range_succ, hdouble_succ]
        unfold quadDiff
        push_cast
        ring
      have hdiff_rhs :
          (∑ r ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
              ((((N + 1 : ℕ) : ℝ) - |(r : ℝ)|) * (((N + 1 : ℕ) : ℝ) + 1 - |(r : ℝ)|) *
                (((N + 1 : ℕ) : ℝ) + 2 - |(r : ℝ)|)) / 6 * c r) -
            (∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              (((N : ℝ) - |(r : ℝ)|) * ((N : ℝ) + 1 - |(r : ℝ)|) * ((N : ℝ) + 2 - |(r : ℝ)|)) / 6 *
                c r) =
            quadDiff c (N + 1) := by
        rw [quadDiff_eq_sum c hc (N + 1), sum_Icc_neg_succ _ N, sum_Icc_neg_succ _ N]
        simp only [Int.cast_neg, Int.cast_natCast, abs_neg,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (N + 1)), sub_self, zero_mul, zero_div,
          add_zero]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        push_cast
        ring
      linarith
  have hpos : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [lagDoubleSum] at hscaled
  calc
    ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), ∑ k₁ ∈ Finset.range (n + 1),
        ∑ k₂ ∈ Finset.range (n + 1), c ((k₁ : ℤ) - (k₂ : ℤ)) -
      (((N + 1 : ℕ) : ℝ)⁻¹) ^ 2 * ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1),
        ∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1), c ((k₁ : ℤ) - (k₂ : ℤ))
      = (((N + 1 : ℕ) : ℝ)⁻¹) ^ 2 *
          (((N + 1 : ℕ) : ℝ) * (∑ n ∈ Finset.range (N + 1), ∑ k₁ ∈ Finset.range (n + 1),
            ∑ k₂ ∈ Finset.range (n + 1), c ((k₁ : ℤ) - (k₂ : ℤ))) -
          (∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1),
            ∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
              c ((k₁ : ℤ) - (k₂ : ℤ)))) := by field_simp
    _ = (((N + 1 : ℕ) : ℝ)⁻¹) ^ 2 *
          ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (((N : ℝ) - |(r : ℝ)|) * ((N : ℝ) + 1 - |(r : ℝ)|) * ((N : ℝ) + 2 - |(r : ℝ)|)) / 6 *
              c r := by rw [hscaled]
    _ = ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fdrWeight N r * c r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        unfold fdrWeight
        push_cast
        field_simp

private lemma mp_integral_comp {M : Type*} [MeasurableSpace M] {μ : Measure M} {f : M → M}
    (hf : MeasurePreserving f μ μ) {g : M → ℝ} (hg : Integrable g μ) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂μ := by
  have h := integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg.aestronglyMeasurable)
  rw [hf.map_eq] at h
  exact h.symm

private lemma integral_centered_mul_self_iterate {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {f : M → M} (hf : MeasurePreserving f μ μ) {O : M → ℝ}
    (hO : MemLp O 2 μ) (m : ℕ) :
    ∫ x, (O (f^[m] x) - ∫ y, O y ∂μ) * (O x - ∫ y, O y ∂μ) ∂μ =
      observableAutocorrelation μ f O O (m : ℤ) := by
  have hm := hf.iterate m
  have hint : Integrable O μ := hO.integrable one_le_two
  have hintm : Integrable (fun x ↦ O (f^[m] x)) μ := hm.integrable_comp_of_integrable hint
  have hprod : Integrable (fun x ↦ O (f^[m] x) * O x) μ :=
    (hO.comp_measurePreserving hm).integrable_mul hO
  have heq_int : ∫ x, O (f^[m] x) ∂μ = ∫ y, O y ∂μ := mp_integral_comp hm hint
  have hsubA : Integrable (fun x ↦ O (f^[m] x) * O x - (∫ y, O y ∂μ) * O x) μ :=
    hprod.sub (hint.const_mul _)
  have hsubB :
      Integrable (fun x ↦ O (f^[m] x) * ∫ y, O y ∂μ - (∫ y, O y ∂μ) * ∫ y, O y ∂μ) μ :=
    (hintm.mul_const _).sub (integrable_const _)
  have hexp :
      (fun x ↦ (O (f^[m] x) - ∫ y, O y ∂μ) * (O x - ∫ y, O y ∂μ)) =
        (fun x ↦ (O (f^[m] x) * O x - (∫ y, O y ∂μ) * O x) -
          (O (f^[m] x) * (∫ y, O y ∂μ) - (∫ y, O y ∂μ) * (∫ y, O y ∂μ))) := by
    ext x; ring
  rw [hexp, integral_sub hsubA hsubB, integral_sub hprod (hint.const_mul _),
    integral_sub (hintm.mul_const _) (integrable_const _), integral_const_mul, integral_mul_const,
    integral_const, heq_int, observableAutocorrelation_def]
  simp only [probReal_univ, one_smul, Int.natAbs_natCast]
  ring

private lemma integral_centered_mul_iterate {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {f : M → M} (hf : MeasurePreserving f μ μ) {O : M → ℝ}
    (hO : MemLp O 2 μ) (k₁ k₂ : ℕ) :
    ∫ x, (O (f^[k₁] x) - ∫ y, O y ∂μ) * (O (f^[k₂] x) - ∫ y, O y ∂μ) ∂μ =
      observableAutocorrelation μ f O O ((k₁ : ℤ) - (k₂ : ℤ)) := by
  have hint : Integrable (fun y ↦ (O (f^[k₁ - k₂] y) - ∫ z, O z ∂μ) * (O y - ∫ z, O z ∂μ)) μ := by
    have hO₁ : MemLp (fun y ↦ O (f^[k₁ - k₂] y) - ∫ z, O z ∂μ) 2 μ :=
      (hO.comp_measurePreserving (hf.iterate _)).sub (memLp_const _)
    exact hO₁.integrable_mul (hO.sub (memLp_const _))
  by_cases hle : k₂ ≤ k₁
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hcomp :
        (fun x ↦ (O (f^[k₂ + m] x) - ∫ y, O y ∂μ) * (O (f^[k₂] x) - ∫ y, O y ∂μ)) =
          (fun y ↦ (O (f^[m] y) - ∫ z, O z ∂μ) * (O y - ∫ z, O z ∂μ)) ∘ (f^[k₂]) := by
      ext x; simp only [Function.comp_apply, add_comm k₂ m, Function.iterate_add_apply]
    have hdiff : ((k₂ + m : ℕ) : ℤ) - (k₂ : ℤ) = (m : ℤ) := by omega
    have hint_m :
        Integrable (fun y ↦ (O (f^[m] y) - ∫ z, O z ∂μ) * (O y - ∫ z, O z ∂μ)) μ := by
      simpa only [Nat.add_sub_cancel_left] using hint
    rw [hcomp]
    change ∫ x, ((fun y ↦ (O (f^[m] y) - ∫ z, O z ∂μ) * (O y - ∫ z, O z ∂μ)) (f^[k₂] x)) ∂μ = _
    rw [mp_integral_comp (hf.iterate k₂) hint_m,
      integral_centered_mul_self_iterate hf hO m, hdiff]
  · have hle' : k₁ ≤ k₂ := Nat.le_of_not_ge hle
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle'
    have hcomm :
        (fun x ↦ (O (f^[k₁] x) - ∫ y, O y ∂μ) * (O (f^[k₁ + m] x) - ∫ y, O y ∂μ)) =
          (fun y ↦ (O (f^[m] y) - ∫ z, O z ∂μ) * (O y - ∫ z, O z ∂μ)) ∘ (f^[k₁]) := by
      ext x; simp only [Function.comp_apply, add_comm k₁ m, Function.iterate_add_apply]; ring
    have hdiff : (k₁ : ℤ) - ((k₁ + m : ℕ) : ℤ) = -(m : ℤ) := by omega
    have hint_m :
        Integrable (fun y ↦ (O (f^[m] y) - ∫ z, O z ∂μ) * (O y - ∫ z, O z ∂μ)) μ :=
      ((hO.comp_measurePreserving (hf.iterate m)).sub (memLp_const _)).integrable_mul
        (hO.sub (memLp_const _))
    rw [hcomm]
    change ∫ x, ((fun y ↦ (O (f^[m] y) - ∫ z, O z ∂μ) * (O y - ∫ z, O z ∂μ)) (f^[k₁] x)) ∂μ = _
    rw [mp_integral_comp (hf.iterate k₁) hint_m,
      integral_centered_mul_self_iterate hf hO m, hdiff, observableAutocorrelation_neg]

/-- **Fluctuation-Dissipation Relation**: for a probability-preserving ergodic map $f$ and an
$L^2(\mu)$ observable $O$, the ensemble-averaged observable drift variance equals the weighted
autocorrelation sum $\langle \sigma_N^2 \rangle = \sum_{r=-N}^N w_N(r) C_r(O, O)$. -/
theorem fluctuation_dissipation_relation {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {f : M → M} (hf : Ergodic f μ) {O : M → ℝ} (hO : MemLp O 2 μ)
    (N : ℕ) :
    meanDriftVar μ f O N =
      ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (((N : ℝ) - |(r : ℝ)|) * ((N : ℝ) + 1 - |(r : ℝ)|) * ((N : ℝ) + 2 - |(r : ℝ)|)) /
          (6 * ((N : ℝ) + 1) ^ 2) * observableAutocorrelation μ f O O r := by
  have hmp : MeasurePreserving f μ μ := hf.toMeasurePreserving
  let O₀ : M → ℝ := fun x ↦ O x - ∫ y, O y ∂μ
  have hO₀_mem : ∀ k : ℕ, MemLp (fun x ↦ O₀ (f^[k] x)) 2 μ := fun k ↦
    (hO.comp_measurePreserving (hmp.iterate k)).sub (memLp_const _)
  have hint_prod : ∀ k₁ k₂ : ℕ, Integrable (fun x ↦ O₀ (f^[k₁] x) * O₀ (f^[k₂] x)) μ :=
    fun k₁ k₂ ↦ (hO₀_mem k₁).integrable_mul (hO₀_mem k₂)
  have hae : ∀ᵐ x ∂μ,
      observableDriftVar f O N x =
        finiteSeqVar (fun n ↦ ∑ k ∈ Finset.range (n + 1), O₀ (f^[k] x)) N := by
    filter_upwards [observableTimeAvg_ae_eq_integral hf (hO.integrable one_le_two)] with x hx
    simp only [observableDriftVar_def, observableDrift_def, hx, O₀]
  rw [meanDriftVar_def, integral_congr_ae hae]
  have hexpand : ∀ x : M,
      finiteSeqVar (fun n ↦ ∑ k ∈ Finset.range (n + 1), O₀ (f^[k] x)) N =
        ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1),
          ∑ k₁ ∈ Finset.range (n + 1), ∑ k₂ ∈ Finset.range (n + 1), O₀ (f^[k₁] x) * O₀ (f^[k₂] x) -
        (((N + 1 : ℕ) : ℝ)⁻¹) ^ 2 * ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1),
          ∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
            O₀ (f^[k₁] x) * O₀ (f^[k₂] x) := by
    intro x
    simp only [finiteSeqVar_def, finiteSeqMean_def, sq]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      exact Finset.sum_mul_sum _ _ _ _
    · rw [mul_mul_mul_comm, ← sq]
      congr 1
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
      exact Finset.sum_mul_sum _ _ _ _
  simp_rw [hexpand]
  have hint_n (n : ℕ) :
      Integrable (fun x ↦ ∑ k₁ ∈ Finset.range (n + 1), ∑ k₂ ∈ Finset.range (n + 1),
        O₀ (f^[k₁] x) * O₀ (f^[k₂] x)) μ :=
    integrable_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hint_prod k₁ k₂
  have hint_nn (n₁ n₂ : ℕ) :
      Integrable (fun x ↦ ∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
        O₀ (f^[k₁] x) * O₀ (f^[k₂] x)) μ :=
    integrable_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hint_prod k₁ k₂
  have hint_double (n₁ : ℕ) :
      Integrable (fun x ↦ ∑ n₂ ∈ Finset.range (N + 1),
        ∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
          O₀ (f^[k₁] x) * O₀ (f^[k₂] x)) μ :=
    integrable_finsetSum _ fun n₂ _ ↦ hint_nn n₁ n₂
  have hint1 : Integrable (fun x ↦ ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1),
      ∑ k₁ ∈ Finset.range (n + 1), ∑ k₂ ∈ Finset.range (n + 1), O₀ (f^[k₁] x) * O₀ (f^[k₂] x)) μ :=
    (integrable_finsetSum _ fun n _ ↦ hint_n n).const_mul _
  have hint2 : Integrable (fun x ↦ (((N + 1 : ℕ) : ℝ)⁻¹) ^ 2 * ∑ n₁ ∈ Finset.range (N + 1),
      ∑ n₂ ∈ Finset.range (N + 1), ∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
        O₀ (f^[k₁] x) * O₀ (f^[k₂] x)) μ :=
    (integrable_finsetSum _ fun n₁ _ ↦ hint_double n₁).const_mul _
  rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun n _ ↦ hint_n n),
    integral_finsetSum _ (fun n₁ _ ↦ hint_double n₁)]
  simp_rw [integral_finsetSum _ (fun n₂ _ ↦ hint_nn _ n₂),
    integral_finsetSum _ (fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hint_prod k₁ k₂),
    integral_finsetSum _ (fun k₂ _ ↦ hint_prod _ k₂)]
  have hcorr : ∀ k₁ k₂ : ℕ,
      ∫ x, O₀ (f^[k₁] x) * O₀ (f^[k₂] x) ∂μ =
        observableAutocorrelation μ f O O ((k₁ : ℤ) - (k₂ : ℤ)) :=
    fun k₁ k₂ ↦ integral_centered_mul_iterate hmp hO k₁ k₂
  simp_rw [hcorr]
  exact fdr_comb_identity (fun r ↦ observableAutocorrelation μ f O O r)
    (fun r ↦ observableAutocorrelation_neg μ f O O r) N

end

end Papers.arxiv_2507_18617
