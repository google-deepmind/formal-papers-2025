module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, Joonwoo Bae, "Quantum Advantage in Locally Differentially Private Hypothesis Testing",
   arXiv:2501.10152 (v1), https://arxiv.org/abs/2501.10152. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10152.ExtremalLDP

/-!
# Classical Converse: Pattern-Pair Symmetry and PUT Upper Bounds

Probability-mass symmetry across complementary binary-pattern pairs and converse upper bounds on
the classical symmetric and asymmetric privacy-utility trade-offs (PUTs), corresponding to
Section VI.1 and Section VIII.4 of Nam, Park, Lee, and Bae (`arXiv:2501.10152v4`).

## Main declarations

- `Papers.arxiv_2501_10152.patternPairSet`,
  `Papers.arxiv_2501_10152.sum_theta_patternPairSet_eq`:
  equal column-weight sums on complementary binary-pattern cells `A^{e^ε, 1}_{h, h'}` and
  `A^{1, e^ε}_{h, h'}`.
- `Papers.arxiv_2501_10152.classicalSymmUtility_extremal_le`,
  `Papers.arxiv_2501_10152.classicalSymmPUT_le_upperBound`,
  `Papers.arxiv_2501_10152.classicalAsymmUtility_extremal_le`,
  `Papers.arxiv_2501_10152.classicalAsymmPUT_le_formula`:
  converse upper bounds on the classical symmetric and asymmetric PUTs.

## Source correspondence

- `draft.tex`, Section `\label{sec:CPUT}`, Subsection
  `\label{sec:CPUT_conv}` and Section `\label{sec:Q_adv_pf}`, Subsection `\label{sec:CPUT_conv_pf}`
  (`arXiv:2501.10152v4`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix

namespace Papers.arxiv_2501_10152

/-! ### Pattern-Pair Symmetry and Classical PUT Converse Bounds -/

section ClassicalPUTConverse

/-- Partition cell
`A^{c, c'}_{h, h'} = {y : Fin (2 ^ v) | S^{(v)}_{h, y} = c ∧ S^{(v)}_{h', y} = c'}`. -/
def patternPairSet (v : ℕ) (ε : ℝ) (h h' : Fin v) (c c' : ℝ) : Finset (Fin (2 ^ v)) :=
  Finset.univ.filter fun y ↦
    extremalPatternMat v ε h y = c ∧ extremalPatternMat v ε h' y = c'

/-- Definitional unfolding of `patternPairSet`. -/
theorem patternPairSet_def (v : ℕ) (ε : ℝ) (h h' : Fin v) (c c' : ℝ) :
    patternPairSet v ε h h' c c' =
      Finset.univ.filter fun y ↦
        extremalPatternMat v ε h y = c ∧ extremalPatternMat v ε h' y = c' := rfl

private lemma mem_patternPairSet_iff_bit {v : ℕ} {ε : ℝ} (hε : 0 < ε) (h h' : Fin v)
    (b b' : Bool) (y : Fin (2 ^ v)) :
    y ∈ patternPairSet v ε h h' (if b then Real.exp ε else 1) (if b' then Real.exp ε else 1) ↔
      y.1.testBit h.1 = b ∧ y.1.testBit h'.1 = b' := by
  have hexp_ne : Real.exp ε ≠ 1 := (Real.one_lt_exp_iff.mpr hε).ne'
  simp only [patternPairSet_def, Finset.mem_filter, Finset.mem_univ, true_and,
    extremalPatternMat_eq_ite]
  cases b <;> cases b' <;> by_cases bh : y.1.testBit h.1 = true <;>
    by_cases bh' : y.1.testBit h'.1 = true <;> simp [bh, bh', hexp_ne, hexp_ne.symm]

private lemma sum_univ_patternPairSet {v : ℕ} {ε : ℝ} (hε : 0 < ε) (h h' : Fin v)
    (g : Fin (2 ^ v) → ℝ) :
    ∑ y : Fin (2 ^ v), g y =
      (∑ y ∈ patternPairSet v ε h h' (Real.exp ε) (Real.exp ε), g y) +
      (∑ y ∈ patternPairSet v ε h h' (Real.exp ε) 1, g y) +
      (∑ y ∈ patternPairSet v ε h h' 1 (Real.exp ε), g y) +
      (∑ y ∈ patternPairSet v ε h h' 1 1, g y) := by
  have h11 : patternPairSet v ε h h' (Real.exp ε) (Real.exp ε) =
      (Finset.univ.filter fun y : Fin (2 ^ v) ↦ y.1.testBit h.1 = true).filter
        (fun y ↦ y.1.testBit h'.1 = true) := by
    ext y; simpa using mem_patternPairSet_iff_bit hε h h' true true y
  have h10 : patternPairSet v ε h h' (Real.exp ε) 1 =
      (Finset.univ.filter fun y : Fin (2 ^ v) ↦ y.1.testBit h.1 = true).filter
        (fun y ↦ ¬ y.1.testBit h'.1 = true) := by
    ext y; simpa using mem_patternPairSet_iff_bit hε h h' true false y
  have h01 : patternPairSet v ε h h' 1 (Real.exp ε) =
      (Finset.univ.filter fun y : Fin (2 ^ v) ↦ ¬ y.1.testBit h.1 = true).filter
        (fun y ↦ y.1.testBit h'.1 = true) := by
    ext y; simpa using mem_patternPairSet_iff_bit hε h h' false true y
  have h00 : patternPairSet v ε h h' 1 1 =
      (Finset.univ.filter fun y : Fin (2 ^ v) ↦ ¬ y.1.testBit h.1 = true).filter
        (fun y ↦ ¬ y.1.testBit h'.1 = true) := by
    ext y; simpa using mem_patternPairSet_iff_bit hε h h' false false y
  rw [h11, h10, h01, h00, add_assoc ((∑ y ∈ _, g y) + (∑ y ∈ _, g y)),
    Finset.sum_filter_add_sum_filter_not, Finset.sum_filter_add_sum_filter_not,
    Finset.sum_filter_add_sum_filter_not]

/-- Equal column-weight sums on complementary binary-pattern cells: for `0 < ε` and
`S^{(v)} θ = 1_v`, `∑_{y ∈ A^{e^ε, 1}_{h, h'}} θ_y = ∑_{y ∈ A^{1, e^ε}_{h, h'}} θ_y`. -/
theorem sum_theta_patternPairSet_eq {v : ℕ} {ε : ℝ} (hε : 0 < ε) (h h' : Fin v)
    {θ : Fin (2 ^ v) → ℝ} (hθ : ∀ x, ∑ y, extremalPatternMat v ε x y * θ y = 1) :
    ∑ y ∈ patternPairSet v ε h h' (Real.exp ε) 1, θ y =
      ∑ y ∈ patternPairSet v ε h h' 1 (Real.exp ε), θ y := by
  have hh_eq : ∑ y, extremalPatternMat v ε h y * θ y =
      Real.exp ε * (∑ y ∈ patternPairSet v ε h h' (Real.exp ε) (Real.exp ε), θ y) +
      Real.exp ε * (∑ y ∈ patternPairSet v ε h h' (Real.exp ε) 1, θ y) +
      (∑ y ∈ patternPairSet v ε h h' 1 (Real.exp ε), θ y) +
      (∑ y ∈ patternPairSet v ε h h' 1 1, θ y) := by
    rw [sum_univ_patternPairSet hε h h']
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2.1]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2.1]
    · exact Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2.1, one_mul]
    · exact Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2.1, one_mul]
  have hh'_eq : ∑ y, extremalPatternMat v ε h' y * θ y =
      Real.exp ε * (∑ y ∈ patternPairSet v ε h h' (Real.exp ε) (Real.exp ε), θ y) +
      (∑ y ∈ patternPairSet v ε h h' (Real.exp ε) 1, θ y) +
      Real.exp ε * (∑ y ∈ patternPairSet v ε h h' 1 (Real.exp ε), θ y) +
      (∑ y ∈ patternPairSet v ε h h' 1 1, θ y) := by
    rw [sum_univ_patternPairSet hε h h']
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2.2]
    · exact Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2.2, one_mul]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2.2]
    · exact Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2.2, one_mul]
  have hdiff : (Real.exp ε - 1) *
      ((∑ y ∈ patternPairSet v ε h h' (Real.exp ε) 1, θ y) -
       (∑ y ∈ patternPairSet v ε h h' 1 (Real.exp ε), θ y)) = 0 := by
    have h1 := hθ h; have h2 := hθ h'; rw [hh_eq] at h1; rw [hh'_eq] at h2; linarith
  have hexp_ne : Real.exp ε - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hexp_ne)

private lemma rpow_le_linear {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 < s) (hs1 : s < 1) :
    t ^ s ≤ s * t + (1 - s) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [Real.zero_rpow hs0.ne', mul_zero, zero_add]
    exact sub_nonneg.mpr hs1.le
  · set c : ℝ := s * t + (1 - s)
    have hc_pos : 0 < c := by positivity
    have h1 : Real.log (t / c) ≤ t / c - 1 := Real.log_le_sub_one_of_pos (div_pos ht_pos hc_pos)
    have h2 : Real.log (1 / c) ≤ 1 / c - 1 :=
      Real.log_le_sub_one_of_pos (div_pos zero_lt_one hc_pos)
    have hcomb : s * Real.log (t / c) + (1 - s) * Real.log (1 / c) ≤ 0 := by
      calc s * Real.log (t / c) + (1 - s) * Real.log (1 / c)
          ≤ s * (t / c - 1) + (1 - s) * (1 / c - 1) := by nlinarith
        _ = (s * t + (1 - s)) / c - 1 := by ring
        _ = 0 := by simp [c, div_self hc_pos.ne']
    rw [Real.log_div ht_pos.ne' hc_pos.ne', Real.log_div one_ne_zero hc_pos.ne', Real.log_one,
      zero_sub] at hcomb
    have hlog_le : s * Real.log t ≤ Real.log c := by linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [mul_comm, ← Real.rpow_def_of_pos ht_pos, Real.exp_log hc_pos] at hexp
    exact hexp

private lemma sum_mul_rpow_le_rpow_sum {v : ℕ} {P u : Fin v → ℝ}
    (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1) (hu0 : ∀ x, 0 ≤ u x)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∑ x, P x * u x ^ s ≤ (∑ x, P x * u x) ^ s := by
  rcases hs0.eq_or_lt with rfl | hs_pos
  · simp [hP1]
  rcases hs1.eq_or_lt with rfl | hs_lt
  · simp
  set A : ℝ := ∑ x, P x * u x
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hP0 x) (hu0 x)
  rcases hA0.eq_or_lt with hA_eq | hA_pos
  · rw [← hA_eq, Real.zero_rpow hs_pos.ne']
    exact le_of_eq (Finset.sum_eq_zero fun x _ ↦ by
      have hzero : P x * u x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hP0 i) (hu0 i))).mp
          hA_eq.symm x (Finset.mem_univ x)
      rcases mul_eq_zero.mp hzero with hpx | hux
      · simp [hpx]
      · simp [hux, Real.zero_rpow hs_pos.ne'])
  · have hsum_div : ∑ x, P x * (u x / A) ^ s ≤ 1 := by
      calc ∑ x, P x * (u x / A) ^ s
          ≤ ∑ x, P x * (s * (u x / A) + (1 - s)) :=
            Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_left
                (rpow_le_linear (div_nonneg (hu0 x) hA_pos.le) hs_pos hs_lt) (hP0 x)
        _ = s * ((∑ x, P x * u x) / A) + (1 - s) * (∑ x, P x) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · rw [div_eq_mul_inv, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun x _ ↦ by ring
            · rw [← Finset.sum_mul]
              exact mul_comm _ _
        _ = 1 := by
            change s * (A / A) + (1 - s) * (∑ x, P x) = 1
            rw [div_self hA_pos.ne', hP1]
            ring
    have hrewrite : ∑ x, P x * (u x / A) ^ s = (∑ x, P x * u x ^ s) / A ^ s := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Real.div_rpow (hu0 x) hA_pos.le, mul_div_assoc]
    rw [hrewrite, div_le_one (Real.rpow_pos_of_pos hA_pos s)] at hsum_div
    exact hsum_div

private lemma sum_xx_chernoff_le_classicalOutput {v b : ℕ}
    {P R : Fin v → ℝ} (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (hR0 : ∀ x, 0 ≤ R x) (hR1 : ∑ x, R x = 1)
    {q : Matrix (Fin v) (Fin b) ℝ} (hq0 : ∀ x y, 0 ≤ q x y)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∑ x, ∑ x', P x * R x' * ∑ y, q x y ^ s * q x' y ^ (1 - s) ≤
      ∑ y, classicalOutput P q y ^ s * classicalOutput R q y ^ (1 - s) := by
  have hy_le : ∀ y : Fin b,
      (∑ x, P x * q x y ^ s) * (∑ x', R x' * q x' y ^ (1 - s)) ≤
        classicalOutput P q y ^ s * classicalOutput R q y ^ (1 - s) := fun y ↦ by
    have h1 := sum_mul_rpow_le_rpow_sum hP0 hP1 (fun x ↦ hq0 x y) hs0 hs1
    have h2 := sum_mul_rpow_le_rpow_sum hR0 hR1 (fun x' ↦ hq0 x' y) (sub_nonneg.mpr hs1)
      (sub_le_self 1 hs0)
    exact mul_le_mul h1 h2
      (Finset.sum_nonneg fun x' _ ↦ mul_nonneg (hR0 x') (Real.rpow_nonneg (hq0 x' y) _))
      (Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hP0 x) (hq0 x y)) _)
  calc ∑ x, ∑ x', P x * R x' * ∑ y, q x y ^ s * q x' y ^ (1 - s)
      = ∑ x, ∑ x', ∑ y, P x * R x' * (q x y ^ s * q x' y ^ (1 - s)) :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ Finset.mul_sum _ _ _
    _ = ∑ x, ∑ y, ∑ x', P x * R x' * (q x y ^ s * q x' y ^ (1 - s)) :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    _ = ∑ y, ∑ x, ∑ x', P x * R x' * (q x y ^ s * q x' y ^ (1 - s)) := Finset.sum_comm
    _ = ∑ y, (∑ x, P x * q x y ^ s) * (∑ x', R x' * q x' y ^ (1 - s)) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x' _ ↦ by ring
    _ ≤ ∑ y, classicalOutput P q y ^ s * classicalOutput R q y ^ (1 - s) :=
        Finset.sum_le_sum fun y _ ↦ hy_le y

private lemma mul_rpow_mul_rpow_diag {a b t s : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (a * t) ^ s * (b * t) ^ (1 - s) = t * (a ^ s * b ^ (1 - s)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [mul_zero, zero_mul]
    rcases hs0.eq_or_lt with rfl | hs_pos
    · simp
    rcases hs1.eq_or_lt with rfl | hs_lt
    · simp
    rw [Real.zero_rpow hs_pos.ne', zero_mul]
  · rw [Real.mul_rpow ha.le ht_pos.le, Real.mul_rpow hb.le ht_pos.le]
    calc (a ^ s * t ^ s) * (b ^ (1 - s) * t ^ (1 - s))
        = (t ^ s * t ^ (1 - s)) * (a ^ s * b ^ (1 - s)) := by ring
      _ = t * (a ^ s * b ^ (1 - s)) := by
          rw [← Real.rpow_add ht_pos, add_sub_cancel, Real.rpow_one]

private lemma sum_sqrt_extremal_le_rpow {v : ℕ} {ε : ℝ} (hε : 0 < ε)
    {θ : Fin (2 ^ v) → ℝ} (hθ0 : ∀ y, 0 ≤ θ y)
    (hθ_sum : ∀ x, ∑ y, extremalPatternMat v ε x y * θ y = 1)
    (x x' : Fin v) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∑ y, θ y * Real.sqrt (extremalPatternMat v ε x y * extremalPatternMat v ε x' y) ≤
      ∑ y, (extremalPatternMat v ε x y * θ y) ^ s *
        (extremalPatternMat v ε x' y * θ y) ^ (1 - s) := by
  have hrhs_eq : ∑ y, (extremalPatternMat v ε x y * θ y) ^ s *
      (extremalPatternMat v ε x' y * θ y) ^ (1 - s) =
      ∑ y, θ y * (extremalPatternMat v ε x y ^ s * extremalPatternMat v ε x' y ^ (1 - s)) :=
    Finset.sum_congr rfl fun y _ ↦
      mul_rpow_mul_rpow_diag (extremalPatternMat_pos v ε x y) (extremalPatternMat_pos v ε x' y)
        (hθ0 y) hs0 hs1
  rw [hrhs_eq]
  rcases eq_or_ne x x' with rfl | _
  · refine le_of_eq (Finset.sum_congr rfl fun y _ ↦ ?_)
    have hpos := extremalPatternMat_pos v ε x y
    rw [Real.sqrt_mul_self hpos.le, ← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
  · let e : ℝ := Real.exp ε
    have he_pos : 0 < e := Real.exp_pos ε
    rw [sum_univ_patternPairSet hε x x' (fun y ↦ θ y * Real.sqrt _),
      sum_univ_patternPairSet hε x x' (fun y ↦ θ y * (_ ^ s * _ ^ (1 - s)))]
    have h11 : ∑ y ∈ patternPairSet v ε x x' e e,
          θ y * Real.sqrt (extremalPatternMat v ε x y * extremalPatternMat v ε x' y) =
        ∑ y ∈ patternPairSet v ε x x' e e,
          θ y * (extremalPatternMat v ε x y ^ s * extremalPatternMat v ε x' y ^ (1 - s)) :=
      Finset.sum_congr rfl fun y hy ↦ by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hy).2
        rw [h1, h2, Real.sqrt_mul_self he_pos.le, ← Real.rpow_add he_pos, add_sub_cancel,
          Real.rpow_one]
    have h00 : ∑ y ∈ patternPairSet v ε x x' 1 1,
          θ y * Real.sqrt (extremalPatternMat v ε x y * extremalPatternMat v ε x' y) =
        ∑ y ∈ patternPairSet v ε x x' 1 1,
          θ y * (extremalPatternMat v ε x y ^ s * extremalPatternMat v ε x' y ^ (1 - s)) :=
      Finset.sum_congr rfl fun y hy ↦ by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hy).2
        rw [h1, h2]; simp
    have h10_lhs : ∑ y ∈ patternPairSet v ε x x' e 1,
          θ y * Real.sqrt (extremalPatternMat v ε x y * extremalPatternMat v ε x' y) =
        (∑ y ∈ patternPairSet v ε x x' e 1, θ y) * Real.sqrt e := by
      rw [Finset.sum_congr rfl fun y hy ↦ by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hy).2; rw [h1, h2, mul_one], ← Finset.sum_mul]
    have h01_lhs : ∑ y ∈ patternPairSet v ε x x' 1 e,
          θ y * Real.sqrt (extremalPatternMat v ε x y * extremalPatternMat v ε x' y) =
        (∑ y ∈ patternPairSet v ε x x' 1 e, θ y) * Real.sqrt e := by
      rw [Finset.sum_congr rfl fun y hy ↦ by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hy).2; rw [h1, h2, one_mul], ← Finset.sum_mul]
    have h10_rhs : ∑ y ∈ patternPairSet v ε x x' e 1,
          θ y * (extremalPatternMat v ε x y ^ s * extremalPatternMat v ε x' y ^ (1 - s)) =
        (∑ y ∈ patternPairSet v ε x x' e 1, θ y) * e ^ s := by
      rw [Finset.sum_congr rfl fun y hy ↦ by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hy).2; rw [h1, h2, Real.one_rpow, mul_one],
        ← Finset.sum_mul]
    have h01_rhs : ∑ y ∈ patternPairSet v ε x x' 1 e,
          θ y * (extremalPatternMat v ε x y ^ s * extremalPatternMat v ε x' y ^ (1 - s)) =
        (∑ y ∈ patternPairSet v ε x x' 1 e, θ y) * e ^ (1 - s) := by
      rw [Finset.sum_congr rfl fun y hy ↦ by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hy).2; rw [h1, h2, Real.one_rpow, one_mul],
        ← Finset.sum_mul]
    have hamgm : 2 * Real.sqrt e ≤ e ^ s + e ^ (1 - s) := by
      have hes : 0 < e ^ s := Real.rpow_pos_of_pos he_pos s
      have he1s : 0 < e ^ (1 - s) := Real.rpow_pos_of_pos he_pos (1 - s)
      have hsq : 0 ≤ (Real.sqrt (e ^ s) - Real.sqrt (e ^ (1 - s))) ^ 2 := sq_nonneg _
      have hexp_sq : (Real.sqrt (e ^ s) - Real.sqrt (e ^ (1 - s))) ^ 2 =
          e ^ s + e ^ (1 - s) - 2 * Real.sqrt e := by
        calc (Real.sqrt (e ^ s) - Real.sqrt (e ^ (1 - s))) ^ 2
            = Real.sqrt (e ^ s) ^ 2 + Real.sqrt (e ^ (1 - s)) ^ 2 -
                2 * (Real.sqrt (e ^ s) * Real.sqrt (e ^ (1 - s))) := by ring
          _ = e ^ s + e ^ (1 - s) - 2 * Real.sqrt e := by
              rw [Real.sq_sqrt hes.le, Real.sq_sqrt he1s.le, ← Real.sqrt_mul hes.le,
                ← Real.rpow_add he_pos, add_sub_cancel, Real.rpow_one]
      linarith
    have hmid : (∑ y ∈ patternPairSet v ε x x' e 1, θ y) * Real.sqrt e +
        (∑ y ∈ patternPairSet v ε x x' 1 e, θ y) * Real.sqrt e ≤
        (∑ y ∈ patternPairSet v ε x x' e 1, θ y) * e ^ s +
        (∑ y ∈ patternPairSet v ε x x' 1 e, θ y) * e ^ (1 - s) := by
      rw [← sum_theta_patternPairSet_eq hε x x' hθ_sum, ← mul_add, ← mul_add]
      have h2sqrt : Real.sqrt e + Real.sqrt e = 2 * Real.sqrt e := by ring
      rw [h2sqrt]
      exact mul_le_mul_of_nonneg_left hamgm (Finset.sum_nonneg fun y _ ↦ hθ0 y)
    rw [h11, h00, h10_lhs, h01_lhs, h10_rhs, h01_rhs]
    linarith

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    by_cases hpa : p a <;> simp [Finset.filter_insert, ha, hpa] <;> omega

private def bitCount (v : ℕ) (y : Fin (2 ^ v)) : ℕ :=
  (Finset.univ.filter fun x : Fin v ↦ y.1.testBit x.1 = true).card

private lemma bitCount_le (v : ℕ) (y : Fin (2 ^ v)) : bitCount v y ≤ v :=
  (Finset.card_filter_le _ _).trans (by simp)

private lemma card_filter_not_bit (v : ℕ) (y : Fin (2 ^ v)) :
    ((Finset.univ.filter fun x : Fin v ↦ ¬ y.1.testBit x.1 = true).card : ℝ) =
      (v : ℝ) - (bitCount v y : ℝ) := by
  have hsum_card := card_filter_add_not (Finset.univ : Finset (Fin v))
    (fun x : Fin v ↦ y.1.testBit x.1 = true)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum_card
  have hcast : ((bitCount v y +
      (Finset.univ.filter fun x : Fin v ↦ ¬ y.1.testBit x.1 = true).card : ℕ) : ℝ) = v := by
    exact_mod_cast hsum_card
  push_cast at hcast
  linarith

private lemma sum_ite_bit {v : ℕ} (y : Fin (2 ^ v)) (a b : ℝ) :
    ∑ x : Fin v, (if y.1.testBit x.1 = true then a else b) =
      (bitCount v y : ℝ) * a + ((v : ℝ) - (bitCount v y : ℝ)) * b := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun x : Fin v ↦ y.1.testBit x.1 = true)]
  have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin v ↦ y.1.testBit x.1 = true),
      (if y.1.testBit x.1 = true then a else b) = (bitCount v y : ℝ) * a := by
    have hcongr : ∀ x ∈ Finset.univ.filter (fun x : Fin v ↦ y.1.testBit x.1 = true),
        (if y.1.testBit x.1 = true then a else b) = a := fun x hx ↦ by
      have h := (Finset.mem_filter.mp hx).2; split_ifs; rfl
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    rfl
  have h2 : ∑ x ∈ Finset.univ.filter (fun x : Fin v ↦ ¬ y.1.testBit x.1 = true),
      (if y.1.testBit x.1 = true then a else b) = ((v : ℝ) - (bitCount v y : ℝ)) * b := by
    have hcongr : ∀ x ∈ Finset.univ.filter (fun x : Fin v ↦ ¬ y.1.testBit x.1 = true),
        (if y.1.testBit x.1 = true then a else b) = b := fun x hx ↦ by
      have h := (Finset.mem_filter.mp hx).2; split_ifs; rfl
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, card_filter_not_bit]
  rw [h1, h2]

private lemma sum_extremalPatternMat_col {v : ℕ} (hv : 1 ≤ v) (ε : ℝ) (y : Fin (2 ^ v)) :
    ∑ x : Fin v, extremalPatternMat v ε x y = (v : ℝ) * cputDenom v (bitCount v y) ε := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [extremalPatternMat_eq_ite]
  rw [sum_ite_bit y (Real.exp ε) 1, mul_one, cputDenom_def]
  field_simp [hv_ne]

private lemma sum_sqrt_extremalPatternMat_col (v : ℕ) (ε : ℝ) (y : Fin (2 ^ v)) :
    ∑ x : Fin v, Real.sqrt (extremalPatternMat v ε x y) =
      (bitCount v y : ℝ) * Real.exp (ε / 2) + ((v : ℝ) - (bitCount v y : ℝ)) := by
  have hsqrt_exp : Real.sqrt (Real.exp ε) = Real.exp (ε / 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos ε).le (Real.exp_pos (ε / 2)).le,
      ← Real.exp_add, add_halves]
  have hcongr : ∀ x : Fin v, Real.sqrt (extremalPatternMat v ε x y) =
      if y.1.testBit x.1 = true then Real.exp (ε / 2) else 1 := fun x ↦ by
    rw [extremalPatternMat_eq_ite]
    split_ifs
    · exact hsqrt_exp
    · exact Real.sqrt_one
  simp_rw [hcongr]
  rw [sum_ite_bit y (Real.exp (ε / 2)) 1, mul_one]

private lemma sum_offDiag_pair_eq {v : ℕ} (f : Fin v × Fin v → ℝ) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin v × Fin v ↦ p.1 ≠ p.2), f p) +
      (∑ x : Fin v, f (x, x)) = ∑ p : Fin v × Fin v, f p := by
  have himg : (Finset.univ.filter (fun p : Fin v × Fin v ↦ p.1 = p.2)) =
      Finset.univ.image (fun x : Fin v ↦ (x, x)) := by
    ext ⟨a, b⟩; simp [eq_comm]
  have hdiag : ∑ x : Fin v, f (x, x) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin v × Fin v ↦ p.1 = p.2), f p := by
    rw [himg, Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).1)]
  rw [hdiag, add_comm]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin v × Fin v)))
    (p := fun p : Fin v × Fin v ↦ p.1 = p.2) (f := f)
  have hnot_eq : (Finset.univ.filter fun p : Fin v × Fin v ↦ ¬ p.1 = p.2) =
      Finset.univ.filter (fun p : Fin v × Fin v ↦ p.1 ≠ p.2) := by
    ext p; simp [ne_eq]
  rwa [hnot_eq] at hsplit

private lemma sum_offDiag_sqrt_col {v : ℕ} (hv : 1 ≤ v) (ε : ℝ) (y : Fin (2 ^ v)) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin v × Fin v ↦ p.1 ≠ p.2),
        Real.sqrt (extremalPatternMat v ε p.1 y * extremalPatternMat v ε p.2 y) =
      ((bitCount v y : ℝ) * Real.exp (ε / 2) + ((v : ℝ) - (bitCount v y : ℝ))) ^ 2 -
        (v : ℝ) * cputDenom v (bitCount v y) ε := by
  have htot : ∑ p : Fin v × Fin v,
      Real.sqrt (extremalPatternMat v ε p.1 y * extremalPatternMat v ε p.2 y) =
      ((bitCount v y : ℝ) * Real.exp (ε / 2) + ((v : ℝ) - (bitCount v y : ℝ))) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hprod : ∑ x : Fin v, ∑ x' : Fin v,
        Real.sqrt (extremalPatternMat v ε x y * extremalPatternMat v ε x' y) =
        (∑ x : Fin v, Real.sqrt (extremalPatternMat v ε x y)) *
        (∑ x' : Fin v, Real.sqrt (extremalPatternMat v ε x' y)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x' _ ↦ Real.sqrt_mul (extremalPatternMat_pos v ε x y).le _
    rw [hprod, sum_sqrt_extremalPatternMat_col, sq]
  have hdiag : ∑ x : Fin v,
      Real.sqrt (extremalPatternMat v ε x y * extremalPatternMat v ε x y) =
      (v : ℝ) * cputDenom v (bitCount v y) ε := by
    rw [← sum_extremalPatternMat_col hv]
    exact Finset.sum_congr rfl fun x _ ↦ Real.sqrt_mul_self (extremalPatternMat_pos v ε x y).le
  have hsplit := sum_offDiag_pair_eq fun p : Fin v × Fin v ↦
    Real.sqrt (extremalPatternMat v ε p.1 y * extremalPatternMat v ε p.2 y)
  rw [htot, hdiag] at hsplit
  linarith

private lemma sum_offDiag_smoothedPointMass_eq {v : ℕ} (hv : 1 ≤ v) (η : ℝ) (x x' : Fin v) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin v × Fin v ↦ p.1 ≠ p.2),
        smoothedPointMass v η p.1 x * smoothedPointMass v η p.2 x' =
      if x = x' then ((1 - η ^ 2) * ((v : ℝ) - 1)) / (v : ℝ)
      else ((v : ℝ) + η ^ 2 - 1) / (v : ℝ) := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcol_sum : ∀ z : Fin v, ∑ h : Fin v, smoothedPointMass v η h z = 1 := fun z ↦ by
    simp only [smoothedPointMass_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hv_ne]
    ring
  have htot : ∑ p : Fin v × Fin v,
      smoothedPointMass v η p.1 x * smoothedPointMass v η p.2 x' = 1 := by
    rw [Fintype.sum_prod_type]
    have hfactor : ∑ h : Fin v, ∑ h' : Fin v,
        smoothedPointMass v η h x * smoothedPointMass v η h' x' =
        (∑ h : Fin v, smoothedPointMass v η h x) * (∑ h' : Fin v, smoothedPointMass v η h' x') := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun h _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hfactor, hcol_sum x, hcol_sum x', mul_one]
  have hsplit := sum_offDiag_pair_eq
    (fun p : Fin v × Fin v ↦ smoothedPointMass v η p.1 x * smoothedPointMass v η p.2 x')
  dsimp only at hsplit
  rw [htot] at hsplit
  split_ifs with hxx'
  · subst hxx'
    have hdiag : ∑ h : Fin v, smoothedPointMass v η h x * smoothedPointMass v η h x =
        η ^ 2 + (1 - η ^ 2) / (v : ℝ) := by
      have hexpand : ∀ h : Fin v,
          smoothedPointMass v η h x * smoothedPointMass v η h x =
            (if h = x then η ^ 2 + 2 * η * ((1 - η) / (v : ℝ)) else 0) +
            ((1 - η) / (v : ℝ)) ^ 2 := fun h ↦ by
        rw [smoothedPointMass_apply]
        split_ifs <;> ring
      simp only [hexpand, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hv_ne]
      ring
    rw [hdiag] at hsplit
    have hcalc : 1 - (η ^ 2 + (1 - η ^ 2) / (v : ℝ)) =
        ((1 - η ^ 2) * ((v : ℝ) - 1)) / (v : ℝ) := by
      field_simp [hv_ne]; ring
    linarith
  · have hdiag : ∑ h : Fin v, smoothedPointMass v η h x * smoothedPointMass v η h x' =
        (1 - η ^ 2) / (v : ℝ) := by
      have hexpand : ∀ h : Fin v,
          smoothedPointMass v η h x * smoothedPointMass v η h x' =
            (if h = x then η * ((1 - η) / (v : ℝ)) else 0) +
            (if h = x' then ((1 - η) / (v : ℝ)) * η else 0) +
            ((1 - η) / (v : ℝ)) ^ 2 := fun h ↦ by
        rw [smoothedPointMass_apply, smoothedPointMass_apply]
        split_ifs with hx hx'
        · exact absurd (hx.symm.trans hx') hxx'
        · ring
        · ring
        · ring
      simp only [hexpand, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hv_ne]
      ring
    rw [hdiag] at hsplit
    have hcalc : 1 - (1 - η ^ 2) / (v : ℝ) = ((v : ℝ) + η ^ 2 - 1) / (v : ℝ) := by
      field_simp [hv_ne]; ring
    linarith

private lemma sum_offDiag_pair_expectation {v : ℕ} (hv : 1 ≤ v) (η ε : ℝ)
    {θ : Fin (2 ^ v) → ℝ} (hθ_sum : ∀ x, ∑ y, extremalPatternMat v ε x y * θ y = 1) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin v × Fin v ↦ p.1 ≠ p.2),
        ∑ x : Fin v, ∑ x' : Fin v,
          smoothedPointMass v η p.1 x * smoothedPointMass v η p.2 x' *
            ∑ y, θ y * Real.sqrt (extremalPatternMat v ε x y * extremalPatternMat v ε x' y) =
      (1 - η ^ 2) * ((v : ℝ) - 1) +
        (((v : ℝ) + η ^ 2 - 1) / (v : ℝ)) *
          ∑ y, θ y * ∑ p ∈ Finset.univ.filter (fun p : Fin v × Fin v ↦ p.1 ≠ p.2),
            Real.sqrt (extremalPatternMat v ε p.1 y * extremalPatternMat v ε p.2 y) := by
  let offD := Finset.univ.filter (fun p : Fin v × Fin v ↦ p.1 ≠ p.2)
  have hcomm : ∑ p ∈ offD, ∑ x : Fin v, ∑ x' : Fin v,
        smoothedPointMass v η p.1 x * smoothedPointMass v η p.2 x' *
          ∑ y, θ y * Real.sqrt (extremalPatternMat v ε x y * extremalPatternMat v ε x' y) =
      ∑ q : Fin v × Fin v,
        (∑ p ∈ offD, smoothedPointMass v η p.1 q.1 * smoothedPointMass v η p.2 q.2) *
          ∑ y, θ y * Real.sqrt (extremalPatternMat v ε q.1 y * extremalPatternMat v ε q.2 y) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x' _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hcomm, ← sum_offDiag_pair_eq]
  have hdiag : ∑ x : Fin v,
      (∑ p ∈ offD, smoothedPointMass v η p.1 x * smoothedPointMass v η p.2 x) *
        ∑ y, θ y * Real.sqrt (extremalPatternMat v ε x y * extremalPatternMat v ε x y) =
      (1 - η ^ 2) * ((v : ℝ) - 1) := by
    have hcongr : ∀ x : Fin v,
        (∑ p ∈ offD, smoothedPointMass v η p.1 x * smoothedPointMass v η p.2 x) *
          (∑ y, θ y * Real.sqrt (extremalPatternMat v ε x y * extremalPatternMat v ε x y)) =
        ((1 - η ^ 2) * ((v : ℝ) - 1)) / (v : ℝ) := fun x ↦ by
      rw [sum_offDiag_smoothedPointMass_eq hv η x x]
      simp only [↓reduceIte]
      have hsum1 : ∑ y, θ y * Real.sqrt (extremalPatternMat v ε x y * extremalPatternMat v ε x y) =
          1 := by
        calc ∑ y, θ y * Real.sqrt (extremalPatternMat v ε x y * extremalPatternMat v ε x y)
            = ∑ y, extremalPatternMat v ε x y * θ y := Finset.sum_congr rfl fun y _ ↦ by
              rw [Real.sqrt_mul_self (extremalPatternMat_pos v ε x y).le, mul_comm]
          _ = 1 := hθ_sum x
      rw [hsum1, mul_one]
    simp_rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hv_ne]
  have hoff : ∑ q ∈ offD,
      (∑ p ∈ offD, smoothedPointMass v η p.1 q.1 * smoothedPointMass v η p.2 q.2) *
        (∑ y, θ y * Real.sqrt (extremalPatternMat v ε q.1 y * extremalPatternMat v ε q.2 y)) =
      (((v : ℝ) + η ^ 2 - 1) / (v : ℝ)) *
        ∑ y, θ y * ∑ q ∈ offD,
          Real.sqrt (extremalPatternMat v ε q.1 y * extremalPatternMat v ε q.2 y) := by
    have hcongr : ∀ q ∈ offD,
        (∑ p ∈ offD, smoothedPointMass v η p.1 q.1 * smoothedPointMass v η p.2 q.2) *
          (∑ y, θ y * Real.sqrt (extremalPatternMat v ε q.1 y * extremalPatternMat v ε q.2 y)) =
        (((v : ℝ) + η ^ 2 - 1) / (v : ℝ)) *
          (∑ y, θ y * Real.sqrt (extremalPatternMat v ε q.1 y * extremalPatternMat v ε q.2 y)) :=
      fun q hq ↦ by
        rw [sum_offDiag_smoothedPointMass_eq hv η q.1 q.2]
        split_ifs with h
        · exact absurd h (Finset.mem_filter.mp hq).2
        · rfl
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hoff, hdiag, add_comm]

private lemma fiber_weight_sum_one {v : ℕ} (hv : 1 ≤ v) (ε : ℝ)
    {θ : Fin (2 ^ v) → ℝ} (hθ_sum : ∀ x, ∑ y, extremalPatternMat v ε x y * θ y = 1) :
    ∑ k ∈ Finset.range (v + 1),
      cputDenom v k ε * (∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ v) ↦ bitCount v y = k), θ y) =
      1 := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmaps : ∀ y ∈ (Finset.univ : Finset (Fin (2 ^ v))), bitCount v y ∈ Finset.range (v + 1) :=
    fun y _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (bitCount_le v y))
  have hv_mul : (v : ℝ) * ∑ k ∈ Finset.range (v + 1),
      cputDenom v k ε *
        (∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ v) ↦ bitCount v y = k), θ y) = (v : ℝ) := by
    rw [Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range (v + 1),
        (v : ℝ) * (cputDenom v k ε *
          (∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ v) ↦ bitCount v y = k), θ y)) =
        ∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ v) ↦ bitCount v y = k),
          θ y * ∑ x : Fin v, extremalPatternMat v ε x y := fun k _ ↦ by
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [sum_extremalPatternMat_col hv ε y, (Finset.mem_filter.mp hy).2, mul_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_fiberwise_of_maps_to hmaps]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrow : ∀ x : Fin v,
        ∑ y : Fin (2 ^ v), θ y * extremalPatternMat v ε x y = 1 := fun x ↦ by
      simp_rw [mul_comm (θ _)]; exact hθ_sum x
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact mul_left_cancel₀ hv_ne (hv_mul.trans (mul_one _).symm)

private lemma cput_symm_poly_ident (v k : ℕ) (ε : ℝ) :
    ((k : ℝ) * Real.exp (ε / 2) + ((v : ℝ) - k)) ^ 2 -
        ((k : ℝ) * Real.exp ε + ((v : ℝ) - k)) =
      ((v : ℝ) - 1) * ((k : ℝ) * Real.exp ε + ((v : ℝ) - k)) -
        (k : ℝ) * ((v : ℝ) - k) * (Real.exp (ε / 2) - 1) ^ 2 := by
  have hexp : Real.exp ε = Real.exp (ε / 2) ^ 2 := by rw [sq, ← Real.exp_add, add_halves]
  rw [hexp]; ring

private lemma cput_symm_inner_pos {v k : ℕ} (hv : 2 ≤ v) (hk : k ≤ v) {η ε : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) :
    0 < 1 - (((v : ℝ) + η ^ 2 - 1) * (Real.exp (ε / 2) - 1) ^ 2 /
      ((v : ℝ) ^ 2 * ((v : ℝ) - 1))) * (((k : ℝ) * ((v : ℝ) - k)) / cputDenom v k ε) := by
  have hv1 : 1 ≤ v := by omega
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv1
  have hv_sub_pos : (0 : ℝ) < (v : ℝ) - 1 := by
    have : (2 : ℝ) ≤ v := by exact_mod_cast hv
    linarith
  have hf_pos : 0 < cputDenom v k ε := cputDenom_pos hv1 hk ε
  have hv_f : (v : ℝ) * cputDenom v k ε = (k : ℝ) * Real.exp ε + ((v : ℝ) - k) := by
    rw [cputDenom_def]; field_simp [hv_pos.ne']
  have hpoly : ((k : ℝ) * Real.exp (ε / 2) + ((v : ℝ) - k)) ^ 2 -
      ((k : ℝ) * Real.exp ε + ((v : ℝ) - k)) =
      (k : ℝ) * ((k : ℝ) - 1) * Real.exp ε +
        2 * (k : ℝ) * ((v : ℝ) - k) * Real.exp (ε / 2) +
        ((v : ℝ) - k) * ((v : ℝ) - k - 1) := by
    have hexp : Real.exp ε = Real.exp (ε / 2) ^ 2 := by rw [sq, ← Real.exp_add, add_halves]
    rw [hexp]; ring
  have hquad_pos : 0 < ((k : ℝ) * Real.exp (ε / 2) + ((v : ℝ) - k)) ^ 2 -
      ((k : ℝ) * Real.exp ε + ((v : ℝ) - k)) := by
    rw [hpoly]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add]
      have : (2 : ℝ) ≤ v := by exact_mod_cast hv
      nlinarith
    · rcases hk.eq_or_lt with rfl | hk_lt
      · simp only [sub_self, mul_zero, zero_mul, add_zero]
        have : (2 : ℝ) ≤ k := by exact_mod_cast hv
        have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
        nlinarith
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
        have hvk1 : (1 : ℝ) ≤ (v : ℝ) - k := by
          have : (k + 1 : ℝ) ≤ v := by exact_mod_cast hk_lt
          linarith
        have h1 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * Real.exp ε :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hk1)) (Real.exp_pos ε).le
        have h2 : 0 < 2 * (k : ℝ) * ((v : ℝ) - k) * Real.exp (ε / 2) := by
          have hk_p : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
          have hvk_p : 0 < (v : ℝ) - k := by linarith
          positivity
        have h3 : 0 ≤ ((v : ℝ) - k) * ((v : ℝ) - k - 1) := mul_nonneg (by linarith) (by linarith)
        linarith
  have hident : 1 - (((v : ℝ) + η ^ 2 - 1) * (Real.exp (ε / 2) - 1) ^ 2 /
        ((v : ℝ) ^ 2 * ((v : ℝ) - 1))) * (((k : ℝ) * ((v : ℝ) - k)) / cputDenom v k ε) =
      (1 - η ^ 2) / (v : ℝ) +
        (((v : ℝ) + η ^ 2 - 1) / ((v : ℝ) ^ 2 * ((v : ℝ) - 1))) *
          ((((k : ℝ) * Real.exp (ε / 2) + ((v : ℝ) - k)) ^ 2 -
            ((k : ℝ) * Real.exp ε + ((v : ℝ) - k))) / cputDenom v k ε) := by
    rw [cput_symm_poly_ident, ← hv_f]
    field_simp [hv_pos.ne', hv_sub_pos.ne', hf_pos.ne']
    ring
  rw [hident]
  have hterm1 : 0 ≤ (1 - η ^ 2) / (v : ℝ) := div_nonneg (by nlinarith) hv_pos.le
  have hnum_pos : 0 < (v : ℝ) + η ^ 2 - 1 := by
    have : (2 : ℝ) ≤ v := by exact_mod_cast hv
    have : 0 < η ^ 2 := sq_pos_of_pos hη0
    linarith
  have hterm2 : 0 < (((v : ℝ) + η ^ 2 - 1) / ((v : ℝ) ^ 2 * ((v : ℝ) - 1))) *
      ((((k : ℝ) * Real.exp (ε / 2) + ((v : ℝ) - k)) ^ 2 -
        ((k : ℝ) * Real.exp ε + ((v : ℝ) - k))) / cputDenom v k ε) :=
    mul_pos (div_pos hnum_pos (mul_pos (sq_pos_of_pos hv_pos) hv_sub_pos))
      (div_pos hquad_pos hf_pos)
  linarith

/-- Converse bound for extremal mechanisms in symmetric testing: for `2 ≤ v`, `0 < η ≤ 1`,
`0 < ε`, and any extremal `ε`-LDP mechanism `q`, `S^η(q) ≤ \overline{S^η_C}(v, ε)`. -/
theorem classicalSymmUtility_extremal_le {v : ℕ} (hv : 2 ≤ v) {η ε : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1) (hε : 0 < ε) {q : Matrix (Fin v) (Fin (2 ^ v)) ℝ}
    (hq : IsExtremalLDP v ε q) :
    classicalSymmUtility v η q ≤ classicalSymmUpperBound v η ε := by
  have hv1 : 1 ≤ v := by omega
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv1
  have hv_sub_pos : (0 : ℝ) < (v : ℝ) - 1 := by
    have : (2 : ℝ) ≤ v := by exact_mod_cast hv
    linarith
  obtain ⟨θ, hθ0, hqθ, hθ_sum⟩ := hq.2
  let M : ℝ := (Finset.range (v + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos v)⟩
    fun k ↦ ((k : ℝ) * ((v : ℝ) - k)) / cputDenom v k ε
  let B : ℝ := 1 - (((v : ℝ) + η ^ 2 - 1) * (Real.exp (ε / 2) - 1) ^ 2 /
    ((v : ℝ) ^ 2 * ((v : ℝ) - 1))) * M
  have hB_pos : 0 < B := by
    obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := Finset.exists_mem_eq_sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos v)⟩
      (fun k ↦ ((k : ℝ) * ((v : ℝ) - k)) / cputDenom v k ε)
    have hk₀_le : k₀ ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀_mem)
    dsimp only [B, M]
    rw [hk₀_eq]
    exact cput_symm_inner_pos hv hk₀_le hη0 hη1
  have hsum_y_lb : (v : ℝ) * ((v : ℝ) - 1) - M * (Real.exp (ε / 2) - 1) ^ 2 ≤
      ∑ y : Fin (2 ^ v), θ y *
        ∑ p ∈ Finset.univ.filter (fun p : Fin v × Fin v ↦ p.1 ≠ p.2),
          Real.sqrt (extremalPatternMat v ε p.1 y * extremalPatternMat v ε p.2 y) := by
    have hmaps : ∀ y ∈ (Finset.univ : Finset (Fin (2 ^ v))), bitCount v y ∈ Finset.range (v + 1) :=
      fun y _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (bitCount_le v y))
    have hfib : ∑ y : Fin (2 ^ v), θ y *
          ∑ p ∈ Finset.univ.filter (fun p : Fin v × Fin v ↦ p.1 ≠ p.2),
            Real.sqrt (extremalPatternMat v ε p.1 y * extremalPatternMat v ε p.2 y) =
        ∑ k ∈ Finset.range (v + 1),
          (cputDenom v k ε *
            (∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ v) ↦ bitCount v y = k), θ y)) *
          ((((k : ℝ) * Real.exp (ε / 2) + ((v : ℝ) - k)) ^ 2 -
            ((k : ℝ) * Real.exp ε + ((v : ℝ) - k))) / cputDenom v k ε) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun k hk_mem ↦ ?_
      have hk_le : k ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
      have hf_ne : cputDenom v k ε ≠ 0 := (cputDenom_pos hv1 hk_le ε).ne'
      have hcongr : ∀ y ∈ Finset.univ.filter (fun y : Fin (2 ^ v) ↦ bitCount v y = k),
          θ y * ∑ p ∈ Finset.univ.filter (fun p : Fin v × Fin v ↦ p.1 ≠ p.2),
            Real.sqrt (extremalPatternMat v ε p.1 y * extremalPatternMat v ε p.2 y) =
          θ y * (((k : ℝ) * Real.exp (ε / 2) + ((v : ℝ) - k)) ^ 2 -
            ((k : ℝ) * Real.exp ε + ((v : ℝ) - k))) := fun y hy ↦ by
        rw [sum_offDiag_sqrt_col hv1 ε y, (Finset.mem_filter.mp hy).2, cputDenom_def]
        congr 1; field_simp [hv_pos.ne']
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
      field_simp [hf_ne]
    rw [hfib]
    have hw_sum := fiber_weight_sum_one hv1 ε hθ_sum
    calc (v : ℝ) * ((v : ℝ) - 1) - M * (Real.exp (ε / 2) - 1) ^ 2
        = ∑ k ∈ Finset.range (v + 1),
            (cputDenom v k ε *
              (∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ v) ↦ bitCount v y = k), θ y)) *
            ((v : ℝ) * ((v : ℝ) - 1) - M * (Real.exp (ε / 2) - 1) ^ 2) := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
      _ ≤ ∑ k ∈ Finset.range (v + 1),
            (cputDenom v k ε *
              (∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ v) ↦ bitCount v y = k), θ y)) *
            ((((k : ℝ) * Real.exp (ε / 2) + ((v : ℝ) - k)) ^ 2 -
              ((k : ℝ) * Real.exp ε + ((v : ℝ) - k))) / cputDenom v k ε) := by
          refine Finset.sum_le_sum fun k hk_mem ↦ ?_
          have hk_le : k ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
          have hf_pos : 0 < cputDenom v k ε := cputDenom_pos hv1 hk_le ε
          have hw_nn : 0 ≤ cputDenom v k ε *
              (∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ v) ↦ bitCount v y = k), θ y) :=
            mul_nonneg hf_pos.le (Finset.sum_nonneg fun y _ ↦ hθ0 y)
          refine mul_le_mul_of_nonneg_left ?_ hw_nn
          have hk_le_M : ((k : ℝ) * ((v : ℝ) - k)) / cputDenom v k ε ≤ M :=
            Finset.le_sup' (fun j : ℕ ↦ ((j : ℝ) * ((v : ℝ) - j)) / cputDenom v j ε) hk_mem
          have hquot : (((k : ℝ) * Real.exp (ε / 2) + ((v : ℝ) - k)) ^ 2 -
              ((k : ℝ) * Real.exp ε + ((v : ℝ) - k))) / cputDenom v k ε =
              (v : ℝ) * ((v : ℝ) - 1) -
                (((k : ℝ) * ((v : ℝ) - k)) / cputDenom v k ε) * (Real.exp (ε / 2) - 1) ^ 2 := by
            rw [cput_symm_poly_ident]
            have hv_f : (v : ℝ) * cputDenom v k ε = (k : ℝ) * Real.exp ε + ((v : ℝ) - k) := by
              rw [cputDenom_def]; field_simp [hv_pos.ne']
            rw [← hv_f]; field_simp [hf_pos.ne']
          rw [hquot]
          nlinarith [sq_nonneg (Real.exp (ε / 2) - 1)]
  let offD := Finset.univ.filter (fun p : Fin v × Fin v ↦ p.1 ≠ p.2)
  let J : Fin v × Fin v → ℝ := fun p ↦
    ∑ x : Fin v, ∑ x' : Fin v,
      smoothedPointMass v η p.1 x * smoothedPointMass v η p.2 x' *
        ∑ y, θ y * Real.sqrt (extremalPatternMat v ε x y * extremalPatternMat v ε x' y)
  have hoff_ne : offD.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [offD, Fin.ext_iff]⟩
  obtain ⟨p_star, hp_star_mem, hp_star_max⟩ := Finset.exists_mem_eq_sup' hoff_ne J
  have hoff_card : (offD.card : ℝ) = (v : ℝ) * ((v : ℝ) - 1) := by
    have hsplit := card_filter_add_not (Finset.univ : Finset (Fin v × Fin v))
      (fun p : Fin v × Fin v ↦ p.1 = p.2)
    have hdiag_card : (Finset.univ.filter fun p : Fin v × Fin v ↦ p.1 = p.2).card = v := by
      have himg : (Finset.univ.filter fun p : Fin v × Fin v ↦ p.1 = p.2) =
          Finset.univ.image (fun x : Fin v ↦ (x, x)) := by ext ⟨a, b⟩; simp [eq_comm]
      rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have hnot_eq : (Finset.univ.filter fun p : Fin v × Fin v ↦ ¬ p.1 = p.2) = offD := by
      ext p; simp [offD, ne_eq]
    rw [hnot_eq, hdiag_card, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsplit
    have hcast : ((v + offD.card : ℕ) : ℝ) = ((v * v : ℕ) : ℝ) := by exact_mod_cast hsplit
    push_cast at hcast; linarith
  have hB_le_J : B ≤ J p_star := by
    have hsum_J : ∑ p ∈ offD, J p ≤ ((v : ℝ) * ((v : ℝ) - 1)) * J p_star := by
      rw [← hoff_card, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun p hp ↦ by rw [← hp_star_max]; exact Finset.le_sup' J hp
    have hnum_nn : 0 ≤ ((v : ℝ) + η ^ 2 - 1) / (v : ℝ) := by
      have : (2 : ℝ) ≤ v := by exact_mod_cast hv
      exact div_nonneg (by nlinarith [sq_nonneg η]) hv_pos.le
    have havg := sum_offDiag_pair_expectation hv1 η ε hθ_sum
    have hprod_le : ((v : ℝ) * ((v : ℝ) - 1)) * B ≤ ∑ p ∈ offD, J p := by
      change ((v : ℝ) * ((v : ℝ) - 1)) * B ≤
        ∑ p ∈ offD, ∑ x : Fin v, ∑ x' : Fin v,
          smoothedPointMass v η p.1 x * smoothedPointMass v η p.2 x' *
            ∑ y, θ y * Real.sqrt (extremalPatternMat v ε x y * extremalPatternMat v ε x' y)
      rw [havg]
      have hmul_lb := mul_le_mul_of_nonneg_left hsum_y_lb hnum_nn
      have hident_B : ((v : ℝ) * ((v : ℝ) - 1)) * B =
          (1 - η ^ 2) * ((v : ℝ) - 1) +
            (((v : ℝ) + η ^ 2 - 1) / (v : ℝ)) *
              ((v : ℝ) * ((v : ℝ) - 1) - M * (Real.exp (ε / 2) - 1) ^ 2) := by
        dsimp only [B]; field_simp [hv_pos.ne', hv_sub_pos.ne']; ring
      linarith
    exact le_of_mul_le_mul_left (hprod_le.trans hsum_J) (mul_pos hv_pos hv_sub_pos)
  let I : ℝ := sInf ((fun s : ℝ ↦ ∑ y,
    classicalOutput (smoothedPointMass v η p_star.1) q y ^ s *
      classicalOutput (smoothedPointMass v η p_star.2) q y ^ (1 - s)) '' Icc 0 1)
  have hJ_le_I : J p_star ≤ I := by
    refine le_csInf ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    calc J p_star
        ≤ ∑ x : Fin v, ∑ x' : Fin v,
            smoothedPointMass v η p_star.1 x * smoothedPointMass v η p_star.2 x' *
              ∑ y, q x y ^ s * q x' y ^ (1 - s) := by
          refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun x' _ ↦
            mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (smoothedPointMass_nonneg hv1 hη0.le hη1 p_star.1 x)
                (smoothedPointMass_nonneg hv1 hη0.le hη1 p_star.2 x'))
          simp_rw [hqθ]; exact sum_sqrt_extremal_le_rpow hε hθ0 hθ_sum x x' hs.1 hs.2
      _ ≤ ∑ y, classicalOutput (smoothedPointMass v η p_star.1) q y ^ s *
            classicalOutput (smoothedPointMass v η p_star.2) q y ^ (1 - s) :=
          sum_xx_chernoff_le_classicalOutput
            (smoothedPointMass_nonneg hv1 hη0.le hη1 p_star.1)
            (sum_smoothedPointMass hv1 η p_star.1)
            (smoothedPointMass_nonneg hv1 hη0.le hη1 p_star.2)
            (sum_smoothedPointMass hv1 η p_star.2) hq.1.1 hs.1 hs.2
  rw [classicalSymmUtility_def, classicalSymmUpperBound_def]
  refine (csInf_le (classicalSymmUtility_bddBelow hv1 hη0.le hη1 hq.1)
    ⟨p_star, (Finset.mem_filter.mp hp_star_mem).2, rfl⟩).trans ?_
  dsimp only
  rw [classicalChernoff_def]
  exact neg_le_neg (Real.log_le_log hB_pos (hB_le_J.trans hJ_le_I))

/-- Converse bound for the classical symmetric privacy-utility trade-off: for `2 ≤ v`,
`0 < η ≤ 1`, and `0 < ε`, `S^η_C(v, ε) ≤ \overline{S^η_C}(v, ε)`. -/
theorem classicalSymmPUT_le_upperBound {v : ℕ} (hv : 2 ≤ v) {η ε : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1) (hε : 0 < ε) :
    classicalSymmPUT v η ε ≤ classicalSymmUpperBound v η ε := by
  rw [classicalSymmPUT_def]
  refine csSup_le (classicalSymmPUT_nonempty_bddAbove hv hη0.le hη1 hε.le).1 ?_
  rintro _ ⟨b, hb, q, hq, rfl⟩
  obtain ⟨q_star, Φ, hq_star, hΦ, rfl⟩ :=
    exists_extremalLDP_factorization (by omega : 1 ≤ v) (by omega : 1 ≤ b) hε.le hq
  exact (classicalSymmUtility_mul_le_of_isLDP (by omega : 1 ≤ v) hη0.le hη1
    (hq_star.isLDP hε.le) hΦ).trans (classicalSymmUtility_extremal_le hv hη0 hη1 hε hq_star)

/-- Converse bound for extremal mechanisms in asymmetric testing: for `2 ≤ v`, `0 < η ≤ 1`,
and any extremal `ε`-LDP mechanism `q`,
`A^η(q) ≤ max_{k ∈ [0:v]} F(v, k, η, ε) / (v f(v, k, ε))`. -/
theorem classicalAsymmUtility_extremal_le {v : ℕ} (hv : 2 ≤ v) {η ε : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1) {q : Matrix (Fin v) (Fin (2 ^ v)) ℝ} (hq : IsExtremalLDP v ε q) :
    classicalAsymmUtility v η q ≤ classicalAsymmFormula v η ε := by
  have hv1 : 1 ≤ v := by omega
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv1
  obtain ⟨θ, hθ0, hqθ, hθ_sum⟩ := hq.2
  have hutil_avg : classicalAsymmUtility v η q ≤
      (1 / (v : ℝ)) * ∑ h : Fin v,
        classicalRelEnt (classicalOutput (smoothedPointMass v η h) q)
          (classicalOutput (uniformDist v) q) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hv_pos, mul_comm]
    calc (v : ℝ) * classicalAsymmUtility v η q
        = ∑ _h : Fin v, classicalAsymmUtility v η q := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ h : Fin v, classicalRelEnt (classicalOutput (smoothedPointMass v η h) q)
            (classicalOutput (uniformDist v) q) :=
          Finset.sum_le_sum fun h _ ↦ by
            rw [classicalAsymmUtility_def]
            exact csInf_le (classicalAsymmUtility_bddBelow hv1 hη0.le hη1 hq.1)
              ⟨h, Set.mem_univ h, rfl⟩
  have hy_eval : ∀ y : Fin (2 ^ v),
      ∑ h : Fin v,
        classicalOutput (smoothedPointMass v η h) q y *
          Real.log (classicalOutput (smoothedPointMass v η h) q y /
            classicalOutput (uniformDist v) q y) =
      cputNum v (bitCount v y) η ε * θ y := fun y ↦ by
    let k := bitCount v y
    have hk_le : k ≤ v := bitCount_le v y
    have hf_pos : 0 < cputDenom v k ε := cputDenom_pos hv1 hk_le ε
    have hd1_pos : 0 < cputDelta1 v k η ε := cputDelta1_pos hv1 hk_le hη0 hη1 ε
    have hd2_pos : 0 < cputDelta2 v k η ε := cputDelta2_pos hv1 hk_le hη0 hη1 ε
    have hq0_y : classicalOutput (uniformDist v) q y = θ y * cputDenom v k ε := by
      rw [classicalOutput_apply]
      have hcongr : ∀ x : Fin v, uniformDist v x * q x y =
          (θ y / (v : ℝ)) * extremalPatternMat v ε x y := fun x ↦ by
        rw [uniformDist_apply, hqθ x y]; ring
      simp_rw [hcongr, ← Finset.mul_sum, sum_extremalPatternMat_col hv1 ε y]
      dsimp only [k]; field_simp [hv_pos.ne']
    have hqh_y : ∀ h : Fin v, classicalOutput (smoothedPointMass v η h) q y =
        θ y * (if y.1.testBit h.1 = true then cputDelta1 v k η ε else cputDelta2 v k η ε) :=
      fun h ↦ by
        rw [classicalOutput_smoothedPointMass, hqθ h y, hq0_y, extremalPatternMat_eq_ite]
        split_ifs
        · rw [cputDelta1_def]; ring
        · rw [cputDelta2_def]; ring
    rcases (hθ0 y).eq_or_lt with hθy0 | hθy_pos
    · have hzero : ∀ h : Fin v,
          classicalOutput (smoothedPointMass v η h) q y *
            Real.log (classicalOutput (smoothedPointMass v η h) q y /
              classicalOutput (uniformDist v) q y) = 0 := fun h ↦ by
        rw [hqh_y h, ← hθy0, zero_mul, zero_mul]
      rw [Finset.sum_eq_zero fun h _ ↦ hzero h, ← hθy0, mul_zero]
    · have hcongr : ∀ h : Fin v,
          classicalOutput (smoothedPointMass v η h) q y *
            Real.log (classicalOutput (smoothedPointMass v η h) q y /
              classicalOutput (uniformDist v) q y) =
          if y.1.testBit h.1 = true then
            θ y * (cputDelta1 v k η ε * Real.log (cputDelta1 v k η ε) -
              cputDelta1 v k η ε * Real.log (cputDenom v k ε))
          else
            θ y * (cputDelta2 v k η ε * Real.log (cputDelta2 v k η ε) -
              cputDelta2 v k η ε * Real.log (cputDenom v k ε)) := fun h ↦ by
        rw [hqh_y h, hq0_y]
        split_ifs
        · rw [mul_div_mul_left _ _ hθy_pos.ne', Real.log_div hd1_pos.ne' hf_pos.ne']; ring
        · rw [mul_div_mul_left _ _ hθy_pos.ne', Real.log_div hd2_pos.ne' hf_pos.ne']; ring
      simp_rw [hcongr]
      rw [sum_ite_bit y]
      have hlin_comb : (k : ℝ) * cputDelta1 v k η ε + ((v : ℝ) - k) * cputDelta2 v k η ε =
          (v : ℝ) * cputDenom v k ε := by
        rw [cputDelta1_def, cputDelta2_def]
        have hv_f : (v : ℝ) * cputDenom v k ε = (k : ℝ) * Real.exp ε + ((v : ℝ) - k) := by
          rw [cputDenom_def]; field_simp [hv_pos.ne']
        calc (k : ℝ) * (η * Real.exp ε + (1 - η) * cputDenom v k ε) +
              ((v : ℝ) - k) * (η + (1 - η) * cputDenom v k ε)
            = η * ((k : ℝ) * Real.exp ε + ((v : ℝ) - k)) +
                (1 - η) * ((v : ℝ) * cputDenom v k ε) := by ring
          _ = (v : ℝ) * cputDenom v k ε := by rw [hv_f]; ring
      rw [cputNum_def, ← mul_assoc (v : ℝ), ← hlin_comb]
      dsimp only [k]
      ring
  have hmaps : ∀ y ∈ (Finset.univ : Finset (Fin (2 ^ v))), bitCount v y ∈ Finset.range (v + 1) :=
    fun y _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (bitCount_le v y))
  have hw_sum := fiber_weight_sum_one hv1 ε hθ_sum
  calc classicalAsymmUtility v η q
      ≤ (1 / (v : ℝ)) * ∑ h : Fin v,
          classicalRelEnt (classicalOutput (smoothedPointMass v η h) q)
            (classicalOutput (uniformDist v) q) := hutil_avg
    _ = (1 / (v : ℝ)) * ∑ y : Fin (2 ^ v), cputNum v (bitCount v y) η ε * θ y := by
          congr 1; simp_rw [classicalRelEnt_def]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ ↦ hy_eval y
    _ = ∑ k ∈ Finset.range (v + 1),
          (cputDenom v k ε *
            (∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ v) ↦ bitCount v y = k), θ y)) *
          (cputNum v k η ε / ((v : ℝ) * cputDenom v k ε)) := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk_mem ↦ ?_
          have hk_le : k ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
          have hf_ne : cputDenom v k ε ≠ 0 := (cputDenom_pos hv1 hk_le ε).ne'
          have hcongr : ∀ y ∈ Finset.univ.filter (fun y : Fin (2 ^ v) ↦ bitCount v y = k),
              cputNum v (bitCount v y) η ε * θ y = cputNum v k η ε * θ y := fun y hy ↦ by
            rw [(Finset.mem_filter.mp hy).2]
          rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
          field_simp [hv_pos.ne', hf_ne]
    _ ≤ ∑ k ∈ Finset.range (v + 1),
          (cputDenom v k ε *
            (∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ v) ↦ bitCount v y = k), θ y)) *
          classicalAsymmFormula v η ε := by
          refine Finset.sum_le_sum fun k hk_mem ↦ ?_
          have hk_le : k ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
          have hw_nn : 0 ≤ cputDenom v k ε *
              (∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ v) ↦ bitCount v y = k), θ y) :=
            mul_nonneg (cputDenom_pos hv1 hk_le ε).le (Finset.sum_nonneg fun y _ ↦ hθ0 y)
          refine mul_le_mul_of_nonneg_left ?_ hw_nn
          rw [classicalAsymmFormula_def]
          exact Finset.le_sup' (fun j : ℕ ↦ cputNum v j η ε / ((v : ℝ) * cputDenom v j ε)) hk_mem
    _ = classicalAsymmFormula v η ε := by
          rw [← Finset.sum_mul, hw_sum, one_mul]

/-- Converse bound for the classical asymmetric privacy-utility trade-off: for `2 ≤ v`,
`0 < η ≤ 1`, and `0 < ε`,
`A^η_C(v, ε) ≤ max_{k ∈ [0:v]} F(v, k, η, ε) / (v f(v, k, ε))`. -/
theorem classicalAsymmPUT_le_formula {v : ℕ} (hv : 2 ≤ v) {η ε : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1) (hε : 0 < ε) :
    classicalAsymmPUT v η ε ≤ classicalAsymmFormula v η ε := by
  rw [classicalAsymmPUT_def]
  refine csSup_le (classicalAsymmPUT_nonempty_bddAbove (by omega : 1 ≤ v) hη0.le hη1 hε.le).1 ?_
  rintro _ ⟨b, hb, q, hq, rfl⟩
  obtain ⟨q_star, Φ, hq_star, hΦ, rfl⟩ :=
    exists_extremalLDP_factorization (by omega : 1 ≤ v) (by omega : 1 ≤ b) hε.le hq
  exact (classicalAsymmUtility_mul_le_of_isLDP (by omega : 1 ≤ v) hη0.le hη1
    (hq_star.isLDP hε.le) hΦ).trans (classicalAsymmUtility_extremal_le hv hη0 hη1 hq_star)

end ClassicalPUTConverse

end Papers.arxiv_2501_10152
