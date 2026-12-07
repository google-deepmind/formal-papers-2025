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

public import Papers.arxiv_2501_10152.ProblemFormulation

/-!
# Classical Converse: Post-Processing DPI and Extremal LDP Mechanisms

Data-processing inequalities for classical hypothesis-testing utilities, binary-pattern extremal
`ε`-LDP mechanisms, and convex decomposition and post-processing factorization of arbitrary `ε`-LDP
mechanisms through extremal mechanisms, corresponding to Section VI.1 and Section VIII.4 of Nam,
Park, Lee, and Bae (`arXiv:2501.10152v4`).

## Main declarations

- `Papers.arxiv_2501_10152.SatisfiesClassicalDPI`,
  `Papers.arxiv_2501_10152.classicalSymmUtility_mul_le_of_isLDP`,
  `Papers.arxiv_2501_10152.classicalAsymmUtility_mul_le_of_isLDP`:
  data-processing inequality predicate and post-processing monotonicity of symmetric and asymmetric
  classical utilities.
- `Papers.arxiv_2501_10152.binMat`, `Papers.arxiv_2501_10152.extremalPatternMat`,
  `Papers.arxiv_2501_10152.IsExtremalLDP`, `Papers.arxiv_2501_10152.IsExtremalLDP.isLDP`:
  binary-column pattern matrix `S^{(v)}` and extremal `ε`-LDP mechanisms.
- `Papers.arxiv_2501_10152.exists_convex_comb_extremalPatternMat`,
  `Papers.arxiv_2501_10152.exists_extremalLDP_factorization`:
  convex representation of `[1, e^ε]^v` vectors and post-processing factorization `q = q^* Φ` of any
  `ε`-LDP mechanism through an extremal `ε`-LDP mechanism.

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

/-! ### Section 1: Data-Processing Inequality for Classical Utilities -/

section ClassicalDPI

/-- A real-valued functional `U` on classical mechanisms satisfies the data-processing inequality
(DPI) if `U(q Φ) ≤ U(q)` for all row-stochastic matrices `q` and `Φ` of compatible dimensions. -/
def SatisfiesClassicalDPI (v : ℕ) (U : ∀ {b : ℕ}, Matrix (Fin v) (Fin b) ℝ → ℝ) : Prop :=
  ∀ {b c : ℕ} (q : Matrix (Fin v) (Fin b) ℝ) (Φ : Matrix (Fin b) (Fin c) ℝ),
    IsRowStochastic q → IsRowStochastic Φ → U (q * Φ) ≤ U q

/-- Definitional unfolding of `SatisfiesClassicalDPI`. -/
theorem satisfiesClassicalDPI_def (v : ℕ) (U : ∀ {b : ℕ}, Matrix (Fin v) (Fin b) ℝ → ℝ) :
    SatisfiesClassicalDPI v U =
      (∀ {b c : ℕ} (q : Matrix (Fin v) (Fin b) ℝ) (Φ : Matrix (Fin b) (Fin c) ℝ),
        IsRowStochastic q → IsRowStochastic Φ → U (q * Φ) ≤ U q) := rfl

/-- Characterization of `SatisfiesClassicalDPI`. -/
@[simp, grind =]
theorem satisfiesClassicalDPI_iff (v : ℕ) (U : ∀ {b : ℕ}, Matrix (Fin v) (Fin b) ℝ → ℝ) :
    SatisfiesClassicalDPI v U ↔
      ∀ {b c : ℕ} (q : Matrix (Fin v) (Fin b) ℝ) (Φ : Matrix (Fin b) (Fin c) ℝ),
        IsRowStochastic q → IsRowStochastic Φ → U (q * Φ) ≤ U q := Iff.rfl

private lemma isRowStochastic_mul {v b c : ℕ} {q : Matrix (Fin v) (Fin b) ℝ}
    {Φ : Matrix (Fin b) (Fin c) ℝ} (hq : IsRowStochastic q) (hΦ : IsRowStochastic Φ) :
    IsRowStochastic (q * Φ) := by
  refine ⟨fun x z ↦ ?_, fun x ↦ ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (hq.1 x y) (hΦ.1 y z)
  · simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hΦ.2, mul_one, hq.2]

private lemma classicalRelEnt_nonneg {b : ℕ} {p r : Fin b → ℝ}
    (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) (hr0 : ∀ y, 0 ≤ r y) (hr1 : ∑ y, r y = 1)
    (hsupp : ∀ y, r y = 0 → p y = 0) :
    0 ≤ classicalRelEnt p r := by
  rw [classicalRelEnt_def]
  have hterm : ∀ y : Fin b, p y - r y ≤ p y * Real.log (p y / r y) := by
    intro y
    rcases (hp0 y).eq_or_lt with hpy0 | hpy_pos
    · rw [← hpy0, zero_mul, zero_sub]
      exact neg_nonpos.mpr (hr0 y)
    · have hry_pos : 0 < r y := (hr0 y).lt_of_ne fun h ↦ hpy_pos.ne' (hsupp y h.symm)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hry_pos hpy_pos)
      rw [Real.log_div hry_pos.ne' hpy_pos.ne'] at hlog
      rw [Real.log_div hpy_pos.ne' hry_pos.ne']
      have hmul := mul_le_mul_of_nonneg_left hlog hpy_pos.le
      have hcancel : p y * (r y / p y - 1) = r y - p y := by
        rw [mul_sub, mul_div_cancel₀ _ hpy_pos.ne', mul_one]
      linarith
  have hsum : ∑ y : Fin b, (p y - r y) ≤ ∑ y : Fin b, p y * Real.log (p y / r y) :=
    Finset.sum_le_sum fun y _ ↦ hterm y
  rw [Finset.sum_sub_distrib, hp1, hr1, sub_self] at hsum
  exact hsum

private lemma classicalOutput_support_of_rowStochastic {v b : ℕ} (hv : 1 ≤ v) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {q : Matrix (Fin v) (Fin b) ℝ} (hq : IsRowStochastic q)
    (h : Fin v) (y : Fin b) (hy : classicalOutput (uniformDist v) q y = 0) :
    classicalOutput (smoothedPointMass v η h) q y = 0 := by
  have hle : classicalOutput (smoothedPointMass v η h) q y ≤
      v * classicalOutput (uniformDist v) q y := by
    rw [classicalOutput_apply, classicalOutput_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_right
      (smoothedPointMass_le_card_mul_uniformDist hv hη0 hη1 h x) (hq.1 x y)
    linarith
  rw [hy, mul_zero] at hle
  exact le_antisymm hle (classicalOutput_nonneg (smoothedPointMass_nonneg hv hη0 hη1 h) hq y)

/-- The pairwise classical Chernoff information set defining `classicalSymmUtility` is bounded
below by `0`. -/
theorem classicalSymmUtility_bddBelow {v b : ℕ} (hv : 1 ≤ v) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {q : Matrix (Fin v) (Fin b) ℝ} (hq : IsRowStochastic q) :
    BddBelow ((fun p : Fin v × Fin v ↦
      classicalChernoff (classicalOutput (smoothedPointMass v η p.1) q)
        (classicalOutput (smoothedPointMass v η p.2) q)) ''
      {p : Fin v × Fin v | p.1 ≠ p.2}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, _, rfl⟩
  exact classicalChernoff_nonneg
    (classicalOutput_nonneg (smoothedPointMass_nonneg hv hη0 hη1 p.1) hq)
    (sum_classicalOutput (sum_smoothedPointMass hv η p.1) hq)
    (classicalOutput_nonneg (smoothedPointMass_nonneg hv hη0 hη1 p.2) hq)
    (sum_classicalOutput (sum_smoothedPointMass hv η p.2) hq)

/-- The per-hypothesis classical relative entropy set defining `classicalAsymmUtility` is bounded
below by `0`. -/
theorem classicalAsymmUtility_bddBelow {v b : ℕ} (hv : 1 ≤ v) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {q : Matrix (Fin v) (Fin b) ℝ} (hq : IsRowStochastic q) :
    BddBelow ((fun h : Fin v ↦
      classicalRelEnt (classicalOutput (smoothedPointMass v η h) q)
        (classicalOutput (uniformDist v) q)) '' Set.univ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨h, _, rfl⟩
  exact classicalRelEnt_nonneg
    (classicalOutput_nonneg (smoothedPointMass_nonneg hv hη0 hη1 h) hq)
    (sum_classicalOutput (sum_smoothedPointMass hv η h) hq)
    (classicalOutput_nonneg (uniformDist_nonneg v) hq)
    (sum_classicalOutput (sum_uniformDist hv) hq)
    (classicalOutput_support_of_rowStochastic hv hη0 hη1 hq h)

/-- Symmetric hypothesis-testing utility satisfies post-processing monotonicity
`S^η(q Φ) ≤ S^η(q)` for every `ε`-LDP mechanism `q` and row-stochastic matrix `Φ`. -/
theorem classicalSymmUtility_mul_le_of_isLDP {v b c : ℕ} (hv : 1 ≤ v) {η ε : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {q : Matrix (Fin v) (Fin b) ℝ} (hq : IsLDP ε q)
    {Φ : Matrix (Fin b) (Fin c) ℝ} (hΦ : IsRowStochastic Φ) :
    classicalSymmUtility v η (q * Φ) ≤ classicalSymmUtility v η q := by
  by_cases hv2 : 2 ≤ v
  · have hne : {p : Fin v × Fin v | p.1 ≠ p.2}.Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
    have hqΦ : IsRowStochastic (q * Φ) := isRowStochastic_mul hq.1 hΦ
    rw [classicalSymmUtility_def, classicalSymmUtility_def]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    refine (csInf_le (classicalSymmUtility_bddBelow hv hη0 hη1 hqΦ) ⟨p, hp, rfl⟩).trans ?_
    dsimp only
    have hmul1 : classicalOutput (smoothedPointMass v η p.1) (q * Φ) =
        fun z ↦ ∑ y, classicalOutput (smoothedPointMass v η p.1) q y * Φ y z :=
      funext fun z ↦ classicalOutput_mul (smoothedPointMass v η p.1) q Φ z
    have hmul2 : classicalOutput (smoothedPointMass v η p.2) (q * Φ) =
        fun z ↦ ∑ y, classicalOutput (smoothedPointMass v η p.2) q y * Φ y z :=
      funext fun z ↦ classicalOutput_mul (smoothedPointMass v η p.2) q Φ z
    rw [hmul1, hmul2]
    exact classicalChernoff_mul_le
      (classicalOutput_nonneg (smoothedPointMass_nonneg hv hη0 hη1 p.1) hq.1)
      (classicalOutput_nonneg (smoothedPointMass_nonneg hv hη0 hη1 p.2) hq.1)
      (exists_pos_classicalOutput_of_isLDP hq
        (smoothedPointMass_nonneg hv hη0 hη1 p.1) (sum_smoothedPointMass hv η p.1)
        (smoothedPointMass_nonneg hv hη0 hη1 p.2) (sum_smoothedPointMass hv η p.2))
      hΦ
  · have hemp : {p : Fin v × Fin v | p.1 ≠ p.2} = ∅ := by
      ext ⟨a, b⟩
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
      omega
    rw [classicalSymmUtility_def, classicalSymmUtility_def, hemp, image_empty, image_empty]

/-- Asymmetric hypothesis-testing utility satisfies the data-processing inequality
`SatisfiesClassicalDPI v (classicalAsymmUtility v η)` for `1 ≤ v` and `η ∈ [0, 1]`. -/
theorem satisfiesClassicalDPI_classicalAsymmUtility {v : ℕ} (hv : 1 ≤ v) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    SatisfiesClassicalDPI v (classicalAsymmUtility v η) := by
  intro b c q Φ hq hΦ
  dsimp only
  have hne : (Set.univ : Set (Fin v)).Nonempty := ⟨⟨0, hv⟩, Set.mem_univ _⟩
  have hqΦ : IsRowStochastic (q * Φ) := isRowStochastic_mul hq hΦ
  rw [classicalAsymmUtility_def, classicalAsymmUtility_def]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨h, hh, rfl⟩
  refine (csInf_le (classicalAsymmUtility_bddBelow hv hη0 hη1 hqΦ) ⟨h, hh, rfl⟩).trans ?_
  dsimp only
  have hmul1 : classicalOutput (smoothedPointMass v η h) (q * Φ) =
      fun z ↦ ∑ y, classicalOutput (smoothedPointMass v η h) q y * Φ y z :=
    funext fun z ↦ classicalOutput_mul (smoothedPointMass v η h) q Φ z
  have hmul2 : classicalOutput (uniformDist v) (q * Φ) =
      fun z ↦ ∑ y, classicalOutput (uniformDist v) q y * Φ y z :=
    funext fun z ↦ classicalOutput_mul (uniformDist v) q Φ z
  rw [hmul1, hmul2]
  exact classicalRelEnt_mul_le
    (classicalOutput_nonneg (smoothedPointMass_nonneg hv hη0 hη1 h) hq)
    (classicalOutput_nonneg (uniformDist_nonneg v) hq)
    (classicalOutput_support_of_rowStochastic hv hη0 hη1 hq h) hΦ

/-- Asymmetric hypothesis-testing utility satisfies post-processing monotonicity
`A^η(q Φ) ≤ A^η(q)` for every `ε`-LDP mechanism `q` and row-stochastic matrix `Φ`. -/
theorem classicalAsymmUtility_mul_le_of_isLDP {v b c : ℕ} (hv : 1 ≤ v) {η ε : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {q : Matrix (Fin v) (Fin b) ℝ} (hq : IsLDP ε q)
    {Φ : Matrix (Fin b) (Fin c) ℝ} (hΦ : IsRowStochastic Φ) :
    classicalAsymmUtility v η (q * Φ) ≤ classicalAsymmUtility v η q :=
  satisfiesClassicalDPI_classicalAsymmUtility hv hη0 hη1 q Φ hq.1 hΦ

end ClassicalDPI

/-! ### Section 2: Extremal LDP Mechanisms and Factorization -/

section ExtremalMechanisms

/-- Binary matrix `BIN^{(v)} ∈ {0, 1}^{v × 2^v}` whose `y`-th column encodes the binary
expansion of `y`, with `(x, y)` entry `1` if bit `x` of `y` is set and `0` otherwise. -/
def binMat (v : ℕ) : Matrix (Fin v) (Fin (2 ^ v)) ℝ :=
  Matrix.of fun x y ↦ if y.1.testBit x.1 then 1 else 0

/-- Definitional unfolding of `binMat`. -/
theorem binMat_def (v : ℕ) :
    binMat v = Matrix.of fun x y ↦ if y.1.testBit x.1 then 1 else 0 := rfl

/-- Entrywise evaluation of `binMat`. -/
@[simp, grind =]
theorem binMat_apply (v : ℕ) (x : Fin v) (y : Fin (2 ^ v)) :
    binMat v x y = if y.1.testBit x.1 then 1 else 0 := rfl

/-- Extremal pattern matrix `S^{(v)} = 1_{v × 2^v} + (e^ε - 1) BIN^{(v)}` in `ℝ^{v × 2^v}`. -/
def extremalPatternMat (v : ℕ) (ε : ℝ) : Matrix (Fin v) (Fin (2 ^ v)) ℝ :=
  Matrix.of fun x y ↦ 1 + (Real.exp ε - 1) * binMat v x y

/-- Definitional unfolding of `extremalPatternMat`. -/
theorem extremalPatternMat_def (v : ℕ) (ε : ℝ) :
    extremalPatternMat v ε = Matrix.of fun x y ↦ 1 + (Real.exp ε - 1) * binMat v x y := rfl

/-- Entrywise evaluation of `extremalPatternMat`. -/
@[simp, grind =]
theorem extremalPatternMat_apply (v : ℕ) (ε : ℝ) (x : Fin v) (y : Fin (2 ^ v)) :
    extremalPatternMat v ε x y = 1 + (Real.exp ε - 1) * binMat v x y := rfl

/-- Binary-case evaluation of `extremalPatternMat`: `e^ε` if bit `x` of `y` is `true`, and `1`
otherwise. -/
theorem extremalPatternMat_eq_ite (v : ℕ) (ε : ℝ) (x : Fin v) (y : Fin (2 ^ v)) :
    extremalPatternMat v ε x y = if y.1.testBit x.1 then Real.exp ε else 1 := by
  rw [extremalPatternMat_apply, binMat_apply]
  split_ifs <;> ring

/-- Every entry of the extremal pattern matrix `S^{(v)}` is strictly positive. -/
theorem extremalPatternMat_pos (v : ℕ) (ε : ℝ) (x : Fin v) (y : Fin (2 ^ v)) :
    0 < extremalPatternMat v ε x y := by
  rw [extremalPatternMat_eq_ite]
  split_ifs
  · exact Real.exp_pos ε
  · exact zero_lt_one

private lemma one_le_extremalPatternMat {v : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (x : Fin v) (y : Fin (2 ^ v)) : 1 ≤ extremalPatternMat v ε x y := by
  rw [extremalPatternMat_eq_ite]
  split_ifs
  · exact Real.one_le_exp hε
  · exact le_rfl

private lemma extremalPatternMat_le_exp {v : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (x : Fin v) (y : Fin (2 ^ v)) : extremalPatternMat v ε x y ≤ Real.exp ε := by
  rw [extremalPatternMat_eq_ite]
  split_ifs
  · exact le_rfl
  · exact Real.one_le_exp hε

/-- An `ε`-LDP mechanism `q : Matrix (Fin v) (Fin (2 ^ v)) ℝ` is extremal if `q` is row
stochastic and there exists a nonnegative vector `θ : Fin (2 ^ v) → ℝ` such that
`q_{x, y} = S^{(v)}_{x, y} θ_y` and `(S^{(v)} θ)_x = 1` for all `x, y`. -/
def IsExtremalLDP (v : ℕ) (ε : ℝ) (q : Matrix (Fin v) (Fin (2 ^ v)) ℝ) : Prop :=
  IsRowStochastic q ∧
    ∃ θ : Fin (2 ^ v) → ℝ,
      (∀ y, 0 ≤ θ y) ∧
      (∀ x y, q x y = extremalPatternMat v ε x y * θ y) ∧
      (∀ x, ∑ y, extremalPatternMat v ε x y * θ y = 1)

/-- Definitional unfolding of `IsExtremalLDP`. -/
theorem isExtremalLDP_def (v : ℕ) (ε : ℝ) (q : Matrix (Fin v) (Fin (2 ^ v)) ℝ) :
    IsExtremalLDP v ε q =
      (IsRowStochastic q ∧
        ∃ θ : Fin (2 ^ v) → ℝ,
          (∀ y, 0 ≤ θ y) ∧
          (∀ x y, q x y = extremalPatternMat v ε x y * θ y) ∧
          (∀ x, ∑ y, extremalPatternMat v ε x y * θ y = 1)) := rfl

/-- Characterization of `IsExtremalLDP`. -/
@[simp, grind =]
theorem isExtremalLDP_iff (v : ℕ) (ε : ℝ) (q : Matrix (Fin v) (Fin (2 ^ v)) ℝ) :
    IsExtremalLDP v ε q ↔
      IsRowStochastic q ∧
        ∃ θ : Fin (2 ^ v) → ℝ,
          (∀ y, 0 ≤ θ y) ∧
          (∀ x y, q x y = extremalPatternMat v ε x y * θ y) ∧
          (∀ x, ∑ y, extremalPatternMat v ε x y * θ y = 1) := Iff.rfl

/-- Every extremal `ε`-LDP mechanism is `ε`-LDP when `0 ≤ ε`. -/
theorem IsExtremalLDP.isLDP {v : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {q : Matrix (Fin v) (Fin (2 ^ v)) ℝ} (hq : IsExtremalLDP v ε q) : IsLDP ε q := by
  refine ⟨hq.1, fun x x' y ↦ ?_⟩
  obtain ⟨θ, hθ0, hqθ, _⟩ := hq.2
  rw [hqθ x y, hqθ x' y]
  have h1 : extremalPatternMat v ε x y ≤ Real.exp ε := extremalPatternMat_le_exp hε x y
  have h2 : 1 ≤ extremalPatternMat v ε x' y := one_le_extremalPatternMat hε x' y
  calc extremalPatternMat v ε x y * θ y
      ≤ Real.exp ε * θ y := mul_le_mul_of_nonneg_right h1 (hθ0 y)
    _ = Real.exp ε * (1 * θ y) := by ring
    _ ≤ Real.exp ε * (extremalPatternMat v ε x' y * θ y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (hθ0 y)) (Real.exp_pos ε).le

private lemma testBit_eq_false_of_lt {m v : ℕ} (hm : m < 2 ^ v) : m.testBit v = false := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hm]

private lemma testBit_two_pow_add_self {m v : ℕ} (hm : m < 2 ^ v) :
    (2 ^ v + m).testBit v = true := by
  have hpos : 0 < 2 ^ v := Nat.two_pow_pos v
  have hdiv : (2 ^ v + m) / 2 ^ v = 1 := by
    have h1 : 2 ^ v + m = 2 ^ v * 1 + m := by ring
    rw [h1, Nat.mul_add_div hpos, Nat.div_eq_of_lt hm, add_zero]
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

private lemma testBit_two_pow_add_of_lt {m i v : ℕ} (hiv : i < v) :
    (2 ^ v + m).testBit i = m.testBit i := by
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
  have hv_eq : v = i + ((v - i - 1) + 1) := by omega
  have hpow : 2 ^ v = 2 ^ i * (2 * 2 ^ (v - i - 1)) := by
    conv_lhs => rw [hv_eq]
    rw [pow_add, pow_succ]
    ring
  have hdiv : (2 ^ v + m) / 2 ^ i = 2 * 2 ^ (v - i - 1) + m / 2 ^ i := by
    rw [hpow, Nat.mul_add_div hpos]
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

private lemma two_pow_succ_eq (v : ℕ) : 2 ^ (v + 1) = 2 ^ v + 2 ^ v := by
  rw [pow_succ']
  ring

/-- Convex decomposition of any vector `u : Fin v → ℝ` with entries in `[1, e^ε]` (`0 ≤ ε`)
into columns of `extremalPatternMat v ε`. -/
theorem exists_convex_comb_extremalPatternMat (v : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (u : Fin v → ℝ) (hu1 : ∀ x, 1 ≤ u x) (hu2 : ∀ x, u x ≤ Real.exp ε) :
    ∃ α : Fin (2 ^ v) → ℝ,
      (∀ y, 0 ≤ α y) ∧ (∑ y, α y = 1) ∧
      ∀ x, ∑ y, extremalPatternMat v ε x y * α y = u x := by
  induction v with
  | zero =>
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp, fun x ↦ Fin.elim0 x⟩
  | succ v ih =>
    obtain ⟨α', hα'0, hα'1, hα'_comb⟩ := ih (fun x ↦ u x.castSucc)
      (fun x ↦ hu1 x.castSucc) (fun x ↦ hu2 x.castSucc)
    let p : ℝ := if ε = 0 then 0 else (u (Fin.last v) - 1) / (Real.exp ε - 1)
    have hp0 : 0 ≤ p := by
      dsimp only [p]
      split_ifs with h0
      · exact le_rfl
      · have hε_pos : 0 < ε := hε.lt_of_ne (Ne.symm h0)
        exact div_nonneg (sub_nonneg.mpr (hu1 (Fin.last v)))
          (sub_nonneg.mpr (Real.one_le_exp hε_pos.le))
    have hp1 : p ≤ 1 := by
      dsimp only [p]
      split_ifs with h0
      · exact zero_le_one
      · have hε_pos : 0 < ε := hε.lt_of_ne (Ne.symm h0)
        have hden : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε_pos)
        exact (div_le_one hden).mpr (sub_le_sub_right (hu2 (Fin.last v)) 1)
    have hpu : (1 - p) + p * Real.exp ε = u (Fin.last v) := by
      dsimp only [p]
      split_ifs with h0
      · have hu_le := hu2 (Fin.last v)
        have hu_ge := hu1 (Fin.last v)
        rw [h0, Real.exp_zero] at hu_le ⊢
        linarith
      · have hε_pos : 0 < ε := hε.lt_of_ne (Ne.symm h0)
        have hden : Real.exp ε - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε_pos)).ne'
        calc (1 - (u (Fin.last v) - 1) / (Real.exp ε - 1)) +
              ((u (Fin.last v) - 1) / (Real.exp ε - 1)) * Real.exp ε
            = 1 + ((u (Fin.last v) - 1) / (Real.exp ε - 1)) * (Real.exp ε - 1) := by ring
          _ = 1 + (u (Fin.last v) - 1) := by rw [div_mul_cancel₀ _ hden]
          _ = u (Fin.last v) := by ring
    let α : Fin (2 ^ (v + 1)) → ℝ := fun y ↦
      if hy : y.1 < 2 ^ v then (1 - p) * α' ⟨y.1, hy⟩
      else p * α' ⟨y.1 - 2 ^ v, by
        have hlt : y.1 < 2 ^ v + 2 ^ v := Nat.lt_of_lt_of_eq y.2 (two_pow_succ_eq v); omega⟩
    have hα_lt : ∀ m : Fin (2 ^ v),
        α ⟨m.1, by rw [two_pow_succ_eq]; omega⟩ = (1 - p) * α' m := fun m ↦ by
      dsimp only [α]
      split_ifs with nh
      · rfl
      · exact absurd m.2 nh
    have hα_ge : ∀ m : Fin (2 ^ v),
        α ⟨2 ^ v + m.1, by rw [two_pow_succ_eq]; omega⟩ = p * α' m := fun m ↦ by
      dsimp only [α]
      split_ifs with h
      · omega
      · exact congrArg (fun k ↦ p * α' k) (Fin.ext (Nat.add_sub_cancel_left _ _))
    have hsum_split : ∀ f : Fin (2 ^ (v + 1)) → ℝ,
        ∑ y : Fin (2 ^ (v + 1)), f y =
          (∑ m : Fin (2 ^ v), f ⟨m.1, by rw [two_pow_succ_eq]; omega⟩) +
          (∑ m : Fin (2 ^ v), f ⟨2 ^ v + m.1, by rw [two_pow_succ_eq]; omega⟩) := by
      intro f
      let e : Fin (2 ^ v + 2 ^ v) ≃ Fin (2 ^ (v + 1)) := finCongr (two_pow_succ_eq v).symm
      rw [← Equiv.sum_comp e, Fin.sum_univ_add]
      rfl
    refine ⟨α, ?_, ?_, ?_⟩
    · intro y
      dsimp only [α]
      split_ifs with hy
      · exact mul_nonneg (sub_nonneg.mpr hp1) (hα'0 _)
      · exact mul_nonneg hp0 (hα'0 _)
    · rw [hsum_split]
      simp_rw [hα_lt, hα_ge, ← Finset.mul_sum, hα'1]
      ring
    · intro x
      rw [hsum_split]
      refine Fin.lastCases ?_ ?_ x
      · have h1 : ∑ m : Fin (2 ^ v),
            extremalPatternMat (v + 1) ε (Fin.last v) ⟨m.1, by rw [two_pow_succ_eq]; omega⟩ *
              α ⟨m.1, by rw [two_pow_succ_eq]; omega⟩ = ∑ m : Fin (2 ^ v), (1 - p) * α' m :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [extremalPatternMat_eq_ite]
            simp only [Fin.val_last, testBit_eq_false_of_lt m.2, Bool.false_eq_true, ↓reduceIte,
              one_mul]
            exact hα_lt m
        have h2 : ∑ m : Fin (2 ^ v),
            extremalPatternMat (v + 1) ε (Fin.last v)
                ⟨2 ^ v + m.1, by rw [two_pow_succ_eq]; omega⟩ *
              α ⟨2 ^ v + m.1, by rw [two_pow_succ_eq]; omega⟩ =
            ∑ m : Fin (2 ^ v), (Real.exp ε * p) * α' m :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [extremalPatternMat_eq_ite]
            simp only [Fin.val_last, testBit_two_pow_add_self m.2, ↓reduceIte]
            rw [hα_ge m, mul_assoc]
        rw [h1, h2, ← Finset.mul_sum, ← Finset.mul_sum, hα'1, mul_one, mul_one, mul_comm, hpu]
      · intro i
        have h1 : ∑ m : Fin (2 ^ v),
            extremalPatternMat (v + 1) ε i.castSucc ⟨m.1, by rw [two_pow_succ_eq]; omega⟩ *
              α ⟨m.1, by rw [two_pow_succ_eq]; omega⟩ =
            ∑ m : Fin (2 ^ v), (1 - p) * (extremalPatternMat v ε i m * α' m) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [extremalPatternMat_eq_ite, extremalPatternMat_eq_ite, hα_lt m]
            simp only [Fin.val_castSucc]
            ring
        have h2 : ∑ m : Fin (2 ^ v),
            extremalPatternMat (v + 1) ε i.castSucc
                ⟨2 ^ v + m.1, by rw [two_pow_succ_eq]; omega⟩ *
              α ⟨2 ^ v + m.1, by rw [two_pow_succ_eq]; omega⟩ =
            ∑ m : Fin (2 ^ v), p * (extremalPatternMat v ε i m * α' m) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [extremalPatternMat_eq_ite, extremalPatternMat_eq_ite, hα_ge m]
            simp only [Fin.val_castSucc, testBit_two_pow_add_of_lt i.2]
            ring
        rw [h1, h2, ← Finset.mul_sum, ← Finset.mul_sum, hα'_comb i]
        ring

/-- Every `ε`-LDP mechanism `q` factors as `q = q^* Φ` for an extremal `ε`-LDP mechanism `q^*`
and a row-stochastic matrix `Φ`. -/
theorem exists_extremalLDP_factorization {v b : ℕ} (hv : 1 ≤ v) (hb : 1 ≤ b) {ε : ℝ}
    (hε : 0 ≤ ε) {q : Matrix (Fin v) (Fin b) ℝ} (hq : IsLDP ε q) :
    ∃ (q_star : Matrix (Fin v) (Fin (2 ^ v)) ℝ) (Φ : Matrix (Fin (2 ^ v)) (Fin b) ℝ),
      IsExtremalLDP v ε q_star ∧ IsRowStochastic Φ ∧ q = q_star * Φ := by
  let θ : Fin b → ℝ := fun y ↦
    (Finset.univ.image (fun x : Fin v ↦ q x y)).min'
      ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hv⟩⟩).image _)
  have hθ0 : ∀ y, 0 ≤ θ y := fun y ↦ by
    refine Finset.le_min' _ _ _ fun z hz ↦ ?_
    rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
    exact hq.1.1 x y
  have hθ_le : ∀ x y, θ y ≤ q x y := fun x y ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hq_le_exp_θ : ∀ x y, q x y ≤ Real.exp ε * θ y := fun x y ↦ by
    have hmem := Finset.min'_mem (Finset.univ.image (fun x' : Fin v ↦ q x' y))
      ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hv⟩⟩).image _)
    rcases Finset.mem_image.mp hmem with ⟨x₀, _, hx₀⟩
    calc q x y ≤ Real.exp ε * q x₀ y := hq.2 x x₀ y
      _ = Real.exp ε * θ y := by rw [hx₀]
  let q_bar : Matrix (Fin v) (Fin b) ℝ := Matrix.of fun x y ↦ if θ y = 0 then 1 else q x y / θ y
  have hq_eq : ∀ x y, q x y = q_bar x y * θ y := fun x y ↦ by
    dsimp only [q_bar]; rw [Matrix.of_apply]; split_ifs with h0
    · have hle := hq_le_exp_θ x y; rw [h0, mul_zero] at hle ⊢; exact le_antisymm hle (hq.1.1 x y)
    · exact (div_mul_cancel₀ _ h0).symm
  have hq_bar1 : ∀ x y, 1 ≤ q_bar x y := fun x y ↦ by
    dsimp only [q_bar]; rw [Matrix.of_apply]; split_ifs with h0
    · exact le_rfl
    · exact (one_le_div ((hθ0 y).lt_of_ne (Ne.symm h0))).mpr (hθ_le x y)
  have hq_bar2 : ∀ x y, q_bar x y ≤ Real.exp ε := fun x y ↦ by
    dsimp only [q_bar]; rw [Matrix.of_apply]; split_ifs with h0
    · exact Real.one_le_exp hε
    · exact (div_le_iff₀ ((hθ0 y).lt_of_ne (Ne.symm h0))).mpr (hq_le_exp_θ x y)
  have hcomb : ∀ y : Fin b, ∃ α : Fin (2 ^ v) → ℝ,
      (∀ z, 0 ≤ α z) ∧ (∑ z, α z = 1) ∧
      ∀ x, ∑ z, extremalPatternMat v ε x z * α z = q_bar x y :=
    fun y ↦ exists_convex_comb_extremalPatternMat v hε (fun x ↦ q_bar x y)
      (fun x ↦ hq_bar1 x y) (fun x ↦ hq_bar2 x y)
  let α : Fin b → Fin (2 ^ v) → ℝ := fun y ↦ Classical.choose (hcomb y)
  have hα0 : ∀ y z, 0 ≤ α y z := fun y ↦ (Classical.choose_spec (hcomb y)).1
  have hα1 : ∀ y, ∑ z, α y z = 1 := fun y ↦ (Classical.choose_spec (hcomb y)).2.1
  have hα_comb : ∀ y x, ∑ z, extremalPatternMat v ε x z * α y z = q_bar x y :=
    fun y ↦ (Classical.choose_spec (hcomb y)).2.2
  let ζ : Fin (2 ^ v) → ℝ := fun z ↦ ∑ y : Fin b, θ y * α y z
  have hζ0 : ∀ z, 0 ≤ ζ z := fun z ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg (hθ0 y) (hα0 y z)
  have hζ_sum : ∀ x, ∑ z, extremalPatternMat v ε x z * ζ z = 1 := fun x ↦ by
    dsimp only [ζ]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hinner : ∀ y : Fin b,
        ∑ z : Fin (2 ^ v), extremalPatternMat v ε x z * (θ y * α y z) = q x y := fun y ↦ by
      have hmul : ∑ z, extremalPatternMat v ε x z * (θ y * α y z) =
          (∑ z, extremalPatternMat v ε x z * α y z) * θ y := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ ↦ by ring
      rw [hmul, hα_comb y x, ← hq_eq x y]
    simp_rw [hinner, hq.1.2]
  let q_star : Matrix (Fin v) (Fin (2 ^ v)) ℝ :=
    Matrix.of fun x z ↦ extremalPatternMat v ε x z * ζ z
  have hq_star : IsExtremalLDP v ε q_star :=
    ⟨⟨fun x z ↦ mul_nonneg (extremalPatternMat_pos v ε x z).le (hζ0 z), hζ_sum⟩,
      ζ, hζ0, fun _ _ ↦ rfl, hζ_sum⟩
  let Φ : Matrix (Fin (2 ^ v)) (Fin b) ℝ :=
    Matrix.of fun z y ↦ if ζ z = 0 then (if y = ⟨0, hb⟩ then 1 else 0) else θ y * α y z / ζ z
  have hΦ : IsRowStochastic Φ := by
    refine ⟨fun z y ↦ ?_, fun z ↦ ?_⟩
    · dsimp only [Φ]; rw [Matrix.of_apply]; split_ifs
      · exact zero_le_one
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (hθ0 y) (hα0 y z)) (hζ0 z)
    · dsimp only [Φ]; simp_rw [Matrix.of_apply]; split_ifs with h0
      · simp
      · rw [← Finset.sum_div, div_self h0]
  refine ⟨q_star, Φ, hq_star, hΦ, ?_⟩
  ext x y
  rw [Matrix.mul_apply]
  have hterm : ∀ z : Fin (2 ^ v), q_star x z * Φ z y =
      extremalPatternMat v ε x z * (θ y * α y z) := fun z ↦ by
    dsimp only [q_star, Φ]; rw [Matrix.of_apply, Matrix.of_apply]
    by_cases h0 : ζ z = 0
    · have hzero : θ y * α y z = 0 := by
        have hle : θ y * α y z ≤ ζ z :=
          Finset.single_le_sum (fun y' _ ↦ mul_nonneg (hθ0 y') (hα0 y' z)) (Finset.mem_univ y)
        rw [h0] at hle; exact le_antisymm hle (mul_nonneg (hθ0 y) (hα0 y z))
      simp [h0, hzero]
    · simp only [h0, ↓reduceIte]; field_simp [h0]
  simp_rw [hterm]
  rw [hq_eq x y, ← hα_comb y x, Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ ↦ by ring

end ExtremalMechanisms

end Papers.arxiv_2501_10152
