module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "A study of a family of
   self-referential sequences", arXiv:2506.18103 (v2), https://arxiv.org/abs/2506.18103.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18103.BeattySlope

/-!
# Beatty Sequence Representations for $S(x, Z+1, Z)$ and $S(x, Z, Z+1)$

Formalizes Section 3 (`sec:beatty`) of Benoit Cloitre, *A study of a family of self-referential
sequences* (`arXiv:2506.18103v2`), covering:
- Proposition 3.1 (`prop:beatty-a`): Closed-form non-homogeneous Beatty formulas for Family A
  $S(x, Z+1, Z)$ across starting values $0 \le x \le Z + 2$ and $Z \ge 2$,
- Theorem 3.2 (`thm:beatty-a-special`): The quasi-homogeneous special case
  $S(Z+1, Z+1, Z)(n) = \lceil n r_A \rceil = \lfloor n r_A + 1 \rfloor$,
- Proposition 3.3 (`prop:beatty-b`): Closed-form non-homogeneous Beatty formulas for Family B
  $S(x, Z, Z+1)$ across starting values $0 \le x \le Z + 1$ and $Z \ge 2$,
- Theorem 3.4 (`thm:beatty-b-special`): The quasi-homogeneous special case
  $S(Z+1, Z, Z+1)(n) = \lceil n r_B \rceil = \lfloor n r_B + 1 \rfloor$.
-/

public section

namespace Papers.arxiv_2506_18103

/-- **Proposition 3.1 (Family A, $2 \le x \le Z + 2$)** and **Theorem 3.2 ($x = Z + 1$)**:
For $Z \ge 2$, $2 \le x \le Z + 2$, and all $n \ge 1$,
$$S(x, Z+1, Z)(n) = \left\lfloor r_A n - \frac{(Z - x) r_A - 1}{r_A + 1} \right\rfloor.$$ -/
theorem cloitreSeq_familyA_of_two_le {Z x : ℤ} (hZ : 2 ≤ Z) (hx : 2 ≤ x) (hx_hi : x ≤ Z + 2)
    {n : ℕ} (hn : 1 ≤ n) :
    cloitreSeq x (Z + 1) Z n =
      ⌊(n : ℝ) * slopeA Z - (((Z - x : ℤ) : ℝ) * slopeA Z - 1) / (slopeA Z + 1)⌋ := by
  let rA := slopeA Z
  let γ : ℝ := (((Z - x : ℤ) : ℝ) * rA - 1) / (rA + 1)
  have hrA_bounds := slopeA_bounds hZ
  have hZ2 : (2 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hx2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hx_hi' : (x : ℝ) ≤ (Z : ℝ) + 2 := by exact_mod_cast hx_hi
  have hrA1_pos : 0 < rA + 1 := by linarith [hrA_bounds.1]
  have hsq : rA ^ 2 = (Z : ℝ) * rA + 1 := by have := slopeA_sq Z; dsimp [rA]; linarith
  have hx_init : ⌊((1 : ℕ) : ℝ) * rA - γ⌋ = x := by
    rw [Int.floor_eq_iff]
    dsimp [γ]
    constructor
    · rw [le_sub_iff_add_le, add_div_le_iff hrA1_pos]
      push_cast; nlinarith [hrA_bounds.1, hrA_bounds.2, hsq]
    · rw [sub_lt_iff_lt_add, lt_add_div_iff hrA1_pos]
      push_cast; nlinarith [hrA_bounds.1, hrA_bounds.2, hsq]
  have hpos : 0 < ((1 + 1 : ℕ) : ℝ) + (((Z - x : ℤ) : ℝ) * slopeA Z - 1) / (slopeA Z + 1) := by
    change 0 < ((1 + 1 : ℕ) : ℝ) + (((Z - x : ℤ) : ℝ) * rA - 1) / (rA + 1)
    rw [add_div', div_pos_iff]
    · left
      refine ⟨?_, hrA1_pos⟩
      push_cast
      nlinarith [hrA_bounds.1]
    · exact ne_of_gt hrA1_pos
  have h1 := familyA_beatty_induction (Z := Z) (M := Z - x) hZ 1 le_rfl
    (fun m hm1 hm2 ↦ by
      have : m = 1 := by omega
      subst this; rw [cloitreSeq_one])
    (by
      change (1 : ℤ) ≤ ⌊((1 : ℕ) : ℝ) * rA - γ⌋
      rw [hx_init]
      exact_mod_cast (by omega : (1 : ℤ) ≤ x))
    hpos
    (familyA_not_int hZ (fun m hm ↦ by nlinarith))
    (fun k hk ↦ by simp)
    n hn
  dsimp [rA, γ] at hx_init h1
  rw [hx_init] at h1
  exact h1

/-- **Theorem 3.2 (`thm:beatty-a-special`)**: For $Z \ge 2$ and all $n \ge 1$,
$$S(Z+1, Z+1, Z)(n) = \lceil n r_A \rceil.$$ -/
theorem cloitreSeq_familyA_special {Z : ℤ} (hZ : 2 ≤ Z) {n : ℕ} (hn : 1 ≤ n) :
    cloitreSeq (Z + 1) (Z + 1) Z n = ⌈(n : ℝ) * slopeA Z⌉ := by
  rw [cloitreSeq_familyA_of_two_le hZ (by omega) (by omega) hn,
    ← floor_slopeA_add_one_eq_ceil hZ hn]
  congr 1
  have hrA_bounds := slopeA_bounds hZ
  have hZ2 : (2 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hrA1_ne : slopeA Z + 1 ≠ 0 := by linarith [hrA_bounds.1]
  push_cast
  field_simp
  ring

/-- Alternative floor form of Theorem 3.2 (`prop:beatty-a` / `thm:beatty-a-special`):
$S(Z+1, Z+1, Z)(n) = \lfloor n r_A + 1 \rfloor$ for $Z \ge 2$ and $n \ge 1$. -/
theorem cloitreSeq_familyA_special_eq_floor_add_one {Z : ℤ} (hZ : 2 ≤ Z) {n : ℕ} (hn : 1 ≤ n) :
    cloitreSeq (Z + 1) (Z + 1) Z n = ⌊(n : ℝ) * slopeA Z + 1⌋ :=
  (cloitreSeq_familyA_special hZ hn).trans (floor_slopeA_add_one_eq_ceil hZ hn).symm

/-- **Proposition 3.1 (Family A, $x = 1, Z \ge 2$)**: For all $n \ge 1$,
$$S(1, Z+1, Z)(n) = \left\lfloor r_A n - \frac{Z r_A - 1}{r_A + 1} \right\rfloor.$$ -/
theorem cloitreSeq_familyA_one {Z : ℤ} (hZ : 2 ≤ Z) {n : ℕ} (hn : 1 ≤ n) :
    cloitreSeq 1 (Z + 1) Z n =
      ⌊(n : ℝ) * slopeA Z - ((Z : ℝ) * slopeA Z - 1) / (slopeA Z + 1)⌋ := by
  let rA := slopeA Z
  let γ : ℝ := ((Z : ℝ) * rA - 1) / (rA + 1)
  have hrA_bounds := slopeA_bounds hZ
  have hZ2 : (2 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hrA1_pos : 0 < rA + 1 := by linarith [hrA_bounds.1]
  have hsq : rA ^ 2 = (Z : ℝ) * rA + 1 := by have := slopeA_sq Z; dsimp [rA]; linarith
  have hx_init : ⌊((1 : ℕ) : ℝ) * rA - γ⌋ = 1 := by
    rw [Int.floor_eq_iff]
    dsimp [γ]
    constructor
    · rw [le_sub_iff_add_le, add_div_le_iff hrA1_pos]
      push_cast; nlinarith [hrA_bounds.1, hrA_bounds.2, hsq]
    · rw [sub_lt_iff_lt_add, lt_add_div_iff hrA1_pos]
      push_cast; nlinarith [hrA_bounds.1, hrA_bounds.2, hsq]
  have hpos : 0 < ((1 + 1 : ℕ) : ℝ) + ((Z : ℝ) * slopeA Z - 1) / (slopeA Z + 1) := by
    have : 0 < ((Z : ℝ) * slopeA Z - 1) / (slopeA Z + 1) :=
      div_pos (by nlinarith [hrA_bounds.1]) hrA1_pos
    positivity
  have h1 := familyA_beatty_induction (Z := Z) (M := Z) hZ 1 le_rfl
    (fun m hm1 hm2 ↦ by
      have : m = 1 := by omega
      subst this; rw [cloitreSeq_one])
    (by
      change (1 : ℤ) ≤ ⌊((1 : ℕ) : ℝ) * rA - γ⌋
      rw [hx_init])
    hpos
    (familyA_not_int hZ (fun m hm heq ↦ by
      have h1 : m = 1 ∨ 2 ≤ m := by omega
      rcases h1 with rfl | hm2
      · omega
      · nlinarith))
    (fun k hk ↦ by simp)
    n hn
  dsimp [rA, γ] at hx_init h1
  rw [hx_init] at h1
  exact h1

/-- **Proposition 3.1 (Family A, $x = 0, Z \ge 3$)**: For all $n \ge 1$,
$$S(0, Z+1, Z)(n) = \left\lfloor r_A n - \frac{(Z + 1) r_A - 1}{r_A + 1} \right\rfloor.$$ -/
theorem cloitreSeq_familyA_zero_of_three_le {Z : ℤ} (hZ : 3 ≤ Z) {n : ℕ} (hn : 1 ≤ n) :
    cloitreSeq 0 (Z + 1) Z n =
      ⌊(n : ℝ) * slopeA Z - (((Z + 1 : ℤ) : ℝ) * slopeA Z - 1) / (slopeA Z + 1)⌋ := by
  let rA := slopeA Z
  let γ : ℝ := (((Z + 1 : ℤ) : ℝ) * rA - 1) / (rA + 1)
  have hrA_bounds := slopeA_bounds (by omega : 2 ≤ Z)
  have hZ3 : (3 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hrA1_pos : 0 < rA + 1 := by linarith [hrA_bounds.1]
  have hsq : rA ^ 2 = (Z : ℝ) * rA + 1 := by have := slopeA_sq Z; dsimp [rA]; linarith
  have hx_init : ⌊((1 : ℕ) : ℝ) * rA - γ⌋ = 0 := by
    rw [Int.floor_eq_iff]
    dsimp [γ]
    constructor
    · rw [le_sub_iff_add_le, add_div_le_iff hrA1_pos]
      push_cast; nlinarith [hrA_bounds.1, hrA_bounds.2, hsq]
    · rw [sub_lt_iff_lt_add, lt_add_div_iff hrA1_pos]
      push_cast; nlinarith [hrA_bounds.1, hrA_bounds.2, hsq]
  have hx_init' : ⌊rA - γ⌋ = 0 := by simpa using hx_init
  have hx2_val : ⌊((2 : ℕ) : ℝ) * rA - γ⌋ = Z := by
    rw [Int.floor_eq_iff]
    dsimp [γ]
    constructor
    · rw [le_sub_iff_add_le, add_div_le_iff hrA1_pos]
      push_cast; nlinarith [hrA_bounds.1, hrA_bounds.2, hsq]
    · rw [sub_lt_iff_lt_add, lt_add_div_iff hrA1_pos]
      push_cast; nlinarith [hrA_bounds.1, hrA_bounds.2, hsq]
  have hpos :
      0 < ((2 + 1 : ℕ) : ℝ) + (((Z + 1 : ℤ) : ℝ) * slopeA Z - 1) / (slopeA Z + 1) := by
    have : 0 < (((Z + 1 : ℤ) : ℝ) * slopeA Z - 1) / (slopeA Z + 1) := by
      apply div_pos _ hrA1_pos
      push_cast
      nlinarith [hrA_bounds.1]
    positivity
  have h1 := familyA_beatty_induction (Z := Z) (M := Z + 1) (by omega) 2 (by omega)
    (fun m hm1 hm2 ↦ by
      have hm12 : m = 1 ∨ m = 2 := by omega
      rcases hm12 with rfl | rfl
      · rw [cloitreSeq_one]
      · rw [cloitreSeq_succ_of_two_le (⌊((1 : ℕ) : ℝ) * rA - γ⌋) (Z + 1) Z le_rfl]
        have hnot2 : ((2 : ℕ) : ℤ) ∉
            prefixSet (cloitreSeq (⌊((1 : ℕ) : ℝ) * rA - γ⌋) (Z + 1) Z) 1 := by
          simp [mem_prefixSet, hx_init']
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2), cloitreSeq_one]
        change ⌊((1 : ℕ) : ℝ) * rA - γ⌋ + Z = ⌊((2 : ℕ) : ℝ) * rA - γ⌋
        omega)
    (by
      change (2 : ℤ) ≤ ⌊((2 : ℕ) : ℝ) * rA - γ⌋
      rw [hx2_val]
      omega)
    hpos
    (familyA_not_int (by omega) (fun m hm heq ↦ by
      have h1 : m = 1 ∨ 2 ≤ m := by omega
      rcases h1 with rfl | hm2
      · omega
      · nlinarith))
    (fun k hk ↦ by
      simp only [mem_prefixSet, Finset.mem_Icc, not_exists, not_and]
      intro j hj1 hj2
      have : j = 1 := by omega
      subst this
      change cloitreSeq (⌊((1 : ℕ) : ℝ) * rA - γ⌋) (Z + 1) Z 1 = ↑k at hj2
      rw [hx_init, cloitreSeq_one] at hj2
      omega)
    n hn
  dsimp [rA, γ] at hx_init h1
  rw [hx_init] at h1
  exact h1

/-- **Proposition 3.1 (Family A, $x = 0, Z = 2$)**: For all $n \ge 2$,
$$S(0, 3, 2)(n) =
  \left\lfloor (1 + \sqrt{2})\,n - \frac{3 + 4\sqrt{2}}{2 + \sqrt{2}} \right\rfloor.$$ -/
theorem cloitreSeq_familyA_zero_two {n : ℕ} (hn : 2 ≤ n) :
    cloitreSeq 0 3 2 n =
      ⌊(1 + Real.sqrt 2) * (n : ℝ) - (3 + 4 * Real.sqrt 2) / (2 + Real.sqrt 2)⌋ := by
  let rA := slopeA 2
  let γ : ℝ := (((4 : ℤ) : ℝ) * rA - 1) / (rA + 1)
  have hrA_eq : rA = 1 + Real.sqrt 2 := by
    have hsq2 : rA ^ 2 - ((2 : ℤ) : ℝ) * rA - 1 = 0 := slopeA_sq 2
    have hb2 := slopeA_bounds (Z := 2) le_rfl
    have hsub_sq : (rA - 1) ^ 2 = 2 := by push_cast at hsq2; linarith
    have hpos1 : 0 ≤ rA - 1 := by push_cast at hb2; linarith [hb2.1]
    have hrt : rA - 1 = Real.sqrt 2 := by
      rw [← hsub_sq, Real.sqrt_sq hpos1]
    linarith
  have hγ_eq : γ = (3 + 4 * Real.sqrt 2) / (2 + Real.sqrt 2) := by
    dsimp [γ]
    rw [hrA_eq]
    push_cast
    ring
  have hsqrt2_bounds : (14 : ℝ) / 10 < Real.sqrt 2 ∧ Real.sqrt 2 < (15 : ℝ) / 10 := by
    constructor
    · conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    · conv_rhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hx2_val : ⌊((2 : ℕ) : ℝ) * rA - γ⌋ = 2 := by
    rw [Int.floor_eq_iff, hrA_eq, hγ_eq]
    have hden : 0 < 2 + Real.sqrt 2 := by linarith [hsqrt2_bounds.1]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    constructor
    · rw [le_sub_iff_add_le, add_div_le_iff hden]
      push_cast; nlinarith [hsqrt2_bounds.1, hsqrt2_bounds.2, hsq]
    · rw [sub_lt_iff_lt_add, lt_add_div_iff hden]
      push_cast; nlinarith [hsqrt2_bounds.1, hsqrt2_bounds.2, hsq]
  have hpos :
      0 < ((2 + 1 : ℕ) : ℝ) + (((4 : ℤ) : ℝ) * slopeA 2 - 1) / (slopeA 2 + 1) := by
    have : 0 < (((4 : ℤ) : ℝ) * slopeA 2 - 1) / (slopeA 2 + 1) := by
      have : slopeA 2 = rA := rfl
      rw [this, hrA_eq]
      apply div_pos
      · push_cast; linarith [hsqrt2_bounds.1]
      · linarith [hsqrt2_bounds.1]
    positivity
  have h1 := familyA_beatty_induction_of_init (Z := 2) (M := 4) (x₀ := 0) le_rfl 2 (by omega)
    (by
      rw [cloitreSeq_succ_of_two_le 0 (2 + 1) 2 le_rfl]
      have hnot2 : ((2 : ℕ) : ℤ) ∉ prefixSet (cloitreSeq 0 (2 + 1) 2) 1 := by
        simp [mem_prefixSet]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2), cloitreSeq_one]
      change 2 = ⌊((2 : ℕ) : ℝ) * rA - γ⌋
      rw [hx2_val])
    (by
      change (2 : ℤ) ≤ ⌊((2 : ℕ) : ℝ) * rA - γ⌋
      rw [hx2_val])
    hpos
    (familyA_not_int le_rfl (fun m hm heq ↦ by omega))
    (fun k hk ↦ by
      simp only [mem_prefixSet, Finset.mem_Icc, not_exists, not_and]
      intro j hj1 hj2
      have : j = 1 := by omega
      subst this
      rw [cloitreSeq_one] at hj2
      omega)
    (fun k hk m hm1 hlt hfm ↦ by
      have : m = 1 := by omega
      subst this
      have hfl :
          ⌊((1 : ℕ) : ℝ) * slopeA 2 - (((4 : ℤ) : ℝ) * slopeA 2 - 1) / (slopeA 2 + 1)⌋ = -1 := by
        have hrA_def : slopeA 2 = 1 + Real.sqrt 2 := hrA_eq
        rw [Int.floor_eq_iff, hrA_def]
        have hden : 0 < 2 + Real.sqrt 2 := by linarith [hsqrt2_bounds.1]
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hrew : (((4 : ℤ) : ℝ) * (1 + Real.sqrt 2) - 1) / (1 + Real.sqrt 2 + 1) =
            (3 + 4 * Real.sqrt 2) / (2 + Real.sqrt 2) := by push_cast; ring
        rw [hrew]
        constructor
        · rw [le_sub_iff_add_le, add_div_le_iff hden]
          push_cast; nlinarith [hsqrt2_bounds.1, hsqrt2_bounds.2, hsq]
        · rw [sub_lt_iff_lt_add, lt_add_div_iff hden]
          push_cast; nlinarith [hsqrt2_bounds.1, hsqrt2_bounds.2, hsq]
      omega)
    n hn
  change cloitreSeq 0 (2 + 1) 2 n = _
  rw [h1]
  have hrA_def : slopeA 2 = 1 + Real.sqrt 2 := hrA_eq
  rw [hrA_def]
  congr 1
  ring

/-- **Proposition 3.3 (Family B, $x = 0, Z \ge 2$)**: For all $n \ge 1$,
$$S(0, Z, Z+1)(n) = \left\lfloor r_B n - \frac{(Z - 1) r_B + 1}{r_B - 1} \right\rfloor.$$ -/
theorem cloitreSeq_familyB_zero {Z : ℤ} (hZ : 2 ≤ Z) {n : ℕ} (hn : 1 ≤ n) :
    cloitreSeq 0 Z (Z + 1) n =
      ⌊(n : ℝ) * slopeB Z - (((Z - 1 : ℤ) : ℝ) * slopeB Z + 1) / (slopeB Z - 1)⌋ := by
  let rB := slopeB Z
  let γ : ℝ := (((Z - 1 : ℤ) : ℝ) * rB + 1) / (rB - 1)
  have hrB_bounds := slopeB_bounds hZ
  have hZ2 : (2 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hrB1_pos : 0 < rB - 1 := by linarith [hrB_bounds.1]
  have hsq : rB ^ 2 = ((Z : ℝ) + 1) * rB - 1 := by have := slopeB_sq hZ; dsimp [rB]; linarith
  have hx_init : ⌊((1 : ℕ) : ℝ) * rB - γ⌋ = 0 := by
    rw [Int.floor_eq_iff]
    dsimp [γ]
    constructor
    · rw [le_sub_iff_add_le, add_div_le_iff hrB1_pos]
      push_cast; nlinarith [hrB_bounds.1, hrB_bounds.2, hsq]
    · rw [sub_lt_iff_lt_add, lt_add_div_iff hrB1_pos]
      push_cast; nlinarith [hrB_bounds.1, hrB_bounds.2, hsq]
  have hx_init' : ⌊rB - γ⌋ = 0 := by simpa using hx_init
  have hx2_val : ⌊((2 : ℕ) : ℝ) * rB - γ⌋ = Z + 1 := by
    rw [Int.floor_eq_iff]
    dsimp [γ]
    constructor
    · rw [le_sub_iff_add_le, add_div_le_iff hrB1_pos]
      push_cast; nlinarith [hrB_bounds.1, hrB_bounds.2, hsq]
    · rw [sub_lt_iff_lt_add, lt_add_div_iff hrB1_pos]
      push_cast; nlinarith [hrB_bounds.1, hrB_bounds.2, hsq]
  have hpos :
      0 < ((2 + 1 : ℕ) : ℝ) + (((Z - 1 : ℤ) : ℝ) * slopeB Z + 1) / (slopeB Z - 1) := by
    have : 0 < (((Z - 1 : ℤ) : ℝ) * slopeB Z + 1) / (slopeB Z - 1) := by
      apply div_pos _ hrB1_pos
      push_cast
      nlinarith [hrB_bounds.1]
    positivity
  have h1 := familyB_beatty_induction (Z := Z) (M := Z - 1) hZ 2 (by omega)
    (fun m hm1 hm2 ↦ by
      have hm12 : m = 1 ∨ m = 2 := by omega
      rcases hm12 with rfl | rfl
      · rw [cloitreSeq_one]
      · rw [cloitreSeq_succ_of_two_le (⌊((1 : ℕ) : ℝ) * rB - γ⌋) Z (Z + 1) le_rfl]
        have hnot2 : ((2 : ℕ) : ℤ) ∉
            prefixSet (cloitreSeq (⌊((1 : ℕ) : ℝ) * rB - γ⌋) Z (Z + 1)) 1 := by
          simp [mem_prefixSet, hx_init']
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2), cloitreSeq_one]
        change ⌊((1 : ℕ) : ℝ) * rB - γ⌋ + (Z + 1) = ⌊((2 : ℕ) : ℝ) * rB - γ⌋
        rw [hx_init, hx2_val]
        omega)
    (by
      change (2 : ℤ) ≤ ⌊((2 : ℕ) : ℝ) * rB - γ⌋
      rw [hx2_val]
      omega)
    hpos
    (fun k hk ↦ by
      simp only [mem_prefixSet, Finset.mem_Icc, not_exists, not_and]
      intro j hj1 hj2
      have : j = 1 := by omega
      subst this
      change cloitreSeq (⌊((1 : ℕ) : ℝ) * rB - γ⌋) Z (Z + 1) 1 = ↑k at hj2
      rw [hx_init, cloitreSeq_one] at hj2
      omega)
    n hn
  dsimp [rB, γ] at hx_init h1
  rw [hx_init] at h1
  exact h1

/-- **Proposition 3.3 (Family B, $x = 1, Z \ge 2$)**: For all $n \ge 2$,
$$S(1, Z, Z+1)(n) = \left\lfloor r_B n - \frac{(Z - 2) r_B + 1}{r_B - 1} \right\rfloor.$$ -/
theorem cloitreSeq_familyB_one {Z : ℤ} (hZ : 2 ≤ Z) {n : ℕ} (hn : 2 ≤ n) :
    cloitreSeq 1 Z (Z + 1) n =
      ⌊(n : ℝ) * slopeB Z - (((Z - 2 : ℤ) : ℝ) * slopeB Z + 1) / (slopeB Z - 1)⌋ := by
  let rB := slopeB Z
  let γ : ℝ := (((Z - 2 : ℤ) : ℝ) * rB + 1) / (rB - 1)
  have hrB_bounds := slopeB_bounds hZ
  have hZ2 : (2 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hrB1_pos : 0 < rB - 1 := by linarith [hrB_bounds.1]
  have hsq : rB ^ 2 = ((Z : ℝ) + 1) * rB - 1 := by have := slopeB_sq hZ; dsimp [rB]; linarith
  have hx_init : ⌊((1 : ℕ) : ℝ) * rB - γ⌋ = 2 := by
    rw [Int.floor_eq_iff]
    dsimp [γ]
    constructor
    · rw [le_sub_iff_add_le, add_div_le_iff hrB1_pos]
      push_cast; nlinarith [hrB_bounds.1, hrB_bounds.2, hsq]
    · rw [sub_lt_iff_lt_add, lt_add_div_iff hrB1_pos]
      push_cast; nlinarith [hrB_bounds.1, hrB_bounds.2, hsq]
  have hx_init' : ⌊rB - γ⌋ = 2 := by simpa using hx_init
  have hx2_val : ⌊((2 : ℕ) : ℝ) * rB - γ⌋ = Z + 2 := by
    rw [Int.floor_eq_iff]
    dsimp [γ]
    constructor
    · rw [le_sub_iff_add_le, add_div_le_iff hrB1_pos]
      push_cast; nlinarith [hrB_bounds.1, hrB_bounds.2, hsq]
    · rw [sub_lt_iff_lt_add, lt_add_div_iff hrB1_pos]
      push_cast; nlinarith [hrB_bounds.1, hrB_bounds.2, hsq]
  have hshift : ∀ m : ℕ, 2 ≤ m → cloitreSeq 1 Z (Z + 1) m = cloitreSeq 2 Z (Z + 1) m := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_lt_of_le hm with rfl | hgt
      · have h2a : cloitreSeq 1 Z (Z + 1) 2 = Z + 2 := by
          rw [cloitreSeq_succ_of_two_le 1 Z (Z + 1) le_rfl]
          have hnot2 : ((2 : ℕ) : ℤ) ∉ prefixSet (cloitreSeq 1 Z (Z + 1)) 1 := by
            simp [mem_prefixSet]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2)]; simp; ring
        have h2b : cloitreSeq 2 Z (Z + 1) 2 = Z + 2 := by
          rw [cloitreSeq_succ_of_two_le 2 Z (Z + 1) le_rfl]
          have hmem2 : ((2 : ℕ) : ℤ) ∈ prefixSet (cloitreSeq 2 Z (Z + 1)) 1 := by
            simp [mem_prefixSet]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem2 h)]; simp; ring
        rw [h2a, h2b]
      · have hk3 : 3 ≤ m := by omega
        rw [cloitreSeq_succ_of_two_le 1 Z (Z + 1) (by omega),
          cloitreSeq_succ_of_two_le 2 Z (Z + 1) (by omega)]
        have hpref : prefixSet (cloitreSeq 1 Z (Z + 1)) (m - 1) \ {1} =
            prefixSet (cloitreSeq 2 Z (Z + 1)) (m - 1) \ {2} := by
          ext v
          simp only [Finset.mem_sdiff, Finset.mem_singleton, mem_prefixSet, Finset.mem_Icc]
          have h2a : cloitreSeq 1 Z (Z + 1) 2 = Z + 2 := by
            rw [cloitreSeq_succ_of_two_le 1 Z (Z + 1) le_rfl]
            have hnot2 : ((2 : ℕ) : ℤ) ∉ prefixSet (cloitreSeq 1 Z (Z + 1)) 1 := by
              simp [mem_prefixSet]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2)]; simp; ring
          have hmono := cloitreSeq_strictMonoOn (x := 1) (y := Z) (z := Z + 1)
            (by omega) (by omega)
          constructor
          · rintro ⟨⟨j, ⟨hj1, hj2⟩, rfl⟩, hne1⟩
            have hj2' : 2 ≤ j := by
              by_contra! hjlt
              have : j = 1 := by omega
              subst this; simp at hne1
            refine ⟨⟨j, ⟨hj1, hj2⟩, (ih j (by omega) hj2').symm⟩, ?_⟩
            have : cloitreSeq 1 Z (Z + 1) 2 ≤ cloitreSeq 1 Z (Z + 1) j :=
              hmono.monotoneOn (by simp) (by simp; omega) hj2'
            omega
          · rintro ⟨⟨j, ⟨hj1, hj2⟩, rfl⟩, hne2⟩
            have hj2' : 2 ≤ j := by
              by_contra! hjlt
              have : j = 1 := by omega
              subst this; simp at hne2
            have hj_eq := ih j (by omega) hj2'
            refine ⟨⟨j, ⟨hj1, hj2⟩, hj_eq⟩, ?_⟩
            have : cloitreSeq 1 Z (Z + 1) 2 ≤ cloitreSeq 1 Z (Z + 1) j :=
              hmono.monotoneOn (by simp) (by simp; omega) hj2'
            omega
        have hmem_m : ((m : ℤ) ∈ prefixSet (cloitreSeq 1 Z (Z + 1)) (m - 1)) ↔
            ((m : ℤ) ∈ prefixSet (cloitreSeq 2 Z (Z + 1)) (m - 1)) := by
          have hm1 : (m : ℤ) ≠ 1 := by omega
          have hm2 : (m : ℤ) ≠ 2 := by omega
          have := Finset.ext_iff.mp hpref (m : ℤ)
          simp only [Finset.mem_sdiff, Finset.mem_singleton, hm1, hm2,
            not_false_eq_true, and_true] at this
          exact this
        rw [ih (m - 1) (by omega) (by omega)]
        by_cases hh : (m : ℤ) ∈ prefixSet (cloitreSeq 1 Z (Z + 1)) (m - 1)
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hh h),
            ite_eq_left_iff.mpr (fun h ↦ absurd (hmem_m.mp hh) h)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hh),
            ite_eq_right_iff.mpr (fun h ↦ absurd (hmem_m.mpr h) hh)]
  have hpos :
      0 < ((2 + 1 : ℕ) : ℝ) + (((Z - 2 : ℤ) : ℝ) * slopeB Z + 1) / (slopeB Z - 1) := by
    have : 0 < (((Z - 2 : ℤ) : ℝ) * slopeB Z + 1) / (slopeB Z - 1) := by
      apply div_pos _ hrB1_pos
      push_cast
      nlinarith [hrB_bounds.1]
    positivity
  have h1 := familyB_beatty_induction (Z := Z) (M := Z - 2) hZ 2 (by omega)
    (fun m hm1 hm2 ↦ by
      have hm12 : m = 1 ∨ m = 2 := by omega
      rcases hm12 with rfl | rfl
      · rw [cloitreSeq_one]
      · rw [cloitreSeq_succ_of_two_le (⌊((1 : ℕ) : ℝ) * rB - γ⌋) Z (Z + 1) le_rfl]
        have hmem2 : ((2 : ℕ) : ℤ) ∈
            prefixSet (cloitreSeq (⌊((1 : ℕ) : ℝ) * rB - γ⌋) Z (Z + 1)) 1 := by
          simp [mem_prefixSet, hx_init']
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem2 h), cloitreSeq_one]
        change ⌊((1 : ℕ) : ℝ) * rB - γ⌋ + Z = ⌊((2 : ℕ) : ℝ) * rB - γ⌋
        rw [hx_init, hx2_val]
        omega)
    (by
      change (2 : ℤ) ≤ ⌊((2 : ℕ) : ℝ) * rB - γ⌋
      rw [hx2_val]
      omega)
    hpos
    (fun k hk ↦ by
      simp only [mem_prefixSet, Finset.mem_Icc, not_exists, not_and]
      intro j hj1 hj2
      have : j = 1 := by omega
      subst this
      change cloitreSeq (⌊((1 : ℕ) : ℝ) * rB - γ⌋) Z (Z + 1) 1 = ↑k at hj2
      rw [hx_init, cloitreSeq_one] at hj2
      omega)
    n (by omega)
  dsimp [rB, γ] at hx_init h1
  rw [hx_init] at h1
  rw [hshift n hn, h1]

/-- **Proposition 3.3 (Family B, $2 \le x \le Z + 1, Z \ge 2$)**: For all $n \ge 1$,
$$S(x, Z, Z+1)(n) = \left\lfloor r_B n - \frac{(Z - x) r_B + 1}{r_B - 1} \right\rfloor.$$ -/
theorem cloitreSeq_familyB_of_two_le {Z x : ℤ} (hZ : 2 ≤ Z) (hx : 2 ≤ x) (hx_hi : x ≤ Z + 1)
    {n : ℕ} (hn : 1 ≤ n) :
    cloitreSeq x Z (Z + 1) n =
      ⌊(n : ℝ) * slopeB Z - (((Z - x : ℤ) : ℝ) * slopeB Z + 1) / (slopeB Z - 1)⌋ := by
  let rB := slopeB Z
  let γ : ℝ := (((Z - x : ℤ) : ℝ) * rB + 1) / (rB - 1)
  have hrB_bounds := slopeB_bounds hZ
  have hZ2 : (2 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hx2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hx_hi' : (x : ℝ) ≤ (Z : ℝ) + 1 := by exact_mod_cast hx_hi
  have hrB1_pos : 0 < rB - 1 := by linarith [hrB_bounds.1]
  have hsq : rB ^ 2 = ((Z : ℝ) + 1) * rB - 1 := by have := slopeB_sq hZ; dsimp [rB]; linarith
  have hx_init : ⌊((1 : ℕ) : ℝ) * rB - γ⌋ = x := by
    rw [Int.floor_eq_iff]
    dsimp [γ]
    constructor
    · rw [le_sub_iff_add_le, add_div_le_iff hrB1_pos]
      push_cast; nlinarith [hrB_bounds.1, hrB_bounds.2, hsq]
    · rw [sub_lt_iff_lt_add, lt_add_div_iff hrB1_pos]
      push_cast; nlinarith [hrB_bounds.1, hrB_bounds.2, hsq]
  have hpos :
      0 < ((1 + 1 : ℕ) : ℝ) + (((Z - x : ℤ) : ℝ) * slopeB Z + 1) / (slopeB Z - 1) := by
    change 0 < ((1 + 1 : ℕ) : ℝ) + (((Z - x : ℤ) : ℝ) * rB + 1) / (rB - 1)
    rw [add_div', div_pos_iff]
    · left
      refine ⟨?_, hrB1_pos⟩
      push_cast
      nlinarith [hrB_bounds.1]
    · exact ne_of_gt hrB1_pos
  have h1 := familyB_beatty_induction (Z := Z) (M := Z - x) hZ 1 le_rfl
    (fun m hm1 hm2 ↦ by
      have : m = 1 := by omega
      subst this; rw [cloitreSeq_one])
    (by
      change (1 : ℤ) ≤ ⌊((1 : ℕ) : ℝ) * rB - γ⌋
      rw [hx_init]
      exact_mod_cast (by omega : (1 : ℤ) ≤ x))
    hpos
    (fun k hk ↦ by simp)
    n hn
  dsimp [rB, γ] at hx_init h1
  rw [hx_init] at h1
  exact h1

/-- **Theorem 3.4 (`thm:beatty-b-special`)**: For $Z \ge 2$ and all $n \ge 1$,
$$S(Z+1, Z, Z+1)(n) = \lceil n r_B \rceil.$$ -/
theorem cloitreSeq_familyB_special {Z : ℤ} (hZ : 2 ≤ Z) {n : ℕ} (hn : 1 ≤ n) :
    cloitreSeq (Z + 1) Z (Z + 1) n = ⌈(n : ℝ) * slopeB Z⌉ := by
  rw [cloitreSeq_familyB_of_two_le hZ (by omega) (by omega) hn,
    ← floor_slopeB_add_one_eq_ceil hZ hn]
  congr 1
  have hrB_bounds := slopeB_bounds hZ
  have hZ2 : (2 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hrB1_ne : slopeB Z - 1 ≠ 0 := by linarith [hrB_bounds.1]
  push_cast
  field_simp
  ring

/-- Alternative floor form of Theorem 3.4 (`prop:beatty-b` / `thm:beatty-b-special`):
$S(Z+1, Z, Z+1)(n) = \lfloor n r_B + 1 \rfloor$ for $Z \ge 2$ and $n \ge 1$. -/
theorem cloitreSeq_familyB_special_eq_floor_add_one {Z : ℤ} (hZ : 2 ≤ Z) {n : ℕ} (hn : 1 ≤ n) :
    cloitreSeq (Z + 1) Z (Z + 1) n = ⌊(n : ℝ) * slopeB Z + 1⌋ :=
  (cloitreSeq_familyB_special hZ hn).trans (floor_slopeB_add_one_eq_ceil hZ hn).symm

/-- **Counterexample to Proposition 3.1 for $x > Z + 2$ (`README.md#formalization-notes` §1)**:
At $Z = 2, x = 5, n = 1$, $S(5, 3, 2)(1) = 5$, whereas the published floor formula gives
$\lfloor r_A \cdot 1 - \frac{(2 - 5) r_A - 1}{r_A + 1} \rfloor = 4 \neq 5$. -/
theorem cloitreSeq_familyA_counterexample :
    cloitreSeq 5 3 2 1 = 5 ∧
      Int.floor (slopeA 2 * (1 : ℕ) - (((2 : ℤ) - 5) * slopeA 2 - 1) / (slopeA 2 + 1)) = 4 ∧
      cloitreSeq 5 3 2 1 ≠
        Int.floor (slopeA 2 * (1 : ℕ) - (((2 : ℤ) - 5) * slopeA 2 - 1) / (slopeA 2 + 1)) := by
  have h1 : cloitreSeq 5 3 2 1 = 5 := cloitreSeq_one 5 3 2
  obtain ⟨hlo, hhi⟩ := slopeA_bounds (Z := 2) le_rfl
  have hsq : slopeA 2 ^ 2 = 2 * slopeA 2 + 1 := by
    have := slopeA_sq 2
    norm_num at this
    linarith
  have hden : 0 < slopeA 2 + 1 := by norm_num at hlo; linarith
  have hne : slopeA 2 + 1 ≠ 0 := ne_of_gt hden
  have hid : slopeA 2 * (1 : ℕ) - (((2 : ℤ) - 5) * slopeA 2 - 1) / (slopeA 2 + 1) =
      5 + (slopeA 2 - 3) / (slopeA 2 + 1) := by
    push_cast
    field_simp
    linarith
  have hfl :
      Int.floor (slopeA 2 * (1 : ℕ) - (((2 : ℤ) - 5) * slopeA 2 - 1) / (slopeA 2 + 1)) = 4 := by
    rw [hid, Int.floor_eq_iff]
    norm_num at hlo hhi
    constructor
    · have : -1 ≤ (slopeA 2 - 3) / (slopeA 2 + 1) := (le_div_iff₀ hden).mpr (by linarith)
      push_cast
      linarith
    · have : (slopeA 2 - 3) / (slopeA 2 + 1) < 0 := div_neg_of_neg_of_pos (by linarith) hden
      push_cast
      linarith
  exact ⟨h1, hfl, by omega⟩

/-- **Counterexample to Proposition 3.3 for $x > Z + 1$ (`README.md#formalization-notes` §2)**:
At $Z = 2, x = 4, n = 1$, $S(4, 2, 3)(1) = 4$, whereas the published floor formula gives
$\lfloor r_B \cdot 1 - \frac{(2 - 4) r_B + 1}{r_B - 1} \rfloor = 5 \neq 4$. -/
theorem cloitreSeq_familyB_counterexample :
    cloitreSeq 4 2 3 1 = 4 ∧
      Int.floor (slopeB 2 * (1 : ℕ) - (((2 : ℤ) - 4) * slopeB 2 + 1) / (slopeB 2 - 1)) = 5 ∧
      cloitreSeq 4 2 3 1 ≠
        Int.floor (slopeB 2 * (1 : ℕ) - (((2 : ℤ) - 4) * slopeB 2 + 1) / (slopeB 2 - 1)) := by
  have h1 : cloitreSeq 4 2 3 1 = 4 := cloitreSeq_one 4 2 3
  obtain ⟨hlo, hhi⟩ := slopeB_bounds (Z := 2) le_rfl
  have hsq : slopeB 2 ^ 2 = 3 * slopeB 2 - 1 := by
    have := slopeB_sq (Z := 2) le_rfl
    norm_num at this
    linarith
  have hden : 0 < slopeB 2 - 1 := by norm_num at hlo; linarith
  have hne : slopeB 2 - 1 ≠ 0 := ne_of_gt hden
  have hid : slopeB 2 * (1 : ℕ) - (((2 : ℤ) - 4) * slopeB 2 + 1) / (slopeB 2 - 1) =
      4 + 2 / (slopeB 2 - 1) := by
    push_cast
    field_simp
    linarith
  have hfl :
      Int.floor (slopeB 2 * (1 : ℕ) - (((2 : ℤ) - 4) * slopeB 2 + 1) / (slopeB 2 - 1)) = 5 := by
    rw [hid, Int.floor_eq_iff]
    norm_num at hlo hhi
    constructor
    · have : 1 ≤ 2 / (slopeB 2 - 1) := (le_div_iff₀ hden).mpr (by linarith)
      push_cast
      linarith
    · have : 2 / (slopeB 2 - 1) < 2 := (div_lt_iff₀ hden).mpr (by linarith)
      push_cast
      linarith
  exact ⟨h1, hfl, by omega⟩

end Papers.arxiv_2506_18103
