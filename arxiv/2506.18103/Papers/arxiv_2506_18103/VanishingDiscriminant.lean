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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2506_18103.Defs

/-!
# Vanishing Discriminant Sequences and Combinatorial Interpretations

Formalizes Section 5 (`sec:vanishing`) of Benoit Cloitre, *A study of a family of self-referential
sequences* (`arXiv:2506.18103v2`), covering:
- The integer parametrization $z = 2K$, $y = 2K - K^2$ of the vanishing discriminant locus
  $z^2 + 4(y - z) = 0$;
- **Theorem 5.1 (`thm:ramsey`)**: Closed form and avoided triangular-plus-one values of the
  Ramsey core sequence $S(3, 1, 2)$ (OEIS A080036), together with the triangular grid
  interpretation (`fig:triangular`);
- **Theorem 5.2 (`thm:thumbtacks`)**: Closed form and avoided $\lfloor k^2 / 4 \rfloor + 1$
  values of the thumbtack sequence $S(4, 1, 2)$ (OEIS A217334). The outward unit-square spiral
  vertex count and vertex minimality (`fig:spiral`) are formalized in `SpiralGrid`.
-/

public section

namespace Papers.arxiv_2506_18103

/-! ## Vanishing Discriminant Parametrization (Section 5) -/

/-- Integer solutions to the vanishing characteristic discriminant $z^2 + 4(y - z) = 0$
are parametrized by $z = 2K$ and $y = 2K - K^2$ for $K \in \mathbb{Z}$. -/
theorem vanishing_discriminant_iff (y z : ℤ) :
    z ^ 2 + 4 * (y - z) = 0 ↔ ∃ K : ℤ, z = 2 * K ∧ y = 2 * K - K ^ 2 := by
  refine ⟨fun h ↦ ?_, fun ⟨K, hz, hy⟩ ↦ by rw [hz, hy]; ring⟩
  have hrem : z % 2 = 0 := by
    rcases (by omega : z % 2 = 0 ∨ z % 2 = 1) with hr0 | hr1
    · exact hr0
    · have hz1 : z = 2 * (z / 2) + 1 := by omega
      rw [hz1] at h
      have h4 : 4 * ((z / 2) ^ 2 - (z / 2) + y - 1) + 1 = 0 := by linarith
      omega
  have hz : z = 2 * (z / 2) := by omega
  refine ⟨z / 2, hz, ?_⟩
  rw [hz] at h
  linarith

/-- The specialization $K = 1$ yields $(y, z) = (1, 2)$ on the vanishing discriminant locus,
corresponding to the three sequences $S(3, 1, 2)$, $S(4, 1, 2)$, and $S(5, 1, 2)$. -/
theorem vanishing_discriminant_one_two : (2 : ℤ) ^ 2 + 4 * (1 - 2) = 0 := by norm_num

/-! ## Inductive Equivalence Engine for $S(x, 1, 2)$ -/

/-- General inductive comparison for $S(x, 1, 2)$ ($x \ge 2$): if $f : \mathbb{N} \to \mathbb{Z}$
starts at $f(1) = x$, increments by $2$ on a miss predicate $P(n)$ and by $1$ otherwise, and
avoids precisely $\{m \ge 1 \mid P(m)\}$, then $S(x, 1, 2)(n) = f(n)$ for all $n \ge 1$. -/
theorem cloitreSeq_eq_of_miss_char {x : ℤ} (hx : 2 ≤ x) {f : ℕ → ℤ}
    {P : ℕ → Prop} [DecidablePred P]
    (hf1 : f 1 = x)
    (hf_step : ∀ n : ℕ, 2 ≤ n → f n - f (n - 1) = if P n then 2 else 1)
    (hf_range : ∀ m : ℕ, 1 ≤ m → ((∃ n : ℕ, 1 ≤ n ∧ f n = (m : ℤ)) ↔ ¬ P m)) :
    ∀ n : ℕ, 1 ≤ n → cloitreSeq x 1 2 n = f n := by
  have hf_gt : ∀ k : ℕ, 1 ≤ k → (k : ℤ) < f k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [hf1]; omega
    | succ m hm ih =>
      have hstep := hf_step (m + 1) (by omega)
      rw [Nat.add_sub_cancel] at hstep
      split_ifs at hstep <;> push_cast <;> omega
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [cloitreSeq_one, hf1]
    · have hk : 2 ≤ n := by omega
      have hpref : (n : ℤ) ∈ prefixSet (cloitreSeq x 1 2) (n - 1) ↔ ¬ P n := by
        rw [mem_prefixSet]
        refine ⟨?_, ?_⟩
        · rintro ⟨j, hj, hval⟩
          rw [Finset.mem_Icc] at hj
          rw [ih j (by omega) hj.1] at hval
          exact (hf_range n (by omega)).mp ⟨j, hj.1, hval⟩
        · intro hnotP
          obtain ⟨j, hj1, hval⟩ := (hf_range n (by omega)).mpr hnotP
          have hjlt : j < n := by
            by_contra hge
            have := hf_gt j hj1
            omega
          refine ⟨j, Finset.mem_Icc.mpr ⟨hj1, by omega⟩, ?_⟩
          rw [ih j hjlt hj1]
          exact hval
      rw [cloitreSeq_succ_of_two_le x 1 2 hk, ih (n - 1) (by omega) (by omega)]
      have hstep := hf_step n hk
      by_cases hP : P n
      · have hnot : (n : ℤ) ∉ prefixSet (cloitreSeq x 1 2) (n - 1) := fun h ↦ hpref.mp h hP
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
          ite_eq_left_iff.mpr (fun h ↦ absurd hP h)] at *
        linarith
      · have hmem : (n : ℤ) ∈ prefixSet (cloitreSeq x 1 2) (n - 1) := hpref.mpr hP
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hP)] at *
        linarith

/-! ## Theorem 5.1: Ramsey Core Numbers $S(3, 1, 2)$ (OEIS A080036) -/

/-- Closed-form expression $f(n) = n + \left\lfloor \frac{\sqrt{8n - 7} + 3}{2} \right\rfloor$
for the Ramsey core numbers $S(3, 1, 2)$ (Theorem 5.1). -/
@[expose] noncomputable def ramseyClosedForm (n : ℕ) : ℤ :=
  (n : ℤ) + ⌊(Real.sqrt (8 * (n : ℝ) - 7) + 3) / 2⌋

/-- Definitional equality for `ramseyClosedForm`. -/
theorem ramseyClosedForm_def :
    ramseyClosedForm = fun n : ℕ ↦ (n : ℤ) + ⌊(Real.sqrt (8 * (n : ℝ) - 7) + 3) / 2⌋ := rfl
/-- Evaluation of `ramseyClosedForm` at `n`. -/
@[simp] theorem ramseyClosedForm_apply (n : ℕ) :
    ramseyClosedForm n = (n : ℤ) + ⌊(Real.sqrt (8 * (n : ℝ) - 7) + 3) / 2⌋ := rfl

private theorem two_mul_tri_div_two (j : ℕ) : 2 * (j * (j + 1) / 2) = j * (j + 1) := by
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h : (k + k) * (k + k + 1) = 2 * (k * (2 * k + 1)) := by ring
    omega
  · have h : (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 1) * (k + 1)) := by ring
    omega

private theorem ramseyFloor_eq_iff {n j : ℕ} (hn : 1 ≤ n) :
    ⌊(Real.sqrt (8 * (n : ℝ) - 7) + 3) / 2⌋ = (j : ℤ) + 2 ↔
      j * (j + 1) / 2 + 1 ≤ n ∧ n < (j + 1) * (j + 2) / 2 + 1 := by
  have hn_pos : (0 : ℝ) ≤ 8 * (n : ℝ) - 7 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [Int.floor_eq_iff]; refine and_congr ?_ ?_
  · have h1 : (((j : ℤ) + 2 : ℤ) : ℝ) ≤ (Real.sqrt (8 * (n : ℝ) - 7) + 3) / 2 ↔
        ((2 * j + 1 : ℕ) : ℝ) ≤ Real.sqrt (8 * (n : ℝ) - 7) := by
      push_cast; constructor <;> intro h <;> linarith
    rw [h1, ← Real.sqrt_sq (Nat.cast_nonneg (2 * j + 1)), Real.sqrt_le_sqrt_iff hn_pos]
    have hcast : (((2 * j + 1 : ℕ) : ℝ) ^ 2 ≤ 8 * (n : ℝ) - 7) ↔
        (((2 * j + 1) ^ 2 + 7 : ℕ) : ℝ) ≤ ((8 * n : ℕ) : ℝ) := by
      push_cast; constructor <;> intro h <;> linarith
    rw [hcast, Nat.cast_le]
    have hsq : (2 * j + 1) ^ 2 = 4 * (j * (j + 1)) + 1 := by ring
    have hev := two_mul_tri_div_two j; omega
  · have h1 : (Real.sqrt (8 * (n : ℝ) - 7) + 3) / 2 < (((j : ℤ) + 2 : ℤ) : ℝ) + 1 ↔
        Real.sqrt (8 * (n : ℝ) - 7) < ((2 * j + 3 : ℕ) : ℝ) := by
      push_cast; constructor <;> intro h <;> linarith
    rw [h1, ← Real.sqrt_sq (Nat.cast_nonneg (2 * j + 3)), Real.sqrt_lt_sqrt_iff hn_pos]
    have hcast : (8 * (n : ℝ) - 7 < ((2 * j + 3 : ℕ) : ℝ) ^ 2) ↔
        ((8 * n : ℕ) : ℝ) < (((2 * j + 3) ^ 2 + 7 : ℕ) : ℝ) := by
      push_cast; constructor <;> intro h <;> linarith
    rw [hcast, Nat.cast_lt]
    have hsq : (2 * j + 3) ^ 2 = 4 * ((j + 1) * (j + 2)) + 1 := by ring
    have hev := two_mul_tri_div_two (j + 1)
    have htri : (j + 1) * (j + 1 + 1) = (j + 1) * (j + 2) := by ring
    rw [htri] at hev; omega

private theorem exists_triangular_interval {n : ℕ} (hn : 1 ≤ n) :
    ∃ j : ℕ, j * (j + 1) / 2 + 1 ≤ n ∧ n < (j + 1) * (j + 2) / 2 + 1 := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, by norm_num, by norm_num⟩
  | succ m hm ih =>
    obtain ⟨j, hlo, hhi⟩ := ih
    by_cases hlt : m + 1 < (j + 1) * (j + 2) / 2 + 1
    · exact ⟨j, by omega, hlt⟩
    · have hid1 : (j + 1) * (j + 1 + 1) = (j + 1) * (j + 2) := by ring
      have hid2 : (j + 1 + 1) * (j + 1 + 2) = (j + 1) * (j + 2) + 2 * j + 4 := by ring
      exact ⟨j + 1, by rw [hid1]; omega, by rw [hid2]; omega⟩

/-- Base value `ramseyClosedForm 1 = 3`. -/
theorem ramseyClosedForm_one : ramseyClosedForm 1 = 3 := by
  have hfl : ⌊(Real.sqrt (8 * ((1 : ℕ) : ℝ) - 7) + 3) / 2⌋ = (0 : ℕ) + 2 :=
    (ramseyFloor_eq_iff le_rfl).mpr ⟨by norm_num, by norm_num⟩
  dsimp [ramseyClosedForm]; push_cast at hfl ⊢; linarith

/-- Increment characterization of `ramseyClosedForm` (Step 2 of Theorem 5.1):
for $n \ge 2$, $\Delta f(n) = 2$ if $n = j(j+1)/2 + 1$ for some $j \ge 1$, and $1$ otherwise. -/
theorem ramseyClosedForm_sub_pred {n : ℕ} (hn : 2 ≤ n) :
    ramseyClosedForm n - ramseyClosedForm (n - 1) =
      by classical exact if ∃ j : ℕ, 1 ≤ j ∧ n = j * (j + 1) / 2 + 1 then 2 else 1 := by
  classical
  obtain ⟨j, hlo, hhi⟩ := exists_triangular_interval (by omega : 1 ≤ n)
  have hj1 : 1 ≤ j := by
    by_contra hj0
    obtain rfl : j = 0 := by omega
    norm_num at hhi
    omega
  have hfl_n : ⌊(Real.sqrt (8 * (n : ℝ) - 7) + 3) / 2⌋ = (j : ℤ) + 2 :=
    (ramseyFloor_eq_iff (by omega)).mpr ⟨hlo, hhi⟩
  rcases eq_or_lt_of_le hlo with heq | hgt
  · have hid : j * (j + 1) = (j - 1) * (j - 1 + 1) + 2 * j := by
      cases j with | zero => omega | succ _ => simp; ring
    have hjid1 : j - 1 + 1 = j := by omega
    have hjid2 : j - 1 + 2 = j + 1 := by omega
    have hfl_pred :
        ⌊(Real.sqrt (8 * ((n - 1 : ℕ) : ℝ) - 7) + 3) / 2⌋ = ((j - 1 : ℕ) : ℤ) + 2 :=
      (ramseyFloor_eq_iff (by omega)).mpr ⟨by omega, by rw [hjid1, hjid2]; omega⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨j, hj1, heq.symm⟩ h)]
    dsimp [ramseyClosedForm]; rw [hfl_n, hfl_pred]; omega
  · have hfl_pred : ⌊(Real.sqrt (8 * ((n - 1 : ℕ) : ℝ) - 7) + 3) / 2⌋ = (j : ℤ) + 2 :=
      (ramseyFloor_eq_iff (by omega)).mpr ⟨by omega, by omega⟩
    have hnoex : ¬ ∃ k : ℕ, 1 ≤ k ∧ n = k * (k + 1) / 2 + 1 := by
      rintro ⟨k, _, rfl⟩
      rcases le_or_gt k j with hle | _
      · have := Nat.mul_le_mul hle (by omega : k + 1 ≤ j + 1); omega
      · have := Nat.mul_le_mul (by omega : j + 1 ≤ k) (by omega : j + 2 ≤ k + 1); omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnoex)]
    dsimp [ramseyClosedForm]; rw [hfl_n, hfl_pred]; omega

/-- Range characterization of `ramseyClosedForm`: a positive integer $m \ge 1$ lies in the image
of `ramseyClosedForm` on $\{n \ge 1\}$ if and only if $m \ne j(j+1)/2 + 1$ for all $j \ge 0$. -/
theorem mem_range_ramseyClosedForm_iff {m : ℤ} (hm : 1 ≤ m) :
    (∃ n : ℕ, 1 ≤ n ∧ ramseyClosedForm n = m) ↔
      ∀ j : ℕ, j * (j + 1) / 2 + 1 ≠ m.toNat := by
  have hm_pos : 1 ≤ m.toNat := by omega
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn, rfl⟩ k hk
    obtain ⟨j, hlo, hhi⟩ := exists_triangular_interval hn
    have hfl := (ramseyFloor_eq_iff hn).mpr ⟨hlo, hhi⟩
    have hval : (ramseyClosedForm n).toNat = n + j + 2 := by
      dsimp [ramseyClosedForm]; rw [hfl]; omega
    rw [hval] at hk
    have htri1 : (j + 1) * (j + 2) = j * (j + 1) + 2 * (j + 1) := by ring
    have htri2 : (j + 2) * (j + 3) = (j + 1) * (j + 2) + 2 * (j + 2) := by ring
    rcases le_or_gt k (j + 1) with hle | _
    · have := Nat.mul_le_mul hle (by omega : k + 1 ≤ j + 2); omega
    · have := Nat.mul_le_mul (by omega : j + 2 ≤ k) (by omega : j + 3 ≤ k + 1); omega
  · intro havoid
    have hm_ne_one : m.toNat ≠ 1 := by have := havoid 0; simpa using this.symm
    obtain ⟨k, hlo, hhi⟩ := exists_triangular_interval hm_pos
    have hk1 : 1 ≤ k := by
      by_contra hk0
      obtain rfl : k = 0 := by omega
      norm_num at hhi
      omega
    have hm_gt : k * (k + 1) / 2 + 1 < m.toNat := by have := havoid k; omega
    set n := m.toNat - (k + 1)
    have htri1 : k * (k + 1) = (k - 1) * (k - 1 + 1) + 2 * k := by
      cases k with | zero => omega | succ _ => simp; ring
    have htri2 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
    have hk_id1 : k - 1 + 1 = k := by omega
    have hk_id2 : k - 1 + 2 = k + 1 := by omega
    have hn1 : 1 ≤ n := by omega
    have hfl : ⌊(Real.sqrt (8 * (n : ℝ) - 7) + 3) / 2⌋ = ((k - 1 : ℕ) : ℤ) + 2 :=
      (ramseyFloor_eq_iff hn1).mpr ⟨by omega, by rw [hk_id1, hk_id2]; omega⟩
    refine ⟨n, hn1, ?_⟩
    dsimp [ramseyClosedForm]; rw [hfl]; omega

/-- **Theorem 5.1 (`thm:ramsey`, closed form)**:
For all $n \ge 1$, $S(3, 1, 2)(n) = n + \left\lfloor \frac{\sqrt{8n - 7} + 3}{2} \right\rfloor$. -/
theorem cloitreSeq_ramsey_eq {n : ℕ} (hn : 1 ≤ n) :
    cloitreSeq 3 1 2 n = ramseyClosedForm n := by
  classical
  refine cloitreSeq_eq_of_miss_char (by norm_num : (2 : ℤ) ≤ 3)
    (P := fun m ↦ ∃ j : ℕ, m = j * (j + 1) / 2 + 1)
    ramseyClosedForm_one (fun m hm ↦ ?_) ?_ n hn
  · rw [ramseyClosedForm_sub_pred hm]; congr 1; apply propext
    refine ⟨fun ⟨j, _, heq⟩ ↦ ⟨j, heq⟩, fun ⟨j, heq⟩ ↦ ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · norm_num at heq; omega
    · exact ⟨j, hj1, heq⟩
  · intro m hm
    rw [mem_range_ramseyClosedForm_iff (by exact_mod_cast hm)]
    simp only [Int.toNat_natCast, not_exists]
    exact ⟨fun hall j heq ↦ hall j heq.symm, fun hno j heq ↦ hno j heq.symm⟩

/-- **Theorem 5.1 (`thm:ramsey`, image characterization)**:
A positive integer $m \ge 1$ lies in the image of $S(3, 1, 2)$ if and only if $m$ is not of the
form $j(j + 1)/2 + 1$ for any $j \ge 0$ (where $j = 0$ excludes $m = 1$, matching
$S(3, 1, 2)(1) = 3$, and $j \ge 1$ excludes the avoided integers $\ge 2$). -/
theorem mem_range_cloitreSeq_ramsey_iff {m : ℤ} (hm : 1 ≤ m) :
    (∃ n : ℕ, 1 ≤ n ∧ cloitreSeq 3 1 2 n = m) ↔
      ∀ j : ℕ, ((j * (j + 1) / 2 + 1 : ℕ) : ℤ) ≠ m := by
  have hiff : (∃ n : ℕ, 1 ≤ n ∧ cloitreSeq 3 1 2 n = m) ↔
      (∃ n : ℕ, 1 ≤ n ∧ ramseyClosedForm n = m) :=
    ⟨fun ⟨n, hn, h⟩ ↦ ⟨n, hn, (cloitreSeq_ramsey_eq hn).symm.trans h⟩,
     fun ⟨n, hn, h⟩ ↦ ⟨n, hn, (cloitreSeq_ramsey_eq hn).trans h⟩⟩
  rw [hiff, mem_range_ramseyClosedForm_iff hm]
  exact ⟨fun h j hc ↦ h j (by omega), fun h j hn ↦ h j (by omega)⟩

/-- **Clarification to Theorem 5.1 (`README.md#formalization-notes` §4)**: `1` is not in the image
of $S(3, 1, 2)$,
even though $1$ is not of the form $j(j + 1)/2 + 1$ for any $j \ge 1$
(it corresponds to $j = 0$). -/
theorem cloitreSeq_ramsey_one_not_mem :
    (¬ ∃ n : ℕ, 1 ≤ n ∧ cloitreSeq 3 1 2 n = 1) ∧
      (¬ ∃ j : ℕ, 1 ≤ j ∧ j * (j + 1) / 2 + 1 = 1) := by
  refine ⟨?_, ?_⟩
  · rw [mem_range_cloitreSeq_ramsey_iff le_rfl]
    intro h
    exact h 0 (by norm_num)
  · rintro ⟨j, hj1, heq⟩
    have := Nat.mul_le_mul hj1 (by omega : 2 ≤ j + 1)
    omega

/-- Triangular grid label $\mathrm{idx}(x, y) = \frac{y(y + 1)}{2} + x + 1$ for $0 \le x \le y$
(Figure 1, `fig:triangular`). -/
@[expose] def triangularGridIndex (x y : ℕ) : ℕ := y * (y + 1) / 2 + x + 1

/-- Definitional equality for `triangularGridIndex`. -/
theorem triangularGridIndex_def : triangularGridIndex = fun x y : ℕ ↦ y * (y + 1) / 2 + x + 1 := rfl
/-- Evaluation of `triangularGridIndex` at `(x, y)`. -/
@[simp] theorem triangularGridIndex_apply (x y : ℕ) :
    triangularGridIndex x y = y * (y + 1) / 2 + x + 1 := rfl

/-- **Figure 1 (`fig:triangular`)**: For $0 \le x \le y$, the grid point $(x, y)$ with label
$y(y + 1)/2 + x + 1$ belongs to the image of $S(3, 1, 2)$ if and only if $x > 0$; the left
boundary $x = 0$ enumerates the avoided values $1, 2, 4, 7, 11, \dots$. -/
theorem triangularGridIndex_mem_range_iff {x y : ℕ} (hxy : x ≤ y) :
    (∃ n : ℕ, 1 ≤ n ∧ cloitreSeq 3 1 2 n = (triangularGridIndex x y : ℤ)) ↔ 0 < x := by
  have hpos : (1 : ℤ) ≤ (triangularGridIndex x y : ℤ) := by
    dsimp [triangularGridIndex]; exact_mod_cast (by omega : 1 ≤ y * (y + 1) / 2 + x + 1)
  rw [mem_range_cloitreSeq_ramsey_iff hpos]
  refine ⟨?_, ?_⟩
  · intro hall
    by_contra hx0
    obtain rfl : x = 0 := by omega
    exact hall y (by simp)
  · intro hx j hcast
    have hnat : j * (j + 1) / 2 + 1 = y * (y + 1) / 2 + x + 1 := by
      dsimp [triangularGridIndex] at hcast; exact_mod_cast hcast
    have htri : (y + 1) * (y + 2) = y * (y + 1) + 2 * (y + 1) := by ring
    rcases le_or_gt j y with hle | _
    · have := Nat.mul_le_mul hle (by omega : j + 1 ≤ y + 1); omega
    · have := Nat.mul_le_mul (by omega : y + 1 ≤ j) (by omega : y + 2 ≤ j + 1); omega

/-! ## Theorem 5.2: Thumbtack Sequence $S(4, 1, 2)$ (OEIS A217334) -/

/-- Closed-form expression $g(n) = n + \lfloor \sqrt{4n - 3} \rfloor + 2$ for the thumbtack
sequence $S(4, 1, 2)$ (Theorem 5.2). -/
@[expose] noncomputable def thumbtackClosedForm (n : ℕ) : ℤ :=
  (n : ℤ) + ⌊Real.sqrt (4 * (n : ℝ) - 3)⌋ + 2

/-- Definitional equality for `thumbtackClosedForm`. -/
theorem thumbtackClosedForm_def :
    thumbtackClosedForm = fun n : ℕ ↦ (n : ℤ) + ⌊Real.sqrt (4 * (n : ℝ) - 3)⌋ + 2 := rfl
/-- Evaluation of `thumbtackClosedForm` at `n`. -/
@[simp] theorem thumbtackClosedForm_apply (n : ℕ) :
    thumbtackClosedForm n = (n : ℤ) + ⌊Real.sqrt (4 * (n : ℝ) - 3)⌋ + 2 := rfl

private theorem sq_mod_four_le_one (m : ℕ) : m ^ 2 % 4 ≤ 1 := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega

private theorem thumbtackFloor_eq_iff {n m : ℕ} (hn : 1 ≤ n) :
    ⌊Real.sqrt (4 * (n : ℝ) - 3)⌋ = (m : ℤ) ↔
      m ^ 2 / 4 + 1 ≤ n ∧ n < (m + 1) ^ 2 / 4 + 1 := by
  have hn_pos : (0 : ℝ) ≤ 4 * (n : ℝ) - 3 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [Int.floor_eq_iff]; refine and_congr ?_ ?_
  · change ((m : ℕ) : ℝ) ≤ Real.sqrt (4 * (n : ℝ) - 3) ↔ m ^ 2 / 4 + 1 ≤ n
    rw [← Real.sqrt_sq (Nat.cast_nonneg m), Real.sqrt_le_sqrt_iff hn_pos]
    have hcast : ((m : ℝ) ^ 2 ≤ 4 * (n : ℝ) - 3) ↔
        ((m ^ 2 + 3 : ℕ) : ℝ) ≤ ((4 * n : ℕ) : ℝ) := by
      push_cast; constructor <;> intro h <;> linarith
    rw [hcast, Nat.cast_le]; have := sq_mod_four_le_one m; omega
  · have h1 : Real.sqrt (4 * (n : ℝ) - 3) < ((m : ℤ) : ℝ) + 1 ↔
        Real.sqrt (4 * (n : ℝ) - 3) < ((m + 1 : ℕ) : ℝ) := by
      push_cast; constructor <;> intro h <;> linarith
    rw [h1, ← Real.sqrt_sq (Nat.cast_nonneg (m + 1)), Real.sqrt_lt_sqrt_iff hn_pos]
    have hcast : (4 * (n : ℝ) - 3 < ((m + 1 : ℕ) : ℝ) ^ 2) ↔
        ((4 * n : ℕ) : ℝ) < (((m + 1) ^ 2 + 3 : ℕ) : ℝ) := by
      push_cast; constructor <;> intro h <;> linarith
    rw [hcast, Nat.cast_lt]; have := sq_mod_four_le_one (m + 1); omega

private theorem exists_quarter_sq_interval {n : ℕ} (hn : 1 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ m ^ 2 / 4 + 1 ≤ n ∧ n < (m + 1) ^ 2 / 4 + 1 := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, le_rfl, by norm_num, by norm_num⟩
  | succ k hk ih =>
    obtain ⟨m, hm1, hlo, hhi⟩ := ih
    by_cases hlt : k + 1 < (m + 1) ^ 2 / 4 + 1
    · exact ⟨m, hm1, by omega, hlt⟩
    · have hid : (m + 1 + 1) ^ 2 = (m + 1) ^ 2 + 2 * m + 3 := by ring
      exact ⟨m + 1, by omega, by omega, by omega⟩

/-- Interval evaluation of `thumbtackClosedForm`: when
$\lfloor m^2 / 4 \rfloor + 1 \le n < \lfloor (m + 1)^2 / 4 \rfloor + 1$,
we have $g(n) = n + m + 2$. -/
theorem thumbtackClosedForm_eq_of_bounds {n m : ℕ}
    (hlo : m ^ 2 / 4 + 1 ≤ n) (hhi : n < (m + 1) ^ 2 / 4 + 1) :
    thumbtackClosedForm n = (n : ℤ) + (m : ℤ) + 2 := by
  have hn : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hlo
  rw [thumbtackClosedForm_apply, (thumbtackFloor_eq_iff hn).mpr ⟨hlo, hhi⟩]

/-- Base value `thumbtackClosedForm 1 = 4`. -/
theorem thumbtackClosedForm_one : thumbtackClosedForm 1 = 4 := by
  have hfl : ⌊Real.sqrt (4 * ((1 : ℕ) : ℝ) - 3)⌋ = (1 : ℕ) :=
    (thumbtackFloor_eq_iff le_rfl).mpr ⟨by norm_num, by norm_num⟩
  dsimp [thumbtackClosedForm]; push_cast at hfl ⊢; linarith

/-- Increment characterization of `thumbtackClosedForm` (Step 2 of Theorem 5.2):
for $n \ge 2$, $\Delta g(n) = 2$ if $n = \lfloor k^2 / 4 \rfloor + 1$ for some $k \ge 2$,
and $1$ otherwise. -/
theorem thumbtackClosedForm_sub_pred {n : ℕ} (hn : 2 ≤ n) :
    thumbtackClosedForm n - thumbtackClosedForm (n - 1) =
      by classical exact if ∃ k : ℕ, 2 ≤ k ∧ n = k ^ 2 / 4 + 1 then 2 else 1 := by
  classical
  obtain ⟨m, hm1, hlo, hhi⟩ := exists_quarter_sq_interval (by omega : 1 ≤ n)
  have hm2 : 2 ≤ m := by
    by_contra hlt2
    obtain rfl : m = 1 := by omega
    norm_num at hhi
    omega
  have hfl_n : ⌊Real.sqrt (4 * (n : ℝ) - 3)⌋ = (m : ℤ) :=
    (thumbtackFloor_eq_iff (by omega)).mpr ⟨hlo, hhi⟩
  rcases eq_or_lt_of_le hlo with heq | hgt
  · have hid : m ^ 2 + 1 = (m - 1) ^ 2 + 2 * m := by
      cases m with | zero => omega | succ _ => simp; ring
    have hmid : m - 1 + 1 = m := by omega
    have hmod1 := sq_mod_four_le_one m; have hmod2 := sq_mod_four_le_one (m - 1)
    have hfl_pred : ⌊Real.sqrt (4 * ((n - 1 : ℕ) : ℝ) - 3)⌋ = ((m - 1 : ℕ) : ℤ) :=
      (thumbtackFloor_eq_iff (by omega)).mpr ⟨by omega, by rw [hmid]; omega⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m, hm2, heq.symm⟩ h)]
    dsimp [thumbtackClosedForm]; rw [hfl_n, hfl_pred]; omega
  · have hfl_pred : ⌊Real.sqrt (4 * ((n - 1 : ℕ) : ℝ) - 3)⌋ = (m : ℤ) :=
      (thumbtackFloor_eq_iff (by omega)).mpr ⟨by omega, by omega⟩
    have hnoex : ¬ ∃ k : ℕ, 2 ≤ k ∧ n = k ^ 2 / 4 + 1 := by
      rintro ⟨k, _, rfl⟩
      rcases le_or_gt k m with hle | _
      · have := Nat.pow_le_pow_left hle 2; omega
      · have := Nat.pow_le_pow_left (by omega : m + 1 ≤ k) 2; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnoex)]
    dsimp [thumbtackClosedForm]; rw [hfl_n, hfl_pred]; omega

/-- Range characterization of `thumbtackClosedForm`: a positive integer $m \ge 1$ lies in the
image of `thumbtackClosedForm` on $\{n \ge 1\}$ if and only if $m \ne \lfloor k^2 / 4 \rfloor + 1$
for all $k \ge 1$. -/
theorem mem_range_thumbtackClosedForm_iff {m : ℤ} (hm : 1 ≤ m) :
    (∃ n : ℕ, 1 ≤ n ∧ thumbtackClosedForm n = m) ↔
      ∀ k : ℕ, 1 ≤ k → ((k ^ 2 / 4 + 1 : ℕ) : ℤ) ≠ m := by
  have hm_pos : 1 ≤ m.toNat := by omega
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn, rfl⟩ k _ hk
    obtain ⟨j, _, hlo, hhi⟩ := exists_quarter_sq_interval hn
    have hfl := (thumbtackFloor_eq_iff hn).mpr ⟨hlo, hhi⟩
    have hval : (thumbtackClosedForm n).toNat = n + j + 2 := by
      dsimp [thumbtackClosedForm]; rw [hfl]; omega
    have hk_nat : k ^ 2 / 4 + 1 = (thumbtackClosedForm n).toNat := by
      have htn := congrArg Int.toNat hk; rwa [Int.toNat_natCast] at htn
    rw [hval] at hk_nat
    have hsq1 : (j + 2) ^ 2 = j ^ 2 + 4 * j + 4 := by ring
    have hsq2 : (j + 3) ^ 2 = (j + 1) ^ 2 + 4 * j + 8 := by ring
    rcases le_or_gt k (j + 2) with hle | _
    · have := Nat.pow_le_pow_left hle 2; omega
    · have := Nat.pow_le_pow_left (by omega : j + 3 ≤ k) 2; omega
  · intro havoid
    have hm_ge4 : 4 ≤ m.toNat := by
      have h1 := havoid 1 (by norm_num); have h2 := havoid 2 (by norm_num)
      have h3 := havoid 3 (by norm_num); omega
    obtain ⟨k, hk1, hlo, hhi⟩ := exists_quarter_sq_interval hm_pos
    have hk3 : 3 ≤ k := by
      by_contra hlt3
      have := Nat.pow_le_pow_left (by omega : k + 1 ≤ 3) 2
      norm_num at this
      omega
    have hm_gt : k ^ 2 / 4 + 1 < m.toNat := by have := havoid k hk1; omega
    set n := m.toNat - k
    have hsq1 : k ^ 2 = (k - 2) ^ 2 + (k - 1) * 4 := by
      rcases Nat.exists_eq_add_of_le hk3 with ⟨r, rfl⟩
      rw [show 3 + r - 2 = r + 1 by omega, show 3 + r - 1 = r + 2 by omega]; ring
    have hdiv1 : k ^ 2 / 4 = (k - 2) ^ 2 / 4 + (k - 1) := by
      rw [hsq1, Nat.add_mul_div_right _ _ (by norm_num)]
    have hsq2 : (k + 1) ^ 2 = (k - 1) ^ 2 + k * 4 := by
      rcases Nat.exists_eq_add_of_le hk3 with ⟨r, rfl⟩
      rw [show 3 + r - 1 = r + 2 by omega]; ring
    have hdiv2 : (k + 1) ^ 2 / 4 = (k - 1) ^ 2 / 4 + k := by
      rw [hsq2, Nat.add_mul_div_right _ _ (by norm_num)]
    have hlo_n : (k - 2) ^ 2 / 4 + 1 ≤ n := by omega
    have hhi_n : n < (k - 1) ^ 2 / 4 + 1 := by omega
    have hn1 : 1 ≤ n := by omega
    have hfl : ⌊Real.sqrt (4 * (n : ℝ) - 3)⌋ = ((k - 2 : ℕ) : ℤ) :=
      (thumbtackFloor_eq_iff hn1).mpr
        ⟨hlo_n, by rw [show k - 2 + 1 = k - 1 by omega]; exact hhi_n⟩
    refine ⟨n, hn1, ?_⟩
    dsimp [thumbtackClosedForm]; rw [hfl]; omega

/-- **Theorem 5.2 (`thm:thumbtacks`, closed form)**:
For all $n \ge 1$, $S(4, 1, 2)(n) = n + \lfloor \sqrt{4n - 3} \rfloor + 2$. -/
theorem cloitreSeq_thumbtack_eq {n : ℕ} (hn : 1 ≤ n) :
    cloitreSeq 4 1 2 n = thumbtackClosedForm n := by
  classical
  refine cloitreSeq_eq_of_miss_char (by norm_num : (2 : ℤ) ≤ 4)
    (P := fun m ↦ ∃ k : ℕ, 1 ≤ k ∧ m = k ^ 2 / 4 + 1)
    thumbtackClosedForm_one (fun m hm ↦ ?_) ?_ n hn
  · rw [thumbtackClosedForm_sub_pred hm]; congr 1; apply propext
    refine ⟨fun ⟨k, hk2, heq⟩ ↦ ⟨k, by omega, heq⟩, fun ⟨k, hk1, heq⟩ ↦ ?_⟩
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · norm_num at heq; omega
    · exact ⟨k, hk2, heq⟩
  · intro m hm
    rw [mem_range_thumbtackClosedForm_iff (by exact_mod_cast hm)]
    simp only [not_exists, not_and]
    exact ⟨fun hall k hk1 heq ↦ hall k hk1 (by exact_mod_cast heq.symm),
      fun hno k hk1 heq ↦ hno k hk1 (by exact_mod_cast heq.symm)⟩

/-- **Theorem 5.2 (`thm:thumbtacks`, image characterization)**:
A positive integer $m \ge 1$ lies in the image of $S(4, 1, 2)$ if and only if $m$ is not of the
form $\lfloor k^2 / 4 \rfloor + 1$ for any $k \ge 1$. -/
theorem mem_range_cloitreSeq_thumbtack_iff {m : ℤ} (hm : 1 ≤ m) :
    (∃ n : ℕ, 1 ≤ n ∧ cloitreSeq 4 1 2 n = m) ↔
      ∀ k : ℕ, 1 ≤ k → ((k ^ 2 / 4 + 1 : ℕ) : ℤ) ≠ m := by
  have hiff : (∃ n : ℕ, 1 ≤ n ∧ cloitreSeq 4 1 2 n = m) ↔
      (∃ n : ℕ, 1 ≤ n ∧ thumbtackClosedForm n = m) :=
    ⟨fun ⟨n, hn, h⟩ ↦ ⟨n, hn, (cloitreSeq_thumbtack_eq hn).symm.trans h⟩,
     fun ⟨n, hn, h⟩ ↦ ⟨n, hn, (cloitreSeq_thumbtack_eq hn).trans h⟩⟩
  rw [hiff, mem_range_thumbtackClosedForm_iff hm]

end Papers.arxiv_2506_18103
