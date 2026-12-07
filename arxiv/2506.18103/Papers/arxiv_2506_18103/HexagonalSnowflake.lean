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
public import Papers.arxiv_2506_18103.VanishingDiscriminant

/-!
# Hexagonal Lattice Sequence $S(5, 1, 2)$ (Theorem 5.3 and Figure 3)

Formalizes Section 5.3 (`subsec:S512`) of Benoit Cloitre, *A study of a family of self-referential
sequences* (`arXiv:2506.18103v2`), covering:
- **Theorem 5.3 (`thm:hexagonal`)**: Shell-based closed form of the hexagonal lattice sequence
  $S(5, 1, 2)$ (OEIS A080353) and exact characterization of its image;
- **Figure 3 (`fig:hex`)**: Classification of primary misses $H_k = \frac{3k(k - 1)}{2} + 1$,
  secondary misses $H_k + k, H_k + 2k$, and sequence hits on $[1, 19]$.
-/

public section

namespace Papers.arxiv_2506_18103

/-- Hexagonal shell index $m(n) = \left\lceil \frac{-1 + \sqrt{1 + 8n / 3}}{2} \right\rceil$
governing $S(5, 1, 2)$ (Theorem 5.3). -/
@[expose] noncomputable def hexLayer (n : ℕ) : ℤ :=
  ⌈(-1 + Real.sqrt (1 + 8 * (n : ℝ) / 3)) / 2⌉

/-- Definitional equality for `hexLayer`. -/
theorem hexLayer_def : hexLayer = fun n : ℕ ↦ ⌈(-1 + Real.sqrt (1 + 8 * (n : ℝ) / 3)) / 2⌉ := rfl

/-- Evaluation of `hexLayer` at `n`. -/
@[simp] theorem hexLayer_apply (n : ℕ) :
    hexLayer n = ⌈(-1 + Real.sqrt (1 + 8 * (n : ℝ) / 3)) / 2⌉ := rfl

/-- Closed-form expression
$$h(n) = n + 3m + 1 + \left\lfloor \frac{n - 1 - \frac{3m(m - 1)}{2}}{m} \right\rfloor,
\qquad m = \mathrm{hexLayer}(n),$$
for the hexagonal lattice sequence $S(5, 1, 2)$ (Theorem 5.3). -/
@[expose] noncomputable def hexClosedForm (n : ℕ) : ℤ :=
  let m := hexLayer n
  (n : ℤ) + 3 * m + 1 + ⌊((n : ℝ) - 1 - 3 * (m : ℝ) * ((m : ℝ) - 1) / 2) / (m : ℝ)⌋

/-- Definitional equality for `hexClosedForm`. -/
theorem hexClosedForm_def :
    hexClosedForm = fun n : ℕ ↦
      let m := hexLayer n
      (n : ℤ) + 3 * m + 1 + ⌊((n : ℝ) - 1 - 3 * (m : ℝ) * ((m : ℝ) - 1) / 2) / (m : ℝ)⌋ := rfl

/-- Evaluation of `hexClosedForm` at `n`. -/
@[simp] theorem hexClosedForm_apply (n : ℕ) :
    hexClosedForm n =
      let m := hexLayer n
      (n : ℤ) + 3 * m + 1 + ⌊((n : ℝ) - 1 - 3 * (m : ℝ) * ((m : ℝ) - 1) / 2) / (m : ℝ)⌋ := rfl

/-- Primary hexagonal miss index $H_k = \frac{3k(k - 1)}{2} + 1$ for $k \ge 1$
(Section 5.3 and Figure 3, `fig:hex`). -/
@[expose] def hexPrimaryMiss (k : ℕ) : ℕ := 3 * k * (k - 1) / 2 + 1

/-- Definitional equality for `hexPrimaryMiss`. -/
theorem hexPrimaryMiss_def : hexPrimaryMiss = fun k : ℕ ↦ 3 * k * (k - 1) / 2 + 1 := rfl

/-- Evaluation of `hexPrimaryMiss` at `k`. -/
@[simp] theorem hexPrimaryMiss_apply (k : ℕ) : hexPrimaryMiss k = 3 * k * (k - 1) / 2 + 1 := rfl

/-- Shell equivalence for `hexLayer` (Theorem 5.3): for $m \ge 1$,
$\mathrm{hexLayer}(n) = m \iff \frac{3m(m - 1)}{2} + 1 \le n \le \frac{3m(m + 1)}{2}$. -/
theorem hexLayer_eq_iff {n m : ℕ} (hm : 1 ≤ m) :
    hexLayer n = (m : ℤ) ↔
      3 * m * (m - 1) / 2 + 1 ≤ n ∧ n ≤ 3 * m * (m + 1) / 2 := by
  dsimp [hexLayer]; rw [Int.ceil_eq_iff]; refine and_congr ?_ ?_
  · have h1 : ((m : ℤ) : ℝ) - 1 < (-1 + Real.sqrt (1 + 8 * (n : ℝ) / 3)) / 2 ↔
        ((2 * m - 1 : ℕ) : ℝ) < Real.sqrt (1 + 8 * (n : ℝ) / 3) := by
      have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * ((m : ℤ) : ℝ) - 1 := by
        rcases Nat.exists_eq_add_of_le hm with ⟨k, rfl⟩
        rw [show 2 * (1 + k) - 1 = 2 * k + 1 by omega]; push_cast; ring
      rw [hcast]; constructor <;> intro h <;> linarith
    rw [h1, ← Real.sqrt_sq (Nat.cast_nonneg (2 * m - 1)), Real.sqrt_lt_sqrt_iff (sq_nonneg _)]
    have hcast : (((2 * m - 1 : ℕ) : ℝ) ^ 2 < 1 + 8 * (n : ℝ) / 3) ↔
        ((3 * (2 * m - 1) ^ 2 : ℕ) : ℝ) < ((3 + 8 * n : ℕ) : ℝ) := by
      push_cast; constructor <;> intro h <;> linarith
    rw [hcast, Nat.cast_lt]
    have hsq : (2 * m - 1) ^ 2 = 4 * (m * (m - 1)) + 1 := by
      rcases Nat.exists_eq_add_of_le hm with ⟨k, rfl⟩
      rw [show 2 * (1 + k) - 1 = 2 * k + 1 by omega]; simp only [Nat.add_sub_cancel_left]; ring
    have h3 : 3 * m * (m - 1) = 3 * (m * (m - 1)) := by ring
    omega
  · have h1 : (-1 + Real.sqrt (1 + 8 * (n : ℝ) / 3)) / 2 ≤ ((m : ℤ) : ℝ) ↔
        Real.sqrt (1 + 8 * (n : ℝ) / 3) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
      push_cast; constructor <;> intro h <;> linarith
    rw [h1, ← Real.sqrt_sq (Nat.cast_nonneg (2 * m + 1)), Real.sqrt_le_sqrt_iff (sq_nonneg _)]
    have hcast : (1 + 8 * (n : ℝ) / 3 ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 2) ↔
        ((3 + 8 * n : ℕ) : ℝ) ≤ ((3 * (2 * m + 1) ^ 2 : ℕ) : ℝ) := by
      push_cast; constructor <;> intro h <;> linarith
    rw [hcast, Nat.cast_le]
    have hsq : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    have h3 : 3 * m * (m + 1) = 3 * (m * (m + 1)) := by ring
    omega

private theorem hexPrimaryMiss_step {m : ℕ} (hm : 1 ≤ m) :
    hexPrimaryMiss m + 3 * m = 3 * m * (m + 1) / 2 + 1 ∧
      hexPrimaryMiss (m + 1) = hexPrimaryMiss m + 3 * m := by
  dsimp [hexPrimaryMiss]; rcases Nat.exists_eq_add_of_le hm with ⟨k, rfl⟩
  simp only [Nat.add_sub_cancel_left]
  have h1 : 3 * (1 + k) * k + 6 * (1 + k) = 3 * (1 + k) * (1 + k + 1) := by ring
  have h2 : 3 * (1 + k + 1) * (1 + k) = 3 * (1 + k) * (1 + k + 1) := by ring
  omega

private theorem nat_div_eq_of_bounds {a b q : ℕ} (hb : 0 < b) (hlo : q * b ≤ a)
    (hhi : a < (q + 1) * b) : a / b = q := by
  have hmul : (q + 1) * b = q * b + b := by ring
  have hsub : a = (a - q * b) + q * b := by omega
  rw [hsub, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt (by omega), zero_add]

private theorem exists_hex_shell {n : ℕ} (hn : 1 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ hexPrimaryMiss m ≤ n ∧ n ≤ 3 * m * (m + 1) / 2 := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, le_rfl, by simp, by norm_num⟩
  | succ k hk ih =>
    obtain ⟨m, hm1, hlo, hhi⟩ := ih
    by_cases hle : k + 1 ≤ 3 * m * (m + 1) / 2
    · exact ⟨m, hm1, by omega, hle⟩
    · obtain ⟨hstep1, hstep2⟩ := hexPrimaryMiss_step hm1
      have h3a : 3 * m * (m + 1) = 3 * (m * (m + 1)) := by ring
      have h3b : 3 * (m + 1) * (m + 1 + 1) = 3 * (m * (m + 1)) + 6 * m + 6 := by ring
      exact ⟨m + 1, by omega, by omega, by omega⟩

private theorem floor_natCast_div {r m : ℕ} (hm : 1 ≤ m) :
    ⌊(r : ℝ) / (m : ℝ)⌋ = ((r / m : ℕ) : ℤ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [Int.floor_eq_iff]
  refine ⟨(le_div_iff₀ hm_pos).mpr (by exact_mod_cast Nat.div_mul_le_self r m), ?_⟩
  rw [div_lt_iff₀ hm_pos]; have := Nat.lt_div_mul_add (by omega : 0 < m) (a := r)
  exact_mod_cast (by linarith : r < (r / m + 1) * m)

private theorem hexClosedForm_eq_of_shell {n m : ℕ} (hm : 1 ≤ m)
    (hlo : hexPrimaryMiss m ≤ n) (hhi : n ≤ 3 * m * (m + 1) / 2) :
    hexClosedForm n =
      (n : ℤ) + 3 * (m : ℤ) + 1 + (((n - hexPrimaryMiss m) / m : ℕ) : ℤ) := by
  have hlayer : hexLayer n = (m : ℤ) := (hexLayer_eq_iff hm).mpr ⟨hlo, hhi⟩
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hnum : ((n : ℝ) - 1 - 3 * (m : ℝ) * ((m : ℝ) - 1) / 2) / (m : ℝ) =
      ((n - hexPrimaryMiss m : ℕ) : ℝ) / (m : ℝ) := by
    have hcast_n : ((n - hexPrimaryMiss m : ℕ) : ℝ) = (n : ℝ) - (hexPrimaryMiss m : ℝ) :=
      Nat.cast_sub hlo
    have h2 : 2 * (3 * m * (m - 1) / 2) = 3 * m * (m - 1) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show k + k = 2 * k by ring]
        have hmul : 3 * (2 * k) * (2 * k - 1) = 2 * (3 * k * (2 * k - 1)) := by ring
        omega
      · have hmul : 3 * (2 * k + 1) * (2 * k + 1 - 1) = 2 * (3 * (2 * k + 1) * k) := by
          simp only [Nat.add_sub_cancel]; ring
        omega
    have hcast_H : 2 * (hexPrimaryMiss m : ℝ) = 2 + 3 * (m : ℝ) * ((m : ℝ) - 1) := by
      have hsub_m : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; norm_num
      have hcast_2 : 2 * ((3 * m * (m - 1) / 2 : ℕ) : ℝ) = 3 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
        exact_mod_cast h2
      rw [hsub_m] at hcast_2; dsimp [hexPrimaryMiss]; push_cast; linarith [hcast_2]
    rw [hcast_n]; field_simp; linarith
  rw [hexClosedForm_apply, hlayer]; simp only [Int.cast_natCast]; rw [hnum, floor_natCast_div hm]

/-- Base value `hexClosedForm 1 = 5`. -/
theorem hexClosedForm_one : hexClosedForm 1 = 5 := by
  have h := hexClosedForm_eq_of_shell (n := 1) le_rfl (by simp) (by norm_num); rw [h]; simp

/-- Increment characterization of `hexClosedForm` (Theorem 5.3):
for $n \ge 2$, $\Delta h(n) = 2$ if $n \in \{H_m, H_m + m, H_m + 2m\}$ for some $m \ge 1$,
and $1$ otherwise. -/
theorem hexClosedForm_sub_pred {n : ℕ} (hn : 2 ≤ n) :
    hexClosedForm n - hexClosedForm (n - 1) =
      by classical exact if ∃ m : ℕ, 1 ≤ m ∧
        (n = hexPrimaryMiss m ∨ n = hexPrimaryMiss m + m ∨ n = hexPrimaryMiss m + 2 * m)
      then 2 else 1 := by
  classical
  obtain ⟨m, hm1, hlo, hhi⟩ := exists_hex_shell (by omega : 1 ≤ n)
  obtain ⟨hH_step, _⟩ := hexPrimaryMiss_step hm1
  set r := n - hexPrimaryMiss m; have hr_lt : r < 3 * m := by omega
  have hn_val := hexClosedForm_eq_of_shell hm1 hlo hhi
  rcases eq_or_lt_of_le hlo with heq | hgt
  · have hm2 : 2 ≤ m := by
      by_contra hlt2
      have hm_eq : m = 1 := by omega
      rw [hm_eq] at heq; simp at heq; omega
    have hm1' : 1 ≤ m - 1 := by omega
    obtain ⟨hstep_prev1, hstep_prev2⟩ := hexPrimaryMiss_step hm1'
    have hmid : m - 1 + 1 = m := by omega
    rw [hmid] at hstep_prev1 hstep_prev2
    have hpred_val := hexClosedForm_eq_of_shell (n := n - 1) hm1' (by omega) (by rw [hmid]; omega)
    have hpred_div : (n - 1 - hexPrimaryMiss (m - 1)) / (m - 1) = 2 :=
      nat_div_eq_of_bounds (q := 2) (by omega) (by omega) (by omega)
    have hn_div : (n - hexPrimaryMiss m) / m = 0 := Nat.div_eq_of_lt (by omega)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m, hm1, Or.inl heq.symm⟩ h),
      hn_val, hpred_val, hn_div, hpred_div]; omega
  · have hpred_val := hexClosedForm_eq_of_shell (n := n - 1) hm1 (by omega) (by omega)
    by_cases hr_m : r = m
    · have hn_div : (n - hexPrimaryMiss m) / m = 1 :=
        nat_div_eq_of_bounds (q := 1) (by omega) (by omega) (by omega)
      have hpred_div : (n - 1 - hexPrimaryMiss m) / m = 0 := Nat.div_eq_of_lt (by omega)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m, hm1, Or.inr (Or.inl (by omega))⟩ h),
        hn_val, hpred_val, hn_div, hpred_div]; omega
    · by_cases hr_2m : r = 2 * m
      · have hn_div : (n - hexPrimaryMiss m) / m = 2 :=
          nat_div_eq_of_bounds (q := 2) (by omega) (by omega) (by omega)
        have hpred_div : (n - 1 - hexPrimaryMiss m) / m = 1 :=
          nat_div_eq_of_bounds (q := 1) (by omega) (by omega) (by omega)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m, hm1, Or.inr (Or.inr (by omega))⟩ h),
          hn_val, hpred_val, hn_div, hpred_div]; omega
      · have hdiv_eq : (n - hexPrimaryMiss m) / m = (n - 1 - hexPrimaryMiss m) / m := by
          rcases lt_trichotomy r m with hlt1 | heq1 | hgt1
          · rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
          · exact absurd heq1 hr_m
          · rcases lt_trichotomy r (2 * m) with hlt2 | heq2 | hgt2
            · rw [nat_div_eq_of_bounds (q := 1) (by omega) (by omega) (by omega),
                nat_div_eq_of_bounds (q := 1) (by omega) (by omega) (by omega)]
            · exact absurd heq2 hr_2m
            · rw [nat_div_eq_of_bounds (q := 2) (by omega) (by omega) (by omega),
                nat_div_eq_of_bounds (q := 2) (by omega) (by omega) (by omega)]
        have hnoex : ¬ ∃ k : ℕ, 1 ≤ k ∧
            (n = hexPrimaryMiss k ∨ n = hexPrimaryMiss k + k ∨ n = hexPrimaryMiss k + 2 * k) := by
          rintro ⟨k, hk1, hcase⟩; obtain ⟨hk_step, _⟩ := hexPrimaryMiss_step hk1
          have hlay_m := (hexLayer_eq_iff hm1).mpr ⟨hlo, hhi⟩
          have hk_bds : 3 * k * (k - 1) / 2 + 1 ≤ n ∧ n ≤ 3 * k * (k + 1) / 2 := by
            dsimp [hexPrimaryMiss] at hk_step hcase; omega
          have hmk : m = k := by
            have : (m : ℤ) = (k : ℤ) := hlay_m.symm.trans ((hexLayer_eq_iff hk1).mpr hk_bds)
            exact_mod_cast this
          subst hmk; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnoex), hn_val, hpred_val, hdiv_eq]; omega

/-- Range characterization of `hexClosedForm`: a positive integer $m \ge 1$ lies in the image
of `hexClosedForm` on $\{n \ge 1\}$ if and only if $m \notin \{H_k, H_k + k, H_k + 2k\}$
for all $k \ge 1$. -/
theorem mem_range_hexClosedForm_iff {m : ℤ} (hm : 1 ≤ m) :
    (∃ n : ℕ, 1 ≤ n ∧ hexClosedForm n = m) ↔
      ¬ ∃ k : ℕ, 1 ≤ k ∧
        (m = (hexPrimaryMiss k : ℤ) ∨
         m = (hexPrimaryMiss k : ℤ) + (k : ℤ) ∨
         m = (hexPrimaryMiss k : ℤ) + 2 * (k : ℤ)) := by
  have hm_pos : 1 ≤ m.toNat := by omega
  have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn, rfl⟩ ⟨k, hk1, hcase⟩
    obtain ⟨j, hj1, hlo, hhi⟩ := exists_hex_shell hn
    have hval := hexClosedForm_eq_of_shell hj1 hlo hhi
    set M := (hexClosedForm n).toNat
    have hM_eq : M = n + 3 * j + 1 + (n - hexPrimaryMiss j) / j := by
      change (hexClosedForm n).toNat = _; rw [hval]; omega
    obtain ⟨hstep_j, hH_j1⟩ := hexPrimaryMiss_step hj1
    obtain ⟨hstep_j1, _⟩ := hexPrimaryMiss_step (by omega : 1 ≤ j + 1)
    have hdiv_le : (n - hexPrimaryMiss j) / j ≤ 2 := by
      have : (n - hexPrimaryMiss j) / j < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      omega
    have hmem_shell : 3 * (j + 1) * (j + 1 - 1) / 2 + 1 ≤ M ∧
        M ≤ 3 * (j + 1) * (j + 1 + 1) / 2 := by
      have hlo_M : 3 * j * (j + 1) / 2 + 1 ≤ M := by
        calc 3 * j * (j + 1) / 2 + 1
            = hexPrimaryMiss j + 3 * j := hstep_j.symm
          _ ≤ n + 3 * j + 1 + (n - hexPrimaryMiss j) / j :=
              Nat.le_trans (Nat.add_le_add_right hlo (3 * j))
                (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))
          _ = M := hM_eq.symm
      have hhi_M : M ≤ 3 * (j + 1) * (j + 1 + 1) / 2 := by
        rw [← Nat.add_le_add_iff_right (n := 1), ← hstep_j1, hH_j1]; omega
      rw [show 3 * (j + 1) * (j + 1 - 1) = 3 * j * (j + 1) by simp only [Nat.add_sub_cancel]; ring]
      exact ⟨hlo_M, hhi_M⟩
    have hlay_j1 := (hexLayer_eq_iff (by omega : 1 ≤ j + 1)).mpr hmem_shell
    obtain ⟨hk_step, _⟩ := hexPrimaryMiss_step hk1
    have hcase_nat : M = hexPrimaryMiss k ∨ M = hexPrimaryMiss k + k ∨
        M = hexPrimaryMiss k + 2 * k := by
      rcases hcase with h | h | h <;> [left; (right; left); (right; right)] <;> omega
    have hM_k : 3 * k * (k - 1) / 2 + 1 ≤ M ∧ M ≤ 3 * k * (k + 1) / 2 := by
      dsimp [hexPrimaryMiss] at hk_step hcase_nat; omega
    have hlay_k := (hexLayer_eq_iff hk1).mpr hM_k
    have hkj : k = j + 1 := by
      have hcast : (k : ℤ) = ((j + 1 : ℕ) : ℤ) := by push_cast; exact hlay_k.symm.trans hlay_j1
      exact_mod_cast hcast
    subst hkj; rw [hH_j1] at hcase_nat
    set r := n - hexPrimaryMiss j
    have hM_r : M = hexPrimaryMiss j + r + 3 * j + 1 + r / j := by omega
    rcases lt_trichotomy r j with hlt1 | heq1 | hgt1
    · have h0 : r / j = 0 := Nat.div_eq_of_lt hlt1; omega
    · have h1 : r / j = 1 := by rw [heq1, Nat.div_self (by omega)]
      omega
    · rcases lt_trichotomy r (2 * j) with hlt2 | heq2 | hgt2
      · have h1 := nat_div_eq_of_bounds (a := r) (b := j) (q := 1) (by omega) (by omega) (by omega)
        omega
      · have h2 := nat_div_eq_of_bounds (a := r) (b := j) (q := 2) (by omega) (by omega) (by omega)
        omega
      · have h2 := nat_div_eq_of_bounds (a := r) (b := j) (q := 2) (by omega) (by omega) (by omega)
        omega
  · intro havoid
    have hm_ge5 : 5 ≤ m.toNat := by
      have h1 : ¬ (m = (hexPrimaryMiss 1 : ℤ) ∨ m = (hexPrimaryMiss 1 : ℤ) + 1 ∨
          m = (hexPrimaryMiss 1 : ℤ) + 2 * 1) := fun h ↦ havoid ⟨1, le_rfl, h⟩
      have h2 : ¬ (m = (hexPrimaryMiss 2 : ℤ) ∨ m = (hexPrimaryMiss 2 : ℤ) + 2 ∨
          m = (hexPrimaryMiss 2 : ℤ) + 2 * 2) := fun h ↦ havoid ⟨2, by norm_num, h⟩
      simp at h1 h2; omega
    obtain ⟨k, hk1, hlo, hhi⟩ := exists_hex_shell hm_pos
    have hk2 : 2 ≤ k := by
      by_contra hlt2
      have hk_eq : k = 1 := by omega
      rw [hk_eq] at hhi; norm_num at hhi; omega
    have hnot_k : m.toNat ≠ hexPrimaryMiss k ∧
        m.toNat ≠ hexPrimaryMiss k + k ∧ m.toNat ≠ hexPrimaryMiss k + 2 * k := by
      have hk_or : ¬ (m = (hexPrimaryMiss k : ℤ) ∨ m = (hexPrimaryMiss k : ℤ) + k ∨
          m = (hexPrimaryMiss k : ℤ) + 2 * k) := fun h ↦ havoid ⟨k, hk1, h⟩
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> apply hk_or <;> omega
    set j := k - 1; have hj1 : 1 ≤ j := by omega
    obtain ⟨hH_step_j, hH_k⟩ := hexPrimaryMiss_step hj1
    have hjk : j + 1 = k := by omega
    rw [← hjk] at hlo hhi hnot_k
    obtain ⟨hH_step_k, _⟩ := hexPrimaryMiss_step (by omega : 1 ≤ j + 1)
    rw [hH_k] at hlo hnot_k hH_step_k
    dsimp [hexPrimaryMiss] at hH_step_j hlo hhi hnot_k hH_step_k
    set s := m.toNat - (3 * j * (j - 1) / 2 + 1 + 3 * j)
    have hs_lt : s < 3 * (j + 1) := by omega
    have hs_ne : s ≠ 0 ∧ s ≠ j + 1 ∧ s ≠ 2 * (j + 1) := by omega
    let q := if s < j + 1 then 0 else if s < 2 * (j + 1) then 1 else 2
    have hq_def : q = if s < j + 1 then 0 else if s < 2 * (j + 1) then 1 else 2 := rfl
    let n := m.toNat - (3 * j + 1 + q)
    have hn_def : n = m.toNat - (3 * j + 1 + q) := rfl
    have hn_lo : hexPrimaryMiss j ≤ n := by
      dsimp [hexPrimaryMiss]; rw [hn_def, hq_def]; split_ifs <;> omega
    have hn_hi : n ≤ 3 * j * (j + 1) / 2 := by rw [hn_def, hq_def]; split_ifs <;> omega
    have hn1 : 1 ≤ n := le_trans (by dsimp [hexPrimaryMiss]; omega) hn_lo
    have hn_div : (n - hexPrimaryMiss j) / j = q := by
      dsimp [hexPrimaryMiss]; rw [hn_def, hq_def]; split_ifs with h1 h2
      · exact Nat.div_eq_of_lt (by omega)
      · exact nat_div_eq_of_bounds (a := _) (b := j) (q := 1) (by omega) (by omega) (by omega)
      · exact nat_div_eq_of_bounds (a := _) (b := j) (q := 2) (by omega) (by omega) (by omega)
    refine ⟨n, hn1, ?_⟩
    rw [hexClosedForm_eq_of_shell hj1 hn_lo hn_hi, hn_div, hn_def, hq_def]; split_ifs <;> omega

/-- **Theorem 5.3 (`thm:hexagonal`, closed form)**:
For all $n \ge 1$,
$$S(5, 1, 2)(n) = n + 3m + 1 + \left\lfloor \frac{n - 1 - \frac{3m(m - 1)}{2}}{m} \right\rfloor,
\qquad m = \mathrm{hexLayer}(n).$$ -/
theorem cloitreSeq_hex_eq {n : ℕ} (hn : 1 ≤ n) :
    cloitreSeq 5 1 2 n = hexClosedForm n := by
  classical
  refine cloitreSeq_eq_of_miss_char (by norm_num : (2 : ℤ) ≤ 5)
    (P := fun m ↦ ∃ k : ℕ, 1 ≤ k ∧
      (m = hexPrimaryMiss k ∨ m = hexPrimaryMiss k + k ∨ m = hexPrimaryMiss k + 2 * k))
    hexClosedForm_one (fun m hm ↦ ?_) ?_ n hn
  · simpa using hexClosedForm_sub_pred hm
  · intro m hm; rw [mem_range_hexClosedForm_iff (by exact_mod_cast hm)]
    refine not_iff_not.mpr ⟨fun ⟨k, hk1, h⟩ ↦ ⟨k, hk1, ?_⟩, fun ⟨k, hk1, h⟩ ↦ ⟨k, hk1, ?_⟩⟩ <;>
    · rcases h with h | h | h
      exacts [Or.inl (by exact_mod_cast h), Or.inr (Or.inl (by exact_mod_cast h)),
        Or.inr (Or.inr (by exact_mod_cast h))]

/-- **Theorem 5.3 (`thm:hexagonal`, avoided values)**:
A positive integer $m \ge 1$ lies in the image of $S(5, 1, 2)$ if and only if $m$ is neither a
primary miss $H_k = \frac{3k(k - 1)}{2} + 1$ nor a secondary miss $H_k + k$ or $H_k + 2k$
for any $k \ge 1$. -/
theorem mem_range_cloitreSeq_hex_iff {m : ℤ} (hm : 1 ≤ m) :
    (∃ n : ℕ, 1 ≤ n ∧ cloitreSeq 5 1 2 n = m) ↔
      ¬ ∃ k : ℕ, 1 ≤ k ∧
        (m = (hexPrimaryMiss k : ℤ) ∨
         m = (hexPrimaryMiss k : ℤ) + (k : ℤ) ∨
         m = (hexPrimaryMiss k : ℤ) + 2 * (k : ℤ)) := by
  have hiff : (∃ n : ℕ, 1 ≤ n ∧ cloitreSeq 5 1 2 n = m) ↔
      (∃ n : ℕ, 1 ≤ n ∧ hexClosedForm n = m) :=
    ⟨fun ⟨n, hn, h⟩ ↦ ⟨n, hn, (cloitreSeq_hex_eq hn).symm.trans h⟩,
     fun ⟨n, hn, h⟩ ↦ ⟨n, hn, (cloitreSeq_hex_eq hn).trans h⟩⟩
  rw [hiff, mem_range_hexClosedForm_iff hm]

/-- Primary miss predicate for $S(5, 1, 2)$ (Section 5.3): $m = H_k = \frac{3k(k - 1)}{2} + 1$
for some $k \ge 1$. -/
@[expose] def IsHexPrimaryMiss (m : ℕ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ m = hexPrimaryMiss k

/-- Definitional equality for `IsHexPrimaryMiss`. -/
theorem IsHexPrimaryMiss_def :
    IsHexPrimaryMiss = fun m : ℕ ↦ ∃ k : ℕ, 1 ≤ k ∧ m = hexPrimaryMiss k := rfl

/-- Evaluation of `IsHexPrimaryMiss` at `m`. -/
@[simp] theorem IsHexPrimaryMiss_apply (m : ℕ) :
    IsHexPrimaryMiss m ↔ ∃ k : ℕ, 1 ≤ k ∧ m = hexPrimaryMiss k := Iff.rfl

/-- Secondary miss predicate for $S(5, 1, 2)$ (Section 5.3): $m = H_k + k$ or $m = H_k + 2k$
for some $k \ge 1$. -/
@[expose] def IsHexSecondaryMiss (m : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ (m = hexPrimaryMiss k + k ∨ m = hexPrimaryMiss k + 2 * k)

/-- Definitional equality for `IsHexSecondaryMiss`. -/
theorem IsHexSecondaryMiss_def :
    IsHexSecondaryMiss = fun m : ℕ ↦
      ∃ k : ℕ, 1 ≤ k ∧ (m = hexPrimaryMiss k + k ∨ m = hexPrimaryMiss k + 2 * k) := rfl

/-- Evaluation of `IsHexSecondaryMiss` at `m`. -/
@[simp] theorem IsHexSecondaryMiss_apply (m : ℕ) :
    IsHexSecondaryMiss m ↔
      ∃ k : ℕ, 1 ≤ k ∧ (m = hexPrimaryMiss k + k ∨ m = hexPrimaryMiss k + 2 * k) := Iff.rfl

private theorem isHexPrimaryMiss_iff_le_19 {m : ℕ} (hm : m ≤ 19) :
    IsHexPrimaryMiss m ↔ m ∈ ({1, 4, 10, 19} : Finset ℕ) := by
  rw [IsHexPrimaryMiss_apply]; refine ⟨?_, ?_⟩
  · rintro ⟨k, hk1, rfl⟩
    have hk4 : k ≤ 4 := by
      by_contra hgt
      have hmono := Nat.mul_le_mul (by omega : 5 ≤ k) (by omega : 4 ≤ k - 1)
      have hc : 3 * k * (k - 1) = 3 * (k * (k - 1)) := by ring
      have hdiv : 30 ≤ 3 * k * (k - 1) / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
      dsimp [hexPrimaryMiss] at hm; omega
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl <;> simp
  · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl | rfl | rfl)
    exacts [⟨1, by norm_num, by simp⟩, ⟨2, by norm_num, by simp⟩,
      ⟨3, by norm_num, by simp⟩, ⟨4, by norm_num, by simp⟩]

private theorem isHexSecondaryMiss_iff_le_19 {m : ℕ} (hm : m ≤ 19) :
    IsHexSecondaryMiss m ↔ m ∈ ({2, 3, 6, 8, 13, 16} : Finset ℕ) := by
  rw [IsHexSecondaryMiss_apply]; refine ⟨?_, ?_⟩
  · rintro ⟨k, hk1, hcase⟩
    have hk3 : k ≤ 3 := by
      by_contra hgt
      have hmono := Nat.mul_le_mul (by omega : 4 ≤ k) (by omega : 3 ≤ k - 1)
      have hc : 3 * k * (k - 1) = 3 * (k * (k - 1)) := by ring
      have hdiv : 18 ≤ 3 * k * (k - 1) / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
      dsimp [hexPrimaryMiss] at hcase; omega
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcase ⊢ <;> simp at hcase <;> omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨1, by norm_num, Or.inl (by simp)⟩, ⟨1, by norm_num, Or.inr (by simp)⟩,
      ⟨2, by norm_num, Or.inl (by simp)⟩, ⟨2, by norm_num, Or.inr (by simp)⟩,
      ⟨3, by norm_num, Or.inl (by simp)⟩, ⟨3, by norm_num, Or.inr (by simp)⟩]

/-- **Figure 3 (`fig:hex`, primary misses up to $19$)**: The primary misses $H_k$ of $S(5, 1, 2)$
in $[1, 19]$ are precisely $\{1, 4, 10, 19\}$. -/
theorem hexPrimaryMiss_filter_Icc_19 :
    by classical exact (Finset.Icc 1 19).filter IsHexPrimaryMiss = {1, 4, 10, 19} := by
  classical
  ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ (isHexPrimaryMiss_iff_le_19 h2).mp hp, fun hm ↦ ?_⟩
  have h19 : m ≤ 19 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
  refine ⟨⟨?_, h19⟩, (isHexPrimaryMiss_iff_le_19 h19).mpr hm⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega

/-- **Figure 3 (`fig:hex`, secondary misses up to $19$)**: The secondary misses $H_k + k$ and
$H_k + 2k$ of $S(5, 1, 2)$ in $[1, 19]$ are precisely $\{2, 3, 6, 8, 13, 16\}$. -/
theorem hexSecondaryMiss_filter_Icc_19 :
    by classical exact (Finset.Icc 1 19).filter IsHexSecondaryMiss = {2, 3, 6, 8, 13, 16} := by
  classical
  ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨⟨_, h2⟩, hs⟩ ↦ (isHexSecondaryMiss_iff_le_19 h2).mp hs, fun hm ↦ ?_⟩
  have h19 : m ≤ 19 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
  refine ⟨⟨?_, h19⟩, (isHexSecondaryMiss_iff_le_19 h19).mpr hm⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega

/-- **Figure 3 (`fig:hex`, hits up to $19$)**: The elements of $[1, 19]$ lying in the image of
$S(5, 1, 2)$ are precisely $\{5, 7, 9, 11, 12, 14, 15, 17, 18\}$. -/
theorem hexHits_filter_Icc_19 :
    by classical exact
      (Finset.Icc 1 19).filter (fun m : ℕ ↦ ∃ n : ℕ, 1 ≤ n ∧ cloitreSeq 5 1 2 n = (m : ℤ)) =
        {5, 7, 9, 11, 12, 14, 15, 17, 18} := by
  classical
  ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
  have hiff_miss : ∀ m : ℕ, 1 ≤ m → m ≤ 19 →
      ((∃ n : ℕ, 1 ≤ n ∧ cloitreSeq 5 1 2 n = (m : ℤ)) ↔
        ¬ (m ∈ ({1, 4, 10, 19} : Finset ℕ) ∨ m ∈ ({2, 3, 6, 8, 13, 16} : Finset ℕ))) := by
    intro m hm1 hm19
    rw [mem_range_cloitreSeq_hex_iff (by exact_mod_cast hm1),
      ← isHexPrimaryMiss_iff_le_19 hm19, ← isHexSecondaryMiss_iff_le_19 hm19]
    simp only [IsHexPrimaryMiss_apply, IsHexSecondaryMiss_apply]
    refine not_iff_not.mpr ⟨?_, ?_⟩
    · rintro ⟨k, hk1, h1 | h2 | h3⟩
      exacts [Or.inl ⟨k, hk1, by exact_mod_cast h1⟩,
        Or.inr ⟨k, hk1, Or.inl (by exact_mod_cast h2)⟩,
        Or.inr ⟨k, hk1, Or.inr (by exact_mod_cast h3)⟩]
    · rintro (⟨k, hk1, heq⟩ | ⟨k, hk1, h1 | h2⟩)
      exacts [⟨k, hk1, Or.inl (by exact_mod_cast heq)⟩,
        ⟨k, hk1, Or.inr (Or.inl (by exact_mod_cast h1))⟩,
        ⟨k, hk1, Or.inr (Or.inr (by exact_mod_cast h2))⟩]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hm1, hm19⟩, hhit⟩; have hnot := (hiff_miss m hm1 hm19).mp hhit
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnot ⊢; omega
  · intro hm
    have hm1 : 1 ≤ m := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
    have hm19 : m ≤ 19 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
    refine ⟨⟨hm1, hm19⟩, (hiff_miss m hm1 hm19).mpr ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; omega

/-- **Figure 3 (`fig:hex`, complete classification up to $19$)**: Combined primary misses,
secondary misses, and sequence hits of $S(5, 1, 2)$ on $[1, 19]$. -/
theorem hex_misses_up_to_nineteen :
    by classical exact
      (Finset.Icc 1 19).filter IsHexPrimaryMiss = {1, 4, 10, 19} ∧
      (Finset.Icc 1 19).filter IsHexSecondaryMiss = {2, 3, 6, 8, 13, 16} ∧
      (Finset.Icc 1 19).filter (fun m : ℕ ↦ ∃ n : ℕ, 1 ≤ n ∧ cloitreSeq 5 1 2 n = (m : ℤ)) =
        {5, 7, 9, 11, 12, 14, 15, 17, 18} :=
  ⟨hexPrimaryMiss_filter_Icc_19, hexSecondaryMiss_filter_Icc_19, hexHits_filter_Icc_19⟩

/-- **Clarification to Figure 3 (`README.md#formalization-notes` §4)**: `9`, `15`, and `17` lie in
the image of
$S(5, 1, 2)$ (at indices `3`, `7`, `8`) and are neither primary nor secondary misses. -/
theorem hex_tikz_secondary_miss_counterexample :
    (9 ∈ ({5, 7, 9, 11, 12, 14, 15, 17, 18} : Finset ℕ)) ∧
      (∃ n : ℕ, 1 ≤ n ∧ cloitreSeq 5 1 2 n = 9) ∧
      (∃ n : ℕ, 1 ≤ n ∧ cloitreSeq 5 1 2 n = 15) ∧
      (∃ n : ℕ, 1 ≤ n ∧ cloitreSeq 5 1 2 n = 17) ∧
      ¬ IsHexSecondaryMiss 9 ∧ ¬ IsHexSecondaryMiss 15 ∧ ¬ IsHexSecondaryMiss 17 := by
  classical
  have h1 : ¬ IsHexSecondaryMiss 9 := by
    intro h
    have hmem : 9 ∈ (Finset.Icc 1 19).filter IsHexSecondaryMiss :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h⟩
    have hfilt := hexSecondaryMiss_filter_Icc_19
    rw [Finset.ext_iff] at hfilt
    have hmem' := (hfilt 9).mp (by convert hmem)
    simp at hmem'
  have h2 : ¬ IsHexSecondaryMiss 15 := by
    intro h
    have hmem : 15 ∈ (Finset.Icc 1 19).filter IsHexSecondaryMiss :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h⟩
    have hfilt := hexSecondaryMiss_filter_Icc_19
    rw [Finset.ext_iff] at hfilt
    have hmem' := (hfilt 15).mp (by convert hmem)
    simp at hmem'
  have h3 : ¬ IsHexSecondaryMiss 17 := by
    intro h
    have hmem : 17 ∈ (Finset.Icc 1 19).filter IsHexSecondaryMiss :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h⟩
    have hfilt := hexSecondaryMiss_filter_Icc_19
    rw [Finset.ext_iff] at hfilt
    have hmem' := (hfilt 17).mp (by convert hmem)
    simp at hmem'
  have hhit : ∀ m : ℕ, m ∈ ({5, 7, 9, 11, 12, 14, 15, 17, 18} : Finset ℕ) →
      ∃ n : ℕ, 1 ≤ n ∧ cloitreSeq 5 1 2 n = (m : ℤ) := by
    intro m hm
    have hfilt := hexHits_filter_Icc_19
    rw [Finset.ext_iff] at hfilt
    have hm' := (hfilt m).mpr hm
    simp only [Finset.mem_filter] at hm'
    exact hm'.2
  exact ⟨by simp, hhit 9 (by simp), hhit 15 (by simp), hhit 17 (by simp), h1, h2, h3⟩

end Papers.arxiv_2506_18103
