module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Eduardo Villanueva, Juraj Oravec,
   Radoslav Paulen, Boris Houska, "Feedback Synthesis for Nonlinear Systems Via Convex Control
   Lyapunov Functions", arXiv:2512.11256 (v2), https://arxiv.org/abs/2512.11256v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11256.OptimalControl
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Data.Nat.Log
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Sharpness Counterexamples for Ergodic `limsup` under Positive Drift

Constructs a concrete 1D discrete-time linear system with a $1$-Lipschitz non-negative stage cost
and a convex, radially unbounded generalized CLF for drift $d = 2 > 0$ satisfying all standing
assumptions of Lemma 1 (`arXiv:2512.11256v2`), for which the
finite-horizon ergodic averages $J_k(0)/k$ oscillate between $1/3$ and $\ge 2/3$ and fail to
converge in $\mathbb{R}$, and consequently the $(k + 1)$-normalized averages $J_k(0)/(k + 1)$ also
fail to converge as $k \to \infty$.

## Main declarations

- `Papers.arxiv_2512_11256.exists_oscillating_ergodic_counterexample`: exhibits `(sys, L, M, d)`
  with `0 < d` satisfying Assumptions 1 and 2 and `IsGeneralizedCLF`, while
  `k ↦ (bellmanValue sys.f L sys.𝕏 sys.𝕌 sys.𝕎 k 0).toReal / k` has no limit in `ℝ`.
- `Papers.arxiv_2512_11256.exists_oscillating_ergodic_succ_counterexample`: exhibits
  `(sys, L, M, d)` with `0 < d` satisfying the same standing assumptions while the
  `(k + 1)`-normalized sequence `k ↦ (bellmanValue sys.f L sys.𝕏 sys.𝕌 sys.𝕎 k 0).toReal / (k + 1)`
  has no limit in `ℝ`.

## Source correspondence

In `CLF.tex` (`arXiv:2512.11256v2`, Section 2.3 Lemma 1, lines 259–292):
- Lemma 1, Eq. (5) (sharpness of `limsup` when $d > 0$):
  `exists_oscillating_ergodic_counterexample`, `exists_oscillating_ergodic_succ_counterexample`.

## Formalization notes

In `arXiv:2512.11256v2` (`CLF.tex` Lemma 1), the ergodic performance
index is defined as $d_\infty(x) = \limsup_{k \to \infty} J_k(x)/(k + 1)$,
and Lemma 1 proves boundedness of $J_k(x)/(k + 1)$ together with $d_\infty(x) \le d$ (formalized in
`OptimalControl.lean` via `ergodic_quotient_succ_bounded` and `limsup_ergodic_succ_le`, and
convergence to $0$ when $d \le 0$ via `tendsto_ergodic_succ_zero_of_le_zero`). Both
`exists_oscillating_ergodic_counterexample` and `exists_oscillating_ergodic_succ_counterexample`
demonstrate the sharpness of this `limsup` formulation when $d > 0$: even under all standing
assumptions, neither $J_k(0)/k$ nor $J_k(0)/(k + 1)$ need converge to a limit in $\mathbb{R}$, so
the `limsup` in Lemma 1 cannot be strengthened to an ordinary `lim` for general $d > 0$.
-/

public section

namespace Papers.arxiv_2512_11256

open Filter Topology

private def oscBit (n : ℕ) : ℝ :=
  if Nat.log2 (n + 1) % 2 = 0 then 1 else 0

private lemma oscBit_nonneg (n : ℕ) : 0 ≤ oscBit n := by
  unfold oscBit
  split_ifs <;> norm_num

private lemma oscBit_le_one (n : ℕ) : oscBit n ≤ 1 := by
  unfold oscBit
  split_ifs <;> norm_num

private noncomputable def oscInterp (t : ℝ) : ℝ :=
  if t ≤ 0 then oscBit 0
  else
    let n := ⌊t⌋₊
    let θ := t - (n : ℝ)
    (1 - θ) * oscBit n + θ * oscBit (n + 1)

private lemma oscInterp_nat (k : ℕ) : oscInterp (k : ℝ) = oscBit k := by
  unfold oscInterp
  by_cases hk : k = 0
  · subst hk
    simp
  · have hpos : ¬ ((k : ℝ) ≤ 0) := not_le.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
    simp [hpos, Nat.floor_natCast]

private lemma oscInterp_nonneg (t : ℝ) : 0 ≤ oscInterp t := by
  unfold oscInterp
  split_ifs with ht
  · exact oscBit_nonneg 0
  · have ht_pos : 0 < t := lt_of_not_ge ht
    have hθ0 : 0 ≤ t - (⌊t⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le (le_of_lt ht_pos))
    have hθ1 : t - (⌊t⌋₊ : ℝ) ≤ 1 := by
      have hlt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
      linarith
    have h0 := oscBit_nonneg ⌊t⌋₊
    have h1 := oscBit_nonneg (⌊t⌋₊ + 1)
    nlinarith

private lemma oscInterp_le_one (t : ℝ) : oscInterp t ≤ 1 := by
  unfold oscInterp
  split_ifs with ht
  · exact oscBit_le_one 0
  · have ht_pos : 0 < t := lt_of_not_ge ht
    have hθ0 : 0 ≤ t - (⌊t⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le (le_of_lt ht_pos))
    have hθ1 : t - (⌊t⌋₊ : ℝ) ≤ 1 := by
      have hlt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
      linarith
    have h0 := oscBit_le_one ⌊t⌋₊
    have h1 := oscBit_le_one (⌊t⌋₊ + 1)
    nlinarith

private lemma oscInterp_step_lip (n : ℕ) {u v : ℝ} (hnu : (n : ℝ) ≤ u) (huv : u ≤ v)
    (hv1 : v ≤ (n : ℝ) + 1) :
    |oscInterp u - oscInterp v| ≤ v - u := by
  have hu_eq : oscInterp u = (1 - (u - n)) * oscBit n + (u - n) * oscBit (n + 1) := by
    by_cases hu0 : u ≤ 0
    · have hu_zero : u = 0 := le_antisymm hu0 ((Nat.cast_nonneg n).trans hnu)
      have hn0 : (n : ℝ) = 0 := le_antisymm (hu_zero ▸ hnu) (Nat.cast_nonneg n)
      have hn_nat : n = 0 := Nat.cast_eq_zero.mp hn0
      subst hn_nat hu_zero
      simp [oscInterp]
    · by_cases hu_top : u = (n : ℝ) + 1
      · have hv_eq1 : v = (n : ℝ) + 1 := le_antisymm hv1 (hu_top ▸ huv)
        rw [hu_top]
        have hnat : oscInterp ((n + 1 : ℕ) : ℝ) = oscBit (n + 1) := oscInterp_nat (n + 1)
        push_cast at hnat
        rw [hnat]
        ring
      · have hu_lt : u < (n : ℝ) + 1 := lt_of_le_of_ne (huv.trans hv1) hu_top
        have hfl : ⌊u⌋₊ = n :=
          (Nat.floor_eq_iff (le_of_lt (lt_of_not_ge hu0))).mpr ⟨hnu, hu_lt⟩
        simp [oscInterp, hu0, hfl]
  have hv_eq : oscInterp v = (1 - (v - n)) * oscBit n + (v - n) * oscBit (n + 1) := by
    by_cases hv0 : v ≤ 0
    · have hv_zero : v = 0 := le_antisymm hv0 ((Nat.cast_nonneg n).trans (hnu.trans huv))
      have hn0 : (n : ℝ) = 0 := le_antisymm (hv_zero ▸ (hnu.trans huv)) (Nat.cast_nonneg n)
      have hn_nat : n = 0 := Nat.cast_eq_zero.mp hn0
      subst hn_nat hv_zero
      simp [oscInterp]
    · by_cases hv_top : v = (n : ℝ) + 1
      · rw [hv_top]
        have hnat : oscInterp ((n + 1 : ℕ) : ℝ) = oscBit (n + 1) := oscInterp_nat (n + 1)
        push_cast at hnat
        rw [hnat]
        ring
      · have hv_lt : v < (n : ℝ) + 1 := lt_of_le_of_ne hv1 hv_top
        have hfl : ⌊v⌋₊ = n :=
          (Nat.floor_eq_iff (le_of_lt (lt_of_not_ge hv0))).mpr ⟨hnu.trans huv, hv_lt⟩
        simp [oscInterp, hv0, hfl]
  rw [hu_eq, hv_eq]
  have hdiff :
      ((1 - (u - n)) * oscBit n + (u - n) * oscBit (n + 1)) -
        ((1 - (v - n)) * oscBit n + (v - n) * oscBit (n + 1)) =
      (v - u) * (oscBit n - oscBit (n + 1)) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr huv)]
  have hbnd : |oscBit n - oscBit (n + 1)| ≤ 1 := by
    rw [abs_le]
    have h0 := oscBit_nonneg n
    have h1 := oscBit_le_one n
    have h2 := oscBit_nonneg (n + 1)
    have h3 := oscBit_le_one (n + 1)
    constructor <;> linarith
  nlinarith [sub_nonneg.mpr huv]

private lemma oscInterp_floor_diff_lip :
    ∀ (m : ℕ) (a b : ℝ), 0 ≤ a → a ≤ b → ⌊b⌋₊ - ⌊a⌋₊ = m →
      |oscInterp a - oscInterp b| ≤ b - a
  | 0, a, b, ha, hab, hm => by
    have hle : ⌊b⌋₊ ≤ ⌊a⌋₊ := Nat.sub_eq_zero_iff_le.mp hm
    have heq : ⌊b⌋₊ = ⌊a⌋₊ := le_antisymm hle (Nat.floor_mono hab)
    have hna : ((⌊a⌋₊ : ℕ) : ℝ) ≤ a := Nat.floor_le ha
    have hb1 : b ≤ ((⌊a⌋₊ : ℕ) : ℝ) + 1 := by
      rw [← heq]
      exact le_of_lt (Nat.lt_floor_add_one b)
    exact oscInterp_step_lip ⌊a⌋₊ hna hab hb1
  | m + 1, a, b, ha, hab, hm => by
    let n := ⌊a⌋₊
    have hna : (n : ℝ) ≤ a := Nat.floor_le ha
    have han1 : a < (n : ℝ) + 1 := Nat.lt_floor_add_one a
    have hn1_le_b : (n : ℝ) + 1 ≤ b := by
      have hn_lt_b : n + 1 ≤ ⌊b⌋₊ := by omega
      have hcast : ((n + 1 : ℕ) : ℝ) ≤ (⌊b⌋₊ : ℝ) := Nat.cast_le.mpr hn_lt_b
      have hflb : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (ha.trans hab)
      push_cast at hcast
      linarith
    have h1 := oscInterp_step_lip n hna (le_of_lt han1) le_rfl
    have h2 := oscInterp_floor_diff_lip m ((n : ℝ) + 1) b (by positivity) hn1_le_b (by
      have hfl : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by
        have : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [this, Nat.floor_natCast]
      rw [hfl]
      omega)
    calc
      |oscInterp a - oscInterp b|
        ≤ |oscInterp a - oscInterp ((n : ℝ) + 1)| + |oscInterp ((n : ℝ) + 1) - oscInterp b| :=
          abs_sub_le _ _ _
      _ ≤ ((n : ℝ) + 1 - a) + (b - ((n : ℝ) + 1)) := add_le_add h1 h2
      _ = b - a := by ring

private lemma oscInterp_abs_sub_le (x y : ℝ) : |oscInterp x - oscInterp y| ≤ |x - y| := by
  wlog hxy : x ≤ y with H
  · rw [abs_sub_comm x y, abs_sub_comm (oscInterp x) (oscInterp y)]
    exact H y x (le_of_not_ge hxy)
  by_cases hy0 : y ≤ 0
  · have hx0 : x ≤ 0 := hxy.trans hy0
    simp [oscInterp, hx0, hy0]
  have hy_pos : 0 < y := lt_of_not_ge hy0
  rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
  by_cases hx0 : x ≤ 0
  · have h0y := oscInterp_floor_diff_lip (⌊y⌋₊ - ⌊(0 : ℝ)⌋₊) 0 y le_rfl (le_of_lt hy_pos) rfl
    have hx_eq : oscInterp x = oscInterp 0 := by simp [oscInterp, hx0]
    rw [hx_eq]
    linarith
  · have hx_pos : 0 < x := lt_of_not_ge hx0
    exact oscInterp_floor_diff_lip (⌊y⌋₊ - ⌊x⌋₊) x y (le_of_lt hx_pos) hxy rfl

private lemma oscBit_block_const (r : ℕ) {t : ℕ} (ht1 : 2 ^ r - 1 ≤ t) (ht2 : t < 2 ^ (r + 1) - 1) :
    oscBit t = if r % 2 = 0 then 1 else 0 := by
  have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have ht_pos : 2 ^ r ≤ t + 1 := by omega
  have ht_lt : t + 1 < 2 ^ (r + 1) := by
    have : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
    omega
  have hlog : Nat.log2 (t + 1) = r := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_eq_iff (by omega)).mpr ⟨ht_pos, ht_lt⟩
  simp [oscBit, hlog]

private lemma sum_oscBit_block (r : ℕ) :
    ∑ t ∈ Finset.Ico (2 ^ r - 1) (2 ^ (r + 1) - 1), oscBit t =
      if r % 2 = 0 then (2 : ℝ) ^ r else 0 := by
  have hcard : (Finset.Ico (2 ^ r - 1) (2 ^ (r + 1) - 1)).card = 2 ^ r := by
    rw [Nat.card_Ico]
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    omega
  calc
    ∑ t ∈ Finset.Ico (2 ^ r - 1) (2 ^ (r + 1) - 1), oscBit t
      = ∑ _t ∈ Finset.Ico (2 ^ r - 1) (2 ^ (r + 1) - 1),
          (if r % 2 = 0 then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.mem_Ico] at ht
        exact oscBit_block_const r ht.1 ht.2
    _ = (Finset.Ico (2 ^ r - 1) (2 ^ (r + 1) - 1)).card •
          (if r % 2 = 0 then (1 : ℝ) else 0) := by
        rw [Finset.sum_const]
    _ = if r % 2 = 0 then (2 : ℝ) ^ r else 0 := by
        rw [hcard, nsmul_eq_mul]
        split_ifs <;> simp

private lemma sum_oscBit_pow_two_sub_one (R : ℕ) :
    ∑ t ∈ Finset.range (2 ^ R - 1), oscBit t =
      ∑ r ∈ Finset.range R, (if r % 2 = 0 then (2 : ℝ) ^ r else 0) := by
  induction R with
  | zero => simp
  | succ R ih =>
    have hle : 2 ^ R - 1 ≤ 2 ^ (R + 1) - 1 := by
      have : 2 ^ R ≤ 2 ^ (R + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ R)
      omega
    rw [← Finset.sum_range_add_sum_Ico _ hle, ih, sum_oscBit_block, Finset.sum_range_succ]

private lemma sum_oscBit_odd_pow_ge (m : ℕ) :
    (2 : ℝ) / 3 ≤
      (∑ t ∈ Finset.range (2 ^ (2 * m + 1) - 1), oscBit t) /
        ((2 ^ (2 * m + 1) - 1 : ℕ) : ℝ) := by
  have hsum :
      3 * ∑ r ∈ Finset.range (2 * m + 1), (if r % 2 = 0 then (2 : ℝ) ^ r else 0) =
        2 * (2 : ℝ) ^ (2 * m + 1) - 1 := by
    induction m with
    | zero => simp; norm_num
    | succ m ih =>
      have hsplit : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by ring
      rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
      have hmod1 : (2 * m + 1) % 2 ≠ 0 := by omega
      have hmod2 : (2 * m + 1 + 1) % 2 = 0 := by omega
      simp only [hmod1, hmod2, ↓reduceIte]
      have hpow1 : (2 : ℝ) ^ (2 * m + 1 + 1) = 2 * (2 : ℝ) ^ (2 * m + 1) := by ring
      have hpow2 : (2 : ℝ) ^ (2 * m + 1 + 2) = 4 * (2 : ℝ) ^ (2 * m + 1) := by ring
      linarith
  rw [sum_oscBit_pow_two_sub_one]
  have h1 : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_two_pow
  have hcast : ((2 ^ (2 * m + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (2 * m + 1) - 1 := by
    rw [Nat.cast_sub h1]
    push_cast
    rfl
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * m + 1) - 1 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * m + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast this
    linarith
  rw [hcast, div_le_div_iff₀ (by norm_num) hpos]
  linarith

private lemma sum_oscBit_even_pow_eq (m : ℕ) :
    (∑ t ∈ Finset.range (2 ^ (2 * (m + 1)) - 1), oscBit t) /
        ((2 ^ (2 * (m + 1)) - 1 : ℕ) : ℝ) =
      1 / 3 := by
  have hsum :
      3 * ∑ r ∈ Finset.range (2 * (m + 1)), (if r % 2 = 0 then (2 : ℝ) ^ r else 0) =
        (2 : ℝ) ^ (2 * (m + 1)) - 1 := by
    induction m with
    | zero =>
      have : 2 * (0 + 1) = 2 := rfl
      rw [this, Finset.sum_range_succ, Finset.sum_range_succ]
      norm_num
    | succ m ih =>
      have hsplit : 2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by ring
      rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
      have hmod1 : (2 * (m + 1)) % 2 = 0 := by omega
      have hmod2 : (2 * (m + 1) + 1) % 2 ≠ 0 := by omega
      simp only [hmod1, hmod2, ↓reduceIte]
      have hpow : (2 : ℝ) ^ (2 * (m + 1) + 2) = 4 * (2 : ℝ) ^ (2 * (m + 1)) := by ring
      linarith
  rw [sum_oscBit_pow_two_sub_one]
  have h1 : 1 ≤ 2 ^ (2 * (m + 1)) := Nat.one_le_two_pow
  have hcast : ((2 ^ (2 * (m + 1)) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (2 * (m + 1)) - 1 := by
    rw [Nat.cast_sub h1]
    push_cast
    rfl
  have hne : (2 : ℝ) ^ (2 * (m + 1)) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * (m + 1)) := by
      have : 2 ^ 2 ≤ 2 ^ (2 * (m + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast this
    linarith
  rw [hcast, div_eq_div_iff hne (by norm_num)]
  linarith

/-- Explicit 1D sharpness example for Lemma 1 (`arXiv:2512.11256v2`):
for $d = 2 > 0$, all standing assumptions (Assumptions 1 and 2, Definition 1, lower
semicontinuity, and $M(0) = 0 \le M(x)$) can hold while $J_k(0)/k$ oscillates between $1/3$ and
$\ge 2/3$ and fails to converge in $\mathbb{R}$, showing that the `limsup` formulation in
Lemma 1 cannot be strengthened to an ordinary limit when $d > 0$. -/
theorem exists_oscillating_ergodic_counterexample :
    ∃ (sys : DisturbedControlSystem 1 1)
      (L : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (M : (Fin 1 → ℝ) → EReal) (d : ℝ),
      0 < d ∧
      sys.𝕌.Nonempty ∧
      (∀ x ∈ sys.𝕏, ∀ u ∈ sys.𝕌, 0 ≤ L x u) ∧
      LipschitzWith 1 (Function.uncurry sys.f) ∧
      LipschitzWith 1 (Function.uncurry L) ∧
      HasSimplexJensenErrorBound sys.f sys.𝕏 sys.𝕌 0 1 ∧
      HasStageCostConcavityDefectBound L sys.𝕏 sys.𝕌 1 1 ∧
      IsGeneralizedCLF sys.f L sys.𝕏 sys.𝕌 sys.𝕎 M d ∧
      LowerSemicontinuous M ∧
      (M 0 = 0 ∧ ∀ x, M 0 ≤ M x) ∧
      (0 : Fin 1 → ℝ) ∈ sys.𝕏 ∧
      M 0 ≠ ⊤ ∧
      ¬ ∃ l : ℝ, Tendsto
        (fun k : ℕ ↦ (bellmanValue sys.f L sys.𝕏 sys.𝕌 sys.𝕎 k 0).toReal / (k : ℝ))
        atTop (nhds l) := by
  let sys : DisturbedControlSystem 1 1 :=
    { f := fun x _ ↦ fun _ ↦ x 0 + 1
      𝕏 := Set.univ
      𝕌 := {0}
      𝕎 := {0}
      isClosed_𝕏 := isClosed_univ
      convex_𝕏 := convex_univ
      isCompact_𝕌 := isCompact_singleton
      convex_𝕌 := convex_singleton 0
      isCompact_𝕎 := isCompact_singleton
      convex_𝕎 := convex_singleton 0
      nonempty_𝕎 := Set.singleton_nonempty 0 }
  let L : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun x _ ↦ oscInterp (x 0)
  let M : (Fin 1 → ℝ) → EReal := fun x ↦ ((‖x‖ : ℝ) : EReal)
  refine ⟨sys, L, M, 2, by norm_num, Set.singleton_nonempty 0,
    fun x _ u _ ↦ oscInterp_nonneg (x 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Set.mem_univ 0, EReal.coe_ne_top _, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg (p - q))]
    intro i
    change ‖(p.1 0 + 1) - (q.1 0 + 1)‖ ≤ ‖p - q‖
    rw [add_sub_add_right_eq_sub]
    exact (norm_le_pi_norm (p.1 - q.1) 0).trans (le_max_left ‖p.1 - q.1‖ ‖p.2 - q.2‖)
  · refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    calc
      |Function.uncurry L p - Function.uncurry L q|
        = |oscInterp (p.1 0) - oscInterp (q.1 0)| := rfl
      _ ≤ |p.1 0 - q.1 0| := oscInterp_abs_sub_le (p.1 0) (q.1 0)
      _ ≤ ‖p.1 - q.1‖ := norm_le_pi_norm (p.1 - q.1) 0
      _ ≤ ‖p - q‖ := le_max_left _ _
  · refine hasSimplexJensenErrorBound_of_linear (fun θ v _ hθ ↦ ?_) Set.univ {0} zero_le_one
    ext i
    fin_cases i
    dsimp [sys]
    simp [Finset.sum_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, hθ]
  · refine hasStageCostConcavityDefectBound_of_lipschitz convex_univ (convex_singleton 0)
      zero_le_one fun x₁ _ u₁ _ x₂ _ u₂ _ ↦ ?_
    calc
      |L x₁ u₁ - L x₂ u₂| = |oscInterp (x₁ 0) - oscInterp (x₂ 0)| := rfl
      _ ≤ |x₁ 0 - x₂ 0| := oscInterp_abs_sub_le (x₁ 0) (x₂ 0)
      _ ≤ ‖x₁ - x₂‖ := norm_le_pi_norm (x₁ - x₂) 0
      _ ≤ 1 * ‖(x₁ - x₂, u₁ - u₂)‖ := by
        rw [one_mul]
        exact le_max_left _ _
  · refine ⟨fun x ↦ EReal.coe_nonneg.mpr (norm_nonneg x), ?_, ?_, ?_⟩
    · rw [isConvexEReal_def]
      intro x y a b ha hb _
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      calc
        ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    · rw [isRadiallyUnboundedEReal_def]
      intro R
      refine ⟨max R 0 + 1, by positivity, fun x hx ↦ ?_⟩
      rw [EReal.coe_lt_coe_iff]
      have hR : R ≤ max R 0 := le_max_left R 0
      linarith
    · rw [satisfiesCLFDissipation_def]
      intro x
      rw [bellmanStep_def]
      simp only [sys, Set.mem_singleton_iff, iInf_iInf_eq_left, iSup_iSup_eq_left,
        Set.mem_univ, indicatorEReal_of_mem, add_zero, add_zero]
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hstep_norm : ‖(fun _ : Fin 1 ↦ x 0 + 1)‖ ≤ ‖x‖ + 1 := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        fin_cases i
        calc
          ‖x 0 + 1‖ ≤ ‖x 0‖ + ‖(1 : ℝ)‖ := norm_add_le _ _
          _ ≤ ‖x‖ + 1 := by
            simp only [norm_one, add_le_add_iff_right]
            exact norm_le_pi_norm x 0
      have hL1 : L x 0 ≤ 1 := oscInterp_le_one (x 0)
      linarith
  · exact (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous
  · refine ⟨by simp [M], fun x ↦ ?_⟩
    simp [M]
  · have hJ_eq : ∀ (k : ℕ) (x : Fin 1 → ℝ),
        bellmanValue sys.f L sys.𝕏 sys.𝕌 sys.𝕎 k x =
          ((∑ t ∈ Finset.range k, oscInterp (x 0 + (t : ℝ)) : ℝ) : EReal) := by
      intro k
      induction k with
      | zero =>
        intro x
        simp [sys]
      | succ k ih =>
        intro x
        rw [bellmanValue_succ, bellmanStep_def]
        simp only [sys, Set.mem_singleton_iff, iInf_iInf_eq_left, iSup_iSup_eq_left,
          Set.mem_univ, indicatorEReal_of_mem, add_zero, add_zero, ih]
        rw [← EReal.coe_add, EReal.coe_eq_coe_iff, Finset.sum_range_succ']
        simp only [Nat.cast_zero, add_zero, add_comm (L x 0)]
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        push_cast
        ring_nf
    rintro ⟨l, hl⟩
    have h_pow1 : Tendsto (fun m : ℕ ↦
        (bellmanValue sys.f L sys.𝕏 sys.𝕌 sys.𝕎 (2 ^ (2 * m + 1) - 1) 0).toReal /
          ((2 ^ (2 * m + 1) - 1 : ℕ) : ℝ)) atTop (nhds l) := by
      refine hl.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ ?_⟩)
      have hpow : N + 1 ≤ 2 ^ (2 * m + 1) :=
        le_trans (by omega) (Nat.le_of_lt (Nat.lt_two_pow_self (n := 2 * m + 1)))
      omega
    have h_pow2 : Tendsto (fun m : ℕ ↦
        (bellmanValue sys.f L sys.𝕏 sys.𝕌 sys.𝕎 (2 ^ (2 * (m + 1)) - 1) 0).toReal /
          ((2 ^ (2 * (m + 1)) - 1 : ℕ) : ℝ)) atTop (nhds l) := by
      refine hl.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ ?_⟩)
      have hpow : N + 1 ≤ 2 ^ (2 * (m + 1)) :=
        le_trans (by omega) (Nat.le_of_lt (Nat.lt_two_pow_self (n := 2 * (m + 1))))
      omega
    have hl_ge : (2 : ℝ) / 3 ≤ l := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds h_pow1 (Eventually.of_forall fun m ↦ ?_)
      dsimp only
      rw [hJ_eq, EReal.toReal_coe]
      simp only [Pi.zero_apply, zero_add, oscInterp_nat]
      exact sum_oscBit_odd_pow_ge m
    have hl_eq : l = 1 / 3 := by
      have hconst : (fun m : ℕ ↦
          (bellmanValue sys.f L sys.𝕏 sys.𝕌 sys.𝕎 (2 ^ (2 * (m + 1)) - 1) 0).toReal /
            ((2 ^ (2 * (m + 1)) - 1 : ℕ) : ℝ)) = fun _ ↦ (1 : ℝ) / 3 := by
        ext m
        rw [hJ_eq, EReal.toReal_coe]
        simp only [Pi.zero_apply, zero_add, oscInterp_nat]
        exact sum_oscBit_even_pow_eq m
      rw [hconst] at h_pow2
      exact tendsto_nhds_unique h_pow2 tendsto_const_nhds
    linarith

/-- Explicit 1D sharpness example for the $(k + 1)$-normalized ergodic average in Lemma 1
(Lemma 1, Eq. (5) in `arXiv:2512.11256v2`): for $d = 2 > 0$, all
standing assumptions (Assumptions 1 and 2, Definition 1, lower semicontinuity, and
$M(0) = 0 \le M(x)$) can hold while $J_k(0)/(k + 1)$ fails to converge in $\mathbb{R}$, showing
why $d_\infty(x) = \limsup_{k \to \infty} J_k(x)/(k + 1)$ cannot be replaced by an ordinary limit
when $d > 0$. -/
theorem exists_oscillating_ergodic_succ_counterexample :
    ∃ (sys : DisturbedControlSystem 1 1)
      (L : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (M : (Fin 1 → ℝ) → EReal) (d : ℝ),
      0 < d ∧
      sys.𝕌.Nonempty ∧
      (∀ x ∈ sys.𝕏, ∀ u ∈ sys.𝕌, 0 ≤ L x u) ∧
      LipschitzWith 1 (Function.uncurry sys.f) ∧
      LipschitzWith 1 (Function.uncurry L) ∧
      HasSimplexJensenErrorBound sys.f sys.𝕏 sys.𝕌 0 1 ∧
      HasStageCostConcavityDefectBound L sys.𝕏 sys.𝕌 1 1 ∧
      IsGeneralizedCLF sys.f L sys.𝕏 sys.𝕌 sys.𝕎 M d ∧
      LowerSemicontinuous M ∧
      (M 0 = 0 ∧ ∀ x, M 0 ≤ M x) ∧
      (0 : Fin 1 → ℝ) ∈ sys.𝕏 ∧
      M 0 ≠ ⊤ ∧
      ¬ ∃ l : ℝ, Tendsto
        (fun k : ℕ ↦ (bellmanValue sys.f L sys.𝕏 sys.𝕌 sys.𝕎 k 0).toReal / ((k : ℝ) + 1))
        atTop (nhds l) := by
  obtain ⟨sys, L, M, d, hd, hU, hL, hf_lip, hL_lip, hf_jen, hL_def, hM_clf, hM_lsc, hM0, hx0,
    hM0_nt, hno⟩ := exists_oscillating_ergodic_counterexample
  refine ⟨sys, L, M, d, hd, hU, hL, hf_lip, hL_lip, hf_jen, hL_def, hM_clf, hM_lsc, hM0, hx0,
    hM0_nt, fun ⟨l, hl⟩ ↦ hno ⟨l, ?_⟩⟩
  have h_inv : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / (k : ℝ)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (nhds 0))
  have h_mul : Tendsto
      (fun k : ℕ ↦
        ((bellmanValue sys.f L sys.𝕏 sys.𝕌 sys.𝕎 k 0).toReal / ((k : ℝ) + 1)) *
          ((1 : ℝ) + 1 / (k : ℝ)))
      atTop (nhds l) := by
    simpa only [mul_one] using hl.mul h_inv
  refine h_mul.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk0, hk1]

end Papers.arxiv_2512_11256
