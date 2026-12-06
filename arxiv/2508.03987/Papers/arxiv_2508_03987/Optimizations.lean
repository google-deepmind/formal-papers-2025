module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Kuklinski, Benjamin Rempfer, Kevin
   Obenland, Justin Elenewski, "A simpler Gaussian state-preparation", arXiv:2508.03987,
   https://arxiv.org/abs/2508.03987. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03987.Gaussian
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circuit Optimizations: Threshold Elimination, Ancilla Reuse, and Measurement Order

Formalization of Section 4 of `arXiv:2508.03987` (`main.tex:241-286`, Equations 14–16, Figure 9):
angle-threshold elimination, constructive round-robin edge-coloring and ancilla reuse yielding
linear T-depth with `⌊(n - 1) / 2⌋` persistent ancillas, and expected T-depth optimization over
measurement layer permutations.

## Main results

* `Papers.arxiv_2508_03987.uncontrolledThreshold_ge_iff` and
  `uncontrolledThreshold_gt_iff`: exact characterization of `α^(2^(n-1) + 4^(n-1)) ≥ δ`
  (Equation 14, `main.tex:255-257`).
* `Papers.arxiv_2508_03987.controlledThreshold_lt_iff` and
  `controlledThreshold_paper_false`: repaired Equation 15 with `log(1 - δ)` plus compiling
  counterexample at `α = 1/2, δ = 1/4, n = 1` to the printed `log δ` in `main.tex:261`.
* `Papers.arxiv_2508_03987.layerPairs_partition`, `layerPairs_vertex_disjoint`,
  `card_layerPairs`: constructive round-robin 1-factorization decomposing all `m(m - 1)/2` pairs
  on `m = n - 1` qubits into `numPairLayers m` (`n - 2` if `n` odd, `n - 1` if `n` even)
  vertex-disjoint parallel layers of exact size `⌊(n - 1)/2⌋` (Section 4.3, `main.tex:268`).
* `Papers.arxiv_2508_03987.reusedGaussian_final_eq` and `reusedGaussian_successProb_eq`:
  sequential ancilla-reused execution on `⌊(n - 1)/2⌋` ancillas reproduces the exact normalized
  Gaussian state and total success probability `(fullGaussSubnorm m α)²` for every layer order,
  achieving linear T-depth (`main.tex:35, 268`).
* `Papers.arxiv_2508_03987.failed_attempt_cost_identity`, `expectedTDepth_renewal_eq`,
  `expectedTDepth_le_standardRUS`: exact failed-attempt cost (`main.tex:279`) and total expected
  T-depth (Equation 16, `main.tex:282`) with early-abort improvement over standard RUS.
* `Papers.arxiv_2508_03987.expectedTDepth_perm_ge_of_smith_sorted`,
  `expectedTDepth_perm_ge_of_prob_sorted`, `expectedTDepth_smaller_cost_first_example`:
  global optimality over all layer permutations (Smith's rule and uniform-cost ascending
  probability ordering, `main.tex:285, 293`).
-/

public section

namespace Papers.arxiv_2508_03987

open Cslib.Quantum Finset

/-! ### Section 4.2: Eliminating Angles Below Threshold (Equations 14–15, `main.tex:252-263`) -/

/-- Equation 14 (`main.tex:255-257`): for `0 < α < 1`, `0 < δ < 1`, and `n ≥ 1`,
`α^(2^(n-1) + 4^(n-1)) ≥ δ` holds if and only if
`n ≤ log₂(√(1 + 4 log δ / log α) - 1)`. -/
theorem uncontrolledThreshold_ge_iff {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {n : ℕ} (hn : 1 ≤ n) :
    δ ≤ α ^ (2 ^ (n - 1) + 4 ^ (n - 1)) ↔
      (n : ℝ) ≤ Real.logb 2 (Real.sqrt (1 + 4 * Real.log δ / Real.log α) - 1) := by
  have hlogα : Real.log α < 0 := Real.log_neg hα0 hα1
  have hlogδ : Real.log δ < 0 := Real.log_neg hδ0 hδ1
  have hR_pos : 0 < Real.log δ / Real.log α := div_pos_of_neg_of_neg hlogδ hlogα
  have h4R_pos : 0 < 4 * Real.log δ / Real.log α := by rw [mul_div_assoc]; linarith
  have hrad_gt : 1 < 1 + 4 * Real.log δ / Real.log α := by linarith
  have hsqrt_gt : 1 < Real.sqrt (1 + 4 * Real.log δ / Real.log α) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 4 * Real.log δ / Real.log α) := Real.sqrt_lt_sqrt (by norm_num) hrad_gt
  have harg_pos : 0 < Real.sqrt (1 + 4 * Real.log δ / Real.log α) - 1 := by linarith
  have hpow_pos : 0 < α ^ (2 ^ (n - 1) + 4 ^ (n - 1)) := pow_pos hα0 _
  set u : ℝ := ((2 ^ (n - 1) : ℕ) : ℝ)
  have hu_pos : 0 < u := by positivity
  have h4eq : ((4 ^ (n - 1) : ℕ) : ℝ) = u ^ 2 := by
    dsimp only [u]
    have h4 : 4 ^ (n - 1) = (2 ^ (n - 1)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4, Nat.cast_pow]
  have h2u : 2 * u = (2 : ℝ) ^ (n : ℝ) := by
    dsimp only [u]
    rw [Real.rpow_natCast]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat, pow_succ']
  have hstep1 : δ ≤ α ^ (2 ^ (n - 1) + 4 ^ (n - 1)) ↔
      u + u ^ 2 ≤ Real.log δ / Real.log α := by
    rw [← Real.log_le_log_iff hδ0 hpow_pos, Real.log_pow, Nat.cast_add, h4eq]
    rw [le_div_iff_of_neg hlogα]
  have hstep2 : u + u ^ 2 ≤ Real.log δ / Real.log α ↔
      2 * u ≤ Real.sqrt (1 + 4 * Real.log δ / Real.log α) - 1 := by
    have h4eq' : 4 * Real.log δ / Real.log α = 4 * (Real.log δ / Real.log α) := mul_div_assoc _ _ _
    have h1 : u + u ^ 2 ≤ Real.log δ / Real.log α ↔
        (2 * u + 1) ^ 2 ≤ 1 + 4 * Real.log δ / Real.log α := by
      rw [h4eq']
      constructor <;> intro h <;> nlinarith
    rw [h1]
    have h2 : (2 * u + 1) ^ 2 ≤ 1 + 4 * Real.log δ / Real.log α ↔
        2 * u + 1 ≤ Real.sqrt (1 + 4 * Real.log δ / Real.log α) := by
      constructor
      · intro h
        calc 2 * u + 1 = Real.sqrt ((2 * u + 1) ^ 2) := (Real.sqrt_sq (by linarith)).symm
          _ ≤ Real.sqrt (1 + 4 * Real.log δ / Real.log α) := Real.sqrt_le_sqrt h
      · intro h
        have hsq := Real.sq_sqrt (by linarith : 0 ≤ 1 + 4 * Real.log δ / Real.log α)
        nlinarith [Real.sqrt_nonneg (1 + 4 * Real.log δ / Real.log α)]
    rw [h2]
    constructor <;> intro h <;> linarith
  rw [hstep1, hstep2, h2u, Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) harg_pos]

/-- Strict inequality variant of Equation 14 (`main.tex:255-257`). -/
theorem uncontrolledThreshold_gt_iff {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {n : ℕ} (hn : 1 ≤ n) :
    δ < α ^ (2 ^ (n - 1) + 4 ^ (n - 1)) ↔
      (n : ℝ) < Real.logb 2 (Real.sqrt (1 + 4 * Real.log δ / Real.log α) - 1) := by
  have hlogα : Real.log α < 0 := Real.log_neg hα0 hα1
  have hlogδ : Real.log δ < 0 := Real.log_neg hδ0 hδ1
  have hR_pos : 0 < Real.log δ / Real.log α := div_pos_of_neg_of_neg hlogδ hlogα
  have h4R_pos : 0 < 4 * Real.log δ / Real.log α := by rw [mul_div_assoc]; linarith
  have hsqrt_gt : 1 < Real.sqrt (1 + 4 * Real.log δ / Real.log α) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 4 * Real.log δ / Real.log α) :=
        Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have harg_pos : 0 < Real.sqrt (1 + 4 * Real.log δ / Real.log α) - 1 := by linarith
  have hpow_pos : 0 < α ^ (2 ^ (n - 1) + 4 ^ (n - 1)) := pow_pos hα0 _
  set u : ℝ := ((2 ^ (n - 1) : ℕ) : ℝ)
  have hu_pos : 0 < u := by positivity
  have h4eq : ((4 ^ (n - 1) : ℕ) : ℝ) = u ^ 2 := by
    dsimp only [u]
    have h4 : 4 ^ (n - 1) = (2 ^ (n - 1)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4, Nat.cast_pow]
  have h2u : 2 * u = (2 : ℝ) ^ (n : ℝ) := by
    dsimp only [u]
    rw [Real.rpow_natCast]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat, pow_succ']
  have hstep1 : δ < α ^ (2 ^ (n - 1) + 4 ^ (n - 1)) ↔
      u + u ^ 2 < Real.log δ / Real.log α := by
    rw [← Real.log_lt_log_iff hδ0 hpow_pos, Real.log_pow, Nat.cast_add, h4eq]
    rw [lt_div_iff_of_neg hlogα]
  have hstep2 : u + u ^ 2 < Real.log δ / Real.log α ↔
      2 * u < Real.sqrt (1 + 4 * Real.log δ / Real.log α) - 1 := by
    have h4eq' : 4 * Real.log δ / Real.log α = 4 * (Real.log δ / Real.log α) := mul_div_assoc _ _ _
    have h1 : u + u ^ 2 < Real.log δ / Real.log α ↔
        (2 * u + 1) ^ 2 < 1 + 4 * Real.log δ / Real.log α := by
      rw [h4eq']
      constructor <;> intro h <;> nlinarith
    rw [h1]
    have h2 : (2 * u + 1) ^ 2 < 1 + 4 * Real.log δ / Real.log α ↔
        2 * u + 1 < Real.sqrt (1 + 4 * Real.log δ / Real.log α) := by
      constructor
      · intro h
        calc 2 * u + 1 = Real.sqrt ((2 * u + 1) ^ 2) := (Real.sqrt_sq (by linarith)).symm
          _ < Real.sqrt (1 + 4 * Real.log δ / Real.log α) := Real.sqrt_lt_sqrt (sq_nonneg _) h
      · intro h
        have hsq := Real.sq_sqrt (by linarith : 0 ≤ 1 + 4 * Real.log δ / Real.log α)
        nlinarith [Real.sqrt_nonneg (1 + 4 * Real.log δ / Real.log α)]
    rw [h2]
    constructor <;> intro h <;> linarith
  rw [hstep1, hstep2, h2u, Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) harg_pos]

/-- Repaired Equation 15 (`main.tex:259-262`): for `0 < α < 1`, `0 < δ < 1`, and `1 ≤ k + n`,
`1 - α^(2^(k + n - 1)) < δ` holds if and only if
`k < log₂(log(1 - δ) / log α) + 1 - n` (correcting the printed `log δ` in `main.tex:261` to
`log(1 - δ)`). -/
theorem controlledThreshold_lt_iff {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {k n : ℕ} (hkn : 1 ≤ k + n) :
    1 - α ^ (2 ^ (k + n - 1)) < δ ↔
      (k : ℝ) < Real.logb 2 (Real.log (1 - δ) / Real.log α) + 1 - (n : ℝ) := by
  have hlogα : Real.log α < 0 := Real.log_neg hα0 hα1
  have h1mδ : 0 < 1 - δ := by linarith
  have hlog1mδ : Real.log (1 - δ) < 0 := Real.log_neg h1mδ (by linarith)
  have hratio_pos : 0 < Real.log (1 - δ) / Real.log α := div_pos_of_neg_of_neg hlog1mδ hlogα
  have hpow_pos : 0 < α ^ (2 ^ (k + n - 1)) := pow_pos hα0 _
  have h1 : 1 - α ^ (2 ^ (k + n - 1)) < δ ↔ 1 - δ < α ^ (2 ^ (k + n - 1)) := by
    constructor <;> intro h <;> linarith
  rw [h1, ← Real.log_lt_log_iff h1mδ hpow_pos, Real.log_pow, ← lt_div_iff_of_neg hlogα]
  have hcast : ((2 ^ (k + n - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (((k + n - 1 : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast]; push_cast; rfl
  rw [hcast, ← Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) hratio_pos]
  have hsub : ((k + n - 1 : ℕ) : ℝ) = (k : ℝ) + (n : ℝ) - 1 := by
    rw [Nat.cast_sub hkn, Nat.cast_add, Nat.cast_one]
  rw [hsub]
  constructor <;> intro h <;> linarith

/-- Counterexample to the literal Equation 15 formula `k = ⌊log₂(log δ / log α)⌋ + 1 - n` in
`main.tex:261`: at `α = 1/2`, `δ = 1/4`, `n = 1` (satisfying `0 < α < 1`, `0 < δ < 1`), the
printed formula yields `k = 1`, yet `1 - α^(2^(k + n - 1)) = 3/4 ≥ 1/4 = δ`. -/
theorem controlledThreshold_paper_false :
    let α : ℝ := 1 / 2
    let δ : ℝ := 1 / 4
    let n : ℕ := 1
    let k_paper : ℤ := ⌊Real.logb 2 (Real.log δ / Real.log α)⌋ + 1 - (n : ℤ)
    (0 < α ∧ α < 1 ∧ 0 < δ ∧ δ < 1) ∧
      k_paper = 1 ∧
      ¬(1 - α ^ (2 ^ (1 + n - 1)) < δ) := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  have hdiv : Real.log (1 / 4 : ℝ) / Real.log (1 / 2 : ℝ) = 2 := by
    have h4 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    have hne : Real.log (1 / 2 : ℝ) ≠ 0 := ne_of_lt (Real.log_neg (by norm_num) (by norm_num))
    field_simp [hne]
    norm_num
  rw [hdiv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num

/-! ### Section 4.3: Constructive Round-Robin Schedule and Ancilla Reuse (`main.tex:265-274`) -/

/-- Number of parallel layers needed to cover all `m(m - 1)/2` pairs on `m = n - 1` lower data
qubits (`main.tex:268`): `0` for `m ≤ 1`, `m - 1 = n - 2` if `m` is even (`n` odd), and
`m = n - 1` if `m` is odd (`n` even). -/
@[expose] def numPairLayers (m : ℕ) : ℕ :=
  if m ≤ 1 then 0 else if Even m then m - 1 else m

/-- Total pairs across all `numPairLayers m` layers of size `m / 2` equals `m(m - 1)/2`. -/
theorem numPairLayers_mul_half (m : ℕ) :
    numPairLayers m * (m / 2) = m * (m - 1) / 2 := by
  unfold numPairLayers
  split_ifs with h1 h2
  · interval_cases m <;> decide
  · obtain ⟨r, rfl⟩ := h2
    have hhalf : (r + r) / 2 = r := by omega
    rw [hhalf]
    have hmul : (r + r) * (r + r - 1) = 2 * ((r + r - 1) * r) := by ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  · obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp h2
    have hhalf : (2 * r + 1) / 2 = r := by omega
    rw [hhalf]
    have hsub : 2 * r + 1 - 1 = 2 * r := by omega
    rw [hsub]
    have hmul : (2 * r + 1) * (2 * r) = 2 * ((2 * r + 1) * r) := by ring
    rw [hmul, Nat.mul_div_right _ (by decide)]

/-- Round-robin edge-coloring assigning each strictly ordered pair `p = (j, k) ∈ strictPairs m`
a layer index in `{0, ..., numPairLayers m - 1}` (`main.tex:268`). -/
def pairColor (m : ℕ) (p : Fin m × Fin m) : ℕ :=
  if Even m then
    if p.2.1 < m - 1 then (p.1.1 + p.2.1) % (m - 1)
    else (2 * p.1.1) % (m - 1)
  else (p.1.1 + p.2.1) % m

theorem pairColor_lt {m : ℕ} {p : Fin m × Fin m} (hp : p ∈ strictPairs m) :
    pairColor m p < numPairLayers m := by
  have hlt : p.1 < p.2 := mem_strictPairs.mp hp
  have hm2 : 2 ≤ m := by omega
  unfold pairColor numPairLayers
  have hnot1 : ¬m ≤ 1 := by omega
  simp only [eq_false hnot1, ↓reduceIte]
  split_ifs with hev hlast
  · exact Nat.mod_lt _ (by omega)
  · exact Nat.mod_lt _ (by omega)
  · exact Nat.mod_lt _ (by omega)

/-- The pairs assigned to parallel layer `c : Fin (numPairLayers m)`. -/
def layerPairs (m : ℕ) (c : Fin (numPairLayers m)) : Finset (Fin m × Fin m) :=
  (strictPairs m).filter fun p ↦ pairColor m p = c.1

theorem mem_layerPairs {m : ℕ} {c : Fin (numPairLayers m)} {p : Fin m × Fin m} :
    p ∈ layerPairs m c → p ∈ strictPairs m :=
  fun h ↦ (Finset.mem_filter.mp h).1

/-- Modular cancellation helper: if `a, b < M` and `(u + a) % M = (u + b) % M`, then `a = b`. -/
private theorem eq_of_add_mod_eq {M u a b : ℕ} (ha : a < M) (hb : b < M)
    (h : (u + a) % M = (u + b) % M) : a = b := by
  have hmod : u + a ≡ u + b [MOD M] := h
  have hcancel : a ≡ b [MOD M] := Nat.ModEq.add_left_cancel' u hmod
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hcancel

/-- Modular doubling cancellation for odd modulus `M`: if `a, b < M` and
`(2 * a) % M = (2 * b) % M`,
then `a = b`. -/
private theorem eq_of_two_mul_mod_eq {M a b : ℕ} (hodd : Odd M) (ha : a < M) (hb : b < M)
    (h : (2 * a) % M = (2 * b) % M) : a = b := by
  have hcop : Nat.Coprime 2 M := by
    rw [Nat.coprime_two_left]
    exact hodd
  have hmod : 2 * a ≡ 2 * b [MOD M] := h
  have hcancel : a ≡ b [MOD M] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hcancel

/-- Proper edge-coloring property: any two distinct pairs in the same layer `layerPairs m c`
share no data qubit (controls are pairwise vertex-disjoint, `main.tex:268`). -/
theorem layerPairs_vertex_disjoint {m : ℕ} (c : Fin (numPairLayers m))
    {p q : Fin m × Fin m} (hp : p ∈ layerPairs m c) (hq : q ∈ layerPairs m c) (hne : p ≠ q) :
    p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
  simp only [layerPairs, mem_filter, mem_strictPairs] at hp hq
  rcases hp with ⟨hp_lt, hp_col⟩
  rcases hq with ⟨hq_lt, hq_col⟩
  have hcol : pairColor m p = pairColor m q := hp_col.trans hq_col.symm
  have hm2 : 2 ≤ m := by omega
  have hnot_share : ∀ (u v w : Fin m),
      (p = (u, v) ∨ p = (v, u)) → (q = (u, w) ∨ q = (w, u)) → False := by
    intro u v w hp_eq hq_eq
    have huv : u ≠ v := by
      rcases hp_eq with rfl | rfl
      · exact ne_of_lt hp_lt
      · exact ne_of_gt hp_lt
    have huw : u ≠ w := by
      rcases hq_eq with rfl | rfl
      · exact ne_of_lt hq_lt
      · exact ne_of_gt hq_lt
    have hvw : v ≠ w := by
      intro h; subst h
      apply hne
      rcases hp_eq with rfl | rfl <;> rcases hq_eq with rfl | rfl
      · rfl
      · exact absurd (lt_trans hp_lt hq_lt) (lt_irrefl _)
      · exact absurd (lt_trans hp_lt hq_lt) (lt_irrefl _)
      · rfl
    unfold pairColor at hcol
    by_cases hev : Even m
    · have hodd : Odd (m - 1) := by
        obtain ⟨r, rfl⟩ := hev
        exact ⟨r - 1, by omega⟩
      simp only [hev, ↓reduceIte] at hcol
      by_cases hp2 : p.2.1 < m - 1 <;> by_cases hq2 : q.2.1 < m - 1
      · simp only [hp2, hq2, ↓reduceIte] at hcol
        have hu_lt : u.1 < m - 1 := by
          rcases hp_eq with rfl | rfl <;> (dsimp at hp2 hp_lt; omega)
        have hv_lt : v.1 < m - 1 := by
          rcases hp_eq with rfl | rfl <;> (dsimp at hp2 hp_lt; omega)
        have hw_lt : w.1 < m - 1 := by
          rcases hq_eq with rfl | rfl <;> (dsimp at hq2 hq_lt; omega)
        have hsum_p : p.1.1 + p.2.1 = u.1 + v.1 := by
          rcases hp_eq with rfl | rfl <;> simp [add_comm]
        have hsum_q : q.1.1 + q.2.1 = u.1 + w.1 := by
          rcases hq_eq with rfl | rfl <;> simp [add_comm]
        rw [hsum_p, hsum_q] at hcol
        exact hvw (Fin.ext (eq_of_add_mod_eq hv_lt hw_lt hcol))
      · simp only [hp2, hq2, ↓reduceIte] at hcol
        have hq2_eq : q.2.1 = m - 1 := by omega
        have hu_lt : u.1 < m - 1 := by
          rcases hp_eq with rfl | rfl <;> (dsimp at hp2 hp_lt; omega)
        have hq1_eq : q.1 = u := by
          rcases hq_eq with h1 | h2
          · exact congrArg Prod.fst h1
          · have hq2_u : q.2 = u := congrArg Prod.snd h2
            omega
        have hv_lt : v.1 < m - 1 := by
          rcases hp_eq with rfl | rfl <;> (dsimp at hp2 hp_lt; omega)
        have hsum_p : p.1.1 + p.2.1 = u.1 + v.1 := by
          rcases hp_eq with rfl | rfl <;> simp [add_comm]
        rw [hsum_p, hq1_eq, two_mul] at hcol
        exact huv (Fin.ext (eq_of_add_mod_eq hv_lt hu_lt hcol)).symm
      · simp only [hp2, hq2, ↓reduceIte] at hcol
        have hp2_eq : p.2.1 = m - 1 := by omega
        have hu_lt : u.1 < m - 1 := by
          rcases hq_eq with rfl | rfl <;> (dsimp at hq2 hq_lt; omega)
        have hp1_eq : p.1 = u := by
          rcases hp_eq with h1 | h2
          · exact congrArg Prod.fst h1
          · have hp2_u : p.2 = u := congrArg Prod.snd h2
            omega
        have hw_lt : w.1 < m - 1 := by
          rcases hq_eq with rfl | rfl <;> (dsimp at hq2 hq_lt; omega)
        have hsum_q : q.1.1 + q.2.1 = u.1 + w.1 := by
          rcases hq_eq with rfl | rfl <;> simp [add_comm]
        rw [hsum_q, hp1_eq, two_mul] at hcol
        exact huw (Fin.ext (eq_of_add_mod_eq hu_lt hw_lt hcol))
      · simp only [hp2, hq2, ↓reduceIte] at hcol
        have hp1_lt : p.1.1 < m - 1 := by omega
        have hq1_lt : q.1.1 < m - 1 := by omega
        have hp1_eq : p.1 = q.1 := Fin.ext (eq_of_two_mul_mod_eq hodd hp1_lt hq1_lt hcol)
        have hp2_eq : p.2 = q.2 := Fin.ext (by omega)
        exact hne (Prod.ext hp1_eq hp2_eq)
    · simp only [hev, ↓reduceIte] at hcol
      have hsum_p : p.1.1 + p.2.1 = u.1 + v.1 := by
        rcases hp_eq with rfl | rfl <;> simp [add_comm]
      have hsum_q : q.1.1 + q.2.1 = u.1 + w.1 := by
        rcases hq_eq with rfl | rfl <;> simp [add_comm]
      rw [hsum_p, hsum_q] at hcol
      exact hvw (Fin.ext (eq_of_add_mod_eq v.2 w.2 hcol))
  refine ⟨fun h ↦ hnot_share p.1 p.2 q.2 (Or.inl rfl) (Or.inl (Prod.ext h.symm rfl)),
    fun h ↦ hnot_share p.1 p.2 q.1 (Or.inl rfl) (Or.inr (Prod.ext rfl h.symm)),
    fun h ↦ hnot_share p.2 p.1 q.2 (Or.inr rfl) (Or.inl (Prod.ext h.symm rfl)),
    fun h ↦ hnot_share p.2 p.1 q.1 (Or.inr rfl) (Or.inr (Prod.ext rfl h.symm))⟩

/-- The layers `layerPairs m c` partition `strictPairs m` into pairwise disjoint sets. -/
theorem layerPairs_partition (m : ℕ) :
    strictPairs m = univ.biUnion (layerPairs m) ∧
      Pairwise (Function.onFun Disjoint (layerPairs m)) := by
  constructor
  · ext p
    simp only [mem_biUnion, mem_univ, true_and, layerPairs, mem_filter]
    constructor
    · intro hp
      exact ⟨⟨pairColor m p, pairColor_lt hp⟩, hp, rfl⟩
    · rintro ⟨_, hp, _⟩; exact hp
  · intro c₁ c₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    simp only [layerPairs, mem_filter] at hp1 hp2
    exact hne (Fin.ext (hp1.2.symm.trans hp2.2))

/-- Every layer `layerPairs m c` has exact cardinality `⌊m / 2⌋` (`main.tex:268`). -/
theorem card_layerPairs (m : ℕ) (c : Fin (numPairLayers m)) :
    (layerPairs m c).card = m / 2 := by
  have hle : ∀ d : Fin (numPairLayers m), (layerPairs m d).card ≤ m / 2 := by
    intro d
    let verts : Finset (Fin m) := (layerPairs m d).biUnion fun p ↦ ({p.1, p.2} : Finset (Fin m))
    have hcard_bi : verts.card = ∑ p ∈ layerPairs m d, ({p.1, p.2} : Finset (Fin m)).card := by
      refine Finset.card_biUnion fun p hp q hq hne ↦ ?_
      have hdisj := layerPairs_vertex_disjoint d hp hq hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv1 hv2
      simp only [mem_insert, mem_singleton] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
      · exact hdisj.1 h
      · exact hdisj.2.1 h
      · exact hdisj.2.2.1 h
      · exact hdisj.2.2.2 h
    have hpair2 : ∀ p ∈ layerPairs m d, ({p.1, p.2} : Finset (Fin m)).card = 2 := by
      intro p hp
      have hlt : p.1 < p.2 := mem_strictPairs.mp (Finset.mem_filter.mp hp).1
      exact Finset.card_pair (ne_of_lt hlt)
    have h2card : 2 * (layerPairs m d).card ≤ m := by
      have hle_m : verts.card ≤ m := by
        simpa using Finset.card_le_univ verts
      rw [hcard_bi, Finset.sum_congr rfl hpair2, Finset.sum_const, smul_eq_mul, mul_comm] at hle_m
      exact hle_m
    omega
  have hsum_eq : ∑ d : Fin (numPairLayers m), (layerPairs m d).card =
      ∑ _d : Fin (numPairLayers m), (m / 2) := by
    rcases layerPairs_partition m with ⟨hpart, hdisj⟩
    have hcard := congrArg Finset.card hpart
    rw [card_strictPairs, Finset.card_biUnion (fun a _ b _ h ↦ hdisj h)] at hcard
    rw [← hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      numPairLayers_mul_half]
  exact (Finset.sum_eq_sum_iff_of_le (fun d _ ↦ hle d)).mp hsum_eq c (mem_univ c)

/-- Gate specifications for parallel layer `c : Fin (numPairLayers m)` using ONLY `m / 2`
persistent ancillas (`main.tex:268`, Figure 9). -/
noncomputable def reusedLayerSpecs (m : ℕ) (α : ℝ) (c : Fin (numPairLayers m)) :
    List (BlockGateSpec (m / 2) (m + 1)) :=
  let L := (layerPairs m c).toList
  (List.finRange (m / 2)).map fun (idx : Fin (m / 2)) ↦
    have hidx : idx.1 < L.length := by
      rw [Finset.length_toList, card_layerPairs]; exact idx.2
    let p := L[idx.1]'hidx
    have hp_mem : p ∈ layerPairs m c := Finset.mem_toList.mp (List.getElem_mem hidx)
    have hne : p.1.castSucc ≠ p.2.castSucc :=
      Fin.castSucc_injective m |>.ne
        (ne_of_lt (mem_strictPairs.mp (Finset.mem_filter.mp hp_mem).1))
    ⟨2, wire2 p.1.castSucc p.2.castSucc hne, bGate α (p.1.1 + p.2.1 + 1), idx⟩

/-- The parallel circuit for layer `c` on `m / 2` reused ancillas and `m + 1` data qubits. -/
noncomputable def reusedLayerCircuit (m : ℕ) (α : ℝ) (c : Fin (numPairLayers m)) :
    Circuit (m / 2 + (m + 1)) :=
  blockCircuit (reusedLayerSpecs m α c)

/-- Section 4.3 (`main.tex:268`): within each layer `c`, all `⌊(n - 1) / 2⌋` doubly-controlled
rotations act on completely disjoint qubit wire sets (both control data qubits and target ancilla
qubits are pairwise disjoint), allowing simultaneous depth-1 execution. -/
theorem reusedLayerCircuit_disjoint_wires (m : ℕ) (α : ℝ) (c : Fin (numPairLayers m))
    {i j : Fin (reusedLayerCircuit m α c).length} (hij : i ≠ j)
    (a : Fin ((reusedLayerCircuit m α c)[i]).arity)
    (b : Fin ((reusedLayerCircuit m α c)[j]).arity) :
    ((reusedLayerCircuit m α c)[i]).wires a ≠ ((reusedLayerCircuit m α c)[j]).wires b := by
  let L := (layerPairs m c).toList
  have hLlen : L.length = m / 2 := by rw [Finset.length_toList, card_layerPairs]
  have hlen : (reusedLayerCircuit m α c).length = m / 2 := by
    simp [reusedLayerCircuit, blockCircuit_length, reusedLayerSpecs]
  have hi : i.1 < L.length := by omega
  have hj : j.1 < L.length := by omega
  have hp_mem : L[i.1]'hi ∈ layerPairs m c := Finset.mem_toList.mp (List.getElem_mem hi)
  have hq_mem : L[j.1]'hj ∈ layerPairs m c := Finset.mem_toList.mp (List.getElem_mem hj)
  have hpq_ne : L[i.1]'hi ≠ L[j.1]'hj := by
    have hnd : L.Nodup := Finset.nodup_toList _
    intro heq
    have := (List.Nodup.getElem_inj_iff hnd).mp heq
    exact hij (Fin.ext this)
  have hdisj := layerPairs_vertex_disjoint c hp_mem hq_mem hpq_ne
  intro hwire
  have hci : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  set w : Fin (m / 2 + (m + 1)) := ((reusedLayerCircuit m α c)[i]).wires a
  have hmem_wire : ∀ (k : Fin (reusedLayerCircuit m α c).length)
      (hk : k.1 < L.length) (t : Fin ((reusedLayerCircuit m α c)[k]).arity),
      ((reusedLayerCircuit m α c)[k]).wires t = w →
      w.1 = m / 2 + (L[k.1]'hk).1.1 ∨ w.1 = m / 2 + (L[k.1]'hk).2.1 ∨ w.1 = k.1 := by
    intro k hk t ht
    have hk_spec : k.1 < (reusedLayerSpecs m α c).length := by simp [reusedLayerSpecs]; omega
    have hne_k : (L[k.1]'hk).1.castSucc ≠ (L[k.1]'hk).2.castSucc :=
      Fin.castSucc_injective m |>.ne
        (ne_of_lt (mem_strictPairs.mp
          (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem hk))).1))
    let sk : BlockGateSpec (m / 2) (m + 1) :=
      ⟨2, wire2 (L[k.1]'hk).1.castSucc (L[k.1]'hk).2.castSucc hne_k,
        bGate α ((L[k.1]'hk).1.1 + (L[k.1]'hk).2.1 + 1), ⟨k.1, by omega⟩⟩
    have hsk_eq : (reusedLayerSpecs m α c)[k.1]'hk_spec = sk := by
      simp only [reusedLayerSpecs, List.getElem_map, List.getElem_finRange, Fin.cast_mk, sk, L]
    have hgk : (reusedLayerCircuit m α c)[k] = sk.toPlacedGate := by
      change (blockCircuit (reusedLayerSpecs m α c))[k.1]'k.2 = _
      rw [blockCircuit_getElem (reusedLayerSpecs m α c) k.1 k.2, hsk_eq]
    have hex : ∃ u : Fin sk.toPlacedGate.arity, sk.toPlacedGate.wires u = w := by
      have hsub : ∀ {g₁ g₂ : PlacedGate (m / 2 + (m + 1))} (hg : g₁ = g₂)
          (u : Fin g₁.arity), g₁.wires u = w → ∃ v : Fin g₂.arity, g₂.wires v = w := by
        rintro g₁ _ rfl u hu; exact ⟨u, hu⟩
      exact hsub hgk t ht
    rw [BlockGateSpec.exists_toPlacedGate_wire_iff] at hex
    rcases hex with ⟨u, hu⟩ | hanc
    · dsimp only [sk] at u hu
      fin_cases u
      · change Fin.natAdd (m / 2) (wire2 _ _ _ 0) = w at hu
        rw [wire2_zero] at hu
        left; exact (congrArg Fin.val hu).symm
      · change Fin.natAdd (m / 2) (wire2 _ _ _ 1) = w at hu
        rw [wire2_one] at hu
        right; left; exact (congrArg Fin.val hu).symm
    · right; right; exact (congrArg Fin.val hanc).symm
  have hwi := hmem_wire i hi a rfl
  have hwj := hmem_wire j hj b hwire.symm
  rcases hwi with hi1 | hi2 | hi3 <;> rcases hwj with hj1 | hj2 | hj3
  · exact hdisj.1 (Fin.ext (by omega))
  · exact hdisj.2.1 (Fin.ext (by omega))
  · omega
  · exact hdisj.2.2.1 (Fin.ext (by omega))
  · exact hdisj.2.2.2 (Fin.ext (by omega))
  · omega
  · omega
  · omega
  · exact hci (by omega)

/-- Pad a data state `φ : Qubits n` with `|0⟩^{⊗a}` on `a` fresh/reused ancilla qubits. -/
noncomputable def padAncillaZero (a : ℕ) {n : ℕ} (φ : Qubits n) : Qubits (a + n) :=
  WithLp.toLp 2 fun z ↦
    if ∀ i : Fin a, z (Fin.castAdd n i) = false then
      φ.ofLp (fun j ↦ z (Fin.natAdd a j))
    else 0

@[simp]
theorem padAncillaZero_apply (a : ℕ) {n : ℕ} (φ : Qubits n) (z : Fin (a + n) → Bool) :
    (padAncillaZero a φ).ofLp z =
      if ∀ i : Fin a, z (Fin.castAdd n i) = false then
        φ.ofLp (fun j ↦ z (Fin.natAdd a j))
      else 0 := by rfl

/-- Single ancilla-reused layer step: prepare `|0⟩^{⊗⌊m/2⌋} ⊗ φ`, apply `reusedLayerCircuit m α c`,
and project the `⌊m/2⌋` ancillas onto `|0⟩^{⊗⌊m/2⌋}` (returning the unnormalized post-selected
`(m + 1)`-qubit data state). -/
noncomputable def reusedLayerStep (m : ℕ) (α : ℝ) (c : Fin (numPairLayers m))
    (φ : Qubits (m + 1)) : Qubits (m + 1) :=
  WithLp.toLp 2 fun x ↦
    ((reusedLayerCircuit m α c).eval (padAncillaZero (m / 2) φ)).ofLp
      (Fin.append (fun _ : Fin (m / 2) ↦ false) x)

/-- Exact diagonal action of one ancilla-reused parallel layer `c`. -/
theorem reusedLayerStep_apply (m : ℕ) {α : ℝ} (hα : |α| ≤ 1) (c : Fin (numPairLayers m))
    (φ : Qubits (m + 1)) (x : Fin (m + 1) → Bool) :
    (reusedLayerStep m α c φ).ofLp x =
      ((α ^ (∑ p ∈ layerPairs m c,
        2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) *
          (bitNat (x p.1.castSucc) * bitNat (x p.2.castSucc))) : ℝ) : ℂ) * φ.ofLp x := by
  dsimp only [reusedLayerStep, reusedLayerCircuit]
  have hnd : ((reusedLayerSpecs m α c).map BlockGateSpec.anc).Nodup := by
    have heq : (reusedLayerSpecs m α c).map BlockGateSpec.anc = List.finRange (m / 2) := by
      simp [reusedLayerSpecs, List.map_map, Function.comp_def]
    rw [heq]; exact List.nodup_finRange _
  have hzero : ∀ s ∈ reusedLayerSpecs m α c, ∀ z : Fin (m / 2 + (m + 1)) → Bool,
      z (Fin.castAdd (m + 1) s.anc) = true → (padAncillaZero (m / 2) φ).ofLp z = 0 := by
    intro s _ z hz
    have hnf : ¬∀ i : Fin (m / 2), z (Fin.castAdd (m + 1) i) = false := by
      push Not; exact ⟨s.anc, by simp [hz]⟩
    dsimp only [padAncillaZero]
    simp only [eq_false hnf, ↓reduceIte]
  have hy_anc : ∀ s ∈ reusedLayerSpecs m α c,
      (Fin.append (fun _ : Fin (m / 2) ↦ false) x) (Fin.castAdd (m + 1) s.anc) = false :=
    fun s _ ↦ Fin.append_left _ _ s.anc
  rw [eval_blockCircuit_of_fresh_ancillas _ hnd _ hzero _ hy_anc]
  have hpad : (padAncillaZero (m / 2) φ).ofLp (Fin.append (fun _ : Fin (m / 2) ↦ false) x) =
      φ.ofLp x := by
    have hall : ∀ i : Fin (m / 2),
        (Fin.append (fun _ : Fin (m / 2) ↦ false) x) (Fin.castAdd (m + 1) i) = false :=
      fun i ↦ Fin.append_left _ _ i
    dsimp only [padAncillaZero]
    simp only [eq_true hall, ↓reduceIte]
    exact congrArg φ.ofLp (funext fun j ↦ Fin.append_right _ _ j)
  rw [hpad]
  congr 1
  let L := (layerPairs m c).toList
  have hLlen : L.length = m / 2 := by rw [Finset.length_toList, card_layerPairs]
  have hmap : ((reusedLayerSpecs m α c).map fun s ↦
      if ∀ i : Fin s.arity,
        (Fin.append (fun _ : Fin (m / 2) ↦ false) x) (Fin.natAdd (m / 2) (s.ctrl i)) = true then
        (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
      else 1) =
      L.map (fun p ↦
        ((α ^ (2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) *
          (bitNat (x p.1.castSucc) * bitNat (x p.2.castSucc))) : ℝ) : ℂ)) := by
    rw [reusedLayerSpecs, List.map_map]
    refine List.ext_getElem (by simp [hLlen]) fun idx h1 h2 ↦ ?_
    have h2' : idx < L.length := by simpa using h2
    have hne_idx : (L[idx]'h2').1.castSucc ≠ (L[idx]'h2').2.castSucc :=
      Fin.castSucc_injective m |>.ne
        (ne_of_lt (mem_strictPairs.mp
          (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem h2'))).1))
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, Fin.val_cast]
    have hcond : (∀ i : Fin 2, (Fin.append (fun _ : Fin (m / 2) ↦ false) x)
        (Fin.natAdd (m / 2)
          (wire2 (L[idx]'h2').1.castSucc (L[idx]'h2').2.castSucc hne_idx i)) = true) ↔
        (x (L[idx]'h2').1.castSucc = true ∧ x (L[idx]'h2').2.castSucc = true) := by
      simp only [Fin.forall_fin_two, Fin.isValue, wire2_zero, wire2_one, Fin.append_right]
    rw [bGate_apply hα, if_congr hcond rfl rfl]
    cases x (L[idx]'h2').1.castSucc <;> cases x (L[idx]'h2').2.castSucc <;> simp [L]
  rw [hmap]
  have hsort : (L.map fun p ↦
      ((α ^ (2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) *
        (bitNat (x p.1.castSucc) * bitNat (x p.2.castSucc))) : ℝ) : ℂ)).prod =
      ∏ p ∈ layerPairs m c,
        ((α ^ (2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) *
          (bitNat (x p.1.castSucc) * bitNat (x p.2.castSucc))) : ℝ) : ℂ) := by
    dsimp only [L]
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hsort]
  norm_cast
  rw [Finset.prod_pow_eq_pow_sum]

/-- Initial `(m + 1)`-qubit data state before the reused-ancilla layers: `m` single-qubit merged
`A`-rotations on lower qubits `0..m-1` and `|0⟩` on top qubit `m`. -/
noncomputable def reusedGaussianInit (m : ℕ) (α : ℝ) : Qubits (m + 1) :=
  Circuit.run ((List.finRange m).map fun (j : Fin m) ↦
    placeSingle j.castSucc (aGateOfRatio (α ^ (2 ^ j.1 + 4 ^ j.1)))) (fun _ ↦ false)

/-- Unnormalized surviving `(m + 1)`-qubit data state after sequentially executing the first `k`
reused-ancilla layers in permutation order `σ : Equiv.Perm (Fin (numPairLayers m))`
(`0 ≤ k ≤ numPairLayers m`). -/
noncomputable def reusedGaussianAfter (m : ℕ) (α : ℝ)
    (σ : Equiv.Perm (Fin (numPairLayers m))) : ℕ → Qubits (m + 1)
  | 0 => reusedGaussianInit m α
  | k + 1 =>
    if hk : k < numPairLayers m then
      reusedLayerStep m α (σ ⟨k, hk⟩) (reusedGaussianAfter m α σ k)
    else reusedGaussianAfter m α σ k

/-- Final unnormalized `(m + 1)`-qubit state of the ancilla-reused Gaussian protocol after all
`numPairLayers m` sequential post-selected layers and the final symmetrization circuit. -/
noncomputable def reusedGaussianFinal (m : ℕ) (α : ℝ)
    (σ : Equiv.Perm (Fin (numPairLayers m))) : Qubits (m + 1) :=
  WithLp.toLp 2 fun x ↦
    ((symmetrizeCircuit 0 m).eval
      (padAncillaZero 0 (reusedGaussianAfter m α σ (numPairLayers m)))).ofLp
      (Fin.append (fun _ : Fin 0 ↦ false) x)

/-- Conditional success probability of layer `k` in the ancilla-reused Gaussian protocol under
layer ordering `σ`. -/
noncomputable def reusedGaussianLayerProb (m : ℕ) (α : ℝ)
    (σ : Equiv.Perm (Fin (numPairLayers m))) (k : Fin (numPairLayers m)) : ℝ :=
  ‖reusedGaussianAfter m α σ (k.1 + 1)‖ ^ 2 / ‖reusedGaussianAfter m α σ k.1‖ ^ 2

/-- Closed-form amplitude of `reusedGaussianAfter m α σ k`. -/
theorem reusedGaussianAfter_apply (m : ℕ) {α : ℝ} (hα : |α| ≤ 1)
    (σ : Equiv.Perm (Fin (numPairLayers m))) {k : ℕ} (hk : k ≤ numPairLayers m)
    (x : Fin (m + 1) → Bool) :
    (reusedGaussianAfter m α σ k).ofLp x =
      ((α ^ (∑ r ∈ (univ : Finset (Fin (numPairLayers m))).filter (fun r ↦ r.1 < k),
        ∑ p ∈ layerPairs m (σ r),
          2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) *
            (bitNat (x p.1.castSucc) * bitNat (x p.2.castSucc))) : ℝ) : ℂ) *
      (reusedGaussianInit m α).ofLp x := by
  induction k with
  | zero =>
    simp [reusedGaussianAfter]
  | succ k ih =>
    have hk_lt : k < numPairLayers m := by omega
    rw [reusedGaussianAfter]
    simp only [hk_lt, ↓reduceDIte]
    rw [reusedLayerStep_apply m hα, ih (by omega), ← mul_assoc]
    congr 1
    norm_cast
    rw [← pow_add]
    congr 1
    have hfilt : (univ : Finset (Fin (numPairLayers m))).filter (fun r ↦ r.1 < k + 1) =
        insert ⟨k, hk_lt⟩ ((univ : Finset (Fin (numPairLayers m))).filter (fun r ↦ r.1 < k)) := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_insert (by simp)]

/-- Exact amplitudes of the initial merged `A`-rotation state `reusedGaussianInit m α`. -/
private theorem reusedGaussianInit_apply (m : ℕ) (α : ℝ) (z : Fin (m + 1) → Bool) :
    (reusedGaussianInit m α).ofLp z =
      if z (Fin.last m) = false then
        (((∏ j : Fin m, (Real.sqrt (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1))))⁻¹) *
          α ^ (∑ j : Fin m, (2 ^ j.1 + 4 ^ j.1) * bitNat (z j.castSucc)) : ℝ) : ℂ)
      else 0 := by
  dsimp only [reusedGaussianInit]
  rw [Circuit.run]
  let ws : List (Fin (m + 1)) := (List.finRange m).map Fin.castSucc
  let G : Fin (m + 1) → Gate 1 := fun w ↦
    if hw : w.1 < m then aGateOfRatio (α ^ (2 ^ w.1 + 4 ^ w.1)) else 1
  have hmap : ((List.finRange m).map fun j ↦
      placeSingle j.castSucc (aGateOfRatio (α ^ (2 ^ j.1 + 4 ^ j.1)))) =
      ws.map (fun w ↦ placeSingle w (G w)) := by
    rw [List.map_map]
    refine List.map_congr_left fun j _ ↦ ?_
    simp [G, j.2]
  rw [hmap]
  have hnd : ws.Nodup := (List.nodup_finRange m).map (Fin.castSucc_injective m)
  have hzero : ∀ w ∈ ws, ∀ u : Fin (m + 1) → Bool,
      u w = true → (ket (fun _ : Fin (m + 1) ↦ false)).ofLp u = 0 := by
    intro w _ u hu
    rw [ket_apply]
    have hne : u ≠ fun _ ↦ false := by
      intro h; have := congrFun h w; simp [hu] at this
    simp only [eq_false hne, ↓reduceIte]
  rw [eval_singleQubitList ws hnd G _ hzero z, ket_apply]
  have hiff : ((fun w : Fin (m + 1) ↦ if w ∈ ws then false else z w) = fun _ ↦ false) ↔
      z (Fin.last m) = false := by
    constructor
    · intro h
      have hnot : Fin.last m ∉ ws := by
        simp only [ws, List.mem_map, List.mem_finRange, true_and, not_exists]
        intro j hj; exact Fin.castSucc_ne_last j hj
      simpa [hnot] using congrFun h (Fin.last m)
    · intro h
      ext w
      refine Fin.lastCases ?_ ?_ w
      · have hnot : Fin.last m ∉ ws := by
          simp only [ws, List.mem_map, List.mem_finRange, true_and, not_exists]
          intro j hj; exact Fin.castSucc_ne_last j hj
        simpa [hnot] using h
      · intro j
        have hmem : j.castSucc ∈ ws := by
          simp only [ws, List.mem_map, List.mem_finRange, true_and]; exact ⟨j, rfl⟩
        simp [hmem]
  rw [if_congr hiff rfl rfl]
  split_ifs with htop
  · rw [mul_one, List.map_map]
    dsimp only [Function.comp_def]
    have hterm : (List.finRange m).map (fun j : Fin m ↦
        (G j.castSucc : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ ↦ z j.castSucc) (fun _ ↦ false)) =
        (List.finRange m).map (fun j : Fin m ↦
          (((Real.sqrt (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1))))⁻¹ : ℝ) : ℂ) *
            ((α ^ ((2 ^ j.1 + 4 ^ j.1) * bitNat (z j.castSucc)) : ℝ) : ℂ)) := by
      refine List.map_congr_left fun j _ ↦ ?_
      have hG : G j.castSucc = aGateOfRatio (α ^ (2 ^ j.1 + 4 ^ j.1)) := by
        have hj : j.castSucc.1 < m := j.2
        dsimp only [G]
        split_ifs
        rfl
      rw [hG, aGateOfRatio_apply]
      have hsq : (α ^ (2 ^ j.1 + 4 ^ j.1)) ^ 2 = α ^ (2 * (2 ^ j.1 + 4 ^ j.1)) := by
        rw [← pow_mul, mul_comm]
      rw [hsq]
      cases z j.castSucc <;> simp
    rw [hterm, ← Fin.prod_univ_def, Finset.prod_mul_distrib]
    norm_cast
    rw [Finset.prod_pow_eq_pow_sum]
  · rw [mul_zero]

/-- Section 4.3 (`main.tex:268`, Figure 9): for every `m : ℕ`, `0 < α < 1`, and ANY layer
permutation `σ`, the ancilla-reused sequential protocol (using only `⌊m / 2⌋ = ⌊(n - 1) / 2⌋`
persistent ancillas!) yields the EXACT same unnormalized final state
`(fullGaussSubnorm m α) • gaussianState (m +
  1) α` as the unoptimized `m(m - 1)/2`-ancilla circuit. -/
theorem reusedGaussian_final_eq (m : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (σ : Equiv.Perm (Fin (numPairLayers m))) :
    reusedGaussianFinal m α σ = (fullGaussSubnorm m α : ℂ) • gaussianState (m + 1) α := by
  have hα_abs : |α| ≤ 1 := by rw [abs_of_pos hα0]; exact hα1.le
  have hinit_eval := reusedGaussianInit_apply m α
  ext x
  have htop_after : ∀ z : Fin (0 + (m + 1)) → Bool,
      z (Fin.natAdd 0 (Fin.last m)) = true →
        (padAncillaZero 0 (reusedGaussianAfter m α σ (numPairLayers m))).ofLp z = 0 := by
    intro z hz
    dsimp only [padAncillaZero]
    have hall : ∀ i : Fin 0, z (Fin.castAdd (m + 1) i) = false := fun i ↦ Fin.elim0 i
    simp only [eq_true hall, ↓reduceIte]
    rw [reusedGaussianAfter_apply m hα_abs σ le_rfl, hinit_eval]
    have hnf : ¬((fun j ↦ z (Fin.natAdd 0 j)) (Fin.last m) = false) := by
      dsimp only; rw [hz]; decide
    simp only [eq_false hnf, ↓reduceIte, mul_zero]
  dsimp only [reusedGaussianFinal]
  rw [eval_symmetrizeCircuit 0 m _ htop_after (fun _ : Fin 0 ↦ false) x]
  set y : Fin m → Bool := if x (Fin.last m) then Fin.init x else fun j ↦ !(Fin.init x j)
  have hpad_snoc :
      (padAncillaZero 0 (reusedGaussianAfter m α σ (numPairLayers m))).ofLp
        (Fin.append (fun _ : Fin 0 ↦ false) (Fin.snoc y false)) =
      (reusedGaussianAfter m α σ (numPairLayers m)).ofLp (Fin.snoc y false) := by
    dsimp only [padAncillaZero]
    have hall : ∀ i : Fin 0,
        (Fin.append (fun _ : Fin 0 ↦ false) (Fin.snoc y false)) (Fin.castAdd (m + 1) i) = false :=
      fun i ↦ Fin.elim0 i
    simp only [eq_true hall, ↓reduceIte]
    exact congrArg (reusedGaussianAfter m α σ (numPairLayers m)).ofLp
      (funext fun j ↦ Fin.append_right _ _ j)
  rw [hpad_snoc, reusedGaussianAfter_apply m hα_abs σ le_rfl (Fin.snoc y false), hinit_eval]
  simp only [Fin.snoc_last, ↓reduceIte, Fin.snoc_castSucc]
  -- Combine double sum over σ-permuted layers into strictPairs m
  have hsum_layers :
      (∑ r ∈ (univ : Finset (Fin (numPairLayers m))).filter (fun r ↦ r.1 < numPairLayers m),
        ∑ p ∈ layerPairs m (σ r),
          2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) * (bitNat (y p.1) * bitNat (y p.2))) =
      ∑ p ∈ strictPairs m,
        2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) * (bitNat (y p.1) * bitNat (y p.2)) := by
    have hfilt_univ :
        (univ : Finset (Fin (numPairLayers m))).filter (fun r ↦ r.1 < numPairLayers m) = univ := by
      ext r; simp
    rw [hfilt_univ]
    rw [Fintype.sum_equiv σ _
      (fun c ↦ ∑ p ∈ layerPairs m c,
        2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) * (bitNat (y p.1) * bitNat (y p.2))) (fun _ ↦ rfl)]
    rcases layerPairs_partition m with ⟨hpart, hdisj⟩
    rw [← Finset.sum_biUnion (fun a _ b _ h ↦ hdisj h), ← hpart]
  rw [hsum_layers]
  -- Exact same algebraic reduction to fullGaussSubnorm * gaussianState
  have hexp_sum :
      (∑ p ∈ strictPairs m, 2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) * (bitNat (y p.1) * bitNat (y p.2))) +
      (∑ j : Fin m, (2 ^ j.1 + 4 ^ j.1) * bitNat (y j)) =
      natOfBits y ^ 2 + natOfBits y := by
    have hsplit : ∑ j : Fin m, (2 ^ j.1 + 4 ^ j.1) * bitNat (y j) =
        natOfBits y + ∑ j : Fin m, 4 ^ j.1 * bitNat (y j) := by
      rw [natOfBits_eq_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, natOfBits_sq y]; ring
  have hgauss_amp :
      (gaussianState (m + 1) α).ofLp x =
        (((‖gaussianUnnorm (m + 1) α‖⁻¹ * (α ^ (1 / 4 : ℝ) * α ^ (natOfBits y ^ 2 + natOfBits y)) :
          ℝ) : ℂ)) := by
    rw [gaussianState_apply]
    rw [← symmetrize_gaussian_exponent m x]
    have hexp : ((natOfBits y : ℝ) + 1 / 2) ^ 2 =
        ((natOfBits y ^ 2 + natOfBits y : ℕ) : ℝ) + 1 / 4 := by push_cast; ring
    rw [hexp, Real.rpow_add hα0, Real.rpow_natCast]; push_cast; ring
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [hgauss_amp]
  simp only [← Complex.ofReal_mul]
  congr 1
  have hprod_sqrt :
      ∏ j : Fin m, (Real.sqrt (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1))))⁻¹ =
        (Real.sqrt (∏ j : Fin m, (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1)))))⁻¹ := by
    rw [Real.sqrt_prod (univ : Finset (Fin m)) (fun j _ ↦ by positivity),
      ← Finset.prod_inv_distrib]
  have hnorm_eq : ‖gaussianUnnorm (m + 1) α‖ =
      Real.sqrt 2 * α ^ (1 / 4 : ℝ) *
        Real.sqrt (∑ u : Fin m → Bool, (α ^ (natOfBits u ^ 2 + natOfBits u)) ^ 2) := by
    have hrhs_nn : 0 ≤ Real.sqrt 2 * α ^ (1 / 4 : ℝ) *
        Real.sqrt (∑ u : Fin m → Bool, (α ^ (natOfBits u ^ 2 + natOfBits u)) ^ 2) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hα0.le _)) (Real.sqrt_nonneg _)
    have hsq : ‖gaussianUnnorm (m + 1) α‖ ^ 2 =
        (Real.sqrt 2 * α ^ (1 / 4 : ℝ) *
          Real.sqrt (∑ u : Fin m → Bool, (α ^ (natOfBits u ^ 2 + natOfBits u)) ^ 2)) ^ 2 := by
      rw [gaussianUnnorm_norm_sq_eq m hα0, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        ← Real.rpow_natCast (α ^ (1 / 4 : ℝ)), ← Real.rpow_mul hα0.le]
      have h12 : (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 := by norm_num
      rw [h12]
    nlinarith [norm_nonneg (gaussianUnnorm (m + 1) α)]
  have hS_pos : 0 < ∑ u : Fin m → Bool, (α ^ (natOfBits u ^ 2 + natOfBits u)) ^ 2 := by
    refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨fun _ ↦ false, mem_univ _, ?_⟩
    simp [natOfBits_all_false]
  have hD_pos : 0 < ∏ j : Fin m, (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1))) :=
    Finset.prod_pos fun j _ ↦ by positivity
  rw [hprod_sqrt, hnorm_eq, fullGaussSubnorm_eq_div]
  have hpow_comb :
      α ^ (∑ p ∈ strictPairs m,
        2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) * (bitNat (y p.1) * bitNat (y p.2))) *
      α ^ (∑ j : Fin m, (2 ^ j.1 + 4 ^ j.1) * bitNat (y j)) =
      α ^ (natOfBits y ^ 2 + natOfBits y) := by
    rw [← pow_add, hexp_sum]
  have hrtS : Real.sqrt (∑ u : Fin m → Bool, (α ^ (natOfBits u ^ 2 + natOfBits u)) ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hS_pos)
  have hrtD : Real.sqrt (∏ j : Fin m, (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1)))) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hD_pos)
  have hrt2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hα14 : α ^ (1 / 4 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hα0 _)
  calc (Real.sqrt 2)⁻¹ *
        (α ^ (∑ p ∈ strictPairs m,
            2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) * (bitNat (y p.1) * bitNat (y p.2))) *
          ((Real.sqrt (∏ j : Fin m, (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1)))))⁻¹ *
            α ^ (∑ j : Fin m, (2 ^ j.1 + 4 ^ j.1) * bitNat (y j))))
      = (Real.sqrt 2)⁻¹ * (Real.sqrt (∏ j : Fin m, (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1)))))⁻¹ *
          α ^ (natOfBits y ^ 2 + natOfBits y) := by rw [← hpow_comb]; ring
    _ = Real.sqrt (∑ u : Fin m → Bool, (α ^ (natOfBits u ^ 2 + natOfBits u)) ^ 2) /
          Real.sqrt (∏ j : Fin m, (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1)))) *
          ((Real.sqrt 2 * α ^ (1 / 4 : ℝ) *
            Real.sqrt (∑ u : Fin m → Bool, (α ^ (natOfBits u ^ 2 + natOfBits u)) ^ 2))⁻¹ *
            (α ^ (1 / 4 : ℝ) * α ^ (natOfBits y ^ 2 + natOfBits y))) := by
        field_simp [hrtS, hrtD, hrt2, hα14]

/-- Section 4.3 (`main.tex:268`): the product of conditional layer success probabilities in the
ancilla-reused protocol telescopes identically to `(fullGaussSubnorm m α)²` (matching the
unoptimized circuit's success probability regardless of layer order `σ`). -/
theorem reusedGaussian_successProb_eq (m : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (σ : Equiv.Perm (Fin (numPairLayers m))) :
    ∏ k : Fin (numPairLayers m), reusedGaussianLayerProb m α σ k = (fullGaussSubnorm m α) ^ 2 := by
  have hα_abs : |α| ≤ 1 := by rw [abs_of_pos hα0]; exact hα1.le
  have hnorm_pos : ∀ k ≤ numPairLayers m, 0 < ‖reusedGaussianAfter m α σ k‖ ^ 2 := by
    intro k hk
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨fun _ ↦ false, mem_univ _, ?_⟩
    rw [reusedGaussianAfter_apply m hα_abs σ hk]
    have hinit0 : (reusedGaussianInit m α).ofLp (fun _ ↦ false) ≠ 0 := by
      rw [reusedGaussianInit_apply]
      simp only [↓reduceIte, bitNat_false, mul_zero, Finset.sum_const_zero, pow_zero, mul_one]
      have hpos : 0 < ∏ j : Fin m, (Real.sqrt (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1))))⁻¹ :=
        Finset.prod_pos fun j _ ↦ inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
      exact_mod_cast hpos.ne'
    have hpow_ne : ((α ^ (∑ r ∈ (univ : Finset (Fin (numPairLayers m))).filter
        (fun r ↦ r.1 < k), ∑ p ∈ layerPairs m (σ r),
        2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) * (bitNat false * bitNat false)) : ℝ) : ℂ) ≠ 0 := by
      simp
    exact pow_pos (norm_pos_iff.mpr (mul_ne_zero hpow_ne hinit0)) 2
  -- Telescope the product of ratios
  have htelesc : ∀ k (hk : k ≤ numPairLayers m),
      ∏ j ∈ (univ : Finset (Fin (numPairLayers m))).filter (fun j ↦ j.1 < k),
        reusedGaussianLayerProb m α σ j =
      ‖reusedGaussianAfter m α σ k‖ ^ 2 / ‖reusedGaussianAfter m α σ 0‖ ^ 2 := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.not_lt_zero, filter_false, prod_empty]
      exact (div_self (hnorm_pos 0 (Nat.zero_le _)).ne').symm
    | succ k ih =>
      have hk_lt : k < numPairLayers m := by omega
      have hfilt : (univ : Finset (Fin (numPairLayers m))).filter (fun j ↦ j.1 < k + 1) =
          insert ⟨k, hk_lt⟩ ((univ : Finset (Fin (numPairLayers m))).filter (fun j ↦ j.1 < k)) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      rw [hfilt, Finset.prod_insert (by simp), ih (by omega), reusedGaussianLayerProb]
      have hne0 := (hnorm_pos 0 (Nat.zero_le _)).ne'
      have hnk : ‖reusedGaussianAfter m α σ k‖ ≠ 0 := by
        intro h; have := hnorm_pos k (by omega); rw [h] at this; norm_num at this
      field_simp [hne0, hnk]
  have hfilt_all : (univ : Finset (Fin (numPairLayers m))).filter
      (fun j ↦ j.1 < numPairLayers m) = univ := by
    ext j; simp
  have hprod := htelesc (numPairLayers m) le_rfl
  rw [hfilt_all] at hprod
  rw [hprod]
  -- Initial norm is 1 (unitary circuit applied to |0⟩), final norm is fullGaussSubnorm (unitary
  -- symm)
  have hnorm0 : ‖reusedGaussianAfter m α σ 0‖ ^ 2 = 1 := by
    rw [reusedGaussianAfter, reusedGaussianInit, Circuit.norm_run, one_pow]
  have hnorm_final : ‖reusedGaussianAfter m α σ (numPairLayers m)‖ ^ 2 =
      (fullGaussSubnorm m α) ^ 2 := by
    let e0 : (Fin (0 + (m + 1)) → Bool) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun z j ↦ z (Fin.natAdd 0 j)
        invFun := fun x ↦ Fin.append (fun _ : Fin 0 ↦ false) x
        left_inv := fun z ↦ funext fun k ↦ by
          have hk : k = Fin.natAdd 0 ⟨k.1, by omega⟩ := Fin.ext (by dsimp; omega)
          dsimp only
          rw [hk, Fin.append_right]
        right_inv := fun x ↦ funext fun j ↦ Fin.append_right _ _ j }
    have hnorm_pad : ‖padAncillaZero 0 (reusedGaussianAfter m α σ (numPairLayers m))‖ ^ 2 =
        ‖reusedGaussianAfter m α σ (numPairLayers m)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Fintype.sum_equiv e0 _ _ fun z ↦ ?_
      dsimp only [padAncillaZero, e0, Equiv.coe_fn_mk]
      have hall : ∀ i : Fin 0, z (Fin.castAdd (m + 1) i) = false := fun i ↦ Fin.elim0 i
      simp only [eq_true hall, ↓reduceIte]
    have hnorm_final_sq : ‖reusedGaussianFinal m α σ‖ ^ 2 =
        ‖(symmetrizeCircuit 0 m).eval
          (padAncillaZero 0 (reusedGaussianAfter m α σ (numPairLayers m)))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact (Fintype.sum_equiv e0.symm _ _ fun _ ↦ rfl)
    have hsymm_sq : ‖reusedGaussianFinal m α σ‖ ^ 2 =
        ‖reusedGaussianAfter m α σ (numPairLayers m)‖ ^ 2 := by
      rw [hnorm_final_sq, Circuit.norm_eval (symmetrizeCircuit 0 m), hnorm_pad]
    rw [← hsymm_sq, reusedGaussian_final_eq m hα0 hα1 σ, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (fullGaussSubnorm_pos m hα0).le, norm_gaussianState hα0, mul_one]
  rw [hnorm0, div_one, hnorm_final]

/-- Linear single-attempt T-depth bound for the ancilla-reused Gaussian circuit
(`main.tex:35, 268`):
with `L = numPairLayers m ≤ m = n - 1` parallel layers (each of T-depth `T_cc`) and initial
single-qubit layer T-depth `T_init`, total single-attempt T-depth is at most
`T_init + m * T_cc`. -/
theorem reusedGaussian_tDepth_linear (m : ℕ) {T_init T_cc : ℝ} (hcc : 0 ≤ T_cc) :
    T_init + (numPairLayers m : ℝ) * T_cc ≤ T_init + (m : ℝ) * T_cc := by
  have hL : numPairLayers m ≤ m := by
    unfold numPairLayers
    split_ifs <;> omega
  have hLR : (numPairLayers m : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hL
  nlinarith

/-! ### Section 4.4: Optimizing Measurement Order (Equation 16, `main.tex:276-286`) -/

/-- Prefix survival probability `∏_{j < k} p_j` (with empty product `1` for `k = 0`). -/
def prefixProd {L : ℕ} (p : Fin L → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ (univ : Finset (Fin L)).filter (fun j ↦ j.1 < k), p j

/-- Total single-attempt success probability `p_s = ∏_{k=1}^L p_k` (`main.tex:279`). -/
def totalSuccessProb {L : ℕ} (p : Fin L → ℝ) : ℝ :=
  ∏ j : Fin L, p j

/-- Total expected T-depth under early-abort sequential Repeat-Until-Success
(Equation 16, `main.tex:282`):
`E = (1 / p_s) * (n₀ + ∑_{k=1}^L n_k * ∏_{j=1}^{k-1} p_j)`. -/
noncomputable def expectedTDepth {L : ℕ} (n0 : ℝ) (nk p : Fin L → ℝ) : ℝ :=
  (totalSuccessProb p)⁻¹ * (n0 + ∑ k : Fin L, nk k * prefixProd p k.1)

theorem prefixProd_zero {L : ℕ} (p : Fin L → ℝ) : prefixProd p 0 = 1 := by
  simp [prefixProd]

theorem prefixProd_succ {L : ℕ} (p : Fin L → ℝ) {k : ℕ} (hk : k < L) :
    prefixProd p (k + 1) = prefixProd p k * p ⟨k, hk⟩ := by
  unfold prefixProd
  have hfilt : (univ : Finset (Fin L)).filter (fun j ↦ j.1 < k + 1) =
      insert ⟨k, hk⟩ ((univ : Finset (Fin L)).filter (fun j ↦ j.1 < k)) := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  rw [hfilt, Finset.prod_insert (by simp), mul_comm]

theorem prefixProd_all {L : ℕ} (p : Fin L → ℝ) : prefixProd p L = totalSuccessProb p := by
  unfold prefixProd totalSuccessProb
  congr 1; ext j; simp

/-- Telescoping sum of failure probabilities `q_m = (∏_{j < m} p_j) (1 - p_m)` from layer `r`
onwards equals `∏_{j < r} p_j - p_s`. -/
theorem sum_failProb_ge {L : ℕ} (p : Fin L → ℝ) {r : ℕ} (hr : r ≤ L) :
    ∑ m ∈ (univ : Finset (Fin L)).filter (fun m ↦ r ≤ m.1),
      prefixProd p m.1 * (1 - p m) = prefixProd p r - totalSuccessProb p := by
  -- Induction on d = L - r
  obtain ⟨d, hd⟩ : ∃ d, r + d = L := ⟨L - r, by omega⟩
  induction d generalizing r with
  | zero =>
    have hrL : r = L := by omega
    subst hrL
    rw [prefixProd_all, sub_self]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hm
    omega
  | succ d ih =>
    have hr_lt : r < L := by omega
    have hfilt : (univ : Finset (Fin L)).filter (fun m ↦ r ≤ m.1) =
        insert ⟨r, hr_lt⟩ ((univ : Finset (Fin L)).filter (fun m ↦ r + 1 ≤ m.1)) := by
      ext m; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp), ih (by omega) (by omega)]
    have hstep := prefixProd_succ p hr_lt
    linarith

/-- Total failure probability across all layers equals `p_f = 1 - p_s` (`main.tex:279`). -/
theorem sum_failProb_all {L : ℕ} (p : Fin L → ℝ) :
    ∑ m : Fin L, prefixProd p m.1 * (1 - p m) = 1 - totalSuccessProb p := by
  have h := sum_failProb_ge p (Nat.zero_le L)
  have hfilt : (univ : Finset (Fin L)).filter (fun m ↦ 0 ≤ m.1) = univ := by
    ext m; simp
  rw [hfilt, prefixProd_zero] at h
  exact h

/-- Section 4.4 (`main.tex:279`): exact expected T-depth numerator of a failed attempt equals
`(1 - p_s) (n₀ + n₁) + ∑_{k ≥ 2} n_k (∏_{j < k} p_j - p_s)`. -/
theorem failed_attempt_cost_identity {L : ℕ} (hL : 1 ≤ L) (n0 : ℝ) (nk p : Fin L → ℝ) :
    ∑ m : Fin L, (prefixProd p m.1 * (1 - p m)) *
        (n0 + ∑ k ∈ (univ : Finset (Fin L)).filter (fun k ↦ k.1 ≤ m.1), nk k) =
      (1 - totalSuccessProb p) * (n0 + nk ⟨0, hL⟩) +
        ∑ k ∈ (univ : Finset (Fin L)).filter (fun k ↦ 1 ≤ k.1),
          nk k * (prefixProd p k.1 - totalSuccessProb p) := by
  have hsplit : ∀ m : Fin L,
      (prefixProd p m.1 * (1 - p m)) *
        (n0 + ∑ k ∈ (univ : Finset (Fin L)).filter (fun k ↦ k.1 ≤ m.1), nk k) =
      (prefixProd p m.1 * (1 - p m)) * n0 +
        ∑ k : Fin L, if k.1 ≤ m.1 then (prefixProd p m.1 * (1 - p m)) * nk k else 0 := by
    intro m
    rw [mul_add, Finset.mul_sum, Finset.sum_filter]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_failProb_all, Finset.sum_comm]
  have hinner : ∀ k : Fin L,
      (∑ m : Fin L, if k.1 ≤ m.1 then prefixProd p m.1 * (1 - p m) * nk k else 0) =
      nk k * (prefixProd p k.1 - totalSuccessProb p) := by
    intro k
    rw [← Finset.sum_filter]
    have hmul : ∑ m ∈ (univ : Finset (Fin L)).filter (fun m ↦ k.1 ≤ m.1),
        prefixProd p m.1 * (1 - p m) * nk k =
        (∑ m ∈ (univ : Finset (Fin L)).filter (fun m ↦ k.1 ≤ m.1),
          prefixProd p m.1 * (1 - p m)) * nk k := by
      rw [Finset.sum_mul]
    rw [hmul, sum_failProb_ge p (le_of_lt k.2), mul_comm]
  simp_rw [hinner]
  have huniv_split : (univ : Finset (Fin L)) =
      insert ⟨0, hL⟩ ((univ : Finset (Fin L)).filter (fun k ↦ 1 ≤ k.1)) := by
    ext k; simp only [mem_univ, mem_insert, mem_filter, true_and, Fin.ext_iff, true_iff]; omega
  conv_lhs => rw [huniv_split]
  rw [Finset.sum_insert (by simp), prefixProd_zero]
  ring

/-- Equation 16 (`main.tex:282`): combining the successful-attempt T-depth `n₀ + ∑ n_k` with the
failed-attempt T-depth yields the exact single-attempt expected T-depth
`n₀ + ∑_{k=1}^L n_k ∏_{j=1}^{k-1} p_j`, so the unique solution `E` to the RUS renewal equation
`E = p_s (n₀ + ∑ n_k) + ∑_m q_m (n₀ + ∑_{k ≤ m} n_k + E)` is `expectedTDepth n0 nk p`. -/
theorem expectedTDepth_renewal_eq {L : ℕ} (n0 : ℝ) (nk p : Fin L → ℝ)
    (hps : totalSuccessProb p ≠ 0) :
    let E := expectedTDepth n0 nk p
    E = totalSuccessProb p * (n0 + ∑ k : Fin L, nk k) +
      ∑ m : Fin L, (prefixProd p m.1 * (1 - p m)) *
        (n0 + (∑ k ∈ (univ : Finset (Fin L)).filter (fun k ↦ k.1 ≤ m.1), nk k) + E) := by
  intro E
  have hsingle :
      totalSuccessProb p * (n0 + ∑ k : Fin L, nk k) +
        ∑ m : Fin L, (prefixProd p m.1 * (1 - p m)) *
          (n0 + ∑ k ∈ (univ : Finset (Fin L)).filter (fun k ↦ k.1 ≤ m.1), nk k) =
      n0 + ∑ k : Fin L, nk k * prefixProd p k.1 := by
    cases L with
    | zero => simp [totalSuccessProb]
    | succ L' =>
      rw [failed_attempt_cost_identity (Nat.succ_pos L')]
      have hsum_split : (∑ k : Fin (L' + 1), nk k) =
          nk 0 + ∑ k ∈ (univ : Finset (Fin (L' + 1))).filter (fun k ↦ 1 ≤ k.1), nk k := by
        have huniv : (univ : Finset (Fin (L' + 1))) =
            insert 0 ((univ : Finset (Fin (L' + 1))).filter (fun k ↦ 1 ≤ k.1)) := by
          ext k; simp only [mem_univ, mem_insert, mem_filter, true_and, Fin.ext_iff, true_iff]
          change k.1 = 0 ∨ 1 ≤ k.1; omega
        conv_lhs => rw [huniv]
        rw [Finset.sum_insert (by simp)]
      have htarget_split : (∑ k : Fin (L' + 1), nk k * prefixProd p k.1) =
          nk 0 + ∑ k ∈ (univ : Finset (Fin (L' + 1))).filter (fun k ↦ 1 ≤ k.1),
            nk k * prefixProd p k.1 := by
        have huniv : (univ : Finset (Fin (L' + 1))) =
            insert 0 ((univ : Finset (Fin (L' + 1))).filter (fun k ↦ 1 ≤ k.1)) := by
          ext k; simp only [mem_univ, mem_insert, mem_filter, true_and, Fin.ext_iff, true_iff]
          change k.1 = 0 ∨ 1 ≤ k.1; omega
        conv_lhs => rw [huniv]
        rw [Finset.sum_insert (by simp)]
        simp [prefixProd_zero]
      rw [hsum_split, htarget_split]
      have hcomb : totalSuccessProb p * (∑ k ∈ (univ : Finset (Fin (L' + 1))).filter (fun k ↦ 1 ≤
        k.1), nk k) +
          ∑ k ∈ (univ : Finset (Fin (L' + 1))).filter (fun k ↦ 1 ≤ k.1),
            nk k * (prefixProd p k.1 - totalSuccessProb p) =
          ∑ k ∈ (univ : Finset (Fin (L' + 1))).filter (fun k ↦ 1 ≤ k.1),
            nk k * prefixProd p k.1 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have h0 : (⟨0, Nat.succ_pos L'⟩ : Fin (L' + 1)) = 0 := rfl
      rw [h0]
      linarith
  have hsplit_E :
      ∑ m : Fin L, (prefixProd p m.1 * (1 - p m)) *
        (n0 + (∑ k ∈ (univ : Finset (Fin L)).filter (fun k ↦ k.1 ≤ m.1), nk k) + E) =
      (∑ m : Fin L, (prefixProd p m.1 * (1 - p m)) *
        (n0 + ∑ k ∈ (univ : Finset (Fin L)).filter (fun k ↦ k.1 ≤ m.1), nk k)) +
      (1 - totalSuccessProb p) * E := by
    have hpt : ∀ m : Fin L,
        (prefixProd p m.1 * (1 - p m)) *
          (n0 + (∑ k ∈ (univ : Finset (Fin L)).filter (fun k ↦ k.1 ≤ m.1), nk k) + E) =
        (prefixProd p m.1 * (1 - p m)) *
          (n0 + ∑ k ∈ (univ : Finset (Fin L)).filter (fun k ↦ k.1 ≤ m.1), nk k) +
        (prefixProd p m.1 * (1 - p m)) * E := fun m ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, sum_failProb_all]
  rw [hsplit_E, ← add_assoc, hsingle]
  have hE_mul : totalSuccessProb p * E = n0 + ∑ k : Fin L, nk k * prefixProd p k.1 := by
    dsimp only [E, expectedTDepth]
    rw [← mul_assoc, mul_inv_cancel₀ hps, one_mul]
  linarith

/-- Early-abort sequential RUS expected T-depth is always at most standard RUS expected T-depth
`(n₀ + ∑ n_k) / p_s` (Section 4.4, `main.tex:279-283`). -/
theorem expectedTDepth_le_standardRUS {L : ℕ} (n0 : ℝ) (nk p : Fin L → ℝ)
    (hnk : ∀ k, 0 ≤ nk k) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k ≤ 1) :
    expectedTDepth n0 nk p ≤ (n0 + ∑ k : Fin L, nk k) / totalSuccessProb p := by
  unfold expectedTDepth
  rw [div_eq_inv_mul]
  have hps_pos : 0 < totalSuccessProb p := Finset.prod_pos fun k _ ↦ hp0 k
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hps_pos.le)
  refine add_le_add_right ?_ _
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hpref : prefixProd p k.1 ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ (hp0 j).le) (fun j _ ↦ hp1 j)
  nlinarith [hnk k]

/-- Adjacent-swap characterization (Smith's rule) for Equation 16: swapping adjacent layers `i`
and `i + 1` leaves `totalSuccessProb` invariant and does not decrease `expectedTDepth` iff
`(1 - p (i + 1)) * nk i ≤ (1 - p i) * nk (i + 1)`. -/
theorem expectedTDepth_swap_adj_le {L : ℕ} (n0 : ℝ) (nk p : Fin L → ℝ)
    (hp0 : ∀ k, 0 < p k) {i : ℕ} (hi : i + 1 < L) :
    let sw : Equiv.Perm (Fin L) := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩
    expectedTDepth n0 nk p ≤ expectedTDepth n0 (nk ∘ sw) (p ∘ sw) ↔
      (1 - p ⟨i + 1, hi⟩) * nk ⟨i, by omega⟩ ≤ (1 - p ⟨i, by omega⟩) * nk ⟨i + 1, hi⟩ := by
  intro sw
  set a : Fin L := ⟨i, by omega⟩
  set b : Fin L := ⟨i + 1, hi⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hsw_eq : sw = Equiv.swap a b := rfl
  have hps_eq : totalSuccessProb (p ∘ sw) = totalSuccessProb p :=
    Fintype.prod_equiv sw (p ∘ sw) p (fun _ ↦ rfl)
  have hps_pos : 0 < totalSuccessProb p := Finset.prod_pos fun k _ ↦ hp0 k
  unfold expectedTDepth
  rw [hps_eq, mul_le_mul_iff_right₀ (inv_pos.mpr hps_pos), add_le_add_iff_left]
  -- Prefix products agree for all k ≠ b
  have hpref_eq_of_ne : ∀ k : Fin L, k ≠ b → prefixProd (p ∘ sw) k.1 = prefixProd p k.1 := by
    intro k hk
    unfold prefixProd
    by_cases hlt : k.1 ≤ i
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp only [mem_filter, mem_univ, true_and] at hj
      have hja : j ≠ a := by intro h; subst h; dsimp [a] at hj; omega
      have hjb : j ≠ b := by intro h; subst h; dsimp [b] at hj; omega
      rw [Function.comp_apply, hsw_eq, Equiv.swap_apply_of_ne_of_ne hja hjb]
    · have hge : i + 2 ≤ k.1 := by
        have hk_ne : k.1 ≠ i + 1 := fun h ↦ hk (Fin.ext h)
        omega
      refine Finset.prod_bij (fun j _ ↦ sw j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        rw [hsw_eq]
        by_cases hja : j = a
        · subst hja; simp [a, b]; omega
        · by_cases hjb : j = b
          · subst hjb; simp [a, b]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hja hjb]; exact hj
      · intro j₁ _ j₂ _ h; exact sw.injective h
      · intro j hj
        refine ⟨sw j, ?_, by simp [hsw_eq]⟩
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        rw [hsw_eq]
        by_cases hja : j = a
        · subst hja; simp [a, b]; omega
        · by_cases hjb : j = b
          · subst hjb; simp [a, b]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hja hjb]; exact hj
      · intro j _; rfl
  -- Split both sums into {a, b} and the complement
  have hsplit : ∀ f : Fin L → ℝ,
      (∑ k : Fin L, f k) = f a + f b + ∑ k ∈ (univ.erase a).erase b, f k := by
    intro f
    have hb_mem : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
    rw [← Finset.add_sum_erase univ f (mem_univ a), ← Finset.add_sum_erase (univ.erase a) f hb_mem]
    ring
  rw [hsplit, hsplit]
  have hrest : ∑ k ∈ (univ.erase a).erase b, (nk ∘ sw) k * prefixProd (p ∘ sw) k.1 =
      ∑ k ∈ (univ.erase a).erase b, nk k * prefixProd p k.1 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkb : k ≠ b := Finset.ne_of_mem_erase hk
    have hka : k ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    rw [hpref_eq_of_ne k hkb, Function.comp_apply, hsw_eq, Equiv.swap_apply_of_ne_of_ne hka hkb]
  rw [hrest, add_le_add_iff_right]
  have hpref_a : prefixProd (p ∘ sw) a.1 = prefixProd p i := hpref_eq_of_ne a hab
  have hpref_b1 : prefixProd p b.1 = prefixProd p i * p a := prefixProd_succ p (by omega)
  have hpref_b2 : prefixProd (p ∘ sw) b.1 = prefixProd p i * p b := by
    have := prefixProd_succ (p ∘ sw) (by omega : i < L)
    change prefixProd (p ∘ sw) (i + 1) = prefixProd (p ∘ sw) i * (p ∘ sw) a at this
    rw [hpref_a, Function.comp_apply, hsw_eq, Equiv.swap_apply_left] at this
    exact this
  have hswa : (nk ∘ sw) a = nk b := by rw [Function.comp_apply, hsw_eq, Equiv.swap_apply_left]
  have hswb : (nk ∘ sw) b = nk a := by rw [Function.comp_apply, hsw_eq, Equiv.swap_apply_right]
  rw [hpref_a, hpref_b1, hpref_b2, hswa, hswb]
  have hpref_pos : 0 < prefixProd p i := Finset.prod_pos fun j _ ↦ hp0 j
  have hfact1 : nk a * prefixProd p i + nk b * (prefixProd p i * p a) =
      prefixProd p i * (nk a + p a * nk b) := by ring
  have hfact2 : nk b * prefixProd p i + nk a * (prefixProd p i * p b) =
      prefixProd p i * (nk b + p b * nk a) := by ring
  rw [hfact1, hfact2, mul_le_mul_iff_right₀ hpref_pos]
  constructor <;> intro h <;> linarith

/-- Number of inversions of a permutation `σ : Equiv.Perm (Fin L)`. -/
private def permInversions {L : ℕ} (σ : Equiv.Perm (Fin L)) : ℕ :=
  ((strictPairs L).filter fun p ↦ σ p.2 < σ p.1).card

/-- Every non-identity permutation on `Fin L` has an adjacent inversion `σ (i + 1) < σ i`. -/
private theorem exists_adj_inversion {L : ℕ} {σ : Equiv.Perm (Fin L)} (h : σ ≠ 1) :
    ∃ (i : ℕ) (hi : i + 1 < L), σ ⟨i + 1, hi⟩ < σ ⟨i, by omega⟩ := by
  by_contra hno
  push Not at hno
  have hmono : Monotone σ := by
    intro a b hab
    obtain ⟨d, hd⟩ : ∃ d, a.1 + d = b.1 := ⟨b.1 - a.1, by omega⟩
    clear hab
    induction d generalizing a with
    | zero =>
      have : a = b := Fin.ext (by omega)
      rw [this]
    | succ d ih =>
      have hstep : a.1 + 1 < L := by omega
      have h1 : σ a ≤ σ ⟨a.1 + 1, hstep⟩ := hno a.1 hstep
      have h2 : σ ⟨a.1 + 1, hstep⟩ ≤ σ b := by apply ih; dsimp; omega
      exact le_trans h1 h2
  have hstrict : StrictMono σ := hmono.strictMono_of_injective σ.injective
  have hle_of_strict : ∀ (f : Fin L → Fin L), StrictMono f → ∀ x : Fin L, x ≤ f x := by
    intro f hf x
    cases L with
    | zero => exact Fin.elim0 x
    | succ L' =>
      induction x using Fin.induction with
      | zero => exact Fin.zero_le _
      | succ x ih =>
        have hlt : f x.castSucc < f x.succ := hf Fin.castSucc_lt_succ
        have h1 : x.1 ≤ (f x.castSucc).1 := ih
        have h2 : (f x.castSucc).1 < (f x.succ).1 := hlt
        change x.succ.1 ≤ (f x.succ).1
        simp only [Fin.val_succ]
        omega
  have hstrict_symm : StrictMono σ.symm := by
    intro u v huv
    by_contra hge_uv
    have hle_uv : σ.symm v ≤ σ.symm u := not_lt.mp hge_uv
    have := hstrict.monotone hle_uv
    rw [σ.apply_symm_apply, σ.apply_symm_apply] at this
    exact not_le_of_gt huv this
  apply h
  ext k
  have hle_k : k ≤ σ k := hle_of_strict σ hstrict k
  have hge_k : σ k ≤ k := by
    have := hle_of_strict σ.symm hstrict_symm (σ k)
    rwa [σ.symm_apply_apply] at this
  exact le_antisymm hge_k hle_k

/-- Swapping an adjacent inversion strictly decreases `permInversions`. -/
private theorem permInversions_swap_adj_lt {L : ℕ} (σ : Equiv.Perm (Fin L)) {i : ℕ}
    (hi : i + 1 < L) (hinv : σ ⟨i + 1, hi⟩ < σ ⟨i, by omega⟩) :
    permInversions (σ * Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) < permInversions σ := by
  set a : Fin L := ⟨i, by omega⟩
  set b : Fin L := ⟨i + 1, hi⟩
  set sw : Equiv.Perm (Fin L) := Equiv.swap a b
  set σ' : Equiv.Perm (Fin L) := σ * sw
  have hab : a < b := by change i < i + 1; omega
  let S := (strictPairs L).filter fun p ↦ σ p.2 < σ p.1
  let S' := (strictPairs L).filter fun p ↦ σ' p.2 < σ' p.1
  let f : Fin L × Fin L → Fin L × Fin L := fun p ↦ (sw p.1, sw p.2)
  have hmaps : ∀ p ∈ S', f p ∈ S.erase (a, b) := by
    intro p hp
    simp only [S', mem_filter, mem_strictPairs] at hp
    rcases hp with ⟨hp_lt, hp_inv⟩
    have hne_ab : p ≠ (a, b) := by
      intro heq; subst heq
      have : σ' b < σ' a := hp_inv
      simp only [σ', Equiv.Perm.coe_mul, Function.comp_apply, sw, Equiv.swap_apply_left,
        Equiv.swap_apply_right] at this
      exact lt_asymm hinv this
    have hfp_lt : sw p.1 < sw p.2 := by
      by_cases h1a : p.1 = a
      · have h2b : p.2 ≠ b := fun h2 ↦ hne_ab (Prod.ext h1a h2)
        have h2a : p.2 ≠ a := ne_of_gt (h1a ▸ hp_lt)
        rw [h1a, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2a h2b]
        change i + 1 < p.2.1
        have : a.1 < p.2.1 := h1a ▸ hp_lt
        have h2ne : p.2.1 ≠ i + 1 := fun h ↦ h2b (Fin.ext h)
        dsimp [a] at this; omega
      · by_cases h1b : p.1 = b
        · have h2a : p.2 ≠ a := ne_of_gt (lt_trans hab (h1b ▸ hp_lt))
          have h2b : p.2 ≠ b := ne_of_gt (h1b ▸ hp_lt)
          rw [h1b, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h2a h2b]
          exact lt_trans hab (h1b ▸ hp_lt)
        · rw [Equiv.swap_apply_of_ne_of_ne h1a h1b]
          by_cases h2a : p.2 = a
          · rw [h2a, Equiv.swap_apply_left]
            exact lt_trans (h2a ▸ hp_lt) hab
          · by_cases h2b : p.2 = b
            · rw [h2b, Equiv.swap_apply_right]
              have hlt_b : p.1 < b := h2b ▸ hp_lt
              have : p.1.1 < i + 1 := hlt_b
              have h1ne : p.1.1 ≠ i := fun h ↦ h1a (Fin.ext h)
              change p.1.1 < i; omega
            · rw [Equiv.swap_apply_of_ne_of_ne h2a h2b]; exact hp_lt
    have hfp_ne : f p ≠ (a, b) := by
      intro h
      have h1 : sw p.1 = a := congrArg Prod.fst h
      have h2 : sw p.2 = b := congrArg Prod.snd h
      have hp1 : p.1 = b := by simpa [sw] using congrArg sw h1
      have hp2 : p.2 = a := by simpa [sw] using congrArg sw h2
      rw [hp1, hp2] at hp_lt
      exact lt_asymm hab hp_lt
    refine mem_erase.mpr ⟨hfp_ne, ?_⟩
    simp only [S, mem_filter, mem_strictPairs, f]
    exact ⟨hfp_lt, hp_inv⟩
  have hinj : Set.InjOn f S' := by
    intro p _ q _ h
    exact Prod.ext (sw.injective (congrArg Prod.fst h)) (sw.injective (congrArg Prod.snd h))
  have hle : S'.card ≤ (S.erase (a, b)).card := Finset.card_le_card_of_injOn f hmaps hinj
  have hab_mem : (a, b) ∈ S := by
    simp only [S, mem_filter, mem_strictPairs]
    exact ⟨hab, hinv⟩
  have herase : (S.erase (a, b)).card < S.card := Finset.card_erase_lt_of_mem hab_mem
  exact lt_of_le_of_lt hle herase

/-- **Global Optimality Theorem (Smith's Rule for Equation 16, Section 4.4, `main.tex:282-285`)**:
If layer success probabilities satisfy `0 < p_k` and the layers are ordered in non-decreasing
Smith ratio `(1 - p_j) n_i ≤ (1 - p_i) n_j` for all `i ≤ j`, then the identity ordering minimizes
Equation 16 (`expectedTDepth`) over ALL permutations `σ : Equiv.Perm (Fin L)`. -/
theorem expectedTDepth_perm_ge_of_smith_sorted {L : ℕ} (n0 : ℝ) (nk p : Fin L → ℝ)
    (hp0 : ∀ k, 0 < p k)
    (hsorted : ∀ i j : Fin L, i ≤ j → (1 - p j) * nk i ≤ (1 - p i) * nk j)
    (σ : Equiv.Perm (Fin L)) :
    expectedTDepth n0 nk p ≤ expectedTDepth n0 (nk ∘ σ) (p ∘ σ) := by
  -- Strong induction on permInversions σ
  suffices ∀ (m : ℕ) (τ : Equiv.Perm (Fin L)), permInversions τ = m →
      expectedTDepth n0 nk p ≤ expectedTDepth n0 (nk ∘ τ) (p ∘ τ) by
    exact this (permInversions σ) σ rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro τ hm
    by_cases hτ : τ = 1
    · subst hτ; rfl
    · obtain ⟨i, hi, hinv⟩ := exists_adj_inversion hτ
      set sw : Equiv.Perm (Fin L) := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩
      set τ' : Equiv.Perm (Fin L) := τ * sw
      have hlt : permInversions τ' < m := hm ▸ permInversions_swap_adj_lt τ hi hinv
      have hih : expectedTDepth n0 nk p ≤ expectedTDepth n0 (nk ∘ τ') (p ∘ τ') :=
        ih (permInversions τ') hlt τ' rfl
      have hstep : expectedTDepth n0 (nk ∘ τ') (p ∘ τ') ≤ expectedTDepth n0 (nk ∘ τ) (p ∘ τ) := by
        have hcomp_n : (nk ∘ τ') ∘ sw = nk ∘ τ := by
          ext k; simp [τ', sw]
        have hcomp_p : (p ∘ τ') ∘ sw = p ∘ τ := by
          ext k; simp [τ', sw]
        rw [← hcomp_n, ← hcomp_p]
        have hsw_iff := expectedTDepth_swap_adj_le n0 (nk ∘ τ') (p ∘ τ') (fun k ↦ hp0 (τ' k)) hi
        dsimp only at hsw_iff
        rw [hsw_iff]
        have h1 : τ' ⟨i, by omega⟩ = τ ⟨i + 1, hi⟩ := by simp [τ', sw]
        have h2 : τ' ⟨i + 1, hi⟩ = τ ⟨i, by omega⟩ := by simp [τ', sw]
        simp only [Function.comp_apply, h1, h2]
        exact hsorted (τ ⟨i + 1, hi⟩) (τ ⟨i, by omega⟩) (le_of_lt hinv)
      exact le_trans hih hstep

/-- Uniform-cost optimality corollary (Section 4.4 & Section 5, `main.tex:285, 293`): when all
layers share the same non-negative T-depth `c ≥ 0` and `0 < p_k`, sorting layers in non-decreasing
order of success probability (`Monotone p`, lowest success probability first) globally minimizes
Equation 16 over all layer permutations `σ`. -/
theorem expectedTDepth_perm_ge_of_prob_sorted {L : ℕ} (n0 c : ℝ) (hc : 0 ≤ c) (p : Fin L → ℝ)
    (hp0 : ∀ k, 0 < p k) (hmono : Monotone p) (σ : Equiv.Perm (Fin L)) :
    expectedTDepth n0 (fun _ ↦ c) p ≤ expectedTDepth n0 (fun _ ↦ c) (p ∘ σ) := by
  have h := expectedTDepth_perm_ge_of_smith_sorted n0 (fun _ ↦ c) p hp0
    (fun i j hij ↦ by nlinarith [hmono hij]) σ
  simpa [Function.comp_def] using h

/-- Concrete clarification of the informal unequal-cost remark in Section 4.4 (`main.tex:285`):
for two layers with equal success probability `p = ![1/2, 1/2]` and unequal T-depths `1` and `10`
(`n₀ = 0`), placing the *smaller* T-depth first gives expected T-depth `24`, strictly less than
`42` when placing the larger T-depth first. -/
theorem expectedTDepth_smaller_cost_first_example :
    expectedTDepth (L := 2) 0 ![1, 10] ![1 / 2, 1 / 2] = 24 ∧
      expectedTDepth (L := 2) 0 ![10, 1] ![1 / 2, 1 / 2] = 42 ∧
      expectedTDepth (L := 2) 0 ![1, 10] ![1 / 2, 1 / 2] <
        expectedTDepth (L := 2) 0 ![10, 1] ![1 / 2, 1 / 2] := by
  have h1 : expectedTDepth (L := 2) 0 ![1, 10] ![1 / 2, 1 / 2] = 24 := by
    unfold expectedTDepth totalSuccessProb prefixProd
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hf0 : (univ : Finset (Fin 2)).filter (fun j ↦ j.1 < 0) = ∅ := by decide
    have hf1 : (univ : Finset (Fin 2)).filter (fun j ↦ j.1 < 1) = {0} := by decide
    rw [hf0, hf1]
    norm_num
  have h2 : expectedTDepth (L := 2) 0 ![10, 1] ![1 / 2, 1 / 2] = 42 := by
    unfold expectedTDepth totalSuccessProb prefixProd
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hf0 : (univ : Finset (Fin 2)).filter (fun j ↦ j.1 < 0) = ∅ := by decide
    have hf1 : (univ : Finset (Fin 2)).filter (fun j ↦ j.1 < 1) = {0} := by decide
    rw [hf0, hf1]
    norm_num
  exact ⟨h1, h2, by linarith⟩

/-! ### Non-Degenerate Intended-Domain Witnesses (Figures 8, 9, and 12) -/

/-- Non-degenerate witness matching Figure 8 (`n = 6` data qubits, `m = 5`, `α = 1/2`):
`fullGaussianCircuit 5 (1/2)` uses `5` single-qubit rotations, `10` doubly-controlled rotations,
and `10` persistent ancillas, prepares `gaussianState 6 (1/2)`, and strictly boosts
subnormalization over the unmerged circuit. -/
theorem witness_fig8_six_qubit_gaussian :
    (fullGaussianCircuit 5 (1 / 2 : ℝ)).length = 21 ∧
      unmergedGaussSubnorm 5 (1 / 2 : ℝ) < fullGaussSubnorm 5 (1 / 2 : ℝ) ∧
      IsStatePreparation (a_c := 0) (a_p := 10)
        (fullGaussianCircuit 5 (1 / 2 : ℝ)) (fullGaussSubnorm 5 (1 / 2 : ℝ) : ℂ)
        (gaussianState 6 (1 / 2 : ℝ)) :=
  ⟨by rw [fullGaussianCircuit_length],
   fullGaussSubnorm_gt_unmerged (by decide) (by norm_num) (by norm_num),
   fullGaussianCircuit_isStatePreparation 5 (by norm_num) (by norm_num)⟩

/-- Non-degenerate witness matching Figure 9 (`n = 7` data qubits, `m = 6`, `α = 1/2`):
the round-robin schedule uses `5` parallel layers of `3` vertex-disjoint pairs on `3` reused
ancillas and reproduces the exact normalized 7-qubit Gaussian state and total success
probability. -/
theorem witness_fig9_seven_qubit_reused :
    numPairLayers 6 = 5 ∧
      (∀ c : Fin (numPairLayers 6), (layerPairs 6 c).card = 3) ∧
      reusedGaussianFinal 6 (1 / 2 : ℝ) 1 =
        (fullGaussSubnorm 6 (1 / 2 : ℝ) : ℂ) • gaussianState 7 (1 / 2 : ℝ) ∧
      ∏ k : Fin (numPairLayers 6), reusedGaussianLayerProb 6 (1 / 2 : ℝ) 1 k =
        (fullGaussSubnorm 6 (1 / 2 : ℝ)) ^ 2 :=
  ⟨by decide,
   fun c ↦ card_layerPairs 6 c,
   reusedGaussian_final_eq 6 (by norm_num) (by norm_num) 1,
   reusedGaussian_successProb_eq 6 (by norm_num) (by norm_num) 1⟩

attribute [nolint defsWithUnderscore] numPairLayers pairColor layerPairs reusedLayerSpecs
  reusedLayerCircuit padAncillaZero reusedLayerStep reusedGaussianInit reusedGaussianAfter
  reusedGaussianFinal reusedGaussianLayerProb prefixProd totalSuccessProb expectedTDepth

end Papers.arxiv_2508_03987
