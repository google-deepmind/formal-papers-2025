module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: En-Jui Chang, "Overlapped-repetition Shor
   codes achieving fourfold asymptotic rate", arXiv:2510.21030 (v2),
   https://arxiv.org/abs/2510.21030v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21030.CSSPrelims
public import Papers.arxiv_2510_21030.OverlappedRepetition

import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Inner-Overlapped Shor Quantum CSS Codes

This module formalizes the inner-code overlapped Shor construction from En-Jui Chang,
*"Overlapped-repetition Shor codes achieving fourfold asymptotic rate"* (`arXiv:2510.21030v2`),
Section III.B (, p. 4, lines 323–375, Eqs. (5)–(7)), under standard Lean
axioms.

Concatenating an inner $[((k + 1)d - 1)(d - \ell) + \ell, (k + 1)d - 1, d]_2$ overlapped
repetition code ($k_i = (k + 1)d - 1$) with $k + 1$ independent outer $[d, 1, d]_2$ repetition
codes across the $k_i + 1 = (k + 1)d$ inner blocks produces the canonical
`QuantumCoding.CSSCode` `innerOverlappedShorCSS k d ℓ` with parameters
$[[((k + 1)d - 1)(d - \ell) + \ell, k, d]]$.

## Main declarations

* `Papers.arxiv_2510_21030.innerKi`, `Papers.arxiv_2510_21030.InnerShorCoord`,
  `Papers.arxiv_2510_21030.card_innerShorCoord`,
  `Papers.arxiv_2510_21030.inner_sub_outer_qubits`: coordinate carrier and qubit count
  comparison against the outer-overlapped Shor construction.
* `Papers.arxiv_2510_21030.innerBlockIndicator`,
  `Papers.arxiv_2510_21030.innerShorXMatrix`, `Papers.arxiv_2510_21030.innerShorZMatrix`,
  `Papers.arxiv_2510_21030.innerOverlappedShorCSS`,
  `Papers.arxiv_2510_21030.innerOverlappedShorCSS_commutes`: stabilizer check matrices and CSS
  commutativity.
* `Papers.arxiv_2510_21030.innerOverlappedShorCSS_zCheckWeight_inl`,
  `Papers.arxiv_2510_21030.innerOverlappedShorCSS_zCheckWeight_inr_inl`,
  `Papers.arxiv_2510_21030.innerOverlappedShorCSS_zCheckWeight_inr_inr`,
  `Papers.arxiv_2510_21030.innerOverlappedShorCSS_xCheckWeight_last`,
  `Papers.arxiv_2510_21030.innerOverlappedShorCSS_xCheckWeight_of_ne_last`: exact stabilizer
  check weights and weight distributions.
* `Papers.arxiv_2510_21030.linearIndependent_row_innerShorXMatrix`,
  `Papers.arxiv_2510_21030.linearIndependent_row_innerShorZMatrix`,
  `Papers.arxiv_2510_21030.innerOverlappedShorCSS_logicalDim`,
  `Papers.arxiv_2510_21030.innerOverlappedShorCSS_xDist`,
  `Papers.arxiv_2510_21030.innerOverlappedShorCSS_zDist`,
  `Papers.arxiv_2510_21030.innerRepetition_dim`,
  `Papers.arxiv_2510_21030.innerRepetition_hammingMinDist`,
  `Papers.arxiv_2510_21030.innerOverlappedShorCSS_dist`,
  `Papers.arxiv_2510_21030.innerOverlappedShorCSS_pauliDistance`: inner overlapped repetition
  code parameters $[((k + 1)d - 1)(d - \ell) + \ell, (k + 1)d - 1, d]_2$ and CSS code
  parameters $[[((k + 1)d - 1)(d - \ell) + \ell, k, d]]$.
* `Papers.arxiv_2510_21030.innerTotalStabilizerWeight_eq`,
  `Papers.arxiv_2510_21030.innerAvgStabilizerWeight_eq`,
  `Papers.arxiv_2510_21030.innerAvgStabilizerWeight_eq7_printed_counterexample`,
  `Papers.arxiv_2510_21030.tendsto_innerAvgStabilizerWeight_atTop`,
  `Papers.arxiv_2510_21030.tendsto_innerAvgStabilizerWeight_limit_atTop`,
  `Papers.arxiv_2510_21030.tendsto_innerAvgStabilizerWeight_limit_half_atTop`,
  `Papers.arxiv_2510_21030.tendsto_innerOverlappedShorCSS_codeRate`,
  `Papers.arxiv_2510_21030.tendsto_innerOverlappedShorCSS_codeRate_half`,
  `Papers.arxiv_2510_21030.tendsto_innerOverlappedShorCSS_codeRate_half_of_even`,
  `Papers.arxiv_2510_21030.tendsto_innerOverlappedShorCSS_codeRate_half_of_odd`: repaired Eq. (7)
  total and average stabilizer weight, genuine-carrier counterexample to the printed subleading
  terms of Eq. (7), and asymptotic stabilizer-weight and code-rate limits.

## Formalization notes

* Section III.B, p. 4, Eq. (7) (lines 355–360 of `arXiv:2510.21030v2`): the printed subleading
  ($k$-independent) terms in the numerator and denominator of $W_{\mathrm{inner}}$ are
  $2(d - \ell)(2d - 5) + 2d$ and $(d - 1)(d - \ell)\ell$, whereas summing the exact stabilizer
  weights and counts on line 353 yields $2(d - \ell)(2d - 4) + 2d$ in the numerator and
  $(d - 1)(d - \ell) + \ell$ in the denominator
  (`innerAvgStabilizerWeight_eq7_printed_counterexample` on `innerOverlappedShorCSS 1 3 1`,
  repaired in `innerTotalStabilizerWeight_eq` and `innerAvgStabilizerWeight_eq`).
-/

public section

namespace Papers.arxiv_2510_21030

open Finset Matrix QuantumCoding TauCeti

/-! ### Private Arithmetic and $\mathbb{F}_2$ Helper Lemmas -/

/-- Block index bound $g \cdot d + t < (k + 1) \cdot d$ for $g < k + 1$ and $t < d$. -/
theorem innerBlock_lt {k d g t : ℕ} (hg : g < k + 1) (ht : t < d) :
    g * d + t < (k + 1) * d := by
  have hmul : g * d ≤ k * d := Nat.mul_le_mul_right d (by omega)
  rw [Nat.add_one_mul]
  omega

private theorem mul_add_inj_of_lt {d g₁ g₂ r₁ r₂ : ℕ} (hr₁ : r₁ < d) (hr₂ : r₂ < d)
    (h : g₁ * d + r₁ = g₂ * d + r₂) : g₁ = g₂ ∧ r₁ = r₂ := by
  have h1 : ¬ g₁ < g₂ := fun hlt ↦ by
    have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hlt)
    rw [Nat.add_one_mul] at this
    omega
  have h2 : ¬ g₂ < g₁ := fun hlt ↦ by
    have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hlt)
    rw [Nat.add_one_mul] at this
    omega
  have hg : g₁ = g₂ := by omega
  subst hg
  exact ⟨rfl, by omega⟩

private theorem one_le_sum_ite_ne_zero_of_sum_ne_zero {α : Type*} [Fintype α]
    {y : α → ZMod 2} (hy : (∑ a : α, y a) ≠ 0) :
    1 ≤ ∑ a : α, if y a ≠ 0 then (1 : ℕ) else 0 := by
  obtain ⟨a, _, ha⟩ : ∃ a ∈ (Finset.univ : Finset α), y a ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hy (Finset.sum_eq_zero h0)
  rw [← Finset.card_filter]
  exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩

private theorem ite_sum_ne_zero_le_sum_ite {α : Type*} [Fintype α] (y : α → ZMod 2) :
    (if (∑ a : α, y a) ≠ 0 then (1 : ℕ) else 0) ≤
      ∑ a : α, if y a ≠ 0 then (1 : ℕ) else 0 := by
  split_ifs with h
  · exact one_le_sum_ite_ne_zero_of_sum_ne_zero h
  · exact Nat.zero_le _

private theorem zmod2_add_eq_zero_iff' {a b : ZMod 2} : a + b = 0 ↔ a = b :=
  (by decide : ∀ x y : ZMod 2, x + y = 0 ↔ x = y) a b

private theorem fin_const_iff_adjacent_add_eq_zero' {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ZMod 2) :
    (∀ j : Fin (n - 1), y ⟨j.val, by omega⟩ + y ⟨j.val + 1, by omega⟩ = 0) ↔
      ∀ j : Fin n, y j = y ⟨0, hn⟩ := by
  refine ⟨fun hadj ⟨m, hm⟩ ↦ ?_, fun hconst j ↦ ?_⟩
  · induction m with
    | zero => rfl
    | succ m ih =>
      exact (zmod2_add_eq_zero_iff'.mp (hadj ⟨m, by omega⟩)).symm.trans (ih (by omega))
  · rw [hconst ⟨j.val, by omega⟩, hconst ⟨j.val + 1, by omega⟩]
    exact CharTwo.add_self_eq_zero _

private theorem tendsto_linear_div_linear_atTop (A B C D : ℝ) (hC : C ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ (A * (k : ℝ) + B) / (C * (k : ℝ) + D))
      Filter.atTop (nhds (A / C)) := by
  have hnat : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun k : ℕ ↦ A + B / (k : ℝ)) Filter.atTop (nhds A) := by
    simpa using (tendsto_const_nhds (x := A)).add ((tendsto_const_nhds (x := B)).div_atTop hnat)
  have h2 : Filter.Tendsto (fun k : ℕ ↦ C + D / (k : ℝ)) Filter.atTop (nhds C) := by
    simpa using (tendsto_const_nhds (x := C)).add ((tendsto_const_nhds (x := D)).div_atTop hnat)
  refine (h1.div h2 hC).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with k hk
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  dsimp only [Pi.div_apply]
  field_simp

/-! ### 1. Coordinate Carrier and Qubit Count Comparison -/

/-- Number of unshared inner blocks $k_i = (k + 1)d - 1$ of the inner overlapped repetition
code. -/
def innerKi (k d : ℕ) : ℕ :=
  (k + 1) * d - 1

/-- Definitional expansion of `innerKi`. -/
theorem innerKi_def (k d : ℕ) : innerKi k d = (k + 1) * d - 1 := by
  rfl

private theorem innerBlock_lt_innerKi {k d g t : ℕ} (hg : g < k + 1) (ht : t + 1 < d) :
    g * d + t < innerKi k d := by
  have h := innerBlock_lt hg ht
  rw [innerKi_def]
  omega

/-- Physical qubit coordinate carrier for the inner-overlapped Shor code, using an inner
overlapped repetition code with $k_i = (k + 1)d - 1$ unshared blocks. -/
abbrev InnerShorCoord (k d ℓ : ℕ) : Type :=
  OverlapCoord (innerKi k d) d ℓ

/-- The inner-overlapped Shor coordinate carrier has $((k + 1)d - 1)(d - \ell) + \ell$ physical
qubits. -/
theorem card_innerShorCoord (k d ℓ : ℕ) :
    Fintype.card (InnerShorCoord k d ℓ) = ((k + 1) * d - 1) * (d - ℓ) + ℓ := by
  rw [card_overlapCoord, innerKi_def]

/-- When $1 \le d$ and $\ell \le \lfloor d / 2 \rfloor$, the inner-overlapped Shor construction
uses $(d - 1)(d - 2\ell)$ more physical qubits than the outer-overlapped Shor qubit count
$d(k(d - \ell) + \ell)$. -/
theorem inner_sub_outer_qubits {k d ℓ : ℕ} (hd : 1 ≤ d) (hℓ : ℓ ≤ d / 2) :
    Fintype.card (InnerShorCoord k d ℓ) =
      d * (k * (d - ℓ) + ℓ) + (d - 1) * (d - 2 * ℓ) := by
  rw [card_innerShorCoord]
  have h1 : 1 ≤ (k + 1) * d := Nat.mul_pos (Nat.succ_pos k) hd
  have h2 : ℓ ≤ d := by omega
  have h2ℓ : 2 * ℓ ≤ d := by omega
  zify [hd, h1, h2, h2ℓ]
  ring

/-- When $1 \le d$ and $\ell \le \lfloor d / 2 \rfloor$, the outer-overlapped Shor qubit count
never exceeds the inner-overlapped Shor qubit count. -/
theorem outer_le_inner_qubits {k d ℓ : ℕ} (hd : 1 ≤ d) (hℓ : ℓ ≤ d / 2) :
    d * (k * (d - ℓ) + ℓ) ≤ Fintype.card (InnerShorCoord k d ℓ) := by
  rw [inner_sub_outer_qubits hd hℓ]
  exact Nat.le_add_right _ _

/-- When $1 \le d$ and $2\ell = d$, the inner-overlapped and outer-overlapped Shor constructions
use the exact same number of physical qubits. -/
theorem inner_eq_outer_qubits_of_two_mul_eq {k d ℓ : ℕ} (hd : 1 ≤ d) (hℓ : 2 * ℓ = d) :
    Fintype.card (InnerShorCoord k d ℓ) = d * (k * (d - ℓ) + ℓ) := by
  rw [inner_sub_outer_qubits hd (by omega), hℓ, Nat.sub_self, mul_zero, add_zero]

/-- For even $d \ge 1$ at maximal overlap $\ell = d / 2$, the inner-overlapped and
outer-overlapped Shor constructions have equal physical qubit count. -/
theorem inner_eq_outer_qubits_half_of_even {k d : ℕ} (hd : 1 ≤ d) (heven : Even d) :
    Fintype.card (InnerShorCoord k d (d / 2)) = d * (k * (d - d / 2) + d / 2) := by
  obtain ⟨m, rfl⟩ := heven
  exact inner_eq_outer_qubits_of_two_mul_eq hd (by omega)

/-! ### 2. Stabilizer Matrices and Canonical `QuantumCoding.CSSCode` -/

/-- Indicator vector of the $B$-th inner block ($B \in \mathrm{Fin}((k + 1)d)$) inside
`InnerShorCoord k d ℓ`: $1$ on unshared block $B$ if $B < (k + 1)d - 1$, and $1$ on the shared
block if $B = (k + 1)d - 1$. -/
def innerBlockIndicator (k d ℓ : ℕ) (B : Fin ((k + 1) * d)) (c : InnerShorCoord k d ℓ) : ZMod 2 :=
  match c with
  | .inl (i, _) => if i.val = B.val then 1 else 0
  | .inr _ => if B.val = (k + 1) * d - 1 then 1 else 0

/-- Definitional expansion of `innerBlockIndicator`. -/
theorem innerBlockIndicator_def (k d ℓ : ℕ) (B : Fin ((k + 1) * d)) :
    innerBlockIndicator k d ℓ B = fun c ↦
      match c with
      | .inl (i, _) => if i.val = B.val then 1 else 0
      | .inr _ => if B.val = (k + 1) * d - 1 then 1 else 0 := by
  rfl

/-- Evaluation of `innerBlockIndicator` on an unshared coordinate `Sum.inl (i, j)`. -/
@[simp]
theorem innerBlockIndicator_apply_inl (k d ℓ : ℕ) (B : Fin ((k + 1) * d))
    (i : Fin (innerKi k d)) (j : Fin (d - ℓ)) :
    innerBlockIndicator k d ℓ B (.inl (i, j)) = if i.val = B.val then 1 else 0 := by
  rfl

/-- Evaluation of `innerBlockIndicator` on a shared coordinate `Sum.inr s`. -/
@[simp]
theorem innerBlockIndicator_apply_inr (k d ℓ : ℕ) (B : Fin ((k + 1) * d)) (s : Fin ℓ) :
    innerBlockIndicator k d ℓ B (.inr s) = if B.val = (k + 1) * d - 1 then 1 else 0 := by
  rfl

/-- Outer $X$-stabilizer parity-check matrix of the inner-overlapped Shor code: row `(g, t)`
activates the adjacent pair of inner blocks $g d + t$ and $g d + t + 1$. -/
def innerShorXMatrix (k d ℓ : ℕ) :
    Matrix (Fin (k + 1) × Fin (d - 1)) (InnerShorCoord k d ℓ) (ZMod 2) :=
  Matrix.of fun r c ↦
    innerBlockIndicator k d ℓ ⟨r.1.val * d + r.2.val, innerBlock_lt r.1.isLt (by omega)⟩ c +
      innerBlockIndicator k d ℓ
        ⟨r.1.val * d + r.2.val + 1, by
          rw [Nat.add_assoc]
          exact innerBlock_lt r.1.isLt (by omega)⟩ c

/-- Definitional expansion of `innerShorXMatrix`. -/
theorem innerShorXMatrix_def (k d ℓ : ℕ) :
    innerShorXMatrix k d ℓ =
      Matrix.of fun (r : Fin (k + 1) × Fin (d - 1)) (c : InnerShorCoord k d ℓ) ↦
        innerBlockIndicator k d ℓ ⟨r.1.val * d + r.2.val, innerBlock_lt r.1.isLt (by omega)⟩ c +
          innerBlockIndicator k d ℓ
            ⟨r.1.val * d + r.2.val + 1, by
              rw [Nat.add_assoc]
              exact innerBlock_lt r.1.isLt (by omega)⟩ c := by
  rfl

/-- Entrywise evaluation of `innerShorXMatrix`. -/
@[simp]
theorem innerShorXMatrix_apply (k d ℓ : ℕ) (r : Fin (k + 1) × Fin (d - 1))
    (c : InnerShorCoord k d ℓ) :
    innerShorXMatrix k d ℓ r c =
      innerBlockIndicator k d ℓ ⟨r.1.val * d + r.2.val, innerBlock_lt r.1.isLt (by omega)⟩ c +
        innerBlockIndicator k d ℓ
          ⟨r.1.val * d + r.2.val + 1, by
            rw [Nat.add_assoc]
            exact innerBlock_lt r.1.isLt (by omega)⟩ c := by
  rfl

/-- Inner $Z$-stabilizer parity-check matrix of the inner-overlapped Shor code, given directly by
the parity-check matrix of the $[((k + 1)d - 1)(d - \ell) + \ell, (k + 1)d - 1, d]_2$ overlapped
repetition code. -/
def innerShorZMatrix (k d ℓ : ℕ) :
    Matrix (OverlapCheckIdx (innerKi k d) d ℓ) (InnerShorCoord k d ℓ) (ZMod 2) :=
  overlapParityCheckMatrix (innerKi k d) d ℓ

/-- Definitional expansion of `innerShorZMatrix`. -/
theorem innerShorZMatrix_def (k d ℓ : ℕ) :
    innerShorZMatrix k d ℓ = overlapParityCheckMatrix (innerKi k d) d ℓ := by
  rfl

/-- Entrywise evaluation of `innerShorZMatrix`. -/
@[simp]
theorem innerShorZMatrix_apply (k d ℓ : ℕ) (r : OverlapCheckIdx (innerKi k d) d ℓ)
    (c : InnerShorCoord k d ℓ) :
    innerShorZMatrix k d ℓ r c = overlapParityCheckMatrix (innerKi k d) d ℓ r c := by
  rfl

/-- The $[[((k + 1)d - 1)(d - \ell) + \ell, k, d]]$ inner-overlapped Shor CSS code, constructed
directly as a canonical `QuantumCoding.CSSCode` from `innerShorXMatrix` and `innerShorZMatrix`. -/
def innerOverlappedShorCSS (k d ℓ : ℕ) :
    QuantumCoding.CSSCode (InnerShorCoord k d ℓ) (Fin (k + 1) × Fin (d - 1))
      (OverlapCheckIdx (innerKi k d) d ℓ) :=
  ⟨innerShorXMatrix k d ℓ, innerShorZMatrix k d ℓ⟩

/-- Definitional expansion of `innerOverlappedShorCSS`. -/
theorem innerOverlappedShorCSS_def (k d ℓ : ℕ) :
    innerOverlappedShorCSS k d ℓ = ⟨innerShorXMatrix k d ℓ, innerShorZMatrix k d ℓ⟩ := by
  rfl

/-- The $X$-check matrix of `innerOverlappedShorCSS k d ℓ` is `innerShorXMatrix k d ℓ`. -/
@[simp]
theorem innerOverlappedShorCSS_hX (k d ℓ : ℕ) :
    (innerOverlappedShorCSS k d ℓ).hX = innerShorXMatrix k d ℓ := by
  rfl

/-- The $Z$-check matrix of `innerOverlappedShorCSS k d ℓ` is `innerShorZMatrix k d ℓ`. -/
@[simp]
theorem innerOverlappedShorCSS_hZ (k d ℓ : ℕ) :
    (innerOverlappedShorCSS k d ℓ).hZ = innerShorZMatrix k d ℓ := by
  rfl

/-- Logical message in `Fin (innerKi k d) → ZMod 2` whose encoding under
`overlapEncodeLinearMap (innerKi k d) d ℓ` is row `r = (g, t)` of `innerShorXMatrix k d ℓ`. -/
private def innerShorXMessage (k d : ℕ) (r : Fin (k + 1) × Fin (d - 1)) :
    Fin (innerKi k d) → ZMod 2 :=
  if h : r.1.val = k ∧ r.2.val = d - 2 then
    Pi.single ⟨r.1.val * d + r.2.val, innerBlock_lt_innerKi r.1.isLt (by omega)⟩ 1
  else
    have hlt : r.1.val * d + r.2.val + 1 < innerKi k d := by
      rcases r with ⟨⟨g, hg⟩, ⟨t, ht⟩⟩
      dsimp only
      rw [innerKi_def]
      by_cases hgk : g = k
      · have htd : t ≠ d - 2 := fun h' ↦ h ⟨hgk, h'⟩
        subst hgk
        rw [Nat.add_one_mul]
        omega
      · have hmul : (g + 1) * d ≤ k * d := Nat.mul_le_mul_right d (by omega)
        rw [Nat.add_one_mul] at hmul ⊢
        omega
    Pi.single ⟨r.1.val * d + r.2.val, innerBlock_lt_innerKi r.1.isLt (by omega)⟩ 1 +
      Pi.single ⟨r.1.val * d + r.2.val + 1, hlt⟩ 1

private theorem row_innerShorXMatrix_eq_overlapEncodeLinearMap (k d ℓ : ℕ)
    (r : Fin (k + 1) × Fin (d - 1)) :
    (innerShorXMatrix k d ℓ).row r =
      overlapEncodeLinearMap (innerKi k d) d ℓ (innerShorXMessage k d r) := by
  rcases r with ⟨⟨g, hg⟩, ⟨t, ht⟩⟩
  by_cases hlast : g = k ∧ t = d - 2
  · rcases hlast with ⟨rfl, rfl⟩
    have h2 : g * d + (d - 2) + 1 = (g + 1) * d - 1 := by
      rw [Nat.add_one_mul]
      omega
    ext (⟨i, j⟩ | s)
    · simp only [Matrix.row_apply, innerShorXMatrix_apply, innerBlockIndicator_apply_inl,
        innerShorXMessage, and_self, ↓reduceDIte, overlapEncodeLinearMap_apply_inl,
        Pi.single_apply, Fin.ext_iff]
      have hne : i.val ≠ g * d + (d - 2) + 1 := by
        have := lt_of_lt_of_eq i.isLt (innerKi_def g d)
        omega
      simp [hne]
    · simp only [Matrix.row_apply, innerShorXMatrix_apply, innerBlockIndicator_apply_inr,
        innerShorXMessage, and_self, ↓reduceDIte, overlapEncodeLinearMap_apply_inr]
      have hne : g * d + (d - 2) ≠ (g + 1) * d - 1 := by omega
      simp [hne, h2]
  · ext (⟨i, j⟩ | s)
    · simp only [Matrix.row_apply, innerShorXMatrix_apply, innerBlockIndicator_apply_inl,
        innerShorXMessage, hlast, ↓reduceDIte, overlapEncodeLinearMap_apply_inl,
        Pi.add_apply, Pi.single_apply, Fin.ext_iff]
    · simp only [Matrix.row_apply, innerShorXMatrix_apply, innerBlockIndicator_apply_inr,
        innerShorXMessage, hlast, ↓reduceDIte, overlapEncodeLinearMap_apply_inr,
        Pi.add_apply, Finset.sum_add_distrib]
      have hlt : g * d + t + 1 < (k + 1) * d - 1 := by
        by_cases hgk : g = k
        · have htd : t ≠ d - 2 := fun h' ↦ hlast ⟨hgk, h'⟩
          subst hgk
          rw [Nat.add_one_mul]
          omega
        · have hmul : (g + 1) * d ≤ k * d := Nat.mul_le_mul_right d (by omega)
          rw [Nat.add_one_mul] at hmul ⊢
          omega
      have ⟨hne1, hne2⟩ : g * d + t ≠ (k + 1) * d - 1 ∧ g * d + t + 1 ≠ (k + 1) * d - 1 := by
        omega
      simp [hne1, hne2, CharTwo.add_self_eq_zero]

/-- Every row of `innerShorXMatrix k d ℓ` is a codeword of
`overlappedRepetitionCode (innerKi k d) d ℓ`. -/
theorem row_innerShorXMatrix_mem_overlappedRepetitionCode (k d ℓ : ℕ)
    (r : Fin (k + 1) × Fin (d - 1)) :
    (innerShorXMatrix k d ℓ).row r ∈ overlappedRepetitionCode (innerKi k d) d ℓ :=
  mem_overlappedRepetitionCode_iff.mpr
    ⟨innerShorXMessage k d r, (row_innerShorXMatrix_eq_overlapEncodeLinearMap k d ℓ r).symm⟩

/-- When $1 \le d - \ell$ and $1 \le \ell$, every inner $Z$-check row is orthogonal to every
outer $X$-check row. -/
theorem innerShorZMatrix_mul_transpose_innerShorXMatrix {k d ℓ : ℕ}
    (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    innerShorZMatrix k d ℓ * (innerShorXMatrix k d ℓ).transpose = 0 := by
  ext rz rx
  change (overlapParityCheckMatrix (innerKi k d) d ℓ *ᵥ (innerShorXMatrix k d ℓ).row rx) rz = 0
  have hmem : (innerShorXMatrix k d ℓ).row rx ∈
      (overlapParityCheckMatrix (innerKi k d) d ℓ).checkedBy := by
    rw [checkedBy_overlapParityCheckMatrix hdℓ hℓ]
    exact row_innerShorXMatrix_mem_overlappedRepetitionCode k d ℓ rx
  exact congrFun (Matrix.mem_checkedBy_iff.mp hmem) rz

/-- When $1 \le d - \ell$ and $1 \le \ell$, the inner-overlapped Shor code satisfies the CSS
commutativity condition $H_X H_Z^{\mathsf{T}} = 0$. -/
theorem innerOverlappedShorCSS_commutes {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (innerOverlappedShorCSS k d ℓ).Commutes := by
  rw [CSSCode.commutes_iff_hZ_mul_hX_transpose, innerOverlappedShorCSS_hZ,
    innerOverlappedShorCSS_hX]
  exact innerShorZMatrix_mul_transpose_innerShorXMatrix hdℓ hℓ

/-! ### 3. Exact Stabilizer Check Weights and Check Counts -/

/-- Every unshared-block $Z$-stabilizer check of `innerOverlappedShorCSS k d ℓ` has weight $2$. -/
theorem innerOverlappedShorCSS_zCheckWeight_inl (k d ℓ : ℕ)
    (p : Fin (innerKi k d) × Fin (d - ℓ - 1)) :
    (innerOverlappedShorCSS k d ℓ).zCheckWeight (.inl p) = 2 := by
  rw [CSSCode.zCheckWeight_eq_hammingNorm, innerOverlappedShorCSS_hZ, innerShorZMatrix_def]
  exact hammingNorm_row_overlapParityCheckMatrix_inl (innerKi k d) d ℓ p

/-- Every shared-block $Z$-stabilizer check of `innerOverlappedShorCSS k d ℓ` has weight $2$. -/
theorem innerOverlappedShorCSS_zCheckWeight_inr_inl (k d ℓ : ℕ) (s : Fin (ℓ - 1)) :
    (innerOverlappedShorCSS k d ℓ).zCheckWeight (.inr (.inl s)) = 2 := by
  rw [CSSCode.zCheckWeight_eq_hammingNorm, innerOverlappedShorCSS_hZ, innerShorZMatrix_def]
  exact hammingNorm_row_overlapParityCheckMatrix_inr_inl (innerKi k d) d ℓ s

/-- When $1 \le d - \ell$ and $1 \le \ell$, the single crossing $Z$-stabilizer check of
`innerOverlappedShorCSS k d ℓ` has weight $(k + 1)d$. -/
theorem innerOverlappedShorCSS_zCheckWeight_inr_inr {k d ℓ : ℕ}
    (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (innerOverlappedShorCSS k d ℓ).zCheckWeight (.inr (.inr ())) = (k + 1) * d := by
  have hd : 1 ≤ d := by omega
  have h1 : 1 ≤ (k + 1) * d := Nat.mul_pos (Nat.succ_pos k) hd
  rw [CSSCode.zCheckWeight_eq_hammingNorm, innerOverlappedShorCSS_hZ, innerShorZMatrix_def,
    hammingNorm_row_overlapParityCheckMatrix_inr_inr hdℓ hℓ, innerKi_def, Nat.sub_add_cancel h1]

/-- Number of $Z$-stabilizer checks of `innerOverlappedShorCSS k d ℓ` when $1 \le \ell$. -/
theorem card_innerShorZChecks {k d ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Fintype.card (OverlapCheckIdx (innerKi k d) d ℓ) =
      ((k + 1) * d - 1) * (d - ℓ - 1) + ℓ := by
  rw [card_overlapCheckIdx hℓ, innerKi_def]

/-- Number of $Z$-stabilizer checks written in the form $(k d + (d - 1))(d - \ell - 1) + \ell$
when $1 \le d$ and $1 \le \ell$. -/
theorem card_innerShorZChecks_eq_add {k d ℓ : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) :
    Fintype.card (OverlapCheckIdx (innerKi k d) d ℓ) =
      (k * d + (d - 1)) * (d - ℓ - 1) + ℓ := by
  rw [card_innerShorZChecks hℓ]
  have hki : (k + 1) * d - 1 = k * d + (d - 1) := by
    rw [Nat.add_one_mul]
    omega
  rw [hki]

/-- Count of weight-$2$ $Z$-stabilizer checks of `innerOverlappedShorCSS k d ℓ` when $1 \le k$,
$2 \le d$, $1 \le d - \ell$, and $1 \le \ell$: all $((k + 1)d - 1)(d - \ell - 1) + (\ell - 1)$
non-crossing checks have weight $2$, while the unique crossing check has weight
$(k + 1)d \ge 4 > 2$. -/
theorem card_innerShorZChecks_weight_two {k d ℓ : ℕ}
    (hk : 1 ≤ k) (hd : 2 ≤ d) (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (Finset.univ.filter fun r : OverlapCheckIdx (innerKi k d) d ℓ ↦
        (innerOverlappedShorCSS k d ℓ).zCheckWeight r = 2).card =
      ((k + 1) * d - 1) * (d - ℓ - 1) + (ℓ - 1) := by
  have hcross_ne : (k + 1) * d ≠ 2 := by nlinarith
  have hfilt : (Finset.univ.filter fun r : OverlapCheckIdx (innerKi k d) d ℓ ↦
      (innerOverlappedShorCSS k d ℓ).zCheckWeight r = 2) =
      Finset.univ.erase (.inr (.inr ())) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    rcases r with p | (s | ⟨⟩)
    · simp [innerOverlappedShorCSS_zCheckWeight_inl]
    · simp [innerOverlappedShorCSS_zCheckWeight_inr_inl]
    · simp [innerOverlappedShorCSS_zCheckWeight_inr_inr hdℓ hℓ, hcross_ne]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    card_innerShorZChecks hℓ]
  omega

/-- Sum of all $Z$-stabilizer check weights of `innerOverlappedShorCSS k d ℓ` when $1 \le d - \ell$
and $1 \le \ell$. -/
theorem sum_innerOverlappedShorCSS_zCheckWeight {k d ℓ : ℕ}
    (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (∑ r : OverlapCheckIdx (innerKi k d) d ℓ, (innerOverlappedShorCSS k d ℓ).zCheckWeight r) =
      2 * (((k + 1) * d - 1) * (d - ℓ - 1) + (ℓ - 1)) + (k + 1) * d := by
  have hhd : 1 ≤ d := by omega
  have h1 : 1 ≤ (k + 1) * d := Nat.mul_pos (Nat.succ_pos k) hhd
  have hrew : (∑ r : OverlapCheckIdx (innerKi k d) d ℓ,
      (innerOverlappedShorCSS k d ℓ).zCheckWeight r) =
      ∑ r : OverlapCheckIdx (innerKi k d) d ℓ,
        hammingNorm ((overlapParityCheckMatrix (innerKi k d) d ℓ).row r) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [CSSCode.zCheckWeight_eq_hammingNorm, innerOverlappedShorCSS_hZ, innerShorZMatrix_def]
  rw [hrew, sum_hammingNorm_row_overlapParityCheckMatrix hdℓ hℓ, innerKi_def,
    Nat.sub_add_cancel h1]

private theorem card_innerShorXChecks (k d : ℕ) :
    Fintype.card (Fin (k + 1) × Fin (d - 1)) = (k + 1) * (d - 1) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- For $2 \le d$ and $\ell \le d$, the single last $X$-stabilizer check
`(Fin.last k, ⟨d - 2, _⟩)` of `innerOverlappedShorCSS k d ℓ` has weight $d$. -/
theorem innerOverlappedShorCSS_xCheckWeight_last {k d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : ℓ ≤ d) :
    (innerOverlappedShorCSS k d ℓ).xCheckWeight (Fin.last k, ⟨d - 2, by omega⟩) = d := by
  rw [CSSCode.xCheckWeight_eq_hammingNorm, innerOverlappedShorCSS_hX,
    row_innerShorXMatrix_eq_overlapEncodeLinearMap]
  simp only [innerShorXMessage, Fin.val_last, and_self, ↓reduceDIte]
  exact hammingNorm_overlapEncodeLinearMap_single (innerKi k d) hℓ _

/-- For $2 \le d$, every $X$-stabilizer check of `innerOverlappedShorCSS k d ℓ` other than the
last check `(Fin.last k, ⟨d - 2, _⟩)` has weight $2(d - \ell)$. -/
theorem innerOverlappedShorCSS_xCheckWeight_of_ne_last {k d ℓ : ℕ} (hd : 2 ≤ d)
    {r : Fin (k + 1) × Fin (d - 1)} (hr : r ≠ (Fin.last k, ⟨d - 2, by omega⟩)) :
    (innerOverlappedShorCSS k d ℓ).xCheckWeight r = 2 * (d - ℓ) := by
  have hnot : ¬ (r.1.val = k ∧ r.2.val = d - 2) := fun h ↦ hr <| by
    ext
    · simpa [Fin.val_last] using h.1
    · exact h.2
  rw [CSSCode.xCheckWeight_eq_hammingNorm, innerOverlappedShorCSS_hX,
    row_innerShorXMatrix_eq_overlapEncodeLinearMap]
  simp only [innerShorXMessage, hnot, ↓reduceDIte]
  refine hammingNorm_overlapEncodeLinearMap_pair_add fun hEq ↦ ?_
  have hval := congrArg Fin.val hEq
  dsimp at hval
  omega

/-- Number of non-last $X$-stabilizer checks of `innerOverlappedShorCSS k d ℓ` (each having weight
$2(d - \ell)$) when $2 \le d$: $k(d - 1) + (d - 2)$. -/
theorem card_innerShorXChecks_ne_last {k d : ℕ} (hd : 2 ≤ d) :
    (Finset.univ.erase (Fin.last k, (⟨d - 2, by omega⟩ : Fin (d - 1)))).card =
      k * (d - 1) + (d - 2) := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_innerShorXChecks,
    Nat.add_one_mul]
  omega

/-- Sum of all $X$-stabilizer check weights of `innerOverlappedShorCSS k d ℓ` when $2 \le d$ and
$\ell \le d$. -/
theorem sum_innerOverlappedShorCSS_xCheckWeight {k d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : ℓ ≤ d) :
    (∑ r : Fin (k + 1) × Fin (d - 1), (innerOverlappedShorCSS k d ℓ).xCheckWeight r) =
      (k * (d - 1) + (d - 2)) * (2 * (d - ℓ)) + d := by
  let rLast : Fin (k + 1) × Fin (d - 1) := (Fin.last k, ⟨d - 2, by omega⟩)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rLast)]
  rw [innerOverlappedShorCSS_xCheckWeight_last hd hℓ]
  have herase : (∑ r ∈ Finset.univ.erase rLast, (innerOverlappedShorCSS k d ℓ).xCheckWeight r) =
      (Finset.univ.erase rLast).card * (2 * (d - ℓ)) := by
    rw [Finset.sum_congr rfl fun r hr ↦
      innerOverlappedShorCSS_xCheckWeight_of_ne_last hd (Finset.ne_of_mem_erase hr),
      Finset.sum_const, smul_eq_mul]
  rw [herase, card_innerShorXChecks_ne_last hd, add_comm]

/-! ### 4. Row Linear Independence, Logical Dimension, and Exact Distances -/

/-- Dual prefix-sum functional on `Fin (innerKi k d) → ZMod 2` indexed by `r = (g, t)`, summing
coordinates $g d + s$ for $0 \le s \le t$. -/
private def innerShorXDualFunctional (k d : ℕ) (r : Fin (k + 1) × Fin (d - 1))
    (u : Fin (innerKi k d) → ZMod 2) : ZMod 2 :=
  ∑ s : Fin (r.2.val + 1), u ⟨r.1.val * d + s.val, innerBlock_lt_innerKi r.1.isLt (by omega)⟩

private theorem innerShorXDualFunctional_innerShorXMessage (k d : ℕ)
    (r r' : Fin (k + 1) × Fin (d - 1)) :
    innerShorXDualFunctional k d r (innerShorXMessage k d r') = if r' = r then 1 else 0 := by
  rcases r with ⟨⟨g, hg⟩, ⟨t, ht⟩⟩
  rcases r' with ⟨⟨g', hg'⟩, ⟨t', ht'⟩⟩
  have hsum1 :
      (∑ s : Fin (t + 1), if g * d + s.val = g' * d + t' then (1 : ZMod 2) else 0) =
      if g' = g ∧ t' ≤ t then 1 else 0 := by
    split_ifs with h
    · rcases h with ⟨rfl, hle⟩
      let s₀ : Fin (t + 1) := ⟨t', by omega⟩
      have hrew : (fun s : Fin (t + 1) ↦
          if g' * d + s.val = g' * d + t' then (1 : ZMod 2) else 0) =
          fun s : Fin (t + 1) ↦ if s = s₀ then 1 else 0 := by
        ext s
        simp [s₀, Fin.ext_iff]
      rw [hrew]
      simp
    · refine Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun hEq ↦ (h ?_).elim
      have hinj := mul_add_inj_of_lt (by omega : s.val < d) (by omega : t' < d) hEq
      exact ⟨hinj.1.symm, by omega⟩
  have hsum2 :
      (∑ s : Fin (t + 1), if g * d + s.val = g' * d + t' + 1 then (1 : ZMod 2) else 0) =
      if g' = g ∧ t' + 1 ≤ t then 1 else 0 := by
    split_ifs with h
    · rcases h with ⟨rfl, hle⟩
      let s₁ : Fin (t + 1) := ⟨t' + 1, by omega⟩
      have hrew : (fun s : Fin (t + 1) ↦
          if g' * d + s.val = g' * d + t' + 1 then (1 : ZMod 2) else 0) =
          fun s : Fin (t + 1) ↦ if s = s₁ then 1 else 0 := by
        ext s
        have hEq : g' * d + s.val = g' * d + t' + 1 ↔ s = s₁ := by
          simp only [s₁, Fin.ext_iff]
          omega
        simp [hEq]
      rw [hrew]
      simp
    · refine Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun hEq ↦ (h ?_).elim
      rw [Nat.add_assoc] at hEq
      have hinj := mul_add_inj_of_lt (by omega : s.val < d) (by omega : t' + 1 < d) hEq
      exact ⟨hinj.1.symm, by omega⟩
  by_cases hlast : g' = k ∧ t' = d - 2
  · rcases hlast with ⟨rfl, rfl⟩
    simp only [innerShorXDualFunctional, innerShorXMessage, and_self, ↓reduceDIte,
      Pi.single_apply, Fin.ext_iff]
    rw [hsum1]
    congr 1
    simp [Prod.ext_iff, Fin.ext_iff]
    omega
  · simp only [innerShorXDualFunctional, innerShorXMessage, hlast, ↓reduceDIte,
      Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply, Fin.ext_iff]
    rw [hsum1, hsum2]
    by_cases hgEq : g' = g
    · subst hgEq
      by_cases htEq : t' = t
      · subst htEq
        simp
      · by_cases hlt : t' < t
        · have h1 : t' ≤ t := hlt.le
          have h2 : t' + 1 ≤ t := hlt
          simp [h1, h2, htEq, Prod.ext_iff, Fin.ext_iff, CharTwo.add_self_eq_zero]
        · have h1 : ¬ t' ≤ t := by omega
          have h2 : ¬ t' + 1 ≤ t := by omega
          simp [h1, h2, htEq, Prod.ext_iff, Fin.ext_iff]
    · simp [hgEq, Prod.ext_iff, Fin.ext_iff]

private theorem linearIndependent_innerShorXMessage (k d : ℕ) :
    LinearIndependent (ZMod 2) (innerShorXMessage k d) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc r
  have hval := congrArg (innerShorXDualFunctional k d r) hc
  simp only [innerShorXDualFunctional, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, Finset.sum_const_zero] at hval
  rw [Finset.sum_comm] at hval
  have hval' : (∑ r' : Fin (k + 1) × Fin (d - 1),
      c r' * innerShorXDualFunctional k d r (innerShorXMessage k d r')) = 0 := by
    simpa [innerShorXDualFunctional, Finset.mul_sum] using hval
  simp only [innerShorXDualFunctional_innerShorXMessage, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval'
  exact hval'

/-- When $1 \le d - \ell$, the $(k + 1)(d - 1)$ rows of `innerShorXMatrix k d ℓ` are linearly
independent over $\mathbb{F}_2$. -/
theorem linearIndependent_row_innerShorXMatrix {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) :
    LinearIndependent (ZMod 2) (innerShorXMatrix k d ℓ).row := by
  have hlt : ℓ < d := by omega
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmap : overlapEncodeLinearMap (innerKi k d) d ℓ
      (∑ r : Fin (k + 1) × Fin (d - 1), c r • innerShorXMessage k d r) = 0 := by
    rw [map_sum]
    simp_rw [map_smul, ← row_innerShorXMatrix_eq_overlapEncodeLinearMap]
    exact hc
  have hsum : (∑ r : Fin (k + 1) × Fin (d - 1), c r • innerShorXMessage k d r) = 0 :=
    overlapEncodeLinearMap_injective hlt
      (hmap.trans (overlapEncodeLinearMap (innerKi k d) d ℓ).map_zero.symm)
  exact Fintype.linearIndependent_iff.mp (linearIndependent_innerShorXMessage k d) c hsum

/-- When $1 \le d - \ell$ and $1 \le \ell$, the rows of `innerShorZMatrix k d ℓ` are linearly
independent over $\mathbb{F}_2$. -/
theorem linearIndependent_row_innerShorZMatrix {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    LinearIndependent (ZMod 2) (innerShorZMatrix k d ℓ).row := by
  rw [innerShorZMatrix_def]
  exact linearIndependent_row_overlapParityCheckMatrix hdℓ hℓ

/-- Total number of stabilizer generators of `innerOverlappedShorCSS k d ℓ` when $1 \le d - \ell$
and $1 \le \ell$: $(d^2 - 1 - d\ell)k + (d - 1)(d - \ell) + \ell$. -/
theorem innerOverlappedShorCSS_numStabilizers {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    Fintype.card (Fin (k + 1) × Fin (d - 1)) +
        Fintype.card (OverlapCheckIdx (innerKi k d) d ℓ) =
      (d ^ 2 - 1 - d * ℓ) * k + (d - 1) * (d - ℓ) + ℓ := by
  rw [card_innerShorXChecks, card_innerShorZChecks hℓ]
  have ⟨hd1, hℓd⟩ : 1 ≤ d ∧ ℓ ≤ d := by omega
  have hki : 1 ≤ (k + 1) * d := Nat.mul_pos (Nat.succ_pos k) hd1
  have h1 : 1 ≤ d ^ 2 := by
    rw [sq]
    exact Nat.mul_pos hd1 hd1
  have h2 : d * ℓ ≤ d ^ 2 - 1 := by
    have := Nat.mul_le_mul_left d (show ℓ + 1 ≤ d by omega)
    rw [Nat.mul_add, mul_one, ← sq] at this
    omega
  zify [hdℓ, hd1, hℓd, hki, h1, h2]
  ring

/-- When $1 \le d - \ell$ and $1 \le \ell$, `innerOverlappedShorCSS k d ℓ` encodes exactly $k$
logical qubits. -/
theorem innerOverlappedShorCSS_logicalDim {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (innerOverlappedShorCSS k d ℓ).logicalDim = k := by
  have hX : LinearIndependent (ZMod 2) (innerOverlappedShorCSS k d ℓ).hX.row := by
    rw [innerOverlappedShorCSS_hX]
    exact linearIndependent_row_innerShorXMatrix hdℓ
  have hZ : LinearIndependent (ZMod 2) (innerOverlappedShorCSS k d ℓ).hZ.row := by
    rw [innerOverlappedShorCSS_hZ]
    exact linearIndependent_row_innerShorZMatrix hdℓ hℓ
  rw [logicalDim_eq_of_linearIndependent hX hZ, Nat.sub_sub, card_innerShorCoord,
    innerOverlappedShorCSS_numStabilizers hdℓ hℓ]
  have ⟨hd1, hℓd⟩ : 1 ≤ d ∧ ℓ ≤ d := by omega
  have h1 : 1 ≤ (k + 1) * d := Nat.mul_pos (Nat.succ_pos k) hd1
  have h2 : 1 ≤ d ^ 2 := by
    rw [sq]
    exact Nat.mul_pos hd1 hd1
  have h3 : d * ℓ ≤ d ^ 2 - 1 := by
    have := Nat.mul_le_mul_left d (show ℓ + 1 ≤ d by omega)
    rw [Nat.mul_add, mul_one, ← sq] at this
    omega
  have hEq : ((k + 1) * d - 1) * (d - ℓ) + ℓ =
      ((d ^ 2 - 1 - d * ℓ) * k + (d - 1) * (d - ℓ) + ℓ) + k := by
    zify [hdℓ, hd1, hℓd, h1, h2, h3]
    ring
  omega

/-- Sum of the first $d$ unshared block values of `u : InnerShorCoord k d ℓ → ZMod 2`, which
vanishes on every row of `innerShorXMatrix k d ℓ`. -/
private def innerFirstGroupXParity {k d ℓ : ℕ} (hk : 1 ≤ k) (hdℓ : 1 ≤ d - ℓ)
    (u : InnerShorCoord k d ℓ → ZMod 2) : ZMod 2 :=
  ∑ s : Fin d, u (.inl (⟨s.val, by
    have := Nat.mul_le_mul_right d hk
    rw [innerKi_def, Nat.add_one_mul]
    omega⟩, ⟨0, hdℓ⟩))

private theorem innerFirstGroupXParity_row_innerShorXMatrix {k d ℓ : ℕ}
    (hk : 1 ≤ k) (hdℓ : 1 ≤ d - ℓ) (r : Fin (k + 1) × Fin (d - 1)) :
    innerFirstGroupXParity hk hdℓ ((innerShorXMatrix k d ℓ).row r) = 0 := by
  rcases r with ⟨⟨g, hg⟩, ⟨t, ht⟩⟩
  simp only [innerFirstGroupXParity, Matrix.row_apply, innerShorXMatrix_apply,
    innerBlockIndicator_apply_inl, Finset.sum_add_distrib]
  by_cases hg0 : g = 0
  · subst hg0
    simp only [zero_mul, zero_add]
    let s₀ : Fin d := ⟨t, by omega⟩
    let s₁ : Fin d := ⟨t + 1, by omega⟩
    have h1 : (∑ s : Fin d, if s.val = t then (1 : ZMod 2) else 0) = 1 := by
      have hrew : (fun s : Fin d ↦ if s.val = t then (1 : ZMod 2) else 0) =
          fun s : Fin d ↦ if s = s₀ then 1 else 0 := by
        ext s
        simp [s₀, Fin.ext_iff]
      rw [hrew]
      simp
    have h2 : (∑ s : Fin d, if s.val = t + 1 then (1 : ZMod 2) else 0) = 1 := by
      have hrew : (fun s : Fin d ↦ if s.val = t + 1 then (1 : ZMod 2) else 0) =
          fun s : Fin d ↦ if s = s₁ then 1 else 0 := by
        ext s
        simp [s₁, Fin.ext_iff]
      rw [hrew]
      simp
    rw [h1, h2]
    exact CharTwo.add_self_eq_zero 1
  · have hgd : d ≤ g * d := Nat.le_mul_of_pos_left d (by omega)
    have h1 : (∑ s : Fin d, if s.val = g * d + t then (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun _ ↦ by omega
    have h2 : (∑ s : Fin d, if s.val = g * d + t + 1 then (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun _ ↦ by omega
    rw [h1, h2, add_zero]

private theorem innerFirstGroupXParity_eq_zero_of_mem_xStabilizerCode {k d ℓ : ℕ}
    (hk : 1 ≤ k) (hdℓ : 1 ≤ d - ℓ) {u : InnerShorCoord k d ℓ → ZMod 2}
    (hu : u ∈ (innerOverlappedShorCSS k d ℓ).xStabilizerCode) :
    innerFirstGroupXParity hk hdℓ u = 0 := by
  rw [CSSCode.xStabilizerCode_def, innerOverlappedShorCSS_hX, Matrix.generatedBy_eq_span_rows] at hu
  refine Submodule.span_induction ?_ ?_ (fun x y _ _ hx hy ↦ ?_) (fun a x _ hx ↦ ?_) hu
  · rintro _ ⟨r, rfl⟩
    exact innerFirstGroupXParity_row_innerShorXMatrix hk hdℓ r
  · simp [innerFirstGroupXParity]
  · have hadd : innerFirstGroupXParity hk hdℓ (x + y) =
        innerFirstGroupXParity hk hdℓ x + innerFirstGroupXParity hk hdℓ y := by
      simp [innerFirstGroupXParity, Pi.add_apply, Finset.sum_add_distrib]
    rw [hadd, hx, hy, add_zero]
  · have hsmul : innerFirstGroupXParity hk hdℓ (a • x) = a * innerFirstGroupXParity hk hdℓ x := by
      simp [innerFirstGroupXParity, Finset.mul_sum]
    rw [hsmul, hx, mul_zero]

/-- For $1 \le k$, $2 \le d$, $1 \le \ell$, and $\ell \le \lfloor d / 2 \rfloor$,
`innerOverlappedShorCSS k d ℓ` has exact $X$-distance $d$. -/
theorem innerOverlappedShorCSS_xDist {k d ℓ : ℕ}
    (hk : 1 ≤ k) (hd : 2 ≤ d) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ d / 2) :
    (innerOverlappedShorCSS k d ℓ).xDist = d := by
  have hdℓ : 1 ≤ d - ℓ := by omega
  have hki : 0 < innerKi k d := by
    have : d ≤ (k + 1) * d := Nat.le_mul_of_pos_left d (by omega)
    rw [innerKi_def]
    omega
  refine xDist_eq_of_bounds ?_ ?_
  · intro u hu_norm hu_not_stab
    rw [CSSCode.xNormalizerCode_def, innerOverlappedShorCSS_hZ, innerShorZMatrix_def,
      checkedBy_overlapParityCheckMatrix hdℓ hℓ1] at hu_norm
    rcases mem_overlappedRepetitionCode_iff.mp hu_norm with ⟨msg, rfl⟩
    have hmsg_ne : msg ≠ 0 := by
      rintro rfl
      rw [map_zero] at hu_not_stab
      exact hu_not_stab (innerOverlappedShorCSS k d ℓ).xStabilizerCode.zero_mem
    exact le_hammingNorm_overlapEncodeLinearMap hmsg_ne hℓ2
  · let i₀ : Fin (innerKi k d) := ⟨0, hki⟩
    let u₀ : InnerShorCoord k d ℓ → ZMod 2 :=
      overlapEncodeLinearMap (innerKi k d) d ℓ (Pi.single i₀ 1)
    refine ⟨u₀, ?_, ?_, hammingNorm_overlapEncodeLinearMap_single (innerKi k d) (by omega) i₀⟩
    · rw [CSSCode.xNormalizerCode_def, innerOverlappedShorCSS_hZ, innerShorZMatrix_def,
        checkedBy_overlapParityCheckMatrix hdℓ hℓ1]
      exact mem_overlappedRepetitionCode_iff.mpr ⟨Pi.single i₀ 1, rfl⟩
    · intro hstab
      have hpar : innerFirstGroupXParity hk hdℓ u₀ = 1 := by
        simp only [innerFirstGroupXParity, u₀, overlapEncodeLinearMap_apply_inl,
          Pi.single_apply, Fin.ext_iff, i₀]
        let s₀ : Fin d := ⟨0, by omega⟩
        have hrew : (fun s : Fin d ↦ if s.val = 0 then (1 : ZMod 2) else 0) =
            fun s : Fin d ↦ if s = s₀ then 1 else 0 := by
          ext s
          simp [s₀, Fin.ext_iff]
        rw [hrew]
        simp
      exact one_ne_zero (hpar.symm.trans (innerFirstGroupXParity_eq_zero_of_mem_xStabilizerCode
        hk hdℓ hstab))

/-- Block-parity vector of an inner-Shor word `v : InnerShorCoord k d ℓ → ZMod 2` across the
$(k + 1)d$ inner blocks `B : Fin ((k + 1) * d)`. -/
private def innerBlockParity (k d ℓ : ℕ) (v : InnerShorCoord k d ℓ → ZMod 2)
    (B : Fin ((k + 1) * d)) : ZMod 2 :=
  innerBlockIndicator k d ℓ B ⬝ᵥ v

private theorem innerBlockParity_of_lt (k d ℓ : ℕ) (v : InnerShorCoord k d ℓ → ZMod 2)
    {B : Fin ((k + 1) * d)} (hB : B.val < (k + 1) * d - 1) :
    innerBlockParity k d ℓ v B =
      ∑ j : Fin (d - ℓ), v (.inl (⟨B.val, by rw [innerKi_def]; exact hB⟩, j)) := by
  simp only [innerBlockParity, dotProduct]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hinr : (∑ s : Fin ℓ, innerBlockIndicator k d ℓ B (.inr s) * v (.inr s)) = 0 := by
    have hne : B.val ≠ (k + 1) * d - 1 := by omega
    simp [innerBlockIndicator_apply_inr, hne]
  rw [hinr, add_zero]
  let i₀ : Fin (innerKi k d) := ⟨B.val, by rw [innerKi_def]; exact hB⟩
  have hinl : (∑ i : Fin (innerKi k d), ∑ j : Fin (d - ℓ),
      innerBlockIndicator k d ℓ B (.inl (i, j)) * v (.inl (i, j))) =
      ∑ i : Fin (innerKi k d), if i = i₀ then (∑ j : Fin (d - ℓ), v (.inl (i₀, j))) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = i₀
    · subst hi
      simp [innerBlockIndicator_apply_inl, i₀]
    · have hne : i.val ≠ B.val := fun h ↦ hi (Fin.ext h)
      simp [innerBlockIndicator_apply_inl, hne, hi]
  rw [hinl, Finset.sum_ite_eq' Finset.univ i₀]
  simp [i₀]

private theorem innerBlockParity_of_eq (k d ℓ : ℕ) (v : InnerShorCoord k d ℓ → ZMod 2)
    {B : Fin ((k + 1) * d)} (hB : B.val = (k + 1) * d - 1) :
    innerBlockParity k d ℓ v B = ∑ s : Fin ℓ, v (.inr s) := by
  simp only [innerBlockParity, dotProduct]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hinl : (∑ i : Fin (innerKi k d), ∑ j : Fin (d - ℓ),
      innerBlockIndicator k d ℓ B (.inl (i, j)) * v (.inl (i, j))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      have hne : i.val ≠ B.val := by
        have := lt_of_lt_of_eq i.isLt (innerKi_def k d)
        omega
      simp [innerBlockIndicator_apply_inl, hne]
  rw [hinl, zero_add]
  simp [innerBlockIndicator_apply_inr, hB]

private theorem hammingNorm_innerBlockParity_le (k d ℓ : ℕ) (v : InnerShorCoord k d ℓ → ZMod 2) :
    hammingNorm (innerBlockParity k d ℓ v) ≤ hammingNorm v := by
  by_cases hd : 1 ≤ d
  · have hpos : 1 ≤ (k + 1) * d := Nat.mul_pos (Nat.succ_pos k) hd
    have hm : innerKi k d + 1 = (k + 1) * d := by
      rw [innerKi_def]
      exact Nat.sub_add_cancel hpos
    simp only [hammingNorm, Finset.card_filter]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hsplit : (∑ B : Fin ((k + 1) * d), if innerBlockParity k d ℓ v B ≠ 0 then (1 : ℕ) else 0) =
        (∑ i : Fin (innerKi k d),
          if innerBlockParity k d ℓ v ⟨i.val, by omega⟩ ≠ 0 then (1 : ℕ) else 0) +
          (if innerBlockParity k d ℓ v ⟨innerKi k d, by omega⟩ ≠ 0 then (1 : ℕ) else 0) := by
      let e : Fin (innerKi k d + 1) ≃ Fin ((k + 1) * d) := finCongr hm
      rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
      rfl
    rw [hsplit]
    refine Nat.add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) ?_
    · have hi : i.val < (k + 1) * d - 1 := lt_of_lt_of_eq i.isLt (innerKi_def k d)
      rw [innerBlockParity_of_lt k d ℓ v hi]
      exact ite_sum_ne_zero_le_sum_ite (fun j : Fin (d - ℓ) ↦ v (.inl (i, j)))
    · rw [innerBlockParity_of_eq k d ℓ v (innerKi_def k d)]
      exact ite_sum_ne_zero_le_sum_ite (fun s : Fin ℓ ↦ v (.inr s))
  · have : IsEmpty (Fin ((k + 1) * d)) := ⟨fun ⟨_, h⟩ ↦ by
      have hd0 : d = 0 := by omega
      subst hd0
      omega⟩
    simp [hammingNorm]

private theorem mulVec_innerShorXMatrix (k d ℓ : ℕ) (v : InnerShorCoord k d ℓ → ZMod 2)
    (r : Fin (k + 1) × Fin (d - 1)) :
    (innerShorXMatrix k d ℓ *ᵥ v) r =
      innerBlockParity k d ℓ v ⟨r.1.val * d + r.2.val, innerBlock_lt r.1.isLt (by omega)⟩ +
        innerBlockParity k d ℓ v
          ⟨r.1.val * d + r.2.val + 1, by
            rw [Nat.add_assoc]
            exact innerBlock_lt r.1.isLt (by omega)⟩ := by
  simp [mulVec, innerBlockParity, dotProduct, add_mul, Finset.sum_add_distrib]

private theorem mem_innerOverlappedShorCSS_zNormalizerCode_iff {k d ℓ : ℕ}
    (hd : 1 ≤ d) (v : InnerShorCoord k d ℓ → ZMod 2) :
    v ∈ (innerOverlappedShorCSS k d ℓ).zNormalizerCode ↔
      ∀ (g : Fin (k + 1)) (s : Fin d),
        innerBlockParity k d ℓ v ⟨g.val * d + s.val, innerBlock_lt g.isLt s.isLt⟩ =
          innerBlockParity k d ℓ v ⟨g.val * d, by
            simpa using innerBlock_lt g.isLt (by omega : 0 < d)⟩ := by
  rw [CSSCode.mem_zNormalizerCode_iff, innerOverlappedShorCSS_hX]
  constructor
  · intro hv g
    have hconst := (fin_const_iff_adjacent_add_eq_zero' hd
      (fun s : Fin d ↦ innerBlockParity k d ℓ v
        ⟨g.val * d + s.val, innerBlock_lt g.isLt s.isLt⟩)).mp fun t ↦ by
      have hrow := congrFun hv (g, t)
      rwa [mulVec_innerShorXMatrix] at hrow
    intro s
    simpa using hconst s
  · intro hconst
    ext ⟨g, t⟩
    rw [mulVec_innerShorXMatrix, Pi.zero_apply]
    have h := (fin_const_iff_adjacent_add_eq_zero' hd
      (fun s : Fin d ↦ innerBlockParity k d ℓ v
        ⟨g.val * d + s.val, innerBlock_lt g.isLt s.isLt⟩)).mpr fun s ↦ by
      simpa using hconst g s
    exact h t

private theorem overlapEncodeLinearMap_single_eq_add_innerBlockIndicator {k d ℓ : ℕ} (hd : 1 ≤ d)
    (i : Fin (innerKi k d)) :
    overlapEncodeLinearMap (innerKi k d) d ℓ (Pi.single i 1) =
      innerBlockIndicator k d ℓ
          ⟨i.val, by have := lt_of_lt_of_eq i.isLt (innerKi_def k d); omega⟩ +
        innerBlockIndicator k d ℓ ⟨(k + 1) * d - 1,
          Nat.sub_lt (Nat.mul_pos (Nat.succ_pos k) hd) Nat.one_pos⟩ := by
  ext (⟨i', j'⟩ | s)
  · simp only [overlapEncodeLinearMap_apply_inl, Pi.single_apply, Fin.ext_iff,
      Pi.add_apply, innerBlockIndicator_apply_inl]
    have hne : i'.val ≠ (k + 1) * d - 1 := by
      have := lt_of_lt_of_eq i'.isLt (innerKi_def k d)
      omega
    simp [hne]
  · simp only [overlapEncodeLinearMap_apply_inr, Pi.add_apply, innerBlockIndicator_apply_inr]
    have hne : i.val ≠ (k + 1) * d - 1 := by
      have := lt_of_lt_of_eq i.isLt (innerKi_def k d)
      omega
    simp [hne]

private theorem mem_innerOverlappedShorCSS_zStabilizerCode_iff {k d ℓ : ℕ}
    (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) (v : InnerShorCoord k d ℓ → ZMod 2) :
    v ∈ (innerOverlappedShorCSS k d ℓ).zStabilizerCode ↔
      ∀ B : Fin ((k + 1) * d),
        innerBlockParity k d ℓ v B = innerBlockParity k d ℓ v ⟨(k + 1) * d - 1,
          Nat.sub_lt (Nat.mul_pos (Nat.succ_pos k) (by omega)) Nat.one_pos⟩ := by
  have hd : 1 ≤ d := by omega
  rw [CSSCode.zStabilizerCode_def, innerOverlappedShorCSS_hZ, innerShorZMatrix_def,
    generatedBy_overlapParityCheckMatrix hdℓ hℓ, ← generatedBy_overlapGeneratorMatrix,
    ← Matrix.checkedBy_eq_euclideanDual_generatedBy, Matrix.mem_checkedBy_iff]
  constructor
  · intro hv ⟨b, hb⟩
    by_cases hlt : b < (k + 1) * d - 1
    · let i : Fin (innerKi k d) := ⟨b, by rw [innerKi_def]; exact hlt⟩
      have hrow := congrFun hv i
      change (overlapGeneratorMatrix (innerKi k d) d ℓ).row i ⬝ᵥ v = 0 at hrow
      rw [row_overlapGeneratorMatrix,
        overlapEncodeLinearMap_single_eq_add_innerBlockIndicator hd i, add_dotProduct] at hrow
      exact zmod2_add_eq_zero_iff'.mp hrow
    · have hEq : b = (k + 1) * d - 1 := by omega
      subst hEq
      rfl
  · intro hconst
    ext i
    change (overlapGeneratorMatrix (innerKi k d) d ℓ).row i ⬝ᵥ v = 0
    rw [row_overlapGeneratorMatrix,
      overlapEncodeLinearMap_single_eq_add_innerBlockIndicator hd i, add_dotProduct]
    exact zmod2_add_eq_zero_iff'.mpr
      (hconst ⟨i.val, by have := lt_of_lt_of_eq i.isLt (innerKi_def k d); omega⟩)

/-- For $1 \le k$, $2 \le d$, $1 \le \ell$, and $\ell \le \lfloor d / 2 \rfloor$,
`innerOverlappedShorCSS k d ℓ` has exact $Z$-distance $d$. -/
theorem innerOverlappedShorCSS_zDist {k d ℓ : ℕ}
    (hk : 1 ≤ k) (hd : 2 ≤ d) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ d / 2) :
    (innerOverlappedShorCSS k d ℓ).zDist = d := by
  have ⟨hdℓ, hd1, hd_ne⟩ : 1 ≤ d - ℓ ∧ 1 ≤ d ∧ d ≠ 0 := by omega
  have hkd : 2 * d ≤ (k + 1) * d := Nat.mul_le_mul_right d (by omega)
  refine zDist_eq_of_bounds ?_ ?_
  · intro v hv_norm hv_not_stab
    rw [mem_innerOverlappedShorCSS_zNormalizerCode_iff hd1] at hv_norm
    rw [mem_innerOverlappedShorCSS_zStabilizerCode_iff hdℓ hℓ1] at hv_not_stab
    push Not at hv_not_stab
    rcases hv_not_stab with ⟨B₀, hB₀⟩
    have hex_nonzero : ∃ g : Fin (k + 1), innerBlockParity k d ℓ v ⟨g.val * d, by
          simpa using innerBlock_lt g.isLt (by omega : 0 < d)⟩ ≠ 0 := by
      by_cases h1 : innerBlockParity k d ℓ v ⟨(k + 1) * d - 1, by omega⟩ ≠ 0
      · refine ⟨⟨k, Nat.lt_succ_self k⟩, ?_⟩
        have hlast := hv_norm ⟨k, Nat.lt_succ_self k⟩ ⟨d - 1, by omega⟩
        have hidx : k * d + (d - 1) = (k + 1) * d - 1 := by
          rw [Nat.add_one_mul]
          omega
        rwa [← hlast, show (⟨k * d + (d - 1), _⟩ : Fin ((k + 1) * d)) =
          ⟨(k + 1) * d - 1, by omega⟩ from Fin.ext hidx]
      · push Not at h1
        rw [h1] at hB₀
        let g₀ : Fin (k + 1) := ⟨B₀.val / d, Nat.div_lt_of_lt_mul (by linarith [B₀.isLt])⟩
        let s₀ : Fin d := ⟨B₀.val % d, Nat.mod_lt _ (by omega)⟩
        have hEq : g₀.val * d + s₀.val = B₀.val := by
          dsimp [g₀, s₀]
          rw [mul_comm]
          exact Nat.div_add_mod B₀.val d
        refine ⟨g₀, ?_⟩
        have hgs := hv_norm g₀ s₀
        rwa [← hgs, show (⟨g₀.val * d + s₀.val, _⟩ : Fin ((k + 1) * d)) = B₀ from Fin.ext hEq]
    rcases hex_nonzero with ⟨g, hg_ne⟩
    have hlow : d ≤ hammingNorm (innerBlockParity k d ℓ v) := by
      let emb : Fin d → Fin ((k + 1) * d) := fun s ↦
        ⟨g.val * d + s.val, innerBlock_lt g.isLt s.isLt⟩
      have hemb_inj : Function.Injective emb := fun a b h ↦ by
        have := congrArg Fin.val h
        dsimp [emb] at this
        exact Fin.ext (by omega)
      have hsub : Finset.univ.image emb ⊆
          Finset.univ.filter (fun B : Fin ((k + 1) * d) ↦ innerBlockParity k d ℓ v B ≠ 0) := by
        intro B hB
        rcases Finset.mem_image.mp hB with ⟨s, _, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, emb]
        rw [hv_norm g s]
        exact hg_ne
      calc d = (Finset.univ.image emb).card := by
            rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
        _ ≤ (Finset.univ.filter fun B ↦ innerBlockParity k d ℓ v B ≠ 0).card :=
          Finset.card_le_card hsub
        _ = hammingNorm (innerBlockParity k d ℓ v) := rfl
    exact hlow.trans (hammingNorm_innerBlockParity_le k d ℓ v)
  · let j₀ : Fin (d - ℓ) := ⟨0, hdℓ⟩
    let v₀ : InnerShorCoord k d ℓ → ZMod 2 := fun c ↦
      match c with
      | .inl (i, j) => if i.val < d ∧ j = j₀ then 1 else 0
      | .inr _ => 0
    have hparity_v₀ : ∀ B : Fin ((k + 1) * d),
        innerBlockParity k d ℓ v₀ B = if B.val < d then 1 else 0 := fun B ↦ by
      by_cases hlt : B.val < (k + 1) * d - 1
      · rw [innerBlockParity_of_lt k d ℓ v₀ hlt]
        have hrew : (fun j : Fin (d - ℓ) ↦ v₀ (.inl (⟨B.val, by rw [innerKi_def]; exact hlt⟩, j))) =
            fun j : Fin (d - ℓ) ↦
              if j = j₀ then (if B.val < d then (1 : ZMod 2) else 0) else 0 := by
          ext j
          simp only [v₀]
          split_ifs <;> tauto
        rw [hrew, Finset.sum_ite_eq' Finset.univ j₀]
        simp
      · have hEq : B.val = (k + 1) * d - 1 := by omega
        rw [innerBlockParity_of_eq k d ℓ v₀ hEq]
        have hnot : ¬ B.val < d := by omega
        simp [v₀, hnot]
    refine ⟨v₀, ?_, ?_, ?_⟩
    · rw [mem_innerOverlappedShorCSS_zNormalizerCode_iff hd1]
      intro g s
      rw [hparity_v₀, hparity_v₀]
      by_cases hg0 : g.val = 0
      · simp [hg0, s.isLt, hd_ne]
      · have hgd : d ≤ g.val * d := Nat.le_mul_of_pos_left d (by omega)
        have ⟨h1, h2⟩ : ¬ g.val * d + s.val < d ∧ ¬ g.val * d < d := by omega
        simp [h1, h2]
    · rw [mem_innerOverlappedShorCSS_zStabilizerCode_iff hdℓ hℓ1]
      intro hconst
      have h0 := hconst ⟨0, by omega⟩
      rw [hparity_v₀, hparity_v₀] at h0
      have hnot : ¬ (k + 1) * d - 1 < d := by omega
      simp [hd_ne, hnot] at h0
    · simp only [hammingNorm, Finset.card_filter]
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      have hinr : (∑ s : Fin ℓ, if v₀ (.inr s) ≠ 0 then (1 : ℕ) else 0) = 0 := by simp [v₀]
      rw [hinr, add_zero]
      have hinl : (∑ i : Fin (innerKi k d), ∑ j : Fin (d - ℓ),
          if v₀ (.inl (i, j)) ≠ 0 then (1 : ℕ) else 0) =
          ∑ i : Fin (innerKi k d), if i.val < d then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hrew : (fun j : Fin (d - ℓ) ↦ if v₀ (.inl (i, j)) ≠ 0 then (1 : ℕ) else 0) =
            fun j : Fin (d - ℓ) ↦ if j = j₀ then (if i.val < d then 1 else 0) else 0 := by
          ext j
          simp only [v₀]
          split_ifs <;> simp_all
        rw [hrew, Finset.sum_ite_eq' Finset.univ j₀]
        simp
      rw [hinl, ← Finset.card_filter]
      let f : Fin d → Fin (innerKi k d) := fun s ↦
        ⟨s.val, by rw [innerKi_def]; have := s.isLt; omega⟩
      have hf_inj : Function.Injective f := fun a b h ↦ by
        have := congrArg Fin.val h
        exact Fin.ext this
      have hmap : Finset.univ.filter (fun i : Fin (innerKi k d) ↦ i.val < d) =
          Finset.univ.image f := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Fin.ext_iff, f]
        exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, by rintro ⟨s, hEq⟩; rw [← hEq]; exact s.isLt⟩
      rw [hmap, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- The inner $[((k + 1)d - 1)(d - \ell) + \ell, (k + 1)d - 1, d]_2$ overlapped repetition code
`overlappedRepetitionCode (innerKi k d) d ℓ` has dimension $(k + 1)d - 1$ whenever $\ell < d$. -/
theorem innerRepetition_dim {k d ℓ : ℕ} (hℓ : ℓ < d) :
    Module.finrank (ZMod 2) (overlappedRepetitionCode (innerKi k d) d ℓ) = (k + 1) * d - 1 := by
  rw [finrank_overlappedRepetitionCode hℓ, innerKi_def]

/-- The inner $[((k + 1)d - 1)(d - \ell) + \ell, (k + 1)d - 1, d]_2$ overlapped repetition code
`overlappedRepetitionCode (innerKi k d) d ℓ` has minimum Hamming distance $d$ whenever $2 \le d$ and
$\ell \le \lfloor d / 2 \rfloor$. -/
theorem innerRepetition_hammingMinDist {k d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : ℓ ≤ d / 2) :
    Set.hammingMinDist
        (overlappedRepetitionCode (innerKi k d) d ℓ : Set (InnerShorCoord k d ℓ → ZMod 2)) =
      d := by
  have hki : 0 < innerKi k d := by
    have : d ≤ (k + 1) * d := Nat.le_mul_of_pos_left d (by omega)
    rw [innerKi_def]
    omega
  exact hammingMinDist_overlappedRepetitionCode hki (by omega) hℓ

/-- For $1 \le k$, $2 \le d$, $1 \le \ell$, and $\ell \le \lfloor d / 2 \rfloor$,
`innerOverlappedShorCSS k d ℓ` has exact CSS distance $d$. -/
theorem innerOverlappedShorCSS_dist {k d ℓ : ℕ}
    (hk : 1 ≤ k) (hd : 2 ≤ d) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ d / 2) :
    (innerOverlappedShorCSS k d ℓ).dist = d :=
  dist_eq_of_xDist_zDist (innerOverlappedShorCSS_xDist hk hd hℓ1 hℓ2)
    (innerOverlappedShorCSS_zDist hk hd hℓ1 hℓ2)

/-- For $1 \le k$, $2 \le d$, $1 \le \ell$, and $\ell \le \lfloor d / 2 \rfloor$, the operational
Pauli distance of `innerOverlappedShorCSS k d ℓ` is $d$. -/
theorem innerOverlappedShorCSS_pauliDistance {k d ℓ : ℕ}
    (hk : 1 ≤ k) (hd : 2 ≤ d) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ d / 2) :
    cssPauliDistance (innerOverlappedShorCSS k d ℓ) = d := by
  have hdℓ : 1 ≤ d - ℓ := by omega
  have hdim : 0 < (innerOverlappedShorCSS k d ℓ).logicalDim := by
    rw [innerOverlappedShorCSS_logicalDim hdℓ hℓ1]
    omega
  rw [cssPauliDistance_eq_dist hdim, innerOverlappedShorCSS_dist hk hd hℓ1 hℓ2]

/-! ### 5. Total and Average Stabilizer Weight (Eq. (7) Repair), Counterexample, and Limits -/

/-- Exact total stabilizer weight of `innerOverlappedShorCSS k d ℓ` when $1 \le d - \ell$ and
$1 \le \ell$, repairing the subleading $k$-independent numerator term of Eq. (7). -/
theorem innerTotalStabilizerWeight_eq {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    cssTotalStabilizerWeight (innerOverlappedShorCSS k d ℓ) =
      (2 * (d - ℓ) * (2 * d - 1) - d) * k + 2 * (d - ℓ) * (2 * d - 4) + 2 * d := by
  have ⟨hd, hd1, h2d1, hℓd⟩ : 2 ≤ d ∧ 1 ≤ d ∧ 1 ≤ 2 * d ∧ ℓ ≤ d := by omega
  rw [cssTotalStabilizerWeight_def, sum_innerOverlappedShorCSS_xCheckWeight hd hℓd,
    sum_innerOverlappedShorCSS_zCheckWeight hdℓ hℓ]
  have h1 : 1 ≤ (k + 1) * d := Nat.mul_pos (Nat.succ_pos k) hd1
  have h2 : d ≤ 2 * (d - ℓ) * (2 * d - 1) := by
    have := Nat.mul_le_mul_right (2 * d - 1) (show 2 ≤ 2 * (d - ℓ) by omega)
    omega
  have h3 : 4 ≤ 2 * d := by omega
  zify [hdℓ, hℓ, hd, hd1, h2d1, hℓd, h1, h2, h3]
  ring

/-- Repaired exact average stabilizer weight $W_{\mathrm{inner}}$ (Eq. (7)) of
`innerOverlappedShorCSS k d ℓ` when $1 \le d - \ell$ and $1 \le \ell$. -/
theorem innerAvgStabilizerWeight_eq {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    cssAvgStabilizerWeight (innerOverlappedShorCSS k d ℓ) =
      (((2 * (d - ℓ : ℚ) * (2 * d - 1) - d) * k + 2 * (d - ℓ) * (2 * d - 4) + 2 * d) /
        ((d ^ 2 - 1 - d * ℓ) * k + (d - 1) * (d - ℓ) + ℓ)) := by
  rw [cssAvgStabilizerWeight_def, innerTotalStabilizerWeight_eq hdℓ hℓ,
    innerOverlappedShorCSS_numStabilizers hdℓ hℓ]
  have ⟨hd1, h2d1, hℓd⟩ : 1 ≤ d ∧ 1 ≤ 2 * d ∧ ℓ ≤ d := by omega
  have h1 : d ≤ 2 * (d - ℓ) * (2 * d - 1) := by
    have := Nat.mul_le_mul_right (2 * d - 1) (show 2 ≤ 2 * (d - ℓ) by omega)
    omega
  have h2 : 4 ≤ 2 * d := by omega
  have h3 : 1 ≤ d ^ 2 := by
    rw [sq]
    exact Nat.mul_pos hd1 hd1
  have h4 : d * ℓ ≤ d ^ 2 - 1 := by
    have := Nat.mul_le_mul_left d (show ℓ + 1 ≤ d by omega)
    rw [Nat.mul_add, mul_one, ← sq] at this
    omega
  push_cast [hd1, h2d1, hℓd, h1, h2, h3, h4]
  ring

/-- Genuine-carrier counterexample to the printed subleading terms of Eq. (7) at $k = 1$, $d = 3$,
$\ell = 1$ (satisfying all standing assumptions $1 \le k$, $2 \le d$, $1 \le \ell$, and
$\ell \le \lfloor d / 2 \rfloor$): `innerOverlappedShorCSS 1 3 1` is a commuting $[[11, 1, 3]]$ CSS
code with total stabilizer weight $31$ across $10$ independent stabilizer generators (average weight
$31 / 10$), whereas the printed Eq. (7) numerator evaluates to $27 \ne 31$, the printed denominator
evaluates to $9 \ne 10$, and their ratio is $27 / 9 = 3 \ne 31 / 10$. -/
theorem innerAvgStabilizerWeight_eq7_printed_counterexample :
    1 ≤ (1 : ℕ) ∧ 2 ≤ (3 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 3 / 2 ∧
      (innerOverlappedShorCSS 1 3 1).Commutes ∧
      Fintype.card (InnerShorCoord 1 3 1) = 11 ∧
      (innerOverlappedShorCSS 1 3 1).logicalDim = 1 ∧
      (innerOverlappedShorCSS 1 3 1).dist = 3 ∧
      cssTotalStabilizerWeight (innerOverlappedShorCSS 1 3 1) = 31 ∧
      Fintype.card (Fin (1 + 1) × Fin (3 - 1)) +
          Fintype.card (OverlapCheckIdx (innerKi 1 3) 3 1) = 10 ∧
      cssAvgStabilizerWeight (innerOverlappedShorCSS 1 3 1) = (31 : ℚ) / 10 ∧
      cssTotalStabilizerWeight (innerOverlappedShorCSS 1 3 1) ≠
        (2 * (3 - 1) * (2 * 3 - 1) - 3) * 1 + 2 * (3 - 1) * (2 * 3 - 5) + 2 * 3 ∧
      Fintype.card (Fin (1 + 1) × Fin (3 - 1)) +
          Fintype.card (OverlapCheckIdx (innerKi 1 3) 3 1) ≠
        (3 ^ 2 - 1 - 3 * 1) * 1 + (3 - 1) * (3 - 1) * 1 ∧
      cssAvgStabilizerWeight (innerOverlappedShorCSS 1 3 1) ≠
        ((2 * (3 - 1 : ℚ) * (2 * 3 - 1) - 3) * 1 + 2 * (3 - 1) * (2 * 3 - 5) + 2 * 3) /
          ((3 ^ 2 - 1 - 3 * 1) * 1 + (3 - 1) * (3 - 1) * 1) := by
  have hcomm : (innerOverlappedShorCSS 1 3 1).Commutes :=
    innerOverlappedShorCSS_commutes (by decide) (by decide)
  have hcard : Fintype.card (InnerShorCoord 1 3 1) = 11 := by
    rw [card_innerShorCoord]
  have hdim : (innerOverlappedShorCSS 1 3 1).logicalDim = 1 :=
    innerOverlappedShorCSS_logicalDim (by decide) (by decide)
  have hdist : (innerOverlappedShorCSS 1 3 1).dist = 3 :=
    innerOverlappedShorCSS_dist (by decide) (by decide) (by decide) (by decide)
  have htot : cssTotalStabilizerWeight (innerOverlappedShorCSS 1 3 1) = 31 := by
    rw [innerTotalStabilizerWeight_eq (by decide) (by decide)]
  have hnum : Fintype.card (Fin (1 + 1) × Fin (3 - 1)) +
      Fintype.card (OverlapCheckIdx (innerKi 1 3) 3 1) = 10 := by
    rw [innerOverlappedShorCSS_numStabilizers (by decide) (by decide)]
    decide
  have havg : cssAvgStabilizerWeight (innerOverlappedShorCSS 1 3 1) = (31 : ℚ) / 10 := by
    rw [cssAvgStabilizerWeight_def, htot, hnum]
    norm_num
  refine ⟨by decide, by decide, by decide, by decide,
    hcomm, hcard, hdim, hdist, htot, hnum, havg,
    by rw [htot]; decide, by rw [hnum]; decide, ?_⟩
  rw [havg]
  norm_num

/-- As $k \to \infty$ (with $1 \le d - \ell$ and $1 \le \ell$), the average stabilizer weight of
`innerOverlappedShorCSS k d ℓ` converges to
$\frac{2(d - \ell)(2d - 1) - d}{d^2 - 1 - d\ell}$. -/
theorem tendsto_innerAvgStabilizerWeight_atTop {d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    Filter.Tendsto (fun k : ℕ ↦ (cssAvgStabilizerWeight (innerOverlappedShorCSS k d ℓ) : ℝ))
      Filter.atTop
      (nhds ((2 * (d - ℓ : ℝ) * (2 * (d : ℝ) - 1) - (d : ℝ)) /
        ((d : ℝ) ^ 2 - 1 - (d : ℝ) * (ℓ : ℝ)))) := by
  have hd : 2 ≤ d := by omega
  have hC : (d : ℝ) ^ 2 - 1 - (d : ℝ) * (ℓ : ℝ) ≠ 0 := by
    have hEq : (d : ℝ) ^ 2 - 1 - (d : ℝ) * (ℓ : ℝ) = (d - ℓ : ℝ) * (d : ℝ) - 1 := by ring
    rw [hEq]
    have h1 : (1 : ℝ) ≤ (d - ℓ : ℝ) := by
      have : ℓ ≤ d := by omega
      have hcast : (1 : ℝ) ≤ ((d - ℓ : ℕ) : ℝ) := by exact_mod_cast hdℓ
      rwa [Nat.cast_sub this] at hcast
    have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
  have hlim := tendsto_linear_div_linear_atTop
    (2 * (d - ℓ : ℝ) * (2 * (d : ℝ) - 1) - (d : ℝ))
    (2 * (d - ℓ : ℝ) * (2 * (d : ℝ) - 4) + 2 * (d : ℝ))
    ((d : ℝ) ^ 2 - 1 - (d : ℝ) * (ℓ : ℝ))
    (((d : ℝ) - 1) * (d - ℓ : ℝ) + (ℓ : ℝ)) hC
  refine hlim.congr fun k ↦ ?_
  rw [innerAvgStabilizerWeight_eq hdℓ hℓ]
  push_cast
  ring_nf

/-- For any overlap sequence $\ell : \mathbb{N} \to \mathbb{N}$ satisfying
$\ell(d) \le \lfloor d / 2 \rfloor$, as $d \to \infty$, the $k \to \infty$ average stabilizer
weight limit of `innerOverlappedShorCSS` converges to $4$. -/
theorem tendsto_innerAvgStabilizerWeight_limit_atTop (ℓ : ℕ → ℕ) (hℓ : ∀ d, ℓ d ≤ d / 2) :
    Filter.Tendsto
      (fun d : ℕ ↦
        (2 * ((d : ℝ) - (ℓ d : ℝ)) * (2 * (d : ℝ) - 1) - (d : ℝ)) /
          ((d : ℝ) ^ 2 - 1 - (d : ℝ) * (ℓ d : ℝ)))
      Filter.atTop (nhds 4) := by
  have hnat : Filter.Tendsto (fun d : ℕ ↦ (d : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hm_atTop : Filter.Tendsto (fun d : ℕ ↦ (d : ℝ) - (ℓ d : ℝ))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun d : ℕ ↦ ?_)
      (hnat.comp (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0)))
    dsimp only [Function.comp_apply]
    have h1 : ℓ d ≤ d := le_trans (hℓ d) (Nat.div_le_self d 2)
    have h2 : d / 2 ≤ d - ℓ d := by have := hℓ d; omega
    have hcast : ((d / 2 : ℕ) : ℝ) ≤ ((d - ℓ d : ℕ) : ℝ) := Nat.cast_le.mpr h2
    rwa [Nat.cast_sub h1] at hcast
  have h2d : Filter.Tendsto (fun d : ℕ ↦ (2 : ℝ) / (d : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hnat
  have h1m : Filter.Tendsto (fun d : ℕ ↦ (1 : ℝ) / ((d : ℝ) - (ℓ d : ℝ)))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hm_atTop
  have h1md : Filter.Tendsto
      (fun d : ℕ ↦ (1 : ℝ) / (((d : ℝ) - (ℓ d : ℝ)) * (d : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (hm_atTop.atTop_mul_atTop₀ hnat)
  have hnum : Filter.Tendsto
      (fun d : ℕ ↦ (4 : ℝ) - (2 : ℝ) / (d : ℝ) - (1 : ℝ) / ((d : ℝ) - (ℓ d : ℝ)))
      Filter.atTop (nhds 4) := by
    simpa using ((tendsto_const_nhds (x := (4 : ℝ))).sub h2d).sub h1m
  have hden : Filter.Tendsto
      (fun d : ℕ ↦ (1 : ℝ) - (1 : ℝ) / (((d : ℝ) - (ℓ d : ℝ)) * (d : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1md
  have hquot : Filter.Tendsto
      ((fun d : ℕ ↦ (4 : ℝ) - (2 : ℝ) / (d : ℝ) - (1 : ℝ) / ((d : ℝ) - (ℓ d : ℝ))) /
        (fun d : ℕ ↦ (1 : ℝ) - (1 : ℝ) / (((d : ℝ) - (ℓ d : ℝ)) * (d : ℝ))))
      Filter.atTop (nhds 4) := by
    simpa using hnum.div hden one_ne_zero
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with d hd
  dsimp only [Pi.div_apply]
  have h1 : ℓ d ≤ d := le_trans (hℓ d) (Nat.div_le_self d 2)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (d : ℝ) - (ℓ d : ℝ) ≠ 0 := by
    have hpos : 0 < d - ℓ d := by have := hℓ d; omega
    have hcast : ((d - ℓ d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    rwa [Nat.cast_sub h1] at hcast
  have hden_eq : (d : ℝ) ^ 2 - 1 - (d : ℝ) * (ℓ d : ℝ) =
      ((d : ℝ) - (ℓ d : ℝ)) * (d : ℝ) - 1 := by
    ring
  rw [hden_eq]
  field_simp
  ring

/-- At maximal overlap $\ell = \lfloor d / 2 \rfloor$, as $d \to \infty$, the $k \to \infty$
average stabilizer weight limit of `innerOverlappedShorCSS` converges to $4$. -/
theorem tendsto_innerAvgStabilizerWeight_limit_half_atTop :
    Filter.Tendsto
      (fun d : ℕ ↦
        (2 * ((d - d / 2 : ℕ) : ℝ) * (2 * (d : ℝ) - 1) - (d : ℝ)) /
          ((d : ℝ) ^ 2 - 1 - (d : ℝ) * ((d / 2 : ℕ) : ℝ)))
      Filter.atTop (nhds 4) := by
  refine (tendsto_innerAvgStabilizerWeight_limit_atTop (fun d ↦ d / 2)
    (fun _ ↦ le_rfl)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with d _
  have hle : d / 2 ≤ d := Nat.div_le_self d 2
  rw [Nat.cast_sub hle]

/-- When $1 \le d - \ell$ and $1 \le \ell$, as $k \to \infty$, the quantum code rate of
`innerOverlappedShorCSS k d ℓ` converges to $\frac{1}{d(d - \ell)}$. -/
theorem tendsto_innerOverlappedShorCSS_codeRate {d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    Filter.Tendsto (fun k : ℕ ↦ (cssCodeRate (innerOverlappedShorCSS k d ℓ) : ℝ))
      Filter.atTop (nhds (1 / ((d * (d - ℓ) : ℕ) : ℝ))) := by
  have ⟨hd1, hℓd⟩ : 1 ≤ d ∧ ℓ ≤ d := by omega
  have hC : ((d * (d - ℓ) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hd1 hdℓ).ne'
  have hlim := tendsto_linear_div_linear_atTop (1 : ℝ) (0 : ℝ) ((d * (d - ℓ) : ℕ) : ℝ)
    (((d - 1 : ℕ) : ℝ) * ((d - ℓ : ℕ) : ℝ) + (ℓ : ℝ)) hC
  refine hlim.congr fun k ↦ ?_
  rw [cssCodeRate_def, innerOverlappedShorCSS_logicalDim hdℓ hℓ, card_innerShorCoord]
  simp only [Rat.cast_div, Rat.cast_natCast]
  have h1 : 1 ≤ (k + 1) * d := Nat.mul_pos (Nat.succ_pos k) hd1
  have hEq : (((((k + 1) * d - 1) * (d - ℓ) + ℓ : ℕ) : ℝ)) =
      ((d * (d - ℓ) : ℕ) : ℝ) * (k : ℝ) +
        (((d - 1 : ℕ) : ℝ) * ((d - ℓ : ℕ) : ℝ) + (ℓ : ℝ)) := by
    push_cast [hd1, hℓd, h1]
    ring
  rw [hEq, one_mul, add_zero]

/-- At maximal overlap $\ell = \lfloor d / 2 \rfloor$ for $d \ge 2$, the asymptotic code rate of
`innerOverlappedShorCSS k d (d / 2)` as $k \to \infty$ is $\frac{1}{d(d - \lfloor d / 2 \rfloor)}$.
-/
theorem tendsto_innerOverlappedShorCSS_codeRate_half {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto (fun k : ℕ ↦ (cssCodeRate (innerOverlappedShorCSS k d (d / 2)) : ℝ))
      Filter.atTop (nhds (1 / ((d * (d - d / 2) : ℕ) : ℝ))) :=
  tendsto_innerOverlappedShorCSS_codeRate (by omega) (by omega)

/-- For even $d \ge 2$ at maximal overlap $\ell = d / 2$, the asymptotic code rate of
`innerOverlappedShorCSS k d (d / 2)` as $k \to \infty$ is $2 / d^2$, twice the $1 / d^2$ code
rate of the standard $[[d^2, 1, d]]$ Shor code. -/
theorem tendsto_innerOverlappedShorCSS_codeRate_half_of_even {d : ℕ} (hd : 2 ≤ d) (heven : Even d) :
    Filter.Tendsto (fun k : ℕ ↦ (cssCodeRate (innerOverlappedShorCSS k d (d / 2)) : ℝ))
      Filter.atTop (nhds (2 / ((d : ℝ) ^ 2))) := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 1 ≤ m := by omega
  have hlim := tendsto_innerOverlappedShorCSS_codeRate_half (d := m + m) hd
  have hsub : m + m - (m + m) / 2 = m := by omega
  have heq : (1 : ℝ) / ((((m + m) * (m + m - (m + m) / 2) : ℕ) : ℝ)) =
      2 / (((m + m : ℕ) : ℝ) ^ 2) := by
    rw [hsub]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
    ring
  rwa [heq] at hlim

/-- For odd $d \ge 3$ at maximal overlap $\ell = \lfloor d / 2 \rfloor$, the asymptotic code rate
of `innerOverlappedShorCSS k d (d / 2)` as $k \to \infty$ is $\frac{2}{d(d + 1)}$. -/
theorem tendsto_innerOverlappedShorCSS_codeRate_half_of_odd {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    Filter.Tendsto (fun k : ℕ ↦ (cssCodeRate (innerOverlappedShorCSS k d (d / 2)) : ℝ))
      Filter.atTop (nhds (2 / ((d : ℝ) * ((d : ℝ) + 1)))) := by
  obtain ⟨m, rfl⟩ := hodd
  have hlim := tendsto_innerOverlappedShorCSS_codeRate_half (d := 2 * m + 1) (by omega)
  have hsub : 2 * m + 1 - (2 * m + 1) / 2 = m + 1 := by omega
  have heq : (1 : ℝ) / ((((2 * m + 1) * (2 * m + 1 - (2 * m + 1) / 2) : ℕ) : ℝ)) =
      2 / (((2 * m + 1 : ℕ) : ℝ) * (((2 * m + 1 : ℕ) : ℝ) + 1)) := by
    rw [hsub]
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hd_ne : (2 : ℝ) * (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rwa [heq] at hlim

end Papers.arxiv_2510_21030
