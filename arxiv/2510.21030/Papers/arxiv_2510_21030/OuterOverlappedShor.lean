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
# Outer-Overlapped Shor Quantum CSS Codes

This module formalizes the outer-code overlapped Shor construction from En-Jui Chang,
*"Overlapped-repetition Shor codes achieving fourfold asymptotic rate"* (`arXiv:2510.21030v2`),
Section III.A (, pp. 3–4, lines 292–322, Eqs. (3)–(4)), under standard Lean
axioms.

Concatenating an outer $[k(d - \ell) + \ell, k, d]_2$ overlapped repetition code with
$k(d - \ell) + \ell$ inner $[d, 1, d]_2$ repetition blocks produces the canonical
`QuantumCoding.CSSCode` `outerOverlappedShorCSS k d ℓ` with parameters
$[[d(k(d - \ell) + \ell), k, d]]$.

## Main declarations

* `Papers.arxiv_2510_21030.OuterShorCoord`, `Papers.arxiv_2510_21030.OuterShorZIdx`,
  `Papers.arxiv_2510_21030.card_outerShorCoord`,
  `Papers.arxiv_2510_21030.card_outerShorCoord_one`,
  `Papers.arxiv_2510_21030.card_outerShorCoord_amplitudeDamping`: physical qubit carrier,
  $k = 1$ Shor-code reduction ($d^2$ qubits), and amplitude-damping $w$-code specialization
  ($d = w + 1, \ell = w$, giving $(w + 1)(w + k)$ qubits).
* `Papers.arxiv_2510_21030.outerBlockRepeatLinearMap`,
  `Papers.arxiv_2510_21030.outerBlockParityLinearMap`,
  `Papers.arxiv_2510_21030.outerShorXMatrix`, `Papers.arxiv_2510_21030.outerShorZMatrix`,
  `Papers.arxiv_2510_21030.outerOverlappedShorCSS`,
  `Papers.arxiv_2510_21030.outerOverlappedShorCSS_commutes`: inner-block repetition/parity maps,
  stabilizer parity-check matrices, canonical `QuantumCoding.CSSCode`, and CSS commutativity.
* `Papers.arxiv_2510_21030.outerOverlappedShorCSS_xCheckWeight_inl`,
  `Papers.arxiv_2510_21030.outerOverlappedShorCSS_xCheckWeight_inr_inl`,
  `Papers.arxiv_2510_21030.outerOverlappedShorCSS_xCheckWeight_inr_inr`,
  `Papers.arxiv_2510_21030.outerOverlappedShorCSS_xCheckWeight_k_one`,
  `Papers.arxiv_2510_21030.card_outerShorXChecks_weight_2d`,
  `Papers.arxiv_2510_21030.outerOverlappedShorCSS_zCheckWeight`: exact $X$-stabilizer weights
  ($2d$ and $(k + 1)d$), check counts, and $Z$-stabilizer weights ($2$).
* `Papers.arxiv_2510_21030.linearIndependent_row_outerShorXMatrix`,
  `Papers.arxiv_2510_21030.linearIndependent_row_outerShorZMatrix`,
  `Papers.arxiv_2510_21030.outerOverlappedShorCSS_numStabilizers`,
  `Papers.arxiv_2510_21030.outerOverlappedShorCSS_logicalDim`,
  `Papers.arxiv_2510_21030.outerOverlappedShorCSS_logicalDim_amplitudeDamping`,
  `Papers.arxiv_2510_21030.outerOverlappedShorCSS_xDist`,
  `Papers.arxiv_2510_21030.outerOverlappedShorCSS_zDist`,
  `Papers.arxiv_2510_21030.outerOverlappedShorCSS_dist`,
  `Papers.arxiv_2510_21030.outerOverlappedShorCSS_pauliDistance`,
  `Papers.arxiv_2510_21030.outerOverlappedShorCSSFin`,
  `Papers.arxiv_2510_21030.outerOverlappedShorCSS_codespace_ne_bot`,
  `Papers.arxiv_2510_21030.outerOverlappedShorCSS_k_one`,
  `Papers.arxiv_2510_21030.outerOverlappedShorCSS_xDist_amplitudeDamping`,
  `Papers.arxiv_2510_21030.outerOverlappedShorCSS_zDist_amplitudeDamping`,
  `Papers.arxiv_2510_21030.outerOverlappedShorCSS_zDist_lt_xDist_amplitudeDamping`: exact CSS
  parameters $[[d(k(d - \ell) + \ell), k, d]]$, codespace nontriviality, $k = 1$ reduction, and
  asymmetric biased-noise distances for the amplitude-damping $w$-code.
* `Papers.arxiv_2510_21030.tendsto_outerOverlappedShorCSS_codeRate`,
  `Papers.arxiv_2510_21030.outerAsymptoticRate_half_of_even`,
  `Papers.arxiv_2510_21030.outerAsymptoticRate_half_of_odd`,
  `Papers.arxiv_2510_21030.outerTotalStabilizerWeight_eq`,
  `Papers.arxiv_2510_21030.outerAvgStabilizerWeight_eq`,
  `Papers.arxiv_2510_21030.tendsto_outerAvgStabilizerWeight_atTop`,
  `Papers.arxiv_2510_21030.tendsto_outerAvgStabilizerWeight_limit_atTop`,
  `Papers.arxiv_2510_21030.tendsto_outerAvgStabilizerWeight_limit_half_atTop`: asymptotic code
  rate $\to 1 / (d(d - \ell))$ ($2 / d^2$ for even $d$, $2 / (d(d + 1))$ for odd $d$ at
  $\ell = \lfloor d / 2 \rfloor$) and exact Eq. (4) average stabilizer weight converging to $4$
  for any overlap sequence $\ell(d) \le \lfloor d / 2 \rfloor$.
-/

public section

namespace Papers.arxiv_2510_21030

open Finset Matrix QuantumCoding TauCeti

/-! ### Private Arithmetic and $\mathbb{F}_2$ Helper Lemmas -/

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

/-! ### 1. Coordinate Carrier and Specializations -/

/-- Physical qubit coordinate carrier for the outer-overlapped Shor code: each outer coordinate in
`OverlapCoord k d ℓ` is encoded into an inner repetition block `Fin d` of length $d$. -/
abbrev OuterShorCoord (k d ℓ : ℕ) : Type :=
  OverlapCoord k d ℓ × Fin d

/-- The outer-overlapped Shor coordinate carrier has $d(k(d - \ell) + \ell)$ physical qubits. -/
theorem card_outerShorCoord (k d ℓ : ℕ) :
    Fintype.card (OuterShorCoord k d ℓ) = d * (k * (d - ℓ) + ℓ) := by
  rw [Fintype.card_prod, card_overlapCoord, Fintype.card_fin, mul_comm]

/-- In the limiting case $k = 1$ (with $\ell \le d$), the outer-overlapped Shor coordinate carrier
has $d^2$ physical qubits, reducing to the standard $[[d^2, 1, d]]$ Shor code. -/
theorem card_outerShorCoord_one {d ℓ : ℕ} (hℓ : ℓ ≤ d) :
    Fintype.card (OuterShorCoord 1 d ℓ) = d ^ 2 := by
  rw [card_outerShorCoord, one_mul, Nat.sub_add_cancel hℓ, sq]

/-- Specializing $d = w + 1$ and $\ell = w$ yields $(w + 1)(w + k)$ physical qubits, matching the
$[[(w + 1)(w + k), k]]$ amplitude-damping $w$-code qubit count. -/
theorem card_outerShorCoord_amplitudeDamping (k w : ℕ) :
    Fintype.card (OuterShorCoord k (w + 1) w) = (w + 1) * (w + k) := by
  rw [card_outerShorCoord, Nat.add_sub_cancel_left]
  ring

/-- Index type for the $(k(d - \ell) + \ell)(d - 1)$ inner $Z$-stabilizer generators of the
outer-overlapped Shor code. -/
abbrev OuterShorZIdx (k d ℓ : ℕ) : Type :=
  OverlapCoord k d ℓ × Fin (d - 1)

/-- The inner $Z$-stabilizer index type has $(k(d - \ell) + \ell)(d - 1)$ checks. -/
theorem card_outerShorZIdx (k d ℓ : ℕ) :
    Fintype.card (OuterShorZIdx k d ℓ) = (k * (d - ℓ) + ℓ) * (d - 1) := by
  rw [Fintype.card_prod, card_overlapCoord, Fintype.card_fin]

/-! ### 2. Inner-Block Repetition/Parity Maps, Check Matrices, and Canonical `CSSCode` -/

/-- Linear map repeating an outer word `f : OverlapCoord k d ℓ → ZMod 2` across every inner block
`Fin d`. -/
def outerBlockRepeatLinearMap (k d ℓ : ℕ) :
    (OverlapCoord k d ℓ → ZMod 2) →ₗ[ZMod 2] (OuterShorCoord k d ℓ → ZMod 2) where
  toFun f c := f c.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `outerBlockRepeatLinearMap`. -/
@[simp]
theorem outerBlockRepeatLinearMap_apply (k d ℓ : ℕ) (f : OverlapCoord k d ℓ → ZMod 2)
    (c : OuterShorCoord k d ℓ) :
    outerBlockRepeatLinearMap k d ℓ f c = f c.1 := by
  rfl

/-- Repeating an outer word `f` across $d$-qubit inner blocks multiplies its Hamming weight by $d$.
-/
theorem hammingNorm_outerBlockRepeatLinearMap (k d ℓ : ℕ) (f : OverlapCoord k d ℓ → ZMod 2) :
    hammingNorm (outerBlockRepeatLinearMap k d ℓ f) = hammingNorm f * d := by
  simp only [hammingNorm, Finset.card_filter]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h : f b = 0 <;> simp [outerBlockRepeatLinearMap_apply, h]

/-- When $1 \le d$, `outerBlockRepeatLinearMap k d ℓ` is injective. -/
theorem outerBlockRepeatLinearMap_injective {k d ℓ : ℕ} (hd : 1 ≤ d) :
    Function.Injective (outerBlockRepeatLinearMap k d ℓ) := by
  intro f₁ f₂ h
  ext b
  exact congrFun h (b, ⟨0, hd⟩)

/-- Inner-block parity map summing an outer-Shor word `v : OuterShorCoord k d ℓ → ZMod 2` over the
$d$ qubits of each inner block `b : OverlapCoord k d ℓ`. -/
def outerBlockParityLinearMap (k d ℓ : ℕ) :
    (OuterShorCoord k d ℓ → ZMod 2) →ₗ[ZMod 2] (OverlapCoord k d ℓ → ZMod 2) where
  toFun v b := ∑ j : Fin d, v (b, j)
  map_add' _ _ := by
    ext b
    simp [Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext b
    simp [Finset.mul_sum]

/-- Evaluation of `outerBlockParityLinearMap`. -/
@[simp]
theorem outerBlockParityLinearMap_apply (k d ℓ : ℕ) (v : OuterShorCoord k d ℓ → ZMod 2)
    (b : OverlapCoord k d ℓ) :
    outerBlockParityLinearMap k d ℓ v b = ∑ j : Fin d, v (b, j) := by
  rfl

/-- The Hamming weight of the inner-block parity vector is bounded above by `hammingNorm v`. -/
theorem hammingNorm_outerBlockParityLinearMap_le (k d ℓ : ℕ)
    (v : OuterShorCoord k d ℓ → ZMod 2) :
    hammingNorm (outerBlockParityLinearMap k d ℓ v) ≤ hammingNorm v := by
  simp only [hammingNorm, Finset.card_filter]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun b _ ↦ ite_sum_ne_zero_le_sum_ite (fun j : Fin d ↦ v (b, j))

/-- Dot-product duality between `outerBlockRepeatLinearMap` and `outerBlockParityLinearMap`. -/
theorem dotProduct_outerBlockRepeatLinearMap (k d ℓ : ℕ)
    (f : OverlapCoord k d ℓ → ZMod 2) (v : OuterShorCoord k d ℓ → ZMod 2) :
    outerBlockRepeatLinearMap k d ℓ f ⬝ᵥ v = f ⬝ᵥ outerBlockParityLinearMap k d ℓ v := by
  simp only [dotProduct, outerBlockRepeatLinearMap_apply, outerBlockParityLinearMap_apply]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun b _ ↦ by dsimp; rw [← Finset.mul_sum]

/-- Outer $X$-stabilizer parity-check matrix of the outer-overlapped Shor code: row `r` repeats
row `r` of `overlapParityCheckMatrix k d ℓ` across every $d$-qubit inner block. -/
def outerShorXMatrix (k d ℓ : ℕ) :
    Matrix (OverlapCheckIdx k d ℓ) (OuterShorCoord k d ℓ) (ZMod 2) :=
  Matrix.of fun r c ↦ overlapParityCheckMatrix k d ℓ r c.1

/-- Definitional expansion of `outerShorXMatrix`. -/
theorem outerShorXMatrix_def (k d ℓ : ℕ) :
    outerShorXMatrix k d ℓ =
      Matrix.of fun (r : OverlapCheckIdx k d ℓ) (c : OuterShorCoord k d ℓ) ↦
        overlapParityCheckMatrix k d ℓ r c.1 := by
  rfl

/-- Entrywise evaluation of `outerShorXMatrix`. -/
@[simp]
theorem outerShorXMatrix_apply (k d ℓ : ℕ) (r : OverlapCheckIdx k d ℓ)
    (c : OuterShorCoord k d ℓ) :
    outerShorXMatrix k d ℓ r c = overlapParityCheckMatrix k d ℓ r c.1 := by
  rfl

/-- Row `r` of `outerShorXMatrix` is the inner-block repetition of row `r` of
`overlapParityCheckMatrix`. -/
theorem row_outerShorXMatrix (k d ℓ : ℕ) (r : OverlapCheckIdx k d ℓ) :
    (outerShorXMatrix k d ℓ).row r =
      outerBlockRepeatLinearMap k d ℓ ((overlapParityCheckMatrix k d ℓ).row r) := by
  rfl

/-- Vector-matrix multiplication by `outerShorXMatrix` factors through `outerBlockRepeatLinearMap`.
-/
theorem vecMul_outerShorXMatrix (k d ℓ : ℕ) (y : OverlapCheckIdx k d ℓ → ZMod 2) :
    y ᵥ* outerShorXMatrix k d ℓ =
      outerBlockRepeatLinearMap k d ℓ (y ᵥ* overlapParityCheckMatrix k d ℓ) := by
  ext ⟨b, j⟩
  simp [vecMul, dotProduct]

/-- Multiplying `v` by `outerShorXMatrix k d ℓ` coincides with multiplying its inner-block parity
vector by `overlapParityCheckMatrix k d ℓ`. -/
theorem mulVec_outerShorXMatrix (k d ℓ : ℕ) (v : OuterShorCoord k d ℓ → ZMod 2) :
    outerShorXMatrix k d ℓ *ᵥ v =
      overlapParityCheckMatrix k d ℓ *ᵥ outerBlockParityLinearMap k d ℓ v := by
  ext r
  simp only [mulVec, dotProduct, outerShorXMatrix_apply, outerBlockParityLinearMap_apply]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun b _ ↦ by dsimp; rw [← Finset.mul_sum]

/-- Inner $Z$-stabilizer parity-check matrix of the outer-overlapped Shor code: row `(b, t)` checks
adjacent qubits `(b, t)` and `(b, t + 1)` inside inner block `b`. -/
def outerShorZMatrix (k d ℓ : ℕ) :
    Matrix (OuterShorZIdx k d ℓ) (OuterShorCoord k d ℓ) (ZMod 2) :=
  Matrix.of fun r c ↦
    if c.1 = r.1 ∧ (c.2.val = r.2.val ∨ c.2.val = r.2.val + 1) then 1 else 0

/-- Definitional expansion of `outerShorZMatrix`. -/
theorem outerShorZMatrix_def (k d ℓ : ℕ) :
    outerShorZMatrix k d ℓ =
      Matrix.of fun (r : OuterShorZIdx k d ℓ) (c : OuterShorCoord k d ℓ) ↦
        if c.1 = r.1 ∧ (c.2.val = r.2.val ∨ c.2.val = r.2.val + 1) then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `outerShorZMatrix`. -/
@[simp]
theorem outerShorZMatrix_apply (k d ℓ : ℕ) (r : OuterShorZIdx k d ℓ) (c : OuterShorCoord k d ℓ) :
    outerShorZMatrix k d ℓ r c =
      if c.1 = r.1 ∧ (c.2.val = r.2.val ∨ c.2.val = r.2.val + 1) then 1 else 0 := by
  rfl

/-- Syndrome component of `outerShorZMatrix k d ℓ *ᵥ u` at inner check `r = (b, t)`. -/
theorem mulVec_outerShorZMatrix (k d ℓ : ℕ) (u : OuterShorCoord k d ℓ → ZMod 2)
    (r : OuterShorZIdx k d ℓ) :
    (outerShorZMatrix k d ℓ *ᵥ u) r =
      u (r.1, ⟨r.2.val, by omega⟩) + u (r.1, ⟨r.2.val + 1, by omega⟩) := by
  rcases r with ⟨b, t⟩
  let c₀ : OuterShorCoord k d ℓ := (b, ⟨t.val, by omega⟩)
  let c₁ : OuterShorCoord k d ℓ := (b, ⟨t.val + 1, by omega⟩)
  have hne : c₀ ≠ c₁ := fun h ↦ by
    have hval := congrArg (fun x : OuterShorCoord k d ℓ ↦ x.2.val) h
    dsimp [c₀, c₁] at hval
    omega
  simp only [mulVec, dotProduct, outerShorZMatrix_apply]
  have hrew : (fun c : OuterShorCoord k d ℓ ↦
      (if c.1 = b ∧ (c.2.val = t.val ∨ c.2.val = t.val + 1) then (1 : ZMod 2) else 0) * u c) =
      fun c : OuterShorCoord k d ℓ ↦
        if c ∈ ({c₀, c₁} : Finset (OuterShorCoord k d ℓ)) then u c else 0 := by
    ext ⟨b', j'⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, c₀, c₁, Prod.mk.injEq, Fin.ext_iff]
    by_cases h1 : b' = b ∧ (j'.val = t.val ∨ j'.val = t.val + 1)
    · rcases h1 with ⟨rfl, hj | hj⟩ <;> simp [hj]
    · have h2 : ¬ ((b' = b ∧ j'.val = t.val) ∨ (b' = b ∧ j'.val = t.val + 1)) := by
        rintro (⟨hb, hj⟩ | ⟨hb, hj⟩)
        · exact h1 ⟨hb, Or.inl hj⟩
        · exact h1 ⟨hb, Or.inr hj⟩
      simp [h1, h2]
  rw [hrew, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_pair hne]

/-- The $[[d(k(d - \ell) + \ell), k, d]]$ outer-overlapped Shor CSS code, constructed directly as a
canonical `QuantumCoding.CSSCode` from `outerShorXMatrix` and `outerShorZMatrix`. -/
def outerOverlappedShorCSS (k d ℓ : ℕ) :
    QuantumCoding.CSSCode (OuterShorCoord k d ℓ) (OverlapCheckIdx k d ℓ) (OuterShorZIdx k d ℓ) :=
  ⟨outerShorXMatrix k d ℓ, outerShorZMatrix k d ℓ⟩

/-- Definitional expansion of `outerOverlappedShorCSS`. -/
theorem outerOverlappedShorCSS_def (k d ℓ : ℕ) :
    outerOverlappedShorCSS k d ℓ = ⟨outerShorXMatrix k d ℓ, outerShorZMatrix k d ℓ⟩ := by
  rfl

/-- The $X$-check matrix of `outerOverlappedShorCSS k d ℓ` is `outerShorXMatrix k d ℓ`. -/
@[simp]
theorem outerOverlappedShorCSS_hX (k d ℓ : ℕ) :
    (outerOverlappedShorCSS k d ℓ).hX = outerShorXMatrix k d ℓ := by
  rfl

/-- The $Z$-check matrix of `outerOverlappedShorCSS k d ℓ` is `outerShorZMatrix k d ℓ`. -/
@[simp]
theorem outerOverlappedShorCSS_hZ (k d ℓ : ℕ) :
    (outerOverlappedShorCSS k d ℓ).hZ = outerShorZMatrix k d ℓ := by
  rfl

/-- Every inner $Z$-stabilizer generator is orthogonal to every outer $X$-stabilizer generator. -/
theorem outerShorZMatrix_mul_transpose_outerShorXMatrix (k d ℓ : ℕ) :
    outerShorZMatrix k d ℓ * (outerShorXMatrix k d ℓ).transpose = 0 := by
  ext r rx
  change (outerShorZMatrix k d ℓ *ᵥ (outerShorXMatrix k d ℓ).row rx) r = 0
  rw [mulVec_outerShorZMatrix]
  exact CharTwo.add_self_eq_zero (overlapParityCheckMatrix k d ℓ rx r.1)

/-- The outer-overlapped Shor CSS code satisfies the CSS commutativity condition
$H_X H_Z^{\mathsf{T}} = 0$ for all $k, d, \ell$. -/
theorem outerOverlappedShorCSS_commutes (k d ℓ : ℕ) :
    (outerOverlappedShorCSS k d ℓ).Commutes := by
  rw [CSSCode.commutes_iff_hZ_mul_hX_transpose, outerOverlappedShorCSS_hZ,
    outerOverlappedShorCSS_hX]
  exact outerShorZMatrix_mul_transpose_outerShorXMatrix k d ℓ

/-! ### 3. Exact Stabilizer Check Weights -/

/-- Every unshared-group $X$-stabilizer check `Sum.inl p` of `outerOverlappedShorCSS k d ℓ` has
weight $2d$. -/
theorem outerOverlappedShorCSS_xCheckWeight_inl (k d ℓ : ℕ) (p : Fin k × Fin (d - ℓ - 1)) :
    (outerOverlappedShorCSS k d ℓ).xCheckWeight (.inl p) = 2 * d := by
  rw [CSSCode.xCheckWeight_eq_hammingNorm, outerOverlappedShorCSS_hX, row_outerShorXMatrix,
    hammingNorm_outerBlockRepeatLinearMap, hammingNorm_row_overlapParityCheckMatrix_inl]

/-- Every shared-group $X$-stabilizer check `Sum.inr (Sum.inl s)` of
`outerOverlappedShorCSS k d ℓ` has weight $2d$. -/
theorem outerOverlappedShorCSS_xCheckWeight_inr_inl (k d ℓ : ℕ) (s : Fin (ℓ - 1)) :
    (outerOverlappedShorCSS k d ℓ).xCheckWeight (.inr (.inl s)) = 2 * d := by
  rw [CSSCode.xCheckWeight_eq_hammingNorm, outerOverlappedShorCSS_hX, row_outerShorXMatrix,
    hammingNorm_outerBlockRepeatLinearMap, hammingNorm_row_overlapParityCheckMatrix_inr_inl]

/-- When $1 \le d - \ell$ and $1 \le \ell$, the single crossing $X$-stabilizer check
`Sum.inr (Sum.inr ())` of `outerOverlappedShorCSS k d ℓ` has weight $(k + 1)d$. -/
theorem outerOverlappedShorCSS_xCheckWeight_inr_inr {k d ℓ : ℕ}
    (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (outerOverlappedShorCSS k d ℓ).xCheckWeight (.inr (.inr ())) = (k + 1) * d := by
  rw [CSSCode.xCheckWeight_eq_hammingNorm, outerOverlappedShorCSS_hX, row_outerShorXMatrix,
    hammingNorm_outerBlockRepeatLinearMap, hammingNorm_row_overlapParityCheckMatrix_inr_inr hdℓ hℓ]

/-- Sum of all $X$-stabilizer check weights of `outerOverlappedShorCSS k d ℓ` when $1 \le d - \ell$
and $1 \le \ell$. -/
theorem sum_outerOverlappedShorCSS_xCheckWeight {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (∑ r : OverlapCheckIdx k d ℓ, (outerOverlappedShorCSS k d ℓ).xCheckWeight r) =
      (2 * (k * (d - ℓ - 1) + (ℓ - 1)) + (k + 1)) * d := by
  have hrew : (∑ r : OverlapCheckIdx k d ℓ, (outerOverlappedShorCSS k d ℓ).xCheckWeight r) =
      (∑ r : OverlapCheckIdx k d ℓ, hammingNorm ((overlapParityCheckMatrix k d ℓ).row r)) * d := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [CSSCode.xCheckWeight_eq_hammingNorm, outerOverlappedShorCSS_hX, row_outerShorXMatrix,
      hammingNorm_outerBlockRepeatLinearMap]
  rw [hrew, sum_hammingNorm_row_overlapParityCheckMatrix hdℓ hℓ]

/-- Every inner $Z$-stabilizer check `r` of `outerOverlappedShorCSS k d ℓ` has weight $2$. -/
theorem outerOverlappedShorCSS_zCheckWeight (k d ℓ : ℕ) (r : OuterShorZIdx k d ℓ) :
    (outerOverlappedShorCSS k d ℓ).zCheckWeight r = 2 := by
  rw [CSSCode.zCheckWeight_eq_hammingNorm, outerOverlappedShorCSS_hZ]
  rcases r with ⟨b, t⟩
  let c₀ : OuterShorCoord k d ℓ := (b, ⟨t.val, by omega⟩)
  let c₁ : OuterShorCoord k d ℓ := (b, ⟨t.val + 1, by omega⟩)
  have hne : c₀ ≠ c₁ := fun h ↦ by
    have hval := congrArg (fun x : OuterShorCoord k d ℓ ↦ x.2.val) h
    dsimp [c₀, c₁] at hval
    omega
  have hset : (Finset.univ.filter fun c : OuterShorCoord k d ℓ ↦
      (outerShorZMatrix k d ℓ).row (b, t) c ≠ 0) = {c₀, c₁} := by
    ext ⟨b', j'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.row_apply,
      outerShorZMatrix_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not,
      Finset.mem_insert, Finset.mem_singleton, c₀, c₁, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨hb, hj | hj⟩
      · exact Or.inl ⟨hb, hj⟩
      · exact Or.inr ⟨hb, hj⟩
    · rintro (⟨hb, hj⟩ | ⟨hb, hj⟩)
      · exact ⟨hb, Or.inl hj⟩
      · exact ⟨hb, Or.inr hj⟩
  rw [hammingNorm, hset, Finset.card_pair hne]

/-- Sum of all $Z$-stabilizer check weights of `outerOverlappedShorCSS k d ℓ`. -/
theorem sum_outerOverlappedShorCSS_zCheckWeight (k d ℓ : ℕ) :
    (∑ r : OuterShorZIdx k d ℓ, (outerOverlappedShorCSS k d ℓ).zCheckWeight r) =
      2 * ((k * (d - ℓ) + ℓ) * (d - 1)) := by
  rw [Finset.sum_congr rfl fun r _ ↦ outerOverlappedShorCSS_zCheckWeight k d ℓ r,
    Finset.sum_const, Finset.card_univ, card_outerShorZIdx, smul_eq_mul, mul_comm]

/-! ### 4. Row Linear Independence, Stabilizer Count, and Logical Dimension -/

/-- When $1 \le d - \ell$ and $1 \le \ell$, the $k(d - \ell - 1) + \ell$ rows of
`outerShorXMatrix k d ℓ` are linearly independent over $\mathbb{F}_2$. -/
theorem linearIndependent_row_outerShorXMatrix {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    LinearIndependent (ZMod 2) (outerShorXMatrix k d ℓ).row := by
  have hd : 1 ≤ d := by omega
  rw [Fintype.linearIndependent_iff]
  intro y hy
  have hvec : y ᵥ* outerShorXMatrix k d ℓ = 0 := by
    ext c
    simpa [vecMul, dotProduct, Matrix.row_apply] using congrFun hy c
  rw [vecMul_outerShorXMatrix] at hvec
  have hy0 : y ᵥ* overlapParityCheckMatrix k d ℓ = 0 :=
    outerBlockRepeatLinearMap_injective hd
      (hvec.trans (outerBlockRepeatLinearMap k d ℓ).map_zero.symm)
  have hsum : ∑ r : OverlapCheckIdx k d ℓ, y r • (overlapParityCheckMatrix k d ℓ).row r = 0 := by
    ext b
    simpa [vecMul, dotProduct, Matrix.row_apply] using congrFun hy0 b
  exact Fintype.linearIndependent_iff.mp
    (linearIndependent_row_overlapParityCheckMatrix hdℓ hℓ) y hsum

/-- When $1 \le d$, the kernel `(outerShorZMatrix k d ℓ).checkedBy` is the range of
`outerBlockRepeatLinearMap k d ℓ`. -/
theorem checkedBy_outerShorZMatrix {k d ℓ : ℕ} (hd : 1 ≤ d) :
    (outerShorZMatrix k d ℓ).checkedBy = LinearMap.range (outerBlockRepeatLinearMap k d ℓ) := by
  ext u
  rw [Matrix.mem_checkedBy_iff, LinearMap.mem_range]
  refine ⟨fun hu ↦ ⟨fun b ↦ u (b, ⟨0, hd⟩), ?_⟩, ?_⟩
  · ext ⟨b, j⟩
    have hconst : ∀ j' : Fin d, u (b, j') = u (b, ⟨0, hd⟩) := by
      rw [← fin_const_iff_adjacent_add_eq_zero' hd (fun j' ↦ u (b, j'))]
      intro t
      have hrow := congrFun hu (b, t)
      rwa [mulVec_outerShorZMatrix] at hrow
    exact (hconst j).symm
  · rintro ⟨f, rfl⟩
    ext ⟨b, t⟩
    rw [mulVec_outerShorZMatrix, outerBlockRepeatLinearMap_apply,
      outerBlockRepeatLinearMap_apply, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero (f b)

/-- The $(k(d - \ell) + \ell)(d - 1)$ rows of `outerShorZMatrix k d ℓ` are linearly independent
over $\mathbb{F}_2$. -/
theorem linearIndependent_row_outerShorZMatrix (k d ℓ : ℕ) :
    LinearIndependent (ZMod 2) (outerShorZMatrix k d ℓ).row := by
  by_cases hd : 1 ≤ d
  · rw [linearIndependent_iff_card_eq_finrank_span]
    change Fintype.card (OuterShorZIdx k d ℓ) =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (outerShorZMatrix k d ℓ).row))
    rw [← Matrix.generatedBy_eq_span_rows]
    have hsum := Submodule.finrank_add_finrank_euclideanDual (outerShorZMatrix k d ℓ).generatedBy
    rw [← Matrix.checkedBy_eq_euclideanDual_generatedBy, checkedBy_outerShorZMatrix hd,
      LinearMap.finrank_range_of_inj (outerBlockRepeatLinearMap_injective hd),
      Module.finrank_pi, card_outerShorCoord, card_overlapCoord] at hsum
    rw [card_outerShorZIdx]
    have hmul : d * (k * (d - ℓ) + ℓ) = (k * (d - ℓ) + ℓ) * (d - 1) + (k * (d - ℓ) + ℓ) := by
      zify [hd]
      ring
    omega
  · have : IsEmpty (OuterShorZIdx k d ℓ) := ⟨fun ⟨_, ⟨_, ht⟩⟩ ↦ by omega⟩
    exact linearIndependent_empty_type

/-- Total number of independent stabilizer generators of `outerOverlappedShorCSS k d ℓ` when
$1 \le d - \ell$ and $1 \le \ell$: $((d - \ell)d - 1)k + \ell d$. -/
theorem outerOverlappedShorCSS_numStabilizers {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    Fintype.card (OverlapCheckIdx k d ℓ) + Fintype.card (OuterShorZIdx k d ℓ) =
      ((d - ℓ) * d - 1) * k + ℓ * d := by
  rw [card_overlapCheckIdx hℓ, card_outerShorZIdx]
  have ⟨hd1, hℓd⟩ : 1 ≤ d ∧ ℓ ≤ d := by omega
  have h1 : 1 ≤ (d - ℓ) * d := Nat.mul_pos hdℓ hd1
  zify [hdℓ, hd1, hℓd, h1]
  ring

/-- When $1 \le d - \ell$ and $1 \le \ell$, `outerOverlappedShorCSS k d ℓ` encodes exactly $k$
logical qubits. -/
theorem outerOverlappedShorCSS_logicalDim {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (outerOverlappedShorCSS k d ℓ).logicalDim = k := by
  have hX : LinearIndependent (ZMod 2) (outerOverlappedShorCSS k d ℓ).hX.row := by
    rw [outerOverlappedShorCSS_hX]
    exact linearIndependent_row_outerShorXMatrix hdℓ hℓ
  have hZ : LinearIndependent (ZMod 2) (outerOverlappedShorCSS k d ℓ).hZ.row := by
    rw [outerOverlappedShorCSS_hZ]
    exact linearIndependent_row_outerShorZMatrix k d ℓ
  rw [logicalDim_eq_of_linearIndependent hX hZ, Nat.sub_sub, card_outerShorCoord,
    outerOverlappedShorCSS_numStabilizers hdℓ hℓ]
  have ⟨hd1, hℓd⟩ : 1 ≤ d ∧ ℓ ≤ d := by omega
  have h1 : 1 ≤ (d - ℓ) * d := Nat.mul_pos hdℓ hd1
  have hEq : d * (k * (d - ℓ) + ℓ) = (((d - ℓ) * d - 1) * k + ℓ * d) + k := by
    zify [hdℓ, hℓd, h1]
    ring
  omega

/-- Specializing $d = w + 1$ and $\ell = w$ ($w \ge 1$) yields logical dimension $k$, matching the
$[[(w + 1)(w + k), k]]$ amplitude-damping $w$ code. -/
theorem outerOverlappedShorCSS_logicalDim_amplitudeDamping {k w : ℕ} (hw : 1 ≤ w) :
    (outerOverlappedShorCSS k (w + 1) w).logicalDim = k :=
  outerOverlappedShorCSS_logicalDim (by omega) hw

/-! ### 5. Exact $X$-Distance, $Z$-Distance, CSS Distance, and Pauli Distance -/

/-- When $1 \le d - \ell$ and $1 \le \ell$, `outerBlockRepeatLinearMap k d ℓ f` lies in
`(outerOverlappedShorCSS k d ℓ).xStabilizerCode` iff $f$ lies in the Euclidean dual of
`overlappedRepetitionCode k d ℓ`. -/
theorem outerBlockRepeatLinearMap_mem_xStabilizerCode_iff {k d ℓ : ℕ}
    (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) (f : OverlapCoord k d ℓ → ZMod 2) :
    outerBlockRepeatLinearMap k d ℓ f ∈ (outerOverlappedShorCSS k d ℓ).xStabilizerCode ↔
      f ∈ (overlappedRepetitionCode k d ℓ).euclideanDual := by
  have hd : 1 ≤ d := by omega
  rw [CSSCode.xStabilizerCode_def, outerOverlappedShorCSS_hX,
    ← generatedBy_overlapParityCheckMatrix hdℓ hℓ, Matrix.mem_generatedBy_iff,
    Matrix.mem_generatedBy_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, outerBlockRepeatLinearMap_injective hd ?_⟩,
    fun ⟨y, hy⟩ ↦ ⟨y, hy ▸ vecMul_outerShorXMatrix k d ℓ y⟩⟩
  rw [← vecMul_outerShorXMatrix, hy]

/-- For $1 \le k$, $1 \le d - \ell$, and $1 \le \ell$, `outerOverlappedShorCSS k d ℓ` has exact
$X$-distance $d$. -/
theorem outerOverlappedShorCSS_xDist {k d ℓ : ℕ}
    (hk : 1 ≤ k) (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (outerOverlappedShorCSS k d ℓ).xDist = d := by
  have hd1 : 1 ≤ d := by omega
  refine xDist_eq_of_bounds ?_ ?_
  · intro u hu_norm hu_not_stab
    rw [CSSCode.xNormalizerCode_def, outerOverlappedShorCSS_hZ,
      checkedBy_outerShorZMatrix hd1, LinearMap.mem_range] at hu_norm
    rcases hu_norm with ⟨f, rfl⟩
    have hf_ne : f ≠ 0 := by
      rintro rfl
      rw [map_zero] at hu_not_stab
      exact hu_not_stab (outerOverlappedShorCSS k d ℓ).xStabilizerCode.zero_mem
    rw [hammingNorm_outerBlockRepeatLinearMap]
    exact (one_mul d).symm.le.trans (Nat.mul_le_mul_right d (hammingNorm_pos_iff.mpr hf_ne))
  · let b₀ : OverlapCoord k d ℓ := .inl (⟨0, hk⟩, ⟨0, hdℓ⟩)
    let f₀ : OverlapCoord k d ℓ → ZMod 2 := Pi.single b₀ 1
    let u₀ : OuterShorCoord k d ℓ → ZMod 2 := outerBlockRepeatLinearMap k d ℓ f₀
    have hf₀_not_dual : f₀ ∉ (overlappedRepetitionCode k d ℓ).euclideanDual := by
      rw [Submodule.mem_euclideanDual]
      intro horth
      have hmem : overlapEncodeLinearMap k d ℓ (Pi.single ⟨0, hk⟩ 1) ∈
          overlappedRepetitionCode k d ℓ :=
        mem_overlappedRepetitionCode_iff.mpr ⟨Pi.single ⟨0, hk⟩ 1, rfl⟩
      have hdot := horth _ hmem
      simp only [f₀, dotProduct_single, mul_one, b₀, overlapEncodeLinearMap_apply_inl,
        Pi.single_eq_same] at hdot
      exact one_ne_zero hdot
    have hf₀_norm : hammingNorm f₀ = 1 := by
      simp only [hammingNorm, f₀]
      have hset : (Finset.univ.filter fun b : OverlapCoord k d ℓ ↦
          (Pi.single b₀ (1 : ZMod 2) : OverlapCoord k d ℓ → ZMod 2) b ≠ 0) = {b₀} := by
        ext b
        simp [Pi.single_apply]
      rw [hset, Finset.card_singleton]
    refine ⟨u₀, ?_, ?_, ?_⟩
    · rw [CSSCode.xNormalizerCode_def, outerOverlappedShorCSS_hZ,
        checkedBy_outerShorZMatrix hd1]
      exact ⟨f₀, rfl⟩
    · exact (outerBlockRepeatLinearMap_mem_xStabilizerCode_iff hdℓ hℓ f₀).not.mpr hf₀_not_dual
    · rw [hammingNorm_outerBlockRepeatLinearMap, hf₀_norm, one_mul]

/-- When $1 \le d$, `v` lies in `(outerOverlappedShorCSS k d ℓ).zStabilizerCode` iff its
inner-block parity vector is zero. -/
theorem mem_outerOverlappedShorCSS_zStabilizerCode_iff {k d ℓ : ℕ} (hd : 1 ≤ d)
    (v : OuterShorCoord k d ℓ → ZMod 2) :
    v ∈ (outerOverlappedShorCSS k d ℓ).zStabilizerCode ↔
      outerBlockParityLinearMap k d ℓ v = 0 := by
  rw [CSSCode.zStabilizerCode_def, outerOverlappedShorCSS_hZ,
    ← Submodule.euclideanDual_euclideanDual (outerShorZMatrix k d ℓ).generatedBy,
    ← Matrix.checkedBy_eq_euclideanDual_generatedBy, checkedBy_outerShorZMatrix hd,
    Submodule.mem_euclideanDual]
  refine ⟨fun hv ↦ ?_, fun h0 u hu ↦ ?_⟩
  · ext b
    have hdot := hv (outerBlockRepeatLinearMap k d ℓ (Pi.single b 1)) ⟨Pi.single b 1, rfl⟩
    rwa [dotProduct_outerBlockRepeatLinearMap, single_dotProduct, one_mul] at hdot
  · rcases LinearMap.mem_range.mp hu with ⟨f, rfl⟩
    rw [dotProduct_outerBlockRepeatLinearMap, h0, dotProduct_zero]

/-- When $1 \le d - \ell$ and $1 \le \ell$, `v` lies in
`(outerOverlappedShorCSS k d ℓ).zNormalizerCode` iff its inner-block parity vector belongs to
`overlappedRepetitionCode k d ℓ`. -/
theorem mem_outerOverlappedShorCSS_zNormalizerCode_iff {k d ℓ : ℕ}
    (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) (v : OuterShorCoord k d ℓ → ZMod 2) :
    v ∈ (outerOverlappedShorCSS k d ℓ).zNormalizerCode ↔
      outerBlockParityLinearMap k d ℓ v ∈ overlappedRepetitionCode k d ℓ := by
  rw [CSSCode.zNormalizerCode_def, outerOverlappedShorCSS_hX, Matrix.mem_checkedBy_iff,
    mulVec_outerShorXMatrix, ← Matrix.mem_checkedBy_iff,
    checkedBy_overlapParityCheckMatrix hdℓ hℓ]

/-- For $1 \le k$, $2 \le d$, $1 \le \ell$, and $\ell \le \lfloor d / 2 \rfloor$,
`outerOverlappedShorCSS k d ℓ` has exact $Z$-distance $d$. -/
theorem outerOverlappedShorCSS_zDist {k d ℓ : ℕ}
    (hk : 1 ≤ k) (hd : 2 ≤ d) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ d / 2) :
    (outerOverlappedShorCSS k d ℓ).zDist = d := by
  have ⟨hdℓ, hd1⟩ : 1 ≤ d - ℓ ∧ 1 ≤ d := by omega
  refine zDist_eq_of_bounds ?_ ?_
  · intro v hv_norm hv_not_stab
    rw [mem_outerOverlappedShorCSS_zNormalizerCode_iff hdℓ hℓ1] at hv_norm
    rw [mem_outerOverlappedShorCSS_zStabilizerCode_iff hd1] at hv_not_stab
    rcases mem_overlappedRepetitionCode_iff.mp hv_norm with ⟨u, hu_eq⟩
    have hu_ne : u ≠ 0 := fun h ↦ hv_not_stab (by rw [← hu_eq, h, map_zero])
    have hlow := le_hammingNorm_overlapEncodeLinearMap hu_ne hℓ2
    rw [hu_eq] at hlow
    exact hlow.trans (hammingNorm_outerBlockParityLinearMap_le k d ℓ v)
  · let w₀ : OverlapCoord k d ℓ → ZMod 2 := overlapEncodeLinearMap k d ℓ (Pi.single ⟨0, hk⟩ 1)
    let j₀ : Fin d := ⟨0, hd1⟩
    let v₀ : OuterShorCoord k d ℓ → ZMod 2 := fun c ↦ if c.2 = j₀ then w₀ c.1 else 0
    have hparity_v₀ : outerBlockParityLinearMap k d ℓ v₀ = w₀ := by
      ext b
      simp [outerBlockParityLinearMap_apply, v₀]
    have hw₀_mem : w₀ ∈ overlappedRepetitionCode k d ℓ :=
      mem_overlappedRepetitionCode_iff.mpr ⟨Pi.single ⟨0, hk⟩ 1, rfl⟩
    have hw₀_norm : hammingNorm w₀ = d :=
      hammingNorm_overlapEncodeLinearMap_single k (by omega) ⟨0, hk⟩
    have hw₀_ne : w₀ ≠ 0 := by
      rw [← hammingNorm_ne_zero_iff, hw₀_norm]
      omega
    refine ⟨v₀, ?_, ?_, ?_⟩
    · rw [mem_outerOverlappedShorCSS_zNormalizerCode_iff hdℓ hℓ1, hparity_v₀]
      exact hw₀_mem
    · rw [mem_outerOverlappedShorCSS_zStabilizerCode_iff hd1, hparity_v₀]
      exact hw₀_ne
    · have hnorm : hammingNorm v₀ = hammingNorm w₀ := by
        simp only [hammingNorm, Finset.card_filter, v₀]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hrew : (fun j : Fin d ↦ if (if j = j₀ then w₀ b else 0) ≠ 0 then (1 : ℕ) else 0) =
            fun j : Fin d ↦ if j = j₀ then (if w₀ b ≠ 0 then 1 else 0) else 0 := by
          ext j
          split_ifs <;> simp_all
        rw [hrew, Finset.sum_ite_eq' Finset.univ j₀]
        simp
      rw [hnorm, hw₀_norm]

/-- For $1 \le k$, $2 \le d$, $1 \le \ell$, and $\ell \le \lfloor d / 2 \rfloor$,
`outerOverlappedShorCSS k d ℓ` has exact CSS distance $d$. -/
theorem outerOverlappedShorCSS_dist {k d ℓ : ℕ}
    (hk : 1 ≤ k) (hd : 2 ≤ d) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ d / 2) :
    (outerOverlappedShorCSS k d ℓ).dist = d :=
  dist_eq_of_xDist_zDist (outerOverlappedShorCSS_xDist hk (by omega) hℓ1)
    (outerOverlappedShorCSS_zDist hk hd hℓ1 hℓ2)

/-- For $1 \le k$, $2 \le d$, $1 \le \ell$, and $\ell \le \lfloor d / 2 \rfloor$, the operational
Pauli distance of `outerOverlappedShorCSS k d ℓ` is $d$. -/
theorem outerOverlappedShorCSS_pauliDistance {k d ℓ : ℕ}
    (hk : 1 ≤ k) (hd : 2 ≤ d) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ d / 2) :
    cssPauliDistance (outerOverlappedShorCSS k d ℓ) = d := by
  have hdℓ : 1 ≤ d - ℓ := by omega
  have hdim : 0 < (outerOverlappedShorCSS k d ℓ).logicalDim := by
    rw [outerOverlappedShorCSS_logicalDim hdℓ hℓ1]
    omega
  rw [cssPauliDistance_eq_dist hdim, outerOverlappedShorCSS_dist hk hd hℓ1 hℓ2]

/-! ### 6. Codespace Nontriviality, Check Counts, $k = 1$ Reduction, and Biased Overlap -/

/-- Linearized qubit-indexed version of `outerOverlappedShorCSS k d ℓ` on
`Fin (d * (k * (d - ℓ) + ℓ))`. -/
noncomputable def outerOverlappedShorCSSFin (k d ℓ : ℕ) :
    QuantumCoding.CSSCode (Fin (d * (k * (d - ℓ) + ℓ))) (OverlapCheckIdx k d ℓ)
      (OuterShorZIdx k d ℓ) :=
  cssCodeReindexQubits (Fintype.equivFinOfCardEq (card_outerShorCoord k d ℓ))
    (outerOverlappedShorCSS k d ℓ)

/-- Definitional expansion of `outerOverlappedShorCSSFin`. -/
theorem outerOverlappedShorCSSFin_def (k d ℓ : ℕ) :
    outerOverlappedShorCSSFin k d ℓ =
      cssCodeReindexQubits (Fintype.equivFinOfCardEq (card_outerShorCoord k d ℓ))
        (outerOverlappedShorCSS k d ℓ) := by
  rfl

/-- The linearized outer-overlapped Shor CSS code satisfies CSS commutativity for all
$k, d, \ell$. -/
theorem outerOverlappedShorCSSFin_commutes (k d ℓ : ℕ) :
    (outerOverlappedShorCSSFin k d ℓ).Commutes :=
  cssCodeReindexQubits_commutes (Fintype.equivFinOfCardEq (card_outerShorCoord k d ℓ))
    (outerOverlappedShorCSS_commutes k d ℓ)

/-- The stabilizer codespace of `outerOverlappedShorCSSFin k d ℓ` in
$\mathcal{H}_2^{\otimes d(k(d - \ell) + \ell)}$ is nontrivial (`≠ ⊥`) for all $k, d, \ell$. -/
theorem outerOverlappedShorCSS_codespace_ne_bot (k d ℓ : ℕ) :
    (outerOverlappedShorCSSFin k d ℓ).cssCodespace ≠ ⊥ :=
  QuantumCoding.CSSCode.Commutes.cssCodespace_ne_bot (outerOverlappedShorCSSFin_commutes k d ℓ)

/-- In the limiting case $k = 1$ with $2 \le d$, $1 \le \ell$, and $\ell \le \lfloor d / 2 \rfloor$,
`outerOverlappedShorCSS 1 d ℓ` reduces to the standard $[[d^2, 1, d]]$ Shor code parameters:
$d^2$ physical qubits, logical dimension $1$, $X$-distance $d$, $Z$-distance $d$, CSS distance $d$,
and operational Pauli distance $d$. -/
theorem outerOverlappedShorCSS_k_one {d ℓ : ℕ}
    (hd : 2 ≤ d) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ d / 2) :
    Fintype.card (OuterShorCoord 1 d ℓ) = d ^ 2 ∧
      (outerOverlappedShorCSS 1 d ℓ).logicalDim = 1 ∧
      (outerOverlappedShorCSS 1 d ℓ).xDist = d ∧
      (outerOverlappedShorCSS 1 d ℓ).zDist = d ∧
      (outerOverlappedShorCSS 1 d ℓ).dist = d ∧
      cssPauliDistance (outerOverlappedShorCSS 1 d ℓ) = d := by
  have hℓd : ℓ ≤ d := by omega
  have hdℓ : 1 ≤ d - ℓ := by omega
  refine ⟨card_outerShorCoord_one hℓd,
    outerOverlappedShorCSS_logicalDim (k := 1) hdℓ hℓ1,
    outerOverlappedShorCSS_xDist (k := 1) le_rfl hdℓ hℓ1,
    outerOverlappedShorCSS_zDist (k := 1) le_rfl hd hℓ1 hℓ2,
    outerOverlappedShorCSS_dist (k := 1) le_rfl hd hℓ1 hℓ2,
    outerOverlappedShorCSS_pauliDistance (k := 1) le_rfl hd hℓ1 hℓ2⟩

/-- When $k = 1$, all $\ell$ $X$-stabilizer checks of `outerOverlappedShorCSS 1 d ℓ` have weight
$2d$. -/
theorem outerOverlappedShorCSS_xCheckWeight_k_one {d ℓ : ℕ}
    (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) (r : OverlapCheckIdx 1 d ℓ) :
    (outerOverlappedShorCSS 1 d ℓ).xCheckWeight r = 2 * d := by
  rcases r with p | (s | ⟨⟩)
  · exact outerOverlappedShorCSS_xCheckWeight_inl 1 d ℓ p
  · exact outerOverlappedShorCSS_xCheckWeight_inr_inl 1 d ℓ s
  · simpa [one_add_one_eq_two] using
      outerOverlappedShorCSS_xCheckWeight_inr_inr (k := 1) hdℓ hℓ

/-- When $k \ge 2$, $1 \le d$, $1 \le d - \ell$, and $1 \le \ell$, the single crossing $X$-check
`Sum.inr (Sum.inr ())` has weight $(k + 1)d > 2d$, and the remaining
$k(d - \ell - 1) + (\ell - 1)$ $X$-checks all have weight $2d$. -/
theorem card_outerShorXChecks_weight_2d {k d ℓ : ℕ}
    (hk : 2 ≤ k) (hd : 1 ≤ d) (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (Finset.univ.filter fun r : OverlapCheckIdx k d ℓ ↦
        (outerOverlappedShorCSS k d ℓ).xCheckWeight r = 2 * d).card =
      k * (d - ℓ - 1) + (ℓ - 1) := by
  have hcross_ne : (k + 1) * d ≠ 2 * d := by nlinarith
  have hfilt : (Finset.univ.filter fun r : OverlapCheckIdx k d ℓ ↦
      (outerOverlappedShorCSS k d ℓ).xCheckWeight r = 2 * d) =
      Finset.univ.erase (.inr (.inr ())) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    rcases r with p | (s | ⟨⟩)
    · simp [outerOverlappedShorCSS_xCheckWeight_inl]
    · simp [outerOverlappedShorCSS_xCheckWeight_inr_inl]
    · simp [outerOverlappedShorCSS_xCheckWeight_inr_inr hdℓ hℓ, hcross_ne]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    card_overlapCheckIdx hℓ]
  omega

/-- For $k \ge 1$ and $w \ge 1$, the amplitude-damping $w$-code specialization ($d = w + 1$,
$\ell = w$) of `outerOverlappedShorCSS` retains full bit-flip $X$-distance $w + 1$. -/
theorem outerOverlappedShorCSS_xDist_amplitudeDamping {k w : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w) :
    (outerOverlappedShorCSS k (w + 1) w).xDist = w + 1 :=
  outerOverlappedShorCSS_xDist hk (by omega) hw

/-- For $k \ge 2$ and $w \ge 1$, the amplitude-damping $w$-code specialization ($d = w + 1$,
$\ell = w$) has phase-flip $Z$-distance $2$: flipping two logical bits produces an undetectable
$Z$-operator of weight $2(d - \ell) = 2$, while every nonzero codeword of
`overlappedRepetitionCode k (w + 1) w` has Hamming weight at least $2$. -/
theorem outerOverlappedShorCSS_zDist_amplitudeDamping {k w : ℕ} (hk : 2 ≤ k) (hw : 1 ≤ w) :
    (outerOverlappedShorCSS k (w + 1) w).zDist = 2 := by
  have hdℓ : 1 ≤ (w + 1) - w := by omega
  have hd1 : 1 ≤ w + 1 := by omega
  refine zDist_eq_of_bounds ?_ ?_
  · intro v hv_norm hv_not_stab
    rw [mem_outerOverlappedShorCSS_zNormalizerCode_iff hdℓ hw] at hv_norm
    rw [mem_outerOverlappedShorCSS_zStabilizerCode_iff hd1] at hv_not_stab
    rcases mem_overlappedRepetitionCode_iff.mp hv_norm with ⟨u, hu_eq⟩
    have hu_ne : u ≠ 0 := fun h ↦ hv_not_stab (by rw [← hu_eq, h, map_zero])
    have hpos : 0 < hammingNorm u := hammingNorm_pos_iff.mpr hu_ne
    have hlow : 2 ≤ hammingNorm (overlapEncodeLinearMap k (w + 1) w u) := by
      rcases Nat.even_or_odd (hammingNorm u) with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [hammingNorm_overlapEncodeLinearMap_of_even ⟨m, hm⟩, Nat.add_sub_cancel_left]
        have h2 : 2 ≤ hammingNorm u := by omega
        omega
      · rw [hammingNorm_overlapEncodeLinearMap_of_odd ⟨m, hm⟩, Nat.add_sub_cancel_left]
        omega
    rw [hu_eq] at hlow
    exact hlow.trans (hammingNorm_outerBlockParityLinearMap_le k (w + 1) w v)
  · let i₀ : Fin k := ⟨0, by omega⟩
    let i₁ : Fin k := ⟨1, by omega⟩
    have hij : i₀ ≠ i₁ := fun h ↦ by
      have hval := congrArg Fin.val h
      dsimp [i₀, i₁] at hval
      omega
    let w₀ : OverlapCoord k (w + 1) w → ZMod 2 :=
      overlapEncodeLinearMap k (w + 1) w (Pi.single i₀ 1 + Pi.single i₁ 1)
    let j₀ : Fin (w + 1) := ⟨0, hd1⟩
    let v₀ : OuterShorCoord k (w + 1) w → ZMod 2 := fun c ↦ if c.2 = j₀ then w₀ c.1 else 0
    have hparity_v₀ : outerBlockParityLinearMap k (w + 1) w v₀ = w₀ := by
      ext b
      simp [outerBlockParityLinearMap_apply, v₀]
    have hw₀_mem : w₀ ∈ overlappedRepetitionCode k (w + 1) w :=
      mem_overlappedRepetitionCode_iff.mpr ⟨Pi.single i₀ 1 + Pi.single i₁ 1, rfl⟩
    have hw₀_norm : hammingNorm w₀ = 2 := by
      rw [hammingNorm_overlapEncodeLinearMap_pair_add hij, Nat.add_sub_cancel_left]
    have hw₀_ne : w₀ ≠ 0 := by
      rw [← hammingNorm_ne_zero_iff, hw₀_norm]
      omega
    refine ⟨v₀, ?_, ?_, ?_⟩
    · rw [mem_outerOverlappedShorCSS_zNormalizerCode_iff hdℓ hw, hparity_v₀]
      exact hw₀_mem
    · rw [mem_outerOverlappedShorCSS_zStabilizerCode_iff hd1, hparity_v₀]
      exact hw₀_ne
    · have hnorm : hammingNorm v₀ = hammingNorm w₀ := by
        simp only [hammingNorm, Finset.card_filter, v₀]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hrew : (fun j : Fin (w + 1) ↦
            if (if j = j₀ then w₀ b else 0) ≠ 0 then (1 : ℕ) else 0) =
            fun j : Fin (w + 1) ↦ if j = j₀ then (if w₀ b ≠ 0 then 1 else 0) else 0 := by
          ext j
          split_ifs <;> simp_all
        rw [hrew, Finset.sum_ite_eq' Finset.univ j₀]
        simp
      rw [hnorm, hw₀_norm]

/-- For $k \ge 2$ and $w \ge 2$, the amplitude-damping $w$-code ($d = w + 1$, $\ell = w >
\lfloor (w + 1) / 2 \rfloor$) exhibits strictly asymmetric CSS distances: $d_Z = 2 < w + 1 = d_X$,
showing that strong overlap preserves bit-flip/amplitude-damping protection while degrading
phase-flip distance. -/
theorem outerOverlappedShorCSS_zDist_lt_xDist_amplitudeDamping {k w : ℕ}
    (hk : 2 ≤ k) (hw : 2 ≤ w) :
    (outerOverlappedShorCSS k (w + 1) w).zDist <
      (outerOverlappedShorCSS k (w + 1) w).xDist := by
  rw [outerOverlappedShorCSS_zDist_amplitudeDamping hk (by omega),
    outerOverlappedShorCSS_xDist_amplitudeDamping (by omega) (by omega)]
  omega

/-! ### 7. Asymptotic Code Rate and Average Stabilizer Weight Eq. (4) -/

/-- When $1 \le d - \ell$ and $1 \le \ell$, as $k \to \infty$, the quantum code rate of
`outerOverlappedShorCSS k d ℓ` converges to $\frac{1}{d(d - \ell)}$. -/
theorem tendsto_outerOverlappedShorCSS_codeRate {d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    Filter.Tendsto (fun k : ℕ ↦ (cssCodeRate (outerOverlappedShorCSS k d ℓ) : ℝ))
      Filter.atTop (nhds (1 / ((d * (d - ℓ) : ℕ) : ℝ))) := by
  have hC : ((d * (d - ℓ) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (by omega) hdℓ).ne'
  have hlim := tendsto_linear_div_linear_atTop
    (1 : ℝ) (0 : ℝ) ((d * (d - ℓ) : ℕ) : ℝ) ((d * ℓ : ℕ) : ℝ) hC
  refine hlim.congr fun k ↦ ?_
  rw [cssCodeRate_def, outerOverlappedShorCSS_logicalDim hdℓ hℓ, card_outerShorCoord]
  simp only [Rat.cast_div, Rat.cast_natCast]
  push_cast
  ring_nf

/-- For even $d \ge 2$ at maximal overlap $\ell = d / 2$, the asymptotic code rate limit
$\frac{1}{d(d - \ell)}$ equals $\frac{2}{d^2}$, twice that of the standard $[[d^2, 1, d]]$ Shor
code. -/
theorem outerAsymptoticRate_half_of_even {d : ℕ} (hd : 2 ≤ d) (heven : Even d) :
    (1 : ℝ) / ((d * (d - d / 2) : ℕ) : ℝ) = 2 / (d : ℝ) ^ 2 := by
  obtain ⟨m, rfl⟩ := heven
  have hsub : m + m - (m + m) / 2 = m := by omega
  rw [hsub]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp
  ring

/-- For odd $d \ge 3$ at maximal overlap $\ell = \lfloor d / 2 \rfloor$, the asymptotic code rate
limit $\frac{1}{d(d - \ell)}$ equals $\frac{2}{d(d + 1)}$. -/
theorem outerAsymptoticRate_half_of_odd {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    (1 : ℝ) / ((d * (d - d / 2) : ℕ) : ℝ) = 2 / ((d : ℝ) * ((d : ℝ) + 1)) := by
  obtain ⟨m, rfl⟩ := hodd
  have hsub : 2 * m + 1 - (2 * m + 1) / 2 = m + 1 := by omega
  rw [hsub]
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hd_ne : (2 : ℝ) * (m : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- Exact closed form for `cssTotalStabilizerWeight (outerOverlappedShorCSS k d ℓ)` when
$1 \le d - \ell$ and $1 \le \ell$. -/
theorem outerTotalStabilizerWeight_eq {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    cssTotalStabilizerWeight (outerOverlappedShorCSS k d ℓ) =
      (2 * (d - ℓ) * (2 * d - 1) - d) * k + 2 * ℓ * (2 * d - 1) - d := by
  rw [cssTotalStabilizerWeight_def, sum_outerOverlappedShorCSS_xCheckWeight hdℓ hℓ,
    sum_outerOverlappedShorCSS_zCheckWeight]
  have ⟨hd1, h2d, hℓd⟩ : 1 ≤ d ∧ 1 ≤ 2 * d ∧ ℓ ≤ d := by omega
  have h1 : d ≤ 2 * (d - ℓ) * (2 * d - 1) := by
    have := Nat.mul_le_mul_right (2 * d - 1) (show 2 ≤ 2 * (d - ℓ) by omega)
    omega
  have h2 : d ≤ 2 * ℓ * (2 * d - 1) := by
    have := Nat.mul_le_mul_right (2 * d - 1) (show 2 ≤ 2 * ℓ by omega)
    omega
  have h3 : d ≤ (2 * (d - ℓ) * (2 * d - 1) - d) * k + 2 * ℓ * (2 * d - 1) := by omega
  zify [hdℓ, hℓ, hd1, h2d, hℓd, h1, h2, h3]
  ring

/-- Exact average stabilizer weight formula $W_{\mathrm{outer}}$ (Eq. (4), Section III.A) of
`outerOverlappedShorCSS k d ℓ` when $1 \le d - \ell$ and $1 \le \ell$. -/
theorem outerAvgStabilizerWeight_eq {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    cssAvgStabilizerWeight (outerOverlappedShorCSS k d ℓ) =
      ((2 * (d - ℓ : ℚ) * (2 * d - 1) - d) * k + 2 * ℓ * (2 * d - 1) - d) /
        (((d - ℓ : ℚ) * d - 1) * k + ℓ * d) := by
  rw [cssAvgStabilizerWeight_def, outerTotalStabilizerWeight_eq hdℓ hℓ,
    outerOverlappedShorCSS_numStabilizers hdℓ hℓ]
  have ⟨hd1, h2d, hℓd⟩ : 1 ≤ d ∧ 1 ≤ 2 * d ∧ ℓ ≤ d := by omega
  have h1 : d ≤ 2 * (d - ℓ) * (2 * d - 1) := by
    have := Nat.mul_le_mul_right (2 * d - 1) (show 2 ≤ 2 * (d - ℓ) by omega)
    omega
  have h2 : d ≤ 2 * ℓ * (2 * d - 1) := by
    have := Nat.mul_le_mul_right (2 * d - 1) (show 2 ≤ 2 * ℓ by omega)
    omega
  have h3 : d ≤ (2 * (d - ℓ) * (2 * d - 1) - d) * k + 2 * ℓ * (2 * d - 1) := by omega
  have h4 : 1 ≤ (d - ℓ) * d := Nat.mul_pos hdℓ hd1
  push_cast [hd1, h2d, hℓd, h1, h2, h3, h4]
  ring

/-- As $k \to \infty$ (with $1 \le d - \ell$ and $1 \le \ell$), the average stabilizer weight of
`outerOverlappedShorCSS k d ℓ` converges to
$\frac{2(d - \ell)(2d - 1) - d}{(d - \ell)d - 1}$. -/
theorem tendsto_outerAvgStabilizerWeight_atTop {d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    Filter.Tendsto (fun k : ℕ ↦ (cssAvgStabilizerWeight (outerOverlappedShorCSS k d ℓ) : ℝ))
      Filter.atTop
      (nhds ((2 * (d - ℓ : ℝ) * (2 * (d : ℝ) - 1) - (d : ℝ)) /
        ((d - ℓ : ℝ) * (d : ℝ) - 1))) := by
  have ⟨hd, hℓd⟩ : 2 ≤ d ∧ ℓ ≤ d := by omega
  have hC : (d - ℓ : ℝ) * (d : ℝ) - 1 ≠ 0 := by
    have h1 : (1 : ℝ) ≤ (d - ℓ : ℝ) := by
      have hcast : (1 : ℝ) ≤ ((d - ℓ : ℕ) : ℝ) := by exact_mod_cast hdℓ
      rwa [Nat.cast_sub hℓd] at hcast
    have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
  have hlim := tendsto_linear_div_linear_atTop
    (2 * (d - ℓ : ℝ) * (2 * (d : ℝ) - 1) - (d : ℝ))
    (2 * (ℓ : ℝ) * (2 * (d : ℝ) - 1) - (d : ℝ))
    ((d - ℓ : ℝ) * (d : ℝ) - 1) ((ℓ : ℝ) * (d : ℝ)) hC
  refine hlim.congr fun k ↦ ?_
  rw [outerAvgStabilizerWeight_eq hdℓ hℓ]
  push_cast
  ring_nf

/-- For any overlap sequence $\ell : \mathbb{N} \to \mathbb{N}$ satisfying
$\ell(d) \le \lfloor d / 2 \rfloor$, as $d \to \infty$, the $k \to \infty$ average stabilizer
weight limit of `outerOverlappedShorCSS` converges to $4$. -/
theorem tendsto_outerAvgStabilizerWeight_limit_atTop (ℓ : ℕ → ℕ) (hℓ : ∀ d, ℓ d ≤ d / 2) :
    Filter.Tendsto
      (fun d : ℕ ↦
        (2 * ((d : ℝ) - (ℓ d : ℝ)) * (2 * (d : ℝ) - 1) - (d : ℝ)) /
          (((d : ℝ) - (ℓ d : ℝ)) * (d : ℝ) - 1))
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
  field_simp
  ring

/-- At maximal overlap $\ell(d) = \lfloor d / 2 \rfloor$, as $d \to \infty$, the $k \to \infty$
average stabilizer weight limit of `outerOverlappedShorCSS` converges to $4$. -/
theorem tendsto_outerAvgStabilizerWeight_limit_half_atTop :
    Filter.Tendsto
      (fun d : ℕ ↦
        (2 * ((d : ℝ) - ((d / 2 : ℕ) : ℝ)) * (2 * (d : ℝ) - 1) - (d : ℝ)) /
          (((d : ℝ) - ((d / 2 : ℕ) : ℝ)) * (d : ℝ) - 1))
      Filter.atTop (nhds 4) :=
  tendsto_outerAvgStabilizerWeight_limit_atTop (fun d ↦ d / 2) (fun _ ↦ le_rfl)

end Papers.arxiv_2510_21030
