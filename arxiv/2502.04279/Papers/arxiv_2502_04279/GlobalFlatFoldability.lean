module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas C. Hull, Marcus Michelen, Corrine
   Yap, "On random locally flat-foldable origami", arXiv:2502.04279,
   https://arxiv.org/abs/2502.04279. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.OrigamiFlatFold.Basic
public import PaperLib.Combinatorics.OrigamiFlatFold.StampGrid
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2502_04279.SquareTwistAndGrid

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global vs. Local Flat-Foldability on the Square Grid

Formalizes Section 5 (`\label{sec:global}`, `main.tex:634-726`) and Theorem
`\label{thm:globalff-square}` (`main.tex:177-179`) of Hull, Michelen, and Yap
(`arXiv:2502.04279v1`):

- **Justin's `2 × 5` counterexample (`\label{fig:2x5}`)**: `justinPattern` is locally
  flat-foldable (`isLocallyMaekawaGrid_justinPattern`) yet not globally flat-foldable
  (`not_isFoldableStampGrid_justinPattern`).
- **Subgrid restriction and neighborhood extension (`\label{lem:extendingLFF}`)**: restricting
  an `m × n` MV assignment to an `a × b` subgrid preserves both `IsLocallyMaekawaGrid` and
  `IsFoldableStampGrid`, and any locally valid `τ` on `T` extends inside `N(T)` to match any
  locally valid `σ` outside `subgridNeighborCreases` (`extendingLFF`).
- **Exponential upper bound (`\label{lem:globalff}`)**: via a bijective coordinate-shear map on
  `(Fin (m - 1) × Fin n) ⊕ Fin (n - 1)`, the fraction of globally flat-foldable configurations
  on `S_{m,n}` (`3 ≤ m`, `6 ≤ n`) is at most
  `(1 - 2 ^ (-9)) ^ ((m / 3) * (n / 6)) ≤ exp (-c * m * n)` for `c = 1 / 28160`
  (`prob_isFoldableStampGrid_le_exp`).
- **Asymptotic limit (`\label{thm:globalff-square}`)**: seam-factor submultiplicativity
  (`stampGridFoldCount_add_left_le`, `stampGridFoldCount_add_right_le`), the boustrophedon lower
  bound (`one_le_stampGridFoldCount`), a two-dimensional Fekete lemma (`fekete_two_dim`), and
  existence of a positive exponential decay rate `c > 0` (`globalff_square_limit`).

## Main declarations

- `Papers.arxiv_2502_04279.justinPattern`,
  `Papers.arxiv_2502_04279.isLocallyMaekawaGrid_justinPattern`,
  `Papers.arxiv_2502_04279.not_isFoldableStampGrid_justinPattern`.
- `Papers.arxiv_2502_04279.subgridCrease`,
  `Papers.arxiv_2502_04279.isLocallyMaekawaGrid_subgridCrease`,
  `Papers.arxiv_2502_04279.isFoldableStampGrid_subgridCrease`,
  `Papers.arxiv_2502_04279.subgridNeighborCreases`,
  `Papers.arxiv_2502_04279.extendingLFF`.
- `Papers.arxiv_2502_04279.prob_isFoldableStampGrid_le_exp`,
  `Papers.arxiv_2502_04279.lem_globalff`.
- `Papers.arxiv_2502_04279.stampGridFoldCount_literal_submultiplicativity_counterexample`,
  `Papers.arxiv_2502_04279.stampGridFoldCount_add_left_le`,
  `Papers.arxiv_2502_04279.stampGridFoldCount_add_right_le`,
  `Papers.arxiv_2502_04279.one_le_stampGridFoldCount`,
  `Papers.arxiv_2502_04279.globalff_square_limit`,
  `Papers.arxiv_2502_04279.thm_globalff_square`.

## Source correspondence

- `\label{fig:2x5}` Remark (`main.tex:646-648`): `justinPattern`,
  `isLocallyMaekawaGrid_justinPattern`, `not_isFoldableStampGrid_justinPattern`
- `\label{lem:extendingLFF}`: `subgridNeighborCreases`, `extendingLFF`
- `\label{lem:globalff}`: `prob_isFoldableStampGrid_le_exp`, `lem_globalff`
- `\label{thm:globalff-square}`: `globalff_square_limit`, `thm_globalff_square`

## Formalization notes

- In `\label{lem:globalff}` (`main.tex:706-708`), the probability that a `2 × 5` subgrid of a
  uniformly random locally flat-foldable configuration equals Justin's pattern is `2 ^ (-9)`
  (since `S_{2,5}` has `2 * 5 - 1 = 9` independent local Maekawa degrees of freedom), rather than
  `2 ^ (-10)` as printed in `main.tex:706`.
- In `main.tex:716`, literal submultiplicativity `a_{m + m', n} ≤ a_{m, n} * a_{m', n}` fails at
  `m = m' = n = 1` (`stampGridFoldCount_literal_submultiplicativity_counterexample`), because the
  `n` seam creases between the two halves give `a_{m + m', n} ≤ 2 ^ n * a_{m, n} * a_{m', n}`
  (`stampGridFoldCount_add_left_le`); normalizing by `2 ^ (m + n)` restores exact 2D
  submultiplicativity.
-/

public section

namespace Papers.arxiv_2502_04279

open Finset Filter OrigamiFlatFold ProbabilityTheory
open scoped Topology

/-! ### 5.1 Justin's `2 × 5` locally flat-foldable, non-foldable pattern (`\label{fig:2x5}`) -/

/-- Justin's `2 × 5` mountain-valley assignment (`\label{fig:2x5}`): row `0` vertical creases are
all valleys, the horizontal crease is mountain at column `2` and valley elsewhere, and row `1`
vertical creases are mountain at columns `0, 3` and valley at columns `1, 2`. -/
def justinPattern : MVAssignment (StampCrease 2 5)
  | .horiz _ c => if c.1 = 2 then .mountain else .valley
  | .vert r c => if r.1 = 1 ∧ (c.1 = 0 ∨ c.1 = 3) then .mountain else .valley

lemma justinPattern_def :
    justinPattern = fun
      | .horiz _ c => if c.1 = 2 then .mountain else .valley
      | .vert r c => if r.1 = 1 ∧ (c.1 = 0 ∨ c.1 = 3) then .mountain else .valley := by rfl

@[simp, grind =]
lemma justinPattern_horiz (r : Fin 1) (c : Fin 5) :
    justinPattern (.horiz r c) = if c.1 = 2 then .mountain else .valley := by rfl

@[simp, grind =]
lemma justinPattern_vert (r : Fin 2) (c : Fin 4) :
    justinPattern (.vert r c) = if r.1 = 1 ∧ (c.1 = 0 ∨ c.1 = 3) then .mountain else .valley := by
  rfl

/-- Justin's `2 × 5` pattern satisfies the local Maekawa--Justin condition at all `4` interior
vertices (`\label{fig:2x5}`). -/
theorem isLocallyMaekawaGrid_justinPattern : IsLocallyMaekawaGrid justinPattern := by
  rw [isLocallyMaekawaGrid_iff]
  intro r c
  rw [MVAssignment.satisfiesMaekawa_fin_four_iff_prod_toInt_eq_neg_one, Fin.prod_univ_four,
    stampVertexMV_zero, stampVertexMV_one, stampVertexMV_two, stampVertexMV_three]
  fin_cases r; fin_cases c <;> decide

private lemma lt_of_not_lt_ne_fin {N : ℕ} {x y : Fin N} (h : ¬ x < y) (hne : x ≠ y) : y < x :=
  lt_of_le_of_ne (not_lt.mp h) hne.symm

private lemma intervalsCross_of_chain_fin {N : ℕ} {a b c d : Fin N}
    (h1 : a < b) (h2 : b < c) (h3 : c < d) : IntervalsCross a c b d := by
  rw [intervalsCross_iff, min_eq_left (h1.trans h2).le, max_eq_right (h1.trans h2).le,
    min_eq_left (h2.trans h3).le, max_eq_right (h2.trans h3).le]
  exact Or.inl ⟨h1, h2, h3⟩

/-- Justin's `2 × 5` pattern is not globally flat-foldable (`\label{fig:2x5}`). -/
theorem not_isFoldableStampGrid_justinPattern : ¬ IsFoldableStampGrid justinPattern := by
  rw [isFoldableStampGrid_iff]
  rintro ⟨σ, hσ⟩
  let a : Fin 5 → Fin 10 := fun c ↦ σ (0, c)
  let b : Fin 5 → Fin 10 := fun c ↦ σ (1, c)
  have hne_a : ∀ {c₁ c₂ : Fin 5}, c₁ ≠ c₂ → a c₁ ≠ a c₂ := fun h hσeq ↦
    h (congrArg Prod.snd (σ.injective hσeq))
  have hne_b : ∀ {c₁ c₂ : Fin 5}, c₁ ≠ c₂ → b c₁ ≠ b c₂ := fun h hσeq ↦
    h (congrArg Prod.snd (σ.injective hσeq))
  have hne_ab : ∀ (c₁ c₂ : Fin 5), a c₁ ≠ b c₂ := fun c₁ c₂ hσeq ↦ by
    have := congrArg Prod.fst (σ.injective hσeq)
    simp at this
  have h_h0 : ¬ a 0 < b 0 := by simpa [a, b] using (hσ.horiz_lt_iff 0 0).not.mp (by decide)
  have hb0a0 : b 0 < a 0 := lt_of_not_lt_ne_fin h_h0 (hne_ab 0 0)
  have ha1b1 : a 1 < b 1 := by simpa [a, b] using (hσ.horiz_lt_iff 0 1).mp (by decide)
  have ha2b2 : a 2 < b 2 := by simpa [a, b] using (hσ.horiz_lt_iff 0 2).mp (by decide)
  have ha3b3 : a 3 < b 3 := by simpa [a, b] using (hσ.horiz_lt_iff 0 3).mp (by decide)
  have h_h4 : ¬ a 4 < b 4 := by simpa [a, b] using (hσ.horiz_lt_iff 0 4).not.mp (by decide)
  have hb4a4 : b 4 < a 4 := lt_of_not_lt_ne_fin h_h4 (hne_ab 4 4)
  have h_v00 : ¬ a 0 < a 1 := by simpa [a] using (hσ.vert_lt_iff 0 0).not.mp (by decide)
  have ha1a0 : a 1 < a 0 := lt_of_not_lt_ne_fin h_v00 (hne_a (by decide))
  have ha1a2 : a 1 < a 2 := by simpa [a] using (hσ.vert_lt_iff 0 1).mp (by decide)
  have h_v02 : ¬ a 2 < a 3 := by simpa [a] using (hσ.vert_lt_iff 0 2).not.mp (by decide)
  have ha3a2 : a 3 < a 2 := lt_of_not_lt_ne_fin h_v02 (hne_a (by decide))
  have ha3a4 : a 3 < a 4 := by simpa [a] using (hσ.vert_lt_iff 0 3).mp (by decide)
  have h_v10 : ¬ b 0 < b 1 := by simpa [b] using (hσ.vert_lt_iff 1 0).not.mp (by decide)
  have hb1b0 : b 1 < b 0 := lt_of_not_lt_ne_fin h_v10 (hne_b (by decide))
  have h_v11 : ¬ b 1 < b 2 := by simpa [b] using (hσ.vert_lt_iff 1 1).not.mp (by decide)
  have hb2b1 : b 2 < b 1 := lt_of_not_lt_ne_fin h_v11 (hne_b (by decide))
  have hb2b3 : b 2 < b 3 := by simpa [b] using (hσ.vert_lt_iff 1 2).mp (by decide)
  have hb3b4 : b 3 < b 4 := by simpa [b] using (hσ.vert_lt_iff 1 3).mp (by decide)
  have hnc_h13 : ¬ IntervalsCross (a 1) (b 1) (a 3) (b 3) :=
    hσ.not_intervalsCross_horiz 0 0 1 3 rfl
  have hnc_va13 : ¬ IntervalsCross (a 1) (a 2) (a 3) (a 4) :=
    hσ.not_intervalsCross_vert 0 0 1 3 rfl
  have hnc_va02 : ¬ IntervalsCross (a 0) (a 1) (a 2) (a 3) :=
    hσ.not_intervalsCross_vert 0 0 0 2 rfl
  have hnc_vb02 : ¬ IntervalsCross (b 0) (b 1) (b 2) (b 3) :=
    hσ.not_intervalsCross_vert 1 1 0 2 rfl
  rcases lt_or_gt_of_ne (hne_b (by decide : (3 : Fin 5) ≠ 1)) with hb3b1 | hb1b3
  · have hb3b1' : b 3 < b 1 := hb3b1
    have ha1b3 : a 1 < b 3 := ha1a2.trans (ha2b2.trans hb2b3)
    have ha1a3 : a 1 < a 3 := by
      rcases lt_or_gt_of_ne (hne_a (by decide : (1 : Fin 5) ≠ 3)) with h | h
      · exact h
      · exact absurd (intervalsCross_symm (intervalsCross_of_chain_fin h ha1b3 hb3b1')) hnc_h13
    have ha4a2 : a 4 < a 2 := by
      rcases lt_or_gt_of_ne (hne_a (by decide : (4 : Fin 5) ≠ 2)) with h | h
      · exact h
      · exact absurd (intervalsCross_of_chain_fin ha1a3 ha3a2 h) hnc_va13
    have hb4b3 : b 4 < b 3 := hb4a4.trans (ha4a2.trans (ha2b2.trans hb2b3))
    exact lt_asymm hb3b4 hb4b3
  · rcases lt_or_gt_of_ne (hne_b (by decide : (0 : Fin 5) ≠ 3)) with hb0b3 | hb3b0
    · have ha3b1 : a 3 < b 1 := ha3a2.trans (ha2b2.trans hb2b1)
      have ha3a1 : a 3 < a 1 := by
        rcases lt_or_gt_of_ne (hne_a (by decide : (3 : Fin 5) ≠ 1)) with h | h
        · exact h
        · exact absurd (intervalsCross_of_chain_fin h ha3b1 (hb1b0.trans hb0b3)) hnc_h13
      have ha2a0 : a 2 < a 0 := ha2b2.trans (hb2b1.trans (hb1b0.trans hb0a0))
      have hcr : IntervalsCross (a 0) (a 1) (a 2) (a 3) := by
        rw [intervalsCross_comm_left, intervalsCross_comm_right (a 1) (a 0)]
        exact intervalsCross_symm (intervalsCross_of_chain_fin ha3a1 ha1a2 ha2a0)
      exact hnc_va02 hcr
    · have hcr : IntervalsCross (b 0) (b 1) (b 2) (b 3) := by
        rw [intervalsCross_comm_left]
        exact intervalsCross_symm (intervalsCross_of_chain_fin hb2b1 hb1b3 hb3b0)
      exact hnc_vb02 hcr

/-! ### 5.2 Subgrid restriction and neighborhood extension (`\label{lem:extendingLFF}`) -/

/-- Restrict an MV assignment `f` on `S_{m,n}` to the `a × b` subgrid anchored at `(r₀, c₀)`. -/
def subgridCrease {m n a b : ℕ} (r₀ c₀ : ℕ) (hr : r₀ + a ≤ m) (hc : c₀ + b ≤ n)
    (f : MVAssignment (StampCrease m n)) : MVAssignment (StampCrease a b)
  | .horiz r c => f (.horiz ⟨r₀ + r.1, by omega⟩ ⟨c₀ + c.1, by omega⟩)
  | .vert r c => f (.vert ⟨r₀ + r.1, by omega⟩ ⟨c₀ + c.1, by omega⟩)

lemma subgridCrease_def {m n a b : ℕ} (r₀ c₀ : ℕ) (hr : r₀ + a ≤ m) (hc : c₀ + b ≤ n)
    (f : MVAssignment (StampCrease m n)) :
    subgridCrease r₀ c₀ hr hc f = fun
      | .horiz r c => f (.horiz ⟨r₀ + r.1, by omega⟩ ⟨c₀ + c.1, by omega⟩)
      | .vert r c => f (.vert ⟨r₀ + r.1, by omega⟩ ⟨c₀ + c.1, by omega⟩) := by rfl

@[simp, grind =]
lemma subgridCrease_horiz {m n a b : ℕ} (r₀ c₀ : ℕ) (hr : r₀ + a ≤ m) (hc : c₀ + b ≤ n)
    (f : MVAssignment (StampCrease m n)) (r : Fin (a - 1)) (c : Fin b) :
    subgridCrease r₀ c₀ hr hc f (.horiz r c) =
      f (.horiz ⟨r₀ + r.1, by omega⟩ ⟨c₀ + c.1, by omega⟩) := by rfl

@[simp, grind =]
lemma subgridCrease_vert {m n a b : ℕ} (r₀ c₀ : ℕ) (hr : r₀ + a ≤ m) (hc : c₀ + b ≤ n)
    (f : MVAssignment (StampCrease m n)) (r : Fin a) (c : Fin (b - 1)) :
    subgridCrease r₀ c₀ hr hc f (.vert r c) =
      f (.vert ⟨r₀ + r.1, by omega⟩ ⟨c₀ + c.1, by omega⟩) := by rfl

@[simp]
lemma subgridCrease_flip {m n a b : ℕ} (r₀ c₀ : ℕ) (hr : r₀ + a ≤ m) (hc : c₀ + b ≤ n)
    (f : MVAssignment (StampCrease m n)) :
    subgridCrease r₀ c₀ hr hc f.flip = (subgridCrease r₀ c₀ hr hc f).flip := by
  ext e; cases e <;> simp

/-- Subgrid restriction preserves `IsLocallyMaekawaGrid`. -/
theorem isLocallyMaekawaGrid_subgridCrease {m n a b : ℕ} (r₀ c₀ : ℕ)
    (hr : r₀ + a ≤ m) (hc : c₀ + b ≤ n) {f : MVAssignment (StampCrease m n)}
    (hf : IsLocallyMaekawaGrid f) :
    IsLocallyMaekawaGrid (subgridCrease r₀ c₀ hr hc f) := by
  rw [isLocallyMaekawaGrid_iff] at hf ⊢
  intro r c
  have hEq : stampVertexMV (subgridCrease r₀ c₀ hr hc f) r c =
      stampVertexMV f ⟨r₀ + r.1, by omega⟩ ⟨c₀ + c.1, by omega⟩ := by
    ext i; fin_cases i
    · change stampVertexMV (subgridCrease r₀ c₀ hr hc f) r c 0 =
        stampVertexMV f ⟨r₀ + r.1, by omega⟩ ⟨c₀ + c.1, by omega⟩ 0
      simp only [stampVertexMV_zero, subgridCrease_horiz]
    · change stampVertexMV (subgridCrease r₀ c₀ hr hc f) r c 1 =
        stampVertexMV f ⟨r₀ + r.1, by omega⟩ ⟨c₀ + c.1, by omega⟩ 1
      simp only [stampVertexMV_one, subgridCrease_vert]
    · change stampVertexMV (subgridCrease r₀ c₀ hr hc f) r c 2 =
        stampVertexMV f ⟨r₀ + r.1, by omega⟩ ⟨c₀ + c.1, by omega⟩ 2
      simp only [stampVertexMV_two, subgridCrease_horiz]
      congr 2
    · change stampVertexMV (subgridCrease r₀ c₀ hr hc f) r c 3 =
        stampVertexMV f ⟨r₀ + r.1, by omega⟩ ⟨c₀ + c.1, by omega⟩ 3
      simp only [stampVertexMV_three, subgridCrease_vert]
      congr 2
  rw [hEq]
  exact hf ⟨r₀ + r.1, by omega⟩ ⟨c₀ + c.1, by omega⟩

private lemma subgridFace_injective {m n a b : ℕ} (r₀ c₀ : ℕ)
    (hr : r₀ + a ≤ m) (hc : c₀ + b ≤ n) :
    Function.Injective (fun p : Fin a × Fin b ↦
      ((⟨r₀ + p.1.1, by omega⟩, ⟨c₀ + p.2.1, by omega⟩) : Fin m × Fin n)) := by
  intro p₁ p₂ h
  simp only [Prod.mk.injEq, Fin.mk.injEq] at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private lemma neg_one_pow_add_offset (r₀ c₀ k : ℕ) (hparity : (r₀ + c₀) % 2 = 0) :
    (-1 : ℤ) ^ (r₀ + c₀ + k) = (-1 : ℤ) ^ k := by
  have hev : Even (r₀ + c₀) := Nat.even_iff.mpr hparity
  rw [pow_add, hev.neg_one_pow, one_mul]

private lemma neg_one_pow_add_offset_odd (r₀ c₀ k : ℕ) (hparity : (r₀ + c₀) % 2 = 1) :
    (-1 : ℤ) ^ (r₀ + c₀ + k) = -(-1 : ℤ) ^ k := by
  have hodd : Odd (r₀ + c₀) := Nat.odd_iff.mpr hparity
  rw [pow_add, hodd.neg_one_pow, neg_one_mul]

/-- Subgrid restriction preserves `IsFoldableStampGrid` (adjusting layering orientation when
`(r₀ + c₀) % 2 = 1`). -/
theorem isFoldableStampGrid_subgridCrease {m n a b : ℕ} (r₀ c₀ : ℕ)
    (hr : r₀ + a ≤ m) (hc : c₀ + b ≤ n) {f : MVAssignment (StampCrease m n)}
    (hf : IsFoldableStampGrid f) :
    IsFoldableStampGrid (subgridCrease r₀ c₀ hr hc f) := by
  rw [isFoldableStampGrid_iff] at hf
  obtain ⟨σ, hσ⟩ := hf
  let ι : Fin a × Fin b → Fin m × Fin n := fun p ↦
    (⟨r₀ + p.1.1, by omega⟩, ⟨c₀ + p.2.1, by omega⟩)
  have hι_inj : Function.Injective ι := subgridFace_injective r₀ c₀ hr hc
  let S : Finset (Fin (m * n)) := Finset.univ.image (fun p ↦ σ (ι p))
  have hS_card : S.card = a * b := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ hι_inj (σ.injective h)),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  let e : Fin (a * b) ≃o S := S.orderIsoOfFin hS_card
  let τFun : Fin a × Fin b → Fin (a * b) := fun p ↦
    e.symm ⟨σ (ι p), Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
  have hτ_inj : Function.Injective τFun := fun p₁ p₂ h ↦ by
    have h1 := congrArg (fun x ↦ (e x).1) h
    simp only [τFun, OrderIso.apply_symm_apply] at h1
    exact hι_inj (σ.injective h1)
  let τ : (Fin a × Fin b) ≃ Fin (a * b) :=
    Equiv.ofBijective τFun
      ((Fintype.bijective_iff_injective_and_card τFun).mpr ⟨hτ_inj, by simp⟩)
  have hτ_lt : ∀ p q : Fin a × Fin b, τ p < τ q ↔ σ (ι p) < σ (ι q) := fun p q ↦ by
    change τFun p < τFun q ↔ _
    rw [← e.lt_iff_lt]
    simp only [τFun, OrderIso.apply_symm_apply, Subtype.mk_lt_mk]
  have hmono_e : StrictMono (fun k : Fin (a * b) ↦ (e k).1) := fun _ _ h ↦ e.lt_iff_lt.mpr h
  have hτ_nc : ∀ p₁ p₂ q₁ q₂ : Fin a × Fin b,
      IntervalsCross (τ p₁) (τ p₂) (τ q₁) (τ q₂) ↔
        IntervalsCross (σ (ι p₁)) (σ (ι p₂)) (σ (ι q₁)) (σ (ι q₂)) := fun p₁ p₂ q₁ q₂ ↦ by
    have he := intervalsCross_map_iff hmono_e (τ p₁) (τ p₂) (τ q₁) (τ q₂)
    simpa [τ, τFun] using he.symm
  have hnc_horiz : ∀ (r₁ r₂ : Fin (a - 1)) (c₁ c₂ : Fin b), r₁.1 % 2 = r₂.1 % 2 →
      ¬ IntervalsCross (τ (⟨r₁.1, by omega⟩, c₁)) (τ (⟨r₁.1 + 1, by omega⟩, c₁))
        (τ (⟨r₂.1, by omega⟩, c₂)) (τ (⟨r₂.1 + 1, by omega⟩, c₂)) := by
    intro r₁ r₂ c₁ c₂ hmod
    rw [hτ_nc]
    have h1 := hσ.not_intervalsCross_horiz ⟨r₀ + r₁.1, by omega⟩ ⟨r₀ + r₂.1, by omega⟩
      ⟨c₀ + c₁.1, by omega⟩ ⟨c₀ + c₂.1, by omega⟩ (by simp; omega)
    simpa [ι, Nat.add_assoc] using h1
  have hnc_vert : ∀ (r₁ r₂ : Fin a) (c₁ c₂ : Fin (b - 1)), c₁.1 % 2 = c₂.1 % 2 →
      ¬ IntervalsCross (τ (r₁, ⟨c₁.1, by omega⟩)) (τ (r₁, ⟨c₁.1 + 1, by omega⟩))
        (τ (r₂, ⟨c₂.1, by omega⟩)) (τ (r₂, ⟨c₂.1 + 1, by omega⟩)) := by
    intro r₁ r₂ c₁ c₂ hmod
    rw [hτ_nc]
    have h1 := hσ.not_intervalsCross_vert ⟨r₀ + r₁.1, by omega⟩ ⟨r₀ + r₂.1, by omega⟩
      ⟨c₀ + c₁.1, by omega⟩ ⟨c₀ + c₂.1, by omega⟩ (by simp; omega)
    simpa [ι, Nat.add_assoc] using h1
  rcases Nat.mod_two_eq_zero_or_one (r₀ + c₀) with hpar | hpar
  · refine ⟨τ, IsStampGridLayering.mk_of_conditions ?_ ?_ hnc_horiz hnc_vert⟩
    · intro r c
      rw [hτ_lt, subgridCrease_horiz]
      have h0 := hσ.horiz_lt_iff ⟨r₀ + r.1, by omega⟩ ⟨c₀ + c.1, by omega⟩
      have h1 : (⟨(r₀ + r.1) + 1, by omega⟩ : Fin m) = ⟨r₀ + (r.1 + 1), by omega⟩ :=
        Fin.ext (Nat.add_assoc _ _ _)
      have hpow : (-1 : ℤ) ^ ((r₀ + r.1) + (c₀ + c.1)) = (-1 : ℤ) ^ (r.1 + c.1) := by
        rw [show (r₀ + r.1) + (c₀ + c.1) = r₀ + c₀ + (r.1 + c.1) by omega]
        exact neg_one_pow_add_offset r₀ c₀ (r.1 + c.1) hpar
      rw [h1, hpow] at h0
      simpa [ι] using h0
    · intro r c
      rw [hτ_lt, subgridCrease_vert]
      have h0 := hσ.vert_lt_iff ⟨r₀ + r.1, by omega⟩ ⟨c₀ + c.1, by omega⟩
      have h1 : (⟨(c₀ + c.1) + 1, by omega⟩ : Fin n) = ⟨c₀ + (c.1 + 1), by omega⟩ :=
        Fin.ext (Nat.add_assoc _ _ _)
      have hpow : (-1 : ℤ) ^ ((r₀ + r.1) + (c₀ + c.1)) = (-1 : ℤ) ^ (r.1 + c.1) := by
        rw [show (r₀ + r.1) + (c₀ + c.1) = r₀ + c₀ + (r.1 + c.1) by omega]
        exact neg_one_pow_add_offset r₀ c₀ (r.1 + c.1) hpar
      rw [h1, hpow] at h0
      simpa [ι] using h0
  · rw [← isFoldableStampGrid_flip_iff]
    refine ⟨τ, IsStampGridLayering.mk_of_conditions ?_ ?_ hnc_horiz hnc_vert⟩
    · intro r c
      rw [hτ_lt, MVAssignment.flip_apply, subgridCrease_horiz, CreaseSign.toInt_flip]
      have h0 := hσ.horiz_lt_iff ⟨r₀ + r.1, by omega⟩ ⟨c₀ + c.1, by omega⟩
      have h1 : (⟨(r₀ + r.1) + 1, by omega⟩ : Fin m) = ⟨r₀ + (r.1 + 1), by omega⟩ :=
        Fin.ext (Nat.add_assoc _ _ _)
      have hpow : (-1 : ℤ) ^ ((r₀ + r.1) + (c₀ + c.1)) = -(-1 : ℤ) ^ (r.1 + c.1) := by
        rw [show (r₀ + r.1) + (c₀ + c.1) = r₀ + c₀ + (r.1 + c.1) by omega]
        exact neg_one_pow_add_offset_odd r₀ c₀ (r.1 + c.1) hpar
      rw [h1, hpow] at h0
      simpa [ι, mul_neg, neg_mul] using h0
    · intro r c
      rw [hτ_lt, MVAssignment.flip_apply, subgridCrease_vert, CreaseSign.toInt_flip]
      have h0 := hσ.vert_lt_iff ⟨r₀ + r.1, by omega⟩ ⟨c₀ + c.1, by omega⟩
      have h1 : (⟨(c₀ + c.1) + 1, by omega⟩ : Fin n) = ⟨c₀ + (c.1 + 1), by omega⟩ :=
        Fin.ext (Nat.add_assoc _ _ _)
      have hpow : (-1 : ℤ) ^ ((r₀ + r.1) + (c₀ + c.1)) = -(-1 : ℤ) ^ (r.1 + c.1) := by
        rw [show (r₀ + r.1) + (c₀ + c.1) = r₀ + c₀ + (r.1 + c.1) by omega]
        exact neg_one_pow_add_offset_odd r₀ c₀ (r.1 + c.1) hpar
      rw [h1, hpow] at h0
      simpa [ι, mul_neg, neg_mul] using h0

/-- Predicate selecting faces `(r, c)` inside the `a × b` subgrid `T` anchored at `(r₀, c₀)`. -/
def inSubgridFaces (r₀ c₀ a b : ℕ) {m n : ℕ} (p : Fin m × Fin n) : Prop :=
  r₀ ≤ p.1.1 ∧ p.1.1 < r₀ + a ∧ c₀ ≤ p.2.1 ∧ p.2.1 < c₀ + b

lemma inSubgridFaces_def (r₀ c₀ a b : ℕ) {m n : ℕ} (p : Fin m × Fin n) :
    inSubgridFaces r₀ c₀ a b p ↔
      r₀ ≤ p.1.1 ∧ p.1.1 < r₀ + a ∧ c₀ ≤ p.2.1 ∧ p.2.1 < c₀ + b := Iff.rfl

/-- Predicate selecting faces inside the closed `1`-neighborhood `N(T)` of `T`. -/
def inSubgridNbhdFaces (r₀ c₀ a b : ℕ) {m n : ℕ} (p : Fin m × Fin n) : Prop :=
  r₀ ≤ p.1.1 + 1 ∧ p.1.1 ≤ r₀ + a ∧ c₀ ≤ p.2.1 + 1 ∧ p.2.1 ≤ c₀ + b

lemma inSubgridNbhdFaces_def (r₀ c₀ a b : ℕ) {m n : ℕ} (p : Fin m × Fin n) :
    inSubgridNbhdFaces r₀ c₀ a b p ↔
      r₀ ≤ p.1.1 + 1 ∧ p.1.1 ≤ r₀ + a ∧ c₀ ≤ p.2.1 + 1 ∧ p.2.1 ≤ c₀ + b := Iff.rfl

/-- Decidability of `inSubgridFaces`. -/
instance instDecidablePredInSubgridFaces (r₀ c₀ a b m n : ℕ) :
    DecidablePred (inSubgridFaces r₀ c₀ a b (m := m) (n := n)) := fun p ↦
  decidable_of_iff (r₀ ≤ p.1.1 ∧ p.1.1 < r₀ + a ∧ c₀ ≤ p.2.1 ∧ p.2.1 < c₀ + b)
    (inSubgridFaces_def r₀ c₀ a b p).symm

/-- Creases of `S_{m,n}` incident to at least one face of the `a × b` subgrid `T` at `(r₀, c₀)`
(every such crease has both endpoints in `N(T)`). -/
def subgridNeighborCreases {m n : ℕ} (r₀ c₀ a b : ℕ) : Finset (StampCrease m n) :=
  Finset.univ.filter fun e ↦
    ∃ p : Fin m × Fin n, inSubgridFaces r₀ c₀ a b p ∧ e ∈ stampFaceBoundary m n p

@[simp, grind =]
lemma mem_subgridNeighborCreases_iff {m n : ℕ} (r₀ c₀ a b : ℕ) (e : StampCrease m n) :
    e ∈ subgridNeighborCreases (m := m) (n := n) r₀ c₀ a b ↔
      ∃ p : Fin m × Fin n, inSubgridFaces r₀ c₀ a b p ∧ e ∈ stampFaceBoundary m n p := by
  simp [subgridNeighborCreases]

/-- Every crease in `subgridNeighborCreases` connects two faces of the closed `1`-neighborhood
`N(T)`. -/
theorem inSubgridNbhdFaces_of_mem_subgridNeighborCreases {m n : ℕ} {r₀ c₀ a b : ℕ}
    {e : StampCrease m n} (he : e ∈ subgridNeighborCreases (m := m) (n := n) r₀ c₀ a b)
    {q : Fin m × Fin n} (hq : e ∈ stampFaceBoundary m n q) :
    inSubgridNbhdFaces r₀ c₀ a b q := by
  rw [mem_subgridNeighborCreases_iff] at he
  obtain ⟨p, hp, hpe⟩ := he
  rw [inSubgridFaces_def] at hp
  rw [inSubgridNbhdFaces_def]
  cases e with
  | horiz r c =>
    rw [mem_stampFaceBoundary_horiz] at hpe hq
    rcases hpe with rfl | rfl <;> rcases hq with rfl | rfl <;> dsimp only at hp ⊢ <;>
      exact ⟨by omega, by omega, by omega, by omega⟩
  | vert r c =>
    rw [mem_stampFaceBoundary_vert] at hpe hq
    rcases hpe with rfl | rfl <;> rcases hq with rfl | rfl <;> dsimp only at hp ⊢ <;>
      exact ⟨by omega, by omega, by omega, by omega⟩

/-- **Local flat-foldability extension lemma** (`\label{lem:extendingLFF}`): for any `a × b`
subgrid `T` (`1 ≤ a`, `1 ≤ b`, `r₀ + a ≤ m`, `c₀ + b ≤ n`) and any locally valid assignments
`σ` on `S_{m,n}` and `τ` on `S_{a,b}`, there exists a locally valid assignment `σ'` on `S_{m,n}`
agreeing with `τ` on `T` and agreeing with `σ` on every crease outside `subgridNeighborCreases`
(in particular, outside `N(T)`). -/
theorem extendingLFF {m n a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (r₀ c₀ : ℕ) (hr : r₀ + a ≤ m) (hc : c₀ + b ≤ n)
    (σ : Subtype (IsLocallyMaekawaGrid (m := m) (n := n)))
    (τ : Subtype (IsLocallyMaekawaGrid (m := a) (n := b))) :
    ∃ σ' : Subtype (IsLocallyMaekawaGrid (m := m) (n := n)),
      subgridCrease r₀ c₀ hr hc σ'.1 = τ.1 ∧
        ∀ e ∉ subgridNeighborCreases (m := m) (n := n) r₀ c₀ a b, σ'.1 e = σ.1 e := by
  let σT : Subtype (IsLocallyMaekawaGrid (m := a) (n := b)) :=
    ⟨subgridCrease r₀ c₀ hr hc σ.1, isLocallyMaekawaGrid_subgridCrease r₀ c₀ hr hc σ.2⟩
  obtain ⟨u₀, hu₀, _⟩ := exists_stampMultiFlip_eq ha hb σT τ
  dsimp only [σT] at hu₀
  let u : Fin m × Fin n → Bool := fun p ↦
    if h : inSubgridFaces r₀ c₀ a b p then
      u₀ (⟨p.1.1 - r₀, by rw [inSubgridFaces_def] at h; omega⟩,
        ⟨p.2.1 - c₀, by rw [inSubgridFaces_def] at h; omega⟩)
    else false
  have hu_in : ∀ (x : Fin a) (y : Fin b),
      u (⟨r₀ + x.1, by omega⟩, ⟨c₀ + y.1, by omega⟩) = u₀ (x, y) := fun x y ↦ by
    have hin : inSubgridFaces r₀ c₀ a b
        ((⟨r₀ + x.1, by omega⟩, ⟨c₀ + y.1, by omega⟩) : Fin m × Fin n) := by
      rw [inSubgridFaces_def]; dsimp only; exact ⟨by omega, by omega, by omega, by omega⟩
    simp only [u, hin, ↓reduceDIte]
    congr 1; exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
  refine ⟨⟨stampMultiFlip u σ.1,
    (isLocallyMaekawaGrid_stampMultiFlip_iff u σ.1).mpr σ.2⟩, ?_, ?_⟩
  · ext e; cases e with
    | horiz r c =>
      simp only [subgridCrease_horiz, stampMultiFlip_horiz]
      have h1 : ((⟨(⟨r₀ + r.1, by omega⟩ : Fin (m - 1)).1, by omega⟩,
          ⟨c₀ + c.1, by omega⟩) : Fin m × Fin n) =
          (⟨r₀ + (⟨r.1, by omega⟩ : Fin a).1, by omega⟩,
          ⟨c₀ + c.1, by omega⟩) := rfl
      have h2 : ((⟨(⟨r₀ + r.1, by omega⟩ : Fin (m - 1)).1 + 1, by omega⟩,
          ⟨c₀ + c.1, by omega⟩) : Fin m × Fin n) =
          (⟨r₀ + (⟨r.1 + 1, by omega⟩ : Fin a).1, by omega⟩,
          ⟨c₀ + c.1, by omega⟩) :=
        Prod.ext (Fin.ext (by simp [Nat.add_assoc])) rfl
      rw [h1, h2, hu_in, hu_in, ← subgridCrease_horiz r₀ c₀ hr hc σ.1 r c,
        ← stampMultiFlip_horiz]
      exact congrFun hu₀ (.horiz r c)
    | vert r c =>
      simp only [subgridCrease_vert, stampMultiFlip_vert]
      have h1 : ((⟨r₀ + r.1, by omega⟩,
          ⟨(⟨c₀ + c.1, by omega⟩ : Fin (n - 1)).1, by omega⟩) : Fin m × Fin n) =
          (⟨r₀ + r.1, by omega⟩, ⟨c₀ + (⟨c.1, by omega⟩ : Fin b).1, by omega⟩) := rfl
      have h2 : ((⟨r₀ + r.1, by omega⟩,
          ⟨(⟨c₀ + c.1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩) : Fin m × Fin n) =
          (⟨r₀ + r.1, by omega⟩, ⟨c₀ + (⟨c.1 + 1, by omega⟩ : Fin b).1, by omega⟩) :=
        Prod.ext rfl (Fin.ext (by simp [Nat.add_assoc]))
      rw [h1, h2, hu_in, hu_in, ← subgridCrease_vert r₀ c₀ hr hc σ.1 r c,
        ← stampMultiFlip_vert]
      exact congrFun hu₀ (.vert r c)
  · intro e he
    rw [mem_subgridNeighborCreases_iff] at he
    push Not at he
    change stampMultiFlip u σ.1 e = σ.1 e
    rw [stampMultiFlip_def]
    have hempty : (Finset.univ.filter fun p : Fin m × Fin n ↦
        u p = true ∧ e ∈ stampFaceBoundary m n p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro p _ ⟨hup, hpe⟩
      by_cases hp : inSubgridFaces r₀ c₀ a b p
      · exact he p hp hpe
      · simp [u, hp] at hup
    simp [hempty]

/-! ### 5.3 Exponential upper bound on global flat-foldability (`\label{lem:globalff}`) -/

private def isShearCoord (m n : ℕ) (r : Fin (m - 1)) (col : Fin n) : Bool :=
  decide ((r.1 + 1) % 3 = 0 ∧ r.1 + 1 < 3 * (m / 3) ∧
    1 ≤ col.1 % 6 ∧ col.1 % 6 ≤ 4 ∧ col.1 / 6 < n / 6)

private def shearMap {m n : ℕ} (hm : 3 ≤ m)
    (g : MVAssignment ((Fin (m - 1) × Fin n) ⊕ Fin (n - 1))) :
    MVAssignment ((Fin (m - 1) × Fin n) ⊕ Fin (n - 1))
  | .inr c => g (.inr c)
  | .inl (r, col) =>
      if h : isShearCoord m n r col = true then
        have hlt : r.1 + 1 < m := by
          simp only [isShearCoord, decide_eq_true_eq] at h
          have := Nat.div_mul_le_self m 3; omega
        have hcol : col.1 - 1 < n - 1 := by
          simp only [isShearCoord, decide_eq_true_eq] at h
          have := Nat.div_add_mod col.1 6
          have := Nat.div_mul_le_self n 6; omega
        ((locallyMaekawaGridEquiv (by omega : 1 ≤ m)).symm g).1
          (.vert ⟨r.1 + 1, hlt⟩ ⟨col.1 - 1, hcol⟩)
      else g (.inl (r, col))

private lemma fourthMaekawaSign_right_injective (a b : CreaseSign) :
    Function.Injective (MVAssignment.fourthMaekawaSign a b) := by
  intro c₁ c₂ hc
  have h := congrArg CreaseSign.toInt hc
  rw [MVAssignment.toInt_fourthMaekawaSign, MVAssignment.toInt_fourthMaekawaSign] at h
  exact CreaseSign.toInt_injective
    (mul_left_cancel₀ (mul_ne_zero a.toInt_ne_zero b.toInt_ne_zero) (neg_inj.mp h))

private lemma injective_shearMap {m n : ℕ} (hm : 3 ≤ m) :
    Function.Injective (shearMap (n := n) hm) := by
  intro g₁ g₂ hΦ
  have hm1 : 1 ≤ m := by omega
  let σ₁ := ((locallyMaekawaGridEquiv hm1).symm g₁).1
  let σ₂ := ((locallyMaekawaGridEquiv hm1).symm g₂).1
  have hinr : ∀ c : Fin (n - 1), g₁ (.inr c) = g₂ (.inr c) := fun c ↦ by
    have h := congrFun hΦ (.inr c)
    simpa [shearMap] using h
  have hrow : ∀ r : ℕ, (hr : r < m) →
      (∀ (r' : Fin (m - 1)), r'.1 < r → ∀ col', g₁ (.inl (r', col')) = g₂ (.inl (r', col'))) ∧
      (∀ (c : Fin (n - 1)), σ₁ (.vert ⟨r, hr⟩ c) = σ₂ (.vert ⟨r, hr⟩ c)) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨fun r' hr' ↦ by omega, fun c ↦ ?_⟩
      simpa [σ₁, σ₂, locallyMaekawaGridEquiv_symm_vert_zero] using hinr c
    | succ r ih =>
      obtain ⟨ih_g, ih_v⟩ := ih (by omega)
      have hrow_g : ∀ col : ℕ, (hcol : col < n) →
          g₁ (.inl (⟨r, by omega⟩, ⟨col, hcol⟩)) = g₂ (.inl (⟨r, by omega⟩, ⟨col, hcol⟩)) := by
        intro col hcol
        induction col with
        | zero =>
          have hs : isShearCoord m n ⟨r, by omega⟩ ⟨0, hcol⟩ = false := by
            simp [isShearCoord]
          have h := congrFun hΦ (.inl (⟨r, by omega⟩, ⟨0, hcol⟩))
          simpa [shearMap, hs] using h
        | succ col ihc =>
          by_cases hs : isShearCoord m n ⟨r, by omega⟩ ⟨col + 1, hcol⟩ = true
          · have hcol_lt : col < n - 1 := by
              have hs' := hs
              simp only [isShearCoord, decide_eq_true_eq] at hs'
              have := Nat.div_add_mod (col + 1) 6
              have := Nat.div_mul_le_self n 6
              omega
            have h := congrFun hΦ (.inl (⟨r, by omega⟩, ⟨col + 1, hcol⟩))
            simp only [shearMap, hs, ↓reduceDIte] at h
            dsimp only [σ₁, σ₂] at h ih_v
            change ((locallyMaekawaGridEquiv hm1).symm g₁).1
                (.vert ⟨(⟨r, by omega⟩ : Fin (m - 1)).1 + 1, hr⟩ ⟨col, hcol_lt⟩) =
              ((locallyMaekawaGridEquiv hm1).symm g₂).1
                (.vert ⟨(⟨r, by omega⟩ : Fin (m - 1)).1 + 1, hr⟩ ⟨col, hcol_lt⟩) at h
            rw [locallyMaekawaGridEquiv_symm_vert_succ,
              locallyMaekawaGridEquiv_symm_vert_succ] at h
            have hleft : g₁ (.inl (⟨r, by omega⟩, ⟨col, by omega⟩)) =
                g₂ (.inl (⟨r, by omega⟩, ⟨col, by omega⟩)) := ihc (by omega)
            have hmid :
                ((locallyMaekawaGridEquiv hm1).symm g₁).1 (.vert ⟨r, by omega⟩ ⟨col, hcol_lt⟩) =
                ((locallyMaekawaGridEquiv hm1).symm g₂).1 (.vert ⟨r, by omega⟩ ⟨col, hcol_lt⟩) :=
              ih_v ⟨col, hcol_lt⟩
            rw [hleft, hmid] at h
            exact fourthMaekawaSign_right_injective _ _ h
          · have h := congrFun hΦ (.inl (⟨r, by omega⟩, ⟨col + 1, hcol⟩))
            simpa [shearMap, hs] using h
      refine ⟨fun r' hr' col' ↦ ?_, fun c ↦ ?_⟩
      · by_cases heq : r'.1 = r
        · rw [show r' = ⟨r, by omega⟩ from Fin.ext heq]
          exact hrow_g col'.1 col'.2
        · exact ih_g r' (by omega) col'
      · dsimp only [σ₁, σ₂] at ih_v ⊢
        rw [locallyMaekawaGridEquiv_symm_vert_succ hm1 g₁ ⟨r, by omega⟩ c,
          locallyMaekawaGridEquiv_symm_vert_succ hm1 g₂ ⟨r, by omega⟩ c]
        dsimp only
        rw [hrow_g c.1 (by omega), hrow_g (c.1 + 1) (by omega), ih_v c]
  ext x
  rcases x with ⟨r, col⟩ | c
  · exact (hrow (m - 1) (by omega)).1 r (by omega) col
  · exact hinr c

private lemma bijective_shearMap {m n : ℕ} (hm : 3 ≤ m) :
    Function.Bijective (shearMap (n := n) hm) :=
  Finite.injective_iff_bijective.mp (injective_shearMap hm)

private def shearBlockCoord {m n : ℕ} (hm : 3 ≤ m) (hn : 6 ≤ n)
    (p : Fin (m / 3) × Fin (n / 6)) (s : Fin 9) :
    (Fin (m - 1) × Fin n) ⊕ Fin (n - 1) :=
  if hs : s.1 < 5 then
    .inl (⟨3 * p.1.1, by omega⟩, ⟨6 * p.2.1 + s.1, by omega⟩)
  else if hp : p.1.1 = 0 then
    .inr ⟨6 * p.2.1 + (s.1 - 5), by omega⟩
  else
    .inl (⟨3 * p.1.1 - 1, by omega⟩, ⟨6 * p.2.1 + (s.1 - 5) + 1, by omega⟩)

private lemma shearBlockCoord_injective {m n : ℕ} (hm : 3 ≤ m) (hn : 6 ≤ n) :
    Function.Injective (fun x : (Fin (m / 3) × Fin (n / 6)) × Fin 9 ↦
      shearBlockCoord hm hn x.1 x.2) := by
  rintro ⟨⟨i₁, j₁⟩, s₁⟩ ⟨⟨i₂, j₂⟩, s₂⟩ h
  dsimp only [shearBlockCoord] at h
  split_ifs at h <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  all_goals
    refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) (Fin.ext ?_) <;> dsimp only <;> omega

private def justinBlockTarget (s : Fin 9) : CreaseSign :=
  if s.1 = 2 then .mountain else .valley

private lemma subgrid_eq_justinPattern_iff {m n : ℕ} (hm : 3 ≤ m) (hn : 6 ≤ n)
    (g : MVAssignment ((Fin (m - 1) × Fin n) ⊕ Fin (n - 1)))
    (p : Fin (m / 3) × Fin (n / 6)) :
    subgridCrease (3 * p.1.1) (6 * p.2.1) (by omega) (by omega)
        ((locallyMaekawaGridEquiv (by omega : 1 ≤ m)).symm g).1 = justinPattern ↔
      ∀ s : Fin 9, shearMap hm g (shearBlockCoord hm hn p s) = justinBlockTarget s := by
  let σ := ((locallyMaekawaGridEquiv (by omega : 1 ≤ m)).symm g).1
  let B : MVAssignment (StampCrease 2 5) :=
    subgridCrease (3 * p.1.1) (6 * p.2.1) (by omega) (by omega) σ
  have hB_loc : IsLocallyMaekawaGrid B := isLocallyMaekawaGrid_subgridCrease _ _ _ _
    ((locallyMaekawaGridEquiv (by omega : 1 ≤ m)).symm g).2
  have hJ_loc := isLocallyMaekawaGrid_justinPattern
  have hshear_horiz : ∀ c : Fin 5,
      shearMap hm g (shearBlockCoord hm hn p ⟨c.1, by omega⟩) = B (.horiz 0 c) := by
    intro c
    have hs : isShearCoord m n ⟨3 * p.1.1, by omega⟩ ⟨6 * p.2.1 + c.1, by omega⟩ = false := by
      simp [isShearCoord]
    simp only [shearBlockCoord, show (⟨c.1, by omega⟩ : Fin 9).1 < 5 from c.2, ↓reduceDIte,
      shearMap, hs, Bool.false_eq_true, B, subgridCrease_horiz]
    exact (locallyMaekawaGridEquiv_symm_horiz (by omega : 1 ≤ m) g _ _).symm
  have hshear_vert : ∀ c : Fin 4,
      shearMap hm g (shearBlockCoord hm hn p ⟨5 + c.1, by omega⟩) = B (.vert 0 c) := by
    intro c
    have hs5 : ¬ (⟨5 + c.1, by omega⟩ : Fin 9).1 < 5 := by simp
    by_cases hp : p.1.1 = 0
    · simp only [shearBlockCoord, hs5, ↓reduceDIte, hp, shearMap, B, subgridCrease_vert]
      dsimp only [σ]
      have h0 : (⟨3 * 0 + (0 : Fin 2).1, by omega⟩ : Fin m) = ⟨0, by omega⟩ := rfl
      rw [h0, locallyMaekawaGridEquiv_symm_vert_zero (by omega : 1 ≤ m) g]
      exact congrArg (fun x ↦ g (.inr x)) (Fin.ext (by dsimp only; omega))
    · have hsc : isShearCoord m n ⟨3 * p.1.1 - 1, by omega⟩
          ⟨6 * p.2.1 + (5 + c.1 - 5) + 1, by omega⟩ = true := by
        simp only [isShearCoord, decide_eq_true_eq]
        have hc4 : c.1 < 4 := c.2
        have hp_lt : p.1.1 < m / 3 := p.1.2
        have hq_lt : p.2.1 < n / 6 := p.2.2
        refine ⟨by omega, by omega, by omega, by omega, by omega⟩
      simp only [shearBlockCoord, hs5, ↓reduceDIte, hp, shearMap, hsc]
      dsimp only [B]
      rw [subgridCrease_vert]
      dsimp only [σ]
      exact congrArg ((locallyMaekawaGridEquiv (by omega : 1 ≤ m)).symm g).1
        (congrArg₂ StampCrease.vert (Fin.ext (by dsimp only; omega))
          (Fin.ext (by dsimp only; omega)))
  constructor
  · intro hBJ s
    change B = justinPattern at hBJ
    by_cases hs : s.1 < 5
    · let c : Fin 5 := ⟨s.1, hs⟩
      have hs' : s = ⟨c.1, by omega⟩ := Fin.ext rfl
      rw [hs', hshear_horiz c, hBJ, justinPattern_horiz]
      rfl
    · let c : Fin 4 := ⟨s.1 - 5, by omega⟩
      have hs' : s = ⟨5 + c.1, by omega⟩ := Fin.ext (by simp [c]; omega)
      rw [hs', hshear_vert c, hBJ, justinPattern_vert]
      simp [justinBlockTarget, c]; omega
  · intro hs
    ext e; cases e with
    | horiz r c =>
      change B (.horiz r c) = justinPattern (.horiz r c)
      rw [show r = 0 from Fin.ext (by omega), ← hshear_horiz c, hs ⟨c.1, by omega⟩,
        justinPattern_horiz]
      rfl
    | vert r c =>
      fin_cases r
      · change B (.vert 0 c) = justinPattern (.vert 0 c)
        rw [← hshear_vert c, hs ⟨5 + c.1, by omega⟩, justinPattern_vert]
        simp [justinBlockTarget]; omega
      · rw [isLocallyMaekawaGrid_iff_vert_succ] at hB_loc hJ_loc
        have h1 := hB_loc 0 c
        have h2 := hJ_loc 0 c
        rw [show (⟨(0 : Fin 1).1, by omega⟩ : Fin 2) = 0 from rfl] at h1 h2
        have hh0 : B (.horiz 0 ⟨c.1, by omega⟩) = justinPattern (.horiz 0 ⟨c.1, by omega⟩) := by
          rw [← hshear_horiz ⟨c.1, by omega⟩, hs ⟨c.1, by omega⟩, justinPattern_horiz]; rfl
        have hh1 : B (.horiz 0 ⟨c.1 + 1, by omega⟩) =
            justinPattern (.horiz 0 ⟨c.1 + 1, by omega⟩) := by
          rw [← hshear_horiz ⟨c.1 + 1, by omega⟩, hs ⟨c.1 + 1, by omega⟩, justinPattern_horiz]
          rfl
        have hv0 : B (.vert 0 c) = justinPattern (.vert 0 c) := by
          rw [← hshear_vert c, hs ⟨5 + c.1, by omega⟩, justinPattern_vert]
          simp [justinBlockTarget]; omega
        change B (.vert ⟨(0 : Fin 1).1 + 1, by omega⟩ c) =
          justinPattern (.vert ⟨(0 : Fin 1).1 + 1, by omega⟩ c)
        rw [h1, h2, hh0, hh1, hv0]

private lemma nat_le_five_mul_div_three {m : ℕ} (hm : 3 ≤ m) : m ≤ 5 * (m / 3) := by
  have := Nat.div_add_mod m 3
  have := Nat.mod_lt m (by decide : 0 < 3)
  have : 1 ≤ m / 3 := Nat.div_pos hm (by decide)
  omega

private lemma nat_le_eleven_mul_div_six {n : ℕ} (hn : 6 ≤ n) : n ≤ 11 * (n / 6) := by
  have := Nat.div_add_mod n 6
  have := Nat.mod_lt n (by decide : 0 < 6)
  have : 1 ≤ n / 6 := Nat.div_pos hn (by decide)
  omega

/-- **Exponential upper bound on global flat-foldability** (`\label{lem:globalff}`): for `3 ≤ m`
and `6 ≤ n`, the fraction of locally Maekawa configurations on `S_{m,n}` that are globally
flat-foldable is at most `Real.exp (-(1 / 28160) * m * n)`. -/
theorem prob_isFoldableStampGrid_le_exp {m n : ℕ} (hm : 3 ≤ m) (hn : 6 ≤ n) :
    ((Finset.univ.filter (IsFoldableStampGrid (m := m) (n := n))).card : ℝ) /
        (Fintype.card (Subtype (IsLocallyMaekawaGrid (m := m) (n := n))) : ℝ) ≤
      Real.exp (-(1 / 28160 : ℝ) * (m : ℝ) * (n : ℝ)) := by
  classical
  let I := (Fin (m - 1) × Fin n) ⊕ Fin (n - 1)
  let P := Fin (m / 3) × Fin (n / 6)
  let κ : P × Fin 9 → I := fun x ↦ shearBlockCoord hm hn x.1 x.2
  have hκ_inj : Function.Injective κ := shearBlockCoord_injective hm hn
  let eL := locallyMaekawaGridEquiv (by omega : 1 ≤ m) (n := n)
  let eΦ : MVAssignment I ≃ MVAssignment I :=
    Equiv.ofBijective (shearMap hm) (bijective_shearMap hm)
  let good : MVAssignment I → Prop := fun h ↦
    ∀ p : P, ∃ s : Fin 9, h (κ (p, s)) ≠ justinBlockTarget s
  have hfold_sub :
      (Finset.univ.filter (IsFoldableStampGrid (m := m) (n := n))).card ≤
        (Finset.univ.filter good).card := by
    rw [← Fintype.card_subtype]
    have hsub_inj : Function.Injective (fun f : Subtype (IsFoldableStampGrid (m := m) (n := n)) ↦
        (⟨f.1, isLocallyMaekawaGrid_of_isFoldableStampGrid f.2⟩ :
          Subtype (IsLocallyMaekawaGrid (m := m) (n := n)))) := fun _ _ h ↦
      Subtype.ext (Subtype.mk.inj h)
    have hmap : Function.Injective (fun f : Subtype (IsFoldableStampGrid (m := m) (n := n)) ↦
        eΦ (eL ⟨f.1, isLocallyMaekawaGrid_of_isFoldableStampGrid f.2⟩)) :=
      eΦ.injective.comp (eL.injective.comp hsub_inj)
    rw [← Fintype.card_subtype]
    refine Fintype.card_le_of_injective (fun f ↦ ⟨eΦ (eL ⟨f.1,
        isLocallyMaekawaGrid_of_isFoldableStampGrid f.2⟩), fun p ↦ ?_⟩)
      fun _ _ h ↦ hmap (Subtype.mk.inj h)
    by_contra hnot
    push Not at hnot
    have heq : subgridCrease (3 * p.1.1) (6 * p.2.1) (by omega) (by omega) f.1 =
        justinPattern := by
      have hsym : eL.symm (eL ⟨f.1, isLocallyMaekawaGrid_of_isFoldableStampGrid f.2⟩) =
          ⟨f.1, isLocallyMaekawaGrid_of_isFoldableStampGrid f.2⟩ := Equiv.symm_apply_apply _ _
      rw [← congrArg Subtype.val hsym]
      exact (subgrid_eq_justinPattern_iff hm hn _ p).mpr hnot
    have hfold_sub_j : IsFoldableStampGrid justinPattern := by
      rw [← heq]
      exact isFoldableStampGrid_subgridCrease (3 * p.1.1) (6 * p.2.1) (by omega) (by omega) f.2
    exact not_isFoldableStampGrid_justinPattern hfold_sub_j
  let J := {x : I // x ∉ Set.range κ}
  let eSum : (P × Fin 9) ⊕ J ≃ I :=
    (Equiv.sumCongr (Equiv.ofInjective κ hκ_inj) (Equiv.refl J)).trans
      (Equiv.sumCompl (· ∈ Set.range κ))
  let eAssign : MVAssignment I ≃ (P → (Fin 9 → CreaseSign)) × (J → CreaseSign) :=
    (Equiv.arrowCongr eSum (Equiv.refl CreaseSign)).symm.trans
      ((Equiv.sumArrowEquivProdArrow (P × Fin 9) J CreaseSign).trans
        (Equiv.prodCongr (Equiv.curry P (Fin 9) CreaseSign) (Equiv.refl (J → CreaseSign))))
  have hgood_iff : ∀ h : MVAssignment I,
      good h ↔ ∀ p : P, (eAssign h).1 p ≠ justinBlockTarget := by
    intro h
    refine forall_congr' fun p ↦ ?_
    rw [ne_eq, funext_iff, not_forall]
    refine exists_congr fun s ↦ ?_
    rfl
  let k := (m / 3) * (n / 6)
  have hcardP : Fintype.card P = k := by simp [P, k]
  let restCard := Fintype.card (J → CreaseSign)
  have hcard_good : (Finset.univ.filter good).card = 511 ^ k * restCard := by
    have hcard_eq : (Finset.univ.filter good).card =
        ((Finset.univ.filter fun u : P → (Fin 9 → CreaseSign) ↦
            ∀ p : P, u p ≠ justinBlockTarget) ×ˢ
          (Finset.univ : Finset (J → CreaseSign))).card := by
      refine Finset.card_bij (fun h _ ↦ eAssign h) ?_ ?_ ?_
      · intro h hh
        rw [Finset.mem_filter] at hh
        rw [Finset.mem_product, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, (hgood_iff h).mp hh.2⟩, Finset.mem_univ _⟩
      · intro _ _ _ _ heq
        exact eAssign.injective heq
      · intro x hx
        rw [Finset.mem_product, Finset.mem_filter] at hx
        refine ⟨eAssign.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Equiv.apply_symm_apply _ _⟩
        rw [hgood_iff, Equiv.apply_symm_apply]
        exact hx.1.2
    rw [hcard_eq, Finset.card_product, Finset.card_univ]
    have hcard_pi : (Finset.univ.filter fun u : P → (Fin 9 → CreaseSign) ↦
        ∀ p : P, u p ≠ justinBlockTarget).card = 511 ^ k := by
      rw [← Fintype.card_subtype,
        Fintype.card_congr (Equiv.subtypePiEquivPi (β := fun _ : P ↦ Fin 9 → CreaseSign)
          (p := fun _ x ↦ x ≠ justinBlockTarget)),
        Fintype.card_fun, hcardP]
      have h511 : Fintype.card {f : Fin 9 → CreaseSign // f ≠ justinBlockTarget} = 511 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fun, CreaseSign.card_eq_two, Fintype.card_fin]
        norm_num
      rw [h511]
    rw [hcard_pi]
  have hcard_tot : Fintype.card (Subtype (IsLocallyMaekawaGrid (m := m) (n := n))) =
      512 ^ k * restCard := by
    have hrest : restCard = 2 ^ Fintype.card J := by
      simp [restCard, CreaseSign.card_eq_two]
    rw [hrest, Fintype.card_congr eL, Fintype.card_congr eAssign, Fintype.card_prod,
      Fintype.card_fun, hcardP, Fintype.card_fun, CreaseSign.card_eq_two, Fintype.card_fin]
    norm_num
  have hrest_pos : (0 : ℝ) < (restCard : ℝ) := by positivity
  have hratio : ((Finset.univ.filter (IsFoldableStampGrid (m := m) (n := n))).card : ℝ) /
      (Fintype.card (Subtype (IsLocallyMaekawaGrid (m := m) (n := n))) : ℝ) ≤
      (1 - (1 / 512 : ℝ)) ^ k := by
    have h1 : ((Finset.univ.filter (IsFoldableStampGrid (m := m) (n := n))).card : ℝ) ≤
        ((511 ^ k * restCard : ℕ) : ℝ) := by
      exact_mod_cast hfold_sub.trans_eq hcard_good
    rw [hcard_tot]
    calc ((Finset.univ.filter (IsFoldableStampGrid (m := m) (n := n))).card : ℝ) /
          ((512 ^ k * restCard : ℕ) : ℝ)
        ≤ ((511 ^ k * restCard : ℕ) : ℝ) / ((512 ^ k * restCard : ℕ) : ℝ) := by
          gcongr
      _ = (511 : ℝ) ^ k / (512 : ℝ) ^ k := by
          push_cast; field_simp
      _ = (1 - (1 / 512 : ℝ)) ^ k := by
          rw [← div_pow]; norm_num
  have hexp_k : (1 - (1 / 512 : ℝ)) ^ k ≤ Real.exp (-(k : ℝ) / 512) := by
    have h1 : 1 - (1 / 512 : ℝ) ≤ Real.exp (-(1 / 512 : ℝ)) := Real.one_sub_le_exp_neg _
    have hpow := pow_le_pow_left₀ (by norm_num) h1 k
    rwa [← Real.exp_nat_mul, show (k : ℝ) * -(1 / 512 : ℝ) = -(k : ℝ) / 512 by ring] at hpow
  have hk_mn : (m : ℝ) * (n : ℝ) ≤ 55 * (k : ℝ) := by
    have hm' : m ≤ 5 * (m / 3) := nat_le_five_mul_div_three hm
    have hn' : n ≤ 11 * (n / 6) := nat_le_eleven_mul_div_six hn
    have : m * n ≤ 55 * k := by
      calc m * n ≤ (5 * (m / 3)) * (11 * (n / 6)) := Nat.mul_le_mul hm' hn'
        _ = 55 * k := by simp [k]; ring
    exact_mod_cast this
  have hexp_mn :
      Real.exp (-(k : ℝ) / 512) ≤ Real.exp (-(1 / 28160 : ℝ) * (m : ℝ) * (n : ℝ)) := by
    rw [Real.exp_le_exp]
    linarith
  exact hratio.trans (hexp_k.trans hexp_mn)

/-! ### 5.4 Submultiplicativity, 2D Fekete limit, and global rate (`\label{thm:globalff-square}`) -/

/-- Literal submultiplicativity `a_{m + m', n} ≤ a_{m, n} * a_{m', n}` (`main.tex:716`) fails at
`m = m' = n = 1`, where `a_{2, 1} = 2 > 1 = a_{1, 1} * a_{1, 1}`. -/
theorem stampGridFoldCount_literal_submultiplicativity_counterexample :
    stampGridFoldCount (1 + 1) 1 = 2 ∧
      stampGridFoldCount 1 1 * stampGridFoldCount 1 1 = 1 ∧
      stampGridFoldCount 1 1 * stampGridFoldCount 1 1 < stampGridFoldCount (1 + 1) 1 := by
  simp [stampGridFoldCount_mul_one]

/-- **Row-splitting submultiplicativity with seam factor `2 ^ n`**:
`stampGridFoldCount (m + m') n ≤ 2 ^ n * stampGridFoldCount m n * stampGridFoldCount m' n`. -/
theorem stampGridFoldCount_add_left_le {m m' n : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m') :
    stampGridFoldCount (m + m') n ≤
      2 ^ n * stampGridFoldCount m n * stampGridFoldCount m' n := by
  classical
  rw [stampGridFoldCount_def, stampGridFoldCount_def, stampGridFoldCount_def,
    ← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype]
  let Φ : Subtype (IsFoldableStampGrid (m := m + m') (n := n)) →
      Subtype (IsFoldableStampGrid (m := m) (n := n)) ×
      Subtype (IsFoldableStampGrid (m := m') (n := n)) ×
      (Fin n → CreaseSign) := fun f ↦
    (⟨subgridCrease (m := m + m') (n := n) (a := m) (b := n) 0 0 (by omega) (by omega) f.1,
        isFoldableStampGrid_subgridCrease (m := m + m') (n := n) (a := m) (b := n) 0 0
          (by omega) (by omega) f.2⟩,
      ⟨subgridCrease (m := m + m') (n := n) (a := m') (b := n) m 0 le_rfl (by omega) f.1,
        isFoldableStampGrid_subgridCrease (m := m + m') (n := n) (a := m') (b := n) m 0
          le_rfl (by omega) f.2⟩,
      fun c ↦ f.1 (.horiz ⟨m - 1, by omega⟩ c))
  have hΦ_inj : Function.Injective Φ := by
    intro f₁ f₂ heq
    have htop := congrArg (fun x ↦ x.1.1) heq
    have hbot := congrArg (fun x ↦ x.2.1.1) heq
    have hseam := congrArg (fun x ↦ x.2.2) heq
    dsimp only [Φ] at htop hbot hseam
    ext e; cases e with
    | horiz r c =>
      rcases lt_trichotomy r.1 (m - 1) with hr | hr | hr
      · have h1 := congrFun htop (.horiz ⟨r.1, hr⟩ c)
        simpa [subgridCrease_horiz] using h1
      · have h1 := congrFun hseam c
        rwa [show (⟨m - 1, by omega⟩ : Fin (m + m' - 1)) = r from Fin.ext hr.symm] at h1
      · have h1 := congrFun hbot (.horiz ⟨r.1 - m, by omega⟩ c)
        simpa [subgridCrease_horiz, show m + (r.1 - m) = r.1 by omega] using h1
    | vert r c =>
      by_cases hr : r.1 < m
      · have h1 := congrFun htop (.vert ⟨r.1, hr⟩ c)
        simpa [subgridCrease_vert] using h1
      · have h1 := congrFun hbot (.vert ⟨r.1 - m, by omega⟩ c)
        simpa [subgridCrease_vert, show m + (r.1 - m) = r.1 by omega] using h1
  calc Fintype.card (Subtype (IsFoldableStampGrid (m := m + m') (n := n)))
      ≤ Fintype.card (Subtype (IsFoldableStampGrid (m := m) (n := n)) ×
          Subtype (IsFoldableStampGrid (m := m') (n := n)) × (Fin n → CreaseSign)) :=
        Fintype.card_le_of_injective Φ hΦ_inj
    _ = 2 ^ n * Fintype.card (Subtype (IsFoldableStampGrid (m := m) (n := n))) *
          Fintype.card (Subtype (IsFoldableStampGrid (m := m') (n := n))) := by
        simp only [Fintype.card_prod, Fintype.card_fun, CreaseSign.card_eq_two, Fintype.card_fin]
        ring

/-- **Column-splitting submultiplicativity with seam factor `2 ^ m`**:
`stampGridFoldCount m (n + n') ≤ 2 ^ m * stampGridFoldCount m n * stampGridFoldCount m n'`. -/
theorem stampGridFoldCount_add_right_le {m n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n') :
    stampGridFoldCount m (n + n') ≤
      2 ^ m * stampGridFoldCount m n * stampGridFoldCount m n' := by
  rw [stampGridFoldCount_comm m (n + n'), stampGridFoldCount_comm m n,
    stampGridFoldCount_comm m n']
  exact stampGridFoldCount_add_left_le hn hn'

private def boustrophedonIdx (n : ℕ) (r c : ℕ) : ℕ :=
  r * n + if r % 2 = 0 then c else n - 1 - c

private lemma boustrophedonIdx_ge (n r c : ℕ) : r * n ≤ boustrophedonIdx n r c :=
  Nat.le_add_right _ _

private lemma boustrophedonIdx_lt_succ {n r c : ℕ} (hc : c < n) :
    boustrophedonIdx n r c < (r + 1) * n := by
  simp only [boustrophedonIdx]
  split_ifs
  · calc r * n + c < r * n + n := Nat.add_lt_add_left hc _
      _ = (r + 1) * n := by ring
  · have : n - 1 - c < n := by omega
    calc r * n + (n - 1 - c) < r * n + n := Nat.add_lt_add_left this _
      _ = (r + 1) * n := by ring

private lemma boustrophedonIdx_lt {m n : ℕ} (r : Fin m) (c : Fin n) :
    boustrophedonIdx n r.1 c.1 < m * n :=
  (boustrophedonIdx_lt_succ c.2).trans_le (Nat.mul_le_mul_right n r.2)

private lemma boustrophedonIdx_injective {m n : ℕ} :
    Function.Injective (fun p : Fin m × Fin n ↦
      (⟨boustrophedonIdx n p.1.1 p.2.1, boustrophedonIdx_lt p.1 p.2⟩ : Fin (m * n))) := by
  rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
  have hv := congrArg Fin.val h
  dsimp only at hv
  have hr_eq : r₁.1 = r₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hlt1 : boustrophedonIdx n r₁.1 c₁.1 < boustrophedonIdx n r₂.1 c₂.1 :=
        (boustrophedonIdx_lt_succ c₁.2).trans_le
          ((Nat.mul_le_mul_right n hlt).trans (boustrophedonIdx_ge n r₂.1 c₂.1))
      exact absurd hv hlt1.ne
    · have hlt2 : boustrophedonIdx n r₂.1 c₂.1 < boustrophedonIdx n r₁.1 c₁.1 :=
        (boustrophedonIdx_lt_succ c₂.2).trans_le
          ((Nat.mul_le_mul_right n hlt).trans (boustrophedonIdx_ge n r₁.1 c₁.1))
      exact absurd hv hlt2.ne'
  have hr_fin : r₁ = r₂ := Fin.ext hr_eq
  subst hr_fin
  simp only [boustrophedonIdx] at hv
  have hc_eq : c₁.1 = c₂.1 := by
    split_ifs at hv <;> omega
  exact Prod.ext rfl (Fin.ext hc_eq)

private def boustrophedonMV (m n : ℕ) : MVAssignment (StampCrease m n)
  | .horiz r c => if (r.1 + c.1) % 2 = 0 then .mountain else .valley
  | .vert _ c => if c.1 % 2 = 0 then .mountain else .valley

private lemma not_intervalsCross_of_max_le_min {a b c d : ℕ} (h : max a b ≤ min c d) :
    ¬ IntervalsCross a b c d := by
  rw [intervalsCross_iff]
  rintro (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> omega

private lemma not_intervalsCross_of_nested {a b c d : ℕ}
    (hmin : min a b ≤ min c d) (hmax : max c d ≤ max a b) : ¬ IntervalsCross a b c d := by
  rw [intervalsCross_iff]
  rintro (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> linarith

/-- Every `m × n` postage-stamp grid admits at least one globally flat-foldable MV assignment
(the boustrophedon accordion fold). -/
theorem one_le_stampGridFoldCount {m n : ℕ} :
    1 ≤ stampGridFoldCount m n := by
  let σFun : Fin m × Fin n → Fin (m * n) := fun p ↦
    ⟨boustrophedonIdx n p.1.1 p.2.1, boustrophedonIdx_lt p.1 p.2⟩
  let σ : (Fin m × Fin n) ≃ Fin (m * n) := Equiv.ofBijective σFun
    ((Fintype.bijective_iff_injective_and_card σFun).mpr
      ⟨boustrophedonIdx_injective, by simp⟩)
  have hlayer : IsStampGridLayering (boustrophedonMV m n) σ := by
    refine IsStampGridLayering.mk_of_conditions ?_ ?_ ?_ ?_
    · intro r c
      change (-1 : ℤ) ^ (r.1 + c.1) * (boustrophedonMV m n (.horiz r c)).toInt = 1 ↔
        boustrophedonIdx n r.1 c.1 < boustrophedonIdx n (r.1 + 1) c.1
      have hlt : boustrophedonIdx n r.1 c.1 < boustrophedonIdx n (r.1 + 1) c.1 :=
        (boustrophedonIdx_lt_succ c.2).trans_le (boustrophedonIdx_ge n (r.1 + 1) c.1)
      refine ⟨fun _ ↦ hlt, fun _ ↦ ?_⟩
      dsimp only [boustrophedonMV]
      rcases Nat.mod_two_eq_zero_or_one (r.1 + c.1) with hpar | hpar
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpar h), CreaseSign.toInt_mountain,
          (Nat.even_iff.mpr hpar).neg_one_pow, mul_one]
      · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), CreaseSign.toInt_valley,
          (Nat.odd_iff.mpr hpar).neg_one_pow, neg_one_mul, neg_neg]
    · intro r c
      change (-1 : ℤ) ^ (r.1 + c.1) * (boustrophedonMV m n (.vert r c)).toInt = 1 ↔
        boustrophedonIdx n r.1 c.1 < boustrophedonIdx n r.1 (c.1 + 1)
      dsimp only [boustrophedonIdx, boustrophedonMV]
      have hc_lt : c.1 + 1 < n := by omega
      rcases Nat.mod_two_eq_zero_or_one r.1 with hr | hr <;>
        rcases Nat.mod_two_eq_zero_or_one c.1 with hc | hc
      · have hev : Even (r.1 + c.1) := Nat.even_iff.mpr (by omega)
        simp [hr, hc, hev.neg_one_pow, CreaseSign.toInt_mountain]
      · have hodd : Odd (r.1 + c.1) := Nat.odd_iff.mpr (by omega)
        simp [hr, show c.1 % 2 ≠ 0 by omega, hodd.neg_one_pow, CreaseSign.toInt_valley]
      · have hodd : Odd (r.1 + c.1) := Nat.odd_iff.mpr (by omega)
        simp only [show r.1 % 2 ≠ 0 by omega, ↓reduceIte, hc, hodd.neg_one_pow,
          CreaseSign.toInt_mountain, mul_one]
        rw [add_lt_add_iff_left]
        constructor <;> intro h <;> omega
      · have hev : Even (r.1 + c.1) := Nat.even_iff.mpr (by omega)
        simp only [show r.1 % 2 ≠ 0 by omega, ↓reduceIte, show c.1 % 2 ≠ 0 by omega,
          hev.neg_one_pow, CreaseSign.toInt_valley, one_mul]
        rw [add_lt_add_iff_left]
        constructor <;> intro h <;> omega
    · intro r₁ r₂ c₁ c₂ hmod
      rw [intervalsCross_map_iff (fun _ _ h ↦ h : StrictMono (Fin.val : Fin (m * n) → ℕ))]
      change ¬ IntervalsCross (boustrophedonIdx n r₁.1 c₁.1) (boustrophedonIdx n (r₁.1 + 1) c₁.1)
        (boustrophedonIdx n r₂.1 c₂.1) (boustrophedonIdx n (r₂.1 + 1) c₂.1)
      rcases lt_trichotomy r₁.1 r₂.1 with hr | hr | hr
      · have hle : (r₁.1 + 2) * n ≤ r₂.1 * n := Nat.mul_le_mul_right n (by omega)
        refine not_intervalsCross_of_max_le_min (le_trans (max_le ?_ ?_) (hle.trans (le_min ?_ ?_)))
        · exact (boustrophedonIdx_lt_succ c₁.2).le.trans (Nat.mul_le_mul_right n (by omega))
        · exact (boustrophedonIdx_lt_succ c₁.2).le.trans (le_of_eq (by ring))
        · exact boustrophedonIdx_ge n r₂.1 c₂.1
        · exact (Nat.mul_le_mul_right n (by omega)).trans (boustrophedonIdx_ge n (r₂.1 + 1) c₂.1)
      · have hr' : r₁ = r₂ := Fin.ext hr
        subst hr'
        dsimp only [boustrophedonIdx]
        rw [Nat.add_mul, Nat.one_mul]
        by_cases h0 : r₁.1 % 2 = 0
        · have h1 : (r₁.1 + 1) % 2 ≠ 0 := by omega
          simp only [h0, ↓reduceIte, h1]
          rcases le_total c₁.1 c₂.1 with hc | hc
          · refine not_intervalsCross_of_nested ?_ ?_ <;> omega
          · exact fun hcr ↦ not_intervalsCross_of_nested (by omega) (by omega)
              (intervalsCross_symm hcr)
        · have h1 : (r₁.1 + 1) % 2 = 0 := by omega
          simp only [h0, ↓reduceIte, h1]
          rcases le_total c₁.1 c₂.1 with hc | hc
          · exact fun hcr ↦ not_intervalsCross_of_nested (by omega) (by omega)
              (intervalsCross_symm hcr)
          · refine not_intervalsCross_of_nested ?_ ?_ <;> omega
      · have hle : (r₂.1 + 2) * n ≤ r₁.1 * n := Nat.mul_le_mul_right n (by omega)
        refine fun hcr ↦ not_intervalsCross_of_max_le_min
          (le_trans (max_le ?_ ?_) (hle.trans (le_min ?_ ?_))) (intervalsCross_symm hcr)
        · exact (boustrophedonIdx_lt_succ c₂.2).le.trans (Nat.mul_le_mul_right n (by omega))
        · exact (boustrophedonIdx_lt_succ c₂.2).le.trans (le_of_eq (by ring))
        · exact boustrophedonIdx_ge n r₁.1 c₁.1
        · exact (Nat.mul_le_mul_right n (by omega)).trans (boustrophedonIdx_ge n (r₁.1 + 1) c₁.1)
    · intro r₁ r₂ c₁ c₂ hmod
      rw [intervalsCross_map_iff (fun _ _ h ↦ h : StrictMono (Fin.val : Fin (m * n) → ℕ))]
      change ¬ IntervalsCross (boustrophedonIdx n r₁.1 c₁.1) (boustrophedonIdx n r₁.1 (c₁.1 + 1))
        (boustrophedonIdx n r₂.1 c₂.1) (boustrophedonIdx n r₂.1 (c₂.1 + 1))
      rcases lt_trichotomy r₁.1 r₂.1 with hr | hr | hr
      · have hle : (r₁.1 + 1) * n ≤ r₂.1 * n := Nat.mul_le_mul_right n hr
        refine not_intervalsCross_of_max_le_min (le_trans (max_le ?_ ?_) (hle.trans (le_min ?_ ?_)))
        · exact (boustrophedonIdx_lt_succ (by omega : c₁.1 < n)).le
        · exact (boustrophedonIdx_lt_succ (by omega : c₁.1 + 1 < n)).le
        · exact boustrophedonIdx_ge n r₂.1 c₂.1
        · exact boustrophedonIdx_ge n r₂.1 (c₂.1 + 1)
      · have hr' : r₁ = r₂ := Fin.ext hr
        subst hr'
        rcases lt_trichotomy c₁.1 c₂.1 with hc | hc | hc
        · have hc2 : c₁.1 + 2 ≤ c₂.1 := by omega
          dsimp only [boustrophedonIdx]
          by_cases h0 : r₁.1 % 2 = 0
          · simp only [h0, ↓reduceIte]
            exact not_intervalsCross_of_max_le_min (by omega)
          · simp only [h0, ↓reduceIte]
            exact fun hcr ↦ not_intervalsCross_of_max_le_min (by omega) (intervalsCross_symm hcr)
        · rw [show c₁ = c₂ from Fin.ext hc]
          exact not_intervalsCross_self _ _
        · have hc2 : c₂.1 + 2 ≤ c₁.1 := by omega
          dsimp only [boustrophedonIdx]
          by_cases h0 : r₁.1 % 2 = 0
          · simp only [h0, ↓reduceIte]
            exact fun hcr ↦ not_intervalsCross_of_max_le_min (by omega) (intervalsCross_symm hcr)
          · simp only [h0, ↓reduceIte]
            exact not_intervalsCross_of_max_le_min (by omega)
      · have hle : (r₂.1 + 1) * n ≤ r₁.1 * n := Nat.mul_le_mul_right n hr
        refine fun hcr ↦ not_intervalsCross_of_max_le_min
          (le_trans (max_le ?_ ?_) (hle.trans (le_min ?_ ?_))) (intervalsCross_symm hcr)
        · exact (boustrophedonIdx_lt_succ (by omega : c₂.1 < n)).le
        · exact (boustrophedonIdx_lt_succ (by omega : c₂.1 + 1 < n)).le
        · exact boustrophedonIdx_ge n r₁.1 c₁.1
        · exact boustrophedonIdx_ge n r₁.1 (c₁.1 + 1)
  have hfold : IsFoldableStampGrid (boustrophedonMV m n) := ⟨σ, hlayer⟩
  rw [stampGridFoldCount_def]
  exact Finset.card_pos.mpr
    ⟨boustrophedonMV m n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfold⟩⟩

private lemma two_dim_subadditive_mul {h : ℕ → ℕ → ℝ}
    (hadd₁ : ∀ m m' n, 1 ≤ m → 1 ≤ m' → 1 ≤ n → h (m + m') n ≤ h m n + h m' n)
    (hadd₂ : ∀ m n n', 1 ≤ m → 1 ≤ n → 1 ≤ n' → h m (n + n') ≤ h m n + h m n')
    {m₀ n₀ : ℕ} (hm₀ : 1 ≤ m₀) (hn₀ : 1 ≤ n₀) :
    ∀ k l : ℕ, 1 ≤ k → 1 ≤ l → h (k * m₀) (l * n₀) ≤ (k : ℝ) * (l : ℝ) * h m₀ n₀ := by
  have hk_row : ∀ k : ℕ, 1 ≤ k → h (k * m₀) n₀ ≤ (k : ℝ) * h m₀ n₀ := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hstep := hadd₁ (k * m₀) m₀ n₀ (Nat.mul_pos hk1 hm₀) hm₀ hn₀
        rw [Nat.succ_mul]
        calc h (k * m₀ + m₀) n₀ ≤ h (k * m₀) n₀ + h m₀ n₀ := hstep
          _ ≤ (k : ℝ) * h m₀ n₀ + h m₀ n₀ := add_le_add (ih hk1) le_rfl
          _ = ((k + 1 : ℕ) : ℝ) * h m₀ n₀ := by push_cast; ring
  intro k l hk hl
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases hl0 : l = 0
    · subst hl0; simpa using hk_row k hk
    · have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hl0
      have hstep := hadd₂ (k * m₀) (l * n₀) n₀ (Nat.mul_pos hk hm₀) (Nat.mul_pos hl1 hn₀) hn₀
      rw [Nat.succ_mul]
      calc h (k * m₀) (l * n₀ + n₀) ≤ h (k * m₀) (l * n₀) + h (k * m₀) n₀ := hstep
        _ ≤ (k : ℝ) * (l : ℝ) * h m₀ n₀ + (k : ℝ) * h m₀ n₀ :=
            add_le_add (ih hl1) (hk_row k hk)
        _ = (k : ℝ) * ((l + 1 : ℕ) : ℝ) * h m₀ n₀ := by push_cast; ring

/-- **Two-dimensional Fekete lemma**: any non-negative sequence `h : ℕ → ℕ → ℝ` that is
subadditive in both coordinates (`1 ≤ m, m', n, n'`) has a finite limit `h m n / (m * n) → L`
along `atTop ×ˢ atTop`. -/
theorem fekete_two_dim {h : ℕ → ℕ → ℝ}
    (hnonneg : ∀ m n, 1 ≤ m → 1 ≤ n → 0 ≤ h m n)
    (hadd₁ : ∀ m m' n, 1 ≤ m → 1 ≤ m' → 1 ≤ n → h (m + m') n ≤ h m n + h m' n)
    (hadd₂ : ∀ m n n', 1 ≤ m → 1 ≤ n → 1 ≤ n' → h m (n + n') ≤ h m n + h m n') :
    ∃ L : ℝ, Tendsto (fun p : ℕ × ℕ ↦ h p.1 p.2 / ((p.1 : ℝ) * (p.2 : ℝ)))
      (atTop ×ˢ atTop) (𝓝 L) := by
  let q : ℕ → ℕ → ℝ := fun m n ↦ h m n / ((m : ℝ) * (n : ℝ))
  let S : Set ℝ := {x | ∃ m n, 1 ≤ m ∧ 1 ≤ n ∧ x = q m n}
  have hS_ne : S.Nonempty := ⟨q 1 1, 1, 1, le_rfl, le_rfl, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by
    rintro _ ⟨m, n, hm, hn, rfl⟩
    exact div_nonneg (hnonneg m n hm hn) (by positivity)⟩
  let L := sInf S
  refine ⟨L, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨y, ⟨m₀, n₀, hm₀, hn₀, rfl⟩, hy⟩ :=
    exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right L hε2)
  let B : Finset (ℕ × ℕ) := Finset.Ico 1 (2 * m₀) ×ˢ Finset.Ico 1 (2 * n₀)
  let M : ℝ := ∑ p ∈ B, h p.1 p.2
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun p hp ↦ by
    simp only [B, Finset.mem_product, Finset.mem_Ico] at hp
    exact hnonneg p.1 p.2 hp.1.1 hp.2.1
  have hM_le : ∀ r' s', 1 ≤ r' → r' < 2 * m₀ → 1 ≤ s' → s' < 2 * n₀ → h r' s' ≤ M :=
    fun r' s' hr1 hr2 hs1 hs2 ↦
      Finset.single_le_sum (s := B) (f := fun p : ℕ × ℕ ↦ h p.1 p.2) (a := (r', s'))
        (fun p hp ↦ by
          simp only [B, Finset.mem_product, Finset.mem_Ico] at hp
          exact hnonneg p.1 p.2 hp.1.1 hp.2.1)
        (Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hr1, hr2⟩, Finset.mem_Ico.mpr ⟨hs1, hs2⟩⟩)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (6 * M / ε)
  let N : ℕ := max (max (2 * m₀) (2 * n₀)) (N₀ + 1)
  refine Filter.eventually_of_mem (Filter.prod_mem_prod (Filter.Ici_mem_atTop N)
    (Filter.Ici_mem_atTop N)) ?_
  rintro ⟨m, n⟩ ⟨hmN, hnN⟩
  have hmN' : N ≤ m := hmN
  have hnN' : N ≤ n := hnN
  have hm2 : 2 * m₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmN'
  have hn2 : 2 * n₀ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnN'
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  have hL_le : L ≤ q m n := csInf_le hS_bdd ⟨m, n, hm1, hn1, rfl⟩
  let k := m / m₀ - 1
  let r' := m % m₀ + m₀
  let l := n / n₀ - 1
  let s' := n % n₀ + n₀
  have hk1 : 1 ≤ k := by
    have : 2 ≤ m / m₀ := Nat.le_div_iff_mul_le hm₀ |>.mpr (by linarith)
    omega
  have hl1 : 1 ≤ l := by
    have : 2 ≤ n / n₀ := Nat.le_div_iff_mul_le hn₀ |>.mpr (by linarith)
    omega
  have hr1 : 1 ≤ r' := by omega
  have hr2 : r' < 2 * m₀ := by
    have := Nat.mod_lt m hm₀
    omega
  have hs1 : 1 ≤ s' := by omega
  have hs2 : s' < 2 * n₀ := by
    have := Nat.mod_lt n hn₀
    omega
  have hm_eq : m = k * m₀ + r' := by
    have hdiv := Nat.div_add_mod m m₀
    have h2 : 2 ≤ m / m₀ := Nat.le_div_iff_mul_le hm₀ |>.mpr (by linarith)
    have : m / m₀ * m₀ = (m / m₀ - 1) * m₀ + m₀ := by
      conv_lhs => rw [show m / m₀ = (m / m₀ - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    dsimp only [k, r']
    linarith [Nat.mul_comm (m / m₀) m₀]
  have hn_eq : n = l * n₀ + s' := by
    have hdiv := Nat.div_add_mod n n₀
    have h2 : 2 ≤ n / n₀ := Nat.le_div_iff_mul_le hn₀ |>.mpr (by linarith)
    have : n / n₀ * n₀ = (n / n₀ - 1) * n₀ + n₀ := by
      conv_lhs => rw [show n / n₀ = (n / n₀ - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    dsimp only [l, s']
    linarith [Nat.mul_comm (n / n₀) n₀]
  have hsub : h m n ≤ (k : ℝ) * (l : ℝ) * h m₀ n₀ + (k : ℝ) * h m₀ s' +
      (l : ℝ) * h r' n₀ + h r' s' := by
    rw [hm_eq, hn_eq]
    have h1 := hadd₁ (k * m₀) r' (l * n₀ + s') (Nat.mul_pos hk1 hm₀) hr1
      (by omega : 1 ≤ l * n₀ + s')
    have h2 := hadd₂ (k * m₀) (l * n₀) s' (Nat.mul_pos hk1 hm₀) (Nat.mul_pos hl1 hn₀) hs1
    have h3 := hadd₂ r' (l * n₀) s' hr1 (Nat.mul_pos hl1 hn₀) hs1
    have hkl := two_dim_subadditive_mul hadd₁ hadd₂ hm₀ hn₀ k l hk1 hl1
    have hks := two_dim_subadditive_mul hadd₁ hadd₂ hm₀ hs1 k 1 hk1 le_rfl
    have hrl := two_dim_subadditive_mul hadd₁ hadd₂ hr1 hn₀ 1 l le_rfl hl1
    simp only [Nat.cast_one, one_mul, mul_one] at hks hrl
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hmn_pos : (0 : ℝ) < (m : ℝ) * (n : ℝ) := mul_pos hm_pos hn_pos
  have hkm_le : (k : ℝ) * (m₀ : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (by omega : k * m₀ ≤ m)
  have hln_le : (l : ℝ) * (n₀ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by omega : l * n₀ ≤ n)
  have hq_nonneg : 0 ≤ q m₀ n₀ := div_nonneg (hnonneg m₀ n₀ hm₀ hn₀) (by positivity)
  have hmain_le : ((k : ℝ) * (l : ℝ) * h m₀ n₀) / ((m : ℝ) * (n : ℝ)) ≤ q m₀ n₀ := by
    have hm0_pos : (0 : ℝ) < (m₀ : ℝ) := by positivity
    have hn0_pos : (0 : ℝ) < (n₀ : ℝ) := by positivity
    have heq : ((k : ℝ) * (l : ℝ) * h m₀ n₀) / ((m : ℝ) * (n : ℝ)) =
        (((k : ℝ) * (m₀ : ℝ)) * ((l : ℝ) * (n₀ : ℝ)) / ((m : ℝ) * (n : ℝ))) * q m₀ n₀ := by
      simp only [q]; field_simp
    rw [heq]
    have hfrac_le : ((k : ℝ) * (m₀ : ℝ)) * ((l : ℝ) * (n₀ : ℝ)) / ((m : ℝ) * (n : ℝ)) ≤ 1 := by
      rw [div_le_one hmn_pos]
      exact mul_le_mul hkm_le hln_le (by positivity) (by positivity)
    exact mul_le_of_le_one_left hq_nonneg hfrac_le
  have hk_le_m : (k : ℝ) ≤ (m : ℝ) := by
    have : k ≤ k * m₀ := Nat.le_mul_of_pos_right k hm₀
    exact_mod_cast this.trans (by omega : k * m₀ ≤ m)
  have hl_le_n : (l : ℝ) ≤ (n : ℝ) := by
    have : l ≤ l * n₀ := Nat.le_mul_of_pos_right l hn₀
    exact_mod_cast this.trans (by omega : l * n₀ ≤ n)
  have hrem_le : ((k : ℝ) * h m₀ s' + (l : ℝ) * h r' n₀ + h r' s') / ((m : ℝ) * (n : ℝ)) ≤
      3 * M / (N : ℝ) := by
    have h1 : h m₀ s' ≤ M := hM_le m₀ s' hm₀ (by omega) hs1 hs2
    have h2 : h r' n₀ ≤ M := hM_le r' n₀ hr1 hr2 hn₀ (by omega)
    have h3 : h r' s' ≤ M := hM_le r' s' hr1 hr2 hs1 hs2
    have hkm : (k : ℝ) * h m₀ s' ≤ (m : ℝ) * M :=
      (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hk_le_m hM_nonneg)
    have hln : (l : ℝ) * h r' n₀ ≤ (n : ℝ) * M :=
      (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hl_le_n hM_nonneg)
    have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hrs : h r' s' ≤ (m : ℝ) * M := h3.trans (le_mul_of_one_le_left hM_nonneg hm1')
    have hnum : (k : ℝ) * h m₀ s' + (l : ℝ) * h r' n₀ + h r' s' ≤
        ((m : ℝ) + (n : ℝ) + (m : ℝ)) * M := by linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := by omega
      positivity
    have hmN_r : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmN'
    have hnN_r : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN'
    calc ((k : ℝ) * h m₀ s' + (l : ℝ) * h r' n₀ + h r' s') / ((m : ℝ) * (n : ℝ))
        ≤ ((m : ℝ) + (n : ℝ) + (m : ℝ)) * M / ((m : ℝ) * (n : ℝ)) :=
          div_le_div_of_nonneg_right hnum hmn_pos.le
      _ = M * (2 / (n : ℝ) + 1 / (m : ℝ)) := by field_simp; ring
      _ ≤ M * (2 / (N : ℝ) + 1 / (N : ℝ)) := by
          gcongr
      _ = 3 * M / (N : ℝ) := by ring
  have hrem_lt : 3 * M / (N : ℝ) < ε / 2 := by
    have hN_gt : (N₀ : ℝ) < (N : ℝ) := by
      have : N₀ < N := by omega
      exact_mod_cast this
    have h6M : 6 * M / ε < (N : ℝ) := lt_trans hN₀ hN_gt
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := by omega
      positivity
    rw [div_lt_iff₀ hε] at h6M
    rw [div_lt_iff₀ hN_pos]
    linarith
  have hq_lt : q m n < L + ε := by
    have hq_le : q m n ≤ ((k : ℝ) * (l : ℝ) * h m₀ n₀) / ((m : ℝ) * (n : ℝ)) +
        ((k : ℝ) * h m₀ s' + (l : ℝ) * h r' n₀ + h r' s') / ((m : ℝ) * (n : ℝ)) := by
      simp only [q]
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hmn_pos.le
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Asymptotic global flat-foldability probability on the square grid**
(`\label{thm:globalff-square}`, `main.tex:177-179, 714-721`): there exists an absolute constant
`c > 0` such that `-Real.log p_{m,n} / (m * n) → c` as `m, n → ∞`, where
`p_{m,n} = stampGridFoldCount m n / 2 ^ (m * n - 1)` is the probability that a uniformly random
locally flat-foldable configuration on `S_{m,n}` is globally flat-foldable. -/
theorem globalff_square_limit :
    ∃ c > 0, Tendsto
      (fun p : ℕ × ℕ ↦
        -Real.log ((stampGridFoldCount p.1 p.2 : ℝ) / (2 : ℝ) ^ (p.1 * p.2 - 1)) /
          ((p.1 : ℝ) * (p.2 : ℝ)))
      (atTop ×ˢ atTop) (𝓝 c) := by
  let h : ℕ → ℕ → ℝ := fun m n ↦
    Real.log ((2 : ℝ) ^ (m + n) * (stampGridFoldCount m n : ℝ))
  have hnonneg : ∀ m n, 1 ≤ m → 1 ≤ n → 0 ≤ h m n := fun m n _ _ ↦ by
    apply Real.log_nonneg
    have ha : (1 : ℝ) ≤ (stampGridFoldCount m n : ℝ) := by
      exact_mod_cast one_le_stampGridFoldCount (m := m) (n := n)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + n) := one_le_pow₀ (by norm_num)
    nlinarith
  have hadd₁ : ∀ m m' n, 1 ≤ m → 1 ≤ m' → 1 ≤ n → h (m + m') n ≤ h m n + h m' n := by
    intro m m' n hm hm' _
    have ha_pos : (0 : ℝ) < (stampGridFoldCount (m + m') n : ℝ) := by
      exact_mod_cast one_le_stampGridFoldCount (m := m + m') (n := n)
    have ha₁_pos : (0 : ℝ) < (stampGridFoldCount m n : ℝ) := by
      exact_mod_cast one_le_stampGridFoldCount (m := m) (n := n)
    have ha₂_pos : (0 : ℝ) < (stampGridFoldCount m' n : ℝ) := by
      exact_mod_cast one_le_stampGridFoldCount (m := m') (n := n)
    have hle : (2 : ℝ) ^ (m + m' + n) * (stampGridFoldCount (m + m') n : ℝ) ≤
        ((2 : ℝ) ^ (m + n) * (stampGridFoldCount m n : ℝ)) *
          ((2 : ℝ) ^ (m' + n) * (stampGridFoldCount m' n : ℝ)) := by
      have hcnt : (stampGridFoldCount (m + m') n : ℝ) ≤
          (2 : ℝ) ^ n * (stampGridFoldCount m n : ℝ) * (stampGridFoldCount m' n : ℝ) := by
        exact_mod_cast stampGridFoldCount_add_left_le hm hm' (n := n)
      calc (2 : ℝ) ^ (m + m' + n) * (stampGridFoldCount (m + m') n : ℝ)
          ≤ (2 : ℝ) ^ (m + m' + n) *
              ((2 : ℝ) ^ n * (stampGridFoldCount m n : ℝ) * (stampGridFoldCount m' n : ℝ)) := by
            gcongr
        _ = ((2 : ℝ) ^ (m + n) * (stampGridFoldCount m n : ℝ)) *
              ((2 : ℝ) ^ (m' + n) * (stampGridFoldCount m' n : ℝ)) := by
            rw [show m + m' + n = (m + n) + m' by omega, pow_add,
              show m' + n = m' + n from rfl, pow_add]; ring
    simp only [h]; rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) hle
  have hadd₂ : ∀ m n n', 1 ≤ m → 1 ≤ n → 1 ≤ n' → h m (n + n') ≤ h m n + h m n' :=
    fun m n n' hm hn hn' ↦ by
      simpa [h, stampGridFoldCount_comm, Nat.add_comm] using hadd₁ n n' m hn hn' hm
  obtain ⟨L, hL⟩ := fekete_two_dim hnonneg hadd₁ hadd₂
  let c : ℝ := Real.log 2 - L
  have hg_ev : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop,
      -Real.log ((stampGridFoldCount p.1 p.2 : ℝ) / (2 : ℝ) ^ (p.1 * p.2 - 1)) /
          ((p.1 : ℝ) * (p.2 : ℝ)) =
        Real.log 2 - h p.1 p.2 / ((p.1 : ℝ) * (p.2 : ℝ)) +
          (((p.1 : ℝ) + (p.2 : ℝ) - 1) / ((p.1 : ℝ) * (p.2 : ℝ))) * Real.log 2 := by
    refine Filter.eventually_of_mem (Filter.prod_mem_prod (Filter.Ici_mem_atTop 1)
      (Filter.Ici_mem_atTop 1)) ?_
    rintro ⟨m, n⟩ ⟨hm, hn⟩
    have hm1 : 1 ≤ m := hm; have hn1 : 1 ≤ n := hn
    have ha_pos : (0 : ℝ) < (stampGridFoldCount m n : ℝ) := by
      exact_mod_cast one_le_stampGridFoldCount (m := m) (n := n)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hcast_mn : ((m * n - 1 : ℕ) : ℝ) = (m : ℝ) * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.mul_pos hm1 hn1), Nat.cast_mul, Nat.cast_one]
    have hlog_div : Real.log ((stampGridFoldCount m n : ℝ) / (2 : ℝ) ^ (m * n - 1)) =
        Real.log (stampGridFoldCount m n : ℝ) - ((m : ℝ) * (n : ℝ) - 1) * Real.log 2 := by
      rw [Real.log_div ha_pos.ne' (by positivity), Real.log_pow, hcast_mn]
    have hlog_h : h m n = ((m : ℝ) + (n : ℝ)) * Real.log 2 +
        Real.log (stampGridFoldCount m n : ℝ) := by
      simp only [h]; rw [Real.log_mul (by positivity) ha_pos.ne', Real.log_pow]; push_cast; ring
    rw [hlog_div, show Real.log (stampGridFoldCount m n : ℝ) =
      h m n - ((m : ℝ) + (n : ℝ)) * Real.log 2 by linarith]; field_simp; ring
  have hrem_tendsto : Tendsto
      (fun p : ℕ × ℕ ↦ (((p.1 : ℝ) + (p.2 : ℝ) - 1) / ((p.1 : ℝ) * (p.2 : ℝ))) * Real.log 2)
      (atTop ×ˢ atTop) (𝓝 0) := by
    have hinv1 : Tendsto (fun p : ℕ × ℕ ↦ (1 : ℝ) / (p.1 : ℝ)) (atTop ×ˢ atTop) (𝓝 0) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp tendsto_fst
    have hinv2 : Tendsto (fun p : ℕ × ℕ ↦ (1 : ℝ) / (p.2 : ℝ)) (atTop ×ˢ atTop) (𝓝 0) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp tendsto_snd
    have hinv12 : Tendsto (fun p : ℕ × ℕ ↦ (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)))
        (atTop ×ˢ atTop) (𝓝 0) := by
      simpa [mul_comm] using hinv1.mul hinv2
    have hsum : Tendsto (fun p : ℕ × ℕ ↦
        ((1 : ℝ) / (p.2 : ℝ) + (1 : ℝ) / (p.1 : ℝ) - (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) *
          Real.log 2) (atTop ×ˢ atTop) (𝓝 ((0 + 0 - 0) * Real.log 2)) :=
      ((hinv2.add hinv1).sub hinv12).mul tendsto_const_nhds
    simp only [add_zero, sub_zero, zero_mul] at hsum
    refine hsum.congr' ?_
    refine Filter.eventually_of_mem (Filter.prod_mem_prod (Filter.Ici_mem_atTop 1)
      (Filter.Ici_mem_atTop 1)) ?_
    rintro ⟨m, n⟩ ⟨hm, hn⟩
    have hm1 : 1 ≤ m := hm; have hn1 : 1 ≤ n := hn
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have hc_tendsto : Tendsto (fun p : ℕ × ℕ ↦
      -Real.log ((stampGridFoldCount p.1 p.2 : ℝ) / (2 : ℝ) ^ (p.1 * p.2 - 1)) /
        ((p.1 : ℝ) * (p.2 : ℝ))) (atTop ×ˢ atTop) (𝓝 c) := by
    have hmain : Tendsto (fun p : ℕ × ℕ ↦
        Real.log 2 - h p.1 p.2 / ((p.1 : ℝ) * (p.2 : ℝ)) +
          (((p.1 : ℝ) + (p.2 : ℝ) - 1) / ((p.1 : ℝ) * (p.2 : ℝ))) * Real.log 2)
        (atTop ×ˢ atTop) (𝓝 (Real.log 2 - L + 0)) :=
      (tendsto_const_nhds.sub hL).add hrem_tendsto
    rw [add_zero] at hmain
    exact hmain.congr' (hg_ev.mono fun p hp ↦ hp.symm)
  have hc_lower : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, (1 / 28160 : ℝ) ≤
      -Real.log ((stampGridFoldCount p.1 p.2 : ℝ) / (2 : ℝ) ^ (p.1 * p.2 - 1)) /
        ((p.1 : ℝ) * (p.2 : ℝ)) := by
    refine Filter.eventually_of_mem (Filter.prod_mem_prod (Filter.Ici_mem_atTop 3)
      (Filter.Ici_mem_atTop 6)) ?_
    rintro ⟨m, n⟩ ⟨hm3, hn6⟩
    have hm3' : 3 ≤ m := hm3; have hn6' : 6 ≤ n := hn6
    have hm1 : 1 ≤ m := hm3'.trans' (by decide)
    have hn1 : 1 ≤ n := hn6'.trans' (by decide)
    have hprob := prob_isFoldableStampGrid_le_exp hm3' hn6'
    rw [← stampGridFoldCount_def, Fintype.card_subtype, card_isLocallyMaekawaGrid hm1 hn1] at hprob
    push_cast at hprob
    have ha_pos : (0 : ℝ) < (stampGridFoldCount m n : ℝ) := by
      exact_mod_cast one_le_stampGridFoldCount (m := m) (n := n)
    have hlog := Real.log_le_log (by positivity) hprob
    rw [Real.log_exp] at hlog
    have hmn_pos : (0 : ℝ) < (m : ℝ) * (n : ℝ) := by positivity
    rw [le_div_iff₀ hmn_pos]; linarith
  have hc_ge : (1 / 28160 : ℝ) ≤ c := ge_of_tendsto hc_tendsto hc_lower
  exact ⟨c, lt_of_lt_of_le (by norm_num) hc_ge, hc_tendsto⟩

private lemma uniformDist_sum_isFoldableStampGrid (m n : ℕ) :
    (∑ σ : Subtype (IsLocallyMaekawaGrid (m := m) (n := n)),
      if IsFoldableStampGrid σ.1 then
        uniformDist (Subtype (IsLocallyMaekawaGrid (m := m) (n := n))) σ else 0) =
      (stampGridFoldCount m n : ℝ) /
        (Fintype.card (Subtype (IsLocallyMaekawaGrid (m := m) (n := n))) : ℝ) := by
  classical
  simp_rw [uniformDist_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  congr 1; exact_mod_cast (by
    rw [stampGridFoldCount_def]
    refine Finset.card_bij (fun σ _ ↦ σ.1)
      (fun _ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun f hf ↦ ⟨⟨f, isLocallyMaekawaGrid_of_isFoldableStampGrid (Finset.mem_filter.mp hf).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩, rfl⟩))

/-- **Exponential upper bound on global flat-foldability (`\label{lem:globalff}`)**: there exists
`c > 0` such that for all `3 ≤ m` and `6 ≤ n`, the `uniformDist` probability of
`IsFoldableStampGrid` is `≤ e^{-cmn}`. -/
theorem lem_globalff :
    ∃ c > 0, ∀ {m n : ℕ}, 3 ≤ m → 6 ≤ n →
      (∑ σ : Subtype (IsLocallyMaekawaGrid (m := m) (n := n)),
        if IsFoldableStampGrid σ.1 then
          uniformDist (Subtype (IsLocallyMaekawaGrid (m := m) (n := n))) σ else 0) ≤
        Real.exp (-c * (m : ℝ) * (n : ℝ)) := by
  refine ⟨1 / 28160, by norm_num, fun {m n} hm hn ↦ ?_⟩
  rw [uniformDist_sum_isFoldableStampGrid, stampGridFoldCount_def]
  exact prob_isFoldableStampGrid_le_exp hm hn

/-- **Asymptotic exponential decay of global flat-foldability (`\label{thm:globalff-square}`)**:
there exist `c > 0` and `r : ℕ × ℕ → ℝ` with `r(m, n) → 0` as `m, n → ∞` such that for all `1 ≤ m`,
`1 ≤ n`, the `uniformDist` probability of global flat-foldability equals
`exp(-c * m * n * (1 + r(m, n)))`. -/
theorem thm_globalff_square :
    ∃ (c : ℝ) (r : ℕ × ℕ → ℝ), 0 < c ∧ Tendsto r (atTop ×ˢ atTop) (𝓝 0) ∧
      ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        (∑ σ : Subtype (IsLocallyMaekawaGrid (m := m) (n := n)),
          if IsFoldableStampGrid σ.1 then
            uniformDist (Subtype (IsLocallyMaekawaGrid (m := m) (n := n))) σ else 0) =
          Real.exp (-c * (m : ℝ) * (n : ℝ) * (1 + r (m, n))) := by
  obtain ⟨c, hc, htend⟩ := globalff_square_limit
  let q : ℕ × ℕ → ℝ := fun p ↦ -Real.log ((stampGridFoldCount p.1 p.2 : ℝ) /
    (2 : ℝ) ^ (p.1 * p.2 - 1)) / ((p.1 : ℝ) * (p.2 : ℝ))
  let r : ℕ × ℕ → ℝ := fun p ↦ q p / c - 1
  have hr : Tendsto r (atTop ×ˢ atTop) (𝓝 0) := by
    simpa [div_self hc.ne'] using (htend.div_const c).sub (tendsto_const_nhds (x := (1 : ℝ)))
  refine ⟨c, r, hc, hr, fun m n hm hn ↦ ?_⟩
  rw [uniformDist_sum_isFoldableStampGrid, Fintype.card_subtype, card_isLocallyMaekawaGrid hm hn,
    Nat.cast_pow, Nat.cast_ofNat]
  have ha : (1 : ℝ) ≤ (stampGridFoldCount m n : ℝ) := by
    exact_mod_cast one_le_stampGridFoldCount (m := m) (n := n)
  have hp_pos : (0 : ℝ) < (stampGridFoldCount m n : ℝ) / (2 : ℝ) ^ (m * n - 1) := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp_arg : -c * (m : ℝ) * (n : ℝ) * (1 + r (m, n)) =
      Real.log ((stampGridFoldCount m n : ℝ) / (2 : ℝ) ^ (m * n - 1)) := by
    dsimp only [r, q]; field_simp [hc.ne', hm_ne, hn_ne]; ring
  rw [hexp_arg, Real.exp_log hp_pos]

end Papers.arxiv_2502_04279
