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

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.OrigamiFlatFold.StampGrid
public import PaperLib.Probability.MarkovChain.GlauberGridColoring
public import Papers.arxiv_2502_04279.Prelims

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Miura-ori Crease Pattern and Bijection with 3-Colorings

Formalizes the structural results of Section 3.3 (`\label{subsec:Miura}`) of Hull, Michelen, and
Yap (`arXiv:2502.04279v1`): the `m × n` Miura-ori crease pattern, local flat-foldability via
Maekawa's theorem and the Big-Little-Big theorem, the Ginepro--Hull bijection with base-pinned
proper 3-colorings of the `m × n` rectangular grid graph (`\label{lem:miura-3-color}`), the
single-face flip characterization (`\label{lem:miura-local}`), and the flippability and lumping
bridge used in `Papers.arxiv_2502_04279.MiuraOriMixing` for `\label{lem:glauber-mix}` and
`\label{thm:mixing-miura}`.

## Main declarations

- `Papers.arxiv_2502_04279.miuraFaceBoundary`: boundary creases of each parallelogram face
  `(r, c) : Fin m × Fin n` in `StampCrease m n`.
- `Papers.arxiv_2502_04279.IsLocallyValidMiura`: local flat-foldability of an MV assignment on
  the `m × n` Miura-ori crease pattern (Maekawa + Big-Little-Big at every interior vertex).
- `Papers.arxiv_2502_04279.miuraColoringEquiv`: the Ginepro--Hull bijection between
  `Subtype (IsLocallyValidMiura m n)` and base-pinned proper 3-colorings of `rectGridGraph m n`
  (`\label{lem:miura-3-color}`).
- `Papers.arxiv_2502_04279.miura_faceFlip_base_counterexample`,
  `Papers.arxiv_2502_04279.miura_faceFlip_path_counterexample`,
  `Papers.arxiv_2502_04279.coloringToMiuraRaw_faceFlip_iff`,
  `Papers.arxiv_2502_04279.miura_faceFlip_iff`: exact single-face flip characterization
  (`\label{lem:miura-local}`), handling `F ≠ (0, 0)`, the base-point case `F = (0, 0)`, and
  the `1 × 3` path counterexample.
- `Papers.arxiv_2502_04279.isFlippableFace_miura_iff`,
  `Papers.arxiv_2502_04279.miuraGlauberLumpingMap`: flippability characterization and 3-to-1
  lumping map from proper 3-colorings to `Subtype (IsLocallyValidMiura m n)`.
- See `Papers.arxiv_2502_04279.MiuraOriMixing` for `glauber_three_coloring_grid_mixing`
  (`\label{lem:glauber-mix}`) and `miura_faceFlip_mixing` (`\label{thm:mixing-miura}`).

## Source correspondence

- `\label{lem:miura-3-color}`: `miuraColoringEquiv`
- `\label{lem:miura-local}`: `miura_faceFlip_iff`, `coloringToMiuraRaw_faceFlip_iff`

## Formalization notes

- In `\label{lem:miura-local}` (`main.tex:512-514`), two edge cases fail literally:
  1. When `2 ≤ m`, `2 ≤ n`, and the base face `F = (0, 0)` is flipped, its unnormalized color
     changes while all other vertices remain fixed; after re-normalizing the pre-colored base
     vertex `(0, 0)` back to `0`, the normalized coloring shifts every vertex `u ≠ (0, 0)` by a
     nonzero constant in `ZMod 3` (`miura_faceFlip_base_counterexample`).
  2. On a `1 × n` path grid (`n ≥ 3`), flipping an interior face `F = (0, c)` disconnects the
     remaining path and can shift all vertices on one side (`miura_faceFlip_path_counterexample`).
  `miura_faceFlip_iff` proves the sharp characterization for `2 ≤ m`, `2 ≤ n` distinguishing
  `F = (0, 0)` and `F ≠ (0, 0)`.
- `Papers.arxiv_2502_04279.MiuraOriMixing` proves the exact `O(m^4 n^9)` mixing bound
  (`miura_faceFlip_mixing`) for all `1 ≤ m`, `1 ≤ n` via strong Markov lumping, 2-step total
  variation contraction, and hitting-time comparison via Peres--Sousi.
-/

public section

namespace Papers.arxiv_2502_04279

open Combinatorics.Grid Finset Matrix OrigamiFlatFold ProbabilityTheory
open scoped BigOperators

/-! ### 3.3.1 Miura-ori crease pattern, face boundaries, and local flat-foldability -/

/-- The set of creases in `StampCrease m n` forming the boundary of face `F = (r, c)` of an
`m × n` Miura-ori tessellation (up to 4 creases: top horizontal, bottom horizontal, left vertical,
and right vertical). -/
def miuraFaceBoundary (m n : ℕ) (F : Fin m × Fin n) : Finset (StampCrease m n) :=
  (if h : 0 < F.1.1 then {.horiz ⟨F.1.1 - 1, by omega⟩ F.2} else ∅) ∪
    (if h : F.1.1 + 1 < m then {.horiz ⟨F.1.1, by omega⟩ F.2} else ∅) ∪
    (if h : 0 < F.2.1 then {.vert F.1 ⟨F.2.1 - 1, by omega⟩} else ∅) ∪
    (if h : F.2.1 + 1 < n then {.vert F.1 ⟨F.2.1, by omega⟩} else ∅)

lemma miuraFaceBoundary_def (m n : ℕ) (F : Fin m × Fin n) :
    miuraFaceBoundary m n F =
      (if h : 0 < F.1.1 then {.horiz ⟨F.1.1 - 1, by omega⟩ F.2} else ∅) ∪
        (if h : F.1.1 + 1 < m then {.horiz ⟨F.1.1, by omega⟩ F.2} else ∅) ∪
        (if h : 0 < F.2.1 then {.vert F.1 ⟨F.2.1 - 1, by omega⟩} else ∅) ∪
        (if h : F.2.1 + 1 < n then {.vert F.1 ⟨F.2.1, by omega⟩} else ∅) := by rfl

private lemma mem_dite_singleton_miura {α : Type*} (P : Prop) [Decidable P] (x : α)
    (f : P → α) : x ∈ (if h : P then ({f h} : Finset α) else ∅) ↔ ∃ h : P, x = f h := by
  split_ifs with h <;> simp [h]

@[simp, grind =]
lemma mem_miuraFaceBoundary_horiz {m n : ℕ} (F : Fin m × Fin n) (r : Fin (m - 1)) (c : Fin n) :
    StampCrease.horiz r c ∈ miuraFaceBoundary m n F ↔
      c = F.2 ∧ ((r : ℕ) + 1 = F.1 ∨ (r : ℕ) = F.1) := by
  rcases F with ⟨⟨fr, hfr⟩, ⟨fc, hfc⟩⟩
  have hr := r.2
  simp only [miuraFaceBoundary_def, Finset.mem_union, mem_dite_singleton_miura,
    StampCrease.horiz.injEq, reduceCtorEq, exists_false, or_false]
  refine ⟨?_, ?_⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · have h2' := congrArg Fin.val h2; dsimp at h2'
      exact ⟨h3, Or.inl (by omega)⟩
    · have h2' := congrArg Fin.val h2; dsimp at h2'
      exact ⟨h3, Or.inr (by omega)⟩
  · rintro ⟨hcol, h1 | h2⟩
    · left; exact ⟨by omega, Fin.ext (by dsimp; omega), hcol⟩
    · right; exact ⟨by omega, Fin.ext (by dsimp; omega), hcol⟩

@[simp, grind =]
lemma mem_miuraFaceBoundary_vert {m n : ℕ} (F : Fin m × Fin n) (r : Fin m) (c : Fin (n - 1)) :
    StampCrease.vert r c ∈ miuraFaceBoundary m n F ↔
      r = F.1 ∧ ((c : ℕ) + 1 = F.2 ∨ (c : ℕ) = F.2) := by
  rcases F with ⟨⟨fr, hfr⟩, ⟨fc, hfc⟩⟩
  have hc := c.2
  simp only [miuraFaceBoundary_def, Finset.mem_union, mem_dite_singleton_miura,
    StampCrease.vert.injEq, reduceCtorEq, exists_false, false_or]
  refine ⟨?_, ?_⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · have h3' := congrArg Fin.val h3; dsimp at h3'
      exact ⟨h2, Or.inl (by omega)⟩
    · have h3' := congrArg Fin.val h3; dsimp at h3'
      exact ⟨h2, Or.inr (by omega)⟩
  · rintro ⟨hrow, h1 | h2⟩
    · left; exact ⟨by omega, hrow, Fin.ext (by dsimp; omega)⟩
    · right; exact ⟨by omega, hrow, Fin.ext (by dsimp; omega)⟩

/-- Local flat-foldability predicate for an MV assignment `σ` on the `m × n` Miura-ori crease
pattern (`\label{fig:Miura}`): at every interior degree-4 vertex `(r, c)`, Maekawa's theorem holds
and the three creases incident to the two adjacent acute sectors (`1, 2, 3` when `r` is even;
`3, 0, 1` when `r` is odd, corresponding to the Big-Little-Big constraint along the horizontal rows
separated by zigzag vertical creases) cannot all have the same sign. -/
def IsLocallyValidMiura (m n : ℕ) (σ : MVAssignment (StampCrease m n)) : Prop :=
  ∀ (r : Fin (m - 1)) (c : Fin (n - 1)),
    let v := stampVertexMV σ r c
    v.SatisfiesMaekawa ∧
      if (r : ℕ) % 2 = 0 then
        ¬ (v 1 = v 2 ∧ v 2 = v 3)
      else
        ¬ (v 3 = v 0 ∧ v 0 = v 1)

lemma isLocallyValidMiura_def (m n : ℕ) (σ : MVAssignment (StampCrease m n)) :
    IsLocallyValidMiura m n σ =
      ∀ (r : Fin (m - 1)) (c : Fin (n - 1)),
        let v := stampVertexMV σ r c
        v.SatisfiesMaekawa ∧
          if (r : ℕ) % 2 = 0 then
            ¬ (v 1 = v 2 ∧ v 2 = v 3)
          else
            ¬ (v 3 = v 0 ∧ v 0 = v 1) := by rfl

@[simp, grind =]
lemma isLocallyValidMiura_iff (m n : ℕ) (σ : MVAssignment (StampCrease m n)) :
    IsLocallyValidMiura m n σ ↔
      ∀ (r : Fin (m - 1)) (c : Fin (n - 1)),
        let v := stampVertexMV σ r c
        v.SatisfiesMaekawa ∧
          if (r : ℕ) % 2 = 0 then
            ¬ (v 1 = v 2 ∧ v 2 = v 3)
          else
            ¬ (v 3 = v 0 ∧ v 0 = v 1) := by
  rw [isLocallyValidMiura_def]

/-- Decidability of `IsLocallyValidMiura`. -/
instance instDecidablePredIsLocallyValidMiura (m n : ℕ) :
    DecidablePred (IsLocallyValidMiura m n) :=
  fun σ ↦ decidable_of_iff _ (isLocallyValidMiura_iff m n σ).symm

private lemma cyclicPred_fin4 (i : Fin (2 * 2)) :
    cyclicPred (by omega : 0 < 2 * 2) i = ![3, 0, 1, 2] i := by
  fin_cases i <;> rw [Fin.ext_iff, cyclicPred_val] <;> decide

private lemma cyclicSucc_fin4 (i : Fin (2 * 2)) :
    cyclicSucc (by omega : 0 < 2 * 2) i = ![1, 2, 3, 0] i := by
  fin_cases i <;> rw [Fin.ext_iff, cyclicSucc_val] <;> decide

private lemma miura_singleVertex_foldable_iff_acute01 {α : ℝ} (hα0 : 0 < α) (hα90 : α < 90)
    (v : MVAssignment (Fin 4)) :
    let ang : Fin (2 * 2) → ℝ := ![α, α, 180 - α, 180 - α]
    IsFoldableFlatVertex (by omega : 0 < 2) ang v ↔
      v.SatisfiesMaekawa ∧ ¬ (v 0 = v 1 ∧ v 1 = v 2) := by
  intro ang
  have hpos : IsPositiveAngleSeq ang := by
    intro i; fin_cases i <;> dsimp [ang] <;> linarith
  have hK : SatisfiesKawasaki ang := by
    rw [satisfiesKawasaki_iff, alternatingAngleSum_def, Fin.sum_univ_four]
    dsimp [ang]; ring
  constructor
  · intro hfold
    refine ⟨satisfiesMaekawa_of_isFoldableFlatVertex (by omega : 0 < 2) hpos hK hfold, ?_⟩
    have hrun : IsLocalMinEqualAngleRun (by omega : 0 < 2) ang ⟨0, by omega⟩ 1 := by
      rw [isLocalMinEqualAngleRun_iff]
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro j hj
        interval_cases j <;> rfl
      · rw [show (⟨0, by omega⟩ : Fin (2 * 2)) = 0 from rfl, cyclicPred_fin4]
        dsimp [ang]; linarith
      · dsimp [ang]; linarith
    intro hall
    have hnot := not_all_eq_of_isLocalMinEqualAngleRun (by omega : 0 < 2) hpos hK hfold hrun (v 0)
    apply hnot
    intro j hj
    interval_cases j
    · rfl
    · exact hall.1.symm
    · exact hall.2.symm.trans hall.1.symm
  · rintro ⟨hM, hblb⟩
    rw [MVAssignment.satisfiesMaekawa_fin_four_iff_prod_toInt_eq_neg_one, Fin.prod_univ_four] at hM
    have hcases :
        (v 0 = .valley ∧ v 1 = .mountain ∧ v 2 = .mountain ∧ v 3 = .mountain) ∨
        (v 0 = .mountain ∧ v 1 = .valley ∧ v 2 = .valley ∧ v 3 = .valley) ∨
        (v 0 = .mountain ∧ v 1 = .valley ∧ v 2 = .mountain ∧ v 3 = .mountain) ∨
        (v 0 = .valley ∧ v 1 = .mountain ∧ v 2 = .valley ∧ v 3 = .valley) ∨
        (v 0 = .mountain ∧ v 1 = .mountain ∧ v 2 = .valley ∧ v 3 = .mountain) ∨
        (v 0 = .valley ∧ v 1 = .valley ∧ v 2 = .mountain ∧ v 3 = .valley) := by
      cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;>
        simp_all
    have hp0 : foldedCreasePos ang 0 = 0 := by
      change foldedCreasePos ang ⟨0, by decide⟩ = 0; rw [foldedCreasePos_zero]
    have hp1 : foldedCreasePos ang 1 = α := by
      change foldedCreasePos ang ⟨(0 : Fin (2 * 2)).1 + 1, by decide⟩ = α
      rw [foldedCreasePos_add_one, hp0]; dsimp [ang]; ring
    have hp2 : foldedCreasePos ang 2 = 0 := by
      change foldedCreasePos ang ⟨(1 : Fin (2 * 2)).1 + 1, by decide⟩ = 0
      rw [foldedCreasePos_add_one, hp1]; dsimp [ang]; ring
    have hp3 : foldedCreasePos ang 3 = 180 - α := by
      change foldedCreasePos ang ⟨(2 : Fin (2 * 2)).1 + 1, by decide⟩ = 180 - α
      rw [foldedCreasePos_add_one, hp2]; dsimp [ang]; ring
    have fin4_cases : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ i : Fin 4, P i :=
      fun h0 h1 h2 h3 i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2; exact h3]
    have hfpos : ∀ i : Fin 4,
        foldedCreasePos ang i = 0 ∨ foldedCreasePos ang i = α ∨
          foldedCreasePos ang i = 180 - α :=
      fin4_cases (Or.inl hp0) (Or.inr (Or.inl hp1)) (Or.inl hp2) (Or.inr (Or.inr hp3))
    have check_perm (a0 a1 a2 a3 : Fin 4) (hinj : Function.Injective ![a0, a1, a2, a3])
        (h1 : ∀ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) * (v i).toInt = 1 ↔
          ![a0, a1, a2, a3] (cyclicPred (by omega) i) < ![a0, a1, a2, a3] i)
        (hno2 : ¬ (min a0 a1 < a2 ∧ a2 < max a0 a1))
        (hno3 : ¬ (min a0 a1 < a3 ∧ a3 < max a0 a1))
        (hcross : ¬ IntervalsCross a3 a0 a1 a2) :
        IsFoldableFlatVertex (by omega : 0 < 2) ang v := by
      let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![a0, a1, a2, a3]
        (Finite.injective_iff_bijective.mp hinj)
      have hσ0 : σ 0 = a0 := rfl
      have hσ1 : σ 1 = a1 := rfl
      have hσ2 : σ 2 = a2 := rfl
      have hσ3 : σ 3 = a3 := rfl
      have hpred0 : cyclicPred (by omega : 0 < 2 * 2) 0 = 3 := by rw [cyclicPred_fin4]; rfl
      have hpred1 : cyclicPred (by omega : 0 < 2 * 2) 1 = 0 := by rw [cyclicPred_fin4]; rfl
      have hpred2 : cyclicPred (by omega : 0 < 2 * 2) 2 = 1 := by rw [cyclicPred_fin4]; rfl
      have hsucc0 : cyclicSucc (by omega : 0 < 2 * 2) 0 = 1 := by rw [cyclicSucc_fin4]; rfl
      have hsucc1 : cyclicSucc (by omega : 0 < 2 * 2) 1 = 2 := by rw [cyclicSucc_fin4]; rfl
      have hsucc2 : cyclicSucc (by omega : 0 < 2 * 2) 2 = 3 := by rw [cyclicSucc_fin4]; rfl
      have hsucc3 : cyclicSucc (by omega : 0 < 2 * 2) 3 = 0 := by rw [cyclicSucc_fin4]; rfl
      refine ⟨σ, fun i ↦ h1 i, ?_, ?_⟩
      · intro i j; revert i; revert j
        refine fin4_cases (fun i hbtw ↦ ?_) (fun i hbtw ↦ ?_)
          (fin4_cases (fun hbtw ↦ ?_) (fun hbtw ↦ ?_) (fun hbtw ↦ ?_) (fun hbtw ↦ ?_))
          (fin4_cases (fun hbtw ↦ ?_) (fun hbtw ↦ ?_) (fun hbtw ↦ ?_) (fun hbtw ↦ ?_))
        · rw [hsucc0, hp0, hp1, min_eq_left hα0.le, max_eq_right hα0.le] at hbtw
          rcases hfpos i with h | h | h <;> rw [h] at hbtw <;> linarith
        · rw [hsucc1, hp1, hp2, min_eq_right hα0.le, max_eq_left hα0.le] at hbtw
          rcases hfpos i with h | h | h <;> rw [h] at hbtw <;> linarith
        · rw [hsucc2, hp0, hp2, hp3, min_eq_left (by linarith)] at hbtw; linarith
        · rw [hpred1, hσ0, hσ1, hσ2]; exact hno2
        · rw [hsucc2, hp2, hp3, min_eq_left (by linarith)] at hbtw; linarith
        · rw [hsucc2, hp2, hp3, max_eq_right (by linarith)] at hbtw; linarith
        · rw [hsucc3, hp3, hp0, min_eq_right (by linarith)] at hbtw; linarith
        · rw [hpred1, hσ0, hσ1, hσ3]; exact hno3
        · rw [hsucc3, hp3, hp0, hp2, min_eq_right (by linarith)] at hbtw; linarith
        · rw [hsucc3, hp3, hp0, max_eq_left (by linarith)] at hbtw; linarith
      · intro i j; revert i j
        refine fin4_cases
          (fin4_cases (fun _ _ ↦ not_intervalsCross_self _ _)
            (fun hev _ ↦ False.elim (by revert hev; decide))
            (fun _ _ ↦ by rw [hpred0, hpred2, hσ3, hσ0, hσ1, hσ2]; exact hcross)
            (fun hev _ ↦ False.elim (by revert hev; decide)))
          (fin4_cases (fun hev _ ↦ False.elim (by revert hev; decide))
            (fun _ _ ↦ not_intervalsCross_self _ _)
            (fun hev _ ↦ False.elim (by revert hev; decide))
            (fun _ hpeq ↦ by rw [hp1, hp3] at hpeq; exfalso; linarith))
          (fin4_cases
            (fun _ _ ↦ by
              rw [hpred2, hpred0, hσ1, hσ2, hσ3, hσ0]
              intro hc; exact hcross (intervalsCross_symm hc))
            (fun hev _ ↦ False.elim (by revert hev; decide))
            (fun _ _ ↦ not_intervalsCross_self _ _)
            (fun hev _ ↦ False.elim (by revert hev; decide)))
          (fin4_cases (fun hev _ ↦ False.elim (by revert hev; decide))
            (fun _ hpeq ↦ by rw [hp3, hp1] at hpeq; exfalso; linarith)
            (fun hev _ ↦ False.elim (by revert hev; decide))
            (fun _ _ ↦ not_intervalsCross_self _ _))
    rcases hcases with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · have hv : ∀ k : Fin 4, v k = ![.valley, .mountain, .mountain, .mountain] k := fun k ↦ by
        fin_cases k <;> simp [h0, h1, h2, h3]
      exact check_perm 1 0 3 2 (by decide)
        (fun i ↦ by fin_cases i <;> rw [cyclicPred_fin4, hv] <;> decide)
        (by decide) (by decide) (by decide)
    · have hv : ∀ k : Fin 4, v k = ![.mountain, .valley, .valley, .valley] k := fun k ↦ by
        fin_cases k <;> simp [h0, h1, h2, h3]
      exact check_perm 2 3 0 1 (by decide)
        (fun i ↦ by fin_cases i <;> rw [cyclicPred_fin4, hv] <;> decide)
        (by decide) (by decide) (by decide)
    · have hv : ∀ k : Fin 4, v k = ![.mountain, .valley, .mountain, .mountain] k := fun k ↦ by
        fin_cases k <;> simp [h0, h1, h2, h3]
      exact check_perm 1 2 3 0 (by decide)
        (fun i ↦ by fin_cases i <;> rw [cyclicPred_fin4, hv] <;> decide)
        (by decide) (by decide) (by decide)
    · have hv : ∀ k : Fin 4, v k = ![.valley, .mountain, .valley, .valley] k := fun k ↦ by
        fin_cases k <;> simp [h0, h1, h2, h3]
      exact check_perm 2 1 0 3 (by decide)
        (fun i ↦ by fin_cases i <;> rw [cyclicPred_fin4, hv] <;> decide)
        (by decide) (by decide) (by decide)
    · have hv : ∀ k : Fin 4, v k = ![.mountain, .mountain, .valley, .mountain] k := fun k ↦ by
        fin_cases k <;> simp [h0, h1, h2, h3]
      exact check_perm 3 2 1 0 (by decide)
        (fun i ↦ by fin_cases i <;> rw [cyclicPred_fin4, hv] <;> decide)
        (by decide) (by decide) (by decide)
    · have hv : ∀ k : Fin 4, v k = ![.valley, .valley, .mountain, .valley] k := fun k ↦ by
        fin_cases k <;> simp [h0, h1, h2, h3]
      exact check_perm 0 1 2 3 (by decide)
        (fun i ↦ by fin_cases i <;> rw [cyclicPred_fin4, hv] <;> decide)
        (by decide) (by decide) (by decide)

/-- Connection to the geometric flat-vertex model (`SingleVertex`): at an even-row degree-4
Miura-ori vertex with sector angles `(180 - α, α, α, 180 - α)` (`0 < α < 90`), geometric
flat-foldability is equivalent to Maekawa's theorem plus `¬ (v 1 = v 2 ∧ v 2 = v 3)`. -/
theorem miura_singleVertex_foldable_iff {α : ℝ} (hα0 : 0 < α) (hα90 : α < 90)
    (v : MVAssignment (Fin 4)) :
    let ang : Fin (2 * 2) → ℝ := ![180 - α, α, α, 180 - α]
    IsFoldableFlatVertex (by omega : 0 < 2) ang v ↔
      v.SatisfiesMaekawa ∧ ¬ (v 1 = v 2 ∧ v 2 = v 3) := by
  intro ang
  let ang₀ : Fin (2 * 2) → ℝ := ![α, α, 180 - α, 180 - α]
  have hK₀ : SatisfiesKawasaki ang₀ := by
    rw [satisfiesKawasaki_iff, alternatingAngleSum_def, Fin.sum_univ_four]; dsimp [ang₀]; ring
  have hang : ang = shiftAngles (by omega : 0 < 2) 3 ang₀ := by
    ext i; fin_cases i <;> simp [shiftAngles_apply, ang, ang₀]
  let v' : MVAssignment (Fin 4) := shiftMV (by omega : 0 < 2) 1 v
  have hv : v = shiftMV (by omega : 0 < 2) 3 v' := by
    ext i; fin_cases i <;> simp [v', shiftMV_apply]
  have hshift : IsFoldableFlatVertex (by omega : 0 < 2) ang v ↔
      IsFoldableFlatVertex (by omega : 0 < 2) ang₀ v' := by
    rw [hang, hv]; exact isFoldableFlatVertex_shift_iff (by omega : 0 < 2) 3 hK₀ v'
  have hiff := miura_singleVertex_foldable_iff_acute01 hα0 hα90 v'
  dsimp only at hiff
  have hM : v'.SatisfiesMaekawa ↔ v.SatisfiesMaekawa := by
    rw [MVAssignment.satisfiesMaekawa_iff, MVAssignment.satisfiesMaekawa_iff,
      mvDiff_shiftMV (by omega : 0 < 2) 1 v]
  have hv0 : v' 0 = v 1 := by simp [v', shiftMV_apply]
  have hv1 : v' 1 = v 2 := by simp [v', shiftMV_apply]
  have hv2 : v' 2 = v 3 := by simp [v', shiftMV_apply]
  rw [hshift, hiff, hM, hv0, hv1, hv2]

/-- Odd-row counterpart of `miura_singleVertex_foldable_iff`: for sector angles
`(α, 180 - α, 180 - α, α)` (`0 < α < 90`), geometric flat-foldability is equivalent to
Maekawa's theorem plus `¬ (v 3 = v 0 ∧ v 0 = v 1)`. -/
theorem miura_singleVertex_foldable_iff_odd {α : ℝ} (hα0 : 0 < α) (hα90 : α < 90)
    (v : MVAssignment (Fin 4)) :
    let ang : Fin (2 * 2) → ℝ := ![α, 180 - α, 180 - α, α]
    IsFoldableFlatVertex (by omega : 0 < 2) ang v ↔
      v.SatisfiesMaekawa ∧ ¬ (v 3 = v 0 ∧ v 0 = v 1) := by
  intro ang
  let ang₀ : Fin (2 * 2) → ℝ := ![α, α, 180 - α, 180 - α]
  have hK₀ : SatisfiesKawasaki ang₀ := by
    rw [satisfiesKawasaki_iff, alternatingAngleSum_def, Fin.sum_univ_four]; dsimp [ang₀]; ring
  have hang : ang = shiftAngles (by omega : 0 < 2) 1 ang₀ := by
    ext i; fin_cases i <;> simp [shiftAngles_apply, ang, ang₀]
  let v' : MVAssignment (Fin 4) := shiftMV (by omega : 0 < 2) 3 v
  have hv : v = shiftMV (by omega : 0 < 2) 1 v' := by
    ext i; fin_cases i <;> simp [v', shiftMV_apply]
  have hshift : IsFoldableFlatVertex (by omega : 0 < 2) ang v ↔
      IsFoldableFlatVertex (by omega : 0 < 2) ang₀ v' := by
    rw [hang, hv]; exact isFoldableFlatVertex_shift_iff (by omega : 0 < 2) 1 hK₀ v'
  have hiff := miura_singleVertex_foldable_iff_acute01 hα0 hα90 v'
  dsimp only at hiff
  have hM : v'.SatisfiesMaekawa ↔ v.SatisfiesMaekawa := by
    rw [MVAssignment.satisfiesMaekawa_iff, MVAssignment.satisfiesMaekawa_iff,
      mvDiff_shiftMV (by omega : 0 < 2) 3 v]
  have hv0 : v' 0 = v 3 := by simp [v', shiftMV_apply]
  have hv1 : v' 1 = v 0 := by simp [v', shiftMV_apply]
  have hv2 : v' 2 = v 1 := by simp [v', shiftMV_apply]
  rw [hshift, hiff, hM, hv0, hv1, hv2]

/-! ### 3.3.2 Ginepro--Hull bijection with base-pinned 3-colorings (`\label{lem:miura-3-color}`) -/

private def fin3ToZMod3 : Fin 3 ≃ ZMod 3 := Equiv.refl _

@[simp]
private lemma fin3ToZMod3_zero : fin3ToZMod3 0 = 0 := rfl

@[simp]
private lemma fin3ToZMod3_symm_zero : fin3ToZMod3.symm 0 = 0 := rfl

private lemma zmod3_mul_ne_zero {a b : ZMod 3} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl ha | exact absurd rfl hb | decide

private lemma zmod3_sub_flip_of_ne {x y z : Fin 3} (hxy : y ≠ x) (hxz : z ≠ x) (hyz : z ≠ y) :
    fin3ToZMod3 z - fin3ToZMod3 x = -(fin3ToZMod3 y - fin3ToZMod3 x) := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    first | exact absurd rfl hxy | exact absurd rfl hxz | exact absurd rfl hyz | decide

private def zmod3OfSign : CreaseSign → ZMod 3
  | .valley => 1
  | .mountain => 2

private lemma zmod3OfSign_ne_zero (s : CreaseSign) : zmod3OfSign s ≠ 0 := by
  cases s <;> decide

private lemma zmod3OfSign_flip (s : CreaseSign) : zmod3OfSign s.flip = -zmod3OfSign s := by
  cases s <;> decide

private lemma zmod3OfSign_injective : Function.Injective zmod3OfSign := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

private def signOfNonzeroZMod3 (x : ZMod 3) : CreaseSign :=
  if x = 1 then .valley else .mountain

private lemma zmod3OfSign_signOfNonzeroZMod3 {x : ZMod 3} (hx : x ≠ 0) :
    zmod3OfSign (signOfNonzeroZMod3 x) = x := by
  fin_cases x
  · exact absurd rfl hx
  · rfl
  · rfl

private lemma signOfNonzeroZMod3_zmod3OfSign (s : CreaseSign) :
    signOfNonzeroZMod3 (zmod3OfSign s) = s := by
  cases s <;> rfl

private lemma signOfNonzeroZMod3_neg {x : ZMod 3} (hx : x ≠ 0) :
    signOfNonzeroZMod3 (-x) = (signOfNonzeroZMod3 x).flip := by
  fin_cases x
  · exact absurd rfl hx
  · rfl
  · rfl

/-- Orientation sign `±1 ∈ ZMod 3` attached to vertical crease `vert r c` (`main.tex:506-510`):
`(-1)^r = +1` (`1`) when `r` is even and `-1` (`2`) when `r` is odd. -/
private def vertOrient (r : ℕ) : ZMod 3 :=
  if r % 2 = 0 then 1 else 2

private lemma vertOrient_sq (r : ℕ) : vertOrient r * vertOrient r = 1 := by
  dsimp [vertOrient]; split_ifs <;> decide

private lemma vertOrient_ne_zero (r : ℕ) : vertOrient r ≠ 0 := by
  dsimp [vertOrient]; split_ifs <;> decide

/-- Directed `ZMod 3` step across horizontal crease `horiz r c` (downward from `(r, c)` to
`(r + 1, c)`). -/
private def horizStep {m n : ℕ} (σ : MVAssignment (StampCrease m n))
    (r : Fin (m - 1)) (c : Fin n) : ZMod 3 :=
  zmod3OfSign (σ (.horiz r c))

/-- Directed `ZMod 3` step across vertical crease `vert r c` (rightward from `(r, c)` to
`(r, c + 1)`). -/
private def vertStep {m n : ℕ} (σ : MVAssignment (StampCrease m n))
    (r : Fin m) (c : Fin (n - 1)) : ZMod 3 :=
  vertOrient r.1 * zmod3OfSign (σ (.vert r c))

private lemma horizStep_ne_zero {m n : ℕ} (σ : MVAssignment (StampCrease m n))
    (r : Fin (m - 1)) (c : Fin n) : horizStep σ r c ≠ 0 :=
  zmod3OfSign_ne_zero _

private lemma vertStep_ne_zero {m n : ℕ} (σ : MVAssignment (StampCrease m n))
    (r : Fin m) (c : Fin (n - 1)) : vertStep σ r c ≠ 0 :=
  zmod3_mul_ne_zero (vertOrient_ne_zero r.1) (zmod3OfSign_ne_zero _)

/-- Core algebraic identity of the Ginepro--Hull bijection: at interior vertex `(r, c)`, the
Miura-ori local flat-foldability condition (Maekawa + Big-Little-Big) holds if and only if the
four `ZMod 3` directed steps around the `2 × 2` plaquette sum to `0` (zero discrete curl). -/
private lemma miura_vertex_iff_plaquette_zero {m n : ℕ} (σ : MVAssignment (StampCrease m n))
    (r : Fin (m - 1)) (c : Fin (n - 1)) :
    ((stampVertexMV σ r c).SatisfiesMaekawa ∧
      if (r : ℕ) % 2 = 0 then
        ¬ (stampVertexMV σ r c 1 = stampVertexMV σ r c 2 ∧
           stampVertexMV σ r c 2 = stampVertexMV σ r c 3)
      else
        ¬ (stampVertexMV σ r c 3 = stampVertexMV σ r c 0 ∧
           stampVertexMV σ r c 0 = stampVertexMV σ r c 1)) ↔
      horizStep σ r ⟨c.1, by omega⟩ + vertStep σ ⟨r.1 + 1, by omega⟩ c =
        vertStep σ ⟨r.1, by omega⟩ c + horizStep σ r ⟨c.1 + 1, by omega⟩ := by
  rw [MVAssignment.satisfiesMaekawa_fin_four_iff_prod_toInt_eq_neg_one, Fin.prod_univ_four]
  simp only [stampVertexMV_zero, stampVertexMV_one, stampVertexMV_two, stampVertexMV_three,
    horizStep, vertStep, vertOrient]
  generalize σ (.horiz r ⟨c.1, by omega⟩) = s0
  generalize σ (.vert ⟨r.1, by omega⟩ c) = s1
  generalize σ (.horiz r ⟨c.1 + 1, by omega⟩) = s2
  generalize σ (.vert ⟨r.1 + 1, by omega⟩ c) = s3
  by_cases hr : r.1 % 2 = 0
  · have hr1 : (r.1 + 1) % 2 ≠ 0 := by omega
    simp only [hr, hr1, ↓reduceIte]
    cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> decide
  · have hr1 : (r.1 + 1) % 2 = 0 := by omega
    simp only [hr, hr1, ↓reduceIte]
    cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> decide

/-- Potential `Fin m × Fin n → ZMod 3` obtained by integrating a Miura-ori MV assignment `σ`
along the L-shaped path `(0, 0) → (r, 0) → (r, c)`. -/
private def miuraPotential {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (σ : MVAssignment (StampCrease m n)) (u : Fin m × Fin n) : ZMod 3 :=
  (∑ i : Fin u.1.1, horizStep σ ⟨i.1, by omega⟩ ⟨0, hn⟩) +
    (∑ j : Fin u.2.1, vertStep σ u.1 ⟨j.1, by omega⟩)

private lemma miuraPotential_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (σ : MVAssignment (StampCrease m n)) :
    miuraPotential hm hn σ (⟨0, hm⟩, ⟨0, hn⟩) = 0 := by
  simp [miuraPotential]

private lemma miuraPotential_step_right {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (σ : MVAssignment (StampCrease m n)) (r : Fin m) (c : Fin (n - 1)) :
    miuraPotential hm hn σ (r, ⟨c.1 + 1, by omega⟩) -
        miuraPotential hm hn σ (r, ⟨c.1, by omega⟩) =
      vertStep σ r c := by
  dsimp [miuraPotential]
  rw [Fin.sum_univ_castSucc]
  simp

private lemma miuraPotential_step_down {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {σ : MVAssignment (StampCrease m n)} (hσ : IsLocallyValidMiura m n σ)
    (r : Fin (m - 1)) (c : Fin n) :
    miuraPotential hm hn σ (⟨r.1 + 1, by omega⟩, c) -
        miuraPotential hm hn σ (⟨r.1, by omega⟩, c) =
      horizStep σ r c := by
  rcases c with ⟨cval, hclt⟩
  induction cval with
  | zero =>
    dsimp [miuraPotential]
    rw [Fin.sum_univ_castSucc]
    simp
  | succ k ih =>
    have hprev := ih (by omega)
    have hplaq := (miura_vertex_iff_plaquette_zero σ r ⟨k, by omega⟩).mp
      (hσ r ⟨k, by omega⟩)
    have hr0 := miuraPotential_step_right hm hn σ ⟨r.1, by omega⟩ ⟨k, by omega⟩
    have hr1 := miuraPotential_step_right hm hn σ ⟨r.1 + 1, by omega⟩ ⟨k, by omega⟩
    have h1 : miuraPotential hm hn σ (⟨r.1 + 1, by omega⟩, ⟨k + 1, hclt⟩) =
        miuraPotential hm hn σ (⟨r.1 + 1, by omega⟩, ⟨k, by omega⟩) +
          vertStep σ ⟨r.1 + 1, by omega⟩ ⟨k, by omega⟩ :=
      eq_add_of_sub_eq' hr1
    have h2 : miuraPotential hm hn σ (⟨r.1, by omega⟩, ⟨k + 1, hclt⟩) =
        miuraPotential hm hn σ (⟨r.1, by omega⟩, ⟨k, by omega⟩) +
          vertStep σ ⟨r.1, by omega⟩ ⟨k, by omega⟩ :=
      eq_add_of_sub_eq' hr0
    rw [h1, h2]
    have h3 : miuraPotential hm hn σ (⟨r.1 + 1, by omega⟩, ⟨k, by omega⟩) =
        miuraPotential hm hn σ (⟨r.1, by omega⟩, ⟨k, by omega⟩) +
          horizStep σ r ⟨k, by omega⟩ :=
      eq_add_of_sub_eq' hprev
    rw [h3]
    calc (miuraPotential hm hn σ (⟨r.1, by omega⟩, ⟨k, by omega⟩) +
            horizStep σ r ⟨k, by omega⟩ +
            vertStep σ ⟨r.1 + 1, by omega⟩ ⟨k, by omega⟩) -
          (miuraPotential hm hn σ (⟨r.1, by omega⟩, ⟨k, by omega⟩) +
            vertStep σ ⟨r.1, by omega⟩ ⟨k, by omega⟩)
        = (horizStep σ r ⟨k, by omega⟩ + vertStep σ ⟨r.1 + 1, by omega⟩ ⟨k, by omega⟩) -
            vertStep σ ⟨r.1, by omega⟩ ⟨k, by omega⟩ := by ring
      _ = (vertStep σ ⟨r.1, by omega⟩ ⟨k, by omega⟩ + horizStep σ r ⟨k + 1, hclt⟩) -
            vertStep σ ⟨r.1, by omega⟩ ⟨k, by omega⟩ := by rw [hplaq]
      _ = horizStep σ r ⟨k + 1, hclt⟩ := by ring

/-- Convert a locally valid `m × n` Miura-ori MV assignment to a base-pinned proper 3-coloring
of `rectGridGraph m n`. -/
private def miuraToColoring {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (σ : Subtype (IsLocallyValidMiura m n)) :
    {c : (rectGridGraph m n).Coloring (Fin 3) // c (⟨0, hm⟩, ⟨0, hn⟩) = 0} :=
  ⟨SimpleGraph.Coloring.mk (fun u ↦ (fin3ToZMod3.symm (miuraPotential hm hn σ.1 u))) <| by
    intro u v hadj
    rw [rectGridGraph_adj_iff] at hadj
    intro heq
    have heq' : miuraPotential hm hn σ.1 u = miuraPotential hm hn σ.1 v :=
      fin3ToZMod3.symm.injective heq
    rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
    · have hstep := miuraPotential_step_right hm hn σ.1 u.1 ⟨u.2.1, by omega⟩
      have hv : v = (u.1, ⟨u.2.1 + 1, by omega⟩) := Prod.ext h1.symm (Fin.ext h2.symm)
      have hu : u = (u.1, ⟨u.2.1, by omega⟩) := Prod.ext rfl (Fin.ext rfl)
      rw [← hv, ← hu, heq', sub_self] at hstep
      exact vertStep_ne_zero σ.1 u.1 ⟨u.2.1, by omega⟩ hstep.symm
    · have hstep := miuraPotential_step_right hm hn σ.1 v.1 ⟨v.2.1, by omega⟩
      have hu : u = (v.1, ⟨v.2.1 + 1, by omega⟩) := Prod.ext h1 (Fin.ext h2.symm)
      have hv : v = (v.1, ⟨v.2.1, by omega⟩) := Prod.ext rfl (Fin.ext rfl)
      rw [← hu, ← hv, heq', sub_self] at hstep
      exact vertStep_ne_zero σ.1 v.1 ⟨v.2.1, by omega⟩ hstep.symm
    · have hstep := miuraPotential_step_down hm hn σ.2 ⟨u.1.1, by omega⟩ u.2
      have hv : v = (⟨u.1.1 + 1, by omega⟩, u.2) := Prod.ext (Fin.ext h1.symm) h2.symm
      have hu : u = (⟨u.1.1, by omega⟩, u.2) := Prod.ext (Fin.ext rfl) rfl
      rw [← hv, ← hu, heq', sub_self] at hstep
      exact horizStep_ne_zero σ.1 ⟨u.1.1, by omega⟩ u.2 hstep.symm
    · have hstep := miuraPotential_step_down hm hn σ.2 ⟨v.1.1, by omega⟩ v.2
      have hu : u = (⟨v.1.1 + 1, by omega⟩, v.2) := Prod.ext (Fin.ext h1.symm) h2
      have hv : v = (⟨v.1.1, by omega⟩, v.2) := Prod.ext (Fin.ext rfl) rfl
      rw [← hu, ← hv, heq', sub_self] at hstep
      exact horizStep_ne_zero σ.1 ⟨v.1.1, by omega⟩ v.2 hstep.symm,
    by
      change fin3ToZMod3.symm (miuraPotential hm hn σ.1 (⟨0, hm⟩, ⟨0, hn⟩)) = 0
      rw [miuraPotential_zero, fin3ToZMod3_symm_zero]⟩

/-- Construct the Miura-ori MV assignment associated to any proper 3-coloring of
`rectGridGraph m n` (invariant under global `ZMod 3` color shifts). -/
def coloringToMiuraRaw {m n : ℕ}
    (c : (rectGridGraph m n).Coloring (Fin 3)) : MVAssignment (StampCrease m n)
  | .horiz r col =>
    signOfNonzeroZMod3
      (fin3ToZMod3 (c (⟨r.1 + 1, by omega⟩, col)) - fin3ToZMod3 (c (⟨r.1, by omega⟩, col)))
  | .vert r col =>
    signOfNonzeroZMod3 (vertOrient r.1 *
      (fin3ToZMod3 (c (r, ⟨col.1 + 1, by omega⟩)) - fin3ToZMod3 (c (r, ⟨col.1, by omega⟩))))

private lemma horizStep_coloringToMiuraRaw {m n : ℕ}
    (c : (rectGridGraph m n).Coloring (Fin 3)) (r : Fin (m - 1)) (col : Fin n) :
    horizStep (coloringToMiuraRaw c) r col =
      fin3ToZMod3 (c (⟨r.1 + 1, by omega⟩, col)) - fin3ToZMod3 (c (⟨r.1, by omega⟩, col)) := by
  have hadj : (rectGridGraph m n).Adj (⟨r.1, by omega⟩, col) (⟨r.1 + 1, by omega⟩, col) := by
    rw [rectGridGraph_adj_iff]; right; exact ⟨rfl, Or.inl rfl⟩
  have hdiff : fin3ToZMod3 (c (⟨r.1 + 1, by omega⟩, col)) -
      fin3ToZMod3 (c (⟨r.1, by omega⟩, col)) ≠ 0 := by
    intro h0
    exact c.valid hadj (fin3ToZMod3.injective (sub_eq_zero.mp h0).symm)
  dsimp [horizStep, coloringToMiuraRaw]
  exact zmod3OfSign_signOfNonzeroZMod3 hdiff

private lemma vertStep_coloringToMiuraRaw {m n : ℕ}
    (c : (rectGridGraph m n).Coloring (Fin 3)) (r : Fin m) (col : Fin (n - 1)) :
    vertStep (coloringToMiuraRaw c) r col =
      fin3ToZMod3 (c (r, ⟨col.1 + 1, by omega⟩)) - fin3ToZMod3 (c (r, ⟨col.1, by omega⟩)) := by
  have hadj : (rectGridGraph m n).Adj (r, ⟨col.1, by omega⟩) (r, ⟨col.1 + 1, by omega⟩) := by
    rw [rectGridGraph_adj_iff]; left; exact ⟨rfl, Or.inl rfl⟩
  have hdiff : fin3ToZMod3 (c (r, ⟨col.1 + 1, by omega⟩)) -
      fin3ToZMod3 (c (r, ⟨col.1, by omega⟩)) ≠ 0 := by
    intro h0
    exact c.valid hadj (fin3ToZMod3.injective (sub_eq_zero.mp h0).symm)
  dsimp [vertStep, coloringToMiuraRaw]
  rw [zmod3OfSign_signOfNonzeroZMod3 (zmod3_mul_ne_zero (vertOrient_ne_zero r.1) hdiff),
    ← mul_assoc, vertOrient_sq, one_mul]

/-- Every proper 3-coloring of `rectGridGraph m n` induces a locally valid Miura-ori MV
assignment. -/
lemma isLocallyValidMiura_coloringToMiuraRaw {m n : ℕ}
    (c : (rectGridGraph m n).Coloring (Fin 3)) :
    IsLocallyValidMiura m n (coloringToMiuraRaw c) := by
  intro r col
  rw [miura_vertex_iff_plaquette_zero, horizStep_coloringToMiuraRaw, vertStep_coloringToMiuraRaw,
    vertStep_coloringToMiuraRaw, horizStep_coloringToMiuraRaw]
  ring

private lemma sum_horizStep_coloringToMiuraRaw {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (c : (rectGridGraph m n).Coloring (Fin 3)) (r : ℕ) (hr : r < m) :
    (∑ i : Fin r, horizStep (coloringToMiuraRaw c) ⟨i.1, by omega⟩ ⟨0, hn⟩) =
      fin3ToZMod3 (c (⟨r, hr⟩, ⟨0, hn⟩)) - fin3ToZMod3 (c (⟨0, hm⟩, ⟨0, hn⟩)) := by
  induction r with
  | zero => simp
  | succ r' ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega), horizStep_coloringToMiuraRaw]
    ring

private lemma sum_vertStep_coloringToMiuraRaw {m n : ℕ} (hn : 1 ≤ n)
    (c : (rectGridGraph m n).Coloring (Fin 3)) (r : Fin m) (col : ℕ) (hcol : col < n) :
    (∑ j : Fin col, vertStep (coloringToMiuraRaw c) r ⟨j.1, by omega⟩) =
      fin3ToZMod3 (c (r, ⟨col, hcol⟩)) - fin3ToZMod3 (c (r, ⟨0, hn⟩)) := by
  induction col with
  | zero => simp
  | succ c' ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega), vertStep_coloringToMiuraRaw]
    ring

/-- **Ginepro--Hull bijection** (`\label{lem:miura-3-color}`): for `1 ≤ m` and `1 ≤ n`, locally
flat-foldable MV assignments on the `m × n` Miura-ori crease pattern are in explicit bijection
with proper 3-colorings of `rectGridGraph m n` whose base vertex `(0, 0)` has color `0`. -/
def miuraColoringEquiv {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Subtype (IsLocallyValidMiura m n) ≃
      {c : (rectGridGraph m n).Coloring (Fin 3) // c (⟨0, hm⟩, ⟨0, hn⟩) = 0} where
  toFun := miuraToColoring hm hn
  invFun c := ⟨coloringToMiuraRaw c.1, isLocallyValidMiura_coloringToMiuraRaw c.1⟩
  left_inv σ := by
    ext e
    cases e with
    | horiz r col =>
      have hstep : horizStep (coloringToMiuraRaw (miuraToColoring hm hn σ).1) r col =
          horizStep σ.1 r col := by
        rw [horizStep_coloringToMiuraRaw]
        dsimp [miuraToColoring]
        change fin3ToZMod3 (fin3ToZMod3.symm _) - fin3ToZMod3 (fin3ToZMod3.symm _) = _
        rw [fin3ToZMod3.apply_symm_apply, fin3ToZMod3.apply_symm_apply]
        exact miuraPotential_step_down hm hn σ.2 r col
      dsimp [horizStep] at hstep
      exact zmod3OfSign_injective hstep
    | vert r col =>
      have hstep : vertStep (coloringToMiuraRaw (miuraToColoring hm hn σ).1) r col =
          vertStep σ.1 r col := by
        rw [vertStep_coloringToMiuraRaw]
        dsimp [miuraToColoring]
        change fin3ToZMod3 (fin3ToZMod3.symm _) - fin3ToZMod3 (fin3ToZMod3.symm _) = _
        rw [fin3ToZMod3.apply_symm_apply, fin3ToZMod3.apply_symm_apply]
        exact miuraPotential_step_right hm hn σ.1 r col
      dsimp [vertStep] at hstep
      have hmul := congrArg (fun x ↦ vertOrient r.1 * x) hstep
      simp only [← mul_assoc, vertOrient_sq, one_mul] at hmul
      exact zmod3OfSign_injective hmul
  right_inv c := by
    ext u
    rcases u with ⟨⟨r, hr⟩, ⟨col, hcol⟩⟩
    have hpot : miuraPotential hm hn (coloringToMiuraRaw c.1) (⟨r, hr⟩, ⟨col, hcol⟩) =
        fin3ToZMod3 (c.1 (⟨r, hr⟩, ⟨col, hcol⟩)) := by
      dsimp [miuraPotential]
      rw [sum_horizStep_coloringToMiuraRaw hm hn c.1 r hr,
        sum_vertStep_coloringToMiuraRaw hn c.1 ⟨r, hr⟩ col hcol, c.2, fin3ToZMod3_zero]
      ring
    change (fin3ToZMod3.symm (miuraPotential hm hn (coloringToMiuraRaw c.1)
      (⟨r, hr⟩, ⟨col, hcol⟩))).val = (c.1 (⟨r, hr⟩, ⟨col, hcol⟩)).val
    rw [hpot, fin3ToZMod3.symm_apply_apply]

lemma miuraColoringEquiv_symm_eq_raw {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (c : {c : (rectGridGraph m n).Coloring (Fin 3) // c (⟨0, hm⟩, ⟨0, hn⟩) = 0}) :
    ((miuraColoringEquiv hm hn).symm c).1 = coloringToMiuraRaw c.1 := by rfl

/-- Shifting every vertex of a proper 3-coloring by a constant `a : ZMod 3`. -/
def shiftColoring {m n : ℕ} (a : ZMod 3)
    (c : (rectGridGraph m n).Coloring (Fin 3)) : (rectGridGraph m n).Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk (fun u ↦ fin3ToZMod3.symm (fin3ToZMod3 (c u) + a)) <| by
    intro u v hadj heq
    have h := fin3ToZMod3.symm.injective heq
    exact c.valid hadj (fin3ToZMod3.injective (add_right_cancel h))

private lemma shiftColoring_apply {m n : ℕ} (a : ZMod 3)
    (c : (rectGridGraph m n).Coloring (Fin 3)) (u : Fin m × Fin n) :
    fin3ToZMod3 (shiftColoring a c u) = fin3ToZMod3 (c u) + a :=
  fin3ToZMod3.apply_symm_apply _

lemma shiftColoring_zero {m n : ℕ} (c : (rectGridGraph m n).Coloring (Fin 3)) :
    shiftColoring 0 c = c := by
  ext u
  change (fin3ToZMod3.symm (fin3ToZMod3 (c u) + 0)).val = (c u).val
  rw [add_zero, fin3ToZMod3.symm_apply_apply]

lemma shiftColoring_add {m n : ℕ} (a b : ZMod 3)
    (c : (rectGridGraph m n).Coloring (Fin 3)) :
    shiftColoring a (shiftColoring b c) = shiftColoring (a + b) c := by
  ext u
  have hl : fin3ToZMod3 (shiftColoring a (shiftColoring b c) u) =
      fin3ToZMod3 (c u) + (a + b) := by
    rw [shiftColoring_apply, shiftColoring_apply]; ring
  have hr : fin3ToZMod3 (shiftColoring (a + b) c u) = fin3ToZMod3 (c u) + (a + b) :=
    shiftColoring_apply (a + b) c u
  exact congrArg Fin.val (fin3ToZMod3.injective (hl.trans hr.symm))

lemma coloringToMiuraRaw_shiftColoring {m n : ℕ} (a : ZMod 3)
    (c : (rectGridGraph m n).Coloring (Fin 3)) :
    coloringToMiuraRaw (shiftColoring a c) = coloringToMiuraRaw c := by
  ext e
  cases e with
  | horiz r col =>
    dsimp [coloringToMiuraRaw]
    rw [shiftColoring_apply, shiftColoring_apply]
    congr 1; ring
  | vert r col =>
    dsimp [coloringToMiuraRaw]
    rw [shiftColoring_apply, shiftColoring_apply]
    congr 2; ring

lemma coloringToMiuraRaw_eq_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (c c' : (rectGridGraph m n).Coloring (Fin 3)) :
    coloringToMiuraRaw c = coloringToMiuraRaw c' ↔ ∃ a : ZMod 3, c' = shiftColoring a c := by
  constructor
  · intro heq
    let a : ZMod 3 := fin3ToZMod3 (c' (⟨0, hm⟩, ⟨0, hn⟩)) - fin3ToZMod3 (c (⟨0, hm⟩, ⟨0, hn⟩))
    refine ⟨a, ?_⟩
    let c₀ : {x : (rectGridGraph m n).Coloring (Fin 3) // x (⟨0, hm⟩, ⟨0, hn⟩) = 0} :=
      ⟨shiftColoring (-fin3ToZMod3 (c (⟨0, hm⟩, ⟨0, hn⟩))) c, by
        apply fin3ToZMod3.injective
        rw [shiftColoring_apply, fin3ToZMod3_zero, add_neg_cancel]⟩
    let c₀' : {x : (rectGridGraph m n).Coloring (Fin 3) // x (⟨0, hm⟩, ⟨0, hn⟩) = 0} :=
      ⟨shiftColoring (-fin3ToZMod3 (c' (⟨0, hm⟩, ⟨0, hn⟩))) c', by
        apply fin3ToZMod3.injective
        rw [shiftColoring_apply, fin3ToZMod3_zero, add_neg_cancel]⟩
    have hraw : ((miuraColoringEquiv hm hn).symm c₀).1 =
        ((miuraColoringEquiv hm hn).symm c₀').1 := by
      simp only [miuraColoringEquiv_symm_eq_raw, c₀, c₀', coloringToMiuraRaw_shiftColoring, heq]
    have h0eq : c₀ = c₀' := (miuraColoringEquiv hm hn).symm.injective (Subtype.ext hraw)
    have hsh := congrArg (fun x ↦ shiftColoring (fin3ToZMod3 (c' (⟨0, hm⟩, ⟨0, hn⟩))) x.1) h0eq
    dsimp [c₀, c₀'] at hsh
    rw [shiftColoring_add, shiftColoring_add, add_neg_cancel, shiftColoring_zero] at hsh
    rw [← hsh]
    congr 1
    dsimp [a]; ring
  · rintro ⟨a, rfl⟩
    exact (coloringToMiuraRaw_shiftColoring a c).symm

/-! ### 3.3.3 Single-face flip characterization (`\label{lem:miura-local}`) -/

private lemma zmod3_sub_flip_adj {m n : ℕ} {c c' : (rectGridGraph m n).Coloring (Fin 3)}
    {F u v : Fin m × Fin n} (hadj : (rectGridGraph m n).Adj u v)
    (hother : ∀ x, x ≠ F → c' x = c x) (hF : c' F ≠ c F) (hmem : u = F ∨ v = F) :
    fin3ToZMod3 (c' v) - fin3ToZMod3 (c' u) = -(fin3ToZMod3 (c v) - fin3ToZMod3 (c u)) := by
  have huv : u ≠ v := (rectGridGraph m n).ne_of_adj hadj
  rcases hmem with rfl | rfl
  · rw [hother v huv.symm]
    have hne1 : c' u ≠ c v := by rw [← hother v huv.symm]; exact c'.valid hadj
    have hneg := zmod3_sub_flip_of_ne (c.valid hadj) hne1 hF
    rw [← neg_sub (fin3ToZMod3 (c' u)), ← neg_sub (fin3ToZMod3 (c u)), hneg]
  · rw [hother u huv]
    exact zmod3_sub_flip_of_ne (c.valid hadj).symm
      (by rw [← hother u huv]; exact (c'.valid hadj).symm) hF

/-- Flipping a single vertex color `F` (to another valid color) corresponds to applying
`faceFlip (miuraFaceBoundary m n) F` to `coloringToMiuraRaw`. -/
lemma coloringToMiuraRaw_faceFlip_of_eq_off {m n : ℕ}
    (c c' : (rectGridGraph m n).Coloring (Fin 3)) (F : Fin m × Fin n)
    (hother : ∀ u, u ≠ F → c' u = c u) (hF : c' F ≠ c F) :
    coloringToMiuraRaw c' = faceFlip (miuraFaceBoundary m n) F (coloringToMiuraRaw c) := by
  ext e
  cases e with
  | horiz r col =>
    let u : Fin m × Fin n := (⟨r.1, by omega⟩, col)
    let v : Fin m × Fin n := (⟨r.1 + 1, by omega⟩, col)
    have hadj : (rectGridGraph m n).Adj u v := by
      rw [rectGridGraph_adj_iff]; right; exact ⟨rfl, Or.inl rfl⟩
    simp only [faceFlip_apply, mem_miuraFaceBoundary_horiz]
    split_ifs with hmem
    · have hmem' : u = F ∨ v = F := by
        rcases hmem with ⟨rfl, h | h⟩
        · exact Or.inr (Prod.ext (Fin.ext h) rfl)
        · exact Or.inl (Prod.ext (Fin.ext h) rfl)
      have hnz : fin3ToZMod3 (c v) - fin3ToZMod3 (c u) ≠ 0 :=
        fun h0 ↦ c.valid hadj (fin3ToZMod3.injective (sub_eq_zero.mp h0).symm)
      dsimp [coloringToMiuraRaw]
      rw [zmod3_sub_flip_adj hadj hother hF hmem', signOfNonzeroZMod3_neg hnz]
    · have hu : u ≠ F := fun h ↦ hmem ⟨(Prod.mk.inj h).2,
        Or.inr (congrArg Fin.val (Prod.mk.inj h).1)⟩
      have hv : v ≠ F := fun h ↦ hmem ⟨(Prod.mk.inj h).2,
        Or.inl (congrArg Fin.val (Prod.mk.inj h).1)⟩
      dsimp [coloringToMiuraRaw]
      rw [hother v hv, hother u hu]
  | vert r col =>
    let u : Fin m × Fin n := (r, ⟨col.1, by omega⟩)
    let v : Fin m × Fin n := (r, ⟨col.1 + 1, by omega⟩)
    have hadj : (rectGridGraph m n).Adj u v := by
      rw [rectGridGraph_adj_iff]; left; exact ⟨rfl, Or.inl rfl⟩
    simp only [faceFlip_apply, mem_miuraFaceBoundary_vert]
    split_ifs with hmem
    · have hmem' : u = F ∨ v = F := by
        rcases hmem with ⟨rfl, h | h⟩
        · exact Or.inr (Prod.ext rfl (Fin.ext h))
        · exact Or.inl (Prod.ext rfl (Fin.ext h))
      have hnz : vertOrient r.1 * (fin3ToZMod3 (c v) - fin3ToZMod3 (c u)) ≠ 0 :=
        zmod3_mul_ne_zero (vertOrient_ne_zero r.1)
          fun h0 ↦ c.valid hadj (fin3ToZMod3.injective (sub_eq_zero.mp h0).symm)
      dsimp [coloringToMiuraRaw]
      rw [zmod3_sub_flip_adj hadj hother hF hmem', mul_neg, signOfNonzeroZMod3_neg hnz]
    · have hu : u ≠ F := fun h ↦ hmem ⟨(Prod.mk.inj h).1,
        Or.inr (congrArg Fin.val (Prod.mk.inj h).2)⟩
      have hv : v ≠ F := fun h ↦ hmem ⟨(Prod.mk.inj h).1,
        Or.inl (congrArg Fin.val (Prod.mk.inj h).2)⟩
      dsimp [coloringToMiuraRaw]
      rw [hother v hv, hother u hu]

private lemma diff_const_on_step_of_not_boundary {m n : ℕ}
    {c c' : (rectGridGraph m n).Coloring (Fin 3)} {F : Fin m × Fin n}
    (hflip : coloringToMiuraRaw c' = faceFlip (miuraFaceBoundary m n) F (coloringToMiuraRaw c)) :
    (∀ (r : Fin (m - 1)) (col : Fin n),
      (⟨r.1, by omega⟩, col) ≠ F → (⟨r.1 + 1, by omega⟩, col) ≠ F →
      fin3ToZMod3 (c' (⟨r.1 + 1, by omega⟩, col)) - fin3ToZMod3 (c (⟨r.1 + 1, by omega⟩, col)) =
        fin3ToZMod3 (c' (⟨r.1, by omega⟩, col)) - fin3ToZMod3 (c (⟨r.1, by omega⟩, col))) ∧
    (∀ (r : Fin m) (col : Fin (n - 1)),
      (r, ⟨col.1, by omega⟩) ≠ F → (r, ⟨col.1 + 1, by omega⟩) ≠ F →
      fin3ToZMod3 (c' (r, ⟨col.1 + 1, by omega⟩)) - fin3ToZMod3 (c (r, ⟨col.1 + 1, by omega⟩)) =
        fin3ToZMod3 (c' (r, ⟨col.1, by omega⟩)) - fin3ToZMod3 (c (r, ⟨col.1, by omega⟩))) := by
  refine ⟨fun r col h1 h2 ↦ ?_, fun r col h1 h2 ↦ ?_⟩
  · have hnot : StampCrease.horiz r col ∉ miuraFaceBoundary m n F := by
      rw [mem_miuraFaceBoundary_horiz]
      rintro ⟨hcol, htop | hbot⟩
      · exact h2 (Prod.ext (Fin.ext htop) hcol)
      · exact h1 (Prod.ext (Fin.ext hbot) hcol)
    have heq := congrFun hflip (.horiz r col)
    rw [faceFlip_apply_notMem _ _ _ hnot] at heq
    have hstep : horizStep (coloringToMiuraRaw c') r col =
        horizStep (coloringToMiuraRaw c) r col := by
      dsimp [horizStep]; rw [heq]
    rw [horizStep_coloringToMiuraRaw, horizStep_coloringToMiuraRaw] at hstep
    calc fin3ToZMod3 (c' (⟨r.1 + 1, by omega⟩, col)) - fin3ToZMod3 (c (⟨r.1 + 1, by omega⟩, col))
        = (fin3ToZMod3 (c' (⟨r.1 + 1, by omega⟩, col)) - fin3ToZMod3 (c' (⟨r.1, by omega⟩, col))) +
            fin3ToZMod3 (c' (⟨r.1, by omega⟩, col)) -
            fin3ToZMod3 (c (⟨r.1 + 1, by omega⟩, col)) := by ring
      _ = (fin3ToZMod3 (c (⟨r.1 + 1, by omega⟩, col)) - fin3ToZMod3 (c (⟨r.1, by omega⟩, col))) +
            fin3ToZMod3 (c' (⟨r.1, by omega⟩, col)) -
            fin3ToZMod3 (c (⟨r.1 + 1, by omega⟩, col)) := by rw [hstep]
      _ = fin3ToZMod3 (c' (⟨r.1, by omega⟩, col)) - fin3ToZMod3 (c (⟨r.1, by omega⟩, col)) := by
          ring
  · have hnot : StampCrease.vert r col ∉ miuraFaceBoundary m n F := by
      rw [mem_miuraFaceBoundary_vert]
      rintro ⟨hr, hright | hleft⟩
      · exact h2 (Prod.ext hr (Fin.ext hright))
      · exact h1 (Prod.ext hr (Fin.ext hleft))
    have heq := congrFun hflip (.vert r col)
    rw [faceFlip_apply_notMem _ _ _ hnot] at heq
    have hstep : vertStep (coloringToMiuraRaw c') r col =
        vertStep (coloringToMiuraRaw c) r col := by
      dsimp [vertStep]; rw [heq]
    rw [vertStep_coloringToMiuraRaw, vertStep_coloringToMiuraRaw] at hstep
    calc fin3ToZMod3 (c' (r, ⟨col.1 + 1, by omega⟩)) - fin3ToZMod3 (c (r, ⟨col.1 + 1, by omega⟩))
        = (fin3ToZMod3 (c' (r, ⟨col.1 + 1, by omega⟩)) - fin3ToZMod3 (c' (r, ⟨col.1, by omega⟩))) +
            fin3ToZMod3 (c' (r, ⟨col.1, by omega⟩)) -
            fin3ToZMod3 (c (r, ⟨col.1 + 1, by omega⟩)) := by ring
      _ = (fin3ToZMod3 (c (r, ⟨col.1 + 1, by omega⟩)) - fin3ToZMod3 (c (r, ⟨col.1, by omega⟩))) +
            fin3ToZMod3 (c' (r, ⟨col.1, by omega⟩)) -
            fin3ToZMod3 (c (r, ⟨col.1 + 1, by omega⟩)) := by rw [hstep]
      _ = fin3ToZMod3 (c' (r, ⟨col.1, by omega⟩)) - fin3ToZMod3 (c (r, ⟨col.1, by omega⟩)) := by
          ring

/-- Around a flipped face `F`, every neighbor `u` of `F` in `rectGridGraph m n` satisfies
`c'(F) - c'(u) = -(c(F) - c(u))` in `ZMod 3`. -/
private lemma diff_neg_on_adj_of_faceFlip {m n : ℕ}
    {c c' : (rectGridGraph m n).Coloring (Fin 3)} {F u : Fin m × Fin n}
    (hflip : coloringToMiuraRaw c' = faceFlip (miuraFaceBoundary m n) F (coloringToMiuraRaw c))
    (hadj : (rectGridGraph m n).Adj F u) :
    fin3ToZMod3 (c' F) - fin3ToZMod3 (c' u) = -(fin3ToZMod3 (c F) - fin3ToZMod3 (c u)) := by
  rw [rectGridGraph_adj_iff] at hadj
  rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
  · have hmem : StampCrease.vert F.1 ⟨F.2.1, by omega⟩ ∈ miuraFaceBoundary m n F := by
      rw [mem_miuraFaceBoundary_vert]; exact ⟨rfl, Or.inr rfl⟩
    have heq := congrFun hflip (.vert F.1 ⟨F.2.1, by omega⟩)
    rw [faceFlip_apply_mem _ _ _ hmem] at heq
    have hstep : vertStep (coloringToMiuraRaw c') F.1 ⟨F.2.1, by omega⟩ =
        -vertStep (coloringToMiuraRaw c) F.1 ⟨F.2.1, by omega⟩ := by
      dsimp [vertStep]; rw [heq, zmod3OfSign_flip, mul_neg]
    rw [vertStep_coloringToMiuraRaw, vertStep_coloringToMiuraRaw] at hstep
    have hu : (F.1, ⟨F.2.1 + 1, by omega⟩) = u := Prod.ext h1 (Fin.ext h2)
    have hF : (F.1, ⟨F.2.1, by omega⟩) = F := Prod.ext rfl (Fin.ext rfl)
    rw [hu, hF] at hstep
    calc fin3ToZMod3 (c' F) - fin3ToZMod3 (c' u)
        = -(fin3ToZMod3 (c' u) - fin3ToZMod3 (c' F)) := by ring
      _ = -(-(fin3ToZMod3 (c u) - fin3ToZMod3 (c F))) := by rw [hstep]
      _ = -(fin3ToZMod3 (c F) - fin3ToZMod3 (c u)) := by ring
  · have hmem : StampCrease.vert u.1 ⟨u.2.1, by omega⟩ ∈ miuraFaceBoundary m n F := by
      rw [mem_miuraFaceBoundary_vert]; exact ⟨h1.symm, Or.inl h2⟩
    have heq := congrFun hflip (.vert u.1 ⟨u.2.1, by omega⟩)
    rw [faceFlip_apply_mem _ _ _ hmem] at heq
    have hstep : vertStep (coloringToMiuraRaw c') u.1 ⟨u.2.1, by omega⟩ =
        -vertStep (coloringToMiuraRaw c) u.1 ⟨u.2.1, by omega⟩ := by
      dsimp [vertStep]; rw [heq, zmod3OfSign_flip, mul_neg]
    rw [vertStep_coloringToMiuraRaw, vertStep_coloringToMiuraRaw] at hstep
    have hF : (u.1, ⟨u.2.1 + 1, by omega⟩) = F := Prod.ext h1.symm (Fin.ext h2)
    have hu : (u.1, ⟨u.2.1, by omega⟩) = u := Prod.ext rfl (Fin.ext rfl)
    rwa [hF, hu] at hstep
  · have hmem : StampCrease.horiz ⟨F.1.1, by omega⟩ F.2 ∈ miuraFaceBoundary m n F := by
      rw [mem_miuraFaceBoundary_horiz]; exact ⟨rfl, Or.inr rfl⟩
    have heq := congrFun hflip (.horiz ⟨F.1.1, by omega⟩ F.2)
    rw [faceFlip_apply_mem _ _ _ hmem] at heq
    have hstep : horizStep (coloringToMiuraRaw c') ⟨F.1.1, by omega⟩ F.2 =
        -horizStep (coloringToMiuraRaw c) ⟨F.1.1, by omega⟩ F.2 := by
      dsimp [horizStep]; rw [heq, zmod3OfSign_flip]
    rw [horizStep_coloringToMiuraRaw, horizStep_coloringToMiuraRaw] at hstep
    have hu : (⟨F.1.1 + 1, by omega⟩, F.2) = u := Prod.ext (Fin.ext h1) h2
    have hF : (⟨F.1.1, by omega⟩, F.2) = F := Prod.ext (Fin.ext rfl) rfl
    rw [hu, hF] at hstep
    calc fin3ToZMod3 (c' F) - fin3ToZMod3 (c' u)
        = -(fin3ToZMod3 (c' u) - fin3ToZMod3 (c' F)) := by ring
      _ = -(-(fin3ToZMod3 (c u) - fin3ToZMod3 (c F))) := by rw [hstep]
      _ = -(fin3ToZMod3 (c F) - fin3ToZMod3 (c u)) := by ring
  · have hmem : StampCrease.horiz ⟨u.1.1, by omega⟩ u.2 ∈ miuraFaceBoundary m n F := by
      rw [mem_miuraFaceBoundary_horiz]; exact ⟨h2.symm, Or.inl h1⟩
    have heq := congrFun hflip (.horiz ⟨u.1.1, by omega⟩ u.2)
    rw [faceFlip_apply_mem _ _ _ hmem] at heq
    have hstep : horizStep (coloringToMiuraRaw c') ⟨u.1.1, by omega⟩ u.2 =
        -horizStep (coloringToMiuraRaw c) ⟨u.1.1, by omega⟩ u.2 := by
      dsimp [horizStep]; rw [heq, zmod3OfSign_flip]
    rw [horizStep_coloringToMiuraRaw, horizStep_coloringToMiuraRaw] at hstep
    have hF : (⟨u.1.1 + 1, by omega⟩, u.2) = F := Prod.ext (Fin.ext h1) h2.symm
    have hu : (⟨u.1.1, by omega⟩, u.2) = u := Prod.ext (Fin.ext rfl) rfl
    rwa [hF, hu] at hstep

private lemma diff_row_const {m n : ℕ}
    {c c' : (rectGridGraph m n).Coloring (Fin 3)} {F : Fin m × Fin n}
    (hflip : coloringToMiuraRaw c' = faceFlip (miuraFaceBoundary m n) F (coloringToMiuraRaw c))
    {r : Fin m} (hr : r ≠ F.1) (c₁ c₂ : Fin n) :
    fin3ToZMod3 (c' (r, c₁)) - fin3ToZMod3 (c (r, c₁)) =
      fin3ToZMod3 (c' (r, c₂)) - fin3ToZMod3 (c (r, c₂)) := by
  have hbase : ∀ k : ℕ, (hk : k < n) →
      fin3ToZMod3 (c' (r, ⟨k, hk⟩)) - fin3ToZMod3 (c (r, ⟨k, hk⟩)) =
        fin3ToZMod3 (c' (r, ⟨0, by omega⟩)) - fin3ToZMod3 (c (r, ⟨0, by omega⟩)) := by
    intro k hk; induction k with
    | zero => rfl
    | succ k' ih =>
      have hstep := (diff_const_on_step_of_not_boundary hflip).2 r ⟨k', by omega⟩
        (fun h ↦ hr (congrArg Prod.fst h)) (fun h ↦ hr (congrArg Prod.fst h))
      exact hstep.trans (ih (by omega))
  exact (hbase c₁.1 c₁.2).trans (hbase c₂.1 c₂.2).symm

private lemma diff_col_const {m n : ℕ}
    {c c' : (rectGridGraph m n).Coloring (Fin 3)} {F : Fin m × Fin n}
    (hflip : coloringToMiuraRaw c' = faceFlip (miuraFaceBoundary m n) F (coloringToMiuraRaw c))
    {col : Fin n} (hcol : col ≠ F.2) (r₁ r₂ : Fin m) :
    fin3ToZMod3 (c' (r₁, col)) - fin3ToZMod3 (c (r₁, col)) =
      fin3ToZMod3 (c' (r₂, col)) - fin3ToZMod3 (c (r₂, col)) := by
  have hbase : ∀ k : ℕ, (hk : k < m) →
      fin3ToZMod3 (c' (⟨k, hk⟩, col)) - fin3ToZMod3 (c (⟨k, hk⟩, col)) =
        fin3ToZMod3 (c' (⟨0, by omega⟩, col)) - fin3ToZMod3 (c (⟨0, by omega⟩, col)) := by
    intro k hk; induction k with
    | zero => rfl
    | succ k' ih =>
      have hstep := (diff_const_on_step_of_not_boundary hflip).1 ⟨k', by omega⟩ col
        (fun h ↦ hcol (congrArg Prod.snd h)) (fun h ↦ hcol (congrArg Prod.snd h))
      exact hstep.trans (ih (by omega))
  exact (hbase r₁.1 r₁.2).trans (hbase r₂.1 r₂.2).symm

/-- **Base-face counterexample to literal `\label{lem:miura-local}` (`main.tex:512-514`)**: on
a `2 × 2` Miura-ori grid, flipping the base face `F = (0, 0)` yields a base-normalized 3-coloring
whose `(0, 0)` value remains `0` while every vertex `u ≠ (0, 0)` changes color. -/
theorem miura_faceFlip_base_counterexample :
    ∃ (σ σ' : Subtype (IsLocallyValidMiura 2 2)),
      σ'.1 = faceFlip (miuraFaceBoundary 2 2) (0, 0) σ.1 ∧
      (miuraColoringEquiv (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) σ').1 (0, 0) =
        (miuraColoringEquiv (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) σ).1 (0, 0) ∧
      ∀ u : Fin 2 × Fin 2, u ≠ (0, 0) →
        (miuraColoringEquiv (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) σ').1 u ≠
          (miuraColoringEquiv (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) σ).1 u := by
  let c₀ : (rectGridGraph 2 2).Coloring (Fin 3) :=
    SimpleGraph.Coloring.mk (fun u ↦ if u.1 = u.2 then 0 else 1) <| by
      intro ⟨r1, c1⟩ ⟨r2, c2⟩ hadj; rw [rectGridGraph_adj_iff] at hadj
      revert r1 c1 r2 c2 hadj; decide
  let c₁ : (rectGridGraph 2 2).Coloring (Fin 3) :=
    SimpleGraph.Coloring.mk
        (fun u ↦ if u = (0, 0) then 0 else if u.1 = u.2 then 1 else 2) <| by
      intro ⟨r1, c1⟩ ⟨r2, c2⟩ hadj; rw [rectGridGraph_adj_iff] at hadj
      revert r1 c1 r2 c2 hadj; decide
  let e := miuraColoringEquiv (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
  refine ⟨e.symm ⟨c₀, rfl⟩, e.symm ⟨c₁, rfl⟩, ?_, ?_, ?_⟩
  · have hsh : shiftColoring 2 c₁ =
        SimpleGraph.Coloring.mk
          (fun u : Fin 2 × Fin 2 ↦ if u = (0, 0) then 2 else c₀ u) (by
            intro ⟨r1, c1⟩ ⟨r2, c2⟩ hadj; rw [rectGridGraph_adj_iff] at hadj
            revert r1 c1 r2 c2 hadj; decide) := by
      ext ⟨r, col⟩; fin_cases r <;> fin_cases col <;> decide
    rw [miuraColoringEquiv_symm_eq_raw, miuraColoringEquiv_symm_eq_raw,
      ← coloringToMiuraRaw_shiftColoring 2 c₁, hsh]
    refine coloringToMiuraRaw_faceFlip_of_eq_off c₀ _ (0, 0) (fun u hu ↦ ?_) (by decide)
    change (if u = (0, 0) then 2 else c₀ u) = c₀ u
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hu
  · rw [e.apply_symm_apply, e.apply_symm_apply]; rfl
  · intro ⟨r, col⟩ hne
    rw [e.apply_symm_apply, e.apply_symm_apply]
    fin_cases r <;> fin_cases col
    · exact absurd rfl hne
    · decide
    · decide
    · decide

/-- **Path counterexample to literal `\label{lem:miura-local}` (`main.tex:512-514`)**: on a
`1 × 3` Miura-ori strip, flipping the non-base face `F = (0, 1)` gives two base-pinned 3-colorings
whose values differ at both `(0, 1)` and `(0, 2)`. -/
theorem miura_faceFlip_path_counterexample :
    ∃ (σ σ' : Subtype (IsLocallyValidMiura 1 3)),
      σ'.1 = faceFlip (miuraFaceBoundary 1 3) (0, 1) σ.1 ∧
      (miuraColoringEquiv (by decide : 1 ≤ 1) (by decide : 1 ≤ 3) σ').1 (0, 1) ≠
        (miuraColoringEquiv (by decide : 1 ≤ 1) (by decide : 1 ≤ 3) σ).1 (0, 1) ∧
      (miuraColoringEquiv (by decide : 1 ≤ 1) (by decide : 1 ≤ 3) σ').1 (0, 2) ≠
        (miuraColoringEquiv (by decide : 1 ≤ 1) (by decide : 1 ≤ 3) σ).1 (0, 2) := by
  let c₀ : (rectGridGraph 1 3).Coloring (Fin 3) :=
    SimpleGraph.Coloring.mk (fun u ↦ ⟨u.2.1, u.2.2⟩) <| by
      intro ⟨r1, c1⟩ ⟨r2, c2⟩ hadj; rw [rectGridGraph_adj_iff] at hadj
      revert r1 c1 r2 c2 hadj; decide
  let c₁ : (rectGridGraph 1 3).Coloring (Fin 3) :=
    SimpleGraph.Coloring.mk
        (fun u ↦ if u.2.1 = 0 then 0 else if u.2.1 = 1 then 2 else 1) <| by
      intro ⟨r1, c1⟩ ⟨r2, c2⟩ hadj; rw [rectGridGraph_adj_iff] at hadj
      revert r1 c1 r2 c2 hadj; decide
  let e := miuraColoringEquiv (by decide : 1 ≤ 1) (by decide : 1 ≤ 3)
  refine ⟨e.symm ⟨c₀, rfl⟩, e.symm ⟨c₁, rfl⟩, ?_, ?_, ?_⟩
  · rw [miuraColoringEquiv_symm_eq_raw, miuraColoringEquiv_symm_eq_raw]
    ext cr
    cases cr with
    | horiz r _ => exact Fin.elim0 r
    | vert r col =>
      fin_cases r; fin_cases col <;>
        simp only [faceFlip_apply, mem_miuraFaceBoundary_vert] <;> decide
  · rw [e.apply_symm_apply, e.apply_symm_apply]; decide
  · rw [e.apply_symm_apply, e.apply_symm_apply]; decide

/-- **Unpinned single-face flip characterization** (`\label{lem:miura-local}`): for `2 ≤ m` and
`2 ≤ n`, `coloringToMiuraRaw c'` equals `faceFlip (miuraFaceBoundary m n) F (coloringToMiuraRaw c)`
if and only if `c'` agrees with a global `ZMod 3`-shift `shiftColoring a c` away from `F` and
differs from `shiftColoring a c` at `F`. -/
theorem coloringToMiuraRaw_faceFlip_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (c c' : (rectGridGraph m n).Coloring (Fin 3)) (F : Fin m × Fin n) :
    coloringToMiuraRaw c' = faceFlip (miuraFaceBoundary m n) F (coloringToMiuraRaw c) ↔
      ∃ a : ZMod 3, c' F ≠ shiftColoring a c F ∧ ∀ u, u ≠ F → c' u = shiftColoring a c u := by
  constructor
  · intro hflip
    let r₀ : Fin m := if F.1.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let c₀ : Fin n := if F.2.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hr₀ : r₀ ≠ F.1 := by
      intro heq; have hval := congrArg Fin.val heq
      dsimp [r₀] at hval; split_ifs at hval <;> dsimp at hval <;> omega
    have hc₀ : c₀ ≠ F.2 := by
      intro heq; have hval := congrArg Fin.val heq
      dsimp [c₀] at hval; split_ifs at hval <;> dsimp at hval <;> omega
    let a : ZMod 3 := fin3ToZMod3 (c' (r₀, c₀)) - fin3ToZMod3 (c (r₀, c₀))
    have hconst : ∀ u : Fin m × Fin n, u ≠ F →
        fin3ToZMod3 (c' u) - fin3ToZMod3 (c u) = a := by
      intro u hu
      by_cases hur : u.1 = F.1
      · have huc : u.2 ≠ F.2 := fun heq ↦ hu (Prod.ext hur heq)
        exact (diff_col_const hflip huc u.1 r₀).trans (diff_row_const hflip hr₀ u.2 c₀)
      · exact (diff_row_const hflip hur u.2 c₀).trans (diff_col_const hflip hc₀ u.1 r₀)
    have hother : ∀ u, u ≠ F → c' u = shiftColoring a c u := by
      intro u hu
      apply fin3ToZMod3.injective
      rw [shiftColoring_apply, ← hconst u hu]
      ring
    refine ⟨a, ?_, hother⟩
    let w : Fin m × Fin n :=
      if h : F.2.1 + 1 < n then (F.1, ⟨F.2.1 + 1, h⟩) else (F.1, ⟨F.2.1 - 1, by omega⟩)
    have hadj : (rectGridGraph m n).Adj F w := by
      rw [rectGridGraph_adj_iff]; left
      dsimp [w]; split_ifs with h
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inr (by change F.2.1 - 1 + 1 = F.2.1; omega)⟩
    have hw_ne : w ≠ F := ((rectGridGraph m n).ne_of_adj hadj).symm
    have hdiff := diff_neg_on_adj_of_faceFlip hflip hadj
    have hcw : fin3ToZMod3 (c' w) = fin3ToZMod3 (c w) + a := by
      rw [hother w hw_ne, shiftColoring_apply]
    have hneq_step : fin3ToZMod3 (c w) - fin3ToZMod3 (c F) ≠ 0 := by
      intro h0
      exact c.valid hadj (fin3ToZMod3.injective (sub_eq_zero.mp h0).symm)
    have h2nz : (2 : ZMod 3) * (fin3ToZMod3 (c w) - fin3ToZMod3 (c F)) ≠ 0 :=
      zmod3_mul_ne_zero (by decide) hneq_step
    have hcalc : fin3ToZMod3 (c' F) - (fin3ToZMod3 (c F) + a) =
        (2 : ZMod 3) * (fin3ToZMod3 (c w) - fin3ToZMod3 (c F)) := by
      rw [hcw] at hdiff
      calc fin3ToZMod3 (c' F) - (fin3ToZMod3 (c F) + a)
          = (fin3ToZMod3 (c' F) - (fin3ToZMod3 (c w) + a)) +
              (fin3ToZMod3 (c w) - fin3ToZMod3 (c F)) := by ring
        _ = -(fin3ToZMod3 (c F) - fin3ToZMod3 (c w)) +
              (fin3ToZMod3 (c w) - fin3ToZMod3 (c F)) := by rw [hdiff]
        _ = (2 : ZMod 3) * (fin3ToZMod3 (c w) - fin3ToZMod3 (c F)) := by ring
    intro hFeq
    apply h2nz
    rw [← hcalc, hFeq, shiftColoring_apply, sub_self]
  · rintro ⟨a, hF, hother⟩
    rw [← coloringToMiuraRaw_shiftColoring a c]
    exact coloringToMiuraRaw_faceFlip_of_eq_off (shiftColoring a c) c' F hother hF

/-- **Single-face flip characterization on base-pinned 3-colorings** (`\label{lem:miura-local}`):
for `2 ≤ m` and `2 ≤ n`, flipping face `F` transforms `σ` into `σ'` if and only if:
- when `F ≠ (0, 0)`, the base-pinned 3-coloring `c'` agrees with `c` at all `u ≠ F` and differs
  from `c` at `F`;
- when `F = (0, 0)`, `c'` agrees away from `(0, 0)` with a nonzero `ZMod 3`-shift
  `shiftColoring a c` (`a ≠ 0`), reflecting re-normalization of the base vertex `(0, 0)` to `0`. -/
theorem miura_faceFlip_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (σ σ' : Subtype (IsLocallyValidMiura m n)) (F : Fin m × Fin n) :
    let base : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let c := (miuraColoringEquiv (by omega : 1 ≤ m) (by omega : 1 ≤ n) σ).1
    let c' := (miuraColoringEquiv (by omega : 1 ≤ m) (by omega : 1 ≤ n) σ').1
    σ'.1 = faceFlip (miuraFaceBoundary m n) F σ.1 ↔
      if F = base then
        ∃ a : ZMod 3, a ≠ 0 ∧ ∀ u, u ≠ base → c' u = shiftColoring a c u
      else
        c' F ≠ c F ∧ ∀ u, u ≠ F → c' u = c u := by
  intro base c c'
  have hσ : σ.1 = coloringToMiuraRaw c := by
    have h := congrArg Subtype.val
      ((miuraColoringEquiv (by omega : 1 ≤ m) (by omega : 1 ≤ n)).symm_apply_apply σ)
    rw [miuraColoringEquiv_symm_eq_raw] at h
    exact h.symm
  have hσ' : σ'.1 = coloringToMiuraRaw c' := by
    have h := congrArg Subtype.val
      ((miuraColoringEquiv (by omega : 1 ≤ m) (by omega : 1 ≤ n)).symm_apply_apply σ')
    rw [miuraColoringEquiv_symm_eq_raw] at h
    exact h.symm
  have hc0 : c base = 0 :=
    (miuraColoringEquiv (by omega : 1 ≤ m) (by omega : 1 ≤ n) σ).2
  have hc'0 : c' base = 0 :=
    (miuraColoringEquiv (by omega : 1 ≤ m) (by omega : 1 ≤ n) σ').2
  rw [hσ, hσ', coloringToMiuraRaw_faceFlip_iff hm hn c c' F]
  split_ifs with hFb
  · subst hFb
    constructor
    · rintro ⟨a, hF, hother⟩
      refine ⟨a, fun ha0 ↦ hF ?_, hother⟩
      rw [ha0, shiftColoring_zero, hc0, hc'0]
    · rintro ⟨a, ha0, hother⟩
      refine ⟨a, fun hF ↦ ha0 ?_, hother⟩
      have h0 := congrArg fin3ToZMod3 hF
      rw [shiftColoring_apply, hc0, hc'0, fin3ToZMod3_zero, zero_add] at h0
      exact h0.symm
  · constructor
    · rintro ⟨a, hF, hother⟩
      have ha0 : a = 0 := by
        have hbase := congrArg fin3ToZMod3 (hother base (Ne.symm hFb))
        rw [shiftColoring_apply, hc0, hc'0, fin3ToZMod3_zero, zero_add] at hbase
        exact hbase.symm
      rw [ha0, shiftColoring_zero] at hF hother
      exact ⟨hF, hother⟩
    · rintro ⟨hF, hother⟩
      exact ⟨0, by simpa [shiftColoring_zero] using hF, by simpa [shiftColoring_zero] using hother⟩

/-- **Non-base single-face flip characterization** (`\label{lem:miura-local}`): for `2 ≤ m`,
`2 ≤ n`, and `F ≠ (0, 0)`, flipping `F` changes the base-pinned 3-coloring `c` solely at `F`. -/
theorem miura_faceFlip_iff_of_ne_base {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (σ σ' : Subtype (IsLocallyValidMiura m n)) {F : Fin m × Fin n}
    (hF : F ≠ (⟨0, by omega⟩, ⟨0, by omega⟩)) :
    let c := (miuraColoringEquiv (by omega : 1 ≤ m) (by omega : 1 ≤ n) σ).1
    let c' := (miuraColoringEquiv (by omega : 1 ≤ m) (by omega : 1 ≤ n) σ').1
    σ'.1 = faceFlip (miuraFaceBoundary m n) F σ.1 ↔ c' F ≠ c F ∧ ∀ u, u ≠ F → c' u = c u := by
  have h := miura_faceFlip_iff hm hn σ σ' F
  dsimp only at h
  rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hF] at h
  exact h

/-- **Flippability criterion for Miura-ori faces** (`\label{lem:miura-local}`): for `2 ≤ m` and
`2 ≤ n`, face `F` is flippable in `coloringToMiuraRaw c` if and only if there exists a color
`k ≠ c F` distinct from the colors of all neighbors of `F` in `rectGridGraph m n` (equivalently,
all neighbors of `F` share the same color). -/
theorem isFlippableFace_miura_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (c : (rectGridGraph m n).Coloring (Fin 3)) (F : Fin m × Fin n) :
    IsFlippableFace (IsLocallyValidMiura m n) (miuraFaceBoundary m n) (coloringToMiuraRaw c) F ↔
      ∃ k : Fin 3, k ≠ c F ∧ ∀ w, (rectGridGraph m n).Adj F w → k ≠ c w := by
  rw [isFlippableFace_iff]
  constructor
  · intro hval
    let σ' : Subtype (IsLocallyValidMiura m n) :=
      ⟨faceFlip (miuraFaceBoundary m n) F (coloringToMiuraRaw c), hval⟩
    let c₁ := (miuraColoringEquiv (by omega : 1 ≤ m) (by omega : 1 ≤ n) σ').1
    have hraw :
        coloringToMiuraRaw c₁ = faceFlip (miuraFaceBoundary m n) F (coloringToMiuraRaw c) := by
      have h := congrArg Subtype.val
        ((miuraColoringEquiv (by omega : 1 ≤ m) (by omega : 1 ≤ n)).symm_apply_apply σ')
      rw [miuraColoringEquiv_symm_eq_raw] at h
      exact h
    obtain ⟨a, hF, hother⟩ := (coloringToMiuraRaw_faceFlip_iff hm hn c c₁ F).mp hraw
    let c' := shiftColoring (-a) c₁
    refine ⟨c' F, ?_, ?_⟩
    · intro heq
      apply hF
      apply fin3ToZMod3.injective
      have h0 := congrArg fin3ToZMod3 heq
      dsimp [c'] at h0
      rw [shiftColoring_apply] at h0
      rw [shiftColoring_apply]
      calc fin3ToZMod3 (c₁ F)
          = (fin3ToZMod3 (c₁ F) + -a) + a := by ring
        _ = fin3ToZMod3 (c F) + a := by rw [h0]
    · intro w hadj hw
      have hwF : w ≠ F := ((rectGridGraph m n).ne_of_adj hadj).symm
      have hcw : c' w = c w := by
        apply fin3ToZMod3.injective
        dsimp [c']
        rw [shiftColoring_apply, hother w hwF, shiftColoring_apply]
        ring
      exact c'.valid hadj (hw.trans hcw.symm)
  · rintro ⟨k, hkF, hkw⟩
    let c' := glauberRecolor c F k hkw
    have hother : ∀ u, u ≠ F → c' u = c u := fun u hu ↦ by
      rw [glauberRecolor_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hu
    have hc'F : c' F ≠ c F := by
      rw [glauberRecolor_apply]
      split_ifs with h
      · exact hkF
      · exact absurd rfl h
    rw [← coloringToMiuraRaw_faceFlip_of_eq_off c c' F hother hc'F]
    exact isLocallyValidMiura_coloringToMiuraRaw c'

/-! ### 3.3.4 3-to-1 lumping map from 3-colorings to Miura-ori assignments -/

/-- Canonical 3-to-1 projection sending a proper 3-coloring `c` of `rectGridGraph m n` to its
locally valid Miura-ori MV assignment `coloringToMiuraRaw c`. -/
def miuraGlauberLumpingMap {m n : ℕ}
    (c : (rectGridGraph m n).Coloring (Fin 3)) : Subtype (IsLocallyValidMiura m n) :=
  ⟨coloringToMiuraRaw c, isLocallyValidMiura_coloringToMiuraRaw c⟩

lemma miuraGlauberLumpingMap_def {m n : ℕ} :
    miuraGlauberLumpingMap (m := m) (n := n) =
      fun c ↦ ⟨coloringToMiuraRaw c, isLocallyValidMiura_coloringToMiuraRaw c⟩ := by rfl

@[simp, grind =]
lemma miuraGlauberLumpingMap_coe {m n : ℕ} (c : (rectGridGraph m n).Coloring (Fin 3)) :
    (miuraGlauberLumpingMap c).1 = coloringToMiuraRaw c := by rfl

lemma miuraGlauberLumpingMap_shiftColoring {m n : ℕ} (a : ZMod 3)
    (c : (rectGridGraph m n).Coloring (Fin 3)) :
    miuraGlauberLumpingMap (shiftColoring a c) = miuraGlauberLumpingMap c :=
  Subtype.ext (coloringToMiuraRaw_shiftColoring a c)

lemma miuraGlauberLumpingMap_eq_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (c c' : (rectGridGraph m n).Coloring (Fin 3)) :
    miuraGlauberLumpingMap c = miuraGlauberLumpingMap c' ↔
      ∃ a : ZMod 3, c' = shiftColoring a c := by
  rw [Subtype.ext_iff, miuraGlauberLumpingMap_coe, miuraGlauberLumpingMap_coe]
  exact coloringToMiuraRaw_eq_iff hm hn c c'

/-- Surjectivity of `miuraGlauberLumpingMap` for `1 ≤ m` and `1 ≤ n`. -/
theorem surjective_miuraGlauberLumpingMap {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Function.Surjective (miuraGlauberLumpingMap (m := m) (n := n)) := by
  intro τ
  refine ⟨(miuraColoringEquiv hm hn τ).1, ?_⟩
  have h := (miuraColoringEquiv hm hn).symm_apply_apply τ
  rw [Subtype.ext_iff, miuraColoringEquiv_symm_eq_raw] at h
  exact Subtype.ext h

/-- Each fiber of `miuraGlauberLumpingMap` has cardinality `3` (`1 ≤ m`, `1 ≤ n`). -/
theorem card_fiber_miuraGlauberLumpingMap {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (τ : Subtype (IsLocallyValidMiura m n)) :
    (Finset.univ.filter fun c : (rectGridGraph m n).Coloring (Fin 3) ↦
      miuraGlauberLumpingMap c = τ).card = 3 := by
  obtain ⟨c₀, rfl⟩ := surjective_miuraGlauberLumpingMap hm hn τ
  have hinj : Function.Injective (fun a : ZMod 3 ↦ shiftColoring a c₀) := by
    intro a b h
    have h0 := congrArg fin3ToZMod3 (DFunLike.congr_fun h (⟨0, hm⟩, ⟨0, hn⟩))
    rw [shiftColoring_apply, shiftColoring_apply] at h0
    exact add_left_cancel h0
  have heq : (Finset.univ.filter fun c : (rectGridGraph m n).Coloring (Fin 3) ↦
      miuraGlauberLumpingMap c = miuraGlauberLumpingMap c₀) =
      Finset.univ.image (fun a : ZMod 3 ↦ shiftColoring a c₀) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, eq_comm,
      miuraGlauberLumpingMap_eq_iff hm hn c₀ c]
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]

private lemma fin3_third_ne {a b : Fin 3} (hab : b ≠ a) :
    let k := fin3ToZMod3.symm (-(fin3ToZMod3 a + fin3ToZMod3 b))
    k ≠ a ∧ k ≠ b := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

private lemma fin3_univ_eq_triple {a b k : Fin 3} (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k) :
    (Finset.univ : Finset (Fin 3)) = {a, b, k} := by
  fin_cases a <;> fin_cases b <;> fin_cases k <;>
    first | exact absurd rfl hab | exact absurd rfl hak | exact absurd rfl hbk | decide

/-- **Single-site Glauber fiber count onto Miura-ori face flips**: for `2 ≤ m` and `2 ≤ n`, among
the 3 color proposals `k : Fin 3` at face `F` from proper 3-coloring `c`, either two leave
`miuraGlauberLumpingMap c` invariant and one performs `faceFlipStep ... F` (when all neighbors of
`F` share one color), or all three stay at `miuraGlauberLumpingMap c` and `F` is unflippable. -/
theorem card_filter_miuraGlauberLumpingMap_glauberStep {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (c : (rectGridGraph m n).Coloring (Fin 3)) (F : Fin m × Fin n)
    (τ : Subtype (IsLocallyValidMiura m n)) :
    ((Finset.univ.filter fun k : Fin 3 ↦
        miuraGlauberLumpingMap (glauberStep c F k) = τ).card : ℝ) =
      2 * (if miuraGlauberLumpingMap c = τ then 1 else 0) +
        (if faceFlipStep (IsLocallyValidMiura m n) (miuraFaceBoundary m n)
            (miuraGlauberLumpingMap c) F = τ then 1 else 0) := by
  let σ := miuraGlauberLumpingMap c
  let w₀ : Fin m × Fin n :=
    if h : F.2.1 + 1 < n then (F.1, ⟨F.2.1 + 1, h⟩) else (F.1, ⟨F.2.1 - 1, by omega⟩)
  have hadj₀ : (rectGridGraph m n).Adj F w₀ := by
    rw [rectGridGraph_adj_iff]; left
    dsimp [w₀]; split_ifs with h
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr (by change F.2.1 - 1 + 1 = F.2.1; omega)⟩
  have hcw₀ : c w₀ ≠ c F := (c.valid hadj₀).symm
  have hs_self : glauberStep c F (c F) = c := by
    ext u; rw [glauberStep_apply]
    split_ifs with h1 h2
    · subst h2; rfl
    · rfl
    · rfl
  have hs_w₀ : glauberStep c F (c w₀) = c := by
    rw [glauberStep_def]
    split_ifs with h
    · exact False.elim (h w₀ hadj₀ rfl)
    · rfl
  by_cases hall : ∀ w, (rectGridGraph m n).Adj F w → c w = c w₀
  · let k₁ : Fin 3 := fin3ToZMod3.symm (-(fin3ToZMod3 (c F) + fin3ToZMod3 (c w₀)))
    obtain ⟨hk1F, hk10⟩ := fin3_third_ne hcw₀
    have hw1 : ∀ w, (rectGridGraph m n).Adj F w → k₁ ≠ c w := by
      intro w hadj; rw [hall w hadj]; exact hk10
    have hs_k1 : miuraGlauberLumpingMap (glauberStep c F k₁) =
        faceFlipStep (IsLocallyValidMiura m n) (miuraFaceBoundary m n) σ F := by
      have hstep : glauberStep c F k₁ = glauberRecolor c F k₁ hw1 := by
        rw [glauberStep_def]
        split_ifs
        rfl
      have hraw : coloringToMiuraRaw (glauberRecolor c F k₁ hw1) =
          faceFlip (miuraFaceBoundary m n) F σ.1 :=
        coloringToMiuraRaw_faceFlip_of_eq_off c (glauberRecolor c F k₁ hw1) F
          (fun u hu ↦ by
            rw [glauberRecolor_apply]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hu)
          (by
            rw [glauberRecolor_apply]
            split_ifs with h
            · exact hk1F
            · exact absurd rfl h)
      have hval : IsLocallyValidMiura m n (faceFlip (miuraFaceBoundary m n) F σ.1) := by
        rw [← hraw]; exact isLocallyValidMiura_coloringToMiuraRaw _
      rw [faceFlipStep_apply_of_pos _ _ σ F hval, hstep]
      exact Subtype.ext hraw
    have huniv := fin3_univ_eq_triple hcw₀.symm hk1F.symm hk10.symm
    rw [← Finset.sum_boole, huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · rw [hs_self, hs_w₀, hs_k1]
      change (if σ = τ then (1 : ℝ) else 0) +
          ((if σ = τ then (1 : ℝ) else 0) +
            (if faceFlipStep (IsLocallyValidMiura m n) (miuraFaceBoundary m n) σ F = τ
              then (1 : ℝ) else 0)) = _
      ring
    · exact fun h ↦ hk10 (Finset.mem_singleton.mp h).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hcw₀ h.symm
      · exact hk1F h.symm
  · push Not at hall
    obtain ⟨w₁, hadj₁, hcw₁⟩ := hall
    have hcw₁F : c w₁ ≠ c F := (c.valid hadj₁).symm
    have hs_w₁ : glauberStep c F (c w₁) = c := by
      rw [glauberStep_def]
      split_ifs with h
      · exact False.elim (h w₁ hadj₁ rfl)
      · rfl
    have huniv := fin3_univ_eq_triple hcw₀.symm hcw₁F.symm hcw₁.symm
    have hnotfl : ¬ IsLocallyValidMiura m n (faceFlip (miuraFaceBoundary m n) F σ.1) := by
      intro hval
      have hfl : IsFlippableFace (IsLocallyValidMiura m n) (miuraFaceBoundary m n)
          (coloringToMiuraRaw c) F := by
        rw [isFlippableFace_iff]; exact hval
      obtain ⟨k, hkF, hkw⟩ := (isFlippableFace_miura_iff hm hn c F).mp hfl
      have hk0 : k ≠ c w₀ := hkw w₀ hadj₀
      have hk1 : k ≠ c w₁ := hkw w₁ hadj₁
      have hkmem : k ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ k
      rw [huniv] at hkmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hkmem
      rcases hkmem with rfl | rfl | rfl
      · exact hkF rfl
      · exact hk0 rfl
      · exact hk1 rfl
    rw [faceFlipStep_apply_of_neg _ _ σ F hnotfl]
    rw [← Finset.sum_boole, huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · rw [hs_self, hs_w₀, hs_w₁]
      change (if σ = τ then (1 : ℝ) else 0) +
          ((if σ = τ then (1 : ℝ) else 0) + (if σ = τ then (1 : ℝ) else 0)) = _
      ring
    · exact fun h ↦ hcw₁ (Finset.mem_singleton.mp h).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hcw₀ h.symm
      · exact hcw₁F h.symm

end Papers.arxiv_2502_04279
