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
public import PaperLib.Combinatorics.OrigamiFlatFold.FaceFlip
public import PaperLib.Combinatorics.OrigamiFlatFold.StampGrid
public import PaperLib.Probability.MarkovChain.DirichletComparison
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.GlauberGridColoring
public import PaperLib.Probability.MarkovChain.HittingTimeMixing
public import Papers.arxiv_2502_04279.MiuraOri
public import Papers.arxiv_2502_04279.SquareTwistAndGrid

import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixing Time of the Miura-ori Face-Flip Markov Chain

Formalizes the mixing-time analysis of Section 3.3 (`\label{subsec:Miura}`) of Hull, Michelen, and
Yap (`arXiv:2502.04279v1`):

- **Primitivity of 3-coloring Glauber dynamics**: for all `1 ≤ m` and `1 ≤ n`,
  `glauberGridColoringMatrix m n 3` is primitive (`isPrimitive_glauberGridColoringMatrix_three`),
  proved via an explicit integer height-function potential descent on proper 3-colorings of
  `rectGridGraph m n` together with bipartite recoloring sweeps.
- **Glauber 3-coloring mixing lemma (`\label{lem:glauber-mix}`)**:
  `glauber_three_coloring_grid_mixing` (`O(m^4 n^9)` mixing of 3-coloring Glauber dynamics via
  Goldberg--Martin--Paterson).
- **Miura-ori mixing theorem (`\label{thm:mixing-miura}`)**: `miura_faceFlip_mixing`, proving an
  `O(m^4 n^9)` upper bound on the `1 / 4`-mixing time of `faceFlipMatrix` on
  `Subtype (IsLocallyValidMiura m n)` for all `1 ≤ m`, `1 ≤ n` (handling `1 × 1`, `1 × n` /
  `m × 1` via `mixingTime_squareGrid_le`, and `2 ≤ m, 2 ≤ n` via strong Markov lumping onto
  `Q = (1 / 3) • 1 + (2 / 3) • P`, 2-step total-variation contraction, superharmonic
  hitting-time comparison, and Peres--Sousi
  `PaperLib.Probability.MarkovChain.exists_const_mixingTime_quarter_le_maxHittingTime`).

## Main declarations

- `Papers.arxiv_2502_04279.glauber_three_coloring_grid_mixing` (`\label{lem:glauber-mix}`).
- `Papers.arxiv_2502_04279.isPrimitive_glauberGridColoringMatrix_three`.
- `Papers.arxiv_2502_04279.miura_faceFlip_mixing` (`\label{thm:mixing-miura}`).

## Source correspondence

- `\label{lem:glauber-mix}`: `glauber_three_coloring_grid_mixing`
- `\label{thm:mixing-miura}`: `miura_faceFlip_mixing`
-/

public section

namespace Papers.arxiv_2502_04279

open Combinatorics.Grid Finset Matrix OrigamiFlatFold ProbabilityTheory
open scoped BigOperators

/-! ### 3.3.5 Glauber dynamics 3-coloring mixing lemma (`\label{lem:glauber-mix}`) -/

/-- **Glauber dynamics mixing on grid 3-colorings** (`\label{lem:glauber-mix}`, Goldberg, Martin,
and Paterson 2004): the single-site Glauber dynamics `glauberGridColoringMatrix m n 3` on proper
3-colorings of `rectGridGraph m n` has `1 / 4`-mixing time `O(m^4 n^9)` for all `1 ≤ m`, `1 ≤ n`. -/
theorem glauber_three_coloring_grid_mixing :
    ∃ C > 0, ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
      ((glauberGridColoringMatrix m n 3).mixingTime
        (uniformDist ((rectGridGraph m n).Coloring (Fin 3))) (1 / 4) : ℝ) ≤
        C * (m : ℝ) ^ 4 * (n : ℝ) ^ 9 :=
  ProbabilityTheory.glauber_grid_three_coloring_mixing

/-! ### 3.3.6 Primitivity of 3-coloring Glauber dynamics via integer height lift -/

private def fin3ZMod3Equiv : Fin 3 ≃ ZMod 3 where
  toFun x := (x.1 : ZMod 3)
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv x := Fin.ext (ZMod.val_cast_of_lt x.2)
  right_inv z := ZMod.natCast_zmod_val z

private def zmod3ToUnitInt (x : ZMod 3) : ℤ :=
  if x = 0 then 0 else if x = 1 then 1 else -1

private lemma zmod3ToUnitInt_cast (x : ZMod 3) : (zmod3ToUnitInt x : ZMod 3) = x := by
  revert x; decide

private lemma zmod3ToUnitInt_neg (x : ZMod 3) : zmod3ToUnitInt (-x) = -zmod3ToUnitInt x := by
  fin_cases x <;> decide

private lemma zmod3ToUnitInt_abs {x : ZMod 3} (hx : x ≠ 0) :
    zmod3ToUnitInt x = 1 ∨ zmod3ToUnitInt x = -1 := by
  revert x hx; decide

private lemma zmod3ToUnitInt_curl {a b c d : ZMod 3}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hsum : a + b + c + d = 0) :
    zmod3ToUnitInt a + zmod3ToUnitInt b + zmod3ToUnitInt c + zmod3ToUnitInt d = 0 := by
  revert a b c d ha hb hc hd hsum; decide

private def colorZ {m n : ℕ} (c : (rectGridGraph m n).Coloring (Fin 3))
    (u : Fin m × Fin n) : ZMod 3 :=
  fin3ZMod3Equiv (c u)

private lemma colorZ_ne_of_adj {m n : ℕ} (c : (rectGridGraph m n).Coloring (Fin 3))
    {u w : Fin m × Fin n} (hadj : (rectGridGraph m n).Adj u w) :
    colorZ c w - colorZ c u ≠ 0 := by
  intro h0
  exact c.valid hadj (fin3ZMod3Equiv.injective (sub_eq_zero.mp h0).symm)

private def horizSegSum {m n : ℕ} (c : (rectGridGraph m n).Coloring (Fin 3))
    (r : Fin m) : ℕ → ℤ
  | 0 => 0
  | j + 1 =>
    horizSegSum c r j +
      if hj : j + 1 < n then
        zmod3ToUnitInt (colorZ c (r, ⟨j + 1, hj⟩) - colorZ c (r, ⟨j, by omega⟩))
      else 0

private def vertSegSum {m n : ℕ} (c : (rectGridGraph m n).Coloring (Fin 3))
    (k : Fin n) : ℕ → ℤ
  | 0 => 0
  | i + 1 =>
    vertSegSum c k i +
      if hi : i + 1 < m then
        zmod3ToUnitInt (colorZ c (⟨i + 1, hi⟩, k) - colorZ c (⟨i, by omega⟩, k))
      else 0

private def heightLift {m n : ℕ} (hm : 1 ≤ m)
    (c : (rectGridGraph m n).Coloring (Fin 3)) (u : Fin m × Fin n) : ℤ :=
  horizSegSum c ⟨0, hm⟩ u.2.1 + vertSegSum c u.2 u.1.1

private lemma heightLift_base {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (c : (rectGridGraph m n).Coloring (Fin 3)) :
    heightLift hm c (⟨0, hm⟩, ⟨0, hn⟩) = 0 := by
  simp [heightLift, horizSegSum, vertSegSum]

private lemma horizSegSum_step_lt {m n : ℕ} (c : (rectGridGraph m n).Coloring (Fin 3))
    (r : Fin m) {j : ℕ} (hj : j + 1 < n) :
    horizSegSum c r (j + 1) - horizSegSum c r j =
      zmod3ToUnitInt (colorZ c (r, ⟨j + 1, hj⟩) - colorZ c (r, ⟨j, by omega⟩)) := by
  simp [horizSegSum, hj]

private lemma vertSegSum_step_lt {m n : ℕ} (c : (rectGridGraph m n).Coloring (Fin 3))
    (k : Fin n) {i : ℕ} (hi : i + 1 < m) :
    vertSegSum c k (i + 1) - vertSegSum c k i =
      zmod3ToUnitInt (colorZ c (⟨i + 1, hi⟩, k) - colorZ c (⟨i, by omega⟩, k)) := by
  simp [vertSegSum, hi]

private lemma cell_curl_eq_zero {m n : ℕ} (c : (rectGridGraph m n).Coloring (Fin 3))
    {i j : ℕ} (hi : i + 1 < m) (hj : j + 1 < n) :
    let u00 : Fin m × Fin n := (⟨i, by omega⟩, ⟨j, by omega⟩)
    let u01 : Fin m × Fin n := (⟨i, by omega⟩, ⟨j + 1, hj⟩)
    let u11 : Fin m × Fin n := (⟨i + 1, hi⟩, ⟨j + 1, hj⟩)
    let u10 : Fin m × Fin n := (⟨i + 1, hi⟩, ⟨j, by omega⟩)
    zmod3ToUnitInt (colorZ c u01 - colorZ c u00) +
      zmod3ToUnitInt (colorZ c u11 - colorZ c u01) +
      zmod3ToUnitInt (colorZ c u10 - colorZ c u11) +
      zmod3ToUnitInt (colorZ c u00 - colorZ c u10) = 0 := by
  intro u00 u01 u11 u10
  have hadj01 : (rectGridGraph m n).Adj u00 u01 := by
    rw [rectGridGraph_adj_iff]; exact Or.inl ⟨rfl, Or.inl rfl⟩
  have hadj12 : (rectGridGraph m n).Adj u01 u11 := by
    rw [rectGridGraph_adj_iff]; exact Or.inr ⟨rfl, Or.inl rfl⟩
  have hadj23 : (rectGridGraph m n).Adj u11 u10 := by
    rw [rectGridGraph_adj_iff]; exact Or.inl ⟨rfl, Or.inr rfl⟩
  have hadj30 : (rectGridGraph m n).Adj u10 u00 := by
    rw [rectGridGraph_adj_iff]; exact Or.inr ⟨rfl, Or.inr rfl⟩
  exact zmod3ToUnitInt_curl
    (colorZ_ne_of_adj c hadj01) (colorZ_ne_of_adj c hadj12)
    (colorZ_ne_of_adj c hadj23) (colorZ_ne_of_adj c hadj30) (by ring)

private lemma horiz_vert_comm {m n : ℕ} (hm : 1 ≤ m)
    (c : (rectGridGraph m n).Coloring (Fin 3))
    (r : ℕ) (hr : r < m) {j : ℕ} (hj : j + 1 < n) :
    (horizSegSum c ⟨0, hm⟩ (j + 1) - horizSegSum c ⟨0, hm⟩ j) +
        (vertSegSum c ⟨j + 1, hj⟩ r - vertSegSum c ⟨j, by omega⟩ r) =
      zmod3ToUnitInt (colorZ c (⟨r, hr⟩, ⟨j + 1, hj⟩) - colorZ c (⟨r, hr⟩, ⟨j, by omega⟩)) := by
  induction r with
  | zero =>
    simp only [vertSegSum, sub_zero, add_zero]
    exact horizSegSum_step_lt c ⟨0, hm⟩ hj
  | succ r ih =>
    have hr' : r < m := by omega
    have ih' := ih hr'
    have hcurl := cell_curl_eq_zero c hr hj
    dsimp only at hcurl
    have hv1 := vertSegSum_step_lt c ⟨j + 1, hj⟩ hr
    have hv0 := vertSegSum_step_lt c ⟨j, by omega⟩ hr
    have hneg1 : zmod3ToUnitInt
        (colorZ c (⟨r + 1, hr⟩, ⟨j, by omega⟩) - colorZ c (⟨r + 1, hr⟩, ⟨j + 1, hj⟩)) =
      -zmod3ToUnitInt
        (colorZ c (⟨r + 1, hr⟩, ⟨j + 1, hj⟩) - colorZ c (⟨r + 1, hr⟩, ⟨j, by omega⟩)) := by
      rw [← zmod3ToUnitInt_neg]; congr 1; ring
    have hneg2 : zmod3ToUnitInt
        (colorZ c (⟨r, hr'⟩, ⟨j, by omega⟩) - colorZ c (⟨r + 1, hr⟩, ⟨j, by omega⟩)) =
      -zmod3ToUnitInt
        (colorZ c (⟨r + 1, hr⟩, ⟨j, by omega⟩) - colorZ c (⟨r, hr'⟩, ⟨j, by omega⟩)) := by
      rw [← zmod3ToUnitInt_neg]; congr 1; ring
    rw [hneg1, hneg2] at hcurl
    linarith

private lemma heightLift_sub_of_adj {m n : ℕ} (hm : 1 ≤ m)
    (c : (rectGridGraph m n).Coloring (Fin 3)) {u w : Fin m × Fin n}
    (hadj : (rectGridGraph m n).Adj u w) :
    heightLift hm c w - heightLift hm c u = zmod3ToUnitInt (colorZ c w - colorZ c u) := by
  rw [rectGridGraph_adj_iff] at hadj
  rcases hadj with ⟨hur, huc | hwc⟩ | ⟨huc, hur | hwr⟩
  · rcases u with ⟨ur, uc⟩; rcases w with ⟨wr, wc⟩
    dsimp only at hur huc
    subst hur
    have hwc_lt : uc.1 + 1 < n := by omega
    have hwc_eq : wc = ⟨uc.1 + 1, hwc_lt⟩ := Fin.ext huc.symm
    subst hwc_eq
    have hcomm := horiz_vert_comm hm c ur.1 ur.2 hwc_lt
    simp only [heightLift]
    have hfin : (⟨ur.1, ur.2⟩ : Fin m) = ur := rfl
    rw [hfin] at hcomm
    linarith
  · rcases u with ⟨ur, uc⟩; rcases w with ⟨wr, wc⟩
    dsimp only at hur hwc
    subst hur
    have huc_lt : wc.1 + 1 < n := by omega
    have huc_eq : uc = ⟨wc.1 + 1, huc_lt⟩ := Fin.ext hwc.symm
    subst huc_eq
    have hcomm := horiz_vert_comm hm c ur.1 ur.2 huc_lt
    simp only [heightLift]
    have hfin : (⟨ur.1, ur.2⟩ : Fin m) = ur := rfl
    rw [hfin] at hcomm
    have hneg : zmod3ToUnitInt (colorZ c (ur, ⟨wc.1, by omega⟩) -
          colorZ c (ur, ⟨wc.1 + 1, huc_lt⟩)) =
        -zmod3ToUnitInt (colorZ c (ur, ⟨wc.1 + 1, huc_lt⟩) -
          colorZ c (ur, ⟨wc.1, by omega⟩)) := by
      rw [← zmod3ToUnitInt_neg]; congr 1; ring
    rw [hneg]
    linarith
  · rcases u with ⟨ur, uc⟩; rcases w with ⟨wr, wc⟩
    dsimp only at huc hur
    subst huc
    have hwr_lt : ur.1 + 1 < m := by omega
    have hwr_eq : wr = ⟨ur.1 + 1, hwr_lt⟩ := Fin.ext hur.symm
    subst hwr_eq
    simp only [heightLift]
    have hv := vertSegSum_step_lt c uc hwr_lt
    linarith
  · rcases u with ⟨ur, uc⟩; rcases w with ⟨wr, wc⟩
    dsimp only at huc hwr
    subst huc
    have hur_lt : wr.1 + 1 < m := by omega
    have hur_eq : ur = ⟨wr.1 + 1, hur_lt⟩ := Fin.ext hwr.symm
    subst hur_eq
    simp only [heightLift]
    have hv := vertSegSum_step_lt c uc hur_lt
    have hneg : zmod3ToUnitInt (colorZ c (⟨wr.1, by omega⟩, uc) -
          colorZ c (⟨wr.1 + 1, hur_lt⟩, uc)) =
        -zmod3ToUnitInt (colorZ c (⟨wr.1 + 1, hur_lt⟩, uc) -
          colorZ c (⟨wr.1, by omega⟩, uc)) := by
      rw [← zmod3ToUnitInt_neg]; congr 1; ring
    rw [hneg]
    linarith

private lemma heightLift_adj_pm_one {m n : ℕ} (hm : 1 ≤ m)
    (c : (rectGridGraph m n).Coloring (Fin 3)) {u w : Fin m × Fin n}
    (hadj : (rectGridGraph m n).Adj u w) :
    heightLift hm c w = heightLift hm c u + 1 ∨
      heightLift hm c w = heightLift hm c u - 1 := by
  have hd := heightLift_sub_of_adj hm c hadj
  rcases zmod3ToUnitInt_abs (colorZ_ne_of_adj c hadj) with h1 | h1 <;> [left; right] <;>
    linarith

private lemma heightLift_cast_zmod3 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (c : (rectGridGraph m n).Coloring (Fin 3)) (u : Fin m × Fin n) :
    (heightLift hm c u : ZMod 3) = colorZ c u - colorZ c (⟨0, hm⟩, ⟨0, hn⟩) := by
  rcases u with ⟨⟨ur, hur⟩, ⟨uc, huc⟩⟩
  have h1 : ∀ j : ℕ, (hj : j < n) →
      (horizSegSum c ⟨0, hm⟩ j : ZMod 3) =
        colorZ c (⟨0, hm⟩, ⟨j, hj⟩) - colorZ c (⟨0, hm⟩, ⟨0, hn⟩) := by
    intro j; induction j with
    | zero => intro _; simp [horizSegSum]
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      simp only [horizSegSum, hj, ↓reduceDIte, Int.cast_add, zmod3ToUnitInt_cast]
      rw [ih']; ring
  have h2 : ∀ i : ℕ, (hi : i < m) →
      (vertSegSum c ⟨uc, huc⟩ i : ZMod 3) =
        colorZ c (⟨i, hi⟩, ⟨uc, huc⟩) - colorZ c (⟨0, hm⟩, ⟨uc, huc⟩) := by
    intro i; induction i with
    | zero => intro _; simp [vertSegSum]
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      simp only [vertSegSum, hi, ↓reduceDIte, Int.cast_add, zmod3ToUnitInt_cast]
      rw [ih']; ring
  simp only [heightLift, Int.cast_add]
  rw [h1 uc huc, h2 ur hur]; ring

private lemma heightLift_parity {m n : ℕ} (hm : 1 ≤ m)
    (c : (rectGridGraph m n).Coloring (Fin 3)) (u : Fin m × Fin n) :
    (heightLift hm c u : ZMod 2) = ((u.1.1 + u.2.1 : ℕ) : ZMod 2) := by
  rcases u with ⟨⟨ur, hur⟩, ⟨uc, huc⟩⟩
  have h1 : ∀ j : ℕ, (hj : j < n) →
      (horizSegSum c ⟨0, hm⟩ j : ZMod 2) = (j : ZMod 2) := by
    intro j; induction j with
    | zero => intro _; simp [horizSegSum]
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have hadj : (rectGridGraph m n).Adj
          (⟨0, hm⟩, ⟨j, by omega⟩) (⟨0, hm⟩, ⟨j + 1, hj⟩) := by
        rw [rectGridGraph_adj_iff]; exact Or.inl ⟨rfl, Or.inl rfl⟩
      have hne := colorZ_ne_of_adj c hadj
      have hpm : (zmod3ToUnitInt (colorZ c (⟨0, hm⟩, ⟨j + 1, hj⟩) -
          colorZ c (⟨0, hm⟩, ⟨j, by omega⟩)) : ZMod 2) = 1 := by
        rcases zmod3ToUnitInt_abs hne with h | h <;> rw [h] <;> decide
      simp only [horizSegSum, hj, ↓reduceDIte, Int.cast_add, ih', hpm]
      push_cast; ring
  have h2 : ∀ i : ℕ, (hi : i < m) →
      (vertSegSum c ⟨uc, huc⟩ i : ZMod 2) = (i : ZMod 2) := by
    intro i; induction i with
    | zero => intro _; simp [vertSegSum]
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      have hadj : (rectGridGraph m n).Adj
          (⟨i, by omega⟩, ⟨uc, huc⟩) (⟨i + 1, hi⟩, ⟨uc, huc⟩) := by
        rw [rectGridGraph_adj_iff]; exact Or.inr ⟨rfl, Or.inl rfl⟩
      have hne := colorZ_ne_of_adj c hadj
      have hpm : (zmod3ToUnitInt (colorZ c (⟨i + 1, hi⟩, ⟨uc, huc⟩) -
          colorZ c (⟨i, by omega⟩, ⟨uc, huc⟩)) : ZMod 2) = 1 := by
        rcases zmod3ToUnitInt_abs hne with h | h <;> rw [h] <;> decide
      simp only [vertSegSum, hi, ↓reduceDIte, Int.cast_add, ih', hpm]
      push_cast; ring
  simp only [heightLift, Int.cast_add]
  rw [h1 uc huc, h2 ur hur]
  push_cast; ring

private lemma glauberStep_self {m n q : ℕ} (c : (rectGridGraph m n).Coloring (Fin q))
    (v : Fin m × Fin n) : glauberStep c v (c v) = c := by
  ext u; rw [glauberStep_apply]
  split_ifs with h1 h2
  · subst h2; rfl
  · rfl
  · rfl

private lemma glauberStep_recolor {m n q : ℕ} (c : (rectGridGraph m n).Coloring (Fin q))
    (v : Fin m × Fin n) (k : Fin q) (h : ∀ w, (rectGridGraph m n).Adj v w → k ≠ c w) :
    glauberStep c v k = glauberRecolor c v k h := by
  rw [glauberStep_def]; exact dite_eq_left h

private lemma glauberStep_hasAccess {m n q : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (c : (rectGridGraph m n).Coloring (Fin q)) (v : Fin m × Fin n) (k : Fin q) :
    HasAccess (glauberGridColoringMatrix m n q) c (glauberStep c v k) := by
  refine hasAccess_of_pos ?_
  rw [glauberGridColoringMatrix_apply]
  have hm_pos : 0 < m * n * q := Nat.mul_pos (Nat.mul_pos hm hn) hq
  have hcard : 0 < (Finset.univ.filter fun p : (Fin m × Fin n) × Fin q ↦
      glauberStep c p.1 p.2 = glauberStep c v k).card :=
    Finset.card_pos.mpr ⟨(v, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  exact mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hm_pos)) (Nat.cast_pos.mpr hcard)

private lemma glauber_diag_ge {m n q : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (c : (rectGridGraph m n).Coloring (Fin q)) :
    (1 : ℝ) / ((m * n * q : ℕ) : ℝ) ≤ glauberGridColoringMatrix m n q c c := by
  let hv : Fin m × Fin n := (⟨0, hm⟩, ⟨0, hn⟩)
  rw [glauberGridColoringMatrix_apply]
  have hcard : 1 ≤ (Finset.univ.filter fun p : (Fin m × Fin n) × Fin q ↦
      glauberStep c p.1 p.2 = c).card :=
    Finset.card_pos.mpr ⟨(hv, c hv),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, glauberStep_self c hv⟩⟩
  exact le_mul_of_one_le_right (one_div_nonneg.mpr (Nat.cast_nonneg _)) (Nat.one_le_cast.mpr hcard)

private def bipartiteColor (m n : ℕ) (a b : Fin 3) (hab : a ≠ b) :
    (rectGridGraph m n).Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk
    (fun u ↦ if (u.1.1 + u.2.1) % 2 = 0 then a else b) <| by
  intro u w hadj
  rw [rectGridGraph_adj_iff] at hadj
  rcases hadj with ⟨hur, huc | hwc⟩ | ⟨huc, hur | hwr⟩
  all_goals
    have hpar : ((u.1.1 + u.2.1) % 2 = 0) ↔ ¬ ((w.1.1 + w.2.1) % 2 = 0) := by omega
    split_ifs <;> simp_all [hab.symm]

private lemma bipartiteColor_apply {m n : ℕ} {a b : Fin 3} (hab : a ≠ b) (u : Fin m × Fin n) :
    bipartiteColor m n a b hab u = if (u.1.1 + u.2.1) % 2 = 0 then a else b := rfl

private lemma hasAccess_bipartite_recolor_even {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (a b a' : Fin 3) (hab : a ≠ b) (ha'b : a' ≠ b) :
    HasAccess (glauberGridColoringMatrix m n 3)
      (bipartiteColor m n a b hab) (bipartiteColor m n a' b ha'b) := by
  let G := glauberGridColoringMatrix m n 3
  have hG := isStochasticMatrix_glauberGridColoringMatrix hm hn (by decide : 1 ≤ 3)
  let mkPartial : Finset (Fin m × Fin n) → (rectGridGraph m n).Coloring (Fin 3) :=
    fun S ↦ SimpleGraph.Coloring.mk
      (fun u ↦ if (u.1.1 + u.2.1) % 2 = 0 then (if u ∈ S then a' else a) else b) <| by
    intro u w hadj
    rw [rectGridGraph_adj_iff] at hadj
    rcases hadj with ⟨hur, huc | hwc⟩ | ⟨huc, hur | hwr⟩
    all_goals
      have hpar : ((u.1.1 + u.2.1) % 2 = 0) ↔ ¬ ((w.1.1 + w.2.1) % 2 = 0) := by omega
      split_ifs <;> simp_all [hab.symm, ha'b.symm]
  have hstep : ∀ S : Finset (Fin m × Fin n),
      HasAccess G (bipartiteColor m n a b hab) (mkPartial S) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h0 : mkPartial ∅ = bipartiteColor m n a b hab := by
        refine DFunLike.coe_injective (funext fun u ↦ ?_)
        change (if (u.1.1 + u.2.1) % 2 = 0 then (if u ∈ (∅ : Finset _) then a' else a) else b) =
          bipartiteColor m n a b hab u
        simp [bipartiteColor_apply]
      rw [h0]
      have hv : Fin m × Fin n := (⟨0, hm⟩, ⟨0, hn⟩)
      have hself := glauberStep_self (bipartiteColor m n a b hab) hv
      have hacc := glauberStep_hasAccess hm hn (by decide)
        (bipartiteColor m n a b hab) hv (bipartiteColor m n a b hab hv)
      rwa [hself] at hacc
    | insert v S hvS ih =>
      by_cases hvpar : (v.1.1 + v.2.1) % 2 = 0
      · have hw_ne : ∀ w, (rectGridGraph m n).Adj v w → a' ≠ mkPartial S w := by
          intro w hadj
          rw [rectGridGraph_adj_iff] at hadj
          have hwpar : (w.1.1 + w.2.1) % 2 ≠ 0 := by
            rcases hadj with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega
          change a' ≠ if (w.1.1 + w.2.1) % 2 = 0 then (if w ∈ S then a' else a) else b
          simp only [hwpar, ↓reduceIte]; exact ha'b
        have hgs : glauberStep (mkPartial S) v a' = mkPartial (insert v S) := by
          rw [glauberStep_recolor _ _ _ hw_ne]
          refine DFunLike.coe_injective (funext fun u ↦ ?_)
          rw [glauberRecolor_apply]
          change (if u = v then a' else
              if (u.1.1 + u.2.1) % 2 = 0 then (if u ∈ S then a' else a) else b) =
            if (u.1.1 + u.2.1) % 2 = 0 then (if u ∈ insert v S then a' else a) else b
          by_cases huv : u = v
          · subst huv; simp [hvpar]
          · simp [huv]
        have hacc := glauberStep_hasAccess hm hn (by decide) (mkPartial S) v a'
        rw [hgs] at hacc
        exact ih.trans hG.nonneg hacc
      · have hsame : mkPartial (insert v S) = mkPartial S := by
          refine DFunLike.coe_injective (funext fun u ↦ ?_)
          change (if (u.1.1 + u.2.1) % 2 = 0 then (if u ∈ insert v S then a' else a) else b) =
            if (u.1.1 + u.2.1) % 2 = 0 then (if u ∈ S then a' else a) else b
          by_cases huv : u = v
          · subst huv; simp [hvpar]
          · simp [huv]
        rwa [hsame]
  have huniv : mkPartial Finset.univ = bipartiteColor m n a' b ha'b := by
    refine DFunLike.coe_injective (funext fun u ↦ ?_)
    change (if (u.1.1 + u.2.1) % 2 = 0 then (if u ∈ Finset.univ then a' else a) else b) =
      bipartiteColor m n a' b ha'b u
    simp [bipartiteColor_apply]
  rw [← huniv]
  exact hstep Finset.univ

private lemma hasAccess_bipartite_recolor_odd {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (a b b' : Fin 3) (hab : a ≠ b) (hab' : a ≠ b') :
    HasAccess (glauberGridColoringMatrix m n 3)
      (bipartiteColor m n a b hab) (bipartiteColor m n a b' hab') := by
  let G := glauberGridColoringMatrix m n 3
  have hG := isStochasticMatrix_glauberGridColoringMatrix hm hn (by decide : 1 ≤ 3)
  let mkPartial : Finset (Fin m × Fin n) → (rectGridGraph m n).Coloring (Fin 3) :=
    fun S ↦ SimpleGraph.Coloring.mk
      (fun u ↦ if (u.1.1 + u.2.1) % 2 = 0 then a else (if u ∈ S then b' else b)) <| by
    intro u w hadj
    rw [rectGridGraph_adj_iff] at hadj
    rcases hadj with ⟨hur, huc | hwc⟩ | ⟨huc, hur | hwr⟩
    all_goals
      have hpar : ((u.1.1 + u.2.1) % 2 = 0) ↔ ¬ ((w.1.1 + w.2.1) % 2 = 0) := by omega
      split_ifs <;> simp_all [hab.symm, hab'.symm]
  have hstep : ∀ S : Finset (Fin m × Fin n),
      HasAccess G (bipartiteColor m n a b hab) (mkPartial S) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h0 : mkPartial ∅ = bipartiteColor m n a b hab := by
        refine DFunLike.coe_injective (funext fun u ↦ ?_)
        change (if (u.1.1 + u.2.1) % 2 = 0 then a else (if u ∈ (∅ : Finset _) then b' else b)) =
          bipartiteColor m n a b hab u
        simp [bipartiteColor_apply]
      rw [h0]
      have hv : Fin m × Fin n := (⟨0, hm⟩, ⟨0, hn⟩)
      have hself := glauberStep_self (bipartiteColor m n a b hab) hv
      have hacc := glauberStep_hasAccess hm hn (by decide)
        (bipartiteColor m n a b hab) hv (bipartiteColor m n a b hab hv)
      rwa [hself] at hacc
    | insert v S hvS ih =>
      by_cases hvpar : (v.1.1 + v.2.1) % 2 = 0
      · have hsame : mkPartial (insert v S) = mkPartial S := by
          refine DFunLike.coe_injective (funext fun u ↦ ?_)
          change (if (u.1.1 + u.2.1) % 2 = 0 then a else (if u ∈ insert v S then b' else b)) =
            if (u.1.1 + u.2.1) % 2 = 0 then a else (if u ∈ S then b' else b)
          by_cases huv : u = v
          · subst huv; simp [hvpar]
          · simp [huv]
        rwa [hsame]
      · have hw_ne : ∀ w, (rectGridGraph m n).Adj v w → b' ≠ mkPartial S w := by
          intro w hadj
          rw [rectGridGraph_adj_iff] at hadj
          have hwpar : (w.1.1 + w.2.1) % 2 = 0 := by
            rcases hadj with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega
          change b' ≠ if (w.1.1 + w.2.1) % 2 = 0 then a else (if w ∈ S then b' else b)
          simp only [hwpar, ↓reduceIte]; exact hab'.symm
        have hgs : glauberStep (mkPartial S) v b' = mkPartial (insert v S) := by
          rw [glauberStep_recolor _ _ _ hw_ne]
          refine DFunLike.coe_injective (funext fun u ↦ ?_)
          rw [glauberRecolor_apply]
          change (if u = v then b' else
              if (u.1.1 + u.2.1) % 2 = 0 then a else (if u ∈ S then b' else b)) =
            if (u.1.1 + u.2.1) % 2 = 0 then a else (if u ∈ insert v S then b' else b)
          by_cases huv : u = v
          · subst huv; simp [hvpar]
          · simp [huv]
        have hacc := glauberStep_hasAccess hm hn (by decide) (mkPartial S) v b'
        rw [hgs] at hacc
        exact ih.trans hG.nonneg hacc
  have huniv : mkPartial Finset.univ = bipartiteColor m n a b' hab' := by
    refine DFunLike.coe_injective (funext fun u ↦ ?_)
    change (if (u.1.1 + u.2.1) % 2 = 0 then a else (if u ∈ Finset.univ then b' else b)) =
      bipartiteColor m n a b' hab' u
    simp [bipartiteColor_apply]
  rw [← huniv]
  exact hstep Finset.univ

private lemma hasAccess_bipartite_to_canon {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (a b : Fin 3) (hab : a ≠ b) :
    HasAccess (glauberGridColoringMatrix m n 3)
      (bipartiteColor m n a b hab) (bipartiteColor m n 0 1 (by decide)) := by
  have hG := isStochasticMatrix_glauberGridColoringMatrix hm hn (by decide : 1 ≤ 3)
  by_cases hb0 : b = 0
  · subst hb0
    have h1 := hasAccess_bipartite_recolor_even hm hn a 0 2 hab (by decide)
    have h2 := hasAccess_bipartite_recolor_odd hm hn 2 0 1 (by decide) (by decide)
    have h3 := hasAccess_bipartite_recolor_even hm hn 2 1 0 (by decide) (by decide)
    exact (h1.trans hG.nonneg h2).trans hG.nonneg h3
  · have h1 := hasAccess_bipartite_recolor_even hm hn a b 0 hab (Ne.symm hb0)
    have h2 := hasAccess_bipartite_recolor_odd hm hn 0 b 1 (Ne.symm hb0) (by decide)
    exact h1.trans hG.nonneg h2

private lemma natCast_zmod2_eq_zero_iff (k : ℕ) : (k : ZMod 2) = 0 ↔ k % 2 = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have hk : (k : ZMod 2) = 0 := by
      calc (k : ZMod 2) = ((2 * (k / 2) + 0 : ℕ) : ZMod 2) := by congr 1; omega
        _ = 0 := by push_cast; rw [h2, zero_mul, add_zero]
    simp [hk, h]
  · have hk : (k : ZMod 2) = 1 := by
      calc (k : ZMod 2) = ((2 * (k / 2) + 1 : ℕ) : ZMod 2) := by congr 1; omega
        _ = 1 := by push_cast; rw [h2, zero_mul, zero_add]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [hk, h10, h]

private lemma natCast_zmod2_eq_one_iff (k : ℕ) : (k : ZMod 2) = 1 ↔ k % 2 = 1 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have hk : (k : ZMod 2) = 0 := by
      calc (k : ZMod 2) = ((2 * (k / 2) + 0 : ℕ) : ZMod 2) := by congr 1; omega
        _ = 0 := by push_cast; rw [h2, zero_mul, add_zero]
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    simp [hk, h01, h]
  · have hk : (k : ZMod 2) = 1 := by
      calc (k : ZMod 2) = ((2 * (k / 2) + 1 : ℕ) : ZMod 2) := by congr 1; omega
        _ = 1 := by push_cast; rw [h2, zero_mul, zero_add]
    simp [hk, h]

private lemma heightLift_update_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (c c' : (rectGridGraph m n).Coloring (Fin 3)) (u₀ : Fin m × Fin n)
    (hc' : ∀ u, u ≠ u₀ → c' u = c u)
    (hdiff : ∀ w, (rectGridGraph m n).Adj u₀ w →
      heightLift hm c' w - heightLift hm c' u₀ = heightLift hm c w - heightLift hm c u₀ + 2) :
    ∀ u : Fin m × Fin n,
      heightLift hm c' u =
        (heightLift hm c u + (if u = u₀ then (-2 : ℤ) else 0)) -
          (if (⟨0, hm⟩, ⟨0, hn⟩) = u₀ then (-2 : ℤ) else 0) := by
  let δ : Fin m × Fin n → ℤ := fun u ↦ if u = u₀ then -2 else 0
  have hedge : ∀ {u w : Fin m × Fin n}, (rectGridGraph m n).Adj u w →
      zmod3ToUnitInt (colorZ c' w - colorZ c' u) =
        (heightLift hm c w + δ w) - (heightLift hm c u + δ u) := by
    intro u w hadj
    rw [← heightLift_sub_of_adj hm c' hadj]
    by_cases hu : u = u₀
    · subst hu
      have hw : w ≠ u := ((rectGridGraph m n).ne_of_adj hadj).symm
      rw [hdiff w hadj]; simp [δ, hw]; ring
    · by_cases hw : w = u₀
      · subst hw
        have hu' : u ≠ w := (rectGridGraph m n).ne_of_adj hadj
        have h1 := heightLift_sub_of_adj hm c' hadj.symm
        have h2 := heightLift_sub_of_adj hm c' hadj
        have h3 := heightLift_sub_of_adj hm c hadj.symm
        have h4 := heightLift_sub_of_adj hm c hadj
        have h5 := hdiff u hadj.symm
        simp [δ, hu']; linarith
      · have hc'u : colorZ c' u = colorZ c u := congrArg fin3ZMod3Equiv (hc' u hu)
        have hc'w : colorZ c' w = colorZ c w := congrArg fin3ZMod3Equiv (hc' w hw)
        rw [heightLift_sub_of_adj hm c' hadj, hc'u, hc'w, ← heightLift_sub_of_adj hm c hadj]
        simp [δ, hu, hw]
  have h1 : ∀ j : ℕ, (hj : j < n) →
      horizSegSum c' ⟨0, hm⟩ j =
        (horizSegSum c ⟨0, hm⟩ j + δ (⟨0, hm⟩, ⟨j, hj⟩)) - δ (⟨0, hm⟩, ⟨0, hn⟩) := by
    intro j; induction j with
    | zero =>
      intro hj
      have h0 : ((⟨0, hm⟩, ⟨0, hj⟩) : Fin m × Fin n) = (⟨0, hm⟩, ⟨0, hn⟩) := rfl
      simp [horizSegSum, h0]
    | succ j ih =>
      intro hj
      have hj' : j < n := by omega
      have ih' := ih hj'
      have hadj : (rectGridGraph m n).Adj (⟨0, hm⟩, ⟨j, hj'⟩) (⟨0, hm⟩, ⟨j + 1, hj⟩) := by
        rw [rectGridGraph_adj_iff]; exact Or.inl ⟨rfl, Or.inl rfl⟩
      have hs := hedge hadj
      have hhl : heightLift hm c (⟨0, hm⟩, ⟨j + 1, hj⟩) -
          heightLift hm c (⟨0, hm⟩, ⟨j, hj'⟩) =
          horizSegSum c ⟨0, hm⟩ (j + 1) - horizSegSum c ⟨0, hm⟩ j := by
        simp [heightLift, vertSegSum]
      rw [horizSegSum_step_lt c ⟨0, hm⟩ hj] at hhl
      simp only [horizSegSum, hj, ↓reduceDIte]
      linarith
  have h2 : ∀ (k : Fin n) (i : ℕ), (hi : i < m) →
      vertSegSum c' k i =
        (vertSegSum c k i + δ (⟨i, hi⟩, k)) - δ (⟨0, hm⟩, k) := by
    intro k i; induction i with
    | zero =>
      intro hi
      have h0 : ((⟨0, hi⟩, k) : Fin m × Fin n) = (⟨0, hm⟩, k) := rfl
      simp [vertSegSum, h0]
    | succ i ih =>
      intro hi
      have hi' : i < m := by omega
      have ih' := ih hi'
      have hadj : (rectGridGraph m n).Adj (⟨i, hi'⟩, k) (⟨i + 1, hi⟩, k) := by
        rw [rectGridGraph_adj_iff]; exact Or.inr ⟨rfl, Or.inl rfl⟩
      have hs := hedge hadj
      have hhl : heightLift hm c (⟨i + 1, hi⟩, k) - heightLift hm c (⟨i, hi'⟩, k) =
          vertSegSum c k (i + 1) - vertSegSum c k i := by
        simp [heightLift]
      rw [vertSegSum_step_lt c k hi] at hhl
      simp only [vertSegSum, hi, ↓reduceDIte]
      linarith
  intro u
  rcases u with ⟨⟨ur, hur⟩, ⟨uc, huc⟩⟩
  have hrow := h1 uc huc
  have hcol := h2 ⟨uc, huc⟩ ur hur
  change horizSegSum c' ⟨0, hm⟩ uc + vertSegSum c' ⟨uc, huc⟩ ur =
    (horizSegSum c ⟨0, hm⟩ uc + vertSegSum c ⟨uc, huc⟩ ur + δ (⟨ur, hur⟩, ⟨uc, huc⟩)) -
      δ (⟨0, hm⟩, ⟨0, hn⟩)
  linarith

private lemma hasAccess_to_canon_aux {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [Nonempty (Fin m × Fin n)] :
    ∀ (N : ℕ) (c : (rectGridGraph m n).Coloring (Fin 3)),
      let h := heightLift hm c
      let m₀ := Finset.univ.inf' Finset.univ_nonempty h
      (∑ u : Fin m × Fin n, (h u - m₀).toNat) ≤ N →
      HasAccess (glauberGridColoringMatrix m n 3) c (bipartiteColor m n 0 1 (by decide)) := by
  intro N
  induction N with
  | zero =>
    intro c h m₀ hN
    have hzero : ∀ u : Fin m × Fin n, h u = m₀ := fun u ↦ by
      have hle : (h u - m₀).toNat = 0 := Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)).trans hN)
      have hge : m₀ ≤ h u := Finset.inf'_le h (Finset.mem_univ u)
      omega
    have hc_const : ∀ u : Fin m × Fin n, c u = c (⟨0, hm⟩, ⟨0, hn⟩) := fun u ↦ by
      apply fin3ZMod3Equiv.injective
      change colorZ c u = colorZ c (⟨0, hm⟩, ⟨0, hn⟩)
      have h0 : h u = h (⟨0, hm⟩, ⟨0, hn⟩) := (hzero u).trans (hzero _).symm
      have hz := congrArg (Int.cast (R := ZMod 3)) h0
      change (heightLift hm c u : ZMod 3) =
        (heightLift hm c (⟨0, hm⟩, ⟨0, hn⟩) : ZMod 3) at hz
      rw [heightLift_cast_zmod3 hm hn c u, heightLift_base hm hn c, Int.cast_zero] at hz
      exact sub_eq_zero.mp hz
    let a : Fin 3 := c (⟨0, hm⟩, ⟨0, hn⟩)
    let b : Fin 3 := if a = 0 then 1 else 0
    have hab : a ≠ b := by dsimp [b]; split_ifs with h0 <;> simp [h0]
    have hcanon : c = bipartiteColor m n a b hab := by
      refine DFunLike.coe_injective (funext fun u ↦ ?_)
      have hu0 : h u = 0 := (hzero u).trans (hzero _).symm |>.trans (heightLift_base hm hn c)
      have hpar := heightLift_parity hm c u
      change (h u : ZMod 2) = _ at hpar
      rw [hu0, Int.cast_zero] at hpar
      have hev : (u.1.1 + u.2.1) % 2 = 0 :=
        (natCast_zmod2_eq_zero_iff (u.1.1 + u.2.1)).mp hpar.symm
      rw [bipartiteColor_apply]
      simp only [hev, ↓reduceIte]
      exact hc_const u
    rw [hcanon]
    exact hasAccess_bipartite_to_canon hm hn a b hab
  | succ N ih =>
    intro c h m₀ hN
    let M := Finset.univ.sup' Finset.univ_nonempty h
    by_cases hgap : 2 ≤ M - m₀
    · obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty h
      have hu₀M : h u₀ = M := hu₀.symm
      have hw_eq : ∀ w, (rectGridGraph m n).Adj u₀ w → h w = M - 1 := by
        intro w hadj
        have hwle : h w ≤ M := Finset.le_sup' h (Finset.mem_univ w)
        rw [← hu₀M] at hwle
        have hpm : h w = h u₀ + 1 ∨ h w = h u₀ - 1 := heightLift_adj_pm_one hm c hadj
        rcases hpm with h1 | h1 <;> omega
      let base : Fin m × Fin n := (⟨0, hm⟩, ⟨0, hn⟩)
      let kZ : ZMod 3 := colorZ c base + ((M - 2 : ℤ) : ZMod 3)
      let k : Fin 3 := fin3ZMod3Equiv.symm kZ
      have hk_ne : ∀ w, (rectGridGraph m n).Adj u₀ w → k ≠ c w := by
        intro w hadj hkw
        have hcwZ : colorZ c w = colorZ c base + ((M - 1 : ℤ) : ZMod 3) := by
          have hc := heightLift_cast_zmod3 hm hn c w
          change (h w : ZMod 3) = colorZ c w - colorZ c base at hc
          rw [hw_eq w hadj] at hc
          exact (eq_add_of_sub_eq hc.symm).trans (add_comm _ _)
        have h1 : kZ = colorZ c w := by
          simpa [k, colorZ] using congrArg fin3ZMod3Equiv hkw
        rw [hcwZ] at h1
        have h2 : ((M - 2 : ℤ) : ZMod 3) = ((M - 1 : ℤ) : ZMod 3) := add_left_cancel h1
        have h3 : ((1 : ℤ) : ZMod 3) = 0 := by
          calc ((1 : ℤ) : ZMod 3) = ((M - 1 : ℤ) : ZMod 3) - ((M - 2 : ℤ) : ZMod 3) := by
                push_cast; ring
            _ = 0 := sub_eq_zero.mpr h2.symm
        revert h3; decide
      let c' := glauberStep c u₀ k
      have hc'_eq : c' = glauberRecolor c u₀ k hk_ne := glauberStep_recolor c u₀ k hk_ne
      have hc'_off : ∀ u, u ≠ u₀ → c' u = c u := fun u hu ↦ by
        rw [hc'_eq, glauberRecolor_apply, ite_eq_right hu]
      have hc'_u₀ : colorZ c' u₀ = kZ := by
        rw [hc'_eq]; simp [colorZ, glauberRecolor_apply, k]
      have hc'_diff : ∀ w, (rectGridGraph m n).Adj u₀ w →
          heightLift hm c' w - heightLift hm c' u₀ = h w - h u₀ + 2 := by
        intro w hadj
        have hw_ne : w ≠ u₀ := ((rectGridGraph m n).ne_of_adj hadj).symm
        have hcwZ : colorZ c' w = colorZ c base + ((M - 1 : ℤ) : ZMod 3) := by
          rw [show colorZ c' w = colorZ c w from congrArg fin3ZMod3Equiv (hc'_off w hw_ne)]
          have hc := heightLift_cast_zmod3 hm hn c w
          change (h w : ZMod 3) = colorZ c w - colorZ c base at hc
          rw [hw_eq w hadj] at hc
          exact (eq_add_of_sub_eq hc.symm).trans (add_comm _ _)
        rw [heightLift_sub_of_adj hm c' hadj, hcwZ, hc'_u₀]
        have hdiffZ : colorZ c base + ((M - 1 : ℤ) : ZMod 3) - kZ = (1 : ZMod 3) := by
          dsimp [kZ]; push_cast; ring
        rw [hdiffZ, show zmod3ToUnitInt (1 : ZMod 3) = 1 from by decide, hw_eq w hadj, hu₀M]
        ring
      have hlift' : ∀ u : Fin m × Fin n,
          heightLift hm c' u =
            (h u + (if u = u₀ then (-2 : ℤ) else 0)) -
              (if base = u₀ then (-2 : ℤ) else 0) :=
        heightLift_update_eq hm hn c c' u₀ hc'_off hc'_diff
      let h' := heightLift hm c'
      let m₀' := Finset.univ.inf' Finset.univ_nonempty h'
      have hdrop : (∑ u : Fin m × Fin n, (h' u - m₀').toNat) <
          ∑ u : Fin m × Fin n, (h u - m₀).toNat := by
        by_cases hbase : base = u₀
        · have hM0 : M = 0 := by
            rw [← hu₀M, ← hbase]
            exact heightLift_base hm hn c
          have hm2 : m₀ ≤ -2 := by omega
          have hm'_ge : m₀ + 2 ≤ m₀' := by
            refine Finset.le_inf' Finset.univ_nonempty (f := h') fun u _ ↦ ?_
            dsimp only [h']
            rw [hlift' u, ite_eq_left hbase]
            by_cases hu : u = u₀
            · rw [ite_eq_left hu, hu, hu₀M, hM0]; omega
            · rw [ite_eq_right hu]
              have hge : m₀ ≤ h u := Finset.inf'_le h (Finset.mem_univ u)
              omega
          have hterm_le : ∀ u : Fin m × Fin n, (h' u - m₀').toNat ≤ (h u - m₀).toNat := by
            intro u
            dsimp only [h']
            rw [hlift' u, ite_eq_left hbase]
            by_cases hu : u = u₀
            · rw [ite_eq_left hu, hu, hu₀M, hM0]; omega
            · rw [ite_eq_right hu]; omega
          have hterm_lt : (h' u₀ - m₀').toNat < (h u₀ - m₀).toNat := by
            dsimp only [h']
            rw [hlift' u₀, ite_eq_left hbase, ite_eq_left rfl, hu₀M, hM0]
            omega
          exact Finset.sum_lt_sum (fun u _ ↦ hterm_le u) ⟨u₀, Finset.mem_univ u₀, hterm_lt⟩
        · have hm'_ge : m₀ ≤ m₀' := by
            refine Finset.le_inf' Finset.univ_nonempty (f := h') fun u _ ↦ ?_
            dsimp only [h']
            rw [hlift' u, ite_eq_right hbase]
            by_cases hu : u = u₀
            · rw [ite_eq_left hu, hu, hu₀M]; omega
            · rw [ite_eq_right hu]
              have hge : m₀ ≤ h u := Finset.inf'_le h (Finset.mem_univ u)
              omega
          have hterm_le : ∀ u : Fin m × Fin n, (h' u - m₀').toNat ≤ (h u - m₀).toNat := by
            intro u
            dsimp only [h']
            rw [hlift' u, ite_eq_right hbase]
            by_cases hu : u = u₀
            · rw [ite_eq_left hu, hu, hu₀M]; omega
            · rw [ite_eq_right hu]; omega
          have hterm_lt : (h' u₀ - m₀').toNat < (h u₀ - m₀).toNat := by
            dsimp only [h']
            rw [hlift' u₀, ite_eq_right hbase, ite_eq_left rfl, hu₀M]
            omega
          exact Finset.sum_lt_sum (fun u _ ↦ hterm_le u) ⟨u₀, Finset.mem_univ u₀, hterm_lt⟩
      have hG := isStochasticMatrix_glauberGridColoringMatrix hm hn (by decide : 1 ≤ 3)
      dsimp only [h', m₀'] at hdrop
      exact (glauberStep_hasAccess hm hn (by decide) c u₀ k).trans hG.nonneg
        (ih c' (by omega))
    · have hle1 : M - m₀ ≤ 1 := by omega
      let a : Fin 3 := fin3ZMod3Equiv.symm (colorZ c (⟨0, hm⟩, ⟨0, hn⟩) + (m₀ : ZMod 3))
      let b : Fin 3 := fin3ZMod3Equiv.symm (colorZ c (⟨0, hm⟩, ⟨0, hn⟩) + ((m₀ + 1 : ℤ) : ZMod 3))
      have hab : a ≠ b := by
        intro h
        have h1 := congrArg fin3ZMod3Equiv h
        simp only [a, b, Equiv.apply_symm_apply] at h1
        have h2 : ((m₀ : ℤ) : ZMod 3) = ((m₀ + 1 : ℤ) : ZMod 3) := add_left_cancel h1
        have h3 : (1 : ZMod 3) = 0 := by
          calc (1 : ZMod 3) = ((m₀ + 1 : ℤ) : ZMod 3) - (m₀ : ZMod 3) := by push_cast; ring
            _ = 0 := sub_eq_zero.mpr h2.symm
        revert h3; decide
      have hm_par : (m₀ : ZMod 2) = 0 ∨ (m₀ : ZMod 2) = 1 := by
        have hlt : (m₀ : ZMod 2).val < 2 := ZMod.val_lt _
        have hv : (m₀ : ZMod 2).val = 0 ∨ (m₀ : ZMod 2).val = 1 := by omega
        rcases hv with hv | hv <;> [left; right] <;> apply ZMod.val_injective
        · simpa using hv
        · exact hv.trans (ZMod.val_one 2).symm
      rcases hm_par with hm0 | hm1
      · have hc_bip : c = bipartiteColor m n a b hab := by
          refine DFunLike.coe_injective (funext fun u ↦ ?_)
          have hu_ge : m₀ ≤ h u := Finset.inf'_le h (Finset.mem_univ u)
          have hu_le : h u ≤ M := Finset.le_sup' h (Finset.mem_univ u)
          have hpar := heightLift_parity hm c u
          change (h u : ZMod 2) = _ at hpar
          have hval : h u = m₀ ∨ h u = m₀ + 1 := by omega
          rw [bipartiteColor_apply]
          rcases hval with hu0 | hu1
          · have hev : (u.1.1 + u.2.1) % 2 = 0 := by
              rw [hu0, hm0] at hpar
              exact (natCast_zmod2_eq_zero_iff (u.1.1 + u.2.1)).mp hpar.symm
            simp only [hev, ↓reduceIte]
            apply fin3ZMod3Equiv.injective
            change colorZ c u = fin3ZMod3Equiv a
            have hz := heightLift_cast_zmod3 hm hn c u
            change (h u : ZMod 3) = _ at hz
            rw [hu0] at hz
            simp only [a, Equiv.apply_symm_apply]
            exact (eq_add_of_sub_eq hz.symm).trans (add_comm _ _)
          · have hodd : (u.1.1 + u.2.1) % 2 ≠ 0 := by
              rw [hu1, Int.cast_add, hm0, Int.cast_one, zero_add] at hpar
              have hmod := (natCast_zmod2_eq_one_iff (u.1.1 + u.2.1)).mp hpar.symm
              omega
            simp only [hodd, ↓reduceIte]
            apply fin3ZMod3Equiv.injective
            change colorZ c u = fin3ZMod3Equiv b
            have hz := heightLift_cast_zmod3 hm hn c u
            change (h u : ZMod 3) = _ at hz
            rw [hu1] at hz
            simp only [b, Equiv.apply_symm_apply]
            exact (eq_add_of_sub_eq hz.symm).trans (add_comm _ _)
        rw [hc_bip]
        exact hasAccess_bipartite_to_canon hm hn a b hab
      · have hc_bip : c = bipartiteColor m n b a hab.symm := by
          refine DFunLike.coe_injective (funext fun u ↦ ?_)
          have hu_ge : m₀ ≤ h u := Finset.inf'_le h (Finset.mem_univ u)
          have hu_le : h u ≤ M := Finset.le_sup' h (Finset.mem_univ u)
          have hpar := heightLift_parity hm c u
          change (h u : ZMod 2) = _ at hpar
          have hval : h u = m₀ ∨ h u = m₀ + 1 := by omega
          rw [bipartiteColor_apply]
          rcases hval with hu0 | hu1
          · have hodd : (u.1.1 + u.2.1) % 2 ≠ 0 := by
              rw [hu0, hm1] at hpar
              have hmod := (natCast_zmod2_eq_one_iff (u.1.1 + u.2.1)).mp hpar.symm
              omega
            simp only [hodd, ↓reduceIte]
            apply fin3ZMod3Equiv.injective
            change colorZ c u = fin3ZMod3Equiv a
            have hz := heightLift_cast_zmod3 hm hn c u
            change (h u : ZMod 3) = _ at hz
            rw [hu0] at hz
            simp only [a, Equiv.apply_symm_apply]
            exact (eq_add_of_sub_eq hz.symm).trans (add_comm _ _)
          · have hev : (u.1.1 + u.2.1) % 2 = 0 := by
              rw [hu1, Int.cast_add, hm1, Int.cast_one] at hpar
              have h20 : (1 + 1 : ZMod 2) = 0 := by decide
              rw [h20] at hpar
              exact (natCast_zmod2_eq_zero_iff (u.1.1 + u.2.1)).mp hpar.symm
            simp only [hev, ↓reduceIte]
            apply fin3ZMod3Equiv.injective
            change colorZ c u = fin3ZMod3Equiv b
            have hz := heightLift_cast_zmod3 hm hn c u
            change (h u : ZMod 3) = _ at hz
            rw [hu1] at hz
            simp only [b, Equiv.apply_symm_apply]
            exact (eq_add_of_sub_eq hz.symm).trans (add_comm _ _)
        rw [hc_bip]
        exact hasAccess_bipartite_to_canon hm hn b a hab.symm

private lemma pow_nonneg_of_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} (hA : ∀ x y, 0 ≤ A x y) :
    ∀ (k : ℕ) (x y : S), 0 ≤ (A ^ k) x y
  | 0, x, y => by rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | k + 1, x, y => by
    rw [pow_succ A k, Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (pow_nonneg_of_nonneg hA k x w) (hA w y)

private lemma pow_le_mul_pow_of_le {S : Type*} [Fintype S] [DecidableEq S]
    {Q P : Matrix S S ℝ} (hQ_nn : ∀ x y, 0 ≤ Q x y) (hP_nn : ∀ x y, 0 ≤ P x y)
    {c : ℝ} (hc : 0 ≤ c) (hle : ∀ x y, Q x y ≤ c * P x y) :
    ∀ (k : ℕ) (x y : S), (Q ^ k) x y ≤ c ^ k * (P ^ k) x y
  | 0, x, y => by
    rw [pow_zero, pow_zero, pow_zero, one_mul]
  | k + 1, x, y => by
    rw [pow_succ Q k, pow_succ P k, pow_succ c k]
    change (Q ^ k * Q) x y ≤ c ^ k * c * (P ^ k * P) x y
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have ih := pow_le_mul_pow_of_le hQ_nn hP_nn hc hle k x z
    have h2 : 0 ≤ (P ^ k) x z := pow_nonneg_of_nonneg hP_nn k x z
    calc (Q ^ k) x z * Q z y
        ≤ (c ^ k * (P ^ k) x z) * (c * P z y) :=
          mul_le_mul ih (hle z y) (hQ_nn z y) (mul_nonneg (pow_nonneg hc k) h2)
      _ = c ^ k * c * ((P ^ k) x z * P z y) := by ring

/-- **Primitivity of 3-coloring Glauber dynamics on rectangular grids**: for all `1 ≤ m` and
`1 ≤ n`, `glauberGridColoringMatrix m n 3` is primitive. -/
theorem isPrimitive_glauberGridColoringMatrix_three {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (glauberGridColoringMatrix m n 3).IsPrimitive := by
  have : Nonempty (Fin m × Fin n) := ⟨(⟨0, hm⟩, ⟨0, hn⟩)⟩
  let G := glauberGridColoringMatrix m n 3
  have hG : IsStochasticMatrix G :=
    isStochasticMatrix_glauberGridColoringMatrix hm hn (by decide : 1 ≤ 3)
  have hIrr : G.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hG.nonneg]
    intro c₁ c₂
    let cCanon := bipartiteColor m n 0 1 (by decide)
    have h1 : HasAccess G c₁ cCanon := hasAccess_to_canon_aux hm hn _ c₁ le_rfl
    have h2 : HasAccess G c₂ cCanon := hasAccess_to_canon_aux hm hn _ c₂ le_rfl
    have h2T : HasAccess Gᵀ cCanon c₂ := (Matrix.hasAccess_transpose_iff G cCanon c₂).mpr h2
    have hsymm : Gᵀ = G := isSymm_glauberGridColoringMatrix m n 3
    rw [hsymm] at h2T
    exact h1.trans hG.nonneg h2T
  obtain ⟨h1G_nn, N, hN0, h1G_pos⟩ := hIrr.isPrimitive_one_add
  refine ⟨hG.nonneg, N, hN0, fun c₁ c₂ ↦ ?_⟩
  let C : ℝ := 2 * ((m * n * 3 : ℕ) : ℝ)
  have hm_pos : 0 < m * n * 3 := Nat.mul_pos (Nat.mul_pos hm hn) (by decide)
  have hC_ge2 : (2 : ℝ) ≤ C := by
    dsimp [C]; have : (1 : ℝ) ≤ ((m * n * 3 : ℕ) : ℝ) := by exact_mod_cast hm_pos
    linarith
  have hdom : ∀ x y, (1 + G) x y ≤ C * G x y := fun x y ↦ by
    rw [Matrix.add_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl]
      have hd := glauber_diag_ge hm hn x
      have hmul : (1 : ℝ) ≤ ((m * n * 3 : ℕ) : ℝ) * G x x := by
        have hposR : (0 : ℝ) < ((m * n * 3 : ℕ) : ℝ) := by exact_mod_cast hm_pos
        have := mul_le_mul_of_nonneg_left hd hposR.le
        rwa [mul_one_div_cancel hposR.ne'] at this
      have hGnn := hG.nonneg x x
      have h1 : G x x ≤ ((m * n * 3 : ℕ) : ℝ) * G x x := by
        have : (1 : ℝ) ≤ ((m * n * 3 : ℕ) : ℝ) := by exact_mod_cast hm_pos
        nlinarith
      dsimp [C]; linarith
    · rw [ite_eq_right hxy, zero_add]
      have hGnn := hG.nonneg x y
      nlinarith
  have hpow := pow_le_mul_pow_of_le h1G_nn hG.nonneg (by linarith : 0 ≤ C) hdom N c₁ c₂
  have hC_pow : (0 : ℝ) < C ^ N := pow_pos (by linarith) N
  have hpos := h1G_pos c₁ c₂
  nlinarith

/-!
### 3.3.7 2-step total-variation contraction and Miura-ori mixing (`\label{thm:mixing-miura}`)
-/

private lemma tvDistVec_smul_sub {S : Type*} [Fintype S] (a : ℝ) (ha : 0 ≤ a)
    (ρ₁ ρ₂ : S → ℝ) :
    tvDistVec (a • (ρ₁ - ρ₂)) 0 = a * tvDistVec ρ₁ ρ₂ := by
  rw [tvDistVec_apply, tvDistVec_apply]
  have hsum : ∑ x : S, |(a • (ρ₁ - ρ₂)) x - (0 : S → ℝ) x| =
      a * ∑ x : S, |ρ₁ x - ρ₂ x| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, sub_zero, abs_mul,
      abs_of_nonneg ha]
  rw [hsum]; ring

private lemma maxTvDist_add_le_two_mul {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} {π : S → ℝ} (hQ : IsStochasticMatrix Q)
    (hstat : IsStationaryMeasure Q π) (hπ : IsProbDist π) (s t : ℕ) :
    Q.maxTvDist π (s + t) ≤ 2 * Q.maxTvDist π s * Q.maxTvDist π t := by
  refine Matrix.maxTvDist_le_of_forall
    (mul_nonneg (mul_nonneg (by norm_num) (Matrix.maxTvDist_nonneg Q π s))
      (Matrix.maxTvDist_nonneg Q π t)) fun ν hν ↦ ?_
  let μ : S → ℝ := ν ᵥ* Q ^ s
  have hμ_prob : IsProbDist μ := (hQ.pow s).vecMul_isProbDist hν
  have hμ_vec : ν ᵥ* Q ^ (s + t) = μ ᵥ* Q ^ t := by
    rw [pow_add, ← Matrix.vecMul_vecMul]
  rw [hμ_vec]
  let α : ℝ := tvDistVec μ π
  by_cases hα0 : α = 0
  · have hμ_eq : μ = π := tvDistVec_eq_zero_iff.mp hα0
    have hπt : π ᵥ* Q ^ t = π := hstat.pow t
    rw [hμ_eq, hπt, tvDistVec_self]
    exact mul_nonneg (mul_nonneg (by norm_num) (Matrix.maxTvDist_nonneg Q π s))
      (Matrix.maxTvDist_nonneg Q π t)
  · have hα_pos : 0 < α := lt_of_le_of_ne (tvDistVec_nonneg μ π) (Ne.symm hα0)
    let dp : S → ℝ := fun x ↦ max (μ x - π x) 0
    let dm : S → ℝ := fun x ↦ max (π x - μ x) 0
    have hdp_nn : ∀ x, 0 ≤ dp x := fun x ↦ le_max_right _ _
    have hdm_nn : ∀ x, 0 ≤ dm x := fun x ↦ le_max_right _ _
    have hsub_pm : ∀ x, dp x - dm x = μ x - π x := fun x ↦ by
      dsimp [dp, dm]
      rcases le_total (μ x) (π x) with h | h
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
    have hadd_pm : ∀ x, dp x + dm x = |μ x - π x| := fun x ↦ by
      dsimp [dp, dm]
      rcases le_total (μ x) (π x) with h | h
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
          abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
          abs_of_nonneg (sub_nonneg.mpr h)]; ring
    have hsum_eq : ∑ x : S, dp x = ∑ x : S, dm x := by
      have hsub_sum : ∑ x : S, (dp x - dm x) = ∑ x : S, (μ x - π x) :=
        Finset.sum_congr rfl fun x _ ↦ hsub_pm x
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hμ_prob.sum_eq_one,
        hπ.sum_eq_one, sub_self] at hsub_sum
      linarith
    have hsum_add : ∑ x : S, dp x + ∑ x : S, dm x = 2 * α := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∑ x : S, (dp x + dm x) = ∑ x : S, |μ x - π x| :=
        Finset.sum_congr rfl fun x _ ↦ hadd_pm x
      rw [h1, show α = (1 / 2 : ℝ) * ∑ x : S, |μ x - π x| from tvDistVec_apply μ π]
      ring
    have hsum_dp : ∑ x : S, dp x = α := by linarith
    have hsum_dm : ∑ x : S, dm x = α := by linarith
    let ρp : S → ℝ := α⁻¹ • dp
    let ρm : S → ℝ := α⁻¹ • dm
    have hρp : IsProbDist ρp := ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hα_pos.le) (hdp_nn x), by
      simp only [ρp, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum_dp]
      exact inv_mul_cancel₀ hα_pos.ne'⟩
    have hρm : IsProbDist ρm := ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hα_pos.le) (hdm_nn x), by
      simp only [ρm, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum_dm]
      exact inv_mul_cancel₀ hα_pos.ne'⟩
    have hdiff_μ : μ - π = α • (ρp - ρm) := by
      ext x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ρp, ρm]
      rw [← mul_sub, ← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul, hsub_pm x]
    have hπt : π ᵥ* Q ^ t = π := hstat.pow t
    have hvec_diff : (μ ᵥ* Q ^ t) - π = α • ((ρp ᵥ* Q ^ t) - (ρm ᵥ* Q ^ t)) := by
      calc (μ ᵥ* Q ^ t) - π = (μ ᵥ* Q ^ t) - (π ᵥ* Q ^ t) := by rw [hπt]
        _ = (μ - π) ᵥ* Q ^ t := by rw [Matrix.sub_vecMul]
        _ = (α • (ρp - ρm)) ᵥ* Q ^ t := by rw [hdiff_μ]
        _ = α • ((ρp - ρm) ᵥ* Q ^ t) := by rw [Matrix.smul_vecMul]
        _ = α • ((ρp ᵥ* Q ^ t) - (ρm ᵥ* Q ^ t)) := by rw [Matrix.sub_vecMul]
    have htv_eq : tvDistVec (μ ᵥ* Q ^ t) π = tvDistVec ((μ ᵥ* Q ^ t) - π) 0 := by
      rw [tvDistVec_apply, tvDistVec_apply]
      congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_; simp
    rw [htv_eq, hvec_diff, tvDistVec_smul_sub α hα_pos.le]
    have htri : tvDistVec (ρp ᵥ* Q ^ t) (ρm ᵥ* Q ^ t) ≤
        tvDistVec (ρp ᵥ* Q ^ t) π + tvDistVec (ρm ᵥ* Q ^ t) π := by
      rw [tvDistVec_comm (ρm ᵥ* Q ^ t) π]
      exact tvDistVec_triangle _ π _
    have h1 := Matrix.tvDistVec_vecMul_pow_le_maxTvDist Q π t hρp
    have h2 := Matrix.tvDistVec_vecMul_pow_le_maxTvDist Q π t hρm
    have hα_le : α ≤ Q.maxTvDist π s := Matrix.tvDistVec_vecMul_pow_le_maxTvDist Q π s hν
    have hsum_max : tvDistVec (ρp ᵥ* Q ^ t) (ρm ᵥ* Q ^ t) ≤ 2 * Q.maxTvDist π t := by
      linarith
    calc α * tvDistVec (ρp ᵥ* Q ^ t) (ρm ᵥ* Q ^ t)
        ≤ α * (2 * Q.maxTvDist π t) := mul_le_mul_of_nonneg_left hsum_max hα_pos.le
      _ ≤ Q.maxTvDist π s * (2 * Q.maxTvDist π t) :=
          mul_le_mul_of_nonneg_right hα_le
            (mul_nonneg (by norm_num) (Matrix.maxTvDist_nonneg Q π t))
      _ = 2 * Q.maxTvDist π s * Q.maxTvDist π t := by ring

private lemma miuraFaceBoundary_eq_stampFaceBoundary (m n : ℕ) :
    miuraFaceBoundary m n = stampFaceBoundary m n := by
  funext F
  rw [miuraFaceBoundary_def, stampFaceBoundary_def]

private lemma mixingTime_miura_of_eq_stamp {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : 2 ≤ m * n)
    (hiff : ∀ σ : MVAssignment (StampCrease m n),
      IsLocallyValidMiura m n σ ↔ IsLocallyMaekawaGrid σ) :
    ((faceFlipMatrix (IsLocallyValidMiura m n) (miuraFaceBoundary m n)).mixingTime
      (uniformDist (Subtype (IsLocallyValidMiura m n))) (1 / 4) : ℝ) ≤
      5 * ((m * n : ℕ) : ℝ) * Real.log (m * n) := by
  let e : Subtype (IsLocallyValidMiura m n) ≃ Subtype (IsLocallyMaekawaGrid (m := m) (n := n)) :=
    ⟨fun x ↦ ⟨x.1, (hiff x.1).mp x.2⟩, fun y ↦ ⟨y.1, (hiff y.1).mpr y.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hPQ : ∀ x y,
      faceFlipMatrix (IsLocallyMaekawaGrid (m := m) (n := n)) (stampFaceBoundary m n)
        (e x) (e y) =
      faceFlipMatrix (IsLocallyValidMiura m n) (miuraFaceBoundary m n) x y := fun x y ↦ by
    rw [faceFlipMatrix_apply, faceFlipMatrix_apply, miuraFaceBoundary_eq_stampFaceBoundary]
    have hdiag : (if e x = e y then (1 : ℝ) else 0) = if x = y then 1 else 0 := by
      simp [e.injective.eq_iff]
    have hcard : (Finset.univ.filter fun F : Fin m × Fin n ↦
          faceFlipStep (IsLocallyMaekawaGrid (m := m) (n := n)) (stampFaceBoundary m n) (e x) F =
            e y).card =
        (Finset.univ.filter fun F : Fin m × Fin n ↦
          faceFlipStep (IsLocallyValidMiura m n) (stampFaceBoundary m n) x F = y).card := by
      congr 1; ext F
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hflip_eq : (e x).1 = x.1 := rfl
      by_cases hval : IsLocallyValidMiura m n (faceFlip (stampFaceBoundary m n) F x.1)
      · have hval' : IsLocallyMaekawaGrid (faceFlip (stampFaceBoundary m n) F (e x).1) :=
          (hiff _).mp (hflip_eq.symm ▸ hval)
        rw [faceFlipStep_apply_of_pos _ _ _ _ hval, faceFlipStep_apply_of_pos _ _ _ _ hval']
        simp [e, Subtype.ext_iff]
      · have hval' : ¬ IsLocallyMaekawaGrid (faceFlip (stampFaceBoundary m n) F (e x).1) :=
          fun h ↦ hval (hflip_eq ▸ (hiff _).mpr h)
        rw [faceFlipStep_apply_of_neg _ _ _ _ hval, faceFlipStep_apply_of_neg _ _ _ _ hval']
        simp [e.injective.eq_iff]
    rw [hdiag, hcard]
  have hunif : uniformDist (Subtype (IsLocallyValidMiura m n)) ∘ e.symm =
      uniformDist (Subtype (IsLocallyMaekawaGrid (m := m) (n := n))) := by
    ext y; simp [Function.comp_apply, uniformDist_apply, Fintype.card_congr e]
  have heq := Matrix.mixingTime_eq_of_equiv e hPQ
    (uniformDist (Subtype (IsLocallyValidMiura m n))) (1 / 4)
  rw [hunif] at heq
  rw [← heq]
  exact mixingTime_squareGrid_le hm hn hmn

/-- **Mixing time of the Miura-ori face-flip Markov chain** (`\label{thm:mixing-miura}`):
for all `m, n ≥ 1`, the `1 / 4`-mixing time of the lazy face-flip Markov chain on locally
flat-foldable configurations of the `m × n` Miura-ori crease pattern is `O(m^4 n^9)`. -/
theorem miura_faceFlip_mixing :
    ∃ C > 0, ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
      ((faceFlipMatrix (IsLocallyValidMiura m n) (miuraFaceBoundary m n)).mixingTime
        (uniformDist (Subtype (IsLocallyValidMiura m n))) (1 / 4) : ℝ) ≤
        C * (m : ℝ) ^ 4 * (n : ℝ) ^ 9 := by
  classical
  obtain ⟨Cg, hCg, hglauber⟩ := glauber_three_coloring_grid_mixing
  obtain ⟨Cps, hCps, hps⟩ :=
    PaperLib.Probability.MarkovChain.exists_const_mixingTime_quarter_le_maxHittingTime.{0}
      (α := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  let Cg' : ℝ := max Cg 1
  have hCg'_ge : 1 ≤ Cg' := le_max_right _ _
  have hCg_le : Cg ≤ Cg' := le_max_left _ _
  refine ⟨max 5 (16 * Cps * Cg'), by positivity, fun m n hm hn ↦ ?_⟩
  let C : ℝ := max 5 (16 * Cps * Cg')
  have hC5 : 5 ≤ C := le_max_left _ _
  have hC16 : 16 * Cps * Cg' ≤ C := le_max_right _ _
  by_cases hm2 : 2 ≤ m
  · by_cases hn2 : 2 ≤ n
    · -- Main case: `2 ≤ m` and `2 ≤ n`
      let S := Subtype (IsLocallyValidMiura m n)
      let P := faceFlipMatrix (IsLocallyValidMiura m n) (miuraFaceBoundary m n)
      let π := uniformDist S
      let Q : Matrix S S ℝ := (1 / 3 : ℝ) • 1 + (2 / 3 : ℝ) • P
      let G := glauberGridColoringMatrix m n 3
      let πG := uniformDist ((rectGridGraph m n).Coloring (Fin 3))
      let q := miuraGlauberLumpingMap (m := m) (n := n)
      have : Nonempty (Fin m × Fin n) := ⟨(⟨0, hm⟩, ⟨0, hn⟩)⟩
      have : Nonempty ((rectGridGraph m n).Coloring (Fin 3)) := ⟨bipartiteColor m n 0 1 (by decide)⟩
      have : Nonempty S := ⟨q (bipartiteColor m n 0 1 (by decide))⟩
      have hP : IsStochasticMatrix P := isStochasticMatrix_faceFlipMatrix _ _
      have hπ : IsProbDist π := isProbDist_uniformDist S
      have hG : IsStochasticMatrix G :=
        isStochasticMatrix_glauberGridColoringMatrix hm hn (by decide : 1 ≤ 3)
      have hG_prob : IsProbDist πG := isProbDist_uniformDist _
      have hG_stat : IsStationaryMeasure G πG :=
        isStationaryMeasure_glauberGridColoringMatrix_uniformDist hm hn (by decide : 1 ≤ 3)
      have hQ_apply : ∀ x y : S,
          Q x y = (1 / 3 : ℝ) * (if x = y then 1 else 0) + (2 / 3 : ℝ) * P x y :=
        fun x y ↦ by simp [Q, Matrix.one_apply]
      have hQ : IsStochasticMatrix Q := by
        refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
        · rw [hQ_apply]; have := hP.nonneg x y; split_ifs <;> positivity
        · simp_rw [hQ_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ x), hP.row_sum x]
          norm_num
      have hQ_symm : Q.IsSymm := by
        ext x y
        rw [Matrix.transpose_apply, hQ_apply, hQ_apply]
        have hPs : P y x = P x y := congrFun (congrFun (isSymm_faceFlipMatrix _ _) x) y
        rw [hPs]; simp only [eq_comm]
      have hQ_rev : IsReversibleMeasure Q π := by
        intro x y; dsimp only [π]; rw [uniformDist_apply, uniformDist_apply]
        have hQs : Q x y = Q y x := congrFun (congrFun hQ_symm y) x
        rw [hQs]
      have hQ_stat : IsStationaryMeasure Q π := hQ_rev.isStationaryMeasure hQ
      have hpush : pushforwardDist q πG = π := by
        have hcard_eq : Fintype.card ((rectGridGraph m n).Coloring (Fin 3)) =
            3 * Fintype.card S := by
          rw [Fintype.card_congr (Equiv.sigmaFiberEquiv q).symm, Fintype.card_sigma]
          have hfib : ∀ τ : S, Fintype.card {c // q c = τ} = 3 := fun τ ↦ by
            rw [Fintype.card_subtype]
            exact card_fiber_miuraGlauberLumpingMap hm hn τ
          simp [hfib, S, mul_comm]
        ext τ
        dsimp only [π, πG]
        rw [pushforwardDist_apply, uniformDist_apply]
        have hsum : (∑ c : (rectGridGraph m n).Coloring (Fin 3),
            if q c = τ then uniformDist ((rectGridGraph m n).Coloring (Fin 3)) c else 0) =
            (Finset.univ.filter fun c : (rectGridGraph m n).Coloring (Fin 3) ↦
              q c = τ).card * (Fintype.card ((rectGridGraph m n).Coloring (Fin 3)) : ℝ)⁻¹ := by
          simp_rw [uniformDist_apply]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hsum, card_fiber_miuraGlauberLumpingMap hm hn τ, hcard_eq]
        have hcardS : (Fintype.card S : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr Fintype.card_pos).ne'
        push_cast; field_simp [hcardS]
      have hlump : IsMarkovLumping G Q q := by
        rw [isMarkovLumping_iff]
        intro c τ
        have hmn_ne : ((m * n : ℕ) : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (Nat.mul_pos hm hn)).ne'
        have hG_sum : (∑ c' : (rectGridGraph m n).Coloring (Fin 3),
            if q c' = τ then G c c' else 0) =
            (1 / ((m * n * 3 : ℕ) : ℝ)) *
              ∑ p : (Fin m × Fin n) × Fin 3,
                if q (glauberStep c p.1 p.2) = τ then (1 : ℝ) else 0 := by
          have hterm : ∀ c' : (rectGridGraph m n).Coloring (Fin 3),
              (if q c' = τ then G c c' else 0) =
                (1 / ((m * n * 3 : ℕ) : ℝ)) *
                  ∑ p : (Fin m × Fin n) × Fin 3,
                    if glauberStep c p.1 p.2 = c' ∧ q c' = τ then (1 : ℝ) else 0 := by
            intro c'
            dsimp only [G]
            rw [glauberGridColoringMatrix_apply, ← Finset.sum_boole]
            by_cases hq : q c' = τ
            · simp [hq]
            · simp [hq]
          simp_rw [hterm]
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_eq_single (glauberStep c p.1 p.2)
            (fun c' _ hc' ↦ by simp [hc'.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp
        rw [hG_sum, Fintype.sum_prod_type]
        have hstep_sum : ∀ F : Fin m × Fin n,
            (∑ k : Fin 3, if q (glauberStep c F k) = τ then (1 : ℝ) else 0) =
              2 * (if q c = τ then (1 : ℝ) else 0) +
                (if faceFlipStep (IsLocallyValidMiura m n) (miuraFaceBoundary m n) (q c) F = τ
                  then 1 else 0) := fun F ↦ by
          rw [Finset.sum_boole]
          exact card_filter_miuraGlauberLumpingMap_glauberStep hm2 hn2 c F τ
        simp_rw [hstep_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          show Fintype.card (Fin m × Fin n) = m * n by simp, nsmul_eq_mul]
        rw [hQ_apply]
        dsimp only [P]
        rw [faceFlipMatrix_apply, show Fintype.card (Fin m × Fin n) = m * n by simp,
          ← Finset.sum_boole]
        push_cast
        field_simp [hmn_ne]
        ring
      have hG_prim := isPrimitive_glauberGridColoringMatrix_three hm hn
      let tg := G.mixingTime πG (1 / 4)
      have hG_mix : G.maxTvDist πG tg ≤ 1 / 4 :=
        hG_prim.maxTvDist_mixingTime_le hG hG_stat hG_prob (by norm_num)
      have hQ_mix : Q.maxTvDist π tg ≤ 1 / 4 := by
        have hle := hlump.maxTvDist_le (surjective_miuraGlauberLumpingMap hm hn) πG tg
        rw [hpush] at hle
        exact hle.trans hG_mix
      have hQ_2t : Q.maxTvDist π (tg + tg) ≤ (1 / 4 : ℝ) / 2 := by
        have h2 := maxTvDist_add_le_two_mul hQ hQ_stat hπ tg tg
        nlinarith [Matrix.maxTvDist_nonneg Q π tg]
      have htg_bound : (tg : ℝ) ≤ Cg' * (m : ℝ) ^ 4 * (n : ℝ) ^ 9 :=
        (hglauber m n hm hn).trans (by gcongr)
      have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hmax_bound : ((max (tg + tg) 1 : ℕ) : ℝ) ≤ 2 * Cg' * (m : ℝ) ^ 4 * (n : ℝ) ^ 9 := by
        rw [Nat.cast_max, Nat.cast_add, Nat.cast_one]
        have hm4 : (1 : ℝ) ≤ (m : ℝ) ^ 4 := one_le_pow₀ hm1R
        have hn9 : (1 : ℝ) ≤ (n : ℝ) ^ 9 := one_le_pow₀ hn1R
        have hmn49 : (1 : ℝ) ≤ (m : ℝ) ^ 4 * (n : ℝ) ^ 9 :=
          one_le_mul_of_one_le_of_one_le hm4 hn9
        have h1_le : (1 : ℝ) ≤ 2 * Cg' * (m : ℝ) ^ 4 * (n : ℝ) ^ 9 := by
          calc (1 : ℝ) ≤ 2 * Cg' * 1 := by linarith
            _ ≤ 2 * Cg' * ((m : ℝ) ^ 4 * (n : ℝ) ^ 9) :=
                mul_le_mul_of_nonneg_left hmn49 (by positivity)
            _ = 2 * Cg' * (m : ℝ) ^ 4 * (n : ℝ) ^ 9 := by ring
        exact max_le (by linarith) h1_le
      have hhit_le :
          (PaperLib.Probability.MarkovChain.maxHittingTime P hP π (1 / 4)).toReal ≤
            16 * Cg' * (m : ℝ) ^ 4 * (n : ℝ) ^ 9 := by
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
        rw [PaperLib.Probability.MarkovChain.maxHittingTime_def]
        refine iSup₂_le fun x A ↦ iSup_le fun hA ↦ ?_
        have hQhit := fun y ↦ Matrix.meanSetHittingTime_le_of_maxTvDist hQ hQ_stat hπ
          (α := (1 / 4 : ℝ)) (by norm_num) hA hQ_2t y
        let g : S → ℝ := fun y ↦ (Q.meanSetHittingTime hQ A y).toReal
        have hg_nn : ∀ y, 0 ≤ g y := fun _ ↦ ENNReal.toReal_nonneg
        have hstep : ∀ z ∉ A, 1 + ∑ y : S, P z y * g y ≤ g z := by
          intro z hz
          have heq := Matrix.meanSetHittingTime_eq_one_add_sum hQ hz
          have hfin : ∀ y : S, ENNReal.ofReal (Q z y) * Q.meanSetHittingTime hQ A y ≠ ⊤ :=
            fun y ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hQhit y).1
          have htoReal : g z = 1 + ∑ y : S, Q z y * g y := by
            dsimp only [g]
            rw [heq, ENNReal.toReal_add ENNReal.one_ne_top
              (ENNReal.sum_ne_top.mpr fun y _ ↦ hfin y),
              ENNReal.toReal_one, ENNReal.toReal_sum (fun y _ ↦ hfin y)]
            congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hQ.nonneg z y)]
          have hsumQ : ∑ y : S, Q z y * g y =
              (1 / 3 : ℝ) * g z + (2 / 3 : ℝ) * ∑ y : S, P z y * g y := by
            simp_rw [hQ_apply, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
              ite_mul, one_mul, zero_mul]
            rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ z)]
          rw [hsumQ] at htoReal
          linarith
        obtain ⟨hfinP, hsup⟩ :=
          Matrix.toReal_meanSetHittingTime_le_of_superharmonic hP hg_nn hstep x
        have hQx := (hQhit x).2
        rw [show (2 : ℝ) * ((max (tg + tg) 1 : ℕ) : ℝ) / (1 / 4 : ℝ) =
          8 * ((max (tg + tg) 1 : ℕ) : ℝ) by ring] at hQx
        rw [← ENNReal.ofReal_toReal hfinP]
        exact ENNReal.ofReal_le_ofReal (hsup.trans (hQx.trans (by linarith)))
      have hQ_irr : Q.IsIrreducible := by
        rw [Matrix.isIrreducible_iff_exists_pow_pos hQ.nonneg]
        intro σ τ
        obtain ⟨c₁, rfl⟩ := surjective_miuraGlauberLumpingMap hm hn σ
        obtain ⟨c₂, rfl⟩ := surjective_miuraGlauberLumpingMap hm hn τ
        obtain ⟨_, k, hk0, hk⟩ := hG_prim
        refine ⟨k, hk0, ?_⟩
        have hlump_k : (Q ^ k) (q c₁) (q c₂) =
            ∑ c' : (rectGridGraph m n).Coloring (Fin 3),
              if q c' = q c₂ then (G ^ k) c₁ c' else 0 :=
          ((isMarkovLumping_iff _ _ _).mp (hlump.pow k) c₁ (q c₂)).symm
        rw [hlump_k]
        have hle_sum : (G ^ k) c₁ c₂ ≤ ∑ c', if q c' = q c₂ then (G ^ k) c₁ c' else 0 := by
          have hterm : (if q c₂ = q c₂ then (G ^ k) c₁ c₂ else 0) = (G ^ k) c₁ c₂ :=
            ite_eq_left rfl
          rw [← hterm]
          refine Finset.single_le_sum
            (f := fun c' ↦ if q c' = q c₂ then (G ^ k) c₁ c' else 0)
            (fun c' _ ↦ by
              by_cases hc : q c' = q c₂
              · simp [hc, (hG.pow k).nonneg c₁ c']
              · simp [hc])
            (Finset.mem_univ c₂)
        exact lt_of_lt_of_le (hk c₁ c₂) hle_sum
      have hP_irr : P.IsIrreducible := by
        rw [Matrix.isIrreducible_iff_exists_pow_pos hP.nonneg]
        intro σ τ
        obtain ⟨k, hk0, hk⟩ :=
          (Matrix.isIrreducible_iff_exists_pow_pos hQ.nonneg).mp hQ_irr σ τ
        have hQP : ∀ x y : S, Q x y ≤ (3 / 2 : ℝ) * P x y := fun x y ↦ by
          rw [hQ_apply]
          by_cases hxy : x = y
          · subst hxy
            have hhalf := half_le_diag_faceFlipMatrix (IsLocallyValidMiura m n)
              (miuraFaceBoundary m n) x
            rw [ite_eq_left rfl]
            linarith
          · rw [ite_eq_right hxy, mul_zero, zero_add]; linarith [hP.nonneg x y]
        have hpow_le := pow_le_mul_pow_of_le hQ.nonneg hP.nonneg
          (by norm_num : (0 : ℝ) ≤ 3 / 2) hQP k σ τ
        refine ⟨k, hk0, ?_⟩
        have hpos_pow : (0 : ℝ) < (3 / 2 : ℝ) ^ k := by positivity
        nlinarith
      have hmix := hps hP hP_irr (half_le_diag_faceFlipMatrix _ _)
        (isReversibleMeasure_faceFlipMatrix_uniformDist _ _) hπ
      calc (P.mixingTime π (1 / 4) : ℝ)
          ≤ Cps * (PaperLib.Probability.MarkovChain.maxHittingTime P hP π (1 / 4)).toReal := hmix
        _ ≤ Cps * (16 * Cg' * (m : ℝ) ^ 4 * (n : ℝ) ^ 9) :=
            mul_le_mul_of_nonneg_left hhit_le hCps.le
        _ = (16 * Cps * Cg') * (m : ℝ) ^ 4 * (n : ℝ) ^ 9 := by ring
        _ ≤ C * (m : ℝ) ^ 4 * (n : ℝ) ^ 9 := by gcongr
    · -- Case `2 ≤ m` and `n = 1`
      have hn1 : n = 1 := by omega
      subst hn1
      have hiff : ∀ σ : MVAssignment (StampCrease m 1),
          IsLocallyValidMiura m 1 σ ↔ IsLocallyMaekawaGrid σ := fun σ ↦ by
        simp only [isLocallyValidMiura_iff, isLocallyMaekawaGrid_iff]
        exact ⟨fun _ r c ↦ Fin.elim0 c, fun _ r c ↦ Fin.elim0 c⟩
      have hsq := mixingTime_miura_of_eq_stamp hm le_rfl (by omega : 2 ≤ m * 1) hiff
      have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hlog : Real.log ((m : ℝ) * ((1 : ℕ) : ℝ)) ≤ (m : ℝ) := by
        have h1 : Real.log (m : ℝ) ≤ (m : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
        simpa using h1.trans (by linarith)
      have hm2_le : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 4 := pow_le_pow_right₀ hmR (by decide)
      have h5 : 5 * ((m * 1 : ℕ) : ℝ) * Real.log ((m : ℝ) * ((1 : ℕ) : ℝ)) ≤
          C * (m : ℝ) ^ 4 * ((1 : ℕ) : ℝ) ^ 9 := by
        calc 5 * ((m * 1 : ℕ) : ℝ) * Real.log ((m : ℝ) * ((1 : ℕ) : ℝ))
            ≤ 5 * ((m : ℝ) * 1) * (m : ℝ) := by
              rw [show ((m * 1 : ℕ) : ℝ) = (m : ℝ) * 1 by push_cast; ring]
              exact mul_le_mul_of_nonneg_left hlog (by positivity)
          _ = 5 * (m : ℝ) ^ 2 := by ring
          _ ≤ 5 * (m : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hm2_le (by norm_num)
          _ ≤ C * (m : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hC5 (by positivity)
          _ = C * (m : ℝ) ^ 4 * ((1 : ℕ) : ℝ) ^ 9 := by push_cast; ring
      exact hsq.trans h5
  · -- Case `m = 1`
    have hm1 : m = 1 := by omega
    subst hm1
    by_cases hn2 : 2 ≤ n
    · have hiff : ∀ σ : MVAssignment (StampCrease 1 n),
          IsLocallyValidMiura 1 n σ ↔ IsLocallyMaekawaGrid σ := fun σ ↦ by
        simp only [isLocallyValidMiura_iff, isLocallyMaekawaGrid_iff]
        exact ⟨fun _ r c ↦ Fin.elim0 r, fun _ r c ↦ Fin.elim0 r⟩
      have hsq := mixingTime_miura_of_eq_stamp le_rfl hn (by omega : 2 ≤ 1 * n) hiff
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hlog : Real.log (((1 : ℕ) : ℝ) * (n : ℝ)) ≤ (n : ℝ) := by
        have h1 : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
        simpa using h1.trans (by linarith)
      have hn2_le : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 9 := pow_le_pow_right₀ hnR (by decide)
      have h5 : 5 * ((1 * n : ℕ) : ℝ) * Real.log (((1 : ℕ) : ℝ) * (n : ℝ)) ≤
          C * ((1 : ℕ) : ℝ) ^ 4 * (n : ℝ) ^ 9 := by
        calc 5 * ((1 * n : ℕ) : ℝ) * Real.log (((1 : ℕ) : ℝ) * (n : ℝ))
            ≤ 5 * (1 * (n : ℝ)) * (n : ℝ) := by
              rw [show ((1 * n : ℕ) : ℝ) = 1 * (n : ℝ) by push_cast; ring]
              exact mul_le_mul_of_nonneg_left hlog (by positivity)
          _ = 5 * (n : ℝ) ^ 2 := by ring
          _ ≤ 5 * (n : ℝ) ^ 9 := mul_le_mul_of_nonneg_left hn2_le (by norm_num)
          _ ≤ C * (n : ℝ) ^ 9 := mul_le_mul_of_nonneg_right hC5 (by positivity)
          _ = C * ((1 : ℕ) : ℝ) ^ 4 * (n : ℝ) ^ 9 := by push_cast; ring
      exact hsq.trans h5
    · -- Case `m = 1` and `n = 1`
      have hn1 : n = 1 := by omega
      subst hn1
      let P := faceFlipMatrix (IsLocallyValidMiura 1 1) (miuraFaceBoundary 1 1)
      let π := uniformDist (Subtype (IsLocallyValidMiura 1 1))
      have hsub : Subsingleton (Subtype (IsLocallyValidMiura 1 1)) := ⟨fun a b ↦ by
        ext cr; cases cr with
        | horiz r _ => exact Fin.elim0 r
        | vert _ c => exact Fin.elim0 c⟩
      have hmt : P.mixingTime π (1 / 4) = 0 := by
        apply Nat.eq_zero_of_le_zero
        refine Matrix.mixingTime_le_of_le
          (Matrix.maxTvDist_le_of_forall (by norm_num) fun ν hν ↦ ?_)
        rw [pow_zero, Matrix.vecMul_one, tvDistVec_apply]
        have hzero : ∀ x : Subtype (IsLocallyValidMiura 1 1), ν x - π x = 0 := fun x ↦ by
          have : Unique (Subtype (IsLocallyValidMiura 1 1)) := uniqueOfSubsingleton x
          have h1 : ν x = 1 := by rw [← hν.sum_eq_one, Fintype.sum_subsingleton _ x]
          have h2 : π x = 1 := by
            simp only [π, uniformDist_apply, Fintype.card_unique]; norm_num
          linarith
        simp [hzero]
      rw [hmt, Nat.cast_zero]
      positivity

end Papers.arxiv_2502_04279
