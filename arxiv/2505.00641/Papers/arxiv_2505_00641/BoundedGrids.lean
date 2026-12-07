/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors

This file contains a formalization of results from:
  Nan An, "Expected First Return Times for Random Walks on Bounded Grids", arXiv:2505.00641v2,
  licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nan An, "Expected First Return Times for
   Random Walks on Bounded Grids", arXiv:2505.00641, https://arxiv.org/abs/2505.00641. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00641.ReturnTimeFormula

/-!
# Expected First Return Times on Bounded Rectangular Grids

This module formalizes Section 3 (`Over Bounded Grids`) of Nan An, *"Expected First Return Times
for Random Walks on Bounded Grids"* (`arXiv:2505.00641v2`), deriving closed-form expected first
return times on the `d`-dimensional discrete rectangular box
`GridBox n = ∀ i : Fin d, Fin (n i)` (`0 < d`) under all three boundary conditions:

1. **Periodic (torus)** (`periodicGridWalk`): `E = ∏ i, (n i : ℝ)` at every grid point.
2. **Stay-still wall** (`stayStillGridWalk`): `E = ∏ i, (n i : ℝ)` at every grid point
   (including boundary and corner points, since the transition matrix is symmetric doubly
   stochastic; see `README.md#formalization-notes` for the boundary-shift discrepancy in `main.tex`
   line 285).
3. **Reflecting boundary** (`reflectingGridWalk`, `∀ i, 2 ≤ n i`):
   `E = (2 : ℝ) ^ boundaryCoordCount n o * ∏ i, ((n i : ℝ) - 1)`, where `boundaryCoordCount n o`
   counts the coordinates of `o` lying on `{0, n i - 1}`. In `d = 2`, this specializes to
   `(n 0 - 1)(n 1 - 1)`, `2(n 0 - 1)(n 1 - 1)`, and `4(n 0 - 1)(n 1 - 1)` for interior, edge,
   and corner points respectively.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2505_00641

/-! ### 1. Discrete Rectangular Grid and Coordinate-Step Transition Matrices -/

section CoordStep

/-- The `d`-dimensional bounded rectangular grid `{0, ..., n₁ - 1} × ⋯ × {0, ..., n_d - 1}`. -/
abbrev GridBox {d : ℕ} (n : Fin d → ℕ) := ∀ i : Fin d, Fin (n i)

/-- The transition matrix of a nearest-neighbor random walk on `GridBox n` where at each step a
direction `(i, dir) : Fin d × Bool` is chosen uniformly at random (each with probability `1 / (2d)`)
and coordinate `i` evolves via `step i (x i) dir`. -/
noncomputable def coordStepMatrix {d : ℕ} (n : Fin d → ℕ)
    (step : ∀ i : Fin d, Fin (n i) → Bool → Fin (n i)) :
    Matrix (GridBox n) (GridBox n) ℝ :=
  Matrix.of fun x y ↦
    ((Finset.univ.filter fun p : Fin d × Bool ↦
      Function.update x p.1 (step p.1 (x p.1) p.2) = y).card : ℝ) / (2 * (d : ℝ))

/-- Definitional entry formula for `coordStepMatrix`. -/
theorem coordStepMatrix_apply {d : ℕ} (n : Fin d → ℕ)
    (step : ∀ i : Fin d, Fin (n i) → Bool → Fin (n i)) (x y : GridBox n) :
    coordStepMatrix n step x y =
      ((Finset.univ.filter fun p : Fin d × Bool ↦
        Function.update x p.1 (step p.1 (x p.1) p.2) = y).card : ℝ) / (2 * (d : ℝ)) := by
  rw [coordStepMatrix, Matrix.of_apply]

/-- Every entry of `coordStepMatrix n step` is nonnegative. -/
theorem coordStepMatrix_nonneg {d : ℕ} (n : Fin d → ℕ)
    (step : ∀ i : Fin d, Fin (n i) → Bool → Fin (n i)) (x y : GridBox n) :
    0 ≤ coordStepMatrix n step x y := by
  rw [coordStepMatrix_apply]
  exact div_nonneg (Nat.cast_nonneg _) (by positivity)

/-- For `0 < d`, `coordStepMatrix n step` is row-stochastic. -/
theorem coordStepMatrix_mem_rowStochastic {d : ℕ} (hd : 0 < d) (n : Fin d → ℕ)
    (step : ∀ i : Fin d, Fin (n i) → Bool → Fin (n i)) :
    coordStepMatrix n step ∈ Matrix.rowStochastic ℝ (GridBox n) := by
  classical
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨coordStepMatrix_nonneg n step, fun x ↦ ?_⟩
  simp_rw [coordStepMatrix_apply, ← Finset.sum_div]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin d × Bool)))
    (t := (Finset.univ : Finset (GridBox n)))
    (f := fun p : Fin d × Bool ↦ Function.update x p.1 (step p.1 (x p.1) p.2))
    (fun _ _ ↦ Finset.mem_univ _)
  have hsum_nat :
      (∑ y : GridBox n,
        (Finset.univ.filter fun p : Fin d × Bool ↦
          Function.update x p.1 (step p.1 (x p.1) p.2) = y).card) = 2 * d := by
    rw [← hfib]
    simp [mul_comm]
  have hsum_real :
      (∑ y : GridBox n,
        ((Finset.univ.filter fun p : Fin d × Bool ↦
          Function.update x p.1 (step p.1 (x p.1) p.2) = y).card : ℝ)) = 2 * (d : ℝ) := by
    exact_mod_cast hsum_nat
  rw [hsum_real]
  have hd_ne : (2 * (d : ℝ)) ≠ 0 := by positivity
  exact div_self hd_ne

private lemma update_eq_iff_coord_eq {d : ℕ} {n : Fin d → ℕ} (x y : GridBox n)
    (i : Fin d) (z : Fin (n i)) :
    Function.update x i z = y ↔ z = y i ∧ ∀ j : Fin d, j ≠ i → x j = y j := by
  constructor
  · intro h
    refine ⟨?_, fun j hj ↦ ?_⟩
    · have hi := congrFun h i
      simpa using hi
    · have hj' := congrFun h j
      simpa [hj] using hj'
  · rintro ⟨hz, hother⟩
    ext j
    by_cases hji : j = i
    · subst hji
      simp [hz]
    · simp [hji, hother j hji]

private lemma eq_of_agree_off_two {d : ℕ} {n : Fin d → ℕ} {x y : GridBox n} {i₁ i₂ : Fin d}
    (hne : i₁ ≠ i₂) (h1 : ∀ j : Fin d, j ≠ i₁ → x j = y j)
    (h2 : ∀ j : Fin d, j ≠ i₂ → x j = y j) : x = y := by
  funext j
  by_cases hj : j = i₁
  · subst hj
    exact h2 j hne
  · exact h1 j hj

private lemma filter_coord_card_of_unique_diff {d : ℕ} {n : Fin d → ℕ}
    (step : ∀ i : Fin d, Fin (n i) → Bool → Fin (n i))
    (x y : GridBox n) (hxy : x ≠ y) (i₀ : Fin d)
    (hdiff : ∀ j : Fin d, j ≠ i₀ → x j = y j) :
    (Finset.univ.filter fun p : Fin d × Bool ↦
      Function.update x p.1 (step p.1 (x p.1) p.2) = y).card =
      (Finset.univ.filter fun dir : Bool ↦ step i₀ (x i₀) dir = y i₀).card := by
  classical
  refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [update_eq_iff_coord_eq x y] at hp
    have hpi : p.1 = i₀ := by
      by_contra hne
      exact hxy (eq_of_agree_off_two hne hp.2 hdiff)
    subst hpi
    exact hp.1
  · intro p₁ hp₁ p₂ hp₂ hdir
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rw [update_eq_iff_coord_eq x y] at hp₁ hp₂
    have hp1_eq : p₁.1 = i₀ := by
      by_contra hne
      exact hxy (eq_of_agree_off_two hne hp₁.2 hdiff)
    have hp2_eq : p₂.1 = i₀ := by
      by_contra hne
      exact hxy (eq_of_agree_off_two hne hp₂.2 hdiff)
    exact Prod.ext (hp1_eq.trans hp2_eq.symm) hdir
  · intro dir hdir
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hdir
    refine ⟨(i₀, dir), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [update_eq_iff_coord_eq x y]
    exact ⟨hdir, hdiff⟩

private lemma filter_coord_card_eq_zero_of_no_unique_diff {d : ℕ} {n : Fin d → ℕ}
    (step : ∀ i : Fin d, Fin (n i) → Bool → Fin (n i))
    (x y : GridBox n)
    (hno : ¬ ∃ i₀ : Fin d, ∀ j : Fin d, j ≠ i₀ → x j = y j) :
    (Finset.univ.filter fun p : Fin d × Bool ↦
      Function.update x p.1 (step p.1 (x p.1) p.2) = y).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  rw [update_eq_iff_coord_eq x y] at hp
  exact hno ⟨p.1, hp.2⟩

/-- **Product-weight detailed balance for `coordStepMatrix`**: if each 1D coordinate rule
`step i` satisfies detailed balance with respect to `w i : Fin (n i) → ℝ`, then `coordStepMatrix`
satisfies detailed balance with respect to the product weight `W x = ∏ i, w i (x i)`. -/
theorem coordStepMatrix_detailedBalance {d : ℕ} (n : Fin d → ℕ)
    (step : ∀ i : Fin d, Fin (n i) → Bool → Fin (n i))
    (w : ∀ i : Fin d, Fin (n i) → ℝ)
    (hdb : ∀ (i : Fin d) (a b : Fin (n i)),
      w i a * ((Finset.univ.filter fun dir : Bool ↦ step i a dir = b).card : ℝ) =
        w i b * ((Finset.univ.filter fun dir : Bool ↦ step i b dir = a).card : ℝ))
    (x y : GridBox n) :
    (∏ i : Fin d, w i (x i)) * coordStepMatrix n step x y =
      (∏ i : Fin d, w i (y i)) * coordStepMatrix n step y x := by
  classical
  by_cases hxy : x = y
  · subst hxy; rfl
  · by_cases hex : ∃ i₀ : Fin d, ∀ j : Fin d, j ≠ i₀ → x j = y j
    · obtain ⟨i₀, hi₀⟩ := hex
      have hi₀' : ∀ j : Fin d, j ≠ i₀ → y j = x j := fun j hj ↦ (hi₀ j hj).symm
      have hyx : y ≠ x := Ne.symm hxy
      rw [coordStepMatrix_apply, coordStepMatrix_apply,
        filter_coord_card_of_unique_diff step x y hxy i₀ hi₀,
        filter_coord_card_of_unique_diff step y x hyx i₀ hi₀']
      have hprod_x :
          (∏ i : Fin d, w i (x i)) =
            w i₀ (x i₀) * ∏ j ∈ Finset.univ.erase i₀, w j (x j) :=
        (Finset.mul_prod_erase Finset.univ (fun i ↦ w i (x i)) (Finset.mem_univ i₀)).symm
      have hprod_y :
          (∏ i : Fin d, w i (y i)) =
            w i₀ (y i₀) * ∏ j ∈ Finset.univ.erase i₀, w j (y j) :=
        (Finset.mul_prod_erase Finset.univ (fun i ↦ w i (y i)) (Finset.mem_univ i₀)).symm
      have hrest :
          (∏ j ∈ Finset.univ.erase i₀, w j (x j)) =
            ∏ j ∈ Finset.univ.erase i₀, w j (y j) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [hi₀ j (Finset.ne_of_mem_erase hj)]
      rw [hprod_x, hprod_y, hrest]
      have h1d := hdb i₀ (x i₀) (y i₀)
      calc w i₀ (x i₀) * (∏ j ∈ Finset.univ.erase i₀, w j (y j)) *
              (((Finset.univ.filter fun dir : Bool ↦ step i₀ (x i₀) dir = y i₀).card : ℝ) /
                (2 * (d : ℝ)))
          = (w i₀ (x i₀) *
              ((Finset.univ.filter fun dir : Bool ↦ step i₀ (x i₀) dir = y i₀).card : ℝ)) *
              ((∏ j ∈ Finset.univ.erase i₀, w j (y j)) / (2 * (d : ℝ))) := by ring
        _ = (w i₀ (y i₀) *
              ((Finset.univ.filter fun dir : Bool ↦ step i₀ (y i₀) dir = x i₀).card : ℝ)) *
              ((∏ j ∈ Finset.univ.erase i₀, w j (y j)) / (2 * (d : ℝ))) := by rw [h1d]
        _ = w i₀ (y i₀) * (∏ j ∈ Finset.univ.erase i₀, w j (y j)) *
              (((Finset.univ.filter fun dir : Bool ↦ step i₀ (y i₀) dir = x i₀).card : ℝ) /
                (2 * (d : ℝ))) := by ring
    · have hex' : ¬ ∃ i₀ : Fin d, ∀ j : Fin d, j ≠ i₀ → y j = x j := by
        rintro ⟨i₀, hi₀⟩
        exact hex ⟨i₀, fun j hj ↦ (hi₀ j hj).symm⟩
      rw [coordStepMatrix_apply, coordStepMatrix_apply,
        filter_coord_card_eq_zero_of_no_unique_diff step x y hex,
        filter_coord_card_eq_zero_of_no_unique_diff step y x hex']
      simp

/-- Left-invariant stationary vector corollary of `coordStepMatrix_detailedBalance`:
`(fun x ↦ ∏ i, w i (x i)) ᵥ* coordStepMatrix n step = fun x ↦ ∏ i, w i (x i)`. -/
theorem productWeight_vecMul_coordStepMatrix {d : ℕ} (hd : 0 < d) (n : Fin d → ℕ)
    (step : ∀ i : Fin d, Fin (n i) → Bool → Fin (n i))
    (w : ∀ i : Fin d, Fin (n i) → ℝ)
    (hdb : ∀ (i : Fin d) (a b : Fin (n i)),
      w i a * ((Finset.univ.filter fun dir : Bool ↦ step i a dir = b).card : ℝ) =
        w i b * ((Finset.univ.filter fun dir : Bool ↦ step i b dir = a).card : ℝ)) :
    (fun x : GridBox n ↦ ∏ i : Fin d, w i (x i)) ᵥ* coordStepMatrix n step =
      fun x : GridBox n ↦ ∏ i : Fin d, w i (x i) := by
  ext y
  rw [Matrix.vecMul, dotProduct]
  have hrow := (Matrix.mem_rowStochastic_iff_sum.mp
    (coordStepMatrix_mem_rowStochastic hd n step)).2 y
  calc ∑ x : GridBox n, (∏ i : Fin d, w i (x i)) * coordStepMatrix n step x y
      = ∑ x : GridBox n, (∏ i : Fin d, w i (y i)) * coordStepMatrix n step y x :=
        Finset.sum_congr rfl fun x _ ↦ coordStepMatrix_detailedBalance n step w hdb x y
    _ = (∏ i : Fin d, w i (y i)) * ∑ x : GridBox n, coordStepMatrix n step y x := by
        rw [← Finset.mul_sum]
    _ = ∏ i : Fin d, w i (y i) := by rw [hrow, mul_one]

/-- **Irreducibility / reachability for `coordStepMatrix`**: if `0 < d` and every 1D coordinate
rule `step i` connects all pairs `(a, b)` in `Fin (n i)`, then every pair `(x, y)` in `GridBox n`
is connected in `(coordStepMatrix n step).supportDigraph`. -/
theorem reflTransGen_coordStepMatrix_of_coord_reach {d : ℕ} (hd : 0 < d) (n : Fin d → ℕ)
    (step : ∀ i : Fin d, Fin (n i) → Bool → Fin (n i))
    (hreach1d : ∀ (i : Fin d) (a b : Fin (n i)),
      Relation.ReflTransGen (fun u v : Fin (n i) ↦ ∃ dir : Bool, step i u dir = v) a b)
    (x y : GridBox n) :
    Relation.ReflTransGen (coordStepMatrix n step).supportDigraph.Adj x y := by
  classical
  have hcoord_update :
      ∀ (i : Fin d) (z : GridBox n) (b : Fin (n i)),
        Relation.ReflTransGen (coordStepMatrix n step).supportDigraph.Adj z
          (Function.update z i b) := by
    intro i z b
    have h1 := hreach1d i (z i) b
    induction h1 with
    | refl =>
      rw [Function.update_eq_self]
    | @tail u v _ huv ih =>
      rcases huv with ⟨dir, hdir⟩
      refine Relation.ReflTransGen.trans ih ?_
      by_cases huv_eq : Function.update z i u = Function.update z i v
      · rw [huv_eq]
      · refine Relation.ReflTransGen.single ?_
        change 0 < coordStepMatrix n step (Function.update z i u) (Function.update z i v)
        rw [coordStepMatrix_apply]
        refine div_pos (Nat.cast_pos.mpr ?_) (by positivity)
        refine Finset.card_pos.mpr ⟨(i, dir), ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self,
          Function.update_idem, hdir]
  have hind :
      ∀ (S : Finset (Fin d)),
        Relation.ReflTransGen (coordStepMatrix n step).supportDigraph.Adj x
          (fun j ↦ if j ∈ S then y j else x j) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ↓reduceIte]
      exact Relation.ReflTransGen.refl
    | @insert i S hi ih =>
      have hupd :
          (fun j : Fin d ↦ if j ∈ insert i S then y j else x j) =
            Function.update (fun j : Fin d ↦ if j ∈ S then y j else x j) i (y i) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      rw [hupd]
      exact Relation.ReflTransGen.trans ih (hcoord_update i _ (y i))
  have hfinal : (fun j : Fin d ↦ if j ∈ (Finset.univ : Finset (Fin d)) then y j else x j) = y := by
    ext j; simp
  rw [← hfinal]
  exact hind Finset.univ

end CoordStep

/-! ### 2. Case (1): Periodic (Torus) Bounded Grid -/

section PeriodicGrid

/-- One-dimensional periodic step (`±1 mod m`). -/
def periodicStep1D (m : ℕ) [NeZero m] (k : Fin m) (dir : Bool) : Fin m :=
  match dir with
  | true => ⟨(k.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩
  | false => ⟨(k.1 + (m - 1)) % m, Nat.mod_lt _ (NeZero.pos m)⟩

/-- Periodic step in the positive direction (`+1 mod m`). -/
@[simp]
theorem periodicStep1D_true (m : ℕ) [NeZero m] (k : Fin m) :
    periodicStep1D m k true = ⟨(k.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
  rfl

/-- Periodic step in the negative direction (`-1 mod m`). -/
@[simp]
theorem periodicStep1D_false (m : ℕ) [NeZero m] (k : Fin m) :
    periodicStep1D m k false = ⟨(k.1 + (m - 1)) % m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
  rfl

/-- Transition matrix of the uniform random walk on the `d`-dimensional periodic torus grid. -/
noncomputable def periodicGridWalk {d : ℕ} (n : Fin d → ℕ) [∀ i, NeZero (n i)] :
    Matrix (GridBox n) (GridBox n) ℝ :=
  coordStepMatrix n fun i ↦ periodicStep1D (n i)

/-- Entrywise expansion of `periodicGridWalk n`. -/
@[simp]
theorem periodicGridWalk_apply {d : ℕ} (n : Fin d → ℕ) [∀ i, NeZero (n i)]
    (x y : GridBox n) :
    periodicGridWalk n x y =
      coordStepMatrix n (fun i ↦ periodicStep1D (n i)) x y := by
  rfl

private lemma periodicStep1D_true_iff_false (m : ℕ) [NeZero m] (a b : Fin m) :
    periodicStep1D m a true = b ↔ periodicStep1D m b false = a := by
  have hm : 0 < m := NeZero.pos m
  have ha := a.2
  have hb := b.2
  simp only [periodicStep1D, Fin.ext_iff]
  constructor
  · intro h
    calc (b.1 + (m - 1)) % m
        = ((a.1 + 1) % m + (m - 1)) % m := by rw [← h]
      _ = (a.1 + 1 + (m - 1)) % m := Nat.mod_add_mod (a.1 + 1) m (m - 1)
      _ = (a.1 + m) % m := by congr 1; omega
      _ = a.1 % m := Nat.add_mod_right a.1 m
      _ = a.1 := Nat.mod_eq_of_lt ha
  · intro h
    calc (a.1 + 1) % m
        = ((b.1 + (m - 1)) % m + 1) % m := by rw [← h]
      _ = (b.1 + (m - 1) + 1) % m := Nat.mod_add_mod (b.1 + (m - 1)) m 1
      _ = (b.1 + m) % m := by congr 1; omega
      _ = b.1 % m := Nat.add_mod_right b.1 m
      _ = b.1 := Nat.mod_eq_of_lt hb

/-- Any two states in `Fin m` (`NeZero m`) are connected by `periodicStep1D`. -/
theorem periodicStep1D_reach (m : ℕ) [NeZero m] (a b : Fin m) :
    Relation.ReflTransGen (fun u v : Fin m ↦ ∃ dir : Bool, periodicStep1D m u dir = v) a b := by
  have hm : 0 < m := NeZero.pos m
  have hsteps : ∀ t : ℕ,
      Relation.ReflTransGen (fun u v : Fin m ↦ ∃ dir : Bool, periodicStep1D m u dir = v) a
        ⟨(a.1 + t) % m, Nat.mod_lt _ hm⟩ := by
    intro t
    induction t with
    | zero =>
      have h0 : (⟨(a.1 + 0) % m, Nat.mod_lt _ hm⟩ : Fin m) = a := by
        simp [Nat.mod_eq_of_lt a.2]
      rw [h0]
    | succ t ih =>
      refine Relation.ReflTransGen.tail ih ⟨true, ?_⟩
      apply Fin.ext
      dsimp only [periodicStep1D]
      rw [Nat.mod_add_mod, Nat.add_assoc]
  have hmod : (a.1 + (b.1 + (m - a.1))) % m = b.1 := by
    have ha := a.2
    have hb := b.2
    have hsum : a.1 + (b.1 + (m - a.1)) = b.1 + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  have htarget : (⟨(a.1 + (b.1 + (m - a.1))) % m, Nat.mod_lt _ hm⟩ : Fin m) = b :=
    Fin.ext hmod
  rw [← htarget]
  exact hsteps (b.1 + (m - a.1))

/-- Row-stochasticity of `periodicGridWalk n` for `0 < d`. -/
theorem periodicGridWalk_mem_rowStochastic {d : ℕ} (hd : 0 < d) (n : Fin d → ℕ)
    [∀ i, NeZero (n i)] :
    periodicGridWalk n ∈ Matrix.rowStochastic ℝ (GridBox n) := by
  rw [periodicGridWalk]
  exact coordStepMatrix_mem_rowStochastic hd n fun i ↦ periodicStep1D (n i)

/-- Symmetry (`Uᵀ = U`) of `periodicGridWalk n`. -/
theorem periodicGridWalk_transpose {d : ℕ} (n : Fin d → ℕ) [∀ i, NeZero (n i)] :
    (periodicGridWalk n)ᵀ = periodicGridWalk n := by
  ext y x
  rw [Matrix.transpose_apply]
  have hdb := coordStepMatrix_detailedBalance n (fun i ↦ periodicStep1D (n i))
    (fun _ _ ↦ (1 : ℝ))
    (fun i a b ↦ by
      simp only [one_mul]
      congr 1
      refine Finset.card_bij (fun dir _ ↦ !dir) (fun dir hdir ↦ ?_)
        (fun d₁ _ d₂ _ h ↦ by cases d₁ <;> cases d₂ <;> simp_all)
        (fun dir hdir ↦ ⟨!dir, ?_, Bool.not_not dir⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hdir ⊢
        cases dir with
        | true => exact (periodicStep1D_true_iff_false (n i) a b).mp hdir
        | false => exact (periodicStep1D_true_iff_false (n i) b a).mpr hdir
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hdir ⊢
        cases dir with
        | true => exact (periodicStep1D_true_iff_false (n i) b a).mp hdir
        | false => exact (periodicStep1D_true_iff_false (n i) a b).mpr hdir)
    x y
  simpa only [periodicGridWalk, Finset.prod_const_one, one_mul] using hdb

/-- **Section 3, Case (1) (Periodic Torus)**: for `0 < d` and positive side lengths `n i`, the
expected first return time to any vertex `o` of the periodic grid equals `∏ i, (n i : ℝ)`. -/
theorem expectedFirstReturnTime_periodicGridWalk {d : ℕ} (hd : 0 < d) (n : Fin d → ℕ)
    [∀ i, NeZero (n i)] (o : GridBox n) :
    expectedFirstReturnTime (periodicGridWalk n) o = ∏ i : Fin d, (n i : ℝ) := by
  have hU := coordStepMatrix_mem_rowStochastic hd n (fun i ↦ periodicStep1D (n i))
  have hρ : Matrix.perronRoot (waitingRoomQ (periodicGridWalk n) o) < 1 :=
    (perronRoot_waitingRoomQ_lt_one hU o fun x _ ↦
      reflTransGen_coordStepMatrix_of_coord_reach hd n (fun i ↦ periodicStep1D (n i))
        (fun i a b ↦ periodicStep1D_reach (n i) a b) x o).1
  rw [periodicGridWalk,
    expectedFirstReturnTime_eq_card_of_transpose_eq hU (periodicGridWalk_transpose n) hρ]
  simp [Fintype.card_pi]

end PeriodicGrid

/-! ### 3. Case (2): Stay-Still (Absorbing-Wall) Bounded Grid -/

section StayStillGrid

/-- One-dimensional stay-still step: moves by `±1` inside `{0, ..., m - 1}` and stays in place
when attempting to cross `0` or `m - 1`. -/
def stayStillStep1D (m : ℕ) (k : Fin m) (dir : Bool) : Fin m :=
  match dir with
  | true => if h : k.1 + 1 < m then ⟨k.1 + 1, h⟩ else k
  | false => if h : 0 < k.1 then ⟨k.1 - 1, by omega⟩ else k

/-- Transition matrix of the uniform random walk on `GridBox n` with stay-still boundary walls. -/
noncomputable def stayStillGridWalk {d : ℕ} (n : Fin d → ℕ) :
    Matrix (GridBox n) (GridBox n) ℝ :=
  coordStepMatrix n fun i ↦ stayStillStep1D (n i)

private lemma stayStillStep1D_true_iff_false (m : ℕ) {a b : Fin m} (hab : a ≠ b) :
    stayStillStep1D m a true = b ↔ stayStillStep1D m b false = a := by
  simp only [stayStillStep1D]
  split_ifs with ha hb
  · simp only [Fin.ext_iff]
    constructor <;> intro h <;> omega
  · simp only [Fin.ext_iff]
    constructor
    · intro h; omega
    · intro h; exfalso; exact hab (Fin.ext h.symm)
  · simp only [Fin.ext_iff]
    constructor
    · intro h; exfalso; exact hab (Fin.ext h)
    · intro h; omega
  · constructor
    · intro h; exfalso; exact hab h
    · intro h; exfalso; exact hab h.symm

private lemma stayStillStep1D_reach (m : ℕ) (a b : Fin m) :
    Relation.ReflTransGen (fun u v : Fin m ↦ ∃ dir : Bool, stayStillStep1D m u dir = v) a b := by
  by_cases hle : a.1 ≤ b.1
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction t generalizing b with
    | zero =>
      have hab : a = b := Fin.ext (by omega)
      subst hab
      exact Relation.ReflTransGen.refl
    | succ t ih =>
      let b' : Fin m := ⟨a.1 + t, by omega⟩
      refine Relation.ReflTransGen.tail (ih b' rfl) ⟨true, ?_⟩
      apply Fin.ext
      have hb'_lt : b'.1 + 1 < m := by dsimp only [b']; omega
      simp only [stayStillStep1D, hb'_lt, ↓reduceDIte]
      dsimp only [b']
      omega
  · have hlt : b.1 < a.1 := Nat.lt_of_not_le hle
    have hb_lt := b.2
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlt)
    clear hle hlt
    induction t generalizing a with
    | zero =>
      have hab : a = b := Fin.ext (by omega)
      subst hab
      exact Relation.ReflTransGen.refl
    | succ t ih =>
      have ha_lt := a.2
      let a' : Fin m := ⟨b.1 + t, by omega⟩
      refine Relation.ReflTransGen.head ⟨false, ?_⟩ (ih a' rfl)
      apply Fin.ext
      have ha_pos : 0 < a.1 := by omega
      simp only [stayStillStep1D, ha_pos, ↓reduceDIte]
      dsimp only [a']
      omega

/-- Symmetry (`Uᵀ = U`) of `stayStillGridWalk n`. -/
theorem stayStillGridWalk_transpose {d : ℕ} (n : Fin d → ℕ) :
    (stayStillGridWalk n)ᵀ = stayStillGridWalk n := by
  ext y x
  rw [Matrix.transpose_apply]
  have hdb := coordStepMatrix_detailedBalance n (fun i ↦ stayStillStep1D (n i))
    (fun _ _ ↦ (1 : ℝ))
    (fun i a b ↦ by
      by_cases hab : a = b
      · subst hab; rfl
      · simp only [one_mul]
        congr 1
        refine Finset.card_bij (fun dir _ ↦ !dir) (fun dir hdir ↦ ?_)
          (fun d₁ _ d₂ _ h ↦ by cases d₁ <;> cases d₂ <;> simp_all)
          (fun dir hdir ↦ ⟨!dir, ?_, Bool.not_not dir⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hdir ⊢
          cases dir with
          | true => exact (stayStillStep1D_true_iff_false (n i) hab).mp hdir
          | false => exact (stayStillStep1D_true_iff_false (n i) (Ne.symm hab)).mpr hdir
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hdir ⊢
          cases dir with
          | true => exact (stayStillStep1D_true_iff_false (n i) (Ne.symm hab)).mp hdir
          | false => exact (stayStillStep1D_true_iff_false (n i) hab).mpr hdir)
    x y
  simpa only [stayStillGridWalk, Finset.prod_const_one, one_mul] using hdb

/-- **Section 3, Case (2) (Stay-Still Wall, repaired)**: for `0 < d`, `stayStillGridWalk n` is
symmetric and doubly stochastic, so the expected first return time equals `∏ i, (n i : ℝ)` at
**every** vertex `o` (including boundary and corner points; cf. `README.md#formalization-notes`). -/
theorem expectedFirstReturnTime_stayStillGridWalk {d : ℕ} (hd : 0 < d) (n : Fin d → ℕ)
    (o : GridBox n) :
    expectedFirstReturnTime (stayStillGridWalk n) o = ∏ i : Fin d, (n i : ℝ) := by
  have hU := coordStepMatrix_mem_rowStochastic hd n (fun i ↦ stayStillStep1D (n i))
  have hρ : Matrix.perronRoot (waitingRoomQ (stayStillGridWalk n) o) < 1 :=
    (perronRoot_waitingRoomQ_lt_one hU o fun x _ ↦
      reflTransGen_coordStepMatrix_of_coord_reach hd n (fun i ↦ stayStillStep1D (n i))
        (fun i a b ↦ stayStillStep1D_reach (n i) a b) x o).1
  rw [stayStillGridWalk,
    expectedFirstReturnTime_eq_card_of_transpose_eq hU (stayStillGridWalk_transpose n) hρ]
  simp [Fintype.card_pi]

end StayStillGrid

/-! ### 4. Case (3): Reflecting Bounded Grid -/

section ReflectingGrid

/-- One-dimensional reflecting step on `{0, ..., m - 1}` (`2 ≤ m`): moves by `±1` in the
interior and bounces one unit inward (`0 → 1` and `m - 1 → m - 2`) at the boundary. -/
def reflectStep1D (m : ℕ) (hm : 2 ≤ m) (k : Fin m) (dir : Bool) : Fin m :=
  match dir with
  | true => if h : k.1 + 1 < m then ⟨k.1 + 1, h⟩ else ⟨k.1 - 1, by omega⟩
  | false => if h : 0 < k.1 then ⟨k.1 - 1, by omega⟩ else ⟨1, by omega⟩

/-- One-dimensional stationary weight `1/2` at endpoints `{0, m - 1}` and `1` at interior sites. -/
noncomputable def reflectWeight1D (m : ℕ) (k : Fin m) : ℝ :=
  if k.1 = 0 ∨ k.1 + 1 = m then 1 / 2 else 1

/-- Number of boundary coordinates `i` where `x i ∈ {0, n i - 1}`. -/
def boundaryCoordCount {d : ℕ} (n : Fin d → ℕ) (x : GridBox n) : ℕ :=
  (Finset.univ.filter fun i : Fin d ↦ (x i).1 = 0 ∨ (x i).1 + 1 = n i).card

/-- Product stationary weight `(1 / 2) ^ boundaryCoordCount n x` for the reflecting walk. -/
noncomputable def reflectWeight {d : ℕ} (n : Fin d → ℕ) (x : GridBox n) : ℝ :=
  ∏ i : Fin d, reflectWeight1D (n i) (x i)

/-- Transition matrix of the uniform random walk on `GridBox n` (`∀ i, 2 ≤ n i`) with reflecting
boundaries. -/
noncomputable def reflectingGridWalk {d : ℕ} (n : Fin d → ℕ) (hn : ∀ i : Fin d, 2 ≤ n i) :
    Matrix (GridBox n) (GridBox n) ℝ :=
  coordStepMatrix n fun i ↦ reflectStep1D (n i) (hn i)

private lemma filter_bool_card_real (p : Bool → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℝ) =
      (if p true then (1 : ℝ) else 0) + (if p false then 1 else 0) := by
  have huniv : (Finset.univ : Finset Bool) = {true, false} := rfl
  rw [huniv, Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> norm_num

private lemma reflectStep1D_flux (m : ℕ) (hm : 2 ≤ m) (a b : Fin m) :
    reflectWeight1D m a *
        ((Finset.univ.filter fun dir : Bool ↦ reflectStep1D m hm a dir = b).card : ℝ) =
      if (a.1 + 1 = b.1) ∨ (b.1 + 1 = a.1) then 1 else 0 := by
  classical
  rw [filter_bool_card_real]
  have ha := a.2
  have hb := b.2
  by_cases ha0 : a.1 = 0
  · by_cases hb1 : b.1 = 1
    · simp only [reflectWeight1D, reflectStep1D, Fin.ext_iff]
      split_ifs <;> dsimp only at * <;> norm_num <;> omega
    · simp only [reflectWeight1D, reflectStep1D, Fin.ext_iff]
      split_ifs <;> dsimp only at * <;> norm_num <;> omega
  · by_cases ham : a.1 + 1 = m
    · by_cases hb2 : b.1 + 2 = m
      · simp only [reflectWeight1D, reflectStep1D, Fin.ext_iff]
        split_ifs <;> dsimp only at * <;> norm_num <;> omega
      · simp only [reflectWeight1D, reflectStep1D, Fin.ext_iff]
        split_ifs <;> dsimp only at * <;> norm_num <;> omega
    · by_cases hbp : b.1 = a.1 + 1
      · simp only [reflectWeight1D, reflectStep1D, Fin.ext_iff]
        split_ifs <;> dsimp only at * <;> norm_num <;> omega
      · by_cases hbm : b.1 + 1 = a.1
        · simp only [reflectWeight1D, reflectStep1D, Fin.ext_iff]
          split_ifs <;> dsimp only at * <;> norm_num <;> omega
        · simp only [reflectWeight1D, reflectStep1D, Fin.ext_iff]
          split_ifs <;> dsimp only at * <;> norm_num <;> omega

private lemma reflectStep1D_detailedBalance (m : ℕ) (hm : 2 ≤ m) (a b : Fin m) :
    reflectWeight1D m a *
        ((Finset.univ.filter fun dir : Bool ↦ reflectStep1D m hm a dir = b).card : ℝ) =
      reflectWeight1D m b *
        ((Finset.univ.filter fun dir : Bool ↦ reflectStep1D m hm b dir = a).card : ℝ) := by
  rw [reflectStep1D_flux, reflectStep1D_flux]
  simp only [or_comm]

private lemma sum_reflectWeight1D (m : ℕ) (hm : 2 ≤ m) :
    ∑ k : Fin m, reflectWeight1D m k = (m : ℝ) - 1 := by
  classical
  let s0 : Finset (Fin m) := Finset.univ.erase ⟨0, by omega⟩
  have hzero : (⟨0, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  have hlast : (⟨m - 1, by omega⟩ : Fin m) ∈ s0 := by
    rw [Finset.mem_erase]
    exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hzero, ← Finset.add_sum_erase s0 _ hlast]
  have hw0 : reflectWeight1D m ⟨0, by omega⟩ = 1 / 2 := by simp [reflectWeight1D]
  have hwlast : reflectWeight1D m ⟨m - 1, by omega⟩ = 1 / 2 := by
    simp [reflectWeight1D, show m - 1 + 1 = m by omega]
  have hmid : (∑ k ∈ s0.erase ⟨m - 1, by omega⟩, reflectWeight1D m k) = ((m - 2 : ℕ) : ℝ) := by
    have hconst : ∀ k ∈ s0.erase ⟨m - 1, by omega⟩, reflectWeight1D m k = 1 := by
      intro k hk
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      have hk_last : k.1 ≠ m - 1 := fun h ↦ hk.1 (Fin.ext h)
      have hk_zero : k.1 ≠ 0 := fun h ↦ hk.2.1 (Fin.ext h)
      have hk_lt := k.2
      simp [reflectWeight1D, show ¬ (k.1 = 0 ∨ k.1 + 1 = m) by omega]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (s0.erase ⟨m - 1, by omega⟩).card = m - 2 := by
      rw [Finset.card_erase_of_mem hlast, Finset.card_erase_of_mem hzero, Finset.card_fin]
      omega
    rw [hcard]
  rw [hw0, hwlast, hmid, Nat.cast_sub hm]
  push_cast
  ring

private lemma reflectWeight_eq_pow {d : ℕ} (n : Fin d → ℕ) (x : GridBox n) :
    reflectWeight n x = (1 / 2 : ℝ) ^ boundaryCoordCount n x := by
  classical
  let B : Finset (Fin d) :=
    Finset.univ.filter fun i : Fin d ↦ (x i).1 = 0 ∨ (x i).1 + 1 = n i
  have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin d))
    (fun i : Fin d ↦ (x i).1 = 0 ∨ (x i).1 + 1 = n i)
    (fun i : Fin d ↦ reflectWeight1D (n i) (x i))
  have hB : (∏ i ∈ B, reflectWeight1D (n i) (x i)) = (1 / 2 : ℝ) ^ B.card := by
    have hconst : ∀ i ∈ B, reflectWeight1D (n i) (x i) = 1 / 2 := fun i hi ↦ by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [reflectWeight1D, hi]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  have hBc :
      (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ ((x i).1 = 0 ∨ (x i).1 + 1 = n i)),
        reflectWeight1D (n i) (x i)) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [reflectWeight1D, hi]
  rw [reflectWeight, ← hsplit, hB, hBc, mul_one]
  rfl

private lemma reflectStep1D_reach (m : ℕ) (hm : 2 ≤ m) (a b : Fin m) :
    Relation.ReflTransGen (fun u v : Fin m ↦ ∃ dir : Bool, reflectStep1D m hm u dir = v) a b := by
  let z0 : Fin m := ⟨0, by omega⟩
  have hto0 :
      ∀ (t : ℕ) (ht : t < m),
        Relation.ReflTransGen (fun u v : Fin m ↦ ∃ dir : Bool, reflectStep1D m hm u dir = v)
          ⟨t, ht⟩ z0 := by
    intro t
    induction t with
    | zero =>
      intro _
      exact Relation.ReflTransGen.refl
    | succ t ih =>
      intro ht
      refine Relation.ReflTransGen.head ⟨false, ?_⟩ (ih (by omega))
      apply Fin.ext
      simp [reflectStep1D]
  have hfrom0 :
      ∀ (t : ℕ) (ht : t < m),
        Relation.ReflTransGen (fun u v : Fin m ↦ ∃ dir : Bool, reflectStep1D m hm u dir = v)
          z0 ⟨t, ht⟩ := by
    intro t
    induction t with
    | zero =>
      intro _
      exact Relation.ReflTransGen.refl
    | succ t ih =>
      intro ht
      refine Relation.ReflTransGen.tail (ih (by omega)) ⟨true, ?_⟩
      apply Fin.ext
      simp [reflectStep1D, ht]
  exact Relation.ReflTransGen.trans (hto0 a.1 a.2) (hfrom0 b.1 b.2)

/-- **Section 3, Case (3) (Reflecting Boundary, arbitrary dimension `d`)**: for `0 < d` and
`∀ i, 2 ≤ n i`, the expected first return time to `o` on `reflectingGridWalk n hn` equals
`(2 : ℝ) ^ boundaryCoordCount n o * ∏ i : Fin d, ((n i : ℝ) - 1)`. -/
theorem expectedFirstReturnTime_reflectingGridWalk {d : ℕ} (hd : 0 < d) (n : Fin d → ℕ)
    (hn : ∀ i : Fin d, 2 ≤ n i) (o : GridBox n) :
    expectedFirstReturnTime (reflectingGridWalk n hn) o =
      (2 : ℝ) ^ boundaryCoordCount n o * ∏ i : Fin d, ((n i : ℝ) - 1) := by
  have hU := coordStepMatrix_mem_rowStochastic hd n (fun i ↦ reflectStep1D (n i) (hn i))
  have hρ : Matrix.perronRoot (waitingRoomQ (reflectingGridWalk n hn) o) < 1 :=
    (perronRoot_waitingRoomQ_lt_one hU o fun x _ ↦
      reflTransGen_coordStepMatrix_of_coord_reach hd n (fun i ↦ reflectStep1D (n i) (hn i))
        (fun i a b ↦ reflectStep1D_reach (n i) (hn i) a b) x o).1
  have hinv : reflectWeight n ᵥ* reflectingGridWalk n hn = reflectWeight n :=
    productWeight_vecMul_coordStepMatrix hd n (fun i ↦ reflectStep1D (n i) (hn i))
      (fun i ↦ reflectWeight1D (n i)) (fun i a b ↦ reflectStep1D_detailedBalance (n i) (hn i) a b)
  have hwo : reflectWeight n o ≠ 0 := by
    rw [reflectWeight_eq_pow]
    positivity
  rw [reflectingGridWalk, expectedFirstReturnTime_eq_sum_div_of_vecMul_eq hU hρ hinv hwo]
  have hsum : ∑ x : GridBox n, reflectWeight n x = ∏ i : Fin d, ((n i : ℝ) - 1) := by
    simp_rw [reflectWeight]
    rw [← Fintype.prod_sum]
    exact Finset.prod_congr rfl fun i _ ↦ sum_reflectWeight1D (n i) (hn i)
  rw [hsum, reflectWeight_eq_pow, one_div, inv_pow, div_inv_eq_mul, mul_comm]

/-- **2D Reflecting Grid — Interior Point** (`boundaryCoordCount n o = 0`):
`E = (n 0 - 1) * (n 1 - 1)`. -/
theorem expectedFirstReturnTime_reflectingGridWalk_two_interior (n : Fin 2 → ℕ)
    (hn : ∀ i : Fin 2, 2 ≤ n i) (o : GridBox n)
    (hint : ∀ i : Fin 2, (o i).1 ≠ 0 ∧ (o i).1 + 1 ≠ n i) :
    expectedFirstReturnTime (reflectingGridWalk n hn) o =
      ((n 0 : ℝ) - 1) * ((n 1 : ℝ) - 1) := by
  rw [expectedFirstReturnTime_reflectingGridWalk (by omega) n hn o]
  have hcnt : boundaryCoordCount n o = 0 := by
    rw [boundaryCoordCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    rcases h with h0 | h1
    · exact (hint i).1 h0
    · exact (hint i).2 h1
  rw [hcnt, Fin.prod_univ_two]
  ring

/-- **2D Reflecting Grid — Edge Point** (`boundaryCoordCount n o = 1`):
`E = 2 * ((n 0 - 1) * (n 1 - 1))`. -/
theorem expectedFirstReturnTime_reflectingGridWalk_two_edge (n : Fin 2 → ℕ)
    (hn : ∀ i : Fin 2, 2 ≤ n i) (o : GridBox n)
    (hedge : boundaryCoordCount n o = 1) :
    expectedFirstReturnTime (reflectingGridWalk n hn) o =
      2 * (((n 0 : ℝ) - 1) * ((n 1 : ℝ) - 1)) := by
  rw [expectedFirstReturnTime_reflectingGridWalk (by omega) n hn o, hedge, Fin.prod_univ_two]
  ring

/-- **2D Reflecting Grid — Corner Point** (`boundaryCoordCount n o = 2`):
`E = 4 * ((n 0 - 1) * (n 1 - 1))`. -/
theorem expectedFirstReturnTime_reflectingGridWalk_two_corner (n : Fin 2 → ℕ)
    (hn : ∀ i : Fin 2, 2 ≤ n i) (o : GridBox n)
    (hcor : ∀ i : Fin 2, (o i).1 = 0 ∨ (o i).1 + 1 = n i) :
    expectedFirstReturnTime (reflectingGridWalk n hn) o =
      4 * (((n 0 : ℝ) - 1) * ((n 1 : ℝ) - 1)) := by
  rw [expectedFirstReturnTime_reflectingGridWalk (by omega) n hn o]
  have hcnt : boundaryCoordCount n o = 2 := by
    have huniv :
        (Finset.univ.filter fun i : Fin 2 ↦ (o i).1 = 0 ∨ (o i).1 + 1 = n i) = Finset.univ := by
      ext i
      simp [hcor i]
    rw [boundaryCoordCount, huniv, Finset.card_univ, Fintype.card_fin]
  rw [hcnt, Fin.prod_univ_two]
  norm_num

end ReflectingGrid

end Papers.arxiv_2505_00641
