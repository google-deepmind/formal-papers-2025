module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Komoto, Kenta Kasai, "Explicit
   Construction of Quantum Quasi-Cyclic Low-Density Parity-Check Codes with Column Weight 2 and
   Girth 12", arXiv:2501.13444 (v2), https://arxiv.org/abs/2501.13444v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13444.Defs
public import Papers.arxiv_2501_13444.QuantumOrthogonal
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Spatially Coupled QC-LDPC Codes, Equivalence, and Girth 12

This module establishes the CSS orthogonality, Tanner-graph equivalence, cycle exclusions,
adjacent-section 8-cycle impossibility, `P = P₁` counterexample, and sharp girth-12 theorems
for `(scHX m P n_c, scHZ m P n_c)` from `arXiv:2501.13444v2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_13444.scHX_mul_scHZ_transpose`, `isCSSPair_sc`, `scCSSCode`: CSS
  orthogonality `scHX * scHZᵀ = 0` and bundled `TauCeti.CSSCode`.
* `Papers.arxiv_2501_13444.scRowRevPerm`, `scColSwapPerm`, `scRowPermMatrix`, `scColPermMatrix`,
  `scHX_submatrix_eq_scHZ`, `scHX_tannerGraph_iso_scHZ`: involutive intertwining permutations,
  Tanner-graph isomorphism `≃g`, and equality of `.girth` and `.egirth`.
* `Papers.arxiv_2501_13444.no_adjacentSection8Cycle_scHX`: unconditional absence of
  adjacent-section 8-cycles in `scHX` for `3 ≤ m` and `P ≥ P₁`.
* `Papers.arxiv_2501_13444.exists_eightCycle_scHX_counterexample`,
  `scHX_counterexample_girth_le_eight`, `scHX_counterexample_girth_ne_twelve`: simple 8-cycle in
  `(scHX 3 4160 2).tannerGraph` at `P = P₁ = 4160`.
* `Papers.arxiv_2501_13444.scHX_tannerGraph_girth_eq_twelve`, `scHZ_tannerGraph_girth_eq_twelve`,
  `scHX_girth_eq_twelve_of_two_pow_le`, `scHX_girth_eq_twelve_of_odd`: repaired girth-12 theorems.

## Source correspondence

* `IEEE-conference-template-062824.tex:1431`: CSS orthogonality of `(H_X, H_Z)`.
* `IEEE-conference-template-062824.tex:1447-1452`, `appendix.tex:205-224`: `scRowRevPerm`,
  `scColSwapPerm`, `scHX_tannerGraph_iso_scHZ`.
* `appendix.tex:231-272`:
  `no_adjacentSection8Cycle_scHX`.
* `IEEE-conference-template-062824.tex:1506-1509`:
  counterexample at `m = 3, n_c = 2, P = 4160` and repaired girth-12 theorems.
-/

public section

namespace Papers.arxiv_2501_13444

open Finset Matrix SimpleGraph TauCeti

/-! ### 1. Cyclic Index Helpers and CSS Orthogonality -/

section CyclicHelpers

private theorem natCast_cyclicSub {m : ℕ} (l : Fin m) (j : ℕ) :
    ((cyclicSub l j).1 : ZMod m) = (l.1 : ZMod m) - (j : ZMod m) := by
  have hjle : j % m ≤ l.1 + m := le_trans (Nat.mod_lt j l.pos).le (Nat.le_add_left _ _)
  rw [val_cyclicSub, ZMod.natCast_mod, Nat.cast_sub hjle, Nat.cast_add, ZMod.natCast_self,
    add_zero, ZMod.natCast_mod]

private theorem natCast_cyclicNegAdd {m : ℕ} (j : ℕ) (l : Fin m) :
    ((cyclicNegAdd j l).1 : ZMod m) = (j : ZMod m) - (l.1 : ZMod m) := by
  have hle : l.1 ≤ j % m + m := le_trans l.2.le (Nat.le_add_left _ _)
  rw [val_cyclicNegAdd, ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self,
    add_zero, ZMod.natCast_mod]

private theorem fin_eq_of_natCast_eq {m : ℕ} {a b : Fin m}
    (h : (a.1 : ZMod m) = (b.1 : ZMod m)) : a = b := by
  have hmod := (ZMod.natCast_eq_natCast_iff' a.1 b.1 m).mp h
  rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at hmod; exact Fin.ext hmod

private theorem cyclicNegAdd_involutive {m : ℕ} (j : ℕ) :
    Function.Involutive (cyclicNegAdd j : Fin m → Fin m) := fun l ↦
  fin_eq_of_natCast_eq (by rw [natCast_cyclicNegAdd, natCast_cyclicNegAdd]; ring)

private theorem cyclicPred_cyclicNegAdd_one {m : ℕ} (l : Fin m) :
    cyclicPred (cyclicNegAdd 1 l) = cyclicNegAdd 0 l := by
  apply fin_eq_of_natCast_eq
  rw [← cyclicSub_one, natCast_cyclicSub, natCast_cyclicNegAdd, natCast_cyclicNegAdd]
  norm_num

end CyclicHelpers

section CSSOrthogonality

private theorem scSectionHX_mul_scSectionHZ_transpose (m P i_c : ℕ) [NeZero P] :
    scSectionHX m P i_c * (scSectionHZ m P i_c)ᵀ = 0 := by
  rw [scSectionHX_def, scSectionHZ_def, scSectionXArray_def, scSectionZArray_def]
  exact hagiwaraImai_mul_transpose_eq_zero 2 m P (scLeftShifts m P i_c) (scRightShifts m P i_c)

/-- The spatially coupled parity-check matrices `(scHX m P n_c, scHZ m P n_c)` satisfy the CSS
commutativity identity `scHX * scHZᵀ = 0`. -/
theorem scHX_mul_scHZ_transpose (m P n_c : ℕ) [NeZero P] :
    scHX m P n_c * (scHZ m P n_c)ᵀ = 0 := by
  ext ⟨rX, yX⟩ ⟨rZ, yZ⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i_c _ ↦ ?_
  have hsec (jX jZ : Fin 2) :
      (∑ c : (Fin m ⊕ Fin m) × ZMod P,
        scSectionHX m P i_c.1 (jX, yX) c * scSectionHZ m P i_c.1 (jZ, yZ) c) = 0 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using
      congrArg (fun M ↦ M (jX, yX) (jZ, yZ)) (scSectionHX_mul_scSectionHZ_transpose m P i_c.1)
  have hneX : i_c.1 + 1 ≠ i_c.1 := by omega
  have hneZ : n_c - i_c.1 ≠ n_c - 1 - i_c.1 := by have := i_c.2; omega
  by_cases hx0 : rX.1 = i_c.1 <;> by_cases hz0 : rZ.1 = n_c - 1 - i_c.1
  · simpa [scHX_apply, scHZ_apply, hx0, hz0] using hsec 0 0
  · by_cases hz1 : rZ.1 = n_c - i_c.1
    · simpa [scHX_apply, scHZ_apply, hx0, hz1, hneZ] using hsec 0 1
    · simp [scHX_apply, scHZ_apply, hx0, hz0, hz1]
  · by_cases hx1 : rX.1 = i_c.1 + 1
    · simpa [scHX_apply, scHZ_apply, hx1, hneX, hz0] using hsec 1 0
    · simp [scHX_apply, hx0, hx1]
  · by_cases hx1 : rX.1 = i_c.1 + 1 <;> by_cases hz1 : rZ.1 = n_c - i_c.1
    · simpa [scHX_apply, scHZ_apply, hx1, hneX, hz1, hneZ] using hsec 1 1
    all_goals simp [scHX_apply, scHZ_apply, *]

/-- The spatially coupled parity-check pair `(scHX m P n_c, scHZ m P n_c)` is a valid CSS pair
(`TauCeti.IsCSSPair`). -/
theorem isCSSPair_sc (m P n_c : ℕ) [NeZero P] :
    IsCSSPair (scHX m P n_c) (scHZ m P n_c) := by
  rw [isCSSPair_def]; exact scHX_mul_scHZ_transpose m P n_c

/-- Bundled CSS quantum error-correcting code associated with the spatially coupled parity-check
pair `(scHX m P n_c, scHZ m P n_c)`. -/
def scCSSCode (m P n_c : ℕ) [NeZero P] :
    CSSCode (ZMod 2) (Fin n_c × (Fin m ⊕ Fin m) × ZMod P)
      (Fin (n_c + 1) × ZMod P) (Fin (n_c + 1) × ZMod P) where
  checkX := scHX m P n_c
  checkZ := scHZ m P n_c
  comm := scHX_mul_scHZ_transpose m P n_c

@[simp]
theorem scCSSCode_checkX (m P n_c : ℕ) [NeZero P] :
    (scCSSCode m P n_c).checkX = scHX m P n_c := by rfl

@[simp]
theorem scCSSCode_checkZ (m P n_c : ℕ) [NeZero P] :
    (scCSSCode m P n_c).checkZ = scHZ m P n_c := by rfl

end CSSOrthogonality

/-! ### 2. Graph Isomorphism Between `scHX` and `scHZ` -/

section SpatialCouplingEquiv

/-- Involutive row-reversal permutation on `Fin (n_c + 1) × ZMod P`, sending `(r, y)` to
`(Fin.rev r, -y - 1)` (corresponding to `x ↦ -x + (n_c + 1)P - 1`). -/
def scRowRevPerm (n_c P : ℕ) : Equiv.Perm (Fin (n_c + 1) × ZMod P) where
  toFun p := (Fin.rev p.1, -p.2 - 1)
  invFun p := (Fin.rev p.1, -p.2 - 1)
  left_inv p := by ext <;> simp [Fin.rev_rev]
  right_inv p := by ext <;> simp [Fin.rev_rev]

@[simp]
theorem scRowRevPerm_apply (n_c P : ℕ) (r : Fin (n_c + 1)) (y : ZMod P) :
    scRowRevPerm n_c P (r, y) = (Fin.rev r, -y - 1) := by rfl

@[simp]
theorem scRowRevPerm_symm (n_c P : ℕ) : (scRowRevPerm n_c P).symm = scRowRevPerm n_c P := by rfl

theorem scRowRevPerm_involutive (n_c P : ℕ) : Function.Involutive (scRowRevPerm n_c P) := by
  intro ⟨r, y⟩; ext <;> simp [Fin.rev_rev]

/-- Block-diagonal involutive column permutation on `Fin n_c × (Fin m ⊕ Fin m) × ZMod P`,
swapping left and right sub-blocks within each section `i_c` and reversing lifts. -/
def scColSwapPerm (m P n_c : ℕ) :
    Equiv.Perm (Fin n_c × (Fin m ⊕ Fin m) × ZMod P) where
  toFun
    | (i_c, .inl l, x) => (i_c, .inr (cyclicNegAdd 1 l), -x - 1)
    | (i_c, .inr l, x) => (i_c, .inl (cyclicNegAdd 1 l), -x - 1)
  invFun
    | (i_c, .inl l, x) => (i_c, .inr (cyclicNegAdd 1 l), -x - 1)
    | (i_c, .inr l, x) => (i_c, .inl (cyclicNegAdd 1 l), -x - 1)
  left_inv c := by rcases c with ⟨i_c, l | l, x⟩ <;> simp [cyclicNegAdd_involutive 1 l]
  right_inv c := by rcases c with ⟨i_c, l | l, x⟩ <;> simp [cyclicNegAdd_involutive 1 l]

@[simp]
theorem scColSwapPerm_inl (m P n_c : ℕ) (i_c : Fin n_c) (l : Fin m) (x : ZMod P) :
    scColSwapPerm m P n_c (i_c, .inl l, x) = (i_c, .inr (cyclicNegAdd 1 l), -x - 1) := by rfl

@[simp]
theorem scColSwapPerm_inr (m P n_c : ℕ) (i_c : Fin n_c) (l : Fin m) (x : ZMod P) :
    scColSwapPerm m P n_c (i_c, .inr l, x) = (i_c, .inl (cyclicNegAdd 1 l), -x - 1) := by rfl

@[simp]
theorem scColSwapPerm_symm (m P n_c : ℕ) :
    (scColSwapPerm m P n_c).symm = scColSwapPerm m P n_c := by rfl

theorem scColSwapPerm_involutive (m P n_c : ℕ) :
    Function.Involutive (scColSwapPerm m P n_c) := by
  intro ⟨i_c, c, x⟩; rcases c with l | l <;> simp [cyclicNegAdd_involutive 1 l]

private theorem scSectionHX_intertwine_scSectionHZ (m P i_c : ℕ) (j : Fin 2)
    (y : ZMod P) (col : Fin m ⊕ Fin m) (x : ZMod P) :
    scSectionHX m P i_c (j, -y - 1)
      (Sum.elim (fun l ↦ Sum.inr (cyclicNegAdd 1 l))
        (fun l ↦ Sum.inl (cyclicNegAdd 1 l)) col, -x - 1) =
      scSectionHZ m P i_c (⟨1 - j.1, by omega⟩, y) (col, x) := by
  have hiff (a : ZMod P) : (-y - 1 = -x - 1 + a) ↔ (y = x + -a) :=
    ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  simp only [scSectionHX_apply, scSectionHZ_apply, scSectionXArray_def, scSectionZArray_def]
  fin_cases j <;> rcases col with l | l <;>
    simp only [Sum.elim_inl, Sum.elim_inr, hagiwaraImaiXArray_inl, hagiwaraImaiXArray_inr,
      hagiwaraImaiZArray_inl, hagiwaraImaiZArray_inr, cpmPerm_apply, cyclicSub_zero,
      cyclicSub_one, cyclicPred_cyclicNegAdd_one] <;>
    exact ite_congr (propext (hiff _)) (fun _ ↦ rfl) (fun _ ↦ rfl)

private theorem scColSwapPerm_apply (m P n_c : ℕ) (i_c : Fin n_c)
    (col : Fin m ⊕ Fin m) (x : ZMod P) :
    scColSwapPerm m P n_c (i_c, col, x) =
      (i_c, Sum.elim (fun l ↦ Sum.inr (cyclicNegAdd 1 l))
        (fun l ↦ Sum.inl (cyclicNegAdd 1 l)) col, -x - 1) := by
  cases col <;> rfl

/-- Applying `scRowRevPerm` on rows and `scColSwapPerm` on columns maps `scHX m P n_c`
directly to `scHZ m P n_c`. -/
theorem scHX_submatrix_eq_scHZ (m P n_c : ℕ) :
    (scHX m P n_c).submatrix (scRowRevPerm n_c P) (scColSwapPerm m P n_c) = scHZ m P n_c := by
  ext ⟨r, y⟩ ⟨i_c, col, x⟩
  simp only [Matrix.submatrix_apply, scRowRevPerm_apply, scColSwapPerm_apply, scHX_apply,
    scHZ_apply]
  have hrev : (Fin.rev r).1 = n_c + 1 - (r.1 + 1) := Fin.val_rev r
  have hrle : r.1 ≤ n_c := Nat.lt_succ_iff.mp r.2
  have hile : i_c.1 + 1 ≤ n_c := i_c.2
  have hcond0 : (Fin.rev r).1 = i_c.1 ↔ r.1 = n_c - i_c.1 := by rw [hrev]; omega
  have hcond1 : (Fin.rev r).1 = i_c.1 + 1 ↔ r.1 = n_c - 1 - i_c.1 := by rw [hrev]; omega
  simp only [hcond0, hcond1]
  split_ifs
  all_goals first
    | rfl
    | omega
    | exact scSectionHX_intertwine_scSectionHZ m P i_c.1 0 y col x
    | exact scSectionHX_intertwine_scSectionHZ m P i_c.1 1 y col x

/-- Applying `scRowRevPerm` on rows and `scColSwapPerm` on columns maps `scHZ m P n_c` back
to `scHX m P n_c`. -/
theorem scHZ_submatrix_eq_scHX (m P n_c : ℕ) :
    (scHZ m P n_c).submatrix (scRowRevPerm n_c P) (scColSwapPerm m P n_c) = scHX m P n_c := by
  ext r c
  have h := congrArg (fun M ↦ M (scRowRevPerm n_c P r) (scColSwapPerm m P n_c c))
    (scHX_submatrix_eq_scHZ m P n_c)
  simpa [Matrix.submatrix_apply, scRowRevPerm_involutive n_c P r,
    scColSwapPerm_involutive m P n_c c] using h.symm

/-- Binary row permutation matrix `P'_R` intertwining `scHX` and `scHZ`. -/
def scRowPermMatrix (n_c P : ℕ) :
    Matrix (Fin (n_c + 1) × ZMod P) (Fin (n_c + 1) × ZMod P) (ZMod 2) :=
  (scRowRevPerm n_c P).permMatrix (ZMod 2)

@[simp]
theorem scRowPermMatrix_apply (n_c P : ℕ) (r r' : Fin (n_c + 1) × ZMod P) :
    scRowPermMatrix n_c P r r' = if r' = scRowRevPerm n_c P r then 1 else 0 := by
  simp only [scRowPermMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  by_cases h : r' = scRowRevPerm n_c P r
  · simp [h]
  · simp [h, Ne.symm h]

/-- Binary block-diagonal column permutation matrix `P'_C` intertwining `scHX` and `scHZ`. -/
def scColPermMatrix (m P n_c : ℕ) :
    Matrix (Fin n_c × (Fin m ⊕ Fin m) × ZMod P)
      (Fin n_c × (Fin m ⊕ Fin m) × ZMod P) (ZMod 2) :=
  (scColSwapPerm m P n_c).permMatrix (ZMod 2)

@[simp]
theorem scColPermMatrix_apply (m P n_c : ℕ)
    (c' c : Fin n_c × (Fin m ⊕ Fin m) × ZMod P) :
    scColPermMatrix m P n_c c' c = if c' = scColSwapPerm m P n_c c then 1 else 0 := by
  have heq : (scColSwapPerm m P n_c c' = c) ↔ (c' = scColSwapPerm m P n_c c) :=
    ⟨fun h ↦ by subst h; exact (scColSwapPerm_involutive m P n_c c').symm,
     fun h ↦ by subst h; exact scColSwapPerm_involutive m P n_c c⟩
  simp only [scColPermMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  by_cases h : c' = scColSwapPerm m P n_c c
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (heq.mpr h) hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd (heq.mp hp) h,
      ite_eq_right_iff.mpr fun hp ↦ absurd hp h]

private theorem scRowPermMatrix_mul_submatrix {m P n_c : ℕ} [NeZero P]
    (M : Matrix (Fin (n_c + 1) × ZMod P) (Fin n_c × (Fin m ⊕ Fin m) × ZMod P) (ZMod 2)) :
    scRowPermMatrix n_c P * M * scColPermMatrix m P n_c =
      M.submatrix (scRowRevPerm n_c P) (scColSwapPerm m P n_c) := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, scRowPermMatrix_apply, scColPermMatrix_apply]
  rw [Finset.sum_eq_single (scColSwapPerm m P n_c c)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (scRowRevPerm n_c P r)]
    · simp
    · exact fun r' _ hr' ↦ by simp [hr']
    · exact fun hr ↦ absurd (Finset.mem_univ _) hr
  · exact fun c' _ hc' ↦ by simp [hc']
  · exact fun hc ↦ absurd (Finset.mem_univ _) hc

/-- Matrix-multiplication intertwining identity `P'_R * H_X * P'_C = H_Z`. -/
theorem scRowPermMatrix_mul_scHX_mul_scColPermMatrix (m P n_c : ℕ) [NeZero P] :
    scRowPermMatrix n_c P * scHX m P n_c * scColPermMatrix m P n_c = scHZ m P n_c := by
  rw [scRowPermMatrix_mul_submatrix, scHX_submatrix_eq_scHZ]

/-- Matrix-multiplication intertwining identity `P'_R * H_Z * P'_C = H_X`. -/
theorem scRowPermMatrix_mul_scHZ_mul_scColPermMatrix (m P n_c : ℕ) [NeZero P] :
    scRowPermMatrix n_c P * scHZ m P n_c * scColPermMatrix m P n_c = scHX m P n_c := by
  rw [scRowPermMatrix_mul_submatrix, scHZ_submatrix_eq_scHX]

/-- Explicit Tanner-graph isomorphism `(scHX m P n_c).tannerGraph ≃g (scHZ m P n_c).tannerGraph`.
-/
def scHX_tannerGraph_iso_scHZ (m P n_c : ℕ) :
    (scHX m P n_c).tannerGraph ≃g (scHZ m P n_c).tannerGraph where
  toEquiv := Equiv.sumCongr (scColSwapPerm m P n_c) (scRowRevPerm n_c P)
  map_rel_iff' := by
    rintro (v₁ | c₁) (v₂ | c₂)
    · simp [Matrix.tannerGraph_adj_inl_inl]
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Matrix.tannerGraph_adj_inl_inr]
      have h := congrArg (fun M ↦ M c₂ v₁) (scHZ_submatrix_eq_scHX m P n_c)
      simp only [Matrix.submatrix_apply] at h; rw [h]
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, Matrix.tannerGraph_adj_inr_inl]
      have h := congrArg (fun M ↦ M c₁ v₂) (scHZ_submatrix_eq_scHX m P n_c)
      simp only [Matrix.submatrix_apply] at h; rw [h]
    · simp [Matrix.tannerGraph_adj_inr_inr]

/-- Extended girths of `(scHX m P n_c).tannerGraph` and `(scHZ m P n_c).tannerGraph` coincide.
-/
theorem scHX_tannerGraph_egirth_eq_scHZ (m P n_c : ℕ) :
    (scHX m P n_c).tannerGraph.egirth = (scHZ m P n_c).tannerGraph.egirth :=
  (scHX_tannerGraph_iso_scHZ m P n_c).egirth_eq

/-- Girths of `(scHX m P n_c).tannerGraph` and `(scHZ m P n_c).tannerGraph` coincide. -/
theorem scHX_tannerGraph_girth_eq_scHZ (m P n_c : ℕ) :
    (scHX m P n_c).tannerGraph.girth = (scHZ m P n_c).tannerGraph.girth :=
  (scHX_tannerGraph_iso_scHZ m P n_c).girth_eq

end SpatialCouplingEquiv

/-! ### 3. Integer Shift Algebra, Injectivity, and Sum-Pair Uniqueness -/

section ShiftAlgebra

private def baseHalfDiffInt (m : ℕ) (l : Fin m) : ℤ :=
  (2 ^ l.1 : ℤ) - (2 ^ (cyclicPred l).1 : ℤ)

private def baseFullDiffInt (m : ℕ) : Fin m ⊕ Fin m → ℤ
  | .inl l => baseHalfDiffInt m l
  | .inr l => (2 ^ m : ℤ) * baseHalfDiffInt m l

private def scSectionScale (m i_c : ℕ) : ℤ :=
  (2 ^ scSectionOffset m i_c : ℤ)

private def scSectionShiftNat (m i_c : ℕ) (j : Fin 2) : Fin m ⊕ Fin m → ℕ
  | .inl l => 2 ^ (scSectionOffset m i_c + (cyclicSub l j.1).1)
  | .inr l => 2 ^ (scSectionOffset m i_c + m + (cyclicSub l j.1).1)

private theorem scSectionXArray_eq_add_shiftNat (m P i_c : ℕ) (j : Fin 2)
    (col : Fin m ⊕ Fin m) (x : ZMod P) :
    scSectionXArray m P i_c j col x = x + ((scSectionShiftNat m i_c j col : ℕ) : ZMod P) := by
  rw [scSectionXArray_def]
  rcases col with l | l <;>
    simp [scSectionShiftNat, hagiwaraImaiXArray_inl, hagiwaraImaiXArray_inr, cpmPerm_apply,
      scLeftShifts_apply, scRightShifts_apply]

private theorem scSectionShiftNat_sub (m i_c : ℕ) (col : Fin m ⊕ Fin m) :
    ((scSectionShiftNat m i_c 0 col : ℕ) : ℤ) -
      ((scSectionShiftNat m i_c 1 col : ℕ) : ℤ) =
      scSectionScale m i_c * baseFullDiffInt m col := by
  rcases col with l | l <;>
    · simp only [scSectionShiftNat, scSectionScale, baseFullDiffInt, baseHalfDiffInt, Fin.val_zero,
        Fin.val_one, cyclicSub_zero, cyclicSub_one, pow_add, Nat.cast_mul, Nat.cast_pow]
      ring

private theorem baseHalfDiffInt_eq_of_zero {m : ℕ} {l : Fin m} (hl : l.1 = 0) :
    baseHalfDiffInt m l = 1 - (2 ^ (m - 1) : ℤ) := by
  simp [baseHalfDiffInt, hl, val_cyclicPred]

private theorem baseHalfDiffInt_eq_of_pos {m : ℕ} {l : Fin m} (hl : 0 < l.1) :
    baseHalfDiffInt m l = (2 ^ (l.1 - 1) : ℤ) := by
  have hpred : (cyclicPred l).1 = l.1 - 1 := by simp [val_cyclicPred, Nat.ne_of_gt hl]
  have hpow : (2 ^ l.1 : ℤ) = 2 * (2 ^ (l.1 - 1) : ℤ) := by
    conv_lhs => rw [show l.1 = (l.1 - 1) + 1 by omega, pow_succ']
  rw [baseHalfDiffInt, hpred, hpow]; ring

private theorem two_pow_succ_eq {a b : ℕ} (h : a = b + 1) : (2 ^ a : ℤ) = 2 * 2 ^ b := by
  subst h; rw [pow_succ']

private theorem two_pow_m_sub_two_ge {m : ℕ} (hm : 3 ≤ m) : (2 : ℤ) ≤ 2 ^ (m - 2) :=
  Int.ofNat_le.mpr (le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem baseHalfDiffInt_cases {m : ℕ} (hm : 3 ≤ m) (l : Fin m) :
    (l.1 = 0 ∧ baseHalfDiffInt m l = 1 - (2 ^ (m - 1) : ℤ)) ∨
    (0 < l.1 ∧ baseHalfDiffInt m l = (2 ^ (l.1 - 1) : ℤ) ∧
      (1 : ℤ) ≤ 2 ^ (l.1 - 1) ∧ (2 ^ (l.1 - 1) : ℤ) ≤ 2 ^ (m - 2)) := by
  by_cases hl : l.1 = 0
  · exact Or.inl ⟨hl, baseHalfDiffInt_eq_of_zero hl⟩
  · exact Or.inr ⟨Nat.pos_of_ne_zero hl, baseHalfDiffInt_eq_of_pos (Nat.pos_of_ne_zero hl),
      by exact_mod_cast Nat.one_le_pow _ 2 (by omega),
      Int.ofNat_le.mpr (Nat.pow_le_pow_right (n := 2) (by omega) (by have := l.2; omega))⟩

private theorem baseHalfDiffInt_bounds {m : ℕ} (hm : 3 ≤ m) (l : Fin m) :
    -(2 ^ (m - 1) : ℤ) + 1 ≤ baseHalfDiffInt m l ∧
      baseHalfDiffInt m l ≤ (2 ^ (m - 2) : ℤ) ∧ baseHalfDiffInt m l ≠ 0 := by
  have hm2 := two_pow_m_sub_two_ge hm
  have hm1 := two_pow_succ_eq (show m - 1 = (m - 2) + 1 by omega)
  rcases baseHalfDiffInt_cases hm l with ⟨_, he⟩ | ⟨_, he, _, _⟩ <;> rw [he] <;> omega

private theorem baseHalfDiffInt_abs_lt {m : ℕ} (hm : 3 ≤ m) (l : Fin m) :
    |baseHalfDiffInt m l| < (2 ^ (m - 1) : ℤ) := by
  have ⟨_, _, _⟩ := baseHalfDiffInt_bounds hm l
  have hm2 := two_pow_m_sub_two_ge hm
  have hm1 := two_pow_succ_eq (show m - 1 = (m - 2) + 1 by omega)
  exact abs_lt.mpr ⟨by omega, by omega⟩

private theorem two_pow_mul_ne_of_abs_lt {m : ℕ} {k z : ℤ} (hz0 : z ≠ 0)
    (hzlt : |z| < (2 ^ m : ℤ)) (h : (2 ^ m : ℤ) * k = z) : False := by
  have hk0 : k ≠ 0 := fun hk ↦ by simp [hk] at h; exact hz0 h.symm
  have hge : (2 ^ m : ℤ) ≤ |(2 ^ m : ℤ) * k| := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hk0)
  rw [h] at hge; omega

private theorem baseHalfDiffInt_injective {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective (baseHalfDiffInt m) := by
  intro l₁ l₂ h
  have hm2 := two_pow_m_sub_two_ge hm
  have hm1 := two_pow_succ_eq (show m - 1 = (m - 2) + 1 by omega)
  rcases baseHalfDiffInt_cases hm l₁ with ⟨h1, he1⟩ | ⟨h1, he1, _, _⟩ <;>
    rcases baseHalfDiffInt_cases hm l₂ with ⟨h2, he2⟩ | ⟨h2, he2, _, _⟩ <;>
    rw [he1, he2] at h
  · exact Fin.ext (by omega)
  · omega
  · omega
  · have := Nat.pow_right_injective (by omega : 1 < 2) (Int.ofNat.inj h); exact Fin.ext (by omega)

private theorem baseFullDiffInt_injective {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective (baseFullDiffInt m) := by
  intro a b h
  have h2m := two_pow_succ_eq (show m = (m - 1) + 1 by omega)
  have hpow_m1 : (1 : ℤ) ≤ 2 ^ (m - 1) := by exact_mod_cast Nat.one_le_pow _ 2 (by omega)
  rcases a with l₁ | l₁ <;> rcases b with l₂ | l₂ <;> simp only [baseFullDiffInt] at h
  · exact congrArg Sum.inl (baseHalfDiffInt_injective hm h)
  · exact absurd h.symm (two_pow_mul_ne_of_abs_lt (baseHalfDiffInt_bounds hm l₁).2.2
      (by have := baseHalfDiffInt_abs_lt hm l₁; omega))
  · exact absurd h (two_pow_mul_ne_of_abs_lt (baseHalfDiffInt_bounds hm l₂).2.2
      (by have := baseHalfDiffInt_abs_lt hm l₂; omega))
  · exact congrArg Sum.inr (baseHalfDiffInt_injective hm (mul_left_cancel₀ (by positivity) h))

private theorem abs_baseFullDiffInt_sub_lt {m : ℕ} (hm : 3 ≤ m) (a b : Fin m ⊕ Fin m) :
    |baseFullDiffInt m a - baseFullDiffInt m b| < (2 ^ (2 * m) : ℤ) := by
  have hm2 := two_pow_m_sub_two_ge hm
  have hm1 := two_pow_succ_eq (show m - 1 = (m - 2) + 1 by omega)
  have hb (c : Fin m ⊕ Fin m) : -((2 ^ m : ℤ) * ((2 ^ (m - 1) : ℤ) - 1)) ≤ baseFullDiffInt m c ∧
      baseFullDiffInt m c ≤ (2 ^ m : ℤ) * (2 ^ (m - 2) : ℤ) := by
    have h2m : (1 : ℤ) ≤ 2 ^ m := by exact_mod_cast Nat.one_le_pow m 2 (by omega)
    rcases c with l | l <;> have ⟨hlo, hhi, _⟩ := baseHalfDiffInt_bounds hm l <;>
      simp only [baseFullDiffInt] <;> constructor <;> nlinarith
  have ⟨ha1, ha2⟩ := hb a; have ⟨hb1, hb2⟩ := hb b
  have h2m : (2 ^ (2 * m) : ℤ) = (2 ^ m : ℤ) * (2 ^ m : ℤ) := by rw [two_mul, pow_add]
  have h2m_split : (2 ^ m : ℤ) = 4 * (2 ^ (m - 2) : ℤ) := by
    (conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add]); ring
  rw [h2m]; exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

private theorem nat_two_pow_add_eq {a b c d : ℕ} (h : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hle {x y z w : ℕ} (hxy : x ≤ y) (hzw : z ≤ w) (he : 2 ^ x + 2 ^ y = 2 ^ z + 2 ^ w) :
      x = z ∧ y = w := by
    wlog hxz : x ≤ z generalizing x y z w
    · exact (this hzw hxy he.symm (Nat.le_of_not_ge hxz)).imp Eq.symm Eq.symm
    rcases eq_or_lt_of_le hxz with rfl | hlt
    · exact ⟨rfl, Nat.pow_right_injective (by omega : 1 < 2) (Nat.add_left_cancel he)⟩
    · exfalso
      by_cases hxe : x = y
      · subst hxe; have h1 : 2 ^ (x + 1) ≤ 2 ^ z := Nat.pow_le_pow_right (by omega) hlt
        have h2 : 0 < 2 ^ w := (by positivity); rw [pow_succ'] at h1; omega
      · have heq : 2 ^ x * (1 + 2 ^ (y - x)) = 2 ^ x * (2 ^ (z - x) + 2 ^ (w - x)) := by
          rw [mul_add, mul_one, mul_add, ← pow_add, ← pow_add, ← pow_add,
            Nat.add_sub_of_le hxy, Nat.add_sub_of_le hxz, Nat.add_sub_of_le (le_trans hxz hzw)]
          exact he
        have hc := congrArg (· % 2) (Nat.mul_left_cancel (by positivity) heq)
        rw [← Nat.sub_add_cancel (by omega : 1 ≤ y - x),
          ← Nat.sub_add_cancel (by omega : 1 ≤ z - x),
          ← Nat.sub_add_cancel (by omega : 1 ≤ w - x), pow_succ', pow_succ', pow_succ'] at hc
        omega
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact Or.inl (hle hab hcd h)
  · exact Or.inr (hle hab hdc (by omega))
  · exact Or.inr (hle hba hcd (by omega)).symm
  · exact Or.inl (hle hba hdc (by omega)).symm

private theorem baseHalfDiffInt_add_eq {m : ℕ} (hm : 3 ≤ m) {l₀ l₁ l₂ l₃ : Fin m}
    (h : baseHalfDiffInt m l₀ + baseHalfDiffInt m l₂ =
      baseHalfDiffInt m l₁ + baseHalfDiffInt m l₃) :
    (l₀ = l₁ ∧ l₂ = l₃) ∨ (l₀ = l₃ ∧ l₂ = l₁) := by
  have hm2 := two_pow_m_sub_two_ge hm
  have hm1 := two_pow_succ_eq (show m - 1 = (m - 2) + 1 by omega)
  have hpow_inj {a b : Fin m} (ha : 0 < a.1) (hb : 0 < b.1)
      (he : (2 ^ (a.1 - 1) : ℤ) = 2 ^ (b.1 - 1)) : a = b :=
    Fin.ext (by have := Nat.pow_right_injective (by omega : 1 < 2) (Int.ofNat.inj he); omega)
  rcases baseHalfDiffInt_cases hm l₀ with ⟨h0, he0⟩ | ⟨h0, he0, _, _⟩ <;>
    rcases baseHalfDiffInt_cases hm l₂ with ⟨h2, he2⟩ | ⟨h2, he2, _, _⟩ <;>
    rcases baseHalfDiffInt_cases hm l₁ with ⟨h1, he1⟩ | ⟨h1, he1, _, _⟩ <;>
    rcases baseHalfDiffInt_cases hm l₃ with ⟨h3, he3⟩ | ⟨h3, he3, _, _⟩
  all_goals
    rw [he0, he2, he1, he3] at h
    first
    | omega
    | exact Or.inl ⟨Fin.ext (by omega), hpow_inj h2 h3 (by omega)⟩
    | exact Or.inr ⟨Fin.ext (by omega), hpow_inj h2 h1 (by omega)⟩
    | exact Or.inr ⟨hpow_inj h0 h3 (by omega), Fin.ext (by omega)⟩
    | exact Or.inl ⟨hpow_inj h0 h1 (by omega), Fin.ext (by omega)⟩
    | (rcases nat_two_pow_add_eq
          (Int.ofNat.inj (by simpa [Nat.cast_add, Nat.cast_pow] using h)) with
        ⟨ha, hb⟩ | ⟨ha, hb⟩
       · exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
       · exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩)

private theorem baseHalfDiffInt_add_ne_zero {m : ℕ} (hm : 3 ≤ m) (l₁ l₂ : Fin m) :
    baseHalfDiffInt m l₁ + baseHalfDiffInt m l₂ ≠ 0 := by
  have hm2 := two_pow_m_sub_two_ge hm
  have hm1 := two_pow_succ_eq (show m - 1 = (m - 2) + 1 by omega)
  rcases baseHalfDiffInt_cases hm l₁ with ⟨_, he1⟩ | ⟨_, he1, _, _⟩ <;>
    rcases baseHalfDiffInt_cases hm l₂ with ⟨_, he2⟩ | ⟨_, he2, _, _⟩ <;>
    rw [he1, he2] <;> omega

private theorem baseHalfDiffInt_not_dvd_two_pow {m : ℕ} (hm : 3 ≤ m)
    (k : ℤ) (l : Fin m) (h : (2 ^ m : ℤ) * k = baseHalfDiffInt m l) : False := by
  have h2m := two_pow_succ_eq (show m = (m - 1) + 1 by omega)
  have hpos : (0 : ℤ) < 2 ^ (m - 1) := by positivity
  exact two_pow_mul_ne_of_abs_lt (baseHalfDiffInt_bounds hm l).2.2
    (by linarith [baseHalfDiffInt_abs_lt hm l]) h

private theorem baseHalfDiffInt_add_not_dvd_two_pow {m : ℕ} (hm : 3 ≤ m)
    (k : ℤ) (l₁ l₂ : Fin m)
    (h : (2 ^ m : ℤ) * k = baseHalfDiffInt m l₁ + baseHalfDiffInt m l₂) : False := by
  have h2m := two_pow_succ_eq (show m = (m - 1) + 1 by omega)
  have habs : |baseHalfDiffInt m l₁ + baseHalfDiffInt m l₂| < (2 ^ m : ℤ) :=
    lt_of_le_of_lt (abs_add_le _ _)
      (by linarith [baseHalfDiffInt_abs_lt hm l₁, baseHalfDiffInt_abs_lt hm l₂])
  exact two_pow_mul_ne_of_abs_lt (baseHalfDiffInt_add_ne_zero hm l₁ l₂) habs h

private theorem baseHalfDiffInt_one_hi_vs_two_lo {m : ℕ} (hm : 3 ≤ m)
    (lh l₁ l₂ l₃ : Fin m)
    (h : (2 ^ m : ℤ) * baseHalfDiffInt m lh + baseHalfDiffInt m l₁ =
      baseHalfDiffInt m l₂ + baseHalfDiffInt m l₃) : False := by
  have h2m := two_pow_succ_eq (show m = (m - 1) + 1 by omega)
  have hm1 := two_pow_succ_eq (show m - 1 = (m - 2) + 1 by omega)
  have hm2 := two_pow_m_sub_two_ge hm
  have ⟨b1l, b1u, _⟩ := baseHalfDiffInt_bounds hm l₁
  have ⟨b2l, b2u, _⟩ := baseHalfDiffInt_bounds hm l₂
  have ⟨b3l, b3u, _⟩ := baseHalfDiffInt_bounds hm l₃
  by_cases hzh : lh.1 = 0
  · rw [baseHalfDiffInt_eq_of_zero hzh] at h; nlinarith
  · have hpos : (1 : ℤ) ≤ baseHalfDiffInt m lh := by
      rw [baseHalfDiffInt_eq_of_pos (Nat.pos_of_ne_zero hzh)]
      exact_mod_cast Nat.one_le_pow _ 2 (by omega)
    nlinarith

private theorem baseHalfDiffInt_one_hi_one_lo_eq {m : ℕ} (hm : 3 ≤ m)
    (lh₁ lo₁ lh₂ lo₂ : Fin m)
    (h : (2 ^ m : ℤ) * baseHalfDiffInt m lh₁ + baseHalfDiffInt m lo₁ =
      (2 ^ m : ℤ) * baseHalfDiffInt m lh₂ + baseHalfDiffInt m lo₂) :
    lh₁ = lh₂ ∧ lo₁ = lo₂ := by
  have h2m := two_pow_succ_eq (show m = (m - 1) + 1 by omega)
  have hlo : lo₁ = lo₂ := by
    by_contra hne
    have hz0 : baseHalfDiffInt m lo₁ - baseHalfDiffInt m lo₂ ≠ 0 :=
      sub_ne_zero.mpr (fun he ↦ hne (baseHalfDiffInt_injective hm he))
    have hsum : |baseHalfDiffInt m lo₁| + |baseHalfDiffInt m lo₂| < (2 ^ m : ℤ) := by
      linarith [baseHalfDiffInt_abs_lt hm lo₁, baseHalfDiffInt_abs_lt hm lo₂]
    exact two_pow_mul_ne_of_abs_lt hz0 (lt_of_le_of_lt (abs_sub _ _) hsum)
      (by linarith : (2 ^ m : ℤ) * (baseHalfDiffInt m lh₂ - baseHalfDiffInt m lh₁) =
        baseHalfDiffInt m lo₁ - baseHalfDiffInt m lo₂)
  subst hlo
  exact ⟨baseHalfDiffInt_injective hm
    (mul_left_cancel₀ (by positivity : (2 ^ m : ℤ) ≠ 0) (by linarith)), rfl⟩

private theorem baseFullDiffInt_add_eq {m : ℕ} (hm : 3 ≤ m) {a b c d : Fin m ⊕ Fin m}
    (h : baseFullDiffInt m a + baseFullDiffInt m b =
      baseFullDiffInt m c + baseFullDiffInt m d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases a with la | la <;> rcases b with lb | lb <;>
    rcases c with lc | lc <;> rcases d with ld | ld <;>
    simp only [baseFullDiffInt] at h
  · simpa using baseHalfDiffInt_add_eq hm h
  · exact False.elim (baseHalfDiffInt_one_hi_vs_two_lo hm ld lc la lb (by linarith))
  · exact False.elim (baseHalfDiffInt_one_hi_vs_two_lo hm lc ld la lb (by linarith))
  · exact False.elim (baseHalfDiffInt_add_not_dvd_two_pow hm
      (baseHalfDiffInt m lc + baseHalfDiffInt m ld) la lb (by linarith))
  · exact False.elim (baseHalfDiffInt_one_hi_vs_two_lo hm lb la lc ld (by linarith))
  · rcases baseHalfDiffInt_one_hi_one_lo_eq hm lb la ld lc (by linarith) with ⟨rfl, rfl⟩; simp
  · rcases baseHalfDiffInt_one_hi_one_lo_eq hm lb la lc ld (by linarith) with ⟨rfl, rfl⟩; simp
  · exact False.elim (baseHalfDiffInt_not_dvd_two_pow hm
      (baseHalfDiffInt m lc + baseHalfDiffInt m ld - baseHalfDiffInt m lb) la (by linarith))
  · exact False.elim (baseHalfDiffInt_one_hi_vs_two_lo hm la lb lc ld (by linarith))
  · rcases baseHalfDiffInt_one_hi_one_lo_eq hm la lb ld lc (by linarith) with ⟨rfl, rfl⟩; simp
  · rcases baseHalfDiffInt_one_hi_one_lo_eq hm la lb lc ld (by linarith) with ⟨rfl, rfl⟩; simp
  · exact False.elim (baseHalfDiffInt_not_dvd_two_pow hm
      (baseHalfDiffInt m lc + baseHalfDiffInt m ld - baseHalfDiffInt m la) lb (by linarith))
  · exact False.elim (baseHalfDiffInt_add_not_dvd_two_pow hm
      (baseHalfDiffInt m la + baseHalfDiffInt m lb) lc ld (by linarith))
  · exact False.elim (baseHalfDiffInt_not_dvd_two_pow hm
      (baseHalfDiffInt m la + baseHalfDiffInt m lb - baseHalfDiffInt m ld) lc (by linarith))
  · exact False.elim (baseHalfDiffInt_not_dvd_two_pow hm
      (baseHalfDiffInt m la + baseHalfDiffInt m lb - baseHalfDiffInt m lc) ld (by linarith))
  · have h' : baseHalfDiffInt m la + baseHalfDiffInt m lb =
        baseHalfDiffInt m lc + baseHalfDiffInt m ld :=
      mul_left_cancel₀ (by positivity : (2 ^ m : ℤ) ≠ 0) (by linarith)
    rcases baseHalfDiffInt_add_eq hm h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private theorem intCast_zmod_ne_zero_of_abs_lt {P : ℕ} {z : ℤ}
    (hz0 : z ≠ 0) (hzP : z.natAbs < P) : (z : ZMod P) ≠ 0 := by
  intro hz
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  have hle : P ≤ z.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hz0) (Int.natCast_dvd.mp hz)
  omega

private theorem intCast_zmod_mul_ne_zero_of_coprime {P k : ℕ} {z : ℤ}
    (hcop : Nat.Coprime P k) (hz0 : z ≠ 0) (hzP : z.natAbs < P) :
    (((k : ℤ) * z : ℤ) : ZMod P) ≠ 0 := by
  intro hz
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  have hdvd : P ∣ (k * z.natAbs) := by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hz
  have hle : P ≤ z.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hz0) (hcop.dvd_of_dvd_mul_left hdvd)
  omega

end ShiftAlgebra

/-! ### 4. Two-Step Check-to-Check Walk Decomposition -/

section WalkDecomp

private theorem scHX_tannerGraph_adj_inl_inr {m P n_c : ℕ}
    (v : Fin n_c × (Fin m ⊕ Fin m) × ZMod P) (c : Fin (n_c + 1) × ZMod P) :
    (scHX m P n_c).tannerGraph.Adj (.inl v) (.inr c) ↔
      (c.1.1 = v.1.1 ∧ c.2 = v.2.2 + ((scSectionShiftNat m v.1.1 0 v.2.1 : ℕ) : ZMod P)) ∨
      (c.1.1 = v.1.1 + 1 ∧ c.2 = v.2.2 + ((scSectionShiftNat m v.1.1 1 v.2.1 : ℕ) : ZMod P)) := by
  rw [Matrix.tannerGraph_adj_inl_inr, scHX_apply]
  by_cases h0 : c.1.1 = v.1.1
  · simp [h0, scSectionHX_apply, scSectionXArray_eq_add_shiftNat, one_ne_zero]
  · by_cases h1 : c.1.1 = v.1.1 + 1
    · simp [h1, scSectionHX_apply, scSectionXArray_eq_add_shiftNat, one_ne_zero]
    · simp [h0, h1]

private theorem scHX_tannerGraph_adj_inr_inl {m P n_c : ℕ}
    (c : Fin (n_c + 1) × ZMod P) (v : Fin n_c × (Fin m ⊕ Fin m) × ZMod P) :
    (scHX m P n_c).tannerGraph.Adj (.inr c) (.inl v) ↔
      (c.1.1 = v.1.1 ∧ c.2 = v.2.2 + ((scSectionShiftNat m v.1.1 0 v.2.1 : ℕ) : ZMod P)) ∨
      (c.1.1 = v.1.1 + 1 ∧ c.2 = v.2.2 + ((scSectionShiftNat m v.1.1 1 v.2.1 : ℕ) : ZMod P)) := by
  rw [SimpleGraph.adj_comm, scHX_tannerGraph_adj_inl_inr]

private structure SCStep (m P n_c : ℕ) where
  sec : Fin n_c
  col : Fin m ⊕ Fin m
  x : ZMod P
  up : Bool

private def SCStep.var {m P n_c : ℕ} (s : SCStep m P n_c) :
    Fin n_c × (Fin m ⊕ Fin m) × ZMod P := (s.sec, s.col, s.x)

private def SCStep.rowIn {m P n_c : ℕ} (s : SCStep m P n_c) : ℕ :=
  if s.up then s.sec.1 else s.sec.1 + 1

private def SCStep.rowOut {m P n_c : ℕ} (s : SCStep m P n_c) : ℕ :=
  if s.up then s.sec.1 + 1 else s.sec.1

private def SCStep.rowDelta {m P n_c : ℕ} (s : SCStep m P n_c) : ℤ :=
  if s.up then 1 else -1

private def SCStep.intDiff {m P n_c : ℕ} (s : SCStep m P n_c) : ℤ :=
  (if s.up then -1 else 1) * scSectionScale m s.sec.1 * baseFullDiffInt m s.col

private theorem adj_shared_check_col_ne {m P n_c : ℕ}
    {s₁ s₂ : SCStep m P n_c} {c : Fin (n_c + 1) × ZMod P}
    (h1 : (scHX m P n_c).tannerGraph.Adj (.inl s₁.var) (.inr c))
    (h2 : (scHX m P n_c).tannerGraph.Adj (.inr c) (.inl s₂.var))
    (hvar : s₁.var ≠ s₂.var) (hsec : s₁.sec = s₂.sec) (hcol : s₁.col = s₂.col) : False := by
  rw [scHX_tannerGraph_adj_inl_inr] at h1; rw [scHX_tannerGraph_adj_inr_inl] at h2
  rcases s₁ with ⟨sec₁, col₁, x₁, up₁⟩; rcases s₂ with ⟨sec₂, col₂, x₂, up₂⟩
  simp only [SCStep.var] at h1 h2 hvar hsec hcol
  subst hsec hcol
  have hx : x₁ = x₂ := by
    rcases h1 with ⟨hc1, hy1⟩ | ⟨hc1, hy1⟩ <;> rcases h2 with ⟨hc2, hy2⟩ | ⟨hc2, hy2⟩
    · exact add_right_cancel (hy1.symm.trans hy2)
    · omega
    · omega
    · exact add_right_cancel (hy1.symm.trans hy2)
  subst hx; exact hvar rfl

private theorem scStep_of_two_edges {m P n_c : ℕ}
    {c₀ c₂ : Fin (n_c + 1) × ZMod P} {sec : Fin n_c} {col : Fin m ⊕ Fin m} {x : ZMod P}
    (h1 : (scHX m P n_c).tannerGraph.Adj (.inr c₀) (.inl (sec, col, x)))
    (h2 : (scHX m P n_c).tannerGraph.Adj (.inl (sec, col, x)) (.inr c₂))
    (hcne : c₀ ≠ c₂) :
    let s : SCStep m P n_c := ⟨sec, col, x, decide (c₀.1.1 = sec.1)⟩
    s.rowIn = c₀.1.1 ∧ s.rowOut = c₂.1.1 ∧
    (c₂.1.1 : ℤ) - (c₀.1.1 : ℤ) = s.rowDelta ∧
    (c₂.2 - c₀.2 : ZMod P) = (s.intDiff : ZMod P) := by
  have h1' := (scHX_tannerGraph_adj_inr_inl c₀ (sec, col, x)).mp h1
  have h2' := (scHX_tannerGraph_adj_inl_inr (sec, col, x) c₂).mp h2
  dsimp only at h1' h2'
  have hsubZ :
      (((scSectionShiftNat m sec.1 0 col : ℕ) : ZMod P) -
        ((scSectionShiftNat m sec.1 1 col : ℕ) : ZMod P)) =
      ((scSectionScale m sec.1 * baseFullDiffInt m col : ℤ) : ZMod P) := by
    rw [← scSectionShiftNat_sub m sec.1 col]; push_cast; rfl
  rcases h1' with ⟨h0a, hy0⟩ | ⟨h0a, hy0⟩ <;> rcases h2' with ⟨h2a, hy2⟩ | ⟨h2a, hy2⟩
  · exact absurd (Prod.ext (Fin.ext (h0a.trans h2a.symm)) (hy0.trans hy2.symm)) hcne
  · have hc : c₂.2 - c₀.2 = -(((scSectionShiftNat m sec.1 0 col : ℕ) : ZMod P) -
        ((scSectionShiftNat m sec.1 1 col : ℕ) : ZMod P)) := by rw [hy0, hy2]; ring
    exact ⟨by simp [SCStep.rowIn, h0a], by simp [SCStep.rowOut, h0a, h2a],
      by simp only [SCStep.rowDelta, h0a, decide_true, ite_true]; omega,
      by rw [hc, hsubZ, ← Int.cast_neg]; simp [h0a, SCStep.intDiff]⟩
  · have hne' : c₀.1.1 ≠ sec.1 := by omega
    have hc : c₂.2 - c₀.2 = (((scSectionShiftNat m sec.1 0 col : ℕ) : ZMod P) -
        ((scSectionShiftNat m sec.1 1 col : ℕ) : ZMod P)) := by rw [hy0, hy2]; ring
    exact ⟨by simp [SCStep.rowIn, h0a], by simp [SCStep.rowOut, hne', h2a],
      by simp only [SCStep.rowDelta, hne', decide_false, Bool.false_eq_true, ite_false]; omega,
      by rw [hc, hsubZ]; simp [hne', SCStep.intDiff]⟩
  · exact absurd (Prod.ext (Fin.ext (h0a.trans h2a.symm)) (hy0.trans hy2.symm)) hcne

private theorem sc_walk_exists_scSteps_len {m P n_c : ℕ} :
    ∀ (n : ℕ) {c₀ c₁ : Fin (n_c + 1) × ZMod P}
      (w : (scHX m P n_c).tannerGraph.Walk (.inr c₀) (.inr c₁)),
      w.length = n → w.IsTrail →
      ∃ steps : List (SCStep m P n_c),
        w.length = 2 * steps.length ∧
        (c₁.1.1 : ℤ) - (c₀.1.1 : ℤ) = (steps.map SCStep.rowDelta).sum ∧
        (c₁.2 - c₀.2 : ZMod P) = ((steps.map SCStep.intDiff).sum : ZMod P) ∧
        (∀ i (hi : i + 1 < steps.length),
          (steps[i]'((Nat.lt_succ_self i).trans hi)).rowOut = (steps[i + 1]'hi).rowIn ∧
          ((steps[i]'((Nat.lt_succ_self i).trans hi)).sec = (steps[i + 1]'hi).sec →
            (steps[i]'((Nat.lt_succ_self i).trans hi)).col ≠ (steps[i + 1]'hi).col)) ∧
        (∀ hne : steps ≠ [],
          (steps.head hne).rowIn = c₀.1.1 ∧ (steps.getLast hne).rowOut = c₁.1.1 ∧
          (scHX m P n_c).tannerGraph.Adj (.inr c₀) (.inl (steps.head hne).var) ∧
          (scHX m P n_c).tannerGraph.Adj (.inl (steps.getLast hne).var) (.inr c₁) ∧
          w.edges.head? = some s(Sum.inr c₀, Sum.inl (steps.head hne).var) ∧
          w.edges.getLast? = some s(Sum.inl (steps.getLast hne).var, Sum.inr c₁)) ∧
        (∀ i_c : Fin n_c,
          (∃ col x, Sum.inl (i_c, col, x) ∈ w.support) ↔ ∃ s ∈ steps, s.sec = i_c) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c₀ c₁ w hn hw
    cases w with
    | nil =>
      exact ⟨[], by simp, by simp, by simp, fun _ hi ↦ by simp at hi,
        fun hne ↦ absurd rfl hne, fun _ ↦ by simp⟩
    | @cons _ v_mid _ h1 w1 =>
      cases w1 with
      | nil => exact False.elim ((Matrix.tannerGraph_adj_inr_inr (scHX m P n_c) c₀ c₁).mp h1)
      | @cons _ u_mid _ h2 w' =>
        rcases v_mid with v | c_bad
        · rcases u_mid with v_bad | c₂
          · exact False.elim ((Matrix.tannerGraph_adj_inl_inl (scHX m P n_c) v v_bad).mp h2)
          · have hne_edges : s(Sum.inr c₀, Sum.inl v) ≠ s(Sum.inl v, Sum.inr c₂) := by
              have hed := hw.edges_nodup
              simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hed
              exact fun heq ↦ hed.1 (Or.inl heq)
            have hcne : c₀ ≠ c₂ := fun hce ↦ by subst hce; exact hne_edges Sym2.eq_swap
            rcases v with ⟨sec, col, x⟩
            let s : SCStep m P n_c := ⟨sec, col, x, decide (c₀.1.1 = sec.1)⟩
            obtain ⟨hs_in, hs_out, hs_rdelta, hs_zdelta⟩ := scStep_of_two_edges h1 h2 hcne
            have hlt_n : w'.length < n := by subst hn; simp only [Walk.length_cons]; omega
            obtain ⟨rest, hrlen, hrr, hrz, hrchain, hrends, hrsupp⟩ :=
              ih w'.length hlt_n w' rfl hw.of_cons.of_cons
            refine ⟨s :: rest, by simp [hrlen]; omega,
              by simp only [List.map_cons, List.sum_cons]; linarith [hs_rdelta, hrr],
              by simp only [List.map_cons, List.sum_cons, Int.cast_add]; rw [← hs_zdelta, ← hrz]
                 ring, ?_, ?_, ?_⟩
            · intro i hi
              cases i with
              | zero =>
                have hne_rest : rest ≠ [] := fun hnil ↦ by subst hnil; simp at hi
                obtain ⟨hr_in, _, hr_adj, _, hr_head, _⟩ := hrends hne_rest
                rw [List.head_eq_getElem hne_rest] at hr_in hr_adj hr_head
                refine ⟨hs_out.trans hr_in.symm, fun hsec hcol ↦ ?_⟩
                have hvar_ne : s.var ≠ (rest[0]'(List.length_pos_of_ne_nil hne_rest)).var := by
                  intro hveq
                  have hed := hw.edges_nodup
                  simp only [Walk.edges_cons, List.nodup_cons] at hed
                  rcases List.head?_eq_some_iff.mp hr_head with ⟨tl, htl⟩
                  exact hed.2.1 (by
                    change s(Sum.inl s.var, Sum.inr c₂) ∈ w'.edges
                    rw [htl, hveq, Sym2.eq_swap]; exact List.mem_cons_self)
                exact adj_shared_check_col_ne h2 hr_adj hvar_ne
                  (by simpa using hsec) (by simpa using hcol)
              | succ j => exact hrchain j (by simpa using hi)
            · intro _
              cases rest with
              | nil => cases w' with
                | nil => exact ⟨hs_in, hs_out, h1, h2, rfl, rfl⟩
                | cons _ _ => simp at hrlen
              | cons s' rest' =>
                obtain ⟨_, hr_out, _, hr_adj_last, _, hr_last⟩ :=
                  hrends (List.cons_ne_nil s' rest')
                exact ⟨hs_in, hr_out, h1, hr_adj_last, rfl,
                  by simp [Walk.edges_cons, List.getLast?_cons, hr_last]⟩
            · intro i_c; simp only [Walk.support_cons, List.mem_cons]; constructor
              · rintro ⟨col', x', h | h | h⟩
                · cases h
                · cases h; exact ⟨s, Or.inl rfl, rfl⟩
                · obtain ⟨s', hs'm, hs's⟩ := (hrsupp i_c).mp ⟨col', x', h⟩
                  exact ⟨s', Or.inr hs'm, hs's⟩
              · rintro ⟨s', rfl | hs'r, hs's⟩
                · exact ⟨col, x, Or.inr (Or.inl (by simpa [s] using hs's.symm))⟩
                · obtain ⟨col', x', hm'⟩ := (hrsupp i_c).mpr ⟨s', hs'r, hs's⟩
                  exact ⟨col', x', Or.inr (Or.inr hm')⟩
        · exact False.elim ((Matrix.tannerGraph_adj_inr_inr (scHX m P n_c) c₀ c_bad).mp h1)

private def IsSCStepLoop {m P n_c : ℕ}
    {u : (Fin n_c × (Fin m ⊕ Fin m) × ZMod P) ⊕ (Fin (n_c + 1) × ZMod P)}
    (w : (scHX m P n_c).tannerGraph.Walk u u) (steps : List (SCStep m P n_c)) : Prop :=
  w.length = 2 * steps.length ∧ 2 ≤ steps.length ∧ 4 ∣ w.length ∧
  (steps.map SCStep.rowDelta).sum = 0 ∧ ((steps.map SCStep.intDiff).sum : ZMod P) = 0 ∧
  (∀ i (hi : i + 1 < steps.length),
    (steps[i]'((Nat.lt_succ_self i).trans hi)).rowOut = (steps[i + 1]'hi).rowIn ∧
    ((steps[i]'((Nat.lt_succ_self i).trans hi)).sec = (steps[i + 1]'hi).sec →
      (steps[i]'((Nat.lt_succ_self i).trans hi)).col ≠ (steps[i + 1]'hi).col)) ∧
  (∀ hne : steps ≠ [],
    (steps.getLast hne).rowOut = (steps.head hne).rowIn ∧
    ((steps.getLast hne).sec = (steps.head hne).sec →
      (steps.getLast hne).col ≠ (steps.head hne).col)) ∧
  (∀ i_c : Fin n_c,
    (∃ col x, Sum.inl (i_c, col, x) ∈ w.support) ↔ ∃ s ∈ steps, s.sec = i_c)

private theorem sc_cycle_exists_scSteps {m P n_c : ℕ}
    {u : (Fin n_c × (Fin m ⊕ Fin m) × ZMod P) ⊕ (Fin (n_c + 1) × ZMod P)}
    (w : (scHX m P n_c).tannerGraph.Walk u u) (hw : w.IsCycle) :
    ∃ steps : List (SCStep m P n_c), IsSCStepLoop w steps := by
  have hinr {c₀ : Fin (n_c + 1) × ZMod P}
      (wc : (scHX m P n_c).tannerGraph.Walk (.inr c₀) (.inr c₀)) (hwc : wc.IsCycle) :
      ∃ steps : List (SCStep m P n_c), IsSCStepLoop wc steps := by
    obtain ⟨steps, hlen, hrsum, hzsum, hchain, hends, hsupp⟩ :=
      sc_walk_exists_scSteps_len wc.length wc rfl hwc.isTrail
    have h3 : 3 ≤ wc.length := hwc.three_le_length
    have hrzero : (steps.map SCStep.rowDelta).sum = 0 := by simpa using hrsum.symm
    have hzzero : ((steps.map SCStep.intDiff).sum : ZMod P) = 0 := by simpa using hzsum.symm
    have h4dvd : 4 ∣ wc.length := by
      have hmod2 (l : List (SCStep m P n_c)) :
          ((l.map SCStep.rowDelta).sum : ℤ) ≡ (l.length : ℤ) [ZMOD 2] := by
        induction l with
        | nil => simp
        | cons s rest ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hd : s.rowDelta ≡ 1 [ZMOD 2] := by
            cases hup : s.up <;> simp [SCStep.rowDelta, hup, Int.ModEq]
          exact (hd.add ih).trans (by rw [add_comm])
      have h2 := hmod2 steps; rw [hrzero] at h2
      rcases Int.ofNat_dvd.mp (Int.modEq_zero_iff_dvd.mp h2.symm) with ⟨k, hk⟩
      exact ⟨k, by rw [hlen, hk]; ring⟩
    refine ⟨steps, hlen, by omega, h4dvd, hrzero, hzzero, hchain, fun hne ↦ ?_, hsupp⟩
    obtain ⟨hin, hout, hadj_head, hadj_last, hhead_edge, hlast_edge⟩ := hends hne
    refine ⟨hout.trans hin.symm, fun hsec hcol ↦ ?_⟩
    have hvar_ne : (steps.getLast hne).var ≠ (steps.head hne).var := by
      intro hveq
      have hlen_e : 4 ≤ wc.edges.length := by
        rw [Walk.length_edges]; rcases h4dvd with ⟨k, hk⟩; omega
      have hne_e : wc.edges ≠ [] := List.ne_nil_of_length_pos (by omega)
      have h0eq : wc.edges[0]'(by omega) = s(Sum.inr c₀, Sum.inl (steps.head hne).var) := by
        rw [← List.head_eq_getElem hne_e]
        exact Option.some.inj ((List.head?_eq_some_head hne_e).symm.trans hhead_edge)
      have hlasteq : wc.edges[wc.edges.length - 1]'(by omega) =
          s(Sum.inl (steps.getLast hne).var, Sum.inr c₀) := by
        rw [← List.getLast_eq_getElem hne_e]
        exact Option.some.inj ((List.getLast?_eq_some_getLast hne_e).symm.trans hlast_edge)
      have hinj : (0 : ℕ) = wc.edges.length - 1 :=
        (List.Nodup.getElem_inj_iff hwc.edges_nodup).mp
          (by rw [h0eq, hlasteq, hveq, Sym2.eq_swap])
      omega
    exact adj_shared_check_col_ne hadj_last hadj_head hvar_ne hsec hcol
  rcases u with v₀ | c₀
  · cases w with
    | nil => exact absurd hw Walk.not_isCycle_nil
    | @cons _ z _ hadj p =>
      rcases z with v_bad | c₀
      · exact False.elim ((Matrix.tannerGraph_adj_inl_inl (scHX m P n_c) v₀ v_bad).mp hadj)
      · have hmem : Sum.inr c₀ ∈ (Walk.cons hadj p).support :=
          List.mem_cons_of_mem _ (Walk.start_mem_support p)
        obtain ⟨steps, hlen, hge2, h4dvd, hrzero, hzzero, hchain, hwrap, hsupp⟩ :=
          hinr ((Walk.cons hadj p).rotate (.inr c₀) hmem) (hw.rotate hmem)
        exact ⟨steps, by simpa using hlen, hge2, by simpa using h4dvd, hrzero, hzzero,
          hchain, hwrap, fun i_c ↦
            ⟨fun ⟨col, x, hx⟩ ↦ (hsupp i_c).mp ⟨col, x, (Walk.mem_support_rotate_iff _ _ _).mpr hx⟩,
             fun hs ↦ let ⟨col, x, hx⟩ := (hsupp i_c).mpr hs
               ⟨col, x, (Walk.mem_support_rotate_iff _ _ _).mp hx⟩⟩⟩
  · exact hinr w hw

end WalkDecomp

/-! ### 5. Cycle Exclusions and Girth Lower Bound `≥ 12` -/

section CycleExclusions

private theorem scSectionScale_eq_of_even {m i_c : ℕ} (h : Even i_c) :
    scSectionScale m i_c = 1 := by
  simp [scSectionScale, scSectionOffset_of_even h]

private theorem scSectionScale_eq_of_odd {m i_c : ℕ} (h : ¬ Even i_c) :
    scSectionScale m i_c = (2 ^ (2 * m) : ℤ) := by
  simp [scSectionScale, scSectionOffset_of_odd h]

private theorem natAbs_lt_of_abs_lt {P : ℕ} {z : ℤ} (h : |z| < (P : ℤ)) : z.natAbs < P :=
  Int.ofNat_lt.mp (by rw [Int.natCast_natAbs]; exact h)

private theorem sc_adj_section_sum_ne_zero {m P sec₀ sec₁ : ℕ} (hm : 3 ≤ m)
    (hP : 2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P) (hsec : sec₁ = sec₀ + 1)
    {a₀ a₁ b₀ b₁ : Fin m ⊕ Fin m} (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁) :
    ((scSectionScale m sec₀ * (baseFullDiffInt m a₀ - baseFullDiffInt m a₁) +
      scSectionScale m sec₁ * (baseFullDiffInt m b₀ - baseFullDiffInt m b₁) : ℤ) : ZMod P) ≠ 0 := by
  have hΔ₀0 : baseFullDiffInt m a₀ - baseFullDiffInt m a₁ ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ ha (baseFullDiffInt_injective hm h))
  have hΔ₁0 : baseFullDiffInt m b₀ - baseFullDiffInt m b₁ ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hb (baseFullDiffInt_injective hm h))
  have hΔ₀_lt := abs_baseFullDiffInt_sub_lt hm a₀ a₁
  have hΔ₁_lt := abs_baseFullDiffInt_sub_lt hm b₀ b₁
  set Δ₀ := baseFullDiffInt m a₀ - baseFullDiffInt m a₁
  set Δ₁ := baseFullDiffInt m b₀ - baseFullDiffInt m b₁
  have h2m_pos : (0 : ℤ) < 2 ^ (2 * m) := by positivity
  have hbound (u v : ℤ) (hu : u ≠ 0) (hv : v ≠ 0)
      (hult : |u| < (2 ^ (2 * m) : ℤ)) (hvlt : |v| < (2 ^ (2 * m) : ℤ)) :
      ((u + (2 ^ (2 * m) : ℤ) * v : ℤ) : ZMod P) ≠ 0 := by
    have hmul_ge : (2 ^ (2 * m) : ℤ) ≤ |(2 ^ (2 * m) : ℤ) * v| := by
      rw [abs_mul, abs_of_pos h2m_pos]; exact le_mul_of_one_le_right h2m_pos.le (Int.one_le_abs hv)
    have hne : u + (2 ^ (2 * m) : ℤ) * v ≠ 0 := fun heq ↦ by
      have : |u| = |(2 ^ (2 * m) : ℤ) * v| := by rw [eq_neg_of_add_eq_zero_left heq, abs_neg]
      omega
    have habs : |u + (2 ^ (2 * m) : ℤ) * v| < (2 ^ (2 * m) * (2 ^ (2 * m) + 1) : ℤ) := by
      have h1 := abs_add_le u ((2 ^ (2 * m) : ℤ) * v)
      rw [abs_mul, abs_of_pos h2m_pos] at h1; nlinarith
    exact intCast_zmod_ne_zero_of_abs_lt hne
      (natAbs_lt_of_abs_lt (lt_of_lt_of_le habs (by exact_mod_cast hP)))
  subst hsec; by_cases he : Even sec₀
  · have ho : ¬ Even (sec₀ + 1) := by simpa [Nat.even_add_one] using he
    rw [scSectionScale_eq_of_even he, scSectionScale_eq_of_odd ho, one_mul]
    exact hbound Δ₀ Δ₁ hΔ₀0 hΔ₁0 hΔ₀_lt hΔ₁_lt
  · rw [scSectionScale_eq_of_odd he, scSectionScale_eq_of_even (Nat.even_add_one.mpr he),
      one_mul, add_comm]
    exact hbound Δ₁ Δ₀ hΔ₁0 hΔ₀0 hΔ₁_lt hΔ₀_lt

private theorem sc_same_section_eight_sum_ne_zero {m P sec : ℕ} (hm : 3 ≤ m)
    (hP : 2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P)
    (hrep : 2 ^ (4 * m + 1) ≤ P ∨ Nat.Coprime P (2 ^ (2 * m)))
    {c₀ c₁ c₂ c₃ : Fin m ⊕ Fin m} (h01 : c₀ ≠ c₁) (h30 : c₃ ≠ c₀) :
    ((scSectionScale m sec * ((baseFullDiffInt m c₁ + baseFullDiffInt m c₃) -
      (baseFullDiffInt m c₀ + baseFullDiffInt m c₂)) : ℤ) : ZMod P) ≠ 0 := by
  set Δ := (baseFullDiffInt m c₁ + baseFullDiffInt m c₃) -
    (baseFullDiffInt m c₀ + baseFullDiffInt m c₂)
  have hΔ0 : Δ ≠ 0 := fun h0 ↦ by
    have heq : baseFullDiffInt m c₀ + baseFullDiffInt m c₂ =
        baseFullDiffInt m c₁ + baseFullDiffInt m c₃ := by dsimp [Δ] at h0; omega
    rcases baseFullDiffInt_add_eq hm heq with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact h01 ha
    · exact h30 ha.symm
  have hΔ_lt : |Δ| < (2 ^ (2 * m + 1) : ℤ) := by
    have h1 := abs_baseFullDiffInt_sub_lt hm c₁ c₀
    have h2 := abs_baseFullDiffInt_sub_lt hm c₃ c₂
    have hle := abs_add_le (baseFullDiffInt m c₁ - baseFullDiffInt m c₀)
      (baseFullDiffInt m c₃ - baseFullDiffInt m c₂)
    have hpow : (2 ^ (2 * m + 1) : ℤ) = 2 * (2 ^ (2 * m) : ℤ) := by rw [pow_succ']
    have hsplit : Δ = (baseFullDiffInt m c₁ - baseFullDiffInt m c₀) +
        (baseFullDiffInt m c₃ - baseFullDiffInt m c₂) := by dsimp [Δ]; ring
    rw [← hsplit] at hle; omega
  have hpow2_le : 2 ^ (2 * m + 1) ≤ 2 ^ (2 * m) * (2 ^ (2 * m) + 1) := by
    have : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow _ 2 (by omega)
    rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have hΔP : Δ.natAbs < P :=
    natAbs_lt_of_abs_lt (lt_of_lt_of_le hΔ_lt (by exact_mod_cast le_trans hpow2_le hP))
  by_cases he : Even sec
  · rw [scSectionScale_eq_of_even he, one_mul]; exact intCast_zmod_ne_zero_of_abs_lt hΔ0 hΔP
  · rw [scSectionScale_eq_of_odd he]
    rcases hrep with h2pow | hcop
    · have h2m_pos : (0 : ℤ) < 2 ^ (2 * m) := by positivity
      have hpow4 : (2 ^ (4 * m + 1) : ℤ) = (2 ^ (2 * m) : ℤ) * (2 ^ (2 * m + 1) : ℤ) := by
        rw [← pow_add]; congr 1; omega
      have habs : |(2 ^ (2 * m) : ℤ) * Δ| < (2 ^ (4 * m + 1) : ℤ) := by
        rw [abs_mul, abs_of_pos h2m_pos, hpow4]; exact mul_lt_mul_of_pos_left hΔ_lt h2m_pos
      exact intCast_zmod_ne_zero_of_abs_lt (mul_ne_zero h2m_pos.ne' hΔ0)
        (natAbs_lt_of_abs_lt (lt_of_lt_of_le habs (by exact_mod_cast h2pow)))
    · exact intCast_zmod_mul_ne_zero_of_coprime (k := 2 ^ (2 * m)) hcop hΔ0 hΔP

private theorem sc_fourCycle_sum_ne_zero {m P sec : ℕ} (hm : 3 ≤ m)
    (hP : 2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P) {a b : Fin m ⊕ Fin m} (hab : a ≠ b) :
    ((scSectionScale m sec * (baseFullDiffInt m a - baseFullDiffInt m b) : ℤ) : ZMod P) ≠ 0 := by
  have hs : (1 : ℤ) ≤ scSectionScale m sec ∧ scSectionScale m sec ≤ (2 ^ (2 * m) : ℤ) := by
    have h1 : (1 : ℤ) ≤ 2 ^ (2 * m) := by exact_mod_cast Nat.one_le_pow (2 * m) 2 (by omega)
    by_cases h : Even sec <;>
      simp [scSectionScale_eq_of_even, scSectionScale_eq_of_odd, h] <;> omega
  set Δ := baseFullDiffInt m a - baseFullDiffInt m b
  have hΔ0 : Δ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hab (baseFullDiffInt_injective hm h))
  have hΔ_lt := abs_baseFullDiffInt_sub_lt hm a b
  have : (0 : ℤ) < 2 ^ (2 * m) := by positivity
  have habs : |scSectionScale m sec * Δ| < (2 ^ (2 * m) * (2 ^ (2 * m) + 1) : ℤ) := by
    rw [abs_mul, abs_of_pos (by omega)]; nlinarith [abs_nonneg Δ]
  exact intCast_zmod_ne_zero_of_abs_lt (mul_ne_zero (by omega) hΔ0)
    (natAbs_lt_of_abs_lt (lt_of_lt_of_le habs (by exact_mod_cast hP)))

/-- `(scHX m P n_c).tannerGraph` has no simple 4-cycles for any `3 ≤ m` and
`2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P`. -/
theorem scHX_no_fourCycle {m P n_c : ℕ} (hm : 3 ≤ m)
    (hP : 2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P)
    {u : (Fin n_c × (Fin m ⊕ Fin m) × ZMod P) ⊕ (Fin (n_c + 1) × ZMod P)}
    (w : (scHX m P n_c).tannerGraph.Walk u u) :
    w.IsCycle → w.length ≠ 4 := by
  intro hw hlen4
  obtain ⟨steps, hlen, _, _, hrzero, hzzero, hchain, _, _⟩ := sc_cycle_exists_scSteps w hw
  have hsteps_len : steps.length = 2 := by omega
  rcases steps with _ | ⟨s₀, _ | ⟨s₁, _ | _⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hsteps_len
  all_goals try omega
  have hc0 := hchain 0 (by simp); dsimp at hc0
  cases h0 : s₀.up <;> cases h1 : s₁.up <;>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      SCStep.rowDelta, SCStep.rowOut, SCStep.rowIn, SCStep.intDiff, h0, h1, ite_true, ite_false,
      Bool.false_eq_true] at hrzero hc0 hzzero
  all_goals try omega
  · have hsec : s₁.sec = s₀.sec := Fin.ext (by omega)
    rw [hsec] at hzzero
    exact sc_fourCycle_sum_ne_zero hm hP (sec := s₀.sec.1) (fun h ↦ hc0.2 hsec.symm h)
      (by rw [← hzzero]; congr 1; ring)
  · have hsec : s₁.sec = s₀.sec := Fin.ext (by omega)
    rw [hsec] at hzzero
    exact sc_fourCycle_sum_ne_zero hm hP (sec := s₀.sec.1) (fun h ↦ hc0.2 hsec.symm h)
      (neg_eq_zero.mp (by rw [← hzzero, ← Int.cast_neg]; congr 1; ring))

private theorem sc_eightCycle_same_section {m P n_c : ℕ} (hm : 3 ≤ m)
    (hP : 2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P)
    {u : (Fin n_c × (Fin m ⊕ Fin m) × ZMod P) ⊕ (Fin (n_c + 1) × ZMod P)}
    {w : (scHX m P n_c).tannerGraph.Walk u u} (hw : w.IsCycle) (hlen8 : w.length = 8) :
    ∃ (steps : List (SCStep m P n_c)) (sec : Fin n_c) (c₀ c₁ c₂ c₃ : Fin m ⊕ Fin m),
      (∀ i_c : Fin n_c,
        (∃ col x, Sum.inl (i_c, col, x) ∈ w.support) ↔ ∃ s ∈ steps, s.sec = i_c) ∧
      (∀ s ∈ steps, s.sec = sec) ∧
      c₀ ≠ c₁ ∧ c₃ ≠ c₀ ∧
      ((scSectionScale m sec.1 * ((baseFullDiffInt m c₁ + baseFullDiffInt m c₃) -
        (baseFullDiffInt m c₀ + baseFullDiffInt m c₂)) : ℤ) : ZMod P) = 0 := by
  obtain ⟨steps, hlen, _, _, hrzero, hzzero, hchain, hwrap, hsupp⟩ :=
    sc_cycle_exists_scSteps w hw
  have hsteps_len : steps.length = 4 := by omega
  rcases steps with _ | ⟨s₀, _ | ⟨s₁, _ | ⟨s₂, _ | ⟨s₃, _ | _⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hsteps_len
  all_goals try omega
  have hc0 := hchain 0 (by simp); have hc1 := hchain 1 (by simp)
  have hc2 := hchain 2 (by simp); have hc3 := hwrap (List.cons_ne_nil _ _)
  dsimp at hc0 hc1 hc2 hc3
  cases h0 : s₀.up <;> cases h1 : s₁.up <;> cases h2 : s₂.up <;> cases h3 : s₃.up <;>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      SCStep.rowDelta, SCStep.rowOut, SCStep.rowIn, SCStep.intDiff, h0, h1, h2, h3, ite_true,
      ite_false, Bool.false_eq_true] at hrzero hc0 hc1 hc2 hc3 hzzero
  all_goals try omega
  · have hs12 := Fin.ext hc1.1; have hs30 : s₃.sec = s₀.sec := Fin.ext (by omega)
    rw [hs12, hs30] at hzzero
    exact absurd (by rw [← hzzero]; congr 1; ring) (sc_adj_section_sum_ne_zero hm hP
      (show s₀.sec.1 = s₂.sec.1 + 1 by omega) (hc1.2 hs12) (Ne.symm (hc3.2 hs30)))
  · have hs01 : s₀.sec = s₁.sec := Fin.ext hc0.1
    have hs12 : s₁.sec = s₂.sec := Fin.ext (by omega)
    have hs23 : s₂.sec = s₃.sec := Fin.ext hc2.1
    refine ⟨[s₀, s₁, s₂, s₃], s₀.sec, s₁.col, s₀.col, s₃.col, s₂.col, hsupp,
      fun s hs ↦ by rcases (by simpa using hs : _ ∨ _ ∨ _ ∨ _) with rfl | rfl | rfl | rfl <;>
        simp [hs01, hs12, hs23], Ne.symm (hc0.2 hs01), Ne.symm (hc1.2 hs12),
      by rw [← hs23, ← hs12, ← hs01] at hzzero; rw [← hzzero]; congr 1; ring⟩
  · have hs01 := Fin.ext hc0.1; have hs23 : s₂.sec = s₃.sec := Fin.ext (by omega)
    rw [← hs01, ← hs23] at hzzero
    exact absurd (by rw [← hzzero]; congr 1; ring) (sc_adj_section_sum_ne_zero hm hP
      (show s₂.sec.1 = s₀.sec.1 + 1 by omega) (hc0.2 hs01) (Ne.symm (hc2.2 hs23)))
  · have hs01 : s₀.sec = s₁.sec := Fin.ext (by omega); have hs23 := Fin.ext hc2.1
    rw [hs01, hs23] at hzzero
    exact absurd (by rw [← hzzero]; congr 1; ring) (sc_adj_section_sum_ne_zero hm hP
      (show s₁.sec.1 = s₃.sec.1 + 1 by omega) (hc2.2 hs23) (Ne.symm (hc0.2 hs01)))
  · have hs01 : s₀.sec = s₁.sec := Fin.ext (by omega)
    have hs12 : s₁.sec = s₂.sec := Fin.ext hc1.1
    have hs23 : s₂.sec = s₃.sec := Fin.ext (by omega)
    have hs30 : s₃.sec = s₀.sec := Fin.ext hc3.1
    refine ⟨[s₀, s₁, s₂, s₃], s₀.sec, s₀.col, s₁.col, s₂.col, s₃.col, hsupp,
      fun s hs ↦ by rcases (by simpa using hs : _ ∨ _ ∨ _ ∨ _) with rfl | rfl | rfl | rfl <;>
        simp [hs01, hs12, hs23], hc0.2 hs01, hc3.2 hs30,
      by rw [← hs23, ← hs12, ← hs01] at hzzero; rw [← hzzero]; congr 1; ring⟩
  · have hs12 : s₁.sec = s₂.sec := Fin.ext (by omega)
    have hs30 : s₃.sec = s₀.sec := Fin.ext (by omega)
    rw [hs12, hs30] at hzzero
    exact absurd (by rw [← hzzero]; congr 1; ring) (sc_adj_section_sum_ne_zero hm hP
      (show s₂.sec.1 = s₀.sec.1 + 1 by omega) (hc3.2 hs30) (Ne.symm (hc1.2 hs12)))

/-- Unconditional absence of adjacent-section 8-cycles in `(scHX m P n_c).tannerGraph` for all
`3 ≤ m`, `n_c : ℕ`, and `2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P`. -/
theorem no_adjacentSection8Cycle_scHX {m P n_c : ℕ} (hm : 3 ≤ m)
    (hP : 2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P)
    {u : (Fin n_c × (Fin m ⊕ Fin m) × ZMod P) ⊕ (Fin (n_c + 1) × ZMod P)}
    (w : (scHX m P n_c).tannerGraph.Walk u u) :
    ¬ IsAdjacentSection8Cycle w := by
  intro hadj; rw [isAdjacentSection8Cycle_iff] at hadj
  rcases hadj with ⟨hw, hlen8, i_c, hi, hsupp1, hsupp2⟩
  obtain ⟨steps, sec, _, _, _, _, hsupp, hsec_all, _, _⟩ :=
    sc_eightCycle_same_section hm hP hw hlen8
  obtain ⟨s₁, hs₁mem, hs₁sec⟩ := (hsupp ⟨i_c, Nat.lt_of_succ_lt hi⟩).mp hsupp1
  obtain ⟨s₂, hs₂mem, hs₂sec⟩ := (hsupp ⟨i_c + 1, hi⟩).mp hsupp2
  have h1 : (⟨i_c, Nat.lt_of_succ_lt hi⟩ : Fin n_c) = sec := hs₁sec.symm.trans (hsec_all s₁ hs₁mem)
  have h2 : (⟨i_c + 1, hi⟩ : Fin n_c) = sec := hs₂sec.symm.trans (hsec_all s₂ hs₂mem)
  have h12 : i_c = i_c + 1 := congrArg Fin.val (h1.trans h2.symm)
  omega

/-- Under `2 ^ (4 * m + 1) ≤ P ∨ Nat.Coprime P (2 ^ (2 * m))`, `(scHX m P n_c).tannerGraph` has no
simple 8-cycles for `3 ≤ m` and `2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P`. -/
theorem scHX_no_eightCycle_of_repaired {m P n_c : ℕ} (hm : 3 ≤ m)
    (hP : 2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P)
    (hrep : 2 ^ (4 * m + 1) ≤ P ∨ Nat.Coprime P (2 ^ (2 * m)))
    {u : (Fin n_c × (Fin m ⊕ Fin m) × ZMod P) ⊕ (Fin (n_c + 1) × ZMod P)}
    (w : (scHX m P n_c).tannerGraph.Walk u u) :
    w.IsCycle → w.length ≠ 8 := by
  intro hw hlen8
  obtain ⟨_, sec, c₀, c₁, c₂, c₃, _, _, h01, h30, hsum⟩ :=
    sc_eightCycle_same_section hm hP hw hlen8
  exact sc_same_section_eight_sum_ne_zero hm hP hrep h01 h30 hsum

/-- Every simple cycle in `(scHX m P n_c).tannerGraph` has length `≥ 12` under the repaired
condition. -/
theorem scHX_twelve_le_length_of_isCycle {m P n_c : ℕ} (hm : 3 ≤ m)
    (hP : 2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P)
    (hrep : 2 ^ (4 * m + 1) ≤ P ∨ Nat.Coprime P (2 ^ (2 * m)))
    {u : (Fin n_c × (Fin m ⊕ Fin m) × ZMod P) ⊕ (Fin (n_c + 1) × ZMod P)}
    {w : (scHX m P n_c).tannerGraph.Walk u u} (hw : w.IsCycle) :
    12 ≤ w.length := by
  obtain ⟨_, _, _, h4dvd, _⟩ := sc_cycle_exists_scSteps w hw
  have h3 := hw.three_le_length
  have hne4 := scHX_no_fourCycle hm hP w hw
  have hne8 := scHX_no_eightCycle_of_repaired hm hP hrep w hw
  rcases h4dvd with ⟨k, hk⟩; omega

/-- The extended girth of `(scHX m P n_c).tannerGraph` is at least `12` under the repaired
condition. -/
theorem scHX_twelve_le_egirth {m P n_c : ℕ} (hm : 3 ≤ m)
    (hP : 2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P)
    (hrep : 2 ^ (4 * m + 1) ≤ P ∨ Nat.Coprime P (2 ^ (2 * m))) :
    (12 : ℕ∞) ≤ (scHX m P n_c).tannerGraph.egirth := by
  rw [SimpleGraph.le_egirth]; intro a w hw
  exact_mod_cast scHX_twelve_le_length_of_isCycle hm hP hrep hw

end CycleExclusions

/-! ### 6. Counterexample at `P = P₁`, Explicit 12-Cycle, and Repaired Girth-12 Theorems -/

section Counterexample

private theorem scHX_adj_rl {m P n_c : ℕ} {c : Fin (n_c + 1) × ZMod P}
    {v : Fin n_c × (Fin m ⊕ Fin m) × ZMod P}
    (h : (c.1.1 = v.1.1 ∧ c.2 = v.2.2 + ((scSectionShiftNat m v.1.1 0 v.2.1 : ℕ) : ZMod P)) ∨
      (c.1.1 = v.1.1 + 1 ∧ c.2 = v.2.2 + ((scSectionShiftNat m v.1.1 1 v.2.1 : ℕ) : ZMod P))) :
    (scHX m P n_c).tannerGraph.Adj (.inr c) (.inl v) :=
  (scHX_tannerGraph_adj_inr_inl c v).mpr h

private theorem scShift3_val (j : Fin 2) (col : Fin 3 ⊕ Fin 3) :
    scSectionShiftNat 3 1 j col = match j, col with
      | 0, .inl l => 2 ^ (6 + l.1)
      | 0, .inr l => 2 ^ (9 + l.1)
      | 1, .inl l => 2 ^ (6 + if l.1 = 0 then 2 else l.1 - 1)
      | 1, .inr l => 2 ^ (9 + if l.1 = 0 then 2 else l.1 - 1) := by
  fin_cases j <;> rcases col with l | l <;> simp [scSectionShiftNat]

private theorem scHX_counterexample_P1_eq : 4160 = 2 ^ (2 * 3) * (2 ^ (2 * 3) + 1) := by decide

/-- Genuine simple 8-cycle inside odd coupling section `1` of `(scHX 3 4160 2).tannerGraph`. -/
theorem exists_eightCycle_scHX_counterexample :
    ∃ u, ∃ w : (scHX 3 4160 2).tannerGraph.Walk u u, w.IsCycle ∧ w.length = 8 := by
  let c₀ : Fin 3 × ZMod 4160 := (1, 0); let c₁ : Fin 3 × ZMod 4160 := (2, -64)
  let c₂ : Fin 3 × ZMod 4160 := (1, -1600); let c₃ : Fin 3 × ZMod 4160 := (2, -2624)
  let v₀ : Fin 2 × (Fin 3 ⊕ Fin 3) × ZMod 4160 := (1, .inl 1, -128)
  let v₁ : Fin 2 × (Fin 3 ⊕ Fin 3) × ZMod 4160 := (1, .inr 0, -2112)
  let v₂ : Fin 2 × (Fin 3 ⊕ Fin 3) × ZMod 4160 := (1, .inr 2, -3648)
  let v₃ : Fin 2 × (Fin 3 ⊕ Fin 3) × ZMod 4160 := (1, .inr 0, -4672)
  have rl {c : Fin 3 × ZMod 4160} {col x j} (h1 : c.1.1 = 1 + j.1)
      (h2 : c.2 = x + ((scSectionShiftNat 3 1 j col : ℕ) : ZMod 4160)) :
      (scHX 3 4160 2).tannerGraph.Adj (.inr c) (.inl (1, col, x)) := by
    fin_cases j
    · exact scHX_adj_rl (Or.inl ⟨h1, h2⟩)
    · exact scHX_adj_rl (Or.inr ⟨h1, h2⟩)
  let p : (scHX 3 4160 2).tannerGraph.Walk (.inl v₀) (.inr c₀) :=
    Walk.cons (v := .inr c₁) (rl (j := 1) rfl (by rw [scShift3_val]; decide)).symm <|
    Walk.cons (v := .inl v₁) (rl (j := 1) rfl (by rw [scShift3_val]; decide)) <|
    Walk.cons (v := .inr c₂) (rl (j := 0) rfl (by rw [scShift3_val]; decide)).symm <|
    Walk.cons (v := .inl v₂) (rl (j := 0) rfl (by rw [scShift3_val]; decide)) <|
    Walk.cons (v := .inr c₃) (rl (j := 1) rfl (by rw [scShift3_val]; decide)).symm <|
    Walk.cons (v := .inl v₃) (rl (j := 1) rfl (by rw [scShift3_val]; decide)) <|
    Walk.cons (v := .inr c₀) (rl (j := 0) rfl (by rw [scShift3_val]; decide)).symm .nil
  refine ⟨.inr c₀, Walk.cons (rl (j := 0) rfl (by rw [scShift3_val]; decide)) p, ?_, rfl⟩
  rw [Walk.cons_isCycle_iff, Walk.isPath_def]
  simp only [p, c₀, v₀, c₁, v₁, c₂, v₂, c₃, v₃, Walk.support_cons, Walk.support_nil,
    Walk.edges_cons, Walk.edges_nil]
  exact ⟨by decide, by decide⟩

/-- At `m = 3`, `n_c = 2`, `P = 4160 = P₁`, the Tanner graph of `scHX 3 4160 2` has girth `≤ 8`.
-/
theorem scHX_counterexample_girth_le_eight : (scHX 3 4160 2).tannerGraph.girth ≤ 8 := by
  obtain ⟨u, w, hw, hlen⟩ := exists_eightCycle_scHX_counterexample
  exact hlen ▸ hw.girth_le_length

/-- At `m = 3`, `n_c = 2`, `P = 4160 = P₁`, `(scHX 3 4160 2).tannerGraph.girth ≠ 12`. -/
theorem scHX_counterexample_girth_ne_twelve : (scHX 3 4160 2).tannerGraph.girth ≠ 12 := by
  have h := scHX_counterexample_girth_le_eight; omega

/-- At `m = 3`, `n_c = 2`, `P = 4160 = P₁`, `(scHZ 3 4160 2).tannerGraph.girth ≠ 12`. -/
theorem scHZ_counterexample_girth_ne_twelve : (scHZ 3 4160 2).tannerGraph.girth ≠ 12 := by
  rw [← scHX_tannerGraph_girth_eq_scHZ]; exact scHX_counterexample_girth_ne_twelve

/-- Bundled counterexample at `m = 3` (`L = 6`), `n_c = 2`, `P = P₁ = 4160`: `P₁` satisfies
`P ≥ P₁`, yet both `scHX` and `scHZ` contain a simple 8-cycle and have girth strictly less than
`12`. -/
theorem not_girth_twelve_scHX_counterexample :
    4160 = 2 ^ (2 * 3) * (2 ^ (2 * 3) + 1) ∧
    (∃ u, ∃ w : (scHX 3 4160 2).tannerGraph.Walk u u, w.IsCycle ∧ w.length = 8) ∧
    (scHX 3 4160 2).tannerGraph.girth ≤ 8 ∧
    (scHX 3 4160 2).tannerGraph.girth ≠ 12 ∧
    (scHZ 3 4160 2).tannerGraph.girth ≠ 12 :=
  ⟨scHX_counterexample_P1_eq, exists_eightCycle_scHX_counterexample,
    scHX_counterexample_girth_le_eight, scHX_counterexample_girth_ne_twelve,
    scHZ_counterexample_girth_ne_twelve⟩

end Counterexample

section ExplicitTwelveCycle

private theorem natCast_zmod_ne_zero_of_lt {P k : ℕ} (hk0 : 0 < k) (hkP : k < P) :
    (k : ZMod P) ≠ 0 := by
  simpa using intCast_zmod_ne_zero_of_abs_lt (P := P) (z := (k : ℤ))
    (by exact_mod_cast hk0.ne') (by simpa using hkP)

private theorem nodup_interleave {α β : Type*} {a₀ a₁ a₂ a₃ a₄ a₅ : α} {b₀ b₁ b₂ b₃ b₄ b₅ : β}
    (ha : [a₀, a₁, a₂, a₃, a₄, a₅].Nodup) (hb : [b₁, b₂, b₃, b₄, b₅, b₀].Nodup) :
    [Sum.inl a₀, Sum.inr b₁, Sum.inl a₁, Sum.inr b₂, Sum.inl a₂, Sum.inr b₃,
     Sum.inl a₃, Sum.inr b₄, Sum.inl a₄, Sum.inr b₅, Sum.inl a₅, Sum.inr b₀].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, false_or, not_false_eq_true, true_and] at ha hb ⊢
  tauto

/-- For all `3 ≤ m`, `1 ≤ n_c`, and `2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P`, section `0` of
`(scHX m P n_c).tannerGraph` contains an explicit simple 12-cycle. -/
theorem scHX_exists_twelveCycle {m P n_c : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n_c)
    (hP : 2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P) :
    ∃ u, ∃ w : (scHX m P n_c).tannerGraph.Walk u u, w.IsCycle ∧ w.length = 12 := by
  let i₀ : Fin n_c := ⟨0, hn⟩
  let r₀ : Fin (n_c + 1) := ⟨0, by omega⟩; let r₁ : Fin (n_c + 1) := ⟨1, by omega⟩
  let l₀ : Fin m := ⟨0, by omega⟩; let l₁ : Fin m := ⟨1, by omega⟩; let l₂ : Fin m := ⟨2, by omega⟩
  let M : ZMod P := ((2 ^ (m - 1) : ℕ) : ZMod P)
  let c₀ : Fin (n_c + 1) × ZMod P := (r₀, 0); let c₁ : Fin (n_c + 1) × ZMod P := (r₁, M - 1)
  let c₂ : Fin (n_c + 1) × ZMod P := (r₀, M); let c₃ : Fin (n_c + 1) × ZMod P := (r₁, M - 2)
  let c₄ : Fin (n_c + 1) × ZMod P := (r₀, -1); let c₅ : Fin (n_c + 1) × ZMod P := (r₁, -2)
  let v₀ : Fin n_c × (Fin m ⊕ Fin m) × ZMod P := (i₀, .inl l₀, -1)
  let v₁ : Fin n_c × (Fin m ⊕ Fin m) × ZMod P := (i₀, .inl l₁, M - 2)
  let v₂ : Fin n_c × (Fin m ⊕ Fin m) × ZMod P := (i₀, .inl l₂, M - 4)
  let v₃ : Fin n_c × (Fin m ⊕ Fin m) × ZMod P := (i₀, .inl l₀, -2)
  let v₄ : Fin n_c × (Fin m ⊕ Fin m) × ZMod P := (i₀, .inl l₁, -3)
  let v₅ : Fin n_c × (Fin m ⊕ Fin m) × ZMod P := (i₀, .inl l₂, -4)
  have hs0 (l : Fin m) :
      ((scSectionShiftNat m 0 0 (.inl l) : ℕ) : ZMod P) = ((2 ^ l.1 : ℕ) : ZMod P) := by
    simp [scSectionShiftNat, scSectionOffset_of_even]
  have hs10 : ((scSectionShiftNat m 0 1 (.inl l₀) : ℕ) : ZMod P) = M := by
    simp [scSectionShiftNat, scSectionOffset_of_even, val_cyclicPred, l₀, M]
  have hs11 : ((scSectionShiftNat m 0 1 (.inl l₁) : ℕ) : ZMod P) = 1 := by
    simp [scSectionShiftNat, scSectionOffset_of_even, val_cyclicPred, l₁]
  have hs12 : ((scSectionShiftNat m 0 1 (.inl l₂) : ℕ) : ZMod P) = 2 := by
    simp [scSectionShiftNat, scSectionOffset_of_even, val_cyclicPred, l₂]
  have rl0 {c v} (h1 : c.1.1 = v.1.1)
      (h2 : c.2 = v.2.2 + ((scSectionShiftNat m v.1.1 0 v.2.1 : ℕ) : ZMod P)) :=
    scHX_adj_rl (m := m) (P := P) (n_c := n_c) (c := c) (v := v) (Or.inl ⟨h1, h2⟩)
  have rl1 {c v} (h1 : c.1.1 = v.1.1 + 1)
      (h2 : c.2 = v.2.2 + ((scSectionShiftNat m v.1.1 1 v.2.1 : ℕ) : ZMod P)) :=
    scHX_adj_rl (m := m) (P := P) (n_c := n_c) (c := c) (v := v) (Or.inr ⟨h1, h2⟩)
  let w : (scHX m P n_c).tannerGraph.Walk (.inr c₀) (.inr c₀) :=
    Walk.cons (v := .inl v₀) (rl0 rfl (by dsimp [c₀, v₀, i₀]; rw [hs0 l₀]; norm_num [l₀])) <|
    Walk.cons (v := .inr c₁) (rl1 rfl (by dsimp [c₁, v₀, i₀]; rw [hs10]; ring)).symm <|
    Walk.cons (v := .inl v₁) (rl1 rfl (by dsimp [c₁, v₁, i₀]; rw [hs11]; ring)) <|
    Walk.cons (v := .inr c₂) (rl0 rfl (by dsimp [c₂, v₁, i₀]; rw [hs0 l₁]; norm_num [l₁])).symm <|
    Walk.cons (v := .inl v₂) (rl0 rfl (by dsimp [c₂, v₂, i₀]; rw [hs0 l₂]; norm_num [l₂])) <|
    Walk.cons (v := .inr c₃) (rl1 rfl (by dsimp [c₃, v₂, i₀]; rw [hs12]; ring)).symm <|
    Walk.cons (v := .inl v₃) (rl1 rfl (by dsimp [c₃, v₃, i₀]; rw [hs10]; ring)) <|
    Walk.cons (v := .inr c₄) (rl0 rfl (by dsimp [c₄, v₃, i₀]; rw [hs0 l₀]; norm_num [l₀])).symm <|
    Walk.cons (v := .inl v₄) (rl0 rfl (by dsimp [c₄, v₄, i₀]; rw [hs0 l₁]; norm_num [l₁])) <|
    Walk.cons (v := .inr c₅) (rl1 rfl (by dsimp [c₅, v₄, i₀]; rw [hs11]; ring)).symm <|
    Walk.cons (v := .inl v₅) (rl1 rfl (by dsimp [c₅, v₅, i₀]; rw [hs12]; ring)) <|
    Walk.cons (v := .inr c₀) (rl0 rfl (by dsimp [c₀, v₅, i₀]; rw [hs0 l₂]; norm_num [l₂])).symm .nil
  refine ⟨.inr c₀, w, ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
  refine ⟨?_, by simp [w]⟩
  have hm1_ge : 4 ≤ 2 ^ (m - 1) := by
    simpa using Nat.pow_le_pow_right (n := 2) (by omega) (show 2 ≤ m - 1 by omega)
  have hm1_lt : 2 ^ (m - 1) + 1 ≤ 2 ^ (2 * m) := by
    have := Nat.pow_lt_pow_right (by omega : 1 < 2) (show m - 1 < 2 * m by omega); omega
  have hP_gt : 2 ^ (2 * m) < P := by
    have : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow (2 * m) 2 (by omega); nlinarith
  have h1ne : (1 : ZMod P) ≠ 0 := by
    simpa using natCast_zmod_ne_zero_of_lt (P := P) (k := 1) (by omega) (by omega)
  have hMne : M ≠ 0 := natCast_zmod_ne_zero_of_lt (P := P) (k := 2 ^ (m - 1)) (by omega) (by omega)
  have hM1ne : M + 1 ≠ 0 := by
    simpa [M] using natCast_zmod_ne_zero_of_lt (P := P) (k := 2 ^ (m - 1) + 1) (by omega) (by omega)
  have hl01 : l₀ ≠ l₁ := by simp [Fin.ext_iff, l₀, l₁]
  have hl02 : l₀ ≠ l₂ := by simp [Fin.ext_iff, l₀, l₂]
  have hl12 : l₁ ≠ l₂ := by simp [Fin.ext_iff, l₁, l₂]
  have hr01 : r₀ ≠ r₁ := by simp [Fin.ext_iff, r₀, r₁]
  have hnv : [v₀, v₁, v₂, v₃, v₄, v₅].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Prod.mk.injEq, Sum.inl.injEq, true_and, and_true, List.nodup_nil, not_false_eq_true,
      v₀, v₁, v₂, v₃, v₄, v₅]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      intro h <;> first
      | exact hl01 h.1 | exact hl01 h.1.symm | exact hl02 h.1 | exact hl02 h.1.symm
      | exact hl12 h.1 | exact hl12 h.1.symm | exact h1ne (by linear_combination h)
      | exact hM1ne (by linear_combination h) | exact hMne (by linear_combination h)
  have hnc : [c₁, c₂, c₃, c₄, c₅, c₀].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Prod.mk.injEq, true_and, and_true, List.nodup_nil, not_false_eq_true,
      c₀, c₁, c₂, c₃, c₄, c₅]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      intro h <;> first
      | exact hr01 h.1 | exact hr01 h.1.symm | exact h1ne (by linear_combination h)
      | exact h1ne (by linear_combination -h) | exact hM1ne (by linear_combination h)
      | exact hMne (by linear_combination h)
  exact nodup_interleave hnv hnc

end ExplicitTwelveCycle

section GirthTwelveTheorems

private theorem two_pow_mul_succ_le_two_pow_four_m_add_one (m : ℕ) :
    2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ 2 ^ (4 * m + 1) := by
  have h4 : 2 ^ (2 * m) ≤ 2 ^ (4 * m) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsq : 2 ^ (2 * m) * 2 ^ (2 * m) = 2 ^ (4 * m) := by rw [← pow_add]; congr 1; omega
  rw [mul_add, mul_one, hsq, pow_succ']; omega

/-- Sharp repaired extended girth `12` for `(scHX m P n_c).tannerGraph`. -/
theorem scHX_tannerGraph_egirth_eq_twelve {m P n_c : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n_c)
    (hP : 2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P)
    (hrep : 2 ^ (4 * m + 1) ≤ P ∨ Nat.Coprime P (2 ^ (2 * m))) :
    (scHX m P n_c).tannerGraph.egirth = 12 := by
  obtain ⟨u, w, hw, hlen⟩ := scHX_exists_twelveCycle hm hn hP
  exact le_antisymm (by simpa [hlen] using hw.egirth_le_length) (scHX_twelve_le_egirth hm hP hrep)

/-- Sharp repaired extended girth `12` for `(scHZ m P n_c).tannerGraph`. -/
theorem scHZ_tannerGraph_egirth_eq_twelve {m P n_c : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n_c)
    (hP : 2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P)
    (hrep : 2 ^ (4 * m + 1) ≤ P ∨ Nat.Coprime P (2 ^ (2 * m))) :
    (scHZ m P n_c).tannerGraph.egirth = 12 := by
  rw [← scHX_tannerGraph_egirth_eq_scHZ]; exact scHX_tannerGraph_egirth_eq_twelve hm hn hP hrep

/-- Sharp repaired girth-`12` theorem for `(scHX m P n_c).tannerGraph`: for `3 ≤ m`, `1 ≤ n_c`,
`2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P`, and `2 ^ (4 * m + 1) ≤ P ∨ Nat.Coprime P (2 ^ (2 * m))`,
the girth equals `12`. -/
theorem scHX_tannerGraph_girth_eq_twelve {m P n_c : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n_c)
    (hP : 2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P)
    (hrep : 2 ^ (4 * m + 1) ≤ P ∨ Nat.Coprime P (2 ^ (2 * m))) :
    (scHX m P n_c).tannerGraph.girth = 12 := by
  obtain ⟨u, w, hw, hlen⟩ := scHX_exists_twelveCycle hm hn hP
  obtain ⟨a, w', hw', hg⟩ := SimpleGraph.exists_girth_eq_length.mpr (fun ha ↦ ha w hw)
  have := hlen ▸ hw.girth_le_length
  have := hg ▸ scHX_twelve_le_length_of_isCycle hm hP hrep hw'
  omega

/-- Sharp repaired girth-`12` theorem for `(scHZ m P n_c).tannerGraph`. -/
theorem scHZ_tannerGraph_girth_eq_twelve {m P n_c : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n_c)
    (hP : 2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P)
    (hrep : 2 ^ (4 * m + 1) ≤ P ∨ Nat.Coprime P (2 ^ (2 * m))) :
    (scHZ m P n_c).tannerGraph.girth = 12 := by
  rw [← scHX_tannerGraph_girth_eq_scHZ]; exact scHX_tannerGraph_girth_eq_twelve hm hn hP hrep

/-- Girth `12` for `(scHX m P n_c).tannerGraph` under the threshold `2 ^ (4 * m + 1) ≤ P`. -/
theorem scHX_girth_eq_twelve_of_two_pow_le {m P n_c : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n_c)
    (hP : 2 ^ (4 * m + 1) ≤ P) : (scHX m P n_c).tannerGraph.girth = 12 :=
  scHX_tannerGraph_girth_eq_twelve hm hn
    (le_trans (two_pow_mul_succ_le_two_pow_four_m_add_one m) hP) (Or.inl hP)

/-- Girth `12` for `(scHZ m P n_c).tannerGraph` under `2 ^ (4 * m + 1) ≤ P`. -/
theorem scHZ_girth_eq_twelve_of_two_pow_le {m P n_c : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n_c)
    (hP : 2 ^ (4 * m + 1) ≤ P) : (scHZ m P n_c).tannerGraph.girth = 12 := by
  rw [← scHX_tannerGraph_girth_eq_scHZ]; exact scHX_girth_eq_twelve_of_two_pow_le hm hn hP

/-- Girth `12` for `(scHX m P n_c).tannerGraph` whenever `2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P` and
`P` is odd. -/
theorem scHX_girth_eq_twelve_of_odd {m P n_c : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n_c)
    (hP : 2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P) (hodd : Odd P) :
    (scHX m P n_c).tannerGraph.girth = 12 :=
  scHX_tannerGraph_girth_eq_twelve hm hn hP
    (Or.inr (Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hodd)))

/-- Girth `12` for `(scHZ m P n_c).tannerGraph` whenever `2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P` and
`P` is odd. -/
theorem scHZ_girth_eq_twelve_of_odd {m P n_c : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n_c)
    (hP : 2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P) (hodd : Odd P) :
    (scHZ m P n_c).tannerGraph.girth = 12 := by
  rw [← scHX_tannerGraph_girth_eq_scHZ]; exact scHX_girth_eq_twelve_of_odd hm hn hP hodd

/-- Absence of adjacent-section 8-cycles restated in terms of even `L ≥ 6` (`m = L / 2`). -/
theorem scHX_no_adjacentSection8Cycle_of_even {L P n_c : ℕ} (hL : Even L) (hL6 : 6 ≤ L)
    (hP : 2 ^ L * (2 ^ L + 1) ≤ P)
    {u : (Fin n_c × (Fin (L / 2) ⊕ Fin (L / 2)) × ZMod P) ⊕ (Fin (n_c + 1) × ZMod P)}
    (w : (scHX (L / 2) P n_c).tannerGraph.Walk u u) : ¬ IsAdjacentSection8Cycle w := by
  obtain ⟨k, rfl⟩ := hL
  exact no_adjacentSection8Cycle_scHX (by omega)
    (by rwa [show 2 * ((k + k) / 2) = k + k by omega]) w

/-- Girth `12` for `(scHX (L / 2) P n_c).tannerGraph` for even `L ≥ 6`, `1 ≤ n_c`, and
`2 ^ (2 * L + 1) ≤ P`. -/
theorem scHX_girth_eq_twelve_of_even_two_pow_le {L P n_c : ℕ} (hL : Even L) (hL6 : 6 ≤ L)
    (hn : 1 ≤ n_c) (hP : 2 ^ (2 * L + 1) ≤ P) : (scHX (L / 2) P n_c).tannerGraph.girth = 12 := by
  obtain ⟨k, rfl⟩ := hL
  exact scHX_girth_eq_twelve_of_two_pow_le (by omega) hn
    (by rwa [show 4 * ((k + k) / 2) + 1 = 2 * (k + k) + 1 by omega])

/-- Girth `12` for `(scHZ (L / 2) P n_c).tannerGraph` for even `L ≥ 6`, `1 ≤ n_c`, and
`2 ^ (2 * L + 1) ≤ P`. -/
theorem scHZ_girth_eq_twelve_of_even_two_pow_le {L P n_c : ℕ} (hL : Even L) (hL6 : 6 ≤ L)
    (hn : 1 ≤ n_c) (hP : 2 ^ (2 * L + 1) ≤ P) : (scHZ (L / 2) P n_c).tannerGraph.girth = 12 := by
  rw [← scHX_tannerGraph_girth_eq_scHZ]; exact scHX_girth_eq_twelve_of_even_two_pow_le hL hL6 hn hP

/-- Girth `12` for `(scHX (L / 2) P n_c).tannerGraph` for even `L ≥ 6`, `1 ≤ n_c`,
`2 ^ L * (2 ^ L + 1) ≤ P`, and `Odd P`. -/
theorem scHX_girth_eq_twelve_of_even_odd {L P n_c : ℕ} (hL : Even L) (hL6 : 6 ≤ L) (hn : 1 ≤ n_c)
    (hP : 2 ^ L * (2 ^ L + 1) ≤ P) (hodd : Odd P) :
    (scHX (L / 2) P n_c).tannerGraph.girth = 12 := by
  obtain ⟨k, rfl⟩ := hL
  exact scHX_girth_eq_twelve_of_odd (by omega) hn
    (by rwa [show 2 * ((k + k) / 2) = k + k by omega]) hodd

/-- Girth `12` for `(scHZ (L / 2) P n_c).tannerGraph` for even `L ≥ 6`, `1 ≤ n_c`,
`2 ^ L * (2 ^ L + 1) ≤ P`, and `Odd P`. -/
theorem scHZ_girth_eq_twelve_of_even_odd {L P n_c : ℕ} (hL : Even L) (hL6 : 6 ≤ L) (hn : 1 ≤ n_c)
    (hP : 2 ^ L * (2 ^ L + 1) ≤ P) (hodd : Odd P) :
    (scHZ (L / 2) P n_c).tannerGraph.girth = 12 := by
  rw [← scHX_tannerGraph_girth_eq_scHZ]; exact scHX_girth_eq_twelve_of_even_odd hL hL6 hn hP hodd

/-- Each coupling section `(scLeftShifts m P i_c, scRightShifts m P i_c)` satisfies
`FiniteFieldExtCondition` unconditionally for all `3 ≤ m` and `2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P`.
-/
theorem scSection_finiteFieldExtCondition {m P i_c : ℕ} (hm : 3 ≤ m)
    (hP : 2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P) :
    FiniteFieldExtCondition
      (fun l ↦ cpmPerm (scLeftShifts m P i_c l))
      (fun l ↦ cpmPerm (scRightShifts m P i_c l)) := by
  by_cases he : Even i_c
  · have hf : (fun l : Fin m ↦ cpmPerm (scLeftShifts m P i_c l)) =
        (fun l ↦ cpmPerm (powTwoLeftShifts m P l)) := by
      funext l; simp [scLeftShifts_apply, powTwoLeftShifts_apply, scSectionOffset_of_even he]
    have hg : (fun l : Fin m ↦ cpmPerm (scRightShifts m P i_c l)) =
        (fun l ↦ cpmPerm (powTwoRightShifts m P l)) := by
      funext l; simp [scRightShifts_apply, powTwoRightShifts_apply, scSectionOffset_of_even he]
    rw [hf, hg]
    exact quantum_finiteFieldExtCondition hm
      (le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hP)
  · rw [finiteFieldExtCondition_iff]; intro l l' hne k k' x h
    simp only [cpmPerm_apply, scLeftShifts_apply, scRightShifts_apply,
      scSectionOffset_of_odd he] at h
    set a := (cyclicSub l k.1).1; set b := m + (cyclicNegAdd k'.1 l).1
    set a' := (cyclicSub l' k.1).1; set b' := m + (cyclicNegAdd k'.1 l').1
    have hexp (u v : ℕ) : ((2 ^ (2 * m + m + v) : ℕ) : ZMod P) + ((2 ^ (2 * m + u) : ℕ) : ZMod P) =
        ((2 ^ (2 * m) * (2 ^ u + 2 ^ (m + v)) : ℕ) : ZMod P) := by
      rw [Nat.mul_add, ← pow_add, ← pow_add, add_assoc (2 * m) m v]; push_cast; ring
    have hcast : ((2 ^ (2 * m) * (2 ^ a + 2 ^ b) : ℕ) : ZMod P) =
        ((2 ^ (2 * m) * (2 ^ a' + 2 ^ b') : ℕ) : ZMod P) := by
      rw [← hexp, ← hexp]; exact add_left_cancel (show x + _ = x + _ by simpa [add_assoc] using h)
    have ha_lt : a < m := (cyclicSub l k.1).2; have ha'_lt : a' < m := (cyclicSub l' k.1).2
    have hb_lt : b < 2 * m := by have := (cyclicNegAdd k'.1 l).2; omega
    have hb'_lt : b' < 2 * m := by have := (cyclicNegAdd k'.1 l').2; omega
    have hltP (u v : ℕ) (hu : u < m) (hv : v < 2 * m) : 2 ^ (2 * m) * (2 ^ u + 2 ^ v) < P := by
      have h1 : 2 ^ u < 2 ^ (2 * m - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      have h2 : 2 ^ v ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2m : 2 ^ (2 * m - 1) + 2 ^ (2 * m - 1) = 2 ^ (2 * m) := by
        conv_rhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ, mul_two]
      exact lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_left (show 2 ^ u + 2 ^ v < 2 ^ (2 * m) by omega) (by positivity))
        (le_trans (Nat.mul_le_mul_left _ (by omega)) hP)
    have hmodP := (ZMod.natCast_eq_natCast_iff' _ _ P).mp hcast
    rw [Nat.mod_eq_of_lt (hltP a b ha_lt hb_lt), Nat.mod_eq_of_lt (hltP a' b' ha'_lt hb'_lt)]
      at hmodP
    have hnat : 2 ^ a + 2 ^ b = 2 ^ a' + 2 ^ b' := Nat.mul_left_cancel (by positivity) hmodP
    have hmod (u v : ℕ) (hu : u < m) (hv : m ≤ v) : (2 ^ u + 2 ^ v) % 2 ^ m = 2 ^ u := by
      rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp (Nat.pow_dvd_pow 2 hv), add_zero,
        Nat.mod_mod, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hu)]
    have ha_eq : a = a' := Nat.pow_right_injective (a := 2) (by omega)
      ((hmod a b ha_lt (Nat.le_add_right m _)).symm.trans
        (hnat ▸ hmod a' b' ha'_lt (Nat.le_add_right m _)))
    have hl_zmod := congrArg (fun z : Fin m ↦ (z.1 : ZMod m))
      (Fin.ext ha_eq : cyclicSub l k.1 = cyclicSub l' k.1)
    rw [natCast_cyclicSub, natCast_cyclicSub] at hl_zmod
    exact hne (fin_eq_of_natCast_eq (sub_left_inj.mp hl_zmod))

end GirthTwelveTheorems

end Papers.arxiv_2501_13444
