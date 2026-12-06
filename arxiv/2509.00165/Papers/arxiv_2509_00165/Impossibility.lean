module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Türkü Özlüm Çelik, Pierre A. Haas,
   Georgy Scholten, Kexin Wang, Giulio Zucal, "Strata of Ecological Coexistence via
   Grassmannians", arXiv:2509.00165, https://arxiv.org/abs/2509.00165. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00165.MaskGP3

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Impossible Ecologies in Dimensions 3 and 4 (Examples 3.5, 5.2 & Section 5)

This module formalizes the concrete impossibility theorems and explicit examples of Sections 3 and 5
of `arXiv:2509.00165` (`main_update.tex`):

1. **Example 3.5 (`ex:n_3Continued`, Eq. (20), L561–632)**: explicit formulas for all 20 Plücker
   coordinates of `[diag(a) | B]` in `Gr(3, 6)`, the three `n = 3` feasibility identities, the
   16-entry partial sign table for `obligateMutualism3`, the repaired GP3 propagation from
   `χ_{456} = +` (`χ_{156} = -`, `χ_{246} = +`, `χ_{345} = -`), and the Grassmannian impossibility
   certificate `no_validSignCompletion_obligateMutualism3`.
2. **Theorem 5.1 (`thm:impossible4`, Figure 2 `fig:n4impossible`, L834–839)**: verified bitmask
   refutation trees certifying that all three boxed symmetric `n = 4` ecological networks
   (`fig2Boxed1`, `fig2Boxed2`, `fig2Boxed3`) have no valid sign completions and are impossible
   ecologies (`thm_impossible4`).
3. **Unboxed symmetric `n = 4` patterns (Section 5, L845)**: explicit valid sign completions for
   `fig2Unboxed1` and `fig2Unboxed2`, proving that the Grassmannian completion constraints alone do
   not eliminate them.
4. **The four impossible `n = 3` ecologies & Example 5.2 (`Ex:N3Continued_second`, L842–843,
   L1050–1115)**:
   - `obligateMutualism3` and `compTwoObligateMutualists3`: zero valid sign completions.
   - `facultativePredation3`: unique valid sign completion matching the 20-entry table in L1057–1060
     together with the exact Plücker rewrite identities (L1101–1112) and impossibility proof.
   - `obligateCyclicPredation3`: unique valid sign completion and algebraic impossibility proof.
-/

public section

namespace Papers.arxiv_2509_00165

/-! ### 1. Explicit `n = 3` Plücker Coordinates and Obligate Mutualism -/

section Example3_5

/-- Construct a `PluckerBasis 3` from three 0-indexed column indices in `Fin 6`. -/
@[expose]
def basis3 (i j k : Fin 6) (h : ({i, j, k} : Finset (Fin 6)).card = 3 := by decide) :
    PluckerBasis 3 := ⟨{i, j, k}, h⟩

/-- The `(i, j)` `2 × 2` minor `B_{ij}` obtained by deleting row `i` and column `j` of a `3 × 3`
matrix `B`. -/
def minor2 (B : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) : ℝ :=
  (B.submatrix (Fin.succAbove i) (Fin.succAbove j)).det

theorem minor2_eq (B : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    minor2 B i j =
      B (i.succAbove 0) (j.succAbove 0) * B (i.succAbove 1) (j.succAbove 1) -
      B (i.succAbove 0) (j.succAbove 1) * B (i.succAbove 1) (j.succAbove 0) := by
  simp [minor2, Matrix.det_fin_two]

private lemma basis3_emb_eq {i j k : Fin 6} (hij : i < j) (hjk : j < k)
    (h : ({i, j, k} : Finset (Fin 6)).card = 3) :
    ((basis3 i j k h).emb : Fin 3 → Fin 6) = ![i, j, k] := by
  have hmono : StrictMono (![i, j, k] : Fin 3 → Fin 6) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | exact hij | exact hjk |
      exact lt_trans hij hjk
  have hmem : ∀ r : Fin 3, ![i, j, k] r ∈ (basis3 i j k h).1 := fun r ↦ by
    fin_cases r <;> simp [basis3]
  exact (Finset.orderEmbOfFin_unique h hmem hmono).symm

private lemma pluckerCoord_paramMatrix_basis3 (a : Fin 3 → ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ)
    {i j k : Fin 6} (hij : i < j) (hjk : j < k)
    (h : ({i, j, k} : Finset (Fin 6)).card = 3) :
    pluckerCoord (paramMatrix a B) (basis3 i j k h) =
      ((paramMatrix a B).submatrix id ![i, j, k]).det := by
  rw [pluckerCoord_def, Matrix.pluckerMinor_def]
  congr 1; ext r c
  exact congrArg (paramMatrix a B r) (congrFun (basis3_emb_eq hij hjk h) c)

/-- All 20 explicit Plücker coordinates of `M = [diag(a) | B]` in `Gr(3, 6)` (using 0-indexed
bases `basis3 0 1 2`..`basis3 3 4 5` corresponding to 1-indexed `p_{123}`..`p_{456}`). -/
theorem pluckerCoord_paramMatrix_fin_three (a : Fin 3 → ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) :
    pluckerCoord (paramMatrix a B) (basis3 0 1 2) = a 0 * a 1 * a 2 ∧
    pluckerCoord (paramMatrix a B) (basis3 0 1 3) = a 0 * a 1 * B 2 0 ∧
    pluckerCoord (paramMatrix a B) (basis3 0 1 4) = a 0 * a 1 * B 2 1 ∧
    pluckerCoord (paramMatrix a B) (basis3 0 1 5) = a 0 * a 1 * B 2 2 ∧
    pluckerCoord (paramMatrix a B) (basis3 0 2 3) = -(a 0 * a 2 * B 1 0) ∧
    pluckerCoord (paramMatrix a B) (basis3 0 2 4) = -(a 0 * a 2 * B 1 1) ∧
    pluckerCoord (paramMatrix a B) (basis3 0 2 5) = -(a 0 * a 2 * B 1 2) ∧
    pluckerCoord (paramMatrix a B) (basis3 0 3 4) = a 0 * minor2 B 0 2 ∧
    pluckerCoord (paramMatrix a B) (basis3 0 3 5) = a 0 * minor2 B 0 1 ∧
    pluckerCoord (paramMatrix a B) (basis3 0 4 5) = a 0 * minor2 B 0 0 ∧
    pluckerCoord (paramMatrix a B) (basis3 1 2 3) = a 1 * a 2 * B 0 0 ∧
    pluckerCoord (paramMatrix a B) (basis3 1 2 4) = a 1 * a 2 * B 0 1 ∧
    pluckerCoord (paramMatrix a B) (basis3 1 2 5) = a 1 * a 2 * B 0 2 ∧
    pluckerCoord (paramMatrix a B) (basis3 1 3 4) = -(a 1 * minor2 B 1 2) ∧
    pluckerCoord (paramMatrix a B) (basis3 1 3 5) = -(a 1 * minor2 B 1 1) ∧
    pluckerCoord (paramMatrix a B) (basis3 1 4 5) = -(a 1 * minor2 B 1 0) ∧
    pluckerCoord (paramMatrix a B) (basis3 2 3 4) = a 2 * minor2 B 2 2 ∧
    pluckerCoord (paramMatrix a B) (basis3 2 3 5) = a 2 * minor2 B 2 1 ∧
    pluckerCoord (paramMatrix a B) (basis3 2 4 5) = a 2 * minor2 B 2 0 ∧
    pluckerCoord (paramMatrix a B) (basis3 3 4 5) = B.det := by
  have eval : ∀ {i j k : Fin 6} (hij : i < j) (hjk : j < k)
      (h : ({i, j, k} : Finset (Fin 6)).card = 3),
      pluckerCoord (paramMatrix a B) (basis3 i j k h) =
        ((paramMatrix a B).submatrix id ![i, j, k]).det :=
    fun hij hjk h ↦ pluckerCoord_paramMatrix_basis3 a B hij hjk h
  have hcol : ∀ r : Fin 3,
      paramMatrix a B r 0 = (if r = 0 then a r else 0) ∧
      paramMatrix a B r 1 = (if r = 1 then a r else 0) ∧
      paramMatrix a B r 2 = (if r = 2 then a r else 0) ∧
      paramMatrix a B r 3 = B r 0 ∧
      paramMatrix a B r 4 = B r 1 ∧
      paramMatrix a B r 5 = B r 2 := fun r ↦ by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [paramMatrix_apply, Matrix.diagonal_apply]
  have h0 : ∀ r, paramMatrix a B r 0 = if r = 0 then a r else 0 := fun r ↦ (hcol r).1
  have h1 : ∀ r, paramMatrix a B r 1 = if r = 1 then a r else 0 := fun r ↦ (hcol r).2.1
  have h2 : ∀ r, paramMatrix a B r 2 = if r = 2 then a r else 0 := fun r ↦ (hcol r).2.2.1
  have h3 : ∀ r, paramMatrix a B r 3 = B r 0 := fun r ↦ (hcol r).2.2.2.1
  have h4 : ∀ r, paramMatrix a B r 4 = B r 1 := fun r ↦ (hcol r).2.2.2.2.1
  have h5 : ∀ r, paramMatrix a B r 5 = B r 2 := fun r ↦ (hcol r).2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [eval (by decide) (by decide) (by decide)]
    simp only [Matrix.det_fin_three, minor2_eq, Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h0, h1, h2, h3,
      h4, h5, Fin.isValue, Fin.succAbove, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceLT, Fin.reduceEq, ↓reduceIte]
  all_goals ring

/-- Exact expressions for the three `n = 3` feasibility sums in terms of Plücker coordinates and
entries of `(a, B)`. -/
theorem example3_5_feasibility_identities (a : Fin 3 → ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) :
    (pluckerCoord (paramMatrix a B) (basis3 0 4 5) +
      pluckerCoord (paramMatrix a B) (basis3 1 4 5) +
      pluckerCoord (paramMatrix a B) (basis3 2 4 5) =
      a 0 * (-B 1 2 * B 2 1 + B 1 1 * B 2 2) +
        a 1 * (B 0 2 * B 2 1 - B 0 1 * B 2 2) +
        a 2 * (-B 0 2 * B 1 1 + B 0 1 * B 1 2)) ∧
    (-pluckerCoord (paramMatrix a B) (basis3 0 3 5) -
      pluckerCoord (paramMatrix a B) (basis3 1 3 5) -
      pluckerCoord (paramMatrix a B) (basis3 2 3 5) =
      a 0 * (B 1 2 * B 2 0 - B 1 0 * B 2 2) +
        a 1 * (-B 0 2 * B 2 0 + B 0 0 * B 2 2) +
        a 2 * (B 0 2 * B 1 0 - B 0 0 * B 1 2)) ∧
    (pluckerCoord (paramMatrix a B) (basis3 0 3 4) +
      pluckerCoord (paramMatrix a B) (basis3 1 3 4) +
      pluckerCoord (paramMatrix a B) (basis3 2 3 4) =
      a 0 * (-B 1 1 * B 2 0 + B 1 0 * B 2 1) +
        a 1 * (B 0 1 * B 2 0 - B 0 0 * B 2 1) +
        a 2 * (-B 0 1 * B 1 0 + B 0 0 * B 1 1)) := by
  have hp := pluckerCoord_paramMatrix_fin_three a B
  refine ⟨?_, ?_, ?_⟩
  · rw [hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [minor2_eq, Fin.succAbove]; ring
  · rw [hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [minor2_eq, Fin.succAbove]; ring
  · rw [hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [minor2_eq, Fin.succAbove]; ring

private lemma a_pos_of_sign {n : ℕ} {σ : EcologySignPattern n} {a : Fin n → ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (h : HasSignPattern σ a B) (i : Fin n) (hs : σ.a i = 1) :
    0 < a i := by
  have hi := ((hasSignPattern_iff_mul_pos σ a B).mp h).1 i; rw [hs] at hi; simpa using hi

private lemma a_neg_of_sign {n : ℕ} {σ : EcologySignPattern n} {a : Fin n → ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (h : HasSignPattern σ a B) (i : Fin n) (hs : σ.a i = -1) :
    a i < 0 := by
  have hi := ((hasSignPattern_iff_mul_pos σ a B).mp h).1 i; rw [hs] at hi; norm_num at hi; linarith

private lemma B_pos_of_sign {n : ℕ} {σ : EcologySignPattern n} {a : Fin n → ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (h : HasSignPattern σ a B) (i j : Fin n) (hs : σ.B i j = 1) :
    0 < B i j := by
  have hij := ((hasSignPattern_iff_mul_pos σ a B).mp h).2 i j; rw [hs] at hij; simpa using hij

private lemma B_neg_of_sign {n : ℕ} {σ : EcologySignPattern n} {a : Fin n → ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (h : HasSignPattern σ a B) (i j : Fin n) (hs : σ.B i j = -1) :
    B i j < 0 := by
  have hij := ((hasSignPattern_iff_mul_pos σ a B).mp h).2 i j; rw [hs] at hij; norm_num at hij
  linarith

/-- All 16 definite signs in the partial sign table for `obligateMutualism3` hold for every
`(a, B)` with `HasSignPattern obligateMutualism3 a B`. -/
theorem example3_5_partial_table_realizable {a : Fin 3 → ℝ} {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hsign : HasSignPattern obligateMutualism3 a B) :
    pluckerCoord (paramMatrix a B) (basis3 0 1 2) < 0 ∧
    pluckerCoord (paramMatrix a B) (basis3 0 1 3) < 0 ∧
    pluckerCoord (paramMatrix a B) (basis3 0 1 4) < 0 ∧
    0 < pluckerCoord (paramMatrix a B) (basis3 0 1 5) ∧
    0 < pluckerCoord (paramMatrix a B) (basis3 0 2 3) ∧
    pluckerCoord (paramMatrix a B) (basis3 0 2 4) < 0 ∧
    0 < pluckerCoord (paramMatrix a B) (basis3 0 2 5) ∧
    pluckerCoord (paramMatrix a B) (basis3 0 3 4) < 0 ∧
    0 < pluckerCoord (paramMatrix a B) (basis3 0 3 5) ∧
    0 < pluckerCoord (paramMatrix a B) (basis3 1 2 3) ∧
    pluckerCoord (paramMatrix a B) (basis3 1 2 4) < 0 ∧
    pluckerCoord (paramMatrix a B) (basis3 1 2 5) < 0 ∧
    pluckerCoord (paramMatrix a B) (basis3 1 3 4) < 0 ∧
    pluckerCoord (paramMatrix a B) (basis3 1 4 5) < 0 ∧
    0 < pluckerCoord (paramMatrix a B) (basis3 2 3 5) ∧
    pluckerCoord (paramMatrix a B) (basis3 2 4 5) < 0 := by
  have ha0 : a 0 < 0 := a_neg_of_sign hsign 0 rfl
  have ha1 : a 1 < 0 := a_neg_of_sign hsign 1 rfl
  have ha2 : a 2 < 0 := a_neg_of_sign hsign 2 rfl
  have hb00 : 0 < B 0 0 := B_pos_of_sign hsign 0 0 rfl
  have hb01 : B 0 1 < 0 := B_neg_of_sign hsign 0 1 rfl
  have hb02 : B 0 2 < 0 := B_neg_of_sign hsign 0 2 rfl
  have hb10 : B 1 0 < 0 := B_neg_of_sign hsign 1 0 rfl
  have hb11 : 0 < B 1 1 := B_pos_of_sign hsign 1 1 rfl
  have hb12 : B 1 2 < 0 := B_neg_of_sign hsign 1 2 rfl
  have hb20 : B 2 0 < 0 := B_neg_of_sign hsign 2 0 rfl
  have hb21 : B 2 1 < 0 := B_neg_of_sign hsign 2 1 rfl
  have hb22 : 0 < B 2 2 := B_pos_of_sign hsign 2 2 rfl
  have h01 : 0 < a 0 * a 1 := mul_pos_of_neg_of_neg ha0 ha1
  have h02 : 0 < a 0 * a 2 := mul_pos_of_neg_of_neg ha0 ha2
  have h12 : 0 < a 1 * a 2 := mul_pos_of_neg_of_neg ha1 ha2
  have hm02 : 0 < B 1 0 * B 2 1 - B 1 1 * B 2 0 :=
    sub_pos.mpr (lt_trans (mul_neg_of_pos_of_neg hb11 hb20) (mul_pos_of_neg_of_neg hb10 hb21))
  have hm01 : B 1 0 * B 2 2 - B 1 2 * B 2 0 < 0 :=
    sub_neg.mpr (lt_trans (mul_neg_of_neg_of_pos hb10 hb22) (mul_pos_of_neg_of_neg hb12 hb20))
  have hm12 : B 0 0 * B 2 1 - B 0 1 * B 2 0 < 0 :=
    sub_neg.mpr (lt_trans (mul_neg_of_pos_of_neg hb00 hb21) (mul_pos_of_neg_of_neg hb01 hb20))
  have hm10 : B 0 1 * B 2 2 - B 0 2 * B 2 1 < 0 :=
    sub_neg.mpr (lt_trans (mul_neg_of_neg_of_pos hb01 hb22) (mul_pos_of_neg_of_neg hb02 hb21))
  have hm21 : B 0 0 * B 1 2 - B 0 2 * B 1 0 < 0 :=
    sub_neg.mpr (lt_trans (mul_neg_of_pos_of_neg hb00 hb12) (mul_pos_of_neg_of_neg hb02 hb10))
  have hm20 : 0 < B 0 1 * B 1 2 - B 0 2 * B 1 1 :=
    sub_pos.mpr (lt_trans (mul_neg_of_neg_of_pos hb02 hb11) (mul_pos_of_neg_of_neg hb01 hb12))
  have hp := pluckerCoord_paramMatrix_fin_three a B
  simpa [hp, minor2_eq, Fin.succAbove] using
    ⟨mul_neg_of_pos_of_neg h01 ha2, mul_neg_of_pos_of_neg h01 hb20,
      mul_neg_of_pos_of_neg h01 hb21, mul_pos h01 hb22,
      mul_neg_of_pos_of_neg h02 hb10, mul_pos h02 hb11,
      mul_neg_of_pos_of_neg h02 hb12,
      mul_neg_of_neg_of_pos ha0 hm02, mul_pos_of_neg_of_neg ha0 hm01,
      mul_pos h12 hb00, mul_neg_of_pos_of_neg h12 hb01, mul_neg_of_pos_of_neg h12 hb02,
      mul_pos_of_neg_of_neg ha1 hm12, mul_pos_of_neg_of_neg ha1 hm10,
      mul_pos_of_neg_of_neg ha2 hm21, mul_neg_of_neg_of_pos ha2 hm20⟩

/-- Pure-propagation bitmask refutation tree for `obligateMutualism3`: deduces `χ_{456} = +`,
the off-diagonal signs `χ_{145} = -`, `χ_{146} = +`, `χ_{245} = -`, `χ_{346} = +`, and the
diagonal sign `χ_{345} = -`, contradicting the third feasibility inequality
`p_{145} + p_{245} + p_{345} > 0`. -/
@[expose] def obligateMutualism3RefutationTree : MaskTree :=
  .leaf [
    .stabUnit 0 [] 1,
    .gpInfer 1 2 3 4 [0] 25 (-1),
    .gpInfer 1 2 3 5 [0] 41 1,
    .gpInfer 0 2 3 4 [1] 26 (-1),
    .gpInfer 0 1 3 5 [2] 44 1,
    .gpInfer 0 2 4 5 [3] 28 (-1)
  ] (.feasConflict 2)

/-- Three-species obligate mutualism admits no valid sign completion. -/
theorem no_validSignCompletion_obligateMutualism3 :
    ∀ χ : PluckerBasis 3 → ℤˣ, ¬ IsValidSignCompletion obligateMutualism3 χ :=
  no_validSignCompletion_of_verifyMaskTree (by decide) obligateMutualism3
    obligateMutualism3RefutationTree (by decide)

/-- Grassmannian certification that three-species obligate mutualism is an impossible ecology. -/
theorem obligateMutualism3_impossible_via_grassmannian :
    IsImpossibleEcology obligateMutualism3 :=
  isImpossibleEcology_of_no_validSignCompletion no_validSignCompletion_obligateMutualism3

end Example3_5

/-! ### 2. Theorem 5.1 (`thm:impossible4`, Figure 2 `fig:n4impossible`) -/

section Theorem5_1

/-- Compact bitmask refutation tree (4 leaves) certifying `fig2Boxed1` has no valid completion. -/
@[expose] def fig2Boxed1RefutationTree : MaskTree :=
  .branch [
      .stabUnit 0 [] 1,
      .gpInfer 2 3 4 6 [0, 1] 83 1,
      .gpInfer 2 3 4 7 [0, 1] 147 (-1),
      .gpInfer 2 3 5 6 [0, 1] 99 1,
      .gpInfer 2 3 5 7 [0, 1] 163 (-1),
      .gpInfer 1 3 4 5 [0, 2] 53 (-1),
      .gpInfer 1 3 4 7 [0, 2] 149 1,
      .gpInfer 1 3 5 6 [0, 2] 101 1,
      .gpInfer 1 3 6 7 [0, 2] 197 1,
      .gpInfer 1 2 4 5 [0, 3] 57 1,
      .gpInfer 1 2 4 6 [0, 3] 89 (-1),
      .gpInfer 1 2 5 7 [0, 3] 169 (-1),
      .gpInfer 1 2 6 7 [0, 3] 201 1,
      .gpInfer 0 3 4 5 [1, 2] 54 (-1),
      .gpInfer 0 3 4 6 [1, 2] 86 (-1),
      .gpInfer 0 3 5 7 [1, 2] 166 (-1),
      .gpInfer 0 2 4 5 [1, 3] 58 1,
      .gpInfer 0 2 4 7 [1, 3] 154 1,
      .gpInfer 0 2 5 6 [1, 3] 106 1,
      .gpInfer 0 1 4 6 [2, 3] 92 (-1),
      .gpInfer 0 1 4 7 [2, 3] 156 (-1),
      .gpInfer 0 1 5 6 [2, 3] 108 1,
      .gpInfer 0 1 5 7 [2, 3] 172 1
    ] 113
    (.branch [] 177
      (.leaf [
          .gpInfer 1 2 5 7 [0, 4] 51 1,
          .gpInfer 1 3 5 7 [0, 4] 153 (-1),
          .gpInfer 1 3 6 7 [0, 4] 209 1,
          .gpInfer 1 2 4 7 [0, 5] 165 1,
          .gpInfer 1 2 6 7 [0, 5] 225 1,
          .gpInfer 0 1 4 7 [2, 5] 180 1,
          .gpInfer 0 1 5 7 [3, 4] 184 (-1),
          .gpInfer 0 3 6 7 [4, 5] 120 (-1),
          .gpInfer 0 3 5 7 [4, 6] 216 (-1),
          .gpInfer 0 1 3 6 [4, 7] 210 (-1)
        ] (.stabConflict 1))
      (.branch [] 60
        (.leaf [
            .gpInfer 1 3 5 6 [2, 4] 116 1,
            .gpInfer 1 2 5 7 [3, 4] 184 (-1),
            .gpInfer 0 2 6 7 [4, 5] 180 (-1),
            .gpInfer 1 2 3 7 [4, 5] 178 (-1)
          ] (.feasConflict 2))
        (.leaf [
            .gpInfer 0 3 5 7 [2, 4] 180 1,
            .gpInfer 0 2 5 6 [3, 4] 120 (-1),
            .gpInfer 0 2 6 7 [4, 5] 116 (-1),
            .gpInfer 1 2 3 6 [4, 5] 114 1,
            .gpInfer 0 1 2 5 [4, 6] 85 (-1),
            .gpInfer 0 1 2 4 [5, 6] 102 1,
            .gpInfer 0 3 6 7 [2, 4] 212 1,
            .gpInfer 1 3 6 7 [2, 5] 228 (-1),
            .gpInfer 1 2 5 7 [4, 6] 210 (-1),
            .gpInfer 0 2 4 7 [5, 6] 225 1
          ] (.stabConflict 1))))
    (.leaf [
        .gpInfer 1 3 5 6 [0, 4] 51 (-1),
        .gpInfer 2 3 5 6 [0, 4] 85 1,
        .gpInfer 1 3 4 6 [0, 5] 105 (-1),
        .gpInfer 1 3 4 7 [0, 5] 177 (-1),
        .gpInfer 1 3 6 7 [0, 5] 225 1,
        .gpInfer 2 3 4 7 [0, 6] 209 1,
        .gpInfer 0 2 5 6 [1, 4] 114 1,
        .gpInfer 0 1 5 6 [2, 4] 116 1,
        .gpInfer 0 1 4 6 [3, 5] 120 (-1),
        .gpInfer 0 2 6 7 [4, 5] 180 1,
        .gpInfer 0 1 5 7 [4, 6] 210 (-1)
      ] (.stabConflict 1))

/-- Compact bitmask refutation tree (4 leaves) certifying `fig2Boxed2` has no valid completion. -/
@[expose] def fig2Boxed2RefutationTree : MaskTree :=
  .branch [
      .stabUnit 0 [] 1,
      .gpInfer 2 3 4 6 [0, 1] 83 1,
      .gpInfer 2 3 4 7 [0, 1] 147 (-1),
      .gpInfer 2 3 5 6 [0, 1] 99 (-1),
      .gpInfer 2 3 5 7 [0, 1] 163 1,
      .gpInfer 1 3 4 5 [0, 2] 53 (-1),
      .gpInfer 1 3 4 7 [0, 2] 149 1,
      .gpInfer 1 3 5 6 [0, 2] 101 (-1),
      .gpInfer 1 3 6 7 [0, 2] 197 (-1),
      .gpInfer 1 2 4 5 [0, 3] 57 1,
      .gpInfer 1 2 4 6 [0, 3] 89 (-1),
      .gpInfer 1 2 5 7 [0, 3] 169 1,
      .gpInfer 1 2 6 7 [0, 3] 201 (-1),
      .gpInfer 0 3 4 5 [1, 2] 54 (-1),
      .gpInfer 0 3 4 6 [1, 2] 86 (-1),
      .gpInfer 0 3 5 7 [1, 2] 166 1,
      .gpInfer 0 2 4 5 [1, 3] 58 1,
      .gpInfer 0 2 4 7 [1, 3] 154 1,
      .gpInfer 0 2 5 6 [1, 3] 106 (-1),
      .gpInfer 0 1 4 6 [2, 3] 92 (-1),
      .gpInfer 0 1 4 7 [2, 3] 156 (-1),
      .gpInfer 0 1 5 6 [2, 3] 108 (-1),
      .gpInfer 0 1 5 7 [2, 3] 172 (-1)
    ] 113
    (.branch [] 177
      (.leaf [
          .gpInfer 1 2 5 7 [0, 4] 51 1,
          .gpInfer 1 3 5 7 [0, 4] 153 (-1),
          .gpInfer 1 3 6 7 [0, 4] 209 1,
          .gpInfer 1 2 4 7 [0, 5] 165 (-1),
          .gpInfer 1 2 6 7 [0, 5] 225 (-1),
          .gpInfer 0 1 4 7 [2, 5] 180 1,
          .gpInfer 0 1 5 7 [3, 4] 184 (-1),
          .gpInfer 0 3 6 7 [4, 5] 120 (-1),
          .gpInfer 0 3 5 7 [4, 6] 216 (-1),
          .gpInfer 0 1 3 6 [4, 7] 210 (-1)
        ] (.stabConflict 1))
      (.branch [] 60
        (.leaf [
            .gpInfer 1 3 5 6 [2, 4] 116 1,
            .gpInfer 1 2 5 7 [3, 4] 184 (-1),
            .gpInfer 0 2 6 7 [4, 5] 180 (-1),
            .gpInfer 1 2 3 7 [4, 5] 178 (-1)
          ] (.feasConflict 2))
        (.leaf [
            .gpInfer 0 3 5 7 [2, 4] 180 1,
            .gpInfer 0 2 5 6 [3, 4] 120 (-1),
            .gpInfer 0 2 6 7 [4, 5] 116 (-1),
            .gpInfer 1 2 3 6 [4, 5] 114 1,
            .gpInfer 0 1 2 5 [4, 6] 85 (-1),
            .gpInfer 0 1 2 4 [5, 6] 102 (-1),
            .gpInfer 0 3 6 7 [2, 4] 212 1,
            .gpInfer 1 3 6 7 [2, 5] 228 1,
            .gpInfer 1 2 5 7 [4, 6] 210 (-1),
            .gpInfer 0 2 4 7 [5, 6] 225 (-1)
          ] (.stabConflict 1))))
    (.leaf [
        .gpInfer 1 3 5 6 [0, 4] 51 (-1),
        .gpInfer 2 3 5 6 [0, 4] 85 1,
        .gpInfer 1 3 4 6 [0, 5] 105 1,
        .gpInfer 1 3 4 7 [0, 5] 177 (-1),
        .gpInfer 1 3 6 7 [0, 5] 225 (-1),
        .gpInfer 2 3 4 7 [0, 6] 209 1,
        .gpInfer 0 2 5 6 [1, 4] 114 1,
        .gpInfer 0 1 5 6 [2, 4] 116 1,
        .gpInfer 0 1 4 6 [3, 5] 120 (-1),
        .gpInfer 0 2 6 7 [4, 5] 180 1,
        .gpInfer 0 1 5 7 [4, 6] 210 (-1)
      ] (.stabConflict 1))

/-- Compact bitmask refutation tree (4 leaves) certifying `fig2Boxed3` has no valid completion. -/
@[expose] def fig2Boxed3RefutationTree : MaskTree :=
  .branch [
      .stabUnit 0 [] 1,
      .gpInfer 2 3 4 6 [0, 1] 83 (-1),
      .gpInfer 2 3 4 7 [0, 1] 147 1,
      .gpInfer 2 3 5 6 [0, 1] 99 (-1),
      .gpInfer 2 3 5 7 [0, 1] 163 1,
      .gpInfer 1 3 4 5 [0, 2] 53 (-1),
      .gpInfer 1 3 4 7 [0, 2] 149 (-1),
      .gpInfer 1 3 5 6 [0, 2] 101 (-1),
      .gpInfer 1 3 6 7 [0, 2] 197 1,
      .gpInfer 1 2 4 5 [0, 3] 57 1,
      .gpInfer 1 2 4 6 [0, 3] 89 1,
      .gpInfer 1 2 5 7 [0, 3] 169 1,
      .gpInfer 1 2 6 7 [0, 3] 201 1,
      .gpInfer 0 3 4 5 [1, 2] 54 (-1),
      .gpInfer 0 3 4 6 [1, 2] 86 1,
      .gpInfer 0 3 5 7 [1, 2] 166 1,
      .gpInfer 0 2 4 5 [1, 3] 58 1,
      .gpInfer 0 2 4 7 [1, 3] 154 (-1),
      .gpInfer 0 2 5 6 [1, 3] 106 (-1),
      .gpInfer 0 1 4 6 [2, 3] 92 1,
      .gpInfer 0 1 4 7 [2, 3] 156 1,
      .gpInfer 0 1 5 6 [2, 3] 108 (-1),
      .gpInfer 0 1 5 7 [2, 3] 172 (-1)
    ] 113
    (.branch [] 177
      (.leaf [
          .gpInfer 1 2 5 7 [0, 4] 51 1,
          .gpInfer 1 3 5 7 [0, 4] 153 1,
          .gpInfer 1 3 6 7 [0, 4] 209 (-1),
          .gpInfer 1 2 4 7 [0, 5] 165 (-1),
          .gpInfer 1 2 6 7 [0, 5] 225 (-1),
          .gpInfer 0 1 4 7 [2, 5] 180 1,
          .gpInfer 0 1 5 7 [3, 4] 184 (-1),
          .gpInfer 0 3 6 7 [4, 5] 120 (-1),
          .gpInfer 0 3 5 7 [4, 6] 216 1,
          .gpInfer 0 1 3 6 [4, 7] 210 1
        ] (.stabConflict 1))
      (.branch [] 60
        (.leaf [
            .gpInfer 1 3 5 6 [2, 4] 116 1,
            .gpInfer 1 2 5 7 [3, 4] 184 (-1),
            .gpInfer 0 2 6 7 [4, 5] 180 (-1),
            .gpInfer 1 2 3 7 [4, 5] 178 (-1)
          ] (.feasConflict 2))
        (.leaf [
            .gpInfer 0 3 5 7 [2, 4] 180 1,
            .gpInfer 0 2 5 6 [3, 4] 120 (-1),
            .gpInfer 0 2 6 7 [4, 5] 116 (-1),
            .gpInfer 1 2 3 6 [4, 5] 114 1,
            .gpInfer 0 1 2 5 [4, 6] 85 1,
            .gpInfer 0 1 2 4 [5, 6] 102 (-1),
            .gpInfer 0 3 6 7 [2, 4] 212 (-1),
            .gpInfer 1 3 6 7 [2, 5] 228 1,
            .gpInfer 1 2 5 7 [4, 6] 210 1,
            .gpInfer 0 2 4 7 [5, 6] 225 (-1)
          ] (.stabConflict 1))))
    (.leaf [
        .gpInfer 1 3 5 6 [0, 4] 51 (-1),
        .gpInfer 2 3 5 6 [0, 4] 85 (-1),
        .gpInfer 1 3 4 6 [0, 5] 105 1,
        .gpInfer 1 3 4 7 [0, 5] 177 (-1),
        .gpInfer 1 3 6 7 [0, 5] 225 (-1),
        .gpInfer 2 3 4 7 [0, 6] 209 (-1),
        .gpInfer 0 2 5 6 [1, 4] 114 1,
        .gpInfer 0 1 5 6 [2, 4] 116 1,
        .gpInfer 0 1 4 6 [3, 5] 120 (-1),
        .gpInfer 0 2 6 7 [4, 5] 180 1,
        .gpInfer 0 1 5 7 [4, 6] 210 1
      ] (.stabConflict 1))

/-- The first boxed symmetric four-species network admits no valid sign completion. -/
theorem fig2Boxed1_no_validSignCompletion :
    ∀ χ : PluckerBasis 4 → ℤˣ, ¬ IsValidSignCompletion fig2Boxed1.toSignPattern χ :=
  no_validSignCompletion_of_verifyMaskTree (by decide) fig2Boxed1.toSignPattern
    fig2Boxed1RefutationTree (by decide)

/-- The first boxed symmetric four-species network is an impossible ecology. -/
theorem fig2Boxed1_impossible : IsImpossibleEcology fig2Boxed1.toSignPattern :=
  isImpossibleEcology_of_no_validSignCompletion fig2Boxed1_no_validSignCompletion

/-- The second boxed symmetric four-species network admits no valid sign completion. -/
theorem fig2Boxed2_no_validSignCompletion :
    ∀ χ : PluckerBasis 4 → ℤˣ, ¬ IsValidSignCompletion fig2Boxed2.toSignPattern χ :=
  no_validSignCompletion_of_verifyMaskTree (by decide) fig2Boxed2.toSignPattern
    fig2Boxed2RefutationTree (by decide)

/-- The second boxed symmetric four-species network is an impossible ecology. -/
theorem fig2Boxed2_impossible : IsImpossibleEcology fig2Boxed2.toSignPattern :=
  isImpossibleEcology_of_no_validSignCompletion fig2Boxed2_no_validSignCompletion

/-- The third boxed symmetric four-species network admits no valid sign completion. -/
theorem fig2Boxed3_no_validSignCompletion :
    ∀ χ : PluckerBasis 4 → ℤˣ, ¬ IsValidSignCompletion fig2Boxed3.toSignPattern χ :=
  no_validSignCompletion_of_verifyMaskTree (by decide) fig2Boxed3.toSignPattern
    fig2Boxed3RefutationTree (by decide)

/-- The third boxed symmetric four-species network is an impossible ecology. -/
theorem fig2Boxed3_impossible : IsImpossibleEcology fig2Boxed3.toSignPattern :=
  isImpossibleEcology_of_no_validSignCompletion fig2Boxed3_no_validSignCompletion

/-- All three boxed symmetric four-species ecological networks are impossible ecologies. -/
theorem thm_impossible4 :
    IsImpossibleEcology fig2Boxed1.toSignPattern ∧
    IsImpossibleEcology fig2Boxed2.toSignPattern ∧
    IsImpossibleEcology fig2Boxed3.toSignPattern :=
  ⟨fig2Boxed1_impossible, fig2Boxed2_impossible, fig2Boxed3_impossible⟩

end Theorem5_1

/-! ### 3. Unboxed Symmetric `n = 4` Patterns Admit Valid Sign Completions (Section 5, L845) -/

section UnboxedSymmetric4

/-- Witness positive-sign bitmask of a valid sign completion for `fig2Unboxed1`. -/
@[expose] def fig2Unboxed1PosMask : ℕ :=
  1774234091846643401333952859264937435503949166153064100783334562136588288

/-- Witness positive-sign bitmask of a valid sign completion for `fig2Unboxed2`. -/
@[expose] def fig2Unboxed2PosMask : ℕ :=
  1774180172772696852375577864041960508071720546101534861647617875140182016

/-- The first unboxed symmetric `n = 4` network admits a valid sign completion, so the
Grassmannian sign-completion constraints alone do not refute it. -/
theorem fig2Unboxed1_has_validSignCompletion :
    ∃ χ : PluckerBasis 4 → ℤˣ, IsValidSignCompletion fig2Unboxed1.toSignPattern χ :=
  ⟨chiOfPosMask fig2Unboxed1PosMask,
    checkValidCompletionMask_sound fig2Unboxed1.toSignPattern fig2Unboxed1PosMask (by decide)⟩

/-- The second unboxed symmetric `n = 4` network admits a valid sign completion, so the
Grassmannian sign-completion constraints alone do not refute it. -/
theorem fig2Unboxed2_has_validSignCompletion :
    ∃ χ : PluckerBasis 4 → ℤˣ, IsValidSignCompletion fig2Unboxed2.toSignPattern χ :=
  ⟨chiOfPosMask fig2Unboxed2PosMask,
    checkValidCompletionMask_sound fig2Unboxed2.toSignPattern fig2Unboxed2PosMask (by decide)⟩

end UnboxedSymmetric4

/-! ### 4. Four Impossible `n = 3` Ecologies and Example 5.2 (`Ex:N3Continued_second`) -/

section FourImpossible3

/-- Pure-propagation refutation leaf for `compTwoObligateMutualists3` (`n = 3`). -/
@[expose] def compTwoObligateMutualists3RefutationTree : MaskTree :=
  .leaf [
    .stabUnit 0 [] 1,
    .gpInfer 1 2 3 4 [0] 25 (-1),
    .gpInfer 1 2 3 5 [0] 41 1,
    .gpInfer 0 2 3 4 [1] 26 (-1),
    .gpInfer 0 1 3 5 [2] 44 1,
    .gpInfer 0 1 4 5 [3] 42 1
  ] (.feasConflict 1)

/-- Competition with two obligate mutualists (`n = 3`) has no valid sign completion. -/
theorem compTwoObligateMutualists3_no_validSignCompletion :
    ∀ χ : PluckerBasis 3 → ℤˣ, ¬ IsValidSignCompletion compTwoObligateMutualists3 χ :=
  no_validSignCompletion_of_verifyMaskTree (by decide) compTwoObligateMutualists3
    compTwoObligateMutualists3RefutationTree (by decide)

/-- Competition with two obligate mutualists (`n = 3`) is an impossible ecology. -/
theorem compTwoObligateMutualists3_impossible :
    IsImpossibleEcology compTwoObligateMutualists3 :=
  isImpossibleEcology_of_no_validSignCompletion compTwoObligateMutualists3_no_validSignCompletion

/-- Bitmask encoding of the unique valid sign completion of `facultativePredation3`. -/
@[expose] def facultativePredation3PosMask : ℕ := 72627141130870912

/-- Pure propagation steps forcing all 20 signs of `facultativePredation3`. -/
@[expose] def facultativePredation3Steps : List MaskStep := [
  .stabUnit 0 [] 1,
  .gpInfer 1 2 3 4 [0] 25 (-1),
  .gpInfer 1 2 3 5 [0] 41 1,
  .gpInfer 0 2 3 5 [1] 42 1,
  .gpInfer 0 2 4 5 [1] 50 (-1),
  .gpInfer 0 1 3 4 [2] 28 (-1),
  .gpInfer 0 1 4 5 [2] 52 (-1),
  .feasUnit 0 0 1,
  .feasUnit 1 2 (-1),
  .feasUnit 2 1 1
]

/-- `facultativePredation3` admits a unique valid sign completion
`chiOfPosMask facultativePredation3PosMask`. -/
theorem facultativePredation3_unique_completion :
    ∃! χ : PluckerBasis 3 → ℤˣ, IsValidSignCompletion facultativePredation3 χ := by
  refine ⟨chiOfPosMask facultativePredation3PosMask,
    checkValidCompletionMask_sound facultativePredation3 facultativePredation3PosMask (by decide),
    fun χ hχ ↦ eq_chiOfPosMask_of_checkStepsDeterminePosMask (by decide) facultativePredation3
      facultativePredation3PosMask facultativePredation3Steps (by decide) hχ⟩

/-- Verification of all 20 signs of the unique valid sign completion
`chiOfPosMask facultativePredation3PosMask`. -/
theorem facultativePredation3_table :
    let χ := chiOfPosMask (n := 3) facultativePredation3PosMask
    χ (basis3 0 1 2) = 1 ∧ χ (basis3 0 1 3) = -1 ∧ χ (basis3 0 1 4) = 1 ∧
    χ (basis3 0 1 5) = -1 ∧ χ (basis3 0 2 3) = 1 ∧ χ (basis3 0 2 4) = 1 ∧
    χ (basis3 0 2 5) = -1 ∧ χ (basis3 0 3 4) = -1 ∧ χ (basis3 0 3 5) = 1 ∧
    χ (basis3 0 4 5) = 1 ∧ χ (basis3 1 2 3) = 1 ∧ χ (basis3 1 2 4) = -1 ∧
    χ (basis3 1 2 5) = -1 ∧ χ (basis3 1 3 4) = 1 ∧ χ (basis3 1 3 5) = 1 ∧
    χ (basis3 1 4 5) = -1 ∧ χ (basis3 2 3 4) = -1 ∧ χ (basis3 2 3 5) = -1 ∧
    χ (basis3 2 4 5) = -1 ∧ χ (basis3 3 4 5) = 1 := by
  decide

/-- Exact Grassmann–Plücker rewrite of the first feasibility sum `p_{156} + p_{256} + p_{356}`
whenever `p_{123} = a₁ a₂ a₃ ≠ 0`. -/
theorem facultativePredation3_plucker_rewrite_1 (a : Fin 3 → ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ)
    (ha : a 0 * a 1 * a 2 ≠ 0) :
    let p := pluckerCoord (paramMatrix a B)
    p (basis3 0 4 5) + p (basis3 1 4 5) + p (basis3 2 4 5) =
      (p (basis3 0 2 4) * (-p (basis3 0 1 5) + p (basis3 1 2 5)) +
        (p (basis3 0 2 5) * p (basis3 0 1 4) - p (basis3 1 2 4) * p (basis3 0 1 5) +
          p (basis3 1 2 5) * p (basis3 0 1 4) - p (basis3 1 2 4) * p (basis3 0 2 5))) /
        p (basis3 0 1 2) := by
  have hp := pluckerCoord_paramMatrix_fin_three a B
  dsimp only
  rw [eq_div_iff (by rw [hp.1]; exact ha)]
  simp only [hp]
  simp [minor2_eq, Fin.succAbove]
  ring

/-- Exact Grassmann–Plücker rewrite of the second feasibility sum `p_{146} + p_{246} + p_{346}`
whenever `p_{123} = a₁ a₂ a₃ ≠ 0`. -/
theorem facultativePredation3_plucker_rewrite_2 (a : Fin 3 → ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ)
    (ha : a 0 * a 1 * a 2 ≠ 0) :
    let p := pluckerCoord (paramMatrix a B)
    p (basis3 0 3 5) + p (basis3 1 3 5) + p (basis3 2 3 5) =
      (p (basis3 0 2 3) * (-p (basis3 0 1 5) + p (basis3 1 2 5)) +
        (p (basis3 0 1 3) * p (basis3 0 2 5) - p (basis3 1 2 3) * p (basis3 0 1 5) +
          p (basis3 0 1 3) * p (basis3 1 2 5) - p (basis3 1 2 3) * p (basis3 0 2 5))) /
        p (basis3 0 1 2) := by
  have hp := pluckerCoord_paramMatrix_fin_three a B
  dsimp only
  rw [eq_div_iff (by rw [hp.1]; exact ha)]
  simp only [hp]
  simp [minor2_eq, Fin.succAbove]
  ring

/-- Facultative predation on two obligate mutualists (`n = 3`) is an impossible ecology, proved
directly via the Plücker rewrites `facultativePredation3_plucker_rewrite_1` and
`facultativePredation3_plucker_rewrite_2`. -/
theorem facultativePredation3_impossible : IsImpossibleEcology facultativePredation3 := by
  rw [isImpossibleEcology_iff, Set.eq_empty_iff_forall_notMem]
  rintro ⟨a, B⟩ hmem
  rcases (mem_feasibleStableStratum_iff_steadyState _ _ _).mp hmem with ⟨hsign, hB, hfeas, hstab⟩
  have hdetB : 0 < B.det := det_pos_of_jacobian_isHurwitzStable hfeas hstab
  have ha0 : 0 < a 0 := a_pos_of_sign hsign 0 rfl
  have ha1 : a 1 < 0 := a_neg_of_sign hsign 1 rfl
  have ha2 : a 2 < 0 := a_neg_of_sign hsign 2 rfl
  have hb00 : 0 < B 0 0 := B_pos_of_sign hsign 0 0 rfl
  have hb01 : B 0 1 < 0 := B_neg_of_sign hsign 0 1 rfl
  have hb02 : B 0 2 < 0 := B_neg_of_sign hsign 0 2 rfl
  have hb10 : 0 < B 1 0 := B_pos_of_sign hsign 1 0 rfl
  have hb11 : 0 < B 1 1 := B_pos_of_sign hsign 1 1 rfl
  have hb12 : B 1 2 < 0 := B_neg_of_sign hsign 1 2 rfl
  have hb20 : 0 < B 2 0 := B_pos_of_sign hsign 2 0 rfl
  have hb21 : B 2 1 < 0 := B_neg_of_sign hsign 2 1 rfl
  have hb22 : 0 < B 2 2 := B_pos_of_sign hsign 2 2 rfl
  have ha01 : a 0 * a 1 < 0 := mul_neg_of_pos_of_neg ha0 ha1
  have ha02 : a 0 * a 2 < 0 := mul_neg_of_pos_of_neg ha0 ha2
  have ha12 : 0 < a 1 * a 2 := mul_pos_of_neg_of_neg ha1 ha2
  have ha_pos : 0 < a 0 * a 1 * a 2 := mul_pos_of_neg_of_neg ha01 ha2
  have hp := pluckerCoord_paramMatrix_fin_three a B
  set p := pluckerCoord (paramMatrix a B)
  have hp123 : 0 < p (basis3 0 1 2) := by rw [hp.1]; exact ha_pos
  have hp124 : p (basis3 0 1 3) < 0 := by rw [hp.2.1]; exact mul_neg_of_neg_of_pos ha01 hb20
  have hp125 : 0 < p (basis3 0 1 4) := by rw [hp.2.2.1]; exact mul_pos_of_neg_of_neg ha01 hb21
  have hp126 : p (basis3 0 1 5) < 0 := by rw [hp.2.2.2.1]; exact mul_neg_of_neg_of_pos ha01 hb22
  have hp134 : 0 < p (basis3 0 2 3) := by
    rw [hp.2.2.2.2.1]; exact neg_pos.mpr (mul_neg_of_neg_of_pos ha02 hb10)
  have hp135 : 0 < p (basis3 0 2 4) := by
    rw [hp.2.2.2.2.2.1]; exact neg_pos.mpr (mul_neg_of_neg_of_pos ha02 hb11)
  have hp136 : p (basis3 0 2 5) < 0 := by
    rw [hp.2.2.2.2.2.2.1]; exact neg_lt_zero.mpr (mul_pos_of_neg_of_neg ha02 hb12)
  have hp234 : 0 < p (basis3 1 2 3) := by
    rw [hp.2.2.2.2.2.2.2.2.2.2.1]; exact mul_pos ha12 hb00
  have hp235 : p (basis3 1 2 4) < 0 := by
    rw [hp.2.2.2.2.2.2.2.2.2.2.2.1]; exact mul_neg_of_pos_of_neg ha12 hb01
  have hp236 : p (basis3 1 2 5) < 0 := by
    rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact mul_neg_of_pos_of_neg ha12 hb02
  clear hp
  have hsum1 : 0 < p (basis3 0 4 5) + p (basis3 1 4 5) + p (basis3 2 4 5) := by
    have h0 := hfeas 0
    rw [steadyState_eq_sum_pluckerCoord a hB.ne_zero 0, Fin.sum_univ_three,
      pluckerCoord_paramMatrix_rightBasis] at h0
    have hf0 : feasBasis (0 : Fin 3) 0 = basis3 0 4 5 := Subtype.ext (by decide)
    have hf1 : feasBasis (1 : Fin 3) 0 = basis3 1 4 5 := Subtype.ext (by decide)
    have hf2 : feasBasis (2 : Fin 3) 0 = basis3 2 4 5 := Subtype.ext (by decide)
    rw [hf0, hf1, hf2] at h0
    simp only [Fin.val_zero, pow_zero, one_mul] at h0
    have hdiv : 0 < (p (basis3 0 4 5) + p (basis3 1 4 5) + p (basis3 2 4 5)) / B.det := by
      simpa [p, add_div] using h0
    exact (div_pos_iff_of_pos_right hdetB).mp hdiv
  have hsum2 : p (basis3 0 3 5) + p (basis3 1 3 5) + p (basis3 2 3 5) < 0 := by
    have h1 := hfeas 1
    rw [steadyState_eq_sum_pluckerCoord a hB.ne_zero 1, Fin.sum_univ_three,
      pluckerCoord_paramMatrix_rightBasis] at h1
    have hf0 : feasBasis (0 : Fin 3) 1 = basis3 0 3 5 := Subtype.ext (by decide)
    have hf1 : feasBasis (1 : Fin 3) 1 = basis3 1 3 5 := Subtype.ext (by decide)
    have hf2 : feasBasis (2 : Fin 3) 1 = basis3 2 3 5 := Subtype.ext (by decide)
    rw [hf0, hf1, hf2] at h1
    simp only [Fin.val_one, pow_one, neg_one_mul] at h1
    have hdiv : (p (basis3 0 3 5) + p (basis3 1 3 5) + p (basis3 2 3 5)) / B.det < 0 := by
      have : -(p (basis3 0 3 5) / B.det + p (basis3 1 3 5) / B.det + p (basis3 2 3 5) / B.det) >
          0 := h1
      linarith [add_div (p (basis3 0 3 5)) (p (basis3 1 3 5)) B.det,
        add_div (p (basis3 0 3 5) + p (basis3 1 3 5)) (p (basis3 2 3 5)) B.det]
    exact ((div_neg_iff.mp hdiv).resolve_left fun hc ↦ lt_asymm hdetB hc.2).1
  have hrw1 := facultativePredation3_plucker_rewrite_1 a B ha_pos.ne'
  have hrw2 := facultativePredation3_plucker_rewrite_2 a B ha_pos.ne'
  dsimp only at hrw1 hrw2
  rw [hrw1] at hsum1
  rw [hrw2] at hsum2
  have hnum1 : 0 < p (basis3 0 2 4) * (-p (basis3 0 1 5) + p (basis3 1 2 5)) +
      (p (basis3 0 2 5) * p (basis3 0 1 4) - p (basis3 1 2 4) * p (basis3 0 1 5) +
        p (basis3 1 2 5) * p (basis3 0 1 4) - p (basis3 1 2 4) * p (basis3 0 2 5)) :=
    (div_pos_iff_of_pos_right hp123).mp hsum1
  have hnum2 : p (basis3 0 2 3) * (-p (basis3 0 1 5) + p (basis3 1 2 5)) +
      (p (basis3 0 1 3) * p (basis3 0 2 5) - p (basis3 1 2 3) * p (basis3 0 1 5) +
        p (basis3 0 1 3) * p (basis3 1 2 5) - p (basis3 1 2 3) * p (basis3 0 2 5)) < 0 :=
    ((div_neg_iff.mp hsum2).resolve_left fun hc ↦ lt_asymm hp123 hc.2).1
  have htail1 : p (basis3 0 2 5) * p (basis3 0 1 4) - p (basis3 1 2 4) * p (basis3 0 1 5) +
      p (basis3 1 2 5) * p (basis3 0 1 4) - p (basis3 1 2 4) * p (basis3 0 2 5) < 0 := by
    have t1 := mul_neg_of_neg_of_pos hp136 hp125
    have t2 := mul_pos_of_neg_of_neg hp235 hp126
    have t3 := mul_neg_of_neg_of_pos hp236 hp125
    have t4 := mul_pos_of_neg_of_neg hp235 hp136
    linarith
  have htail2 : 0 < p (basis3 0 1 3) * p (basis3 0 2 5) - p (basis3 1 2 3) * p (basis3 0 1 5) +
      p (basis3 0 1 3) * p (basis3 1 2 5) - p (basis3 1 2 3) * p (basis3 0 2 5) := by
    have t1 := mul_pos_of_neg_of_neg hp124 hp136
    have t2 := mul_neg_of_pos_of_neg hp234 hp126
    have t3 := mul_pos_of_neg_of_neg hp124 hp236
    have t4 := mul_neg_of_pos_of_neg hp234 hp136
    linarith
  have hgt : 0 < -p (basis3 0 1 5) + p (basis3 1 2 5) :=
    pos_of_mul_pos_right (by linarith) hp135.le
  have hlt : -p (basis3 0 1 5) + p (basis3 1 2 5) < 0 :=
    neg_of_mul_neg_right (by linarith) hp134.le
  linarith

/-- Bitmask encoding of the unique valid sign completion of `obligateCyclicPredation3`. -/
@[expose] def obligateCyclicPredation3PosMask : ℕ := 76583630642102272

/-- Pure propagation steps forcing all 20 signs of `obligateCyclicPredation3`. -/
@[expose] def obligateCyclicPredation3Steps : List MaskStep := [
  .stabUnit 0 [] 1,
  .gpInfer 1 2 3 4 [0] 25 (-1),
  .gpInfer 1 2 4 5 [0] 49 (-1),
  .gpInfer 0 2 3 5 [1] 42 1,
  .gpInfer 0 2 4 5 [1] 50 (-1),
  .gpInfer 0 1 3 4 [2] 28 (-1),
  .gpInfer 0 1 3 5 [2] 44 1,
  .feasUnit 0 2 1,
  .feasUnit 1 0 (-1),
  .feasUnit 2 1 1
]

/-- Obligate cyclic predation (`n = 3`) admits a unique valid sign completion
`chiOfPosMask obligateCyclicPredation3PosMask`. -/
theorem obligateCyclicPredation3_unique_completion :
    ∃! χ : PluckerBasis 3 → ℤˣ, IsValidSignCompletion obligateCyclicPredation3 χ := by
  refine ⟨chiOfPosMask obligateCyclicPredation3PosMask,
    checkValidCompletionMask_sound obligateCyclicPredation3 obligateCyclicPredation3PosMask
      (by decide),
    fun χ hχ ↦ eq_chiOfPosMask_of_checkStepsDeterminePosMask (by decide) obligateCyclicPredation3
      obligateCyclicPredation3PosMask obligateCyclicPredation3Steps (by decide) hχ⟩

/-- Obligate cyclic predation (`n = 3`) is an impossible ecology: any positive equilibrium
`B x_* = a < 0` forces `x_*₀ x_*₁ x_*₂ det(B) < 0`, contradicting `det(B) > 0`. -/
theorem obligateCyclicPredation3_impossible : IsImpossibleEcology obligateCyclicPredation3 := by
  rw [isImpossibleEcology_iff, Set.eq_empty_iff_forall_notMem]
  rintro ⟨a, B⟩ hmem
  rcases (mem_feasibleStableStratum_iff_steadyState _ _ _).mp hmem with ⟨hsign, hB, hfeas, hstab⟩
  have hdetB : 0 < B.det := det_pos_of_jacobian_isHurwitzStable hfeas hstab
  have ha0 : a 0 < 0 := a_neg_of_sign hsign 0 rfl
  have ha1 : a 1 < 0 := a_neg_of_sign hsign 1 rfl
  have ha2 : a 2 < 0 := a_neg_of_sign hsign 2 rfl
  have hb00 : 0 < B 0 0 := B_pos_of_sign hsign 0 0 rfl
  have hb02 : 0 < B 0 2 := B_pos_of_sign hsign 0 2 rfl
  have hb10 : 0 < B 1 0 := B_pos_of_sign hsign 1 0 rfl
  have hb11 : 0 < B 1 1 := B_pos_of_sign hsign 1 1 rfl
  have hb21 : 0 < B 2 1 := B_pos_of_sign hsign 2 1 rfl
  have hb22 : 0 < B 2 2 := B_pos_of_sign hsign 2 2 rfl
  set x := steadyState a B
  have hx0 : 0 < x 0 := hfeas 0
  have hx1 : 0 < x 1 := hfeas 1
  have hx2 : 0 < x 2 := hfeas 2
  have hBx : B.mulVec x = a := by
    ext i
    have h0 := congrFun (lvVectorField_steadyState a hB) i
    rw [lvVectorField_eq_diagonal_mulVec, Matrix.mulVec_diagonal] at h0
    have hsub : a i - B.mulVec x i = 0 := (mul_eq_zero.mp h0).resolve_left (hfeas i).ne'
    linarith
  have hrow0 : B 0 0 * x 0 + B 0 1 * x 1 + B 0 2 * x 2 = a 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hBx 0
  have hrow1 : B 1 0 * x 0 + B 1 1 * x 1 + B 1 2 * x 2 = a 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hBx 1
  have hrow2 : B 2 0 * x 0 + B 2 1 * x 1 + B 2 2 * x 2 = a 2 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hBx 2
  set q00 := B 0 0 * x 0; set q02 := B 0 2 * x 2
  set q10 := B 1 0 * x 0; set q11 := B 1 1 * x 1
  set q21 := B 2 1 * x 1; set q22 := B 2 2 * x 2
  set e0 := -a 0; set e1 := -a 1; set e2 := -a 2
  have hq00 : 0 < q00 := mul_pos hb00 hx0
  have hq02 : 0 < q02 := mul_pos hb02 hx2
  have hq10 : 0 < q10 := mul_pos hb10 hx0
  have hq11 : 0 < q11 := mul_pos hb11 hx1
  have hq21 : 0 < q21 := mul_pos hb21 hx1
  have hq22 : 0 < q22 := mul_pos hb22 hx2
  have he0 : 0 < e0 := neg_pos.mpr ha0
  have he1 : 0 < e1 := neg_pos.mpr ha1
  have he2 : 0 < e2 := neg_pos.mpr ha2
  have hneg : -(x 0 * x 1 * x 2 * B.det) =
      q00 * (q10 * e2 + q11 * e2 + e1 * q22 + e1 * e2) +
      q02 * (q10 * e2 + e1 * (q21 + q22 + e2)) +
      e0 * (q10 * q21 + q10 * e2 + q11 * (q21 + q22 + e2) + e1 * (q21 + q22 + e2)) := by
    have h1 : B 0 1 * x 1 = -(q00 + q02 + e0) := by linarith
    have h2 : B 1 2 * x 2 = -(q10 + q11 + e1) := by linarith
    have h3 : B 2 0 * x 0 = -(q21 + q22 + e2) := by linarith
    calc -(x 0 * x 1 * x 2 * B.det)
        = -(q00 * (q11 * q22 - (B 1 2 * x 2) * q21) -
            (B 0 1 * x 1) * (q10 * q22 - (B 1 2 * x 2) * (B 2 0 * x 0)) +
            q02 * (q10 * q21 - q11 * (B 2 0 * x 0))) := by
          rw [Matrix.det_fin_three]; simp only [q00, q02, q10, q11, q21, q22]; ring
      _ = _ := by rw [h1, h2, h3]; ring
  have hpos_rhs : 0 < -(x 0 * x 1 * x 2 * B.det) := by rw [hneg]; positivity
  have hpos_lhs : 0 < x 0 * x 1 * x 2 * B.det := mul_pos (mul_pos (mul_pos hx0 hx1) hx2) hdetB
  linarith

/-- All four impossible `n = 3` ecologies are impossible, with the two symmetric ones having zero
valid completions and the two asymmetric ones having a unique valid completion. -/
theorem four_impossible_ecologies_fin_three :
    (IsImpossibleEcology obligateMutualism3 ∧
      ∀ χ, ¬ IsValidSignCompletion obligateMutualism3 χ) ∧
    (IsImpossibleEcology compTwoObligateMutualists3 ∧
      ∀ χ, ¬ IsValidSignCompletion compTwoObligateMutualists3 χ) ∧
    (IsImpossibleEcology facultativePredation3 ∧
      ∃! χ, IsValidSignCompletion facultativePredation3 χ) ∧
    (IsImpossibleEcology obligateCyclicPredation3 ∧
      ∃! χ, IsValidSignCompletion obligateCyclicPredation3 χ) :=
  ⟨⟨obligateMutualism3_impossible_via_grassmannian, no_validSignCompletion_obligateMutualism3⟩,
   ⟨compTwoObligateMutualists3_impossible, compTwoObligateMutualists3_no_validSignCompletion⟩,
   ⟨facultativePredation3_impossible, facultativePredation3_unique_completion⟩,
   ⟨obligateCyclicPredation3_impossible, obligateCyclicPredation3_unique_completion⟩⟩

end FourImpossible3

end Papers.arxiv_2509_00165
