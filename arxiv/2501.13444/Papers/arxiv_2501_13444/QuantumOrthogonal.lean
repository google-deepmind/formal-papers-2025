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
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Tactic.FinCases

/-!
# Orthogonal Quantum QC-LDPC Matrix Pairs and Finite-Field Extensions

This module proves the quantum QC-LDPC orthogonality, Tanner graph isomorphism, concrete example
verification, and finite-field extension theorems from Daiki Komoto and Kenta Kasai, *Explicit
Construction of Quantum Quasi-Cyclic Low-Density Parity-Check Codes with Column Weight 2 and
Girth 12* (`arXiv:2501.13444v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_13444.hagiwaraImai_mul_transpose_eq_zero`,
  `Papers.arxiv_2501_13444.hagiwaraImai_isCSSPair`,
  `Papers.arxiv_2501_13444.quantumHX_mul_quantumHZ_transpose`,
  `Papers.arxiv_2501_13444.quantum_isCSSPair`,
  `Papers.arxiv_2501_13444.quantumCSSCode`: CSS orthogonality `HX * HZᵀ = 0` for the general
  `(J, 2m, P)` Hagiwara–Imai pair and its specialization to `(quantumHX m P, quantumHZ m P)`.
* `Papers.arxiv_2501_13444.rowRevPerm`, `Papers.arxiv_2501_13444.colSwapPerm`,
  `Papers.arxiv_2501_13444.hagiwaraImaiZ_eq_submatrix_hagiwaraImaiX`,
  `Papers.arxiv_2501_13444.hagiwaraImaiX_permMatrix_intertwine`,
  `Papers.arxiv_2501_13444.hagiwaraImaiTannerIso`,
  `Papers.arxiv_2501_13444.quantumHX_tannerGraph_iso_quantumHZ`: involution permutations
  intertwining `HX` and `HZ`, yielding explicit Tanner graph isomorphisms and equal girths at
  full `(J, 2m, P)` generality.
* `Papers.arxiv_2501_13444.quantumXArray_three_fortyNine_shifts`,
  `Papers.arxiv_2501_13444.quantumZArray_three_fortyNine_shifts`,
  `Papers.arxiv_2501_13444.quantum_three_fortyNine_isCSSPair`,
  `Papers.arxiv_2501_13444.quantum_three_fortyNine_finiteFieldExtCondition`: explicit shift
  tables, CSS orthogonality, and finite-field extension verification at `L = 6, P = 49`.
* `Papers.arxiv_2501_13444.quantum_finiteFieldExtCondition_of_pow_le`,
  `Papers.arxiv_2501_13444.quantum_finiteFieldExtCondition`,
  `Papers.arxiv_2501_13444.not_quantum_finiteFieldExtCondition_three_twentyFive`,
  `Papers.arxiv_2501_13444.not_quantum_finiteFieldExtCondition_six_1764`: verification of
  `FiniteFieldExtCondition` for `2 ^ (2 * m) ≤ P` and explicit counterexamples when `P < 2 ^ L`.
* `Papers.arxiv_2501_13444.rowOverlapFinset`,
  `Papers.arxiv_2501_13444.rowOverlapFinset_eq_empty_or_pair`,
  `Papers.arxiv_2501_13444.card_rowOverlapFinset_eq_zero_or_two`,
  `Papers.arxiv_2501_13444.rowOverlapLeftRightEquiv`,
  `Papers.arxiv_2501_13444.gammaLiftMatrix`,
  `Papers.arxiv_2501_13444.exists_isFiniteFieldExtPair_of_cycleProduct`,
  `Papers.arxiv_2501_13444.exists_nontrivial_isFiniteFieldExtPair`,
  `Papers.arxiv_2501_13444.symmGamma`,
  `Papers.arxiv_2501_13444.symmGammaLift_isFiniteFieldExtPair`,
  `Papers.arxiv_2501_13444.quantum_galoisField_extension`: row-overlap pairing, cycle-product
  extension over characteristic-`2` fields, symmetric graph-isomorphic extension pairs, and
  genuinely non-binary `GaloisField 2 e` (`2 ≤ e`) instantiation.

## Source correspondence

* `IEEE-conference-template-062824.tex:924-925, 930, 932-933`: `hagiwaraImai_isCSSPair`,
  `quantum_isCSSPair`, `quantumCSSCode`.
* `IEEE-conference-template-062824.tex:954-959`, `appendix.tex:161-179`: `rowRevPerm`,
  `colSwapPerm`,
  `hagiwaraImaiX_permMatrix_intertwine`, `hagiwaraImaiTannerIso`,
  `quantumHX_tannerGraph_iso_quantumHZ`.
* `IEEE-conference-template-062824.tex:1069-1070, 1072-1105`:
  `quantumXArray_three_fortyNine_shifts`, `quantumZArray_three_fortyNine_shifts`,
  `quantum_three_fortyNine_isCSSPair`, `quantum_three_fortyNine_finiteFieldExtCondition`.
* `IEEE-conference-template-062824.tex:1165-1174`:
  `card_rowOverlapFinset_eq_zero_or_two`, `rowOverlapLeftRightEquiv`,
  `exists_isFiniteFieldExtPair_of_cycleProduct`, `symmGammaLift_isFiniteFieldExtPair`,
  `quantum_galoisField_extension`.
* `IEEE-conference-template-062824.tex:1231-1235`, `appendix.tex:188-200`:
  `quantum_finiteFieldExtCondition`,
  `not_quantum_finiteFieldExtCondition_three_twentyFive`,
  `not_quantum_finiteFieldExtCondition_six_1764`.

## Formalization Notes

Theorem 9 (`\label{thr:q_nonbiqc_withgirth_12}`, `IEEE-conference-template-062824.tex:1231-1235`)
cites Definition 5 (`P > 0`) without a lower bound `P ≥ 2 ^ L` (for `L = 6, P = 25` and even for
`L = 12, P = 1764`, `FiniteFieldExtCondition` fails). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_13444

open Finset Matrix SimpleGraph TauCeti

/-! ### 1. Cyclic Block-Index Helpers and CSS Orthogonality -/

section CyclicHelpers

private lemma fin_pos_of_elem {m : ℕ} (l : Fin m) : 0 < m :=
  Nat.zero_lt_of_lt l.2

private lemma fin_eq_of_val_zmod_eq {m : ℕ} {a b : Fin m}
    (h : (a.1 : ZMod m) = (b.1 : ZMod m)) : a = b := by
  have hm : a.1 % m = b.1 % m := (ZMod.natCast_eq_natCast_iff a.1 b.1 m).mp h
  ext
  simpa [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] using hm

private lemma cyclicSub_val_zmod {m : ℕ} (l : Fin m) (j : ℕ) :
    ((cyclicSub l j).1 : ZMod m) = (l.1 : ZMod m) - (j : ZMod m) := by
  have hm : 0 < m := fin_pos_of_elem l
  have hle : j % m ≤ l.1 + m :=
    (Nat.lt_of_lt_of_le (Nat.mod_lt j hm) (Nat.le_add_left m l.1)).le
  rw [val_cyclicSub, ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self,
    add_zero, ZMod.natCast_mod]

private lemma cyclicNegAdd_val_zmod {m : ℕ} (j : ℕ) (l : Fin m) :
    ((cyclicNegAdd j l).1 : ZMod m) = (j : ZMod m) - (l.1 : ZMod m) := by
  have hm : 0 < m := fin_pos_of_elem l
  have hle : l.1 ≤ j % m + m := le_trans l.2.le (Nat.le_add_left m (j % m))
  rw [val_cyclicNegAdd, ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self,
    add_zero, ZMod.natCast_mod]

private lemma cyclicPred_val_zmod {m : ℕ} (l : Fin m) :
    ((cyclicPred l).1 : ZMod m) = (l.1 : ZMod m) - 1 := by
  rw [← cyclicSub_one, cyclicSub_val_zmod, Nat.cast_one]

private def cyclicSucc {m : ℕ} (l : Fin m) : Fin m :=
  ⟨(l.1 + 1) % m, Nat.mod_lt _ (fin_pos_of_elem l)⟩

private lemma cyclicSucc_val_zmod {m : ℕ} (l : Fin m) :
    ((cyclicSucc l).1 : ZMod m) = (l.1 : ZMod m) + 1 := by
  change (((l.1 + 1) % m : ℕ) : ZMod m) = (l.1 : ZMod m) + 1
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]

private lemma cyclicSub_injective {m : ℕ} (j : ℕ) :
    Function.Injective (fun l : Fin m ↦ cyclicSub l j) := by
  intro l₁ l₂ h
  apply fin_eq_of_val_zmod_eq
  have hz := congrArg (fun x : Fin m ↦ (x.1 : ZMod m)) h
  rw [cyclicSub_val_zmod, cyclicSub_val_zmod] at hz
  exact sub_left_inj.mp hz

private lemma cyclicNegAdd_involutive {m : ℕ} (a : ℕ) (l : Fin m) :
    cyclicNegAdd a (cyclicNegAdd a l) = l := by
  apply fin_eq_of_val_zmod_eq
  rw [cyclicNegAdd_val_zmod, cyclicNegAdd_val_zmod]
  ring

private def cyclicNegAddEquiv {m : ℕ} (a : ℕ) : Equiv.Perm (Fin m) where
  toFun := cyclicNegAdd a
  invFun := cyclicNegAdd a
  left_inv := cyclicNegAdd_involutive a
  right_inv := cyclicNegAdd_involutive a

private lemma cyclicSub_cyclicNegAdd_add {m : ℕ} (a b : ℕ) (l : Fin m) :
    cyclicSub (cyclicNegAdd (a + b) l) a = cyclicNegAdd b l := by
  apply fin_eq_of_val_zmod_eq
  rw [cyclicSub_val_zmod, cyclicNegAdd_val_zmod, cyclicNegAdd_val_zmod, Nat.cast_add]
  ring

private lemma cyclicNegAdd_cyclicNegAdd_add {m : ℕ} (a b : ℕ) (l : Fin m) :
    cyclicNegAdd b (cyclicNegAdd (a + b) l) = cyclicSub l a := by
  apply fin_eq_of_val_zmod_eq
  rw [cyclicNegAdd_val_zmod, cyclicNegAdd_val_zmod, cyclicSub_val_zmod, Nat.cast_add]
  ring

private lemma cyclicSub_cyclicNegAdd_rev {m J : ℕ} (j : Fin J) (l : Fin m) :
    cyclicSub (cyclicNegAdd (J - 1) l) (Fin.rev j).1 = cyclicNegAdd j.1 l := by
  apply fin_eq_of_val_zmod_eq
  have hJ : 1 ≤ J := Nat.succ_le_of_lt (Nat.zero_lt_of_lt j.2)
  have hj : j.1 ≤ J - 1 := Nat.le_pred_of_lt j.2
  rw [cyclicSub_val_zmod, cyclicNegAdd_val_zmod, cyclicNegAdd_val_zmod, Fin.val_rev]
  have hrev : J - (j.1 + 1) = J - 1 - j.1 := by omega
  rw [hrev, Nat.cast_sub hJ, Nat.cast_sub hj, Nat.cast_sub hJ, Nat.cast_one]
  ring

private lemma cyclicSub_cyclicSucc_one {m : ℕ} (l : Fin m) :
    cyclicSub (cyclicSucc l) 1 = l := by
  apply fin_eq_of_val_zmod_eq
  rw [cyclicSub_val_zmod, cyclicSucc_val_zmod, Nat.cast_one]
  ring

private lemma cyclicPred_cyclicSucc {m : ℕ} (l : Fin m) :
    cyclicPred (cyclicSucc l) = l := by
  rw [← cyclicSub_one, cyclicSub_cyclicSucc_one]

private lemma cyclicSub_cyclicNegAdd_one {m : ℕ} (k : ℕ) (l : Fin m) :
    cyclicSub (cyclicNegAdd k l) 1 = cyclicNegAdd k (cyclicSucc l) := by
  apply fin_eq_of_val_zmod_eq
  rw [cyclicSub_val_zmod, cyclicNegAdd_val_zmod, cyclicNegAdd_val_zmod, cyclicSucc_val_zmod,
    Nat.cast_one]
  ring

end CyclicHelpers

section CSSOrthogonality

private lemma zmod_sum_ite_eq_add_ite {P : ℕ} [NeZero P] (yX yZ a b : ZMod P) :
    (∑ x : ZMod P,
        (if yX = x + a then (1 : ZMod 2) else 0) *
          (if yZ = x + (-b) then (1 : ZMod 2) else 0)) =
      if yX - yZ = a + b then (1 : ZMod 2) else 0 := by
  have hsub : ∀ x : ZMod P, yZ = x + (-b) ↔ x = yZ + b := by
    intro x
    constructor
    · intro h
      calc x = x + (-b) + b := by ring
        _ = yZ + b := by rw [← h]
    · intro h
      calc yZ = (yZ + b) + (-b) := by ring
        _ = x + (-b) := by rw [← h]
  rw [Finset.sum_eq_single (yZ + b)]
  · have heq : (yX = yZ + b + a) ↔ (yX - yZ = a + b) := by
      constructor
      · intro h
        rw [h]
        ring
      · intro h
        calc yX = (yX - yZ) + yZ := by ring
          _ = (a + b) + yZ := by rw [h]
          _ = yZ + b + a := by ring
    simp [heq]
  · intro x _ hx
    have hne : yZ ≠ x + (-b) := fun h ↦ hx ((hsub x).mp h)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ (yZ + b)) hmem

/-- General Hagiwara–Imai CSS matrix orthogonality `H_X * H_Zᵀ = 0` over `ZMod 2` for any block
dimensions `(J, 2m, P)` and arbitrary shift tuples `f, g : Fin m → ZMod P`. -/
theorem hagiwaraImai_mul_transpose_eq_zero (J m P : ℕ) [NeZero P] (f g : Fin m → ZMod P) :
    qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := J) f g) *
      (qcMatrix (ZMod 2) (hagiwaraImaiZArray (J := J) f g))ᵀ = 0 := by
  ext rX rZ
  rcases rX with ⟨jX, yX⟩
  rcases rZ with ⟨jZ, yZ⟩
  rw [Matrix.mul_apply, Matrix.zero_apply, Fintype.sum_prod_type]
  have hsplit :
      (∑ x : Fin m ⊕ Fin m, ∑ y : ZMod P,
          qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := J) f g) (jX, yX) (x, y) *
            (qcMatrix (ZMod 2) (hagiwaraImaiZArray (J := J) f g))ᵀ (x, y) (jZ, yZ)) =
        (∑ l : Fin m, ∑ y : ZMod P,
            qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := J) f g) (jX, yX) (.inl l, y) *
              qcMatrix (ZMod 2) (hagiwaraImaiZArray (J := J) f g) (jZ, yZ) (.inl l, y)) +
          (∑ l : Fin m, ∑ y : ZMod P,
            qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := J) f g) (jX, yX) (.inr l, y) *
              qcMatrix (ZMod 2) (hagiwaraImaiZArray (J := J) f g) (jZ, yZ) (.inr l, y)) := by
    rw [Fintype.sum_sum_type]
    rfl
  rw [hsplit]
  have hinl :
      (∑ l : Fin m, ∑ y : ZMod P,
          qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := J) f g) (jX, yX) (.inl l, y) *
            qcMatrix (ZMod 2) (hagiwaraImaiZArray (J := J) f g) (jZ, yZ) (.inl l, y)) =
        ∑ l : Fin m,
          if yX - yZ = f (cyclicSub l jX.1) + g (cyclicNegAdd jZ.1 l) then (1 : ZMod 2) else 0 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [qcMatrix_apply, hagiwaraImaiXArray_inl, hagiwaraImaiZArray_inl, cpmPerm_apply]
    exact zmod_sum_ite_eq_add_ite yX yZ (f (cyclicSub l jX.1)) (g (cyclicNegAdd jZ.1 l))
  have hinr :
      (∑ l : Fin m, ∑ y : ZMod P,
          qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := J) f g) (jX, yX) (.inr l, y) *
            qcMatrix (ZMod 2) (hagiwaraImaiZArray (J := J) f g) (jZ, yZ) (.inr l, y)) =
        ∑ l : Fin m,
          if yX - yZ = g (cyclicSub l jX.1) + f (cyclicNegAdd jZ.1 l) then (1 : ZMod 2) else 0 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [qcMatrix_apply, hagiwaraImaiXArray_inr, hagiwaraImaiZArray_inr, cpmPerm_apply]
    exact zmod_sum_ite_eq_add_ite yX yZ (g (cyclicSub l jX.1)) (f (cyclicNegAdd jZ.1 l))
  rw [hinl, hinr]
  have hreindex :
      (∑ l : Fin m,
          if yX - yZ = g (cyclicSub l jX.1) + f (cyclicNegAdd jZ.1 l) then (1 : ZMod 2) else 0) =
        ∑ l : Fin m,
          if yX - yZ = f (cyclicSub l jX.1) + g (cyclicNegAdd jZ.1 l) then (1 : ZMod 2) else 0 := by
    refine Fintype.sum_equiv (cyclicNegAddEquiv (jX.1 + jZ.1)) _ _ fun l ↦ ?_
    change _ = if yX - yZ = f (cyclicSub (cyclicNegAdd (jX.1 + jZ.1) l) jX.1) +
        g (cyclicNegAdd jZ.1 (cyclicNegAdd (jX.1 + jZ.1) l)) then (1 : ZMod 2) else 0
    rw [cyclicSub_cyclicNegAdd_add, cyclicNegAdd_cyclicNegAdd_add, add_comm]
  rw [hreindex, CharTwo.add_self_eq_zero]

/-- General Hagiwara–Imai `(J, 2m, P)` CSS pair predicate over `ZMod 2`. -/
theorem hagiwaraImai_isCSSPair (J m P : ℕ) [NeZero P] (f g : Fin m → ZMod P) :
    IsCSSPair (qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := J) f g))
      (qcMatrix (ZMod 2) (hagiwaraImaiZArray (J := J) f g)) := by
  rw [isCSSPair_def]
  exact hagiwaraImai_mul_transpose_eq_zero J m P f g

/-- CSS orthogonality `\hat{H}_X \hat{H}_Zᵀ = 0` for the `(2, 2m, P)` quantum QC-LDPC matrices. -/
theorem quantumHX_mul_quantumHZ_transpose (m P : ℕ) [NeZero P] :
    quantumHX m P * (quantumHZ m P)ᵀ = 0 := by
  rw [quantumHX_def, quantumHZ_def, quantumXArray_def, quantumZArray_def]
  exact hagiwaraImai_mul_transpose_eq_zero 2 m P
    (powTwoLeftShifts m P) (powTwoRightShifts m P)

/-- The `(2, 2m, P)` quantum QC-LDPC pair `(quantumHX m P, quantumHZ m P)` forms a binary CSS
pair. -/
theorem quantum_isCSSPair (m P : ℕ) [NeZero P] :
    IsCSSPair (quantumHX m P) (quantumHZ m P) := by
  rw [isCSSPair_def]
  exact quantumHX_mul_quantumHZ_transpose m P

/-- Bundled CSS quantum error-correcting code for the `(2, 2m, P)` quantum QC-LDPC pair. -/
def quantumCSSCode (m P : ℕ) [NeZero P] :
    CSSCode (ZMod 2) ((Fin m ⊕ Fin m) × ZMod P) (Fin 2 × ZMod P) (Fin 2 × ZMod P) where
  checkX := quantumHX m P
  checkZ := quantumHZ m P
  comm := quantumHX_mul_quantumHZ_transpose m P

/-- The X parity-check matrix of `quantumCSSCode m P` is `quantumHX m P`. -/
@[simp]
theorem quantumCSSCode_checkX (m P : ℕ) [NeZero P] :
    (quantumCSSCode m P).checkX = quantumHX m P := by
  rfl

/-- The Z parity-check matrix of `quantumCSSCode m P` is `quantumHZ m P`. -/
@[simp]
theorem quantumCSSCode_checkZ (m P : ℕ) [NeZero P] :
    (quantumCSSCode m P).checkZ = quantumHZ m P := by
  rfl

end CSSOrthogonality

/-! ### 2. Graph Isomorphism Between `H_X` and `H_Z` -/

section GraphIsomorphism

/-- Involutive row reversal permutation `(j, y) ↦ (Fin.rev j, -y - 1)` on `Fin J × ZMod P`,
corresponding to `x ↦ -x + P * J - 1` modulo `P * J`. -/
def rowRevPerm (J P : ℕ) : Equiv.Perm (Fin J × ZMod P) where
  toFun p := (Fin.rev p.1, -p.2 - 1)
  invFun p := (Fin.rev p.1, -p.2 - 1)
  left_inv p := by
    ext
    · simp
    · simp only
      ring
  right_inv p := by
    ext
    · simp
    · simp only
      ring

@[simp, grind =]
theorem rowRevPerm_apply (J P : ℕ) (j : Fin J) (y : ZMod P) :
    rowRevPerm J P (j, y) = (Fin.rev j, -y - 1) := by
  rfl

@[simp]
theorem rowRevPerm_symm (J P : ℕ) : (rowRevPerm J P).symm = rowRevPerm J P := by
  rfl

theorem rowRevPerm_involutive (J P : ℕ) : Function.Involutive (rowRevPerm J P) :=
  (rowRevPerm J P).left_inv

/-- Involutive column block-swap and reversal permutation on `(Fin m ⊕ Fin m) × ZMod P`,
corresponding to `P_C = [[0, R], [R, 0]]` with `R ~ -x + P * J - 1 (mod P * m)`. -/
def colSwapPerm (J m P : ℕ) : Equiv.Perm ((Fin m ⊕ Fin m) × ZMod P) where
  toFun
    | (.inl l, x) => (.inr (cyclicNegAdd (J - 1) l), -x - 1)
    | (.inr l, x) => (.inl (cyclicNegAdd (J - 1) l), -x - 1)
  invFun
    | (.inl l, x) => (.inr (cyclicNegAdd (J - 1) l), -x - 1)
    | (.inr l, x) => (.inl (cyclicNegAdd (J - 1) l), -x - 1)
  left_inv c := by
    rcases c with ⟨l | l, x⟩ <;> simp [cyclicNegAdd_involutive]
  right_inv c := by
    rcases c with ⟨l | l, x⟩ <;> simp [cyclicNegAdd_involutive]

@[simp, grind =]
theorem colSwapPerm_inl (J m P : ℕ) (l : Fin m) (x : ZMod P) :
    colSwapPerm J m P (.inl l, x) = (.inr (cyclicNegAdd (J - 1) l), -x - 1) := by
  rfl

@[simp, grind =]
theorem colSwapPerm_inr (J m P : ℕ) (l : Fin m) (x : ZMod P) :
    colSwapPerm J m P (.inr l, x) = (.inl (cyclicNegAdd (J - 1) l), -x - 1) := by
  rfl

@[simp]
theorem colSwapPerm_symm (J m P : ℕ) : (colSwapPerm J m P).symm = colSwapPerm J m P := by
  rfl

theorem colSwapPerm_involutive (J m P : ℕ) : Function.Involutive (colSwapPerm J m P) :=
  (colSwapPerm J m P).left_inv

/-- Reversing rows by `rowRevPerm` and swapping/reversing columns by `colSwapPerm` transforms the
general `(J, 2m, P)` matrix `H_X` directly into `H_Z`. -/
theorem hagiwaraImaiZ_eq_submatrix_hagiwaraImaiX {R : Type*} [Zero R] [One R] {J m P : ℕ}
    (f g : Fin m → ZMod P) :
    qcMatrix R (hagiwaraImaiZArray (J := J) f g) =
      (qcMatrix R (hagiwaraImaiXArray (J := J) f g)).submatrix
        (rowRevPerm J P) (colSwapPerm J m P) := by
  ext ⟨j, y⟩ ⟨l | l, x⟩
  · simp only [qcMatrix_apply, Matrix.submatrix_apply, rowRevPerm_apply, colSwapPerm_inl,
      hagiwaraImaiZArray_inl, hagiwaraImaiXArray_inr, cpmPerm_apply, cyclicSub_cyclicNegAdd_rev]
    have heq : (y = x + -g (cyclicNegAdd j.1 l)) ↔
        (-y - 1 = -x - 1 + g (cyclicNegAdd j.1 l)) := by
      constructor <;> intro h
      · rw [h]
        ring
      · calc y = -(-y - 1) - 1 := by ring
          _ = -(-x - 1 + g (cyclicNegAdd j.1 l)) - 1 := by rw [h]
          _ = x + -g (cyclicNegAdd j.1 l) := by ring
    exact ite_congr (propext heq) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · simp only [qcMatrix_apply, Matrix.submatrix_apply, rowRevPerm_apply, colSwapPerm_inr,
      hagiwaraImaiZArray_inr, hagiwaraImaiXArray_inl, cpmPerm_apply, cyclicSub_cyclicNegAdd_rev]
    have heq : (y = x + -f (cyclicNegAdd j.1 l)) ↔
        (-y - 1 = -x - 1 + f (cyclicNegAdd j.1 l)) := by
      constructor <;> intro h
      · rw [h]
        ring
      · calc y = -(-y - 1) - 1 := by ring
          _ = -(-x - 1 + f (cyclicNegAdd j.1 l)) - 1 := by rw [h]
          _ = x + -f (cyclicNegAdd j.1 l) := by ring
    exact ite_congr (propext heq) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Reversing rows by `rowRevPerm` and swapping/reversing columns by `colSwapPerm` also transforms
the general `(J, 2m, P)` matrix `H_Z` back into `H_X`. -/
theorem hagiwaraImaiX_eq_submatrix_hagiwaraImaiZ {R : Type*} [Zero R] [One R] {J m P : ℕ}
    (f g : Fin m → ZMod P) :
    qcMatrix R (hagiwaraImaiXArray (J := J) f g) =
      (qcMatrix R (hagiwaraImaiZArray (J := J) f g)).submatrix
        (rowRevPerm J P) (colSwapPerm J m P) := by
  rw [hagiwaraImaiZ_eq_submatrix_hagiwaraImaiX]
  ext r c
  simp only [Matrix.submatrix_apply, rowRevPerm_involutive J P r, colSwapPerm_involutive J m P c]

private lemma permMatrix_mul_matrix_mul_permMatrix {α β R : Type*} [NonAssocSemiring R]
    [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
    (σ : Equiv.Perm α) (τ : Equiv.Perm β) (M : Matrix α β R) :
    σ.permMatrix R * M * τ.permMatrix R = M.submatrix σ τ.symm := by
  ext r c
  rw [Matrix.mul_apply, Matrix.submatrix_apply]
  have hmul : ∀ j, (σ.permMatrix R * M) r j = M (σ r) j := by
    intro j
    rw [Matrix.mul_apply, Equiv.Perm.permMatrix, Finset.sum_eq_single (σ r)]
    · simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    · intro k _ hk
      simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hk.symm]
    · intro hmem
      exact absurd (Finset.mem_univ (σ r)) hmem
  simp_rw [hmul]
  rw [Finset.sum_eq_single (τ.symm c)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · intro k _ hk
    have hne : τ k ≠ c := fun h ↦ hk (τ.symm_apply_eq.mpr h.symm).symm
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
  · intro hmem
    exact absurd (Finset.mem_univ (τ.symm c)) hmem

/-- Permutation-matrix intertwining `P_R * H_X * P_C = H_Z` for the general `(J, 2m, P)`
Hagiwara–Imai pair. -/
theorem hagiwaraImaiX_permMatrix_intertwine {R : Type*} [Semiring R] {J m P : ℕ} [NeZero P]
    (f g : Fin m → ZMod P) :
    (rowRevPerm J P).permMatrix R * qcMatrix R (hagiwaraImaiXArray (J := J) f g) *
        (colSwapPerm J m P).permMatrix R =
      qcMatrix R (hagiwaraImaiZArray (J := J) f g) := by
  rw [permMatrix_mul_matrix_mul_permMatrix, colSwapPerm_symm,
    ← hagiwaraImaiZ_eq_submatrix_hagiwaraImaiX]

/-- Symmetric permutation-matrix intertwining `P_R * H_Z * P_C = H_X` for the general `(J, 2m, P)`
Hagiwara–Imai pair. -/
theorem hagiwaraImaiZ_permMatrix_intertwine {R : Type*} [Semiring R] {J m P : ℕ} [NeZero P]
    (f g : Fin m → ZMod P) :
    (rowRevPerm J P).permMatrix R * qcMatrix R (hagiwaraImaiZArray (J := J) f g) *
        (colSwapPerm J m P).permMatrix R =
      qcMatrix R (hagiwaraImaiXArray (J := J) f g) := by
  rw [permMatrix_mul_matrix_mul_permMatrix, colSwapPerm_symm,
    ← hagiwaraImaiX_eq_submatrix_hagiwaraImaiZ]

/-- The row permutation matrix `P_R` is an involution (`P_R * P_R = 1`). -/
@[simp]
theorem rowRevPerm_permMatrix_sq (R : Type*) [NonAssocSemiring R] (J P : ℕ) [NeZero P] :
    (rowRevPerm J P).permMatrix R * (rowRevPerm J P).permMatrix R = 1 := by
  rw [← Matrix.permMatrix_mul]
  have h : rowRevPerm J P * rowRevPerm J P = 1 :=
    Equiv.Perm.ext fun x ↦ rowRevPerm_involutive J P x
  rw [h, Matrix.permMatrix_one]

/-- The column permutation matrix `P_C` is an involution (`P_C * P_C = 1`). -/
@[simp]
theorem colSwapPerm_permMatrix_sq (R : Type*) [NonAssocSemiring R] (J m P : ℕ) [NeZero P] :
    (colSwapPerm J m P).permMatrix R * (colSwapPerm J m P).permMatrix R = 1 := by
  rw [← Matrix.permMatrix_mul]
  have h : colSwapPerm J m P * colSwapPerm J m P = 1 :=
    Equiv.Perm.ext fun x ↦ colSwapPerm_involutive J m P x
  rw [h, Matrix.permMatrix_one]

/-- Explicit Tanner graph isomorphism between the `(J, 2m, P)` Hagiwara–Imai `X`-type and
`Z`-type parity-check matrices for arbitrary `J, m, P` and arbitrary shifts `f, g`. -/
def hagiwaraImaiTannerIso {R : Type*} [Zero R] [One R] {J m P : ℕ} (f g : Fin m → ZMod P) :
    (qcMatrix R (hagiwaraImaiXArray (J := J) f g)).tannerGraph ≃g
      (qcMatrix R (hagiwaraImaiZArray (J := J) f g)).tannerGraph where
  toEquiv := Equiv.sumCongr (colSwapPerm J m P) (rowRevPerm J P)
  map_rel_iff' := by
    intro a b
    rcases a with v | c <;> rcases b with v' | c'
    · simp
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Matrix.tannerGraph_adj_inl_inr]
      rw [hagiwaraImaiZ_eq_submatrix_hagiwaraImaiX, Matrix.submatrix_apply,
        rowRevPerm_involutive, colSwapPerm_involutive]
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, Matrix.tannerGraph_adj_inr_inl]
      rw [hagiwaraImaiZ_eq_submatrix_hagiwaraImaiX, Matrix.submatrix_apply,
        rowRevPerm_involutive, colSwapPerm_involutive]
    · simp

/-- The Tanner graphs of the general `(J, 2m, P)` Hagiwara–Imai pair have equal girth. -/
theorem hagiwaraImaiTannerIso_girth_eq {R : Type*} [Zero R] [One R] {J m P : ℕ}
    (f g : Fin m → ZMod P) :
    (qcMatrix R (hagiwaraImaiXArray (J := J) f g)).tannerGraph.girth =
      (qcMatrix R (hagiwaraImaiZArray (J := J) f g)).tannerGraph.girth :=
  (hagiwaraImaiTannerIso (R := R) f g).girth_eq

/-- The Tanner graphs of the general `(J, 2m, P)` Hagiwara–Imai pair have equal extended girth. -/
theorem hagiwaraImaiTannerIso_egirth_eq {R : Type*} [Zero R] [One R] {J m P : ℕ}
    (f g : Fin m → ZMod P) :
    (qcMatrix R (hagiwaraImaiXArray (J := J) f g)).tannerGraph.egirth =
      (qcMatrix R (hagiwaraImaiZArray (J := J) f g)).tannerGraph.egirth :=
  (hagiwaraImaiTannerIso (R := R) f g).egirth_eq

/-- Explicit Tanner graph isomorphism between `quantumHX m P` and `quantumHZ m P`. -/
def quantumHX_tannerGraph_iso_quantumHZ (m P : ℕ) :
    (quantumHX m P).tannerGraph ≃g (quantumHZ m P).tannerGraph where
  toEquiv := Equiv.sumCongr (colSwapPerm 2 m P) (rowRevPerm 2 P)
  map_rel_iff' := by
    rw [quantumHX_def, quantumHZ_def, quantumXArray_def, quantumZArray_def]
    exact (hagiwaraImaiTannerIso (R := ZMod 2)
      (powTwoLeftShifts m P) (powTwoRightShifts m P)).map_rel_iff'

/-- The Tanner graphs of `quantumHX m P` and `quantumHZ m P` have equal girth. -/
theorem quantumHX_tannerGraph_girth_eq (m P : ℕ) :
    (quantumHX m P).tannerGraph.girth = (quantumHZ m P).tannerGraph.girth :=
  (quantumHX_tannerGraph_iso_quantumHZ m P).girth_eq

/-- The Tanner graphs of `quantumHX m P` and `quantumHZ m P` have equal extended girth. -/
theorem quantumHX_tannerGraph_egirth_eq (m P : ℕ) :
    (quantumHX m P).tannerGraph.egirth = (quantumHZ m P).tannerGraph.egirth :=
  (quantumHX_tannerGraph_iso_quantumHZ m P).egirth_eq

end GraphIsomorphism

/-! ### 3. Concrete `(2, 6, 49)` Quantum QC-LDPC Matrix Pair -/

section ConcreteL6P49

/-- Explicit shift arrays for the `(2, 6, 49)` quantum `X`-type parity-check matrix:
`[[1, 2, 4 | 8, 16, 32], [4, 1, 2 | 32, 8, 16]]` modulo `49`. -/
theorem quantumXArray_three_fortyNine_shifts (j : Fin 2) :
    (fun l : Fin 3 ↦ quantumXArray 3 49 j (.inl l)) =
        (fun l ↦ cpmPerm ((![![1, 2, 4], ![4, 1, 2]] : Fin 2 → Fin 3 → ZMod 49) j l)) ∧
      (fun l : Fin 3 ↦ quantumXArray 3 49 j (.inr l)) =
        (fun l ↦ cpmPerm ((![![8, 16, 32], ![32, 8, 16]] : Fin 2 → Fin 3 → ZMod 49) j l)) := by
  constructor <;> funext l <;>
    fin_cases j <;> fin_cases l <;>
    simp only [quantumXArray_def, hagiwaraImaiXArray_inl, hagiwaraImaiXArray_inr,
      powTwoLeftShifts_apply, powTwoRightShifts_apply, val_cyclicSub] <;>
    rfl

/-- Explicit shift arrays for the `(2, 6, 49)` quantum `Z`-type parity-check matrix:
`[[41, 17, 33 | 48, 45, 47], [33, 41, 17 | 47, 48, 45]]` modulo `49`. -/
theorem quantumZArray_three_fortyNine_shifts (j : Fin 2) :
    (fun l : Fin 3 ↦ quantumZArray 3 49 j (.inl l)) =
        (fun l ↦ cpmPerm ((![![41, 17, 33], ![33, 41, 17]] : Fin 2 → Fin 3 → ZMod 49) j l)) ∧
      (fun l : Fin 3 ↦ quantumZArray 3 49 j (.inr l)) =
        (fun l ↦ cpmPerm ((![![48, 45, 47], ![47, 48, 45]] : Fin 2 → Fin 3 → ZMod 49) j l)) := by
  constructor <;> funext l <;>
    fin_cases j <;> fin_cases l <;>
    simp only [quantumZArray_def, hagiwaraImaiZArray_inl, hagiwaraImaiZArray_inr,
      powTwoLeftShifts_apply, powTwoRightShifts_apply, val_cyclicNegAdd] <;>
    rfl

/-- The `(2, 6, 49)` quantum QC-LDPC matrices form an orthogonal CSS pair. -/
theorem quantum_three_fortyNine_isCSSPair :
    IsCSSPair (quantumHX 3 49) (quantumHZ 3 49) :=
  quantum_isCSSPair 3 49

/-- The `(2, 6, 49)` power-of-two CPM tuples satisfy the finite-field extension condition even
though `49 < 2 ^ 6`. -/
theorem quantum_three_fortyNine_finiteFieldExtCondition :
    FiniteFieldExtCondition
      (fun l ↦ cpmPerm (powTwoLeftShifts 3 49 l))
      (fun l ↦ cpmPerm (powTwoRightShifts 3 49 l)) := by
  rw [finiteFieldExtCondition_iff]
  intro l l' hne k k' x h
  simp only [cpmPerm_apply, powTwoLeftShifts_apply, powTwoRightShifts_apply] at h
  have hcast :
      ((2 ^ (3 + (cyclicNegAdd k'.1 l).1) : ℕ) : ZMod 49) +
          ((2 ^ (cyclicSub l k.1).1 : ℕ) : ZMod 49) =
        ((2 ^ (3 + (cyclicNegAdd k'.1 l').1) : ℕ) : ZMod 49) +
          ((2 ^ (cyclicSub l' k.1).1 : ℕ) : ZMod 49) := by
    have h' : x + (((2 ^ (3 + (cyclicNegAdd k'.1 l).1) : ℕ) : ZMod 49) +
          ((2 ^ (cyclicSub l k.1).1 : ℕ) : ZMod 49)) =
        x + (((2 ^ (3 + (cyclicNegAdd k'.1 l').1) : ℕ) : ZMod 49) +
          ((2 ^ (cyclicSub l' k.1).1 : ℕ) : ZMod 49)) := by
      simpa [add_assoc] using h
    exact add_left_cancel h'
  rw [val_cyclicSub, val_cyclicSub, val_cyclicNegAdd, val_cyclicNegAdd] at hcast
  revert hne hcast
  fin_cases l <;> fin_cases l' <;> fin_cases k <;> fin_cases k' <;> decide

end ConcreteL6P49

/-! ### 4. Finite-Field Extension Condition for Power-of-Two Pairs -/

section PowerOfTwoExtCondition

/-- The power-of-two CPM tuple pair `(powTwoLeftShifts m P, powTwoRightShifts m P)` satisfies
`FiniteFieldExtCondition` whenever `1 ≤ m` and `2 ^ (2 * m) ≤ P`. -/
theorem quantum_finiteFieldExtCondition_of_pow_le {m P : ℕ} (hm : 1 ≤ m) (hP : 2 ^ (2 * m) ≤ P) :
    FiniteFieldExtCondition
      (fun l ↦ cpmPerm (powTwoLeftShifts m P l))
      (fun l ↦ cpmPerm (powTwoRightShifts m P l)) := by
  rw [finiteFieldExtCondition_iff]
  intro l l' hne k k' x h
  simp only [cpmPerm_apply, powTwoLeftShifts_apply, powTwoRightShifts_apply] at h
  set a := (cyclicSub l k.1).1
  set b := m + (cyclicNegAdd k'.1 l).1
  set a' := (cyclicSub l' k.1).1
  set b' := m + (cyclicNegAdd k'.1 l').1
  have hcast : ((2 ^ a + 2 ^ b : ℕ) : ZMod P) = ((2 ^ a' + 2 ^ b' : ℕ) : ZMod P) := by
    have h' : x + ((2 ^ a + 2 ^ b : ℕ) : ZMod P) = x + ((2 ^ a' + 2 ^ b' : ℕ) : ZMod P) := by
      simpa [Nat.cast_add, add_assoc, add_comm] using h
    exact add_left_cancel h'
  have ha_lt : a < m := (cyclicSub l k.1).2
  have ha'_lt : a' < m := (cyclicSub l' k.1).2
  have hb_ge : m ≤ b := Nat.le_add_right m _
  have hb'_ge : m ≤ b' := Nat.le_add_right m _
  have hb_lt : b < 2 * m := by
    have := (cyclicNegAdd k'.1 l).2
    omega
  have hb'_lt : b' < 2 * m := by
    have := (cyclicNegAdd k'.1 l').2
    omega
  have hsum_lt_pow : ∀ u v : ℕ, u < m → v < 2 * m → 2 ^ u + 2 ^ v < 2 ^ (2 * m) := by
    intro u v hu hv
    have hu_le : u < 2 * m - 1 := by omega
    have hv_le : v ≤ 2 * m - 1 := by omega
    have hpow_u : 2 ^ u < 2 ^ (2 * m - 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) hu_le
    have hpow_v : 2 ^ v ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) hv_le
    have hmul : 2 ^ (2 * m - 1) + 2 ^ (2 * m - 1) = 2 ^ (2 * m) := by
      have h2m : 2 * m = (2 * m - 1) + 1 := by omega
      conv_rhs => rw [h2m, pow_succ, mul_two]
    omega
  have hltP : 2 ^ a + 2 ^ b < P := lt_of_lt_of_le (hsum_lt_pow a b ha_lt hb_lt) hP
  have hltP' : 2 ^ a' + 2 ^ b' < P := lt_of_lt_of_le (hsum_lt_pow a' b' ha'_lt hb'_lt) hP
  have hmodP : (2 ^ a + 2 ^ b) % P = (2 ^ a' + 2 ^ b') % P :=
    (ZMod.natCast_eq_natCast_iff _ _ P).mp hcast
  have hnat : 2 ^ a + 2 ^ b = 2 ^ a' + 2 ^ b' := by
    rwa [Nat.mod_eq_of_lt hltP, Nat.mod_eq_of_lt hltP'] at hmodP
  have hmod2m : (2 ^ a + 2 ^ b) % 2 ^ m = 2 ^ a := by
    have hdvd : 2 ^ m ∣ 2 ^ b := Nat.pow_dvd_pow 2 hb_ge
    have hlt2m : 2 ^ a < 2 ^ m := Nat.pow_lt_pow_right (by decide : 1 < 2) ha_lt
    rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdvd, add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt hlt2m]
  have hmod2m' : (2 ^ a' + 2 ^ b') % 2 ^ m = 2 ^ a' := by
    have hdvd : 2 ^ m ∣ 2 ^ b' := Nat.pow_dvd_pow 2 hb'_ge
    have hlt2m : 2 ^ a' < 2 ^ m := Nat.pow_lt_pow_right (by decide : 1 < 2) ha'_lt
    rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdvd, add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt hlt2m]
  have hpow_eq : 2 ^ a = 2 ^ a' := by
    rw [← hmod2m, ← hmod2m', hnat]
  have ha_eq : a = a' := Nat.pow_right_injective (by decide : 1 < 2) hpow_eq
  exact hne (cyclicSub_injective k.1 (Fin.ext ha_eq))

/-- The power-of-two CPM tuple pair satisfies `FiniteFieldExtCondition` whenever `3 ≤ m`
(`L = 2 * m ≥ 6`) and `2 ^ (2 * m) ≤ P`. -/
theorem quantum_finiteFieldExtCondition {m P : ℕ} (hm : 3 ≤ m) (hP : 2 ^ (2 * m) ≤ P) :
    FiniteFieldExtCondition
      (fun l ↦ cpmPerm (powTwoLeftShifts m P l))
      (fun l ↦ cpmPerm (powTwoRightShifts m P l)) :=
  quantum_finiteFieldExtCondition_of_pow_le (by omega) hP

/-- Specialization of `quantum_finiteFieldExtCondition` to the girth-12 threshold
`P ≥ P₀ = 2 ^ (2 * m + 1)`. -/
theorem quantum_finiteFieldExtCondition_of_two_pow_succ {m P : ℕ} (hm : 3 ≤ m)
    (hP : 2 ^ (2 * m + 1) ≤ P) :
    FiniteFieldExtCondition
      (fun l ↦ cpmPerm (powTwoLeftShifts m P l))
      (fun l ↦ cpmPerm (powTwoRightShifts m P l)) :=
  quantum_finiteFieldExtCondition hm
    (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ (2 * m))) hP)

/-- Disproof of Theorem 9 without `P ≥ 2 ^ L`: when `m = 3`
(`L = 6`) and `P = 25`, Definition 5's hypotheses (`L ≥ 6` even, `P > 0`) hold yet
`FiniteFieldExtCondition` fails because `2^0 + 2^3 = 9 ≡ 34 = 2^1 + 2^5 (mod 25)`. -/
theorem not_quantum_finiteFieldExtCondition_three_twentyFive :
    ¬ FiniteFieldExtCondition
      (fun l ↦ cpmPerm (powTwoLeftShifts 3 25 l))
      (fun l ↦ cpmPerm (powTwoRightShifts 3 25 l)) := by
  intro h
  have hne := (finiteFieldExtCondition_iff _ _).mp h (show (0 : Fin 3) ≠ 1 by decide) 0 0 0
  simp only [cpmPerm_apply, powTwoLeftShifts_apply, powTwoRightShifts_apply, val_cyclicNegAdd,
    val_cyclicSub, Fin.val_zero, Fin.val_one] at hne
  exact hne (by decide)

/-- Disproof of Theorem 9 even when `P ≥ 2 ^ m` and girth
`12` holds: at `m = 6` (`L = 12`) and `P = 1764`, `FiniteFieldExtCondition` fails because
`2^2 + 2^11 = 2052 ≡ 288 = 2^5 + 2^8 (mod 1764)`. -/
theorem not_quantum_finiteFieldExtCondition_six_1764 :
    ¬ FiniteFieldExtCondition
      (fun l ↦ cpmPerm (powTwoLeftShifts 6 1764 l))
      (fun l ↦ cpmPerm (powTwoRightShifts 6 1764 l)) := by
  intro h
  have hne := (finiteFieldExtCondition_iff _ _).mp h (show (2 : Fin 6) ≠ 5 by decide) 0 1 0
  simp only [cpmPerm_apply, powTwoLeftShifts_apply, powTwoRightShifts_apply, val_cyclicNegAdd,
    val_cyclicSub, Fin.val_zero, Fin.val_one] at hne
  exact hne (by decide)

end PowerOfTwoExtCondition

/-! ### 5. Finite-Field Extension Theorem -/

section FiniteFieldExtension

/-- Finset of columns in which check row `rX` of `H_X` and check row `rZ` of `H_Z` both have
nonzero entries. -/
def rowOverlapFinset {m P : ℕ} [NeZero P] (f g : Fin m → ZMod P) (rX rZ : Fin 2 × ZMod P) :
    Finset ((Fin m ⊕ Fin m) × ZMod P) :=
  Finset.univ.filter fun c ↦
    qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := 2) f g) rX c ≠ 0 ∧
      qcMatrix (ZMod 2) (hagiwaraImaiZArray (J := 2) f g) rZ c ≠ 0

theorem rowOverlapFinset_def {m P : ℕ} [NeZero P] (f g : Fin m → ZMod P)
    (rX rZ : Fin 2 × ZMod P) :
    rowOverlapFinset f g rX rZ =
      Finset.univ.filter fun c ↦
        qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := 2) f g) rX c ≠ 0 ∧
          qcMatrix (ZMod 2) (hagiwaraImaiZArray (J := 2) f g) rZ c ≠ 0 := by
  rfl

@[simp, grind =]
theorem mem_rowOverlapFinset_iff {m P : ℕ} [NeZero P] (f g : Fin m → ZMod P)
    (rX rZ : Fin 2 × ZMod P) (c : (Fin m ⊕ Fin m) × ZMod P) :
    c ∈ rowOverlapFinset f g rX rZ ↔
      qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := 2) f g) rX c ≠ 0 ∧
        qcMatrix (ZMod 2) (hagiwaraImaiZArray (J := 2) f g) rZ c ≠ 0 := by
  simp [rowOverlapFinset_def]

private lemma mem_rowOverlapFinset_inl_iff {m P : ℕ} [NeZero P] (f g : Fin m → ZMod P)
    (k k' : Fin 2) (yX yZ x : ZMod P) (l : Fin m) :
    (.inl l, x) ∈ rowOverlapFinset f g (k, yX) (k', yZ) ↔
      x = yZ + g (cyclicNegAdd k'.1 l) ∧
        yX = cpmPerm (f (cyclicSub l k.1)) (cpmPerm (g (cyclicNegAdd k'.1 l)) yZ) := by
  simp only [mem_rowOverlapFinset_iff, qcMatrix_apply, hagiwaraImaiXArray_inl,
    hagiwaraImaiZArray_inl, cpmPerm_apply, ne_eq, ite_eq_right_iff, one_ne_zero, not_forall,
    not_false_eq_true, exists_prop, and_true]
  constructor
  · rintro ⟨hx, hz⟩
    have hx_eq : x = yZ + g (cyclicNegAdd k'.1 l) := by
      calc x = x + (-g (cyclicNegAdd k'.1 l)) + g (cyclicNegAdd k'.1 l) := by ring
        _ = yZ + g (cyclicNegAdd k'.1 l) := by rw [← hz]
    refine ⟨hx_eq, ?_⟩
    rw [hx, hx_eq]
  · rintro ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    ring

private lemma mem_rowOverlapFinset_inr_iff {m P : ℕ} [NeZero P] (f g : Fin m → ZMod P)
    (k k' : Fin 2) (yX yZ x : ZMod P) (l' : Fin m) :
    (.inr l', x) ∈ rowOverlapFinset f g (k, yX) (k', yZ) ↔
      x = yZ + f (cyclicSub (cyclicNegAdd (k.1 + k'.1) l') k.1) ∧
        yX = cpmPerm (f (cyclicSub (cyclicNegAdd (k.1 + k'.1) l') k.1))
          (cpmPerm (g (cyclicNegAdd k'.1 (cyclicNegAdd (k.1 + k'.1) l'))) yZ) := by
  simp only [mem_rowOverlapFinset_iff, qcMatrix_apply, hagiwaraImaiXArray_inr,
    hagiwaraImaiZArray_inr, cpmPerm_apply, ne_eq, ite_eq_right_iff, one_ne_zero, not_forall,
    not_false_eq_true, exists_prop, and_true]
  rw [cyclicSub_cyclicNegAdd_add, cyclicNegAdd_cyclicNegAdd_add]
  constructor
  · rintro ⟨hx, hz⟩
    have hx_eq : x = yZ + f (cyclicNegAdd k'.1 l') := by
      calc x = x + (-f (cyclicNegAdd k'.1 l')) + f (cyclicNegAdd k'.1 l') := by ring
        _ = yZ + f (cyclicNegAdd k'.1 l') := by rw [← hz]
    refine ⟨hx_eq, ?_⟩
    rw [hx, hx_eq]
    ring
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩ <;> ring

/-- Under `FiniteFieldExtCondition`, any `X`-check row `rX` and `Z`-check row `rZ` either do not
overlap (`rowOverlapFinset = ∅`) or overlap in exactly two columns `{c_L, c_R}`, one in `.inl`
and one in `.inr`, corresponding to a unique block index `l : Fin m`. -/
theorem rowOverlapFinset_eq_empty_or_pair {m P : ℕ} [NeZero P] {f g : Fin m → ZMod P}
    (hExt : FiniteFieldExtCondition (fun l ↦ cpmPerm (f l)) (fun l ↦ cpmPerm (g l)))
    (rX rZ : Fin 2 × ZMod P) :
    rowOverlapFinset f g rX rZ = ∅ ∨
      ∃ l : Fin m,
        rX.2 = cpmPerm (f (cyclicSub l rX.1.1)) (cpmPerm (g (cyclicNegAdd rZ.1.1 l)) rZ.2) ∧
          rowOverlapFinset f g rX rZ =
            {(.inl l, rZ.2 + g (cyclicNegAdd rZ.1.1 l)),
              (.inr (cyclicNegAdd (rX.1.1 + rZ.1.1) l), rZ.2 + f (cyclicSub l rX.1.1))} := by
  rcases rX with ⟨k, yX⟩
  rcases rZ with ⟨k', yZ⟩
  by_cases hex :
      ∃ l : Fin m, yX = cpmPerm (f (cyclicSub l k.1)) (cpmPerm (g (cyclicNegAdd k'.1 l)) yZ)
  · obtain ⟨l, hl⟩ := hex
    right
    refine ⟨l, hl, ?_⟩
    ext ⟨l₁ | l₁, x₁⟩
    · rw [Finset.mem_insert, Finset.mem_singleton, mem_rowOverlapFinset_inl_iff]
      simp only [Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, false_and, or_false]
      constructor
      · rintro ⟨rfl, hy⟩
        have hl₁ : l₁ = l := by
          by_contra hne
          exact (finiteFieldExtCondition_iff _ _).mp hExt hne k k' yZ (hy.symm.trans hl)
        subst hl₁
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, hl⟩
    · rw [Finset.mem_insert, Finset.mem_singleton, mem_rowOverlapFinset_inr_iff]
      simp only [Prod.mk.injEq, reduceCtorEq, false_and, Sum.inr.injEq, false_or]
      constructor
      · rintro ⟨rfl, hy⟩
        have hidx : cyclicNegAdd (k.1 + k'.1) l₁ = l := by
          by_contra hne
          exact (finiteFieldExtCondition_iff _ _).mp hExt hne k k' yZ (hy.symm.trans hl)
        have hl₁ : l₁ = cyclicNegAdd (k.1 + k'.1) l := by
          rw [← hidx, cyclicNegAdd_involutive]
        subst hl₁
        rw [cyclicNegAdd_involutive]
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        rw [cyclicNegAdd_involutive]
        exact ⟨rfl, hl⟩
  · left
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨l₁ | l₁, x₁⟩ hmem
    · rw [mem_rowOverlapFinset_inl_iff] at hmem
      exact hex ⟨l₁, hmem.2⟩
    · rw [mem_rowOverlapFinset_inr_iff] at hmem
      exact hex ⟨cyclicNegAdd (k.1 + k'.1) l₁, hmem.2⟩

/-- Under `FiniteFieldExtCondition`, the overlap between any `X`-check row and `Z`-check row
has cardinality `0` or `2`. -/
theorem card_rowOverlapFinset_eq_zero_or_two {m P : ℕ} [NeZero P] {f g : Fin m → ZMod P}
    (hExt : FiniteFieldExtCondition (fun l ↦ cpmPerm (f l)) (fun l ↦ cpmPerm (g l)))
    (rX rZ : Fin 2 × ZMod P) :
    (rowOverlapFinset f g rX rZ).card = 0 ∨ (rowOverlapFinset f g rX rZ).card = 2 := by
  rcases rowOverlapFinset_eq_empty_or_pair hExt rX rZ with h | ⟨l, _, h⟩
  · left
    simp [h]
  · right
    rw [h, Finset.card_pair]
    intro heq
    have hsum := congrArg Prod.fst heq
    cases hsum

/-- Explicit bijection between the left-block (`.inl`) and right-block (`.inr`) columns in
`rowOverlapFinset f g rX rZ`. -/
def rowOverlapLeftRightEquiv {m P : ℕ} [NeZero P] (f g : Fin m → ZMod P)
    (rX rZ : Fin 2 × ZMod P) :
    { c : (Fin m ⊕ Fin m) × ZMod P // c ∈ rowOverlapFinset f g rX rZ ∧ c.1.isLeft } ≃
      { c : (Fin m ⊕ Fin m) × ZMod P // c ∈ rowOverlapFinset f g rX rZ ∧ c.1.isRight } where
  toFun c := by
    rcases c with ⟨⟨l | l, x⟩, hc, hL⟩
    · refine ⟨(.inr (cyclicNegAdd (rX.1.1 + rZ.1.1) l), rZ.2 + f (cyclicSub l rX.1.1)), ?_, rfl⟩
      rcases rX with ⟨k, yX⟩
      rcases rZ with ⟨k', yZ⟩
      rw [mem_rowOverlapFinset_inl_iff] at hc
      rw [mem_rowOverlapFinset_inr_iff, cyclicNegAdd_involutive]
      exact ⟨rfl, hc.2⟩
    · simp at hL
  invFun c := by
    rcases c with ⟨⟨l' | l', x⟩, hc, hR⟩
    · simp at hR
    · refine ⟨(.inl (cyclicNegAdd (rX.1.1 + rZ.1.1) l'),
          rZ.2 + g (cyclicNegAdd rZ.1.1 (cyclicNegAdd (rX.1.1 + rZ.1.1) l'))), ?_, rfl⟩
      rcases rX with ⟨k, yX⟩
      rcases rZ with ⟨k', yZ⟩
      rw [mem_rowOverlapFinset_inr_iff] at hc
      rw [mem_rowOverlapFinset_inl_iff]
      exact ⟨rfl, hc.2⟩
  left_inv c := by
    rcases c with ⟨⟨l | l, x⟩, hc, hL⟩
    · rcases rX with ⟨k, yX⟩
      rcases rZ with ⟨k', yZ⟩
      rw [mem_rowOverlapFinset_inl_iff] at hc
      ext
      · simp [cyclicNegAdd_involutive]
      · simp [cyclicNegAdd_involutive, hc.1]
    · simp at hL
  right_inv c := by
    rcases c with ⟨⟨l' | l', x⟩, hc, hR⟩
    · simp at hR
    · rcases rX with ⟨k, yX⟩
      rcases rZ with ⟨k', yZ⟩
      rw [mem_rowOverlapFinset_inr_iff] at hc
      ext
      · simp [cyclicNegAdd_involutive]
      · simp [hc.1]

/-- Lifting unit edge weights `γ : Fin 2 → (Fin m ⊕ Fin m) × ZMod P → Kˣ` onto the `1`-entries
of the `(2, 2m, P)` Hagiwara–Imai `X`-type parity-check matrix. -/
def gammaLiftMatrix {m P : ℕ} {K : Type*} [MonoidWithZero K] (f g : Fin m → ZMod P)
    (γ : Fin 2 → (Fin m ⊕ Fin m) × ZMod P → Kˣ) :
    Matrix (Fin 2 × ZMod P) ((Fin m ⊕ Fin m) × ZMod P) K :=
  Matrix.of fun r c ↦
    if qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := 2) f g) r c ≠ 0 then (γ r.1 c : K) else 0

theorem gammaLiftMatrix_def {m P : ℕ} {K : Type*} [MonoidWithZero K] (f g : Fin m → ZMod P)
    (γ : Fin 2 → (Fin m ⊕ Fin m) × ZMod P → Kˣ) :
    gammaLiftMatrix f g γ = Matrix.of fun r c ↦
      if qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := 2) f g) r c ≠ 0 then (γ r.1 c : K) else 0 := by
  rfl

@[simp, grind =]
theorem gammaLiftMatrix_apply {m P : ℕ} {K : Type*} [MonoidWithZero K] (f g : Fin m → ZMod P)
    (γ : Fin 2 → (Fin m ⊕ Fin m) × ZMod P → Kˣ) (r : Fin 2 × ZMod P)
    (c : (Fin m ⊕ Fin m) × ZMod P) :
    gammaLiftMatrix f g γ r c =
      if qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := 2) f g) r c ≠ 0 then (γ r.1 c : K) else 0 := by
  rfl

/-- `gammaLiftMatrix f g γ` has the exact nonzero support of the binary `X`-type check matrix
over any nontrivial ring `K`. -/
theorem gammaLiftMatrix_hasSameSupport {m P : ℕ} {K : Type*} [Semiring K] [Nontrivial K]
    (f g : Fin m → ZMod P) (γ : Fin 2 → (Fin m ⊕ Fin m) × ZMod P → Kˣ) :
    HasSameSupport (gammaLiftMatrix f g γ)
      (qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := 2) f g)) := by
  rw [hasSameSupport_iff]
  intro r c
  rw [gammaLiftMatrix_apply]
  split_ifs with h
  · exact iff_of_true (Units.ne_zero (γ r.1 c)) h
  · exact iff_of_false (not_not.mpr rfl) h

private def extColL {m P : ℕ} (g : Fin m → ZMod P) (k' : Fin 2) (yZ : ZMod P) (i : Fin m) :
    (Fin m ⊕ Fin m) × ZMod P :=
  (.inl i, yZ + g (cyclicNegAdd k'.1 i))

private def extColR {m P : ℕ} (f : Fin m → ZMod P) (k' : Fin 2) (yZ : ZMod P) (i : Fin m) :
    (Fin m ⊕ Fin m) × ZMod P :=
  (.inr (cyclicNegAdd k'.1 i), yZ + f i)

private def extStepRatio {m P : ℕ} {K : Type*} [CommGroup K]
    (γ : Fin 2 → (Fin m ⊕ Fin m) × ZMod P → K) (f g : Fin m → ZMod P) (k' : Fin 2)
    (yZ : ZMod P) (i : Fin m) : K :=
  (γ 0 (extColL g k' yZ i) / γ 0 (extColR f k' yZ i)) *
    (γ 1 (extColR f k' yZ i) / γ 1 (extColL g k' yZ (cyclicSucc i)))

private def extDeltaL {m P : ℕ} {K : Type*} [CommGroup K]
    (γ : Fin 2 → (Fin m ⊕ Fin m) × ZMod P → K) (f g : Fin m → ZMod P) (k' : Fin 2)
    (yZ : ZMod P) (i : Fin m) : K :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1), extStepRatio γ f g k' yZ j

private def extDeltaR {m P : ℕ} {K : Type*} [CommGroup K]
    (γ : Fin 2 → (Fin m ⊕ Fin m) × ZMod P → K) (f g : Fin m → ZMod P) (k' : Fin 2)
    (yZ : ZMod P) (i : Fin m) : K :=
  (γ 0 (extColL g k' yZ i) / γ 0 (extColR f k' yZ i)) * extDeltaL γ f g k' yZ i

private def cyclicSuccEquiv (m : ℕ) : Equiv.Perm (Fin m) where
  toFun := cyclicSucc
  invFun := cyclicPred
  left_inv := cyclicPred_cyclicSucc
  right_inv l := by
    apply fin_eq_of_val_zmod_eq
    rw [cyclicSucc_val_zmod, cyclicPred_val_zmod]
    ring

private lemma ext_prod_stepRatio_eq_one {m P : ℕ} {K : Type*} [CommGroup K]
    (γ : Fin 2 → (Fin m ⊕ Fin m) × ZMod P → K) (f g : Fin m → ZMod P) (k' : Fin 2) (yZ : ZMod P)
    (hCycle :
      (∏ l : Fin m, γ 1 (extColL g k' yZ l) / γ 0 (extColL g k' yZ l)) =
        (∏ l' : Fin m,
          γ 1 (.inr l', yZ + f (cyclicNegAdd k'.1 l')) /
            γ 0 (.inr l', yZ + f (cyclicNegAdd k'.1 l')))) :
    (∏ i : Fin m, extStepRatio γ f g k' yZ i) = 1 := by
  have hsplit :
      (∏ i : Fin m, extStepRatio γ f g k' yZ i) =
        ((∏ i : Fin m, γ 0 (extColL g k' yZ i)) /
            (∏ i : Fin m, γ 1 (extColL g k' yZ (cyclicSucc i)))) *
          (∏ i : Fin m, γ 1 (extColR f k' yZ i) / γ 0 (extColR f k' yZ i)) := by
    simp only [extStepRatio, Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_mul_inv]
    rw [mul_mul_mul_comm, mul_comm ((∏ x, γ 0 (extColR f k' yZ x))⁻¹), ← mul_mul_mul_comm]
  have hsucc :
      (∏ i : Fin m, γ 1 (extColL g k' yZ (cyclicSucc i))) =
        ∏ i : Fin m, γ 1 (extColL g k' yZ i) :=
    Fintype.prod_equiv (cyclicSuccEquiv m) _ _ fun _ ↦ rfl
  have hright :
      (∏ i : Fin m, γ 1 (extColR f k' yZ i) / γ 0 (extColR f k' yZ i)) =
        ∏ l' : Fin m,
          γ 1 (.inr l', yZ + f (cyclicNegAdd k'.1 l')) /
            γ 0 (.inr l', yZ + f (cyclicNegAdd k'.1 l')) := by
    refine Fintype.prod_equiv (cyclicNegAddEquiv k'.1) _ _ fun i ↦ ?_
    change γ 1 (extColR f k' yZ i) / γ 0 (extColR f k' yZ i) =
      γ 1 (.inr (cyclicNegAdd k'.1 i), yZ + f (cyclicNegAdd k'.1 (cyclicNegAdd k'.1 i))) /
        γ 0 (.inr (cyclicNegAdd k'.1 i), yZ + f (cyclicNegAdd k'.1 (cyclicNegAdd k'.1 i)))
    rw [cyclicNegAdd_involutive]
    rfl
  have hleft :
      ((∏ i : Fin m, γ 0 (extColL g k' yZ i)) /
          (∏ i : Fin m, γ 1 (extColL g k' yZ i))) =
        (∏ l : Fin m, γ 1 (extColL g k' yZ l) / γ 0 (extColL g k' yZ l))⁻¹ := by
    rw [Finset.prod_div_distrib, inv_div]
  rw [hsplit, hsucc, hright, hleft, ← hCycle, inv_mul_cancel]

private lemma extDeltaL_cyclicSucc {m P : ℕ} {K : Type*} [CommGroup K]
    (γ : Fin 2 → (Fin m ⊕ Fin m) × ZMod P → K) (f g : Fin m → ZMod P) (k' : Fin 2) (yZ : ZMod P)
    (hprod : (∏ i : Fin m, extStepRatio γ f g k' yZ i) = 1) (i : Fin m) :
    extDeltaL γ f g k' yZ (cyclicSucc i) =
      extDeltaL γ f g k' yZ i * extStepRatio γ f g k' yZ i := by
  have hm : 0 < m := fin_pos_of_elem i
  have hnotin : i ∉ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1) := by simp
  by_cases hi : i.1 + 1 < m
  · have hval : (cyclicSucc i).1 = i.1 + 1 := Nat.mod_eq_of_lt hi
    have hfilt : Finset.univ.filter (fun j : Fin m ↦ j.1 < (cyclicSucc i).1) =
        insert i (Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hval,
        Fin.ext_iff]
      omega
    rw [extDeltaL, hfilt, Finset.prod_insert hnotin, mul_comm]
    rfl
  · have him : i.1 + 1 = m := by
      have := i.2
      omega
    have hval : (cyclicSucc i).1 = 0 := by
      change (i.1 + 1) % m = 0
      rw [him, Nat.mod_self]
    have hfilt0 : Finset.univ.filter (fun j : Fin m ↦ j.1 < (cyclicSucc i).1) = ∅ := by
      ext j
      simp [hval]
    have hlhs : extDeltaL γ f g k' yZ (cyclicSucc i) = 1 := by
      rw [extDeltaL, hfilt0, Finset.prod_empty]
    have hfilt_univ :
        insert i (Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1)) = Finset.univ := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        Fin.ext_iff]
      have := j.2
      omega
    have hrhs : extDeltaL γ f g k' yZ i * extStepRatio γ f g k' yZ i = 1 := by
      rw [mul_comm, extDeltaL, ← Finset.prod_insert hnotin, hfilt_univ, hprod]
    rw [hlhs, hrhs]

/-- Under `FiniteFieldExtCondition`, any `Kˣ`-valued edge assignment `γ` on `H_X` satisfying the
`2m`-cycle product condition around every `Z`-check row extends to an orthogonal non-binary CSS pair
`(H_Γ, H_Δ)` over any characteristic-`2` field `K`. -/
theorem exists_isFiniteFieldExtPair_of_cycleProduct {m P : ℕ} [NeZero P] {K : Type*}
    [Field K] [CharP K 2] {f g : Fin m → ZMod P}
    (hExt : FiniteFieldExtCondition (fun l ↦ cpmPerm (f l)) (fun l ↦ cpmPerm (g l)))
    (γ : Fin 2 → (Fin m ⊕ Fin m) × ZMod P → Kˣ)
    (hCycle : ∀ (k' : Fin 2) (yZ : ZMod P),
      (∏ l : Fin m,
        γ 1 (.inl l, yZ + g (cyclicNegAdd k'.1 l)) /
          γ 0 (.inl l, yZ + g (cyclicNegAdd k'.1 l))) =
      (∏ l' : Fin m,
        γ 1 (.inr l', yZ + f (cyclicNegAdd k'.1 l')) /
          γ 0 (.inr l', yZ + f (cyclicNegAdd k'.1 l')))) :
    ∃ HDelta : Matrix (Fin 2 × ZMod P) ((Fin m ⊕ Fin m) × ZMod P) K,
      IsFiniteFieldExtPair
        (qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := 2) f g))
        (qcMatrix (ZMod 2) (hagiwaraImaiZArray (J := 2) f g))
        (gammaLiftMatrix f g γ) HDelta := by
  let HDelta : Matrix (Fin 2 × ZMod P) ((Fin m ⊕ Fin m) × ZMod P) K :=
    Matrix.of fun rZ c ↦
      match c with
      | (.inl l, x) =>
          if x = rZ.2 + g (cyclicNegAdd rZ.1.1 l) then (extDeltaL γ f g rZ.1 rZ.2 l).val else 0
      | (.inr l', x) =>
          if x = rZ.2 + f (cyclicNegAdd rZ.1.1 l') then
            (extDeltaR γ f g rZ.1 rZ.2 (cyclicNegAdd rZ.1.1 l')).val
          else 0
  refine ⟨HDelta, gammaLiftMatrix_hasSameSupport f g γ, ?_, ?_⟩
  · rw [hasSameSupport_iff]
    intro ⟨k', yZ⟩ ⟨c, x⟩
    rcases c with l | l'
    · simp only [HDelta, Matrix.of_apply, qcMatrix_apply, hagiwaraImaiZArray_inl, cpmPerm_apply]
      have heq : x = yZ + g (cyclicNegAdd k'.1 l) ↔ yZ = x + -g (cyclicNegAdd k'.1 l) := by
        constructor <;> intro h
        · rw [h]
          ring
        · calc x = x + -g (cyclicNegAdd k'.1 l) + g (cyclicNegAdd k'.1 l) := by ring
            _ = yZ + g (cyclicNegAdd k'.1 l) := by rw [← h]
      by_cases hx : x = yZ + g (cyclicNegAdd k'.1 l)
      · have hz : yZ = x + -g (cyclicNegAdd k'.1 l) := heq.mp hx
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, ite_eq_left_iff.mpr fun h ↦ absurd hz h]
        exact iff_of_true (Units.ne_zero _) one_ne_zero
      · have hz : ¬ yZ = x + -g (cyclicNegAdd k'.1 l) := fun h ↦ hx (heq.mpr h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, ite_eq_right_iff.mpr fun h ↦ absurd h hz]
        exact iff_of_false (not_not.mpr rfl) (not_not.mpr rfl)
    · simp only [HDelta, Matrix.of_apply, qcMatrix_apply, hagiwaraImaiZArray_inr, cpmPerm_apply]
      have heq : x = yZ + f (cyclicNegAdd k'.1 l') ↔ yZ = x + -f (cyclicNegAdd k'.1 l') := by
        constructor <;> intro h
        · rw [h]
          ring
        · calc x = x + -f (cyclicNegAdd k'.1 l') + f (cyclicNegAdd k'.1 l') := by ring
            _ = yZ + f (cyclicNegAdd k'.1 l') := by rw [← h]
      by_cases hx : x = yZ + f (cyclicNegAdd k'.1 l')
      · have hz : yZ = x + -f (cyclicNegAdd k'.1 l') := heq.mp hx
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, ite_eq_left_iff.mpr fun h ↦ absurd hz h]
        exact iff_of_true (Units.ne_zero _) one_ne_zero
      · have hz : ¬ yZ = x + -f (cyclicNegAdd k'.1 l') := fun h ↦ hx (heq.mpr h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, ite_eq_right_iff.mpr fun h ↦ absurd h hz]
        exact iff_of_false (not_not.mpr rfl) (not_not.mpr rfl)
  · rw [isCSSPair_def]
    ext ⟨k, yX⟩ ⟨k', yZ⟩
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hsub :
        (∑ c : (Fin m ⊕ Fin m) × ZMod P,
            gammaLiftMatrix f g γ (k, yX) c * (HDelta)ᵀ c (k', yZ)) =
          ∑ c ∈ rowOverlapFinset f g (k, yX) (k', yZ),
            gammaLiftMatrix f g γ (k, yX) c * HDelta (k', yZ) c := by
      rw [← Finset.sum_subset (Finset.subset_univ (rowOverlapFinset f g (k, yX) (k', yZ)))]
      · rfl
      · intro c _ hc
        rw [mem_rowOverlapFinset_iff, not_and] at hc
        by_cases hx : qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := 2) f g) (k, yX) c = 0
        · simp only [gammaLiftMatrix_apply, hx, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul]
        · have hz : qcMatrix (ZMod 2) (hagiwaraImaiZArray (J := 2) f g) (k', yZ) c = 0 := by
            by_contra hnz
            exact hc hx hnz
          have hd0 : HDelta (k', yZ) c = 0 := by
            rcases c with ⟨l | l', x⟩
            · simp only [HDelta, Matrix.of_apply]
              split_ifs with heq
              · exfalso
                simp only [qcMatrix_apply, hagiwaraImaiZArray_inl, cpmPerm_apply,
                  ite_eq_right_iff, one_ne_zero] at hz
                exact hz (by rw [heq]; ring)
              · rfl
            · simp only [HDelta, Matrix.of_apply]
              split_ifs with heq
              · exfalso
                simp only [qcMatrix_apply, hagiwaraImaiZArray_inr, cpmPerm_apply,
                  ite_eq_right_iff, one_ne_zero] at hz
                exact hz (by rw [heq]; ring)
              · rfl
          simp [hd0]
    rw [hsub]
    rcases rowOverlapFinset_eq_empty_or_pair hExt (k, yX) (k', yZ) with hempty | ⟨l, hl, hpair⟩
    · rw [hempty, Finset.sum_empty]
    · rw [hpair, Finset.sum_pair (by intro h; cases h)]
      have hX_L : qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := 2) f g) (k, yX)
          (.inl l, yZ + g (cyclicNegAdd k'.1 l)) ≠ 0 := by
        simp only [qcMatrix_apply, hagiwaraImaiXArray_inl, cpmPerm_apply, ne_eq,
          ite_eq_right_iff, one_ne_zero, not_forall, not_false_eq_true, exists_prop, and_true]
        simpa [cpmPerm_apply] using hl
      have hX_R : qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := 2) f g) (k, yX)
          (.inr (cyclicNegAdd (k.1 + k'.1) l), yZ + f (cyclicSub l k.1)) ≠ 0 := by
        simp only [qcMatrix_apply, hagiwaraImaiXArray_inr, cpmPerm_apply,
          cyclicSub_cyclicNegAdd_add, ne_eq, ite_eq_right_iff, one_ne_zero, not_forall,
          not_false_eq_true, exists_prop, and_true]
        have h' : yX = yZ + g (cyclicNegAdd k'.1 l) + f (cyclicSub l k.1) := by
          simpa [cpmPerm_apply] using hl
        rw [h']
        ring
      simp only [gammaLiftMatrix_apply, hX_L, hX_R, ne_eq, not_false_eq_true, ↓reduceIte,
        HDelta, Matrix.of_apply, cyclicNegAdd_cyclicNegAdd_add]
      have hprod : (∏ i : Fin m, extStepRatio γ f g k' yZ i) = 1 :=
        ext_prod_stepRatio_eq_one γ f g k' yZ (hCycle k' yZ)
      have heq_unit :
          γ k (.inl l, yZ + g (cyclicNegAdd k'.1 l)) * extDeltaL γ f g k' yZ l =
            γ k (.inr (cyclicNegAdd (k.1 + k'.1) l), yZ + f (cyclicSub l k.1)) *
              extDeltaR γ f g k' yZ (cyclicSub l k.1) := by
        fin_cases k
        · change γ 0 (extColL g k' yZ l) * extDeltaL γ f g k' yZ l =
              γ 0 (.inr (cyclicNegAdd (0 + k'.1) l), yZ + f (cyclicSub l 0)) *
                extDeltaR γ f g k' yZ (cyclicSub l 0)
          simp only [Nat.zero_add, cyclicSub_zero]
          change γ 0 (extColL g k' yZ l) * extDeltaL γ f g k' yZ l =
            γ 0 (extColR f k' yZ l) *
              ((γ 0 (extColL g k' yZ l) / γ 0 (extColR f k' yZ l)) * extDeltaL γ f g k' yZ l)
          calc γ 0 (extColL g k' yZ l) * extDeltaL γ f g k' yZ l
              = (γ 0 (extColR f k' yZ l) *
                  (γ 0 (extColL g k' yZ l) / γ 0 (extColR f k' yZ l))) *
                  extDeltaL γ f g k' yZ l := by rw [mul_div_cancel]
            _ = γ 0 (extColR f k' yZ l) *
                  ((γ 0 (extColL g k' yZ l) / γ 0 (extColR f k' yZ l)) *
                    extDeltaL γ f g k' yZ l) := by ac_rfl
        · let i : Fin m := cyclicPred l
          have hl_eq : l = cyclicSucc i := by
            apply fin_eq_of_val_zmod_eq
            rw [cyclicSucc_val_zmod, cyclicPred_val_zmod]
            ring
          have hsub1 : cyclicSub l 1 = i := by
            rw [hl_eq, cyclicSub_cyclicSucc_one]
          have hr1 : cyclicNegAdd (1 + k'.1) l = cyclicNegAdd k'.1 i := by
            apply fin_eq_of_val_zmod_eq
            rw [cyclicNegAdd_val_zmod, cyclicNegAdd_val_zmod, cyclicPred_val_zmod, Nat.cast_add,
              Nat.cast_one]
            ring
          have hdelta : extDeltaL γ f g k' yZ (cyclicSucc i) =
              extDeltaL γ f g k' yZ i * extStepRatio γ f g k' yZ i :=
            extDeltaL_cyclicSucc γ f g k' yZ hprod i
          change γ 1 (extColL g k' yZ l) * extDeltaL γ f g k' yZ l =
              γ 1 (.inr (cyclicNegAdd (1 + k'.1) l), yZ + f (cyclicSub l 1)) *
                extDeltaR γ f g k' yZ (cyclicSub l 1)
          rw [hsub1, hr1]
          conv_lhs => rw [hl_eq, hdelta]
          change γ 1 (extColL g k' yZ (cyclicSucc i)) *
              (extDeltaL γ f g k' yZ i *
                ((γ 0 (extColL g k' yZ i) / γ 0 (extColR f k' yZ i)) *
                  (γ 1 (extColR f k' yZ i) / γ 1 (extColL g k' yZ (cyclicSucc i))))) =
            γ 1 (extColR f k' yZ i) *
              ((γ 0 (extColL g k' yZ i) / γ 0 (extColR f k' yZ i)) * extDeltaL γ f g k' yZ i)
          calc γ 1 (extColL g k' yZ (cyclicSucc i)) *
                (extDeltaL γ f g k' yZ i *
                  ((γ 0 (extColL g k' yZ i) / γ 0 (extColR f k' yZ i)) *
                    (γ 1 (extColR f k' yZ i) / γ 1 (extColL g k' yZ (cyclicSucc i)))))
              = (γ 1 (extColL g k' yZ (cyclicSucc i)) *
                  (γ 1 (extColR f k' yZ i) / γ 1 (extColL g k' yZ (cyclicSucc i)))) *
                  ((γ 0 (extColL g k' yZ i) / γ 0 (extColR f k' yZ i)) *
                    extDeltaL γ f g k' yZ i) := by ac_rfl
            _ = γ 1 (extColR f k' yZ i) *
                  ((γ 0 (extColL g k' yZ i) / γ 0 (extColR f k' yZ i)) *
                    extDeltaL γ f g k' yZ i) := by rw [mul_div_cancel]
      have heq_K :
          (γ k (.inl l, yZ + g (cyclicNegAdd k'.1 l))).val * (extDeltaL γ f g k' yZ l).val =
            (γ k (.inr (cyclicNegAdd (k.1 + k'.1) l), yZ + f (cyclicSub l k.1))).val *
              (extDeltaR γ f g k' yZ (cyclicSub l k.1)).val := by
        simpa [Units.val_mul] using congrArg (Units.val : Kˣ → K) heq_unit
      rw [heq_K, CharTwo.add_self_eq_zero]

/-- Explicit genuinely non-binary finite-field extension over any characteristic-`2` field `K`
admitting an element `α : Kˣ` with `(α : K) ≠ 1`, preserving Tanner graphs and girths. -/
theorem exists_nontrivial_isFiniteFieldExtPair {m P : ℕ} [NeZero P] (hm : 1 ≤ m) {K : Type*}
    [Field K] [CharP K 2] (α : Kˣ) (hα : (α : K) ≠ 1) {f g : Fin m → ZMod P}
    (hExt : FiniteFieldExtCondition (fun l ↦ cpmPerm (f l)) (fun l ↦ cpmPerm (g l))) :
    ∃ HGamma HDelta : Matrix (Fin 2 × ZMod P) ((Fin m ⊕ Fin m) × ZMod P) K,
      IsFiniteFieldExtPair
        (qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := 2) f g))
        (qcMatrix (ZMod 2) (hagiwaraImaiZArray (J := 2) f g))
        HGamma HDelta ∧
      (∃ r c, HGamma r c ≠ 0 ∧ HGamma r c ≠ 1) ∧
      HGamma.tannerGraph = (qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := 2) f g)).tannerGraph ∧
      HDelta.tannerGraph = (qcMatrix (ZMod 2) (hagiwaraImaiZArray (J := 2) f g)).tannerGraph ∧
      HGamma.tannerGraph.girth =
        (qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := 2) f g)).tannerGraph.girth ∧
      HDelta.tannerGraph.girth =
        (qcMatrix (ZMod 2) (hagiwaraImaiZArray (J := 2) f g)).tannerGraph.girth := by
  let γ : Fin 2 → (Fin m ⊕ Fin m) × ZMod P → Kˣ := fun k c ↦
    match c with
    | (.inl l, _) => if l.1 = 0 then (if k = 0 then α else α ^ 2) else (if k = 0 then 1 else α)
    | (.inr _, _) => if k = 0 then 1 else α
  have hCycle : ∀ (k' : Fin 2) (yZ : ZMod P),
      (∏ l : Fin m,
        γ 1 (.inl l, yZ + g (cyclicNegAdd k'.1 l)) /
          γ 0 (.inl l, yZ + g (cyclicNegAdd k'.1 l))) =
      (∏ l' : Fin m,
        γ 1 (.inr l', yZ + f (cyclicNegAdd k'.1 l')) /
          γ 0 (.inr l', yZ + f (cyclicNegAdd k'.1 l'))) := by
    intro k' yZ
    have hL : ∀ l : Fin m,
        γ 1 (.inl l, yZ + g (cyclicNegAdd k'.1 l)) /
          γ 0 (.inl l, yZ + g (cyclicNegAdd k'.1 l)) = α := by
      intro l
      by_cases hl : l.1 = 0
      · simp [γ, hl, pow_two]
      · simp [γ, hl]
    have hR : ∀ l' : Fin m,
        γ 1 (.inr l', yZ + f (cyclicNegAdd k'.1 l')) /
          γ 0 (.inr l', yZ + f (cyclicNegAdd k'.1 l')) = α := by
      intro l'
      simp [γ]
    simp [hL, hR]
  obtain ⟨HDelta, hExtPair⟩ := exists_isFiniteFieldExtPair_of_cycleProduct hExt γ hCycle
  refine ⟨gammaLiftMatrix f g γ, HDelta, hExtPair, ?_,
    hExtPair.sameSupportX.tannerGraph_eq, hExtPair.sameSupportZ.tannerGraph_eq, ?_, ?_⟩
  · let l0 : Fin m := ⟨0, hm⟩
    refine ⟨(0, f l0), (.inl l0, 0), ?_⟩
    have hHX : qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := 2) f g) (0, f l0) (.inl l0, 0) ≠ 0 := by
      simp [qcMatrix_apply, hagiwaraImaiXArray_inl, cpmPerm_apply]
    simp only [gammaLiftMatrix_apply, hHX, ne_eq, not_false_eq_true, ↓reduceIte, γ]
    exact ⟨Units.ne_zero α, hα⟩
  · rw [hExtPair.sameSupportX.tannerGraph_eq]
  · rw [hExtPair.sameSupportZ.tannerGraph_eq]

/-- Explicit genuinely non-binary finite-field extension of `(quantumHX m P, quantumHZ m P)` over
`GaloisField 2 e` (`2 ≤ e`) for any `3 ≤ m` and `2 ^ (2 * m) ≤ P`, preserving Tanner graphs and
girths. -/
theorem quantum_galoisField_extension {m P e : ℕ} (hm : 3 ≤ m) (hP : 2 ^ (2 * m) ≤ P)
    (he : 2 ≤ e) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : NeZero P := ⟨(lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hP).ne'⟩
    ∃ HGamma HDelta : Matrix (Fin 2 × ZMod P) ((Fin m ⊕ Fin m) × ZMod P) (GaloisField 2 e),
      IsFiniteFieldExtPair (quantumHX m P) (quantumHZ m P) HGamma HDelta ∧
      (∃ r c, HGamma r c ≠ 0 ∧ HGamma r c ≠ 1) ∧
      HGamma.tannerGraph = (quantumHX m P).tannerGraph ∧
      HDelta.tannerGraph = (quantumHZ m P).tannerGraph ∧
      HGamma.tannerGraph.girth = (quantumHX m P).tannerGraph.girth ∧
      HDelta.tannerGraph.girth = (quantumHZ m P).tannerGraph.girth := by
  classical
  have hprime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hPpos : 0 < P := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hP
  have hNeZeroP : NeZero P := ⟨hPpos.ne'⟩
  have hcard : Nat.card (GaloisField 2 e) = 2 ^ e :=
    GaloisField.card 2 e (by omega)
  have hFintype : Fintype (GaloisField 2 e) := Fintype.ofFinite (GaloisField 2 e)
  have hcard_fin : 2 < Fintype.card (GaloisField 2 e) := by
    rw [← Nat.card_eq_fintype_card, hcard]
    have h4 : 4 ≤ 2 ^ e := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he
    omega
  let S : Finset (GaloisField 2 e) := (Finset.univ.erase 0).erase 1
  have hS_pos : 0 < S.card := by
    have h1 : (Finset.univ : Finset (GaloisField 2 e)).card - 2 ≤ S.card := by
      have ha : (Finset.univ : Finset (GaloisField 2 e)).card - 1 ≤
          (Finset.univ.erase (0 : GaloisField 2 e)).card := Finset.pred_card_le_card_erase
      have hb : (Finset.univ.erase (0 : GaloisField 2 e)).card - 1 ≤ S.card :=
        Finset.pred_card_le_card_erase
      omega
    rw [Finset.card_univ] at h1
    omega
  obtain ⟨αval, hαmem⟩ := Finset.card_pos.mp hS_pos
  have hαmem' : αval ∈ (Finset.univ.erase (0 : GaloisField 2 e)).erase 1 := hαmem
  have hα0 : αval ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hαmem').2).1
  have hα1 : αval ≠ 1 := (Finset.mem_erase.mp hαmem').1
  let α : (GaloisField 2 e)ˣ := Units.mk0 αval hα0
  have hExt := quantum_finiteFieldExtCondition hm hP
  obtain ⟨HGamma, HDelta, hPair, hNonBin, hGX, hGZ, hGirthX, hGirthZ⟩ :=
    exists_nontrivial_isFiniteFieldExtPair (by omega : 1 ≤ m) α hα1 hExt
  rw [← quantumXArray_def, ← quantumHX_def] at hPair hGX hGirthX
  rw [← quantumZArray_def, ← quantumHZ_def] at hPair hGZ hGirthZ
  exact ⟨HGamma, HDelta, hPair, hNonBin, hGX, hGZ, hGirthX, hGirthZ⟩

/-- Symmetric weight assignment on a `(2, 2m, P)` block array: assigns `α` at `(k = 0, l = 0)`
(both `.inl 0` and `.inr 0`) and `1` elsewhere, so `(H_Γ, H_Δ)` stays strictly graph-isomorphic
under `rowRevPerm 2 P` and `colSwapPerm 2 m P`. -/
def symmGamma {m P : ℕ} {K : Type*} [One K] (α : K) :
    Fin 2 → (Fin m ⊕ Fin m) × ZMod P → K
  | ⟨0, _⟩, (.inl ⟨0, _⟩, _) => α
  | ⟨0, _⟩, (.inr ⟨0, _⟩, _) => α
  | _, _ => 1

@[simp]
theorem symmGamma_zero_inl_zero {m P : ℕ} {K : Type*} [One K] (α : K) (hm : 0 < m)
    (x : ZMod P) : symmGamma α 0 (.inl ⟨0, hm⟩, x) = α := by rfl

@[simp]
theorem symmGamma_zero_inr_zero {m P : ℕ} {K : Type*} [One K] (α : K) (hm : 0 < m)
    (x : ZMod P) : symmGamma α 0 (.inr ⟨0, hm⟩, x) = α := by rfl

@[simp]
theorem symmGamma_one {m P : ℕ} {K : Type*} [One K] (α : K)
    (c : (Fin m ⊕ Fin m) × ZMod P) : symmGamma α 1 c = 1 := by
  rcases c with ⟨l | l, x⟩ <;> rfl

private lemma symmGamma_zero_inl_eq {m P : ℕ} {K : Type*} [One K] (α : K) (l : Fin m)
    (x : ZMod P) : symmGamma α 0 (.inl l, x) = if l.1 = 0 then α else 1 := by
  rcases l with ⟨_ | _, _⟩ <;> rfl

private lemma symmGamma_zero_inr_eq {m P : ℕ} {K : Type*} [One K] (α : K) (l : Fin m)
    (x : ZMod P) : symmGamma α 0 (.inr l, x) = if l.1 = 0 then α else 1 := by
  rcases l with ⟨_ | _, _⟩ <;> rfl

/-- When `1 ≤ m`, `[Field K]`, `[CharP K 2]`, and `FiniteFieldExtCondition f g` holds, defining
`H_Γ := gammaLiftMatrix f g (symmGamma α)` and
`H_Δ := H_Γ.submatrix (rowRevPerm 2 P) (colSwapPerm 2 m P)` gives a symmetric finite-field
extension pair satisfying `H_Γ * H_Δᵀ = 0` and preserving both `rowRevPerm`/`colSwapPerm`
intertwining (`H_Γ.tannerGraph ≃g H_Δ.tannerGraph`) and identical supports to `(H_X, H_Z)`. -/
theorem symmGammaLift_isFiniteFieldExtPair {m P : ℕ} [NeZero P] (hm : 1 ≤ m) {K : Type*}
    [Field K] [CharP K 2] (α : Kˣ) {f g : Fin m → ZMod P}
    (hExt : FiniteFieldExtCondition (fun l ↦ cpmPerm (f l)) (fun l ↦ cpmPerm (g l))) :
    let HGamma := gammaLiftMatrix f g (symmGamma α)
    let HDelta := HGamma.submatrix (rowRevPerm 2 P) (colSwapPerm 2 m P)
    IsFiniteFieldExtPair
        (qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := 2) f g))
        (qcMatrix (ZMod 2) (hagiwaraImaiZArray (J := 2) f g))
        HGamma HDelta ∧
      HGamma.tannerGraph = (qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := 2) f g)).tannerGraph ∧
      HDelta.tannerGraph = (qcMatrix (ZMod 2) (hagiwaraImaiZArray (J := 2) f g)).tannerGraph := by
  dsimp only
  set HGamma := gammaLiftMatrix f g (symmGamma α)
  set HDelta := HGamma.submatrix (rowRevPerm 2 P) (colSwapPerm 2 m P)
  have hSuppX := gammaLiftMatrix_hasSameSupport f g (symmGamma α)
  have hSuppZ : HasSameSupport HDelta (qcMatrix (ZMod 2) (hagiwaraImaiZArray (J := 2) f g)) := by
    rw [hasSameSupport_iff]
    intro r c
    have hZ := hagiwaraImaiZ_eq_submatrix_hagiwaraImaiX (R := ZMod 2) (J := 2) f g
    have hZrc : qcMatrix (ZMod 2) (hagiwaraImaiZArray (J := 2) f g) r c =
        qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := 2) f g)
          (rowRevPerm 2 P r) (colSwapPerm 2 m P c) := by
      simpa [Matrix.submatrix_apply] using congrArg (fun M ↦ M r c) hZ
    rw [hZrc]
    exact (hasSameSupport_iff _ _).mp hSuppX (rowRevPerm 2 P r) (colSwapPerm 2 m P c)
  have hCSS : IsCSSPair HGamma HDelta := by
    rw [isCSSPair_def]
    ext ⟨k, yX⟩ ⟨k', yZ⟩
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hsub :
        (∑ c : (Fin m ⊕ Fin m) × ZMod P, HGamma (k, yX) c * (HDelta)ᵀ c (k', yZ)) =
          ∑ c ∈ rowOverlapFinset f g (k, yX) (k', yZ),
            HGamma (k, yX) c * HDelta (k', yZ) c := by
      rw [← Finset.sum_subset (Finset.subset_univ (rowOverlapFinset f g (k, yX) (k', yZ)))]
      · rfl
      · intro c _ hc
        rw [mem_rowOverlapFinset_iff, not_and] at hc
        by_cases hx : qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := 2) f g) (k, yX) c = 0
        · simp only [HGamma, gammaLiftMatrix_apply, ne_eq, hx, not_true_eq_false, ite_false,
            zero_mul]
        · have hz : qcMatrix (ZMod 2) (hagiwaraImaiZArray (J := 2) f g) (k', yZ) c = 0 := by
            by_contra hnz; exact hc hx hnz
          have hd0 : HDelta (k', yZ) c = 0 := by
            by_contra hdnz
            exact (((hasSameSupport_iff _ _).mp hSuppZ (k', yZ) c).mp hdnz) hz
          rw [Matrix.transpose_apply, hd0, mul_zero]
    rw [hsub]
    rcases rowOverlapFinset_eq_empty_or_pair hExt (k, yX) (k', yZ) with hempty | ⟨l, _, hpair⟩
    · rw [hempty, Finset.sum_empty]
    · rw [hpair, Finset.sum_pair (by intro h; cases h)]
      set cL : (Fin m ⊕ Fin m) × ZMod P := (.inl l, yZ + g (cyclicNegAdd k'.1 l))
      set cR : (Fin m ⊕ Fin m) × ZMod P :=
        (.inr (cyclicNegAdd (k.1 + k'.1) l), yZ + f (cyclicSub l k.1))
      have hcL_mem : cL ∈ rowOverlapFinset f g (k, yX) (k', yZ) := by
        rw [hpair]; exact Finset.mem_insert_self _ _
      have hcR_mem : cR ∈ rowOverlapFinset f g (k, yX) (k', yZ) := by
        rw [hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [mem_rowOverlapFinset_iff] at hcL_mem hcR_mem
      have hsymm_eq : symmGamma α k cL * symmGamma α (Fin.rev k') (colSwapPerm 2 m P cL) =
          symmGamma α k cR * symmGamma α (Fin.rev k') (colSwapPerm 2 m P cR) := by
        have hzero : (cyclicNegAdd (m := m) 0 l).1 = 0 ↔ l.1 = 0 := by
          constructor <;> intro hl0
          · have h0 := cyclicNegAdd_val_zmod (m := m) 0 l
            rw [hl0, Nat.cast_zero, zero_sub] at h0
            have hz : (l.1 : ZMod m) = (⟨0, hm⟩ : Fin m).1 := by
              rw [Fin.val_mk, Nat.cast_zero]; exact neg_eq_zero.mp h0.symm
            exact congrArg Fin.val (fin_eq_of_val_zmod_eq hz)
          · have h0 := cyclicNegAdd_val_zmod (m := m) 0 l
            rw [hl0, Nat.cast_zero, sub_zero] at h0
            exact congrArg Fin.val (fin_eq_of_val_zmod_eq (b := ⟨0, hm⟩) (by simpa using h0))
        have hcyc_1_2 : (cyclicNegAdd (m := m) 1 (cyclicNegAdd 2 l)).1 = 0 ↔
            (cyclicNegAdd (m := m) 1 l).1 = 0 := by
          have hz12 : ((cyclicNegAdd (m := m) 1 (cyclicNegAdd 2 l)).1 : ZMod m) =
              -((cyclicNegAdd (m := m) 1 l).1 : ZMod m) := by
            rw [cyclicNegAdd_val_zmod, cyclicNegAdd_val_zmod, cyclicNegAdd_val_zmod]
            push_cast; ring
          constructor <;> intro h0
          · have hzero : ((cyclicNegAdd (m := m) 1 l).1 : ZMod m) = (⟨0, hm⟩ : Fin m).1 := by
              rw [h0, Nat.cast_zero] at hz12; simpa using (neg_eq_zero.mp hz12.symm)
            exact congrArg Fin.val (fin_eq_of_val_zmod_eq hzero)
          · have hzero : ((cyclicNegAdd (m := m) 1 (cyclicNegAdd 2 l)).1 : ZMod m) =
                (⟨0, hm⟩ : Fin m).1 := by
              rw [h0, Nat.cast_zero, neg_zero] at hz12; simpa using hz12
            exact congrArg Fin.val (fin_eq_of_val_zmod_eq hzero)
        have hrev0 : Fin.rev (0 : Fin 2) = 1 := rfl
        have hrev1 : Fin.rev (1 : Fin 2) = 0 := rfl
        rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.mp ⟨k', rfl⟩ with rfl | rfl
        · simp only [hrev0, symmGamma_one, mul_one, cL, cR, Fin.val_zero, Nat.add_zero,
            colSwapPerm_inl, colSwapPerm_inr, symmGamma_zero_inl_eq, symmGamma_zero_inr_eq, hzero]
        · simp only [hrev1, cL, cR, Fin.val_zero, Fin.val_one, Nat.zero_add,
            colSwapPerm_inl, colSwapPerm_inr, cyclicNegAdd_involutive,
            symmGamma_zero_inl_eq, symmGamma_zero_inr_eq, mul_comm]
        · simp only [hrev0, symmGamma_one, mul_one]
        · simp only [hrev1, symmGamma_one, one_mul, cL, cR, Fin.val_one,
            colSwapPerm_inl, colSwapPerm_inr, symmGamma_zero_inl_eq,
            symmGamma_zero_inr_eq, hcyc_1_2]
      have hZL : qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := 2) f g)
          (Fin.rev k', -yZ - 1) (colSwapPerm 2 m P cL) ≠ 0 := by
        have h := hcL_mem.2
        rw [hagiwaraImaiZ_eq_submatrix_hagiwaraImaiX (R := ZMod 2) (J := 2) f g,
          Matrix.submatrix_apply, rowRevPerm_apply] at h
        exact h
      have hZR : qcMatrix (ZMod 2) (hagiwaraImaiXArray (J := 2) f g)
          (Fin.rev k', -yZ - 1) (colSwapPerm 2 m P cR) ≠ 0 := by
        have h := hcR_mem.2
        rw [hagiwaraImaiZ_eq_submatrix_hagiwaraImaiX (R := ZMod 2) (J := 2) f g,
          Matrix.submatrix_apply, rowRevPerm_apply] at h
        exact h
      have hval : HGamma (k, yX) cL * HDelta (k', yZ) cL =
          HGamma (k, yX) cR * HDelta (k', yZ) cR := by
        have hGL : HGamma (k, yX) cL = (symmGamma α k cL).val := by
          dsimp only [HGamma]
          rw [gammaLiftMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hcL_mem.1 h)]
        have hGR : HGamma (k, yX) cR = (symmGamma α k cR).val := by
          dsimp only [HGamma]
          rw [gammaLiftMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hcR_mem.1 h)]
        have hDL : HDelta (k', yZ) cL =
            (symmGamma α (Fin.rev k') (colSwapPerm 2 m P cL)).val := by
          dsimp only [HDelta, HGamma]
          rw [Matrix.submatrix_apply, rowRevPerm_apply, gammaLiftMatrix_apply,
            ite_eq_left_iff.mpr (fun h ↦ absurd hZL h)]
        have hDR : HDelta (k', yZ) cR =
            (symmGamma α (Fin.rev k') (colSwapPerm 2 m P cR)).val := by
          dsimp only [HDelta, HGamma]
          rw [Matrix.submatrix_apply, rowRevPerm_apply, gammaLiftMatrix_apply,
            ite_eq_left_iff.mpr (fun h ↦ absurd hZR h)]
        rw [hGL, hGR, hDL, hDR]
        simpa [Units.val_mul] using congrArg (Units.val : Kˣ → K) hsymm_eq
      rw [hval, CharTwo.add_self_eq_zero]
  exact ⟨⟨hSuppX, hSuppZ, hCSS⟩, hSuppX.tannerGraph_eq, hSuppZ.tannerGraph_eq⟩

end FiniteFieldExtension

end Papers.arxiv_2501_13444
