module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Futorny, Santanu Tantubay,
   "Representations of Hamiltonian Lie algebras", arXiv:2503.00749,
   https://arxiv.org/abs/2503.00749, DOI: https://doi.org/10.1016/j.jalgebra.2026.03.026.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.SymplecticCartan
public import PaperLib.Algebra.MvPolynomial.SubspaceEval
public import PaperLib.RepresentationTheory.Lie.LocallyNilpotentIrreducible
public import Papers.arxiv_2503_00749.ShenLarsson

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.Weights.Diagonalizable

/-!
# Root-Vector Dichotomy, Polynomial Operators `g₁(s)`, `g₂(s)`, and Degree-4 Coefficients

This module formalizes the first half of Section 3 of Vyacheslav Futorny and Santanu Tantubay,
*Representations of Hamiltonian Lie algebras* (`arXiv:2503.00749v3`,
`Type_H.tex`), under standard Lean axioms.

1. **Root-vector dichotomy and polynomial coefficient extraction**:
   `root_vector_injective_or_locallyNilpotent` and
   `finiteDimensional_iff_forall_root_locallyNilpotent` formalize Lemma `\label{fd}` over `ℂ`,
   and `end_coeff_mem_of_forall_int_eval_mem` (together with its `Finsupp` counterpart
   `finsupp_end_coeff_mem_of_forall_int_eval_mem`) formalizes the Vandermonde subspace extraction
   principle of Lemma `\label{la}` on `ℤ^{2n}`.
2. **Explicit generator actions on homogeneous tensors**:
   `lie_hamGen_single_inl`, `lie_hamGen_single_inr`, and `lie_hamGen_single_inl_add_inr` give the
   explicit formulas for the actions of `h_{e_i}`, `h_{e_{n+i}}`, and `h_{e_i + e_{n+j}}` (`i ≠ j`)
   on `v ⊗ t^k` in `ShenLarsson n α β V`.
3. **Polynomial operators `g₁(s)`, `g₂(s)` and degree-4 coefficient table**:
   `RankOneIdx`, `rankOnePoly`, and `rankOneElem` decompose the quadratic family `s \bar{s}ᵀ` in
   `sp (Fin n) ℂ`; `g1Eval`, `g2Eval`, and `deg4Op` formalize `g₁(s), g₂(s) ∈ End_ℂ(V)[s]` and the
   homogeneous degree-4 part of `g₂(s)`, verifying all six rows of the degree-4 monomial table.

## Main declarations

* `Papers.arxiv_2503_00749.root_vector_injective_or_locallyNilpotent`,
  `Papers.arxiv_2503_00749.finiteDimensional_iff_forall_root_locallyNilpotent`,
  `Papers.arxiv_2503_00749.end_coeff_mem_of_forall_int_eval_mem`,
  `Papers.arxiv_2503_00749.finsupp_end_coeff_mem_of_forall_int_eval_mem`.
* `Papers.arxiv_2503_00749.lie_hamGen_single_inl`,
  `Papers.arxiv_2503_00749.lie_hamGen_single_inr`,
  `Papers.arxiv_2503_00749.lie_hamGen_single_inl_add_inr`.
* `Papers.arxiv_2503_00749.RankOneIdx`, `Papers.arxiv_2503_00749.rankOnePoly`,
  `Papers.arxiv_2503_00749.rankOneElem`, `Papers.arxiv_2503_00749.sympBarDotPoly`,
  `Papers.arxiv_2503_00749.g1Eval`, `Papers.arxiv_2503_00749.g2LeftScalarPoly`,
  `Papers.arxiv_2503_00749.g2Eval`, `Papers.arxiv_2503_00749.deg4Op`.
* `Papers.arxiv_2503_00749.deg4Coeff_inl_pow_four`,
  `Papers.arxiv_2503_00749.deg4Coeff_inl_sq_inl_sq`,
  `Papers.arxiv_2503_00749.deg4Coeff_inr_pow_four`,
  `Papers.arxiv_2503_00749.deg4Coeff_inr_sq_inr_sq`,
  `Papers.arxiv_2503_00749.deg4Coeff_inl_sq_inr_sq`,
  `Papers.arxiv_2503_00749.deg4Coeff_inl_cube_inr`.

## Source correspondence

In `Type_H.tex` (`arXiv:2503.00749v3`), Section 3:
* Lemma `\label{fd}` (lines 162–168): `root_vector_injective_or_locallyNilpotent`,
  `finiteDimensional_iff_forall_root_locallyNilpotent`.
* Lemma `\label{la}` (lines 179–181): `end_coeff_mem_of_forall_int_eval_mem`,
  `finsupp_end_coeff_mem_of_forall_int_eval_mem`.
* Polynomials `g₁(s), g₂(s)` and the degree-4 table (lines 183–223): `g1Eval`, `g2Eval`, `deg4Op`,
  `deg4Coeff_inl_pow_four`, `deg4Coeff_inl_sq_inl_sq`, `deg4Coeff_inr_pow_four`,
  `deg4Coeff_inr_sq_inr_sq`, `deg4Coeff_inl_sq_inr_sq`, `deg4Coeff_inl_cube_inr`.
* Explicit generator actions (lines 225–231): `lie_hamGen_single_inl`, `lie_hamGen_single_inr`,
  `lie_hamGen_single_inl_add_inr`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_00749

open Matrix LieAlgebra LieModule Module MvPolynomial
open LieAlgebra.Symplectic

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Root-Vector Dichotomy and Integer-Lattice Polynomial Extraction -/

section Preliminaries

/-- Over `ℂ`, for a finite-dimensional Lie algebra `g`, a Cartan subalgebra `H`, and an irreducible
`g`-module `V`, every root vector `x ∈ rootSpace H α` acts either injectively or locally
nilpotently on `V`. -/
theorem root_vector_injective_or_locallyNilpotent
    {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [LieModule.IsIrreducible ℂ g V]
    {α : H.root} {x : g} (hx : x ∈ rootSpace H (α : H → ℂ)) :
    Function.Injective (LieModule.toEnd ℂ g V x) ∨
      ∀ m : V, ∃ k : ℕ, ((LieModule.toEnd ℂ g V x) ^ k) m = 0 :=
  LieModule.injective_or_forall_exists_pow_toEnd_eq_zero_of_mem_rootSpace hx

/-- Over `ℂ`, for a finite-dimensional Lie algebra `g` with nondegenerate Killing form and a Cartan
subalgebra `H`, an irreducible `g`-module `V` is finite-dimensional over `ℂ` if and only if every
root vector of `g` with respect to `H` acts locally nilpotently on `V`. -/
theorem finiteDimensional_iff_forall_root_locallyNilpotent
    {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [LieAlgebra.IsKilling ℂ g]
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [LieModule.IsIrreducible ℂ g V] :
    FiniteDimensional ℂ V ↔
      ∀ (α : H.root) (x : g), x ∈ rootSpace H (α : H → ℂ) →
        ∀ m : V, ∃ k : ℕ, ((LieModule.toEnd ℂ g V x) ^ k) m = 0 :=
  LieModule.finiteDimensional_iff_forall_rootSpace_locallyNilpotent_of_isAlgClosed (H := H)

/-- For a finitely supported family of endomorphisms `c : ((Fin n ⊕ Fin n) → ℕ) → Module.End ℂ V`,
a `ℂ`-subspace `M ≤ V`, and `v : V`, if `(∑ᶠ a, (∏ i, m_i^{a_i}) • c a) v ∈ M` for all integer
lattice vectors `m : Fin n ⊕ Fin n → ℤ`, then `c a v ∈ M` for every multi-index `a`. -/
theorem end_coeff_mem_of_forall_int_eval_mem {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {c : ((Fin n ⊕ Fin n) → ℕ) → Module.End ℂ V} (hc : (Function.support c).Finite)
    {M : Submodule ℂ V} {v : V}
    (h : ∀ m : Fin n ⊕ Fin n → ℤ,
      (∑ᶠ a : (Fin n ⊕ Fin n) → ℕ, (∏ i : Fin n ⊕ Fin n, intToComplex m i ^ a i) • c a) v ∈ M) :
    ∀ a : (Fin n ⊕ Fin n) → ℕ, c a v ∈ M :=
  MvPolynomial.end_apply_mem_of_forall_eval_int_mem hc fun m ↦ by
    simpa only [intToComplex_apply] using h m

/-- `Finsupp` formulation of integer-lattice operator coefficient extraction: if
`(MvPolynomial.vecEval c (intToComplex m)) v ∈ M` for every `m : Fin n ⊕ Fin n → ℤ`, then
`c a v ∈ M` for every `a : (Fin n ⊕ Fin n) →₀ ℕ`. -/
theorem finsupp_end_coeff_mem_of_forall_int_eval_mem {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    {c : ((Fin n ⊕ Fin n) →₀ ℕ) →₀ Module.End ℂ V} {M : Submodule ℂ V} {v : V}
    (h : ∀ m : Fin n ⊕ Fin n → ℤ, (MvPolynomial.vecEval c (intToComplex m)) v ∈ M) :
    ∀ a : (Fin n ⊕ Fin n) →₀ ℕ, c a v ∈ M := by
  intro a
  have h' : ∀ m : Fin n ⊕ Fin n → ℤ,
      MvPolynomial.vecEval (c.mapRange (fun T : Module.End ℂ V ↦ T v) rfl)
        (fun i ↦ (m i : ℂ)) ∈ M := fun m ↦ by
    rw [show (fun i ↦ (m i : ℂ)) = intToComplex m from (funext (intToComplex_apply m)).symm,
      ← MvPolynomial.vecEval_apply]
    exact h m
  simpa using MvPolynomial.coeff_mem_of_forall_vecEval_int_mem h' a

end Preliminaries

/-! ### 2. Rank-One Symplectic Compatibility and Explicit Generator Actions -/

section RankOneAndActions

variable {n : ℕ}

/-- Identification of `spRankOne n r` with `LieAlgebra.Symplectic.rankOneSymp n ℂ r`. -/
lemma spRankOne_eq_rankOneSymp (r : Fin n ⊕ Fin n → ℂ) :
    spRankOne n r = rankOneSymp n ℂ r := by
  apply Subtype.ext
  rw [val_spRankOne, val_rankOneSymp]
  congr 1
  ext (i | i) <;> simp

/-- Rank-one symplectic matrix at `e_i` equals `-(1/2) • X_{2ε_i}`. -/
lemma spRankOne_single_inl (i : Fin n) :
    spRankOne n (intToComplex (Pi.single (.inl i) (1 : ℤ))) =
      (-((1 : ℂ) / 2)) • rootVecPosSum n ℂ i i := by
  apply Subtype.ext
  change (spRankOne n (intToComplex (Pi.single (.inl i) (1 : ℤ)))).1 =
    (-((1 : ℂ) / 2)) • (rootVecPosSum n ℂ i i).1
  rw [val_spRankOne, val_rootVecPosSum]
  ext (a | a) (b | b)
  · simp [Matrix.vecMulVec_apply]
  · rcases eq_or_ne i a with rfl | ha
    · rcases eq_or_ne i b with rfl | hb
      · simp [Matrix.vecMulVec_apply]; norm_num
      · simp [Matrix.vecMulVec_apply, hb, hb.symm]
    · simp [Matrix.vecMulVec_apply, ha, ha.symm]
  · simp [Matrix.vecMulVec_apply]
  · simp [Matrix.vecMulVec_apply]

/-- Rank-one symplectic matrix at `e_{n+i}` equals `(1/2) • X_{-2ε_i}`. -/
lemma spRankOne_single_inr (i : Fin n) :
    spRankOne n (intToComplex (Pi.single (.inr i) (1 : ℤ))) =
      ((1 : ℂ) / 2) • rootVecNegSum n ℂ i i := by
  apply Subtype.ext
  change (spRankOne n (intToComplex (Pi.single (.inr i) (1 : ℤ)))).1 =
    ((1 : ℂ) / 2) • (rootVecNegSum n ℂ i i).1
  rw [val_spRankOne, val_rootVecNegSum]
  ext (a | a) (b | b)
  · simp [Matrix.vecMulVec_apply]
  · simp [Matrix.vecMulVec_apply]
  · rcases eq_or_ne i a with rfl | ha
    · rcases eq_or_ne i b with rfl | hb
      · simp [Matrix.vecMulVec_apply]; norm_num
      · simp [Matrix.vecMulVec_apply, hb, hb.symm]
    · simp [Matrix.vecMulVec_apply, ha, ha.symm]
  · simp [Matrix.vecMulVec_apply]

/-- Rank-one symplectic matrix at `e_i + e_{n+j}` (`i ≠ j`) equals
`X_{ε_i - ε_j} + (1/2) • X_{-2ε_j} - (1/2) • X_{2ε_i}`. -/
lemma spRankOne_single_inl_add_inr {i j : Fin n} (hij : i ≠ j) :
    spRankOne n (intToComplex (Pi.single (.inl i) (1 : ℤ) + Pi.single (.inr j) 1)) =
      rootVecDiff n ℂ i j + ((1 : ℂ) / 2) • rootVecNegSum n ℂ j j -
        ((1 : ℂ) / 2) • rootVecPosSum n ℂ i i := by
  have _ := hij
  apply Subtype.ext
  change (spRankOne n (intToComplex (Pi.single (.inl i) (1 : ℤ) + Pi.single (.inr j) 1))).1 =
    (rootVecDiff n ℂ i j).1 + ((1 : ℂ) / 2) • (rootVecNegSum n ℂ j j).1 -
      ((1 : ℂ) / 2) • (rootVecPosSum n ℂ i i).1
  rw [val_spRankOne, val_rootVecDiff, val_rootVecNegSum, val_rootVecPosSum]
  ext (a | a) (b | b)
  · rcases eq_or_ne i a with rfl | ha
    · rcases eq_or_ne j b with rfl | hb
      · simp [Matrix.vecMulVec_apply]
      · simp [Matrix.vecMulVec_apply, hb, hb.symm]
    · simp [Matrix.vecMulVec_apply, ha, ha.symm]
  · rcases eq_or_ne i a with rfl | ha
    · rcases eq_or_ne i b with rfl | hb
      · simp [Matrix.vecMulVec_apply]; norm_num
      · simp [Matrix.vecMulVec_apply, hb, hb.symm]
    · simp [Matrix.vecMulVec_apply, ha, ha.symm]
  · rcases eq_or_ne j a with rfl | ha
    · rcases eq_or_ne j b with rfl | hb
      · simp [Matrix.vecMulVec_apply]; norm_num
      · simp [Matrix.vecMulVec_apply, hb, hb.symm]
    · simp [Matrix.vecMulVec_apply, ha, ha.symm]
  · rcases eq_or_ne j a with rfl | ha
    · rcases eq_or_ne i b with rfl | hb
      · simp [Matrix.vecMulVec_apply]
      · simp [Matrix.vecMulVec_apply, hb, hb.symm]
    · simp [Matrix.vecMulVec_apply, ha, ha.symm]

/-- Symplectic pairing of `e_i` with `u : Fin n ⊕ Fin n → ℂ`. -/
lemma dotProduct_sympBar_single_inl (i : Fin n) (u : Fin n ⊕ Fin n → ℂ) :
    intToComplex (sympBar (Pi.single (.inl i) (1 : ℤ))) ⬝ᵥ u = -u (.inr i) := by
  simp only [dotProduct, Fintype.sum_sum_type, intToComplex_apply, sympBar_inl, sympBar_inr,
    Pi.single_apply, reduceCtorEq, ↓reduceIte, Int.cast_zero, zero_mul, Finset.sum_const_zero,
    zero_add]
  rw [Finset.sum_eq_single i] <;> simp +contextual

/-- Symplectic pairing of `e_{n+i}` with `u : Fin n ⊕ Fin n → ℂ`. -/
lemma dotProduct_sympBar_single_inr (i : Fin n) (u : Fin n ⊕ Fin n → ℂ) :
    intToComplex (sympBar (Pi.single (.inr i) (1 : ℤ))) ⬝ᵥ u = u (.inl i) := by
  simp only [dotProduct, Fintype.sum_sum_type, intToComplex_apply, sympBar_inl, sympBar_inr,
    Pi.single_apply, reduceCtorEq, ↓reduceIte, Int.cast_zero, neg_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single i] <;> simp +contextual

variable {α β : Fin n ⊕ Fin n → ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
variable [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]

/-- Action of `h_{e_i}` on `v ⊗ t^k` in `ShenLarsson n α β V`:
`⁅h_{e_i}, v ⊗ t^k⁆ = (-(k_{n+i} + α_{n+i}) • v - (1/2) • X_{2ε_i} v) ⊗ t^{k + e_i}`. -/
theorem lie_hamGen_single_inl (i : Fin n) (k : Fin n ⊕ Fin n → ℤ) (v : V) :
    ⁅hamGen n (Pi.single (.inl i) 1), tmulMonomial (n := n) (α := α) (β := β) v k⁆ =
      tmulMonomial
        ((-((k (.inr i) : ℂ) + α (.inr i))) • v -
          ((1 : ℂ) / 2) • ⁅rootVecPosSum n ℂ i i, v⁆)
        (k + Pi.single (.inl i) 1) := by
  rw [lie_hamGen_tmulMonomial, spRankOne_single_inl, dotProduct_sympBar_single_inl,
    smul_lie, add_comm _ k]
  simp only [Pi.add_apply, intToComplex_apply, neg_smul, sub_eq_add_neg]

/-- Action of `h_{e_{n+i}}` on `v ⊗ t^k` in `ShenLarsson n α β V`:
`⁅h_{e_{n+i}}, v ⊗ t^k⁆ = ((k_i + α_i) • v + (1/2) • X_{-2ε_i} v) ⊗ t^{k + e_{n+i}}`. -/
theorem lie_hamGen_single_inr (i : Fin n) (k : Fin n ⊕ Fin n → ℤ) (v : V) :
    ⁅hamGen n (Pi.single (.inr i) 1), tmulMonomial (n := n) (α := α) (β := β) v k⁆ =
      tmulMonomial
        (((k (.inl i) : ℂ) + α (.inl i)) • v +
          ((1 : ℂ) / 2) • ⁅rootVecNegSum n ℂ i i, v⁆)
        (k + Pi.single (.inr i) 1) := by
  rw [lie_hamGen_tmulMonomial, spRankOne_single_inr, dotProduct_sympBar_single_inr,
    smul_lie, add_comm _ k]
  simp only [Pi.add_apply, intToComplex_apply]

/-- Action of `h_{e_i + e_{n+j}}` (`i ≠ j`) on `v ⊗ t^k` in `ShenLarsson n α β V`:
`⁅h_{e_i + e_{n+j}}, v ⊗ t^k⁆ = ((k_j + α_j - k_{n+i} - α_{n+i}) • v + X_{ε_i - ε_j} v +
(1/2) • X_{-2ε_j} v - (1/2) • X_{2ε_i} v) ⊗ t^{k + e_i + e_{n+j}}`. -/
theorem lie_hamGen_single_inl_add_inr {i j : Fin n} (hij : i ≠ j)
    (k : Fin n ⊕ Fin n → ℤ) (v : V) :
    ⁅hamGen n (Pi.single (.inl i) 1 + Pi.single (.inr j) 1),
        tmulMonomial (n := n) (α := α) (β := β) v k⁆ =
      tmulMonomial
        ((((k (.inl j) : ℂ) + α (.inl j)) - ((k (.inr i) : ℂ) + α (.inr i))) • v +
          ⁅rootVecDiff n ℂ i j, v⁆ +
          ((1 : ℂ) / 2) • ⁅rootVecNegSum n ℂ j j, v⁆ -
          ((1 : ℂ) / 2) • ⁅rootVecPosSum n ℂ i i, v⁆)
        (k + (Pi.single (.inl i) 1 + Pi.single (.inr j) 1)) := by
  rw [lie_hamGen_tmulMonomial, spRankOne_single_inl_add_inr hij, sub_lie, add_lie, smul_lie,
    smul_lie, add_comm _ k]
  congr 1
  rw [sympBar_add, intToComplex_add, add_dotProduct, dotProduct_sympBar_single_inl,
    dotProduct_sympBar_single_inr]
  simp only [Pi.add_apply, intToComplex_apply]
  rw [show (-((k (.inr i) : ℂ) + α (.inr i)) + ((k (.inl j) : ℂ) + α (.inl j))) =
      ((k (.inl j) : ℂ) + α (.inl j)) - ((k (.inr i) : ℂ) + α (.inr i)) by ring]
  abel

end RankOneAndActions

/-! ### 3. Polynomial Operators `g₁(s)`, `g₂(s)` and the Degree-4 Coefficient Table -/

section PolynomialOperators

/-- Index type for the root-vector terms in the quadratic expansion of `s \bar{s}ᵀ`. -/
inductive RankOneIdx (n : ℕ) : Type
  /-- Cartan generator `h_a` with coefficient `s_a s_{n+a}`. -/
  | cartan (a : Fin n)
  /-- Long negative root vector `X_{-2ε_a}` with coefficient `(1/2) s_{n+a}^2`. -/
  | negLong (a : Fin n)
  /-- Long positive root vector `X_{2ε_a}` with coefficient `-(1/2) s_a^2`. -/
  | posLong (a : Fin n)
  /-- Difference root vector `X_{ε_b - ε_c}` (`b ≠ c`) with coefficient `s_b s_{n+c}`. -/
  | diff (p : {p : Fin n × Fin n // p.1 ≠ p.2})
  /-- Short negative root vector `X_{-ε_d - ε_e}` (`d < e`) with coefficient `s_{n+d} s_{n+e}`. -/
  | negShort (p : {p : Fin n × Fin n // p.1 < p.2})
  /-- Short positive root vector `X_{ε_d + ε_e}` (`d < e`) with coefficient `-s_d s_e`. -/
  | posShort (p : {p : Fin n × Fin n // p.1 < p.2})
  deriving DecidableEq

/-- Equivalence packaging `RankOneIdx n` as an explicit finite sum of standard types. -/
def rankOneIdxEquivSum (n : ℕ) :
    RankOneIdx n ≃
      (Fin n ⊕ Fin n ⊕ Fin n) ⊕
        ({p : Fin n × Fin n // p.1 ≠ p.2} ⊕
         {p : Fin n × Fin n // p.1 < p.2} ⊕
         {p : Fin n × Fin n // p.1 < p.2}) where
  toFun :
      RankOneIdx n →
        (Fin n ⊕ Fin n ⊕ Fin n) ⊕
          ({p : Fin n × Fin n // p.1 ≠ p.2} ⊕
           {p : Fin n × Fin n // p.1 < p.2} ⊕
           {p : Fin n × Fin n // p.1 < p.2})
    | .cartan a => .inl (.inl a)
    | .negLong a => .inl (.inr (.inl a))
    | .posLong a => .inl (.inr (.inr a))
    | .diff p => .inr (.inl p)
    | .negShort p => .inr (.inr (.inl p))
    | .posShort p => .inr (.inr (.inr p))
  invFun
    | .inl (.inl a) => .cartan a
    | .inl (.inr (.inl a)) => .negLong a
    | .inl (.inr (.inr a)) => .posLong a
    | .inr (.inl p) => .diff p
    | .inr (.inr (.inl p)) => .negShort p
    | .inr (.inr (.inr p)) => .posShort p
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (a | a | a) | (p | p | p) <;> rfl

/-- Finite type instance on `RankOneIdx n`. -/
instance instFintypeRankOneIdx (n : ℕ) : Fintype (RankOneIdx n) :=
  Fintype.ofEquiv _ (rankOneIdxEquivSum n).symm

/-- Scalar coefficient of the `RankOneIdx` monomial in `s \bar{s}ᵀ`. -/
noncomputable def rankOneCoeff {n : ℕ} : RankOneIdx n → ℂ
  | .cartan _ => 1
  | .negLong _ => 1 / 2
  | .posLong _ => -(1 / 2)
  | .diff _ => 1
  | .negShort _ => 1
  | .posShort _ => -1

@[simp] lemma rankOneCoeff_cartan {n : ℕ} (a : Fin n) : rankOneCoeff (.cartan a) = 1 := by rfl
@[simp] lemma rankOneCoeff_negLong {n : ℕ} (a : Fin n) : rankOneCoeff (.negLong a) = 1 / 2 := by
  rfl
@[simp] lemma rankOneCoeff_posLong {n : ℕ} (a : Fin n) :
    rankOneCoeff (.posLong a) = -(1 / 2) := by rfl
@[simp] lemma rankOneCoeff_diff {n : ℕ} (p : {p : Fin n × Fin n // p.1 ≠ p.2}) :
    rankOneCoeff (.diff p) = 1 := by rfl
@[simp] lemma rankOneCoeff_negShort {n : ℕ} (p : {p : Fin n × Fin n // p.1 < p.2}) :
    rankOneCoeff (.negShort p) = 1 := by rfl
@[simp] lemma rankOneCoeff_posShort {n : ℕ} (p : {p : Fin n × Fin n // p.1 < p.2}) :
    rankOneCoeff (.posShort p) = -1 := by rfl

lemma rankOneCoeff_ne_zero {n : ℕ} (idx : RankOneIdx n) : rankOneCoeff idx ≠ 0 := by
  cases idx <;> norm_num

/-- First variable index of the quadratic monomial corresponding to `idx : RankOneIdx n`. -/
def rankOneVar₁ {n : ℕ} : RankOneIdx n → Fin n ⊕ Fin n
  | .cartan a => .inl a
  | .negLong a => .inr a
  | .posLong a => .inl a
  | .diff p => .inl p.1.1
  | .negShort p => .inr p.1.1
  | .posShort p => .inl p.1.1

/-- Second variable index of the quadratic monomial corresponding to `idx : RankOneIdx n`. -/
def rankOneVar₂ {n : ℕ} : RankOneIdx n → Fin n ⊕ Fin n
  | .cartan a => .inr a
  | .negLong a => .inr a
  | .posLong a => .inl a
  | .diff p => .inr p.1.2
  | .negShort p => .inr p.1.2
  | .posShort p => .inl p.1.2

/-- Exponent multi-index `(Fin n ⊕ Fin n) →₀ ℕ` of the quadratic monomial for `idx`. -/
noncomputable def rankOneDeg {n : ℕ} (idx : RankOneIdx n) : (Fin n ⊕ Fin n) →₀ ℕ :=
  Finsupp.single (rankOneVar₁ idx) 1 + Finsupp.single (rankOneVar₂ idx) 1

lemma rankOneDeg_def {n : ℕ} (idx : RankOneIdx n) :
    rankOneDeg idx = Finsupp.single (rankOneVar₁ idx) 1 + Finsupp.single (rankOneVar₂ idx) 1 := by
  rfl

/-- Multivariate polynomial `MvPolynomial (Fin n ⊕ Fin n) ℂ` for the `idx` term of `s \bar{s}ᵀ`. -/
noncomputable def rankOnePoly {n : ℕ} (idx : RankOneIdx n) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  C (rankOneCoeff idx) * (X (rankOneVar₁ idx) * X (rankOneVar₂ idx))

lemma rankOnePoly_def {n : ℕ} (idx : RankOneIdx n) :
    rankOnePoly idx = C (rankOneCoeff idx) * (X (rankOneVar₁ idx) * X (rankOneVar₂ idx)) := by
  rfl

/-- Shifted multivariate polynomial obtained by substituting `s ↦ r - s` in `rankOnePoly idx`. -/
noncomputable def rankOnePolyShift {n : ℕ} (r : Fin n ⊕ Fin n → ℤ) (idx : RankOneIdx n) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  C (rankOneCoeff idx) *
    ((C (r (rankOneVar₁ idx) : ℂ) - X (rankOneVar₁ idx)) *
      (C (r (rankOneVar₂ idx) : ℂ) - X (rankOneVar₂ idx)))

lemma rankOnePolyShift_def {n : ℕ} (r : Fin n ⊕ Fin n → ℤ) (idx : RankOneIdx n) :
    rankOnePolyShift r idx =
      C (rankOneCoeff idx) *
        ((C (r (rankOneVar₁ idx) : ℂ) - X (rankOneVar₁ idx)) *
          (C (r (rankOneVar₂ idx) : ℂ) - X (rankOneVar₂ idx))) := by rfl

/-- Basis or root vector in `sp (Fin n) ℂ` attached to `idx : RankOneIdx n`. -/
def rankOneElem {n : ℕ} : RankOneIdx n → sp (Fin n) ℂ
  | .cartan a => cartanGen n ℂ a
  | .negLong a => rootVecNegSum n ℂ a a
  | .posLong a => rootVecPosSum n ℂ a a
  | .diff p => rootVecDiff n ℂ p.1.1 p.1.2
  | .negShort p => rootVecNegSum n ℂ p.1.1 p.1.2
  | .posShort p => rootVecPosSum n ℂ p.1.1 p.1.2

@[simp] lemma rankOneElem_cartan {n : ℕ} (a : Fin n) :
    rankOneElem (.cartan a) = cartanGen n ℂ a := by rfl
@[simp] lemma rankOneElem_negLong {n : ℕ} (a : Fin n) :
    rankOneElem (.negLong a) = rootVecNegSum n ℂ a a := by rfl
@[simp] lemma rankOneElem_posLong {n : ℕ} (a : Fin n) :
    rankOneElem (.posLong a) = rootVecPosSum n ℂ a a := by rfl
@[simp] lemma rankOneElem_diff {n : ℕ} (p : {p : Fin n × Fin n // p.1 ≠ p.2}) :
    rankOneElem (.diff p) = rootVecDiff n ℂ p.1.1 p.1.2 := by rfl
@[simp] lemma rankOneElem_negShort {n : ℕ} (p : {p : Fin n × Fin n // p.1 < p.2}) :
    rankOneElem (.negShort p) = rootVecNegSum n ℂ p.1.1 p.1.2 := by rfl
@[simp] lemma rankOneElem_posShort {n : ℕ} (p : {p : Fin n × Fin n // p.1 < p.2}) :
    rankOneElem (.posShort p) = rootVecPosSum n ℂ p.1.1 p.1.2 := by rfl

lemma rankOnePoly_eq_monomial {n : ℕ} (idx : RankOneIdx n) :
    rankOnePoly idx = monomial (rankOneDeg idx) (rankOneCoeff idx) := by
  rw [rankOnePoly, rankOneDeg, ← mul_assoc, C_mul_X_eq_monomial, ← pow_one (X (rankOneVar₂ idx)),
    ← monomial_add_single]

@[simp] lemma eval_rankOnePoly {n : ℕ} (idx : RankOneIdx n) (s : Fin n ⊕ Fin n → ℤ) :
    eval (intToComplex s) (rankOnePoly idx) =
      rankOneCoeff idx * (s (rankOneVar₁ idx) : ℂ) * (s (rankOneVar₂ idx) : ℂ) := by
  simp [rankOnePoly, mul_assoc]

@[simp] lemma eval_rankOnePolyShift {n : ℕ} (r s : Fin n ⊕ Fin n → ℤ) (idx : RankOneIdx n) :
    eval (intToComplex s) (rankOnePolyShift r idx) =
      rankOneCoeff idx * ((r - s) (rankOneVar₁ idx) : ℂ) * ((r - s) (rankOneVar₂ idx) : ℂ) := by
  simp [rankOnePolyShift, mul_assoc]

lemma totalDegree_rankOnePoly_le {n : ℕ} (idx : RankOneIdx n) :
    (rankOnePoly idx).totalDegree ≤ 2 := by
  rw [rankOnePoly]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

lemma totalDegree_rankOnePolyShift_sub_le {n : ℕ}
    (r : Fin n ⊕ Fin n → ℤ) (idx : RankOneIdx n) :
    (rankOnePolyShift r idx - rankOnePoly idx).totalDegree ≤ 1 := by
  have hsub :
      rankOnePolyShift r idx - rankOnePoly idx =
        C (rankOneCoeff idx) *
          (C ((r (rankOneVar₁ idx) : ℂ) * (r (rankOneVar₂ idx) : ℂ)) -
            C (r (rankOneVar₁ idx) : ℂ) * X (rankOneVar₂ idx) -
            C (r (rankOneVar₂ idx) : ℂ) * X (rankOneVar₁ idx)) := by
    simp only [rankOnePolyShift, rankOnePoly, map_mul]
    ring
  rw [hsub]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_C]; exact zero_le_one
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

private lemma finsupp_sum_support_eq_univ {n : ℕ} (d : (Fin n ⊕ Fin n) →₀ ℕ) :
    ∑ x ∈ d.support, d x = ∑ x : Fin n ⊕ Fin n, d x :=
  Finset.sum_subset (Finset.subset_univ _) fun _ _ hx ↦ Finsupp.notMem_support_iff.mp hx

lemma rankOneDeg_sum_eq_two {n : ℕ} (idx : RankOneIdx n) :
    (∑ x ∈ (rankOneDeg idx).support, rankOneDeg idx x) = 2 := by
  rw [finsupp_sum_support_eq_univ, rankOneDeg]
  simp [Finset.sum_add_distrib]

private lemma single_one_eq_imp {α : Type*} {x y : α}
    (h : Finsupp.single x (1 : ℕ) = Finsupp.single y 1) : x = y := by
  classical
  have hx := congrArg (fun d : α →₀ ℕ ↦ d x) h
  simp only [Finsupp.single_apply, ↓reduceIte] at hx
  by_contra hne
  simp [Ne.symm hne] at hx

private lemma pair_eq_of_single_add_eq {α : Type*} {x₁ x₂ y₁ y₂ : α}
    (h : Finsupp.single x₁ (1 : ℕ) + Finsupp.single x₂ 1 =
      Finsupp.single y₁ 1 + Finsupp.single y₂ 1) :
    (x₁ = y₁ ∧ x₂ = y₂) ∨ (x₁ = y₂ ∧ x₂ = y₁) := by
  classical
  by_cases h1 : x₁ = y₁
  · subst h1
    exact .inl ⟨rfl, single_one_eq_imp (add_left_cancel h)⟩
  · have hx₁ := congrArg (fun d : α →₀ ℕ ↦ d x₁) h
    simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, Ne.symm h1, zero_add] at hx₁
    have h1' : x₁ = y₂ := by
      by_contra hne
      simp [Ne.symm hne] at hx₁
    subst h1'
    rw [add_comm (Finsupp.single y₁ 1)] at h
    exact .inr ⟨rfl, single_one_eq_imp (add_left_cancel h)⟩

lemma rankOneDeg_injective {n : ℕ} : Function.Injective (@rankOneDeg n) := by
  intro i₁ i₂ h
  have hp := pair_eq_of_single_add_eq h
  cases i₁ <;> cases i₂ <;>
    simp only [rankOneVar₁, rankOneVar₂, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
      false_and, and_false, or_false, and_self, or_self] at hp
  · rcases hp with ⟨rfl, _⟩; rfl
  · rename_i a p; exact False.elim (p.2 (hp.1.symm.trans hp.2))
  · subst hp; rfl
  · rename_i a p
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact False.elim (p.2.ne (h1.symm.trans h2))
    · exact False.elim (p.2.ne (h2.symm.trans h1))
  · subst hp; rfl
  · rename_i a p
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact False.elim (p.2.ne (h1.symm.trans h2))
    · exact False.elim (p.2.ne (h2.symm.trans h1))
  · rename_i p b; exact False.elim (p.2 (Eq.trans hp.1 hp.2.symm))
  · rename_i p q; exact congrArg RankOneIdx.diff (Subtype.ext (Prod.ext hp.1 hp.2))
  · rename_i p b
    rcases hp with ⟨h1, h2⟩
    exact False.elim (p.2.ne (Eq.trans h1 h2.symm))
  · rename_i p q
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact congrArg RankOneIdx.negShort (Subtype.ext (Prod.ext h1 h2))
    · have hp2 := p.2; have hq2 := q.2; omega
  · rename_i p b
    rcases hp with ⟨h1, h2⟩
    exact False.elim (p.2.ne (Eq.trans h1 h2.symm))
  · rename_i p q
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact congrArg RankOneIdx.posShort (Subtype.ext (Prod.ext h1 h2))
    · have hp2 := p.2; have hq2 := q.2; omega

lemma spRankOne_intToComplex_eq_sum {n : ℕ} (s : Fin n ⊕ Fin n → ℤ) :
    spRankOne n (intToComplex s) =
      ∑ idx : RankOneIdx n, eval (intToComplex s) (rankOnePoly idx) • rankOneElem idx := by
  rw [spRankOne_eq_rankOneSymp, rankOneSymp_eq_sum]
  have hsum : (∑ idx : RankOneIdx n, eval (intToComplex s) (rankOnePoly idx) • rankOneElem idx) =
      (∑ a : Fin n,
        (eval (intToComplex s) (rankOnePoly (.cartan a)) • rankOneElem (.cartan a) +
         eval (intToComplex s) (rankOnePoly (.negLong a)) • rankOneElem (.negLong a) +
         eval (intToComplex s) (rankOnePoly (.posLong a)) • rankOneElem (.posLong a))) +
      (∑ p : {p : Fin n × Fin n // p.1 ≠ p.2},
        eval (intToComplex s) (rankOnePoly (.diff p)) • rankOneElem (.diff p)) +
      (∑ p : {p : Fin n × Fin n // p.1 < p.2},
        (eval (intToComplex s) (rankOnePoly (.negShort p)) • rankOneElem (.negShort p) +
         eval (intToComplex s) (rankOnePoly (.posShort p)) • rankOneElem (.posShort p))) := by
    rw [Fintype.sum_equiv (rankOneIdxEquivSum n) _
      (fun x ↦ match x with
        | .inl (.inl a) =>
          eval (intToComplex s) (rankOnePoly (.cartan a)) • rankOneElem (.cartan a)
        | .inl (.inr (.inl a)) =>
          eval (intToComplex s) (rankOnePoly (.negLong a)) • rankOneElem (.negLong a)
        | .inl (.inr (.inr a)) =>
          eval (intToComplex s) (rankOnePoly (.posLong a)) • rankOneElem (.posLong a)
        | .inr (.inl p) =>
          eval (intToComplex s) (rankOnePoly (.diff p)) • rankOneElem (.diff p)
        | .inr (.inr (.inl p)) =>
          eval (intToComplex s) (rankOnePoly (.negShort p)) • rankOneElem (.negShort p)
        | .inr (.inr (.inr p)) =>
          eval (intToComplex s) (rankOnePoly (.posShort p)) • rankOneElem (.posShort p))
      (fun x ↦ by cases x <;> rfl)]
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
    abel
  rw [hsum]
  have hpart1 :
      (∑ a : Fin n,
        ((intToComplex s (.inl a) * intToComplex s (.inr a)) • cartanGen n ℂ a +
         (intToComplex s (.inr a) ^ 2 / 2) • rootVecNegSum n ℂ a a -
         (intToComplex s (.inl a) ^ 2 / 2) • rootVecPosSum n ℂ a a)) =
      ∑ a : Fin n,
        (eval (intToComplex s) (rankOnePoly (.cartan a)) • rankOneElem (.cartan a) +
         eval (intToComplex s) (rankOnePoly (.negLong a)) • rankOneElem (.negLong a) +
         eval (intToComplex s) (rankOnePoly (.posLong a)) • rankOneElem (.posLong a)) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [eval_rankOnePoly, rankOneCoeff, rankOneVar₁, rankOneVar₂, rankOneElem,
      intToComplex_apply, one_mul]
    rw [show (1 : ℂ) / 2 * (s (.inr a) : ℂ) * (s (.inr a) : ℂ) = (s (.inr a) : ℂ) ^ 2 / 2 by ring,
      show -((1 : ℂ) / 2) * (s (.inl a) : ℂ) * (s (.inl a) : ℂ) =
        -((s (.inl a) : ℂ) ^ 2 / 2) by ring, neg_smul, sub_eq_add_neg]
  have hpart2 :
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
        (intToComplex s (.inl p.1) * intToComplex s (.inr p.2)) • rootVecDiff n ℂ p.1 p.2) =
      ∑ p : {p : Fin n × Fin n // p.1 ≠ p.2},
        eval (intToComplex s) (rankOnePoly (.diff p)) • rankOneElem (.diff p) := by
    rw [← Finset.sum_coe_sort (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2))]
    exact Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun p ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p)))
      _ _ fun p ↦ by simp [rankOneVar₁, rankOneVar₂]
  have hpart3 :
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        ((intToComplex s (.inr p.1) * intToComplex s (.inr p.2)) • rootVecNegSum n ℂ p.1 p.2 -
         (intToComplex s (.inl p.1) * intToComplex s (.inl p.2)) • rootVecPosSum n ℂ p.1 p.2)) =
      ∑ p : {p : Fin n × Fin n // p.1 < p.2},
        (eval (intToComplex s) (rankOnePoly (.negShort p)) • rankOneElem (.negShort p) +
         eval (intToComplex s) (rankOnePoly (.posShort p)) • rankOneElem (.posShort p)) := by
    rw [← Finset.sum_coe_sort (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2))]
    exact Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun p ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p)))
      _ _ fun p ↦ by simp [rankOneVar₁, rankOneVar₂, sub_eq_add_neg, neg_smul]
  rw [hpart1, hpart2, hpart3]

/-- The linear polynomial `∑ i, (u_i s_{n+i} - u_{n+i} s_i)` representing `(\bar{s}, u)`. -/
noncomputable def sympBarDotPoly {n : ℕ} (u : Fin n ⊕ Fin n → ℂ) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  ∑ i : Fin n, (C (u (.inl i)) * X (.inr i) - C (u (.inr i)) * X (.inl i))

lemma sympBarDotPoly_def {n : ℕ} (u : Fin n ⊕ Fin n → ℂ) :
    sympBarDotPoly u = ∑ i : Fin n, (C (u (.inl i)) * X (.inr i) - C (u (.inr i)) * X (.inl i)) :=
  by rfl

@[simp] lemma eval_sympBarDotPoly {n : ℕ} (u : Fin n ⊕ Fin n → ℂ) (s : Fin n ⊕ Fin n → ℤ) :
    eval (intToComplex s) (sympBarDotPoly u) = intToComplex (sympBar s) ⬝ᵥ u := by
  simp only [sympBarDotPoly, map_sum, map_sub, map_mul, eval_C, eval_X, intToComplex_apply,
    dotProduct, Fintype.sum_sum_type, sympBar_inl, sympBar_inr, Int.cast_neg, neg_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

lemma totalDegree_sympBarDotPoly_le {n : ℕ} (u : Fin n ⊕ Fin n → ℂ) :
    (sympBarDotPoly u).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun i _ ↦ (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

section G1AndG2

variable {n : ℕ}

/-- Index type for the terms of `g₁(s)`. -/
abbrev PolyG1Idx (n : ℕ) := Option (RankOneIdx n)

/-- Polynomial coefficients of `g₁(s) = (\bar{s}, r + α) I + s \bar{s}ᵀ` in `MvPolynomial`. -/
noncomputable def g1Poly (r : Fin n ⊕ Fin n → ℤ) (α : Fin n ⊕ Fin n → ℂ) :
    PolyG1Idx n → MvPolynomial (Fin n ⊕ Fin n) ℂ
  | none => sympBarDotPoly (intToComplex r + α)
  | some idx => rankOnePoly idx

@[simp] lemma g1Poly_none (r : Fin n ⊕ Fin n → ℤ) (α : Fin n ⊕ Fin n → ℂ) :
    g1Poly r α none = sympBarDotPoly (intToComplex r + α) := by rfl

@[simp] lemma g1Poly_some (r : Fin n ⊕ Fin n → ℤ) (α : Fin n ⊕ Fin n → ℂ) (idx : RankOneIdx n) :
    g1Poly r α (some idx) = rankOnePoly idx := by rfl

/-- Endomorphism coefficients of `g₁(s)` acting on `V`. -/
noncomputable def g1Op (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V] :
    PolyG1Idx n → Module.End ℂ V
  | none => LinearMap.id
  | some idx => LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rankOneElem idx)

@[simp] lemma g1Op_none (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V] :
    g1Op (n := n) V none = LinearMap.id := by rfl

@[simp] lemma g1Op_some (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V] (idx : RankOneIdx n) :
    g1Op V (some idx) = LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rankOneElem idx) := by rfl

/-- Evaluation of `g₁(s)` at `s : Fin n ⊕ Fin n → ℤ` as a `ℂ`-linear endomorphism of `V`. -/
noncomputable def g1Eval (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
    (r : Fin n ⊕ Fin n → ℤ) (α : Fin n ⊕ Fin n → ℂ) (s : Fin n ⊕ Fin n → ℤ) : Module.End ℂ V :=
  ∑ i : PolyG1Idx n, eval (intToComplex s) (g1Poly r α i) • g1Op V i

lemma g1Eval_def (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
    (r : Fin n ⊕ Fin n → ℤ) (α : Fin n ⊕ Fin n → ℂ) (s : Fin n ⊕ Fin n → ℤ) :
    g1Eval V r α s = ∑ i : PolyG1Idx n, eval (intToComplex s) (g1Poly r α i) • g1Op V i := by rfl

@[simp] lemma g1Eval_apply (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
    (r : Fin n ⊕ Fin n → ℤ) (α : Fin n ⊕ Fin n → ℂ) (s : Fin n ⊕ Fin n → ℤ) (v : V) :
    g1Eval V r α s v =
      (∑ i : PolyG1Idx n, eval (intToComplex s) (g1Poly r α i) • g1Op V i) v := by rfl

lemma lie_hamGen_tmulMonomial_sub_eq_g1 {α β : Fin n ⊕ Fin n → ℂ}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
    (r s : Fin n ⊕ Fin n → ℤ) (v : V) :
    ⁅hamGen n s, tmulMonomial (n := n) (α := α) (β := β) v (r - s)⁆ =
      tmulMonomial (g1Eval V r α s v) r := by
  rw [lie_hamGen_tmulMonomial, show s + (r - s) = r by abel]
  have hdot : intToComplex (sympBar s) ⬝ᵥ (intToComplex (r - s) + α) =
      intToComplex (sympBar s) ⬝ᵥ (intToComplex r + α) := by
    rw [show intToComplex (r - s) + α = (intToComplex r + α) - intToComplex s by
        rw [intToComplex_sub]; abel, dotProduct_sub, intToComplex_sympBar]
    simp
  rw [hdot, spRankOne_intToComplex_eq_sum]
  congr 1
  simp only [g1Eval_def, Fintype.sum_option, g1Poly_none, g1Poly_some, g1Op_none, g1Op_some,
    eval_sympBarDotPoly, intToComplex_sympBar, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.sum_apply, toEnd_apply_apply, sum_lie, smul_lie]

/-- Index type for the terms of `g₂(s)`. -/
abbrev PolyG2Idx (n : ℕ) :=
  Unit ⊕ RankOneIdx n ⊕ RankOneIdx n ⊕ (RankOneIdx n × RankOneIdx n)

/-- First scalar factor `(\overline{r - s}, k + s + α)` as a linear polynomial in `s`. -/
noncomputable def g2LeftScalarPoly (r k : Fin n ⊕ Fin n → ℤ) (α : Fin n ⊕ Fin n → ℂ) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  C (intToComplex (sympBar r) ⬝ᵥ (intToComplex k + α)) -
    sympBarDotPoly (intToComplex (r + k) + α)

lemma g2LeftScalarPoly_def (r k : Fin n ⊕ Fin n → ℤ) (α : Fin n ⊕ Fin n → ℂ) :
    g2LeftScalarPoly r k α =
      C (intToComplex (sympBar r) ⬝ᵥ (intToComplex k + α)) -
        sympBarDotPoly (intToComplex (r + k) + α) := by rfl

@[simp] lemma eval_g2LeftScalarPoly (r k : Fin n ⊕ Fin n → ℤ) (α : Fin n ⊕ Fin n → ℂ)
    (s : Fin n ⊕ Fin n → ℤ) :
    eval (intToComplex s) (g2LeftScalarPoly r k α) =
      intToComplex (sympBar (r - s)) ⬝ᵥ (intToComplex (k + s) + α) := by
  rw [g2LeftScalarPoly, map_sub, eval_C, eval_sympBarDotPoly]
  have h2 : intToComplex (k + s) + α = (intToComplex k + α) + intToComplex s := by
    rw [intToComplex_add]; abel
  have h3 : intToComplex (r + k) + α = (intToComplex k + α) + intToComplex r := by
    rw [intToComplex_add]; abel
  rw [sympBar_sub, intToComplex_sub, sub_dotProduct, h2, h3]
  simp only [intToComplex_sympBar, dotProduct_add, dotProduct_sympBar_self, add_zero,
    dotProduct_sympBar_skew (intToComplex r) (intToComplex s)]
  ring

lemma totalDegree_g2LeftScalarPoly_le (r k : Fin n ⊕ Fin n → ℤ) (α : Fin n ⊕ Fin n → ℂ) :
    (g2LeftScalarPoly r k α).totalDegree ≤ 1 := by
  rw [g2LeftScalarPoly]
  refine (totalDegree_sub _ _).trans (max_le ?_ (totalDegree_sympBarDotPoly_le _))
  rw [totalDegree_C]
  exact zero_le_one

/-- Polynomial coefficients of `g₂(s)` in `MvPolynomial (Fin n ⊕ Fin n) ℂ`. -/
noncomputable def g2Poly (r k : Fin n ⊕ Fin n → ℤ) (α : Fin n ⊕ Fin n → ℂ) :
    PolyG2Idx n → MvPolynomial (Fin n ⊕ Fin n) ℂ
  | .inl _ => g2LeftScalarPoly r k α * sympBarDotPoly (intToComplex k + α)
  | .inr (.inl i) => rankOnePolyShift r i * sympBarDotPoly (intToComplex k + α)
  | .inr (.inr (.inl j)) => g2LeftScalarPoly r k α * rankOnePoly j
  | .inr (.inr (.inr p)) => rankOnePolyShift r p.1 * rankOnePoly p.2

@[simp] lemma g2Poly_inl (r k : Fin n ⊕ Fin n → ℤ) (α : Fin n ⊕ Fin n → ℂ) (u : Unit) :
    g2Poly r k α (.inl u) = g2LeftScalarPoly r k α * sympBarDotPoly (intToComplex k + α) := by rfl

@[simp] lemma g2Poly_inr_inl (r k : Fin n ⊕ Fin n → ℤ) (α : Fin n ⊕ Fin n → ℂ)
    (i : RankOneIdx n) :
    g2Poly r k α (.inr (.inl i)) = rankOnePolyShift r i * sympBarDotPoly (intToComplex k + α) := by
  rfl

@[simp] lemma g2Poly_inr_inr_inl (r k : Fin n ⊕ Fin n → ℤ) (α : Fin n ⊕ Fin n → ℂ)
    (j : RankOneIdx n) :
    g2Poly r k α (.inr (.inr (.inl j))) = g2LeftScalarPoly r k α * rankOnePoly j := by rfl

@[simp] lemma g2Poly_inr_inr_inr (r k : Fin n ⊕ Fin n → ℤ) (α : Fin n ⊕ Fin n → ℂ)
    (p : RankOneIdx n × RankOneIdx n) :
    g2Poly r k α (.inr (.inr (.inr p))) = rankOnePolyShift r p.1 * rankOnePoly p.2 := by rfl

/-- Endomorphism coefficients of `g₂(s)` acting on `V`. -/
noncomputable def g2Op (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V] :
    PolyG2Idx n → Module.End ℂ V
  | .inl _ => LinearMap.id
  | .inr (.inl i) => LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rankOneElem i)
  | .inr (.inr (.inl j)) => LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rankOneElem j)
  | .inr (.inr (.inr p)) =>
    LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rankOneElem p.1) *
      LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rankOneElem p.2)

@[simp] lemma g2Op_inl (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V] (u : Unit) :
    g2Op (n := n) V (.inl u) = LinearMap.id := by rfl

@[simp] lemma g2Op_inr_inl (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V] (i : RankOneIdx n) :
    g2Op V (.inr (.inl i)) = LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rankOneElem i) := by rfl

@[simp] lemma g2Op_inr_inr_inl (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V] (j : RankOneIdx n) :
    g2Op V (.inr (.inr (.inl j))) = LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rankOneElem j) := by rfl

@[simp] lemma g2Op_inr_inr_inr (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
    (p : RankOneIdx n × RankOneIdx n) :
    g2Op V (.inr (.inr (.inr p))) =
      LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rankOneElem p.1) *
        LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rankOneElem p.2) := by rfl

/-- Evaluation of `g₂(s)` at `s : Fin n ⊕ Fin n → ℤ` as a `ℂ`-linear endomorphism of `V`. -/
noncomputable def g2Eval (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
    (r k : Fin n ⊕ Fin n → ℤ) (α : Fin n ⊕ Fin n → ℂ) (s : Fin n ⊕ Fin n → ℤ) : Module.End ℂ V :=
  ∑ idx : PolyG2Idx n, eval (intToComplex s) (g2Poly r k α idx) • g2Op V idx

lemma g2Eval_def (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
    (r k : Fin n ⊕ Fin n → ℤ) (α : Fin n ⊕ Fin n → ℂ) (s : Fin n ⊕ Fin n → ℤ) :
    g2Eval V r k α s =
      ∑ idx : PolyG2Idx n, eval (intToComplex s) (g2Poly r k α idx) • g2Op V idx := by rfl

@[simp] lemma g2Eval_apply (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
    (r k : Fin n ⊕ Fin n → ℤ) (α : Fin n ⊕ Fin n → ℂ) (s : Fin n ⊕ Fin n → ℤ) (v : V) :
    g2Eval V r k α s v =
      (∑ idx : PolyG2Idx n, eval (intToComplex s) (g2Poly r k α idx) • g2Op V idx) v := by rfl

private lemma spRankOne_intToComplex_sub_eq_sum (r s : Fin n ⊕ Fin n → ℤ) :
    spRankOne n (intToComplex (r - s)) =
      ∑ idx : RankOneIdx n, eval (intToComplex s) (rankOnePolyShift r idx) • rankOneElem idx := by
  have heval : ∀ idx : RankOneIdx n,
      eval (intToComplex s) (rankOnePolyShift r idx) =
        eval (intToComplex (r - s)) (rankOnePoly idx) := fun _ ↦ by
    simp only [eval_rankOnePolyShift, eval_rankOnePoly]
  simp_rw [heval]
  exact spRankOne_intToComplex_eq_sum (r - s)

lemma lie_hamGen_lie_hamGen_tmulMonomial_eq_g2 {α β : Fin n ⊕ Fin n → ℂ}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
    (r k s : Fin n ⊕ Fin n → ℤ) (v : V) :
    ⁅hamGen n (r - s), ⁅hamGen n s, tmulMonomial (n := n) (α := α) (β := β) v k⁆⁆ =
      tmulMonomial (g2Eval V r k α s v) (k + r) := by
  rw [lie_hamGen_tmulMonomial, lie_hamGen_tmulMonomial, show (r - s) + (s + k) = k + r by abel]
  congr 1
  set c₁ : ℂ := eval (intToComplex s) (g2LeftScalarPoly r k α)
  set c₂ : ℂ := eval (intToComplex s) (sympBarDotPoly (intToComplex k + α))
  have hc₁ : intToComplex (sympBar (r - s)) ⬝ᵥ (intToComplex (s + k) + α) = c₁ := by
    simpa only [c₁, add_comm s k, intToComplex_sympBar] using (eval_g2LeftScalarPoly r k α s).symm
  have hc₂ : intToComplex (sympBar s) ⬝ᵥ (intToComplex k + α) = c₂ := by simp [c₂]
  rw [hc₁, hc₂, spRankOne_intToComplex_sub_eq_sum r s, spRankOne_intToComplex_eq_sum s]
  set T : RankOneIdx n → Module.End ℂ V := fun idx ↦
    LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rankOneElem idx)
  set p₁ : RankOneIdx n → ℂ := fun idx ↦ eval (intToComplex s) (rankOnePolyShift r idx)
  set p₂ : RankOneIdx n → ℂ := fun idx ↦ eval (intToComplex s) (rankOnePoly idx)
  rw [show c₂ • v + ⁅∑ idx : RankOneIdx n, p₂ idx • rankOneElem idx, v⁆ =
      c₂ • v + ∑ idx : RankOneIdx n, p₂ idx • T idx v by simp [T, sum_lie, smul_lie],
    lie_add, lie_smul, sum_lie, sum_lie]
  have hsum_comm :
      (∑ i : RankOneIdx n, ⁅p₁ i • rankOneElem i, ∑ j : RankOneIdx n, p₂ j • T j v⁆) =
        ∑ p : RankOneIdx n × RankOneIdx n, (p₁ p.1 * p₂ p.2) • (T p.1 * T p.2) v := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_lie, lie_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [lie_smul, smul_smul]; rfl
  have hl1 : c₂ • (∑ i : RankOneIdx n, ⁅p₁ i • rankOneElem i, v⁆) =
      ∑ i : RankOneIdx n, (p₁ i * c₂) • T i v := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_lie, smul_smul, mul_comm]; rfl
  have hl2 : c₁ • (∑ j : RankOneIdx n, p₂ j • T j v) =
      ∑ j : RankOneIdx n, (c₁ * p₂ j) • T j v := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
  have hg2 : g2Eval V r k α s v =
      (c₁ * c₂) • v + (∑ i : RankOneIdx n, (p₁ i * c₂) • T i v) +
        (∑ j : RankOneIdx n, (c₁ * p₂ j) • T j v) +
        (∑ p : RankOneIdx n × RankOneIdx n, (p₁ p.1 * p₂ p.2) • (T p.1 * T p.2) v) := by
    simp only [g2Eval_def, Fintype.sum_sum_type, g2Poly_inl, g2Poly_inr_inl, g2Poly_inr_inr_inl,
      g2Poly_inr_inr_inr, g2Op_inl, g2Op_inr_inl, g2Op_inr_inr_inl, g2Op_inr_inr_inr,
      Fintype.sum_unique, map_mul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.id_apply, c₁, c₂, p₁, p₂, T]
    abel
  rw [smul_add, smul_smul, hl2, hl1, hsum_comm, hg2]
  abel

/-- The homogeneous degree-4 part of `g₂(s)` evaluated at a multi-index `a`. -/
noncomputable def deg4Op (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
    (a : (Fin n ⊕ Fin n) →₀ ℕ) : Module.End ℂ V :=
  ∑ p : RankOneIdx n × RankOneIdx n,
    (rankOnePoly p.1 * rankOnePoly p.2).coeff a •
      (LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rankOneElem p.1) *
        LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rankOneElem p.2))

lemma deg4Op_def (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
    (a : (Fin n ⊕ Fin n) →₀ ℕ) :
    deg4Op V a =
      ∑ p : RankOneIdx n × RankOneIdx n,
        (rankOnePoly p.1 * rankOnePoly p.2).coeff a •
          (LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rankOneElem p.1) *
            LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rankOneElem p.2)) := by rfl

lemma deg4_g2Poly_coeff_eq {r k : Fin n ⊕ Fin n → ℤ} {α : Fin n ⊕ Fin n → ℂ}
    {a : (Fin n ⊕ Fin n) →₀ ℕ} (ha : 4 ≤ ∑ x : Fin n ⊕ Fin n, a x)
    (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V] :
    (∑ idx : PolyG2Idx n, (g2Poly r k α idx).coeff a • g2Op V idx) = deg4Op V a := by
  have ha' : 4 ≤ ∑ x ∈ a.support, a x := by rwa [finsupp_sum_support_eq_univ]
  have h1 : (g2LeftScalarPoly r k α * sympBarDotPoly (intToComplex k + α)).coeff a = 0 := by
    refine coeff_eq_zero_of_totalDegree_lt ((totalDegree_mul _ _).trans_lt ?_)
    have := totalDegree_g2LeftScalarPoly_le r k α
    have := totalDegree_sympBarDotPoly_le (intToComplex k + α)
    omega
  have h2 (i : RankOneIdx n) :
      (rankOnePolyShift r i * sympBarDotPoly (intToComplex k + α)).coeff a = 0 := by
    refine coeff_eq_zero_of_totalDegree_lt ((totalDegree_mul _ _).trans_lt ?_)
    have hshift : (rankOnePolyShift r i).totalDegree ≤ 2 := by
      have hd := totalDegree_rankOnePolyShift_sub_le r i
      have hp := totalDegree_rankOnePoly_le i
      rw [show rankOnePolyShift r i = (rankOnePolyShift r i - rankOnePoly i) + rankOnePoly i by
        ring]
      exact (totalDegree_add _ _).trans (max_le (hd.trans (by omega)) hp)
    have := totalDegree_sympBarDotPoly_le (intToComplex k + α)
    omega
  have h3 (j : RankOneIdx n) : (g2LeftScalarPoly r k α * rankOnePoly j).coeff a = 0 := by
    refine coeff_eq_zero_of_totalDegree_lt ((totalDegree_mul _ _).trans_lt ?_)
    have := totalDegree_g2LeftScalarPoly_le r k α
    have := totalDegree_rankOnePoly_le j
    omega
  have h4 (i j : RankOneIdx n) :
      (rankOnePolyShift r i * rankOnePoly j).coeff a =
        (rankOnePoly i * rankOnePoly j).coeff a := by
    have hzero : ((rankOnePolyShift r i - rankOnePoly i) * rankOnePoly j).coeff a = 0 := by
      refine coeff_eq_zero_of_totalDegree_lt ((totalDegree_mul _ _).trans_lt ?_)
      have := totalDegree_rankOnePolyShift_sub_le r i
      have := totalDegree_rankOnePoly_le j
      omega
    rwa [sub_mul, coeff_sub, sub_eq_zero] at hzero
  simp only [Fintype.sum_sum_type, g2Poly_inl, g2Poly_inr_inl, g2Poly_inr_inr_inl,
    g2Poly_inr_inr_inr, g2Op_inl, g2Op_inr_inl, g2Op_inr_inr_inl, g2Op_inr_inr_inr,
    h1, h2, h3, zero_smul, Finset.sum_const_zero, zero_add]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [h4]

private lemma deg4Op_eq_sum_filter {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
    (a : (Fin n ⊕ Fin n) →₀ ℕ) :
    deg4Op V a =
      ∑ p ∈ Finset.univ.filter (fun p : RankOneIdx n × RankOneIdx n ↦
          rankOneDeg p.1 + rankOneDeg p.2 = a),
        (rankOneCoeff p.1 * rankOneCoeff p.2) •
          (LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rankOneElem p.1) *
            LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rankOneElem p.2)) := by
  classical
  have hcoeff (p : RankOneIdx n × RankOneIdx n) :
      (rankOnePoly p.1 * rankOnePoly p.2).coeff a =
        if rankOneDeg p.1 + rankOneDeg p.2 = a then rankOneCoeff p.1 * rankOneCoeff p.2 else 0 := by
    rw [rankOnePoly_eq_monomial, rankOnePoly_eq_monomial, monomial_mul_monomial, coeff_monomial]
  simp only [deg4Op, hcoeff, ite_smul, zero_smul, Finset.sum_filter]

private lemma deg4Op_eq_sum_triple {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
    {a : (Fin n ⊕ Fin n) →₀ ℕ} {p₁ p₂ p₃ : RankOneIdx n × RankOneIdx n}
    (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃)
    (hiff : ∀ u v, rankOneDeg u + rankOneDeg v = a ↔ (u, v) = p₁ ∨ (u, v) = p₂ ∨ (u, v) = p₃) :
    deg4Op V a =
      (rankOneCoeff p₁.1 * rankOneCoeff p₁.2) •
        (LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rankOneElem p₁.1) *
          LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rankOneElem p₁.2)) +
      ((rankOneCoeff p₂.1 * rankOneCoeff p₂.2) •
        (LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rankOneElem p₂.1) *
          LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rankOneElem p₂.2)) +
      (rankOneCoeff p₃.1 * rankOneCoeff p₃.2) •
        (LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rankOneElem p₃.1) *
          LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rankOneElem p₃.2))) := by
  classical
  have hsub : Finset.univ.filter (fun p : RankOneIdx n × RankOneIdx n ↦
      rankOneDeg p.1 + rankOneDeg p.2 = a) = {p₁, p₂, p₃} := by
    ext ⟨u, v⟩
    simp [hiff u v]
  rw [deg4Op_eq_sum_filter, hsub, Finset.sum_insert (by simp [hp₁₂, hp₁₃]),
    Finset.sum_insert (by simp [hp₂₃]), Finset.sum_singleton]

/-- Commuting elements of `sp (Fin n) ℂ` act by commuting endomorphisms on any module `V`. -/
lemma commute_toEnd_of_lie_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
    {x y : sp (Fin n) ℂ} (h : ⁅x, y⁆ = 0) :
    Commute (LieModule.toEnd ℂ (sp (Fin n) ℂ) V x) (LieModule.toEnd ℂ (sp (Fin n) ℂ) V y) := by
  rw [commute_iff_eq]
  apply sub_eq_zero.mp
  change ⁅LieModule.toEnd ℂ (sp (Fin n) ℂ) V x, LieModule.toEnd ℂ (sp (Fin n) ℂ) V y⁆ = 0
  rw [← LieHom.map_lie, h, map_zero]

private lemma lie_rootVecPosSum_self_rootVecDiff {i j : Fin n} (hij : i ≠ j) :
    ⁅rootVecPosSum n ℂ i i, rootVecDiff n ℂ i j⁆ = 0 := by
  apply Subtype.ext
  change (rootVecPosSum n ℂ i i).1 * (rootVecDiff n ℂ i j).1 -
    (rootVecDiff n ℂ i j).1 * (rootVecPosSum n ℂ i i).1 = 0
  simp [add_mul, mul_add, sub_mul, mul_sub, Matrix.single_mul_single_of_ne, hij, hij.symm]

private lemma rankOneDeg_le_apply {n : ℕ} {idx₁ idx₂ : RankOneIdx n} {a : (Fin n ⊕ Fin n) →₀ ℕ}
    (h : rankOneDeg idx₁ + rankOneDeg idx₂ = a) (x : Fin n ⊕ Fin n) :
    rankOneDeg idx₁ x ≤ a x := by
  have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ ↦ d x) h
  rw [Finsupp.add_apply] at this
  omega

private lemma rankOneDeg_le_apply_right {n : ℕ} {idx₁ idx₂ : RankOneIdx n}
    {a : (Fin n ⊕ Fin n) →₀ ℕ} (h : rankOneDeg idx₁ + rankOneDeg idx₂ = a)
    (x : Fin n ⊕ Fin n) :
    rankOneDeg idx₂ x ≤ a x := by
  rw [add_comm] at h
  exact rankOneDeg_le_apply h x

private lemma eq_posLong_of_le_inl {n : ℕ} {i : Fin n} {idx : RankOneIdx n}
    (hle : ∀ x : Fin n ⊕ Fin n, x ≠ .inl i → rankOneDeg idx x = 0) :
    idx = .posLong i := by
  have hvar1 : rankOneDeg idx (rankOneVar₁ idx) ≠ 0 := by simp [rankOneDeg, Finsupp.single_apply]
  have hvar2 : rankOneDeg idx (rankOneVar₂ idx) ≠ 0 := by simp [rankOneDeg, Finsupp.single_apply]
  have hv1 : rankOneVar₁ idx = .inl i := by by_contra hne; exact hvar1 (hle _ hne)
  have hv2 : rankOneVar₂ idx = .inl i := by by_contra hne; exact hvar2 (hle _ hne)
  cases idx with
  | cartan _ | diff _ => simp [rankOneVar₂] at hv2
  | negLong _ | negShort _ => simp [rankOneVar₁] at hv1
  | posLong _ => simp only [rankOneVar₁, Sum.inl.injEq] at hv1; subst hv1; rfl
  | posShort p =>
    simp only [rankOneVar₁, rankOneVar₂, Sum.inl.injEq] at hv1 hv2
    exact False.elim (p.2.ne (hv1.trans hv2.symm))

private lemma eq_negLong_of_le_inr {n : ℕ} {i : Fin n} {idx : RankOneIdx n}
    (hle : ∀ x : Fin n ⊕ Fin n, x ≠ .inr i → rankOneDeg idx x = 0) :
    idx = .negLong i := by
  have hvar1 : rankOneDeg idx (rankOneVar₁ idx) ≠ 0 := by simp [rankOneDeg, Finsupp.single_apply]
  have hvar2 : rankOneDeg idx (rankOneVar₂ idx) ≠ 0 := by simp [rankOneDeg, Finsupp.single_apply]
  have hv1 : rankOneVar₁ idx = .inr i := by by_contra hne; exact hvar1 (hle _ hne)
  have hv2 : rankOneVar₂ idx = .inr i := by by_contra hne; exact hvar2 (hle _ hne)
  cases idx with
  | cartan _ | posLong _ | diff _ | posShort _ => simp [rankOneVar₁] at hv1
  | negLong _ => simp only [rankOneVar₁, Sum.inr.injEq] at hv1; subst hv1; rfl
  | negShort p =>
    simp only [rankOneVar₁, rankOneVar₂, Sum.inr.injEq] at hv1 hv2
    exact False.elim (p.2.ne (hv1.trans hv2.symm))

/-- Degree-4 coefficient of `s_i^4` in `g₂(s)`: `(1/4) X_{2ε_i}^2`. -/
theorem deg4Coeff_inl_pow_four (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V] (i : Fin n) :
    deg4Op V (4 • Finsupp.single (.inl i) 1) =
      ((1 : ℂ) / 4) • (LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rootVecPosSum n ℂ i i) ^ 2) := by
  classical
  rw [deg4Op_eq_sum_filter, Finset.sum_eq_single (.posLong i, .posLong i)]
  · simp [pow_two]; norm_num
  · rintro ⟨u, v⟩ hp hpne; exfalso
    have hsum := (Finset.mem_filter.mp hp).2
    have h1 : u = .posLong i := eq_posLong_of_le_inl fun x hx ↦ by
      simpa [hx.symm] using rankOneDeg_le_apply hsum x
    have h2 : v = .posLong i := eq_posLong_of_le_inl fun x hx ↦ by
      simpa [hx.symm] using rankOneDeg_le_apply_right hsum x
    exact hpne (Prod.ext h1 h2)
  · intro hnot; exfalso; apply hnot
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    ext (a | a)
    · simp only [rankOneDeg, rankOneVar₁, rankOneVar₂, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul, Sum.inl.injEq]
      split_ifs <;> omega
    · simp [rankOneDeg, rankOneVar₁, rankOneVar₂]

/-- Degree-4 coefficient of `s_{n+i}^4` in `g₂(s)`: `(1/4) X_{-2ε_i}^2`. -/
theorem deg4Coeff_inr_pow_four (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V] (i : Fin n) :
    deg4Op V (4 • Finsupp.single (.inr i) 1) =
      ((1 : ℂ) / 4) • (LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rootVecNegSum n ℂ i i) ^ 2) := by
  classical
  rw [deg4Op_eq_sum_filter, Finset.sum_eq_single (.negLong i, .negLong i)]
  · simp [pow_two]; norm_num
  · rintro ⟨u, v⟩ hp hpne; exfalso
    have hsum := (Finset.mem_filter.mp hp).2
    have h1 : u = .negLong i := eq_negLong_of_le_inr fun x hx ↦ by
      simpa [hx.symm] using rankOneDeg_le_apply hsum x
    have h2 : v = .negLong i := eq_negLong_of_le_inr fun x hx ↦ by
      simpa [hx.symm] using rankOneDeg_le_apply_right hsum x
    exact hpne (Prod.ext h1 h2)
  · intro hnot; exfalso; apply hnot
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    ext (a | a)
    · simp [rankOneDeg, rankOneVar₁, rankOneVar₂]
    · simp only [rankOneDeg, rankOneVar₁, rankOneVar₂, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul, Sum.inr.injEq]
      split_ifs <;> omega

private lemma rankOneDeg_add_eq_two_two_iff {n : ℕ} {x y : Fin n ⊕ Fin n} (hxy : x ≠ y)
    {i₁ i₂ i₃ : RankOneIdx n}
    (hd₁ : rankOneDeg i₁ = 2 • Finsupp.single x 1)
    (hd₂ : rankOneDeg i₂ = 2 • Finsupp.single y 1)
    (hd₃ : rankOneDeg i₃ = Finsupp.single x 1 + Finsupp.single y 1)
    (hsupp : ∀ idx : RankOneIdx n,
      (∀ z : Fin n ⊕ Fin n, z ≠ x → z ≠ y → rankOneDeg idx z = 0) →
        idx = i₁ ∨ idx = i₂ ∨ idx = i₃)
    (u v : RankOneIdx n) :
    rankOneDeg u + rankOneDeg v = 2 • Finsupp.single x 1 + 2 • Finsupp.single y 1 ↔
      (u, v) = (i₁, i₂) ∨ (u, v) = (i₂, i₁) ∨ (u, v) = (i₃, i₃) := by
  constructor
  · intro hsum
    have hk : ∀ idx : RankOneIdx n,
        (∀ z, rankOneDeg idx z ≤
          (2 • Finsupp.single x 1 + 2 • Finsupp.single y 1 : (Fin n ⊕ Fin n) →₀ ℕ) z) →
          idx = i₁ ∨ idx = i₂ ∨ idx = i₃ := fun idx hle ↦
      hsupp idx fun z hzx hzy ↦ by simpa [hzx.symm, hzy.symm] using hle z
    have hx_cnt := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ ↦ d x) hsum
    rcases hk u (rankOneDeg_le_apply hsum) with rfl | rfl | rfl <;>
      rcases hk v (rankOneDeg_le_apply_right hsum) with rfl | rfl | rfl
    · simp [hd₁, hxy] at hx_cnt
    · exact .inl rfl
    · simp [hd₁, hd₃, hxy] at hx_cnt
    · exact .inr (.inl rfl)
    · simp [hd₂, hxy.symm] at hx_cnt
    · simp [hd₂, hd₃, hxy.symm] at hx_cnt
    · simp [hd₁, hd₃, hxy] at hx_cnt
    · simp [hd₂, hd₃, hxy.symm] at hx_cnt
    · exact .inr (.inr rfl)
  · rintro (h | h | h) <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · rw [hd₁, hd₂]
    · rw [hd₂, hd₁, add_comm]
    · rw [hd₃]; ext z; simp [two_smul]; omega

private lemma mem_inl_two_of_le {n : ℕ} {i j : Fin n} (hij : i < j) {idx : RankOneIdx n}
    (hle : ∀ x : Fin n ⊕ Fin n, x ≠ .inl i → x ≠ .inl j → rankOneDeg idx x = 0) :
    idx = .posLong i ∨ idx = .posLong j ∨ idx = .posShort ⟨(i, j), hij⟩ := by
  have hvar1 : rankOneDeg idx (rankOneVar₁ idx) ≠ 0 := by simp [rankOneDeg, Finsupp.single_apply]
  have hvar2 : rankOneDeg idx (rankOneVar₂ idx) ≠ 0 := by simp [rankOneDeg, Finsupp.single_apply]
  have hv1 : rankOneVar₁ idx = .inl i ∨ rankOneVar₁ idx = .inl j := by
    by_contra hnot; push Not at hnot; exact hvar1 (hle _ hnot.1 hnot.2)
  have hv2 : rankOneVar₂ idx = .inl i ∨ rankOneVar₂ idx = .inl j := by
    by_contra hnot; push Not at hnot; exact hvar2 (hle _ hnot.1 hnot.2)
  cases idx with
  | cartan _ | diff _ => simp [rankOneVar₂] at hv2
  | negLong _ | negShort _ => simp [rankOneVar₁] at hv1
  | posLong _ =>
    rcases hv1 with h | h <;> simp only [rankOneVar₁, Sum.inl.injEq] at h <;> subst h
    · exact .inl rfl
    · exact .inr (.inl rfl)
  | posShort p =>
    rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2 <;>
      simp only [rankOneVar₁, rankOneVar₂, Sum.inl.injEq] at h1 h2
    · exact False.elim (p.2.ne (h1.trans h2.symm))
    · have hp : p = ⟨(i, j), hij⟩ := Subtype.ext (Prod.ext h1 h2); subst hp; exact .inr (.inr rfl)
    · have hp : p.1.1 < p.1.2 := p.2; omega
    · exact False.elim (p.2.ne (h1.trans h2.symm))

private lemma mem_inr_two_of_le {n : ℕ} {i j : Fin n} (hij : i < j) {idx : RankOneIdx n}
    (hle : ∀ x : Fin n ⊕ Fin n, x ≠ .inr i → x ≠ .inr j → rankOneDeg idx x = 0) :
    idx = .negLong i ∨ idx = .negLong j ∨ idx = .negShort ⟨(i, j), hij⟩ := by
  have hvar1 : rankOneDeg idx (rankOneVar₁ idx) ≠ 0 := by simp [rankOneDeg, Finsupp.single_apply]
  have hvar2 : rankOneDeg idx (rankOneVar₂ idx) ≠ 0 := by simp [rankOneDeg, Finsupp.single_apply]
  have hv1 : rankOneVar₁ idx = .inr i ∨ rankOneVar₁ idx = .inr j := by
    by_contra hnot; push Not at hnot; exact hvar1 (hle _ hnot.1 hnot.2)
  have hv2 : rankOneVar₂ idx = .inr i ∨ rankOneVar₂ idx = .inr j := by
    by_contra hnot; push Not at hnot; exact hvar2 (hle _ hnot.1 hnot.2)
  cases idx with
  | cartan _ | posLong _ | diff _ | posShort _ => simp [rankOneVar₁] at hv1
  | negLong _ =>
    rcases hv1 with h | h <;> simp only [rankOneVar₁, Sum.inr.injEq] at h <;> subst h
    · exact .inl rfl
    · exact .inr (.inl rfl)
  | negShort p =>
    rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2 <;>
      simp only [rankOneVar₁, rankOneVar₂, Sum.inr.injEq] at h1 h2
    · exact False.elim (p.2.ne (h1.trans h2.symm))
    · have hp : p = ⟨(i, j), hij⟩ := Subtype.ext (Prod.ext h1 h2); subst hp; exact .inr (.inr rfl)
    · have hp : p.1.1 < p.1.2 := p.2; omega
    · exact False.elim (p.2.ne (h1.trans h2.symm))

/-- Degree-4 coefficient of `s_i^2 s_j^2` (`i < j`) in `g₂(s)`:
`X_{ε_i + ε_j}^2 + (1/2) X_{2ε_i} X_{2ε_j}`. -/
theorem deg4Coeff_inl_sq_inl_sq (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
    {i j : Fin n} (hij : i < j) :
    deg4Op V (2 • Finsupp.single (.inl i) 1 + 2 • Finsupp.single (.inl j) 1) =
      (LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rootVecPosSum n ℂ i j) ^ 2) +
        ((1 : ℂ) / 2) •
          (LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rootVecPosSum n ℂ i i) *
            LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rootVecPosSum n ℂ j j)) := by
  rw [deg4Op_eq_sum_triple (p₁ := (.posLong i, .posLong j)) (p₂ := (.posLong j, .posLong i))
    (p₃ := (.posShort ⟨(i, j), hij⟩, .posShort ⟨(i, j), hij⟩))
    (fun h ↦ hij.ne (by simpa using congrArg Prod.fst h)) (by simp) (by simp)
    (rankOneDeg_add_eq_two_two_iff (by simp [hij.ne])
      (by simp [rankOneDeg, rankOneVar₁, rankOneVar₂, two_smul])
      (by simp [rankOneDeg, rankOneVar₁, rankOneVar₂, two_smul])
      (by simp [rankOneDeg, rankOneVar₁, rankOneVar₂])
      (fun _ ↦ mem_inl_two_of_le hij))]
  have hcomm :=
    (commute_toEnd_of_lie_eq_zero (V := V) (lie_rootVecPosSum_rootVecPosSum n ℂ j j i i)).eq
  simp only [rankOneCoeff_posLong, rankOneCoeff_posShort, rankOneElem_posLong,
    rankOneElem_posShort, hcomm]
  rw [pow_two, ← add_assoc, ← add_smul]
  norm_num
  abel

/-- Degree-4 coefficient of `s_{n+i}^2 s_{n+j}^2` (`i < j`) in `g₂(s)`:
`X_{-ε_i - ε_j}^2 + (1/2) X_{-2ε_j} X_{-2ε_i}`. -/
theorem deg4Coeff_inr_sq_inr_sq (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
    {i j : Fin n} (hij : i < j) :
    deg4Op V (2 • Finsupp.single (.inr i) 1 + 2 • Finsupp.single (.inr j) 1) =
      (LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rootVecNegSum n ℂ i j) ^ 2) +
        ((1 : ℂ) / 2) •
          (LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rootVecNegSum n ℂ j j) *
            LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rootVecNegSum n ℂ i i)) := by
  rw [deg4Op_eq_sum_triple (p₁ := (.negLong i, .negLong j)) (p₂ := (.negLong j, .negLong i))
    (p₃ := (.negShort ⟨(i, j), hij⟩, .negShort ⟨(i, j), hij⟩))
    (fun h ↦ hij.ne (by simpa using congrArg Prod.fst h)) (by simp) (by simp)
    (rankOneDeg_add_eq_two_two_iff (by simp [hij.ne])
      (by simp [rankOneDeg, rankOneVar₁, rankOneVar₂, two_smul])
      (by simp [rankOneDeg, rankOneVar₁, rankOneVar₂, two_smul])
      (by simp [rankOneDeg, rankOneVar₁, rankOneVar₂])
      (fun _ ↦ mem_inr_two_of_le hij))]
  have hcomm :=
    (commute_toEnd_of_lie_eq_zero (V := V) (lie_rootVecNegSum_rootVecNegSum n ℂ i i j j)).eq
  simp only [rankOneCoeff_negLong, rankOneCoeff_negShort, rankOneElem_negLong,
    rankOneElem_negShort, hcomm]
  rw [pow_two, ← add_assoc, ← add_smul]
  norm_num
  abel

private lemma mem_inl_inr_of_le {n : ℕ} {i j : Fin n} (hij : i ≠ j) {idx : RankOneIdx n}
    (hle : ∀ x : Fin n ⊕ Fin n, x ≠ .inl i → x ≠ .inr j → rankOneDeg idx x = 0) :
    idx = .posLong i ∨ idx = .negLong j ∨ idx = .diff ⟨(i, j), hij⟩ := by
  have hvar1 : rankOneDeg idx (rankOneVar₁ idx) ≠ 0 := by simp [rankOneDeg, Finsupp.single_apply]
  have hvar2 : rankOneDeg idx (rankOneVar₂ idx) ≠ 0 := by simp [rankOneDeg, Finsupp.single_apply]
  have hv1 : rankOneVar₁ idx = .inl i ∨ rankOneVar₁ idx = .inr j := by
    by_contra hnot; push Not at hnot; exact hvar1 (hle _ hnot.1 hnot.2)
  have hv2 : rankOneVar₂ idx = .inl i ∨ rankOneVar₂ idx = .inr j := by
    by_contra hnot; push Not at hnot; exact hvar2 (hle _ hnot.1 hnot.2)
  cases idx with
  | cartan _ =>
    simp only [rankOneVar₁, rankOneVar₂, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      or_false, false_or] at hv1 hv2
    exact False.elim (hij (hv1.symm.trans hv2))
  | negLong _ =>
    simp only [rankOneVar₁, Sum.inr.injEq, reduceCtorEq, false_or] at hv1
    subst hv1; exact .inr (.inl rfl)
  | posLong _ =>
    simp only [rankOneVar₁, Sum.inl.injEq, reduceCtorEq, or_false] at hv1
    subst hv1; exact .inl rfl
  | diff p =>
    simp only [rankOneVar₁, rankOneVar₂, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      or_false, false_or] at hv1 hv2
    have hp : p = ⟨(i, j), hij⟩ := Subtype.ext (Prod.ext hv1 hv2)
    subst hp
    exact .inr (.inr rfl)
  | negShort p =>
    simp only [rankOneVar₁, rankOneVar₂, Sum.inr.injEq, reduceCtorEq, false_or] at hv1 hv2
    exact False.elim (p.2.ne (hv1.trans hv2.symm))
  | posShort p =>
    simp only [rankOneVar₁, rankOneVar₂, Sum.inl.injEq, reduceCtorEq, or_false] at hv1 hv2
    exact False.elim (p.2.ne (hv1.trans hv2.symm))

/-- Degree-4 coefficient of `s_i^2 s_{n+j}^2` (`i ≠ j`) in `g₂(s)`:
`X_{ε_i - ε_j}^2 - (1/2) X_{-2ε_j} X_{2ε_i}`. -/
theorem deg4Coeff_inl_sq_inr_sq (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
    {i j : Fin n} (hij : i ≠ j) :
    deg4Op V (2 • Finsupp.single (.inl i) 1 + 2 • Finsupp.single (.inr j) 1) =
      (LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rootVecDiff n ℂ i j) ^ 2) -
        ((1 : ℂ) / 2) •
          (LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rootVecNegSum n ℂ j j) *
            LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rootVecPosSum n ℂ i i)) := by
  rw [deg4Op_eq_sum_triple (p₁ := (.posLong i, .negLong j)) (p₂ := (.negLong j, .posLong i))
    (p₃ := (.diff ⟨(i, j), hij⟩, .diff ⟨(i, j), hij⟩)) (by simp) (by simp) (by simp)
    (rankOneDeg_add_eq_two_two_iff (by simp)
      (by simp [rankOneDeg, rankOneVar₁, rankOneVar₂, two_smul])
      (by simp [rankOneDeg, rankOneVar₁, rankOneVar₂, two_smul])
      (by simp [rankOneDeg, rankOneVar₁, rankOneVar₂])
      (fun _ ↦ mem_inl_inr_of_le hij))]
  have hcomm := (commute_toEnd_of_lie_eq_zero (V := V)
    (lie_rootVecPosSum_self_rootVecNegSum_self n ℂ hij)).eq
  simp only [rankOneCoeff_posLong, rankOneCoeff_negLong, rankOneCoeff_diff,
    rankOneElem_posLong, rankOneElem_negLong, rankOneElem_diff, hcomm]
  rw [pow_two, ← add_assoc, ← add_smul,
    show (-(1 / 2 : ℂ) * (1 / 2) + 1 / 2 * -(1 / 2)) = -((1 : ℂ) / 2) by norm_num,
    one_mul, one_smul, neg_smul, add_comm, ← sub_eq_add_neg]

/-- Degree-4 coefficient of `s_i^3 s_{n+j}` (`i ≠ j`) in `g₂(s)`:
`-X_{ε_i - ε_j} X_{2ε_i}`. -/
theorem deg4Coeff_inl_cube_inr (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
    {i j : Fin n} (hij : i ≠ j) :
    deg4Op V (3 • Finsupp.single (.inl i) 1 + Finsupp.single (.inr j) 1) =
      -(LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rootVecDiff n ℂ i j) *
          LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rootVecPosSum n ℂ i i)) := by
  classical
  let a : (Fin n ⊕ Fin n) →₀ ℕ := 3 • Finsupp.single (.inl i) 1 + Finsupp.single (.inr j) 1
  let p₁ : RankOneIdx n × RankOneIdx n := (.posLong i, .diff ⟨(i, j), hij⟩)
  let p₂ : RankOneIdx n × RankOneIdx n := (.diff ⟨(i, j), hij⟩, .posLong i)
  have hsub : Finset.univ.filter (fun p : RankOneIdx n × RankOneIdx n ↦
      rankOneDeg p.1 + rankOneDeg p.2 = a) = {p₁, p₂} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hsum
      have hk : ∀ idx : RankOneIdx n, (∀ x, rankOneDeg idx x ≤ a x) →
          idx = .posLong i ∨ idx = .diff ⟨(i, j), hij⟩ := fun idx hle ↦ by
        rcases mem_inl_inr_of_le hij
          (fun x hxi hxj ↦ by simpa [a, hxi.symm, hxj.symm] using hle x)
          with rfl | rfl | rfl
        · exact .inl rfl
        · have hj_le := hle (.inr j)
          simp [a, rankOneDeg, rankOneVar₁, rankOneVar₂] at hj_le
        · exact .inr rfl
      have hj_cnt := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ ↦ d (.inr j)) hsum
      rcases hk u (rankOneDeg_le_apply hsum) with rfl | rfl <;>
        rcases hk v (rankOneDeg_le_apply_right hsum) with rfl | rfl
      · simp [a, rankOneDeg, rankOneVar₁, rankOneVar₂] at hj_cnt
      · exact .inl rfl
      · exact .inr rfl
      · simp [a, rankOneDeg, rankOneVar₁, rankOneVar₂] at hj_cnt
    · rintro (h | h) <;> dsimp only [p₁, p₂] at h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;>
        ext (x | x) <;>
        simp [a, rankOneDeg, rankOneVar₁, rankOneVar₂, Finsupp.single_apply] <;>
        split_ifs <;> omega
  rw [deg4Op_eq_sum_filter, hsub, Finset.sum_insert (by simp [p₁, p₂]), Finset.sum_singleton]
  have hcomm := (commute_toEnd_of_lie_eq_zero (V := V) (lie_rootVecPosSum_self_rootVecDiff hij)).eq
  dsimp only [p₁, p₂]
  simp only [rankOneCoeff_posLong, rankOneCoeff_diff, rankOneElem_posLong, rankOneElem_diff, hcomm]
  rw [← add_smul]
  norm_num

end G1AndG2

end PolynomialOperators

end Papers.arxiv_2503_00749
