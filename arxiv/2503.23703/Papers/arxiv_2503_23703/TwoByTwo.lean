module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, Cristhian Garay López,
   "Minimal solutions of tropical linear differential systems", arXiv:2503.23703v1,
   https://arxiv.org/abs/2503.23703. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23703.GeneralBounds
public import Papers.arxiv_2503_23703.Systems

import Mathlib.Tactic.Linarith

/-!
# Exact Upper Bound on Minimal Solutions of $2 \times 2$ Generic Regular Systems

This module formalizes Section 4.1 of Grigoriev and Garay López, *Minimal solutions of
tropical linear differential systems* (`arXiv:2503.23703v1`), establishing under standard Lean
axioms that every generic regular $2 \times 2$ TLDE system of differential order $(k_u, k_v)$ has
at most $(k_u + k_v)(k_u + k_v + 1) / 2$ minimal solutions (Section 4.2, including Remark 4.9,
Theorem 4.10, and Corollary 4.11, is formalized in `Papers.arxiv_2503_23703.TwoByTwoConstruction`):

- The determinant invariant `twoByTwoDet`, parameter invariants `twoByTwoParamU` and
  `twoByTwoParamV`, and equation/variable swap symmetries `swapEqsSys` and `swapVarsSys`.
- Classification and uniqueness of minimal solutions into five disjoint types
  `IsTypeUV`, `IsTypeUU`, `IsTypeVV`, `IsTypeU`, `IsTypeV` (Lemma 4.6).
- Sign and active-slice rigidity across single-low and double-low minimal solutions (Lemma 4.7).
- The sharp upper bound `(k 0 + k 1) * (k 0 + k 1 + 1) / 2` (Theorem 4.8).

## Main declarations

* `twoByTwoDet`, `twoByTwoParamU`, `twoByTwoParamV`, `twoByTwoDet_ne_zero`,
  `twoByTwoParamU_ne_zero`, `twoByTwoParamU_add_det_ne_zero`, `swapEqsSys`, `swapVarsSys`,
  `swapVarsTuple`: invariants and coordinate/equation swap symmetries.
* `IsTypeUV`, `IsTypeUU`, `IsTypeVV`, `IsTypeU`, `IsTypeV`, `minSol_twoByTwo_card_low_pos`,
  `minSol_twoByTwo_unique`: Lemma 4.6.
* `rigidity_typeU`, `rigidity_typeUV_or_UU`, `rigidity_match_slice`, `rigidity_match_slice_v`:
  Lemma 4.7.
* `ncard_sysMinSolSet_twoByTwo_le`: Theorem 4.8.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.23703v1`), Section 4.1.
-/

public section

namespace Papers.arxiv_2503_23703

/-! ### Invariants and swap symmetries -/

section InvariantsAndSymmetries

private lemma mem_sysSolSet_iff {m n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem m k}
    {S : Fin n → Set ℕ} : S ∈ sysSolSet sys ↔ IsSysSol sys S := Iff.rfl

private lemma mem_sysMinSolSet_iff {m n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem m k}
    {S : Fin n → Set ℕ} :
    S ∈ sysMinSolSet sys ↔
      (IsSysSol sys S ∧ S ≠ ⊥) ∧ ∀ T, IsSysSol sys T → T ≠ ⊥ → T ≤ S → S ≤ T := by
  exact mem_minNonzero_iff

/-- The $2 \times 2$ tropical determinant difference
$A = A_{u, 1} - A_{u, 2} - A_{v, 1} + A_{v, 2}$. -/
def twoByTwoDet {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) : ℤ :=
  evalA (sys 0) 0 (k 0) - evalA (sys 1) 0 (k 0) -
    evalA (sys 0) 1 (k 1) + evalA (sys 1) 1 (k 1)

/-- Definitional expansion of `twoByTwoDet`. -/
theorem twoByTwoDet_def {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) :
    twoByTwoDet sys =
      evalA (sys 0) 0 (k 0) - evalA (sys 1) 0 (k 0) -
        evalA (sys 0) 1 (k 1) + evalA (sys 1) 1 (k 1) := by
  rfl

/-- The parameter $A_i' = A_{i, u, 2} - A_{i, u, 1} - A_{v, 2} + A_{v, 1}$ for $i < k_0$. -/
def twoByTwoParamU {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (i : Fin (k 0)) : ℤ :=
  evalA (sys 1) 0 i.1 - evalA (sys 0) 0 i.1 -
    evalA (sys 1) 1 (k 1) + evalA (sys 0) 1 (k 1)

/-- Definitional expansion of `twoByTwoParamU`. -/
theorem twoByTwoParamU_def {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (i : Fin (k 0)) :
    twoByTwoParamU sys i =
      evalA (sys 1) 0 i.1 - evalA (sys 0) 0 i.1 -
        evalA (sys 1) 1 (k 1) + evalA (sys 0) 1 (k 1) := by
  rfl

/-- The symmetric parameter $B_p' = A_{p, v, 2} - A_{p, v, 1} - A_{u, 2} + A_{u, 1}$
for $p < k_1$. -/
def twoByTwoParamV {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (p : Fin (k 1)) : ℤ :=
  evalA (sys 1) 1 p.1 - evalA (sys 0) 1 p.1 -
    evalA (sys 1) 0 (k 0) + evalA (sys 0) 0 (k 0)

/-- Definitional expansion of `twoByTwoParamV`. -/
theorem twoByTwoParamV_def {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (p : Fin (k 1)) :
    twoByTwoParamV sys p =
      evalA (sys 1) 1 p.1 - evalA (sys 0) 1 p.1 -
        evalA (sys 1) 0 (k 0) + evalA (sys 0) 0 (k 0) := by
  rfl

/-- Under `SysIsGeneric`, the determinant difference `twoByTwoDet sys` is nonzero. -/
theorem twoByTwoDet_ne_zero {k : Fin 2 → ℕ} {sys : TLDESystem 2 k} (hgen : SysIsGeneric sys) :
    twoByTwoDet sys ≠ 0 := by
  intro h0
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap (0 : Fin 2) 1 :=
    fun h ↦ absurd (Equiv.congr_fun h 0) (by decide)
  apply hne
  apply (sysIsGeneric_def.mp hgen).1
  simp only [Fin.sum_univ_two, Equiv.Perm.one_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  rw [twoByTwoDet_def] at h0
  omega

/-- Under `SysIsGeneric`, the parameter `twoByTwoParamU sys i` is nonzero. -/
theorem twoByTwoParamU_ne_zero {k : Fin 2 → ℕ} {sys : TLDESystem 2 k} (hgen : SysIsGeneric sys)
    (i : Fin (k 0)) : twoByTwoParamU sys i ≠ 0 := by
  have h62 := (sysIsGeneric_def.mp hgen).2 (show (0 : Fin 2) ≠ 1 by decide) 1 0 0 i i
  rw [twoByTwoParamU_def]
  omega

/-- Under `SysIsGeneric`, the sum `twoByTwoParamU sys i + twoByTwoDet sys` is nonzero. -/
theorem twoByTwoParamU_add_det_ne_zero {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hgen : SysIsGeneric sys) (i : Fin (k 0)) :
    twoByTwoParamU sys i + twoByTwoDet sys ≠ 0 := by
  have h62 := (sysIsGeneric_def.mp hgen).2 (show (0 : Fin 2) ≠ 1 by decide) 0 0 0 i i
  rw [twoByTwoParamU_def, twoByTwoDet_def]
  omega

/-- Swap the two equations of a $2 \times 2$ TLDE system. -/
def swapEqsSys {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) : TLDESystem 2 k :=
  fun l ↦ sys (![(1 : Fin 2), 0] l)

/-- Evaluation of `swapEqsSys` at equation `l`. -/
@[simp]
theorem swapEqsSys_apply {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (l : Fin 2) :
    swapEqsSys sys l = sys (![(1 : Fin 2), 0] l) := by
  rfl

/-- `swapEqsSys` is an involution. -/
@[simp]
theorem swapEqsSys_swapEqsSys {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) :
    swapEqsSys (swapEqsSys sys) = sys := by
  funext l; fin_cases l <;> rfl

/-- Swapping equations negates `twoByTwoDet`. -/
@[simp]
theorem twoByTwoDet_swapEqsSys {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) :
    twoByTwoDet (swapEqsSys sys) = -twoByTwoDet sys := by
  simp only [twoByTwoDet_def, swapEqsSys_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- Swapping equations negates `twoByTwoParamU`. -/
@[simp]
theorem twoByTwoParamU_swapEqsSys {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (i : Fin (k 0)) :
    twoByTwoParamU (swapEqsSys sys) i = -twoByTwoParamU sys i := by
  simp only [twoByTwoParamU_def, swapEqsSys_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- `swapEqsSys` preserves regularity. -/
@[simp]
theorem sysIsRegular_swapEqsSys {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) :
    SysIsRegular (swapEqsSys sys) ↔ SysIsRegular sys := by
  simp only [sysIsRegular_iff, swapEqsSys_apply]
  constructor
  · intro h l; fin_cases l; exacts [h 1, h 0]
  · intro h l; exact h _

/-- `swapEqsSys` preserves genericity. -/
@[simp]
theorem sysIsGeneric_swapEqsSys {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) :
    SysIsGeneric (swapEqsSys sys) ↔ SysIsGeneric sys := by
  have himp : ∀ s : TLDESystem 2 k, SysIsGeneric s → SysIsGeneric (swapEqsSys s) := by
    intro s hs
    refine ⟨fun σ₁ σ₂ heq ↦ ?_, fun l₁ l₂ hne j j₁ j₂ α β ↦ ?_⟩
    · dsimp only at heq
      let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
      have hsum : ∀ σ : Equiv.Perm (Fin 2),
          ∑ l : Fin 2, evalA (swapEqsSys s l) (σ l) (k (σ l)) =
            ∑ l : Fin 2, evalA (s l) ((σ * τ) l) (k ((σ * τ) l)) := fun σ ↦ by
        simp only [Fin.sum_univ_two, swapEqsSys_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Equiv.Perm.mul_apply, τ, Equiv.swap_apply_left, Equiv.swap_apply_right]
        omega
      rw [hsum σ₁, hsum σ₂] at heq
      exact mul_right_cancel ((sysIsGeneric_def.mp hs).1 heq)
    · have hne' : ![(1 : Fin 2), 0] l₁ ≠ ![(1 : Fin 2), 0] l₂ := by
        fin_cases l₁ <;> fin_cases l₂ <;> simp_all
      exact (sysIsGeneric_def.mp hs).2 hne' j j₁ j₂ α β
  exact ⟨fun h ↦ by simpa using himp (swapEqsSys sys) h, himp sys⟩

/-- `swapEqsSys` preserves solutions. -/
@[simp]
theorem isSysSol_swapEqsSys {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (S : Fin 2 → Set ℕ) :
    IsSysSol (swapEqsSys sys) S ↔ IsSysSol sys S := by
  constructor
  · intro h l; fin_cases l; exacts [h 1, h 0]
  · intro h l; exact h _

/-- `swapEqsSys` leaves `sysMinSolSet` unchanged. -/
@[simp]
theorem sysMinSolSet_swapEqsSys {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) :
    sysMinSolSet (swapEqsSys sys) = sysMinSolSet sys := by
  ext S
  simp only [mem_sysMinSolSet_iff, isSysSol_swapEqsSys]

/-- `swapEqsSys` swaps active slices between equation `0` and equation `1`. -/
@[simp]
theorem activeSlice_swapEqsSys {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (S : Fin 2 → Set ℕ)
    (l j : Fin 2) :
    activeSlice (swapEqsSys sys) S l j = activeSlice sys S (![(1 : Fin 2), 0] l) j := by
  rfl

/-- Swap the two variables of a $2 \times 2$ TLDE system. -/
def swapVarsSys {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) :
    TLDESystem 2 (k ∘ ![(1 : Fin 2), 0]) :=
  fun l j ↦ sys l (![(1 : Fin 2), 0] j)

/-- Evaluation of `swapVarsSys`. -/
@[simp]
theorem swapVarsSys_apply {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (l j : Fin 2) :
    swapVarsSys sys l j = sys l (![(1 : Fin 2), 0] j) := by
  rfl

/-- Swap the two coordinates of a solution tuple `S : Fin 2 → Set ℕ`. -/
def swapVarsTuple (S : Fin 2 → Set ℕ) : Fin 2 → Set ℕ :=
  fun j ↦ S (![(1 : Fin 2), 0] j)

/-- Evaluation of `swapVarsTuple`. -/
@[simp]
theorem swapVarsTuple_apply (S : Fin 2 → Set ℕ) (j : Fin 2) :
    swapVarsTuple S j = S (![(1 : Fin 2), 0] j) := by
  rfl

/-- `swapVarsTuple` is an involution. -/
@[simp]
theorem swapVarsTuple_swapVarsTuple (S : Fin 2 → Set ℕ) :
    swapVarsTuple (swapVarsTuple S) = S := by
  funext j; fin_cases j <;> rfl

/-- Swapping variables negates `twoByTwoDet`. -/
@[simp]
theorem twoByTwoDet_swapVarsSys {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) :
    twoByTwoDet (swapVarsSys sys) = -twoByTwoDet sys := by
  simp only [twoByTwoDet_def, evalA_eq_evalA1, swapVarsSys_apply, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- Swapping variables maps `twoByTwoParamU` to `twoByTwoParamV`. -/
@[simp]
theorem twoByTwoParamU_swapVarsSys {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (p : Fin (k 1)) :
    twoByTwoParamU (swapVarsSys sys) p = twoByTwoParamV sys p := by
  rfl

/-- `tropEval` is invariant under simultaneous variable swapping. -/
@[simp]
theorem tropEval_swapVarsSys {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (S : Fin 2 → Set ℕ)
    (l : Fin 2) :
    tropEval (swapVarsSys sys l) (swapVarsTuple S) = tropEval (sys l) S := by
  rw [tropEval_eq_inf_tropEval1, tropEval_eq_inf_tropEval1]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf fun j _ ↦ ?_
    fin_cases j
    · exact Finset.inf_le (f := fun j' : Fin 2 ↦
        tropEval1 (swapVarsSys sys l j') (swapVarsTuple S j')) (Finset.mem_univ 1)
    · exact Finset.inf_le (f := fun j' : Fin 2 ↦
        tropEval1 (swapVarsSys sys l j') (swapVarsTuple S j')) (Finset.mem_univ 0)
  · refine Finset.le_inf fun j _ ↦ ?_
    fin_cases j
    · exact Finset.inf_le (f := fun j' : Fin 2 ↦ tropEval1 (sys l j') (S j')) (Finset.mem_univ 1)
    · exact Finset.inf_le (f := fun j' : Fin 2 ↦ tropEval1 (sys l j') (S j')) (Finset.mem_univ 0)

/-- `IsSol` is invariant under simultaneous variable swapping. -/
@[simp]
theorem isSol_swapVarsSys {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (S : Fin 2 → Set ℕ) (l : Fin 2) :
    IsSol (swapVarsSys sys l) (swapVarsTuple S) ↔ IsSol (sys l) S := by
  rw [isSol_iff, isSol_iff, tropEval_swapVarsSys]
  let e : TermIdx (k ∘ ![(1 : Fin 2), 0]) ≃ TermIdx k :=
    { toFun := fun ⟨j, i⟩ ↦ ⟨![(1 : Fin 2), 0] j, i⟩
      invFun := fun ⟨j, i⟩ ↦ ⟨![(1 : Fin 2), 0] j, Fin.cast (by fin_cases j <;> rfl) i⟩
      left_inv := fun ⟨j, i⟩ ↦ by fin_cases j <;> rfl
      right_inv := fun ⟨j, i⟩ ↦ by fin_cases j <;> rfl }
  have hterm : ∀ x : TermIdx (k ∘ ![(1 : Fin 2), 0]),
      tldeTerm (swapVarsSys sys l) (swapVarsTuple S) x = tldeTerm (sys l) S (e x) := by
    rintro ⟨j, i⟩; fin_cases j <;> rfl
  constructor
  · rintro (htop | ⟨x₁, x₂, h12, h1, h2⟩)
    · exact Or.inl htop
    · exact Or.inr ⟨e x₁, e x₂, fun h ↦ h12 (e.injective h),
        (hterm x₁).symm.trans h1, (hterm x₂).symm.trans h2⟩
  · rintro (htop | ⟨y₁, y₂, h12, h1, h2⟩)
    · exact Or.inl htop
    · refine Or.inr ⟨e.symm y₁, e.symm y₂, fun h ↦ h12 (e.symm.injective h), ?_, ?_⟩
      · rw [hterm, e.apply_symm_apply]; exact h1
      · rw [hterm, e.apply_symm_apply]; exact h2

/-- `IsSysSol` is invariant under simultaneous variable swapping. -/
@[simp]
theorem isSysSol_swapVarsSys {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (S : Fin 2 → Set ℕ) :
    IsSysSol (swapVarsSys sys) (swapVarsTuple S) ↔ IsSysSol sys S :=
  ⟨fun h l ↦ (isSol_swapVarsSys sys S l).mp (h l),
   fun h l ↦ (isSol_swapVarsSys sys S l).mpr (h l)⟩

/-- `swapVarsTuple` preserves `⊥`. -/
@[simp]
theorem swapVarsTuple_eq_bot_iff (S : Fin 2 → Set ℕ) :
    swapVarsTuple S = ⊥ ↔ S = ⊥ := by
  constructor
  · intro h; funext j; fin_cases j
    · exact congr_fun h 1
    · exact congr_fun h 0
  · intro h; funext j; simp [h]

/-- `swapVarsTuple` preserves pointwise order. -/
theorem swapVarsTuple_le_iff {S T : Fin 2 → Set ℕ} :
    swapVarsTuple S ≤ swapVarsTuple T ↔ S ≤ T := by
  constructor
  · intro h j; fin_cases j; exacts [h 1, h 0]
  · intro h j; exact h _

/-- `swapVarsTuple` maps `sysMinSolSet sys` onto `sysMinSolSet (swapVarsSys sys)`. -/
@[simp]
theorem mem_sysMinSolSet_swapVarsSys {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (S : Fin 2 → Set ℕ) :
    swapVarsTuple S ∈ sysMinSolSet (swapVarsSys sys) ↔ S ∈ sysMinSolSet sys := by
  simp only [mem_sysMinSolSet_iff, isSysSol_swapVarsSys, ne_eq, swapVarsTuple_eq_bot_iff]
  refine and_congr Iff.rfl ⟨fun h T hTsol hTne hTS ↦ ?_, fun h T hTsol hTne hTS ↦ ?_⟩
  · exact swapVarsTuple_le_iff.mp (h (swapVarsTuple T) ((isSysSol_swapVarsSys sys T).mpr hTsol)
      ((swapVarsTuple_eq_bot_iff T).not.mpr hTne) (swapVarsTuple_le_iff.mpr hTS))
  · have hT' : swapVarsTuple (swapVarsTuple T) = T := swapVarsTuple_swapVarsTuple T
    rw [← hT'] at hTsol hTne hTS ⊢
    exact swapVarsTuple_le_iff.mpr (h (swapVarsTuple T) ((isSysSol_swapVarsSys sys _).mp hTsol)
      ((swapVarsTuple_eq_bot_iff _).not.mp hTne) (swapVarsTuple_le_iff.mp hTS))

/-- `swapVarsSys` preserves the cardinality of `sysMinSolSet`. -/
@[simp]
theorem ncard_sysMinSolSet_swapVarsSys {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) :
    (sysMinSolSet (swapVarsSys sys)).ncard = (sysMinSolSet sys).ncard := by
  have himg : swapVarsTuple '' sysMinSolSet sys = sysMinSolSet (swapVarsSys sys) := by
    ext T
    constructor
    · rintro ⟨S, hS, rfl⟩; exact (mem_sysMinSolSet_swapVarsSys sys S).mpr hS
    · intro hT
      refine ⟨swapVarsTuple T, ?_, swapVarsTuple_swapVarsTuple T⟩
      rw [← mem_sysMinSolSet_swapVarsSys, swapVarsTuple_swapVarsTuple]
      exact hT
  rw [← himg]
  exact Set.ncard_image_of_injective _ (Function.Involutive.injective swapVarsTuple_swapVarsTuple)

/-- Active slices under `swapVarsSys` and `swapVarsTuple`. -/
@[simp]
theorem activeSlice_swapVarsSys {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (S : Fin 2 → Set ℕ)
    (l j : Fin 2) :
    activeSlice (swapVarsSys sys) (swapVarsTuple S) l j =
      activeSlice sys S l (![(1 : Fin 2), 0] j) := by
  ext α
  simp [mem_activeSlice_iff, evalA_eq_evalA1]

/-- `swapVarsSys` preserves regularity. -/
@[simp]
theorem sysIsRegular_swapVarsSys {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) :
    SysIsRegular (swapVarsSys sys) ↔ SysIsRegular sys := by
  simp only [sysIsRegular_iff, isRegular_iff, swapVarsSys_apply, evalA_eq_evalA1]
  constructor
  · intro h l
    refine ⟨fun j α ↦ ?_, fun ⟨j₁, α₁⟩ ⟨j₂, α₂⟩ heq ↦ ?_⟩
    · fin_cases j
      · exact (h l).1 1 α
      · exact (h l).1 0 α
    · fin_cases j₁ <;> fin_cases j₂
      · have hinv := (h l).2 (a₁ := ⟨1, α₁⟩) (a₂ := ⟨1, α₂⟩) heq
        cases hinv; rfl
      · have hinv := (h l).2 (a₁ := ⟨1, α₁⟩) (a₂ := ⟨0, α₂⟩) heq
        exact absurd (show (1 : Fin 2) = 0 from congr_arg Sigma.fst hinv) (by decide)
      · have hinv := (h l).2 (a₁ := ⟨0, α₁⟩) (a₂ := ⟨1, α₂⟩) heq
        exact absurd (show (0 : Fin 2) = 1 from congr_arg Sigma.fst hinv) (by decide)
      · have hinv := (h l).2 (a₁ := ⟨0, α₁⟩) (a₂ := ⟨0, α₂⟩) heq
        cases hinv; rfl
  · intro h l
    refine ⟨fun j α ↦ (h l).1 (![(1 : Fin 2), 0] j) α, fun ⟨j₁, α₁⟩ ⟨j₂, α₂⟩ heq ↦ ?_⟩
    fin_cases j₁ <;> fin_cases j₂
    · have hinv := (h l).2 (a₁ := ⟨1, α₁⟩) (a₂ := ⟨1, α₂⟩) heq
      cases hinv; rfl
    · have hinv := (h l).2 (a₁ := ⟨1, α₁⟩) (a₂ := ⟨0, α₂⟩) heq
      exact absurd (show (1 : Fin 2) = 0 from congr_arg Sigma.fst hinv) (by decide)
    · have hinv := (h l).2 (a₁ := ⟨0, α₁⟩) (a₂ := ⟨1, α₂⟩) heq
      exact absurd (show (0 : Fin 2) = 1 from congr_arg Sigma.fst hinv) (by decide)
    · have hinv := (h l).2 (a₁ := ⟨0, α₁⟩) (a₂ := ⟨0, α₂⟩) heq
      cases hinv; rfl

/-- `swapVarsSys` preserves genericity. -/
@[simp]
theorem sysIsGeneric_swapVarsSys {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) :
    SysIsGeneric (swapVarsSys sys) ↔ SysIsGeneric sys := by
  simp only [sysIsGeneric_def, evalA_eq_evalA1, swapVarsSys_apply, Function.comp_apply]
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hsum : ∀ σ : Equiv.Perm (Fin 2),
      ∑ l : Fin 2, evalA1 (sys l (![(1 : Fin 2), 0] (σ l))) (k (![(1 : Fin 2), 0] (σ l))) =
        ∑ l : Fin 2, evalA1 (sys l ((τ * σ) l)) (k ((τ * σ) l)) := fun σ ↦ by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hτ : ![(1 : Fin 2), 0] (σ l) = (τ * σ) l := by
      simp only [Equiv.Perm.mul_apply, τ]
      generalize σ l = x; fin_cases x <;> rfl
    rw [hτ]
  constructor
  · rintro ⟨h61, h62⟩
    refine ⟨fun σ₁ σ₂ heq ↦ ?_, fun l₁ l₂ hne j j₁ j₂ α β ↦ ?_⟩
    · dsimp only at heq
      have h61' := h61 (a₁ := τ * σ₁) (a₂ := τ * σ₂) (by
        dsimp only
        rw [hsum (τ * σ₁), hsum (τ * σ₂)]
        have hinv : τ * (τ * σ₁) = σ₁ ∧ τ * (τ * σ₂) = σ₂ := by
          simp [← mul_assoc, τ]
        rw [hinv.1, hinv.2]; exact heq)
      exact mul_left_cancel h61'
    · fin_cases j <;> fin_cases j₁ <;> fin_cases j₂
      · exact h62 hne 1 1 1 α β
      · exact h62 hne 1 1 0 α β
      · exact h62 hne 1 0 1 α β
      · exact h62 hne 1 0 0 α β
      · exact h62 hne 0 1 1 α β
      · exact h62 hne 0 1 0 α β
      · exact h62 hne 0 0 1 α β
      · exact h62 hne 0 0 0 α β
  · rintro ⟨h61, h62⟩
    refine ⟨fun σ₁ σ₂ heq ↦ ?_, fun l₁ l₂ hne j j₁ j₂ α β ↦ ?_⟩
    · dsimp only at heq
      rw [hsum σ₁, hsum σ₂] at heq
      exact mul_left_cancel (h61 heq)
    · exact h62 hne (![(1 : Fin 2), 0] j) (![(1 : Fin 2), 0] j₁) (![(1 : Fin 2), 0] j₂) α β

end InvariantsAndSymmetries

/-! ### Classification and uniqueness for $2 \times 2$ systems (Lemma 4.6) -/

section UniqueTwoByTwo

/-- Every minimal solution of a regular generic $2 \times 2$ system contains at least one low
exponent. -/
theorem minSol_twoByTwo_card_low_pos {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hreg : SysIsRegular sys) (hgen : SysIsGeneric sys)
    {S : Fin 2 → Set ℕ} (hS : S ∈ sysMinSolSet sys) :
    1 ≤ (lowFinset k S).card := by
  classical
  have hsg := sysIsStronglyGeneric_iff_sysIsGeneric_two.mpr hgen
  by_contra h0
  have hempty : lowFinset k S = ∅ := Finset.card_eq_zero.mp (by omega)
  have hnolow : ∀ l : Fin 2, ¬ ∃ x, activeLow sys S l x := fun l ⟨x, hxS, _⟩ ↦ by
    have : x ∈ lowFinset k S := mem_lowFinset_iff.mpr hxS
    rw [hempty] at this; exact Finset.notMem_empty x this
  obtain ⟨qu, ⟨hquk, hquS⟩, hqu_uniq⟩ := minSol_existsUnique_high_of_stronglyGeneric hreg hsg hS 0
  obtain ⟨qv, ⟨hqvk, hqvS⟩, hqv_uniq⟩ := minSol_existsUnique_high_of_stronglyGeneric hreg hsg hS 1
  have hact_eq : ∀ l : Fin 2, evalA (sys l) 0 qu = evalA (sys l) 1 qv := by
    intro l
    have hdeg := (minSol_highDeg_ge hreg hS l).2 (hnolow l)
    have hfull : Finset.univ.filter (activeHigh sys S l) = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa using hdeg))
    have h0act : activeHigh sys S l 0 := by
      have hm : (0 : Fin 2) ∈ Finset.univ.filter (activeHigh sys S l) := by rw [hfull]; simp
      exact (Finset.mem_filter.mp hm).2
    have h1act : activeHigh sys S l 1 := by
      have hm : (1 : Fin 2) ∈ Finset.univ.filter (activeHigh sys S l) := by rw [hfull]; simp
      exact (Finset.mem_filter.mp hm).2
    obtain ⟨q₀, hq₀k, hq₀S, hq₀ev⟩ := h0act
    obtain ⟨q₁, hq₁k, hq₁S, hq₁ev⟩ := h1act
    rw [hqu_uniq q₀ ⟨hq₀k, hq₀S⟩] at hq₀ev
    rw [hqv_uniq q₁ ⟨hq₁k, hq₁S⟩] at hq₁ev
    exact WithTop.coe_eq_coe.mp (hq₀ev.trans hq₁ev.symm)
  have he0 := hact_eq 0
  have he1 := hact_eq 1
  rw [evalA_eq_add_sub_of_ge (sys 0) 0 hquk, evalA_eq_add_sub_of_ge (sys 0) 1 hqvk] at he0
  rw [evalA_eq_add_sub_of_ge (sys 1) 0 hquk, evalA_eq_add_sub_of_ge (sys 1) 1 hqvk] at he1
  exact twoByTwoDet_ne_zero hgen (by rw [twoByTwoDet_def]; omega)

/-- Every minimal solution of a regular generic $2 \times 2$ system satisfies
$3 \le |S_0| + |S_1| \le 4$. -/
theorem minSol_twoByTwo_card_bounds {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hreg : SysIsRegular sys) (hgen : SysIsGeneric sys)
    {S : Fin 2 → Set ℕ} (hS : S ∈ sysMinSolSet sys) :
    3 ≤ (S 0).ncard + (S 1).ncard ∧ (S 0).ncard + (S 1).ncard ≤ 4 := by
  have hsg := sysIsStronglyGeneric_iff_sysIsGeneric_two.mpr hgen
  have hsum := minSol_sum_card_eq_card_low_add hreg hsg hS
  rw [Fin.sum_univ_two] at hsum
  have hle := minSol_card_low_le hreg hsg hS
  have hpos := minSol_twoByTwo_card_low_pos hreg hgen hS
  omega

/-- Minimal-solution configuration type $i)_{uv}$: low exponents are `(0, i)` and `(1, p)`. -/
def IsTypeUV {k : Fin 2 → ℕ} (_sys : TLDESystem 2 k) (S : Fin 2 → Set ℕ)
    (i : Fin (k 0)) (p : Fin (k 1)) : Prop :=
  lowPart k S = {⟨0, i⟩, ⟨1, p⟩}

/-- Definitional expansion of `IsTypeUV`. -/
theorem isTypeUV_def {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (S : Fin 2 → Set ℕ)
    (i : Fin (k 0)) (p : Fin (k 1)) :
    IsTypeUV sys S i p ↔ lowPart k S = {⟨0, i⟩, ⟨1, p⟩} := Iff.rfl

/-- Minimal-solution configuration type $i)_{uu}$ ($0 \le i \le i_0 < k_0$): when $i < i_0$, the
low exponents are `(0, i)` and `(0, i₀)`; when $i = i_0$, the sole low exponent `(0, i)` is
active in both equations (multiplicity $2$). -/
def IsTypeUU {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (S : Fin 2 → Set ℕ)
    (i i₀ : Fin (k 0)) : Prop :=
  i ≤ i₀ ∧
    if i < i₀ then lowPart k S = {⟨0, i⟩, ⟨0, i₀⟩}
    else lowPart k S = {⟨0, i⟩} ∧ i.1 ∈ activeSlice sys S 0 0 ∧ i.1 ∈ activeSlice sys S 1 0

/-- Definitional expansion of `IsTypeUU`. -/
theorem isTypeUU_def {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (S : Fin 2 → Set ℕ)
    (i i₀ : Fin (k 0)) :
    IsTypeUU sys S i i₀ ↔
      i ≤ i₀ ∧
        if i < i₀ then lowPart k S = {⟨0, i⟩, ⟨0, i₀⟩}
        else lowPart k S = {⟨0, i⟩} ∧
          i.1 ∈ activeSlice sys S 0 0 ∧ i.1 ∈ activeSlice sys S 1 0 :=
  Iff.rfl

/-- Minimal-solution configuration type $i)_{vv}$ ($0 \le p \le p_0 < k_1$): symmetric to
`IsTypeUU`. -/
def IsTypeVV {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (S : Fin 2 → Set ℕ)
    (p p₀ : Fin (k 1)) : Prop :=
  p ≤ p₀ ∧
    if p < p₀ then lowPart k S = {⟨1, p⟩, ⟨1, p₀⟩}
    else lowPart k S = {⟨1, p⟩} ∧ p.1 ∈ activeSlice sys S 0 1 ∧ p.1 ∈ activeSlice sys S 1 1

/-- Definitional expansion of `IsTypeVV`. -/
theorem isTypeVV_def {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (S : Fin 2 → Set ℕ)
    (p p₀ : Fin (k 1)) :
    IsTypeVV sys S p p₀ ↔
      p ≤ p₀ ∧
        if p < p₀ then lowPart k S = {⟨1, p⟩, ⟨1, p₀⟩}
        else lowPart k S = {⟨1, p⟩} ∧
          p.1 ∈ activeSlice sys S 0 1 ∧ p.1 ∈ activeSlice sys S 1 1 :=
  Iff.rfl

/-- Minimal-solution configuration type $i)_u$: sole low exponent `(0, i)`, active in exactly one
equation. -/
def IsTypeU {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (S : Fin 2 → Set ℕ) (i : Fin (k 0)) : Prop :=
  lowPart k S = {⟨0, i⟩} ∧ (i.1 ∈ activeSlice sys S 0 0 ↔ i.1 ∉ activeSlice sys S 1 0)

/-- Definitional expansion of `IsTypeU`. -/
theorem isTypeU_def {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (S : Fin 2 → Set ℕ) (i : Fin (k 0)) :
    IsTypeU sys S i ↔
      lowPart k S = {⟨0, i⟩} ∧ (i.1 ∈ activeSlice sys S 0 0 ↔ i.1 ∉ activeSlice sys S 1 0) :=
  Iff.rfl

/-- Minimal-solution configuration type $i)_v$: sole low exponent `(1, p)`, active in exactly one
equation. -/
def IsTypeV {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (S : Fin 2 → Set ℕ) (p : Fin (k 1)) : Prop :=
  lowPart k S = {⟨1, p⟩} ∧ (p.1 ∈ activeSlice sys S 0 1 ↔ p.1 ∉ activeSlice sys S 1 1)

/-- Definitional expansion of `IsTypeV`. -/
theorem isTypeV_def {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) (S : Fin 2 → Set ℕ) (p : Fin (k 1)) :
    IsTypeV sys S p ↔
      lowPart k S = {⟨1, p⟩} ∧ (p.1 ∈ activeSlice sys S 0 1 ↔ p.1 ∉ activeSlice sys S 1 1) :=
  Iff.rfl

/-- Lemma 4.6: every minimal solution of a regular generic $2 \times 2$ system has a
unique high exponent in each coordinate, belongs to one of the five configuration types, and is
uniquely determined (together with all four active slices) by its low exponents. -/
theorem minSol_twoByTwo_unique {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hreg : SysIsRegular sys) (hgen : SysIsGeneric sys)
    {S : Fin 2 → Set ℕ} (hS : S ∈ sysMinSolSet sys) :
    (∀ j : Fin 2, ∃! q : ℕ, k j ≤ q ∧ q ∈ S j) ∧
    ((∃ i p, IsTypeUV sys S i p) ∨
     (∃ i i₀, IsTypeUU sys S i i₀) ∨
     (∃ p p₀, IsTypeVV sys S p p₀) ∨
     (∃ i, IsTypeU sys S i) ∨
     (∃ p, IsTypeV sys S p)) ∧
    ∀ S' ∈ sysMinSolSet sys, lowPart k S = lowPart k S' →
      S = S' ∧ ∀ l j : Fin 2, activeSlice sys S l j = activeSlice sys S' l j := by
  have hsg := sysIsStronglyGeneric_iff_sysIsGeneric_two.mpr hgen
  obtain ⟨hhigh, -, huniq⟩ := minSol_unique_extended hreg hsg hS
  refine ⟨hhigh, ?_, huniq⟩
  have hpos := minSol_twoByTwo_card_low_pos hreg hgen hS
  have hle := minSol_card_low_le hreg hsg hS
  have hcard : (lowFinset k S).card = 1 ∨ (lowFinset k S).card = 2 := by omega
  rcases hcard with h1 | h2
  · obtain ⟨⟨j, α⟩, hF⟩ := Finset.card_eq_one.mp h1
    have hlow : lowPart k S = {⟨j, α⟩} := by
      rw [← coe_lowFinset, hF, Finset.coe_singleton]
    have hmem : (⟨j, α⟩ : Σ j : Fin 2, Fin (k j)) ∈ lowFinset k S := by rw [hF]; simp
    obtain ⟨l₀, hl₀⟩ := minSol_forall_low_exists_activeLow hreg hsg hS ⟨j, α⟩ hmem
    fin_cases j
    · by_cases hboth : α.1 ∈ activeSlice sys S 0 0 ∧ α.1 ∈ activeSlice sys S 1 0
      · exact Or.inr (Or.inl ⟨α, α, le_rfl, by simp [hlow, hboth]⟩)
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨α, hlow, ?_⟩)))
        have hor : α.1 ∈ activeSlice sys S 0 0 ∨ α.1 ∈ activeSlice sys S 1 0 := by
          fin_cases l₀; exacts [Or.inl hl₀, Or.inr hl₀]
        tauto
    · by_cases hboth : α.1 ∈ activeSlice sys S 0 1 ∧ α.1 ∈ activeSlice sys S 1 1
      · exact Or.inr (Or.inr (Or.inl ⟨α, α, le_rfl, by simp [hlow, hboth]⟩))
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨α, hlow, ?_⟩)))
        have hor : α.1 ∈ activeSlice sys S 0 1 ∨ α.1 ∈ activeSlice sys S 1 1 := by
          fin_cases l₀; exacts [Or.inl hl₀, Or.inr hl₀]
        tauto
  · obtain ⟨⟨j₁, α₁⟩, ⟨j₂, α₂⟩, hne, hF⟩ := Finset.card_eq_two.mp h2
    have hlow : lowPart k S = {⟨j₁, α₁⟩, ⟨j₂, α₂⟩} := by
      rw [← coe_lowFinset, hF, Finset.coe_pair]
    fin_cases j₁ <;> fin_cases j₂
    · have hαne : α₁ ≠ α₂ := fun h ↦ hne (by rw [h])
      rcases lt_or_gt_of_ne hαne with hlt | hgt
      · exact Or.inr (Or.inl ⟨α₁, α₂, hlt.le, by simp [hlt, hlow]⟩)
      · exact Or.inr (Or.inl ⟨α₂, α₁, hgt.le, by simp [hgt, hlow, Set.pair_comm]⟩)
    · exact Or.inl ⟨α₁, α₂, hlow⟩
    · exact Or.inl ⟨α₂, α₁, by rw [isTypeUV_def, hlow, Set.pair_comm]; rfl⟩
    · have hαne : α₁ ≠ α₂ := fun h ↦ hne (by rw [h])
      rcases lt_or_gt_of_ne hαne with hlt | hgt
      · exact Or.inr (Or.inr (Or.inl ⟨α₁, α₂, hlt.le, by simp [hlt, hlow]⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨α₂, α₁, hgt.le, by simp [hgt, hlow, Set.pair_comm]⟩))

end UniqueTwoByTwo

/-! ### Sign and active-slice rigidity (Lemma 4.7) -/

section Rigidity

private lemma evalA_le_of_activeSlice {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    {S : Fin 2 → Set ℕ} {l j₁ j₂ : Fin 2} {α₁ α₂ : ℕ}
    (h1 : α₁ ∈ activeSlice sys S l j₁) (h2 : α₂ ∈ S j₂) :
    evalA (sys l) j₁ α₁ ≤ evalA (sys l) j₂ α₂ := by
  have hle : ((evalA (sys l) j₁ α₁ : ℤ) : WithTop ℤ) ≤ ((evalA (sys l) j₂ α₂ : ℤ) : WithTop ℤ) :=
    h1.2.trans_le (tropEval_le_evalA_of_mem h2)
  exact WithTop.coe_le_coe.mp hle

private lemma evalA_eq_of_activeSlice {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    {S : Fin 2 → Set ℕ} {l j₁ j₂ : Fin 2} {α₁ α₂ : ℕ}
    (h1 : α₁ ∈ activeSlice sys S l j₁) (h2 : α₂ ∈ activeSlice sys S l j₂) :
    evalA (sys l) j₁ α₁ = evalA (sys l) j₂ α₂ :=
  WithTop.coe_eq_coe.mp (h1.2.trans h2.2.symm)

private lemma mem_activeSlice_of_evalA_le {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    {S : Fin 2 → Set ℕ} {l j₁ j₂ : Fin 2} {α₁ α₂ : ℕ}
    (h1 : α₁ ∈ activeSlice sys S l j₁) (h2 : α₂ ∈ S j₂)
    (hle : evalA (sys l) j₂ α₂ ≤ evalA (sys l) j₁ α₁) :
    α₂ ∈ activeSlice sys S l j₂ := by
  refine ⟨h2, le_antisymm ?_ (tropEval_le_evalA_of_mem h2)⟩
  rw [← h1.2]
  exact WithTop.coe_le_coe.mpr hle

private lemma high_not_both_active_eqs {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hgen : SysIsGeneric sys) {S : Fin 2 → Set ℕ} {qu qv : ℕ}
    (hquk : k 0 ≤ qu) (hqvk : k 1 ≤ qv)
    (h0u : qu ∈ activeSlice sys S 0 0) (h0v : qv ∈ activeSlice sys S 0 1)
    (h1u : qu ∈ activeSlice sys S 1 0) (h1v : qv ∈ activeSlice sys S 1 1) : False := by
  have he0 := evalA_eq_of_activeSlice h0u h0v
  have he1 := evalA_eq_of_activeSlice h1u h1v
  rw [evalA_eq_add_sub_of_ge (sys 0) 0 hquk, evalA_eq_add_sub_of_ge (sys 0) 1 hqvk] at he0
  rw [evalA_eq_add_sub_of_ge (sys 1) 0 hquk, evalA_eq_add_sub_of_ge (sys 1) 1 hqvk] at he1
  exact twoByTwoDet_ne_zero hgen (by rw [twoByTwoDet_def]; omega)

private lemma high_not_active_both_of_activeLow {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hgen : SysIsGeneric sys) {S : Fin 2 → Set ℕ} {j : Fin 2} {q : ℕ} (hqk : k j ≤ q)
    {x₀ x₁ : Σ j : Fin 2, Fin (k j)}
    (hx₀ : x₀.2.1 ∈ activeSlice sys S 0 x₀.1) (hx₁ : x₁.2.1 ∈ activeSlice sys S 1 x₁.1)
    (hq0 : q ∈ activeSlice sys S 0 j) (hq1 : q ∈ activeSlice sys S 1 j) : False := by
  have he0 := evalA_eq_of_activeSlice hq0 hx₀
  have he1 := evalA_eq_of_activeSlice hq1 hx₁
  rw [evalA_eq_add_sub_of_ge (sys 0) j hqk] at he0
  rw [evalA_eq_add_sub_of_ge (sys 1) j hqk] at he1
  have h62 := (sysIsGeneric_def.mp hgen).2 (show (0 : Fin 2) ≠ 1 by decide) j x₀.1 x₁.1 x₀.2 x₁.2
  omega

private lemma typeU_coords {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hreg : SysIsRegular sys) (hgen : SysIsGeneric sys)
    {S : Fin 2 → Set ℕ} (hS : S ∈ sysMinSolSet sys) {i : Fin (k 0)} (hU : IsTypeU sys S i)
    {qu qv : ℕ} (hqu : k 0 ≤ qu ∧ qu ∈ S 0) (hqv : k 1 ≤ qv ∧ qv ∈ S 1) :
    S 0 = {i.1, qu} ∧ S 1 = {qv} := by
  have hsg := sysIsStronglyGeneric_iff_sysIsGeneric_two.mpr hgen
  obtain ⟨_, -, hqu_uniq⟩ := minSol_existsUnique_high_of_stronglyGeneric hreg hsg hS 0
  obtain ⟨_, -, hqv_uniq⟩ := minSol_existsUnique_high_of_stronglyGeneric hreg hsg hS 1
  have hlow := (isTypeU_def sys S i).mp hU |>.1
  have hqu_eq : ∀ q, k 0 ≤ q ∧ q ∈ S 0 → q = qu := fun q hq ↦
    (hqu_uniq q hq).trans (hqu_uniq qu hqu).symm
  have hqv_eq : ∀ q, k 1 ≤ q ∧ q ∈ S 1 → q = qv := fun q hq ↦
    (hqv_uniq q hq).trans (hqv_uniq qv hqv).symm
  constructor
  · ext α
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hα
      by_cases hαk : k 0 ≤ α
      · exact Or.inr (hqu_eq α ⟨hαk, hα⟩)
      · have hm : (⟨0, ⟨α, lt_of_not_ge hαk⟩⟩ : Σ j : Fin 2, Fin (k j)) ∈ lowPart k S := hα
        rw [hlow, Set.mem_singleton_iff] at hm
        exact Or.inl (congr_arg (fun x : Σ j : Fin 2, Fin (k j) ↦ x.2.1) hm)
    · rintro (rfl | rfl)
      · have hm : (⟨0, i⟩ : Σ j : Fin 2, Fin (k j)) ∈ lowPart k S := by rw [hlow]; rfl
        exact hm
      · exact hqu.2
  · ext α
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hα
      by_cases hαk : k 1 ≤ α
      · exact hqv_eq α ⟨hαk, hα⟩
      · have hm : (⟨1, ⟨α, lt_of_not_ge hαk⟩⟩ : Σ j : Fin 2, Fin (k j)) ∈ lowPart k S := hα
        rw [hlow, Set.mem_singleton_iff] at hm
        exact absurd (show (1 : Fin 2) = 0 from congr_arg Sigma.fst hm) (by decide)
    · rintro rfl; exact hqv.2

/-- Active-slice exhaustion for type $i)_u$: every minimal solution of type `IsTypeU sys S i` with
high exponents `qu, qv` falls into exactly one of the four active-slice configurations
Eqs. (42)–(45). -/
private lemma typeU_activeSlice_cases {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hreg : SysIsRegular sys) (hgen : SysIsGeneric sys)
    {S : Fin 2 → Set ℕ} (hS : S ∈ sysMinSolSet sys) {i : Fin (k 0)} (hU : IsTypeU sys S i)
    {qu qv : ℕ} (hqu : k 0 ≤ qu ∧ qu ∈ S 0) (hqv : k 1 ≤ qv ∧ qv ∈ S 1) :
    (activeSlice sys S 0 0 = {i.1} ∧ activeSlice sys S 0 1 = {qv} ∧
      activeSlice sys S 1 0 = {qu} ∧ activeSlice sys S 1 1 = {qv}) ∨
    (activeSlice sys S 0 0 = {i.1, qu} ∧ activeSlice sys S 0 1 = ∅ ∧
      activeSlice sys S 1 0 = {qu} ∧ activeSlice sys S 1 1 = {qv}) ∨
    (activeSlice sys S 0 0 = {qu} ∧ activeSlice sys S 0 1 = {qv} ∧
      activeSlice sys S 1 0 = {i.1} ∧ activeSlice sys S 1 1 = {qv}) ∨
    (activeSlice sys S 0 0 = {qu} ∧ activeSlice sys S 0 1 = {qv} ∧
      activeSlice sys S 1 0 = {i.1, qu} ∧ activeSlice sys S 1 1 = ∅) := by
  obtain ⟨hS0, hS1⟩ := typeU_coords hreg hgen hS hU hqu hqv
  have hi_ne_qu : i.1 ≠ qu := by omega
  have hxor := (isTypeU_def sys S i).mp hU |>.2
  have hact_other : ∀ l : Fin 2, i.1 ∉ activeSlice sys S l 0 →
      activeSlice sys S l 0 = {qu} ∧ activeSlice sys S l 1 = {qv} := fun l hni ↦ by
    obtain ⟨j₁, j₂, α₁, α₂, hne, h1, h2⟩ := minSol_exists_two_active_monomials hreg hS l
    have hmem_pair : ∀ j α, α ∈ activeSlice sys S l j → (j, α) = (0, qu) ∨ (j, α) = (1, qv) := by
      intro j α hα
      rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
      · have hα0 : α ∈ S 0 := hα.1
        rw [hS0, Set.mem_insert_iff, Set.mem_singleton_iff] at hα0
        rcases hα0 with rfl | rfl
        · exact (hni hα).elim
        · exact Or.inl rfl
      · have hα1 : α ∈ S 1 := hα.1
        rw [hS1, Set.mem_singleton_iff] at hα1
        exact Or.inr (by rw [hα1])
    have hqu_act : qu ∈ activeSlice sys S l 0 := by
      rcases hmem_pair j₁ α₁ h1 with h1' | h1' <;> rcases hmem_pair j₂ α₂ h2 with h2' | h2'
      · cases h1'; exact h1
      · cases h1'; exact h1
      · cases h2'; exact h2
      · exact (hne (h1'.trans h2'.symm)).elim
    have hqv_act : qv ∈ activeSlice sys S l 1 := by
      rcases hmem_pair j₁ α₁ h1 with h1' | h1' <;> rcases hmem_pair j₂ α₂ h2 with h2' | h2'
      · exact (hne (h1'.trans h2'.symm)).elim
      · cases h2'; exact h2
      · cases h1'; exact h1
      · cases h1'; exact h1
    refine ⟨Set.ext fun α ↦ ⟨fun hα ↦ ?_, fun hα ↦ by rwa [Set.mem_singleton_iff.mp hα]⟩,
      Set.ext fun α ↦ ⟨fun hα ↦ ?_, fun hα ↦ by rwa [Set.mem_singleton_iff.mp hα]⟩⟩
    · rcases hmem_pair 0 α hα with h | h
      · exact (Prod.mk.inj h).2
      · exact absurd (Prod.mk.inj h).1 (by decide)
    · rcases hmem_pair 1 α hα with h | h
      · exact absurd (Prod.mk.inj h).1 (by decide)
      · exact (Prod.mk.inj h).2
  have hact_here : ∀ l : Fin 2, i.1 ∈ activeSlice sys S l 0 →
      qu ∈ activeSlice sys S (![(1 : Fin 2), 0] l) 0 →
      qv ∈ activeSlice sys S (![(1 : Fin 2), 0] l) 1 →
      (activeSlice sys S l 0 = {i.1} ∧ activeSlice sys S l 1 = {qv}) ∨
      (activeSlice sys S l 0 = {i.1, qu} ∧ activeSlice sys S l 1 = ∅) := fun l hi hqu' hqv' ↦ by
    have hnotboth : ¬ (qu ∈ activeSlice sys S l 0 ∧ qv ∈ activeSlice sys S l 1) := by
      rintro ⟨hqu_l, hqv_l⟩
      fin_cases l
      · exact high_not_both_active_eqs hgen hqu.1 hqv.1 hqu_l hqv_l hqu' hqv'
      · exact high_not_both_active_eqs hgen hqu.1 hqv.1 hqu' hqv' hqu_l hqv_l
    obtain ⟨j₁, j₂, α₁, α₂, hne, h1, h2⟩ := minSol_exists_two_active_monomials hreg hS l
    have hor : qu ∈ activeSlice sys S l 0 ∨ qv ∈ activeSlice sys S l 1 := by
      have hcase : ∀ j α, α ∈ activeSlice sys S l j →
          (j, α) = (0, i.1) ∨ qu ∈ activeSlice sys S l 0 ∨ qv ∈ activeSlice sys S l 1 := by
        intro j α hα
        fin_cases j
        · have hα0 : α ∈ S 0 := hα.1
          rw [hS0, Set.mem_insert_iff, Set.mem_singleton_iff] at hα0
          rcases hα0 with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hα)
        · have hα1 : α ∈ S 1 := hα.1
          rw [hS1, Set.mem_singleton_iff] at hα1
          subst hα1; exact Or.inr (Or.inr hα)
      rcases hcase j₁ α₁ h1 with h1' | h1' | h1'
      · rcases hcase j₂ α₂ h2 with h2' | h2' | h2'
        · exact (hne (h1'.trans h2'.symm)).elim
        · exact Or.inl h2'
        · exact Or.inr h2'
      · exact Or.inl h1'
      · exact Or.inr h1'
    rcases hor with hqu_l | hqv_l
    · have hnqv : qv ∉ activeSlice sys S l 1 := fun hqv_l ↦ hnotboth ⟨hqu_l, hqv_l⟩
      refine Or.inr ⟨Set.ext fun α ↦ ⟨fun hα ↦ ?_, fun hα ↦ ?_⟩,
        Set.eq_empty_iff_forall_notMem.mpr fun α hα ↦ ?_⟩
      · have hα0 : α ∈ S 0 := hα.1; rwa [hS0] at hα0
      · rcases hα with rfl | rfl; exacts [hi, hqu_l]
      · have hα1 : α ∈ S 1 := hα.1; rw [hS1, Set.mem_singleton_iff] at hα1; subst hα1; exact hnqv hα
    · have hnqu : qu ∉ activeSlice sys S l 0 := fun hqu_l ↦ hnotboth ⟨hqu_l, hqv_l⟩
      refine Or.inl ⟨Set.ext fun α ↦ ⟨fun hα ↦ ?_, fun hα ↦ by rwa [Set.mem_singleton_iff.mp hα]⟩,
        Set.ext fun α ↦ ⟨fun hα ↦ ?_, fun hα ↦ by rwa [Set.mem_singleton_iff.mp hα]⟩⟩
      · have hα0 : α ∈ S 0 := hα.1
        rw [hS0, Set.mem_insert_iff, Set.mem_singleton_iff] at hα0
        rcases hα0 with rfl | rfl
        · rfl
        · exact (hnqu hα).elim
      · have hα1 : α ∈ S 1 := hα.1; rwa [hS1] at hα1
  by_cases hi0 : i.1 ∈ activeSlice sys S 0 0
  · have hni1 : i.1 ∉ activeSlice sys S 1 0 := hxor.mp hi0
    obtain ⟨h10, h11⟩ := hact_other 1 hni1
    rcases hact_here 0 hi0 (by change qu ∈ activeSlice sys S 1 0; rw [h10]; rfl)
        (by change qv ∈ activeSlice sys S 1 1; rw [h11]; rfl) with ⟨h00, h01⟩ | ⟨h00, h01⟩
    · exact Or.inl ⟨h00, h01, h10, h11⟩
    · exact Or.inr (Or.inl ⟨h00, h01, h10, h11⟩)
  · have hi1 : i.1 ∈ activeSlice sys S 1 0 := by
      by_contra hni1; exact hi0 (hxor.mpr hni1)
    obtain ⟨h00, h01⟩ := hact_other 0 hi0
    rcases hact_here 1 hi1 (by change qu ∈ activeSlice sys S 0 0; rw [h00]; rfl)
        (by change qv ∈ activeSlice sys S 0 1; rw [h01]; rfl) with ⟨h10, h11⟩ | ⟨h10, h11⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h00, h01, h10, h11⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h00, h01, h10, h11⟩))

/-- Lemma 4.7 (Part 1): sign inequalities Eqs. (42)–(45) for a minimal
solution `S` of type $i)_u$ with high exponents `qu ≥ k 0` and `qv ≥ k 1`. -/
theorem rigidity_typeU {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hreg : SysIsRegular sys) (hgen : SysIsGeneric sys)
    {S : Fin 2 → Set ℕ} (hS : S ∈ sysMinSolSet sys) {i : Fin (k 0)} (hU : IsTypeU sys S i)
    {qu qv : ℕ} (hqu : k 0 ≤ qu ∧ qu ∈ S 0) (hqv : k 1 ≤ qv ∧ qv ∈ S 1) :
    (activeSlice sys S 0 0 = {i.1} ∧ activeSlice sys S 0 1 = {qv} ∧
      activeSlice sys S 1 0 = {qu} ∧ activeSlice sys S 1 1 = {qv} →
      0 ≤ twoByTwoDet sys ∧ 0 ≤ twoByTwoParamU sys i) ∧
    (activeSlice sys S 0 0 = {i.1, qu} ∧ activeSlice sys S 0 1 = ∅ ∧
      activeSlice sys S 1 0 = {qu} ∧ activeSlice sys S 1 1 = {qv} →
      twoByTwoDet sys ≤ 0 ∧ 0 ≤ twoByTwoParamU sys i + twoByTwoDet sys) ∧
    (activeSlice sys S 0 0 = {qu} ∧ activeSlice sys S 0 1 = {qv} ∧
      activeSlice sys S 1 0 = {i.1} ∧ activeSlice sys S 1 1 = {qv} →
      twoByTwoDet sys ≤ 0 ∧ twoByTwoParamU sys i ≤ 0) ∧
    (activeSlice sys S 0 0 = {qu} ∧ activeSlice sys S 0 1 = {qv} ∧
      activeSlice sys S 1 0 = {i.1, qu} ∧ activeSlice sys S 1 1 = ∅ →
      0 ≤ twoByTwoDet sys ∧ twoByTwoParamU sys i + twoByTwoDet sys ≤ 0) := by
  obtain ⟨hS0, _⟩ := typeU_coords hreg hgen hS hU hqu hqv
  have hiS : i.1 ∈ S 0 := by rw [hS0]; exact Set.mem_insert _ _
  have hs0u := evalA_eq_add_sub_of_ge (sys 0) 0 hqu.1
  have hs1u := evalA_eq_add_sub_of_ge (sys 1) 0 hqu.1
  have hs0v := evalA_eq_add_sub_of_ge (sys 0) 1 hqv.1
  have hs1v := evalA_eq_add_sub_of_ge (sys 1) 1 hqv.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h00, h01, h10, h11⟩
    have hi0 : i.1 ∈ activeSlice sys S 0 0 := by rw [h00]; rfl
    have hqv0 : qv ∈ activeSlice sys S 0 1 := by rw [h01]; rfl
    have hqu1 : qu ∈ activeSlice sys S 1 0 := by rw [h10]; rfl
    have hqv1 : qv ∈ activeSlice sys S 1 1 := by rw [h11]; rfl
    have he0 := evalA_eq_of_activeSlice hi0 hqv0
    have hle0 := evalA_le_of_activeSlice hqv0 hqu.2
    have he1 := evalA_eq_of_activeSlice hqu1 hqv1
    have hle1 := evalA_le_of_activeSlice hqv1 hiS
    rw [twoByTwoDet_def, twoByTwoParamU_def]; omega
  · rintro ⟨h00, _, h10, h11⟩
    have hi0 : i.1 ∈ activeSlice sys S 0 0 := by rw [h00]; exact Set.mem_insert _ _
    have hqu0 : qu ∈ activeSlice sys S 0 0 := by rw [h00]; exact Set.mem_insert_of_mem _ rfl
    have hqu1 : qu ∈ activeSlice sys S 1 0 := by rw [h10]; rfl
    have hqv1 : qv ∈ activeSlice sys S 1 1 := by rw [h11]; rfl
    have he0 := evalA_eq_of_activeSlice hi0 hqu0
    have hle0 := evalA_le_of_activeSlice hqu0 hqv.2
    have he1 := evalA_eq_of_activeSlice hqu1 hqv1
    have hle1 := evalA_le_of_activeSlice hqu1 hiS
    rw [twoByTwoDet_def, twoByTwoParamU_def]; omega
  · rintro ⟨h00, h01, h10, h11⟩
    have hqu0 : qu ∈ activeSlice sys S 0 0 := by rw [h00]; rfl
    have hqv0 : qv ∈ activeSlice sys S 0 1 := by rw [h01]; rfl
    have hi1 : i.1 ∈ activeSlice sys S 1 0 := by rw [h10]; rfl
    have hqv1 : qv ∈ activeSlice sys S 1 1 := by rw [h11]; rfl
    have he0 := evalA_eq_of_activeSlice hqu0 hqv0
    have hle0 := evalA_le_of_activeSlice hqv0 hiS
    have he1 := evalA_eq_of_activeSlice hi1 hqv1
    have hle1 := evalA_le_of_activeSlice hqv1 hqu.2
    rw [twoByTwoDet_def, twoByTwoParamU_def]; omega
  · rintro ⟨h00, h01, h10, _⟩
    have hqu0 : qu ∈ activeSlice sys S 0 0 := by rw [h00]; rfl
    have hqv0 : qv ∈ activeSlice sys S 0 1 := by rw [h01]; rfl
    have hi1 : i.1 ∈ activeSlice sys S 1 0 := by rw [h10]; exact Set.mem_insert _ _
    have hqu1 : qu ∈ activeSlice sys S 1 0 := by rw [h10]; exact Set.mem_insert_of_mem _ rfl
    have he0 := evalA_eq_of_activeSlice hqu0 hqv0
    have hle0 := evalA_le_of_activeSlice hqu0 hiS
    have he1 := evalA_eq_of_activeSlice hi1 hqu1
    have hle1 := evalA_le_of_activeSlice hqu1 hqv.2
    rw [twoByTwoDet_def, twoByTwoParamU_def]; omega

/-- For any minimal solution `S'` of type $i)_{uv}$ or $i)_{uu}$ containing `(0, i)`, every
equation has an active low monomial and a unique active high variable, with the two equations
using opposite high variables. -/
private lemma typeUV_or_UU_active_structure {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hreg : SysIsRegular sys) (hgen : SysIsGeneric sys)
    {S' : Fin 2 → Set ℕ} (hS' : S' ∈ sysMinSolSet sys) {i : Fin (k 0)}
    (htype : (∃ p, IsTypeUV sys S' i p) ∨ (∃ i₀, IsTypeUU sys S' i i₀ ∨ IsTypeUU sys S' i₀ i))
    {qu qv : ℕ} (hqu : k 0 ≤ qu ∧ qu ∈ S' 0) (hqv : k 1 ≤ qv ∧ qv ∈ S' 1) :
    i.1 ∈ S' 0 ∧
    (∀ l : Fin 2, ∃ x, activeLow sys S' l x) ∧
    ((qu ∈ activeSlice sys S' 0 0 ∧ qv ∉ activeSlice sys S' 0 1 ∧
      qu ∉ activeSlice sys S' 1 0 ∧ qv ∈ activeSlice sys S' 1 1) ∨
     (qv ∈ activeSlice sys S' 0 1 ∧ qu ∉ activeSlice sys S' 0 0 ∧
      qv ∉ activeSlice sys S' 1 1 ∧ qu ∈ activeSlice sys S' 1 0)) := by
  have hsg := sysIsStronglyGeneric_iff_sysIsGeneric_two.mpr hgen
  have hi_mem : i.1 ∈ S' 0 := by
    rcases htype with ⟨p, h⟩ | ⟨i₀, h | h⟩
    · have hm : (⟨0, i⟩ : Σ j : Fin 2, Fin (k j)) ∈ lowPart k S' := by
        rw [(isTypeUV_def sys S' i p).mp h]; exact Set.mem_insert _ _
      exact hm
    · obtain ⟨hle, hbody⟩ := (isTypeUU_def sys S' i i₀).mp h
      by_cases hlt : i < i₀
      · simp only [hlt, ite_true] at hbody
        have hm : (⟨0, i⟩ : Σ j : Fin 2, Fin (k j)) ∈ lowPart k S' := by
          rw [hbody]; exact Set.mem_insert _ _
        exact hm
      · simp only [hlt, ite_false] at hbody
        have hm : (⟨0, i⟩ : Σ j : Fin 2, Fin (k j)) ∈ lowPart k S' := by
          rw [hbody.1]; rfl
        exact hm
    · obtain ⟨hle, hbody⟩ := (isTypeUU_def sys S' i₀ i).mp h
      by_cases hlt : i₀ < i
      · simp only [hlt, ite_true] at hbody
        have hm : (⟨0, i⟩ : Σ j : Fin 2, Fin (k j)) ∈ lowPart k S' := by
          rw [hbody]; exact Set.mem_insert_of_mem _ rfl
        exact hm
      · have heq : i₀ = i := le_antisymm hle (le_of_not_gt hlt)
        subst heq
        simp only [lt_irrefl, ite_false] at hbody
        have hm : (⟨0, i₀⟩ : Σ j : Fin 2, Fin (k j)) ∈ lowPart k S' := by
          rw [hbody.1]; rfl
        exact hm
  have hlow_each : ∀ l : Fin 2, ∃ x, activeLow sys S' l x := by
    have hcard2_imp : (lowFinset k S').card = 2 → ∀ l : Fin 2, ∃ x, activeLow sys S' l x := by
      intro hcard2 l
      obtain ⟨f, hf⟩ := minSol_forall_eq_activeLow_of_card_low_eq hreg hsg hS' hcard2
      exact ⟨(f l).1, (hf l).1⟩
    rcases htype with ⟨p, h⟩ | ⟨i₀, h | h⟩
    · apply hcard2_imp
      have hF : lowFinset k S' = {⟨0, i⟩, ⟨1, p⟩} := by
        rw [← Finset.coe_inj, coe_lowFinset, Finset.coe_pair]
        exact (isTypeUV_def sys S' i p).mp h
      rw [hF, Finset.card_pair]
      intro heq; exact absurd (show (0 : Fin 2) = 1 from congr_arg Sigma.fst heq) (by decide)
    · obtain ⟨hle, hbody⟩ := (isTypeUU_def sys S' i i₀).mp h
      by_cases hlt : i < i₀
      · simp only [hlt, ite_true] at hbody
        apply hcard2_imp
        have hF : lowFinset k S' = {⟨0, i⟩, ⟨0, i₀⟩} := by
          rw [← Finset.coe_inj, coe_lowFinset, Finset.coe_pair]; exact hbody
        rw [hF, Finset.card_pair]
        intro heq
        have : i = i₀ := eq_of_heq (Sigma.mk.inj heq).2
        exact hlt.ne this
      · simp only [hlt, ite_false] at hbody
        intro l; fin_cases l
        · exact ⟨⟨0, i⟩, hbody.2.1.1, hbody.2.1.2⟩
        · exact ⟨⟨0, i⟩, hbody.2.2.1, hbody.2.2.2⟩
    · obtain ⟨hle, hbody⟩ := (isTypeUU_def sys S' i₀ i).mp h
      by_cases hlt : i₀ < i
      · simp only [hlt, ite_true] at hbody
        apply hcard2_imp
        have hF : lowFinset k S' = {⟨0, i₀⟩, ⟨0, i⟩} := by
          rw [← Finset.coe_inj, coe_lowFinset, Finset.coe_pair]; exact hbody
        rw [hF, Finset.card_pair]
        intro heq
        have : i₀ = i := eq_of_heq (Sigma.mk.inj heq).2
        exact hlt.ne this
      · simp only [hlt, ite_false] at hbody
        intro l; fin_cases l
        · exact ⟨⟨0, i₀⟩, hbody.2.1.1, hbody.2.1.2⟩
        · exact ⟨⟨0, i₀⟩, hbody.2.2.1, hbody.2.2.2⟩
  obtain ⟨x₀, hx₀⟩ := hlow_each 0
  obtain ⟨x₁, hx₁⟩ := hlow_each 1
  have hnu : ¬ (qu ∈ activeSlice sys S' 0 0 ∧ qu ∈ activeSlice sys S' 1 0) :=
    fun ⟨h0, h1⟩ ↦ high_not_active_both_of_activeLow hgen hqu.1 hx₀ hx₁ h0 h1
  have hnv : ¬ (qv ∈ activeSlice sys S' 0 1 ∧ qv ∈ activeSlice sys S' 1 1) :=
    fun ⟨h0, h1⟩ ↦ high_not_active_both_of_activeLow hgen hqv.1 hx₀ hx₁ h0 h1
  have hor_high : ∀ l : Fin 2, qu ∈ activeSlice sys S' l 0 ∨ qv ∈ activeSlice sys S' l 1 := by
    classical
    intro l
    obtain ⟨j, hj⟩ := Finset.card_pos.mp
      (lt_of_lt_of_le Nat.zero_lt_one (minSol_highDeg_ge hreg hS' l).1)
    obtain ⟨q, hqk, hqS', hqev⟩ := (Finset.mem_filter.mp hj).2
    fin_cases j
    · have hqeq : q = qu := minSol_highPartSet_subsingleton hS' 0 ⟨hqS', hqk⟩ ⟨hqu.2, hqu.1⟩
      subst hqeq; exact Or.inl ⟨hqS', hqev⟩
    · have hqeq : q = qv := minSol_highPartSet_subsingleton hS' 1 ⟨hqS', hqk⟩ ⟨hqv.2, hqv.1⟩
      subst hqeq; exact Or.inr ⟨hqS', hqev⟩
  refine ⟨hi_mem, hlow_each, ?_⟩
  rcases hor_high 0 with hu0 | hv0 <;> rcases hor_high 1 with hu1 | hv1
  · exact (hnu ⟨hu0, hu1⟩).elim
  · exact Or.inl ⟨hu0, fun hv0 ↦ hnv ⟨hv0, hv1⟩, fun hu1 ↦ hnu ⟨hu0, hu1⟩, hv1⟩
  · exact Or.inr ⟨hv0, fun hu0 ↦ hnu ⟨hu0, hu1⟩, fun hv1 ↦ hnv ⟨hv0, hv1⟩, hu1⟩
  · exact (hnv ⟨hv0, hv1⟩).elim

/-- Exact sign implications when `i` is active in equation `l` of a minimal solution `S'` of type
$i)_{uv}$ or $i)_{uu}$. -/
private lemma typeUV_or_UU_active_signs {k : Fin 2 → ℕ} (sys : TLDESystem 2 k)
    {S' : Fin 2 → Set ℕ} {i : Fin (k 0)} {qu qv : ℕ}
    (hqu : k 0 ≤ qu ∧ qu ∈ S' 0) (hqv : k 1 ≤ qv ∧ qv ∈ S' 1) (hiS : i.1 ∈ S' 0) :
    (i.1 ∈ activeSlice sys S' 0 0 → qv ∈ activeSlice sys S' 0 1 → qu ∈ activeSlice sys S' 1 0 →
      0 ≤ twoByTwoDet sys ∧ 0 ≤ twoByTwoParamU sys i + twoByTwoDet sys) ∧
    (i.1 ∈ activeSlice sys S' 0 0 → qu ∈ activeSlice sys S' 0 0 → qv ∈ activeSlice sys S' 1 1 →
      twoByTwoDet sys ≤ 0 ∧ 0 ≤ twoByTwoParamU sys i) ∧
    (i.1 ∈ activeSlice sys S' 1 0 → qv ∈ activeSlice sys S' 1 1 → qu ∈ activeSlice sys S' 0 0 →
      twoByTwoDet sys ≤ 0 ∧ twoByTwoParamU sys i + twoByTwoDet sys ≤ 0) ∧
    (i.1 ∈ activeSlice sys S' 1 0 → qu ∈ activeSlice sys S' 1 0 → qv ∈ activeSlice sys S' 0 1 →
      0 ≤ twoByTwoDet sys ∧ twoByTwoParamU sys i ≤ 0) := by
  have hs0u := evalA_eq_add_sub_of_ge (sys 0) 0 hqu.1
  have hs1u := evalA_eq_add_sub_of_ge (sys 1) 0 hqu.1
  have hs0v := evalA_eq_add_sub_of_ge (sys 0) 1 hqv.1
  have hs1v := evalA_eq_add_sub_of_ge (sys 1) 1 hqv.1
  refine ⟨fun hi0 hqv0 hqu1 ↦ ?_, fun hi0 hqu0 hqv1 ↦ ?_, fun hi1 hqv1 hqu0 ↦ ?_,
    fun hi1 hqu1 hqv0 ↦ ?_⟩
  · have h1 := evalA_le_of_activeSlice hqv0 hqu.2
    have h2 := evalA_le_of_activeSlice hqu1 hqv.2
    have h3 := evalA_le_of_activeSlice hi0 hqu.2
    have h4 := evalA_le_of_activeSlice hqu1 hiS
    rw [twoByTwoDet_def, twoByTwoParamU_def]; omega
  · have h1 := evalA_le_of_activeSlice hqu0 hqv.2
    have h2 := evalA_le_of_activeSlice hqv1 hqu.2
    have h3 := evalA_le_of_activeSlice hi0 hqv.2
    have h4 := evalA_le_of_activeSlice hqv1 hiS
    rw [twoByTwoDet_def, twoByTwoParamU_def]; omega
  · have h1 := evalA_le_of_activeSlice hqu0 hqv.2
    have h2 := evalA_le_of_activeSlice hqv1 hqu.2
    have h3 := evalA_le_of_activeSlice hqu0 hiS
    have h4 := evalA_le_of_activeSlice hi1 hqu.2
    rw [twoByTwoDet_def, twoByTwoParamU_def]; omega
  · have h1 := evalA_le_of_activeSlice hqv0 hqu.2
    have h2 := evalA_le_of_activeSlice hqu1 hqv.2
    have h3 := evalA_le_of_activeSlice hqv0 hiS
    have h4 := evalA_le_of_activeSlice hi1 hqv.2
    rw [twoByTwoDet_def, twoByTwoParamU_def]; omega

/-- Lemma 4.7 (Part 2): sign inequalities Eqs. (46)–(49) for a minimal
solution `S'` of type $i)_{uv}$ or $i)_{uu}$ containing `(0, i)`. -/
theorem rigidity_typeUV_or_UU {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hreg : SysIsRegular sys) (hgen : SysIsGeneric sys)
    {S' : Fin 2 → Set ℕ} (hS' : S' ∈ sysMinSolSet sys) {i : Fin (k 0)}
    (htype : (∃ p, IsTypeUV sys S' i p) ∨ (∃ i₀, IsTypeUU sys S' i i₀ ∨ IsTypeUU sys S' i₀ i)) :
    (activeSlice sys S' 0 0 = {i.1} ∧ (activeSlice sys S' 0 1).ncard = 1 →
      0 ≤ twoByTwoDet sys ∧ 0 ≤ twoByTwoParamU sys i + twoByTwoDet sys) ∧
    (i.1 ∈ activeSlice sys S' 0 0 ∧ (activeSlice sys S' 0 0).ncard = 2 ∧
      activeSlice sys S' 0 1 = ∅ →
      twoByTwoDet sys ≤ 0 ∧ 0 ≤ twoByTwoParamU sys i) ∧
    (activeSlice sys S' 1 0 = {i.1} ∧ (activeSlice sys S' 1 1).ncard = 1 →
      twoByTwoDet sys ≤ 0 ∧ twoByTwoParamU sys i + twoByTwoDet sys ≤ 0) ∧
    (i.1 ∈ activeSlice sys S' 1 0 ∧ (activeSlice sys S' 1 0).ncard = 2 ∧
      activeSlice sys S' 1 1 = ∅ →
      0 ≤ twoByTwoDet sys ∧ twoByTwoParamU sys i ≤ 0) := by
  have hsg := sysIsStronglyGeneric_iff_sysIsGeneric_two.mpr hgen
  obtain ⟨qu, hqu, _⟩ := minSol_existsUnique_high_of_stronglyGeneric hreg hsg hS' 0
  obtain ⟨qv, hqv, _⟩ := minSol_existsUnique_high_of_stronglyGeneric hreg hsg hS' 1
  obtain ⟨hiS, _, hhigh_cases⟩ := typeUV_or_UU_active_structure hreg hgen hS' htype hqu hqv
  have hsigns := typeUV_or_UU_active_signs sys hqu hqv hiS
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h00, _⟩
    have hi0 : i.1 ∈ activeSlice sys S' 0 0 := by rw [h00]; rfl
    have hnqu0 : qu ∉ activeSlice sys S' 0 0 := by
      rw [h00, Set.mem_singleton_iff]; omega
    rcases hhigh_cases with ⟨hqu0, _, _, _⟩ | ⟨hqv0, _, _, hqu1⟩
    · exact (hnqu0 hqu0).elim
    · exact hsigns.1 hi0 hqv0 hqu1
  · rintro ⟨hi0, _, h01⟩
    have hnqv0 : qv ∉ activeSlice sys S' 0 1 := by rw [h01]; exact Set.notMem_empty _
    rcases hhigh_cases with ⟨hqu0, _, _, hqv1⟩ | ⟨hqv0, _, _, _⟩
    · exact hsigns.2.1 hi0 hqu0 hqv1
    · exact (hnqv0 hqv0).elim
  · rintro ⟨h10, _⟩
    have hi1 : i.1 ∈ activeSlice sys S' 1 0 := by rw [h10]; rfl
    have hnqu1 : qu ∉ activeSlice sys S' 1 0 := by
      rw [h10, Set.mem_singleton_iff]; omega
    rcases hhigh_cases with ⟨hqu0, _, _, hqv1⟩ | ⟨_, _, _, hqu1⟩
    · exact hsigns.2.2.1 hi1 hqv1 hqu0
    · exact (hnqu1 hqu1).elim
  · rintro ⟨hi1, _, h11⟩
    have hnqv1 : qv ∉ activeSlice sys S' 1 1 := by rw [h11]; exact Set.notMem_empty _
    rcases hhigh_cases with ⟨_, _, _, hqv1⟩ | ⟨hqv0, _, _, hqu1⟩
    · exact (hnqv1 hqv1).elim
    · exact hsigns.2.2.2 hi1 hqu1 hqv0

/-- Helper: in equation `l`, if `i` is active in `S'` and `q_j` is the unique active high variable,
this determines both active slices `activeSlice sys S' l 0` and `activeSlice sys S' l 1`. -/
private lemma activeSlice_of_activeLow_activeHigh {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hreg : SysIsRegular sys) (hgen : SysIsGeneric sys)
    {S' : Fin 2 → Set ℕ} (hS' : S' ∈ sysMinSolSet sys) {i : Fin (k 0)} {qu qv : ℕ}
    (hqu : k 0 ≤ qu ∧ qu ∈ S' 0) (hqv : k 1 ≤ qv ∧ qv ∈ S' 1)
    {l : Fin 2} (hi : i.1 ∈ activeSlice sys S' l 0) :
    (qv ∈ activeSlice sys S' l 1 → qu ∉ activeSlice sys S' l 0 →
      activeSlice sys S' l 0 = {i.1} ∧ activeSlice sys S' l 1 = {qv}) ∧
    (qu ∈ activeSlice sys S' l 0 → qv ∉ activeSlice sys S' l 1 →
      activeSlice sys S' l 0 = {i.1, qu} ∧ activeSlice sys S' l 1 = ∅) := by
  have hsg := sysIsStronglyGeneric_iff_sysIsGeneric_two.mpr hgen
  obtain ⟨_, -, hqu_uniq⟩ := minSol_existsUnique_high_of_stronglyGeneric hreg hsg hS' 0
  obtain ⟨_, -, hqv_uniq⟩ := minSol_existsUnique_high_of_stronglyGeneric hreg hsg hS' 1
  have hqu_eq : ∀ q, k 0 ≤ q ∧ q ∈ S' 0 → q = qu := fun q hq ↦
    (hqu_uniq q hq).trans (hqu_uniq qu hqu).symm
  have hqv_eq : ∀ q, k 1 ≤ q ∧ q ∈ S' 1 → q = qv := fun q hq ↦
    (hqv_uniq q hq).trans (hqv_uniq qv hqv).symm
  have hlow_uniq : ∀ j α (hαk : α < k j), α ∈ activeSlice sys S' l j →
      j = 0 ∧ α = i.1 := fun j α hαk hα ↦ by
    let x₁ : Σ j : Fin 2, Fin (k j) := ⟨j, ⟨α, hαk⟩⟩
    let x₂ : Σ j : Fin 2, Fin (k j) := ⟨0, i⟩
    have hx₁ : activeLow sys S' l x₁ := ⟨hα.1, hα.2⟩
    have hx₂ : activeLow sys S' l x₂ := ⟨hi.1, hi.2⟩
    have heq : x₁ = x₂ := minSol_activeLow_subsingleton hreg S' l hx₁ hx₂
    have hj : j = 0 := congr_arg Sigma.fst heq
    subst hj
    exact ⟨rfl, congr_arg (fun x : Σ j : Fin 2, Fin (k j) ↦ x.2.1) heq⟩
  refine ⟨fun hqv_l hnqu_l ↦ ⟨Set.ext fun α ↦ ⟨fun hα ↦ ?_, fun hα ↦ by
      rwa [Set.mem_singleton_iff.mp hα]⟩,
    Set.ext fun α ↦ ⟨fun hα ↦ ?_, fun hα ↦ by rwa [Set.mem_singleton_iff.mp hα]⟩⟩,
    fun hqu_l hnqv_l ↦ ⟨Set.ext fun α ↦ ⟨fun hα ↦ ?_, fun hα ↦ ?_⟩,
    Set.eq_empty_iff_forall_notMem.mpr fun α hα ↦ ?_⟩⟩
  · by_cases hαk : k 0 ≤ α
    · have : α = qu := hqu_eq α ⟨hαk, hα.1⟩; subst this; exact (hnqu_l hα).elim
    · exact (hlow_uniq 0 α (lt_of_not_ge hαk) hα).2
  · by_cases hαk : k 1 ≤ α
    · exact hqv_eq α ⟨hαk, hα.1⟩
    · exact absurd (hlow_uniq 1 α (lt_of_not_ge hαk) hα).1 (by decide)
  · by_cases hαk : k 0 ≤ α
    · exact Or.inr (hqu_eq α ⟨hαk, hα.1⟩)
    · exact Or.inl (hlow_uniq 0 α (lt_of_not_ge hαk) hα).2
  · rcases hα with rfl | rfl; exacts [hi, hqu_l]
  · by_cases hαk : k 1 ≤ α
    · have : α = qv := hqv_eq α ⟨hαk, hα.1⟩; subst this; exact hnqv_l hα
    · exact absurd (hlow_uniq 1 α (lt_of_not_ge hαk) hα).1 (by decide)

/-- Lemma 4.7 (Part 3, for variable $u$): if `S` is a minimal solution of type
$i)_u$ and `S'` is a minimal solution of type $i)_{uv}$ or $i)_{uu}$ containing `(0, i)`, then
whenever `i` is active in equation `l` for `S`, both active slices of `S'` in equation `l` coincide
with those of `S`. -/
theorem rigidity_match_slice {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hreg : SysIsRegular sys) (hgen : SysIsGeneric sys)
    {S S' : Fin 2 → Set ℕ} (hS : S ∈ sysMinSolSet sys) (hS' : S' ∈ sysMinSolSet sys)
    {i : Fin (k 0)} (hU : IsTypeU sys S i)
    (htype : (∃ p, IsTypeUV sys S' i p) ∨ (∃ i₀, IsTypeUU sys S' i i₀ ∨ IsTypeUU sys S' i₀ i))
    (l : Fin 2) (hi : i.1 ∈ activeSlice sys S l 0) :
    activeSlice sys S' l 0 = activeSlice sys S l 0 ∧
      activeSlice sys S' l 1 = activeSlice sys S l 1 := by
  have hsg := sysIsStronglyGeneric_iff_sysIsGeneric_two.mpr hgen
  obtain ⟨qu, hqu, _⟩ := minSol_existsUnique_high_of_stronglyGeneric hreg hsg hS 0
  obtain ⟨qv, hqv, _⟩ := minSol_existsUnique_high_of_stronglyGeneric hreg hsg hS 1
  obtain ⟨qu', hqu', _⟩ := minSol_existsUnique_high_of_stronglyGeneric hreg hsg hS' 0
  obtain ⟨qv', hqv', _⟩ := minSol_existsUnique_high_of_stronglyGeneric hreg hsg hS' 1
  obtain ⟨hiS', _, hhigh'⟩ := typeUV_or_UU_active_structure hreg hgen hS' htype hqu' hqv'
  have hsigns' := typeUV_or_UU_active_signs sys hqu' hqv' hiS'
  have hrigU := rigidity_typeU hreg hgen hS hU hqu hqv
  have hdet_ne := twoByTwoDet_ne_zero hgen
  have hparam_ne := twoByTwoParamU_ne_zero hgen i
  have hsum_ne := twoByTwoParamU_add_det_ne_zero hgen i
  have hi_act' : i.1 ∈ activeSlice sys S' 0 0 ∨ i.1 ∈ activeSlice sys S' 1 0 := by
    obtain ⟨l', hl'⟩ := minSol_forall_low_exists_activeLow hreg hsg hS' ⟨0, i⟩
      (mem_lowFinset_iff.mpr hiS')
    fin_cases l'
    · exact Or.inl hl'
    · exact Or.inr hl'
  have hcasesU := typeU_activeSlice_cases hreg hgen hS hU hqu hqv
  obtain rfl | rfl : l = 0 ∨ l = 1 := by fin_cases l <;> simp
  · rcases hcasesU with ⟨h00, h01, h10, h11⟩ | ⟨h00, h01, h10, h11⟩ |
        ⟨h00, _, _, _⟩ | ⟨h00, _, _, _⟩
    · obtain ⟨hA_ge, hAi_ge⟩ := hrigU.1 ⟨h00, h01, h10, h11⟩
      rcases hhigh' with ⟨hqu0', _, _, hqv1'⟩ | ⟨hqv0', hnqu0', _, hqu1'⟩
      · rcases hi_act' with hi0' | hi1'
        · have := (hsigns'.2.1 hi0' hqu0' hqv1').1; omega
        · have := (hsigns'.2.2.1 hi1' hqv1' hqu0').1; omega
      · have hi0' : i.1 ∈ activeSlice sys S' 0 0 := by
          rcases hi_act' with h | hi1'
          · exact h
          · have := (hsigns'.2.2.2 hi1' hqu1' hqv0').2; omega
        obtain ⟨hs0', hs1'⟩ :=
          (activeSlice_of_activeLow_activeHigh hreg hgen hS' hqu' hqv' hi0').1 hqv0' hnqu0'
        have hqv_eq : qv' = qv := by
          have he := evalA_eq_of_activeSlice (by rw [h00]; rfl : i.1 ∈ activeSlice sys S 0 0)
            (by rw [h01]; rfl : qv ∈ activeSlice sys S 0 1)
          have he' := evalA_eq_of_activeSlice hi0' hqv0'
          rw [evalA_eq_add_sub_of_ge (sys 0) 1 hqv.1] at he
          rw [evalA_eq_add_sub_of_ge (sys 0) 1 hqv'.1] at he'
          omega
        rw [hs0', hs1', h00, h01, hqv_eq]; exact ⟨rfl, rfl⟩
    · obtain ⟨hA_le, hsum_ge⟩ := hrigU.2.1 ⟨h00, h01, h10, h11⟩
      rcases hhigh' with ⟨hqu0', hnqv0', _, hqv1'⟩ | ⟨hqv0', _, _, hqu1'⟩
      · have hi0' : i.1 ∈ activeSlice sys S' 0 0 := by
          rcases hi_act' with h | hi1'
          · exact h
          · have := (hsigns'.2.2.1 hi1' hqv1' hqu0').2; omega
        obtain ⟨hs0', hs1'⟩ :=
          (activeSlice_of_activeLow_activeHigh hreg hgen hS' hqu' hqv' hi0').2 hqu0' hnqv0'
        have hqu_eq : qu' = qu := by
          have he := evalA_eq_of_activeSlice
            (by rw [h00]; exact Set.mem_insert _ _ : i.1 ∈ activeSlice sys S 0 0)
            (by rw [h00]; exact Set.mem_insert_of_mem _ rfl : qu ∈ activeSlice sys S 0 0)
          have he' := evalA_eq_of_activeSlice hi0' hqu0'
          rw [evalA_eq_add_sub_of_ge (sys 0) 0 hqu.1] at he
          rw [evalA_eq_add_sub_of_ge (sys 0) 0 hqu'.1] at he'
          omega
        rw [hs0', hs1', h00, h01, hqu_eq]; exact ⟨rfl, rfl⟩
      · rcases hi_act' with hi0' | hi1'
        · have := (hsigns'.1 hi0' hqv0' hqu1').1; omega
        · have := (hsigns'.2.2.2 hi1' hqu1' hqv0').1; omega
    · rw [h00, Set.mem_singleton_iff] at hi; omega
    · rw [h00, Set.mem_singleton_iff] at hi; omega
  · rcases hcasesU with ⟨_, _, h10, _⟩ | ⟨_, _, h10, _⟩ |
        ⟨h00, h01, h10, h11⟩ | ⟨h00, h01, h10, h11⟩
    · rw [h10, Set.mem_singleton_iff] at hi; omega
    · rw [h10, Set.mem_singleton_iff] at hi; omega
    · obtain ⟨hA_le, hAi_le⟩ := hrigU.2.2.1 ⟨h00, h01, h10, h11⟩
      rcases hhigh' with ⟨hqu0', _, hnqu1', hqv1'⟩ | ⟨hqv0', _, _, hqu1'⟩
      · have hi1' : i.1 ∈ activeSlice sys S' 1 0 := by
          rcases hi_act' with hi0' | h
          · have := (hsigns'.2.1 hi0' hqu0' hqv1').2; omega
          · exact h
        obtain ⟨hs0', hs1'⟩ :=
          (activeSlice_of_activeLow_activeHigh hreg hgen hS' hqu' hqv' hi1').1 hqv1' hnqu1'
        have hqv_eq : qv' = qv := by
          have he := evalA_eq_of_activeSlice (by rw [h10]; rfl : i.1 ∈ activeSlice sys S 1 0)
            (by rw [h11]; rfl : qv ∈ activeSlice sys S 1 1)
          have he' := evalA_eq_of_activeSlice hi1' hqv1'
          rw [evalA_eq_add_sub_of_ge (sys 1) 1 hqv.1] at he
          rw [evalA_eq_add_sub_of_ge (sys 1) 1 hqv'.1] at he'
          omega
        rw [hs0', hs1', h10, h11, hqv_eq]; exact ⟨rfl, rfl⟩
      · rcases hi_act' with hi0' | hi1'
        · have := (hsigns'.1 hi0' hqv0' hqu1').1; omega
        · have := (hsigns'.2.2.2 hi1' hqu1' hqv0').1; omega
    · obtain ⟨hA_ge, hsum_le⟩ := hrigU.2.2.2 ⟨h00, h01, h10, h11⟩
      rcases hhigh' with ⟨hqu0', _, _, hqv1'⟩ | ⟨hqv0', _, hnqv1', hqu1'⟩
      · rcases hi_act' with hi0' | hi1'
        · have := (hsigns'.2.1 hi0' hqu0' hqv1').1; omega
        · have := (hsigns'.2.2.1 hi1' hqv1' hqu0').1; omega
      · have hi1' : i.1 ∈ activeSlice sys S' 1 0 := by
          rcases hi_act' with hi0' | h
          · have := (hsigns'.1 hi0' hqv0' hqu1').2; omega
          · exact h
        obtain ⟨hs0', hs1'⟩ :=
          (activeSlice_of_activeLow_activeHigh hreg hgen hS' hqu' hqv' hi1').2 hqu1' hnqv1'
        have hqu_eq : qu' = qu := by
          have he := evalA_eq_of_activeSlice
            (by rw [h10]; exact Set.mem_insert _ _ : i.1 ∈ activeSlice sys S 1 0)
            (by rw [h10]; exact Set.mem_insert_of_mem _ rfl : qu ∈ activeSlice sys S 1 0)
          have he' := evalA_eq_of_activeSlice hi1' hqu1'
          rw [evalA_eq_add_sub_of_ge (sys 1) 0 hqu.1] at he
          rw [evalA_eq_add_sub_of_ge (sys 1) 0 hqu'.1] at he'
          omega
        rw [hs0', hs1', h10, h11, hqu_eq]; exact ⟨rfl, rfl⟩

private lemma lowPart_swapVarsTuple {k : Fin 2 → ℕ} (S : Fin 2 → Set ℕ) :
    lowPart (k ∘ ![(1 : Fin 2), 0]) (swapVarsTuple S) =
      (fun x : Σ j : Fin 2, Fin (k j) ↦
        (⟨![(1 : Fin 2), 0] x.1,
          Fin.cast (by rcases x with ⟨j, _⟩; fin_cases j <;> rfl) x.2⟩ :
          Σ j : Fin 2, Fin ((k ∘ ![(1 : Fin 2), 0]) j))) '' lowPart k S := by
  ext ⟨j, α⟩
  constructor
  · intro h
    fin_cases j
    · exact ⟨⟨1, α⟩, h, rfl⟩
    · exact ⟨⟨0, α⟩, h, rfl⟩
  · rintro ⟨⟨j', α'⟩, h, heq⟩
    fin_cases j' <;> cases heq <;> exact h

private lemma isTypeU_swapVarsSys_of_isTypeV {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    {S : Fin 2 → Set ℕ} {p : Fin (k 1)} (hV : IsTypeV sys S p) :
    IsTypeU (swapVarsSys sys) (swapVarsTuple S) p := by
  obtain ⟨hlow, hxor⟩ := (isTypeV_def sys S p).mp hV
  refine (isTypeU_def (swapVarsSys sys) (swapVarsTuple S) p).mpr ⟨?_, ?_⟩
  · rw [lowPart_swapVarsTuple, hlow, Set.image_singleton]; rfl
  · simpa only [activeSlice_swapVarsSys, Matrix.cons_val_zero] using hxor

private lemma isTypeUV_swapVarsSys_of_isTypeUV {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    {S : Fin 2 → Set ℕ} {i : Fin (k 0)} {p : Fin (k 1)} (hUV : IsTypeUV sys S i p) :
    IsTypeUV (swapVarsSys sys) (swapVarsTuple S) p i := by
  refine (isTypeUV_def (swapVarsSys sys) (swapVarsTuple S) p i).mpr ?_
  rw [lowPart_swapVarsTuple, (isTypeUV_def sys S i p).mp hUV, Set.image_pair, Set.pair_comm]
  rfl

private lemma isTypeUU_swapVarsSys_of_isTypeVV {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    {S : Fin 2 → Set ℕ} {p p₀ : Fin (k 1)} (hVV : IsTypeVV sys S p p₀) :
    IsTypeUU (swapVarsSys sys) (swapVarsTuple S) p p₀ := by
  obtain ⟨hle, hbody⟩ := (isTypeVV_def sys S p p₀).mp hVV
  refine (isTypeUU_def (swapVarsSys sys) (swapVarsTuple S) p p₀).mpr ⟨hle, ?_⟩
  split_ifs with hlt
  · have hlt' : p < p₀ := hlt
    simp only [hlt', ite_true] at hbody
    rw [lowPart_swapVarsTuple, hbody, Set.image_pair]; rfl
  · have hlt' : ¬ p < p₀ := hlt
    simp only [hlt', ite_false] at hbody
    rw [lowPart_swapVarsTuple, hbody.1, Set.image_singleton]
    exact ⟨rfl, by simpa only [activeSlice_swapVarsSys, Matrix.cons_val_zero] using hbody.2⟩

/-- Lemma 4.7 (Part 3, for variable $v$): symmetric counterpart of
`rigidity_match_slice` obtained via `swapVarsSys` and `swapVarsTuple`. -/
theorem rigidity_match_slice_v {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hreg : SysIsRegular sys) (hgen : SysIsGeneric sys)
    {S S' : Fin 2 → Set ℕ} (hS : S ∈ sysMinSolSet sys) (hS' : S' ∈ sysMinSolSet sys)
    {p : Fin (k 1)} (hV : IsTypeV sys S p)
    (htype : (∃ i, IsTypeUV sys S' i p) ∨ (∃ p₀, IsTypeVV sys S' p p₀ ∨ IsTypeVV sys S' p₀ p))
    (l : Fin 2) (hp : p.1 ∈ activeSlice sys S l 1) :
    activeSlice sys S' l 0 = activeSlice sys S l 0 ∧
      activeSlice sys S' l 1 = activeSlice sys S l 1 := by
  have htype' :
      (∃ i, IsTypeUV (swapVarsSys sys) (swapVarsTuple S') p i) ∨
      (∃ p₀, IsTypeUU (swapVarsSys sys) (swapVarsTuple S') p p₀ ∨
        IsTypeUU (swapVarsSys sys) (swapVarsTuple S') p₀ p) := by
    rcases htype with ⟨i, h⟩ | ⟨p₀, h | h⟩
    · exact Or.inl ⟨i, isTypeUV_swapVarsSys_of_isTypeUV h⟩
    · exact Or.inr ⟨p₀, Or.inl (isTypeUU_swapVarsSys_of_isTypeVV h)⟩
    · exact Or.inr ⟨p₀, Or.inr (isTypeUU_swapVarsSys_of_isTypeVV h)⟩
  have hmatch := rigidity_match_slice
    ((sysIsRegular_swapVarsSys sys).mpr hreg)
    ((sysIsGeneric_swapVarsSys sys).mpr hgen)
    ((mem_sysMinSolSet_swapVarsSys sys S).mpr hS)
    ((mem_sysMinSolSet_swapVarsSys sys S').mpr hS')
    (isTypeU_swapVarsSys_of_isTypeV hV)
    htype' l (by simpa only [activeSlice_swapVarsSys, Matrix.cons_val_zero] using hp)
  simp only [activeSlice_swapVarsSys, Matrix.cons_val_zero, Matrix.cons_val_one] at hmatch
  exact ⟨hmatch.2, hmatch.1⟩

end Rigidity

/-! ### Sharp upper bound for $2 \times 2$ generic regular systems (Theorem 4.8) -/

section UpperBound

/-- Theorem 4.8: every generic regular $2 \times 2$ TLDE system of differential order
$(k_0, k_1)$ has at most $(k_0 + k_1)(k_0 + k_1 + 1) / 2$ minimal solutions. -/
theorem ncard_sysMinSolSet_twoByTwo_le {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hreg : SysIsRegular sys) (hgen : SysIsGeneric sys) :
    (sysMinSolSet sys).ncard ≤ (k 0 + k 1) * (k 0 + k 1 + 1) / 2 := by
  classical
  let U := Σ j : Fin 2, Fin (k j)
  have hcardU : Fintype.card U = k 0 + k 1 := by
    simp [U, Fintype.card_sigma, Fin.sum_univ_two]
  have hsg := sysIsStronglyGeneric_iff_sysIsGeneric_two.mpr hgen
  let B : Fin 2 → Finset U := fun l ↦
    Finset.univ.filter fun x : U ↦
      match x with
      | ⟨0, i⟩ => ∃ S ∈ sysMinSolSet sys, IsTypeU sys S i ∧ i.1 ∈ activeSlice sys S l 0
      | ⟨1, p⟩ => ∃ S ∈ sysMinSolSet sys, IsTypeV sys S p ∧ p.1 ∈ activeSlice sys S l 1
  have hno_pair_in_B : ∀ l : Fin 2, ∀ S' ∈ sysMinSolSet sys,
      ∀ x y : U, x ≠ y → lowFinset k S' = {x, y} → x ∈ B l → y ∈ B l → False := by
    intro l S' hS' x y hxy hF hxB hyB
    have hlow' : lowPart k S' = {x, y} := by rw [← coe_lowFinset, hF, Finset.coe_pair]
    have hact_of_pair : ∀ (z w : U), z ≠ w → lowPart k S' = {z, w} → z ∈ B l →
        z.2.1 ∈ activeSlice sys S' l z.1 := by
      rintro ⟨jz, αz⟩ ⟨jw, αw⟩ hne hpair hzB
      obtain rfl | rfl : jz = 0 ∨ jz = 1 := by fin_cases jz <;> simp
      · obtain ⟨S, hS, hU, hact⟩ := (Finset.mem_filter.mp hzB).2
        have htype : (∃ p, IsTypeUV sys S' αz p) ∨
            (∃ i₀, IsTypeUU sys S' αz i₀ ∨ IsTypeUU sys S' i₀ αz) := by
          obtain rfl | rfl : jw = 0 ∨ jw = 1 := by fin_cases jw <;> simp
          · have hαne : αz ≠ αw := fun h ↦ hne (by rw [h])
            rcases lt_or_gt_of_ne hαne with hlt | hgt
            · exact Or.inr ⟨αw, Or.inl ⟨hlt.le, by simp [hlt, hpair]⟩⟩
            · exact Or.inr ⟨αw, Or.inr ⟨hgt.le, by simp [hgt, hpair, Set.pair_comm]⟩⟩
          · exact Or.inl ⟨αw, hpair⟩
        have hmatch := rigidity_match_slice hreg hgen hS hS' hU htype l hact
        dsimp only; rw [hmatch.1]; exact hact
      · obtain ⟨S, hS, hV, hact⟩ := (Finset.mem_filter.mp hzB).2
        have htype : (∃ i, IsTypeUV sys S' i αz) ∨
            (∃ p₀, IsTypeVV sys S' αz p₀ ∨ IsTypeVV sys S' p₀ αz) := by
          obtain rfl | rfl : jw = 0 ∨ jw = 1 := by fin_cases jw <;> simp
          · exact Or.inl ⟨αw, by rw [isTypeUV_def, hpair, Set.pair_comm]⟩
          · have hαne : αz ≠ αw := fun h ↦ hne (by rw [h])
            rcases lt_or_gt_of_ne hαne with hlt | hgt
            · exact Or.inr ⟨αw, Or.inl ⟨hlt.le, by simp [hlt, hpair]⟩⟩
            · exact Or.inr ⟨αw, Or.inr ⟨hgt.le, by simp [hgt, hpair, Set.pair_comm]⟩⟩
        have hmatch := rigidity_match_slice_v hreg hgen hS hS' hV htype l hact
        dsimp only; rw [hmatch.2]; exact hact
    have hxact := hact_of_pair x y hxy hlow' hxB
    have hyact := hact_of_pair y x hxy.symm (hlow'.trans (Set.pair_comm x y)) hyB
    exact hxy (minSol_activeLow_subsingleton hreg S' l ⟨hxact.1, hxact.2⟩ ⟨hyact.1, hyact.2⟩)
  let All : Finset (Finset U) :=
    (Finset.univ : Finset U).powersetCard 1 ∪ (Finset.univ : Finset U).powersetCard 2
  let Excl : Finset (Finset U) := (B 0).powersetCard 2 ∪ (B 1).powersetCard 2
  have hinj : Set.InjOn (lowFinset k) (sysMinSolSet sys) := fun S hS S' hS' h ↦
    minSol_eq_of_lowPart_eq hreg hsg hS hS' (lowFinset_eq_iff_lowPart_eq.mp h)
  have hsub : lowFinset k '' sysMinSolSet sys ⊆ ((All \ Excl : Finset (Finset U)) : Set _) := by
    rintro _ ⟨S, hS, rfl⟩
    rw [Finset.mem_coe, Finset.mem_sdiff]
    have hpos := minSol_twoByTwo_card_low_pos hreg hgen hS
    have hle := minSol_card_low_le hreg hsg hS
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard]
      have : (lowFinset k S).card = 1 ∨ (lowFinset k S).card = 2 := by omega
      rcases this with h1 | h2
      · exact Or.inl ⟨Finset.subset_univ _, h1⟩
      · exact Or.inr ⟨Finset.subset_univ _, h2⟩
    · intro hmem
      rw [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard] at hmem
      rcases hmem with ⟨hsubB, hcard2⟩ | ⟨hsubB, hcard2⟩
      · obtain ⟨x, y, hxy, hF⟩ := Finset.card_eq_two.mp hcard2
        exact hno_pair_in_B 0 S hS x y hxy hF
          (hsubB (by rw [hF]; simp)) (hsubB (by rw [hF]; simp))
      · obtain ⟨x, y, hxy, hF⟩ := Finset.card_eq_two.mp hcard2
        exact hno_pair_in_B 1 S hS x y hxy hF
          (hsubB (by rw [hF]; simp)) (hsubB (by rw [hF]; simp))
  have hAll_card : All.card = (k 0 + k 1) * (k 0 + k 1 + 1) / 2 := by
    have hdisj : Disjoint ((Finset.univ : Finset U).powersetCard 1)
        ((Finset.univ : Finset U).powersetCard 2) := by
      rw [Finset.disjoint_left]
      intro F h1 h2
      have c1 := (Finset.mem_powersetCard.mp h1).2
      have c2 := (Finset.mem_powersetCard.mp h2).2
      omega
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_univ, hcardU, Nat.choose_one_right, Nat.choose_two_right]
    have hmul : (k 0 + k 1) * (k 0 + k 1 + 1) =
        2 * (k 0 + k 1) + (k 0 + k 1) * (k 0 + k 1 - 1) := by
      cases h : k 0 + k 1 with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    rw [hmul, Nat.mul_add_div (by decide : 0 < 2)]
  calc (sysMinSolSet sys).ncard
      = (lowFinset k '' sysMinSolSet sys).ncard := hinj.ncard_image.symm
    _ ≤ ((All \ Excl : Finset (Finset U)) : Set _).ncard :=
        Set.ncard_le_ncard hsub (All \ Excl).finite_toSet
    _ = (All \ Excl).card := Set.ncard_coe_finset _
    _ ≤ All.card := Finset.card_le_card Finset.sdiff_subset
    _ = (k 0 + k 1) * (k 0 + k 1 + 1) / 2 := hAll_card

end UpperBound

end Papers.arxiv_2503_23703
