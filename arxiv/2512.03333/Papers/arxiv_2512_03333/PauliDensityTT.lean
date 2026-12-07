module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Haoxuan Chen, Yuehaw Khoo, Lexing
   Ying, "Sketch Tomography: Hybridizing Classical Shadow and Matrix Product State",
   arXiv:2512.03333 (v2), https://arxiv.org/abs/2512.03333. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain
public import Papers.arxiv_2512_03333.PauliBasis

import Mathlib.Analysis.Matrix.Order

/-!
# Pure-State Density Matrices and MPS-to-TT Constructions

This module formalizes the pure-state density matrix `ketbra` and the matrix product state (MPS)
to tensor-train (TT) construction from `arXiv:2512.03333v2` (`sn-article.tex:381–386`):

* Pure-state density matrix `ketbra ψ` (`|ψ⟩⟨ψ|`) and `isDensityMatrix_ketbra`.
* Literal pair-basis TT construction `mpsPairTT` and
  `mpsPairTT_eval` showing `(mpsPairTT F).eval i = coeffTensor (ketbra F.eval) i`.
* Case 1 counterexample `exists_real_mps_mpsPairTT_nonreal`: even for a real `n = 2`, bond-rank-`2`
  MPS `F`, `(mpsPairTT F).cores` can have strictly nonzero imaginary entries.
* Orthonormal Hermitian matrix-space basis `hermBasis` on `ℂ^{m × m}` and repaired real-valued TT
  construction `mpsRealTT` satisfying `(mpsRealTT F).eval i = coeffTensor (ketbra F.eval) i`.

## Main declarations

* `ketbra`, `isHermitian_ketbra`, `posSemidef_ketbra`, `trace_ketbra`, `isDensityMatrix_ketbra`.
* `mpsPairTT`, `mpsPairTT_eval`, `exists_real_mps_mpsPairTT_nonreal`.
* `hermBasisPair`, `hermBasis`, `isHermitian_hermBasis`, `sum_hermBasis_mul_eq_ite`.
* `mpsRealTT`, `mpsRealTT_eval`.

## Source correspondence

* `sn-article.tex`: `\label{eqn: construction of G_k}` (L381–386).

## Formalization Notes

* `sn-article.tex:381–386`: `mpsPairTT` can take strictly complex entries even for real MPS cores
  (`exists_real_mps_mpsPairTT_nonreal`); `mpsRealTT` repairs this via `hermBasis`.
-/

public section

open Matrix Complex
open scoped ComplexOrder

namespace Papers.arxiv_2512_03333

/-! ### 1. Pure-state density matrices (`ketbra`) -/

section Ketbra

/-- Pure-state density matrix `|ψ⟩⟨ψ|` associated with a state vector `ψ : (Fin n → Fin 2) → ℂ`. -/
def ketbra {n : ℕ} (ψ : (Fin n → Fin 2) → ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y ↦ ψ x * star (ψ y)

/-- Definitional expansion of `ketbra`. -/
theorem ketbra_def {n : ℕ} (ψ : (Fin n → Fin 2) → ℂ) :
    ketbra ψ = Matrix.of fun x y ↦ ψ x * star (ψ y) := by rfl

@[simp, grind =]
theorem ketbra_apply {n : ℕ} (ψ : (Fin n → Fin 2) → ℂ) (x y : Fin n → Fin 2) :
    ketbra ψ x y = ψ x * star (ψ y) := by rfl

/-- `ketbra ψ` is always Hermitian. -/
theorem isHermitian_ketbra {n : ℕ} (ψ : (Fin n → Fin 2) → ℂ) : (ketbra ψ).IsHermitian := by
  ext x y
  simp [ketbra_apply, mul_comm]

/-- `ketbra ψ` is positive semidefinite. -/
theorem posSemidef_ketbra {n : ℕ} (ψ : (Fin n → Fin 2) → ℂ) : (ketbra ψ).PosSemidef := by
  rw [show ketbra ψ = Matrix.vecMulVec ψ (star ψ) from by ext x y; simp [Matrix.vecMulVec]]
  exact Matrix.posSemidef_vecMulVec_self_star ψ

/-- Trace of `ketbra ψ` equals `∑ x, ‖ψ x‖ ^ 2`. -/
theorem trace_ketbra {n : ℕ} (ψ : (Fin n → Fin 2) → ℂ) :
    (ketbra ψ).trace = ∑ x : Fin n → Fin 2, ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, diag_apply, ketbra_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- When `∑ x, ‖ψ x‖ ^ 2 = 1`, `ketbra ψ` is a quantum density matrix. -/
theorem isDensityMatrix_ketbra {n : ℕ} {ψ : (Fin n → Fin 2) → ℂ}
    (hψ : ∑ x : Fin n → Fin 2, ‖ψ x‖ ^ 2 = 1) : (ketbra ψ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨posSemidef_ketbra ψ, ?_⟩
  rw [trace_ketbra, ← Complex.ofReal_sum, hψ, Complex.ofReal_one]

end Ketbra

/-! ### 2. Literal pair-basis MPS-to-TT (`mpsPairTT`) and Case 1 counterexample -/

section MPSPairTT

/-- Literal pair-basis complex TT cores constructed from an MPS `F` via
`G_k((γ, γ'), i, (δ, δ')) = ∑_{j, j'} σ^i(j', j) F_k(γ, j, δ) \bar{F_k}(γ', j', δ')`. -/
noncomputable def mpsPairTT {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) :
    TensorTrain.TTDecomposition n (fun _ ↦ 4) (fun k ↦ a k * a k) ℂ where
  cores k p i q :=
    ∑ j : Fin 2, ∑ j' : Fin 2,
      scaledPauli i j' j *
        F.cores k (finProdFinEquiv.symm p).1 j (finProdFinEquiv.symm q).1 *
        star (F.cores k (finProdFinEquiv.symm p).2 j' (finProdFinEquiv.symm q).2)

/-- Definitional entrywise expansion of `mpsPairTT`. -/
theorem mpsPairTT_cores_apply {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (k : Fin n)
    (p : Fin (a k.castSucc * a k.castSucc)) (i : Fin 4)
    (q : Fin (a k.succ * a k.succ)) :
    (mpsPairTT F).cores k p i q =
      ∑ j : Fin 2, ∑ j' : Fin 2,
        scaledPauli i j' j *
          F.cores k (finProdFinEquiv.symm p).1 j (finProdFinEquiv.symm q).1 *
          star (F.cores k (finProdFinEquiv.symm p).2 j' (finProdFinEquiv.symm q).2) := by rfl

private lemma finProdFinEquiv_symm_zero_pair {m : ℕ} [NeZero m] :
    finProdFinEquiv.symm (⟨0, Nat.mul_pos (NeZero.pos m) (NeZero.pos m)⟩ : Fin (m * m)) =
      (⟨0, NeZero.pos m⟩, ⟨0, NeZero.pos m⟩) :=
  (Equiv.symm_apply_eq _).mpr (Fin.ext (by simp)).symm

private lemma finProdFinEquiv_symm_zero_of_val {m : ℕ} [NeZero m]
    (p : Fin (m * m)) (hp : p.1 = 0) :
    (finProdFinEquiv.symm p).1 = ⟨0, NeZero.pos m⟩ ∧
      (finProdFinEquiv.symm p).2 = ⟨0, NeZero.pos m⟩ := by
  have hp0 : p = ⟨0, Nat.mul_pos (NeZero.pos m) (NeZero.pos m)⟩ := Fin.ext hp
  subst hp0
  exact ⟨congrArg Prod.fst finProdFinEquiv_symm_zero_pair,
    congrArg Prod.snd finProdFinEquiv_symm_zero_pair⟩

private lemma sum_six_swap {α β γ δ ε ζ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] [Fintype ζ]
    (f : α → β → γ → δ → ε → ζ → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ z, f a b c d e z) =
      ∑ c, ∑ e, ∑ d, ∑ z, ∑ a, ∑ b, f a b c d e z := by
  have h2 : ∀ a, (∑ b, ∑ c, ∑ d, ∑ e, ∑ z, f a b c d e z) =
      ∑ c, ∑ e, ∑ d, ∑ z, ∑ b, f a b c d e z := by
    intro a
    have hi : ∀ b c, (∑ d, ∑ e, ∑ z, f a b c d e z) = ∑ e, ∑ d, ∑ z, f a b c d e z :=
      fun _ _ ↦ Finset.sum_comm
    simp_rw [hi]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_comm
  simp_rw [h2]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_comm

private lemma mpsPairTT_succ_rearrange {X Y J J' G1 G2 : Type*}
    [Fintype X] [Fintype Y] [Fintype J] [Fintype J'] [Fintype G1] [Fintype G2]
    (P : X → Y → ℂ) (S : J' → J → ℂ)
    (A : X → G1 → ℂ) (B : Y → G2 → ℂ)
    (C : G1 → J → ℂ) (D : G2 → J' → ℂ) :
    (∑ γ₁ : G1, ∑ γ₂ : G2,
      (∑ x : X, ∑ y : Y, P x y * A x γ₁ * star (B y γ₂)) *
        (∑ j : J, ∑ j' : J', S j' j * C γ₁ j * star (D γ₂ j'))) =
    ∑ x : X, ∑ j : J, ∑ y : Y, ∑ j' : J',
      P x y * S j' j * (∑ γ₁ : G1, A x γ₁ * C γ₁ j) *
        star (∑ γ₂ : G2, B y γ₂ * D γ₂ j') := by
  have hL : (∑ γ₁ : G1, ∑ γ₂ : G2,
      (∑ x : X, ∑ y : Y, P x y * A x γ₁ * star (B y γ₂)) *
        (∑ j : J, ∑ j' : J', S j' j * C γ₁ j * star (D γ₂ j'))) =
      ∑ x : X, ∑ j : J, ∑ y : Y, ∑ j' : J', ∑ γ₁ : G1, ∑ γ₂ : G2,
        P x y * A x γ₁ * star (B y γ₂) * (S j' j * C γ₁ j * star (D γ₂ j')) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]; exact sum_six_swap _
  rw [hL]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  conv_rhs => rw [star_sum]; lhs; rw [Finset.mul_sum]
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, star_mul']
  refine Finset.sum_congr rfl fun γ₁ _ ↦ Finset.sum_congr rfl fun γ₂ _ ↦ by ring

private lemma mpsPairTT_prefixMat_eq {n : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] (ha0 : a 0 = 1)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (c : ℕ) (hc : c ≤ n)
    (i : Fin n → Fin 4)
    (q : Fin (a ⟨c, Nat.lt_succ_of_le hc⟩ * a ⟨c, Nat.lt_succ_of_le hc⟩)) :
    (mpsPairTT F).prefixMat c hc i
        ⟨0, Nat.mul_pos (NeZero.pos (a 0)) (NeZero.pos (a 0))⟩ q =
      ∑ x : {l : Fin n // l.1 < c} → Fin 2, ∑ y : {l : Fin n // l.1 < c} → Fin 2,
        (∏ l : {l : Fin n // l.1 < c}, scaledPauli (i l.1) (y l) (x l)) *
          F.prefixMat c hc (fun l ↦ if hl : l.1 < c then x ⟨l, hl⟩ else 0)
            ⟨0, NeZero.pos (a 0)⟩ (finProdFinEquiv.symm q).1 *
          star (F.prefixMat c hc (fun l ↦ if hl : l.1 < c then y ⟨l, hl⟩ else 0)
            ⟨0, NeZero.pos (a 0)⟩ (finProdFinEquiv.symm q).2) := by
  induction c with
  | zero =>
    have ha0' : a ⟨0, Nat.lt_succ_of_le hc⟩ = 1 := ha0
    have hq_val : q.1 = 0 := by
      have hq2 : q.1 < 1 * 1 := lt_of_lt_of_eq q.2 (by rw [ha0']); omega
    obtain ⟨hq0, hq1⟩ := @finProdFinEquiv_symm_zero_of_val
      (a ⟨0, Nat.lt_succ_of_le hc⟩) ‹NeZero (a 0)› q hq_val
    have : IsEmpty {l : Fin n // l.1 < 0} := ⟨fun l ↦ Nat.not_lt_zero _ l.2⟩
    simp_rw [TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_apply]
    rw [Fintype.sum_unique, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty]
    split_ifs with hL hR1 hR2
    · norm_num
    · exact False.elim (hR2 (Fin.ext (congrArg Fin.val hq1).symm))
    · exact False.elim (hR1 (Fin.ext (congrArg Fin.val hq0).symm))
    · exact False.elim (hR1 (Fin.ext (congrArg Fin.val hq0).symm))
    all_goals exact False.elim (hL (Fin.ext hq_val.symm))
  | succ c ih =>
    have hc_le : c ≤ n := Nat.le_of_succ_le hc
    rw [TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply]
    simp_rw [ih hc_le, TensorTrain.TTDecomposition.slice_apply, mpsPairTT_cores_apply]
    let eX : ({l : Fin n // l.1 < c + 1} → Fin 2) ≃
        ({l : Fin n // l.1 < c} → Fin 2) × Fin 2 :=
      { toFun := fun f ↦ (fun l ↦ f ⟨l.1, Nat.lt_succ_of_lt l.2⟩, f ⟨⟨c, hc⟩, Nat.lt_succ_self c⟩)
        invFun := fun p l ↦ if hl : l.1.1 < c then p.1 ⟨l.1, hl⟩ else p.2
        left_inv := fun f ↦ funext fun ⟨l, hl⟩ ↦ by
          by_cases hlt : l.1 < c
          · simp [hlt]
          · have hlc : l = ⟨c, hc⟩ := Fin.ext (by dsimp at hl ⊢; omega)
            subst hlc; simp
        right_inv := fun ⟨g, j⟩ ↦ Prod.ext (funext fun l ↦ by simp [l.2]) (by simp) }
    have hsum_split : ∀ g : ({l : Fin n // l.1 < c + 1} → Fin 2) → ℂ,
        (∑ x : {l : Fin n // l.1 < c + 1} → Fin 2, g x) =
          ∑ p : ({l : Fin n // l.1 < c} → Fin 2) × Fin 2, g (eX.symm p) :=
      fun g ↦ Fintype.sum_equiv eX g (fun p ↦ g (eX.symm p)) fun x ↦ by simp
    conv_rhs =>
      rw [hsum_split]
      arg 2; ext x
      rw [hsum_split]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hc_step : ∀ (x : {l : Fin n // l.1 < c} → Fin 2) (j : Fin 2)
        (δ : Fin (a ⟨c + 1, Nat.succ_lt_succ hc⟩)),
        F.prefixMat (c + 1) hc
          (fun l ↦ if hl : l.1 < c + 1 then (eX.symm (x, j)) ⟨l, hl⟩ else 0)
          ⟨0, NeZero.pos (a 0)⟩ δ =
        ∑ γ : Fin (a ⟨c, Nat.lt_succ_of_le hc_le⟩),
          F.prefixMat c hc_le (fun l ↦ if hl : l.1 < c then x ⟨l, hl⟩ else 0)
            ⟨0, NeZero.pos (a 0)⟩ γ * F.cores ⟨c, hc⟩ γ j δ := by
      intro x j δ
      rw [TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      congr 1
      · refine congrArg (fun M : Matrix (Fin (a 0))
            (Fin (a ⟨c, Nat.lt_succ_of_le hc_le⟩)) ℂ ↦ M ⟨0, NeZero.pos (a 0)⟩ γ) ?_
        refine F.prefixMat_eq_of_eq_lt c hc_le fun q hqc ↦ ?_
        simp [Nat.lt_succ_of_lt hqc, hqc, eX]
      · simp [TensorTrain.TTDecomposition.slice_apply, eX]
    have hprod_step : ∀ (x y : {l : Fin n // l.1 < c} → Fin 2) (j j' : Fin 2),
        (∏ l : {l : Fin n // l.1 < c + 1},
          scaledPauli (i l.1) ((eX.symm (y, j')) l) ((eX.symm (x, j)) l)) =
        (∏ l : {l : Fin n // l.1 < c}, scaledPauli (i l.1) (y l) (x l)) *
          scaledPauli (i ⟨c, hc⟩) j' j := by
      intro x y j j'
      have hpart : (∏ l : {l : Fin n // l.1 < c + 1},
          scaledPauli (i l.1) ((eX.symm (y, j')) l) ((eX.symm (x, j)) l)) =
          (∏ p ∈ (Finset.univ : Finset {l : Fin n // l.1 < c + 1}).erase
            ⟨⟨c, hc⟩, Nat.lt_succ_self c⟩,
            scaledPauli (i p.1) ((eX.symm (y, j')) p) ((eX.symm (x, j)) p)) *
            scaledPauli (i ⟨c, hc⟩) j' j := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨⟨c, hc⟩, Nat.lt_succ_self c⟩)]
        simp [mul_comm, eX]
      rw [hpart]; congr 1
      refine (Finset.prod_bij (fun l _ ↦ ⟨l.1, Nat.lt_succ_of_lt l.2⟩) ?_ ?_ ?_ ?_).symm
      · intro l _; simp [Finset.mem_erase, Fin.ext_iff, l.2.ne]
      · intro l₁ _ l₂ _ h
        exact Subtype.ext (Fin.ext (congrArg (fun p : {l : Fin n // l.1 < c + 1} ↦ p.1.1) h))
      · rintro ⟨l, hl⟩ hlmem
        have hne : l ≠ ⟨c, hc⟩ := fun heq ↦ (Finset.mem_erase.mp hlmem).1 (Subtype.ext heq)
        have hlt : l.1 < c := by
          have hne_val : l.1 ≠ c := fun h ↦ hne (Fin.ext h)
          omega
        exact ⟨⟨⟨l.1, l.2⟩, hlt⟩, Finset.mem_univ _, rfl⟩
      · intro l _; simp [eX, l.2]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp_rw [Equiv.symm_apply_apply]
    have hre := mpsPairTT_succ_rearrange
      (X := {l : Fin n // l.1 < c} → Fin 2) (Y := {l : Fin n // l.1 < c} → Fin 2)
      (J := Fin 2) (J' := Fin 2)
      (G1 := Fin (a ⟨c, Nat.lt_succ_of_le hc_le⟩)) (G2 := Fin (a ⟨c, Nat.lt_succ_of_le hc_le⟩))
      (fun x y ↦ ∏ l : {l : Fin n // l.1 < c}, scaledPauli (i l.1) (y l) (x l))
      (fun j' j ↦ scaledPauli (i ⟨c, hc⟩) j' j)
      (fun x γ₁ ↦ F.prefixMat c hc_le (fun l ↦ if hl : l.1 < c then x ⟨l, hl⟩ else 0)
        ⟨0, NeZero.pos (a 0)⟩ γ₁)
      (fun y γ₂ ↦ F.prefixMat c hc_le (fun l ↦ if hl : l.1 < c then y ⟨l, hl⟩ else 0)
        ⟨0, NeZero.pos (a 0)⟩ γ₂)
      (fun γ₁ j ↦ F.cores ⟨c, hc⟩ γ₁ j (finProdFinEquiv.symm q).1)
      (fun γ₂ j' ↦ F.cores ⟨c, hc⟩ γ₂ j' (finProdFinEquiv.symm q).2)
    refine hre.trans ?_
    simp_rw [← hc_step, ← hprod_step]

/-- Evaluating `mpsPairTT F` reproduces `coeffTensor (ketbra F.eval)` as complex numbers. -/
theorem mpsPairTT_eval {n : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] [NeZero (a (Fin.last n))]
    (ha0 : a 0 = 1) (_han : a (Fin.last n) = 1)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n → Fin 4) :
    (mpsPairTT F).eval i = (coeffTensor (ketbra F.eval) i : ℂ) := by
  have : NeZero (a ⟨n, Nat.lt_succ_of_le le_rfl⟩) := ‹NeZero (a (Fin.last n))›
  have htr : (ketbra F.eval * pauliString n i).trace = (mpsPairTT F).eval i := by
    have hpre := mpsPairTT_prefixMat_eq ha0 F n le_rfl i
      ⟨0, Nat.mul_pos (NeZero.pos (a (Fin.last n))) (NeZero.pos (a (Fin.last n)))⟩
    have heval_zero : (mpsPairTT F).eval i =
        (mpsPairTT F).prefixMat n le_rfl i
          ⟨0, Nat.mul_pos (NeZero.pos (a 0)) (NeZero.pos (a 0))⟩
          ⟨0, Nat.mul_pos (NeZero.pos (a (Fin.last n)))
            (NeZero.pos (a (Fin.last n)))⟩ := by
      rw [TensorTrain.TTDecomposition.eval_def]
    obtain ⟨hlast1, hlast2⟩ := finProdFinEquiv_symm_zero_of_val
      (⟨0, Nat.mul_pos (NeZero.pos (a (Fin.last n))) (NeZero.pos (a (Fin.last n)))⟩ :
        Fin (a ⟨n, Nat.lt_succ_of_le le_rfl⟩ * a ⟨n, Nat.lt_succ_of_le le_rfl⟩)) rfl
    let eIdx : {l : Fin n // l.1 < n} ≃ Fin n :=
      ⟨fun l ↦ l.1, fun l ↦ ⟨l, l.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let eAll : ({l : Fin n // l.1 < n} → Fin 2) ≃ (Fin n → Fin 2) :=
      ⟨fun f l ↦ f ⟨l, l.2⟩, fun f l ↦ f l.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let zN : Fin (a ⟨n, Nat.lt_succ_of_le le_rfl⟩ * a ⟨n, Nat.lt_succ_of_le le_rfl⟩) :=
      ⟨0, Nat.mul_pos (NeZero.pos (a (Fin.last n))) (NeZero.pos (a (Fin.last n)))⟩
    have hmain : (ketbra F.eval * pauliString n i).trace =
        ∑ x : {l : Fin n // l.1 < n} → Fin 2, ∑ y : {l : Fin n // l.1 < n} → Fin 2,
          (∏ l : {l : Fin n // l.1 < n}, scaledPauli (i l.1) (y l) (x l)) *
            F.prefixMat n le_rfl (fun l ↦ if hl : l.1 < n then x ⟨l, hl⟩ else 0)
              ⟨0, NeZero.pos (a 0)⟩ (finProdFinEquiv.symm zN).1 *
            star (F.prefixMat n le_rfl (fun l ↦ if hl : l.1 < n then y ⟨l, hl⟩ else 0)
              ⟨0, NeZero.pos (a 0)⟩ (finProdFinEquiv.symm zN).2) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ketbra_apply, pauliString_apply]
      refine (Fintype.sum_equiv eAll _ _ fun x ↦ ?_).symm
      refine Fintype.sum_equiv eAll _ _ fun y ↦ ?_
      have hx_eq : (fun l : Fin n ↦ if hl : l.1 < n then x ⟨l, hl⟩ else 0) = eAll x :=
        funext fun l ↦ by simp [eAll, l.2]
      have hy_eq : (fun l : Fin n ↦ if hl : l.1 < n then y ⟨l, hl⟩ else 0) = eAll y :=
        funext fun l ↦ by simp [eAll, l.2]
      have hprod_eq : (∏ l : {l : Fin n // l.1 < n}, scaledPauli (i l.1) (y l) (x l)) =
          ∏ l : Fin n, scaledPauli (i l) (eAll y l) (eAll x l) :=
        Fintype.prod_equiv eIdx _ _ fun _ ↦ rfl
      rw [hprod_eq, hlast1, hlast2, hx_eq, hy_eq, ← TensorTrain.TTDecomposition.eval_def,
        ← TensorTrain.TTDecomposition.eval_def]
      ring
    exact hmain.trans (hpre.symm.trans heval_zero.symm)
  rw [← htr]
  apply Complex.ext
  · simp [coeffTensor_apply]
  · exact trace_mul_pauliString_im_eq_zero (isHermitian_ketbra F.eval) i

/-- **Case 1 counterexample (`sn-article.tex:381–386`)**: there exists a real `n = 2`,
bond-rank-`2` MPS `F` whose literal pair-basis TT cores `(mpsPairTT F).cores` take strictly
non-real values (`im ≠ 0`). -/
theorem exists_real_mps_mpsPairTT_nonreal :
    ∃ (a : Fin 3 → ℕ) (_ : NeZero (a 0)) (_ : NeZero (a (Fin.last 2)))
      (_ : a 0 = 1) (_ : a (Fin.last 2) = 1)
      (F : TensorTrain.TTDecomposition 2 (fun _ ↦ 2) a ℝ),
      ∃ k : Fin 2, ∃ p i q,
        ((mpsPairTT { cores := fun k' α j β ↦ (F.cores k' α j β : ℂ) }).cores k p i q).im ≠
          0 := by
  let a : Fin 3 → ℕ := ![1, 2, 1]
  have : NeZero (a 0) := ⟨by decide⟩
  have : NeZero (a (Fin.last 2)) := ⟨by decide⟩
  let F : TensorTrain.TTDecomposition 2 (fun _ ↦ 2) a ℝ :=
    { cores := fun k α j β ↦
        if k.1 = 0 then (if j.1 = β.1 then 1 else 0) else (if α.1 = j.1 then 1 else 0) }
  let Fℂ : TensorTrain.TTDecomposition 2 (fun _ ↦ 2) a ℂ :=
    { cores := fun k α j β ↦ (F.cores k α j β : ℂ) }
  let p0 : Fin (a (0 : Fin 2).castSucc * a (0 : Fin 2).castSucc) :=
    finProdFinEquiv (⟨0, by decide⟩, ⟨0, by decide⟩)
  let q1 : Fin (a (0 : Fin 2).succ * a (0 : Fin 2).succ) :=
    finProdFinEquiv (⟨0, by decide⟩, ⟨1, by decide⟩)
  refine ⟨a, inferInstance, inferInstance, rfl, rfl, F, 0, p0, 2, q1, ?_⟩
  have hp0 : finProdFinEquiv.symm p0 = (⟨0, by decide⟩, ⟨0, by decide⟩) :=
    Equiv.symm_apply_apply _ _
  have hq1 : finProdFinEquiv.symm q1 = (⟨0, by decide⟩, ⟨1, by decide⟩) :=
    Equiv.symm_apply_apply _ _
  have hval : (mpsPairTT Fℂ).cores 0 p0 2 q1 = ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
    rw [mpsPairTT_cores_apply, hp0, hq1]
    simp only [Fin.sum_univ_two, Fℂ, F, scaledPauli_apply]
    norm_num
  rw [hval]
  have him : (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I).im = 1 / Real.sqrt 2 := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, add_zero, mul_one]
  rw [him]
  positivity

end MPSPairTT

/-! ### 3. Orthonormal Hermitian bond basis and repaired real TT (`mpsRealTT`) -/

section RealTT

/-- Orthonormal Hermitian basis on `ℂ^{m × m}` indexed by `Fin (m * m)`:
diagonal real units `e_{u,u}`, symmetric real pairs `(1/√2)(e_{u,v} + e_{v,u})`, and skew
imaginary pairs `(I/√2)(e_{u,v} - e_{v,u})`. -/
noncomputable def hermBasisPair (m : ℕ) (u v : Fin m) : Matrix (Fin m) (Fin m) ℂ :=
  if u = v then Matrix.single u u 1
  else if u < v then ((1 / Real.sqrt 2 : ℝ) : ℂ) • (Matrix.single u v 1 + Matrix.single v u 1)
  else (Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) • (Matrix.single u v 1 - Matrix.single v u 1)

/-- Orthonormal Hermitian basis of `ℂ^{m × m}` indexed by `Fin (m * m)` via
`finProdFinEquiv.symm`. -/
noncomputable def hermBasis (m : ℕ) (p : Fin (m * m)) : Matrix (Fin m) (Fin m) ℂ :=
  hermBasisPair m (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Definitional expansion of `hermBasis`. -/
theorem hermBasis_def (m : ℕ) (p : Fin (m * m)) :
    hermBasis m p = hermBasisPair m (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := by
  rfl

/-- For `m = 1`, the unique `hermBasis` element is the `1 × 1` identity matrix. -/
theorem hermBasis_one (p : Fin (1 * 1)) : hermBasis 1 p = 1 := by
  have hp : p = 0 := Fin.ext (by omega)
  subst hp
  have hs : finProdFinEquiv.symm (0 : Fin (1 * 1)) = (0, 0) := by decide
  rw [hermBasis_def, hs, hermBasisPair]
  simp only [↓reduceIte]
  ext a b
  have ha : a = 0 := Fin.ext (by omega)
  have hb : b = 0 := Fin.ext (by omega)
  subst ha; subst hb
  simp

private lemma star_single_one {m : ℕ} (u v a b : Fin m) :
    star (Matrix.single u v (1 : ℂ) b a) = Matrix.single v u (1 : ℂ) a b := by
  simp [Matrix.single_apply, and_comm]

/-- Every `hermBasis m p` is Hermitian. -/
theorem isHermitian_hermBasis (m : ℕ) (p : Fin (m * m)) : (hermBasis m p).IsHermitian := by
  rw [hermBasis_def]
  generalize (finProdFinEquiv.symm p).1 = u
  generalize (finProdFinEquiv.symm p).2 = v
  dsimp only [hermBasisPair]
  by_cases huv : u = v
  · subst huv; ext a b; simp [conjTranspose_apply, star_single_one]
  · by_cases hlt : u < v
    · simp only [eq_false huv, eq_true hlt, ↓reduceIte]
      ext a b
      simp only [conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, star_add,
        star_mul', Complex.star_def, Complex.conj_ofReal, star_single_one]
      ring
    · simp only [eq_false huv, eq_false hlt, ↓reduceIte]
      ext a b
      simp only [conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_sub,
        star_mul', star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
        star_single_one]
      ring

private lemma hermBasisPair_single_apply {m : ℕ} (u v a b : Fin m) :
    hermBasisPair m u v a b =
      if u = v then (if u = a ∧ v = b then 1 else 0)
      else if u < v then ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((if u = a ∧ v = b then 1 else 0) + (if v = a ∧ u = b then 1 else 0))
      else (Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) *
        ((if u = a ∧ v = b then 1 else 0) - (if v = a ∧ u = b then 1 else 0)) := by
  dsimp only [hermBasisPair]
  by_cases huv : u = v <;> [simp [huv, Matrix.single_apply];
    by_cases hlt : u < v <;> simp [huv, hlt, Matrix.single_apply]]

private lemma sum_hermBasisPair_offdiag {m : ℕ} {a b c d : Fin m} (hab : a < b) :
    (∑ u : Fin m, ∑ v : Fin m, hermBasisPair m u v a b * hermBasisPair m u v d c) =
      if a = c ∧ b = d then 1 else 0 := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hhalf : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
    rw [← mul_inv, hs2]; norm_num
  have hihalf : (Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) *
      (Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) = -(1 / 2) := by
    rw [div_mul_div_comm, Complex.I_mul_I, hs2]; ring
  have hpair : ∀ u v : Fin m, (u, v) ≠ (a, b) → (u, v) ≠ (b, a) →
      hermBasisPair m u v a b * hermBasisPair m u v d c = 0 := by
    intro u v h1 h2
    have h0 : hermBasisPair m u v a b = 0 := by
      rw [hermBasisPair_single_apply]
      have hn1 : ¬ (u = a ∧ v = b) := fun h ↦ h1 (Prod.ext h.1 h.2)
      have hn2 : ¬ (v = a ∧ u = b) := fun h ↦ h2 (Prod.ext h.2 h.1)
      by_cases huv : u = v
      · subst huv
        have hfalse : ¬ (u = a ∧ u = b) := fun h ↦ hab.ne (h.1.symm.trans h.2)
        simp [hfalse]
      · by_cases hlt : u < v <;> simp [huv, hlt, hn1, hn2]
    rw [h0, zero_mul]
  rw [← Fintype.sum_prod_type']
  have hsub : {(a, b), (b, a)} ⊆ (Finset.univ : Finset (Fin m × Fin m)) := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun ⟨u, v⟩ _ hnot ↦ hpair u v
    (fun h ↦ hnot (by simp [h])) (fun h ↦ hnot (by simp [h])))]
  rw [Finset.sum_pair (by intro h; exact hab.ne (congrArg Prod.fst h))]
  have hnot_lt : ¬ b < a := not_lt.mpr hab.le
  have hne_ab : a ≠ b := hab.ne
  have hne_ba : b ≠ a := hab.ne'
  simp only [hermBasisPair_single_apply, eq_false hne_ab, eq_true hab, eq_false hne_ba,
    eq_false hnot_lt, ↓reduceIte]
  by_cases h1 : d = a ∧ c = b
  · rcases h1 with ⟨rfl, rfl⟩
    simp only [eq_false hne_ab, eq_false hne_ba, and_self, ↓reduceIte, one_div, ofReal_inv]
    linear_combination hhalf + hihalf
  · by_cases h2 : d = b ∧ c = a
    · rcases h2 with ⟨rfl, rfl⟩
      simp only [eq_false hne_ab, eq_false hne_ba, and_self, ↓reduceIte, one_div, ofReal_inv]
      linear_combination hhalf - hihalf
    · have h1' : ¬ (a = d ∧ b = c) := fun h ↦ h1 ⟨h.1.symm, h.2.symm⟩
      have h2' : ¬ (b = d ∧ a = c) := fun h ↦ h2 ⟨h.1.symm, h.2.symm⟩
      have h3' : ¬ (a = c ∧ b = d) := fun h ↦ h2 ⟨h.2.symm, h.1.symm⟩
      simp [h1', h2', h3']

/-- Completeness / resolution of the identity for `hermBasis`:
`∑ p, hermBasis m p a b * hermBasis m p d c = δ_{a,c} δ_{b,d}`. -/
theorem sum_hermBasis_mul_eq_ite (m : ℕ) (a b c d : Fin m) :
    ∑ p : Fin (m * m), hermBasis m p a b * hermBasis m p d c =
      if a = c ∧ b = d then 1 else 0 := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [hermBasis_def, Equiv.symm_apply_apply]
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact sum_hermBasisPair_offdiag hab
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · simp [hermBasisPair_single_apply, and_comm]
      · intro v _ hva
        rw [hermBasisPair_single_apply]
        by_cases huv : a = v
        · exact False.elim (hva huv.symm)
        · by_cases hlt : a < v <;> simp [huv, hlt, hva]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    · intro u _ hua
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have h0 : hermBasisPair m u v a a = 0 := by
        rw [hermBasisPair_single_apply]
        by_cases huv : u = v
        · subst huv; simp [hua]
        · by_cases hlt : u < v <;> simp [huv, hlt, hua]
      rw [h0, zero_mul]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  · have hswap := sum_hermBasisPair_offdiag (a := b) (b := a) (c := d) (d := c) hba
    have hconj_sum :
        (∑ u : Fin m, ∑ v : Fin m, hermBasisPair m u v a b * hermBasisPair m u v d c) =
          star (∑ u : Fin m, ∑ v : Fin m,
            hermBasisPair m u v b a * hermBasisPair m u v c d) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [star_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [star_mul']
      let p : Fin (m * m) := finProdFinEquiv (u, v)
      have hh : (hermBasis m p).IsHermitian := isHermitian_hermBasis m p
      have h1 : star (hermBasisPair m u v b a) = hermBasisPair m u v a b := by
        have hp1 := congrFun₂ hh.eq a b
        simpa [p, hermBasis_def, conjTranspose_apply] using hp1
      have h2 : star (hermBasisPair m u v c d) = hermBasisPair m u v d c := by
        have hp2 := congrFun₂ hh.eq d c
        simpa [p, hermBasis_def, conjTranspose_apply] using hp2
      rw [h1, h2, mul_comm]
    rw [hconj_sum, hswap]
    by_cases h1 : b = d ∧ a = c
    · simp [h1.1, h1.2]
    · have h2 : ¬ (a = c ∧ b = d) := fun h ↦ h1 ⟨h.2, h.1⟩
      simp [h1, h2]

private lemma hermBasis_zero_of_eq_one {m : ℕ} [NeZero m] (hm : m = 1)
    (q r : Fin (m * m)) :
    hermBasis m q (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 = 1 := by
  have hq : q.1 = 0 := by have h := lt_of_lt_of_eq q.2 (by rw [hm]); omega
  have hr : r.1 = 0 := by have h := lt_of_lt_of_eq r.2 (by rw [hm]); omega
  obtain ⟨hr1, hr2⟩ := finProdFinEquiv_symm_zero_of_val r hr
  obtain ⟨hq1, hq2⟩ := finProdFinEquiv_symm_zero_of_val q hq
  rw [hr1, hr2, hermBasis_def, hq1, hq2, hermBasisPair]
  simp

private noncomputable def mpsHermTT {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) :
    TensorTrain.TTDecomposition n (fun _ ↦ 4) (fun k ↦ a k * a k) ℂ where
  cores k p i q :=
    ∑ r₁ : Fin (a k.castSucc) × Fin (a k.castSucc),
      ∑ r₂ : Fin (a k.succ) × Fin (a k.succ),
        hermBasis (a k.castSucc) p r₁.2 r₁.1 *
          (mpsPairTT F).cores k (finProdFinEquiv r₁) i (finProdFinEquiv r₂) *
          hermBasis (a k.succ) q r₂.1 r₂.2

private lemma mpsHermTT_cores_im_eq_zero {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (k : Fin n)
    (p : Fin (a k.castSucc * a k.castSucc)) (i : Fin 4)
    (q : Fin (a k.succ * a k.succ)) :
    ((mpsHermTT F).cores k p i q).im = 0 := by
  have hstar : star ((mpsHermTT F).cores k p i q) = (mpsHermTT F).cores k p i q := by
    have hpair (r₁ : Fin (a k.castSucc) × Fin (a k.castSucc))
        (r₂ : Fin (a k.succ) × Fin (a k.succ)) :
        (mpsPairTT F).cores k (finProdFinEquiv r₁) i (finProdFinEquiv r₂) =
          ∑ j : Fin 2, ∑ j' : Fin 2,
            scaledPauli i j' j * F.cores k r₁.1 j r₂.1 * star (F.cores k r₁.2 j' r₂.2) := by
      simp [mpsPairTT_cores_apply]
    dsimp only [mpsHermTT]
    simp_rw [hpair, Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
    let eR1 : (Fin (a k.castSucc) × Fin (a k.castSucc)) ≃
        (Fin (a k.castSucc) × Fin (a k.castSucc)) := Equiv.prodComm _ _
    let eR2 : (Fin (a k.succ) × Fin (a k.succ)) ≃
        (Fin (a k.succ) × Fin (a k.succ)) := Equiv.prodComm _ _
    refine Fintype.sum_equiv eR1 _ _ fun ⟨γ₁, γ₂⟩ ↦ ?_
    refine Fintype.sum_equiv eR2 _ _ fun ⟨δ₁, δ₂⟩ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    have hH1 := congrFun₂ (isHermitian_hermBasis (a k.castSucc) p).eq γ₁ γ₂
    have hH2 := congrFun₂ (isHermitian_hermBasis (a k.succ) q).eq δ₂ δ₁
    have hS := congrFun₂ (isHermitian_scaledPauli i).eq j' j
    simp only [conjTranspose_apply] at hH1 hH2 hS
    simp only [eR1, eR2, Equiv.prodComm_apply, Prod.swap_prod_mk]
    rw [hH1, hH2, hS, star_star]
    ring
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Real-valued tensor-train cores for the Pauli coefficient tensor of `|ψ⟩⟨ψ|` for any
(possibly complex) MPS `F`, constructed via the Hermitian bond-basis unitary gauge change
(`hermBasis`). This repairs the complex-core failure of `mpsPairTT` (`sn-article.tex:386`). -/
noncomputable def mpsRealTT {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) :
    TensorTrain.TTDecomposition n (fun _ ↦ 4) (fun k ↦ a k * a k) ℝ where
  cores k p i q := ((mpsHermTT F).cores k p i q).re

/-- Definitional entrywise expansion of `mpsRealTT`. -/
theorem mpsRealTT_cores_apply {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (k : Fin n)
    (p : Fin (a k.castSucc * a k.castSucc)) (i : Fin 4) (q : Fin (a k.succ * a k.succ)) :
    (mpsRealTT F).cores k p i q =
      (∑ r₁ : Fin (a k.castSucc) × Fin (a k.castSucc),
        ∑ r₂ : Fin (a k.succ) × Fin (a k.succ),
          hermBasis (a k.castSucc) p r₁.2 r₁.1 *
            (mpsPairTT F).cores k (finProdFinEquiv r₁) i (finProdFinEquiv r₂) *
            hermBasis (a k.succ) q r₂.1 r₂.2).re := by rfl

private lemma mpsRealTT_cores_apply_herm {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (k : Fin n)
    (p : Fin (a k.castSucc * a k.castSucc)) (i : Fin 4) (q : Fin (a k.succ * a k.succ)) :
    (mpsRealTT F).cores k p i q = ((mpsHermTT F).cores k p i q).re := by rfl

private lemma mpsRealTT_prefixMat_cast {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ)
    (c : ℕ) (hc : c ≤ n) (i : Fin n → Fin 4)
    (p0 : Fin (a 0 * a 0))
    (q : Fin (a ⟨c, Nat.lt_succ_of_le hc⟩ * a ⟨c, Nat.lt_succ_of_le hc⟩)) :
    (((mpsRealTT F).prefixMat c hc i p0 q : ℝ) : ℂ) =
      (mpsHermTT F).prefixMat c hc i p0 q := by
  induction c with
  | zero =>
    rw [TensorTrain.TTDecomposition.prefixMat_zero, TensorTrain.TTDecomposition.prefixMat_zero]
    suffices ∀ q0 : Fin (a 0 * a 0),
        (((1 : Matrix (Fin (a 0 * a 0)) (Fin (a 0 * a 0)) ℝ) p0 q0 : ℝ) : ℂ) =
          (1 : Matrix (Fin (a 0 * a 0)) (Fin (a 0 * a 0)) ℂ) p0 q0 from this q
    intro q0; rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  | succ c ih =>
    have hc_le : c ≤ n := Nat.le_of_succ_le hc
    have hmulL : (mpsRealTT F).prefixMat (c + 1) hc i p0 q =
        ∑ p, (mpsRealTT F).prefixMat c hc_le i p0 p *
          (mpsRealTT F).slice ⟨c, hc⟩ (i ⟨c, hc⟩) p q := by
      rw [TensorTrain.TTDecomposition.prefixMat_succ]; exact Matrix.mul_apply
    have hmulR : (mpsHermTT F).prefixMat (c + 1) hc i p0 q =
        ∑ p, (mpsHermTT F).prefixMat c hc_le i p0 p *
          (mpsHermTT F).slice ⟨c, hc⟩ (i ⟨c, hc⟩) p q := by
      rw [TensorTrain.TTDecomposition.prefixMat_succ]; exact Matrix.mul_apply
    rw [hmulL, hmulR, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Complex.ofReal_mul, ih hc_le p]
    congr 1
    simp only [TensorTrain.TTDecomposition.slice_apply, mpsRealTT_cores_apply_herm]
    exact Complex.ext rfl (mpsHermTT_cores_im_eq_zero F ⟨c, hc⟩ p (i ⟨c, hc⟩) q).symm

private lemma sum_hermBasis_collapse {m m' : ℕ} (P : Fin (m * m) → ℂ)
    (G : (Fin m × Fin m) → (Fin m' × Fin m') → ℂ) (q : Fin (m' * m')) :
    (∑ p : Fin (m * m),
      (∑ r : Fin (m * m),
        P r * hermBasis m p (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) *
      (∑ r₁ : Fin m × Fin m, ∑ r₂ : Fin m' × Fin m',
        hermBasis m p r₁.2 r₁.1 * G r₁ r₂ * hermBasis m' q r₂.1 r₂.2)) =
    ∑ r₂ : Fin (m' * m'),
      (∑ r : Fin (m * m), P r * G (finProdFinEquiv.symm r) (finProdFinEquiv.symm r₂)) *
        hermBasis m' q (finProdFinEquiv.symm r₂).1 (finProdFinEquiv.symm r₂).2 := by
  have hswap :
      (∑ p : Fin (m * m),
        (∑ r : Fin (m * m),
          P r * hermBasis m p (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) *
        (∑ r₁ : Fin m × Fin m, ∑ r₂ : Fin m' × Fin m',
          hermBasis m p r₁.2 r₁.1 * G r₁ r₂ * hermBasis m' q r₂.1 r₂.2)) =
      ∑ r : Fin (m * m), ∑ r₁ : Fin m × Fin m, ∑ r₂ : Fin m' × Fin m',
        (∑ p : Fin (m * m),
          hermBasis m p (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 *
            hermBasis m p r₁.2 r₁.1) *
          (P r * G r₁ r₂ * hermBasis m' q r₂.1 r₂.2) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hswap]
  have hcoll : ∀ r : Fin (m * m),
      (∑ r₁ : Fin m × Fin m, ∑ r₂ : Fin m' × Fin m',
        (∑ p : Fin (m * m),
          hermBasis m p (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 *
            hermBasis m p r₁.2 r₁.1) *
          (P r * G r₁ r₂ * hermBasis m' q r₂.1 r₂.2)) =
      ∑ r₂ : Fin m' × Fin m',
        (P r * G (finProdFinEquiv.symm r) r₂) * hermBasis m' q r₂.1 r₂.2 := by
    intro r; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [Finset.sum_eq_single (finProdFinEquiv.symm r)]
    · rw [sum_hermBasis_mul_eq_ite, ite_eq_left ⟨rfl, rfl⟩, one_mul]
    · intro r₁ _ hr₁
      have hnot : ¬ ((finProdFinEquiv.symm r).1 = r₁.1 ∧
          (finProdFinEquiv.symm r).2 = r₁.2) := fun h ↦ hr₁ (Prod.ext h.1.symm h.2.symm)
      rw [sum_hermBasis_mul_eq_ite, ite_eq_right hnot, zero_mul]
    · intro hr; exact False.elim (hr (Finset.mem_univ _))
  simp_rw [hcoll]
  have hr2 : ∀ r : Fin (m * m),
      (∑ r₂ : Fin m' × Fin m',
        P r * G (finProdFinEquiv.symm r) r₂ * hermBasis m' q r₂.1 r₂.2) =
      ∑ r₂ : Fin (m' * m'),
        (P r * G (finProdFinEquiv.symm r) (finProdFinEquiv.symm r₂)) *
          hermBasis m' q (finProdFinEquiv.symm r₂).1 (finProdFinEquiv.symm r₂).2 := by
    intro r; rw [← finProdFinEquiv.sum_comp]
    exact Finset.sum_congr rfl fun r₂ _ ↦ by simp only [Equiv.symm_apply_apply]
  simp_rw [hr2]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r₂ _ ↦ (Finset.sum_mul _ _ _).symm

private lemma mpsHermTT_prefixMat_eq {n : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] (ha0 : a 0 = 1)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (c : ℕ) (hc : c ≤ n)
    (i : Fin n → Fin 4)
    (q : Fin (a ⟨c, Nat.lt_succ_of_le hc⟩ * a ⟨c, Nat.lt_succ_of_le hc⟩)) :
    (mpsHermTT F).prefixMat c hc i
        ⟨0, Nat.mul_pos (NeZero.pos (a 0)) (NeZero.pos (a 0))⟩ q =
      ∑ r : Fin (a ⟨c, Nat.lt_succ_of_le hc⟩ * a ⟨c, Nat.lt_succ_of_le hc⟩),
        (mpsPairTT F).prefixMat c hc i
            ⟨0, Nat.mul_pos (NeZero.pos (a 0)) (NeZero.pos (a 0))⟩ r *
          hermBasis (a ⟨c, Nat.lt_succ_of_le hc⟩) q
            (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 := by
  induction c with
  | zero =>
    have ha0' : a ⟨0, Nat.lt_succ_of_le hc⟩ = 1 := ha0
    have : NeZero (a ⟨0, Nat.lt_succ_of_le hc⟩) := ‹NeZero (a 0)›
    let z : Fin (a ⟨0, Nat.lt_succ_of_le hc⟩ * a ⟨0, Nat.lt_succ_of_le hc⟩) :=
      ⟨0, Nat.mul_pos (NeZero.pos (a 0)) (NeZero.pos (a 0))⟩
    have hr_val : ∀ r : Fin (a ⟨0, Nat.lt_succ_of_le hc⟩ * a ⟨0, Nat.lt_succ_of_le hc⟩),
        r.1 = 0 := fun r ↦ by have h := lt_of_lt_of_eq r.2 (by rw [ha0']); omega
    have hq : q = z := Fin.ext (hr_val q)
    simp_rw [TensorTrain.TTDecomposition.prefixMat_zero]; rw [hq, Finset.sum_eq_single z]
    · rw [Matrix.one_apply_eq z, one_mul, hermBasis_zero_of_eq_one ha0' z z]
    · intro r _ hr; exact False.elim (hr (Fin.ext (hr_val r)))
    · intro h; exact False.elim (h (Finset.mem_univ _))
  | succ c ih =>
    have hc_le : c ≤ n := Nat.le_of_succ_le hc
    rw [TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_succ]
    conv_lhs => rw [Matrix.mul_apply]
    conv_rhs => arg 2; ext r₂; rw [Matrix.mul_apply]
    simp_rw [ih hc_le, TensorTrain.TTDecomposition.slice_apply]
    dsimp only [mpsHermTT]
    refine (sum_hermBasis_collapse
      (fun r ↦ (mpsPairTT F).prefixMat c hc_le i
        ⟨0, Nat.mul_pos (NeZero.pos (a 0)) (NeZero.pos (a 0))⟩ r)
      (fun r₁ r₂ ↦ (mpsPairTT F).cores ⟨c, hc⟩ (finProdFinEquiv r₁) (i ⟨c, hc⟩)
        (finProdFinEquiv r₂)) q).trans ?_
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ by simp only [Equiv.apply_symm_apply]

/-- Evaluating the real TT `mpsRealTT F` exactly recovers `coeffTensor (ketbra F.eval)`. -/
theorem mpsRealTT_eval {n : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] [NeZero (a (Fin.last n))]
    (ha0 : a 0 = 1) (han : a (Fin.last n) = 1)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n → Fin 4) :
    (mpsRealTT F).eval i = coeffTensor (ketbra F.eval) i := by
  apply Complex.ofReal_injective
  have han' : a ⟨n, Nat.lt_succ_of_le le_rfl⟩ = 1 := han
  have : NeZero (a ⟨n, Nat.lt_succ_of_le le_rfl⟩) := ‹NeZero (a (Fin.last n))›
  let z0 : Fin (a 0 * a 0) := ⟨0, Nat.mul_pos (NeZero.pos (a 0)) (NeZero.pos (a 0))⟩
  let zN : Fin (a ⟨n, Nat.lt_succ_of_le le_rfl⟩ * a ⟨n, Nat.lt_succ_of_le le_rfl⟩) :=
    ⟨0, Nat.mul_pos (NeZero.pos (a (Fin.last n))) (NeZero.pos (a (Fin.last n)))⟩
  have hsum_last :
      (∑ r : Fin (a ⟨n, Nat.lt_succ_of_le le_rfl⟩ * a ⟨n, Nat.lt_succ_of_le le_rfl⟩),
        (mpsPairTT F).prefixMat n le_rfl i z0 r * hermBasis (a ⟨n, Nat.lt_succ_of_le le_rfl⟩)
          zN (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) = (mpsPairTT F).eval i := by
    rw [Finset.sum_eq_single zN]
    · rw [hermBasis_zero_of_eq_one han' zN zN, mul_one, TensorTrain.TTDecomposition.eval_def]; rfl
    · intro r _ hr; exfalso; apply hr; ext; dsimp [zN]
      have hr2 := lt_of_lt_of_eq r.2 (by rw [han']); omega
    · intro h; exact False.elim (h (Finset.mem_univ _))
  calc (((mpsRealTT F).eval i : ℝ) : ℂ)
      = (((mpsRealTT F).prefixMat n le_rfl i z0 zN : ℝ) : ℂ) := by
          rw [TensorTrain.TTDecomposition.eval_def]; rfl
    _ = (mpsHermTT F).prefixMat n le_rfl i z0 zN := mpsRealTT_prefixMat_cast F n le_rfl i z0 zN
    _ = (mpsPairTT F).eval i := (mpsHermTT_prefixMat_eq ha0 F n le_rfl i zN).trans hsum_last
    _ = (coeffTensor (ketbra F.eval) i : ℂ) := mpsPairTT_eval ha0 han F i

end RealTT

end Papers.arxiv_2512_03333
