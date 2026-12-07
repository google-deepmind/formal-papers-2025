module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Rahimi, Babak H. Khalaj, Mohammad Ali
   Maddah-Ali, "\texttt{Range-Arithmetic}: Verifiable Deep Learning Inference on an Untrusted
   Party", arXiv:2505.17623, https://arxiv.org/abs/2505.17623. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Interactive.Sumcheck
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2505_17623.MultilinearAndSchwartzZippel
public import Papers.arxiv_2505_17623.SymmetricField
public import Papers.arxiv_2505_17623.VectorCommitAndBulletproofs
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Verifiable Matrix Multiplication and Concatenated Rounding

Formalizes Section 3.1.1 (Equations (2)–(4)), Section 3.1.3 (concatenation of
matrix multiplication and rounding, Algorithm 1), and the oracle-evaluation sum-check protocol
(Algorithm 4, `main.tex:632-667`; the dual-PolyCommit Algorithm 5 is formalized in
`MatMulProtocol.lean`) of `arXiv:2505.17623`.

Directly reuses `Cslib.BitString.multilinearExtension` and `Cslib.Interactive.Sumcheck`
(`proof_complete`, `proof_sound`) from `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2505_17623.bitsToFin`: big-endian binary bijection `(Fin d → Bool) ≃ Fin (2^d)`
  matching `main.tex:356` (`f_A([0,0], [1,0]) = a_{0,2}`).
* `Papers.arxiv_2505_17623.matrixFunc`, `Papers.arxiv_2505_17623.matrixMLE`: Boolean-hypercube
  matrix encoding `f_A` and its multilinear extension `ã`.
* `Papers.arxiv_2505_17623.matMulSumPoly`, `Papers.arxiv_2505_17623.matMulGamma`: the
  multilinear RHS of Equation (3) and the degree-2 sum-check summand
  `γ(ℓ) = ã(r₁, ℓ) · b̃(ℓ, r₂)` (`main.tex:373-383`).
* `Papers.arxiv_2505_17623.matrixRoundOp`, `Papers.arxiv_2505_17623.matrixIntCast`: entrywise
  fixed-point rounding and `ZMod p` reduction for integer matrices.

## Main results

* `Papers.arxiv_2505_17623.matrixMul_iff_matrixFunc_sum`: Equation (2) (`main.tex:360`).
* `Papers.arxiv_2505_17623.matrixMul_iff_mle_eq`: Equation (3) (`main.tex:373`).
* `Papers.arxiv_2505_17623.matrixMul_random_eval_complete`,
  `Papers.arxiv_2505_17623.matrixMul_random_eval_sound`,
  `Papers.arxiv_2505_17623.matrixMul_random_eval_detect_ge`: Equation (4) (`main.tex:377-381`).
* `Papers.arxiv_2505_17623.matMul_sumcheck_complete`,
  `Papers.arxiv_2505_17623.matMul_sumcheck_sound`: completeness and `2 ℓ_m / |F|` soundness of
  Algorithm 4 (oracle-evaluation sum-check) via `Cslib.Interactive.Sumcheck`.
* `Papers.arxiv_2505_17623.algorithm1_error_commit_eq`,
  `Papers.arxiv_2505_17623.algorithm1_output_commit_eq`,
  `Papers.arxiv_2505_17623.algorithm1_matmul_rounding_correctness`: Algorithm 1 end-to-end
  homomorphic commitment shift identities and fixed-point rounding soundness (`main.tex:406-461`).
-/

public section

namespace Papers.arxiv_2505_17623

open MvPolynomial Cslib.BitString Cslib.Interactive
open scoped ENNReal

/-! ### Binary Indexing of Power-of-Two Dimensions -/

/-- Little-endian binary encoding `(Fin d → Bool) → Fin (2^d)`. -/
@[expose] def bitsToFinLE : ∀ {d : ℕ}, (Fin d → Bool) → Fin (2 ^ d)
  | 0, _ => ⟨0, by decide⟩
  | d + 1, b =>
    let rest := bitsToFinLE (Fin.tail b)
    ⟨(if b 0 then 1 else 0) + 2 * rest.val, by
      have := rest.isLt
      rw [pow_succ']
      split_ifs <;> omega⟩

/-- Little-endian binary decoding `Fin (2^d) → (Fin d → Bool)`. -/
@[expose] def finToBitsLE : ∀ {d : ℕ}, Fin (2 ^ d) → (Fin d → Bool)
  | 0, _ => Fin.elim0
  | d + 1, n =>
    Fin.cons (decide (n.val % 2 = 1))
      (finToBitsLE ⟨n.val / 2, by
        have hlt : n.val < 2 * 2 ^ d := by simpa [pow_succ'] using n.isLt
        omega⟩)

/-- `finToBitsLE` is a left inverse of `bitsToFinLE`. -/
theorem finToBitsLE_bitsToFinLE :
    ∀ {d : ℕ} (b : Fin d → Bool), finToBitsLE (bitsToFinLE b) = b
  | 0, b => funext fun i => Fin.elim0 i
  | d + 1, b => by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [finToBitsLE, bitsToFinLE, Fin.cons_zero]
      by_cases h0 : b 0 = true
      · simp [h0, Nat.add_mul_mod_self_left]
      · simp [h0, Nat.mul_mod_right]
    · simp only [finToBitsLE, bitsToFinLE, Fin.cons_succ]
      have hdiv :
          ((if b 0 then 1 else 0) + 2 * (bitsToFinLE (Fin.tail b)).val) / 2 =
            (bitsToFinLE (Fin.tail b)).val := by
        cases b 0
        · simp
        · simp; omega
      have hfin :
          (⟨((if b 0 then 1 else 0) + 2 * (bitsToFinLE (Fin.tail b)).val) / 2,
              by rw [hdiv]; exact (bitsToFinLE (Fin.tail b)).isLt⟩ : Fin (2 ^ d)) =
            bitsToFinLE (Fin.tail b) := Fin.ext hdiv
      rw [hfin, finToBitsLE_bitsToFinLE (Fin.tail b)]
      rfl

/-- `finToBitsLE` is a right inverse of `bitsToFinLE`. -/
theorem bitsToFinLE_finToBitsLE :
    ∀ {d : ℕ} (n : Fin (2 ^ d)), bitsToFinLE (finToBitsLE n) = n
  | 0, n => Fin.ext (by have := n.isLt; simp at this; omega)
  | d + 1, n => by
    apply Fin.ext
    simp only [bitsToFinLE, finToBitsLE, Fin.cons_zero, Fin.tail_cons]
    have hlt : n.val / 2 < 2 ^ d := by
      have h : n.val < 2 * 2 ^ d := by simpa [pow_succ'] using n.isLt
      omega
    have ih := congrArg Fin.val (bitsToFinLE_finToBitsLE (⟨n.val / 2, hlt⟩ : Fin (2 ^ d)))
    rw [ih]
    rcases Nat.mod_two_eq_zero_or_one n.val with h | h <;> simp [h] <;> omega

/-- Little-endian binary equivalence `(Fin d → Bool) ≃ Fin (2^d)`. -/
@[expose] def bitsToFinLEEquiv (d : ℕ) : (Fin d → Bool) ≃ Fin (2 ^ d) where
  toFun := bitsToFinLE
  invFun := finToBitsLE
  left_inv := finToBitsLE_bitsToFinLE
  right_inv := bitsToFinLE_finToBitsLE

/-- Big-endian binary equivalence `(Fin d → Bool) ≃ Fin (2^d)`, matching the paper's convention
`f_A([0, 0], [1, 0]) = a_{0, 2}` (`main.tex:356`). -/
@[expose] def bitsToFin (d : ℕ) : (Fin d → Bool) ≃ Fin (2 ^ d) :=
  (Equiv.piCongrLeft' (fun _ => Bool) (Fin.revPerm (n := d))).trans (bitsToFinLEEquiv d)

/-! ### Section 3.1.1: Matrix Multilinear Extensions and Equations (2)–(4) -/

/-- Boolean-hypercube representation `f_A : {0, 1}^{ℓn} × {0, 1}^{ℓm} → F` of a
`2^{ℓn} × 2^{ℓm}` matrix `A` (`main.tex:354-357`). -/
@[expose] def matrixFunc {ℓn ℓm : ℕ} {F : Type*}
    (A : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F) : (Fin ℓn ⊕ Fin ℓm → Bool) → F :=
  fun x => A (bitsToFin ℓn (x ∘ Sum.inl)) (bitsToFin ℓm (x ∘ Sum.inr))

/-- Multilinear extension `ã : MvPolynomial (Fin ℓn ⊕ Fin ℓm) F` of `matrixFunc A`
(`main.tex:370`). -/
noncomputable abbrev matrixMLE {ℓn ℓm : ℕ} {F : Type*} [CommRing F]
    (A : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F) : MvPolynomial (Fin ℓn ⊕ Fin ℓm) F :=
  mle (matrixFunc A)

/-- Entrywise evaluation lemma for `matrixFunc`. -/
theorem matrixFunc_apply {ℓn ℓm : ℕ} {F : Type*}
    (A : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F) (x : Fin ℓn ⊕ Fin ℓm → Bool) :
    matrixFunc A x = A (bitsToFin ℓn (x ∘ Sum.inl)) (bitsToFin ℓm (x ∘ Sum.inr)) := rfl

/-- Definitional unfolding lemma for `matrixMLE`. -/
theorem matrixMLE_def {ℓn ℓm : ℕ} {F : Type*} [CommRing F]
    (A : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F) :
    matrixMLE A = mle (matrixFunc A) := rfl

/-- **Equation (2) (`main.tex:360`)**: matrix multiplication `C = A * B` is equivalent to the
Boolean-hypercube sum identity `f_C(i, j) = ∑_ℓ f_A(i, ℓ) * f_B(ℓ, j)`. -/
theorem matrixMul_iff_matrixFunc_sum {ℓn ℓm ℓk : ℕ} {F : Type*} [CommRing F]
    (A : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F)
    (B : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F)
    (C : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) F) :
    C = A * B ↔
      ∀ (i : Fin ℓn → Bool) (j : Fin ℓk → Bool),
        matrixFunc C (Sum.elim i j) =
          ∑ l : Fin ℓm → Bool,
            matrixFunc A (Sum.elim i l) * matrixFunc B (Sum.elim l j) := by
  constructor
  · intro hC i j
    subst hC
    simp only [matrixFunc, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mul_apply]
    exact (Fintype.sum_equiv (bitsToFin ℓm) _ _ fun _ => rfl).symm
  · intro hsum
    ext row col
    have h := hsum ((bitsToFin ℓn).symm row) ((bitsToFin ℓk).symm col)
    simp only [matrixFunc, Sum.elim_comp_inl, Sum.elim_comp_inr, Equiv.apply_symm_apply] at h
    rw [h, Matrix.mul_apply]
    exact Fintype.sum_equiv (bitsToFin ℓm) _ _ fun _ => rfl

/-- Factorization of an indicator polynomial on a sum index `ι ⊕ κ`. -/
theorem eval_indicatorPoly_sum {ι κ F : Type*} [CommRing F] [Fintype ι] [Fintype κ]
    (a : ι → Bool) (b : κ → Bool) (x : ι → F) (y : κ → F) :
    MvPolynomial.eval (Sum.elim x y) (indicatorPoly (Sum.elim a b) : MvPolynomial (ι ⊕ κ) F) =
      MvPolynomial.eval x (indicatorPoly a : MvPolynomial ι F) *
        MvPolynomial.eval y (indicatorPoly b : MvPolynomial κ F) := by
  simp only [eval_indicatorPoly_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- Evaluating `matrixMLE A` at `(r₁, bitPoint l)` collapses the second coordinate sum to the
single slice `l`. -/
theorem eval_matrixMLE_right_bitPoint {ℓn ℓm : ℕ} {F : Type*} [CommRing F]
    (A : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F)
    (r₁ : Fin ℓn → F) (l : Fin ℓm → Bool) :
    MvPolynomial.eval (Sum.elim r₁ (bitPoint l)) (matrixMLE A) =
      ∑ i : Fin ℓn → Bool,
        A (bitsToFin ℓn i) (bitsToFin ℓm l) * MvPolynomial.eval r₁ (indicatorPoly i) := by
  rw [matrixMLE, eval_multilinearExtension_eq_sum]
  rw [Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin ℓn) (Fin ℓm) Bool) _
    (fun p => matrixFunc A (Sum.elim p.1 p.2) *
      MvPolynomial.eval (Sum.elim r₁ (bitPoint l)) (indicatorPoly (Sum.elim p.1 p.2)))
    (fun f => by
      have hf : Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) = f := by
        funext x; cases x <;> rfl
      simp [Equiv.sumArrowEquivProdArrow, hf])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single l]
  · simp [eval_indicatorPoly_sum, eval_indicatorPoly, matrixFunc]
  · intro l' _ hl'
    rw [eval_indicatorPoly_sum, eval_indicatorPoly, ite_eq_right (fun h => False.elim (hl' h)),
      mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ l) h

/-- Evaluating `matrixMLE B` at `(bitPoint l, r₂)` collapses the first coordinate sum to the
single slice `l`. -/
theorem eval_matrixMLE_left_bitPoint {ℓm ℓk : ℕ} {F : Type*} [CommRing F]
    (B : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F)
    (l : Fin ℓm → Bool) (r₂ : Fin ℓk → F) :
    MvPolynomial.eval (Sum.elim (bitPoint l) r₂) (matrixMLE B) =
      ∑ j : Fin ℓk → Bool,
        B (bitsToFin ℓm l) (bitsToFin ℓk j) * MvPolynomial.eval r₂ (indicatorPoly j) := by
  rw [matrixMLE, eval_multilinearExtension_eq_sum]
  rw [Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin ℓm) (Fin ℓk) Bool) _
    (fun p => matrixFunc B (Sum.elim p.1 p.2) *
      MvPolynomial.eval (Sum.elim (bitPoint l) r₂) (indicatorPoly (Sum.elim p.1 p.2)))
    (fun f => by
      have hf : Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) = f := by
        funext x; cases x <;> rfl
      simp [Equiv.sumArrowEquivProdArrow, hf])]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single l]
  · simp [eval_indicatorPoly_sum, eval_indicatorPoly, matrixFunc]
  · intro l' _ hl'
    rw [eval_indicatorPoly_sum, eval_indicatorPoly, ite_eq_right (fun h => False.elim (hl' h)),
      zero_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_univ l) h

/-- The formal multilinear polynomial `∑_{ℓ ∈ {0,1}^{ℓm}} ã(x, ℓ) · b̃(ℓ, y)` on the RHS of
Equation (3) (`main.tex:373-376`). -/
@[expose] noncomputable def matMulSumPoly {ℓn ℓm ℓk : ℕ} {F : Type*} [CommRing F]
    (A : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F)
    (B : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F) : MvPolynomial (Fin ℓn ⊕ Fin ℓk) F :=
  ∑ l : Fin ℓm → Bool,
    MvPolynomial.rename Sum.inl
      (mle fun i : Fin ℓn → Bool => A (bitsToFin ℓn i) (bitsToFin ℓm l)) *
    MvPolynomial.rename Sum.inr
      (mle fun j : Fin ℓk → Bool => B (bitsToFin ℓm l) (bitsToFin ℓk j))

/-- Evaluating `matMulSumPoly A B` at `(r₁, r₂)` equals
`∑_{ℓ ∈ {0,1}^{ℓm}} ã(r₁, ℓ) · b̃(ℓ, r₂)` (`main.tex:373`). -/
theorem eval_matMulSumPoly {ℓn ℓm ℓk : ℕ} {F : Type*} [CommRing F]
    (A : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F)
    (B : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F)
    (r₁ : Fin ℓn → F) (r₂ : Fin ℓk → F) :
    MvPolynomial.eval (Sum.elim r₁ r₂) (matMulSumPoly A B) =
      ∑ l : Fin ℓm → Bool,
        MvPolynomial.eval (Sum.elim r₁ (bitPoint l)) (matrixMLE A) *
          MvPolynomial.eval (Sum.elim (bitPoint l) r₂) (matrixMLE B) := by
  rw [matMulSumPoly, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, eval_rename, eval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr,
    eval_matrixMLE_right_bitPoint, eval_matrixMLE_left_bitPoint]
  simp only [eval_multilinearExtension_eq_sum]

/-- `matMulSumPoly A B` is multilinear in all `ℓn + ℓk` variables (`main.tex:376`). -/
theorem matMulSumPoly_isMultilinear {ℓn ℓm ℓk : ℕ} {F : Type*} [CommRing F]
    (A : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F)
    (B : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F) :
    IsMultilinear (matMulSumPoly A B) := by
  rw [isMultilinear_iff_degreeOf]
  intro v
  rw [matMulSumPoly]
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun l _ => ?_)
  refine (degreeOf_mul_le v _ _).trans ?_
  cases v with
  | inl a =>
    have hL :
        (MvPolynomial.rename (Sum.inl : Fin ℓn → Fin ℓn ⊕ Fin ℓk)
          (mle fun i => A (bitsToFin ℓn i) (bitsToFin ℓm l))).degreeOf (Sum.inl a) ≤ 1 := by
      rw [degreeOf_rename_of_injective Sum.inl_injective]
      exact isMultilinear_iff_degreeOf.mp (multilinearExtension_mem_restrictDegree _) a
    have hR :
        (MvPolynomial.rename (Sum.inr : Fin ℓk → Fin ℓn ⊕ Fin ℓk)
          (mle fun j => B (bitsToFin ℓm l) (bitsToFin ℓk j))).degreeOf (Sum.inl a) = 0 := by
      by_contra hne
      obtain ⟨_, _, habs⟩ := MvPolynomial.mem_vars_rename _ _
        (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne)
      exact Sum.inr_ne_inl habs
    omega
  | inr b =>
    have hL :
        (MvPolynomial.rename (Sum.inl : Fin ℓn → Fin ℓn ⊕ Fin ℓk)
          (mle fun i => A (bitsToFin ℓn i) (bitsToFin ℓm l))).degreeOf (Sum.inr b) = 0 := by
      by_contra hne
      obtain ⟨_, _, habs⟩ := MvPolynomial.mem_vars_rename _ _
        (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne)
      exact Sum.inl_ne_inr habs
    have hR :
        (MvPolynomial.rename (Sum.inr : Fin ℓk → Fin ℓn ⊕ Fin ℓk)
          (mle fun j => B (bitsToFin ℓm l) (bitsToFin ℓk j))).degreeOf (Sum.inr b) ≤ 1 := by
      rw [degreeOf_rename_of_injective Sum.inr_injective]
      exact isMultilinear_iff_degreeOf.mp (multilinearExtension_mem_restrictDegree _) b
    omega

/-- **Equation (3) (`main.tex:373-376`)**: over an integral domain `F`,
`C = A * B` iff the multilinear polynomials `matrixMLE C` and `matMulSumPoly A B` are equal. -/
theorem matrixMul_iff_mle_eq {ℓn ℓm ℓk : ℕ} {F : Type*} [CommRing F] [IsDomain F]
    (A : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F)
    (B : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F)
    (C : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) F) :
    C = A * B ↔ matrixMLE C = matMulSumPoly A B := by
  rw [matrixMul_iff_matrixFunc_sum]
  constructor
  · intro hsum
    refine eq_of_isMultilinear_of_eval_bitPoint_eq
      (multilinearExtension_mem_restrictDegree _) (matMulSumPoly_isMultilinear A B) fun b => ?_
    have hb : bitPoint (R := F) b =
        Sum.elim (bitPoint (b ∘ Sum.inl)) (bitPoint (b ∘ Sum.inr)) := by
      funext x; cases x <;> rfl
    have hb_bool : b = Sum.elim (b ∘ Sum.inl) (b ∘ Sum.inr) := by
      funext x; cases x <;> rfl
    rw [matrixMLE, eval_multilinearExtension, hb, eval_matMulSumPoly]
    conv_lhs => rw [hb_bool]
    rw [hsum (b ∘ Sum.inl) (b ∘ Sum.inr)]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hA : Sum.elim (bitPoint (R := F) (b ∘ Sum.inl)) (bitPoint l) =
        bitPoint (Sum.elim (b ∘ Sum.inl) l) := by funext x; cases x <;> rfl
    have hB : Sum.elim (bitPoint (R := F) l) (bitPoint (b ∘ Sum.inr)) =
        bitPoint (Sum.elim l (b ∘ Sum.inr)) := by funext x; cases x <;> rfl
    rw [hA, hB, matrixMLE, matrixMLE, eval_multilinearExtension, eval_multilinearExtension]
  · intro hpoly i j
    have hev := congrArg (MvPolynomial.eval (bitPoint (R := F) (Sum.elim i j))) hpoly
    have hbp : bitPoint (R := F) (Sum.elim i j) = Sum.elim (bitPoint i) (bitPoint j) := by
      funext x; cases x <;> rfl
    rw [matrixMLE, eval_multilinearExtension, hbp, eval_matMulSumPoly] at hev
    rw [hev]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hA : Sum.elim (bitPoint (R := F) i) (bitPoint l) = bitPoint (Sum.elim i l) := by
      funext x; cases x <;> rfl
    have hB : Sum.elim (bitPoint (R := F) l) (bitPoint j) = bitPoint (Sum.elim l j) := by
      funext x; cases x <;> rfl
    rw [hA, hB, matrixMLE, matrixMLE, eval_multilinearExtension, eval_multilinearExtension]

/-- **Completeness of Equation (4) (`main.tex:377-380`)**: if `C = A * B`,
then for all `(r₁, r₂) ∈ F^{ℓn} × F^{ℓk}`,
`c̃(r₁, r₂) = ∑_ℓ ã(r₁, ℓ) · b̃(ℓ, r₂)`. -/
theorem matrixMul_random_eval_complete {ℓn ℓm ℓk : ℕ} {F : Type*} [CommRing F] [IsDomain F]
    (A : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F)
    (B : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F)
    (C : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) F)
    (hC : C = A * B) (r₁ : Fin ℓn → F) (r₂ : Fin ℓk → F) :
    MvPolynomial.eval (Sum.elim r₁ r₂) (matrixMLE C) =
      ∑ l : Fin ℓm → Bool,
        MvPolynomial.eval (Sum.elim r₁ (bitPoint l)) (matrixMLE A) *
          MvPolynomial.eval (Sum.elim (bitPoint l) r₂) (matrixMLE B) := by
  rw [(matrixMul_iff_mle_eq A B C).mp hC, eval_matMulSumPoly]

/-- **Soundness of Equation (4) (`main.tex:377-381`)**: if `C ≠ A * B`, then
a uniformly random point `r = (r₁, r₂) ∈ F^{ℓn} × F^{ℓk}` satisfies Equation (4) with probability
at most `(ℓn + ℓk) / |F|`. -/
theorem matrixMul_random_eval_sound {ℓn ℓm ℓk : ℕ} {F : Type*} [Field F] [Fintype F]
    (A : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F)
    (B : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F)
    (C : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) F)
    (hne : C ≠ A * B) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin ℓn ⊕ Fin ℓk → F)).toOuterMeasure
        {r : Fin ℓn ⊕ Fin ℓk → F |
          MvPolynomial.eval r (matrixMLE C) =
            ∑ l : Fin ℓm → Bool,
              MvPolynomial.eval (Sum.elim (r ∘ Sum.inl) (bitPoint l)) (matrixMLE A) *
                MvPolynomial.eval (Sum.elim (bitPoint l) (r ∘ Sum.inr)) (matrixMLE B)} ≤
      ((ℓn + ℓk : ℕ) : ℝ≥0∞) / Fintype.card F := by
  have hpoly : matrixMLE C ≠ matMulSumPoly A B := fun h =>
    hne ((matrixMul_iff_mle_eq A B C).mpr h)
  have hsz := schwartz_zippel_multilinear_fintype hpoly
    (multilinearExtension_mem_restrictDegree _) (matMulSumPoly_isMultilinear A B)
  have hset :
      {r : Fin ℓn ⊕ Fin ℓk → F |
        MvPolynomial.eval r (matrixMLE C) =
          ∑ l : Fin ℓm → Bool,
            MvPolynomial.eval (Sum.elim (r ∘ Sum.inl) (bitPoint l)) (matrixMLE A) *
              MvPolynomial.eval (Sum.elim (bitPoint l) (r ∘ Sum.inr)) (matrixMLE B)} =
      {r : Fin ℓn ⊕ Fin ℓk → F |
        MvPolynomial.eval r (matrixMLE C) = MvPolynomial.eval r (matMulSumPoly A B)} := by
    ext r
    have hr : Sum.elim (r ∘ Sum.inl) (r ∘ Sum.inr) = r := by funext x; cases x <;> rfl
    simp only [Set.mem_ofPred_eq]
    rw [← eval_matMulSumPoly, hr]
  rw [hset]
  simpa only [Fintype.card_sum, Fintype.card_fin] using hsz

/-- Complementary detection probability form of Equation (4) (`main.tex:381`): if `C ≠ A * B` and
`ℓn + ℓk ≤ |F|`, a uniform random point detects the error with probability at least
`(|F| - (ℓn + ℓk)) / |F|`. -/
theorem matrixMul_random_eval_detect_ge {ℓn ℓm ℓk : ℕ} {F : Type*} [Field F] [Fintype F]
    (A : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F)
    (B : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F)
    (C : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) F)
    (hne : C ≠ A * B) (hv : ℓn + ℓk ≤ Fintype.card F) :
    ((Fintype.card F - (ℓn + ℓk) : ℕ) : ℝ≥0∞) / Fintype.card F ≤
      (Cslib.Probability.PMF.uniformOfFintype (Fin (ℓn + ℓk) → F)).toOuterMeasure
        {r : Fin (ℓn + ℓk) → F |
          MvPolynomial.eval (r ∘ (finSumFinEquiv : Fin ℓn ⊕ Fin ℓk ≃ Fin (ℓn + ℓk)))
              (matrixMLE C) ≠
            ∑ l : Fin ℓm → Bool,
              MvPolynomial.eval
                (Sum.elim (r ∘ Fin.castAdd ℓk) (bitPoint l)) (matrixMLE A) *
                MvPolynomial.eval
                  (Sum.elim (bitPoint l) (r ∘ Fin.natAdd ℓn)) (matrixMLE B)} := by
  let e : Fin ℓn ⊕ Fin ℓk ≃ Fin (ℓn + ℓk) := finSumFinEquiv
  have hpoly : MvPolynomial.rename e (matrixMLE C) ≠ MvPolynomial.rename e (matMulSumPoly A B) :=
    fun h => hne ((matrixMul_iff_mle_eq A B C).mpr (MvPolynomial.rename_injective e e.injective h))
  have hml : ∀ p : MvPolynomial (Fin ℓn ⊕ Fin ℓk) F,
      IsMultilinear p → IsMultilinear (MvPolynomial.rename e p) := fun p hp => by
    rw [isMultilinear_iff_degreeOf] at hp ⊢
    intro j
    rw [← e.apply_symm_apply j, MvPolynomial.degreeOf_rename_of_injective e.injective]
    exact hp (e.symm j)
  have hdet := schwartz_zippel_multilinear_detect_ge hpoly
    (hml _ (multilinearExtension_mem_restrictDegree _))
    (hml _ (matMulSumPoly_isMultilinear A B)) hv
  have hset :
      {r : Fin (ℓn + ℓk) → F |
        MvPolynomial.eval r (MvPolynomial.rename e (matrixMLE C)) ≠
          MvPolynomial.eval r (MvPolynomial.rename e (matMulSumPoly A B))} =
      {r : Fin (ℓn + ℓk) → F |
        MvPolynomial.eval (r ∘ e) (matrixMLE C) ≠
          ∑ l : Fin ℓm → Bool,
            MvPolynomial.eval (Sum.elim (r ∘ Fin.castAdd ℓk) (bitPoint l)) (matrixMLE A) *
              MvPolynomial.eval (Sum.elim (bitPoint l) (r ∘ Fin.natAdd ℓn)) (matrixMLE B)} := by
    ext r
    simp only [Set.mem_ofPred_eq, eval_rename]
    have hcomp : r ∘ e = Sum.elim (r ∘ Fin.castAdd ℓk) (r ∘ Fin.natAdd ℓn) := by
      funext x
      cases x <;> simp [e]
    rw [hcomp, eval_matMulSumPoly]
  rw [← hset]
  exact hdet

/-! ### Sum-Check Reduction for Matrix Multiplication (Algorithms 4 & 5) -/

/-- The multilinear polynomial `ℓ ↦ ã(r₁, ℓ)` obtained by fixing the row coordinates of
`matrixMLE A` to `r₁` (`main.tex:383`). -/
@[expose] noncomputable def matrixSliceLeft {ℓn ℓm : ℕ} {F : Type*} [CommRing F]
    (A : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F) (r₁ : Fin ℓn → F) : MvPolynomial (Fin ℓm) F :=
  mle fun l : Fin ℓm → Bool => MvPolynomial.eval (Sum.elim r₁ (bitPoint l)) (matrixMLE A)

/-- The multilinear polynomial `ℓ ↦ b̃(ℓ, r₂)` obtained by fixing the column coordinates of
`matrixMLE B` to `r₂` (`main.tex:383`). -/
@[expose] noncomputable def matrixSliceRight {ℓm ℓk : ℕ} {F : Type*} [CommRing F]
    (B : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F) (r₂ : Fin ℓk → F) : MvPolynomial (Fin ℓm) F :=
  mle fun l : Fin ℓm → Bool => MvPolynomial.eval (Sum.elim (bitPoint l) r₂) (matrixMLE B)

/-- Evaluating `matrixSliceLeft A r₁` at `z` agrees with evaluating `matrixMLE A` at `(r₁, z)`. -/
theorem eval_matrixSliceLeft {ℓn ℓm : ℕ} {F : Type*} [CommRing F]
    (A : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F) (r₁ : Fin ℓn → F) (z : Fin ℓm → F) :
    MvPolynomial.eval z (matrixSliceLeft A r₁) =
      MvPolynomial.eval (Sum.elim r₁ z) (matrixMLE A) := by
  rw [matrixSliceLeft, eval_multilinearExtension_eq_sum]
  rw [matrixMLE, eval_multilinearExtension_eq_sum]
  rw [Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin ℓn) (Fin ℓm) Bool) _
    (fun p => matrixFunc A (Sum.elim p.1 p.2) *
      MvPolynomial.eval (Sum.elim r₁ z) (indicatorPoly (Sum.elim p.1 p.2)))
    (fun f => by
      have hf : Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) = f := by funext x; cases x <;> rfl
      simp [Equiv.sumArrowEquivProdArrow, hf])]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [eval_matrixMLE_right_bitPoint, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_indicatorPoly_sum, matrixFunc, Sum.elim_comp_inl, Sum.elim_comp_inr, mul_assoc]

/-- Evaluating `matrixSliceRight B r₂` at `z` agrees with evaluating `matrixMLE B` at `(z, r₂)`. -/
theorem eval_matrixSliceRight {ℓm ℓk : ℕ} {F : Type*} [CommRing F]
    (B : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F) (r₂ : Fin ℓk → F) (z : Fin ℓm → F) :
    MvPolynomial.eval z (matrixSliceRight B r₂) =
      MvPolynomial.eval (Sum.elim z r₂) (matrixMLE B) := by
  rw [matrixSliceRight, eval_multilinearExtension_eq_sum]
  rw [matrixMLE, eval_multilinearExtension_eq_sum]
  rw [Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin ℓm) (Fin ℓk) Bool) _
    (fun p => matrixFunc B (Sum.elim p.1 p.2) *
      MvPolynomial.eval (Sum.elim z r₂) (indicatorPoly (Sum.elim p.1 p.2)))
    (fun f => by
      have hf : Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) = f := by funext x; cases x <;> rfl
      simp [Equiv.sumArrowEquivProdArrow, hf])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [eval_matrixMLE_left_bitPoint, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_indicatorPoly_sum, matrixFunc, Sum.elim_comp_inl, Sum.elim_comp_inr]
  ring

/-- The degree-2 sum-check polynomial `γ(z) = ã(r₁, z) · b̃(z, r₂)` (`main.tex:383`, Algorithm 1
Step 5–6, Algorithm 5). -/
@[expose] noncomputable def matMulGamma {ℓn ℓm ℓk : ℕ} {F : Type*} [CommRing F]
    (A : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F)
    (B : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F)
    (r₁ : Fin ℓn → F) (r₂ : Fin ℓk → F) : MvPolynomial (Fin ℓm) F :=
  matrixSliceLeft A r₁ * matrixSliceRight B r₂

/-- Evaluation identity `γ(z) = ã(r₁, z) · b̃(z, r₂)` (`main.tex:383`, Algorithm 5 Step 13). -/
theorem eval_matMulGamma {ℓn ℓm ℓk : ℕ} {F : Type*} [CommRing F]
    (A : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F)
    (B : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F)
    (r₁ : Fin ℓn → F) (r₂ : Fin ℓk → F) (z : Fin ℓm → F) :
    MvPolynomial.eval z (matMulGamma A B r₁ r₂) =
      MvPolynomial.eval (Sum.elim r₁ z) (matrixMLE A) *
        MvPolynomial.eval (Sum.elim z r₂) (matrixMLE B) := by
  rw [matMulGamma, map_mul, eval_matrixSliceLeft, eval_matrixSliceRight]

/-- Each variable has individual degree at most `2` in `matMulGamma A B r₁ r₂`. -/
theorem degreeOf_matMulGamma_le {ℓn ℓm ℓk : ℕ} {F : Type*} [CommRing F]
    (A : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F)
    (B : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F)
    (r₁ : Fin ℓn → F) (r₂ : Fin ℓk → F) (j : Fin ℓm) :
    (matMulGamma A B r₁ r₂).degreeOf j ≤ 2 := by
  rw [matMulGamma]
  refine (degreeOf_mul_le j _ _).trans ?_
  have h1 : (matrixSliceLeft A r₁).degreeOf j ≤ 1 :=
    isMultilinear_iff_degreeOf.mp (multilinearExtension_mem_restrictDegree _) j
  have h2 : (matrixSliceRight B r₂).degreeOf j ≤ 1 :=
    isMultilinear_iff_degreeOf.mp (multilinearExtension_mem_restrictDegree _) j
  omega

/-- The round-0 sum-check partial sum of `matMulGamma A B r₁ r₂` equals the RHS of Equation (4). -/
theorem partialSum_matMulGamma_eq {ℓn ℓm ℓk : ℕ} {F : Type} [Field F]
    (A : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F)
    (B : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F)
    (r₁ : Fin ℓn → F) (r₂ : Fin ℓk → F) :
    Sumcheck.partialSum (matMulGamma A B r₁ r₂) Fin.elim0 =
      ∑ l : Fin ℓm → Bool,
        MvPolynomial.eval (Sum.elim r₁ (bitPoint l)) (matrixMLE A) *
          MvPolynomial.eval (Sum.elim (bitPoint l) r₂) (matrixMLE B) := by
  rw [Sumcheck.partialSum]
  refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ => Bool) (finCongr (Nat.sub_zero ℓm))) _ _
    fun b => ?_
  rw [eval_matMulGamma]
  have hpt : Sumcheck.point (F := F) (n := ℓm) Fin.elim0 b =
      bitPoint (Equiv.piCongrLeft' (fun _ => Bool) (finCongr (Nat.sub_zero ℓm)) b) := by
    funext j
    simp only [Sumcheck.point, Nat.not_lt_zero, ↓reduceDIte, bitPoint, bitVal,
      Equiv.piCongrLeft'_apply, finCongr_symm]
    congr 2
  rw [hpt]

/-- **Completeness of Algorithm 4 (oracle-evaluation matrix-multiplication sum-check,
`main.tex:383, 632-667`)**, instantiated from `Cslib.Interactive.Sumcheck.proof_complete`
(the dual-PolyCommit Algorithm 5 is formalized in `MatMulProtocol.lean`). -/
theorem matMul_sumcheck_complete {ℓn ℓm ℓk : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F)
    (B : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F)
    (r₁ : Fin ℓn → F) (r₂ : Fin ℓk → F) :
    (Sumcheck.proof 2 (matMulGamma A B r₁ r₂)).Complete World.plain
      (Sumcheck.rel (matMulGamma A B r₁ r₂) 0) Accept 0 :=
  Sumcheck.proof_complete 2 (matMulGamma A B r₁ r₂) (degreeOf_matMulGamma_le A B r₁ r₂)

/-- **Soundness of Algorithm 4 (oracle-evaluation matrix-multiplication sum-check,
`main.tex:383, 632-667`)**: a false sum-check claim for `γ` is accepted with probability at most
`ℓm * (2 / |F|)`, instantiated from `Cslib.Interactive.Sumcheck.proof_sound`
(the dual-PolyCommit Algorithm 5 is formalized in `MatMulProtocol.lean`). -/
theorem matMul_sumcheck_sound {ℓn ℓm ℓk : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F)
    (B : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F)
    (r₁ : Fin ℓn → F) (r₂ : Fin ℓk → F) :
    (Sumcheck.proof 2 (matMulGamma A B r₁ r₂)).verifier.Sound
      (oP := Cslib.OracleSpec.empty) World.plain
      (language (Sumcheck.rel (matMulGamma A B r₁ r₂) 0)) Set.univ
      (ℓm * ((2 : ℝ≥0∞) / Fintype.card F)) :=
  Sumcheck.proof_sound 2 (matMulGamma A B r₁ r₂) (degreeOf_matMulGamma_le A B r₁ r₂)

/-! ### Section 3.1.3 & Algorithm 1: Concatenation of Matrix Multiplication and Rounding -/

/-- Entrywise fixed-point rounding `R(M)` of an integer matrix `M` (`main.tex:327, 387`). -/
@[expose] def matrixRoundOp {ι κ : Type*} (s : ℕ) (M : Matrix ι κ ℤ) : Matrix ι κ ℤ :=
  Matrix.of fun i j => roundOp s (M i j)

/-- Entrywise projection lemma for `matrixRoundOp`. -/
theorem matrixRoundOp_entry {ι κ : Type*} (s : ℕ) (M : Matrix ι κ ℤ) (i : ι) (j : κ) :
    matrixRoundOp s M i j = roundOp s (M i j) :=
  rfl

/-- Entrywise cast of an integer matrix into `ZMod p`. -/
@[expose] def matrixIntCast {ι κ : Type*} (p : ℕ) (M : Matrix ι κ ℤ) : Matrix ι κ (ZMod p) :=
  Matrix.of fun i j => (M i j : ZMod p)

/-- Entrywise projection lemma for `matrixIntCast`. -/
theorem matrixIntCast_entry {ι κ : Type*} (p : ℕ) (M : Matrix ι κ ℤ) (i : ι) (j : κ) :
    matrixIntCast p M i j = (M i j : ZMod p) :=
  rfl

/-- Casting integer matrix multiplication to `ZMod p` commutes with matrix multiplication. -/
theorem matrixIntCast_mul {ι κ μ : Type*} [Fintype κ] (p : ℕ)
    (A : Matrix ι κ ℤ) (B : Matrix κ μ ℤ) :
    matrixIntCast p (A * B) = matrixIntCast p A * matrixIntCast p B := by
  ext i j
  simp [matrixIntCast, Matrix.mul_apply]

/-- Homomorphic commitment shift for Step 11 of Algorithm 1 (`main.tex:445-449`):
`P_C - 2^s • P_{C'} + g^{2^{s-1}}` is the commitment to the shifted rounding error
`E + 2^{s-1} = (C - 2^s C') + 2^{s-1}`. -/
theorem algorithm1_error_commit_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {F G : Type*} [Ring F] [AddCommGroup G] [Module F G]
    (s : ℕ) (g : ι × κ → G) (C C' : Matrix ι κ F) :
    vectorCommit g (fun ij => C ij.1 ij.2) -
        ((2 : F) ^ s) • vectorCommit g (fun ij => C' ij.1 ij.2) +
        vectorCommit g (fun _ => (2 : F) ^ (s - 1)) =
      vectorCommit g
        (fun ij => (C ij.1 ij.2 - (2 : F) ^ s * C' ij.1 ij.2) + (2 : F) ^ (s - 1)) := by
  rw [← vectorCommit_smul, ← vectorCommit_sub, ← vectorCommit_add]

/-- Homomorphic commitment shift for Step 12 of Algorithm 1 (`main.tex:451-455`):
`P_{C'} + g^{2^{t+1}}` is the commitment to the shifted rounded matrix `C' + 2^{t+1}`. -/
theorem algorithm1_output_commit_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {F G : Type*} [Ring F] [AddCommGroup G] [Module F G]
    (t : ℕ) (g : ι × κ → G) (C' : Matrix ι κ F) :
    vectorCommit g (fun ij => C' ij.1 ij.2) +
        vectorCommit g (fun _ => (2 : F) ^ (t + 1)) =
      vectorCommit g (fun ij => C' ij.1 ij.2 + (2 : F) ^ (t + 1)) := by
  rw [← vectorCommit_add]

/-- **End-to-end correctness of Algorithm 1 (`main.tex:406-461`)**: if
`C = A * B` in `ZMod p`, the exact integer product `A_int * B_int` has entries in the
`(1 + t + s)`-bit fixed-point range, `p` has at least `t + s + 3` bits, and the prover's matrices
`C'_int, E_int` satisfy the modular decomposition `C = E + 2^s C'` in `ZMod p` together with the
two shifted non-negative range checks from Steps 11–12 (`E_int + 2^{s-1} ∈ [0, 2^s)` and
`C'_int + 2^{t+1} ∈ [0, 2^{t+2})`), then `C'_int = R(A_int * B_int)`. -/
theorem algorithm1_matmul_rounding_correctness {ι κ μ : Type*} [Fintype κ]
    {t s p : ℕ} (hs : 1 ≤ s) (hbits : t + s + 3 ≤ p.size)
    (A_int : Matrix ι κ ℤ) (B_int : Matrix κ μ ℤ)
    (C'_int E_int : Matrix ι μ ℤ)
    (hfp : ∀ i j, IsFixedPoint t s ((A_int * B_int) i j))
    (hdecomp : ∀ i j,
      (matrixIntCast p A_int * matrixIntCast p B_int) i j =
        (E_int i j : ZMod p) + ((2 : ℤ) ^ s : ZMod p) * (C'_int i j : ZMod p))
    (hE_range : ∀ i j, 0 ≤ E_int i j + (2 : ℤ) ^ (s - 1) ∧
      E_int i j + (2 : ℤ) ^ (s - 1) < (2 : ℤ) ^ s)
    (hC'_range : ∀ i j, 0 ≤ C'_int i j + (2 : ℤ) ^ (t + 1) ∧
      C'_int i j + (2 : ℤ) ^ (t + 1) < (2 : ℤ) ^ (t + 2)) :
    C'_int = matrixRoundOp s (A_int * B_int) := by
  ext i j
  have hcast : (((A_int * B_int) i j : ℤ) : ZMod p) =
      (E_int i j : ZMod p) + ((2 : ℤ) ^ s : ZMod p) * (C'_int i j : ZMod p) := by
    have hmul := congrArg (fun M => M i j) (matrixIntCast_mul p A_int B_int)
    simpa only [matrixIntCast, Matrix.of_apply] using hmul.trans (hdecomp i j)
  have hE_sym : -(2 : ℤ) ^ (s - 1) ≤ E_int i j ∧ E_int i j < (2 : ℤ) ^ (s - 1) := by
    have hs1 : s - 1 + 1 = s := by omega
    rw [range_shift_iff (s - 1), hs1]
    exact hE_range i j
  have hC'_sym : -(2 : ℤ) ^ (t + 1) ≤ C'_int i j ∧ C'_int i j < (2 : ℤ) ^ (t + 1) := by
    rw [range_shift_iff (t + 1)]
    exact hC'_range i j
  exact (range_arithmetic_correctness_zmod hs hbits (hfp i j) hcast hC'_sym hE_sym).1

end Papers.arxiv_2505_17623
