/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-Gen Xia, Guangpu Guo, "Prime and
   Co-prime Integer Matrices", arXiv:2505.00862 (v4), https://arxiv.org/abs/2505.00862. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00862.Defs
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Properties of Prime Integer Matrices and Commuting Families

This module formalizes Propositions 1, 2, and 5, Corollaries 1 and 2, and the `2 × 2` commuting
parametric matrix family `(2.2)` from Section 2 of Xiang-Gen Xia and Guangpu Guo, *Prime and
Co-prime Integer Matrices* (`arXiv:2505.00862v4`).

## Main declarations

* `Papers.«arxiv-2505.00862».exists_diagonal_decomposition`: Smith-type diagonal decomposition
  `A = U * diagonal d * V` of any nonsingular integer matrix into unimodular factors `U, V`.
* `Papers.«arxiv-2505.00862».proposition1_different_prime_matrices_coprime`: Proposition 1
  (`\label{P1}`), showing two non-right-associated prime integer matrices are left co-prime.
* `Papers.«arxiv-2505.00862».proposition2_isPrimeMatrix_iff_det`: Proposition 2 (`\label{P2}`),
  characterizing prime integer matrices by whether `|det A|` is a conventional prime.
* `Papers.«arxiv-2505.00862».corollary1_smith_form_of_prime`: Corollary 1 (`\label{C1}`), giving
  the diagonal Smith form `U * diag(1, ..., 1, λ_D) * V` of a prime integer matrix.
* `Papers.«arxiv-2505.00862».corollary2_pairwise_coprime_of_prime_det`: Corollary 2 (`\label{C2}`),
  showing pairwise non-right-associated matrices with conventional-prime determinant absolute
  values are pairwise left co-prime.
* `Papers.«arxiv-2505.00862».isLCRM_mul_of_commute_of_isLeftCoprime` and
  `Papers.«arxiv-2505.00862».proposition6_prod_eq_lcrm`: Proposition 5 (`\label{P6}`), showing
  the product of pairwise different commuting prime integer matrices is their lcrm.
* `Papers.«arxiv-2505.00862».commutingParamMatrix`,
  `Papers.«arxiv-2505.00862».commutingParamMatrix_commute`, and
  `Papers.«arxiv-2505.00862».commutingParamMatrix_prod_isLCRM`: equation `(2.2)` (`\label{2.2}`)
  and its application to `2 × 2` commuting prime matrices.

## Source correspondence

* Section 2 (`paper_2c.tex:298-357`): Proposition 1 (`\label{P1}`), Proposition 2 (`\label{P2}`),
  Corollary 1 (`\label{C1}`), and Corollary 2 (`\label{C2}`).
* Section 2 (`paper_2c.tex:479-520`): Proposition 5 (`\label{P6}`) and equation `(2.2)`
  (`\label{2.2}`).
-/

public section

namespace Papers.arxiv_2505_00862

open scoped Matrix

section DiagonalDecomposition

private noncomputable def basisChangeMatrix {D : ℕ}
    (b : Module.Basis (Fin D) ℤ (Fin D → ℤ)) : Matrix (Fin D) (Fin D) ℤ :=
  LinearMap.toMatrix' ((Pi.basisFun ℤ (Fin D)).equiv b (Equiv.refl (Fin D)) :
    (Fin D → ℤ) →ₗ[ℤ] (Fin D → ℤ))

private noncomputable def basisChangeMatrixInv {D : ℕ}
    (b : Module.Basis (Fin D) ℤ (Fin D → ℤ)) : Matrix (Fin D) (Fin D) ℤ :=
  LinearMap.toMatrix' (((Pi.basisFun ℤ (Fin D)).equiv b (Equiv.refl (Fin D))).symm :
    (Fin D → ℤ) →ₗ[ℤ] (Fin D → ℤ))

private lemma basisChangeMatrix_mul_inv {D : ℕ} (b : Module.Basis (Fin D) ℤ (Fin D → ℤ)) :
    basisChangeMatrix b * basisChangeMatrixInv b = 1 := by
  rw [basisChangeMatrix, basisChangeMatrixInv, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
  congr 1; ext v; simp

private lemma basisChangeMatrixInv_mul {D : ℕ} (b : Module.Basis (Fin D) ℤ (Fin D → ℤ)) :
    basisChangeMatrixInv b * basisChangeMatrix b = 1 := by
  rw [basisChangeMatrix, basisChangeMatrixInv, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
  congr 1; ext v; simp

private lemma isUnimodular_basisChangeMatrix {D : ℕ} (b : Module.Basis (Fin D) ℤ (Fin D → ℤ)) :
    IsUnimodular (basisChangeMatrix b) := by
  rw [isUnimodular_iff]
  refine isUnit_iff_exists_inv.mpr ⟨(basisChangeMatrixInv b).det, ?_⟩
  rw [← Matrix.det_mul, basisChangeMatrix_mul_inv, Matrix.det_one]

private lemma isUnimodular_basisChangeMatrixInv {D : ℕ}
    (b : Module.Basis (Fin D) ℤ (Fin D → ℤ)) :
    IsUnimodular (basisChangeMatrixInv b) := by
  rw [isUnimodular_iff]
  refine isUnit_iff_exists_inv.mpr ⟨(basisChangeMatrix b).det, ?_⟩
  rw [← Matrix.det_mul, basisChangeMatrixInv_mul, Matrix.det_one]

private lemma basisChangeMatrix_mulVec_basisFun {D : ℕ}
    (b : Module.Basis (Fin D) ℤ (Fin D → ℤ)) (j : Fin D) :
    basisChangeMatrix b *ᵥ Pi.basisFun ℤ (Fin D) j = b j := by
  rw [basisChangeMatrix, LinearMap.toMatrix'_mulVec]
  exact Module.Basis.equiv_apply _ _ _ _

/-- Every nonsingular `D × D` integer matrix admits a diagonal decomposition
`A = U * Matrix.diagonal d * V` with `U` and `V` unimodular. -/
theorem exists_diagonal_decomposition {D : ℕ} {A : Matrix (Fin D) (Fin D) ℤ}
    (hA : IsNonsingular A) :
    ∃ (U V : Matrix (Fin D) (Fin D) ℤ) (d : Fin D → ℤ),
      IsUnimodular U ∧ IsUnimodular V ∧ A = U * Matrix.diagonal d * V := by
  let e := Pi.basisFun ℤ (Fin D)
  let N := LinearMap.range A.mulVecLin
  have hinj : Function.Injective A.mulVecLin :=
    LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr
      fun _ hv ↦ Matrix.eq_zero_of_mulVec_eq_zero hA hv)
  let eA : (Fin D → ℤ) ≃ₗ[ℤ] N := LinearEquiv.ofInjective A.mulVecLin hinj
  have hrank : Module.finrank ℤ N = Module.finrank ℤ (Fin D → ℤ) := eA.finrank_eq.symm
  obtain ⟨b', d, ab', hab'⟩ := Submodule.exists_smith_normal_form_of_rank_eq e hrank
  let b'' : Module.Basis (Fin D) ℤ (Fin D → ℤ) := ab'.map eA.symm
  let U := basisChangeMatrix b'
  let V' := basisChangeMatrix b''
  let V := basisChangeMatrixInv b''
  refine ⟨U, V, d, isUnimodular_basisChangeMatrix b', isUnimodular_basisChangeMatrixInv b'', ?_⟩
  have hAV' : A * V' = U * Matrix.diagonal d := by
    have hlin : (A * V').mulVecLin = (U * Matrix.diagonal d).mulVecLin := by
      refine e.ext fun j ↦ ?_
      simp only [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
      have hAb'' : A *ᵥ b'' j = d j • b' j := by
        have h1 : A.mulVecLin (eA.symm (ab' j)) = (eA (eA.symm (ab' j)) : Fin D → ℤ) := rfl
        rw [LinearEquiv.apply_symm_apply] at h1
        simpa [b'', Matrix.mulVecLin_apply, hab' j] using h1
      have hdj : Matrix.diagonal d *ᵥ e j = d j • e j := by
        ext i
        simp only [e, Pi.basisFun_apply, Matrix.mulVec_diagonal, Pi.single_apply, Pi.smul_apply,
          smul_eq_mul]
        split_ifs with h <;> simp [h]
      rw [basisChangeMatrix_mulVec_basisFun b'' j, hAb'', hdj, Matrix.mulVec_smul,
        basisChangeMatrix_mulVec_basisFun b' j]
    ext i j
    have hcol := congrFun (LinearMap.congr_fun hlin (e j)) i
    simp only [e, Pi.basisFun_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single,
      MulOpposite.op_one, one_smul] at hcol
    exact hcol
  calc
    A = A * (V' * V) := by rw [basisChangeMatrix_mul_inv, Matrix.mul_one]
    _ = (A * V') * V := (Matrix.mul_assoc A V' V).symm
    _ = U * Matrix.diagonal d * V := by rw [hAV']

end DiagonalDecomposition

section PropositionsAndCorollaries

/-- Proposition 1 (`\label{P1}`, `paper_2c.tex:298-300`): two different (non-right-associated)
prime integer matrices are left co-prime. -/
theorem proposition1_different_prime_matrices_coprime {D : ℕ}
    {A B : Matrix (Fin D) (Fin D) ℤ}
    (hA : IsPrimeMatrix A) (hB : IsPrimeMatrix B) (hdiff : ¬ RightAssociated A B) :
    IsLeftCoprime A B := by
  intro C ⟨⟨_, A₁, hCA₁⟩, ⟨_, B₁, hCB₁⟩⟩
  rcases hA.2 C A₁ hCA₁.symm with hC | hA₁
  · exact hC
  · obtain ⟨A₁_inv, hA₁_mul, hmul_A₁⟩ := hA₁.exists_inv
    have hA₁_inv : IsUnimodular A₁_inv := by
      rw [isUnimodular_iff]
      refine isUnit_iff_exists_inv.mpr ⟨A₁.det, ?_⟩
      rw [← Matrix.det_mul, hmul_A₁, Matrix.det_one]
    have hBeq : B = A * (A₁_inv * B₁) := by
      rw [← Matrix.mul_assoc, ← hCA₁, Matrix.mul_assoc C A₁ A₁_inv, hA₁_mul, Matrix.mul_one,
        hCB₁]
    rcases hB.2 A (A₁_inv * B₁) hBeq with hAu | hunit
    · rw [show C = A * A₁_inv by rw [← hCA₁, Matrix.mul_assoc, hA₁_mul, Matrix.mul_one]]
      exact hAu.mul hA₁_inv
    · exact False.elim (hdiff (RightAssociated.symm ⟨A₁_inv * B₁, hunit, hBeq⟩))

private lemma exists_natAbs_mul_split {x y a b : ℕ} (ha : 0 < a)
    (hxy : x * y = a * b) :
    ∃ x₁ x₂ y₁ y₂ : ℕ, x = x₁ * x₂ ∧ y = y₁ * y₂ ∧ a = x₁ * y₁ ∧ b = x₂ * y₂ := by
  let g := Nat.gcd x a
  have hg : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ by
    have := (Nat.gcd_eq_zero_iff.mp h0).2; omega
  obtain ⟨x', hx'⟩ := Nat.gcd_dvd_left x a
  obtain ⟨a', ha'⟩ := Nat.gcd_dvd_right x a
  have hcop : Nat.Coprime x' a' := by
    have h := Nat.coprime_div_gcd_div_gcd hg
    rwa [Nat.div_eq_of_eq_mul_right hg hx', Nat.div_eq_of_eq_mul_right hg ha'] at h
  have ha'pos : 0 < a' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ha'; omega
  have hcancel : x' * y = a' * b := Nat.eq_of_mul_eq_mul_left hg (by
    calc g * (x' * y) = (g * x') * y := (mul_assoc g x' y).symm
      _ = a * b := by rw [← hx', hxy]
      _ = g * (a' * b) := by rw [ha', mul_assoc])
  obtain ⟨y', hy'⟩ := hcop.symm.dvd_of_dvd_mul_left ⟨b, hcancel⟩
  have hb_eq : b = x' * y' := Nat.eq_of_mul_eq_mul_left ha'pos (by
    calc a' * b = x' * (a' * y') := by rw [← hcancel, hy']
      _ = a' * (x' * y') := mul_left_comm x' a' y')
  exact ⟨g, x', a', y', hx', hy', ha', hb_eq⟩

private lemma nat_mul_eq_one_left {a b : ℕ} (h : a * b = 1) : a = 1 := by
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp at h ⊢

private lemma nat_mul_eq_one_right {a b : ℕ} (h : a * b = 1) : b = 1 :=
  nat_mul_eq_one_left (mul_comm a b ▸ h)

private lemma exists_diag_factorization :
    ∀ {n : ℕ} (d : Fin n → ℤ) {a b : ℕ}, 0 < a → 0 < b →
      (∏ i, (d i).natAbs) = a * b →
      ∃ d₁ d₂ : Fin n → ℤ,
        (∀ i, d i = d₁ i * d₂ i) ∧
        (∏ i, (d₁ i).natAbs) = a ∧
        (∏ i, (d₂ i).natAbs) = b
  | 0, _, a, b, _, _, hprod => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at hprod
    exact ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i,
      by simp [nat_mul_eq_one_left hprod.symm], by simp [nat_mul_eq_one_right hprod.symm]⟩
  | n + 1, d, a, b, ha, hb, hprod => by
    rw [Fin.prod_univ_succ] at hprod
    obtain ⟨x₁, x₂, y₁, y₂, hx, hy, ha_eq, hb_eq⟩ := exists_natAbs_mul_split ha hprod
    have hy₁ : 0 < y₁ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ha_eq; omega
    have hy₂ : 0 < y₂ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hb_eq; omega
    obtain ⟨d₁', d₂', hfac', hp₁', hp₂'⟩ :=
      exists_diag_factorization (fun i : Fin n ↦ d i.succ) hy₁ hy₂ hy
    have habs0 : (d 0).natAbs = ((x₁ : ℤ) * (x₂ : ℤ)).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, hx]
    let c₁ : ℤ := if 0 ≤ d 0 then (x₁ : ℤ) else -(x₁ : ℤ)
    refine ⟨Fin.cons c₁ d₁', Fin.cons (x₂ : ℤ) d₂', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ hfac' i
      rcases Int.natAbs_eq_natAbs_iff.mp habs0 with hpos0 | hneg0
      · dsimp [c₁]; split_ifs with h0
        · exact hpos0
        · rcases eq_or_ne x₁ 0 with rfl | hx₁
          · simp [hpos0]
          · exfalso; push Not at h0
            have : (0 : ℤ) ≤ (x₁ : ℤ) * (x₂ : ℤ) := by positivity
            omega
      · dsimp [c₁]; split_ifs with h0
        · rcases eq_or_ne x₁ 0 with rfl | hx₁
          · simp [hneg0]
          · rcases eq_or_ne x₂ 0 with rfl | hx₂
            · simp [hneg0]
            · exfalso
              have : (0 : ℤ) < (x₁ : ℤ) * (x₂ : ℤ) := by positivity
              omega
        · simp [hneg0, neg_mul]
    · rw [Fin.prod_univ_succ]; dsimp [c₁]; split_ifs <;> simp [hp₁', ha_eq]
    · rw [Fin.prod_univ_succ]; simp [hp₂', hb_eq]

/-- Proposition 2 (`\label{P2}`, `paper_2c.tex:310-313`): a `D × D` integer matrix is prime if and
only if the absolute value of its determinant is a conventional prime (`Nat.Prime` or `1`). -/
theorem proposition2_isPrimeMatrix_iff_det {D : ℕ} (A : Matrix (Fin D) (Fin D) ℤ) :
    IsPrimeMatrix A ↔ IsConventionalPrime A.det.natAbs := by
  refine ⟨?_, ?_⟩
  · intro hA
    have hpos : 0 < A.det.natAbs := Int.natAbs_pos.mpr hA.1
    by_contra hnot
    rw [isConventionalPrime_iff, not_or] at hnot
    obtain ⟨a, ⟨b, hab⟩, ha1, hane⟩ := (Nat.not_prime_iff_exists_dvd_ne (by omega)).mp hnot.1
    have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hab; omega
    have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hab; omega
    have hb_gt1 : 1 < b := by
      by_contra hble
      have hb1 : b = 1 := by omega
      rw [hb1, mul_one] at hab
      exact hane hab.symm
    obtain ⟨U, V, d, hU, hV, hdecomp⟩ := exists_diagonal_decomposition hA.1
    have hdet_prod : (∏ i, (d i).natAbs) = a * b := by
      rw [← hab, hdecomp, Matrix.det_mul, Matrix.det_mul, Int.natAbs_mul, Int.natAbs_mul,
        hU.natAbs_det_eq_one, hV.natAbs_det_eq_one, one_mul, mul_one,
        Matrix.det_diagonal, Int.natAbs_prod]
    obtain ⟨d₁, d₂, hfac, hp₁, hp₂⟩ := exists_diag_factorization d ha_pos hb_pos hdet_prod
    have hdiag : Matrix.diagonal d = Matrix.diagonal d₁ * Matrix.diagonal d₂ := by
      ext i j; by_cases hij : i = j <;> simp [hij, hfac]
    have hAfac : A = (U * Matrix.diagonal d₁) * (Matrix.diagonal d₂ * V) := by
      rw [hdecomp, hdiag, ← Matrix.mul_assoc U, Matrix.mul_assoc (U * Matrix.diagonal d₁)]
    rcases hA.2 (U * Matrix.diagonal d₁) (Matrix.diagonal d₂ * V) hAfac with h1 | h2
    · have h1abs := h1.natAbs_det_eq_one
      rw [Matrix.det_mul, Int.natAbs_mul, hU.natAbs_det_eq_one, one_mul,
        Matrix.det_diagonal, Int.natAbs_prod, hp₁] at h1abs
      omega
    · have h2abs := h2.natAbs_det_eq_one
      rw [Matrix.det_mul, Int.natAbs_mul, hV.natAbs_det_eq_one, mul_one,
        Matrix.det_diagonal, Int.natAbs_prod, hp₂] at h2abs
      omega
  · intro hprime
    have hns : IsNonsingular A := by
      rw [isNonsingular_iff]; intro h0; rw [h0, Int.natAbs_zero] at hprime
      rcases hprime with hp | h1
      · exact hp.ne_zero rfl
      · omega
    refine ⟨hns, fun B C hBC ↦ ?_⟩
    have hmul : A.det.natAbs = B.det.natAbs * C.det.natAbs := by
      rw [hBC, Matrix.det_mul, Int.natAbs_mul]
    rcases hprime with hp | h1
    · have hdvd : A.det.natAbs ∣ B.det.natAbs * C.det.natAbs := ⟨1, by rw [mul_one, hmul]⟩
      rcases hp.dvd_mul.mp hdvd with ⟨k, hk⟩ | ⟨k, hk⟩
      · right
        have hkc : k * C.det.natAbs = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by
          calc A.det.natAbs * (k * C.det.natAbs) = (A.det.natAbs * k) * C.det.natAbs := by ring
            _ = A.det.natAbs * 1 := by rw [← hk, hmul, mul_one])
        have hC1 := nat_mul_eq_one_right hkc
        rw [isUnimodular_iff_det_eq_one_or_neg_one]; omega
      · left
        have hkb : k * B.det.natAbs = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by
          calc A.det.natAbs * (k * B.det.natAbs) = B.det.natAbs * (A.det.natAbs * k) := by ring
            _ = A.det.natAbs * 1 := by rw [← hk, hmul, mul_one])
        have hB1 := nat_mul_eq_one_right hkb
        rw [isUnimodular_iff_det_eq_one_or_neg_one]; omega
    · rw [h1] at hmul
      have hB1 := nat_mul_eq_one_left hmul.symm
      left; rw [isUnimodular_iff_det_eq_one_or_neg_one]; omega

private lemma exists_unique_non_one_of_prod_conventionalPrime {D : ℕ} (hD : 0 < D)
    {d : Fin D → ℤ} {lam : ℕ} (hlam : IsConventionalPrime lam)
    (hprod : (∏ i, (d i).natAbs) = lam) :
    ∃ k : Fin D, (d k).natAbs = lam ∧ ∀ i, i ≠ k → (d i).natAbs = 1 := by
  have hlam_ne : lam ≠ 0 := by
    rcases hlam with hp | h1
    · exact hp.ne_zero
    · omega
  have hdi_ne : ∀ i, (d i).natAbs ≠ 0 := fun i hi0 ↦ hlam_ne (zero_dvd_iff.mp (by
    rw [← hi0, ← hprod]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  have hatmost : ∀ i j : Fin D, i ≠ j → (d i).natAbs = 1 ∨ (d j).natAbs = 1 := by
    intro i j hij; by_contra hboth; rw [not_or] at hboth
    have hi2 : 2 ≤ (d i).natAbs := by have := hdi_ne i; omega
    have hj2 : 2 ≤ (d j).natAbs := by have := hdi_ne j; omega
    have hdvd1 : ∏ m, (d m).natAbs = (d i).natAbs * ∏ m ∈ Finset.univ.erase i, (d m).natAbs :=
      (Finset.mul_prod_erase Finset.univ (fun m ↦ (d m).natAbs) (Finset.mem_univ i)).symm
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun m ↦ (d m).natAbs)
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    have hlam_fac : lam = (d i).natAbs * ((d j).natAbs * q) := by rw [← hprod, hdvd1, hq]
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero, mul_zero] at hlam_fac; exact hlam_ne hlam_fac
    have hge2 : 2 ≤ (d j).natAbs * q := by nlinarith
    rcases hlam with hp | h1
    · rcases hp.eq_one_or_self_of_dvd (d i).natAbs ⟨(d j).natAbs * q, hlam_fac⟩ with h1' | hself
      · omega
      · nlinarith
    · nlinarith
  by_cases hex : ∃ k : Fin D, (d k).natAbs ≠ 1
  · obtain ⟨k, hk⟩ := hex
    have hrest : ∀ i, i ≠ k → (d i).natAbs = 1 := fun i hik ↦ (hatmost i k hik).resolve_right hk
    have hsplit := Finset.mul_prod_erase Finset.univ (fun m ↦ (d m).natAbs) (Finset.mem_univ k)
    have hone : ∏ m ∈ Finset.univ.erase k, (d m).natAbs = 1 :=
      Finset.prod_eq_one fun m hm ↦ hrest m (Finset.ne_of_mem_erase hm)
    rw [hone, mul_one] at hsplit
    exact ⟨k, by rw [← hprod, ← hsplit], hrest⟩
  · push Not at hex
    exact ⟨⟨0, hD⟩, by rw [← hprod, Finset.prod_eq_one fun m _ ↦ hex m, hex ⟨0, hD⟩],
      fun i _ ↦ hex i⟩

private lemma permMatrix_mul_diagonal_mul_permMatrix {D : ℕ}
    (σ : Equiv.Perm (Fin D)) (hσ : σ * σ = 1) (d : Fin D → ℤ) :
    σ.permMatrix ℤ * Matrix.diagonal d * σ.permMatrix ℤ =
      Matrix.diagonal (fun i ↦ d (σ i)) := by
  have hinv : ∀ i : Fin D, σ (σ i) = i := fun i ↦ by
    simpa using Equiv.Perm.congr_fun hσ i
  ext i j
  have hvec : (σ.permMatrix ℤ * Matrix.diagonal d * σ.permMatrix ℤ) *ᵥ
      (Pi.single j (1 : ℤ) : Fin D → ℤ) =
      Matrix.diagonal (fun m ↦ d (σ m)) *ᵥ (Pi.single j (1 : ℤ) : Fin D → ℤ) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec]
    ext m
    simp [Matrix.mulVec_diagonal, hinv m, Pi.single_apply, eq_comm]
  have hcol := congrFun hvec i
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.diagonal_apply] at hcol ⊢
  split_ifs at hcol ⊢ with h <;> simp_all

/-- Corollary 1 (`\label{C1}`, `paper_2c.tex:341-346`): if `A` is a prime matrix (`D > 0`), then its
Smith form is `A = U * diag(1, ..., 1, λ_D) * V` for unimodular matrices `U, V` and a conventional
prime `λ_D`. -/
theorem corollary1_smith_form_of_prime {D : ℕ} (hD : 0 < D) {A : Matrix (Fin D) (Fin D) ℤ}
    (hA : IsPrimeMatrix A) :
    ∃ (U V : Matrix (Fin D) (Fin D) ℤ) (lam : ℕ),
      IsUnimodular U ∧ IsUnimodular V ∧ IsConventionalPrime lam ∧
      A = U * Matrix.diagonal (fun i : Fin D ↦ if (i : ℕ) + 1 = D then (lam : ℤ) else 1) * V := by
  let lam := A.det.natAbs
  have hlam : IsConventionalPrime lam := (proposition2_isPrimeMatrix_iff_det A).mp hA
  obtain ⟨U₀, V₀, d, hU₀, hV₀, hdecomp⟩ := exists_diagonal_decomposition hA.1
  have hprod : (∏ i, (d i).natAbs) = lam := by
    dsimp [lam]
    rw [hdecomp, Matrix.det_mul, Matrix.det_mul, Int.natAbs_mul, Int.natAbs_mul,
      hU₀.natAbs_det_eq_one, hV₀.natAbs_det_eq_one, one_mul, mul_one,
      Matrix.det_diagonal, Int.natAbs_prod]
  obtain ⟨k, hdk, hdrest⟩ := exists_unique_non_one_of_prod_conventionalPrime hD hlam hprod
  let last : Fin D := ⟨D - 1, Nat.sub_lt hD zero_lt_one⟩
  let σ : Equiv.Perm (Fin D) := Equiv.swap k last
  let P : Matrix (Fin D) (Fin D) ℤ := σ.permMatrix ℤ
  have hσ2 : σ * σ = 1 := Equiv.swap_mul_self k last
  have hP2 : P * P = 1 := by
    dsimp [P]; rw [← Matrix.permMatrix_mul, hσ2, Matrix.permMatrix_one]
  have hPu : IsUnimodular P := by
    rw [isUnimodular_iff, Matrix.det_permutation]; exact Units.isUnit _
  let d' : Fin D → ℤ := fun i ↦ d (σ i)
  have hd'_last : (d' last).natAbs = lam := by
    dsimp [d', σ]; rw [Equiv.swap_apply_right]; exact hdk
  have hd'_rest : ∀ i : Fin D, i ≠ last → (d' i).natAbs = 1 := by
    intro i hilast; dsimp [d', σ]
    refine hdrest (Equiv.swap k last i) fun hEq ↦ ?_
    have hi_eq := Equiv.swap_apply_eq_iff.mp hEq
    rw [Equiv.swap_apply_left] at hi_eq; exact hilast hi_eq
  let tgt : Fin D → ℤ := fun i : Fin D ↦ if (i : ℕ) + 1 = D then (lam : ℤ) else 1
  let s : Fin D → ℤ := fun i : Fin D ↦
    if (i : ℕ) + 1 = D then (if 0 ≤ d' last then 1 else -1) else d' i
  let S : Matrix (Fin D) (Fin D) ℤ := Matrix.diagonal s
  have hs_sq : ∀ i : Fin D, s i * s i = 1 := by
    intro i; dsimp [s]; split_ifs with hi hnonneg
    · ring
    · ring
    · have hi' : i ≠ last := fun h ↦ hi (by simp [last, h]; omega)
      have habs : (d' i).natAbs = (1 : ℕ) := hd'_rest i hi'
      rcases Int.natAbs_eq_iff.mp habs with h1 | hm1
      · simp at h1; simp [h1]
      · simp at hm1; simp [hm1]
  have hS2 : S * S = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [S, hs_sq]
    · simp [S, hij]
  have hSu : IsUnimodular S := by
    rw [isUnimodular_iff]
    refine isUnit_iff_exists_inv.mpr ⟨S.det, ?_⟩
    rw [← Matrix.det_mul, hS2, Matrix.det_one]
  have hdiag_eq : Matrix.diagonal d' = S * Matrix.diagonal tgt := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, S, Matrix.mul_diagonal, tgt, s]
      split_ifs with hi hnonneg
      · have hilast : i = last := Fin.ext (by simp [last]; omega)
        subst hilast; simp only [one_mul]
        exact (Int.natAbs_of_nonneg hnonneg).symm.trans (congrArg Nat.cast hd'_last)
      · have hilast : i = last := Fin.ext (by simp [last]; omega)
        subst hilast
        have hneg : d' last < 0 := not_le.mp hnonneg
        have h1 : ((-d' last).natAbs : ℤ) = -d' last := Int.natAbs_of_nonneg (by omega)
        have h2 : (-d' last).natAbs = (d' last).natAbs := Int.natAbs_neg (d' last)
        have h3 : ((d' last).natAbs : ℤ) = (lam : ℤ) := congrArg Nat.cast hd'_last
        omega
      · ring
    · simp [S, hij]
  refine ⟨U₀ * P * S, P * V₀, lam, (hU₀.mul hPu).mul hSu, hPu.mul hV₀, hlam, ?_⟩
  calc
    A = U₀ * ((P * P) * Matrix.diagonal d * (P * P)) * V₀ := by
      rw [hP2, Matrix.one_mul, Matrix.mul_one, hdecomp]
    _ = (U₀ * P) * (P * Matrix.diagonal d * P) * (P * V₀) := by simp only [Matrix.mul_assoc]
    _ = (U₀ * P * S) * Matrix.diagonal tgt * (P * V₀) := by
      rw [permMatrix_mul_diagonal_mul_permMatrix σ hσ2 d, hdiag_eq]; simp only [Matrix.mul_assoc]

/-- Corollary 2 (`\label{C2}`, `paper_2c.tex:352-357`): a family of non-right-associated matrices
whose determinant absolute values are conventional primes is pairwise left co-prime. -/
theorem corollary2_pairwise_coprime_of_prime_det {D L : ℕ}
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ}
    (hdiff : Pairwise fun i j ↦ ¬ RightAssociated (M i) (M j))
    (hprime : ∀ i, IsConventionalPrime (M i).det.natAbs) :
    Pairwise fun i j ↦ IsLeftCoprime (M i) (M j) :=
  fun _ _ hij ↦ proposition1_different_prime_matrices_coprime
    ((proposition2_isPrimeMatrix_iff_det _).mpr (hprime _))
    ((proposition2_isPrimeMatrix_iff_det _).mpr (hprime _))
    (hdiff hij)

private lemma natAbs_det_smul_mem_range {D : ℕ} {B : Matrix (Fin D) (Fin D) ℤ}
    (x : Fin D → ℤ) :
    (B.det.natAbs : ℤ) • x ∈ LinearMap.range B.mulVecLin := by
  have hadj : B *ᵥ (B.adjugate *ᵥ x) = B.det • x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  rcases Int.natAbs_eq_iff.mp (rfl : B.det.natAbs = B.det.natAbs) with hpos | hneg
  · refine ⟨B.adjugate *ᵥ x, ?_⟩
    rw [Matrix.mulVecLin_apply, hadj]; conv_lhs => rw [hpos]
  · refine ⟨-(B.adjugate *ᵥ x), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_neg, hadj]; conv_lhs => rw [hneg]
    rw [neg_smul, neg_neg]

private lemma finite_quotient_range_mulVecLin {D : ℕ} {B : Matrix (Fin D) (Fin D) ℤ}
    (hB : IsNonsingular B) :
    Finite ((Fin D → ℤ) ⧸ LinearMap.range B.mulVecLin) := by
  let d : ℕ := B.det.natAbs
  have hd : 0 < d := Int.natAbs_pos.mpr hB
  refine Finite.of_surjective
    (fun f : Fin D → Fin d ↦ Submodule.Quotient.mk (fun i ↦ (f i : ℤ))) fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  let f : Fin D → Fin d := fun i ↦
    ⟨(x i % (d : ℤ)).toNat, by
      have h1 := Int.emod_nonneg (x i) (by omega : (d : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos (x i) (by omega : (0 : ℤ) < d)
      omega⟩
  refine ⟨f, (Submodule.Quotient.eq _).mpr ?_⟩
  have hdiff : (fun i ↦ (f i : ℤ)) - x = (d : ℤ) • (fun i ↦ -(x i / (d : ℤ))) := by
    ext i
    have hfi : (f i : ℤ) = x i % (d : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg (x i) (by omega))
    have hdiv := Int.mul_ediv_add_emod (x i) (d : ℤ)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hfi]; linarith
  rw [hdiff]
  exact natAbs_det_smul_mem_range _

/-- If two nonsingular integer matrices `A` and `B` are left co-prime and commute, then `A * B` is a
least common right multiple of `[A, B]`. -/
theorem isLCRM_mul_of_commute_of_isLeftCoprime {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℤ}
    (hA : IsNonsingular A) (hB : IsNonsingular B)
    (hcop : IsLeftCoprime A B) (hcomm : Commute A B) :
    IsLCRM (A * B) [A, B] := by
  have hns : ∀ M ∈ [A, B], IsNonsingular M := by
    intro M hM; simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl <;> [exact hA; exact hB]
  rw [isLCRM_iff_range_eq_iInf hns]
  refine ⟨hA.mul hB, le_antisymm ?_ ?_⟩
  · refine le_iInf₂ fun M hM ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl
    · rintro _ ⟨v, rfl⟩; exact ⟨B *ᵥ v, by simp [Matrix.mulVec_mulVec]⟩
    · rintro _ ⟨v, rfl⟩
      refine ⟨A *ᵥ v, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]; rw [hcomm.eq]
  · have : Finite ((Fin D → ℤ) ⧸ LinearMap.range B.mulVecLin) :=
      finite_quotient_range_mulVecLin hB
    have hmap : LinearMap.range B.mulVecLin ≤ (LinearMap.range B.mulVecLin).comap A.mulVecLin := by
      rintro _ ⟨w, rfl⟩
      refine ⟨A *ᵥ w, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]; rw [hcomm.eq]
    let fA := Submodule.mapQ (LinearMap.range B.mulVecLin) (LinearMap.range B.mulVecLin)
      A.mulVecLin hmap
    have hsurj : Function.Surjective fA := by
      intro q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hx : x ∈ LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
        rw [isLeftCoprime_iff_sup_range_eq_top.mp hcop]; trivial
      obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, huv⟩ := Submodule.mem_sup.mp hx
      refine ⟨Submodule.Quotient.mk u, (Submodule.Quotient.eq _).mpr ⟨-v, ?_⟩⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_neg] at huv ⊢
      rw [← huv]; abel
    have hinj : Function.Injective fA := Finite.injective_iff_surjective.mpr hsurj
    intro y hy
    simp only [Submodule.mem_iInf, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hy
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hy
    have hq0 : fA (Submodule.Quotient.mk u) = fA 0 := by
      rw [map_zero]
      change Submodule.Quotient.mk (A.mulVecLin u) = 0
      rw [hu, ← hv]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩
    obtain ⟨w, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).mp (hinj hq0)
    refine ⟨w, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] at hu ⊢; exact hu

private lemma isLeftCoprime_mul_right_of_commute {D : ℕ}
    {M N₁ N₂ : Matrix (Fin D) (Fin D) ℤ}
    (h1 : IsLeftCoprime M N₁) (h2 : IsLeftCoprime M N₂) (hcomm : Commute M N₁) :
    IsLeftCoprime M (N₁ * N₂) := by
  rw [isLeftCoprime_iff_exists_bezout]
  obtain ⟨X₁, Y₁, hXY₁⟩ := isLeftCoprime_iff_exists_bezout.mp h1
  obtain ⟨X₂, Y₂, hXY₂⟩ := isLeftCoprime_iff_exists_bezout.mp h2
  refine ⟨X₁ + N₁ * X₂ * Y₁, Y₂ * Y₁, ?_⟩
  calc
    M * (X₁ + N₁ * X₂ * Y₁) + (N₁ * N₂) * (Y₂ * Y₁)
      = M * X₁ + (M * N₁) * X₂ * Y₁ + N₁ * (N₂ * Y₂) * Y₁ := by
        rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
    _ = M * X₁ + (N₁ * M) * X₂ * Y₁ + N₁ * (N₂ * Y₂) * Y₁ := by rw [hcomm.eq]
    _ = M * X₁ + N₁ * (M * X₂ + N₂ * Y₂) * Y₁ := by
        rw [Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]; rw [add_assoc]
    _ = 1 := by rw [hXY₂, Matrix.mul_one, hXY₁]

private lemma isLeftCoprime_list_prod {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ}
    {Ms : List (Matrix (Fin D) (Fin D) ℤ)}
    (hcop : ∀ N ∈ Ms, IsLeftCoprime M N) (hcomm : ∀ N ∈ Ms, Commute M N) :
    IsLeftCoprime M Ms.prod := by
  induction Ms with
  | nil => exact isLeftCoprime_of_coprime_det (by simp)
  | cons N Ms' ih =>
    rw [List.prod_cons]
    exact isLeftCoprime_mul_right_of_commute (hcop N (List.mem_cons_self ..))
      (ih (fun K hK ↦ hcop K (List.mem_cons_of_mem _ hK))
        (fun K hK ↦ hcomm K (List.mem_cons_of_mem _ hK)))
      (hcomm N (List.mem_cons_self ..))

private lemma commute_list_prod {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ}
    {Ms : List (Matrix (Fin D) (Fin D) ℤ)} (hcomm : ∀ N ∈ Ms, Commute M N) :
    Commute M Ms.prod := by
  induction Ms with
  | nil => simp [Commute, SemiconjBy]
  | cons N Ms' ih =>
    rw [List.prod_cons]
    exact (hcomm N (List.mem_cons_self ..)).mul_right
      (ih fun K hK ↦ hcomm K (List.mem_cons_of_mem _ hK))

private lemma isLCRM_singleton {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ} (hM : IsNonsingular M) :
    IsLCRM M [M] := by
  have hns : ∀ K ∈ [M], IsNonsingular K := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact hM
  rw [isLCRM_iff_range_eq_iInf hns]
  exact ⟨hM, le_antisymm (by simp) (iInf₂_le M (List.mem_cons_self ..))⟩

/-- Proposition 5 (`\label{P6}`, `paper_2c.tex:479-485`): if a list of pairwise different
(non-right-associated) integer matrices are all prime and pairwise commute, then their product
is their least common right multiple. -/
theorem proposition6_prod_eq_lcrm {D : ℕ} {Ms : List (Matrix (Fin D) (Fin D) ℤ)}
    (hdiff : Ms.Pairwise fun A B ↦ ¬ RightAssociated A B)
    (hprime : ∀ M ∈ Ms, IsPrimeMatrix M)
    (hcomm : Ms.Pairwise Commute) :
    IsLCRM Ms.prod Ms := by
  induction Ms with
  | nil =>
    rw [List.prod_nil, isLCRM_iff_range_eq_iInf (by simp)]
    exact ⟨isNonsingular_one, by simp [Matrix.mulVecLin_one, LinearMap.range_id]⟩
  | cons M Ms' ih =>
    rw [List.pairwise_cons] at hdiff hcomm
    have hM_prime : IsPrimeMatrix M := hprime M (List.mem_cons_self ..)
    have hMs'_prime : ∀ N ∈ Ms', IsPrimeMatrix N :=
      fun N hN ↦ hprime N (List.mem_cons_of_mem _ hN)
    have hih : IsLCRM Ms'.prod Ms' := ih hdiff.2 hMs'_prime hcomm.2
    have hcop_prod : IsLeftCoprime M Ms'.prod := isLeftCoprime_list_prod
      (fun N hN ↦ proposition1_different_prime_matrices_coprime hM_prime (hMs'_prime N hN)
        (hdiff.1 N hN))
      hcomm.1
    have hpair : IsLCRM (M * Ms'.prod) [M, Ms'.prod] :=
      isLCRM_mul_of_commute_of_isLeftCoprime hM_prime.1 hih.1.1 hcop_prod
        (commute_list_prod hcomm.1)
    have hforall₂ : List.Forall₂ IsLCRM [M, Ms'.prod] [[M], Ms'] :=
      List.Forall₂.cons (isLCRM_singleton hM_prime.1) (List.Forall₂.cons hih List.Forall₂.nil)
    simpa using isLCRM_flatten hforall₂ hpair

end PropositionsAndCorollaries

section CommutingParametricFamily

/-- Parametric family of `2 × 2` commuting integer matrices from equation `(2.2)`
(`paper_2c.tex:504-508`): `A(a, b) = !![a, -α * b; b, a - β * b]`. -/
@[expose] def commutingParamMatrix (α β a b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![a, -α * b; b, a - β * b]

theorem commutingParamMatrix_def (α β a b : ℤ) :
    commutingParamMatrix α β a b = !![a, -α * b; b, a - β * b] := rfl

@[simp]
theorem commutingParamMatrix_det (α β a b : ℤ) :
    (commutingParamMatrix α β a b).det = a * (a - β * b) + α * b ^ 2 := by
  simp [commutingParamMatrix, Matrix.det_fin_two]; ring

/-- Equation `(2.2)` (`paper_2c.tex:510-511`): for fixed `α, β : ℤ`, any two matrices
`commutingParamMatrix α β a₁ b₁` and `commutingParamMatrix α β a₂ b₂` commute. -/
theorem commutingParamMatrix_commute (α β a₁ b₁ a₂ b₂ : ℤ) :
    Commute (commutingParamMatrix α β a₁ b₁) (commutingParamMatrix α β a₂ b₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [commutingParamMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Combining Corollary 2 and Proposition 6 (`paper_2c.tex:512-520`): for fixed `α, β : ℤ` and a
list of parameter pairs `params : List (ℤ × ℤ)` yielding pairwise non-right-associated
matrices `commutingParamMatrix α β p.1 p.2` whose determinant absolute values are conventional
primes, the product of the resulting matrices is their least common right multiple. -/
theorem commutingParamMatrix_prod_isLCRM (α β : ℤ) (params : List (ℤ × ℤ))
    (hdiff : (params.map fun p ↦ commutingParamMatrix α β p.1 p.2).Pairwise
      fun A B ↦ ¬ RightAssociated A B)
    (hprime : ∀ p ∈ params, IsConventionalPrime (commutingParamMatrix α β p.1 p.2).det.natAbs) :
    IsLCRM (params.map fun p ↦ commutingParamMatrix α β p.1 p.2).prod
      (params.map fun p ↦ commutingParamMatrix α β p.1 p.2) := by
  have hcomm : (params.map fun p ↦ commutingParamMatrix α β p.1 p.2).Pairwise Commute := by
    clear hdiff hprime
    induction params with
    | nil => exact List.Pairwise.nil
    | cons p ps ih =>
      rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun M hM ↦ ?_, ih⟩
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hM
      exact commutingParamMatrix_commute α β p.1 p.2 q.1 q.2
  refine proposition6_prod_eq_lcrm hdiff ?_ hcomm
  intro M hM
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hM
  exact (proposition2_isPrimeMatrix_iff_det _).mpr (hprime p hp)

end CommutingParametricFamily

end Papers.arxiv_2505_00862
