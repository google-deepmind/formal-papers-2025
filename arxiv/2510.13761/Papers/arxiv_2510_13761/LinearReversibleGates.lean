module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Nemirovsky, Lee Peleg, Amit Ben
   Kish, Yotam Shapira, "Reduced constant-cost implementations of Clifford operations using
   global interactions", arXiv:2510.13761, https://arxiv.org/abs/2510.13761. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13761.CliffordGroup

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring

/-!
# Linear Reversible (`-CX-`) and `CNOT` Clifford Gates

This module constructs genuine `2^n × 2^n` unitary matrix realizations of arbitrary linear
reversible (`-CX-`, `|v⟩ ↦ |M v⟩`) and two-qubit `CNOT_{i → j}` operations (`arXiv:2510.13761`,
`main.tex:95, 165-177`) inside `cliffordGroup n`, proves Eqs. (9) and (10), and
proves `≤ n^2` `CNOT` universality for arbitrary `M ∈ GL (Fin n) (ZMod 2)` via Gaussian
elimination.

## Main definitions

- `Papers.arxiv_2510_13761.cxMat`, `Papers.arxiv_2510_13761.cxGate`: linear reversible
  `-CX-` gate `|v⟩ ↦ |M v⟩` for `M ∈ GL (Fin n) (ZMod 2)`.
- `Papers.arxiv_2510_13761.cnotGL`, `Papers.arxiv_2510_13761.cnotGate`: elementary `CNOT`
  transvection `I + E_{j, i}` and corresponding `CNOT_{i → j}` gate (`main.tex:165`).

## Main results

- `Papers.arxiv_2510_13761.symplecticHom_cxGate`: exact Eq. (10) (`main.tex:173-177`).
- `Papers.arxiv_2510_13761.symplecticHom_cnotGate`: exact Eq. (9) (`main.tex:165-169`).
- `Papers.arxiv_2510_13761.exists_cnot_list_eq_gl`,
  `Papers.arxiv_2510_13761.exists_cnot_list_eq_cxGate`: every `M ∈ GL (Fin n) (ZMod 2)` and
  every `cxGate M` is a product of at most `n ^ 2` `CNOT` gates (`main.tex:95`).
-/

public section

namespace Papers.arxiv_2510_13761

open InformationTheory.Coding
open scoped Matrix

private lemma zmod2_cases_lr (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod2_add_self_lr (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma gl_mul_inv {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) *
      ((M⁻¹ : GL (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by
  exact_mod_cast M.mul_inv

private lemma gl_inv_mul {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    ((M⁻¹ : GL (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 2)) *
      (M : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by
  exact_mod_cast M.inv_mul

/-- Linear reversible `-CX-` unitary matrix acting on computational basis states as
`|v⟩ ↦ |M v⟩` (`main.tex:95`). -/
def cxMat {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.of fun u v ↦ if u = (M : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ v then 1 else 0

/-- Identity linear reversible matrix equals `1`. -/
theorem cxMat_one (n : ℕ) : cxMat (1 : GL (Fin n) (ZMod 2)) = 1 := by
  ext u v; simp [cxMat, Matrix.one_apply]

/-- `cxMat` is multiplicative on `GL (Fin n) (ZMod 2)`. -/
theorem cxMat_mul {n : ℕ} (M₁ M₂ : GL (Fin n) (ZMod 2)) :
    cxMat (M₁ * M₂) = cxMat M₁ * cxMat M₂ := by
  ext u v
  rw [Matrix.mul_apply, cxMat, Matrix.of_apply]
  rw [Finset.sum_eq_single ((M₂ : Matrix _ _ _) *ᵥ v)]
  · simp [cxMat, Matrix.mulVec_mulVec]
  · intro w _ hw; simp [cxMat, hw]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Conjugate transpose of `cxMat M` equals `cxMat M⁻¹`. -/
theorem cxMat_conjTranspose {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    (cxMat M)ᴴ = cxMat M⁻¹ := by
  ext u v
  simp only [Matrix.conjTranspose_apply, cxMat, Matrix.of_apply]
  have hiff : v = (M : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ u ↔
      u = ((M⁻¹ : GL (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ v := by
    constructor
    · intro h
      rw [h, Matrix.mulVec_mulVec, gl_inv_mul M, Matrix.one_mulVec]
    · intro h
      rw [h, Matrix.mulVec_mulVec, gl_mul_inv M, Matrix.one_mulVec]
  split_ifs with h1 h2 h3
  · simp
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h3)).elim
  · simp

/-- `cxMat M` is unitary. -/
theorem cxMat_mem_unitaryGroup {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    cxMat M ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, cxMat_conjTranspose,
    ← cxMat_mul, inv_mul_cancel, cxMat_one]

private lemma cxMat_conj_siteX {n : ℕ} (M : GL (Fin n) (ZMod 2)) (k : Fin n) :
    cxMat M * (siteX k).toMatrix * (cxMat M)ᴴ =
      (PauliOp.pauliX ((M : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ Pi.single k 1)).toMatrix := by
  let Minv : Matrix (Fin n) (Fin n) (ZMod 2) := (M⁻¹ : GL (Fin n) (ZMod 2))
  rw [cxMat_conjTranspose]
  ext u v
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (Minv *ᵥ v)]
  · rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (Minv *ᵥ v + Pi.single k 1)]
    · rw [siteX_toMatrix_apply]
      simp only [cxMat, Minv, PauliOp.toMatrix_apply, PauliOp.phase_pauliX, PauliOp.xVec_pauliX,
        PauliOp.zVec_pauliX, ZMod.val_zero, pow_zero, Pi.zero_apply, zero_mul,
        Finset.prod_const_one, Matrix.of_apply, ↓reduceIte, mul_one]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, gl_mul_inv M, Matrix.one_mulVec]
    · intro w _ hw; rw [siteX_toMatrix_apply]; simp [hw]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro w _ hw
    have h0 : cxMat M⁻¹ w v = 0 := by
      simp only [cxMat, Matrix.of_apply]
      split_ifs with h
      · exact (hw h).elim
      · rfl
    rw [h0, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma cxMat_conj_siteZ {n : ℕ} (M : GL (Fin n) (ZMod 2)) (k : Fin n) :
    cxMat M * (siteZ k).toMatrix * (cxMat M)ᴴ =
      (PauliOp.pauliZ (((M : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ)⁻¹ *ᵥ Pi.single k 1)).toMatrix := by
  let Minv : Matrix (Fin n) (Fin n) (ZMod 2) := (M⁻¹ : GL (Fin n) (ZMod 2))
  rw [cxMat_conjTranspose, siteZ_toMatrix_eq_diagonal]
  ext u v
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (Minv *ᵥ v)]
  · rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (Minv *ᵥ v)]
    · simp only [cxMat, Minv, Matrix.diagonal_apply, ↓reduceIte, mul_one, Matrix.of_apply,
        PauliOp.toMatrix_apply, PauliOp.phase_pauliZ, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ,
        ZMod.val_zero, pow_zero, one_mul, add_zero]
      have hMv : (M : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ (Minv *ᵥ v) = v := by
        rw [Matrix.mulVec_mulVec, gl_mul_inv M, Matrix.one_mulVec]
      change (if u = (M : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ (Minv *ᵥ v) then 1 else 0) *
          (-1 : ℂ) ^ ((Minv *ᵥ v) k).val = _
      rw [hMv]
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, one_mul]
        have hinv_T : ((M : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ)⁻¹ = Minvᵀ := by
          have hmul : ((M : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ) * Minvᵀ = 1 := by
            rw [← Matrix.transpose_mul, gl_inv_mul M, Matrix.transpose_one]
          exact Matrix.inv_eq_right_inv hmul
        have hprod :
            (∏ q : Fin n,
              (-1 : ℂ) ^ ((((M : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ)⁻¹ *ᵥ Pi.single k 1) q *
                u q).val) =
              (-1 : ℂ) ^ ((((M : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ)⁻¹ *ᵥ Pi.single k 1) ⬝ᵥ
                u).val := by
          have hlem : ∀ (s : Finset (Fin n)) (f : Fin n → ZMod 2),
              (∏ q ∈ s, (-1 : ℂ) ^ (f q).val) = (-1 : ℂ) ^ (∑ q ∈ s, f q).val := by
            intro s f
            classical
            induction s using Finset.induction with
            | empty => simp
            | insert a t hat ih =>
              rw [Finset.prod_insert hat, Finset.sum_insert hat, ih]
              rcases zmod2_cases_lr (f a) with h1 | h1 <;>
                rcases zmod2_cases_lr (∑ q ∈ t, f q) with h2 | h2 <;>
                simp [h1, h2, zmod2_add_self_lr, ZMod.val_one]
          exact hlem Finset.univ _
        rw [hprod, hinv_T, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
          dotProduct_single, mul_one]
      · simp [huv]
    · intro w _ hw; simp [hw]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro w _ hw
    have h0 : cxMat M⁻¹ w v = 0 := by
      simp only [cxMat, Matrix.of_apply]
      split_ifs with h
      · exact (hw h).elim
      · rfl
    rw [h0, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Linear reversible `-CX-` gate `cxGate M` bundled as an element of `cliffordGroup n`. -/
noncomputable def cxGate {n : ℕ} (M : GL (Fin n) (ZMod 2)) : cliffordGroup n :=
  ⟨⟨cxMat M, cxMat_mem_unitaryGroup M⟩,
    mem_cliffordGroup_of_site_generators ⟨cxMat M, cxMat_mem_unitaryGroup M⟩
      (fun k ↦ ⟨_, cxMat_conj_siteX M k⟩)
      (fun k ↦ ⟨_, cxMat_conj_siteZ M k⟩)⟩

/-- Underlying matrix of `cxGate M` is `cxMat M`. -/
@[simp]
theorem cxGate_coe {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    ((cxGate M : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) : Matrix _ _ ℂ) = cxMat M := by
  rfl

/-- `cxGate 1 = 1`. -/
theorem cxGate_one (n : ℕ) : cxGate (1 : GL (Fin n) (ZMod 2)) = 1 := by
  ext u v; exact congrFun₂ (cxMat_one n) u v

/-- `cxGate` is multiplicative on `GL (Fin n) (ZMod 2)`. -/
theorem cxGate_mul {n : ℕ} (M₁ M₂ : GL (Fin n) (ZMod 2)) :
    cxGate (M₁ * M₂) = cxGate M₁ * cxGate M₂ := by
  ext u v; exact congrFun₂ (cxMat_mul M₁ M₂) u v

/-- **Eq. (10) (`main.tex:173-177`)**: `symplecticHom n (cxGate M) = sympCX M (Mᵀ)⁻¹`. -/
theorem symplecticHom_cxGate {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    (symplecticHom n (cxGate M) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) =
      sympCX (M : Matrix (Fin n) (Fin n) (ZMod 2)) ((M : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ)⁻¹ := by
  refine symplecticHom_eq_of_site_generators (cxGate M)
    (sympCX (M : Matrix _ _ _) ((M : Matrix _ _ _)ᵀ)⁻¹) ?_ ?_
  · intro k
    have hconj := cliffordConjPauli_eq_of_conj (cxGate M) (cxMat_conj_siteX M k)
    rw [hconj, Matrix.mulVec_single_one]
    ext r; cases r with
    | inl i => simp
    | inr i => simp
  · intro k
    have hconj := cliffordConjPauli_eq_of_conj (cxGate M) (cxMat_conj_siteZ M k)
    rw [hconj, Matrix.mulVec_single_one]
    ext r; cases r with
    | inl i => simp
    | inr i => simp

private lemma transvection_sq {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (1 + Matrix.single a b (1 : ZMod 2)) * (1 + Matrix.single a b (1 : ZMod 2)) = 1 := by
  have h0 : Matrix.single a b (1 : ZMod 2) * Matrix.single a b (1 : ZMod 2) = 0 := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : a = r ∧ b = k
    · have hne : r ≠ k := fun hrk ↦ hab (h1.1.trans (hrk.trans h1.2.symm))
      simp [h1, hne]
    · simp [h1]
  rw [mul_add, add_mul, add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    h0, add_zero, add_assoc]
  have hadd : Matrix.single a b (1 : ZMod 2) + Matrix.single a b 1 = 0 := by
    ext r c; exact zmod2_add_self_lr _
  rw [hadd, add_zero]

/-- Elementary transvection matrix `I + E_{j, i} ∈ GL (Fin n) (ZMod 2)` for `i ≠ j`, corresponding
to `CNOT_{i → j}`. -/
def cnotGL {n : ℕ} {i j : Fin n} (hij : i ≠ j) : GL (Fin n) (ZMod 2) :=
  ⟨1 + Matrix.single j i 1, 1 + Matrix.single j i 1,
    transvection_sq hij.symm, transvection_sq hij.symm⟩

/-- Underlying matrix of `cnotGL hij` is `1 + E_{j, i}`. -/
@[simp]
theorem cnotGL_coe {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (cnotGL hij : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 + Matrix.single j i 1 := by
  rfl

/-- `CNOT_{i → j}` gate (`i ≠ j`) as an element of `cliffordGroup n` (`main.tex:165`). -/
noncomputable def cnotGate {n : ℕ} {i j : Fin n} (hij : i ≠ j) : cliffordGroup n :=
  cxGate (cnotGL hij)

/-- `cnotGate hij` equals `cxGate (cnotGL hij)`. -/
@[simp]
theorem cnotGate_eq_cxGate {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    cnotGate hij = cxGate (cnotGL hij) := by
  rfl

/-- **Eq. (9) (`main.tex:165-169`)**:
`symplecticHom n (cnotGate hij) = sympCNOT i j`. -/
theorem symplecticHom_cnotGate {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (symplecticHom n (cnotGate hij) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) =
      sympCNOT i j := by
  rw [cnotGate, symplecticHom_cxGate, sympCNOT_eq_sympCX]
  congr 1
  have htr : ((cnotGL hij : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ) =
      1 + Matrix.single i j (1 : ZMod 2) := by
    change (1 + Matrix.single j i (1 : ZMod 2))ᵀ = _
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_single]
  rw [htr]
  exact Matrix.inv_eq_right_inv (transvection_sq hij)

/-- **CNOT universality via Gaussian elimination (`main.tex:95`)**: every linear reversible matrix
`M ∈ GL (Fin n) (ZMod 2)` is a product of at most `n ^ 2` elementary `CNOT` matrices `cnotGL`. -/
theorem exists_cnot_list_eq_gl {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    ∃ L : List {p : Fin n × Fin n // p.1 ≠ p.2},
      L.length ≤ n ^ 2 ∧
        (L.map fun p ↦ cnotGL p.2).prod = M := by
  let rowAdd (r s : Fin n) (hrs : r ≠ s) : GL (Fin n) (ZMod 2) := cnotGL hrs
  have hrowAdd_mul : ∀ (r s : Fin n) (hrs : r ≠ s) (A : Matrix (Fin n) (Fin n) (ZMod 2))
      (a b : Fin n),
      ((rowAdd r s hrs : Matrix (Fin n) (Fin n) (ZMod 2)) * A) a b =
        if a = s then A s b + A r b else A a b := by
    intro r s hrs A a b
    change ((1 + Matrix.single s r (1 : ZMod 2)) * A) a b = _
    rw [add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
    by_cases has : a = s
    · subst has
      simp only [↓reduceIte]
      congr 1
      rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hkr; simp [Ne.symm hkr]
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    · simp only [has, ↓reduceIte]
      have h0 : (∑ k : Fin n, Matrix.single s r (1 : ZMod 2) a k * A k b) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm has]
      rw [h0, add_zero]
  have helim_set : ∀ (k : Fin n) (S : Finset (Fin n)), k ∉ S →
      ∀ A : GL (Fin n) (ZMod 2), (A : Matrix (Fin n) (Fin n) (ZMod 2)) k k = 1 →
      ∃ L : List {p : Fin n × Fin n // p.1 ≠ p.2},
        L.length ≤ S.card ∧
        let B : GL (Fin n) (ZMod 2) := (L.map fun p ↦ cnotGL p.2).prod * A
        (∀ a ∉ S, ∀ b,
          (B : Matrix (Fin n) (Fin n) (ZMod 2)) a b =
            (A : Matrix (Fin n) (Fin n) (ZMod 2)) a b) ∧
        (∀ a ∈ S, (B : Matrix (Fin n) (Fin n) (ZMod 2)) a k = 0) ∧
        (∀ a ∈ S, ∀ b, (A : Matrix (Fin n) (Fin n) (ZMod 2)) k b = 0 →
          (B : Matrix (Fin n) (Fin n) (ZMod 2)) a b =
            (A : Matrix (Fin n) (Fin n) (ZMod 2)) a b) := by
    intro k S hkS
    classical
    induction S using Finset.induction with
    | empty =>
      intro A _
      exact ⟨[], by simp, fun a _ b ↦ by simp, fun a ha ↦ by simp at ha,
        fun a ha ↦ by simp at ha⟩
    | insert s t hst ih =>
      intro A hAkk
      have hks : k ≠ s := fun h ↦ hkS (h ▸ Finset.mem_insert_self s t)
      have hkt : k ∉ t := fun h ↦ hkS (Finset.mem_insert_of_mem h)
      obtain ⟨Lt, hLt_len, hLt_out, hLt_zero, hLt_pres⟩ := ih hkt A hAkk
      let At : GL (Fin n) (ZMod 2) := (Lt.map fun p ↦ cnotGL p.2).prod * A
      have hAt_kk : (At : Matrix (Fin n) (Fin n) (ZMod 2)) k k = 1 := by
        rw [hLt_out k hkt k, hAkk]
      by_cases hsk : (At : Matrix (Fin n) (Fin n) (ZMod 2)) s k = 0
      · refine ⟨Lt, le_trans hLt_len (by rw [Finset.card_insert_of_notMem hst]; omega),
          ?_, ?_, ?_⟩
        · intro a ha b
          exact hLt_out a (fun h ↦ ha (Finset.mem_insert_of_mem h)) b
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | hat
          · exact hsk
          · exact hLt_zero a hat
        · intro a ha b hAkb
          rcases Finset.mem_insert.mp ha with rfl | hat
          · exact hLt_out a hst b
          · exact hLt_pres a hat b hAkb
      · have hsk1 : (At : Matrix (Fin n) (Fin n) (ZMod 2)) s k = 1 :=
          (zmod2_cases_lr _).resolve_left hsk
        let L' : List {p : Fin n × Fin n // p.1 ≠ p.2} := ⟨(k, s), hks⟩ :: Lt
        have hL'_eq : (L'.map fun p ↦ cnotGL p.2).prod * A = cnotGL hks * At := by
          simp only [L', At, List.map_cons, List.prod_cons, mul_assoc]
        refine ⟨L', ?_, ?_, ?_, ?_⟩
        · simp only [L', List.length_cons, Finset.card_insert_of_notMem hst]; omega
        · intro a ha b
          have has : a ≠ s := fun h ↦ ha (h ▸ Finset.mem_insert_self s t)
          have hat : a ∉ t := fun h ↦ ha (Finset.mem_insert_of_mem h)
          rw [hL'_eq, Units.val_mul,
            hrowAdd_mul k s hks (At : Matrix (Fin n) (Fin n) (ZMod 2)) a b]
          simp only [has, ↓reduceIte]
          exact hLt_out a hat b
        · intro a ha
          rw [hL'_eq, Units.val_mul,
            hrowAdd_mul k s hks (At : Matrix (Fin n) (Fin n) (ZMod 2)) a k]
          rcases Finset.mem_insert.mp ha with rfl | hat
          · simp only [↓reduceIte, hsk1, hAt_kk, zmod2_add_self_lr]
          · have has : a ≠ s := fun h ↦ hst (h ▸ hat)
            simp only [has, ↓reduceIte]
            exact hLt_zero a hat
        · intro a ha b hAkb
          rw [hL'_eq, Units.val_mul,
            hrowAdd_mul k s hks (At : Matrix (Fin n) (Fin n) (ZMod 2)) a b]
          rcases Finset.mem_insert.mp ha with rfl | hat
          · have hAt_kb : (At : Matrix (Fin n) (Fin n) (ZMod 2)) k b = 0 := by
              rw [hLt_out k hkt b, hAkb]
            simp only [↓reduceIte, hAt_kb, add_zero]
            exact hLt_out a hst b
          · have has : a ≠ s := fun h ↦ hst (h ▸ hat)
            simp only [has, ↓reduceIte]
            exact hLt_pres a hat b hAkb
  have hfwd : ∀ m : ℕ, m ≤ n →
      ∃ L : List {p : Fin n × Fin n // p.1 ≠ p.2},
        L.length ≤ ∑ j ∈ Finset.range m, (n - j) ∧
        let U : GL (Fin n) (ZMod 2) := (L.map fun p ↦ cnotGL p.2).prod * M
        (∀ j : Fin n, j.val < m → (U : Matrix (Fin n) (Fin n) (ZMod 2)) j j = 1) ∧
        (∀ i j : Fin n, j.val < m → j.val < i.val →
          (U : Matrix (Fin n) (Fin n) (ZMod 2)) i j = 0) := by
    intro m hm
    induction m with
    | zero => exact ⟨[], by simp, fun j hj ↦ by omega, fun i j hj ↦ by omega⟩
    | succ m ih =>
      obtain ⟨Lm, hLm_len, hUm_diag, hUm_low⟩ := ih (Nat.le_of_succ_le hm)
      let Um : GL (Fin n) (ZMod 2) := (Lm.map fun p ↦ cnotGL p.2).prod * M
      let k : Fin n := ⟨m, hm⟩
      have hpivot : ∃ r : Fin n, m ≤ r.val ∧ (Um : Matrix (Fin n) (Fin n) (ZMod 2)) r k = 1 := by
        by_contra hno
        push Not at hno
        have hzero_ge : ∀ r : Fin n, m ≤ r.val →
            (Um : Matrix (Fin n) (Fin n) (ZMod 2)) r k = 0 := fun r hr ↦
          (zmod2_cases_lr _).resolve_right (hno r hr)
        let f : (Fin (m + 1) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
          { toFun := fun c i ↦ ∑ j : Fin (m + 1),
              (Um : Matrix (Fin n) (Fin n) (ZMod 2)) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ * c j
            map_add' := fun c₁ c₂ ↦ by
              ext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun a c ↦ by
              ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring }
        have hlt_dim : Module.finrank (ZMod 2) (Fin m → ZMod 2) <
            Module.finrank (ZMod 2) (Fin (m + 1) → ZMod 2) := by
          simp
        have hnot_inj : ¬ Function.Injective f := fun hinj ↦
          not_le_of_gt hlt_dim (LinearMap.finrank_le_finrank_of_injective hinj)
        rw [injective_iff_map_eq_zero] at hnot_inj
        push Not at hnot_inj
        obtain ⟨c, hfc, hc_ne⟩ := hnot_inj
        let v : Fin n → ZMod 2 := fun j ↦ if h : j.val < m + 1 then c ⟨j.val, h⟩ else 0
        have hv_ne : v ≠ 0 := by
          intro hv0
          apply hc_ne; ext j
          have hj := congrFun hv0 ⟨j.val, by omega⟩
          have hvj : v ⟨j.val, by omega⟩ = c j := by
            dsimp only [v]
            split_ifs with h
            · rfl
            · exact (h j.isLt).elim
          rw [Pi.zero_apply, hvj] at hj
          exact hj
        have hUmv : (Um : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ v = 0 := by
          ext i
          rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
          by_cases him : i.val < m
          · have hi := congrFun hfc ⟨i.val, him⟩
            rw [Pi.zero_apply] at hi
            rw [← hi]
            change ∑ j : Fin n, (Um : Matrix (Fin n) (Fin n) (ZMod 2)) i j * v j =
              ∑ j : Fin (m + 1),
                (Um : Matrix (Fin n) (Fin n) (ZMod 2)) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ * c j
            rw [← Finset.sum_subset
              (Finset.subset_univ (Finset.univ.filter fun j : Fin n ↦ j.val < m + 1))]
            · refine Finset.sum_nbij'
                (fun j : Fin n ↦ if h : j.val < m + 1 then ⟨j.val, h⟩ else ⟨0, Nat.succ_pos m⟩)
                (fun j : Fin (m + 1) ↦ ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_ ?_
              · intro j _; exact Finset.mem_univ _
              · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
              · intro j hj
                have hlt : j.val < m + 1 := (Finset.mem_filter.mp hj).2
                ext; simp [hlt]
              · intro j _; ext; simp [j.isLt]
              · intro j hj
                have hlt : j.val < m + 1 := (Finset.mem_filter.mp hj).2
                have hvj : v j = c ⟨j.val, hlt⟩ := by dsimp only [v]; split_ifs; rfl
                simp only [hlt, ↓reduceDIte, hvj]
            · intro j _ hj
              have hge : ¬ j.val < m + 1 := by simpa using hj
              have hv0 : v j = 0 := by dsimp only [v]; split_ifs; rfl
              rw [hv0, mul_zero]
          · refine Finset.sum_eq_zero fun j _ ↦ ?_
            by_cases hjm : j.val < m
            · rw [hUm_low i j hjm (by omega), zero_mul]
            · by_cases hjm1 : j.val < m + 1
              · have hjk : j = k := by ext; simp [k]; omega
                subst hjk
                rw [hzero_ge i (by omega), zero_mul]
              · have hv0 : v j = 0 := by dsimp only [v]; split_ifs; rfl
                rw [hv0, mul_zero]
        have hv0 : v = 0 := by
          calc v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
            _ = (((Um⁻¹ : GL (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 2)) *
                  (Um : Matrix (Fin n) (Fin n) (ZMod 2))) *ᵥ v := by rw [gl_inv_mul Um]
            _ = ((Um⁻¹ : GL (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ
                  ((Um : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = 0 := by rw [hUmv, Matrix.mulVec_zero]
        exact hv_ne hv0
      obtain ⟨r, hr_ge, hUm_rk⟩ := hpivot
      let Lpiv : List {p : Fin n × Fin n // p.1 ≠ p.2} :=
        if h : (Um : Matrix (Fin n) (Fin n) (ZMod 2)) k k = 1 then []
        else [⟨(r, k), show r ≠ k from fun hEq ↦ h (hEq ▸ hUm_rk)⟩]
      let Upiv : GL (Fin n) (ZMod 2) := (Lpiv.map fun p ↦ cnotGL p.2).prod * Um
      have hLpiv_len : Lpiv.length ≤ 1 := by dsimp [Lpiv]; split_ifs <;> simp
      have hUpiv_kk : (Upiv : Matrix (Fin n) (Fin n) (ZMod 2)) k k = 1 := by
        by_cases hkk : (Um : Matrix (Fin n) (Fin n) (ZMod 2)) k k = 1
        · have hUp : Upiv = Um := by simp [Upiv, Lpiv, hkk]
          rw [hUp, hkk]
        · have hkk0 : (Um : Matrix (Fin n) (Fin n) (ZMod 2)) k k = 0 :=
            (zmod2_cases_lr _).resolve_right hkk
          have hrk : r ≠ k := fun hEq ↦ hkk (hEq ▸ hUm_rk)
          have hUp : Upiv = cnotGL hrk * Um := by
            simp [Upiv, Lpiv, hkk]
          rw [hUp, Units.val_mul, hrowAdd_mul r k hrk (Um : Matrix (Fin n) (Fin n) (ZMod 2)) k k]
          simp [hkk0, hUm_rk]
      have hUpiv_pres_lt : ∀ i j : Fin n, j.val < m →
          (Upiv : Matrix (Fin n) (Fin n) (ZMod 2)) i j =
            (Um : Matrix (Fin n) (Fin n) (ZMod 2)) i j := by
        intro i j hjm
        by_cases hkk : (Um : Matrix (Fin n) (Fin n) (ZMod 2)) k k = 1
        · have hUp : Upiv = Um := by simp [Upiv, Lpiv, hkk]
          rw [hUp]
        · have hrk : r ≠ k := fun hEq ↦ hkk (hEq ▸ hUm_rk)
          have hUp : Upiv = cnotGL hrk * Um := by
            simp [Upiv, Lpiv, hkk]
          rw [hUp, Units.val_mul, hrowAdd_mul r k hrk (Um : Matrix (Fin n) (Fin n) (ZMod 2)) i j]
          split_ifs with hik
          · subst hik
            rw [hUm_low r j hjm (by omega), add_zero]
          · rfl
      let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ m < i.val
      have hkS : k ∉ S := by simp [S, k]
      have hS_card : S.card ≤ n - 1 - m := by
        have hcard : S.card = n - (m + 1) := by
          refine Finset.card_eq_of_bijective (fun a ha ↦ ⟨m + 1 + a, by omega⟩) ?_ ?_ ?_
          · intro i hi
            have hgt : m < i.val := (Finset.mem_filter.mp hi).2
            refine ⟨i.val - (m + 1), by omega, ?_⟩
            ext; dsimp; omega
          · intro a ha
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
          · intro a b _ _ h
            have := congrArg Fin.val h
            dsimp at this; omega
        omega
      obtain ⟨Lel, hLel_len, hU_out, hU_zero, hU_pres⟩ := helim_set k S hkS Upiv hUpiv_kk
      refine ⟨Lel ++ Lpiv ++ Lm, ?_, ?_, ?_⟩
      · rw [List.length_append, List.length_append, Finset.sum_range_succ]
        omega
      · intro j hj
        have hassoc : ((Lel ++ Lpiv ++ Lm).map fun p ↦ cnotGL p.2).prod * M =
            (Lel.map fun p ↦ cnotGL p.2).prod * Upiv := by
          simp only [List.map_append, List.prod_append, Upiv, Um, mul_assoc]
        rw [hassoc]
        have hjS : j ∉ S := by simp [S]; omega
        rw [hU_out j hjS j]
        by_cases hjm : j.val < m
        · rw [hUpiv_pres_lt j j hjm]; exact hUm_diag j hjm
        · have hjk : j = k := by ext; simp [k]; omega
          subst hjk; exact hUpiv_kk
      · intro i j hj hji
        have hassoc : ((Lel ++ Lpiv ++ Lm).map fun p ↦ cnotGL p.2).prod * M =
            (Lel.map fun p ↦ cnotGL p.2).prod * Upiv := by
          simp only [List.map_append, List.prod_append, Upiv, Um, mul_assoc]
        rw [hassoc]
        by_cases hjm : j.val < m
        · by_cases hiS : i ∈ S
          · rw [hU_pres i hiS j
              (by rw [hUpiv_pres_lt k j hjm]; exact hUm_low k j hjm (by simp [k]; omega))]
            rw [hUpiv_pres_lt i j hjm]; exact hUm_low i j hjm hji
          · rw [hU_out i hiS j, hUpiv_pres_lt i j hjm]; exact hUm_low i j hjm hji
        · have hjk : j = k := by ext; simp [k]; omega
          subst hjk
          exact hU_zero i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa [k] using hji⟩)
  obtain ⟨Lfwd, hLfwd_len, hU_diag, hU_low⟩ := hfwd n le_rfl
  let U : GL (Fin n) (ZMod 2) := (Lfwd.map fun p ↦ cnotGL p.2).prod * M
  have hbwd : ∀ m : ℕ, m ≤ n →
      ∃ L : List {p : Fin n × Fin n // p.1 ≠ p.2},
        L.length ≤ ∑ j ∈ Finset.range m, j ∧
        let V : GL (Fin n) (ZMod 2) := (L.map fun p ↦ cnotGL p.2).prod * U
        (∀ j : Fin n, (V : Matrix (Fin n) (Fin n) (ZMod 2)) j j = 1) ∧
        (∀ i j : Fin n, j.val < i.val → (V : Matrix (Fin n) (Fin n) (ZMod 2)) i j = 0) ∧
        (∀ i j : Fin n, j.val < m → i.val < j.val →
          (V : Matrix (Fin n) (Fin n) (ZMod 2)) i j = 0) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨[], by simp, fun j ↦ by simpa [U] using hU_diag j j.isLt,
        fun i j hij ↦ by simpa [U] using hU_low i j j.isLt hij,
        fun i j hj ↦ by omega⟩
    | succ m ih =>
      obtain ⟨Lm, hLm_len, hVm_diag, hVm_low, hVm_up⟩ := ih (Nat.le_of_succ_le hm)
      let Vm : GL (Fin n) (ZMod 2) := (Lm.map fun p ↦ cnotGL p.2).prod * U
      let k : Fin n := ⟨m, hm⟩
      let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < m
      have hkS : k ∉ S := by simp [S, k]
      have hS_card : S.card = m := by
        refine Finset.card_eq_of_bijective (fun a ha ↦ ⟨a, by omega⟩) ?_ ?_ ?_
        · intro i hi; exact ⟨i.val, (Finset.mem_filter.mp hi).2, rfl⟩
        · intro a ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
        · intro a b _ _ h; exact congrArg Fin.val h
      obtain ⟨Lel, hLel_len, hV_out, hV_zero, hV_pres⟩ := helim_set k S hkS Vm (hVm_diag k)
      refine ⟨Lel ++ Lm, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, Finset.sum_range_succ]
        rw [hS_card] at hLel_len; omega
      · intro j
        have hassoc : ((Lel ++ Lm).map fun p ↦ cnotGL p.2).prod * U =
            (Lel.map fun p ↦ cnotGL p.2).prod * Vm := by
          simp only [List.map_append, List.prod_append, Vm, mul_assoc]
        rw [hassoc]
        by_cases hjS : j ∈ S
        · rw [hV_pres j hjS j (hVm_low k j (Finset.mem_filter.mp hjS).2)]
          exact hVm_diag j
        · rw [hV_out j hjS j]; exact hVm_diag j
      · intro i j hij
        have hassoc : ((Lel ++ Lm).map fun p ↦ cnotGL p.2).prod * U =
            (Lel.map fun p ↦ cnotGL p.2).prod * Vm := by
          simp only [List.map_append, List.prod_append, Vm, mul_assoc]
        rw [hassoc]
        by_cases hiS : i ∈ S
        · have hj_lt : j.val < m := lt_trans hij (Finset.mem_filter.mp hiS).2
          rw [hV_pres i hiS j (hVm_low k j hj_lt)]
          exact hVm_low i j hij
        · rw [hV_out i hiS j]; exact hVm_low i j hij
      · intro i j hjm hij
        have hassoc : ((Lel ++ Lm).map fun p ↦ cnotGL p.2).prod * U =
            (Lel.map fun p ↦ cnotGL p.2).prod * Vm := by
          simp only [List.map_append, List.prod_append, Vm, mul_assoc]
        rw [hassoc]
        by_cases hjm' : j.val < m
        · by_cases hiS : i ∈ S
          · rw [hV_pres i hiS j (hVm_low k j hjm')]
            exact hVm_up i j hjm' hij
          · rw [hV_out i hiS j]; exact hVm_up i j hjm' hij
        · have hjk : j = k := by ext; simp [k]; omega
          subst hjk
          exact hV_zero i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩)
  obtain ⟨Lbwd, hLbwd_len, hV_diag, hV_low, hV_up⟩ := hbwd n le_rfl
  let Ltot := Lbwd ++ Lfwd
  have hprod_eq_one : (Ltot.map fun p ↦ cnotGL p.2).prod * M = 1 := by
    apply Units.ext
    ext i j
    have hassoc : (Ltot.map fun p ↦ cnotGL p.2).prod * M =
        (Lbwd.map fun p ↦ cnotGL p.2).prod * U := by
      simp only [Ltot, List.map_append, List.prod_append, U, mul_assoc]
    rw [hassoc]
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · have hne : i ≠ j := fun h ↦ ne_of_lt hij (congrArg Fin.val h)
      simp [hne, hV_up i j j.isLt hij]
    · have heq : i = j := Fin.ext hij
      subst heq; simp [hV_diag i]
    · have hne : i ≠ j := fun h ↦ ne_of_gt hij (congrArg Fin.val h)
      simp [hne, hV_low i j hij]
  have hrev_mul : ∀ L : List {p : Fin n × Fin n // p.1 ≠ p.2},
      (L.reverse.map fun p ↦ cnotGL p.2).prod * (L.map fun p ↦ cnotGL p.2).prod = 1 := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_cons, List.prod_nil, mul_one]
      have ha_sq : cnotGL a.2 * cnotGL a.2 = 1 := by
        apply Units.ext; exact (cnotGL a.2).mul_inv
      calc (t.reverse.map fun p ↦ cnotGL p.2).prod * cnotGL a.2 *
              (cnotGL a.2 * (t.map fun p ↦ cnotGL p.2).prod)
          = (t.reverse.map fun p ↦ cnotGL p.2).prod *
              ((cnotGL a.2 * cnotGL a.2) * (t.map fun p ↦ cnotGL p.2).prod) := by
            simp only [mul_assoc]
        _ = 1 := by rw [ha_sq, one_mul, ih]
  refine ⟨Ltot.reverse, ?_, ?_⟩
  · rw [List.length_reverse, List.length_append]
    have hsum_eq : (∑ j ∈ Finset.range n, (n - j)) + ∑ j ∈ Finset.range n, j = n ^ 2 := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ j ∈ Finset.range n, (n - j) + j = n := fun j hj ↦
        Nat.sub_add_cancel (le_of_lt (Finset.mem_range.mp hj))
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, sq]
    omega
  · calc (Ltot.reverse.map fun p ↦ cnotGL p.2).prod
        = (Ltot.reverse.map fun p ↦ cnotGL p.2).prod *
            ((Ltot.map fun p ↦ cnotGL p.2).prod * M) := by rw [hprod_eq_one, mul_one]
      _ = ((Ltot.reverse.map fun p ↦ cnotGL p.2).prod *
            (Ltot.map fun p ↦ cnotGL p.2).prod) * M := (mul_assoc _ _ _).symm
      _ = M := by rw [hrev_mul Ltot, one_mul]

/-- Every linear reversible unitary `cxGate M` is a product of at most `n ^ 2` `CNOT` gates
(`main.tex:95`). -/
theorem exists_cnot_list_eq_cxGate {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    ∃ L : List {p : Fin n × Fin n // p.1 ≠ p.2},
      L.length ≤ n ^ 2 ∧
        (L.map fun p ↦ cnotGate p.2).prod = cxGate M := by
  obtain ⟨L, hlen, hprod⟩ := exists_cnot_list_eq_gl M
  refine ⟨L, hlen, ?_⟩
  have hhom : ∀ L' : List {p : Fin n × Fin n // p.1 ≠ p.2},
      (L'.map fun p ↦ cnotGate p.2).prod = cxGate (L'.map fun p ↦ cnotGL p.2).prod := by
    intro L'
    induction L' with
    | nil => simp [cxGate_one]
    | cons a t ih =>
      rw [List.map_cons, List.prod_cons, ih, cnotGate, ← cxGate_mul, List.map_cons, List.prod_cons]
  rw [hhom, hprod]

end Papers.arxiv_2510_13761
