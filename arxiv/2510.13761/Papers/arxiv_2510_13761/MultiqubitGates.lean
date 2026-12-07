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

public import Papers.arxiv_2510_13761.SingleQubitGates

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Programmable Multiqubit Ising Gates and `GCZ`/`GCX` Gates

This module constructs genuine `2^n × 2^n` unitary matrix realizations of all two-qubit and
all-to-all multiqubit entangling gates in `arXiv:2510.13761` (`main.tex:80-160`) inside
`cliffordGroup n`, proves their exact symplectic images under `symplecticHom n`, and supplies
`0`-sorry counterexamples documenting the diagonal-factor discrepancy between literal Eqs.
(1), (6), and (8) (`main.tex:82, 125, 151`).

## Main definitions

- `Papers.arxiv_2510_13761.rotZZHalfMat`, `Papers.arxiv_2510_13761.rotZZHalfGate`,
  `Papers.arxiv_2510_13761.czMat`, `Papers.arxiv_2510_13761.czGate`: two-qubit Ising rotation
  `R_{Z_i Z_j}^{1/2}` (`main.tex:121`) and controlled-`Z` gate `CZ_{i,j}`.
- `Papers.arxiv_2510_13761.pureIsingZMat`, `Papers.arxiv_2510_13761.pureIsingXMat`,
  `Papers.arxiv_2510_13761.pureIsingZGate`: programmable all-to-all multiqubit entangling gates
  `exp(-i (π/4) ∑_{k > j} ξ_{kj} Z_k Z_j)` and `exp(-i (π/4) ∑_{k > j} ξ_{kj} X_k X_j)`.
- `Papers.arxiv_2510_13761.gczSingleQubitLayer`, `Papers.arxiv_2510_13761.gczGate`,
  `Papers.arxiv_2510_13761.gcxGate`: generalized controlled-`Z` and controlled-`X` gates
  realizing Eq. (8) (`main.tex:149-160`).
- `Papers.arxiv_2510_13761.literalUmqZMat`, `Papers.arxiv_2510_13761.literalUmqZGate`:
  literal Eq. (1) (`main.tex:82`) for documenting the diagonal-factor discrepancy.

## Main results

- `Papers.arxiv_2510_13761.symplecticHom_rotZZHalfGate`,
  `Papers.arxiv_2510_13761.symplecticHom_czGate`,
  `Papers.arxiv_2510_13761.literal_eqSzz_counterexample`: exact symplectic matrices of
  `R_{Z_i Z_j}^{1/2}` and `CZ_{i,j}` and `n = 2` counterexample to literal Eq. (6).
- `Papers.arxiv_2510_13761.symplecticHom_gczGate`,
  `Papers.arxiv_2510_13761.symplecticHom_gcxGate`,
  `Papers.arxiv_2510_13761.gczSingleQubitLayer_coe_eq_list_prod`: exact Eq. (8) and
  single-qubit/Ising factorization.
- `Papers.arxiv_2510_13761.literal_eqUmq_eqSUMQ_counterexample_one`,
  `Papers.arxiv_2510_13761.literal_eqUmq_eqSUMQ_counterexample_two`: `n = 1` and `n = 2`
  counterexamples showing literal Eq. (1) does not satisfy Eq. (8).
-/

public section

namespace Papers.arxiv_2510_13761

open InformationTheory.Coding
open scoped Matrix

private lemma zmod2_cases_mg (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod2_add_self_mg (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma list_map_prod_finRange {n : ℕ} {β : Type*} [CommMonoid β] (f : Fin n → β) :
    ((List.finRange n).map f).prod = ∏ k : Fin n, f k := by
  have haux : ∀ L : List (Fin n), L.Nodup → (L.map f).prod = ∏ k ∈ L.toFinset, f k := by
    intro L hnd
    induction L with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      have ha : a ∉ t.toFinset := by simpa using hnd.1
      rw [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.prod_insert ha, ih hnd.2]
  have hto : (List.finRange n).toFinset = Finset.univ := by ext k; simp
  rw [haux _ (List.nodup_finRange n), hto]

private lemma list_map_sum_finRange {n : ℕ} {β : Type*} [AddCommMonoid β] (f : Fin n → β) :
    ((List.finRange n).map f).sum = ∑ k : Fin n, f k := by
  have haux : ∀ L : List (Fin n), L.Nodup → (L.map f).sum = ∑ k ∈ L.toFinset, f k := by
    intro L hnd
    induction L with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      have ha : a ∉ t.toFinset := by simpa using hnd.1
      rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert ha, ih hnd.2]
  have hto : (List.finRange n).toFinset = Finset.univ := by ext k; simp
  rw [haux _ (List.nodup_finRange n), hto]

private lemma list_prod_sympZ {n : ℕ} {ι : Type*} (L : List ι)
    (f : ι → Matrix (Fin n) (Fin n) (ZMod 2)) :
    (L.map fun a ↦ sympZ (f a)).prod = sympZ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih => rw [List.map_cons, List.prod_cons, ih, sympZ_mul, List.map_cons, List.sum_cons]

private lemma clifford_coe_list_prod {n : ℕ} {ι : Type*} (L : List ι) (f : ι → cliffordGroup n) :
    (((L.map f).prod : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) :
      Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) =
      (L.map fun a ↦ ((f a : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) :
        Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)).prod := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    change ((f a).1.1 : Matrix _ _ ℂ) *
      (((t.map f).prod : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) : Matrix _ _ ℂ) = _
    rw [ih]

private lemma symplecticHom_coe_list_prod {n : ℕ} {ι : Type*} (L : List ι)
    (f : ι → cliffordGroup n) :
    (symplecticHom n (L.map f).prod : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) =
      (L.map fun a ↦ (symplecticHom n (f a) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2))).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Submonoid.coe_mul, ih,
      List.map_cons, List.prod_cons]

section TwoQubitIsingAndCZ

/-- Two-qubit Ising rotation `R_{Z_i Z_j}^{1/2} = exp(-i (π/4) Z_i Z_j)` (`main.tex:121`). -/
noncomputable def rotZZHalfMat {n : ℕ} (i j : Fin n) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  NormedSpace.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) • ((siteZ i).toMatrix * (siteZ j).toMatrix))

/-- Diagonal expression for `rotZZHalfMat i j`. -/
theorem rotZZHalfMat_eq_diagonal {n : ℕ} (i j : Fin n) :
    rotZZHalfMat i j = Matrix.diagonal fun v : Fin n → ZMod 2 ↦
      Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) * (-1 : ℂ) ^ (v i + v j).val) := by
  have hZZ : (siteZ i).toMatrix * (siteZ j).toMatrix =
      Matrix.diagonal fun v : Fin n → ZMod 2 ↦ (-1 : ℂ) ^ (v i + v j).val := by
    rw [siteZ_toMatrix_eq_diagonal, siteZ_toMatrix_eq_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext v
    rcases zmod2_cases_mg (v i) with hi | hi <;> rcases zmod2_cases_mg (v j) with hj | hj <;>
      simp [hi, hj, zmod2_add_self_mg, ZMod.val_one]
  rw [rotZZHalfMat, hZZ, ← Matrix.diagonal_smul, exp_diagonal_complex]
  rfl

/-- `rotZZHalfMat i j` is unitary. -/
theorem rotZZHalfMat_mem_unitaryGroup {n : ℕ} (i j : Fin n) :
    rotZZHalfMat i j ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  rw [rotZZHalfMat_eq_diagonal]
  convert diagonal_exp_I_real_mem_unitaryGroup
    (fun v : Fin n → ZMod 2 ↦ -(Real.pi / 4) * (-1 : ℝ) ^ (v i + v j).val) using 2
  ext v; congr 1; push_cast; ring

private lemma rotZZHalfMat_conj_siteX {n : ℕ} {i j : Fin n} (hij : i ≠ j) (m : Fin n) :
    rotZZHalfMat i j * (siteX m).toMatrix * (rotZZHalfMat i j)ᴴ =
      (if m = i then (⟨1, Pi.single m 1, Pi.single m 1 + Pi.single j 1⟩ : PauliOp (Fin n))
       else if m = j then ⟨1, Pi.single m 1, Pi.single i 1 + Pi.single m 1⟩
       else siteX m).toMatrix := by
  rw [rotZZHalfMat_eq_diagonal]
  have hval1 : (1 : ZMod 4).val = 1 := rfl
  let em : Fin n → ZMod 2 := Pi.single m 1
  by_cases hmi : m = i
  · subst hmi
    simp only [↓reduceIte]
    exact diagonal_conj_siteX
      (fun v : Fin n → ZMod 2 ↦
        Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) * (-1 : ℂ) ^ (v m + v j).val))
      m 1 (Pi.single m 1 + Pi.single j 1) fun v ↦ by
      have harg : (v + em) m + (v + em) j = (v m + v j) + 1 := by
        simp only [em, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, add_zero]
        ring
      change Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) *
            (-1 : ℂ) ^ ((v + em) m + (v + em) j).val) *
          star (Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) *
            (-1 : ℂ) ^ (v m + v j).val)) = _
      rw [harg, exp_neg_I_pi_div_four_ratio, hval1, pow_one]
      congr 1
      have hprod :
          (∏ q : Fin n,
            (-1 : ℂ) ^ (((Pi.single m 1 + Pi.single j 1 : Fin n → ZMod 2) q) * v q).val) =
            (-1 : ℂ) ^ (v m).val * (-1 : ℂ) ^ (v j).val := by
        rw [Finset.prod_eq_mul m j hij]
        · simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm]
        · rintro q _ ⟨hqm, hqj⟩
          simp [Pi.single_eq_of_ne hqm, Pi.single_eq_of_ne hqj]
        · intro hm; exact (hm (Finset.mem_univ m)).elim
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      rw [hprod]
      rcases zmod2_cases_mg (v m) with hm | hm <;> rcases zmod2_cases_mg (v j) with hj | hj <;>
        simp [hm, hj, zmod2_add_self_mg, ZMod.val_one]
  · by_cases hmj : m = j
    · subst hmj
      simp only [hmi, ↓reduceIte]
      exact diagonal_conj_siteX
        (fun v : Fin n → ZMod 2 ↦
          Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) * (-1 : ℂ) ^ (v i + v m).val))
        m 1 (Pi.single i 1 + Pi.single m 1) fun v ↦ by
        have harg : (v + em) i + (v + em) m = (v i + v m) + 1 := by
          simp only [em, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero]
          ring
        change Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) *
              (-1 : ℂ) ^ ((v + em) i + (v + em) m).val) *
            star (Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) *
              (-1 : ℂ) ^ (v i + v m).val)) = _
        rw [harg, exp_neg_I_pi_div_four_ratio, hval1, pow_one]
        congr 1
        have hprod :
            (∏ q : Fin n,
              (-1 : ℂ) ^ (((Pi.single i 1 + Pi.single m 1 : Fin n → ZMod 2) q) * v q).val) =
              (-1 : ℂ) ^ (v i).val * (-1 : ℂ) ^ (v m).val := by
          rw [Finset.prod_eq_mul i m hij]
          · simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm]
          · rintro q _ ⟨hqi, hqm⟩
            simp [Pi.single_eq_of_ne hqi, Pi.single_eq_of_ne hqm]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
          · intro hm; exact (hm (Finset.mem_univ m)).elim
        rw [hprod]
        rcases zmod2_cases_mg (v i) with hi | hi <;> rcases zmod2_cases_mg (v m) with hm | hm <;>
          simp [hi, hm, zmod2_add_self_mg, ZMod.val_one]
    · simp only [hmi, hmj, ↓reduceIte]
      have hX : siteX m = ⟨0, Pi.single m 1, 0⟩ := by ext <;> simp
      conv_rhs => rw [hX]
      exact diagonal_conj_siteX
        (fun v : Fin n → ZMod 2 ↦
          Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) * (-1 : ℂ) ^ (v i + v j).val))
        m 0 0 fun v ↦ by
        simp only [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hmi),
          Pi.single_eq_of_ne (Ne.symm hmj), add_zero, ZMod.val_zero, pow_zero, one_mul,
          Pi.zero_apply, zero_mul, Finset.prod_const_one]
        have hmem : Matrix.diagonal (fun w : Fin n → ZMod 2 ↦
            Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) * (-1 : ℂ) ^ (w i + w j).val)) ∈
            Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
          rw [← rotZZHalfMat_eq_diagonal]; exact rotZZHalfMat_mem_unitaryGroup i j
        exact diagonal_mul_star_of_mem_unitaryGroup hmem v

private lemma rotZZHalfMat_conj_siteZ {n : ℕ} (i j m : Fin n) :
    rotZZHalfMat i j * (siteZ m).toMatrix * (rotZZHalfMat i j)ᴴ = (siteZ m).toMatrix := by
  rw [rotZZHalfMat_eq_diagonal]
  have hmem : Matrix.diagonal (fun w : Fin n → ZMod 2 ↦
      Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) * (-1 : ℂ) ^ (w i + w j).val)) ∈
      Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
    rw [← rotZZHalfMat_eq_diagonal]; exact rotZZHalfMat_mem_unitaryGroup i j
  exact diagonal_conj_siteZ _ (diagonal_mul_star_of_mem_unitaryGroup hmem) m

/-- `R_{Z_i Z_j}^{1/2}` (`i ≠ j`) as an element of `cliffordGroup n`. -/
noncomputable def rotZZHalfGate {n : ℕ} {i j : Fin n} (hij : i ≠ j) : cliffordGroup n :=
  ⟨⟨rotZZHalfMat i j, rotZZHalfMat_mem_unitaryGroup i j⟩,
    mem_cliffordGroup_of_site_generators ⟨rotZZHalfMat i j, rotZZHalfMat_mem_unitaryGroup i j⟩
      (fun m ↦ ⟨_, rotZZHalfMat_conj_siteX hij m⟩)
      (fun m ↦ ⟨siteZ m, rotZZHalfMat_conj_siteZ i j m⟩)⟩

/-- Exact symplectic matrix of `R_{Z_i Z_j}^{1/2} = exp(-i (π/4) Z_i Z_j)` (`i ≠ j`): its
lower-left block is `E_{i,i} + E_{j,j} + E_{i,j} + E_{j,i}` (including the diagonal entries
`E_{i,i} + E_{j,j}`, because `R_{Z_i Z_j}^{1/2} X_i (R_{Z_i Z_j}^{1/2})ᴴ = Y_i Z_j`). -/
theorem symplecticHom_rotZZHalfGate {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (symplecticHom n (rotZZHalfGate hij) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) =
      sympZ (Matrix.single i i 1 + Matrix.single j j 1 +
        Matrix.single i j 1 + Matrix.single j i 1) := by
  let M : Matrix (Fin n) (Fin n) (ZMod 2) :=
    Matrix.single i i 1 + Matrix.single j j 1 + Matrix.single i j 1 + Matrix.single j i 1
  refine symplecticHom_eq_of_site_generators (rotZZHalfGate hij) (sympZ M) ?_ ?_
  · intro m
    have hconj := cliffordConjPauli_eq_of_conj (rotZZHalfGate hij) (rotZZHalfMat_conj_siteX hij m)
    rw [hconj, Matrix.mulVec_single_one]
    by_cases hmi : m = i
    · subst hmi
      simp only [↓reduceIte]
      ext r; cases r with
      | inl a => by_cases ham : a = m <;> simp [ham]
      | inr a =>
        by_cases ham : a = m
        · subst ham; simp [M, hij, hij.symm]
        · by_cases haj : a = j
          · subst haj; simp [M, hij, hij.symm]
          · simp [M, ham, haj, Ne.symm ham, Ne.symm haj]
    · by_cases hmj : m = j
      · subst hmj
        simp only [hmi, ↓reduceIte]
        ext r; cases r with
        | inl a => by_cases ham : a = m <;> simp [ham]
        | inr a =>
          by_cases hai : a = i
          · subst hai; simp [M, hij, hij.symm]
          · by_cases ham : a = m
            · subst ham; simp [M, hij, hij.symm]
            · simp [M, hai, ham, Ne.symm hai, Ne.symm ham]
      · simp only [hmi, hmj, ↓reduceIte]
        ext r; cases r with
        | inl a => by_cases ham : a = m <;> simp [ham]
        | inr a => simp [M, Ne.symm hmi, Ne.symm hmj]
  · intro m
    have hconj := cliffordConjPauli_eq_of_conj (rotZZHalfGate hij) (rotZZHalfMat_conj_siteZ i j m)
    rw [hconj, Matrix.mulVec_single_one]
    ext r; cases r with
    | inl a => simp
    | inr a => by_cases ham : a = m <;> simp [ham]

/-- Concrete `n = 2` counterexample documenting the missing diagonal terms in literal Eq. (6)
(`main.tex:125`): `symplecticHom 2 (rotZZHalfGate (0 ≠ 1))` has lower-left `(0, 0)`
entry `1`, whereas `sympZ (E_{0,1} + E_{1,0})` has lower-left `(0, 0)` entry `0`. -/
theorem literal_eqSzz_counterexample :
    (symplecticHom 2 (rotZZHalfGate (by decide : (0 : Fin 2) ≠ 1)) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) ≠
      sympZ (Matrix.single (0 : Fin 2) 1 1 + Matrix.single 1 0 1) := by
  rw [symplecticHom_rotZZHalfGate]
  intro h
  have h00 := congrFun₂ h (.inr 0) (.inl 0)
  simp only [sympZ_apply_inr_inl, Matrix.add_apply, Matrix.single_apply] at h00
  revert h00
  decide

/-- Standard two-qubit controlled-`Z` gate `CZ_{i,j} |v⟩ = (-1)^{v_i v_j} |v⟩`. -/
def czMat {n : ℕ} (i j : Fin n) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.diagonal fun v : Fin n → ZMod 2 ↦ (-1 : ℂ) ^ (v i * v j).val

/-- `czMat i j` is unitary. -/
theorem czMat_mem_unitaryGroup {n : ℕ} (i j : Fin n) :
    czMat i j ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, czMat,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext u v
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, Complex.star_def]
  by_cases huv : u = v
  · subst huv
    rcases zmod2_cases_mg (u i * u j) with h | h <;> simp [h, ZMod.val_one]
  · simp [huv]

private lemma czMat_conj_siteX {n : ℕ} {i j : Fin n} (hij : i ≠ j) (m : Fin n) :
    czMat i j * (siteX m).toMatrix * (czMat i j)ᴴ =
      (if m = i then (⟨0, Pi.single m 1, Pi.single j 1⟩ : PauliOp (Fin n))
       else if m = j then ⟨0, Pi.single m 1, Pi.single i 1⟩
       else siteX m).toMatrix := by
  rw [czMat]
  by_cases hmi : m = i
  · subst hmi
    simp only [↓reduceIte]
    exact diagonal_conj_siteX (fun v : Fin n → ZMod 2 ↦ (-1 : ℂ) ^ (v m * v j).val)
      m 0 (Pi.single j 1) fun v ↦ by
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, add_zero,
        ZMod.val_zero, pow_zero, one_mul, Complex.star_def, map_pow, map_neg, map_one]
      rw [Finset.prod_eq_single j]
      · simp only [Pi.single_eq_same, one_mul]
        rcases zmod2_cases_mg (v m) with hm | hm <;> rcases zmod2_cases_mg (v j) with hj | hj <;>
          simp [hm, hj, zmod2_add_self_mg, ZMod.val_one]
      · intro q _ hqj; simp [Pi.single_eq_of_ne hqj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
  · by_cases hmj : m = j
    · subst hmj
      simp only [hmi, ↓reduceIte]
      exact diagonal_conj_siteX (fun v : Fin n → ZMod 2 ↦ (-1 : ℂ) ^ (v i * v m).val)
        m 0 (Pi.single i 1) fun v ↦ by
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero,
          ZMod.val_zero, pow_zero, one_mul, Complex.star_def, map_pow, map_neg, map_one]
        rw [Finset.prod_eq_single i]
        · simp only [Pi.single_eq_same, one_mul]
          rcases zmod2_cases_mg (v i) with hi | hi <;> rcases zmod2_cases_mg (v m) with hm | hm <;>
            simp [hi, hm, zmod2_add_self_mg, ZMod.val_one]
        · intro q _ hqi; simp [Pi.single_eq_of_ne hqi]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
    · simp only [hmi, hmj, ↓reduceIte]
      have hX : siteX m = ⟨0, Pi.single m 1, 0⟩ := by ext <;> simp
      conv_rhs => rw [hX]
      exact diagonal_conj_siteX (fun v : Fin n → ZMod 2 ↦ (-1 : ℂ) ^ (v i * v j).val)
        m 0 0 fun v ↦ by
        simp only [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hmi),
          Pi.single_eq_of_ne (Ne.symm hmj), add_zero, ZMod.val_zero, pow_zero, one_mul,
          Pi.zero_apply, zero_mul, Finset.prod_const_one, Complex.star_def, map_pow, map_neg,
          map_one]
        rcases zmod2_cases_mg (v i * v j) with h | h <;> simp [h, ZMod.val_one]

private lemma czMat_conj_siteZ {n : ℕ} (i j m : Fin n) :
    czMat i j * (siteZ m).toMatrix * (czMat i j)ᴴ = (siteZ m).toMatrix := by
  rw [czMat]
  exact diagonal_conj_siteZ _ (fun v ↦ by
    rcases zmod2_cases_mg (v i * v j) with h | h <;> simp [h, ZMod.val_one]) m

/-- Controlled-`Z` gate `CZ_{i,j}` (`i ≠ j`) as an element of `cliffordGroup n`. -/
noncomputable def czGate {n : ℕ} {i j : Fin n} (hij : i ≠ j) : cliffordGroup n :=
  ⟨⟨czMat i j, czMat_mem_unitaryGroup i j⟩,
    mem_cliffordGroup_of_site_generators ⟨czMat i j, czMat_mem_unitaryGroup i j⟩
      (fun m ↦ ⟨_, czMat_conj_siteX hij m⟩)
      (fun m ↦ ⟨siteZ m, czMat_conj_siteZ i j m⟩)⟩

/-- Exact symplectic matrix of `CZ_{i,j}` (`i ≠ j`): `sympZ (E_{i,j} + E_{j,i})`. -/
theorem symplecticHom_czGate {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (symplecticHom n (czGate hij) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) =
      sympZ (Matrix.single i j 1 + Matrix.single j i 1) := by
  refine symplecticHom_eq_of_site_generators (czGate hij)
    (sympZ (Matrix.single i j 1 + Matrix.single j i 1)) ?_ ?_
  · intro m
    have hconj := cliffordConjPauli_eq_of_conj (czGate hij) (czMat_conj_siteX hij m)
    rw [hconj, Matrix.mulVec_single_one]
    by_cases hmi : m = i
    · subst hmi
      simp only [↓reduceIte]
      ext r; cases r with
      | inl a => by_cases ham : a = m <;> simp [ham]
      | inr a =>
        by_cases haj : a = j
        · subst haj; simp [hij, hij.symm]
        · simp [haj, Ne.symm haj, hij.symm]
    · by_cases hmj : m = j
      · subst hmj
        simp only [hmi, ↓reduceIte]
        ext r; cases r with
        | inl a => by_cases ham : a = m <;> simp [ham]
        | inr a =>
          by_cases hai : a = i
          · subst hai; simp [hij, hij.symm]
          · simp [hai, Ne.symm hai, hij]
      · simp only [hmi, hmj, ↓reduceIte]
        ext r; cases r with
        | inl a => by_cases ham : a = m <;> simp [ham]
        | inr a => simp [Ne.symm hmi, Ne.symm hmj]
  · intro m
    have hconj := cliffordConjPauli_eq_of_conj (czGate hij) (czMat_conj_siteZ i j m)
    rw [hconj, Matrix.mulVec_single_one]
    ext r; cases r with
    | inl a => simp
    | inr a => by_cases ham : a = m <;> simp [ham]

end TwoQubitIsingAndCZ

section MultiqubitIsingAndGCZ

/-- Pure programmable all-to-all `ZZ` multiqubit entangling gate
`exp(-i (π/4) ∑_{k > j} ξ_{kj} Z_k Z_j)` (`main.tex:82`). -/
noncomputable def pureIsingZMat {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  NormedSpace.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) •
    ∑ k : Fin n, ∑ j ∈ Finset.univ.filter (· < k),
      ((ξ k j).val : ℂ) • ((siteZ k).toMatrix * (siteZ j).toMatrix))

/-- Pure programmable all-to-all `XX` multiqubit entangling gate
`exp(-i (π/4) ∑_{k > j} ξ_{kj} X_k X_j)` (`main.tex:82, 85`). -/
noncomputable def pureIsingXMat {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  NormedSpace.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) •
    ∑ k : Fin n, ∑ j ∈ Finset.univ.filter (· < k),
      ((ξ k j).val : ℂ) • ((siteX k).toMatrix * (siteX j).toMatrix))

/-- `pureIsingXMat ξ` is conjugate to `pureIsingZMat ξ` by the all-qubit Hadamard layer `H^{⊗ n}`
(`main.tex:85`). -/
theorem pureIsingXMat_eq_had_conj {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    pureIsingXMat ξ = hadLayerMat Finset.univ * pureIsingZMat ξ * hadLayerMat Finset.univ := by
  have hu : IsUnit (hadLayerMat (Finset.univ : Finset (Fin n))) :=
    ⟨⟨hadLayerMat Finset.univ, hadLayerMat Finset.univ, hadLayerMat_mul_self _,
      hadLayerMat_mul_self _⟩, rfl⟩
  have hinv : (hadLayerMat (Finset.univ : Finset (Fin n)))⁻¹ = hadLayerMat Finset.univ :=
    Matrix.inv_eq_right_inv (hadLayerMat_mul_self _)
  calc pureIsingXMat ξ
      = NormedSpace.exp (hadLayerMat Finset.univ *
          (-(Complex.I * ((Real.pi : ℂ) / 4)) •
            ∑ k : Fin n, ∑ j ∈ Finset.univ.filter (· < k),
              ((ξ k j).val : ℂ) • ((siteZ k).toMatrix * (siteZ j).toMatrix)) *
          (hadLayerMat Finset.univ)⁻¹) := by
        rw [pureIsingXMat, hinv]
        congr 1
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        calc (siteX k).toMatrix * (siteX j).toMatrix
            = (hadLayerMat Finset.univ * (siteZ k).toMatrix * hadLayerMat Finset.univ) *
                (hadLayerMat Finset.univ * (siteZ j).toMatrix * hadLayerMat Finset.univ) := by
              rw [hadLayerMat_conj_siteZ, hadLayerMat_conj_siteZ]; simp
          _ = hadLayerMat Finset.univ * ((siteZ k).toMatrix * (siteZ j).toMatrix) *
                hadLayerMat Finset.univ := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (hadLayerMat Finset.univ) (hadLayerMat Finset.univ),
                hadLayerMat_mul_self, Matrix.one_mul]
    _ = hadLayerMat Finset.univ * pureIsingZMat ξ * (hadLayerMat Finset.univ)⁻¹ :=
        Matrix.exp_conj _ _ hu
    _ = hadLayerMat Finset.univ * pureIsingZMat ξ * hadLayerMat Finset.univ := by rw [hinv]

/-- When `ξ` has zero off-diagonal entries (e.g. `ξ = 1`), `pureIsingZMat ξ = 1`
(`main.tex:225`). -/
theorem pureIsingZMat_eq_one_of_diag {n : ℕ} {ξ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hdiag : ∀ k j : Fin n, k ≠ j → ξ k j = 0) : pureIsingZMat ξ = 1 := by
  have h0 : (∑ k : Fin n, ∑ j ∈ Finset.univ.filter (· < k),
      ((ξ k j).val : ℂ) • ((siteZ k).toMatrix * (siteZ j).toMatrix)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hlt : j < k := (Finset.mem_filter.mp hj).2
    rw [hdiag k j (ne_of_gt hlt), ZMod.val_zero, Nat.cast_zero, zero_smul]
  rw [pureIsingZMat, h0, smul_zero, NormedSpace.exp_zero]

/-- When `ξ` has zero off-diagonal entries, `pureIsingXMat ξ = 1` (`main.tex:225`). -/
theorem pureIsingXMat_eq_one_of_diag {n : ℕ} {ξ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hdiag : ∀ k j : Fin n, k ≠ j → ξ k j = 0) : pureIsingXMat ξ = 1 := by
  rw [pureIsingXMat_eq_had_conj, pureIsingZMat_eq_one_of_diag hdiag, Matrix.mul_one,
    hadLayerMat_mul_self]

/-- Product factorization of `pureIsingZMat ξ` into two-qubit `rotZZHalfMat` gates. -/
theorem pureIsingZMat_eq_list_prod_rotZZHalf {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    pureIsingZMat ξ =
      ((List.finRange n).map fun k ↦
        ((List.finRange n).map fun j ↦
          if j < k ∧ ξ k j = 1 then rotZZHalfMat k j else 1).prod).prod := by
  have hdiag_lhs :
      pureIsingZMat ξ = Matrix.diagonal fun v : Fin n → ZMod 2 ↦
        ∏ k : Fin n, ∏ j ∈ Finset.univ.filter (· < k),
          Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) * ((ξ k j).val : ℂ) *
            (-1 : ℂ) ^ (v k + v j).val) := by
    have hsum :
        (-(Complex.I * ((Real.pi : ℂ) / 4)) •
          ∑ k : Fin n, ∑ j ∈ Finset.univ.filter (· < k),
            ((ξ k j).val : ℂ) • ((siteZ k).toMatrix * (siteZ j).toMatrix)) =
          Matrix.diagonal fun v : Fin n → ZMod 2 ↦
            ∑ k : Fin n, ∑ j ∈ Finset.univ.filter (· < k),
              -(Complex.I * ((Real.pi : ℂ) / 4)) * ((ξ k j).val : ℂ) *
                (-1 : ℂ) ^ (v k + v j).val := by
      ext u v
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, siteZ_toMatrix_eq_diagonal,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Finset.mul_sum]
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hpow : (-1 : ℂ) ^ (u k).val * (-1 : ℂ) ^ (u j).val = (-1 : ℂ) ^ (u k + u j).val := by
          rcases zmod2_cases_mg (u k) with hk | hk <;> rcases zmod2_cases_mg (u j) with hj | hj <;>
            simp [hk, hj, zmod2_add_self_mg, ZMod.val_one]
        rw [hpow]; ring
      · simp [huv]
    rw [pureIsingZMat, hsum, exp_diagonal_complex]
    congr 1; ext v
    simp only [Complex.exp_sum]
  have hterm : ∀ k j : Fin n,
      (if j < k ∧ ξ k j = 1 then rotZZHalfMat k j else 1) =
        Matrix.diagonal fun v : Fin n → ZMod 2 ↦
          if j < k then
            Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) * ((ξ k j).val : ℂ) *
              (-1 : ℂ) ^ (v k + v j).val)
          else 1 := fun k j ↦ by
    by_cases hlt : j < k
    · rcases zmod2_cases_mg (ξ k j) with h0 | h1
      · simp only [hlt, h0, show (0 : ZMod 2) ≠ 1 by decide, and_false, ↓reduceIte,
          ZMod.val_zero, Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero]
        ext u v; simp [Matrix.diagonal_apply, Matrix.one_apply]
      · simp only [hlt, h1, and_self, ↓reduceIte, ZMod.val_one, Nat.cast_one, mul_one,
          rotZZHalfMat_eq_diagonal]
    · simp only [hlt, false_and, ↓reduceIte]
      ext u v; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdiag_lhs]
  simp_rw [hterm, list_prod_diagonal, list_map_prod_finRange]
  congr 1; ext v
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_filter]

/-- `pureIsingZMat ξ` is unitary. -/
theorem pureIsingZMat_mem_unitaryGroup {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    pureIsingZMat ξ ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  rw [pureIsingZMat_eq_list_prod_rotZZHalf]
  refine list_prod_mem fun M hM ↦ ?_
  rw [List.mem_map] at hM
  obtain ⟨k, _, rfl⟩ := hM
  refine list_prod_mem fun N hN ↦ ?_
  rw [List.mem_map] at hN
  obtain ⟨j, _, rfl⟩ := hN
  split_ifs
  · exact rotZZHalfMat_mem_unitaryGroup k j
  · exact one_mem (Matrix.unitaryGroup (Fin n → ZMod 2) ℂ)

/-- `pureIsingXMat ξ` is unitary. -/
theorem pureIsingXMat_mem_unitaryGroup {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    pureIsingXMat ξ ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  rw [pureIsingXMat_eq_had_conj]
  exact mul_mem (mul_mem (hadLayerMat_mem_unitaryGroup Finset.univ)
    (pureIsingZMat_mem_unitaryGroup ξ)) (hadLayerMat_mem_unitaryGroup Finset.univ)

/-- `pureIsingZMat ξ` bundled as an element of `cliffordGroup n`. -/
noncomputable def pureIsingZGate {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    cliffordGroup n :=
  ((List.finRange n).map fun k ↦
    ((List.finRange n).map fun j ↦
      if h : j < k ∧ ξ k j = 1 then rotZZHalfGate (ne_of_gt h.1) else 1).prod).prod

/-- Underlying matrix of `pureIsingZGate ξ` is `pureIsingZMat ξ`. -/
theorem pureIsingZGate_coe {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    ((pureIsingZGate ξ : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) : Matrix _ _ ℂ) =
      pureIsingZMat ξ := by
  rw [pureIsingZGate, pureIsingZMat_eq_list_prod_rotZZHalf, clifford_coe_list_prod]
  congr 1
  refine List.map_congr_left fun k _ ↦ ?_
  rw [clifford_coe_list_prod]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  split_ifs <;> rfl

/-- Symplectic matrix of `pureIsingZGate ξ` for symmetric `ξ`: off-diagonal entries match `ξ`,
while diagonal entry `(k, k)` equals the row sum `∑ j ≠ k, ξ k j` modulo 2. -/
theorem symplecticHom_pureIsingZGate {n : ℕ} {ξ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hξ : ξ.IsSymm) :
    (symplecticHom n (pureIsingZGate ξ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) =
      sympZ (Matrix.of fun a b ↦
        if a = b then ∑ j ∈ Finset.univ.erase a, ξ a j else ξ a b) := by
  rw [pureIsingZGate, symplecticHom_coe_list_prod]
  have hinner : ∀ k : Fin n,
      (symplecticHom n (((List.finRange n).map fun j ↦
          if h : j < k ∧ ξ k j = 1 then rotZZHalfGate (ne_of_gt h.1) else 1).prod) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) =
        sympZ (∑ j ∈ Finset.univ.filter (· < k),
          ξ k j • (Matrix.single k k 1 + Matrix.single j j 1 +
            Matrix.single k j 1 + Matrix.single j k 1)) := fun k ↦ by
    rw [symplecticHom_coe_list_prod]
    have hterm : ∀ j : Fin n,
        (symplecticHom n (if h : j < k ∧ ξ k j = 1 then
            rotZZHalfGate (ne_of_gt h.1) else 1) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) =
          sympZ (if j < k then ξ k j • (Matrix.single k k 1 + Matrix.single j j 1 +
            Matrix.single k j 1 + Matrix.single j k 1) else 0) := fun j ↦ by
      by_cases hlt : j < k
      · rcases zmod2_cases_mg (ξ k j) with h0 | h1
        · simp [hlt, h0]
        · simp [hlt, h1, symplecticHom_rotZZHalfGate]
      · simp [hlt]
    simp_rw [hterm]
    rw [list_prod_sympZ, list_map_sum_finRange, Finset.sum_filter]
  simp_rw [hinner]
  rw [list_prod_sympZ, list_map_sum_finRange]
  congr 1
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply,
    smul_eq_mul, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have hsplit : ∀ k j : Fin n, j < k →
        ξ k j * (((if k = a ∧ k = a then (1 : ZMod 2) else 0) +
          (if j = a ∧ j = a then 1 else 0) +
          (if k = a ∧ j = a then 1 else 0)) +
          if j = a ∧ k = a then 1 else 0) =
          (if k = a then ξ a j else 0) + (if j = a then ξ k a else 0) := by
      intro k j hjk
      by_cases hka : k = a <;> by_cases hja : j = a
      · exact (ne_of_lt hjk (hja.trans hka.symm)).elim
      · subst hka; simp [hja]
      · subst hja; simp [hka]
      · simp [hka, hja]
    have h1 : (∑ k : Fin n, ∑ j ∈ Finset.univ.filter (· < k),
        ξ k j * (((if k = a ∧ k = a then (1 : ZMod 2) else 0) +
          (if j = a ∧ j = a then 1 else 0) +
          (if k = a ∧ j = a then 1 else 0)) +
          if j = a ∧ k = a then 1 else 0)) =
        (∑ j ∈ Finset.univ.filter (· < a), ξ a j) +
          (∑ k ∈ Finset.univ.filter (a < ·), ξ k a) := by
      have hcongr : ∀ k : Fin n,
          (∑ j ∈ Finset.univ.filter (· < k),
            ξ k j * (((if k = a ∧ k = a then (1 : ZMod 2) else 0) +
              (if j = a ∧ j = a then 1 else 0) +
              (if k = a ∧ j = a then 1 else 0)) +
              if j = a ∧ k = a then 1 else 0)) =
            (∑ j ∈ Finset.univ.filter (· < k), if k = a then ξ a j else 0) +
              (∑ j ∈ Finset.univ.filter (· < k), if j = a then ξ k a else 0) := fun k ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj ↦ hsplit k j (Finset.mem_filter.mp hj).2
      simp_rw [hcongr]
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single a]
        · simp
        · intro k _ hka; simp [hka]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      · have hinner2 : ∀ k : Fin n,
            (∑ j ∈ Finset.univ.filter (· < k), if j = a then ξ k a else 0) =
              if a < k then ξ k a else 0 := fun k ↦ by
          by_cases hak : a < k
          · simp only [hak, ↓reduceIte]
            rw [Finset.sum_eq_single a]
            · simp
            · intro j _ hja; simp [hja]
            · intro ha; exact (ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hak⟩)).elim
          · simp only [hak, ↓reduceIte]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hja : j ≠ a := fun h ↦ hak (h ▸ (Finset.mem_filter.mp hj).2)
            simp [hja]
        simp_rw [hinner2]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [h1]
    have hsym : (∑ k ∈ Finset.univ.filter (a < ·), ξ k a) =
        ∑ k ∈ Finset.univ.filter (a < ·), ξ a k :=
      Finset.sum_congr rfl fun k _ ↦ congrFun₂ hξ.eq a k
    rw [hsym, ← Finset.sum_union]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, fun h ↦ lt_or_gt_of_ne h⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact lt_asymm (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
  · simp only [hab, ↓reduceIte]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp only [hab, Ne.symm hab, and_false, false_and, and_self, ↓reduceIte,
            zero_add, add_zero, mul_one]
          exact congrFun₂ hξ.eq a b
        · intro j hj hja
          have hjb : j ≠ b := ne_of_lt (Finset.mem_filter.mp hj).2
          simp [Ne.symm hab, hja, hjb]
        · intro ha; exact (ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩)).elim
      · intro k _ hkb
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjk : j < k := (Finset.mem_filter.mp hj).2
        by_cases hka : k = a
        · subst hka
          have hjb : j ≠ b := fun h ↦ lt_asymm hlt (h ▸ hjk)
          simp [hab, hjb]
        · by_cases hja : j = a
          · subst hja; simp [hka, hkb, hab]
          · simp [hka, hkb, hja]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [hab, Ne.symm hab]
        · intro j hj hjb
          have hja : j ≠ a := ne_of_lt (Finset.mem_filter.mp hj).2
          simp [hab, hja, hjb]
        · intro hb; exact (hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hgt⟩)).elim
      · intro k _ hka
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjk : j < k := (Finset.mem_filter.mp hj).2
        by_cases hkb : k = b
        · subst hkb
          have hja : j ≠ a := fun h ↦ lt_asymm hgt (h ▸ hjk)
          simp [Ne.symm hab, hja]
        · by_cases hja : j = a
          · subst hja; simp [hka, hkb, hab]
          · simp [hka, hkb, hja]
      · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- Diagonal correction vector `d_k = ξ_{kk} + ∑_{j ≠ k} ξ_{kj}` (in `ZMod 2`) linking the pure
Ising interaction `pureIsingZMat ξ` to `gczGate ξ` (`main.tex:85, 151`). -/
def gczDiagCorrection {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) (k : Fin n) : ZMod 2 :=
  ξ k k + ∑ j ∈ Finset.univ.erase k, ξ k j

/-- Single-qubit `Z`-rotation layer `∏_k (R_{Z_k}^{1/2})^{d_k}` with
`d_k = gczDiagCorrection ξ k`. -/
noncomputable def gczSingleQubitLayer {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    cliffordGroup n :=
  ((List.finRange n).map fun k ↦
    if gczDiagCorrection ξ k = 1 then rotZHalfGate k else 1).prod

/-- Explicit single-qubit gate factorization of `gczSingleQubitLayer ξ` for circuit compilation. -/
theorem gczSingleQubitLayer_coe_eq_list_prod {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    ((gczSingleQubitLayer ξ : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) : Matrix _ _ ℂ) =
      (((List.finRange n).filter (fun k ↦ gczDiagCorrection ξ k = 1)).map fun k ↦
        singleQubitMat k rotZHalf2.1).prod := by
  rw [gczSingleQubitLayer, clifford_coe_list_prod]
  have haux : ∀ L : List (Fin n),
      (L.map fun k ↦ ((if gczDiagCorrection ξ k = 1 then rotZHalfGate k else 1 :
          cliffordGroup n) : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ).1).prod =
        ((L.filter (fun k ↦ gczDiagCorrection ξ k = 1)).map fun k ↦
          singleQubitMat k rotZHalf2.1).prod := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.prod_cons, ih, List.filter_cons]
      by_cases ha : gczDiagCorrection ξ a = 1
      · simp only [ha, ↓reduceIte, decide_true, List.map_cons, List.prod_cons,
          rotZHalfGate_coe, rotZHalfMat_eq_singleQubit]
      · simp only [ha, ↓reduceIte, decide_false, Bool.false_eq_true]
        change (1 : Matrix _ _ ℂ) * _ = _
        rw [Matrix.one_mul]
  exact haux (List.finRange n)

/-- **Generalized Controlled-`Z` (`GCZ`) multiqubit gate (Eq. (8), `main.tex:149-155`)**:
the product of the single-qubit `Z`-rotation layer `gczSingleQubitLayer ξ` and one pure
all-to-all `ZZ` multiqubit entangling gate `pureIsingZGate ξ`. -/
noncomputable def gczGate {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) : cliffordGroup n :=
  gczSingleQubitLayer ξ * pureIsingZGate ξ

/-- **Generalized Controlled-`X` (`GCX`) multiqubit gate (Eq. (8), `main.tex:85, 156-159`)**:
Hadamard-conjugate `H^{⊗ n} · gczGate ξ · H^{⊗ n}`. -/
noncomputable def gcxGate {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) : cliffordGroup n :=
  hadLayerGate Finset.univ * gczGate ξ * hadLayerGate Finset.univ

/-- `gczGate ξ` factors explicitly as a single-qubit `Z`-rotation layer times one programmable
all-to-all Ising gate `pureIsingZGate ξ` (`main.tex:85`). -/
theorem gczGate_eq_singleQubit_mul_pureIsingZ {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    gczGate ξ = gczSingleQubitLayer ξ * pureIsingZGate ξ := by
  rfl

/-- `gcxGate ξ` is equivalent to `gczGate ξ` up to single-qubit Hadamard gates (`main.tex:85`). -/
theorem gcxGate_eq_had_conj_gczGate {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    gcxGate ξ = hadLayerGate Finset.univ * gczGate ξ * hadLayerGate Finset.univ := by
  rfl

/-- **Eq. (8), first identity (`main.tex:151-155`)**: for every symmetric binary matrix
`ξ`, `symplecticHom n (gczGate ξ) = sympZ ξ`. -/
theorem symplecticHom_gczGate {n : ℕ} {ξ : Matrix (Fin n) (Fin n) (ZMod 2)} (hξ : ξ.IsSymm) :
    (symplecticHom n (gczGate ξ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) =
      sympZ ξ := by
  rw [gczGate, map_mul, Submonoid.coe_mul]
  have hsq : (symplecticHom n (gczSingleQubitLayer ξ) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) =
      sympZ (Matrix.diagonal (gczDiagCorrection ξ)) := by
    rw [gczSingleQubitLayer, symplecticHom_coe_list_prod]
    have hterm : ∀ k : Fin n,
        (symplecticHom n (if gczDiagCorrection ξ k = 1 then rotZHalfGate k else 1) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) =
          sympZ (gczDiagCorrection ξ k • Matrix.single k k (1 : ZMod 2)) := fun k ↦ by
      rcases zmod2_cases_mg (gczDiagCorrection ξ k) with h0 | h1
      · simp [h0]
      · simp [h1, symplecticHom_rotZHalfGate]
    simp_rw [hterm]
    rw [list_prod_sympZ, list_map_sum_finRange]
    congr 1
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hka; simp [hka]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hka : k = a
      · subst hka; simp [hab]
      · simp [hka]
  rw [hsq, symplecticHom_pureIsingZGate hξ, sympZ_mul]
  congr 1
  ext a b
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply, gczDiagCorrection]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, add_assoc, zmod2_add_self_mg, add_zero]
  · simp [hab]

/-- **Eq. (8), second identity (`main.tex:156-159`)**: for every symmetric binary matrix
`ξ`, `symplecticHom n (gcxGate ξ) = sympX ξ`. -/
theorem symplecticHom_gcxGate {n : ℕ} {ξ : Matrix (Fin n) (Fin n) (ZMod 2)} (hξ : ξ.IsSymm) :
    (symplecticHom n (gcxGate ξ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) =
      sympX ξ := by
  rw [gcxGate, map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
    symplecticHom_hadLayerGate, symplecticHom_gczGate hξ, sympHadLayer_univ_conj_sympZ]

/-- Literal Eq. (1) for `P = Z` (`main.tex:82`):
`exp(-i (π/2) ∑_k ξ_{kk} Z_k - i (π/4) ∑_{k > j} ξ_{kj} Z_k Z_j)`. -/
noncomputable def literalUmqZMat {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  NormedSpace.exp (-(Complex.I * ((Real.pi : ℂ) / 2)) •
      (∑ k : Fin n, ((ξ k k).val : ℂ) • (siteZ k).toMatrix) -
    (Complex.I * ((Real.pi : ℂ) / 4)) •
      (∑ k : Fin n, ∑ j ∈ Finset.univ.filter (· < k),
        ((ξ k j).val : ℂ) • ((siteZ k).toMatrix * (siteZ j).toMatrix)))

private noncomputable def literalUmqDiagMat {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.diagonal fun v : Fin n → ZMod 2 ↦
    ∏ k : Fin n, Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 2)) * ((ξ k k).val : ℂ) *
      (-1 : ℂ) ^ (v k).val)

private lemma literalUmqDiag_term_mul_star (a b : ZMod 2) :
    Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 2)) * (a.val : ℂ) * (-1 : ℂ) ^ b.val) *
      star (Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 2)) * (a.val : ℂ) * (-1 : ℂ) ^ b.val)) =
      1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have h0 : -(Complex.I * ((Real.pi : ℂ) / 2)) * (a.val : ℂ) * (-1 : ℂ) ^ b.val +
      starRingEnd ℂ (-(Complex.I * ((Real.pi : ℂ) / 2)) * (a.val : ℂ) * (-1 : ℂ) ^ b.val) = 0 := by
    rcases zmod2_cases_mg a with rfl | rfl <;> rcases zmod2_cases_mg b with rfl | rfl <;>
      simp [map_ofNat, ZMod.val_one]
  rw [h0, Complex.exp_zero]

private lemma literalUmqDiagMat_mem_unitaryGroup {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    literalUmqDiagMat ξ ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  have hD_exp : literalUmqDiagMat ξ = Matrix.diagonal fun v : Fin n → ZMod 2 ↦
      Complex.exp (Complex.I *
        ((∑ k : Fin n, -(Real.pi / 2) * ((ξ k k).val : ℝ) * (-1 : ℝ) ^ (v k).val : ℝ) : ℂ)) := by
    rw [literalUmqDiagMat]
    congr 1; ext v
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hD_exp]
  exact diagonal_exp_I_real_mem_unitaryGroup _

private lemma literalUmqDiagMat_conj_siteX {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2))
    (m : Fin n) :
    literalUmqDiagMat ξ * (siteX m).toMatrix * (literalUmqDiagMat ξ)ᴴ =
      (⟨2 * ((ξ m m).val : ZMod 4), Pi.single m 1, 0⟩ : PauliOp (Fin n)).toMatrix := by
  rw [literalUmqDiagMat]
  exact diagonal_conj_siteX
    (fun v : Fin n → ZMod 2 ↦
      ∏ k : Fin n, Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 2)) * ((ξ k k).val : ℂ) *
        (-1 : ℂ) ^ (v k).val))
    m (2 * ((ξ m m).val : ZMod 4)) 0 fun v ↦ by
    simp only [Pi.zero_apply, zero_mul, ZMod.val_zero, pow_zero, Finset.prod_const_one,
      mul_one, star_prod, ← Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single m]
    · simp only [Pi.add_apply, Pi.single_eq_same]
      rcases zmod2_cases_mg (ξ m m) with h0 | h1
      · simp [h0]
      · simp only [h1, ZMod.val_one, Nat.cast_one, mul_one]
        rw [exp_neg_I_pi_div_two_ratio]
        have hval2 : (2 : ZMod 4).val = 2 := rfl
        rw [hval2, Complex.I_sq]
    · intro k _ hkm
      simp only [Pi.add_apply, Pi.single_eq_of_ne hkm, add_zero]
      exact literalUmqDiag_term_mul_star (ξ k k) (v k)
    · intro hm; exact (hm (Finset.mem_univ m)).elim

private lemma literalUmqDiagMat_conj_siteZ {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2))
    (m : Fin n) :
    literalUmqDiagMat ξ * (siteZ m).toMatrix * (literalUmqDiagMat ξ)ᴴ = (siteZ m).toMatrix := by
  rw [literalUmqDiagMat]
  exact diagonal_conj_siteZ _ (fun v ↦ by
    rw [star_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k _ ↦ literalUmqDiag_term_mul_star (ξ k k) (v k)) m

private noncomputable def literalUmqDiagGate {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    cliffordGroup n :=
  ⟨⟨literalUmqDiagMat ξ, literalUmqDiagMat_mem_unitaryGroup ξ⟩,
    mem_cliffordGroup_of_site_generators ⟨literalUmqDiagMat ξ, literalUmqDiagMat_mem_unitaryGroup ξ⟩
      (fun m ↦ ⟨_, literalUmqDiagMat_conj_siteX ξ m⟩)
      (fun m ↦ ⟨siteZ m, literalUmqDiagMat_conj_siteZ ξ m⟩)⟩

/-- Factorization of literal Eq. (1) into its diagonal `π/2` Pauli layer times
`pureIsingZMat ξ`. -/
theorem literalUmqZMat_eq_diag_mul_pureIsingZ {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    literalUmqZMat ξ =
      (Matrix.diagonal fun v : Fin n → ZMod 2 ↦
        ∏ k : Fin n, Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 2)) * ((ξ k k).val : ℂ) *
          (-1 : ℂ) ^ (v k).val)) * pureIsingZMat ξ := by
  let A : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
    -(Complex.I * ((Real.pi : ℂ) / 2)) • ∑ k : Fin n, ((ξ k k).val : ℂ) • (siteZ k).toMatrix
  let B : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
    -(Complex.I * ((Real.pi : ℂ) / 4)) •
      ∑ k : Fin n, ∑ j ∈ Finset.univ.filter (· < k),
        ((ξ k j).val : ℂ) • ((siteZ k).toMatrix * (siteZ j).toMatrix)
  have hA_diag : A = Matrix.diagonal fun v : Fin n → ZMod 2 ↦
      ∑ k : Fin n, -(Complex.I * ((Real.pi : ℂ) / 2)) * ((ξ k k).val : ℂ) *
        (-1 : ℂ) ^ (v k).val := by
    ext u v
    simp only [A, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, siteZ_toMatrix_eq_diagonal,
      Matrix.diagonal_apply, Finset.mul_sum]
    by_cases huv : u = v
    · subst huv; simp [mul_assoc]
    · simp [huv]
  have hB_diag : ∃ d : (Fin n → ZMod 2) → ℂ, B = Matrix.diagonal d := by
    refine ⟨fun v ↦ ∑ k : Fin n, ∑ j ∈ Finset.univ.filter (· < k),
      -(Complex.I * ((Real.pi : ℂ) / 4)) * ((ξ k j).val : ℂ) *
        (-1 : ℂ) ^ (v k).val * (-1 : ℂ) ^ (v j).val, ?_⟩
    ext u v
    simp only [B, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, siteZ_toMatrix_eq_diagonal,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Finset.mul_sum]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · simp [huv]
  obtain ⟨dB, hdB⟩ := hB_diag
  have hcomm : Commute A B := by
    change A * B = B * A
    rw [hA_diag, hdB, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext v; exact mul_comm _ _
  have hsub : literalUmqZMat ξ = NormedSpace.exp (A + B) := by
    rw [literalUmqZMat]; congr 1; simp only [A, B, sub_eq_add_neg, neg_smul]
  rw [hsub, Matrix.exp_add_of_commute A B hcomm, hA_diag, exp_diagonal_complex]
  congr 1
  ext u v
  simp only [Matrix.diagonal_apply, Complex.exp_sum]

/-- Literal Eq. (1) bundled as an element of `cliffordGroup n`. -/
noncomputable def literalUmqZGate {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    cliffordGroup n :=
  literalUmqDiagGate ξ * pureIsingZGate ξ

/-- Underlying matrix of `literalUmqZGate ξ` equals `literalUmqZMat ξ`. -/
theorem literalUmqZGate_coe {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    ((literalUmqZGate ξ : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) : Matrix _ _ ℂ) =
      literalUmqZMat ξ := by
  rw [literalUmqZMat_eq_diag_mul_pureIsingZ, literalUmqZGate]
  change literalUmqDiagMat ξ *
    ((pureIsingZGate ξ : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) : Matrix _ _ ℂ) = _
  rw [pureIsingZGate_coe, literalUmqDiagMat]

/-- Exact symplectic image of literal Eq. (1): independent of the diagonal entries `ξ k k`,
with diagonal lower-left entries equal to the row sums `∑ j ≠ k, ξ k j`. -/
theorem symplecticHom_literalUmqZGate {n : ℕ} {ξ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hξ : ξ.IsSymm) :
    (symplecticHom n (literalUmqZGate ξ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) =
      sympZ (Matrix.of fun a b ↦
        if a = b then ∑ j ∈ Finset.univ.erase a, ξ a j else ξ a b) := by
  have hD_one : (symplecticHom n (literalUmqDiagGate ξ) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) = 1 := by
    refine symplecticHom_eq_of_site_generators (literalUmqDiagGate ξ) 1 ?_ ?_
    · intro m
      have hconj := cliffordConjPauli_eq_of_conj (literalUmqDiagGate ξ)
        (literalUmqDiagMat_conj_siteX ξ m)
      rw [hconj, Matrix.one_mulVec]
      ext r; cases r with
      | inl i => by_cases him : i = m <;> simp [him]
      | inr i => simp
    · intro m
      have hconj := cliffordConjPauli_eq_of_conj (literalUmqDiagGate ξ)
        (literalUmqDiagMat_conj_siteZ ξ m)
      rw [hconj, Matrix.one_mulVec, pauliSympVec_siteZ]
  rw [literalUmqZGate, map_mul, Submonoid.coe_mul, hD_one, Matrix.one_mul,
    symplecticHom_pureIsingZGate hξ]

/-- Concrete `n = 1` counterexample documenting the diagonal `π/2` vs `π/4` discrepancy between
literal Eq. (1) (`main.tex:82`) and Eq. (8) (`main.tex:151`): for `ξ = I₁`,
`literalUmqZGate 1` has identity symplectic matrix `1 ≠ sympZ 1`. -/
theorem literal_eqUmq_eqSUMQ_counterexample_one :
    (symplecticHom 1 (literalUmqZGate (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))) :
      Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (ZMod 2)) ≠ sympZ 1 := by
  rw [symplecticHom_literalUmqZGate Matrix.isSymm_one]
  intro h
  have h00 := congrFun₂ h (.inr 0) (.inl 0)
  simp only [sympZ_apply_inr_inl, Matrix.of_apply, Matrix.one_apply] at h00
  revert h00
  decide

/-- Concrete `n = 2` counterexample documenting the diagonal discrepancy between literal Eq. (1)
(`main.tex:82`) and Eq. (8) (`main.tex:151`): for `ξ = [[0, 1], [1, 0]]`,
`literalUmqZGate ξ` has lower-left `(0, 0)` entry `1`, whereas `sympZ ξ` has `(0, 0)` entry `0`. -/
theorem literal_eqUmq_eqSUMQ_counterexample_two :
    let ξ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 1], ![1, 0]]
    ξ.IsSymm ∧
      (symplecticHom 2 (literalUmqZGate ξ) :
        Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) ≠ sympZ ξ := by
  let ξ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 1], ![1, 0]]
  have hξ : ξ.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> decide
  refine ⟨hξ, ?_⟩
  rw [symplecticHom_literalUmqZGate hξ]
  intro h
  have h00 := congrFun₂ h (.inr 0) (.inl 0)
  simp only [sympZ_apply_inr_inl, Matrix.of_apply] at h00
  revert h00
  decide

end MultiqubitIsingAndGCZ

end Papers.arxiv_2510_13761
