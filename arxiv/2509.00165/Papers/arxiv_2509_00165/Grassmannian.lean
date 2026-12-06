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

public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import PaperLib.LinearAlgebra.Grassmannian.PluckerChart
public import PaperLib.LinearAlgebra.Grassmannian.PluckerEquivariance
public import Papers.arxiv_2509_00165.Basic
public import TauCeti.Data.Finset.Inversions

import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
import PaperLib.LinearAlgebra.Matrix.CofactorMinor
import Mathlib.Basic.Sign.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.GroupTheory.Perm.Inversion

/-!
# The Ecological Grassmannian, Plücker Identities, and Theorem 3.1

This module formalizes Section 3 of `arXiv:2509.00165` (`main_update.tex`: Equations (9)–(18) and
Theorem 3.1 `prop:toalgebraicGrassmannian`) on the canonical Grassmannian
`Grassmannian ℝ n (Fin (n + n) → ℝ)`.

## Main declarations

- `PluckerBasis`, `pluckerCoord`, `paramMatrix`, `ecologicalSubspace`:
  the parameter matrix `M = [diag(a) | B] ∈ ℝ^{n × 2n}` (Eq. (10), `eq:param_matrix`), its Plücker
  coordinates (bridged to `TauCeti.plucker`), and the Grassmannian pipeline
  `(a, B) ↦ rowspan(M) ∈ Gr(n, 2n)` (Eq. (9), `eq:parameter_pipeline`).
- `leftBasis`, `rightBasis`, `singleReplaceBasis`, `feasBasis`, `mixedBasis`, `shufflePerm`:
  exact Plücker minor identities for Equations (11)–(12) (`eq:xstar_global`,
  `eq:feasibility_global`), Equation (14) (`eq:charpolyCoeff`), repaired Equations (15)–(16)
  (`eq:pluckerMinorRelation`, `eq:stability_plucker_global`), and the single-replacement sign
  `(-1)^(n - 1 - i)` (repaired Eq. (18), `eq:partialsign`).
- `pluckerXStar`, `pluckerCharpolyCoeff`, `pluckerCharpoly`,
  `exists_mem_feasibleStableStratum_iff_grassmannian`:
  repaired **Theorem 3.1 (`prop:toalgebraicGrassmannian`)** on `Grassmannian ℝ n (Fin (n + n) → ℝ)`.
-/

public section

namespace Papers.arxiv_2509_00165

open Matrix Polynomial

/-! ### 0. Sign Algebra Helpers -/

section SignHelpers

theorem sign_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    SignType.sign (∏ i ∈ s, f i) = ∏ i ∈ s, SignType.sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, sign_mul, ih]

theorem sign_pow (x : ℝ) (k : ℕ) :
    SignType.sign (x ^ k) = (SignType.sign x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, sign_mul, ih]

theorem sign_inv_real (x : ℝ) : SignType.sign x⁻¹ = SignType.sign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [sign_eq_neg_one_iff.mpr (inv_lt_zero.mpr h), sign_eq_neg_one_iff.mpr h]
  · simp
  · rw [sign_eq_one_iff.mpr (inv_pos.mpr h), sign_eq_one_iff.mpr h]

theorem unitToSignType_prod {ι : Type*} (s : Finset ι) (f : ι → ℤˣ) :
    unitToSignType (∏ i ∈ s, f i) = ∏ i ∈ s, unitToSignType (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, unitToSignType_mul, ih]

theorem unitToSignType_pow (u : ℤˣ) (k : ℕ) :
    unitToSignType (u ^ k) = (unitToSignType u) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, unitToSignType_mul, ih]

theorem unitToSignType_injective : Function.Injective unitToSignType := by
  intro u v h
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> simp_all

end SignHelpers

/-! ### 1. Plücker Bases, Parameter Matrix `M = [diag(a) | B]`, and Grassmannian Pipeline -/

section ParameterMatrix

/-- An `n`-element basis subset `S ⊆ [2n]` indexing a Plücker coordinate of `Gr(n, 2n)`. -/
abbrev PluckerBasis (n : ℕ) := {S : Finset (Fin (n + n)) // S.card = n}

/-- Strictly increasing enumeration `Fin n ↪o Fin (n + n)` of a Plücker basis `S`. -/
@[expose] def PluckerBasis.emb {n : ℕ} (S : PluckerBasis n) : Fin n ↪o Fin (n + n) :=
  S.1.orderEmbOfFin S.2

/-- The Plücker coordinate `p_S(M) = det(M_S)` of an `n × 2n` matrix `M` at basis `S`. -/
@[expose] def pluckerCoord {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin (n + n)) R)
    (S : PluckerBasis n) : R :=
  M.pluckerMinor S.emb

theorem pluckerCoord_def {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin (n + n)) R)
    (S : PluckerBasis n) :
    pluckerCoord M S = M.pluckerMinor S.emb := rfl

/-- Left row operations scale every Plücker coordinate by `det(g)`. -/
theorem pluckerCoord_mul {R : Type*} [CommRing R] {n : ℕ} (g : Matrix (Fin n) (Fin n) R)
    (M : Matrix (Fin n) (Fin (n + n)) R) (S : PluckerBasis n) :
    pluckerCoord (g * M) S = g.det * pluckerCoord M S :=
  Matrix.pluckerMinor_mul g M S.emb

/-- Agreement between `pluckerCoord M S` and `TauCeti.plucker M.row`. -/
theorem pluckerCoord_eq_tauCeti_plucker {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin (n + n)) R) (S : PluckerBasis n) :
    pluckerCoord M S = TauCeti.plucker M.row ⟨S.1, S.2⟩ := by
  rw [pluckerCoord_def, ← Matrix.pluckerMinor_ofFinEmbEquiv_symm]
  congr 1

/-- The block parameter matrix `M = [diag(a) | B] ∈ R^{n × 2n}`. -/
@[expose] def paramMatrix {R : Type*} [Zero R] {n : ℕ} (a : Fin n → R)
    (B : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin (n + n)) R :=
  Matrix.of fun i j ↦
    if h : j.val < n then Matrix.diagonal a i ⟨j.val, h⟩
    else B i ⟨j.val - n, by omega⟩

theorem paramMatrix_apply {R : Type*} [Zero R] {n : ℕ} (a : Fin n → R)
    (B : Matrix (Fin n) (Fin n) R) (i : Fin n) (j : Fin (n + n)) :
    paramMatrix a B i j =
      if h : j.val < n then Matrix.diagonal a i ⟨j.val, h⟩ else B i ⟨j.val - n, by omega⟩ := rfl

@[simp]
theorem paramMatrix_castAdd {R : Type*} [Zero R] {n : ℕ} (a : Fin n → R)
    (B : Matrix (Fin n) (Fin n) R) (i c : Fin n) :
    paramMatrix a B i (Fin.castAdd n c) = Matrix.diagonal a i c := by
  simp [paramMatrix, c.isLt]

theorem paramMatrix_natAdd {R : Type*} [Zero R] {n : ℕ} (a : Fin n → R)
    (B : Matrix (Fin n) (Fin n) R) (i c : Fin n) :
    paramMatrix a B i (Fin.natAdd n c) = B i c := by
  simp [paramMatrix]

@[simp]
theorem paramMatrix_addNat {R : Type*} [Zero R] {n : ℕ} (a : Fin n → R)
    (B : Matrix (Fin n) (Fin n) R) (i c : Fin n) :
    paramMatrix a B i (c.addNat n) = B i c := by
  simp [paramMatrix]

theorem pluckerSubmatrix_paramMatrix_castAdd {R : Type*} [Zero R] {n : ℕ} (a : Fin n → R)
    (B : Matrix (Fin n) (Fin n) R) :
    (paramMatrix a B).pluckerSubmatrix (Fin.castAdd n) = Matrix.diagonal a := by
  ext i j; simp [Matrix.pluckerSubmatrix_apply]

theorem pluckerSubmatrix_paramMatrix_natAdd {R : Type*} [Zero R] {n : ℕ} (a : Fin n → R)
    (B : Matrix (Fin n) (Fin n) R) :
    (paramMatrix a B).pluckerSubmatrix (Fin.natAdd n) = B := by
  ext i j; simp [Matrix.pluckerSubmatrix_apply]

/-- `paramMatrix a B` lies in the initial Plücker chart `[1,...,n]` iff every `a_i ≠ 0`. -/
theorem inPluckerChart_paramMatrix_iff {n : ℕ} (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    (paramMatrix a B).InPluckerChart (Fin.castAdd n) ↔ ∀ i : Fin n, a i ≠ 0 := by
  rw [Matrix.inPluckerChart_iff_ne_zero, Matrix.pluckerMinor_def,
    pluckerSubmatrix_paramMatrix_castAdd, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
  simp

/-- The Grassmannian point `L = rowspan([diag(a) | B]) ∈ Gr_ℝ(n, 2n)`. -/
noncomputable def ecologicalSubspace {n : ℕ} {a : Fin n → ℝ} (B : Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ i : Fin n, a i ≠ 0) : Grassmannian ℝ n (Fin (n + n) → ℝ) :=
  ((inPluckerChart_paramMatrix_iff a B).mpr ha).toGrassmannian

theorem ecologicalSubspace_coe {n : ℕ} {a : Fin n → ℝ} (B : Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ i : Fin n, a i ≠ 0) :
    (ecologicalSubspace B ha : Submodule ℝ (Fin (n + n) → ℝ)) =
      Submodule.span ℝ (Set.range (paramMatrix a B).row) := by rfl

end ParameterMatrix

/-! ### 2. Distinguished Plücker Bases and Exact Minor Identities -/

section MinorIdentities

/-- The left block basis `[1, ..., n]` (`Fin.castAdd n` image). -/
@[expose] def leftBasis (n : ℕ) : PluckerBasis n :=
  ⟨Finset.univ.map (Fin.castAddOrderEmb n).toEmbedding, by simp⟩

theorem leftBasis_val (n : ℕ) :
    (leftBasis n).1 = Finset.univ.map (Fin.castAddOrderEmb n).toEmbedding := rfl

/-- The right block basis `[n+1, ..., 2n]` (`Fin.natAdd n` image). -/
@[expose] def rightBasis (n : ℕ) : PluckerBasis n :=
  ⟨Finset.univ.map (Fin.natAddOrderEmb n).toEmbedding, by simp⟩

@[simp]
theorem rightBasis_val (n : ℕ) :
    (rightBasis n).1 = Finset.univ.map (Fin.natAddOrderEmb n).toEmbedding := rfl

private lemma orderEmbOfFin_eq_of_range {n : ℕ} {S : PluckerBasis n} (f : Fin n ↪o Fin (n + n))
    (hmem : ∀ x, x ∈ S.1 ↔ x ∈ Set.range f) : S.emb = f := by
  have hfun : (f : Fin n → Fin (n + n)) = S.emb :=
    Finset.orderEmbOfFin_unique S.2 (fun k ↦ (hmem (f k)).mpr ⟨k, rfl⟩) f.strictMono
  exact RelEmbedding.ext fun r ↦ (congrFun hfun r).symm

theorem leftBasis_emb (n : ℕ) : (leftBasis n).emb = Fin.castAddOrderEmb n := by
  apply orderEmbOfFin_eq_of_range
  intro x; simp [leftBasis]

theorem rightBasis_emb (n : ℕ) : (rightBasis n).emb = Fin.natAddOrderEmb n := by
  apply orderEmbOfFin_eq_of_range
  intro x; simp [rightBasis]

/-- `p_{[1,...,n]}([diag(a) | B]) = ∏_i a_i`. -/
theorem pluckerCoord_paramMatrix_leftBasis {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R)
    (B : Matrix (Fin n) (Fin n) R) :
    pluckerCoord (paramMatrix a B) (leftBasis n) = ∏ i : Fin n, a i := by
  rw [pluckerCoord_def, leftBasis_emb, Matrix.pluckerMinor_def]
  have hsub : (paramMatrix a B).pluckerSubmatrix (Fin.castAddOrderEmb n) = Matrix.diagonal a :=
    pluckerSubmatrix_paramMatrix_castAdd a B
  rw [hsub, Matrix.det_diagonal]

/-- `p_{[n+1,...,2n]}([diag(a) | B]) = det(B)`. -/
theorem pluckerCoord_paramMatrix_rightBasis {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R)
    (B : Matrix (Fin n) (Fin n) R) :
    pluckerCoord (paramMatrix a B) (rightBasis n) = B.det := by
  rw [pluckerCoord_def, rightBasis_emb, Matrix.pluckerMinor_def]
  have hsub : (paramMatrix a B).pluckerSubmatrix (Fin.natAddOrderEmb n) = B :=
    pluckerSubmatrix_paramMatrix_natAdd a B
  rw [hsub]

/-- The single-replacement basis `T_i ∪ {n + k}` where `T_i = [n] \ {i}`. -/
@[expose] def singleReplaceBasis {n : ℕ} (i k : Fin n) : PluckerBasis n :=
  ⟨insert (Fin.natAdd n k) ((leftBasis n).1.erase (Fin.castAdd n i)), by
    have hnot : Fin.natAdd n k ∉ (leftBasis n).1.erase (Fin.castAdd n i) := by
      intro hmem
      have h1 := (Finset.mem_erase.mp hmem).2
      simp only [leftBasis, Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding,
        Fin.castAddOrderEmb_apply, true_and] at h1
      rcases h1 with ⟨c, hc⟩
      have hval := congrArg Fin.val hc
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    have hmem_i : Fin.castAdd n i ∈ (leftBasis n).1 := by simp [leftBasis]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hmem_i, (leftBasis n).2]
    have := i.isLt; omega⟩

theorem singleReplaceBasis_val {n : ℕ} (i k : Fin n) :
    (singleReplaceBasis i k).1 =
      insert (Fin.natAdd n k) ((leftBasis n).1.erase (Fin.castAdd n i)) := rfl

/-- Exact minor formula for `p_{T_i ∪ {n+k}}` in ascending column order:
`p_{T_i ∪ {n+k}} = (-1)^(n - 1 - i) * b_{ik} * ∏_{m ≠ i} a_m`. -/
theorem pluckerCoord_paramMatrix_singleReplace {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) (B : Matrix (Fin n) (Fin n) R) (i k : Fin n) :
    pluckerCoord (paramMatrix a B) (singleReplaceBasis i k) =
      (-1 : R) ^ (n - 1 - i.val) * B i k * ∏ m ∈ Finset.univ.erase i, a m := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_of_ne_zero (Fin.pos i).ne').ne'
  let fFun : Fin (m + 1) → Fin (m + 1 + (m + 1)) := fun r ↦
    if h : r.val < m then Fin.castAdd (m + 1) (i.succAbove ⟨r.val, h⟩)
    else Fin.natAdd (m + 1) k
  let f : Fin (m + 1) ↪o Fin (m + 1 + (m + 1)) :=
    OrderEmbedding.ofStrictMono fFun (by
      intro r₁ r₂ hlt
      dsimp only [fFun]
      split_ifs with h1 h2 h2
      · change (i.succAbove ⟨r₁.val, h1⟩).val < (i.succAbove ⟨r₂.val, h2⟩).val
        exact i.succAbove_lt_succAbove_iff.mpr hlt
      · change (i.succAbove ⟨r₁.val, h1⟩).val < m + 1 + k.val
        have := (i.succAbove ⟨r₁.val, h1⟩).isLt; omega
      · omega
      · omega)
  have hemb : (singleReplaceBasis i k).emb = f := by
    apply orderEmbOfFin_eq_of_range
    intro x
    simp only [singleReplaceBasis, leftBasis, Finset.mem_insert, Finset.mem_erase, Finset.mem_map,
      Finset.mem_univ, RelEmbedding.coe_toEmbedding, Fin.castAddOrderEmb_apply, true_and,
      Set.mem_range]
    constructor
    · rintro (rfl | ⟨hne, c, rfl⟩)
      · exact ⟨Fin.last m, by simp [f, fFun]⟩
      · have hci : c ≠ i := fun h ↦ hne (by rw [h])
        obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hci
        exact ⟨r.castSucc, by simp [f, fFun, r.isLt, hr]⟩
    · rintro ⟨r, rfl⟩
      change fFun r = _ ∨ (fFun r ≠ _ ∧ ∃ a, Fin.castAdd (m + 1) a = fFun r)
      dsimp only [fFun]
      split_ifs with hr
      · right
        refine ⟨fun heq ↦ Fin.succAbove_ne i ⟨r.val, hr⟩
            (Fin.ext (by simpa using congrArg Fin.val heq)),
          i.succAbove ⟨r.val, hr⟩, rfl⟩
      · left; rfl
  rw [pluckerCoord_def, hemb, Matrix.pluckerMinor_def]
  set M := (paramMatrix a B).pluckerSubmatrix f
  rw [Matrix.det_succ_row M i, Finset.sum_eq_single (Fin.last m)]
  · have hent : M i (Fin.last m) = B i k := by
      simp [M, f, fFun, Matrix.pluckerSubmatrix_apply]
    have hsub : M.submatrix i.succAbove (Fin.last m).succAbove =
        Matrix.diagonal (fun r : Fin m ↦ a (i.succAbove r)) := by
      ext r c
      have hfc : f ((Fin.last m).succAbove c) = Fin.castAdd (m + 1) (i.succAbove c) := by
        simp [f, fFun, Fin.succAbove_last, c.isLt]
      rw [Matrix.submatrix_apply]
      dsimp only [M]
      rw [Matrix.pluckerSubmatrix_apply, hfc, paramMatrix_castAdd,
        Matrix.diagonal_apply, Matrix.diagonal_apply]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [hrc, (Fin.succAbove_right_injective).ne hrc]
    have hprod : ∏ r : Fin m, a (i.succAbove r) = ∏ r ∈ Finset.univ.erase i, a r :=
      Finset.prod_bij (fun r _ ↦ i.succAbove r)
        (fun r _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne i r, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
        (fun x hx ↦ let ⟨r, hr⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hx).1;
          ⟨r, Finset.mem_univ _, hr⟩)
        (fun _ _ ↦ rfl)
    have hsign : (-1 : R) ^ ((i : ℕ) + (Fin.last m : ℕ)) = (-1 : R) ^ (m + 1 - 1 - i.val) := by
      rw [Fin.val_last, Nat.add_sub_cancel]
      have hle : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
      have hadd : i.val + m = (m - i.val) + 2 * i.val := by omega
      rw [hadd, pow_add, pow_mul]; norm_num
    rw [hent, hsub, Matrix.det_diagonal, hprod, hsign]
  · intro c _ hc
    have hlt : c.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp c.isLt) (fun h ↦ hc (Fin.ext h))
    have hzero : M i c = 0 := by
      simp [M, f, fFun, Matrix.pluckerSubmatrix_apply, hlt,
        (Fin.succAbove_ne i ⟨c.val, hlt⟩).symm]
    rw [hzero, mul_zero, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- The feasibility basis `{j} ∪ S_i` where `S_i = [n+1,...,2n] \ {n+i}`. -/
@[expose] def feasBasis {n : ℕ} (j i : Fin n) : PluckerBasis n :=
  ⟨insert (Fin.castAdd n j) ((rightBasis n).1.erase (Fin.natAdd n i)), by
    have hnot : Fin.castAdd n j ∉ (rightBasis n).1.erase (Fin.natAdd n i) := by
      intro hmem
      have h1 := (Finset.mem_erase.mp hmem).2
      simp only [rightBasis, Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding,
        Fin.natAddOrderEmb_apply, true_and] at h1
      rcases h1 with ⟨c, hc⟩
      have hval := congrArg Fin.val hc
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
      omega
    have hmem_i : Fin.natAdd n i ∈ (rightBasis n).1 := by simp [rightBasis]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hmem_i, (rightBasis n).2]
    have := i.isLt; omega⟩

@[simp]
theorem feasBasis_val {n : ℕ} (j i : Fin n) :
    (feasBasis j i).1 = insert (Fin.castAdd n j) ((rightBasis n).1.erase (Fin.natAdd n i)) := rfl

/-- Exact minor formula for `p_{{j} ∪ S_i}`:
`p_{{j} ∪ S_i}([diag(a) | B]) = (-1)^i * adj(B)_{ij} * a_j`. -/
theorem pluckerCoord_paramMatrix_feasBasis {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) (B : Matrix (Fin n) (Fin n) R) (j i : Fin n) :
    pluckerCoord (paramMatrix a B) (feasBasis j i) = (-1 : R) ^ i.val * (B.adjugate i j * a j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_of_ne_zero (Fin.pos i).ne').ne'
  let fFun : Fin (m + 1) → Fin (m + 1 + (m + 1)) := fun r ↦
    if h : r.val = 0 then Fin.castAdd (m + 1) j
    else Fin.natAdd (m + 1) (i.succAbove ⟨r.val - 1, by have := r.isLt; omega⟩)
  let f : Fin (m + 1) ↪o Fin (m + 1 + (m + 1)) :=
    OrderEmbedding.ofStrictMono fFun (by
      intro r₁ r₂ hlt
      dsimp only [fFun]
      split_ifs with h1 h2 h2
      · omega
      · change j.val < m + 1 + (i.succAbove _).val
        have := j.isLt; omega
      · omega
      · change m + 1 + (i.succAbove _).val < m + 1 + (i.succAbove _).val
        apply Nat.add_lt_add_left
        exact i.succAbove_lt_succAbove_iff.mpr (Fin.mk_lt_mk.mpr (by omega)))
  have hemb : (feasBasis j i).emb = f := by
    apply orderEmbOfFin_eq_of_range
    intro x
    simp only [feasBasis, rightBasis, Finset.mem_insert, Finset.mem_erase, Finset.mem_map,
      Finset.mem_univ, RelEmbedding.coe_toEmbedding, Fin.natAddOrderEmb_apply, true_and,
      Set.mem_range]
    constructor
    · rintro (rfl | ⟨hne, c, rfl⟩)
      · exact ⟨0, by simp [f, fFun]⟩
      · have hci : c ≠ i := fun h ↦ hne (by rw [h])
        obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hci
        exact ⟨r.succ, by simp [f, fFun, hr]⟩
    · rintro ⟨r, rfl⟩
      change fFun r = _ ∨ (fFun r ≠ _ ∧ ∃ a, Fin.natAdd (m + 1) a = fFun r)
      dsimp only [fFun]
      split_ifs with hr
      · left; rfl
      · right
        refine ⟨fun heq ↦ Fin.succAbove_ne i ⟨r.val - 1, by have := r.isLt; omega⟩
            (Fin.natAdd_injective _ _ heq),
          i.succAbove ⟨r.val - 1, by have := r.isLt; omega⟩, rfl⟩
  rw [pluckerCoord_def, hemb, Matrix.pluckerMinor_def]
  set M := (paramMatrix a B).pluckerSubmatrix f
  rw [Matrix.det_succ_column M 0, Finset.sum_eq_single j]
  · have hent : M j 0 = a j := by simp [M, f, fFun, Matrix.pluckerSubmatrix_apply]
    have hsub : M.submatrix j.succAbove (0 : Fin (m + 1)).succAbove =
        B.submatrix j.succAbove i.succAbove := by
      ext r c
      have hfc : f ((0 : Fin (m + 1)).succAbove c) = Fin.natAdd (m + 1) (i.succAbove c) := by
        simp [f, fFun]
      rw [Matrix.submatrix_apply]
      dsimp only [M]
      rw [Matrix.pluckerSubmatrix_apply, hfc, paramMatrix_natAdd, Matrix.submatrix_apply]
    have hadj : B.adjugate i j =
        (-1 : R) ^ ((j : ℕ) + (i : ℕ)) * (B.submatrix j.succAbove i.succAbove).det := by
      rw [← Matrix.cofactor_apply, Matrix.cofactor_eq_sign_mul_minor_det]
    rw [hent, hsub, hadj, Fin.val_zero, add_zero]
    have hsign : (-1 : R) ^ (i : ℕ) * (-1 : R) ^ ((j : ℕ) + (i : ℕ)) = (-1 : R) ^ (j : ℕ) := by
      rw [← pow_add, show (i : ℕ) + ((j : ℕ) + (i : ℕ)) = (j : ℕ) + 2 * (i : ℕ) by omega,
        pow_add, pow_mul]
      norm_num
    calc (-1 : R) ^ (j : ℕ) * a j * (B.submatrix j.succAbove i.succAbove).det
        = (-1 : R) ^ (i : ℕ) * (-1 : R) ^ ((j : ℕ) + (i : ℕ)) *
            a j * (B.submatrix j.succAbove i.succAbove).det := by rw [hsign]
      _ = (-1 : R) ^ (i : ℕ) * (((-1 : R) ^ ((j : ℕ) + (i : ℕ)) *
            (B.submatrix j.succAbove i.succAbove).det) * a j) := by ring
  · intro r _ hr
    have hzero : M r 0 = 0 := by
      simp [M, f, fFun, Matrix.pluckerSubmatrix_apply, hr]
    rw [hzero, mul_zero, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Adjugate feasibility in Plücker coordinates:
`(adj(B) a)_i = (-1)^i * ∑_j p_{{j} ∪ S_i}`. -/
theorem adjSteadyState_eq_sum_pluckerCoord {n : ℕ} (a : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    adjSteadyState a B i = (-1 : ℝ) ^ i.val * ∑ j : Fin n, pluckerCoord (paramMatrix a B)
      (feasBasis j i) := by
  simp only [pluckerCoord_paramMatrix_feasBasis]
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_pow]
  norm_num [adjSteadyState_def, Matrix.mulVec, dotProduct]

/-- Feasibility steady-state coordinate formula in Plücker coordinates:
`(x_*)_i = (-1)^i * ∑_j p_{{j} ∪ S_i} / p_{[n+1,...,2n]}` (in 0-based `i`,
`(-1)^i = (-1)^{(i+1)+1}`). -/
theorem steadyState_eq_sum_pluckerCoord {n : ℕ} (a : Fin n → ℝ)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) (i : Fin n) :
    steadyState a B i =
      (-1 : ℝ) ^ i.val * ∑ j : Fin n,
        pluckerCoord (paramMatrix a B) (feasBasis j i) /
          pluckerCoord (paramMatrix a B) (rightBasis n) := by
  have hunit : IsUnit B.det := hB.isUnit
  have hadj := congrFun (adjSteadyState_eq_det_smul_steadyState a hunit) i
  rw [Pi.smul_apply, smul_eq_mul, adjSteadyState_eq_sum_pluckerCoord] at hadj
  rw [pluckerCoord_paramMatrix_rightBasis, ← Finset.sum_div, ← mul_div_assoc]
  exact eq_div_of_mul_eq hB (by linarith)

/-! #### General Mixed Minors `[I, n + Iᶜ]` and Characteristic Polynomial Coefficients -/

/-- The mixed basis `[I, n + Iᶜ]` corresponding to subset `I ⊆ Fin n`. -/
@[expose] def mixedBasis {n : ℕ} (I : Finset (Fin n)) : PluckerBasis n :=
  ⟨I.map (Fin.castAddOrderEmb n).toEmbedding ∪ Iᶜ.map (Fin.natAddOrderEmb n).toEmbedding, by
    have hdisj : Disjoint (I.map (Fin.castAddOrderEmb n).toEmbedding)
        (Iᶜ.map (Fin.natAddOrderEmb n).toEmbedding) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Fin.castAddOrderEmb_apply,
        Fin.natAddOrderEmb_apply] at hx1 hx2
      rcases hx1 with ⟨a, _, rfl⟩
      rcases hx2 with ⟨b, _, hba⟩
      have := congrArg Fin.val hba
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      have := a.isLt; omega
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      Finset.card_add_card_compl, Fintype.card_fin]⟩

@[simp]
theorem mixedBasis_val {n : ℕ} (I : Finset (Fin n)) :
    (mixedBasis I).1 =
      I.map (Fin.castAddOrderEmb n).toEmbedding ∪ Iᶜ.map (Fin.natAddOrderEmb n).toEmbedding := rfl

private lemma orderIsoOfFin_symm_orderEmbOfFin {n : ℕ} (s : Finset (Fin n)) (r : Fin s.card) :
    (s.orderIsoOfFin rfl).symm ⟨s.orderEmbOfFin rfl r, Finset.orderEmbOfFin_mem s rfl r⟩ = r :=
  (s.orderIsoOfFin rfl).symm_apply_apply r

private lemma orderEmbOfFin_orderIsoOfFin_symm {n : ℕ} (s : Finset (Fin n)) {x : Fin n}
    (hx : x ∈ s) :
    s.orderEmbOfFin rfl ((s.orderIsoOfFin rfl).symm ⟨x, hx⟩) = x :=
  congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)

/-- The `(I, Iᶜ)` block-shuffle equivalence `Fin I.card ⊕ Fin Iᶜ.card ≃ Fin n`. -/
@[expose] def shuffleSumEquiv {n : ℕ} (I : Finset (Fin n)) : Fin I.card ⊕ Fin Iᶜ.card ≃ Fin n where
  toFun := Sum.elim (fun r ↦ I.orderEmbOfFin rfl r) (fun r ↦ Iᶜ.orderEmbOfFin rfl r)
  invFun x :=
    if hx : x ∈ I then Sum.inl ((I.orderIsoOfFin rfl).symm ⟨x, hx⟩)
    else Sum.inr ((Iᶜ.orderIsoOfFin rfl).symm ⟨x, Finset.mem_compl.mpr hx⟩)
  left_inv s := by
    cases s with
    | inl r =>
      have hmem : I.orderEmbOfFin rfl r ∈ I := Finset.orderEmbOfFin_mem I rfl r
      simp [hmem, orderIsoOfFin_symm_orderEmbOfFin]
    | inr r =>
      have hnot : Iᶜ.orderEmbOfFin rfl r ∉ I :=
        Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ rfl r)
      simp [hnot, orderIsoOfFin_symm_orderEmbOfFin]
  right_inv x := by
    by_cases hx : x ∈ I
    · simp [hx, orderEmbOfFin_orderIsoOfFin_symm]
    · simp [hx, orderEmbOfFin_orderIsoOfFin_symm]

/-- The `(I, Iᶜ)` shuffle permutation `Equiv.Perm (Fin n)` sorting `[I, Iᶜ]` in ascending order. -/
@[expose] def shufflePerm {n : ℕ} (I : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  let hcard : I.card + Iᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  (finSumFinEquiv.trans (finCongr hcard)).symm.trans (shuffleSumEquiv I)

/-- The sign of `shufflePerm I` equals `(-1)^(inversion count of [I, Iᶜ])` via
`TauCeti.sign_eq_neg_one_pow_card_inversion`. -/
theorem sign_shufflePerm {n : ℕ} (I : Finset (Fin n)) :
    Equiv.Perm.sign (shufflePerm I) =
      (-1 : ℤˣ) ^ (Finset.univ.inversions (shufflePerm I)).card :=
  TauCeti.sign_eq_neg_one_pow_card_inversion (shufflePerm I)

/-- Exact mixed Plücker minor identity:
`p_{[I, n + Iᶜ]}([diag(a) | B]) = sign(shufflePerm I) * (∏_{j ∈ I} a_j) * B.principalMinor Iᶜ`. -/
theorem pluckerCoord_paramMatrix_mixedBasis {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) (B : Matrix (Fin n) (Fin n) R) (I : Finset (Fin n)) :
    pluckerCoord (paramMatrix a B) (mixedBasis I) =
      ((Equiv.Perm.sign (shufflePerm I) : ℤ) : R) * (∏ j ∈ I, a j) * B.principalMinor Iᶜ := by
  have hcard : I.card + Iᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  let eBlock : Fin I.card ⊕ Fin Iᶜ.card ≃ Fin n := finSumFinEquiv.trans (finCongr hcard)
  let colMap : Fin I.card ⊕ Fin Iᶜ.card → Fin (n + n) :=
    Sum.elim (fun r ↦ Fin.castAdd n (I.orderEmbOfFin rfl r))
             (fun r ↦ Fin.natAdd n (Iᶜ.orderEmbOfFin rfl r))
  have hshuf : ∀ s, shufflePerm I (eBlock s) = shuffleSumEquiv I s := fun s ↦ by
    simp [shufflePerm, eBlock]
  have hmono : StrictMono (colMap ∘ eBlock.symm) := by
    intro x y hxy
    have hlt_sum : ∀ s₁ s₂ : Fin I.card ⊕ Fin Iᶜ.card,
        eBlock s₁ < eBlock s₂ → colMap s₁ < colMap s₂ := by
      intro s₁ s₂ hs
      cases s₁ with
      | inl r₁ =>
        cases s₂ with
        | inl r₂ =>
          have hval : r₁ < r₂ := by
            simp only [eBlock, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply,
              Fin.lt_def, Fin.val_cast, Fin.val_castAdd] at hs
            exact hs
          exact (Fin.castAddOrderEmb n).strictMono ((I.orderEmbOfFin rfl).strictMono hval)
        | inr r₂ =>
          change (I.orderEmbOfFin rfl r₁).val < n + (Iᶜ.orderEmbOfFin rfl r₂).val
          have := (I.orderEmbOfFin rfl r₁).isLt; omega
      | inr r₁ =>
        cases s₂ with
        | inl r₂ =>
          exfalso
          simp only [eBlock, Equiv.trans_apply, finSumFinEquiv_apply_right,
            finSumFinEquiv_apply_left, finCongr_apply, Fin.lt_def, Fin.val_cast, Fin.val_natAdd,
            Fin.val_castAdd] at hs
          have := r₂.isLt; omega
        | inr r₂ =>
          have hval : r₁ < r₂ := by
            simp only [eBlock, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
              Fin.lt_def, Fin.val_cast, Fin.val_natAdd] at hs
            exact Nat.lt_of_add_lt_add_left hs
          exact (Fin.natAddOrderEmb n).strictMono ((Iᶜ.orderEmbOfFin rfl).strictMono hval)
    exact hlt_sum (eBlock.symm x) (eBlock.symm y) (by simpa using hxy)
  let f : Fin n ↪o Fin (n + n) := OrderEmbedding.ofStrictMono (colMap ∘ eBlock.symm) hmono
  have hemb : (mixedBasis I).emb = f := by
    apply orderEmbOfFin_eq_of_range
    intro x
    simp only [mixedBasis, Finset.mem_union, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Fin.castAddOrderEmb_apply, Fin.natAddOrderEmb_apply, Set.mem_range]
    constructor
    · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
      · exact ⟨eBlock (Sum.inl ((I.orderIsoOfFin rfl).symm ⟨c, hc⟩)),
          by simp [f, colMap, orderEmbOfFin_orderIsoOfFin_symm]⟩
      · exact ⟨eBlock (Sum.inr ((Iᶜ.orderIsoOfFin rfl).symm ⟨c, hc⟩)),
          by simp [f, colMap, orderEmbOfFin_orderIsoOfFin_symm]⟩
    · rintro ⟨k, rfl⟩
      change (∃ a ∈ I, Fin.castAdd n a = colMap (eBlock.symm k)) ∨
        (∃ a ∈ Iᶜ, Fin.natAdd n a = colMap (eBlock.symm k))
      cases h : eBlock.symm k with
      | inl r => left; exact ⟨I.orderEmbOfFin rfl r, Finset.orderEmbOfFin_mem I rfl r, rfl⟩
      | inr r => right; exact ⟨Iᶜ.orderEmbOfFin rfl r, Finset.orderEmbOfFin_mem Iᶜ rfl r, rfl⟩
  rw [pluckerCoord_def, hemb, Matrix.pluckerMinor_def]
  set M := (paramMatrix a B).pluckerSubmatrix f
  have hdet_perm : (M.submatrix (shufflePerm I) id).det =
      ((Equiv.Perm.sign (shufflePerm I) : ℤ) : R) * M.det := by
    rw [Matrix.det_permute]
  have hdet_block : (M.submatrix (shufflePerm I) id).det =
      (∏ j ∈ I, a j) * B.principalMinor Iᶜ := by
    have hre : (M.submatrix (shufflePerm I) id).det =
        (Matrix.reindex eBlock.symm eBlock.symm (M.submatrix (shufflePerm I) id)).det :=
      (Matrix.det_reindex_self eBlock.symm _).symm
    rw [hre]
    have hblk : Matrix.reindex eBlock.symm eBlock.symm (M.submatrix (shufflePerm I) id) =
        Matrix.fromBlocks
          (Matrix.diagonal (fun r : Fin I.card ↦ a (I.orderEmbOfFin rfl r)))
          (Matrix.of fun r c ↦ B (I.orderEmbOfFin rfl r) (Iᶜ.orderEmbOfFin rfl c))
          0
          (B.submatrix (Iᶜ.orderEmbOfFin rfl) (Iᶜ.orderEmbOfFin rfl)) := by
      ext s₁ s₂
      cases s₁ with
      | inl r₁ =>
        cases s₂ with
        | inl r₂ =>
          change paramMatrix a B (shufflePerm I (eBlock (Sum.inl r₁)))
            (colMap (eBlock.symm (eBlock (Sum.inl r₂)))) = _
          rw [hshuf, Equiv.symm_apply_apply]
          simp only [shuffleSumEquiv, Equiv.coe_fn_mk, Sum.elim_inl, colMap,
            paramMatrix_castAdd, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply]
          by_cases h : r₁ = r₂
          · subst h; simp
          · simp [h, (I.orderEmbOfFin rfl).injective.ne h]
        | inr r₂ =>
          change paramMatrix a B (shufflePerm I (eBlock (Sum.inl r₁)))
            (colMap (eBlock.symm (eBlock (Sum.inr r₂)))) = _
          rw [hshuf, Equiv.symm_apply_apply]
          simp [shuffleSumEquiv, colMap]
      | inr r₁ =>
        cases s₂ with
        | inl r₂ =>
          change paramMatrix a B (shufflePerm I (eBlock (Sum.inr r₁)))
            (colMap (eBlock.symm (eBlock (Sum.inl r₂)))) = _
          rw [hshuf, Equiv.symm_apply_apply]
          have hne : Iᶜ.orderEmbOfFin rfl r₁ ≠ I.orderEmbOfFin rfl r₂ := fun heq ↦
            Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ rfl r₁)
              (heq ▸ Finset.orderEmbOfFin_mem I rfl r₂)
          simp [shuffleSumEquiv, colMap, hne]
        | inr r₂ =>
          change paramMatrix a B (shufflePerm I (eBlock (Sum.inr r₁)))
            (colMap (eBlock.symm (eBlock (Sum.inr r₂)))) = _
          rw [hshuf, Equiv.symm_apply_apply]
          simp [shuffleSumEquiv, colMap]
    rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal]
    congr 1
    · exact Finset.prod_bij (fun r _ ↦ I.orderEmbOfFin rfl r)
        (fun r _ ↦ Finset.orderEmbOfFin_mem I rfl r)
        (fun _ _ _ _ h ↦ (I.orderEmbOfFin rfl).injective h)
        (fun x hx ↦ ⟨(I.orderIsoOfFin rfl).symm ⟨x, hx⟩, Finset.mem_univ _,
          orderEmbOfFin_orderIsoOfFin_symm I hx⟩)
        (fun _ _ ↦ rfl)
    · rw [Matrix.principalMinor_def]
      exact Matrix.det_reindex_self (Iᶜ.orderIsoOfFin rfl).toEquiv.symm
        (B.submatrix Subtype.val Subtype.val)
  have hsq : ((Equiv.Perm.sign (shufflePerm I) : ℤ) : R) *
      ((Equiv.Perm.sign (shufflePerm I) : ℤ) : R) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (shufflePerm I)) with h | h <;> simp [h]
  calc M.det = ((Equiv.Perm.sign (shufflePerm I) : ℤ) : R) *
          (((Equiv.Perm.sign (shufflePerm I) : ℤ) : R) * M.det) := by
        rw [← mul_assoc, hsq, one_mul]
    _ = ((Equiv.Perm.sign (shufflePerm I) : ℤ) : R) *
          ((∏ j ∈ I, a j) * B.principalMinor Iᶜ) := by rw [← hdet_perm, hdet_block]
    _ = ((Equiv.Perm.sign (shufflePerm I) : ℤ) : R) * (∏ j ∈ I, a j) * B.principalMinor Iᶜ := by
        ring

/-- Exact characteristic polynomial coefficients of the Jacobian `J(x) = -diag(x) B`:
`c_i = ∑_{|I| = i} (∏_{k ∈ Iᶜ} x_k) * B.principalMinor Iᶜ`. -/
theorem charpoly_jacobian_coeff_eq_sum_principalMinor {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) {i : ℕ} (hi : i ≤ n) :
    (jacobian B x).charpoly.coeff i =
      ∑ I ∈ Finset.univ.powersetCard i, (∏ k ∈ Iᶜ, x k) * B.principalMinor Iᶜ := by
  have hk : n - i ≤ Fintype.card (Fin n) := by simp
  have hsub : Fintype.card (Fin n) - (n - i) = i := by simp; omega
  have hcp := Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum (jacobian B x) hk
  rw [hsub, Matrix.principalMinorSum_def] at hcp
  rw [hcp, Finset.mul_sum]
  refine Finset.sum_bij (fun S _ ↦ Sᶜ) (fun S hS ↦ ?_) (fun S₁ _ S₂ _ h ↦ compl_injective h)
    (fun I hI ↦ ⟨Iᶜ, ?_, compl_compl I⟩) (fun S hS ↦ ?_)
  · rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hS.2]; omega⟩
  · rw [Finset.mem_powersetCard] at hI ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hI.2]⟩
  · rw [compl_compl]
    have hcardS : S.card = n - i := (Finset.mem_powersetCard.mp hS).2
    have hpm : (jacobian B x).principalMinor S =
        (-1 : ℝ) ^ S.card * (∏ k ∈ S, x k) * B.principalMinor S := by
      rw [Matrix.principalMinor_def, Matrix.principalMinor_def]
      have hmat :
          (jacobian B x).submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n) =
          -(Matrix.diagonal (fun k : S ↦ x k.1) *
            B.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n)) := by
        ext r c; simp [jacobian_apply]
      rw [hmat, Matrix.det_neg, Matrix.det_mul, Matrix.det_diagonal, Fintype.card_coe,
        Finset.prod_coe_sort, mul_assoc]
    rw [hpm, hcardS, ← mul_assoc, ← mul_assoc, ← mul_pow]
    norm_num

/-- Characteristic polynomial coefficient `c_i` of `J(x) = -diag(x) B` expressed via `a`, `x`, and
mixed Plücker coordinates `p_{[I, n + Iᶜ]} / p_{[1..n]}`. -/
theorem charpoly_jacobian_coeff_eq_sum_pluckerCoord {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ j : Fin n, a j ≠ 0) (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    {i : ℕ} (hi : i ≤ n) :
    (jacobian B x).charpoly.coeff i =
      ∑ I ∈ Finset.univ.powersetCard i,
        ((Equiv.Perm.sign (shufflePerm I) : ℤ) : ℝ) *
          (∏ j ∈ Iᶜ, a j) * (∏ k ∈ Iᶜ, x k) *
          (pluckerCoord (paramMatrix a B) (mixedBasis I) /
            pluckerCoord (paramMatrix a B) (leftBasis n)) := by
  rw [charpoly_jacobian_coeff_eq_sum_principalMinor B x hi]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [pluckerCoord_paramMatrix_mixedBasis, pluckerCoord_paramMatrix_leftBasis]
  have hprod_ne : (∏ j : Fin n, a j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ ha j
  have hsplit : (∏ j ∈ I, a j) * (∏ j ∈ Iᶜ, a j) = ∏ j : Fin n, a j :=
    Finset.prod_mul_prod_compl I a
  have hsq : ((Equiv.Perm.sign (shufflePerm I) : ℤ) : ℝ) *
      ((Equiv.Perm.sign (shufflePerm I) : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (shufflePerm I)) with h | h <;> simp [h]
  rw [mul_div_assoc']
  refine eq_div_of_mul_eq hprod_ne ?_
  calc (∏ k ∈ Iᶜ, x k) * B.principalMinor Iᶜ * ∏ j : Fin n, a j
      = (∏ k ∈ Iᶜ, x k) * B.principalMinor Iᶜ * ((∏ j ∈ I, a j) * (∏ j ∈ Iᶜ, a j)) := by
          rw [hsplit]
    _ = (((Equiv.Perm.sign (shufflePerm I) : ℤ) : ℝ) *
          ((Equiv.Perm.sign (shufflePerm I) : ℤ) : ℝ)) *
          ((∏ k ∈ Iᶜ, x k) * B.principalMinor Iᶜ * ((∏ j ∈ I, a j) * (∏ j ∈ Iᶜ, a j))) := by
          rw [hsq, one_mul]
    _ = ((Equiv.Perm.sign (shufflePerm I) : ℤ) : ℝ) * (∏ j ∈ Iᶜ, a j) * (∏ k ∈ Iᶜ, x k) *
          (((Equiv.Perm.sign (shufflePerm I) : ℤ) : ℝ) * (∏ j ∈ I, a j) *
            B.principalMinor Iᶜ) := by ring

/-- Constant term `c_0 = (∏_k x_k) * p_{[n+1,...,2n]}` is independent of `a`. -/
theorem charpoly_jacobian_coeff_zero_eq_pluckerCoord {n : ℕ} (a : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    (jacobian B x).charpoly.coeff 0 =
      (∏ k : Fin n, x k) * pluckerCoord (paramMatrix a B) (rightBasis n) := by
  rw [charpoly_jacobian_coeff_eq_sum_principalMinor B x (Nat.zero_le n)]
  simp [pluckerCoord_paramMatrix_rightBasis, Matrix.principalMinor_univ]

end MinorIdentities

/-! ### 3. Theorem 3.1 (`prop:toalgebraicGrassmannian`) -/

section Theorem31

/-- Steady state vector `x_*(p)` evaluated from Plücker coordinates `p`. -/
noncomputable def pluckerXStar {n : ℕ} (p : PluckerBasis n → ℝ) (i : Fin n) : ℝ :=
  (-1 : ℝ) ^ i.val * ∑ j : Fin n, p (feasBasis j i) / p (rightBasis n)

theorem pluckerXStar_def {n : ℕ} (p : PluckerBasis n → ℝ) (i : Fin n) :
    pluckerXStar p i = (-1 : ℝ) ^ i.val * ∑ j : Fin n, p (feasBasis j i) / p (rightBasis n) := by
  rfl

/-- Characteristic polynomial coefficient `c_i(p, a)` evaluated from Plücker coordinates `p` and
growth-rate vector `a`. -/
noncomputable def pluckerCharpolyCoeff {n : ℕ} (p : PluckerBasis n → ℝ) (a : Fin n → ℝ)
    (i : ℕ) : ℝ :=
  ∑ I ∈ Finset.univ.powersetCard i,
    ((Equiv.Perm.sign (shufflePerm I) : ℤ) : ℝ) *
      (∏ j ∈ Iᶜ, a j) * (∏ k ∈ Iᶜ, pluckerXStar p k) *
      (p (mixedBasis I) / p (leftBasis n))

/-- The monic characteristic polynomial `P_{p,a}(λ) = ∑_{i=0}^n c_i(p, a) λ^i`. -/
noncomputable def pluckerCharpoly {n : ℕ} (p : PluckerBasis n → ℝ) (a : Fin n → ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range (n + 1), C (pluckerCharpolyCoeff p a i) * X ^ i

theorem pluckerXStar_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0) (p : PluckerBasis n → ℝ) (i : Fin n) :
    pluckerXStar (fun S ↦ c * p S) i = pluckerXStar p i := by
  simp only [pluckerXStar]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ mul_div_mul_left _ _ hc

theorem pluckerCharpolyCoeff_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0) (p : PluckerBasis n → ℝ)
    (a : Fin n → ℝ) (i : ℕ) :
    pluckerCharpolyCoeff (fun S ↦ c * p S) a i = pluckerCharpolyCoeff p a i := by
  simp only [pluckerCharpolyCoeff, pluckerXStar_smul hc]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [mul_div_mul_left _ _ hc]

theorem pluckerCharpoly_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0) (p : PluckerBasis n → ℝ)
    (a : Fin n → ℝ) :
    pluckerCharpoly (fun S ↦ c * p S) a = pluckerCharpoly p a := by
  simp only [pluckerCharpoly, pluckerCharpolyCoeff_smul hc]

theorem pluckerCharpoly_paramMatrix {n : ℕ} {a : Fin n → ℝ} (ha : ∀ j, a j ≠ 0)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) :
    pluckerCharpoly (pluckerCoord (paramMatrix a B)) a =
      (jacobian B (steadyState a B)).charpoly := by
  have hx : pluckerXStar (pluckerCoord (paramMatrix a B)) = steadyState a B := by
    ext i; exact (steadyState_eq_sum_pluckerCoord a hB i).symm
  ext k
  rw [pluckerCharpoly]
  change (Polynomial.lcoeff ℝ k) _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, pluckerCharpolyCoeff, hx]
      exact (charpoly_jacobian_coeff_eq_sum_pluckerCoord ha B (steadyState a B) hk).symm
    · intro i _ hik; simp [hik.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
  · rw [Finset.sum_eq_zero]
    · symm
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      omega
    · intro i hi
      have hne : k ≠ i := by have := Finset.mem_range.mp hi; omega
      simp [hne]

/-- Grassmannian characterization of coexistence strata (with exact ascending-order sign
`(-1)^(n - 1 - i)` and lifted pair `(L, a)`): `S_n(σ)` is nonempty if and only if there exist a
Grassmannian point `L ∈ Grassmannian ℝ n (Fin (n + n) → ℝ)` (represented by a matrix `A` in the
initial Plücker chart with orientation `sign(p_{[1..n]}(A)) = ∏ σ_i`) and a growth-rate vector `a`
with signs `σ_a` satisfying the Plücker sign, feasibility, and Routh–Hurwitz stability
conditions. -/
theorem exists_mem_feasibleStableStratum_iff_grassmannian {n : ℕ} (σ : EcologySignPattern n) :
    (feasibleStableStratum σ).Nonempty ↔
      ∃ (L : Grassmannian ℝ n (Fin (n + n) → ℝ))
        (A : Matrix (Fin n) (Fin (n + n)) ℝ)
        (hA : A.InPluckerChart (Fin.castAdd n))
        (a : Fin n → ℝ),
        L = hA.toGrassmannian ∧
        (∀ i : Fin n, SignType.sign (a i) = unitToSignType (σ.a i)) ∧
        SignType.sign (pluckerCoord A (leftBasis n)) = unitToSignType (∏ i : Fin n, σ.a i) ∧
        (∀ i k : Fin n,
          SignType.sign (pluckerCoord A (singleReplaceBasis i k)) =
            unitToSignType ((-1 : ℤˣ) ^ (n - 1 - i.val) * σ.B i k *
              ∏ m ∈ Finset.univ.erase i, σ.a m)) ∧
        pluckerCoord A (rightBasis n) ≠ 0 ∧
        (∀ i : Fin n, 0 < pluckerXStar (pluckerCoord A) i) ∧
        (∀ i ≤ n, 0 < pluckerCharpolyCoeff (pluckerCoord A) a i) ∧
        (∀ k : Fin n, 0 < (pluckerCharpoly (pluckerCoord A) a).hurwitzDet n (k.val + 1)) := by
  constructor
  · rintro ⟨⟨a, B⟩, hmem⟩
    rw [mem_feasibleStableStratum_iff_steadyState] at hmem
    rcases hmem with ⟨hsign, hB_unit, hfeas, hstab⟩
    have ha_ne : ∀ i, a i ≠ 0 := fun i hi ↦ by
      have := hsign.1 i
      rw [hi, sign_zero] at this
      rcases Int.units_eq_one_or (σ.a i) with h | h <;> simp [h] at this
    have hA : (paramMatrix a B).InPluckerChart (Fin.castAdd n) :=
      (inPluckerChart_paramMatrix_iff a B).mpr ha_ne
    refine ⟨hA.toGrassmannian, paramMatrix a B, hA, a, rfl, hsign.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pluckerCoord_paramMatrix_leftBasis, sign_prod, unitToSignType_prod]
      exact Finset.prod_congr rfl fun i _ ↦ hsign.1 i
    · intro i k
      rw [pluckerCoord_paramMatrix_singleReplace, sign_mul, sign_mul, sign_pow, sign_prod,
        show SignType.sign (-1 : ℝ) = unitToSignType (-1 : ℤˣ) by norm_num, hsign.2 i k,
        Finset.prod_congr rfl (fun m _ ↦ hsign.1 m), ← unitToSignType_pow, ← unitToSignType_prod,
        ← unitToSignType_mul, ← unitToSignType_mul]
    · rw [pluckerCoord_paramMatrix_rightBasis]; exact hB_unit.ne_zero
    · intro i
      rw [pluckerXStar, ← steadyState_eq_sum_pluckerCoord a hB_unit.ne_zero i]
      exact hfeas i
    · intro i hi
      have hx : pluckerXStar (pluckerCoord (paramMatrix a B)) = steadyState a B := by
        ext r; exact (steadyState_eq_sum_pluckerCoord a hB_unit.ne_zero r).symm
      rw [pluckerCharpolyCoeff, hx, ← charpoly_jacobian_coeff_eq_sum_pluckerCoord ha_ne B _ hi]
      exact charpoly_coeff_pos_of_isHurwitzStable hstab hi
    · intro k
      rw [pluckerCharpoly_paramMatrix ha_ne hB_unit.ne_zero]
      exact (routhHurwitz_criterion _).mp hstab k
  · rintro ⟨L, A, hA, a, _, ha_sign, hleft_sign, hsr_sign, hright_ne, hx_pos, _, hhurw⟩
    let N : Matrix (Fin n) (Fin (n + n)) ℝ := A.pluckerNormalize (Fin.castAdd n)
    let E : Matrix (Fin n) (Fin n) ℝ := N.submatrix id (Fin.natAdd n)
    let B : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal a * E
    have hN_eq : Matrix.diagonal a * N = paramMatrix a B := by
      ext i j
      by_cases hlt : j.val < n
      · have hj : j = Fin.castAdd n ⟨j.val, hlt⟩ := by ext; simp
        have h1 : N.pluckerSubmatrix (Fin.castAdd n) = 1 :=
          Matrix.pluckerSubmatrix_pluckerNormalize hA
        have hN_ic : N i (Fin.castAdd n ⟨j.val, hlt⟩) =
            (1 : Matrix (Fin n) (Fin n) ℝ) i ⟨j.val, hlt⟩ := by
          simpa [Matrix.pluckerSubmatrix_apply] using congrFun (congrFun h1 i) ⟨j.val, hlt⟩
        rw [Matrix.diagonal_mul, hj, paramMatrix_castAdd, hN_ic, Matrix.one_apply,
          Matrix.diagonal_apply]
        split_ifs <;> simp
      · have hj : j = Fin.natAdd n ⟨j.val - n, by omega⟩ := by ext; simp; omega
        rw [hj, paramMatrix_natAdd]
        simp [Matrix.diagonal_mul, B, E]
    have hdetA_eq : (A.pluckerSubmatrix (Fin.castAdd n)).det = pluckerCoord A (leftBasis n) := by
      rw [pluckerCoord_def, leftBasis_emb, Matrix.pluckerMinor_def]
      rfl
    let g : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal a * (A.pluckerSubmatrix (Fin.castAdd n))⁻¹
    have hgA : g * A = paramMatrix a B := by
      rw [← hN_eq]
      dsimp only [g, N]
      rw [Matrix.pluckerNormalize_def, Matrix.mul_assoc]
    have hg_det : g.det = (∏ i : Fin n, a i) / pluckerCoord A (leftBasis n) := by
      rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_nonsing_inv, hdetA_eq,
        Ring.inverse_eq_inv', div_eq_mul_inv]
    have ha_prod_sign : SignType.sign (∏ i : Fin n, a i) = unitToSignType (∏ i : Fin n, σ.a i) := by
      rw [sign_prod, unitToSignType_prod]
      exact Finset.prod_congr rfl fun i _ ↦ ha_sign i
    have hg_pos : 0 < g.det := by
      rw [hg_det]
      rcases Int.units_eq_one_or (∏ i : Fin n, σ.a i) with h | h
      · have h1 : 0 < ∏ i : Fin n, a i := by
          rw [h, unitToSignType_one] at ha_prod_sign; exact sign_eq_one_iff.mp ha_prod_sign
        have h2 : 0 < pluckerCoord A (leftBasis n) := by
          rw [h, unitToSignType_one] at hleft_sign; exact sign_eq_one_iff.mp hleft_sign
        exact div_pos h1 h2
      · have h1 : ∏ i : Fin n, a i < 0 := by
          rw [h, unitToSignType_neg_one] at ha_prod_sign; exact sign_eq_neg_one_iff.mp ha_prod_sign
        have h2 : pluckerCoord A (leftBasis n) < 0 := by
          rw [h, unitToSignType_neg_one] at hleft_sign; exact sign_eq_neg_one_iff.mp hleft_sign
        exact div_pos_of_neg_of_neg h1 h2
    have hp_scale : pluckerCoord (paramMatrix a B) = fun S ↦ g.det * pluckerCoord A S := by
      ext S; rw [← hgA, pluckerCoord_mul]
    have ha_ne : ∀ i, a i ≠ 0 := fun i hi ↦ by
      have := ha_sign i
      rw [hi, sign_zero] at this
      rcases Int.units_eq_one_or (σ.a i) with h | h <;> simp [h] at this
    have hB_det_ne : B.det ≠ 0 := by
      rw [← pluckerCoord_paramMatrix_rightBasis a B, hp_scale]
      exact mul_ne_zero hg_pos.ne' hright_ne
    have hB_sign : ∀ i k : Fin n, SignType.sign (B i k) = unitToSignType (σ.B i k) := by
      intro i k
      have h1 := congrArg SignType.sign (congrFun hp_scale (singleReplaceBasis i k))
      rw [sign_mul, sign_eq_one_iff.mpr hg_pos, one_mul, hsr_sign i k,
        pluckerCoord_paramMatrix_singleReplace, sign_mul, sign_mul, sign_pow, sign_prod,
        show SignType.sign (-1 : ℝ) = unitToSignType (-1 : ℤˣ) by norm_num,
        Finset.prod_congr rfl (fun m _ ↦ ha_sign m), ← unitToSignType_pow, ← unitToSignType_prod]
        at h1
      set u : ℤˣ := (-1 : ℤˣ) ^ (n - 1 - i.val)
      set v : ℤˣ := ∏ m ∈ Finset.univ.erase i, σ.a m
      rcases Int.units_eq_one_or u with hu | hu <;>
        rcases Int.units_eq_one_or v with hv | hv <;>
        rcases Int.units_eq_one_or (σ.B i k) with hb | hb <;>
        cases hsb : SignType.sign (B i k) <;> simp_all
    refine ⟨(a, B), ?_⟩
    rw [mem_feasibleStableStratum_iff_steadyState]
    refine ⟨⟨ha_sign, hB_sign⟩, hB_det_ne.isUnit, fun i ↦ ?_, ?_⟩
    · rw [steadyState_eq_sum_pluckerCoord a hB_det_ne i]
      have := hx_pos i
      rwa [← pluckerXStar_smul hg_pos.ne' (pluckerCoord A) i, ← hp_scale] at this
    · rw [routhHurwitz_criterion]
      intro k
      rw [← pluckerCharpoly_paramMatrix ha_ne hB_det_ne, hp_scale,
        pluckerCharpoly_smul hg_pos.ne' (pluckerCoord A) a]
      exact hhurw k

end Theorem31

end Papers.arxiv_2509_00165
