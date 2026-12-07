module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung Park, Dongkeun Lee, Jeongho Bang,
   Hoon Ryu, Kyunghyun Baek, "Subspace Variational Quantum Simulation: Fidelity Lower Bounds as
   Measures of Training Success", arXiv:2509.06360, https://arxiv.org/abs/2509.06360. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import PaperLib.Optimization.LinearProgramming.RationalEllipsoid
public import Papers.arxiv_2509_06360.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real Hermitian Coordinates and Symmetric Realification

This module provides the exact real-coordinate representation of Hermitian `d² × d²` matrices
and symmetric rational realification for the SDP relaxation Eq. (11) (`eq:sdr`) of
`arXiv:2509.06360`:

* `hermOfVec`, `vecOfHerm`, `dualVecOfHerm`: explicit real-coordinate isomorphism between
  Hermitian `d² × d²` complex matrices and `ℝ^{d⁴}` without irrational `√2` factors, preserving
  the Hilbert–Schmidt trace inner product `hermInner`.
* `realifyOfRatList`: exact `(2 d²) × (2 d²)` symmetric rational realification of a
  vectorized Hermitian matrix.
* `psdCutVec`: lifting of a negative quadratic certificate `u ∈ ℚ^{2d²}` to a separating
  hyperplane in `ℚ^{d⁴}`.
-/

public section

namespace Papers.arxiv_2509_06360

open Matrix Finset
open Cslib.LinearAlgebra
open PaperLib.Optimization.RationalEllipsoid

open scoped ComplexOrder

/-! ### 1. Flat indexing and real coordinates for Hermitian `d² × d²` matrices -/

/-- Matrix order `N = d * d` of `F ∈ ℂ^{d² × d²}`. -/
abbrev sdpMatOrder (d : ℕ) : ℕ := d * d

/-- Real dimension `D = (d * d) * (d * d) = d⁴` of Hermitian `d² × d²` matrices. -/
abbrev sdpRealDim (d : ℕ) : ℕ := (d * d) * (d * d)

theorem sdpMatOrder_eq (d : ℕ) : sdpMatOrder d = d ^ 2 := by
  simp [sdpMatOrder, sq]

theorem sdpRealDim_eq (d : ℕ) : sdpRealDim d = d ^ 4 := by
  simp only [sdpRealDim]
  ring

theorem sdpMatOrder_pos {d : ℕ} (hd : 0 < d) : 0 < sdpMatOrder d :=
  Nat.mul_pos hd hd

theorem sdpRealDim_pos {d : ℕ} (hd : 0 < d) : 0 < sdpRealDim d :=
  Nat.mul_pos (sdpMatOrder_pos hd) (sdpMatOrder_pos hd)

/-- Flatten `p : Fin d × Fin d` to `Fin (d * d)`. -/
def flatPair {d : ℕ} (p : Fin d × Fin d) : Fin (d * d) :=
  ⟨p.1.val * d + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩

theorem flatPair_val {d : ℕ} (p : Fin d × Fin d) :
    (flatPair p).val = p.1.val * d + p.2.val := by
  rfl

/-- Unflatten `a : Fin (d * d)` to `Fin d × Fin d`. -/
def unflatPair {d : ℕ} (a : Fin (d * d)) : Fin d × Fin d :=
  have hd : 0 < d := by
    by_contra h
    have h0 : d = 0 := by omega
    subst h0
    exact Fin.elim0 a
  (⟨a.val / d, Nat.div_lt_of_lt_mul (by linarith [a.isLt])⟩,
   ⟨a.val % d, Nat.mod_lt a.val hd⟩)

theorem unflatPair_fst_val {d : ℕ} (a : Fin (d * d)) : (unflatPair a).1.val = a.val / d := by rfl

theorem unflatPair_snd_val {d : ℕ} (a : Fin (d * d)) : (unflatPair a).2.val = a.val % d := by rfl

theorem unflatPair_flatPair {d : ℕ} (p : Fin d × Fin d) : unflatPair (flatPair p) = p := by
  have hd : 0 < d := Fin.pos p.1
  ext <;> dsimp only [unflatPair, flatPair]
  · rw [Nat.mul_comm p.1.val d, Nat.mul_add_div hd, Nat.div_eq_of_lt p.2.isLt, add_zero]
  · rw [Nat.mul_comm p.1.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]

theorem flatPair_unflatPair {d : ℕ} (a : Fin (d * d)) : flatPair (unflatPair a) = a := by
  ext
  dsimp only [flatPair, unflatPair]
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- Equivalence `Fin d × Fin d ≃ Fin (d * d)`. -/
def flatPairEquiv (d : ℕ) : Fin d × Fin d ≃ Fin (d * d) where
  toFun := flatPair
  invFun := unflatPair
  left_inv := unflatPair_flatPair
  right_inv := flatPair_unflatPair

/-- Flatten `(a, b) : Fin N × Fin N` to `Fin (N * N)`. -/
def flatMat {N : ℕ} (a b : Fin N) : Fin (N * N) :=
  ⟨a.val * N + b.val, by nlinarith [a.isLt, b.isLt]⟩

theorem flatMat_val {N : ℕ} (a b : Fin N) : (flatMat a b).val = a.val * N + b.val := by rfl

/-- Unflatten `k : Fin (N * N)` to `Fin N × Fin N`. -/
def unflatMat {N : ℕ} (k : Fin (N * N)) : Fin N × Fin N :=
  have hN : 0 < N := by
    by_contra h
    have h0 : N = 0 := by omega
    subst h0
    exact Fin.elim0 k
  (⟨k.val / N, Nat.div_lt_of_lt_mul (by linarith [k.isLt])⟩,
   ⟨k.val % N, Nat.mod_lt k.val hN⟩)

theorem unflatMat_fst_val {N : ℕ} (k : Fin (N * N)) : (unflatMat k).1.val = k.val / N := by rfl

theorem unflatMat_snd_val {N : ℕ} (k : Fin (N * N)) : (unflatMat k).2.val = k.val % N := by rfl

theorem unflatMat_flatMat {N : ℕ} (a b : Fin N) : unflatMat (flatMat a b) = (a, b) := by
  have hN : 0 < N := Fin.pos a
  ext <;> dsimp only [unflatMat, flatMat]
  · rw [Nat.mul_comm a.val N, Nat.mul_add_div hN, Nat.div_eq_of_lt b.isLt, add_zero]
  · rw [Nat.mul_comm a.val N, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]

theorem flatMat_unflatMat {N : ℕ} (k : Fin (N * N)) :
    flatMat (unflatMat k).1 (unflatMat k).2 = k := by
  ext
  dsimp only [flatMat, unflatMat]
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- Equivalence `Fin N × Fin N ≃ Fin (N * N)`. -/
def flatMatEquiv (N : ℕ) : Fin N × Fin N ≃ Fin (N * N) where
  toFun p := flatMat p.1 p.2
  invFun := unflatMat
  left_inv p := unflatMat_flatMat p.1 p.2
  right_inv := flatMat_unflatMat

/-- Hermitian `d² × d²` complex matrix reconstructed from real coordinates `x : Fin (d⁴) → ℝ`.
Diagonal entries use `x (a, a)`; upper-triangular entries `(a < b)` use `x (a, b) + i x (b, a)`. -/
def hermOfVec (d : ℕ) (x : Fin (sdpRealDim d) → ℝ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q =>
    let a := flatPair p
    let b := flatPair q
    if a = b then ((x (flatMat a a) : ℝ) : ℂ)
    else if a < b then ⟨x (flatMat a b), x (flatMat b a)⟩
    else ⟨x (flatMat b a), -x (flatMat a b)⟩

theorem hermOfVec_apply_diag (d : ℕ) (x : Fin (sdpRealDim d) → ℝ) (p : Fin d × Fin d) :
    hermOfVec d x p p = ((x (flatMat (flatPair p) (flatPair p)) : ℝ) : ℂ) := by
  simp [hermOfVec]

theorem hermOfVec_apply (d : ℕ) (x : Fin (sdpRealDim d) → ℝ) (p q : Fin d × Fin d) :
    hermOfVec d x p q =
      let a := flatPair p
      let b := flatPair q
      if a = b then ((x (flatMat a a) : ℝ) : ℂ)
      else if a < b then ⟨x (flatMat a b), x (flatMat b a)⟩
      else ⟨x (flatMat b a), -x (flatMat a b)⟩ := by
  rfl

/-- Rational-list specialization of `hermOfVec`. -/
def hermOfRatList (d : ℕ) (x : List ℚ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  hermOfVec d (toVec (sdpRealDim d) x)

theorem hermOfRatList_eq (d : ℕ) (x : List ℚ) :
    hermOfRatList d x = hermOfVec d (toVec (sdpRealDim d) x) := by
  rfl

theorem hermOfVec_isHermitian (d : ℕ) (x : Fin (sdpRealDim d) → ℝ) :
    (hermOfVec d x).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, hermOfVec, Matrix.of_apply, Complex.star_def]
  by_cases hab : flatPair q = flatPair p
  · have hba : flatPair p = flatPair q := hab.symm
    simp only [hba, ↓reduceIte, Complex.conj_ofReal]
  · by_cases hlt : flatPair q < flatPair p
    · have hnot : ¬flatPair p = flatPair q := Ne.symm hab
      have hnotlt : ¬flatPair p < flatPair q := not_lt.mpr hlt.le
      simp only [hab, hlt, hnot, hnotlt, ite_true, ite_false]
      apply Complex.ext <;> simp
    · have hgt : flatPair p < flatPair q :=
        lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab)
      have hnot : ¬flatPair p = flatPair q := Ne.symm hab
      simp only [hab, hlt, hnot, hgt, ite_true, ite_false]
      apply Complex.ext <;> simp

theorem hermOfRatList_isHermitian (d : ℕ) (x : List ℚ) :
    (hermOfRatList d x).IsHermitian :=
  hermOfVec_isHermitian d (toVec (sdpRealDim d) x)

theorem hermOfVec_add (d : ℕ) (x y : Fin (sdpRealDim d) → ℝ) :
    hermOfVec d (x + y) = hermOfVec d x + hermOfVec d y := by
  ext p q
  simp only [hermOfVec, Matrix.add_apply, Matrix.of_apply]
  by_cases hab : flatPair p = flatPair q
  · simp only [hab, ite_true, Pi.add_apply, Complex.ofReal_add]
  · by_cases hlt : flatPair p < flatPair q
    · simp only [hab, hlt, ite_false, ite_true]
      apply Complex.ext <;> simp
    · simp only [hab, hlt, ite_false]
      apply Complex.ext
      · simp
      · simp; ring

theorem hermOfVec_smul (d : ℕ) (c : ℝ) (x : Fin (sdpRealDim d) → ℝ) :
    hermOfVec d (c • x) = (c : ℂ) • hermOfVec d x := by
  ext p q
  simp only [hermOfVec, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hab : flatPair p = flatPair q
  · simp only [hab, ite_true, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  · by_cases hlt : flatPair p < flatPair q
    · simp only [hab, hlt, ite_false, ite_true]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    · simp only [hab, hlt, ite_false]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- Extract the primal real coordinate vector of a Hermitian matrix `F`. -/
def vecOfHerm (d : ℕ) (F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Fin (sdpRealDim d) → ℝ :=
  fun k =>
    let ab := unflatMat k
    let p := unflatPair ab.1
    let q := unflatPair ab.2
    if ab.1 = ab.2 then (F p p).re
    else if ab.1 < ab.2 then (F p q).re
    else (F q p).im

/-- Dual real coordinate vector of a Hermitian matrix `G`, satisfying
`hermInner (hermOfVec d x) G = x ⬝ᵥ dualVecOfHerm d G`. -/
def dualVecOfHerm (d : ℕ) (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Fin (sdpRealDim d) → ℝ :=
  fun k =>
    let ab := unflatMat k
    let p := unflatPair ab.1
    let q := unflatPair ab.2
    if ab.1 = ab.2 then (G p p).re
    else if ab.1 < ab.2 then 2 * (G p q).re
    else 2 * (G q p).im

theorem dualVecOfHerm_apply (d : ℕ) (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (k : Fin (sdpRealDim d)) :
    dualVecOfHerm d G k =
      let ab := unflatMat k
      let p := unflatPair ab.1
      let q := unflatPair ab.2
      if ab.1 = ab.2 then (G p p).re
      else if ab.1 < ab.2 then 2 * (G p q).re
      else 2 * (G q p).im := by
  rfl

theorem hermOfVec_vecOfHerm (d : ℕ) {F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hF : F.IsHermitian) : hermOfVec d (vecOfHerm d F) = F := by
  ext p q
  simp only [hermOfVec, Matrix.of_apply, vecOfHerm]
  by_cases hab : flatPair p = flatPair q
  · have hpq : p = q := (flatPairEquiv d).injective hab
    subst hpq
    simp only [↓reduceIte, unflatMat_flatMat, unflatPair_flatPair]
    have him : (F p p).im = 0 := by
      have h := congrFun (congrFun hF.eq p) p
      have h' : star (F p p) = F p p := by simpa [Matrix.conjTranspose_apply] using h
      have him' := congrArg Complex.im h'
      simp only [Complex.star_def, Complex.conj_im] at him'
      linarith
    exact Complex.ext rfl him.symm
  · by_cases hlt : flatPair p < flatPair q
    · have hne : flatPair q ≠ flatPair p := Ne.symm hab
      have hnotlt : ¬flatPair q < flatPair p := not_lt.mpr hlt.le
      simp only [hab, hlt, hne, hnotlt, ite_false, ite_true, unflatMat_flatMat,
        unflatPair_flatPair]
    · have hgt : flatPair q < flatPair p := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab)
      have hne : flatPair q ≠ flatPair p := Ne.symm hab
      simp only [hab, hlt, hne, hgt, ite_false, ite_true, unflatMat_flatMat,
        unflatPair_flatPair]
      have h := congrFun (congrFun hF.eq p) q
      have h' : star (F q p) = F p q := by simpa [Matrix.conjTranspose_apply] using h
      rw [← h']
      apply Complex.ext <;> simp

theorem vecOfHerm_hermOfVec (d : ℕ) (x : Fin (sdpRealDim d) → ℝ) :
    vecOfHerm d (hermOfVec d x) = x := by
  ext k
  obtain ⟨⟨a, b⟩, rfl⟩ : ∃ ab : Fin (d * d) × Fin (d * d), flatMat ab.1 ab.2 = k :=
    ⟨unflatMat k, flatMat_unflatMat k⟩
  simp only [vecOfHerm, unflatMat_flatMat, hermOfVec, Matrix.of_apply, flatPair_unflatPair]
  by_cases hab : a = b
  · subst hab; simp
  · by_cases hlt : a < b
    · simp [hab, hlt]
    · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab)
      have hne : b ≠ a := Ne.symm hab
      simp [hab, hlt, hne, hgt]

private theorem sum_diag_upper_split {N : ℕ} (h : Fin N → Fin N → ℝ) :
    (∑ a : Fin N, ∑ b : Fin N, h a b) =
      (∑ a : Fin N, h a a) +
        (∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2), (h p.1 p.2 + h p.2 p.1)) := by
  have hprod :
      (∑ a : Fin N, ∑ b : Fin N, h a b) =
        ∑ p ∈ (univ : Finset (Fin N × Fin N)), h p.1 p.2 :=
    (Fintype.sum_prod_type (fun p : Fin N × Fin N => h p.1 p.2)).symm
  rw [hprod]
  have hdisj :
      (univ : Finset (Fin N × Fin N)) =
        univ.filter (fun p : Fin N × Fin N => p.1 = p.2) ∪
        (univ.filter (fun p : Fin N × Fin N => p.1 < p.2) ∪
         univ.filter (fun p : Fin N × Fin N => p.2 < p.1)) := by
    ext p
    simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]
    rcases lt_trichotomy p.1 p.2 with h1 | h2 | h3
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr h3)
  have hdiag :
      ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 = p.2), h p.1 p.2 = ∑ a : Fin N, h a a := by
    refine sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p _; exact mem_univ p.1
    · intro p hp q hq heq
      simp only [mem_filter, mem_univ, true_and] at hp hq
      exact Prod.ext heq (hp.symm.trans (heq.trans hq))
    · intro a _
      exact ⟨(a, a), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      rw [hp]
  have hupper :
      ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.2 < p.1), h p.1 p.2 =
      ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2), h p.2 p.1 := by
    refine sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact hp
    · intro p _ q _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩
    · intro p _; rfl
  conv_lhs => rw [hdisj]
  rw [sum_union, sum_union]
  · rw [hdiag, hupper, ← sum_add_distrib]
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_filter, mem_univ, true_and] at hp1 hp2
    exact absurd hp1 (not_lt.mpr hp2.le)
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_filter, mem_univ, true_and, mem_union] at hp1 hp2
    rcases hp2 with hlt | hgt
    · exact absurd hp1 hlt.ne
    · exact absurd hp1 hgt.ne'

private theorem sum_symm_tri {N : ℕ} (h : Fin N → Fin N → ℝ) :
    (∑ a : Fin N, ∑ b : Fin N, h a b) =
      ∑ a : Fin N, ∑ b : Fin N,
        (if a = b then h a a else if a < b then h a b + h b a else 0) := by
  rw [sum_diag_upper_split h]
  rw [sum_diag_upper_split fun a b => if a = b then h a a else if a < b then h a b + h b a else 0]
  congr 1
  · refine sum_congr rfl fun a _ => ?_; simp
  · refine sum_congr rfl fun p hp => ?_
    simp only [mem_filter, mem_univ, true_and] at hp
    have hne : p.1 ≠ p.2 := hp.ne
    have hne' : p.2 ≠ p.1 := hp.ne'
    have hnotlt : ¬p.2 < p.1 := not_lt.mpr hp.le
    simp [hne, hne', hp, hnotlt]

theorem hermInner_hermOfVec_eq_dotProduct (d : ℕ) (x : Fin (sdpRealDim d) → ℝ)
    {G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hG : G.IsHermitian) :
    hermInner (hermOfVec d x) G = x ⬝ᵥ dualVecOfHerm d G := by
  rw [hermInner_eq_trace_re, Matrix.trace, Complex.re_sum]
  have hL :
      (∑ p : Fin d × Fin d, ((hermOfVec d x * G).diag p).re) =
        ∑ a : Fin (d * d), ∑ b : Fin (d * d),
          ((hermOfVec d x) (unflatPair a) (unflatPair b) * G (unflatPair b) (unflatPair a)).re := by
    rw [← (flatPairEquiv d).symm.sum_comp]
    refine sum_congr rfl fun a _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, flatPairEquiv,
      Equiv.coe_fn_symm_mk]
    rw [← (flatPairEquiv d).symm.sum_comp]
    rfl
  have hR :
      x ⬝ᵥ dualVecOfHerm d G =
        ∑ a : Fin (d * d), ∑ b : Fin (d * d),
          x (flatMat a b) * dualVecOfHerm d G (flatMat a b) := by
    rw [dotProduct, ← (flatMatEquiv (d * d)).sum_comp, Fintype.sum_prod_type]
    rfl
  rw [hL, hR]
  let f : Fin (d * d) → Fin (d * d) → ℝ := fun a b =>
    ((hermOfVec d x) (unflatPair a) (unflatPair b) * G (unflatPair b) (unflatPair a)).re
  let g : Fin (d * d) → Fin (d * d) → ℝ := fun a b =>
    x (flatMat a b) * dualVecOfHerm d G (flatMat a b)
  change ∑ a : Fin (d * d), ∑ b : Fin (d * d), f a b =
      ∑ a : Fin (d * d), ∑ b : Fin (d * d), g a b
  rw [sum_symm_tri f, sum_symm_tri g]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst hab
    simp [f, g, hermOfVec, dualVecOfHerm, flatPair_unflatPair, unflatMat_flatMat]
  · by_cases hlt : a < b
    · have hne : b ≠ a := Ne.symm hab
      have hnotlt : ¬b < a := not_lt.mpr hlt.le
      simp only [hab, hlt, ite_false, ite_true]
      dsimp only [f, g]
      simp only [hermOfVec, Matrix.of_apply, flatPair_unflatPair, hab, hlt, hne, hnotlt,
        ite_false, ite_true, dualVecOfHerm, unflatMat_flatMat]
      have hGqp : G (unflatPair b) (unflatPair a) = star (G (unflatPair a) (unflatPair b)) := by
        have h := congrFun (congrFun hG.eq (unflatPair b)) (unflatPair a)
        simpa [Matrix.conjTranspose_apply] using h.symm
      rw [hGqp]
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    · simp [hab, hlt]

theorem norm_hermOfVec_sq_le (d : ℕ) (x : Fin (sdpRealDim d) → ℝ) :
    (∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, ‖hermOfVec d x p q‖ ^ 2) ≤ 2 * (x ⬝ᵥ x) := by
  have h1 : ∀ p q : Fin d × Fin d,
      ‖hermOfVec d x p q‖ ^ 2 =
        let a := flatPair p
        let b := flatPair q
        if a = b then x (flatMat a a) ^ 2
        else x (flatMat a b) ^ 2 + x (flatMat b a) ^ 2 := by
    intro p q
    simp only [hermOfVec, Matrix.of_apply, Complex.norm_def, Complex.normSq_apply]
    rw [Real.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
    by_cases hab : flatPair p = flatPair q
    · simp [hab]; ring
    · by_cases hlt : flatPair p < flatPair q
      · simp [hab, hlt]; ring
      · simp [hab, hlt]; ring
  have hsum :
      (∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, ‖hermOfVec d x p q‖ ^ 2) ≤
        ∑ a : Fin (d * d), ∑ b : Fin (d * d),
          (x (flatMat a b) ^ 2 + x (flatMat b a) ^ 2) := by
    rw [← (flatPairEquiv d).symm.sum_comp]
    refine sum_le_sum fun a _ => ?_
    change (∑ q : Fin d × Fin d, ‖hermOfVec d x (unflatPair a) q‖ ^ 2) ≤ _
    rw [← (flatPairEquiv d).symm.sum_comp]
    refine sum_le_sum fun b _ => ?_
    change ‖hermOfVec d x (unflatPair a) (unflatPair b)‖ ^ 2 ≤ _
    rw [h1, flatPair_unflatPair, flatPair_unflatPair]
    dsimp only
    split_ifs with hab
    · subst hab; linarith [sq_nonneg (x (flatMat a a))]
    · exact le_rfl
  have hrhs :
      (∑ a : Fin (d * d), ∑ b : Fin (d * d), (x (flatMat a b) ^ 2 + x (flatMat b a) ^ 2)) =
        2 * (x ⬝ᵥ x) := by
    have hdot :
        x ⬝ᵥ x = ∑ a : Fin (d * d), ∑ b : Fin (d * d), x (flatMat a b) ^ 2 := by
      rw [dotProduct, ← (flatMatEquiv (d * d)).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      change x (flatMat a b) * x (flatMat a b) = x (flatMat a b) ^ 2
      ring
    rw [hdot]
    simp only [sum_add_distrib]
    have hswap :
        (∑ a : Fin (d * d), ∑ b : Fin (d * d), x (flatMat b a) ^ 2) =
          ∑ a : Fin (d * d), ∑ b : Fin (d * d), x (flatMat a b) ^ 2 :=
      sum_comm
    rw [hswap]; ring
  linarith

theorem dotProduct_vecOfHerm_le_one {d : ℕ} {F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hbd : ∀ p q, ‖F p q‖ ≤ 1) (_hF : F.IsHermitian) :
    vecOfHerm d F ⬝ᵥ vecOfHerm d F ≤ ((sdpRealDim d : ℕ) : ℝ) := by
  have hentry : ∀ k : Fin (sdpRealDim d), vecOfHerm d F k ^ 2 ≤ 1 := by
    intro k
    dsimp only [vecOfHerm]
    have h1 : ∀ z : ℂ, ‖z‖ ≤ 1 → z.re ^ 2 ≤ 1 ∧ z.im ^ 2 ≤ 1 := by
      intro z hz
      have hre : |z.re| ≤ 1 := le_trans (Complex.abs_re_le_norm z) hz
      have him : |z.im| ≤ 1 := le_trans (Complex.abs_im_le_norm z) hz
      constructor <;> nlinarith [abs_le.mp hre, abs_le.mp him]
    split_ifs
    · exact (h1 _ (hbd _ _)).1
    · exact (h1 _ (hbd _ _)).1
    · exact (h1 _ (hbd _ _)).2
  rw [dotProduct]
  calc ∑ k : Fin (sdpRealDim d), vecOfHerm d F k * vecOfHerm d F k
      ≤ ∑ _k : Fin (sdpRealDim d), (1 : ℝ) := by
        refine sum_le_sum fun k _ => ?_
        have := hentry k
        linarith [show vecOfHerm d F k * vecOfHerm d F k = vecOfHerm d F k ^ 2 by ring]
    _ = ((sdpRealDim d : ℕ) : ℝ) := by simp

/-! ### 2. Realification of vectorized Hermitian matrices -/

/-- `(2 N) × (2 N)` real symmetric rational matrix `R(F)` representing `F = A + i B`:
`[[A, -B], [B, A]]`, where `N = d * d`. -/
@[expose] def realifyOfRatList (d : ℕ) (z : List ℚ) : RatTable :=
  let N := d * d
  ⟨2 * N, 2 * N, (List.range (2 * N)).map fun i => (List.range (2 * N)).map fun j =>
    let a := if i < N then i else i - N
    let b := if j < N then j else j - N
    if (i < N ∧ j < N) ∨ (N ≤ i ∧ N ≤ j) then
      if a = b then z.getD (a * N + a) 0
      else if a < b then z.getD (a * N + b) 0
      else z.getD (b * N + a) 0
    else if i < N then
      if a = b then 0
      else if a < b then -(z.getD (b * N + a) 0)
      else z.getD (a * N + b) 0
    else
      if a = b then 0
      else if a < b then z.getD (b * N + a) 0
      else -(z.getD (a * N + b) 0)⟩

theorem realifyOfRatList_wellFormed (d : ℕ) (z : List ℚ) :
    (realifyOfRatList d z).WellFormed := by
  refine ⟨by simp [realifyOfRatList], fun r hr => ?_⟩
  simp only [realifyOfRatList, List.mem_map, List.mem_range] at hr
  obtain ⟨_, _, rfl⟩ := hr
  simp [realifyOfRatList]

private theorem getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem realifyOfRatList_entry_eq (d : ℕ) (z : List ℚ)
    {i j : ℕ} (hi : i < 2 * (d * d)) (hj : j < 2 * (d * d)) :
    (realifyOfRatList d z).entry i j =
      let N := d * d
      let a := if i < N then i else i - N
      let b := if j < N then j else j - N
      if (i < N ∧ j < N) ∨ (N ≤ i ∧ N ≤ j) then
        if a = b then z.getD (a * N + a) 0
        else if a < b then z.getD (a * N + b) 0
        else z.getD (b * N + a) 0
      else if i < N then
        if a = b then 0
        else if a < b then -(z.getD (b * N + a) 0)
        else z.getD (a * N + b) 0
      else
        if a = b then 0
        else if a < b then z.getD (b * N + a) 0
        else -(z.getD (a * N + b) 0) := by
  unfold Cslib.RowTable.entry realifyOfRatList
  dsimp only
  rw [getD_map_range (2 * (d * d)) _ [] hi, getD_map_range (2 * (d * d)) _ 0 hj]

theorem realifyOfRatList_isSymm (d : ℕ) (z : List ℚ) :
    (realifyOfRatList d z).toMatrixᵀ = (realifyOfRatList d z).toMatrix := by
  ext i j
  rw [Matrix.transpose_apply]
  change (realifyOfRatList d z).entry j.val i.val = (realifyOfRatList d z).entry i.val j.val
  have hi : i.val < 2 * (d * d) := i.isLt
  have hj : j.val < 2 * (d * d) := j.isLt
  rw [realifyOfRatList_entry_eq d z hj hi, realifyOfRatList_entry_eq d z hi hj]
  dsimp only
  by_cases hir : i.val < d * d <;> by_cases hjr : j.val < d * d
  · simp only [hir, hjr, and_self, true_or, ite_true]
    by_cases heq : i.val = j.val
    · simp [heq]
    · by_cases hlt : i.val < j.val
      · have hne : j.val ≠ i.val := Ne.symm heq
        have hnot : ¬j.val < i.val := not_lt.mpr hlt.le
        simp [heq, hlt, hne, hnot]
      · have hgt : j.val < i.val := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        have hne : j.val ≠ i.val := Ne.symm heq
        simp [heq, hlt, hne, hgt]
  · have hjge : d * d ≤ j.val := not_lt.mp hjr
    simp only [hir, hjr, hjge, not_le.mpr hir, and_false, false_and, or_self, ite_false, ite_true]
    by_cases heq : j.val - d * d = i.val
    · simp [heq]
    · by_cases hlt : j.val - d * d < i.val
      · have hne : i.val ≠ j.val - d * d := Ne.symm heq
        have hnot : ¬i.val < j.val - d * d := not_lt.mpr hlt.le
        simp [heq, hlt, hne, hnot]
      · have hgt : i.val < j.val - d * d := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        have hne : i.val ≠ j.val - d * d := Ne.symm heq
        simp [heq, hlt, hne, hgt]
  · have hige : d * d ≤ i.val := not_lt.mp hir
    simp only [hir, hjr, hige, not_le.mpr hjr, and_false, false_and, or_self, ite_false, ite_true]
    by_cases heq : j.val = i.val - d * d
    · simp [heq]
    · by_cases hlt : j.val < i.val - d * d
      · have hne : i.val - d * d ≠ j.val := Ne.symm heq
        have hnot : ¬i.val - d * d < j.val := not_lt.mpr hlt.le
        simp [heq, hlt, hne, hnot]
      · have hgt : i.val - d * d < j.val := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        have hne : i.val - d * d ≠ j.val := Ne.symm heq
        simp [heq, hlt, hne, hgt]
  · have hige : d * d ≤ i.val := not_lt.mp hir
    have hjge : d * d ≤ j.val := not_lt.mp hjr
    simp only [hir, hjr, hige, hjge, and_self, or_true, ite_true]
    by_cases heq : j.val - d * d = i.val - d * d
    · simp [heq]
    · by_cases hlt : j.val - d * d < i.val - d * d
      · have hne : i.val - d * d ≠ j.val - d * d := Ne.symm heq
        have hnot : ¬i.val - d * d < j.val - d * d := not_lt.mpr hlt.le
        simp [heq, hlt, hne, hnot]
      · have hgt : i.val - d * d < j.val - d * d := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        have hne : i.val - d * d ≠ j.val - d * d := Ne.symm heq
        simp [heq, hlt, hne, hgt]

/-- Complex vector `v ∈ ℂ^{d × d}` associated to real vector `u ∈ ℝ^{2 d²}`. -/
def complexOfRealVec (d : ℕ) (u : Fin (2 * (d * d)) → ℝ) : Fin d × Fin d → ℂ :=
  fun p =>
    let a := (flatPair p).val
    ⟨u ⟨a, by have := (flatPair p).isLt; omega⟩,
     u ⟨d * d + a, by have := (flatPair p).isLt; omega⟩⟩

/-- Project a realification index `i : Fin (2 * N)` onto its underlying `Fin N` block index. -/
def blockHalfIdx (N : ℕ) (i : Fin (2 * N)) : Fin N :=
  if hi : i.val < N then ⟨i.val, hi⟩ else ⟨i.val - N, by omega⟩

theorem dotProduct_realify_eq_re_star_mulVec (d : ℕ) (x : Fin (sdpRealDim d) → ℝ)
    (u : Fin (2 * (d * d)) → ℝ) :
    let F := hermOfVec d x
    let R : Matrix (Fin (2 * (d * d))) (Fin (2 * (d * d))) ℝ := Matrix.of fun i j =>
      let N := d * d
      let p := unflatPair (blockHalfIdx N i)
      let q := unflatPair (blockHalfIdx N j)
      if (i.val < N ∧ j.val < N) ∨ (N ≤ i.val ∧ N ≤ j.val) then (F p q).re
      else if i.val < N then -(F p q).im
      else (F p q).im
    u ⬝ᵥ (R *ᵥ u) = (star (complexOfRealVec d u) ⬝ᵥ (F *ᵥ complexOfRealVec d u)).re := by
  intro F R
  let eSplit : Fin (d * d) ⊕ Fin (d * d) ≃ Fin (2 * (d * d)) :=
    { toFun := Sum.elim (fun a => ⟨a.val, by omega⟩) (fun a => ⟨d * d + a.val, by omega⟩)
      invFun := fun i =>
        if hi : i.val < d * d then Sum.inl ⟨i.val, hi⟩ else Sum.inr ⟨i.val - d * d, by omega⟩
      left_inv := by
        rintro (a | a)
        · simp [a.isLt]
        · have hnot : ¬d * d + a.val < d * d := by omega
          simp [hnot]
      right_inv := by
        intro i
        by_cases hi : i.val < d * d
        · simp [hi]
        · simp [hi, Fin.ext_iff]; omega }
  have hsplit_u : ∀ f : Fin (2 * (d * d)) → ℝ,
      (∑ i : Fin (2 * (d * d)), f i) =
        (∑ a : Fin (d * d), f ⟨a.val, by omega⟩) +
          (∑ a : Fin (d * d), f ⟨d * d + a.val, by omega⟩) := by
    intro f
    rw [← eSplit.sum_comp, Fintype.sum_sum_type]
    rfl
  have hR_rhs :
      (star (complexOfRealVec d u) ⬝ᵥ (F *ᵥ complexOfRealVec d u)).re =
        ∑ a : Fin (d * d), ∑ b : Fin (d * d),
          (u ⟨a.val, by omega⟩ *
            ((F (unflatPair a) (unflatPair b)).re * u ⟨b.val, by omega⟩ -
             (F (unflatPair a) (unflatPair b)).im * u ⟨d * d + b.val, by omega⟩) +
           u ⟨d * d + a.val, by omega⟩ *
            ((F (unflatPair a) (unflatPair b)).im * u ⟨b.val, by omega⟩ +
             (F (unflatPair a) (unflatPair b)).re * u ⟨d * d + b.val, by omega⟩)) := by
    rw [dotProduct, Complex.re_sum, ← (flatPairEquiv d).symm.sum_comp]
    refine sum_congr rfl fun a _ => ?_
    change ((star (complexOfRealVec d u (unflatPair a)) *
      (F *ᵥ complexOfRealVec d u) (unflatPair a))).re = _
    simp only [Matrix.mulVec, dotProduct, ← (flatPairEquiv d).symm.sum_comp,
      Finset.mul_sum, Complex.re_sum]
    refine sum_congr rfl fun b _ => ?_
    change ((star (complexOfRealVec d u (unflatPair a)) *
      (F (unflatPair a) (unflatPair b) * complexOfRealVec d u (unflatPair b)))).re = _
    simp only [complexOfRealVec, flatPair_unflatPair, Complex.star_def, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hR_rhs, dotProduct]
  simp only [Matrix.mulVec, dotProduct]
  rw [hsplit_u]
  have hinner : ∀ i : Fin (2 * (d * d)),
      ∑ j : Fin (2 * (d * d)), R i j * u j =
        (∑ b : Fin (d * d), R i ⟨b.val, by omega⟩ * u ⟨b.val, by omega⟩) +
          (∑ b : Fin (d * d), R i ⟨d * d + b.val, by omega⟩ * u ⟨d * d + b.val, by omega⟩) :=
    fun i => hsplit_u _
  simp_rw [hinner, mul_add, sum_add_distrib]
  have hblk_lo : ∀ a : Fin (d * d), blockHalfIdx (d * d) ⟨a.val, by omega⟩ = a := fun a => by
    simp [blockHalfIdx, a.isLt]
  have hblk_hi : ∀ a : Fin (d * d),
      blockHalfIdx (d * d) ⟨d * d + a.val, by omega⟩ = a := fun a => by
    have hnot : ¬d * d + a.val < d * d := by omega
    simp [blockHalfIdx, hnot]
  have h11 : ∀ a b : Fin (d * d),
      R ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ = (F (unflatPair a) (unflatPair b)).re := by
    intro a b
    dsimp only [R]
    rw [Matrix.of_apply]
    simp only [a.isLt, b.isLt, and_self, true_or, ↓reduceIte, hblk_lo]
  have h12 : ∀ a b : Fin (d * d),
      R ⟨a.val, by omega⟩ ⟨d * d + b.val, by omega⟩ = -(F (unflatPair a) (unflatPair b)).im := by
    intro a b
    have hb1 : ¬(d * d + b.val < d * d) := by omega
    have hb2 : ¬(d * d ≤ a.val) := by omega
    dsimp only [R]
    rw [Matrix.of_apply]
    simp only [a.isLt, hb1, hb2, and_false, false_and, or_self, ↓reduceIte, hblk_lo, hblk_hi]
  have h21 : ∀ a b : Fin (d * d),
      R ⟨d * d + a.val, by omega⟩ ⟨b.val, by omega⟩ = (F (unflatPair a) (unflatPair b)).im := by
    intro a b
    have ha1 : ¬(d * d + a.val < d * d) := by omega
    have hb2 : ¬(d * d ≤ b.val) := by omega
    dsimp only [R]
    rw [Matrix.of_apply]
    simp only [ha1, b.isLt, hb2, and_false, false_and, or_self, ↓reduceIte, hblk_lo, hblk_hi]
  have h22 : ∀ a b : Fin (d * d),
      R ⟨d * d + a.val, by omega⟩ ⟨d * d + b.val, by omega⟩ =
        (F (unflatPair a) (unflatPair b)).re := by
    intro a b
    have ha1 : ¬(d * d + a.val < d * d) := by omega
    have hb1 : ¬(d * d + b.val < d * d) := by omega
    have ha2 : d * d ≤ d * d + a.val := by omega
    have hb2 : d * d ≤ d * d + b.val := by omega
    dsimp only [R]
    rw [Matrix.of_apply]
    simp only [ha1, hb1, ha2, hb2, and_self, or_true, ↓reduceIte, hblk_hi]
  simp only [h11, h12, h21, h22, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

private theorem realifyOfRatList_toMatrix_map_apply (d : ℕ) (z : List ℚ)
    (i j : Fin (2 * (d * d))) :
    ((realifyOfRatList d z).toMatrix.map ((↑) : ℚ → ℝ) :
        Matrix (Fin (2 * (d * d))) (Fin (2 * (d * d))) ℝ) i j =
      ((realifyOfRatList d z).entry i.val j.val : ℝ) :=
  rfl

theorem realifyOfRatList_toMatrix_eq (d : ℕ) (z : List ℚ) :
    (realifyOfRatList d z).toMatrix.map ((↑) : ℚ → ℝ) =
      Matrix.of fun i j : Fin (2 * (d * d)) =>
        let N := d * d
        let p := unflatPair (blockHalfIdx N i)
        let q := unflatPair (blockHalfIdx N j)
        let F := hermOfRatList d z
        if (i.val < N ∧ j.val < N) ∨ (N ≤ i.val ∧ N ≤ j.val) then (F p q).re
        else if i.val < N then -(F p q).im
        else (F p q).im := by
  suffices h : ∀ i j : Fin (2 * (d * d)),
      ((realifyOfRatList d z).toMatrix.map ((↑) : ℚ → ℝ) :
        Matrix (Fin (2 * (d * d))) (Fin (2 * (d * d))) ℝ) i j =
      (let N := d * d
       let p := unflatPair (blockHalfIdx N i)
       let q := unflatPair (blockHalfIdx N j)
       let F := hermOfRatList d z
       if (i.val < N ∧ j.val < N) ∨ (N ≤ i.val ∧ N ≤ j.val) then (F p q).re
       else if i.val < N then -(F p q).im
       else (F p q).im) by
    exact Matrix.ext fun i j => h ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  intro i j
  rw [realifyOfRatList_toMatrix_map_apply, realifyOfRatList_entry_eq d z i.isLt j.isLt]
  dsimp only [hermOfRatList, hermOfVec]
  rw [Matrix.of_apply, flatPair_unflatPair, flatPair_unflatPair]
  set a := blockHalfIdx (d * d) i
  set b := blockHalfIdx (d * d) j
  have ha_eq : (if i.val < d * d then i.val else i.val - d * d) = a.val := by
    dsimp only [a, blockHalfIdx]; split_ifs <;> rfl
  have hb_eq : (if j.val < d * d then j.val else j.val - d * d) = b.val := by
    dsimp only [b, blockHalfIdx]; split_ifs <;> rfl
  simp only [ha_eq, hb_eq]
  by_cases hcond : (i.val < d * d ∧ j.val < d * d) ∨ (d * d ≤ i.val ∧ d * d ≤ j.val)
  · simp only [hcond, ↓reduceIte]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, Complex.ofReal_re, toVec_apply, flatMat]
    · have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
      simp only [hab, hab', ↓reduceIte]
      by_cases hlt : a < b
      · have hlt' : a.val < b.val := hlt
        simp only [hlt, hlt', ↓reduceIte, toVec_apply, flatMat]
      · have hnot' : ¬a.val < b.val := hlt
        simp only [hlt, hnot', ↓reduceIte, toVec_apply, flatMat]
  · simp only [hcond, ↓reduceIte]
    by_cases hi : i.val < d * d
    · simp only [hi, ↓reduceIte]
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte, Complex.ofReal_im, Rat.cast_zero, neg_zero]
      · have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
        simp only [hab, hab', ↓reduceIte]
        by_cases hlt : a < b
        · have hlt' : a.val < b.val := hlt
          simp only [hlt, hlt', ↓reduceIte, toVec_apply, flatMat, Rat.cast_neg]
        · have hnot' : ¬a.val < b.val := hlt
          simp only [hlt, hnot', ↓reduceIte, toVec_apply, flatMat, neg_neg]
    · simp only [hi, ↓reduceIte]
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte, Complex.ofReal_im, Rat.cast_zero]
      · have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
        simp only [hab, hab', ↓reduceIte]
        by_cases hlt : a < b
        · have hlt' : a.val < b.val := hlt
          simp only [hlt, hlt', ↓reduceIte, toVec_apply, flatMat]
        · have hnot' : ¬a.val < b.val := hlt
          simp only [hlt, hnot', ↓reduceIte, toVec_apply, flatMat, Rat.cast_neg]

theorem dotProduct_realifyOfRatList (d : ℕ) (z : List ℚ) (u : Fin (2 * (d * d)) → ℝ) :
    u ⬝ᵥ ((realifyOfRatList d z).toMatrix.map ((↑) : ℚ → ℝ) *ᵥ u) =
      (star (complexOfRealVec d u) ⬝ᵥ (hermOfRatList d z *ᵥ complexOfRealVec d u)).re := by
  rw [realifyOfRatList_toMatrix_eq]
  exact dotProduct_realify_eq_re_star_mulVec d (toVec (sdpRealDim d) z) u

theorem posSemidef_realifyOfRatList_iff (d : ℕ) (z : List ℚ) :
    ((realifyOfRatList d z).toMatrix.map ((↑) : ℚ → ℝ)).PosSemidef ↔
      (hermOfRatList d z).PosSemidef := by
  have hsymm : ((realifyOfRatList d z).toMatrix.map ((↑) : ℚ → ℝ) :
      Matrix (Fin (2 * (d * d))) (Fin (2 * (d * d))) ℝ).IsHermitian := by
    have hmat : ∀ (A : Matrix (Fin (2 * (d * d))) (Fin (2 * (d * d))) ℝ),
        (∀ i j : Fin (2 * (d * d)), A j i = A i j) → A.IsHermitian := fun A h =>
      Matrix.ext fun i j => by simpa [Matrix.conjTranspose_apply, star_trivial] using h i j
    refine hmat _ fun i j => ?_
    rw [realifyOfRatList_toMatrix_map_apply, realifyOfRatList_toMatrix_map_apply]
    have h := congrFun (congrFun (realifyOfRatList_isSymm d z) j) i
    change (realifyOfRatList d z).entry i.val j.val =
      (realifyOfRatList d z).entry j.val i.val at h
    exact congrArg ((↑) : ℚ → ℝ) h.symm
  constructor
  · intro hR
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hermOfRatList_isHermitian d z, fun v => ?_⟩
    let N := d * d
    let u : Fin (2 * N) → ℝ := fun i =>
      if hi : i.val < N then (v (unflatPair ⟨i.val, hi⟩)).re
      else (v (unflatPair ⟨i.val - N, by omega⟩)).im
    have hv_eq : complexOfRealVec d u = v := by
      ext p
      dsimp only [complexOfRealVec]
      have h1 : (flatPair p).val < N := (flatPair p).isLt
      have h2 : ¬(d * d + (flatPair p).val < N) := by dsimp only [N]; omega
      have hadd : d * d + (flatPair p).val - N = (flatPair p).val := by dsimp only [N]; omega
      have hp1 : unflatPair ⟨(flatPair p).val, h1⟩ = p := unflatPair_flatPair p
      have hp2 : unflatPair ⟨d * d + (flatPair p).val - N, by dsimp only [N]; omega⟩ = p := by
        convert unflatPair_flatPair p using 2; ext; exact hadd
      dsimp only [u]
      simp only [h1, ↓reduceDIte, h2, hp1, hp2]
    have hre : 0 ≤ (star v ⬝ᵥ (hermOfRatList d z *ᵥ v)).re := by
      rw [← hv_eq, ← dotProduct_realifyOfRatList]
      exact hR.dotProduct_mulVec_nonneg u
    have him : (star v ⬝ᵥ (hermOfRatList d z *ᵥ v)).im = 0 := by
      have hH := hermOfRatList_isHermitian d z
      have hstar : star (star v ⬝ᵥ (hermOfRatList d z *ᵥ v)) =
          star v ⬝ᵥ (hermOfRatList d z *ᵥ v) := by
        calc star (star v ⬝ᵥ (hermOfRatList d z *ᵥ v))
            = star (hermOfRatList d z *ᵥ v) ⬝ᵥ v :=
              (star_dotProduct (hermOfRatList d z *ᵥ v) v).symm
          _ = (star v ᵥ* (hermOfRatList d z)ᴴ) ⬝ᵥ v := by rw [star_mulVec]
          _ = star v ⬝ᵥ (hermOfRatList d z *ᵥ v) := by rw [hH.eq, dotProduct_mulVec]
      have hneg : -((star v ⬝ᵥ (hermOfRatList d z *ᵥ v)).im) =
          (star v ⬝ᵥ (hermOfRatList d z *ᵥ v)).im := by
        simpa [Complex.star_def] using congrArg Complex.im hstar
      linarith
    rw [Complex.le_def]
    exact ⟨hre, him.symm⟩
  · intro hF
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨hsymm, fun (u : Fin (2 * (d * d)) → ℝ) => ?_⟩
    have hdot := dotProduct_realifyOfRatList d z u
    change 0 ≤ star u ⬝ᵥ (((realifyOfRatList d z).toMatrix.map ((↑) : ℚ → ℝ) :
        Matrix (Fin (2 * (d * d))) (Fin (2 * (d * d))) ℝ) *ᵥ u)
    rw [star_trivial, hdot]
    exact (Complex.le_def.mp (hF.dotProduct_mulVec_nonneg (complexOfRealVec d u))).1

/-- Separating hyperplane vector in `ℚ^{d⁴}` induced by `u ∈ ℚ^{2 d²}`:
for any Hermitian `Y = hermOfVec d y`, `toVec (d⁴) (psdCutVec d u) ⬝ᵥ y = -Re(v† Y v)`. -/
@[expose] def psdCutVec (d : ℕ) (u : List ℚ) : List ℚ :=
  let N := d * d
  (List.range (N * N)).map fun k =>
    let a := k / N
    let b := k % N
    let xa := u.getD a 0
    let ya := u.getD (N + a) 0
    let xb := u.getD b 0
    let yb := u.getD (N + b) 0
    if a = b then -(xa * xa + ya * ya)
    else if a < b then -2 * (xa * xb + ya * yb)
    else -2 * (yb * xa - xb * ya)

theorem toVec_psdCutVec_dotProduct (d : ℕ) (u : List ℚ) (y : Fin (sdpRealDim d) → ℝ) :
    toVec (sdpRealDim d) (psdCutVec d u) ⬝ᵥ y =
      -(star (complexOfRealVec d (toVec (2 * (d * d)) u)) ⬝ᵥ
          (hermOfVec d y *ᵥ complexOfRealVec d (toVec (2 * (d * d)) u))).re := by
  let N := d * d
  let v := complexOfRealVec d (toVec (2 * N) u)
  have hG : (Matrix.vecMulVec v (star v)).IsHermitian :=
    (Matrix.posSemidef_vecMulVec_self_star v).isHermitian
  have hinner :
      (star v ⬝ᵥ (hermOfVec d y *ᵥ v)).re =
        y ⬝ᵥ dualVecOfHerm d (Matrix.vecMulVec v (star v)) := by
    rw [← hermInner_vecMulVec_self_star_right v (hermOfVec d y), hermInner_comm,
      hermInner_hermOfVec_eq_dotProduct d y hG]
  rw [hinner, dotProduct_comm (toVec _ _)]
  rw [dotProduct, dotProduct]
  have hsum_neg :
      (∑ k : Fin (sdpRealDim d), y k * toVec (sdpRealDim d) (psdCutVec d u) k) =
        ∑ k : Fin (sdpRealDim d), -(y k * dualVecOfHerm d (Matrix.vecMulVec v (star v)) k) := by
    refine sum_congr rfl fun k _ => ?_
    have hneg : toVec (sdpRealDim d) (psdCutVec d u) k =
        -dualVecOfHerm d (Matrix.vecMulVec v (star v)) k := by
      rw [toVec_apply]
      dsimp only [psdCutVec, dualVecOfHerm]
      rw [getD_map_range (N * N) _ 0 k.isLt]
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def]
      set ab := unflatMat k
      have hk_eq : k.val = ab.1.val * N + ab.2.val := by
        have := congrArg Fin.val (flatMat_unflatMat k)
        simpa [flatMat] using this.symm
      have ha_div : k.val / N = ab.1.val := by
        rw [hk_eq, Nat.mul_comm ab.1.val N, Nat.mul_add_div (Fin.pos ab.1),
          Nat.div_eq_of_lt ab.2.isLt, add_zero]
      have hb_mod : k.val % N = ab.2.val := by
        rw [hk_eq, Nat.mul_comm ab.1.val N, Nat.mul_add_mod, Nat.mod_eq_of_lt ab.2.isLt]
      rw [ha_div, hb_mod]
      have hv1 : v (unflatPair ab.1) =
          ⟨(u.getD ab.1.val 0 : ℝ), (u.getD (N + ab.1.val) 0 : ℝ)⟩ := by
        simp only [v, complexOfRealVec, flatPair_unflatPair, toVec_apply]
        rfl
      have hv2 : v (unflatPair ab.2) =
          ⟨(u.getD ab.2.val 0 : ℝ), (u.getD (N + ab.2.val) 0 : ℝ)⟩ := by
        simp only [v, complexOfRealVec, flatPair_unflatPair, toVec_apply]
        rfl
      by_cases heq : ab.1.val = ab.2.val
      · have hab : ab.1 = ab.2 := Fin.ext heq
        simp only [hab, ite_true, hv2, Rat.cast_neg, Rat.cast_add, Rat.cast_mul,
          Complex.mul_re, Complex.conj_re, Complex.conj_im]
        dsimp only [N]
        ring
      · have hab : ab.1 ≠ ab.2 := fun h => heq (congrArg Fin.val h)
        by_cases hlt : ab.1.val < ab.2.val
        · have hlt' : ab.1 < ab.2 := hlt
          simp only [heq, hab, hlt, hlt', ite_false, ite_true, hv1, hv2, Rat.cast_mul,
            Rat.cast_neg, Rat.cast_ofNat, Rat.cast_add, Complex.mul_re,
            Complex.conj_re, Complex.conj_im]
          dsimp only [N]
          ring
        · have hnotlt' : ¬ab.1 < ab.2 := hlt
          simp only [heq, hab, hlt, hnotlt', ite_false, hv1, hv2, Rat.cast_mul,
            Rat.cast_neg, Rat.cast_ofNat, Rat.cast_sub, Complex.mul_im,
            Complex.conj_re, Complex.conj_im]
          dsimp only [N]
          ring
    rw [hneg]; ring
  rw [hsum_neg, Finset.sum_neg_distrib]

theorem toVec_psdCutVec_nonpos_of_posSemidef (d : ℕ) (u : List ℚ)
    {y : Fin (sdpRealDim d) → ℝ} (hY : (hermOfVec d y).PosSemidef) :
    toVec (sdpRealDim d) (psdCutVec d u) ⬝ᵥ y ≤ 0 := by
  rw [toVec_psdCutVec_dotProduct d u y]
  have hnn := (Complex.le_def.mp
    (hY.dotProduct_mulVec_nonneg (complexOfRealVec d (toVec (2 * (d * d)) u)))).1
  simp only [Complex.zero_re] at hnn
  linarith

theorem toVec_psdCutVec_pos_of_neg_realify (d : ℕ) (z u : List ℚ)
    (hu : toVec (2 * (d * d)) u ⬝ᵥ
      ((realifyOfRatList d z).toMatrix.map ((↑) : ℚ → ℝ) *ᵥ toVec (2 * (d * d)) u) < 0) :
    0 < toVec (sdpRealDim d) (psdCutVec d u) ⬝ᵥ toVec (sdpRealDim d) z := by
  rw [toVec_psdCutVec_dotProduct d u (toVec (sdpRealDim d) z)]
  change 0 < -(star (complexOfRealVec d (toVec (2 * (d * d)) u)) ⬝ᵥ
    (hermOfRatList d z *ᵥ complexOfRealVec d (toVec (2 * (d * d)) u))).re
  rw [← dotProduct_realifyOfRatList]
  linarith


/-! ### 4. Slater matrix construction and primal entry norm bound -/

/-- Indicator vector `eDiag (i, j) = δ_{ij}` supported on diagonal index pairs. -/
def diagIndicatorVec (d : ℕ) : Fin d × Fin d → ℂ :=
  fun p ↦ if p.1 = p.2 then 1 else 0

/-- The Slater witness matrix `F(M₀, ε)` from Theorem 1 (`main.tex:196–201`), written directly as
the rank-1 perturbation `ε I + (M₀ - ε) eDiag eDiag†`. -/
def slaterMatrix {d : ℕ} (M₀ ε : ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (ε : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
    ((M₀ - ε : ℝ) : ℂ) • Matrix.vecMulVec (diagIndicatorVec d) (star (diagIndicatorVec d))

/-- Entrywise formula matching `main.tex:196–201`: `M₀` on `(i,i),(i,i)`, `M₀ - ε` on
`(i,i),(k,k)` (`i ≠ k`), `ε` on `(i,j),(i,j)` (`i ≠ j`), and `0` otherwise. -/
theorem slaterMatrix_apply {d : ℕ} (M₀ ε : ℝ) (p q : Fin d × Fin d) :
    slaterMatrix M₀ ε p q =
      if p = q then (if p.1 = p.2 then (M₀ : ℂ) else (ε : ℂ))
      else if p.1 = p.2 ∧ q.1 = q.2 then ((M₀ - ε : ℝ) : ℂ)
      else 0 := by
  simp only [slaterMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, diagIndicatorVec, Pi.star_apply, smul_eq_mul]
  by_cases hpq : p = q
  · subst hpq
    by_cases hp : p.1 = p.2 <;> simp [hp]
  · by_cases hboth : p.1 = p.2 ∧ q.1 = q.2
    · simp [hpq, hboth.1, hboth.2]
    · by_cases hp : p.1 = p.2
      · have hq : q.1 ≠ q.2 := fun h ↦ hboth ⟨hp, h⟩
        simp [hpq, hp, hq]
      · simp [hpq, hp]

/-- Whenever `0 < ε` and `ε ≤ M₀`, `slaterMatrix M₀ ε` is strictly positive definite (`F ≻ 0`). -/
theorem slaterMatrix_posDef {d : ℕ} {M₀ ε : ℝ} (hε : 0 < ε) (hM : ε ≤ M₀) :
    (slaterMatrix (d := d) M₀ ε).PosDef := by
  have h1 : ((ε : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).PosDef := by
    have hε' : (0 : ℂ) < (ε : ℂ) := by exact_mod_cast hε
    exact Matrix.PosDef.one.smul hε'
  have h2 : (((M₀ - ε : ℝ) : ℂ) •
      Matrix.vecMulVec (diagIndicatorVec d) (star (diagIndicatorVec d))).PosSemidef := by
    have hsub : (0 : ℂ) ≤ ((M₀ - ε : ℝ) : ℂ) := by
      exact_mod_cast sub_nonneg.mpr hM
    exact (Matrix.posSemidef_vecMulVec_self_star (diagIndicatorVec d)).smul hsub
  exact h1.add_posSemidef h2

theorem slaterMatrix_sub_smul_one_posSemidef {d : ℕ} {M₀ ε : ℝ} (hM : ε ≤ M₀) :
    (slaterMatrix (d := d) M₀ ε - (ε : ℂ) • 1).PosSemidef := by
  have hdiff : slaterMatrix (d := d) M₀ ε -
      (ε : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) =
      ((M₀ - ε : ℝ) : ℂ) •
        Matrix.vecMulVec (diagIndicatorVec d) (star (diagIndicatorVec d)) := by
    simp [slaterMatrix]
  rw [hdiff]
  have hsub : (0 : ℂ) ≤ ((M₀ - ε : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.mpr hM
  exact (Matrix.posSemidef_vecMulVec_self_star (diagIndicatorVec d)).smul hsub

theorem slaterMatrix_hermInner_diag {d : ℕ} (M₀ ε : ℝ) (α : Fin d) :
    hermInner (slaterMatrix M₀ ε) (diagConstraintMatrix α) = M₀ := by
  rw [hermInner_diagConstraintMatrix, slaterMatrix_apply]
  simp

theorem slaterMatrix_hermInner_superpos {d : ℕ} (hd : 0 < d) (M₀ ε : ℝ)
    {β : Fin d} (hβ : β.val ≠ 0) :
    hermInner (slaterMatrix M₀ ε) (superposConstraintMatrix hd β) = M₀ := by
  let p0 : Fin d := ⟨0, hd⟩
  have hne : p0 ≠ β := by
    intro h; exact hβ (by simpa [p0, Fin.ext_iff] using h.symm)
  rw [hermInner_eq_trace_re, trace_mul_superposConstraintMatrix hd _ β]
  have h1 : (p0, p0) ≠ (p0, β) := fun h ↦ hne (congrArg Prod.snd h)
  have h2 : (p0, p0) ≠ (β, p0) := fun h ↦ hne (congrArg Prod.fst h)
  have h3 : (p0, p0) ≠ (β, β) := fun h ↦ hne (congrArg Prod.fst h)
  have h4 : (p0, β) ≠ (β, p0) := fun h ↦ hne (congrArg Prod.fst h)
  have h5 : (p0, β) ≠ (β, β) := fun h ↦ hne (congrArg Prod.fst h)
  have h6 : (β, p0) ≠ (β, β) := fun h ↦ hne (congrArg Prod.snd h)
  change ((1 / 4 : ℂ) *
      ∑ p ∈ ({(p0, p0), (p0, β), (β, p0), (β, β)} : Finset (Fin d × Fin d)),
        ∑ q ∈ ({(p0, p0), (p0, β), (β, p0), (β, β)} : Finset (Fin d × Fin d)),
          slaterMatrix M₀ ε p q).re = M₀
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    h1, h2, h3, h4, h5, h6, or_self, not_false_eq_true, slaterMatrix_apply,
    h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, ite_true, ite_false,
    hne, hne.symm, and_self, and_false, false_and, add_zero, zero_add]
  have h4M :
      (1 / 4 : ℂ) * ((M₀ : ℂ) + ((M₀ - ε : ℝ) : ℂ) +
        ((ε : ℂ) + ((ε : ℂ) + (((M₀ - ε : ℝ) : ℂ) + (M₀ : ℂ))))) = (M₀ : ℂ) := by
    push_cast
    ring
  rw [h4M, Complex.ofReal_re]

theorem slaterMatrix_hermInner_norm {d : ℕ} (M₀ ε : ℝ) (γ : Fin d) :
    hermInner (slaterMatrix M₀ ε) (normConstraintMatrix γ) = M₀ + ((d : ℝ) - 1) * ε := by
  rw [hermInner_normConstraintMatrix]
  have hsplit :
      (∑ i : Fin d, (slaterMatrix M₀ ε (i, γ) (i, γ)).re) =
        (slaterMatrix M₀ ε (γ, γ) (γ, γ)).re +
          ∑ i ∈ Finset.univ.erase γ, (slaterMatrix M₀ ε (i, γ) (i, γ)).re := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ γ)]
  rw [hsplit]
  have hdiag : (slaterMatrix M₀ ε (γ, γ) (γ, γ)).re = M₀ := by
    simp [slaterMatrix_apply]
  have hoff : ∑ i ∈ Finset.univ.erase γ, (slaterMatrix M₀ ε (i, γ) (i, γ)).re =
      ((d : ℝ) - 1) * ε := by
    have hterm : ∀ i ∈ Finset.univ.erase γ, (slaterMatrix M₀ ε (i, γ) (i, γ)).re = ε := by
      intro i hi
      have hne : i ≠ γ := (Finset.mem_erase.mp hi).1
      simp [slaterMatrix_apply, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ γ),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd1 : 1 ≤ d := Fin.pos γ
    rw [Nat.cast_sub hd1, Nat.cast_one]
  rw [hdiag, hoff]

/-- Every entry of a primal-feasible matrix `F` in Eq. (11) satisfies `‖F p q‖ ≤ 1`. -/
theorem norm_entry_le_one_of_isSdpFeasible {d : ℕ} {hd : 0 < d} {Fdiag Fsup : Fin d → ℝ}
    {F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hF : IsSdpFeasible hd Fdiag Fsup F)
    (p q : Fin d × Fin d) : ‖F p q‖ ≤ 1 := by
  have hdiag_le_one : ∀ r : Fin d × Fin d, (F r r).re ≤ 1 := by
    intro ⟨i, γ⟩
    have hnorm := hF.norm_upper γ
    rw [hermInner_normConstraintMatrix] at hnorm
    have hnonneg : ∀ k : Fin d, 0 ≤ (F (k, γ) (k, γ)).re := fun k ↦
      (Complex.le_def.mp (hF.posSemidef.diag_nonneg (i := (k, γ)))).1
    have hsingle : (F (i, γ) (i, γ)).re ≤ ∑ k : Fin d, (F (k, γ) (k, γ)).re :=
      Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ i)
    linarith
  have hdiag_im : ∀ r : Fin d × Fin d, (F r r).im = 0 := fun r ↦ by
    have hH := congrFun (congrFun hF.posSemidef.isHermitian.eq r) r
    have : -(F r r).im = (F r r).im := by
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using congrArg Complex.im hH
    linarith
  have hdiag_nonneg : ∀ r : Fin d × Fin d, 0 ≤ (F r r).re := fun r ↦
    (Complex.le_def.mp (hF.posSemidef.diag_nonneg (i := r))).1
  by_cases hpq : p = q
  · subst hpq
    rw [Complex.norm_def, Complex.normSq_apply, hdiag_im p]
    have h0 := hdiag_nonneg p
    have h1 := hdiag_le_one p
    have hsq : (F p p).re * (F p p).re + 0 * 0 = (F p p).re ^ 2 := by ring
    rw [hsq, Real.sqrt_sq h0]
    exact h1
  · let z : ℂ := F p q
    have hHqp : F q p = star z := by
      have := congrFun (congrFun hF.posSemidef.isHermitian.eq q) p
      simpa [Matrix.conjTranspose_apply, z] using this.symm
    let v : Fin d × Fin d → ℂ := Pi.single p (F q q) + Pi.single q (-star z)
    have hv := (Complex.le_def.mp (hF.posSemidef.dotProduct_mulVec_nonneg v)).1
    have hmv : ∀ r : Fin d × Fin d, (F *ᵥ v) r = F r p * F q q + F r q * (-star z) := by
      intro r
      simp only [Matrix.mulVec, dotProduct, v, Pi.add_apply, mul_add, Finset.sum_add_distrib,
        Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have heval : star v ⬝ᵥ (F *ᵥ v) =
        star (F q q) * F q q * F p p - star (F q q) * star z * z -
          z * F q q * star z + z * star z * F q q := by
      simp only [dotProduct, hmv, v, Pi.add_apply, Pi.star_apply, star_add, add_mul,
        Finset.sum_add_distrib, Pi.single_apply, apply_ite star, star_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, star_neg, star_star, hHqp]
      ring
    have hFq_real : F q q = ((F q q).re : ℂ) := by
      apply Complex.ext <;> simp [hdiag_im q]
    have hFp_real : F p p = ((F p p).re : ℂ) := by
      apply Complex.ext <;> simp [hdiag_im p]
    rw [heval, hFq_real, hFp_real] at hv
    have hsimp :
        (star ((F q q).re : ℂ) * ((F q q).re : ℂ) * ((F p p).re : ℂ) -
          star ((F q q).re : ℂ) * star z * z - z * ((F q q).re : ℂ) * star z +
          z * star z * ((F q q).re : ℂ)).re =
        (F q q).re * ((F p p).re * (F q q).re - ‖z‖ ^ 2) := by
      have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hzz' : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hzz]
      have hst : star ((F q q).re : ℂ) = ((F q q).re : ℂ) := by simp
      rw [hst]
      have heq : ((F q q).re : ℂ) * ((F q q).re : ℂ) * ((F p p).re : ℂ) -
          ((F q q).re : ℂ) * star z * z - z * ((F q q).re : ℂ) * star z +
          z * star z * ((F q q).re : ℂ) =
          (((F q q).re * ((F p p).re * (F q q).re - ‖z‖ ^ 2) : ℝ) : ℂ) := by
        have hzz1 : z * ((F q q).re : ℂ) * star z = ((F q q).re : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          calc z * ((F q q).re : ℂ) * star z = ((F q q).re : ℂ) * (z * star z) := by ring
            _ = ((F q q).re : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hzz]
        have hzz2 : ((F q q).re : ℂ) * star z * z = ((F q q).re : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_assoc, hzz']
        rw [hzz1, hzz2, hzz]
        simp only [Complex.ofReal_mul, Complex.ofReal_sub]
        ring
      rw [heq, Complex.ofReal_re]
    rw [hsimp, Complex.zero_re] at hv
    by_cases hFq0 : (F q q).re = 0
    · have hFqz : F q q = 0 := by
        apply Complex.ext <;> simp [hFq0, hdiag_im q]
      have hq0 : star (Pi.single q (1 : ℂ)) ⬝ᵥ (F *ᵥ Pi.single q (1 : ℂ)) = 0 := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply, hFqz]
      have hmv0 := (Matrix.PosSemidef.dotProduct_mulVec_zero_iff hF.posSemidef).mp hq0
      have hFpq0 : F p q = 0 := by
        have := congrFun hmv0 p
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
      rw [hFpq0, norm_zero]
      norm_num
    · have hFq_pos : 0 < (F q q).re := lt_of_le_of_ne (hdiag_nonneg q) (Ne.symm hFq0)
      have hsq_le : ‖z‖ ^ 2 ≤ (F p p).re * (F q q).re := by nlinarith
      have hprod_le : (F p p).re * (F q q).re ≤ 1 := by
        calc (F p p).re * (F q q).re ≤ 1 * 1 :=
              mul_le_mul (hdiag_le_one p) (hdiag_le_one q) (hdiag_nonneg q) (by norm_num)
          _ = 1 := one_mul 1
      have h1 : ‖z‖ ^ 2 ≤ 1 := le_trans hsq_le hprod_le
      nlinarith [norm_nonneg z]

end Papers.arxiv_2509_06360
