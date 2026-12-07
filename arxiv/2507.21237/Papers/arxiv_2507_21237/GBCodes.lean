module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Arnault, Philippe Gaborit, Nicolas
   Saussay, "(2,2)-GB Codes: Classification and Comparison With Weight-4 Surface Codes",
   arXiv:2507.21237, https://arxiv.org/abs/2507.21237v1, DOI:
   https://doi.org/10.1109/tit.2026.3691161. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21237.Foundations
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import PaperLib.InformationTheory.Coding.CyclicCode
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Generalized Bicycle (GB) Codes and Polynomial Equivalence

This module formalizes Section 3.1 and Section 3.2.1–3.2.2 (`L387–524`) of Arnault, Gaborit,
and Saussay (`arXiv:2507.21237v1`), establishing:
- Circulant matrices `circulantPoly n A` over $\mathbb{F}_2$ via `Polynomial.aeval` on the
  cyclic shift matrix `circulantShift n`, giving an algebra isomorphism from
  $\mathbb{F}_2[X] / (X^n - 1)$;
- Generalized Bicycle codes `gbCSSCode n A B` with parity-check matrices
  `gbHX n A B = [A, B]` and `gbHZ n A B = [Bᵀ, Aᵀ]` (`L421`), CSS commutation, distance
  symmetry $d = d_X = d_Z$, dimension formula $k = 2 \deg(\gcd(A(X), B(X), X^n - 1))$, and
  polynomial characterizations of $\ker(\mathbf{H}_X)$ and $\mathrm{rs}(\mathbf{H}_Z)$
  (`L427–438`);
- `prop:equivalent_GB_codes` (`L448–464`), showing invariance of $(k, d_X, d_Z, d)$ under
  monomial shifts $(A(X) X^i, B(X) X^j)$ and coprime substitutions $X \mapsto X^k$ (both before
  and after reduction modulo $X^n - 1$), together with the two-term specialization
  $d(GB(1 + X^r, 1 + X^s, n)) = d(GB(1 + X, 1 + X^\alpha, n))$;
- The equivalence between two-term GB codes $GB(1 + X^a, 1 + X^b, n)$ and Cayley multigraph CSS
  codes $CSS(\mathbb{Z}/n\mathbb{Z}, \bar{a}, \bar{b})$ (`L493–501`), together with the periodicity
  lattice $\ker \Phi$ (`L507–521`).
-/

namespace Papers.arxiv_2507_21237

public section

open Polynomial
open scoped Matrix

/-- Embedding of `ℕ` into `Fin n` modulo `n` via `ZMod.finEquiv n`. -/
def finOfNat (n : ℕ) [NeZero n] (m : ℕ) : Fin n :=
  (ZMod.finEquiv n).symm (m : ZMod n)

lemma finOfNat_def (n : ℕ) [NeZero n] (m : ℕ) :
    finOfNat n m = (ZMod.finEquiv n).symm (m : ZMod n) := by
  simp only [finOfNat]

@[simp]
private lemma finEquiv_finOfNat (n : ℕ) [NeZero n] (m : ℕ) :
    ZMod.finEquiv n (finOfNat n m) = (m : ZMod n) :=
  (ZMod.finEquiv n).apply_symm_apply _

@[simp]
private lemma finOfNat_zero (n : ℕ) [NeZero n] : finOfNat n 0 = 0 := by
  simp [finOfNat_def]

@[simp]
private lemma finOfNat_one (n : ℕ) [NeZero n] : finOfNat n 1 = 1 := by
  simp [finOfNat_def]

private lemma finOfNat_succ (n : ℕ) [NeZero n] (m : ℕ) :
    finOfNat n (m + 1) = finOfNat n m + 1 := by
  simp [finOfNat_def]

@[simp]
private lemma finOfNat_self (n : ℕ) [NeZero n] : finOfNat n n = 0 := by
  simp [finOfNat_def]

/-! ### 1. Circulant Matrices Over $\mathbb{F}_2[X]/(X^n - 1)$ -/

section CirculantPoly

/-- The $n \times n$ cyclic shift matrix $\mathrm{Circ}(X, n)$ over $\mathbb{F}_2$. -/
def circulantShift (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.circulant (fun i : Fin n ↦ if (i : ℕ) = 1 % n then 1 else 0)

lemma circulantShift_def (n : ℕ) :
    circulantShift n = Matrix.circulant (fun i : Fin n ↦ if (i : ℕ) = 1 % n then 1 else 0) := by
  simp only [circulantShift]

@[simp]
lemma circulantShift_apply {n : ℕ} [NeZero n] (i j : Fin n) :
    circulantShift n i j = if i - j = (1 : Fin n) then 1 else 0 := by
  simp only [circulantShift_def, Matrix.circulant_apply]
  have hiff : ((i - j : Fin n) : ℕ) = 1 % n ↔ i - j = (1 : Fin n) := by
    constructor
    · intro h
      apply Fin.ext
      simpa [Fin.val_one'] using h
    · intro h
      rw [h, Fin.val_one']
  by_cases hc : i - j = (1 : Fin n)
  · simp [hc]
  · have hc' : ((i - j : Fin n) : ℕ) ≠ 1 % n := fun h ↦ hc (hiff.mp h)
    simp [hc, hc']

lemma circulantShift_pow_apply {n : ℕ} [NeZero n] (k : ℕ) (i j : Fin n) :
    (circulantShift n ^ k) i j = if i - j = finOfNat n k then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    simp [Matrix.one_apply, sub_eq_zero]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_eq_single (i - finOfNat n k)]
    · have hsub : i - finOfNat n k - j = 1 ↔ i - j = finOfNat n (k + 1) := by
        rw [finOfNat_succ]
        constructor
        · intro h
          calc
            i - j = (i - finOfNat n k - j) + finOfNat n k := by abel
            _ = 1 + finOfNat n k := by rw [h]
            _ = finOfNat n k + 1 := by abel
        · intro h
          calc
            i - finOfNat n k - j = (i - j) - finOfNat n k := by abel
            _ = (finOfNat n k + 1) - finOfNat n k := by rw [h]
            _ = 1 := by abel
      simp only [ih, sub_sub_self, ↓reduceIte, circulantShift_apply, one_mul]
      by_cases hc : i - finOfNat n k - j = 1
      · simp [hc, hsub.mp hc]
      · have hc' : i - j ≠ finOfNat n (k + 1) := fun h ↦ hc (hsub.mpr h)
        simp [hc, hc']
    · intro x _ hx
      have hne : i - x ≠ finOfNat n k := by
        intro h
        apply hx
        calc
          x = i - (i - x) := by abel
          _ = i - finOfNat n k := by rw [h]
      simp [ih, hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))

@[simp]
lemma circulantShift_pow_self (n : ℕ) : circulantShift n ^ n = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    ext i j
    simp [circulantShift_pow_apply, Matrix.one_apply, sub_eq_zero]

lemma circulantShift_pow_eq_mod (n m : ℕ) :
    circulantShift n ^ m = circulantShift n ^ (m % n) := by
  conv_lhs => rw [← Nat.div_add_mod m n]
  rw [pow_add, pow_mul, circulantShift_pow_self, one_pow, one_mul]

/-- The $n \times n$ circulant matrix $\mathrm{Circ}(A(X), n) = A(\mathrm{Circ}(X, n))$ over
$\mathbb{F}_2$. -/
noncomputable def circulantPoly (n : ℕ) (A : Polynomial (ZMod 2)) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  Polynomial.aeval (circulantShift n) A

lemma circulantPoly_def (n : ℕ) (A : Polynomial (ZMod 2)) :
    circulantPoly n A = Polynomial.aeval (circulantShift n) A := by
  simp only [circulantPoly]

@[simp]
lemma circulantPoly_zero (n : ℕ) : circulantPoly n 0 = 0 := by
  simp [circulantPoly_def]

@[simp]
lemma circulantPoly_one (n : ℕ) : circulantPoly n 1 = 1 := by
  simp [circulantPoly_def]

@[simp]
lemma circulantPoly_X (n : ℕ) : circulantPoly n X = circulantShift n := by
  simp [circulantPoly_def]

@[simp]
lemma circulantPoly_add (n : ℕ) (A B : Polynomial (ZMod 2)) :
    circulantPoly n (A + B) = circulantPoly n A + circulantPoly n B := by
  simp [circulantPoly_def]

@[simp]
lemma circulantPoly_sub (n : ℕ) (A B : Polynomial (ZMod 2)) :
    circulantPoly n (A - B) = circulantPoly n A - circulantPoly n B := by
  simp [circulantPoly_def]

@[simp]
lemma circulantPoly_mul (n : ℕ) (A B : Polynomial (ZMod 2)) :
    circulantPoly n (A * B) = circulantPoly n A * circulantPoly n B := by
  simp [circulantPoly_def]

@[simp]
lemma circulantPoly_pow (n : ℕ) (A : Polynomial (ZMod 2)) (k : ℕ) :
    circulantPoly n (A ^ k) = circulantPoly n A ^ k := by
  simp [circulantPoly_def]

lemma circulantPoly_X_pow_sub_one (n : ℕ) : circulantPoly n (X ^ n - 1) = 0 := by
  simp [circulantPoly_def]

lemma circulantPoly_mod (n : ℕ) (A : Polynomial (ZMod 2)) :
    circulantPoly n (A % (X ^ n - 1)) = circulantPoly n A := by
  have hdiv := EuclideanDomain.div_add_mod A (X ^ n - 1)
  have hap := congrArg (circulantPoly n) hdiv
  simp only [circulantPoly_add, circulantPoly_mul, circulantPoly_X_pow_sub_one,
    zero_mul, zero_add] at hap
  exact hap

private lemma X_pow_sub_one_monic {n : ℕ} [NeZero n] :
    (X ^ n - 1 : (ZMod 2)[X]).Monic := by
  rw [sub_eq_add_neg, ← map_one C, ← map_neg C]
  exact Polynomial.monic_X_pow_add_C (-1 : ZMod 2) (NeZero.ne n)

private lemma degree_X_pow_sub_one {n : ℕ} [NeZero n] :
    (X ^ n - 1 : (ZMod 2)[X]).degree = (n : WithBot ℕ) := by
  rw [← map_one C]
  exact Polynomial.degree_X_pow_sub_C (NeZero.pos n) (1 : ZMod 2)

private lemma mod_X_pow_sub_one_eq_self {n : ℕ} [NeZero n] {P : Polynomial (ZMod 2)}
    (hdeg : P.degree < (n : WithBot ℕ)) :
    P % (X ^ n - 1) = P := by
  have hm : (X ^ n - 1 : (ZMod 2)[X]).Monic := X_pow_sub_one_monic
  rw [← Polynomial.modByMonic_eq_mod]
  · apply (Polynomial.modByMonic_eq_self_iff hm).mpr
    rwa [degree_X_pow_sub_one]
  · exact hm

private lemma dvd_self_sub_mod (P D : Polynomial (ZMod 2)) :
    D ∣ (P - P % D) := by
  refine ⟨P / D, ?_⟩
  have hdiv := EuclideanDomain.div_add_mod P D
  calc
    P - P % D = (D * (P / D) + P % D) - P % D := by rw [hdiv]
    _ = D * (P / D) := by ring

private lemma dvd_mod_sub_self (P D : Polynomial (ZMod 2)) :
    D ∣ (P % D - P) := by
  have h := dvd_neg.mpr (dvd_self_sub_mod P D)
  rwa [neg_sub] at h

private lemma dvd_mod_of_dvd {P Q D : Polynomial (ZMod 2)} (hP : D ∣ P) (hQ : D ∣ Q) :
    D ∣ P % Q := by
  have hdiv := EuclideanDomain.div_add_mod P Q
  have hsub : P % Q = P - Q * (P / Q) := by
    calc P % Q = (Q * (P / Q) + P % Q) - Q * (P / Q) := by ring
      _ = P - Q * (P / Q) := by rw [hdiv]
  rw [hsub]
  exact dvd_sub hP (dvd_mul_of_dvd_left hQ _)

private lemma mod_eq_mod_iff_dvd_sub {P Q D : Polynomial (ZMod 2)} :
    P % D = Q % D ↔ D ∣ (P - Q) := by
  have hP := EuclideanDomain.div_add_mod P D
  have hQ := EuclideanDomain.div_add_mod Q D
  have hdiff : (P - Q) - (P % D - Q % D) = D * (P / D - Q / D) := by
    calc
      (P - Q) - (P % D - Q % D) =
          (D * (P / D) + P % D - (D * (Q / D) + Q % D)) - (P % D - Q % D) := by
        rw [hP, hQ]
      _ = D * (P / D - Q / D) := by ring
  constructor
  · intro h
    refine ⟨P / D - Q / D, ?_⟩
    rw [h, sub_self, sub_zero] at hdiff
    exact hdiff
  · rintro ⟨K, hK⟩
    have hdvd : D ∣ (P % D - Q % D) := by
      refine ⟨K - (P / D - Q / D), ?_⟩
      calc
        P % D - Q % D = (P - Q) - ((P - Q) - (P % D - Q % D)) := by ring
        _ = D * K - D * (P / D - Q / D) := by rw [hdiff, hK]
        _ = D * (K - (P / D - Q / D)) := by ring
    rcases eq_or_ne D 0 with rfl | hD0
    · simp only [zero_dvd_iff] at hdvd
      exact sub_eq_zero.mp hdvd
    · have hsub0 : P % D - Q % D = 0 := by
        by_contra hne
        have hlt1 : (P % D).degree < D.degree := EuclideanDomain.mod_lt P hD0
        have hlt2 : (Q % D).degree < D.degree := EuclideanDomain.mod_lt Q hD0
        have hlt : (P % D - Q % D).degree < D.degree :=
          lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hlt1 hlt2)
        have hle : D.degree ≤ (P % D - Q % D).degree := Polynomial.degree_le_of_dvd hdvd hne
        exact not_lt_of_ge hle hlt
      exact sub_eq_zero.mp hsub0

private lemma poly_add_mod_X_pow_sub_one {n : ℕ} [NeZero n] (P Q : Polynomial (ZMod 2)) :
    P % (X ^ n - 1) + Q % (X ^ n - 1) = (P + Q) % (X ^ n - 1) := by
  have hm : (X ^ n - 1 : (ZMod 2)[X]).Monic := X_pow_sub_one_monic
  have hdeg : (P % (X ^ n - 1) + Q % (X ^ n - 1)).degree < (n : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · have hlt := Polynomial.degree_mod_lt P hm.ne_zero
      rwa [degree_X_pow_sub_one] at hlt
    · have hlt := Polynomial.degree_mod_lt Q hm.ne_zero
      rwa [degree_X_pow_sub_one] at hlt
  rw [← mod_X_pow_sub_one_eq_self hdeg]
  apply mod_eq_mod_iff_dvd_sub.mpr
  have hs := dvd_neg.mpr (dvd_add (dvd_self_sub_mod P (X ^ n - 1))
    (dvd_self_sub_mod Q (X ^ n - 1)))
  convert hs using 1
  ring

private lemma poly_mul_mod_add_mul_mod_X_pow_sub_one {n : ℕ} [NeZero n]
    (A U B V : Polynomial (ZMod 2)) :
    (A * (U % (X ^ n - 1))) % (X ^ n - 1) + (B * (V % (X ^ n - 1))) % (X ^ n - 1) =
      (A * U + B * V) % (X ^ n - 1) := by
  rw [poly_add_mod_X_pow_sub_one]
  apply mod_eq_mod_iff_dvd_sub.mpr
  have hU := dvd_mul_of_dvd_right (dvd_self_sub_mod U (X ^ n - 1)) A
  have hV := dvd_mul_of_dvd_right (dvd_self_sub_mod V (X ^ n - 1)) B
  have hs := dvd_neg.mpr (dvd_add hU hV)
  convert hs using 1
  ring

private lemma val_finOfNat {n : ℕ} [NeZero n] (m : ℕ) :
    ((finOfNat n m : Fin n) : ℕ) = m % n := by
  rcases n with _ | n
  · exact absurd rfl (NeZero.ne 0)
  · simp only [finOfNat_def, ZMod.finEquiv]
    exact ZMod.val_natCast (n := n + 1) m

private lemma finOfNat_val_eq_self {n : ℕ} [NeZero n] (x : Fin n) :
    finOfNat n (x : ℕ) = x := by
  apply Fin.ext
  rw [val_finOfNat, Nat.mod_eq_of_lt x.isLt]

lemma circulantPoly_apply_of_natDegree_lt {n : ℕ} [NeZero n]
    {A : Polynomial (ZMod 2)} (hA : A.natDegree < n) (i j : Fin n) :
    circulantPoly n A i j = A.coeff ((i - j : Fin n) : ℕ) := by
  have hasum : A = ∑ k ∈ Finset.range n, Polynomial.monomial k (A.coeff k) :=
    Polynomial.as_sum_range' A n hA
  conv_lhs => rw [hasum]
  simp only [circulantPoly_def, map_sum, Matrix.sum_apply]
  have hterm : ∀ k ∈ Finset.range n,
      (Polynomial.aeval (circulantShift n) (Polynomial.monomial k (A.coeff k))) i j =
        if i - j = finOfNat n k then A.coeff k else 0 := by
    intro k _
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_apply, smul_eq_mul, circulantShift_pow_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single ((i - j : Fin n) : ℕ)]
  · simp [finOfNat_val_eq_self]
  · intro k hk hne
    have hfin : i - j ≠ finOfNat n k := by
      intro heq
      apply hne
      have hval : ((i - j : Fin n) : ℕ) = ((finOfNat n k : Fin n) : ℕ) :=
        congrArg Fin.val heq
      rw [val_finOfNat, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)] at hval
      exact hval.symm
    simp [hfin]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (i - j).isLt))

lemma circulantPoly_eq_matrix_circulant {n : ℕ} [NeZero n] (A : Polynomial (ZMod 2)) :
    circulantPoly n A =
      Matrix.circulant (TauCeti.polyToCodeword n (A % (X ^ n - 1))) := by
  have hm : (X ^ n - 1 : (ZMod 2)[X]).Monic := X_pow_sub_one_monic
  have hdeg : (A % (X ^ n - 1)).natDegree < n := by
    by_cases h0 : A % (X ^ n - 1) = 0
    · simp [h0, NeZero.pos n]
    · rw [Polynomial.natDegree_lt_iff_degree_lt h0, ← degree_X_pow_sub_one (n := n)]
      exact Polynomial.degree_mod_lt A hm.ne_zero
  rw [← circulantPoly_mod]
  ext i j
  rw [circulantPoly_apply_of_natDegree_lt hdeg, Matrix.circulant_apply,
    TauCeti.polyToCodeword_apply]

theorem circulantPoly_eq_zero_iff {n : ℕ} [NeZero n] (A : Polynomial (ZMod 2)) :
    circulantPoly n A = 0 ↔ (X ^ n - 1 : (ZMod 2)[X]) ∣ A := by
  constructor
  · intro h
    rw [circulantPoly_eq_matrix_circulant] at h
    have hv : TauCeti.polyToCodeword n (A % (X ^ n - 1)) = 0 := by
      ext i
      have hi0 := congrFun (congrFun h i) 0
      simpa [Matrix.circulant_apply] using hi0
    have hp := congrArg (TauCeti.codewordToPoly (R := ZMod 2) (n := n)) hv
    have hm : (X ^ n - 1 : (ZMod 2)[X]).Monic := X_pow_sub_one_monic
    have hdeg : (A % (X ^ n - 1)).degree < (n : WithBot ℕ) := by
      have hlt := Polynomial.degree_mod_lt A hm.ne_zero
      rwa [degree_X_pow_sub_one] at hlt
    rw [TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hdeg, map_zero] at hp
    exact EuclideanDomain.mod_eq_zero.mp hp
  · intro hdvd
    rw [← circulantPoly_mod, EuclideanDomain.mod_eq_zero.mpr hdvd, circulantPoly_zero]

theorem circulantPoly_eq_iff {n : ℕ} [NeZero n] (A B : Polynomial (ZMod 2)) :
    circulantPoly n A = circulantPoly n B ↔ A % (X ^ n - 1) = B % (X ^ n - 1) := by
  rw [← sub_eq_zero, ← circulantPoly_sub, circulantPoly_eq_zero_iff, mod_eq_mod_iff_dvd_sub]

theorem circulantPoly_mul_comm (n : ℕ) (A B : Polynomial (ZMod 2)) :
    circulantPoly n A * circulantPoly n B = circulantPoly n B * circulantPoly n A := by
  rw [← circulantPoly_mul, mul_comm A B, circulantPoly_mul]

private lemma circulantShift_mulVec {n : ℕ} [NeZero n] (v : Fin n → ZMod 2) :
    circulantShift n *ᵥ v = TauCeti.cyclicShift (ZMod 2) n v := by
  ext i
  rw [TauCeti.cyclicShift_apply, Matrix.mulVec, dotProduct]
  have hperm : (TauCeti.cyclicShiftPerm n).symm i = i - (1 : Fin n) := by
    apply Fin.ext
    rw [TauCeti.cyclicShiftPerm_symm_apply_val, Fin.val_sub, Fin.val_one']
    have hn : 0 < n := NeZero.pos n
    by_cases hn1 : n = 1
    · subst hn1; simp
    · have hlt1 : 1 < n := Nat.lt_of_le_of_ne hn (Ne.symm hn1)
      rw [Nat.mod_eq_of_lt hlt1]
      by_cases hi : (i : ℕ) = 0
      · simp [hi]
      · have hsub : n - 1 + (i : ℕ) = ((i : ℕ) - 1) + n := by omega
        rw [add_comm (i : ℕ) (n - 1), hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hperm, Finset.sum_eq_single (i - (1 : Fin n))]
  · simp
  · intro j _ hy
    have hne : i - j ≠ (1 : Fin n) := by
      intro h
      apply hy
      calc
        j = i - (i - j) := by abel
        _ = i - 1 := by rw [h]
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

/-- Multiplying `circulantPoly n A` by column vector `b` corresponds to the polynomial product
`A(X) * B(X) mod (X^n - 1)` (`L406–411`). -/
theorem codewordToPoly_circulantPoly_mulVec {n : ℕ} [NeZero n]
    (A : Polynomial (ZMod 2)) (b : Fin n → ZMod 2) :
    TauCeti.codewordToPoly (circulantPoly n A *ᵥ b) =
      (A * TauCeti.codewordToPoly b) % (X ^ n - 1) := by
  have hdvd : (X ^ n - 1 : (ZMod 2)[X]) ∣
      (TauCeti.codewordToPoly (circulantPoly n A *ᵥ b) - A * TauCeti.codewordToPoly b) := by
    induction A using Polynomial.induction_on' with
    | add P Q ihP ihQ =>
      rw [circulantPoly_add, Matrix.add_mulVec, map_add, add_mul]
      have h := dvd_add ihP ihQ
      convert h using 1
      ring
    | monomial k a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, circulantPoly_mul, circulantPoly_pow,
        circulantPoly_X, circulantPoly_def, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_mulVec,
        map_smul, smul_eq_C_mul, mul_assoc, ← mul_sub]
      refine dvd_mul_of_dvd_right ?_ (C a)
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, circulantShift_mulVec]
        have hcs := TauCeti.codewordToPoly_cyclicShift ((circulantShift n ^ k) *ᵥ b)
        have h1 : (X ^ n - 1 : (ZMod 2)[X]) ∣
            (TauCeti.codewordToPoly
                (TauCeti.cyclicShift (ZMod 2) n ((circulantShift n ^ k) *ᵥ b)) -
              X * TauCeti.codewordToPoly ((circulantShift n ^ k) *ᵥ b)) := by
          refine ⟨-C (((circulantShift n ^ k) *ᵥ b)
            ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩), ?_⟩
          rw [hcs]
          ring
        have h2 := dvd_mul_of_dvd_right ihk X
        have h3 := dvd_add h1 h2
        convert h3 using 1
        rw [pow_succ']
        ring
  have hmod_eq := mod_eq_mod_iff_dvd_sub.mpr hdvd
  rwa [mod_X_pow_sub_one_eq_self (TauCeti.degree_codewordToPoly_lt _)] at hmod_eq

theorem circulantPoly_mulVec_eq_zero_iff {n : ℕ} [NeZero n]
    (A : Polynomial (ZMod 2)) (b : Fin n → ZMod 2) :
    circulantPoly n A *ᵥ b = 0 ↔
      (X ^ n - 1 : (ZMod 2)[X]) ∣ A * TauCeti.codewordToPoly b := by
  constructor
  · intro h
    have hp := congrArg (TauCeti.codewordToPoly (R := ZMod 2) (n := n)) h
    rw [codewordToPoly_circulantPoly_mulVec, map_zero] at hp
    exact EuclideanDomain.mod_eq_zero.mp hp
  · intro hdvd
    apply TauCeti.codewordToPoly_injective
    rw [codewordToPoly_circulantPoly_mulVec, map_zero]
    exact EuclideanDomain.mod_eq_zero.mpr hdvd

end CirculantPoly

/-! ### 2. Generalized Bicycle Codes `GB(A(X), B(X), n)` -/

section GBCodes

/-- The $X$-parity-check matrix $\mathbf{H}_X = [\mathbf{A}, \mathbf{B}]$ of the Generalized
Bicycle code $GB(A(X), B(X), n)$ (`L421`). -/
noncomputable def gbHX (n : ℕ) (A B : Polynomial (ZMod 2)) :
    Matrix (Fin n) (Fin n ⊕ Fin n) (ZMod 2) :=
  Matrix.fromCols (circulantPoly n A) (circulantPoly n B)

/-- The $Z$-parity-check matrix $\mathbf{H}_Z = [\mathbf{B}^\intercal, \mathbf{A}^\intercal]$ of
the Generalized Bicycle code $GB(A(X), B(X), n)$ (`L421`). -/
noncomputable def gbHZ (n : ℕ) (A B : Polynomial (ZMod 2)) :
    Matrix (Fin n) (Fin n ⊕ Fin n) (ZMod 2) :=
  Matrix.fromCols (circulantPoly n B)ᵀ (circulantPoly n A)ᵀ

lemma gbHX_def (n : ℕ) (A B : Polynomial (ZMod 2)) :
    gbHX n A B = Matrix.fromCols (circulantPoly n A) (circulantPoly n B) := by
  simp only [gbHX]

lemma gbHZ_def (n : ℕ) (A B : Polynomial (ZMod 2)) :
    gbHZ n A B = Matrix.fromCols (circulantPoly n B)ᵀ (circulantPoly n A)ᵀ := by
  simp only [gbHZ]

@[simp]
lemma gbHX_apply_inl (n : ℕ) (A B : Polynomial (ZMod 2)) (i j : Fin n) :
    gbHX n A B i (Sum.inl j) = circulantPoly n A i j := by
  simp only [gbHX_def, Matrix.fromCols_apply_inl]

@[simp]
lemma gbHX_apply_inr (n : ℕ) (A B : Polynomial (ZMod 2)) (i j : Fin n) :
    gbHX n A B i (Sum.inr j) = circulantPoly n B i j := by
  simp only [gbHX_def, Matrix.fromCols_apply_inr]

@[simp]
lemma gbHZ_apply_inl (n : ℕ) (A B : Polynomial (ZMod 2)) (i j : Fin n) :
    gbHZ n A B i (Sum.inl j) = circulantPoly n B j i := by
  simp only [gbHZ_def, Matrix.fromCols_apply_inl, Matrix.transpose_apply]

@[simp]
lemma gbHZ_apply_inr (n : ℕ) (A B : Polynomial (ZMod 2)) (i j : Fin n) :
    gbHZ n A B i (Sum.inr j) = circulantPoly n A j i := by
  simp only [gbHZ_def, Matrix.fromCols_apply_inr, Matrix.transpose_apply]

@[simp]
lemma gbHX_mod_left (n : ℕ) (A B : Polynomial (ZMod 2)) :
    gbHX n (A % (X ^ n - 1)) B = gbHX n A B := by
  rw [gbHX_def, gbHX_def, circulantPoly_mod]

@[simp]
lemma gbHX_mod_right (n : ℕ) (A B : Polynomial (ZMod 2)) :
    gbHX n A (B % (X ^ n - 1)) = gbHX n A B := by
  rw [gbHX_def, gbHX_def, circulantPoly_mod]

@[simp]
lemma gbHZ_mod_left (n : ℕ) (A B : Polynomial (ZMod 2)) :
    gbHZ n (A % (X ^ n - 1)) B = gbHZ n A B := by
  rw [gbHZ_def, gbHZ_def, circulantPoly_mod]

@[simp]
lemma gbHZ_mod_right (n : ℕ) (A B : Polynomial (ZMod 2)) :
    gbHZ n A (B % (X ^ n - 1)) = gbHZ n A B := by
  rw [gbHZ_def, gbHZ_def, circulantPoly_mod]

/-- The Generalized Bicycle code $GB(A(X), B(X), n)$ as a canonical `QuantumCoding.CSSCode`
(`L421`). -/
noncomputable def gbCSSCode (n : ℕ) (A B : Polynomial (ZMod 2)) :
    QuantumCoding.CSSCode (Fin n ⊕ Fin n) (Fin n) (Fin n) :=
  cssCode (gbHX n A B) (gbHZ n A B)

lemma gbCSSCode_def (n : ℕ) (A B : Polynomial (ZMod 2)) :
    gbCSSCode n A B = cssCode (gbHX n A B) (gbHZ n A B) := by
  simp only [gbCSSCode]

@[simp]
lemma gbCSSCode_hX (n : ℕ) (A B : Polynomial (ZMod 2)) :
    (gbCSSCode n A B).hX = gbHX n A B := by
  rw [gbCSSCode_def, cssCode_hX]

@[simp]
lemma gbCSSCode_hZ (n : ℕ) (A B : Polynomial (ZMod 2)) :
    (gbCSSCode n A B).hZ = gbHZ n A B := by
  rw [gbCSSCode_def, cssCode_hZ]

@[simp]
lemma gbCSSCode_mod_left (n : ℕ) (A B : Polynomial (ZMod 2)) :
    gbCSSCode n (A % (X ^ n - 1)) B = gbCSSCode n A B := by
  rw [gbCSSCode_def, gbCSSCode_def, gbHX_mod_left, gbHZ_mod_left]

@[simp]
lemma gbCSSCode_mod_right (n : ℕ) (A B : Polynomial (ZMod 2)) :
    gbCSSCode n A (B % (X ^ n - 1)) = gbCSSCode n A B := by
  rw [gbCSSCode_def, gbCSSCode_def, gbHX_mod_right, gbHZ_mod_right]

lemma gbCSSCode_mod (n : ℕ) (A B : Polynomial (ZMod 2)) :
    gbCSSCode n (A % (X ^ n - 1)) (B % (X ^ n - 1)) = gbCSSCode n A B := by
  rw [gbCSSCode_mod_left, gbCSSCode_mod_right]

/-- CSS orthogonality $\mathbf{H}_X \mathbf{H}_Z^\intercal = 0$ for every Generalized Bicycle
code $GB(A(X), B(X), n)$ (`L421`). -/
theorem gbHX_mul_gbHZ_transpose (n : ℕ) (A B : Polynomial (ZMod 2)) :
    gbHX n A B * (gbHZ n A B)ᵀ = 0 := by
  rw [gbHX_def, gbHZ_def, Matrix.transpose_fromCols, Matrix.transpose_transpose,
    Matrix.transpose_transpose, Matrix.fromCols_mul_fromRows,
    circulantPoly_mul_comm n A B]
  ext i j
  simp only [Matrix.add_apply, Matrix.zero_apply]
  exact zmod2_add_self _

/-- Every Generalized Bicycle code $GB(A(X), B(X), n)$ satisfies the CSS commutation condition
(`L421`). -/
theorem gbCSSCode_commutes (n : ℕ) (A B : Polynomial (ZMod 2)) :
    (gbCSSCode n A B).Commutes := by
  rw [gbCSSCode_def, cssCode_commutes_iff]
  exact gbHX_mul_gbHZ_transpose n A B

private lemma gbHX_mulVec (n : ℕ) (A B : Polynomial (ZMod 2)) (c : Fin n ⊕ Fin n → ZMod 2) :
    gbHX n A B *ᵥ c =
      circulantPoly n A *ᵥ (c ∘ Sum.inl) + circulantPoly n B *ᵥ (c ∘ Sum.inr) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- A vector $c = (u, v) \in \mathbb{F}_2^{2n}$ belongs to $\ker(\mathbf{H}_X)$ if and only if
$A(X) U(X) + B(X) V(X) \equiv 0 \pmod{X^n - 1}$ (`L427`). -/
theorem mem_checkedBy_gbHX_iff {n : ℕ} [NeZero n]
    (A B : Polynomial (ZMod 2)) (c : Fin n ⊕ Fin n → ZMod 2) :
    c ∈ (gbHX n A B).checkedBy ↔
      (X ^ n - 1 : (ZMod 2)[X]) ∣
        (A * TauCeti.codewordToPoly (c ∘ Sum.inl) +
          B * TauCeti.codewordToPoly (c ∘ Sum.inr)) := by
  rw [Matrix.mem_checkedBy_iff, gbHX_mulVec]
  constructor
  · intro h0
    have hp := congrArg (TauCeti.codewordToPoly (R := ZMod 2) (n := n)) h0
    rw [map_add, codewordToPoly_circulantPoly_mulVec, codewordToPoly_circulantPoly_mulVec,
      map_zero] at hp
    rw [← EuclideanDomain.mod_eq_zero, ← poly_add_mod_X_pow_sub_one, hp]
  · intro hdvd
    apply TauCeti.codewordToPoly_injective
    rw [map_add, codewordToPoly_circulantPoly_mulVec, codewordToPoly_circulantPoly_mulVec,
      map_zero, poly_add_mod_X_pow_sub_one, EuclideanDomain.mod_eq_zero.mpr hdvd]

private lemma mem_generatedBy_gbHZ_coord {n : ℕ} [NeZero n]
    (P : Polynomial (ZMod 2)) (u h : Fin n → ZMod 2) (H : Polynomial (ZMod 2))
    (hh : (X ^ n - 1 : (ZMod 2)[X]) ∣ (H - TauCeti.codewordToPoly h))
    (hdvd : (X ^ n - 1 : (ZMod 2)[X]) ∣ (TauCeti.codewordToPoly u - P * H)) :
    u = circulantPoly n P *ᵥ h := by
  apply TauCeti.codewordToPoly_injective
  rw [← sub_eq_zero]
  have hdiff : (X ^ n - 1 : (ZMod 2)[X]) ∣
      (TauCeti.codewordToPoly u - TauCeti.codewordToPoly (circulantPoly n P *ᵥ h)) := by
    have h1 : (X ^ n - 1 : (ZMod 2)[X]) ∣
        (TauCeti.codewordToPoly (circulantPoly n P *ᵥ h) - P * TauCeti.codewordToPoly h) := by
      rw [codewordToPoly_circulantPoly_mulVec]
      exact dvd_mod_sub_self _ _
    have h2 := dvd_add hdvd (dvd_mul_of_dvd_right hh P)
    have h3 := dvd_sub h2 h1
    convert h3 using 1
    ring
  have hdeg : (TauCeti.codewordToPoly u -
      TauCeti.codewordToPoly (circulantPoly n P *ᵥ h)).degree < (n : WithBot ℕ) :=
    lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
      (max_lt (TauCeti.degree_codewordToPoly_lt _) (TauCeti.degree_codewordToPoly_lt _))
  rw [← mod_X_pow_sub_one_eq_self hdeg]
  exact EuclideanDomain.mod_eq_zero.mpr hdiff

/-- A vector $c = (u, v) \in \mathbb{F}_2^{2n}$ belongs to $\mathrm{rs}(\mathbf{H}_Z)$ if and
only if there exists $H(X) \in \mathbb{F}_2[X]$ with $U(X) \equiv B(X) H(X)$ and
$V(X) \equiv A(X) H(X) \pmod{X^n - 1}$ (`L430–438`). -/
theorem mem_generatedBy_gbHZ_iff {n : ℕ} [NeZero n]
    (A B : Polynomial (ZMod 2)) (c : Fin n ⊕ Fin n → ZMod 2) :
    c ∈ (gbHZ n A B).generatedBy ↔
      ∃ H : Polynomial (ZMod 2),
        (X ^ n - 1 : (ZMod 2)[X]) ∣
          (TauCeti.codewordToPoly (c ∘ Sum.inl) - B * H) ∧
        (X ^ n - 1 : (ZMod 2)[X]) ∣
          (TauCeti.codewordToPoly (c ∘ Sum.inr) - A * H) := by
  rw [Matrix.mem_generatedBy_iff]
  have hm : (X ^ n - 1 : (ZMod 2)[X]).Monic := X_pow_sub_one_monic
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨TauCeti.codewordToPoly h, ?_, ?_⟩
    · have hl : ((h ᵥ* gbHZ n A B) ∘ Sum.inl) = circulantPoly n B *ᵥ h := by
        ext j
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [hl, codewordToPoly_circulantPoly_mulVec]
      exact dvd_mod_sub_self _ _
    · have hr : ((h ᵥ* gbHZ n A B) ∘ Sum.inr) = circulantPoly n A *ᵥ h := by
        ext j
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [hr, codewordToPoly_circulantPoly_mulVec]
      exact dvd_mod_sub_self _ _
  · rintro ⟨H, hdvdL, hdvdR⟩
    let h : Fin n → ZMod 2 := TauCeti.polyToCodeword n (H % (X ^ n - 1))
    refine ⟨h, ?_⟩
    have hH_mod : (X ^ n - 1 : (ZMod 2)[X]) ∣ (H - TauCeti.codewordToPoly h) := by
      have hdeg : (H % (X ^ n - 1)).degree < (n : WithBot ℕ) := by
        have hlt := Polynomial.degree_mod_lt H hm.ne_zero
        rwa [degree_X_pow_sub_one] at hlt
      rw [TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hdeg]
      exact dvd_self_sub_mod H (X ^ n - 1)
    ext x
    cases x with
    | inl j =>
      have hcL := congrFun (mem_generatedBy_gbHZ_coord B (c ∘ Sum.inl) h H hH_mod hdvdL) j
      simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using hcL.symm
    | inr j =>
      have hcR := congrFun (mem_generatedBy_gbHZ_coord A (c ∘ Sum.inr) h H hH_mod hdvdR) j
      simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using hcR.symm

theorem mem_zNormalizerCode_gbCSSCode_iff {n : ℕ} [NeZero n]
    (A B : Polynomial (ZMod 2)) (c : Fin n ⊕ Fin n → ZMod 2) :
    c ∈ (gbCSSCode n A B).zNormalizerCode ↔
      (X ^ n - 1 : (ZMod 2)[X]) ∣
        (A * TauCeti.codewordToPoly (c ∘ Sum.inl) +
          B * TauCeti.codewordToPoly (c ∘ Sum.inr)) := by
  rw [QuantumCoding.CSSCode.zNormalizerCode_def, gbCSSCode_hX, mem_checkedBy_gbHX_iff]

theorem mem_zStabilizerCode_gbCSSCode_iff {n : ℕ} [NeZero n]
    (A B : Polynomial (ZMod 2)) (c : Fin n ⊕ Fin n → ZMod 2) :
    c ∈ (gbCSSCode n A B).zStabilizerCode ↔
      ∃ H : Polynomial (ZMod 2),
        (X ^ n - 1 : (ZMod 2)[X]) ∣
          (TauCeti.codewordToPoly (c ∘ Sum.inl) - B * H) ∧
        (X ^ n - 1 : (ZMod 2)[X]) ∣
          (TauCeti.codewordToPoly (c ∘ Sum.inr) - A * H) := by
  rw [QuantumCoding.CSSCode.zStabilizerCode_def, gbCSSCode_hZ, mem_generatedBy_gbHZ_iff]

private def negFinEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun i := -i
  invFun i := -i
  left_inv i := neg_neg i
  right_inv i := neg_neg i

private def negSumCommEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin n ⊕ Fin n :=
  (Equiv.sumCongr (negFinEquiv n) (negFinEquiv n)).trans (Equiv.sumComm (Fin n) (Fin n))

private lemma gbHZ_eq_submatrix_gbHX (n : ℕ) (A B : Polynomial (ZMod 2)) :
    gbHZ n A B = (gbHX n A B).submatrix (negFinEquiv n) (negSumCommEquiv n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i
    exact Fin.elim0 i
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    ext i x
    cases x with
    | inl j =>
      have hsub : j - i = -i - -j := by abel
      simp [negFinEquiv, negSumCommEquiv, circulantPoly_eq_matrix_circulant, hsub]
    | inr j =>
      have hsub : j - i = -i - -j := by abel
      simp [negFinEquiv, negSumCommEquiv, circulantPoly_eq_matrix_circulant, hsub]

private lemma gbHX_eq_submatrix_gbHZ (n : ℕ) (A B : Polynomial (ZMod 2)) :
    gbHX n A B = (gbHZ n A B).submatrix (negFinEquiv n) (negSumCommEquiv n) := by
  rw [gbHZ_eq_submatrix_gbHX, Matrix.submatrix_submatrix]
  ext i j
  cases j <;> simp [negFinEquiv, negSumCommEquiv]

/-- Since $\mathbf{H}_Z$ and $\mathbf{H}_X$ are obtained from one another by row and column
permutations, $d_Z = d_X$ in `ℕ∞` (`L421`). -/
theorem gbCSSCode_xDistENat_eq_zDistENat (n : ℕ) (A B : Polynomial (ZMod 2)) :
    (gbCSSCode n A B).xDistENat = (gbCSSCode n A B).zDistENat := by
  have h_eq :
      cssCode ((gbHX n A B).submatrix (negFinEquiv n) (negSumCommEquiv n))
          ((gbHZ n A B).submatrix (negFinEquiv n) (negSumCommEquiv n)) =
        cssCode (gbHZ n A B) (gbHX n A B) := by
    rw [← gbHZ_eq_submatrix_gbHX, ← gbHX_eq_submatrix_gbHZ]
  rw [gbCSSCode_def, cssCode_xDistENat_eq_zDistENat_swap, ← h_eq]
  exact cssCode_submatrix_zDistENat (gbHX n A B) (gbHZ n A B)
    (negFinEquiv n) (negFinEquiv n) (negSumCommEquiv n)

/-- Since $\mathbf{H}_Z$ and $\mathbf{H}_X$ are obtained from one another by row and column
permutations, $d_Z = d_X$ (`L421`). -/
theorem gbCSSCode_xDist_eq_zDist (n : ℕ) (A B : Polynomial (ZMod 2)) :
    (gbCSSCode n A B).xDist = (gbCSSCode n A B).zDist := by
  rw [gbCSSCode_def, QuantumCoding.CSSCode.xDist_def, QuantumCoding.CSSCode.zDist_def,
    ← gbCSSCode_def, gbCSSCode_xDistENat_eq_zDistENat]

/-- The minimum distance of $GB(A(X), B(X), n)$ satisfies $d = d_X$ (`L421`). -/
theorem gbCSSCode_dist_eq_zDist (n : ℕ) (A B : Polynomial (ZMod 2)) :
    (gbCSSCode n A B).dist = (gbCSSCode n A B).zDist := by
  rw [gbCSSCode_def, cssCode_dist, ← gbCSSCode_def, gbCSSCode_xDist_eq_zDist, min_self]

/-- The minimum distance of $GB(A(X), B(X), n)$ satisfies $d = d_Z$ (`L421`). -/
theorem gbCSSCode_dist_eq_xDist (n : ℕ) (A B : Polynomial (ZMod 2)) :
    (gbCSSCode n A B).dist = (gbCSSCode n A B).xDist := by
  rw [gbCSSCode_dist_eq_zDist, gbCSSCode_xDist_eq_zDist]

/-- The CSS dimension of $GB(A(X), B(X), n)$ equals $2 \deg(\gcd(A(X), B(X), X^n - 1))$
(`L421`). -/
theorem gbCSSCode_logicalDim_eq_two_mul_natDegree_gcd {n : ℕ} [NeZero n]
    (A B : Polynomial (ZMod 2)) :
    (gbCSSCode n A B).logicalDim =
      2 * (EuclideanDomain.gcd (EuclideanDomain.gcd A B) (X ^ n - 1)).natDegree := by
  classical
  set G : Polynomial (ZMod 2) := EuclideanDomain.gcd (EuclideanDomain.gcd A B) (X ^ n - 1)
  have hm : (X ^ n - 1 : (ZMod 2)[X]).Monic := X_pow_sub_one_monic
  have hG_dvd_Xn : G ∣ X ^ n - 1 := EuclideanDomain.gcd_dvd_right _ _
  have hG_dvd_A : G ∣ A :=
    dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left A B)
  have hG_dvd_B : G ∣ B :=
    dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right A B)
  let ψ : (Fin n ⊕ Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    (gbHX n A B).mulVecLin
  have hker : LinearMap.ker ψ = (gbHX n A B).checkedBy := by
    ext c
    simp [ψ, Matrix.mem_checkedBy_iff]
  have hrange : LinearMap.range ψ = TauCeti.cyclicCodeOfGenPoly n G := by
    ext w
    rw [LinearMap.mem_range, TauCeti.mem_cyclicCodeOfGenPoly]
    constructor
    · rintro ⟨c, rfl⟩
      have hmod : TauCeti.codewordToPoly (gbHX n A B *ᵥ c) =
          (A * TauCeti.codewordToPoly (c ∘ Sum.inl) +
            B * TauCeti.codewordToPoly (c ∘ Sum.inr)) % (X ^ n - 1) := by
        rw [gbHX_mulVec, map_add, codewordToPoly_circulantPoly_mulVec,
          codewordToPoly_circulantPoly_mulVec, poly_add_mod_X_pow_sub_one]
      change G ∣ TauCeti.codewordToPoly (gbHX n A B *ᵥ c)
      rw [hmod]
      exact dvd_mod_of_dvd
        (dvd_add (dvd_mul_of_dvd_left hG_dvd_A _) (dvd_mul_of_dvd_left hG_dvd_B _))
        hG_dvd_Xn
    · intro hGw
      let D : Polynomial (ZMod 2) := EuclideanDomain.gcd A B
      have hbez1 : D = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B :=
        EuclideanDomain.gcd_eq_gcd_ab A B
      have hbez2 : G = D * EuclideanDomain.gcdA D (X ^ n - 1) +
          (X ^ n - 1) * EuclideanDomain.gcdB D (X ^ n - 1) :=
        EuclideanDomain.gcd_eq_gcd_ab D (X ^ n - 1)
      obtain ⟨Q, hQ⟩ := hGw
      let U : Polynomial (ZMod 2) :=
        EuclideanDomain.gcdA A B * EuclideanDomain.gcdA D (X ^ n - 1) * Q
      let V : Polynomial (ZMod 2) :=
        EuclideanDomain.gcdB A B * EuclideanDomain.gcdA D (X ^ n - 1) * Q
      let u : Fin n → ZMod 2 := TauCeti.polyToCodeword n (U % (X ^ n - 1))
      let v : Fin n → ZMod 2 := TauCeti.polyToCodeword n (V % (X ^ n - 1))
      refine ⟨Sum.elim u v, ?_⟩
      apply TauCeti.codewordToPoly_injective
      change TauCeti.codewordToPoly (gbHX n A B *ᵥ Sum.elim u v) = TauCeti.codewordToPoly w
      rw [gbHX_mulVec, map_add, codewordToPoly_circulantPoly_mulVec,
        codewordToPoly_circulantPoly_mulVec]
      have hmod_deg : ∀ P : Polynomial (ZMod 2),
          (P % (X ^ n - 1)).degree < (n : WithBot ℕ) := fun P ↦ by
        simpa [degree_X_pow_sub_one] using Polynomial.degree_mod_lt P hm.ne_zero
      rw [show Sum.elim u v ∘ Sum.inl = u from rfl, show Sum.elim u v ∘ Sum.inr = v from rfl,
        TauCeti.codewordToPoly_polyToCodeword_of_degree_lt (hmod_deg U),
        TauCeti.codewordToPoly_polyToCodeword_of_degree_lt (hmod_deg V),
        poly_mul_mod_add_mul_mod_X_pow_sub_one]
      have hAUV : A * U + B * V =
          TauCeti.codewordToPoly w -
            (X ^ n - 1) * (EuclideanDomain.gcdB D (X ^ n - 1) * Q) := by
        calc
          A * U + B * V =
              (A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B) *
                EuclideanDomain.gcdA D (X ^ n - 1) * Q := by
            simp only [U, V]; ring
          _ = D * EuclideanDomain.gcdA D (X ^ n - 1) * Q := by rw [← hbez1]
          _ = (G - (X ^ n - 1) * EuclideanDomain.gcdB D (X ^ n - 1)) * Q := by
            rw [hbez2]; ring
          _ = G * Q - (X ^ n - 1) * (EuclideanDomain.gcdB D (X ^ n - 1) * Q) := by ring
          _ = TauCeti.codewordToPoly w -
              (X ^ n - 1) * (EuclideanDomain.gcdB D (X ^ n - 1) * Q) := by rw [← hQ]
      rw [hAUV]
      have hmod_w :
          (TauCeti.codewordToPoly w -
            (X ^ n - 1) * (EuclideanDomain.gcdB D (X ^ n - 1) * Q)) % (X ^ n - 1) =
            (TauCeti.codewordToPoly w) % (X ^ n - 1) :=
        mod_eq_mod_iff_dvd_sub.mpr ⟨-(EuclideanDomain.gcdB D (X ^ n - 1) * Q), by ring⟩
      rw [hmod_w, mod_X_pow_sub_one_eq_self (TauCeti.degree_codewordToPoly_lt _)]
  have hrk : (gbHX n A B).rank = n - G.natDegree := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hker, hrange, TauCeti.finrank_cyclicCodeOfGenPoly hG_dvd_Xn,
      Matrix.finrank_checkedBy] at h1
    simp only [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin] at h1
    have hdeg_le : G.natDegree ≤ n := TauCeti.natDegree_le_of_dvd_X_pow_sub_one hG_dvd_Xn
    have hn : 0 < n := NeZero.pos n
    omega
  have hrkZ : (gbHZ n A B).rank = (gbHX n A B).rank := by
    rw [gbHZ_eq_submatrix_gbHX]
    exact rank_submatrix_equiv (gbHX n A B) (negFinEquiv n) (negSumCommEquiv n)
  rw [gbCSSCode_def, cssCode_logicalDim, hrkZ, hrk]
  simp only [Fintype.card_sum, Fintype.card_fin]
  have hdeg_le : G.natDegree ≤ n := TauCeti.natDegree_le_of_dvd_X_pow_sub_one hG_dvd_Xn
  omega

end GBCodes

/-! ### 3. Equivalence of Generalized Bicycle Codes (`prop:equivalent_GB_codes`) -/

section GBEquivalence

private def subFinEquiv (n : ℕ) [NeZero n] (m : ℕ) : Fin n ≃ Fin n where
  toFun x := x - finOfNat n m
  invFun x := x + finOfNat n m
  left_inv x := sub_add_cancel x (finOfNat n m)
  right_inv x := add_sub_cancel_right x (finOfNat n m)

private lemma dvd_X_pow_mul_sub_one (n m : ℕ) :
    (X ^ n - 1 : (ZMod 2)[X]) ∣ (X ^ (n * m) - 1) := by
  rw [pow_mul]
  simpa using sub_dvd_pow_sub_pow (X ^ n : (ZMod 2)[X]) 1 m

private lemma subFinEquiv_comp_mulVec {n : ℕ} [NeZero n] (m : ℕ) (u : Fin n → ZMod 2) :
    u ∘ subFinEquiv n m = (circulantShift n ^ m) *ᵥ u := by
  ext x
  simp only [Function.comp_apply, subFinEquiv, Equiv.coe_fn_mk, Matrix.mulVec, dotProduct,
    circulantShift_pow_apply]
  rw [Finset.sum_eq_single (x - finOfNat n m)]
  · simp
  · intro y _ hy
    have hne : x - y ≠ finOfNat n m := fun h ↦ hy (by
      calc y = x - (x - y) := by abel
        _ = x - finOfNat n m := by rw [h])
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

private lemma dvd_codewordToPoly_subFinEquiv_sub {n : ℕ} [NeZero n]
    (m : ℕ) (u : Fin n → ZMod 2) :
    (X ^ n - 1 : (ZMod 2)[X]) ∣
      (TauCeti.codewordToPoly (u ∘ subFinEquiv n m) - X ^ m * TauCeti.codewordToPoly u) := by
  rw [subFinEquiv_comp_mulVec, ← circulantPoly_X, ← circulantPoly_pow,
    codewordToPoly_circulantPoly_mulVec]
  exact dvd_mod_sub_self _ _

private lemma dvd_cancel_X_pow {n : ℕ} [NeZero n] (m : ℕ) {P : Polynomial (ZMod 2)}
    (hdvd : (X ^ n - 1 : (ZMod 2)[X]) ∣ (X ^ m * P)) :
    (X ^ n - 1 : (ZMod 2)[X]) ∣ P := by
  have hn1 : 1 ≤ n := NeZero.pos n
  have hnm : (n - 1) * m + m = n * m := by
    calc (n - 1) * m + m = (n - 1 + 1) * m := by ring
      _ = n * m := by rw [Nat.sub_add_cancel hn1]
  have hmul := dvd_mul_of_dvd_right hdvd (X ^ ((n - 1) * m))
  have h1 : X ^ ((n - 1) * m) * (X ^ m * P) = P + (X ^ (n * m) - 1) * P := by
    calc X ^ ((n - 1) * m) * (X ^ m * P) = (X ^ ((n - 1) * m) * X ^ m) * P := by ring
      _ = X ^ ((n - 1) * m + m) * P := by rw [← pow_add]
      _ = X ^ (n * m) * P := by rw [hnm]
      _ = P + (X ^ (n * m) - 1) * P := by ring
  rw [h1] at hmul
  simpa using dvd_sub hmul (dvd_mul_of_dvd_left (dvd_X_pow_mul_sub_one n m) P)

private lemma dvd_cancel_shift_aux {n : ℕ} [NeZero n] (k m : ℕ)
    {U V A H : Polynomial (ZMod 2)}
    (h : (X ^ n - 1 : (ZMod 2)[X]) ∣ (V - A * H))
    (hs : (X ^ n - 1 : (ZMod 2)[X]) ∣ (V - X ^ k * U)) :
    (X ^ n - 1 : (ZMod 2)[X]) ∣ (U - A * X ^ m * (X ^ ((n - 1) * (k + m)) * H)) := by
  have hn1 : 1 ≤ n := NeZero.pos n
  have hnm : (n - 1) * (k + m) + (k + m) = n * (k + m) := by
    calc (n - 1) * (k + m) + (k + m) = (n - 1 + 1) * (k + m) := by ring
      _ = n * (k + m) := by rw [Nat.sub_add_cancel hn1]
  apply dvd_cancel_X_pow k
  have h1 := dvd_sub h hs
  have hpow : (X ^ n - 1 : (ZMod 2)[X]) ∣ (A * H * (X ^ (n * (k + m)) - 1)) :=
    dvd_mul_of_dvd_right (dvd_X_pow_mul_sub_one n (k + m)) (A * H)
  have h2 := dvd_sub h1 hpow
  have halg : V - A * H - (V - X ^ k * U) - A * H * (X ^ (n * (k + m)) - 1) =
      X ^ k * (U - A * X ^ m * (X ^ ((n - 1) * (k + m)) * H)) := by
    rw [← hnm, pow_add, pow_add]
    ring
  rwa [halg] at h2

private lemma dvd_shift_add_aux {n : ℕ} (k m : ℕ) {U V B H : Polynomial (ZMod 2)}
    (hs : (X ^ n - 1 : (ZMod 2)[X]) ∣ (V - X ^ k * U))
    (hl : (X ^ n - 1 : (ZMod 2)[X]) ∣ (U - B * X ^ m * H)) :
    (X ^ n - 1 : (ZMod 2)[X]) ∣ (V - B * (X ^ (k + m) * H)) := by
  have h2 := dvd_add hs (dvd_mul_of_dvd_right hl (X ^ k))
  have halg : V - X ^ k * U + X ^ k * (U - B * X ^ m * H) = V - B * (X ^ (k + m) * H) := by
    rw [pow_add]; ring
  rwa [halg] at h2

/-- Full parameter invariance of $GB(A(X), B(X), n)$ under monomial multiplication
$(A(X), B(X)) \mapsto (A(X) X^i, B(X) X^j)$ (`prop:equivalent_GB_codes`, Part 2,
`L460–486`). -/
theorem prop_equivalent_GB_codes_shift_params {n : ℕ} [NeZero n]
    (A B : Polynomial (ZMod 2)) (i j : ℕ) :
    (gbCSSCode n (A * X ^ i) (B * X ^ j)).logicalDim = (gbCSSCode n A B).logicalDim ∧
    (gbCSSCode n (A * X ^ i) (B * X ^ j)).xDist = (gbCSSCode n A B).xDist ∧
    (gbCSSCode n (A * X ^ i) (B * X ^ j)).zDist = (gbCSSCode n A B).zDist ∧
    (gbCSSCode n (A * X ^ i) (B * X ^ j)).dist = (gbCSSCode n A B).dist := by
  let eCX : Fin n ⊕ Fin n ≃ Fin n ⊕ Fin n :=
    Equiv.sumCongr (subFinEquiv n i).symm (subFinEquiv n j).symm
  let eCZ : Fin n ⊕ Fin n ≃ Fin n ⊕ Fin n :=
    Equiv.sumCongr (subFinEquiv n j) (subFinEquiv n i)
  have hcirc_pow : ∀ (P : Polynomial (ZMod 2)) (m : ℕ) (r c : Fin n),
      circulantPoly n (P * X ^ m) r c = circulantPoly n P r (c + finOfNat n m) := by
    intro P m r c
    rw [circulantPoly_mul, circulantPoly_pow, circulantPoly_X, Matrix.mul_apply]
    rw [Finset.sum_eq_single (c + finOfNat n m)]
    · simp [circulantShift_pow_apply, add_sub_cancel_left]
    · intro x _ hx
      have hne : x - c ≠ finOfNat n m := fun h ↦ hx (by
        calc x = (x - c) + c := by abel
          _ = finOfNat n m + c := by rw [h]
          _ = c + finOfNat n m := by abel)
      simp [circulantShift_pow_apply, hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  have hHX : gbHX n (A * X ^ i) (B * X ^ j) =
      (gbHX n A B).submatrix (Equiv.refl (Fin n)) eCX := by
    ext r x; cases x <;> simp [eCX, subFinEquiv, hcirc_pow]
  have hHZ : gbHZ n (A * X ^ i) (B * X ^ j) =
      (gbHZ n A B).submatrix (Equiv.refl (Fin n)) eCZ := by
    ext r x
    cases x <;> simp only [gbHZ_apply_inl, gbHZ_apply_inr, hcirc_pow, Matrix.submatrix_apply,
      Equiv.refl_apply, eCZ, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, subFinEquiv,
      Equiv.coe_fn_mk, circulantPoly_eq_matrix_circulant, Matrix.circulant_apply] <;> abel_nf
  have hdim : (gbCSSCode n (A * X ^ i) (B * X ^ j)).logicalDim =
      (gbCSSCode n A B).logicalDim := by
    rw [gbCSSCode_def, gbCSSCode_def, cssCode_logicalDim, cssCode_logicalDim, hHX, hHZ,
      rank_submatrix_equiv, rank_submatrix_equiv]
  have hrs_iff : ∀ c : Fin n ⊕ Fin n → ZMod 2,
      c ∈ (gbHZ n (A * X ^ i) (B * X ^ j)).generatedBy ↔
        c ∘ eCX.symm ∈ (gbHZ n A B).generatedBy := by
    intro c
    have hsL : (X ^ n - 1 : (ZMod 2)[X]) ∣
        (TauCeti.codewordToPoly ((c ∘ eCX.symm) ∘ Sum.inl) -
          X ^ i * TauCeti.codewordToPoly (c ∘ Sum.inl)) :=
      dvd_codewordToPoly_subFinEquiv_sub i (c ∘ Sum.inl)
    have hsR : (X ^ n - 1 : (ZMod 2)[X]) ∣
        (TauCeti.codewordToPoly ((c ∘ eCX.symm) ∘ Sum.inr) -
          X ^ j * TauCeti.codewordToPoly (c ∘ Sum.inr)) :=
      dvd_codewordToPoly_subFinEquiv_sub j (c ∘ Sum.inr)
    rw [mem_generatedBy_gbHZ_iff, mem_generatedBy_gbHZ_iff]
    constructor
    · rintro ⟨H, hL, hR⟩
      refine ⟨X ^ (i + j) * H, dvd_shift_add_aux i j hsL hL, ?_⟩
      simpa only [add_comm j i] using dvd_shift_add_aux j i hsR hR
    · rintro ⟨H, hL, hR⟩
      refine ⟨X ^ ((n - 1) * (i + j)) * H, dvd_cancel_shift_aux i j hL hsL, ?_⟩
      simpa only [add_comm j i] using dvd_cancel_shift_aux j i hR hsR
  have hker_iff : ∀ c : Fin n ⊕ Fin n → ZMod 2,
      c ∈ (gbHX n (A * X ^ i) (B * X ^ j)).checkedBy ↔
        c ∘ eCX.symm ∈ (gbHX n A B).checkedBy := fun c ↦ by
    rw [hHX, checkedBy_submatrix_iff]
  have hzENat : (gbCSSCode n (A * X ^ i) (B * X ^ j)).zDistENat =
      (gbCSSCode n A B).zDistENat := by
    refine eq_of_forall_le_iff fun d ↦ ?_
    rw [QuantumCoding.CSSCode.le_zDistENat_iff, QuantumCoding.CSSCode.le_zDistENat_iff]
    simp only [QuantumCoding.CSSCode.zNormalizerCode_def,
      QuantumCoding.CSSCode.zStabilizerCode_def, gbCSSCode_hX, gbCSSCode_hZ]
    constructor
    · intro h v hv1 hv2
      have hv1' : v ∘ eCX ∈ (gbHX n (A * X ^ i) (B * X ^ j)).checkedBy := by
        rw [hker_iff]; simpa [Function.comp_def] using hv1
      have hv2' : v ∘ eCX ∉ (gbHZ n (A * X ^ i) (B * X ^ j)).generatedBy := by
        rw [hrs_iff]; simpa [Function.comp_def] using hv2
      simpa [Equiv.hammingNorm_comp] using h (v ∘ eCX) hv1' hv2'
    · intro h v hv1 hv2
      rw [hker_iff] at hv1
      rw [hrs_iff] at hv2
      simpa [Equiv.hammingNorm_comp] using h (v ∘ eCX.symm) hv1 hv2
  have hzDist : (gbCSSCode n (A * X ^ i) (B * X ^ j)).zDist = (gbCSSCode n A B).zDist := by
    rw [QuantumCoding.CSSCode.zDist_def, QuantumCoding.CSSCode.zDist_def, hzENat]
  have hxDist : (gbCSSCode n (A * X ^ i) (B * X ^ j)).xDist = (gbCSSCode n A B).xDist := by
    rw [gbCSSCode_xDist_eq_zDist, gbCSSCode_xDist_eq_zDist, hzDist]
  have hdist : (gbCSSCode n (A * X ^ i) (B * X ^ j)).dist = (gbCSSCode n A B).dist := by
    rw [gbCSSCode_dist_eq_zDist, gbCSSCode_dist_eq_zDist, hzDist]
  exact ⟨hdim, hxDist, hzDist, hdist⟩

/-- Monomial multiplication $(A(X), B(X)) \mapsto (A(X) X^i, B(X) X^j)$ preserves both the
dimension $k$ and the minimum distance $d$ of $GB(A(X), B(X), n)$ (`prop:equivalent_GB_codes`,
Part 2, `L460–486`). -/
theorem prop_equivalent_GB_codes_shift {n : ℕ} [NeZero n]
    (A B : Polynomial (ZMod 2)) (i j : ℕ) :
    (gbCSSCode n (A * X ^ i) (B * X ^ j)).logicalDim = (gbCSSCode n A B).logicalDim ∧
    (gbCSSCode n (A * X ^ i) (B * X ^ j)).dist = (gbCSSCode n A B).dist :=
  have h := prop_equivalent_GB_codes_shift_params A B i j
  ⟨h.1, h.2.2.2⟩

/-- Explicit $\bmod\ (X^n - 1)$ form of `prop:equivalent_GB_codes`, Part 2 (`L460–462`):
$GB(A(X) X^i \bmod (X^n - 1), B(X) X^j \bmod (X^n - 1), n)$ and $GB(A(X), B(X), n)$ have the
same parameters $(k, d_Z, d_X, d)$. -/
theorem prop_equivalent_GB_codes_shift_mod {n : ℕ} [NeZero n]
    (A B : Polynomial (ZMod 2)) (i j : ℕ) :
    (gbCSSCode n ((A * X ^ i) % (X ^ n - 1)) ((B * X ^ j) % (X ^ n - 1))).logicalDim =
      (gbCSSCode n A B).logicalDim ∧
    (gbCSSCode n ((A * X ^ i) % (X ^ n - 1)) ((B * X ^ j) % (X ^ n - 1))).xDist =
      (gbCSSCode n A B).xDist ∧
    (gbCSSCode n ((A * X ^ i) % (X ^ n - 1)) ((B * X ^ j) % (X ^ n - 1))).zDist =
      (gbCSSCode n A B).zDist ∧
    (gbCSSCode n ((A * X ^ i) % (X ^ n - 1)) ((B * X ^ j) % (X ^ n - 1))).dist =
      (gbCSSCode n A B).dist := by
  rw [gbCSSCode_mod]
  exact prop_equivalent_GB_codes_shift_params A B i j

private def mulUnitFinEquiv (n : ℕ) [NeZero n] (k : ℕ) (hk : Nat.Coprime k n) :
    Fin n ≃ Fin n where
  toFun i :=
    (ZMod.finEquiv n).symm
      ((MulAction.toPerm (ZMod.unitOfCoprime k hk)).symm (ZMod.finEquiv n i))
  invFun i :=
    (ZMod.finEquiv n).symm
      ((MulAction.toPerm (ZMod.unitOfCoprime k hk)) (ZMod.finEquiv n i))
  left_inv i := by
    simp only [(ZMod.finEquiv n).apply_symm_apply, Equiv.apply_symm_apply,
      (ZMod.finEquiv n).symm_apply_apply]
  right_inv i := by
    simp only [(ZMod.finEquiv n).apply_symm_apply, Equiv.symm_apply_apply,
      (ZMod.finEquiv n).symm_apply_apply]

private lemma finEquiv_mulUnitFinEquiv {n : ℕ} [NeZero n] (k : ℕ) (hk : Nat.Coprime k n)
    (i : Fin n) :
    (ZMod.unitOfCoprime k hk : ZMod n) * ZMod.finEquiv n (mulUnitFinEquiv n k hk i) =
      ZMod.finEquiv n i := by
  simp only [mulUnitFinEquiv, Equiv.coe_fn_mk, (ZMod.finEquiv n).apply_symm_apply,
    MulAction.toPerm_symm_apply, Units.smul_def, smul_eq_mul, Units.mul_inv_cancel_left]

/-- Full parameter invariance of $GB(A(X), B(X), n)$ under Frobenius-like substitution
$X \mapsto X^k$ for $\gcd(k, n) = 1$ (`prop:equivalent_GB_codes`, Part 1, `L453–454`). -/
theorem prop_equivalent_GB_codes_frobenius_params {n : ℕ} [NeZero n]
    (A B : Polynomial (ZMod 2)) (k : ℕ) (hk : Nat.Coprime k n) :
    (gbCSSCode n (A.comp (X ^ k)) (B.comp (X ^ k))).logicalDim =
      (gbCSSCode n A B).logicalDim ∧
    (gbCSSCode n (A.comp (X ^ k)) (B.comp (X ^ k))).xDist = (gbCSSCode n A B).xDist ∧
    (gbCSSCode n (A.comp (X ^ k)) (B.comp (X ^ k))).zDist = (gbCSSCode n A B).zDist ∧
    (gbCSSCode n (A.comp (X ^ k)) (B.comp (X ^ k))).dist = (gbCSSCode n A B).dist := by
  let e : Fin n ≃ Fin n := mulUnitFinEquiv n k hk
  let eC : Fin n ⊕ Fin n ≃ Fin n ⊕ Fin n := Equiv.sumCongr e e
  have hcomp_circ : ∀ (P : Polynomial (ZMod 2)) (r c : Fin n),
      circulantPoly n (P.comp (X ^ k)) r c = circulantPoly n P (e r) (e c) := by
    intro P r c
    induction P using Polynomial.induction_on' with
    | add P Q ihP ihQ =>
      rw [Polynomial.add_comp, circulantPoly_add, circulantPoly_add]
      simp [ihP, ihQ]
    | monomial m a =>
      have hlhs : circulantPoly n ((Polynomial.monomial m a).comp (X ^ k)) =
          a • (circulantShift n ^ (k * m)) := by
        rw [Polynomial.monomial_comp, ← pow_mul,
          circulantPoly_def, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      have hrhs : circulantPoly n (Polynomial.monomial m a) =
          a • (circulantShift n ^ m) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, circulantPoly_def, map_mul, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul]
      rw [hlhs, hrhs, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        circulantShift_pow_apply, circulantShift_pow_apply]
      congr 2
      have heq_z : ZMod.finEquiv n (r - c) =
          (ZMod.unitOfCoprime k hk : ZMod n) * ZMod.finEquiv n (e r - e c) := by
        rw [map_sub, map_sub, mul_sub]
        dsimp only [e]
        rw [finEquiv_mulUnitFinEquiv, finEquiv_mulUnitFinEquiv]
      rw [eq_iff_iff]
      constructor
      · intro h
        have hz := congrArg (ZMod.finEquiv n) h
        simp only [finEquiv_finOfNat, Nat.cast_mul, ← ZMod.coe_unitOfCoprime k hk] at hz
        rw [heq_z] at hz
        have hcancel := (Units.mul_right_inj (ZMod.unitOfCoprime k hk)).mp hz
        apply (ZMod.finEquiv n).injective
        simpa using hcancel
      · intro h
        have hz := congrArg (ZMod.finEquiv n) h
        simp only [finEquiv_finOfNat] at hz
        apply (ZMod.finEquiv n).injective
        simp only [heq_z, hz, finEquiv_finOfNat, Nat.cast_mul, ← ZMod.coe_unitOfCoprime k hk]
  have hHX : gbHX n (A.comp (X ^ k)) (B.comp (X ^ k)) = (gbHX n A B).submatrix e eC := by
    ext r x; cases x <;> simp [eC, hcomp_circ]
  have hHZ : gbHZ n (A.comp (X ^ k)) (B.comp (X ^ k)) = (gbHZ n A B).submatrix e eC := by
    ext r x; cases x <;> simp [eC, hcomp_circ]
  rw [gbCSSCode_def, gbCSSCode_def, hHX, hHZ]
  exact (cssCode_submatrix_perm_params (gbHX n A B) (gbHZ n A B) e e eC).2

/-- Frobenius-like substitution $X \mapsto X^k$ for $\gcd(k, n) = 1$ preserves both the dimension
$k$ and the minimum distance $d$ of $GB(A(X), B(X), n)$ (`prop:equivalent_GB_codes`, Part 1,
`L453–458`). -/
theorem prop_equivalent_GB_codes_frobenius {n : ℕ} [NeZero n]
    (A B : Polynomial (ZMod 2)) (k : ℕ) (hk : Nat.Coprime k n) :
    (gbCSSCode n (A.comp (X ^ k)) (B.comp (X ^ k))).logicalDim =
      (gbCSSCode n A B).logicalDim ∧
    (gbCSSCode n (A.comp (X ^ k)) (B.comp (X ^ k))).dist = (gbCSSCode n A B).dist :=
  have h := prop_equivalent_GB_codes_frobenius_params A B k hk
  ⟨h.1, h.2.2.2⟩

/-- Explicit $\bmod\ (X^n - 1)$ form of `prop:equivalent_GB_codes`, Part 1 (`L453–454`):
$GB(A(X^k) \bmod (X^n - 1), B(X^k) \bmod (X^n - 1), n)$ and $GB(A(X), B(X), n)$ have the
same parameters $(k, d_Z, d_X, d)$ whenever $\gcd(k, n) = 1$. -/
theorem prop_equivalent_GB_codes_frobenius_mod {n : ℕ} [NeZero n]
    (A B : Polynomial (ZMod 2)) (k : ℕ) (hk : Nat.Coprime k n) :
    (gbCSSCode n ((A.comp (X ^ k)) % (X ^ n - 1))
        ((B.comp (X ^ k)) % (X ^ n - 1))).logicalDim =
      (gbCSSCode n A B).logicalDim ∧
    (gbCSSCode n ((A.comp (X ^ k)) % (X ^ n - 1))
        ((B.comp (X ^ k)) % (X ^ n - 1))).xDist =
      (gbCSSCode n A B).xDist ∧
    (gbCSSCode n ((A.comp (X ^ k)) % (X ^ n - 1))
        ((B.comp (X ^ k)) % (X ^ n - 1))).zDist =
      (gbCSSCode n A B).zDist ∧
    (gbCSSCode n ((A.comp (X ^ k)) % (X ^ n - 1))
        ((B.comp (X ^ k)) % (X ^ n - 1))).dist =
      (gbCSSCode n A B).dist := by
  rw [gbCSSCode_mod]
  exact prop_equivalent_GB_codes_frobenius_params A B k hk

/-- Two-term specialization of `prop:equivalent_GB_codes`, Part 1 (`L454–458`): for
$\gcd(r, n) = 1$, $GB(1 + X^r, 1 + X^s, n)$ and $GB(1 + X, 1 + X^\alpha, n)$ have identical
parameters $(k, d_Z, d_X, d)$, where $\alpha = s t \bmod n$ and $t = (r \bmod n)^{-1}$. -/
theorem prop_equivalent_GB_codes_frobenius_twoTerm_params {n : ℕ} [NeZero n]
    (r s : ℕ) (hr : Nat.Coprime r n) :
    (gbCSSCode n (1 + X ^ r) (1 + X ^ s)).logicalDim =
      (gbCSSCode n (1 + X) (1 + X ^ ((s * ((r : ZMod n)⁻¹).val) % n))).logicalDim ∧
    (gbCSSCode n (1 + X ^ r) (1 + X ^ s)).xDist =
      (gbCSSCode n (1 + X) (1 + X ^ ((s * ((r : ZMod n)⁻¹).val) % n))).xDist ∧
    (gbCSSCode n (1 + X ^ r) (1 + X ^ s)).zDist =
      (gbCSSCode n (1 + X) (1 + X ^ ((s * ((r : ZMod n)⁻¹).val) % n))).zDist ∧
    (gbCSSCode n (1 + X ^ r) (1 + X ^ s)).dist =
      (gbCSSCode n (1 + X) (1 + X ^ ((s * ((r : ZMod n)⁻¹).val) % n))).dist := by
  set t : ℕ := ((r : ZMod n)⁻¹).val
  set α : ℕ := (s * t) % n
  have hmod : (r * α) % n = s % n := by
    have hz : ((r * α : ℕ) : ZMod n) = (s : ZMod n) := by
      have hgcd : (r : ZMod n).val.gcd n = 1 := by
        apply Nat.dvd_antisymm _ (Nat.one_dvd _)
        rw [← hr]
        apply Nat.dvd_gcd
        · have h1 : (r : ZMod n).val.gcd n ∣ r % n := by
            rw [← ZMod.val_natCast n r]
            exact Nat.gcd_dvd_left _ _
          have h2 : (r : ZMod n).val.gcd n ∣ n := Nat.gcd_dvd_right _ _
          conv_rhs => rw [← Nat.div_add_mod r n]
          exact dvd_add (dvd_mul_of_dvd_left h2 _) h1
        · exact Nat.gcd_dvd_right _ _
      have hrt : (r : ZMod n) * (t : ZMod n) = 1 := by
        rw [ZMod.natCast_zmod_val, ZMod.mul_inv_eq_gcd, hgcd, Nat.cast_one]
      calc
        ((r * α : ℕ) : ZMod n) = (r : ZMod n) * (α : ZMod n) := Nat.cast_mul r α
        _ = (r : ZMod n) * ((s : ZMod n) * (t : ZMod n)) := by
          simp only [α, ZMod.natCast_mod, Nat.cast_mul]
        _ = (s : ZMod n) * ((r : ZMod n) * (t : ZMod n)) := by ring
        _ = (s : ZMod n) := by rw [hrt, mul_one]
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_natCast, ZMod.val_natCast] at hval
    exact hval
  have hcircB : circulantPoly n (1 + X ^ (r * α)) = circulantPoly n (1 + X ^ s) := by
    rw [circulantPoly_add, circulantPoly_one, circulantPoly_pow, circulantPoly_X,
      circulantShift_pow_eq_mod n (r * α), hmod, ← circulantShift_pow_eq_mod n s,
      circulantPoly_add, circulantPoly_one, circulantPoly_pow, circulantPoly_X]
  have hcompA : (1 + X : (ZMod 2)[X]).comp (X ^ r) = 1 + X ^ r := by
    rw [Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp]
  have hcompB : (1 + X ^ α : (ZMod 2)[X]).comp (X ^ r) = 1 + X ^ (r * α) := by
    rw [Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_pow_comp, ← pow_mul]
  have hcode : gbCSSCode n ((1 + X).comp (X ^ r)) ((1 + X ^ α).comp (X ^ r)) =
      gbCSSCode n (1 + X ^ r) (1 + X ^ s) := by
    rw [hcompA, hcompB, gbCSSCode_def, gbCSSCode_def,
      gbHX_def, gbHX_def, gbHZ_def, gbHZ_def, hcircB]
  rw [← hcode]
  exact prop_equivalent_GB_codes_frobenius_params (1 + X) (1 + X ^ α) r hr

/-- Distance specialization in `prop:equivalent_GB_codes`, Part 1 (`L454–458`): for $n > 0$
and $\gcd(r, n) = 1$, $d(GB(1 + X^r, 1 + X^s, n)) = d(GB(1 + X, 1 + X^\alpha, n))$ where
$\alpha = s t \bmod n$ with $t = (r \bmod n)^{-1}$. -/
theorem prop_equivalent_GB_codes_frobenius_twoTerm {n : ℕ} [NeZero n]
    (r s : ℕ) (hr : Nat.Coprime r n) :
    (gbCSSCode n (1 + X ^ r) (1 + X ^ s)).dist =
      (gbCSSCode n (1 + X) (1 + X ^ ((s * ((r : ZMod n)⁻¹).val) % n))).dist :=
  (prop_equivalent_GB_codes_frobenius_twoTerm_params r s hr).2.2.2

end GBEquivalence

/-! ### 4. Cayley Multigraph and Torus Lattice Realization of `(2,2)`-GB Codes -/

section GBCayleyAndLattice

/-- Equivalence between `Fin n` and `ZMod n` for `n ≥ 1`. -/
def finEquivZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n :=
  (ZMod.finEquiv n).toEquiv

lemma finEquivZMod_def (n : ℕ) [NeZero n] :
    finEquivZMod n = (ZMod.finEquiv n).toEquiv := by
  simp only [finEquivZMod]

lemma finEquivZMod_apply (n : ℕ) [NeZero n] (i : Fin n) :
    finEquivZMod n i = ZMod.finEquiv n i := by
  simp only [finEquivZMod_def, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]

/-- For $n \ge 1$ and $a, b \in \mathbb{N}$, the check matrices $\mathbf{H}_X, \mathbf{H}_Z$ of
$GB(1 + X^a, 1 + X^b, n)$ are `.submatrix` reindexings of `cayleyHX (ZMod n) a b` and
`cayleyHZ (ZMod n) a b` (`L493–501`). -/
theorem gbTwoTerm_eq_cayley_submatrix (n : ℕ) [NeZero n] (a b : ℕ) :
    gbHX n (1 + X ^ a) (1 + X ^ b) =
      (cayleyHX (ZMod n) (a : ZMod n) (b : ZMod n)).submatrix
        (finEquivZMod n) (Equiv.sumCongr (finEquivZMod n) (finEquivZMod n)) ∧
    gbHZ n (1 + X ^ a) (1 + X ^ b) =
      (cayleyHZ (ZMod n) (a : ZMod n) (b : ZMod n)).submatrix
        (finEquivZMod n) (Equiv.sumCongr (finEquivZMod n) (finEquivZMod n)) := by
  have hentry : ∀ (m : ℕ) (i j : Fin n),
      circulantPoly n (1 + X ^ m) i j =
        (if finEquivZMod n i = finEquivZMod n j then (1 : ZMod 2) else 0) +
          (if finEquivZMod n i = finEquivZMod n j + (m : ZMod n) then 1 else 0) := by
    intro m i j
    rw [circulantPoly_add, circulantPoly_one, circulantPoly_pow, circulantPoly_X,
      Matrix.add_apply, Matrix.one_apply, circulantShift_pow_apply]
    have h1 : i = j ↔ finEquivZMod n i = finEquivZMod n j :=
      (finEquivZMod n).injective.eq_iff.symm
    have h2 : i - j = finOfNat n m ↔ finEquivZMod n i = finEquivZMod n j + (m : ZMod n) := by
      constructor
      · intro h
        have hz := congrArg (ZMod.finEquiv n) h
        simp only [map_sub, finEquiv_finOfNat] at hz
        change finEquivZMod n i - finEquivZMod n j = (m : ZMod n) at hz
        rw [add_comm]
        exact sub_eq_iff_eq_add.mp hz
      · intro h
        apply (ZMod.finEquiv n).injective
        simp only [map_sub, finEquiv_finOfNat]
        rw [add_comm] at h
        exact sub_eq_iff_eq_add.mpr h
    have ht1 : (if i = j then (1 : ZMod 2) else 0) =
        if finEquivZMod n i = finEquivZMod n j then 1 else 0 := by
      simp only [h1]
    have ht2 : (if i - j = finOfNat n m then (1 : ZMod 2) else 0) =
        if finEquivZMod n i = finEquivZMod n j + (m : ZMod n) then 1 else 0 := by
      simp only [h2]
    rw [ht1, ht2]
  refine ⟨?_, ?_⟩
  · ext i x; cases x <;> simp [hentry]
  · ext i x; cases x <;> simp [hentry]

/-- All CSS parameters of $GB(1 + X^a, 1 + X^b, n)$ equal those of the Cayley multigraph CSS
code $CSS(\mathbb{Z}/n\mathbb{Z}, \bar{a}, \bar{b})$ (`L501`). -/
theorem gbTwoTerm_params_eq_cayley (n : ℕ) [NeZero n] (a b : ℕ) :
    (gbCSSCode n (1 + X ^ a) (1 + X ^ b)).logicalDim =
      (cayleyCSSCode (ZMod n) (a : ZMod n) (b : ZMod n)).logicalDim ∧
    (gbCSSCode n (1 + X ^ a) (1 + X ^ b)).xDist =
      (cayleyCSSCode (ZMod n) (a : ZMod n) (b : ZMod n)).xDist ∧
    (gbCSSCode n (1 + X ^ a) (1 + X ^ b)).zDist =
      (cayleyCSSCode (ZMod n) (a : ZMod n) (b : ZMod n)).zDist ∧
    (gbCSSCode n (1 + X ^ a) (1 + X ^ b)).dist =
      (cayleyCSSCode (ZMod n) (a : ZMod n) (b : ZMod n)).dist := by
  rcases gbTwoTerm_eq_cayley_submatrix n a b with ⟨hX, hZ⟩
  rw [gbCSSCode_def, cayleyCSSCode_def, hX, hZ]
  exact (cssCode_submatrix_perm_params _ _ _ _ _).2

/-- The CSS logical dimension of $GB(1 + X^a, 1 + X^b, n)$ equals that of the Cayley multigraph
CSS code $CSS(\mathbb{Z}/n\mathbb{Z}, \bar{a}, \bar{b})$ (`L501`). -/
theorem gbTwoTerm_logicalDim_eq_cayley (n : ℕ) [NeZero n] (a b : ℕ) :
    (gbCSSCode n (1 + X ^ a) (1 + X ^ b)).logicalDim =
      (cayleyCSSCode (ZMod n) (a : ZMod n) (b : ZMod n)).logicalDim :=
  (gbTwoTerm_params_eq_cayley n a b).1

/-- The $X$-distance of $GB(1 + X^a, 1 + X^b, n)$ equals that of the Cayley multigraph CSS code
$CSS(\mathbb{Z}/n\mathbb{Z}, \bar{a}, \bar{b})$ (`L501`). -/
theorem gbTwoTerm_xDist_eq_cayley (n : ℕ) [NeZero n] (a b : ℕ) :
    (gbCSSCode n (1 + X ^ a) (1 + X ^ b)).xDist =
      (cayleyCSSCode (ZMod n) (a : ZMod n) (b : ZMod n)).xDist :=
  (gbTwoTerm_params_eq_cayley n a b).2.1

/-- The $Z$-distance of $GB(1 + X^a, 1 + X^b, n)$ equals that of the Cayley multigraph CSS code
$CSS(\mathbb{Z}/n\mathbb{Z}, \bar{a}, \bar{b})$ (`L501`). -/
theorem gbTwoTerm_zDist_eq_cayley (n : ℕ) [NeZero n] (a b : ℕ) :
    (gbCSSCode n (1 + X ^ a) (1 + X ^ b)).zDist =
      (cayleyCSSCode (ZMod n) (a : ZMod n) (b : ZMod n)).zDist :=
  (gbTwoTerm_params_eq_cayley n a b).2.2.1

/-- The minimum distance of $GB(1 + X^a, 1 + X^b, n)$ equals that of the Cayley multigraph CSS
code $CSS(\mathbb{Z}/n\mathbb{Z}, \bar{a}, \bar{b})$ (`L501`). -/
theorem gbTwoTerm_dist_eq_cayley (n : ℕ) [NeZero n] (a b : ℕ) :
    (gbCSSCode n (1 + X ^ a) (1 + X ^ b)).dist =
      (cayleyCSSCode (ZMod n) (a : ZMod n) (b : ZMod n)).dist :=
  (gbTwoTerm_params_eq_cayley n a b).2.2.2

/-- The $\mathbb{Z}$-linear group homomorphism $\Phi : \mathbb{Z}^2 \to \mathbb{Z}/n\mathbb{Z}$
defined by $\Phi(u, v) = a u + b v \bmod n$ (`L508–514`). -/
def gbPhi (n a b : ℕ) : (Fin 2 → ℤ) →+ ZMod n where
  toFun w := (a : ZMod n) * (w 0 : ZMod n) + (b : ZMod n) * (w 1 : ZMod n)
  map_zero' := by simp
  map_add' w₁ w₂ := by simp only [Pi.add_apply, Int.cast_add]; ring

@[simp]
lemma gbPhi_apply (n a b : ℕ) (w : Fin 2 → ℤ) :
    gbPhi n a b w = (a : ZMod n) * (w 0 : ZMod n) + (b : ZMod n) * (w 1 : ZMod n) := by
  simp only [gbPhi, AddMonoidHom.coe_mk, ZeroHom.coe_mk]

/-- For $A(X) = 1 + X$ and $B(X) = 1 + X^\alpha$, the periodicity lattice $\ker \Phi$ equals
$\mathbb{Z}(n, 0) \oplus \mathbb{Z}(\alpha, -1)$ (`L516–520`). -/
theorem ker_gbPhi_one_eq_latticeSpan (n α : ℕ) :
    AddMonoidHom.ker (gbPhi n 1 α) = latticeSpan (vec2 n 0) (vec2 α (-1)) := by
  ext w
  rw [AddMonoidHom.mem_ker, gbPhi_apply, mem_latticeSpan_iff]
  simp only [Nat.cast_one, one_mul, vec2_zsmul, vec2_add]
  constructor
  · intro hw
    have h0 : ((w 0 + (α : ℤ) * w 1 : ℤ) : ZMod n) = 0 := by
      simpa [add_comm] using hw
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    obtain ⟨x, hx⟩ := h0
    refine ⟨x, -w 1, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, vec2_zero_idx, mul_zero]
      linarith
    · simp only [Fin.mk_one, vec2_one_idx, mul_zero, zero_add, mul_neg, mul_one, neg_neg]
  · rintro ⟨x, y, rfl⟩
    simp only [vec2_zero_idx, vec2_one_idx, mul_zero, zero_add, mul_neg, mul_one,
      Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_neg, ZMod.natCast_self]
    ring

end GBCayleyAndLattice

end

end Papers.arxiv_2507_21237
